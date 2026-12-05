module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.UniformBorelParametrix

import Mathlib.Analysis.Complex.Order
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Weak Expectation (Fubini) for Quantized Borel Parametrix Symbols

Weak expectation commutation (Fubini) for the quantized uniform Borel-Ritt parametrix
`borelSepParamSymbol` under uniform $C^N(\overline{\Omega})$ and lower-ellipticity bounds in Lean
with standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally
random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `inner_quantizeSobolev_borelSepParam_expectation`: weak expectation (Fubini) identity relating
  the quantized Borel parametrix of `meanSmoothOnClosure` evaluations to the integral of the
  realization-wise quantized Borel parametrices.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: term-by-term expectation
  commutation for localized interior parametrix operators.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

section BorelWeakExpectation

private lemma toLp_inclusion_quantizeSobolev_zero' {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (b : Symbol n ℂ ℂ d) (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, ℂ)) :
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
        (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))).toLp =ᵐ[volume]
      quantizeSchwartzValue b.coefficient u := by
  set w := BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
    (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
  have hf := hb.memLp_quantizeSchwartzValue u 2
  have hdistr : (w.toLp : 𝓢'(CoordinateSpace n, ℂ)) = (hf.toLp _ : 𝓢'(CoordinateSpace n, ℂ)) := by
    ext φ; have h := w.bessel_toDistr_eq_toLp
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at h
    rw [← h, BesselPotentialSpace.toDistr_inclusion,
      Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx, smul_eq_mul])
  exact (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure (CoordinateSpace n))) (p := 2))
    (by simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using hdistr)
    ▸ hf.coeFn_toLp)

private lemma inner_inclusion_quantizeSobolev_eq_integral {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (b : Symbol n ℂ ℂ d) (hb : b.HasCompactSpatialSupport) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    inner ℂ
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
          (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      star (∫ x, star (v x) * quantizeSchwartzValue b.coefficient u x) := by
  have hinner : inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
        (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))) =
      ∫ x, star (v x) * quantizeSchwartzValue b.coefficient u x := by
    rw [← BesselPotentialSpace.inner_toLp_toLp, L2.inner_def,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    refine integral_congr_ae ?_
    filter_upwards [v.coeFn_toLp 2 volume, toLp_inclusion_quantizeSobolev_zero' hd b hb u] with
      x hxv hxw
    rw [hxv, hxw, RCLike.inner_apply', starRingEnd_apply]
  rw [← inner_conj_symm, hinner, Complex.star_def]

private lemma measurable_prod_eval_mul' {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {k : 𝒳 → SmoothOnClosure Ω}
    (hk : Measurable k) (η : 𝓓(Ω, ℝ)) :
    Measurable fun p : 𝒳 × CoordinateSpace n ↦ (k p.1).eval p.2 * η p.2 := by
  have hcont : Continuous fun p : SmoothOnClosure Ω × CoordinateSpace n ↦
      p.1.eval p.2 * η p.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨q₀, x₀⟩
    by_cases hx₀ : x₀ ∈ tsupport (η : CoordinateSpace n → ℝ)
    · have hxΩ : x₀ ∈ (Ω : Set (CoordinateSpace n)) := η.tsupport_subset hx₀
      obtain ⟨K, ⟨hK_nhds, hK_cpt⟩, hK_sub⟩ :=
        (compact_basis_nhds x₀).mem_iff.mp (Ω.isOpen.mem_nhds hxΩ)
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
      let ιK : C(K, closure (SetLike.coe Ω)) :=
        ⟨fun x ↦ ⟨x.1, subset_closure (hK_sub x.2)⟩, continuous_subtype_val.subtype_mk _⟩
      have hcomp : Continuous fun q : SmoothOnClosure Ω ↦ q.toContinuousMap.comp ιK :=
        (ContinuousMap.continuous_precomp ιK).comp SmoothOnClosure.continuous_toContinuousMap
      have hevalK : Continuous fun p : SmoothOnClosure Ω × K ↦
          (p.1.toContinuousMap.comp ιK) p.2 :=
        continuous_eval.comp ((hcomp.comp continuous_fst).prodMk continuous_snd)
      have hOn : ContinuousOn (fun p : SmoothOnClosure Ω × CoordinateSpace n ↦ p.1.eval p.2)
          (Set.univ ×ˢ K) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hmap : Continuous
            fun p : (Set.univ ×ˢ K : Set (SmoothOnClosure Ω × CoordinateSpace n)) ↦
              ((p.1.1, ⟨p.1.2, p.2.2⟩) : SmoothOnClosure Ω × K) :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)
        refine (hevalK.comp hmap).congr fun p ↦ ?_
        exact (SmoothOnClosure.eval_of_mem_closure _ (subset_closure (hK_sub p.2.2))).symm
      have hAt : ContinuousAt (fun p : SmoothOnClosure Ω × CoordinateSpace n ↦ p.1.eval p.2)
          (q₀, x₀) :=
        hOn.continuousAt (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem hK_nhds)
      exact hAt.mul (η.contDiff.continuous.continuousAt.comp continuousAt_snd)
    · have hzero : (fun p : SmoothOnClosure Ω × CoordinateSpace n ↦ p.1.eval p.2 * η p.2) =ᶠ[
          𝓝 (q₀, x₀)] 0 := by
        have hopen : IsOpen
            ((Set.univ : Set (SmoothOnClosure Ω)) ×ˢ (tsupport (η : CoordinateSpace n → ℝ))ᶜ) :=
          isOpen_univ.prod (isClosed_tsupport _).isOpen_compl
        filter_upwards [hopen.mem_nhds ⟨trivial, hx₀⟩] with p hp
        simp [image_eq_zero_of_notMem_tsupport hp.2]
      exact continuousAt_const.congr_of_eventuallyEq hzero
  exact hcont.measurable.comp ((hk.comp measurable_fst).prodMk measurable_snd)

/-- Weak expectation (Fubini) identity for quantized Borel parametrix symbols under uniform
`cNorm` and lower-bound hypotheses. -/
theorem inner_quantizeSobolev_borelSepParam_expectation {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (η : 𝓓(Ω, ℝ)) (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    let B := coeffBoundTable (n := n) c₀ G Q
    let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
    let b_s : 𝒳 → Symbol n ℂ ℂ (-2) := fun s ↦
      borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ (hAll s))
    let b_avg : Symbol n ℂ ℂ (-2) :=
      borelSepParamSymbol η χ₀ χ_b B hB
        (satisfiesBoundTable_meanEvalSOC hΩ hγ hq hG hQ (.of_forall hAll))
    let hb_s : ∀ s, (b_s s).HasCompactSpatialSupport :=
      fun s ↦ hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB _
    let hb_avg : b_avg.HasCompactSpatialSupport :=
      hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB _
    Integrable (fun s ↦ inner ℂ
      ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        (b_s s).quantizeSobolev (hb_s s) 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)) μ ∧
    inner ℂ
      ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b_avg.quantizeSobolev hb_avg 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      ∫ s, inner ℂ
        ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          (b_s s).quantizeSobolev (hb_s s) 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) ∂μ := by
  intro B hB b_s b_avg hb_s hb_avg
  let f_s : 𝒳 → CoeffExpr n → SmoothOnClosure Ω := fun s e ↦ e.evalSOC (γ s) (q s)
  let f_avg : CoeffExpr n → SmoothOnClosure Ω :=
    fun e ↦ meanSmoothOnClosure hΩ (CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq e)
  let t := borelCutoffSeq η χ₀ χ_b B hB
  let K_η : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η : CoordinateSpace n → ℝ), η.hasCompactSupport.isCompact⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_seminorm_borelSepParamRemainder_le η χ₀ χ_b B hB 0 K_η [] []
  have hnorm_s : ∀ s x ξ,
      ‖((b_s s).coefficient (x, ξ)) 1‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) := fun s x ξ ↦ by
    by_cases hx : x ∈ K_η
    · have h1 := ((b_s s).coefficient (x, ξ)).le_opNorm 1
      rw [norm_one, mul_one] at h1
      have h2 := Symbol.le_seminorm K_η [] [] (borelSepParamRemainder η χ₀ χ_b B hB
        (satisfiesBoundTable_evalSOC hΩ (hAll s)) 0) hx ξ
      simp only [TauCeti.mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] at h2
      have h3 := hC₀ (satisfiesBoundTable_evalSOC hΩ (hAll s))
      have hinc : (b_s s).coefficient (x, ξ) =
          (borelSepParamRemainder η χ₀ χ_b B hB
            (satisfiesBoundTable_evalSOC hΩ (hAll s)) 0).coefficient (x, ξ) := by
        dsimp only [b_s]
        rw [borelSepParamSymbol_eq_inclusion_remainder_zero, Symbol.coefficient_inclusion]
      calc ‖((b_s s).coefficient (x, ξ)) 1‖
          ≤ ‖(b_s s).coefficient (x, ξ)‖ := h1
        _ = ‖(borelSepParamRemainder η χ₀ χ_b B hB
              (satisfiesBoundTable_evalSOC hΩ (hAll s)) 0).coefficient (x, ξ)‖ :=
            congrArg norm hinc
        _ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) :=
            h2.trans (mul_le_mul_of_nonneg_right h3 (rpow_weight_pos ξ _).le)
    · have hz : (b_s s).coefficient (x, ξ) = 0 := by
        dsimp only [b_s]
        rw [borelSepParamSymbol_eq_inclusion_remainder_zero, Symbol.coefficient_inclusion]
        exact coefficient_borelSepParamRemainder_eq_zero_of_notMem η χ₀ χ_b B hB _ 0 hx ξ
      rw [hz, zero_apply, norm_zero]
      exact mul_nonneg hC₀0 (rpow_weight_pos ξ _).le
  have hmeas_q : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
      star (v p.1.2) *
        (𝐞 ⟪p.2, p.1.2⟫ • (((b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2) (𝓕 u p.2)))) := by
    have hmeas_b : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
        ((b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2)) 1 := by
      have hPiece : ∀ k : ℕ, Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
          ((χ_b ((t k)⁻¹ • ((2 * π) • p.2)) •
            (sepParamSymbol (f_s p.1.1) η χ₀ k).coefficient (p.1.2, (2 * π) • p.2)) 1 : ℂ) :=
        fun k ↦ by
        have hsum : (fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
            ((χ_b ((t k)⁻¹ • ((2 * π) • p.2)) •
              (sepParamSymbol (f_s p.1.1) η χ₀ k).coefficient (p.1.2, (2 * π) • p.2)) 1 : ℂ)) =
            fun p ↦ ((rightInvExpansion n k).map fun pr ↦
              ((χ_b ((t k)⁻¹ • ((2 * π) • p.2)) : ℝ) : ℂ) *
              ((χ₀ ((1 / 2 : ℝ) • ((2 * π) • p.2)) : ℝ) : ℂ) *
              (((f_s p.1.1 pr.1).eval p.1.2 * η p.1.2 : ℝ) : ℂ) *
              pr.2.val ((2 * π) • p.2)).sum := by
          ext p
          rw [smul_apply, coefficient_sepParamSymbol, coefficient_sepParamHomogTerm,
            smul_apply, Complex.real_smul, Complex.real_smul]
          have hls : ∀ (l : List (CoeffExpr n × PureFreqHomog n (-2 - k))),
              (l.map fun pr ↦ (mulSmoothSchwartz (f_s p.1.1 pr.1) η p.1.2 : ℂ) •
                pr.2.sym.coefficient (p.1.2, (2 * π) • p.2)).sum 1 =
              (l.map fun pr ↦ (((f_s p.1.1 pr.1).eval p.1.2 * η p.1.2 : ℝ) : ℂ) *
                pr.2.val ((2 * π) • p.2)).sum := fun l ↦ by
            induction l with
            | nil => simp
            | cons a l ih =>
              simp only [List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul]
              rw [ih, a.2.coefficient_eq_smul_id, smul_apply, ContinuousLinearMap.id_apply,
                smul_eq_mul, mul_one, mulSmoothSchwartz_apply]
          rw [hls]
          have hc : ∀ (c₁ c₂ : ℂ) (l : List (CoeffExpr n × PureFreqHomog n (-2 - k))),
              c₁ * (c₂ * (l.map fun pr ↦ (((f_s p.1.1 pr.1).eval p.1.2 * η p.1.2 : ℝ) : ℂ) *
                pr.2.val ((2 * π) • p.2)).sum) =
              (l.map fun pr ↦ c₁ * c₂ * (((f_s p.1.1 pr.1).eval p.1.2 * η p.1.2 : ℝ) : ℂ) *
                pr.2.val ((2 * π) • p.2)).sum := fun c₁ c₂ l ↦ by
            induction l with
            | nil => simp
            | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
          exact hc _ _ _
        rw [hsum]
        have hlist : ∀ l : List (CoeffExpr n × PureFreqHomog n (-2 - k)),
            Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
              (l.map fun pr ↦
                ((χ_b ((t k)⁻¹ • ((2 * π) • p.2)) : ℝ) : ℂ) *
                ((χ₀ ((1 / 2 : ℝ) • ((2 * π) • p.2)) : ℝ) : ℂ) *
                (((f_s p.1.1 pr.1).eval p.1.2 * η p.1.2 : ℝ) : ℂ) *
                pr.2.val ((2 * π) • p.2)).sum := fun l ↦ by
          induction l with
          | nil => simp
          | cons pr l ih =>
            simp only [List.map_cons, List.sum_cons]
            have hm_χb : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
                ((χ_b ((t k)⁻¹ • ((2 * π) • p.2)) : ℝ) : ℂ) :=
              (Complex.ofRealCLM.continuous.comp (χ_b.continuous.comp
                (((continuous_id : Continuous fun ζ : CoordinateSpace n ↦ ζ).const_smul
                  (2 * π)).const_smul (t k)⁻¹))).measurable.comp measurable_snd
            have hm_χ₀ : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
                ((χ₀ ((1 / 2 : ℝ) • ((2 * π) • p.2)) : ℝ) : ℂ) :=
              (Complex.ofRealCLM.continuous.comp (χ₀.continuous.comp
                (((continuous_id : Continuous fun ζ : CoordinateSpace n ↦ ζ).const_smul
                  (2 * π)).const_smul (1 / 2 : ℝ)))).measurable.comp measurable_snd
            have hm_eval : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
                (((f_s p.1.1 pr.1).eval p.1.2 * η p.1.2 : ℝ) : ℂ) :=
              Complex.ofRealCLM.continuous.measurable.comp ((measurable_prod_eval_mul'
                (CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq pr.1).1 η).comp measurable_fst)
            have hm_pf : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
                pr.2.val ((2 * π) • p.2) := by
              have hval_eq : (fun ζ ↦ pr.2.val ζ) = fun ζ ↦ pr.2.sym.coefficient (0, ζ) 1 := by
                funext ζ
                have h := congrFun (congrArg DFunLike.coe (pr.2.coefficient_eq_smul_id 0 ζ)) 1
                simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h
                exact h.symm
              have hval : Measurable fun ζ : CoordinateSpace n ↦ pr.2.val ζ := by
                rw [hval_eq]
                refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) ?_ ?_
                · have hz : ({(0 : CoordinateSpace n)} : Set (CoordinateSpace n)).domRestrict
                      (fun ζ ↦ pr.2.sym.coefficient (0, ζ) 1) = 0 := by
                    ext ⟨ζ, hζ⟩
                    simp [Set.mem_singleton_iff.mp hζ]
                  rw [hz]
                  exact measurable_const
                · have hcontOn : ContinuousOn (fun ζ : CoordinateSpace n ↦
                      pr.2.sym.coefficient (0, ζ) 1) ({0}ᶜ : Set (CoordinateSpace n)) :=
                    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp_continuousOn
                      (pr.2.sym.contDiffOn_coefficient.continuousOn.comp
                        (continuous_const.prodMk continuous_id).continuousOn fun _ h ↦ h)
                  exact (continuousOn_iff_continuous_domRestrict.mp hcontOn).measurable
              exact hval.comp (((continuous_id :
                Continuous fun ζ : CoordinateSpace n ↦ ζ).const_smul (2 * π)).measurable.comp
                  measurable_snd)
            exact (((hm_χb.mul hm_χ₀).mul hm_eval).mul hm_pf).add ih
        exact hlist _
      let G : ℕ → (𝒳 × CoordinateSpace n) × CoordinateSpace n → ℂ := fun J p ↦
        ∑ k ∈ Finset.range J, ((χ_b ((t k)⁻¹ • ((2 * π) • p.2)) •
          (sepParamSymbol (f_s p.1.1) η χ₀ k).coefficient (p.1.2, (2 * π) • p.2)) 1 : ℂ)
      have hG_meas : ∀ J : ℕ, Measurable (G J) := fun J ↦
        Finset.measurable_sum (Finset.range J) fun k _ ↦ hPiece k
      have hG_tend : ∀ p : (𝒳 × CoordinateSpace n) × CoordinateSpace n,
          Tendsto (fun J ↦ G J p) atTop
            (𝓝 (((b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2)) 1)) := fun p ↦ by
        obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ‖(2 * π) • p.2‖
        refine tendsto_atTop_of_eventually_const (i₀ := J₀) fun J hJ ↦ ?_
        have hJ' : ‖(2 * π) • p.2‖ < J := hJ₀.trans_le (by exact_mod_cast hJ)
        rw [coefficient_borelSepParamSymbol_eq_sum η χ₀ χ_b B hB
          (satisfiesBoundTable_evalSOC hΩ (hAll p.1.1)) hJ', sum_apply]
      exact measurable_of_tendsto_metrizable hG_meas (tendsto_pi_nhds.mpr hG_tend)
    have hcoeff_mul : ∀ p : (𝒳 × CoordinateSpace n) × CoordinateSpace n,
        (b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2) (𝓕 u p.2) =
          𝓕 u p.2 * ((b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2) 1) := fun p ↦ by
      simpa [smul_eq_mul] using
        map_smul ((b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2)) (𝓕 u p.2) (1 : ℂ)
    simp_rw [hcoeff_mul, Circle.smul_def, smul_eq_mul]
    have hm_v : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦ star (v p.1.2) :=
      v.continuous.star.measurable.comp (measurable_snd.comp measurable_fst)
    have hm_e : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
        (𝐞 ⟪p.2, p.1.2⟫ : ℂ) :=
      ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
        (continuous_fst.inner continuous_snd)).measurable.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hm_u : Measurable fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦ 𝓕 u p.2 :=
      (𝓕 u).continuous.measurable.comp measurable_snd
    exact hm_v.mul (hm_e.mul (hm_u.mul hmeas_b))
  let F : (𝒳 × CoordinateSpace n) × CoordinateSpace n → ℂ := fun p ↦
    star (v p.1.2) *
      (𝐞 ⟪p.2, p.1.2⟫ • (((b_s p.1.1).coefficient (p.1.2, (2 * π) • p.2) (𝓕 u p.2))))
  have hnorm_F : ∀ s x ζ, ‖F ((s, x), ζ)‖ ≤ ‖v x‖ * (C₀ * ‖𝓕 u ζ‖) := fun s x ζ ↦ by
    dsimp only [F]
    rw [norm_mul, norm_star, Circle.norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcoeff : (b_s s).coefficient (x, (2 * π) • ζ) (𝓕 u ζ) =
        𝓕 u ζ * ((b_s s).coefficient (x, (2 * π) • ζ) 1) := by
      simpa [smul_eq_mul] using
        map_smul ((b_s s).coefficient (x, (2 * π) • ζ)) (𝓕 u ζ) (1 : ℂ)
    rw [hcoeff, norm_mul, mul_comm ‖𝓕 u ζ‖]
    refine mul_le_mul_of_nonneg_right ((hnorm_s s x ((2 * π) • ζ)).trans ?_) (norm_nonneg _)
    have hrpow : (1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((-2 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow hC₀0
  have hmaj_int : Integrable (fun p : (𝒳 × CoordinateSpace n) × CoordinateSpace n ↦
      ‖v p.1.2‖ * (C₀ * ‖𝓕 u p.2‖)) ((μ.prod volume).prod volume) := by
    have h12 : Integrable (fun p : 𝒳 × CoordinateSpace n ↦ (1 : ℝ) * ‖v p.2‖) (μ.prod volume) :=
      (integrable_const (1 : ℝ) (μ := μ)).mul_prod (v.integrable (μ := volume)).norm
    have h3 : Integrable (fun ζ : CoordinateSpace n ↦ C₀ * ‖𝓕 u ζ‖) volume :=
      ((𝓕 u).integrable (μ := volume)).norm.const_mul C₀
    simpa [one_mul] using h12.mul_prod h3
  have hF_int : Integrable F ((μ.prod volume).prod volume) :=
    hmaj_int.mono' hmeas_q.aestronglyMeasurable (.of_forall fun p ↦ by
      rcases p with ⟨⟨s, x⟩, ζ⟩; simpa using hnorm_F s x ζ)
  have hG_int : Integrable (fun p : 𝒳 × CoordinateSpace n ↦ ∫ ζ, F (p, ζ)) (μ.prod volume) :=
    hF_int.integral_prod_left
  have hG_int_s : Integrable (fun s ↦ ∫ x, ∫ ζ, F ((s, x), ζ)) μ := hG_int.integral_prod_left
  have hinner_s : ∀ s, inner ℂ
      ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        (b_s s).quantizeSobolev (hb_s s) 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      star (∫ x, ∫ ζ, F ((s, x), ζ)) := fun s ↦ by
    rw [ContinuousLinearMap.comp_apply,
      inner_inclusion_quantizeSobolev_eq_integral (by norm_num : (-2 : ℝ) ≤ 0) (b_s s) (hb_s s)]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [quantizeSchwartzValue_def, ← integral_const_mul]
  simp_rw [hinner_s]
  refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hG_int_s, ?_⟩
  rw [ContinuousLinearMap.comp_apply,
    inner_inclusion_quantizeSobolev_eq_integral (by norm_num : (-2 : ℝ) ≤ 0) b_avg hb_avg u v]
  have hstar_comm : ∫ s, star (∫ x, ∫ ζ, F ((s, x), ζ)) ∂μ =
      star (∫ s, (∫ x, ∫ ζ, F ((s, x), ζ)) ∂μ) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hG_int_s
  rw [hstar_comm]
  congr 1
  have hG_int' : Integrable (Function.uncurry fun s x ↦ ∫ ζ, F ((s, x), ζ)) (μ.prod volume) :=
    hG_int.congr (.of_forall fun p ↦ by cases p; rfl)
  rw [integral_integral_swap hG_int']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [quantizeSchwartzValue_def, ← integral_const_mul]
  have hHx_int : Integrable (Function.uncurry fun s ζ ↦ F ((s, x), ζ)) (μ.prod volume) := by
    have hmeas_x : Measurable fun p : 𝒳 × CoordinateSpace n ↦ F ((p.1, x), p.2) :=
      hmeas_q.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hmaj_x : Integrable (fun p : 𝒳 × CoordinateSpace n ↦ ‖v x‖ * (C₀ * ‖𝓕 u p.2‖))
        (μ.prod volume) :=
      (((integrable_const (1 : ℝ) (μ := μ)).mul_prod
          ((𝓕 u).integrable.norm.const_mul C₀)).const_mul ‖v x‖).congr
        (.of_forall fun _ ↦ by dsimp only; ring)
    exact hmaj_x.mono' hmeas_x.aestronglyMeasurable (.of_forall fun ⟨s, ζ⟩ ↦ by
      simpa using hnorm_F s x ζ)
  rw [integral_integral_swap hHx_int]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only
  have hpt : (fun s ↦ F ((s, x), ζ)) = fun s ↦
      (star (v x) * (𝐞 ⟪ζ, x⟫ • 𝓕 u ζ)) * ((b_s s).coefficient (x, (2 * π) • ζ) 1) := by
    funext s; dsimp only [F]
    have hcoeff : (b_s s).coefficient (x, (2 * π) • ζ) (𝓕 u ζ) =
        𝓕 u ζ * ((b_s s).coefficient (x, (2 * π) • ζ) 1) := by
      simpa [smul_eq_mul] using
        map_smul ((b_s s).coefficient (x, (2 * π) • ζ)) (𝓕 u ζ) (1 : ℂ)
    rw [hcoeff, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  have hpt_avg : star (v x) * (𝐞 ⟪ζ, x⟫ • (b_avg.coefficient (x, (2 * π) • ζ) (𝓕 u ζ))) =
      (star (v x) * (𝐞 ⟪ζ, x⟫ • 𝓕 u ζ)) * (b_avg.coefficient (x, (2 * π) • ζ) 1) := by
    have hcoeff : b_avg.coefficient (x, (2 * π) • ζ) (𝓕 u ζ) =
        𝓕 u ζ * (b_avg.coefficient (x, (2 * π) • ζ) 1) := by
      simpa [smul_eq_mul] using
        map_smul (b_avg.coefficient (x, (2 * π) • ζ)) (𝓕 u ζ) (1 : ℂ)
    rw [hcoeff, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  rw [hpt, integral_const_mul, hpt_avg]
  congr 1
  set ξ := (2 * π) • ζ
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖ξ‖
  have hrew_gen : ∀ (f : CoeffExpr n → SmoothOnClosure Ω) (hf : SatisfiesBoundTable Ω f B),
      (borelSepParamSymbol η χ₀ χ_b B hB hf).coefficient (x, ξ) 1 =
        ∑ k ∈ Finset.range J, (((χ_b ((t k)⁻¹ • ξ) : ℝ) : ℂ) *
          ((χ₀ ((1 / 2 : ℝ) • ξ) : ℝ) : ℂ)) *
          ((rightInvExpansion n k).map fun pr ↦
            (((f pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum := fun f hf ↦ by
    rw [coefficient_borelSepParamSymbol_eq_sum η χ₀ χ_b B hB hf hJ, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, coefficient_sepParamSymbol, coefficient_sepParamHomogTerm,
      smul_apply, Complex.real_smul, Complex.real_smul]
    have hls : ∀ l : List (CoeffExpr n × PureFreqHomog n (-2 - k)),
        (l.map fun pr ↦ (mulSmoothSchwartz (f pr.1) η x : ℂ) •
          pr.2.sym.coefficient (x, ξ)).sum 1 =
        (l.map fun pr ↦ (((f pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul]
        rw [ih, a.2.coefficient_eq_smul_id, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, mul_one, mulSmoothSchwartz_apply]
    rw [hls]
    have hc : ∀ (c₁ c₂ : ℂ) (l : List (CoeffExpr n × PureFreqHomog n (-2 - k))),
        c₁ * (c₂ * (l.map fun pr ↦ (((f pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum) =
        (c₁ * c₂) * (l.map fun pr ↦ (((f pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum :=
      fun _ _ _ ↦ by ring
    exact hc _ _ _
  have heval_int : ∀ e : CoeffExpr n,
      Integrable (fun s ↦ (((f_s s e).eval x * η x : ℝ) : ℂ)) μ ∧
      (((f_avg e).eval x * η x : ℝ) : ℂ) =
        ∫ s, (((f_s s e).eval x * η x : ℝ) : ℂ) ∂μ := fun e ↦ by
    have hucn := CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq e
    obtain ⟨B₀, hB₀⟩ := hucn.2 0
    have hint_real : Integrable (fun s ↦ (f_s s e).eval x * η x) μ :=
      (integrable_const (max 0 B₀ * |η x|)).mono'
        (((SmoothOnClosure.continuous_eval_pt x).measurable.comp hucn.1).mul_const (η x)
          |>.aestronglyMeasurable)
        (hB₀.mono fun s hs ↦ by
          change |(f_s s e).eval x * η x| ≤ max 0 B₀ * |η x|
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          by_cases hx : x ∈ closure (Ω : Set (CoordinateSpace n))
          · rw [SmoothOnClosure.eval_of_mem_closure _ hx]
            exact ((f_s s e).abs_apply_le_cNorm hΩ 0 ⟨x, hx⟩).trans (hs.trans (le_max_right 0 B₀))
          · rw [SmoothOnClosure.eval_of_notMem_closure _ hx, abs_zero]
            exact le_max_left 0 B₀)
    refine ⟨Complex.ofRealCLM.integrable_comp hint_real, ?_⟩
    have hm : (f_avg e).eval x * η x = ∫ s, (f_s s e).eval x * η x ∂μ := by
      dsimp only [f_avg]; rw [meanSmoothOnClosure_eval, integral_mul_const]
    rw [hm]; exact (Complex.ofRealCLM.integral_comp_comm hint_real).symm
  have hlist_int : ∀ (k : ℕ) (l : List (CoeffExpr n × PureFreqHomog n (-2 - k))),
      Integrable (fun s ↦ (l.map fun pr ↦
        (((f_s s pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum) μ ∧
      (l.map fun pr ↦ (((f_avg pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum =
        ∫ s, (l.map fun pr ↦
          (((f_s s pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum ∂μ := fun k l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      obtain ⟨hIa, hEa⟩ := heval_int a.1
      have hIa' : Integrable (fun s ↦
          (((f_s s a.1).eval x * η x : ℝ) : ℂ) * a.2.val ξ) μ := hIa.mul_const _
      refine ⟨hIa'.add ih.1, ?_⟩
      rw [integral_add hIa' ih.1, ← ih.2, integral_mul_const, ← hEa]
  have hrange : ∀ k : ℕ,
      Integrable (fun s ↦ (((χ_b ((t k)⁻¹ • ξ) : ℝ) : ℂ) *
        ((χ₀ ((1 / 2 : ℝ) • ξ) : ℝ) : ℂ)) *
        ((rightInvExpansion n k).map fun pr ↦
          (((f_s s pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum) μ ∧
      (((χ_b ((t k)⁻¹ • ξ) : ℝ) : ℂ) * ((χ₀ ((1 / 2 : ℝ) • ξ) : ℝ) : ℂ)) *
        ((rightInvExpansion n k).map fun pr ↦
          (((f_avg pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum =
      ∫ s, (((χ_b ((t k)⁻¹ • ξ) : ℝ) : ℂ) * ((χ₀ ((1 / 2 : ℝ) • ξ) : ℝ) : ℂ)) *
        ((rightInvExpansion n k).map fun pr ↦
          (((f_s s pr.1).eval x * η x : ℝ) : ℂ) * pr.2.val ξ).sum ∂μ := fun k ↦ by
    obtain ⟨hIl, hEl⟩ := hlist_int k (rightInvExpansion n k)
    exact ⟨hIl.const_mul _, by rw [integral_const_mul, ← hEl]⟩
  dsimp only [b_s, b_avg]
  rw [hrew_gen f_avg _]
  simp_rw [fun s ↦ hrew_gen (f_s s) (satisfiesBoundTable_evalSOC hΩ (hAll s))]
  rw [Finset.sum_congr rfl fun k _ ↦ (hrange k).2,
    ← integral_finsetSum _ fun k _ ↦ (hrange k).1]

end BorelWeakExpectation

end Papers.arxiv_2605_20004

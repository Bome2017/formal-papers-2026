module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_14839.AEGVR

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Expectation, Stepsize, and Descent Helpers for AEG-VR

Helper lemmas and Section 4.2 preliminary results for Algorithm 4 (AEG-VR) from
Chu–Liu–Huang, *"Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth
Variational Inequalities"* (`arXiv:2610.14839v1`):

1. **Conditional expectation helpers**: factorization of independent indicator products
   (`condExp_indicator_mul_of_indep`), conditional unbiasedness of the SVRG inner product
   (`condExp_inner_aegvrFHat`), and conditional second-moment identity for the snapshot iterate
   (`condExp_snapshot_sq_diff`).
2. **Stepsize regularity (`lem41`)**: pathwise positivity and upper bound
   `0 < λ_k ≤ \bar{λ}`, pathwise stepsize convergence `λ_k → λ_∞ ≥ 0`, summable total variation
   `∑_k |λ_{k+1} - λ_k| < ∞`, and summable expected positive and negative stepsize variations.
3. **One-step estimate (`lem42_pathwise`, `lem42`)**: pathwise pre-local inequality and
   conditional expectation one-step descent with majorant `aegvrMBar`.
4. **Finite safeguard threshold (`lem_finite_threshold`)**: almost-sure finiteness of the
   safeguard refresh event `{‖t^{k+1} - s^k‖ > w}` under the threshold condition on `w`.

## Main declarations

- `Papers.arxiv_2610_14839.condExp_indicator_mul_of_indep`,
  `Papers.arxiv_2610_14839.condExp_inner_aegvrFHat`,
  `Papers.arxiv_2610_14839.condExp_snapshot_sq_diff`.
- `Papers.arxiv_2610_14839.lem41`.
- `Papers.arxiv_2610_14839.lem42_pathwise`, `Papers.arxiv_2610_14839.lem42`.
- `Papers.arxiv_2610_14839.lem_finite_threshold`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`),
Section 4.2:
- Unbiasedness and snapshot conditional expectation (`\eqref{eq:svrg-unbiased}`,
  `\eqref{eq:snapshot-cond-exp}`): `condExp_indicator_mul_of_indep`,
  `condExp_inner_aegvrFHat`, `condExp_snapshot_sq_diff`.
- Lemma 4.1 (`\label{lem41}`, `\eqref{eq:vr-lambda-upper}`–
  `\eqref{eq:vr-lambda-variation-expectation}`): `lem41`.
- Lemma 4.2 (`\label{lem42}`, `\eqref{eq:vr-prelocal}`, `\eqref{eq:vr-one-step}`):
  `lem42_pathwise`, `lem42`.
- Lemma 4.3 (`\label{lem:finite-threshold}`, `\eqref{eq:w-condition}`,
  `\eqref{eq:Ak-lambda-bound}`): `lem_finite_threshold`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_14839

section ConditionalExpectationHelpers

private lemma neZero_of_probMeasure_fin {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ξ : ℕ → Ω → Fin N) : NeZero N := by
  have huniv : (Set.univ : Set Ω).Nonempty :=
    nonempty_of_measure_ne_zero (by rw [@measure_univ Ω mΩ P _]; exact one_ne_zero)
  obtain ⟨ω₀, _⟩ := huniv
  exact ⟨Nat.ne_of_gt (Fin.pos (ξ 0 ω₀))⟩

private lemma exists_finset_aegvrTuple {m N : ℕ} {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ),
      ∀ ω, (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω,
        aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω,
        aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω) ∈ S := by
  induction k with
  | zero =>
    refine ⟨{(t₀, t₀, lam₀)}, fun ω ↦ ?_⟩
    rw [aegvrT_zero, aegvrS_zero, aegvrStep_zero, Finset.mem_singleton]
  | succ r ih =>
    obtain ⟨S, hS⟩ := ih
    let stepFn : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) × Fin N × Bool →
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ :=
      fun x ↦
        let tBar := β • x.1.1 + (1 - β) • x.1.2.1
        let tHalf := projU U hU_ne hU_closed hU_conv
          (tBar - x.1.2.2 • finiteSumOperator F_comp x.1.2.1)
        let fHat := finiteSumOperator F_comp x.1.2.1 + F_comp x.2.1 tHalf - F_comp x.2.1 x.1.2.1
        let tNext := projU U hU_ne hU_closed hU_conv (tBar - x.1.2.2 • fHat)
        let sNext := if w < ‖tNext - x.1.2.1‖ then tNext else if x.2.2 then tNext else x.1.2.1
        let lamNext := aegvrNextStep F_comp β r x.2.1 x.1.2.1 tHalf sNext x.1.2.2
        (tNext, sNext, lamNext)
    refine ⟨(S ×ˢ (Finset.univ ×ˢ Finset.univ)).image stepFn, fun ω ↦ ?_⟩
    let x := ((aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω,
      aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω,
      aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω), (ξ r ω, ζ r ω))
    refine Finset.mem_image.mpr
      ⟨x, Finset.mem_product.mpr ⟨hS ω, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, ?_⟩
    have ht1 : (stepFn x).1 =
        aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (r + 1) ω :=
      (aegvrT_succ U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω).symm
    have hs1 : (stepFn x).2.1 =
        aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (r + 1) ω := by
      have hdef : (stepFn x).2.1 =
          if w < ‖(stepFn x).1 - aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω‖
          then (stepFn x).1
          else if ζ r ω = true then (stepFn x).1
          else aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω := rfl
      rw [hdef, ht1, aegvrS_succ]
    have hlam1 : (stepFn x).2.2 =
        aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (r + 1) ω := by
      have hdef : (stepFn x).2.2 =
          aegvrNextStep F_comp β r (ξ r ω)
            (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω)
            (aegvrTHalf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω)
            (stepFn x).2.1
            (aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ r ω) := rfl
      rw [hdef, hs1, aegvrStep_succ]
    exact Prod.ext ht1 (Prod.ext hs1 hlam1)

private lemma exists_bound_of_finset_mem {Ω α E : Type*} [SeminormedAddCommGroup E]
    (S : Finset α) (g : α → E) {h : Ω → α} (hh : ∀ ω, h ω ∈ S) :
    ∃ C : ℝ, ∀ ω, ‖g (h ω)‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, fun ω ↦ (Finset.notMem_empty _ (hh ω)).elim⟩
  · exact ⟨S.sup' hS (fun a ↦ ‖g a‖), fun ω ↦ Finset.le_sup' (fun a ↦ ‖g a‖) (hh ω)⟩

/-- Uniform pathwise norm bounds for all AEG-VR iterates at step `k`. -/
lemma exists_bound_aegvr_all {m N : ℕ} {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) :
    (∃ C, ∀ ω, ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ C) ∧
    (∃ C, ∀ ω, ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ C) ∧
    (∃ C, ∀ ω, ‖aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ C) ∧
    (∃ C, ∀ ω, ‖aegvrTHalf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ C) ∧
    (∃ C, ∀ ω, ‖aegvrFHat U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ C) := by
  obtain ⟨S, hS⟩ :=
    exists_finset_aegvrTuple U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k
  have hSxi : ∀ ω, ((aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω,
      aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω,
      aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω), ξ k ω) ∈
      S ×ˢ Finset.univ :=
    fun ω ↦ Finset.mem_product.mpr ⟨hS ω, Finset.mem_univ _⟩
  refine ⟨exists_bound_of_finset_mem S (fun st ↦ st.1) hS,
    exists_bound_of_finset_mem S (fun st ↦ st.2.1) hS,
    exists_bound_of_finset_mem S (fun st ↦ st.2.2) hS,
    exists_bound_of_finset_mem S (fun ⟨t_k, s_k, lam_k⟩ ↦
      projU U hU_ne hU_closed hU_conv
        ((β • t_k + (1 - β) • s_k) - lam_k • finiteSumOperator F_comp s_k)) hS,
    exists_bound_of_finset_mem (S ×ˢ Finset.univ) (fun ⟨⟨t_k, s_k, lam_k⟩, i⟩ ↦
      let tHalf := projU U hU_ne hU_closed hU_conv
        ((β • t_k + (1 - β) • s_k) - lam_k • finiteSumOperator F_comp s_k)
      finiteSumOperator F_comp s_k + F_comp i tHalf - F_comp i s_k) hSxi⟩

private lemma measurable_norm_sub_sq {m : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {X Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Measurable[m₀] X) (hY : Measurable[m₀] Y) :
    Measurable[m₀] (fun ω ↦ ‖X ω - Y ω‖ ^ 2) :=
  Measurable.pow_const (Measurable.norm (Measurable.sub hX hY)) 2

/-- Integrability of squared norm difference for bounded measurable processes. -/
lemma integrable_norm_sub_sq {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → EuclideanSpace ℝ (Fin m)} (hX : Measurable X) (hY : Measurable Y)
    (hbX : ∃ CX, ∀ ω, ‖X ω‖ ≤ CX) (hbY : ∃ CY, ∀ ω, ‖Y ω‖ ≤ CY) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P := by
  obtain ⟨CX, hCX⟩ := hbX
  obtain ⟨CY, hCY⟩ := hbY
  refine Integrable.of_bound ((hX.sub hY).norm.pow_const 2).aestronglyMeasurable
    ((max CX 0 + max CY 0) ^ 2) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add ((hCX ω).trans (le_max_left _ _)) ((hCY ω).trans (le_max_left _ _)))) 2

/-- Conditional expectation factorization for an independent indicator multiplied by an
`m₂`-strongly measurable integrable function on a probability space. -/
theorem condExp_indicator_mul_of_indep {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hindep : Indep m₁ m₂ P)
    {E : Set Ω} (hE : MeasurableSet[m₁] E)
    {f : Ω → ℝ} (hf_meas : StronglyMeasurable[m₂] f) (hf_int : Integrable f P) :
    P[fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * f ω | m₂] =ᵐ[P]
      fun ω ↦ P.real E * f ω := by
  let g : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas₁ : StronglyMeasurable[m₁] g := stronglyMeasurable_const.indicator hE
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).indicator (hm₁ E hE)
  have hg_bdd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ (1 : ℝ) := ae_of_all P fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [g, hω]
  have hgf_int : Integrable (g * f) P :=
    hf_int.bdd_mul (hg_meas₁.mono hm₁).aestronglyMeasurable hg_bdd
  have hpull : P[g * f | m₂] =ᵐ[P] P[g | m₂] * f :=
    condExp_mul_of_stronglyMeasurable_right hf_meas hgf_int hg_int
  have hind : P[g | m₂] =ᵐ[P] fun _ ↦ ∫ ω, g ω ∂P :=
    condExp_indep_eq hm₁ hm₂ hg_meas₁ hindep
  have hint_g : ∫ ω, g ω ∂P = P.real E := by
    dsimp only [g]
    rw [integral_indicator (hm₁ E hE), setIntegral_const, smul_eq_mul, mul_one]
  filter_upwards [hpull, hind] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  change P[g * f | m₂] ω = P.real E * f ω
  rw [h1, h2, hint_g]

private lemma measurable_inner_at {m : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {X Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Measurable[m₀] X) (hY : Measurable[m₀] Y) :
    Measurable[m₀] (fun ω ↦ inner ℝ (X ω) (Y ω)) :=
  (continuous_inner : Continuous
    fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ inner ℝ p.1 p.2).measurable.comp
      (Measurable.prodMk hX hY)

/-- Conditional unbiasedness of the SVRG estimator inner product given `ℱ_k`:
`𝔼[⟨Y, \widehat{F}_k⟩ | ℱ_k] = ⟨Y, F(t^{k+1/2})⟩` almost surely for any bounded
`ℱ_k`-measurable vector `Y`. -/
theorem condExp_inner_aegvrFHat {m N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (k : ℕ) {Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hY_meas : Measurable[aegvrFiltration ξ ζ hξ hζ k] Y)
    (hY_bdd : ∃ C, ∀ ω, ‖Y ω‖ ≤ C) :
    P[fun ω ↦ inner ℝ (Y ω)
        (aegvrFHat U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω) |
        aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      fun ω ↦ inner ℝ (Y ω) (finiteSumOperator F_comp
        (aegvrTHalf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)) := by
  have hNe : NeZero N := neZero_of_probMeasure_fin (P := P) ξ
  obtain ⟨CY, hCY⟩ := hY_bdd
  obtain ⟨S, hS⟩ :=
    exists_finset_aegvrTuple U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k
  have hmem := aegvr_mem_U U hU_ne hU_closed hU_conv F_comp ht₀ lam₀ β w ξ ζ k
  have hs_meas := aegvrS_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k
  have htHalf_meas :=
    aegvrTHalf_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k
  let s_k := aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k
  let tH_k := aegvrTHalf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k
  let g : Fin N → Ω → EuclideanSpace ℝ (Fin m) := fun i ω ↦
    finiteSumOperator F_comp (s_k ω) + F_comp i (tH_k ω) - F_comp i (s_k ω)
  have hg_meas : ∀ i, Measurable[aegvrFiltration ξ ζ hξ hζ k] (g i) := fun i ↦
    ((measurable_finiteSum_on_U hF hs_meas fun ω ↦ (hmem ω).2.1).add
      (measurable_comp_on_U (hF i) htHalf_meas fun ω ↦ (hmem ω).2.2)).sub
      (measurable_comp_on_U (hF i) hs_meas fun ω ↦ (hmem ω).2.1)
  have hg_bdd : ∀ i, ∃ C, ∀ ω, ‖g i ω‖ ≤ C := fun i ↦
    exists_bound_of_finset_mem S (fun ⟨t_k, s_k', lam_k⟩ ↦
      let tHalf := projU U hU_ne hU_closed hU_conv
        ((β • t_k + (1 - β) • s_k') - lam_k • finiteSumOperator F_comp s_k')
      finiteSumOperator F_comp s_k' + F_comp i tHalf - F_comp i s_k') hS
  let f : Fin N → Ω → ℝ := fun i ω ↦ inner ℝ (Y ω) (g i ω)
  have hf_meas : ∀ i, StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] (f i) := fun i ↦
    (measurable_inner_at _ hY_meas (hg_meas i)).stronglyMeasurable
  have hf_int : ∀ i, Integrable (f i) P := fun i ↦ by
    obtain ⟨Cg, hCg⟩ := hg_bdd i
    refine Integrable.of_bound
      ((hf_meas i).mono ((aegvrFiltration ξ ζ hξ hζ).le k)).aestronglyMeasurable
      (max CY 0 * max Cg 0) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hCY ω).trans (le_max_left _ _))
      ((hCg ω).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  let E : Fin N → Set Ω := fun i ↦ {ω | ξ k ω = i}
  have hE_meas : ∀ i, MeasurableSet[MeasurableSpace.comap (ξ k) inferInstance] (E i) :=
    fun i ↦ ⟨{i}, measurableSet_singleton i, rfl⟩
  let term : Fin N → Ω → ℝ := fun i ω ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) ω * f i ω
  have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (term i) P := fun i _ ↦ by
    have hb : ∀ᵐ ω ∂P, ‖(E i).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ (1 : ℝ) :=
      ae_of_all P fun ω ↦ by by_cases hω : ω ∈ E i <;> simp [hω]
    exact (hf_int i).bdd_mul
      ((stronglyMeasurable_const.indicator (hE_meas i)).mono
        (hξ k).comap_le).aestronglyMeasurable hb
  have hdecomp : (fun ω ↦ inner ℝ (Y ω)
      (aegvrFHat U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)) =
      ∑ i : Fin N, term i := by
    ext ω
    simp only [Finset.sum_apply, term]
    have hhat : aegvrFHat U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω =
        ∑ i : Fin N, (E i).indicator (fun _ ↦ (1 : ℝ)) ω • g i ω := by
      rw [Finset.sum_eq_single (ξ k ω)]
      · simp [E, g, s_k, tH_k]; rfl
      · intro b _ hb
        have hnot : ω ∉ E b := fun hmem' ↦ hb hmem'.symm
        simp [hnot]
      · intro hmem'; exact (hmem' (Finset.mem_univ _)).elim
    rw [hhat, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
  have hsum_cond := condExp_finsetSum hterm_int (aegvrFiltration ξ ζ hξ hζ k)
  have hterm_cond : ∀ i : Fin N,
      P[term i | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P] fun ω ↦ (1 / (N : ℝ)) * f i ω := by
    intro i
    have h1 := condExp_indicator_mul_of_indep (hξ k).comap_le
      ((aegvrFiltration ξ ζ hξ hζ).le k) (hξ_indep k) (hE_meas i) (hf_meas i) (hf_int i)
    have hreal : P.real (E i) = 1 / (N : ℝ) := by
      rw [measureReal_def, hξ_unif k i, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    filter_upwards [h1] with ω hω
    simpa only [term, hreal] using hω
  filter_upwards [hsum_cond, ae_all_iff.mpr hterm_cond] with ω hsumω hallω
  rw [hdecomp, hsumω]
  simp only [Finset.sum_apply]
  have hterm_eq : ∀ i : Fin N, P[term i | aegvrFiltration ξ ζ hξ hζ k] ω =
      inner ℝ (Y ω) ((1 / (N : ℝ)) • g i ω) := fun i ↦ by
    rw [hallω i, inner_smul_right]
  simp_rw [hterm_eq]
  rw [← inner_sum, ← Finset.smul_sum]
  congr 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNe.pos
  have hsum_g : ∑ i : Fin N, g i ω = (N : ℝ) • finiteSumOperator F_comp (tH_k ω) := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have hsum_s : ∑ i : Fin N, F_comp i (s_k ω) =
        (N : ℝ) • finiteSumOperator F_comp (s_k ω) := by
      rw [finiteSumOperator_def, smul_smul, mul_one_div_cancel hN_pos.ne', one_smul]
    have hsum_h : ∑ i : Fin N, F_comp i (tH_k ω) =
        (N : ℝ) • finiteSumOperator F_comp (tH_k ω) := by
      rw [finiteSumOperator_def, smul_smul, mul_one_div_cancel hN_pos.ne', one_smul]
    rw [hsum_s, hsum_h, ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  rw [hsum_g, smul_smul, one_div_mul_cancel hN_pos.ne', one_smul]

/-- Conditional expectation identity for the squared snapshot distance `‖s^{k+1} - t^*‖^2` given
`𝒢_k`. -/
theorem condExp_snapshot_sq_diff {m N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U) (lam₀ β P₁ w : ℝ)
    (hP₁ : 0 ≤ P₁)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    (t_star : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    P[fun ω ↦ ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
        t_star‖ ^ 2 | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
      fun ω ↦
        (aegvrEventA U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k).indicator
          (fun _ ↦ (1 : ℝ)) ω *
          ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω - t_star‖ ^ 2 +
        (aegvrEventA U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k)ᶜ.indicator
          (fun _ ↦ (1 : ℝ)) ω *
          (P₁ * ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
              t_star‖ ^ 2 +
            (1 - P₁) * ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω -
              t_star‖ ^ 2) := by
  have hNe : NeZero N := neZero_of_probMeasure_fin (P := P) ξ
  have h𝒢_le := aegvrSigmaG_le ξ ζ hξ hζ k
  have hA_meas :=
    measurableSet_aegvrEventA_sigmaG U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k
  have ht1_meas :=
    aegvrT_succ_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k
  have hsk_meas :=
    (aegvrS_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k).mono
      (aegvrFiltration_le_sigmaG ξ ζ hξ hζ k) le_rfl
  obtain ⟨Ct1, hCt1⟩ :=
    (exists_bound_aegvr_all U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1)).1
  obtain ⟨Csk, hCsk⟩ :=
    (exists_bound_aegvr_all U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k).2.1
  let A_k := aegvrEventA U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k
  let B_k : Set Ω := {ω | ζ k ω = true}
  let nt1 : Ω → ℝ := fun ω ↦
    ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω - t_star‖ ^ 2
  let nsk : Ω → ℝ := fun ω ↦
    ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - t_star‖ ^ 2
  have hnt1_meas : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] nt1 :=
    (measurable_norm_sub_sq _ ht1_meas measurable_const).stronglyMeasurable
  have hnsk_meas : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] nsk :=
    (measurable_norm_sub_sq _ hsk_meas measurable_const).stronglyMeasurable
  have hnt1_int : Integrable nt1 P :=
    integrable_norm_sub_sq (ht1_meas.mono h𝒢_le le_rfl) measurable_const ⟨Ct1, hCt1⟩
      ⟨_, fun _ ↦ le_rfl⟩
  have hnsk_int : Integrable nsk P :=
    integrable_norm_sub_sq (hsk_meas.mono h𝒢_le le_rfl) measurable_const ⟨Csk, hCsk⟩
      ⟨_, fun _ ↦ le_rfl⟩
  let f₁ : Ω → ℝ := fun ω ↦ A_k.indicator (fun _ ↦ (1 : ℝ)) ω * nt1 ω
  let g₁ : Ω → ℝ := fun ω ↦ A_kᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * nt1 ω
  let g₂ : Ω → ℝ := fun ω ↦ A_kᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * nsk ω
  have hf₁_meas : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] f₁ :=
    (stronglyMeasurable_const.indicator hA_meas).mul hnt1_meas
  have hg₁_meas : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] g₁ :=
    (stronglyMeasurable_const.indicator hA_meas.compl).mul hnt1_meas
  have hg₂_meas : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] g₂ :=
    (stronglyMeasurable_const.indicator hA_meas.compl).mul hnsk_meas
  have hind_bdd : ∀ S : Set Ω, ∀ᵐ ω ∂P, ‖S.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ (1 : ℝ) :=
    fun S ↦ ae_of_all P fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]
  have hf₁_int : Integrable f₁ P :=
    hnt1_int.bdd_mul ((stronglyMeasurable_const.indicator hA_meas).mono h𝒢_le).aestronglyMeasurable
      (hind_bdd A_k)
  have hg₁_int : Integrable g₁ P :=
    hnt1_int.bdd_mul
      ((stronglyMeasurable_const.indicator hA_meas.compl).mono h𝒢_le).aestronglyMeasurable
      (hind_bdd A_kᶜ)
  have hg₂_int : Integrable g₂ P :=
    hnsk_int.bdd_mul
      ((stronglyMeasurable_const.indicator hA_meas.compl).mono h𝒢_le).aestronglyMeasurable
      (hind_bdd A_kᶜ)
  have hB_meas : MeasurableSet[MeasurableSpace.comap (ζ k) inferInstance] B_k :=
    ⟨{true}, measurableSet_singleton true, rfl⟩
  let t₂ : Ω → ℝ := fun ω ↦ B_k.indicator (fun _ ↦ (1 : ℝ)) ω * g₁ ω
  let t₃ : Ω → ℝ := fun ω ↦ B_kᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * g₂ ω
  have ht₂_int : Integrable t₂ P :=
    hg₁_int.bdd_mul
      ((stronglyMeasurable_const.indicator hB_meas).mono (hζ k).comap_le).aestronglyMeasurable
      (hind_bdd B_k)
  have ht₃_int : Integrable t₃ P :=
    hg₂_int.bdd_mul
      ((stronglyMeasurable_const.indicator hB_meas.compl).mono
        (hζ k).comap_le).aestronglyMeasurable
      (hind_bdd B_kᶜ)
  have hsplit : (fun ω ↦ ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
      t_star‖ ^ 2) = f₁ + (t₂ + t₃) := by
    ext ω
    simp only [Pi.add_apply, f₁, t₂, t₃, g₁, g₂, nt1, nsk]
    rw [aegvrS_succ]
    have hmemA : ω ∈ A_k ↔
        w < ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ := Iff.rfl
    by_cases hA : ω ∈ A_k
    · have hw : w < ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ := hmemA.mp hA
      rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
      simp [hA]
    · have hw : ¬ (w < ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖) := mt hmemA.mpr hA
      rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim]
      by_cases hB : ζ k ω = true
      · have hB' : ω ∈ B_k := hB
        simp [hA, hB, hB']
      · have hB' : ω ∉ B_k := hB
        simp [hA, hB, hB']
  have hcond_add1 := condExp_add hf₁_int (ht₂_int.add ht₃_int) (aegvrSigmaG ξ ζ hξ hζ k)
  have hcond_add2 := condExp_add ht₂_int ht₃_int (aegvrSigmaG ξ ζ hξ hζ k)
  have hf₁_eq : P[f₁ | aegvrSigmaG ξ ζ hξ hζ k] = f₁ :=
    condExp_of_stronglyMeasurable h𝒢_le hf₁_meas hf₁_int
  have ht₂_eq := condExp_indicator_mul_of_indep (hζ k).comap_le h𝒢_le (hζ_indep k)
    hB_meas hg₁_meas hg₁_int
  have ht₃_eq := condExp_indicator_mul_of_indep (hζ k).comap_le h𝒢_le (hζ_indep k)
    hB_meas.compl hg₂_meas hg₂_int
  have hrealB : P.real B_k = P₁ := by
    rw [measureReal_def, hζ_bern k, ENNReal.toReal_ofReal hP₁]
  have hrealBc : P.real B_kᶜ = 1 - P₁ := by
    have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [measureReal_compl ((hζ k).comap_le B_k hB_meas), huniv, hrealB]
  filter_upwards [hcond_add1, hcond_add2, ht₂_eq, ht₃_eq] with ω ha1 ha2 h2 h3
  rw [hsplit]
  simp only [Pi.add_apply] at ha1 ha2 ⊢
  rw [ha1, ha2, hf₁_eq, h2, h3, hrealB, hrealBc]
  simp only [f₁, g₁, g₂, nt1, nsk]
  ring

end ConditionalExpectationHelpers

section Lemma41

private lemma stepsize_variation_and_tendsto {lam : ℕ → ℝ} {lamBar : ℝ}
    (hpos : ∀ k, 0 < lam k) (hbar : ∀ k, lam k ≤ lamBar)
    (hstep : ∀ k, lam (k + 1) ≤ (1 + aegvrEta k) * lam k) :
    Summable (fun k ↦ max (lam (k + 1) - lam k) 0) ∧
      Summable (fun k ↦ max (lam k - lam (k + 1)) 0) ∧
      Summable (fun k ↦ |lam (k + 1) - lam k|) ∧
      ∃ lam_inf ≥ 0, Tendsto lam atTop (𝓝 lam_inf) := by
  let pos : ℕ → ℝ := fun k ↦ max (lam (k + 1) - lam k) 0
  let neg : ℕ → ℝ := fun k ↦ max (lam k - lam (k + 1)) 0
  have hlamBar0 : 0 ≤ lamBar := (hpos 0).le.trans (hbar 0)
  have hpos_sum : Summable pos := by
    refine Summable.of_nonneg_of_le (fun k ↦ le_max_right _ _) (fun k ↦ ?_)
      (summable_aegvrEta.mul_left lamBar)
    have h1 : lam (k + 1) - lam k ≤ lamBar * aegvrEta k := by
      have h2 := mul_le_mul_of_nonneg_right (hbar k) (aegvrEta_pos k).le
      linarith [hstep k]
    exact max_le h1 (mul_nonneg hlamBar0 (aegvrEta_pos k).le)
  have hsplit : ∀ k, pos k - neg k = lam (k + 1) - lam k := fun k ↦ by
    dsimp only [pos, neg]
    rcases le_total (lam k) (lam (k + 1)) with hk | hk
    · rw [max_eq_left (sub_nonneg.mpr hk), max_eq_right (sub_nonpos.mpr hk), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr hk), max_eq_left (sub_nonneg.mpr hk)]; ring
  have hneg_sum : Summable neg := by
    refine summable_of_sum_range_le (fun k ↦ le_max_right _ _)
      (c := (∑' k, pos k) + lam 0) fun n ↦ ?_
    have hneg_eq : ∀ k, neg k = pos k - (lam (k + 1) - lam k) := fun k ↦ by linarith [hsplit k]
    simp_rw [hneg_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub lam n]
    have hle : ∑ k ∈ Finset.range n, pos k ≤ ∑' k, pos k :=
      hpos_sum.sum_le_tsum (Finset.range n) fun k _ ↦ le_max_right _ _
    linarith [hpos n]
  have habs_sum : Summable (fun k ↦ |lam (k + 1) - lam k|) := by
    have heq : (fun k ↦ |lam (k + 1) - lam k|) = fun k ↦ pos k + neg k := by
      ext k
      dsimp only [pos, neg]
      rcases le_total (lam k) (lam (k + 1)) with hk | hk
      · rw [abs_of_nonneg (sub_nonneg.mpr hk), max_eq_left (sub_nonneg.mpr hk),
          max_eq_right (sub_nonpos.mpr hk), add_zero]
      · rw [abs_of_nonpos (sub_nonpos.mpr hk), max_eq_right (sub_nonpos.mpr hk),
          max_eq_left (sub_nonneg.mpr hk), zero_add]
        ring
    exact heq ▸ hpos_sum.add hneg_sum
  have htel : ∀ k : ℕ, lam k = lam 0 + ∑ j ∈ Finset.range k, pos j - ∑ j ∈ Finset.range k, neg j :=
    fun k ↦ by
      have hsum : ∑ j ∈ Finset.range k, (pos j - neg j) = lam k - lam 0 := by
        simp_rw [hsplit]
        exact Finset.sum_range_sub lam k
      rw [Finset.sum_sub_distrib] at hsum
      linarith
  have hlim : Tendsto lam atTop (𝓝 (lam 0 + (∑' j, pos j) - (∑' j, neg j))) := by
    have ht := (tendsto_const_nhds (x := lam 0).add hpos_sum.hasSum.tendsto_sum_nat).sub
      hneg_sum.hasSum.tendsto_sum_nat
    exact ht.congr fun k ↦ (htel k).symm
  refine ⟨hpos_sum, hneg_sum, habs_sum, lam 0 + (∑' j, pos j) - (∑' j, neg j),
    ge_of_tendsto' hlim (fun k ↦ (hpos k).le), hlim⟩

/-- Stepsize positivity and upper bound `0 < λ_k ≤ \bar{λ}`, pathwise stepsize convergence
`λ_k → λ_∞ ≥ 0`, pathwise summability of total variation `∑_k |λ_{k+1} - λ_k| < ∞`, and
summability of expected positive and negative stepsize variations. -/
theorem lem41 {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β : ℝ} (hlam₀ : 0 < lam₀) (hβ : 0 < β) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j)) :
    (∀ ω,
      (∀ k, 0 < aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ∧
        aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ≤
          aegvrLambdaBar lam₀) ∧
      (∃ lam_inf ≥ 0, Tendsto
        (fun k ↦ aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        atTop (𝓝 lam_inf)) ∧
      Summable (fun k ↦
        |aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω|)) ∧
    Summable (fun k ↦ ∫ ω, max
      (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
        aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω) 0 ∂P) ∧
    Summable (fun k ↦ ∫ ω, max
      (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω) 0 ∂P) := by
  let lam := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  have hpos_le : ∀ k ω, 0 < lam k ω ∧ lam (k + 1) ω ≤ (1 + aegvrEta k) * lam k ω := fun k ω ↦
    aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ w ξ ζ k ω
  have hbar : ∀ k ω, lam k ω ≤ aegvrLambdaBar lam₀ := fun k ω ↦
    aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ w ξ ζ k ω
  have hpath : ∀ ω,
      (∀ k, 0 < lam k ω ∧ lam k ω ≤ aegvrLambdaBar lam₀) ∧
      (∃ lam_inf ≥ 0, Tendsto (fun k ↦ lam k ω) atTop (𝓝 lam_inf)) ∧
      Summable (fun k ↦ |lam (k + 1) ω - lam k ω|) := by
    intro ω
    obtain ⟨_, _, habs, hlim⟩ := stepsize_variation_and_tendsto (fun k ↦ (hpos_le k ω).1)
      (fun k ↦ hbar k ω) (fun k ↦ (hpos_le k ω).2)
    exact ⟨fun k ↦ ⟨(hpos_le k ω).1, hbar k ω⟩, hlim, habs⟩
  have hlam_meas : ∀ k, Measurable (lam k) := fun k ↦
    (aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ
      k).mono ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl
  have hlam_int : ∀ k, Integrable (lam k) P := fun k ↦
    Integrable.of_bound (hlam_meas k).aestronglyMeasurable (aegvrLambdaBar lam₀)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (hpos_le k ω).1.le]
        exact hbar k ω)
  have hpos_int : ∀ k, Integrable (fun ω ↦ max (lam (k + 1) ω - lam k ω) 0) P := fun k ↦
    ((hlam_int (k + 1)).sub (hlam_int k)).sup (integrable_const 0)
  have hE_pos_sum : Summable (fun k ↦ ∫ ω, max (lam (k + 1) ω - lam k ω) 0 ∂P) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun ω ↦ le_max_right _ _) (fun k ↦ ?_)
      (summable_aegvrEta.mul_left (aegvrLambdaBar lam₀))
    calc ∫ ω, max (lam (k + 1) ω - lam k ω) 0 ∂P
        ≤ ∫ _ω : Ω, aegvrLambdaBar lam₀ * aegvrEta k ∂P := by
          refine integral_mono (hpos_int k) (integrable_const _) fun ω ↦ ?_
          have h1 : lam (k + 1) ω - lam k ω ≤ aegvrLambdaBar lam₀ * aegvrEta k := by
            have h2 := mul_le_mul_of_nonneg_right (hbar k ω) (aegvrEta_pos k).le
            linarith [(hpos_le k ω).2]
          exact max_le h1 (mul_nonneg (aegvrLambdaBar_pos hlam₀).le (aegvrEta_pos k).le)
      _ = aegvrLambdaBar lam₀ * aegvrEta k := by simp
  have hE_neg_sum : Summable (fun k ↦ ∫ ω, max (lam k ω - lam (k + 1) ω) 0 ∂P) := by
    refine summable_of_sum_range_le
      (fun k ↦ integral_nonneg fun ω ↦ le_max_right _ _)
      (c := (∑' k, ∫ ω, max (lam (k + 1) ω - lam k ω) 0 ∂P) + lam₀) fun n ↦ ?_
    have hstep_int : ∀ k, ∫ ω, max (lam k ω - lam (k + 1) ω) 0 ∂P =
        (∫ ω, max (lam (k + 1) ω - lam k ω) 0 ∂P) +
          ((∫ ω, lam k ω ∂P) - ∫ ω, lam (k + 1) ω ∂P) := by
      intro k
      have hpt : (fun ω ↦ max (lam k ω - lam (k + 1) ω) 0) =
          (fun ω ↦ max (lam (k + 1) ω - lam k ω) 0) + (lam k - lam (k + 1)) := by
        ext ω
        simp only [Pi.add_apply, Pi.sub_apply]
        rcases le_total (lam k ω) (lam (k + 1) ω) with hk | hk
        · rw [max_eq_right (sub_nonpos.mpr hk), max_eq_left (sub_nonneg.mpr hk)]; ring
        · rw [max_eq_left (sub_nonneg.mpr hk), max_eq_right (sub_nonpos.mpr hk)]; ring
      have hadd := integral_add (hpos_int k) ((hlam_int k).sub (hlam_int (k + 1)))
      have hsub := integral_sub (hlam_int k) (hlam_int (k + 1))
      rw [hpt]
      exact hadd.trans (congrArg _ hsub)
    simp_rw [hstep_int, Finset.sum_add_distrib]
    have htel : ∑ k ∈ Finset.range n, ((∫ ω, lam k ω ∂P) - ∫ ω, lam (k + 1) ω ∂P) =
        (∫ ω, lam 0 ω ∂P) - ∫ ω, lam n ω ∂P :=
      Finset.sum_range_sub' (fun k ↦ ∫ ω, lam k ω ∂P) n
    have h0 : ∫ ω, lam 0 ω ∂P = lam₀ := by
      have heq : lam 0 = fun _ ↦ lam₀ :=
        funext (aegvrStep_zero U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ)
      rw [heq]; simp
    have hn : 0 ≤ ∫ ω, lam n ω ∂P := integral_nonneg fun ω ↦ (hpos_le n ω).1.le
    have hle : ∑ k ∈ Finset.range n, ∫ ω, max (lam (k + 1) ω - lam k ω) 0 ∂P ≤
        ∑' k, ∫ ω, max (lam (k + 1) ω - lam k ω) 0 ∂P :=
      hE_pos_sum.sum_le_tsum (Finset.range n) fun k _ ↦
        integral_nonneg fun ω ↦ le_max_right _ _
    linarith
  exact ⟨hpath, hE_pos_sum, hE_neg_sum⟩

end Lemma41

section Lemma42

private lemma prelocal_vector_ineq {m : ℕ}
    (tk sk tBar tHalf fHat t1 y Fsk ΔF_vec : EuclideanSpace ℝ (Fin m))
    (lamk β : ℝ) (hlamk : 0 < lamk) (hβ0 : 0 < β) (hβ1 : β < 1)
    (htBar : tBar = β • tk + (1 - β) • sk) (hfHat : fHat = Fsk + ΔF_vec)
    (hproj_y : ‖y - t1‖ ^ 2 ≤ ‖y - (tBar - lamk • fHat)‖ ^ 2 - ‖(tBar - lamk • fHat) - t1‖ ^ 2)
    (hopt : inner ℝ (tBar - lamk • Fsk - tHalf) (t1 - tHalf) ≤ 0) :
    ‖t1 - y‖ ^ 2 ≤
      β * ‖tk - y‖ ^ 2 + (1 - β) * ‖sk - y‖ ^ 2 -
      2 * lamk * inner ℝ (tHalf - y) fHat -
      (1 - β) * ‖t1 - tHalf‖ ^ 2 - (1 - β) * ‖sk - tHalf‖ ^ 2 -
      β * ‖tk - tHalf‖ ^ 2 + (lamk ^ 2 / β) * ‖ΔF_vec‖ ^ 2 := by
  have h1 : ‖t1 - y‖ ^ 2 ≤
      ‖tBar - y‖ ^ 2 - ‖t1 - tBar‖ ^ 2 + 2 * lamk * inner ℝ fHat (y - t1) := by
    have e1 : ‖y - t1‖ ^ 2 = ‖t1 - y‖ ^ 2 := norm_sub_rev y t1 ▸ rfl
    have e2 : ‖y - (tBar - lamk • fHat)‖ ^ 2 =
        ‖tBar - y‖ ^ 2 - 2 * lamk * inner ℝ fHat (tBar - y) + ‖lamk • fHat‖ ^ 2 := by
      have hs : y - (tBar - lamk • fHat) = lamk • fHat - (tBar - y) := by abel
      rw [hs, norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    have e3 : ‖(tBar - lamk • fHat) - t1‖ ^ 2 =
        ‖t1 - tBar‖ ^ 2 - 2 * lamk * inner ℝ fHat (tBar - t1) + ‖lamk • fHat‖ ^ 2 := by
      have hs : (tBar - lamk • fHat) - t1 = (tBar - t1) - lamk • fHat := by abel
      rw [hs, norm_sub_sq_real, norm_sub_rev tBar t1, inner_smul_right,
        real_inner_comm (tBar - t1) fHat]
      ring
    have ein : 2 * lamk * inner ℝ fHat (y - t1) =
        2 * lamk * inner ℝ fHat (tBar - t1) - 2 * lamk * inner ℝ fHat (tBar - y) := by
      have hs : y - t1 = (tBar - t1) - (tBar - y) := by abel
      rw [hs, inner_sub_right]
      ring
    linarith
  have hsplit_inner : 2 * lamk * inner ℝ fHat (y - t1) =
      -2 * lamk * inner ℝ (tHalf - y) fHat + 2 * lamk * inner ℝ fHat (tHalf - t1) := by
    have hs : y - t1 = (tHalf - t1) - (tHalf - y) := by abel
    rw [hs, inner_sub_right, real_inner_comm fHat (tHalf - y)]
    ring
  have hpred_opt : lamk * inner ℝ Fsk (tHalf - t1) ≤ inner ℝ (tBar - tHalf) (tHalf - t1) := by
    have hs1 : tBar - lamk • Fsk - tHalf = (tBar - tHalf) - lamk • Fsk := by abel
    have hs2 : t1 - tHalf = -(tHalf - t1) := by abel
    rw [hs1, hs2, inner_sub_left, inner_neg_right, inner_neg_right, inner_smul_left,
      RCLike.conj_to_real] at hopt
    linarith
  have hfHat_inner : lamk * inner ℝ fHat (tHalf - t1) ≤
      inner ℝ (tBar - tHalf) (tHalf - t1) + lamk * inner ℝ ΔF_vec (tHalf - t1) := by
    rw [hfHat, inner_add_left, mul_add]
    linarith
  have hnorm_id : -‖t1 - tBar‖ ^ 2 + 2 * inner ℝ (tBar - tHalf) (tHalf - t1) =
      -‖t1 - tHalf‖ ^ 2 - ‖tBar - tHalf‖ ^ 2 := by
    have hs : t1 - tBar = (t1 - tHalf) + (tHalf - tBar) := by abel
    have hcomm : inner ℝ (t1 - tHalf) (tHalf - tBar) = inner ℝ (tHalf - tBar) (t1 - tHalf) :=
      real_inner_comm _ _
    have hneg : inner ℝ (tHalf - tBar) (t1 - tHalf) = inner ℝ (tBar - tHalf) (tHalf - t1) := by
      have hs1 : tHalf - tBar = -(tBar - tHalf) := by abel
      have hs2 : t1 - tHalf = -(tHalf - t1) := by abel
      rw [hs1, hs2, inner_neg_left, inner_neg_right, neg_neg]
    rw [hs, norm_add_sq_real, norm_sub_rev tHalf tBar, hcomm, hneg]
    ring
  have hyoung : 2 * lamk * inner ℝ ΔF_vec (tHalf - t1) ≤
      β * ‖t1 - tHalf‖ ^ 2 + (lamk ^ 2 / β) * ‖ΔF_vec‖ ^ 2 := by
    set ΔF := ‖ΔF_vec‖
    have hcs : inner ℝ ΔF_vec (tHalf - t1) ≤ ΔF * ‖t1 - tHalf‖ := by
      simpa only [norm_sub_rev tHalf t1] using real_inner_le_norm ΔF_vec (tHalf - t1)
    have hsq : 0 ≤ (Real.sqrt β * ‖t1 - tHalf‖ - (lamk / Real.sqrt β) * ΔF) ^ 2 := sq_nonneg _
    have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    have hexp : (Real.sqrt β * ‖t1 - tHalf‖ - (lamk / Real.sqrt β) * ΔF) ^ 2 =
        β * ‖t1 - tHalf‖ ^ 2 + (lamk ^ 2 / β) * ΔF ^ 2 - 2 * lamk * (ΔF * ‖t1 - tHalf‖) := by
      rw [sub_sq, mul_pow, mul_pow, div_pow, Real.sq_sqrt hβ0.le]
      field_simp [hsb]
      ring
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * lamk)
    linarith
  have hconv_id : ∀ u : EuclideanSpace ℝ (Fin m),
      ‖tBar - u‖ ^ 2 = β * ‖tk - u‖ ^ 2 + (1 - β) * ‖sk - u‖ ^ 2 -
        β * (1 - β) * ‖tk - sk‖ ^ 2 := by
    intro u
    have hs1 : tBar - u = β • (tk - u) + (1 - β) • (sk - u) := by
      rw [htBar]
      ext j
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hs2 : ‖tk - sk‖ ^ 2 = ‖tk - u‖ ^ 2 + ‖sk - u‖ ^ 2 - 2 * inner ℝ (tk - u) (sk - u) := by
      have hd : tk - sk = (tk - u) - (sk - u) := by abel
      rw [hd, norm_sub_sq_real]
      ring
    rw [hs1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonneg (sub_pos.mpr hβ1).le, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hs2]
    ring
  have hconv_diff : ‖tBar - y‖ ^ 2 - ‖tBar - tHalf‖ ^ 2 =
      β * ‖tk - y‖ ^ 2 + (1 - β) * ‖sk - y‖ ^ 2 -
        β * ‖tk - tHalf‖ ^ 2 - (1 - β) * ‖sk - tHalf‖ ^ 2 := by
    linarith [hconv_id y, hconv_id tHalf]
  linarith

/-- Pathwise one-step inner-product and distance inequality for AEG-VR for every `y ∈ U`, `k : ℕ`,
and `ω : Ω`. -/
theorem lem42_pathwise {m N : ℕ} [NeZero N] {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) {lam₀ β : ℝ} (hlam₀ : 0 < lam₀)
    (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) (k : ℕ) (ω : Ω) :
    ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω - y‖ ^ 2 ≤
      β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - y‖ ^ 2 +
      (1 - β) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - y‖ ^ 2 -
      2 * aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω *
        inner ℝ (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - y)
          (aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω) -
      (1 - β) *
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
      (1 - β) *
        ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
      β *
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 +
      (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 / β) *
        ‖F_comp (ξ k ω)
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω) -
          F_comp (ξ k ω)
            (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)‖ ^ 2 := by
  let tk := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  let sk := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  let lamk := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  let tBar := aegvrTBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  let tHalf := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  let fHat := aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  let t1 := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω
  have hlamk_pos : 0 < lamk :=
    (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ k ω).1
  have ht1_eq : t1 = projU U hU.nonempty hU.isClosed hU.convex (tBar - lamk • fHat) :=
    aegvrT_succ U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  have ht1_mem : t1 ∈ U := ht1_eq ▸ projU_mem U hU.nonempty hU.isClosed hU.convex _
  have hproj_y : ‖y - t1‖ ^ 2 ≤
      ‖y - (tBar - lamk • fHat)‖ ^ 2 - ‖(tBar - lamk • fHat) - t1‖ ^ 2 := by
    have hp := lem21_norm_sq_le hU hy (tBar - lamk • fHat)
    rwa [← ht1_eq] at hp
  have hopt : inner ℝ (tBar - lamk • finiteSumOperator F_comp sk - tHalf) (t1 - tHalf) ≤ 0 :=
    lem21_inner_le_zero hU (tBar - lamk • finiteSumOperator F_comp sk) ht1_mem
  exact prelocal_vector_ineq tk sk tBar tHalf fHat t1 y
    (finiteSumOperator F_comp sk) (F_comp (ξ k ω) tHalf - F_comp (ξ k ω) sk)
    lamk β hlamk_pos hβ0 hβ1 rfl (add_sub_assoc _ _ _) hproj_y hopt

private lemma mbar_quad_split {lamk lam1 β ΔF stH MBar : ℝ}
    (hlamk : 0 < lamk) (hlam1 : 0 < lam1) (hβ0 : 0 < β) (hΔF : 0 ≤ ΔF)
    (hloc : lam1 * ΔF ≤ β * stH) (hcomp : (2 * lamk / β) * ΔF ^ 2 ≤ MBar) :
    (lamk ^ 2 / β) * ΔF ^ 2 ≤ β * stH ^ 2 + MBar * max (lamk - lam1) 0 := by
  have hloc_sq : (lam1 ^ 2 / β) * ΔF ^ 2 ≤ β * stH ^ 2 := by
    have hsq : (lam1 * ΔF) ^ 2 ≤ (β * stH) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlam1.le hΔF) hloc 2
    rw [mul_pow, mul_pow] at hsq
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ0]
    linarith
  have hlam_sq : lamk ^ 2 ≤ lam1 ^ 2 + 2 * lamk * max (lamk - lam1) 0 := by
    rcases le_total lamk lam1 with hle | hle
    · have h1 : lamk ^ 2 ≤ lam1 ^ 2 := pow_le_pow_left₀ hlamk.le hle 2
      have h2 : 0 ≤ 2 * lamk * max (lamk - lam1) 0 :=
        mul_nonneg (mul_nonneg two_pos.le hlamk.le) (le_max_right _ _)
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hle)]
      nlinarith
  have h1 : (lamk ^ 2 / β) * ΔF ^ 2 ≤
      (lam1 ^ 2 / β) * ΔF ^ 2 + ((2 * lamk / β) * ΔF ^ 2) * max (lamk - lam1) 0 := by
    have hmul : lamk ^ 2 * (ΔF ^ 2 / β) ≤
        (lam1 ^ 2 + 2 * lamk * max (lamk - lam1) 0) * (ΔF ^ 2 / β) :=
      mul_le_mul_of_nonneg_right hlam_sq (div_nonneg (sq_nonneg _) hβ0.le)
    have e1 : (lamk ^ 2 / β) * ΔF ^ 2 = lamk ^ 2 * (ΔF ^ 2 / β) := by ring
    have e2 : (lam1 ^ 2 / β) * ΔF ^ 2 + ((2 * lamk / β) * ΔF ^ 2) * max (lamk - lam1) 0 =
        (lam1 ^ 2 + 2 * lamk * max (lamk - lam1) 0) * (ΔF ^ 2 / β) := by ring
    rw [e1, e2]
    exact hmul
  have h2 : ((2 * lamk / β) * ΔF ^ 2) * max (lamk - lam1) 0 ≤ MBar * max (lamk - lam1) 0 :=
    mul_le_mul_of_nonneg_right hcomp (le_max_right _ _)
  linarith

private lemma lem42_pathwise_mbar {m N : ℕ} [NeZero N] {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 ≤ w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω - y‖ ^ 2 ≤
      β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - y‖ ^ 2 +
      (1 - β) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - y‖ ^ 2 -
      2 * aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω *
        inner ℝ (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - y)
          (aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω) -
      (1 - β) *
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
      (1 - 2 * β) *
        ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
      β *
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 +
      aegvrMBar L₀ L₁ α lam₀ β w *
        max (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω) 0 := by
  have hpre := lem42_pathwise hU F_comp t₀ hlam₀ hβ0 hβ1 w ξ ζ hy k ω
  have hloc := aegvr_local_component_control U hU.nonempty hU.isClosed hU.convex F_comp t₀
    lam₀ hβ0 w ξ ζ k ω
  rw [norm_sub_rev (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)]
    at hloc
  have hcomp := aegvr_vr_component_bound hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hw ξ ζ hk ω
  have hlamk := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w
    ξ ζ k ω).1
  have hlam1 := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w
    ξ ζ (k + 1) ω).1
  have herr := mbar_quad_split hlamk hlam1 hβ0 (norm_nonneg _) hloc hcomp
  linarith

/-- Conditional expectation one-step Lyapunov descent inequality for AEG-VR for every
`t_star ∈ viSolSet U (finiteSumOperator F_comp)` and `k ≥ 1`. -/
theorem lem42 {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 ≤ w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    {t_star : EuclideanSpace ℝ (Fin m)}
    (ht_star : t_star ∈ viSolSet U (finiteSumOperator F_comp))
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
        t_star‖ ^ 2 | aegvrFiltration ξ ζ hξ hζ k] ≤ᵐ[P]
      fun ω ↦
        β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            t_star‖ ^ 2 +
          (1 - β) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            t_star‖ ^ 2 -
          2 * μ * aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω *
            Metric.infDist
              (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
              (viSolSet U (finiteSumOperator F_comp)) ^ p -
          (1 - β) * P[fun ω' ↦
            ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω' -
              aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω'‖ ^ 2 |
            aegvrFiltration ξ ζ hξ hζ k] ω -
          (1 - 2 * β) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
          β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 +
          aegvrMBar L₀ L₁ α lam₀ β w *
            P[fun ω' ↦ max
              (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω' -
                aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω')
              0 | aegvrFiltration ξ ζ hξ hζ k] ω := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  have hℱ_le := (aegvrFiltration ξ ζ hξ hζ).le k
  have hmem := aegvr_mem_U U hU.nonempty hU.isClosed hU.convex F_comp ht₀ lam₀ β w ξ ζ
  let t_k := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  let s_k := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  let lam_k := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  let tH_k := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  let fH_k := aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  let t_1 := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)
  let lam_1 := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)
  have ht_meas := aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
    hξ hζ k
  have hs_meas := aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
    hξ hζ k
  have hlam_meas := aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
    ξ ζ hξ hζ k
  have htHalf_meas := aegvrTHalf_measurable U hU.nonempty hU.isClosed hU.convex
    F_comp hFc ht₀ lam₀ β w ξ ζ hξ hζ k
  have ht1_meas : Measurable t_1 :=
    (aegvrT_succ_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ hξ hζ
      k).mono (aegvrSigmaG_le ξ ζ hξ hζ k) le_rfl
  have hlam1_meas : Measurable lam_1 :=
    (aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ hξ hζ
      (k + 1)).mono ((aegvrFiltration ξ ζ hξ hζ).le (k + 1)) le_rfl
  have hfHat_meas : Measurable fH_k :=
    (aegvrFHat_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
      ξ ζ hξ hζ k).mono (aegvrSigmaG_le ξ ζ hξ hζ k) le_rfl
  obtain ⟨hb_t, hb_s, _, hb_h, hb_f⟩ :=
    exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  have hb_t1 :=
    (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)).1
  let f_lhs : Ω → ℝ := fun ω ↦ ‖t_1 ω - t_star‖ ^ 2
  let f_tk : Ω → ℝ := fun ω ↦ ‖t_k ω - t_star‖ ^ 2
  let f_sk : Ω → ℝ := fun ω ↦ ‖s_k ω - t_star‖ ^ 2
  let Y : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ (-2 * lam_k ω) • (tH_k ω - t_star)
  let f_inn : Ω → ℝ := fun ω ↦ inner ℝ (Y ω) (fH_k ω)
  let f_t1h : Ω → ℝ := fun ω ↦ ‖t_1 ω - tH_k ω‖ ^ 2
  let f_sh : Ω → ℝ := fun ω ↦ ‖s_k ω - tH_k ω‖ ^ 2
  let f_th : Ω → ℝ := fun ω ↦ ‖t_k ω - tH_k ω‖ ^ 2
  let f_dlam : Ω → ℝ := fun ω ↦ max (lam_k ω - lam_1 ω) 0
  have hY_meas : Measurable[aegvrFiltration ξ ζ hξ hζ k] Y :=
    (measurable_const.mul hlam_meas).smul (htHalf_meas.sub measurable_const)
  have hY_bdd : ∃ C, ∀ ω, ‖Y ω‖ ≤ C := by
    obtain ⟨Ch, hCh⟩ := hb_h
    refine ⟨2 * aegvrLambdaBar lam₀ * (max Ch 0 + ‖t_star‖), fun ω ↦ ?_⟩
    have hlam_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω).1
    have hlam_bar := aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω
    have hnorm : ‖-2 * lam_k ω‖ = 2 * lam_k ω := by
      rw [Real.norm_of_nonpos (by linarith : -2 * lam_k ω ≤ 0)]
      ring
    rw [norm_smul, hnorm]
    exact mul_le_mul (by linarith) ((norm_sub_le _ _).trans
      (add_le_add ((hCh ω).trans (le_max_left _ _)) le_rfl)) (norm_nonneg _)
      (mul_nonneg two_pos.le (aegvrLambdaBar_pos hlam₀).le)
  have hf_lhs_int : Integrable f_lhs P :=
    integrable_norm_sub_sq ht1_meas measurable_const hb_t1 ⟨_, fun _ ↦ le_rfl⟩
  have hf_tk_meas : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] f_tk :=
    (measurable_norm_sub_sq _ ht_meas measurable_const).stronglyMeasurable
  have hf_sk_meas : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] f_sk :=
    (measurable_norm_sub_sq _ hs_meas measurable_const).stronglyMeasurable
  have hf_sh_meas : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] f_sh :=
    (measurable_norm_sub_sq _ hs_meas htHalf_meas).stronglyMeasurable
  have hf_th_meas : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] f_th :=
    (measurable_norm_sub_sq _ ht_meas htHalf_meas).stronglyMeasurable
  have hf_tk_int : Integrable f_tk P :=
    integrable_norm_sub_sq (ht_meas.mono hℱ_le le_rfl) measurable_const hb_t ⟨_, fun _ ↦ le_rfl⟩
  have hf_sk_int : Integrable f_sk P :=
    integrable_norm_sub_sq (hs_meas.mono hℱ_le le_rfl) measurable_const hb_s ⟨_, fun _ ↦ le_rfl⟩
  have hf_sh_int : Integrable f_sh P :=
    integrable_norm_sub_sq (hs_meas.mono hℱ_le le_rfl) (htHalf_meas.mono hℱ_le le_rfl) hb_s hb_h
  have hf_th_int : Integrable f_th P :=
    integrable_norm_sub_sq (ht_meas.mono hℱ_le le_rfl) (htHalf_meas.mono hℱ_le le_rfl) hb_t hb_h
  have hf_t1h_int : Integrable f_t1h P :=
    integrable_norm_sub_sq ht1_meas (htHalf_meas.mono hℱ_le le_rfl) hb_t1 hb_h
  have hf_dlam_int : Integrable f_dlam P := by
    refine Integrable.of_bound
      (((hlam_meas.mono hℱ_le le_rfl).sub hlam1_meas).max measurable_const).aestronglyMeasurable
      (aegvrLambdaBar lam₀) (ae_of_all P fun ω ↦ ?_)
    have h1 := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
      (k + 1) ω).1
    have h2 := aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
      k ω
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (aegvrLambdaBar_pos hlam₀).le
  have hf_inn_int : Integrable f_inn P := by
    obtain ⟨CY, hCY⟩ := hY_bdd
    obtain ⟨Cf, hCf⟩ := hb_f
    refine Integrable.of_bound
      (measurable_inner_at mΩ (hY_meas.mono hℱ_le le_rfl) hfHat_meas).aestronglyMeasurable
      (max CY 0 * max Cf 0) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hCY ω).trans (le_max_left _ _)) ((hCf ω).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  let g_rhs : Ω → ℝ :=
    (β • f_tk + (1 - β) • f_sk + f_inn) - (1 - β) • f_t1h - (1 - 2 * β) • f_sh -
      β • f_th + aegvrMBar L₀ L₁ α lam₀ β w • f_dlam
  have hg_rhs_int : Integrable g_rhs P :=
    (((((((hf_tk_int.smul β).add (hf_sk_int.smul (1 - β))).add hf_inn_int).sub
      (hf_t1h_int.smul (1 - β))).sub (hf_sh_int.smul (1 - 2 * β))).sub
      (hf_th_int.smul β)).add (hf_dlam_int.smul (aegvrMBar L₀ L₁ α lam₀ β w)))
  have hle_pt : f_lhs ≤ᵐ[P] g_rhs := ae_of_all P fun ω ↦ by
    have hp := lem42_pathwise_mbar hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hβ1 hw ξ ζ ht_star.1 hk ω
    have hinn_eq : f_inn ω = -2 * lam_k ω * inner ℝ (tH_k ω - t_star) (fH_k ω) := by
      simp only [f_inn, Y, inner_smul_left, RCLike.conj_to_real]
    simp only [g_rhs, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f_lhs, f_tk, f_sk,
      f_t1h, f_sh, f_th, f_dlam]
    linarith
  have hmono := condExp_mono hf_lhs_int hg_rhs_int hle_pt (m := aegvrFiltration ξ ζ hξ hζ k)
  have hlin1 := condExp_add
    ((((((hf_tk_int.smul β).add (hf_sk_int.smul (1 - β))).add hf_inn_int).sub
      (hf_t1h_int.smul (1 - β))).sub (hf_sh_int.smul (1 - 2 * β))).sub (hf_th_int.smul β))
    (hf_dlam_int.smul (aegvrMBar L₀ L₁ α lam₀ β w)) (aegvrFiltration ξ ζ hξ hζ k)
  have hlin2 := condExp_sub
    (((((hf_tk_int.smul β).add (hf_sk_int.smul (1 - β))).add hf_inn_int).sub
      (hf_t1h_int.smul (1 - β))).sub (hf_sh_int.smul (1 - 2 * β)))
    (hf_th_int.smul β) (aegvrFiltration ξ ζ hξ hζ k)
  have hlin3 := condExp_sub
    ((((hf_tk_int.smul β).add (hf_sk_int.smul (1 - β))).add hf_inn_int).sub
      (hf_t1h_int.smul (1 - β)))
    (hf_sh_int.smul (1 - 2 * β)) (aegvrFiltration ξ ζ hξ hζ k)
  have hlin4 := condExp_sub
    (((hf_tk_int.smul β).add (hf_sk_int.smul (1 - β))).add hf_inn_int)
    (hf_t1h_int.smul (1 - β)) (aegvrFiltration ξ ζ hξ hζ k)
  have hlin5 := condExp_add
    ((hf_tk_int.smul β).add (hf_sk_int.smul (1 - β)))
    hf_inn_int (aegvrFiltration ξ ζ hξ hζ k)
  have hlin6 := condExp_add
    (hf_tk_int.smul β) (hf_sk_int.smul (1 - β)) (aegvrFiltration ξ ζ hξ hζ k)
  have hs1 : P[β • f_tk | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      β • P[f_tk | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs2 : P[(1 - β) • f_sk | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      (1 - β) • P[f_sk | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs3 : P[(1 - β) • f_t1h | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      (1 - β) • P[f_t1h | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs4 : P[(1 - 2 * β) • f_sh | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      (1 - 2 * β) • P[f_sh | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs5 : P[β • f_th | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      β • P[f_th | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs6 : P[aegvrMBar L₀ L₁ α lam₀ β w • f_dlam | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      aegvrMBar L₀ L₁ α lam₀ β w • P[f_dlam | aegvrFiltration ξ ζ hξ hζ k] :=
    condExp_smul _ _ _
  have hsm1 : P[f_tk | aegvrFiltration ξ ζ hξ hζ k] = f_tk :=
    condExp_of_stronglyMeasurable hℱ_le hf_tk_meas hf_tk_int
  have hsm2 : P[f_sk | aegvrFiltration ξ ζ hξ hζ k] = f_sk :=
    condExp_of_stronglyMeasurable hℱ_le hf_sk_meas hf_sk_int
  have hsm3 : P[f_sh | aegvrFiltration ξ ζ hξ hζ k] = f_sh :=
    condExp_of_stronglyMeasurable hℱ_le hf_sh_meas hf_sh_int
  have hsm4 : P[f_th | aegvrFiltration ξ ζ hξ hζ k] = f_th :=
    condExp_of_stronglyMeasurable hℱ_le hf_th_meas hf_th_int
  have hinn_cond := condExp_inner_aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀
    lam₀ β w ξ ζ hξ hζ hξ_indep hξ_unif k hY_meas hY_bdd
  filter_upwards [hmono, hlin1, hlin2, hlin3, hlin4, hlin5, hlin6,
    hs1, hs2, hs3, hs4, hs5, hs6, hinn_cond] with ω
    hm ha1 ha2 ha3 ha4 ha5 ha6 h_s1 h_s2 h_s3 h_s4 h_s5 h_s6 hi
  have hqs := hsol.quasiSharp.mul_infDist_rpow_le_inner (hmem k ω).2.2 ht_star
  have hlam_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
    w ξ ζ k ω).1
  have hinn_bound : inner ℝ (Y ω) (finiteSumOperator F_comp (tH_k ω)) ≤
      -2 * μ * lam_k ω * Metric.infDist (tH_k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p := by
    have heq1 : inner ℝ (Y ω) (finiteSumOperator F_comp (tH_k ω)) =
        (-2 * lam_k ω) * inner ℝ (finiteSumOperator F_comp (tH_k ω)) (tH_k ω - t_star) := by
      simp only [Y, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm]
    rw [heq1]
    have hmul := mul_le_mul_of_nonpos_left hqs (by linarith : -2 * lam_k ω ≤ 0)
    have hrw : -2 * lam_k ω *
        (μ * Metric.infDist (tH_k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p) =
        -2 * μ * lam_k ω *
        Metric.infDist (tH_k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p := by ring
    exact hmul.trans_eq hrw
  have hi' : P[f_inn | aegvrFiltration ξ ζ hξ hζ k] ω ≤
      -2 * μ * lam_k ω * Metric.infDist (tH_k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p :=
    hi.trans_le hinn_bound
  simp only [Pi.add_apply, Pi.sub_apply] at hm ha1 ha2 ha3 ha4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha5 ha6 h_s1 h_s2
  simp only [Pi.smul_apply, smul_eq_mul] at h_s3 h_s4 h_s5 h_s6
  rw [ha1, ha2, ha3, ha4, ha5, ha6, h_s1, h_s2, h_s3, h_s4, h_s5, h_s6,
    hsm1, hsm2, hsm3, hsm4] at hm
  simp only [f_lhs, f_tk, f_sk, f_t1h, f_sh, f_th, f_dlam] at hm ⊢
  linarith

end Lemma42

section Lemma43

private lemma one_add_mul_R_lt_w {lam₀ β w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w) :
    (1 + β) * aegvrR lam₀ β w < w := by
  have hdenom : 0 < 1 - β - β ^ 2 := by nlinarith
  have hR : aegvrR lam₀ β w = β * w + Real.sqrt (aegvrLambdaBar lam₀) := rfl
  rw [hR]
  have hmul := mul_lt_mul_of_pos_left hw_cond hdenom
  have heq : (1 - β - β ^ 2) * (((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀)) =
      (1 + β) * Real.sqrt (aegvrLambdaBar lam₀) := by
    field_simp [hdenom.ne']
  linarith

/-- Positivity of the safeguard threshold `w` when `w > ((1 + β) / (1 - β - β^2)) √\bar{λ}`. -/
lemma w_pos_of_cond {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w) :
    0 < w := by
  have hdenom : 0 < 1 - β - β ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (aegvrLambdaBar lam₀) :=
    Real.sqrt_pos.mpr (aegvrLambdaBar_pos hlam₀)
  have hnonneg : 0 ≤ ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) := by
    positivity
  linarith

/-- Pointwise domination of the safeguard event indicator by negative stepsize variation. -/
lemma indicator_aegvrEventA_le {m N : ℕ} [NeZero N] {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    (aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k).indicator
        (fun _ ↦ (1 : ℝ)) ω ≤
      (β * aegvrMBar L₀ L₁ α lam₀ β w / (2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2)) *
        max (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω) 0 := by
  have hw0 : 0 ≤ w := (w_pos_of_cond hlam₀ hβ0 hβ1 hw_cond).le
  have hgap : 0 < w - (1 + β) * aegvrR lam₀ β w :=
    sub_pos.mpr (one_add_mul_R_lt_w hβ0 hβ1 hw_cond)
  have hM0 : 0 ≤ aegvrMBar L₀ L₁ α lam₀ β w := aegvrMBar_nonneg L₀ L₁ α lam₀ hβ0 w
  set C_A : ℝ := β * aegvrMBar L₀ L₁ α lam₀ β w / (2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2)
  have hCA0 : 0 ≤ C_A := by positivity
  set dlam : ℝ := max (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
    aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω) 0
  have hdlam0 : 0 ≤ dlam := le_max_right _ _
  by_cases hA : ω ∈ aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  · rw [indicator_of_mem hA]
    have hw_lt : w < ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
        aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ := hA
    have htb := aegvr_threshold_bound hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hw0 ξ ζ hk ω
    have hlt : w - (1 + β) * aegvrR lam₀ β w <
        Real.sqrt (β * aegvrMBar L₀ L₁ α lam₀ β w / 2) * Real.sqrt dlam := by linarith
    have hsq : (w - (1 + β) * aegvrR lam₀ β w) ^ 2 <
        (β * aegvrMBar L₀ L₁ α lam₀ β w / 2) * dlam := by
      have h1 := pow_lt_pow_left₀ hlt hgap.le two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hdlam0] at h1
      exact h1
    have hden_pos : 0 < 2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2 := by positivity
    have h2 : 2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2 <
        (β * aegvrMBar L₀ L₁ α lam₀ β w) * dlam := by linarith
    have hdiv : 1 < C_A * dlam := by
      rw [← sub_pos] at h2 ⊢
      have heq : C_A * dlam - 1 =
          ((β * aegvrMBar L₀ L₁ α lam₀ β w) * dlam -
            2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2) /
            (2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2) := by
        dsimp only [C_A]
        field_simp [hden_pos.ne']
      rw [heq]
      exact div_pos h2 hden_pos
    exact hdiv.le
  · rw [indicator_of_notMem hA]
    exact mul_nonneg hCA0 hdlam0

/-- Under `w > ((1 + β) / (1 - β - β^2)) √\bar{λ}`, the safeguard event
`A_k = {‖t^{k+1} - s^k‖ > w}` occurs only finitely many times almost surely, and its indicator
series is almost surely summable. -/
theorem lem_finite_threshold {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ω ∉ aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k) ∧
    (∀ᵐ ω ∂P, Summable (fun k ↦
      (aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k).indicator
        (fun _ ↦ (1 : ℝ)) ω)) := by
  have hsum_all : ∀ ω, Summable (fun k ↦
      (aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k).indicator
        (fun _ ↦ (1 : ℝ)) ω) := by
    intro ω
    obtain ⟨_, _, habs, _⟩ := stepsize_variation_and_tendsto
      (fun k ↦ (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
        k ω).1)
      (fun k ↦ aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
        k ω)
      (fun k ↦ (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
        k ω).2)
    have hdlam_sum : Summable (fun k ↦
        max (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω) 0) := by
      refine Summable.of_nonneg_of_le (fun k ↦ le_max_right _ _) (fun k ↦ ?_) habs
      rw [abs_sub_comm]
      exact max_le (le_abs_self _) (abs_nonneg _)
    set C_A : ℝ := β * aegvrMBar L₀ L₁ α lam₀ β w / (2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun k ↦ indicator_aegvrEventA_le hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hβ1 hw_cond ξ ζ
        (by omega : 1 ≤ k + 1) ω)
      (((summable_nat_add_iff 1).mpr hdlam_sum).mul_left C_A)
  refine ⟨ae_of_all P fun ω ↦ ?_, ae_of_all P hsum_all⟩
  have hzero := (hsum_all ω).tendsto_atTop_zero
  refine ((tendsto_order.mp hzero).2 (1 / 2 : ℝ) (by norm_num)).mono fun k hk hmem ↦ ?_
  rw [indicator_of_mem hmem] at hk
  linarith

end Lemma43

section Theorem41

/-- Uniform pathwise bound on `‖t^{k+1}(ω) - s^k(ω)‖` for `k ≥ 1`. -/
lemma aegvr_succ_sub_s_le {m N : ℕ} [NeZero N] {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hw : 0 ≤ w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
        aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤
      (1 + β) * aegvrR lam₀ β w +
        Real.sqrt (β * aegvrMBar L₀ L₁ α lam₀ β w * aegvrLambdaBar lam₀ / 2) := by
  have htb := aegvr_threshold_bound hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hw ξ ζ hk ω
  have hmax_le : max (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
      aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω) 0 ≤
      aegvrLambdaBar lam₀ := by
    refine max_le ?_ (aegvrLambdaBar_pos hlam₀).le
    have hpos1 := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w
      ξ ζ (k + 1) ω).1
    have hbar := aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w
      ξ ζ k ω
    linarith
  have hbm : 0 ≤ β * aegvrMBar L₀ L₁ α lam₀ β w / 2 :=
    div_nonneg (mul_nonneg hβ0.le (aegvrMBar_nonneg L₀ L₁ α lam₀ hβ0 w)) (by norm_num)
  refine htb.trans (add_le_add le_rfl ?_)
  calc Real.sqrt (β * aegvrMBar L₀ L₁ α lam₀ β w / 2) * Real.sqrt (max _ 0)
      ≤ Real.sqrt (β * aegvrMBar L₀ L₁ α lam₀ β w / 2) * Real.sqrt (aegvrLambdaBar lam₀) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmax_le) (Real.sqrt_nonneg _)
    _ = Real.sqrt (β * aegvrMBar L₀ L₁ α lam₀ β w * aegvrLambdaBar lam₀ / 2) := by
        rw [← Real.sqrt_mul hbm]
        congr 1; ring

end Theorem41

end Papers.arxiv_2610_14839


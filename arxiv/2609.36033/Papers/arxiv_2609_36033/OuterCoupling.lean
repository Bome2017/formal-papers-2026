module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36033.DualOHMIdentity

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Sup

/-!
# Moment Bounds and Product-Space Independent Coupling for Stochastic Dual-OHM

This module proves the `L²`-integrability and second-moment bounds for `sDualOHM`, defines the
deterministic mean map `meanMap`, and builds the product-space independent-copy coupling (`copyMap`
and `copySigma`) used in the outer convergence analysis of Yoon and Loizou, *Dual-Anchor
Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding* (`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.memLp_sDualOHM`,
  `Papers.arxiv_2609_36033.iterate_moment_bound`,
  `Papers.arxiv_2609_36033.iterate_moment_bound_exp`: second-moment bounds for `sDualOHM`.
- `Papers.arxiv_2609_36033.meanMap`, `Papers.arxiv_2609_36033.meanMap_def`: deterministic
  mean map $S_k(u) = \mathbb{E}[T_k(u)]$.
- `Papers.arxiv_2609_36033.copyMap`, `Papers.arxiv_2609_36033.copySigma`: single-coordinate
  independent-copy operator and $\sigma$-algebra family on $\Omega \times \Omega$.

## Source correspondence

- `eq:iterate-moment-bound` (`sections/appendix.tex`): `iterate_moment_bound`,
  `iterate_moment_bound_exp`.
- `eq:app-centered-variance`, `eq:app-mean-map-pointwise`, `eq:app-replacement-step`
  (`sections/appendix.tex`): `centered_variance_le`, `meanMap_pointwise_le`,
  `replacement_step_k_plus_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_36033

/-! ### Independence, Tonelli/Fubini Composition, and `L²` Helpers -/

section Helpers

/-- For an independent family `(m k)_{k < M}`, the prefix supremum `⨆ i < t, m i` is
independent of `m t` whenever `t < M`. -/
lemma indep_prefix_of_iIndep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    (hm : ∀ k < M, m k ≤ mΩ) (hindep : iIndep (fun k : Fin M ↦ m k) P)
    {t : ℕ} (ht : t < M) :
    Indep (⨆ i < t, m i) (m t) P := by
  let S : Set (Fin M) := {i : Fin M | (i : ℕ) < t}
  let T : Set (Fin M) := {⟨t, ht⟩}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hiS hiT
    simp only [Set.mem_ofPred_eq, S] at hiS
    simp only [Set.mem_singleton_iff, T] at hiT
    subst hiT
    exact Nat.lt_irrefl t hiS
  have hInd := indep_iSup_of_disjoint (fun i : Fin M ↦ hm i.1 i.2) hindep hST
  have hle1 : (⨆ i < t, m i) ≤ ⨆ i ∈ S, m i := by
    refine iSup₂_le fun i hi ↦ ?_
    have hiM : i < M := lt_trans hi ht
    exact le_iSup₂ (f := fun (j : Fin M) (_ : j ∈ S) ↦ m j) ⟨i, hiM⟩ hi
  have hle2 : m t ≤ ⨆ i ∈ T, m i :=
    le_iSup₂ (f := fun (j : Fin M) (_ : j ∈ T) ↦ m j) ⟨t, ht⟩ (Set.mem_singleton _)
  exact indep_of_indep_of_le hInd hle1 hle2

private lemma lintegral_comp_prodMk_of_indep {Ω α β : Type*} {m mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ mΩ) {X : Ω → α} {Y : Ω → β} (hX : Measurable[m] X) (hY : Measurable Y)
    (hindep : Indep (mβ.comap Y) m P) {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (X ω, Y ω) ∂P = ∫⁻ ω, (∫⁻ ω', g (X ω, Y ω') ∂P) ∂P := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX'.prodMk hY
  have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    hm hX hY hindep (A := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hprod
  have hg_right : Measurable (fun u ↦ ∫⁻ y, g (u, y) ∂(P.map Y)) := hg.lintegral_prod_right'
  have h_inner : ∀ u, ∫⁻ y, g (u, y) ∂(P.map Y) = ∫⁻ ω', g (u, Y ω') ∂P := fun u ↦
    lintegral_map (hg.comp (measurable_const.prodMk measurable_id)) hY
  have hg_right' : Measurable (fun u ↦ ∫⁻ ω', g (u, Y ω') ∂P) := by
    simpa only [h_inner] using hg_right
  calc
    ∫⁻ ω, g (X ω, Y ω) ∂P = ∫⁻ p, g p ∂(P.map fun ω ↦ (X ω, Y ω)) :=
      (lintegral_map hg hXY).symm
    _ = ∫⁻ p, g p ∂((P.map X).prod (P.map Y)) := by rw [hprod]
    _ = ∫⁻ u, (∫⁻ y, g (u, y) ∂(P.map Y)) ∂(P.map X) := lintegral_prod g hg.aemeasurable
    _ = ∫⁻ u, (∫⁻ ω', g (u, Y ω') ∂P) ∂(P.map X) := by simp_rw [h_inner]
    _ = ∫⁻ ω, (∫⁻ ω', g (X ω, Y ω') ∂P) ∂P := lintegral_map hg_right' hX'

/-- Disintegration of `∫⁻ ω, g (X ω, ω) ∂P` when `X` is `m_past`-measurable and `m_past` is
independent of `m_k`. -/
lemma lintegral_comp_of_indep {Ω α : Type*} {m_past m_k mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} {P : Measure Ω} [IsFiniteMeasure P]
    (hm_past : m_past ≤ mΩ) (hm_k : m_k ≤ mΩ) (hindep : Indep m_past m_k P)
    {X : Ω → α} (hX : Measurable[m_past] X)
    {g : α × Ω → ℝ≥0∞} (hg : @Measurable (α × Ω) ℝ≥0∞ (mα.prod m_k) inferInstance g) :
    ∫⁻ ω, g (X ω, ω) ∂P = ∫⁻ ω, (∫⁻ ω', g (X ω, ω') ∂P) ∂P := by
  have hY : @Measurable Ω Ω mΩ m_k id := measurable_id.mono hm_k le_rfl
  have hindep' : Indep (m_k.comap (id : Ω → Ω)) m_past P := by
    simpa [MeasurableSpace.comap_id] using hindep.symm
  exact @lintegral_comp_prodMk_of_indep Ω α Ω m_past mΩ mα m_k P _ hm_past X id hX hY
    hindep' g hg

private lemma integral_comp_prodMk_of_indep {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ mΩ) {X : Ω → α} {Y : Ω → β} (hX : Measurable[m] X) (hY : Measurable Y)
    (hindep : Indep (mβ.comap Y) m P) {f : α × β → E} (hf : StronglyMeasurable f)
    (hint : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    Integrable (fun ω ↦ ∫ ω', f (X ω, Y ω') ∂P) P ∧
      ∫ ω, f (X ω, Y ω) ∂P = ∫ ω, (∫ ω', f (X ω, Y ω') ∂P) ∂P := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX'.prodMk hY
  have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    hm hX hY hindep (A := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hprod
  have hf_int : Integrable f ((P.map X).prod (P.map Y)) := by
    rw [← hprod, integrable_map_measure hf.aestronglyMeasurable hXY.aemeasurable]
    exact hint
  have h_inner : ∀ u, ∫ y, f (u, y) ∂(P.map Y) = ∫ ω', f (u, Y ω') ∂P := fun u ↦
    integral_map hY.aemeasurable
      (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hg_sm : StronglyMeasurable fun u ↦ ∫ ω', f (u, Y ω') ∂P := by
    simpa only [h_inner] using hf.integral_prod_right' (ν := P.map Y)
  have hg_int_X : Integrable (fun u ↦ ∫ ω', f (u, Y ω') ∂P) (P.map X) := by
    simpa only [h_inner] using hf_int.integral_prod_left
  refine ⟨(integrable_map_measure hg_sm.aestronglyMeasurable hX'.aemeasurable).mp hg_int_X, ?_⟩
  calc
    ∫ ω, f (X ω, Y ω) ∂P = ∫ p, f p ∂(P.map fun ω ↦ (X ω, Y ω)) :=
      (integral_map hXY.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂((P.map X).prod (P.map Y)) := by rw [hprod]
    _ = ∫ u, (∫ y, f (u, y) ∂(P.map Y)) ∂(P.map X) := integral_prod f hf_int
    _ = ∫ u, (∫ ω', f (u, Y ω') ∂P) ∂(P.map X) := by simp_rw [h_inner]
    _ = ∫ ω, (∫ ω', f (X ω, Y ω') ∂P) ∂P :=
      integral_map hX'.aemeasurable hg_sm.aestronglyMeasurable

/-- Integrability and Fubini factorization of `∫ ω, f (X ω, ω) ∂P` when `X` is
`m_past`-measurable and `m_past` is independent of `m_k`. -/
lemma integral_comp_of_indep {Ω α E : Type*} {m_past m_k mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P]
    (hm_past : m_past ≤ mΩ) (hm_k : m_k ≤ mΩ) (hindep : Indep m_past m_k P)
    {X : Ω → α} (hX : Measurable[m_past] X)
    {f : α × Ω → E} (hf : StronglyMeasurable[mα.prod m_k] f)
    (hint : Integrable (fun ω ↦ f (X ω, ω)) P) :
    Integrable (fun ω ↦ ∫ ω', f (X ω, ω') ∂P) P ∧
      ∫ ω, f (X ω, ω) ∂P = ∫ ω, (∫ ω', f (X ω, ω') ∂P) ∂P := by
  have hY : @Measurable Ω Ω mΩ m_k id := measurable_id.mono hm_k le_rfl
  have hindep' : Indep (m_k.comap (id : Ω → Ω)) m_past P := by
    simpa [MeasurableSpace.comap_id] using hindep.symm
  exact @integral_comp_prodMk_of_indep Ω α Ω E m_past mΩ mα m_k _ _ P _ hm_past X id
    hX hY hindep' f hf hint

/-- Construct `MemLp f 2 P` from a finite `ℝ≥0∞` second-moment lintegral and strong
measurability. -/
lemma memLp_two_of_lintegral_enorm_sq_lt_top {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E]
    {f : Ω → E} (hf : AEStronglyMeasurable f P) (hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂P < ⊤) :
    MemLp f 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hlt
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

/-- Convert `∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P` into `ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P)` for `MemLp f 2 P`. -/
lemma lintegral_enorm_sq_eq_ofReal_integral {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E]
    {f : Ω → E} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂P = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  symm
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Conditional `L²`-integrability and quadratic moment bound for `ω ↦ f (X ω, ω)` under
independence of `m_past` and `m_k`. -/
lemma memLp_two_comp_of_indep {Ω H E : Type*} {m_past m_k mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [MeasurableSpace H]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm_past : m_past ≤ mΩ) (hm_k : m_k ≤ mΩ) (hindep : Indep m_past m_k P)
    {X : Ω → H} (hX_meas : Measurable[m_past] X) (hX_lp : MemLp X 2 P)
    {f : H × Ω → E}
    (hf_meas : @Measurable (H × Ω) E
      ((inferInstance : MeasurableSpace H).prod m_k) inferInstance f)
    (hf_lp : ∀ u : H, MemLp (fun ω ↦ f (u, ω)) 2 P)
    {xstar : H} {C₁ C₂ : ℝ} (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hbd : ∀ u : H, ∫ ω, ‖f (u, ω)‖ ^ 2 ∂P ≤ C₁ * ‖u - xstar‖ ^ 2 + C₂) :
    MemLp (fun ω ↦ f (X ω, ω)) 2 P ∧
      ∫ ω, ‖f (X ω, ω)‖ ^ 2 ∂P ≤ C₁ * ∫ ω, ‖X ω - xstar‖ ^ 2 ∂P + C₂ := by
  have hX_amb : Measurable X := hX_meas.mono hm_past le_rfl
  let mH : MeasurableSpace H := inferInstance
  have hf_comp_meas : Measurable (fun ω ↦ f (X ω, ω)) := by
    have h_pair : @Measurable Ω (H × Ω) mΩ (mH.prod m_k) (fun ω ↦ (X ω, ω)) :=
      hX_amb.prodMk (measurable_id.mono hm_k le_rfl)
    exact hf_meas.comp h_pair
  have hg_meas : @Measurable (H × Ω) ℝ≥0∞ (mH.prod m_k) inferInstance
      (fun p ↦ ‖f p‖ₑ ^ (2 : ℕ)) :=
    (measurable_eNorm.comp hf_meas).pow_const 2
  have h_lint_eq := lintegral_comp_of_indep hm_past hm_k hindep hX_meas hg_meas
  have h_inner_bd : ∀ u : H,
      ∫⁻ ω', ‖f (u, ω')‖ₑ ^ (2 : ℕ) ∂P ≤
        ENNReal.ofReal (C₁ * ‖u - xstar‖ ^ 2 + C₂) := fun u ↦ by
    rw [lintegral_enorm_sq_eq_ofReal_integral (hf_lp u)]
    exact ENNReal.ofReal_le_ofReal (hbd u)
  have h_rhs_lp : MemLp (fun ω ↦ X ω - xstar) 2 P := hX_lp.sub (memLp_const xstar)
  have h_rhs_int : Integrable (fun ω ↦ C₁ * ‖X ω - xstar‖ ^ 2 + C₂) P :=
    ((memLp_two_iff_integrable_sq_norm h_rhs_lp.aestronglyMeasurable).mp h_rhs_lp).const_mul C₁
      |>.add (integrable_const C₂)
  have h_lint_le :
      ∫⁻ ω, ‖f (X ω, ω)‖ₑ ^ (2 : ℕ) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (C₁ * ‖X ω - xstar‖ ^ 2 + C₂) ∂P := by
    rw [h_lint_eq]
    exact lintegral_mono fun ω ↦ h_inner_bd (X ω)
  have h_lint_lt : ∫⁻ ω, ‖f (X ω, ω)‖ₑ ^ (2 : ℕ) ∂P < ⊤ := by
    refine lt_of_le_of_lt h_lint_le ?_
    rw [← ofReal_integral_eq_lintegral_ofReal h_rhs_int
      (Eventually.of_forall fun ω ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have h_comp_lp : MemLp (fun ω ↦ f (X ω, ω)) 2 P :=
    memLp_two_of_lintegral_enorm_sq_lt_top hf_comp_meas.aestronglyMeasurable h_lint_lt
  refine ⟨h_comp_lp, ?_⟩
  have h_sq_meas : @Measurable (H × Ω) ℝ (mH.prod m_k) inferInstance
      (fun p ↦ ‖f p‖ ^ 2) :=
    (measurable_norm.comp hf_meas).pow_const 2
  have h_sq_sm : StronglyMeasurable[mH.prod m_k] (fun p ↦ ‖f p‖ ^ 2) :=
    h_sq_meas.stronglyMeasurable
  have h_sq_int : Integrable (fun ω ↦ ‖f (X ω, ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h_comp_lp.aestronglyMeasurable).mp h_comp_lp
  have h_int := integral_comp_of_indep hm_past hm_k hindep hX_meas h_sq_sm h_sq_int
  rw [h_int.2]
  have h_mono :
      ∫ ω, (∫ ω', ‖f (X ω, ω')‖ ^ 2 ∂P) ∂P ≤
        ∫ ω, (C₁ * ‖X ω - xstar‖ ^ 2 + C₂) ∂P :=
    integral_mono h_int.1 h_rhs_int fun ω ↦ hbd (X ω)
  have h_rhs_eq :
      ∫ ω, (C₁ * ‖X ω - xstar‖ ^ 2 + C₂) ∂P =
        C₁ * ∫ ω, ‖X ω - xstar‖ ^ 2 ∂P + C₂ := by
    rw [integral_add
      (((memLp_two_iff_integrable_sq_norm h_rhs_lp.aestronglyMeasurable).mp h_rhs_lp).const_mul C₁)
      (integrable_const C₂), integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  exact h_mono.trans h_rhs_eq.le

/-- Integrability of the pointwise inner product `⟪f ω, g ω⟫_ℝ` for `L²`-integrable `f` and
`g`. -/
lemma integrable_inner_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
    hf.aestronglyMeasurable.inner hg.aestronglyMeasurable
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (hf2.add hg2).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    |⟪f ω, g ω⟫_ℝ| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]

/-- Cauchy-Schwarz inequality for the expected inner product of two `L²`-integrable random
vectors. -/
lemma abs_integral_inner_le_sqrt {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, ⟪f ω, g ω⟫_ℝ ∂P| ≤
      Real.sqrt ((∫ ω, ‖f ω‖ ^ 2 ∂P) * (∫ ω, ‖g ω‖ ^ 2 ∂P)) := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfg := integrable_inner_of_memLp hf hg
  let a : ℝ := ∫ ω, ‖f ω‖ ^ 2 ∂P
  let b : ℝ := ∫ ω, ⟪f ω, g ω⟫_ℝ ∂P
  let c : ℝ := ∫ ω, ‖g ω‖ ^ 2 ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := fun t ↦ by
    have h_int_eq :
        ∫ ω, ‖t • f ω - g ω‖ ^ 2 ∂P = t ^ 2 * a - 2 * t * b + c := by
      have hexp : ∀ ω, ‖t • f ω - g ω‖ ^ 2 =
          (t ^ 2 * ‖f ω‖ ^ 2 - 2 * t * ⟪f ω, g ω⟫_ℝ) + ‖g ω‖ ^ 2 := fun ω ↦ by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
        ring
      simp_rw [hexp]
      have h1 : Integrable (fun ω ↦ t ^ 2 * ‖f ω‖ ^ 2 - 2 * t * ⟪f ω, g ω⟫_ℝ) P :=
        (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
      rw [integral_add h1 hg2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [← h_int_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · by_contra hlt
      push Not at hlt
      rw [ha0, zero_mul] at hlt
      have hb0 : b ≠ 0 := fun hb ↦ by simp [hb] at hlt
      have hbad := hquad ((c + 1) / (2 * b))
      rw [ha0] at hbad
      have hsimp : ((c + 1) / (2 * b)) ^ 2 * 0 - 2 * ((c + 1) / (2 * b)) * b + c = -1 := by
        field_simp [hb0]
        ring
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := hquad (b / a)
      have hsimp : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hsimp, sub_nonneg, div_le_iff₀ ha_pos] at hmin
      linarith
  exact abs_le.mpr
    (abs_le_of_sq_le_sq' (hsq.trans_eq (Real.sq_sqrt (mul_nonneg ha hc)).symm)
      (Real.sqrt_nonneg _))

end Helpers

/-! ### Second-Moment Bounds for `sDualOHM` -/

section MomentBounds

/-- Both `L²`-integrability (`MemLp ... 2 P`) and the product second-moment bound for `sDualOHM`
iterates `j < N`, `j ≤ M` under `IsGenRandomOperatorCond`. -/
theorem memLp_and_moment_bound_sDualOHM {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq) :
    ∀ {j : ℕ}, j < N → j ≤ M →
      MemLp (fun ω ↦ sDualOHM N T x₀ j ω) 2 P ∧
        ∫ ω, ‖sDualOHM N T x₀ j ω - xstar‖ ^ 2 ∂P ≤
          (∏ t ∈ Finset.range j, (1 + ρ t)) * (D ^ 2 + ∑ t ∈ Finset.range j, σSq t) := by
  let Msq : ℕ → ℝ := fun k ↦
    (∏ t ∈ Finset.range k, (1 + ρ t)) * (D ^ 2 + ∑ t ∈ Finset.range k, σSq t)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hMsq_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ M → Msq a ≤ Msq b := by
    intro a b hab hbM
    have hprod : ∏ t ∈ Finset.range a, (1 + ρ t) ≤ ∏ t ∈ Finset.range b, (1 + ρ t) := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hab)
        (fun t ht ↦ ?_) (fun t ht _ ↦ ?_)
      · have htM : t < M := lt_of_lt_of_le (Finset.mem_range.mp ht) (hab.trans hbM)
        linarith [hcond.rho_nonneg t htM]
      · have htM : t < M := lt_of_lt_of_le (Finset.mem_range.mp ht) hbM
        linarith [hcond.rho_nonneg t htM]
    have hsum : D ^ 2 + ∑ t ∈ Finset.range a, σSq t ≤ D ^ 2 + ∑ t ∈ Finset.range b, σSq t := by
      refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
        fun t ht _ ↦ hcond.sigmaSq_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) hbM)) _
    have hp_nn : 0 ≤ ∏ t ∈ Finset.range a, (1 + ρ t) :=
      Finset.prod_nonneg fun t ht ↦ by
        linarith [hcond.rho_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) (hab.trans hbM))]
    exact mul_le_mul hprod hsum
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t ht ↦
        hcond.sigmaSq_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) (hab.trans hbM))))
      (hp_nn.trans hprod)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hjN hjM
      cases j with
      | zero =>
          refine ⟨memLp_const x₀, ?_⟩
          simp only [sDualOHM_zero, Finset.range_zero, Finset.prod_empty, Finset.sum_empty,
            add_zero, one_mul, integral_const, probReal_univ, smul_eq_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) hD 2
      | succ p =>
          have hstep : ∀ t < p + 1,
              MemLp (fun ω ↦ T t ω (sDualOHM N T x₀ t ω)) 2 P ∧
                ∫ ω, ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P ≤ Msq (p + 1) := by
            intro t ht
            have htN : t < N := lt_trans ht hjN
            have htM : t < M := lt_of_lt_of_le ht hjM
            obtain ⟨ht_lp, ht_bd⟩ := ih t ht htN htM.le
            have ht_meas : Measurable[⨆ i < t, m i] (sDualOHM N T x₀ t) :=
              measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi htM)
            have hindep_t := indep_prefix_of_iIndep hcond.hm_le hcond.indep htM
            have hm_past_le : (⨆ i < t, m i) ≤ mΩ :=
              iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi htM)
            let f : H × Ω → H := fun q ↦ T t q.2 q.1 - xstar
            let mH : MeasurableSpace H := inferInstance
            have hf_meas : @Measurable (H × Ω) H (mH.prod (m t)) inferInstance f := by
              have hT_swap : @Measurable (H × Ω) H (mH.prod (m t)) inferInstance
                  (fun q : H × Ω ↦ T t q.2 q.1) := by
                let : MeasurableSpace (H × Ω) := mH.prod (m t)
                let : MeasurableSpace Ω := m t
                exact (hcond.jointly_meas t htM).comp (measurable_snd.prodMk measurable_fst)
              exact hT_swap.sub measurable_const
            have hf_lp : ∀ u : H, MemLp (fun ω ↦ f (u, ω)) 2 P := fun u ↦
              (hcond.memLp_map t htM u).sub (memLp_const xstar)
            have hbd : ∀ u : H,
                ∫ ω, ‖f (u, ω)‖ ^ 2 ∂P ≤ (1 + ρ t) * ‖u - xstar‖ ^ 2 + σSq t := fun u ↦ by
              have hb := hcond.bias_le t htM u xstar
              rw [hfix, sub_self, norm_zero] at hb
              dsimp only [f]
              nlinarith
            obtain ⟨hf_comp_lp, hf_comp_bd⟩ := memLp_two_comp_of_indep hm_past_le
              (hcond.hm_le t htM) hindep_t ht_meas ht_lp hf_meas hf_lp
              (by linarith [hcond.rho_nonneg t htM]) (hcond.sigmaSq_nonneg t htM) hbd
            have hT_lp : MemLp (fun ω ↦ T t ω (sDualOHM N T x₀ t ω)) 2 P := by
              have heq : (fun ω ↦ T t ω (sDualOHM N T x₀ t ω)) =
                  fun ω ↦ f (sDualOHM N T x₀ t ω, ω) + xstar := by
                ext ω; simp [f]
              rw [heq]
              exact hf_comp_lp.add (memLp_const xstar)
            refine ⟨hT_lp, ?_⟩
            have h_prod_ge_one : 1 ≤ ∏ s ∈ Finset.range (t + 1), (1 + ρ s) :=
              Finset.one_le_prod₀ fun s hs ↦ by
                linarith [hcond.rho_nonneg s (lt_of_lt_of_le (Finset.mem_range.mp hs)
                  (Nat.succ_le_of_lt htM))]
            have h_t1 : (1 + ρ t) * Msq t + σSq t ≤ Msq (t + 1) := by
              dsimp only [Msq]
              rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_comm (∏ s ∈ Finset.range t, _)
                (1 + ρ t)]
              have h_assoc : (1 + ρ t) * ((∏ s ∈ Finset.range t, (1 + ρ s)) *
                  (D ^ 2 + ∑ s ∈ Finset.range t, σSq s)) =
                  ((1 + ρ t) * ∏ s ∈ Finset.range t, (1 + ρ s)) *
                    (D ^ 2 + ∑ s ∈ Finset.range t, σSq s) := by ring
              rw [h_assoc]
              have h_prod_eq : (1 + ρ t) * ∏ s ∈ Finset.range t, (1 + ρ s) =
                  ∏ s ∈ Finset.range (t + 1), (1 + ρ s) := by
                rw [Finset.prod_range_succ, mul_comm]
              rw [h_prod_eq]
              have hσ : 0 ≤ σSq t := hcond.sigmaSq_nonneg t htM
              nlinarith [h_prod_ge_one]
            have h_step_le :
                ∫ ω, ‖f (sDualOHM N T x₀ t ω, ω)‖ ^ 2 ∂P ≤
                  (1 + ρ t) * Msq t + σSq t := by
              have hρ_nn : 0 ≤ 1 + ρ t := by linarith [hcond.rho_nonneg t htM]
              exact hf_comp_bd.trans
                (add_le_add_left (mul_le_mul_of_nonneg_left ht_bd hρ_nn) _)
            exact h_step_le.trans (h_t1.trans (hMsq_mono (Nat.succ_le_of_lt ht) hjM))
          have hj1 : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
          have h_unroll : ∀ ω, sDualOHM N T x₀ (p + 1) ω =
              (1 / (N : ℝ)) • x₀ +
                (∑ t ∈ Finset.range p, aCoeff N t • T t ω (sDualOHM N T x₀ t ω)) +
                (((N : ℝ) - ((p + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((p + 1 : ℕ) : ℝ) + 1)) •
                  T p ω (sDualOHM N T x₀ p ω) := fun ω ↦ by
            simp only [sDualOHM_def]
            exact dualOHM_unroll (T := fun j ↦ T j ω) (x₀ := x₀) hj1 hjN
          have h_sum_lp :
              MemLp (fun ω ↦ ∑ t ∈ Finset.range p, aCoeff N t • T t ω (sDualOHM N T x₀ t ω))
                2 P := by
            refine memLp_finsetSum (Finset.range p) fun t ht ↦ ?_
            exact (hstep t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))).1.const_smul _
          have h_last_lp :
              MemLp (fun ω ↦
                (((N : ℝ) - ((p + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((p + 1 : ℕ) : ℝ) + 1)) •
                  T p ω (sDualOHM N T x₀ p ω)) 2 P :=
            (hstep p (Nat.lt_succ_self p)).1.const_smul _
          have h_lp : MemLp (fun ω ↦ sDualOHM N T x₀ (p + 1) ω) 2 P := by
            rw [show (fun ω ↦ sDualOHM N T x₀ (p + 1) ω) =
              fun ω ↦ ((1 / (N : ℝ)) • x₀ +
                ∑ t ∈ Finset.range p, aCoeff N t • T t ω (sDualOHM N T x₀ t ω)) +
                (((N : ℝ) - ((p + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((p + 1 : ℕ) : ℝ) + 1)) •
                  T p ω (sDualOHM N T x₀ p ω) from funext h_unroll]
            exact ((memLp_const _).add h_sum_lp).add h_last_lp
          refine ⟨h_lp, ?_⟩
          have h_lhs_int : Integrable (fun ω ↦ ‖sDualOHM N T x₀ (p + 1) ω - xstar‖ ^ 2) P :=
            (memLp_two_iff_integrable_sq_norm
              (h_lp.sub (memLp_const xstar)).aestronglyMeasurable).mp (h_lp.sub (memLp_const xstar))
          have h_term_int : ∀ t < p + 1,
              Integrable (fun ω ↦ ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2) P := fun t ht ↦
            have htlp := (hstep t ht).1.sub (memLp_const xstar)
            (memLp_two_iff_integrable_sq_norm htlp.aestronglyMeasurable).mp htlp
          let w_last : ℝ := ((N : ℝ) - ((p + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((p + 1 : ℕ) : ℝ) + 1)
          have h_sum_int_able : Integrable (fun ω ↦
              ∑ t ∈ Finset.range p, aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2) P :=
            integrable_finsetSum (Finset.range p) fun t ht ↦
              (h_term_int t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))).const_mul _
          have h_rhs_int : Integrable (fun ω ↦
              (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 +
                (∑ t ∈ Finset.range p, aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2) +
                w_last * ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2) P :=
            ((integrable_const _).add h_sum_int_able).add
              ((h_term_int p (Nat.lt_succ_self p)).const_mul w_last)
          have h_pt : ∀ ω, ‖sDualOHM N T x₀ (p + 1) ω - xstar‖ ^ 2 ≤
              (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 +
                (∑ t ∈ Finset.range p, aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2) +
                w_last * ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2 := fun ω ↦ by
            simp only [sDualOHM_def]
            exact norm_sq_dualOHM_sub_le (T := fun j ↦ T j ω) (x₀ := x₀) hj1 hjN xstar
          have h_int_le := integral_mono h_lhs_int h_rhs_int h_pt
          have h_sum_int :
              ∫ ω, (∑ t ∈ Finset.range p, aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2)
                ∂P =
                ∑ t ∈ Finset.range p, aCoeff N t *
                  ∫ ω, ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P := by
            have h_int_sum := integral_finsetSum (Finset.range p) fun t ht ↦
              (h_term_int t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))).const_mul (aCoeff N t)
            calc
              ∫ ω, (∑ t ∈ Finset.range p,
                  aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2) ∂P
                  = ∑ t ∈ Finset.range p,
                    ∫ ω, aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P := h_int_sum
              _ = ∑ t ∈ Finset.range p, aCoeff N t *
                    ∫ ω, ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P :=
                  Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
          have h_rhs_eq :
              ∫ ω, ((1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 +
                (∑ t ∈ Finset.range p, aCoeff N t * ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2) +
                w_last * ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2) ∂P =
                (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 +
                  (∑ t ∈ Finset.range p, aCoeff N t *
                    ∫ ω, ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P) +
                  w_last * ∫ ω, ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2 ∂P := by
            have h1 := integral_add ((integrable_const ((1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2)).add
              h_sum_int_able) ((h_term_int p (Nat.lt_succ_self p)).const_mul w_last)
            have h2 := integral_add (integrable_const ((1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2))
              h_sum_int_able
            have hc : ∫ _ : Ω, (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 ∂P =
                (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 := by
              rw [integral_const, probReal_univ, one_smul]
            have h_last : ∫ ω, w_last * ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2 ∂P =
                w_last * ∫ ω, ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2 ∂P :=
              integral_const_mul _ _
            simpa only [Pi.add_apply, h2, hc, h_sum_int, h_last] using h1
          have hD_le_Msq : ‖x₀ - xstar‖ ^ 2 ≤ Msq (p + 1) := by
            have h0 : Msq 0 = D ^ 2 := by simp [Msq]
            exact (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans
              (h0 ▸ hMsq_mono (Nat.zero_le _) hjM)
          have hw0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          have hw_sum :
              ∑ t ∈ Finset.range p, aCoeff N t *
                  ∫ ω, ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P ≤
                ∑ t ∈ Finset.range p, aCoeff N t * Msq (p + 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_lt : t < p := Finset.mem_range.mp ht
            have ha_nn : 0 ≤ aCoeff N t := (aCoeff_pos (by omega)).le
            exact mul_le_mul_of_nonneg_left (hstep t (Nat.lt_succ_of_lt ht_lt)).2 ha_nn
          have hw_last_nn : 0 ≤ w_last := by
            have hpN : ((p + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hjN.le
            exact div_nonneg (by linarith) (by linarith)
          have hw_sum_eq :
              (1 / (N : ℝ)) + ∑ t ∈ Finset.range p, aCoeff N t + w_last = 1 := by
            simpa only [Nat.add_sub_cancel, w_last] using dualOHM_weights_sum_eq_one hj1 hjN
          calc
            ∫ ω, ‖sDualOHM N T x₀ (p + 1) ω - xstar‖ ^ 2 ∂P
                ≤ (1 / (N : ℝ)) * ‖x₀ - xstar‖ ^ 2 +
                    (∑ t ∈ Finset.range p, aCoeff N t *
                      ∫ ω, ‖T t ω (sDualOHM N T x₀ t ω) - xstar‖ ^ 2 ∂P) +
                    w_last * ∫ ω, ‖T p ω (sDualOHM N T x₀ p ω) - xstar‖ ^ 2 ∂P :=
                  h_int_le.trans_eq h_rhs_eq
            _ ≤ (1 / (N : ℝ)) * Msq (p + 1) +
                  (∑ t ∈ Finset.range p, aCoeff N t * Msq (p + 1)) +
                  w_last * Msq (p + 1) := by
                gcongr
                exact (hstep p (Nat.lt_succ_self p)).2
            _ = ((1 / (N : ℝ)) + ∑ t ∈ Finset.range p, aCoeff N t + w_last) * Msq (p + 1) := by
                rw [← Finset.sum_mul]; ring
            _ = Msq (p + 1) := by rw [hw_sum_eq, one_mul]

/-- Square-integrability `MemLp (fun ω ↦ sDualOHM N T x₀ j ω) 2 P` for `j < N`, `j ≤ M`. -/
theorem memLp_sDualOHM {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {j : ℕ} (hjN : j < N) (hjM : j ≤ M) :
    MemLp (fun ω ↦ sDualOHM N T x₀ j ω) 2 P :=
  (memLp_and_moment_bound_sDualOHM hN hfix le_rfl hcond hjN hjM).1

/-- Product second-moment bound for `sDualOHM` under `IsGenRandomOperatorCond`. -/
theorem iterate_moment_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {j : ℕ} (hjN : j < N) (hjM : j ≤ M) :
    ∫ ω, ‖sDualOHM N T x₀ j ω - xstar‖ ^ 2 ∂P ≤
      (∏ t ∈ Finset.range j, (1 + ρ t)) * (D ^ 2 + ∑ t ∈ Finset.range j, σSq t) :=
  (memLp_and_moment_bound_sDualOHM hN hfix hD hcond hjN hjM).2

/-- Exponential second-moment bound for `sDualOHM` up to horizon `M' ≤ M`. -/
theorem iterate_moment_bound_exp {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N M' : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {j : ℕ} (hjN : j < N) (hjM' : j ≤ M') (hM'M : M' ≤ M) :
    ∫ ω, ‖sDualOHM N T x₀ j ω - xstar‖ ^ 2 ∂P ≤
      Real.exp (∑ t ∈ Finset.range M', ρ t) * (D ^ 2 + ∑ t ∈ Finset.range M', σSq t) := by
  have hjM : j ≤ M := hjM'.trans hM'M
  have h1 := iterate_moment_bound hN hfix hD hcond hjN hjM
  have hprod : ∏ t ∈ Finset.range j, (1 + ρ t) ≤ Real.exp (∑ t ∈ Finset.range M', ρ t) := by
    have h_le_exp : ∏ t ∈ Finset.range j, (1 + ρ t) ≤
        ∏ t ∈ Finset.range j, Real.exp (ρ t) := by
      refine Finset.prod_le_prod₀ (fun t ht ↦ ?_) (fun t _ ↦ ?_)
      · linarith [hcond.rho_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) hjM)]
      · linarith [Real.add_one_le_exp (ρ t)]
    rw [← Real.exp_sum] at h_le_exp
    refine h_le_exp.trans (Real.exp_le_exp.mpr ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjM') fun t ht _ ↦
      hcond.rho_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) hM'M)
  have hsum : D ^ 2 + ∑ t ∈ Finset.range j, σSq t ≤ D ^ 2 + ∑ t ∈ Finset.range M', σSq t :=
    add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjM') fun t ht _ ↦
      hcond.sigmaSq_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) hM'M)) _
  have hp_nn : 0 ≤ ∏ t ∈ Finset.range j, (1 + ρ t) :=
    Finset.prod_nonneg fun t ht ↦ by
      linarith [hcond.rho_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) hjM)]
  have hs_nn : 0 ≤ D ^ 2 + ∑ t ∈ Finset.range j, σSq t :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t ht ↦
      hcond.sigmaSq_nonneg t (lt_of_lt_of_le (Finset.mem_range.mp ht) hjM))
  exact h1.trans (mul_le_mul hprod hsum hs_nn (Real.exp_pos _).le)

end MomentBounds

/-! ### Deterministic Mean Map and Variance Decomposition -/

section MeanMap

/-- Deterministic mean map $S_k(u) = \mathbb{E}[T_k(u)]$ of the random map $T_k$. -/
noncomputable def meanMap {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Measure Ω) (T : ℕ → Ω → H → H) (k : ℕ) (u : H) : H :=
  ∫ ω, T k ω u ∂P

/-- Definitional unfolding of `meanMap`. -/
theorem meanMap_def {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Measure Ω) (T : ℕ → Ω → H → H) (k : ℕ) (u : H) :
    meanMap P T k u = ∫ ω, T k ω u ∂P :=
  rfl

/-- Strong measurability of the deterministic mean map `meanMap P T k`. -/
lemma stronglyMeasurable_meanMap {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {xstar : H} {ρ σSq : ℕ → ℝ}
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hk : k < M) :
    StronglyMeasurable (meanMap P T k) := by
  let mH : MeasurableSpace H := inferInstance
  have hT_swap : @Measurable (H × Ω) H (mH.prod mΩ) inferInstance (fun q : H × Ω ↦ T k q.2 q.1) :=
    ((hcond.jointly_meas k hk).mono (MeasurableSpace.prod_mono (hcond.hm_le k hk) le_rfl)
      le_rfl).comp measurable_swap
  exact hT_swap.stronglyMeasurable.integral_prod_right'

private lemma integral_norm_sq_sub_eq_norm_sq_add {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → H} (hf : MemLp f 2 P) (c : H) :
    ∫ ω, ‖f ω - c‖ ^ 2 ∂P =
      ‖(∫ ω, f ω ∂P) - c‖ ^ 2 + ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P := by
  let μf : H := ∫ ω, f ω ∂P
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf_sub : MemLp (fun ω ↦ f ω - μf) 2 P := hf.sub (memLp_const μf)
  have hf_sub_int : Integrable (fun ω ↦ f ω - μf) P := hf1.sub (integrable_const μf)
  have hf_sub_sq : Integrable (fun ω ↦ ‖f ω - μf‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf_sub.aestronglyMeasurable).mp hf_sub
  have hf_in_int : Integrable (fun ω ↦ ⟪f ω - μf, μf - c⟫_ℝ) P :=
    hf_sub_int.inner_const (μf - c)
  have h_mean_zero : ∫ ω, (f ω - μf) ∂P = 0 := by
    rw [integral_sub hf1 (integrable_const μf), integral_const, probReal_univ,
      one_smul, sub_self]
  have h_cross_zero : ∫ ω, ⟪f ω - μf, μf - c⟫_ℝ ∂P = 0 := by
    have hcomm : (fun ω ↦ ⟪f ω - μf, μf - c⟫_ℝ) = fun ω ↦ ⟪μf - c, f ω - μf⟫_ℝ := by
      ext ω; exact real_inner_comm _ _
    rw [hcomm, integral_inner hf_sub_int (μf - c), h_mean_zero, inner_zero_right]
  have hexp : ∀ ω, ‖f ω - c‖ ^ 2 =
      (‖f ω - μf‖ ^ 2 + 2 * ⟪f ω - μf, μf - c⟫_ℝ) + ‖μf - c‖ ^ 2 := fun ω ↦ by
    rw [show f ω - c = (f ω - μf) + (μf - c) by abel, norm_add_sq_real]
  simp_rw [hexp]
  have h1 := integral_add (hf_sub_sq.add (hf_in_int.const_mul 2)) (integrable_const (‖μf - c‖ ^ 2))
  have h2 := integral_add hf_sub_sq (hf_in_int.const_mul 2)
  have h3 : ∫ ω, 2 * ⟪f ω - μf, μf - c⟫_ℝ ∂P = 0 := by
    rw [integral_const_mul, h_cross_zero, mul_zero]
  have h4 : ∫ _ : Ω, ‖μf - c‖ ^ 2 ∂P = ‖μf - c‖ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  calc
    ∫ ω, ((‖f ω - μf‖ ^ 2 + 2 * ⟪f ω - μf, μf - c⟫_ℝ) + ‖μf - c‖ ^ 2) ∂P
        = ∫ ω, (‖f ω - μf‖ ^ 2 + 2 * ⟪f ω - μf, μf - c⟫_ℝ) ∂P + ∫ _ : Ω, ‖μf - c‖ ^ 2 ∂P := h1
    _ = (∫ ω, ‖f ω - μf‖ ^ 2 ∂P + ∫ ω, 2 * ⟪f ω - μf, μf - c⟫_ℝ ∂P) + ‖μf - c‖ ^ 2 := by
        rw [h2, h4]
    _ = ‖μf - c‖ ^ 2 + ∫ ω, ‖f ω - μf‖ ^ 2 ∂P := by rw [h3, add_zero, add_comm]

/-- Centered variance bound `E[‖T k ω u - meanMap P T k u‖^2] ≤ 2 ρ k ‖u - xstar‖^2 + σSq k`. -/
lemma centered_variance_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {xstar : H} {ρ σSq : ℕ → ℝ}
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hk : k < M) (u : H) :
    ∫ ω, ‖T k ω u - meanMap P T k u‖ ^ 2 ∂P ≤ 2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k := by
  have hvar := integral_norm_sq_sub_eq_norm_sq_add (hcond.memLp_map k hk u) (T_det u)
  rw [← meanMap_def] at hvar
  have hbias := hcond.bias_le k hk u u
  rw [sub_self, norm_zero] at hbias
  nlinarith [sq_nonneg ‖meanMap P T k u - T_det u‖]

/-- Pointwise distance bound between `meanMap P T k u` and `T_det v` deducting the centered
variance. -/
lemma meanMap_pointwise_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {xstar : H} {ρ σSq : ℕ → ℝ}
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hk : k < M) (u v : H) :
    ‖meanMap P T k u - T_det v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 + ρ k * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) + σSq k -
        ∫ ω, ‖T k ω u - meanMap P T k u‖ ^ 2 ∂P := by
  have hvar := integral_norm_sq_sub_eq_norm_sq_add (hcond.memLp_map k hk u) (T_det v)
  rw [← meanMap_def] at hvar
  linarith [hcond.bias_le k hk u v]

end MeanMap

/-! ### Product-Space Independent Copy and Single-Step Replacement -/

section IndependentCopy

/-- Product-space copy of a stochastic operator family replacing only coordinate `k` by an
independent copy `ω₂`. -/
def copyMap {Ω H : Type*} (T : ℕ → Ω → H → H) (k : ℕ) :
    ℕ → Ω × Ω → H → H :=
  fun j p ↦ if j = k then T k p.2 else T j p.1

/-- Definitional unfolding of `copyMap`. -/
theorem copyMap_def {Ω H : Type*} (T : ℕ → Ω → H → H) (k j : ℕ) (p : Ω × Ω) :
    copyMap T k j p = if j = k then T k p.2 else T j p.1 :=
  rfl

@[simp, grind =]
theorem copyMap_self {Ω H : Type*} (T : ℕ → Ω → H → H) (k : ℕ) (p : Ω × Ω) :
    copyMap T k k p = T k p.2 := by
  simp only [copyMap, ↓reduceIte]

@[simp, grind =]
theorem copyMap_of_ne {Ω H : Type*} (T : ℕ → Ω → H → H) {k j : ℕ} (h : j ≠ k) (p : Ω × Ω) :
    copyMap T k j p = T j p.1 := by
  simp only [copyMap, h, ↓reduceIte]

/-- Product-space $\sigma$-algebra family corresponding to `copyMap`. -/
@[instance_reducible]
def copySigma {Ω : Type*} (m : ℕ → MeasurableSpace Ω) (k : ℕ) :
    ℕ → MeasurableSpace (Ω × Ω) :=
  fun j ↦ if j = k then (m k).comap Prod.snd else (m j).comap Prod.fst

/-- Definitional unfolding of `copySigma`. -/
theorem copySigma_def {Ω : Type*} (m : ℕ → MeasurableSpace Ω) (k j : ℕ) :
    copySigma m k j = if j = k then (m k).comap Prod.snd else (m j).comap Prod.fst :=
  rfl

@[simp, grind =]
theorem copySigma_self {Ω : Type*} (m : ℕ → MeasurableSpace Ω) (k : ℕ) :
    copySigma m k k = (m k).comap Prod.snd := by
  simp only [copySigma, ↓reduceIte]

@[simp, grind =]
theorem copySigma_of_ne {Ω : Type*} (m : ℕ → MeasurableSpace Ω) {k j : ℕ} (h : j ≠ k) :
    copySigma m k j = (m j).comap Prod.fst := by
  simp only [copySigma, h, ↓reduceIte]

private lemma iIndep_copySigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    (_hm : ∀ j < M, m j ≤ mΩ) (hindep : iIndep (fun j : Fin M ↦ m j) P) (k : ℕ) :
    iIndep (fun j : Fin M ↦ copySigma m k j) (P.prod P) := by
  rw [iIndep_iff]
  intro s f hf
  classical
  have h_decomp : ∀ i ∈ s, ∃ A : Set Ω, MeasurableSet[m i.1] A ∧
      ((i.1 = k ∧ f i = Prod.snd ⁻¹' A) ∨ (i.1 ≠ k ∧ f i = Prod.fst ⁻¹' A)) := by
    intro i hi
    have hfi := hf i hi
    by_cases hik : i.1 = k
    · have hc : copySigma m k i.1 = (m k).comap Prod.snd := by simp [copySigma, hik]
      rw [hc] at hfi
      rw [← hik] at hfi
      rcases hfi with ⟨A, hA, hAeq⟩
      exact ⟨A, hA, Or.inl ⟨hik, hAeq.symm⟩⟩
    · have hc : copySigma m k i.1 = (m i.1).comap Prod.fst := by simp [copySigma, hik]
      rw [hc] at hfi
      rcases hfi with ⟨A, hA, hAeq⟩
      exact ⟨A, hA, Or.inr ⟨hik, hAeq.symm⟩⟩
  choose A hA_meas hA_eq using h_decomp
  let s₁ : Finset (Fin M) := s.filter fun i ↦ i.1 ≠ k
  let s₂ : Finset (Fin M) := s.filter fun i ↦ i.1 = k
  let B₁ : Set Ω := ⋂ i ∈ s₁, ⋂ hi : i ∈ s, A i hi
  let B₂ : Set Ω := ⋂ i ∈ s₂, ⋂ hi : i ∈ s, A i hi
  have h_inter_eq : (⋂ i ∈ s, f i) = B₁ ×ˢ B₂ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_prod, B₁, B₂, s₁, s₂, Finset.mem_filter]
    constructor
    · intro hp
      refine ⟨fun i ⟨hi, hik⟩ hi' ↦ ?_, fun i ⟨hi, hik⟩ hi' ↦ ?_⟩
      · rcases hA_eq i hi' with ⟨h, _⟩ | ⟨_, heq⟩
        · exact False.elim (hik h)
        · have hmem := hp i hi'
          rw [heq] at hmem
          exact hmem
      · rcases hA_eq i hi' with ⟨_, heq⟩ | ⟨h, _⟩
        · have hmem := hp i hi'
          rw [heq] at hmem
          exact hmem
        · exact False.elim (h hik)
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i.1 = k
      · rcases hA_eq i hi with ⟨_, heq⟩ | ⟨h, _⟩
        · rw [heq]
          exact h2 i ⟨hi, hik⟩ hi
        · exact False.elim (h hik)
      · rcases hA_eq i hi with ⟨h, _⟩ | ⟨_, heq⟩
        · exact False.elim (hik h)
        · rw [heq]
          exact h1 i ⟨hi, hik⟩ hi
  have h_prod_fst : ∀ i (hi : i ∈ s), i.1 ≠ k →
      (P.prod P) (f i) = P (A i hi) := fun i hi hik ↦ by
    rcases hA_eq i hi with ⟨h, _⟩ | ⟨_, heq⟩
    · exact False.elim (hik h)
    · rw [heq, show Prod.fst ⁻¹' A i hi = A i hi ×ˢ Set.univ from by ext; simp,
        Measure.prod_prod, measure_univ, mul_one]
  have h_prod_snd : ∀ i (hi : i ∈ s), i.1 = k →
      (P.prod P) (f i) = P (A i hi) := fun i hi hik ↦ by
    rcases hA_eq i hi with ⟨_, heq⟩ | ⟨h, _⟩
    · rw [heq, show Prod.snd ⁻¹' A i hi = Set.univ ×ˢ A i hi from by ext; simp,
        Measure.prod_prod, measure_univ, one_mul]
    · exact False.elim (h hik)
  have hP_B₁ : P B₁ = ∏ i ∈ s₁, P (if hi : i ∈ s then A i hi else Set.univ) := by
    have hB₁_eq : B₁ = ⋂ i ∈ s₁, if hi : i ∈ s then A i hi else Set.univ := by
      ext ω
      simp only [Set.mem_iInter, B₁, s₁, Finset.mem_filter]
      constructor
      · intro h i hi
        have hi' : i ∈ s := hi.1
        simpa only [hi', ↓reduceDIte] using h i hi hi'
      · intro h i hi hi'
        simpa only [hi', ↓reduceDIte] using h i hi
    rw [hB₁_eq]
    refine hindep.meas_biInter fun i hi ↦ ?_
    have hi' : i ∈ s := (Finset.mem_filter.mp hi).1
    simp only [hi', ↓reduceDIte]
    exact hA_meas i hi'
  have hP_B₂ : P B₂ = ∏ i ∈ s₂, P (if hi : i ∈ s then A i hi else Set.univ) := by
    have hB₂_eq : B₂ = ⋂ i ∈ s₂, if hi : i ∈ s then A i hi else Set.univ := by
      ext ω
      simp only [Set.mem_iInter, B₂, s₂, Finset.mem_filter]
      constructor
      · intro h i hi
        have hi' : i ∈ s := hi.1
        simpa only [hi', ↓reduceDIte] using h i hi hi'
      · intro h i hi hi'
        simpa only [hi', ↓reduceDIte] using h i hi
    rw [hB₂_eq]
    refine hindep.meas_biInter fun i hi ↦ ?_
    have hi' : i ∈ s := (Finset.mem_filter.mp hi).1
    simp only [hi', ↓reduceDIte]
    exact hA_meas i hi'
  rw [h_inter_eq, Measure.prod_prod, hP_B₁, hP_B₂]
  have h_prod_s₁ : ∏ i ∈ s₁, P (if hi : i ∈ s then A i hi else Set.univ) =
      ∏ i ∈ s₁, (P.prod P) (f i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_filter.mp hi
    simp only [hi'.1, ↓reduceDIte]
    exact (h_prod_fst i hi'.1 hi'.2).symm
  have h_prod_s₂ : ∏ i ∈ s₂, P (if hi : i ∈ s then A i hi else Set.univ) =
      ∏ i ∈ s₂, (P.prod P) (f i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_filter.mp hi
    simp only [hi'.1, ↓reduceDIte]
    exact (h_prod_snd i hi'.1 hi'.2).symm
  rw [h_prod_s₁, h_prod_s₂]
  have hs₂_eq : s₂ = s.filter fun i ↦ ¬i.1 ≠ k := by
    ext i
    simp [s₂]
  rw [hs₂_eq]
  exact Finset.prod_filter_mul_prod_filter_not s (fun i : Fin M ↦ i.1 ≠ k)
    (fun i ↦ (P.prod P) (f i))

/-- The single-coordinate coupled family `(copyMap T k, copySigma m k)` inherits
`IsGenRandomOperatorCond` on `P.prod P`. -/
lemma isGenRandomOperatorCond_copyMap {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {xstar : H} {ρ σSq : ℕ → ℝ}
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq) (k : ℕ) :
    IsGenRandomOperatorCond (P.prod P) (copySigma m k) M (copyMap T k) T_det xstar ρ σSq where
  hm_le j hj := by
    dsimp only [copySigma]
    split_ifs with hjk
    · subst hjk
      exact (MeasurableSpace.comap_mono (hcond.hm_le j hj)).trans measurable_snd.comap_le
    · exact (MeasurableSpace.comap_mono (hcond.hm_le j hj)).trans measurable_fst.comap_le
  indep := iIndep_copySigma hcond.hm_le hcond.indep k
  jointly_meas j hj := by
    by_cases hjk : j = k
    · subst hjk
      have hsig : copySigma m j j = (m j).comap Prod.snd := by simp [copySigma]
      have heq : Function.uncurry (copyMap T j j) =
          (Function.uncurry (T j)) ∘ (Prod.map Prod.snd id) := by
        ext ⟨p, u⟩
        simp [copyMap]
      rw [hsig, heq]
      let : MeasurableSpace ((Ω × Ω) × H) := ((m j).comap Prod.snd).prod inferInstance
      let : MeasurableSpace Ω := m j
      exact (hcond.jointly_meas j hj).comp
        (((comap_measurable Prod.snd).comp measurable_fst).prodMk measurable_snd)
    · have hsig : copySigma m k j = (m j).comap Prod.fst := by simp [copySigma, hjk]
      have heq : Function.uncurry (copyMap T k j) =
          (Function.uncurry (T j)) ∘ (Prod.map Prod.fst id) := by
        ext ⟨p, u⟩
        simp [copyMap, hjk]
      rw [hsig, heq]
      let : MeasurableSpace ((Ω × Ω) × H) := ((m j).comap Prod.fst).prod inferInstance
      let : MeasurableSpace Ω := m j
      exact (hcond.jointly_meas j hj).comp
        (((comap_measurable Prod.fst).comp measurable_fst).prodMk measurable_snd)
  memLp_map j hj u := by
    dsimp only [copyMap]
    split_ifs with hjk
    · subst hjk
      have heq : (fun p : Ω × Ω ↦ T j p.2 u) = (fun ω ↦ T j ω u) ∘ Prod.snd := rfl
      rw [heq]
      exact (hcond.memLp_map j hj u).comp_measurePreserving measurePreserving_snd
    · have heq : (fun p : Ω × Ω ↦ T j p.1 u) = (fun ω ↦ T j ω u) ∘ Prod.fst := rfl
      rw [heq]
      exact (hcond.memLp_map j hj u).comp_measurePreserving measurePreserving_fst
  rho_nonneg := hcond.rho_nonneg
  sigmaSq_nonneg := hcond.sigmaSq_nonneg
  bias_le j hj u v := by
    change ∫ p : Ω × Ω, ‖copyMap T k j p u - T_det v‖ ^ 2 ∂(P.prod P) ≤ _
    dsimp only [copyMap]
    split_ifs with hjk
    · subst hjk
      have h_mp := (measurePreserving_snd (μ := P) (ν := P)).map_eq
      have hm_eq : ∫ p : Ω × Ω, ‖T j p.2 u - T_det v‖ ^ 2 ∂(P.prod P) =
          ∫ ω, ‖T j ω u - T_det v‖ ^ 2 ∂P := by
        have h_ae : AEMeasurable (Prod.snd : Ω × Ω → Ω) (P.prod P) := measurable_snd.aemeasurable
        have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T j ω u - T_det v‖ ^ 2)
            (Measure.map Prod.snd (P.prod P)) := by
          rw [h_mp]
          exact ((hcond.memLp_map j hj u).sub
            (memLp_const (T_det v))).aestronglyMeasurable.norm.pow 2
        rw [← integral_map h_ae h_sm, h_mp]
      rw [hm_eq]
      exact hcond.bias_le j hj u v
    · have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
      have hm_eq : ∫ p : Ω × Ω, ‖T j p.1 u - T_det v‖ ^ 2 ∂(P.prod P) =
          ∫ ω, ‖T j ω u - T_det v‖ ^ 2 ∂P := by
        have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) := measurable_fst.aemeasurable
        have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T j ω u - T_det v‖ ^ 2)
            (Measure.map Prod.fst (P.prod P)) := by
          rw [h_mp]
          exact ((hcond.memLp_map j hj u).sub
            (memLp_const (T_det v))).aestronglyMeasurable.norm.pow 2
        rw [← integral_map h_ae h_sm, h_mp]
      rw [hm_eq]
      exact hcond.bias_le j hj u v
  stab_le j hj u v := by
    change ∫ p : Ω × Ω, ‖copyMap T k j p u - copyMap T k j p v‖ ^ 2 ∂(P.prod P) ≤ _
    dsimp only [copyMap]
    split_ifs with hjk
    · subst hjk
      have h_mp := (measurePreserving_snd (μ := P) (ν := P)).map_eq
      have hm_eq : ∫ p : Ω × Ω, ‖T j p.2 u - T j p.2 v‖ ^ 2 ∂(P.prod P) =
          ∫ ω, ‖T j ω u - T j ω v‖ ^ 2 ∂P := by
        have h_ae : AEMeasurable (Prod.snd : Ω × Ω → Ω) (P.prod P) := measurable_snd.aemeasurable
        have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T j ω u - T j ω v‖ ^ 2)
            (Measure.map Prod.snd (P.prod P)) := by
          rw [h_mp]
          exact ((hcond.memLp_map j hj u).sub
            (hcond.memLp_map j hj v)).aestronglyMeasurable.norm.pow 2
        rw [← integral_map h_ae h_sm, h_mp]
      rw [hm_eq]
      exact hcond.stab_le j hj u v
    · have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
      have hm_eq : ∫ p : Ω × Ω, ‖T j p.1 u - T j p.1 v‖ ^ 2 ∂(P.prod P) =
          ∫ ω, ‖T j ω u - T j ω v‖ ^ 2 ∂P := by
        have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) := measurable_fst.aemeasurable
        have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T j ω u - T j ω v‖ ^ 2)
            (Measure.map Prod.fst (P.prod P)) := by
          rw [h_mp]
          exact ((hcond.memLp_map j hj u).sub
            (hcond.memLp_map j hj v)).aestronglyMeasurable.norm.pow 2
        rw [← integral_map h_ae h_sm, h_mp]
      rw [hm_eq]
      exact hcond.stab_le j hj u v

/-- Before coordinate `k`, `sDualOHM` under `copyMap T k` agrees identically with the first
marginal trajectory. -/
lemma sDualOHM_copyMap_eq_of_le {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → Ω → H → H) (x₀ : H) (k : ℕ) {j : ℕ} (hj : j ≤ k) (p : Ω × Ω) :
    sDualOHM N (copyMap T k) x₀ j p = sDualOHM N T x₀ j p.1 := by
  rw [sDualOHM_def, sDualOHM_def]
  refine dualOHM_congr (T₁ := fun i ↦ copyMap T k i p) (T₂ := fun i ↦ T i p.1) fun i hi ↦ ?_
  have hik : i ≠ k := (lt_of_lt_of_le hi hj).ne
  simp [copyMap, hik]

/-- For `k < t < M`, `(⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd` is
independent of `(m t).comap Prod.fst` under `P.prod P`. -/
lemma indep_both_of_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    (hm : ∀ j < M, m j ≤ mΩ) (hindep : iIndep (fun j : Fin M ↦ m j) P)
    {k t : ℕ} (hkt : k < t) (htM : t < M) :
    Indep ((⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd)
      ((m t).comap Prod.fst) (P.prod P) := by
  have hind_fst_t : Indep (⨆ i < t, m i) (m t) P :=
    indep_prefix_of_iIndep hm hindep htM
  have h1 : Indep ((⨆ i < t, m i).comap Prod.fst) ((m t).comap Prod.fst) (P.prod P) := by
    rw [Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    rw [← Set.preimage_inter,
      show Prod.fst ⁻¹' (A ∩ B) = (A ∩ B) ×ˢ Set.univ from by ext; simp,
      show Prod.fst ⁻¹' A = A ×ˢ Set.univ from by ext; simp,
      show Prod.fst ⁻¹' B = B ×ˢ Set.univ from by ext; simp,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one,
      mul_one]
    exact (Indep_iff _ _ P).mp hind_fst_t A B hA hB
  have h2 : Indep ((m k).comap Prod.snd)
      ((⨆ i < t, m i).comap Prod.fst ⊔ (m t).comap Prod.fst) (P.prod P) := by
    have h_prod : Indep (mΩ.comap (Prod.snd : Ω × Ω → Ω))
        (mΩ.comap (Prod.fst : Ω × Ω → Ω)) (P.prod P) := by
      rw [← IndepFun_iff_Indep]
      exact (indepFun_prod measurable_id measurable_id).symm
    have hm_snd_le : (m k).comap Prod.snd ≤ mΩ.comap (Prod.snd : Ω × Ω → Ω) :=
      MeasurableSpace.comap_mono (hm k (lt_trans hkt htM))
    have hm_fst_le : (⨆ i < t, m i).comap Prod.fst ⊔ (m t).comap Prod.fst ≤
        mΩ.comap (Prod.fst : Ω × Ω → Ω) :=
      sup_le (MeasurableSpace.comap_mono (iSup₂_le fun i hi ↦ hm i (lt_trans hi htM)))
        (MeasurableSpace.comap_mono (hm t htM))
    exact indep_of_indep_of_le h_prod hm_snd_le hm_fst_le
  have hm1 : (⨆ i < t, m i).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
    (MeasurableSpace.comap_mono (iSup₂_le fun i hi ↦ hm i (lt_trans hi htM))).trans
      measurable_fst.comap_le
  have hm2 : (m k).comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
    (MeasurableSpace.comap_mono (hm k (lt_trans hkt htM))).trans measurable_snd.comap_le
  have hm3 : (m t).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
    (MeasurableSpace.comap_mono (hm t htM)).trans measurable_fst.comap_le
  have h_sup := h1.sup_left h2 hm1 hm2 hm3
  rwa [MeasurableSpace.comap_iSup,
    show (⨆ i, (⨆ (_ : i < t), m i).comap Prod.fst) = ⨆ i < t, (m i).comap Prod.fst by
      simp only [MeasurableSpace.comap_iSup]] at h_sup

/-- The product $\sigma$-algebra generated by coordinates `i ≠ k` on the first factor and
coordinate `k` on the second factor is independent of `(m k).comap Prod.fst`. -/
lemma indep_not_k_fst_k {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    (hm : ∀ j < M, m j ≤ mΩ) (hindep : iIndep (fun j : Fin M ↦ m j) P)
    {k : ℕ} (hkM : k < M) :
    Indep ((⨆ i ∈ {j : Fin M | j.1 ≠ k}, (m i.1).comap Prod.fst) ⊔ (m k).comap Prod.snd)
      ((m k).comap Prod.fst) (P.prod P) := by
  let S : Set (Fin M) := {j : Fin M | j.1 ≠ k}
  let T : Set (Fin M) := {⟨k, hkM⟩}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hiS hiT
    simp only [Set.mem_ofPred_eq, S] at hiS
    simp only [Set.mem_singleton_iff, T] at hiT
    subst hiT
    exact hiS rfl
  have hind_ST := indep_iSup_of_disjoint (fun i : Fin M ↦ hm i.1 i.2) hindep hST
  have h_k_le : m k ≤ ⨆ i ∈ T, m i.1 :=
    le_iSup₂ (f := fun (j : Fin M) (_ : j ∈ T) ↦ m j.1) ⟨k, hkM⟩ (Set.mem_singleton _)
  have hind_Sk : Indep (⨆ i ∈ S, m i.1) (m k) P :=
    indep_of_indep_of_le_right hind_ST h_k_le
  have hmS : (⨆ i ∈ S, m i.1) ≤ mΩ := iSup₂_le fun i _ ↦ hm i.1 i.2
  have h1 : Indep ((⨆ i ∈ S, m i.1).comap Prod.fst) ((m k).comap Prod.fst) (P.prod P) := by
    rw [Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    rw [← Set.preimage_inter,
      show Prod.fst ⁻¹' (A ∩ B) = (A ∩ B) ×ˢ Set.univ from by ext; simp,
      show Prod.fst ⁻¹' A = A ×ˢ Set.univ from by ext; simp,
      show Prod.fst ⁻¹' B = B ×ˢ Set.univ from by ext; simp,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one,
      mul_one]
    exact (Indep_iff _ _ P).mp hind_Sk A B hA hB
  have h2 : Indep ((m k).comap Prod.snd)
      ((⨆ i ∈ S, m i.1).comap Prod.fst ⊔ (m k).comap Prod.fst) (P.prod P) := by
    have h_prod : Indep (mΩ.comap (Prod.snd : Ω × Ω → Ω))
        (mΩ.comap (Prod.fst : Ω × Ω → Ω)) (P.prod P) := by
      rw [← IndepFun_iff_Indep]
      exact (indepFun_prod measurable_id measurable_id).symm
    exact indep_of_indep_of_le h_prod
      (MeasurableSpace.comap_mono (hm k hkM))
      (sup_le (MeasurableSpace.comap_mono hmS) (MeasurableSpace.comap_mono (hm k hkM)))
  have hm1 : (⨆ i ∈ S, m i.1).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
    (MeasurableSpace.comap_mono hmS).trans measurable_fst.comap_le
  have hm2 : (m k).comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
    (MeasurableSpace.comap_mono (hm k hkM)).trans measurable_snd.comap_le
  have hm3 : (m k).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
    (MeasurableSpace.comap_mono (hm k hkM)).trans measurable_fst.comap_le
  have h_sup := h1.sup_left h2 hm1 hm2 hm3
  simpa only [MeasurableSpace.comap_iSup] using h_sup

/-- Base-step `L²` coupling bound at iterate `k + 1` between `sDualOHM` and its
single-coordinate copy `copyMap T k`. -/
lemma replacement_step_k_plus_one {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hkN : k + 1 < N) (hkM : k < M) :
    ∫ p : Ω × Ω, ‖sDualOHM N T x₀ (k + 1) p.1 - sDualOHM N (copyMap T k) x₀ (k + 1) p‖ ^ 2
        ∂(P.prod P) ≤
      (∫ ω, ‖T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)‖ ^ 2 ∂P) *
        (1 + aCoeff N k * ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) *
          ((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) := by
  let x := sDualOHM N T x₀
  let xk := sDualOHM N (copyMap T k) x₀
  let S := meanMap P T
  have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
    measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
  have hk_lp : MemLp (x k) 2 P :=
    memLp_sDualOHM hN hfix hcond (lt_trans (Nat.lt_succ_self k) hkN) hkM.le
  have hS_meas : Measurable (S k) := (stronglyMeasurable_meanMap hcond hkM).measurable
  have hm_past_le : (⨆ i < k, m i) ≤ mΩ := iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
  have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
  let mH : MeasurableSpace H := inferInstance
  let f_cen : H × Ω → H := fun q ↦ T k q.2 q.1 - S k q.1
  have hf_cen_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f_cen := by
    have hT_swap : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance
        (fun q : H × Ω ↦ T k q.2 q.1) := by
      let : MeasurableSpace (H × Ω) := mH.prod (m k)
      let : MeasurableSpace Ω := m k
      exact (hcond.jointly_meas k hkM).comp (measurable_snd.prodMk measurable_fst)
    exact hT_swap.sub (hS_meas.comp measurable_fst)
  have hf_cen_lp : ∀ u : H, MemLp (fun ω ↦ f_cen (u, ω)) 2 P := fun u ↦
    (hcond.memLp_map k hkM u).sub (memLp_const (S k u))
  have hcen_bd : ∀ u : H, ∫ ω, ‖f_cen (u, ω)‖ ^ 2 ∂P ≤ 2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k :=
    fun u ↦ centered_variance_le hcond hkM u
  have h_cen_lp : MemLp (fun ω ↦ T k ω (x k ω) - S k (x k ω)) 2 P :=
    (memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas hk_lp
      hf_cen_meas hf_cen_lp (by linarith [hcond.rho_nonneg k hkM])
      (hcond.sigmaSq_nonneg k hkM) hcen_bd).1
  have h_cen1_lp : MemLp (fun p : Ω × Ω ↦ T k p.1 (x k p.1) - S k (x k p.1)) 2 (P.prod P) :=
    h_cen_lp.comp_measurePreserving measurePreserving_fst
  have h_cen2_lp : MemLp (fun p : Ω × Ω ↦ T k p.2 (x k p.1) - S k (x k p.1)) 2 (P.prod P) := by
    have hm1 : (⨆ i < k, m i).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
      (MeasurableSpace.comap_mono hm_past_le).trans measurable_fst.comap_le
    have hm2 : (m k).comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
      (MeasurableSpace.comap_mono (hcond.hm_le k hkM)).trans measurable_snd.comap_le
    have hind_p : Indep ((⨆ i < k, m i).comap Prod.fst) ((m k).comap Prod.snd) (P.prod P) := by
      have h_prod : Indep (mΩ.comap (Prod.fst : Ω × Ω → Ω))
          (mΩ.comap (Prod.snd : Ω × Ω → Ω)) (P.prod P) := by
        rw [← IndepFun_iff_Indep]
        exact indepFun_prod measurable_id measurable_id
      exact indep_of_indep_of_le h_prod (MeasurableSpace.comap_mono hm_past_le)
        (MeasurableSpace.comap_mono (hcond.hm_le k hkM))
    have hX_p : Measurable[(⨆ i < k, m i).comap Prod.fst] (fun p : Ω × Ω ↦ x k p.1) :=
      hk_meas.comp (comap_measurable Prod.fst)
    have hf_p : @Measurable (H × (Ω × Ω)) H (mH.prod ((m k).comap Prod.snd)) inferInstance
        (fun q ↦ T k q.2.2 q.1 - S k q.1) := by
      have hT_p : @Measurable (H × (Ω × Ω)) H (mH.prod ((m k).comap Prod.snd)) inferInstance
          (fun q ↦ T k q.2.2 q.1) := by
        let : MeasurableSpace (H × (Ω × Ω)) := mH.prod ((m k).comap Prod.snd)
        let : MeasurableSpace (Ω × Ω) := (m k).comap Prod.snd
        let : MeasurableSpace Ω := m k
        exact (hcond.jointly_meas k hkM).comp
          (((comap_measurable Prod.snd).comp measurable_snd).prodMk measurable_fst)
      exact hT_p.sub (hS_meas.comp measurable_fst)
    have hf_p_lp : ∀ u : H, MemLp (fun p : Ω × Ω ↦ T k p.2 u - S k u) 2 (P.prod P) := fun u ↦
      (hf_cen_lp u).comp_measurePreserving measurePreserving_snd
    have hf_p_bd : ∀ u : H, ∫ p : Ω × Ω, ‖T k p.2 u - S k u‖ ^ 2 ∂(P.prod P) ≤
        2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k := fun u ↦ by
      have h_mp := (measurePreserving_snd (μ := P) (ν := P)).map_eq
      have hm_eq : ∫ p : Ω × Ω, ‖T k p.2 u - S k u‖ ^ 2 ∂(P.prod P) =
          ∫ ω, ‖T k ω u - S k u‖ ^ 2 ∂P := by
        have h_ae : AEMeasurable (Prod.snd : Ω × Ω → Ω) (P.prod P) := measurable_snd.aemeasurable
        have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T k ω u - S k u‖ ^ 2)
            (Measure.map Prod.snd (P.prod P)) := by
          rw [h_mp]
          exact ((hf_cen_lp u).aestronglyMeasurable.norm.pow 2)
        rw [← integral_map h_ae h_sm, h_mp]
      rw [hm_eq]
      exact hcen_bd u
    exact (memLp_two_comp_of_indep hm1 hm2 hind_p hX_p
      (hk_lp.comp_measurePreserving measurePreserving_fst) hf_p hf_p_lp
      (by linarith [hcond.rho_nonneg k hkM]) (hcond.sigmaSq_nonneg k hkM) hf_p_bd).1
  have h_cen1_sq : Integrable (fun p : Ω × Ω ↦ ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2)
      (P.prod P) :=
    (memLp_two_iff_integrable_sq_norm h_cen1_lp.aestronglyMeasurable).mp h_cen1_lp
  have h_cen2_sq : Integrable (fun p : Ω × Ω ↦ ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2)
      (P.prod P) :=
    (memLp_two_iff_integrable_sq_norm h_cen2_lp.aestronglyMeasurable).mp h_cen2_lp
  have h_cross_int : Integrable (fun p : Ω × Ω ↦
      ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ) (P.prod P) :=
    integrable_inner_of_memLp h_cen1_lp h_cen2_lp
  have h_cross_zero :
      ∫ p : Ω × Ω,
        ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ ∂(P.prod P) =
        0 := by
    rw [integral_prod _ h_cross_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω₁ ↦ ?_)
    have h_inner_int : Integrable (fun ω₂ ↦ T k ω₂ (x k ω₁) - S k (x k ω₁)) P :=
      ((hcond.memLp_map k hkM (x k ω₁)).sub (memLp_const (S k (x k ω₁)))).integrable one_le_two
    have h_inner_eq :
        ∫ ω₂, ⟪T k ω₁ (x k ω₁) - S k (x k ω₁), T k ω₂ (x k ω₁) - S k (x k ω₁)⟫_ℝ ∂P =
          ⟪T k ω₁ (x k ω₁) - S k (x k ω₁), ∫ ω₂, (T k ω₂ (x k ω₁) - S k (x k ω₁)) ∂P⟫_ℝ :=
      integral_inner h_inner_int _
    change (∫ ω₂, ⟪T k ω₁ (x k ω₁) - S k (x k ω₁), T k ω₂ (x k ω₁) - S k (x k ω₁)⟫_ℝ ∂P) = 0
    rw [h_inner_eq,
      integral_sub ((hcond.memLp_map k hkM (x k ω₁)).integrable one_le_two) (integrable_const _),
      ← meanMap_def, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
  have h_cen1_eq :
      ∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) =
        ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P := by
    have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
    have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) := measurable_fst.aemeasurable
    have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2)
        (Measure.map Prod.fst (P.prod P)) := by
      rw [h_mp]
      exact h_cen_lp.aestronglyMeasurable.norm.pow 2
    rw [← integral_map h_ae h_sm, h_mp]
  have h_cen2_eq :
      ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) =
        ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P := by
    have h_sq_prod :
        ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) =
          ∫ ω₁, (∫ ω₂, ‖T k ω₂ (x k ω₁) - S k (x k ω₁)‖ ^ 2 ∂P) ∂P :=
      integral_prod _ h_cen2_sq
    have h_sq_meas : @Measurable (H × Ω) ℝ (mH.prod (m k)) inferInstance
        (fun q ↦ ‖f_cen q‖ ^ 2) :=
      (measurable_norm.comp hf_cen_meas).pow_const 2
    have h_sq_int : Integrable (fun ω ↦ ‖f_cen (x k ω, ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm h_cen_lp.aestronglyMeasurable).mp h_cen_lp
    have h_ind := integral_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas
      h_sq_meas.stronglyMeasurable h_sq_int
    exact h_sq_prod.trans h_ind.2.symm
  have h_diff_eq :
      ∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 ∂(P.prod P) =
        2 * ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P := by
    have hexp : ∀ p : Ω × Ω, ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 =
        (‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 -
          2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ) +
          ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 := fun p ↦ by
      rw [show T k p.1 (x k p.1) - T k p.2 (x k p.1) =
        (T k p.1 (x k p.1) - S k (x k p.1)) - (T k p.2 (x k p.1) - S k (x k p.1)) by abel,
        norm_sub_sq_real]
    simp_rw [hexp]
    have h_add_eq := integral_add (h_cen1_sq.sub (h_cross_int.const_mul 2)) h_cen2_sq
    have h_sub_eq := integral_sub h_cen1_sq (h_cross_int.const_mul 2)
    calc
      ∫ p : Ω × Ω,
          ((‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 -
            2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ) +
            ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2) ∂(P.prod P)
          = ∫ p : Ω × Ω,
              (‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 -
                2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ)
                ∂(P.prod P) +
              ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) := h_add_eq
      _ = (∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) -
            ∫ p : Ω × Ω,
              2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ
                ∂(P.prod P)) +
            ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) := by
          rw [h_sub_eq]
      _ = 2 * ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P := by
          rw [integral_const_mul, h_cross_zero, h_cen1_eq, h_cen2_eq]
          ring
  have h_step_pt : ∀ p : Ω × Ω,
      x (k + 1) p.1 - xk (k + 1) p =
        (((N : ℝ) - k - 1) / ((N : ℝ) - k)) • (T k p.1 (x k p.1) - T k p.2 (x k p.1)) := by
    intro p
    dsimp only [x, xk]
    rw [sDualOHM_succ, sDualOHM_succ, sDualOHM_copyMap_eq_of_le N T x₀ k le_rfl p]
    have h_prev :
        (if k = 0 then x₀ else copyMap T k (k - 1) p (sDualOHM N (copyMap T k) x₀ (k - 1) p)) =
          if k = 0 then x₀ else T (k - 1) p.1 (sDualOHM N T x₀ (k - 1) p.1) := by
      cases k with
      | zero => rfl
      | succ m' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [sDualOHM_copyMap_eq_of_le N T x₀ (m' + 1) (Nat.le_succ m') p]
          simp [copyMap]
    rw [h_prev]
    have hTk : copyMap T k k p (sDualOHM N T x₀ k p.1) = T k p.2 (sDualOHM N T x₀ k p.1) := by
      simp [copyMap]
    rw [hTk]
    simp only [smul_sub]
    abel
  have h_norm_eq : ∀ p : Ω × Ω,
      ‖x (k + 1) p.1 - xk (k + 1) p‖ ^ 2 =
        (((N : ℝ) - k - 1) / ((N : ℝ) - k)) ^ 2 *
          ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 := fun p ↦ by
    rw [h_step_pt p, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (fun p : Ω × Ω ↦ ‖x (k + 1) p.1 - xk (k + 1) p‖ ^ 2) =
    fun p : Ω × Ω ↦ (((N : ℝ) - k - 1) / ((N : ℝ) - k)) ^ 2 *
      ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 from funext h_norm_eq]
  rw [integral_const_mul, h_diff_eq]
  have hk1' : (k : ℝ) + 1 < N := by exact_mod_cast hkN
  have hc0 : 0 ≤ ((N : ℝ) - k - 1) / ((N : ℝ) - k) :=
    div_nonneg (by linarith) (by linarith)
  have hc1 : ((N : ℝ) - k - 1) / ((N : ℝ) - k) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hc_sq : (((N : ℝ) - k - 1) / ((N : ℝ) - k)) ^ 2 ≤ ((N : ℝ) - k - 1) / ((N : ℝ) - k) := by
    nlinarith
  have hν_nn : 0 ≤ ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_alg :
      (((N : ℝ) - k - 1) / ((N : ℝ) - k)) * 2 =
        1 + aCoeff N k * ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) *
          ((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) := by
    rw [aCoeff_def, Nat.cast_add, Nat.cast_one]
    have h1 : (N : ℝ) - k ≠ 0 := by linarith
    have h2 : (N : ℝ) - k - 1 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  calc
    (((N : ℝ) - k - 1) / ((N : ℝ) - k)) ^ 2 * (2 * ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P)
        ≤ (((N : ℝ) - k - 1) / ((N : ℝ) - k)) * (2 * ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_right hc_sq (by linarith)
    _ = (∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P) *
          ((((N : ℝ) - k - 1) / ((N : ℝ) - k)) * 2) := by ring
    _ = (∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P) *
          (1 + aCoeff N k * ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) *
            ((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1)) := by rw [h_alg]

end IndependentCopy

end Papers.arxiv_2609_36033

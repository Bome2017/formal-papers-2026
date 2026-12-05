module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2607_12459.LightTailed
public import Papers.arxiv_2607_12459.StableAttraction
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Tail

/-!
# Product-Kernel Light-Tailed Corollary (`cor:product-light`)

Formalizes Corollary `cor:product-light` (Section 1.4 L380–396 and Section 3.3 L959–1015) of
`arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`) under standard Lean axioms, together with
counterexamples showing that the positivity condition `0 < E[g^{≠}(X_1, X_1')]` cannot be omitted
for general bounded-perturbation kernels (`K^{≠} > 0`) on bounded-support weights, unconditional
theorems for the exact product case (`K^{≠} = 0`) and the power-law case (`α > β`), and an
intended-domain Pareto witness (`paretoMeasure 1 2`).

## Main declarations

* `Papers.arxiv_2607_12459.integrable_edge_of_product_bound`,
  `Papers.arxiv_2607_12459.integrable_loop_of_product_bound`,
  `Papers.arxiv_2607_12459.tendstoInMeasure_diag_of_product_bound`: verification of integrability
  and diagonal convergence in probability from `E[X_1^β] < ∞`.
* `Papers.arxiv_2607_12459.cor_product_light`: repaired general Corollary `cor:product-light`
  adding the sharp positivity hypothesis `0 < ∫ p, gNeq p.1 p.2 ∂(μ.prod μ)`.
* `Papers.arxiv_2607_12459.cor_product_light_exact`: unconditional exact product-kernel case
  (`K^{≠} = 0`).
* `Papers.arxiv_2607_12459.cor_product_light_powerLaw`: unconditional power-law case
  (`HasPowerLawTail μ A α` with `β < α`) for arbitrary `K^{≠} ≥ 0`.
* `Papers.arxiv_2607_12459.cor_product_light_unrepaired_counterexample_continuous`,
  `Papers.arxiv_2607_12459.cor_product_light_unrepaired_counterexample`: counterexamples on
  `uniformMeasure 0 1` disproving the unrepaired general statement and (for a measurable
  perturbation) the `thm1` convergence conclusion itself.
* `Papers.arxiv_2607_12459.cor_product_light_pareto_witness`: non-vacuity Pareto witness.

## Formalization Notes

* In `arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`, Section 1.4 Corollary `cor:product-light`
  L380–396 and Section 3.3 L967–971), the bounded perturbation `|g^{≠}(x, y) - B (xy)^β| ≤ K^{≠}`
  with `K^{≠} > 0` and `0 < E[X_1^β] < ∞` does not guarantee `0 < E[g^{≠}(X_1, X_1')]` when `X_1`
  has bounded support (for example `X_1 ~ Unif[0, 1]` with `B = β = K^{≠} = 1` and
  `g^{≠}(x, y) = max(0, xy - 1)` gives `E[g^{≠}(X_1, X_1')] = 0`, and modifying `g^{≠}` on the
  diagonal to `x^2 + 1` with `g^{=}(x) = max(0, x - 1)` makes the specific relative entropy
  equal `⊤` almost surely). Adding `0 < E[g^{≠}(X_1, X_1')]` repairs the general corollary, while
  both the exact product case (`K^{≠} = 0`) and the power-law clause (`α > β`) hold unconditionally.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

open TauCeti.Probability (uniformMeasure)

/-! ### Moment integrability and diagonal convergence in probability -/

section ProductKernelHypotheses

private lemma ae_nonneg_of_Iio_zero_pl {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  (ae_iff.mpr (by simpa [Set.Iio] using hμ0)).mono fun _ hx ↦ not_lt.mp hx

private lemma ae_nonneg_prod_of_Iio_zero {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero_pl hμ0)
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero_pl hμ0)
  exact h1.and h2

/-- Under `|gNeq x y - B * (x * y) ^ β| ≤ KNeq` on `[0, ∞)²`, integrability of `x ↦ x ^ β`
implies integrability of `gNeq` with respect to `μ.prod μ`. -/
theorem integrable_edge_of_product_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {B β KNeq : ℝ} (hB : 0 ≤ B)
    {gNeq : ℝ → ℝ → ℝ} (hgNeq_meas : Measurable (Function.uncurry gNeq))
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ) :
    Integrable (Function.uncurry gNeq) (μ.prod μ) := by
  have hdom : Integrable (fun p : ℝ × ℝ ↦ B * (p.1 ^ β * p.2 ^ β) + KNeq) (μ.prod μ) :=
    ((hβ_int.mul_prod hβ_int).const_mul B).add (integrable_const KNeq)
  refine hdom.mono' hgNeq_meas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_prod_of_Iio_zero hμ0] with p hp
  have hbd := h_edge_bd p.1 p.2 hp.1 hp.2
  rw [Real.mul_rpow hp.1 hp.2] at hbd
  have h1 : |gNeq p.1 p.2| ≤ |gNeq p.1 p.2 - B * (p.1 ^ β * p.2 ^ β)| +
      |B * (p.1 ^ β * p.2 ^ β)| := by
    simpa [sub_add_cancel] using abs_add_le (gNeq p.1 p.2 - B * (p.1 ^ β * p.2 ^ β))
      (B * (p.1 ^ β * p.2 ^ β))
  have hnn : 0 ≤ B * (p.1 ^ β * p.2 ^ β) :=
    mul_nonneg hB (mul_nonneg (Real.rpow_nonneg hp.1 β) (Real.rpow_nonneg hp.2 β))
  rw [abs_of_nonneg hnn] at h1
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
  linarith

/-- Under `|gEq x - C * x ^ β| ≤ KEq` on `[0, ∞)`, integrability of `x ↦ x ^ β` implies
integrability of `gEq` with respect to `μ`. -/
theorem integrable_loop_of_product_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {C β KEq : ℝ} (hC : 0 ≤ C)
    {gEq : ℝ → ℝ} (hgEq_meas : Measurable gEq)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq)
    (hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ) :
    Integrable gEq μ := by
  have hdom : Integrable (fun x : ℝ ↦ C * x ^ β + KEq) μ :=
    (hβ_int.const_mul C).add (integrable_const KEq)
  refine hdom.mono' hgEq_meas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_zero_pl hμ0] with x hx
  have hbd := h_loop_bd x hx
  have h1 : |gEq x| ≤ |gEq x - C * x ^ β| + |C * x ^ β| := by
    simpa [sub_add_cancel] using abs_add_le (gEq x - C * x ^ β) (C * x ^ β)
  have hnn : 0 ≤ C * x ^ β := mul_nonneg hC (Real.rpow_nonneg hx β)
  rw [abs_of_nonneg hnn] at h1
  rw [Real.norm_eq_abs]
  linarith

private lemma diag_event_subset_aux {B β KNeq ε δ mW : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ)
    (hBδM : B * δ * (mW + 1) = ε / 4) {gNeq : ℝ → ℝ → ℝ}
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    {k : ℕ} (hk_pos : (0 : ℝ) < k) (hK_le : KNeq / (k : ℝ) ≤ ε / 2) :
    {x : Fin k → ℝ | ε ≤ |((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i)|} ⊆
      (⋃ i : Fin k, {x : Fin k → ℝ | x i < 0}) ∪
        ({x : Fin k → ℝ | 1 ≤ |((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) - mW|} ∪
          ⋃ i : Fin k, {x : Fin k → ℝ | δ * (k : ℝ) < (x i) ^ β}) := by
  intro x hx
  by_cases hneg : x ∈ ⋃ i : Fin k, {x : Fin k → ℝ | x i < 0}
  · exact Or.inl hneg
  right
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_lt,
    not_le] at hnot
  rcases hnot with ⟨hA, hB_all⟩
  have hx_nn : ∀ i : Fin k, 0 ≤ x i := fun i ↦
    not_lt.mp fun hlt ↦ hneg (Set.mem_iUnion.mpr ⟨i, hlt⟩)
  have hW_nn : ∀ i : Fin k, 0 ≤ (x i) ^ β := fun i ↦ Real.rpow_nonneg (hx_nn i) β
  have hW_le : ∀ i : Fin k, (x i) ^ β ≤ δ * (k : ℝ) := hB_all
  have hsum_le : ((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) ≤ mW + 1 := by
    linarith [(abs_lt.mp hA).2]
  have hg_sum_nn : 0 ≤ ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hgNeq_nn _ _ (hx_nn i) (hx_nn i))
  have hterm_le : ∀ i : Fin k, gNeq (x i) (x i) ≤ B * ((x i) ^ β * (x i) ^ β) + KNeq := by
    intro i
    have hbd := h_edge_bd (x i) (x i) (hx_nn i) (hx_nn i)
    rw [Real.mul_rpow (hx_nn i) (hx_nn i)] at hbd
    linarith [(abs_le.mp hbd).2]
  have hquad_le : ∑ i : Fin k, gNeq (x i) (x i) ≤
      B * (δ * (k : ℝ)) * (∑ i : Fin k, (x i) ^ β) + (k : ℝ) * KNeq := by
    calc ∑ i : Fin k, gNeq (x i) (x i)
        ≤ ∑ i : Fin k, (B * ((x i) ^ β * (x i) ^ β) + KNeq) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = B * (∑ i : Fin k, (x i) ^ β * (x i) ^ β) + (k : ℝ) * KNeq := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ B * (∑ i : Fin k, (δ * (k : ℝ)) * (x i) ^ β) + (k : ℝ) * KNeq := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hW_le i) (hW_nn i)) hB.le)
            le_rfl
      _ = B * (δ * (k : ℝ)) * (∑ i : Fin k, (x i) ^ β) + (k : ℝ) * KNeq := by
          rw [← Finset.mul_sum]; ring
  have hscaled : ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i) ≤
      B * δ * (((k : ℝ))⁻¹ * ∑ i : Fin k, (x i) ^ β) + KNeq / (k : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    calc ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i)
        ≤ ((k : ℝ) ^ 2)⁻¹ * (B * (δ * (k : ℝ)) * (∑ i : Fin k, (x i) ^ β) + (k : ℝ) * KNeq) :=
          mul_le_mul_of_nonneg_left hquad_le (by positivity)
      _ = B * δ * (((k : ℝ))⁻¹ * ∑ i : Fin k, (x i) ^ β) + KNeq / (k : ℝ) := by
          field_simp [hk_ne]
  have h1 : B * δ * (((k : ℝ))⁻¹ * ∑ i : Fin k, (x i) ^ β) ≤ B * δ * (mW + 1) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hx' : ε ≤ ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i) := by
    rw [Set.mem_ofPred_eq, abs_of_nonneg hg_sum_nn] at hx
    exact hx
  linarith

private lemma diag_prob_pi_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0)
    {B β KNeq ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ)
    (hBδM : B * δ * ((∫ x, x ^ β ∂μ) + 1) = ε / 4) {gNeq : ℝ → ℝ → ℝ}
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ) {k : ℕ} (hk_pos : (0 : ℝ) < k)
    (hK_le : KNeq / (k : ℝ) ≤ ε / 2) :
    (Measure.pi fun _ : Fin k ↦ μ).real
        {x : Fin k → ℝ | ε ≤ |((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i)|} ≤
      (∫ x : Fin k → ℝ, |((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) - ∫ y, y ^ β ∂μ|
        ∂(Measure.pi fun _ : Fin k ↦ μ)) +
      (k : ℝ) * μ.real {x : ℝ | δ * (k : ℝ) < x ^ β} := by
  let πk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let mW : ℝ := ∫ x, x ^ β ∂μ
  let N_set : Set (Fin k → ℝ) := ⋃ i : Fin k, {x | x i < 0}
  let A_set : Set (Fin k → ℝ) := {x | 1 ≤ |((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) - mW|}
  let B_set (i : Fin k) : Set (Fin k → ℝ) := {x | δ * (k : ℝ) < (x i) ^ β}
  have hsub := diag_event_subset_aux hB hε hδ hBδM hgNeq_nn h_edge_bd hk_pos hK_le
  have hN_zero : πk N_set = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ) i
    change πk ((fun x : Fin k → ℝ ↦ x i) ⁻¹' Set.Iio 0) = 0
    rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet, hμ0]
  have hN_real : πk.real N_set = 0 := by simp [Measure.real, hN_zero]
  have h1 := measureReal_mono (μ := πk) hsub
  have h2 := measureReal_union_le (μ := πk) N_set (A_set ∪ ⋃ i : Fin k, B_set i)
  have h3 := measureReal_union_le (μ := πk) A_set (⋃ i : Fin k, B_set i)
  have h4 : πk.real (⋃ i : Fin k, B_set i) ≤ ∑ i : Fin k, πk.real (B_set i) := by
    simpa using measureReal_biUnion_finset_le (μ := πk) (s := (Finset.univ : Finset (Fin k)))
      (f := B_set)
  have hA_le : πk.real A_set ≤
      ∫ x : Fin k → ℝ, |((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) - mW| ∂πk := by
    have hsum_int : Integrable (fun x : Fin k → ℝ ↦ ∑ i : Fin k, (x i) ^ β) πk := by
      refine Finset.induction_on (Finset.univ : Finset (Fin k)) ?_ ?_
      · simp
      · intro a s ha ih
        simp_rw [Finset.sum_insert ha]
        have ha_int : Integrable (fun x : Fin k → ℝ ↦ (x a) ^ β) πk :=
          (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ) a).integrable_comp_of_integrable
            hβ_int
        exact ha_int.add ih
    have hf_int : Integrable (fun x : Fin k → ℝ ↦
        |((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) - mW|) πk :=
      ((hsum_int.const_mul _).sub (integrable_const mW)).norm
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := πk)
      (f := fun x : Fin k → ℝ ↦ |((k : ℝ))⁻¹ * (∑ i : Fin k, (x i) ^ β) - mW|)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hf_int 1
    simpa [A_set] using hmarkov
  have hB_eq : ∑ i : Fin k, πk.real (B_set i) = (k : ℝ) * μ.real {x : ℝ | δ * (k : ℝ) < x ^ β} := by
    have hterm (i : Fin k) : πk.real (B_set i) = μ.real {x : ℝ | δ * (k : ℝ) < x ^ β} := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ) i
      have hm : MeasurableSet {x : ℝ | δ * (k : ℝ) < x ^ β} :=
        measurableSet_lt measurable_const (measurable_id.pow_const β)
      change πk.real ((fun x : Fin k → ℝ ↦ x i) ⁻¹' {x : ℝ | δ * (k : ℝ) < x ^ β}) = _
      rw [measureReal_def, measureReal_def, hmp.measure_preimage hm.nullMeasurableSet]
    simp [hterm]
  exact h1.trans (h2.trans (by
    rw [hN_real, zero_add]
    exact h3.trans ((add_le_add le_rfl h4).trans (add_le_add hA_le hB_eq.le))))

private lemma diag_prob_map_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ)
    {gNeq : ℝ → ℝ → ℝ} (hgNeq_meas : Measurable (Function.uncurry gNeq)) (ε : ℝ) (k : ℕ) :
    P.real {ω | ε ≤ ‖((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (X i.val ω) (X i.val ω) - 0‖} =
      (Measure.pi fun _ : Fin k ↦ μ).real
        {x : Fin k → ℝ | ε ≤ |((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i)|} := by
  let Φ (ω : Ω) : Fin k → ℝ := fun i ↦ X i.val ω
  have hΦ_meas : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.val
  have hΦ_map : P.map Φ = Measure.pi fun _ : Fin k ↦ μ := by
    simpa [hX_law] using
      (hX_indep.precomp (@Fin.val_injective k)).map_fun_eq_pi_map fun i : Fin k ↦ hX_meas i.val
  have hS_meas : MeasurableSet
      {x : Fin k → ℝ | ε ≤ |((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i)|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ by
        have hpair : Measurable (fun x : Fin k → ℝ ↦ (x i, x i)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply i)
        exact hgNeq_meas.comp hpair)))
  rw [← hΦ_map, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hΦ_meas hS_meas]
  simp [Set.preimage, Φ, Real.norm_eq_abs]

/-- Diagonal convergence in probability from `E[X_1^β] < ∞` and `|gNeq x y - B * (x * y)^β| ≤ KNeq`,
following the proof of Corollary `cor:product-light` (Section 3.3 L976–1008):
`k⁻² ∑ W_i² ≤ (k⁻¹ max W_i) * (k⁻¹ ∑ W_i)` with `W_i = X_i^β`. -/
theorem tendstoInMeasure_diag_of_product_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (X : ℕ → Ω → ℝ) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ) {B β KNeq : ℝ} (hB : 0 < B)
    {gNeq : ℝ → ℝ → ℝ} (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq))
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ) :
    TendstoInMeasure P
      (fun (k : ℕ) ω ↦ ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (X i.val ω) (X i.val ω)) atTop 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [Pi.zero_apply]
  have hmW_nn : 0 ≤ ∫ x, x ^ β ∂μ :=
    integral_nonneg_of_ae ((ae_nonneg_of_Iio_zero_pl hμ0).mono fun _ hx ↦ Real.rpow_nonneg hx β)
  have hM_pos : 0 < (∫ x, x ^ β ∂μ) + 1 := by positivity
  let δ : ℝ := ε / (4 * B * ((∫ x, x ^ β ∂μ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hBδM : B * δ * ((∫ x, x ^ β ∂μ) + 1) = ε / 4 := by
    dsimp only [δ]; field_simp [hB.ne', hM_pos.ne']
  have hlln := oneSample_L1_LLN μ hβ_int
  have htail_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * μ.real {x : ℝ | δ * (k : ℝ) < x ^ β})
      atTop (𝓝 0) := by
    have h1 := hβ_int.tendsto_mul_measureReal_gt
    have h2 := Tendsto.const_mul_atTop hδ_pos tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).const_mul δ⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    field_simp [hδ_pos.ne']
  have hsum_lim := by simpa only [add_zero] using hlln.add htail_lim
  have hle : ∀ᶠ k : ℕ in atTop,
      P.real {ω | ε ≤ ‖((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (X i.val ω) (X i.val ω) - 0‖} ≤
        (∫ w : Fin k → ℝ, |((k : ℝ))⁻¹ * (∑ i : Fin k, (w i) ^ β) - ∫ x, x ^ β ∂μ|
          ∂(Measure.pi fun _ : Fin k ↦ μ)) +
        (k : ℝ) * μ.real {x : ℝ | δ * (k : ℝ) < x ^ β} := by
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * KNeq / ε) + 1))] with k hk
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hK_le : KNeq / (k : ℝ) ≤ ε / 2 := by
      have hceil : 2 * KNeq / ε < (k : ℝ) := by
        have h2 : Nat.ceil (2 * KNeq / ε) + 1 ≤ k := (le_max_right _ _).trans hk
        have h3 : 2 * KNeq / ε ≤ (Nat.ceil (2 * KNeq / ε) : ℝ) := Nat.le_ceil _
        have h4 : (Nat.ceil (2 * KNeq / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
        linarith
      rw [div_le_iff₀ hk_pos]
      have h5 : 2 * KNeq < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hceil
      linarith
    rw [diag_prob_map_eq P μ X hX_meas hX_indep hX_law hgNeq_meas ε k]
    exact diag_prob_pi_le hμ0 hB hε hδ_pos hBδM hgNeq_nn h_edge_bd hβ_int hk_pos hK_le
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle hsum_lim

/-- For an exact product edge intensity `gNeq(x, y) = B * (x * y)^β` (`B > 0`), `0 < E[X_1^β]`
unconditionally implies `0 < E[gNeq(X_1, X_1')]`. -/
theorem integral_edge_pos_of_exact_product {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {B β : ℝ} (hB : 0 < B) {gNeq : ℝ → ℝ → ℝ}
    (h_exact : ∀ x y, 0 ≤ x → 0 ≤ y → gNeq x y = B * (x * y) ^ β)
    (hβ_pos : 0 < ∫ x, x ^ β ∂μ) :
    0 < ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) := by
  have heq : ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) = B * (∫ x, x ^ β ∂μ) ^ 2 := by
    have hcongr : (fun p : ℝ × ℝ ↦ gNeq p.1 p.2) =ᵐ[μ.prod μ]
        fun p : ℝ × ℝ ↦ B * (p.1 ^ β * p.2 ^ β) := by
      filter_upwards [ae_nonneg_prod_of_Iio_zero hμ0] with p hp
      rw [h_exact p.1 p.2 hp.1 hp.2, Real.mul_rpow hp.1 hp.2]
    rw [integral_congr_ae hcongr, integral_const_mul,
      integral_prod_mul (fun x : ℝ ↦ x ^ β) (fun x : ℝ ↦ x ^ β), sq]
  rw [heq]
  positivity

/-- Under a power-law upper tail `HasPowerLawTail μ A α` (`A > 0`), `B > 0`, `0 < β < α`, and
arbitrary `KNeq ≥ 0`, any nonnegative measurable intensity satisfying
`|gNeq x y - B * (x * y) ^ β| ≤ KNeq` automatically has strictly positive mean
`0 < ∫ p, gNeq p.1 p.2 ∂(μ.prod μ)`. -/
theorem integral_edge_pos_of_hasPowerLawTail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α B β KNeq : ℝ} (hA : 0 < A) (hB : 0 < B) (hβ : 0 < β)
    (hβα : β < α) (hKNeq : 0 ≤ KNeq) (htail : HasPowerLawTail μ A α) {gNeq : ℝ → ℝ → ℝ}
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq))
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq) :
    0 < ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) := by
  have hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ :=
    integrable_rpow_of_hasPowerLawTail hμ0 htail hβ hβα
  have hint : Integrable (Function.uncurry gNeq) (μ.prod μ) :=
    integrable_edge_of_product_bound hμ0 hB.le hgNeq_meas h_edge_bd hβ_int
  have hev : ∀ᶠ x : ℝ in atTop, A / 2 < x ^ α * μ.real (Set.Ioi x) :=
    ((hasPowerLawTail_def μ A α).mp htail).eventually (eventually_gt_nhds (half_lt_self hA))
  rcases Filter.eventually_atTop.mp hev with ⟨x₀, hx₀⟩
  let M : ℝ := max (max x₀ 1) (((KNeq + 1) / B) ^ ((2 * β)⁻¹))
  have hM_ge1 : 1 ≤ M := (le_max_right x₀ 1).trans (le_max_left _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hμM_pos : 0 < μ.real (Set.Ioi M) := by
    have hprod := (half_pos hA).trans (hx₀ M ((le_max_left x₀ 1).trans (le_max_left _ _)))
    exact pos_of_mul_pos_right hprod (Real.rpow_nonneg hM_pos.le α)
  have hM_pow : KNeq + 1 ≤ B * (M * M) ^ β := by
    have h1 : ((KNeq + 1) / B) ^ ((2 * β)⁻¹) ≤ M := le_max_right _ _
    have hbase : 0 ≤ (KNeq + 1) / B := by positivity
    have h2 : (((KNeq + 1) / B) ^ ((2 * β)⁻¹)) ^ (2 * β) ≤ M ^ (2 * β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h1 (by positivity)
    rw [← Real.rpow_mul hbase, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
    have h3 : (M * M) ^ β = M ^ (2 * β) := by
      rw [← sq, ← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le]; push_cast; rfl
    rw [h3]
    exact (div_le_iff₀ hB).mp h2 |>.trans_eq (mul_comm _ _)
  let S : Set (ℝ × ℝ) := Set.Ioi M ×ˢ Set.Ioi M
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  have hS_real : (μ.prod μ).real S = μ.real (Set.Ioi M) * μ.real (Set.Ioi M) := by
    simp [S, Measure.real, Measure.prod_prod]
  have hS_pos : 0 < (μ.prod μ).real S := by rw [hS_real]; exact mul_pos hμM_pos hμM_pos
  have hae_nn : 0 ≤ᵐ[μ.prod μ] Function.uncurry gNeq :=
    (ae_nonneg_prod_of_Iio_zero hμ0).mono fun p hp ↦ hgNeq_nn p.1 p.2 hp.1 hp.2
  calc 0 < (μ.prod μ).real S * 1 := by simpa using hS_pos
    _ = ∫ _ in S, (1 : ℝ) ∂(μ.prod μ) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ p in S, gNeq p.1 p.2 ∂(μ.prod μ) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
          hS_meas fun p hp ↦ ?_
        have hp1 : 0 ≤ p.1 := hM_pos.le.trans hp.1.le
        have hp2 : 0 ≤ p.2 := hM_pos.le.trans hp.2.le
        have hbd := (abs_le.mp (h_edge_bd p.1 p.2 hp1 hp2)).1
        have hmono : B * (M * M) ^ β ≤ B * (p.1 * p.2) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (mul_le_mul hp.1.le hp.2.le hM_pos.le hp1) hβ.le) hB.le
        linarith
    _ ≤ ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) := setIntegral_le_integral hint hae_nn

end ProductKernelHypotheses

/-! ### Corollary `cor:product-light` (repaired general, exact product, and power-law forms) -/

section ProductLightCorollaries

/-- **Corollary `cor:product-light` (repaired general statement, Section 1.4 L380–396)**:
for i.i.d. nonnegative vertex weights `(X_i)` with `0 < E[X_1^β] < ∞` and intensities satisfying
`|gNeq(x, y) - B (xy)^β| ≤ KNeq`, `|gEq(x) - C x^β| ≤ KEq`, together with the sharp positivity
condition `0 < E[gNeq(X_1, X_1')]` (which cannot be omitted when `KNeq > 0` on bounded weights),
all conditions of `(\Box)` hold and Theorem `thm1` applies. -/
theorem cor_product_light {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0)
    (X : ℕ → Ω → ℝ) (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = μ) {B β C KNeq KEq : ℝ} (hB : 0 < B) (_hβ : 0 < β)
    (hC : 0 ≤ C) (_hKNeq : 0 ≤ KNeq) (_hKEq : 0 ≤ KEq) (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ)
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (hgEq_meas : Measurable gEq)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq)
    (hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ) (_hβ_pos : 0 < ∫ x, x ^ β ∂μ)
    (h_edge_pos : 0 < ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ)) :
    let qNeq := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ); let qEq := ∫ x, gEq x ∂μ
    let pNeq := expConnProb qNeq; let pEq := expConnProb ((qNeq + qEq) / 2)
    (∀ ℓ L (hℓ : ℓ ≤ L), Integrable (fun ω : Ω ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
        (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
        (fun i : Fin (m ^ L) ↦ X i.val ω)) (fun e ↦ if e.IsDiag then pEq else pNeq)) P) ∧
    (∀ ℓ : ℕ, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ s.1) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L},
      ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ s.1) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P) atTop (𝓝 0) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ ω : Ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P) atTop (𝓝 0) :=
  thm1 P m hm μ hμ0 X hX_meas hX_indep hX_law gNeq hsym gEq hgNeq_nn hgEq_nn hgNeq_meas hgEq_meas
    (integrable_edge_of_product_bound hμ0 hB.le hgNeq_meas h_edge_bd hβ_int) h_edge_pos
    (integrable_loop_of_product_bound hμ0 hC hgEq_meas h_loop_bd hβ_int)
    (tendstoInMeasure_diag_of_product_bound P μ hμ0 X hX_meas hX_indep hX_law hB hgNeq_nn
      hgNeq_meas h_edge_bd hβ_int)

/-- Connection probabilities of the `ℓ`-times renormalised light-tailed diluted graph. -/
abbrev lightDilutedConnProb {Ω : Type*} (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ)
    (X : ℕ → Ω → ℝ) (ω : Ω) : Sym2 (Fin (m ^ (L - ℓ))) → unitInterval :=
  renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
    (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
    (fun i : Fin (m ^ L) ↦ X i.val ω)

/-- Connection probabilities of the limiting homogeneous Erdős–Rényi random graph. -/
abbrev erLimitConnProb (V : Type*) [DecidableEq V] (pNeq pEq : unitInterval) :
    Sym2 V → unitInterval :=
  fun e ↦ if e.IsDiag then pEq else pNeq

/-- **Corollary `cor:product-light` (unconditional exact product-kernel case `K^{≠} = 0`)**:
when `gNeq(x, y) = B (xy)^β` on `[0, ∞)²`, `0 < E[X_1^β] < ∞` unconditionally implies
`0 < E[gNeq(X_1, X_1')]` and the full conclusion of Theorem `thm1`. -/
theorem cor_product_light_exact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (X : ℕ → Ω → ℝ) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ) {B β C KEq : ℝ} (hB : 0 < B)
    (hβ : 0 < β) (hC : 0 ≤ C) (hKEq : 0 ≤ KEq) (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ)
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (hgEq_meas : Measurable gEq)
    (h_edge_exact : ∀ x y, 0 ≤ x → 0 ≤ y → gNeq x y = B * (x * y) ^ β)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq)
    (hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ) (hβ_pos : 0 < ∫ x, x ^ β ∂μ) :
    let qNeq := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ); let qEq := ∫ x, gEq x ∂μ
    let pNeq := expConnProb qNeq; let pEq := expConnProb ((qNeq + qEq) / 2)
    (∀ ℓ L (hℓ : ℓ ≤ L), Integrable (fun ω : Ω ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (lightDilutedConnProb m L ℓ hℓ hm gNeq hsym gEq X ω) (erLimitConnProb _ pNeq pEq)) P) ∧
    (∀ ℓ : ℕ, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ ∫ ω : Ω, totalSpecificKL
      (Fin (m ^ (s.1 - ℓ))) (lightDilutedConnProb m s.1 ℓ s.2 hm gNeq hsym gEq X ω)
      (erLimitConnProb _ pNeq pEq) ∂P)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
      (lightDilutedConnProb m s.1 ℓ s.2 hm gNeq hsym gEq X ω)
      (erLimitConnProb _ pNeq pEq) ∂P) atTop (𝓝 0) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ ω : Ω, totalSpecificKLENNReal
      (Fin (m ^ (L - ℓ))) (lightDilutedConnProb m L ℓ hℓ hm gNeq hsym gEq X ω)
      (erLimitConnProb _ pNeq pEq) ∂P) atTop (𝓝 0) :=
  cor_product_light P m hm μ hμ0 X hX_meas hX_indep hX_law hB hβ hC le_rfl hKEq gNeq hsym gEq
    hgNeq_nn hgEq_nn hgNeq_meas hgEq_meas
    (fun x y hx hy ↦ by simp [h_edge_exact x y hx hy]) h_loop_bd hβ_int hβ_pos
    (integral_edge_pos_of_exact_product hμ0 hB h_edge_exact hβ_pos)

/-- **Corollary `cor:product-light` (unconditional power-law clause, Section 1.4 L391–396)**:
whenever `HasPowerLawTail μ A α` (`A > 0`) and `0 < β < α`, both `0 < E[X_1^β] < ∞` and
`0 < E[gNeq(X_1, X_1')]` hold unconditionally for arbitrary `KNeq ≥ 0`, and Theorem `thm1`
applies. -/
theorem cor_product_light_powerLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (X : ℕ → Ω → ℝ) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μ) {A α B β C KNeq KEq : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hβ : 0 < β) (hβα : β < α) (hC : 0 ≤ C) (hKNeq : 0 ≤ KNeq)
    (hKEq : 0 ≤ KEq) (htail : HasPowerLawTail μ A α) (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ)
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (hgEq_meas : Measurable gEq)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) :
    let qNeq := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ); let qEq := ∫ x, gEq x ∂μ
    let pNeq := expConnProb qNeq; let pEq := expConnProb ((qNeq + qEq) / 2)
    (Integrable (fun x : ℝ ↦ x ^ β) μ ↔ β < α) ∧
    (∀ ℓ L (hℓ : ℓ ≤ L), Integrable (fun ω : Ω ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (lightDilutedConnProb m L ℓ hℓ hm gNeq hsym gEq X ω) (erLimitConnProb _ pNeq pEq)) P) ∧
    (∀ ℓ : ℕ, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ ∫ ω : Ω, totalSpecificKL
      (Fin (m ^ (s.1 - ℓ))) (lightDilutedConnProb m s.1 ℓ s.2 hm gNeq hsym gEq X ω)
      (erLimitConnProb _ pNeq pEq) ∂P)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
      (lightDilutedConnProb m s.1 ℓ s.2 hm gNeq hsym gEq X ω)
      (erLimitConnProb _ pNeq pEq) ∂P) atTop (𝓝 0) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ ω : Ω, totalSpecificKLENNReal
      (Fin (m ^ (L - ℓ))) (lightDilutedConnProb m L ℓ hℓ hm gNeq hsym gEq X ω)
      (erLimitConnProb _ pNeq pEq) ∂P) atTop (𝓝 0) :=
  ⟨integrable_rpow_iff_of_hasPowerLawTail hμ0 hA hβ htail,
    cor_product_light P m hm μ hμ0 X hX_meas hX_indep hX_law hB hβ hC hKNeq hKEq gNeq hsym gEq
      hgNeq_nn hgEq_nn hgNeq_meas hgEq_meas h_edge_bd h_loop_bd
      (integrable_rpow_of_hasPowerLawTail hμ0 htail hβ hβα)
      (integral_rpow_pos_of_hasPowerLawTail hμ0 hA htail hβ hβα)
      (integral_edge_pos_of_hasPowerLawTail hμ0 hA hB hβ hβα hKNeq htail hgNeq_nn hgNeq_meas
        h_edge_bd)⟩

end ProductLightCorollaries

/-! ### Counterexamples to unrepaired `cor:product-light` and intended-domain Pareto witness -/

section CounterexamplesAndWitness

private lemma ae_mem_Icc_uniformMeasure : ∀ᵐ x ∂uniformMeasure 0 1, x ∈ Set.Icc (0 : ℝ) 1 :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩

private lemma uniformMeasure_Iio_zero : uniformMeasure 0 1 (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr (ae_mem_Icc_uniformMeasure.mono fun _ hx hlt ↦
    not_lt_of_ge hx.1 (Set.mem_Iio.mp hlt))

private lemma integral_id_uniformMeasure : ∫ x : ℝ, x ∂uniformMeasure 0 1 = 1 / 2 := by
  simpa using TauCeti.Probability.integral_id_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)

/-- **Continuous counterexample to unrepaired `cor:product-light`**: taking `μ = uniformMeasure 0 1`
with `B = β = C = KNeq = KEq = 1` and continuous intensities `gNeq(x, y) = max 0 (x * y - 1)`,
`gEq(x) = x` satisfies every literal hypothesis of `cor:product-light` (including
`0 < E[X_1^β] = 1 / 2 < ∞`), yet `E[gNeq(X_1, X_1')] = 0`, so `(\Box)` in Theorem `thm1` fails. -/
theorem cor_product_light_unrepaired_counterexample_continuous :
    let μ : Measure ℝ := uniformMeasure 0 1
    let gNeq : ℝ → ℝ → ℝ := fun x y ↦ max 0 (x * y - 1)
    let gEq : ℝ → ℝ := fun x ↦ x
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      (∀ x y, gNeq x y = gNeq y x) ∧ (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) ∧
      Continuous (Function.uncurry gNeq) ∧ (∀ x, 0 ≤ x → 0 ≤ gEq x) ∧ Continuous gEq ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - 1 * (x * y) ^ (1 : ℝ)| ≤ 1) ∧
      (∀ x, 0 ≤ x → |gEq x - 1 * x ^ (1 : ℝ)| ≤ 1) ∧
      Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) μ ∧ 0 < ∫ x : ℝ, x ^ (1 : ℝ) ∂μ ∧
      ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) = 0 := by
  intro μ gNeq gEq
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hcont_neq : Continuous (Function.uncurry gNeq) := by
    change Continuous fun p : ℝ × ℝ ↦ max 0 (p.1 * p.2 - 1)
    fun_prop
  have hcont_eq : Continuous gEq := continuous_id
  have hint_id : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) μ := by
    have hbd : ∀ᵐ x ∂μ, ‖x ^ (1 : ℝ)‖ ≤ 1 :=
      ae_mem_Icc_uniformMeasure.mono fun x hx ↦ by
        simp [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hx.1, hx.2]
    exact Integrable.of_bound (continuous_id.pow 1 |>.aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ by simp)) 1 hbd
  have hpos : 0 < ∫ x : ℝ, x ^ (1 : ℝ) ∂μ := by
    simp only [Real.rpow_one, μ, integral_id_uniformMeasure]; norm_num
  have hzero : ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) = 0 := by
    have hae : (fun p : ℝ × ℝ ↦ gNeq p.1 p.2) =ᵐ[μ.prod μ] fun _ ↦ (0 : ℝ) := by
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_uniformMeasure
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_uniformMeasure
      filter_upwards [h1.and h2] with p hp
      have hmul : p.1 * p.2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      simp [gNeq, sub_nonpos.mpr hmul]
    rw [integral_congr_ae hae, integral_zero]
  refine ⟨hprob, uniformMeasure_Iio_zero, fun x y ↦ by simp [gNeq, mul_comm],
    fun _ _ _ _ ↦ le_max_left _ _, hcont_neq, fun _ hx ↦ hx, hcont_eq, fun x y hx hy ↦ ?_,
    fun x _ ↦ by simp [gEq], hint_id, hpos, hzero⟩
  dsimp only [gNeq]; rw [Real.rpow_one, one_mul, abs_le]
  constructor
  · linarith [le_max_right (0 : ℝ) (x * y - 1)]
  · rcases le_total (x * y) 1 with hle | hge
    · rw [max_eq_left (by linarith)]; linarith [mul_nonneg hx hy]
    · rw [max_eq_right (by linarith)]; linarith

/-- **Strong counterexample to unrepaired `cor:product-light`**: taking i.i.d.
`X_i ~ uniformMeasure 0 1` on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ uniformMeasure 0 1))`,
`B = β = C = KNeq = KEq = 1`, symmetric measurable
`gNeq(x, y) = if x = y then x^2 + 1 else max 0 (x * y - 1)`, and `gEq(x) = max 0 (x - 1)`
satisfies every literal hypothesis of `cor:product-light`, yet `qNeq = 0`, `qEq = 0`, and for
every block size `m ≥ 2` and every `ℓ ≤ L`,
`∫⁻ ω, totalSpecificKLENNReal ... ∂P = ⊤` (disproving both `(\Box)` and the convergence
conclusion of `thm1`). -/
theorem cor_product_light_unrepaired_counterexample :
    let μ : Measure ℝ := uniformMeasure 0 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i u ↦ u i
    let gNeq : ℝ → ℝ → ℝ := fun x y ↦ if x = y then x ^ 2 + 1 else max 0 (x * y - 1)
    let gEq : ℝ → ℝ := fun x ↦ max 0 (x - 1)
    let qNeq : ℝ := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ)
    let qEq : ℝ := ∫ x : ℝ, gEq x ∂μ
    let pNeq : unitInterval := expConnProb qNeq
    let pEq : unitInterval := expConnProb ((qNeq + qEq) / 2)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ μ (Set.Iio 0) = 0 ∧
      (∀ i, AEMeasurable (X i) P) ∧ iIndepFun X P ∧ (∀ i, P.map (X i) = μ) ∧
      (∀ x y, gNeq x y = gNeq y x) ∧ (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) ∧
      Measurable (Function.uncurry gNeq) ∧ (∀ x, 0 ≤ x → 0 ≤ gEq x) ∧ Measurable gEq ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - 1 * (x * y) ^ (1 : ℝ)| ≤ 1) ∧
      (∀ x, 0 ≤ x → |gEq x - 1 * x ^ (1 : ℝ)| ≤ 1) ∧
      Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) μ ∧ 0 < ∫ x : ℝ, x ^ (1 : ℝ) ∂μ ∧
      qNeq = 0 ∧ qEq = 0 ∧
      ∀ (m : ℕ) (hm : 2 ≤ m) (ℓ L : ℕ) (hℓ : ℓ ≤ L),
        ∫⁻ ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
          (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
            (dilutedEdgeIntensity_symm m ℓ (fun x y ↦ by
              dsimp only [gNeq]; by_cases h : x = y <;> simp [h, eq_comm, mul_comm]))
            (dilutedLoopIntensity m ℓ gEq) (fun i : Fin (m ^ L) ↦ X i.val ω))
          (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P = ⊤ := by
  intro μ P X gNeq gEq qNeq qEq pNeq pEq
  have hprob_μ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob_P : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (measurable_pi_apply i).aemeasurable
  have hX_indep : iIndepFun X P := by
    simpa [P, X] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) fun _ ↦ measurable_id
  have hX_law : ∀ i, P.map (X i) = μ := fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i
  have hsym : ∀ x y, gNeq x y = gNeq y x := fun x y ↦ by
    dsimp only [gNeq]; by_cases h : x = y <;> simp [h, eq_comm, mul_comm]
  have hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y := fun x y _ _ ↦ by
    dsimp only [gNeq]; split_ifs
    · positivity
    · exact le_max_left _ _
  have hgNeq_meas : Measurable (Function.uncurry gNeq) := by
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    change Measurable fun p : ℝ × ℝ ↦ if p.1 = p.2 then p.1 ^ 2 + 1 else max 0 (p.1 * p.2 - 1)
    exact Measurable.ite hdiag (by fun_prop) (by fun_prop)
  have hgEq_meas : Measurable gEq := by
    change Measurable fun x : ℝ ↦ max 0 (x - 1); fun_prop
  have h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - 1 * (x * y) ^ (1 : ℝ)| ≤ 1 := by
    intro x y hx hy
    dsimp only [gNeq]; rw [Real.rpow_one, one_mul]
    split_ifs with hxy
    · subst hxy; rw [show x ^ 2 + 1 - x * x = 1 by ring, abs_one]
    · rw [abs_le]; constructor
      · linarith [le_max_right (0 : ℝ) (x * y - 1)]
      · rcases le_total (x * y) 1 with hle | hge
        · rw [max_eq_left (by linarith)]; linarith [mul_nonneg hx hy]
        · rw [max_eq_right (by linarith)]; linarith
  have h_loop_bd : ∀ x, 0 ≤ x → |gEq x - 1 * x ^ (1 : ℝ)| ≤ 1 := by
    intro x hx
    dsimp only [gEq]; rw [Real.rpow_one, one_mul, abs_le]; constructor
    · linarith [le_max_right (0 : ℝ) (x - 1)]
    · rcases le_total x 1 with hle | hge
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
  have hint_id : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) μ := by
    have hbd : ∀ᵐ x ∂μ, ‖x ^ (1 : ℝ)‖ ≤ 1 :=
      ae_mem_Icc_uniformMeasure.mono fun x hx ↦ by
        simp [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hx.1, hx.2]
    exact Integrable.of_bound (continuous_id.pow 1 |>.aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ by simp)) 1 hbd
  have hpos : 0 < ∫ x : ℝ, x ^ (1 : ℝ) ∂μ := by
    simp only [Real.rpow_one, μ, integral_id_uniformMeasure]; norm_num
  have hdiag_zero : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.prod_apply hmeas]
    have hsec : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
      have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [heq]; dsimp only [μ]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; simp
    have hsec' : ∀ x : ℝ, μ {x} = 0 := fun x ↦ by
      dsimp only [μ]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; simp
    simp [hsec']
  have hqNeq : qNeq = 0 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_uniformMeasure
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_uniformMeasure
    have h3 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 :=
      ae_iff.mpr (by simpa using hdiag_zero)
    have hae : (fun p : ℝ × ℝ ↦ gNeq p.1 p.2) =ᵐ[μ.prod μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h1, h2, h3] with p hp1 hp2 hne
      have hmul : p.1 * p.2 ≤ 1 := by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
      simp [gNeq, hne, sub_nonpos.mpr hmul]
    rw [show qNeq = ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ) from rfl, integral_congr_ae hae,
      integral_zero]
  have hqEq : qEq = 0 := by
    have hae : gEq =ᵐ[μ] fun _ ↦ (0 : ℝ) := ae_mem_Icc_uniformMeasure.mono fun x hx ↦ by
      simp [gEq, sub_nonpos.mpr hx.2]
    rw [show qEq = ∫ x : ℝ, gEq x ∂μ from rfl, integral_congr_ae hae, integral_zero]
  refine ⟨hprob_μ, hprob_P, uniformMeasure_Iio_zero, hX_meas, hX_indep, hX_law, hsym, hgNeq_nn,
    hgNeq_meas, fun _ _ ↦ le_max_left _ _, hgEq_meas, h_edge_bd, h_loop_bd, hint_id, hpos,
    hqNeq, hqEq, fun m hm ℓ L hℓ ↦ ?_⟩
  have hpEq0 : pEq = 0 := by
    apply Subtype.ext
    dsimp only [pEq]
    rw [hqNeq, hqEq, add_zero, zero_div, coe_expConnProb_of_nonneg le_rfl]
    simp
  have hkl_top : ∀ ω : ℕ → ℝ, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
      (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
        (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
        (fun i : Fin (m ^ L) ↦ X i.val ω))
      (fun e ↦ if e.IsDiag then pEq else pNeq) = ⊤ := by
    intro ω
    rw [totalSpecificKLENNReal_def]
    suffices hloop : specificLoopKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) = ⊤ by
      rw [hloop, add_top]
    rw [specificLoopKLENNReal_def, klDiv_loopGraphLaw_eq_sum]
    have hinv_ne_zero : ENNReal.ofReal ((Fintype.card (Fin (m ^ (L - ℓ))) : ℝ))⁻¹ ≠ 0 := by
      refine (ENNReal.ofReal_pos.mpr ?_).ne'
      simp only [Fintype.card_fin, inv_pos, Nat.cast_pos]
      exact pow_pos (by omega) _
    let I0 : Fin (m ^ (L - ℓ)) := ⟨0, pow_pos (by omega) (L - ℓ)⟩
    have hI0 : I0 ∈ (Finset.univ : Finset (Fin (m ^ (L - ℓ)))) := Finset.mem_univ _
    have hsum_top : ∑ I : Fin (m ^ (L - ℓ)), binaryKL
        (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω) s(I, I))
        (if s(I, I).IsDiag then pEq else pNeq) = ⊤ := by
      refine eq_top_iff.mpr (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hI0))
      have hdiagI0 : (s(I0, I0) : Sym2 (Fin (m ^ (L - ℓ)))).IsDiag := Sym2.diag_isDiag I0
      simp only [hdiagI0, ↓reduceIte, hpEq0, renormConnProb_diag]
      have harg_pos : 0 < (renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
          (dilutedEdgeIntensity m ℓ gNeq) (fun i : Fin (m ^ L) ↦ X i.val ω) I0 I0 +
          renormLoopIntensity (blockAgg m L ℓ hℓ hm) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω) I0) / 2 := by
        have hloop_nn : 0 ≤ renormLoopIntensity (blockAgg m L ℓ hℓ hm)
            (dilutedLoopIntensity m ℓ gEq) (fun i : Fin (m ^ L) ↦ X i.val ω) I0 := by
          rw [renormLoopIntensity_def]
          refine Finset.sum_nonneg fun i _ ↦ ?_
          rw [dilutedLoopIntensity_apply]
          exact mul_nonneg (by positivity) (le_max_left (0 : ℝ) _)
        have hedge_pos : 0 < renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
            (dilutedEdgeIntensity m ℓ gNeq) (fun i : Fin (m ^ L) ↦ X i.val ω) I0 I0 := by
          rw [renormEdgeIntensity_def]
          have hfib_ne : (Finset.univ.filter fun i : Fin (m ^ L) ↦
              blockAgg m L ℓ hℓ hm i = I0).Nonempty := by
            rw [← Finset.card_pos, card_blockAgg_fiber m L ℓ hℓ hm I0]
            exact pow_pos (by omega) ℓ
          rcases hfib_ne with ⟨i0, hi0⟩
          have hterm_nn : ∀ i : Fin (m ^ L), ∀ j : Fin (m ^ L),
              0 ≤ dilutedEdgeIntensity m ℓ gNeq (X i.val ω) (X j.val ω) := fun i j ↦ by
            rw [dilutedEdgeIntensity_apply]
            refine mul_nonneg (by positivity) ?_
            dsimp only [gNeq]; split_ifs
            · positivity
            · exact le_max_left _ _
          have hsingle : dilutedEdgeIntensity m ℓ gNeq (X i0.val ω) (X i0.val ω) ≤
              ∑ i with blockAgg m L ℓ hℓ hm i = I0, ∑ j with blockAgg m L ℓ hℓ hm j = I0,
                dilutedEdgeIntensity m ℓ gNeq (X i.val ω) (X j.val ω) := by
            refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦
              ∑ j with blockAgg m L ℓ hℓ hm j = I0,
                dilutedEdgeIntensity m ℓ gNeq (X i.val ω) (X j.val ω))
              (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j) hi0)
            exact Finset.single_le_sum (fun j _ ↦ hterm_nn i0 j) hi0
          have hdiag_pos : 0 < dilutedEdgeIntensity m ℓ gNeq (X i0.val ω) (X i0.val ω) := by
            rw [dilutedEdgeIntensity_apply]
            have hm_pos : (0 : ℝ) < ((m : ℝ) ^ (2 * ℓ))⁻¹ := by
              have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity
            have hval : 0 < gNeq (X i0.val ω) (X i0.val ω) := by
              dsimp only [gNeq]; simp only [↓reduceIte]; positivity
            exact mul_pos hm_pos hval
          exact hdiag_pos.trans_le hsingle
        linarith
      have hp_pos : (0 : ℝ) < (expConnProb ((renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
          (dilutedEdgeIntensity m ℓ gNeq) (fun i : Fin (m ^ L) ↦ X i.val ω) I0 I0 +
          renormLoopIntensity (blockAgg m L ℓ hℓ hm) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω) I0) / 2) : ℝ) :=
        coe_expConnProb_pos_of_pos harg_pos
      have hne : expConnProb ((renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
          (dilutedEdgeIntensity m ℓ gNeq) (fun i : Fin (m ^ L) ↦ X i.val ω) I0 I0 +
          renormLoopIntensity (blockAgg m L ℓ hℓ hm) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω) I0) / 2) ≠ 0 := by
        intro h0; rw [h0] at hp_pos; exact lt_irrefl 0 hp_pos
      rw [binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rw [hsum_top, ENNReal.mul_top hinv_ne_zero]
  simp [hkl_top]

/-- **Non-vacuity Pareto witness for `cor_product_light` and `cor_product_light_powerLaw`**:
`paretoMeasure 1 2` (`α = 2 > β = 1`, `A = B = C = KNeq = KEq = 1`, `gNeq(x, y) = x * y`,
`gEq(x) = x`) jointly satisfies all hypotheses of `cor_product_light`, `cor_product_light_powerLaw`,
and `thm1`, and yields the full uniform `ℝ`/`ℝ≥0∞` convergence conclusion for every `m ≥ 2`. -/
theorem cor_product_light_pareto_witness :
    let μ : Measure ℝ := paretoMeasure 1 2
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i u ↦ u i
    let α : ℝ := 2; let β : ℝ := 1; let A : ℝ := 1; let B : ℝ := 1; let C : ℝ := 1
    let KNeq : ℝ := 1; let KEq : ℝ := 1
    let gNeq : ℝ → ℝ → ℝ := invEdgeIntensity 1; let gEq : ℝ → ℝ := invLoopIntensity 1
    let qNeq : ℝ := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ)
    let qEq : ℝ := ∫ x : ℝ, gEq x ∂μ
    let pNeq : unitInterval := expConnProb qNeq
    let pEq : unitInterval := expConnProb ((qNeq + qEq) / 2)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ μ (Set.Iio 0) = 0 ∧
      0 < A ∧ 0 < B ∧ 0 < β ∧ β < α ∧ 0 ≤ C ∧ 0 ≤ KNeq ∧ 0 ≤ KEq ∧
      HasPowerLawTail μ A α ∧ Integrable (fun x : ℝ ↦ x ^ β) μ ∧ 0 < ∫ x : ℝ, x ^ β ∂μ ∧
      0 < qNeq ∧
      ∀ (m : ℕ) (hm : 2 ≤ m),
        (∀ ℓ L (hℓ : ℓ ≤ L), Integrable (fun ω ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
          (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
            (dilutedEdgeIntensity_symm m ℓ (invEdgeIntensity_symm 1))
            (dilutedLoopIntensity m ℓ gEq) (fun i : Fin (m ^ L) ↦ X i.val ω))
          (fun e ↦ if e.IsDiag then pEq else pNeq)) P) ∧
        (∀ ℓ : ℕ, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
          ∫ ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
            (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
              (dilutedEdgeIntensity_symm m ℓ (invEdgeIntensity_symm 1))
              (dilutedLoopIntensity m ℓ gEq) (fun i : Fin (m ^ s.1) ↦ X i.val ω))
            (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P)) ∧
        Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L},
          ∫ ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
            (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
              (dilutedEdgeIntensity_symm m ℓ (invEdgeIntensity_symm 1))
              (dilutedLoopIntensity m ℓ gEq) (fun i : Fin (m ^ s.1) ↦ X i.val ω))
            (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P) atTop (𝓝 0) ∧
        Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L),
          ∫⁻ ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
            (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
              (dilutedEdgeIntensity_symm m ℓ (invEdgeIntensity_symm 1))
              (dilutedLoopIntensity m ℓ gEq) (fun i : Fin (m ^ L) ↦ X i.val ω))
            (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P) atTop (𝓝 0) := by
  intro μ P X α β A B C KNeq KEq gNeq gEq qNeq qEq pNeq pEq
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have hprob_P : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX_indep : iIndepFun X P := by
    simpa [P, X] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) fun _ ↦ measurable_id
  have hX_law : ∀ i, P.map (X i) = μ := fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i
  have hμ0 : μ (Set.Iio 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2).mono fun _ hx hlt ↦ by
      linarith [Set.mem_Iio.mp hlt])
  have htail : HasPowerLawTail μ A α := by
    rw [hasPowerLawTail_def]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    dsimp only [μ, α, A]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq (by norm_num) (by norm_num) x,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), sub_sub_cancel]
    simp only [one_div]
    rw [Real.inv_rpow hx0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx0 _).ne']
  have hgNeq_m : Measurable (Function.uncurry gNeq) := by
    rw [show Function.uncurry gNeq = fun p : ℝ × ℝ ↦ 1 * p.1 * p.2 from funext fun p ↦
      invEdgeIntensity_def 1 p.1 p.2]; fun_prop
  have hgEq_m : Measurable gEq := by
    rw [show gEq = fun x : ℝ ↦ 1 * x from funext (invLoopIntensity_def 1)]; fun_prop
  have hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y :=
    fun _ _ hx hy ↦ invEdgeIntensity_nonneg zero_le_one hx hy
  have hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x := fun _ hx ↦ invLoopIntensity_nonneg zero_le_one hx
  have hedge : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq := fun _ _ _ _ ↦ by
    simp [gNeq, B, β, KNeq, invEdgeIntensity_def]
  have hloop : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq := fun _ _ ↦ by
    simp [gEq, C, β, KEq, invLoopIntensity_def]
  have hβ_int : Integrable (fun x : ℝ ↦ x ^ β) μ :=
    integrable_rpow_of_hasPowerLawTail hμ0 htail (by norm_num) (by norm_num)
  have hβ_pos : 0 < ∫ x : ℝ, x ^ β ∂μ :=
    integral_rpow_pos_of_hasPowerLawTail hμ0 (by norm_num) htail (by norm_num) (by norm_num)
  have hqNeq_pos : 0 < qNeq :=
    integral_edge_pos_of_hasPowerLawTail hμ0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) zero_le_one htail hgNeq_nn hgNeq_m hedge
  refine ⟨hprob_μ, hprob_P, hμ0, by norm_num, by norm_num, by norm_num, by norm_num, zero_le_one,
    zero_le_one, zero_le_one, htail, hβ_int, hβ_pos, hqNeq_pos, fun m hm ↦ ?_⟩
  exact (cor_product_light_powerLaw P m hm μ hμ0 X (fun i ↦ (measurable_pi_apply i).aemeasurable)
    hX_indep hX_law (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
    zero_le_one zero_le_one htail gNeq (invEdgeIntensity_symm 1) gEq hgNeq_nn hgEq_nn hgNeq_m
    hgEq_m hedge hloop).2

end CounterexamplesAndWitness

end Papers.arxiv_2607_12459

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.CoveringErrata
public import Papers.arxiv_2608_25743.ExcessRiskBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concrete Regression Witnesses and Formal Theorem-Statement Errata (`th3`, `th4`)

This module provides:
1. Concrete `IsRegressionSetting` probability spaces (`WeightMaskSpace`, `constRegressionWitness`,
   and the continuous 2D manifold witness `nonDegenerateRegressionWitness` supported on
   `squareBoundary` with non-constant design `X`, non-constant `(2, 1)`-smooth `m(x) = x 0`, and
   independent noise).
2. Standard-Lean-axioms-only counterexamples to the unamended theorem claims in
   `neurogradprun6.tex` (`arXiv:2608.25743v1`):
   - **Theorems 1 & 2 (, , lines 1093, 1207)**: `th3_at_one_disproof` and
     `th4_at_one_disproof` prove both bounds fail at `n = 1` where `log 1 = 0`.
   - **Theorem 2 (, lines 1193–1218)**: `th4_quantifier_order_disproof` refutes the
     literal quantifier order placing `(c3, c4, c6)` before the distribution `(X, Y)` and manifold
     data (and omitting `(A2)`).

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 3 ( line 1093,  lines 1191–1219): `th3_at_one_disproof`,
  `th4_at_one_disproof`, `th4_quantifier_order_disproof`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_25743

section TheoremErrataAndWitnesses

/-- Coordinate law for random network weights: uniform on `[-A, A]` for input parameters,
uniform on `[-B, B]` for hidden parameters, and `Dirac 0` on output weights. -/
@[expose] noncomputable def weightCoordLaw (d L r_n : ℕ) (A B : ℝ) :
    WeightIdx d L r_n → Measure ℝ
  | .inputW _ _ => uniformIccMeasure A
  | .inputB _ => uniformIccMeasure A
  | .hiddenW _ _ _ => uniformIccMeasure B
  | .hiddenB _ _ => uniformIccMeasure B
  | .outputW _ => Measure.dirac 0

private lemma isProbabilityMeasure_weightCoordLaw {d L r_n : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (e : WeightIdx d L r_n) :
    IsProbabilityMeasure (weightCoordLaw d L r_n A B e) := by
  cases e <;> dsimp [weightCoordLaw]
  · exact isProbabilityMeasure_uniformIccMeasure hA
  · exact isProbabilityMeasure_uniformIccMeasure hA
  · exact isProbabilityMeasure_uniformIccMeasure hB
  · exact isProbabilityMeasure_uniformIccMeasure hB
  · infer_instance

private lemma uniformIccMeasure_compl_Icc {R : ℝ} (hR : 0 < R) :
    uniformIccMeasure R (Set.Icc (-R) R)ᶜ = 0 := by
  have hp := isProbabilityMeasure_uniformIccMeasure hR
  have h1 : uniformIccMeasure R (Set.Icc (-R) R) = 1 := by
    rw [uniformIccMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc,
      show R - -R = 2 * R by ring, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
  have hdisj : (uniformIccMeasure R) (Set.Icc (-R) R)ᶜ =
      (uniformIccMeasure R) Set.univ - (uniformIccMeasure R) (Set.Icc (-R) R) :=
    measure_compl measurableSet_Icc (measure_ne_top _ _)
  rw [hdisj, h1, measure_univ, tsub_self]

private lemma uniformSubsetMeasure_compl_card {r_n r : ℕ} (hr : r ≤ r_n) :
    uniformSubsetMeasure r_n r {S : Finset (Fin r_n) | S.card = r}ᶜ = 0 := by
  have hp := isProbabilityMeasure_uniformSubsetMeasure hr
  have hm : MeasurableSet {S : Finset (Fin r_n) | S.card = r} := by
    have heq : {S : Finset (Fin r_n) | S.card = r} =
        ((Finset.powersetCard r (Finset.univ : Finset (Fin r_n)) :
          Finset (Finset (Fin r_n))) : Set (Finset (Fin r_n))) := by
      ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
    rw [heq]; exact Finset.measurableSet _
  have h1 : uniformSubsetMeasure r_n r {S : Finset (Fin r_n) | S.card = r} = 1 := by
    rw [uniformSubsetMeasure_def, ProbabilityTheory.cond_apply hm, Set.inter_self]
    refine ENNReal.inv_mul_cancel ?_ ?_
    · have : {S : Finset (Fin r_n) | S.card = r} =
          ((Finset.powersetCard r (Finset.univ : Finset (Fin r_n))) : Set _) := by
        ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
      rw [this, Measure.count_apply_finset, Finset.card_powersetCard, Finset.card_fin]
      exact_mod_cast (Nat.choose_pos hr).ne'
    · have : {S : Finset (Fin r_n) | S.card = r} =
          ((Finset.powersetCard r (Finset.univ : Finset (Fin r_n))) : Set _) := by
        ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
      rw [this, Measure.count_apply_finset]
      exact ENNReal.natCast_ne_top _
  rw [measure_compl hm (measure_ne_top _ _), h1, measure_univ, tsub_self]

/-- Concrete `(WeightVec, PruneMask)` probability space carrying `IsUniformWeightInit` and
`IsUniformPruneLaw`. -/
abbrev WeightMaskSpace (d L r_n : ℕ) : Type :=
  (WeightIdx d L r_n → ℝ) × (Fin (L - 1) × Fin r_n → Finset (Fin r_n))

/-- Joint product law of independent uniform weight initialization and `r`-subset pruning masks. -/
@[expose] noncomputable def weightMaskLaw (d L r_n r : ℕ) (A B : ℝ) :
    Measure (WeightMaskSpace d L r_n) :=
  (Measure.pi (weightCoordLaw d L r_n A B)).prod
    (Measure.pi fun _ : Fin (L - 1) × Fin r_n ↦ uniformSubsetMeasure r_n r)

lemma isProbabilityMeasure_weightMaskLaw {d L r_n r : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n) :
    IsProbabilityMeasure (weightMaskLaw d L r_n r A B) := by
  have : ∀ e, IsProbabilityMeasure (weightCoordLaw d L r_n A B e) :=
    isProbabilityMeasure_weightCoordLaw hA hB
  have : IsProbabilityMeasure (uniformSubsetMeasure r_n r) :=
    isProbabilityMeasure_uniformSubsetMeasure hr
  dsimp [weightMaskLaw]
  infer_instance

private lemma iIndepFun_comp_fst {Ω₁ Ω₂ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : ∀ i, Ω₁ → β i} (hf : iIndepFun f μ₁) (hm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ f i p.1) (μ₁.prod μ₂) := by
  have : IsProbabilityMeasure (μ₁.prod μ₂) := inferInstance
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S s hs
  have hpre : (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ f i p.1) ⁻¹' s i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) := by ext p; simp
  have hmp := measurePreserving_fst (μ := μ₁) (ν := μ₂)
  have hm_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' s i) :=
    Finset.measurableSet_biInter S fun i hi ↦ hm i (hs i hi)
  rw [hpre, hmp.measure_preimage hm_inter.nullMeasurableSet]
  have hpre_i : ∀ i ∈ S, (μ₁.prod μ₂) ((fun p : Ω₁ × Ω₂ ↦ f i p.1) ⁻¹' s i) = μ₁ (f i ⁻¹' s i) :=
    fun i hi ↦ by
      have : (fun p : Ω₁ × Ω₂ ↦ f i p.1) ⁻¹' s i = Prod.fst ⁻¹' (f i ⁻¹' s i) := rfl
      rw [this, hmp.measure_preimage (hm i (hs i hi)).nullMeasurableSet]
  rw [Finset.prod_congr rfl hpre_i]
  exact hf S hs

private lemma iIndepFun_comp_snd {Ω₁ Ω₂ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : ∀ i, Ω₂ → β i} (hf : iIndepFun f μ₂) (hm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ f i p.2) (μ₁.prod μ₂) := by
  have : IsProbabilityMeasure (μ₁.prod μ₂) := inferInstance
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S s hs
  have hpre : (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ f i p.2) ⁻¹' s i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) := by ext p; simp
  have hmp := measurePreserving_snd (μ := μ₁) (ν := μ₂)
  have hm_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' s i) :=
    Finset.measurableSet_biInter S fun i hi ↦ hm i (hs i hi)
  rw [hpre, hmp.measure_preimage hm_inter.nullMeasurableSet]
  have hpre_i : ∀ i ∈ S, (μ₁.prod μ₂) ((fun p : Ω₁ × Ω₂ ↦ f i p.2) ⁻¹' s i) = μ₂ (f i ⁻¹' s i) :=
    fun i hi ↦ by
      have : (fun p : Ω₁ × Ω₂ ↦ f i p.2) ⁻¹' s i = Prod.snd ⁻¹' (f i ⁻¹' s i) := rfl
      rw [this, hmp.measure_preimage (hm i (hs i hi)).nullMeasurableSet]
  rw [Finset.prod_congr rfl hpre_i]
  exact hf S hs

private lemma isUniformWeightInit_weightMaskLaw {d L r_n r : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n) :
    IsUniformWeightInit (weightMaskLaw d L r_n r A B) A B
      (fun p : WeightMaskSpace d L r_n ↦ WithLp.toLp 2 p.1) := by
  have : ∀ e, IsProbabilityMeasure (weightCoordLaw d L r_n A B e) :=
    isProbabilityMeasure_weightCoordLaw hA hB
  have : IsProbabilityMeasure (uniformSubsetMeasure r_n r) :=
    isProbabilityMeasure_uniformSubsetMeasure hr
  let μw : Measure (WeightIdx d L r_n → ℝ) := Measure.pi (weightCoordLaw d L r_n A B)
  have hw_meas : Measurable (fun p : WeightMaskSpace d L r_n ↦ WithLp.toLp 2 p.1) :=
    (PiLp.continuous_toLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ)).measurable.comp measurable_fst
  have hmp_fst : MeasurePreserving (Prod.fst : WeightMaskSpace d L r_n → WeightIdx d L r_n → ℝ)
      (weightMaskLaw d L r_n r A B) μw := measurePreserving_fst
  have heval_map : ∀ e : WeightIdx d L r_n,
      (weightMaskLaw d L r_n r A B).map (fun p ↦ (WithLp.toLp 2 p.1 : WeightVec d L r_n) e) =
        weightCoordLaw d L r_n A B e := fun e ↦ by
    have hcomp : (fun p : WeightMaskSpace d L r_n ↦ (WithLp.toLp 2 p.1 : WeightVec d L r_n) e) =
        Function.eval e ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply e) measurable_fst, hmp_fst.map_eq,
      (measurePreserving_eval (weightCoordLaw d L r_n A B) e).map_eq]
  have hsupp : ∀ᵐ p ∂(weightMaskLaw d L r_n r A B),
      IsInInitSupport A B (WithLp.toLp 2 p.1) := by
    have hae_coord : ∀ e : WeightIdx d L r_n,
        ∀ᵐ p ∂(weightMaskLaw d L r_n r A B),
          match e with
          | .outputW _ => p.1 e = 0
          | .inputW _ _ | .inputB _ => p.1 e ∈ Set.Icc (-A) A
          | .hiddenW _ _ _ | .hiddenB _ _ => p.1 e ∈ Set.Icc (-B) B := fun e ↦ by
      have hmap_e := heval_map e
      have hme : Measurable (fun p : WeightMaskSpace d L r_n ↦ p.1 e) :=
        (measurable_pi_apply e).comp measurable_fst
      cases e with
      | outputW k =>
        rw [ae_iff]
        have hpre : {p : WeightMaskSpace d L r_n | ¬ (p.1 (.outputW k) = 0)} =
            (fun p : WeightMaskSpace d L r_n ↦ p.1 (.outputW k)) ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
        rw [hpre, ← Measure.map_apply hme (measurableSet_singleton 0).compl, hmap_e]
        simp [weightCoordLaw]
      | inputW i j =>
        rw [ae_iff]
        have hpre : {p : WeightMaskSpace d L r_n | ¬ (p.1 (.inputW i j) ∈ Set.Icc (-A) A)} =
            (fun p : WeightMaskSpace d L r_n ↦ p.1 (.inputW i j)) ⁻¹' (Set.Icc (-A) A)ᶜ := rfl
        rw [hpre, ← Measure.map_apply hme measurableSet_Icc.compl, hmap_e]
        exact uniformIccMeasure_compl_Icc hA
      | inputB i =>
        rw [ae_iff]
        have hpre : {p : WeightMaskSpace d L r_n | ¬ (p.1 (.inputB i) ∈ Set.Icc (-A) A)} =
            (fun p : WeightMaskSpace d L r_n ↦ p.1 (.inputB i)) ⁻¹' (Set.Icc (-A) A)ᶜ := rfl
        rw [hpre, ← Measure.map_apply hme measurableSet_Icc.compl, hmap_e]
        exact uniformIccMeasure_compl_Icc hA
      | hiddenW l i k =>
        rw [ae_iff]
        have hpre : {p : WeightMaskSpace d L r_n | ¬ (p.1 (.hiddenW l i k) ∈ Set.Icc (-B) B)} =
            (fun p : WeightMaskSpace d L r_n ↦ p.1 (.hiddenW l i k)) ⁻¹' (Set.Icc (-B) B)ᶜ := rfl
        rw [hpre, ← Measure.map_apply hme measurableSet_Icc.compl, hmap_e]
        exact uniformIccMeasure_compl_Icc hB
      | hiddenB l i =>
        rw [ae_iff]
        have hpre : {p : WeightMaskSpace d L r_n | ¬ (p.1 (.hiddenB l i) ∈ Set.Icc (-B) B)} =
            (fun p : WeightMaskSpace d L r_n ↦ p.1 (.hiddenB l i)) ⁻¹' (Set.Icc (-B) B)ᶜ := rfl
        rw [hpre, ← Measure.map_apply hme measurableSet_Icc.compl, hmap_e]
        exact uniformIccMeasure_compl_Icc hB
    replace hae_coord := ae_all_iff.mpr hae_coord
    filter_upwards [hae_coord] with p hp
    refine ⟨fun i ↦ hp (.outputW i), fun i j ↦ hp (.inputW i j), fun i ↦ hp (.inputB i),
      fun l i k ↦ hp (.hiddenW l i k), fun l i ↦ hp (.hiddenB l i)⟩
  have hind : iIndepFun (fun e (p : WeightMaskSpace d L r_n) ↦
      (WithLp.toLp 2 p.1 : WeightVec d L r_n) e) (weightMaskLaw d L r_n r A B) :=
    iIndepFun_comp_fst (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      fun _ ↦ measurable_pi_apply _
  refine ⟨hw_meas, hsupp, hind, fun i j ↦ heval_map _, fun i ↦ heval_map _,
    fun l i k ↦ heval_map _, fun l i ↦ heval_map _⟩

private lemma isUniformPruneLaw_weightMaskLaw {d L r_n r : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n) :
    IsUniformPruneLaw (weightMaskLaw d L r_n r A B) r
      (fun p : WeightMaskSpace d L r_n ↦ fun l i ↦ p.2 (l, i)) := by
  have : ∀ e, IsProbabilityMeasure (weightCoordLaw d L r_n A B e) :=
    isProbabilityMeasure_weightCoordLaw hA hB
  have : IsProbabilityMeasure (uniformSubsetMeasure r_n r) :=
    isProbabilityMeasure_uniformSubsetMeasure hr
  have hm_meas : Measurable (fun p : WeightMaskSpace d L r_n ↦ fun l i ↦ p.2 (l, i)) :=
    measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (l, i)).comp measurable_snd
  have hmp_snd : MeasurePreserving
      (Prod.snd : WeightMaskSpace d L r_n → Fin (L - 1) × Fin r_n → Finset (Fin r_n))
      (weightMaskLaw d L r_n r A B)
      (Measure.pi fun _ ↦ uniformSubsetMeasure r_n r) := measurePreserving_snd
  have heval_map : ∀ l i,
      (weightMaskLaw d L r_n r A B).map (fun p : WeightMaskSpace d L r_n ↦ p.2 (l, i)) =
        uniformSubsetMeasure r_n r := fun l i ↦ by
    have hcomp : (fun p : WeightMaskSpace d L r_n ↦ p.2 (l, i)) =
        Function.eval (l, i) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (l, i)) measurable_snd, hmp_snd.map_eq,
      (measurePreserving_eval _ (l, i)).map_eq]
  have hexact : ∀ᵐ p ∂(weightMaskLaw d L r_n r A B),
      IsExactPruned (fun l i ↦ p.2 (l, i)) r := by
    have hae : ∀ q : Fin (L - 1) × Fin r_n,
        ∀ᵐ p ∂(weightMaskLaw d L r_n r A B), (p.2 q).card = r := fun q ↦ by
      rw [ae_iff]
      have hs : MeasurableSet {S : Finset (Fin r_n) | S.card = r} := by
        have heq : {S : Finset (Fin r_n) | S.card = r} =
            ((Finset.powersetCard r (Finset.univ : Finset (Fin r_n))) : Set _) := by
          ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
        rw [heq]; exact Finset.measurableSet _
      have hpre : {p : WeightMaskSpace d L r_n | ¬ (p.2 q).card = r} =
          (fun p : WeightMaskSpace d L r_n ↦ p.2 q) ⁻¹'
            {S : Finset (Fin r_n) | S.card = r}ᶜ := rfl
      have hm_q : Measurable (fun p : WeightMaskSpace d L r_n ↦ p.2 q) :=
        (measurable_pi_apply q).comp measurable_snd
      have hmap_q : (weightMaskLaw d L r_n r A B).map
          (fun p : WeightMaskSpace d L r_n ↦ p.2 q) = uniformSubsetMeasure r_n r := by
        simpa using heval_map q.1 q.2
      rw [hpre, ← Measure.map_apply hm_q hs.compl, hmap_q]
      exact uniformSubsetMeasure_compl_card hr
    replace hae := ae_all_iff.mpr hae
    filter_upwards [hae] with p hp l i
    exact hp (l, i)
  have hind : iIndepFun
      (fun q : Fin (L - 1) × Fin r_n ↦ fun p : WeightMaskSpace d L r_n ↦ p.2 q)
      (weightMaskLaw d L r_n r A B) :=
    iIndepFun_comp_snd (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      fun _ ↦ measurable_pi_apply _
  exact ⟨hm_meas, hexact, hind, heval_map⟩

private lemma isPSmooth_const {d : ℕ} (p C c : ℝ) (hC : 0 ≤ C) :
    IsPSmooth p C (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  have hconst : ∀ k : ℕ, ∃ C0, ∀ x : EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = C0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ _ c, fun x ↦ ?_⟩
      ext m; simp [iteratedFDeriv_zero_apply]
    | succ k ih =>
      obtain ⟨C0, hC0⟩ := ih
      refine ⟨0, fun x ↦ ?_⟩
      ext m
      rw [iteratedFDeriv_succ_apply_left,
        show (iteratedFDeriv ℝ k fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ C0 from
          funext hC0]
      simp [fderiv_const_apply]
  refine ⟨contDiff_const, fun idx x z ↦ ?_⟩
  obtain ⟨C0, hC0⟩ := hconst (smoothOrder p)
  rw [hC0 x, hC0 z, sub_self, abs_zero]
  exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)

private lemma indepFun_fst_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) Prod.snd (μ₁.prod μ₂) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable,
    show (fun p : Ω₁ × Ω₂ ↦ (p.1, p.2)) = id from rfl, Measure.map_id,
    measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]

/-- Concrete `IsRegressionSetting` witness with constant `(X, Y) = (x0, y0)` and genuine i.i.d.
random initialization and pruning. -/
theorem constRegressionWitness {d L r_n n r : ℕ} (p C c2 α A B : ℝ) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n)
    (x0 : EuclideanSpace ℝ (Fin d)) (hx0 : x0 ∈ closedCube d α) (y0 : ℝ) :
    let μ := weightMaskLaw d L r_n r A B
    IsRegressionSetting (n := n) μ p C c2 α A B r
      (fun _ ↦ x0) (fun _ ↦ y0) (fun _ _ ↦ x0) (fun _ _ ↦ y0)
      (fun ω ↦ WithLp.toLp 2 ω.1) (fun ω l i ↦ ω.2 (l, i)) (fun _ ↦ y0) := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_weightMaskLaw hA hB hr
  have : ∀ e, IsProbabilityMeasure (weightCoordLaw d L r_n A B e) :=
    isProbabilityMeasure_weightCoordLaw hA hB
  have : IsProbabilityMeasure (uniformSubsetMeasure r_n r) :=
    isProbabilityMeasure_uniformSubsetMeasure hr
  have hind_wm : IndepFun
      (fun ω : WeightMaskSpace d L r_n ↦ WithLp.toLp 2 ω.1)
      (fun ω : WeightMaskSpace d L r_n ↦ fun l i ↦ ω.2 (l, i)) μ := by
    have hbase : IndepFun (Prod.fst : WeightMaskSpace d L r_n → _) Prod.snd μ := by
      dsimp [μ, weightMaskLaw]
      exact indepFun_fst_snd_prod _ _
    exact hbase.comp (PiLp.continuous_toLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ)).measurable
      (measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (l, i))
  have hind_const : IndepFun (fun ω : WeightMaskSpace d L r_n ↦
        (WithLp.toLp 2 ω.1, fun l i ↦ ω.2 (l, i)))
      (fun (_ : WeightMaskSpace d L r_n) (_ : Fin n) ↦ (x0, y0)) μ :=
    indepFun_const_right _ (fun _ : Fin n ↦ (x0, y0))
  refine ⟨inferInstance, measurable_const, measurable_const, fun _ ↦ measurable_const,
    fun _ ↦ measurable_const, ?_, fun _ ↦ rfl, ?_, integrable_const _,
    isPSmooth_const p C y0 hC, ?_, isUniformWeightInit_weightMaskLaw hA hB hr,
    isUniformPruneLaw_weightMaskLaw hA hB hr, hind_wm, hind_const⟩
  · rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ measurable_const.aemeasurable]
    have hmap1 : μ.map (fun (_ : WeightMaskSpace d L r_n) (_ : Fin n) ↦ (x0, y0)) =
        Measure.dirac (fun _ ↦ (x0, y0)) := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hmap2 : Measure.pi (fun _ : Fin n ↦ μ.map (fun _ ↦ (x0, y0))) =
        Measure.dirac (fun _ : Fin n ↦ (x0, y0)) := by
      have hsub : (fun _ : Fin n ↦ μ.map (fun (_ : WeightMaskSpace d L r_n) ↦ (x0, y0))) =
          fun _ : Fin n ↦ Measure.dirac (x0, y0) := by
        ext i; rw [Measure.map_const, measure_univ, one_smul]
      rw [hsub]
      refine Measure.pi_eq (μ := fun _ : Fin n ↦ Measure.dirac (x0, y0)) fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      by_cases hmem : ∀ i : Fin n, (x0, y0) ∈ s i
      · have hmem' : (fun _ : Fin n ↦ (x0, y0)) ∈ Set.univ.pi s := fun i _ ↦ hmem i
        simp only [hmem', Set.indicator_of_mem, Pi.one_apply]
        refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
        rw [Measure.dirac_apply' _ (hs i)]; simp [hmem i]
      · push Not at hmem
        obtain ⟨i0, hi0⟩ := hmem
        have hnot : (fun _ : Fin n ↦ (x0, y0)) ∉ Set.univ.pi s := fun h ↦ hi0 (h i0 trivial)
        simp only [hnot, not_false_eq_true, Set.indicator_of_notMem]
        refine (Finset.prod_eq_zero (Finset.mem_univ i0) ?_).symm
        rw [Measure.dirac_apply' _ (hs i0)]; simp [hi0]
    rw [hmap1, hmap2]
  · rw [Measure.map_const μ x0, measure_univ, one_smul,
      Measure.dirac_apply' _ (measurableSet_closedCube d α)]
    simp only [hx0, Set.indicator_of_mem, Pi.one_apply]
  · rw [condExp_const (Measurable.comap_le measurable_const)]
    exact Eventually.of_forall fun _ ↦ rfl

/-- Parameterization `t ↦ (t, 1)` along the top edge of `squareBoundary`. -/
@[expose] noncomputable def segPoint2 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t else 1

/-- Non-degenerate continuous 2D manifold regression space (`X_i = (U_i, 1)` on `squareBoundary`
with `U_i ~ Unif[-1, 1]` and `Y_i = U_i + ε_i`, `ε_i ~ Unif[-1, 1]`, `m(x) = x 0` `(2, 1)`-smooth).
-/
abbrev NonDegRegressionSpace (L r_n n : ℕ) : Type :=
  (Fin (n + 1) → ℝ × ℝ) × WeightMaskSpace 2 L r_n

/-- Joint probability measure for the continuous 2D manifold regression witness on `squareBoundary`.
-/
@[expose] noncomputable def nonDegRegressionLaw (L r_n n r : ℕ) (A B : ℝ) :
    Measure (NonDegRegressionSpace L r_n n) :=
  (Measure.pi fun _ : Fin (n + 1) ↦ (uniformIccMeasure 1).prod (uniformIccMeasure 1)).prod
    (weightMaskLaw 2 L r_n r A B)

private lemma isProbabilityMeasure_nonDegRegressionLaw {L r_n n r : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n) :
    IsProbabilityMeasure (nonDegRegressionLaw L r_n n r A B) := by
  have : IsProbabilityMeasure (uniformIccMeasure 1) :=
    isProbabilityMeasure_uniformIccMeasure zero_lt_one
  have : IsProbabilityMeasure (weightMaskLaw 2 L r_n r A B) :=
    isProbabilityMeasure_weightMaskLaw hA hB hr
  dsimp [nonDegRegressionLaw]
  infer_instance

private lemma integral_uniformIccMeasure_one_id :
    ∫ x : ℝ, x ∂(uniformIccMeasure 1) = 0 := by
  rw [uniformIccMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num

/-- Non-degenerate joint witness showing `IsRegressionSetting` holds on `squareBoundary` with
non-constant random `X`, non-constant `(2, 1)`-smooth `m(x) = x 0`, independent noise `ε`, and
`supp(P_X) ⊆ deltaNeighborhood squareBoundary δ` for all `δ ≥ 0`. -/
theorem nonDegenerateRegressionWitness {L r_n n r : ℕ} (c2 A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : r ≤ r_n) :
    let μ := nonDegRegressionLaw L r_n n r A B
    let X0 : NonDegRegressionSpace L r_n n → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ segPoint2 (ω.1 0).1
    let Y0 : NonDegRegressionSpace L r_n n → ℝ := fun ω ↦ (ω.1 0).1 + (ω.1 0).2
    let X : Fin n → NonDegRegressionSpace L r_n n → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ segPoint2 (ω.1 i.succ).1
    let Y : Fin n → NonDegRegressionSpace L r_n n → ℝ :=
      fun i ω ↦ (ω.1 i.succ).1 + (ω.1 i.succ).2
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    IsRegressionSetting μ 2 1 c2 1 A B r X0 Y0 X Y
      (fun ω ↦ WithLp.toLp 2 ω.2.1) (fun ω l i ↦ ω.2.2 (l, i)) m ∧
      (∀ δ ≥ 0, (μ.map X0).support ⊆ deltaNeighborhood squareBoundary δ) := by
  intro μ X0 Y0 X Y m
  have : IsProbabilityMeasure (uniformIccMeasure 1) :=
    isProbabilityMeasure_uniformIccMeasure zero_lt_one
  have : IsProbabilityMeasure (weightMaskLaw 2 L r_n r A B) :=
    isProbabilityMeasure_weightMaskLaw hA hB hr
  let μData : Measure (Fin (n + 1) → ℝ × ℝ) :=
    Measure.pi fun _ ↦ (uniformIccMeasure 1).prod (uniformIccMeasure 1)
  have : IsProbabilityMeasure μData := by dsimp [μData]; infer_instance
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nonDegRegressionLaw hA hB hr
  have hseg_meas : Measurable segPoint2 :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact continuous_id
      · simp only [hi, ↓reduceIte]; exact continuous_const)).measurable
  have hX0_m : Measurable X0 :=
    hseg_meas.comp (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst))
  have hY0_m : Measurable Y0 :=
    (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)).add
      (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst))
  have hX_m : ∀ i, Measurable (X i) := fun i ↦
    hseg_meas.comp (measurable_fst.comp ((measurable_pi_apply i.succ).comp measurable_fst))
  have hY_m : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_fst.comp ((measurable_pi_apply i.succ).comp measurable_fst)).add
      (measurable_snd.comp ((measurable_pi_apply i.succ).comp measurable_fst))
  have hmp_fst : MeasurePreserving Prod.fst μ μData := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd μ (weightMaskLaw 2 L r_n r A B) :=
    measurePreserving_snd
  have hu_ae : ∀ k : Fin (n + 1), ∀ᵐ ω ∂μ, (ω.1 k).1 ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    rw [ae_iff]
    have hmap_k : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).1) =
        uniformIccMeasure 1 := by
      have h1 : (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).1) =
          Prod.fst ∘ Function.eval k ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_fst ((measurable_pi_apply k).comp measurable_fst),
        ← Measure.map_map (measurable_pi_apply k) measurable_fst, hmp_fst.map_eq,
        (measurePreserving_eval _ k).map_eq, measurePreserving_fst.map_eq]
    have hm_k : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).1) :=
      measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst)
    have hpre : {ω : NonDegRegressionSpace L r_n n | ¬ (ω.1 k).1 ∈ Set.Icc (-1 : ℝ) 1} =
        (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).1) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply hm_k measurableSet_Icc.compl, hmap_k]
    exact uniformIccMeasure_compl_Icc zero_lt_one
  have he_ae : ∀ k : Fin (n + 1), ∀ᵐ ω ∂μ, (ω.1 k).2 ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    rw [ae_iff]
    have hmap_k : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).2) =
        uniformIccMeasure 1 := by
      have h1 : (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).2) =
          Prod.snd ∘ Function.eval k ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map measurable_snd ((measurable_pi_apply k).comp measurable_fst),
        ← Measure.map_map (measurable_pi_apply k) measurable_fst, hmp_fst.map_eq,
        (measurePreserving_eval _ k).map_eq, measurePreserving_snd.map_eq]
    have hm_k : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)
    have hpre : {ω : NonDegRegressionSpace L r_n n | ¬ (ω.1 k).2 ∈ Set.Icc (-1 : ℝ) 1} =
        (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 k).2) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply hm_k measurableSet_Icc.compl, hmap_k]
    exact uniformIccMeasure_compl_Icc zero_lt_one
  have hX0_sq_ae : ∀ᵐ ω ∂μ, X0 ω ∈ squareBoundary := by
    filter_upwards [hu_ae 0] with ω hω
    exact segPoint_mem_squareBoundary (ω.1 0).1 hω.1 hω.2
  have hcube : μ.map X0 (closedCube 2 1) = 1 := by
    rw [Measure.map_apply hX0_m (measurableSet_closedCube 2 1),
      ← prob_compl_eq_zero_iff (hX0_m (measurableSet_closedCube 2 1))]
    have hnull : μ (X0 ⁻¹' squareBoundary)ᶜ = 0 := ae_iff.mp hX0_sq_ae
    exact measure_mono_null
      (Set.compl_subset_compl.mpr fun _ hω ↦ squareBoundary_subset_closedCube hω)
      hnull
  have hm_clm : m = (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
  have hm_smooth : IsPSmooth 2 1 m := by
    have hq : smoothOrder 2 = 1 := by
      have h := smoothOrder_eq_of_add (q := 1) (s := 1) zero_lt_one le_rfl
      norm_num at h
      exact h
    have hq_aux : ∀ q : ℕ, q = 1 → ∀ (idx : Fin q → Fin 2) (x z : EuclideanSpace ℝ (Fin 2)),
        |iteratedFDeriv ℝ q m x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) -
          iteratedFDeriv ℝ q m z (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤
          1 * ‖x - z‖ ^ smoothFrac 2 := by
      rintro _ rfl idx x z
      have hconst : iteratedFDeriv ℝ 1 m x = iteratedFDeriv ℝ 1 m z := by
        rw [hm_clm]
        ext v
        rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
          ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
      rw [hconst, sub_self, abs_zero]
      positivity
    exact ⟨hm_clm ▸ ContinuousLinearMap.contDiff _, hq_aux (smoothOrder 2) hq⟩
  have hφ_meas : Measurable (fun q : ℝ × ℝ ↦ (segPoint2 q.1, q.1 + q.2)) :=
    (hseg_meas.comp measurable_fst).prodMk (measurable_fst.add measurable_snd)
  have hind_samp : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ := by
    have hind_all : iIndepFun (fun k (ω : NonDegRegressionSpace L r_n n) ↦ ω.1 k) μ :=
      iIndepFun_comp_fst (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
        fun k ↦ measurable_pi_apply k
    exact (hind_all.comp (fun _ q ↦ (segPoint2 q.1, q.1 + q.2)) fun _ ↦ hφ_meas).precomp
      (Fin.succ_injective n)
  have hmap_samp : ∀ i : Fin n, μ.map (fun ω ↦ (X i ω, Y i ω)) =
      μ.map (fun ω ↦ (X0 ω, Y0 ω)) := fun i ↦ by
    have hmp_k : ∀ k : Fin (n + 1),
        MeasurePreserving (fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 k) μ
          ((uniformIccMeasure 1).prod (uniformIccMeasure 1)) := fun k ↦
      (measurePreserving_eval _ k).comp hmp_fst
    have hmx : ∀ k : Fin (n + 1),
        Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 k) := fun k ↦
      (measurable_pi_apply k).comp measurable_fst
    have hmap_k : ∀ k : Fin (n + 1),
        μ.map (fun ω : NonDegRegressionSpace L r_n n ↦
            (segPoint2 (ω.1 k).1, (ω.1 k).1 + (ω.1 k).2)) =
          ((uniformIccMeasure 1).prod (uniformIccMeasure 1)).map
            (fun q : ℝ × ℝ ↦ (segPoint2 q.1, q.1 + q.2)) := fun k ↦ by
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦
            (segPoint2 (ω.1 k).1, (ω.1 k).1 + (ω.1 k).2)) =
          (fun q : ℝ × ℝ ↦ (segPoint2 q.1, q.1 + q.2)) ∘ (fun ω ↦ ω.1 k) from rfl,
        ← Measure.map_map hφ_meas (hmx k), (hmp_k k).map_eq]
    exact (hmap_k i.succ).trans (hmap_k 0).symm
  have hexp_int : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ := by
    refine Integrable.of_bound
      ((measurable_const.mul (hY0_m.pow_const 2)).exp).aestronglyMeasurable
      (Real.exp (max 0 c2 * 4)) ?_
    filter_upwards [hu_ae 0, he_ae 0] with ω hu0 he0
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hy_abs : |Y0 ω| ≤ 2 := by
      have h1 : |(ω.1 0).1| ≤ 1 := abs_le.mpr hu0
      have h2 : |(ω.1 0).2| ≤ 1 := abs_le.mpr he0
      exact (abs_add_le _ _).trans (by linarith)
    have hy_sq : Y0 ω ^ 2 ≤ 4 := by
      have hsq : |Y0 ω| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
      norm_num at hsq
      simpa [sq_abs] using hsq
    exact Real.exp_le_exp.mpr (by nlinarith [le_max_left 0 c2, le_max_right 0 c2])
  have hcond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω) := by
    let U0 : NonDegRegressionSpace L r_n n → ℝ := fun ω ↦ (ω.1 0).1
    let E0 : NonDegRegressionSpace L r_n n → ℝ := fun ω ↦ (ω.1 0).2
    have hU0_m : Measurable U0 := measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)
    have hE0_m : Measurable E0 := measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)
    have hU0_int : Integrable U0 μ := by
      refine Integrable.of_bound hU0_m.aestronglyMeasurable 1 ?_
      filter_upwards [hu_ae 0] with ω hω
      simpa [Real.norm_eq_abs] using abs_le.mpr hω
    have hE0_int : Integrable E0 μ := by
      refine Integrable.of_bound hE0_m.aestronglyMeasurable 1 ?_
      filter_upwards [he_ae 0] with ω hω
      simpa [Real.norm_eq_abs] using abs_le.mpr hω
    have hY0_eq : Y0 = U0 + E0 := rfl
    have hm_meas : Measurable m :=
      (hm_clm ▸ (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).measurable
    have hU0_eq_mX : U0 = fun ω ↦ m (X0 ω) := funext fun ω ↦ rfl
    have hU0_sm : StronglyMeasurable[MeasurableSpace.comap X0 inferInstance] U0 :=
      (hm_meas.stronglyMeasurable).comp_measurable (Measurable.of_comap_le le_rfl)
    have hcond_U0 : μ[U0 | MeasurableSpace.comap X0 inferInstance] =ᵐ[μ] U0 :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (Measurable.comap_le hX0_m) hU0_sm hU0_int)
    have hmp0 : MeasurePreserving (fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 0) μ
        ((uniformIccMeasure 1).prod (uniformIccMeasure 1)) :=
      (measurePreserving_eval _ 0).comp hmp_fst
    have hind_UE : IndepFun E0 U0 μ := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hE0_m.aemeasurable hU0_m.aemeasurable]
      have h1 : (fun ω : NonDegRegressionSpace L r_n n ↦ (E0 ω, U0 ω)) =
          Prod.swap ∘ fun ω ↦ ω.1 0 := rfl
      have h2 : E0 = Prod.snd ∘ fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 0 := rfl
      have h3 : U0 = Prod.fst ∘ fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 0 := rfl
      rw [h1, ← Measure.map_map measurable_swap ((measurable_pi_apply 0).comp measurable_fst),
        hmp0.map_eq, Measure.prod_swap,
        h2, ← Measure.map_map measurable_snd ((measurable_pi_apply 0).comp measurable_fst),
        hmp0.map_eq, measurePreserving_snd.map_eq,
        h3, ← Measure.map_map measurable_fst ((measurable_pi_apply 0).comp measurable_fst),
        hmp0.map_eq, measurePreserving_fst.map_eq]
    have hind_EX : IndepFun E0 X0 μ := hind_UE.comp measurable_id hseg_meas
    have hcond_E0 : μ[E0 | MeasurableSpace.comap X0 inferInstance] =ᵐ[μ] fun _ ↦ ∫ ω, E0 ω ∂μ :=
      MeasureTheory.condExp_indep_eq (Measurable.comap_le hE0_m) (Measurable.comap_le hX0_m)
        (Measurable.of_comap_le le_rfl).stronglyMeasurable hind_EX
    have hE0_zero : ∫ ω, E0 ω ∂μ = 0 := by
      have hmap_E0 : μ.map E0 = uniformIccMeasure 1 := by
        have hcomp : E0 = Prod.snd ∘ fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 0 := rfl
        rw [hcomp, ← Measure.map_map measurable_snd ((measurable_pi_apply 0).comp measurable_fst),
          hmp0.map_eq, measurePreserving_snd.map_eq]
      rw [show (∫ ω, E0 ω ∂μ) = ∫ y, y ∂(μ.map E0) from
        (integral_map hE0_m.aemeasurable aestronglyMeasurable_id).symm, hmap_E0]
      exact integral_uniformIccMeasure_one_id
    have hadd : μ[U0 + E0 | MeasurableSpace.comap X0 inferInstance] =ᵐ[μ]
        μ[U0 | MeasurableSpace.comap X0 inferInstance] +
          μ[E0 | MeasurableSpace.comap X0 inferInstance] :=
      condExp_add hU0_int hE0_int _
    filter_upwards [hadd, hcond_U0, hcond_E0] with ω h1 h2 h3
    rw [hY0_eq, h1, Pi.add_apply, h2, h3, hE0_zero, add_zero, hU0_eq_mX]
  have hw_init : IsUniformWeightInit μ A B (fun ω ↦ WithLp.toLp 2 ω.2.1) := by
    have hbase := isUniformWeightInit_weightMaskLaw (d := 2) (L := L) (r_n := r_n) hA hB hr
    rcases hbase with ⟨hwm, hae, hind, h1, h2, h3, h4⟩
    have hm_snd : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ WithLp.toLp 2 ω.2.1) :=
      hwm.comp measurable_snd
    have hind_snd : iIndepFun (fun e (ω : NonDegRegressionSpace L r_n n) ↦
        (WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n) e) μ :=
      iIndepFun_comp_snd hind fun e ↦
        (PiLp.continuous_apply 2 (fun _ : WeightIdx 2 L r_n ↦ ℝ) e).measurable.comp hwm
    have hm_e : ∀ e : WeightIdx 2 L r_n,
        Measurable (fun p : WeightMaskSpace 2 L r_n ↦ (WithLp.toLp 2 p.1 : WeightVec 2 L r_n) e) :=
      fun e ↦ (PiLp.continuous_apply 2 (fun _ : WeightIdx 2 L r_n ↦ ℝ) e).measurable.comp hwm
    refine ⟨hm_snd, hmp_snd.quasiMeasurePreserving.ae hae, hind_snd, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦
            (WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n) (.inputW i j)) =
          (fun p : WeightMaskSpace 2 L r_n ↦
            (WithLp.toLp 2 p.1 : WeightVec 2 L r_n) (.inputW i j)) ∘ Prod.snd from rfl,
        ← Measure.map_map (hm_e (.inputW i j)) measurable_snd, hmp_snd.map_eq]
      exact h1 i j
    · intro i
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦
            (WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n) (.inputB i)) =
          (fun p : WeightMaskSpace 2 L r_n ↦
            (WithLp.toLp 2 p.1 : WeightVec 2 L r_n) (.inputB i)) ∘ Prod.snd from rfl,
        ← Measure.map_map (hm_e (.inputB i)) measurable_snd, hmp_snd.map_eq]
      exact h2 i
    · intro l i k
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦
            (WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n) (.hiddenW l i k)) =
          (fun p : WeightMaskSpace 2 L r_n ↦
            (WithLp.toLp 2 p.1 : WeightVec 2 L r_n) (.hiddenW l i k)) ∘ Prod.snd from rfl,
        ← Measure.map_map (hm_e (.hiddenW l i k)) measurable_snd, hmp_snd.map_eq]
      exact h3 l i k
    · intro l i
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦
            (WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n) (.hiddenB l i)) =
          (fun p : WeightMaskSpace 2 L r_n ↦
            (WithLp.toLp 2 p.1 : WeightVec 2 L r_n) (.hiddenB l i)) ∘ Prod.snd from rfl,
        ← Measure.map_map (hm_e (.hiddenB l i)) measurable_snd, hmp_snd.map_eq]
      exact h4 l i
  have hmask_law : IsUniformPruneLaw μ r (fun ω l i ↦ ω.2.2 (l, i)) := by
    have hbase := isUniformPruneLaw_weightMaskLaw (d := 2) (L := L) (r_n := r_n) hA hB hr
    rcases hbase with ⟨hmm, hae, hind, h1⟩
    have hm_snd : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ fun l i ↦ ω.2.2 (l, i)) :=
      hmm.comp measurable_snd
    have hind_snd : iIndepFun (fun (q : Fin (L - 1) × Fin r_n)
        (ω : NonDegRegressionSpace L r_n n) ↦ ω.2.2 q) μ :=
      iIndepFun_comp_snd hind fun q ↦ (measurable_pi_apply q).comp measurable_snd
    refine ⟨hm_snd, hmp_snd.quasiMeasurePreserving.ae hae, hind_snd, fun l i ↦ ?_⟩
    have hm_li : Measurable (fun p : WeightMaskSpace 2 L r_n ↦ p.2 (l, i)) :=
      (measurable_pi_apply (l, i)).comp measurable_snd
    rw [show (fun ω : NonDegRegressionSpace L r_n n ↦ ω.2.2 (l, i)) =
        (fun p : WeightMaskSpace 2 L r_n ↦ p.2 (l, i)) ∘ Prod.snd from rfl,
      ← Measure.map_map hm_li measurable_snd, hmp_snd.map_eq]
    exact h1 l i
  have hind_wm : IndepFun (fun ω : NonDegRegressionSpace L r_n n ↦ WithLp.toLp 2 ω.2.1)
      (fun ω : NonDegRegressionSpace L r_n n ↦ fun l i ↦ ω.2.2 (l, i)) μ := by
    have : ∀ e, IsProbabilityMeasure (weightCoordLaw 2 L r_n A B e) :=
      isProbabilityMeasure_weightCoordLaw hA hB
    have : IsProbabilityMeasure (uniformSubsetMeasure r_n r) :=
      isProbabilityMeasure_uniformSubsetMeasure hr
    have hwm0_meas : Measurable (fun x : WeightIdx 2 L r_n → ℝ ↦
        (WithLp.toLp 2 x : WeightVec 2 L r_n)) :=
      (PiLp.continuous_toLp 2 (fun _ : WeightIdx 2 L r_n ↦ ℝ)).measurable
    have hmk0_meas : Measurable (fun y : Fin (L - 1) × Fin r_n → Finset (Fin r_n) ↦
        fun l i ↦ y (l, i)) :=
      measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (l, i)
    have hwm_meas : Measurable (fun p : WeightMaskSpace 2 L r_n ↦ WithLp.toLp 2 p.1) :=
      hwm0_meas.comp measurable_fst
    have hmk_meas : Measurable (fun p : WeightMaskSpace 2 L r_n ↦ fun l i ↦ p.2 (l, i)) :=
      hmk0_meas.comp measurable_snd
    have hbase : IndepFun (Prod.fst : WeightMaskSpace 2 L r_n → _) Prod.snd
        (weightMaskLaw 2 L r_n r A B) := by
      dsimp [weightMaskLaw]; exact indepFun_fst_snd_prod _ _
    have hind0 : IndepFun (fun p : WeightMaskSpace 2 L r_n ↦ WithLp.toLp 2 p.1)
        (fun p : WeightMaskSpace 2 L r_n ↦ fun l i ↦ p.2 (l, i))
        (weightMaskLaw 2 L r_n r A B) :=
      hbase.comp hwm0_meas hmk0_meas
    have hwm_snd : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ WithLp.toLp 2 ω.2.1) :=
      hwm_meas.comp measurable_snd
    have hmk_snd : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ fun l i ↦ ω.2.2 (l, i)) :=
      hmk_meas.comp measurable_snd
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hwm_snd.aemeasurable hmk_snd.aemeasurable]
    have hmap_prod : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦
        ((WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n), fun l i ↦ ω.2.2 (l, i))) =
        (weightMaskLaw 2 L r_n r A B).map (fun p : WeightMaskSpace 2 L r_n ↦
          ((WithLp.toLp 2 p.1 : WeightVec 2 L r_n), fun l i ↦ p.2 (l, i))) := by
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦
            ((WithLp.toLp 2 ω.2.1 : WeightVec 2 L r_n), fun l i ↦ ω.2.2 (l, i))) =
          (fun p : WeightMaskSpace 2 L r_n ↦
            ((WithLp.toLp 2 p.1 : WeightVec 2 L r_n), fun l i ↦ p.2 (l, i))) ∘ Prod.snd from rfl,
        ← Measure.map_map (hwm_meas.prodMk hmk_meas) measurable_snd, hmp_snd.map_eq]
    have hmap_1 : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦ WithLp.toLp 2 ω.2.1) =
        (weightMaskLaw 2 L r_n r A B).map
          (fun p : WeightMaskSpace 2 L r_n ↦ WithLp.toLp 2 p.1) := by
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦ WithLp.toLp 2 ω.2.1) =
          (fun p : WeightMaskSpace 2 L r_n ↦ WithLp.toLp 2 p.1) ∘ Prod.snd from rfl,
        ← Measure.map_map hwm_meas measurable_snd, hmp_snd.map_eq]
    have hmap_2 : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦ fun l i ↦ ω.2.2 (l, i)) =
        (weightMaskLaw 2 L r_n r A B).map
          (fun p : WeightMaskSpace 2 L r_n ↦ fun l i ↦ p.2 (l, i)) := by
      rw [show (fun ω : NonDegRegressionSpace L r_n n ↦ fun l i ↦ ω.2.2 (l, i)) =
          (fun p : WeightMaskSpace 2 L r_n ↦ fun l i ↦ p.2 (l, i)) ∘ Prod.snd from rfl,
        ← Measure.map_map hmk_meas measurable_snd, hmp_snd.map_eq]
    rw [hmap_prod, hmap_1, hmap_2]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hwm_meas.aemeasurable
      hmk_meas.aemeasurable).mp hind0
  have hind_wsamp : IndepFun (fun ω ↦ (WithLp.toLp 2 ω.2.1, fun l i ↦ ω.2.2 (l, i)))
      (fun ω i ↦ (X i ω, Y i ω)) μ := by
    have hbase : IndepFun (Prod.snd : NonDegRegressionSpace L r_n n → _) Prod.fst μ := by
      dsimp [μ, nonDegRegressionLaw]
      exact (indepFun_fst_snd_prod _ _).symm
    have hm1 : Measurable (fun p : WeightMaskSpace 2 L r_n ↦
        ((WithLp.toLp 2 p.1 : WeightVec 2 L r_n), fun l i ↦ p.2 (l, i))) :=
      ((PiLp.continuous_toLp 2 (fun _ : WeightIdx 2 L r_n ↦ ℝ)).measurable.comp
        measurable_fst).prodMk (measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (l, i)).comp measurable_snd)
    have hm2 : Measurable (fun q : Fin (n + 1) → ℝ × ℝ ↦
        fun i : Fin n ↦ (segPoint2 (q i.succ).1, (q i.succ).1 + (q i.succ).2)) :=
      measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i.succ)
    exact hbase.comp hm1 hm2
  refine ⟨⟨inferInstance, hX0_m, hY0_m, hX_m, hY_m, hind_samp, hmap_samp, hcube, hexp_int,
    hm_smooth, hcond, hw_init, hmask_law, hind_wm, hind_wsamp⟩, ?_⟩
  intro δ hδ x hx
  have hx_sq : x ∈ squareBoundary := by
    by_contra hx_not
    have hzero : (μ.map X0) squareBoundaryᶜ = 0 := by
      rw [Measure.map_apply hX0_m isClosed_squareBoundary.isOpen_compl.measurableSet]
      exact ae_iff.mp hX0_sq_ae
    have hnot : x ∉ (μ.map X0).support := by
      rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
      exact ⟨squareBoundaryᶜ, isClosed_squareBoundary.isOpen_compl.mem_nhds hx_not,
        fun u hu ↦ measure_mono_null hu hzero⟩
    exact hnot hx
  exact ⟨x, hx_sq, by simpa using hδ⟩

/-- **Counterexample to `th3` at `n = 1` (`neurogradprun6.tex:1093`)**: when `n = 1`, `log 1 = 0`,
so `β_1 = 0` forces `m_1 ≡ 0`, violating `E ∫ |m_1 - m|^2 dP_X ≤ c6 (log n)^{4dL+3} n^{-2p/(2p+d)}`
for constant regression `m ≡ 1`. -/
theorem th3_at_one_disproof {d L r r_n : ℕ} (hr : r ≤ r_n) {p C c2 α c1 A_1 B c6 : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A_1) (hB : 0 < B) (hα : 0 ≤ α) :
    let μ := weightMaskLaw d L r_n r A_1 B
    let X0 : WeightMaskSpace d L r_n → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    let Y0 : WeightMaskSpace d L r_n → ℝ := fun _ ↦ 1
    let X : Fin 1 → WeightMaskSpace d L r_n → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let Y : Fin 1 → WeightMaskSpace d L r_n → ℝ := fun _ _ ↦ 1
    let w0 : WeightMaskSpace d L r_n → WeightVec d L r_n := fun ω ↦ WithLp.toLp 2 ω.1
    let mask : WeightMaskSpace d L r_n → PruneMask L r_n := fun ω l i ↦ ω.2 (l, i)
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    let β1 : ℝ := c1 * Real.log (1 : ℕ)
    IsRegressionSetting μ p C c2 α A_1 B r X0 Y0 X Y w0 mask m ∧
      c6 * (Real.log (1 : ℕ)) ^ (4 * d * L + 3) * (1 : ℝ) ^ (-(2 * p) / (2 * p + d)) <
        ∫ ω, ∫ x, (truncatedEstimate β1 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x -
          m x) ^ 2 ∂(μ.map X0) ∂μ := by
  intro μ X0 Y0 X Y w0 mask m β1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_weightMaskLaw hA hB hr
  have hreg := constRegressionWitness (d := d) (L := L) (r_n := r_n) (n := 1) (r := r)
    p C c2 α A_1 B hC hA hB hr 0 (zero_mem_closedCube hα) 1
  refine ⟨hreg, ?_⟩
  have hlog0 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
  have hβ0 : β1 = 0 := by dsimp [β1]; rw [hlog0, mul_zero]
  have hrhs0 : c6 * (Real.log ((1 : ℕ) : ℝ)) ^ (4 * d * L + 3) *
      (1 : ℝ) ^ (-(2 * p) / (2 * p + d)) = 0 := by
    rw [hlog0, zero_pow (by omega), mul_zero, zero_mul]
  have htrunc0 : ∀ ω x, truncatedEstimate β1 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω)
      (w0 ω) x = 0 := fun ω x ↦ by
    rw [truncatedEstimate_def, hβ0]
    have hbd := abs_trunc_le le_rfl
      (evalNet (gdIterate (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω)
        (alg2StopTime (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω))) x)
    exact abs_nonpos_iff.mp hbd
  have hint1 : ∫ ω, ∫ x, (truncatedEstimate β1 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω)
      (w0 ω) x - m x) ^ 2 ∂(μ.map X0) ∂μ = 1 := by
    simp only [htrunc0, m, zero_sub, neg_sq, one_pow, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, mul_one]
  rw [hrhs0, hint1]
  exact zero_lt_one

/-- **Counterexample to `th4` at `n = 1` (`neurogradprun6.tex:1207`)** on `squareBoundary`. -/
theorem th4_at_one_disproof {L r r_n : ℕ} (hr : r ≤ r_n) {p C c2 α c1 A_1 B c6 : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A_1) (hB : 0 < B) (hα : 1 ≤ α) :
    let μ := weightMaskLaw 2 L r_n r A_1 B
    let xPt : EuclideanSpace ℝ (Fin 2) := segPoint2 1
    let X0 : WeightMaskSpace 2 L r_n → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xPt
    let Y0 : WeightMaskSpace 2 L r_n → ℝ := fun _ ↦ 1
    let X : Fin 1 → WeightMaskSpace 2 L r_n → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ xPt
    let Y : Fin 1 → WeightMaskSpace 2 L r_n → ℝ := fun _ _ ↦ 1
    let w0 : WeightMaskSpace 2 L r_n → WeightVec 2 L r_n := fun ω ↦ WithLp.toLp 2 ω.1
    let mask : WeightMaskSpace 2 L r_n → PruneMask L r_n := fun ω l i ↦ ω.2 (l, i)
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let β1 : ℝ := c1 * Real.log (1 : ℕ)
    IsRegressionSetting μ p C c2 α A_1 B r X0 Y0 X Y w0 mask m ∧
      (∀ δ ≥ 0, (μ.map X0).support ⊆ deltaNeighborhood squareBoundary δ) ∧
      c6 * (Real.log (1 : ℕ)) ^ (4 * 1 * L + 2 + 3) * (1 : ℝ) ^ (-(2 * p) / (2 * p + 1)) <
        ∫ ω, ∫ x, (truncatedEstimate β1 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x -
          m x) ^ 2 ∂(μ.map X0) ∂μ := by
  intro μ xPt X0 Y0 X Y w0 mask m β1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_weightMaskLaw hA hB hr
  have hxPt_sq : xPt ∈ squareBoundary := segPoint_mem_squareBoundary 1 (by norm_num) le_rfl
  have hxPt_cube : xPt ∈ closedCube 2 α := by
    intro i; fin_cases i <;> simp [xPt, segPoint2] <;> constructor <;> linarith
  have hreg := constRegressionWitness (d := 2) (L := L) (r_n := r_n) (n := 1) (r := r)
    p C c2 α A_1 B hC hA hB hr xPt hxPt_cube 1
  refine ⟨hreg, fun δ hδ x hx ↦ ?_, ?_⟩
  · have hdirac : μ.map X0 = Measure.dirac xPt := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hdirac] at hx
    have hx_eq : x = xPt := by
      by_contra hne
      have hzero : Measure.dirac xPt ({xPt}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp
      have hnot : x ∉ (Measure.dirac xPt).support := by
        rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
        exact ⟨{xPt}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hne,
          fun u hu ↦ measure_mono_null hu hzero⟩
      exact hnot hx
    rw [hx_eq]
    exact ⟨xPt, hxPt_sq, by simpa using hδ⟩
  · have hlog0 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
    have hβ0 : β1 = 0 := by dsimp [β1]; rw [hlog0, mul_zero]
    have hrhs0 : c6 * (Real.log ((1 : ℕ) : ℝ)) ^ (4 * 1 * L + 2 + 3) *
        (1 : ℝ) ^ (-(2 * p) / (2 * p + 1)) = 0 := by
      rw [hlog0, zero_pow (by omega), mul_zero, zero_mul]
    have htrunc0 : ∀ ω x, truncatedEstimate β1 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω)
        (w0 ω) x = 0 := fun ω x ↦ by
      rw [truncatedEstimate_def, hβ0]
      exact abs_nonpos_iff.mp (abs_trunc_le le_rfl _)
    have hint1 : ∫ ω, ∫ x, (truncatedEstimate β1 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω)
        (w0 ω) x - m x) ^ 2 ∂(μ.map X0) ∂μ = 1 := by
      simp only [htrunc0, m, zero_sub, neg_sq, one_pow, integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one]
    rw [hrhs0, hint1]
    exact zero_lt_one

/-- **Counterexample to `th4` quantifier order (`neurogradprun6.tex:1193–1218`)**: fixing
`c3, c4, c6` before quantifying the distribution `(X, Y)` and manifold data fails even at `n = 2`
on `squareBoundary` with constant regression `m ≡ K` (`K > β_2 + √(RHS)`), because `|m_n| ≤ β_n`
cannot reach `K`. -/
theorem th4_quantifier_order_disproof {L r r_n : ℕ} (hr : r ≤ r_n)
    {p C c2 α c1 A_2 B c6 : ℝ} (hC : 0 ≤ C) (hc1 : 0 ≤ c1) (hA : 0 < A_2) (hB : 0 < B)
    (hα : 1 ≤ α) :
    let β2 : ℝ := c1 * Real.log (2 : ℕ)
    let rhs := c6 * (Real.log (2 : ℕ)) ^ (4 * 1 * L + 2 + 3) * (2 : ℝ) ^ (-(2 * p) / (2 * p + 1))
    let K : ℝ := β2 + Real.sqrt (max rhs 0) + 1
    let μ := weightMaskLaw 2 L r_n r A_2 B
    let xPt : EuclideanSpace ℝ (Fin 2) := segPoint2 1
    let X0 : WeightMaskSpace 2 L r_n → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xPt
    let Y0 : WeightMaskSpace 2 L r_n → ℝ := fun _ ↦ K
    let X : Fin 2 → WeightMaskSpace 2 L r_n → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ xPt
    let Y : Fin 2 → WeightMaskSpace 2 L r_n → ℝ := fun _ _ ↦ K
    let w0 : WeightMaskSpace 2 L r_n → WeightVec 2 L r_n := fun ω ↦ WithLp.toLp 2 ω.1
    let mask : WeightMaskSpace 2 L r_n → PruneMask L r_n := fun ω l i ↦ ω.2 (l, i)
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ K
    IsRegressionSetting μ p C c2 α A_2 B r X0 Y0 X Y w0 mask m ∧
      (∀ δ ≥ 0, (μ.map X0).support ⊆ deltaNeighborhood squareBoundary δ) ∧
      rhs < ∫ ω, ∫ x, (truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω)
        (w0 ω) x - m x) ^ 2 ∂(μ.map X0) ∂μ := by
  intro β2 rhs K μ xPt X0 Y0 X Y w0 mask m
  have : IsProbabilityMeasure μ := isProbabilityMeasure_weightMaskLaw hA hB hr
  have hxPt_sq : xPt ∈ squareBoundary := segPoint_mem_squareBoundary 1 (by norm_num) le_rfl
  have hxPt_cube : xPt ∈ closedCube 2 α := by
    intro i; fin_cases i <;> simp [xPt, segPoint2] <;> constructor <;> linarith
  have hreg := constRegressionWitness (d := 2) (L := L) (r_n := r_n) (n := 2) (r := r)
    p C c2 α A_2 B hC hA hB hr xPt hxPt_cube K
  refine ⟨hreg, fun δ hδ x hx ↦ ?_, ?_⟩
  · have hdirac : μ.map X0 = Measure.dirac xPt := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hdirac] at hx
    have hx_eq : x = xPt := by
      by_contra hne
      have hzero : Measure.dirac xPt ({xPt}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp
      have hnot : x ∉ (Measure.dirac xPt).support := by
        rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
        exact ⟨{xPt}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hne,
          fun u hu ↦ measure_mono_null hu hzero⟩
      exact hnot hx
    rw [hx_eq]
    exact ⟨xPt, hxPt_sq, by simpa using hδ⟩
  · have hlog2_nn : 0 ≤ Real.log ((2 : ℕ) : ℝ) := (Real.log_pos (by norm_num)).le
    have hβ2_nn : 0 ≤ β2 := mul_nonneg hc1 hlog2_nn
    have hpt : ∀ ω x, Real.sqrt (max rhs 0) + 1 ≤
        |truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x| := by
      intro ω x
      have hbd := abs_trunc_le hβ2_nn
        (evalNet (gdIterate (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω)
          (alg2StopTime (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω))) x)
      have hle : truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x ≤ β2 :=
        (abs_le.mp hbd).2
      have hneg : K - truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x ≥
          Real.sqrt (max rhs 0) + 1 := by
        dsimp [K]; linarith
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [m]; linarith [Real.sqrt_nonneg (max rhs 0)])]
      exact hneg
    have hsq_pt : ∀ ω x, max rhs 0 + 1 ≤
        (truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2 := by
      intro ω x
      have h1 : (Real.sqrt (max rhs 0) + 1) ^ 2 ≤
          (truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2 :=
        calc (Real.sqrt (max rhs 0) + 1) ^ 2
          _ ≤ |truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x| ^
              2 := pow_le_pow_left₀ (by positivity) (hpt ω x) 2
          _ = (truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^
              2 := sq_abs _
      have h2 : max rhs 0 + 1 ≤ (Real.sqrt (max rhs 0) + 1) ^ 2 := by
        nlinarith [Real.mul_self_sqrt (le_max_right rhs 0), Real.sqrt_nonneg (max rhs 0)]
      exact h2.trans h1
    have hw0_m : Measurable w0 :=
      (PiLp.continuous_toLp 2 (fun _ : WeightIdx 2 L r_n ↦ ℝ)).measurable.comp measurable_fst
    have hmask_m : Measurable mask :=
      measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (l, i)).comp measurable_snd
    have hmeas_uncurry := measurable_uncurry_truncatedEstimate β2 hmask_m
      (X := X) (fun _ ↦ measurable_const) (Y := Y) (fun _ ↦ measurable_const) hw0_m
    have hmeas_xPt : Measurable (fun ω ↦
        (truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) xPt -
          m xPt) ^ 2) :=
      ((hmeas_uncurry.comp (measurable_id.prodMk measurable_const)).sub
        measurable_const).pow_const 2
    have hint_xPt : Integrable (fun ω ↦
        (truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) xPt -
          m xPt) ^ 2) μ := by
      refine Integrable.of_bound hmeas_xPt.aestronglyMeasurable ((β2 + |K|) ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |truncatedEstimate β2 (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) xPt -
          m xPt| ≤ β2 + |K| :=
        (abs_sub _ _).trans (add_le_add (abs_truncatedEstimate_le hβ2_nn _ _ _ _ _) le_rfl)
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hdirac : μ.map X0 = Measure.dirac xPt := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hconst_int : ∫ _ : WeightMaskSpace 2 L r_n, (max rhs 0 + 1) ∂μ = max rhs 0 + 1 := by
      simp [Measure.real_def, measure_univ]
    have hlt : rhs < max rhs 0 + 1 := by linarith [le_max_left rhs 0]
    rw [← hconst_int] at hlt
    refine hlt.trans_le ?_
    simp_rw [hdirac, integral_dirac]
    exact integral_mono (integrable_const _) hint_xPt fun ω ↦ hsq_pt ω xPt

end TheoremErrataAndWitnesses

end Papers.arxiv_2608_25743

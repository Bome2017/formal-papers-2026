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

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.CoveringTheory
public import Papers.arxiv_2608_25743.CoveringNumbers
public import Papers.arxiv_2608_25743.RiskDecomposition
public import Papers.arxiv_2608_25743.RiskBounds

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.ParallelComp
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Excess-Risk Concentration and Conditional Disintegration

This module formalizes:

- Pointwise separability (`HasCountablePointwiseDense`) of truncated neural network classes and
  rescaled classes (`hasCountablePointwiseDense_truncClass_weightSet`,
  `hasCountablePointwiseDense_truncClass_boundedSparseNetClass`,
  `hasCountablePointwiseDense_truncClass_maskedBoundedNetClass`, `hasCountablePointwiseDense_smul`).
- Product conditional kernels on `Fin n → S` and disintegration of i.i.d. sample laws
  (`piCondKernel`, `pi_map_arrowProdEquivProdArrow_eq_compProd`).
- Györfi et al. (2002) Theorem 11.4 (`excess_risk_tail_bound_of_empL1Cover`), proved directly via
  countable dense reduction, ghost-sample symmetrization, Rademacher Bennett concentration, and
  conditional disintegration + Bennett concentration.

Joint measurability of `truncatedEstimate` and the Step 6 bounds on `E[T_{2,n}]` are in
`Papers.arxiv_2608_25743.ExcessRiskBounds`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.4 (Step 6, lines 4350–4474) / Györfi et al. (2002) Theorem 11.4:
  `excess_risk_tail_bound_of_empL1Cover_one`, `excess_risk_tail_bound_of_empL1Cover`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_25743

/-! ### Part 1: Pointwise Separability of Truncated Neural Network Classes -/

section PointwiseSeparability

/-- Any truncated neural network class parameterized by a subset of `WeightVec d L r_n` admits a
countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_truncClass_weightSet {d L r_n : ℕ} (W : Set (WeightVec d L r_n))
    (β : ℝ) :
    HasCountablePointwiseDense
      (truncClass β { f | ∃ w ∈ W, f = evalNet w }) := by
  have heq : truncClass β { f | ∃ w ∈ W, f = evalNet w } =
      (fun (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) ↦
        trunc β (evalNet w x)) '' W := by
    ext g
    simp only [mem_truncClass_iff, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨evalNet w, ⟨w, hw, rfl⟩, rfl⟩
  rw [heq]
  refine hasCountablePointwiseDense_image_of_continuous W _ fun x ↦ ?_
  exact (continuous_trunc β).comp (contDiff_evalNet_w (L := L) (r := r_n) x).continuous

/-- `truncClass β (boundedSparseNetClass d L r_n r A B C)` has a countable pointwise-dense
subclass. -/
theorem hasCountablePointwiseDense_truncClass_boundedSparseNetClass (d L r_n r : ℕ)
    (A B C β : ℝ) :
    HasCountablePointwiseDense (truncClass β (boundedSparseNetClass d L r_n r A B C)) := by
  have heq : boundedSparseNetClass d L r_n r A B C =
      { f | ∃ w ∈ {w : WeightVec d L r_n | IsWeightBounded A B C w ∧ IsSparseWeight r w},
        f = evalNet w } := by
    ext f
    simp [boundedSparseNetClass_def, and_assoc]
  rw [heq]
  exact hasCountablePointwiseDense_truncClass_weightSet _ β

/-- `truncClass β (maskedBoundedNetClass mask A B C)` has a countable pointwise-dense
subclass. -/
theorem hasCountablePointwiseDense_truncClass_maskedBoundedNetClass {d L r_n : ℕ}
    (mask : PruneMask L r_n) (A B C β : ℝ) :
    HasCountablePointwiseDense (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) := by
  have heq : maskedBoundedNetClass (d := d) mask A B C =
      { f | ∃ w ∈ {w : WeightVec d L r_n | IsWeightBounded A B C w ∧ RespectsMask mask w},
        f = evalNet w } := by
    ext f
    simp [maskedBoundedNetClass_def, and_assoc]
  rw [heq]
  exact hasCountablePointwiseDense_truncClass_weightSet _ β

/-- Scalar rescaling `f ↦ c * f` preserves `HasCountablePointwiseDense`. -/
theorem hasCountablePointwiseDense_smul {α : Type*} {ℱ : Set (α → ℝ)} (c : ℝ)
    (hℱ : HasCountablePointwiseDense ℱ) :
    HasCountablePointwiseDense ((fun f x ↦ c * f x) '' ℱ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ
  refine ⟨(fun f x ↦ c * f x) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hu_lim⟩ := hlim f hf
  exact ⟨fun k x ↦ c * u k x, fun k ↦ mem_image_of_mem _ (hu k), fun x ↦ (hu_lim x).const_mul c⟩

end PointwiseSeparability

/-! ### Part 2: Product Conditional Kernels and Disintegration -/

section ProductConditionalKernel

/-- Recursive `n`-fold independent product of a Markov kernel `κ : Kernel S T`. -/
noncomputable def piCondKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (κ : Kernel S T) : (n : ℕ) → Kernel (Fin n → S) (Fin n → T)
  | 0 => Kernel.deterministic (fun _ ↦ isEmptyElim) measurable_const
  | n + 1 =>
      let prodK : Kernel (S × (Fin n → S)) (T × (Fin n → T)) := κ ∥ₖ piCondKernel κ n
      let comapK : Kernel (Fin (n + 1) → S) (T × (Fin n → T)) :=
        prodK.comap (fun x ↦ (x 0, fun j : Fin n ↦ x j.succ))
          ((measurable_pi_apply 0).prodMk
            (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ))
      comapK.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ T) 0).symm

/-- `piCondKernel κ n` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernel_piCondKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (κ : Kernel S T) [IsMarkovKernel κ] : (n : ℕ) → IsMarkovKernel (piCondKernel κ n)
  | 0 => by
    rw [piCondKernel]
    infer_instance
  | n + 1 => by
    have := instIsMarkovKernel_piCondKernel κ n
    rw [piCondKernel]
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ T) 0).symm.measurable

/-- Evaluating `piCondKernel κ n` at `x : Fin n → S` yields the product measure
`Measure.pi (fun i ↦ κ (x i))`. -/
theorem piCondKernel_apply {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (κ : Kernel S T) [IsMarkovKernel κ] (n : ℕ) (x : Fin n → S) :
    piCondKernel κ n x = Measure.pi (fun i : Fin n ↦ κ (x i)) := by
  induction n with
  | zero =>
    rw [piCondKernel, Kernel.deterministic_apply, Measure.pi_of_empty]
  | succ n ih =>
    have := instIsMarkovKernel_piCondKernel κ n
    rw [piCondKernel]
    rw [Kernel.map_apply _
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ T) 0).symm.measurable,
      Kernel.comap_apply, Kernel.parallelComp_apply, ih (fun j : Fin n ↦ x j.succ)]
    exact (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ (x i)) 0).symm.map_eq

/-- Product-of-coordinates Lebesgue integral over a measurable rectangle under `Measure.pi`. -/
theorem setLIntegral_univ_pi_prod {α : Type*} [MeasurableSpace α] :
    ∀ {n : ℕ} (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)]
      (s : Fin n → Set α) (_hs : ∀ i, MeasurableSet (s i))
      (g : Fin n → α → ℝ≥0∞) (_hg : ∀ i, Measurable (g i)),
      ∫⁻ x in Set.univ.pi s, (∏ i : Fin n, g i (x i)) ∂(Measure.pi μ) =
        ∏ i : Fin n, ∫⁻ a in s i, g i a ∂(μ i)
  | 0, μ, _, s, hs, g, hg => by
    simp
  | n + 1, μ, _, s, hs, g, hg => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
    have hmp : MeasurePreserving e ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ))
        (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have hs_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    have hprod_meas : Measurable (fun x : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), g i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
    have hind_meas : Measurable (fun x : Fin (n + 1) → α ↦
        (Set.univ.pi s).indicator (fun x ↦ ∏ i : Fin (n + 1), g i (x i)) x) :=
      hprod_meas.indicator hs_pi
    rw [← lintegral_indicator hs_pi, ← hmp.lintegral_comp hind_meas]
    let s' : Fin n → Set α := fun j ↦ s j.succ
    have hs' : ∀ j : Fin n, MeasurableSet (s' j) := fun j ↦ hs j.succ
    have hsplit : (fun p : α × (Fin n → α) ↦
        (Set.univ.pi s).indicator (fun x ↦ ∏ i : Fin (n + 1), g i (x i)) (e p)) =
        fun p ↦ ((s 0).indicator (g 0) p.1) *
          ((Set.univ.pi s').indicator (fun x' ↦ ∏ j : Fin n, g j.succ (x' j)) p.2) := by
      ext ⟨a, x'⟩
      have he0 : e (a, x') 0 = a := by simp [e]
      have he_succ : ∀ j : Fin n, e (a, x') j.succ = x' j := fun j ↦ by simp [e]
      have hmem : e (a, x') ∈ Set.univ.pi s ↔ a ∈ s 0 ∧ x' ∈ Set.univ.pi s' := by
        simp only [Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_succ, he0, he_succ, s']
      by_cases ha : a ∈ s 0 <;> by_cases hx : x' ∈ Set.univ.pi s'
      · have hax : e (a, x') ∈ Set.univ.pi s := hmem.mpr ⟨ha, hx⟩
        simp [hax, ha, hx, Fin.prod_univ_succ, he0, he_succ]
      · have hax : e (a, x') ∉ Set.univ.pi s := fun h ↦ hx (hmem.mp h).2
        simp [hax, ha, hx]
      · have hax : e (a, x') ∉ Set.univ.pi s := fun h ↦ ha (hmem.mp h).1
        simp [hax, ha, hx]
      · have hax : e (a, x') ∉ Set.univ.pi s := fun h ↦ ha (hmem.mp h).1
        simp [hax, ha, hx]
    rw [hsplit]
    have hmeas1 : Measurable ((s 0).indicator (g 0)) := (hg 0).indicator (hs 0)
    have hmeas2 : Measurable ((Set.univ.pi s').indicator
        (fun x' : Fin n → α ↦ ∏ j : Fin n, g j.succ (x' j))) :=
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (hg j.succ).comp (measurable_pi_apply j)).indicator (MeasurableSet.univ_pi hs')
    rw [lintegral_prod_mul hmeas1.aemeasurable hmeas2.aemeasurable,
      lintegral_indicator (hs 0)]
    conv_lhs => rhs; rw [lintegral_indicator (MeasurableSet.univ_pi hs')]
    rw [setLIntegral_univ_pi_prod (fun j ↦ μ j.succ) s' hs'
        (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

/-- Disintegration of the `n`-fold i.i.d. joint measure `(Measure.pi (fun _ ↦ ρ))` along
`MeasurableEquiv.arrowProdEquivProdArrow` into
`(Measure.pi (fun _ ↦ ρ.fst)) ⊗ₘ piCondKernel ρ.condKernel n`. -/
theorem pi_map_arrowProdEquivProdArrow_eq_compProd {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] (ρ : Measure (S × T))
    [IsProbabilityMeasure ρ] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ρ).map (MeasurableEquiv.arrowProdEquivProdArrow S T (Fin n)) =
      (Measure.pi fun _ : Fin n ↦ ρ.fst) ⊗ₘ piCondKernel ρ.condKernel n := by
  refine ext_of_generate_finite _ ?_ (isPiSystem_pi.prod isPiSystem_pi) ?_ (by simp)
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (Measure.FiniteSpanningSetsIn.pi fun _ : Fin n ↦
        ρ.fst.toFiniteSpanningSetsIn).isCountablySpanning
    · exact (Measure.FiniteSpanningSetsIn.pi fun _ : Fin n ↦
        (Measure.snd ρ).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨_, ⟨s, hs_mem, rfl⟩, ⟨_, ⟨t, ht_mem, rfl⟩, rfl⟩⟩
    have hs : ∀ i : Fin n, MeasurableSet (s i) := fun i ↦ hs_mem i (Set.mem_univ i)
    have ht : ∀ i : Fin n, MeasurableSet (t i) := fun i ↦ ht_mem i (Set.mem_univ i)
    rw [MeasurableEquiv.map_apply]
    have hpre : (MeasurableEquiv.arrowProdEquivProdArrow S T (Fin n)) ⁻¹'
          (Set.univ.pi s ×ˢ Set.univ.pi t) =
        Set.univ.pi fun i : Fin n ↦ s i ×ˢ t i := by
      ext p
      simp [MeasurableEquiv.arrowProdEquivProdArrow, Set.mem_pi, forall_and]
    rw [hpre, Measure.pi_pi,
      Measure.compProd_apply_prod (MeasurableSet.univ_pi hs) (MeasurableSet.univ_pi ht)]
    simp_rw [piCondKernel_apply, Measure.pi_pi]
    rw [setLIntegral_univ_pi_prod (fun _ : Fin n ↦ ρ.fst) s hs
      (fun i x ↦ ρ.condKernel x (t i)) (fun i ↦ Kernel.measurable_coe _ (ht i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (Measure.setLIntegral_condKernel_eq_measure_prod (hs i) (ht i)).symm

end ProductConditionalKernel

/-! ### Part 3: Györfi et al. (2002) Theorem 11.4 (`excess_risk_tail_bound_of_empL1Cover`) -/

section GyorfiThm11_4

private def appendFin {α : Type*} {n : ℕ} (x x' : Fin n → α) : Fin (2 * n) → α :=
  fun j ↦ if h : j.val < n then x ⟨j.val, h⟩ else x' ⟨j.val - n, by omega⟩

private lemma appendFin_mem {α : Type*} {n : ℕ} {K : Set α} {x x' : Fin n → α}
    (hx : ∀ i, x i ∈ K) (hx' : ∀ i, x' i ∈ K) (j : Fin (2 * n)) : appendFin x x' j ∈ K := by
  dsimp [appendFin]; split_ifs <;> [exact hx _; exact hx' _]

private lemma empL1Dist_appendFin {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (x x' : Fin n → α) (f g : α → ℝ) :
    empL1Dist (appendFin x x') f g = (empL1Dist x f g + empL1Dist x' f g) / 2 := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (by omega : n + n = 2 * n))
  have he_inl : ∀ i : Fin n, appendFin x x' (e (Sum.inl i)) = x i := fun i ↦ by simp [appendFin, e]
  have he_inr : ∀ i : Fin n, appendFin x x' (e (Sum.inr i)) = x' i := fun i ↦ by
    have hnot : ¬ (e (Sum.inr i)).val < n := by simp [e]
    have hsub : (e (Sum.inr i)).val - n = i.val := by simp [e]
    simp [appendFin, hnot, hsub]
  have hsum : ∑ j : Fin (2 * n), |f (appendFin x x' j) - g (appendFin x x' j)| =
      (∑ i : Fin n, |f (x i) - g (x i)|) + ∑ i : Fin n, |f (x' i) - g (x' i)| := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp only [he_inl, he_inr]
  rw [empL1Dist_def, empL1Dist_def, empL1Dist_def, hsum]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hn0]

private lemma sq_sub_le_four {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : (a - b) ^ 2 ≤ 4 := by
  have h1 : |a - b| ≤ 2 := (abs_sub _ _).trans (by linarith)
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by norm_num)

private lemma abs_sq_diff_le {S : Type*} {e g m : S → ℝ}
    (he : ∀ s, |e s| ≤ 1) (hg : ∀ s, |g s| ≤ 1) (hm : ∀ s, |m s| ≤ 1) (s : S) :
    |(e s - m s) ^ 2 - (g s - m s) ^ 2| ≤ 4 * |e s - g s| := by
  have hfac : (e s - m s) ^ 2 - (g s - m s) ^ 2 = (e s - g s) * (e s + g s - 2 * m s) := by ring
  have hbd4 : |e s + g s - 2 * m s| ≤ 4 := by
    have he1 := abs_le.mp (he s); have hg1 := abs_le.mp (hg s); have hm1 := abs_le.mp (hm s)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  rw [hfac, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hbd4 (abs_nonneg _)

private lemma abs_empSq_sub_le {S : Type*} {n : ℕ} (hn : 1 ≤ n)
    {e g m : S → ℝ} (he_bd : ∀ s, |e s| ≤ 1) (hg_bd : ∀ s, |g s| ≤ 1)
    (hm_bd : ∀ s, |m s| ≤ 1) (x : Fin n → S) :
    |((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i) - m (x i)) ^ 2) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (e (x i) - m (x i)) ^ 2)| ≤ 4 * empL1Dist x e g := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc |((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i) - m (x i)) ^ 2) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (e (x i) - m (x i)) ^ 2)|
      = (n : ℝ)⁻¹ * |∑ i : Fin n, ((g (x i) - m (x i)) ^ 2 - (e (x i) - m (x i)) ^ 2)| := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(g (x i) - m (x i)) ^ 2 - (e (x i) - m (x i)) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 4 * |e (x i) - g (x i)| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hn_pos.le)
          rw [abs_sub_comm]; exact abs_sq_diff_le he_bd hg_bd hm_bd (x i)
    _ = 4 * empL1Dist x e g := by rw [empL1Dist_def, ← Finset.mul_sum]; ring

private lemma bennett_upper_tail_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = 0)
    {b V ε : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_pos : 0 < b)
    (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ V) (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ i, X i ω} ≤ Real.exp (-ε ^ 2 / (2 * (V + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v : ℝ := ∑ i, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero (s := Finset.univ)
      (fun i _ ↦ hX i) hv0.symm hε]
    exact (Real.exp_pos _).le
  · have hV_pos : 0 < V := hv_pos.trans_le hV
    have hben := h_indep.measureReal_sum_ge_le_exp_bennettRate (s := Finset.univ)
      (fun i _ ↦ hX i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i) hb_pos hv_pos hε.le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε.le
    have hV_mono : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -ε ^ 2 / (2 * (V + b * ε / 3)) := by
      have hden1 : 0 < 2 * (v + b * ε / 3) := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg ε) hden1 (by linarith)
    exact (hben.trans hbern).trans (Real.exp_le_exp.mpr hV_mono)

private noncomputable def swapMap {S : Type*} {n : ℕ} (σ : Fin n → ℝ) :
    (Fin n → S) × (Fin n → S) → (Fin n → S) × (Fin n → S) :=
  fun p ↦ (fun i ↦ if σ i = 1 then p.1 i else p.2 i,
           fun i ↦ if σ i = 1 then p.2 i else p.1 i)

private lemma measurable_swapMap {S : Type*} [MeasurableSpace S] {n : ℕ} (σ : Fin n → ℝ) :
    Measurable (swapMap (S := S) σ) := by
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_) <;>
  · by_cases h : σ i = 1 <;> simp only [h, ↓reduceIte] <;>
      first | exact (measurable_pi_apply i).comp measurable_fst |
        exact (measurable_pi_apply i).comp measurable_snd

private lemma measurePreserving_swapMap {S : Type*} [MeasurableSpace S] {n : ℕ}
    (P : Measure S) [IsProbabilityMeasure P] (σ : Fin n → ℝ) :
    MeasurePreserving (swapMap σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  refine ⟨measurable_swapMap σ, (ext_of_generate_finite _ ?_
    (isPiSystem_pi.prod isPiSystem_pi) ?_ (by simp)).symm⟩
  · exact (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      (Measure.FiniteSpanningSetsIn.pi fun _ : Fin n ↦ P.toFiniteSpanningSetsIn).isCountablySpanning
      (Measure.FiniteSpanningSetsIn.pi fun _ : Fin n ↦
        P.toFiniteSpanningSetsIn).isCountablySpanning).symm
  · rintro _ ⟨_, ⟨a, ha_mem, rfl⟩, ⟨_, ⟨b, hb_mem, rfl⟩, rfl⟩⟩
    have ha : ∀ i : Fin n, MeasurableSet (a i) := fun i ↦ ha_mem i (Set.mem_univ i)
    have hb : ∀ i : Fin n, MeasurableSet (b i) := fun i ↦ hb_mem i (Set.mem_univ i)
    rw [Measure.map_apply (measurable_swapMap σ)
      ((MeasurableSet.univ_pi ha).prod (MeasurableSet.univ_pi hb))]
    have hpre : swapMap σ ⁻¹' (Set.univ.pi a ×ˢ Set.univ.pi b) =
        Set.univ.pi (fun i ↦ if σ i = 1 then a i else b i) ×ˢ
          Set.univ.pi (fun i ↦ if σ i = 1 then b i else a i) := by
      ext ⟨x, x'⟩
      simp only [swapMap, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        by_cases hσ : σ i = 1 <;>
        first | simpa [hσ] using h1 i | simpa [hσ] using h2 i
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hσ : σ i = 1 <;> simp [hσ, mul_comm]

private lemma event1_bound {S : Type*} [MeasurableSpace S] {n N : ℕ} (hn : 1 ≤ n)
    {P : Measure S} [IsProbabilityMeasure P] {K : Set S} (hK_meas : MeasurableSet K)
    (hK : P K = 1) {m : S → ℝ} (hm_meas : Measurable m) (hm_bd : ∀ x, |m x| ≤ 1)
    {e : Fin N → S → ℝ} (he_meas : ∀ k, Measurable (e k)) (he_bd : ∀ k x, |e k x| ≤ 1)
    {ℱ : Set (S → ℝ)} (he_mem : ∀ k, e k ∈ ℱ)
    {u M_cov : ℝ} (hu : 0 < u) (hnu : 5136 < (n : ℝ) * u) (_hM : 1 ≤ M_cov)
    (hcov_ne : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      empL1CoveringNumber (u / 80) ℱ x ≠ ⊤)
    (hcov : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      ((empL1CoveringNumber (u / 80) ℱ x).toNat : ℝ) ≤ M_cov) :
    let Pn : Measure (Fin n → S) := Measure.pi fun _ ↦ P
    let empA : Fin N → (Fin n → S) → ℝ :=
      fun k x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (e k (x i) - m (x i)) ^ 2
    let μ_k : Fin N → ℝ := fun k ↦ ∫ z, (e k z - m z) ^ 2 ∂P
    Pn.real {x : Fin n → S | ∃ k : Fin N, μ_k k - empA k x > (1 / 3) * (u + μ_k k)} ≤
      2 * M_cov * Real.exp (-(n : ℝ) * u / 672) := by
  intro Pn empA μ_k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPn_prob : IsProbabilityMeasure Pn := inferInstance
  have hμ_nn : ∀ k, 0 ≤ μ_k k := fun k ↦ integral_nonneg fun z ↦ sq_nonneg _
  have hempA_meas : ∀ k, Measurable (empA k) := fun k ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (((he_meas k).sub hm_meas).comp (measurable_pi_apply i)).pow_const 2)
  let E_k : Fin N → Set (Fin n → S) :=
    fun k ↦ {x | (1 / 3) * (u + μ_k k) < μ_k k - empA k x}
  let G₁ : Fin N → Set (Fin n → S) :=
    fun k ↦ {x | μ_k k - empA k x ≤ (1 / 6) * (u + μ_k k)}
  have hE_meas : ∀ k, MeasurableSet (E_k k) := fun k ↦
    measurableSet_lt measurable_const (measurable_const.sub (hempA_meas k))
  have hG_meas : ∀ k, MeasurableSet (G₁ k) := fun k ↦
    measurableSet_le (measurable_const.sub (hempA_meas k)) measurable_const
  have hG_prob : ∀ k, (1 / 2 : ℝ≥0∞) ≤ Pn (G₁ k) := by
    intro k
    let Z : Fin n → (Fin n → S) → ℝ := fun i x ↦ (e k (x i) - m (x i)) ^ 2 - μ_k k
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
      ((((he_meas k).sub hm_meas).comp (measurable_pi_apply i)).pow_const 2).sub measurable_const
    have hZ_indep : iIndepFun Z Pn :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (fun _ ↦ aemeasurable_id)).comp
        (fun _ s ↦ (e k s - m s) ^ 2 - μ_k k)
        (fun _ ↦ (((he_meas k).sub hm_meas).pow_const 2).sub measurable_const)
    have hint0 : Integrable (fun z ↦ (e k z - m z) ^ 2) P :=
      Integrable.of_bound (((he_meas k).sub hm_meas).pow_const 2).aestronglyMeasurable 4
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_sub_le_four (he_bd k z) (hm_bd z))
    have hZ_bd : ∀ i x, |Z i x| ≤ 4 := fun i x ↦ by
      have h0 : 0 ≤ (e k (x i) - m (x i)) ^ 2 := sq_nonneg _
      have h4 := sq_sub_le_four (he_bd k (x i)) (hm_bd (x i))
      have hμ4 : μ_k k ≤ 4 :=
        (integral_mono hint0 (integrable_const 4) fun z ↦
          sq_sub_le_four (he_bd k z) (hm_bd z)).trans_eq (by simp)
      rw [abs_le]; dsimp [Z]; exact ⟨by linarith [hμ_nn k], by linarith [hμ_nn k]⟩
    have hZ_int : ∀ i, Integrable (Z i) Pn := fun i ↦
      Integrable.of_bound (hZ_meas i).aestronglyMeasurable 4
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hZ_bd i x)
    have hZ_mean : ∀ i, ∫ x, Z i x ∂Pn = 0 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
      have hg_meas : Measurable (fun z ↦ (e k z - m z) ^ 2 - μ_k k) :=
        (((he_meas k).sub hm_meas).pow_const 2).sub measurable_const
      have heval : ∫ x, Z i x ∂Pn = ∫ z, ((e k z - m z) ^ 2 - μ_k k) ∂P := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          hg_meas.aestronglyMeasurable]
      rw [heval, integral_sub hint0 (integrable_const _), integral_const, smul_eq_mul,
        probReal_univ, one_mul, sub_self]
    have hZ_sq_le : ∀ i, ∫ x, Z i x ^ 2 ∂Pn ≤ 4 * μ_k k := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
      have hg_meas : Measurable (fun z ↦ ((e k z - m z) ^ 2 - μ_k k) ^ 2) :=
        ((((he_meas k).sub hm_meas).pow_const 2).sub measurable_const).pow_const 2
      have heq_i : ∫ x, Z i x ^ 2 ∂Pn = ∫ z, ((e k z - m z) ^ 2 - μ_k k) ^ 2 ∂P := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          hg_meas.aestronglyMeasurable]
      rw [heq_i]
      have hint2 : Integrable (fun z ↦ ((e k z - m z) ^ 2) ^ 2) P :=
        Integrable.of_bound
          ((((he_meas k).sub hm_meas).pow_const 2).pow_const 2).aestronglyMeasurable 16
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact (pow_le_pow_left₀ (sq_nonneg _)
              (sq_sub_le_four (he_bd k z) (hm_bd z)) 2).trans_eq (by norm_num))
      have hexp : ∫ z, ((e k z - m z) ^ 2 - μ_k k) ^ 2 ∂P =
          (∫ z, ((e k z - m z) ^ 2) ^ 2 ∂P) - μ_k k ^ 2 := by
        let f1 : S → ℝ := fun z ↦ ((e k z - m z) ^ 2) ^ 2
        let f2 : S → ℝ := fun z ↦ (-2 * μ_k k) * (e k z - m z) ^ 2
        have hfn : (fun z ↦ ((e k z - m z) ^ 2 - μ_k k) ^ 2) =
            fun z ↦ (f1 z + f2 z) + μ_k k ^ 2 := by ext z; dsimp [f1, f2]; ring
        have hadd1 : ∫ z, (f1 z + f2 z) + μ_k k ^ 2 ∂P =
            (∫ z, f1 z + f2 z ∂P) + ∫ _ : S, μ_k k ^ 2 ∂P :=
          integral_add (hint2.add (hint0.const_mul _)) (integrable_const _)
        have hadd2 : ∫ z, f1 z + f2 z ∂P = (∫ z, f1 z ∂P) + ∫ z, f2 z ∂P :=
          integral_add hint2 (hint0.const_mul _)
        rw [hfn, hadd1, hadd2, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
          one_mul]
        change (∫ z, ((e k z - m z) ^ 2) ^ 2 ∂P) + (-2 * μ_k k) * μ_k k + μ_k k ^ 2 = _
        ring
      rw [hexp]
      have hmono : ∫ z, ((e k z - m z) ^ 2) ^ 2 ∂P ≤ ∫ z, 4 * (e k z - m z) ^ 2 ∂P :=
        integral_mono hint2 (hint0.const_mul 4) fun z ↦ by
          have h4 := sq_sub_le_four (he_bd k z) (hm_bd z)
          nlinarith [sq_nonneg (e k z - m z)]
      rw [integral_const_mul] at hmono
      linarith [sq_nonneg (μ_k k)]
    have hsum_sq_int : Integrable (fun x ↦ (∑ i : Fin n, Z i x) ^ 2) Pn :=
      Integrable.of_bound ((Finset.measurable_sum Finset.univ fun i _ ↦ hZ_meas i).pow_const 2
        |>.aestronglyMeasurable) (((n : ℝ) * 4) ^ 2) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hZ_bd i x).trans_eq (by simp))) 2)
    have hsum_sq_le : ∫ x, (∑ i : Fin n, Z i x) ^ 2 ∂Pn ≤ 4 * (n : ℝ) * μ_k k := by
      have hexp : (fun x ↦ (∑ i : Fin n, Z i x) ^ 2) =
          fun x ↦ ∑ i : Fin n, ∑ j : Fin n, Z i x * Z j x := by
        ext x; rw [sq, Finset.sum_mul_sum]
      have hprod_int : ∀ i j : Fin n, Integrable (fun x ↦ Z i x * Z j x) Pn := fun i j ↦
        (hZ_int i).mul_bdd (hZ_meas j).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hZ_bd j x)
      rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
      have hdiag : ∀ i : Fin n, ∑ j : Fin n, ∫ x, Z i x * Z j x ∂Pn = ∫ x, Z i x ^ 2 ∂Pn :=
        fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hzero : ∑ j ∈ Finset.univ.erase i, ∫ x, Z i x * Z j x ∂Pn = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hind := hZ_indep.indepFun (Finset.ne_of_mem_erase hj).symm
            rw [show (fun x ↦ Z i x * Z j x) = Z i * Z j from rfl,
              hind.integral_mul_eq_mul_integral (hZ_meas i).aestronglyMeasurable
                (hZ_meas j).aestronglyMeasurable, hZ_mean i, zero_mul]
        rw [hzero, add_zero]; simp_rw [sq]
      calc ∑ i : Fin n, ∫ x, ∑ j : Fin n, Z i x * Z j x ∂Pn
          = ∑ i : Fin n, ∑ j : Fin n, ∫ x, Z i x * Z j x ∂Pn :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j
        _ = ∑ i : Fin n, ∫ x, Z i x ^ 2 ∂Pn := Finset.sum_congr rfl fun i _ ↦ hdiag i
        _ ≤ ∑ _i : Fin n, 4 * μ_k k := Finset.sum_le_sum fun i _ ↦ hZ_sq_le i
        _ = 4 * (n : ℝ) * μ_k k := by simp; ring
    have hthr_pos : 0 < (n : ℝ) * (u + μ_k k) / 6 := by positivity [hμ_nn k]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x ↦ sq_nonneg (∑ i : Fin n, Z i x))
      hsum_sq_int (((n : ℝ) * (u + μ_k k) / 6) ^ 2)
    have hsub_compl : (G₁ k)ᶜ ⊆ {x | ((n : ℝ) * (u + μ_k k) / 6) ^ 2 ≤
        (∑ i : Fin n, Z i x) ^ 2} := fun x hx ↦ by
      simp only [G₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      have hneg : (n : ℝ) * (u + μ_k k) / 6 < -∑ i : Fin n, Z i x := by
        have hsum_eq : -∑ i : Fin n, Z i x = (n : ℝ) * (μ_k k - empA k x) := by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            empA]
          field_simp [hn_pos.ne']; ring
        have hmul := mul_lt_mul_of_pos_left hx hn_pos
        linarith
      rw [← neg_sq (∑ i : Fin n, Z i x)]
      exact pow_le_pow_left₀ hthr_pos.le hneg.le 2
    have hcompl_le : Pn.real (G₁ k)ᶜ ≤ 36 / ((n : ℝ) * u) := by
      have h1 := ((mul_le_mul_of_nonneg_left (measureReal_mono hsub_compl (measure_ne_top _ _))
        (sq_nonneg _)).trans hmarkov).trans hsum_sq_le
      have h2 : Pn.real (G₁ k)ᶜ ≤ 4 * (n : ℝ) * μ_k k / ((n : ℝ) * (u + μ_k k) / 6) ^ 2 :=
        (le_div_iff₀' (pow_pos hthr_pos 2)).mpr h1
      refine h2.trans ?_
      rcases eq_or_lt_of_le (hμ_nn k) with h0 | hμ_pos
      · rw [← h0, mul_zero, zero_div]; positivity
      · have h4uμ : 4 * u * μ_k k ≤ (u + μ_k k) ^ 2 := by nlinarith [sq_nonneg (u - μ_k k)]
        have hden2 : 0 < (n : ℝ) ^ 2 * (4 * u * μ_k k) / 36 := by positivity
        calc 4 * (n : ℝ) * μ_k k / ((n : ℝ) * (u + μ_k k) / 6) ^ 2
            ≤ 4 * (n : ℝ) * μ_k k / ((n : ℝ) ^ 2 * (4 * u * μ_k k) / 36) := by
              refine div_le_div_of_nonneg_left (by positivity) hden2 ?_
              have hmul := mul_le_mul_of_nonneg_left h4uμ (sq_nonneg (n : ℝ))
              linarith [show ((n : ℝ) * (u + μ_k k) / 6) ^ 2 =
                (n : ℝ) ^ 2 * (u + μ_k k) ^ 2 / 36 by ring]
          _ = 36 / ((n : ℝ) * u) := by field_simp [hn_pos.ne', hu.ne', hμ_pos.ne']
    have hG_real : 1 / 2 ≤ Pn.real (G₁ k) := by
      have hc : Pn.real (G₁ k)ᶜ < 1 / 2 :=
        hcompl_le.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)
      have hun := measureReal_compl (μ := Pn) (hG_meas k)
      rw [probReal_univ] at hun
      linarith
    have hfin : Pn (G₁ k) ≠ ⊤ := measure_ne_top Pn _
    rw [Measure.real_def] at hG_real
    have hof := ENNReal.ofReal_le_ofReal hG_real
    rw [ENNReal.ofReal_toReal hfin, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two] at hof
    simpa [one_div] using hof
  let E₁ : Set (Fin n → S) := ⋃ k : Fin N, E_k k
  have hE1_meas : MeasurableSet E₁ := MeasurableSet.iUnion hE_meas
  let K_n : Set (Fin n → S) := Set.univ.pi fun _ : Fin n ↦ K
  have hKn_meas : MeasurableSet K_n := MeasurableSet.univ_pi fun _ ↦ hK_meas
  have hKn_prob : Pn K_n = 1 := by simp [Pn, K_n, hK]
  let E_ghost : Set ((Fin n → S) × (Fin n → S)) :=
    {p | p.1 ∈ K_n ∧ p.2 ∈ K_n ∧
      ∃ k : Fin N, empA k p.2 - empA k p.1 > (2 / 9) * u + (1 / 9) * (empA k p.1 + empA k p.2)}
  have hEghost_meas : MeasurableSet E_ghost := by
    have heq : E_ghost = (Prod.fst ⁻¹' K_n) ∩ ((Prod.snd ⁻¹' K_n) ∩ ⋃ k : Fin N,
        {p : (Fin n → S) × (Fin n → S) |
          (2 / 9) * u + (1 / 9) * (empA k p.1 + empA k p.2) < empA k p.2 - empA k p.1}) := by
      ext p; simp [E_ghost]
    rw [heq]
    exact (hKn_meas.preimage measurable_fst).inter ((hKn_meas.preimage measurable_snd).inter
      (MeasurableSet.iUnion fun k ↦ measurableSet_lt
        (measurable_const.add (measurable_const.mul
          (((hempA_meas k).comp measurable_fst).add ((hempA_meas k).comp measurable_snd))))
        (((hempA_meas k).comp measurable_snd).sub ((hempA_meas k).comp measurable_fst))))
  let E_ghost0 : Set ((Fin n → S) × (Fin n → S)) := {p | ∃ k : Fin N, p.1 ∈ E_k k ∧ p.2 ∈ G₁ k}
  have hEghost0_meas : MeasurableSet E_ghost0 := by
    rw [show E_ghost0 = ⋃ k : Fin N, (E_k k ×ˢ G₁ k) by ext p; simp [E_ghost0]]
    exact MeasurableSet.iUnion fun k ↦ (hE_meas k).prod (hG_meas k)
  have hghost0_sub : E_ghost0 ∩ (K_n ×ˢ K_n) ⊆ E_ghost := by
    rintro ⟨x, x'⟩ ⟨⟨k, hxk, hx'k⟩, hxK, hx'K⟩
    refine ⟨hxK, hx'K, k, ?_⟩
    simp only [E_k, G₁, Set.mem_ofPred_eq] at hxk hx'k; linarith
  have hE1_fubini : Pn E₁ ≤ 2 * (Pn.prod Pn) E_ghost := by
    have hker : ∀ x ∈ E₁, (1 / 2 : ℝ≥0∞) ≤ Pn (Prod.mk x ⁻¹' E_ghost0) := fun x hx ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact (hG_prob k).trans (measure_mono fun x' hx' ↦ ⟨k, hk, hx'⟩)
    have hprod0 : (1 / 2 : ℝ≥0∞) * Pn E₁ ≤ (Pn.prod Pn) E_ghost0 := by
      calc (1 / 2 : ℝ≥0∞) * Pn E₁
          = ∫⁻ _ in E₁, (1 / 2 : ℝ≥0∞) ∂Pn := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in E₁, Pn (Prod.mk x ⁻¹' E_ghost0) ∂Pn :=
            setLIntegral_mono_ae' hE1_meas (Eventually.of_forall hker)
        _ ≤ ∫⁻ x, Pn (Prod.mk x ⁻¹' E_ghost0) ∂Pn := setLIntegral_le_lintegral _ _
        _ = (Pn.prod Pn) E_ghost0 := (Measure.prod_apply hEghost0_meas).symm
    have hnull : (Pn.prod Pn) (K_n ×ˢ K_n)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (hKn_meas.prod hKn_meas), Measure.prod_prod, hKn_prob, mul_one]
    have hle_inter : (Pn.prod Pn) E_ghost0 ≤ (Pn.prod Pn) (E_ghost0 ∩ (K_n ×ˢ K_n)) := by
      have hsub : E_ghost0 ⊆ (E_ghost0 ∩ (K_n ×ˢ K_n)) ∪ (K_n ×ˢ K_n)ᶜ := fun p hp ↦ by
        by_cases h : p ∈ K_n ×ˢ K_n <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr h]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    have hmul : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Pn E₁) ≤ 2 * (Pn.prod Pn) E_ghost := by
      gcongr; exact (hprod0.trans hle_inter).trans (measure_mono hghost0_sub)
    rwa [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul] at hmul
  let R_n : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  have hRn_prob : IsProbabilityMeasure R_n := inferInstance
  let goodRad : Set (Fin n → ℝ) := {σ | ∀ i : Fin n, σ i = 1 ∨ σ i = -1}
  let E_rad : Set ((Fin n → ℝ) × ((Fin n → S) × (Fin n → S))) :=
    {q | q.1 ∈ goodRad ∧ q.2.1 ∈ K_n ∧ q.2.2 ∈ K_n ∧ ∃ k : Fin N,
      (n : ℝ)⁻¹ * ∑ i : Fin n, q.1 i *
        ((e k (q.2.2 i) - m (q.2.2 i)) ^ 2 - (e k (q.2.1 i) - m (q.2.1 i)) ^ 2) >
        (2 / 9) * u + (1 / 9) * (empA k q.2.1 + empA k q.2.2)}
  have hgoodRad_meas : MeasurableSet goodRad := by
    rw [show goodRad = ⋂ i : Fin n,
        ((fun σ : Fin n → ℝ ↦ σ i) ⁻¹' {1}) ∪ ((fun σ : Fin n → ℝ ↦ σ i) ⁻¹' {-1}) by
      ext σ; simp [goodRad]]
    exact MeasurableSet.iInter fun i ↦
      ((measurable_pi_apply i) (MeasurableSet.singleton 1)).union
        ((measurable_pi_apply i) (MeasurableSet.singleton (-1)))
  have hErad_meas : MeasurableSet E_rad := by
    have heq : E_rad = (Prod.fst ⁻¹' goodRad) ∩ ((Prod.fst ∘ Prod.snd ⁻¹' K_n) ∩
        ((Prod.snd ∘ Prod.snd ⁻¹' K_n) ∩ ⋃ k : Fin N,
          {q : (Fin n → ℝ) × ((Fin n → S) × (Fin n → S)) |
            (2 / 9) * u + (1 / 9) * (empA k q.2.1 + empA k q.2.2) <
              (n : ℝ)⁻¹ * ∑ i : Fin n, q.1 i *
                ((e k (q.2.2 i) - m (q.2.2 i)) ^ 2 -
                  (e k (q.2.1 i) - m (q.2.1 i)) ^ 2)})) := by ext q; simp [E_rad]
    rw [heq]
    refine (hgoodRad_meas.preimage measurable_fst).inter
      ((hKn_meas.preimage (measurable_fst.comp measurable_snd)).inter
        ((hKn_meas.preimage (measurable_snd.comp measurable_snd)).inter
          (MeasurableSet.iUnion fun k ↦ measurableSet_lt ?_ ?_)))
    · exact measurable_const.add (measurable_const.mul
        (((hempA_meas k).comp (measurable_fst.comp measurable_snd)).add
          ((hempA_meas k).comp (measurable_snd.comp measurable_snd))))
    · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have hσ : Measurable fun q : (Fin n → ℝ) × ((Fin n → S) × (Fin n → S)) ↦ q.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      have hq22 : Measurable fun q : (Fin n → ℝ) × ((Fin n → S) × (Fin n → S)) ↦ q.2.2 i :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      have hq21 : Measurable fun q : (Fin n → ℝ) × ((Fin n → S) × (Fin n → S)) ↦ q.2.1 i :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have h1 := (((he_meas k).sub hm_meas).comp hq22).pow_const 2
      have h2 := (((he_meas k).sub hm_meas).comp hq21).pow_const 2
      exact hσ.mul (h1.sub h2)
  have hRn_ae : ∀ᵐ σ ∂R_n, σ ∈ goodRad := by
    change ∀ᵐ σ ∂R_n, ∀ i : Fin n, σ i = 1 ∨ σ i = -1; rw [ae_all_iff]
    exact fun i ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
  have hghost_le_rad : (Pn.prod Pn) E_ghost ≤ (R_n.prod (Pn.prod Pn)) E_rad := by
    have hae : ∀ᵐ σ ∂R_n, (Pn.prod Pn) E_ghost ≤ (Pn.prod Pn) (Prod.mk σ ⁻¹' E_rad) := by
      filter_upwards [hRn_ae] with σ hσ
      have hmp := measurePreserving_swapMap P σ
      have hsub : E_ghost ⊆ swapMap σ ⁻¹' (Prod.mk σ ⁻¹' E_rad) := by
        rintro ⟨x, x'⟩ ⟨hxK, hx'K, k, hk⟩
        refine ⟨hσ, fun i _ ↦ ?_, fun i _ ↦ ?_, k, ?_⟩
        · dsimp only [swapMap]; split_ifs
          · exact hxK i (Set.mem_univ i)
          · exact hx'K i (Set.mem_univ i)
        · dsimp only [swapMap]; split_ifs
          · exact hx'K i (Set.mem_univ i)
          · exact hxK i (Set.mem_univ i)
        · have heq_sum : ∑ i : Fin n, σ i *
              ((e k ((swapMap σ (x, x')).2 i) - m ((swapMap σ (x, x')).2 i)) ^ 2 -
               (e k ((swapMap σ (x, x')).1 i) - m ((swapMap σ (x, x')).1 i)) ^ 2) =
              ∑ i : Fin n, ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rcases hσ i with h1 | h1
              · simp [swapMap, h1]
              · have hne : (-1 : ℝ) ≠ 1 := by norm_num
                simp [swapMap, h1, hne]
          have heq_Q : empA k (swapMap σ (x, x')).1 + empA k (swapMap σ (x, x')).2 =
              empA k x + empA k x' := by
            dsimp only [empA]
            rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h1 : σ i = 1 <;> simp [swapMap, h1]; ring
          have heq_lhs : (n : ℝ)⁻¹ * ∑ i : Fin n,
                ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2) =
              empA k x' - empA k x := by dsimp only [empA]; rw [Finset.sum_sub_distrib, mul_sub]
          rw [heq_sum, heq_Q, heq_lhs]; exact hk
      calc (Pn.prod Pn) E_ghost
          ≤ (Pn.prod Pn) (swapMap σ ⁻¹' (Prod.mk σ ⁻¹' E_rad)) := measure_mono hsub
        _ = (Pn.prod Pn) (Prod.mk σ ⁻¹' E_rad) := by
            have hmeas : MeasurableSet (Prod.mk σ ⁻¹' E_rad) :=
              hErad_meas.preimage measurable_prodMk_left
            rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
    rw [Measure.prod_apply hErad_meas]
    calc (Pn.prod Pn) E_ghost
        = ∫⁻ _ : Fin n → ℝ, (Pn.prod Pn) E_ghost ∂R_n := by simp
      _ ≤ ∫⁻ σ, (Pn.prod Pn) (Prod.mk σ ⁻¹' E_rad) ∂R_n := lintegral_mono_ae hae
  let B_rad : ℝ≥0∞ := ENNReal.ofReal (M_cov * Real.exp (-(n : ℝ) * u / 672))
  have hrad_fiber : ∀ p : (Fin n → S) × (Fin n → S),
      R_n ((fun σ ↦ (σ, p)) ⁻¹' E_rad) ≤ B_rad := fun ⟨x, x'⟩ ↦ by
    by_cases hpK : x ∈ K_n ∧ x' ∈ K_n
    · rcases hpK with ⟨hxK, hx'K⟩
      let xx' := appendFin x x'
      have hxx' : ∀ j, xx' j ∈ K :=
        appendFin_mem (fun i ↦ hxK i (Set.mem_univ i)) (fun i ↦ hx'K i (Set.mem_univ i))
      obtain ⟨G, hG_cov, hG_card⟩ := exists_finset_isEmpLpCover_of_ne_top (hcov_ne xx' hxx')
      have hG_real : (G.card : ℝ) ≤ M_cov := by
        have h1 := hcov xx' hxx'
        have h2 : (G.card : ℝ) = ((empL1CoveringNumber (u / 80) ℱ xx').toNat : ℝ) := by
          rw [empL1CoveringNumber_def, ← hG_card, ENat.toNat_natCast]
        linarith
      let tr : (S → ℝ) → (S → ℝ) := fun g s ↦ trunc 1 (g s)
      let Q_fn : (S → ℝ) → ℝ := fun g ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i) - m (x i)) ^ 2 +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x' i) - m (x' i)) ^ 2
      let ev_g : (S → ℝ) → Set (Fin n → ℝ) := fun g ↦
        {σ | (n : ℝ) * ((u + Q_fn (tr g)) / 9) ≤ ∑ i : Fin n, σ i *
          ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)}
      have hsub_union : (fun σ ↦ (σ, (x, x'))) ⁻¹' E_rad ⊆ ⋃ g ∈ G, ev_g g := by
        intro σ ⟨hσ_good, _, _, k, hk⟩
        obtain ⟨g, hg, hdist⟩ := hG_cov (e k) (he_mem k)
        rw [empLpDist_one] at hdist
        have htr_dist : empL1Dist xx' (e k) (tr g) ≤ u / 80 := by
          refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (by positivity)) hdist
          dsimp [tr]; rw [abs_sub_comm (e k (xx' j)), abs_sub_comm (e k (xx' j))]
          exact abs_trunc_sub_le (he_bd k (xx' j))
        have hsum_dist : empL1Dist x (e k) (tr g) + empL1Dist x' (e k) (tr g) ≤ u / 40 := by
          linarith [empL1Dist_appendFin hn x x' (e k) (tr g)]
        have htr1 : ∀ s, |tr g s| ≤ 1 := fun s ↦ abs_trunc_le zero_le_one _
        have hQ_tr_ek : Q_fn (tr g) - (empA k x + empA k x') ≤ u / 10 := by
          have h1 := (abs_le.mp (abs_empSq_sub_le hn (he_bd k) htr1 hm_bd x)).2
          have h2 := (abs_le.mp (abs_empSq_sub_le hn (he_bd k) htr1 hm_bd x')).2
          dsimp [Q_fn, empA] at h1 h2 ⊢; linarith
        have hσ_abs : ∀ i : Fin n, |σ i| = 1 := fun i ↦ by
          have hs := hσ_good i; dsimp only at hs
          rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
        have hsum_err :
            ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
              ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2)) -
            ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
              ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)) ≤ u / 10 := by
          have h1 :
              ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
                ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2)) -
              ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
                ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)) ≤
                4 * empL1Dist x (e k) (tr g) + 4 * empL1Dist x' (e k) (tr g) := by
            calc ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
                    ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2)) -
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
                    ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2))
                = (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i *
                    ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2) -
                    σ i * ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)) := by
                  rw [← mul_sub, ← Finset.sum_sub_distrib]
              _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                    (4 * |e k (x i) - tr g (x i)| + 4 * |e k (x' i) - tr g (x' i)|) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                    (inv_nonneg.mpr hn_pos.le)
                  have hrew : σ i * ((e k (x' i) - m (x' i)) ^ 2 - (e k (x i) - m (x i)) ^ 2) -
                      σ i * ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2) =
                      σ i * (((e k (x' i) - m (x' i)) ^ 2 - (tr g (x' i) - m (x' i)) ^ 2) -
                        ((e k (x i) - m (x i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)) := by ring
                  rw [hrew]
                  calc _ ≤ |σ i * (((e k (x' i) - m (x' i)) ^ 2 - (tr g (x' i) - m (x' i)) ^ 2) -
                        ((e k (x i) - m (x i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2))| := le_abs_self _
                    _ = |σ i| * |((e k (x' i) - m (x' i)) ^ 2 - (tr g (x' i) - m (x' i)) ^ 2) -
                        ((e k (x i) - m (x i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)| := abs_mul _ _
                    _ ≤ |(e k (x' i) - m (x' i)) ^ 2 - (tr g (x' i) - m (x' i)) ^ 2| +
                        |(e k (x i) - m (x i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2| := by
                        rw [hσ_abs i, one_mul]; exact abs_sub _ _
                    _ ≤ 4 * |e k (x i) - tr g (x i)| + 4 * |e k (x' i) - tr g (x' i)| := by
                        linarith [abs_sq_diff_le (he_bd k) htr1 hm_bd (x' i),
                          abs_sq_diff_le (he_bd k) htr1 hm_bd (x i)]
              _ = 4 * empL1Dist x (e k) (tr g) + 4 * empL1Dist x' (e k) (tr g) := by
                  rw [empL1Dist_def, empL1Dist_def]
                  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]; ring
          linarith
        have havg_ge : (u + Q_fn (tr g)) / 9 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
            ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2) := by linarith
        refine Set.mem_iUnion₂.mpr ⟨g, hg, ?_⟩
        dsimp [ev_g]
        calc (n : ℝ) * ((u + Q_fn (tr g)) / 9)
            ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, σ i *
                ((tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2)) :=
              mul_le_mul_of_nonneg_left havg_ge hn_pos.le
          _ = _ := by field_simp [hn_pos.ne']
      have hev_g_bound : ∀ g ∈ G, R_n.real (ev_g g) ≤ Real.exp (-(n : ℝ) * u / 672) := by
        intro g _
        let d_vec : Fin n → ℝ := fun i ↦
          (tr g (x' i) - m (x' i)) ^ 2 - (tr g (x i) - m (x i)) ^ 2
        let X_rad : Fin n → (Fin n → ℝ) → ℝ := fun i σ ↦ σ i * d_vec i
        have hX_ind : iIndepFun X_rad R_n :=
          (iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
            (fun _ ↦ aemeasurable_id)).comp (fun i s ↦ s * d_vec i)
            (fun i ↦ measurable_id.mul measurable_const)
        have htr1 : ∀ s, |tr g s| ≤ 1 := fun s ↦ abs_trunc_le zero_le_one _
        have hd_bd : ∀ i, |d_vec i| ≤ 4 := fun i ↦ by
          have ha0 : 0 ≤ (tr g (x' i) - m (x' i)) ^ 2 := sq_nonneg _
          have hb0 : 0 ≤ (tr g (x i) - m (x i)) ^ 2 := sq_nonneg _
          have ha4 := sq_sub_le_four (htr1 (x' i)) (hm_bd (x' i))
          have hb4 := sq_sub_le_four (htr1 (x i)) (hm_bd (x i))
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        have hX_ae_bd : ∀ i, ∀ᵐ σ ∂R_n, |X_rad i σ| ≤ 4 := fun i ↦ by
          filter_upwards [hRn_ae] with σ hσ
          dsimp [X_rad]; rw [abs_mul]
          rcases hσ i with h1 | h1 <;> simp [h1, hd_bd i]
        have hX_L2 : ∀ i, MemLp (X_rad i) 2 R_n := fun i ↦
          MemLp.of_bound (((measurable_pi_apply i).mul measurable_const).aestronglyMeasurable) 4
            (by simpa [Real.norm_eq_abs] using hX_ae_bd i)
        have hX_mean : ∀ i, R_n[X_rad i] = 0 := fun i ↦ by
          have hmp := measurePreserving_eval
            (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
          have hm : Measurable (fun s : ℝ ↦ s * d_vec i) := measurable_id.mul measurable_const
          change ∫ σ, σ i * d_vec i ∂R_n = 0
          have heval : ∫ σ, σ i * d_vec i ∂R_n =
              ∫ s, s * d_vec i ∂TauCeti.Probability.rademacherMeasure := by
            rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
              hm.aestronglyMeasurable]
          rw [heval, integral_mul_const, TauCeti.Probability.integral_id_rademacherMeasure,
            zero_mul]
        have hX_le4 : ∀ i, ∀ᵐ σ ∂R_n, X_rad i σ ≤ 4 := fun i ↦
          (hX_ae_bd i).mono fun σ hσ ↦ (le_abs_self _).trans hσ
        have hQ_nn : 0 ≤ Q_fn (tr g) := add_nonneg
          (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hV_le : ∑ i : Fin n, ∫ σ, X_rad i σ ^ 2 ∂R_n ≤ 4 * (n : ℝ) * Q_fn (tr g) := by
          have hterm : ∀ i : Fin n, ∫ σ, X_rad i σ ^ 2 ∂R_n = d_vec i ^ 2 := fun i ↦ by
            have hmp := measurePreserving_eval
              (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
            have hm : Measurable (fun s : ℝ ↦ s ^ 2 * d_vec i ^ 2) :=
              (measurable_id.pow_const 2).mul measurable_const
            have heq : (fun σ : Fin n → ℝ ↦ X_rad i σ ^ 2) = fun σ ↦ (σ i) ^ 2 * d_vec i ^ 2 := by
              ext σ; dsimp [X_rad]; ring
            have heval : ∫ σ, (σ i) ^ 2 * d_vec i ^ 2 ∂R_n =
                ∫ s, s ^ 2 * d_vec i ^ 2 ∂TauCeti.Probability.rademacherMeasure := by
              rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
                hm.aestronglyMeasurable]
            rw [heq, heval, integral_mul_const,
              TauCeti.Probability.integral_pow_rademacherMeasure 2]
            simp
          simp_rw [hterm]
          calc ∑ i : Fin n, d_vec i ^ 2
              ≤ ∑ i : Fin n, 4 * ((tr g (x' i) - m (x' i)) ^ 2 + (tr g (x i) - m (x i)) ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ by
                  have ha0 : 0 ≤ (tr g (x' i) - m (x' i)) ^ 2 := sq_nonneg _
                  have hb0 : 0 ≤ (tr g (x i) - m (x i)) ^ 2 := sq_nonneg _
                  have ha4 := sq_sub_le_four (htr1 (x' i)) (hm_bd (x' i))
                  have hb4 := sq_sub_le_four (htr1 (x i)) (hm_bd (x i))
                  nlinarith [sq_abs (d_vec i)]
            _ = 4 * (n : ℝ) * Q_fn (tr g) := by
                dsimp [Q_fn]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
                field_simp [hn_pos.ne']; ring
        have hben := bennett_upper_tail_bound (ε := (n : ℝ) * ((u + Q_fn (tr g)) / 9))
          hX_ind hX_L2 hX_mean hX_le4 (by norm_num : (0 : ℝ) < 4) hV_le (by positivity)
        refine hben.trans (Real.exp_le_exp.mpr ?_)
        set ε := (n : ℝ) * ((u + Q_fn (tr g)) / 9)
        set V := 4 * (n : ℝ) * Q_fn (tr g)
        have hden : 2 * (V + 4 * ε / 3) ≤ (224 / 27) * (n : ℝ) * (u + Q_fn (tr g)) := by
          dsimp [V, ε]; linarith
        have huq : u + Q_fn (tr g) ≠ 0 := by linarith
        have h1 : (n : ℝ) * (u + Q_fn (tr g)) / 672 ≤ ε ^ 2 / (2 * (V + 4 * ε / 3)) := by
          have heq : ε ^ 2 / ((224 / 27) * (n : ℝ) * (u + Q_fn (tr g))) =
              (n : ℝ) * (u + Q_fn (tr g)) / 672 := by
            dsimp [ε]; field_simp [hn_pos.ne', huq]; ring
          exact heq.symm.le.trans (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden)
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        linarith [show (n : ℝ) * u / 672 ≤ (n : ℝ) * (u + Q_fn (tr g)) / 672 by gcongr; linarith]
      have hreal_le : R_n.real ((fun σ ↦ (σ, (x, x'))) ⁻¹' E_rad) ≤
          M_cov * Real.exp (-(n : ℝ) * u / 672) := by
        calc R_n.real ((fun σ ↦ (σ, (x, x'))) ⁻¹' E_rad)
            ≤ R_n.real (⋃ g ∈ G, ev_g g) := measureReal_mono hsub_union (measure_ne_top _ _)
          _ ≤ ∑ g ∈ G, R_n.real (ev_g g) := measureReal_biUnion_finset_le G ev_g
          _ ≤ ∑ _g ∈ G, Real.exp (-(n : ℝ) * u / 672) := Finset.sum_le_sum hev_g_bound
          _ = (G.card : ℝ) * Real.exp (-(n : ℝ) * u / 672) := by simp
          _ ≤ M_cov * Real.exp (-(n : ℝ) * u / 672) :=
              mul_le_mul_of_nonneg_right hG_real (Real.exp_pos _).le
      rw [← ENNReal.ofReal_toReal (measure_ne_top R_n _)]
      exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real_def] using hreal_le)
    · have hemp : (fun σ ↦ (σ, (x, x'))) ⁻¹' E_rad = ∅ := by
        ext σ
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, E_rad]
        exact fun _ hx1 hx2 ↦ (hpK ⟨hx1, hx2⟩).elim
      rw [hemp, measure_empty]; exact zero_le
  have hrad_total : (R_n.prod (Pn.prod Pn)) E_rad ≤ B_rad := by
    rw [Measure.prod_apply_symm hErad_meas]
    exact (lintegral_mono hrad_fiber).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hE1_enn : Pn E₁ ≤ 2 * B_rad :=
    hE1_fubini.trans (mul_le_mul_of_nonneg_left (hghost_le_rad.trans hrad_total) zero_le)
  have hE1_real : Pn.real E₁ ≤ 2 * M_cov * Real.exp (-(n : ℝ) * u / 672) := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hE1_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity)] at hto
    simpa [Measure.real_def, mul_assoc] using hto
  have hset : {x : Fin n → S | ∃ k : Fin N, μ_k k - empA k x > (1 / 3) * (u + μ_k k)} = E₁ := by
    ext x; simp [E₁, E_k]
  rw [hset]; exact hE1_real

private lemma event2_bound {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n N : ℕ} (hn : 1 ≤ n)
    {X0 : Ω → S} {Y0 : Ω → ℝ} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    (hY0_bd : ∀ ω, |Y0 ω| ≤ 1)
    {K : Set S} (hK_meas : MeasurableSet K) (hK : μ.map X0 K = 1)
    {m : S → ℝ} (hm_meas : Measurable m) (hm_bd : ∀ x, |m x| ≤ 1)
    (hm_cond : ∀ᵐ x ∂(μ.map (fun ω ↦ (X0 ω, Y0 ω))).fst,
      ∫ y, y ∂((μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x) = m x)
    {e : Fin N → S → ℝ} (he_meas : ∀ k, Measurable (e k))
    (he_bd : ∀ k x, |e k x| ≤ 1) {ℱ : Set (S → ℝ)} (he_mem : ∀ k, e k ∈ ℱ)
    {u M_cov : ℝ} (hu : 0 < u) (_hM : 1 ≤ M_cov)
    (hcov_ne : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      empL1CoveringNumber (u / 80) ℱ x ≠ ⊤)
    (hcov : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      ((empL1CoveringNumber (u / 80) ℱ x).toNat : ℝ) ≤ M_cov) :
    let ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
    let Pn := Measure.pi fun _ : Fin n ↦ ρ.fst
    let cross : Fin N → (Fin n → S) → (Fin n → ℝ) → ℝ :=
      fun k x y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (e k (x i) - m (x i)) * (y i - m (x i))
    let empA : Fin N → (Fin n → S) → ℝ :=
      fun k x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (e k (x i) - m (x i)) ^ 2
    (Pn ⊗ₘ piCondKernel ρ.condKernel n).real
        {p : (Fin n → S) × (Fin n → ℝ) |
          ∃ k : Fin N, (1 / 4) * (u + empA k p.1) < 2 * cross k p.1 p.2} ≤
      M_cov * Real.exp (-(n : ℝ) * u / 939) := by
  intro ρ Pn cross empA
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply (hX0.prodMk hY0) MeasurableSet.univ]; simp⟩
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hPn_prob : IsProbabilityMeasure Pn := inferInstance
  let E₂ : Set ((Fin n → S) × (Fin n → ℝ)) :=
    {p | ∃ k : Fin N, (1 / 4) * (u + empA k p.1) < 2 * cross k p.1 p.2}
  have hE2_meas : MeasurableSet E₂ := by
    rw [show E₂ = ⋃ k : Fin N,
        {p : (Fin n → S) × (Fin n → ℝ) | (1 / 4) * (u + empA k p.1) < 2 * cross k p.1 p.2} by
      ext p; simp [E₂]]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_lt ?_ ?_
    · exact measurable_const.mul (measurable_const.add (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (((he_meas k).sub hm_meas).comp ((measurable_pi_apply i).comp measurable_fst)).pow_const
            2)))
    · refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ?_))
      exact (((he_meas k).sub hm_meas).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        (((measurable_pi_apply i).comp measurable_snd).sub
          (hm_meas.comp ((measurable_pi_apply i).comp measurable_fst)))
  have hK_fst : ∀ᵐ x ∂ρ.fst, x ∈ K := by
    rw [hfst, ae_iff]
    change (μ.map X0) Kᶜ = 0
    exact (prob_compl_eq_zero_iff hK_meas).mpr hK
  have hy_bd_ae : ∀ᵐ x ∂ρ.fst, ∀ᵐ y ∂(ρ.condKernel x), |y| ≤ 1 := by
    let bad : Set (S × ℝ) := {p | ¬ |p.2| ≤ 1}
    have hbad_meas : MeasurableSet bad :=
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).compl
    have hρ_bad : ρ bad = 0 := by
      rw [Measure.map_apply (hX0.prodMk hY0) hbad_meas,
        show (fun ω ↦ (X0 ω, Y0 ω)) ⁻¹' bad = ∅ by ext ω; simp [bad, hY0_bd ω], measure_empty]
    rw [← Measure.disintegrate ρ ρ.condKernel, Measure.compProd_apply hbad_meas] at hρ_bad
    have hm_fib : Measurable (fun x ↦ ρ.condKernel x (Prod.mk x ⁻¹' bad)) := by
      have hpre : ∀ x, Prod.mk x ⁻¹' bad = {y : ℝ | ¬ |y| ≤ 1} := fun _ ↦ rfl
      simp_rw [hpre]
      refine Kernel.measurable_coe _ ?_
      exact (measurableSet_le continuous_abs.measurable measurable_const).compl
    rw [lintegral_eq_zero_iff hm_fib] at hρ_bad
    filter_upwards [hρ_bad] with x hx
    change ρ.condKernel x {y : ℝ | ¬ |y| ≤ 1} = 0 at hx; exact ae_iff.mpr hx
  have hx_good_ae : ∀ᵐ x ∂Pn, ∀ i : Fin n,
      x i ∈ K ∧ (∫ y, y ∂(ρ.condKernel (x i)) = m (x i)) ∧
        (∀ᵐ y ∂(ρ.condKernel (x i)), |y| ≤ 1) := by
    rw [ae_all_iff]; intro i
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ρ.fst) i
    exact ae_of_ae_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hK_fst.and (hm_cond.and hy_bd_ae))
  let B_2 : ℝ≥0∞ := ENNReal.ofReal (M_cov * Real.exp (-(n : ℝ) * u / 939))
  have hfiber_ae : ∀ᵐ x ∂Pn,
      (piCondKernel ρ.condKernel n x) (Prod.mk x ⁻¹' E₂) ≤ B_2 := by
    filter_upwards [hx_good_ae] with x hx
    rw [piCondKernel_apply]
    let κ_x : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ ρ.condKernel (x i)
    have hκ_prob : IsProbabilityMeasure κ_x := inferInstance
    have hxK : ∀ i, x i ∈ K := fun i ↦ (hx i).1
    have hy_ae : ∀ᵐ y ∂κ_x, ∀ i : Fin n, |y i| ≤ 1 := by
      rw [ae_all_iff]; intro i
      have hmp := measurePreserving_eval (fun j : Fin n ↦ ρ.condKernel (x j)) i
      exact ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact (hx i).2.2)
    let x₂ := appendFin x x
    have hx₂ : ∀ j, x₂ j ∈ K := appendFin_mem hxK hxK
    obtain ⟨G, hG_cov, hG_card⟩ := exists_finset_isEmpLpCover_of_ne_top (hcov_ne x₂ hx₂)
    have hG_real : (G.card : ℝ) ≤ M_cov := by
      have h1 := hcov x₂ hx₂
      have h2 : (G.card : ℝ) = ((empL1CoveringNumber (u / 80) ℱ x₂).toNat : ℝ) := by
        rw [empL1CoveringNumber_def, ← hG_card, ENat.toNat_natCast]
      linarith
    let tr : (S → ℝ) → (S → ℝ) := fun g s ↦ trunc 1 (g s)
    let P_fn : (S → ℝ) → ℝ := fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i) - m (x i)) ^ 2
    let ev_g : (S → ℝ) → Set (Fin n → ℝ) := fun g ↦
      {y | (n : ℝ) * ((3 / 32) * (u + P_fn (tr g))) ≤
        ∑ i : Fin n, (tr g (x i) - m (x i)) * (y i - m (x i))}
    have hsub_union :
        (Prod.mk x ⁻¹' E₂) ∩ {y : Fin n → ℝ | ∀ i : Fin n, |y i| ≤ 1} ⊆ ⋃ g ∈ G, ev_g g := by
      rintro y ⟨⟨k, hk⟩, hy_bd⟩
      obtain ⟨g, hg, hdist⟩ := hG_cov (e k) (he_mem k)
      rw [empLpDist_one] at hdist
      have htr_dist2 : empL1Dist x₂ (e k) (tr g) ≤ u / 80 := by
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (by positivity)) hdist
        dsimp [tr]; rw [abs_sub_comm (e k (x₂ j)), abs_sub_comm (e k (x₂ j))]
        exact abs_trunc_sub_le (he_bd k (x₂ j))
      have htr_dist : empL1Dist x (e k) (tr g) ≤ u / 80 := by
        have h2 := empL1Dist_appendFin hn x x (e k) (tr g); dsimp [x₂] at htr_dist2; linarith
      have htr1 : ∀ s, |tr g s| ≤ 1 := fun s ↦ abs_trunc_le zero_le_one _
      have hP_err : P_fn (tr g) - empA k x ≤ u / 20 := by
        have h1 := (abs_le.mp (abs_empSq_sub_le hn (he_bd k) htr1 hm_bd x)).2
        dsimp [P_fn, empA] at h1 ⊢; linarith
      have hC_err : 2 * cross k x y -
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (tr g (x i) - m (x i)) * (y i - m (x i))) ≤ u / 20 := by
        have h1 : 2 * cross k x y -
              2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (tr g (x i) - m (x i)) * (y i - m (x i))) ≤
            4 * empL1Dist x (e k) (tr g) := by
          dsimp [cross]; rw [empL1Dist_def]
          rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
          calc 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((e k (x i) - m (x i)) * (y i - m (x i)) -
                  (tr g (x i) - m (x i)) * (y i - m (x i))))
              ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e k (x i) - tr g (x i)| * 2) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)) zero_le_two
                have hrew : (e k (x i) - m (x i)) * (y i - m (x i)) -
                    (tr g (x i) - m (x i)) * (y i - m (x i)) =
                    (e k (x i) - tr g (x i)) * (y i - m (x i)) := by ring
                rw [hrew]; refine (le_abs_self _).trans ?_; rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  ((abs_sub _ _).trans (by linarith [hy_bd i, hm_bd (x i)])) (abs_nonneg _)
            _ = 4 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e k (x i) - tr g (x i)|) := by
                rw [← Finset.sum_mul]; ring
        linarith
      have hP_nn : 0 ≤ P_fn (tr g) :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2_ge : (3 / 16 : ℝ) * (u + P_fn (tr g)) ≤
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (tr g (x i) - m (x i)) * (y i - m (x i))) := by linarith
      refine Set.mem_iUnion₂.mpr ⟨g, hg, ?_⟩
      dsimp [ev_g]
      calc (n : ℝ) * ((3 / 32) * (u + P_fn (tr g)))
          = (n : ℝ) * ((1 / 2) * ((3 / 16) * (u + P_fn (tr g)))) := by ring
        _ ≤ (n : ℝ) * ((1 / 2) * (2 * ((n : ℝ)⁻¹ *
              ∑ i : Fin n, (tr g (x i) - m (x i)) * (y i - m (x i))))) := by gcongr
        _ = ∑ i : Fin n, (tr g (x i) - m (x i)) * (y i - m (x i)) := by field_simp [hn_pos.ne']
    have hev_g_bound : ∀ g ∈ G, κ_x.real (ev_g g) ≤ Real.exp (-(n : ℝ) * u / 939) := by
      intro g _
      let c_vec : Fin n → ℝ := fun i ↦ tr g (x i) - m (x i)
      let W : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ c_vec i * (y i - m (x i))
      have hW_ind : iIndepFun W κ_x :=
        (iIndepFun_pi (μ := fun i : Fin n ↦ ρ.condKernel (x i)) (fun _ ↦ aemeasurable_id)).comp
          (fun i z ↦ c_vec i * (z - m (x i)))
          (fun i ↦ measurable_const.mul (measurable_id.sub measurable_const))
      have hc_bd : ∀ i, |c_vec i| ≤ 2 := fun i ↦
        (abs_sub _ _).trans (by linarith [abs_trunc_le zero_le_one (g (x i)), hm_bd (x i)])
      have hW_ae_bd : ∀ i, ∀ᵐ y ∂κ_x, |W i y| ≤ 4 := fun i ↦ by
        filter_upwards [hy_ae] with y hy
        dsimp [W]; rw [abs_mul]
        have hym : |y i - m (x i)| ≤ 2 := (abs_sub _ _).trans (by linarith [hy i, hm_bd (x i)])
        calc |c_vec i| * |y i - m (x i)| ≤ 2 * 2 :=
              mul_le_mul (hc_bd i) hym (abs_nonneg _) zero_le_two
          _ = 4 := by norm_num
      have hW_L2 : ∀ i, MemLp (W i) 2 κ_x := fun i ↦
        MemLp.of_bound
          (measurable_const.mul ((measurable_pi_apply i).sub measurable_const)).aestronglyMeasurable
          4 (by simpa [Real.norm_eq_abs] using hW_ae_bd i)
      have hW_mean : ∀ i, κ_x[W i] = 0 := fun i ↦ by
        have hmp := measurePreserving_eval (fun j : Fin n ↦ ρ.condKernel (x j)) i
        have hprob_i : IsProbabilityMeasure (ρ.condKernel (x i)) :=
          IsMarkovKernel.isProbabilityMeasure (x i)
        have hid_int : Integrable (fun z : ℝ ↦ z) (ρ.condKernel (x i)) :=
          Integrable.of_bound measurable_id.aestronglyMeasurable 1
            ((hx i).2.2.mono fun z hz ↦ by simpa [Real.norm_eq_abs] using hz)
        have hm_f : Measurable (fun z : ℝ ↦ c_vec i * (z - m (x i))) :=
          measurable_const.mul (measurable_id.sub measurable_const)
        change ∫ y, c_vec i * (y i - m (x i)) ∂κ_x = 0
        have heval : ∫ y, c_vec i * (y i - m (x i)) ∂κ_x =
            ∫ z, c_vec i * (z - m (x i)) ∂(ρ.condKernel (x i)) := by
          rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
            hm_f.aestronglyMeasurable]
        rw [heval, integral_const_mul, integral_sub hid_int (integrable_const _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, (hx i).2.1, sub_self, mul_zero]
      have hW_le4 : ∀ i, ∀ᵐ y ∂κ_x, W i y ≤ 4 := fun i ↦
        (hW_ae_bd i).mono fun y hy ↦ (le_abs_self _).trans hy
      have hP_nn : 0 ≤ P_fn (tr g) :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hV_le : ∑ i : Fin n, ∫ y, W i y ^ 2 ∂κ_x ≤ 4 * (n : ℝ) * P_fn (tr g) := by
        have hterm : ∀ i : Fin n, ∫ y, W i y ^ 2 ∂κ_x ≤ 4 * c_vec i ^ 2 := fun i ↦ by
          have hae : ∀ᵐ y ∂κ_x, W i y ^ 2 ≤ 4 * c_vec i ^ 2 := by
            filter_upwards [hy_ae] with y hy
            dsimp [W]; rw [mul_pow, mul_comm (c_vec i ^ 2)]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hym : |y i - m (x i)| ≤ 2 := (abs_sub _ _).trans (by linarith [hy i, hm_bd (x i)])
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hym 2).trans_eq (by norm_num)
          exact (integral_mono_ae (hW_L2 i).integrable_sq (integrable_const _) hae).trans_eq
            (by simp)
        calc ∑ i : Fin n, ∫ y, W i y ^ 2 ∂κ_x
            ≤ ∑ i : Fin n, 4 * c_vec i ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = 4 * (n : ℝ) * P_fn (tr g) := by
              dsimp [P_fn, c_vec]; rw [← Finset.mul_sum]; field_simp [hn_pos.ne']
      have hben := bennett_upper_tail_bound (ε := (n : ℝ) * ((3 / 32) * (u + P_fn (tr g))))
        hW_ind hW_L2 hW_mean hW_le4 (by norm_num : (0 : ℝ) < 4) hV_le (by positivity)
      refine hben.trans (Real.exp_le_exp.mpr ?_)
      set ε := (n : ℝ) * ((3 / 32) * (u + P_fn (tr g)))
      set V := 4 * (n : ℝ) * P_fn (tr g)
      have hden : 2 * (V + 4 * ε / 3) ≤ (33 / 4) * (n : ℝ) * (u + P_fn (tr g)) := by
        dsimp [V, ε]; nlinarith [hn_pos, hu]
      have huq : u + P_fn (tr g) ≠ 0 := by linarith
      have h1 : (n : ℝ) * (u + P_fn (tr g)) / 939 ≤ ε ^ 2 / (2 * (V + 4 * ε / 3)) := by
        have heq : ε ^ 2 / ((33 / 4) * (n : ℝ) * (u + P_fn (tr g))) =
            (3 / 2816) * ((n : ℝ) * (u + P_fn (tr g))) := by
          dsimp [ε]; field_simp [hn_pos.ne', huq]; ring
        have hnn : 0 ≤ (n : ℝ) * (u + P_fn (tr g)) := by positivity
        have hq : (n : ℝ) * (u + P_fn (tr g)) / 939 ≤
            ε ^ 2 / ((33 / 4) * (n : ℝ) * (u + P_fn (tr g))) := by rw [heq]; linarith
        exact hq.trans (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden)
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      linarith [show (n : ℝ) * u / 939 ≤ (n : ℝ) * (u + P_fn (tr g)) / 939 by gcongr; linarith]
    have hκ_null : κ_x {y : Fin n → ℝ | ∀ i : Fin n, |y i| ≤ 1}ᶜ = 0 := ae_iff.mp hy_ae
    have hκ_real_eq : κ_x.real (Prod.mk x ⁻¹' E₂) ≤
        κ_x.real ((Prod.mk x ⁻¹' E₂) ∩ {y : Fin n → ℝ | ∀ i : Fin n, |y i| ≤ 1}) := by
      have hsub : Prod.mk x ⁻¹' E₂ ⊆
          ((Prod.mk x ⁻¹' E₂) ∩ {y : Fin n → ℝ | ∀ i : Fin n, |y i| ≤ 1}) ∪
            {y : Fin n → ℝ | ∀ i : Fin n, |y i| ≤ 1}ᶜ := fun y hy ↦ by
        by_cases h : ∀ i : Fin n, |y i| ≤ 1 <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr h]
      have hle : κ_x (Prod.mk x ⁻¹' E₂) ≤
          κ_x ((Prod.mk x ⁻¹' E₂) ∩ {y : Fin n → ℝ | ∀ i : Fin n, |y i| ≤ 1}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hκ_null, add_zero]))
      exact ENNReal.toReal_mono (measure_ne_top _ _) hle
    have hreal_le : κ_x.real (Prod.mk x ⁻¹' E₂) ≤ M_cov * Real.exp (-(n : ℝ) * u / 939) := by
      calc κ_x.real (Prod.mk x ⁻¹' E₂)
          ≤ κ_x.real ((Prod.mk x ⁻¹' E₂) ∩ {y | ∀ i, |y i| ≤ 1}) := hκ_real_eq
        _ ≤ κ_x.real (⋃ g ∈ G, ev_g g) := measureReal_mono hsub_union (measure_ne_top _ _)
        _ ≤ ∑ g ∈ G, κ_x.real (ev_g g) := measureReal_biUnion_finset_le G ev_g
        _ ≤ ∑ _g ∈ G, Real.exp (-(n : ℝ) * u / 939) := Finset.sum_le_sum hev_g_bound
        _ = (G.card : ℝ) * Real.exp (-(n : ℝ) * u / 939) := by simp
        _ ≤ M_cov * Real.exp (-(n : ℝ) * u / 939) :=
            mul_le_mul_of_nonneg_right hG_real (Real.exp_pos _).le
    rw [← ENNReal.ofReal_toReal (measure_ne_top κ_x _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real_def] using hreal_le)
  have hcomp_enn : (Pn ⊗ₘ piCondKernel ρ.condKernel n) E₂ ≤ B_2 := by
    rw [Measure.compProd_apply hE2_meas]
    exact (lintegral_mono_ae hfiber_ae).trans_eq (by simp)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  simpa [Measure.real_def, E₂] using hto

/-- **Györfi et al. (2002) Theorem 11.4** (`L_bd = 1` case): uniform excess-risk relative
deviation tail bound via countable dense reduction, ghost-sample symmetrization, Rademacher
Bennett concentration, and conditional-kernel disintegration. -/
theorem excess_risk_tail_bound_of_empL1Cover_one {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X0 : Ω → S} {Y0 : Ω → ℝ} {X : Fin n → Ω → S} {Y : Fin n → Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hmap : ∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    (hY0_bd : ∀ ω, |Y0 ω| ≤ 1)
    {K : Set S} (hK_meas : MeasurableSet K) (hK : μ.map X0 K = 1)
    {m : S → ℝ} (hm_meas : Measurable m) (hm_bd : ∀ x, |m x| ≤ 1)
    (hm_cond : ∀ᵐ x ∂(μ.map (fun ω ↦ (X0 ω, Y0 ω))).fst,
      ∫ y, y ∂((μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x) = m x)
    {ℱ : Set (S → ℝ)} (hℱ_sep : HasCountablePointwiseDense ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ 1)
    {u M_cov : ℝ} (hu : 0 < u) (hM : 1 ≤ M_cov)
    (hcov_ne : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      empL1CoveringNumber (u / 80) ℱ x ≠ ⊤)
    (hcov : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      ((empL1CoveringNumber (u / 80) ℱ x).toNat : ℝ) ≤ M_cov) :
    μ.real {ω | ∃ f ∈ ℱ,
        (∫ x, (f x - m x) ^ 2 ∂(μ.map X0)) -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2) > u} ≤
      14 * M_cov * Real.exp (-(n : ℝ) * u / 5136) := by
  by_cases hnu : (n : ℝ) * u ≤ 5136
  · have hexp_ge : Real.exp (-1) ≤ Real.exp (-(n : ℝ) * u / 5136) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) hexp1
    have h1_le : (1 : ℝ) ≤ 14 * M_cov * Real.exp (-(n : ℝ) * u / 5136) := by nlinarith
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans (by simpa using h1_le)
  push Not at hnu
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      measureReal_empty]
    positivity
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hℱ_sep
  have hℱ₀_ne : ℱ₀.Nonempty := by obtain ⟨u₀, hu₀, _⟩ := hℱ₀_lim f₀ hf₀; exact ⟨u₀ 0, hu₀ 0⟩
  obtain ⟨e, he_range⟩ := hℱ₀_cnt.exists_eq_range hℱ₀_ne
  have he_mem : ∀ k : ℕ, e k ∈ ℱ := fun k ↦ hℱ₀_sub (he_range ▸ Set.mem_range_self k)
  let expr : (S → ℝ) → Ω → ℝ := fun f ω ↦
    (∫ x, (f x - m x) ^ 2 ∂(μ.map X0)) -
      2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)
  let A_N : ℕ → Set Ω := fun N ↦ {ω | ∃ k : Fin N, expr (e k) ω > u}
  have hsub_iUnion : {ω | ∃ f ∈ ℱ, expr f ω > u} ⊆ ⋃ N : ℕ, A_N N := by
    intro ω ⟨f, hf, hgt⟩
    obtain ⟨u_seq, hu_seq, hu_lim⟩ := hℱ₀_lim f hf
    have hint_lim : Tendsto (fun j ↦ ∫ x, (u_seq j x - m x) ^ 2 ∂(μ.map X0)) atTop
        (𝓝 (∫ x, (f x - m x) ^ 2 ∂(μ.map X0))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
        (fun j ↦ (((hℱ_meas _ (hℱ₀_sub (hu_seq j))).sub hm_meas).pow_const 2)
          |>.aestronglyMeasurable)
        (integrable_const 4)
        (fun j ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |u_seq j x - m x| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hℱ_bd _ (hℱ₀_sub (hu_seq j)) x, hm_bd x])
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by norm_num))
        (ae_of_all _ fun x ↦ ((hu_lim x).sub tendsto_const_nhds).pow 2)
    have hemp_lim : Tendsto (fun j ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((u_seq j (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) atTop
        (𝓝 (2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
        (((hu_lim (X i ω)).sub tendsto_const_nhds).pow 2).sub tendsto_const_nhds)
    obtain ⟨j, hj⟩ := ((tendsto_order.mp (hint_lim.sub hemp_lim)).1 u hgt).exists
    obtain ⟨k, hk_eq⟩ := Set.mem_range.mp (he_range ▸ hu_seq j : u_seq j ∈ Set.range e)
    refine Set.mem_iUnion.mpr ⟨k + 1, ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩⟩
    dsimp only [expr]; rw [hk_eq]; exact hj
  have hAN_mono : Monotone A_N := fun _ _ hle _ ⟨k, hk⟩ ↦ ⟨⟨k.val, k.isLt.trans_le hle⟩, hk⟩
  have hAN_bound : ∀ N : ℕ, μ.real (A_N N) ≤ 3 * M_cov * Real.exp (-(n : ℝ) * u / 939) := by
    intro N
    let eN : Fin N → S → ℝ := fun k ↦ e k.val
    let ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
    have hρ_prob : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply (hX0.prodMk hY0) MeasurableSet.univ]; simp⟩
    have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
    let Pn : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ ρ.fst
    let cross : Fin N → (Fin n → S) → (Fin n → ℝ) → ℝ :=
      fun k x y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (eN k (x i) - m (x i)) * (y i - m (x i))
    let empA : Fin N → (Fin n → S) → ℝ :=
      fun k x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (eN k (x i) - m (x i)) ^ 2
    let μ_k : Fin N → ℝ := fun k ↦ ∫ z, (eN k z - m z) ^ 2 ∂ρ.fst
    let E₁_set : Set (Fin n → S) :=
      {x | ∃ k : Fin N, μ_k k - empA k x > (1 / 3) * (u + μ_k k)}
    let E₂_set : Set ((Fin n → S) × (Fin n → ℝ)) :=
      {p | ∃ k : Fin N, (1 / 4) * (u + empA k p.1) < 2 * cross k p.1 p.2}
    let E_tot : Set ((Fin n → S) × (Fin n → ℝ)) :=
      {p | ∃ k : Fin N, μ_k k - 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((eN k (p.1 i) - p.2 i) ^ 2 - (m (p.1 i) - p.2 i) ^ 2) > u}
    have hsub_tot : E_tot ⊆ (Prod.fst ⁻¹' E₁_set) ∪ E₂_set := by
      rintro ⟨x, y⟩ ⟨k, hk⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : μ_k k - empA k x ≤ (1 / 3) * (u + μ_k k) := by
        by_contra! hlt; exact hnot.1 ⟨k, hlt⟩
      have h2 : 2 * cross k x y ≤ (1 / 4) * (u + empA k x) := by
        by_contra! hlt; exact hnot.2 ⟨k, hlt⟩
      have hsum : ∑ i : Fin n, ((eN k (x i) - y i) ^ 2 - (m (x i) - y i) ^ 2) =
          ∑ i : Fin n, (eN k (x i) - m (x i)) ^ 2 -
            2 * ∑ i : Fin n, (eN k (x i) - m (x i)) * (y i - m (x i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have halg : μ_k k - 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((eN k (x i) - y i) ^ 2 - (m (x i) - y i) ^ 2) =
          μ_k k - 2 * empA k x + 4 * cross k x y := by dsimp [empA, cross]; rw [hsum]; ring
      rw [halg] at hk; linarith
    have hmap_joint : μ.map (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) =
        Pn ⊗ₘ piCondKernel ρ.condKernel n := by
      have hpi : μ.map (fun ω i ↦ (X i ω, Y i ω)) = Measure.pi (fun _ : Fin n ↦ ρ) := by
        rw [hindep.map_fun_eq_pi_map (fun i ↦ ((hX i).prodMk (hY i)).aemeasurable)]
        congr 1; funext i; exact hmap i
      have hcomp : (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) =
          (MeasurableEquiv.arrowProdEquivProdArrow S ℝ (Fin n)) ∘
            (fun ω i ↦ (X i ω, Y i ω)) := rfl
      rw [hcomp, ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow S ℝ (Fin n)).measurable
        (measurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hY i)), hpi]
      exact pi_map_arrowProdEquivProdArrow_eq_compProd ρ n
    have hAN_eq : A_N N = (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) ⁻¹' E_tot := by
      ext ω; simp [A_N, expr, E_tot, eN, μ_k, hfst]
    have hEtot_real : μ.real (A_N N) = (Pn ⊗ₘ piCondKernel ρ.condKernel n).real E_tot := by
      rw [hAN_eq, Measure.real_def, Measure.real_def, ← hmap_joint, Measure.map_apply]
      · exact (measurable_pi_iff.mpr fun i ↦ hX i).prodMk (measurable_pi_iff.mpr fun i ↦ hY i)
      · rw [show E_tot = ⋃ k : Fin N, {p : (Fin n → S) × (Fin n → ℝ) |
            u < μ_k k - 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
              ((eN k (p.1 i) - p.2 i) ^ 2 - (m (p.1 i) - p.2 i) ^ 2)} by ext p; simp [E_tot]]
        refine MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const
          (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            ?_)))
        have hfst_i : Measurable fun p : (Fin n → S) × (Fin n → ℝ) ↦ p.1 i :=
          (measurable_pi_apply i).comp measurable_fst
        have hsnd_i : Measurable fun p : (Fin n → S) × (Fin n → ℝ) ↦ p.2 i :=
          (measurable_pi_apply i).comp measurable_snd
        exact (((hℱ_meas (eN k) (he_mem k.val)).comp hfst_i).sub hsnd_i).pow_const 2 |>.sub
          (((hm_meas.comp hfst_i).sub hsnd_i).pow_const 2)
    have hfst_comp : (Pn ⊗ₘ piCondKernel ρ.condKernel n).fst = Pn :=
      Measure.fst_compProd Pn (piCondKernel ρ.condKernel n)
    have h1_bound := event1_bound (N := N) (e := eN) hn hK_meas (hfst ▸ hK) hm_meas hm_bd
      (fun k ↦ hℱ_meas _ (he_mem k.val)) (fun k ↦ hℱ_bd _ (he_mem k.val))
      (fun k ↦ he_mem k.val) hu hnu hM hcov_ne hcov
    have h2_bound := event2_bound (N := N) (e := eN) hn hX0 hY0 hY0_bd hK_meas hK hm_meas hm_bd
      hm_cond (fun k ↦ hℱ_meas _ (he_mem k.val)) (fun k ↦ hℱ_bd _ (he_mem k.val))
      (fun k ↦ he_mem k.val) hu hM hcov_ne hcov
    have hfst_real : (Pn ⊗ₘ piCondKernel ρ.condKernel n).real (Prod.fst ⁻¹' E₁_set) =
        Pn.real E₁_set := by
      have hE1_meas : MeasurableSet E₁_set := by
        rw [show E₁_set = ⋃ k : Fin N, {x | (1 / 3) * (u + μ_k k) < μ_k k - empA k x} by
          ext x; simp [E₁_set]]
        exact MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const
          (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (((hℱ_meas _ (he_mem k.val)).sub hm_meas).comp (measurable_pi_apply i)).pow_const 2)))
      have hfst_apply : (Pn ⊗ₘ piCondKernel ρ.condKernel n) (Prod.fst ⁻¹' E₁_set) = Pn E₁_set := by
        calc (Pn ⊗ₘ piCondKernel ρ.condKernel n) (Prod.fst ⁻¹' E₁_set)
            = (Pn ⊗ₘ piCondKernel ρ.condKernel n).fst E₁_set :=
              (Measure.map_apply measurable_fst hE1_meas).symm
          _ = Pn E₁_set := by rw [hfst_comp]
      rw [Measure.real_def, Measure.real_def, hfst_apply]
    have hexp_mono : Real.exp (-(n : ℝ) * u / 672) ≤ Real.exp (-(n : ℝ) * u / 939) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      have hnn : 0 ≤ (n : ℝ) * u := by positivity
      linarith
    calc μ.real (A_N N)
        = (Pn ⊗ₘ piCondKernel ρ.condKernel n).real E_tot := hEtot_real
      _ ≤ (Pn ⊗ₘ piCondKernel ρ.condKernel n).real ((Prod.fst ⁻¹' E₁_set) ∪ E₂_set) :=
          measureReal_mono hsub_tot (measure_ne_top _ _)
      _ ≤ (Pn ⊗ₘ piCondKernel ρ.condKernel n).real (Prod.fst ⁻¹' E₁_set) +
            (Pn ⊗ₘ piCondKernel ρ.condKernel n).real E₂_set := measureReal_union_le _ _
      _ = Pn.real E₁_set + (Pn ⊗ₘ piCondKernel ρ.condKernel n).real E₂_set := by rw [hfst_real]
      _ ≤ 2 * M_cov * Real.exp (-(n : ℝ) * u / 672) +
            M_cov * Real.exp (-(n : ℝ) * u / 939) := add_le_add h1_bound h2_bound
      _ ≤ 2 * M_cov * Real.exp (-(n : ℝ) * u / 939) +
            M_cov * Real.exp (-(n : ℝ) * u / 939) := by gcongr
      _ = 3 * M_cov * Real.exp (-(n : ℝ) * u / 939) := by ring
  have htend : Tendsto (fun N ↦ μ.real (A_N N)) atTop (𝓝 (μ.real (⋃ N : ℕ, A_N N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hAN_mono)
  have hlim_le := le_of_tendsto htend (Eventually.of_forall hAN_bound)
  have hexp_mono : Real.exp (-(n : ℝ) * u / 939) ≤ Real.exp (-(n : ℝ) * u / 5136) := by
    refine Real.exp_le_exp.mpr ?_; rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    have hnn : 0 ≤ (n : ℝ) * u := by positivity
    linarith
  calc μ.real {ω | ∃ f ∈ ℱ, expr f ω > u}
      ≤ μ.real (⋃ N : ℕ, A_N N) := measureReal_mono hsub_iUnion (measure_ne_top _ _)
    _ ≤ 3 * M_cov * Real.exp (-(n : ℝ) * u / 939) := hlim_le
    _ ≤ 14 * M_cov * Real.exp (-(n : ℝ) * u / 5136) := by
        have hM_nn : 0 ≤ M_cov := by linarith
        nlinarith [Real.exp_pos (-(n : ℝ) * u / 939)]

/-- **Györfi et al. (2002) Theorem 11.4** (general bound `L_bd > 0`): rescaled from
`excess_risk_tail_bound_of_empL1Cover_one`. -/
theorem excess_risk_tail_bound_of_empL1Cover {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X0 : Ω → S} {Y0 : Ω → ℝ} {X : Fin n → Ω → S} {Y : Fin n → Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hmap : ∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    {L_bd : ℝ} (hL_pos : 0 < L_bd) (hY0_bd : ∀ ω, |Y0 ω| ≤ L_bd)
    {K : Set S} (hK_meas : MeasurableSet K) (hK : μ.map X0 K = 1)
    {m : S → ℝ} (hm_meas : Measurable m) (hm_bd : ∀ x, |m x| ≤ L_bd)
    (hm_cond : ∀ᵐ x ∂(μ.map (fun ω ↦ (X0 ω, Y0 ω))).fst,
      ∫ y, y ∂((μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x) = m x)
    {ℱ : Set (S → ℝ)} (hℱ_sep : HasCountablePointwiseDense ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ L_bd)
    {u M_cov : ℝ} (hu : 0 < u) (hM : 1 ≤ M_cov)
    (hcov_ne : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      empL1CoveringNumber (u / (80 * L_bd)) ℱ x ≠ ⊤)
    (hcov : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      ((empL1CoveringNumber (u / (80 * L_bd)) ℱ x).toNat : ℝ) ≤ M_cov) :
    μ.real {ω | ∃ f ∈ ℱ, (∫ x, (f x - m x) ^ 2 ∂(μ.map X0)) - 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2) > u} ≤
      14 * M_cov * Real.exp (-(n : ℝ) * u / (5136 * L_bd ^ 2)) := by
  let Y0' : Ω → ℝ := fun ω ↦ L_bd⁻¹ * Y0 ω
  let Y' : Fin n → Ω → ℝ := fun i ω ↦ L_bd⁻¹ * Y i ω
  let m' : S → ℝ := fun x ↦ L_bd⁻¹ * m x
  let ℱ' : Set (S → ℝ) := (fun f x ↦ L_bd⁻¹ * f x) '' ℱ
  let u' : ℝ := u / L_bd ^ 2
  have hY0' : Measurable Y0' := measurable_const.mul hY0
  have hY' : ∀ i, Measurable (Y' i) := fun i ↦ measurable_const.mul (hY i)
  have hindep' : iIndepFun (fun i ω ↦ (X i ω, Y' i ω)) μ :=
    hindep.comp (fun _ p ↦ (p.1, L_bd⁻¹ * p.2))
      (fun _ ↦ measurable_fst.prodMk (measurable_const.mul measurable_snd))
  have hmap' : ∀ i, μ.map (fun ω ↦ (X i ω, Y' i ω)) = μ.map (fun ω ↦ (X0 ω, Y0' ω)) := fun i ↦ by
    let φ : S × ℝ → S × ℝ := fun p ↦ (p.1, L_bd⁻¹ * p.2)
    have hφ : Measurable φ := measurable_fst.prodMk (measurable_const.mul measurable_snd)
    rw [show (fun ω ↦ (X i ω, Y' i ω)) = φ ∘ (fun ω ↦ (X i ω, Y i ω)) from rfl,
      show (fun ω ↦ (X0 ω, Y0' ω)) = φ ∘ (fun ω ↦ (X0 ω, Y0 ω)) from rfl,
      ← Measure.map_map hφ ((hX i).prodMk (hY i)), ← Measure.map_map hφ (hX0.prodMk hY0), hmap i]
  have hY0'_bd : ∀ ω, |Y0' ω| ≤ 1 := fun ω ↦ by
    rw [show Y0' ω = L_bd⁻¹ * Y0 ω from rfl, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    exact (mul_le_mul_of_nonneg_left (hY0_bd ω) (inv_nonneg.mpr hL_pos.le)).trans_eq
      (inv_mul_cancel₀ hL_pos.ne')
  have hm'_meas : Measurable m' := measurable_const.mul hm_meas
  have hm'_bd : ∀ x, |m' x| ≤ 1 := fun x ↦ by
    rw [show m' x = L_bd⁻¹ * m x from rfl, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    exact (mul_le_mul_of_nonneg_left (hm_bd x) (inv_nonneg.mpr hL_pos.le)).trans_eq
      (inv_mul_cancel₀ hL_pos.ne')
  have hm'_cond : ∀ᵐ x ∂(μ.map (fun ω ↦ (X0 ω, Y0' ω))).fst,
      ∫ y, y ∂((μ.map (fun ω ↦ (X0 ω, Y0' ω))).condKernel x) = m' x := by
    let ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
    let ρ' := μ.map (fun ω ↦ (X0 ω, Y0' ω))
    have hρ_prob : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply (hX0.prodMk hY0) MeasurableSet.univ]; simp⟩
    have hρ'_prob : IsProbabilityMeasure ρ' :=
      ⟨by rw [Measure.map_apply (hX0.prodMk hY0') MeasurableSet.univ]; simp⟩
    have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
    have hfst' : ρ'.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0'
    have hρ_int : Integrable (fun p : S × ℝ ↦ p.2) ρ := by
      refine Integrable.of_bound measurable_snd.aestronglyMeasurable L_bd ?_
      rw [ae_map_iff (hX0.prodMk hY0).aemeasurable
        (measurableSet_le measurable_snd.norm measurable_const)]
      exact Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY0_bd ω
    have hρ'_int : Integrable (fun p : S × ℝ ↦ p.2) ρ' := by
      refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
      rw [ae_map_iff (hX0.prodMk hY0').aemeasurable
        (measurableSet_le measurable_snd.norm measurable_const)]
      exact Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY0'_bd ω
    have hg1 : Integrable (fun x ↦ ∫ y, y ∂(ρ'.condKernel x)) ρ'.fst := hρ'_int.integral_condKernel
    have hg2 : Integrable m' ρ'.fst := Integrable.of_bound hm'_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hm'_bd x)
    refine hg1.ae_eq_of_forall_setIntegral_eq _ _ hg2 fun s hs _ ↦ ?_
    have h1 : ∫ x in s, ∫ y, y ∂(ρ'.condKernel x) ∂ρ'.fst = ∫ p in s ×ˢ Set.univ, p.2 ∂ρ' :=
      Measure.setIntegral_condKernel_univ_right hs hρ'_int.integrableOn
    have h2 : ∫ p in s ×ˢ Set.univ, p.2 ∂ρ' = ∫ ω in X0 ⁻¹' s, Y0' ω ∂μ := by
      rw [← show (fun ω ↦ (X0 ω, Y0' ω)) ⁻¹' (s ×ˢ Set.univ) = X0 ⁻¹' s by ext ω; simp]
      exact setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
        (hX0.prodMk hY0').aemeasurable
    have h3 : ∫ ω in X0 ⁻¹' s, Y0' ω ∂μ = L_bd⁻¹ * ∫ ω in X0 ⁻¹' s, Y0 ω ∂μ := by
      simpa [Y0'] using integral_const_mul (μ := μ.restrict (X0 ⁻¹' s)) L_bd⁻¹ Y0
    have h4 : ∫ ω in X0 ⁻¹' s, Y0 ω ∂μ = ∫ p in s ×ˢ Set.univ, p.2 ∂ρ := by
      rw [← show (fun ω ↦ (X0 ω, Y0 ω)) ⁻¹' (s ×ˢ Set.univ) = X0 ⁻¹' s by ext ω; simp]
      exact (setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
        (hX0.prodMk hY0).aemeasurable).symm
    have h5 : ∫ p in s ×ˢ Set.univ, p.2 ∂ρ = ∫ x in s, ∫ y, y ∂(ρ.condKernel x) ∂ρ.fst :=
      (Measure.setIntegral_condKernel_univ_right hs hρ_int.integrableOn).symm
    have h6 : ∫ x in s, ∫ y, y ∂(ρ.condKernel x) ∂ρ.fst = ∫ x in s, m x ∂ρ.fst :=
      setIntegral_congr_ae hs (hm_cond.mono fun x hx _ ↦ hx)
    have h7 : L_bd⁻¹ * ∫ x in s, m x ∂ρ.fst = ∫ x in s, m' x ∂ρ'.fst := by
      rw [hfst, ← hfst']
      simpa [m'] using (integral_const_mul (μ := ρ'.fst.restrict s) L_bd⁻¹ m).symm
    rw [h1, h2, h3, h4, h5, h6, h7]
  have hℱ'_sep : HasCountablePointwiseDense ℱ' := hasCountablePointwiseDense_smul L_bd⁻¹ hℱ_sep
  have hℱ'_meas : ∀ g ∈ ℱ', Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact measurable_const.mul (hℱ_meas f hf)
  have hℱ'_bd : ∀ g ∈ ℱ', ∀ x, |g x| ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩ x; rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    exact (mul_le_mul_of_nonneg_left (hℱ_bd f hf x) (inv_nonneg.mpr hL_pos.le)).trans_eq
      (inv_mul_cancel₀ hL_pos.ne')
  have hu' : 0 < u' := by positivity
  have hrad_eq : u' / 80 / L_bd⁻¹ = u / (80 * L_bd) := by dsimp [u']; field_simp [hL_pos.ne']
  have hcov'_ne : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      empL1CoveringNumber (u' / 80) ℱ' x ≠ ⊤ := fun x hx ↦ by
    have hle := empL1CoveringNumber_smul_image_le (inv_pos.mpr hL_pos) ℱ x (ε := u' / 80)
    rw [hrad_eq] at hle; exact ne_top_of_le_ne_top (hcov_ne x hx) hle
  have hcov' : ∀ x : Fin (2 * n) → S, (∀ i, x i ∈ K) →
      ((empL1CoveringNumber (u' / 80) ℱ' x).toNat : ℝ) ≤ M_cov := fun x hx ↦ by
    have hle := empL1CoveringNumber_smul_image_le (inv_pos.mpr hL_pos) ℱ x (ε := u' / 80)
    rw [hrad_eq] at hle
    exact (Nat.cast_le.mpr (ENat.toNat_le_toNat hle (hcov_ne x hx))).trans (hcov x hx)
  have hbound := excess_risk_tail_bound_of_empL1Cover_one hn hX0 hY0' hX hY' hindep' hmap'
    hY0'_bd hK_meas hK hm'_meas hm'_bd hm'_cond hℱ'_sep hℱ'_meas hℱ'_bd hu' hM hcov'_ne hcov'
  have hset_eq :
      {ω | ∃ f ∈ ℱ, (∫ x, (f x - m x) ^ 2 ∂(μ.map X0)) -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2) > u} =
      {ω | ∃ g ∈ ℱ', (∫ x, (g x - m' x) ^ 2 ∂(μ.map X0)) -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((g (X i ω) - Y' i ω) ^ 2 - (m' (X i ω) - Y' i ω) ^ 2) > u'} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hid : ∀ f : S → ℝ,
        ((∫ x, (L_bd⁻¹ * f x - m' x) ^ 2 ∂(μ.map X0)) -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((L_bd⁻¹ * f (X i ω) - Y' i ω) ^ 2 - (m' (X i ω) - Y' i ω) ^ 2)) =
        (L_bd ^ 2)⁻¹ * ((∫ x, (f x - m x) ^ 2 ∂(μ.map X0)) -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) := fun f ↦ by
      have h1 : (fun x ↦ (L_bd⁻¹ * f x - m' x) ^ 2) =
          fun x ↦ (L_bd ^ 2)⁻¹ * (f x - m x) ^ 2 := by ext x; dsimp [m']; ring
      have h2 : ∑ i : Fin n, ((L_bd⁻¹ * f (X i ω) - Y' i ω) ^ 2 - (m' (X i ω) - Y' i ω) ^ 2) =
          (L_bd ^ 2)⁻¹ * ∑ i : Fin n, ((f (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [Y', m']; ring
      rw [h1, integral_const_mul, h2]; ring
    have hL2_pos : 0 < L_bd ^ 2 := sq_pos_of_pos hL_pos
    constructor
    · rintro ⟨f, hf, hgt⟩
      refine ⟨fun x ↦ L_bd⁻¹ * f x, ⟨f, hf, rfl⟩, ?_⟩
      rw [hid f]; dsimp [u']; rw [div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr hL2_pos)
    · rintro ⟨_, ⟨f, hf, rfl⟩, hgt⟩
      refine ⟨f, hf, ?_⟩
      rw [hid f] at hgt; dsimp [u'] at hgt; rw [div_eq_inv_mul] at hgt
      have hmul := mul_lt_mul_of_pos_left hgt hL2_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hL2_pos.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hL2_pos.ne', one_mul] at hmul
  rw [hset_eq]; refine hbound.trans_eq ?_; congr 2; dsimp [u']; ring

end GyorfiThm11_4

end Papers.arxiv_2608_25743


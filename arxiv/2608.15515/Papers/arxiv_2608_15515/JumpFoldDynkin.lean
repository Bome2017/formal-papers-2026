module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.JumpFold
public import Papers.arxiv_2608_15515.JumpFoldMeasurable
public import Papers.arxiv_2608_15515.PoissonSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynkin Formulas for Time-Ordered Poisson Jump Folds

Stopped and interval Dynkin formulas (`dynkin_jumpFold_between`, `dynkin_jumpFold_interval`) for
time-ordered jump folds `jumpFoldLe` on `CubePoissonSpace n` via Mecke–Campbell integration
(`arXiv:2608.15515`, Sections 2.2, 3.1, and 4–5), formalized in Lean with standard Lean axioms.

## Main declarations

- `measurable_clamp_Icc`, `exists_bound_clamp_Icc`: measurability and uniform bounds for
  time-clamped functions on compact intervals.
- `dynkin_jumpFold_between`: stopped Dynkin formula between `[τ₁, τ₂]` with a past-measurable
  weight `w`.
- `dynkin_jumpFold_interval`: interval `[a, b]` Dynkin formula on `revFiltration n M a`-measurable
  events `A`.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 2.2, 3.1, 4.1–4.3, and 5.1–5.2).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section JumpFoldDynkin

lemma measurable_clamp_Icc {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : ℝ) (f : ℝ → α → ℝ)
    (hf : ∀ y : α, ContinuousOn (fun t ↦ f t y) (Set.Icc a b)) :
    Measurable (fun p : ℝ × α ↦ if p.1 ∈ Set.Icc a b then f p.1 p.2 else 0) := by
  classical
  have := Fintype.ofFinite α
  have hext : ∀ y : α, (fun t : ℝ ↦ if t ∈ Set.Icc a b then f t y else 0) =
      Function.extend Subtype.val ((Set.Icc a b).domRestrict (fun t ↦ f t y))
        (fun _ ↦ 0) := by
    intro y; ext t; by_cases ht : t ∈ Set.Icc a b
    · simp only [ht, ↓reduceIte]
      exact (Subtype.val_injective.extend_apply
        ((Set.Icc a b).domRestrict (fun t ↦ f t y)) (fun _ ↦ 0) ⟨t, ht⟩).symm
    · simp only [ht, ↓reduceIte]
      exact (Function.extend_apply' ((Set.Icc a b).domRestrict (fun t ↦ f t y))
        (fun _ ↦ 0) t fun ⟨x, hxt⟩ ↦ ht (hxt ▸ x.2)).symm
  rw [show (fun p : ℝ × α ↦ if p.1 ∈ Set.Icc a b then f p.1 p.2 else 0) =
      fun p ↦ ∑ y : α, if p.2 = y then (if p.1 ∈ Set.Icc a b then f p.1 y else 0) else 0
      from funext fun ⟨t, y⟩ ↦ by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_const) ?_ measurable_const
  have hext_y := hext y
  change Measurable ((fun t : ℝ ↦ if t ∈ Set.Icc a b then f t y else 0) ∘ Prod.fst)
  rw [hext_y]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp (hf y)).measurable measurable_const).comp
    measurable_fst

lemma exists_bound_clamp_Icc {α : Type*} [Finite α] (a b : ℝ) (f : ℝ → α → ℝ)
    (hf : ∀ y : α, ContinuousOn (fun t ↦ f t y) (Set.Icc a b)) :
    ∃ C, ∀ t y, |if t ∈ Set.Icc a b then f t y else 0| ≤ C := by
  classical
  have := Fintype.ofFinite α
  choose g hg using fun y ↦ isCompact_Icc.exists_bound_of_continuousOn (hf y)
  have hle_fold : ∀ (s : Finset α) (y : α), y ∈ s → g y ≤ s.fold max (0 : ℝ) g := by
    intro s y hy
    induction s using Finset.induction_on with
    | empty => exact absurd hy (Finset.notMem_empty y)
    | @insert z s hz ih =>
      rw [Finset.fold_insert hz]
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact le_max_left _ _
      · exact (ih hys).trans (le_max_right _ _)
  refine ⟨Finset.univ.fold max (0 : ℝ) g, fun t y ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc a b
  · simp only [ht, ↓reduceIte]
    exact (hg y t ht).trans (hle_fold Finset.univ y (Finset.mem_univ y))
  · simp only [ht, ↓reduceIte, abs_zero]
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih => rw [Finset.fold_insert hz]; exact le_max_of_le_right ih

private lemma tsum_indicator_pts_eq' {α : Type*} (s R : Set (ℝ × ℝ))
    (f : ℝ × ℝ → α) [AddCommMonoid α] [TopologicalSpace α] :
    (∑' p : s, R.indicator f p.1) = ∑' y : ↑(s ∩ R), f y.1 := by
  let e : ↑(s ∩ R) ≃ {p : s // p.1 ∈ R} :=
    { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hind : (fun p : s ↦ R.indicator f p.1) =
      {p : s | p.1 ∈ R}.indicator (fun p : s ↦ f p.1) := by
    ext p; by_cases hp : p.1 ∈ R <;> simp [hp]
  rw [hind, ← tsum_subtype {p : s | p.1 ∈ R} (fun p : s ↦ f p.1)]
  exact (Equiv.tsum_eq e (fun p : {p : s // p.1 ∈ R} ↦ f p.1.1)).symm

private lemma measurable_tsum_indicator_real {n : ℕ} {R : Set (ℝ × ℝ)}
    (hRb : Bornology.IsBounded R) (hRm : MeasurableSet R)
    {G : Fin n → ℝ → ℝ → CubePoissonSpace n → ℝ}
    (hG : Measurable
      (fun q : Fin n × ℝ × ℝ × CubePoissonSpace n ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2))
    (i : Fin n) :
    Measurable (fun ω : CubePoissonSpace n ↦
      ∑' p : (ω.2 i).pts, R.indicator (fun q ↦ G i q.1 q.2 ω) p.1) := by
  have hfin (ω : CubePoissonSpace n) : {p : (ω.2 i).pts | p.1 ∈ R}.Finite :=
    Set.Finite.of_finite_image
      (((ω.2 i).finite_inter hRb).subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩))
      Subtype.coe_injective.injOn
  have heq : (fun ω : CubePoissonSpace n ↦
      ∑' p : (ω.2 i).pts, R.indicator (fun q ↦ G i q.1 q.2 ω) p.1) =
      fun ω ↦ (∑' y : ↑((ω.2 i).pts ∩ R), ENNReal.ofReal (G i y.1.1 y.1.2 ω)).toReal -
        (∑' y : ↑((ω.2 i).pts ∩ R), ENNReal.ofReal (-G i y.1.1 y.1.2 ω)).toReal := by
    ext ω
    rw [← tsum_indicator_pts_eq' (ω.2 i).pts R (fun q ↦ ENNReal.ofReal (G i q.1 q.2 ω)),
      ← tsum_indicator_pts_eq' (ω.2 i).pts R (fun q ↦ ENNReal.ofReal (-G i q.1 q.2 ω))]
    have hs1 : Summable (fun p : (ω.2 i).pts ↦
        R.indicator (fun q ↦ ENNReal.ofReal (G i q.1 q.2 ω)) p.1) :=
      summable_of_ne_finset_zero (s := (hfin ω).toFinset) fun p hp ↦
        Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin ω).mem_toFinset.mpr hm)) _
    have hs2 : Summable (fun p : (ω.2 i).pts ↦
        R.indicator (fun q ↦ ENNReal.ofReal (-G i q.1 q.2 ω)) p.1) :=
      summable_of_ne_finset_zero (s := (hfin ω).toFinset) fun p hp ↦
        Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin ω).mem_toFinset.mpr hm)) _
    have hne1 : (∑' p : (ω.2 i).pts,
        R.indicator (fun q ↦ ENNReal.ofReal (G i q.1 q.2 ω)) p.1) ≠ ⊤ := by
      rw [tsum_eq_sum (s := (hfin ω).toFinset) fun p hp ↦
        Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin ω).mem_toFinset.mpr hm)) _]
      exact ENNReal.sum_ne_top.mpr fun p _ ↦ by by_cases hp : p.1 ∈ R <;> simp [hp]
    have hne2 : (∑' p : (ω.2 i).pts,
        R.indicator (fun q ↦ ENNReal.ofReal (-G i q.1 q.2 ω)) p.1) ≠ ⊤ := by
      rw [tsum_eq_sum (s := (hfin ω).toFinset) fun p hp ↦
        Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin ω).mem_toFinset.mpr hm)) _]
      exact ENNReal.sum_ne_top.mpr fun p _ ↦ by by_cases hp : p.1 ∈ R <;> simp [hp]
    rw [ENNReal.tsum_toReal_eq (fun p ↦ by by_cases hp : p.1 ∈ R <;> simp [hp]),
      ENNReal.tsum_toReal_eq (fun p ↦ by by_cases hp : p.1 ∈ R <;> simp [hp]),
      ← Summable.tsum_sub (ENNReal.summable_toReal hne1) (ENNReal.summable_toReal hne2)]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p.1 ∈ R
    · simp only [Set.indicator_of_mem hp]
      by_cases hg : 0 ≤ G i p.1.1 p.1.2 ω
      · rw [ENNReal.toReal_ofReal hg, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hg),
          ENNReal.toReal_zero, sub_zero]
      · have hlt : G i p.1.1 p.1.2 ω < 0 := lt_of_not_ge hg
        rw [ENNReal.ofReal_of_nonpos hlt.le, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (neg_pos.mpr hlt).le, zero_sub, neg_neg]
    · simp [hp]
  rw [heq]
  have hm_pos : Measurable (fun p : CubePoissonSpace n × (ℝ × ℝ) ↦
      ENNReal.ofReal (G i p.2.1 p.2.2 p.1)) :=
    ENNReal.measurable_ofReal.comp (hG.comp (measurable_const.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))))
  have hm_neg : Measurable (fun p : CubePoissonSpace n × (ℝ × ℝ) ↦
      ENNReal.ofReal (-G i p.2.1 p.2.2 p.1)) :=
    ENNReal.measurable_ofReal.comp (hG.comp (measurable_const.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))).neg
  exact ((measurable_tsum_window_prod hRb hRm hm_pos).comp
    (measurable_id.prodMk (measurable_coordPoints i))).ennreal_toReal.sub
    ((measurable_tsum_window_prod hRb hRm hm_neg).comp
      (measurable_id.prodMk (measurable_coordPoints i))).ennreal_toReal

/-- Stopped Dynkin identity between random times `τ₁ ≤ τ₂` in `[a, To]` for `jumpFoldLe`. -/
theorem dynkin_jumpFold_between {n : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha : 0 ≤ a) (hToT : To ≤ T) (hM : 0 < M)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (hx₀_meas : Measurable x₀) (hstep_meas : Measurable (fun q : CubePoissonSpace n × Fin n ×
      ℝ × ℝ × α ↦ step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hx₀_past : ∀ i s z ω, s ∈ Set.Ioc a To → z ∈ Set.Ioc 0 M →
      x₀ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = x₀ ω)
    (hstep_past : ∀ i s z ω j s' z' y, s ∈ Set.Ioc a To → z ∈ Set.Ioc 0 M → s' ≤ s →
      step (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) j s' z' y = step ω j s' z' y)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ) (hτ_bounds : ∀ ω, a ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ To)
    (hτ₁_meas : Measurable τ₁) (hτ₂_meas : Measurable τ₂)
    (hτ_past : ∀ i s z ω, s ∈ Set.Ioc a To → z ∈ Set.Ioc 0 M →
      (s ≤ τ₁ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔ s ≤ τ₁ ω) ∧
      (s ≤ τ₂ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔ s ≤ τ₂ ω))
    (w : CubePoissonSpace n → ℝ) (hw_meas : Measurable w) (hw_bdd : ∃ C_w, ∀ ω, |w ω| ≤ C_w)
    (hw_past : ∀ i s z ω, s ∈ Set.Ioc a To → z ∈ Set.Ioc 0 M → τ₁ ω < s → s ≤ τ₂ ω →
      w (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = w ω)
    (h h' : ℝ → α → ℝ) (hh : ∀ y : α, ∀ t ∈ Set.Icc a To, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y : α, ContinuousOn (fun t ↦ h' t y) (Set.Icc a To)) :
    ∫ ω, w ω * (h (τ₂ ω) (jumpFoldLe T M x₀ step (τ₂ ω) ω) -
        h (τ₁ ω) (jumpFoldLe T M x₀ step (τ₁ ω) ω)) ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc a To, ∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then
        w ω * (h' t (jumpFoldLt T M x₀ step t ω) + ∑ i : Fin n, ∫ z in Set.Ioc 0 M,
          (h t (step ω i t z (jumpFoldLt T M x₀ step t ω)) - h t (jumpFoldLt T M x₀ step t ω)))
        else 0) ∂(cubePoissonMeasure μ₀ T M) := by
  classical
  have := Fintype.ofFinite α
  let y₀ : α := x₀ (fun _ ↦ false, fun _ ↦ PointConfig.empty)
  let μ := cubePoissonMeasure μ₀ T M
  let X := jumpFoldLe T M x₀ step; let X_lt := jumpFoldLt T M x₀ step
  have hXlt_meas := measurable_jumpFoldLt T M x₀ step hx₀_meas hstep_meas
  have hh_cont : ∀ y : α, ContinuousOn (fun t ↦ h t y) (Set.Icc a To) :=
    fun y t ht ↦ (hh y t ht).continuousAt.continuousWithinAt
  let hc : ℝ → α → ℝ := fun t y ↦ if t ∈ Set.Icc a To then h t y else 0
  let hc' : ℝ → α → ℝ := fun t y ↦ if t ∈ Set.Icc a To then h' t y else 0
  obtain ⟨C, hC⟩ := exists_bound_clamp_Icc a To h hh_cont
  obtain ⟨C', hC'⟩ := exists_bound_clamp_Icc a To h' hh'_cont
  rcases hw_bdd with ⟨C_w, hCw⟩
  have hCw0 : 0 ≤ C_w := (abs_nonneg (w (fun _ ↦ false, fun _ ↦ PointConfig.empty))).trans (hCw _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a y₀)
  have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hC' a y₀)
  have h_ae : ∀ᵐ ω ∂μ, w ω * (h (τ₂ ω) (X (τ₂ ω) ω) - h (τ₁ ω) (X (τ₁ ω) ω)) =
      (∫ t in Set.Ioc a To, if τ₁ ω < t ∧ t ≤ τ₂ ω then w ω * hc' t (X_lt t ω) else 0) +
      ∑ i : Fin n, ∑' p : (ω.2 i).pts, (Set.Ioc a To ×ˢ Set.Ioc 0 M).indicator
        (fun q ↦ if τ₁ ω < q.1 ∧ q.1 ≤ τ₂ ω then
          w ω * (hc q.1 (step ω i q.1 q.2 (X_lt q.1 ω)) - hc q.1 (X_lt q.1 ω)) else 0) p.1 := by
    filter_upwards [ae_hasDistinctJumpTimes μ₀ T M] with ω hd
    obtain ⟨h1, h12, h2⟩ := hτ_bounds ω; have hIcc_sub := Set.Icc_subset_Icc h1 h2
    rw [(pathwise_jump_change_of_hasDistinctJumpTimes T M x₀ step (ha.trans h1) h12
      (h2.trans hToT) ω hd h h' (fun y t ht ↦ hh y t (hIcc_sub ht))
      (fun y ↦ (hh'_cont y).mono hIcc_sub)).2, mul_add]
    congr 1
    · rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h12]
      have hset_eq : Set.Ioc (τ₁ ω) (τ₂ ω) = Set.Ioc a To ∩ {t | τ₁ ω < t ∧ t ≤ τ₂ ω} := by
        ext t; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨ht1, ht2⟩ ↦ ⟨⟨h1.trans_lt ht1, ht2.trans h2⟩, ht1, ht2⟩, fun ⟨_, h⟩ ↦ h⟩
      have hset_meas : MeasurableSet {t : ℝ | τ₁ ω < t ∧ t ≤ τ₂ ω} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const)
      rw [hset_eq, ← setIntegral_indicator hset_meas]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc a To := Set.Ioc_subset_Icc_self ht
      by_cases hcond : τ₁ ω < t ∧ t ≤ τ₂ ω <;> simp [hcond, hc', X_lt, htIcc.1, htIcc.2]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← tsum_mul_left]; refine tsum_congr fun ⟨⟨s, z⟩, _⟩ ↦ ?_
      simp only [Set.indicator, Set.mem_prod, Set.mem_Ioc]
      by_cases hz : 0 < z ∧ z ≤ M
      · by_cases hs12 : τ₁ ω < s ∧ s ≤ τ₂ ω
        · have hsaTo : a < s ∧ s ≤ To := ⟨h1.trans_lt hs12.1, hs12.2.trans h2⟩
          have hsIcc : a ≤ s ∧ s ≤ To := ⟨hsaTo.1.le, hsaTo.2⟩
          simp [hs12, hsaTo, hsIcc, hz, hc, X_lt]
        · by_cases hsaTo : a < s ∧ s ≤ To <;> simp [hs12, hsaTo, hz]
      · simp [hz]
  let F₁ : CubePoissonSpace n → ℝ → ℝ := fun ω t ↦
    if τ₁ ω < t ∧ t ≤ τ₂ ω then w ω * hc' t (X_lt t ω) else 0
  let G : Fin n → ℝ → ℝ → CubePoissonSpace n → ℝ := fun i s z ω ↦
    if τ₁ ω < s ∧ s ≤ τ₂ ω then w ω * (hc s (step ω i s z (X_lt s ω)) - hc s (X_lt s ω)) else 0
  have hF₁_meas : Measurable (fun p : CubePoissonSpace n × ℝ ↦ F₁ p.1 p.2) :=
    Measurable.ite ((measurableSet_lt (hτ₁_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hτ₂_meas.comp measurable_fst)))
      ((hw_meas.comp measurable_fst).mul ((measurable_clamp_Icc a To h' hh'_cont).comp
        (measurable_snd.prodMk (hXlt_meas.comp measurable_swap)))) measurable_const
  have hG_meas : Measurable
      (fun q : Fin n × ℝ × ℝ × CubePoissonSpace n ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hm_ω : Measurable (fun q : Fin n × ℝ × ℝ × CubePoissonSpace n ↦ q.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hm_s : Measurable (fun q : Fin n × ℝ × ℝ × CubePoissonSpace n ↦ q.2.1) :=
      measurable_fst.comp measurable_snd
    have hm_lt := hXlt_meas.comp (hm_s.prodMk hm_ω)
    have hcm := measurable_clamp_Icc a To h hh_cont
    exact Measurable.ite ((measurableSet_lt (hτ₁_meas.comp hm_ω) hm_s).inter
      (measurableSet_le hm_s (hτ₂_meas.comp hm_ω))) ((hw_meas.comp hm_ω).mul
      ((hcm.comp (hm_s.prodMk (hstep_meas.comp (hm_ω.prodMk (measurable_fst.prodMk (hm_s.prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk hm_lt))))))).sub
        (hcm.comp (hm_s.prodMk hm_lt)))) measurable_const
  have hG_bound : ∀ i s z ω, |G i s z ω| ≤ C_w * (2 * C) := fun i s z ω ↦ by
    dsimp only [G]; split_ifs
    · rw [abs_mul]; exact mul_le_mul (hCw ω) ((abs_sub _ _).trans
        (by linarith [hC s (step ω i s z (X_lt s ω)), hC s (X_lt s ω)])) (abs_nonneg _) hCw0
    · simpa using mul_nonneg hCw0 (mul_nonneg zero_le_two hC0)
  have hG_past : ∀ i s z ω, s ∈ Set.Ioc a To → z ∈ Set.Ioc 0 M →
      G i s z (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = G i s z ω := by
    intro i s z ω hs hz; have hτ_eq := hτ_past i s z ω hs hz
    have hlt_eq : X_lt s (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = X_lt s ω :=
      jumpFoldLt_insertPt_eq T M x₀ step s i z ω (hx₀_past i s z ω hs hz)
        (fun j s' z' y hs' ↦ hstep_past i s z ω j s' z' y hs hz hs'.le)
    have hst_eq : step (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) i s z
        (X_lt s (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))) =
        step ω i s z (X_lt s ω) := by
      rw [hlt_eq]; exact hstep_past i s z ω i s z (X_lt s ω) hs hz le_rfl
    have hcond_iff : (τ₁ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) < s ∧
        s ≤ τ₂ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))) ↔
        (τ₁ ω < s ∧ s ≤ τ₂ ω) := by simp only [← not_le (a := s), hτ_eq.1, hτ_eq.2]
    dsimp only [G]; by_cases hc_pos : τ₁ ω < s ∧ s ≤ τ₂ ω
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond_iff.mpr hc_pos) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc_pos h),
        hw_past i s z ω hs hz hc_pos.1 hc_pos.2, hst_eq, hlt_eq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond_iff.mp h) hc_pos),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc_pos)]
  let ν : Measure ℝ := volume.restrict (Set.Ioc a To)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF₁_bound : ∀ ω t, ‖F₁ ω t‖ ≤ C_w * C' := fun ω t ↦ by
    dsimp only [F₁]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCw ω) (hC' t (X_lt t ω)) (abs_nonneg _) hCw0
    · simpa using mul_nonneg hCw0 hC'0
  have hF₁_int : Integrable (fun p : CubePoissonSpace n × ℝ ↦ F₁ p.1 p.2) (μ.prod ν) :=
    Integrable.of_bound hF₁_meas.aestronglyMeasurable (C_w * C')
      (ae_of_all _ fun ⟨ω, t⟩ ↦ hF₁_bound ω t)
  let F₂ : CubePoissonSpace n → ℝ → ℝ := fun ω t ↦ ∑ i : Fin n, ∫ z in Set.Ioc 0 M, G i t z ω
  have hF₂_eq : F₂ = fun ω t ↦ if τ₁ ω < t ∧ t ≤ τ₂ ω then
      w ω * ∑ i : Fin n, ∫ z in Set.Ioc 0 M,
        (hc t (step ω i t z (X_lt t ω)) - hc t (X_lt t ω)) else 0 := by
    ext ω t; dsimp only [F₂, G]
    by_cases hcond : τ₁ ω < t ∧ t ≤ τ₂ ω <;> simp [hcond, integral_const_mul, Finset.mul_sum]
  have hF₂_meas : Measurable (fun p : CubePoissonSpace n × ℝ ↦ F₂ p.1 p.2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hG_meas.comp (measurable_const.prodMk ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.prodMk
          (measurable_fst.comp measurable_fst))))).stronglyMeasurable
        |>.integral_prod_right').measurable
  have hF₂_bound : ∀ ω t, ‖F₂ ω t‖ ≤ n * (M * (C_w * (2 * C))) := fun ω t ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ hG_bound i t z ω)).trans_eq
        (by rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_real_Ioc_of_le hM.le, sub_zero, mul_comm])).trans (by simp))
  have hF₂_int : Integrable (fun p : CubePoissonSpace n × ℝ ↦ F₂ p.1 p.2) (μ.prod ν) :=
    Integrable.of_bound hF₂_meas.aestronglyMeasurable (n * (M * (C_w * (2 * C))))
      (ae_of_all _ fun ⟨ω, t⟩ ↦ hF₂_bound ω t)
  let R : Set (ℝ × ℝ) := Set.Ioc a To ×ˢ Set.Ioc 0 M
  have hRb : Bornology.IsBounded R := (Metric.isBounded_Ioc a To).prod (Metric.isBounded_Ioc 0 M)
  have hRm : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  let S_pois : CubePoissonSpace n → ℝ := fun ω ↦
    ∑ i : Fin n, ∑' p : (ω.2 i).pts, R.indicator (fun q ↦ G i q.1 q.2 ω) p.1
  have hS_pois_meas : Measurable S_pois :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_tsum_indicator_real hRb hRm hG_meas i
  have hS_pois_int : Integrable S_pois μ := by
    refine ⟨hS_pois_meas.aestronglyMeasurable, ?_⟩
    have hcount_lt : (∫⁻ ω, ∑ i : Fin n, ∑' p : (ω.2 i).pts,
        R.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 ∂μ) < ⊤ := by
      rw [lintegral_sum_pastMeasurable_eq μ₀ ha hToT (G := fun _ _ _ _ ↦ (1 : ℝ≥0∞))
        measurable_const (fun _ _ _ _ _ _ ↦ rfl)]
      simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (by simp)) (by simp)
    have hfin_pts (ω : CubePoissonSpace n) (i : Fin n) :
        {p : (ω.2 i).pts | p.1 ∈ R}.Finite :=
      Set.Finite.of_finite_image
        (((ω.2 i).finite_inter hRb).subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩))
        Subtype.coe_injective.injOn
    have hnorm_le (ω : CubePoissonSpace n) : ‖S_pois ω‖ₑ ≤
        ENNReal.ofReal (C_w * (2 * C)) *
          ∑ i : Fin n, ∑' p : (ω.2 i).pts, R.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 := by
      rw [Real.eNorm_eq_ofReal_abs, Finset.mul_sum]
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [tsum_eq_sum (s := (hfin_pts ω i).toFinset) fun p hp ↦
            Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin_pts ω i).mem_toFinset.mpr hm)) _,
          tsum_eq_sum (s := (hfin_pts ω i).toFinset) fun p hp ↦
            Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin_pts ω i).mem_toFinset.mpr hm)) _,
          Finset.mul_sum]
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpR : p.1 ∈ R := (hfin_pts ω i).mem_toFinset.mp hp
      simp only [Set.indicator_of_mem hpR, mul_one]
      exact ENNReal.ofReal_le_ofReal (hG_bound i p.1.1 p.1.2 ω)
    refine lt_of_le_of_lt (lintegral_mono hnorm_le) ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ by
      have heq1 : (fun ω : CubePoissonSpace n ↦ ∑' p : (ω.2 i).pts,
          R.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) =
          fun ω ↦ ∑' _ : ↑((ω.2 i).pts ∩ R), (1 : ℝ≥0∞) :=
        funext fun ω ↦ tsum_indicator_pts_eq' (ω.2 i).pts R (fun _ ↦ (1 : ℝ≥0∞))
      rw [heq1]
      exact (measurable_tsum_window_prod hRb hRm measurable_const).comp
        (measurable_id.prodMk (measurable_coordPoints i)))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcount_lt
  have h_ae' : (fun ω ↦ w ω * (h (τ₂ ω) (jumpFoldLe T M x₀ step (τ₂ ω) ω) -
      h (τ₁ ω) (jumpFoldLe T M x₀ step (τ₁ ω) ω))) =ᵐ[μ] fun ω ↦
      (∫ t in Set.Ioc a To, F₁ ω t) + S_pois ω := by
    filter_upwards [h_ae] with ω hω; simpa [F₁, G, S_pois, R] using hω
  have hmecke := integral_sum_pastMeasurable_eq μ₀ ha hToT hG_meas ⟨_, hG_bound⟩ hG_past
  have hswap1 := integral_integral_swap (f := F₁) hF₁_int
  have hswap2 := integral_integral_swap (f := F₂) hF₂_int
  rw [integral_congr_ae h_ae', integral_add hF₁_int.integral_prod_left hS_pois_int]
  change (∫ ω, ∫ t, F₁ ω t ∂ν ∂μ) + (∫ ω, S_pois ω ∂μ) = _
  rw [show (∫ ω, S_pois ω ∂μ) = ∫ ω, ∫ t, F₂ ω t ∂ν ∂μ from hmecke, hswap1, hswap2,
    ← integral_add hF₁_int.integral_prod_right hF₂_int.integral_prod_right]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have htIcc := Set.Ioc_subset_Icc_self ht
  rw [show (∫ ω, (if τ₁ ω < t ∧ t ≤ τ₂ ω then w ω * (h' t (X_lt t ω) +
        ∑ i : Fin n, ∫ z in Set.Ioc 0 M, (h t (step ω i t z (X_lt t ω)) - h t (X_lt t ω)))
      else 0) ∂μ) = ∫ ω, (F₁ ω t + F₂ ω t) ∂μ from
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      rw [hF₂_eq]; dsimp only [F₁]
      by_cases hτ : τ₁ ω < t ∧ t ≤ τ₂ ω <;> simp [hτ, hc, hc', htIcc.1, htIcc.2, mul_add])]
  exact (integral_add
    (Integrable.of_bound
      (hF₁_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (C_w * C') (ae_of_all _ fun ω ↦ hF₁_bound ω t))
    (Integrable.of_bound
      (hF₂_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (n * (M * (C_w * (2 * C)))) (ae_of_all _ fun ω ↦ hF₂_bound ω t))).symm

/-- Deterministic interval Dynkin formula on `[a, b]` for `jumpFoldLe` on a
`revFiltration n M a`-measurable event `A`. -/
theorem dynkin_jumpFold_interval {n : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a b T M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hM : 0 < M)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (hx₀_meas : Measurable x₀) (hstep_meas : Measurable (fun q : CubePoissonSpace n × Fin n ×
      ℝ × ℝ × α ↦ step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hx₀_past : ∀ i s z ω, s ∈ Set.Ioc a b → z ∈ Set.Ioc 0 M →
      x₀ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = x₀ ω)
    (hstep_past : ∀ i s z ω j s' z' y, s ∈ Set.Ioc a b → z ∈ Set.Ioc 0 M → s' ≤ s →
      step (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) j s' z' y = step ω j s' z' y)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M a] A)
    (h h' : ℝ → α → ℝ) (hh : ∀ y : α, ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y : α, ContinuousOn (fun t ↦ h' t y) (Set.Icc a b)) :
    ∫ ω in A, (h b (jumpFoldLe T M x₀ step b ω) -
        h a (jumpFoldLe T M x₀ step a ω)) ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc a b, ∫ ω in A, (h' t (jumpFoldLt T M x₀ step t ω) +
        ∑ i : Fin n, ∫ z in Set.Ioc 0 M, (h t (step ω i t z (jumpFoldLt T M x₀ step t ω)) -
          h t (jumpFoldLt T M x₀ step t ω))) ∂(cubePoissonMeasure μ₀ T M) := by
  have hAm := (revFiltration n M).le a A hA
  have h1 := dynkin_jumpFold_between μ₀ ha hbT hM x₀ step hx₀_meas hstep_meas
    hx₀_past hstep_past (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ⟨le_rfl, hab, le_rfl⟩)
    measurable_const measurable_const (fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    (A.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hAm)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
    (fun i s z ω hs _ _ _ ↦ by
      by_cases hω : ω ∈ A <;> simp [hω, mem_of_revFiltration_insertPt hs.1 hA i z ω])
    h h' hh hh'_cont
  rw [← show (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω *
      (h b (jumpFoldLe T M x₀ step b ω) - h a (jumpFoldLe T M x₀ step a ω))
      ∂(cubePoissonMeasure μ₀ T M)) =
      ∫ ω in A, (h b (jumpFoldLe T M x₀ step b ω) - h a (jumpFoldLe T M x₀ step a ω))
        ∂(cubePoissonMeasure μ₀ T M) from by
      rw [← integral_indicator hAm]; congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω], h1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [← integral_indicator hAm]; congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω, ht.1, ht.2]

end JumpFoldDynkin

end Papers.arxiv_2608_15515

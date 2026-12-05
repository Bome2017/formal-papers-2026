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
public import Papers.arxiv_2608_25743.RandomInitApprox
public import Papers.arxiv_2608_25743.OptimizationSteps
public import Papers.arxiv_2608_25743.ExcessRiskBounds
public import Papers.arxiv_2608_25743.RegressionWitnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Manifold Regression Setting and Expectation Helpers for Main Theorems

This module provides the approximate-manifold regression setting `IsManifoldRegressionSetting`,
measure pushforward identities for independent uniform weight
initialization and `r`-subset pruning, Fubini/Bayes excess-risk bounds for Step 7, and
exponential-tail decay bounds used in `UnifiedConvergenceRate` and `MainResults`.
-/

public section

namespace Papers.arxiv_2608_25743

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Manifold Regression Setting -/

section ManifoldSetting

/-- Regression data setting for Theorem 2, imposing `(A1)`, `(A3)`, `(A4)`,
independent uniform weight initialization and `r`-subset pruning, and approximate
`d*`-dimensional manifold support `supp(P_X) ⊆ deltaNeighborhood M δ` without
requiring `(A2)`. -/
@[expose] def IsManifoldRegressionSetting {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L r_n n : ℕ} (p C c2 A_n B : ℝ) (r : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    Measurable X0 ∧ Measurable Y0 ∧
    (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
    (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) ∧
    ((μ.map X0).support ⊆ deltaNeighborhood M δ) ∧
    Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ ∧
    IsPSmooth p C m ∧
    (∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) ∧
    IsUniformWeightInit μ A_n B w0 ∧
    IsUniformPruneLaw μ r mask ∧
    IndepFun w0 mask μ ∧
    IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ

lemma isManifoldRegressionSetting_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L r_n n : ℕ} (p C c2 A_n B : ℝ) (r : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsManifoldRegressionSetting μ p C c2 A_n B r M δ X0 Y0 X Y w0 mask m =
      (IsProbabilityMeasure μ ∧
        Measurable X0 ∧ Measurable Y0 ∧
        (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
        iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
        (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) ∧
        ((μ.map X0).support ⊆ deltaNeighborhood M δ) ∧
        Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ ∧
        IsPSmooth p C m ∧
        (∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) ∧
        IsUniformWeightInit μ A_n B w0 ∧
        IsUniformPruneLaw μ r mask ∧
        IndepFun w0 mask μ ∧
        IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ) := rfl

lemma IsRegressionSetting.toManifold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    {M : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hsupp : (μ.map X0).support ⊆ deltaNeighborhood M δ) :
    IsManifoldRegressionSetting μ p C c2 A_n B r M δ X0 Y0 X Y w0 mask m := by
  rcases hreg with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hsupp, h9, h10, h11, h12, h13, h14, h15⟩

lemma exists_closedCube_of_isCompact {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hMc : IsCompact M) :
    ∃ R : ℝ, 1 ≤ R ∧ M ⊆ closedCube d R := by
  obtain ⟨r, hr⟩ := hMc.isBounded.subset_closedBall 0
  refine ⟨max r 1, le_max_right r 1, fun x hx ↦ ?_⟩
  rw [mem_closedCube_iff_abs_le]
  intro i
  have hnorm : ‖x‖ ≤ r := by simpa [dist_zero_right] using hr hx
  exact (PiLp.norm_apply_le x i).trans (hnorm.trans (le_max_left r 1))

lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma map_closedCube_eq_one_of_support_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0)
    {M : Set (EuclideanSpace ℝ (Fin d))} {R δ : ℝ}
    (hMR : M ⊆ closedCube d R) (hδ : δ ≤ 1)
    (hsupp : (μ.map X0).support ⊆ deltaNeighborhood M δ) :
    (μ.map X0) (closedCube d (R + 1)) = 1 := by
  have hprob : IsProbabilityMeasure (μ.map X0) :=
    isProbabilityMeasure_map_of_aemeasurable hX0.aemeasurable
  have hae_delta : ∀ᵐ x ∂(μ.map X0), x ∈ deltaNeighborhood M δ :=
    ae_mem_deltaNeighborhood_of_support_subset hsupp
  have hae_cube : ∀ᵐ x ∂(μ.map X0), x ∈ closedCube d (R + 1) := by
    filter_upwards [hae_delta] with x ⟨y, hyM, hxy⟩
    rw [mem_closedCube_iff_abs_le]
    intro i
    have hyi : |y i| ≤ R := (mem_closedCube_iff_abs_le.mp (hMR hyM)) i
    have hxi : |x i - y i| ≤ 1 := by
      have h1 : |x i - y i| = |(x - y) i| := rfl
      rw [h1]
      exact (PiLp.norm_apply_le (x - y) i).trans (hxy.trans hδ)
    have htri : |x i| ≤ |x i - y i| + |y i| := by
      simpa [sub_add_cancel] using abs_add_le (x i - y i) (y i)
    linarith
  have hcompl : (μ.map X0) (closedCube d (R + 1))ᶜ = 0 := ae_iff.mp hae_cube
  have hmeas : MeasurableSet (closedCube d (R + 1)) := measurableSet_closedCube d (R + 1)
  have huniv : (μ.map X0) (closedCube d (R + 1)) + (μ.map X0) (closedCube d (R + 1))ᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [hcompl, add_zero] at huniv
  exact huniv

lemma isManifoldRegressionSetting_toRegressionSetting {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d L r_n n : ℕ} {p C c2 A_n B R δ : ℝ} {r : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hman : IsManifoldRegressionSetting μ p C c2 A_n B r M δ X0 Y0 X Y w0 mask m)
    (hMR : M ⊆ closedCube d R) (hδ : δ ≤ 1) :
    IsRegressionSetting μ p C c2 (R + 1) A_n B r X0 Y0 X Y w0 mask m := by
  rcases hman with ⟨h1, h2, h3, h4, h5, h6, h7, hsupp, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    map_closedCube_eq_one_of_support_subset h2 hMR hδ hsupp, h9, h10, h11, h12, h13, h14, h15⟩

end ManifoldSetting

/-! ### Measure-Pushforward, Tail-Decay, and Step-7 Expectation Helpers -/

section MainProofHelpers

lemma one_le_log_of_three_le' {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) := (Real.exp_one_lt_three.le).trans (by exact_mod_cast hn)
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

lemma log_ge_of_nat_ge_ceil_exp' {a : ℝ} {n : ℕ}
    (hn : max 1 (Nat.ceil (Real.exp a)) ≤ n) : a ≤ Real.log (n : ℝ) := by
  have h2 : Real.exp a ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil (Real.exp a))).trans hn)
  have hlog := Real.log_le_log (Real.exp_pos a) h2
  rwa [Real.log_exp] at hlog

lemma exp_neg_sq_log_mul_pow_le (k : ℕ) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ a * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
      (k.factorial : ℝ) * Real.exp ((a + b + 1) ^ 2) * (n : ℝ) ^ (-b) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := Real.log (n : ℝ)
  have hu_nn : 0 ≤ u := Real.log_nonneg hn1
  have hu_pow : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
    have h1 := Real.pow_div_factorial_le_exp u hu_nn k
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀ hfac).mp h1 |>.trans_eq (mul_comm _ _)
  have ha_eq : (n : ℝ) ^ a = Real.exp (a * u) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hb_eq : (n : ℝ) ^ (-b) = Real.exp (-b * u) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hquad : u + a * u - u ^ 2 ≤ (a + b + 1) ^ 2 + (-b * u) := by
    nlinarith [sq_nonneg (u - (a + b + 1))]
  rw [ha_eq, hb_eq]
  calc u ^ k * Real.exp (a * u) * Real.exp (-u ^ 2)
      ≤ ((k.factorial : ℝ) * Real.exp u) * Real.exp (a * u) * Real.exp (-u ^ 2) := by
        gcongr
    _ = (k.factorial : ℝ) * Real.exp (u + a * u - u ^ 2) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_neg]
        ring
    _ ≤ (k.factorial : ℝ) * Real.exp ((a + b + 1) ^ 2 + (-b * u)) := by
        gcongr
    _ = (k.factorial : ℝ) * Real.exp ((a + b + 1) ^ 2) * Real.exp (-b * u) := by
        rw [Real.exp_add]; ring

private lemma measurable_pruneProj_prod {d L r_n : ℕ} :
    Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦ pruneProj z.2 z.1) := by
  refine (PiLp.continuous_toLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hm_act : Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦ isActiveIdx z.2 e) :=
    (measurable_of_countable (fun m : PruneMask L r_n ↦ isActiveIdx m e)).comp measurable_snd
  have hm_coord : Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦ z.1 e) :=
    (PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) e).measurable.comp measurable_fst
  have heq : (fun z : WeightVec d L r_n × PruneMask L r_n ↦
      if isActiveIdx z.2 e then z.1 e else 0) =
      (fun z : WeightVec d L r_n × PruneMask L r_n ↦
        if isActiveIdx z.2 e = true then z.1 e else 0) := by
    ext z; simp
  rw [heq]
  exact Measurable.ite (hm_act (.singleton true)) hm_coord measurable_const

lemma isUniformWeightInit_map_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d L r_n r : ℕ} {A B : ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    (hw0 : IsUniformWeightInit μ A B w0) (hmask : IsUniformPruneLaw μ r mask)
    (hind : IndepFun w0 mask μ) :
    let Φ : Ω → WeightVec d L r_n × PruneMask L r_n := fun ω ↦ (w0 ω, mask ω)
    let μ_wm := μ.map Φ
    IsUniformWeightInit μ_wm A B Prod.fst ∧
      IsUniformPruneLaw μ_wm r Prod.snd ∧
      IndepFun Prod.fst Prod.snd μ_wm := by
  intro Φ μ_wm
  have hΦ : Measurable Φ := hw0.1.prodMk hmask.1
  have hprob_wm : IsProbabilityMeasure μ_wm :=
    isProbabilityMeasure_map_of_aemeasurable hΦ.aemeasurable
  have hfst_map : μ_wm.map Prod.fst = μ.map w0 := by
    dsimp [μ_wm, Φ]; exact Measure.map_map measurable_fst hΦ
  have hsnd_map : μ_wm.map Prod.snd = μ.map mask := by
    dsimp [μ_wm, Φ]; exact Measure.map_map measurable_snd hΦ
  have hcoord_map : ∀ e : WeightIdx d L r_n,
      μ_wm.map (fun z : WeightVec d L r_n × PruneMask L r_n ↦ z.1 e) =
        μ.map (fun ω ↦ w0 ω e) := fun e ↦ by
    have hm_e : Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦ z.1 e) :=
      (PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) e).measurable.comp measurable_fst
    dsimp [μ_wm, Φ]
    exact Measure.map_map hm_e hΦ
  have hmask_map : ∀ l i,
      μ_wm.map (fun z : WeightVec d L r_n × PruneMask L r_n ↦ z.2 l i) =
        μ.map (fun ω ↦ mask ω l i) := fun l i ↦ by
    have hm_li : Measurable (fun m : PruneMask L r_n ↦ m l i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply l)
    dsimp [μ_wm, Φ]
    exact Measure.map_map (hm_li.comp measurable_snd) hΦ
  refine ⟨⟨measurable_fst, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨measurable_snd, ?_, ?_, ?_⟩, ?_⟩
  · have hsupp_m : MeasurableSet {w : WeightVec d L r_n | IsInInitSupport A B w} := by
      have heq : {w : WeightVec d L r_n | IsInInitSupport A B w} =
          (⋂ i : Fin r_n, {w | w (.outputW i) = 0}) ∩
          (⋂ i : Fin r_n, ⋂ j : Fin d, {w | w (.inputW i j) ∈ Set.Icc (-A) A}) ∩
          (⋂ i : Fin r_n, {w | w (.inputB i) ∈ Set.Icc (-A) A}) ∩
          (⋂ l : Fin (L - 1), ⋂ i : Fin r_n, ⋂ k : Fin r_n,
            {w | w (.hiddenW l i k) ∈ Set.Icc (-B) B}) ∩
          (⋂ l : Fin (L - 1), ⋂ i : Fin r_n, {w | w (.hiddenB l i) ∈ Set.Icc (-B) B}) := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isInInitSupport_def,
          isZeroOutputInit_def, and_assoc]
      rw [heq]
      have hm_e : ∀ e : WeightIdx d L r_n, Measurable (fun w : WeightVec d L r_n ↦ w e) :=
        fun e ↦ (PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) e).measurable
      exact ((((MeasurableSet.iInter fun i ↦ (hm_e (.outputW i)) (measurableSet_singleton 0)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          (hm_e (.inputW i j)) measurableSet_Icc)).inter
        (MeasurableSet.iInter fun i ↦ (hm_e (.inputB i)) measurableSet_Icc)).inter
        (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦
          (hm_e (.hiddenW l i k)) measurableSet_Icc)).inter
        (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦
          (hm_e (.hiddenB l i)) measurableSet_Icc)
    rw [ae_iff]
    have hpre : {z : WeightVec d L r_n × PruneMask L r_n | ¬ IsInInitSupport A B z.1} =
        Prod.fst ⁻¹' {w : WeightVec d L r_n | IsInInitSupport A B w}ᶜ := rfl
    rw [hpre, ← Measure.map_apply measurable_fst hsupp_m.compl, hfst_map,
      Measure.map_apply hw0.1 hsupp_m.compl]
    exact ae_iff.mp hw0.2.1
  · have hind0 := hw0.2.2.1
    have hm_e1 : ∀ e : WeightIdx d L r_n,
        Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦ z.1 e) := fun e ↦
      (PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) e).measurable.comp measurable_fst
    have hm_e0 : ∀ e : WeightIdx d L r_n,
        Measurable (fun ω ↦ w0 ω e) := fun e ↦
      (PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) e).measurable.comp hw0.1
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun e ↦ (hm_e0 e).aemeasurable)]
      at hind0
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun e ↦ (hm_e1 e).aemeasurable)]
    have hcomp : μ_wm.map (fun z (e : WeightIdx d L r_n) ↦ z.1 e) =
        μ.map (fun ω (e : WeightIdx d L r_n) ↦ w0 ω e) := by
      have hm_fn : Measurable (fun (z : WeightVec d L r_n × PruneMask L r_n)
          (e : WeightIdx d L r_n) ↦ z.1 e) :=
        measurable_pi_iff.mpr hm_e1
      dsimp [μ_wm, Φ]
      exact Measure.map_map hm_fn hΦ
    rw [hcomp, hind0]
    congr 1
    funext e
    exact (hcoord_map e).symm
  · intro i j; rw [hcoord_map]; exact hw0.2.2.2.1 i j
  · intro i; rw [hcoord_map]; exact hw0.2.2.2.2.1 i
  · intro l i k; rw [hcoord_map]; exact hw0.2.2.2.2.2.1 l i k
  · intro l i; rw [hcoord_map]; exact hw0.2.2.2.2.2.2 l i
  · have hpre_m : MeasurableSet {m : PruneMask L r_n | IsExactPruned m r} := by
      have heq : {m : PruneMask L r_n | IsExactPruned m r} =
          (fun m : PruneMask L r_n ↦ IsExactPruned m r) ⁻¹' {True} := by
        ext m; simp
      rw [heq]
      exact measurable_of_countable (fun m : PruneMask L r_n ↦ IsExactPruned m r)
        (measurableSet_singleton True)
    rw [ae_iff]
    have hpre : {z : WeightVec d L r_n × PruneMask L r_n | ¬ IsExactPruned z.2 r} =
        Prod.snd ⁻¹' {m : PruneMask L r_n | IsExactPruned m r}ᶜ := rfl
    rw [hpre, ← Measure.map_apply measurable_snd hpre_m.compl, hsnd_map,
      Measure.map_apply hmask.1 hpre_m.compl]
    exact ae_iff.mp hmask.2.1
  · have hind0 := hmask.2.2.1
    have hm_q1 : ∀ q : Fin (L - 1) × Fin r_n,
        Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦ z.2 q.1 q.2) := fun q ↦
      (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)
    have hm_q0 : ∀ q : Fin (L - 1) × Fin r_n,
        Measurable (fun ω ↦ mask ω q.1 q.2) := fun q ↦
      (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp hmask.1)
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ (hm_q0 q).aemeasurable)]
      at hind0
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ (hm_q1 q).aemeasurable)]
    have hcomp : μ_wm.map (fun z (q : Fin (L - 1) × Fin r_n) ↦ z.2 q.1 q.2) =
        μ.map (fun ω (q : Fin (L - 1) × Fin r_n) ↦ mask ω q.1 q.2) := by
      have hm_fn : Measurable (fun (z : WeightVec d L r_n × PruneMask L r_n)
          (q : Fin (L - 1) × Fin r_n) ↦ z.2 q.1 q.2) :=
        measurable_pi_iff.mpr hm_q1
      dsimp [μ_wm, Φ]
      exact Measure.map_map hm_fn hΦ
    rw [hcomp, hind0]
    congr 1
    funext q
    exact (hmask_map q.1 q.2).symm
  · intro l i; rw [hmask_map]; exact hmask.2.2.2 l i
  · rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
      show (fun z : WeightVec d L r_n × PruneMask L r_n ↦ (z.1, z.2)) = id from rfl,
      Measure.map_id, hfst_map, hsnd_map]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hw0.1.aemeasurable hmask.1.aemeasurable).mp hind

lemma integrable_sq_of_condExp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X0 : Ω → α} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ)
    {m : α → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) :
    Integrable (fun x ↦ m x ^ 2) (μ.map X0) := by
  have hmem2 : MemLp Y0 2 μ := (memLp_two_iff_integrable_sq hY0.aestronglyMeasurable).mpr hY0_sq
  have hce2 : MemLp (μ[Y0 | MeasurableSpace.comap X0 inferInstance]) 2 μ :=
    hmem2.condExp (by norm_num)
  have hce_sq : Integrable (fun ω ↦ (μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hce2.aestronglyMeasurable).mp hce2
  have hm_sq : Integrable (fun ω ↦ m (X0 ω) ^ 2) μ :=
    hce_sq.congr (by filter_upwards [hm_cond] with ω hω; rw [hω])
  exact (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable hX0.aemeasurable).mpr hm_sq

private lemma step7_goodEvent_excess_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d L r_n n : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hmap : ∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    (hm_meas : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω))
    (hw0 : Measurable w0) (hmask : Measurable mask)
    (hind_wsamp : IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ)
    {goodEvent₀ : Set (WeightVec d L r_n × PruneMask L r_n)}
    (hgood0_meas : MeasurableSet goodEvent₀)
    (g : WeightVec d L r_n × PruneMask L r_n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_meas : Measurable (fun p : (WeightVec d L r_n × PruneMask L r_n) ×
      EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2))
    {M_g err_w : ℝ}
    (hg_bd : ∀ z : WeightVec d L r_n × PruneMask L r_n, ∀ x : EuclideanSpace ℝ (Fin d),
      |g z x| ≤ M_g)
    (herr0 : ∀ z ∈ goodEvent₀,
      ∫ x, (g z x - m x) ^ 2 ∂(μ.map X0) ≤ err_w ^ 2) :
    let Φ : Ω → WeightVec d L r_n × PruneMask L r_n := fun ω ↦ (w0 ω, mask ω)
    let goodEvent : Set Ω := Φ ⁻¹' goodEvent₀
    (∀ i : Fin n, Integrable (fun ω ↦
      goodEvent.indicator (fun ω' ↦
        (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω) μ) ∧
      ∫ ω, goodEvent.indicator (fun ω' ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2)) ω ∂μ ≤ err_w ^ 2 := by
  intro Φ goodEvent
  have hΦ : Measurable Φ := hw0.prodMk hmask
  have hgood_meas : MeasurableSet goodEvent := hgood0_meas.preimage hΦ
  have hprob_wm : IsProbabilityMeasure (μ.map Φ) :=
    isProbabilityMeasure_map_of_aemeasurable hΦ.aemeasurable
  have hm_sq_map : Integrable (fun x ↦ m x ^ 2) (μ.map X0) :=
    integrable_sq_of_condExp hX0 hY0 hY0_sq hm_meas hm_cond
  have hterm_i : ∀ i : Fin n,
      Integrable (fun ω ↦ goodEvent.indicator (fun ω' ↦
        (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω) μ ∧
      ∫ ω, goodEvent.indicator (fun ω' ↦
        (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω ∂μ ≤ err_w ^ 2 := by
    intro i
    let Z_i : Ω → EuclideanSpace ℝ (Fin d) × ℝ := fun ω ↦ (X i ω, Y i ω)
    have hZi_meas : Measurable Z_i := (hX i).prodMk (hY i)
    have hind_i : IndepFun Φ Z_i μ :=
      hind_wsamp.comp measurable_id (measurable_pi_apply i)
    have hmap_prod : μ.map (fun ω ↦ (Φ ω, Z_i ω)) = (μ.map Φ).prod (μ.map Z_i) :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hΦ.aemeasurable hZi_meas.aemeasurable).mp hind_i
    let H : (WeightVec d L r_n × PruneMask L r_n) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
      fun p ↦ goodEvent₀.indicator (fun z ↦ (g z p.2.1 - p.2.2) ^ 2 - (m p.2.1 - p.2.2) ^ 2) p.1
    have hH_meas : Measurable H := by
      have hdiff_meas : Measurable (fun p : (WeightVec d L r_n × PruneMask L r_n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (g p.1 p.2.1 - p.2.2) ^ 2 - (m p.2.1 - p.2.2) ^ 2) :=
        ((hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
          (measurable_snd.comp measurable_snd)).pow_const 2 |>.sub
          (((hm_meas.comp (measurable_fst.comp measurable_snd)).sub
            (measurable_snd.comp measurable_snd)).pow_const 2)
      have heq : H = (Prod.fst ⁻¹' goodEvent₀).indicator
          (fun p : (WeightVec d L r_n × PruneMask L r_n) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            (g p.1 p.2.1 - p.2.2) ^ 2 - (m p.2.1 - p.2.2) ^ 2) := by
        ext p
        by_cases hp1 : p.1 ∈ goodEvent₀
        · have hp1' : p ∈ Prod.fst ⁻¹' goodEvent₀ := hp1
          simp only [H, hp1, hp1', indicator_of_mem]
        · have hp1' : p ∉ Prod.fst ⁻¹' goodEvent₀ := hp1
          simp only [H, hp1, hp1', not_false_eq_true, indicator_of_notMem]
      rw [heq]
      exact hdiff_meas.indicator (hgood0_meas.preimage measurable_fst)
    have hYi_sq : Integrable (fun ω ↦ Y i ω ^ 2) μ :=
      integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
    have hmXi_sq : Integrable (fun ω ↦ m (X i ω) ^ 2) μ := by
      have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ m p.1 ^ 2) (μ.map Z_i) := by
        rw [hmap i]
        have hfst0 : (μ.map (fun ω ↦ (X0 ω, Y0 ω))).fst = μ.map X0 :=
          Measure.fst_map_prodMk hX0 hY0
        have hm_fst : Integrable (fun x ↦ m x ^ 2) (μ.map (fun ω ↦ (X0 ω, Y0 ω))).fst := by
          rw [hfst0]; exact hm_sq_map
        exact (integrable_map_measure (hm_meas.pow_const 2).aestronglyMeasurable
          measurable_fst.aemeasurable).mp hm_fst
      exact (integrable_map_measure (hm_meas.pow_const 2).aestronglyMeasurable
        (hX i).aemeasurable).mp (by
          have hfst_i : (μ.map Z_i).fst = μ.map (X i) := Measure.fst_map_prodMk (hX i) (hY i)
          rw [← hfst_i]
          exact (integrable_map_measure (hm_meas.pow_const 2).aestronglyMeasurable
            measurable_fst.aemeasurable).mpr h1)
    have hH_int_prod : Integrable H ((μ.map Φ).prod (μ.map Z_i)) := by
      have hprob_Zi : IsProbabilityMeasure (μ.map Z_i) :=
        isProbabilityMeasure_map_of_aemeasurable hZi_meas.aemeasurable
      have hbd1 : Integrable (fun p : (WeightVec d L r_n × PruneMask L r_n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦ 2 * M_g ^ 2) ((μ.map Φ).prod (μ.map Z_i)) :=
        integrable_const _
      have hbd2 : Integrable (fun p : (WeightVec d L r_n × PruneMask L r_n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦ 4 * p.2.2 ^ 2) ((μ.map Φ).prod (μ.map Z_i)) := by
        have hY_map : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ 4 * q.2 ^ 2)
            (μ.map Z_i) :=
          (integrable_map_measure ((measurable_snd.pow_const 2).const_mul 4).aestronglyMeasurable
            hZi_meas.aemeasurable).mpr (hYi_sq.const_mul 4)
        exact hY_map.comp_snd (μ.map Φ)
      have hbd3 : Integrable (fun p : (WeightVec d L r_n × PruneMask L r_n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦ 2 * m p.2.1 ^ 2) ((μ.map Φ).prod (μ.map Z_i)) := by
        have hm_map : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * m q.1 ^ 2)
            (μ.map Z_i) :=
          (integrable_map_measure
            (((hm_meas.comp measurable_fst).pow_const 2).const_mul 2).aestronglyMeasurable
            hZi_meas.aemeasurable).mpr (hmXi_sq.const_mul 2)
        exact hm_map.comp_snd (μ.map Φ)
      refine (hbd1.add (hbd2.add hbd3)).mono' hH_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      have hga : (g p.1 p.2.1 - p.2.2) ^ 2 ≤ 2 * M_g ^ 2 + 2 * p.2.2 ^ 2 := by
        have h1 : g p.1 p.2.1 ^ 2 ≤ M_g ^ 2 := by
          rw [← sq_abs (g p.1 p.2.1)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd p.1 p.2.1) 2
        nlinarith [sq_nonneg (g p.1 p.2.1 + p.2.2)]
      have hma : (m p.2.1 - p.2.2) ^ 2 ≤ 2 * m p.2.1 ^ 2 + 2 * p.2.2 ^ 2 := by
        nlinarith [sq_nonneg (m p.2.1 + p.2.2)]
      dsimp only [Pi.add_apply]
      by_cases hp1 : p.1 ∈ goodEvent₀
      · simp only [H, hp1, indicator_of_mem]
        have hsub_abs : |(g p.1 p.2.1 - p.2.2) ^ 2 - (m p.2.1 - p.2.2) ^ 2| ≤
            (g p.1 p.2.1 - p.2.2) ^ 2 + (m p.2.1 - p.2.2) ^ 2 :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
        linarith
      · simp only [H, hp1, not_false_eq_true, indicator_of_notMem, abs_zero]
        positivity
    have hH_comp : (fun ω ↦ H (Φ ω, Z_i ω)) = fun ω ↦ goodEvent.indicator (fun ω' ↦
        (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω := by
      ext ω
      by_cases hω : ω ∈ goodEvent
      · have hω0 : Φ ω ∈ goodEvent₀ := hω
        simp [H, goodEvent, hω, hω0, Z_i]
      · have hω0 : Φ ω ∉ goodEvent₀ := hω
        simp [H, goodEvent, hω, hω0]
    have hint_i : Integrable (fun ω ↦ goodEvent.indicator (fun ω' ↦
        (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω) μ := by
      rw [← hH_comp]
      exact (integrable_map_measure hH_meas.aestronglyMeasurable
        (hΦ.prodMk hZi_meas).aemeasurable).mp (hmap_prod ▸ hH_int_prod)
    refine ⟨hint_i, ?_⟩
    have hfub : ∫ ω, goodEvent.indicator (fun ω' ↦
        (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω ∂μ =
        ∫ z, goodEvent₀.indicator (fun z' ↦
          ∫ q, ((g z' q.1 - q.2) ^ 2 - (m q.1 - q.2) ^ 2) ∂(μ.map Z_i)) z ∂(μ.map Φ) := by
      have h1 : ∫ ω, H (Φ ω, Z_i ω) ∂μ =
          ∫ z, (∫ q, H (z, q) ∂(μ.map Z_i)) ∂(μ.map Φ) := by
        rw [← integral_map (hΦ.prodMk hZi_meas).aemeasurable hH_meas.aestronglyMeasurable,
          hmap_prod, integral_prod H hH_int_prod]
      rw [← hH_comp, h1]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ goodEvent₀
      · have hHz : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ H (z, q)) =
            fun q ↦ (g z q.1 - q.2) ^ 2 - (m q.1 - q.2) ^ 2 := by
          ext q; simp [H, hz]
        simp only [hz, indicator_of_mem, hHz]
      · have hHz : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ H (z, q)) = fun _ ↦ 0 := by
          ext q; simp [H, hz]
        simp only [hz, not_false_eq_true, indicator_of_notMem, hHz, integral_zero]
    rw [hfub]
    have hconst_int : ∫ _ : WeightVec d L r_n × PruneMask L r_n, err_w ^ 2 ∂(μ.map Φ) =
      err_w ^ 2 := by
      simp [Measure.real_def, measure_univ]
    have hint_eq : ∀ z : WeightVec d L r_n × PruneMask L r_n,
        ∫ q, (g z q.1 - q.2) ^ 2 - (m q.1 - q.2) ^ 2 ∂(μ.map (fun ω ↦ (X0 ω, Y0 ω))) =
          ∫ x, (g z x - m x) ^ 2 ∂(μ.map X0) := fun z ↦ by
      let f_z : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
        fun q ↦ (g z q.1 - q.2) ^ 2 - (m q.1 - q.2) ^ 2
      have hf_z : Measurable f_z :=
        (((hg_meas.comp (measurable_const.prodMk measurable_fst)).sub measurable_snd).pow_const
          2).sub (((hm_meas.comp measurable_fst).sub measurable_snd).pow_const 2)
      change ∫ q, f_z q ∂(μ.map (fun ω ↦ (X0 ω, Y0 ω))) = _
      rw [integral_map (hX0.prodMk hY0).aemeasurable hf_z.aestronglyMeasurable]
      dsimp only [f_z]
      exact bayes_excess_eq_l2_sq hX0 hY0 hY0_sq hm_meas hm_cond (f := g z)
        (hg_meas.comp (measurable_const.prodMk measurable_id)) ⟨M_g, hg_bd z⟩
    rw [← hconst_int]
    refine integral_mono_of_nonneg ?_ (integrable_const _) (Eventually.of_forall fun z ↦ ?_)
    · refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ goodEvent₀
      · simp only [hz, indicator_of_mem]
        dsimp only [Z_i]
        rw [hmap i, hint_eq z]
        exact integral_nonneg fun x ↦ sq_nonneg _
      · simp only [hz, not_false_eq_true, indicator_of_notMem]
        exact le_rfl
    · by_cases hz : z ∈ goodEvent₀
      · simp only [hz, indicator_of_mem]
        dsimp only [Z_i]
        rw [hmap i, hint_eq z]
        exact herr0 z hz
      · simp only [hz, not_false_eq_true, indicator_of_notMem]
        exact sq_nonneg _
  refine ⟨fun i ↦ (hterm_i i).1, ?_⟩
  rcases n with _ | n
  · simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      indicator_zero, integral_zero]
    exact sq_nonneg _
  · have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsum_eq : (fun ω ↦ goodEvent.indicator (fun ω' ↦
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2)) ω) =
        fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          goodEvent.indicator (fun ω' ↦
            (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω := by
      ext ω
      by_cases hω : ω ∈ goodEvent <;> simp [hω]
    rw [hsum_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hterm_i i).1]
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ∫ ω, goodEvent.indicator (fun ω' ↦
            (g (Φ ω') (X i ω') - Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω ∂μ
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), err_w ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hterm_i i).2)
            (inv_nonneg.mpr hn_pos.le)
      _ = err_w ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']

lemma step7_goodEvent_excess_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d L r_n n : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hmap : ∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    (hm_meas : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω))
    (hw0 : Measurable w0) (hmask : Measurable mask)
    (hind_wsamp : IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ)
    {goodEvent₀ : Set (WeightVec d L r_n × PruneMask L r_n)}
    (hgood0_meas : MeasurableSet goodEvent₀)
    {wStar₀ : WeightVec d L r_n × PruneMask L r_n → Fin r_n → ℝ}
    (hwStar0_meas : Measurable wStar₀)
    {M_g err_w : ℝ}
    (hg_bd : ∀ z : WeightVec d L r_n × PruneMask L r_n, ∀ x : EuclideanSpace ℝ (Fin d),
      |evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x| ≤ M_g)
    (herr0 : ∀ z ∈ goodEvent₀,
      ∫ x, (evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x - m x) ^ 2
        ∂(μ.map X0) ≤ err_w ^ 2) :
    let Φ : Ω → WeightVec d L r_n × PruneMask L r_n := fun ω ↦ (w0 ω, mask ω)
    let goodEvent : Set Ω := Φ ⁻¹' goodEvent₀
    let outW : Ω → Fin r_n → ℝ := wStar₀ ∘ Φ
    (∀ i : Fin n, Integrable (fun ω ↦
      goodEvent.indicator (fun ω' ↦
        (evalNet (withOutputWeights (pruneProj (mask ω') (w0 ω')) (outW ω')) (X i ω') -
          Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2) ω) μ) ∧
      ∫ ω, goodEvent.indicator (fun ω' ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((evalNet (withOutputWeights (pruneProj (mask ω') (w0 ω')) (outW ω')) (X i ω') -
            Y i ω') ^ 2 - (m (X i ω') - Y i ω') ^ 2)) ω ∂μ ≤ err_w ^ 2 := by
  let g : WeightVec d L r_n × PruneMask L r_n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x ↦ evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x
  have hw_meas : Measurable (fun z : WeightVec d L r_n × PruneMask L r_n ↦
      withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) :=
    measurable_withOutputWeights.comp (measurable_pruneProj_prod.prodMk hwStar0_meas)
  have hg_meas : Measurable (fun p : (WeightVec d L r_n × PruneMask L r_n) ×
      EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) :=
    contDiff_evalNet.continuous.measurable.comp
      ((hw_meas.comp measurable_fst).prodMk measurable_snd)
  exact step7_goodEvent_excess_aux hX0 hY0 hY0_sq hX hY hmap hm_meas hm_cond hw0 hmask
    hind_wsamp hgood0_meas g hg_meas hg_bd herr0

lemma step7_badSample_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) (hn : 2 ≤ n) {β M_m : ℝ} (_hβ : 0 ≤ β)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m) :
    let E_c := (goodSampleEvent Y β)ᶜ
    Integrable (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X i ω) - Y i ω) ^ 2) *
        E_c.indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X i ω) - Y i ω) ^ 2) *
          E_c.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
        (2 * M_m ^ 2 * ((n : ℝ) * Real.exp (-c2 * β)) +
          (4 / c2) * Real.log (n : ℝ) * ((n : ℝ) * Real.exp (-c2 * β)) +
          (4 / c2) * (n : ℝ)⁻¹) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  intro E_c
  have hX0 := hreg.2.1
  have hY0 := hreg.2.2.1
  have hX := hreg.2.2.2.1
  have hY := hreg.2.2.2.2.1
  have hmap := hreg.2.2.2.2.2.2.1
  have hcube := hreg.2.2.2.2.2.2.2.1
  have hexp := hreg.2.2.2.2.2.2.2.2.1
  have hm_smooth := hreg.2.2.2.2.2.2.2.2.2.1
  have hm_meas : Measurable m := hm_smooth.measurable
  have hE : MeasurableSet (goodSampleEvent Y β) := measurableSet_goodSampleEvent hY β
  have hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  set t : ℝ := (2 / c2) * Real.log (n : ℝ)
  have ht_pos : 0 < t := mul_pos (div_pos two_pos hc2) hlog_pos
  have hterm_i : ∀ i : Fin n,
      Integrable (fun ω ↦ (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
      ∫ ω, (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
        (2 * M_m ^ 2 * ((n : ℝ) * Real.exp (-c2 * β)) +
          (4 / c2) * Real.log (n : ℝ) * ((n : ℝ) * Real.exp (-c2 * β)) +
          (4 / c2) * (n : ℝ)⁻¹) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
    intro i
    have hYi_sq : Integrable (fun ω ↦ Y i ω ^ 2) μ :=
      integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
    have hmXi_ae : ∀ᵐ ω ∂μ, |m (X i ω)| ≤ M_m := by
      have hae0 : ∀ᵐ x ∂(μ.map X0), x ∈ closedCube d α :=
        ae_mem_closedCube_of_map_eq_one hcube
      have hae_i : ∀ᵐ ω ∂μ, X i ω ∈ closedCube d α := by
        rw [ae_iff]
        have hpre_i : {ω | ¬ (X i ω ∈ closedCube d α)} = X i ⁻¹' (closedCube d α)ᶜ := rfl
        have hmap_x : μ.map (X i) = μ.map X0 := by
          have h1 : X i = Prod.fst ∘ fun ω ↦ (X i ω, Y i ω) := rfl
          have h0 : X0 = Prod.fst ∘ fun ω ↦ (X0 ω, Y0 ω) := rfl
          rw [h1, h0, ← Measure.map_map measurable_fst ((hX i).prodMk (hY i)),
            ← Measure.map_map measurable_fst (hX0.prodMk hY0), hmap i]
        rw [hpre_i, ← Measure.map_apply (hX i) (measurableSet_closedCube d α).compl, hmap_x]
        exact ae_iff.mp hae0
      filter_upwards [hae_i] with ω hω
      exact hm_bd (X i ω) hω
    have hsq_int : Integrable (fun ω ↦ (m (X i ω) - Y i ω) ^ 2) μ := by
      refine ((integrable_const (2 * M_m ^ 2)).add (hYi_sq.const_mul 2)).mono'
        (((hm_meas.comp (hX i)).sub (hY i)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hmXi_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
        rw [← sq_abs (m (X i ω))]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (m (X i ω) + Y i ω)]
    have hind_le_one : ∀ (S : Set Ω) (ω : Ω), S.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := fun S ω ↦ by
      by_cases h : ω ∈ S <;> simp [h]
    have hind_int : Integrable (fun ω ↦
        (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
      refine hsq_int.mono' ((((hm_meas.comp (hX i)).sub (hY i)).pow_const 2).mul
        (measurable_one.indicator hE.compl)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (hind_le_one E_c ω)
    refine ⟨hind_int, ?_⟩
    let T_i : Set Ω := {ω | t < Y i ω ^ 2}
    have hTi_meas : MeasurableSet T_i := measurableSet_lt measurable_const ((hY i).pow_const 2)
    have hbd_ae : ∀ᵐ ω ∂μ, (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        (2 * M_m ^ 2 + 2 * t) * E_c.indicator (fun _ ↦ (1 : ℝ)) ω +
          2 * (Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      filter_upwards [hmXi_ae] with ω hω
      have hm1 : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
        rw [← sq_abs (m (X i ω))]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      have hsq1 : (m (X i ω) - Y i ω) ^ 2 ≤ 2 * M_m ^ 2 + 2 * Y i ω ^ 2 := by
        nlinarith [sq_nonneg (m (X i ω) + Y i ω)]
      have hind_nn : 0 ≤ E_c.indicator (fun _ ↦ (1 : ℝ)) ω :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hY_tail : Y i ω ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ≤
          t * E_c.indicator (fun _ ↦ (1 : ℝ)) ω +
            Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω := by
        by_cases hy : t < Y i ω ^ 2
        · have hmem : ω ∈ T_i := hy
          simp only [hmem, indicator_of_mem, mul_one]
          have h1 : Y i ω ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y i ω ^ 2 :=
            mul_le_of_le_one_right (sq_nonneg _) (hind_le_one E_c ω)
          have h2 : 0 ≤ t * E_c.indicator (fun _ ↦ (1 : ℝ)) ω := mul_nonneg ht_pos.le hind_nn
          linarith
        · have hle : Y i ω ^ 2 ≤ t := not_lt.mp hy
          have h1 : Y i ω ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ≤
              t * E_c.indicator (fun _ ↦ (1 : ℝ)) ω :=
            mul_le_mul_of_nonneg_right hle hind_nn
          have h2 : 0 ≤ Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω :=
            mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          linarith
      calc (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω
          ≤ (2 * M_m ^ 2 + 2 * Y i ω ^ 2) * E_c.indicator (fun _ ↦ (1 : ℝ)) ω :=
            mul_le_mul_of_nonneg_right hsq1 hind_nn
        _ = 2 * M_m ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω +
              2 * (Y i ω ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω) := by ring
        _ ≤ 2 * M_m ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω +
              2 * (t * E_c.indicator (fun _ ↦ (1 : ℝ)) ω +
                Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω) := by gcongr
        _ = (2 * M_m ^ 2 + 2 * t) * E_c.indicator (fun _ ↦ (1 : ℝ)) ω +
              2 * (Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω) := by ring
    have hint_rhs1 : Integrable (fun ω ↦
        (2 * M_m ^ 2 + 2 * t) * E_c.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hE.compl).const_mul _
    have hint_rhs2 : Integrable (fun ω ↦
        2 * (Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω)) μ := by
      refine (hYi_sq.const_mul 2).mono'
        ((((hY i).pow_const 2).mul (measurable_one.indicator hTi_meas)).const_mul
          2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg zero_le_two, norm_mul,
        Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg _) (hind_le_one T_i ω)) zero_le_two
    have hmono := integral_mono_ae hind_int (hint_rhs1.add hint_rhs2) hbd_ae
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hint_rhs1 hint_rhs2] at hmono
    rw [integral_const_mul, integral_const_mul,
      MeasureTheory.integral_indicator hE.compl, setIntegral_const, smul_eq_mul, mul_one] at hmono
    have hEc_le := measureReal_compl_goodSampleEvent_le hreg hc2 β
    have htail_i : ∫ ω, Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
        (2 / c2) * (n : ℝ)⁻¹ * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
      rw [integral_sq_mul_indicator_sq_gt_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) t]
      have h1 := integral_sq_mul_indicator_sq_gt_le hY0 hc2 hexp t
      have hexp_t : Real.exp (-c2 * t / 2) = (n : ℝ)⁻¹ := by
        have harg : -c2 * t / 2 = -Real.log (n : ℝ) := by
          dsimp only [t]; field_simp [hc2.ne']
        rw [harg, Real.exp_neg, Real.exp_log hn_pos]
      rwa [hexp_t] at h1
    have hmul_ec : (2 * M_m ^ 2 + 2 * t) * μ.real E_c ≤
        (2 * M_m ^ 2 + 2 * t) *
          ((n : ℝ) * Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
      mul_le_mul_of_nonneg_left hEc_le (by positivity)
    calc ∫ ω, (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
        ≤ (2 * M_m ^ 2 + 2 * t) * μ.real E_c +
            2 * ∫ ω, Y i ω ^ 2 * T_i.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := hmono
      _ ≤ (2 * M_m ^ 2 + 2 * t) *
            ((n : ℝ) * Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
            2 * ((2 / c2) * (n : ℝ)⁻¹ * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
          add_le_add hmul_ec (mul_le_mul_of_nonneg_left htail_i zero_le_two)
      _ = _ := by dsimp only [t]; ring
  have hsum_eq : (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X i ω) - Y i ω) ^ 2) *
      E_c.indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hsum_eq]
  have hint_all : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω)) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hterm_i i).1).const_mul _
  refine ⟨hint_all, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hterm_i i).1]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, (m (X i ω) - Y i ω) ^ 2 * E_c.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
      ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
          (2 * M_m ^ 2 * ((n : ℝ) * Real.exp (-c2 * β)) +
            (4 / c2) * Real.log (n : ℝ) * ((n : ℝ) * Real.exp (-c2 * β)) +
            (4 / c2) * (n : ℝ)⁻¹) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hterm_i i).2)
          (inv_nonneg.mpr hn_pos.le)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

lemma riskTerm4_le_eight_mul_sq {Ω : Type*} {d n : ℕ}
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ} (hβ1 : 1 ≤ β)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hmn_bd : ∀ ω x, |mn ω x| ≤ β) (ω : Ω) :
    riskTerm4 Y X m β mn ω ≤ 8 * β ^ 2 := by
  rw [riskTerm4_def]
  by_cases hω : ω ∈ goodSampleEvent Y β
  · simp only [hω, indicator_of_mem, mul_one]
    rcases n with _ | n
    · simp only [CharP.cast_eq_zero, inv_zero, mul_zero, Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hterm : ∀ i : Fin (n + 1),
          (mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2 ≤ 4 * β ^ 2 := fun i ↦ by
        have hY_sq : Y i ω ^ 2 ≤ β ^ 2 := (hω i).trans (le_self_pow₀ hβ1 (by omega))
        have hY_abs : |Y i ω| ≤ β := by
          rw [← sq_abs (Y i ω)] at hY_sq
          exact le_of_sq_le_sq hY_sq (by linarith)
        have hdiff : |mn ω (X i ω) - Y i ω| ≤ 2 * β :=
          (abs_sub _ _).trans ((add_le_add (hmn_bd ω (X i ω)) hY_abs).trans_eq (by ring))
        have hsq1 : (mn ω (X i ω) - Y i ω) ^ 2 ≤ 4 * β ^ 2 := by
          rw [← sq_abs (mn ω (X i ω) - Y i ω)]
          exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring)
        linarith [sq_nonneg (m (X i ω) - Y i ω)]
      calc 2 * ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)
          ≤ 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), 4 * β ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
              (mul_nonneg zero_le_two (inv_nonneg.mpr hn_pos.le))
        _ = 8 * β ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']; ring
  · simp only [hω, not_false_eq_true, indicator_of_notMem, mul_zero]
    positivity

lemma finite_cube_l2_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β M_m : ℝ} (hβ : 0 ≤ β)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    ∫ ω, ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0) ∂μ ≤ 2 * β ^ 2 + 2 * M_m ^ 2 := by
  have hprob := hreg.1
  have hX0 := hreg.2.1
  have hcube := hreg.2.2.2.2.2.2.2.1
  have hm_smooth := hreg.2.2.2.2.2.2.2.2.2.1
  have hae_cube : ∀ᵐ x ∂(μ.map X0), x ∈ closedCube d α :=
    ae_mem_closedCube_of_map_eq_one hcube
  have hinner_bd : ∀ ω : Ω,
      ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0) ≤ 2 * β ^ 2 + 2 * M_m ^ 2 := fun ω ↦ by
    have hmn_x : Measurable (mn ω) := hmn_meas.comp (measurable_const.prodMk measurable_id)
    have hm_meas : Measurable m := hm_smooth.measurable
    have hsq_int : Integrable (fun x ↦ (mn ω x - m x) ^ 2) (μ.map X0) := by
      refine (integrable_const (2 * β ^ 2 + 2 * M_m ^ 2)).mono'
        ((hmn_x.sub hm_meas).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hae_cube] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
        rw [← sq_abs (mn ω x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
      have h2 : m x ^ 2 ≤ M_m ^ 2 := by
        rw [← sq_abs (m x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd x hx) 2
      nlinarith [sq_nonneg (mn ω x + m x)]
    have hconst_int : ∫ _ : EuclideanSpace ℝ (Fin d), (2 * β ^ 2 + 2 * M_m ^ 2) ∂(μ.map X0) =
        2 * β ^ 2 + 2 * M_m ^ 2 := by
      rw [integral_const, smul_eq_mul, Measure.real_def,
        Measure.map_apply hX0 MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ,
        ENNReal.toReal_one, one_mul]
    refine (integral_mono_ae hsq_int (integrable_const _) ?_).trans_eq hconst_int
    filter_upwards [hae_cube] with x hx
    have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (mn ω x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
    have h2 : m x ^ 2 ≤ M_m ^ 2 := by
      rw [← sq_abs (m x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd x hx) 2
    nlinarith [sq_nonneg (mn ω x + m x)]
  obtain ⟨hint_outer, _, _, _, _, _⟩ := integrable_riskTerms hreg hc2 hβ hmn_meas hmn_bd
  have hconst_outer : ∫ _ : Ω, (2 * β ^ 2 + 2 * M_m ^ 2) ∂μ = 2 * β ^ 2 + 2 * M_m ^ 2 := by
    simp [Measure.real_def, measure_univ]
  exact (integral_mono hint_outer (integrable_const _) hinner_bd).trans_eq hconst_outer

end MainProofHelpers

end Papers.arxiv_2608_25743

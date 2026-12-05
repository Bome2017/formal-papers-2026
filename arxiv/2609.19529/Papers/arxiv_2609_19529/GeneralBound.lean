/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.Defs

/-!
# General Upper Bound for the Leave-a-Window-Out Estimator (Theorem 1)

This module formalizes Section 3.4 and Section 6 of Nakul, Muthukumar, and Pananjady,
*Next-token functional estimation* (`arXiv:2609.19529v1`):

- `barberSwitchBound`: direct proof from stationarity and `β`-mixing (`betaMixingCoeff`) of the
  switching total-variation bound (Section 6, without external axioms).
- `theorem_mse_bound_of_bound` and `theorem_mse_bound` (`theorem:MSE_theorem`): mean-squared error
  upper bound
  `MSE(θ̂(τ), θ) ≤ 2 * (4 * ‖f‖_∞ * (β(τ) + τ / n) + r_f(τ, n)) ^ 2 + 2 * γ ^ 2 * B_f ^ 2 * s / n`
  for every `1 ≤ τ ≤ n - 1` (without requiring `τ ∣ n`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace Papers.arxiv_2609_19529

section Helpers

private lemma probTvDist_map_le {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (μ ν : Measure E₁) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : E₁ → E₂} (hφ : Measurable φ) :
    probTvDist (μ.map φ) (ν.map φ) ≤ probTvDist μ ν := by
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, measureReal_def, measureReal_def,
      Measure.map_apply hφ hB, Measure.map_apply hφ hB]
    exact abs_measureReal_sub_le_probTvDist μ ν (hφ hB)
  · simp [hB, probTvDist_nonneg]

private lemma map_prod_map_swap {E₁ E₂ F₁ F₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace F₁] [MeasurableSpace F₂]
    (μ₁ : Measure E₁) (μ₂ : Measure E₂) [SFinite μ₁] [SFinite μ₂]
    {g₁ : E₁ → F₁} {g₂ : E₂ → F₂} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    (μ₁.prod μ₂).map (fun p : E₁ × E₂ ↦ (g₂ p.2, g₁ p.1)) =
      (μ₂.map g₂).prod (μ₁.map g₁) := by
  have hcomp : (fun p : E₁ × E₂ ↦ (g₂ p.2, g₁ p.1)) = Prod.swap ∘ Prod.map g₁ g₂ := by
    ext p <;> rfl
  rw [hcomp, ← Measure.map_map measurable_swap (hg₁.prodMap hg₂),
    ← Measure.map_prod_map μ₁ μ₂ hg₁ hg₂, Measure.prod_swap]

private lemma measurable_lwoLocalEstimator {α : Type*} [MeasurableSpace α]
    {f : α → FiniteMeasure α → ℝ}
    (hf : ∀ m : ℕ, Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    (n τ : ℕ) (i : Fin n) :
    Measurable (lwoLocalEstimator n τ f i) := by
  let e : Fin (retainedSet n τ i).card ≃ retainedSet n τ i := (Finset.equivFin _).symm
  have heq : lwoLocalEstimator n τ f i =
      fun x : Fin n → α ↦
        (fun p : α × (Fin (retainedSet n τ i).card → α) ↦ f p.1 (empiricalCountingMeasure p.2))
          (x i, fun r ↦ x (e r).1) := by
    ext x
    rw [lwoLocalEstimator_def]
    dsimp only
    have hcomp : (fun r : Fin (retainedSet n τ i).card ↦ x (e r).1) =
        (fun k : retainedSet n τ i ↦ x k.1) ∘ e := rfl
    rw [hcomp, empiricalCountingMeasure_comp_equiv]
  rw [heq]
  exact (hf _).comp ((measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r).1))

lemma measurable_lwoEstimator {α : Type*} [MeasurableSpace α]
    {f : α → FiniteMeasure α → ℝ}
    (hf : ∀ m : ℕ, Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    (n τ : ℕ) :
    Measurable (lwoEstimator n τ f) := by
  have heq : lwoEstimator n τ f =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, lwoLocalEstimator n τ f i x := by
    ext x; exact lwoEstimator_def n τ f x
  rw [heq]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ measurable_lwoLocalEstimator hf n τ i)

end Helpers

/-! ### 1. Switched Trajectory Construction and Barber Switch Bound -/

section BarberSwitch

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Switched retained index set `ℐ̃_j` (Section 6, unnumbered switched-sequence display,
0-indexed):
for `0 < τ` and `j < n - τ`, this equals `retainedSet n τ ⟨n - j.1 - τ, _⟩`;
otherwise this equals the final `j` coordinates `{k ∈ Fin n | n - j ≤ k}`. -/
def switchedRetainedSet (n τ : ℕ) (j : Fin n) : Finset (Fin n) :=
  if h : 0 < τ ∧ j.1 < n - τ then retainedSet n τ ⟨n - j.1 - τ, by omega⟩
  else Finset.univ.filter fun k : Fin n ↦ n - j.1 ≤ k.1

/-- Empirical counting measure of the switched retained trajectory `X̃_{ℐ_j}` at `ω`. -/
def switchedRetainedCounting (X : ℕ → Ω → α) (n τ : ℕ) (j : Fin n) (ω : Ω) :
    FiniteMeasure α :=
  empiricalCountingMeasure (fun k : switchedRetainedSet n τ j ↦ X k.1 ω)

omit [MeasurableSpace Ω] in
lemma switchedRetainedCounting_lt {X : ℕ → Ω → α} {n τ : ℕ} {j : Fin n}
    (hτ : 1 ≤ τ) (hj : j.1 < n - τ) (ω : Ω) :
    switchedRetainedCounting X n τ j ω =
      empiricalCountingMeasure
        (fun k : retainedSet n τ ⟨n - j.1 - τ, by omega⟩ ↦ X k.1 ω) := by
  have hset : switchedRetainedSet n τ j = retainedSet n τ ⟨n - j.1 - τ, by omega⟩ := by
    dsimp only [switchedRetainedSet]; exact dite_eq_left ⟨hτ, hj⟩
  let e : retainedSet n τ ⟨n - j.1 - τ, by omega⟩ ≃ switchedRetainedSet n τ j :=
    { toFun := fun k ↦ ⟨k.1, Eq.mpr (congrArg (fun s ↦ k.1 ∈ s) hset) k.2⟩
      invFun := fun k ↦ ⟨k.1, Eq.mp (congrArg (fun s ↦ k.1 ∈ s) hset) k.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  dsimp only [switchedRetainedCounting]
  rw [← empiricalCountingMeasure_comp_equiv e]
  rfl

private lemma barberSwitchBound_lt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hM : ∀ x ν, |f x ν| ≤ M_f)
    (hτ1 : 1 ≤ τ) {j : Fin n} (hj : j.1 < n - τ) :
    |∫ ω, f (X j.1 ω) (empiricalCountingMeasure (fun k : retainedSet n τ j ↦ X k.1 ω)) ∂μ -
        ∫ ω, f (X n ω) (switchedRetainedCounting X n τ j ω) ∂μ| ≤
      4 * M_f * betaMixingCoeff μ X n τ := by
  let a : ℕ := j.1 + 1
  let b : ℕ := n - j.1 - τ
  have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha_le : a ≤ n + 1 - τ := by omega
  have hb1 : 1 ≤ b := by omega
  have hb_le : b ≤ n + 1 - τ := by omega
  let U : Ω → Fin a → α := fun ω i ↦ X i.1 ω
  let V : Ω → Fin b → α := fun ω v ↦ X (j.1 + τ + v.1) ω
  let U' : Ω → Fin a → α := fun ω i ↦ X (n - j.1 + i.1) ω
  let V' : Ω → Fin b → α := fun ω v ↦ X v.1 ω
  have hU_meas : Measurable U := measurable_pi_iff.mpr fun i : Fin a ↦ hX i.1 (by omega)
  have hV_meas : Measurable V := measurable_pi_iff.mpr fun v : Fin b ↦ hX _ (by omega)
  have hU'_meas : Measurable U' := measurable_pi_iff.mpr fun i : Fin a ↦ hX _ (by omega)
  have hV'_meas : Measurable V' := measurable_pi_iff.mpr fun v : Fin b ↦ hX v.1 (by omega)
  let μUV : Measure ((Fin a → α) × (Fin b → α)) := μ.map (fun ω ↦ (U ω, V ω))
  let μU'V' : Measure ((Fin a → α) × (Fin b → α)) := μ.map (fun ω ↦ (U' ω, V' ω))
  have : IsProbabilityMeasure μUV :=
    (Measure.isProbabilityMeasure_map_iff (hU_meas.prodMk hV_meas).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μU'V' :=
    (Measure.isProbabilityMeasure_map_iff (hU'_meas.prodMk hV'_meas).aemeasurable).mpr inferInstance
  have hU_law : μ.map U = TauCeti.Probability.prefixLaw μ X a := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  have hU'_law : μ.map U' = TauCeti.Probability.prefixLaw μ X a := by
    simpa [U', TauCeti.Probability.blockLaw_def] using hstat.blockLaw_add_eq_prefixLaw a (n - j.1)
  have hV_law : μ.map V = TauCeti.Probability.prefixLaw μ X b := by
    simpa [V, TauCeti.Probability.blockLaw_def] using hstat.blockLaw_add_eq_prefixLaw b (j.1 + τ)
  have hV'_law : μ.map V' = TauCeti.Probability.prefixLaw μ X b := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  have : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map U') :=
    (Measure.isProbabilityMeasure_map_iff hU'_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map V') :=
    (Measure.isProbabilityMeasure_map_iff hV'_meas.aemeasurable).mpr inferInstance
  have hprod_eq : (μ.map U).prod (μ.map V) = (μ.map U').prod (μ.map V') := by
    rw [hU_law, hU'_law, hV_law, hV'_law]
  let bBigL : ℕ := n + 2 - a - τ
  let jBigL : Ω → (Fin a → α) × (Fin bBigL → α) := fun ω ↦
    ((fun u : Fin a ↦ X u.1 ω), (fun v : Fin bBigL ↦ X (a + τ - 1 + v.1) ω))
  have hjBigL_meas : Measurable jBigL :=
    (measurable_pi_iff.mpr fun u : Fin a ↦ hX u.1 (by omega)).prodMk
      (measurable_pi_iff.mpr fun v : Fin bBigL ↦ hX _ (by omega))
  let projL : (Fin a → α) × (Fin bBigL → α) → (Fin a → α) × (Fin b → α) :=
    fun p ↦ (p.1, fun v : Fin b ↦ p.2 ⟨v.1, by omega⟩)
  have hprojL : Measurable projL := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun v : Fin b ↦ (measurable_pi_apply _).comp measurable_snd)
  have hmapL1 : (μ.map jBigL).map projL = μUV := by
    rw [Measure.map_map hprojL hjBigL_meas]
    congr 1; ext ω
    · rfl
    · simp only [projL, jBigL, V, Function.comp_apply, a]; congr 1; omega
  have hmapL2 : ((TauCeti.Probability.prefixLaw μ X a).prod
      (TauCeti.Probability.blockLaw μ X (fun v : Fin bBigL ↦ a + τ - 1 + v.1))).map projL =
      (μ.map U).prod (μ.map V) := by
    have hg : Measurable (fun w : Fin bBigL → α ↦ fun v : Fin b ↦ w ⟨v.1, by omega⟩) :=
      measurable_pi_iff.mpr fun v : Fin b ↦ measurable_pi_apply _
    rw [show projL = Prod.map id (fun w : Fin bBigL → α ↦ fun v : Fin b ↦ w ⟨v.1, by omega⟩)
          from rfl,
      ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id,
      TauCeti.Probability.blockLaw_def, Measure.map_map hg
        (measurable_pi_iff.mpr fun v : Fin bBigL ↦ hX _ (by omega)), hU_law]
    congr 2; ext ω v; dsimp [V]; congr 1; omega
  have htvL : probTvDist μUV ((μ.map U).prod (μ.map V)) ≤ betaMixingCoeff μ X n τ := by
    have h1 : IsProbabilityMeasure (μ.map jBigL) :=
      (Measure.isProbabilityMeasure_map_iff hjBigL_meas.aemeasurable).mpr inferInstance
    have h2 : IsProbabilityMeasure
        (TauCeti.Probability.blockLaw μ X (fun v : Fin bBigL ↦ a + τ - 1 + v.1)) := by
      rw [TauCeti.Probability.blockLaw_def]
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_iff.mpr fun v : Fin bBigL ↦ hX _ (by omega)).aemeasurable).mpr
        inferInstance
    have h3 : IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ X a) := by
      rw [← hU_law]; infer_instance
    rw [← hmapL1, ← hmapL2]
    refine (probTvDist_map_le _ _ hprojL).trans ?_
    have hbm := betaMixingAt_le_betaMixingCoeff μ X ha1 ha_le
    rwa [betaMixingAt_def] at hbm
  let bBigR : ℕ := n + 2 - b - τ
  let jBigR : Ω → (Fin b → α) × (Fin bBigR → α) := fun ω ↦
    ((fun u : Fin b ↦ X u.1 ω), (fun v : Fin bBigR ↦ X (b + τ - 1 + v.1) ω))
  have hjBigR_meas : Measurable jBigR :=
    (measurable_pi_iff.mpr fun u : Fin b ↦ hX u.1 (by omega)).prodMk
      (measurable_pi_iff.mpr fun v : Fin bBigR ↦ hX _ (by omega))
  let drop0 : (Fin bBigR → α) → (Fin a → α) := fun w i ↦ w ⟨i.1 + 1, by omega⟩
  have hdrop0 : Measurable drop0 := measurable_pi_iff.mpr fun i : Fin a ↦ measurable_pi_apply _
  let projR : (Fin b → α) × (Fin bBigR → α) → (Fin a → α) × (Fin b → α) :=
    fun p ↦ (drop0 p.2, id p.1)
  have hprojR : Measurable projR := (hdrop0.comp measurable_snd).prodMk measurable_fst
  have hmapR1 : (μ.map jBigR).map projR = μU'V' := by
    rw [Measure.map_map hprojR hjBigR_meas]
    congr 1; ext ω
    · simp only [projR, drop0, jBigR, U', Function.comp_apply, b]; congr 1; omega
    · rfl
  have hmapR2 : ((TauCeti.Probability.prefixLaw μ X b).prod
      (TauCeti.Probability.blockLaw μ X (fun v : Fin bBigR ↦ b + τ - 1 + v.1))).map projR =
      (μ.map U').prod (μ.map V') := by
    dsimp only [projR]
    rw [map_prod_map_swap _ _ measurable_id hdrop0, Measure.map_id, hV'_law,
      TauCeti.Probability.blockLaw_def, Measure.map_map hdrop0
        (measurable_pi_iff.mpr fun v : Fin bBigR ↦ hX _ (by omega))]
    congr 2; ext ω i; dsimp [drop0, U', b]; congr 1; omega
  have htvR : probTvDist ((μ.map U').prod (μ.map V')) μU'V' ≤ betaMixingCoeff μ X n τ := by
    have h1 : IsProbabilityMeasure (μ.map jBigR) :=
      (Measure.isProbabilityMeasure_map_iff hjBigR_meas.aemeasurable).mpr inferInstance
    have h2 : IsProbabilityMeasure
        (TauCeti.Probability.blockLaw μ X (fun v : Fin bBigR ↦ b + τ - 1 + v.1)) := by
      rw [TauCeti.Probability.blockLaw_def]
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_iff.mpr fun v : Fin bBigR ↦ hX _ (by omega)).aemeasurable).mpr
        inferInstance
    have h3 : IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ X b) := by
      rw [← hV'_law]; infer_instance
    rw [probTvDist_comm, ← hmapR1, ← hmapR2]
    refine (probTvDist_map_le _ _ hprojR).trans ?_
    have hbm := betaMixingAt_le_betaMixingCoeff μ X hb1 hb_le
    rwa [betaMixingAt_def] at hbm
  have htv_total : probTvDist μUV μU'V' ≤ 2 * betaMixingCoeff μ X n τ := by
    refine (probTvDist_triangle μUV ((μ.map U).prod (μ.map V)) μU'V').trans ?_
    rw [hprod_eq] at *
    linarith
  let Φ : (Fin a → α) × (Fin b → α) → ℝ := fun p ↦
    f (p.1 (Fin.last j.1))
      (empiricalCountingMeasure (Sum.elim (fun i : Fin j.1 ↦ p.1 i.castSucc) p.2))
  have hΦ_meas : Measurable Φ := by
    let eSum : Fin (j.1 + b) ≃ Fin j.1 ⊕ Fin b := finSumFinEquiv.symm
    have heq : Φ = fun p : (Fin a → α) × (Fin b → α) ↦
        (fun q : α × (Fin (j.1 + b) → α) ↦ f q.1 (empiricalCountingMeasure q.2))
          (p.1 (Fin.last j.1), (Sum.elim (fun i : Fin j.1 ↦ p.1 i.castSucc) p.2) ∘ eSum) := by
      ext p
      dsimp only [Φ]
      rw [empiricalCountingMeasure_comp_equiv eSum]
    rw [heq]
    refine (hf_meas (j.1 + b)).comp
      (((measurable_pi_apply (Fin.last j.1)).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun k : Fin (j.1 + b) ↦ ?_))
    rcases hk_eq : eSum k with i | v
    · simp only [Function.comp_apply, hk_eq, Sum.elim_inl]
      exact (measurable_pi_apply i.castSucc).comp measurable_fst
    · simp only [Function.comp_apply, hk_eq, Sum.elim_inr]
      exact (measurable_pi_apply v).comp measurable_snd
  have hΦ_bd : ∀ p, |Φ p| ≤ M_f := fun p ↦ hM _ _
  let eL : Fin j.1 ⊕ Fin b ≃ retainedSet n τ j :=
    { toFun := Sum.elim
        (fun i ↦ ⟨⟨i.1, by omega⟩, mem_retainedSet.mpr (Or.inl i.isLt)⟩)
        (fun v ↦ ⟨⟨j.1 + τ + v.1, by omega⟩, mem_retainedSet.mpr (Or.inr (by simp))⟩)
      invFun := fun k ↦
        if h : k.1.1 < j.1 then Sum.inl ⟨k.1.1, h⟩
        else Sum.inr ⟨k.1.1 - (j.1 + τ), by
          have hk := mem_retainedSet.mp k.2; have hklt := k.1.isLt; omega⟩
      left_inv := by
        rintro (i | v)
        · simp [i.isLt]
        · dsimp only [Sum.elim_inr]; split_ifs with h
          · omega
          · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      right_inv := fun k ↦ by
        by_cases h : k.1.1 < j.1
        · simp [h]
        · have hk := mem_retainedSet.mp k.2
          simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext; simp; omega }
  let j' : Fin n := ⟨n - j.1 - τ, by omega⟩
  let eR : Fin j.1 ⊕ Fin b ≃ retainedSet n τ j' :=
    { toFun := Sum.elim
        (fun i ↦ ⟨⟨n - j.1 + i.1, by omega⟩,
          mem_retainedSet.mpr (Or.inr (by simp [j']; omega))⟩)
        (fun v ↦ ⟨⟨v.1, by omega⟩, mem_retainedSet.mpr (Or.inl (by simp [j']; omega))⟩)
      invFun := fun k ↦
        if h : k.1.1 < b then Sum.inr ⟨k.1.1, h⟩
        else Sum.inl ⟨k.1.1 - (n - j.1), by
          have hk := mem_retainedSet.mp k.2; have hklt := k.1.isLt; simp only [j'] at hk; omega⟩
      left_inv := by
        rintro (i | v)
        · dsimp only [Sum.elim_inl]; split_ifs with h
          · omega
          · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        · simp [v.isLt]
      right_inv := fun k ↦ by
        by_cases h : k.1.1 < b
        · simp [h]
        · have hk := mem_retainedSet.mp k.2
          simp only [h, ↓reduceDIte, Sum.elim_inl]
          ext; simp; simp only [j', b] at hk h; omega }
  have hintL : ∫ p, Φ p ∂μUV =
      ∫ ω, f (X j.1 ω) (empiricalCountingMeasure (fun k : retainedSet n τ j ↦ X k.1 ω)) ∂μ := by
    rw [integral_map (hU_meas.prodMk hV_meas).aemeasurable hΦ_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Φ, U, V]
    have hsum : Sum.elim (fun i : Fin j.1 ↦ X i.castSucc.1 ω)
        (fun v : Fin b ↦ X (j.1 + τ + v.1) ω) =
        (fun k : retainedSet n τ j ↦ X k.1 ω) ∘ eL := by
      funext x; rcases x with i | v <;> rfl
    rw [hsum, empiricalCountingMeasure_comp_equiv]
    rfl
  have hintR : ∫ p, Φ p ∂μU'V' =
      ∫ ω, f (X n ω) (switchedRetainedCounting X n τ j ω) ∂μ := by
    rw [integral_map (hU'_meas.prodMk hV'_meas).aemeasurable hΦ_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Φ, U', V']
    rw [switchedRetainedCounting_lt hτ1 hj]
    have hsum : Sum.elim (fun i : Fin j.1 ↦ X (n - j.1 + i.castSucc.1) ω)
        (fun v : Fin b ↦ X v.1 ω) = (fun k : retainedSet n τ j' ↦ X k.1 ω) ∘ eR := by
      funext x; rcases x with i | v <;> rfl
    rw [hsum, empiricalCountingMeasure_comp_equiv]
    congr 1; congr 1; simp only [Fin.val_last]; omega
  rw [← hintL, ← hintR]
  refine (abs_integral_sub_integral_le_two_mul_probTvDist μUV μU'V' hΦ_meas hM_nn
    (ae_of_all _ hΦ_bd) (ae_of_all _ hΦ_bd)).trans ?_
  calc 2 * M_f * probTvDist μUV μU'V'
      ≤ 2 * M_f * (2 * betaMixingCoeff μ X n τ) :=
        mul_le_mul_of_nonneg_left htv_total (by positivity)
    _ = 4 * M_f * betaMixingCoeff μ X n τ := by ring

private lemma barberSwitchBound_ge {μ : Measure Ω}
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) {j : Fin n} (hj : n - τ ≤ j.1) :
    |∫ ω, f (X j.1 ω) (empiricalCountingMeasure (fun k : retainedSet n τ j ↦ X k.1 ω)) ∂μ -
        ∫ ω, f (X n ω) (switchedRetainedCounting X n τ j ω) ∂μ| ≤
      4 * M_f * betaMixingCoeff μ X n τ := by
  let B_L : Ω → Fin (j.1 + 1) → α := fun ω i ↦ X i.1 ω
  let B_R : Ω → Fin (j.1 + 1) → α := fun ω i ↦ X (n - j.1 + i.1) ω
  have hBL_meas : Measurable B_L :=
    measurable_pi_iff.mpr fun i : Fin (j.1 + 1) ↦ hX i.1 (by omega)
  have hBR_meas : Measurable B_R :=
    measurable_pi_iff.mpr fun i : Fin (j.1 + 1) ↦ hX _ (by omega)
  have hlaw : μ.map B_L = μ.map B_R := by
    have hL : μ.map B_L = TauCeti.Probability.prefixLaw μ X (j.1 + 1) := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hR : μ.map B_R = TauCeti.Probability.prefixLaw μ X (j.1 + 1) := by
      simpa [B_R, TauCeti.Probability.blockLaw_def] using
        hstat.blockLaw_add_eq_prefixLaw (j.1 + 1) (n - j.1)
    rw [hL, hR]
  let ψ : (Fin (j.1 + 1) → α) → ℝ := fun u ↦
    f (u (Fin.last j.1)) (empiricalCountingMeasure (fun i : Fin j.1 ↦ u i.castSucc))
  have hψ_meas : Measurable ψ := by
    let φ : (Fin (j.1 + 1) → α) → α × (Fin j.1 → α) :=
      fun u ↦ (u (Fin.last j.1), fun i : Fin j.1 ↦ u i.castSucc)
    have hψ_eq : ψ =
        (fun q : α × (Fin j.1 → α) ↦ f q.1 (empiricalCountingMeasure q.2)) ∘ φ := rfl
    rw [hψ_eq]
    exact (hf_meas j.1).comp ((measurable_pi_apply (Fin.last j.1)).prodMk
      (measurable_pi_iff.mpr fun i : Fin j.1 ↦ measurable_pi_apply i.castSucc))
  let eL : Fin j.1 ≃ retainedSet n τ j :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, mem_retainedSet.mpr (Or.inl i.isLt)⟩
      invFun := fun k ↦ ⟨k.1.1, by have := mem_retainedSet.mp k.2; have := k.1.isLt; omega⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun k ↦ by ext; rfl }
  have hj_not : ¬ (0 < τ ∧ j.1 < n - τ) := fun h ↦ absurd h.2 (not_lt.mpr hj)
  let eR : Fin j.1 ≃ switchedRetainedSet n τ j :=
    { toFun := fun i ↦ ⟨⟨n - j.1 + i.1, by omega⟩, by
        simp [switchedRetainedSet, hj_not]; omega⟩
      invFun := fun k ↦ ⟨k.1.1 - (n - j.1), by
        have hk := k.2; simp only [switchedRetainedSet, hj_not, ↓reduceDIte, Finset.mem_filter,
          Finset.mem_univ, true_and] at hk
        have := k.1.isLt; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun k ↦ by
        have hk := k.2; simp only [switchedRetainedSet, hj_not, ↓reduceDIte, Finset.mem_filter,
          Finset.mem_univ, true_and] at hk
        ext; simp; omega }
  have hL_eq : (fun ω ↦ f (X j.1 ω)
      (empiricalCountingMeasure (fun k : retainedSet n τ j ↦ X k.1 ω))) = ψ ∘ B_L := by
    ext ω; dsimp only [Function.comp_apply, ψ, B_L]
    rw [show (fun i : Fin j.1 ↦ X i.castSucc.1 ω) =
        (fun k : retainedSet n τ j ↦ X k.1 ω) ∘ eL from rfl,
      empiricalCountingMeasure_comp_equiv]
    rfl
  have hR_eq : (fun ω ↦ f (X n ω) (switchedRetainedCounting X n τ j ω)) = ψ ∘ B_R := by
    ext ω; dsimp only [Function.comp_apply, ψ, B_R, switchedRetainedCounting]
    rw [show (fun i : Fin j.1 ↦ X (n - j.1 + i.castSucc.1) ω) =
        (fun k : switchedRetainedSet n τ j ↦ X k.1 ω) ∘ eR from rfl,
      empiricalCountingMeasure_comp_equiv]
    congr 1; congr 1; simp
  have heq : ∫ ω, f (X j.1 ω) (empiricalCountingMeasure (fun k : retainedSet n τ j ↦ X k.1 ω)) ∂μ =
      ∫ ω, f (X n ω) (switchedRetainedCounting X n τ j ω) ∂μ := by
    rw [hL_eq, hR_eq]
    calc ∫ ω, ψ (B_L ω) ∂μ
        = ∫ u, ψ u ∂(μ.map B_L) :=
          (integral_map hBL_meas.aemeasurable hψ_meas.aestronglyMeasurable).symm
      _ = ∫ u, ψ u ∂(μ.map B_R) := by rw [hlaw]
      _ = ∫ ω, ψ (B_R ω) ∂μ :=
          integral_map hBR_meas.aemeasurable hψ_meas.aestronglyMeasurable
  rw [heq, sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hM_nn) (betaMixingCoeff_nonneg μ X n τ)

/-- Switching total-variation bound (Section 6, unnumbered switching display) proved directly
from stationarity and `betaMixingCoeff`. -/
theorem barberSwitchBound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hM : ∀ x ν, |f x ν| ≤ M_f)
    (hτ1 : 1 ≤ τ) (j : Fin n) :
    |∫ ω, f (X j.1 ω) (empiricalCountingMeasure (fun k : retainedSet n τ j ↦ X k.1 ω)) ∂μ -
        ∫ ω, f (X n ω) (switchedRetainedCounting X n τ j ω) ∂μ| ≤
      4 * M_f * betaMixingCoeff μ X n τ := by
  by_cases hj : j.1 < n - τ
  · exact barberSwitchBound_lt hstat hX hf_meas hM_nn hM hτ1 hj
  · exact barberSwitchBound_ge hstat hX hf_meas hM_nn (not_lt.mp hj)

end BarberSwitch

/-! ### 2. Bias Bound and Main MSE Upper Bound (Theorem 1) -/

section MainTheorem

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma integrable_lwoLocalEstimator {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM : ∀ x ν, |f x ν| ≤ M_f) (j : Fin n) :
    Integrable (fun ω ↦ lwoLocalEstimator n τ f j (trajPrefix X n ω)) μ := by
  have hm : Measurable (fun ω ↦ lwoLocalEstimator n τ f j (trajPrefix X n ω)) :=
    (measurable_lwoLocalEstimator hf_meas n τ j).comp (measurable_trajPrefix hX)
  exact (integrable_const M_f).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, lwoLocalEstimator_def]; exact hM _ _)

private lemma abs_integral_f_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) {g : Ω → ℝ} (hg_bd : ∀ ω, |g ω| ≤ M_f) :
    |∫ ω, g ω ∂μ| ≤ M_f := by
  calc |∫ ω, g ω ∂μ|
      = ‖∫ ω, g ω ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖g ω‖ ∂μ := norm_integral_le_integral_norm g
    _ ≤ ∫ _ : Ω, M_f ∂μ := by
        by_cases hint : Integrable (fun ω ↦ ‖g ω‖) μ
        · exact integral_mono hint (integrable_const M_f) fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hg_bd ω
        · rw [integral_undef hint]; exact integral_nonneg fun _ ↦ hM_nn
    _ = M_f := by simp

/-- Bias bound for the leave-a-window-out estimator for any `1 ≤ τ ≤ n - 1`
(without requiring `τ ∣ n`). -/
theorem lwoEstimator_bias_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hM : ∀ x ν, |f x ν| ≤ M_f)
    {r_f : ℝ} (hstab : HasDeletionStabilityAt μ X f n τ r_f) :
    |∫ ω, lwoEstimator n τ f (trajPrefix X n ω) ∂μ - nextTokenEstimand μ X n f| ≤
      4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hτ_le_n : τ ≤ n := by omega
  let θ := nextTokenEstimand μ X n f
  let loc : Fin n → Ω → ℝ := fun j ω ↦ lwoLocalEstimator n τ f j (trajPrefix X n ω)
  let sw : Fin n → Ω → ℝ := fun j ω ↦ f (X n ω) (switchedRetainedCounting X n τ j ω)
  have hloc_int : ∀ j, Integrable (loc j) μ := fun j ↦
    integrable_lwoLocalEstimator hX hf_meas hM j
  have hmean_eq : ∫ ω, lwoEstimator n τ f (trajPrefix X n ω) ∂μ =
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, loc j ω ∂μ := by
    have hfn : (fun ω ↦ lwoEstimator n τ f (trajPrefix X n ω)) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, loc j ω := by
      ext ω; exact lwoEstimator_def n τ f (trajPrefix X n ω)
    rw [hfn, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hloc_int j]
  have hθ_eq : θ = (n : ℝ)⁻¹ * ∑ _j : Fin n, θ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hnpos.ne', one_mul]
  change |∫ ω, lwoEstimator n τ f (trajPrefix X n ω) ∂μ - θ| ≤ _
  rw [hmean_eq, hθ_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  have htri1 : (n : ℝ)⁻¹ * |∑ j : Fin n, (∫ ω, loc j ω ∂μ - θ)| ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, loc j ω ∂μ - θ| :=
    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hsplit : ∀ j : Fin n, |∫ ω, loc j ω ∂μ - θ| ≤
      |∫ ω, loc j ω ∂μ - ∫ ω, sw j ω ∂μ| + |∫ ω, sw j ω ∂μ - θ| := fun j ↦
    abs_sub_le _ _ _
  have htri2 : (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, loc j ω ∂μ - θ| ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, loc j ω ∂μ - ∫ ω, sw j ω ∂μ| +
      (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, sw j ω ∂μ - θ| := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsplit j) (by positivity)
  have hswitch_sum : (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, loc j ω ∂μ - ∫ ω, sw j ω ∂μ| ≤
      4 * M_f * betaMixingCoeff μ X n τ := by
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, loc j ω ∂μ - ∫ ω, sw j ω ∂μ|
        ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (4 * M_f * betaMixingCoeff μ X n τ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          simpa [loc, sw, lwoLocalEstimator_def, trajPrefix_apply] using
            barberSwitchBound hstat hX hf_meas hM_nn hM hτ1 j
      _ = 4 * M_f * betaMixingCoeff μ X n τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hnpos.ne', one_mul]
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < n - τ
  let U : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < n - τ
  have hpart : ∑ j : Fin n, |∫ ω, sw j ω ∂μ - θ| =
      ∑ j ∈ T, |∫ ω, sw j ω ∂μ - θ| + ∑ j ∈ U, |∫ ω, sw j ω ∂μ - θ| := by
    simpa [T, U] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ j.1 < n - τ) (fun j : Fin n ↦ |∫ ω, sw j ω ∂μ - θ|)).symm
  let φ : Fin n → Fin n := fun j ↦ if h : j.1 < n - τ then ⟨n - j.1 - τ, by omega⟩ else j
  have hφ_inj : Set.InjOn φ T := by
    intro j₁ hj₁ j₂ hj₂ hφ_eq
    have h1 : j₁.1 < n - τ := (Finset.mem_filter.mp hj₁).2
    have h2 : j₂.1 < n - τ := (Finset.mem_filter.mp hj₂).2
    simp only [φ, dite_eq_left h1, dite_eq_left h2, Fin.ext_iff] at hφ_eq
    exact Fin.ext (by omega)
  have hT_bound : (n : ℝ)⁻¹ * ∑ j ∈ T, |∫ ω, sw j ω ∂μ - θ| ≤ r_f := by
    have heq_img : ∑ j ∈ T, |∫ ω, sw j ω ∂μ - θ| =
        ∑ j' ∈ T.image φ, |θ - ∫ ω, f (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ j' ↦ X k.1 ω)) ∂μ| := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j.1 < n - τ := (Finset.mem_filter.mp hj).2
      have hφj : φ j = ⟨n - j.1 - τ, by omega⟩ := by
        dsimp only [φ]; exact dite_eq_left hj_lt
      let e' : retainedSet n τ (φ j) ≃ retainedSet n τ ⟨n - j.1 - τ, by omega⟩ :=
        { toFun := fun k ↦ ⟨k.1, Eq.mp (congrArg (fun idx ↦ k.1 ∈ retainedSet n τ idx) hφj) k.2⟩
          invFun := fun k ↦ ⟨k.1, Eq.mpr (congrArg (fun idx ↦ k.1 ∈ retainedSet n τ idx) hφj) k.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hsw : sw j = fun ω ↦
          f (X n ω) (empiricalCountingMeasure (fun k : retainedSet n τ (φ j) ↦ X k.1 ω)) := by
        ext ω
        dsimp only [sw]
        rw [switchedRetainedCounting_lt hτ1 hj_lt ω,
          ← empiricalCountingMeasure_comp_equiv e']
        rfl
      rw [hsw, abs_sub_comm]
    calc (n : ℝ)⁻¹ * ∑ j ∈ T, |∫ ω, sw j ω ∂μ - θ|
        = (n : ℝ)⁻¹ * ∑ j' ∈ T.image φ,
            |θ - ∫ ω, f (X n ω)
              (empiricalCountingMeasure (fun k : retainedSet n τ j' ↦ X k.1 ω)) ∂μ| := by
          rw [heq_img]
      _ ≤ (n : ℝ)⁻¹ * ∑ j' : Fin n,
            |θ - ∫ ω, f (X n ω)
              (empiricalCountingMeasure (fun k : retainedSet n τ j' ↦ X k.1 ω)) ∂μ| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ ≤ r_f := by simpa [θ, nextTokenEstimand_def] using (hasDeletionStabilityAt_iff.mp hstab).2
  have hU_card : U.card ≤ τ := by
    let g : Fin n → ℕ := fun j ↦ j.1 - (n - τ)
    have hinj : Set.InjOn g U := by
      intro j₁ hj₁ j₂ hj₂ hg
      have h1 : n - τ ≤ j₁.1 := not_lt.mp (Finset.mem_filter.mp hj₁).2
      have h2 : n - τ ≤ j₂.1 := not_lt.mp (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by dsimp [g] at hg; omega)
    have himg : U.image g ⊆ Finset.range τ := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hnot : n - τ ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      have hjlt : j.1 < n := j.isLt
      exact Finset.mem_range.mpr (by dsimp [g]; omega)
    calc U.card
        = (U.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range τ).card := Finset.card_le_card himg
      _ = τ := Finset.card_range τ
  have hU_bound : (n : ℝ)⁻¹ * ∑ j ∈ U, |∫ ω, sw j ω ∂μ - θ| ≤ 4 * M_f * ((τ : ℝ) / n) := by
    have hterm : ∀ j : Fin n, |∫ ω, sw j ω ∂μ - θ| ≤ 2 * M_f := fun j ↦ by
      have h1 : |∫ ω, sw j ω ∂μ| ≤ M_f := abs_integral_f_le hM_nn fun ω ↦ hM _ _
      have h2 : |θ| ≤ M_f := by
        dsimp only [θ]; rw [nextTokenEstimand_def]
        exact abs_integral_f_le hM_nn fun ω ↦ hM _ _
      exact (abs_sub _ _).trans (by linarith)
    calc (n : ℝ)⁻¹ * ∑ j ∈ U, |∫ ω, sw j ω ∂μ - θ|
        ≤ (n : ℝ)⁻¹ * ∑ _j ∈ U, (2 * M_f) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
      _ = (n : ℝ)⁻¹ * ((U.card : ℝ) * (2 * M_f)) := by simp
      _ ≤ (n : ℝ)⁻¹ * ((τ : ℝ) * (2 * M_f)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU_card) (by positivity)) (by positivity)
      _ = 2 * M_f * ((τ : ℝ) / n) := by ring
      _ ≤ 4 * M_f * ((τ : ℝ) / n) := by
          have hpos : 0 ≤ M_f * ((τ : ℝ) / n) := by positivity
          linarith
  have htail : (n : ℝ)⁻¹ * ∑ j : Fin n, |∫ ω, sw j ω ∂μ - θ| ≤ r_f + 4 * M_f * ((τ : ℝ) / n) := by
    rw [hpart, mul_add]
    exact add_le_add hT_bound hU_bound
  linarith

/-- Per-`(n, τ)` MSE bound for `lwoEstimator` with explicit uniform bound `M_f` on `f`. -/
theorem theorem_mse_bound_of_bound_at {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hM : ∀ x ν, |f x ν| ≤ M_f)
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s)
    {r_f : ℝ} (hstab : HasDeletionStabilityAt μ X f n τ r_f)
    {B_f : ℝ} (hbd : HasBoundedDifferences (lwoEstimator n τ f) (fun _ ↦ B_f / n)) :
    estimatorMSE μ (fun ω ↦ lwoEstimator n τ f (trajPrefix X n ω))
        (nextTokenEstimand μ X n f) ≤
      2 * (4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f) ^ 2 +
        2 * γ ^ 2 * B_f ^ 2 * (s : ℝ) / n := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  let θ := nextTokenEstimand μ X n f
  let Est : Ω → ℝ := fun ω ↦ lwoEstimator n τ f (trajPrefix X n ω)
  let mEst : ℝ := ∫ ω, Est ω ∂μ
  have hEst_map : Est = (lwoEstimator n τ f) ∘ (trajPrefix X n) := rfl
  have hpref : Measurable (trajPrefix X n) := measurable_trajPrefix hX
  have hlwo_meas : Measurable (lwoEstimator n τ f) := measurable_lwoEstimator hf_meas n τ
  have hEst_meas : Measurable Est := hlwo_meas.comp hpref
  have hEst_bd : ∀ ω, |Est ω| ≤ M_f := fun ω ↦ by
    dsimp only [Est]
    rw [lwoEstimator_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, lwoLocalEstimator n τ f i (trajPrefix X n ω)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |lwoLocalEstimator n τ f i (trajPrefix X n ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M_f := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [lwoLocalEstimator_def]; exact hM _ _
      _ = M_f := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hnpos.ne', one_mul]
  have hEst_int : Integrable (fun ω ↦ (Est ω - θ) ^ 2) μ := by
    have hmeas : Measurable (fun ω ↦ (Est ω - θ) ^ 2) := (hEst_meas.sub_const θ).pow_const 2
    exact (integrable_const ((M_f + |θ|) ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs (Est ω - θ)]
        exact sq_le_sq' (by linarith [abs_nonneg (Est ω - θ), abs_nonneg θ, hEst_bd ω])
          ((abs_sub _ _).trans (add_le_add (hEst_bd ω) le_rfl)))
  have hvar_int : Integrable (fun ω ↦ (Est ω - mEst) ^ 2) μ := by
    have hmeas : Measurable (fun ω ↦ (Est ω - mEst) ^ 2) := (hEst_meas.sub_const mEst).pow_const 2
    exact (integrable_const ((M_f + |mEst|) ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs (Est ω - mEst)]
        exact sq_le_sq' (by linarith [abs_nonneg (Est ω - mEst), abs_nonneg mEst, hEst_bd ω])
          ((abs_sub _ _).trans (add_le_add (hEst_bd ω) le_rfl)))
  have hmse_split : estimatorMSE μ Est θ ≤
      2 * (mEst - θ) ^ 2 + 2 * ∫ ω, (Est ω - mEst) ^ 2 ∂μ := by
    rw [estimatorMSE_def]
    calc ∫ ω, (Est ω - θ) ^ 2 ∂μ
        ≤ ∫ ω, (2 * (Est ω - mEst) ^ 2 + 2 * (mEst - θ) ^ 2) ∂μ := by
          refine integral_mono hEst_int
            ((hvar_int.const_mul 2).add (integrable_const _)) fun ω ↦ ?_
          nlinarith [sq_nonneg (Est ω - 2 * mEst + θ)]
      _ = 2 * ∫ ω, (Est ω - mEst) ^ 2 ∂μ + 2 * (mEst - θ) ^ 2 := by
          rw [integral_add (hvar_int.const_mul 2) (integrable_const _), integral_const_mul]
          simp
      _ = 2 * (mEst - θ) ^ 2 + 2 * ∫ ω, (Est ω - mEst) ^ 2 ∂μ := by ring
  have hbias_le : |mEst - θ| ≤ 4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f :=
    lwoEstimator_bias_le hstat hX hτ1 hτn hf_meas hM_nn hM hstab
  have hbias_sq : (mEst - θ) ^ 2 ≤
      (4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f) ^ 2 := by
    rw [← sq_abs (mEst - θ)]
    exact sq_le_sq'
      (by linarith [abs_nonneg (mEst - θ), betaMixingCoeff_nonneg μ X n τ,
        (hasDeletionStabilityAt_iff.mp hstab).1]) hbias_le
  have hpm : IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ X n) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i : Fin n ↦ hX i.1 i.isLt.le).aemeasurable).mpr inferInstance
  have hmEst_law : mEst = ∫ x, lwoEstimator n τ f x ∂(TauCeti.Probability.prefixLaw μ X n) := by
    dsimp only [mEst, Est]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hpref_eq : trajPrefix X n = fun ω i ↦ X i.1 ω := by
      ext ω i; exact trajPrefix_apply X n ω i
    rw [← hpref_eq]
    exact (integral_map hpref.aemeasurable hlwo_meas.aestronglyMeasurable).symm
  have hvar_law : ∫ ω, (Est ω - mEst) ^ 2 ∂μ =
      Var[lwoEstimator n τ f; TauCeti.Probability.prefixLaw μ X n] := by
    rw [variance_eq_integral hlwo_meas.aemeasurable]
    change _ = ∫ x, (lwoEstimator n τ f x -
      ∫ y, lwoEstimator n τ f y ∂(TauCeti.Probability.prefixLaw μ X n)) ^ 2
        ∂(TauCeti.Probability.prefixLaw μ X n)
    rw [← hmEst_law, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hpref_eq : trajPrefix X n = fun ω i ↦ X i.1 ω := by
      ext ω i; exact trajPrefix_apply X n ω i
    rw [← hpref_eq]
    exact (integral_map (f := fun x ↦ (lwoEstimator n τ f x - mEst) ^ 2)
      hpref.aemeasurable ((hlwo_meas.sub_const mEst).pow_const 2).aestronglyMeasurable).symm
  have hvar_le : ∫ ω, (Est ω - mEst) ^ 2 ∂μ ≤ γ ^ 2 * B_f ^ 2 * (s : ℝ) / n := by
    rw [hvar_law]
    rw [isMartonizableProcess_def] at hmart
    exact variance_le_of_isUniformBlockMartonizable hn0 hmart hlwo_meas hbd
  calc estimatorMSE μ Est θ
      ≤ 2 * (mEst - θ) ^ 2 + 2 * ∫ ω, (Est ω - mEst) ^ 2 ∂μ := hmse_split
    _ ≤ 2 * (4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f) ^ 2 +
          2 * (γ ^ 2 * B_f ^ 2 * (s : ℝ) / n) :=
        add_le_add (mul_le_mul_of_nonneg_left hbias_sq (by norm_num))
          (mul_le_mul_of_nonneg_left hvar_le (by norm_num))
    _ = 2 * (4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f) ^ 2 +
          2 * γ ^ 2 * B_f ^ 2 * (s : ℝ) / n := by ring

/-- Per-`(n, τ)` MSE bound stated with the uniform sup norm `functionalSupNorm f`. -/
theorem theorem_mse_bound_at {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    (hbdd : BddAbove (Set.range fun p : α × FiniteMeasure α ↦ |f p.1 p.2|))
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s)
    {r_f : ℝ} (hstab : HasDeletionStabilityAt μ X f n τ r_f)
    {B_f : ℝ} (hbd : HasBoundedDifferences (lwoEstimator n τ f) (fun _ ↦ B_f / n)) :
    estimatorMSE μ (fun ω ↦ lwoEstimator n τ f (trajPrefix X n ω))
        (nextTokenEstimand μ X n f) ≤
      2 * (4 * functionalSupNorm f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f) ^ 2 +
        2 * γ ^ 2 * B_f ^ 2 * (s : ℝ) / n :=
  theorem_mse_bound_of_bound_at hstat hX hτ1 hτn hf_meas
    (functionalSupNorm_nonneg f) (fun x ν ↦ abs_le_functionalSupNorm hbdd x ν)
    hmart hstab hbd

/-- Theorem 1 (`theorem:MSE_theorem`) with explicit uniform bound `M_f` on `f`. -/
theorem theorem_mse_bound_of_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hM : ∀ x ν, |f x ν| ≤ M_f)
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s)
    {r_f : ℕ → ℕ → ℝ} (hstab : HasDeletionStability μ X f r_f)
    {B_f : ℝ} (hbd : HasEstimatorBoundedDiff f B_f) :
    estimatorMSE μ (fun ω ↦ lwoEstimator n τ f (trajPrefix X n ω))
        (nextTokenEstimand μ X n f) ≤
      2 * (4 * M_f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f τ n) ^ 2 +
        2 * γ ^ 2 * B_f ^ 2 * (s : ℝ) / n :=
  theorem_mse_bound_of_bound_at hstat hX hτ1 hτn hf_meas hM_nn hM
    hmart (hstab.at hτ1 hτn) (hbd.at hτ1 hτn)

/-- Theorem 1 (`theorem:MSE_theorem`): general MSE upper bound for the leave-a-window-out
estimator under stationarity, `β`-mixing (`betaMixingCoeff`), `(γ, s)`-Martonizability
(`IsMartonizableProcess`), out-of-sample deletion stability (`HasDeletionStability`), and uniform
bounded differences (`HasEstimatorBoundedDiff`). Holds for all `1 ≤ τ ≤ n - 1` without
requiring `τ ∣ n`. -/
theorem theorem_mse_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hstat : IsStationaryProcess X μ)
    {n τ : ℕ} (hX : ∀ k ≤ n, Measurable (X k))
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1)
    {f : α → FiniteMeasure α → ℝ}
    (hf_meas : ∀ m : ℕ,
      Measurable (fun p : α × (Fin m → α) ↦ f p.1 (empiricalCountingMeasure p.2)))
    (hbdd : BddAbove (Set.range fun p : α × FiniteMeasure α ↦ |f p.1 p.2|))
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ X n γ s)
    {r_f : ℕ → ℕ → ℝ} (hstab : HasDeletionStability μ X f r_f)
    {B_f : ℝ} (hbd : HasEstimatorBoundedDiff f B_f) :
    estimatorMSE μ (fun ω ↦ lwoEstimator n τ f (trajPrefix X n ω))
        (nextTokenEstimand μ X n f) ≤
      2 * (4 * functionalSupNorm f * (betaMixingCoeff μ X n τ + (τ : ℝ) / n) + r_f τ n) ^ 2 +
        2 * γ ^ 2 * B_f ^ 2 * (s : ℝ) / n :=
  theorem_mse_bound_at hstat hX hτ1 hτn hf_meas hbdd hmart (hstab.at hτ1 hτn) (hbd.at hτ1 hτn)

end MainTheorem

end Papers.arxiv_2609_19529

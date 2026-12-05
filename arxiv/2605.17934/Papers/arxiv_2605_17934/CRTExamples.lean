module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17934.CRT

/-!
# CRT Counterexample and Joint Non-Vacuity Witnesses (Section 4.2.3)

This module formalizes the singleton-extraction counterexample and intended-domain joint
non-vacuity witnesses accompanying `Papers.arxiv_2605_17934.CRT` for Section 4.2.3
(`\label{sec:crt}`, `examples.tex:181-231`) of Shen and Yu, *Conditional Predictive Inference for
General Structured Data with Group Symmetries* (`arXiv:2605.17934v1`), under standard Lean axioms.

## Main declarations

* `exists_crtIndiv_singleton_counterexample`: finite i.i.d.-cluster counterexample showing why
  extracting a single target individual from a size-2 cluster in `crtIndivObj`
  (`examples.tex:206`) breaks between-cluster exchangeability and violates the Corollary 3.1 bound
  (`69/200 > 43/125`).
* `exists_crtIndiv_joint_witness`: joint non-vacuity witness for
  `crtIndiv_near_conditional_coverage` on random heterogeneous cluster sizes `{1, 2}`,
  non-constant covariates, quadratic regularization, non-constant thresholds, and non-constant
  weighting function.
* `exists_crtCluster_joint_witness`: joint non-vacuity witness for
  `crtCluster_near_conditional_coverage_of_hierarchical` where `IsBetweenClusterExchangeable P`
  holds while `IsWithinClusterExchangeable P` strictly fails.

## Source correspondence

* Section 4.2.3 (`examples.tex:204-231`): counterexample to the singleton-
  extracted individual objective `crtIndivObj` (`examples.tex:206`) and non-degenerate witnesses
  for both `crtIndiv_near_conditional_coverage` and
  `crtCluster_near_conditional_coverage_of_hierarchical`.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

private theorem measurableSet_singleton_hier_crt {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    [MeasurableSingletonClass Z₀] (z : HierarchicalData K Z₀) : MeasurableSet {z} := by
  rw [show {z} = ⋂ i : Fin K, (fun w : HierarchicalData K Z₀ ↦ w i) ⁻¹' {z i} by
    ext w; simp [funext_iff]]
  refine MeasurableSet.iInter fun i ↦ (measurable_pi_apply i)
    (MeasurableSpace.measurableSet_iInf.mpr fun m ↦ MeasurableSpace.map_def.mpr ?_)
  by_cases hm : m = (z i).1
  · subst hm
    exact (show Sigma.mk (z i).1 ⁻¹' ({z i} : Set (ClusterData Z₀)) = {(z i).2} by
      ext v; simp [Sigma.ext_iff]) ▸ measurableSet_singleton _
  · exact (show Sigma.mk m ⁻¹' ({z i} : Set (ClusterData Z₀)) = ∅ by
      ext v; simp [Sigma.ext_iff, hm]) ▸ MeasurableSet.empty

private theorem sum_measure_eval_crt {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem integral_finset_sum_dirac_crt {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤) (x : ι → α)
    (φ : α → ℝ) :
    ∫ z, φ z ∂(∑ i ∈ s, w i • Measure.dirac (x i)) = ∑ i ∈ s, (w i).toReal * φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_fin : w a ≠ ⊤ := hw a (Finset.mem_insert_self a s)
    have hs_fin : ∀ i ∈ s, w i ≠ ⊤ := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hint_a : Integrable φ (w a • Measure.dirac (x a)) :=
      (integrable_dirac (by simp)).smul_measure ha_fin
    have hint_s : Integrable φ (∑ i ∈ s, w i • Measure.dirac (x i)) :=
      Finset.sum_induction (fun i ↦ w i • Measure.dirac (x i)) (fun μ ↦ Integrable φ μ)
        (fun _ _ h₁ h₂ ↦ h₁.add_measure h₂) integrable_zero_measure fun i hi ↦
        (integrable_dirac (by simp)).smul_measure (hs_fin i hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hint_a hint_s,
      integral_smul_measure, integral_dirac, smul_eq_mul, ih hs_fin]

private theorem quad_crt_opt_of_multipliers {s₀ s₁ s₂ t₀ lam₀ lam₁ lam₂ : ℝ}
    (h₀ : lam₀ ∈ Set.Icc (-(1 / 5 : ℝ)) (1 - 1 / 5))
    (h₁ : lam₁ ∈ Set.Icc (-(1 / 5 : ℝ)) (1 - 1 / 5))
    (h₂ : lam₂ ∈ Set.Icc (-(1 / 5 : ℝ)) (1 - 1 / 5))
    (heq₀ : lam₀ * (s₀ - t₀) = pinballLoss (1 / 5) t₀ s₀)
    (heq₁ : lam₁ * (s₁ - t₀) = pinballLoss (1 / 5) t₀ s₁)
    (heq₂ : lam₂ * (s₂ - t₀) = pinballLoss (1 / 5) t₀ s₂)
    (hfoc : (1 / 4 : ℝ) * lam₀ + (1 / 4 : ℝ) * lam₁ + (1 / 2 : ℝ) * lam₂ = (1 / 5 : ℝ) * t₀)
    (t : ℝ) :
    (1 / 4 : ℝ) * pinballLoss (1 / 5) t₀ s₀ + (1 / 4 : ℝ) * pinballLoss (1 / 5) t₀ s₁ +
        (1 / 2 : ℝ) * pinballLoss (1 / 5) t₀ s₂ + (1 / 10 : ℝ) * t₀ ^ 2 ≤
      (1 / 4 : ℝ) * pinballLoss (1 / 5) t s₀ + (1 / 4 : ℝ) * pinballLoss (1 / 5) t s₁ +
        (1 / 2 : ℝ) * pinballLoss (1 / 5) t s₂ + (1 / 10 : ℝ) * t ^ 2 := by
  have hp₀ := mul_sub_le_pinballLoss h₀ t s₀
  have hp₁ := mul_sub_le_pinballLoss h₁ t s₁
  have hp₂ := mul_sub_le_pinballLoss h₂ t s₂
  have hdiff₀ : (1 / 4 : ℝ) * (lam₀ * (t₀ - t)) ≤
      (1 / 4 : ℝ) * pinballLoss (1 / 5) t s₀ - (1 / 4 : ℝ) * pinballLoss (1 / 5) t₀ s₀ := by
    linarith
  have hdiff₁ : (1 / 4 : ℝ) * (lam₁ * (t₀ - t)) ≤
      (1 / 4 : ℝ) * pinballLoss (1 / 5) t s₁ - (1 / 4 : ℝ) * pinballLoss (1 / 5) t₀ s₁ := by
    linarith
  have hdiff₂ : (1 / 2 : ℝ) * (lam₂ * (t₀ - t)) ≤
      (1 / 2 : ℝ) * pinballLoss (1 / 5) t s₂ - (1 / 2 : ℝ) * pinballLoss (1 / 5) t₀ s₂ := by
    linarith
  have hcomb : (1 / 5 : ℝ) * t₀ * (t₀ - t) =
      (1 / 4 : ℝ) * (lam₀ * (t₀ - t)) + (1 / 4 : ℝ) * (lam₁ * (t₀ - t)) +
        (1 / 2 : ℝ) * (lam₂ * (t₀ - t)) := by
    rw [← hfoc]; ring
  have hquad : 0 ≤ (1 / 5 : ℝ) * t₀ * (t₀ - t) +
      ((1 / 10 : ℝ) * t ^ 2 - (1 / 10 : ℝ) * t₀ ^ 2) := by
    nlinarith [sq_nonneg (t - t₀)]
  linarith

private theorem ce_quad_pair_opt {s₀ s₁ s₂ : ℝ} (h₀ : 0 ≤ s₀) (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂)
    (t₀ lam₀ lam₁ lam₂ : ℝ)
    (hm₀ : lam₀ ∈ Set.Icc (-(1 / 5 : ℝ)) (1 - 1 / 5))
    (hm₁ : lam₁ ∈ Set.Icc (-(1 / 5 : ℝ)) (1 - 1 / 5))
    (hm₂ : lam₂ ∈ Set.Icc (-(1 / 5 : ℝ)) (1 - 1 / 5))
    (heq₀ : lam₀ * (s₀ - t₀) = pinballLoss (1 / 5) t₀ s₀)
    (heq₁ : lam₁ * (s₁ - t₀) = pinballLoss (1 / 5) t₀ s₁)
    (heq₂ : lam₂ * (s₂ - t₀) = pinballLoss (1 / 5) t₀ s₂)
    (hfoc : (1 / 4 : ℝ) * lam₀ + (1 / 4 : ℝ) * lam₁ + (1 / 2 : ℝ) * lam₂ = (1 / 5 : ℝ) * t₀)
    (t : ℝ) :
    (1 / 4 : ℝ) * pinballLoss (1 / 5) t₀ |s₀| + (1 / 4 : ℝ) * pinballLoss (1 / 5) t₀ |s₁| +
        (1 / 2 : ℝ) * pinballLoss (1 / 5) t₀ |s₂| + (1 / 10 : ℝ) * t₀ ^ 2 ≤
      (1 / 4 : ℝ) * pinballLoss (1 / 5) t |s₀| + (1 / 4 : ℝ) * pinballLoss (1 / 5) t |s₁| +
        (1 / 2 : ℝ) * pinballLoss (1 / 5) t |s₂| + (1 / 10 : ℝ) * t ^ 2 := by
  rw [abs_of_nonneg h₀, abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact quad_crt_opt_of_multipliers hm₀ hm₁ hm₂ heq₀ heq₁ heq₂ hfoc t

private theorem ce_opt_eval (s₀ s₁ s₂ t : ℝ) :
    ((s₀, s₁, s₂) = (3, 6, 6) ∨ (s₀, s₁, s₂) = (6, 3, 6) ∨
      (s₀, s₁, s₂) = (3, 6, 3) ∨ (s₀, s₁, s₂) = (6, 3, 3) ∨
      (s₀, s₁, s₂) = (3, 6, 4) ∨ (s₀, s₁, s₂) = (6, 3, 4)) →
    (1 / 4 : ℝ) * pinballLoss (1 / 5) 3 |s₀| + (1 / 4 : ℝ) * pinballLoss (1 / 5) 3 |s₁| +
        (1 / 2 : ℝ) * pinballLoss (1 / 5) 3 |s₂| + (1 / 10 : ℝ) * (3 : ℝ) ^ 2 ≤
      (1 / 4 : ℝ) * pinballLoss (1 / 5) t |s₀| + (1 / 4 : ℝ) * pinballLoss (1 / 5) t |s₁| +
        (1 / 2 : ℝ) * pinballLoss (1 / 5) t |s₂| + (1 / 10 : ℝ) * t ^ 2 := by
  rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) 3 0 (4 / 5) (4 / 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by simp only [sub_self, mul_zero, pinballLoss_self])
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) t
  · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) 3 (4 / 5) 0 (4 / 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
      (by simp only [sub_self, mul_zero, pinballLoss_self])
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) t
  · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) 3 0 (4 / 5) (4 / 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by simp only [sub_self, mul_zero, pinballLoss_self])
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
      (by simp only [sub_self, mul_zero, pinballLoss_self]) (by norm_num) t
  · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) 3 (4 / 5) 0 (4 / 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
      (by simp only [sub_self, mul_zero, pinballLoss_self])
      (by simp only [sub_self, mul_zero, pinballLoss_self]) (by norm_num) t
  · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) 3 0 (4 / 5) (4 / 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by simp only [sub_self, mul_zero, pinballLoss_self])
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) t
  · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) 3 (4 / 5) 0 (4 / 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
      (by simp only [sub_self, mul_zero, pinballLoss_self])
      (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) t

/-- Counterexample showing that the singleton-extracted individual CRT objective `crtIndivObj`
(`examples.tex:206`) violates the Corollary 3.1 near-conditional coverage inequality even for
$K_1 + 1 = 2$ i.i.d. clusters of constant size $N_0 = N_1 = 2$ (satisfying Assumptions 4.1–4.3 and
convex directional-differentiable regularization $\mathcal{R}(t) = \frac{1}{10} t(())^2$):
LHS $= 69/200 = 0.345 > 43/125 = 0.344 =$ RHS. -/
theorem exists_crtIndiv_singleton_counterexample :
    let u₀ : CRTIndividual Unit Unit := ((3, 3), ((), ()))
    let u₁ : CRTIndividual Unit Unit := ((6, 6), ((), ()))
    let u₂ : CRTIndividual Unit Unit := ((0, 0), ((), ()))
    let u₃ : CRTIndividual Unit Unit := ((4, 4), ((), ()))
    let cand : Fin 4 → ClusterData (CRTIndividual Unit Unit) :=
      ![⟨2, ![u₀, u₁]⟩, ⟨2, ![u₁, u₀]⟩, ⟨2, ![u₂, u₃]⟩, ⟨2, ![u₃, u₂]⟩]
    let pair : Fin 4 × Fin 4 → HierarchicalData 2 (CRTIndividual Unit Unit) :=
      fun p ↦ ![cand p.1, cand p.2]
    let wCand : Fin 4 → ℝ≥0∞ := ![1 / 20, 1 / 20, 9 / 20, 9 / 20]
    let P : Measure (HierarchicalData 2 (CRTIndividual Unit Unit)) :=
      ∑ p : Fin 4 × Fin 4, (wCand p.1 * wCand p.2) • Measure.dirac (pair p)
    let μhat : Bool → Unit × Unit → ℝ := fun _ _ ↦ 0
    let R : (Unit × Unit → ℝ) → ℝ := fun t ↦ (1 / 10 : ℝ) * (t ((), ())) ^ 2
    let f : Unit × Unit → ℝ := fun _ ↦ 1
    let thresh : Fin 4 → Fin 4 → ℝ := fun a b ↦
      match a, b with
      | 0, 0 | 1, 0 | 0, 1 | 1, 1 | 0, 2 | 1, 2 => 3
      | 0, 3 | 1, 3 => 3 / 2
      | 2, 0 | 3, 0 | 2, 1 | 3, 1 | 2, 2 | 3, 2 => 11 / 4
      | 2, 3 | 3, 3 => 1 / 4
    let t_hat : HierarchicalData 2 (CRTIndividual Unit Unit) → Unit × Unit → ℝ := fun z _ ↦
      @dite ℝ (∃ p : Fin 4 × Fin 4, z = pair p) (Classical.propDecidable _)
        (fun h ↦ thresh (Classical.choose h).1 (Classical.choose h).2) (fun _ ↦ 0)
    IsProbabilityMeasure P ∧ IsConvexDirDiff R ∧
      IsWithinClusterExchangeable P ∧ IsBetweenClusterExchangeable P ∧
      (∀ σ : (m : ℕ) → Fin 2 → Equiv.Perm (Fin m), σ 2 1 = 1 → ∀ z,
        t_hat (withinClusterAction σ z) = t_hat z) ∧
      (∀ z : HierarchicalData 2 (CRTIndividual Unit Unit),
        ∀ hz : 0 < (z 1).1, ∀ t : Unit × Unit → ℝ,
          z ∈ Set.range pair →
          crtIndivObj μhat true (1 / 5) R z ⟨min 1 ((z 1).1 - 1),
            Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hz one_pos)⟩ (t_hat z) ≤
          crtIndivObj μhat true (1 / 5) R z ⟨min 1 ((z 1).1 - 1),
            Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hz one_pos)⟩ t) ∧
      penaltyError P R t_hat f + ∫ z, crtIndivInterpTerm μhat false t_hat f z ∂P <
        |∫ z, crtIndivCovResidual μhat false (1 / 5) t_hat f z ∂P| := by
  classical
  intro u₀ u₁ u₂ u₃ cand pair wCand P μhat R f thresh t_hat
  have hsing := measurableSet_singleton_hier_crt (K := 2) (Z₀ := CRTIndividual Unit Unit)
  have : MeasurableSingletonClass (HierarchicalData 2 (CRTIndividual Unit Unit)) := ⟨hsing⟩
  have hcand_inj : Function.Injective cand := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals try rfl
    all_goals exfalso
    all_goals
      have h0 := congr_arg (fun c : ClusterData (CRTIndividual Unit Unit) ↦
        if hc : 0 < c.1 then (c.2 ⟨0, hc⟩).1.1 else 99) hxy
      simp [cand, u₀, u₁, u₂, u₃] at h0
  have hpair_inj : Function.Injective pair :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
      Prod.ext (hcand_inj (congr_fun h 0)) (hcand_inj (congr_fun h 1))
  have ht_pair : ∀ a b : Fin 4, t_hat (pair (a, b)) ((), ()) = thresh a b := fun a b ↦ by
    have hex : ∃ p : Fin 4 × Fin 4, pair (a, b) = pair p := ⟨(a, b), rfl⟩
    dsimp only [t_hat]
    rw [dite_eq_left hex]
    have hp : Classical.choose hex = (a, b) := hpair_inj (Classical.choose_spec hex).symm
    rw [hp]
  have hP_eval : ∀ S, P S = ∑ p : Fin 4 × Fin 4, (wCand p.1 * wCand p.2) *
      Measure.dirac (pair p) S := fun S ↦ by
    dsimp [P]; rw [sum_measure_eval_crt]; simp [smul_apply, smul_eq_mul]
  have hsum_w : (∑ a : Fin 4, wCand a) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp only [wCand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (1 / 20 : ℝ≥0∞) + 1 / 20 + 9 / 20 + 9 / 20 =
        ((1 + 1 + 9 + 9 : ℕ) : ℝ≥0∞) / 20 by simp only [div_eq_mul_inv]; ring]
    norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum_w, mul_one, hsum_w]⟩
  have hR : IsConvexDirDiff R := by
    have heq : R = fun t : Unit × Unit → ℝ ↦
        ∑ x : Unit × Unit, (1 / 10 : ℝ) * (t (id x)) ^ 2 := by
      ext t; rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    rw [heq]
    exact isConvexDirDiff_weightedSqNorm (fun _ ↦ by norm_num) id
  have hperm2 : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have hmap_equiv : ∀ (τ : HierarchicalData 2 (CRTIndividual Unit Unit) →
      HierarchicalData 2 (CRTIndividual Unit Unit)), Measurable τ →
      ∀ e : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4, (∀ p, τ (pair p) = pair (e p)) →
      (∀ p, wCand (e p).1 * wCand (e p).2 = wCand p.1 * wCand p.2) →
      Measure.map τ P = P := fun τ hτ e he hw ↦ by
    ext S hS; rw [Measure.map_apply hτ hS, hP_eval, hP_eval]
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rw [Measure.dirac_apply' _ (hS.preimage hτ), Measure.dirac_apply' _ hS,
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, he p, hw p]
    by_cases hp : pair (e p) ∈ S <;> simp [hp]
  let sw01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let sw : Equiv.Perm (Fin 2) → Equiv.Perm (Fin 4) := fun τ ↦ if τ = 1 then 1 else sw01
  have hsw_val : ∀ k : Fin 4, sw01 k = ![1, 0, 3, 2] k := by decide
  have hw_sw : ∀ τ c, wCand (sw τ c) = wCand c := fun τ c ↦ by
    rcases hperm2 τ with rfl | rfl
    · simp [sw]
    · have hneq : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      dsimp only [sw]; rw [ite_eq_right hneq, hsw_val c]
      fin_cases c <;> rfl
  have hcand_swap : ∀ (σ : (m : ℕ) → Fin 2 → Equiv.Perm (Fin m)) (i' : Fin 2) (c : Fin 4),
      (⟨(cand c).1, permAction (σ (cand c).1 i') (cand c).2⟩ :
        ClusterData (CRTIndividual Unit Unit)) = cand (sw (σ 2 i') c) := fun σ i' c ↦ by
    have hsw2 : ∀ x y : CRTIndividual Unit Unit,
        (⟨2, permAction (Equiv.swap 0 1) ![x, y]⟩ : ClusterData _) = ⟨2, ![y, x]⟩ := fun x y ↦
      Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j <;> simp [permAction_apply]))
    rcases hperm2 (σ 2 i') with h | h
    · fin_cases c <;> simp [cand, sw, h]
    · have hsw_eq : sw (σ 2 i') = sw01 := by
        dsimp [sw]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by rw [h]; decide)]
      rw [hsw_eq, hsw_val c]
      fin_cases c
      · change (⟨2, permAction (σ 2 i') ![u₀, u₁]⟩ : ClusterData _) = ⟨2, ![u₁, u₀]⟩
        rw [h]; exact hsw2 u₀ u₁
      · change (⟨2, permAction (σ 2 i') ![u₁, u₀]⟩ : ClusterData _) = ⟨2, ![u₀, u₁]⟩
        rw [h]; exact hsw2 u₁ u₀
      · change (⟨2, permAction (σ 2 i') ![u₂, u₃]⟩ : ClusterData _) = ⟨2, ![u₃, u₂]⟩
        rw [h]; exact hsw2 u₂ u₃
      · change (⟨2, permAction (σ 2 i') ![u₃, u₂]⟩ : ClusterData _) = ⟨2, ![u₂, u₃]⟩
        rw [h]; exact hsw2 u₃ u₂
  have hwithin : IsWithinClusterExchangeable P := by
    rw [isWithinClusterExchangeable_def]; intro σ
    refine hmap_equiv (withinClusterAction σ) (measurable_withinClusterAction σ)
      (Equiv.prodCongr (sw (σ 2 0)) (sw (σ 2 1)))
      (fun ⟨a, b⟩ ↦ funext fun i ↦ by
        rw [withinClusterAction_apply]
        fin_cases i
        · exact hcand_swap σ 0 a
        · exact hcand_swap σ 1 b)
      fun ⟨a, b⟩ ↦ by simp [hw_sw]
  have hbetween : IsBetweenClusterExchangeable P := by
    rw [isBetweenClusterExchangeable_def, isDistInvariant_def]; intro π
    rcases hperm2 π with rfl | rfl
    · simp [show (permAction (1 : Equiv.Perm (Fin 2)) :
        HierarchicalData 2 (CRTIndividual Unit Unit) →
        HierarchicalData 2 (CRTIndividual Unit Unit)) = id from funext permAction_one]
    · exact hmap_equiv (permAction (Equiv.swap 0 1)) (measurable_permAction _)
        (Equiv.prodComm (Fin 4) (Fin 4)) (fun ⟨a, b⟩ ↦ funext fun i ↦ by
          fin_cases i <;> simp [pair, permAction_apply])
        fun ⟨a, b⟩ ↦ by simp [mul_comm]
  have ht_within : ∀ σ : (m : ℕ) → Fin 2 → Equiv.Perm (Fin m), σ 2 1 = 1 →
      ∀ z : HierarchicalData 2 (CRTIndividual Unit Unit),
      t_hat (withinClusterAction σ z) = t_hat z := fun σ hσ1 z ↦ by
    funext p; rcases p with ⟨⟨⟩, ⟨⟩⟩
    by_cases hz : ∃ p : Fin 4 × Fin 4, z = pair p
    · obtain ⟨⟨a, b⟩, rfl⟩ := hz
      have hact : withinClusterAction σ (pair (a, b)) =
          pair (sw (σ 2 0) a, sw (σ 2 1) b) := by
        funext i; rw [withinClusterAction_apply]
        fin_cases i
        · exact hcand_swap σ 0 a
        · exact hcand_swap σ 1 b
      rw [hact, ht_pair, ht_pair, hσ1]
      rcases hperm2 (σ 2 0) with h0 | h0 <;>
        fin_cases a <;> fin_cases b <;>
        simp [sw, h0, hsw_val, thresh]
    · have hnot : ¬ ∃ p : Fin 4 × Fin 4, withinClusterAction σ z = pair p := by
        rintro ⟨⟨a, b⟩, hab⟩
        have hσ_inv : withinClusterAction (fun m i ↦ (σ m i)⁻¹) (withinClusterAction σ z) = z := by
          rw [← withinClusterAction_mul]; simp
        have hact2 : withinClusterAction (fun m i ↦ (σ m i)⁻¹) (pair (a, b)) =
            pair (sw (σ 2 0)⁻¹ a, sw (σ 2 1)⁻¹ b) := by
          funext i; rw [withinClusterAction_apply]
          fin_cases i
          · exact hcand_swap (fun m i ↦ (σ m i)⁻¹) 0 a
          · exact hcand_swap (fun m i ↦ (σ m i)⁻¹) 1 b
        exact hz ⟨(sw (σ 2 0)⁻¹ a, sw (σ 2 1)⁻¹ b), hσ_inv.symm.trans (hab ▸ hact2)⟩
      dsimp only [t_hat]; rw [dite_eq_right hz, dite_eq_right hnot]
  have ht_opt : ∀ z : HierarchicalData 2 (CRTIndividual Unit Unit),
      ∀ hz : 0 < (z 1).1, ∀ t : Unit × Unit → ℝ, z ∈ Set.range pair →
        crtIndivObj μhat true (1 / 5) R z ⟨min 1 ((z 1).1 - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hz one_pos)⟩ (t_hat z) ≤
        crtIndivObj μhat true (1 / 5) R z ⟨min 1 ((z 1).1 - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hz one_pos)⟩ t := by
    rintro z hz t ⟨⟨a, b⟩, rfl⟩
    have hz1 : (pair (a, b) 0).1 = 2 := by fin_cases a <;> rfl
    have hz2 : (pair (a, b) 1).1 = 2 := by fin_cases b <;> rfl
    have hidx : (⟨min 1 ((pair (a, b) 1).1 - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hz one_pos)⟩ :
        Fin (pair (a, b) (Fin.last 1)).1) =
        ⟨1, Nat.lt_of_lt_of_eq one_lt_two hz2.symm⟩ := by
      ext; simp [hz2]
    rw [hidx]
    have hobj_eq : ∀ t' : Unit × Unit → ℝ,
        crtIndivObj (K₁ := 1) μhat true (1 / 5) R (pair (a, b))
          ⟨1, Nat.lt_of_lt_of_eq one_lt_two hz2.symm⟩ t' =
        (1 / 4 : ℝ) * pinballLoss (1 / 5) (t' ((), ())) |(![3, 6, 0, 4] a : ℝ)| +
          (1 / 4 : ℝ) * pinballLoss (1 / 5) (t' ((), ())) |(![6, 3, 4, 0] a : ℝ)| +
          (1 / 2 : ℝ) * pinballLoss (1 / 5) (t' ((), ())) |(![6, 3, 4, 0] b : ℝ)| +
          (1 / 10 : ℝ) * (t' ((), ())) ^ 2 := fun t' ↦ by
      rw [crtIndivObj_def, Fin.sum_univ_one]
      dsimp only [Fin.castSucc_zero, Fin.isValue]
      have hlen0 : (Finset.univ : Finset (Fin (pair (a, b) 0).1)).sum
          (fun j ↦ pinballLoss (1 / 5) (t' ((pair (a, b) 0).2 j).2)
            (crtIndivScore μhat true ((pair (a, b) 0).2 j))) =
          pinballLoss (1 / 5) (t' ((), ())) |(![3, 6, 0, 4] a : ℝ)| +
          pinballLoss (1 / 5) (t' ((), ())) |(![6, 3, 4, 0] a : ℝ)| := by
        rw [Fintype.sum_equiv (Fin.castOrderIso hz1).toEquiv _
          (fun j : Fin 2 ↦ pinballLoss (1 / 5) (t' ((), ()))
            |((pair (a, b) 0).2 ⟨j.1, Nat.lt_of_lt_of_eq j.isLt hz1.symm⟩).1.1|)
          fun j ↦ by
            simp [crtIndivScore_def, crtIndivOutcome_apply,
              show ((pair (a, b) 0).2 j).2 = ((), ()) from rfl, μhat]]
        rw [Fin.sum_univ_two]
        fin_cases a <;> rfl
      have hb1 : ((pair (a, b) (Fin.last 1)).2
          ⟨1, Nat.lt_of_lt_of_eq one_lt_two hz2.symm⟩).1.1 = ![6, 3, 4, 0] b := by
        fin_cases b <;> rfl
      rw [hlen0, show ((pair (a, b) 0).1 : ℝ) = 2 by rw [hz1]; norm_num,
        show ((pair (a, b) (Fin.last 1)).2 ⟨1, Nat.lt_of_lt_of_eq one_lt_two hz2.symm⟩).2 =
          ((), ()) from rfl, crtIndivScore_def, crtIndivOutcome_apply]
      simp only [↓reduceIte, μhat, sub_zero, hb1]
      dsimp only [R]; push_cast; ring
    rw [hobj_eq, hobj_eq, ht_pair]
    fin_cases a <;> fin_cases b
    all_goals dsimp only [thresh, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    · exact ce_opt_eval 3 6 6 (t ((), ())) (Or.inl rfl)
    · exact ce_opt_eval 3 6 3 (t ((), ())) (Or.inr (Or.inr (Or.inl rfl)))
    · exact ce_opt_eval 3 6 4 (t ((), ())) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (3 / 2)
        (4 / 5) (4 / 5) (-(1 / 5))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_opt_eval 6 3 6 (t ((), ())) (Or.inr (Or.inl rfl))
    · exact ce_opt_eval 6 3 3 (t ((), ())) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact ce_opt_eval 6 3 4 (t ((), ())) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (3 / 2)
        (4 / 5) (4 / 5) (-(1 / 5))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (11 / 4)
        (-(1 / 5)) (4 / 5) (4 / 5)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (11 / 4)
        (-(1 / 5)) (4 / 5) (4 / 5)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (11 / 4)
        (-(1 / 5)) (4 / 5) (4 / 5)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (1 / 4)
        (-(1 / 5)) (4 / 5) (-(1 / 5))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (11 / 4)
        (4 / 5) (-(1 / 5)) (4 / 5)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (11 / 4)
        (4 / 5) (-(1 / 5)) (4 / 5)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (11 / 4)
        (4 / 5) (-(1 / 5)) (4 / 5)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num) (by norm_num) (t ((), ()))
    · exact ce_quad_pair_opt (by norm_num) (by norm_num) (by norm_num) (1 / 4)
        (4 / 5) (-(1 / 5)) (-(1 / 5))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by rw [pinballLoss_eq_of_le]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num)
        (by rw [pinballLoss_eq_of_ge]; all_goals norm_num) (by norm_num) (t ((), ()))
  have hw_fin : ∀ p : Fin 4 × Fin 4, wCand p.1 * wCand p.2 ≠ ⊤ := fun ⟨a, b⟩ ↦ by
    have hne : ∀ c : Fin 4, wCand c ≠ ⊤ := fun c ↦ by
      fin_cases c <;> simp [wCand, ENNReal.div_eq_top]
    exact ENNReal.mul_ne_top (hne a) (hne b)
  have hP_int_eq : ∀ φ : HierarchicalData 2 (CRTIndividual Unit Unit) → ℝ,
      ∫ z, φ z ∂P = ∑ p : Fin 4 × Fin 4, (wCand p.1 * wCand p.2).toReal * φ (pair p) :=
    fun φ ↦ by
      dsimp only [P]
      exact integral_finset_sum_dirac_crt Finset.univ (fun p ↦ wCand p.1 * wCand p.2)
        (fun p _ ↦ hw_fin p) pair φ
  have htoReal : ∀ c : Fin 4, (wCand c).toReal = ![1 / 20, 1 / 20, 9 / 20, 9 / 20] c := fun c ↦ by
    fin_cases c <;> simp [wCand, ENNReal.toReal_div]
  have hres_val : ∫ z, crtIndivCovResidual μhat false (1 / 5) t_hat f z ∂P = -(69 / 200 : ℝ) := by
    rw [hP_int_eq]
    have hterm : ∀ a b : Fin 4, crtIndivCovResidual μhat false (1 / 5) t_hat f (pair (a, b)) =
        (if |((cand b).2 ⟨1, by fin_cases b <;> decide⟩).1.1| ≤ thresh a b then (1 : ℝ) else 0) -
          (1 - (1 / 5 : ℝ)) := fun a b ↦ by
      have hb_len : (cand b).1 = 2 := by fin_cases b <;> rfl
      have hpair_last : pair (a, b) (Fin.last 1) = cand b := rfl
      have hz1 : 0 < (pair (a, b) (Fin.last 1)).1 := by rw [hpair_last, hb_len]; decide
      rw [crtIndivCovResidual_def, dite_eq_left hz1]
      have hlast : clusterLastElem (pair (a, b) (Fin.last 1)) hz1 =
          (cand b).2 ⟨1, by rw [hb_len]; decide⟩ := by
        rw [clusterLastElem_def]
        exact congrArg (cand b).2 (Fin.ext (by change (cand b).1 - 1 = 1; omega))
      rw [hlast]
      have hcov : crtIndivEffect ((cand b).2 ⟨1, by rw [hb_len]; decide⟩) ∈
          crtIndivEffectSet μhat false
            (crtIndivOutcome false ((cand b).2 ⟨1, by rw [hb_len]; decide⟩))
            (t_hat (pair (a, b))) ((cand b).2 ⟨1, by rw [hb_len]; decide⟩).2 ↔
          |((cand b).2 ⟨1, by rw [hb_len]; decide⟩).1.1| ≤ thresh a b := by
        rw [mem_crtIndivEffectSet_iff, crtIndivScore_def]
        have hxc : ((cand b).2 ⟨1, by rw [hb_len]; decide⟩).2 = ((), ()) := by
          fin_cases b <;> rfl
        have hout : crtIndivOutcome (!false) ((cand b).2 ⟨1, by rw [hb_len]; decide⟩) =
            ((cand b).2 ⟨1, by rw [hb_len]; decide⟩).1.1 := by
          simp [crtIndivOutcome_apply]
        rw [hxc, ht_pair, hout, show μhat true ((), ()) = 0 from rfl, sub_zero]
      simp only [f, one_mul, Set.indicator_apply, Set.mem_ofPred_eq, hcov]
    simp_rw [ENNReal.toReal_mul, htoReal, hterm, Fintype.sum_prod_type, Fin.sum_univ_four]
    dsimp only [cand, thresh, u₀, u₁, u₂, u₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    norm_num
  have hpen_val : penaltyError P R t_hat f = 339 / 1000 := by
    rw [penaltyError_def]
    have hderiv : ∀ t : Unit × Unit → ℝ, dirDeriv R t f = (1 / 5 : ℝ) * t ((), ()) := fun t ↦ by
      have hweighted : R = fun g : Unit × Unit → ℝ ↦
          ∑ x : Unit × Unit, (1 / 10 : ℝ) * (g (id x)) ^ 2 := by
        ext g; rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
      rw [hweighted,
        (hasDirectionalDeriv_weightedSqNorm (fun _ : Unit × Unit ↦ (1 / 10 : ℝ))
          id t f).dirDeriv_eq]
      simp only [f, Fintype.sum_prod_type, Fintype.sum_unique, id_eq]; ring
    simp_rw [hderiv]
    rw [hP_int_eq]
    simp_rw [ENNReal.toReal_mul, htoReal, ht_pair, Fintype.sum_prod_type, Fin.sum_univ_four]
    dsimp only [thresh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    norm_num
  have hitp_val : ∫ z, crtIndivInterpTerm μhat false t_hat f z ∂P = 1 / 200 := by
    rw [hP_int_eq]
    have hterm : ∀ a b : Fin 4, crtIndivInterpTerm μhat false t_hat f (pair (a, b)) =
        if |((cand b).2 ⟨1, by fin_cases b <;> decide⟩).1.1| = thresh a b then 1 else 0 :=
      fun a b ↦ by
      have hb_len : (cand b).1 = 2 := by fin_cases b <;> rfl
      have hpair_last : pair (a, b) (Fin.last 1) = cand b := rfl
      have hz1 : 0 < (pair (a, b) (Fin.last 1)).1 := by rw [hpair_last, hb_len]; decide
      rw [crtIndivInterpTerm_def, dite_eq_left hz1]
      have hlast : clusterLastElem (pair (a, b) (Fin.last 1)) hz1 =
          (cand b).2 ⟨1, by rw [hb_len]; decide⟩ := by
        rw [clusterLastElem_def]
        exact congrArg (cand b).2 (Fin.ext (by change (cand b).1 - 1 = 1; omega))
      rw [hlast]
      have hxc : ((cand b).2 ⟨1, by rw [hb_len]; decide⟩).2 = ((), ()) := by
        fin_cases b <;> rfl
      dsimp only
      rw [crtIndivScore_def, hxc, ht_pair]
      simp [f, crtIndivOutcome_apply, μhat]
    simp_rw [ENNReal.toReal_mul, htoReal, hterm, Fintype.sum_prod_type, Fin.sum_univ_four]
    dsimp only [cand, thresh, u₀, u₁, u₂, u₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    norm_num
  refine ⟨hP_prob, hR, hwithin, hbetween, ht_within, ht_opt, ?_⟩
  rw [hres_val, hpen_val, hitp_val]
  norm_num

/-- Non-degenerate joint non-vacuity witness for `crtIndiv_near_conditional_coverage` on
random cluster sizes `{1, 2}`, non-constant covariates `Bool`, quadratic regularization,
non-constant threshold `t_hat`, and non-constant weighting `f`. -/
theorem exists_crtIndiv_joint_witness :
    let u₀ : CRTIndividual Bool Unit := ((0, 0), (false, ()))
    let u₁ : CRTIndividual Bool Unit := ((1, 0), (true, ()))
    let cand : Fin 3 → ClusterData (CRTIndividual Bool Unit) :=
      ![⟨1, ![u₀]⟩, ⟨2, ![u₀, u₁]⟩, ⟨2, ![u₁, u₀]⟩]
    let atom : Fin 3 × Fin 3 → HierarchicalData 2 (CRTIndividual Bool Unit) :=
      fun p ↦ ![cand p.1, cand p.2]
    let P : Measure (HierarchicalData 2 (CRTIndividual Bool Unit)) :=
      (9 : ℝ≥0∞)⁻¹ • ∑ p : Fin 3 × Fin 3, Measure.dirac (atom p)
    let μhat : Bool → Bool × Unit → ℝ := fun _ _ ↦ 0
    let R : (Bool × Unit → ℝ) → ℝ := fun t ↦ (t (true, ())) ^ 2 + (t (false, ())) ^ 2
    let f : Bool × Unit → ℝ := fun p ↦ if p.1 then 2 else -1
    ∃ t_hat : HierarchicalData 2 (CRTIndividual Bool Unit) → Bool × Unit → ℝ,
      IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, ∀ i : Fin 2, 0 < (z i).1) ∧
      0 < P {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1} ∧
      (∃ z₁ z₂ : HierarchicalData 2 (CRTIndividual Bool Unit), t_hat z₁ ≠ t_hat z₂) ∧
      f (true, ()) ≠ f (false, ()) ∧ IsConvexDirDiff R ∧
      IsWithinClusterExchangeable P ∧ IsBetweenClusterExchangeable P ∧
      (∀ σ : (m : ℕ) → Fin 2 → Equiv.Perm (Fin m), ∀ z,
        t_hat (withinClusterAction σ z) = t_hat z) ∧
      (∀ π : Equiv.Perm (Fin 2), ∀ z, t_hat (permAction π z) = t_hat z) ∧
      (∀ z : HierarchicalData 2 (CRTIndividual Bool Unit), (∀ i : Fin 2, 0 < (z i).1) →
        ∀ t : Bool × Unit → ℝ,
          crtFullIndivObj μhat true (1 / 2) R z (t_hat z) ≤
            crtFullIndivObj μhat true (1 / 2) R z t) ∧
      |∫ z, crtIndivCovResidual μhat false (1 / 2) t_hat f z ∂P| ≤
        penaltyError P R t_hat f + ∫ z, crtIndivInterpTerm μhat false t_hat f z ∂P := by
  classical
  intro u₀ u₁ cand atom P μhat R f
  have hsing := measurableSet_singleton_hier_crt (K := 2) (Z₀ := CRTIndividual Bool Unit)
  have : MeasurableSingletonClass (HierarchicalData 2 (CRTIndividual Bool Unit)) := ⟨hsing⟩
  have hex_min : ∀ z : HierarchicalData 2 (CRTIndividual Bool Unit),
      ∃ t₀ : Bool × Unit → ℝ, ∀ t : Bool × Unit → ℝ,
        crtFullIndivObj μhat true (1 / 2) R z t₀ ≤
          crtFullIndivObj μhat true (1 / 2) R z t := fun z ↦ by
    let F : (Bool × Unit → ℝ) → ℝ := crtFullIndivObj μhat true (1 / 2) R z
    have hlb : ∀ t : Bool × Unit → ℝ, (t (true, ())) ^ 2 + (t (false, ())) ^ 2 ≤ F t := fun t ↦ by
      dsimp only [F, R]; rw [crtFullIndivObj_def]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          pinballLoss_nonneg (by norm_num) (by norm_num) _ _)))
    have hF0 : 0 ≤ F 0 := by simpa using hlb 0
    have hcont : Continuous F := by
      change Continuous (fun t ↦ crtFullIndivObj μhat true (1 / 2) R z t)
      simp_rw [crtFullIndivObj_def, pinballLoss_def]; dsimp only [R]; fun_prop
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_closedBall (0 : Bool × Unit → ℝ) (F 0 + 1)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont.continuousOn
    refine ⟨t₀, fun t ↦ ?_⟩
    by_cases hmem : t ∈ Metric.closedBall (0 : Bool × Unit → ℝ) (F 0 + 1)
    · exact ht₀ hmem
    · obtain ⟨b, hbr⟩ : ∃ b : Bool × Unit, F 0 + 1 < |t b| := by
        by_contra hn; push Not at hn
        exact hmem (Metric.mem_closedBall.mpr (dist_zero_right t ▸
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦ by
            rw [Real.norm_eq_abs]; exact hn b))
      obtain ⟨b₀, ⟨⟩⟩ := b
      have := sq_abs (t (b₀, ())); have := hlb t
      cases b₀ <;> exact (ht₀ (Metric.mem_closedBall_self (by positivity))).trans
        (by nlinarith [sq_nonneg (t (true, ())), sq_nonneg (t (false, ()))])
  let t_hat : HierarchicalData 2 (CRTIndividual Bool Unit) → Bool × Unit → ℝ := fun z ↦
    if h : ∃ t₀ : Bool × Unit → ℝ, ∀ t, crtFullIndivObj μhat true (1 / 2) R z t₀ ≤
        crtFullIndivObj μhat true (1 / 2) R z t then Classical.choose h else 0
  have ht_min : ∀ z t, crtFullIndivObj μhat true (1 / 2) R z (t_hat z) ≤
      crtFullIndivObj μhat true (1 / 2) R z t := fun z t ↦ by
    dsimp only [t_hat]; split_ifs with h
    · exact Classical.choose_spec h t
    · exact absurd (hex_min z) h
  have hobj_within : ∀ σ (z : HierarchicalData 2 (CRTIndividual Bool Unit)),
      crtFullIndivObj μhat true (1 / 2) R (withinClusterAction σ z) =
        crtFullIndivObj μhat true (1 / 2) R z := fun σ z ↦ by
    ext t; rw [crtFullIndivObj_def, crtFullIndivObj_def]; congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [withinClusterAction_apply]; congr 1
    exact Fintype.sum_equiv (σ (z i).1 i)⁻¹ _ _ fun j ↦ by simp [permAction_apply]
  have hobj_between : ∀ π (z : HierarchicalData 2 (CRTIndividual Bool Unit)),
      crtFullIndivObj μhat true (1 / 2) R (permAction π z) =
        crtFullIndivObj μhat true (1 / 2) R z := fun π z ↦ by
    ext t; rw [crtFullIndivObj_def, crtFullIndivObj_def]; congr 2
    exact Fintype.sum_equiv π⁻¹ _ _ fun i ↦ by rw [permAction_apply]
  have hP_eval : ∀ S, P S = (9 : ℝ≥0∞)⁻¹ *
      ∑ p : Fin 3 × Fin 3, Measure.dirac (atom p) S := fun S ↦ by
    dsimp [P]; rw [smul_apply, smul_eq_mul, sum_measure_eval_crt]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval]; simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hpos : ∀ᵐ z ∂P, ∀ i : Fin 2, 0 < (z i).1 := by
    rw [ae_iff, hP_eval]
    have hp : ∀ p : Fin 3 × Fin 3, ∀ i : Fin 2, 0 < (atom p i).1 := fun ⟨a, b⟩ i ↦ by
      dsimp [atom, cand]; fin_cases a <;> fin_cases b <;> fin_cases i <;> decide
    rw [Finset.sum_eq_zero fun p _ ↦ measure_mono_null (t := ({atom p}ᶜ : Set _))
      (fun z hz hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hz (hp p))
      (by rw [Measure.dirac_apply' _ (hsing _).compl]; simp)]; simp
  have hhet : 0 < P {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1} := by
    have hm_eq : {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1} =
        {z : HierarchicalData 2 (CRTIndividual Bool Unit) |
          clusterSizes z 0 = clusterSizes z 1}ᶜ := by
      ext z; simp [clusterSizes_apply]
    have hm :
        MeasurableSet {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1} := by
      rw [hm_eq]
      exact (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_clusterSizes)
        ((measurable_pi_apply 1).comp measurable_clusterSizes)).compl
    have h01 : Measure.dirac (atom (0, 1))
        {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1} = 1 := by
      rw [Measure.dirac_apply' _ hm]; simp [atom, cand]
    have hle : (1 : ℝ≥0∞) ≤ ∑ p : Fin 3 × Fin 3, Measure.dirac (atom p)
        {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1} := by
      simpa [h01] using Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 ↦
        Measure.dirac (atom p)
          {z : HierarchicalData 2 (CRTIndividual Bool Unit) | (z 0).1 ≠ (z 1).1})
        (fun _ _ ↦ by positivity) (Finset.mem_univ (0, 1))
    rw [hP_eval]
    exact lt_of_lt_of_le (b := (9 : ℝ≥0∞)⁻¹) (by norm_num)
      (by simpa using mul_le_mul_right hle _)
  have ht_nontriv :
      ∃ z₁ z₂ : HierarchicalData 2 (CRTIndividual Bool Unit), t_hat z₁ ≠ t_hat z₂ := by
    refine ⟨atom (0, 0), atom (1, 1), fun heq ↦ ?_⟩
    have hobj0 : ∀ t' : Bool × Unit → ℝ, crtFullIndivObj μhat true (1 / 2) R (atom (0, 0)) t' =
        pinballLoss (1 / 2) (t' (false, ())) 0 +
          ((t' (true, ())) ^ 2 + (t' (false, ())) ^ 2) := fun t' ↦ by
      rw [crtFullIndivObj_def, Fin.sum_univ_two]
      have h00 : (atom (0, 0) 0).1 = 1 := rfl
      have h01 : (atom (0, 0) 1).1 = 1 := rfl
      rw [Fintype.sum_equiv (Fin.castOrderIso h00).toEquiv _ (fun _ ↦ pinballLoss (1 / 2)
          (t' (false, ())) 0) fun j ↦ by
            have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
            have hj' : j = ⟨0, h00.symm ▸ Nat.zero_lt_one⟩ := Fin.ext hj0
            subst hj'; simp [atom, cand, u₀, crtIndivScore_def, crtIndivOutcome_apply, μhat],
        Fintype.sum_equiv (Fin.castOrderIso h01).toEquiv _ (fun _ ↦ pinballLoss (1 / 2)
          (t' (false, ())) 0) fun j ↦ by
            have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
            have hj' : j = ⟨0, h01.symm ▸ Nat.zero_lt_one⟩ := Fin.ext hj0
            subst hj'; simp [atom, cand, u₀, crtIndivScore_def, crtIndivOutcome_apply, μhat]]
      simp [atom, cand, R]; ring
    have h0 := ht_min (atom (0, 0)) (fun p ↦ if p.1 then 0 else t_hat (atom (0, 0)) (false, ()))
    rw [hobj0, hobj0] at h0; simp only [↓reduceIte, Bool.false_eq_true] at h0
    have htrue0 : t_hat (atom (0, 0)) (true, ()) = 0 := by
      nlinarith [sq_nonneg (t_hat (atom (0, 0)) (true, ()))]
    have hobj1 : ∀ t' : Bool × Unit → ℝ, crtFullIndivObj μhat true (1 / 2) R (atom (1, 1)) t' =
        (1 / 2) * (pinballLoss (1 / 2) (t' (false, ())) 0 +
          pinballLoss (1 / 2) (t' (true, ())) 1) +
          ((t' (true, ())) ^ 2 + (t' (false, ())) ^ 2) := fun t' ↦ by
      rw [crtFullIndivObj_def, Fin.sum_univ_two]
      have hs : ∀ i : Fin 2, (Finset.univ : Finset (Fin (atom (1, 1) i).1)).sum
          (fun j ↦ pinballLoss (1 / 2) (t' ((atom (1, 1) i).2 j).2)
            (crtIndivScore μhat true ((atom (1, 1) i).2 j))) =
          pinballLoss (1 / 2) (t' (false, ())) 0 +
            pinballLoss (1 / 2) (t' (true, ())) 1 := fun i ↦ by
        have hi : (atom (1, 1) i).1 = 2 := by fin_cases i <;> rfl
        rw [Fintype.sum_equiv (Fin.castOrderIso hi).toEquiv _
          (fun j : Fin 2 ↦ if j = 0 then pinballLoss (1 / 2) (t' (false, ())) 0
            else pinballLoss (1 / 2) (t' (true, ())) 1)
          fun j ↦ by
            have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by have := j.isLt; omega
            rcases hj with hj0 | hj1
            · have hje : j = ⟨0, hi.symm ▸ Nat.zero_lt_two⟩ := Fin.ext hj0
              subst hje
              have hev : (Fin.castOrderIso hi).toEquiv ⟨0, hi.symm ▸ Nat.zero_lt_two⟩ = 0 :=
                Fin.ext rfl
              rw [hev, ite_eq_left rfl]
              fin_cases i <;> simp [atom, cand, u₀, u₁, crtIndivScore_def,
                crtIndivOutcome_apply, μhat]
            · have hje : j = ⟨1, hi.symm ▸ Nat.one_lt_two⟩ := Fin.ext hj1
              subst hje
              have hev : (Fin.castOrderIso hi).toEquiv ⟨1, hi.symm ▸ Nat.one_lt_two⟩ = 1 :=
                Fin.ext rfl
              rw [hev, ite_eq_right (by decide)]
              fin_cases i <;> simp [atom, cand, u₀, u₁, crtIndivScore_def,
                crtIndivOutcome_apply, μhat]]
        rw [Fin.sum_univ_two]; simp
      rw [hs 0, hs 1]
      simp [atom, cand, R]; ring
    have h1 := ht_min (atom (1, 1))
      (fun p ↦ if p.1 then 1 / 8 else t_hat (atom (1, 1)) (false, ()))
    rw [hobj1, hobj1, show t_hat (atom (1, 1)) (true, ()) = 0 from heq ▸ htrue0] at h1
    simp only [↓reduceIte, Bool.false_eq_true] at h1
    rw [show pinballLoss (1 / 2) 0 1 = 1 / 2 by
        rw [pinballLoss_eq_of_le _ _ _ zero_le_one]; norm_num,
      show pinballLoss (1 / 2) (1 / 8) 1 = 7 / 16 by
        rw [pinballLoss_eq_of_le _ _ _ (by norm_num)]; norm_num] at h1; linarith
  have hmap_equiv : ∀ (τ : HierarchicalData 2 (CRTIndividual Bool Unit) →
      HierarchicalData 2 (CRTIndividual Bool Unit)), Measurable τ →
      ∀ e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3, (∀ p, τ (atom p) = atom (e p)) →
      Measure.map τ P = P := fun τ hτ e he ↦ by
    ext s hs; rw [Measure.map_apply hτ hs, hP_eval, hP_eval]; congr 1
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rw [Measure.dirac_apply' _ (hs.preimage hτ), Measure.dirac_apply' _ hs,
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, he p]
    by_cases hp : atom (e p) ∈ s <;> simp [hp]
  have hperm2 : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have hwithin : IsWithinClusterExchangeable P := by
    rw [isWithinClusterExchangeable_def]; intro σ
    let sw : Equiv.Perm (Fin 2) → Equiv.Perm (Fin 3) := fun τ ↦
      if τ = 1 then 1 else Equiv.swap 1 2
    refine hmap_equiv (withinClusterAction σ) (measurable_withinClusterAction σ)
      (Equiv.prodCongr (sw (σ 2 0)) (sw (σ 2 1))) fun ⟨a, b⟩ ↦ funext fun i ↦ ?_
    have hcand : ∀ i' c, (⟨(cand c).1, permAction (σ (cand c).1 i') (cand c).2⟩ :
        ClusterData (CRTIndividual Bool Unit)) = cand (sw (σ 2 i') c) := fun i' c ↦ by
      have hsw2 : ∀ x y : CRTIndividual Bool Unit,
          (⟨2, permAction (Equiv.swap 0 1) ![x, y]⟩ : ClusterData _) = ⟨2, ![y, x]⟩ := fun x y ↦
        Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j <;> simp [permAction_apply]))
      rcases hperm2 (σ 2 i') with h | h
      · fin_cases c <;> simp [cand, sw, h, show σ 1 i' = 1 from Subsingleton.elim _ _]
      · dsimp [sw]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by rw [h]; decide)]; fin_cases c
        · simp [cand, show σ 1 i' = 1 from Subsingleton.elim _ _,
            show Equiv.swap (1 : Fin 3) 2 0 = 0 from by decide]
        · simpa [cand, h, show Equiv.swap (1 : Fin 3) 2 1 = 2 from by decide] using hsw2 u₀ u₁
        · simpa [cand, h, show Equiv.swap (1 : Fin 3) 2 2 = 1 from by decide] using hsw2 u₁ u₀
    rw [withinClusterAction_apply]; fin_cases i <;> simpa [atom] using hcand _ _
  have hbetween : IsBetweenClusterExchangeable P := by
    rw [isBetweenClusterExchangeable_def, isDistInvariant_def]; intro π
    rcases hperm2 π with rfl | rfl
    · simp [show (permAction (1 : Equiv.Perm (Fin 2)) :
        HierarchicalData 2 (CRTIndividual Bool Unit) →
        HierarchicalData 2 (CRTIndividual Bool Unit)) = id from funext permAction_one]
    · exact hmap_equiv (permAction (Equiv.swap 0 1)) (measurable_permAction _)
        (Equiv.prodComm (Fin 3) (Fin 3)) fun ⟨a, b⟩ ↦ by
        funext i; fin_cases i <;> simp [atom, permAction_apply]
  have h_int : ∀ φ : HierarchicalData 2 (CRTIndividual Bool Unit) → ℝ, Integrable φ P := fun φ ↦
    (Finset.sum_induction (fun p ↦ Measure.dirac (atom p)) (fun μ ↦ Integrable φ μ)
      (fun _ _ h₁ h₂ ↦ h₁.add_measure h₂) integrable_zero_measure fun p _ ↦
      integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hR : IsConvexDirDiff R := by
    have heq : R = fun t : Bool × Unit → ℝ ↦
        ∑ x : Bool × Unit, (1 : ℝ) * (t (id x)) ^ 2 := by
      ext t; simp [R, Fintype.sum_prod_type]
    rw [heq]; exact isConvexDirDiff_weightedSqNorm (fun _ ↦ zero_le_one) id
  have ht_within : ∀ σ z, t_hat (withinClusterAction σ z) = t_hat z := fun σ z ↦ by
    dsimp [t_hat]; rw [hobj_within]
  have ht_between : ∀ π z, t_hat (permAction π z) = t_hat z := fun π z ↦ by
    dsimp [t_hat]; rw [hobj_between]
  exact ⟨t_hat, hP_prob, hpos, hhet, ht_nontriv, by simp [f]; norm_num, hR, hwithin, hbetween,
    ht_within, ht_between, fun z _ t ↦ ht_min z t,
    crtIndiv_near_conditional_coverage P hpos μhat false (1 / 2) hR hwithin hbetween
      ht_within ht_between (fun z _ ↦ ht_min z) f (h_int _) (h_int _) (h_int _)⟩

/-- Non-degenerate joint non-vacuity witness for
`crtCluster_near_conditional_coverage_of_hierarchical` where `IsBetweenClusterExchangeable P` holds
while `IsWithinClusterExchangeable P` **strictly fails**, showing that cluster-level CRT does not
require within-cluster exchangeability. -/
theorem exists_crtCluster_joint_witness :
    let uA0 : CRTIndividual ℝ Unit := ((0, 0), (0, ()))
    let uA1 : CRTIndividual ℝ Unit := ((2, 0), (2, ()))
    let uB0 : CRTIndividual ℝ Unit := ((0, 0), (0, ()))
    let uB1 : CRTIndividual ℝ Unit := ((0, 0), (4, ()))
    let cand : Fin 2 → ClusterData (CRTIndividual ℝ Unit) := ![⟨2, ![uA0, uA1]⟩, ⟨2, ![uB0, uB1]⟩]
    let atom : Fin 2 × Fin 2 → HierarchicalData 2 (CRTIndividual ℝ Unit) :=
      fun p ↦ ![cand p.1, cand p.2]
    let P : Measure (HierarchicalData 2 (CRTIndividual ℝ Unit)) :=
      (4 : ℝ≥0∞)⁻¹ • ∑ p : Fin 2 × Fin 2, Measure.dirac (atom p)
    let μhat : Bool → ℝ × Unit → ℝ := fun _ _ ↦ 0
    let R : (ℝ × Unit → ℝ) → ℝ := fun t ↦ (t (1, ())) ^ 2 + (t (2, ())) ^ 2
    let f : ℝ × Unit → ℝ := fun p ↦ if p.1 = 1 then 2 else -1
    let Q := (P.map (clusterSubset (Equiv.refl (Fin 2)).toEmbedding)).map
      (fun z i ↦ crtClusterTotalAvg (z i))
    ∃ t_hat : (Fin 2 → CRTClusterTuple ℝ Unit) → ℝ × Unit → ℝ,
      IsProbabilityMeasure P ∧ IsBetweenClusterExchangeable P ∧
      ¬ IsWithinClusterExchangeable P ∧
      (∀ π : Equiv.Perm (Fin 2), ∀ z, t_hat (permAction π z) = t_hat z) ∧
      (∃ z₁ z₂ : Fin 2 → CRTClusterTuple ℝ Unit, t_hat z₁ ≠ t_hat z₂) ∧
      f (1, ()) ≠ f (2, ()) ∧ IsConvexDirDiff R ∧
      (∀ z, ∀ t : ℝ × Unit → ℝ,
        crtClusterObj μhat true (1 / 2) R z (t_hat z) ≤ crtClusterObj μhat true (1 / 2) R z t) ∧
      |∫ z, f (z (Fin.last 1)).2 *
          (({d : ℝ | d ∈ crtClusterEffectSet μhat false
            (crtClusterOutcome false (z (Fin.last 1))) (t_hat z)
            (z (Fin.last 1)).2}.indicator (fun _ ↦ (1 : ℝ))
              (crtClusterEffect (z (Fin.last 1)))) - (1 - (1 / 2 : ℝ))) ∂Q| ≤
        penaltyError Q R t_hat f +
          ∫ z, (if crtClusterScore μhat (!false) (z (Fin.last 1)) = t_hat z (z (Fin.last 1)).2 then
            |f (z (Fin.last 1)).2| else 0) ∂Q := by
  classical
  intro uA0 uA1 uB0 uB1 cand atom P μhat R f Q
  have hsing := measurableSet_singleton_hier_crt (K := 2) (Z₀ := CRTIndividual ℝ Unit)
  have : MeasurableSingletonClass (HierarchicalData 2 (CRTIndividual ℝ Unit)) := ⟨hsing⟩
  have hP_eval : ∀ S, P S = (4 : ℝ≥0∞)⁻¹ *
      ∑ p : Fin 2 × Fin 2, Measure.dirac (atom p) S := fun S ↦ by
    dsimp [P]; rw [smul_apply, smul_eq_mul, sum_measure_eval_crt]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval]; simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hperm2 : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have hbetween : IsBetweenClusterExchangeable P := by
    rw [isBetweenClusterExchangeable_def, isDistInvariant_def]; intro π
    rcases hperm2 π with rfl | rfl
    · simp [show (permAction (1 : Equiv.Perm (Fin 2)) :
        HierarchicalData 2 (CRTIndividual ℝ Unit) →
        HierarchicalData 2 (CRTIndividual ℝ Unit)) = id from funext permAction_one]
    · ext s hs; rw [Measure.map_apply (measurable_permAction _) hs, hP_eval, hP_eval]; congr 1
      refine Fintype.sum_equiv (Equiv.prodComm (Fin 2) (Fin 2)) _ _ fun ⟨a, b⟩ ↦ ?_
      rw [Measure.dirac_apply' _ (hs.preimage (measurable_permAction _)),
        Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]
      have hsw : permAction (Equiv.swap (0 : Fin 2) 1) (atom (a, b)) = atom (b, a) := by
        funext i; fin_cases i <;> simp [atom, permAction_apply]
      rw [hsw]; by_cases hp : atom (b, a) ∈ s <;> simp [hp]
  have hnot_within : ¬ IsWithinClusterExchangeable P := by
    intro hwithin
    rw [isWithinClusterExchangeable_def] at hwithin
    let σ : (m : ℕ) → Fin 2 → Equiv.Perm (Fin m) := fun m _ ↦
      if h : m = 2 then Equiv.permCongr (Fin.castOrderIso h).toEquiv.symm (Equiv.swap 0 1) else 1
    let bad : Set (HierarchicalData 2 (CRTIndividual ℝ Unit)) :=
      {atom (0, 0), atom (0, 1), atom (1, 0), atom (1, 1)}
    have hbad_meas : MeasurableSet bad :=
      ((hsing _).insert _).insert _ |>.insert _
    have hval := congr_arg (fun μ : Measure _ ↦ μ bad) (hwithin σ)
    rw [Measure.map_apply (measurable_withinClusterAction σ) hbad_meas, hP_eval, hP_eval] at hval
    have hnotmem : withinClusterAction σ (atom (0, 0)) ∉ bad := by
      intro hmem
      have hmem' : withinClusterAction σ (atom (0, 0)) = atom (0, 0) ∨
          withinClusterAction σ (atom (0, 0)) = atom (0, 1) ∨
          withinClusterAction σ (atom (0, 0)) = atom (1, 0) ∨
          withinClusterAction σ (atom (0, 0)) = atom (1, 1) := by
        simpa [bad] using hmem
      have hσ_eq : σ 2 0 = Equiv.swap 0 1 := by
        dsimp [σ]; ext x; fin_cases x <;> decide
      have hσ0 : (σ 2 0)⁻¹ ⟨0, by decide⟩ = ⟨1, by decide⟩ := by rw [hσ_eq]; decide
      have hlhs : (if hc : 0 < (withinClusterAction σ (atom (0, 0)) 0).1 then
          ((withinClusterAction σ (atom (0, 0)) 0).2 ⟨0, hc⟩).1.1 else 99) = 2 := by
        rw [withinClusterAction_apply]
        have hlen : (atom (0, 0) 0).1 = 2 := rfl
        rw [dite_eq_left (by rw [hlen]; decide)]
        change (permAction (σ 2 0) ![uA0, uA1] ⟨0, by decide⟩).1.1 = 2
        rw [permAction_apply, hσ0]; rfl
      rcases hmem' with heq | heq | heq | heq <;>
        have h0 := congr_arg (fun z : HierarchicalData 2 (CRTIndividual ℝ Unit) ↦
          if hc : 0 < (z 0).1 then ((z 0).2 ⟨0, hc⟩).1.1 else 99) heq
      · rw [hlhs] at h0; simp [atom, cand, uA0] at h0
      · rw [hlhs] at h0; simp [atom, cand, uA0] at h0
      · rw [hlhs] at h0; simp [atom, cand, uB0] at h0
      · rw [hlhs] at h0; simp [atom, cand, uB0] at h0
    have hpre_lt :
        ∑ p : Fin 2 × Fin 2, Measure.dirac (atom p) (withinClusterAction σ ⁻¹' bad) ≤ 3 := by
      have hsub : (Finset.univ : Finset (Fin 2 × Fin 2)) =
          insert ((0 : Fin 2), (0 : Fin 2))
            ((Finset.univ : Finset (Fin 2 × Fin 2)).erase ((0 : Fin 2), (0 : Fin 2))) :=
        (Finset.insert_erase (Finset.mem_univ _)).symm
      rw [hsub, Finset.sum_insert (Finset.notMem_erase _ _),
        Measure.dirac_apply' _ (hbad_meas.preimage (measurable_withinClusterAction σ)),
        Set.indicator_of_notMem (Set.mem_preimage.not.mpr hnotmem), zero_add]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun p _ ↦ ?_).trans ?_
      · rw [Measure.dirac_apply' _ (hbad_meas.preimage (measurable_withinClusterAction σ))]
        by_cases hp : atom p ∈ withinClusterAction σ ⁻¹' bad <;> simp [hp]
      · simp [Finset.card_erase_of_mem]
    have hfull : ∑ p : Fin 2 × Fin 2, Measure.dirac (atom p) bad = 4 := by
      have hmem : ∀ p : Fin 2 × Fin 2, atom p ∈ bad := fun ⟨a, b⟩ ↦ by
        fin_cases a <;> fin_cases b <;> simp [bad]
      simp_rw [Measure.dirac_apply' _ hbad_meas, Set.indicator_of_mem (hmem _), Pi.one_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        mul_one]; norm_num
    rw [hfull] at hval
    have hle4 : ((4 : ℝ≥0∞)⁻¹ * 4) ≤ (4 : ℝ≥0∞)⁻¹ * 3 := by
      rw [← hval]
      exact mul_le_mul_right hpre_lt (4 : ℝ≥0∞)⁻¹
    have hlt34 : (4 : ℝ≥0∞)⁻¹ * 3 < (4 : ℝ≥0∞)⁻¹ * 4 :=
      ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (by norm_num : (3 : ℝ≥0∞) < 4)
    exact not_le_of_gt hlt34 hle4
  have hex_min : ∀ z : Fin 2 → CRTClusterTuple ℝ Unit, ∃ t₀ : ℝ × Unit → ℝ,
      ∀ t : ℝ × Unit → ℝ, crtClusterObj μhat true (1 / 2) R z t₀ ≤
        crtClusterObj μhat true (1 / 2) R z t := fun z ↦ by
    let S : Finset (ℝ × Unit) := {(1, ()), (2, ()), (z 0).2, (z 1).2}
    let F : (↥S → ℝ) → ℝ := fun u ↦ crtClusterObj μhat true (1 / 2) R z
      fun p ↦ if h : p ∈ S then u ⟨p, h⟩ else 0
    have hR_proj : ∀ t : ℝ × Unit → ℝ,
        R (fun p ↦ if p ∈ S then t p else 0) = R t := fun t ↦ by
      dsimp only [R]
      have h1 : (1, ()) ∈ S := Finset.mem_insert_self _ _
      have h2 : (2, ()) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      simp [h1, h2]
    have hobj_proj : ∀ t : ℝ × Unit → ℝ,
        crtClusterObj μhat true (1 / 2) R z (fun p ↦ if p ∈ S then t p else 0) =
          crtClusterObj μhat true (1 / 2) R z t := fun t ↦ by
      rw [crtClusterObj_def, crtClusterObj_def, hR_proj]
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (z i).2 ∈ S := by
        fin_cases i
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      simp [hi]
    have hcont : Continuous F := by
      have h1 : (1, ()) ∈ S := Finset.mem_insert_self _ _
      have h2 : (2, ()) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hz0 : (z 0).2 ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hz1 : (z 1).2 ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hFeq : F = fun u : ↥S → ℝ ↦
          (1 / (1 + 1 : ℝ)) *
            (pinballLoss (1 / 2) (u ⟨(z 0).2, hz0⟩) (crtClusterScore μhat true (z 0)) +
             pinballLoss (1 / 2) (u ⟨(z 1).2, hz1⟩) (crtClusterScore μhat true (z 1))) +
            ((u ⟨(1, ()), h1⟩) ^ 2 + (u ⟨(2, ()), h2⟩) ^ 2) := by
        ext u
        dsimp only [F, R]; rw [crtClusterObj_def, Fin.sum_univ_two]
        simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left hz0, dite_eq_left hz1]
        push_cast; rfl
      rw [hFeq]; simp_rw [pinballLoss_def]; fun_prop
    let M0 : ℝ := max |crtClusterScore μhat true (z 0)| |crtClusterScore μhat true (z 1)| + 1
    let clamp : ℝ → ℝ := fun r ↦ max (-M0) (min M0 r)
    have hclamp_pin : ∀ (r s : ℝ), |s| < M0 →
        pinballLoss (1 / 2) (clamp r) s ≤ pinballLoss (1 / 2) r s := fun r s hs ↦ by
      have hM0_lt : -M0 < s ∧ s < M0 := abs_lt.mp hs
      rcases le_total (-M0) r with hl | hl
      · rcases le_total r M0 with hu | hu
        · simp [clamp, max_eq_right hl, min_eq_right hu]
        · have hc : clamp r = M0 := by
            dsimp [clamp]; rw [min_eq_left hu, max_eq_right (by linarith [hM0_lt.1, hM0_lt.2])]
          rw [hc, pinballLoss_eq_of_ge _ _ _ hM0_lt.2.le,
            pinballLoss_eq_of_ge _ _ _ (hM0_lt.2.le.trans hu)]
          nlinarith
      · have hc : clamp r = -M0 := by
          dsimp [clamp]; rw [min_eq_right (by linarith [hM0_lt.1, hM0_lt.2]), max_eq_left hl]
        rw [hc, pinballLoss_eq_of_le _ _ _ hM0_lt.1.le,
          pinballLoss_eq_of_le _ _ _ (hl.trans hM0_lt.1.le)]
        nlinarith
    have hclamp_sq : ∀ r : ℝ, (clamp r) ^ 2 ≤ r ^ 2 := fun r ↦ by
      have hM0_pos : 0 ≤ M0 := by positivity
      have habs : |clamp r| ≤ |r| := by
        dsimp [clamp]
        rcases le_total (-M0) r with hl | hl
        · rcases le_total r M0 with hu | hu
          · rw [min_eq_right hu, max_eq_right hl]
          · rw [min_eq_left hu, max_eq_right (by linarith), abs_of_nonneg hM0_pos,
              abs_of_nonneg (hM0_pos.trans hu)]; exact hu
        · rw [min_eq_right (by linarith), max_eq_left hl, abs_neg, abs_of_nonneg hM0_pos,
            abs_of_nonpos (hl.trans (by linarith))]; linarith
      exact sq_le_sq.mpr habs
    have hF_clamp : ∀ t : ℝ × Unit → ℝ,
        crtClusterObj μhat true (1 / 2) R z (fun p ↦ clamp (t p)) ≤
          crtClusterObj μhat true (1 / 2) R z t := fun t ↦ by
      rw [crtClusterObj_def, crtClusterObj_def]
      refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (by positivity)) ?_
      · exact hclamp_pin _ _ (lt_add_of_le_of_pos (by
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _) one_pos)
      · exact add_le_add (hclamp_sq _) (hclamp_sq _)
    have hM0_pos : 0 ≤ M0 := by positivity
    have hcomp : IsCompact {u : ↥S → ℝ | ∀ p : ↥S, u p ∈ Set.Icc (-M0) M0} := by
      have heq : {u : ↥S → ℝ | ∀ p : ↥S, u p ∈ Set.Icc (-M0) M0} =
          Set.pi Set.univ fun _ : ↥S ↦ Set.Icc (-M0) M0 := by
        ext u; simp [Pi.le_def, forall_and]
      rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hne_comp : ({u : ↥S → ℝ | ∀ p : ↥S, u p ∈ Set.Icc (-M0) M0}).Nonempty :=
      ⟨fun _ ↦ 0, fun _ ↦ ⟨by linarith, hM0_pos⟩⟩
    obtain ⟨u₀, _, hu₀⟩ := hcomp.exists_isMinOn hne_comp hcont.continuousOn
    refine ⟨fun p ↦ if h : p ∈ S then u₀ ⟨p, h⟩ else 0, fun t ↦ ?_⟩
    refine le_trans ?_ (hF_clamp t)
    rw [← hobj_proj (fun p ↦ clamp (t p))]
    let u_t : ↥S → ℝ := fun p ↦ clamp (t p.1)
    have hu_t_mem : u_t ∈ {u : ↥S → ℝ | ∀ p : ↥S, u p ∈ Set.Icc (-M0) M0} := fun p ↦ by
      dsimp only [u_t, clamp]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hmin_u := hu₀ hu_t_mem
    dsimp only [F] at hmin_u
    have hu_eq : (fun p : ℝ × Unit ↦ if p ∈ S then clamp (t p) else 0) =
        fun p : ℝ × Unit ↦ if h : p ∈ S then u_t ⟨p, h⟩ else 0 := by
      ext p; by_cases hp : p ∈ S <;> simp [hp, u_t]
    rwa [hu_eq]
  let t_hat : (Fin 2 → CRTClusterTuple ℝ Unit) → ℝ × Unit → ℝ := fun z ↦
    if h : ∃ t₀ : ℝ × Unit → ℝ, ∀ t, crtClusterObj μhat true (1 / 2) R z t₀ ≤
        crtClusterObj μhat true (1 / 2) R z t then Classical.choose h else 0
  have ht_min : ∀ z t, crtClusterObj μhat true (1 / 2) R z (t_hat z) ≤
      crtClusterObj μhat true (1 / 2) R z t := fun z t ↦ by
    dsimp only [t_hat]; split_ifs with h
    · exact Classical.choose_spec h t
    · exact absurd (hex_min z) h
  have hobj_inv : ∀ (π : Equiv.Perm (Fin 2)) (z : Fin 2 → CRTClusterTuple ℝ Unit),
      crtClusterObj μhat true (1 / 2) R (permAction π z) =
        crtClusterObj μhat true (1 / 2) R z := fun π z ↦ by
    ext t; rw [crtClusterObj_def, crtClusterObj_def]; congr 2
    exact Fintype.sum_equiv π⁻¹ _ _ fun i ↦ by rw [permAction_apply]
  have ht_inv : ∀ π : Equiv.Perm (Fin 2), ∀ z, t_hat (permAction π z) = t_hat z := fun π z ↦ by
    dsimp [t_hat]; rw [hobj_inv]
  have ht_nontriv : ∃ z₁ z₂ : Fin 2 → CRTClusterTuple ℝ Unit, t_hat z₁ ≠ t_hat z₂ := by
    let z₁ : Fin 2 → CRTClusterTuple ℝ Unit := fun _ ↦ ((0, 0), (1, ()))
    let z₂ : Fin 2 → CRTClusterTuple ℝ Unit := fun _ ↦ ((1, 0), (1, ()))
    refine ⟨z₁, z₂, fun heq ↦ ?_⟩
    have hobj1 : ∀ t' : ℝ × Unit → ℝ, crtClusterObj μhat true (1 / 2) R z₁ t' =
        pinballLoss (1 / 2) (t' (1, ())) 0 + ((t' (1, ())) ^ 2 + (t' (2, ())) ^ 2) := fun t' ↦ by
      rw [crtClusterObj_def, Fin.sum_univ_two]
      simp [z₁, crtClusterScore_def, crtClusterOutcome_apply, μhat, R]; ring
    have h1 := ht_min z₁ fun p ↦ if p = (1, ()) then 0 else t_hat z₁ p
    rw [hobj1, hobj1] at h1
    simp only [↓reduceIte, show ((2 : ℝ), ()) ≠ ((1 : ℝ), ()) by norm_num, pinballLoss_self] at h1
    have h0_le : t_hat z₁ (1, ()) = 0 := by
      have hp0 := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) (t_hat z₁ (1, ())) 0
      have hx2 : (t_hat z₁ (1, ())) ^ 2 = 0 := by
        nlinarith [sq_nonneg (t_hat z₁ (1, ()))]
      exact sq_eq_zero_iff.mp hx2
    have hobj2 : ∀ t' : ℝ × Unit → ℝ, crtClusterObj μhat true (1 / 2) R z₂ t' =
        pinballLoss (1 / 2) (t' (1, ())) 1 + ((t' (1, ())) ^ 2 + (t' (2, ())) ^ 2) := fun t' ↦ by
      rw [crtClusterObj_def, Fin.sum_univ_two]
      simp [z₂, crtClusterScore_def, crtClusterOutcome_apply, μhat, R]; ring
    have h2 := ht_min z₂ fun p ↦ if p = (1, ()) then 1 / 8 else t_hat z₂ p
    rw [hobj2, hobj2, show t_hat z₂ (1, ()) = 0 from heq ▸ h0_le] at h2
    simp only [↓reduceIte, show ((2 : ℝ), ()) ≠ ((1 : ℝ), ()) by norm_num] at h2
    rw [show pinballLoss (1 / 2) 0 1 = 1 / 2 by
        rw [pinballLoss_eq_of_le _ _ _ zero_le_one]; norm_num,
      show pinballLoss (1 / 2) (1 / 8) 1 = 7 / 16 by
        rw [pinballLoss_eq_of_le _ _ _ (by norm_num)]; norm_num] at h2; linarith
  have hR : IsConvexDirDiff R := by
    have heq : R = fun t : ℝ × Unit → ℝ ↦
        ∑ i : Fin 2, (1 : ℝ) * (t (![(1, ()), (2, ())] i)) ^ 2 := by
      ext t; rw [Fin.sum_univ_two]; simp [R]
    rw [heq]; exact isConvexDirDiff_weightedSqNorm (fun _ ↦ zero_le_one) ![(1, ()), (2, ())]
  have hagg_meas : Measurable (fun z : HierarchicalData 2 (CRTIndividual ℝ Unit) ↦
      fun i : Fin 2 ↦ crtClusterTotalAvg (z i)) :=
    Measurable.of_eval fun i ↦ measurable_crtClusterTotalAvg.comp (measurable_pi_apply i)
  have hmapQ : ∀ φ : (Fin 2 → CRTClusterTuple ℝ Unit) → ℝ, Integrable φ Q := fun φ ↦ by
    let ψ : HierarchicalData 2 (CRTIndividual ℝ Unit) → (Fin 2 → CRTClusterTuple ℝ Unit) :=
      (fun z i ↦ crtClusterTotalAvg (z i)) ∘ clusterSubset (Equiv.refl (Fin 2)).toEmbedding
    have hψ_meas : Measurable ψ := hagg_meas.comp (measurable_clusterSubset _)
    have hQ_eq : Q = P.map ψ := by
      dsimp only [Q, ψ]; rw [Measure.map_map hagg_meas (measurable_clusterSubset _)]
    have hQ_eq' : Q = (4 : ℝ≥0∞)⁻¹ • ∑ p : Fin 2 × Fin 2, Measure.dirac (ψ (atom p)) := by
      rw [hQ_eq]; ext s hs
      rw [Measure.map_apply hψ_meas hs, hP_eval, smul_apply, smul_eq_mul, sum_measure_eval_crt]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Measure.dirac_apply' _ (hs.preimage hψ_meas), Measure.dirac_apply' _ hs,
        Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]
      by_cases hp : ψ (atom p) ∈ s <;> simp [hp]
    rw [hQ_eq']
    exact (Finset.sum_induction (fun p ↦ Measure.dirac (ψ (atom p)))
      (fun μ ↦ Integrable φ μ) (fun _ _ h₁ h₂ ↦ h₁.add_measure h₂) integrable_zero_measure
      fun p _ ↦ integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  exact ⟨t_hat, hP_prob, hbetween, hnot_within, ht_inv, ht_nontriv, by simp [f]; norm_num, hR,
    ht_min, crtCluster_near_conditional_coverage_of_hierarchical P hbetween
      (Equiv.refl (Fin 2)).toEmbedding μhat false (1 / 2) hR ht_inv ht_min f
      (hmapQ _) (hmapQ _) (hmapQ _)⟩

end Papers.arxiv_2605_17934

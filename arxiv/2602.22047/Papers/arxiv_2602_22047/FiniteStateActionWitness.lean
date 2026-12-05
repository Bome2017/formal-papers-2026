module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.FiniteStateActionBvM

import Papers.arxiv_2602_22047.NonVacuityWitness

/-!
# Finite State-Action Non-Vacuity Witness for Contextual SOC and BvM

Explicit non-degenerate 2-state, 2-action, 2-context witness
(`exists_finite_state_action_bvm_nonvacuous_witness`) for Johannes Milz, Alexander Shapiro, and
Enlu Zhou, *Stochastic Optimal Control with Side Information and Bayesian Learning*
(`arXiv:2602.22047v2`), verifying that every hypothesis AND the conclusions of both
`prop_finite_state_action_asymptotic_expansion` and `bvm_contextual_optimal_value_of_finite` are
jointly satisfied under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_22047.exists_finite_state_action_bvm_nonvacuous_witness`: joint
  intended-domain non-vacuity witness on $\mathcal{X} = \mathcal{U} = \{0, e_1\} \subset
  \mathbb{R}$, $\mathcal{H} = \{0, 1\}$, $\Theta = [-2, 2]$, and $\Xi = \mathbb{R}$.

## Source correspondence

Intended-domain non-vacuity verification supporting
`\label{prop:finite-state-action-asymptotic-expansion}` and
`\label{thm:BvM-contextual-optimal-value}` in
`ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Finite State-Action Model Components and Regularity -/

section FiniteWitnessModel

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

private def X_fin : Set E1 := {0, wUnit1}

private def U_fin : Set E1 := {0, wUnit1}

private def F_fin (x u ξ : E1) : E1 := if ξ.ofLp 0 ≤ 0 then x else u

private def c_fin (x u ξ : E1) : ℝ :=
  (u.ofLp 0) ^ 2 / (1 + (u.ofLp 0) ^ 2) + (1 / 4) * (x.ofLp 0) ^ 2 +
    (1 / 4) * Real.sin (ξ.ofLp 0)

private def x0_fin : ↑X_fin := ⟨0, Set.mem_insert 0 _⟩

private def x1_fin : ↑X_fin := ⟨wUnit1, Set.mem_insert_of_mem 0 (Set.mem_singleton _)⟩

private def u0_fin : ↑U_fin := ⟨0, Set.mem_insert 0 _⟩

private def u1_fin : ↑U_fin := ⟨wUnit1, Set.mem_insert_of_mem 0 (Set.mem_singleton _)⟩

private def piStar_fin : ↑X_fin → Fin 2 → ↑U_fin := fun _ _ ↦ u0_fin

private lemma zero_ne_wUnit1 : (0 : E1) ≠ wUnit1 := fun h ↦ by
  have h0 := congrArg (fun v : E1 ↦ v.ofLp 0) h
  simp at h0

private lemma X_fin_finite : X_fin.Finite := (Set.finite_singleton wUnit1).insert 0

private lemma U_fin_finite : U_fin.Finite := (Set.finite_singleton wUnit1).insert 0

private lemma X_fin_nontrivial : Nontrivial ↑X_fin :=
  ⟨⟨x0_fin, x1_fin, fun h ↦ zero_ne_wUnit1 (congrArg Subtype.val h)⟩⟩

private lemma U_fin_nontrivial : Nontrivial ↑U_fin :=
  ⟨⟨u0_fin, u1_fin, fun h ↦ zero_ne_wUnit1 (congrArg Subtype.val h)⟩⟩

private lemma eq_x0_or_x1 (x : ↑X_fin) : x = x0_fin ∨ x = x1_fin := by
  rcases x.2 with hx | hx
  · left; exact Subtype.ext hx
  · right; exact Subtype.ext hx

private lemma eq_u0_or_u1 (u : ↑U_fin) : u = u0_fin ∨ u = u1_fin := by
  rcases u.2 with hu | hu
  · left; exact Subtype.ext hu
  · right; exact Subtype.ext hu

private lemma F_fin_mem :
    ∀ x ∈ X_fin, ∀ u ∈ U_fin, ∀ ξ ∈ (Set.univ : Set E1), F_fin x u ξ ∈ X_fin := by
  intro x hx u hu ξ _
  dsimp only [F_fin]
  split_ifs
  · exact hx
  · exact hu

private lemma c_fin_abs_le :
    ∀ x ∈ X_fin, ∀ u ∈ U_fin, ∀ ξ ∈ (Set.univ : Set E1), |c_fin x u ξ| ≤ (3 / 2 : ℝ) := by
  intro x hx u _ ξ _
  have hu1 : 0 ≤ (u.ofLp 0) ^ 2 / (1 + (u.ofLp 0) ^ 2) := by positivity
  have hu2 : (u.ofLp 0) ^ 2 / (1 + (u.ofLp 0) ^ 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [sq_nonneg (u.ofLp 0)])
  have hx2 : (x.ofLp 0) ^ 2 ≤ 1 := by
    rcases hx with rfl | hx
    · simp
    · rw [Set.mem_singleton_iff.mp hx, wUnit1_apply]; norm_num
  have hsin := Real.abs_sin_le_one (ξ.ofLp 0)
  have h1 : |(u.ofLp 0) ^ 2 / (1 + (u.ofLp 0) ^ 2) + (1 / 4) * (x.ofLp 0) ^ 2| ≤ 5 / 4 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h2 : |(1 / 4 : ℝ) * Real.sin (ξ.ofLp 0)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  dsimp only [c_fin]
  linarith [abs_add_le ((u.ofLp 0) ^ 2 / (1 + (u.ofLp 0) ^ 2) + (1 / 4) * (x.ofLp 0) ^ 2)
    ((1 / 4 : ℝ) * Real.sin (ξ.ofLp 0))]

private lemma hc_fin_joint :
    Measurable (fun q_p : E1 × E1 × E1 ↦ c_fin q_p.1 q_p.2.1 q_p.2.2) := by
  have hu : Continuous fun q_p : E1 × E1 × E1 ↦ (q_p.2.1.ofLp 0) :=
    p0.continuous.comp (continuous_fst.comp continuous_snd)
  have hx : Continuous fun q_p : E1 × E1 × E1 ↦ (q_p.1.ofLp 0) :=
    p0.continuous.comp continuous_fst
  have hxi : Continuous fun q_p : E1 × E1 × E1 ↦ (q_p.2.2.ofLp 0) :=
    p0.continuous.comp (continuous_snd.comp continuous_snd)
  have hcont : Continuous (fun q_p : E1 × E1 × E1 ↦ c_fin q_p.1 q_p.2.1 q_p.2.2) :=
    (((hu.pow 2).div (continuous_const.add (hu.pow 2))
        fun q_p ↦ (by positivity : 0 < 1 + (q_p.2.1.ofLp 0) ^ 2).ne').add
      (continuous_const.mul (hx.pow 2))).add (continuous_const.mul (Real.continuous_sin.comp hxi))
  exact hcont.measurable

private lemma hc_fin_meas (x u : E1) : Measurable fun ξ ↦ c_fin x u ξ :=
  measurable_const.add
    (measurable_const.mul (Real.continuous_sin.measurable.comp p0.continuous.measurable))

private lemma hF_fin_joint :
    Measurable (fun q_p : E1 × E1 × E1 ↦ F_fin q_p.1 q_p.2.1 q_p.2.2) :=
  Measurable.ite
    (measurableSet_Iic.preimage
      (p0.continuous.measurable.comp (measurable_snd.comp measurable_snd)))
    measurable_fst (measurable_fst.comp measurable_snd)

private lemma hF_fin_meas (x u : E1) : Measurable fun ξ ↦ F_fin x u ξ :=
  Measurable.ite (measurableSet_Iic.preimage p0.continuous.measurable)
    measurable_const measurable_const

private lemma wF_joint (h : Fin 2) : Measurable (Function.uncurry (wF h)) := by
  rw [show Function.uncurry (wF h) = fun q_p ↦
      ProbabilityTheory.gaussianPDFReal ((wCtx h).ofLp 0 * q_p.1.ofLp 0) 1 (q_p.2.ofLp 0) from
    funext fun q_p ↦ wF_eq_gaussianPDFReal h q_p.1 q_p.2]
  simp_rw [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one]
  have hm : Continuous (fun q_p : E1 × E1 ↦ q_p.2.ofLp 0 - (wCtx h).ofLp 0 * q_p.1.ofLp 0) :=
    (p0.continuous.comp continuous_snd).sub
      (continuous_const.mul (p0.continuous.comp continuous_fst))
  exact (continuous_const.mul (Real.continuous_exp.comp (((hm.pow 2).neg).div_const 2))).measurable

end FiniteWitnessModel

/-! ### 2. Bellman Optimality and Policy Uniqueness for the Finite Witness -/

section FiniteBellmanOptimality

private def VStar_fin (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ) :
    BoundedContextFun (↑X_fin) (Fin 2) :=
  let _ : Finite ↑X_fin := X_fin_finite
  optValue c_fin F_fin F_fin_mem MeasurableSet.univ wVarpi hw wQ hq (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) c_fin_abs_le hc_fin_meas hF_fin_meas
    ⟨0, Set.mem_insert 0 _⟩
    (measurable_bellmanInf_of_finite X_fin_finite Set.univ c_fin F_fin F_fin_mem wVarpi wQ (1 / 2))

private lemma bellmanActionVal_add_le_of_stageContinuation_le
    (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (V : BoundedContextFun (↑X_fin) (Fin 2))
    (x₁ x₂ : ↑X_fin) (h : Fin 2) (u₁ u₂ : ↑U_fin) (d : ℝ)
    (h_le : ∀ ξ : E1,
      stageContinuation (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi (1 / 2) V x₁ h u₁ ξ + d ≤
      stageContinuation (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi (1 / 2) V x₂ h u₂ ξ) :
    bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) V x₁ h u₁ + d ≤
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) V x₂ h u₂ := by
  have hint1 := integrableOn_stageContinuation_mul_density F_fin_mem MeasurableSet.univ
    hc_fin_meas hF_fin_meas hw (γ := 1 / 2) (C := 3 / 2) (by norm_num) c_fin_abs_le
    (hq.1 h) (hq.2.1 h) (hq.2.2 h) V x₁ h u₁
  have hint2 := integrableOn_stageContinuation_mul_density F_fin_mem MeasurableSet.univ
    hc_fin_meas hF_fin_meas hw (γ := 1 / 2) (C := 3 / 2) (by norm_num) c_fin_abs_le
    (hq.1 h) (hq.2.1 h) (hq.2.2 h) V x₂ h u₂
  have hd_int : IntegrableOn (fun ξ ↦ d * wQ h ξ) Set.univ volume :=
    (integrable_of_integral_eq_one (hq.2.2 h)).const_mul d
  have hsum_int : IntegrableOn (fun ξ ↦
      stageContinuation (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi (1 / 2) V x₁ h u₁ ξ *
        wQ h ξ + d * wQ h ξ) Set.univ volume :=
    (hint1.add hd_int).congr_fun (fun _ _ ↦ rfl) MeasurableSet.univ
  have hmono : ∫ ξ in (Set.univ : Set E1),
      (stageContinuation (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi (1 / 2) V x₁ h u₁ ξ *
        wQ h ξ + d * wQ h ξ) ≤
      ∫ ξ in (Set.univ : Set E1),
        stageContinuation (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi (1 / 2) V x₂ h u₂ ξ *
          wQ h ξ := by
    refine setIntegral_mono_on hsum_int hint2 MeasurableSet.univ fun ξ _ ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h_le ξ) (hq.2.1 h ξ)
  have hadd : ∫ ξ in (Set.univ : Set E1),
      (stageContinuation (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi (1 / 2) V x₁ h u₁ ξ *
        wQ h ξ + d * wQ h ξ) =
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) V x₁ h u₁ + d := by
    rw [integral_add hint1 hd_int, bellmanActionVal_def, integral_const_mul, hq.2.2 h, mul_one]
  simpa only [hadd, bellmanActionVal_def] using hmono

private lemma bddBelow_bellmanActionVal_fin
    (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (V : BoundedContextFun (↑X_fin) (Fin 2)) (x : ↑X_fin) (h : Fin 2) :
    BddBelow (Set.range fun u : ↑U_fin ↦
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) V x h u) := by
  refine ⟨-(3 / 2 + (1 / 2) * ‖V.1‖), ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (abs_le.mp (abs_bellmanActionVal_le F_fin_mem hw hq (by norm_num) c_fin_abs_le V x h u)).1

private lemma VStar_x0_le_VStar_x1
    (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ) :
    ∀ h : Fin 2, (VStar_fin hw hq).1 (DiscreteSpace.mk (x0_fin, h)) ≤
      (VStar_fin hw hq).1 (DiscreteSpace.mk (x1_fin, h)) := by
  have _ : Finite ↑X_fin := X_fin_finite
  have _ : Nonempty ↑U_fin := ⟨u0_fin⟩
  let hT_meas := measurable_bellmanInf_of_finite X_fin_finite Set.univ c_fin F_fin F_fin_mem
    wVarpi wQ (1 / 2)
  let VStar := VStar_fin hw hq
  have hfix : ∀ x : ↑X_fin, ∀ h : Fin 2, VStar.1 (DiscreteSpace.mk (x, h)) = ⨅ u : ↑U_fin,
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) VStar x h u :=
    fun x h ↦ by
      have hfp := congrArg (fun W : BoundedContextFun (↑X_fin) (Fin 2) ↦
        W.1 (DiscreteSpace.mk (x, h))) (bellmanOp_optValue c_fin F_fin F_fin_mem MeasurableSet.univ
          wVarpi hw wQ hq (1 / 2) (3 / 2) (by norm_num) (by norm_num) c_fin_abs_le hc_fin_meas
          hF_fin_meas ⟨0, Set.mem_insert 0 _⟩ hT_meas)
      dsimp only [VStar, VStar_fin] at *
      exact hfp.symm.trans (bellmanOp_apply c_fin F_fin F_fin_mem wVarpi hw wQ hq (1 / 2) (3 / 2)
        (by norm_num) c_fin_abs_le ⟨0, Set.mem_insert 0 _⟩ hT_meas _ (DiscreteSpace.mk (x, h)))
  let d : Fin 2 → ℝ := fun h ↦
    VStar.1 (DiscreteSpace.mk (x1_fin, h)) - VStar.1 (DiscreteSpace.mk (x0_fin, h))
  let m : ℝ := min (d 0) (d 1)
  let m₀ : ℝ := min m 0
  have hm₀_le_zero : m₀ ≤ 0 := min_le_right m 0
  have hm₀_le_diff : ∀ x' : ↑X_fin, ∀ h' : Fin 2,
      m₀ ≤ VStar.1 (DiscreteSpace.mk (x', h')) - VStar.1 (DiscreteSpace.mk (x0_fin, h')) := by
    intro x' h'
    rcases eq_x0_or_x1 x' with rfl | rfl
    · simpa using hm₀_le_zero
    · exact (min_le_left m 0).trans
        (by fin_cases h' <;> [exact min_le_left _ _; exact min_le_right _ _])
  have h_step : ∀ h : Fin 2, 1 / 4 + (1 / 2) * m₀ ≤ d h := by
    intro h
    have h_u : ∀ u : ↑U_fin,
        bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) VStar
          x0_fin h u0_fin + (1 / 4 + (1 / 2) * m₀) ≤
        bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) VStar
          x1_fin h u := fun u ↦ by
      refine bellmanActionVal_add_le_of_stageContinuation_le hw hq VStar x0_fin x1_fin h u0_fin u
        (1 / 4 + (1 / 2) * m₀) fun ξ ↦ ?_
      simp only [stageContinuation_def, nextState_of_mem F_fin_mem _ _ (Set.mem_univ ξ)]
      have h_nx0 : (⟨F_fin x0_fin.1 u0_fin.1 ξ,
          F_fin_mem x0_fin.1 x0_fin.2 u0_fin.1 u0_fin.2 ξ (Set.mem_univ ξ)⟩ : ↑X_fin) = x0_fin :=
        Subtype.ext (by simp [F_fin, x0_fin, u0_fin])
      rw [h_nx0]
      have h_c : c_fin x0_fin.1 u0_fin.1 ξ + 1 / 4 ≤ c_fin x1_fin.1 u.1 ξ := by
        simp only [c_fin, x0_fin, u0_fin, x1_fin, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, add_zero, wUnit1_apply, one_pow, mul_one]
        have hu_nn : 0 ≤ (u.1.ofLp 0) ^ 2 / (1 + (u.1.ofLp 0) ^ 2) := by positivity
        linarith
      have h_v : (1 / 2 : ℝ) * m₀ ≤
          (1 / 2 : ℝ) * ∑ h' : Fin 2, wVarpi h h' * VStar.1 (DiscreteSpace.mk
            (⟨F_fin x1_fin.1 u.1 ξ, F_fin_mem x1_fin.1 x1_fin.2 u.1 u.2 ξ (Set.mem_univ ξ)⟩, h')) -
          (1 / 2 : ℝ) * ∑ h' : Fin 2, wVarpi h h' * VStar.1 (DiscreteSpace.mk (x0_fin, h')) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (m₀ : ℝ) = ∑ h' : Fin 2, wVarpi h h' * m₀ := by
              rw [← Finset.sum_mul, hw.2 h, one_mul]
          _ ≤ ∑ h' : Fin 2, wVarpi h h' *
                (VStar.1 (DiscreteSpace.mk (⟨F_fin x1_fin.1 u.1 ξ,
                  F_fin_mem x1_fin.1 x1_fin.2 u.1 u.2 ξ (Set.mem_univ ξ)⟩, h')) -
                VStar.1 (DiscreteSpace.mk (x0_fin, h'))) :=
              Finset.sum_le_sum fun h' _ ↦ mul_le_mul_of_nonneg_left (hm₀_le_diff _ h') (hw.1 h h')
          _ = _ := Finset.sum_congr rfl fun h' _ ↦ by ring
      linarith
    have hV0_le : VStar.1 (DiscreteSpace.mk (x0_fin, h)) ≤
        bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) VStar
          x0_fin h u0_fin := by
      rw [hfix x0_fin h]
      exact ciInf_le (bddBelow_bellmanActionVal_fin hw hq VStar x0_fin h) u0_fin
    have h_inf : VStar.1 (DiscreteSpace.mk (x0_fin, h)) + (1 / 4 + (1 / 2) * m₀) ≤
        VStar.1 (DiscreteSpace.mk (x1_fin, h)) := by
      rw [hfix x1_fin h]
      exact le_ciInf fun u ↦ (add_le_add_left hV0_le _).trans (h_u u)
    dsimp only [d]; linarith
  have hm_ge : 1 / 4 + (1 / 2) * m₀ ≤ m := le_min (h_step 0) (h_step 1)
  have hm_nonneg : 0 ≤ m := by
    by_contra hm_neg
    have hlt : m < 0 := lt_of_not_ge hm_neg
    have hm₀_eq : m₀ = m := min_eq_left hlt.le
    rw [hm₀_eq] at hm_ge
    linarith
  intro h
  have hdh : 0 ≤ d h :=
    hm_nonneg.trans (by fin_cases h <;> [exact min_le_left _ _; exact min_le_right _ _])
  dsimp only [d] at hdh
  linarith

private lemma bellmanActionVal_u0_add_half_le_u1
    (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ) :
    ∀ (x : ↑X_fin) (h : Fin 2),
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2)
          (VStar_fin hw hq) x h u0_fin + 1 / 2 ≤
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2)
          (VStar_fin hw hq) x h u1_fin := by
  intro x h
  let VStar := VStar_fin hw hq
  have hV_mono := VStar_x0_le_VStar_x1 hw hq
  refine bellmanActionVal_add_le_of_stageContinuation_le hw hq VStar x x h u0_fin u1_fin
    (1 / 2) fun ξ ↦ ?_
  simp only [stageContinuation_def, nextState_of_mem F_fin_mem _ _ (Set.mem_univ ξ)]
  have hc_eq : c_fin x.1 u0_fin.1 ξ + 1 / 2 = c_fin x.1 u1_fin.1 ξ := by
    simp only [c_fin, u0_fin, u1_fin, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, zero_add, wUnit1_apply, one_pow]
    ring
  have hsum_le : ∑ h' : Fin 2, wVarpi h h' * VStar.1 (DiscreteSpace.mk (⟨F_fin x.1 u0_fin.1 ξ,
      F_fin_mem x.1 x.2 u0_fin.1 u0_fin.2 ξ (Set.mem_univ ξ)⟩, h')) ≤
      ∑ h' : Fin 2, wVarpi h h' * VStar.1 (DiscreteSpace.mk (⟨F_fin x.1 u1_fin.1 ξ,
        F_fin_mem x.1 x.2 u1_fin.1 u1_fin.2 ξ (Set.mem_univ ξ)⟩, h')) := by
    refine Finset.sum_le_sum fun h' _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 h h')
    by_cases hξ : ξ.ofLp 0 ≤ 0
    · have heq : (⟨F_fin x.1 u0_fin.1 ξ,
          F_fin_mem x.1 x.2 u0_fin.1 u0_fin.2 ξ (Set.mem_univ ξ)⟩ : ↑X_fin) =
          ⟨F_fin x.1 u1_fin.1 ξ, F_fin_mem x.1 x.2 u1_fin.1 u1_fin.2 ξ (Set.mem_univ ξ)⟩ :=
        Subtype.ext (by simp [F_fin, hξ])
      rw [heq]
    · have hx0 : (⟨F_fin x.1 u0_fin.1 ξ,
          F_fin_mem x.1 x.2 u0_fin.1 u0_fin.2 ξ (Set.mem_univ ξ)⟩ : ↑X_fin) = x0_fin :=
        Subtype.ext (by simp [F_fin, hξ, u0_fin, x0_fin])
      have hx1 : (⟨F_fin x.1 u1_fin.1 ξ,
          F_fin_mem x.1 x.2 u1_fin.1 u1_fin.2 ξ (Set.mem_univ ξ)⟩ : ↑X_fin) = x1_fin :=
        Subtype.ext (by simp [F_fin, hξ, u1_fin, x1_fin])
      rw [hx0, hx1]
      exact hV_mono h'
  linarith

private lemma fin_bellman_and_bvm (p : E1 → ℝ) (hp_meas : Measurable p)
    (hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4) (hp_nonneg : ∀ θ, 0 ≤ p θ) :
    let _ : Finite ↑X_fin := X_fin_finite
    let _ : Finite ↑U_fin := U_fin_finite
    Measurable (fun q_p : E1 × E1 × E1 ↦ c_fin q_p.1 q_p.2.1 q_p.2.2) ∧
      Measurable (fun q_p : E1 × E1 × E1 ↦ F_fin q_p.1 q_p.2.1 q_p.2.2) ∧
      (∀ h : Fin 2, Measurable (Function.uncurry (wF h))) ∧
      (∀ h : Fin 2, Measurable fun x : ↑X_fin ↦ (piStar_fin x h).1) ∧
      (∀ h, ∀ ξ ∈ (Set.univ : Set E1), ∀ θ, 0 < wF h θ ξ) ∧
      ∃ (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
        (hf : IsParamDensityFamily Set.univ wTheta wF) (hU : U_fin.Nonempty),
        let VStar := optValue c_fin F_fin F_fin_mem MeasurableSet.univ wVarpi hw wQ hq
          (1 / 2) (3 / 2) (by norm_num) (by norm_num) c_fin_abs_le hc_fin_meas hF_fin_meas hU
          (measurable_bellmanInf_of_finite X_fin_finite Set.univ c_fin F_fin F_fin_mem wVarpi wQ
            (1 / 2))
        (∀ x h, bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2)
            VStar x h (piStar_fin x h) =
          ⨅ u : ↑U_fin, bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ
            (1 / 2) VStar x h u) ∧
        Nonempty (BvMAssumptions Set.univ wTheta c_fin F_fin F_fin_mem wQ wF hw (1 / 2)
          VStar piStar_fin 0) := by
  have _ : Finite ↑X_fin := X_fin_finite
  have _ : Finite ↑U_fin := U_fin_finite
  have _ : Nonempty ↑U_fin := ⟨u0_fin⟩
  obtain ⟨hw, _, _, _, hq, hf, _, _, _, _⟩ := w_markov_and_prior p hp_meas hp_mem hp_nonneg
  have hU : U_fin.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  let VStar := VStar_fin hw hq
  have h_gap := bellmanActionVal_u0_add_half_le_u1 hw hq
  have hpiStar : ∀ x h,
      bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2)
        VStar x h (piStar_fin x h) =
      ⨅ u : ↑U_fin, bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ
        (1 / 2) VStar x h u := by
    intro x h
    have h_le : ∀ u : ↑U_fin,
        bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) VStar x h
          u0_fin ≤
        bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2) VStar x h u := by
      intro u
      rcases eq_u0_or_u1 u with rfl | rfl
      · exact le_rfl
      · linarith [h_gap x h]
    exact le_antisymm (le_ciInf h_le)
      (ciInf_le (bddBelow_bellmanActionVal_fin hw hq VStar x h) u0_fin)
  have h_uniq : ∀ pi' : ↑X_fin → Fin 2 → ↑U_fin,
      (∀ x h, bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2)
          VStar x h (pi' x h) =
        ⨅ u : ↑U_fin, bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ
          (1 / 2) VStar x h u) →
      pi' = piStar_fin := by
    intro pi' hpi'
    funext x h
    have heq := (hpi' x h).trans (hpiStar x h).symm
    rcases eq_u0_or_u1 (pi' x h) with hu | hu
    · exact hu
    · exfalso
      have hlt := h_gap x h
      rw [← hu] at hlt
      change _ = bellmanActionVal (Xi := Set.univ) c_fin F_fin F_fin_mem wVarpi wQ (1 / 2)
        VStar x h u0_fin at heq
      linarith
  have hball : Metric.ball (0 : E1) 1 ⊆ wTheta := fun θ hθ ↦ by
    have h_abs := abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0 :
      |θ.ofLp 0| ≤ ‖θ‖).trans (by simpa [Metric.mem_ball, dist_zero_right] using hθ : ‖θ‖ < 1).le)
    exact Set.mem_Icc.mpr ⟨le_trans (by norm_num) h_abs.1, le_trans h_abs.2 (by norm_num)⟩
  have hcont : ∀ h, ∀ ξ ∈ (Set.univ : Set E1),
      ContDiffOn ℝ 1 (fun θ ↦ wF h θ ξ) (Metric.ball 0 1) := fun h ξ _ ↦ by
    simp_rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one]
    exact (contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_const.sub (contDiff_const.mul p0.contDiff)).pow 2).neg).div_const 2)))
      |>.contDiffOn
  exact ⟨hc_fin_joint, hF_fin_joint, wF_joint, fun _ ↦ measurable_const,
    fun h ξ _ θ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos _ _,
    hw, hq, hf, hU, hpiStar,
    ⟨{ eps := 1, eps_pos := zero_lt_one, ball_subset := hball, contDiff_density := hcont,
         score_sq_density_dom := w_score_sq_dom_closedBall, unique_opt_policy := h_uniq }⟩⟩

end FiniteBellmanOptimality

/-! ### 3. Joint Finite State-Action Non-Vacuity Theorem -/

/-- Explicit non-degenerate 2-state, 2-action, 2-context model witnessing every hypothesis AND
the conclusions of both `prop_finite_state_action_asymptotic_expansion` and
`bvm_contextual_optimal_value_of_finite`. -/
theorem exists_finite_state_action_bvm_nonvacuous_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (Xi : Set (EuclideanSpace ℝ (Fin 1)))
      (Theta : Set (EuclideanSpace ℝ (Fin 1)))
      (varpi : Matrix (Fin 2) (Fin 2) ℝ)
      (nu : Fin 2 → ℝ)
      (q : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (thetaStar : EuclideanSpace ℝ (Fin 1))
      (γ C : ℝ)
      (thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2) → EuclideanSpace ℝ (Fin 1)),
      X.Finite ∧
      U.Finite ∧
      Nontrivial X ∧
      Nontrivial U ∧
      0 < γ ∧
      0 < C ∧
      varpi.IsIrreducible ∧
      IsAperiodicTransition varpi ∧
      ConsistencyAssumptions Xi Theta q f varpi p ∧
      SpecAndIdentAssumptions Xi Theta q f thetaStar ∧
      Measurable (fun q_p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ c q_p.1 q_p.2.1 q_p.2.2) ∧
      Measurable (fun q_p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ F q_p.1 q_p.2.1 q_p.2.2) ∧
      IsUnit (fisherMatrix Xi f nu thetaStar).det ∧
      ∃ (hX_fin : Finite X)
        (hU_fin : Finite U)
        (hTheta_compact : IsCompact Theta)
        (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
        (hXi : MeasurableSet Xi)
        (hq : IsCondDensity Xi q)
        (hf : IsParamDensityFamily Xi Theta f)
        (hf_joint : ∀ h : Fin 2, Measurable (Function.uncurry (f h)))
        (hw : IsMarkovTransition varpi)
        (hnu : IsStationaryDist varpi nu)
        (hp : IsPriorDensity Theta p)
        (hγ₀ : 0 ≤ γ)
        (hγ₁ : γ < 1)
        (hC₀ : 0 ≤ C)
        (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
        (hc_meas : ∀ x u, Measurable fun ξ ↦ c x u ξ)
        (hF_meas : ∀ x u, Measurable fun ξ ↦ F x u ξ)
        (hU : U.Nonempty)
        (piStar : X → Fin 2 → U),
        have _ : Finite X := hX_fin
        have _ : Finite U := hU_fin
        (∀ h : Fin 2, Measurable fun x : X ↦ (piStar x h).1) ∧
        (∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) ∧
        let VStar := optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
          (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)
        (∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x h (piStar x h) =
          ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x h u) ∧
        ∃ (hbvm : BvMAssumptions Xi Theta c F hF q f hw γ VStar piStar thetaStar)
          (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ),
          ∀ (x₁ : X) (eta₁ : Fin 2),
            ∃ (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁
                thetaHat thetaStar),
              (let _ : MeasurableSpace (Fin 2) := ⊤
               ∀ δ : ℝ, 0 < δ →
                 Tendsto (fun N : ℕ ↦ (trueProcessLaw Xi q hw eta₁).real
                     {ω : ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2 |
                       δ ≤ |Real.sqrt N * ((bayesOptValue (X := X) (U := U) (Xi := Xi)
                         (Theta := Theta) c F hF hXi hTheta_compact.measurableSet f hf varpi hw p
                         hp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC₀ hC hc_meas
                         hF_meas hf_joint hU (isBayesBellmanMeasurable_of_finite (Set.toFinite X) Xi
                           Theta c F hF f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ)).1
                           (DiscreteSpace.mk (x₁, eta₁)) -
                         ∫ θ in Theta, (@dite _ (θ ∈ Theta) (Classical.propDecidable _)
                           (fun hθ ↦ (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas
                             hF_meas piStar hθ (fun _ _ ↦ measurable_of_finite_domain
                               (Set.toFinite X) _)).1 (DiscreteSpace.mk (x₁, eta₁)))
                           (fun _ ↦ 0)) *
                           postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
                             N θ)|})
                   atTop (𝓝 0)) ∧
              (let _ : MeasurableSpace (Fin 2) := ⊤
               have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
                 isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
               let v : EuclideanSpace ℝ (Fin 1) :=
                 ∫ ω : ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2,
                   sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ thetaStar ω
                   ∂(paramProcessLaw Xi f hw eta₁ thetaStar)
               let avar_fisher : ℝ≥0 :=
                 ⟨dotProduct v.ofLp ((fisherMatrix Xi f nu thetaStar)⁻¹.mulVec v.ofLp),
                   fisherMatrix_inv_dotProduct_nonneg hXi hf hnu hbvm.eps_pos hbvm.contDiff_density
                     hpos hbvm.score_sq_density_dom hcbvm.fisher_nonsingular v⟩
               MeasureTheory.TendstoInDistribution
                 (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2) ↦ Real.sqrt N *
                   ((bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta) c F hF hXi
                     hTheta_compact.measurableSet f hf varpi hw p hp (fun i ↦ (ω i).1)
                     (fun i ↦ (ω i).2) N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU
                     (isBayesBellmanMeasurable_of_finite (Set.toFinite X) Xi Theta c F hF f varpi
                       p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N γ)).1
                       (DiscreteSpace.mk (x₁, eta₁)) -
                     (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU
                       (measurable_bellmanInf_of_finite (Set.toFinite X) Xi c F hF varpi q γ)).1
                       (DiscreteSpace.mk (x₁, eta₁))))
                 atTop id (fun _ ↦ trueProcessLaw Xi q hw eta₁)
                 (ProbabilityTheory.gaussianReal 0 avar_fisher)) := by
  classical
  have _ : Finite ↑X_fin := X_fin_finite
  have _ : Finite ↑U_fin := U_fin_finite
  let p : E1 → ℝ := fun θ ↦ if θ ∈ wTheta then 1 / 4 else 0
  have hp_meas : Measurable p :=
    Measurable.ite (p0.continuous.measurable measurableSet_Icc) measurable_const measurable_const
  have hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4 := fun θ hθ ↦ ite_eq_left_iff.mpr fun h ↦ (h hθ).elim
  have hp_nonneg : ∀ θ, 0 ≤ p θ := fun θ ↦ by dsimp only [p]; split_ifs <;> norm_num
  obtain ⟨_, hIrr, hAp, hnu, _, _, hp, hTheta_compact, h_cons, h_spec⟩ :=
    w_markov_and_prior p hp_meas hp_mem hp_nonneg
  obtain ⟨hc_joint, hF_joint, hf_joint, hpi_meas, hpos_all, hw, hq, hf, hU, hpiStar, ⟨hbvm⟩⟩ :=
    fin_bellman_and_bvm p hp_meas hp_mem hp_nonneg
  have hpos_bvm : ∀ h, ∀ ξ ∈ (Set.univ : Set E1), ∀ θ ∈ Metric.ball 0 hbvm.eps, 0 < wF h θ ξ :=
    fun h ξ hξ θ _ ↦ hpos_all h ξ hξ θ
  refine ⟨X_fin, U_fin, Set.univ, wTheta, wVarpi, wNu, wQ, wF, p, c_fin, F_fin, 0, 1 / 2, 3 / 2,
    wThetaHat, X_fin_finite, U_fin_finite, X_fin_nontrivial, U_fin_nontrivial, by norm_num,
    by norm_num, hIrr, hAp, h_cons, h_spec, hc_joint, hF_joint, w_fisher_eq_one.2,
    X_fin_finite, U_fin_finite, hTheta_compact, F_fin_mem, MeasurableSet.univ,
    hq, hf, hf_joint, hw, hnu, hp, by norm_num, by norm_num, by norm_num, c_fin_abs_le, hc_fin_meas,
    hF_fin_meas, hU, piStar_fin, hpi_meas, (fun _ _ _ ↦ rfl), hpiStar, hbvm, hpos_bvm,
    fun x₁ eta₁ ↦ ?_⟩
  have hcbvm : ContextualWeightedBvMAssumptions Set.univ wTheta hq wF hw wNu p eta₁ wThetaHat 0 :=
    ⟨w_fisher_eq_one.2, fun N ↦ measurable_wThetaHat N, w_clt_thetaHat hw hq hf eta₁,
      w_local_bvm_l1 hw hq hf p hp_mem eta₁⟩
  refine ⟨hcbvm, ?_, ?_⟩
  · exact prop_finite_state_action_asymptotic_expansion hTheta_compact c_fin F_fin F_fin_mem
      MeasurableSet.univ hq hf hf_joint hw wNu hnu hp (fun _ _ _ ↦ rfl) (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) c_fin_abs_le hc_fin_meas hF_fin_meas hU
      piStar_fin hpiStar x₁ eta₁ hbvm hpos_bvm hcbvm
  · exact bvm_contextual_optimal_value_of_finite hTheta_compact c_fin hc_joint F_fin F_fin_mem
      hF_joint MeasurableSet.univ hq hf hf_joint hw wNu hnu hp (fun _ _ _ ↦ rfl) (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) c_fin_abs_le hc_fin_meas hF_fin_meas hU
      piStar_fin hpiStar x₁ eta₁ hbvm hpos_bvm hcbvm

end Papers.arxiv_2602_22047

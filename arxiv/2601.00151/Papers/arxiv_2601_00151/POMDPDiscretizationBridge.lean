module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPDiscretization
public import Papers.arxiv_2601_00151.POMDPDiscretizationFilterShift
public import Papers.arxiv_2601_00151.POMDPDiscretizationTrajPrefix

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Trajectory Perturbation and Finite-Horizon Bayesian Filter Bridge (Section 4.5)

Formalizes the finite-horizon total-variation channel perturbation bounds on `pomdpTrajLaw` and the
finite-horizon Bayesian filtering recursion bridging `pomdpTrajLaw` to the belief-MDP history
trajectory law `mdpHistLaw` for Section 4.5 of `arXiv:2601.00151v1`, under standard Lean axioms.
The value bridge and repaired Theorem 4 Part 2 bound live in `POMDPDiscretizationPerturb`.

## Main declarations

- `Papers.arxiv_2601_00151.tvDist_compProd_le`,
  `Papers.arxiv_2601_00151.tvDist_pomdpTrajLaw_frestrictLe`: total-variation perturbation
  bounds for composition products and finite-prefix POMDP trajectory laws.
- `Papers.arxiv_2601_00151.pomdpTailValue`,
  `Papers.arxiv_2601_00151.abs_pomdpTailValue_sub_le`: shifted infinite-horizon discounted
  POMDP value starting at time `N` and its sharp `(N + 1)`-window channel perturbation bound.
- `Papers.arxiv_2601_00151.lintegral_openLoopStateObsKernel_last_eq`,
  `Papers.arxiv_2601_00151.pomdpTrajLaw_map_belHist_frestrictLe`: disintegration and finite
  prefix equivalence between `pomdpTrajLaw` and `mdpHistLaw (finMemBelKernel P N)`.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.5.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Section 4.5 (4a): Total-Variation Perturbation of POMDP Trajectories -/

section TrajectoryPerturbation

private lemma tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) {μ ν : Measure α} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) : tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  rw [← Measure.deterministic_comp_eq_map hf, ← Measure.deterministic_comp_eq_map hf]
  exact ProbabilityTheory.tvDist_comp_le (Kernel.deterministic f hf) h

/-- Total variation distance bound for composition products `μ₁ ⊗ₘ κ₁` and `μ₂ ⊗ₘ κ₂` when
the Markov kernels satisfy a uniform pointwise TV bound `tvDist (κ₁ x) (κ₂ x) ≤ ε`. -/
theorem tvDist_compProd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {ε : ℝ} (hε : 0 ≤ ε) (hκ : ∀ x, tvDist (κ₁ x) (κ₂ x) ≤ ε) :
    tvDist (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) ≤ tvDist μ₁ μ₂ + ε := by
  have h1 : etvDist (μ₁ ⊗ₘ κ₁) (μ₁ ⊗ₘ κ₂) ≤ ENNReal.ofReal ε := by
    have he2 : ENNReal.ofReal ε = 2 * ((2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ε) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [he2]
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun B hB ↦ ?_
    have hpt : ∀ x : X, κ₁ x (Prod.mk x ⁻¹' B) ≤
        κ₂ x (Prod.mk x ⁻¹' B) + (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ε := fun x ↦ by
      have hx : etvDist (κ₁ x) (κ₂ x) ≤ 2 * ((2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ε) := by
        rw [← he2, ← ofReal_tvDist]; exact ENNReal.ofReal_le_ofReal (hκ x)
      exact (etvDist_le_two_mul_iff (by simp)).mp hx _ (measurable_prodMk_left hB)
    rw [Measure.compProd_apply hB, Measure.compProd_apply hB]
    calc ∫⁻ x, κ₁ x (Prod.mk x ⁻¹' B) ∂μ₁
        ≤ ∫⁻ x, (κ₂ x (Prod.mk x ⁻¹' B) + (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ε) ∂μ₁ :=
          lintegral_mono hpt
      _ = (∫⁻ x, κ₂ x (Prod.mk x ⁻¹' B) ∂μ₁) + (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ε := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h2 : etvDist (μ₁ ⊗ₘ κ₂) (μ₂ ⊗ₘ κ₂) ≤ etvDist μ₁ μ₂ := by
    rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
    exact ProbabilityTheory.etvDist_comp_le (Kernel.id ×ₖ κ₂) (by simp)
  have htri : etvDist (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) ≤ etvDist μ₁ μ₂ + ENNReal.ofReal ε :=
    (etvDist_triangle _ _ _).trans (by rw [add_comm]; exact add_le_add h2 h1)
  have hne : etvDist μ₁ μ₂ + ENNReal.ofReal ε ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨etvDist_ne_top _ _, ENNReal.ofReal_ne_top⟩
  rw [tvDist, tvDist]
  refine (ENNReal.toReal_mono hne htri).trans_eq ?_
  rw [ENNReal.toReal_add (etvDist_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]

/-- Finite-prefix total-variation bound between POMDP trajectory distributions with identical
transition kernels `T` and observation channels within `ε_O` in total variation. -/
theorem tvDist_pomdpTrajLaw_frestrictLe {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U]
    (P P_tilde : POMDP X Y U) (hT : P_tilde.T = P.T)
    {ε_O : ℝ} (hε : 0 ≤ ε_O) (hO : ∀ x, tvDist (P.O x) (P_tilde.O x) ≤ ε_O)
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (γ : AdmissiblePolicy Y U) (n : ℕ) :
    tvDist ((pomdpTrajLaw P μ₀ γ).map (Preorder.frestrictLe n))
      ((pomdpTrajLaw P_tilde μ₀ γ).map (Preorder.frestrictLe n)) ≤
      ((n : ℝ) + 1) * ε_O := by
  induction n with
  | zero =>
    let initU := (γ.step 0).comap
      (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop)
    have hm_out : Measurable fun q : (X × Y) × U ↦ (q.1.1, (q.1.2, q.2)) := by fun_prop
    let κ₀ : Kernel (X × Y) (X × Y × U) :=
      (Kernel.id ×ₖ initU).map fun q ↦ (q.1.1, (q.1.2, q.2))
    have : IsMarkovKernel κ₀ := Kernel.IsMarkovKernel.map _ hm_out
    have hmap_eq (Q : POMDP X Y U) : (pomdpTrajLaw Q μ₀ γ).map (Preorder.frestrictLe 0) =
        (κ₀ ∘ₘ (μ₀ ⊗ₘ Q.O)).map (MeasurableEquiv.piUnique _).symm := by
      rw [pomdpTrajLaw_def]
      dsimp only
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        Measure.compProd_eq_comp_prod, ← Measure.map_comp _ _ hm_out]
    rw [hmap_eq P, hmap_eq P_tilde]
    refine (tvDist_map_le (MeasurableEquiv.piUnique _).symm.measurable (by simp)).trans ?_
    refine (ProbabilityTheory.tvDist_comp_le κ₀ (by simp)).trans ?_
    have hcp := tvDist_compProd_le P.O P_tilde.O hε hO (μ₁ := μ₀) (μ₂ := μ₀)
    simpa [tvDist_self] using hcp
  | succ n ih =>
    let fSnoc : (Π _ : Finset.Iic n, X × Y × U) × (X × Y × U) →
        Π _ : Finset.Iic (n + 1), X × Y × U := fun p i ↦
      if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    have hm_snoc : Measurable fSnoc := measurable_pi_iff.mpr fun i ↦ by
      dsimp only [fSnoc]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_snd
    have hf_eq (ω : ℕ → X × Y × U) :
        Preorder.frestrictLe (n + 1) ω = fSnoc (Preorder.frestrictLe n ω, ω (n + 1)) := by
      ext1 ⟨k, hk⟩
      have hk' : k ≤ n + 1 := Finset.mem_Iic.mp hk
      dsimp only [fSnoc, Preorder.frestrictLe_apply]
      split_ifs with hkn
      · rfl
      · have hkn' : k = n + 1 := by omega
        exact congrArg ω hkn'
    have htraj (Q : POMDP X Y U) : (pomdpTrajLaw Q μ₀ γ).map (Preorder.frestrictLe (n + 1)) =
        ((pomdpTrajLaw Q μ₀ γ).map (Preorder.frestrictLe n) ⊗ₘ pomdpStepKernel Q γ n).map
          fSnoc := by
      rw [pomdpTrajLaw_def]
      dsimp only
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.map_map hm_snoc (by fun_prop), ← pomdpTrajLaw_def]
      exact congrArg (fun fn ↦ Measure.map fn (pomdpTrajLaw Q μ₀ γ)) (funext hf_eq)
    have hstep_tv : ∀ w : Π _ : Finset.Iic n, X × Y × U,
        tvDist (pomdpStepKernel P γ n w) (pomdpStepKernel P_tilde γ n w) ≤ ε_O := fun w ↦ by
      have hm_out : Measurable fun q : (X × Y) × U ↦ (q.1.1, (q.1.2, q.2)) := by fun_prop
      have : IsMarkovKernel ((Kernel.id ×ₖ ((γ.step (n + 1)).comap (fun p : X × Y ↦
          (Fin.snoc (α := fun _ ↦ Y) (fun i : Fin (n + 1) ↦
            (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1) p.2,
            fun i : Fin (n + 1) ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.2))
          ((measurable_fin_snoc measurable_const measurable_snd).prodMk measurable_const))).map
          fun q ↦ (q.1.1, (q.1.2, q.2))) := Kernel.IsMarkovKernel.map _ hm_out
      rw [pomdpStepKernel_comp_eq P γ n w, pomdpStepKernel_comp_eq P_tilde γ n w, hT]
      refine (ProbabilityTheory.tvDist_comp_le _ (by simp)).trans ?_
      have hcp := tvDist_compProd_le P.O P_tilde.O hε hO
        (μ₁ := P.T ((w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1,
          (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2))
        (μ₂ := P.T ((w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1,
          (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2))
      simpa [tvDist_self] using hcp
    rw [htraj P, htraj P_tilde]
    refine (tvDist_map_le hm_snoc (by simp)).trans ?_
    have hcp := tvDist_compProd_le (pomdpStepKernel P γ n) (pomdpStepKernel P_tilde γ n)
      hε hstep_tv (μ₁ := (pomdpTrajLaw P μ₀ γ).map (Preorder.frestrictLe n))
      (μ₂ := (pomdpTrajLaw P_tilde μ₀ γ).map (Preorder.frestrictLe n))
    refine hcp.trans ?_
    have halg : (((n : ℝ) + 1) * ε_O) + ε_O = ((((n + 1 : ℕ) : ℝ) + 1) * ε_O) := by
      push_cast; ring
    linarith [halg]

private lemma tsum_natCast_mul_pow {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∑' t : ℕ, (t : ℝ) * β ^ t = β / (1 - β) ^ 2 := by
  have hsum_pow : Summable fun t : ℕ ↦ (t : ℝ) * β ^ t := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := β)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hβ₀])
    simpa only [pow_one] using h1
  have hsum_succ : Summable fun t : ℕ ↦ β ^ (t + 1) :=
    (summable_geometric_of_lt_one hβ₀ hβ₁).comp_injective Nat.succ_injective
  have hdiff : (1 - β) * ∑' t : ℕ, (t : ℝ) * β ^ t = ∑' t : ℕ, β ^ (t + 1) := by
    rw [← tsum_mul_left]
    have h1 : ∀ t : ℕ, (1 - β) * ((t : ℝ) * β ^ t) =
        ((t : ℝ) * β ^ t - ((t + 1 : ℕ) : ℝ) * β ^ (t + 1)) + β ^ (t + 1) := fun t ↦ by
      push_cast; rw [pow_succ']; ring
    simp_rw [h1]
    have htele_sum : Summable fun t : ℕ ↦ (t : ℝ) * β ^ t - ((t + 1 : ℕ) : ℝ) * β ^ (t + 1) :=
      hsum_pow.sub (hsum_pow.comp_injective Nat.succ_injective)
    rw [htele_sum.tsum_add hsum_succ]
    have htele : Tendsto (fun T : ℕ ↦
        ∑ t ∈ Finset.range T, ((t : ℝ) * β ^ t - ((t + 1 : ℕ) : ℝ) * β ^ (t + 1)))
        atTop (𝓝 0) := by
      have h0 : ∀ T : ℕ, ∑ t ∈ Finset.range T,
          ((t : ℝ) * β ^ t - ((t + 1 : ℕ) : ℝ) * β ^ (t + 1)) = -(T : ℝ) * β ^ T := fun T ↦ by
        have hs := Finset.sum_range_sub' (fun t : ℕ ↦ (t : ℝ) * β ^ t) T
        simp only [Nat.cast_zero, pow_zero, zero_mul, zero_sub] at hs
        simpa [neg_mul] using hs
      simp_rw [h0]
      have hlim : Tendsto (fun T : ℕ ↦ (T : ℝ) * β ^ T) atTop (𝓝 0) :=
        hsum_pow.tendsto_atTop_zero
      simpa [neg_mul] using hlim.neg
    rw [tendsto_nhds_unique htele_sum.hasSum.tendsto_sum_nat htele, zero_add]
  have hgeom : ∑' t : ℕ, β ^ (t + 1) = β / (1 - β) := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  rw [hgeom] at hdiff
  calc ∑' t : ℕ, (t : ℝ) * β ^ t = ((1 - β) * ∑' t : ℕ, (t : ℝ) * β ^ t) / (1 - β) := by
        rw [mul_div_cancel_left₀ _ h1β]
    _ = (β / (1 - β)) / (1 - β) := by rw [hdiff]
    _ = β / (1 - β) ^ 2 := by rw [div_div, sq]

/-- Shifted infinite-horizon discounted POMDP value starting at time step `N`. -/
noncomputable def pomdpTailValue {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : Measure X) (γ : AdmissiblePolicy Y U) :
    ℝ :=
  ∑' t : ℕ, P.β ^ t * ∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ₀ γ)

theorem pomdpTailValue_def {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : Measure X) (γ : AdmissiblePolicy Y U) :
    pomdpTailValue P N μ₀ γ =
      ∑' t : ℕ, P.β ^ t * ∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ₀ γ) := by
  rfl

/-- Discounted tail-value channel perturbation bound for `pomdpTailValue` under uniform
observation-kernel total-variation bound `tvDist (P.O x) (P_tilde.O x) ≤ ε_O`. -/
theorem abs_pomdpTailValue_sub_le {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [Nonempty X] [Nonempty U]
    (P P_tilde : POMDP X Y U) (hT : P_tilde.T = P.T) (hc : P_tilde.c = P.c)
    (hβ : P_tilde.β = P.β) {ε_O M_c : ℝ} (hε : 0 ≤ ε_O)
    (hO : ∀ x, tvDist (P.O x) (P_tilde.O x) ≤ ε_O) (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (γ : AdmissiblePolicy Y U) :
    |pomdpTailValue P N μ₀ γ - pomdpTailValue P_tilde N μ₀ γ| ≤
      M_c * ε_O * (((N : ℝ) + 1) / (1 - P.β) + P.β / (1 - P.β) ^ 2) := by
  have hM_nn : 0 ≤ M_c :=
    (abs_nonneg (P.c (Classical.arbitrary X) (Classical.arbitrary U))).trans (hc_bdd _ _)
  have hstep : ∀ t : ℕ,
      |∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ₀ γ) -
        ∫ ω, P_tilde.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P_tilde μ₀ γ)| ≤
        M_c * ((((t + N : ℕ) : ℝ) + 1) * ε_O) := fun t ↦ by
    let k := t + N
    let f : (Π _ : Finset.Iic k, X × Y × U) → ℝ := fun w ↦
      P.c (w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1 (w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2.2
    have hf_m : Measurable f := P.measurable_c.comp
      ((measurable_fst.comp (measurable_pi_apply _)).prodMk
        ((measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))))
    have hmap (Q : POMDP X Y U) (hQc : Q.c = P.c) :
        ∫ ω, Q.c (ω k).1 (ω k).2.2 ∂(pomdpTrajLaw Q μ₀ γ) =
          ∫ w, f w ∂((pomdpTrajLaw Q μ₀ γ).map (Preorder.frestrictLe k)) := by
      rw [integral_map (Preorder.measurable_frestrictLe k).aemeasurable hf_m.aestronglyMeasurable]
      simp [f, hQc]
    rw [hmap P rfl, hmap P_tilde hc]
    refine (ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hf_m fun w ↦
      hc_bdd _ _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (tvDist_pomdpTrajLaw_frestrictLe P P_tilde hT hε hO μ₀ γ k) hM_nn
  have hsum_P : Summable fun t : ℕ ↦
      P.β ^ t * ∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ₀ γ) :=
    ((summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left M_c).of_norm_bounded
      fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦ hc_bdd _ _)) (pow_nonneg P.hβ_nonneg t)
  have hsum_Pt : Summable fun t : ℕ ↦
      P.β ^ t * ∫ ω, P_tilde.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P_tilde μ₀ γ) :=
    ((summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left M_c).of_norm_bounded
      fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦ by rw [hc]; exact hc_bdd _ _))
          (pow_nonneg P.hβ_nonneg t)
  have hsum_g1 : Summable fun t : ℕ ↦ P.β ^ t :=
    summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one
  have hsum_g2 : Summable fun t : ℕ ↦ (t : ℝ) * P.β ^ t := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := P.β)
      (by rw [Real.norm_eq_abs, abs_of_nonneg P.hβ_nonneg]; exact P.hβ_lt_one)
    simpa only [pow_one] using h1
  have hsum_rhs : Summable fun t : ℕ ↦
      P.β ^ t * (M_c * ((((t + N : ℕ) : ℝ) + 1) * ε_O)) := by
    have heq : (fun t : ℕ ↦ P.β ^ t * (M_c * ((((t + N : ℕ) : ℝ) + 1) * ε_O))) =
        fun t : ℕ ↦
          (M_c * ε_O * ((N : ℝ) + 1)) * P.β ^ t + (M_c * ε_O) * ((t : ℝ) * P.β ^ t) := by
      ext t; push_cast; ring
    rw [heq]
    exact (hsum_g1.mul_left _).add (hsum_g2.mul_left _)
  rw [pomdpTailValue_def, pomdpTailValue_def, hβ, ← hsum_P.tsum_sub hsum_Pt]
  have hterm : ∀ t : ℕ, ‖P.β ^ t * ∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ₀ γ) -
      P.β ^ t * ∫ ω, P_tilde.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P_tilde μ₀ γ)‖ ≤
      P.β ^ t * (M_c * ((((t + N : ℕ) : ℝ) + 1) * ε_O)) := fun t ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t)]
    exact mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg P.hβ_nonneg t)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hsum_P.sub hsum_Pt).norm).trans
    ((Summable.tsum_le_tsum hterm (hsum_P.sub hsum_Pt).norm hsum_rhs).trans_eq ?_)
  have heq : (fun t : ℕ ↦ P.β ^ t * (M_c * ((((t + N : ℕ) : ℝ) + 1) * ε_O))) =
      fun t : ℕ ↦
        (M_c * ε_O * ((N : ℝ) + 1)) * P.β ^ t + (M_c * ε_O) * ((t : ℝ) * P.β ^ t) := by
    ext t; push_cast; ring
  rw [heq, (hsum_g1.mul_left _).tsum_add (hsum_g2.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one, tsum_natCast_mul_pow P.hβ_nonneg P.hβ_lt_one,
    div_eq_mul_inv]
  ring

end TrajectoryPerturbation

/-! ### Section 4.5 (4b): Finite-Horizon Bayesian Filtering Recursion -/

section BayesianFilterBridge

/-- Disintegration of `openLoopStateObsKernel P (N + t) (μ₀, u_hist)` against its observation
prefix yields the `N`-step Bayesian filter `filterKernel P N` at the pushed-forward prior. -/
theorem lintegral_openLoopStateObsKernel_last_eq {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N t : ℕ) (μ₀ : ProbabilityMeasure X)
    (u_hist : Fin (N + t) → U) {G : (Fin (N + t + 1) → Y) → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ q, G q.2 (q.1 (Fin.last (N + t))) ∂(openLoopStateObsKernel P (N + t) (μ₀, u_hist)) =
      ∫⁻ y, ∫⁻ x, G y x ∂(filterKernel P N
        ((fwdPriorFin P μ₀ t (Nat.le_add_left t N) y u_hist,
          fun j : Fin N ↦ u_hist ⟨t + j.1, by omega⟩),
         fun i : Fin (N + 1) ↦ y ⟨t + i.1, by omega⟩))
        ∂(openLoopLastKernel P (N + t) (μ₀, u_hist)).fst := by
  let k := N + t
  let L := openLoopLastKernel P k (μ₀, u_hist)
  have hL : L = (openLoopStateObsKernel P k (μ₀, u_hist)).map
      (fun p ↦ (p.2, p.1 (Fin.last k))) := by
    dsimp only [L]
    rw [openLoopLastKernel_def, Kernel.map_apply _ (by fun_prop)]
  have hdis : L = L.fst ⊗ₘ L.condKernel :=
    (Measure.disintegrate (ρ := L) L.condKernel).symm
  have hae_k := Kernel.condKernel_apply_eq_condKernel (openLoopLastKernel P k) (μ₀, u_hist)
  change (fun y ↦ (openLoopLastKernel P k).condKernel ((μ₀, u_hist), y)) =ᵐ[L.fst]
    ⇑L.condKernel at hae_k
  have hm_fn : Measurable (fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) ↦
      (p.2, p.1 (Fin.last k))) := by fun_prop
  have hLHS : ∫⁻ q, G q.2 (q.1 (Fin.last k)) ∂(openLoopStateObsKernel P k (μ₀, u_hist)) =
      ∫⁻ p, Function.uncurry G p ∂L := by
    rw [hL, lintegral_map hG hm_fn]; rfl
  rw [hLHS]
  nth_rw 1 [hdis]
  rw [Measure.lintegral_compProd hG]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_k, filterKernel_shift_ae P N t μ₀ u_hist] with y hy1 hy2
  rw [← hy1, ← filterKernel_def, hy2]; rfl

private def bridgeFinSnocEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) × α ≃ (Fin (k + 2) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun u := (Fin.init u, u (Fin.last (k + 1)))
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (Fin.snoc_last (α := fun _ ↦ α) p.2 p.1)
    simp [Fin.init]
  right_inv u := by
    ext i
    cases i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ ↦ α) (u (Fin.last (k + 1))) (Fin.init u)
    | cast j => simp [Fin.init]

/-- Finite-prefix pushforward of `pomdpTrajLaw P μ₀ γ` to `(trajBelState P μ₀ N s ω, u_{N+s})`
equals the finite-prefix law of `mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit)
γ_hist` when `γ` matches `γInit` on `< N` and `γ_hist` from `N` onward. -/
theorem pomdpTrajLaw_map_belHist_frestrictLe {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γ : AdmissiblePolicy Y U)
    (hInit : ∀ k (hk : k < N), γ.step k = γInit.step k hk)
    (γ_hist : HistPolicy (BelState X Y U N) U)
    (hMatch : ∀ t (y : Fin (N + t + 1) → Y) (u : Fin (N + t) → U),
      γ.step (N + t) (y, u) = γ_hist.step t
        (fun s : Fin (t + 1) ↦ trajBelStateFin P μ₀ N s.1
          (fun i : Fin (N + s.1 + 1) ↦ y ⟨i.1, by omega⟩)
          (fun j : Fin (N + s.1) ↦ u ⟨j.1, by omega⟩),
         fun j : Fin t ↦ u ⟨N + j.1, by omega⟩))
    (t : ℕ) :
    (pomdpTrajLaw P (μ₀ : Measure X) γ).map
        (Preorder.frestrictLe (π := fun _ ↦ BelState X Y U N × U) t ∘
          fun ω s ↦ (trajBelState P μ₀ N s ω, (ω (N + s)).2.2)) =
      (mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist).map
        (Preorder.frestrictLe (π := fun _ ↦ BelState X Y U N × U) t) := by
  let belPath : (ℕ → X × Y × U) → (ℕ → BelState X Y U N × U) :=
    fun ω s ↦ (trajBelState P μ₀ N s ω, (ω (N + s)).2.2)
  have hm_belPath : Measurable belPath := measurable_pi_iff.mpr fun s ↦
    (measurable_trajBelState P μ₀ N s).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (N + s))))
  induction t with
  | zero =>
    let e0 := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ BelState X Y U N × U)).symm
    let lift0 : FinMemHistory Y U N × U → BelState X Y U N × U := fun p ↦ ((μ₀, p.1), p.2)
    have hm_lift0 : Measurable lift0 :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hcomp0 : (Preorder.frestrictLe (π := fun _ ↦ BelState X Y U N × U) 0 ∘ belPath) =
        (e0 ∘ lift0) ∘ fun ω ↦ (trajHist ω N, (ω N).2.2) := by
      funext ω
      ext1 ⟨s, hs⟩
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hs)
      subst hs0
      have hsub : (⟨0, hs⟩ : Finset.Iic 0) = default := Subsingleton.elim _ _
      simp only [Function.comp_apply, Preorder.frestrictLe_apply, belPath, e0,
        MeasurableEquiv.piUnique_symm_apply, hsub, uniqueElim_default, lift0, trajBelState_def,
        trajBelStateFin_def]
      have hval : ((default : Finset.Iic 0) : ℕ) = 0 := rfl
      rw [hval, fwdPriorFin_zero, trajHist_def]
      refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_))) rfl <;>
        simp only [Nat.zero_add]
    have hm_base : Measurable fun ω : ℕ → X × Y × U ↦ (trajHist ω N, (ω N).2.2) :=
      (measurable_trajHist N).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply N)))
    have hLHS : (pomdpTrajLaw P (μ₀ : Measure X) γ).map
        (Preorder.frestrictLe (π := fun _ ↦ BelState X Y U N × U) 0 ∘ belPath) =
        ((initObsLaw P N μ₀ γInit ⊗ₘ γ.step N).map lift0).map e0 := by
      rw [hcomp0, ← Measure.map_map (e0.measurable.comp hm_lift0) hm_base,
        pomdpTrajLaw_map_initObsLaw_compProd_step P N μ₀ γInit γ hInit,
        Measure.map_map e0.measurable hm_lift0]
    have hcp : (initObsLaw P N μ₀ γInit ⊗ₘ γ.step N).map lift0 =
        initBelLaw P N μ₀ γInit ⊗ₘ
          ((γ_hist.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)) := by
      ext A hA
      rw [Measure.map_apply hm_lift0 hA, Measure.compProd_apply (hm_lift0 hA),
        Measure.compProd_apply hA, initBelLaw_def,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_prodMk_left]
      refine lintegral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only [lift0]
      rw [Kernel.comap_apply]
      have hmatch0 : γ.step N (h.1, h.2) = γ_hist.step 0
          (fun s : Fin 1 ↦ trajBelStateFin P μ₀ N s.1
            (fun i : Fin (N + s.1 + 1) ↦ h.1 ⟨i.1, by omega⟩)
            (fun j : Fin (N + s.1) ↦ h.2 ⟨j.1, by omega⟩),
           fun j : Fin 0 ↦ h.2 ⟨N + j.1, by omega⟩) := hMatch 0 h.1 h.2
      have harg : (fun s : Fin 1 ↦ trajBelStateFin P μ₀ N s.1
            (fun i ↦ h.1 ⟨i.1, by omega⟩) (fun j ↦ h.2 ⟨j.1, by omega⟩),
          fun j : Fin 0 ↦ h.2 ⟨N + j.1, by omega⟩) = (fun _ : Fin 1 ↦ (μ₀, h), Fin.elim0) := by
        refine Prod.ext (funext fun s ↦ ?_) (funext fun j ↦ j.elim0)
        fin_cases s
        simp only [trajBelStateFin_def, fwdPriorFin_zero, Nat.zero_add]
      rw [harg] at hmatch0
      rw [hmatch0]; rfl
    have hRHS : (mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist).map
        (Preorder.frestrictLe (π := fun _ ↦ BelState X Y U N × U) 0) =
        (initBelLaw P N μ₀ γInit ⊗ₘ
          ((γ_hist.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop))).map
          e0 := by
      rw [mdpHistLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    rw [hLHS, hcp, hRHS]
  | succ t ih =>
    let k := N + t
    let fSnoc : (Π _ : Finset.Iic t, BelState X Y U N × U) × (BelState X Y U N × U) →
        Π _ : Finset.Iic (t + 1), BelState X Y U N × U := fun p i ↦
      if h : i.1 ≤ t then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    have hm_snoc : Measurable fSnoc := measurable_pi_iff.mpr fun i ↦ by
      dsimp only [fSnoc]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_snd
    have hf_eq (η : ℕ → BelState X Y U N × U) :
        Preorder.frestrictLe (t + 1) η = fSnoc (Preorder.frestrictLe t η, η (t + 1)) := by
      ext1 ⟨m, hm⟩
      have hm' : m ≤ t + 1 := Finset.mem_Iic.mp hm
      dsimp only [fSnoc, Preorder.frestrictLe_apply]
      split_ifs with hmt
      · rfl
      · have hmt' : m = t + 1 := by omega
        exact congrArg η hmt'
    have hpair_eq : ∀ {f : (Π _ : Finset.Iic t, BelState X Y U N × U) ×
          (BelState X Y U N × U) → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, f (Preorder.frestrictLe t (belPath ω), belPath ω (t + 1))
            ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) =
          ∫⁻ ω, f (Preorder.frestrictLe t ω, ω (t + 1))
            ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist) := by
      intro f hf
      let wBelOfYU : (Fin (k + 1) → Y) → (Fin (k + 1) → U) →
          Π _ : Finset.Iic t, BelState X Y U N × U := fun y_prev u_prev s ↦
        (trajBelStateFin P μ₀ N s.1
          (fun i : Fin (N + s.1 + 1) ↦ y_prev ⟨i.1, by have := Finset.mem_Iic.mp s.2; omega⟩)
          (fun j : Fin (N + s.1) ↦ u_prev ⟨j.1, by have := Finset.mem_Iic.mp s.2; omega⟩),
         u_prev ⟨N + s.1, by have := Finset.mem_Iic.mp s.2; omega⟩)
      have hm_wBel : Measurable (Function.uncurry wBelOfYU) :=
        measurable_pi_iff.mpr fun s ↦ by
          let proj : (Fin (k + 1) → Y) × (Fin (k + 1) → U) →
              (Fin (N + s.1 + 1) → Y) × (Fin (N + s.1) → U) := fun p ↦
            (fun i ↦ p.1 ⟨i.1, by have := Finset.mem_Iic.mp s.2; omega⟩,
             fun j ↦ p.2 ⟨j.1, by have := Finset.mem_Iic.mp s.2; omega⟩)
          have hm_proj : Measurable proj :=
            (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
              (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
          exact ((measurable_trajBelStateFin P μ₀ N s.1).comp hm_proj).prodMk
            ((measurable_pi_apply _).comp measurable_snd)
      let belPairOfYU : (Fin (k + 2) → Y) → (Fin (k + 2) → U) →
          (Π _ : Finset.Iic t, BelState X Y U N × U) × (BelState X Y U N × U) := fun y u ↦
        (wBelOfYU (Fin.init y) (Fin.init u),
         (trajBelStateFin P μ₀ N (t + 1) y (Fin.init u), u (Fin.last (k + 1))))
      have hm_initY : Measurable (Fin.init (n := k + 1) (α := fun _ ↦ Y)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
      have hm_initU : Measurable (Fin.init (n := k + 1) (α := fun _ ↦ U)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
      have hm_belPair : Measurable (Function.uncurry belPairOfYU) :=
        (hm_wBel.comp ((hm_initY.comp measurable_fst).prodMk (hm_initU.comp measurable_snd))).prodMk
          (((measurable_trajBelStateFin P μ₀ N (t + 1)).comp
            (measurable_fst.prodMk (hm_initU.comp measurable_snd))).prodMk
            ((measurable_pi_apply (Fin.last (k + 1))).comp measurable_snd))
      have hLHS_fn : (fun ω : ℕ → X × Y × U ↦
            f (Preorder.frestrictLe t (belPath ω), belPath ω (t + 1))) =
          fun ω ↦ f (belPairOfYU (fun i ↦ (ω i.1).2.1) (fun i ↦ (ω i.1).2.2)) := by
        funext ω; congr 1; refine Prod.ext (funext fun ⟨s, hs⟩ ↦ ?_) (Prod.ext ?_ rfl)
        · refine Prod.ext ?_ rfl
          dsimp only [Preorder.frestrictLe_apply, belPath, belPairOfYU, wBelOfYU, Fin.init]
          rw [trajBelState_def]; rfl
        · dsimp only [belPath, belPairOfYU, Fin.init]
          rw [trajBelState_def]; rfl
      let f_pref : (Fin (k + 2) → X) × (Fin (k + 2) → Y) × (Fin (k + 2) → U) → ℝ≥0∞ :=
        fun p ↦ f (belPairOfYU p.2.1 p.2.2)
      have hm_fpref : Measurable f_pref :=
        hf.comp (hm_belPair.comp (measurable_snd.comp measurable_id))
      rw [hLHS_fn]
      change ∫⁻ ω, f_pref (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2)
          ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) = _
      rw [lintegral_pomdpTrajLaw_prefix P μ₀ γ (k + 1) hm_fpref,
        ← (bridgeFinSnocEquiv U k).tsum_eq]
      change (∑' p : (Fin (k + 1) → U) × U,
          ∫⁻ q, wPolicy γ (k + 1) q.2 (Fin.snoc (α := fun _ ↦ U) p.1 p.2) *
            f_pref (q.1, q.2, Fin.snoc (α := fun _ ↦ U) p.1 p.2)
            ∂(openLoopStateObsKernel P (k + 1)
              (μ₀, Fin.init (Fin.snoc (α := fun _ ↦ U) p.1 p.2)))) = _
      rw [tsum_prod']
      let histFn : (Π _ : Finset.Iic t, BelState X Y U N × U) × BelState X Y U N →
          (Fin (t + 2) → BelState X Y U N) × (Fin (t + 1) → U) := fun q ↦
        (Fin.snoc (α := fun _ ↦ BelState X Y U N) (fun i : Fin (t + 1) ↦
          (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1) q.2,
         fun i : Fin (t + 1) ↦ (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2)
      have hm_histFn : Measurable histFn :=
        ((measurable_fin_snoc (measurable_pi_iff.mpr fun _ ↦
          measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
          measurable_snd)).prodMk
          (measurable_pi_iff.mpr fun _ ↦ measurable_snd.comp ((measurable_pi_apply _).comp
            measurable_fst))
      have hterm_eq : ∀ u_prev : Fin (k + 1) → U,
          (∑' v : U, ∫⁻ q, wPolicy γ (k + 1) q.2 (Fin.snoc (α := fun _ ↦ U) u_prev v) *
              f_pref (q.1, q.2, Fin.snoc (α := fun _ ↦ U) u_prev v)
              ∂(openLoopStateObsKernel P (k + 1)
                (μ₀, Fin.init (Fin.snoc (α := fun _ ↦ U) u_prev v)))) =
            ∫⁻ q, wPolicy γ k q.2 u_prev *
              ∫⁻ z_next, ∫⁻ v, f (wBelOfYU q.2 u_prev, (z_next, v))
                ∂(γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev, z_next)))
                ∂(finMemBelKernel P N
                  (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev), u_prev (Fin.last k)))
              ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev)) := fun u_prev ↦ by
        have hinit_u' : ∀ v : U, Fin.init (Fin.snoc (α := fun _ ↦ U) u_prev v) = u_prev :=
          fun v ↦ by ext i; simp [Fin.init]
        have hu_snoc : Fin.snoc (α := fun _ ↦ U) (Fin.init u_prev) (u_prev (Fin.last k)) =
            u_prev := by
          ext i; cases i using Fin.lastCases with
          | last => exact Fin.snoc_last (α := fun _ ↦ U) (u_prev (Fin.last k)) (Fin.init u_prev)
          | cast j => simp [Fin.init]
        have hm_snoc_q : Measurable fun q : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) ×
            (X × Y) ↦ (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1,
              Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) :=
          (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
            (measurable_fin_snoc (by fun_prop) (by fun_prop))
        have h_inner_v : ∀ v : U,
            (∫⁻ q, wPolicy γ (k + 1) q.2 (Fin.snoc (α := fun _ ↦ U) u_prev v) *
                f_pref (q.1, q.2, Fin.snoc (α := fun _ ↦ U) u_prev v)
                ∂(openLoopStateObsKernel P (k + 1)
                  (μ₀, Fin.init (Fin.snoc (α := fun _ ↦ U) u_prev v)))) =
              ∫⁻ q, ∫⁻ xy : X × Y, wPolicy γ k q.2 u_prev *
                (γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev,
                  nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                    (u_prev (Fin.last k)) xy.2)) {v} *
                  f (wBelOfYU q.2 u_prev,
                    (nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                      (u_prev (Fin.last k)) xy.2, v)))
                ∂(stateObsStepKernel P (q.1 (Fin.last k), u_prev (Fin.last k)))
                ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev)) := fun v ↦ by
          rw [hinit_u', openLoopStateObsKernel_succ_eval]
          have hm_v0 : Measurable fun p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) ↦
              wPolicy γ (k + 1) p.2 (Fin.snoc (α := fun _ ↦ U) u_prev v) *
                f_pref (p.1, p.2, Fin.snoc (α := fun _ ↦ U) u_prev v) :=
            ((measurable_wPolicy γ (k + 1) _).comp measurable_snd).mul
              (hm_fpref.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
          have hm_cp_q : Measurable fun a : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) ×
              (X × Y) ↦
              wPolicy γ (k + 1) (Fin.snoc (α := fun _ ↦ Y) a.1.2 a.2.2)
                (Fin.snoc (α := fun _ ↦ U) u_prev v) *
                f_pref (Fin.snoc (α := fun _ ↦ X) a.1.1 a.2.1,
                  Fin.snoc (α := fun _ ↦ Y) a.1.2 a.2.2,
                  Fin.snoc (α := fun _ ↦ U) u_prev v) := hm_v0.comp hm_snoc_q
          rw [lintegral_map hm_v0 hm_snoc_q, Measure.lintegral_compProd hm_cp_q]
          refine lintegral_congr_ae (.of_forall fun q ↦ ?_)
          dsimp only
          rw [Kernel.comap_apply]
          refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
          dsimp only
          have hinit_y : Fin.init (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2) = q.2 := by
            ext i; simp [Fin.init]
          have hlast_u : (Fin.snoc (α := fun _ ↦ U) u_prev v) (Fin.last (k + 1)) = v :=
            Fin.snoc_last (α := fun _ ↦ U) v u_prev
          rw [wPolicy_succ, hinit_y, hinit_u', hlast_u, mul_assoc]
          dsimp only [f_pref, belPairOfYU]
          rw [hinit_y, hinit_u', hlast_u]
          have hnext_z : trajBelStateFin P μ₀ N (t + 1) (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2)
              u_prev = nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                (u_prev (Fin.last k)) xy.2 := by
            nth_rw 1 [← hu_snoc]
            exact trajBelStateFin_succ P μ₀ N t q.2 (Fin.init u_prev) xy.2 (u_prev (Fin.last k))
          have hstep_m := hMatch (t + 1) (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2) u_prev
          have hhist_eq : (fun s : Fin (t + 2) ↦ trajBelStateFin P μ₀ N s.1
                (fun i : Fin (N + s.1 + 1) ↦ (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2)
                  ⟨i.1, by omega⟩)
                (fun j : Fin (N + s.1) ↦ u_prev ⟨j.1, by omega⟩),
               fun j : Fin (t + 1) ↦ u_prev ⟨N + j.1, by omega⟩) =
              histFn (wBelOfYU q.2 u_prev, nextBelState P N
                (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                (u_prev (Fin.last k)) xy.2) := by
            refine Prod.ext (funext fun s ↦ ?_) (funext fun j ↦ rfl)
            cases s using Fin.lastCases with
            | last =>
              dsimp only [histFn]
              rw [Fin.snoc_last (α := fun _ ↦ BelState X Y U N), ← hnext_z]
              exact congrArg (trajBelStateFin P μ₀ N (t + 1) · _) (funext fun i ↦ rfl)
            | cast s' =>
              dsimp only [histFn, wBelOfYU]
              rw [Fin.snoc_castSucc (α := fun _ ↦ BelState X Y U N)]
              refine congrArg (fun y' ↦ trajBelStateFin P μ₀ N s'.1 y' _) (funext fun i ↦ ?_)
              have hs' : s'.castSucc.1 ≤ t := Nat.lt_succ_iff.mp s'.2
              have hi' : (⟨i.1, by omega⟩ : Fin (N + t + 2)) =
                  (⟨i.1, by omega⟩ : Fin (N + t + 1)).castSucc := Fin.ext rfl
              rw [hi', Fin.snoc_castSucc (α := fun _ ↦ Y) xy.2 q.2]
          rw [hhist_eq] at hstep_m
          change wPolicy γ k q.2 u_prev *
              (((γ.step (N + (t + 1))) (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2, u_prev)) {v} *
                f (wBelOfYU q.2 u_prev,
                  trajBelStateFin P μ₀ N (t + 1) (Fin.snoc (α := fun _ ↦ Y) q.2 xy.2) u_prev,
                  v)) = _
          rw [hnext_z, hstep_m]
        simp_rw [h_inner_v]
        have hm_qxy : ∀ v : U, Measurable fun q : (Fin (k + 1) → X) × (Fin (k + 1) → Y) ↦
            ∫⁻ xy : X × Y, wPolicy γ k q.2 u_prev *
              (γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev,
                nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                  (u_prev (Fin.last k)) xy.2)) {v} *
                f (wBelOfYU q.2 u_prev,
                  (nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                    (u_prev (Fin.last k)) xy.2, v)))
              ∂(stateObsStepKernel P (q.1 (Fin.last k), u_prev (Fin.last k))) := fun v ↦ by
          have hm_z_fn : Measurable fun p : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) × (X × Y) ↦
              nextBelState P N (trajBelStateFin P μ₀ N t p.1.2 (Fin.init u_prev))
                (u_prev (Fin.last k)) p.2.2 :=
            (measurable_nextBelState P N).comp
              (((((measurable_trajBelStateFin P μ₀ N t).comp
                (measurable_snd.prodMk measurable_const)).comp measurable_fst).prodMk
                measurable_const).prodMk (measurable_snd.comp measurable_snd))
          have hm_w_fn : Measurable fun p : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) × (X × Y) ↦
              wBelOfYU p.1.2 u_prev :=
            hm_wBel.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
          have hm_in : Measurable fun p : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) × (X × Y) ↦
              wPolicy γ k p.1.2 u_prev *
                (γ_hist.step (t + 1) (histFn (wBelOfYU p.1.2 u_prev,
                  nextBelState P N (trajBelStateFin P μ₀ N t p.1.2 (Fin.init u_prev))
                    (u_prev (Fin.last k)) p.2.2)) {v} *
                  f (wBelOfYU p.1.2 u_prev,
                    (nextBelState P N (trajBelStateFin P μ₀ N t p.1.2 (Fin.init u_prev))
                      (u_prev (Fin.last k)) p.2.2, v))) :=
            ((measurable_wPolicy γ k u_prev).comp (measurable_snd.comp measurable_fst)).mul
              ((((γ_hist.step (t + 1)).measurable_coe (measurableSet_singleton v)).comp
                (hm_histFn.comp (hm_w_fn.prodMk hm_z_fn))).mul
                (hf.comp (hm_w_fn.prodMk (hm_z_fn.prodMk measurable_const))))
          exact hm_in.lintegral_kernel_prod_right'
            (κ := (stateObsStepKernel P).comap (fun q ↦ (q.1 (Fin.last k), u_prev (Fin.last k)))
              (by fun_prop))
        rw [← lintegral_tsum fun v ↦ (hm_qxy v).aemeasurable]
        have hsum_xy : ∀ q : (Fin (k + 1) → X) × (Fin (k + 1) → Y),
            (∑' v : U, ∫⁻ xy : X × Y, wPolicy γ k q.2 u_prev *
              (γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev,
                nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                  (u_prev (Fin.last k)) xy.2)) {v} *
                f (wBelOfYU q.2 u_prev,
                  (nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                    (u_prev (Fin.last k)) xy.2, v)))
              ∂(stateObsStepKernel P (q.1 (Fin.last k), u_prev (Fin.last k)))) =
            wPolicy γ k q.2 u_prev * ∫⁻ xy : X × Y, ∫⁻ v : U,
              f (wBelOfYU q.2 u_prev, (nextBelState P N
                (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev)) (u_prev (Fin.last k)) xy.2, v))
              ∂(γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev,
                nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
                  (u_prev (Fin.last k)) xy.2)))
              ∂(stateObsStepKernel P (q.1 (Fin.last k), u_prev (Fin.last k))) := fun q ↦ by
          let nextZ : X × Y → BelState X Y U N := fun xy ↦
            nextBelState P N (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev))
              (u_prev (Fin.last k)) xy.2
          have hm_nextZ : Measurable nextZ :=
            (measurable_nextBelState P N).comp
              ((measurable_const.prodMk measurable_const).prodMk measurable_snd)
          have hm_xy_v : ∀ v : U, Measurable fun xy : X × Y ↦ wPolicy γ k q.2 u_prev *
              (γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev, nextZ xy)) {v} *
                f (wBelOfYU q.2 u_prev, (nextZ xy, v))) := fun v ↦
            measurable_const.mul ((((γ_hist.step (t + 1)).measurable_coe
              (measurableSet_singleton v)).comp
                (hm_histFn.comp (measurable_const.prodMk hm_nextZ))).mul
              (hf.comp (measurable_const.prodMk (hm_nextZ.prodMk measurable_const))))
          rw [← lintegral_tsum fun v ↦ (hm_xy_v v).aemeasurable]
          have hm_xy_in : Measurable fun xy : X × Y ↦ ∫⁻ v : U,
              f (wBelOfYU q.2 u_prev, (nextZ xy, v))
              ∂(γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev, nextZ xy))) := by
            have hm_tot : Measurable fun p : (X × Y) × U ↦
                f (wBelOfYU q.2 u_prev, (nextZ p.1, p.2)) :=
              hf.comp (measurable_const.prodMk
                ((hm_nextZ.comp measurable_fst).prodMk measurable_snd))
            exact hm_tot.lintegral_kernel_prod_right'
              (κ := (γ_hist.step (t + 1)).comap (fun xy : X × Y ↦ histFn (wBelOfYU q.2 u_prev,
                nextZ xy)) (hm_histFn.comp (measurable_const.prodMk hm_nextZ)))
          rw [← lintegral_const_mul _ hm_xy_in]
          refine lintegral_congr_ae (.of_forall fun xy ↦ ?_)
          dsimp only
          rw [ENNReal.tsum_mul_left, lintegral_countable']
          congr 1; exact tsum_congr fun v ↦ mul_comm _ _
        simp_rw [hsum_xy]
        let Φ : (Fin (k + 1) → Y) → Y → ℝ≥0∞ := fun y_prev y' ↦
          ∫⁻ v : U, f (wBelOfYU y_prev u_prev, (nextBelState P N
            (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev)) (u_prev (Fin.last k)) y', v))
            ∂(γ_hist.step (t + 1) (histFn (wBelOfYU y_prev u_prev,
              nextBelState P N (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev))
                (u_prev (Fin.last k)) y')))
        have hm_Φ : Measurable (Function.uncurry Φ) := by
          have hm_tot : Measurable fun p : ((Fin (k + 1) → Y) × Y) × U ↦
              f (wBelOfYU p.1.1 u_prev, (nextBelState P N
                (trajBelStateFin P μ₀ N t p.1.1 (Fin.init u_prev)) (u_prev (Fin.last k)) p.1.2,
                p.2)) :=
            hf.comp ((hm_wBel.comp ((measurable_fst.comp measurable_fst).prodMk
              measurable_const)).prodMk (((measurable_nextBelState P N).comp
                ((((measurable_trajBelStateFin P μ₀ N t).comp
                  ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk
                  measurable_const).prodMk (measurable_snd.comp measurable_fst))).prodMk
                measurable_snd))
          have hm_h : Measurable fun q : (Fin (k + 1) → Y) × Y ↦
              histFn (wBelOfYU q.1 u_prev, nextBelState P N
                (trajBelStateFin P μ₀ N t q.1 (Fin.init u_prev)) (u_prev (Fin.last k)) q.2) :=
            hm_histFn.comp ((hm_wBel.comp (measurable_fst.prodMk measurable_const)).prodMk
              ((measurable_nextBelState P N).comp
                ((((measurable_trajBelStateFin P μ₀ N t).comp
                  (measurable_fst.prodMk measurable_const)).prodMk measurable_const).prodMk
                  measurable_snd)))
          exact hm_tot.lintegral_kernel_prod_right' (κ := (γ_hist.step (t + 1)).comap _ hm_h)
        have hstep_PT : ∀ (y_prev : Fin (k + 1) → Y) (x_k : X),
            (∫⁻ xy : X × Y, Φ y_prev xy.2 ∂(stateObsStepKernel P (x_k, u_prev (Fin.last k)))) =
              ∫⁻ y' : Y, Φ y_prev y' ∂((P.O ∘ₖ P.T) (x_k, u_prev (Fin.last k))) :=
          fun y_prev x_k ↦ by
            have hm_Φy : Measurable (Φ y_prev) := hm_Φ.comp measurable_prodMk_left
            have hm_Φxy : Measurable fun xy : X × Y ↦ Φ y_prev xy.2 := hm_Φy.comp measurable_snd
            rw [stateObsStepKernel_def, Kernel.comp_apply, Kernel.comp_apply,
              Measure.lintegral_bind (Kernel.aemeasurable _) hm_Φxy.aemeasurable,
              Measure.lintegral_bind (Kernel.aemeasurable _) hm_Φy.aemeasurable]
            refine lintegral_congr_ae (.of_forall fun x₁ ↦ ?_)
            dsimp only
            change ∫⁻ xy, Φ y_prev (Prod.snd xy) ∂((Kernel.id ×ₖ P.O) x₁) = _
            rw [← lintegral_map hm_Φy measurable_snd]
            have hmap_snd : ((Kernel.id ×ₖ P.O) x₁).map Prod.snd = P.O x₁ := by
              ext S hS
              rw [Measure.map_apply measurable_snd hS,
                Kernel.id_prod_apply' P.O x₁ (measurable_snd hS)]
              rfl
            rw [hmap_snd]
        let G : (Fin (k + 1) → Y) → X → ℝ≥0∞ := fun y_prev x_k ↦
          wPolicy γ k y_prev u_prev *
            ∫⁻ y', Φ y_prev y' ∂((P.O ∘ₖ P.T) (x_k, u_prev (Fin.last k)))
        have hm_G : Measurable (Function.uncurry G) :=
          ((measurable_wPolicy γ k u_prev).comp measurable_fst).mul
            ((hm_Φ.comp ((measurable_fst.comp measurable_fst).prodMk
              measurable_snd)).lintegral_kernel_prod_right'
              (κ := (P.O ∘ₖ P.T).comap (fun p : (Fin (k + 1) → Y) × X ↦
                (p.2, u_prev (Fin.last k))) (measurable_snd.prodMk measurable_const)))
        have hLHS_G : (∫⁻ q, wPolicy γ k q.2 u_prev * ∫⁻ xy : X × Y, Φ q.2 xy.2
              ∂(stateObsStepKernel P (q.1 (Fin.last k), u_prev (Fin.last k)))
              ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev))) =
            ∫⁻ q, G q.2 (q.1 (Fin.last k)) ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev)) :=
          lintegral_congr_ae (.of_forall fun q ↦ by
            dsimp only [G]; rw [hstep_PT q.2 (q.1 (Fin.last k))])
        rw [hLHS_G, lintegral_openLoopStateObsKernel_last_eq P N t μ₀ (Fin.init u_prev) hm_G]
        have hfilt_eq : ∀ y_prev : Fin (k + 1) → Y,
            (∫⁻ x_k, G y_prev x_k ∂(filterKernel P N
              ((fwdPriorFin P μ₀ t (Nat.le_add_left t N) y_prev (Fin.init u_prev),
                fun j : Fin N ↦ (Fin.init u_prev) ⟨t + j.1, by omega⟩),
               fun i : Fin (N + 1) ↦ y_prev ⟨t + i.1, by omega⟩))) =
              wPolicy γ k y_prev u_prev * ∫⁻ z_next, ∫⁻ v, f (wBelOfYU y_prev u_prev, (z_next, v))
                ∂(γ_hist.step (t + 1) (histFn (wBelOfYU y_prev u_prev, z_next)))
                ∂(finMemBelKernel P N
                  (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev), u_prev (Fin.last k))) := by
          intro y_prev
          let z_t := trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev)
          have hz_t_eq : ((z_t.1, z_t.2.2), z_t.2.1) =
              ((fwdPriorFin P μ₀ t (Nat.le_add_left t N) y_prev (Fin.init u_prev),
                fun j : Fin N ↦ (Fin.init u_prev) ⟨t + j.1, by omega⟩),
               fun i : Fin (N + 1) ↦ y_prev ⟨t + i.1, by omega⟩) := by
            dsimp only [z_t]; rw [trajBelStateFin_def]
          have hm_pt : Measurable fun x_k : X ↦
              ∫⁻ y', Φ y_prev y' ∂((P.O ∘ₖ P.T) (x_k, u_prev (Fin.last k))) :=
            (hm_Φ.comp (measurable_const.prodMk measurable_snd)).lintegral_kernel_prod_right'
              (κ := (P.O ∘ₖ P.T).comap (fun x_k : X ↦ (x_k, u_prev (Fin.last k)))
                (measurable_id.prodMk measurable_const))
          dsimp only [G]
          rw [lintegral_const_mul _ hm_pt]
          congr 1
          have hm_Ψ : Measurable fun z_next : BelState X Y U N ↦
              ∫⁻ v : U, f (wBelOfYU y_prev u_prev, (z_next, v))
                ∂(γ_hist.step (t + 1) (histFn (wBelOfYU y_prev u_prev, z_next))) :=
            (hf.comp (measurable_const.prodMk
              (measurable_fst.prodMk measurable_snd))).lintegral_kernel_prod_right'
              (κ := (γ_hist.step (t + 1)).comap
                (fun z_next : BelState X Y U N ↦ histFn (wBelOfYU y_prev u_prev, z_next))
                (hm_histFn.comp (measurable_const.prodMk measurable_id)))
          have hm_nb : Measurable fun y' : Y ↦ nextBelState P N z_t (u_prev (Fin.last k)) y' :=
            (measurable_nextBelState P N).comp
              (measurable_prodMk_left (x := (z_t, u_prev (Fin.last k))))
          have hfin_map : finMemBelKernel P N (z_t, u_prev (Fin.last k)) =
              (nextObsKernel P N (z_t, u_prev (Fin.last k))).map
                (fun y' ↦ nextBelState P N z_t (u_prev (Fin.last k)) y') := by
            rw [finMemBelKernel_def, Kernel.map_apply _ (measurable_nextBelState P N)]
            have hprod : (Kernel.id ×ₖ nextObsKernel P N) (z_t, u_prev (Fin.last k)) =
                (nextObsKernel P N (z_t, u_prev (Fin.last k))).map
                  (Prod.mk (z_t, u_prev (Fin.last k))) := by
              ext B hB
              rw [Kernel.id_prod_apply' (nextObsKernel P N) (z_t, u_prev (Fin.last k)) hB,
                Measure.map_apply measurable_prodMk_left hB]
            rw [hprod, Measure.map_map (measurable_nextBelState P N) measurable_prodMk_left]
            rfl
          rw [hfin_map, lintegral_map hm_Ψ hm_nb]
          have hnext_obs : nextObsKernel P N (z_t, u_prev (Fin.last k)) =
              (P.O ∘ₖ P.T) ∘ₘ ((filterKernel P N ((z_t.1, z_t.2.2), z_t.2.1)).prod
                (Measure.dirac (u_prev (Fin.last k)))) := by
            rw [nextObsKernel_def, Kernel.comp_apply]
            congr 1
            rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.deterministic_apply]
          have hm_Φy : Measurable (Φ y_prev) := hm_Φ.comp measurable_prodMk_left
          have hm_Φ2 : Measurable fun q : (X × U) × Y ↦ Φ y_prev q.2 :=
            hm_Φy.comp measurable_snd
          have hm_pt2 : Measurable fun p : X × U ↦ ∫⁻ y', Φ y_prev y' ∂((P.O ∘ₖ P.T) p) :=
            hm_Φ2.lintegral_kernel_prod_right' (κ := P.O ∘ₖ P.T)
          rw [hnext_obs, hz_t_eq, Measure.lintegral_bind (Kernel.aemeasurable _) hm_Φy.aemeasurable,
            lintegral_prod _ hm_pt2.aemeasurable]
          refine lintegral_congr_ae (.of_forall fun x_k ↦ ?_)
          dsimp only
          have hm_xu : Measurable fun q : U × Y ↦ Φ y_prev q.2 := hm_Φy.comp measurable_snd
          have hm_xu_ker : Measurable fun u' : U ↦
              ∫⁻ y', Φ y_prev y' ∂((P.O ∘ₖ P.T) (x_k, u')) :=
            hm_xu.lintegral_kernel_prod_right'
              (κ := (P.O ∘ₖ P.T).comap (fun u' : U ↦ (x_k, u'))
                (measurable_const.prodMk measurable_id))
          rw [lintegral_dirac' (f := fun u' ↦ ∫⁻ y', Φ y_prev y' ∂((P.O ∘ₖ P.T) (x_k, u')))
            (u_prev (Fin.last k)) hm_xu_ker]
        simp_rw [hfilt_eq]
        have hm_yonly : Measurable fun y_prev : Fin (k + 1) → Y ↦
            wPolicy γ k y_prev u_prev * ∫⁻ z_next, ∫⁻ v, f (wBelOfYU y_prev u_prev, (z_next, v))
              ∂(γ_hist.step (t + 1) (histFn (wBelOfYU y_prev u_prev, z_next)))
              ∂(finMemBelKernel P N
                (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev), u_prev (Fin.last k))) := by
          have hm_g : Measurable fun y_prev : Fin (k + 1) → Y ↦
              ∫⁻ z_next, ∫⁻ v, f (wBelOfYU y_prev u_prev, (z_next, v))
                ∂(γ_hist.step (t + 1) (histFn (wBelOfYU y_prev u_prev, z_next)))
                ∂(finMemBelKernel P N
                  (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev), u_prev (Fin.last k))) := by
            have hm_inner_arg : Measurable fun q : ((Fin (k + 1) → Y) × BelState X Y U N) × U ↦
                f (wBelOfYU q.1.1 u_prev, (q.1.2, q.2)) :=
              hf.comp ((hm_wBel.comp ((measurable_fst.comp measurable_fst).prodMk
                measurable_const)).prodMk
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            have hm_inner : Measurable fun p : (Fin (k + 1) → Y) × BelState X Y U N ↦
                ∫⁻ v, f (wBelOfYU p.1 u_prev, (p.2, v))
                  ∂(γ_hist.step (t + 1) (histFn (wBelOfYU p.1 u_prev, p.2))) :=
              hm_inner_arg.lintegral_kernel_prod_right'
                (κ := (γ_hist.step (t + 1)).comap
                  (fun p : (Fin (k + 1) → Y) × BelState X Y U N ↦
                    histFn (wBelOfYU p.1 u_prev, p.2))
                  (hm_histFn.comp ((hm_wBel.comp (measurable_fst.prodMk measurable_const)).prodMk
                    measurable_snd)))
            let g_fb : (Fin (k + 1) → Y) → BelState X Y U N × U := fun y_prev ↦
              (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev), u_prev (Fin.last k))
            have hm_g_fb : Measurable g_fb :=
              ((measurable_trajBelStateFin P μ₀ N t).comp
                (measurable_id.prodMk measurable_const)).prodMk measurable_const
            let κ_fb : Kernel (Fin (k + 1) → Y) (BelState X Y U N) :=
              (finMemBelKernel P N).comap g_fb hm_g_fb
            have : IsMarkovKernel κ_fb := Kernel.IsMarkovKernel.comap _ hm_g_fb
            exact hm_inner.lintegral_kernel_prod_right' (κ := κ_fb)
          exact (measurable_wPolicy γ k u_prev).mul hm_g
        have hfst_open : (openLoopLastKernel P k (μ₀, Fin.init u_prev)).fst =
            (openLoopStateObsKernel P k (μ₀, Fin.init u_prev)).map Prod.snd := by
          rw [openLoopLastKernel_def, Kernel.map_apply _ (by fun_prop), Measure.fst,
            Measure.map_map measurable_fst (by fun_prop)]
          rfl
        rw [hfst_open, lintegral_map hm_yonly measurable_snd]
      simp_rw [hterm_eq]
      let innerF : (Π _ : Finset.Iic t, BelState X Y U N × U) → ℝ≥0∞ := fun w ↦
        ∫⁻ z_next, ∫⁻ v, f (w, (z_next, v))
          ∂(γ_hist.step (t + 1) (histFn (w, z_next)))
          ∂(finMemBelKernel P N (w ⟨t, Finset.mem_Iic.mpr le_rfl⟩))
      have hm_innerF : Measurable innerF := by
        have hm_in_arg : Measurable fun q :
            ((Π _ : Finset.Iic t, BelState X Y U N × U) × BelState X Y U N) × U ↦
            f (q.1.1, (q.1.2, q.2)) :=
          hf.comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hm_in : Measurable fun p : (Π _ : Finset.Iic t, BelState X Y U N × U) ×
            BelState X Y U N ↦ ∫⁻ v, f (p.1, (p.2, v)) ∂(γ_hist.step (t + 1) (histFn p)) :=
          hm_in_arg.lintegral_kernel_prod_right'
            (κ := (γ_hist.step (t + 1)).comap histFn hm_histFn)
        let κ_fb2 : Kernel (Π _ : Finset.Iic t, BelState X Y U N × U) (BelState X Y U N) :=
          (finMemBelKernel P N).comap
            (fun w : Π _ : Finset.Iic t, BelState X Y U N × U ↦
              w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
        have : IsMarkovKernel κ_fb2 := Kernel.IsMarkovKernel.comap _ (measurable_pi_apply _)
        exact hm_in.lintegral_kernel_prod_right' (κ := κ_fb2)
      let f_k : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × (Fin (k + 1) → U) → ℝ≥0∞ :=
        fun p ↦ innerF (wBelOfYU p.2.1 p.2.2)
      have hm_fk : Measurable f_k :=
        hm_innerF.comp (hm_wBel.comp measurable_snd)
      have hback := (lintegral_pomdpTrajLaw_prefix P μ₀ γ k hm_fk).symm
      have hfk_eq : ∀ (y_prev : Fin (k + 1) → Y) (u_prev : Fin (k + 1) → U),
          (wBelOfYU y_prev u_prev) ⟨t, Finset.mem_Iic.mpr le_rfl⟩ =
            (trajBelStateFin P μ₀ N t y_prev (Fin.init u_prev), u_prev (Fin.last k)) := by
        intro y_prev u_prev
        refine Prod.ext ?_ rfl
        dsimp only [wBelOfYU]
        exact congrArg (trajBelStateFin P μ₀ N t · _) rfl
      have hsum_match : (∑' u_prev : Fin (k + 1) → U,
          ∫⁻ q, wPolicy γ k q.2 u_prev *
            ∫⁻ z_next, ∫⁻ v, f (wBelOfYU q.2 u_prev, (z_next, v))
              ∂(γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev, z_next)))
              ∂(finMemBelKernel P N
                (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev), u_prev (Fin.last k)))
            ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev))) =
          ∫⁻ ω, innerF (Preorder.frestrictLe t (belPath ω))
            ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) := by
        have hcongr : ∀ u_prev : Fin (k + 1) → U,
            (∫⁻ q, wPolicy γ k q.2 u_prev *
              ∫⁻ z_next, ∫⁻ v, f (wBelOfYU q.2 u_prev, (z_next, v))
                ∂(γ_hist.step (t + 1) (histFn (wBelOfYU q.2 u_prev, z_next)))
                ∂(finMemBelKernel P N
                  (trajBelStateFin P μ₀ N t q.2 (Fin.init u_prev), u_prev (Fin.last k)))
              ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev))) =
            ∫⁻ q, wPolicy γ k q.2 u_prev * f_k (q.1, q.2, u_prev)
              ∂(openLoopStateObsKernel P k (μ₀, Fin.init u_prev)) := fun u_prev ↦
          lintegral_congr_ae (.of_forall fun q ↦ by
            dsimp only [f_k, innerF]; rw [hfk_eq q.2 u_prev])
        simp_rw [hcongr]
        rw [hback]
        refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [f_k]
        congr 1
        refine funext fun ⟨s, hs⟩ ↦ Prod.ext ?_ rfl
        dsimp only [Preorder.frestrictLe_apply, belPath, wBelOfYU]
        rw [trajBelState_def]
      rw [hsum_match]
      change ∫⁻ ω, innerF ((Preorder.frestrictLe t ∘ belPath) ω)
          ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) = _
      rw [← lintegral_map hm_innerF ((Preorder.measurable_frestrictLe t).comp hm_belPath), ih]
      have hRHS_cp : ((mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist).map
          (Preorder.frestrictLe t)) ⊗ₘ
            mdpHistStepKernel (finMemBelKernel P N) γ_hist t =
          (mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist).map
            (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) := by
        rw [mdpHistLaw_def]
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      have hRHS_eval : (∫⁻ ω, f (Preorder.frestrictLe t ω, ω (t + 1))
            ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist)) =
          ∫⁻ w, ∫⁻ zu : BelState X Y U N × U, f (w, zu)
            ∂(mdpHistStepKernel (finMemBelKernel P N) γ_hist t w)
            ∂((mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist).map
              (Preorder.frestrictLe t)) := by
        rw [← lintegral_map hf ((Preorder.measurable_frestrictLe t).prodMk
            (measurable_pi_apply (t + 1))), ← hRHS_cp, Measure.lintegral_compProd hf]
      rw [hRHS_eval]
      refine lintegral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only [innerF]
      rw [mdpHistStepKernel_def]
      dsimp only
      have hm_zu : Measurable fun zu : BelState X Y U N × U ↦ f (w, zu) :=
        hf.comp measurable_prodMk_left
      rw [Kernel.lintegral_compProd _ _ w hm_zu]
      refine lintegral_congr_ae (.of_forall fun z_next ↦ ?_)
      rfl
    ext A hA
    change (pomdpTrajLaw P (μ₀ : Measure X) γ).map (Preorder.frestrictLe (t + 1) ∘ belPath) A =
      (mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist).map
        (Preorder.frestrictLe (t + 1)) A
    let indA : (Π _ : Finset.Iic (t + 1), BelState X Y U N × U) → ℝ≥0∞ := A.indicator 1
    have hind_m : Measurable indA := measurable_const.indicator hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
      lintegral_map hind_m ((Preorder.measurable_frestrictLe (t + 1)).comp hm_belPath),
      lintegral_map hind_m (Preorder.measurable_frestrictLe (t + 1))]
    have hcomp_L : (fun ω : ℕ → X × Y × U ↦ indA ((Preorder.frestrictLe (t + 1) ∘ belPath) ω)) =
        fun ω ↦ (indA ∘ fSnoc) (Preorder.frestrictLe t (belPath ω), belPath ω (t + 1)) := by
      funext ω; dsimp only [Function.comp_apply]; rw [hf_eq (belPath ω)]
    have hcomp_R : (fun ω : ℕ → BelState X Y U N × U ↦ indA (Preorder.frestrictLe (t + 1) ω)) =
        fun ω ↦ (indA ∘ fSnoc) (Preorder.frestrictLe t ω, ω (t + 1)) := by
      funext ω; dsimp only [Function.comp_apply]; rw [hf_eq ω]
    change (∫⁻ a, indA ((Preorder.frestrictLe (t + 1) ∘ belPath) a)
        ∂(pomdpTrajLaw P (μ₀ : Measure X) γ)) =
      ∫⁻ a, indA (Preorder.frestrictLe (t + 1) a)
        ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ γInit) γ_hist)
    rw [hcomp_L, hcomp_R]
    exact hpair_eq (hind_m.comp hm_snoc)

end BayesianFilterBridge

end Papers.arxiv_2601_00151

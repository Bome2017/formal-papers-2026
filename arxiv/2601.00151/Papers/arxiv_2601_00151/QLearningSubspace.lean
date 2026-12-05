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

public import Papers.arxiv_2601_00151.QLearningCovariance

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Sharp $L^2$-Contraction of Projected Optimal Q-Bellman Operator on $\mathrm{span}(\Phi)$

Formalizes the sharp repaired contraction theorem (Proposition 5 on $\mathrm{span}(\Phi)$ under
`IsUniformGreedyCovDominated`) from Section 3.1 of `arXiv:2601.00151v1`, under standard Lean
axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 3.1.

## Formalization notes

See `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Sharp Contraction of $\Pi T$ on $\mathrm{span}(\Phi)$ (Proposition 5 Repair) -/

section GreedySubspaceContraction

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {d : ℕ}

private lemma integrable_bdd_of_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma memLp_optQBellman_linear {π_SU : Measure (S × U)} [IsFiniteMeasure π_SU]
    {c : S → U → ℝ} (hc : MemLp (Function.uncurry c) 2 π_SU)
    {η : Kernel (S × U) S} [IsMarkovKernel η] {φ : Fin d → S × U → ℝ}
    (hφ : IsUnitBoundedBasis φ) {γSel : EuclideanSpace ℝ (Fin d) → S → U}
    (hγ : IsGreedySelector φ γSel) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (optQBellmanFun c η β (linearApprox φ θ)) 2 π_SU := by
  let V : S → ℝ := fun s₁ ↦ sInf (Set.range fun v : U ↦ linearApprox φ θ (s₁, v))
  have hV_sm : StronglyMeasurable V := (measurable_greedyMin hφ hγ θ).stronglyMeasurable
  have hK_lp : MemLp (fun su : S × U ↦ β * ∫ s₁, V s₁ ∂(η su)) 2 π_SU := by
    refine MemLp.of_bound (stronglyMeasurable_const.mul hV_sm.integral_kernel).aestronglyMeasurable
      (|β| * ∑ i : Fin d, |θ.ofLp i|) (Filter.Eventually.of_forall fun su ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    have hnorm := norm_integral_le_integral_norm (μ := η su) V
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans ((integral_mono_ae
      (integrable_bdd_of_measurable (measurable_greedyMin hφ hγ θ)
        (abs_greedyMin_le hφ hγ θ)).norm (integrable_const _)
      (Filter.Eventually.of_forall (abs_greedyMin_le hφ hγ θ))).trans (by simp))
  rw [optQBellmanFun_def]
  exact hc.add hK_lp

/-- $L^2(\pi_{SU})$ lift of `optQBellmanFun` evaluated at $\theta^\intercal \Phi$. -/
noncomputable def optQBellmanLinearLp (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU]
    {c : S → U → ℝ} (hc : MemLp (Function.uncurry c) 2 π_SU)
    (η : Kernel (S × U) S) [IsMarkovKernel η] {φ : Fin d → S × U → ℝ}
    (hφ : IsUnitBoundedBasis φ) {γSel : EuclideanSpace ℝ (Fin d) → S → U}
    (hγ : IsGreedySelector φ γSel) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Lp ℝ 2 π_SU :=
  (memLp_optQBellman_linear hc hφ hγ β θ).toLp (optQBellmanFun c η β (linearApprox φ θ))

/-- Proposition 5 (sharp repaired contraction bound on $\mathrm{span}(\Phi)$): under
`IsUniformGreedyCovDominated` with factor $\kappa \in [0, 1)$ and $\eta \circ_{\mathrm{m}}
\pi_{SU} = \pi_S$, the projected optimal Q-Bellman map satisfies
$\|\Pi T(\theta_f^\intercal \Phi) - \Pi T(\theta_g^\intercal \Phi)\|_2 \le \kappa
\|\theta_f^\intercal \Phi - \theta_g^\intercal \Phi\|_2$ for all $\theta_f, \theta_g \in
\mathbb{R}^d$. -/
theorem norm_featureProj_optQBellman_sub_le {π_SU : Measure (S × U)} [IsFiniteMeasure π_SU]
    {π_S : Measure S} [IsFiniteMeasure π_S] {c : S → U → ℝ}
    (hc : MemLp (Function.uncurry c) 2 π_SU) {η : Kernel (S × U) S} [IsMarkovKernel η]
    (hη : η ∘ₘ π_SU = π_S) {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    {γSel : EuclideanSpace ℝ (Fin d) → S → U} (hγ : IsGreedySelector φ γSel)
    {β κ : ℝ} (_hβ₀ : 0 ≤ β) (hDom : IsUniformGreedyCovDominated π_SU π_S φ γSel β κ)
    (θ_f θ_g : EuclideanSpace ℝ (Fin d)) :
    ‖featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_f) -
        featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_g)‖ ≤
      κ * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ := by
  obtain ⟨hκ₀, _, hDom_psd⟩ := isUniformGreedyCovDominated_iff.mp hDom
  let V : EuclideanSpace ℝ (Fin d) → S → ℝ :=
    fun θ s₁ ↦ sInf (Set.range fun v : U ↦ linearApprox φ θ (s₁, v))
  let δV : S → ℝ := fun s₁ ↦ V θ_f s₁ - V θ_g s₁
  have hV_meas : ∀ θ, Measurable (V θ) := measurable_greedyMin hφ hγ
  have hV_bdd : ∀ θ s₁, |V θ s₁| ≤ ∑ i : Fin d, |θ.ofLp i| := abs_greedyMin_le hφ hγ
  have hδV_meas : Measurable δV := (hV_meas θ_f).sub (hV_meas θ_g)
  let B_δ : ℝ := (∑ i : Fin d, |θ_f.ofLp i|) + ∑ i : Fin d, |θ_g.ofLp i|
  have hδV_bdd : ∀ s₁, |δV s₁| ≤ B_δ := fun s₁ ↦
    (abs_sub _ _).trans (add_le_add (hV_bdd θ_f s₁) (hV_bdd θ_g s₁))
  have hδV2_bdd : ∀ s₁, |δV s₁ ^ 2| ≤ B_δ ^ 2 := fun s₁ ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hδV_bdd s₁) 2
  have hint_δ2_S : Integrable (fun s₁ ↦ δV s₁ ^ 2) π_S :=
    integrable_bdd_of_measurable (hδV_meas.pow_const 2) hδV2_bdd
  have hproj_le : ‖featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_f) -
      featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_g)‖ ≤
      ‖optQBellmanLinearLp π_SU hc η hφ hγ β θ_f -
        optQBellmanLinearLp π_SU hc η hφ hγ β θ_g‖ := by
    rw [← map_sub, featureProj_def]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (Submodule.starProjection_norm_le (K := featureSubspace π_SU hφ)))
  have hbell_sq : ‖optQBellmanLinearLp π_SU hc η hφ hγ β θ_f -
      optQBellmanLinearLp π_SU hc η hφ hγ β θ_g‖ ^ 2 ≤ β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂π_S := by
    have hsub_lp : optQBellmanLinearLp π_SU hc η hφ hγ β θ_f -
        optQBellmanLinearLp π_SU hc η hφ hγ β θ_g =
        ((memLp_optQBellman_linear hc hφ hγ β θ_f).sub
          (memLp_optQBellman_linear hc hφ hγ β θ_g)).toLp
          (optQBellmanFun c η β (linearApprox φ θ_f) -
            optQBellmanFun c η β (linearApprox φ θ_g)) := (MemLp.toLp_sub _ _).symm
    rw [hsub_lp, norm_sq_toLp]
    have hpt : ∀ su : S × U,
        (optQBellmanFun c η β (linearApprox φ θ_f) -
          optQBellmanFun c η β (linearApprox φ θ_g)) su ^ 2 ≤
          β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂(η su) := by
      intro su
      have hint_f : Integrable (V θ_f) (η su) :=
        integrable_bdd_of_measurable (hV_meas θ_f) (hV_bdd θ_f)
      have hint_g : Integrable (V θ_g) (η su) :=
        integrable_bdd_of_measurable (hV_meas θ_g) (hV_bdd θ_g)
      have hint_δ2 : Integrable (fun s₁ ↦ δV s₁ ^ 2) (η su) :=
        integrable_bdd_of_measurable (hδV_meas.pow_const 2) hδV2_bdd
      simp only [Pi.sub_apply, optQBellmanFun_apply, add_sub_add_left_eq_sub, ← mul_sub, mul_pow]
      change β ^ 2 * (∫ s₁, V θ_f s₁ ∂(η su) - ∫ s₁, V θ_g s₁ ∂(η su)) ^ 2 ≤
        β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂(η su)
      rw [← integral_sub hint_f hint_g]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
      let m := ∫ s₁, δV s₁ ∂(η su)
      have h0 : 0 ≤ ∫ s₁, (δV s₁ - m) ^ 2 ∂(η su) := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_δ : Integrable δV (η su) := hint_f.sub hint_g
      have hint_lin : Integrable (fun s₁ ↦ 2 * m * δV s₁) (η su) := hint_δ.const_mul (2 * m)
      have hint_diff : Integrable (fun s₁ ↦ δV s₁ ^ 2 - 2 * m * δV s₁) (η su) :=
        hint_δ2.sub hint_lin
      have hexp : ∫ s₁, (δV s₁ - m) ^ 2 ∂(η su) =
          ∫ s₁, δV s₁ ^ 2 ∂(η su) - 2 * m * (∫ s₁, δV s₁ ∂(η su)) + m ^ 2 := by
        have hfn : (fun s₁ ↦ (δV s₁ - m) ^ 2) =
            fun s₁ ↦ (δV s₁ ^ 2 - 2 * m * δV s₁) + m ^ 2 := funext fun _ ↦ by ring
        rw [hfn, integral_add hint_diff (integrable_const (m ^ 2)),
          integral_sub hint_δ2 hint_lin, integral_const_mul, integral_const,
          probReal_univ, one_smul]
      change m ^ 2 ≤ ∫ s₁, δV s₁ ^ 2 ∂(η su)
      linarith [h0, hexp]
    have hint_lhs : Integrable (fun su ↦
        (optQBellmanFun c η β (linearApprox φ θ_f) -
          optQBellmanFun c η β (linearApprox φ θ_g)) su ^ 2) π_SU :=
      ((memLp_optQBellman_linear hc hφ hγ β θ_f).sub
        (memLp_optQBellman_linear hc hφ hγ β θ_g)).integrable_sq
    have hint_rhs : Integrable (fun su ↦ β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂(η su)) π_SU := by
      refine Integrable.of_bound
        (stronglyMeasurable_const.mul
          (hδV_meas.pow_const 2).stronglyMeasurable.integral_kernel).aestronglyMeasurable
        (β ^ 2 * B_δ ^ 2) (Filter.Eventually.of_forall fun su ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg β)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
      have hn := norm_integral_le_integral_norm (μ := η su) (fun s₁ ↦ δV s₁ ^ 2)
      simp only [Real.norm_eq_abs] at hn
      exact hn.trans ((integral_mono_ae
        (integrable_bdd_of_measurable (hδV_meas.pow_const 2) hδV2_bdd).norm (integrable_const _)
        (Filter.Eventually.of_forall fun s₁ ↦ by
          simpa only [Real.norm_eq_abs] using hδV2_bdd s₁)).trans (by simp))
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_const_mul, ← hη]
    congr 1
    exact (Measure.integral_bind (K := η) η.aemeasurable
      (by rwa [show π_SU.bind η = η ∘ₘ π_SU from rfl, hη])).symm
  let δθ := θ_f - θ_g
  let Δ : S × U → ℝ := linearApprox φ δθ
  let C_Δ : ℝ := ∑ i : Fin d, |δθ.ofLp i|
  have hΔ_bdd : ∀ su, |Δ su| ≤ C_Δ := abs_linearApprox_le_sum hφ δθ
  have hRiemann : ∀ N : ℕ, 1 ≤ N →
      β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂π_S ≤
        κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 +
          β ^ 2 * π_S.real Set.univ * (8 * C_Δ ^ 2 / (N : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    let θ_k : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun k ↦ (1 - (k : ℝ) / N) • θ_g + ((k : ℝ) / N) • θ_f
    have hθ_0 : θ_k 0 = θ_g := by simp [θ_k]
    have hθ_N : θ_k N = θ_f := by simp [θ_k, div_self hN_pos.ne']
    have hstep_lin : ∀ k su,
        linearApprox φ (θ_k (k + 1)) su - linearApprox φ (θ_k k) su = (N : ℝ)⁻¹ * Δ su := by
      intro k su
      have hdiff : θ_k (k + 1) - θ_k k = (N : ℝ)⁻¹ • δθ := by
        ext i; simp only [θ_k, δθ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp; ring
      rw [linearApprox_apply, linearApprox_apply, ← inner_sub_left, hdiff, inner_smul_left,
        starRingEnd_apply, star_trivial, ← linearApprox_apply]
    let A_N : S → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s)
    let B_N : S → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k (k + 1)) s)
    have hsand : ∀ s : S, B_N s ≤ δV s ∧ δV s ≤ A_N s := by
      intro s
      have htel : δV s = ∑ k ∈ Finset.range N, (V (θ_k (k + 1)) s - V (θ_k k) s) := by
        rw [Finset.sum_range_sub (fun k ↦ V (θ_k k) s) N, hθ_N, hθ_0]
      rw [htel]; constructor
      · simp only [B_N, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 : V (θ_k (k + 1)) s = linearApprox φ (θ_k (k + 1)) (s, γSel (θ_k (k + 1)) s) :=
          ((isGreedySelector_iff.mp hγ).2 _ s).symm
        have h0 : V (θ_k k) s ≤ linearApprox φ (θ_k k) (s, γSel (θ_k (k + 1)) s) := by
          dsimp only [V]; rw [← (isGreedySelector_iff.mp hγ).2 _ s]
          rw [(isGreedySelector_iff.mp hγ).2 _ s]
          exact csInf_le (bddBelow_range_linearApprox hφ _ s) ⟨_, rfl⟩
        linarith [hstep_lin k (s, γSel (θ_k (k + 1)) s)]
      · simp only [A_N, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have h0 : V (θ_k k) s = linearApprox φ (θ_k k) (s, γSel (θ_k k) s) :=
          ((isGreedySelector_iff.mp hγ).2 _ s).symm
        have h1 : V (θ_k (k + 1)) s ≤ linearApprox φ (θ_k (k + 1)) (s, γSel (θ_k k) s) := by
          dsimp only [V]; rw [← (isGreedySelector_iff.mp hγ).2 _ s]
          rw [(isGreedySelector_iff.mp hγ).2 _ s]
          exact csInf_le (bddBelow_range_linearApprox hφ _ s) ⟨_, rfl⟩
        linarith [hstep_lin k (s, γSel (θ_k k) s)]
    have hpt_N : ∀ s : S, δV s ^ 2 ≤
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s) ^ 2) + 8 * C_Δ ^ 2 / N := by
      intro s
      have hAB : |A_N s - B_N s| ≤ 2 * C_Δ / N := by
        have htel : A_N s - B_N s =
            (N : ℝ)⁻¹ * (Δ (s, γSel θ_g s) - Δ (s, γSel θ_f s)) := by
          simp only [A_N, B_N, ← mul_sub, ← Finset.sum_sub_distrib]
          have hsub := Finset.sum_range_sub (fun k ↦ Δ (s, γSel (θ_k k) s)) N
          have hneg : (∑ k ∈ Finset.range N,
              (Δ (s, γSel (θ_k k) s) - Δ (s, γSel (θ_k (k + 1)) s))) =
              -(∑ k ∈ Finset.range N,
                (Δ (s, γSel (θ_k (k + 1)) s) - Δ (s, γSel (θ_k k) s))) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hneg, hsub, hθ_N, hθ_0]; ring
        rw [htel, abs_mul, abs_inv, abs_of_pos hN_pos, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hΔ_bdd (s, γSel θ_g s), hΔ_bdd (s, γSel θ_f s)]))
          (inv_nonneg.mpr hN_pos.le)
      have hA_bdd : |A_N s| ≤ C_Δ := by
        rw [abs_mul, abs_inv, abs_of_pos hN_pos]
        exact (inv_mul_le_iff₀ hN_pos).mpr <| (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun _ _ ↦ hΔ_bdd _).trans_eq (by simp)
      have hδ_abs : |δV s| ≤ |A_N s| + 2 * C_Δ / N := by
        rcases hsand s with ⟨h1, h2⟩
        have habs : |δV s| ≤ |A_N s| + |A_N s - B_N s| := by
          rw [abs_le]; constructor <;>
            cases le_or_gt 0 (A_N s) <;> cases le_or_gt 0 (A_N s - B_N s) <;>
            simp only [abs_of_nonneg, abs_of_neg, *] <;> linarith
        linarith
      have hA_jensen : A_N s ^ 2 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s) ^ 2 := by
        have h0 : 0 ≤ ∑ k ∈ Finset.range N, (Δ (s, γSel (θ_k k) s) - A_N s) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 : ∀ k, (Δ (s, γSel (θ_k k) s) - A_N s) ^ 2 =
            Δ (s, γSel (θ_k k) s) ^ 2 - 2 * A_N s * Δ (s, γSel (θ_k k) s) + A_N s ^ 2 :=
          fun _ ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
        have hsum_A : ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s) = (N : ℝ) * A_N s := by
          simp [A_N, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne']
        rw [hsum_A] at h0
        exact (le_inv_mul_iff₀ hN_pos).mpr (by linarith)
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have hdiv2 : (2 * C_Δ / N) ^ 2 ≤ 4 * C_Δ ^ 2 / N := by
        have h4 : (2 * C_Δ) ^ 2 = 4 * C_Δ ^ 2 := by ring
        rw [div_pow, h4, sq (N : ℝ)]
        have hle := div_le_div_of_nonneg_left (a := 4 * C_Δ ^ 2) (by positivity)
          (by linarith : (0 : ℝ) < N * 1) (mul_le_mul_of_nonneg_left hN1 hN_pos.le)
        simpa only [mul_one] using hle
      calc
        δV s ^ 2 = |δV s| ^ 2 := (sq_abs _).symm
        _ ≤ (|A_N s| + 2 * C_Δ / N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
        _ = A_N s ^ 2 + 2 * |A_N s| * (2 * C_Δ / N) + (2 * C_Δ / N) ^ 2 := by
            have hsqA : |A_N s| ^ 2 = A_N s ^ 2 := sq_abs _; ring_nf; rw [hsqA]; ring
        _ ≤ A_N s ^ 2 + 2 * C_Δ * (2 * C_Δ / N) + 4 * C_Δ ^ 2 / N := by gcongr
        _ = A_N s ^ 2 + 8 * C_Δ ^ 2 / N := by ring
        _ ≤ ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s) ^ 2) + 8 * C_Δ ^ 2 / N := by
            linarith
    have hint_k : ∀ k : ℕ, Integrable (fun s ↦ Δ (s, γSel (θ_k k) s) ^ 2) π_S := by
      intro k
      have hm_lin : Measurable fun s ↦ Δ (s, γSel (θ_k k) s) := by
        have hEq : (fun s ↦ Δ (s, γSel (θ_k k) s)) =
            fun s ↦ ∑ i : Fin d, δθ.ofLp i * φ i (s, γSel (θ_k k) s) :=
          funext fun s ↦ linearApprox_eq_sum φ δθ _
        rw [hEq]
        exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
          (((isUnitBoundedBasis_iff.mp hφ).1 i).comp
            (measurable_id.prodMk ((isGreedySelector_iff.mp hγ).1 (θ_k k))))
      exact integrable_bdd_of_measurable (hm_lin.pow_const 2) fun s ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd _) 2
    have hint_sum : Integrable
        (fun s ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s) ^ 2) π_S :=
      (integrable_finset_sum_fun _ fun k _ ↦ hint_k k).const_mul _
    have hint_int : ∫ s₁, δV s₁ ^ 2 ∂π_S ≤
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ s, Δ (s, γSel (θ_k k) s) ^ 2 ∂π_S) +
          π_S.real Set.univ * (8 * C_Δ ^ 2 / N) := by
      refine (integral_mono hint_δ2_S (hint_sum.add (integrable_const _)) hpt_N).trans_eq ?_
      change ∫ s, ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ (s, γSel (θ_k k) s) ^ 2 +
          8 * C_Δ ^ 2 / N) ∂π_S = _
      rw [integral_add hint_sum (integrable_const _), integral_const_mul,
        integral_finset_sum_fun _ fun k _ ↦ hint_k k, integral_const, smul_eq_mul]
    have hcov_k : ∀ k : ℕ, β ^ 2 * ∫ s, Δ (s, γSel (θ_k k) s) ^ 2 ∂π_S ≤
        κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 := by
      intro k
      have hpsd_k := (hDom_psd (θ_k k)).dotProduct_mulVec_nonneg δθ.ofLp
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hpsd_k
      have h1 := dotProduct_featureGramMatrix π_S
        (isUnitBoundedBasis_greedy hφ ((isGreedySelector_iff.mp hγ).1 (θ_k k))) δθ.ofLp
      have h2 := dotProduct_featureGramMatrix π_SU hφ δθ.ofLp
      have htoLp : WithLp.toLp 2 δθ.ofLp = δθ := rfl
      rw [htoLp, ← greedyFeatureGramMatrix_def] at h1
      rw [htoLp] at h2
      have hnorm_δ : ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 =
          ∫ su, Δ su ^ 2 ∂π_SU := by
        rw [← LinearMap.map_sub, featureToLp_apply, norm_sq_toLp]
      have h1' : ∫ s, (linearApprox (fun i s ↦ φ i (s, γSel (θ_k k) s)) δθ s) ^ 2 ∂π_S =
          ∫ s, Δ (s, γSel (θ_k k) s) ^ 2 ∂π_S :=
        integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
          simp_rw [Δ, linearApprox_eq_sum])
      have h2' : ∫ z, linearApprox φ δθ z ^ 2 ∂π_SU =
          ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 := hnorm_δ.symm
      rw [h1, h1', h2, h2'] at hpsd_k
      exact hpsd_k
    calc
      β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂π_S
        ≤ β ^ 2 * (((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ s, Δ (s, γSel (θ_k k) s) ^ 2 ∂π_S) +
            π_S.real Set.univ * (8 * C_Δ ^ 2 / N)) :=
          mul_le_mul_of_nonneg_left hint_int (sq_nonneg β)
      _ = (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, β ^ 2 * ∫ s, Δ (s, γSel (θ_k k) s) ^ 2 ∂π_S) +
            β ^ 2 * π_S.real Set.univ * (8 * C_Δ ^ 2 / N) := by
          rw [mul_add, ← mul_assoc, mul_comm (β ^ 2) (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]; ring
      _ ≤ (N : ℝ)⁻¹ * (∑ _k ∈ Finset.range N,
            κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2) +
            β ^ 2 * π_S.real Set.univ * (8 * C_Δ ^ 2 / N) := by
          refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)) _
          exact Finset.sum_le_sum fun k _ ↦ hcov_k k
      _ = κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 +
            β ^ 2 * π_S.real Set.univ * (8 * C_Δ ^ 2 / N) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            inv_mul_cancel_left₀ hN_pos.ne']
  have hlim : β ^ 2 * ∫ s₁, δV s₁ ^ 2 ∂π_S ≤
      κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 := by
    have htend : Tendsto (fun n : ℕ ↦
        κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 +
          β ^ 2 * π_S.real Set.univ * (8 * C_Δ ^ 2 / ((n + 1 : ℕ) : ℝ))) atTop
        (𝓝 (κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 +
          β ^ 2 * π_S.real Set.univ * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    simpa only [mul_zero, add_zero] using
      ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hRiemann (n + 1) (by omega))
  have hsq_final : ‖featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_f) -
      featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_g)‖ ^ 2 ≤
      (κ * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖) ^ 2 := by
    calc
      ‖featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_f) -
          featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_g)‖ ^ 2
        ≤ ‖optQBellmanLinearLp π_SU hc η hφ hγ β θ_f -
            optQBellmanLinearLp π_SU hc η hφ hγ β θ_g‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
      _ ≤ κ ^ 2 * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ ^ 2 :=
          hbell_sq.trans hlim
      _ = (κ * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖) ^ 2 := (mul_pow _ _ _).symm
  have hrhs_nn : 0 ≤ κ * ‖featureToLp π_SU hφ θ_f - featureToLp π_SU hφ θ_g‖ :=
    mul_nonneg hκ₀ (norm_nonneg _)
  nlinarith [norm_nonneg (featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_f) -
    featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ_g))]

/-- Proposition 5 (sharp repaired contraction theorem on `featureSubspace`): under
`IsUniformGreedyCovDominated` and $\eta \circ_{\mathrm{m}} \pi_{SU} = \pi_S$, the projected
optimal Q-Bellman operator induces a well-defined `ContractingWith ⟨κ, hκ₀⟩` self-map on
`featureSubspace π_SU hφ` admitting a unique fixed point. -/
theorem contractingWith_projectedOptQBellman_subspace {π_SU : Measure (S × U)}
    [IsFiniteMeasure π_SU] {π_S : Measure S} [IsFiniteMeasure π_S] {c : S → U → ℝ}
    (hc : MemLp (Function.uncurry c) 2 π_SU) {η : Kernel (S × U) S} [IsMarkovKernel η]
    (hη : η ∘ₘ π_SU = π_S) {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    {γSel : EuclideanSpace ℝ (Fin d) → S → U} (hγ : IsGreedySelector φ γSel)
    {β κ : ℝ} (hβ₀ : 0 ≤ β) (hDom : IsUniformGreedyCovDominated π_SU π_S φ γSel β κ) :
    ∃ PT_sub : featureSubspace π_SU hφ → featureSubspace π_SU hφ,
      (∀ θ : EuclideanSpace ℝ (Fin d),
        (PT_sub ⟨featureToLp π_SU hφ θ, by rw [featureSubspace_def]; exact ⟨θ, rfl⟩⟩).1 =
          featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ)) ∧
      ContractingWith ⟨κ, (isUniformGreedyCovDominated_iff.mp hDom).1⟩ PT_sub ∧
      ∃! fStar : featureSubspace π_SU hφ, PT_sub fStar = fStar := by
  obtain ⟨hκ₀, hκ₁, _⟩ := isUniformGreedyCovDominated_iff.mp hDom
  have hex : ∀ f : featureSubspace π_SU hφ, ∃ θ : EuclideanSpace ℝ (Fin d),
      featureToLp π_SU hφ θ = f.1 := fun ⟨_, hf⟩ ↦ by rwa [featureSubspace_def] at hf
  choose θ_of hθ_of using hex
  let PT_sub : featureSubspace π_SU hφ → featureSubspace π_SU hφ := fun f ↦
    ⟨featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β (θ_of f)), by
      rw [featureProj_def]; exact Submodule.starProjection_apply_mem _ _⟩
  have hwell : ∀ θ : EuclideanSpace ℝ (Fin d),
      (PT_sub ⟨featureToLp π_SU hφ θ, by rw [featureSubspace_def]; exact ⟨θ, rfl⟩⟩).1 =
        featureProj π_SU hφ (optQBellmanLinearLp π_SU hc η hφ hγ β θ) := by
    intro θ
    let fθ : featureSubspace π_SU hφ :=
      ⟨featureToLp π_SU hφ θ, by rw [featureSubspace_def]; exact ⟨θ, rfl⟩⟩
    have hle := norm_featureProj_optQBellman_sub_le hc hη hφ hγ hβ₀ hDom (θ_of fθ) θ
    rw [hθ_of fθ, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have hContr : ContractingWith ⟨κ, hκ₀⟩ PT_sub := by
    refine ⟨NNReal.coe_lt_coe.mp hκ₁, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    change ‖(PT_sub f₁).1 - (PT_sub f₂).1‖ ≤ κ * ‖f₁.1 - f₂.1‖
    have hle := norm_featureProj_optQBellman_sub_le hc hη hφ hγ hβ₀ hDom (θ_of f₁) (θ_of f₂)
    rwa [hθ_of f₁, hθ_of f₂] at hle
  refine ⟨PT_sub, hwell, hContr, hContr.fixedPoint PT_sub, hContr.fixedPoint_isFixedPt,
    fun y hy ↦ hContr.fixedPoint_unique hy⟩

end GreedySubspaceContraction

end Papers.arxiv_2601_00151

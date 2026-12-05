module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.GradientSampler

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Gradient Sampler Second-Moment Bounds

Formalization of the second-moment bounds for Algorithm 4 (`alg:gradientSampler`) from Section 3.3
and Appendix D of *Linear Regression with Unknown Truncation Beyond Gaussian Features*
(`arXiv:2602.12534v2`), proved under standard Lean axioms (see `GradientSamplerBounds` for the bias
bound and the 2-point `d = 1` counterexample `counterexample_pointwise_survivalProb_in_goodEvent`
to the pointwise survival lower bound asserted at `main.tex` L4846–4852).

## Main declarations

- `Papers.«arxiv-2602.12534».secondMomentBoundAux_of_radius`
- `Papers.«arxiv-2602.12534».gradientSecondMomentBound_of_radius`
- `Papers.«arxiv-2602.12534».gradientSecondMomentBound`
- `Papers.«arxiv-2602.12534».gradientSecondMomentBound_of_one_le`

## Source correspondence

- `lem:secondMomentBoundAux`: `secondMomentBoundAux_of_radius`
- `lem:gradientSecondMomentBound`: `gradientSecondMomentBound_of_radius`,
  `gradientSecondMomentBound`, `gradientSecondMomentBound_of_one_le`

## Implementation notes

- `lem:secondMomentBoundAux` (`main.tex` L4846–4852): we replace the false pointwise lower bound
  $p_S(x) \ge \alpha - \sqrt{\varepsilon} \ge \alpha^2 / 2$ on $\mathcal{A}$ (refuted by
  `GradientSamplerBounds.counterexample_pointwise_survivalProb_in_goodEvent`) by splitting on the
  good event $\mathcal{B} = \{2\sqrt{\varepsilon} \le p_{S^\star}(x) \land
  p_{S^\star \triangle S}(x) \le \sqrt{\varepsilon}\}$ versus $\mathcal{B}^c$, which integrates
  $p_{S^\star}(x) \log(1 / p_{S^\star}(x)) \le 1$ against $\mathcal{D}$ on $\mathcal{B}$ and bounds
  $\mathcal{D}_{\mathrm{obs}}(\mathcal{B}^c) \le 3\sqrt{\varepsilon}/\alpha$.
- `lem:secondMomentBoundAux` (`main.tex` L4944) and `lem:gradientSecondMomentBound`
  (`main.tex` L2505–2527, L4963–5046): passing expectations from $\mathcal{D}_{\mathrm{obs}}$ to
  $\mathcal{D}$ multiplies $\|w - w^\star\|_2^2 \le (12\Lambda/(\rho^2 \alpha))^2$ by $1/\alpha$,
  yielding $\alpha^{-3}$ instead of $\alpha^{-2}$. Uncollapsed polynomial factors `(1 + Λ^4)`,
  `(1 + M^4)` hold for all $\Lambda, M \ge 0$ (`gradientSecondMomentBound`), with the collapsed form
  for $1 \le \Lambda, M, d$ provided in `gradientSecondMomentBound_of_one_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma integrable_integral_compProd {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {f : α × β → E} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, f (x, y) ∂(κ x)) μ := by
  rw [Measure.compProd] at hf; simpa using hf.integral_compProd

section GradientSecondMomentBounds

private lemma integrable_inner_pow_four {d : ℕ} {D : Measure (Euc d)} {Λ M : ℝ}
    (hmom : HasFeatureMomentBounds D Λ M) (u : Euc d) :
    Integrable (fun x ↦ ⟪u, x⟫_ℝ ^ 4) D := by
  have h4 := (hmom.2.2.2.1 u).integrable_norm_rpow (by norm_num) (by simp)
  exact h4.congr (ae_of_all D fun x ↦ by
    dsimp only; rw [real_inner_comm, Real.norm_eq_abs, ENNReal.toReal_ofNat,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])

private lemma integral_inner_sq_mul_norm_sq_le {d : ℕ} {D : Measure (Euc d)} {Λ M : ℝ}
    (hmom : HasFeatureMomentBounds D Λ M) (u : Euc d) :
    Integrable (fun x : Euc d ↦ ⟪u, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) D ∧
      ∫ x : Euc d, ⟪u, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂D ≤ (d : ℝ) * M ^ 4 * ‖u‖ ^ 2 := by
  let e : Fin d → Euc d := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm : ∀ i : Fin d, ‖e i‖ = 1 := fun i ↦
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
  have hint_u4 := integrable_inner_pow_four hmom u
  have hint_e4 : ∀ i : Fin d, Integrable (fun x ↦ ⟪e i, x⟫_ℝ ^ 4) D := fun i ↦
    integrable_inner_pow_four hmom (e i)
  have hint_term : ∀ i : Fin d, Integrable (fun x : Euc d ↦ ⟪u, x⟫_ℝ ^ 2 * ⟪e i, x⟫_ℝ ^ 2) D :=
    fun i ↦ ((hint_u4.add (hint_e4 i)).div_const 2).mono'
      ((((innerSL ℝ u).continuous.pow 2).mul ((innerSL ℝ (e i)).continuous.pow
        2)).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        dsimp only [Pi.div_apply, Pi.add_apply]
        nlinarith only [sq_nonneg (⟪u, x⟫_ℝ ^ 2 - ⟪e i, x⟫_ℝ ^ 2)])
  have hnorm_sq : ∀ x : Euc d, ‖x‖ ^ 2 = ∑ i : Fin d, ⟪e i, x⟫_ℝ ^ 2 := fun x ↦
    (norm_sq_eq_sum_inner_sq x).trans (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm])
  have heq : (fun x : Euc d ↦ ⟪u, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, ⟪u, x⟫_ℝ ^ 2 * ⟪e i, x⟫_ℝ ^ 2 := by
    ext x; rw [hnorm_sq, Finset.mul_sum]
  have hint_all : Integrable (fun x : Euc d ↦ ⟪u, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) D := by
    rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hint_term i
  refine ⟨hint_all, ?_⟩
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have hcs_i : ∀ i : Fin d, ∫ x : Euc d, ⟪u, x⟫_ℝ ^ 2 * ⟪e i, x⟫_ℝ ^ 2 ∂D ≤ M ^ 4 * ‖u‖ ^ 2 :=
    fun i ↦ by
      have hcs := integral_mul_le_sqrt_mul_sqrt (f := fun x : Euc d ↦ ⟪u, x⟫_ℝ ^ 2)
        (g := fun x : Euc d ↦ ⟪e i, x⟫_ℝ ^ 2)
        (hint_u4.congr (ae_of_all _ fun x ↦ by dsimp only; ring))
        ((hint_e4 i).congr (ae_of_all _ fun x ↦ by dsimp only; ring))
        (hint_term i)
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hcs
      have hu4 : ∫ x, ⟪u, x⟫_ℝ ^ 4 ∂D ≤ M ^ 4 * ‖u‖ ^ 4 := by
        simpa [real_inner_comm] using hmom.integral_inner_pow_four_le u
      have he4 : ∫ x, ⟪e i, x⟫_ℝ ^ 4 ∂D ≤ M ^ 4 := by
        have h := hmom.integral_inner_pow_four_le (e i)
        simpa [real_inner_comm, he_norm i] using h
      have hs1 : Real.sqrt (∫ x, (⟪u, x⟫_ℝ ^ 2) ^ 2 ∂D) ≤ M ^ 2 * ‖u‖ ^ 2 := by
        have hu4' : ∫ x, (⟪u, x⟫_ℝ ^ 2) ^ 2 ∂D ≤ M ^ 4 * ‖u‖ ^ 4 :=
          (integral_congr_ae (ae_of_all _ fun x ↦ by ring)).le.trans hu4
        exact (Real.sqrt_le_sqrt hu4').trans_eq <| by
          rw [show M ^ 4 * ‖u‖ ^ 4 = (M ^ 2 * ‖u‖ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hs2 : Real.sqrt (∫ x, (⟪e i, x⟫_ℝ ^ 2) ^ 2 ∂D) ≤ M ^ 2 := by
        have he4' : ∫ x, (⟪e i, x⟫_ℝ ^ 2) ^ 2 ∂D ≤ M ^ 4 :=
          (integral_congr_ae (ae_of_all _ fun x ↦ by ring)).le.trans he4
        exact (Real.sqrt_le_sqrt he4').trans_eq <| by
          rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      exact (hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring)
  exact (Finset.sum_le_sum fun i _ ↦ hcs_i i).trans_eq (by simp; ring)

private lemma integral_norm_pow_four_le {d : ℕ} {D : Measure (Euc d)} {Λ M : ℝ}
    (hmom : HasFeatureMomentBounds D Λ M) :
    Integrable (fun x : Euc d ↦ ‖x‖ ^ 4) D ∧ ∫ x : Euc d, ‖x‖ ^ 4 ∂D ≤ (d : ℝ) ^ 2 * M ^ 4 := by
  let e : Fin d → Euc d := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm : ∀ i : Fin d, ‖e i‖ = 1 := fun i ↦
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
  have heq : (fun x : Euc d ↦ ‖x‖ ^ 4) = fun x ↦ ∑ i : Fin d, ⟪e i, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 := by
    ext x
    have hns : ‖x‖ ^ 2 = ∑ i : Fin d, ⟪e i, x⟫_ℝ ^ 2 :=
      (norm_sq_eq_sum_inner_sq x).trans (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm])
    rw [show ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring]
    nth_rw 1 [hns]; rw [Finset.sum_mul]
  rw [heq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
      (integral_inner_sq_mul_norm_sq_le hmom (e i)).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integral_inner_sq_mul_norm_sq_le hmom (e i)).1]
  have hsum : ∀ i : Fin d, ∫ x : Euc d, ⟪e i, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂D ≤ (d : ℝ) * M ^ 4 :=
    fun i ↦ by
      have h := (integral_inner_sq_mul_norm_sq_le hmom (e i)).2
      rwa [he_norm i, one_pow, mul_one] at h
  exact (Finset.sum_le_sum fun i _ ↦ hsum i).trans_eq (by simp; ring)

private lemma survivalProb_mul_log_inv_le_one {p : ℝ} (hp0 : 0 < p) :
    p * Real.log (1 / p) ≤ 1 := by
  have h1 : Real.log (1 / p) ≤ 1 / p - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp0)
  have h2 : p * Real.log (1 / p) ≤ p * (1 / p - 1) := mul_le_mul_of_nonneg_left h1 hp0.le
  rw [mul_sub, mul_one_div_cancel hp0.ne', mul_one] at h2; linarith only [h2, hp0]

/-- **Radius-explicit Lemma D.20 (`lem:secondMomentBoundAux`, `main.tex` L4752–4961)**:
explicit upper bound on $\mathbb{E}_{(x, z) \sim \tilde{\mathcal{Q}}_{w, S}}[\|z \cdot x\|_2^2]$
splitting over the good event $\mathcal{B} = \{2\sqrt{\varepsilon} \le p_{S^\star}(x) \land
p_{S^\star \triangle S}(x) \le \sqrt{\varepsilon}\}$ and $\mathcal{B}^c$ (replacing the false
pointwise lower bound in `main.tex` L4846–4852), valid for all $0 < \varepsilon < \alpha$ and
all $w, w^\star \in \mathcal{P} = \overline{B}(\hat{w}, 6 \Lambda / (\rho^2 \alpha))$. -/
theorem secondMomentBoundAux_of_radius {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat w : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ}
    {α Λ M ρ ε R_S : ℝ} (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hS_sub : S ⊆ Set.Icc (-R_S) R_S)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α)
    (hw : w ∈ projectionBall wHat Λ ρ α) :
    ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, ‖q.2 • q.1‖ ^ 2
        ∂(idealModelGradMeasure D wStar w SStar S) ≤
      72 * (d : ℝ) * Λ ^ 2 / α +
        4 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α +
        2880 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) +
        2 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α := by
  have hα0 := hmass.1; have hΛ := hmom.1; have hM := hmom.2.1; have hρ := hcons.1
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · have h0 : ∀ q : Euc 0 × ℝ, ‖q.2 • q.1‖ ^ 2 = 0 := fun q ↦ by
      rw [Subsingleton.elim q.1 (0 : Euc 0), smul_zero, norm_zero, zero_pow two_ne_zero]
    simp [h0]
  · let Dobs := obsFeatureMeasure D wStar SStar
    have hZ := hmass.expectedSurvivalProb_pos
    have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ
    have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS hSStar hmass hε_lt hS_close
    have hS0 : 0 < (gaussianReal 0 1).real S :=
      hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      have : S = ∅ := h; rw [this, measureReal_empty] at hS0; exact lt_irrefl 0 hS0
    have hRS : 0 ≤ R_S := by
      obtain ⟨z0, hz0⟩ := hS_ne; linarith only [(hS_sub hz0).1, (hS_sub hz0).2]
    have hx_prob : ∀ x : Euc d, 0 < survivalProb x w S := fun x ↦
      gaussianReal_real_pos_of_zero_one_pos hS hS0 ⟪w, x⟫_ℝ
    have hprob_x : ∀ x : Euc d, IsProbabilityMeasure (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) :=
      fun x ↦ isProbabilityMeasure_truncatedNormalMeasure_of_pos _ (hx_prob x)
    have hz_ae : ∀ x : Euc d, ∀ᵐ z ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S), z ^ 2 ≤ R_S ^ 2 :=
      fun x ↦ (ae_mem_truncatedNormalMeasure ⟪w, x⟫_ℝ hS).mono fun z hz ↦
        (sq_abs z).symm ▸ pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr (hS_sub hz)) 2
    have hinner_bd : ∀ x : Euc d,
        Integrable (fun z : ℝ ↦ ‖z • x‖ ^ 2) (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) ∧
        ∫ z : ℝ, ‖z • x‖ ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) ≤
          R_S ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
      have hsq_eq : (fun z : ℝ ↦ ‖z • x‖ ^ 2) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 := funext fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hz2_int : Integrable (fun z : ℝ ↦ z ^ 2) (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) :=
        (memLp_id_truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S 2).integrable_sq
      rw [hsq_eq]
      refine ⟨hz2_int.mul_const _, ?_⟩
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (integral_mono_ae hz2_int (integrable_const (R_S ^ 2)) (hz_ae x)).trans_eq
        (show ∫ _ : ℝ, R_S ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) = R_S ^ 2 by simp)
    have hint_Q : Integrable (fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
        (idealModelGradMeasure D wStar w SStar S) := by
      rw [idealModelGradMeasure_def, Measure.integrable_compProd_iff
        (f := fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
        ((continuous_snd.smul continuous_fst).norm.pow 2).aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
      · rw [truncatedNormalKernel_eq_of_pos w x (hx_prob x)]; exact (hinner_bd x).1
      · refine ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul
          (R_S ^ 2)).mono' (((continuous_snd.smul continuous_fst).norm.pow
            2).norm.stronglyMeasurable.integral_kernel_prod_right
            (f := fun x y ↦ ‖‖(x, y).2 • (x, y).1‖ ^ 2‖)
            (κ := truncatedNormalKernel w S)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        simp_rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (integral_nonneg fun _ ↦
          sq_nonneg _), truncatedNormalKernel_eq_of_pos w x (hx_prob x)]
        exact (hinner_bd x).2
    let g : Euc d → ℝ := fun x ↦
      (∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)) * ‖x‖ ^ 2
    have hg_int : Integrable g Dobs := by
      have hi := integrable_integral_compProd (by
        simpa only [idealModelGradMeasure_def] using hint_Q)
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [g]
      rw [truncatedNormalKernel_eq_of_pos w x (hx_prob x),
        show (fun z : ℝ ↦ ‖z • x‖ ^ 2) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 from funext fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_mul_const]
    have hcomp_eq : ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(idealModelGradMeasure D wStar w SStar S) =
        ∫ x, g x ∂Dobs := by
      rw [idealModelGradMeasure_def, Measure.integral_compProd (by
        simpa only [idealModelGradMeasure_def] using hint_Q)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [g]
      rw [truncatedNormalKernel_eq_of_pos w x (hx_prob x),
        show (fun z : ℝ ↦ ‖z • x‖ ^ 2) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 from funext fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_mul_const]
    let B : Set (Euc d) := {x : Euc d | 2 * Real.sqrt ε ≤ survivalProb x wStar SStar ∧
      survivalProb x wStar (symmDiff SStar S) ≤ Real.sqrt ε}
    have hB_meas : MeasurableSet B :=
      (measurableSet_le measurable_const (measurable_survivalProb wStar hSStar)).inter
        (measurableSet_le (measurable_survivalProb wStar (hSStar.symmDiff hS)) measurable_const)
    have hsplit : ∫ x, g x ∂Dobs =
        (∫ x, B.indicator g x ∂Dobs) + ∫ x, Bᶜ.indicator g x ∂Dobs := by
      rw [integral_indicator hB_meas, integral_indicator hB_meas.compl]
      exact (integral_add_compl hB_meas hg_int).symm
    have hg_bd : ∀ x : Euc d, g x ≤ R_S ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
      have heq : (∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S)) * ‖x‖ ^ 2 =
          ∫ z : ℝ, ‖z • x‖ ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) := by
        rw [show (fun z : ℝ ↦ ‖z • x‖ ^ 2) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 from funext fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_mul_const]
      dsimp only [g]; rw [heq]; exact (hinner_bd x).2
    have hBc_term : ∫ x, Bᶜ.indicator g x ∂Dobs ≤
        2 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α := by
      let A₁ : Set (Euc d) := {x | survivalProb x wStar SStar < 2 * Real.sqrt ε}
      let A₂ : Set (Euc d) := {x | Real.sqrt ε < survivalProb x wStar (symmDiff SStar S)}
      have hA₁_m : MeasurableSet A₁ :=
        measurableSet_lt (measurable_survivalProb wStar hSStar) measurable_const
      have hA₂_m : MeasurableSet A₂ :=
        measurableSet_lt measurable_const (measurable_survivalProb wStar (hSStar.symmDiff hS))
      have hA₁_bd : Dobs.real A₁ ≤ 2 * Real.sqrt ε / α := by
        rw [show Dobs.real A₁ = ∫ x, A₁.indicator (fun _ ↦ (1 : ℝ)) x ∂Dobs by
            rw [integral_indicator hA₁_m, setIntegral_const, smul_eq_mul, mul_one],
          integral_obsFeatureMeasure_real D wStar hSStar]
        have hint_a : Integrable (fun x ↦ survivalProb x wStar SStar *
            A₁.indicator (fun _ ↦ (1 : ℝ)) x) D :=
          (integrable_const (1 : ℝ)).mono' ((measurable_survivalProb wStar
            hSStar).aestronglyMeasurable.mul
              (measurable_const.indicator hA₁_m).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (survivalProb_nonneg _ _ _)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
              by_cases hx : x ∈ A₁ <;> simp [hx, survivalProb_le_one])
        have hnum := (integral_mono hint_a (integrable_const (2 * Real.sqrt ε)) fun x ↦ by
          by_cases hx : x ∈ A₁
          · rw [Set.indicator_of_mem hx, mul_one]; exact (Set.mem_ofPred_eq.mp hx).le
          · rw [Set.indicator_of_notMem hx, mul_zero]; positivity).trans_eq
            (show ∫ _ : Euc d, 2 * Real.sqrt ε ∂D = 2 * Real.sqrt ε by simp)
        exact (div_le_div_of_nonneg_right hnum hZ.le).trans
          (div_le_div_of_nonneg_left (by positivity) hα0 hmass.2.2)
      have hA₂_bd : Dobs.real A₂ ≤ Real.sqrt ε / α := by
        have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
        have hmk : Real.sqrt ε * Dobs.real A₂ ≤
            responseMarginalMass D wStar wStar SStar (symmDiff SStar S) := by
          rw [show Real.sqrt ε * Dobs.real A₂ = ∫ x, A₂.indicator (fun _ ↦ Real.sqrt ε) x ∂Dobs by
              rw [integral_indicator hA₂_m, setIntegral_const, smul_eq_mul, mul_comm],
            responseMarginalMass_def]
          refine integral_mono ((integrable_const _).indicator hA₂_m)
            (integrable_survivalProb Dobs wStar (hSStar.symmDiff hS)) fun x ↦ ?_
          by_cases hx : x ∈ A₂
          · rw [Set.indicator_of_mem hx]; exact (Set.mem_ofPred_eq.mp hx).le
          · rw [Set.indicator_of_notMem hx]; exact survivalProb_nonneg _ _ _
        have h1 : Dobs.real A₂ ≤ ε / Real.sqrt ε :=
          (le_div_iff₀' hsqrt_pos).mpr (hmk.trans hS_close)
        have hsq_eq : ε / Real.sqrt ε = Real.sqrt ε := by
          rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hε_pos.le]
        have hle_div : Real.sqrt ε ≤ Real.sqrt ε / α :=
          (le_div_iff₀ hα0).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg _) hmass.2.1)
        exact (h1.trans_eq hsq_eq).trans hle_div
      have hBc_sub : Bᶜ ⊆ A₁ ∪ A₂ := fun x hx ↦ by
        simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hx
        by_cases h1 : survivalProb x wStar SStar < 2 * Real.sqrt ε
        · exact Or.inl h1
        · exact Or.inr (hx (not_lt.mp h1))
      have hBc_prob : Dobs.real Bᶜ ≤ 3 * Real.sqrt ε / α := by
        calc Dobs.real Bᶜ ≤ Dobs.real (A₁ ∪ A₂) := measureReal_mono hBc_sub (measure_ne_top _ _)
          _ ≤ Dobs.real A₁ + Dobs.real A₂ := measureReal_union_le _ _
          _ ≤ 2 * Real.sqrt ε / α + Real.sqrt ε / α := add_le_add hA₁_bd hA₂_bd
          _ = 3 * Real.sqrt ε / α := by ring
      have hint_x4_D := (integral_norm_pow_four_le hmom).1
      have hint_x4_obs : Integrable (fun x : Euc d ↦ ‖x‖ ^ 4) Dobs :=
        integrable_obsFeatureMeasure hSStar hint_x4_D
      have hx4_bd : ∫ x : Euc d, ‖x‖ ^ 4 ∂Dobs ≤ (d : ℝ) ^ 2 * M ^ 4 / α := by
        have hb := integral_obsFeatureMeasure_bounds hSStar hmass hint_x4_D
          (fun _ ↦ pow_nonneg (norm_nonneg _) 4)
        exact (hb.2.1.trans hb.2.2).trans
          ((mul_le_mul_of_nonneg_left (integral_norm_pow_four_le hmom).2
            (one_div_nonneg.mpr hα0.le)).trans_eq (by ring))
      let f_ind : Euc d → ℝ := Bᶜ.indicator fun _ ↦ (1 : ℝ)
      have hf_sq : Integrable (fun x ↦ f_ind x ^ 2) Dobs :=
        Integrable.of_mem_Icc 0 1 ((measurable_const.indicator hB_meas.compl).pow_const
          2).aemeasurable (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Bᶜ <;> simp [f_ind, hx])
      have hint_x2_obs : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) Dobs :=
        integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq
      have hcs := integral_mul_le_sqrt_mul_sqrt (f := f_ind) (g := fun x : Euc d ↦ ‖x‖ ^ 2)
        hf_sq (hint_x4_obs.congr (ae_of_all _ fun x ↦ by dsimp only; ring))
        ((hint_x2_obs.indicator hB_meas.compl).congr (ae_of_all _
          fun x ↦ by by_cases hx : x ∈ Bᶜ <;> simp [f_ind, hx]))
      rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) (sq_nonneg _)),
        show ∫ x : Euc d, f_ind x ^ 2 ∂Dobs = Dobs.real Bᶜ by
          rw [show (fun x : Euc d ↦ f_ind x ^ 2) = fun x ↦ Bᶜ.indicator (fun _ ↦ (1 : ℝ)) x by
            ext x; by_cases hx : x ∈ Bᶜ <;> simp [f_ind, hx],
            integral_indicator hB_meas.compl, setIntegral_const, smul_eq_mul, mul_one]] at hcs
      have hmono_Bc : ∫ x, Bᶜ.indicator g x ∂Dobs ≤
          R_S ^ 2 * ∫ x, f_ind x * ‖x‖ ^ 2 ∂Dobs := by
        rw [← integral_const_mul]
        refine integral_mono (hg_int.indicator hB_meas.compl)
          ((hint_x2_obs.indicator hB_meas.compl).const_mul (R_S ^ 2) |>.congr (ae_of_all _
            fun x ↦ by by_cases hx : x ∈ Bᶜ <;> simp [f_ind, hx])) fun x ↦ ?_
        by_cases hx : x ∈ Bᶜ
        · rw [Set.indicator_of_mem hx]; dsimp only [f_ind]
          rw [Set.indicator_of_mem hx, one_mul]; exact hg_bd x
        · simp [f_ind, hx]
      have hprod_sqrt : Real.sqrt (Dobs.real Bᶜ) * Real.sqrt (∫ x : Euc d, ‖x‖ ^ 4 ∂Dobs) ≤
          2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α := by
        have h1 : Dobs.real Bᶜ * ∫ x : Euc d, ‖x‖ ^ 4 ∂Dobs ≤
            (2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α) ^ 2 := by
          have hsq_r : (ε ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt ε := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)), ← Real.rpow_mul
              hε_pos.le]; norm_num
          calc Dobs.real Bᶜ * ∫ x : Euc d, ‖x‖ ^ 4 ∂Dobs
              ≤ (3 * Real.sqrt ε / α) * ((d : ℝ) ^ 2 * M ^ 4 / α) :=
                mul_le_mul hBc_prob hx4_bd (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)
                  (by positivity)
            _ ≤ (4 * (Real.sqrt ε) / α) * ((d : ℝ) ^ 2 * M ^ 4 / α) := by
                gcongr; norm_num
            _ = (2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α) ^ 2 := by
                rw [div_pow, mul_pow, mul_pow, mul_pow, hsq_r]; ring
        rw [← Real.sqrt_mul measureReal_nonneg]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hcs' : ∫ x : Euc d, f_ind x * ‖x‖ ^ 2 ∂Dobs ≤
          2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α :=
        hcs.trans ((congrArg (fun t ↦ Real.sqrt (Dobs.real Bᶜ) * Real.sqrt t)
          (integral_congr_ae (ae_of_all _ fun x ↦ by ring))).le.trans hprod_sqrt)
      exact (hmono_Bc.trans (mul_le_mul_of_nonneg_left hcs' (sq_nonneg R_S))).trans_eq (by ring)
    have hB_term : ∫ x, B.indicator g x ∂Dobs ≤
        72 * (d : ℝ) * Λ ^ 2 / α +
          4 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α +
          2880 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) := by
      by_cases hB_ne : B.Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.mp hB_ne, Set.indicator_empty, integral_zero]
        positivity
      obtain ⟨xB, hxB⟩ := hB_ne
      have h2sqrt_le1 : 2 * Real.sqrt ε ≤ 1 := hxB.1.trans (survivalProb_le_one xB wStar SStar)
      have hlogB_nn : 0 ≤ Real.log (1 / (2 * Real.sqrt ε)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr h2sqrt_le1)
      let Lfn : Euc d → ℝ := fun x ↦ Real.log (1 / survivalProb x wStar SStar) * ‖x‖ ^ 2
      have hint_x2_D : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) D := hmom.integrable_norm_sq
      have hint_x2_obs : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) Dobs :=
        integrable_obsFeatureMeasure hSStar hint_x2_D
      have hint_L_D : Integrable (B.indicator Lfn) D := by
        have hdom := hint_x2_D.const_mul (Real.log (1 / (2 * Real.sqrt ε)))
        refine hdom.mono' (((measurable_const.div (measurable_survivalProb wStar
            hSStar)).log.mul (continuous_norm.measurable.pow_const 2)).indicator
            hB_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg
            ((one_le_div (by linarith [hx.1, Real.sqrt_pos.mpr hε_pos])).mpr
              (survivalProb_le_one _ _ _))) (sq_nonneg _))]
          refine mul_le_mul_of_nonneg_right (Real.log_le_log (one_div_pos.mpr
            (by linarith [hx.1, Real.sqrt_pos.mpr hε_pos])) (one_div_le_one_div_of_le
            (by positivity) hx.1)) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact mul_nonneg hlogB_nn (sq_nonneg _)
      have hint_L_obs : Integrable (B.indicator Lfn) Dobs :=
        integrable_obsFeatureMeasure hSStar hint_L_D
      have hint_wS : Integrable (fun x : Euc d ↦ ⟪wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) Dobs :=
        integrable_obsFeatureMeasure hSStar (integral_inner_sq_mul_norm_sq_le hmom wStar).1
      have hint_wD : Integrable (fun x : Euc d ↦ ⟪w - wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) Dobs :=
        integrable_obsFeatureMeasure hSStar (integral_inner_sq_mul_norm_sq_le hmom (w - wStar)).1
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.exp_one_gt_two.le
        simpa [Real.log_exp] using Real.log_le_log zero_lt_two this
      have hpt_B : ∀ x : Euc d, B.indicator g x ≤
          40 * ‖x‖ ^ 2 + 32 * B.indicator Lfn x + 4 * (⟪wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) +
            20 * (⟪w - wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) := fun x ↦ by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have hpSStar : 2 * Real.sqrt ε ≤ survivalProb x wStar SStar := hx.1
          have hpd : survivalProb x wStar (symmDiff SStar S) ≤ Real.sqrt ε := hx.2
          have hpS_ge : survivalProb x wStar SStar / 2 ≤ survivalProb x wStar S := by
            have hm := (measureReal_mono (fun z hz ↦ by
              by_cases hzS : z ∈ S <;> simp [hz, hzS] : SStar ⊆ S ∪ symmDiff SStar S)
              (measure_ne_top (gaussianReal ⟪wStar, x⟫_ℝ 1) _)).trans (measureReal_union_le _ _)
            change survivalProb x wStar SStar ≤ survivalProb x wStar S +
              survivalProb x wStar (symmDiff SStar S) at hm
            linarith only [hpSStar, hpd, hm]
          have hpS_pos : 0 < survivalProb x wStar S := by
            linarith only [hpSStar, hpS_ge, Real.sqrt_pos.mpr hε_pos]
          have hpSStar_pos : 0 < survivalProb x wStar SStar := by
            linarith only [hpSStar, Real.sqrt_pos.mpr hε_pos]
          have hshift := survivalProb_ge_sq_mul_exp_w_sharp x w wStar hS
          have hlog_w : Real.log (1 / survivalProb x w S) ≤
              2 * Real.log 2 + 2 * Real.log (1 / survivalProb x wStar SStar) +
                ⟪w - wStar, x⟫_ℝ ^ 2 := by
            have h1 : Real.log (1 / survivalProb x w S) ≤
                Real.log (1 / (survivalProb x wStar S ^ 2 * Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2))) :=
              Real.log_le_log (one_div_pos.mpr (hx_prob x))
                (one_div_le_one_div_of_le (by positivity) hshift)
            have h2 : 1 / (survivalProb x wStar S ^ 2 * Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2)) =
                (1 / survivalProb x wStar S) ^ 2 * Real.exp (⟪w - wStar, x⟫_ℝ ^ 2) := by
              rw [Real.exp_neg]; field_simp [hpS_pos.ne']
            have h3 : Real.log ((1 / survivalProb x wStar S) ^ 2 *
                Real.exp (⟪w - wStar, x⟫_ℝ ^ 2)) =
                2 * Real.log (1 / survivalProb x wStar S) + ⟪w - wStar, x⟫_ℝ ^ 2 := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
              norm_num
            have h4 : Real.log (1 / survivalProb x wStar S) ≤
                Real.log 2 + Real.log (1 / survivalProb x wStar SStar) := by
              have hle : 1 / survivalProb x wStar S ≤ 2 * (1 / survivalProb x wStar SStar) := by
                have hd := one_div_le_one_div_of_le (half_pos hpSStar_pos) hpS_ge
                rw [one_div_div] at hd
                exact hd.trans_eq (mul_one_div 2 (survivalProb x wStar SStar)).symm
              rw [← Real.log_mul two_ne_zero (one_div_pos.mpr hpSStar_pos).ne']
              exact Real.log_le_log (one_div_pos.mpr hpS_pos) hle
            linarith only [h1, h2 ▸ h3, h4]
          have hgin := integral_sq_truncatedNormalMeasure_le_inner w x hS (hx_prob x)
          have hinner_split : ⟪w, x⟫_ℝ ^ 2 ≤ 2 * ⟪wStar, x⟫_ℝ ^ 2 + 2 * ⟪w - wStar, x⟫_ℝ ^ 2 := by
            have heq : ⟪w, x⟫_ℝ = ⟪wStar, x⟫_ℝ + ⟪w - wStar, x⟫_ℝ := by
              rw [inner_sub_left]; ring
            rw [heq]; nlinarith only [sq_nonneg (⟪wStar, x⟫_ℝ - ⟪w - wStar, x⟫_ℝ)]
          have hquad_le : ∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) ≤
              40 + 32 * Real.log (1 / survivalProb x wStar SStar) + 4 * ⟪wStar, x⟫_ℝ ^ 2 +
                20 * ⟪w - wStar, x⟫_ℝ ^ 2 := by
            linarith only [hgin, hlog_w, hinner_split, hlog2_le]
          dsimp only [g, Lfn]
          exact (mul_le_mul_of_nonneg_right hquad_le (sq_nonneg ‖x‖)).trans_eq (by ring)
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, add_zero]
          positivity
      have hint_rhs : Integrable (fun x : Euc d ↦ 40 * ‖x‖ ^ 2 + 32 * B.indicator Lfn x +
          4 * (⟪wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2) + 20 * (⟪w - wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2)) Dobs :=
        (((hint_x2_obs.const_mul 40).add (hint_L_obs.const_mul 32)).add
          (hint_wS.const_mul 4)).add (hint_wD.const_mul 20)
      have hm_int := integral_mono (hg_int.indicator hB_meas) hint_rhs hpt_B
      have hadd1 := integral_add (((hint_x2_obs.const_mul 40).add
        (hint_L_obs.const_mul 32)).add (hint_wS.const_mul 4)) (hint_wD.const_mul 20)
      have hadd2 := integral_add ((hint_x2_obs.const_mul 40).add
        (hint_L_obs.const_mul 32)) (hint_wS.const_mul 4)
      have hadd3 := integral_add (hint_x2_obs.const_mul 40) (hint_L_obs.const_mul 32)
      dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
      rw [hadd1, hadd2, hadd3, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul] at hm_int
      have hterm_x2 : ∫ x : Euc d, ‖x‖ ^ 2 ∂Dobs ≤ (d : ℝ) * Λ ^ 2 / α :=
        integral_norm_sq_obsFeatureMeasure_le hSStar hmass hmom
      have hterm_L : ∫ x : Euc d, B.indicator Lfn x ∂Dobs ≤ (d : ℝ) * Λ ^ 2 / α := by
        rw [integral_obsFeatureMeasure_real D wStar hSStar]
        have hint_pL : Integrable (fun x ↦ survivalProb x wStar SStar * B.indicator Lfn x) D :=
          hint_x2_D.mono' ((measurable_survivalProb wStar hSStar).aestronglyMeasurable.mul
            hint_L_D.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
            by_cases hx : x ∈ B
            · rw [Set.indicator_of_mem hx]; dsimp only [Lfn]
              have hp0 : 0 < survivalProb x wStar SStar :=
                by linarith only [hx.1, Real.sqrt_pos.mpr hε_pos]
              have hnn : 0 ≤ survivalProb x wStar SStar *
                  (Real.log (1 / survivalProb x wStar SStar) * ‖x‖ ^ 2) :=
                mul_nonneg hp0.le (mul_nonneg (Real.log_nonneg ((one_le_div hp0).mpr
                  (survivalProb_le_one _ _ _))) (sq_nonneg _))
              rw [Real.norm_of_nonneg hnn, ← mul_assoc]
              exact mul_le_of_le_one_left (sq_nonneg _) (survivalProb_mul_log_inv_le_one hp0)
            · simp [hx])
        have hnum := (integral_mono hint_pL hint_x2_D fun x ↦ by
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem hx]; dsimp only [Lfn]
            have hp0 : 0 < survivalProb x wStar SStar :=
              by linarith only [hx.1, Real.sqrt_pos.mpr hε_pos]
            rw [← mul_assoc]
            exact mul_le_of_le_one_left (sq_nonneg _) (survivalProb_mul_log_inv_le_one hp0)
          · rw [Set.indicator_of_notMem hx, mul_zero]; exact sq_nonneg _).trans
          hmom.integral_norm_sq_le
        exact (div_le_div_of_nonneg_right hnum hZ.le).trans
          (div_le_div_of_nonneg_left (by positivity) hα0 hmass.2.2)
      have hterm_wS : ∫ x : Euc d, ⟪wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂Dobs ≤
          (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α := by
        have hb := integral_obsFeatureMeasure_bounds hSStar hmass
          (integral_inner_sq_mul_norm_sq_le hmom wStar).1 (fun _ ↦ mul_nonneg (sq_nonneg _)
            (sq_nonneg _))
        exact (hb.2.1.trans hb.2.2).trans ((mul_le_mul_of_nonneg_left
          (integral_inner_sq_mul_norm_sq_le hmom wStar).2
          (one_div_nonneg.mpr hα0.le)).trans_eq (by ring))
      have hterm_wD : ∫ x : Euc d, ⟪w - wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂Dobs ≤
          144 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) := by
        have hb := integral_obsFeatureMeasure_bounds hSStar hmass
          (integral_inner_sq_mul_norm_sq_le hmom (w - wStar)).1 (fun _ ↦ mul_nonneg (sq_nonneg _)
            (sq_nonneg _))
        have hdist : ‖w - wStar‖ ≤ 12 * Λ / (ρ ^ 2 * α) := by
          rw [mem_projectionBall_iff, dist_eq_norm] at hw hwStar
          have hsub := norm_sub_le (w - wHat) (wStar - wHat)
          rw [sub_sub_sub_cancel_right] at hsub
          linarith only [hsub, hw, hwStar,
            show 6 * Λ / (ρ ^ 2 * α) + 6 * Λ / (ρ ^ 2 * α) = 12 * Λ / (ρ ^ 2 * α) by ring]
        have hdist_sq : ‖w - wStar‖ ^ 2 ≤ (12 * Λ / (ρ ^ 2 * α)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        calc ∫ x : Euc d, ⟪w - wStar, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ∂Dobs
            ≤ (1 / α) * ((d : ℝ) * M ^ 4 * ‖w - wStar‖ ^ 2) :=
              (hb.2.1.trans hb.2.2).trans (mul_le_mul_of_nonneg_left
                (integral_inner_sq_mul_norm_sq_le hmom (w - wStar)).2 (one_div_nonneg.mpr hα0.le))
          _ ≤ (1 / α) * ((d : ℝ) * M ^ 4 * (12 * Λ / (ρ ^ 2 * α)) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist_sq (by positivity))
                (by positivity)
          _ = 144 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) := by ring
      have h40 : 40 * ∫ (a : Euc d), ‖a‖ ^ 2 ∂Dobs ≤ 40 * ((d : ℝ) * Λ ^ 2 / α) :=
        mul_le_mul_of_nonneg_left hterm_x2 (by norm_num)
      have h32 : 32 * ∫ (a : Euc d), B.indicator Lfn a ∂Dobs ≤ 32 * ((d : ℝ) * Λ ^ 2 / α) :=
        mul_le_mul_of_nonneg_left hterm_L (by norm_num)
      have h4 : 4 * ∫ (a : Euc d), ⟪wStar, a⟫_ℝ ^ 2 * ‖a‖ ^ 2 ∂Dobs ≤
          4 * ((d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α) :=
        mul_le_mul_of_nonneg_left hterm_wS (by norm_num)
      have h20 : 20 * ∫ (a : Euc d), ⟪w - wStar, a⟫_ℝ ^ 2 * ‖a‖ ^ 2 ∂Dobs ≤
          20 * (144 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3)) :=
        mul_le_mul_of_nonneg_left hterm_wD (by norm_num)
      have hsum_terms := add_le_add (add_le_add (add_le_add h40 h32) h4) h20
      exact hm_int.trans (hsum_terms.trans_eq (by ring))
    linarith only [hcomp_eq, hsplit, hB_term, hBc_term]

private lemma log_one_div_mul_rpow_quarter_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + Real.log (1 / ε)) * ε ^ (1 / 4 : ℝ) ≤ 5 := by
  have ht_pos : 0 < (1 / ε) ^ (1 / 4 : ℝ) := by positivity
  have hlog : Real.log (1 / ε) ≤ 4 * (1 / ε) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos ht_pos
    have h2 : Real.log (1 / ε) = 4 * Real.log ((1 / ε) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow (one_div_pos.mpr hε0)]; ring
    linarith only [h1, h2]
  have hmul : Real.log (1 / ε) * ε ^ (1 / 4 : ℝ) ≤ 4 := by
    have hinv : (1 / ε) ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity) hε0.le, one_div_mul_cancel hε0.ne', Real.one_rpow]
    calc Real.log (1 / ε) * ε ^ (1 / 4 : ℝ)
        ≤ (4 * (1 / ε) ^ (1 / 4 : ℝ)) * ε ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hε0.le _)
      _ = 4 := by rw [mul_assoc, hinv, mul_one]
  have he14 : ε ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε0.le hε1.le (by norm_num)
  linarith only [hmul, he14]

/-- **Radius-explicit `lem:gradientSecondMomentBound`**: explicit second-moment
upper bound on $\mathbb{E}[\|g(w)\|_2^2]$ for Algorithm 4 (`gradientSamplerVec l r ζ w`) on any
clipped union of intervals $S \subseteq [-R_S, R_S]$. -/
theorem gradientSecondMomentBound_of_radius {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M ρ σ ε ζ R_S : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hζ : 0 < ζ) (hwStar : wStar ∈ projectionBall wHat Λ ρ α)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ projectionBall wHat Λ ρ α) :
    let μ := ∫ x, x ∂D
    let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
    ∫ ξ, ‖gradientSamplerVec l r ζ w ξ‖ ^ 2 ∂(gradientSamplerSeedMeasure D wStar SStar) ≤
      16 * (d : ℝ) * K ^ 2 + 2 * (3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) ^ 2 +
        144 * (d : ℝ) * Λ ^ 2 / α +
        8 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α +
        5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) +
        4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α +
        2 * R_S ^ 2 * ζ * ((d : ℝ) * Λ ^ 2 / α) := by
  intro μ K
  let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hZ := hmass.expectedSurvivalProb_pos
  have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ
  have _ := isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hZ
  have _ := isProbabilityMeasure_gradientSamplerObsMeasure D wStar w hSStar hZ l r ζ
  have _ := isProbabilityMeasure_idealModelGradMeasure D wStar w hSStar hZ S
  have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS_meas hSStar hmass hε_lt hS_close
  have hS0 : 0 < (gaussianReal 0 1).real S :=
    hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    have : S = ∅ := h; rw [this, measureReal_empty] at hS0; exact lt_irrefl 0 hS0
  have hRS : 0 ≤ R_S := by
    obtain ⟨z0, hz0⟩ := hS_ne; linarith only [(hS_sub hz0).1, (hS_sub hz0).2]
  have hlaw1 := hasLaw_fst_gradientSamplerSeedMeasure D wStar hSStar hZ
  have hlaw2 := hasLaw_samplerPair_gradientSamplerSeedMeasure D wStar w hSStar hZ l r ζ
  have hm_hat := memLp_two_and_integral_norm_sq_truncatedModelMeasure_le hSStar hmass hsg
  have hm_tilde := memLp_two_smul_gradientSamplerObsMeasure hSStar hmass hmom l r ζ w
  have hint_sq1 : Integrable (fun ξ : GradientSamplerSeed d ↦ ‖ξ.1.2 • ξ.1.1‖ ^ 2)
      (gradientSamplerSeedMeasure D wStar SStar) := by
    rw [← hlaw1.map_eq] at hm_hat
    exact ((memLp_map_measure_iff (continuous_snd.smul continuous_fst).aestronglyMeasurable
      hlaw1.aemeasurable).mp hm_hat.1).norm.integrable_sq
  have hint_sq2 : Integrable (fun ξ : GradientSamplerSeed d ↦
      ‖(dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1‖ ^ 2)
      (gradientSamplerSeedMeasure D wStar SStar) := by
    rw [← hlaw2.map_eq] at hm_tilde
    exact ((memLp_map_measure_iff (continuous_snd.smul continuous_fst).aestronglyMeasurable
      hlaw2.aemeasurable).mp hm_tilde).norm.integrable_sq
  have hpt_le : ∀ ξ : GradientSamplerSeed d, ‖gradientSamplerVec l r ζ w ξ‖ ^ 2 ≤
      2 * ‖(dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1‖ ^ 2 +
        2 * ‖ξ.1.2 • ξ.1.1‖ ^ 2 := fun ξ ↦ by
    rw [gradientSamplerVec_apply]
    have htri : ‖(dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1 -
        ξ.1.2 • ξ.1.1‖ ≤
        ‖(dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1‖ +
          ‖ξ.1.2 • ξ.1.1‖ := norm_sub_le _ _
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖(dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) •
        ξ.2.1‖ - ‖ξ.1.2 • ξ.1.1‖)]
  have hint_seed := (memLp_two_gradientSamplerVec hSStar hmass hmom hsg l r ζ w).norm.integrable_sq
  have hbound_split := integral_mono hint_seed ((hint_sq2.const_mul 2).add (hint_sq1.const_mul 2))
    hpt_le
  dsimp only [Pi.add_apply] at hbound_split
  rw [integral_add (hint_sq2.const_mul 2) (hint_sq1.const_mul 2), integral_const_mul,
    integral_const_mul] at hbound_split
  have heq_hat : ∫ ξ : GradientSamplerSeed d, ‖ξ.1.2 • ξ.1.1‖ ^ 2
      ∂(gradientSamplerSeedMeasure D wStar SStar) =
      ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(truncatedModelMeasure D wStar SStar) := by
    rw [← hlaw1.map_eq, integral_map hlaw1.aemeasurable (by rw [hlaw1.map_eq]; exact
      ((continuous_snd.smul continuous_fst).norm.pow 2).aestronglyMeasurable)]
  have heq_tilde : ∫ ξ : GradientSamplerSeed d,
      ‖(dgtTruncatedGaussianMeasure l r ⟪w, ξ.2.1⟫_ℝ ζ).quantile (ξ.2.2 : ℝ) • ξ.2.1‖ ^ 2
      ∂(gradientSamplerSeedMeasure D wStar SStar) =
      ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ) := by
    rw [← hlaw2.map_eq, integral_map hlaw2.aemeasurable (by rw [hlaw2.map_eq]; exact
      ((continuous_snd.smul continuous_fst).norm.pow 2).aestronglyMeasurable)]
  have hhat_bd : ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(truncatedModelMeasure D wStar SStar) ≤
      8 * (d : ℝ) * K ^ 2 + (3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) ^ 2 := by
    refine hm_hat.2.trans (add_le_add le_rfl ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_obsCrossMoment_le hSStar hmass hmom) 2
  have htilde_diff : (∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2
        ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ)) -
      (∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(idealModelGradMeasure D wStar w SStar S)) ≤
        R_S ^ 2 * ζ * ((d : ℝ) * Λ ^ 2 / α) := by
    have hD_sq_int : Integrable (fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
        (gradientSamplerObsMeasure D wStar w SStar l r ζ) := hm_tilde.norm.integrable_sq
    have hQ_sq_int : Integrable (fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
        (idealModelGradMeasure D wStar w SStar S) := by
      rw [idealModelGradMeasure_def, Measure.integrable_compProd_iff
        (f := fun q : Euc d × ℝ ↦ ‖q.2 • q.1‖ ^ 2)
        ((continuous_snd.smul continuous_fst).norm.pow 2).aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
      · have hx := gaussianReal_real_pos_of_zero_one_pos hS_meas hS0 ⟪w, x⟫_ℝ
        rw [truncatedNormalKernel_eq_of_pos w x hx,
          show (fun z : ℝ ↦ ‖z • x‖ ^ 2) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 from funext fun z ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
        exact (memLp_id_truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S 2).integrable_sq.mul_const _
      · refine ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul
          (R_S ^ 2)).mono' (((continuous_snd.smul continuous_fst).norm.pow
            2).norm.stronglyMeasurable.integral_kernel_prod_right
            (f := fun x y ↦ ‖‖(x, y).2 • (x, y).1‖ ^ 2‖)
            (κ := truncatedNormalKernel w S)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        have hx := gaussianReal_real_pos_of_zero_one_pos hS_meas hS0 ⟪w, x⟫_ℝ
        have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hx
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          truncatedNormalKernel_eq_of_pos w x hx,
          show (fun z : ℝ ↦ ‖‖(x, z).2 • (x, z).1‖ ^ 2‖) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 from
            funext fun z ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
          integral_mul_const]
        have hz2 : ∫ z : ℝ, z ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) ≤ R_S ^ 2 :=
          (integral_mono_ae (memLp_id_truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S 2).integrable_sq
            (integrable_const (R_S ^ 2))
            ((ae_mem_truncatedNormalMeasure ⟪w, x⟫_ℝ hS_meas).mono fun z hz ↦ by
              dsimp only [id_eq]; rw [← sq_abs z]
              exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr (hS_sub hz)) 2)).trans_eq
            (show ∫ _ : ℝ, R_S ^ 2 ∂(truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) = R_S ^ 2 by simp)
        exact mul_le_mul_of_nonneg_right hz2 (sq_nonneg _)
    have hI_D : Integrable (fun x : Euc d ↦
        ∫ y : ℝ, ‖(x, y).2 • (x, y).1‖ ^ 2 ∂(dgtTruncatedGaussianKernel l r w ζ x))
        (obsFeatureMeasure D wStar SStar) :=
      integrable_integral_compProd (by simpa only [gradientSamplerObsMeasure_def] using hD_sq_int)
    have hI_Q : Integrable (fun x : Euc d ↦
        ∫ y : ℝ, ‖(x, y).2 • (x, y).1‖ ^ 2 ∂(truncatedNormalKernel w S x))
        (obsFeatureMeasure D wStar SStar) :=
      integrable_integral_compProd (by simpa only [idealModelGradMeasure_def] using hQ_sq_int)
    rw [gradientSamplerObsMeasure_def, idealModelGradMeasure_def,
      Measure.integral_compProd (by simpa only [gradientSamplerObsMeasure_def] using hD_sq_int),
      Measure.integral_compProd (by simpa only [idealModelGradMeasure_def] using hQ_sq_int),
      ← integral_sub hI_D hI_Q]
    have hpt_sub : ∀ x : Euc d,
        (∫ z : ℝ, ‖(x, z).2 • (x, z).1‖ ^ 2 ∂(dgtTruncatedGaussianKernel l r w ζ x)) -
          (∫ z : ℝ, ‖(x, z).2 • (x, z).1‖ ^ 2 ∂(truncatedNormalKernel w S x)) ≤
            R_S ^ 2 * ζ * ‖x‖ ^ 2 :=
      fun x ↦ by
        have hx := gaussianReal_real_pos_of_zero_one_pos hS_meas hS0 ⟪w, x⟫_ℝ
        have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hx
        rw [dgtTruncatedGaussianKernel_apply, truncatedNormalKernel_eq_of_pos w x hx,
          show (fun z : ℝ ↦ ‖(x, z).2 • (x, z).1‖ ^ 2) = fun z ↦ z ^ 2 * ‖x‖ ^ 2 from
            funext fun z ↦ by dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
          integral_mul_const, integral_mul_const, ← sub_mul]
        have hsq := (le_abs_self _).trans ((abs_integral_sq_sub_le_of_ae_mem_Icc_tvDist
          ((ae_iff.mpr (dgtTruncatedGaussianMeasure_compl_eq_zero l r ⟪w, x⟫_ℝ ζ hS_ne)).mono
            fun _ hz ↦ hS_sub hz)
          ((ae_mem_truncatedNormalMeasure ⟪w, x⟫_ℝ hS_meas).mono fun _ hz ↦ hS_sub hz)).trans
          (mul_le_mul_of_nonneg_left (dgtTruncatedGaussianSampler_spec l r hx hζ).2.1
            (sq_nonneg R_S)))
        exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖x‖)).trans_eq (by ring)
    refine ((integral_mono (hI_D.sub hI_Q)
        ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq).const_mul (R_S ^ 2 * ζ))
        hpt_sub).trans_eq (integral_const_mul _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (integral_norm_sq_obsFeatureMeasure_le hSStar hmass hmom)
      (by positivity)
  have hQ_bd : ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(idealModelGradMeasure D wStar w SStar S) ≤
      72 * (d : ℝ) * Λ ^ 2 / α + 4 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α +
        2880 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) +
        2 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α :=
    secondMomentBoundAux_of_radius hS_meas hSStar hmass hmom hcons hε_pos hε_lt
      hS_close hS_sub hwStar hw
  have htilde_2 : 2 * ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2
        ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ) -
      2 * ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(idealModelGradMeasure D wStar w SStar S) ≤
        2 * R_S ^ 2 * ζ * ((d : ℝ) * Λ ^ 2 / α) :=
    (show 2 * ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2
        ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ) -
      2 * ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(idealModelGradMeasure D wStar w SStar S) =
        2 * ((∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2
          ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ)) -
        (∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2
          ∂(idealModelGradMeasure D wStar w SStar S))) by ring).trans_le
      ((mul_le_mul_of_nonneg_left htilde_diff zero_le_two).trans_eq (by ring))
  have hQ_2 : 2 * ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂(idealModelGradMeasure D wStar w SStar S) ≤
      144 * (d : ℝ) * Λ ^ 2 / α + 8 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α +
        5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) +
        4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α :=
    (mul_le_mul_of_nonneg_left hQ_bd zero_le_two).trans_eq (by ring)
  rw [heq_hat, heq_tilde] at hbound_split
  linarith only [hbound_split, hhat_bd, htilde_2, hQ_2]

private lemma mul7_le_mul7 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : ℝ}
    (ha1 : 0 ≤ a1) (h1 : a1 ≤ b1) (ha2 : 0 ≤ a2) (h2 : a2 ≤ b2)
    (ha3 : 0 ≤ a3) (h3 : a3 ≤ b3) (ha4 : 0 ≤ a4) (h4 : a4 ≤ b4)
    (ha5 : 0 ≤ a5) (h5 : a5 ≤ b5) (ha6 : 0 ≤ a6) (h6 : a6 ≤ b6)
    (ha7 : 0 ≤ a7) (h7 : a7 ≤ b7) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ b1 * b2 * b3 * b4 * b5 * b6 * b7 := by
  have hb1 := ha1.trans h1; have hb2 := ha2.trans h2; have hb3 := ha3.trans h3
  have hb4 := ha4.trans h4; have hb5 := ha5.trans h5; have hb6 := ha6.trans h6
  have p2 := mul_le_mul h1 h2 ha2 hb1
  have p3 := mul_le_mul p2 h3 ha3 (mul_nonneg hb1 hb2)
  have p4 := mul_le_mul p3 h4 ha4 (mul_nonneg (mul_nonneg hb1 hb2) hb3)
  have p5 := mul_le_mul p4 h5 ha5 (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4)
  have p6 := mul_le_mul p5 h6 ha6
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4) hb5)
  exact mul_le_mul p6 h7 ha7
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4) hb5) hb6)

private lemma gsm_alg_inner {d : ℕ}
    {α Λ M ρ σ ε ζ R_S C_R nwStar nμ W Lα S4 L2 L4 M4 D1 C2 P K B0 : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hε_pos : 0 < ε) (hε_lt : ε < α) (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ Real.sqrt ε)
    (hRS : 0 ≤ R_S) (hnw : 0 ≤ nwStar)
    (hR_S_le : R_S ≤ C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + nwStar) *
      (nμ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))))
    (hW_eq : W = 1 + nwStar ^ 2) (hLα_eq : Lα = (1 + Real.log (1 / α)) ^ 2)
    (hS4_eq : S4 = 1 + σ ^ 4 + nμ ^ 4) (hL2_eq : L2 = 1 + Λ ^ 2)
    (hL4_eq : L4 = 1 + Λ ^ 4) (hM4_eq : M4 = 1 + M ^ 4)
    (hD1_eq : D1 = (d : ℝ) + 1) (hC2_eq : C2 = 1 + C_R ^ 2)
    (hP_eq : P = C2 * W * Lα * S4 * L4 * M4 * D1)
    (hK_eq : K = 48 * (1 + nwStar) * (σ ^ 2 * (1 + Real.log (1 / α)) + nμ ^ 2))
    (hbase : B0 ≤ 16 * (d : ℝ) * K ^ 2 + 2 * (3 * Λ / (2 * α) + (Λ ^ 2 / α) * nwStar) ^ 2 +
      144 * (d : ℝ) * Λ ^ 2 / α +
      8 * (d : ℝ) * M ^ 4 * nwStar ^ 2 / α +
      5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) +
      4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α +
      2 * R_S ^ 2 * ζ * ((d : ℝ) * Λ ^ 2 / α)) :
    B0 ≤ P * (200000 / α ^ 3 + 6000 / (ρ ^ 4 * α ^ 3)) := by
  have hε1 : ε < 1 := hε_lt.trans_le hα1
  have h1α : 1 ≤ 1 + Real.log (1 / α) :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hα0).mpr hα1))
  have h1α2 : 1 ≤ Lα := by rw [hLα_eq]; nlinarith only [h1α]
  have hinv : ∀ a b : ℝ, a ≤ b → 1 / α ^ a ≤ 1 / α ^ b := fun _ _ hab ↦
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hα0 _)
      (Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hab)
  have hα_13 : 1 / α ≤ 1 / α ^ 3 := by simpa using hinv 1 3 (by norm_num)
  have hα_23 : 1 / α ^ 2 ≤ 1 / α ^ 3 := by simpa using hinv 2 3 (by norm_num)
  have h1_α3 : 1 ≤ 1 / α ^ 3 := (one_le_div (by positivity)).mpr (pow_le_one₀ hα0.le hα1)
  have h1_α3_nn : 0 ≤ 1 / α ^ 3 := div_nonneg zero_le_one (pow_nonneg hα0.le 3)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hW : 1 ≤ W := by rw [hW_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hw_sq_le : nwStar ^ 2 ≤ W := by rw [hW_eq]; exact le_add_of_nonneg_left zero_le_one
  have h1w_sq : (1 + nwStar) ^ 2 ≤ 2 * W := by
    rw [hW_eq]; nlinarith only [sq_nonneg (nwStar - 1)]
  have hS4 : 1 ≤ S4 := by rw [hS4_eq]; linarith only [sq_nonneg (σ ^ 2), sq_nonneg (nμ ^ 2)]
  have hL2_ge : 1 ≤ L2 := by rw [hL2_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hL4 : 1 ≤ L4 := by rw [hL4_eq]; exact le_add_of_nonneg_right (pow_nonneg hΛ 4)
  have hM4 : 1 ≤ M4 := by rw [hM4_eq]; exact le_add_of_nonneg_right (pow_nonneg hM 4)
  have hD1 : 1 ≤ D1 := by rw [hD1_eq]; linarith only [hd_nn]
  have hd_le : (d : ℝ) ≤ D1 := by rw [hD1_eq]; exact le_add_of_nonneg_right zero_le_one
  have hC2 : 1 ≤ C2 := by rw [hC2_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hLα0 : 0 ≤ Lα := zero_le_one.trans h1α2
  have hS40 : 0 ≤ S4 := zero_le_one.trans hS4
  have hL20 : 0 ≤ L2 := zero_le_one.trans hL2_ge
  have hL40 : 0 ≤ L4 := zero_le_one.trans hL4
  have hM40 : 0 ≤ M4 := zero_le_one.trans hM4
  have hD10 : 0 ≤ D1 := zero_le_one.trans hD1
  have hC20 : 0 ≤ C2 := zero_le_one.trans hC2
  have hL2_le_L2 : Λ ^ 2 ≤ L2 := by rw [hL2_eq]; exact le_add_of_nonneg_left zero_le_one
  have hL2_le : Λ ^ 2 ≤ L4 := by rw [hL4_eq]; nlinarith only [sq_nonneg (Λ ^ 2 - 1)]
  have hL2_mul_sq : L2 * Λ ^ 2 ≤ 2 * L4 := by
    rw [hL2_eq, hL4_eq]; nlinarith only [sq_nonneg (Λ ^ 2 - 1)]
  have hM2_le : M ^ 2 ≤ M4 := by rw [hM4_eq]; nlinarith only [sq_nonneg (M ^ 2 - 1)]
  have hM4_le : M ^ 4 ≤ M4 := by rw [hM4_eq]; exact le_add_of_nonneg_left zero_le_one
  have hσ2_le : σ ^ 2 + nμ ^ 2 ≤ 2 * S4 := by
    rw [hS4_eq]; nlinarith only [sq_nonneg (σ ^ 2 - 1), sq_nonneg (nμ ^ 2 - 1)]
  have hσ4_le : (σ ^ 2 + nμ ^ 2) ^ 2 ≤ 2 * S4 := by
    have h1 : (σ ^ 2 + nμ ^ 2) ^ 2 ≤ 2 * (σ ^ 4 + nμ ^ 4) := by
      nlinarith only [sq_nonneg (σ ^ 2 - nμ ^ 2)]
    rw [hS4_eq]; linarith only [h1]
  have hP0 : 0 ≤ P := by
    rw [hP_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC20
      hW0) hLα0) hS40) hL40) hM40) hD10
  have ht1 : 16 * (d : ℝ) * K ^ 2 ≤ 147456 * P * (1 / α ^ 3) := by
    have hK_le : K ≤ 48 * (1 + nwStar) * ((1 + Real.log (1 / α)) * (σ ^ 2 + nμ ^ 2)) := by
      have h1 : σ ^ 2 * (1 + Real.log (1 / α)) + nμ ^ 2 ≤
          (1 + Real.log (1 / α)) * (σ ^ 2 + nμ ^ 2) := by
        nlinarith only [sq_nonneg nμ, h1α]
      rw [hK_eq]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (by linarith))
    have hK0 : 0 ≤ K := by
      rw [hK_eq]; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _))
    have hK2 : K ^ 2 ≤ 9216 * W * Lα * S4 := by
      have h1 : (48 * (1 + nwStar) * ((1 + Real.log (1 / α)) * (σ ^ 2 + nμ ^ 2))) ^ 2 =
          2304 * (1 + nwStar) ^ 2 * Lα * (σ ^ 2 + nμ ^ 2) ^ 2 := by rw [hLα_eq]; ring
      have h2 : 2304 * (1 + nwStar) ^ 2 * Lα * (σ ^ 2 + nμ ^ 2) ^ 2 ≤
          2304 * (2 * W) * Lα * (2 * S4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1w_sq (by norm_num))
          hLα0) hσ4_le (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg zero_le_two hW0)) hLα0)
      exact (pow_le_pow_left₀ hK0 hK_le 2).trans ((h1 ▸ h2).trans_eq (by ring))
    have hdt1 : 16 * (d : ℝ) * K ^ 2 ≤ 147456 * (1 * W * Lα * S4 * 1 * 1 * D1) * 1 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by norm_num)) hK2 (sq_nonneg K)
        (mul_nonneg (by norm_num) hD10)).trans_eq (by ring)
    have hP1 : 1 * W * Lα * S4 * 1 * 1 * D1 ≤ P := by
      rw [hP_eq]
      exact mul7_le_mul7 zero_le_one hC2 hW0 le_rfl hLα0 le_rfl hS40 le_rfl zero_le_one hL4
        zero_le_one hM4 hD10 le_rfl
    exact hdt1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hP1 (by norm_num)) h1_α3 zero_le_one
      (mul_nonneg (by norm_num) hP0)).trans_eq (by ring))
  have ht2 : 2 * (3 * Λ / (2 * α) + (Λ ^ 2 / α) * nwStar) ^ 2 ≤ 13 * P * (1 / α ^ 3) := by
    have hsum : (3 * Λ / (2 * α) + (Λ ^ 2 / α) * nwStar) ^ 2 ≤
        2 * (9 * Λ ^ 2 / (4 * α ^ 2)) + 2 * ((Λ ^ 4 / α ^ 2) * nwStar ^ 2) := by
      have hsq : (3 * Λ / (2 * α) + (Λ ^ 2 / α) * nwStar) ^ 2 ≤
          2 * (3 * Λ / (2 * α)) ^ 2 + 2 * ((Λ ^ 2 / α) * nwStar) ^ 2 := by
        nlinarith only [sq_nonneg (3 * Λ / (2 * α) - (Λ ^ 2 / α) * nwStar)]
      refine hsq.trans_eq ?_; ring
    have h1 : 9 * Λ ^ 2 / α ^ 2 + 4 * Λ ^ 4 * nwStar ^ 2 / α ^ 2 ≤
        13 * (W * L4) * (1 / α ^ 3) := by
      have ha : 9 * Λ ^ 2 / α ^ 2 ≤ 9 * (W * L4) * (1 / α ^ 3) := by
        rw [div_eq_mul_inv (9 * Λ ^ 2), show (α ^ 2)⁻¹ = 1 / α ^ 2 by rw [one_div]]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          ((le_mul_of_one_le_left hL40 hW).trans' hL2_le) (by norm_num))
          hα_23 (div_nonneg zero_le_one (sq_nonneg α))
          (mul_nonneg (by norm_num) (mul_nonneg hW0 hL40))
      have hb : 4 * Λ ^ 4 * nwStar ^ 2 / α ^ 2 ≤ 4 * (W * L4) * (1 / α ^ 3) := by
        rw [div_eq_mul_inv (4 * Λ ^ 4 * nwStar ^ 2), show (α ^ 2)⁻¹ = 1 / α ^ 2 by rw [one_div]]
        have hΛ4_le : Λ ^ 4 ≤ L4 := by rw [hL4_eq]; exact le_add_of_nonneg_left zero_le_one
        exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ4_le (by norm_num)) hw_sq_le
          (sq_nonneg _) (mul_nonneg (by norm_num) hL40)) hα_23
          (div_nonneg zero_le_one (sq_nonneg α))
          (mul_nonneg (mul_nonneg (by norm_num) hL40) hW0)).trans_eq (by ring)
      linarith only [ha, hb]
    have hP2 : 1 * W * 1 * 1 * L4 * 1 * 1 ≤ P := by
      rw [hP_eq]
      exact mul7_le_mul7 zero_le_one hC2 hW0 le_rfl zero_le_one h1α2 zero_le_one hS4 hL40 le_rfl
        zero_le_one hM4 zero_le_one hD1
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP2 (by norm_num : (0 : ℝ) ≤ 13)) h1_α3_nn
    have h0 : 2 * (3 * Λ / (2 * α) + (Λ ^ 2 / α) * nwStar) ^ 2 ≤
        9 * Λ ^ 2 / α ^ 2 + 4 * Λ ^ 4 * nwStar ^ 2 / α ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum zero_le_two).trans_eq (by ring)
    exact h0.trans ((h1.trans_eq (by ring)).trans h2)
  have ht34 : 144 * (d : ℝ) * Λ ^ 2 / α + 8 * (d : ℝ) * M ^ 4 * nwStar ^ 2 / α ≤
      152 * P * (1 / α ^ 3) := by
    have ha : 144 * (d : ℝ) * Λ ^ 2 / α ≤ 144 * P * (1 / α ^ 3) := by
      rw [div_eq_mul_inv (144 * (d : ℝ) * Λ ^ 2), show α⁻¹ = 1 / α by rw [one_div]]
      have hP3 : 1 * 1 * 1 * 1 * L4 * 1 * D1 ≤ P := by
        rw [hP_eq]
        exact mul7_le_mul7 zero_le_one hC2 zero_le_one hW zero_le_one h1α2 zero_le_one hS4
          hL40 le_rfl zero_le_one hM4 hD10 le_rfl
      have h1 : 144 * (d : ℝ) * Λ ^ 2 * (1 / α) ≤
          144 * (1 * 1 * 1 * 1 * L4 * 1 * D1) * (1 / α ^ 3) :=
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by norm_num)) hL2_le
          (sq_nonneg Λ) (mul_nonneg (by norm_num) hD10)) hα_13 (one_div_nonneg.mpr hα0.le)
          (mul_nonneg (mul_nonneg (by norm_num) hD10) hL40)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP3 (by norm_num : (0 : ℝ) ≤ 144)) h1_α3_nn)
    have hb : 8 * (d : ℝ) * M ^ 4 * nwStar ^ 2 / α ≤ 8 * P * (1 / α ^ 3) := by
      rw [div_eq_mul_inv (8 * (d : ℝ) * M ^ 4 * nwStar ^ 2), show α⁻¹ = 1 / α by rw [one_div]]
      have hP4 : 1 * W * 1 * 1 * 1 * M4 * D1 ≤ P := by
        rw [hP_eq]
        exact mul7_le_mul7 zero_le_one hC2 hW0 le_rfl zero_le_one h1α2 zero_le_one hS4
          zero_le_one hL4 hM40 le_rfl hD10 le_rfl
      have h1 : 8 * (d : ℝ) * M ^ 4 * nwStar ^ 2 * (1 / α) ≤
          8 * (1 * W * 1 * 1 * 1 * M4 * D1) * (1 / α ^ 3) :=
        (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by norm_num))
          hM4_le (pow_nonneg hM 4) (mul_nonneg (by norm_num) hD10)) hw_sq_le (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hD10) hM40)) hα_13 (one_div_nonneg.mpr hα0.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD10) hM40) hW0)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP4 (by norm_num : (0 : ℝ) ≤ 8)) h1_α3_nn)
    linarith only [ha, hb]
  have ht5 : 5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) ≤ 5760 * P / (ρ ^ 4 * α ^ 3) := by
    have hP5 : 1 * 1 * 1 * 1 * L4 * M4 * D1 ≤ P := by
      rw [hP_eq]
      exact mul7_le_mul7 zero_le_one hC2 zero_le_one hW zero_le_one h1α2 zero_le_one hS4
        hL40 le_rfl hM40 le_rfl hD10 le_rfl
    have h1 : 5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 ≤ 5760 * (1 * 1 * 1 * 1 * L4 * M4 * D1) :=
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd_le (by norm_num)) hM4_le
        (pow_nonneg hM 4) (mul_nonneg (by norm_num) hD10)) hL2_le (sq_nonneg Λ)
        (mul_nonneg (mul_nonneg (by norm_num) hD10) hM40)).trans_eq (by ring)
    exact div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hP5 (by norm_num)))
      (mul_nonneg (pow_nonneg hρ.le 4) (pow_nonneg hα0.le 3))
  have ht67 : 4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α +
      2 * R_S ^ 2 * ζ * ((d : ℝ) * Λ ^ 2 / α) ≤ 46080 * P * (1 / α ^ 3) := by
    have hlogε0 : 0 ≤ 1 + Real.log (1 / ε) :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hε_pos).mpr hε1.le))
    have hR2 : R_S ^ 2 ≤ C2 * 64 * (1 + Real.log (1 / α)) * (2 * W) *
        (3 * (nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2)) * (1 + Real.log (1 / ε)) := by
      have hsq := pow_le_pow_left₀ hRS hR_S_le 2
      have h1 : (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + nwStar) *
          (nμ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))) ^ 2 =
          64 * (1 + Real.log (1 / α)) * (1 + nwStar) ^ 2 * (nμ + σ + Λ / α) ^ 2 *
            (1 + Real.log (1 / ε)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith only [h1α]),
          Real.sq_sqrt hlogε0]; ring
      have hsum3 : (nμ + σ + Λ / α) ^ 2 ≤ 3 * (nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2) := by
        have : (Λ / α) ^ 2 = Λ ^ 2 / α ^ 2 := div_pow Λ α 2
        nlinarith only [this, sq_nonneg (nμ - σ), sq_nonneg (nμ - Λ / α),
          sq_nonneg (σ - Λ / α)]
      have hC_le : C_R ^ 2 ≤ C2 := by rw [hC2_eq]; exact le_add_of_nonneg_left zero_le_one
      rw [mul_pow, h1] at hsq
      have hpre_nn : 0 ≤ 64 * (1 + Real.log (1 / α)) := mul_nonneg (by norm_num) (by linarith)
      have h3' : 64 * (1 + Real.log (1 / α)) * (1 + nwStar) ^ 2 * (nμ + σ + Λ / α) ^ 2 ≤
          64 * (1 + Real.log (1 / α)) * (2 * W) * (3 * (nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1w_sq hpre_nn) hsum3 (sq_nonneg _)
          (mul_nonneg hpre_nn (mul_nonneg zero_le_two hW0))
      have h4 := mul_le_mul hC_le h3'
        (mul_nonneg (mul_nonneg hpre_nn (sq_nonneg _)) (sq_nonneg _)) hC20
      have hsq' : R_S ^ 2 ≤ C_R ^ 2 *
          (64 * (1 + Real.log (1 / α)) * (1 + nwStar) ^ 2 * (nμ + σ + Λ / α) ^ 2) *
          (1 + Real.log (1 / ε)) := hsq.trans_eq (by ring)
      have h_eq : C2 * (64 * (1 + Real.log (1 / α)) * (2 * W) *
          (3 * (nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2))) * (1 + Real.log (1 / ε)) =
          C2 * 64 * (1 + Real.log (1 / α)) * (2 * W) *
            (3 * (nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2)) * (1 + Real.log (1 / ε)) := by ring
      exact hsq'.trans ((mul_le_mul_of_nonneg_right h4 hlogε0).trans_eq h_eq)
    have h1_α2_le : nμ ^ 2 + σ ^ 2 ≤ (2 * S4) / α ^ 2 := by
      have h_one : (1 : ℝ) ≤ 1 / α ^ 2 :=
        (one_le_div (sq_pos_of_pos hα0)).mpr (pow_le_one₀ hα0.le hα1)
      have hmul := mul_le_mul_of_nonneg_left h_one (add_nonneg (sq_nonneg nμ) (sq_nonneg σ))
      rw [mul_one, mul_one_div] at hmul
      exact hmul.trans (div_le_div_of_nonneg_right (by linarith only [hσ2_le]) (sq_nonneg α))
    have hsum_bd : nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2 ≤ 3 * S4 * L4 / α ^ 2 := by
      have h2 : Λ ^ 2 / α ^ 2 ≤ L4 / α ^ 2 := div_le_div_of_nonneg_right hL2_le (sq_nonneg α)
      have h3 : 2 * S4 / α ^ 2 + L4 / α ^ 2 ≤ 3 * S4 * L4 / α ^ 2 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hS4, hL4]) (sq_nonneg α)
      linarith only [h1_α2_le, h2, h3]
    have hsum_bd_L2 : nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2 ≤ 3 * S4 * L2 / α ^ 2 := by
      have h2 : Λ ^ 2 / α ^ 2 ≤ L2 / α ^ 2 := div_le_div_of_nonneg_right hL2_le_L2 (sq_nonneg α)
      have h3 : 2 * S4 / α ^ 2 + L2 / α ^ 2 ≤ 3 * S4 * L2 / α ^ 2 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hS4, hL2_ge]) (sq_nonneg α)
      linarith only [h1_α2_le, h2, h3]
    have hLα1 : 1 + Real.log (1 / α) ≤ Lα := by rw [hLα_eq]; nlinarith only [h1α]
    have hpre : C2 * 64 * (1 + Real.log (1 / α)) * (2 * W) ≤ C2 * 64 * Lα * (2 * W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLα1 (mul_nonneg hC20 (by norm_num)))
        (mul_nonneg zero_le_two hW0)
    have hpre0 : 0 ≤ C2 * 64 * Lα * (2 * W) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC20 (by norm_num)) hLα0) (mul_nonneg zero_le_two hW0)
    have h3sum_nn : 0 ≤ 3 * (nμ ^ 2 + σ ^ 2 + Λ ^ 2 / α ^ 2) :=
      mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hR2_clean :
        R_S ^ 2 ≤ 1152 * C2 * W * Lα * S4 * L4 * (1 + Real.log (1 / ε)) / α ^ 2 :=
      hR2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hpre
        (mul_le_mul_of_nonneg_left hsum_bd (by norm_num)) h3sum_nn hpre0)
        hlogε0).trans_eq (by ring))
    have hR2_clean_L2 :
        R_S ^ 2 ≤ 1152 * C2 * W * Lα * S4 * L2 * (1 + Real.log (1 / ε)) / α ^ 2 :=
      hR2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hpre
        (mul_le_mul_of_nonneg_left hsum_bd_L2 (by norm_num)) h3sum_nn hpre0)
        hlogε0).trans_eq (by ring))
    have hζ_rpow : ζ ≤ ε ^ (1 / 4 : ℝ) := hζ_le.trans <| by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1.le (by norm_num)
    have hε_c := log_one_div_mul_rpow_quarter_le hε_pos hε1
    have hB24 : 0 ≤ C2 * W * Lα * S4 := mul_nonneg (mul_nonneg (mul_nonneg hC20 hW0) hLα0) hS40
    have hB5 : 0 ≤ C2 * W * Lα * S4 * L4 := mul_nonneg hB24 hL40
    have hB2_5 : 0 ≤ C2 * W * Lα * S4 * L2 := mul_nonneg hB24 hL20
    have ha : 4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α ≤ 23040 * P * (1 / α ^ 3) := by
      have hR2_clean_nn :
          0 ≤ 1152 * C2 * W * Lα * S4 * L4 * (1 + Real.log (1 / ε)) / α ^ 2 := by positivity
      have h1 : 4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α ≤
          4 * (1152 * C2 * W * Lα * S4 * L4 * (1 + Real.log (1 / ε)) / α ^ 2) * M4 * D1 *
            ε ^ (1 / 4 : ℝ) / α :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR2_clean (by norm_num)) hM2_le
            (sq_nonneg M) (mul_nonneg (by norm_num) hR2_clean_nn)) hd_le hd_nn
            (mul_nonneg (mul_nonneg (by norm_num) hR2_clean_nn) hM40))
          (Real.rpow_nonneg hε_pos.le _)) hα0.le
      have h2 : 4608 * P * ((1 + Real.log (1 / ε)) * ε ^ (1 / 4 : ℝ)) * (1 / α ^ 3) ≤
          4608 * P * 5 * (1 / α ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_c
          (mul_nonneg (by norm_num) hP0)) h1_α3_nn
      have h1_eq : 4 * (1152 * C2 * W * Lα * S4 * L4 * (1 + Real.log (1 / ε)) / α ^ 2) * M4 *
          D1 * ε ^ (1 / 4 : ℝ) / α =
          4608 * P * ((1 + Real.log (1 / ε)) * ε ^ (1 / 4 : ℝ)) * (1 / α ^ 3) := by
        rw [hP_eq]; ring
      exact h1.trans (h1_eq ▸ h2.trans_eq (by ring))
    have hb : 2 * R_S ^ 2 * ζ * ((d : ℝ) * Λ ^ 2 / α) ≤ 23040 * P * (1 / α ^ 3) := by
      have hR2ζ : R_S ^ 2 * ζ ≤ 5760 * C2 * W * Lα * S4 * L2 / α ^ 2 := by
        have h1 : R_S ^ 2 * ζ ≤
            (1152 * C2 * W * Lα * S4 * L2 * (1 + Real.log (1 / ε)) / α ^ 2) *
              ε ^ (1 / 4 : ℝ) :=
          mul_le_mul hR2_clean_L2 hζ_rpow hζ_pos.le (by positivity)
        have h2 : 1152 * C2 * W * Lα * S4 * L2 *
              ((1 + Real.log (1 / ε)) * ε ^ (1 / 4 : ℝ)) / α ^ 2 ≤
            1152 * C2 * W * Lα * S4 * L2 * 5 / α ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_c (by positivity)) (sq_nonneg α)
        exact (h1.trans_eq (by ring)).trans (h2.trans_eq (by ring))
      have h1 : 2 * (R_S ^ 2 * ζ) * ((d : ℝ) * Λ ^ 2 / α) ≤
          2 * (5760 * C2 * W * Lα * S4 * L2 / α ^ 2) * (D1 * Λ ^ 2 / α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR2ζ zero_le_two)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le (sq_nonneg Λ)) hα0.le)
          (div_nonneg (mul_nonneg hd_nn (sq_nonneg Λ)) hα0.le) (by positivity)
      have h2 : 11520 * (C2 * W * Lα * S4 * (L2 * Λ ^ 2) * 1 * D1) * (1 / α ^ 3) ≤
          11520 * (C2 * W * Lα * S4 * (2 * L4) * M4 * D1) * (1 / α ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hL2_mul_sq hB24)
            hM4 zero_le_one (mul_nonneg hB24 (mul_nonneg zero_le_two hL40))) hD10)
          (by norm_num)) h1_α3_nn
      have h2_eq : 11520 * (C2 * W * Lα * S4 * (2 * L4) * M4 * D1) * (1 / α ^ 3) =
          23040 * P * (1 / α ^ 3) := by rw [hP_eq]; ring
      exact ((le_of_eq (by ring)).trans (h1.trans_eq (by ring))).trans (h2.trans_eq h2_eq)
    linarith only [ha, hb]
  have hsum_le : 147456 * P * (1 / α ^ 3) + 13 * P * (1 / α ^ 3) + 152 * P * (1 / α ^ 3) +
      5760 * P / (ρ ^ 4 * α ^ 3) + 46080 * P * (1 / α ^ 3) ≤
      P * (200000 / α ^ 3 + 6000 / (ρ ^ 4 * α ^ 3)) := by
    have hnn1 : 0 ≤ P * (1 / α ^ 3) := mul_nonneg hP0 h1_α3_nn
    have hnn2 : 0 ≤ P / (ρ ^ 4 * α ^ 3) :=
      div_nonneg hP0 (mul_nonneg (pow_nonneg hρ.le 4) (pow_nonneg hα0.le 3))
    have hlhs : 147456 * P * (1 / α ^ 3) + 13 * P * (1 / α ^ 3) + 152 * P * (1 / α ^ 3) +
        5760 * P / (ρ ^ 4 * α ^ 3) + 46080 * P * (1 / α ^ 3) =
        193701 * (P * (1 / α ^ 3)) + 5760 * (P / (ρ ^ 4 * α ^ 3)) := by ring
    have hrhs : P * (200000 / α ^ 3 + 6000 / (ρ ^ 4 * α ^ 3)) =
        200000 * (P * (1 / α ^ 3)) + 6000 * (P / (ρ ^ 4 * α ^ 3)) := by ring
    rw [hlhs, hrhs]; linarith only [hnn1, hnn2]
  exact hbase.trans (by linarith only [ht1, ht2, ht34, ht5, ht67, hsum_le])

/-- **Unconditional `lem:gradientSecondMomentBound` (`main.tex` L2505–2527, L4963–5046)**:
unconditional second-moment bound for Algorithm 4 (`gradientSamplerVec l r ζ w`) valid for all
$\Lambda, M \ge 0$ and all $0 < \varepsilon < \alpha$. -/
theorem gradientSecondMomentBound {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M ρ σ ε ζ R_S C_R : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hR_S_le : R_S ≤ C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + ‖wStar‖) *
      (‖∫ x, x ∂D‖ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ Real.sqrt ε)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ projectionBall wHat Λ ρ α) :
    let μ := ∫ x, x ∂D
    ∫ ξ, ‖gradientSamplerVec l r ζ w ξ‖ ^ 2 ∂(gradientSamplerSeedMeasure D wStar SStar) ≤
      (1 + C_R ^ 2) * (1 + ‖wStar‖ ^ 2) * (1 + Real.log (1 / α)) ^ 2 *
        (1 + σ ^ 4 + ‖μ‖ ^ 4) * (1 + Λ ^ 4) * (1 + M ^ 4) * (d + 1 : ℝ) *
        (200000 / α ^ 3 + 6000 / (ρ ^ 4 * α ^ 3)) := by
  intro μ
  have hbase := gradientSecondMomentBound_of_radius hSStar hmass hmom hcons hsg hε_pos hε_lt
    hS_close hS_sub hζ_pos hwStar hw
  have hS_meas : MeasurableSet (⋃ i : Fin kS, Set.Icc (l i) (r i)) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS_meas hSStar hmass hε_lt hS_close
  have hS0 : 0 < (gaussianReal 0 1).real (⋃ i : Fin kS, Set.Icc (l i) (r i)) :=
    hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have hS_ne : (⋃ i : Fin kS, Set.Icc (l i) (r i)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, measureReal_empty] at hS0; exact lt_irrefl 0 hS0
  have hRS : 0 ≤ R_S := by
    obtain ⟨z0, hz0⟩ := hS_ne; linarith only [(hS_sub hz0).1, (hS_sub hz0).2]
  exact gsm_alg_inner hmass.1 hmass.2.1 hmom.1 hmom.2.1 hcons.1 hε_pos hε_lt hζ_pos hζ_le
    hRS (norm_nonneg wStar) hR_S_le
    (W := 1 + ‖wStar‖ ^ 2) (Lα := (1 + Real.log (1 / α)) ^ 2) (S4 := 1 + σ ^ 4 + ‖μ‖ ^ 4)
    (L2 := 1 + Λ ^ 2) (L4 := 1 + Λ ^ 4) (M4 := 1 + M ^ 4) (D1 := (d : ℝ) + 1) (C2 := 1 + C_R ^ 2)
    (K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hbase

/-- Collapsed **`lem:gradientSecondMomentBound`** for $1 \le \Lambda, M$ and
$1 \le d$. -/
theorem gradientSecondMomentBound_of_one_le {d kS : ℕ} (hd : 1 ≤ d)
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M ρ σ ε ζ R_S C_R : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hR_S_le : R_S ≤ C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + ‖wStar‖) *
      (‖∫ x, x ∂D‖ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ Real.sqrt ε)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ projectionBall wHat Λ ρ α) :
    let μ := ∫ x, x ∂D
    ∫ ξ, ‖gradientSamplerVec l r ζ w ξ‖ ^ 2 ∂(gradientSamplerSeedMeasure D wStar SStar) ≤
      (1 + C_R ^ 2) * (1 + ‖wStar‖ ^ 2) * (1 + Real.log (1 / α)) ^ 2 *
        (σ ^ 4 + ‖μ‖ ^ 4) * Λ ^ 4 * M ^ 4 * (d : ℝ) *
        (3200000 / α ^ 3 + 96000 / (ρ ^ 4 * α ^ 3)) := by
  intro μ
  have hbase := gradientSecondMomentBound hSStar hmass hmom hcons hsg hε_pos hε_lt hS_close hS_sub
    hR_S_le hζ_pos hζ_le hwStar hw
  have hα0 := hmass.1; have hρ := hcons.1; have hσ := hsg.1
  have h1S : 1 + σ ^ 4 + ‖μ‖ ^ 4 ≤ 2 * (σ ^ 4 + ‖μ‖ ^ 4) := by
    have h2 : 1 ≤ σ ^ 2 := by nlinarith only [hσ, sq_nonneg σ]
    have h4 : 1 ≤ σ ^ 4 := by nlinarith only [h2, sq_nonneg (σ ^ 2)]
    linarith only [h4, sq_nonneg (σ ^ 2), sq_nonneg (‖μ‖ ^ 2)]
  have h1L : 1 + Λ ^ 4 ≤ 2 * Λ ^ 4 := by
    have h2 : 1 ≤ Λ ^ 2 := by nlinarith only [hΛ, sq_nonneg Λ]
    have h4 : 1 ≤ Λ ^ 4 := by nlinarith only [h2, sq_nonneg (Λ ^ 2)]
    linarith only [h4]
  have h1M : 1 + M ^ 4 ≤ 2 * M ^ 4 := by
    have h2 : 1 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg M]
    have h4 : 1 ≤ M ^ 4 := by nlinarith only [h2, sq_nonneg (M ^ 2)]
    linarith only [h4]
  have h1D : (d + 1 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [this]
  have h1Lα : 0 ≤ (1 + Real.log (1 / α)) ^ 2 := sq_nonneg _
  have hfac : (1 + C_R ^ 2) * (1 + ‖wStar‖ ^ 2) * (1 + Real.log (1 / α)) ^ 2 *
      (1 + σ ^ 4 + ‖μ‖ ^ 4) * (1 + Λ ^ 4) * (1 + M ^ 4) * (d + 1 : ℝ) *
      (200000 / α ^ 3 + 6000 / (ρ ^ 4 * α ^ 3)) ≤
      (1 + C_R ^ 2) * (1 + ‖wStar‖ ^ 2) * (1 + Real.log (1 / α)) ^ 2 *
        (2 * (σ ^ 4 + ‖μ‖ ^ 4)) * (2 * Λ ^ 4) * (2 * M ^ 4) * (2 * (d : ℝ)) *
        (200000 / α ^ 3 + 6000 / (ρ ^ 4 * α ^ 3)) := by gcongr
  exact hbase.trans (hfac.trans_eq (by ring))

end GradientSecondMomentBounds

end Papers.arxiv_2602_12534

end

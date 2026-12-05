module

public import Papers.arxiv_2607_05922.Asymptotics
public import Mathlib.Analysis.Normed.Group.RadialFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Moving Planes, Radial Symmetry, and Radial Monotonicity

Method of moving planes in integral form for positive solutions of the doubly weighted reversed
Stein–Weiss Euler–Lagrange system on $\mathbb{R}^n$, establishing radial symmetry and radial
monotonicity via a uniform weighted-$L^\infty$ contraction argument.

## Main declarations

* `Papers.arxiv_2607_05922.integrable_weight_left` and
  `Papers.arxiv_2607_05922.integrable_weight_right`: global Lebesgue integrability of the
  linearized moving-plane weights.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.movingPlanes_contraction_empty`:
  uniform weighted-$L^\infty$ small-volume contraction principle.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.movingPlanes_start`: Step 1, starting
  the moving planes near $-\infty$.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.movingPlanes_push_to_zero`: Step 2,
  pushing the maximal threshold $\mu_0 \le 0$ until either $\mu_0 = 0$ or plane symmetry holds at
  $T_{\mu_0}$.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.movingPlanes_zero`: Step 3, ruling out
  $\mu_0 < 0$ when $\alpha + \beta > 0$.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.radialSymm_and_radialMono` and
  `Papers.arxiv_2607_05922.IsAEPositiveSteinWeissSolution.exists_radialSymm_and_radialMono`:
  Step 4, radial symmetry and radial monotonicity for pointwise and almost-everywhere positive
  solutions (Theorem 1.1, `\label{Rth3}`).

## Source correspondence

* `arXiv:2607.05922v1`, Section 1 (Theorem 1.1, `\label{Rth3}`) and Section 3 (Steps 1–4).
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Linearized weight integrability -/

section WeightIntegrability

private lemma exp_pos_of_crit {n : ℕ} {α β p₁ p₂ Λ : ℝ} (hn : 1 ≤ n)
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n) :
    (n : ℝ) < (p₁ - 1) * (Λ + α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp₁_pos : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hp₂_pos : 0 < p₂ - 1 := sub_pos.mpr hp₂
  have hβ_div : β / n < 1 / (p₂ - 1) := by
    rw [div_lt_div_iff₀ hn_pos hp₂_pos, one_mul]
    exact (lt_div_iff₀ hp₂_pos).mp hβn
  have hlt : 1 / (p₁ - 1) < (Λ + α) / n := by
    have hsum : 1 / (p₁ - 1) + β / n < 1 / (p₁ - 1) + 1 / (p₂ - 1) := by linarith
    have hsplit : (α + β + Λ) / n = (Λ + α) / n + β / n := by ring
    linarith [hsum.trans_le hcrit]
  rw [div_lt_div_iff₀ hp₁_pos hn_pos, one_mul] at hlt
  linarith

private lemma integrable_linWeight_aux {n : ℕ} {Λ γ q : ℝ} (hn : 1 ≤ n)
    (hq : 1 < q) (hγn : γ < (n : ℝ) / (q - 1)) (hdim : (n : ℝ) < (q - 1) * (Λ + γ)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ Λ) ^ (1 - q) * ‖y‖ ^ ((1 - q) * γ)) volume := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (1 + ‖y‖ ^ Λ) ^ (1 - q) * ‖y‖ ^ ((1 - q) * γ)
  have hq_nonpos : 1 - q ≤ 0 := by linarith
  have hf_meas : AEStronglyMeasurable f volume :=
    (((measurable_const.add (continuous_norm.measurable.pow_const Λ)).pow_const (1 - q)).mul
      (continuous_norm.measurable.pow_const ((1 - q) * γ))).aestronglyMeasurable
  have hf_ball : IntegrableOn f (Metric.ball 0 2) volume := by
    have hs_ball : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (1 - q) * γ := by
      rw [finrank_euclideanSpace_fin]
      have hmul : γ * (q - 1) < n := (lt_div_iff₀ (sub_pos.mpr hq)).mp hγn
      linarith
    refine (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n))
      (mu := volume) hs_ball (R := 2)).mono' hf_meas.restrict (Eventually.of_forall fun y ↦ ?_)
    have hy0 : 0 ≤ ‖y‖ ^ ((1 - q) * γ) := Real.rpow_nonneg (norm_nonneg y) _
    have h1 : (1 + ‖y‖ ^ Λ) ^ (1 - q) ≤ 1 := by
      have hle : 1 ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) Λ)
      simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hle hq_nonpos
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hy0)]
    exact (mul_le_mul_of_nonneg_right h1 hy0).trans (by rw [one_mul])
  have hf_compl : IntegrableOn f (Metric.closedBall 0 1)ᶜ volume := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_iff.mpr
      ⟨0, stdUnitVec hn, fun h0 ↦ by simpa [norm_stdUnitVec hn] using congrArg norm h0⟩
    have hs_compl :
        (1 - q) * (Λ + γ) < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin n)) (mu := volume) zero_lt_one).mpr hs_compl).mono'
      hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy1 : 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    have h1 : (1 + ‖y‖ ^ Λ) ^ (1 - q) ≤ (‖y‖ ^ Λ) ^ (1 - q) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy_pos Λ)
        (le_add_of_nonneg_left zero_le_one) hq_nonpos
    have hrpow : (‖y‖ ^ Λ) ^ (1 - q) * ‖y‖ ^ ((1 - q) * γ) = ‖y‖ ^ ((1 - q) * (Λ + γ)) := by
      rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]; congr 1; ring
    have hy0 : 0 ≤ ‖y‖ ^ ((1 - q) * γ) := Real.rpow_nonneg hy_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hy0)]
    exact (mul_le_mul_of_nonneg_right h1 hy0).trans_eq hrpow
  have huniv : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = Set.univ := by
    ext y
    simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le, Set.mem_univ, iff_true]
    by_cases h2 : ‖y‖ < 2
    · exact Or.inl h2
    · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← huniv]
  exact hf_ball.union hf_compl

/-- Global Lebesgue integrability of the left linearized moving-plane weight
$(1 + \|y\|^\Lambda)^{1 - p_1} \|y\|^{(1 - p_1)\alpha}$ under the Stein–Weiss exponent
conditions. -/
theorem integrable_weight_left {n : ℕ} {α β p₁ p₂ Λ : ℝ} (hn : 1 ≤ n)
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ Λ) ^ (1 - p₁) * ‖y‖ ^ ((1 - p₁) * α)) volume :=
  integrable_linWeight_aux hn hp₁ hαn (exp_pos_of_crit hn hp₁ hp₂ hβn hcrit)

/-- Global Lebesgue integrability of the right linearized moving-plane weight
$(1 + \|y\|^\Lambda)^{1 - p_2} \|y\|^{(1 - p_2)\beta}$ under the Stein–Weiss exponent
conditions. -/
theorem integrable_weight_right {n : ℕ} {α β p₁ p₂ Λ : ℝ} (hn : 1 ≤ n)
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ Λ) ^ (1 - p₂) * ‖y‖ ^ ((1 - p₂) * β)) volume :=
  integrable_linWeight_aux hn hp₂ hβn
    (exp_pos_of_crit hn hp₂ hp₁ hαn (by simpa [add_comm, add_assoc, add_left_comm] using hcrit))

end WeightIntegrability

/-! ### Uniform weighted-$L^\infty$ contraction inequality -/

section Contraction

private def badW {n : ℕ} (α p₁ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ movingHalfSpace e μ |
    steinWeissAuxW α p₁ u x < steinWeissAuxW α p₁ u (reflectMovingPlane e μ x)}

private def badS {n : ℕ} (α β p₁ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ movingHalfSpace e μ |
    steinWeissAuxS α β p₁ Λ u v x <
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x)}

private def supNormW {n : ℕ} (α p₁ Λ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : ℝ :=
  sSup (Set.range (Set.indicator (badW α p₁ u e μ) fun x ↦
    (steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) - steinWeissAuxW α p₁ u x) /
      (‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖x‖ ^ Λ))))

private def supNormS {n : ℕ} (α β p₁ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : ℝ :=
  sSup (Set.range (Set.indicator (badS α β p₁ Λ u v e μ) fun x ↦
    (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) -
      steinWeissAuxS α β p₁ Λ u v x) / (1 + ‖x‖ ^ Λ)))

private lemma continuous_reflectMovingPlane {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ = 1) (μ : ℝ) : Continuous (reflectMovingPlane e μ) := by
  rw [← coe_reflectMovingPlaneIsom e μ he]
  exact (reflectMovingPlaneIsom e μ he).continuous

private lemma measurableSet_badW {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hp₁ : 1 < p₁) (hΛ : 0 < Λ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (μ : ℝ) :
    MeasurableSet (badW α p₁ u e μ) := by
  have hw := h.continuous_steinWeissAuxW hn hα₀ hp₁ hΛ
  exact (measurableSet_movingHalfSpace e μ).inter
    (isOpen_lt hw (hw.comp (continuous_reflectMovingPlane e he μ))).measurableSet

private lemma measurableSet_badS {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (μ : ℝ) :
    MeasurableSet (badS α β p₁ Λ u v e μ) := by
  have hs := h.continuous_steinWeissAuxS hn hΛ
  exact (measurableSet_movingHalfSpace e μ).inter
    (isOpen_lt hs (hs.comp (continuous_reflectMovingPlane e he μ))).measurableSet

private lemma nullSingletonClass_volume_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_iff.mpr
    ⟨0, stdUnitVec hn, fun h0 ↦ by simpa [norm_stdUnitVec hn] using congrArg norm h0⟩
  infer_instance

private lemma reflect_ne_zero_of_ne {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (μ : ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ (2 * μ) • e) :
    reflectMovingPlane e μ y ≠ 0 := by
  intro h0
  apply hy
  have h1 := congrArg (reflectMovingPlane e μ) h0
  rw [reflectMovingPlane_reflectMovingPlane he, reflectMovingPlane_def, inner_zero_left,
    zero_sub, show 2 * (0 - μ) = -(2 * μ) by ring, neg_smul, neg_neg] at h1
  exact h1

private lemma ne_zero_of_mem_halfSpace {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hμ : μ < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace e μ) : x ≠ 0 := by
  intro h0
  rw [mem_movingHalfSpace_iff, h0, inner_zero_left] at hx
  linarith

private lemma w_eq_rpow_t_of_mem_badW {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hα₀ : 0 ≤ α) {e : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hμ : μ < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ badW α p₁ u e μ) :
    0 < ‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) ∧
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) =
        ‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) *
          steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ x) := by
  rcases hα₀.eq_or_lt with rfl | hαpos
  · simp only [mul_zero, Real.rpow_zero, one_mul, zero_lt_one, true_and]
    rw [steinWeissAuxW_zero_left, h.eq_left _, h.steinWeissAuxT_eq _, Real.rpow_zero, one_mul]
  · have hxm_ne : reflectMovingPlane e μ x ≠ 0 := by
      intro h0
      have hw0 : steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) = 0 := by
        rw [h0]; exact h.steinWeissAuxW_zero hαpos
      have hwpos := h.steinWeissAuxW_pos_of_ne_zero (ne_zero_of_mem_halfSpace hμ hx.1)
      linarith [hx.2]
    exact ⟨Real.rpow_pos_of_pos (norm_pos_iff.mpr hxm_ne) _,
      steinWeissAuxW_eq_rpow_mul_steinWeissAuxT α β p₁ p₂ Λ u v hxm_ne⟩

private lemma supNormW_props {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hΛ : 0 < Λ) (hα₀ : 0 ≤ α) {Ct : ℝ} (hCt_pos : 0 < Ct)
    (hCt : ∀ z, steinWeissAuxT α β p₂ Λ u v z ≤ Ct * (1 + ‖z‖ ^ Λ))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ : ℝ} (hμ : μ < 0) :
    0 ≤ supNormW α p₁ Λ u e μ ∧ ∀ x ∈ badW α p₁ u e μ,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) - steinWeissAuxW α p₁ u x ≤
        supNormW α p₁ Λ u e μ *
          (‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖x‖ ^ Λ)) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := Set.indicator (badW α p₁ u e μ) fun x ↦
    (steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) - steinWeissAuxW α p₁ u x) /
      (‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖x‖ ^ Λ))
  have h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉ badW α p₁ u e μ :=
    fun h0 ↦ ne_zero_of_mem_halfSpace hμ h0.1 rfl
  have hupper : ∀ b ∈ Set.range g, b ≤ Ct := by
    rintro _ ⟨x, rfl⟩
    dsimp only [g]
    by_cases hx : x ∈ badW α p₁ u e μ
    · rw [Set.indicator_of_mem hx]
      obtain ⟨hrpow_pos, hw_refl⟩ := w_eq_rpow_t_of_mem_badW h hα₀ hμ hx
      have hw_pos := h.steinWeissAuxW_pos_of_ne_zero (ne_zero_of_mem_halfSpace hμ hx.1)
      have h1_le : 1 + ‖reflectMovingPlane e μ x‖ ^ Λ ≤ 1 + ‖x‖ ^ Λ := by
        gcongr; exact norm_reflectMovingPlane_le he hμ.le hx.1
      have hnum : steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) - steinWeissAuxW α p₁ u x ≤
          Ct * (‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖x‖ ^ Λ)) := by
        have h1 : steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤
            ‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) *
              (Ct * (1 + ‖reflectMovingPlane e μ x‖ ^ Λ)) := by
          rw [hw_refl]; exact mul_le_mul_of_nonneg_left (hCt _) hrpow_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1_le
          (mul_nonneg hrpow_pos.le hCt_pos.le)
        linarith
      exact (div_le_iff₀ (mul_pos hrpow_pos (by positivity))).mpr hnum
    · rw [Set.indicator_of_notMem hx]; exact hCt_pos.le
  refine ⟨?_, fun x hx ↦ ?_⟩
  · calc
      0 = g 0 := (Set.indicator_of_notMem h0_not _).symm
      _ ≤ supNormW α p₁ Λ u e μ := le_csSup ⟨Ct, hupper⟩ ⟨0, rfl⟩
  · obtain ⟨hrpow_pos, _⟩ := w_eq_rpow_t_of_mem_badW h hα₀ hμ hx
    have hle : g x ≤ supNormW α p₁ Λ u e μ := le_csSup ⟨Ct, hupper⟩ ⟨x, rfl⟩
    dsimp only [g] at hle
    rw [Set.indicator_of_mem hx] at hle
    exact (div_le_iff₀ (mul_pos hrpow_pos (by positivity))).mp hle

private lemma supNormS_props {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 1 < p₁) (hΛ : 0 < Λ) {Cs : ℝ} (hCs_pos : 0 < Cs)
    (hCs : ∀ z, steinWeissAuxS α β p₁ Λ u v z ≤ Cs * (1 + ‖z‖ ^ Λ))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ : ℝ} (hμ : μ < 0) :
    0 ≤ supNormS α β p₁ Λ u v e μ ∧ ∀ x ∈ badS α β p₁ Λ u v e μ,
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) -
          steinWeissAuxS α β p₁ Λ u v x ≤
        supNormS α β p₁ Λ u v e μ * (1 + ‖x‖ ^ Λ) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := Set.indicator (badS α β p₁ Λ u v e μ) fun x ↦
    (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) -
      steinWeissAuxS α β p₁ Λ u v x) / (1 + ‖x‖ ^ Λ)
  have h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉ badS α β p₁ Λ u v e μ :=
    fun h0 ↦ ne_zero_of_mem_halfSpace hμ h0.1 rfl
  have hupper : ∀ b ∈ Set.range g, b ≤ Cs := by
    rintro _ ⟨x, rfl⟩
    dsimp only [g]
    by_cases hx : x ∈ badS α β p₁ Λ u v e μ
    · rw [Set.indicator_of_mem hx]
      have h1_le : 1 + ‖reflectMovingPlane e μ x‖ ^ Λ ≤ 1 + ‖x‖ ^ Λ := by
        gcongr; exact norm_reflectMovingPlane_le he hμ.le hx.1
      have hs_pos := h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ x
      have hnum : steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) -
            steinWeissAuxS α β p₁ Λ u v x ≤ Cs * (1 + ‖x‖ ^ Λ) := by
        have := hCs (reflectMovingPlane e μ x)
        nlinarith
      exact (div_le_iff₀ (by positivity : 0 < 1 + ‖x‖ ^ Λ)).mpr hnum
    · rw [Set.indicator_of_notMem hx]; exact hCs_pos.le
  refine ⟨?_, fun x hx ↦ ?_⟩
  · calc
      0 = g 0 := (Set.indicator_of_notMem h0_not _).symm
      _ ≤ supNormS α β p₁ Λ u v e μ := le_csSup ⟨Cs, hupper⟩ ⟨0, rfl⟩
  · have hle : g x ≤ supNormS α β p₁ Λ u v e μ := le_csSup ⟨Cs, hupper⟩ ⟨x, rfl⟩
    dsimp only [g] at hle
    rw [Set.indicator_of_mem hx] at hle
    exact (div_le_iff₀ (by positivity : 0 < 1 + ‖x‖ ^ Λ)).mp hle

private lemma rpow_neg_sub_le {a b q : ℝ} (ha : 0 < a) (hab : a < b) (hq : 0 < q) :
    a ^ (-q) - b ^ (-q) ≤ q * a ^ (-q - 1) * (b - a) := by
  have hd : ∀ c ∈ Set.Icc a b,
      HasDerivAt (fun r : ℝ ↦ r ^ (-q)) ((-q) * c ^ (-q - 1)) c := fun c hc ↦ by
    simpa [one_mul] using Real.hasDerivAt_rpow_const (p := -q) (Or.inl (lt_of_lt_of_le ha hc.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ (-q)) _ hab
    (fun c hc ↦ (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc ↦ hd c (Set.Ioo_subset_Icc_self hc))
  have hc_le : c ^ (-q - 1) ≤ a ^ (-q - 1) :=
    Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : a ^ (-q) - b ^ (-q) = q * c ^ (-q - 1) * (b - a) := by
    have h1 := (eq_div_iff hba.ne').mp hslope
    linarith
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hq.le) hba.le

private lemma movingGreenDiff_le_bound {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ : ℝ} (hμ : μ ≤ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace e μ)
    (y : EuclideanSpace ℝ (Fin n)) :
    movingGreenDiff Λ e μ x y ≤ 2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ) := by
  have h1 : movingGreenDiff Λ e μ x y ≤ ‖reflectMovingPlane e μ x - y‖ ^ Λ := by
    rw [movingGreenDiff_def]; linarith [Real.rpow_nonneg (norm_nonneg (x - y)) Λ]
  have h2 := norm_sub_rpow_le hΛ (reflectMovingPlane e μ x) y
  have h3 : 1 + ‖reflectMovingPlane e μ x‖ ^ Λ ≤ 1 + ‖x‖ ^ Λ := by
    gcongr; exact norm_reflectMovingPlane_le he hμ hx
  exact h1.trans (h2.trans (by gcongr))

private lemma rpow_one_add_sandwich {r Λ q : ℝ} (hr : 0 ≤ r) :
    (1 + r ^ Λ) * (1 + r ^ Λ) ^ (-q - 1) * (1 + r ^ Λ) = (1 + r ^ Λ) ^ (1 - q) := by
  have hpos : 0 < 1 + r ^ Λ := by positivity
  calc
    (1 + r ^ Λ) * (1 + r ^ Λ) ^ (-q - 1) * (1 + r ^ Λ)
        = (1 + r ^ Λ) ^ (1 : ℝ) * (1 + r ^ Λ) ^ (-q - 1) * (1 + r ^ Λ) ^ (1 : ℝ) := by simp
    _ = (1 + r ^ Λ) ^ (1 + (-q - 1) + 1) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
    _ = (1 + r ^ Λ) ^ (1 - q) := by congr 1; ring

private lemma supNormW_le {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    {Cs : ℝ} (hCs_pos : 0 < Cs)
    (hCs : ∀ z, Cs⁻¹ * (1 + ‖z‖ ^ Λ) ≤ steinWeissAuxS α β p₁ Λ u v z ∧
      steinWeissAuxS α β p₁ Λ u v z ≤ Cs * (1 + ‖z‖ ^ Λ))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ : ℝ} (hμ : μ < 0) :
    supNormW α p₁ Λ u e μ ≤
      (2 ^ Λ * p₂ * Cs ^ (p₂ + 1)) *
        (∫ y in badS α β p₁ Λ u v e μ, (1 + ‖y‖ ^ Λ) ^ (1 - p₂) * ‖y‖ ^ ((1 - p₂) * β)) *
        supNormS α β p₁ Λ u v e μ := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂_pos : 0 < p₂ := zero_lt_one.trans hp₂
  have := nullSingletonClass_volume_of_one_le hn
  obtain ⟨hsupS_nn, hsupS_bd⟩ := supNormS_props h hn hp₁ hΛ hCs_pos (fun z ↦ (hCs z).2) he hμ
  let Cw : ℝ := 2 ^ Λ * p₂ * Cs ^ (p₂ + 1)
  let IW : ℝ :=
    ∫ y in badS α β p₁ Λ u v e μ, (1 + ‖y‖ ^ Λ) ^ (1 - p₂) * ‖y‖ ^ ((1 - p₂) * β)
  have hWR_int := integrable_weight_right hn hp₁ hp₂ hαn hβn hcrit
  have hIW_nn : 0 ≤ IW :=
    setIntegral_nonneg (measurableSet_badS h hn hΛ he μ) fun y _ ↦ by positivity
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ badW α p₁ u e μ
  · rw [Set.indicator_of_mem hx]
    obtain ⟨hrpow_pos, hw_refl⟩ := w_eq_rpow_t_of_mem_badW h hα₀ hμ hx
    have hw_x := steinWeissAuxW_eq_rpow_mul_steinWeissAuxT α β p₁ p₂ Λ u v
      (ne_zero_of_mem_halfSpace hμ hx.1)
    refine (div_le_iff₀ (mul_pos hrpow_pos (by positivity))).mpr ?_
    have hrpow_le : ‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) ≤
        ‖x‖ ^ ((1 - 1 / p₁) * α) := Real.rpow_le_rpow (norm_nonneg _)
      (norm_reflectMovingPlane_le he hμ.le hx.1)
      (mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp₁.le hp₁_pos.le)) hα₀)
    have ht_pos := h.steinWeissAuxT_pos hn hp₂_pos hΛ x
    have hw_sub_le :
        steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) - steinWeissAuxW α p₁ u x ≤
          ‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) *
            (steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ x) -
              steinWeissAuxT α β p₂ Λ u v x) := by
      rw [hw_refl, hw_x]
      linarith [mul_le_mul_of_nonneg_right hrpow_le ht_pos.le]
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      movingGreenDiff Λ e μ x y *
        ((steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β) -
          (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)) ^ (-p₂) *
            ‖reflectMovingPlane e μ y‖ ^ ((1 - p₂) * β))
    let G : EuclideanSpace ℝ (Fin n) → ℝ :=
      Set.indicator (badS α β p₁ Λ u v e μ) fun y ↦
        Cw * (1 + ‖x‖ ^ Λ) * supNormS α β p₁ Λ u v e μ *
          ((1 + ‖y‖ ^ Λ) ^ (1 - p₂) * ‖y‖ ^ ((1 - p₂) * β))
    have ht_eq : steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ x) -
        steinWeissAuxT α β p₂ Λ u v x = ∫ y in movingHalfSpace e μ, F y := by
      have hneg := congrArg Neg.neg (h.steinWeissAuxT_sub_reflect he hβ₀ hp₂ μ x)
      rw [neg_sub, ← integral_neg] at hneg
      refine hneg.trans (setIntegral_congr_fun (measurableSet_movingHalfSpace e μ) fun y _ ↦ ?_)
      dsimp only [F]; ring
    have hF_int : IntegrableOn F (movingHalfSpace e μ \ {(2 * μ) • e}) volume := by
      have hInt := (h.integrableOn_movingGreenDiff_mul_steinWeissAuxS he hβ₀ hp₂ μ x).neg
      refine (hInt.mono_set Set.sdiff_subset).congr_fun (fun y _ ↦ ?_)
        ((measurableSet_movingHalfSpace e μ).diff (measurableSet_singleton _))
      dsimp only [Pi.neg_apply, F]; ring
    have hG_int : Integrable G volume :=
      (integrable_indicator_iff (measurableSet_badS h hn hΛ he μ)).mpr
        (hWR_int.const_mul _).integrableOn
    have hae_set :
        (movingHalfSpace e μ \ {(2 * μ) • e} : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
          movingHalfSpace e μ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) ((2 * μ) • e))]
        with y hy
      exact ⟨fun hy' ↦ hy'.1, fun hy' ↦ ⟨hy', hy⟩⟩
    have hmono_pt : ∀ y ∈ movingHalfSpace e μ \ {(2 * μ) • e}, F y ≤ G y := by
      intro y ⟨hy_mem, hy_ne_refl⟩
      have hy_refl_ne := reflect_ne_zero_of_ne he μ hy_ne_refl
      have hG_diff_nn := movingGreenDiff_nonneg hΛ he hx.1 hy_mem
      have hy_rpow_le : ‖y‖ ^ ((1 - p₂) * β) ≤ ‖reflectMovingPlane e μ y‖ ^ ((1 - p₂) * β) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy_refl_ne)
          (norm_reflectMovingPlane_le he hμ.le hy_mem)
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp₂.le) hβ₀)
      have hsy_pos := h.steinWeissAuxS_pos hn hp₁_pos hΛ y
      have hsym_pos := h.steinWeissAuxS_pos hn hp₁_pos hΛ (reflectMovingPlane e μ y)
      dsimp only [G]
      by_cases hy_bad : y ∈ badS α β p₁ Λ u v e μ
      · rw [Set.indicator_of_mem hy_bad]
        have hs_lt := hy_bad.2
        have hG_le := movingGreenDiff_le_bound hΛ he hμ.le hx.1 y
        have hdiff_le :
            (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β) -
                (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)) ^ (-p₂) *
                  ‖reflectMovingPlane e μ y‖ ^ ((1 - p₂) * β) ≤
              ((steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) -
                (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)) ^ (-p₂)) *
                  ‖y‖ ^ ((1 - p₂) * β) := by
          linarith [mul_le_mul_of_nonneg_left hy_rpow_le (Real.rpow_nonneg hsym_pos.le (-p₂))]
        have hmvt := rpow_neg_sub_le hsy_pos hs_lt hp₂_pos
        have hspow_le : (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂ - 1) ≤
            Cs ^ (p₂ + 1) * (1 + ‖y‖ ^ Λ) ^ (-p₂ - 1) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (hCs y).1
            (by linarith : -p₂ - 1 ≤ 0)
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hCs_pos.le,
            ← Real.rpow_neg hCs_pos.le] at h1
          simpa [neg_neg, show -(-p₂ - 1) = p₂ + 1 by ring] using h1
        have hs_diff := hsupS_bd y hy_bad
        have hstep1 : (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) -
              (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)) ^ (-p₂) ≤
            p₂ * Cs ^ (p₂ + 1) * supNormS α β p₁ Λ u v e μ *
              ((1 + ‖y‖ ^ Λ) ^ (-p₂ - 1) * (1 + ‖y‖ ^ Λ)) := by
          calc
            _ ≤ p₂ * (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂ - 1) *
                  (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y) -
                    steinWeissAuxS α β p₁ Λ u v y) := hmvt
            _ ≤ p₂ * (Cs ^ (p₂ + 1) * (1 + ‖y‖ ^ Λ) ^ (-p₂ - 1)) *
                  (supNormS α β p₁ Λ u v e μ * (1 + ‖y‖ ^ Λ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hspow_le hp₂_pos.le) hs_diff
                (sub_nonneg.mpr hs_lt.le) (by positivity)
            _ = _ := by ring
        have hdiff_ub := hdiff_le.trans
          (mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg (norm_nonneg y) _))
        have hprod : F y ≤ (2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ)) *
            (p₂ * Cs ^ (p₂ + 1) * supNormS α β p₁ Λ u v e μ *
              ((1 + ‖y‖ ^ Λ) ^ (-p₂ - 1) * (1 + ‖y‖ ^ Λ)) *
              ‖y‖ ^ ((1 - p₂) * β)) :=
          (mul_le_mul_of_nonneg_left hdiff_ub hG_diff_nn).trans
            (mul_le_mul_of_nonneg_right hG_le (by positivity))
        calc
          F y ≤ _ := hprod
          _ = Cw * (1 + ‖x‖ ^ Λ) * supNormS α β p₁ Λ u v e μ *
              (((1 + ‖y‖ ^ Λ) * (1 + ‖y‖ ^ Λ) ^ (-p₂ - 1) * (1 + ‖y‖ ^ Λ)) *
                ‖y‖ ^ ((1 - p₂) * β)) := by dsimp only [Cw]; ring
          _ = _ := by rw [rpow_one_add_sandwich (norm_nonneg y)]
      · rw [Set.indicator_of_notMem hy_bad]
        have hs_ge : steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y) ≤
            steinWeissAuxS α β p₁ Λ u v y := by
          by_contra! hlt; exact hy_bad ⟨hy_mem, hlt⟩
        have hs_rpow := Real.rpow_le_rpow_of_nonpos hsym_pos hs_ge (by linarith : -p₂ ≤ 0)
        exact mul_nonpos_of_nonneg_of_nonpos hG_diff_nn
          (sub_nonpos.mpr (mul_le_mul hs_rpow hy_rpow_le (by positivity) (by positivity)))
    have hG_nn : (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume] G := Eventually.of_forall fun y ↦ by
      dsimp only [G]
      by_cases hy : y ∈ badS α β p₁ Λ u v e μ
      · rw [Set.indicator_of_mem hy]; positivity
      · rw [Set.indicator_of_notMem hy]
    have ht_le :
        steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ x) -
            steinWeissAuxT α β p₂ Λ u v x ≤ Cw * (1 + ‖x‖ ^ Λ) * supNormS α β p₁ Λ u v e μ * IW :=
      calc
        _ = ∫ y in movingHalfSpace e μ \ {(2 * μ) • e}, F y := by
          rw [ht_eq, setIntegral_congr_set hae_set]
        _ ≤ ∫ y in movingHalfSpace e μ \ {(2 * μ) • e}, G y :=
          setIntegral_mono_on hF_int hG_int.integrableOn
            ((measurableSet_movingHalfSpace e μ).diff (measurableSet_singleton _)) hmono_pt
        _ ≤ ∫ y, G y := setIntegral_le_integral hG_int hG_nn
        _ = _ := by
          dsimp only [G, IW]
          rw [integral_indicator (measurableSet_badS h hn hΛ he μ), integral_const_mul]
    calc
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) - steinWeissAuxW α p₁ u x
          ≤ ‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) *
              (Cw * (1 + ‖x‖ ^ Λ) * supNormS α β p₁ Λ u v e μ * IW) :=
            hw_sub_le.trans (mul_le_mul_of_nonneg_left ht_le hrpow_pos.le)
      _ = (Cw * IW * supNormS α β p₁ Λ u v e μ) *
            (‖reflectMovingPlane e μ x‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖x‖ ^ Λ)) := by ring
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (mul_nonneg (by positivity) hIW_nn) hsupS_nn

private lemma supNormS_le {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1)) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    {Ct : ℝ} (hCt_pos : 0 < Ct)
    (hCt : ∀ z, Ct⁻¹ * (1 + ‖z‖ ^ Λ) ≤ steinWeissAuxT α β p₂ Λ u v z ∧
      steinWeissAuxT α β p₂ Λ u v z ≤ Ct * (1 + ‖z‖ ^ Λ))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ : ℝ} (hμ : μ < 0) :
    supNormS α β p₁ Λ u v e μ ≤
      (2 ^ Λ * p₁ * Ct ^ (p₁ + 1)) *
        (∫ y in badW α p₁ u e μ, (1 + ‖y‖ ^ Λ) ^ (1 - p₁) * ‖y‖ ^ ((1 - p₁) * α)) *
        supNormW α p₁ Λ u e μ := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁
  have := nullSingletonClass_volume_of_one_le hn
  obtain ⟨hsupW_nn, hsupW_bd⟩ := supNormW_props h hΛ hα₀ hCt_pos (fun z ↦ (hCt z).2) he hμ
  let Cs_c : ℝ := 2 ^ Λ * p₁ * Ct ^ (p₁ + 1)
  let IS : ℝ := ∫ y in badW α p₁ u e μ, (1 + ‖y‖ ^ Λ) ^ (1 - p₁) * ‖y‖ ^ ((1 - p₁) * α)
  have hWL_int := integrable_weight_left hn hp₁ hp₂ hαn hβn hcrit
  have hIS_nn : 0 ≤ IS :=
    setIntegral_nonneg (measurableSet_badW h hn hα₀ hp₁ hΛ he μ) fun y _ ↦ by positivity
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ badS α β p₁ Λ u v e μ
  · rw [Set.indicator_of_mem hx]
    refine (div_le_iff₀ (by positivity : 0 < 1 + ‖x‖ ^ Λ)).mpr ?_
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      movingGreenDiff Λ e μ x y *
        ((steinWeissAuxW α p₁ u y) ^ (-p₁) -
          (steinWeissAuxW α p₁ u (reflectMovingPlane e μ y)) ^ (-p₁))
    let G : EuclideanSpace ℝ (Fin n) → ℝ :=
      Set.indicator (badW α p₁ u e μ) fun y ↦
        Cs_c * (1 + ‖x‖ ^ Λ) * supNormW α p₁ Λ u e μ *
          ((1 + ‖y‖ ^ Λ) ^ (1 - p₁) * ‖y‖ ^ ((1 - p₁) * α))
    have hs_eq : steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) -
        steinWeissAuxS α β p₁ Λ u v x = ∫ y in movingHalfSpace e μ, F y := by
      have hneg := congrArg Neg.neg (h.steinWeissAuxS_sub_reflect he hp₁_pos μ x)
      rw [neg_sub, ← integral_neg] at hneg
      refine hneg.trans (setIntegral_congr_fun (measurableSet_movingHalfSpace e μ) fun y _ ↦ ?_)
      dsimp only [F]; ring
    have hF_int : IntegrableOn F (movingHalfSpace e μ \ {(2 * μ) • e}) volume := by
      have hInt := (h.integrableOn_movingGreenDiff_mul_steinWeissAuxW he hp₁_pos μ x).neg
      refine (hInt.mono_set Set.sdiff_subset).congr_fun (fun y _ ↦ ?_)
        ((measurableSet_movingHalfSpace e μ).diff (measurableSet_singleton _))
      dsimp only [Pi.neg_apply, F]; ring
    have hG_int : Integrable G volume :=
      (integrable_indicator_iff (measurableSet_badW h hn hα₀ hp₁ hΛ he μ)).mpr
        (hWL_int.const_mul _).integrableOn
    have hae_set :
        (movingHalfSpace e μ \ {(2 * μ) • e} : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
          movingHalfSpace e μ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) ((2 * μ) • e))]
        with y hy
      exact ⟨fun hy' ↦ hy'.1, fun hy' ↦ ⟨hy', hy⟩⟩
    have hmono_pt : ∀ y ∈ movingHalfSpace e μ \ {(2 * μ) • e}, F y ≤ G y := by
      intro y ⟨hy_mem, hy_ne_refl⟩
      have hy_ne := ne_zero_of_mem_halfSpace hμ hy_mem
      have hy_refl_ne := reflect_ne_zero_of_ne he μ hy_ne_refl
      have hG_diff_nn := movingGreenDiff_nonneg hΛ he hx.1 hy_mem
      have hwy_pos := h.steinWeissAuxW_pos_of_ne_zero hy_ne
      have hwym_pos := h.steinWeissAuxW_pos_of_ne_zero hy_refl_ne
      dsimp only [G]
      by_cases hy_bad : y ∈ badW α p₁ u e μ
      · rw [Set.indicator_of_mem hy_bad]
        have hw_lt := hy_bad.2
        have hG_le := movingGreenDiff_le_bound hΛ he hμ.le hx.1 y
        have hmvt := rpow_neg_sub_le hwy_pos hw_lt hp₁_pos
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        have hw_lo : (Ct⁻¹ * (1 + ‖y‖ ^ Λ)) * ‖y‖ ^ ((1 - 1 / p₁) * α) ≤
            steinWeissAuxW α p₁ u y := by
          rw [steinWeissAuxW_eq_rpow_mul_steinWeissAuxT α β p₁ p₂ Λ u v hy_ne,
            mul_comm (‖y‖ ^ ((1 - 1 / p₁) * α))]
          exact mul_le_mul_of_nonneg_right (hCt y).1 (Real.rpow_nonneg hy_pos.le _)
        have hwpow_le : (steinWeissAuxW α p₁ u y) ^ (-p₁ - 1) ≤
            Ct ^ (p₁ + 1) * (1 + ‖y‖ ^ Λ) ^ (-p₁ - 1) *
              ‖y‖ ^ ((-p₁ - 1) * ((1 - 1 / p₁) * α)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hw_lo (by linarith : -p₁ - 1 ≤ 0)
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hCt_pos.le, ← Real.rpow_neg hCt_pos.le,
            ← Real.rpow_mul hy_pos.le] at h1
          simpa [mul_assoc, neg_neg, show -(-p₁ - 1) = p₁ + 1 by ring, mul_comm] using h1
        have hexp_α : 0 ≤ (1 - 1 / p₁) * α :=
          mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp₁.le hp₁_pos.le)) hα₀
        have hy_refl_le := Real.rpow_le_rpow (norm_nonneg _)
          (norm_reflectMovingPlane_le he hμ.le hy_mem) hexp_α
        have hw_diff' : steinWeissAuxW α p₁ u (reflectMovingPlane e μ y) -
              steinWeissAuxW α p₁ u y ≤
            supNormW α p₁ Λ u e μ * (‖y‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖y‖ ^ Λ)) :=
          (hsupW_bd y hy_bad).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hy_refl_le (by positivity)) hsupW_nn)
        have hrpow_ny : ‖y‖ ^ ((-p₁ - 1) * ((1 - 1 / p₁) * α)) *
              ‖y‖ ^ ((1 - 1 / p₁) * α) = ‖y‖ ^ ((1 - p₁) * α) := by
          rw [← Real.rpow_add hy_pos]; congr 1; field_simp [hp₁_pos.ne']; ring
        have hstep1 : (steinWeissAuxW α p₁ u y) ^ (-p₁) -
              (steinWeissAuxW α p₁ u (reflectMovingPlane e μ y)) ^ (-p₁) ≤
            p₁ * Ct ^ (p₁ + 1) * supNormW α p₁ Λ u e μ *
              ((1 + ‖y‖ ^ Λ) ^ (-p₁ - 1) * (1 + ‖y‖ ^ Λ)) * ‖y‖ ^ ((1 - p₁) * α) := by
          calc
            _ ≤ p₁ * (steinWeissAuxW α p₁ u y) ^ (-p₁ - 1) *
                  (steinWeissAuxW α p₁ u (reflectMovingPlane e μ y) -
                    steinWeissAuxW α p₁ u y) := hmvt
            _ ≤ p₁ * (Ct ^ (p₁ + 1) * (1 + ‖y‖ ^ Λ) ^ (-p₁ - 1) *
                  ‖y‖ ^ ((-p₁ - 1) * ((1 - 1 / p₁) * α))) *
                  (supNormW α p₁ Λ u e μ * (‖y‖ ^ ((1 - 1 / p₁) * α) * (1 + ‖y‖ ^ Λ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hwpow_le hp₁_pos.le) hw_diff'
                (sub_nonneg.mpr hw_lt.le) (by positivity)
            _ = p₁ * Ct ^ (p₁ + 1) * supNormW α p₁ Λ u e μ *
                  ((1 + ‖y‖ ^ Λ) ^ (-p₁ - 1) * (1 + ‖y‖ ^ Λ)) *
                  (‖y‖ ^ ((-p₁ - 1) * ((1 - 1 / p₁) * α)) * ‖y‖ ^ ((1 - 1 / p₁) * α)) := by
              ring
            _ = _ := by rw [hrpow_ny]
        have hdiff_nn := sub_nonneg.mpr
          (Real.rpow_le_rpow_of_nonpos hwy_pos hw_lt.le (by linarith : -p₁ ≤ 0))
        calc
          F y ≤ (2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ)) * _ :=
            mul_le_mul hG_le hstep1 hdiff_nn (by positivity)
          _ = Cs_c * (1 + ‖x‖ ^ Λ) * supNormW α p₁ Λ u e μ *
              (((1 + ‖y‖ ^ Λ) * (1 + ‖y‖ ^ Λ) ^ (-p₁ - 1) * (1 + ‖y‖ ^ Λ)) *
                ‖y‖ ^ ((1 - p₁) * α)) := by dsimp only [Cs_c]; ring
          _ = _ := by rw [rpow_one_add_sandwich (norm_nonneg y)]
      · rw [Set.indicator_of_notMem hy_bad]
        have hw_ge :
            steinWeissAuxW α p₁ u (reflectMovingPlane e μ y) ≤ steinWeissAuxW α p₁ u y := by
          by_contra! hlt; exact hy_bad ⟨hy_mem, hlt⟩
        exact mul_nonpos_of_nonneg_of_nonpos hG_diff_nn (sub_nonpos.mpr
          (Real.rpow_le_rpow_of_nonpos hwym_pos hw_ge (by linarith : -p₁ ≤ 0)))
    have hG_nn : (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume] G := Eventually.of_forall fun y ↦ by
      dsimp only [G]
      by_cases hy : y ∈ badW α p₁ u e μ
      · rw [Set.indicator_of_mem hy]; positivity
      · rw [Set.indicator_of_notMem hy]
    calc
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) -
          steinWeissAuxS α β p₁ Λ u v x
          = ∫ y in movingHalfSpace e μ \ {(2 * μ) • e}, F y := by
            rw [hs_eq, setIntegral_congr_set hae_set]
      _ ≤ ∫ y in movingHalfSpace e μ \ {(2 * μ) • e}, G y :=
        setIntegral_mono_on hF_int hG_int.integrableOn
          ((measurableSet_movingHalfSpace e μ).diff (measurableSet_singleton _)) hmono_pt
      _ ≤ ∫ y, G y := setIntegral_le_integral hG_int hG_nn
      _ = (Cs_c * IS * supNormW α p₁ Λ u e μ) * (1 + ‖x‖ ^ Λ) := by
        dsimp only [G, IS]
        rw [integral_indicator (measurableSet_badW h hn hα₀ hp₁ hΛ he μ), integral_const_mul]
        ring
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (mul_nonneg (by positivity) hIS_nn) hsupW_nn

/-- Uniform weighted-$L^\infty$ small-volume contraction principle: there exists a constant
$C_0 > 0$ depending only on the solution and exponents such that whenever both reversed-inequality
sets have linearized weight integrals at most $(2 C_0)^{-1}$, we have $w(x_\mu) \le w(x)$ and
$s(x_\mu) \le s(x)$ on $\Sigma_\mu$. -/
theorem IsPositiveSteinWeissSolution.movingPlanes_contraction_empty {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n) :
    ∃ C₀ > 0, ∀ (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 → ∀ μ < 0,
      (∫ y in {y ∈ movingHalfSpace e μ |
          steinWeissAuxS α β p₁ Λ u v y <
            steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)},
        (1 + ‖y‖ ^ Λ) ^ (1 - p₂) * ‖y‖ ^ ((1 - p₂) * β)) ≤ (2 * C₀)⁻¹ →
      (∫ y in {y ∈ movingHalfSpace e μ |
          steinWeissAuxW α p₁ u y <
            steinWeissAuxW α p₁ u (reflectMovingPlane e μ y)},
        (1 + ‖y‖ ^ Λ) ^ (1 - p₁) * ‖y‖ ^ ((1 - p₁) * α)) ≤ (2 * C₀)⁻¹ →
      ∀ x ∈ movingHalfSpace e μ,
        steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
          steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
            steinWeissAuxS α β p₁ Λ u v x := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂_pos : 0 < p₂ := zero_lt_one.trans hp₂
  obtain ⟨Ct, hCt_pos, hCt⟩ := h.exists_steinWeissAuxT_bounds hn hp₂_pos hΛ
  obtain ⟨Cs, hCs_pos, hCs⟩ := h.exists_steinWeissAuxS_bounds hn hp₁_pos hΛ
  let C₀ : ℝ := max (2 ^ Λ * p₂ * Cs ^ (p₂ + 1)) (2 ^ Λ * p₁ * Ct ^ (p₁ + 1))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun e he μ hμ hIs hIw ↦ ?_⟩
  have hW_nn := (supNormW_props h hΛ hα₀ hCt_pos (fun z ↦ (hCt z).2) he hμ).1
  have hS_nn := (supNormS_props h hn hp₁ hΛ hCs_pos (fun z ↦ (hCs z).2) he hμ).1
  have hIs_nn : 0 ≤ ∫ y in badS α β p₁ Λ u v e μ,
      (1 + ‖y‖ ^ Λ) ^ (1 - p₂) * ‖y‖ ^ ((1 - p₂) * β) :=
    setIntegral_nonneg (measurableSet_badS h hn hΛ he μ) fun y _ ↦ by positivity
  have hIw_nn : 0 ≤ ∫ y in badW α p₁ u e μ,
      (1 + ‖y‖ ^ Λ) ^ (1 - p₁) * ‖y‖ ^ ((1 - p₁) * α) :=
    setIntegral_nonneg (measurableSet_badW h hn hα₀ hp₁ hΛ he μ) fun y _ ↦ by positivity
  have hcancel : C₀ * (2 * C₀)⁻¹ = 2⁻¹ := by field_simp [hC₀_pos.ne']
  have hW_contr : supNormW α p₁ Λ u e μ ≤ 2⁻¹ * supNormS α β p₁ Λ u v e μ := by
    have h1 := supNormW_le h hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit hCs_pos hCs he hμ
    have h3 := mul_le_mul (le_max_left (2 ^ Λ * p₂ * Cs ^ (p₂ + 1)) _) hIs hIs_nn hC₀_pos.le
    rw [hcancel] at h3
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hS_nn)
  have hS_contr : supNormS α β p₁ Λ u v e μ ≤ 2⁻¹ * supNormW α p₁ Λ u e μ := by
    have h1 := supNormS_le h hn hΛ hp₁ hp₂ hα₀ hαn hβn hcrit hCt_pos hCt he hμ
    have h3 := mul_le_mul (le_max_right _ (2 ^ Λ * p₁ * Ct ^ (p₁ + 1))) hIw hIw_nn hC₀_pos.le
    rw [hcancel] at h3
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hW_nn)
  have hW0 : supNormW α p₁ Λ u e μ = 0 := by linarith
  have hS0 : supNormS α β p₁ Λ u v e μ = 0 := by linarith
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hx_bad : x ∈ badW α p₁ u e μ := ⟨hx, hlt⟩
    obtain ⟨hrpow_pos, _⟩ := w_eq_rpow_t_of_mem_badW h hα₀ hμ hx_bad
    have hbd := (supNormW_props h hΛ hα₀ hCt_pos (fun z ↦ (hCt z).2) he hμ).2 x hx_bad
    rw [hW0, zero_mul] at hbd
    linarith
  · by_contra! hlt
    have hx_bad : x ∈ badS α β p₁ Λ u v e μ := ⟨hx, hlt⟩
    have hbd := (supNormS_props h hn hp₁ hΛ hCs_pos (fun z ↦ (hCs z).2) he hμ).2 x hx_bad
    rw [hS0, zero_mul] at hbd
    linarith

end Contraction

/-! ### Step 1: Starting the moving planes near $-\infty$ -/

section Step1

private lemma tendsto_setIntegral_compl_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume) :
    Tendsto (fun R : ℝ ↦ ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, f y)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ ∫ y,
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator f y)
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      (Eventually.of_forall fun R ↦ hf.aestronglyMeasurable.indicator
        isOpen_ball.measurableSet.compl) ?_ hf.norm ?_
    · refine Eventually.of_forall fun R ↦ Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
    · refine Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖y‖] with R hR
      have hy : y ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
        simpa [Metric.mem_ball, dist_zero_right] using hR
      rw [Set.indicator_of_notMem hy]
  simpa only [integral_indicator isOpen_ball.measurableSet.compl, integral_zero] using hlim

/-- Step 1 of the method of moving planes: for every unit direction $e$, there exists $N < 0$
such that $w(x_\mu) \le w(x)$ and $s(x_\mu) \le s(x)$ on $\Sigma_\mu$ for all $\mu \le N$. -/
theorem IsPositiveSteinWeissSolution.movingPlanes_start {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ N < 0, ∀ μ ≤ N, ∀ x ∈ movingHalfSpace e μ,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
          steinWeissAuxS α β p₁ Λ u v x := by
  obtain ⟨C₀, hC₀, hcontr⟩ :=
    h.movingPlanes_contraction_empty hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit
  have hWL := integrable_weight_left hn hp₁ hp₂ hαn hβn hcrit
  have hWR := integrable_weight_right hn hp₁ hp₂ hαn hβn hcrit
  have hη : 0 < (2 * C₀)⁻¹ := by positivity
  obtain ⟨R, hR1, hRL, hRR⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (((tendsto_setIntegral_compl_ball hWL).eventually (gt_mem_nhds hη)).and
     ((tendsto_setIntegral_compl_ball hWR).eventually (gt_mem_nhds hη)))).exists
  refine ⟨-R, by linarith, fun μ hμ ↦ ?_⟩
  have hsub_half : movingHalfSpace e μ ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
    intro y hy
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    have hinner : inner ℝ y e ≤ -R := (mem_movingHalfSpace_iff.mp hy).trans hμ
    have habs := abs_real_inner_le_norm y e
    rw [he, mul_one] at habs
    linarith [neg_le_abs (inner ℝ y e)]
  exact hcontr e he μ (by linarith)
    ((setIntegral_mono_set hWR.integrableOn (Eventually.of_forall fun y ↦ by positivity)
      ((Set.sep_subset _ _).trans hsub_half).eventuallySubset).trans hRR.le)
    ((setIntegral_mono_set hWL.integrableOn (Eventually.of_forall fun y ↦ by positivity)
      ((Set.sep_subset _ _).trans hsub_half).eventuallySubset).trans hRL.le)

end Step1

/-! ### Step 2: Pushing the moving plane to $\mu_0 \le 0$ -/

section Step2

private def feasibleThreshold {n : ℕ} (α β p₁ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) (e : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {m : ℝ | m ≤ 0 ∧ ∀ μ < m, ∀ x ∈ movingHalfSpace e μ,
    steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
        steinWeissAuxS α β p₁ Λ u v x}

private lemma setIntegral_pos_of_ball {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : IntegrableOn f S volume)
    (z x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ S)
    (hf_nn : ∀ y ∈ S \ {z}, 0 ≤ f y)
    (hf_pos : ∀ y ∈ Metric.ball x₀ r \ {z}, 0 < f y) :
    0 < ∫ y in S, f y := by
  have := nullSingletonClass_volume_of_one_le hn
  have hnn : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem hS,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := volume) z))]
      with y hyS hyz
    exact hf_nn y ⟨hyS, hyz⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hf_int]
  have hpos_diff : 0 < volume (Metric.ball x₀ r \ {z}) := by
    by_contra! h0
    have hunion : Metric.ball x₀ r ⊆ (Metric.ball x₀ r \ {z}) ∪ {z} := fun y hy ↦ by
      by_cases hyz : y = z
      · exact Or.inr hyz
      · exact Or.inl ⟨hy, hyz⟩
    have h1 : volume (Metric.ball x₀ r) ≤ volume (Metric.ball x₀ r \ {z}) +
        volume ({z} : Set (EuclideanSpace ℝ (Fin n))) :=
      (measure_mono hunion).trans (measure_union_le _ _)
    rw [nonpos_iff_eq_zero.mp h0, measure_singleton, add_zero] at h1
    exact (Metric.measure_ball_pos volume x₀ hr).ne' (nonpos_iff_eq_zero.mp h1)
  exact lt_of_lt_of_le hpos_diff
    (measure_mono fun y hy ↦ ⟨(hf_pos y hy).ne', hB_sub hy.1⟩)

private lemma continuous_inner_right {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ y e) :=
  continuous_id.inner continuous_const

private lemma measurableSet_slab {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (R μ₀ δ : ℝ) :
    MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
      {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ}) :=
  measurableSet_ball.inter
    ((isOpen_lt continuous_const (continuous_inner_right e)).measurableSet.inter
      (isClosed_le (continuous_inner_right e) continuous_const).measurableSet)

private lemma movingPlanes_at_sup {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hα₀ : 0 ≤ α)
    {e : EuclideanSpace ℝ (Fin n)} (hstart : ∃ N < 0, ∀ μ ≤ N, ∀ x ∈ movingHalfSpace e μ,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
          steinWeissAuxS α β p₁ Λ u v x) :
    let μ₀ := sSup (feasibleThreshold α β p₁ Λ u v e)
    μ₀ ≤ 0 ∧ ∀ μ ≤ μ₀, ∀ x ∈ movingHalfSpace e μ,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
          steinWeissAuxS α β p₁ Λ u v x := by
  let S := feasibleThreshold α β p₁ Λ u v e
  obtain ⟨N, hN_neg, hN⟩ := hstart
  have hS_ne : S.Nonempty := ⟨N, hN_neg.le, fun μ hμ ↦ hN μ hμ.le⟩
  have hS_bdd : BddAbove S := ⟨0, fun m hm ↦ hm.1⟩
  let μ₀ := sSup S
  refine ⟨csSup_le hS_ne fun m hm ↦ hm.1, fun μ hμ x hx ↦ ?_⟩
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · rcases (mem_movingHalfSpace_iff.mp hx).eq_or_lt with hxeq | hxlt
    · rw [reflectMovingPlane_of_mem_movingPlane (mem_movingPlane_iff.mpr hxeq)]
      exact ⟨le_rfl, le_rfl⟩
    · have hcont : Continuous (fun m : ℝ ↦ reflectMovingPlane e m x) := by
        simp only [reflectMovingPlane_def]
        exact continuous_const.sub ((continuous_const.mul (continuous_const.sub continuous_id)).smul
          continuous_const)
      have hw_t := ((h.continuous_steinWeissAuxW hn hα₀ hp₁ hΛ).comp
        hcont).continuousAt (x := μ₀).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio μ₀))
      have hs_t := ((h.continuous_steinWeissAuxS hn hΛ).comp
        hcont).continuousAt (x := μ₀).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio μ₀))
      have hev : ∀ᶠ m in 𝓝[<] μ₀,
          steinWeissAuxW α p₁ u (reflectMovingPlane e m x) ≤ steinWeissAuxW α p₁ u x ∧
            steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e m x) ≤
              steinWeissAuxS α β p₁ Λ u v x := by
        filter_upwards [Ioo_mem_nhdsLT hxlt] with m ⟨hm_gt, hm_lt⟩
        obtain ⟨k, hkS, hmk⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hm_lt
        exact hkS.2 m hmk x (mem_movingHalfSpace_iff.mpr hm_gt.le)
      exact ⟨le_of_tendsto hw_t (hev.mono fun _ hm ↦ hm.1),
        le_of_tendsto hs_t (hev.mono fun _ hm ↦ hm.2)⟩
  · obtain ⟨m, hmS, hmm⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hμ_lt
    exact hmS.2 μ hmm x hx

private lemma strict_of_exists_s {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hα₀ : 0 ≤ α) (hβ₀ : 0 ≤ β)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ} (hμ₀ : μ₀ < 0)
    (hle : ∀ x ∈ movingHalfSpace e μ₀,
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x) ≤ steinWeissAuxS α β p₁ Λ u v x)
    (hex : ∃ x₀ ∈ movingHalfSpace e μ₀,
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x₀) < steinWeissAuxS α β p₁ Λ u v x₀) :
    ∀ x, inner ℝ x e < μ₀ →
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x) < steinWeissAuxW α p₁ u x := by
  obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ := hex
  have hx₀_strict : inner ℝ x₀ e < μ₀ :=
    lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hx₀_mem) fun heq ↦ by
      rw [reflectMovingPlane_of_mem_movingPlane (mem_movingPlane_iff.mpr heq)] at hx₀_lt
      exact lt_irrefl _ hx₀_lt
  have hs := h.continuous_steinWeissAuxS hn hΛ
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | inner ℝ y e < μ₀ ∧
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ y) <
        steinWeissAuxS α β p₁ Λ u v y} :=
    (isOpen_lt (continuous_inner_right e) continuous_const).inter
      (isOpen_lt (hs.comp (continuous_reflectMovingPlane e he μ₀)) hs)
  obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀_strict, hx₀_lt⟩
  intro x hx
  have ht_pos : 0 < steinWeissAuxT α β p₂ Λ u v x -
      steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ₀ x) := by
    rw [h.steinWeissAuxT_sub_reflect he hβ₀ hp₂ μ₀ x]
    refine setIntegral_pos_of_ball hn (measurableSet_movingHalfSpace e μ₀)
      (h.integrableOn_movingGreenDiff_mul_steinWeissAuxS he hβ₀ hp₂ μ₀ x)
      ((2 * μ₀) • e) x₀ hr (fun y hy ↦ mem_movingHalfSpace_iff.mpr (hB_sub hy).1.le) ?_ ?_
    · intro y ⟨hy_mem, hy_ne_refl⟩
      have hy_refl_ne := reflect_ne_zero_of_ne he μ₀ hy_ne_refl
      have hG := movingGreenDiff_nonneg hΛ he (mem_movingHalfSpace_iff.mpr hx.le) hy_mem
      have hs_rpow := Real.rpow_le_rpow_of_nonpos
        (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ _) (hle y hy_mem)
        (by linarith : -p₂ ≤ 0)
      have hy_rpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy_refl_ne)
        (norm_reflectMovingPlane_le he hμ₀.le hy_mem)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp₂.le) hβ₀)
      exact mul_nonneg hG (sub_nonneg.mpr (mul_le_mul hs_rpow hy_rpow
        (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg
          (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ (reflectMovingPlane e μ₀ y)).le
          (-p₂))))
    · intro y ⟨hyB, hy_ne_refl⟩
      have ⟨hy_strict, hsy_lt⟩ := hB_sub hyB
      have hy_refl_ne := reflect_ne_zero_of_ne he μ₀ hy_ne_refl
      have hG := movingGreenDiff_pos hΛ he hx hy_strict
      have hs_rpow := Real.rpow_lt_rpow_of_neg
        (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ _) hsy_lt (by linarith : -p₂ < 0)
      have hy_rpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy_refl_ne)
        (norm_reflectMovingPlane_le he hμ₀.le (mem_movingHalfSpace_iff.mpr hy_strict.le))
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp₂.le) hβ₀)
      have h1 := mul_le_mul_of_nonneg_left hy_rpow
        (Real.rpow_nonneg (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ y).le (-p₂))
      have h2 := mul_lt_mul_of_pos_right hs_rpow
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy_refl_ne) ((1 - p₂) * β))
      exact mul_pos hG (by linarith)
  have hx_ne := ne_zero_of_mem_halfSpace hμ₀ (mem_movingHalfSpace_iff.mpr hx.le)
  rcases hα₀.eq_or_lt with rfl | hαpos
  · rw [steinWeissAuxW_zero_left, steinWeissAuxW_zero_left, h.eq_left _, h.eq_left _,
      Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
    rw [h.steinWeissAuxT_eq _, h.steinWeissAuxT_eq _] at ht_pos
    linarith
  · by_cases hxm : reflectMovingPlane e μ₀ x = 0
    · rw [hxm, h.steinWeissAuxW_zero hαpos]; exact h.steinWeissAuxW_pos_of_ne_zero hx_ne
    · rw [steinWeissAuxW_eq_rpow_mul_steinWeissAuxT α β p₁ p₂ Λ u v hxm,
        steinWeissAuxW_eq_rpow_mul_steinWeissAuxT α β p₁ p₂ Λ u v hx_ne]
      have hrpow_le := Real.rpow_le_rpow (norm_nonneg _)
        (norm_reflectMovingPlane_le he hμ₀.le (mem_movingHalfSpace_iff.mpr hx.le))
        (mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp₁.le (zero_lt_one.trans hp₁).le)) hαpos.le)
      exact mul_lt_mul' hrpow_le (by linarith)
        (h.steinWeissAuxT_pos hn (zero_lt_one.trans hp₂) hΛ _).le
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx_ne) _)

private lemma strict_of_exists_w {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hα₀ : 0 ≤ α)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ₀ : ℝ}
    (hle : ∀ x ∈ movingHalfSpace e μ₀,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x) ≤ steinWeissAuxW α p₁ u x)
    (hex : ∃ x₀ ∈ movingHalfSpace e μ₀,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x₀) < steinWeissAuxW α p₁ u x₀) :
    ∀ x, inner ℝ x e < μ₀ →
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x) < steinWeissAuxS α β p₁ Λ u v x := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁
  obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ := hex
  have hx₀_strict : inner ℝ x₀ e < μ₀ :=
    lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hx₀_mem) fun heq ↦ by
      rw [reflectMovingPlane_of_mem_movingPlane (mem_movingPlane_iff.mpr heq)] at hx₀_lt
      exact lt_irrefl _ hx₀_lt
  have hw := h.continuous_steinWeissAuxW hn hα₀ hp₁ hΛ
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | inner ℝ y e < μ₀ ∧
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ y) < steinWeissAuxW α p₁ u y} :=
    (isOpen_lt (continuous_inner_right e) continuous_const).inter
      (isOpen_lt (hw.comp (continuous_reflectMovingPlane e he μ₀)) hw)
  obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀_strict, hx₀_lt⟩
  intro x hx
  have hs_pos : 0 < steinWeissAuxS α β p₁ Λ u v x -
      steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x) := by
    rw [h.steinWeissAuxS_sub_reflect he hp₁_pos μ₀ x]
    refine setIntegral_pos_of_ball hn (measurableSet_movingHalfSpace e μ₀)
      (h.integrableOn_movingGreenDiff_mul_steinWeissAuxW he hp₁_pos μ₀ x)
      ((2 * μ₀) • e) x₀ hr (fun y hy ↦ mem_movingHalfSpace_iff.mpr (hB_sub hy).1.le) ?_ ?_
    · intro y ⟨hy_mem, hy_ne_refl⟩
      have hy_refl_ne := reflect_ne_zero_of_ne he μ₀ hy_ne_refl
      have hG := movingGreenDiff_nonneg hΛ he (mem_movingHalfSpace_iff.mpr hx.le) hy_mem
      have hw_rpow := Real.rpow_le_rpow_of_nonpos
        (h.steinWeissAuxW_pos_of_ne_zero hy_refl_ne) (hle y hy_mem) (by linarith : -p₁ ≤ 0)
      exact mul_nonneg hG (sub_nonneg.mpr hw_rpow)
    · intro y ⟨hyB, hy_ne_refl⟩
      have ⟨hy_strict, hwy_lt⟩ := hB_sub hyB
      have hy_refl_ne := reflect_ne_zero_of_ne he μ₀ hy_ne_refl
      have hG := movingGreenDiff_pos hΛ he hx hy_strict
      have hw_rpow := Real.rpow_lt_rpow_of_neg
        (h.steinWeissAuxW_pos_of_ne_zero hy_refl_ne) hwy_lt (by linarith : -p₁ < 0)
      exact mul_pos hG (sub_pos.mpr hw_rpow)
  linarith

private lemma tendsto_setIntegral_slab {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (R μ₀ : ℝ) :
    Tendsto (fun δ : ℝ ↦ ∫ y in Metric.ball 0 R ∩
        {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ}, f y) (𝓝[>] 0) (𝓝 0) := by
  let S : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun δ ↦
    Metric.ball 0 R ∩ {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ}
  have hlim : Tendsto (fun δ : ℝ ↦ ∫ y, (S δ).indicator f y)
      (𝓝[>] 0) (𝓝 (∫ y : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      (Eventually.of_forall fun δ ↦ hf.aestronglyMeasurable.indicator (measurableSet_slab e R μ₀ δ))
      ?_ hf.norm ?_
    · refine Eventually.of_forall fun δ ↦ Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ S δ
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
    · filter_upwards [compl_mem_ae_iff.mpr (volume_movingPlane_eq_zero he μ₀)] with y hy
      have hy_ne : inner ℝ y e ≠ μ₀ := by simpa [mem_movingPlane_iff] using hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hy_ne))] with δ ⟨_, hδ⟩
      have hy_not : y ∉ S δ := fun hyS ↦ by
        have habs : |inner ℝ y e - μ₀| ≤ δ :=
          abs_le.mpr ⟨by linarith [hyS.2.1], by linarith [hyS.2.2]⟩
        linarith
      rw [Set.indicator_of_notMem hy_not]
  simpa only [S, integral_indicator (measurableSet_slab e R μ₀ _), integral_zero] using hlim

private lemma setIntegral_compl_union_slab_le {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : Integrable W volume) (hW_nn : ∀ y, 0 ≤ W y) (e : EuclideanSpace ℝ (Fin n))
    {R μ₀ δ C₀ : ℝ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_sub : B ⊆ (Metric.ball 0 R)ᶜ ∪
      (Metric.ball 0 R ∩ {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ}))
    (hRL : ∫ y in (Metric.ball 0 R)ᶜ, W y < (4 * C₀)⁻¹)
    (hδL : ∫ y in Metric.ball 0 R ∩ {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ},
      W y < (4 * C₀)⁻¹) :
    ∫ y in B, W y ≤ (2 * C₀)⁻¹ := by
  let slab := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
    {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ}
  have hS1 : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ :=
    isOpen_ball.measurableSet.compl
  have hS2 : MeasurableSet slab := measurableSet_slab e R μ₀ δ
  have h1 := setIntegral_mono_set hW.integrableOn (Eventually.of_forall hW_nn)
    hB_sub.eventuallySubset
  have h2 : ∫ y in (Metric.ball 0 R)ᶜ ∪ slab, W y ≤
      (∫ y in (Metric.ball 0 R)ᶜ, W y) + ∫ y in slab, W y := by
    rw [← integral_indicator (hS1.union hS2), ← integral_indicator hS1,
      ← integral_indicator hS2, ← integral_add (hW.indicator hS1) (hW.indicator hS2)]
    refine integral_mono (hW.indicator (hS1.union hS2))
      ((hW.indicator hS1).add (hW.indicator hS2)) fun y ↦ ?_
    by_cases hy1 : y ∈ (Metric.ball 0 R)ᶜ <;> by_cases hy2 : y ∈ slab <;>
      simp [Set.indicator, hy1, hy2, hW_nn y]
  have hη2 : (4 * C₀)⁻¹ + (4 * C₀)⁻¹ = (2 * C₀)⁻¹ := by ring
  linarith

/-- Step 2 of the method of moving planes: for every unit direction $e$, the supremum $\mu_0 \le 0$
of admissible plane thresholds satisfies the moving-plane inequality for all $\mu \le \mu_0$, and if
$\mu_0 < 0$ then plane symmetry $w(x_{\mu_0}) = w(x)$ and $s(x_{\mu_0}) = s(x)$ holds on
$\Sigma_{\mu_0}$. -/
theorem IsPositiveSteinWeissSolution.movingPlanes_push_to_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ μ₀ ≤ 0,
      (∀ μ ≤ μ₀, ∀ x ∈ movingHalfSpace e μ,
        steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
          steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
            steinWeissAuxS α β p₁ Λ u v x) ∧
      (μ₀ < 0 → ∀ x ∈ movingHalfSpace e μ₀,
        steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x) = steinWeissAuxW α p₁ u x ∧
          steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x) =
            steinWeissAuxS α β p₁ Λ u v x) := by
  have hstart := h.movingPlanes_start hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit he
  obtain ⟨N, hN_neg, hN⟩ := hstart
  let S := feasibleThreshold α β p₁ Λ u v e
  have hS_ne : S.Nonempty := ⟨N, hN_neg.le, fun μ hμ ↦ hN μ hμ.le⟩
  have hS_bdd : BddAbove S := ⟨0, fun m hm ↦ hm.1⟩
  let μ₀ := sSup S
  obtain ⟨hμ₀_le, hle⟩ := movingPlanes_at_sup h hn hΛ hp₁ hα₀ ⟨N, hN_neg, hN⟩
  refine ⟨μ₀, hμ₀_le, hle, fun hμ₀_lt ↦ ?_⟩
  by_contra! hnot_symm
  obtain ⟨x₀, hx₀_mem, hne_ws⟩ := hnot_symm
  have hstrict : ∀ x, inner ℝ x e < μ₀ →
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x) < steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x) <
          steinWeissAuxS α β p₁ Λ u v x := by
    have hx₀_le := hle μ₀ le_rfl x₀ hx₀_mem
    have hcases : (steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x₀) < steinWeissAuxW α p₁ u x₀) ∨
        (steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x₀) <
          steinWeissAuxS α β p₁ Λ u v x₀) := by
      by_contra! hge
      exact hne_ws (le_antisymm hx₀_le.1 hge.1) (le_antisymm hx₀_le.2 hge.2)
    let z₀ : EuclideanSpace ℝ (Fin n) := (3 * μ₀) • e
    have hz₀_inner : inner ℝ z₀ e < μ₀ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]; linarith
    rcases hcases with hw_lt | hs_lt
    · have hs_all := strict_of_exists_w h hn hΛ hp₁ hα₀ he
        (fun y hy ↦ (hle μ₀ le_rfl y hy).1) ⟨x₀, hx₀_mem, hw_lt⟩
      have hw_all := strict_of_exists_s h hn hΛ hp₁ hp₂ hα₀ hβ₀ he hμ₀_lt
        (fun y hy ↦ (hle μ₀ le_rfl y hy).2)
        ⟨z₀, mem_movingHalfSpace_iff.mpr hz₀_inner.le, hs_all z₀ hz₀_inner⟩
      exact fun x hx ↦ ⟨hw_all x hx, hs_all x hx⟩
    · have hw_all := strict_of_exists_s h hn hΛ hp₁ hp₂ hα₀ hβ₀ he hμ₀_lt
        (fun y hy ↦ (hle μ₀ le_rfl y hy).2) ⟨x₀, hx₀_mem, hs_lt⟩
      have hs_all := strict_of_exists_w h hn hΛ hp₁ hα₀ he
        (fun y hy ↦ (hle μ₀ le_rfl y hy).1)
        ⟨z₀, mem_movingHalfSpace_iff.mpr hz₀_inner.le, hw_all z₀ hz₀_inner⟩
      exact fun x hx ↦ ⟨hw_all x hx, hs_all x hx⟩
  obtain ⟨C₀, hC₀, hcontr⟩ :=
    h.movingPlanes_contraction_empty hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit
  have hWL := integrable_weight_left hn hp₁ hp₂ hαn hβn hcrit
  have hWR := integrable_weight_right hn hp₁ hp₂ hαn hβn hcrit
  have hη : 0 < (4 * C₀)⁻¹ := by positivity
  obtain ⟨R, _, hRL, hRR⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (((tendsto_setIntegral_compl_ball hWL).eventually (gt_mem_nhds hη)).and
     ((tendsto_setIntegral_compl_ball hWR).eventually (gt_mem_nhds hη)))).exists
  obtain ⟨δ, hδ_pos, hδ_lt, hδL, hδR⟩ := (eventually_mem_nhdsWithin.and
    ((Filter.Eventually.mono (Ioo_mem_nhdsGT (neg_pos.mpr hμ₀_lt)) fun _ hd ↦ hd.2).and
     (((tendsto_setIntegral_slab hWL he R μ₀).eventually (gt_mem_nhds hη)).and
      ((tendsto_setIntegral_slab hWR he R μ₀).eventually (gt_mem_nhds hη))))).exists
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R ∩ {y | inner ℝ y e ≤ μ₀ - δ}
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le (continuous_inner_right e) continuous_const)
  have hcompact_eps : ∃ ε > 0, ε ≤ δ / 2 ∧ ∀ μ ∈ Set.Icc μ₀ (μ₀ + ε), ∀ x ∈ K,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
          steinWeissAuxS α β p₁ Λ u v x := by
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine ⟨δ / 2, half_pos hδ_pos, le_rfl, fun _ _ x hx ↦ ?_⟩
      rw [hK_emp] at hx; exact False.elim hx
    · have hw := h.continuous_steinWeissAuxW hn hα₀ hp₁ hΛ
      have hs := h.continuous_steinWeissAuxS hn hΛ
      have hrefl0 := continuous_reflectMovingPlane e he μ₀
      let φw : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ steinWeissAuxW α p₁ u x - steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x)
      let φs : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ steinWeissAuxS α β p₁ Λ u v x -
          steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x)
      obtain ⟨xw, hxwK, hxw_min⟩ :=
        hK_comp.exists_isMinOn hK_ne (hw.sub (hw.comp hrefl0)).continuousOn
      obtain ⟨xs, hxsK, hxs_min⟩ :=
        hK_comp.exists_isMinOn hK_ne (hs.sub (hs.comp hrefl0)).continuousOn
      have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ_pos
      let m : ℝ := min (φw xw) (φs xs)
      have hm : 0 < m := lt_min
        (sub_pos.mpr (hstrict xw (lt_of_le_of_lt hxwK.2 (by linarith))).1)
        (sub_pos.mpr (hstrict xs (lt_of_le_of_lt hxsK.2 (by linarith))).2)
      have hrefl_prod : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          reflectMovingPlane e p.2 p.1) := by
        simp only [reflectMovingPlane_def]
        exact continuous_fst.sub ((continuous_const.mul
          ((continuous_fst.inner continuous_const).sub continuous_snd)).smul continuous_const)
      obtain ⟨rw, hrw, hrw_bd⟩ := Metric.uniformContinuousOn_iff.mp
        ((hK_comp.prod
          (isCompact_Icc (a := μ₀) (b := μ₀ + δ / 2))).uniformContinuousOn_of_continuous
          (hw.comp hrefl_prod).continuousOn) (m / 2) (half_pos hm)
      obtain ⟨rs, hrs, hrs_bd⟩ := Metric.uniformContinuousOn_iff.mp
        ((hK_comp.prod
          (isCompact_Icc (a := μ₀) (b := μ₀ + δ / 2))).uniformContinuousOn_of_continuous
          (hs.comp hrefl_prod).continuousOn) (m / 2) (half_pos hm)
      let ε : ℝ := min (δ / 2) (min (rw / 2) (rs / 2))
      refine ⟨ε, lt_min (half_pos hδ0) (lt_min (half_pos hrw) (half_pos hrs)),
        min_le_left _ _, fun μ hμ x hxK ↦ ?_⟩
      obtain ⟨hμ_ge, hμ_le⟩ := Set.mem_Icc.mp hμ
      have hp1 : (x, μ) ∈ K ×ˢ Set.Icc μ₀ (μ₀ + δ / 2) := ⟨hxK, hμ_ge,
        hμ_le.trans (by linarith [min_le_left (δ / 2) (min (rw / 2) (rs / 2))])⟩
      have hp0 : (x, μ₀) ∈ K ×ˢ Set.Icc μ₀ (μ₀ + δ / 2) := ⟨hxK, le_rfl, by simp; linarith⟩
      have hdist_eq : dist (x, μ) (x, μ₀) = μ - μ₀ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hμ_ge),
          max_eq_right (sub_nonneg.mpr hμ_ge)]
      have hdw := hrw_bd (x, μ) hp1 (x, μ₀) hp0
        (by rw [hdist_eq]
            linarith [hμ_ge, hμ_le,
              (min_le_right (δ / 2) (min (rw / 2) (rs / 2))).trans (min_le_left _ _)])
      have hds := hrs_bd (x, μ) hp1 (x, μ₀) hp0
        (by rw [hdist_eq]
            linarith [hμ_ge, hμ_le,
              (min_le_right (δ / 2) (min (rw / 2) (rs / 2))).trans (min_le_right _ _)])
      rw [Real.dist_eq] at hdw hds
      dsimp only [Function.comp_def] at hdw hds
      have hmw_x :
          m ≤ steinWeissAuxW α p₁ u x - steinWeissAuxW α p₁ u (reflectMovingPlane e μ₀ x) :=
        (min_le_left _ _).trans (hxw_min hxK)
      have hms_x : m ≤ steinWeissAuxS α β p₁ Λ u v x -
          steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ x) :=
        (min_le_right _ _).trans (hxs_min hxK)
      exact ⟨by linarith [(abs_lt.mp hdw).2], by linarith [(abs_lt.mp hds).2]⟩
  obtain ⟨ε, hε, hε_le, hK_ineq⟩ := hcompact_eps
  have hadvance : ∀ μ ∈ Set.Icc μ₀ (μ₀ + ε), ∀ x ∈ movingHalfSpace e μ,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
          steinWeissAuxS α β p₁ Λ u v x := by
    intro μ hμ
    have hsub_union : ∀ B : Set (EuclideanSpace ℝ (Fin n)), B ⊆ movingHalfSpace e μ →
        (∀ x ∈ K, x ∉ B) → B ⊆ (Metric.ball 0 R)ᶜ ∪
          (Metric.ball 0 R ∩ {y | μ₀ - δ < inner ℝ y e ∧ inner ℝ y e ≤ μ₀ + δ}) := by
      intro B hB_half hB_notK y hyB
      by_cases hyR : y ∈ Metric.ball 0 R
      · right
        refine ⟨hyR, ?_, by linarith [mem_movingHalfSpace_iff.mp (hB_half hyB), hμ.2]⟩
        by_contra! hle_δ
        exact hB_notK y ⟨Metric.ball_subset_closedBall hyR, hle_δ⟩ hyB
      · exact Or.inl hyR
    exact hcontr e he μ (by linarith [hμ.2])
      (setIntegral_compl_union_slab_le hWR (fun y ↦ by positivity) e
        (hsub_union _ (Set.sep_subset _ _) fun x hxK hxb ↦ by
          linarith [(hK_ineq μ hμ x hxK).2, hxb.2]) hRR hδR)
      (setIntegral_compl_union_slab_le hWL (fun y ↦ by positivity) e
        (hsub_union _ (Set.sep_subset _ _) fun x hxK hxb ↦ by
          linarith [(hK_ineq μ hμ x hxK).1, hxb.2]) hRL hδL)
  have hmemS : μ₀ + ε / 2 ∈ S := ⟨by linarith, fun μ hμ ↦ by
    rcases lt_or_ge μ μ₀ with hlt | hge
    · exact hle μ hlt.le
    · exact hadvance μ ⟨hge, by linarith⟩⟩
  linarith [le_csSup hS_bdd hmemS]

end Step2

/-! ### Step 3 and Step 4: Symmetry at zero, radial symmetry, and monotonicity -/

section Step3And4

/-- Step 3 of the method of moving planes: under $0 < \alpha + \beta$, the maximal threshold
cannot be strictly negative, so $w(x_\mu) \le w(x)$ and $s(x_\mu) \le s(x)$ on $\Sigma_\mu$ for
all $\mu \le 0$ and every unit direction $e$. -/
theorem IsPositiveSteinWeissSolution.movingPlanes_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hαβ : 0 < α + β) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∀ μ ≤ 0, ∀ x ∈ movingHalfSpace e μ,
      steinWeissAuxW α p₁ u (reflectMovingPlane e μ x) ≤ steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) ≤
          steinWeissAuxS α β p₁ Λ u v x := by
  have := nullSingletonClass_volume_of_one_le hn
  obtain ⟨μ₀, hμ₀_le, hle, hsymm⟩ :=
    h.movingPlanes_push_to_zero hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit he
  rcases hμ₀_le.eq_or_lt with rfl | hμ₀_lt
  · exact hle
  · exfalso
    have heq := hsymm hμ₀_lt
    let x : EuclideanSpace ℝ (Fin n) := (3 * μ₀) • e
    have hx_inner : inner ℝ x e = 3 * μ₀ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hx_strict : inner ℝ x e < μ₀ := by linarith
    have hx_mem : x ∈ movingHalfSpace e μ₀ := mem_movingHalfSpace_iff.mpr hx_strict.le
    have hxm_eq : reflectMovingPlane e μ₀ x = (-μ₀) • e := by
      rw [reflectMovingPlane_def, hx_inner]; dsimp only [x]; rw [← sub_smul]; congr 1; ring
    have hx_norm : ‖x‖ = -3 * μ₀ := by
      dsimp only [x]; rw [norm_smul, Real.norm_of_nonpos (by linarith), he, mul_one]; ring
    have hxm_norm : ‖reflectMovingPlane e μ₀ x‖ = -μ₀ := by
      rw [hxm_eq, norm_smul, Real.norm_of_nonneg (neg_pos.mpr hμ₀_lt).le, he, mul_one]
    have hx_ne : x ≠ 0 := ne_zero_of_mem_halfSpace hμ₀_lt hx_mem
    have hxm_ne : reflectMovingPlane e μ₀ x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hxm_norm; linarith
    have hteq := h.steinWeissAuxT_sub_reflect he hβ₀ hp₂ μ₀ x
    have hLHS_le : steinWeissAuxT α β p₂ Λ u v x -
        steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ₀ x) ≤ 0 := by
      rw [steinWeissAuxT_eq_rpow_mul_steinWeissAuxW α β p₁ p₂ Λ u v hx_ne,
        steinWeissAuxT_eq_rpow_mul_steinWeissAuxW α β p₁ p₂ Λ u v hxm_ne, (heq x hx_mem).1]
      have hpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxm_ne)
        (show ‖reflectMovingPlane e μ₀ x‖ ≤ ‖x‖ by rw [hx_norm, hxm_norm]; linarith)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (div_le_one_of_le₀ hp₁.le
          (zero_lt_one.trans hp₁).le)) hα₀)
      have hmul := mul_le_mul_of_nonneg_right hpow (h.steinWeissAuxW_pos_of_ne_zero hx_ne).le
      linarith
    have hRHS_nn : ∀ y ∈ movingHalfSpace e μ₀ \ {(2 * μ₀) • e},
        0 ≤ movingGreenDiff Λ e μ₀ x y *
          ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ y)) ^ (-p₂) *
              ‖reflectMovingPlane e μ₀ y‖ ^ ((1 - p₂) * β) -
            (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)) := by
      intro y ⟨hy_mem, hy_ne_refl⟩
      have hy_refl_ne := reflect_ne_zero_of_ne he μ₀ hy_ne_refl
      have hG := movingGreenDiff_nonneg hΛ he hx_mem hy_mem
      rw [(heq y hy_mem).2]
      have hy_rpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy_refl_ne)
        (norm_reflectMovingPlane_le he hμ₀_lt.le hy_mem)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp₂.le) hβ₀)
      have hsy_nn := Real.rpow_nonneg
        (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ y).le (-p₂)
      exact mul_nonneg hG (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy_rpow hsy_nn))
    rcases hα₀.eq_or_lt with hα0 | hαpos
    · have hβpos : 0 < β := by linarith
      have hr_pos : 0 < -μ₀ / 2 := by linarith
      have hinner_ball : ∀ y ∈ Metric.ball x (-μ₀ / 2), inner ℝ y e < μ₀ := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have habs := abs_real_inner_le_norm (y - x) e
        rw [he, mul_one, inner_sub_left] at habs
        linarith [(le_abs_self _).trans habs]
      have hRHS_pos : 0 < ∫ y in movingHalfSpace e μ₀,
          movingGreenDiff Λ e μ₀ x y *
            ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ y)) ^ (-p₂) *
                ‖reflectMovingPlane e μ₀ y‖ ^ ((1 - p₂) * β) -
              (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)) := by
        refine setIntegral_pos_of_ball hn (measurableSet_movingHalfSpace e μ₀)
          (h.integrableOn_movingGreenDiff_mul_steinWeissAuxS he hβ₀ hp₂ μ₀ x)
          ((2 * μ₀) • e) x hr_pos (fun y hy ↦ mem_movingHalfSpace_iff.mpr (hinner_ball y hy).le)
          hRHS_nn fun y ⟨hyB, hy_ne_refl⟩ ↦ ?_
        have hy_strict := hinner_ball y hyB
        have hy_refl_ne := reflect_ne_zero_of_ne he μ₀ hy_ne_refl
        have hG := movingGreenDiff_pos hΛ he hx_strict hy_strict
        rw [(heq y (mem_movingHalfSpace_iff.mpr hy_strict.le)).2]
        have hy_rpow := Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hy_refl_ne)
          (norm_reflectMovingPlane_lt he hμ₀_lt hy_strict)
          (mul_neg_of_neg_of_pos (sub_neg.mpr hp₂) hβpos)
        have hsy_pos := Real.rpow_pos_of_pos
          (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ y) (-p₂)
        exact mul_pos hG (by linarith [mul_lt_mul_of_pos_left hy_rpow hsy_pos])
      linarith
    · have hLHS_lt : steinWeissAuxT α β p₂ Λ u v x -
          steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ₀ x) < 0 := by
        rw [steinWeissAuxT_eq_rpow_mul_steinWeissAuxW α β p₁ p₂ Λ u v hx_ne,
          steinWeissAuxT_eq_rpow_mul_steinWeissAuxW α β p₁ p₂ Λ u v hxm_ne, (heq x hx_mem).1]
        have hpow := Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hxm_ne)
          (show ‖reflectMovingPlane e μ₀ x‖ < ‖x‖ by rw [hx_norm, hxm_norm]; linarith)
          (mul_neg_of_neg_of_pos
            (sub_neg.mpr ((div_lt_one (zero_lt_one.trans hp₁)).mpr hp₁)) hαpos)
        have hmul := mul_lt_mul_of_pos_right hpow (h.steinWeissAuxW_pos_of_ne_zero hx_ne)
        linarith
      have hRHS_nonneg : 0 ≤ ∫ y in movingHalfSpace e μ₀,
          movingGreenDiff Λ e μ₀ x y *
            ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ₀ y)) ^ (-p₂) *
                ‖reflectMovingPlane e μ₀ y‖ ^ ((1 - p₂) * β) -
              (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)) := by
        refine setIntegral_nonneg_ae (measurableSet_movingHalfSpace e μ₀) ?_
        filter_upwards [compl_mem_ae_iff.mpr
          (measure_singleton (μ := volume) ((2 * μ₀) • e))] with y hy_ne_refl hy_mem
        exact hRHS_nn y ⟨hy_mem, hy_ne_refl⟩
      linarith

/-- Under the critical/subcritical Stein–Weiss exponent assumptions and $0 < \alpha + \beta$,
every pointwise positive solution pair $(u, v)$ is radially symmetric and radially increasing about
the origin. -/
theorem IsPositiveSteinWeissSolution.radialSymm_and_radialMono {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hαβ : 0 < α + β) :
    Function.IsRadial u ∧ Function.IsRadial v ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → u x ≤ u y) ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → v x ≤ v y) := by
  have hle_half : ∀ (e' : EuclideanSpace ℝ (Fin n)), ‖e'‖ = 1 →
      ∀ z ∈ movingHalfSpace e' 0,
        steinWeissAuxW α p₁ u (reflectMovingPlane e' 0 z) ≤ steinWeissAuxW α p₁ u z ∧
          steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e' 0 z) ≤
            steinWeissAuxS α β p₁ Λ u v z :=
    fun e' he' ↦ h.movingPlanes_zero hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit hαβ he' 0 le_rfl
  have hzero : ∀ (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 → ∀ x,
      steinWeissAuxW α p₁ u (reflectMovingPlane e 0 x) = steinWeissAuxW α p₁ u x ∧
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e 0 x) =
          steinWeissAuxS α β p₁ Λ u v x := by
    intro e he x
    have he_neg : ‖-e‖ = 1 := by simpa using he
    have hrefl_neg : ∀ z, reflectMovingPlane (-e) 0 z = reflectMovingPlane e 0 z := fun z ↦ by
      simpa using reflectMovingPlane_neg e 0 z
    by_cases hx : x ∈ movingHalfSpace e 0
    · have h1 := hle_half e he x hx
      have hxm : reflectMovingPlane e 0 x ∈ movingHalfSpace (-e) 0 := by
        rw [mem_movingHalfSpace_iff, inner_neg_right, inner_reflectMovingPlane he, mul_zero,
          zero_sub, neg_neg]
        exact mem_movingHalfSpace_iff.mp hx
      have h2 := hle_half (-e) he_neg (reflectMovingPlane e 0 x) hxm
      rw [hrefl_neg, reflectMovingPlane_reflectMovingPlane he] at h2
      exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩
    · have h1 := hle_half (-e) he_neg x (by
        rw [mem_movingHalfSpace_iff, inner_neg_right]
        linarith [mem_movingHalfSpace_iff.not.mp hx])
      have hxm : reflectMovingPlane e 0 x ∈ movingHalfSpace e 0 := by
        rw [mem_movingHalfSpace_iff, inner_reflectMovingPlane he, mul_zero, zero_sub]
        linarith [mem_movingHalfSpace_iff.not.mp hx]
      have h2 := hle_half e he (reflectMovingPlane e 0 x) hxm
      rw [reflectMovingPlane_reflectMovingPlane he] at h2
      rw [hrefl_neg] at h1
      exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩
  have hw_rad : Function.IsRadial (steinWeissAuxW α p₁ u) :=
    isRadial_of_forall_reflectMovingPlane_zero_eq fun e he x ↦ (hzero e he x).1
  have hs_rad : Function.IsRadial (steinWeissAuxS α β p₁ Λ u v) :=
    isRadial_of_forall_reflectMovingPlane_zero_eq fun e he x ↦ (hzero e he x).2
  have hw_mono := radialMono_of_reflectMovingPlane_le hn hw_rad fun μ hμ x hx ↦
    (h.movingPlanes_zero hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit hαβ (norm_stdUnitVec hn)
      μ hμ.le x hx).1
  have hs_mono := radialMono_of_reflectMovingPlane_le hn hs_rad fun μ hμ x hx ↦
    (h.movingPlanes_zero hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit hαβ (norm_stdUnitVec hn)
      μ hμ.le x hx).2
  have hu_eq : ∀ x, u x = ‖x‖ ^ (α / p₁) * steinWeissAuxW α p₁ u x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      rcases hα₀.eq_or_lt with rfl | hαpos
      · simp
      · rw [h.left_zero hαpos, norm_zero,
          Real.zero_rpow (div_pos hαpos (zero_lt_one.trans hp₁)).ne', zero_mul]
    · rw [steinWeissAuxW_def, ← mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hx),
        show α / p₁ + -α / p₁ = 0 by ring, Real.rpow_zero, one_mul]
  have hv_eq : ∀ x, v x = ‖x‖ ^ β * steinWeissAuxS α β p₁ Λ u v x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      rcases hβ₀.eq_or_lt with rfl | hβpos
      · rw [h.eq_right 0, h.steinWeissAuxS_eq 0, Real.rpow_zero, one_mul]
      · rw [h.right_zero hβpos, norm_zero, Real.zero_rpow hβpos.ne', zero_mul]
    · rw [steinWeissAuxS_of_ne_zero α β p₁ Λ u v hx, ← mul_assoc,
        ← Real.rpow_add (norm_pos_iff.mpr hx), add_neg_cancel, Real.rpow_zero, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Function.isRadial_def]; intro x y hxy
    rw [hu_eq x, hu_eq y, hxy, (Function.isRadial_def _).mp hw_rad hxy]
  · rw [Function.isRadial_def]; intro x y hxy
    rw [hv_eq x, hv_eq y, hxy, (Function.isRadial_def _).mp hs_rad hxy]
  · intro x y hxy; rw [hu_eq x, hu_eq y]
    have hw_nn : 0 ≤ steinWeissAuxW α p₁ u x := by
      rw [steinWeissAuxW_def]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (h.nonneg_left x)
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg x) hxy
      (div_nonneg hα₀ (zero_lt_one.trans hp₁).le)) (hw_mono x y hxy) hw_nn
      (Real.rpow_nonneg (norm_nonneg y) _)
  · intro x y hxy; rw [hv_eq x, hv_eq y]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg x) hxy hβ₀) (hs_mono x y hxy)
      (h.steinWeissAuxS_pos hn (zero_lt_one.trans hp₁) hΛ x).le
      (Real.rpow_nonneg (norm_nonneg y) _)

/-- Under the critical/subcritical Stein–Weiss exponent assumptions and $0 < \alpha + \beta$,
every almost-everywhere positive solution pair $(u, v)$ agrees almost everywhere with a continuous,
pointwise positive, radially symmetric and radially increasing solution pair $(u', v')$. -/
theorem IsAEPositiveSteinWeissSolution.exists_radialSymm_and_radialMono {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hαβ : 0 < α + β) :
    ∃ u' v', u =ᵐ[volume] u' ∧ v =ᵐ[volume] v' ∧ Continuous u' ∧ Continuous v' ∧
      IsPositiveSteinWeissSolution α β p₁ p₂ Λ u' v' ∧
      Function.IsRadial u' ∧ Function.IsRadial v' ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → u' x ≤ u' y) ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → v' x ≤ v' y) := by
  obtain ⟨u', v', hu', hv', h'⟩ := h.exists_isPositiveSteinWeissSolution
    hn hα₀ hβ₀ (zero_lt_one.trans hp₁) (zero_lt_one.trans hp₂) hΛ
  exact ⟨u', v', hu'.symm, hv'.symm, h'.continuous_left hn hα₀ hΛ,
    h'.continuous_right hn hβ₀ hΛ, h',
    h'.radialSymm_and_radialMono hn hΛ hp₁ hp₂ hα₀ hαn hβ₀ hβn hcrit hαβ⟩

end Step3And4

end Papers.arxiv_2607_05922

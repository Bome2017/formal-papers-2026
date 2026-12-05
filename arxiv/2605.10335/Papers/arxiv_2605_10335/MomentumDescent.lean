module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10335.Assumptions

/-!
# Explicit Constants, Moment Bounds, Drift, Gradient Alignment, and Descent

Formalizes the explicit convergence constants (`proofs.tex`, lines 11–25), Lemmas 2–4, and the
dual-norm descent and telescoping inequalities (`proofs.tex`, lines 137–147) for unregularized
PowerStep from `arXiv:2605.10335v2`, strictly under standard Lean axioms.

## Main declarations

* Explicit constants: `Papers.arxiv_2605_10335.theoryM`,
  `Papers.arxiv_2605_10335.theoryD`, `Papers.arxiv_2605_10335.theoryA`,
  `Papers.arxiv_2605_10335.theoryB`, `Papers.arxiv_2605_10335.theoryC1`,
  `Papers.arxiv_2605_10335.theoryC2`, `Papers.arxiv_2605_10335.theoryCBeta`,
  `Papers.arxiv_2605_10335.theoryRT`, `Papers.arxiv_2605_10335.driftRMSBound`.
* Lemma 2:
  `Papers.arxiv_2605_10335.expected_grad_lpNorm_rpow_le`,
  `Papers.arxiv_2605_10335.expected_stochMomentum_lpNorm_rpow_le`,
  `Papers.arxiv_2605_10335.expected_update_lpNorm_sq_le`,
  `Papers.arxiv_2605_10335.expected_noiseTerm_lpNorm_rpow_le`,
  `Papers.arxiv_2605_10335.sum_expected_noiseTerm_lpNorm_rpow_le`.
* Lemma 3:
  `Papers.arxiv_2605_10335.expected_driftTerm_lpNorm_sq_le`,
  `Papers.arxiv_2605_10335.sqrt_expected_driftTerm_lpNorm_sq_le`,
  `Papers.arxiv_2605_10335.expected_driftTerm_mul_update_le`,
  `Papers.arxiv_2605_10335.expected_driftTerm_lpNorm_rpow_le`.
* Lemma 4:
  `Papers.arxiv_2605_10335.inner_signal_signedPower_ge`,
  `Papers.arxiv_2605_10335.expected_alignment_ge`.
* Descent and telescoping (`proofs.tex:137-147`):
  `Papers.arxiv_2605_10335.descent_inequality_pointwise`,
  `Papers.arxiv_2605_10335.expected_descent_inequality`,
  `Papers.arxiv_2605_10335.telescoped_expected_inner_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Explicit Convergence Constants -/

/-- Uniform transformed-update second-moment constant
$M = ((G + \sigma) / (1 - \gamma))^{2\beta}$. -/
noncomputable def theoryM (γ G σ β : ℝ) : ℝ := ((G + σ) / (1 - γ)) ^ (2 * β)

theorem theoryM_def (γ G σ β : ℝ) :
    theoryM γ G σ β = ((G + σ) / (1 - γ)) ^ (2 * β) := by rfl

theorem theoryM_pos {γ G σ β : ℝ} (hγ1 : γ < 1) (hG : 0 < G) (hσ : 0 ≤ σ) :
    0 < theoryM γ G σ β := by
  rw [theoryM_def]
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (sub_pos.mpr hγ1)) _

/-- Drift Lipschitz-accumulated constant $D = L_p \sqrt{M} \gamma / (1 - \gamma)$. -/
noncomputable def theoryD (L_p γ G σ β : ℝ) : ℝ :=
  L_p * Real.sqrt (theoryM γ G σ β) * γ / (1 - γ)

theorem theoryD_def (L_p γ G σ β : ℝ) :
    theoryD L_p γ G σ β = L_p * Real.sqrt (theoryM γ G σ β) * γ / (1 - γ) := by rfl

theorem theoryD_nonneg {L_p γ G σ β : ℝ} (hL : 0 ≤ L_p) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 ≤ theoryD L_p γ G σ β := by
  rw [theoryD_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg _)) hγ0) (sub_pos.mpr hγ1).le

/-- Alignment signal coefficient $A = 2^{-(1+\beta)} (1 - \gamma)^{-\beta}$. -/
noncomputable def theoryA (γ β : ℝ) : ℝ := (2 : ℝ) ^ (-(1 + β)) * (1 - γ) ^ (-β)

theorem theoryA_def (γ β : ℝ) :
    theoryA γ β = (2 : ℝ) ^ (-(1 + β)) * (1 - γ) ^ (-β) := by rfl

theorem theoryA_pos {γ β : ℝ} (hγ1 : γ < 1) : 0 < theoryA γ β := by
  rw [theoryA_def]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (sub_pos.mpr hγ1) _)

/-- Alignment drift coefficient $B = \sqrt{M} + \frac{1}{2} (1 - \gamma)^{-\beta} (2 G)^\beta$. -/
noncomputable def theoryB (γ G σ β : ℝ) : ℝ :=
  Real.sqrt (theoryM γ G σ β) + (1 / 2 : ℝ) * (1 - γ) ^ (-β) * (2 * G) ^ β

theorem theoryB_def (γ G σ β : ℝ) :
    theoryB γ G σ β =
      Real.sqrt (theoryM γ G σ β) + (1 / 2 : ℝ) * (1 - γ) ^ (-β) * (2 * G) ^ β := by rfl

theorem theoryB_nonneg {γ G σ β : ℝ} (hγ1 : γ < 1) (hG : 0 ≤ G) :
    0 ≤ theoryB γ G σ β := by
  rw [theoryB_def]
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg (sub_pos.mpr hγ1).le _)) (Real.rpow_nonneg (by linarith) _))

/-- Finite-horizon $T^{-1/2}$ rate constant $C_1$. -/
noncomputable def theoryC1 (Δ₀ c L_p γ G σ β : ℝ) : ℝ :=
  (theoryA γ β)⁻¹ *
    (Δ₀ / c + c * (L_p * theoryM γ G σ β / 2 + theoryB γ G σ β * theoryD L_p γ G σ β))

theorem theoryC1_def (Δ₀ c L_p γ G σ β : ℝ) :
    theoryC1 Δ₀ c L_p γ G σ β = (theoryA γ β)⁻¹ *
      (Δ₀ / c + c * (L_p * theoryM γ G σ β / 2 + theoryB γ G σ β * theoryD L_p γ G σ β)) := by
  rfl

theorem theoryC1_nonneg {Δ₀ c L_p γ G σ β : ℝ} (hΔ : 0 ≤ Δ₀) (hc : 0 < c) (hL : 0 ≤ L_p)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 < G) (hσ : 0 ≤ σ) :
    0 ≤ theoryC1 Δ₀ c L_p γ G σ β := by
  rw [theoryC1_def]
  refine mul_nonneg (inv_nonneg.mpr (theoryA_pos hγ1).le) (add_nonneg (div_nonneg hΔ hc.le) ?_)
  exact mul_nonneg hc.le (add_nonneg (div_nonneg (mul_nonneg hL (theoryM_pos hγ1 hG hσ).le)
    zero_le_two) (mul_nonneg (theoryB_nonneg hγ1 hG.le) (theoryD_nonneg hL hγ0 hγ1)))

/-- Finite-horizon $T^{-1}$ initialization-drift constant $C_2 = B G \gamma / (A (1 - \gamma))$. -/
noncomputable def theoryC2 (γ G σ β : ℝ) : ℝ :=
  theoryB γ G σ β * G * γ / (theoryA γ β * (1 - γ))

theorem theoryC2_def (γ G σ β : ℝ) :
    theoryC2 γ G σ β = theoryB γ G σ β * G * γ / (theoryA γ β * (1 - γ)) := by rfl

theorem theoryC2_nonneg {γ G σ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 ≤ G) :
    0 ≤ theoryC2 γ G σ β := by
  rw [theoryC2_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (theoryB_nonneg hγ1 hG) hG) hγ0)
    (mul_nonneg (theoryA_pos hγ1).le (sub_pos.mpr hγ1).le)

/-- Noise-residual constant $C_\beta = 2^{1+\beta} K_\beta$. -/
noncomputable def theoryCBeta (β : ℝ) : ℝ := (2 : ℝ) ^ (1 + β) * youngConst β

theorem theoryCBeta_def (β : ℝ) : theoryCBeta β = (2 : ℝ) ^ (1 + β) * youngConst β := by rfl

theorem theoryCBeta_pos {β : ℝ} (hβ : 0 < β) : 0 < theoryCBeta β := by
  rw [theoryCBeta_def]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (youngConst_pos hβ)

/-- Horizon rate envelope $R_T = C_1 / \sqrt{T} + C_2 / T$. -/
noncomputable def theoryRT (C1 C2 : ℝ) (T : ℕ) : ℝ :=
  C1 / Real.sqrt (T : ℝ) + C2 / (T : ℝ)

theorem theoryRT_def (C1 C2 : ℝ) (T : ℕ) :
    theoryRT C1 C2 T = C1 / Real.sqrt (T : ℝ) + C2 / (T : ℝ) := by rfl

theorem theoryRT_nonneg {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (T : ℕ) :
    0 ≤ theoryRT C1 C2 T := by
  rw [theoryRT_def]
  exact add_nonneg (div_nonneg hC1 (Real.sqrt_nonneg _)) (div_nonneg hC2 (Nat.cast_nonneg T))

/-- Deterministic drift RMS upper bound $R_t^{\mathrm{drift}} = G \gamma^t + D \eta$. -/
noncomputable def driftRMSBound (L_p γ G σ β η : ℝ) (t : ℕ) : ℝ :=
  G * γ ^ t + theoryD L_p γ G σ β * η

theorem driftRMSBound_def (L_p γ G σ β η : ℝ) (t : ℕ) :
    driftRMSBound L_p γ G σ β η t = G * γ ^ t + theoryD L_p γ G σ β * η := by rfl

theorem driftRMSBound_nonneg {L_p γ G σ β η : ℝ} (hL : 0 ≤ L_p) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hG : 0 ≤ G) (hη : 0 ≤ η) (t : ℕ) : 0 ≤ driftRMSBound L_p γ G σ β η t := by
  rw [driftRMSBound_def]
  exact add_nonneg (mul_nonneg hG (pow_nonneg hγ0 t)) (mul_nonneg (theoryD_nonneg hL hγ0 hγ1) hη)

/-! ### Private Measure-Theoretic and Algebraic Helpers -/

private theorem sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    (∑ k ∈ Finset.range t, r ^ k) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, show (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 t)) h1r.le

private theorem lpNorm_finset_sum_le {ι : Type*} {d : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm r (∑ i ∈ s, v i) ≤ ∑ i ∈ s, Convex.lpNorm r (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Convex.lpNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

private theorem continuous_lpNorm_one_add_beta {d : ℕ} {β : ℝ} (hβ0 : 0 < β) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) x) := by
  have h1β : 0 < 1 + β := by linarith
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, |x i| ^ (1 + β)) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((EuclideanSpace.proj a).continuous.abs).rpow_const
        (fun _ ↦ Or.inr h1β.le)).add ih
  exact ((hsum Finset.univ).rpow_const (fun _ ↦ Or.inr (div_pos one_pos h1β).le)).congr
    fun x ↦ (Convex.lpNorm_ofReal_eq_sum h1β x).symm

private theorem asm_lpNorm_rpow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {β : ℝ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : AEStronglyMeasurable g μ) (hβ0 : 0 < β) {r : ℝ}
    (hr : 0 ≤ r) :
    AEStronglyMeasurable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (g ω) ^ r) μ :=
  ((continuous_lpNorm_one_add_beta hβ0).rpow_const (fun _ ↦ Or.inr hr)).comp_aestronglyMeasurable hg

private theorem integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ) (h0 : ∀ ω, 0 ≤ f ω)
    (hle : ∀ ω, f ω ≤ g ω) : Integrable f μ :=
  hg.mono' hf (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (h0 ω)).symm ▸ hle ω)

private theorem rpow_add_le_two_rpow_mul {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
  have hconv := (convexOn_rpow hq).map_sum_le (t := (Finset.univ : Finset (Fin 2)))
    (w := fun _ ↦ (1 / 2 : ℝ)) (p := ![a, b]) (fun _ _ ↦ by positivity) (by simp)
    (fun i _ ↦ by fin_cases i <;> simp [Set.mem_Ici, ha, hb])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg zero_le_two q)
  rw [← Real.mul_rpow zero_le_two (by linarith)] at hmul
  have h2pow : (2 : ℝ) ^ q * (1 / 2 : ℝ) = (2 : ℝ) ^ (q - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
  rw [show 2 * (1 / 2 * a + 1 / 2 * b) = a + b by ring] at hmul
  exact hmul.trans_eq (by rw [← h2pow]; ring)

private theorem lq_minkowski_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}
    (hq : 1 ≤ q) {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hfq : Integrable (fun ω ↦ f ω ^ q) μ) (hgq : Integrable (fun ω ↦ g ω ^ q) μ) :
    Integrable (fun ω ↦ (f ω + g ω) ^ q) μ ∧
      (∫ ω, (f ω + g ω) ^ q ∂μ) ^ (1 / q) ≤
        (∫ ω, f ω ^ q ∂μ) ^ (1 / q) + (∫ ω, g ω ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hadd_m : AEStronglyMeasurable (fun ω ↦ (f ω + g ω) ^ q) μ :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr hq0.le)).comp_aestronglyMeasurable (hfm.add hgm)
  have hadd_int : Integrable (fun ω ↦ (f ω + g ω) ^ q) μ :=
    integrable_of_nonneg_le ((hfq.add hgq).const_mul ((2 : ℝ) ^ (q - 1))) hadd_m
      (fun ω ↦ Real.rpow_nonneg (add_nonneg (hf0 ω) (hg0 ω)) q)
      (fun ω ↦ rpow_add_le_two_rpow_mul hq (hf0 ω) (hg0 ω))
  refine ⟨hadd_int, ?_⟩
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (f ω)
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (g ω)
  have hmink := ENNReal.lintegral_Lp_add_le hfm.aemeasurable.ennreal_ofReal
    hgm.aemeasurable.ennreal_ofReal hq
  have hFG_eq : (∫⁻ ω, (F + G) ω ^ q ∂μ) = ENNReal.ofReal (∫ ω, (f ω + g ω) ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hadd_int
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (add_nonneg (hf0 ω) (hg0 ω)) q)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [Pi.add_apply, F, G, ← ENNReal.ofReal_add (hf0 ω) (hg0 ω),
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg (hf0 ω) (hg0 ω)) hq0.le]
  have hF_eq : (∫⁻ ω, F ω ^ q ∂μ) = ENNReal.ofReal (∫ ω, f ω ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfq
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf0 ω) q)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [F, ENNReal.ofReal_rpow_of_nonneg (hf0 ω) hq0.le]
  have hG_eq : (∫⁻ ω, G ω ^ q ∂μ) = ENNReal.ofReal (∫ ω, g ω ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgq
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hg0 ω) q)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [G, ENNReal.ofReal_rpow_of_nonneg (hg0 ω) hq0.le]
  have h1q : 0 ≤ (1 / q : ℝ) := by positivity
  have hIf : 0 ≤ ∫ ω, f ω ^ q ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hf0 ω) q
  have hIg : 0 ≤ ∫ ω, g ω ^ q ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hg0 ω) q
  have hIfg : 0 ≤ ∫ ω, (f ω + g ω) ^ q ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (add_nonneg (hf0 ω) (hg0 ω)) q
  rw [hFG_eq, hF_eq, hG_eq, ENNReal.ofReal_rpow_of_nonneg hIfg h1q,
    ENNReal.ofReal_rpow_of_nonneg hIf h1q, ENNReal.ofReal_rpow_of_nonneg hIg h1q,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hIf _) (Real.rpow_nonneg hIg _)] at hmink
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.rpow_nonneg hIf _) (Real.rpow_nonneg hIg _))).mp hmink

private theorem lq_minkowski_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}
    (hq : 1 ≤ q) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf0 : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) (hfm : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hfq : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ q) μ) :
    Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ q) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ s, (∫ ω, f i ω ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hq0.ne', Real.zero_rpow (inv_ne_zero hq0.ne')]
  | insert a s ha ih =>
    have hf0_s : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hfm_s : ∀ i ∈ s, AEStronglyMeasurable (f i) μ :=
      fun i hi ↦ hfm i (Finset.mem_insert_of_mem hi)
    have hfq_s : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ q) μ :=
      fun i hi ↦ hfq i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_int, ih_le⟩ := ih hf0_s hfm_s hfq_s
    obtain ⟨hint, hle⟩ := lq_minkowski_add hq (hf0 a (Finset.mem_insert_self a s))
      (fun ω ↦ Finset.sum_nonneg fun i hi ↦ hf0_s i hi ω) (hfm a (Finset.mem_insert_self a s))
      (Finset.aestronglyMeasurable_fun_sum s hfm_s) (hfq a (Finset.mem_insert_self a s)) ih_int
    refine ⟨hint.congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [Finset.sum_insert ha]), ?_⟩
    simp_rw [Finset.sum_insert ha]
    exact hle.trans (add_le_add le_rfl ih_le)

private theorem l2_minkowski_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ (f ω + g ω) ^ 2) μ ∧
      Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
        Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    lq_minkowski_add (by norm_num : (1 : ℝ) ≤ 2) hf0 hg0 hfm hgm
      (by simpa only [Real.rpow_two] using hf2) (by simpa only [Real.rpow_two] using hg2)

private theorem l2_minkowski_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf0 : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω)
    (hfm : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hf2 : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ 2) μ) :
    Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ 2) μ ∧
      Real.sqrt (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ) ≤
        ∑ i ∈ s, Real.sqrt (∫ ω, f i ω ^ 2 ∂μ) := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    lq_minkowski_finset_sum (by norm_num : (1 : ℝ) ≤ 2) s f hf0 hfm
      (fun i hi ↦ by simpa only [Real.rpow_two] using hf2 i hi)

private theorem rpow_le_weighted_linear {r c x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hc : 0 < c) (hx : 0 ≤ x) : x ^ r ≤ r * c ^ (r - 1) * x + (1 - r) * c ^ r := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hr0.le (sub_nonneg.mpr hr1)
    (div_nonneg hx hc.le) zero_le_one (add_sub_cancel r 1)
  simp only [Real.one_rpow, mul_one, Real.div_rpow hx hc.le] at hgm
  have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hc r)).mp hgm
  have hcpow : c ^ r / c = c ^ (r - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_neg_one, div_eq_mul_inv]
  exact hmul.trans_eq (by rw [← hcpow]; ring)

private theorem integral_rpow_le_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X μ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun ω ↦ X ω ^ r) μ ∧ ∫ ω, X ω ^ r ∂μ ≤ (∫ ω, X ω ∂μ) ^ r := by
  have hXr_m : AEStronglyMeasurable (fun ω ↦ X ω ^ r) μ :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr hr0.le)).comp_aestronglyMeasurable
      hXi.aestronglyMeasurable
  have hXr_int : Integrable (fun ω ↦ X ω ^ r) μ :=
    integrable_of_nonneg_le ((integrable_const (1 : ℝ)).add hXi) hXr_m
      (fun ω ↦ Real.rpow_nonneg (hX0 ω) r) fun ω ↦ by
        dsimp only [Pi.add_apply]
        rcases le_or_gt (X ω) 1 with h1 | h1
        · linarith [Real.rpow_le_one (hX0 ω) h1 hr0.le, hX0 ω]
        · linarith [(Real.rpow_le_rpow_of_exponent_le h1.le hr1).trans_eq (Real.rpow_one _)]
  refine ⟨hXr_int, ?_⟩
  rcases eq_or_lt_of_le hr1 with rfl | _
  · simp [Real.rpow_one]
  · set c : ℝ := ∫ ω, X ω ∂μ
    rcases eq_or_lt_of_le (integral_nonneg hX0 : 0 ≤ c) with hc_zero | hc_pos
    · have hX_ae : X =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hX0) hXi).mp hc_zero.symm
      have hXr_ae : (fun ω ↦ X ω ^ r) =ᵐ[μ] 0 :=
        hX_ae.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hr0.ne']
      rw [integral_congr_ae hXr_ae, Pi.zero_def, integral_zero]
      exact Real.rpow_nonneg (integral_nonneg hX0) r
    · have hpt : ∀ ω, X ω ^ r ≤ r * c ^ (r - 1) * X ω + (1 - r) * c ^ r :=
        fun ω ↦ rpow_le_weighted_linear hr0 hr1 hc_pos (hX0 ω)
      have hmono := integral_mono hXr_int ((hXi.const_mul _).add (integrable_const _)) hpt
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hXi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hmono
      have hcomb : r * c ^ (r - 1) * c + (1 - r) * c ^ r = c ^ r := by
        rw [mul_assoc, ← Real.rpow_add_one hc_pos.ne' (r - 1), sub_add_cancel]; ring
      exact hmono.trans_eq hcomb

private theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  set A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  set B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf_int0 : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hg_int0 : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg _ : 0 ≤ A) with hA | hA_pos
  · have hf2_zero : ∫ ω, f ω ^ 2 ∂μ = 0 := by rw [← Real.sq_sqrt hf_int0, ← hA]; norm_num
    have hf2_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hf2).mp hf2_zero
    have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 :=
      hf2_ae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hfg_ae, Pi.zero_def, integral_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le (Real.sqrt_nonneg _ : 0 ≤ B) with hB | hB_pos
    · have hg2_zero : ∫ ω, g ω ^ 2 ∂μ = 0 := by rw [← Real.sq_sqrt hg_int0, ← hB]; norm_num
      have hg2_ae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hg2).mp hg2_zero
      have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 :=
        hg2_ae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω]
      rw [integral_congr_ae hfg_ae, Pi.zero_def, integral_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hpt : ∀ ω, (1 / (A * B)) * (f ω * g ω) ≤
          (1 / (2 * A ^ 2)) * (f ω ^ 2) + (1 / (2 * B ^ 2)) * (g ω ^ 2) := fun ω ↦ by
        have hsq : 0 ≤ (f ω / A - g ω / B) ^ 2 := sq_nonneg _
        calc
          (1 / (A * B)) * (f ω * g ω) = (f ω / A) * (g ω / B) := by ring
          _ ≤ (f ω / A) ^ 2 / 2 + (g ω / B) ^ 2 / 2 := by linarith
          _ = (1 / (2 * A ^ 2)) * (f ω ^ 2) + (1 / (2 * B ^ 2)) * (g ω ^ 2) := by ring
      have hmono := integral_mono (hfg.const_mul (1 / (A * B)))
        ((hf2.const_mul _).add (hg2.const_mul _)) hpt
      dsimp only [Pi.add_apply] at hmono
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have hA_term : (1 / (2 * A ^ 2)) * A ^ 2 = 1 / 2 := by field_simp [hA_ne]
      have hB_term : (1 / (2 * B ^ 2)) * B ^ 2 = 1 / 2 := by field_simp [hB_ne]
      rw [integral_const_mul, integral_add (hf2.const_mul _) (hg2.const_mul _),
        integral_const_mul, integral_const_mul, ← Real.sq_sqrt hf_int0, ← Real.sq_sqrt hg_int0]
        at hmono
      change (1 / (A * B)) * ∫ a, f a * g a ∂μ ≤
        (1 / (2 * A ^ 2)) * A ^ 2 + (1 / (2 * B ^ 2)) * B ^ 2 at hmono
      rw [hA_term, hB_term, add_halves] at hmono
      have hAB : 0 < A * B := mul_pos hA_pos hB_pos
      have hmul := mul_le_mul_of_nonneg_left hmono hAB.le
      rwa [← mul_assoc, mul_one_div_cancel hAB.ne', one_mul, mul_one] at hmul

/-! ### Section 2: Lemma 2 — Uniform Update Moment & Accumulated Noise -/

section Lemma2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {mF : ℕ → MeasurableSpace Ω}
  {d : ℕ} {L_p G σ γ β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {eta : ℕ → ℝ} {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}

private theorem integrable_grad_lpNorm_rpow_of_cond [IsProbabilityMeasure μ]
    (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (grad t ω) ^ (1 + β)) μ ∧
      ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β)) (grad t ω) ^ (1 + β) ∂μ ≤
        (G + σ) ^ (1 + β) := by
  let q : ℝ := 1 + β
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  let f₁ : Ω → ℝ := fun _ ↦ G
  let f₂ : Ω → ℝ := fun ω ↦ Convex.lpNorm (ENNReal.ofReal q)
    (gradNoise γ β eta gradF grad theta0 t ω)
  have hf2_0 : ∀ ω, 0 ≤ f₂ ω := fun _ ↦ Convex.lpNorm_nonneg _ _
  have hf2_q : Integrable (fun ω ↦ f₂ ω ^ q) μ := hcond.integrable_gradNoise_lpNorm_rpow ht
  have hf2_m : AEStronglyMeasurable f₂ μ := by
    rw [show f₂ = fun ω ↦ (f₂ ω ^ q) ^ (1 / q) from funext fun ω ↦ by
      rw [← Real.rpow_mul (hf2_0 ω), mul_one_div_cancel hq0.ne', Real.rpow_one]]
    have hcont : Continuous fun x : ℝ ↦ x ^ (1 / q) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (div_nonneg zero_le_one hq0.le)
    exact hcont.comp_aestronglyMeasurable hf2_q.aestronglyMeasurable
  obtain ⟨hadd_int, hadd_le⟩ := lq_minkowski_add hq (fun _ ↦ hG.pos.le) hf2_0
    aestronglyMeasurable_const hf2_m (integrable_const (G ^ q) : Integrable (fun _ ↦ f₁ _ ^ q) μ)
    hf2_q
  have hf1_val : (∫ ω, f₁ ω ^ q ∂μ) ^ (1 / q) = G := by
    dsimp only [f₁]
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hG.pos.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hf2_val : (∫ ω, f₂ ω ^ q ∂μ) ^ (1 / q) ≤ σ := by
    have hrpow := Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf2_0 ω) q)
      (hcond.integral_gradNoise_lpNorm_rpow_le ht) (div_nonneg zero_le_one hq0.le)
    rwa [← Real.rpow_mul hcond.nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one] at hrpow
  have hsum_le : ∫ ω, (f₁ ω + f₂ ω) ^ q ∂μ ≤ (G + σ) ^ q := by
    have hnn : 0 ≤ ∫ ω, (f₁ ω + f₂ ω) ^ q ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (add_nonneg hG.pos.le (hf2_0 ω)) q
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (by linarith : _ ≤ G + σ) hq0.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hrpow
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq
  have hpt : ∀ ω, Convex.lpNorm (ENNReal.ofReal q) (grad t ω) ^ q ≤ (f₁ ω + f₂ ω) ^ q := fun ω ↦
    Real.rpow_le_rpow (Convex.lpNorm_nonneg _ _) (by
      rw [grad_eq_gradF_add_gradNoise γ β eta gradF grad theta0 t ω]
      exact (Convex.lpNorm_add_le hq_enn _ _).trans (add_le_add (hG.lpNorm_le _) le_rfl)) hq0.le
  have hg_int := integrable_of_nonneg_le hadd_int
    (asm_lpNorm_rpow (hcond.aestronglyMeasurable_grad ht) hβ0 hq0.le)
    (fun _ ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) q) hpt
  exact ⟨hg_int, (integral_mono hg_int hadd_int hpt).trans hsum_le⟩

/-- **Lemma 2 (Per-step gradient moment)**: $\mathbb{E}\|\mathbf{g}_t\|_q^q \le (G + \sigma)^q$
for $t \ge 1$. -/
theorem expected_grad_lpNorm_rpow_le [IsProbabilityMeasure μ]
    (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β)) (grad t ω) ^ (1 + β) ∂μ ≤
      (G + σ) ^ (1 + β) :=
  (integrable_grad_lpNorm_rpow_of_cond hβ0 hG hcond ht).2

private theorem integrable_stochMomentum_lpNorm_rpow_of_cond [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (stochMomentum γ β eta grad theta0 t ω) ^ (1 + β)) μ ∧
      ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (stochMomentum γ β eta grad theta0 t ω) ^ (1 + β) ∂μ ≤
        ((G + σ) / (1 - γ)) ^ (1 + β) := by
  let q : ℝ := 1 + β
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq
  let f : ℕ → Ω → ℝ := fun k ω ↦ γ ^ k * Convex.lpNorm (ENNReal.ofReal q) (grad (t - k) ω)
  have hf0 : ∀ k ∈ Finset.range t, ∀ ω, 0 ≤ f k ω := fun k _ _ ↦
    mul_nonneg (pow_nonneg hγ0 k) (Convex.lpNorm_nonneg _ _)
  have hfm : ∀ k ∈ Finset.range t, AEStronglyMeasurable (f k) μ := fun k hk ↦ by
    have htk : 1 ≤ t - k := by have := Finset.mem_range.mp hk; omega
    exact ((continuous_lpNorm_one_add_beta hβ0).comp_aestronglyMeasurable
      (hcond.aestronglyMeasurable_grad htk)).const_mul (γ ^ k)
  have hfq : ∀ k ∈ Finset.range t, Integrable (fun ω ↦ f k ω ^ q) μ := fun k hk ↦ by
    have htk : 1 ≤ t - k := by have := Finset.mem_range.mp hk; omega
    exact ((integrable_grad_lpNorm_rpow_of_cond hβ0 hG hcond htk).1.const_mul
      ((γ ^ k) ^ q)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [f]; rw [Real.mul_rpow (pow_nonneg hγ0 k) (Convex.lpNorm_nonneg _ _)])
  obtain ⟨hsum_int, hsum_le⟩ := lq_minkowski_finset_sum hq (Finset.range t) f hf0 hfm hfq
  have hterm : ∀ k ∈ Finset.range t,
      (∫ ω, f k ω ^ q ∂μ) ^ (1 / q) ≤ γ ^ k * (G + σ) := fun k hk ↦ by
    have htk : 1 ≤ t - k := by have := Finset.mem_range.mp hk; omega
    have hrpow := Real.rpow_le_rpow
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) q)
      (integrable_grad_lpNorm_rpow_of_cond hβ0 hG hcond htk).2 (div_nonneg zero_le_one hq0.le)
    rw [← Real.rpow_mul (add_nonneg hG.pos.le hcond.nonneg), mul_one_div_cancel hq0.ne',
      Real.rpow_one] at hrpow
    have heq : ∫ ω, f k ω ^ q ∂μ =
        (γ ^ k) ^ q * ∫ ω, Convex.lpNorm (ENNReal.ofReal q) (grad (t - k) ω) ^ q ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [f]; rw [Real.mul_rpow (pow_nonneg hγ0 k) (Convex.lpNorm_nonneg _ _)])
    rw [heq, Real.mul_rpow (Real.rpow_nonneg (pow_nonneg hγ0 k) q)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) q),
      ← Real.rpow_mul (pow_nonneg hγ0 k), mul_one_div_cancel hq0.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hrpow (pow_nonneg hγ0 k)
  have hsum_bound : (∫ ω, (∑ k ∈ Finset.range t, f k ω) ^ q ∂μ) ^ (1 / q) ≤
      (G + σ) / (1 - γ) := by
    refine hsum_le.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul, ← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (sum_geom_le_inv_one_sub hγ0 hγ1 t)
      (add_nonneg hG.pos.le hcond.nonneg)
  have hsum_int_le : ∫ ω, (∑ k ∈ Finset.range t, f k ω) ^ q ∂μ ≤ ((G + σ) / (1 - γ)) ^ q := by
    have hnn : 0 ≤ ∫ ω, (∑ k ∈ Finset.range t, f k ω) ^ q ∂μ :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦ hf0 k hk ω) q
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hsum_bound hq0.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hrpow
  have hpt : ∀ ω, Convex.lpNorm (ENNReal.ofReal q) (stochMomentum γ β eta grad theta0 t ω) ^ q ≤
      (∑ k ∈ Finset.range t, f k ω) ^ q := fun ω ↦ by
    refine Real.rpow_le_rpow (Convex.lpNorm_nonneg _ _) ?_ hq0.le
    rw [stochMomentum_unroll]
    refine (lpNorm_finset_sum_le hq_enn (Finset.range t) _).trans_eq (Finset.sum_congr rfl ?_)
    exact fun k _ ↦ by rw [Convex.lpNorm_smul hq_enn, abs_of_nonneg (pow_nonneg hγ0 k)]
  have hm_int := integrable_of_nonneg_le hsum_int
    (asm_lpNorm_rpow (aestronglyMeasurable_stochMomentum hβ0
      (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) t) hβ0 hq0.le)
    (fun _ ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) q) hpt
  exact ⟨hm_int, (integral_mono hm_int hsum_int hpt).trans hsum_int_le⟩

/-- **Lemma 2 (Momentum moment)**:
$\mathbb{E}\|\mathbf{m}_t\|_q^q \le ((G + \sigma)/(1 - \gamma))^q$. -/
theorem expected_stochMomentum_lpNorm_rpow_le [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (t : ℕ) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (stochMomentum γ β eta grad theta0 t ω) ^ (1 + β) ∂μ ≤
      ((G + σ) / (1 - γ)) ^ (1 + β) :=
  (integrable_stochMomentum_lpNorm_rpow_of_cond hγ0 hγ1 hβ0 hG hcond t).2

/-- **Lemma 2**:
$\mathbb{E}\|\mathbf{u}_t\|_p^2 \le M = ((G + \sigma)/(1 - \gamma))^{2\beta}$. -/
theorem expected_update_lpNorm_sq_le [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (t : ℕ) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (dualExp β))
        (signedPower β (stochMomentum γ β eta grad theta0 t ω)) ^ 2 ∂μ ≤
      theoryM γ G σ β := by
  have h1β : 0 < 1 + β := by linarith
  let r : ℝ := 2 * β / (1 + β)
  have hr0 : 0 < r := div_pos (by linarith) h1β
  have hr1 : r ≤ 1 := (div_le_one h1β).mpr (by linarith)
  obtain ⟨hm_int, hm_le⟩ := integrable_stochMomentum_lpNorm_rpow_of_cond hγ0 hγ1 hβ0 hG hcond t
  obtain ⟨_, hjen⟩ := integral_rpow_le_rpow_integral
    (fun ω ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) (1 + β)) hm_int hr0 hr1
  have heq : (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (dualExp β))
      (signedPower β (stochMomentum γ β eta grad theta0 t ω)) ^ 2) =
      fun ω ↦ (Convex.lpNorm (ENNReal.ofReal (1 + β))
        (stochMomentum γ β eta grad theta0 t ω) ^ (1 + β)) ^ r := funext fun ω ↦ by
    rw [lpNorm_dual_signedPower hβ0, ← Real.rpow_two,
      ← Real.rpow_mul (Convex.lpNorm_nonneg _ _), ← Real.rpow_mul (Convex.lpNorm_nonneg _ _)]
    congr 1; dsimp [r]; field_simp [h1β.ne']
  rw [heq]
  have hrpow := Real.rpow_le_rpow
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) (1 + β)) hm_le hr0.le
  have hbase : 0 ≤ (G + σ) / (1 - γ) :=
    div_nonneg (add_nonneg hG.pos.le hcond.nonneg) (sub_pos.mpr hγ1).le
  rw [← Real.rpow_mul hbase, show (1 + β) * r = 2 * β by dsimp [r]; field_simp [h1β.ne'],
    ← theoryM_def] at hrpow
  exact hjen.trans hrpow

/-- **Lemma 2 (`\label{eq:noise-moment}`, part 1)**:
$\mathbb{E}\|\mathbf{N}_t\|_q^q \le (1-\gamma)^{-\beta} \sum_{k=0}^{t-1} \gamma^k
\mathbb{E}\|\boldsymbol{\xi}_{t-k}\|_q^q$. -/
theorem expected_noiseTerm_lpNorm_rpow_le
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (t : ℕ) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (noiseTerm γ β eta gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
      (1 - γ) ^ (-β) * ∑ k ∈ Finset.range t, γ ^ k *
        ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 (t - k) ω) ^ (1 + β) ∂μ := by
  have hint_lhs := integrable_noiseTerm_lpNorm_rpow (L_p := L_p) (f := f) (γ := γ) (eta := eta)
    (theta0 := theta0) hβ0 hβ1 hsm (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t
  have hint_rhs : Integrable (fun ω ↦ (1 - γ) ^ (-β) * ∑ k ∈ Finset.range t, γ ^ k *
      Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 (t - k) ω) ^ (1 + β)) μ := by
    refine (integrable_finsetSum _ fun k hk ↦ ?_).const_mul _
    have htk : 1 ≤ t - k := by have := Finset.mem_range.mp hk; omega
    exact (hcond.integrable_gradNoise_lpNorm_rpow htk).const_mul _
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpt : ∀ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
      (noiseTerm γ β eta gradF grad theta0 t ω) ^ (1 + β) ≤
      (1 - γ) ^ (-β) * ∑ k ∈ Finset.range t, γ ^ k *
        Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 (t - k) ω) ^ (1 + β) := fun ω ↦ by
    rw [noiseTerm_def]
    have hw := lpNorm_sum_rpow_le_weighted hβ0 (Finset.range t) (fun k ↦ γ ^ k)
      (fun k _ ↦ pow_nonneg hγ0 k) (fun k ↦ gradNoise γ β eta gradF grad theta0 (t - k) ω)
    have hgeom : (∑ k ∈ Finset.range t, γ ^ k) ^ β ≤ (1 - γ) ^ (-β) := by
      have hle := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ pow_nonneg hγ0 k)
        (sum_geom_le_inv_one_sub hγ0 hγ1 t) hβ0.le
      rwa [one_div, Real.inv_rpow h1γ.le, ← Real.rpow_neg h1γ.le] at hle
    exact hw.trans (mul_le_mul_of_nonneg_right hgeom (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_nonneg hγ0 k) (Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _)))
  refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun k hk ↦ by
    have htk : 1 ≤ t - k := by have := Finset.mem_range.mp hk; omega
    exact (hcond.integrable_gradNoise_lpNorm_rpow htk).const_mul _]
  exact congrArg ((1 - γ) ^ (-β) * ·)
    (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)

/-- **Lemma 2 (`\label{eq:noise-moment}`, part 2)**:
$\sum_{t=1}^T \mathbb{E}\|\mathbf{N}_t\|_q^q \le (1-\gamma)^{-(1+\beta)}
\sum_{t=1}^T \mathbb{E}\|\boldsymbol{\xi}_t\|_q^q$. -/
theorem sum_expected_noiseTerm_lpNorm_rpow_le
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (noiseTerm γ β eta gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
      (1 - γ) ^ (-(1 + β)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) ∂μ := by
  let ν : ℕ → ℝ := fun s ↦ ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
    (gradNoise γ β eta gradF grad theta0 s ω) ^ (1 + β) ∂μ
  have hν0 : ∀ s, 0 ≤ ν s := fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hstep1 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
      (noiseTerm γ β eta gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
      (1 - γ) ^ (-β) * ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, γ ^ k * ν (t - k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ expected_noiseTerm_lpNorm_rpow_le hγ0 hγ1 hβ0 hβ1 hsm hcond t
  have hswap : ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, γ ^ k * ν (t - k) =
      ∑ s ∈ Finset.Icc 1 T, ν s * ∑ t ∈ Finset.Icc s T, γ ^ (t - s) := by
    have hinner : ∀ t ∈ Finset.Icc 1 T,
        (∑ k ∈ Finset.range t, γ ^ k * ν (t - k)) =
          ∑ s ∈ Finset.Icc 1 T, if s ≤ t then γ ^ (t - s) * ν s else 0 := fun t ht ↦ by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have htT := (Finset.mem_Icc.mp ht).2
      rw [← Finset.sum_filter, show (Finset.Icc 1 T).filter (fun s ↦ s ≤ t) = Finset.Icc 1 t by
        ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      refine Finset.sum_bij (fun k _ ↦ t - k)
        (fun k hk ↦ by have := Finset.mem_range.mp hk; simp only [Finset.mem_Icc]; omega)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
        (fun s hs ↦ by have := Finset.mem_Icc.mp hs; exact ⟨t - s, Finset.mem_range.mpr (by omega),
          by omega⟩)
        (fun k hk ↦ by have := Finset.mem_range.mp hk; rw [show t - (t - k) = k by omega])
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    rw [← Finset.sum_filter, show (Finset.Icc 1 T).filter (fun t ↦ s ≤ t) = Finset.Icc s T by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have hgeom_sum : ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range t, γ ^ k * ν (t - k) ≤
      (1 - γ) ^ (-1 : ℝ) * ∑ s ∈ Finset.Icc 1 T, ν s := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsT := (Finset.mem_Icc.mp hs).2
    have hbij : ∑ t ∈ Finset.Icc s T, γ ^ (t - s) = ∑ k ∈ Finset.range (T + 1 - s), γ ^ k := by
      refine Finset.sum_bij (fun t _ ↦ t - s)
        (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; omega)
        (fun k hk ↦ ⟨s + k, Finset.mem_Icc.mpr (by
          have := Finset.mem_range.mp hk; omega), by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hν0 s)
    simpa [Real.rpow_neg_one, one_div] using sum_geom_le_inv_one_sub hγ0 hγ1 (T + 1 - s)
  have hcomb : (1 - γ) ^ (-β) * (1 - γ) ^ (-1 : ℝ) = (1 - γ) ^ (-(1 + β)) := by
    rw [← Real.rpow_add h1γ]; congr 1; ring
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hgeom_sum (Real.rpow_nonneg h1γ.le _)).trans_eq
    (by rw [← mul_assoc, hcomb]))

end Lemma2

/-! ### Section 3: Lemma 3 — Initialization and Gradient Drift -/

section Lemma3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {mF : ℕ → MeasurableSpace Ω}
  {d : ℕ} {L_p G σ γ β η : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}

omit [MeasurableSpace Ω] in
private theorem stochTheta_sub_stochTheta_eq {a b : ℕ} (hab : a ≤ b) (ω : Ω) :
    stochTheta γ β (fun _ ↦ η) grad theta0 a ω -
        stochTheta γ β (fun _ ↦ η) grad theta0 b ω =
      η • ∑ s ∈ Finset.Ico (a + 1) (b + 1),
        signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 s ω) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [stochTheta_succ, Finset.sum_Ico_succ_top (Nat.add_le_add_right hab 1), smul_add, ← ih]
    abel

omit [MeasurableSpace Ω] in
private theorem driftTerm_lpNorm_le_pointwise (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hη : 0 ≤ η) (hsm : IsDualSmooth β L_p f gradF)
    (hG : HasBoundedDualGrad β G gradF) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    Convex.lpNorm (ENNReal.ofReal (1 + β))
        (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ≤
      G * γ ^ t + ∑ k ∈ Finset.Ico 1 t, (1 - γ) * L_p * η * γ ^ k *
        ∑ s ∈ Finset.Ico (t - k) t, Convex.lpNorm (ENNReal.ofReal (dualExp β))
          (signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 s ω)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dualExp β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [two_le_dualExp hβ0 hβ1])
  rw [driftTerm_eq_pow_add_sum (γ := γ) (β := β) (eta := fun _ ↦ η) (gradF := gradF)
    (grad := grad) (theta0 := theta0) ht ω]
  refine (Convex.lpNorm_add_le hq_enn _ _).trans (add_le_add ?_ ?_)
  · rw [Convex.lpNorm_smul hq_enn, abs_of_nonneg (pow_nonneg hγ0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hG.lpNorm_le _) (pow_nonneg hγ0 t)
  · rw [Convex.lpNorm_smul hq_enn, abs_of_nonneg h1γ.le]
    refine (mul_le_mul_of_nonneg_left (lpNorm_finset_sum_le hq_enn _ _) h1γ.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt := (Finset.mem_Ico.mp hk).2
    have hk_ge := (Finset.mem_Ico.mp hk).1
    rw [Convex.lpNorm_smul hq_enn, abs_of_nonneg (pow_nonneg hγ0 k)]
    have hdiff : Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω) -
            gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - k - 1) ω)) ≤
        L_p * η * ∑ s ∈ Finset.Ico (t - k) t, Convex.lpNorm (ENNReal.ofReal (dualExp β))
          (signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 s ω)) := by
      refine (hsm.dual_lipschitz _ _).trans ?_
      rw [Convex.lpNorm_sub_comm,
        stochTheta_sub_stochTheta_eq (a := t - k - 1) (b := t - 1) (by omega) ω,
        show t - k - 1 + 1 = t - k by omega, show t - 1 + 1 = t by omega,
        Convex.lpNorm_smul hp_enn, abs_of_nonneg hη, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (lpNorm_finset_sum_le hp_enn _ _) hη) hsm.pos.le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (pow_nonneg hγ0 k))
      h1γ.le).trans_eq (by ring)

/-- **Lemma 3 (`\label{eq:drift-rms}`, squared)**:
$\mathbb{E}\|\mathbf{r}_t\|_q^2 \le (R_t^{\mathrm{drift}})^2$. -/
theorem expected_driftTerm_lpNorm_sq_le [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ 2 ∂μ ≤
      driftRMSBound L_p γ G σ β η t ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let U : ℕ → Ω → ℝ := fun s ω ↦ Convex.lpNorm (ENNReal.ofReal (dualExp β))
    (signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 s ω))
  have hUm : ∀ s, AEStronglyMeasurable (U s) μ := fun s ↦
    (asm_lpNorm_rpow (aestronglyMeasurable_stochMomentum hβ0
      (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) s) hβ0 hβ0.le).congr
      (Eventually.of_forall fun ω ↦ (lpNorm_dual_signedPower hβ0 _).symm)
  have hU2 : ∀ s, Integrable (fun ω ↦ U s ω ^ 2) μ := fun s ↦
    integrable_update_dual_lpNorm_sq hβ0 hβ1 hsm hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
      (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) s
  let V : ℕ → Ω → ℝ := fun k ω ↦ (1 - γ) * L_p * η * γ ^ k * ∑ s ∈ Finset.Ico (t - k) t, U s ω
  have hV0 : ∀ k ∈ Finset.Ico 1 t, ∀ ω, 0 ≤ V k ω := fun k _ ω ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1γ.le hsm.pos.le) hη) (pow_nonneg hγ0 k))
      (Finset.sum_nonneg fun _ _ ↦ Convex.lpNorm_nonneg _ _)
  have hVm : ∀ k ∈ Finset.Ico 1 t, AEStronglyMeasurable (V k) μ := fun k _ ↦
    (Finset.aestronglyMeasurable_fun_sum _ fun s _ ↦ hUm s).const_mul _
  have hVk_prop : ∀ k ∈ Finset.Ico 1 t, Integrable (fun ω ↦ V k ω ^ 2) μ ∧
      Real.sqrt (∫ ω, V k ω ^ 2 ∂μ) ≤
        (1 - γ) * L_p * η * Real.sqrt (theoryM γ G σ β) * ((k : ℝ) * γ ^ k) := by
    intro k hk
    have hk_le : k ≤ t := (Finset.mem_Ico.mp hk).2.le
    obtain ⟨hS_int, hS_le⟩ := l2_minkowski_finset_sum (Finset.Ico (t - k) t) U
      (fun _ _ _ ↦ Convex.lpNorm_nonneg _ _) (fun s _ ↦ hUm s) (fun s _ ↦ hU2 s)
    let c : ℝ := (1 - γ) * L_p * η * γ ^ k
    have hc0 : 0 ≤ c :=
      mul_nonneg (mul_nonneg (mul_nonneg h1γ.le hsm.pos.le) hη) (pow_nonneg hγ0 k)
    refine ⟨(hS_int.const_mul (c ^ 2)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [V, c]; ring), ?_⟩
    have hS_bound : Real.sqrt (∫ ω, (∑ s ∈ Finset.Ico (t - k) t, U s ω) ^ 2 ∂μ) ≤
        (k : ℝ) * Real.sqrt (theoryM γ G σ β) := by
      refine hS_le.trans ((Finset.sum_le_sum fun s _ ↦ Real.sqrt_le_sqrt
        (expected_update_lpNorm_sq_le hγ0 hγ1 hβ0 hβ1 hG hcond s)).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show t - (t - k) = k by omega]
    have hV_eq : Real.sqrt (∫ ω, V k ω ^ 2 ∂μ) =
        c * Real.sqrt (∫ ω, (∑ s ∈ Finset.Ico (t - k) t, U s ω) ^ 2 ∂μ) := by
      have hint_eq : ∫ ω, V k ω ^ 2 ∂μ =
          c ^ 2 * ∫ ω, (∑ s ∈ Finset.Ico (t - k) t, U s ω) ^ 2 ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [V, c]; ring)
      rw [hint_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0]
    rw [hV_eq]
    exact (mul_le_mul_of_nonneg_left hS_bound hc0).trans_eq (by dsimp only [c]; ring)
  obtain ⟨hVsum_int, hVsum_le⟩ := l2_minkowski_finset_sum (Finset.Ico 1 t) V hV0 hVm
    fun k hk ↦ (hVk_prop k hk).1
  have hVsum_bound : Real.sqrt (∫ ω, (∑ k ∈ Finset.Ico 1 t, V k ω) ^ 2 ∂μ) ≤
      theoryD L_p γ G σ β * η := by
    have hsub : ∑ k ∈ Finset.Ico 1 t, (k : ℝ) * γ ^ k ≤ γ / (1 - γ) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp hk).2) fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg k)
        (pow_nonneg hγ0 k)).trans (sum_mul_pow_le_div_sq hγ0 hγ1 t)
    calc
      Real.sqrt (∫ ω, (∑ k ∈ Finset.Ico 1 t, V k ω) ^ 2 ∂μ)
          ≤ ∑ k ∈ Finset.Ico 1 t, Real.sqrt (∫ ω, V k ω ^ 2 ∂μ) := hVsum_le
      _ ≤ ∑ k ∈ Finset.Ico 1 t,
            (1 - γ) * L_p * η * Real.sqrt (theoryM γ G σ β) * ((k : ℝ) * γ ^ k) :=
            Finset.sum_le_sum fun k hk ↦ (hVk_prop k hk).2
      _ = (1 - γ) * L_p * η * Real.sqrt (theoryM γ G σ β) *
            ∑ k ∈ Finset.Ico 1 t, (k : ℝ) * γ ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - γ) * L_p * η * Real.sqrt (theoryM γ G σ β) * (γ / (1 - γ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (mul_nonneg (mul_nonneg (mul_nonneg h1γ.le hsm.pos.le) hη)
            (Real.sqrt_nonneg _))
      _ = theoryD L_p γ G σ β * η := by rw [theoryD_def]; field_simp [h1γ.ne']
  let C : Ω → ℝ := fun _ ↦ G * γ ^ t
  have hC0 : ∀ ω, 0 ≤ C ω := fun _ ↦ mul_nonneg hG.pos.le (pow_nonneg hγ0 t)
  obtain ⟨hFull_int, hFull_le⟩ := l2_minkowski_add hC0
    (fun ω ↦ Finset.sum_nonneg fun k hk ↦ hV0 k hk ω) aestronglyMeasurable_const
    (Finset.aestronglyMeasurable_fun_sum _ hVm)
    (integrable_const ((G * γ ^ t) ^ 2) : Integrable (fun _ ↦ C _ ^ 2) μ) hVsum_int
  have hFull_bound : Real.sqrt (∫ ω, (C ω + ∑ k ∈ Finset.Ico 1 t, V k ω) ^ 2 ∂μ) ≤
      driftRMSBound L_p γ G σ β η t := by
    have hC_val : Real.sqrt (∫ ω, C ω ^ 2 ∂μ) = G * γ ^ t := by
      dsimp only [C]
      rw [integral_const, probReal_univ, one_smul,
        Real.sqrt_sq (mul_nonneg hG.pos.le (pow_nonneg hγ0 t))]
    rw [driftRMSBound_def, ← hC_val]
    exact hFull_le.trans (add_le_add le_rfl hVsum_bound)
  have hpt : ∀ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
      (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ 2 ≤
      (C ω + ∑ k ∈ Finset.Ico 1 t, V k ω) ^ 2 := fun ω ↦
    pow_le_pow_left₀ (Convex.lpNorm_nonneg _ _)
      (driftTerm_lpNorm_le_pointwise hγ0 hγ1 hβ0 hβ1 hη hsm hG ht ω) 2
  have hdr_int := integrable_driftTerm_lpNorm_sq (γ := γ) (eta := fun _ ↦ η) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) t
  exact (integral_mono hdr_int hFull_int hpt).trans (Real.sqrt_le_iff.mp hFull_bound).2

/-- **Lemma 3**:
$(\mathbb{E}\|\mathbf{r}_t\|_q^2)^{1/2} \le R_t^{\mathrm{drift}}$. -/
theorem sqrt_expected_driftTerm_lpNorm_sq_le [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt (∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ 2 ∂μ) ≤
      driftRMSBound L_p γ G σ β η t :=
  Real.sqrt_le_iff.mpr ⟨driftRMSBound_nonneg hsm.pos.le hγ0 hγ1 hG.pos.le hη t,
    expected_driftTerm_lpNorm_sq_le hγ0 hγ1 hβ0 hβ1 hη hsm hG hcond ht⟩

/-- **Lemma 3 (`\label{eq:drift-products}`, part 1)**:
$\mathbb{E}[\|\mathbf{r}_t\|_q \|\mathbf{u}_t\|_p] \le \sqrt{M} R_t^{\mathrm{drift}}$. -/
theorem expected_driftTerm_mul_update_le [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) *
        Convex.lpNorm (ENNReal.ofReal (dualExp β))
          (signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 t ω)) ∂μ ≤
      Real.sqrt (theoryM γ G σ β) * driftRMSBound L_p γ G σ β η t := by
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (integrable_driftTerm_lpNorm_sq hβ0 hβ1 hsm hG
      (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) t)
    (integrable_update_dual_lpNorm_sq hβ0 hβ1 hsm hG
      (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
      (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t)
    (integrable_driftTerm_mul_update hβ0 hβ1 hsm hG
      (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
      (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t)
  have h1 := sqrt_expected_driftTerm_lpNorm_sq_le hγ0 hγ1 hβ0 hβ1 hη hsm hG hcond ht
  have h2 := Real.sqrt_le_sqrt (expected_update_lpNorm_sq_le hγ0 hγ1 hβ0 hβ1 hG hcond t)
  exact (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _)
    (driftRMSBound_nonneg hsm.pos.le hγ0 hγ1 hG.pos.le hη t))).trans_eq (mul_comm _ _)

/-- **Lemma 3 (`\label{eq:drift-products}`, part 2)**:
$\mathbb{E}\|\mathbf{r}_t\|_q^{1+\beta} \le (2 G)^\beta R_t^{\mathrm{drift}}$. -/
theorem expected_driftTerm_lpNorm_rpow_le [IsProbabilityMeasure μ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤
      (2 * G) ^ β * driftRMSBound L_p γ G σ β η t := by
  let R : Ω → ℝ := fun ω ↦
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω)
  have hR0 : ∀ ω, 0 ≤ R ω := fun _ ↦ Convex.lpNorm_nonneg _ _
  have hR2 := integrable_driftTerm_lpNorm_sq (γ := γ) (eta := fun _ ↦ η) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) t
  have hR_int : Integrable R μ :=
    integrable_of_nonneg_le ((integrable_const (1 : ℝ)).add hR2)
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hR2.aestronglyMeasurable).congr
        (Eventually.of_forall fun ω ↦ Real.sqrt_sq (hR0 ω)))
      hR0 (fun ω ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (R ω - 1)])
  have hR_le_sqrt : ∫ ω, R ω ∂μ ≤ Real.sqrt (∫ ω, R ω ^ 2 ∂μ) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt hR2 (integrable_const ((1 : ℝ) ^ 2))
      (hR_int.congr (Eventually.of_forall fun _ ↦ (mul_one _).symm))
    simpa [probReal_univ] using hcs
  have hR_rms := hR_le_sqrt.trans
    (sqrt_expected_driftTerm_lpNorm_sq_le hγ0 hγ1 hβ0 hβ1 hη hsm hG hcond ht)
  have hpt : ∀ ω, R ω ^ (1 + β) ≤ (2 * G) ^ β * R ω := fun ω ↦ by
    rcases eq_or_lt_of_le (hR0 ω) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : (1 + β : ℝ) ≠ 0), mul_zero]
    · have hpow := Real.rpow_le_rpow (hR0 ω) (driftTerm_lpNorm_le hγ0 hγ1 hβ0 hG t ω) hβ0.le
      rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hpow (hR0 ω)
  have hR_rpow_int := integrable_driftTerm_lpNorm_rpow (γ := γ) (eta := fun _ ↦ η) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) t
  have hmono := integral_mono hR_rpow_int (hR_int.const_mul ((2 * G) ^ β)) hpt
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hR_rms (Real.rpow_nonneg (by linarith [hG.pos]) β))

end Lemma3

/-! ### Section 4: Lemma 4 — Alignment with Current Gradient -/

section Lemma4

private theorem theoryA_mul_two_rpow {γ β : ℝ} :
    theoryA γ β * (2 : ℝ) ^ β = (1 / 2 : ℝ) * (1 - γ) ^ (-β) := by
  rw [theoryA_def, mul_right_comm, ← Real.rpow_add two_pos, show -(1 + β) + β = -1 by ring,
    Real.rpow_neg_one, one_div]

/-- **Lemma 4 (Pointwise coordinate-wise alignment)**:
$\frac{1}{2}\|\mathbf{a}\|_q^q - K_\beta\|\mathbf{n}\|_q^q \le
\langle \mathbf{a}, \Phi_\beta(\mathbf{a} + \mathbf{n}) \rangle$. -/
theorem inner_signal_signedPower_ge {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (a n : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * Convex.lpNorm (ENNReal.ofReal (1 + β)) a ^ (1 + β) -
        youngConst β * Convex.lpNorm (ENNReal.ofReal (1 + β)) n ^ (1 + β) ≤
      ⟪a, signedPower β (a + n)⟫_ℝ := by
  have h1β : 0 < 1 + β := by linarith
  have hcoord : ∀ i : Fin d, (1 / 2 : ℝ) * |a i| ^ (1 + β) - youngConst β * |n i| ^ (1 + β) ≤
      a i * scalarSignedPower β (a i + n i) := fun i ↦ by
    have hid : a i * scalarSignedPower β (a i + n i) =
        |a i| ^ (1 + β) + a i * (scalarSignedPower β (a i + n i) - scalarSignedPower β (a i)) := by
      rw [← mul_scalarSignedPower hβ0 (a i)]; ring
    have hdiff : |a i * (scalarSignedPower β (a i + n i) - scalarSignedPower β (a i))| ≤
        (1 / 2 : ℝ) * |a i| ^ (1 + β) + youngConst β * |n i| ^ (1 + β) := by
      rw [abs_mul]
      have hsub := abs_scalarSignedPower_sub_le hβ0 hβ1 (a i + n i) (a i)
      rw [add_sub_cancel_left] at hsub
      exact (mul_le_mul_of_nonneg_left hsub (abs_nonneg _)).trans
        (le_of_eq_of_le (by ring) (two_rpow_mul_abs_le_half_rpow_add_youngConst hβ0 (a i) (n i)))
    linarith [neg_le_of_abs_le hdiff]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hcoord i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← Convex.lpNorm_ofReal_rpow_eq_sum h1β a, ← Convex.lpNorm_ofReal_rpow_eq_sum h1β n] at hsum
  refine hsum.trans_eq ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, signedPower_apply, PiLp.add_apply, mul_comm]

/-- **Lemma 4**:
$\mathbb{E}\langle \bar{\mathbf{g}}_t, \mathbf{u}_t \rangle \ge
A \mathbb{E}\|\bar{\mathbf{g}}_t\|_q^q - (1 - \gamma) K_\beta \mathbb{E}\|\mathbf{N}_t\|_q^q -
B R_t^{\mathrm{drift}}$. -/
theorem expected_alignment_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ} {L_p G σ γ β η : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    theoryA γ β * ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω)) ^ (1 + β) ∂μ -
        (1 - γ) * youngConst β * ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (noiseTerm γ β (fun _ ↦ η) gradF grad theta0 t ω) ^ (1 + β) ∂μ -
        theoryB γ G σ β * driftRMSBound L_p γ G σ β η t ≤
      ∫ ω, ⟪gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω),
        signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 t ω)⟫_ℝ ∂μ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hpq := ennreal_holderConjugate_one_add_dualExp hβ0
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω)
  let Gvec : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    signalTerm γ β (fun _ ↦ η) gradF grad theta0 t ω
  let Nvec : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    noiseTerm γ β (fun _ ↦ η) gradF grad theta0 t ω
  let Rvec : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    driftTerm γ β (fun _ ↦ η) gradF grad theta0 t ω
  let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 t ω)
  have hpt : ∀ ω,
      theoryA γ β * Convex.lpNorm (ENNReal.ofReal (1 + β)) (g ω) ^ (1 + β) -
          (1 - γ) * youngConst β * Convex.lpNorm (ENNReal.ofReal (1 + β)) (Nvec ω) ^ (1 + β) -
          (Convex.lpNorm (ENNReal.ofReal (1 + β)) (Rvec ω) *
              Convex.lpNorm (ENNReal.ofReal (dualExp β)) (u ω) +
            (1 / 2 : ℝ) * (1 - γ) ^ (-β) *
              Convex.lpNorm (ENNReal.ofReal (1 + β)) (Rvec ω) ^ (1 + β)) ≤
        ⟪g ω, u ω⟫_ℝ := fun ω ↦ by
    have hmom := stochMomentum_eq_signal_add_noise γ β (fun _ ↦ η) gradF grad theta0 t ω
    have hg_eq : g ω = (1 - γ) • Gvec ω + Rvec ω := by
      dsimp only [g, Gvec, Rvec]; rw [driftTerm_def]; abel
    have hinner_split : ⟪g ω, u ω⟫_ℝ = (1 - γ) * ⟪Gvec ω, u ω⟫_ℝ + ⟪Rvec ω, u ω⟫_ℝ := by
      rw [hg_eq, inner_add_left, real_inner_smul_left]
    have hsig : (1 - γ) * ((1 / 2 : ℝ) * Convex.lpNorm (ENNReal.ofReal (1 + β)) (Gvec ω) ^
          (1 + β) - youngConst β * Convex.lpNorm (ENNReal.ofReal (1 + β)) (Nvec ω) ^ (1 + β)) ≤
        (1 - γ) * ⟪Gvec ω, u ω⟫_ℝ := by
      refine mul_le_mul_of_nonneg_left ?_ h1γ.le
      dsimp only [u]; rw [hmom]
      exact inner_signal_signedPower_ge hβ0 hβ1 (Gvec ω) (Nvec ω)
    have hdrift_inner :=
      neg_le_of_abs_le (Convex.abs_inner_le_lpNorm_mul (hpq := hpq) (Rvec ω) (u ω))
    have hg_rpow : Convex.lpNorm (ENNReal.ofReal (1 + β)) (g ω) ^ (1 + β) ≤
        (2 : ℝ) ^ β * ((1 - γ) ^ (1 + β) *
            Convex.lpNorm (ENNReal.ofReal (1 + β)) (Gvec ω) ^ (1 + β) +
          Convex.lpNorm (ENNReal.ofReal (1 + β)) (Rvec ω) ^ (1 + β)) := by
      rw [hg_eq]
      refine (lpNorm_add_rpow_le hβ0 ((1 - γ) • Gvec ω) (Rvec ω)).trans_eq ?_
      rw [Convex.lpNorm_smul hq_enn, abs_of_nonneg h1γ.le,
        Real.mul_rpow h1γ.le (Convex.lpNorm_nonneg _ _)]
    have hg_bound : theoryA γ β * Convex.lpNorm (ENNReal.ofReal (1 + β)) (g ω) ^ (1 + β) ≤
        ((1 - γ) / 2) * Convex.lpNorm (ENNReal.ofReal (1 + β)) (Gvec ω) ^ (1 + β) +
          (1 / 2 : ℝ) * (1 - γ) ^ (-β) *
            Convex.lpNorm (ENNReal.ofReal (1 + β)) (Rvec ω) ^ (1 + β) := by
      refine (mul_le_mul_of_nonneg_left hg_rpow (theoryA_pos hγ1 (β := β)).le).trans_eq ?_
      have hA1 : theoryA γ β * (2 : ℝ) ^ β * (1 - γ) ^ (1 + β) = (1 - γ) / 2 := by
        rw [theoryA_mul_two_rpow, mul_assoc, ← Real.rpow_add h1γ, show -β + (1 + β) = 1 by ring,
          Real.rpow_one]; ring
      rw [← hA1, ← theoryA_mul_two_rpow]; ring
    linarith
  have hint_g := (integrable_gradF_stochTheta_lpNorm_rpow (γ := γ) (eta := fun _ ↦ η)
    (grad := grad) (theta0 := theta0) hβ0 hβ1 hsm hG
    (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) (t - 1)).const_mul (theoryA γ β)
  have hint_N := (integrable_noiseTerm_lpNorm_rpow (L_p := L_p) (f := f) (γ := γ)
    (eta := fun _ ↦ η) (theta0 := theta0) hβ0 hβ1 hsm
    (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t).const_mul ((1 - γ) * youngConst β)
  have hint_Ru := integrable_driftTerm_mul_update hβ0 hβ1 hsm hG
    (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t
  have hint_Rr := (integrable_driftTerm_lpNorm_rpow (γ := γ) (eta := fun _ ↦ η) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs) t).const_mul
    ((1 / 2 : ℝ) * (1 - γ) ^ (-β))
  have hint_inner := integrable_gradF_inner_update hβ0 hβ1 hsm hG
    (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t
  have hmono := integral_mono ((hint_g.sub hint_N).sub (hint_Ru.add hint_Rr)) hint_inner hpt
  rw [integral_sub' (hint_g.sub hint_N) (hint_Ru.add hint_Rr), integral_sub' hint_g hint_N,
    integral_add' hint_Ru hint_Rr, integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  have hRu_le := expected_driftTerm_mul_update_le hγ0 hγ1 hβ0 hβ1 hη hsm hG hcond ht
  have hRr_le := expected_driftTerm_lpNorm_rpow_le hγ0 hγ1 hβ0 hβ1 hη hsm hG hcond ht
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * (1 - γ) ^ (-β) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg h1γ.le (-β))
  have hRr_mul := mul_le_mul_of_nonneg_left hRr_le hhalf_nn
  have hB_eq : Real.sqrt (theoryM γ G σ β) * driftRMSBound L_p γ G σ β η t +
      (1 / 2 : ℝ) * (1 - γ) ^ (-β) * ((2 * G) ^ β * driftRMSBound L_p γ G σ β η t) =
      theoryB γ G σ β * driftRMSBound L_p γ G σ β η t := by
    rw [theoryB_def]; ring
  linarith

end Lemma4

/-! ### Section 5: Dual-Norm Descent Inequality and Telescoping (`proofs.tex:137-147`) -/

section Descent

/-- Pointwise per-step dual-norm descent inequality for unregularized PowerStep under
`IsDualSmooth` (`proofs.tex`, line 138). -/
theorem descent_inequality_pointwise {Ω : Type*} {d : ℕ} {β L_p : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsm : IsDualSmooth β L_p f gradF)
    (γ : ℝ) (eta : ℕ → ℝ) (grad : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (theta0 : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    f (stochTheta γ β eta grad theta0 t ω) ≤
      f (stochTheta γ β eta grad theta0 (t - 1) ω) -
        eta t * ⟪gradF (stochTheta γ β eta grad theta0 (t - 1) ω),
          signedPower β (stochMomentum γ β eta grad theta0 t ω)⟫_ℝ +
        L_p * eta t ^ 2 / 2 *
          Convex.lpNorm (ENNReal.ofReal (dualExp β))
            (signedPower β (stochMomentum γ β eta grad theta0 t ω)) ^ 2 := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dualExp β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [two_le_dualExp hβ0 hβ1])
  have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  have hstep : stochTheta γ β eta grad theta0 t ω - stochTheta γ β eta grad theta0 (t - 1) ω =
      -(eta t • signedPower β (stochMomentum γ β eta grad theta0 t ω)) := by
    conv_lhs => rw [← ht_eq, stochTheta_succ]
    rw [ht_eq, sub_sub_cancel_left]
  have hdesc := hsm.descent_bound hβ0 hβ1 (stochTheta γ β eta grad theta0 (t - 1) ω)
    (stochTheta γ β eta grad theta0 t ω)
  rw [hstep, inner_neg_right, real_inner_smul_right, Convex.lpNorm_neg,
    Convex.lpNorm_smul hp_enn, mul_pow, sq_abs] at hdesc
  linarith

/-- Expected per-step dual-norm descent inequality (`proofs.tex`, line 141), with integrability
discharged automatically via `Assumptions.lean`. -/
theorem expected_descent_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ} {L_p fStar G σ γ β : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {eta : ℕ → ℝ} {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsm : IsDualSmooth β L_p f gradF)
    (hfb : IsBoundedBelow fStar f) (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (stochTheta γ β eta grad theta0 t ω) ∂μ ≤
      ∫ ω, f (stochTheta γ β eta grad theta0 (t - 1) ω) ∂μ -
        eta t * ∫ ω, ⟪gradF (stochTheta γ β eta grad theta0 (t - 1) ω),
          signedPower β (stochMomentum γ β eta grad theta0 t ω)⟫_ℝ ∂μ +
        L_p * eta t ^ 2 / 2 *
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (dualExp β))
            (signedPower β (stochMomentum γ β eta grad theta0 t ω)) ^ 2 ∂μ := by
  have hf_curr := integrable_obj_stochTheta (γ := γ) (eta := eta) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hfb hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t
  have hf_prev := integrable_obj_stochTheta (γ := γ) (eta := eta) (grad := grad)
    (theta0 := theta0) hβ0 hβ1 hsm hfb hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) (t - 1)
  have hinner := integrable_gradF_inner_update hβ0 hβ1 hsm hG
    (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t
  have hnorm := integrable_update_dual_lpNorm_sq hβ0 hβ1 hsm hG
    (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
    (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) t
  have hint_sub := hf_prev.sub (hinner.const_mul (eta t))
  have hint_rhs := hint_sub.add (hnorm.const_mul (L_p * eta t ^ 2 / 2))
  have hmono := integral_mono hf_curr hint_rhs
    (descent_inequality_pointwise hβ0 hβ1 hsm γ eta grad theta0 ht)
  rw [integral_add' hint_sub (hnorm.const_mul _), integral_sub' hf_prev (hinner.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

private theorem sum_Icc_sub_prev {F : ℕ → ℝ} (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (F (t - 1) - F t) = F 0 - F T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) from by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]
    ring

/-- Telescoped expected inner-product upper bound (`proofs.tex`, line 146):
$\eta \sum_{t=1}^T \mathbb{E}\langle \bar{\mathbf{g}}_t, \mathbf{u}_t \rangle \le
(f(\boldsymbol{\theta}_0) - f^*) + \frac{L_p M}{2} T \eta^2$. -/
theorem telescoped_expected_inner_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ} {L_p fStar G σ γ β η : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hcond : HasCondLpNoiseBound μ mF σ γ β (fun _ ↦ η) gradF grad theta0) (T : ℕ) :
    η * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ⟪gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω),
        signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 t ω)⟫_ℝ ∂μ ≤
      (f theta0 - fStar) + L_p * theoryM γ G σ β / 2 * (T : ℝ) * η ^ 2 := by
  let F : ℕ → ℝ := fun t ↦ ∫ ω, f (stochTheta γ β (fun _ ↦ η) grad theta0 t ω) ∂μ
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      η * ∫ ω, ⟪gradF (stochTheta γ β (fun _ ↦ η) grad theta0 (t - 1) ω),
          signedPower β (stochMomentum γ β (fun _ ↦ η) grad theta0 t ω)⟫_ℝ ∂μ ≤
        (F (t - 1) - F t) + L_p * theoryM γ G σ β / 2 * η ^ 2 := fun t ht ↦ by
    have hdesc := expected_descent_inequality hβ0 hβ1 hsm hfb hG hcond (Finset.mem_Icc.mp ht).1
    have hm := mul_le_mul_of_nonneg_left (expected_update_lpNorm_sq_le hγ0 hγ1 hβ0 hβ1 hG hcond t)
      (div_nonneg (mul_nonneg hsm.pos.le (sq_nonneg η)) zero_le_two)
    dsimp only [F]; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_Icc_sub_prev T, Finset.sum_const,
    Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have hF0 : F 0 = f theta0 := by
    dsimp only [F]; simp_rw [stochTheta_zero]; rw [integral_const, probReal_univ, one_smul]
  have hFT : fStar ≤ F T := by
    have hfT := integrable_obj_stochTheta (γ := γ) (eta := fun _ ↦ η) (grad := grad)
      (theta0 := theta0) hβ0 hβ1 hsm hfb hG (fun _ hs ↦ hcond.aestronglyMeasurable_grad hs)
      (fun _ hs ↦ hcond.integrable_gradNoise_lpNorm_rpow hs) T
    simpa [F, probReal_univ] using integral_mono (integrable_const fStar) hfT (fun ω ↦ hfb.le _)
  linarith

end Descent

end Papers.arxiv_2605_10335

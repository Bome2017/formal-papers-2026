module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian
   Zhou, "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes",
   arXiv:2605.06152 (v5), https://arxiv.org/abs/2605.06152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06152.NeuralCollapse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Feature Inflation and Coupled Drift Dynamics

This module formalizes the coupled linear dynamical system governing Numerical Feature Inflation
($\mathcal{NFI}$), its direct derivation from the single-step weight and feature drift forces,
its exact spectral mode decomposition, exponential norm growth, asymptotic anti-parallel
alignment (via Mathlib's canonical `InnerProductGeometry.angle`), common logit drift to $-\infty$,
feature condensation toward the global feature mean, and the architectural growth dichotomy
between constant and fast-decaying residual probability mass $\epsilon(t)$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_06152.nfiAlpha`, `Papers.arxiv_2605_06152.nfiBeta`,
  `Papers.arxiv_2605_06152.nfiStep`, `Papers.arxiv_2605_06152.nfiTrajectory`,
  `Papers.arxiv_2605_06152.nfiStep_eq_batchUpdate_of_isDriftedNCState`: the coupled update rule
  $W_G^{(t+1)} = W_G^{(t)} - \frac{\eta \epsilon}{K} \mu_G^{(t)}$ and
  $\mu_G^{(t+1)} = \mu_G^{(t)} - \eta \epsilon W_G^{(t)}$ on $E \times E$, directly bridged to
  Theorem 3.4 and Proposition 3.6 under `IsDriftedNCState`.
- `Papers.arxiv_2605_06152.nfiLambdaPos`, `Papers.arxiv_2605_06152.nfiLambdaNeg`,
  `Papers.arxiv_2605_06152.nfiDomMode`, `Papers.arxiv_2605_06152.nfiSubMode`,
  `Papers.arxiv_2605_06152.nfiTrajectory_fst_eq`,
  `Papers.arxiv_2605_06152.nfiTrajectory_snd_eq`: eigenvalues
  $\lambda_{1,2} = 1 \pm \frac{\eta \epsilon}{\sqrt{K}}$ and exact closed-form trajectories.
- `Papers.arxiv_2605_06152.thm_nfc_weight_norm_growth`,
  `Papers.arxiv_2605_06152.thm_nfc_feature_norm_growth`,
  `Papers.arxiv_2605_06152.tendsto_nfiTrajectory_norm_ratio`,
  `Papers.arxiv_2605_06152.thm_nfc_antiparallel_alignment`: exponential growth of
  $\|W_G^{(t)}\|$ and $\|\mu_G^{(t)}\|$ at rate $(1 + \frac{\eta \epsilon}{\sqrt{K}})^t$ and
  asymptotic anti-parallel alignment
  $\lim_{t \to \infty} \cos(\angle(W_G^{(t)}, \mu_G^{(t)})) = -1$.
- `Papers.arxiv_2605_06152.tendsto_common_logit_atBot`: common logit component
  $\langle W_G^{(t)}, \mu_G^{(t)} \rangle \to -\infty$.
- `Papers.arxiv_2605_06152.tendsto_cos_angle_feature_condensation`: feature condensation
  $\lim_{t \to \infty} \cos(\angle(h_t, \mu_G)) = 1$ whenever
  $\|h_\perp^{(t)}\| / \|h_\parallel^{(t)}\| \to 0$.
- `Papers.arxiv_2605_06152.accumulatedGrowth`,
  `Papers.arxiv_2605_06152.accumulatedGrowth_le_exp_sum`,
  `Papers.arxiv_2605_06152.accumulatedGrowth_inv_decay_le_pow`,
  `Papers.arxiv_2605_06152.one_add_div_pow_le_exp`,
  `Papers.arxiv_2605_06152.one_add_log_div_pow_le_rpow`: architectural dichotomy comparing
  constant vs. $O(1/t)$ and $O(\log t / t)$ decaying residual probability mass $\epsilon(t)$.
- `Papers.arxiv_2605_06152.witness_thm_nfc_euclidean3`: concrete intended-domain witness
  initialized from `orthantClassMeans3` in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

- Section 3.2, Theorem 3.7 (`\label{thm:nfc}`, Eqs. (6)–(8)): `thm_nfc_weight_norm_growth`,
  `thm_nfc_feature_norm_growth`, `thm_nfc_antiparallel_alignment`.
- Section 4.1 (Architectural Dependence, lines 605–617): `accumulatedGrowth_const`,
  `accumulatedGrowth_le_exp_sum`, `accumulatedGrowth_inv_decay_le_pow`,
  `one_add_div_pow_le_exp`, `one_add_log_div_pow_le_rpow`.
- Appendix A.4 (Eq. (12), lines 1084–1088): `tendsto_rescaled_common_logit`,
  `tendsto_common_logit_atBot`.
- Appendix C.3.2 (`\label{app:coupled_dynamics}`, Eqs. (38)–(49)): `nfiAlpha`, `nfiBeta`,
  `nfiStep`, `nfiStep_eq_batchUpdate_of_isDriftedNCState`, `nfiTrajectory`, `nfiLambdaPos`,
  `nfiLambdaNeg`, `nfiDomMode`, `nfiSubMode`, `nfiTrajectory_snd_eq`, `nfiTrajectory_fst_eq`,
  `tendsto_rescaled_nfiTrajectory_snd`, `tendsto_rescaled_nfiTrajectory_fst`,
  `tendsto_nfiTrajectory_norm_ratio`.
- Appendix C.3.3 (Eq. (54), lines 1535–1565): `norm_sq_par_add_perp`,
  `cos_angle_par_add_perp`, `tendsto_cos_angle_feature_condensation`.
-/

public section

namespace Papers.arxiv_2605_06152

open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Cosine Similarity via `InnerProductGeometry.angle` -/

/-- Continuity of `Real.cos (InnerProductGeometry.angle (u t) (v t))` at any pair of nonzero
limit vectors `u₀ ≠ 0`, `v₀ ≠ 0`. -/
theorem tendsto_cos_angle {α : Type*} {l : Filter α} {u v : α → E} {u₀ v₀ : E}
    (hu : Filter.Tendsto u l (nhds u₀)) (hv : Filter.Tendsto v l (nhds v₀))
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    Filter.Tendsto (fun t ↦ Real.cos (InnerProductGeometry.angle (u t) (v t))) l
      (nhds (Real.cos (InnerProductGeometry.angle u₀ v₀))) := by
  simp_rw [InnerProductGeometry.cos_angle]
  refine Filter.Tendsto.div (Filter.Tendsto.inner hu hv) (hu.norm.mul hv.norm) ?_
  exact mul_ne_zero (norm_ne_zero_iff.mpr hu₀) (norm_ne_zero_iff.mpr hv₀)

/-! ### 2. Coupled Linear Dynamical System for $(W_G^{(t)}, \mu_G^{(t)})$ -/

/-- Coupling coefficient $\alpha = \frac{\eta \epsilon}{K}$ governing the global weight mean drift
$W_G^{(t+1)} = W_G^{(t)} - \alpha \mu_G^{(t)}$. -/
noncomputable def nfiAlpha (η ε : ℝ) (K : ℕ) : ℝ :=
  η * ε / (K : ℝ)

theorem nfiAlpha_def (η ε : ℝ) (K : ℕ) : nfiAlpha η ε K = η * ε / (K : ℝ) := by rfl

/-- Coupling coefficient $\beta = \eta \epsilon$ governing the global feature mean drift
$\mu_G^{(t+1)} = \mu_G^{(t)} - \beta W_G^{(t)}$. -/
def nfiBeta (η ε : ℝ) : ℝ :=
  η * ε

theorem nfiBeta_def (η ε : ℝ) : nfiBeta η ε = η * ε := by rfl

theorem nfiAlpha_pos {η ε : ℝ} {K : ℕ} (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    0 < nfiAlpha η ε K :=
  div_pos (mul_pos hη hε) (Nat.cast_pos.mpr hK)

theorem nfiBeta_pos {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    0 < nfiBeta η ε :=
  mul_pos hη hε

/-- One step of the coupled linear dynamical system on $(W_G, \mu_G) \in E \times E$:
$(W_G, \mu_G) \mapsto (W_G - \alpha \mu_G, \mu_G - \beta W_G)$. -/
noncomputable def nfiStep (η ε : ℝ) (K : ℕ) (state : E × E) : E × E :=
  (state.1 - nfiAlpha η ε K • state.2, state.2 - nfiBeta η ε • state.1)

theorem nfiStep_def (η ε : ℝ) (K : ℕ) (state : E × E) :
    nfiStep η ε K state =
      (state.1 - nfiAlpha η ε K • state.2, state.2 - nfiBeta η ε • state.1) := by rfl

@[simp, grind =]
theorem nfiStep_fst (η ε : ℝ) (K : ℕ) (state : E × E) :
    (nfiStep η ε K state).1 = state.1 - nfiAlpha η ε K • state.2 := by rfl

@[simp, grind =]
theorem nfiStep_snd (η ε : ℝ) (K : ℕ) (state : E × E) :
    (nfiStep η ε K state).2 = state.2 - nfiBeta η ε • state.1 := by rfl

/-- **Bridge from single-step NC drift forces to `nfiStep`** (Appendix C.3.2 Eqs. (38)–(39)):
under `IsDriftedNCState W μ wStar rStar` (`2 ≤ K`, `m ≠ 0` samples per class), one class-balanced
gradient descent update to `(globalMean W, globalMean μ)` under Softmax Collapse equals
`nfiStep η ε K (globalMean W, globalMean μ)` with the closed-form ETF residual mass `ε`. -/
theorem nfiStep_eq_batchUpdate_of_isDriftedNCState {K m : ℕ} (hK : 2 ≤ K) [NeZero m]
    {W μ : Fin K → E} {wStar rStar : ℝ} (hnc : IsDriftedNCState W μ wStar rStar) (η : ℝ) :
    let ε := ((K : ℝ) - 1) * Real.exp (-((K : ℝ) / ((K : ℝ) - 1)) * (wStar * rStar));
    let ΔWG := -(η * ((K * m : ℕ) : ℝ)⁻¹) •
      ∑ r : Fin K, ∑ _i : Fin m,
        ((K : ℝ)⁻¹ • ∑ k : Fin K, scWeightGrad (scProb (classifierLogit W (μ r)) r) r (μ r) k);
    let ΔμG := -η • ((K : ℝ)⁻¹ •
      ∑ r : Fin K, scFeatureGrad W (scProb (classifierLogit W (μ r)) r) r);
    (globalMean W + ΔWG, globalMean μ + ΔμG) =
      nfiStep η ε K (globalMean W, globalMean μ) := by
  intro ε ΔWG ΔμG
  have hW : ΔWG = -(η * ε / (K : ℝ)) • globalMean μ :=
    thm_weight_drift_of_isDriftedNCState (m := m) hK hnc η
  have hμ : ΔμG = -(η * ε) • globalMean W := by
    dsimp only [ΔμG]
    rw [batchMean_scFeatureGrad_eq hK hnc, smul_smul, neg_mul]
  ext
  · rw [nfiStep_fst, nfiAlpha_def, hW, neg_smul, sub_eq_add_neg]
  · rw [nfiStep_snd, nfiBeta_def, hμ, neg_smul, sub_eq_add_neg]

/-- Trajectory $(W_G^{(t)}, \mu_G^{(t)})$ of the coupled Numerical Feature Inflation dynamical
system after $t$ discrete gradient steps from initial state `init`. -/
noncomputable def nfiTrajectory (η ε : ℝ) (K : ℕ) (init : E × E) (t : ℕ) : E × E :=
  (nfiStep η ε K)^[t] init

theorem nfiTrajectory_def (η ε : ℝ) (K : ℕ) (init : E × E) (t : ℕ) :
    nfiTrajectory η ε K init t = (nfiStep η ε K)^[t] init := by rfl

@[simp, grind =]
theorem nfiTrajectory_zero (η ε : ℝ) (K : ℕ) (init : E × E) :
    nfiTrajectory η ε K init 0 = init := by rfl

theorem nfiTrajectory_succ (η ε : ℝ) (K : ℕ) (init : E × E) (t : ℕ) :
    nfiTrajectory η ε K init (t + 1) = nfiStep η ε K (nfiTrajectory η ε K init t) :=
  Function.iterate_succ_apply' (nfiStep η ε K) t init

@[simp, grind =]
theorem nfiTrajectory_fst_succ (η ε : ℝ) (K : ℕ) (init : E × E) (t : ℕ) :
    (nfiTrajectory η ε K init (t + 1)).1 =
      (nfiTrajectory η ε K init t).1 - nfiAlpha η ε K • (nfiTrajectory η ε K init t).2 := by
  rw [nfiTrajectory_succ, nfiStep_fst]

@[simp, grind =]
theorem nfiTrajectory_snd_succ (η ε : ℝ) (K : ℕ) (init : E × E) (t : ℕ) :
    (nfiTrajectory η ε K init (t + 1)).2 =
      (nfiTrajectory η ε K init t).2 - nfiBeta η ε • (nfiTrajectory η ε K init t).1 := by
  rw [nfiTrajectory_succ, nfiStep_snd]

/-- Dominant eigenvalue $\lambda_1 = 1 + \frac{\eta \epsilon}{\sqrt{K}}$ of the coupled block
evolution operator $\mathbf{M}$. -/
noncomputable def nfiLambdaPos (η ε : ℝ) (K : ℕ) : ℝ :=
  1 + η * ε / Real.sqrt (K : ℝ)

theorem nfiLambdaPos_def (η ε : ℝ) (K : ℕ) :
    nfiLambdaPos η ε K = 1 + η * ε / Real.sqrt (K : ℝ) := by rfl

/-- Subdominant eigenvalue $\lambda_2 = 1 - \frac{\eta \epsilon}{\sqrt{K}}$ of the coupled block
evolution operator $\mathbf{M}$. -/
noncomputable def nfiLambdaNeg (η ε : ℝ) (K : ℕ) : ℝ :=
  1 - η * ε / Real.sqrt (K : ℝ)

theorem nfiLambdaNeg_def (η ε : ℝ) (K : ℕ) :
    nfiLambdaNeg η ε K = 1 - η * ε / Real.sqrt (K : ℝ) := by rfl

theorem sqrt_nfiAlpha_mul_nfiBeta {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (K : ℕ) :
    Real.sqrt (nfiAlpha η ε K * nfiBeta η ε) = η * ε / Real.sqrt (K : ℝ) := by
  unfold nfiAlpha nfiBeta
  have hprod : 0 ≤ η * ε := mul_nonneg hη hε
  have hrew : η * ε / (K : ℝ) * (η * ε) = (η * ε) ^ 2 / (K : ℝ) := by ring
  rw [hrew, Real.sqrt_div (sq_nonneg (η * ε)), Real.sqrt_sq hprod]

theorem one_lt_nfiLambdaPos {η ε : ℝ} {K : ℕ} (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    1 < nfiLambdaPos η ε K := by
  unfold nfiLambdaPos
  have hsqrt : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  linarith [div_pos (mul_pos hη hε) hsqrt]

theorem nfiLambdaPos_pos {η ε : ℝ} {K : ℕ} (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    0 < nfiLambdaPos η ε K :=
  lt_trans zero_lt_one (one_lt_nfiLambdaPos hη hε hK)

theorem nfiLambdaNeg_lt_one {η ε : ℝ} {K : ℕ} (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    nfiLambdaNeg η ε K < 1 := by
  unfold nfiLambdaNeg
  have hsqrt : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  linarith [div_pos (mul_pos hη hε) hsqrt]

theorem abs_nfiLambdaNeg_lt_nfiLambdaPos {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    |nfiLambdaNeg η ε K| < nfiLambdaPos η ε K := by
  unfold nfiLambdaNeg nfiLambdaPos
  have hsqrt : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hd : 0 < η * ε / Real.sqrt (K : ℝ) := div_pos (mul_pos hη hε) hsqrt
  rw [abs_lt]
  constructor <;> linarith

theorem abs_nfiLambdaNeg_div_nfiLambdaPos_lt_one {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    |nfiLambdaNeg η ε K / nfiLambdaPos η ε K| < 1 := by
  have hpos : 0 < nfiLambdaPos η ε K := nfiLambdaPos_pos hη hε hK
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  exact abs_nfiLambdaNeg_lt_nfiLambdaPos hη hε hK

theorem tendsto_nfiLambdaNeg_div_nfiLambdaPos_pow {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) :
    Filter.Tendsto (fun t : ℕ ↦ (nfiLambdaNeg η ε K / nfiLambdaPos η ε K) ^ t)
      Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_nfiLambdaNeg_div_nfiLambdaPos_lt_one hη hε hK)

/-- Dominant eigenmode projection $v_+ = \frac{1}{2}(\mu_G^{(0)} - \sqrt{K} W_G^{(0)})$ associated
with the anti-parallel eigenvector $W_G = -\frac{1}{\sqrt{K}} \mu_G$ of $\lambda_1$. -/
noncomputable def nfiDomMode (K : ℕ) (init : E × E) : E :=
  (2 : ℝ)⁻¹ • (init.2 - Real.sqrt (K : ℝ) • init.1)

theorem nfiDomMode_def (K : ℕ) (init : E × E) :
    nfiDomMode K init = (2 : ℝ)⁻¹ • (init.2 - Real.sqrt (K : ℝ) • init.1) := by rfl

/-- Subdominant eigenmode projection $v_- = \frac{1}{2}(\mu_G^{(0)} + \sqrt{K} W_G^{(0)})$
associated with the parallel eigenvector $W_G = \frac{1}{\sqrt{K}} \mu_G$ of $\lambda_2$. -/
noncomputable def nfiSubMode (K : ℕ) (init : E × E) : E :=
  (2 : ℝ)⁻¹ • (init.2 + Real.sqrt (K : ℝ) • init.1)

theorem nfiSubMode_def (K : ℕ) (init : E × E) :
    nfiSubMode K init = (2 : ℝ)⁻¹ • (init.2 + Real.sqrt (K : ℝ) • init.1) := by rfl

@[simp, grind =]
theorem nfiDomMode_zero_fst (K : ℕ) (μ₀ : E) :
    nfiDomMode K (0, μ₀) = (2 : ℝ)⁻¹ • μ₀ := by
  simp [nfiDomMode]

@[simp, grind =]
theorem nfiSubMode_zero_fst (K : ℕ) (μ₀ : E) :
    nfiSubMode K (0, μ₀) = (2 : ℝ)⁻¹ • μ₀ := by
  simp [nfiSubMode]

theorem nfiDomMode_zero_fst_ne_zero {K : ℕ} {μ₀ : E} (hμ₀ : μ₀ ≠ 0) :
    nfiDomMode K (0, μ₀) ≠ 0 := by
  rw [nfiDomMode_zero_fst]
  exact smul_ne_zero (by norm_num) hμ₀

theorem nfiDomMode_add_nfiSubMode (K : ℕ) (state : E × E) :
    nfiDomMode K state + nfiSubMode K state = state.2 := by
  unfold nfiDomMode nfiSubMode
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ state.2, smul_smul]
  norm_num

theorem nfiSubMode_sub_nfiDomMode (K : ℕ) (state : E × E) :
    nfiSubMode K state - nfiDomMode K state = Real.sqrt (K : ℝ) • state.1 := by
  unfold nfiDomMode nfiSubMode
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ (Real.sqrt (K : ℝ) • state.1), smul_smul]
  norm_num

theorem fst_eq_of_nfiModes {K : ℕ} (hK : 0 < K) (state : E × E) :
    state.1 =
      -(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K state +
        (Real.sqrt (K : ℝ))⁻¹ • nfiSubMode K state := by
  have hsqrt : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)).ne'
  have hsub := congrArg ((Real.sqrt (K : ℝ))⁻¹ • ·) (nfiSubMode_sub_nfiDomMode K state)
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ hsqrt, one_smul] at hsub
  rw [← hsub, sub_eq_neg_add, neg_smul]

theorem nfiDomMode_nfiStep (η ε : ℝ) {K : ℕ} (hK : 0 < K) (state : E × E) :
    nfiDomMode K (nfiStep η ε K state) = nfiLambdaPos η ε K • nfiDomMode K state := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrt : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
  have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
  unfold nfiDomMode nfiStep nfiLambdaPos nfiAlpha nfiBeta
  dsimp only
  rw [← smul_comm (2 : ℝ)⁻¹]
  congr 1
  have h1 : Real.sqrt (K : ℝ) * (η * ε / (K : ℝ)) = η * ε / Real.sqrt (K : ℝ) := by
    apply mul_right_cancel₀ hsqrt
    rw [div_mul_cancel₀ _ hsqrt, mul_comm, ← mul_assoc, hsq, mul_div_cancel₀ _ hKpos.ne']
  have h2 :
      (1 + η * ε / Real.sqrt (K : ℝ)) * Real.sqrt (K : ℝ) = Real.sqrt (K : ℝ) + η * ε := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hsqrt]
  rw [smul_sub, smul_sub, add_smul, one_smul, smul_smul, smul_smul, h1, h2, add_smul]
  abel

theorem nfiSubMode_nfiStep (η ε : ℝ) {K : ℕ} (hK : 0 < K) (state : E × E) :
    nfiSubMode K (nfiStep η ε K state) = nfiLambdaNeg η ε K • nfiSubMode K state := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrt : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
  have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
  unfold nfiSubMode nfiStep nfiLambdaNeg nfiAlpha nfiBeta
  dsimp only
  rw [← smul_comm (2 : ℝ)⁻¹]
  congr 1
  have h1 : Real.sqrt (K : ℝ) * (η * ε / (K : ℝ)) = η * ε / Real.sqrt (K : ℝ) := by
    apply mul_right_cancel₀ hsqrt
    rw [div_mul_cancel₀ _ hsqrt, mul_comm, ← mul_assoc, hsq, mul_div_cancel₀ _ hKpos.ne']
  have h2 :
      (1 - η * ε / Real.sqrt (K : ℝ)) * Real.sqrt (K : ℝ) = Real.sqrt (K : ℝ) - η * ε := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hsqrt]
  rw [smul_sub, smul_add, sub_smul, one_smul, smul_smul, smul_smul, h1, h2, sub_smul]
  abel

theorem nfiDomMode_nfiTrajectory (η ε : ℝ) {K : ℕ} (hK : 0 < K) (init : E × E) (t : ℕ) :
    nfiDomMode K (nfiTrajectory η ε K init t) = (nfiLambdaPos η ε K ^ t) • nfiDomMode K init := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [nfiTrajectory_succ, nfiDomMode_nfiStep η ε hK, ih, smul_smul, pow_succ']

theorem nfiSubMode_nfiTrajectory (η ε : ℝ) {K : ℕ} (hK : 0 < K) (init : E × E) (t : ℕ) :
    nfiSubMode K (nfiTrajectory η ε K init t) = (nfiLambdaNeg η ε K ^ t) • nfiSubMode K init := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [nfiTrajectory_succ, nfiSubMode_nfiStep η ε hK, ih, smul_smul, pow_succ']

/-- Exact closed-form eigenvector decomposition for the global feature mean trajectory
$\mu_G^{(t)} = \lambda_1^t v_+ + \lambda_2^t v_-$. -/
theorem nfiTrajectory_snd_eq (η ε : ℝ) {K : ℕ} (hK : 0 < K) (init : E × E) (t : ℕ) :
    (nfiTrajectory η ε K init t).2 =
      (nfiLambdaPos η ε K ^ t) • nfiDomMode K init +
        (nfiLambdaNeg η ε K ^ t) • nfiSubMode K init := by
  rw [← nfiDomMode_add_nfiSubMode K (nfiTrajectory η ε K init t),
    nfiDomMode_nfiTrajectory η ε hK, nfiSubMode_nfiTrajectory η ε hK]

/-- Exact closed-form eigenvector decomposition for the global weight mean trajectory
$W_G^{(t)} = -\frac{1}{\sqrt{K}} \lambda_1^t v_+ + \frac{1}{\sqrt{K}} \lambda_2^t v_-$. -/
theorem nfiTrajectory_fst_eq (η ε : ℝ) {K : ℕ} (hK : 0 < K) (init : E × E) (t : ℕ) :
    (nfiTrajectory η ε K init t).1 =
      -((Real.sqrt (K : ℝ))⁻¹ * nfiLambdaPos η ε K ^ t) • nfiDomMode K init +
        ((Real.sqrt (K : ℝ))⁻¹ * nfiLambdaNeg η ε K ^ t) • nfiSubMode K init := by
  rw [fst_eq_of_nfiModes hK (nfiTrajectory η ε K init t),
    nfiDomMode_nfiTrajectory η ε hK, nfiSubMode_nfiTrajectory η ε hK,
    smul_smul, smul_smul, neg_mul]

/-! ### 3. Exponential Norm Growth, Anti-Parallel Alignment & Common Logit Divergence -/

theorem rescaled_nfiTrajectory_snd_eq {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) (t : ℕ) :
    (nfiLambdaPos η ε K ^ t)⁻¹ • (nfiTrajectory η ε K init t).2 =
      nfiDomMode K init +
        ((nfiLambdaNeg η ε K / nfiLambdaPos η ε K) ^ t) • nfiSubMode K init := by
  have hpos : nfiLambdaPos η ε K ≠ 0 := (nfiLambdaPos_pos hη hε hK).ne'
  rw [nfiTrajectory_snd_eq η ε hK, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero t hpos), one_smul, div_pow, inv_mul_eq_div]

theorem rescaled_nfiTrajectory_fst_eq {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) (t : ℕ) :
    (nfiLambdaPos η ε K ^ t)⁻¹ • (nfiTrajectory η ε K init t).1 =
      -(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init +
        ((Real.sqrt (K : ℝ))⁻¹ * (nfiLambdaNeg η ε K / nfiLambdaPos η ε K) ^ t) •
          nfiSubMode K init := by
  have hpos : nfiLambdaPos η ε K ≠ 0 := (nfiLambdaPos_pos hη hε hK).ne'
  rw [nfiTrajectory_fst_eq η ε hK, smul_add, smul_smul, smul_smul]
  have h1 : (nfiLambdaPos η ε K ^ t)⁻¹ * -((Real.sqrt (K : ℝ))⁻¹ * nfiLambdaPos η ε K ^ t) =
      -(Real.sqrt (K : ℝ))⁻¹ := by
    rw [mul_neg, ← mul_assoc, mul_comm (nfiLambdaPos η ε K ^ t)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero t hpos), mul_one]
  have h2 : (nfiLambdaPos η ε K ^ t)⁻¹ * ((Real.sqrt (K : ℝ))⁻¹ * nfiLambdaNeg η ε K ^ t) =
      (Real.sqrt (K : ℝ))⁻¹ * (nfiLambdaNeg η ε K / nfiLambdaPos η ε K) ^ t := by
    rw [div_pow]
    ring
  rw [h1, h2]

theorem tendsto_rescaled_nfiTrajectory_snd {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) :
    Filter.Tendsto
      (fun t : ℕ ↦ (nfiLambdaPos η ε K ^ t)⁻¹ • (nfiTrajectory η ε K init t).2)
      Filter.atTop (nhds (nfiDomMode K init)) := by
  simp_rw [rescaled_nfiTrajectory_snd_eq hη hε hK init]
  have hpow := tendsto_nfiLambdaNeg_div_nfiLambdaPos_pow hη hε hK
  have hsmul : Filter.Tendsto
      (fun t : ℕ ↦ ((nfiLambdaNeg η ε K / nfiLambdaPos η ε K) ^ t) • nfiSubMode K init)
      Filter.atTop (nhds ((0 : ℝ) • nfiSubMode K init)) :=
    hpow.smul_const (nfiSubMode K init)
  simpa using tendsto_const_nhds.add hsmul

theorem tendsto_rescaled_nfiTrajectory_fst {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) :
    Filter.Tendsto
      (fun t : ℕ ↦ (nfiLambdaPos η ε K ^ t)⁻¹ • (nfiTrajectory η ε K init t).1)
      Filter.atTop (nhds (-(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init)) := by
  simp_rw [rescaled_nfiTrajectory_fst_eq hη hε hK init]
  have hpow := (tendsto_nfiLambdaNeg_div_nfiLambdaPos_pow hη hε hK).const_mul
    (Real.sqrt (K : ℝ))⁻¹
  rw [mul_zero] at hpow
  have hsmul : Filter.Tendsto
      (fun t : ℕ ↦
        ((Real.sqrt (K : ℝ))⁻¹ * (nfiLambdaNeg η ε K / nfiLambdaPos η ε K) ^ t) •
          nfiSubMode K init)
      Filter.atTop (nhds ((0 : ℝ) • nfiSubMode K init)) :=
    hpow.smul_const (nfiSubMode K init)
  simpa using tendsto_const_nhds.add hsmul

/-- **Numerical Feature Inflation (Theorem 3.7, part 1)**: the norm of the global weight mean
$\|W_G^{(t)}\|$ grows exponentially at rate $(1 + \frac{\eta \epsilon}{\sqrt{K}})^t$ with
asymptotic proportionality constant $\frac{\|v_+\|}{\sqrt{K}}$. -/
theorem thm_nfc_weight_norm_growth {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) :
    Filter.Tendsto
      (fun t : ℕ ↦ ‖(nfiTrajectory η ε K init t).1‖ / (1 + η * ε / Real.sqrt (K : ℝ)) ^ t)
      Filter.atTop (nhds (‖nfiDomMode K init‖ / Real.sqrt (K : ℝ))) := by
  have hpos : 0 < nfiLambdaPos η ε K := nfiLambdaPos_pos hη hε hK
  have hsqrt : 0 ≤ Real.sqrt (K : ℝ) := Real.sqrt_nonneg (K : ℝ)
  have hlim := (tendsto_rescaled_nfiTrajectory_fst hη hε hK init).norm
  have hnorm_lim : ‖-(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init‖ =
      ‖nfiDomMode K init‖ / Real.sqrt (K : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_nonneg hsqrt, inv_mul_eq_div]
  rw [hnorm_lim] at hlim
  refine hlim.congr (fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hpos t), inv_mul_eq_div,
    nfiLambdaPos_def]

/-- **Numerical Feature Inflation (Theorem 3.7, part 2)**: the norm of the global feature mean
$\|\mu_G^{(t)}\|$ grows exponentially at rate $(1 + \frac{\eta \epsilon}{\sqrt{K}})^t$ with
asymptotic proportionality constant $\|v_+\|$. -/
theorem thm_nfc_feature_norm_growth {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) :
    Filter.Tendsto
      (fun t : ℕ ↦ ‖(nfiTrajectory η ε K init t).2‖ / (1 + η * ε / Real.sqrt (K : ℝ)) ^ t)
      Filter.atTop (nhds ‖nfiDomMode K init‖) := by
  have hpos : 0 < nfiLambdaPos η ε K := nfiLambdaPos_pos hη hε hK
  have hlim := (tendsto_rescaled_nfiTrajectory_snd hη hε hK init).norm
  refine hlim.congr (fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hpos t), inv_mul_eq_div,
    nfiLambdaPos_def]

/-- The asymptotic ratio $\|W_G^{(t)}\| / \|\mu_G^{(t)}\|$ converges to $\frac{1}{\sqrt{K}}$
whenever the dominant mode $v_+$ is nonzero. -/
theorem tendsto_nfiTrajectory_norm_ratio {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) {init : E × E}
    (hdom : nfiDomMode K init ≠ 0) :
    Filter.Tendsto
      (fun t : ℕ ↦ ‖(nfiTrajectory η ε K init t).1‖ / ‖(nfiTrajectory η ε K init t).2‖)
      Filter.atTop (nhds (Real.sqrt (K : ℝ))⁻¹) := by
  have hpos : 0 < nfiLambdaPos η ε K := nfiLambdaPos_pos hη hε hK
  have hndom : ‖nfiDomMode K init‖ ≠ 0 := norm_ne_zero_iff.mpr hdom
  have hdiv := (thm_nfc_weight_norm_growth hη hε hK init).div
    (thm_nfc_feature_norm_growth hη hε hK init) hndom
  have hlim : ‖nfiDomMode K init‖ / Real.sqrt (K : ℝ) / ‖nfiDomMode K init‖ =
      (Real.sqrt (K : ℝ))⁻¹ := by
    rw [div_right_comm, div_self hndom, one_div]
  rw [hlim] at hdiv
  refine hdiv.congr (fun t ↦ ?_)
  have hpow : (1 + η * ε / Real.sqrt (K : ℝ)) ^ t ≠ 0 := (pow_pos hpos t).ne'
  exact div_div_div_cancel_right₀ hpow _ _

theorem tendsto_nfiTrajectory_snd_norm_atTop {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) {init : E × E}
    (hdom : nfiDomMode K init ≠ 0) :
    Filter.Tendsto (fun t : ℕ ↦ ‖(nfiTrajectory η ε K init t).2‖)
      Filter.atTop Filter.atTop := by
  have h1 : 1 < 1 + η * ε / Real.sqrt (K : ℝ) := one_lt_nfiLambdaPos hη hε hK
  have hpos : 0 < 1 + η * ε / Real.sqrt (K : ℝ) := lt_trans zero_lt_one h1
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (1 + η * ε / Real.sqrt (K : ℝ)) ^ t)
      Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt h1
  have hndom : 0 < ‖nfiDomMode K init‖ := norm_pos_iff.mpr hdom
  have hprod := Filter.Tendsto.pos_mul_atTop hndom (thm_nfc_feature_norm_growth hη hε hK init) hpow
  refine hprod.congr (fun t ↦ ?_)
  exact div_mul_cancel₀ _ (pow_pos hpos t).ne'

theorem tendsto_nfiTrajectory_fst_norm_atTop {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) {init : E × E}
    (hdom : nfiDomMode K init ≠ 0) :
    Filter.Tendsto (fun t : ℕ ↦ ‖(nfiTrajectory η ε K init t).1‖)
      Filter.atTop Filter.atTop := by
  have h1 : 1 < 1 + η * ε / Real.sqrt (K : ℝ) := one_lt_nfiLambdaPos hη hε hK
  have hpos : 0 < 1 + η * ε / Real.sqrt (K : ℝ) := lt_trans zero_lt_one h1
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (1 + η * ε / Real.sqrt (K : ℝ)) ^ t)
      Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt h1
  have hndom : 0 < ‖nfiDomMode K init‖ / Real.sqrt (K : ℝ) :=
    div_pos (norm_pos_iff.mpr hdom) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK))
  have hprod := Filter.Tendsto.pos_mul_atTop hndom (thm_nfc_weight_norm_growth hη hε hK init) hpow
  refine hprod.congr (fun t ↦ ?_)
  exact div_mul_cancel₀ _ (pow_pos hpos t).ne'

/-- **Numerical Feature Inflation (Theorem 3.7, part 3)**: the global weight mean $W_G^{(t)}$ and
global feature mean $\mu_G^{(t)}$ align anti-parallel asymptotically,
$\lim_{t \to \infty} \cos(\angle(W_G^{(t)}, \mu_G^{(t)})) = -1$. -/
theorem thm_nfc_antiparallel_alignment {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) {init : E × E}
    (hdom : nfiDomMode K init ≠ 0) :
    Filter.Tendsto
      (fun t : ℕ ↦ Real.cos (InnerProductGeometry.angle
        (nfiTrajectory η ε K init t).1 (nfiTrajectory η ε K init t).2))
      Filter.atTop (nhds (-1)) := by
  have hpos : 0 < nfiLambdaPos η ε K := nfiLambdaPos_pos hη hε hK
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hneg_inv : -(Real.sqrt (K : ℝ))⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hsqrt_pos)
  have hu₀ : -(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init ≠ 0 := smul_ne_zero hneg_inv.ne hdom
  have hlim := tendsto_cos_angle
    (tendsto_rescaled_nfiTrajectory_fst hη hε hK init)
    (tendsto_rescaled_nfiTrajectory_snd hη hε hK init)
    hu₀ hdom
  have htarget :
      Real.cos (InnerProductGeometry.angle (-(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init)
        (nfiDomMode K init)) = -1 := by
    rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hneg_inv,
      InnerProductGeometry.angle_neg_self_of_ne_zero hdom, Real.cos_pi]
  rw [htarget] at hlim
  refine hlim.congr (fun t ↦ ?_)
  have hpow : 0 < (nfiLambdaPos η ε K ^ t)⁻¹ := inv_pos.mpr (pow_pos hpos t)
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hpow,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hpow]

/-- The rescaled common logit component $\lambda_1^{-2t} \langle W_G^{(t)}, \mu_G^{(t)} \rangle$
converges to $-\frac{\|v_+\|^2}{\sqrt{K}}$. -/
theorem tendsto_rescaled_common_logit {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) (init : E × E) :
    Filter.Tendsto
      (fun t : ℕ ↦
        ⟪(nfiTrajectory η ε K init t).1, (nfiTrajectory η ε K init t).2⟫ /
          (nfiLambdaPos η ε K ^ 2) ^ t)
      Filter.atTop (nhds (-(‖nfiDomMode K init‖ ^ 2 / Real.sqrt (K : ℝ)))) := by
  have hinner :
      Filter.Tendsto
        (fun t : ℕ ↦
          ⟪(nfiLambdaPos η ε K ^ t)⁻¹ • (nfiTrajectory η ε K init t).1,
            (nfiLambdaPos η ε K ^ t)⁻¹ • (nfiTrajectory η ε K init t).2⟫)
        Filter.atTop
        (nhds ⟪-(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init, nfiDomMode K init⟫) :=
    Filter.Tendsto.inner
      (tendsto_rescaled_nfiTrajectory_fst hη hε hK init)
      (tendsto_rescaled_nfiTrajectory_snd hη hε hK init)
  have htarget :
      ⟪-(Real.sqrt (K : ℝ))⁻¹ • nfiDomMode K init, nfiDomMode K init⟫ =
        -(‖nfiDomMode K init‖ ^ 2 / Real.sqrt (K : ℝ)) := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul, inv_mul_eq_div]
  rw [htarget] at hinner
  refine hinner.congr (fun t ↦ ?_)
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, ← sq,
    ← pow_mul, mul_comm t 2, pow_mul, inv_mul_eq_div]

/-- During Numerical Feature Inflation, the common logit component
$\langle W_G^{(t)}, \mu_G^{(t)} \rangle$ diverges to $-\infty$ (Appendix A.4 Eq. (12)). -/
theorem tendsto_common_logit_atBot {η ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hε : 0 < ε) (hK : 0 < K) {init : E × E}
    (hdom : nfiDomMode K init ≠ 0) :
    Filter.Tendsto
      (fun t : ℕ ↦ ⟪(nfiTrajectory η ε K init t).1, (nfiTrajectory η ε K init t).2⟫)
      Filter.atTop Filter.atBot := by
  have h1 : 1 < nfiLambdaPos η ε K := one_lt_nfiLambdaPos hη hε hK
  have hpos : 0 < nfiLambdaPos η ε K := nfiLambdaPos_pos hη hε hK
  have hsq_gt_one : 1 < nfiLambdaPos η ε K ^ 2 := by nlinarith
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (nfiLambdaPos η ε K ^ 2) ^ t)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hsq_gt_one
  have hc : -(‖nfiDomMode K init‖ ^ 2 / Real.sqrt (K : ℝ)) < 0 :=
    neg_neg_of_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hdom))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)))
  have hprod := Filter.Tendsto.neg_mul_atTop hc (tendsto_rescaled_common_logit hη hε hK init) hpow
  refine hprod.congr (fun t ↦ ?_)
  exact div_mul_cancel₀ _ (pow_pos (sq_pos_of_pos hpos) t).ne'

/-! ### 4. Feature Condensation toward $\mu_G$ & Architectural Decay Dichotomy -/

theorem norm_sq_par_add_perp {μG hPerp : E} (c : ℝ) (horth : ⟪hPerp, μG⟫ = 0) :
    ‖c • μG + hPerp‖ ^ 2 = ‖c • μG‖ ^ 2 + ‖hPerp‖ ^ 2 := by
  have horth' : ⟪c • μG, hPerp⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_comm hPerp μG, horth, mul_zero]
  rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_real horth']

/-- Explicit formula for `Real.cos (InnerProductGeometry.angle (c • μG + hPerp) μG)` in terms of
the perpendicular-to-parallel norm ratio `‖hPerp‖ / ‖c • μG‖`. -/
theorem cos_angle_par_add_perp {μG hPerp : E} {c : ℝ}
    (hμ : μG ≠ 0) (hc : 0 < c) (horth : ⟪hPerp, μG⟫ = 0) :
    Real.cos (InnerProductGeometry.angle (c • μG + hPerp) μG) =
      1 / Real.sqrt (1 + (‖hPerp‖ / ‖c • μG‖) ^ 2) := by
  have hnμ : 0 < ‖μG‖ := norm_pos_iff.mpr hμ
  have hnc : 0 < ‖c • μG‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_pos hc hnμ
  have hinner : ⟪c • μG + hPerp, μG⟫ = ‖c • μG‖ * ‖μG‖ := by
    rw [inner_add_left, horth, add_zero, real_inner_smul_left,
      real_inner_self_eq_norm_mul_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_assoc]
  have hnorm : ‖c • μG + hPerp‖ = ‖c • μG‖ * Real.sqrt (1 + (‖hPerp‖ / ‖c • μG‖) ^ 2) := by
    have hsq := norm_sq_par_add_perp c horth
    have hrew : ‖c • μG‖ ^ 2 + ‖hPerp‖ ^ 2 =
        ‖c • μG‖ ^ 2 * (1 + (‖hPerp‖ / ‖c • μG‖) ^ 2) := by
      rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hnc.ne')]
    rw [← Real.sqrt_sq (norm_nonneg (c • μG + hPerp)), hsq, hrew,
      Real.sqrt_mul (sq_nonneg ‖c • μG‖), Real.sqrt_sq hnc.le]
  rw [InnerProductGeometry.cos_angle, hinner, hnorm, mul_right_comm ‖c • μG‖ _ ‖μG‖,
    div_mul_eq_div_div, div_self (mul_ne_zero hnc.ne' hnμ.ne')]

/-- **Feature condensation toward the global mean** (Appendix C.3.3 Eq. (54)): when
`h_t = c_t • μ_G + h_⊥^{(t)}` with `c_t > 0`, `⟪h_⊥^{(t)}, μ_G⟫ = 0`, and
`‖h_⊥^{(t)}‖ / ‖c_t • μ_G‖ → 0`, we have `cos(∠(h_t, μ_G)) → 1`. -/
theorem tendsto_cos_angle_feature_condensation {μG : E} (hμ : μG ≠ 0)
    {c : ℕ → ℝ} (hc : ∀ t, 0 < c t) {hPerp : ℕ → E} (horth : ∀ t, ⟪hPerp t, μG⟫ = 0)
    (hratio : Filter.Tendsto (fun t : ℕ ↦ ‖hPerp t‖ / ‖c t • μG‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun t : ℕ ↦ Real.cos (InnerProductGeometry.angle (c t • μG + hPerp t) μG))
      Filter.atTop (nhds 1) := by
  simp_rw [fun t ↦ cos_angle_par_add_perp hμ (hc t) (horth t)]
  have hsq : Filter.Tendsto (fun t : ℕ ↦ (‖hPerp t‖ / ‖c t • μG‖) ^ 2)
      Filter.atTop (nhds (0 ^ 2)) := hratio.pow 2
  have hadd : Filter.Tendsto (fun t : ℕ ↦ 1 + (‖hPerp t‖ / ‖c t • μG‖) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsq
  have hsqrt : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (1 + (‖hPerp t‖ / ‖c t • μG‖) ^ 2))
      Filter.atTop (nhds 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hadd
    rwa [Real.sqrt_one] at hcomp
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt one_ne_zero
  rwa [div_one] at hdiv

/-- Time-varying accumulated inflation factor
$\prod_{t=0}^{T-1} (1 + \frac{\eta \epsilon(t)}{\sqrt{K}})$. -/
noncomputable def accumulatedGrowth (η : ℝ) (K : ℕ) (ε : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∏ t ∈ Finset.range T, (1 + η * ε t / Real.sqrt (K : ℝ))

theorem accumulatedGrowth_def (η : ℝ) (K : ℕ) (ε : ℕ → ℝ) (T : ℕ) :
    accumulatedGrowth η K ε T =
      ∏ t ∈ Finset.range T, (1 + η * ε t / Real.sqrt (K : ℝ)) := by rfl

@[simp, grind =]
theorem accumulatedGrowth_zero (η : ℝ) (K : ℕ) (ε : ℕ → ℝ) :
    accumulatedGrowth η K ε 0 = 1 := by
  simp [accumulatedGrowth]

theorem accumulatedGrowth_succ (η : ℝ) (K : ℕ) (ε : ℕ → ℝ) (T : ℕ) :
    accumulatedGrowth η K ε (T + 1) =
      accumulatedGrowth η K ε T * (1 + η * ε T / Real.sqrt (K : ℝ)) := by
  rw [accumulatedGrowth, Finset.prod_range_succ, ← accumulatedGrowth]

@[simp]
theorem accumulatedGrowth_const (η ε₀ : ℝ) (K T : ℕ) :
    accumulatedGrowth η K (fun _ ↦ ε₀) T = nfiLambdaPos η ε₀ K ^ T := by
  simp [accumulatedGrowth, nfiLambdaPos]

theorem accumulatedGrowth_le_exp_sum (η : ℝ) (K : ℕ) (ε : ℕ → ℝ) (T : ℕ)
    (hη : 0 ≤ η) (hε : ∀ t, 0 ≤ ε t) :
    accumulatedGrowth η K ε T ≤
      Real.exp ((η / Real.sqrt (K : ℝ)) * ∑ t ∈ Finset.range T, ε t) := by
  rw [accumulatedGrowth, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have := hε t
    positivity
  · have hrew : η / Real.sqrt (K : ℝ) * ε t = η * ε t / Real.sqrt (K : ℝ) :=
      div_mul_eq_mul_div η (Real.sqrt (K : ℝ)) (ε t)
    rw [hrew, add_comm]
    exact Real.add_one_le_exp _

theorem prod_one_add_inv_succ (T : ℕ) :
    ∏ t ∈ Finset.range T, (1 + 1 / ((t : ℝ) + 1)) = (T : ℝ) + 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.prod_range_succ, ih]
    have hpos : (T : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    calc
      ((T : ℝ) + 1) * (1 + 1 / ((T : ℝ) + 1)) = ((T : ℝ) + 1) + 1 := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hpos]
      _ = (T : ℝ) + 1 + 1 := rfl

theorem one_add_nat_div_le_pow (t m : ℕ) :
    1 + (m : ℝ) / ((t : ℝ) + 1) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have hpow : (1 : ℝ) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ m := one_le_pow₀ (by linarith)
    have hmul : 1 / ((t : ℝ) + 1) ≤ (1 + 1 / ((t : ℝ) + 1)) ^ m * (1 / ((t : ℝ) + 1)) :=
      le_mul_of_one_le_left hx hpow
    calc
      1 + ((m + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)
          = (1 + (m : ℝ) / ((t : ℝ) + 1)) + 1 / ((t : ℝ) + 1) := by
            push_cast
            ring
      _ ≤ (1 + 1 / ((t : ℝ) + 1)) ^ m +
            (1 + 1 / ((t : ℝ) + 1)) ^ m * (1 / ((t : ℝ) + 1)) :=
            add_le_add ih hmul
      _ = (1 + 1 / ((t : ℝ) + 1)) ^ (m + 1) := by
            rw [pow_succ, mul_add, mul_one]

/-- Polynomial accumulated growth bound under $O(1/(t+1))$ decay of $\epsilon(t)$
(Section 4.1): when $0 \le \epsilon(t) \le \frac{m \sqrt{K}}{\eta (t+1)}$, the cumulative product
over $T$ steps is bounded by $(T + 1)^m$. -/
theorem accumulatedGrowth_inv_decay_le_pow {η : ℝ} {K : ℕ} {ε : ℕ → ℝ} (m T : ℕ)
    (hη : 0 < η) (hK : 0 < K) (hε_nonneg : ∀ t, 0 ≤ ε t)
    (hε_le : ∀ t, ε t ≤ (m : ℝ) * Real.sqrt (K : ℝ) / (η * ((t : ℝ) + 1))) :
    accumulatedGrowth η K ε T ≤ ((T : ℝ) + 1) ^ m := by
  have hsqrt : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  calc
    accumulatedGrowth η K ε T
        ≤ ∏ t ∈ Finset.range T, (1 + 1 / ((t : ℝ) + 1)) ^ m := by
          rw [accumulatedGrowth]
          refine Finset.prod_le_prod₀ (fun t _ ↦ ?_) (fun t _ ↦ ?_)
          · have := hε_nonneg t
            positivity
          · have hstep : η * ε t / Real.sqrt (K : ℝ) ≤ (m : ℝ) / ((t : ℝ) + 1) := by
              have h1 := mul_le_mul_of_nonneg_left (hε_le t) hη.le
              have h2 := div_le_div_of_nonneg_right h1 hsqrt.le
              refine h2.trans_eq ?_
              have hηne : η ≠ 0 := hη.ne'
              have hsqrtne : Real.sqrt (K : ℝ) ≠ 0 := hsqrt.ne'
              field_simp
            linarith [one_add_nat_div_le_pow t m]
    _ = (∏ t ∈ Finset.range T, (1 + 1 / ((t : ℝ) + 1))) ^ m := Finset.prod_pow _ _ _
    _ = ((T : ℝ) + 1) ^ m := by rw [prod_one_add_inv_succ]

/-- Pointwise growth bound for $O(1/t)$ decay (Section 4.1): for $c \ge 0$ and $t \ge 1$,
$(1 + c / t)^t \le \exp(c)$. -/
theorem one_add_div_pow_le_exp {c : ℝ} (hc : 0 ≤ c) {t : ℕ} (ht : 0 < t) :
    (1 + c / (t : ℝ)) ^ t ≤ Real.exp c := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hstep : 1 + c / (t : ℝ) ≤ Real.exp (c / (t : ℝ)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    (1 + c / (t : ℝ)) ^ t ≤ (Real.exp (c / (t : ℝ))) ^ t :=
      pow_le_pow_left₀ (by positivity) hstep t
    _ = Real.exp ((t : ℝ) * (c / (t : ℝ))) := (Real.exp_nat_mul _ t).symm
    _ = Real.exp c := by rw [mul_div_cancel₀ _ htpos.ne']

/-- Pointwise polynomial growth bound for $O(\log t / t)$ decay (Section 4.1): for $c \ge 0$ and
$t \ge 1$, $(1 + c \log t / t)^t \le t^c$. -/
theorem one_add_log_div_pow_le_rpow {c : ℝ} (hc : 0 ≤ c) {t : ℕ} (ht : 1 ≤ t) :
    (1 + c * Real.log (t : ℝ) / (t : ℝ)) ^ t ≤ (t : ℝ) ^ c := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hle := one_add_div_pow_le_exp (mul_nonneg hc hlog) (show 0 < t by omega)
  rw [Real.rpow_def_of_pos htpos, mul_comm (Real.log (t : ℝ)) c]
  exact hle

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness in `EuclideanSpace ℝ (Fin 3)` -/

/-- Concrete initial state `(0, globalMean (orthantClassMeans3 3))` in
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`, directly matching a 3-class ReLU network
entering Softmax Collapse from `W_G^(0) = 0`. -/
noncomputable def witnessInitState :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (0, globalMean (orthantClassMeans3 3))

theorem nfiDomMode_witnessInitState_ne_zero :
    nfiDomMode 3 witnessInitState ≠ 0 :=
  nfiDomMode_zero_fst_ne_zero (globalMean_orthantClassMeans3_ne_zero (by norm_num))

/-- Concrete intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 3)` with `K = 3`,
`η = 10⁻³`, `ε = 10⁻⁷`, initialized from `(0, globalMean (orthantClassMeans3 3))`. -/
theorem witness_thm_nfc_euclidean3 :
    let η : ℝ := (10 : ℝ)⁻¹ ^ 3
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 7
    let K : ℕ := 3
    0 < ‖nfiDomMode K witnessInitState‖ ∧
      Filter.Tendsto
        (fun t : ℕ ↦
          ‖(nfiTrajectory η ε K witnessInitState t).1‖ /
            (1 + η * ε / Real.sqrt (K : ℝ)) ^ t)
        Filter.atTop (nhds (‖nfiDomMode K witnessInitState‖ / Real.sqrt (K : ℝ))) ∧
      Filter.Tendsto
        (fun t : ℕ ↦
          ‖(nfiTrajectory η ε K witnessInitState t).2‖ /
            (1 + η * ε / Real.sqrt (K : ℝ)) ^ t)
        Filter.atTop (nhds ‖nfiDomMode K witnessInitState‖) ∧
      Filter.Tendsto
        (fun t : ℕ ↦
          Real.cos (InnerProductGeometry.angle
            (nfiTrajectory η ε K witnessInitState t).1
            (nfiTrajectory η ε K witnessInitState t).2))
        Filter.atTop (nhds (-1)) ∧
      Filter.Tendsto
        (fun t : ℕ ↦
          ⟪(nfiTrajectory η ε K witnessInitState t).1,
            (nfiTrajectory η ε K witnessInitState t).2⟫)
        Filter.atTop Filter.atBot := by
  have hη : 0 < ((10 : ℝ)⁻¹ ^ 3 : ℝ) := by positivity
  have hε : 0 < ((10 : ℝ)⁻¹ ^ 7 : ℝ) := by positivity
  have hK : 0 < (3 : ℕ) := by decide
  have hdom : nfiDomMode 3 witnessInitState ≠ 0 := nfiDomMode_witnessInitState_ne_zero
  exact ⟨norm_pos_iff.mpr hdom,
    thm_nfc_weight_norm_growth hη hε hK witnessInitState,
    thm_nfc_feature_norm_growth hη hε hK witnessInitState,
    thm_nfc_antiparallel_alignment hη hε hK hdom,
    tendsto_common_logit_atBot hη hε hK hdom⟩

end Papers.arxiv_2605_06152

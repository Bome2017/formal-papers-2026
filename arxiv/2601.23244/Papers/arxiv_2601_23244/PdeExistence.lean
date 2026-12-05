module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2601_23244.PdeExistenceHelpers
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation

/-!
# Local Classical Existence for the High-Resolution PDHG PDE System

Formalization of the local-in-time classical well-posedness component of Theorem 3 in Section 3.1
(`Geodesic_Approximation_Final.tex`, lines 436–448): when $\nabla\varphi$ is globally Lipschitz
and $(\lambda_0, \gamma_0)$ satisfy the sharp $0$th-order parabolic corner compatibility
conditions $\ddot{\gamma}_0(0) = (1 - \alpha\varepsilon)\lambda_0(0)\nabla\varphi(p)$ and
$\ddot{\gamma}_0(1) = (1 - \alpha\varepsilon)\lambda_0(1)\nabla\varphi(q)$, there exists $T > 0$
and a classical solution $(\lambda, \gamma)$ to the high-resolution PDHG PDE system on
$[0, T] \times [0, 1]$ attaining $(\lambda_0, \gamma_0)$ at $s = 0$.

## Main declarations

- `Papers.arxiv_2601_23244.pdhgPde_local_step_on_set`: local-in-time PDHG PDE existence step on
  a set $U \subseteq \mathbb{R}^3$ with explicit step size $T$ and propagated terminal bounds and
  corner compatibility at $s = T$.
- `Papers.arxiv_2601_23244.pdhgPde_exists_local_classical`: local-in-time classical existence
  for the high-resolution PDHG PDE system via boundary-lifting, odd $2$-periodic reflection, the
  Cauchy and Duhamel heat potentials, and Banach's contraction mapping theorem on
  $C_b([0, T] \times \mathbb{R})$.
- `Papers.arxiv_2601_23244.pdhgPde_exists_local_classical_sphere_witness`: unconditional
  instantiation on the unit sphere $\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$ between orthogonal
  standard basis endpoints.
- `Papers.arxiv_2601_23244.pdhgPde_exists_local_classical_nonzero_dual_witness`: unconditional
  instantiation with nonzero boundary dual multiplier $\lambda_0 \equiv 1$ and matching quadratic
  initial curve on the horizontal plane $\varphi(x) = \langle e_2, x \rangle$.
-/

public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction Convolution InnerProductSpace Laplacian NNReal
  RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private abbrev PdhgDom (T : ℝ) := Set.Icc (0 : ℝ) T × ℝ
private abbrev PdhgSpace (T : ℝ) := PdhgDom T →ᵇ (ℝ × ℝ³)

private noncomputable def pdhgLiftVec (ε α a : ℝ) (v : ℝ³) (s : ℝ) : ℝ³ :=
  ((1 - α * ε) * (Real.exp (-ε * s) * a)) • v

private lemma continuous_pdhgLiftVec (ε α a : ℝ) (v : ℝ³) :
    Continuous (pdhgLiftVec ε α a v) :=
  ((continuous_const.mul ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul continuous_const)).smul continuous_const)

private lemma hasDerivAt_pdhgLiftVec (ε α a : ℝ) (v : ℝ³) (s : ℝ) :
    HasDerivAt (pdhgLiftVec ε α a v) (-ε • pdhgLiftVec ε α a v s) s := by
  have h1 := (((hasDerivAt_id s).const_mul (-ε)).exp.mul_const a).const_mul (1 - α * ε)
  have hd : HasDerivAt (fun s' ↦ (1 - α * ε) * (Real.exp (-ε * s') * a))
      ((1 - α * ε) * ((-ε * Real.exp (-ε * s)) * a)) s :=
    h1.congr_deriv (by simp only [id_eq]; ring)
  refine (hd.smul_const v).congr_deriv ?_
  simp only [pdhgLiftVec, smul_smul]; congr 1; ring

private lemma norm_pdhgLiftVec_le {ε α a M : ℝ} (ha : |a| ≤ M) (v : ℝ³) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖pdhgLiftVec ε α a v s‖ ≤ |1 - α * ε| * Real.exp |ε| * (M * ‖v‖) := by
  rw [pdhgLiftVec, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-ε * s) ≤ Real.exp |ε| := by
    simpa using exp_neg_mul_le_exp_abs_mul (ε := ε) (T := 1) hs.1 hs.2
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul hexp ha (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg (1 - α * ε))
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans_eq (by ring)

private structure PdhgCtx where
  φ : ℝ³ → ℝ
  K : NNReal
  ε : ℝ
  α : ℝ
  p : ℝ³
  q : ℝ³
  U : Set ℝ³
  hφ : Differentiable ℝ φ
  hgrad_lip : LipschitzWith K (gradient φ)
  hφp : φ p = 0
  hφq : φ q = 0
  lam₀ : ℝ → ℝ
  L₀ : NNReal
  hlam₀_lip : LipschitzOnWith L₀ lam₀ (Set.Icc 0 1)
  γ₀ : ℝ → ℝ³
  hγ₀_C2 : ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1)
  hγ₀_0 : γ₀ 0 = p
  hγ₀_1 : γ₀ 1 = q
  hcompat0 : curveAccel γ₀ 0 = ((1 - α * ε) * lam₀ 0) • gradient φ p
  hcompat1 : curveAccel γ₀ 1 = ((1 - α * ε) * lam₀ 1) • gradient φ q
  M_lam₀ : ℝ
  M_w₀ : ℝ
  M_g : ℝ
  M_φ : ℝ
  hM_lam₀_nn : 0 ≤ M_lam₀
  hlam₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam₀ t| ≤ M_lam₀
  hw₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ‖γ₀ t - lineInitCurve p q t -
      primalBoundaryLift (pdhgLiftVec ε α (lam₀ 0) (gradient φ p))
        (pdhgLiftVec ε α (lam₀ 1) (gradient φ q)) 0 t‖ ≤ M_w₀
  hM_w₀_nn : 0 ≤ M_w₀
  hM_g_nn : 0 ≤ M_g
  hM_φ_nn : 0 ≤ M_φ
  hmem_U : ∀ {v : ℝ³} {r x : ℝ}, ‖v‖ ≤ M_w₀ + 1 / 2 →
    r ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 →
    v + lineInitCurve p q x +
      primalBoundaryLift (pdhgLiftVec ε α (lam₀ 0) (gradient φ p))
        (pdhgLiftVec ε α (lam₀ 1) (gradient φ q)) r x ∈ U
  hM_g : ∀ z ∈ U, ‖gradient φ z‖ ≤ M_g
  hφ_lip_U : LipschitzOnWith M_g.toNNReal φ U
  hM_φ : ∀ z ∈ U, |φ z| ≤ M_φ

namespace PdhgCtx

private noncomputable def a₀ (c : PdhgCtx) : ℝ := c.lam₀ 0
private noncomputable def a₁ (c : PdhgCtx) : ℝ := c.lam₀ 1
private noncomputable def g₀ (c : PdhgCtx) : ℝ → ℝ³ :=
  pdhgLiftVec c.ε c.α c.a₀ (gradient c.φ c.p)
private noncomputable def g₁ (c : PdhgCtx) : ℝ → ℝ³ :=
  pdhgLiftVec c.ε c.α c.a₁ (gradient c.φ c.q)
private noncomputable def R₁ (c : PdhgCtx) : ℝ := 2 * c.M_lam₀ + 1 / 2
private noncomputable def R₂ (c : PdhgCtx) : ℝ := c.M_w₀ + 1 / 2
private noncomputable def C_c (c : PdhgCtx) : ℝ := |1 - c.α * c.ε| * c.R₁ + |c.α| * c.M_φ
private noncomputable def M_g01 (c : PdhgCtx) : ℝ :=
  |1 - c.α * c.ε| * Real.exp |c.ε| *
    (c.M_lam₀ * ‖gradient c.φ c.p‖ + c.M_lam₀ * ‖gradient c.φ c.q‖)
private noncomputable def M_F (c : PdhgCtx) : ℝ := c.C_c * c.M_g + c.M_g01 * (1 + |c.ε|)
private noncomputable def L_F (c : PdhgCtx) : ℝ :=
  (|1 - c.α * c.ε| + |c.α| * c.M_g) * c.M_g + c.C_c * (c.K : ℝ)
private noncomputable def T (c : PdhgCtx) : ℝ :=
  min 1 (min (1 / (2 * (|c.ε| + 1))) (min (1 / (16 * (|c.ε| * c.M_lam₀ + 1)))
    (min (1 / (4 * (Real.exp |c.ε| * c.M_φ + 1))) (min (1 / (2 * (c.M_F + 1)))
      (min (1 / (2 * (Real.exp |c.ε| * c.M_g + 1))) (1 / (2 * (c.L_F + 1))))))))

private lemma ha₀ (c : PdhgCtx) : |c.a₀| ≤ c.M_lam₀ := c.hlam₀_bdd 0 ⟨le_rfl, zero_le_one⟩
private lemma ha₁ (c : PdhgCtx) : |c.a₁| ≤ c.M_lam₀ := c.hlam₀_bdd 1 ⟨zero_le_one, le_rfl⟩
private lemma hR₁_nn (c : PdhgCtx) : 0 ≤ c.R₁ := by dsimp [R₁]; linarith [c.hM_lam₀_nn]
private lemma hR₂_nn (c : PdhgCtx) : 0 ≤ c.R₂ := by dsimp [R₂]; linarith [c.hM_w₀_nn]
private lemma hC_c_nn (c : PdhgCtx) : 0 ≤ c.C_c :=
  add_nonneg (mul_nonneg (abs_nonneg _) c.hR₁_nn) (mul_nonneg (abs_nonneg _) c.hM_φ_nn)
private lemma hM_g01_nn (c : PdhgCtx) : 0 ≤ c.M_g01 :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (add_nonneg (mul_nonneg c.hM_lam₀_nn (norm_nonneg _))
      (mul_nonneg c.hM_lam₀_nn (norm_nonneg _)))
private lemma hM_F_nn (c : PdhgCtx) : 0 ≤ c.M_F :=
  add_nonneg (mul_nonneg c.hC_c_nn c.hM_g_nn)
    (mul_nonneg c.hM_g01_nn (add_nonneg zero_le_one (abs_nonneg _)))
private lemma hL_F_nn (c : PdhgCtx) : 0 ≤ c.L_F :=
  add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) c.hM_g_nn)) c.hM_g_nn) (mul_nonneg c.hC_c_nn c.K.coe_nonneg)

private lemma hT_bounds (c : PdhgCtx) :
    0 < c.T ∧ c.T ≤ 1 ∧
      Real.exp (|c.ε| * c.T) * (2 * c.M_lam₀) ≤ 2 * c.M_lam₀ + 1 / 4 ∧
      Real.exp (|c.ε| * c.T) * c.M_lam₀ ≤ c.M_lam₀ + 1 / 4 ∧
      c.T * Real.exp |c.ε| * c.M_φ ≤ 1 / 4 ∧ c.M_F * c.T ≤ 1 / 2 ∧
      c.T * Real.exp |c.ε| * c.M_g ≤ 1 / 2 ∧ c.L_F * c.T ≤ 1 / 2 :=
  pdhgPde_choose_T_explicit c.ε c.M_lam₀ c.M_φ c.M_F c.M_g c.L_F
    c.hM_lam₀_nn c.hM_φ_nn c.hM_F_nn c.hM_g_nn c.hL_F_nn

private lemma hT_pos (c : PdhgCtx) : 0 < c.T := c.hT_bounds.1
private lemma hT_le_one (c : PdhgCtx) : c.T ≤ 1 := c.hT_bounds.2.1
private noncomputable def π (c : PdhgCtx) : ℝ → Set.Icc (0 : ℝ) c.T :=
  Set.projIcc 0 c.T c.hT_pos.le
private lemma π_mem_Icc_one (c : PdhgCtx) (r : ℝ) : (c.π r : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(c.π r).2.1, (c.π r).2.2.trans c.hT_le_one⟩
private lemma π_eq_mem (c : PdhgCtx) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) c.T) :
    c.π s = ⟨s, hs⟩ := Set.projIcc_of_mem c.hT_pos.le hs

end PdhgCtx

private lemma norm_g₀₁_sum_le (c : PdhgCtx) (r : ℝ) :
    ‖c.g₀ (c.π r : ℝ)‖ + ‖c.g₁ (c.π r : ℝ)‖ ≤ c.M_g01 := by
  have h0 : ‖c.g₀ (c.π r : ℝ)‖ ≤
      |1 - c.α * c.ε| * Real.exp |c.ε| * (c.M_lam₀ * ‖gradient c.φ c.p‖) :=
    norm_pdhgLiftVec_le (ε := c.ε) (α := c.α) c.ha₀ (gradient c.φ c.p) (c.π_mem_Icc_one r)
  have h1 : ‖c.g₁ (c.π r : ℝ)‖ ≤
      |1 - c.α * c.ε| * Real.exp |c.ε| * (c.M_lam₀ * ‖gradient c.φ c.q‖) :=
    norm_pdhgLiftVec_le (ε := c.ε) (α := c.α) c.ha₁ (gradient c.φ c.q) (c.π_mem_Icc_one r)
  dsimp only [PdhgCtx.M_g01]; linarith

private def pdhgBallSet (c : PdhgCtx) : Set (PdhgSpace c.T) :=
  {u | (∀ z, |(u z).1| ≤ c.R₁) ∧ (∀ z, ‖(u z).2‖ ≤ c.R₂) ∧
    (∀ (s : Set.Icc (0 : ℝ) c.T) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |(u (s, x)).1 + dualBoundaryLift c.ε c.a₀ c.a₁ (s : ℝ) x| ≤ c.M_lam₀ + 1 / 2) ∧
    ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), u (s, -t) = -u (s, t) ∧ u (s, t + 2) = u (s, t)}

private lemma pdhgBallSet_isClosed (c : PdhgCtx) : IsClosed (pdhgBallSet c) := by
  unfold pdhgBallSet
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun z ↦ isClosed_le (continuous_abs.comp (continuous_fst.comp
      (continuous_eval_const z))) continuous_const).inter
    ((isClosed_iInter fun z ↦ isClosed_le (continuous_norm.comp (continuous_snd.comp
      (continuous_eval_const z))) continuous_const).inter
    ((isClosed_iInter fun s ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_le
      (continuous_abs.comp ((continuous_fst.comp (continuous_eval_const (s, x))).add
        continuous_const)) continuous_const).inter
    (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      (isClosed_eq (continuous_eval_const (s, -t)) (continuous_eval_const (s, t)).neg).inter
        (isClosed_eq (continuous_eval_const (s, t + 2)) (continuous_eval_const (s, t))))))

private lemma zero_mem_pdhgBallSet (c : PdhgCtx) : (0 : PdhgSpace c.T) ∈ pdhgBallSet c := by
  refine ⟨fun _ ↦ by simpa using c.hR₁_nn, fun _ ↦ by simpa using c.hR₂_nn, fun s x hx ↦ ?_,
    fun _ _ ↦ by simp⟩
  rw [FunLike.coe_zero, Pi.zero_apply, Prod.fst_zero, zero_add]
  have h1 := abs_dualBoundaryLift_le (ε := c.ε) c.ha₀ c.ha₁ (s : ℝ) hx
  have h2 := exp_neg_mul_le_exp_abs_mul (ε := c.ε) s.2.1 s.2.2
  calc |dualBoundaryLift c.ε c.a₀ c.a₁ (s : ℝ) x| ≤ Real.exp (-c.ε * (s : ℝ)) * c.M_lam₀ := h1
    _ ≤ Real.exp (|c.ε| * c.T) * c.M_lam₀ := mul_le_mul_of_nonneg_right h2 c.hM_lam₀_nn
    _ ≤ c.M_lam₀ + 1 / 4 := c.hT_bounds.2.2.2.1
    _ ≤ c.M_lam₀ + 1 / 2 := by linarith

private lemma pdhgBallSet_ends (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c)
    (s : Set.Icc (0 : ℝ) c.T) : u (s, 0) = 0 ∧ u (s, 1) = 0 := by
  have hzero : ∀ x : ℝ × ℝ³, x = -x → x = 0 := fun x hx ↦ by
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [hx]; exact add_neg_cancel x
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨hzero _ (by simpa using (hu.2.2.2 s 0).1), hzero _ ?_⟩
  have h1 : u (s, 1) = u (s, -1) := by have h := (hu.2.2.2 s (-1)).2; norm_num at h; exact h
  have h2 := (hu.2.2.2 s 1).1; rwa [← h1] at h2

private lemma pdhgBallSet_ends_pi (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c)
    (r : ℝ) : (u (c.π r, 0)).1 = 0 ∧ (u (c.π r, 0)).2 = 0 ∧
      (u (c.π r, 1)).1 = 0 ∧ (u (c.π r, 1)).2 = 0 :=
  ⟨congrArg Prod.fst (pdhgBallSet_ends c hu (c.π r)).1,
    congrArg Prod.snd (pdhgBallSet_ends c hu (c.π r)).1,
    congrArg Prod.fst (pdhgBallSet_ends c hu (c.π r)).2,
    congrArg Prod.snd (pdhgBallSet_ends c hu (c.π r)).2⟩

private lemma lipschitzWith_lineInitCurve (p q : ℝ³) :
    LipschitzWith (‖q - p‖).toNNReal (lineInitCurve p q) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have h : lineInitCurve p q x - lineInitCurve p q y = (x - y) • (q - p) := by
    simp only [lineInitCurve_apply]; module
  rw [h, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) (norm_nonneg _)).trans_eq
    (mul_comm _ _)

private noncomputable def pdhgFullDual (c : PdhgCtx) (u : PdhgSpace c.T) (r x : ℝ) : ℝ :=
  (u (c.π r, x)).1 + dualBoundaryLift c.ε c.a₀ c.a₁ (c.π r : ℝ) x

private noncomputable def pdhgFullCurve (c : PdhgCtx) (u : PdhgSpace c.T) (r x : ℝ) : ℝ³ :=
  (u (c.π r, x)).2 + lineInitCurve c.p c.q x + primalBoundaryLift c.g₀ c.g₁ (c.π r : ℝ) x

private noncomputable def pdhgExtraForce (c : PdhgCtx) (s x : ℝ) : ℝ³ :=
  (1 - x + c.ε * psi0 x) • c.g₀ s + (x + c.ε * psi1 x) • c.g₁ s

private noncomputable def pdhgPhi (c : PdhgCtx) (u : PdhgSpace c.T) (r t : ℝ) : ℝ :=
  oddTwoPeriodic (fun x ↦ c.φ (pdhgFullCurve c u r x)) t

private noncomputable def pdhgForce (c : PdhgCtx) (u : PdhgSpace c.T) (r t : ℝ) : ℝ³ :=
  oddTwoPeriodic (fun x ↦
    -((1 - c.α * c.ε) * pdhgFullDual c u r x + c.α * c.φ (pdhgFullCurve c u r x)) •
      gradient c.φ (pdhgFullCurve c u r x) + pdhgExtraForce c (c.π r : ℝ) x) t

private lemma pdhgFullCurve_mem_U (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c)
    (r : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : pdhgFullCurve c u r x ∈ c.U :=
  c.hmem_U (hu.2.1 (c.π r, x)) (c.π_mem_Icc_one r) hx

private lemma pdhgFullDual_le_R₁ (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c)
    (r : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |pdhgFullDual c u r x| ≤ c.R₁ := by
  have h := hu.2.2.1 (c.π r) x hx
  change |pdhgFullDual c u r x| ≤ c.M_lam₀ + 1 / 2 at h
  have hr₁ : c.R₁ = 2 * c.M_lam₀ + 1 / 2 := rfl
  linarith [c.hM_lam₀_nn]

private lemma pdhgFullCurve_ends (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c)
    (r : ℝ) : pdhgFullCurve c u r 0 = c.p ∧ pdhgFullCurve c u r 1 = c.q := by
  obtain ⟨_, h20, _, h21⟩ := pdhgBallSet_ends_pi c hu r
  exact ⟨by simp [pdhgFullCurve, h20, primalBoundaryLift_zero],
    by simp [pdhgFullCurve, h21, primalBoundaryLift_one]⟩

private lemma pdhgPhi_ends (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c) (r : ℝ) :
    c.φ (pdhgFullCurve c u r 0) = 0 ∧ c.φ (pdhgFullCurve c u r 1) = 0 := by
  obtain ⟨h0, h1⟩ := pdhgFullCurve_ends c hu r
  exact ⟨by rw [h0, c.hφp], by rw [h1, c.hφq]⟩

private lemma pdhgForce_ends (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c) (r : ℝ) :
    (-((1 - c.α * c.ε) * pdhgFullDual c u r 0 + c.α * c.φ (pdhgFullCurve c u r 0)) •
        gradient c.φ (pdhgFullCurve c u r 0) + pdhgExtraForce c (c.π r : ℝ) 0 = 0) ∧
      (-((1 - c.α * c.ε) * pdhgFullDual c u r 1 + c.α * c.φ (pdhgFullCurve c u r 1)) •
        gradient c.φ (pdhgFullCurve c u r 1) + pdhgExtraForce c (c.π r : ℝ) 1 = 0) := by
  obtain ⟨h10, _, h11, _⟩ := pdhgBallSet_ends_pi c hu r
  obtain ⟨hc0, hc1⟩ := pdhgFullCurve_ends c hu r
  have hd0 : pdhgFullDual c u r 0 = Real.exp (-c.ε * (c.π r : ℝ)) * c.a₀ := by
    simp [pdhgFullDual, h10, dualBoundaryLift_zero_t]
  have hd1 : pdhgFullDual c u r 1 = Real.exp (-c.ε * (c.π r : ℝ)) * c.a₁ := by
    simp [pdhgFullDual, h11, dualBoundaryLift_one_t]
  exact ⟨by rw [hc0, c.hφp, hd0]; simp [pdhgExtraForce, psi0_zero, psi1_zero, PdhgCtx.g₀,
    pdhgLiftVec],
    by rw [hc1, c.hφq, hd1]; simp [pdhgExtraForce, psi0_one, psi1_one, PdhgCtx.g₁, pdhgLiftVec]⟩

private lemma continuous_pdhgFullCurve (c : PdhgCtx) (u : PdhgSpace c.T) :
    Continuous (fun q' : ℝ × ℝ ↦ pdhgFullCurve c u q'.1 q'.2) := by
  have hπ : Continuous (fun q' : ℝ × ℝ ↦ (c.π q'.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  exact ((continuous_snd.comp (u.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))).add
      (((continuous_const.sub continuous_snd).smul continuous_const).add
        (continuous_snd.smul continuous_const))).add
      ((continuous_primalBoundaryLift (continuous_pdhgLiftVec _ _ _ _)
        (continuous_pdhgLiftVec _ _ _ _)).comp (hπ.prodMk continuous_snd))

private lemma pdhgPhi_prop (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c) :
    Continuous (Function.uncurry (pdhgPhi c u)) ∧ (∀ r t, |pdhgPhi c u r t| ≤ c.M_φ) ∧
      (∀ r t, pdhgPhi c u r (-t) = -pdhgPhi c u r t) ∧
      (∀ r t, pdhgPhi c u r (t + 2) = pdhgPhi c u r t) := by
  refine ⟨continuous_oddTwoPeriodic_param (X := ℝ) (F := ℝ)
      (G := fun r x ↦ c.φ (pdhgFullCurve c u r x))
      (c.hφ.continuous.comp (continuous_pdhgFullCurve c u))
      (fun r ↦ (pdhgPhi_ends c hu r).1) (fun r ↦ (pdhgPhi_ends c hu r).2),
    fun r t ↦ ?_,
    fun r t ↦ oddTwoPeriodic_neg (pdhgPhi_ends c hu r).1 (pdhgPhi_ends c hu r).2 t,
    fun r t ↦ oddTwoPeriodic_add_two _ t⟩
  rw [← Real.norm_eq_abs]
  exact norm_oddTwoPeriodic_le (F := ℝ) (fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact c.hM_φ _ (pdhgFullCurve_mem_U c hu r hx)) t

private lemma pdhgForce_prop (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c) :
    Continuous (Function.uncurry (pdhgForce c u)) ∧ (∀ r t, ‖pdhgForce c u r t‖ ≤ c.M_F) ∧
      (∀ r t, pdhgForce c u r (-t) = -pdhgForce c u r t) ∧
      (∀ r t, pdhgForce c u r (t + 2) = pdhgForce c u r t) := by
  have hπ : Continuous (fun q' : ℝ × ℝ ↦ (c.π q'.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hγ_cont := continuous_pdhgFullCurve c u
  have hlam_cont : Continuous (fun q' : ℝ × ℝ ↦ pdhgFullDual c u q'.1 q'.2) :=
    (continuous_fst.comp (u.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      continuous_snd))).add ((continuous_dualBoundaryLift c.ε c.a₀ c.a₁).comp
        (hπ.prodMk continuous_snd))
  have hextra_cont : Continuous (fun q' : ℝ × ℝ ↦ pdhgExtraForce c (c.π q'.1 : ℝ) q'.2) :=
    (((continuous_const.sub continuous_snd).add (continuous_const.mul
      (contDiff_psi0.continuous.comp continuous_snd))).smul ((continuous_pdhgLiftVec _ _ _ _).comp
        hπ)).add ((continuous_snd.add (continuous_const.mul
      (contDiff_psi1.continuous.comp continuous_snd))).smul ((continuous_pdhgLiftVec _ _ _ _).comp
        hπ))
  have hcont_in : Continuous (fun q' : ℝ × ℝ ↦
      -((1 - c.α * c.ε) * pdhgFullDual c u q'.1 q'.2 +
        c.α * c.φ (pdhgFullCurve c u q'.1 q'.2)) •
        gradient c.φ (pdhgFullCurve c u q'.1 q'.2) + pdhgExtraForce c (c.π q'.1 : ℝ) q'.2) :=
    (((continuous_const.mul hlam_cont).add (continuous_const.mul
      (c.hφ.continuous.comp hγ_cont))).neg.smul (c.hgrad_lip.continuous.comp hγ_cont)).add
        hextra_cont
  refine ⟨continuous_oddTwoPeriodic_param (X := ℝ) (F := ℝ³)
      (G := fun r x ↦ -((1 - c.α * c.ε) * pdhgFullDual c u r x +
        c.α * c.φ (pdhgFullCurve c u r x)) •
        gradient c.φ (pdhgFullCurve c u r x) + pdhgExtraForce c (c.π r : ℝ) x) hcont_in
      (fun r ↦ (pdhgForce_ends c hu r).1) (fun r ↦ (pdhgForce_ends c hu r).2),
    fun r t ↦ norm_oddTwoPeriodic_le (F := ℝ³) (fun x hx ↦ ?_) t,
    fun r t ↦ oddTwoPeriodic_neg (pdhgForce_ends c hu r).1 (pdhgForce_ends c hu r).2 t,
    fun r t ↦ oddTwoPeriodic_add_two _ t⟩
  have hb := pdhgFullCurve_mem_U c hu r hx
  have hterm1 : ‖-((1 - c.α * c.ε) * pdhgFullDual c u r x +
      c.α * c.φ (pdhgFullCurve c u r x)) • gradient c.φ (pdhgFullCurve c u r x)‖ ≤
      c.C_c * c.M_g := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    have hsc := abs_extrapolated_le (ε := c.ε) (α := c.α)
      (pdhgFullDual_le_R₁ c hu r hx) (c.hM_φ _ hb)
    exact mul_le_mul hsc (c.hM_g _ hb) (norm_nonneg _) ((abs_nonneg _).trans hsc)
  have hc0 : |1 - x + c.ε * psi0 x| ≤ 1 + |c.ε| := by
    have h1 := (abs_add_le (1 - x) (c.ε * psi0 x)).trans_eq
      (by rw [abs_mul, abs_of_nonneg (by linarith [hx.2])])
    have h2 := mul_le_mul_of_nonneg_left (abs_psi0_le_one hx) (abs_nonneg c.ε); linarith [hx.1]
  have hc1 : |x + c.ε * psi1 x| ≤ 1 + |c.ε| := by
    have h1 := (abs_add_le x (c.ε * psi1 x)).trans_eq (by rw [abs_mul, abs_of_nonneg hx.1])
    have h2 := mul_le_mul_of_nonneg_left (abs_psi1_le_one hx) (abs_nonneg c.ε); linarith [hx.2]
  have hterm2 : ‖pdhgExtraForce c (c.π r : ℝ) x‖ ≤ c.M_g01 * (1 + |c.ε|) := by
    have htri : ‖pdhgExtraForce c (c.π r : ℝ) x‖ ≤ |1 - x + c.ε * psi0 x| * ‖c.g₀ (c.π r : ℝ)‖ +
        |x + c.ε * psi1 x| * ‖c.g₁ (c.π r : ℝ)‖ := by
      dsimp only [pdhgExtraForce]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs])
    have h1 := mul_le_mul_of_nonneg_right hc0 (norm_nonneg (c.g₀ (c.π r : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (c.g₁ (c.π r : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left (norm_g₀₁_sum_le c r) (by positivity : 0 ≤ 1 + |c.ε|)
    linarith
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma pdhgPhi_diff (c : PdhgCtx) {u v : PdhgSpace c.T}
    (hu : u ∈ pdhgBallSet c) (hv : v ∈ pdhgBallSet c) (r t : ℝ) :
    |pdhgPhi c u r t - pdhgPhi c v r t| ≤ c.M_g * ‖u - v‖ := by
  rw [show pdhgPhi c u r t - pdhgPhi c v r t =
    oddTwoPeriodic (fun x ↦ c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c v r x)) t from
      oddTwoPeriodic_sub _ _ t, ← Real.norm_eq_abs]
  refine norm_oddTwoPeriodic_le (F := ℝ) (fun x hx ↦ ?_) t
  rw [Real.norm_eq_abs]
  have h := c.hφ_lip_U.norm_sub_le (pdhgFullCurve_mem_U c hu r hx) (pdhgFullCurve_mem_U c hv r hx)
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ c.hM_g_nn] at h
  have hsub : pdhgFullCurve c u r x - pdhgFullCurve c v r x =
    (u (c.π r, x)).2 - (v (c.π r, x)).2 := by
    simp only [pdhgFullCurve]; abel
  rw [hsub] at h
  have hnorm2 : ‖(u (c.π r, x)).2 - (v (c.π r, x)).2‖ ≤ ‖u - v‖ := by
    have hz : ‖(u - v) (c.π r, x)‖ ≤ ‖u - v‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
    rw [sub_apply, Prod.norm_def, max_le_iff] at hz; exact hz.2
  exact h.trans (mul_le_mul_of_nonneg_left hnorm2 c.hM_g_nn)

private lemma pdhgForce_diff (c : PdhgCtx) {u v : PdhgSpace c.T}
    (hu : u ∈ pdhgBallSet c) (hv : v ∈ pdhgBallSet c) (r t : ℝ) :
    ‖pdhgForce c u r t - pdhgForce c v r t‖ ≤ c.L_F * ‖u - v‖ := by
  let fu : ℝ → ℝ³ := fun x ↦
    -((1 - c.α * c.ε) * pdhgFullDual c u r x + c.α * c.φ (pdhgFullCurve c u r x)) •
      gradient c.φ (pdhgFullCurve c u r x) + pdhgExtraForce c (c.π r : ℝ) x
  let fv : ℝ → ℝ³ := fun x ↦
    -((1 - c.α * c.ε) * pdhgFullDual c v r x + c.α * c.φ (pdhgFullCurve c v r x)) •
      gradient c.φ (pdhgFullCurve c v r x) + pdhgExtraForce c (c.π r : ℝ) x
  rw [show pdhgForce c u r t - pdhgForce c v r t = oddTwoPeriodic (fun x ↦ fu x - fv x) t from
    oddTwoPeriodic_sub _ _ t]
  refine norm_oddTwoPeriodic_le (F := ℝ³) (fun x hx ↦ ?_) t
  have hbu := pdhgFullCurve_mem_U c hu r hx; have hbv := pdhgFullCurve_mem_U c hv r hx
  have hz : ‖(u - v) (c.π r, x)‖ ≤ ‖u - v‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
  rw [sub_apply, Prod.norm_def, max_le_iff] at hz
  have hnorm1 : |(u (c.π r, x)).1 - (v (c.π r, x)).1| ≤ ‖u - v‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using hz.1
  have hnorm2 : ‖(u (c.π r, x)).2 - (v (c.π r, x)).2‖ ≤ ‖u - v‖ := hz.2
  have hcurve_sub : pdhgFullCurve c u r x - pdhgFullCurve c v r x =
      (u (c.π r, x)).2 - (v (c.π r, x)).2 := by simp only [pdhgFullCurve]; abel
  have hdual_sub : pdhgFullDual c u r x - pdhgFullDual c v r x =
      (u (c.π r, x)).1 - (v (c.π r, x)).1 := by simp only [pdhgFullDual]; ring
  have hφ_sub : |c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c v r x)| ≤ c.M_g * ‖u - v‖ := by
    have h := c.hφ_lip_U.norm_sub_le hbu hbv
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ c.hM_g_nn, hcurve_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnorm2 c.hM_g_nn)
  set cu : ℝ := (1 - c.α * c.ε) * pdhgFullDual c u r x + c.α * c.φ (pdhgFullCurve c u r x)
  set cv : ℝ := (1 - c.α * c.ε) * pdhgFullDual c v r x + c.α * c.φ (pdhgFullCurve c v r x)
  have hcv_le : |cv| ≤ c.C_c := abs_extrapolated_le (pdhgFullDual_le_R₁ c hv r hx) (c.hM_φ _ hbv)
  have hc_diff : |cu - cv| ≤ (|1 - c.α * c.ε| + |c.α| * c.M_g) * ‖u - v‖ := by
    rw [show cu - cv = (1 - c.α * c.ε) * ((u (c.π r, x)).1 - (v (c.π r, x)).1) +
        c.α * (c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c v r x)) by
      dsimp only [cu, cv]; rw [← hdual_sub]; ring]
    have htri := abs_extrapolated_le (ε := c.ε) (α := c.α)
      (a := (u (c.π r, x)).1 - (v (c.π r, x)).1)
      (b := c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c v r x)) le_rfl le_rfl
    have h1 := mul_le_mul_of_nonneg_left hnorm1 (abs_nonneg (1 - c.α * c.ε))
    have h2 := mul_le_mul_of_nonneg_left hφ_sub (abs_nonneg c.α)
    linarith
  have hg_diff : ‖gradient c.φ (pdhgFullCurve c u r x) -
      gradient c.φ (pdhgFullCurve c v r x)‖ ≤ (c.K : ℝ) * ‖u - v‖ :=
    ((c.hgrad_lip.norm_sub_le _ _).trans_eq (by rw [hcurve_sub])).trans
      (mul_le_mul_of_nonneg_left hnorm2 c.K.coe_nonneg)
  rw [show fu x - fv x = -(cu • gradient c.φ (pdhgFullCurve c u r x) -
      cv • gradient c.φ (pdhgFullCurve c v r x)) by simp only [fu, fv]; module, norm_neg]
  have hsm := norm_smul_sub_smul_le cu cv
    (gradient c.φ (pdhgFullCurve c u r x)) (gradient c.φ (pdhgFullCurve c v r x))
  have hm1 := mul_le_mul hc_diff (c.hM_g _ hbu) (norm_nonneg _)
    (mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) c.hM_g_nn)) (norm_nonneg _))
  have hm2 := mul_le_mul hcv_le hg_diff (norm_nonneg _) ((abs_nonneg cv).trans hcv_le)
  change _ ≤ ((|1 - c.α * c.ε| + |c.α| * c.M_g) * c.M_g + c.C_c * (c.K : ℝ)) * ‖u - v‖
  linarith

private noncomputable def pdhgPsi1 (c : PdhgCtx) (lam0Ext : ℝ → ℝ) (u : PdhgSpace c.T)
    (z : PdhgDom c.T) : ℝ :=
  Real.exp (-c.ε * (z.1 : ℝ)) * lam0Ext z.2 +
    ∫ r in (0 : ℝ)..(z.1 : ℝ), Real.exp (-c.ε * ((z.1 : ℝ) - r)) * pdhgPhi c u r z.2

private noncomputable def pdhgPsi2 (c : PdhgCtx) (w0Ext : ℝ → ℝ³) (u : PdhgSpace c.T)
    (z : PdhgDom c.T) : ℝ³ :=
  heatCauchyPotential w0Ext (z.1 : ℝ) z.2 +
    heatDuhamelPotential (pdhgForce c u) (z.1 : ℝ) z.2

private lemma exp_add_int_bd (c : PdhgCtx) {s : Set.Icc (0 : ℝ) c.T} {x v M : ℝ}
    (hv : |v| ≤ M) (hExp : Real.exp (|c.ε| * c.T) * M ≤ M + 1 / 4)
    {u : PdhgSpace c.T} (hPhi_bound : ∀ r t, |pdhgPhi c u r t| ≤ c.M_φ) :
    |Real.exp (-c.ε * (s : ℝ)) * v +
      ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r)) * pdhgPhi c u r x| ≤ M + 1 / 2 := by
  have hint := abs_integral_exp_mul_le (ε := c.ε) s.2.1 s.2.2 c.hT_le_one c.hM_φ_nn
    fun r _ ↦ hPhi_bound r x
  have hexp := mul_le_mul (exp_neg_mul_le_exp_abs_mul (ε := c.ε) s.2.1 s.2.2) hv
    (abs_nonneg _) (Real.exp_pos (|c.ε| * c.T)).le
  have htri : |Real.exp (-c.ε * (s : ℝ)) * v +
        ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r)) * pdhgPhi c u r x| ≤
      Real.exp (-c.ε * (s : ℝ)) * |v| +
        |∫ r in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r)) * pdhgPhi c u r x| :=
    (abs_add_le (α := ℝ) _ _).trans_eq (by rw [abs_mul, abs_of_pos (Real.exp_pos _)])
  linarith [c.hT_bounds.2.2.2.2.1]

private lemma pdhgPsi1_bound (c : PdhgCtx) {lam0Ext : ℝ → ℝ}
    (hlam0Ext_bd : ∀ y, |lam0Ext y| ≤ 2 * c.M_lam₀)
    (hlam0Ext_eq_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ lam0x,
      lam0Ext x + ((1 - x) * c.a₀ + x * c.a₁) = lam0x → |lam0x| ≤ c.M_lam₀)
    {u : PdhgSpace c.T} (hPhi_bound : ∀ r t, |pdhgPhi c u r t| ≤ c.M_φ) :
    (∀ z : PdhgDom c.T, |pdhgPsi1 c lam0Ext u z| ≤ c.R₁) ∧
      (∀ (s : Set.Icc (0 : ℝ) c.T) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
        |pdhgPsi1 c lam0Ext u (s, x) + dualBoundaryLift c.ε c.a₀ c.a₁ (s : ℝ) x| ≤
          c.M_lam₀ + 1 / 2) := by
  refine ⟨fun z ↦ exp_add_int_bd c (hlam0Ext_bd z.2) c.hT_bounds.2.2.1 hPhi_bound,
    fun s x hx ↦ ?_⟩
  set lam0x := lam0Ext x + ((1 - x) * c.a₀ + x * c.a₁)
  have hsum : pdhgPsi1 c lam0Ext u (s, x) + dualBoundaryLift c.ε c.a₀ c.a₁ (s : ℝ) x =
      Real.exp (-c.ε * (s : ℝ)) * lam0x +
        ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r)) * pdhgPhi c u r x := by
    dsimp only [pdhgPsi1, lam0x]; rw [dualBoundaryLift_apply]; ring
  rw [hsum]
  exact exp_add_int_bd c (hlam0Ext_eq_Icc x hx lam0x rfl) c.hT_bounds.2.2.2.1 hPhi_bound

private lemma pdhgPsi2_bound (c : PdhgCtx) {w0Ext : ℝ → ℝ³} (hM_w₀ : ∀ y, ‖w0Ext y‖ ≤ c.M_w₀)
    {u : PdhgSpace c.T} (hF_bound : ∀ r t, ‖pdhgForce c u r t‖ ≤ c.M_F) (z : PdhgDom c.T) :
    ‖pdhgPsi2 c w0Ext u z‖ ≤ c.R₂ := by
  have hc := norm_heatCauchyPotential_le hM_w₀ (z.1 : ℝ) z.2
  have hd := norm_heatDuhamelPotential_le z.1.2.1
    (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hF_bound r y) z.2
  have hdt : c.M_F * (z.1 : ℝ) ≤ c.M_F * c.T := mul_le_mul_of_nonneg_left z.1.2.2 c.hM_F_nn
  have htri := norm_add_le (heatCauchyPotential w0Ext (z.1 : ℝ) z.2)
    (heatDuhamelPotential (pdhgForce c u) (z.1 : ℝ) z.2)
  dsimp only [pdhgPsi2, PdhgCtx.R₂]
  linarith [c.hT_bounds.2.2.2.2.2.1]

private lemma pdhgPsi1_x_lip (c : PdhgCtx) {lam0Ext : ℝ → ℝ} {L_lam₀ : ℝ≥0}
    (hlam0Ext_lip : LipschitzWith L_lam₀ lam0Ext) {u : PdhgSpace c.T}
    (hu1_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).1 = pdhgPsi1 c lam0Ext u (s, t))
    {L_Phi : ℝ≥0} (hPhi_x_lip : ∀ r : ℝ, LipschitzWith L_Phi (pdhgPhi c u r))
    (hPhi_int : ∀ s t, IntervalIntegrable
      (fun r ↦ Real.exp (-c.ε * (s - r)) * pdhgPhi c u r t) volume 0 s) (r : ℝ) :
    LipschitzWith ((Real.exp (|c.ε| * c.T)).toNNReal * L_lam₀ +
        (c.T * Real.exp |c.ε|).toNNReal * L_Phi)
      (fun t : ℝ ↦ (u (c.π r, t)).1) := by
  rw [lipschitzWith_iff_norm_sub_le]; intro x y
  set s : Set.Icc (0 : ℝ) c.T := c.π r
  rw [hu1_eq s x, hu1_eq s y, Real.norm_eq_abs, Real.norm_eq_abs]
  have hterm1 : |Real.exp (-c.ε * (s : ℝ)) * lam0Ext x - Real.exp (-c.ε * (s : ℝ)) * lam0Ext y| ≤
      ((Real.exp (|c.ε| * c.T)).toNNReal * L_lam₀ : ℝ≥0) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hlip := hlam0Ext_lip.norm_sub_le x y; rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    have hm := mul_le_mul (exp_neg_mul_le_exp_abs_mul (ε := c.ε) s.2.1 s.2.2) hlip
      (abs_nonneg _) (Real.exp_pos _).le
    have hc := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (Real.exp (|c.ε| * c.T)))
      (mul_nonneg L_lam₀.coe_nonneg (abs_nonneg (x - y)))
    exact (hm.trans hc).trans_eq (by push_cast; ring)
  have hterm2 : |(∫ r' in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r')) * pdhgPhi c u r' x) -
      (∫ r' in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r')) * pdhgPhi c u r' y)| ≤
      ((c.T * Real.exp |c.ε|).toNNReal * L_Phi : ℝ≥0) * |x - y| := by
    rw [← intervalIntegral.integral_sub (hPhi_int _ _) (hPhi_int _ _),
      show (∫ r' in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r')) * pdhgPhi c u r' x -
          Real.exp (-c.ε * ((s : ℝ) - r')) * pdhgPhi c u r' y) = ∫ r' in (0 : ℝ)..(s : ℝ),
        Real.exp (-c.ε * ((s : ℝ) - r')) * (pdhgPhi c u r' x - pdhgPhi c u r' y) from
        intervalIntegral.integral_congr fun r' _ ↦ (mul_sub _ _ _).symm]
    have hint_le := abs_integral_exp_mul_le (ε := c.ε) s.2.1 s.2.2 c.hT_le_one
      (mul_nonneg L_Phi.coe_nonneg (abs_nonneg _)) fun r' _ ↦ by
        simpa only [Real.norm_eq_abs] using (hPhi_x_lip r').norm_sub_le x y
    have hc := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (c.T * Real.exp |c.ε|))
      (mul_nonneg L_Phi.coe_nonneg (abs_nonneg (x - y)))
    exact (hint_le.trans hc).trans_eq (by push_cast; ring)
  rw [show pdhgPsi1 c lam0Ext u (s, x) - pdhgPsi1 c lam0Ext u (s, y) =
      (Real.exp (-c.ε * (s : ℝ)) * lam0Ext x - Real.exp (-c.ε * (s : ℝ)) * lam0Ext y) +
        ((∫ r' in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r')) * pdhgPhi c u r' x) -
          (∫ r' in (0 : ℝ)..(s : ℝ), Real.exp (-c.ε * ((s : ℝ) - r')) * pdhgPhi c u r' y)) by
    dsimp only [pdhgPsi1]; ring]
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by push_cast; ring)

private lemma pdhgForce_holder (c : PdhgCtx) {u : PdhgSpace c.T} (hu : u ∈ pdhgBallSet c)
    {L_u1 L_u2 L_ℓ L_pbl L_Phi : ℝ≥0}
    (hu1_lip : ∀ r : ℝ, LipschitzWith L_u1 (fun t : ℝ ↦ (u (c.π r, t)).1))
    (hu2_lip : ∀ r : ℝ, LipschitzWith L_u2 (fun t : ℝ ↦ (u (c.π r, t)).2))
    (hℓ_lip : LipschitzWith L_ℓ (lineInitCurve c.p c.q)) (hM_g01 : c.M_g01 ≤ (L_pbl : ℝ))
    (hL_Phi : c.M_g * ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) ≤ (L_Phi : ℝ)) (r : ℝ) :
    let L_dbl : ℝ≥0 := (Real.exp |c.ε| * |c.a₁ - c.a₀|).toNNReal
    HolderWith (((|1 - c.α * c.ε| * ((L_u1 + L_dbl : ℝ≥0) : ℝ) + |c.α| * (L_Phi : ℝ)) * c.M_g +
        c.C_c * (c.K : ℝ) * ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) +
        (1 + |c.ε|) * (L_pbl : ℝ)).toNNReal) 1 (pdhgForce c u r) := by
  intro L_dbl
  set L_Force_x : ℝ≥0 := (((|1 - c.α * c.ε| * ((L_u1 + L_dbl : ℝ≥0) : ℝ) +
    |c.α| * (L_Phi : ℝ)) * c.M_g + c.C_c * (c.K : ℝ) * ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) +
    (1 + |c.ε|) * (L_pbl : ℝ)).toNNReal)
  suffices hlip : LipschitzWith L_Force_x (pdhgForce c u r) from hlip.holderWith
  refine lipschitzWith_oddTwoPeriodic ?_ (pdhgForce_ends c hu r).1 (pdhgForce_ends c hu r).2
  rw [lipschitzOnWith_iff_norm_sub_le]; intro x hx y hy
  have hr_mem := c.π_mem_Icc_one r
  have hbx := pdhgFullCurve_mem_U c hu r hx; have hby := pdhgFullCurve_mem_U c hu r hy
  have hg₀₁_le : ‖c.g₀ (c.π r : ℝ)‖ + ‖c.g₁ (c.π r : ℝ)‖ ≤ (L_pbl : ℝ) :=
    (norm_g₀₁_sum_le c r).trans hM_g01
  have hdbl_lip : LipschitzWith L_dbl (dualBoundaryLift c.ε c.a₀ c.a₁ (c.π r : ℝ)) := by
    refine (lipschitzWith_dualBoundaryLift c.ε c.a₀ c.a₁ (c.π r : ℝ)).weaken ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have hexp : Real.exp (-c.ε * (c.π r : ℝ)) ≤ Real.exp |c.ε| := by
      simpa using exp_neg_mul_le_exp_abs_mul (ε := c.ε) (T := 1) hr_mem.1 hr_mem.2
    exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans (Real.le_coe_toNNReal _)
  have h1 : |pdhgFullDual c u r x - pdhgFullDual c u r y| ≤
      ((L_u1 + L_dbl : ℝ≥0) : ℝ) * ‖x - y‖ := by
    simpa only [pdhgFullDual, Real.norm_eq_abs] using ((hu1_lip r).add hdbl_lip).norm_sub_le x y
  have hpbl_lip : LipschitzOnWith L_pbl (primalBoundaryLift c.g₀ c.g₁ (c.π r : ℝ)) (Set.Icc 0 1) :=
    (lipschitzOnWith_primalBoundaryLift c.g₀ c.g₁ (c.π r : ℝ)).weaken (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hg₀₁_le)
  have h2 : ‖pdhgFullCurve c u r x - pdhgFullCurve c u r y‖ ≤
      ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) * ‖x - y‖ :=
    ((((hu2_lip r).add hℓ_lip).lipschitzOnWith (s := Set.Icc 0 1)).add hpbl_lip).norm_sub_le hx hy
  have hφ_xy : |c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c u r y)| ≤
    (L_Phi : ℝ) * ‖x - y‖ := by
    have h := c.hφ_lip_U.norm_sub_le hbx hby; rw [Real.norm_eq_abs,
      Real.coe_toNNReal _ c.hM_g_nn] at h
    exact (h.trans (mul_le_mul_of_nonneg_left h2 c.hM_g_nn)).trans
      ((mul_le_mul_of_nonneg_right hL_Phi (norm_nonneg _)).trans_eq' (by ring))
  set cx : ℝ := (1 - c.α * c.ε) * pdhgFullDual c u r x + c.α * c.φ (pdhgFullCurve c u r x)
  set cy : ℝ := (1 - c.α * c.ε) * pdhgFullDual c u r y + c.α * c.φ (pdhgFullCurve c u r y)
  have hcy_le : |cy| ≤ c.C_c :=
    abs_extrapolated_le (ε := c.ε) (α := c.α) (pdhgFullDual_le_R₁ c hu r hy) (c.hM_φ _ hby)
  have hc_xy : |cx - cy| ≤ (|1 - c.α * c.ε| * ((L_u1 + L_dbl : ℝ≥0) : ℝ) + |c.α| * (L_Phi : ℝ)) *
      ‖x - y‖ := by
    rw [show cx - cy = (1 - c.α * c.ε) * (pdhgFullDual c u r x - pdhgFullDual c u r y) +
        c.α * (c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c u r y)) by dsimp [cx, cy]; ring]
    have htri := abs_extrapolated_le (ε := c.ε) (α := c.α) (a :=
      pdhgFullDual c u r x - pdhgFullDual c u r y)
      (b := c.φ (pdhgFullCurve c u r x) - c.φ (pdhgFullCurve c u r y)) le_rfl le_rfl
    have h1' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (1 - c.α * c.ε))
    have h2' := mul_le_mul_of_nonneg_left hφ_xy (abs_nonneg c.α); linarith
  have hg_xy : ‖gradient c.φ (pdhgFullCurve c u r x) - gradient c.φ (pdhgFullCurve c u r y)‖ ≤
      (c.K : ℝ) * (((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) * ‖x - y‖) :=
    (c.hgrad_lip.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left h2 c.K.coe_nonneg)
  have hmain_sub : ‖-cx • gradient c.φ (pdhgFullCurve c u r x) -
        -cy • gradient c.φ (pdhgFullCurve c u r y)‖ ≤
      ((|1 - c.α * c.ε| * ((L_u1 + L_dbl : ℝ≥0) : ℝ) + |c.α| * (L_Phi : ℝ)) * c.M_g +
        c.C_c * (c.K : ℝ) * ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ)) * ‖x - y‖ := by
    rw [show -cx • gradient c.φ (pdhgFullCurve c u r x) -
      -cy • gradient c.φ (pdhgFullCurve c u r y) =
        -(cx • gradient c.φ (pdhgFullCurve c u r x) - cy • gradient c.φ (pdhgFullCurve c u r y)) by
      module, norm_neg]
    have hsm := norm_smul_sub_smul_le cx cy
      (gradient c.φ (pdhgFullCurve c u r x)) (gradient c.φ (pdhgFullCurve c u r y))
    have hm1 := mul_le_mul hc_xy (c.hM_g _ hbx) (norm_nonneg _)
      (mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (L_u1 + L_dbl).coe_nonneg)
        (mul_nonneg (abs_nonneg _) L_Phi.coe_nonneg)) (norm_nonneg _))
    have hm2 := mul_le_mul hcy_le hg_xy (norm_nonneg _) ((abs_nonneg cy).trans hcy_le); linarith
  have hextra_sub : ‖pdhgExtraForce c (c.π r : ℝ) x - pdhgExtraForce c (c.π r : ℝ) y‖ ≤
      (1 + |c.ε|) * (L_pbl : ℝ) * ‖x - y‖ := by
    have hp0 := lipschitzOnWith_one_psi0.norm_sub_le hx hy
    have hp1 := lipschitzOnWith_one_psi1.norm_sub_le hx hy
    rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hp0 hp1
    have hc0 : |(y - x) + c.ε * (psi0 x - psi0 y)| ≤ (1 + |c.ε|) * ‖x - y‖ := by
      have htri := (abs_add_le (y - x) (c.ε * (psi0 x -
        psi0 y))).trans_eq (by rw [abs_sub_comm, abs_mul])
      have hm := mul_le_mul_of_nonneg_left hp0 (abs_nonneg c.ε); rw [Real.norm_eq_abs]; linarith
    have hc1 : |(x - y) + c.ε * (psi1 x - psi1 y)| ≤ (1 + |c.ε|) * ‖x - y‖ := by
      have htri := (abs_add_le (x - y) (c.ε * (psi1 x - psi1 y))).trans_eq (by rw [abs_mul])
      have hm := mul_le_mul_of_nonneg_left hp1 (abs_nonneg c.ε); rw [Real.norm_eq_abs]; linarith
    have htri : ‖((y - x) + c.ε * (psi0 x - psi0 y)) • c.g₀ (c.π r : ℝ) +
          ((x - y) + c.ε * (psi1 x - psi1 y)) • c.g₁ (c.π r : ℝ)‖ ≤
        |(y - x) + c.ε * (psi0 x - psi0 y)| * ‖c.g₀ (c.π r : ℝ)‖ +
          |(x - y) + c.ε * (psi1 x - psi1 y)| * ‖c.g₁ (c.π r : ℝ)‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    have h1' := mul_le_mul_of_nonneg_right hc0 (norm_nonneg (c.g₀ (c.π r : ℝ)))
    have h2' := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (c.g₁ (c.π r : ℝ)))
    have h3' := mul_le_mul_of_nonneg_left hg₀₁_le
      (mul_nonneg (add_nonneg zero_le_one (abs_nonneg c.ε)) (norm_nonneg (x - y)))
    rw [show pdhgExtraForce c (c.π r : ℝ) x - pdhgExtraForce c (c.π r : ℝ) y =
      ((y - x) + c.ε * (psi0 x - psi0 y)) • c.g₀ (c.π r : ℝ) +
        ((x - y) + c.ε * (psi1 x -
          psi1 y)) • c.g₁ (c.π r : ℝ) by simp only [pdhgExtraForce]; module]
    nlinarith
  have hcomb := (norm_add_le _ _).trans (add_le_add hmain_sub hextra_sub)
  rw [show (-cx • gradient c.φ (pdhgFullCurve c u r x) + pdhgExtraForce c (c.π r : ℝ) x) -
      (-cy • gradient c.φ (pdhgFullCurve c u r y) + pdhgExtraForce c (c.π r : ℝ) y) =
    (-cx • gradient c.φ (pdhgFullCurve c u r x) - -cy • gradient c.φ (pdhgFullCurve c u r y)) +
      (pdhgExtraForce c (c.π r : ℝ) x - pdhgExtraForce c (c.π r : ℝ) y) by module]
  exact hcomb.trans ((mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)).trans_eq'
    (by ring))

private lemma pdhgPde_fixedPoint (c : PdhgCtx)
    {lam0Ext : ℝ → ℝ} {L_lam₀ : NNReal} (hlam0Ext_lip : LipschitzWith L_lam₀ lam0Ext)
    (hlam0Ext_odd : ∀ y, lam0Ext (-y) = -lam0Ext y)
    (hlam0Ext_per : ∀ y, lam0Ext (y + 2) = lam0Ext y)
    (hlam0Ext_bd : ∀ y, |lam0Ext y| ≤ 2 * c.M_lam₀)
    (hlam0Ext_eq_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ lam0x,
      lam0Ext x + ((1 - x) * c.a₀ + x * c.a₁) = lam0x → |lam0x| ≤ c.M_lam₀)
    {w0Ext : ℝ → ℝ³} (hw0Ext_C2 : ContDiff ℝ 2 w0Ext)
    (hw0Ext_odd : ∀ y, w0Ext (-y) = -w0Ext y) (hw0Ext_per : ∀ y, w0Ext (y + 2) = w0Ext y)
    {M_w₁ M_w₂ : ℝ} (hM_w₀ : ∀ y, ‖w0Ext y‖ ≤ c.M_w₀)
    (hM_w₁ : ∀ y, ‖fderiv ℝ w0Ext y‖ ≤ M_w₁) (hM_w₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ w0Ext) y‖ ≤ M_w₂) :
    ∃ (u : PdhgSpace c.T) (L_u1 L_Force_x : ℝ≥0),
      u ∈ pdhgBallSet c ∧
      (∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).1 = pdhgPsi1 c lam0Ext u (s, t)) ∧
      (∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).2 = pdhgPsi2 c w0Ext u (s, t)) ∧
      (Continuous (Function.uncurry (pdhgPhi c u)) ∧ (∀ r t, |pdhgPhi c u r t| ≤ c.M_φ) ∧
        (∀ r t, pdhgPhi c u r (-t) = -pdhgPhi c u r t) ∧
        (∀ r t, pdhgPhi c u r (t + 2) = pdhgPhi c u r t)) ∧
      (Continuous (Function.uncurry (pdhgForce c u)) ∧ (∀ r t, ‖pdhgForce c u r t‖ ≤ c.M_F) ∧
        (∀ r t, pdhgForce c u r (-t) = -pdhgForce c u r t) ∧
        (∀ r t, pdhgForce c u r (t + 2) = pdhgForce c u r t)) ∧
      (∀ r : ℝ, LipschitzWith L_u1 (fun t : ℝ ↦ (u (c.π r, t)).1)) ∧
      (∀ r : ℝ, HolderWith L_Force_x 1 (pdhgForce c u r)) := by
  classical
  let S := pdhgBallSet c
  have hΨ_cont : ∀ {u : PdhgSpace c.T}, u ∈ S →
      Continuous (fun z : PdhgDom c.T ↦ (pdhgPsi1 c lam0Ext u z, pdhgPsi2 c w0Ext u z)) :=
    fun hu ↦ Continuous.prodMk
      (((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).comp
        continuous_fst).mul (hlam0Ext_lip.continuous.comp continuous_snd) |>.add
        (continuous_exp_duhamel_Icc c.hM_φ_nn (pdhgPhi_prop c hu).1 (pdhgPhi_prop c hu).2.1))
      (((continuous_heatCauchyPotential hw0Ext_C2.continuous hM_w₀).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).add
        (continuous_heatDuhamelPotential_Icc c.hT_pos c.hM_F_nn (pdhgForce_prop c hu).1
          (pdhgForce_prop c hu).2.1))
  have hB1 := fun {u} (hu : u ∈ S) ↦
    pdhgPsi1_bound c hlam0Ext_bd hlam0Ext_eq_Icc (pdhgPhi_prop c hu).2.1
  have hB2 := fun {u} (hu : u ∈ S) z ↦ pdhgPsi2_bound c hM_w₀ (pdhgForce_prop c hu).2.1 z
  have hΨ_bd : ∀ {u : PdhgSpace c.T}, u ∈ S → ∀ z : PdhgDom c.T,
      ‖(pdhgPsi1 c lam0Ext u z, pdhgPsi2 c w0Ext u z)‖ ≤ max c.R₁ c.R₂ := fun hu z ↦ by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(Real.norm_eq_abs _).trans_le (((hB1 hu).1 z).trans (le_max_left _ _)),
      (hB2 hu z).trans (le_max_right _ _)⟩
  let Ψ : PdhgSpace c.T → PdhgSpace c.T := fun u ↦
    if hu : u ∈ S then BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ (pdhgPsi1 c lam0Ext u z, pdhgPsi2 c w0Ext u z))
      (hΨ_cont hu) (max c.R₁ c.R₂) (hΨ_bd hu) else 0
  have hΨ_app : ∀ {u : PdhgSpace c.T} (hu : u ∈ S) (z : PdhgDom c.T),
      Ψ u z = (pdhgPsi1 c lam0Ext u z, pdhgPsi2 c w0Ext u z) := fun hu z ↦ by
    dsimp only [Ψ]
    rw [dite_eq_left_of_eq_true (eq_true hu), BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hMaps : MapsTo Ψ S S := fun u hu ↦ by
    refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun s x hx ↦ ?_, fun s t ↦ ?_⟩
    · rw [hΨ_app hu]; exact (hB1 hu).1 z
    · rw [hΨ_app hu]; exact hB2 hu z
    · rw [hΨ_app hu]; exact (hB1 hu).2 s x hx
    · simp only [hΨ_app hu, Prod.mk_inj, Prod.neg_mk]
      obtain ⟨hPhi_odd, hPhi_per⟩ := (pdhgPhi_prop c hu).2.2
      obtain ⟨hF_odd, hF_per⟩ := (pdhgForce_prop c hu).2.2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [pdhgPsi1, hlam0Ext_odd, hPhi_odd, mul_neg]
        rw [intervalIntegral.integral_neg]; ring
      · simp only [pdhgPsi2,
          (heatCauchyPotential_odd_twoPeriodic hw0Ext_odd hw0Ext_per (s : ℝ)).1 t,
          (heatDuhamelPotential_odd_twoPeriodic hF_odd hF_per s.2.1).1 t, neg_add]
      · simp only [pdhgPsi1, hlam0Ext_per, hPhi_per]
      · simp only [pdhgPsi2,
          (heatCauchyPotential_odd_twoPeriodic hw0Ext_odd hw0Ext_per (s : ℝ)).2 t,
          (heatDuhamelPotential_odd_twoPeriodic hF_odd hF_per s.2.1).2 t]
  have h_int_phi : ∀ {u : PdhgSpace c.T}, u ∈ S → ∀ (s t : ℝ),
      IntervalIntegrable (fun r ↦ Real.exp (-c.ε * (s - r)) * pdhgPhi c u r t) volume 0 s :=
    fun hu s t ↦ ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul
      ((pdhgPhi_prop c hu).1.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hContract : ContractingWith (1 / 2) (hMaps.restrict Ψ S S) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z ↦ ?_
    rw [sub_apply, hΨ_app hu, hΨ_app hv, Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, show pdhgPsi1 c lam0Ext u z - pdhgPsi1 c lam0Ext v z =
          ∫ r in (0 : ℝ)..(z.1 : ℝ), Real.exp (-c.ε * ((z.1 : ℝ) - r)) *
            (pdhgPhi c u r z.2 - pdhgPhi c v r z.2) by
          dsimp only [pdhgPsi1]
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
            (h_int_phi hu _ _) (h_int_phi hv _ _)]
          exact intervalIntegral.integral_congr fun r _ ↦ (mul_sub _ _ _).symm]
      have hint_le := abs_integral_exp_mul_le (ε := c.ε) z.1.2.1 z.1.2.2 c.hT_le_one
        (mul_nonneg c.hM_g_nn (norm_nonneg _)) fun r _ ↦ pdhgPhi_diff c hu hv r z.2
      exact (hint_le.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right c.hT_bounds.2.2.2.2.2.2.1 (norm_nonneg _))
    · have hneg_eq : -heatDuhamelPotential (pdhgForce c v) (z.1 : ℝ) z.2 =
          heatDuhamelPotential (-pdhgForce c v) (z.1 : ℝ) z.2 := by
        rw [show (-pdhgForce c v : ℝ → ℝ → ℝ³) = (-1 : ℝ) • pdhgForce c v by ext; simp,
          heatDuhamelPotential_smul, neg_one_smul]
      rw [show pdhgPsi2 c w0Ext u z - pdhgPsi2 c w0Ext v z =
          heatDuhamelPotential (pdhgForce c u - pdhgForce c v) (z.1 : ℝ) z.2 by
        dsimp only [pdhgPsi2]
        rw [add_sub_add_left_eq_sub, sub_eq_add_neg, hneg_eq, ← heatDuhamelPotential_add
          (f := pdhgForce c u) (g := -pdhgForce c v)
          (pdhgForce_prop c hu).1.stronglyMeasurable
          (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ (pdhgForce_prop c hu).2.1 r y)
          (pdhgForce_prop c hv).1.neg.stronglyMeasurable
          (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ by
            change ‖-(pdhgForce c v r y)‖ ≤ c.M_F
            rw [norm_neg]; exact (pdhgForce_prop c hv).2.1 r y) z.1.2.1 z.2, ← sub_eq_add_neg]]
      have h := norm_heatDuhamelPotential_le (f := pdhgForce c u - pdhgForce c v)
        (M := c.L_F * ‖u - v‖) z.1.2.1 (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ by
          change ‖pdhgForce c u r y - pdhgForce c v r y‖ ≤ c.L_F * ‖u - v‖
          exact pdhgForce_diff c hu hv r y) z.2
      exact (h.trans (mul_le_mul_of_nonneg_left z.1.2.2
        (mul_nonneg c.hL_F_nn (norm_nonneg _)))).trans
        ((mul_le_mul_of_nonneg_right c.hT_bounds.2.2.2.2.2.2.2 (norm_nonneg _)).trans_eq'
          (by ring))
  obtain ⟨u, hu_mem, hu_fix, _⟩ := hContract.exists_fixedPoint' (pdhgBallSet_isClosed c).isComplete
    hMaps (zero_mem_pdhgBallSet c) (edist_ne_top _ _)
  have hu1_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).1 = pdhgPsi1 c lam0Ext u (s, t) :=
    fun s t ↦ by
      have h := congrArg (fun w : PdhgSpace c.T ↦ (w (s, t)).1) hu_fix
      rw [hΨ_app hu_mem] at h; exact h.symm
  have hu2_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).2 = pdhgPsi2 c w0Ext u (s, t) :=
    fun s t ↦ by
      have h := congrArg (fun w : PdhgSpace c.T ↦ (w (s, t)).2) hu_fix
      rw [hΨ_app hu_mem] at h; exact h.symm
  have hCauch_lip : ∀ s : ℝ, LipschitzWith M_w₁.toNNReal (heatCauchyPotential w0Ext s) := fun s ↦ by
    have hcd := (contDiff_heatCauchyPotential_two hw0Ext_C2 hM_w₁ hM_w₂ s).of_le one_le_two
    refine lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable one_ne_zero) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm,
      fderiv_heatCauchyPotential (hw0Ext_C2.of_le one_le_two) hM_w₁ s]
    exact (norm_heatCauchyPotential_le hM_w₁ s x).trans (Real.le_coe_toNNReal M_w₁)
  obtain ⟨L_duh, hDuh_lip⟩ := lipschitzWith_heatDuhamelPotential (T := c.T) c.hM_F_nn
    (pdhgForce_prop c hu_mem).1 (pdhgForce_prop c hu_mem).2.1
  let L_u2 : ℝ≥0 := M_w₁.toNNReal + L_duh
  have hu2_lip : ∀ r : ℝ, LipschitzWith L_u2 (fun t : ℝ ↦ (u (c.π r, t)).2) := fun r ↦ by
    rw [show (fun t : ℝ ↦ (u (c.π r, t)).2) =
      heatCauchyPotential w0Ext (c.π r : ℝ) + heatDuhamelPotential (pdhgForce c u) (c.π r : ℝ) from
      funext fun t ↦ hu2_eq (c.π r) t]
    exact (hCauch_lip (c.π r : ℝ)).add (hDuh_lip (c.π r : ℝ) (c.π r).2)
  let L_ℓ : ℝ≥0 := (‖c.q - c.p‖).toNNReal; let L_pbl : ℝ≥0 := c.M_g01.toNNReal
  let L_Phi : ℝ≥0 := c.M_g.toNNReal * (L_u2 + L_ℓ + L_pbl)
  have hPhi_x_lip : ∀ r : ℝ, LipschitzWith L_Phi (pdhgPhi c u r) := fun r ↦ by
    refine lipschitzWith_oddTwoPeriodic ?_ (pdhgPhi_ends c hu_mem r).1 (pdhgPhi_ends c hu_mem r).2
    have hpbl_lip : LipschitzOnWith L_pbl (primalBoundaryLift c.g₀ c.g₁ (c.π r : ℝ))
        (Set.Icc 0 1) :=
      (lipschitzOnWith_primalBoundaryLift c.g₀ c.g₁ (c.π r : ℝ)).weaken (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (norm_g₀₁_sum_le c r).trans (Real.le_coe_toNNReal c.M_g01))
    exact c.hφ_lip_U.comp ((((hu2_lip r).add (lipschitzWith_lineInitCurve c.p c.q)).lipschitzOnWith
      (s := Set.Icc 0 1)).add hpbl_lip) fun x hx ↦ pdhgFullCurve_mem_U c hu_mem r hx
  let L_u1 : ℝ≥0 := (Real.exp (|c.ε| * c.T)).toNNReal * L_lam₀ +
    (c.T * Real.exp |c.ε|).toNNReal * L_Phi
  have hu1_lip : ∀ r : ℝ, LipschitzWith L_u1 (fun t : ℝ ↦ (u (c.π r, t)).1) :=
    pdhgPsi1_x_lip c hlam0Ext_lip hu1_eq hPhi_x_lip (h_int_phi hu_mem)
  let L_dbl : ℝ≥0 := (Real.exp |c.ε| * |c.a₁ - c.a₀|).toNNReal
  let L_Force_x : ℝ≥0 := (((|1 - c.α * c.ε| * ((L_u1 + L_dbl : ℝ≥0) : ℝ) +
    |c.α| * (L_Phi : ℝ)) * c.M_g + c.C_c * (c.K : ℝ) * ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) +
    (1 + |c.ε|) * (L_pbl : ℝ)).toNNReal)
  have hForce_holder : ∀ r : ℝ, HolderWith L_Force_x 1 (pdhgForce c u r) :=
    pdhgForce_holder c hu_mem hu1_lip hu2_lip (lipschitzWith_lineInitCurve c.p c.q)
      (Real.le_coe_toNNReal _) (by
        change c.M_g * ((L_u2 + L_ℓ + L_pbl : ℝ≥0) : ℝ) ≤
          (c.M_g.toNNReal * (L_u2 + L_ℓ + L_pbl) : ℝ≥0)
        rw [NNReal.coe_mul]
        exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (L_u2 + L_ℓ + L_pbl).coe_nonneg)
  exact ⟨u, L_u1, L_Force_x, hu_mem, hu1_eq, hu2_eq, pdhgPhi_prop c hu_mem,
    pdhgForce_prop c hu_mem, hu1_lip, hForce_holder⟩

private noncomputable def pdhgLam (c : PdhgCtx) (u : PdhgSpace c.T) (s t : ℝ) : ℝ :=
  (u (c.π s, t)).1 + dualBoundaryLift c.ε c.a₀ c.a₁ s t

private noncomputable def pdhgGamma (c : PdhgCtx) (u : PdhgSpace c.T) (s t : ℝ) : ℝ³ :=
  (u (c.π s, t)).2 + lineInitCurve c.p c.q t + primalBoundaryLift c.g₀ c.g₁ s t

private lemma hasDerivAt_exp_neg_mul_integral (ε y₀ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ Real.exp (-ε * s') * (y₀ + ∫ r in (0 : ℝ)..s', Real.exp (ε * r) * f r))
      ((-ε * Real.exp (-ε * s)) * (y₀ + ∫ r in (0 : ℝ)..s, Real.exp (ε * r) * f r) + f s) s := by
  have hcont : Continuous fun r : ℝ ↦ Real.exp (ε * r) * f r :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have hint : HasDerivAt (fun s' : ℝ ↦ y₀ + ∫ r in (0 : ℝ)..s', Real.exp (ε * r) * f r)
      (Real.exp (ε * s) * f s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add y₀
  have hexp : HasDerivAt (fun s' : ℝ ↦ Real.exp (-ε * s')) (-ε * Real.exp (-ε * s)) s :=
    ((hasDerivAt_id s).const_mul (-ε)).exp.congr_deriv (by simp [mul_comm])
  refine (hexp.fun_mul hint).congr_deriv ?_
  have hcancel : Real.exp (-ε * s) * (Real.exp (ε * s) * f s) = f s := by
    rw [← mul_assoc, ← Real.exp_add, show -ε * s + ε * s = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel]

private lemma pdhgPde_verify_dual_eq (c : PdhgCtx) {lam0Ext : ℝ → ℝ} {u : PdhgSpace c.T}
    (hu1_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).1 = pdhgPsi1 c lam0Ext u (s, t))
    (hPhi_cont : Continuous (Function.uncurry (pdhgPhi c u)))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) c.T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s' ↦ pdhgLam c u s' t)
      (-c.ε * pdhgLam c u s t + c.φ (pdhgGamma c u s t)) (Set.Icc 0 c.T) s := by
  have hu1_eq' : ∀ s' ∈ Set.Icc (0 : ℝ) c.T, (u (c.π s', t)).1 =
      Real.exp (-c.ε * s') *
        (lam0Ext t + ∫ r in (0 : ℝ)..s', Real.exp (c.ε * r) * pdhgPhi c u r t) := by
    intro s' hs'
    rw [c.π_eq_mem hs', hu1_eq ⟨s', hs'⟩ t]
    have hint : (∫ r in (0 : ℝ)..s', Real.exp (-c.ε * (s' - r)) * pdhgPhi c u r t) =
        Real.exp (-c.ε * s') * ∫ r in (0 : ℝ)..s', Real.exp (c.ε * r) * pdhgPhi c u r t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        rw [← mul_assoc, ← Real.exp_add, show -c.ε * (s' - r) = -c.ε * s' + c.ε * r by ring]
    change Real.exp (-c.ε * s') * lam0Ext t +
      (∫ r in (0 : ℝ)..s', Real.exp (-c.ε * (s' - r)) * pdhgPhi c u r t) = _
    rw [hint, mul_add]
  have hPhi_st : pdhgPhi c u s t = c.φ (pdhgGamma c u s t) := by
    dsimp only [pdhgPhi, pdhgFullCurve, pdhgGamma]
    rw [c.π_eq_mem hs]; exact oddTwoPeriodic_eq_of_mem_Icc _ ht
  have hd_u1 : HasDerivWithinAt (fun s' ↦ (u (c.π s', t)).1)
      (-c.ε * (u (c.π s, t)).1 + c.φ (pdhgGamma c u s t)) (Set.Icc 0 c.T) s := by
    have hPhi_r : Continuous fun r : ℝ ↦ pdhgPhi c u r t :=
      continuous_iff_continuousAt.mpr fun r ↦
        hPhi_cont.continuousAt.comp₂ continuousAt_id continuousAt_const
    have h1 := (hasDerivAt_exp_neg_mul_integral c.ε (lam0Ext t) hPhi_r s).hasDerivWithinAt
      (s := Set.Icc 0 c.T)
    refine (HasDerivWithinAt.congr
      (f₁ := fun s' ↦ (u (c.π s', t)).1)
      (f := fun s' ↦ Real.exp (-c.ε * s') *
        (lam0Ext t + ∫ r in (0 : ℝ)..s', Real.exp (c.ε * r) * pdhgPhi c u r t))
      h1 hu1_eq' (hu1_eq' s hs)).congr_deriv ?_
    rw [hu1_eq' s hs, hPhi_st, mul_assoc]
  have hd_dbl :=
    (hasDerivAt_dualBoundaryLift c.ε c.a₀ c.a₁ s t).hasDerivWithinAt (s := Set.Icc 0 c.T)
  refine (hd_u1.fun_add hd_dbl).congr_deriv ?_
  dsimp only [pdhgLam]; ring

private lemma pdhgPde_verify_primal_eq (c : PdhgCtx)
    (hℓ_C2 : ContDiff ℝ 2 (lineInitCurve c.p c.q))
    (hℓ_vel : ∀ t, deriv (lineInitCurve c.p c.q) t = c.q - c.p)
    {w0Ext : ℝ → ℝ³} (hw0Ext_C2 : ContDiff ℝ 2 w0Ext)
    {M_w₁ M_w₂ : ℝ} (hM_w₀ : ∀ y, ‖w0Ext y‖ ≤ c.M_w₀)
    (hM_w₁ : ∀ y, ‖fderiv ℝ w0Ext y‖ ≤ M_w₁) (hM_w₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ w0Ext) y‖ ≤ M_w₂)
    {u : PdhgSpace c.T}
    (hu2_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).2 = pdhgPsi2 c w0Ext u (s, t))
    (hForce_prop : Continuous (Function.uncurry (pdhgForce c u)) ∧
      (∀ r t, ‖pdhgForce c u r t‖ ≤ c.M_F) ∧
      (∀ r t, pdhgForce c u r (-t) = -pdhgForce c u r t) ∧
      (∀ r t, pdhgForce c u r (t + 2) = pdhgForce c u r t))
    {L_Force_x : ℝ≥0} (hForce_holder : ∀ r : ℝ, HolderWith L_Force_x 1 (pdhgForce c u r))
    (hduh_C2 : ∀ s ∈ Set.Icc (0 : ℝ) c.T, ContDiff ℝ 2 (heatDuhamelPotential (pdhgForce c u) s))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) c.T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s' ↦ pdhgGamma c u s' t)
      (curveAccel (pdhgGamma c u s) t -
        ((1 - c.α * c.ε) * pdhgLam c u s t + c.α * c.φ (pdhgGamma c u s t)) •
          gradient c.φ (pdhgGamma c u s t)) (Set.Icc 0 c.T) s := by
  let Force := pdhgForce c u; let ℓ := lineInitCurve c.p c.q
  have hγ_eq : ∀ s' ∈ Set.Icc (0 : ℝ) c.T, pdhgGamma c u s' = fun x ↦
      heatCauchyPotential w0Ext s' x + heatDuhamelPotential Force s' x + ℓ x +
        primalBoundaryLift c.g₀ c.g₁ s' x := fun s' hs' ↦ funext fun x ↦ by
    dsimp only [pdhgGamma, ℓ]; rw [c.π_eq_mem hs', hu2_eq ⟨s', hs'⟩ x]; rfl
  have hd1 : HasDerivWithinAt (fun s' ↦ heatCauchyPotential w0Ext s' t)
      (Δ (heatCauchyPotential w0Ext s) t) (Set.Icc 0 c.T) s :=
    ((hasDerivWithinAt_heatCauchyPotential hw0Ext_C2 hM_w₀ hM_w₁ hM_w₂ hs.1 t).mono
      Set.Icc_subset_Ici_self).congr_deriv
      (congrArg (fun f ↦ f t) (laplacian_heatCauchyPotential hw0Ext_C2 hM_w₁ hM_w₂ s)).symm
  have hd2 : HasDerivWithinAt (fun s' ↦ heatDuhamelPotential Force s' t)
      (Δ (heatDuhamelPotential Force s) t + Force s t) (Set.Icc 0 c.T) s :=
    hasDerivWithinAt_heatDuhamelPotential hForce_prop.1.stronglyMeasurable
      (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hForce_prop.2.1 r y)
      (ae_of_all _ hForce_holder) zero_lt_one one_lt_two hs
      (hForce_prop.1.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
  have hd4 : HasDerivWithinAt (fun s' ↦ primalBoundaryLift c.g₀ c.g₁ s' t)
      ((-c.ε * psi0 t) • c.g₀ s + (-c.ε * psi1 t) • c.g₁ s) (Set.Icc 0 c.T) s :=
    (hasDerivAt_primalBoundaryLift (g₀ := c.g₀) (g₁ := c.g₁) (ε := c.ε) (s := s) (t := t)
      (hasDerivAt_pdhgLiftVec c.ε c.α c.a₀ (gradient c.φ c.p) s)
      (hasDerivAt_pdhgLiftVec c.ε c.α c.a₁ (gradient c.φ c.q) s)).hasDerivWithinAt
  have hsum := ((hd1.fun_add hd2).fun_add
    (hasDerivWithinAt_const s (Set.Icc 0 c.T) (ℓ t))).fun_add hd4
  have hΔ_γ : Δ (heatCauchyPotential w0Ext s) t + Δ (heatDuhamelPotential Force s) t =
      curveAccel (pdhgGamma c u s) t - ((1 - t) • c.g₀ s + t • c.g₁ s) := by
    have hCauch_s := contDiff_heatCauchyPotential_two hw0Ext_C2 hM_w₁ hM_w₂ s
    have hduh_s := hduh_C2 s hs; have hC2_sum3 := (hCauch_s.add hduh_s).add hℓ_C2
    have hacc_split : curveAccel (pdhgGamma c u s) t = curveAccel (fun x ↦
          heatCauchyPotential w0Ext s x + heatDuhamelPotential Force s x + ℓ x) t +
        curveAccel (primalBoundaryLift c.g₀ c.g₁ s) t := by
      rw [hγ_eq s hs]; exact curveAccel_add ht hC2_sum3.contDiffOn
        (contDiff_primalBoundaryLift c.g₀ c.g₁ s).contDiffOn
    have hdiff_d : ∀ {f : ℝ → ℝ³}, ContDiff ℝ 2 f →
        Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := fun hf ↦
      ⟨hf.differentiable (by norm_num), ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff.comp
        (hf.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero⟩
    have hv_eq : deriv (fun x ↦
        heatCauchyPotential w0Ext s x + heatDuhamelPotential Force s x + ℓ x) =
        fun x ↦ deriv (heatCauchyPotential w0Ext s) x +
          deriv (heatDuhamelPotential Force s) x + (c.q - c.p) := funext fun x ↦
      ((((hdiff_d hCauch_s).1 x).hasDerivAt.fun_add ((hdiff_d hduh_s).1 x).hasDerivAt).fun_add
        ((hdiff_d hℓ_C2).1 x).hasDerivAt).deriv.trans (by rw [hℓ_vel x])
    have hacc_1 : curveAccel (fun x ↦
          heatCauchyPotential w0Ext s x + heatDuhamelPotential Force s x + ℓ x) t =
        Δ (heatCauchyPotential w0Ext s) t + Δ (heatDuhamelPotential Force s) t := by
      rw [curveAccel_eq_deriv_deriv_of_contDiff ht hC2_sum3,
        laplacian_eq_deriv_deriv hCauch_s t, laplacian_eq_deriv_deriv hduh_s t,
        hv_eq, deriv_add_const]
      have hd2_add : HasDerivAt (fun x ↦ deriv (heatCauchyPotential w0Ext s) x +
          deriv (heatDuhamelPotential Force s) x)
          (deriv (deriv (heatCauchyPotential w0Ext s)) t +
            deriv (deriv (heatDuhamelPotential Force s)) t) t :=
        ((hdiff_d hCauch_s).2 t).hasDerivAt.fun_add ((hdiff_d hduh_s).2 t).hasDerivAt
      exact hd2_add.deriv
    rw [hacc_split, hacc_1, curveAccel_primalBoundaryLift c.g₀ c.g₁ s ht, add_sub_cancel_right]
  have hF_st : Force s t =
      -((1 - c.α * c.ε) * pdhgLam c u s t + c.α * c.φ (pdhgGamma c u s t)) •
          gradient c.φ (pdhgGamma c u s t) +
        ((1 - t + c.ε * psi0 t) • c.g₀ s + (t + c.ε * psi1 t) • c.g₁ s) := by
    dsimp only [Force, pdhgForce, pdhgFullDual, pdhgFullCurve, pdhgExtraForce,
      pdhgLam, pdhgGamma, ℓ]
    rw [c.π_eq_mem hs]; exact oddTwoPeriodic_eq_of_mem_Icc _ ht
  have hrhs : Δ (heatCauchyPotential w0Ext s) t +
        (Δ (heatDuhamelPotential Force s) t + Force s t) + 0 +
        ((-c.ε * psi0 t) • c.g₀ s + (-c.ε * psi1 t) • c.g₁ s) =
      curveAccel (pdhgGamma c u s) t -
        ((1 - c.α * c.ε) * pdhgLam c u s t + c.α * c.φ (pdhgGamma c u s t)) •
          gradient c.φ (pdhgGamma c u s t) := by
    rw [add_zero, show ∀ a b c' d : ℝ³, a + (b + c') + d = (a + b) + c' + d from
      fun _ _ _ _ ↦ by abel, hΔ_γ, hF_st]; module
  exact (hsum.congr_deriv hrhs).congr
    (fun s' hs' ↦ congrFun (hγ_eq s' hs') t) (congrFun (hγ_eq s hs) t)

private lemma pdhgPde_verify_solution (c : PdhgCtx) {w₀ : ℝ → ℝ³}
    (hw₀_eq : ∀ t, w₀ t = c.γ₀ t - lineInitCurve c.p c.q t - primalBoundaryLift c.g₀ c.g₁ 0 t)
    {w_lam₀ : ℝ → ℝ}
    (hw_lam₀_eq : ∀ t, w_lam₀ t = c.lam₀ t - ((1 - t) * c.a₀ + t * c.a₁))
    (hℓ_C2 : ContDiff ℝ 2 (lineInitCurve c.p c.q))
    (hℓ_vel : ∀ t, deriv (lineInitCurve c.p c.q) t = c.q - c.p)
    {w0Ext : ℝ → ℝ³} (hw0Ext_eq : w0Ext = oddTwoPeriodic w₀) (hw0Ext_C2 : ContDiff ℝ 2 w0Ext)
    {lam0Ext : ℝ → ℝ} (hlam0Ext_eq : lam0Ext = oddTwoPeriodic w_lam₀)
    {M_w₁ M_w₂ : ℝ} (hM_w₀ : ∀ y, ‖w0Ext y‖ ≤ c.M_w₀)
    (hM_w₁ : ∀ y, ‖fderiv ℝ w0Ext y‖ ≤ M_w₁) (hM_w₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ w0Ext) y‖ ≤ M_w₂)
    {u : PdhgSpace c.T} (hu_mem : u ∈ pdhgBallSet c)
    (hu1_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).1 = pdhgPsi1 c lam0Ext u (s, t))
    (hu2_eq : ∀ (s : Set.Icc (0 : ℝ) c.T) (t : ℝ), (u (s, t)).2 = pdhgPsi2 c w0Ext u (s, t))
    (hPhi_prop : Continuous (Function.uncurry (pdhgPhi c u)) ∧ (∀ r t, |pdhgPhi c u r t| ≤ c.M_φ) ∧
      (∀ r t, pdhgPhi c u r (-t) = -pdhgPhi c u r t) ∧
      (∀ r t, pdhgPhi c u r (t + 2) = pdhgPhi c u r t))
    (hForce_prop : Continuous (Function.uncurry (pdhgForce c u)) ∧
      (∀ r t, ‖pdhgForce c u r t‖ ≤ c.M_F) ∧
      (∀ r t, pdhgForce c u r (-t) = -pdhgForce c u r t) ∧
      (∀ r t, pdhgForce c u r (t + 2) = pdhgForce c u r t))
    {L_u1 : ℝ≥0} (hu1_lip : ∀ r : ℝ, LipschitzWith L_u1 (fun t : ℝ ↦ (u (c.π r, t)).1))
    {L_Force_x : ℝ≥0} (hForce_holder : ∀ r : ℝ, HolderWith L_Force_x 1 (pdhgForce c u r)) :
    IsPdhgPdeSolution c.φ c.ε c.α c.p c.q (Set.Icc 0 c.T) (pdhgLam c u) (pdhgGamma c u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, pdhgLam c u 0 t = c.lam₀ t ∧ pdhgGamma c u 0 t = c.γ₀ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |pdhgLam c u c.T t| ≤ c.M_lam₀ + 1 / 2) ∧
      (∃ L_T : NNReal, LipschitzOnWith L_T (pdhgLam c u c.T) (Set.Icc 0 1)) ∧
      ContDiffOn ℝ 2 (pdhgGamma c u c.T) (Set.Icc 0 1) ∧
      pdhgGamma c u c.T 0 = c.p ∧ pdhgGamma c u c.T 1 = c.q ∧
      curveAccel (pdhgGamma c u c.T) 0 = ((1 - c.α * c.ε) * pdhgLam c u c.T 0) • gradient c.φ c.p ∧
      curveAccel (pdhgGamma c u c.T) 1 =
        ((1 - c.α * c.ε) * pdhgLam c u c.T 1) • gradient c.φ c.q := by
  let ℓ := lineInitCurve c.p c.q; let Force := pdhgForce c u
  have hduh_C2_all : ∀ s ∈ Set.Icc (0 : ℝ) c.T, ContDiff ℝ 2 (heatDuhamelPotential Force s) := by
    intro s hs; rcases hs.1.eq_or_lt with rfl | hs_pos
    · rw [heatDuhamelPotential_zero]; exact contDiff_const
    · exact contDiff_heatDuhamelPotential_of_holderWith hForce_prop.1.stronglyMeasurable
        (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hForce_prop.2.1 r y)
        (ae_of_all _ hForce_holder) zero_lt_one hs_pos
  have hu2_C2_all : ∀ s ∈ Set.Icc (0 : ℝ) c.T, ContDiff ℝ 2 (fun x ↦ (u (c.π s, x)).2) :=
    fun s hs ↦ by
    rw [show (fun x ↦ (u (c.π s, x)).2) = fun x ↦
        heatCauchyPotential w0Ext s x + heatDuhamelPotential Force s x from
      funext fun x ↦ by rw [c.π_eq_mem hs, hu2_eq ⟨s, hs⟩ x]; rfl]
    exact (contDiff_heatCauchyPotential_two hw0Ext_C2 hM_w₁ hM_w₂ s).add (hduh_C2_all s hs)
  have hγ_C2_all : ∀ s ∈ Set.Icc (0 : ℝ) c.T, ContDiff ℝ 2 (pdhgGamma c u s) := fun s hs ↦ by
    rw [show pdhgGamma c u s = fun x ↦ (u (c.π s, x)).2 + ℓ x + primalBoundaryLift c.g₀ c.g₁ s x
      from rfl]
    exact ((hu2_C2_all s hs).add hℓ_C2).add (contDiff_primalBoundaryLift c.g₀ c.g₁ s)
  have hT_mem : c.T ∈ Set.Icc (0 : ℝ) c.T := ⟨c.hT_pos.le, le_rfl⟩
  have hsol : IsPdhgPdeSolution c.φ c.ε c.α c.p c.q (Set.Icc 0 c.T)
      (pdhgLam c u) (pdhgGamma c u) := by
    refine isPdhgPdeSolution_iff.mpr ⟨?_, fun s hs ↦ ⟨?_, (hγ_C2_all s hs).contDiffOn⟩,
        fun s hs t ht ↦ ⟨pdhgPde_verify_dual_eq c hu1_eq hPhi_prop.1 hs ht,
          pdhgPde_verify_primal_eq c hℓ_C2 hℓ_vel hw0Ext_C2 hM_w₀ hM_w₁ hM_w₂ hu2_eq hForce_prop
            hForce_holder hduh_C2_all hs ht⟩⟩
    · intro s _; obtain ⟨_, h20, _, h21⟩ := pdhgBallSet_ends_pi c hu_mem s
      exact ⟨by simp [pdhgGamma, h20, primalBoundaryLift_zero],
        by simp [pdhgGamma, h21, primalBoundaryLift_one]⟩
    · exact ((continuous_fst.comp (u.continuous.comp (continuous_const.prodMk continuous_id))).add
        ((continuous_dualBoundaryLift c.ε c.a₀ c.a₁).comp
          (continuous_const.prodMk continuous_id))).continuousOn
  have hacc_T : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      deriv (deriv (fun x ↦ (u (c.π c.T, x)).2)) t = 0 →
      curveAccel (pdhgGamma c u c.T) t = (1 - t) • c.g₀ c.T + t • c.g₁ c.T := fun t ht hdd ↦ by
    have hu2_C2 := hu2_C2_all c.T hT_mem
    have hacc_u2 : curveAccel (fun x ↦ (u (c.π c.T, x)).2) t = 0 := by
      rw [curveAccel_eq_deriv_deriv_of_contDiff ht hu2_C2, hdd]
    have hacc_ℓ : curveAccel ℓ t = 0 := by
      rw [curveAccel_eq_deriv_deriv_of_contDiff ht hℓ_C2, funext hℓ_vel, deriv_const]
    have h1 := curveAccel_add ht (hu2_C2.add hℓ_C2).contDiffOn
      (contDiff_primalBoundaryLift c.g₀ c.g₁ c.T).contDiffOn
    have h2 := curveAccel_add ht hu2_C2.contDiffOn hℓ_C2.contDiffOn
    change curveAccel (pdhgGamma c u c.T) t = _
    rw [show pdhgGamma c u c.T = fun x ↦
        (u (c.π c.T, x)).2 + ℓ x + primalBoundaryLift c.g₀ c.g₁ c.T x from rfl,
      h1, h2, hacc_u2, hacc_ℓ, zero_add, zero_add, curveAccel_primalBoundaryLift c.g₀ c.g₁ c.T ht]
  have hu2_dd := deriv_deriv_eq_zero_of_odd_twoPeriodic (hu2_C2_all c.T hT_mem)
    (fun t ↦ congrArg Prod.snd (hu_mem.2.2.2 (c.π c.T) t).1)
    (fun t ↦ congrArg Prod.snd (hu_mem.2.2.2 (c.π c.T) t).2)
  refine ⟨hsol, fun t ht ↦ ?_,
      fun t ht ↦ by simpa only [pdhgLam, c.π_eq_mem hT_mem] using hu_mem.2.2.1 ⟨c.T, hT_mem⟩ t ht,
      ⟨L_u1 + (Real.exp (-c.ε * c.T) * |c.a₁ - c.a₀|).toNNReal, ((hu1_lip c.T).add
        (lipschitzWith_dualBoundaryLift c.ε c.a₀ c.a₁ c.T)).lipschitzOnWith⟩,
      (hsol.2.1 c.T hT_mem).2, (hsol.1 c.T hT_mem).1, (hsol.1 c.T hT_mem).2, ?_, ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) c.T := ⟨le_rfl, c.hT_pos.le⟩
    refine ⟨?_, ?_⟩
    · change (u (c.π 0, t)).1 + dualBoundaryLift c.ε c.a₀ c.a₁ 0 t = c.lam₀ t
      rw [c.π_eq_mem h0_mem, hu1_eq ⟨0, h0_mem⟩ t]
      change Real.exp (-c.ε * 0) * lam0Ext t +
        (∫ r in (0 : ℝ)..0, Real.exp (-c.ε * (0 - r)) * pdhgPhi c u r t) +
        dualBoundaryLift c.ε c.a₀ c.a₁ 0 t = c.lam₀ t
      rw [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero,
        dualBoundaryLift_zero_s, hlam0Ext_eq, oddTwoPeriodic_eq_of_mem_Icc w_lam₀ ht, hw_lam₀_eq]
      ring
    · change (u (c.π 0, t)).2 + ℓ t + primalBoundaryLift c.g₀ c.g₁ 0 t = c.γ₀ t
      rw [c.π_eq_mem h0_mem, hu2_eq ⟨0, h0_mem⟩ t]
      change heatCauchyPotential w0Ext 0 t + heatDuhamelPotential Force 0 t + ℓ t +
        primalBoundaryLift c.g₀ c.g₁ 0 t = c.γ₀ t
      rw [heatCauchyPotential_zero, heatDuhamelPotential_zero, Pi.zero_apply, add_zero,
        hw0Ext_eq, oddTwoPeriodic_eq_of_mem_Icc w₀ ht, hw₀_eq]; module
  · rw [hacc_T 0 ⟨le_rfl, zero_le_one⟩ hu2_dd.1,
      show pdhgLam c u c.T 0 = Real.exp (-c.ε * c.T) * c.a₀ by
        dsimp only [pdhgLam]; rw [c.π_eq_mem hT_mem, (pdhgBallSet_ends c hu_mem ⟨c.T, hT_mem⟩).1,
          Prod.fst_zero, zero_add, dualBoundaryLift_zero_t]]
    dsimp only [PdhgCtx.g₀, pdhgLiftVec, PdhgCtx.a₀]; simp
  · rw [hacc_T 1 ⟨zero_le_one, le_rfl⟩ hu2_dd.2,
      show pdhgLam c u c.T 1 = Real.exp (-c.ε * c.T) * c.a₁ by
        dsimp only [pdhgLam]; rw [c.π_eq_mem hT_mem, (pdhgBallSet_ends c hu_mem ⟨c.T, hT_mem⟩).2,
          Prod.fst_zero, zero_add, dualBoundaryLift_one_t]]
    dsimp only [PdhgCtx.g₁, pdhgLiftVec, PdhgCtx.a₁]; simp

/-- Local-in-time classical PDHG PDE step on a spatial subset $U \subseteq \mathbb{R}^3$ under the
sharp $0$th-order parabolic corner compatibility conditions at $t = 0, 1$, with explicit
time step $T$ and propagated terminal bounds and compatibility at $s = T$. -/
theorem pdhgPde_local_step_on_set {φ : ℝ³ → ℝ} {K : NNReal} (ε α : ℝ) {p q : ℝ³}
    (U : Set ℝ³)
    (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    (hφp : φ p = 0) (hφq : φ q = 0)
    {lam₀ : ℝ → ℝ} {L₀ : NNReal} (hlam₀_lip : LipschitzOnWith L₀ lam₀ (Set.Icc 0 1))
    {γ₀ : ℝ → ℝ³} (hγ₀_C2 : ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hcompat0 : curveAccel γ₀ 0 = ((1 - α * ε) * lam₀ 0) • gradient φ p)
    (hcompat1 : curveAccel γ₀ 1 = ((1 - α * ε) * lam₀ 1) • gradient φ q)
    {M_lam₀ M_w₀ M_g M_φ : ℝ} (hM_lam₀_nn : 0 ≤ M_lam₀)
    (hlam₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam₀ t| ≤ M_lam₀)
    (hw₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖γ₀ t - lineInitCurve p q t -
        ((-(1 / 6 : ℝ) * t * (1 - t) * (2 - t)) •
            (((1 - α * ε) * lam₀ 0) • gradient φ p) +
          (-(1 / 6 : ℝ) * t * (1 - t) * (1 + t)) •
            (((1 - α * ε) * lam₀ 1) • gradient φ q))‖ ≤ M_w₀)
    (hM_g_nn : 0 ≤ M_g) (hM_φ_nn : 0 ≤ M_φ)
    (hmem_U : ∀ {v : ℝ³} {r x : ℝ}, ‖v‖ ≤ M_w₀ + 1 / 2 →
      r ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 →
      v + lineInitCurve p q x +
        ((-(1 / 6 : ℝ) * x * (1 - x) * (2 - x)) •
            (((1 - α * ε) * (Real.exp (-ε * r) * lam₀ 0)) • gradient φ p) +
          (-(1 / 6 : ℝ) * x * (1 - x) * (1 + x)) •
            (((1 - α * ε) * (Real.exp (-ε * r) * lam₀ 1)) • gradient φ q)) ∈ U)
    (hM_g : ∀ z ∈ U, ‖gradient φ z‖ ≤ M_g)
    (hφ_lip_U : LipschitzOnWith M_g.toNNReal φ U)
    (hM_φ : ∀ z ∈ U, |φ z| ≤ M_φ) :
    let R₁ : ℝ := 2 * M_lam₀ + 1 / 2
    let C_c : ℝ := |1 - α * ε| * R₁ + |α| * M_φ
    let M_F : ℝ := C_c * M_g +
      (|1 - α * ε| * Real.exp |ε| * (M_lam₀ * ‖gradient φ p‖ + M_lam₀ * ‖gradient φ q‖)) *
        (1 + |ε|)
    let L_F : ℝ := (|1 - α * ε| + |α| * M_g) * M_g + C_c * (K : ℝ)
    let T : ℝ := min 1 (min (1 / (2 * (|ε| + 1))) (min (1 / (16 * (|ε| * M_lam₀ + 1)))
      (min (1 / (4 * (Real.exp |ε| * M_φ + 1))) (min (1 / (2 * (M_F + 1)))
        (min (1 / (2 * (Real.exp |ε| * M_g + 1))) (1 / (2 * (L_F + 1))))))))
    0 < T ∧ T ≤ 1 ∧
      ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
        IsPdhgPdeSolution φ ε α p q (Set.Icc 0 T) lam γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lam 0 t = lam₀ t ∧ γ 0 t = γ₀ t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |lam T t| ≤ M_lam₀ + 1 / 2) ∧
        (∃ L_T : NNReal, LipschitzOnWith L_T (lam T) (Set.Icc 0 1)) ∧
        ContDiffOn ℝ 2 (γ T) (Set.Icc 0 1) ∧
        γ T 0 = p ∧ γ T 1 = q ∧
        curveAccel (γ T) 0 = ((1 - α * ε) * lam T 0) • gradient φ p ∧
        curveAccel (γ T) 1 = ((1 - α * ε) * lam T 1) • gradient φ q := by
  intro R₁ C_c M_F L_F T
  have hM_w₀_nn : 0 ≤ M_w₀ := by
    simpa [hγ₀_0, lineInitCurve_zero] using hw₀_bdd 0 ⟨le_rfl, zero_le_one⟩
  let c : PdhgCtx :=
    { φ := φ, K := K, ε := ε, α := α, p := p, q := q, U := U, hφ := hφ, hgrad_lip := hgrad_lip
      hφp := hφp, hφq := hφq, lam₀ := lam₀, L₀ := L₀, hlam₀_lip := hlam₀_lip, γ₀ := γ₀
      hγ₀_C2 := hγ₀_C2, hγ₀_0 := hγ₀_0, hγ₀_1 := hγ₀_1, hcompat0 := hcompat0, hcompat1 := hcompat1
      M_lam₀ := M_lam₀, M_w₀ := M_w₀, M_g := M_g, M_φ := M_φ, hM_lam₀_nn := hM_lam₀_nn
      hlam₀_bdd := hlam₀_bdd, hw₀_bdd := fun t ht ↦ by
        simpa only [primalBoundaryLift_apply, psi0_apply, psi1_apply, pdhgLiftVec, mul_zero,
          Real.exp_zero, one_mul] using hw₀_bdd t ht
      hM_w₀_nn := hM_w₀_nn, hM_g_nn := hM_g_nn, hM_φ_nn := hM_φ_nn
      hmem_U := fun {v r x} hv hr hx ↦ by
        simpa only [primalBoundaryLift_apply, psi0_apply, psi1_apply,
          pdhgLiftVec] using hmem_U hv hr hx
      hM_g := hM_g, hφ_lip_U := hφ_lip_U, hM_φ := hM_φ }
  let w₀ : ℝ → ℝ³ := fun t ↦ γ₀ t - lineInitCurve p q t - primalBoundaryLift c.g₀ c.g₁ 0 t
  let w_lam₀ : ℝ → ℝ := fun t ↦ lam₀ t - ((1 - t) * c.a₀ + t * c.a₁)
  obtain ⟨hℓ_C2, hℓ_vel, hℓ_acc⟩ := lineInitCurve_properties p q
  have hw₀_0 : w₀ 0 = 0 := by simp [w₀, hγ₀_0, primalBoundaryLift_zero]
  have hw₀_1 : w₀ 1 = 0 := by simp [w₀, hγ₀_1, primalBoundaryLift_one]
  have hw₀_C2 : ContDiffOn ℝ 2 w₀ (Set.Icc 0 1) :=
    (hγ₀_C2.sub hℓ_C2.contDiffOn).sub (contDiff_primalBoundaryLift c.g₀ c.g₁ 0).contDiffOn
  have hw₀_acc : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      curveAccel w₀ t = curveAccel γ₀ t - ((1 - t) • c.g₀ 0 + t • c.g₁ 0) := fun t ht ↦ by
    have hsub := curveAccel_sub ht (hγ₀_C2.sub hℓ_C2.contDiffOn)
      (contDiff_primalBoundaryLift c.g₀ c.g₁ 0).contDiffOn
    have hsub1 := curveAccel_sub ht hγ₀_C2 hℓ_C2.contDiffOn; change curveAccel w₀ t = _
    rw [hsub, hsub1, hℓ_acc t ht, curveAccel_primalBoundaryLift c.g₀ c.g₁ 0 ht, sub_zero]
  have hw₀_acc0 : curveAccel w₀ 0 = 0 := by
    rw [hw₀_acc 0 ⟨le_rfl, zero_le_one⟩, hcompat0]
    dsimp only [c, PdhgCtx.g₀, pdhgLiftVec, PdhgCtx.a₀]; simp
  have hw₀_acc1 : curveAccel w₀ 1 = 0 := by
    rw [hw₀_acc 1 ⟨zero_le_one, le_rfl⟩, hcompat1]
    dsimp only [c, PdhgCtx.g₁, pdhgLiftVec, PdhgCtx.a₁]; simp
  let w0Ext : ℝ → ℝ³ := oddTwoPeriodic w₀; let lam0Ext : ℝ → ℝ := oddTwoPeriodic w_lam₀
  have hw0Ext_C2 : ContDiff ℝ 2 w0Ext :=
    contDiff_oddTwoPeriodic_curve hw₀_C2 hw₀_0 hw₀_1 hw₀_acc0 hw₀_acc1
  have hM_w₀_ext : ∀ y, ‖w0Ext y‖ ≤ c.M_w₀ := fun y ↦ norm_oddTwoPeriodic_le c.hw₀_bdd y
  obtain ⟨_, M_w₁, M_w₂, _, _, _, _, hM_w₁, hM_w₂⟩ :=
    exists_bounds_contDiff_two_periodic hw0Ext_C2 (oddTwoPeriodic_add_two w₀)
  have hw_lam₀_0 : w_lam₀ 0 = 0 := by dsimp [w_lam₀, PdhgCtx.a₀]; ring
  have hw_lam₀_1 : w_lam₀ 1 = 0 := by dsimp [w_lam₀, PdhgCtx.a₁]; ring
  have hw_lam₀_lip : LipschitzOnWith (L₀ + |c.a₁ - c.a₀|.toNNReal) w_lam₀ (Set.Icc 0 1) := by
    have hlin : LipschitzOnWith (|c.a₁ - c.a₀|.toNNReal)
        (fun t : ℝ ↦ (1 - t) * c.a₀ + t * c.a₁) (Set.Icc 0 1) := by
      rw [← funext (dualBoundaryLift_zero_s 0 c.a₀ c.a₁)]
      exact ((lipschitzWith_dualBoundaryLift 0 c.a₀ c.a₁ 0).weaken (by simp)).lipschitzOnWith
    exact hlam₀_lip.sub hlin
  have hlam0Ext_bd : ∀ y, |lam0Ext y| ≤ 2 * c.M_lam₀ := fun y ↦ by
    rw [← Real.norm_eq_abs]; refine norm_oddTwoPeriodic_le (F := ℝ) (fun x hx ↦ ?_) y
    rw [Real.norm_eq_abs]
    have hlin : |(1 - x) * c.a₀ + x * c.a₁| ≤ c.M_lam₀ := by
      rw [← dualBoundaryLift_zero_s 0 c.a₀ c.a₁ x]
      simpa using abs_dualBoundaryLift_le (ε := 0) c.ha₀ c.ha₁ 0 hx
    have htri : |w_lam₀ x| ≤ |lam₀ x| + |(1 - x) * c.a₀ + x * c.a₁| := by
      dsimp [w_lam₀]; exact abs_sub _ _
    linarith [hlam₀_bdd x hx]
  have hlam0Ext_eq_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ lam0x,
      lam0Ext x + ((1 - x) * c.a₀ + x * c.a₁) = lam0x → |lam0x| ≤ c.M_lam₀ := by
    intro x hx lam0x hsum; dsimp only [lam0Ext] at hsum
    rw [← hsum, oddTwoPeriodic_eq_of_mem_Icc w_lam₀ hx,
      show w_lam₀ x + ((1 - x) * c.a₀ + x * c.a₁) = lam₀ x by dsimp only [w_lam₀]; ring]
    exact hlam₀_bdd x hx
  obtain ⟨u, L_u1, L_Force_x, hu_mem, hu1_eq, hu2_eq, hPhi_prop, hForce_prop, hu1_lip,
      hForce_holder⟩ :=
        pdhgPde_fixedPoint c (lipschitzWith_oddTwoPeriodic hw_lam₀_lip hw_lam₀_0 hw_lam₀_1)
    (oddTwoPeriodic_neg hw_lam₀_0 hw_lam₀_1) (oddTwoPeriodic_add_two w_lam₀)
    hlam0Ext_bd hlam0Ext_eq_Icc hw0Ext_C2 (oddTwoPeriodic_neg hw₀_0 hw₀_1)
    (oddTwoPeriodic_add_two w₀) hM_w₀_ext hM_w₁ hM_w₂
  exact ⟨c.hT_pos, c.hT_le_one, _, _, pdhgPde_verify_solution c (fun _ ↦ rfl) (fun _ ↦ rfl)
    hℓ_C2 hℓ_vel rfl hw0Ext_C2 rfl hM_w₀_ext hM_w₁ hM_w₂ hu_mem hu1_eq hu2_eq
    hPhi_prop hForce_prop hu1_lip hForce_holder⟩

/-- Local-in-time classical existence for the high-resolution PDHG PDE system (Theorem 3,
`Geodesic_Approximation_Final.tex`, lines 436–448): if $\nabla\varphi$ is globally Lipschitz and
$(\lambda_0, \gamma_0)$ satisfy the sharp $0$th-order corner compatibility conditions at
$t = 0, 1$, then there exist $T > 0$ and $(\lambda, \gamma)$ solving `IsPdhgPdeSolution` on
$[0, T] \times [0, 1]$ with initial data $(\lambda_0, \gamma_0)$ at $s = 0$. -/
theorem pdhgPde_exists_local_classical {φ : ℝ³ → ℝ} {K : NNReal} (ε α : ℝ) {p q : ℝ³}
    (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    (hφp : φ p = 0) (hφq : φ q = 0)
    {lam₀ : ℝ → ℝ} {L₀ : NNReal} (hlam₀_lip : LipschitzOnWith L₀ lam₀ (Set.Icc 0 1))
    {γ₀ : ℝ → ℝ³} (hγ₀_C2 : ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hcompat0 : curveAccel γ₀ 0 = ((1 - α * ε) * lam₀ 0) • gradient φ p)
    (hcompat1 : curveAccel γ₀ 1 = ((1 - α * ε) * lam₀ 1) • gradient φ q) :
    ∃ T > 0, ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
      IsPdhgPdeSolution φ ε α p q (Set.Icc 0 T) lam γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lam 0 t = lam₀ t ∧ γ 0 t = γ₀ t) := by
  let M_lam₀ : ℝ := |lam₀ 0| + (L₀ : ℝ)
  have hM_lam₀_nn : 0 ≤ M_lam₀ := add_nonneg (abs_nonneg _) L₀.coe_nonneg
  have hlam₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam₀ t| ≤ M_lam₀ := fun t ht ↦ by
    have h := hlam₀_lip.norm_sub_le ht ⟨le_rfl, zero_le_one⟩
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    have htri : |lam₀ t| ≤ |lam₀ 0| + |lam₀ t - lam₀ 0| := by
      simpa only [Real.norm_eq_abs] using norm_le_insert' (lam₀ t) (lam₀ 0)
    linarith [mul_le_of_le_one_right L₀.coe_nonneg ht.2]
  let g₀ := pdhgLiftVec ε α (lam₀ 0) (gradient φ p)
  let g₁ := pdhgLiftVec ε α (lam₀ 1) (gradient φ q)
  let w₀ : ℝ → ℝ³ := fun t ↦ γ₀ t - lineInitCurve p q t - primalBoundaryLift g₀ g₁ 0 t
  have hw₀_cont : ContinuousOn w₀ (Set.Icc 0 1) :=
    (hγ₀_C2.continuousOn.sub (lineInitCurve_properties p q).1.continuous.continuousOn).sub
      (contDiff_primalBoundaryLift g₀ g₁ 0).continuous.continuousOn
  obtain ⟨M_w₀, hw₀_bdd'⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₀_cont
  have hw₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖γ₀ t - lineInitCurve p q t -
        ((-(1 / 6 : ℝ) * t * (1 - t) * (2 - t)) • (((1 - α * ε) * lam₀ 0) • gradient φ p) +
          (-(1 / 6 : ℝ) * t * (1 - t) * (1 + t)) • (((1 - α * ε) * lam₀ 1) • gradient φ q))‖ ≤
        M_w₀ := fun t ht ↦ by
    simpa only [w₀, primalBoundaryLift_apply, psi0_apply, psi1_apply, g₀, g₁, pdhgLiftVec,
      mul_zero, Real.exp_zero, one_mul] using hw₀_bdd' t ht
  have hM_w₀_nn : 0 ≤ M_w₀ := by
    simpa [hγ₀_0, lineInitCurve_zero] using hw₀_bdd 0 ⟨le_rfl, zero_le_one⟩
  let B_pt : ℝ := (M_w₀ + 1 / 2) + (‖p‖ + ‖q‖) +
    |1 - α * ε| * Real.exp |ε| * (M_lam₀ * ‖gradient φ p‖ + M_lam₀ * ‖gradient φ q‖)
  have hB_pt_nn : 0 ≤ B_pt := by positivity
  let U : Set ℝ³ := Metric.closedBall (0 : ℝ³) B_pt
  have hmem_U : ∀ {v : ℝ³} {r x : ℝ}, ‖v‖ ≤ M_w₀ + 1 / 2 →
      r ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 →
      v + lineInitCurve p q x +
        ((-(1 / 6 : ℝ) * x * (1 - x) * (2 - x)) •
            (((1 - α * ε) * (Real.exp (-ε * r) * lam₀ 0)) • gradient φ p) +
          (-(1 / 6 : ℝ) * x * (1 - x) * (1 + x)) •
            (((1 - α * ε) * (Real.exp (-ε * r) * lam₀ 1)) • gradient φ q)) ∈ U := by
    intro v r x hv hr hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hℓ_bd : ‖lineInitCurve p q x‖ ≤ ‖p‖ + ‖q‖ := by
      rw [lineInitCurve_apply]
      have h1 : ‖(1 - x) • p + x • q‖ ≤ (1 - x) * ‖p‖ + x * ‖q‖ :=
        (norm_add_le ((1 - x) • p) (x • q)).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hx.2]), abs_of_nonneg hx.1])
      have h2 : (1 - x) * ‖p‖ + x * ‖q‖ ≤ 1 * ‖p‖ + 1 * ‖q‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith [hx.1]) (norm_nonneg p))
          (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg q))
      exact h1.trans (h2.trans_eq (by ring))
    have hg₀_bd : ‖g₀ r‖ ≤ |1 - α * ε| * Real.exp |ε| * (M_lam₀ * ‖gradient φ p‖) :=
      norm_pdhgLiftVec_le (ε := ε) (α := α) (hlam₀_bdd 0 ⟨le_rfl, zero_le_one⟩) (gradient φ p) hr
    have hg₁_bd : ‖g₁ r‖ ≤ |1 - α * ε| * Real.exp |ε| * (M_lam₀ * ‖gradient φ q‖) :=
      norm_pdhgLiftVec_le (ε := ε) (α := α) (hlam₀_bdd 1 ⟨zero_le_one, le_rfl⟩) (gradient φ q) hr
    have hpbl_bd : ‖psi0 x • g₀ r + psi1 x • g₁ r‖ ≤
        |1 - α * ε| * Real.exp |ε| * (M_lam₀ * ‖gradient φ p‖ + M_lam₀ * ‖gradient φ q‖) := by
      have htri : ‖psi0 x • g₀ r + psi1 x • g₁ r‖ ≤ |psi0 x| * ‖g₀ r‖ + |psi1 x| * ‖g₁ r‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs])
      have h1 := mul_le_mul (abs_psi0_le_one hx) hg₀_bd (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul (abs_psi1_le_one hx) hg₁_bd (norm_nonneg _) zero_le_one
      linarith
    have htri := (norm_add_le (v + lineInitCurve p q x) (psi0 x • g₀ r + psi1 x • g₁ r)).trans
      (add_le_add (norm_add_le v (lineInitCurve p q x)) le_rfl)
    rw [← psi0_apply x, ← psi1_apply x]
    change ‖v + lineInitCurve p q x + (psi0 x • g₀ r + psi1 x • g₁ r)‖ ≤ B_pt
    dsimp only [B_pt]; linarith
  let M_g : ℝ := ‖gradient φ 0‖ + (K : ℝ) * B_pt
  have hM_g_nn : 0 ≤ M_g := add_nonneg (norm_nonneg _) (mul_nonneg K.coe_nonneg hB_pt_nn)
  have hM_g : ∀ z ∈ U, ‖gradient φ z‖ ≤ M_g := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h := hgrad_lip.norm_sub_le z 0; rw [sub_zero] at h
    exact (norm_le_insert' (gradient φ z) (gradient φ 0)).trans
      (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)))
  have hφ_lip_U : LipschitzOnWith M_g.toNNReal φ U := by
    refine (convex_closedBall (0 : ℝ³) B_pt).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z _ ↦ (hφ z).hasGradientAt.hasFDerivAt.hasFDerivWithinAt) fun z hz ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact (hM_g z hz).trans (Real.le_coe_toNNReal M_g)
  let M_φ : ℝ := |φ 0| + M_g * B_pt
  have hM_φ_nn : 0 ≤ M_φ := add_nonneg (abs_nonneg _) (mul_nonneg hM_g_nn hB_pt_nn)
  have hM_φ : ∀ z ∈ U, |φ z| ≤ M_φ := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ B_pt := by
      dsimp only [U] at hz; rwa [Metric.mem_closedBall, dist_zero_right] at hz
    have htri : |φ z| ≤ |φ 0| + |φ z - φ 0| := by
      simpa only [Real.norm_eq_abs] using norm_le_insert' (φ z) (φ 0)
    have h := hφ_lip_U.norm_sub_le hz (Metric.mem_closedBall_self hB_pt_nn)
    rw [sub_zero, Real.norm_eq_abs, Real.coe_toNNReal _ hM_g_nn] at h
    exact htri.trans (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left hz_norm hM_g_nn)))
  obtain ⟨hT_pos, _, lam, γ, hsol, hinit, _⟩ :=
    pdhgPde_local_step_on_set ε α U hφ hgrad_lip hφp hφq hlam₀_lip hγ₀_C2 hγ₀_0 hγ₀_1
      hcompat0 hcompat1 hM_lam₀_nn hlam₀_bdd hw₀_bdd hM_g_nn hM_φ_nn hmem_U hM_g hφ_lip_U hM_φ
  exact ⟨_, hT_pos, lam, γ, hsol, hinit⟩

/-- Non-degenerate unit-sphere witness for `pdhgPde_exists_local_classical` on
$\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$ with orthogonal unit endpoints $e_0, e_1 \in S^2$,
$\lambda_0 = 0$, straight-line initial curve $\gamma_0(t) = (1 - t)e_0 + t e_1$, $\varepsilon = 1$,
and $\alpha = 3 / 4$. -/
theorem pdhgPde_exists_local_classical_sphere_witness :
    ∃ T > 0, ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
      IsPdhgPdeSolution (fun x : ℝ³ ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)) 1 (3 / 4)
        (stdBasisVec 0) (stdBasisVec 1) (Set.Icc 0 T) lam γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          lam 0 t = zeroDualInit t ∧ γ 0 t = lineInitCurve (stdBasisVec 0) (stdBasisVec 1) t) := by
  let φ : ℝ³ → ℝ := fun x ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
  have hφ_grad : ∀ x : ℝ³, HasGradientAt φ x x := fun x ↦ by
    have hfd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)).const_smul
      (1 / 2 : ℝ)
    refine hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]; ring
  have hgrad : gradient φ = id := funext fun x ↦ (hφ_grad x).gradient
  obtain ⟨hℓ_C2, _, hℓ_acc⟩ := lineInitCurve_properties (stdBasisVec 0) (stdBasisVec 1)
  exact pdhgPde_exists_local_classical 1 (3 / 4)
    (fun x ↦ (hφ_grad x).differentiableAt) (by rw [hgrad]; exact LipschitzWith.id)
    (by simp [φ, norm_stdBasisVec]) (by simp [φ, norm_stdBasisVec])
    (LipschitzWith.const 0).lipschitzOnWith hℓ_C2.contDiffOn
    (lineInitCurve_zero _ _) (lineInitCurve_one _ _)
    (by simp [hℓ_acc 0 ⟨le_rfl, zero_le_one⟩]) (by simp [hℓ_acc 1 ⟨zero_le_one, le_rfl⟩])

/-- Non-degenerate nonzero-boundary-dual witness for `pdhgPde_exists_local_classical` on the
horizontal plane $\varphi(x) = \langle e_2, x \rangle$ with endpoints $e_0, e_1$, constant nonzero
initial dual multiplier $\lambda_0 \equiv 1$, matching quadratic initial curve
$\gamma_0(t) = (1 - t)e_0 - \frac{1}{8}(1 - t)t\,e_2 + t e_1$, $\varepsilon = 1$, and
$\alpha = 3 / 4$. -/
theorem pdhgPde_exists_local_classical_nonzero_dual_witness :
    ∃ T > 0, ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
      IsPdhgPdeSolution (fun x : ℝ³ ↦ ⟪stdBasisVec 2, x⟫_ℝ) 1 (3 / 4)
        (stdBasisVec 0) (stdBasisVec 1) (Set.Icc 0 T) lam γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          lam 0 t = 1 ∧
          γ 0 t = randomQuadInitCurve (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2)
            (-(1 / 8)) t) ∧
        lam 0 0 ≠ 0 ∧ lam 0 1 ≠ 0 := by
  let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
  let γ₀ := randomQuadInitCurve (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (-(1 / 8))
  have hφ_grad : ∀ x : ℝ³, HasGradientAt φ (stdBasisVec 2) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ ℝ³ (stdBasisVec 2)).hasFDerivAt
  have hgrad : gradient φ = fun _ ↦ stdBasisVec 2 := funext fun x ↦ (hφ_grad x).gradient
  have hγ₀_eq : ∀ t, γ₀ t = lineInitCurve (stdBasisVec 0) (stdBasisVec 1) t +
      (-(1 / 8 : ℝ) * (1 - t) * t) • stdBasisVec 2 := fun t ↦ by
    simp only [γ₀, randomQuadInitCurve_apply, lineInitCurve_apply]; module
  have hγ₀_C2 : ContDiff ℝ 2 γ₀ := by
    rw [funext hγ₀_eq]
    exact (lineInitCurve_properties (stdBasisVec 0) (stdBasisVec 1)).1.add
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_id).smul contDiff_const)
  have hγ₀_acc : ∀ t ∈ Set.Icc (0 : ℝ) 1, curveAccel γ₀ t = (1 / 4 : ℝ) • stdBasisVec 2 := by
    intro t ht; rw [curveAccel_eq_deriv_deriv_of_contDiff ht hγ₀_C2]
    have h1 : deriv γ₀ = fun x ↦
        (stdBasisVec 1 - stdBasisVec 0) + (-(1 / 8 : ℝ) * (1 - 2 * x)) • stdBasisVec 2 := by
      funext x
      have hd_poly : HasDerivAt (fun y : ℝ ↦ -(1 / 8 : ℝ) * (1 - y) * y)
          (-(1 / 8 : ℝ) * (1 - 2 * x)) x := by
        rw [show (fun y : ℝ ↦ -(1 / 8 : ℝ) * (1 - y) * y) =
            fun y : ℝ ↦ -(1 / 8 : ℝ) * (y - y ^ 2) from funext fun y ↦ by ring]
        exact (((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).const_mul (-(1 / 8 : ℝ))).congr_deriv
          (by simp)
      have hℓ_d : HasDerivAt (lineInitCurve (stdBasisVec 0) (stdBasisVec 1))
          (stdBasisVec 1 - stdBasisVec 0) x :=
        ((((hasDerivAt_id x).const_sub 1).smul_const (stdBasisVec 0)).fun_add
          ((hasDerivAt_id x).smul_const (stdBasisVec 1))).congr_deriv (by module)
      rw [funext hγ₀_eq]; exact (hℓ_d.fun_add (hd_poly.smul_const (stdBasisVec 2))).deriv
    rw [h1]
    have hd_c : HasDerivAt (fun x : ℝ ↦ -(1 / 8 : ℝ) * (1 - 2 * x)) (1 / 4 : ℝ) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
        (-(1 / 8 : ℝ))).congr_deriv (by norm_num)
    exact (((hasDerivAt_const t ((stdBasisVec 1 : ℝ³) - stdBasisVec 0)).fun_add
      (hd_c.smul_const (stdBasisVec 2 : ℝ³))).congr_deriv (zero_add _)).deriv
  obtain ⟨T, hT_pos, lam, γ, hsol, hinit⟩ := pdhgPde_exists_local_classical 1 (3 / 4)
    (fun x ↦ (hφ_grad x).differentiableAt) (by rw [hgrad]; exact LipschitzWith.const _)
    (by simp [φ]) (by simp [φ])
    ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith : LipschitzOnWith 0 (fun _ : ℝ ↦ (1 : ℝ)) _)
    hγ₀_C2.contDiffOn (randomQuadInitCurve_zero _ _ _ _) (randomQuadInitCurve_one _ _ _ _)
    (by rw [hγ₀_acc 0 ⟨le_rfl, zero_le_one⟩, hgrad]; norm_num)
    (by rw [hγ₀_acc 1 ⟨zero_le_one, le_rfl⟩, hgrad]; norm_num)
  exact ⟨T, hT_pos, lam, γ, hsol, hinit,
    by rw [(hinit 0 ⟨le_rfl, zero_le_one⟩).1]; norm_num,
    by rw [(hinit 1 ⟨zero_le_one, le_rfl⟩).1]; norm_num⟩

end Papers.arxiv_2601_23244

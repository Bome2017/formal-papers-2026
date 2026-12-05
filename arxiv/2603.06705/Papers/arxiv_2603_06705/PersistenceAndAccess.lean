module

/-
Source paper attribution (adapted work):
- Title: Constructal Evolution as a Nonsmooth Dynamical System:
  Stability and Selection of Flow Architectures
- Author: Pascal Stiefenhofer (Newcastle University, United Kingdom)
- Copyright: Copyright (c) 2026 Pascal Stiefenhofer
- Source: https://arxiv.org/abs/2603.06705 (arXiv:2603.06705v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
- Modifications: Adapted into a Lean 4 formalization and disproof suite;
  no endorsement by the original author is implied.
-/

public import Papers.arxiv_2603_06705.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Sound Persistence, Fast-Transport Access, and Nonsmooth Dissipation Results

This module proves the mathematically sound upstream foundations and standalone propositions from
Section 2 of `arXiv:2603.06705v1` (`paper_00-5.tex`):

1. **Compact velocity boundedness and finite-horizon regularity** (`paper_00-5.tex:597-609`):
   Under Assumptions 2.1 (`IsFilippovRegularOn`) and 2.5 (`IsFiniteArchitecture`), velocities on
   $K$ are uniformly bounded, every viable finite-horizon trajectory is Lipschitz on $[0, T]$ and
   admits a finite horizon limit in $K$ (excluding finite-time blow-up), while weak Nagumo
   viability ($F(x) \cap T_K(x) \neq \emptyset$) is sharply distinguished from strong forward
   invariance (`Property 2.6`).
2. **Fast-transport Lax–Milgram well-posedness and access functional regularity**
   (`paper_00-5.tex:645-693`, Assumptions 2.8 and 2.9): uniform coercivity of a Lipschitz bilinear
   transport operator family on Hilbert space $V$ yields a unique quasi-steady response $u(x) \in V$
   depending Lipschitz-continuously on $x \in K$, and the induced Constructal access functional
   $\mathcal{R}(x) := \Phi(u(x), x)$ is Lipschitz on $K$ and attains its minimum on $K$.
3. **Nonsmooth Clarke chain-rule dissipation and monotone resistance stabilization**
   (`paper_00-5.tex:293-315, 755-786`, and standalone parts (i) and (iii) of Proposition 2.22,
   `paper_00-5.tex:1919-1932`): along any admissible trajectory $x : [0, \infty) \to K$ under
   `HasConstructalDissipation`, $t \mapsto \mathcal{R}(x(t))$ satisfies the integral dissipation
   inequality $\mathcal{R}(x(t_2)) - \mathcal{R}(x(t_1)) \le -\alpha \int_{t_1}^{t_2} \Psi(x(s))ds$,
   is antitone and bounded below, converges as $t \to \infty$, has finite total dissipation
   $\int_0^T \Psi(x(s))\,ds \le (\mathcal{R}(x(0)) - \mathcal{R}_{\min})/\alpha$, and any Clarke
   stationary point $0 \in \partial_C \mathcal{R}(x^\ast) + N_K(x^\ast)$ minimizes convex
   $\mathcal{R}$ over convex $K$ (uniquely under strict convexity).
4. **Convexity of the Euclidean matrix measure** (`paper_00-5.tex:1141-1147`, Remark 2.15):
   $\mu(A) = \lambda_{\max}((A + A^\top)/2)$ is convex and bounded on convex hulls by the maximum
   over generators.

## Main declarations

* `Papers.arxiv_2603_06705.exists_uniform_velocity_bound_of_isFilippovRegularOn`
* `Papers.arxiv_2603_06705.lipschitzOnWith_of_viable_isFilippovSolutionOn`
* `Papers.arxiv_2603_06705.not_isForwardInvariant_closedUnitBallField`
* `Papers.arxiv_2603_06705.fastTransportSol`
* `Papers.arxiv_2603_06705.lipschitzOnWith_fastTransportSol`
* `Papers.arxiv_2603_06705.exists_isMinOn_constructalAccessFunctional`
* `Papers.arxiv_2603_06705.resistance_sub_le_neg_integral_psi`
* `Papers.arxiv_2603_06705.resistance_antitone_and_bddBelow`
* `Papers.arxiv_2603_06705.exists_tendsto_resistance_atTop`
* `Papers.arxiv_2603_06705.integral_psi_le_resistance_drop`
* `Papers.arxiv_2603_06705.isMinOn_of_clarke_stationary_convex`
* `Papers.arxiv_2603_06705.euclideanMatrixMeasure_convexHull_le`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_06705

open scoped InnerProductSpace Matrix Pointwise Topology NNReal
open Filter MeasureTheory Metric Set

/-! ### 1. Compact velocity bounds, finite-horizon regularity, and viability vs. invariance -/

/-- Under Assumptions 2.1 (`IsFilippovRegularOn`) and 2.5 (`IsFiniteArchitecture`), the velocity
field $F$ is uniformly bounded across the compact admissible configuration set $K$
(`paper_00-5.tex:597-600`). -/
theorem exists_uniform_velocity_bound_of_isFilippovRegularOn {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ B := by
  choose δ hδ_pos B hB_nn hB_le using fun x : K ↦ hF.2.2.2.2 x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (δ x) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.2.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (δ x))
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine ⟨∑ x ∈ s, B x, Finset.sum_nonneg fun x _ ↦ hB_nn x, fun y hy v hv ↦ ?_⟩
  have hy_cov := hs hy
  rw [Set.mem_iUnion₂] at hy_cov
  obtain ⟨x, hx_mem, hy_ball⟩ := hy_cov
  exact (hB_le x y hy (Metric.mem_ball.mp hy_ball) v hv).trans
    (Finset.single_le_sum (fun j _ ↦ hB_nn j) hx_mem)

/-- Any finite-horizon Filippov trajectory remaining inside compact $K$ under `IsFilippovRegularOn`
is Lipschitz on `[0, T]` (`paper_00-5.tex:597-603`). -/
theorem lipschitzOnWith_of_viable_isFilippovSolutionOn {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F)
    {T : ℝ} {x : ℝ → ArchSpace n} (hx : IsFilippovSolutionOn F T x)
    (hmem : ∀ t ∈ Set.Icc 0 T, x t ∈ K) :
    ∃ M : ℝ≥0, LipschitzOnWith M x (Set.Icc 0 T) := by
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_velocity_bound_of_isFilippovRegularOn hK hF
  obtain ⟨v, hv_int, hrep, hv_ae⟩ := isFilippovSolutionOn_iff.mp hx
  let M : ℝ≥0 := ⟨B, hB_nn⟩
  have hmem_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), x t ∈ K :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hmem t ht
  have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ (M : ℝ) :=
    (hmem_ae.and hv_ae).mono fun t ⟨htK, hvt⟩ ↦ hB (x t) htK (v t) hvt
  exact ⟨M, ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep hbdd⟩

/-- Compactness of $K$ and `IsFilippovRegularOn` exclude finite-time blow-up: every viable
trajectory defined on the half-open interval `[0, T)` (`0 < T`) has a well-defined limit in $K$
as $t \to T^-$ (`paper_00-5.tex:600-603`). -/
theorem exists_horizon_limit_of_viable_isFilippovSolutionOn {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F)
    {T : ℝ} (hT : 0 < T) {x : ℝ → ArchSpace n}
    (hx : ∀ s ∈ Set.Ioo 0 T, IsFilippovSolutionOn F s x)
    (hmem : ∀ t ∈ Set.Ico 0 T, x t ∈ K) :
    ∃ xLim ∈ K, Tendsto x (𝓝[Set.Ico 0 T] T) (𝓝 xLim) := by
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_velocity_bound_of_isFilippovRegularOn hK hF
  let M : ℝ≥0 := ⟨B, hB_nn⟩
  have hLip : LipschitzOnWith M x (Set.Ico 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    let s : ℝ := max (max t₁ t₂) (T / 2)
    have hs : s ∈ Set.Ioo 0 T :=
      ⟨lt_of_lt_of_le (half_pos hT) (le_max_right _ _),
        max_lt (max_lt ht₁.2 ht₂.2) (half_lt_self hT)⟩
    have ht₁s : t₁ ∈ Set.Icc 0 s := ⟨ht₁.1, (le_max_left t₁ t₂).trans (le_max_left _ _)⟩
    have ht₂s : t₂ ∈ Set.Icc 0 s := ⟨ht₂.1, (le_max_right t₁ t₂).trans (le_max_left _ _)⟩
    have hsub : Set.Icc 0 s ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hs.2⟩
    obtain ⟨v, hv_int, hrep, hv_ae⟩ := isFilippovSolutionOn_iff.mp (hx s hs)
    have hmem_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 s)), x t ∈ K :=
      (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hmem t (hsub ht)
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 s)), ‖v t‖ ≤ (M : ℝ) :=
      (hmem_ae.and hv_ae).mono fun t ⟨htK, hvt⟩ ↦ hB (x t) htK (v t) hvt
    exact ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep hbdd ht₁s ht₂s
  have hT_cl : T ∈ closure (Set.Ico 0 T) := by
    rw [closure_Ico hT.ne]
    exact Set.right_mem_Icc.mpr hT.le
  have : (𝓝[Set.Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hT_cl
  have hcauchy : Cauchy (Filter.map x (𝓝[Set.Ico 0 T] T)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    set δ : ℝ := ε / (2 * ((M : ℝ) + 1))
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hδ : 0 < δ := by positivity
    refine ⟨x '' (Set.Ico 0 T ∩ Metric.ball T δ),
      Filter.image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds T hδ)), ?_⟩
    rintro _ ⟨t₁, ⟨ht₁_Ico, ht₁_ball⟩, rfl⟩ _ ⟨t₂, ⟨ht₂_Ico, ht₂_ball⟩, rfl⟩
    have hdist_le : dist (x t₁) (x t₂) ≤ (M : ℝ) * dist t₁ t₂ :=
      hLip.dist_le_mul t₁ ht₁_Ico t₂ ht₂_Ico
    have htri : dist t₁ t₂ < 2 * δ := by
      calc dist t₁ t₂ ≤ dist t₁ T + dist T t₂ := dist_triangle t₁ T t₂
        _ = dist t₁ T + dist t₂ T := by rw [dist_comm T t₂]
        _ < δ + δ := add_lt_add (Metric.mem_ball.mp ht₁_ball) (Metric.mem_ball.mp ht₂_ball)
        _ = 2 * δ := by ring
    calc dist (x t₁) (x t₂) ≤ (M : ℝ) * dist t₁ t₂ := hdist_le
      _ ≤ (M : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left htri.le M.2
      _ < ((M : ℝ) + 1) * (2 * δ) := by nlinarith
      _ = ε := by
        dsimp only [δ]
        field_simp [hM1.ne']
  obtain ⟨xLim, hxLim⟩ := CompleteSpace.complete hcauchy
  have hmem_ev : ∀ᶠ t in 𝓝[Set.Ico 0 T] T, x t ∈ K :=
    eventually_nhdsWithin_of_forall fun t ht ↦ hmem t ht
  exact ⟨xLim, hK.2.isClosed.mem_of_tendsto hxLim hmem_ev, hxLim⟩

/-- One-dimensional compact admissible interval $[0, 1] \subset \mathbb{R}^1$. -/
def unitIntervalArch : Set (ArchSpace 1) :=
  {x | x 0 ∈ Set.Icc 0 1}

/-- Constant unit closed-ball velocity field $F(x) = \overline{B}(0, 1)$ on $\mathbb{R}^1$. -/
def closedUnitBallField : ArchSpace 1 → Set (ArchSpace 1) :=
  fun _ ↦ Metric.closedBall 0 1

/-- `unitIntervalArch` satisfies Assumption 2.5 (`IsFiniteArchitecture`). -/
theorem isFiniteArchitecture_unitIntervalArch : IsFiniteArchitecture unitIntervalArch := by
  have heq : unitIntervalArch =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm '' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc 0 1) := by
    ext x
    simp only [unitIntervalArch, Set.mem_ofPred, Set.mem_image, Set.mem_univ_pi]
    refine ⟨fun hx ↦ ⟨fun _ ↦ x 0, fun _ ↦ hx, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      rfl
    · rintro ⟨y, hy, rfl⟩
      exact hy 0
  rw [isFiniteArchitecture_iff]
  refine ⟨⟨0, by simp [unitIntervalArch]⟩, ?_⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous

/-- `closedUnitBallField` satisfies Assumption 2.1 (`IsFilippovRegularOn`) on `unitIntervalArch`. -/
theorem isFilippovRegularOn_closedUnitBallField :
    IsFilippovRegularOn unitIntervalArch closedUnitBallField := by
  refine ⟨fun _ _ ↦ Metric.nonempty_closedBall.mpr zero_le_one,
    fun _ _ ↦ isCompact_closedBall 0 1,
    fun _ _ ↦ convex_closedBall 0 1,
    fun _ _ _ _ hU ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ hU⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, 1, zero_le_one, fun _ _ _ v hv ↦ by
      simpa [closedUnitBallField] using hv⟩⟩

/-- `closedUnitBallField` satisfies Assumption 2.2 (`IsViableOn`) on `unitIntervalArch`. -/
theorem isViableOn_closedUnitBallField :
    IsViableOn unitIntervalArch closedUnitBallField := by
  intro x hx
  exact ⟨0, by simp [closedUnitBallField], Optimization.zero_mem_bouligandTangentCone hx⟩

/-- `closedUnitBallField` satisfies Property 2.7 (`IsForwardCompleteOn`) on `unitIntervalArch`. -/
theorem isForwardCompleteOn_closedUnitBallField :
    IsForwardCompleteOn unitIntervalArch closedUnitBallField := by
  intro x₀ hx₀
  exact ⟨fun _ ↦ x₀, rfl,
    isFilippovSolution_const_of_zero_mem (by simp [closedUnitBallField]),
    fun _ _ ↦ hx₀⟩

/-- Weak Nagumo viability (`IsViableOn`: $F(x) \cap T_K(x) \neq \emptyset$) combined with
`IsFiniteArchitecture` and `IsFilippovRegularOn` does not imply strong forward invariance
(`IsForwardInvariant`, `paper_00-5.tex:247-256, 516-524`): `closedUnitBallField` on
`unitIntervalArch` admits the escaping trajectory $x(t) = -t e_0$. -/
theorem not_isForwardInvariant_closedUnitBallField :
    ¬ IsForwardInvariant unitIntervalArch closedUnitBallField := by
  intro hinv
  let e0 : ArchSpace 1 := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let γ : ℝ → ArchSpace 1 := fun t ↦ t • e0
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  have hsol : IsFilippovSolution closedUnitBallField γ := by
    rw [isFilippovSolution_iff]
    refine ⟨(continuous_id.smul continuous_const).continuousOn, fun T hT ↦ ?_⟩
    rw [isFilippovSolutionOn_iff]
    refine ⟨fun _ ↦ e0, intervalIntegrable_const, fun t _ ↦ ?_,
      Filter.Eventually.of_forall fun _ ↦ ?_⟩
    · simp [γ]
    · simp [closedUnitBallField, he0_norm]
  have h0 : γ 0 ∈ unitIntervalArch := by
    simp [γ, unitIntervalArch]
  have h1 := hinv γ hsol h0 1 zero_le_one
  have hval : (γ 1) 0 = -1 := by simp [γ, e0]
  have hmem : (γ 1) 0 ∈ Set.Icc (0 : ℝ) 1 := h1
  linarith [hmem.1]

/-! ### 2. Fast-transport Lax–Milgram well-posedness and Constructal access regularity -/

/-- Unique quasi-steady fast transport solution $u(x) \in V$ of the weak variational problem
$B(x)(u(x), w) = \langle f, w \rangle$ obtained via Lax–Milgram (`paper_00-5.tex:645-658`,
Assumption 2.8). -/
def fastTransportSol {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : ArchSpace n → V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ x, IsCoercive (B x))
    (f : V) (x : ArchSpace n) : V :=
  (hB x).continuousLinearEquivOfBilin.symm f

/-- Variational equation satisfied by `fastTransportSol`. -/
@[simp]
theorem fastTransportSol_bilin_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : ArchSpace n → V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ x, IsCoercive (B x))
    (f : V) (x : ArchSpace n) (w : V) :
    B x (fastTransportSol hB f x) w = ⟪f, w⟫_ℝ := by
  have h := (hB x).continuousLinearEquivOfBilin_apply (fastTransportSol hB f x) w
  simpa [fastTransportSol] using h.symm

/-- Uniqueness of the quasi-steady fast transport weak solution (`paper_00-5.tex:655`). -/
theorem eq_fastTransportSol_of_forall_bilin_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : ArchSpace n → V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ x, IsCoercive (B x))
    {f : V} {x : ArchSpace n} {u : V} (hu : ∀ w : V, B x u w = ⟪f, w⟫_ℝ) :
    u = fastTransportSol hB f x := by
  have hf : f = (hB x).continuousLinearEquivOfBilin u :=
    (hB x).unique_continuousLinearEquivOfBilin fun w ↦ (hu w).symm
  simpa [fastTransportSol] using
    congrArg (hB x).continuousLinearEquivOfBilin.symm hf.symm

/-- Uniform coercivity and Lipschitz dependence of the transport operator $x \mapsto B(x)$ on $K$
imply Lipschitz dependence of the quasi-steady solution $x \mapsto u(x)$ on $K$
(`paper_00-5.tex:650-658`, Assumption 2.8(iii)). -/
theorem lipschitzOnWith_fastTransportSol {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : Set (ArchSpace n)} {B : ArchSpace n → V →L[ℝ] V →L[ℝ] ℝ}
    (hB : ∀ x, IsCoercive (B x)) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x ∈ K, ∀ w : V, c * ‖w‖ * ‖w‖ ≤ B x w w)
    {L_B : ℝ≥0} (hLipB : LipschitzOnWith L_B B K) (f : V) :
    ∃ L_u : ℝ≥0, LipschitzOnWith L_u (fastTransportSol hB f) K := by
  have hnorm_u : ∀ y ∈ K, ‖fastTransportSol hB f y‖ ≤ ‖f‖ / c := fun y hy ↦ by
    set uy := fastTransportSol hB f y
    by_cases huy : ‖uy‖ = 0
    · rw [huy]
      exact div_nonneg (norm_nonneg f) hc.le
    · have huy_pos : 0 < ‖uy‖ := lt_of_le_of_ne (norm_nonneg uy) (Ne.symm huy)
      have h1 : c * ‖uy‖ * ‖uy‖ ≤ ‖f‖ * ‖uy‖ := by
        calc c * ‖uy‖ * ‖uy‖ ≤ B y uy uy := hcoerc y hy uy
          _ = ⟪f, uy⟫_ℝ := fastTransportSol_bilin_eq hB f y uy
          _ ≤ ‖f‖ * ‖uy‖ := real_inner_le_norm f uy
      have h2 : c * ‖uy‖ ≤ ‖f‖ := le_of_mul_le_mul_right h1 huy_pos
      exact (le_div_iff₀ hc).mpr (by linarith)
  let L_real : ℝ := (L_B : ℝ) * (‖f‖ / c) / c
  have hL_nn : 0 ≤ L_real := by positivity
  refine ⟨⟨L_real, hL_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  set ux := fastTransportSol hB f x
  set uy := fastTransportSol hB f y
  set d := ux - uy
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]
    exact mul_nonneg hL_nn (norm_nonneg _)
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    have hdiff : B x d d = (B y - B x) uy d := by
      have hlin : B x d d = B x ux d - B x uy d := by
        have hsub : B x d = B x ux - B x uy := (B x).map_sub ux uy
        rw [hsub]
        rfl
      have hfx : B x ux d = ⟪f, d⟫_ℝ := fastTransportSol_bilin_eq hB f x d
      have hfy : B y uy d = ⟪f, d⟫_ℝ := fastTransportSol_bilin_eq hB f y d
      rw [hlin, hfx, ← hfy]
      rfl
    have hco : c * ‖d‖ * ‖d‖ ≤ ‖B y - B x‖ * ‖uy‖ * ‖d‖ := by
      calc c * ‖d‖ * ‖d‖ ≤ B x d d := hcoerc x hx d
        _ = (B y - B x) uy d := hdiff
        _ ≤ ‖(B y - B x) uy d‖ := le_abs_self _
        _ ≤ ‖(B y - B x) uy‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
        _ ≤ ‖B y - B x‖ * ‖uy‖ * ‖d‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ uy
    have hc_d : c * ‖d‖ ≤ ‖B y - B x‖ * ‖uy‖ := le_of_mul_le_mul_right hco hd_pos
    have hBxy : ‖B y - B x‖ ≤ (L_B : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hLipB.dist_le_mul y hy x hx
    have hprod : ‖B y - B x‖ * ‖uy‖ ≤ (L_B : ℝ) * (‖f‖ / c) * ‖x - y‖ := by
      calc ‖B y - B x‖ * ‖uy‖ ≤ ((L_B : ℝ) * ‖x - y‖) * (‖f‖ / c) :=
            mul_le_mul hBxy (hnorm_u y hy) (norm_nonneg _) (by positivity)
        _ = (L_B : ℝ) * (‖f‖ / c) * ‖x - y‖ := by ring
    have hfin : ‖d‖ ≤ L_real * ‖x - y‖ := by
      rw [le_div_iff₀ hc] at *
      dsimp [L_real]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    exact hfin

/-- Under Assumptions 2.5 (`IsFiniteArchitecture`), 2.8, and 2.9 (`paper_00-5.tex:686-693`),
if $u : K \to V$ is Lipschitz on $K$ and $\Phi$ is Lipschitz on $u(K) \times K$, then the
Constructal access functional $\mathcal{R}(x) = \Phi(u(x), x)$ is Lipschitz on $K$ and attains
its minimum on $K$. -/
theorem exists_isMinOn_constructalAccessFunctional {n : ℕ} {V : Type*}
    [PseudoMetricSpace V] {K : Set (ArchSpace n)} (hK : IsFiniteArchitecture K)
    {u : ArchSpace n → V} {L_u L_Φ : ℝ≥0} (hu : LipschitzOnWith L_u u K)
    {Φ : V × ArchSpace n → ℝ} (hΦ : LipschitzOnWith L_Φ Φ ((u '' K) ×ˢ K)) :
    (∃ L_R : ℝ≥0, LipschitzOnWith L_R (constructalAccessFunctional u Φ) K) ∧
    (∃ xMin ∈ K, IsMinOn (constructalAccessFunctional u Φ) K xMin) := by
  have hpair : LipschitzOnWith (max L_u 1) (fun x : ArchSpace n ↦ (u x, x)) K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · calc dist (u x) (u y) ≤ (L_u : ℝ) * dist x y := hu.dist_le_mul x hx y hy
        _ ≤ (max L_u 1 : ℝ≥0) * dist x y := by
          gcongr
          exact le_max_left _ _
    · calc dist x y = (1 : ℝ) * dist x y := (one_mul _).symm
        _ ≤ (max L_u 1 : ℝ≥0) * dist x y := by
          gcongr
          exact_mod_cast le_max_right L_u 1
  have hmaps : Set.MapsTo (fun x : ArchSpace n ↦ (u x, x)) K ((u '' K) ×ˢ K) :=
    fun x hx ↦ ⟨Set.mem_image_of_mem u hx, hx⟩
  have hLipR : LipschitzOnWith (L_Φ * max L_u 1) (constructalAccessFunctional u Φ) K :=
    hΦ.comp hpair hmaps
  refine ⟨⟨L_Φ * max L_u 1, hLipR⟩, ?_⟩
  exact hK.2.exists_isMinOn hK.1 hLipR.continuousOn

/-! ### 3. Nonsmooth Clarke chain-rule dissipation and resistance stabilization -/

/-- Local Lipschitzness along a compact interval implies global Lipschitzness on `[0, T]`. -/
private lemma lipschitzOnWith_Icc_of_locally_lipschitz {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hloc : ∀ s ∈ Set.Icc 0 T, ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T,
        |u - s| < r → |v - s| < r → |g u - g v| ≤ C * |u - v|) :
    ∃ L : ℝ≥0, LipschitzOnWith L g (Set.Icc 0 T) := by
  choose r hr_pos C hC_nn hC_lip using fun s : Set.Icc 0 T ↦ hloc s.1 s.2
  have hcov : Set.Icc 0 T ⊆ ⋃ s : Set.Icc 0 T, Metric.ball s.1 (r s / 2) := fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨t, ht⟩))⟩
  obtain ⟨I, hI⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc 0 T ↦ Metric.ball s.1 (r s / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hI_ne : I.Nonempty := by
    have h0 := hI (Set.left_mem_Icc.mpr hT)
    rw [Set.mem_iUnion₂] at h0
    obtain ⟨s, hs, _⟩ := h0
    exact ⟨s, hs⟩
  let ρ : ℝ := I.inf' hI_ne fun s ↦ r s / 2
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hI_ne).mpr fun s _ ↦ half_pos (hr_pos s)
  let L_val : ℝ := I.sup' hI_ne C
  have hL_nn : 0 ≤ L_val := (hC_nn hI_ne.choose).trans (Finset.le_sup' C hI_ne.choose_spec)
  have hsmall : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |u - v| < ρ →
      |g u - g v| ≤ L_val * |u - v| := fun u hu v hv huv ↦ by
    have hu_cov := hI hu
    rw [Set.mem_iUnion₂] at hu_cov
    obtain ⟨s, hsI, hu_ball⟩ := hu_cov
    have hus_half : |u - s.1| < r s / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu_ball
    have hρ_le : ρ ≤ r s / 2 := Finset.inf'_le (fun j ↦ r j / 2) hsI
    have hus : |u - s.1| < r s := by linarith [hr_pos s]
    have hvs : |v - s.1| < r s := by
      have htri : |v - s.1| ≤ |v - u| + |u - s.1| := by
        simpa [abs_sub_comm] using abs_sub_le v u s.1
      rw [abs_sub_comm] at huv
      linarith
    exact (hC_lip s u hu v hv hus hvs).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hsI) (abs_nonneg _))
  refine ⟨⟨L_val, hL_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hstep : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
      |g b - g a| ≤ L_val * (b - a) := fun a b ha hb hab ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ρ)
    have hN_pos : 0 < N := by
      by_contra! hN0
      have hN_eq : N = 0 := Nat.le_zero.mp hN0
      subst hN_eq
      have hba : 0 ≤ (b - a) / ρ := div_nonneg (sub_nonneg.mpr hab) hρ_pos.le
      linarith
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hmesh : (b - a) / N < ρ := by
      rw [div_lt_iff₀ hN_real]
      have h1 := (div_lt_iff₀ hρ_pos).mp hN
      linarith
    let τ : ℕ → ℝ := fun k ↦ a + (k : ℝ) / N * (b - a)
    have hτ_mem : ∀ k ≤ N, τ k ∈ Set.Icc 0 T := fun k hk ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hk)
      refine ⟨?_, ?_⟩
      · dsimp [τ]
        nlinarith [ha.1, hab]
      · dsimp [τ]
        have hmul : (k : ℝ) / N * (b - a) ≤ 1 * (b - a) :=
          mul_le_mul_of_nonneg_right hk1 (sub_nonneg.mpr hab)
        linarith [hb.2]
    have htel : g b - g a = ∑ k ∈ Finset.range N, (g (τ (k + 1)) - g (τ k)) := by
      rw [Finset.sum_range_sub (fun k ↦ g (τ k)) N]
      have hτ0 : τ 0 = a := by simp [τ]
      have hτN : τ N = b := by
        dsimp [τ]
        rw [div_self hN_real.ne', one_mul, add_sub_cancel]
      rw [hτ0, hτN]
    calc |g b - g a|
        = |∑ k ∈ Finset.range N, (g (τ (k + 1)) - g (τ k))| := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range N, |g (τ (k + 1)) - g (τ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, L_val * ((b - a) / N) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hdiff_τ : τ (k + 1) - τ k = (b - a) / N := by
            dsimp [τ]
            push_cast
            field_simp [hN_real.ne']
            ring
          have habs_τ : |τ (k + 1) - τ k| = (b - a) / N := by
            rw [hdiff_τ, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hN_real.le)]
          have hle := hsmall (τ (k + 1)) (hτ_mem (k + 1) hk_lt) (τ k)
            (hτ_mem k hk_lt.le) (by rwa [habs_τ])
          rwa [habs_τ] at hle
      _ = L_val * (b - a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_real.ne']
  change dist (g x) (g y) ≤ L_val * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (g x) (g y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hstep x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep y x hy hx hyx

/-- Pointwise Clarke chain-rule inequality: if `R` is locally Lipschitz at `x s`, `x` has
derivative `v` at `s`, and `t ↦ R (x t)` has derivative `d` at `s`, then
`d ≤ clarkeDirDerivReal R (x s) v` (`eq:clarke_chain`, `paper_00-5.tex:759-763`). -/
theorem deriv_comp_le_clarkeDirDerivReal {n : ℕ} {R : ArchSpace n → ℝ}
    {x : ℝ → ArchSpace n} {v : ArchSpace n} {s d : ℝ}
    (hR : VariationalAnalysis.IsLocallyLipschitzAt R (x s))
    (hx : HasDerivAt x v s) (hg : HasDerivAt (fun t ↦ R (x t)) d s) :
    d ≤ clarkeDirDerivReal R (x s) v := by
  obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hR
  obtain ⟨hL_nn, U, hU_nhds, hU_lip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hL
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hsub0 : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun h (hh : (0 : ℝ) < h) ↦ ne_of_gt hh
  have hg_lim : Tendsto (fun h : ℝ ↦ (R (x (s + h)) - R (x s)) / h) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hg).mono_left (nhdsWithin_mono (0 : ℝ) hsub0)
  have hx_lim : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (x (s + h) - x s) - v‖) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hx)).mono_left (nhdsWithin_mono (0 : ℝ) hsub0)
  have hx_cont : Tendsto (fun h : ℝ ↦ x (s + h)) (𝓝[>] 0) (𝓝 (x s)) := by
    have h1 : ContinuousAt x s := hx.continuousAt
    have hadd : Continuous (fun h : ℝ ↦ s + h) := continuous_const.add continuous_id
    have h2 : Tendsto (fun h : ℝ ↦ s + h) (𝓝 0) (𝓝 s) := by
      simpa using (hadd.continuousAt (x := 0)).tendsto
    exact (h1.tendsto.comp h2).mono_left nhdsWithin_le_nhds
  have hv_cont : Tendsto (fun h : ℝ ↦ x s + h • v) (𝓝[>] 0) (𝓝 (x s)) := by
    have hlin : Continuous (fun h : ℝ ↦ x s + h • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : Tendsto (fun h : ℝ ↦ x s + h • v) (𝓝 0) (𝓝 (x s + (0 : ℝ) • v)) :=
      (hlin.continuousAt (x := 0)).tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hdiff_zero : Tendsto
      (fun h : ℝ ↦ (R (x (s + h)) - R (x s)) / h - (R (x s + h • v) - R (x s)) / h)
      (𝓝[>] 0) (𝓝 0) := by
    have hev1 : ∀ᶠ h : ℝ in 𝓝[>] 0, x (s + h) ∈ U :=
      hx_cont.eventually (Metric.ball_mem_nhds (x s) hε_pos) |>.mono fun _ hh ↦ hball_sub hh
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, x s + h • v ∈ U :=
      hv_cont.eventually (Metric.ball_mem_nhds (x s) hε_pos) |>.mono fun _ hh ↦ hball_sub hh
    have hev_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, (0 : ℝ) < h := self_mem_nhdsWithin
    have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0,
        |(R (x (s + h)) - R (x s)) / h - (R (x s + h • v) - R (x s)) / h| ≤
          L * ‖h⁻¹ • (x (s + h) - x s) - v‖ := by
      filter_upwards [hev1, hev2, hev_pos] with h hh1 hh2 hh_pos
      have hsub_eq : (R (x (s + h)) - R (x s)) / h - (R (x s + h • v) - R (x s)) / h =
          (R (x (s + h)) - R (x s + h • v)) / h := by ring
      rw [hsub_eq, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      have hvec : x (s + h) - (x s + h • v) = h • (h⁻¹ • (x (s + h) - x s) - v) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul]
        abel
      calc |R (x (s + h)) - R (x s + h • v)|
          ≤ L * ‖x (s + h) - (x s + h • v)‖ := hU_lip (x (s + h)) hh1 (x s + h • v) hh2
        _ = L * (h * ‖h⁻¹ • (x (s + h) - x s) - v‖) := by
            rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
        _ = L * ‖h⁻¹ • (x (s + h) - x s) - v‖ * h := by ring
    have hlim_rhs : Tendsto (fun h : ℝ ↦ L * ‖h⁻¹ • (x (s + h) - x s) - v‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hx_lim.const_mul L
    exact squeeze_zero_norm' hbound hlim_rhs
  have hdir_lim : Tendsto (fun h : ℝ ↦ (R (x s + h • v) - R (x s)) / h) (𝓝[>] 0) (𝓝 d) := by
    have hsub := hg_lim.sub hdiff_zero
    simpa using hsub
  by_contra! hlt
  let c : ℝ := (d + clarkeDirDerivReal R (x s) v) / 2
  have hc_gt : clarkeDirDerivReal R (x s) v < c := by dsimp [c]; linarith
  have hc_lt : c < d := by dsimp [c]; linarith
  have hcoe_eq : ((clarkeDirDerivReal R (x s) v : ℝ) : EReal) =
      VariationalAnalysis.clarkeDirDeriv R (x s) v :=
    hL.coe_toReal_clarkeDirDeriv v
  have hlim_lt : VariationalAnalysis.clarkeDirDeriv R (x s) v < (c : EReal) := by
    rw [← hcoe_eq]
    exact EReal.coe_lt_coe_iff.mpr hc_gt
  rw [VariationalAnalysis.clarkeDirDeriv_def] at hlim_lt
  have hev_prod := Filter.eventually_lt_of_limsup_lt hlim_lt
  rw [Filter.eventually_prod_iff] at hev_prod
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hev_prod
  have hxs_pa : pa (x s) := mem_of_mem_nhds hpa
  have hev_h : ∀ᶠ h : ℝ in 𝓝[>] 0, (R (x s + h • v) - R (x s)) / h ≤ c := by
    filter_upwards [hpb] with h hh
    exact (EReal.coe_lt_coe_iff.mp (hpab hxs_pa hh)).le
  have hd_le_c : d ≤ c := le_of_tendsto hdir_lim hev_h
  linarith

/-- Integral Constructal resistance dissipation (`eq:R_decay`, `paper_00-5.tex:769-774`): along any
Filippov trajectory $x : [0, \infty) \to K$ under `IsFiniteArchitecture`, `IsFilippovRegularOn`,
and `HasConstructalDissipation`, for all $0 \le t_1 \le t_2$,
$\mathcal{R}(x(t_2)) - \mathcal{R}(x(t_1)) \le -\alpha \int_{t_1}^{t_2} \Psi(x(s))\,ds$. -/
theorem resistance_sub_le_neg_integral_psi {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    {R : ArchSpace n → ℝ} {α : ℝ} {Ψ : ArchSpace n → ℝ}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F)
    (hdiss : HasConstructalDissipation K F R α Ψ)
    {x : ℝ → ArchSpace n} (hx : IsFilippovSolution F x) (hmem : ∀ t ≥ 0, x t ∈ K)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    R (x t₂) - R (x t₁) ≤ -α * ∫ s in t₁..t₂, Ψ (x s) := by
  by_cases h_eq : t₁ = t₂
  · subst h_eq
    simp
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁ (lt_of_le_of_ne ht₁₂ h_eq)
  obtain ⟨hα_pos, hΨ_cont, hΨ_nn, hR_lip, hR_dir⟩ := hdiss
  have hx_T : IsFilippovSolutionOn F t₂ x := (isFilippovSolution_iff.mp hx).2 t₂ ht₂_pos
  have hmem_Icc : ∀ t ∈ Set.Icc 0 t₂, x t ∈ K := fun t ht ↦ hmem t ht.1
  obtain ⟨M, hLip_x⟩ := lipschitzOnWith_of_viable_isFilippovSolutionOn hK hF hx_T hmem_Icc
  let g : ℝ → ℝ := fun t ↦ R (x t)
  have hg_loc : ∀ s ∈ Set.Icc 0 t₂, ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Set.Icc 0 t₂, ∀ v ∈ Set.Icc 0 t₂,
        |u - s| < r → |v - s| < r → |g u - g v| ≤ C * |u - v| := fun s hs ↦ by
    obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp (hR_lip (x s) (hmem_Icc s hs))
    obtain ⟨hL_nn, U, hU_nhds, hU_lip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hL
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let r : ℝ := ε / ((M : ℝ) + 1)
    have hr_pos : 0 < r := div_pos hε_pos (by positivity)
    refine ⟨r, hr_pos, L * (M : ℝ), by positivity, fun u hu v hv hus hvs ↦ ?_⟩
    have hxu : x u ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖x u - x s‖ ≤ (M : ℝ) * |u - s| := by
        simpa [dist_eq_norm, Real.dist_eq] using hLip_x.dist_le_mul u hu s hs
      have h2 : (M : ℝ) * |u - s| < ((M : ℝ) + 1) * r := by
        nlinarith [M.coe_nonneg]
      have h3 : ((M : ℝ) + 1) * r = ε := mul_div_cancel₀ ε (by positivity)
      linarith
    have hxv : x v ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖x v - x s‖ ≤ (M : ℝ) * |v - s| := by
        simpa [dist_eq_norm, Real.dist_eq] using hLip_x.dist_le_mul v hv s hs
      have h2 : (M : ℝ) * |v - s| < ((M : ℝ) + 1) * r := by
        nlinarith [M.coe_nonneg]
      have h3 : ((M : ℝ) + 1) * r = ε := mul_div_cancel₀ ε (by positivity)
      linarith
    have hdist_uv : ‖x u - x v‖ ≤ (M : ℝ) * |u - v| := by
      simpa [dist_eq_norm, Real.dist_eq] using hLip_x.dist_le_mul u hu v hv
    calc |g u - g v| ≤ L * ‖x u - x v‖ := hU_lip (x u) hxu (x v) hxv
      _ ≤ L * ((M : ℝ) * |u - v|) := mul_le_mul_of_nonneg_left hdist_uv hL_nn
      _ = (L * (M : ℝ)) * |u - v| := by ring
  obtain ⟨L_g, hLip_g⟩ := lipschitzOnWith_Icc_of_locally_lipschitz ht₂_pos.le hg_loc
  obtain ⟨w, hw_int, hg_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn ht₂_pos.le hLip_g
  have hg_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₂_pos.le hw_int hg_rep
  obtain ⟨v, hv_int, hx_rep, hv_mem⟩ := isFilippovSolutionOn_iff.mp hx_T
  have hx_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₂_pos.le hv_int hx_rep
  have hmem_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₂)), s ∈ Set.Icc 0 t₂ :=
    ae_restrict_mem measurableSet_Icc
  have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₂)), w s ≤ -α * Ψ (x s) := by
    filter_upwards [hmem_ae, hg_ae, hx_ae, hv_mem] with s hs hgs hxs hvs
    have h1 := deriv_comp_le_clarkeDirDerivReal (hR_lip (x s) (hmem_Icc s hs)) hxs hgs
    exact h1.trans (hR_dir (x s) (hmem_Icc s hs) (v s) hvs)
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc 0 t₂ := Set.Icc_subset_Icc_left ht₁
  have hw_int_sub : IntervalIntegrable w volume t₁ t₂ :=
    hw_int.mono_set (by rw [uIcc_of_le ht₁₂, uIcc_of_le ht₂_pos.le]; exact hsub)
  have hΨ_cont_Icc : ContinuousOn (fun s ↦ -α * Ψ (x s)) (Set.Icc t₁ t₂) :=
    continuousOn_const.mul (hΨ_cont.comp (hLip_x.continuousOn.mono hsub)
      fun s hs ↦ hmem_Icc s (hsub hs))
  have hΨ_int : IntervalIntegrable (fun s ↦ -α * Ψ (x s)) volume t₁ t₂ :=
    hΨ_cont_Icc.intervalIntegrable_of_Icc ht₁₂
  have hg_diff : g t₂ - g t₁ = ∫ s in t₁..t₂, w s := by
    have h1 := hg_rep t₁ ⟨ht₁, ht₁₂⟩
    have h2 := hg_rep t₂ ⟨ht₂_pos.le, le_rfl⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hw_int.mono_set (by
        rw [uIcc_of_le ht₁, uIcc_of_le ht₂_pos.le]
        exact Set.Icc_subset_Icc_right ht₁₂))
      hw_int_sub
    linarith
  calc R (x t₂) - R (x t₁)
      = ∫ s in t₁..t₂, w s := hg_diff
    _ ≤ ∫ s in t₁..t₂, (-α * Ψ (x s)) :=
        intervalIntegral.integral_mono_ae_restrict ht₁₂ hw_int_sub hΨ_int
          (ae_restrict_of_ae_restrict_of_subset hsub hae_le)
    _ = -α * ∫ s in t₁..t₂, Ψ (x s) := by
        simp [intervalIntegral.integral_const_mul]

/-- Standalone Proposition 2.22(i) (`prop:resistance_convergence`, `paper_00-5.tex:1920-1921`):
along any admissible Filippov trajectory in compact $K$, $t \mapsto \mathcal{R}(x(t))$ is
nonincreasing on $[0, \infty)$ and bounded below. -/
theorem resistance_antitone_and_bddBelow {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    {R : ArchSpace n → ℝ} {α : ℝ} {Ψ : ArchSpace n → ℝ}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F)
    (hdiss : HasConstructalDissipation K F R α Ψ)
    {x : ℝ → ArchSpace n} (hx : IsFilippovSolution F x) (hmem : ∀ t ≥ 0, x t ∈ K) :
    AntitoneOn (fun t ↦ R (x t)) (Set.Ici 0) ∧
    BddBelow ((fun t ↦ R (x t)) '' Set.Ici 0) := by
  have hα_pos : 0 < α := hdiss.1
  have hΨ_nn : ∀ y ∈ K, 0 ≤ Ψ y := hdiss.2.2.1
  have hR_lip : ∀ y ∈ K, VariationalAnalysis.IsLocallyLipschitzAt R y := hdiss.2.2.2.1
  refine ⟨fun t₁ ht₁ t₂ _ ht₁₂ ↦ ?_, ?_⟩
  · have hstep := resistance_sub_le_neg_integral_psi hK hF hdiss hx hmem ht₁ ht₁₂
    have hint_nn : 0 ≤ ∫ s in t₁..t₂, Ψ (x s) :=
      intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦ hΨ_nn (x s) (hmem s (ht₁.trans hs.1))
    have hneg_le : -α * ∫ s in t₁..t₂, Ψ (x s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) hint_nn
    linarith
  · have hR_cont : ContinuousOn R K := fun y hy ↦ (hR_lip y hy).continuousAt.continuousWithinAt
    obtain ⟨xMin, _, hMin⟩ := hK.2.exists_isMinOn hK.1 hR_cont
    exact ⟨R xMin, by rintro _ ⟨t, ht, rfl⟩; exact hMin (hmem t ht)⟩

/-- Monotone decay and lower boundedness ensure that $\lim_{t \to \infty} \mathcal{R}(x(t))$
exists as a finite real number for every individual trajectory (`paper_00-5.tex:1954-1955`). -/
theorem exists_tendsto_resistance_atTop {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    {R : ArchSpace n → ℝ} {α : ℝ} {Ψ : ArchSpace n → ℝ}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F)
    (hdiss : HasConstructalDissipation K F R α Ψ)
    {x : ℝ → ArchSpace n} (hx : IsFilippovSolution F x) (hmem : ∀ t ≥ 0, x t ∈ K) :
    ∃ rInf : ℝ, Tendsto (fun t ↦ R (x t)) atTop (𝓝 rInf) := by
  obtain ⟨hanti, ⟨B, hB⟩⟩ := resistance_antitone_and_bddBelow hK hF hdiss hx hmem
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then R (x t) else R (x 0)
  have hg_anti : Antitone g := fun a b hab ↦ by
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp only [g, ha, hb, ↓reduceIte]
    · exact hanti ha hb hab
    · linarith
    · exact hanti (le_rfl : (0 : ℝ) ≤ 0) hb hb
    · exact le_rfl
  have hg_bdd : BddBelow (Set.range g) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : 0 ≤ t <;> simp only [g, ht, ↓reduceIte]
    · exact hB ⟨t, ht, rfl⟩
    · exact hB ⟨0, le_rfl, rfl⟩
  refine ⟨sInf (Set.range g), ?_⟩
  have hlim := tendsto_atTop_ciInf hg_anti hg_bdd
  have hev : g =ᶠ[atTop] fun t ↦ R (x t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [g, ht]
  exact hlim.congr' hev

/-- Finite total Constructal dissipation bound (`eq:psi_integrable`, `paper_00-5.tex:780-785`):
for every horizon $T \ge 0$, $\int_0^T \Psi(x(s))\,ds \le (\mathcal{R}(x(0)) - \mathcal{R}_{\min})
/ \alpha$. -/
theorem integral_psi_le_resistance_drop {n : ℕ}
    {K : Set (ArchSpace n)} {F : ArchSpace n → Set (ArchSpace n)}
    {R : ArchSpace n → ℝ} {α : ℝ} {Ψ : ArchSpace n → ℝ}
    (hK : IsFiniteArchitecture K) (hF : IsFilippovRegularOn K F)
    (hdiss : HasConstructalDissipation K F R α Ψ)
    {x : ℝ → ArchSpace n} (hx : IsFilippovSolution F x) (hmem : ∀ t ≥ 0, x t ∈ K) :
    ∃ Rmin : ℝ, (∀ y ∈ K, Rmin ≤ R y) ∧
      ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, Ψ (x s) ≤ (R (x 0) - Rmin) / α := by
  have hR_cont : ContinuousOn R K := fun y hy ↦ (hdiss.2.2.2.1 y hy).continuousAt.continuousWithinAt
  obtain ⟨xMin, _, hMin⟩ := hK.2.exists_isMinOn hK.1 hR_cont
  refine ⟨R xMin, fun y hy ↦ hMin hy, fun T hT ↦ ?_⟩
  have hstep := resistance_sub_le_neg_integral_psi hK hF hdiss hx hmem le_rfl hT
  have hR_low : R xMin ≤ R (x T) := hMin (hmem T hT)
  have hα : 0 < α := hdiss.1
  rw [le_div_iff₀ hα]
  nlinarith

/-- Standalone Proposition 2.22(iii) (`paper_00-5.tex:1923-1932`): if $K$ is convex, $\mathcal{R}$
is convex and continuous on an open neighborhood $U \supseteq K$, and Clarke stationarity
$0 \in \partial_C \mathcal{R}(x^\ast) + N_K(x^\ast)$ holds at $x^\ast \in K$, then $x^\ast$
minimizes $\mathcal{R}$ over $K$; if $\mathcal{R}$ is strictly convex on $K$, the minimizer on $K$
is unique. -/
theorem isMinOn_of_clarke_stationary_convex {n : ℕ}
    {K U : Set (ArchSpace n)} (hK_conv : Convex ℝ K)
    (hU_open : IsOpen U) (hKU : K ⊆ U)
    {R : ArchSpace n → ℝ} (hR_conv : ConvexOn ℝ U R) (hR_cont : ContinuousOn R U)
    {xStar : ArchSpace n} (hxStar : xStar ∈ K)
    (hstat : (0 : ArchSpace n) ∈
      VariationalAnalysis.clarkeGradSubdiff R xStar +
      VariationalAnalysis.clarkeNormalCone K xStar) :
    IsMinOn R K xStar ∧
    (StrictConvexOn ℝ K R → ∀ y ∈ K, IsMinOn R K y → y = xStar) := by
  rw [Set.mem_add] at hstat
  obtain ⟨g, hg, η, hη, hsum⟩ := hstat
  rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone hK_conv hxStar] at hη
  have hneg : -g ∈ VariationalAnalysis.convexNormalCone K xStar := by
    have hη_eq : η = -g := eq_neg_of_add_eq_zero_right hsum
    rwa [← hη_eq]
  have hmin : IsMinOn R K xStar := by
    intro y hy
    set v : ArchSpace n := y - xStar
    have hinner_nonneg : 0 ≤ ⟪g, v⟫_ℝ := by
      have hle := hneg.2 y hy
      rw [inner_neg_left] at hle
      linarith
    have hclarke_ge : (⟪g, v⟫_ℝ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv R xStar v :=
      (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hg) v
    have hinner_le : ⟪g, v⟫_ℝ ≤ R y - R xStar := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hxU : xStar ∈ U := hKU hxStar
      have hyU : y ∈ U := hKU hy
      have hcont_x : ContinuousAt R xStar := hR_cont.continuousAt (hU_open.mem_nhds hxU)
      have hcont_y : ContinuousAt R y := hR_cont.continuousAt (hU_open.mem_nhds hyU)
      have hadd_cont : ContinuousAt (fun z : ArchSpace n ↦ z + v) xStar :=
        continuousAt_id.add continuousAt_const
      have hadd_eq : xStar + v = y := by simp [v]
      have hdiff_cont : ContinuousAt (fun z : ArchSpace n ↦ R (z + v) - R z) xStar :=
        (hcont_y.comp_of_eq hadd_cont hadd_eq).sub hcont_x
      have hdiff_ev : ∀ᶠ z in 𝓝 xStar, R (z + v) - R z ≤ R y - R xStar + ε := by
        have hlt : ∀ᶠ z in 𝓝 xStar, R (z + v) - R z < R y - R xStar + ε := by
          have hmem : Set.Iio (R y - R xStar + ε) ∈ 𝓝 (R (xStar + v) - R xStar) :=
            isOpen_Iio.mem_nhds (show R (xStar + v) - R xStar < R y - R xStar + ε by
              rw [hadd_eq]; linarith)
          exact hdiff_cont.preimage_mem_nhds hmem
        exact hlt.mono fun _ hz ↦ hz.le
      have hzU_ev : ∀ᶠ z in 𝓝 xStar, z ∈ U := hU_open.mem_nhds hxU
      have hzvU_ev : ∀ᶠ z in 𝓝 xStar, z + v ∈ U :=
        hadd_cont.preimage_mem_nhds (by rw [hadd_eq]; exact hU_open.mem_nhds hyU)
      have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 :=
        eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.mono (isOpen_Iio.mem_nhds zero_lt_one) fun t ht ht0 ↦
            ⟨ht0, le_of_lt ht⟩)
      have hprod_ev : ∀ᶠ p : ArchSpace n × ℝ in 𝓝 xStar ×ˢ 𝓝[>] (0 : ℝ),
          (((R (p.1 + p.2 • v) - R p.1) / p.2 : ℝ) : EReal) ≤
            ((R y - R xStar + ε : ℝ) : EReal) := by
        refine ((hzU_ev.and (hzvU_ev.and hdiff_ev)).prod_mk ht_ev).mono ?_
        rintro ⟨z, t⟩ ⟨⟨hzU, hzvU, hdiff_le⟩, ⟨ht_pos, ht_le⟩⟩
        dsimp only at hzU hzvU hdiff_le ht_pos ht_le ⊢
        rw [EReal.coe_le_coe_iff]
        have hcomb : z + t • v = (1 - t) • z + t • (z + v) := by
          rw [sub_smul, one_smul, smul_add]
          abel
        have hconv_ineq := hR_conv.2 hzU hzvU (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
        rw [← hcomb] at hconv_ineq
        simp only [smul_eq_mul] at hconv_ineq
        have hdiv : (R (z + t • v) - R z) / t ≤ R (z + v) - R z := by
          rw [div_le_iff₀ ht_pos]
          linarith
        exact hdiv.trans hdiff_le
      have hlimsup : VariationalAnalysis.clarkeDirDeriv R xStar v ≤
          ((R y - R xStar + ε : ℝ) : EReal) := by
        rw [VariationalAnalysis.clarkeDirDeriv_def]
        exact Filter.limsup_le_of_le (by isBoundedDefault) hprod_ev
      exact EReal.coe_le_coe_iff.mp (hclarke_ge.trans hlimsup)
    change R xStar ≤ R y
    linarith
  refine ⟨hmin, fun hstrict y hy hy_min ↦ ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar ∈ K :=
    hK_conv hy hxStar (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 hy hxStar hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h_eq : R y = R xStar := le_antisymm (hy_min hxStar) (hmin hy)
  have h_le : R xStar ≤ R ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) := hmin hmid_mem
  simp only [smul_eq_mul] at hlt
  linarith

/-! ### 4. Convexity of the Euclidean matrix measure (Remark 2.15) -/

/-- Convexity of `euclideanMatrixMeasure` on $\mathbb{R}^{n \times n}$
(`paper_00-5.tex:1141-1147`, Remark 2.15). -/
theorem convexOn_euclideanMatrixMeasure (n : ℕ) :
    ConvexOn ℝ Set.univ (euclideanMatrixMeasure (n := n)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc euclideanMatrixMeasure (a • A + b • B)
      ≤ euclideanMatrixMeasure (a • A) + euclideanMatrixMeasure (b • B) :=
        euclideanMatrixMeasure_add_le _ _
    _ = a * euclideanMatrixMeasure A + b * euclideanMatrixMeasure B := by
        rw [euclideanMatrixMeasure_smul_of_nonneg ha, euclideanMatrixMeasure_smul_of_nonneg hb]

/-- For any nonempty finite family of matrices, `euclideanMatrixMeasure` on their convex hull is
bounded above by the maximum over the generators (`paper_00-5.tex:1144-1147`, Remark 2.15). -/
theorem euclideanMatrixMeasure_convexHull_le {n : ℕ}
    {s : Finset (Matrix (Fin n) (Fin n) ℝ)} (hs : s.Nonempty)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (s : Set (Matrix (Fin n) (Fin n) ℝ))) :
    euclideanMatrixMeasure A ≤ s.sup' hs euclideanMatrixMeasure := by
  have hsub : (s : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆
      {B : Matrix (Fin n) (Fin n) ℝ |
        euclideanMatrixMeasure B ≤ s.sup' hs euclideanMatrixMeasure} :=
    fun B hB ↦ Finset.le_sup' euclideanMatrixMeasure (Finset.mem_coe.mp hB)
  have hconv : Convex ℝ {B : Matrix (Fin n) (Fin n) ℝ |
      euclideanMatrixMeasure B ≤ s.sup' hs euclideanMatrixMeasure} := by
    intro B₁ hB₁ B₂ hB₂ a b ha hb hab
    have h₁ : euclideanMatrixMeasure B₁ ≤ s.sup' hs euclideanMatrixMeasure := hB₁
    have h₂ : euclideanMatrixMeasure B₂ ≤ s.sup' hs euclideanMatrixMeasure := hB₂
    calc euclideanMatrixMeasure (a • B₁ + b • B₂)
        ≤ a * euclideanMatrixMeasure B₁ + b * euclideanMatrixMeasure B₂ :=
          (convexOn_euclideanMatrixMeasure n).2 trivial trivial ha hb hab
      _ ≤ a * s.sup' hs euclideanMatrixMeasure + b * s.sup' hs euclideanMatrixMeasure :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
      _ = (a + b) * s.sup' hs euclideanMatrixMeasure := by ring
      _ = s.sup' hs euclideanMatrixMeasure := by rw [hab, one_mul]
  exact convexHull_min hsub hconv hA

end Papers.arxiv_2603_06705

end

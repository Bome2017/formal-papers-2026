module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09449.Setup
public import Papers.arxiv_2609_09449.DriftAndSetLimits

/-!
# Exact Augmented Lagrangian Method (ALM) Parameter-Lipschitz Counterexample

Counterexample demonstrating why the Exact Augmented Lagrangian Method (ALM) is excluded from the
standing affine-modulus parameter-Lipschitz framework of `arXiv:2609.09449v1`, proved under standard
Lean axioms:

- **Exact ALM dual-proximal fixed-point operator**: `almDualFeasible` defines the
  parameter-dependent dual feasible set $D_\theta = \{y \in Y \mid c - \mathcal{A}^* y \in K^*\}$,
  and `almMap` defines the dual proximal point update
  $T_\theta(y) = \Pi_{D_\theta}(y + \sigma b)$ via the Euclidean `metricProj` onto $D_\theta$.
- **Uniformly full-row-rank solvable LP counterexample**: over $X = \mathbb{R}^2$,
  $K = \mathbb{R}_+^2$, $Y = \mathbb{R}$, the compact parameter family
  $U = \{\theta_\varepsilon = ([1\;\varepsilon], 0, (1, 0)) \mid \varepsilon \in [0, 1]\}$ has
  uniform Gram coercivity $\mathcal{A}_\varepsilon \mathcal{A}_\varepsilon^* = 1 + \varepsilon^2
  \ge 1$ and admits a KKT solution of optimal value $0$ for every $\varepsilon \ge 0$, yet
  $D_{\theta_\varepsilon} = (-\infty, 0]$ for $\varepsilon > 0$ collapses discontinuously from
  $D_{\theta_0} = (-\infty, 1]$, yielding $T_{\theta_\varepsilon}(1/2) = 0$ versus
  $T_{\theta_0}(1/2) = 1/2$ with $\|\theta_\varepsilon - \theta_0\|_{\mathcal{D}} = \varepsilon$,
  which refutes the existence of any nonnegative affine modulus $L_U \in \mathrm{Aff}_+$ on $U$.

## Main declarations

- Exact ALM operator: `almDualFeasible`, `almDualFeasible_def`, `mem_almDualFeasible_iff`,
  `almMap`, `almMap_def`, `almMap_eq_of_spec`.
- Counterexample family & refutation: `almCounterOp`, `almCounterParam`, `almCounterSet`,
  `isCompact_almCounterSet`, `almCounterOp_gram`, `almCounterParam_mem_kktDomain`,
  `almCounterSet_subset_kktDomain_and_coercive`, `almDualFeasible_almCounterParam_zero`,
  `almDualFeasible_almCounterParam_of_pos`, `almMap_almCounterParam_zero_half`,
  `almMap_almCounterParam_pos_half`, `norm_almCounterParam_sub_zero`,
  `not_exists_param_lipschitz_almMap`.

## Source correspondence

Anchored to `sections/afterimage.tex` (line 47) and
`sections/appendix.tex` (lines 13–16,
*Why exact ALM is not covered*):
- `almDualFeasible`, `almMap`, `almCounterOp`, `almCounterParam`, `almCounterSet`,
  `isCompact_almCounterSet`, `almCounterSet_subset_kktDomain_and_coercive`,
  `almDualFeasible_almCounterParam_zero`, `almDualFeasible_almCounterParam_of_pos`,
  `almMap_almCounterParam_zero_half`, `almMap_almCounterParam_pos_half`,
  `norm_almCounterParam_sub_zero`, `not_exists_param_lipschitz_almMap`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

/-! ### 1. Exact ALM Dual Feasible Set and Dual Proximal Point Operator -/

section ExactALMDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dual feasible set $D_\theta = \{y \in Y \mid c - \mathcal{A}^* y \in K^*\}$ carried by the
Exact ALM fixed-point operator. -/
def almDualFeasible (K : ProperCone ℝ X) (θ : ConicLPParam X Y) : Set Y :=
  K.dualFeasible θ.op θ.cost

/-- Definitional unfolding of `almDualFeasible`. -/
theorem almDualFeasible_def (K : ProperCone ℝ X) (θ : ConicLPParam X Y) :
    almDualFeasible K θ = K.dualFeasible θ.op θ.cost := rfl

@[simp, grind =]
theorem mem_almDualFeasible_iff {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {y : Y} :
    y ∈ almDualFeasible K θ ↔
      θ.cost - ContinuousLinearMap.adjoint θ.op y ∈ ProperCone.innerDual (K : Set X) :=
  ProperCone.mem_dualFeasible_iff

/-- Exact ALM fixed-point operator $T_\theta(y) = \Pi_{D_\theta}(y + \sigma b)$ acting on the dual
state space $Y$ via Euclidean metric projection onto $D_\theta$. -/
noncomputable def almMap (K : ProperCone ℝ X) (σ : ℝ) (θ : ConicLPParam X Y) (y : Y) : Y :=
  metricProj (ContinuousLinearMap.id ℝ Y) (almDualFeasible K θ) (y + σ • θ.rhs)

/-- Definitional unfolding of `almMap`. -/
theorem almMap_def (K : ProperCone ℝ X) (σ : ℝ) (θ : ConicLPParam X Y) (y : Y) :
    almMap K σ θ y =
      metricProj (ContinuousLinearMap.id ℝ Y) (almDualFeasible K θ) (y + σ • θ.rhs) := rfl

/-- Variational characterization identifying `almMap K σ θ y` as the unique Euclidean projection
of $y + \sigma b$ onto `almDualFeasible K θ`. -/
theorem almMap_eq_of_spec {K : ProperCone ℝ X} {σ : ℝ} {θ : ConicLPParam X Y} {y p : Y}
    (hp : p ∈ almDualFeasible K θ)
    (hvi : ∀ q ∈ almDualFeasible K θ, ⟪(y + σ • θ.rhs) - p, q - p⟫_ℝ ≤ 0) :
    almMap K σ θ y = p := by
  have hM : IsMetricOperator (ContinuousLinearMap.id ℝ Y) 1 1 := isMetricOperator_id
  have hcl : IsClosed (almDualFeasible K θ) := K.isClosed_dualFeasible θ.op θ.cost
  have hconv : Convex ℝ (almDualFeasible K θ) := K.convex_dualFeasible θ.op θ.cost
  obtain ⟨hq_mem, hq_vi⟩ := metricProj_spec hM ⟨p, hp⟩ hcl hconv (y + σ • θ.rhs)
  set q := almMap K σ θ y
  have h1 : ⟪(y + σ • θ.rhs) - q, p - q⟫_ℝ ≤ 0 := hq_vi p hp
  have h2 : ⟪(y + σ • θ.rhs) - p, q - p⟫_ℝ ≤ 0 := hvi q hq_mem
  rw [show p - q = -(q - p) by abel, inner_neg_right] at h1
  have hself : ⟪q - p, q - p⟫_ℝ ≤ 0 := by
    have hdiff : (y + σ • θ.rhs) - p - ((y + σ • θ.rhs) - q) = q - p := by abel
    have hsub := inner_sub_left (𝕜 := ℝ) ((y + σ • θ.rhs) - p) ((y + σ • θ.rhs) - q) (q - p)
    rw [hdiff] at hsub
    linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

end ExactALMDefs

/-! ### 2. Uniformly Coercive Solvable LP Counterexample Refuting Affine Parameter Lipschitzness -/

section ExactALMCounterexample

/-- Primal constraint operator $\mathcal{A}_\varepsilon = [1\;\;\varepsilon] : \mathbb{R}^2 \to
\mathbb{R}$ for the Exact ALM counterexample. -/
noncomputable def almCounterOp (ε : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
    ε • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1

/-- Definitional unfolding of `almCounterOp`. -/
theorem almCounterOp_def (ε : ℝ) :
    almCounterOp ε =
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
        ε • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 := rfl

@[simp, grind =]
theorem almCounterOp_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    almCounterOp ε x = x.ofLp 0 + ε * x.ofLp 1 := rfl

/-- Adjoint action $\mathcal{A}_\varepsilon^* y = (y, \varepsilon y)$ in $\mathbb{R}^2$. -/
theorem adjoint_almCounterOp (ε y : ℝ) :
    ContinuousLinearMap.adjoint (almCounterOp ε) y =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y else ε * y) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [almCounterOp_apply, RCLike.inner_apply, RCLike.conj_to_real, h10, ↓reduceIte]
  ring

/-- Exact Gram identity
$\mathcal{A}_\varepsilon \mathcal{A}_\varepsilon^* y = (1 + \varepsilon^2) y$
establishing uniform full-row-rank coercivity with constant $\kappa = 1$. -/
theorem almCounterOp_gram (ε y : ℝ) :
    almCounterOp ε (ContinuousLinearMap.adjoint (almCounterOp ε) y) = (1 + ε ^ 2) * y := by
  rw [adjoint_almCounterOp, almCounterOp_apply]
  change y + ε * (ε * y) = (1 + ε ^ 2) * y
  ring

/-- Conic-LP parameter $\theta_\varepsilon = ([1\;\;\varepsilon], 0, (1, 0))$ over
$K = \mathbb{R}_+^2$. -/
noncomputable def almCounterParam (ε : ℝ) : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ :=
  { op := almCounterOp ε
    rhs := 0
    cost := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) }

/-- Definitional unfolding of `almCounterParam`. -/
theorem almCounterParam_def (ε : ℝ) :
    almCounterParam ε =
      { op := almCounterOp ε
        rhs := 0
        cost := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) } := rfl

/-- Compact parameter family $U = \{\theta_\varepsilon \mid \varepsilon \in [0, 1]\}$. -/
noncomputable def almCounterSet : Set (ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  almCounterParam '' Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `almCounterSet`. -/
theorem almCounterSet_def :
    almCounterSet = almCounterParam '' Set.Icc (0 : ℝ) 1 := rfl

private lemma continuous_almCounterParam : Continuous almCounterParam := by
  rw [continuous_iff_continuousAt]
  intro ε
  rw [ContinuousAt, ConicLPParam.tendsto_iff]
  refine ⟨?_, tendsto_const_nhds, tendsto_const_nhds⟩
  have hcont : Continuous almCounterOp :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hcont.continuousAt

/-- Compactness of `almCounterSet`. -/
theorem isCompact_almCounterSet : IsCompact almCounterSet :=
  isCompact_Icc.image continuous_almCounterParam

/-- Every $\theta_\varepsilon$ ($\varepsilon \in \mathbb{R}$) is a solvable conic LP over
$K = \mathbb{R}_+^2$ with KKT solution $(0, 0, (1, 0))$ and optimal value $0$. -/
theorem almCounterParam_mem_kktDomain (ε : ℝ) :
    almCounterParam ε ∈ kktDomain (ProperCone.nonnegOrthant (Fin 2)) := by
  rw [mem_kktDomain_iff]
  refine ⟨(0, 0, (almCounterParam ε).cost), ?_⟩
  rw [mem_kktSet_iff, isKKTPoint_iff]
  refine ⟨by simp [almCounterParam_def], by simp, by simp,
    (ProperCone.nonnegOrthant (Fin 2)).zero_mem, ?_⟩
  rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff]
  intro i; fin_cases i <;> simp [almCounterParam_def]

/-- Every parameter in `almCounterSet` is KKT-solvable and uniformly row-coercive with constant
$\kappa = 1$: $\langle y, \mathcal{A}\mathcal{A}^* y\rangle \ge \|y\|^2$. -/
theorem almCounterSet_subset_kktDomain_and_coercive :
    ∀ θ ∈ almCounterSet,
      θ ∈ kktDomain (ProperCone.nonnegOrthant (Fin 2)) ∧
        ∀ y : ℝ, 1 * ‖y‖ ^ 2 ≤ ⟪y, θ.op (ContinuousLinearMap.adjoint θ.op y)⟫_ℝ := by
  rintro _ ⟨ε, -, rfl⟩
  refine ⟨almCounterParam_mem_kktDomain ε, fun y ↦ ?_⟩
  change 1 * ‖y‖ ^ 2 ≤ ⟪y, almCounterOp ε (ContinuousLinearMap.adjoint (almCounterOp ε) y)⟫_ℝ
  rw [almCounterOp_gram, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real]
  nlinarith [sq_nonneg ε, sq_nonneg y]

/-- At $\varepsilon = 0$, the dual feasible set is $D_{\theta_0} = (-\infty, 1]$. -/
theorem almDualFeasible_almCounterParam_zero :
    almDualFeasible (ProperCone.nonnegOrthant (Fin 2)) (almCounterParam 0) = Set.Iic (1 : ℝ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext y
  rw [mem_almDualFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff, Set.mem_Iic]
  change (∀ i : Fin 2, 0 ≤ ((almCounterParam 0).cost -
    ContinuousLinearMap.adjoint (almCounterOp 0) y).ofLp i) ↔ y ≤ 1
  constructor
  · intro h
    have h0 := h 0
    rw [adjoint_almCounterOp] at h0
    simp [almCounterParam_def] at h0
    linarith
  · intro hy i
    rw [adjoint_almCounterOp]
    fin_cases i
    · simp [almCounterParam_def, hy]
    · simp [almCounterParam_def, h10]

/-- For every $\varepsilon > 0$, the dual feasible set collapses to
$D_{\theta_\varepsilon} = (-\infty, 0]$. -/
theorem almDualFeasible_almCounterParam_of_pos {ε : ℝ} (hε : 0 < ε) :
    almDualFeasible (ProperCone.nonnegOrthant (Fin 2)) (almCounterParam ε) = Set.Iic (0 : ℝ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext y
  rw [mem_almDualFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff, Set.mem_Iic]
  change (∀ i : Fin 2, 0 ≤ ((almCounterParam ε).cost -
    ContinuousLinearMap.adjoint (almCounterOp ε) y).ofLp i) ↔ y ≤ 0
  constructor
  · intro h
    have h1 := h 1
    rw [adjoint_almCounterOp] at h1
    simp [almCounterParam_def, h10] at h1
    by_contra hy; push Not at hy
    linarith [mul_pos hε hy]
  · intro hy i
    rw [adjoint_almCounterOp]
    fin_cases i
    · change 0 ≤ (1 : ℝ) - y; linarith
    · change 0 ≤ (0 : ℝ) - ε * y
      linarith [mul_nonpos_of_nonneg_of_nonpos hε.le hy]

/-- Exact ALM evaluation at $\varepsilon = 0$ and $y = 1/2$: $T_{\theta_0}(1/2) = 1/2$. -/
theorem almMap_almCounterParam_zero_half (σ : ℝ) :
    almMap (ProperCone.nonnegOrthant (Fin 2)) σ (almCounterParam 0) (1 / 2 : ℝ) = 1 / 2 := by
  refine almMap_eq_of_spec ?_ fun q _ ↦ ?_
  · rw [almDualFeasible_almCounterParam_zero, Set.mem_Iic]; norm_num
  · change ⟪(1 / 2 : ℝ) + σ • (0 : ℝ) - 1 / 2, q - 1 / 2⟫_ℝ ≤ 0
    simp

/-- Exact ALM evaluation at $\varepsilon > 0$ and $y = 1/2$: $T_{\theta_\varepsilon}(1/2) = 0$. -/
theorem almMap_almCounterParam_pos_half (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    almMap (ProperCone.nonnegOrthant (Fin 2)) σ (almCounterParam ε) (1 / 2 : ℝ) = 0 := by
  refine almMap_eq_of_spec ?_ fun q hq ↦ ?_
  · rw [almDualFeasible_almCounterParam_of_pos hε, Set.mem_Iic]
  · rw [almDualFeasible_almCounterParam_of_pos hε, Set.mem_Iic] at hq
    change ⟪(1 / 2 : ℝ) + σ • (0 : ℝ) - 0, q - 0⟫_ℝ ≤ 0
    rw [smul_zero, add_zero, sub_zero, sub_zero, RCLike.inner_apply, RCLike.conj_to_real]
    nlinarith

/-- Exact parameter-space distance $\|\theta_\varepsilon - \theta_0\|_{\mathcal{D}} = |\varepsilon|$
(hence $\varepsilon$ for $\varepsilon \ge 0$). -/
theorem norm_almCounterParam_sub_zero {ε : ℝ} (hε : 0 ≤ ε) :
    ‖almCounterParam ε - almCounterParam 0‖ = ε := by
  have hsq : ‖almCounterParam ε - almCounterParam 0‖ ^ 2 = ε ^ 2 := by
    rw [ConicLPParam.norm_sq, ConicLPParam.sub_op, ConicLPParam.sub_rhs, ConicLPParam.sub_cost]
    have hrhs : (almCounterParam ε).rhs - (almCounterParam 0).rhs = 0 := by
      simp [almCounterParam_def]
    have hcost : (almCounterParam ε).cost - (almCounterParam 0).cost = 0 := by
      simp [almCounterParam_def]
    simp only [hrhs, hcost, norm_zero, zero_pow two_ne_zero, add_zero]
    have hop : almCounterOp ε - almCounterOp 0 =
        ε • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 := by
      ext x; simp [almCounterOp_apply]
    change (almCounterOp ε - almCounterOp 0).hilbertSchmidtNorm ^ 2 = ε ^ 2
    rw [hop, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hp1 : (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hilbertSchmidtNorm ^ 2 = 1 := by
      let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
      have hfin : (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hilbertSchmidtEnergy e =
          1 := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype, Fin.sum_univ_two]
        have h0 : (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) (e 0) = 0 := by
          simp [e, EuclideanSpace.basisFun_apply]
        have h1 : (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) (e 1) = 1 := by
          simp [e, EuclideanSpace.basisFun_apply]
        rw [h0, h1]; simp
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ e, hfin]
      simp
    rw [hp1, mul_one]
  have habs := sq_eq_sq₀ (norm_nonneg _) hε |>.mp hsq
  exact habs

/-- **Failure of affine-modulus parameter Lipschitzness for Exact ALM**: for every $\sigma \in
\mathbb{R}$, no nonnegative affine modulus $L_U \in \mathrm{Aff}_+$ satisfies
$\|T_\theta(y) - T_{\theta'}(y)\| \le L_U(\|y\|)\,\|\theta - \theta'\|$ over the compact,
uniformly full-row-rank, solvable LP family `almCounterSet`. -/
theorem not_exists_param_lipschitz_almMap (σ : ℝ) :
    ¬ ∃ L_U : ℝ → ℝ, IsNonnegAffineModulus L_U ∧
      ∀ θ ∈ almCounterSet, ∀ θ' ∈ almCounterSet, ∀ y : ℝ,
        ‖almMap (ProperCone.nonnegOrthant (Fin 2)) σ θ y -
          almMap (ProperCone.nonnegOrthant (Fin 2)) σ θ' y‖ ≤
          L_U ‖y‖ * ‖θ - θ'‖ := by
  rintro ⟨L_U, hL, hlip⟩
  have hnorm_half : ‖(1 / 2 : ℝ)‖ = 1 / 2 := Real.norm_of_nonneg (by norm_num)
  have hL_nn : 0 ≤ L_U (1 / 2) := hL.nonneg_of_nonneg (by norm_num)
  set ε : ℝ := min 1 ((1 / 4 : ℝ) / (L_U (1 / 2) + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by norm_num) (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_mem : almCounterParam ε ∈ almCounterSet := ⟨ε, ⟨hε_pos.le, hε_le1⟩, rfl⟩
  have h0_mem : almCounterParam 0 ∈ almCounterSet := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbd := hlip (almCounterParam ε) hε_mem (almCounterParam 0) h0_mem (1 / 2 : ℝ)
  rw [almMap_almCounterParam_pos_half σ hε_pos, almMap_almCounterParam_zero_half σ,
    norm_almCounterParam_sub_zero hε_pos.le, zero_sub, norm_neg, hnorm_half] at hbd
  have hε_le : ε ≤ (1 / 4 : ℝ) / (L_U (1 / 2) + 1) := min_le_right _ _
  have hmul : L_U (1 / 2) * ε ≤ 1 / 4 := by
    calc L_U (1 / 2) * ε
        ≤ (L_U (1 / 2) + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ ≤ (L_U (1 / 2) + 1) * ((1 / 4 : ℝ) / (L_U (1 / 2) + 1)) :=
          mul_le_mul_of_nonneg_left hε_le (by linarith)
      _ = 1 / 4 := mul_div_cancel₀ (1 / 4 : ℝ) (by linarith)
  linarith

end ExactALMCounterexample

end Papers.arxiv_2609_09449

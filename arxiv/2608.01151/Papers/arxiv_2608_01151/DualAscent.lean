module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "Learning-Based Stochastic Optimal Control with Infinite-Horizon Probabilistic
   Constraints", arXiv:2608.01151v1, https://arxiv.org/abs/2608.01151v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_01151.DPContinuity
public import «Papers».arxiv_2608_01151.StrongDuality

/-!
# Projected Dual-Ascent Algorithm and Closed-Loop Feasibility

Formalization of Sections 4.2–4.3 of Cordiano, He, and De Schutter (`arXiv:2608.01151`):

- Decomposition of the Lagrangian $L(s_0, \pi, \lambda) = V^\pi_{\mathrm{cost}}(s_0) +
  \lambda (V^\pi_{\mathrm{risk}}(s_0) - \varepsilon)$ (`\eqref{eq:lagrangian_2a}`–
  `\eqref{eq:lagrangian_2b}`), concavity of the dual function $g(\lambda) = J(s_0, \lambda) -
  \lambda \varepsilon$, and subgradient inequality $\nabla_\lambda L(s_0, \pi, \lambda) =
  V^\pi_{\mathrm{risk}}(s_0) - \varepsilon$.
- Robbins–Monro step-size conditions (`\eqref{eq:alpha_ass}`), alternating primal-dual updates
  (`\eqref{eq:primal_update}`–`\eqref{eq:dual_update}`), Fejér-type quasi-monotonicity, and
  convergence of the dual objective values along projected dual ascent when a finite dual
  maximizer exists.
- Proposition 4 (`\label{prop:feasibility}`): telescoping lower bound (`\eqref{eq:safety_2}`),
  and unconditional $\liminf$-feasibility $\liminf_{k \to \infty} V^{\pi_{k+1}}_{\mathrm{risk}}(s_0)
  \le \varepsilon$ (`dualAscent_liminf_risk_le`).

## Main declarations

- `lagrangian_eq_augCost_add_mul_sub`, `dualFn_eq_dpValue_sub`, `dualFn_subgradient`,
  `concaveOn_dualFn`: dual function structure, concavity, and supergradient property.
- `IsRobbinsMonroSteps`, `DualAscentStep`, `dualAscentLamSeq`, `dualAscentPiSeq`,
  `dualAscent_fejer_step`, `tendsto_dualAscent_dualFn`: projected dual-ascent updates and
  convergence under Robbins–Monro step sizes.
- `dualAscent_telescoping_bound`, `dualAscent_liminf_risk_le`: unconditional
  Stolz/telescoping feasibility bounds for `\label{prop:feasibility}`.

## Source correspondence

`root.tex`: `\eqref{eq:lagrangian_2a}`,
`\eqref{eq:lagrangian_2b}`, `\eqref{eq:primal_update}`, `\eqref{eq:dual_update}`,
`\eqref{eq:alpha_ass}`, `\eqref{eq:optimal_policy}`, `\label{prop:feasibility}`,
`\eqref{eq:safety_2}`.

## Source notes

Proposition 4 (`\label{prop:feasibility}`, `root.tex:476–479`) as stated is false under
Assumption 1 and `\eqref{eq:alpha_ass}` when the Lagrangian minimizer at
$\lambda^\star(s_0) = 1 < \infty$ is non-unique (`prop4_disproof` and
`prop4_counterexample_nonunique_opt` in `Refutations.lean`); `dualAscent_liminf_risk_le` captures
the unconditional $\liminf$ feasibility guarantee.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

section DualSupergradient

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Decomposition $L(s_0, \pi, \lambda) = V^\pi_{\mathrm{cost}}(s_0) +
\lambda (V^\pi_{\mathrm{risk}}(s_0) - \varepsilon)$ (`\eqref{eq:lagrangian_2a}`–
`\eqref{eq:lagrangian_2b}`). -/
lemma lagrangian_eq_augCost_add_mul_sub [IsBoundedStageCost ocp]
    (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) (lam : ℝ) :
    lagrangian ocp s₀ π lam = augCost ocp s₀ π + lam * (augRisk ocp s₀ π - ocp.eps) :=
  lagrangian_eq_add ocp (augCostₑ_lt_top ocp s₀ π) lam

/-- Relation $g(\lambda) = J(s_0, \lambda) - \lambda \varepsilon$ between the dual function and
the inner DP value function for $\lambda \ge 0$. -/
lemma dualFn_eq_dpValue_sub [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (s₀ : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dualFn ocp s₀ lam = dpValue ocp s₀ lam - lam * ocp.eps := by
  linarith [dpValue_eq_dualFn_add ocp s₀ hlam]

/-- Upper bound $g(\lambda) \le L(s_0, \pi, \lambda)$ for every admissible policy $\pi$. -/
lemma dualFn_le_lagrangian [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) {lam : ℝ} (hlam : 0 ≤ lam) :
    dualFn ocp s₀ lam ≤ lagrangian ocp s₀ π lam := by
  rw [dualFn_eq_dpValue_sub ocp s₀ hlam, lagrangian_eq_augCost_add_mul_sub]
  linarith [dpValue_le_augCost_add_mul_augRisk ocp s₀ hlam π]

/-- Supergradient inequality: if $\pi^\star$ minimizes the inner problem at $\lambda \ge 0$, then
$V^{\pi^\star}_{\mathrm{risk}}(s_0) - \varepsilon$ is a supergradient of $g$ at $\lambda$. -/
theorem dualFn_subgradient [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (s₀ : AugState n) {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    {π : AugPolicy n m ocp.inputSet}
    (hopt : dpValue ocp s₀ lam = augCost ocp s₀ π + lam * augRisk ocp s₀ π) :
    dualFn ocp s₀ lam' ≤
      dualFn ocp s₀ lam + (augRisk ocp s₀ π - ocp.eps) * (lam' - lam) := by
  have h1 := dualFn_le_lagrangian ocp s₀ π hlam'
  rw [lagrangian_eq_augCost_add_mul_sub] at h1
  rw [dualFn_eq_dpValue_sub ocp s₀ hlam, hopt]
  linarith

/-- Concavity of the dual function $\lambda \mapsto g(\lambda)$ on $[0, \infty)$. -/
theorem concaveOn_dualFn [IsContinuousOCP ocp] [IsBoundedStageCost ocp] (s₀ : AugState n) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (dualFn ocp s₀) := by
  refine ⟨convex_Ici 0, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  have hlam : 0 ≤ a * lam₁ + b * lam₂ := add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂)
  let π := bellmanOptPolicy ocp (a * lam₁ + b * lam₂) hlam
  have hopt : dpValue ocp s₀ (a * lam₁ + b * lam₂) =
      augCost ocp s₀ π + (a * lam₁ + b * lam₂) * augRisk ocp s₀ π :=
    (bellmanOptPolicy_isOptimal ocp s₀ hlam).symm
  have h1 := dualFn_subgradient ocp s₀ hlam hlam₁ hopt
  have h2 := dualFn_subgradient ocp s₀ hlam hlam₂ hopt
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hid : a * (dualFn ocp s₀ (a * lam₁ + b * lam₂) +
      (augRisk ocp s₀ π - ocp.eps) * (lam₁ - (a * lam₁ + b * lam₂))) +
    b * (dualFn ocp s₀ (a * lam₁ + b * lam₂) +
      (augRisk ocp s₀ π - ocp.eps) * (lam₂ - (a * lam₁ + b * lam₂))) =
    dualFn ocp s₀ (a * lam₁ + b * lam₂) := by
    linear_combination (dualFn ocp s₀ (a * lam₁ + b * lam₂) -
      (augRisk ocp s₀ π - ocp.eps) * (a * lam₁ + b * lam₂)) * hab
  rw [hid] at hcomb
  exact hcomb

end DualSupergradient

section DualAscentAlgorithm

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Robbins–Monro step-size conditions (`\eqref{eq:alpha_ass}`): $\alpha_k \ge 0$,
$\sum_{k=0}^\infty \alpha_k = \infty$, and $\sum_{k=0}^\infty \alpha_k^2 < \infty$. -/
structure IsRobbinsMonroSteps (alpha : ℕ → ℝ) : Prop where
  nonneg : ∀ k : ℕ, 0 ≤ alpha k
  sum_tendsto_atTop : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, alpha j) atTop atTop
  summable_sq : Summable (fun k : ℕ ↦ (alpha k) ^ 2)

/-- Specification of the alternating primal-dual ascent iterates
(`\eqref{eq:primal_update}`–`\eqref{eq:dual_update}`) initialized at $\lambda_0(s_0) = 0$. -/
structure DualAscentStep (s₀ : AugState n) (alpha : ℕ → ℝ)
    (lamSeq : ℕ → ℝ) (piSeq : ℕ → AugPolicy n m ocp.inputSet) : Prop where
  init_zero : lamSeq 0 = 0
  nonneg : ∀ k : ℕ, 0 ≤ lamSeq k
  primal_opt : ∀ k : ℕ,
    dpValue ocp s₀ (lamSeq k) =
      augCost ocp s₀ (piSeq (k + 1)) + lamSeq k * augRisk ocp s₀ (piSeq (k + 1))
  dual_update : ∀ k : ℕ,
    lamSeq (k + 1) = max 0 (lamSeq k + alpha k * (augRisk ocp s₀ (piSeq (k + 1)) - ocp.eps))

section ConstructiveIterates

variable [IsContinuousOCP ocp] [IsBoundedStageCost ocp]

private noncomputable def dualAscentPair (s₀ : AugState n) (alpha : ℕ → ℝ) :
    ℕ → {lam : ℝ // 0 ≤ lam}
  | 0 => ⟨0, le_rfl⟩
  | k + 1 =>
    let p := dualAscentPair s₀ alpha k
    let π := bellmanOptPolicy ocp p.1 p.2
    ⟨max 0 (p.1 + alpha k * (augRisk ocp s₀ π - ocp.eps)), le_max_left _ _⟩

/-- Canonical sequence of dual multipliers $\{\lambda_k(s_0)\}_{k \ge 0}$ generated by
`\eqref{eq:primal_update}`–`\eqref{eq:dual_update}` using `bellmanOptPolicy`. -/
noncomputable def dualAscentLamSeq (s₀ : AugState n) (alpha : ℕ → ℝ) (k : ℕ) : ℝ :=
  (dualAscentPair ocp s₀ alpha k).1

lemma dualAscentLamSeq_nonneg (s₀ : AugState n) (alpha : ℕ → ℝ) (k : ℕ) :
    0 ≤ dualAscentLamSeq ocp s₀ alpha k :=
  (dualAscentPair ocp s₀ alpha k).2

/-- Canonical sequence of primal policies $\{\pi_k\}_{k \ge 0}$ generated by
`\eqref{eq:primal_update}` via `bellmanOptPolicy`. -/
noncomputable def dualAscentPiSeq (s₀ : AugState n) (alpha : ℕ → ℝ) :
    ℕ → AugPolicy n m ocp.inputSet
  | 0 => bellmanOptPolicy ocp 0 le_rfl
  | k + 1 =>
    bellmanOptPolicy ocp (dualAscentLamSeq ocp s₀ alpha k)
      (dualAscentLamSeq_nonneg ocp s₀ alpha k)

/-- The canonical sequences `dualAscentLamSeq` and `dualAscentPiSeq` satisfy
`DualAscentStep`. -/
theorem dualAscent_isStep (s₀ : AugState n) (alpha : ℕ → ℝ) :
    DualAscentStep ocp s₀ alpha (dualAscentLamSeq ocp s₀ alpha)
      (dualAscentPiSeq ocp s₀ alpha) where
  init_zero := rfl
  nonneg := dualAscentLamSeq_nonneg ocp s₀ alpha
  primal_opt k :=
    (bellmanOptPolicy_isOptimal ocp s₀ (dualAscentLamSeq_nonneg ocp s₀ alpha k)).symm
  dual_update _ := rfl

end ConstructiveIterates

/-- One-step Fejér-type quadratic drift inequality for projected dual ascent around any
dual point $\lambda^\star \ge 0$. -/
lemma dualAscent_fejer_step [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    {s₀ : AugState n} {alpha lamSeq : ℕ → ℝ}
    {piSeq : ℕ → AugPolicy n m ocp.inputSet}
    (hstep : DualAscentStep ocp s₀ alpha lamSeq piSeq)
    (halpha : ∀ k, 0 ≤ alpha k) {lamStar : ℝ} (hlamStar : 0 ≤ lamStar) (k : ℕ) :
    (lamSeq (k + 1) - lamStar) ^ 2 ≤
      (lamSeq k - lamStar) ^ 2 +
        2 * alpha k * (dualFn ocp s₀ (lamSeq k) - dualFn ocp s₀ lamStar) +
        (alpha k) ^ 2 * (2 + |ocp.eps|) ^ 2 := by
  set g := augRisk ocp s₀ (piSeq (k + 1)) - ocp.eps
  have hproj : |lamSeq (k + 1) - lamStar| ≤ |(lamSeq k + alpha k * g) - lamStar| := by
    rw [hstep.dual_update k, abs_le]
    constructor
    · have hle : lamStar - (lamSeq k + alpha k * g) ≤ |lamSeq k + alpha k * g - lamStar| := by
        rw [← abs_neg, neg_sub]; exact le_abs_self _
      linarith [le_max_right (0 : ℝ) (lamSeq k + alpha k * g)]
    · have hle : (lamSeq k + alpha k * g) - lamStar ≤ |lamSeq k + alpha k * g - lamStar| :=
        le_abs_self _
      exact sub_le_iff_le_add.mpr (max_le (add_nonneg (abs_nonneg _) hlamStar) (by linarith))
  have hsq : (lamSeq (k + 1) - lamStar) ^ 2 ≤ ((lamSeq k + alpha k * g) - lamStar) ^ 2 := by
    nlinarith [abs_nonneg (lamSeq (k + 1) - lamStar),
      abs_nonneg ((lamSeq k + alpha k * g) - lamStar),
      sq_abs (lamSeq (k + 1) - lamStar),
      sq_abs ((lamSeq k + alpha k * g) - lamStar)]
  have hsubg := dualFn_subgradient ocp s₀ (hstep.nonneg k) hlamStar (hstep.primal_opt k)
  have hg_mul : g * (lamSeq k - lamStar) ≤
      dualFn ocp s₀ (lamSeq k) - dualFn ocp s₀ lamStar := by
    dsimp only [g]; linarith
  have hg_abs : |g| ≤ 2 + |ocp.eps| := by
    have hr0 : 0 ≤ augRisk ocp s₀ (piSeq (k + 1)) := augRisk_nonneg ocp s₀ _
    have hr2 : augRisk ocp s₀ (piSeq (k + 1)) ≤ 2 := augRisk_le_two ocp s₀ _
    rw [abs_le]
    constructor <;> linarith [neg_abs_le ocp.eps, le_abs_self ocp.eps]
  have hg_sq : g ^ 2 ≤ (2 + |ocp.eps|) ^ 2 := by
    nlinarith [abs_nonneg g, sq_abs g]
  have hexp : ((lamSeq k + alpha k * g) - lamStar) ^ 2 =
      (lamSeq k - lamStar) ^ 2 + 2 * alpha k * (g * (lamSeq k - lamStar)) +
        (alpha k) ^ 2 * g ^ 2 := by ring
  rw [hexp] at hsq
  have hterm1 : 2 * alpha k * (g * (lamSeq k - lamStar)) ≤
      2 * alpha k * (dualFn ocp s₀ (lamSeq k) - dualFn ocp s₀ lamStar) :=
    mul_le_mul_of_nonneg_left hg_mul (by linarith [halpha k])
  have hterm2 : (alpha k) ^ 2 * g ^ 2 ≤ (alpha k) ^ 2 * (2 + |ocp.eps|) ^ 2 :=
    mul_le_mul_of_nonneg_left hg_sq (sq_nonneg (alpha k))
  linarith

/-- Convergence of the dual objective values along projected dual ascent to the optimal dual
value $g(\lambda^\star)$ whenever a finite dual maximizer $\lambda^\star \ge 0$ exists and the
step sizes satisfy `\eqref{eq:alpha_ass}`. -/
theorem tendsto_dualAscent_dualFn [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    {s₀ : AugState n} {alpha lamSeq : ℕ → ℝ}
    {piSeq : ℕ → AugPolicy n m ocp.inputSet}
    (hstep : DualAscentStep ocp s₀ alpha lamSeq piSeq)
    (hrm : IsRobbinsMonroSteps alpha)
    {lamStar : ℝ} (hlamStar : 0 ≤ lamStar)
    (hmax : IsMaxOn (dualFn ocp s₀) (Set.Ici (0 : ℝ)) lamStar) :
    Tendsto (fun k ↦ dualFn ocp s₀ (lamSeq k)) atTop (nhds (dualFn ocp s₀ lamStar)) := by
  let M := (2 + |ocp.eps|) ^ 2
  have hfejer : ∀ k : ℕ, (lamSeq (k + 1) - lamStar) ^ 2 +
      2 * alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) ≤
      (lamSeq k - lamStar) ^ 2 + (alpha k) ^ 2 * M := fun k ↦ by
    linarith [dualAscent_fejer_step ocp hstep hrm.nonneg hlamStar k]
  have hgap_nonneg : ∀ k : ℕ, 0 ≤ dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k) :=
    fun k ↦ sub_nonneg.mpr (hmax (hstep.nonneg k))
  have htel : ∀ N : ℕ, (lamSeq N - lamStar) ^ 2 +
      2 * ∑ k ∈ Finset.range N, alpha k *
        (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) ≤
      lamStar ^ 2 + M * ∑ k ∈ Finset.range N, (alpha k) ^ 2 := by
    intro N
    induction N with
    | zero => simp [hstep.init_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hfejer m]
  have hsum_gap : Summable (fun k : ℕ ↦
      alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k))) := by
    refine summable_of_sum_range_le
      (c := (lamStar ^ 2 + M * ∑' k : ℕ, (alpha k) ^ 2) / 2)
      (fun k ↦ mul_nonneg (hrm.nonneg k) (hgap_nonneg k)) fun N ↦ ?_
    have h1 := htel N
    have h2 : ∑ k ∈ Finset.range N, (alpha k) ^ 2 ≤ ∑' k : ℕ, (alpha k) ^ 2 :=
      hrm.summable_sq.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg (alpha k)
    have hM0 : 0 ≤ M := sq_nonneg _
    nlinarith [sq_nonneg (lamSeq N - lamStar)]
  have hliminf_zero : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ k ≥ N,
      dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k) < δ := by
    intro δ hδ N
    by_contra hall
    push Not at hall
    have htail_ge : ∀ K : ℕ,
        δ * ∑ k ∈ Finset.Ico N (N + K), alpha k ≤
          ∑ k ∈ Finset.Ico N (N + K),
            alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) := by
      intro K
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      calc δ * alpha k ≤ (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) * alpha k :=
            mul_le_mul_of_nonneg_right (hall k (Finset.mem_Ico.mp hk).1) (hrm.nonneg k)
        _ = alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) := mul_comm _ _
    have hsum_le : ∀ K : ℕ, ∑ k ∈ Finset.Ico N (N + K),
        alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) ≤
        ∑' k : ℕ, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) := by
      intro K
      exact hsum_gap.sum_le_tsum _ fun k _ ↦ mul_nonneg (hrm.nonneg k) (hgap_nonneg k)
    have hsub_tendsto : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Ico N (N + K), alpha k) atTop atTop := by
      have hsplit : ∀ K : ℕ, ∑ k ∈ Finset.range (N + K), alpha k =
          (∑ k ∈ Finset.range N, alpha k) + ∑ k ∈ Finset.Ico N (N + K), alpha k := fun K ↦
        (Finset.sum_range_add_sum_Ico alpha (Nat.le_add_right N K)).symm
      have hshift : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (N + K), alpha k) atTop atTop :=
        hrm.sum_tendsto_atTop.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N)
      have hdiff : Tendsto (fun K : ℕ ↦
          (∑ k ∈ Finset.range (N + K), alpha k) - ∑ k ∈ Finset.range N, alpha k) atTop atTop := by
        simpa [sub_eq_add_neg] using hshift.atTop_add tendsto_const_nhds
      refine hdiff.congr fun K ↦ ?_
      linarith [hsplit K]
    obtain ⟨K, hK⟩ := (eventually_atTop.mp (hsub_tendsto.eventually_gt_atTop
      ((∑' k : ℕ, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k))) / δ)))
    have hK' := hK K le_rfl
    have hmul : ∑' k : ℕ, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) <
        δ * ∑ k ∈ Finset.Ico N (N + K), alpha k := by
      calc ∑' k : ℕ, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k))
          = δ * ((∑' k : ℕ, alpha k *
              (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k))) / δ) := by
            field_simp [hδ.ne']
        _ < δ * ∑ k ∈ Finset.Ico N (N + K), alpha k := mul_lt_mul_of_pos_left hK' hδ
    linarith [htail_ge K, hsum_le K]
  have hlim_zero : Tendsto (fun j ↦ dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq j))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hM0 : 0 ≤ M := sq_nonneg _
    have htail_tendsto : Tendsto (fun n : ℕ ↦
        (∑' k : ℕ, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k))) -
          ∑ k ∈ Finset.range n, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)))
        atTop (nhds 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds
          (x := ∑' k : ℕ, alpha k * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)))).sub
          hsum_gap.hasSum.tendsto_sum_nat
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (htail_tendsto.eventually
      (gt_mem_nhds (show (0 : ℝ) < (ε' / 2) * ((ε' / 2) / max M 1) by positivity)))
    refine ⟨N₃, fun j hj ↦ ?_⟩
    have hgapj := hgap_nonneg j
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgapj]
    obtain ⟨k₀, hk₀ge, hk₀⟩ := hliminf_zero (ε' / 2) (half_pos hε') j
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₀ge
    by_contra hge
    push Not at hge
    have hstep_gap : ∀ m : ℕ,
        (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq m)) -
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (m + 1))) ≤
        alpha m * M := fun m ↦ by
      have hsg := dualFn_subgradient ocp s₀ (hstep.nonneg m) (hstep.nonneg (m + 1))
        (hstep.primal_opt m)
      have hr0 : 0 ≤ augRisk ocp s₀ (piSeq (m + 1)) := augRisk_nonneg ocp s₀ _
      have hr2 : augRisk ocp s₀ (piSeq (m + 1)) ≤ 2 := augRisk_le_two ocp s₀ _
      have hga : |augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps| ≤ 2 + |ocp.eps| := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le ocp.eps, le_abs_self ocp.eps]
      have hdiff_lam : |lamSeq (m + 1) - lamSeq m| ≤ alpha m * (2 + |ocp.eps|) := by
        rw [hstep.dual_update m, abs_le]
        have hlam_m := hstep.nonneg m
        constructor
        · have : - (alpha m * (2 + |ocp.eps|)) ≤
              alpha m * (augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps) := by
            nlinarith [hrm.nonneg m, abs_le.mp hga]
          linarith [le_max_right (0 : ℝ)
            (lamSeq m + alpha m * (augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps))]
        · have : alpha m * (augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps) ≤
              alpha m * (2 + |ocp.eps|) := by
            nlinarith [hrm.nonneg m, abs_le.mp hga]
          exact sub_le_iff_le_add.mpr
            (max_le (le_add_of_nonneg_of_le (mul_nonneg (hrm.nonneg m) (by positivity)) hlam_m)
              (by linarith))
      have hprod : (augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps) * (lamSeq (m + 1) - lamSeq m) ≤
          alpha m * M := by
        have habs1 : |(augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps) * (lamSeq (m + 1) - lamSeq m)| ≤
            (2 + |ocp.eps|) * (alpha m * (2 + |ocp.eps|)) := by
          rw [abs_mul]
          exact mul_le_mul hga hdiff_lam (abs_nonneg _) (by positivity)
        have heqM : (2 + |ocp.eps|) * (alpha m * (2 + |ocp.eps|)) = alpha m * M := by
          dsimp only [M]; ring
        linarith [(abs_le.mp habs1).2]
      linarith
    have hex_drop : ∃ r : ℕ,
        dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (j + r)) < ε' / 2 :=
      ⟨d, hk₀⟩
    let r₀ := Nat.find hex_drop
    have hr₀_min : ∀ s < r₀, ε' / 2 ≤
        dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (j + s)) := fun s hs ↦
      not_lt.mp (Nat.find_min hex_drop hs)
    have hdrop_sum : ε' / 2 ≤ M * ∑ s ∈ Finset.range r₀, alpha (j + s) := by
      have htel_g : ∀ k : ℕ,
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq j)) -
            (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (j + k))) ≤
          M * ∑ s ∈ Finset.range k, alpha (j + s) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [← Nat.add_assoc, Finset.sum_range_succ]
          linarith [hstep_gap (j + k)]
      have := htel_g r₀
      have hr₀_spec := Nat.find_spec hex_drop
      dsimp only [r₀] at *
      linarith
    have hbudget : (ε' / 2) * ∑ s ∈ Finset.range r₀, alpha (j + s) ≤
        ∑' m : ℕ, alpha (m + N₃) *
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (m + N₃))) := by
      have hle1 : (ε' / 2) * ∑ s ∈ Finset.range r₀, alpha (j + s) ≤
          ∑ s ∈ Finset.range r₀, alpha (j + s) *
            (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (j + s))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        calc (ε' / 2) * alpha (j + s) ≤
              (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (j + s))) * alpha (j + s) :=
              mul_le_mul_of_nonneg_right (hr₀_min s (Finset.mem_range.mp hs))
                (hrm.nonneg (j + s))
          _ = alpha (j + s) * (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (j + s))) :=
              mul_comm _ _
      obtain ⟨off, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hle2 : ∑ s ∈ Finset.range r₀, alpha (N₃ + off + s) *
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (N₃ + off + s))) ≤
          ∑ u ∈ Finset.range (off + r₀), alpha (u + N₃) *
            (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (u + N₃))) := by
        have hico : ∑ s ∈ Finset.range r₀, alpha (N₃ + off + s) *
            (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (N₃ + off + s))) =
            ∑ u ∈ Finset.Ico off (off + r₀), alpha (u + N₃) *
              (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (u + N₃))) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr (congrArg Finset.range (by omega)) fun s _ ↦ ?_
          have hidx : N₃ + off + s = off + s + N₃ := by omega
          rw [hidx]
        rw [hico]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_range.mpr fun u hu ↦ (Finset.mem_Ico.mp hu).2)
          fun u _ _ ↦ mul_nonneg (hrm.nonneg _) (hgap_nonneg _)
      have hshift_g : Summable (fun u : ℕ ↦ alpha (u + N₃) *
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (u + N₃)))) :=
        (summable_nat_add_iff N₃).mpr hsum_gap
      exact hle1.trans (hle2.trans (hshift_g.sum_le_tsum _ fun u _ ↦
        mul_nonneg (hrm.nonneg _) (hgap_nonneg _)))
    have hsum_pos : (ε' / 2) / max M 1 ≤ ∑ s ∈ Finset.range r₀, alpha (j + s) := by
      rw [div_le_iff₀ hM_pos]
      nlinarith [Finset.sum_nonneg (s := Finset.range r₀) fun s _ ↦ hrm.nonneg (j + s),
        le_max_left M 1]
    have hcontra : (ε' / 2) * ((ε' / 2) / max M 1) ≤
        ∑' m : ℕ, alpha (m + N₃) *
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (m + N₃))) :=
      (mul_le_mul_of_nonneg_left hsum_pos (by positivity)).trans hbudget
    have htail_eq : ∑' m : ℕ, alpha (m + N₃) *
        (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq (m + N₃))) =
        (∑' k : ℕ, alpha k *
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k))) -
        ∑ k ∈ Finset.range N₃, alpha k *
          (dualFn ocp s₀ lamStar - dualFn ocp s₀ (lamSeq k)) :=
      hsum_gap.sum_add_tsum_nat_add N₃ |>.symm ▸ by ring
    have hlt3 := hN₃ N₃ le_rfl
    rw [htail_eq] at hcontra
    linarith
  rw [Metric.tendsto_atTop] at hlim_zero ⊢
  intro η hη
  obtain ⟨N, hN⟩ := hlim_zero η hη
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nonneg k)] at h1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmax (hstep.nonneg k))), neg_sub]
  exact h1

end DualAscentAlgorithm

section Proposition4Feasibility

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Telescoping lower bound (`\eqref{eq:safety_2}`) from non-expansiveness of the projection
$[\cdot]_{\ge 0}$ in `\eqref{eq:dual_update}`:
$\lambda_0(s_0) + \sum_{j=0}^{k-1} \alpha_j (V^{\pi_{j+1}}_{\mathrm{risk}}(s_0) - \varepsilon)
\le \lambda_k(s_0)$. -/
theorem dualAscent_telescoping_bound {s₀ : AugState n} {alpha lamSeq : ℕ → ℝ}
    {piSeq : ℕ → AugPolicy n m ocp.inputSet}
    (hstep : DualAscentStep ocp s₀ alpha lamSeq piSeq) (k : ℕ) :
    lamSeq 0 + ∑ j ∈ Finset.range k, alpha j * (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps) ≤
      lamSeq k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hproj : lamSeq m + alpha m * (augRisk ocp s₀ (piSeq (m + 1)) - ocp.eps) ≤
        lamSeq (m + 1) := by
      rw [hstep.dual_update m]
      exact le_max_right _ _
    linarith

/-- Under `\eqref{eq:alpha_ass}`, if the dual sequence $\{\lambda_k(s_0)\}$ converges to a finite
limit $\lambda^\star(s_0) < \infty$, then $\liminf_{k \to \infty} V^{\pi_{k+1}}_{\mathrm{risk}}(s_0)
\le \varepsilon$. -/
theorem dualAscent_liminf_risk_le {s₀ : AugState n} {alpha lamSeq : ℕ → ℝ}
    {piSeq : ℕ → AugPolicy n m ocp.inputSet}
    (hstep : DualAscentStep ocp s₀ alpha lamSeq piSeq)
    (halpha_nonneg : ∀ k : ℕ, 0 ≤ alpha k)
    (halpha_sum : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, alpha j) atTop atTop)
    {lamStar : ℝ} (hlam_lim : Tendsto lamSeq atTop (nhds lamStar)) :
    liminf (fun k : ℕ ↦ augRisk ocp s₀ (piSeq (k + 1))) atTop ≤ ocp.eps := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, heps_r, hr_lim⟩ := exists_between hlt
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ augRisk ocp s₀ (piSeq (k + 1))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ augRisk_nonneg ocp s₀ _)⟩
  have hev : ∀ᶠ k in atTop, r < augRisk ocp s₀ (piSeq (k + 1)) :=
    Filter.eventually_lt_of_lt_liminf hr_lim hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let δ := r - ocp.eps
  have hδ : 0 < δ := sub_pos.mpr heps_r
  have hlower : ∀ K : ℕ,
      (∑ j ∈ Finset.range N, alpha j * (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps)) +
        δ * (∑ j ∈ Finset.range (N + K), alpha j - ∑ j ∈ Finset.range N, alpha j) ≤
      lamSeq (N + K) := by
    intro K
    have htel := dualAscent_telescoping_bound ocp hstep (N + K)
    rw [hstep.init_zero, zero_add,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N K)] at htel
    have hico_ge : δ * ∑ j ∈ Finset.Ico N (N + K), alpha j ≤
        ∑ j ∈ Finset.Ico N (N + K), alpha j * (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjN := hN j (Finset.mem_Ico.mp hj).1
      calc δ * alpha j ≤ (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps) * alpha j :=
            mul_le_mul_of_nonneg_right (by linarith [hjN, show δ = r - ocp.eps from rfl])
              (halpha_nonneg j)
        _ = alpha j * (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps) := mul_comm _ _
    have hsum_diff : ∑ j ∈ Finset.Ico N (N + K), alpha j =
        ∑ j ∈ Finset.range (N + K), alpha j - ∑ j ∈ Finset.range N, alpha j := by
      linarith [Finset.sum_range_add_sum_Ico alpha (Nat.le_add_right N K)]
    rw [hsum_diff] at hico_ge
    linarith
  have hrhs_tendsto : Tendsto (fun K : ℕ ↦
      (∑ j ∈ Finset.range N, alpha j * (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps)) +
        δ * (∑ j ∈ Finset.range (N + K), alpha j - ∑ j ∈ Finset.range N, alpha j))
      atTop atTop := by
    have h1 : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range (N + K), alpha j) atTop atTop :=
      halpha_sum.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N)
    have h2 : Tendsto (fun K : ℕ ↦
        ∑ j ∈ Finset.range (N + K), alpha j - ∑ j ∈ Finset.range N, alpha j) atTop atTop := by
      simpa [sub_eq_add_neg] using h1.atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds
      (x := ∑ j ∈ Finset.range N, alpha j * (augRisk ocp s₀ (piSeq (j + 1)) - ocp.eps))).add_atTop
      (h2.const_mul_atTop hδ)
  have hlam_top : Tendsto (fun K : ℕ ↦ lamSeq (N + K)) atTop atTop :=
    tendsto_atTop_mono hlower hrhs_tendsto
  have hlam_nhds : Tendsto (fun K : ℕ ↦ lamSeq (N + K)) atTop (nhds lamStar) :=
    hlam_lim.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N)
  exact not_tendsto_atTop_of_tendsto_nhds hlam_nhds hlam_top

end Proposition4Feasibility

end Papers.arxiv_2608_01151

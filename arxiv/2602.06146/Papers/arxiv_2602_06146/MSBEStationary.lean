module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# MSBE Stationary-Point Counterexample, Global Minimum Attainment, and Filippov Zeros

Fréchet differentiability of the oblivious MSBE objective on the policy-continuity region
$\mathcal{C}^\Theta$, explicit counterexample to smooth stationary-point / exact MSBE-root
existence at greedy tie-breaking kinks (`README.md#formalization-notes`), and sharp repaired
existence of global minimizers and Filippov equilibria for Proposition `t:Q-SGDtamed` Part (ii) of
`arXiv:2602.06146v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_06146.hasFDerivAt_msbeLoss_oblivious`: on $\mathcal{C}^\Theta$,
  $\nabla \Gamma_\varpi(\theta) = -2 \bar{f}_{\mathrm{MSBE}}(\theta)$.
* `Papers.arxiv_2602_06146.erratum_QSGDtamed_part_ii_counterexample`: genuine two-state,
  two-action, one-dimensional MDP witness showing that Proposition `t:Q-SGDtamed` Part (ii) fails
  literal classical-zero / gradient-zero existence for every $\varepsilon \in (0, 1)$ and
  $\kappa > 0$.
* `Papers.arxiv_2602_06146.prop_QSGDtamed_exists_globalMin`: sharp global minimizer existence
  for `tamedMsbeLoss`, with $\nabla \Gamma(\theta^*) = 0$ when $\theta^* \in \mathcal{C}^\Theta$.
* `Papers.arxiv_2602_06146.IsGreedyWeight`,
  `Papers.arxiv_2602_06146.msbeWeightedElig`,
  `Papers.arxiv_2602_06146.msbeFilippovSet`,
  `Papers.arxiv_2602_06146.prop_QSGDtamed_exists_filippov_zero`: Clarke/Filippov set-valued
  MSBE mean flow and sharp existence of $\theta^*$ with $0 \in \mathrm{msbeFilippovSet}(\theta^*)$.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

section MSBEStationaryAnalysis

private lemma hasFDerivAt_bellmanResidual_of_mem_policyContinuityRegion {S A : Type*} {d : ℕ}
    [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ policyContinuityRegion ψ) {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ) (x : S) (u : A) :
    HasFDerivAt (fun θ' ↦ bellmanResidual P c γ ψ θ' x u)
      (-innerSL ℝ (msbeElig P γ ψ φ x u)) θ := by
  obtain ⟨r, hr, Δ, hΔ, hball⟩ := exists_ball_strict_gap_of_mem_policyContinuityRegion hθ hφ
  have hev : (fun θ' ↦ bellmanResidual P c γ ψ θ' x u) =ᶠ[𝓝 θ]
      fun θ' ↦ c x u - ⟪θ', msbeElig P γ ψ φ x u⟫_ℝ := by
    filter_upwards [Metric.ball_mem_nhds θ hr] with θ' hθ'
    have hφ' : IsGreedyPolicy ψ θ' φ := (isGreedyPolicy_iff_le ψ θ' φ).mpr fun x' u' ↦ by
      by_cases hu' : u' = φ x'
      · subst hu'; exact le_rfl
      · linarith [hball θ' (Metric.ball_subset_closedBall hθ') x' u' hu']
    rw [inner_msbeElig_of_isGreedyPolicy P γ ψ hφ' x u, bellmanResidual_def]; ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  rw [show (fun θ' ↦ c x u - ⟪θ', msbeElig P γ ψ φ x u⟫_ℝ) =
    fun θ' ↦ c x u - innerSL ℝ (msbeElig P γ ψ φ x u) θ' by
      funext θ'; simp [innerSL_apply_apply, real_inner_comm]]
  exact ((hasFDerivAt_const (c x u) θ).sub (innerSL ℝ (msbeElig P γ ψ φ x u)).hasFDerivAt
    ).congr_fderiv (zero_sub _)

/-- **Oblivious MSBE gradient identity**: for any fixed state-action weight $\varpi$ and parameter
$\theta \in \mathcal{C}^\Theta$, $\nabla \Gamma_\varpi(\theta) = -2 \bar{f}_{\mathrm{MSBE}}(\theta)$
(so $\bar{f}_{\mathrm{MSBE}}(\theta) = -\frac{1}{2} \nabla \Gamma_\varpi(\theta)$, verifying the
sign in Section 2.1 of `arXiv:2602.06146v1`). -/
theorem hasFDerivAt_msbeLoss_oblivious {S A : Type*} {d : ℕ}
    [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ϖ : S × A → ℝ) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ policyContinuityRegion ψ) {φ : S → A} (hφ : IsGreedyPolicy ψ θ φ) :
    HasFDerivAt (msbeLoss P c γ ψ ϖ) (-(2 : ℝ) • innerSL ℝ (msbeMeanFlow P c γ ψ ϖ φ θ)) θ := by
  have hterm (z : S × A) : HasFDerivAt (fun θ' ↦ ϖ z * (bellmanResidual P c γ ψ θ' z.1 z.2) ^ 2)
      (-(2 : ℝ) • innerSL ℝ ((ϖ z * bellmanResidual P c γ ψ θ z.1 z.2) •
        msbeElig P γ ψ φ z.1 z.2)) θ := by
    have he := hasFDerivAt_bellmanResidual_of_mem_policyContinuityRegion P c γ ψ hθ hφ z.1 z.2
    rw [show (fun θ' ↦ ϖ z * (bellmanResidual P c γ ψ θ' z.1 z.2) ^ 2) =
      fun θ' ↦ ϖ z * (bellmanResidual P c γ ψ θ' z.1 z.2 * bellmanResidual P c γ ψ θ' z.1 z.2) by
        funext θ'; ring]
    refine ((he.mul he).const_mul (ϖ z)).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, neg_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]; ring
  refine (HasFDerivAt.fun_sum fun z _ ↦ hterm z).congr_fderiv ?_
  ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    innerSL_apply_apply, msbeMeanFlow_def, sum_inner, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul, ← Finset.mul_sum]

/-- Uniform transition kernel on `Fin 2` for the Erratum 2 counterexample. -/
noncomputable def msbeCounterP : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2

/-- Uniform exploration distribution on `Fin 2` for the Erratum 2 counterexample. -/
noncomputable def msbeCounterNu : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- One-dimensional feature map on `Fin 2 × Fin 2` for the Erratum 2 counterexample:
$\psi(0, \cdot) = 0$, $\psi(1, 0) = -1$, and $\psi(1, 1) = 1$. -/
noncomputable def msbeCounterPsi (z : Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if z.1 = 0 then 0 else if z.2 = 0 then -1 else 1

/-- One-step cost on `Fin 2 × Fin 2` for the Erratum 2 counterexample: $c(0, \cdot) = -4$ and
$c(1, \cdot) = 0$. -/
def msbeCounterC (x : Fin 2) (_ : Fin 2) : ℝ := if x = 0 then -4 else 0

private lemma msbeCounter_isMDP : IsMDPTransitionKernel msbeCounterP :=
  isMDPTransitionKernel_iff.mpr fun _ ↦
    ⟨fun _ _ ↦ by norm_num [msbeCounterP], fun _ ↦ by simp [msbeCounterP]⟩

private lemma msbeCounter_isProbDist : IsProbDist msbeCounterNu :=
  ⟨fun _ ↦ by norm_num [msbeCounterNu], by norm_num [msbeCounterNu, Fin.sum_univ_two]⟩

private lemma msbeCounter_oblivious_eq :
    mdpPolicyTransitionMatrix msbeCounterP (obliviousPolicyMatrix msbeCounterNu) =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
  ext i j
  simp [mdpPolicyTransitionMatrix_apply, obliviousPolicyMatrix_apply, msbeCounterP, msbeCounterNu]

private lemma msbeCounter_oblivious_pow_pos (k : ℕ) (hk : 1 ≤ k) (i j : Fin 2) :
    0 < ((mdpPolicyTransitionMatrix msbeCounterP (obliviousPolicyMatrix msbeCounterNu)) ^ k)
      i j := by
  induction k generalizing i j with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [pow_one, msbeCounter_oblivious_eq]
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, msbeCounter_oblivious_eq]
      have h0 := ih (Nat.pos_of_ne_zero hn) i 0; have h1 := ih (Nat.pos_of_ne_zero hn) i 1
      rw [msbeCounter_oblivious_eq] at h0 h1; simp only [Matrix.of_apply]; linarith

private lemma msbeCounter_isAperiodicUnichain :
    IsAperiodicUnichain
      (mdpPolicyTransitionMatrix msbeCounterP (obliviousPolicyMatrix msbeCounterNu)) :=
  ⟨(Matrix.isUnichain_iff_exists_forall_pow_pos (isStochasticMatrix_mdpPolicyTransitionMatrix
    msbeCounter_isMDP (isStochasticMatrix_obliviousPolicyMatrix msbeCounter_isProbDist))).mpr
    ⟨0, fun x ↦ ⟨1, msbeCounter_oblivious_pow_pos 1 le_rfl x 0⟩⟩,
    fun x _ ↦ ⟨1, fun k hk ↦ msbeCounter_oblivious_pow_pos k hk x x⟩⟩

private lemma msbeCounter_tamedStateStationary (ε κ : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    tamedStateStationary msbeCounterP msbeCounterPsi msbeCounterNu ε κ θ = fun _ ↦ 1 / 2 := by
  have hpol := isStochasticMatrix_tamedGibbsPolicy msbeCounterPsi msbeCounter_isProbDist hε₀.le hε₁
    κ θ
  have hM : tamedStateMatrix msbeCounterP msbeCounterPsi msbeCounterNu ε κ θ =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    ext i j; simp only [tamedStateMatrix_apply, msbeCounterP,
      ← Finset.mul_sum, hpol.row_sum i, mul_one, Matrix.of_apply]
  have hπ_prob : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  rw [tamedStateStationary_eq_stationary msbeCounter_isMDP msbeCounterPsi msbeCounter_isProbDist
    msbeCounter_isAperiodicUnichain.isUnichain hε₀ hε₁ κ θ]
  exact ((isUnichain_tamedStateMatrix_of_oblivious msbeCounter_isMDP msbeCounterPsi
    msbeCounter_isProbDist msbeCounter_isAperiodicUnichain.isUnichain hε₀ hε₁ κ θ).eq_stationary
    hπ_prob (by
      rw [isStationaryMeasure_iff]; funext j; simp [Matrix.vecMul, dotProduct, hM])).symm

private lemma msbeCounter_linearQ (θ : EuclideanSpace ℝ (Fin 1)) (x u : Fin 2) :
    linearQ msbeCounterPsi θ x u =
      if x = 0 then 0 else if u = 0 then -(θ.ofLp 0) else θ.ofLp 0 := by
  rw [linearQ_def, PiLp.inner_apply]; simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, msbeCounterPsi, RCLike.inner_apply, conj_trivial]
  fin_cases x <;> fin_cases u <;> simp

private lemma msbeCounter_minQ (θ : EuclideanSpace ℝ (Fin 1)) (x : Fin 2) :
    minQ msbeCounterPsi θ x = if x = 0 then 0 else -|θ.ofLp 0| := by
  apply le_antisymm
  · fin_cases x
    · simpa [msbeCounter_linearQ] using minQ_le msbeCounterPsi θ 0 0
    · rcases le_total 0 (θ.ofLp 0) with ht | ht
      · simpa [msbeCounter_linearQ, abs_of_nonneg ht] using minQ_le msbeCounterPsi θ 1 0
      · simpa [msbeCounter_linearQ, abs_of_nonpos ht] using minQ_le msbeCounterPsi θ 1 1
  · rw [le_minQ_iff]; intro u
    fin_cases x <;> fin_cases u <;> simp [msbeCounter_linearQ, le_abs_self, neg_abs_le]

/-- **Erratum 2 Counterexample (`arXiv:2602.06146v1`, Proposition `t:Q-SGDtamed` (ii))**: a genuine
two-state, two-action, one-dimensional MDP satisfying all hypotheses of Proposition `t:Q-SGDtamed`
for which, for every $\varepsilon \in (0, 1)$ and $\kappa > 0$, `tamedMsbeLoss` has **no** classical
Fréchet stationary point ($\nabla \Gamma(\theta) = 0$) and `tamedMsbeMeanFlow` has **no** zero
under any greedy tie-breaking selector. -/
theorem erratum_QSGDtamed_part_ii_counterexample :
    IsMDPTransitionKernel msbeCounterP ∧
    IsProbDist msbeCounterNu ∧
    ∃ hApU : IsAperiodicUnichain
        (mdpPolicyTransitionMatrix msbeCounterP (obliviousPolicyMatrix msbeCounterNu)),
      (autocorrelationMatrix msbeCounterPsi
        (jointStationaryOfState hApU.isUnichain.stationary
          (obliviousPolicyMatrix msbeCounterNu))).PosDef ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ κ > (0 : ℝ),
        (∀ θ : EuclideanSpace ℝ (Fin 1),
          ¬ HasFDerivAt
            (tamedMsbeLoss msbeCounterP msbeCounterC (1 / 4) msbeCounterPsi msbeCounterNu ε κ)
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) θ) ∧
        (∀ φRule : EuclideanSpace ℝ (Fin 1) → Fin 2 → Fin 2,
          (∀ θ, IsGreedyPolicy msbeCounterPsi θ (φRule θ)) →
          ∀ θ : EuclideanSpace ℝ (Fin 1),
            tamedMsbeMeanFlow msbeCounterP msbeCounterC (1 / 4) msbeCounterPsi msbeCounterNu ε κ
              φRule θ ≠ 0) := by
  have hP := msbeCounter_isMDP; have hν := msbeCounter_isProbDist
  have hApU := msbeCounter_isAperiodicUnichain
  have hstat_ob : hApU.isUnichain.stationary = fun _ ↦ 1 / 2 :=
    (hApU.isUnichain.eq_stationary ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩ (by
      rw [isStationaryMeasure_iff]; funext j
      simp [Matrix.vecMul, dotProduct, msbeCounterP, msbeCounterNu])).symm
  have hPosDef : (autocorrelationMatrix msbeCounterPsi
      (jointStationaryOfState hApU.isUnichain.stationary
        (obliviousPolicyMatrix msbeCounterNu))).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_autocorrelationMatrix _ _, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, autocorrelationMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      jointStationaryOfState_apply, hstat_ob, obliviousPolicyMatrix_apply, msbeCounterNu,
      msbeCounterPsi, star_trivial]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
    have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0; nlinarith
  have hres (θ : EuclideanSpace ℝ (Fin 1)) (x u : Fin 2) :
      bellmanResidual msbeCounterP msbeCounterC (1 / 4) msbeCounterPsi θ x u =
        if x = 0 then -4 - |θ.ofLp 0| / 8
        else (if u = 0 then θ.ofLp 0 else -θ.ofLp 0) - |θ.ofLp 0| / 8 := by
    rw [bellmanResidual_def, msbeCounter_linearQ, Fin.sum_univ_two, msbeCounter_minQ,
      msbeCounter_minQ]
    fin_cases x <;> fin_cases u <;> simp [msbeCounterP, msbeCounterC] <;> ring
  refine ⟨hP, hν, hApU, hPosDef, fun ε ⟨hε₀, hε₁⟩ κ hκ ↦ ⟨?_, ?_⟩⟩
  · set Γ := tamedMsbeLoss msbeCounterP msbeCounterC (1 / 4) msbeCounterPsi msbeCounterNu ε κ
    let vec1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
    have hvec_eta (θ : EuclideanSpace ℝ (Fin 1)) : vec1 (θ.ofLp 0) = θ := by
      ext i; fin_cases i; rfl
    have hpol0 (θ : EuclideanSpace ℝ (Fin 1)) (u : Fin 2) :
        tamedGibbsCore msbeCounterPsi κ θ 0 u = 1 / 2 := by
      rw [tamedGibbsCore_apply, Fin.sum_univ_two]
      simp [msbeCounter_linearQ, Real.exp_zero]; norm_num
    have hΓ_even (t : ℝ) : Γ (vec1 (-t)) = Γ (vec1 t) := by
      simp only [Γ, tamedMsbeLoss_def, msbeLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two,
        tamedJointStationary_apply,
        msbeCounter_tamedStateStationary ε κ hε₀ hε₁.le, tamedGibbsPolicy_apply, msbeCounterNu,
        hres, tamedGibbsCore_apply, msbeCounter_linearQ, tamedInvTemp_def]
      have hnorm : ‖vec1 (-t)‖ = ‖vec1 t‖ := by
        rw [show vec1 (-t) = -vec1 t by ext i; simp [vec1], norm_neg]
      simp only [vec1, hnorm, abs_neg, neg_neg, ite_true, Fin.isValue, one_ne_zero, ite_false]
      ring
    have hΓ_zero_gap (t : ℝ) : 8 + |t| / 2 ≤ Γ (vec1 t) := by
      simp only [Γ, tamedMsbeLoss_def, msbeLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two,
        tamedJointStationary_apply,
        msbeCounter_tamedStateStationary ε κ hε₀ hε₁.le]
      have hp0 := (isStochasticMatrix_tamedGibbsPolicy msbeCounterPsi hν hε₀.le hε₁.le κ
        (vec1 t)).row_sum 0
      rw [Fin.sum_univ_two] at hp0
      have hnn1 (u : Fin 2) : 0 ≤ (1 / 2 : ℝ) *
          tamedGibbsPolicy msbeCounterPsi msbeCounterNu ε κ (vec1 t) 1 u *
            bellmanResidual msbeCounterP msbeCounterC (1 / 4) msbeCounterPsi (vec1 t) 1 u ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) ((isStochasticMatrix_tamedGibbsPolicy msbeCounterPsi
          hν hε₀.le hε₁.le κ (vec1 t)).nonneg 1 u)) (sq_nonneg _)
      have h00 := hres (vec1 t) 0 0; have h01 := hres (vec1 t) 0 1
      simp only [vec1, ite_true] at h00 h01; rw [h00, h01]
      nlinarith [hnn1 0, hnn1 1, sq_nonneg (|t| / 8), abs_nonneg t]
    have hΓ0 : Γ (vec1 0) = 8 := by
      simp only [Γ, tamedMsbeLoss_def, msbeLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two,
        tamedJointStationary_apply,
        msbeCounter_tamedStateStationary ε κ hε₀ hε₁.le, tamedGibbsPolicy_apply, hpol0,
        msbeCounterNu, hres, vec1]
      simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, abs_zero]
      ring
    have hpos_no_crit {t : ℝ} (ht : 0 < t) : ¬ HasDerivAt (fun s ↦ Γ (vec1 s)) 0 t := by
      let sFun : ℝ → ℝ := fun r ↦ κ * r / Real.sqrt (1 + r ^ 2)
      let pFun : ℝ → ℝ := fun r ↦ 1 / (1 + Real.exp (-(2 * sFun r)))
      let gFun : ℝ → ℝ := fun r ↦ 8 + r / 2 + r ^ 2 / 128 +
        ((81 - 32 * pFun r) * (1 - ε) / 128 + 65 * ε / 128) * r ^ 2
      have hev : (fun r ↦ Γ (vec1 r)) =ᶠ[𝓝 t] gFun := by
        filter_upwards [Ioi_mem_nhds ht] with r hr
        have hnorm_r : ‖vec1 r‖ ^ 2 = r ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [vec1, sq]
        have hp_core0 : tamedGibbsCore msbeCounterPsi κ (vec1 r) 1 0 = pFun r := by
          rw [tamedGibbsCore_apply, Fin.sum_univ_two, msbeCounter_linearQ, msbeCounter_linearQ]
          simp only [vec1, Fin.isValue, one_ne_zero, ite_false, ite_true, tamedInvTemp_def,
            hnorm_r]
          set a := κ / Real.sqrt (1 + r ^ 2) * r; have hpos : 0 < Real.exp a := Real.exp_pos a
          rw [show -(κ / Real.sqrt (1 + r ^ 2) * -r) = a by ring, show pFun r =
            1 / (1 + Real.exp (-a - a)) by simp only [pFun, sFun]; congr 3; ring, Real.exp_sub]
          field_simp [hpos.ne']
        have hp_core1 : tamedGibbsCore msbeCounterPsi κ (vec1 r) 1 1 = 1 - pFun r := by
          have hsum := (isStochasticMatrix_tamedGibbsCore msbeCounterPsi κ (vec1 r)).row_sum 1
          rw [Fin.sum_univ_two, hp_core0] at hsum; linarith
        simp only [Γ, tamedMsbeLoss_def, msbeLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two,
          tamedJointStationary_apply,
          msbeCounter_tamedStateStationary ε κ hε₀ hε₁.le, tamedGibbsPolicy_apply, hpol0,
          hp_core0, hp_core1, msbeCounterNu, hres]
        simp only [vec1, abs_of_nonneg hr.le, Fin.isValue, ite_true, one_ne_zero, ite_false, gFun]
        ring
      have ha : 0 < 1 + t ^ 2 := by positivity
      have hs_deriv : HasDerivAt sFun (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
        have hsq1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * t) t := by
          simpa using ((hasDerivAt_pow 2 t).const_add 1)
        have hrt := (Real.hasDerivAt_sqrt ha.ne').comp t hsq1
        refine (((hasDerivAt_id t).const_mul κ).div hrt (Real.sqrt_pos.mpr ha).ne').congr_deriv ?_
        have hsq_rt : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt ha.le
        dsimp only [Function.comp_def, id_eq]
        field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']; nlinarith [hsq_rt]
      set E := Real.exp (-(2 * sFun t))
      have h1E : 0 < 1 + E := by linarith [Real.exp_pos (-(2 * sFun t))]
      have hp_deriv : HasDerivAt pFun
          (2 * (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) * E / (1 + E) ^ 2) t := by
        have hexp : HasDerivAt (fun r ↦ 1 + Real.exp (-(2 * sFun r)))
            (E * -(2 * (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))))) t := by
          simpa [E] using (((hs_deriv.const_mul 2).neg).exp).const_add 1
        refine ((hasDerivAt_const t (1 : ℝ)).div hexp h1E.ne').congr_deriv ?_
        rw [show Real.exp (-(2 * sFun t)) = E from rfl]; field_simp [h1E.ne']; ring
      set p' := 2 * (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) * E / (1 + E) ^ 2
      have hg_deriv : HasDerivAt gFun (1 / 2 + t / 64 +
          2 * t * ((81 - 32 * pFun t) * (1 - ε) / 128 + 65 * ε / 128) -
          ((1 - ε) / 4) * (t ^ 2 * p')) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ 8 + r / 2 + r ^ 2 / 128) (1 / 2 + t / 64) t := by
          exact (((hasDerivAt_id t).div_const 2 |>.const_add 8).add
            ((hasDerivAt_pow 2 t).div_const 128)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun r ↦ (81 - 32 * pFun r) * (1 - ε) / 128 + 65 * ε / 128)
            (-((1 - ε) / 4) * p') t := by
          refine (((((hp_deriv.const_mul 32).const_sub 81).mul_const (1 - ε)).div_const
            128).add_const (65 * ε / 128)).congr_deriv ?_; ring
        exact (h1.add (h2.mul (hasDerivAt_pow 2 t))).congr_deriv (by ring)
      have htp_le : t ^ 2 * p' ≤ 1 / 2 := by
        have hs_pos : 0 < sFun t := by simp only [sFun]; positivity
        have ht2_s : t ^ 2 * (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) ≤ sFun t / 2 := by
          rw [show t ^ 2 * (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) =
            (t / (1 + t ^ 2)) * sFun t by simp only [sFun]; field_simp [ha.ne']]
          have hfrac : t / (1 + t ^ 2) ≤ 1 / 2 := by
            rw [div_le_iff₀ ha]; nlinarith [sq_nonneg (t - 1)]
          nlinarith
        have hsE : 2 * sFun t * E ≤ 1 := by
          have hexp_ge : 2 * sFun t ≤ Real.exp (2 * sFun t) :=
            le_trans (by linarith) (Real.add_one_le_exp (2 * sFun t))
          calc 2 * sFun t * E ≤ Real.exp (2 * sFun t) * Real.exp (-(2 * sFun t)) :=
                mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h1E_ge1 : 1 ≤ (1 + E) ^ 2 := by nlinarith [Real.exp_pos (-(2 * sFun t))]
        calc t ^ 2 * p'
            = 2 * (t ^ 2 * (κ / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)))) * E / (1 + E) ^ 2 := by
              simp only [p']; ring
          _ ≤ 2 * (sFun t / 2) * E / (1 + E) ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (sq_nonneg _)
          _ ≤ (sFun t * E) / 1 := div_le_div₀ (by positivity) (by linarith) zero_lt_one h1E_ge1
          _ ≤ 1 / 2 := by linarith
      have hp_le1 : pFun t ≤ 1 := by
        simp only [pFun]; rw [div_le_iff₀ h1E]; linarith [Real.exp_pos (-(2 * sFun t))]
      have hg'_pos : 0 < 1 / 2 + t / 64 +
          2 * t * ((81 - 32 * pFun t) * (1 - ε) / 128 + 65 * ε / 128) -
          ((1 - ε) / 4) * (t ^ 2 * p') := by
        have hcoef_nn : 0 ≤ 2 * t * ((81 - 32 * pFun t) * (1 - ε) / 128 + 65 * ε / 128) :=
          mul_nonneg (by positivity) (by nlinarith)
        nlinarith
      intro h0; linarith [(h0.congr_of_eventuallyEq hev.symm).unique hg_deriv]
    intro θ hθ
    have hlin : HasFDerivAt vec1 ((ContinuousLinearMap.id ℝ ℝ).smulRight (vec1 1)) (θ.ofLp 0) :=
      HasFDerivAt.congr_of_eventuallyEq
        ((hasFDerivAt_id (θ.ofLp 0)).smul_const (vec1 1))
        (Filter.Eventually.of_forall fun s ↦ by ext i; simp [vec1])
    have h1d : HasDerivAt (fun s ↦ Γ (vec1 s)) 0 (θ.ofLp 0) := by
      have hcomp := (by simpa [hvec_eta θ] using hθ : HasFDerivAt Γ 0 (vec1 (θ.ofLp 0))).comp
        (θ.ofLp 0) hlin
      simpa [Function.comp_def] using hcomp.hasDerivAt
    rcases lt_trichotomy (θ.ofLp 0) 0 with hlt | heq0 | hgt
    · have hneg : HasDerivAt (fun s ↦ Γ (vec1 s)) 0 (-(θ.ofLp 0)) := by
        have h1d' : HasDerivAt (fun s ↦ Γ (vec1 s)) 0 (-(-(θ.ofLp 0))) := by
          simpa only [neg_neg] using h1d
        have hc := h1d'.comp (-(θ.ofLp 0)) (hasDerivAt_neg (-(θ.ofLp 0)))
        simp only [mul_neg, mul_one, neg_zero] at hc
        exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hΓ_even s).symm)
      exact hpos_no_crit (by linarith) hneg
    · rw [heq0] at h1d
      have hlim := h1d.tendsto_slope_zero_right
      have hge : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤ s⁻¹ • (Γ (vec1 (0 + s)) - Γ (vec1 0)) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [zero_add, smul_eq_mul, hΓ0, inv_mul_eq_div, le_div_iff₀ hs]
        have hgap := hΓ_zero_gap s; rw [abs_of_pos hs] at hgap; linarith
      have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hlim hge
      linarith
    · exact hpos_no_crit hgt h1d
  · intro φRule hφ θ hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hzero
    simp only [WithLp.ofLp_zero, Pi.zero_apply, tamedMsbeMeanFlow_def, msbeMeanFlow_def,
      Fintype.sum_prod_type, Fin.sum_univ_two, tamedJointStationary_apply,
      msbeCounter_tamedStateStationary ε κ hε₀ hε₁.le] at h0
    have helig (x u : Fin 2) :
        (msbeElig msbeCounterP (1 / 4) msbeCounterPsi (φRule θ) x u).ofLp 0 =
          (if x = 0 then 0 else if u = 0 then -1 else 1) -
            (1 / 8 : ℝ) * (if φRule θ 1 = 0 then -1 else 1) := by
      simp only [msbeElig_def, msbeCounterP, Fin.sum_univ_two, msbeCounterPsi]
      fin_cases x <;> fin_cases u <;> (by_cases h1 : φRule θ 1 = 0 <;> simp [h1] <;> norm_num)
    have hp0 := (isStochasticMatrix_tamedGibbsPolicy msbeCounterPsi hν hε₀.le hε₁.le κ
      θ).row_sum 0
    have hp1 := (isStochasticMatrix_tamedGibbsPolicy msbeCounterPsi hν hε₀.le hε₁.le κ
      θ).row_sum 1
    rw [Fin.sum_univ_two] at hp0 hp1
    have hp10_pos : 0 < tamedGibbsPolicy msbeCounterPsi msbeCounterNu ε κ θ 1 0 := by
      rw [tamedGibbsPolicy_apply, msbeCounterNu]
      linarith [mul_nonneg (show 0 ≤ 1 - ε by linarith)
        (tamedGibbsCore_pos msbeCounterPsi κ θ 1 0).le]
    have hp11_pos : 0 < tamedGibbsPolicy msbeCounterPsi msbeCounterNu ε κ θ 1 1 := by
      rw [tamedGibbsPolicy_apply, msbeCounterNu]
      linarith [mul_nonneg (show 0 ≤ 1 - ε by linarith)
        (tamedGibbsCore_pos msbeCounterPsi κ θ 1 1).le]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      helig, hres θ, Fin.isValue, ite_true, one_ne_zero, ite_false] at h0
    set t := θ.ofLp 0
    rcases lt_trichotomy t 0 with ht | ht0 | ht
    · have hφ1 : φRule θ 1 = 1 := by
        have hg := hφ θ 1; rw [msbeCounter_linearQ, msbeCounter_minQ, abs_of_neg ht] at hg
        by_cases h10 : φRule θ 1 = 0
        · simp [h10] at hg; linarith
        · exact Fin.eq_one_of_ne_zero (φRule θ 1) h10
      rw [hφ1, abs_of_neg ht] at h0; simp only [one_ne_zero, ite_false] at h0; nlinarith
    · rw [ht0, abs_zero] at h0
      by_cases h10 : φRule θ 1 = 0 <;> simp only [h10, ite_true, ite_false] at h0 <;> nlinarith
    · have hφ1 : φRule θ 1 = 0 := by
        have hg := hφ θ 1; rw [msbeCounter_linearQ, msbeCounter_minQ, abs_of_pos ht] at hg
        by_cases h10 : φRule θ 1 = 0
        · exact h10
        · simp [h10] at hg; linarith
      rw [hφ1, abs_of_pos ht] at h0; simp only [ite_true] at h0; nlinarith

private lemma differentiableAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ M θ' i j) θ) :
    DifferentiableAt ℝ (fun θ' ↦ (M θ').det) θ := by
  rw [show (fun θ' ↦ (M θ').det) =
    fun θ' ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M θ' (σ i) i by
      funext θ'; exact Matrix.det_apply' (M θ')]
  exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
    (HasFDerivAt.finsetProd (fun i _ ↦ (hM (σ i) i).hasFDerivAt)).differentiableAt _

private lemma differentiableAt_tamedJointStationary {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) :
    DifferentiableAt ℝ (fun θ' ↦ tamedJointStationary P ψ ν ε κ θ' z) θ := by
  have hpol_diff (x : S) (u : A) :
      DifferentiableAt ℝ (fun θ' ↦ tamedGibbsPolicy ψ ν ε κ θ' x u) θ := by
    have hexp (u' : A) : DifferentiableAt ℝ
        (fun θ' ↦ Real.exp (-(tamedInvTemp κ θ' * linearQ ψ θ' x u'))) θ :=
      ((hasFDerivAt_tamedInvTemp_mul_linearQ ψ κ x u' θ).differentiableAt.neg).exp
    have hZ : ∑ u' : A, Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u')) ≠ 0 :=
      (Finset.sum_pos (fun u' _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    have hcore : DifferentiableAt ℝ (fun θ' ↦ tamedGibbsCore ψ κ θ' x u) θ := by
      rw [show (fun θ' ↦ tamedGibbsCore ψ κ θ' x u) = fun θ' ↦
        Real.exp (-(tamedInvTemp κ θ' * linearQ ψ θ' x u)) *
          (∑ u' : A, Real.exp (-(tamedInvTemp κ θ' * linearQ ψ θ' x u')))⁻¹ by
        funext θ'; simp [tamedGibbsCore_apply, div_eq_mul_inv]]
      exact (hexp u).mul ((DifferentiableAt.fun_sum fun u' _ ↦ hexp u').inv hZ)
    simp only [tamedGibbsPolicy_apply]
    exact (hcore.const_mul (1 - ε)).add_const (ε * ν u)
  let A_mat (θ' : EuclideanSpace ℝ (Fin d)) : Matrix S S ℝ :=
    1 - tamedStateMatrix P ψ ν ε κ θ' + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hA_diff (i j : S) : DifferentiableAt ℝ (fun θ' ↦ A_mat θ' i j) θ := by
    change DifferentiableAt ℝ (fun θ' ↦ (1 : Matrix S S ℝ) i j -
      (∑ u : A, P i u j * tamedGibbsPolicy ψ ν ε κ θ' i u) + 1) θ
    exact ((differentiableAt_const _).sub
      (DifferentiableAt.fun_sum fun u _ ↦ (hpol_diff i u).const_mul (P i u j))).add_const 1
  have hdet_ne : (A_mat θ).det ≠ 0 :=
    det_one_sub_tamedStateMatrix_add_ones_ne_zero hP ψ hν hU hε₀ hε₁ κ θ
  have hadj_diff (i j : S) : DifferentiableAt ℝ (fun θ' ↦ (A_mat θ').adjugate i j) θ := by
    rw [show (fun θ' ↦ (A_mat θ').adjugate i j) =
      fun θ' ↦ ((A_mat θ').updateRow j (Pi.single i 1)).det by
        funext θ'; exact Matrix.adjugate_apply _ i j]
    exact differentiableAt_matrix_det fun r s ↦ by
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hr, hA_diff r s]
  have hstate_diff : DifferentiableAt ℝ (fun θ' ↦ tamedStateStationary P ψ ν ε κ θ' z.1) θ := by
    change DifferentiableAt ℝ (fun θ' ↦ ∑ i : S, (A_mat θ')⁻¹ i z.1) θ
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    rw [show (fun θ' ↦ (A_mat θ')⁻¹ i z.1) =
      fun θ' ↦ ((A_mat θ').det)⁻¹ * (A_mat θ').adjugate i z.1 by
        funext θ'; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]]
    exact ((differentiableAt_matrix_det hA_diff).inv hdet_ne).mul (hadj_diff i z.1)
  exact hstate_diff.mul (hpol_diff z.1 z.2)

/-- **Repaired Proposition `t:Q-SGDtamed` (ii), Global Minimum Form**: under the hypotheses of
Proposition `t:Q-SGDtamed`, `tamedMsbeLoss` attains a global minimum $\theta^* \in \mathbb{R}^d$;
moreover, if $\theta^* \in \mathcal{C}^\Theta$, then $\Gamma$ is Fréchet differentiable at
$\theta^*$ with $\nabla \Gamma(\theta^*) = 0$. -/
theorem prop_QSGDtamed_exists_globalMin {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ θStar : EuclideanSpace ℝ (Fin d),
          (∀ θ : EuclideanSpace ℝ (Fin d),
            tamedMsbeLoss P c γ ψ ν ε κ θStar ≤ tamedMsbeLoss P c γ ψ ν ε κ θ) ∧
          (θStar ∈ policyContinuityRegion ψ →
            HasFDerivAt (tamedMsbeLoss P c γ ψ ν ε κ)
              (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) θStar) := by
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hcoerc⟩ :=
    prop_QSGDtamed_loss_coercive hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hcoerc ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ_ge ↦ ?_⟩
  obtain ⟨c₁, hc₁, c₂, hlb⟩ := hκ κ hκ_ge
  set Γ := tamedMsbeLoss P c γ ψ ν ε κ
  have hΓ_cont : Continuous Γ :=
    continuous_tamedMsbeLoss hP c γ ψ hν hApU.isUnichain hε.1 (by linarith [hε.2]) κ
  set R : ℝ := Real.sqrt ((|Γ 0 + c₂| + 1) / c₁) + 1; have hR : 0 ≤ R := by positivity
  obtain ⟨θStar, hθStar_mem, hθStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hΓ_cont.continuousOn
  have hglobal : ∀ θ : EuclideanSpace ℝ (Fin d), Γ θStar ≤ Γ θ := fun θ ↦ by
    by_cases hmem : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hθStar_min hmem
    · have hgt : R < ‖θ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hrt : Real.sqrt ((|Γ 0 + c₂| + 1) / c₁) < ‖θ‖ := by simp only [R] at hgt; linarith
      have hsq : (|Γ 0 + c₂| + 1) / c₁ < ‖θ‖ ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_lt
        (sq_lt_sq' (by linarith [Real.sqrt_nonneg ((|Γ 0 + c₂| + 1) / c₁), norm_nonneg θ]) hrt)
      have hc_lt : |Γ 0 + c₂| + 1 < c₁ * ‖θ‖ ^ 2 :=
        ((div_lt_iff₀ hc₁).mp hsq).trans_eq (mul_comm _ _)
      have h0_le : Γ θStar ≤ Γ 0 := hθStar_min (Metric.mem_closedBall_self hR)
      linarith [le_abs_self (Γ 0 + c₂), hlb θ]
  refine ⟨θStar, hglobal, fun hreg ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ Γ θStar := DifferentiableAt.fun_sum fun z _ ↦
    (differentiableAt_tamedJointStationary hP ψ hν hApU.isUnichain hε.1 (by linarith [hε.2]) κ
      θStar z).mul
      (((hasFDerivAt_bellmanResidual_of_mem_policyContinuityRegion P c γ ψ hreg
        (isGreedyPolicy_greedyPolicyChoice ψ θStar) z.1 z.2).differentiableAt).pow 2)
  have hloc : IsLocalMin Γ θStar := Filter.Eventually.of_forall hglobal
  rw [← hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt]; exact hdiff.hasFDerivAt

/-- A row-stochastic action-selection weight $w : S \to A \to \mathbb{R}$ is $Q^\theta$-greedy
supported if $w(x, u) > 0$ only on greedy minimizers $Q^\theta(x, u) = \underline{Q}^\theta(x)$. -/
def IsGreedyWeight {S A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    (w : S → A → ℝ) : Prop :=
  (∀ x u, 0 ≤ w x u) ∧ (∀ x, ∑ u : A, w x u = 1) ∧
    ∀ x u, w x u * (linearQ ψ θ x u - minQ ψ θ x) = 0

/-- Weighted MSBE eligibility vector generalizing `msbeElig` to randomized action weights `w`. -/
noncomputable def msbeWeightedElig {S A : Type*} {d : ℕ} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (w : S → A → ℝ) (x : S) (u : A) : EuclideanSpace ℝ (Fin d) :=
  ψ (x, u) - γ • ∑ x' : S, P x u x' • ∑ u' : A, w x' u' • ψ (x', u')

/-- Filippov/Clarke set-valued MSBE mean flow at parameter $\theta$ under the
$(\varepsilon, \kappa)$-tamed Gibbs stationary distribution $\varpi_\theta$. -/
def msbeFilippovSet {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ w : S → A → ℝ, IsGreedyWeight ψ θ w ∧
    v = ∑ z : S × A,
      (tamedJointStationary P ψ ν ε κ θ z * bellmanResidual P c γ ψ θ z.1 z.2) •
        msbeWeightedElig P γ ψ w z.1 z.2}

/-- **Repaired Proposition `t:Q-SGDtamed` (ii), Filippov Equilibrium Form**: under the hypotheses
of Proposition `t:Q-SGDtamed`, there exists $\theta^* \in \mathbb{R}^d$ such that
$0 \in \mathrm{msbeFilippovSet}(\theta^*)$. -/
theorem prop_QSGDtamed_exists_filippov_zero {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ θStar : EuclideanSpace ℝ (Fin d),
          0 ∈ msbeFilippovSet P c γ ψ ν ε κ θStar := by
  have : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hcore⟩ := exists_tamed_quad_gap_bound hP hγ₀ hγ₁ ψ hν hApU hPosDef
  set C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, μ₀, hμ₀, hbound⟩ := hcore ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ ↦ ?_⟩
  set α₁ : ℝ := ((1 - γ) ^ 2 / 24) * μ₀; have hα₁ : 0 < α₁ := by positivity
  set C_g : ℝ := 2 * (Fintype.card A : ℝ)
  set M₀ : ℝ := Real.sqrt (C_g / α₁) + 1
  set K₀ : ℝ := ((1 - γ) ^ 2 / 12) * μ₀ + C_max ^ 2 + α₁
  set b₀ : ℝ := Real.sqrt ((K₀ + 1) / (α₁ / 2)) + 1; have hb₀ : 0 < b₀ := by positivity
  let fSeq (n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ z * bellmanResidual P c γ ψ θ z.1 z.2) •
      msbeWeightedElig P γ ψ (tamedGibbsCore ψ (M₀ + (n : ℝ) + 1) θ) z.1 z.2
  have hf_root (n : ℕ) : ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ b₀ ∧ fSeq n θ = 0 := by
    set M := M₀ + (n : ℝ) + 1; have hM_pos : 0 < M := by positivity
    have hM_ge : Real.sqrt (C_g / α₁) ≤ M := by
      simp only [M, M₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_sq : C_g / M ^ 2 ≤ α₁ := by
      have hsq : C_g / α₁ ≤ M ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (C_g / α₁)]) hM_ge)
      rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
      exact ((div_le_iff₀ hα₁).mp hsq).trans_eq (mul_comm _ _)
    have helig_cont (z : S × A) : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
        msbeWeightedElig P γ ψ (tamedGibbsCore ψ M θ) z.1 z.2 := by
      change Continuous fun θ ↦ ψ (z.1, z.2) - γ • ∑ x' : S, P z.1 z.2 x' •
        ∑ u' : A, tamedGibbsCore ψ M θ x' u' • ψ (x', u')
      refine continuous_const.sub ((continuous_finsetSum Finset.univ fun x' _ ↦
        (continuous_finsetSum Finset.univ fun u' _ ↦
          ((continuous_tamedGibbsCore ψ M).matrix_elem x' u').smul continuous_const
        ).const_smul (P z.1 z.2 x')).const_smul γ)
    have hf_cont : Continuous (fSeq n) := continuous_finsetSum _ fun z _ ↦
      ((((continuous_apply z).comp (continuous_tamedJointStationary hP ψ hν hApU.isUnichain hε.1
        (by linarith [hε.2]) κ)).mul (continuous_bellmanResidual P c γ ψ z.1 z.2)).smul
        (helig_cont z))
    refine exists_zero_of_continuous_coercive hf_cont hb₀ fun θ hnorm ↦ ?_
    obtain ⟨hQ_lb, hpmin_le⟩ := hbound κ hκ θ
    have hϖ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε.1 (by linarith [hε.2])
      κ θ
    have hterm (z : S × A) :
        bellmanResidual P c γ ψ θ z.1 z.2 *
            ⟪θ, msbeWeightedElig P γ ψ (tamedGibbsCore ψ M θ) z.1 z.2⟫_ℝ ≤
          -((1 - γ) / 2) * ((linearQ ψ θ z.1 z.2) ^ 2 -
            γ * (∑ x' : S, P z.1 z.2 x' * minQ ψ θ x') ^ 2) +
            (C_max ^ 2 + (C_g / M ^ 2) * (1 + ‖θ‖ ^ 2)) := by
      set Qz := linearQ ψ θ z.1 z.2; set gz := ∑ x' : S, P z.1 z.2 x' * minQ ψ θ x'
      set δz := γ * ∑ x' : S, P z.1 z.2 x' * ∑ u' : A,
        tamedGibbsCore ψ M θ x' u' * (linearQ ψ θ x' u' - minQ ψ θ x')
      have helig_in : ⟪θ, msbeWeightedElig P γ ψ (tamedGibbsCore ψ M θ) z.1 z.2⟫_ℝ =
          (Qz - γ * gz) - δz := by
        simp only [msbeWeightedElig, inner_sub_right, real_inner_smul_right, inner_sum, Qz, gz,
          δz, linearQ_def]
        rw [sub_sub, ← mul_add]; congr 2; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hrow := (isStochasticMatrix_tamedGibbsCore ψ M θ).row_sum x'
        rw [← mul_add]; congr 1
        calc ∑ u' : A, tamedGibbsCore ψ M θ x' u' * ⟪θ, ψ (x', u')⟫_ℝ
            = minQ ψ θ x' * (∑ u' : A, tamedGibbsCore ψ M θ x' u') +
                ∑ u' : A, tamedGibbsCore ψ M θ x' u' * (⟪θ, ψ (x', u')⟫_ℝ - minQ ψ θ x') := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by rw [hrow, mul_one]
      have hδ_sq : δz ^ 2 ≤ (C_g / M ^ 2) * (1 + ‖θ‖ ^ 2) := by
        have hcore_j (x' : S) : (∑ u' : A, tamedGibbsCore ψ M θ x' u' *
            (linearQ ψ θ x' u' - minQ ψ θ x')) ^ 2 ≤ C_g * (1 + ‖θ‖ ^ 2) / M ^ 2 :=
          (sq_sum_prob_le ((isStochasticMatrix_tamedGibbsCore ψ M θ).nonneg x')
            ((isStochasticMatrix_tamedGibbsCore ψ M θ).row_sum x') _).trans
            (gibbsCore_sq_gap_le ψ hM_pos θ x')
        have hp_j : (∑ x' : S, P z.1 z.2 x' * ∑ u' : A, tamedGibbsCore ψ M θ x' u' *
            (linearQ ψ θ x' u' - minQ ψ θ x')) ^ 2 ≤ C_g * (1 + ‖θ‖ ^ 2) / M ^ 2 := by
          refine (sq_sum_prob_le (hP.nonneg z.1 z.2) (hP.sum_eq_one z.1 z.2) _).trans ?_
          calc _ ≤ ∑ x' : S, P z.1 z.2 x' * (C_g * (1 + ‖θ‖ ^ 2) / M ^ 2) :=
                Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hcore_j x')
                  (hP.nonneg z.1 z.2 x')
            _ = _ := by rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]
        calc δz ^ 2 = γ ^ 2 * (∑ x' : S, P z.1 z.2 x' * ∑ u' : A, tamedGibbsCore ψ M θ x' u' *
              (linearQ ψ θ x' u' - minQ ψ θ x')) ^ 2 := by simp only [δz]; ring
          _ ≤ 1 * (C_g * (1 + ‖θ‖ ^ 2) / M ^ 2) := mul_le_mul (by nlinarith) hp_j (sq_nonneg _)
              zero_le_one
          _ = (C_g / M ^ 2) * (1 + ‖θ‖ ^ 2) := by ring
      have hle : |c z.1 z.2| ≤ C_max := Finset.le_sup' (fun w : S × A ↦ |c w.1 w.2|) (mem_univ z)
      have hcz : (c z.1 z.2) ^ 2 ≤ C_max ^ 2 := by
        nlinarith [sq_abs (c z.1 z.2), abs_nonneg (c z.1 z.2)]
      have hd : (1 - γ) * (Qz ^ 2 - γ * gz ^ 2) ≤ (Qz - γ * gz) ^ 2 := by
        nlinarith [sq_nonneg (Qz - gz)]
      rw [helig_in, bellmanResidual_def]
      change (-Qz + c z.1 z.2 + γ * gz) * (Qz - γ * gz - δz) ≤ _
      nlinarith [sq_nonneg ((Qz - γ * gz) - 2 * c z.1 z.2), sq_nonneg (c z.1 z.2 + δz),
        sq_nonneg ((Qz - γ * gz) / 2 + δz)]
    have hsum_le : ⟪θ, fSeq n θ⟫_ℝ ≤ -α₁ * ‖θ‖ ^ 2 + K₀ := by
      simp only [fSeq, inner_sum]
      rw [show ∑ z : S × A, ⟪θ, (tamedJointStationary P ψ ν ε κ θ z *
            bellmanResidual P c γ ψ θ z.1 z.2) •
              msbeWeightedElig P γ ψ (tamedGibbsCore ψ M θ) z.1 z.2⟫_ℝ =
          ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
            (bellmanResidual P c γ ψ θ z.1 z.2 *
              ⟪θ, msbeWeightedElig P γ ψ (tamedGibbsCore ψ M θ) z.1 z.2⟫_ℝ) from
        Finset.sum_congr rfl fun z _ ↦ by rw [real_inner_smul_right]; ring]
      refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z) (hϖ.nonneg z)).trans
        ?_
      rw [sum_tamed_bellman_aux P ψ ν ε κ γ (-((1 - γ) / 2))
        (C_max ^ 2 + (C_g / M ^ 2) * (1 + ‖θ‖ ^ 2)) θ hϖ]
      have hCM : (C_g / M ^ 2) * (1 + ‖θ‖ ^ 2) ≤ α₁ * (1 + ‖θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hM_sq (by positivity)
      simp only [α₁, K₀] at hCM ⊢; nlinarith [show 0 < 1 - γ by linarith]
    have hb_sq : (K₀ + 1) / (α₁ / 2) ≤ ‖θ‖ ^ 2 := by
      have hrt : Real.sqrt ((K₀ + 1) / (α₁ / 2)) ≤ ‖θ‖ := by rw [hnorm]; simp only [b₀]; linarith
      exact (Real.sq_sqrt (by positivity)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg ((K₀ + 1) / (α₁ / 2)), norm_nonneg θ]) hrt)
    have hlt : -α₁ * ‖θ‖ ^ 2 + K₀ ≤ -(α₁ / 2) * ‖θ‖ ^ 2 - 1 := by
      linarith [(div_le_iff₀ (show 0 < α₁ / 2 by positivity)).mp hb_sq]
    have hneg : ⟪θ, fSeq n θ⟫_ℝ ≤ -(α₁ / 2) * b₀ ^ 2 - 1 := by rw [← hnorm]; linarith
    nlinarith [sq_pos_of_pos hb₀]
  choose θSeq hθ_norm hf_eq using hf_root
  let wSeq (n : ℕ) : S × A → ℝ := fun z ↦ tamedGibbsCore ψ (M₀ + (n : ℝ) + 1) (θSeq n) z.1 z.2
  let Kset : Set (EuclideanSpace ℝ (Fin d) × (S × A → ℝ)) :=
    Metric.closedBall 0 b₀ ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall 0 b₀).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem (n : ℕ) : (θSeq n, wSeq n) ∈ Kset := by
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hθ_norm n, fun z _ ↦ ?_⟩
    have hcore := isStochasticMatrix_tamedGibbsCore ψ (M₀ + (n : ℝ) + 1) (θSeq n)
    exact ⟨hcore.nonneg z.1 z.2, by
      rw [← hcore.row_sum z.1]
      exact Finset.single_le_sum (fun u' _ ↦ hcore.nonneg z.1 u') (mem_univ z.2)⟩
  obtain ⟨⟨θStar, wLim⟩, _, φSub, hφ_mono, hconv⟩ := hK_compact.tendsto_subseq hmem
  have hθ_conv : Tendsto (θSeq ∘ φSub) atTop (𝓝 θStar) := (continuous_fst.tendsto _).comp hconv
  have hw_conv (x : S) (u : A) :
      Tendsto (fun k ↦ wSeq (φSub k) (x, u)) atTop (𝓝 (wLim (x, u))) :=
    ((continuous_apply (x, u)).tendsto _).comp ((continuous_snd.tendsto _).comp hconv)
  let wStar : S → A → ℝ := fun x u ↦ wLim (x, u)
  refine ⟨θStar, wStar, ⟨fun x u ↦ ?_, fun x ↦ ?_, fun x u ↦ ?_⟩, ?_⟩
  · exact ge_of_tendsto (hw_conv x u) (Filter.Eventually.of_forall fun k ↦
      (isStochasticMatrix_tamedGibbsCore ψ _ (θSeq (φSub k))).nonneg x u)
  · have hsum_k (k : ℕ) : ∑ u : A, wSeq (φSub k) (x, u) = 1 :=
      (isStochasticMatrix_tamedGibbsCore ψ _ (θSeq (φSub k))).row_sum x
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun u _ ↦ hw_conv x u)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (hsum_k k).symm)
  · have hgap_tendsto : Tendsto (fun k ↦ wSeq (φSub k) (x, u) *
        (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x)) atTop
        (𝓝 (wStar x u * (linearQ ψ θStar x u - minQ ψ θStar x))) :=
      (hw_conv x u).mul (((continuous_id.inner continuous_const).tendsto θStar |>.comp hθ_conv).sub
        (((continuous_minQ ψ x).tendsto θStar).comp hθ_conv))
    have hgap_zero : Tendsto (fun k ↦ wSeq (φSub k) (x, u) *
        (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x)) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun k : ℕ ↦
          Real.sqrt (C_g * (1 + b₀ ^ 2)) * ((M₀ + (φSub k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa [mul_zero] using Tendsto.const_mul (Real.sqrt (C_g * (1 + b₀ ^ 2)))
          (tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop 1
            (tendsto_atTop_add_const_left atTop M₀
              (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))))
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun k ↦ ?_) hmaj
      set M := M₀ + (φSub k : ℝ) + 1; have hM : 0 < M := by positivity
      have hgap_nn : 0 ≤ linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x :=
        sub_nonneg.mpr (minQ_le ψ _ x u)
      have hw_nn : 0 ≤ wSeq (φSub k) (x, u) :=
        (isStochasticMatrix_tamedGibbsCore ψ M _).nonneg x u
      have hw1 : wSeq (φSub k) (x, u) ≤ 1 := by
        rw [← (isStochasticMatrix_tamedGibbsCore ψ M _).row_sum x]
        exact Finset.single_le_sum
          (fun u' _ ↦ (isStochasticMatrix_tamedGibbsCore ψ M _).nonneg x u') (mem_univ u)
      have hnn : 0 ≤ wSeq (φSub k) (x, u) *
          (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x) := mul_nonneg hw_nn hgap_nn
      have hsq_le : (wSeq (φSub k) (x, u) *
          (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x)) ^ 2 ≤
            C_g * (1 + b₀ ^ 2) / M ^ 2 := by
        have hw_sq : wSeq (φSub k) (x, u) ^ 2 ≤ wSeq (φSub k) (x, u) := by
          nlinarith [mul_le_of_le_one_right hw_nn hw1]
        calc (wSeq (φSub k) (x, u) *
              (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x)) ^ 2
            = wSeq (φSub k) (x, u) ^ 2 *
                (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x) ^ 2 := by ring
          _ ≤ wSeq (φSub k) (x, u) *
                (linearQ ψ (θSeq (φSub k)) x u - minQ ψ (θSeq (φSub k)) x) ^ 2 :=
              mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)
          _ ≤ ∑ u' : A, tamedGibbsCore ψ M (θSeq (φSub k)) x u' *
                (linearQ ψ (θSeq (φSub k)) x u' - minQ ψ (θSeq (φSub k)) x) ^ 2 :=
              Finset.single_le_sum (f := fun u' : A ↦ tamedGibbsCore ψ M (θSeq (φSub k)) x u' *
                (linearQ ψ (θSeq (φSub k)) x u' - minQ ψ (θSeq (φSub k)) x) ^ 2)
                (fun u' _ ↦ mul_nonneg ((isStochasticMatrix_tamedGibbsCore ψ M _).nonneg x u')
                  (sq_nonneg _)) (mem_univ u)
          _ ≤ C_g * (1 + ‖θSeq (φSub k)‖ ^ 2) / M ^ 2 := gibbsCore_sq_gap_le ψ hM _ x
          _ ≤ C_g * (1 + b₀ ^ 2) / M ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add_right
                (sq_le_sq' (by linarith [norm_nonneg (θSeq (φSub k))]) (hθ_norm (φSub k))) 1)
                (by positivity)) (sq_nonneg M)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← Real.sqrt_sq hnn]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hM.le, div_eq_mul_inv])
    exact tendsto_nhds_unique hgap_tendsto hgap_zero
  · have hlim_flow : Tendsto (fun k ↦ fSeq (φSub k) (θSeq (φSub k))) atTop
        (𝓝 (∑ z : S × A, (tamedJointStationary P ψ ν ε κ θStar z *
          bellmanResidual P c γ ψ θStar z.1 z.2) • msbeWeightedElig P γ ψ wStar z.1 z.2)) :=
      tendsto_finsetSum _ fun z _ ↦
        (((((continuous_apply z).comp (continuous_tamedJointStationary hP ψ hν hApU.isUnichain hε.1
          (by linarith [hε.2]) κ)).mul (continuous_bellmanResidual P c γ ψ z.1 z.2)).tendsto θStar
          |>.comp hθ_conv)).smul (tendsto_const_nhds.sub (Tendsto.const_smul
            (tendsto_finsetSum _ fun x' _ ↦ Tendsto.const_smul
              (tendsto_finsetSum _ fun u' _ ↦ (hw_conv x' u').smul tendsto_const_nhds) _) _))
    exact (tendsto_nhds_unique hlim_flow
      ((tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin d)))).congr
        fun k ↦ (hf_eq (φSub k)).symm)).symm

end MSBEStationaryAnalysis

end Papers.arxiv_2602_06146

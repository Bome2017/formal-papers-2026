module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Logan, Ning Qi, Bolun Xu,
   "Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked
   Services", arXiv:2602.16586, https://arxiv.org/abs/2602.16586. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2602_16586.Formulation

import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Stage Peak Shaving and Energy Arbitrage Decomposition (Proposition 1)

This module formalizes Proposition 1 and its proof from Section II-B
of Emily Logan, Ning Qi, and Bolun Xu, *Nonparametric Kernel Regression for Coordinated Energy
Storage Peak Shaving with Stacked Services* (`arXiv:2602.16586`, IEEE PES GM 2026).

## Main declarations

- `exists_threshold_forall_gt_isMinOn_add_smul_iff`: exact lexicographic linear programming
  penalty equivalence on a polyhedron `A.halfspacePolyhedron b` proved via `Matrix.farkas_affine`.
- `combinedNonlinearProgram`, `psNonlinearProgram`, `isKKTPoint_combined_rescaled`: KKT program
  formulation (`Optimization.NonlinearProgram`) and Lagrange-multiplier rescaling
  `(\tilde{\mu}, \tilde{\nu}) = (\mu / \kappa, \nu / \kappa)` from equations (5)–(7).
- `exists_meet_schedule_of_same_peak`, `socTrajectory_le_of_isMinOn_sum_soc`: meet-semilattice
  closure of the peak-optimal face $S^*$ under pointwise minimum of state-of-charge trajectories,
  establishing that Stage 1 selects the unique coordinate-wise minimum SoC reserve trajectory $e^*$
  over $S^*$ without restricting Stage 2 arbitrage feasibility.
- `equivalence_prop`: Proposition 1, establishing thresholds
  $\delta_0 > 0$ and $\kappa_0 > 0$ such that for all $0 < \delta < \delta_0$ and
  $\kappa > \kappa_0$, solving Stage 1 (`IsPSStage1Optimal`) followed by Stage 2
  (`IsArbStage2Optimal`) is equivalent to solving the combined problem (`IsCombinedOptimal`).
- `exists_nontrivial_equivalence_instance`: concrete 2-step behind-the-meter battery witness
  jointly satisfying all hypotheses of `equivalence_prop`, with optimal peak $p^* = 0.25$
  (matching the proved bound `1 / 4 ≤ pStar`) and a feasible $p = 0.5$ schedule achieving
  arbitrage cost $-9.5$.

## Source correspondence

From `PS.tex` (`arXiv:2602.16586`):

- `\label{Equivalence_Prop}` (`PS.tex:204–206`): `equivalence_prop`.
- Proof of Proposition 1 (`\label{eq:kkt_combined}`, `PS.tex:208–241`):
  `isKKTPoint_combined_rescaled`, `exists_threshold_forall_gt_isMinOn_add_smul_iff`,
  `exists_meet_schedule_of_same_peak`, `socTrajectory_le_of_isMinOn_sum_soc`.
-/

public section

namespace Papers.arxiv_2602_16586

open Finset BigOperators

section ExactLexicographicLP

/-- **Exact Lexicographic LP Penalty Equivalence.** Let $P = \{x \in \mathbb{R}^n \mid A x \le b\}$
be a half-space polyhedron, and let $x^* \in P$ minimize $c_1 \cdot x$ over $P$ and minimize
$c_2 \cdot x$ over the optimal face $P^* = \{x \in P \mid c_1 \cdot x \le c_1 \cdot x^*\}$.
Then there exists $\kappa_0 \ge 0$ such that for every $\kappa > \kappa_0$ and every $x \in P$,
$x$ minimizes $(c_2 + \kappa c_1) \cdot x$ over $P$ if and only if $x \in P^*$ and $x$ minimizes
$c_2 \cdot x$ over $P^*$. -/
theorem exists_threshold_forall_gt_isMinOn_add_smul_iff
    {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c₁ c₂ : n → ℝ) (xStar : n → ℝ)
    (hxStar : xStar ∈ A.halfspacePolyhedron b)
    (hc₁ : ∀ x ∈ A.halfspacePolyhedron b, dotProduct c₁ xStar ≤ dotProduct c₁ x)
    (hc₂ : ∀ x ∈ A.halfspacePolyhedron b,
      dotProduct c₁ x ≤ dotProduct c₁ xStar → dotProduct c₂ xStar ≤ dotProduct c₂ x) :
    ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ < κ → ∀ x ∈ A.halfspacePolyhedron b,
      (∀ y ∈ A.halfspacePolyhedron b,
        dotProduct (c₂ + κ • c₁) x ≤ dotProduct (c₂ + κ • c₁) y) ↔
      (dotProduct c₁ x ≤ dotProduct c₁ xStar ∧ dotProduct c₂ x ≤ dotProduct c₂ xStar) := by
  cases nonempty_fintype m
  let A' : Matrix (m ⊕ Unit) n ℝ :=
    Matrix.of fun i j ↦ match i with | Sum.inl r => A r j | Sum.inr () => c₁ j
  let b' : m ⊕ Unit → ℝ :=
    fun i ↦ match i with | Sum.inl r => b r | Sum.inr () => dotProduct c₁ xStar
  have hfeas' : ∃ x : n → ℝ, A'.mulVec x ≤ b' := by
    refine ⟨xStar, fun i ↦ ?_⟩
    rcases i with r | ⟨⟩
    · exact (Matrix.mem_halfspacePolyhedron_iff.mp hxStar) r
    · exact le_rfl
  have hvalid : ∀ x : n → ℝ, A'.mulVec x ≤ b' → dotProduct (-c₂) x ≤ dotProduct (-c₂) xStar := by
    intro x hx
    have hxP : x ∈ A.halfspacePolyhedron b :=
      Matrix.mem_halfspacePolyhedron_iff.mpr fun r ↦ hx (Sum.inl r)
    have hxc₁ : dotProduct c₁ x ≤ dotProduct c₁ xStar := hx (Sum.inr ())
    have h2 := hc₂ x hxP hxc₁
    simp only [neg_dotProduct]
    linarith
  rcases A'.farkas_affine hfeas' (-c₂) (dotProduct (-c₂) xStar) |>.mp hvalid with
    ⟨u, hu_nonneg, hu_eq, hu_le⟩
  let v : m → ℝ := fun r ↦ u (Sum.inl r)
  let μ : ℝ := u (Sum.inr ())
  have hv_nonneg : ∀ r : m, 0 ≤ v r := fun r ↦ hu_nonneg (Sum.inl r)
  have hμ_nonneg : 0 ≤ μ := hu_nonneg (Sum.inr ())
  have hdual_eq : ∀ j : n, ∑ r : m, A r j * v r + μ * c₁ j = -c₂ j := by
    intro j
    have hj := congrFun hu_eq j
    change dotProduct (A'.transpose j) u = (-c₂) j at hj
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_subsingleton _ ()] at hj
    simpa [A', v, μ, mul_comm] using hj
  have hdual_dot :
      ∀ x : n → ℝ, dotProduct v (A.mulVec x) + μ * dotProduct c₁ x = -dotProduct c₂ x := by
    intro x
    simp only [dotProduct, Matrix.mulVec]
    calc (∑ r : m, v r * ∑ j : n, A r j * x j) + μ * ∑ j : n, c₁ j * x j
        = (∑ r : m, ∑ j : n, v r * (A r j * x j)) + ∑ j : n, μ * (c₁ j * x j) := by
            simp only [Finset.mul_sum]
      _ = ∑ j : n, (∑ r : m, A r j * v r + μ * c₁ j) * x j := by
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [add_mul, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun r _ ↦ by ring
            · ring
      _ = ∑ j : n, (-c₂ j) * x j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hdual_eq j]
      _ = -∑ j : n, c₂ j * x j := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
  have hub_le : dotProduct v b + μ * dotProduct c₁ xStar ≤ -dotProduct c₂ xStar := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_subsingleton _ ()] at hu_le
    simpa only [dotProduct, b', v, μ, neg_dotProduct, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] using hu_le
  have hv_slack_xStar : dotProduct v b - dotProduct v (A.mulVec xStar) = 0 := by
    have hAxStar : A.mulVec xStar ≤ b := Matrix.mem_halfspacePolyhedron_iff.mp hxStar
    have hge : 0 ≤ dotProduct v b - dotProduct v (A.mulVec xStar) := by
      rw [← dotProduct_sub]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hv_nonneg r) (sub_nonneg.mpr (hAxStar r))
    have hd := hdual_dot xStar
    linarith
  have hdiff_id : ∀ (κ : ℝ) (x : n → ℝ),
      dotProduct (c₂ + κ • c₁) x - dotProduct (c₂ + κ • c₁) xStar =
        (dotProduct v b - dotProduct v (A.mulVec x)) +
          (κ - μ) * (dotProduct c₁ x - dotProduct c₁ xStar) := by
    intro κ x
    have hcx : dotProduct (c₂ + κ • c₁) x = dotProduct c₂ x + κ * dotProduct c₁ x := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hcxS : dotProduct (c₂ + κ • c₁) xStar = dotProduct c₂ xStar + κ * dotProduct c₁ xStar := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hdx := hdual_dot x
    have hdxS := hdual_dot xStar
    linarith
  refine ⟨μ, hμ_nonneg, fun κ hκ x hxP ↦ ?_⟩
  have hslack_nonneg : 0 ≤ dotProduct v b - dotProduct v (A.mulVec x) := by
    have hAx : A.mulVec x ≤ b := Matrix.mem_halfspacePolyhedron_iff.mp hxP
    rw [← dotProduct_sub]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hv_nonneg r) (sub_nonneg.mpr (hAx r))
  have hc1_nonneg : 0 ≤ dotProduct c₁ x - dotProduct c₁ xStar := sub_nonneg.mpr (hc₁ x hxP)
  have hxStar_min : ∀ y ∈ A.halfspacePolyhedron b,
      dotProduct (c₂ + κ • c₁) xStar ≤ dotProduct (c₂ + κ • c₁) y := by
    intro y hyP
    have hsl : 0 ≤ dotProduct v b - dotProduct v (A.mulVec y) := by
      have hAy : A.mulVec y ≤ b := Matrix.mem_halfspacePolyhedron_iff.mp hyP
      rw [← dotProduct_sub]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hv_nonneg r) (sub_nonneg.mpr (hAy r))
    have hc1y : 0 ≤ dotProduct c₁ y - dotProduct c₁ xStar := sub_nonneg.mpr (hc₁ y hyP)
    have hky : 0 ≤ (κ - μ) * (dotProduct c₁ y - dotProduct c₁ xStar) :=
      mul_nonneg (sub_nonneg.mpr hκ.le) hc1y
    linarith [hdiff_id κ y]
  constructor
  · intro hmin
    have hleS : dotProduct (c₂ + κ • c₁) x ≤ dotProduct (c₂ + κ • c₁) xStar := hmin xStar hxStar
    have hgeS : dotProduct (c₂ + κ • c₁) xStar ≤ dotProduct (c₂ + κ • c₁) x := hxStar_min x hxP
    have hzero : (dotProduct v b - dotProduct v (A.mulVec x)) +
        (κ - μ) * (dotProduct c₁ x - dotProduct c₁ xStar) = 0 := by
      linarith [hdiff_id κ x]
    have hprod_zero : (κ - μ) * (dotProduct c₁ x - dotProduct c₁ xStar) = 0 := by
      nlinarith [sub_pos.mpr hκ]
    have hc1_eq : dotProduct c₁ x = dotProduct c₁ xStar := by
      rcases mul_eq_zero.mp hprod_zero with hκ0 | hc0
      · linarith [sub_pos.mpr hκ]
      · linarith
    have hc2_eq : dotProduct c₂ x = dotProduct c₂ xStar := by
      have h1 : dotProduct (c₂ + κ • c₁) x = dotProduct c₂ x + κ * dotProduct c₁ x := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      have h2 : dotProduct (c₂ + κ • c₁) xStar = dotProduct c₂ xStar + κ * dotProduct c₁ xStar := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [h1, h2, hc1_eq] at hleS hgeS
      linarith
    exact ⟨hc1_eq.le, hc2_eq.le⟩
  · rintro ⟨hc1_le, hc2_le⟩ y hyP
    have h1 : dotProduct (c₂ + κ • c₁) x = dotProduct c₂ x + κ * dotProduct c₁ x := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct (c₂ + κ • c₁) xStar = dotProduct c₂ xStar + κ * dotProduct c₁ xStar := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hle_xStar : dotProduct (c₂ + κ • c₁) x ≤ dotProduct (c₂ + κ • c₁) xStar := by
      nlinarith [sub_pos.mpr hκ]
    exact hle_xStar.trans (hxStar_min y hyP)

end ExactLexicographicLP

section KKTRescaling

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Combined nonlinear program $F_{\mathrm{arb}}(x) + \kappa F_{\mathrm{PS}}(x)$ with equality
constraints $h_i(x) = 0$ and inequality constraints $0 \le g_j(x)$ (`PS.tex:215–222`). -/
def combinedNonlinearProgram (fArb fPS : E → ℝ) (eqCon : ιEq → E → ℝ)
    (ineqCon : ιIneq → E → ℝ) (κ : ℝ) : Optimization.NonlinearProgram E ιEq ιIneq where
  obj x := fArb x + κ * fPS x
  eqCon := eqCon
  ineqCon := ineqCon

/-- Stage 1 peak-shaving nonlinear program $F_{\mathrm{PS}}(x)$ subject to the same constraints
(`PS.tex:230–233`). -/
def psNonlinearProgram (fPS : E → ℝ) (eqCon : ιEq → E → ℝ)
    (ineqCon : ιIneq → E → ℝ) : Optimization.NonlinearProgram E ιEq ιIneq where
  obj := fPS
  eqCon := eqCon
  ineqCon := ineqCon

/-- **KKT Dual Multiplier Rescaling (`PS.tex:220–232`).** If $(x, \mu, \lambda)$ satisfies the KKT
conditions of `combinedNonlinearProgram` for $\kappa > 0$, then the rescaled multipliers
$\tilde{\mu} = \mu / \kappa$ and $\tilde{\lambda} = \lambda / \kappa$ preserve primal feasibility,
dual non-negativity, and complementary slackness for `psNonlinearProgram` and satisfy the
rescaled stationarity identity
$$\frac{1}{\kappa} D f_{\mathrm{arb}}(x) + D f_{\mathrm{PS}}(x)
  - \sum_i \tilde{\mu}_i D h_i(x) - \sum_j \tilde{\lambda}_j D g_j(x) = 0.$$ -/
theorem isKKTPoint_combined_rescaled {fArb fPS : E → ℝ} {eqCon : ιEq → E → ℝ}
    {ineqCon : ιIneq → E → ℝ} {κ : ℝ} (hκ : 0 < κ) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hfArb : DifferentiableAt ℝ fArb x) (hfPS : DifferentiableAt ℝ fPS x)
    (hkkt : (combinedNonlinearProgram fArb fPS eqCon ineqCon κ).IsKKTPoint x μ lam) :
    (psNonlinearProgram fPS eqCon ineqCon).IsFeasible x ∧
      (∀ j, 0 ≤ lam j / κ) ∧
      (∀ j, (lam j / κ) * ineqCon j x = 0) ∧
      (κ⁻¹ • fderiv ℝ fArb x + fderiv ℝ fPS x -
        (∑ i, (μ i / κ) • fderiv ℝ (eqCon i) x) -
        (∑ j, (lam j / κ) • fderiv ℝ (ineqCon j) x) = 0) := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff] at hkkt
  rcases hkkt with ⟨hfeas, hlam_nonneg, hcs, hstat⟩
  dsimp [combinedNonlinearProgram] at hfeas hcs hstat
  refine ⟨hfeas, fun j ↦ div_nonneg (hlam_nonneg j) hκ.le, fun j ↦ ?_, ?_⟩
  · calc (lam j / κ) * ineqCon j x = (lam j * ineqCon j x) / κ := by ring
      _ = 0 / κ := by rw [hcs j]
      _ = 0 := zero_div κ
  · have hobj_deriv : fderiv ℝ (fun y ↦ fArb y + κ * fPS y) x =
        fderiv ℝ fArb x + κ • fderiv ℝ fPS x :=
      (hfArb.hasFDerivAt.add (hfPS.hasFDerivAt.const_smul κ)).fderiv
    rw [hobj_deriv] at hstat
    have hscaled : κ⁻¹ • (fderiv ℝ fArb x + κ • fderiv ℝ fPS x -
        (∑ i, μ i • fderiv ℝ (eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (ineqCon j) x)) = 0 := by
      rw [hstat, smul_zero]
    simp only [smul_sub, smul_add, inv_smul_smul₀ hκ.ne', smul_smul,
      Finset.smul_sum] at hscaled
    simpa only [div_eq_inv_mul] using hscaled

end KKTRescaling

section MeetSemilatticeAndAttainment

variable {T : ℕ}

/-- **Meet-semilattice closure of fixed-peak feasible schedules.** For any two schedules
`(pStar, d₁, q₁)` and `(pStar, d₂, q₂)` feasible for the same peak `pStar`,
there exists a feasible schedule `(pStar, dMin, qMin)` whose state-of-charge trajectory equals
`min (socTrajectory bat d₁ q₁ k) (socTrajectory bat d₂ q₂ k)` at every timestep `k`. -/
theorem exists_meet_schedule_of_same_peak {bat : BatteryStorage}
    {D : Fin T → ℝ} {pStar : ℝ} {d₁ q₁ d₂ q₂ : Fin T → ℝ}
    (h₁ : IsFeasibleSchedule bat D pStar d₁ q₁) (h₂ : IsFeasibleSchedule bat D pStar d₂ q₂) :
    ∃ dMin qMin : Fin T → ℝ,
      IsFeasibleSchedule bat D pStar dMin qMin ∧
      ∀ k : Fin (T + 1),
        socTrajectory bat dMin qMin k =
          min (socTrajectory bat d₁ q₁ k) (socTrajectory bat d₂ q₂ k) := by
  let e₁ := socTrajectory bat d₁ q₁
  let e₂ := socTrajectory bat d₂ q₂
  let eMin : Fin (T + 1) → ℝ := fun k ↦ min (e₁ k) (e₂ k)
  let Δ₁ : Fin T → ℝ := fun t ↦ e₁ t.succ - e₁ t.castSucc
  let Δ₂ : Fin T → ℝ := fun t ↦ e₂ t.succ - e₂ t.castSucc
  let Δ : Fin T → ℝ := fun t ↦ eMin t.succ - eMin t.castSucc
  have hbetween : ∀ t : Fin T, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      Δ t = a * Δ₁ t + (1 - a) * Δ₂ t := by
    intro t
    have h1_lt : e₁ t.castSucc ≤ e₂ t.castSucc ∨ e₂ t.castSucc ≤ e₁ t.castSucc := le_total _ _
    have h2_lt : e₁ t.succ ≤ e₂ t.succ ∨ e₂ t.succ ≤ e₁ t.succ := le_total _ _
    rcases h1_lt with h1a | h1b <;> rcases h2_lt with h2a | h2b
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      dsimp only [Δ, Δ₁, Δ₂, eMin]
      rw [min_eq_left h1a, min_eq_left h2a]
      ring
    · have hΔ_le : Δ₂ t ≤ Δ t ∧ Δ t ≤ Δ₁ t := by
        dsimp only [Δ, Δ₁, Δ₂, eMin]
        rw [min_eq_left h1a, min_eq_right h2b]
        constructor <;> linarith
      by_cases hden : Δ₁ t = Δ₂ t
      · refine ⟨1, zero_le_one, le_rfl, ?_⟩
        linarith
      · have hpos : 0 < Δ₁ t - Δ₂ t :=
          sub_pos.mpr (lt_of_le_of_ne (hΔ_le.1.trans hΔ_le.2) (Ne.symm hden))
        let a := (Δ t - Δ₂ t) / (Δ₁ t - Δ₂ t)
        refine ⟨a, div_nonneg (sub_nonneg.mpr hΔ_le.1) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hΔ_le.2 _), ?_⟩
        dsimp only [a]
        field_simp [hpos.ne']
        ring
    · have hΔ_le : Δ₁ t ≤ Δ t ∧ Δ t ≤ Δ₂ t := by
        dsimp only [Δ, Δ₁, Δ₂, eMin]
        rw [min_eq_right h1b, min_eq_left h2a]
        constructor <;> linarith
      by_cases hden : Δ₂ t = Δ₁ t
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        linarith
      · have hpos : 0 < Δ₂ t - Δ₁ t :=
          sub_pos.mpr (lt_of_le_of_ne (hΔ_le.1.trans hΔ_le.2) (Ne.symm hden))
        let a := (Δ₂ t - Δ t) / (Δ₂ t - Δ₁ t)
        refine ⟨a, div_nonneg (sub_nonneg.mpr hΔ_le.2) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_left hΔ_le.1 _), ?_⟩
        dsimp only [a]
        field_simp [hpos.ne']
        ring
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      dsimp only [Δ, Δ₁, Δ₂, eMin]
      rw [min_eq_right h1b, min_eq_right h2b]
      ring
  choose a ha₀ ha₁ ha_eq using hbetween
  let dMin : Fin T → ℝ := fun t ↦ a t * d₁ t + (1 - a t) * d₂ t
  let qMin : Fin T → ℝ := fun t ↦ a t * q₁ t + (1 - a t) * q₂ t
  have hsoc_eq : ∀ k : Fin (T + 1), socTrajectory bat dMin qMin k = eMin k := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
        change socTrajectory bat dMin qMin 0 = min (e₁ 0) (e₂ 0)
        simp only [socTrajectory_zero, e₁, e₂, min_self]
    | succ m ih =>
        have hm' : m < T + 1 := Nat.lt_of_succ_lt hm
        let t : Fin T := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        have hstep : socTrajectory bat dMin qMin t.succ =
            socTrajectory bat dMin qMin t.castSucc - dMin t / bat.efficiency +
              bat.efficiency * qMin t := socTrajectory_succ bat dMin qMin t
        have h1_step : Δ₁ t = -d₁ t / bat.efficiency + bat.efficiency * q₁ t := by
          dsimp only [Δ₁, e₁]
          rw [socTrajectory_succ]
          ring
        have h2_step : Δ₂ t = -d₂ t / bat.efficiency + bat.efficiency * q₂ t := by
          dsimp only [Δ₂, e₂]
          rw [socTrajectory_succ]
          ring
        have hcomb : -dMin t / bat.efficiency + bat.efficiency * qMin t = Δ t := by
          rw [ha_eq t, h1_step, h2_step]
          dsimp only [dMin, qMin]
          ring
        change socTrajectory bat dMin qMin t.succ = eMin t.succ
        rw [hstep]
        have ih' : socTrajectory bat dMin qMin t.castSucc = eMin t.castSucc := ih hm'
        dsimp only [eMin] at ih'
        rw [ih']
        dsimp only [Δ, eMin] at hcomb ⊢
        have hassoc :
            min (e₁ t.castSucc) (e₂ t.castSucc) - dMin t / bat.efficiency +
                bat.efficiency * qMin t =
              min (e₁ t.castSucc) (e₂ t.castSucc) +
                (-dMin t / bat.efficiency + bat.efficiency * qMin t) := by
          ring
        linarith
  refine ⟨dMin, qMin, ?_, hsoc_eq⟩
  rw [isFeasibleSchedule_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hp₁, hd₁, hq₁, he₁⟩
  rcases h₂ with ⟨hp₂, hd₂, hq₂, he₂⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · have h1 := hp₁ t
    have h2 := hp₂ t
    dsimp only [dMin, qMin]
    calc D t - (a t * d₁ t + (1 - a t) * d₂ t) + (a t * q₁ t + (1 - a t) * q₂ t)
        = a t * (D t - d₁ t + q₁ t) + (1 - a t) * (D t - d₂ t + q₂ t) := by ring
      _ ≤ a t * pStar + (1 - a t) * pStar :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (ha₀ t))
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (ha₁ t)))
      _ = pStar := by ring
  · exact add_nonneg (mul_nonneg (ha₀ t) (hd₁ t).1)
      (mul_nonneg (sub_nonneg.mpr (ha₁ t)) (hd₂ t).1)
  · calc a t * d₁ t + (1 - a t) * d₂ t
        ≤ a t * bat.maxPower + (1 - a t) * bat.maxPower :=
          add_le_add (mul_le_mul_of_nonneg_left (hd₁ t).2 (ha₀ t))
            (mul_le_mul_of_nonneg_left (hd₂ t).2 (sub_nonneg.mpr (ha₁ t)))
      _ = bat.maxPower := by ring
  · exact add_nonneg (mul_nonneg (ha₀ t) (hq₁ t).1)
      (mul_nonneg (sub_nonneg.mpr (ha₁ t)) (hq₂ t).1)
  · calc a t * q₁ t + (1 - a t) * q₂ t
        ≤ a t * bat.maxPower + (1 - a t) * bat.maxPower :=
          add_le_add (mul_le_mul_of_nonneg_left (hq₁ t).2 (ha₀ t))
            (mul_le_mul_of_nonneg_left (hq₂ t).2 (sub_nonneg.mpr (ha₁ t)))
      _ = bat.maxPower := by ring
  · rw [hsoc_eq t.succ]
    exact le_min (he₁ t).1 (he₂ t).1
  · rw [hsoc_eq t.succ]
    exact min_le_of_left_le (he₁ t).2

/-- Any schedule `(pStar, dPS, qPS)` minimizing total SoC $\sum_{t=1}^T e_{t+1}$ over the
peak-optimal face $S^*$ achieves the unique coordinate-wise minimum state-of-charge trajectory
$e^*_{t+1} \le e_{t+1}$ across all schedules `(pStar, d, q)` in $S^*$. -/
theorem socTrajectory_le_of_isMinOn_sum_soc {bat : BatteryStorage}
    {D : Fin T → ℝ} {pStar : ℝ} {dPS qPS : Fin T → ℝ}
    (hPS : IsFeasibleSchedule bat D pStar dPS qPS)
    (hmin : ∀ d q, IsFeasibleSchedule bat D pStar d q →
      (∑ t : Fin T, socTrajectory bat dPS qPS t.succ) ≤
        ∑ t : Fin T, socTrajectory bat d q t.succ)
    {d q : Fin T → ℝ} (h : IsFeasibleSchedule bat D pStar d q) (t : Fin T) :
    socTrajectory bat dPS qPS t.succ ≤ socTrajectory bat d q t.succ := by
  by_contra hlt
  push Not at hlt
  rcases exists_meet_schedule_of_same_peak hPS h with ⟨dMin, qMin, hMin_feas, hMin_soc⟩
  have hsum_lt :
      (∑ s : Fin T, socTrajectory bat dMin qMin s.succ) <
        ∑ s : Fin T, socTrajectory bat dPS qPS s.succ := by
    refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨t, Finset.mem_univ t, ?_⟩
    · rw [hMin_soc s.succ]
      exact min_le_left _ _
    · rw [hMin_soc t.succ]
      exact min_lt_of_right_lt hlt
  linarith [hmin dMin qMin hMin_feas]

end MeetSemilatticeAndAttainment

section EquivalenceProposition

variable {T : ℕ}

private def peakObjVec (T : ℕ) : ScheduleCoord T → ℝ
  | Sum.inl () => 1
  | _ => 0

private noncomputable def socSumObjVec (bat : BatteryStorage) (T : ℕ) : ScheduleCoord T → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl s) => -((T - (s : ℕ) : ℕ) : ℝ) / bat.efficiency
  | Sum.inr (Sum.inr s) => ((T - (s : ℕ) : ℕ) : ℝ) * bat.efficiency

private def arbObjVec (tar : TariffSchedule T) : ScheduleCoord T → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl t) => tar.degradationCost - tar.price t
  | Sum.inr (Sum.inr t) => tar.price t

private lemma continuous_dotProduct {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Continuous fun x : ι → ℝ ↦ dotProduct w x := by
  classical
  unfold dotProduct
  refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
  have h : (fun x : ι → ℝ ↦ ∑ i ∈ insert a s, w i * x i) =
      fun x : ι → ℝ ↦ w a * x a + ∑ i ∈ s, w i * x i := by
    ext x
    exact Finset.sum_insert ha
  rw [h]
  exact (continuous_const.mul (continuous_apply a)).add ih

private lemma dotProduct_peakObjVec (x : ScheduleCoord T → ℝ) :
    dotProduct (peakObjVec T) x = unpackPeak x := by
  rw [dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_subsingleton _ ()]
  simp [peakObjVec]

private lemma dotProduct_socSumObjVec (bat : BatteryStorage) (x : ScheduleCoord T → ℝ) :
    dotProduct (socSumObjVec bat T) x =
      (∑ t : Fin T, socTrajectory bat (unpackDischarge x) (unpackCharge x) t.succ) -
        (T : ℝ) * bat.initialSoC := by
  rw [dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_subsingleton _ (), Fintype.sum_sum_type]
  simp only [socSumObjVec, zero_mul, zero_add]
  have hsum :
      (∑ t : Fin T, socTrajectory bat (unpackDischarge x) (unpackCharge x) t.succ) =
        (T : ℝ) * bat.initialSoC +
          ∑ s : Fin T,
            (-((T - (s : ℕ) : ℕ) : ℝ) / bat.efficiency * x (Sum.inr (Sum.inl s)) +
              ((T - (s : ℕ) : ℕ) : ℝ) * bat.efficiency * x (Sum.inr (Sum.inr s))) := by
    simp_rw [socTrajectory_eq_initialSoC_add_sum]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hrewrite :
        (∑ t : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < (t.succ : ℕ)),
          (-unpackDischarge x s / bat.efficiency + bat.efficiency * unpackCharge x s)) =
        ∑ t : Fin T, ∑ s : Fin T,
          if (s : ℕ) < (t.succ : ℕ) then
            (-unpackDischarge x s / bat.efficiency + bat.efficiency * unpackCharge x s)
          else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcard :
        ((Finset.univ.filter fun t : Fin T ↦ (s : ℕ) < (t.succ : ℕ)).card : ℝ) =
          ((T - (s : ℕ) : ℕ) : ℝ) := by
      congr 1
      have heq :
          (Finset.univ.filter fun t : Fin T ↦ (s : ℕ) < (t.succ : ℕ)) =
            Finset.univ.filter fun t : Fin T ↦ (s : ℕ) ≤ (t : ℕ) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        omega
      rw [heq]
      have hbij :
          (Finset.univ.filter fun t : Fin T ↦ (s : ℕ) ≤ (t : ℕ)).card =
            (Finset.Ico (s : ℕ) T).card := by
        refine Finset.card_bij (fun t _ ↦ (t : ℕ)) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp [ht, t.2]
        · intro t₁ _ t₂ _ h
          exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_Ico] at hm
          refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm.1
      rw [hbij, Nat.card_Ico]
    rw [← Finset.sum_filter]
    have hconst :
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ (s : ℕ) < (t.succ : ℕ)),
          (-unpackDischarge x s / bat.efficiency + bat.efficiency * unpackCharge x s)) =
          ((Finset.univ.filter fun t : Fin T ↦ (s : ℕ) < (t.succ : ℕ)).card : ℝ) *
            (-unpackDischarge x s / bat.efficiency + bat.efficiency * unpackCharge x s) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hcard]
    simp only [unpackDischarge_apply, unpackCharge_apply]
    ring
  rw [← Finset.sum_add_distrib]
  linarith

private lemma dotProduct_arbObjVec (tar : TariffSchedule T) (x : ScheduleCoord T → ℝ) :
    dotProduct (arbObjVec tar) x = arbStage2Obj tar (unpackDischarge x) (unpackCharge x) := by
  rw [dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_subsingleton _ (), Fintype.sum_sum_type, arbStage2Obj_def]
  simp only [arbObjVec, zero_mul, zero_add, unpackDischarge_apply, unpackCharge_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma packSchedule_mem_feasibleSchedulePolyhedron_iff (bat : BatteryStorage)
    (D : Fin T → ℝ) (p : ℝ) (d q : Fin T → ℝ) :
    packSchedule p d q ∈
        (feasibleScheduleMatrix bat).halfspacePolyhedron (feasibleScheduleRhs bat D) ↔
      IsFeasibleSchedule bat D p d q := by
  rw [mem_feasibleSchedulePolyhedron_iff]
  simp only [unpackPeak_packSchedule, unpackDischarge_packSchedule, unpackCharge_packSchedule]

private lemma isClosed_unpackPeak_le (pMax : ℝ) :
    IsClosed { x : ScheduleCoord T → ℝ | unpackPeak x ≤ pMax } := by
  have heq :
      { x : ScheduleCoord T → ℝ | unpackPeak x ≤ pMax } =
        { x : ScheduleCoord T → ℝ | x (Sum.inl ()) ≤ pMax } := by
    ext x
    simp only [Set.mem_ofPred_eq, unpackPeak_apply]
  rw [heq]
  exact isClosed_le (continuous_apply (Sum.inl ())) continuous_const

private lemma isCompact_feasibleSlice [NeZero T] (bat : BatteryStorage) (D : Fin T → ℝ) (pMax : ℝ) :
    IsCompact { x : ScheduleCoord T → ℝ |
      x ∈ (feasibleScheduleMatrix bat).halfspacePolyhedron (feasibleScheduleRhs bat D) ∧
        unpackPeak x ≤ pMax } := by
  have hclosed :
      IsClosed { x : ScheduleCoord T → ℝ |
        x ∈ (feasibleScheduleMatrix bat).halfspacePolyhedron (feasibleScheduleRhs bat D) ∧
          unpackPeak x ≤ pMax } :=
    IsClosed.inter
      (Matrix.isClosed_halfspacePolyhedron (feasibleScheduleMatrix bat) (feasibleScheduleRhs bat D))
      (isClosed_unpackPeak_le pMax)
  let t₀ : Fin T := ⟨0, NeZero.pos T⟩
  let B : ℝ := max (|pMax| + 1) (max (|D t₀| + |bat.maxPower| + 1) (|bat.maxPower| + 1))
  have hsub :
      { x : ScheduleCoord T → ℝ |
        x ∈ (feasibleScheduleMatrix bat).halfspacePolyhedron (feasibleScheduleRhs bat D) ∧
          unpackPeak x ≤ pMax } ⊆
      Metric.closedBall (0 : ScheduleCoord T → ℝ) B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    have hfeas := (mem_feasibleSchedulePolyhedron_iff bat D x).mp hx.1
    have hpMax : x (Sum.inl ()) ≤ pMax := by
      simpa only [unpackPeak_apply] using hx.2
    rw [isFeasibleSchedule_iff] at hfeas
    rcases hfeas with ⟨hp, hd, hq, _⟩
    simp only [unpackPeak_apply, unpackDischarge_apply, unpackCharge_apply] at hp hd hq
    intro j
    rcases j with ⟨⟩ | t | t
    · have hp_lo : D t₀ - x (Sum.inr (Sum.inl t₀)) + x (Sum.inr (Sum.inr t₀)) ≤ x (Sum.inl ()) :=
        hp t₀
      have hd₀ := hd t₀
      have hq₀ := hq t₀
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h1 : -|D t₀| ≤ D t₀ := neg_abs_le _
        have h2 : -|bat.maxPower| ≤ -x (Sum.inr (Sum.inl t₀)) := by
          linarith [le_abs_self bat.maxPower]
        have h3 : -B ≤ -(|D t₀| + |bat.maxPower| + 1) := by
          have : |D t₀| + |bat.maxPower| + 1 ≤ B :=
            (le_max_left _ _).trans (le_max_right _ _)
          linarith
        linarith [hq₀.1]
      · have h1 : pMax ≤ |pMax| := le_abs_self _
        have h2 : |pMax| + 1 ≤ B := le_max_left _ _
        linarith
    · have hdt := hd t
      rw [Real.norm_eq_abs, abs_le]
      have hB : |bat.maxPower| + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      have hP : bat.maxPower ≤ |bat.maxPower| := le_abs_self _
      constructor <;> linarith [hdt.1, hdt.2]
    · have hqt := hq t
      rw [Real.norm_eq_abs, abs_le]
      have hB : |bat.maxPower| + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      have hP : bat.maxPower ≤ |bat.maxPower| := le_abs_self _
      constructor <;> linarith [hqt.1, hqt.2]
  exact (isCompact_closedBall (0 : ScheduleCoord T → ℝ) B).of_isClosed_subset hclosed hsub

/-- **Proposition 1 (`\label{Equivalence_Prop}`, `PS.tex:204–206`).** For any battery energy
storage system and any feasible tariff instance over a nonempty horizon ($T \ge 1$),
there exist thresholds $\delta_0 > 0$ and $\kappa_0 > 0$, an optimal peak demand $p^*$, and a unique
coordinate-wise minimum Stage 1 state-of-charge reserve trajectory $e^*$ such that for every
$\delta \in (0, \delta_0)$ and every $\kappa > \kappa_0$:

1. Stage 1 (`IsPSStage1Optimal bat tar.demand δ`) admits an optimal schedule, and every Stage 1
   optimal schedule $(p, d, q)$ achieves $p = p^*$ and `socTrajectory bat d q = e*`.
2. Stage 2 feasibility (`IsArbStage2Feasible bat tar.demand pStar eStar d q`) coincides with
   minimizing peak demand over $S$.
3. A schedule $(p, d, q)$ is optimal for the combined problem (`IsCombinedOptimal`) with peak
   penalty $\kappa$ if and only if $p = p^*$ and $(d, q)$ is optimal for Stage 2
   (`IsArbStage2Optimal bat tar pStar eStar d q`). -/
theorem equivalence_prop [NeZero T] (bat : BatteryStorage) (tar : TariffSchedule T)
    (hfeas : ∃ p₀ d₀ q₀, IsFeasibleSchedule bat tar.demand p₀ d₀ q₀) :
    ∃ (δ₀ κ₀ pStar : ℝ) (eStar : Fin (T + 1) → ℝ),
      0 < δ₀ ∧ 0 < κ₀ ∧
      (∀ δ ∈ Set.Ioo 0 δ₀,
        (∃ p d q, IsPSStage1Optimal bat tar.demand δ p d q) ∧
        (∀ p d q, IsPSStage1Optimal bat tar.demand δ p d q →
          p = pStar ∧ socTrajectory bat d q = eStar)) ∧
      (∀ d q, IsArbStage2Feasible bat tar.demand pStar eStar d q ↔
        IsFeasibleSchedule bat tar.demand pStar d q ∧
          ∀ p' d' q', IsFeasibleSchedule bat tar.demand p' d' q' → pStar ≤ p') ∧
      (∀ κ : ℝ, κ₀ < κ → ∀ p d q,
        IsCombinedOptimal bat { tar with peakCharge := κ } p d q ↔
          p = pStar ∧ IsArbStage2Optimal bat tar pStar eStar d q) := by
  rcases hfeas with ⟨p₀, d₀, q₀, hfeas₀⟩
  let P := (feasibleScheduleMatrix bat).halfspacePolyhedron (feasibleScheduleRhs bat tar.demand)
  let S₀ := { x : ScheduleCoord T → ℝ | x ∈ P ∧ unpackPeak x ≤ p₀ }
  have hx₀ : packSchedule p₀ d₀ q₀ ∈ S₀ :=
    ⟨(packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand p₀ d₀ q₀).mpr hfeas₀,
      by simp only [unpackPeak_packSchedule, le_rfl]⟩
  have hcomp₀ : IsCompact S₀ := isCompact_feasibleSlice bat tar.demand p₀
  have hcont_peak : ContinuousOn (fun x : ScheduleCoord T → ℝ ↦ dotProduct (peakObjVec T) x) S₀ :=
    (continuous_dotProduct (peakObjVec T)).continuousOn
  rcases hcomp₀.exists_isMinOn ⟨packSchedule p₀ d₀ q₀, hx₀⟩ hcont_peak with ⟨x₁, hx₁S₀, hx₁_min⟩
  let pStar : ℝ := unpackPeak x₁
  have hpStar_le_p₀ : pStar ≤ p₀ := hx₁S₀.2
  have hpStar_min : ∀ x ∈ P, dotProduct (peakObjVec T) x₁ ≤ dotProduct (peakObjVec T) x := by
    intro x hxP
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec]
    by_cases hle : unpackPeak x ≤ p₀
    · have h := hx₁_min ⟨hxP, hle⟩
      dsimp only [Set.mem_ofPred_eq] at h
      rw [dotProduct_peakObjVec, dotProduct_peakObjVec] at h
      exact h
    · push Not at hle
      exact hpStar_le_p₀.trans hle.le
  let SStar := { x : ScheduleCoord T → ℝ | x ∈ P ∧ unpackPeak x ≤ pStar }
  have hSStar_sub : SStar ⊆ S₀ := fun x hx ↦ ⟨hx.1, hx.2.trans hpStar_le_p₀⟩
  have hSStar_closed : IsClosed SStar :=
    IsClosed.inter
      (Matrix.isClosed_halfspacePolyhedron
        (feasibleScheduleMatrix bat) (feasibleScheduleRhs bat tar.demand))
      (isClosed_unpackPeak_le pStar)
  have hcompStar : IsCompact SStar := hcomp₀.of_isClosed_subset hSStar_closed hSStar_sub
  have hx₁SStar : x₁ ∈ SStar := ⟨hx₁S₀.1, le_rfl⟩
  have hpStar_eq : ∀ x ∈ SStar, unpackPeak x = pStar := by
    intro x hx
    have h1 := hpStar_min x hx.1
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec] at h1
    exact le_antisymm hx.2 h1
  have hcont_soc :
      ContinuousOn (fun x : ScheduleCoord T → ℝ ↦ dotProduct (socSumObjVec bat T) x) SStar :=
    (continuous_dotProduct (socSumObjVec bat T)).continuousOn
  rcases hcompStar.exists_isMinOn ⟨x₁, hx₁SStar⟩ hcont_soc with ⟨xPS, hxPSSStar, hxPS_min⟩
  let eStar : Fin (T + 1) → ℝ := socTrajectory bat (unpackDischarge xPS) (unpackCharge xPS)
  have hpPS : unpackPeak xPS = pStar := hpStar_eq xPS hxPSSStar
  have hPS_feas :
      IsFeasibleSchedule bat tar.demand pStar (unpackDischarge xPS) (unpackCharge xPS) := by
    rw [← hpPS]
    exact (mem_feasibleSchedulePolyhedron_iff bat tar.demand xPS).mp hxPSSStar.1
  have hPS_sum_min : ∀ d q, IsFeasibleSchedule bat tar.demand pStar d q →
      (∑ t : Fin T, socTrajectory bat (unpackDischarge xPS) (unpackCharge xPS) t.succ) ≤
        ∑ t : Fin T, socTrajectory bat d q t.succ := by
    intro d q hfeas_dq
    let x := packSchedule pStar d q
    have hxSStar : x ∈ SStar :=
      ⟨(packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand pStar d q).mpr hfeas_dq,
        by simp only [x, unpackPeak_packSchedule, le_rfl]⟩
    have hdot := hxPS_min hxSStar
    dsimp only [Set.mem_ofPred_eq] at hdot
    rw [dotProduct_socSumObjVec, dotProduct_socSumObjVec] at hdot
    simp only [x, unpackDischarge_packSchedule, unpackCharge_packSchedule] at hdot
    linarith
  have heStar_le : ∀ d q, IsFeasibleSchedule bat tar.demand pStar d q →
      ∀ t : Fin T, eStar t.succ ≤ socTrajectory bat d q t.succ :=
    fun d q hfeas_dq t ↦ socTrajectory_le_of_isMinOn_sum_soc hPS_feas hPS_sum_min hfeas_dq t
  have hcont_arb :
      ContinuousOn (fun x : ScheduleCoord T → ℝ ↦ dotProduct (arbObjVec tar) x) SStar :=
    (continuous_dotProduct (arbObjVec tar)).continuousOn
  rcases hcompStar.exists_isMinOn ⟨x₁, hx₁SStar⟩ hcont_arb with ⟨xArb, hxArbSStar, hxArb_min⟩
  have hpArb : unpackPeak xArb = pStar := hpStar_eq xArb hxArbSStar
  have hArb_feas :
      IsFeasibleSchedule bat tar.demand pStar (unpackDischarge xArb) (unpackCharge xArb) := by
    rw [← hpArb]
    exact (mem_feasibleSchedulePolyhedron_iff bat tar.demand xArb).mp hxArbSStar.1
  have hc1_PS : ∀ x ∈ P, dotProduct (peakObjVec T) xPS ≤ dotProduct (peakObjVec T) x := by
    intro x hxP
    have h1 := hpStar_min x hxP
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec] at h1 ⊢
    linarith [hpPS]
  have hc2_PS : ∀ x ∈ P,
      dotProduct (peakObjVec T) x ≤ dotProduct (peakObjVec T) xPS →
        dotProduct (socSumObjVec bat T) xPS ≤ dotProduct (socSumObjVec bat T) x := by
    intro x hxP hle
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec, hpPS] at hle
    have h := hxPS_min ⟨hxP, hle⟩
    dsimp only [Set.mem_ofPred_eq] at h
    exact h
  rcases exists_threshold_forall_gt_isMinOn_add_smul_iff
      (feasibleScheduleMatrix bat) (feasibleScheduleRhs bat tar.demand)
      (peakObjVec T) (socSumObjVec bat T) xPS hxPSSStar.1 hc1_PS hc2_PS with
    ⟨μPS, hμPS_nonneg, hPS_pen⟩
  have hc1_Arb : ∀ x ∈ P, dotProduct (peakObjVec T) xArb ≤ dotProduct (peakObjVec T) x := by
    intro x hxP
    have h1 := hpStar_min x hxP
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec] at h1 ⊢
    linarith [hpArb]
  have hc2_Arb : ∀ x ∈ P,
      dotProduct (peakObjVec T) x ≤ dotProduct (peakObjVec T) xArb →
        dotProduct (arbObjVec tar) xArb ≤ dotProduct (arbObjVec tar) x := by
    intro x hxP hle
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec, hpArb] at hle
    have h := hxArb_min ⟨hxP, hle⟩
    dsimp only [Set.mem_ofPred_eq] at h
    exact h
  rcases exists_threshold_forall_gt_isMinOn_add_smul_iff
      (feasibleScheduleMatrix bat) (feasibleScheduleRhs bat tar.demand)
      (peakObjVec T) (arbObjVec tar) xArb hxArbSStar.1 hc1_Arb hc2_Arb with
    ⟨μArb, hμArb_nonneg, hArb_pen⟩
  let δ₀ : ℝ := 1 / (μPS + 1)
  let κ₀ : ℝ := μArb + 1
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hκ₀_pos : 0 < κ₀ := by positivity
  have hStage2_iff : ∀ d q, IsArbStage2Feasible bat tar.demand pStar eStar d q ↔
      IsFeasibleSchedule bat tar.demand pStar d q ∧
        ∀ p' d' q', IsFeasibleSchedule bat tar.demand p' d' q' → pStar ≤ p' := by
    intro d q
    rw [isArbStage2Feasible_iff]
    refine ⟨fun h ↦ ⟨h.1, fun p' d' q' h' ↦ ?_⟩, fun h ↦ ⟨h.1, heStar_le d q h.1⟩⟩
    have hp := hpStar_min (packSchedule p' d' q')
      ((packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand p' d' q').mpr h')
    rw [dotProduct_peakObjVec, dotProduct_peakObjVec, unpackPeak_packSchedule] at hp
    exact hp
  refine ⟨δ₀, κ₀, pStar, eStar, hδ₀_pos, hκ₀_pos, ?_, hStage2_iff, ?_⟩
  · intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hM_gt : μPS < δ⁻¹ := by
      have h1 : δ < (μPS + 1)⁻¹ := by simpa only [δ₀, one_div] using hδ.2
      have h2 : μPS + 1 < δ⁻¹ := by
        rw [← inv_inv (μPS + 1)]
        exact inv_strictAnti₀ hδ_pos h1
      linarith
    have hps_id : ∀ x : ScheduleCoord T → ℝ,
        psStage1Obj bat δ (unpackPeak x) (unpackDischarge x) (unpackCharge x) =
          δ * (dotProduct (socSumObjVec bat T + δ⁻¹ • peakObjVec T) x +
            (T : ℝ) * bat.initialSoC) := by
      intro x
      rw [psStage1Obj_def, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_socSumObjVec, dotProduct_peakObjVec]
      field_simp [hδ_pos.ne']
      ring
    have hStage1_iff : ∀ p d q,
        IsPSStage1Optimal bat tar.demand δ p d q ↔
          IsFeasibleSchedule bat tar.demand p d q ∧ p = pStar ∧ socTrajectory bat d q = eStar := by
      intro p d q
      let x := packSchedule p d q
      rw [isPSStage1Optimal_iff]
      constructor
      · rintro ⟨hfeas_x, hopt_x⟩
        have hxP : x ∈ P :=
          (packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand p d q).mpr hfeas_x
        have hmin_dot : ∀ y ∈ P,
            dotProduct (socSumObjVec bat T + δ⁻¹ • peakObjVec T) x ≤
              dotProduct (socSumObjVec bat T + δ⁻¹ • peakObjVec T) y := by
          intro y hyP
          have hy_feas := (mem_feasibleSchedulePolyhedron_iff bat tar.demand y).mp hyP
          have h1 := hopt_x (unpackPeak y) (unpackDischarge y) (unpackCharge y) hy_feas
          have hx_unpack :
              psStage1Obj bat δ (unpackPeak x) (unpackDischarge x) (unpackCharge x) =
                psStage1Obj bat δ p d q := by
            simp only [x, unpackPeak_packSchedule, unpackDischarge_packSchedule,
              unpackCharge_packSchedule]
          rw [← hx_unpack, hps_id x, hps_id y] at h1
          have h2 :
              dotProduct (socSumObjVec bat T + δ⁻¹ • peakObjVec T) x + (T : ℝ) * bat.initialSoC ≤
                dotProduct (socSumObjVec bat T + δ⁻¹ • peakObjVec T) y + (T : ℝ) * bat.initialSoC :=
            le_of_mul_le_mul_left h1 hδ_pos
          linarith
        rcases (hPS_pen δ⁻¹ hM_gt x hxP).mp hmin_dot with ⟨hp_le, hsoc_le⟩
        rw [dotProduct_peakObjVec, dotProduct_peakObjVec, hpPS, unpackPeak_packSchedule] at hp_le
        have hp_ge := hpStar_min x hxP
        rw [dotProduct_peakObjVec, dotProduct_peakObjVec, unpackPeak_packSchedule] at hp_ge
        have hp_eq : p = pStar := le_antisymm hp_le hp_ge
        subst hp_eq
        rw [dotProduct_socSumObjVec, dotProduct_socSumObjVec] at hsoc_le
        simp only [x, unpackDischarge_packSchedule, unpackCharge_packSchedule] at hsoc_le
        have hcoord_le : ∀ t : Fin T, eStar t.succ ≤ socTrajectory bat d q t.succ :=
          heStar_le d q hfeas_x
        have hcoord_eq : ∀ t : Fin T, socTrajectory bat d q t.succ = eStar t.succ := by
          intro t
          by_contra hne
          have hlt : eStar t.succ < socTrajectory bat d q t.succ :=
            lt_of_le_of_ne (hcoord_le t) (Ne.symm hne)
          have hsum_lt : (∑ s : Fin T, eStar s.succ) < ∑ s : Fin T, socTrajectory bat d q s.succ :=
            Finset.sum_lt_sum (fun s _ ↦ hcoord_le s) ⟨t, Finset.mem_univ t, hlt⟩
          linarith
        refine ⟨hfeas_x, rfl, ?_⟩
        ext ⟨m, hm⟩
        cases m with
        | zero =>
            change socTrajectory bat d q 0 = eStar 0
            simp [eStar]
        | succ m =>
            exact hcoord_eq ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      · rintro ⟨hfeas_x, rfl, hsoc_eq⟩
        refine ⟨hfeas_x, fun p' d' q' hfeas_y ↦ ?_⟩
        let y := packSchedule p' d' q'
        have hyP : y ∈ P :=
          (packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand p' d' q').mpr hfeas_y
        have hxP : x ∈ P :=
          (packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand pStar d q).mpr hfeas_x
        have hcond :
            dotProduct (peakObjVec T) x ≤ dotProduct (peakObjVec T) xPS ∧
              dotProduct (socSumObjVec bat T) x ≤ dotProduct (socSumObjVec bat T) xPS := by
          rw [dotProduct_peakObjVec, dotProduct_peakObjVec, dotProduct_socSumObjVec,
            dotProduct_socSumObjVec, hpPS]
          simp only [x, unpackPeak_packSchedule, unpackDischarge_packSchedule,
            unpackCharge_packSchedule, hsoc_eq]
          exact ⟨le_rfl, le_rfl⟩
        have hmin_y := (hPS_pen δ⁻¹ hM_gt x hxP).mpr hcond y hyP
        have hx_unpack :
            psStage1Obj bat δ (unpackPeak x) (unpackDischarge x) (unpackCharge x) =
              psStage1Obj bat δ pStar d q := by
          simp only [x, unpackPeak_packSchedule, unpackDischarge_packSchedule,
            unpackCharge_packSchedule]
        have hy_unpack :
            psStage1Obj bat δ (unpackPeak y) (unpackDischarge y) (unpackCharge y) =
              psStage1Obj bat δ p' d' q' := by
          simp only [y, unpackPeak_packSchedule, unpackDischarge_packSchedule,
            unpackCharge_packSchedule]
        rw [← hx_unpack, ← hy_unpack, hps_id x, hps_id y]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    refine ⟨⟨pStar, unpackDischarge xPS, unpackCharge xPS,
      (hStage1_iff pStar (unpackDischarge xPS) (unpackCharge xPS)).mpr ⟨hPS_feas, rfl, rfl⟩⟩, ?_⟩
    intro p d q hopt
    exact ((hStage1_iff p d q).mp hopt).2
  · intro κ hκ p d q
    have hκ_gt : μArb < κ := by linarith
    let x := packSchedule p d q
    have hcomb_id : ∀ y : ScheduleCoord T → ℝ,
        combinedObj { tar with peakCharge := κ }
          (unpackPeak y) (unpackDischarge y) (unpackCharge y) =
          (∑ t : Fin T, tar.price t * tar.demand t) +
            dotProduct (arbObjVec tar + κ • peakObjVec T) y := by
      intro y
      rw [combinedObj_eq_demand_add_arb_add_ps, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_arbObjVec, dotProduct_peakObjVec]
      simp only [arbStage2Obj_def]
      ring
    rw [isCombinedOptimal_iff, isArbStage2Optimal_iff]
    constructor
    · rintro ⟨hfeas_x, hopt_x⟩
      have hxP : x ∈ P :=
        (packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand p d q).mpr hfeas_x
      have hmin_dot : ∀ y ∈ P,
          dotProduct (arbObjVec tar + κ • peakObjVec T) x ≤
            dotProduct (arbObjVec tar + κ • peakObjVec T) y := by
        intro y hyP
        have hy_feas := (mem_feasibleSchedulePolyhedron_iff bat tar.demand y).mp hyP
        have h1 := hopt_x (unpackPeak y) (unpackDischarge y) (unpackCharge y) hy_feas
        have hx_unpack :
            combinedObj { tar with peakCharge := κ }
              (unpackPeak x) (unpackDischarge x) (unpackCharge x) =
              combinedObj { tar with peakCharge := κ } p d q := by
          simp only [x, unpackPeak_packSchedule, unpackDischarge_packSchedule,
            unpackCharge_packSchedule]
        rw [← hx_unpack, hcomb_id x, hcomb_id y] at h1
        linarith
      rcases (hArb_pen κ hκ_gt x hxP).mp hmin_dot with ⟨hp_le, harb_le⟩
      rw [dotProduct_peakObjVec, dotProduct_peakObjVec, hpArb, unpackPeak_packSchedule] at hp_le
      have hp_ge := hpStar_min x hxP
      rw [dotProduct_peakObjVec, dotProduct_peakObjVec, unpackPeak_packSchedule] at hp_ge
      have hp_eq : p = pStar := le_antisymm hp_le hp_ge
      subst hp_eq
      rw [dotProduct_arbObjVec, dotProduct_arbObjVec] at harb_le
      simp only [x, unpackDischarge_packSchedule, unpackCharge_packSchedule] at harb_le
      refine ⟨rfl, (isArbStage2Feasible_iff _ _ _ _ _ _).mpr ⟨hfeas_x, heStar_le d q hfeas_x⟩,
        fun d' q' hfeas2 ↦ ?_⟩
      rw [isArbStage2Feasible_iff] at hfeas2
      let y := packSchedule pStar d' q'
      have hySStar : y ∈ SStar :=
        ⟨(packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand pStar d' q').mpr hfeas2.1,
          by simp only [y, unpackPeak_packSchedule, le_rfl]⟩
      have hy_min := hxArb_min hySStar
      dsimp only [Set.mem_ofPred_eq] at hy_min
      rw [dotProduct_arbObjVec, dotProduct_arbObjVec] at hy_min
      simp only [y, unpackDischarge_packSchedule, unpackCharge_packSchedule] at hy_min
      exact harb_le.trans hy_min
    · rintro ⟨rfl, hfeas2, hopt2⟩
      rw [isArbStage2Feasible_iff] at hfeas2
      refine ⟨hfeas2.1, fun p' d' q' hfeas_y ↦ ?_⟩
      let y := packSchedule p' d' q'
      have hyP : y ∈ P :=
        (packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand p' d' q').mpr hfeas_y
      have hxP : x ∈ P :=
        (packSchedule_mem_feasibleSchedulePolyhedron_iff bat tar.demand pStar d q).mpr hfeas2.1
      have harb_le_xArb :
          arbStage2Obj tar d q ≤ arbStage2Obj tar (unpackDischarge xArb) (unpackCharge xArb) :=
        hopt2 (unpackDischarge xArb) (unpackCharge xArb)
          ((isArbStage2Feasible_iff _ _ _ _ _ _).mpr ⟨hArb_feas, heStar_le _ _ hArb_feas⟩)
      have hcond :
          dotProduct (peakObjVec T) x ≤ dotProduct (peakObjVec T) xArb ∧
            dotProduct (arbObjVec tar) x ≤ dotProduct (arbObjVec tar) xArb := by
        rw [dotProduct_peakObjVec, dotProduct_peakObjVec, dotProduct_arbObjVec,
          dotProduct_arbObjVec, hpArb]
        simp only [x, unpackPeak_packSchedule, unpackDischarge_packSchedule,
          unpackCharge_packSchedule]
        exact ⟨le_rfl, harb_le_xArb⟩
      have hmin_y := (hArb_pen κ hκ_gt x hxP).mpr hcond y hyP
      have hx_unpack :
          combinedObj { tar with peakCharge := κ }
            (unpackPeak x) (unpackDischarge x) (unpackCharge x) =
            combinedObj { tar with peakCharge := κ } pStar d q := by
        simp only [x, unpackPeak_packSchedule, unpackDischarge_packSchedule,
          unpackCharge_packSchedule]
      have hy_unpack :
          combinedObj { tar with peakCharge := κ }
            (unpackPeak y) (unpackDischarge y) (unpackCharge y) =
            combinedObj { tar with peakCharge := κ } p' d' q' := by
        simp only [y, unpackPeak_packSchedule, unpackDischarge_packSchedule,
          unpackCharge_packSchedule]
      rw [← hx_unpack, ← hy_unpack, hcomb_id x, hcomb_id y]
      linarith

/-- Concrete 2-timestep behind-the-meter battery witness ($T = 2$, $D = [0, 1]$, $e_0 = 0.5$,
$\underline{E} = 0$, $\overline{E} = 1$, $\overline{P} = 1$, $\eta = 1$, $c = 0$,
$\lambda = [1, 10]$) jointly satisfying all hypotheses of `equivalence_prop`, with optimal
peak demand $p^* = 0.25$ (matching the proved bound `1 / 4 ≤ pStar`) and a feasible $p = 0.5$
schedule achieving arbitrage cost $-9.5$. -/
theorem exists_nontrivial_equivalence_instance :
    ∃ (bat : BatteryStorage) (tar : TariffSchedule 2),
      0 < bat.efficiency ∧
      (∃ p₀ d₀ q₀, IsFeasibleSchedule bat tar.demand p₀ d₀ q₀) ∧
      (∃ d q, IsFeasibleSchedule bat tar.demand (1 / 2) d q ∧ arbStage2Obj tar d q = -19 / 2) ∧
      (∃ (δ₀ κ₀ pStar : ℝ) (eStar : Fin 3 → ℝ),
        0 < δ₀ ∧ 0 < κ₀ ∧ 1 / 4 ≤ pStar ∧
        ∀ κ : ℝ, κ₀ < κ → ∀ p d q,
          IsCombinedOptimal bat { tar with peakCharge := κ } p d q ↔
            p = pStar ∧ IsArbStage2Optimal bat tar pStar eStar d q) := by
  let bat : BatteryStorage :=
    { initialSoC := 1 / 2
      minSoC := 0
      maxSoC := 1
      maxPower := 1
      efficiency := 1 }
  let tar : TariffSchedule 2 :=
    { demand := ![0, 1]
      price := ![1, 10]
      degradationCost := 0
      peakCharge := 100 }
  obtain ⟨p₀, hp₀⟩ := exists_isFeasibleSchedule_zero bat tar.demand
    (by norm_num [bat]) (by norm_num [bat]) (by norm_num [bat])
  have hfeas : ∃ p d q, IsFeasibleSchedule bat tar.demand p d q := ⟨p₀, 0, 0, hp₀⟩
  have hhalf : IsFeasibleSchedule bat tar.demand (1 / 2) ![0, 1] ![1 / 2, 0] := by
    rw [isFeasibleSchedule_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t <;> norm_num [bat, tar]
    · fin_cases t <;> norm_num [bat]
    · fin_cases t <;> norm_num [bat]
    · fin_cases t
      · change bat.minSoC ≤ socTrajectory bat ![0, 1] ![1 / 2, 0] (0 : Fin 2).succ ∧
          socTrajectory bat ![0, 1] ![1 / 2, 0] (0 : Fin 2).succ ≤ bat.maxSoC
        have hzero : (0 : Fin 2).castSucc = 0 := rfl
        have h0 : socTrajectory bat ![0, 1] ![1 / 2, 0] (0 : Fin 2).succ = 1 := by
          rw [socTrajectory_succ, hzero, socTrajectory_zero]
          norm_num [bat]
        rw [h0]
        norm_num [bat]
      · change bat.minSoC ≤ socTrajectory bat ![0, 1] ![1 / 2, 0] (1 : Fin 2).succ ∧
          socTrajectory bat ![0, 1] ![1 / 2, 0] (1 : Fin 2).succ ≤ bat.maxSoC
        have hzero : (0 : Fin 2).castSucc = 0 := rfl
        have hstep : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
        have h1 : socTrajectory bat ![0, 1] ![1 / 2, 0] (1 : Fin 2).succ = 0 := by
          rw [socTrajectory_succ, hstep, socTrajectory_succ, hzero, socTrajectory_zero]
          norm_num [bat]
        rw [h1]
        norm_num [bat]
  obtain ⟨δ₀, κ₀, pStar, eStar, hδ₀, hκ₀, hStage1, _, hComb⟩ := equivalence_prop bat tar hfeas
  obtain ⟨pS, dS, qS, hS_opt⟩ := (hStage1 (δ₀ / 2) ⟨by linarith, by linarith⟩).1
  obtain ⟨hpS, _⟩ := (hStage1 (δ₀ / 2) ⟨by linarith, by linarith⟩).2 pS dS qS hS_opt
  have hS_feas : IsFeasibleSchedule bat tar.demand pStar dS qS :=
    hpS ▸ ((isPSStage1Optimal_iff _ _ _ _ _ _).mp hS_opt).1
  have hpStar_ge : 1 / 4 ≤ pStar := by
    rw [isFeasibleSchedule_iff] at hS_feas
    have hd0 : tar.demand 0 - dS 0 + qS 0 ≤ pStar := hS_feas.1 0
    have hd1 : tar.demand 1 - dS 1 + qS 1 ≤ pStar := hS_feas.1 1
    have hsoc2 : bat.minSoC ≤ socTrajectory bat dS qS (1 : Fin 2).succ := (hS_feas.2.2.2 1).1
    have hzero : (0 : Fin 2).castSucc = 0 := rfl
    have hstep : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    rw [socTrajectory_succ, hstep, socTrajectory_succ, hzero, socTrajectory_zero] at hsoc2
    norm_num [bat, tar] at hd0 hd1 hsoc2
    linarith
  refine ⟨bat, tar, by norm_num [bat], hfeas, ?_,
    ⟨δ₀, κ₀, pStar, eStar, hδ₀, hκ₀, hpStar_ge, hComb⟩⟩
  refine ⟨![0, 1], ![1 / 2, 0], hhalf, ?_⟩
  rw [arbStage2Obj_def, Fin.sum_univ_two]
  norm_num [tar]

end EquivalenceProposition

end Papers.arxiv_2602_16586

end

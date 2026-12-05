module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Ali Nikseresht,
   Jehum Cho, Yashar Ghiassi-Farrokhfal, "Dynamic Congestion Pricing in Distribution Networks
   via a Convex-Analytic Bilevel Reformulation", arXiv:2607.03359,
   https://arxiv.org/abs/2607.03359v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03359.SequentialConvexApprox
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF

import Mathlib.Analysis.Convex.Basic

/-!
# Distribution Network PTDF Flows, Congestion Epigraphs, and Hub Operational Polyhedron

Formalization of Section IV (`subsec:network_model`, `subsec:energy_hub_model`, `L1224-1306`) and
Appendix C (`appsubsec:network_model`, `L2208-2329`) of Baghbadorani, Nikseresht, Cho, and
Ghiassi-Farrokhfal (`arXiv:2607.03359v1`), *"Dynamic Congestion Pricing in Distribution Networks
via a Convex-Analytic Bilevel Reformulation"*:

1. **Hub variable ordering & PTDF network model** (`eq:xit_order`, `eq:net_withdrawal`,
   `eq:ptdf_flow`): `HubVarKind`, `hubVarEquiv`, `netWithdrawal`, `ptdfLineFlow`,
   `substationExchange`, and the exact bridge `susceptancePTDF_induced_matrix` to
   `ElectricalNetwork.slackReducedPTDF` and `ElectricalNetwork.assignmentMatrix`.
2. **Overload epigraphs, congestion objective, and physical metrics** (`eq:overload_epigraphs`,
   `eq:congestion_objective`, `eq:congestion_metrics`): `IsLineOverloadEpigraph`,
   `IsSubOverloadEpigraph`, `lineOverloadResidual`, `subOverloadResidual`, `congestionObj`,
   `reportedLineCongestion`, `reportedSubCongestion`, `reportedTotalCongestion`, exact epigraph
   minimization equivalence, and global convexity under monotone convex penalty $\Gamma$.
3. **Multi-period energy-hub operational polyhedron $\mathcal{X}_i$** (`eq:hub_power_balance`--
   `eq:battery_constraints`): `EnergyHub`, `IsHubOperationalFeasible`, `hubFeasibleSet`,
   explicit matrix polyhedral equivalence `hubFeasibleSet_eq_qpAffineFeasibleSet`, polyhedrality,
   closedness, convexity, flexible energy conservation `sum_flex_deviation_eq_zero`, and exact
   battery terminal energy conservation `battery_terminal_energy_balance`.

## Main declarations

- `Papers.arxiv_2607_03359.HubVarKind`, `Papers.arxiv_2607_03359.hubVarEquiv`,
  `Papers.arxiv_2607_03359.netWithdrawal`, `Papers.arxiv_2607_03359.ptdfLineFlow`,
  `Papers.arxiv_2607_03359.substationExchange`,
  `Papers.arxiv_2607_03359.susceptancePTDF_induced_matrix`.
- `Papers.arxiv_2607_03359.IsLineOverloadEpigraph`,
  `Papers.arxiv_2607_03359.IsSubOverloadEpigraph`,
  `Papers.arxiv_2607_03359.lineOverloadResidual`,
  `Papers.arxiv_2607_03359.subOverloadResidual`, `Papers.arxiv_2607_03359.congestionObj`,
  `Papers.arxiv_2607_03359.convexOn_congestionObj`.
- `Papers.arxiv_2607_03359.EnergyHub`, `Papers.arxiv_2607_03359.IsHubOperationalFeasible`,
  `Papers.arxiv_2607_03359.hubFeasibleSet`,
  `Papers.arxiv_2607_03359.isConvexPolyhedron_hubFeasibleSet`,
  `Papers.arxiv_2607_03359.sum_flex_deviation_eq_zero`,
  `Papers.arxiv_2607_03359.battery_terminal_energy_balance`.

## Source correspondence

Compiled source `arXiv_v1.tex` (`arXiv:2607.03359v1`):

- `subsec:network_model` (`eq:net_withdrawal`--`eq:congestion_metrics`): `netWithdrawal`,
  `ptdfLineFlow`, `substationExchange`, `IsLineOverloadEpigraph`, `IsSubOverloadEpigraph`,
  `congestionObj`, `reportedLineCongestion`, `reportedSubCongestion`, `reportedTotalCongestion`.
- `subsec:energy_hub_model` (`eq:xit_order`--`eq:battery_constraints`): `HubVarKind`, `EnergyHub`,
  `IsHubOperationalFeasible`, `hubFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03359

open Matrix Set
open VariationalAnalysis (qpAffineFeasibleSet IsQPAffineFeasible)
open scoped BigOperators

/-! ### 1. Hub Decision Components and PTDF Network Model
(`eq:xit_order`, `eq:net_withdrawal`, `eq:ptdf_flow`) -/

section NetworkAndPTDF

/-- The nine decision components of hub $i$ in settlement period $t$ (`eq:xit_order`):
$x_{it} = (m_{it}^{\mathrm{in}}, m_{it}^{\mathrm{out}}, u_{it}, p_{it}^{\mathrm{ch}},
p_{it}^{\mathrm{dis}}, e_{it}, a_{it}, c_{it}^{\mathrm{pv}}, g_{it})$. -/
inductive HubVarKind : Type
  | mIn
  | mOut
  | u
  | pCh
  | pDis
  | e
  | a
  | cPv
  | g
  deriving DecidableEq, Repr

/-- Canonical equivalence between `HubVarKind` and `Fin 9` matching `eq:xit_order`. -/
def hubVarEquiv : HubVarKind ≃ Fin 9 where
  toFun
    | .mIn => 0
    | .mOut => 1
    | .u => 2
    | .pCh => 3
    | .pDis => 4
    | .e => 5
    | .a => 6
    | .cPv => 7
    | .g => 8
  invFun
    | 0 => .mIn
    | 1 => .mOut
    | 2 => .u
    | 3 => .pCh
    | 4 => .pDis
    | 5 => .e
    | 6 => .a
    | 7 => .cPv
    | 8 => .g
  left_inv v := by cases v <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance : Fintype HubVarKind := Fintype.ofEquiv (Fin 9) hubVarEquiv.symm

@[simp]
theorem hubVarEquiv_card : Fintype.card HubVarKind = 9 := by
  simp [Fintype.card_congr hubVarEquiv]

@[simp]
theorem hubVarEquiv_symm_zero : hubVarEquiv.symm 0 = .mIn := rfl

@[simp]
theorem hubVarEquiv_symm_one : hubVarEquiv.symm 1 = .mOut := rfl

@[simp]
theorem hubVarEquiv_symm_two : hubVarEquiv.symm 2 = .u := rfl

@[simp]
theorem hubVarEquiv_symm_three : hubVarEquiv.symm 3 = .pCh := rfl

@[simp]
theorem hubVarEquiv_symm_four : hubVarEquiv.symm 4 = .pDis := rfl

@[simp]
theorem hubVarEquiv_symm_five : hubVarEquiv.symm 5 = .e := rfl

@[simp]
theorem hubVarEquiv_symm_six : hubVarEquiv.symm 6 = .a := rfl

@[simp]
theorem hubVarEquiv_symm_seven : hubVarEquiv.symm 7 = .cPv := rfl

@[simp]
theorem hubVarEquiv_symm_eight : hubVarEquiv.symm 8 = .g := rfl

/-- Exact expansion of a finite sum over the nine `HubVarKind` components (`eq:xit_order`). -/
theorem sum_hubVarKind (f : HubVarKind → ℝ) :
    ∑ k : HubVarKind, f k =
      f .mIn + f .mOut + f .u + f .pCh + f .pDis + f .e + f .a + f .cPv + f .g := by
  have hkind : ∑ k : HubVarKind, f k = ∑ n : Fin 9, f (hubVarEquiv.symm n) :=
    Fintype.sum_equiv hubVarEquiv _ _ fun k ↦ by simp
  rw [hkind, Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f .mIn + (f .mOut + f .u + f .pCh + f .pDis + f .e + f .a + f .cPv + f .g) = _
  ring

/-- Net grid withdrawal $w_{it} = m_{it}^{\mathrm{in}} - m_{it}^{\mathrm{out}}$ of hub $i$ in
period $t$ (`eq:net_withdrawal`). -/
def netWithdrawal {Time : Type*} (x_i : (Time × HubVarKind) → ℝ) (t : Time) : ℝ :=
  x_i (t, .mIn) - x_i (t, .mOut)

theorem netWithdrawal_def {Time : Type*} (x_i : (Time × HubVarKind) → ℝ) (t : Time) :
    netWithdrawal x_i t = x_i (t, .mIn) - x_i (t, .mOut) := rfl

/-- PTDF-modeled active-power flow on line $\ell$ in period $t$ (`eq:ptdf_flow`):
$f_{\ell t} = f_{\ell t}^{\mathrm{bg}} - \sum_{i \in \mathcal{H}} H_{\ell i} w_{it}$. -/
def ptdfLineFlow {Hubs Time Lines : Type*} [Fintype Hubs] (fBg : Lines → Time → ℝ)
    (H : Matrix Lines Hubs ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (l : Lines) (t : Time) : ℝ :=
  fBg l t - ∑ i : Hubs, H l i * netWithdrawal (x i).ofLp t

theorem ptdfLineFlow_def {Hubs Time Lines : Type*} [Fintype Hubs] (fBg : Lines → Time → ℝ)
    (H : Matrix Lines Hubs ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (l : Lines) (t : Time) :
    ptdfLineFlow fBg H x l t = fBg l t - ∑ i : Hubs, H l i * netWithdrawal (x i).ofLp t := rfl

/-- Net substation active-power exchange $S_t = S_t^{\mathrm{bg}} + \sum_{i \in \mathcal{H}}
w_{it}$ (`subsec:network_model` `L1238`). -/
def substationExchange {Hubs Time : Type*} [Fintype Hubs] (sBg : Time → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (t : Time) : ℝ :=
  sBg t + ∑ i : Hubs, netWithdrawal (x i).ofLp t

theorem substationExchange_def {Hubs Time : Type*} [Fintype Hubs] (sBg : Time → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (t : Time) :
    substationExchange sBg x t = sBg t + ∑ i : Hubs, netWithdrawal (x i).ofLp t := rfl

/-- Hub-to-line PTDF sensitivity matrix $H = \mathrm{PTDF}^{\mathrm{slack}} C \in
\mathbb{R}^{\Lines \times \Hubs}$ induced by a network graph `(fromNode, toNode)`, branch
susceptances `b`, slack bus `slack`, and hub bus assignment `loc : Hubs → V`. -/
noncomputable def susceptancePTDF_induced_matrix {V Lines Hubs : Type*} [Fintype V]
    [Fintype Lines] [DecidableEq V] [DecidableEq Lines] (fromNode toNode : Lines → V)
    (b : Lines → ℝ) (slack : V) (loc : Hubs → V) : Matrix Lines Hubs ℝ :=
  ElectricalNetwork.slackReducedPTDF fromNode toNode b slack *
    ElectricalNetwork.assignmentMatrix loc

theorem susceptancePTDF_induced_matrix_apply {V Lines Hubs : Type*} [Fintype V] [Fintype Lines]
    [DecidableEq V] [DecidableEq Lines] (fromNode toNode : Lines → V) (b : Lines → ℝ)
    (slack : V) (loc : Hubs → V) (l : Lines) (i : Hubs) :
    susceptancePTDF_induced_matrix fromNode toNode b slack loc l i =
      ElectricalNetwork.slackReducedPTDF fromNode toNode b slack l (loc i) := by
  simp only [susceptancePTDF_induced_matrix, Matrix.mul_apply,
    ElectricalNetwork.assignmentMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Exact DC-OPF consistency of `ptdfLineFlow`**: when nodal phase angles `θ t` realize the
net hub withdrawals `-assignmentMatrix loc *ᵥ w_t` at every non-slack bus `n ≠ slack`, the
subtracted PTDF contribution `-∑ i, H_{ℓ i} w_{it}` equals the physical DC branch flow
`(lineSusceptanceMatrix *ᵥ θ t) ℓ`. -/
theorem ptdfLineFlow_zero_bg_eq_lineSusceptanceMatrix_mulVec {V Lines Hubs Time : Type*}
    [Fintype V] [Fintype Lines] [Fintype Hubs] [DecidableEq V] [DecidableEq Lines]
    (fromNode toNode : Lines → V) (b : Lines → ℝ) (slack : V) (loc : Hubs → V)
    (hdet : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) slack).det)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (θ : Time → V → ℝ)
    (hbal : ∀ t (n : V), n ≠ slack →
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b *ᵥ θ t) n =
        -(ElectricalNetwork.assignmentMatrix loc *ᵥ
          fun i ↦ netWithdrawal (x i).ofLp t) n)
    (l : Lines) (t : Time) :
    ptdfLineFlow (fun _ _ ↦ 0) (susceptancePTDF_induced_matrix fromNode toNode b slack loc)
      x l t = (ElectricalNetwork.lineSusceptanceMatrix fromNode toNode b *ᵥ θ t) l := by
  rw [ptdfLineFlow_def, zero_sub]
  have hrec := congrFun
    (ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix hdet (θ t)) l
  rw [← hrec]
  conv_rhs => rw [Matrix.mulVec, dotProduct]
  have hslack_ptdf : ∀ n : V,
      ElectricalNetwork.slackReducedPTDF fromNode toNode b slack l n *
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b *ᵥ θ t) n =
        ElectricalNetwork.slackReducedPTDF fromNode toNode b slack l n *
          (-(ElectricalNetwork.assignmentMatrix loc *ᵥ
            fun i ↦ netWithdrawal (x i).ofLp t) n) := fun n ↦ by
    by_cases hn : n = slack
    · subst hn; simp [ElectricalNetwork.slackReducedPTDF_col_slack]
    · rw [hbal t n hn]
  rw [Finset.sum_congr rfl fun n _ ↦ hslack_ptdf n]
  change -∑ i : Hubs, (ElectricalNetwork.slackReducedPTDF fromNode toNode b slack *
      ElectricalNetwork.assignmentMatrix loc) l i * netWithdrawal (x i).ofLp t =
    (ElectricalNetwork.slackReducedPTDF fromNode toNode b slack *ᵥ
      (-(ElectricalNetwork.assignmentMatrix loc *ᵥ
        fun i ↦ netWithdrawal (x i).ofLp t))) l
  rw [Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec]
  rfl

end NetworkAndPTDF

/-! ### 2. Overload Epigraphs, Congestion Objective, and Physical Metrics
(`eq:overload_epigraphs`, `eq:congestion_objective`, `eq:congestion_metrics`) -/

section CongestionModel

/-- Epigraph constraints for line thermal overload `oLine ≥ max (|f| - fBar, 0)`
(`eq:line_overload`). -/
def IsLineOverloadEpigraph (f fBar oLine : ℝ) : Prop :=
  f - fBar ≤ oLine ∧ -f - fBar ≤ oLine ∧ 0 ≤ oLine

theorem isLineOverloadEpigraph_def (f fBar oLine : ℝ) :
    IsLineOverloadEpigraph f fBar oLine = (f - fBar ≤ oLine ∧ -f - fBar ≤ oLine ∧ 0 ≤ oLine) :=
  rfl

/-- Exact max characterization of `IsLineOverloadEpigraph`:
`IsLineOverloadEpigraph f fBar oLine ↔ max (|f| - fBar) 0 ≤ oLine`. -/
theorem isLineOverloadEpigraph_iff {f fBar oLine : ℝ} :
    IsLineOverloadEpigraph f fBar oLine ↔ max (|f| - fBar) 0 ≤ oLine := by
  rw [isLineOverloadEpigraph_def, max_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨sub_le_iff_le_add.2 (abs_le.2 ⟨by linarith, by linarith⟩), h3⟩
  · rintro ⟨h1, h3⟩
    obtain ⟨hlo, hhi⟩ := abs_le.1 (sub_le_iff_le_add.1 h1)
    exact ⟨by linarith, by linarith, h3⟩

/-- Epigraph constraints for substation import/export overload (`eq:sub_overload`):
`oSub ≥ S - sBarPlus`, `oSub ≥ -S - sBarMinus`, `oSub ≥ 0`. -/
def IsSubOverloadEpigraph (S sBarPlus sBarMinus oSub : ℝ) : Prop :=
  S - sBarPlus ≤ oSub ∧ -S - sBarMinus ≤ oSub ∧ 0 ≤ oSub

theorem isSubOverloadEpigraph_def (S sBarPlus sBarMinus oSub : ℝ) :
    IsSubOverloadEpigraph S sBarPlus sBarMinus oSub =
      (S - sBarPlus ≤ oSub ∧ -S - sBarMinus ≤ oSub ∧ 0 ≤ oSub) := rfl

/-- Exact max characterization of `IsSubOverloadEpigraph`. -/
theorem isSubOverloadEpigraph_iff {S sBarPlus sBarMinus oSub : ℝ} :
    IsSubOverloadEpigraph S sBarPlus sBarMinus oSub ↔
      max (S - sBarPlus) (max (-S - sBarMinus) 0) ≤ oSub := by
  simp only [isSubOverloadEpigraph_def, max_le_iff]

/-- Exact minimum line overload residual $o_{\ell t}^{\mathrm{line},*} =
\max(|f_{\ell t}| - \bar f_\ell, 0)$. -/
def lineOverloadResidual {Hubs Time Lines : Type*} [Fintype Hubs] (fBg : Lines → Time → ℝ)
    (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (l : Lines) (t : Time) : ℝ :=
  max (|ptdfLineFlow fBg H x l t| - fBar l) 0

theorem lineOverloadResidual_def {Hubs Time Lines : Type*} [Fintype Hubs]
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (l : Lines) (t : Time) :
    lineOverloadResidual fBg H fBar x l t = max (|ptdfLineFlow fBg H x l t| - fBar l) 0 := rfl

/-- Nonnegativity of `lineOverloadResidual`. -/
theorem lineOverloadResidual_nonneg {Hubs Time Lines : Type*} [Fintype Hubs]
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (l : Lines) (t : Time) :
    0 ≤ lineOverloadResidual fBg H fBar x l t := le_max_right _ _

/-- `lineOverloadResidual` satisfies the line overload epigraph constraints `eq:line_overload`. -/
theorem isLineOverloadEpigraph_residual {Hubs Time Lines : Type*} [Fintype Hubs]
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) (l : Lines) (t : Time) :
    IsLineOverloadEpigraph (ptdfLineFlow fBg H x l t) (fBar l)
      (lineOverloadResidual fBg H fBar x l t) :=
  isLineOverloadEpigraph_iff.2 le_rfl

/-- Exact minimum substation overload residual
$o_t^{\mathrm{sub},*} = \max(S_t - \bar S^+, -S_t - \bar S^-, 0)$. -/
def subOverloadResidual {Hubs Time : Type*} [Fintype Hubs] (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (t : Time) : ℝ :=
  max (substationExchange sBg x t - sBarPlus)
    (max (-substationExchange sBg x t - sBarMinus) 0)

theorem subOverloadResidual_def {Hubs Time : Type*} [Fintype Hubs] (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (t : Time) :
    subOverloadResidual sBg sBarPlus sBarMinus x t =
      max (substationExchange sBg x t - sBarPlus)
        (max (-substationExchange sBg x t - sBarMinus) 0) := rfl

/-- Nonnegativity of `subOverloadResidual`. -/
theorem subOverloadResidual_nonneg {Hubs Time : Type*} [Fintype Hubs] (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (t : Time) : 0 ≤ subOverloadResidual sBg sBarPlus sBarMinus x t :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- `subOverloadResidual` satisfies the substation overload epigraph constraints `eq:sub_overload`.
-/
theorem isSubOverloadEpigraph_residual {Hubs Time : Type*} [Fintype Hubs] (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (t : Time) :
    IsSubOverloadEpigraph (substationExchange sBg x t) sBarPlus sBarMinus
      (subOverloadResidual sBg sBarPlus sBarMinus x t) :=
  isSubOverloadEpigraph_iff.2 le_rfl

/-- DSO congestion objective $J^{\mathrm{cong}}(x) = \alpha^{\mathrm{line}} \sum_{\ell, t}
\Gamma(o_{\ell t}^{\mathrm{line},*}) + \alpha^{\mathrm{sub}} \sum_t \Gamma(o_t^{\mathrm{sub},*})$
(`eq:congestion_objective`). -/
def congestionObj {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time] [Fintype Lines]
    (Gamma : ℝ → ℝ) (αLine αSub : ℝ) (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ)
    (fBar : Lines → ℝ) (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) : ℝ :=
  αLine * ∑ l : Lines, ∑ t : Time, Gamma (lineOverloadResidual fBg H fBar x l t) +
    αSub * ∑ t : Time, Gamma (subOverloadResidual sBg sBarPlus sBarMinus x t)

theorem congestionObj_def {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time] [Fintype Lines]
    (Gamma : ℝ → ℝ) (αLine αSub : ℝ) (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ)
    (fBar : Lines → ℝ) (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus x =
      αLine * ∑ l : Lines, ∑ t : Time, Gamma (lineOverloadResidual fBg H fBar x l t) +
        αSub * ∑ t : Time, Gamma (subOverloadResidual sBg sBarPlus sBarMinus x t) := rfl

/-- Exact epigraph minimization equivalence for `congestionObj`: every epigraph-feasible pair
`(oLine, oSub)` satisfies `congestionObj ≤ αLine ∑ Γ(oLine) + αSub ∑ Γ(oSub)`, and equality is
attained at the canonical residuals `(lineOverloadResidual, subOverloadResidual)`. -/
theorem congestionObj_le_epigraph {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] {Gamma : ℝ → ℝ} (hMono : Monotone Gamma) {αLine αSub : ℝ}
    (hαL : 0 ≤ αLine) (hαS : 0 ≤ αSub) (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ)
    (fBar : Lines → ℝ) (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (oLine : Lines → Time → ℝ) (oSub : Time → ℝ)
    (hoL : ∀ l t, IsLineOverloadEpigraph (ptdfLineFlow fBg H x l t) (fBar l) (oLine l t))
    (hoS : ∀ t, IsSubOverloadEpigraph (substationExchange sBg x t) sBarPlus sBarMinus (oSub t)) :
    congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus x ≤
      αLine * ∑ l : Lines, ∑ t : Time, Gamma (oLine l t) +
        αSub * ∑ t : Time, Gamma (oSub t) := by
  rw [congestionObj_def]
  refine add_le_add
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun t _ ↦
        hMono (isLineOverloadEpigraph_iff.1 (hoL l t))) hαL)
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ ↦
        hMono (isSubOverloadEpigraph_iff.1 (hoS t))) hαS)

/-- Physical line congestion metric $C^{\mathrm{line}} = \sum_{\ell, t} o_{\ell t}^{\mathrm{line}}$
(`eq:congestion_metrics`). -/
def reportedLineCongestion {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time] [Fintype Lines]
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) : ℝ :=
  ∑ l : Lines, ∑ t : Time, lineOverloadResidual fBg H fBar x l t

theorem reportedLineCongestion_def {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    reportedLineCongestion fBg H fBar x =
      ∑ l : Lines, ∑ t : Time, lineOverloadResidual fBg H fBar x l t := rfl

/-- Physical substation congestion metric $C^{\mathrm{sub}} = \sum_t o_t^{\mathrm{sub}}$
(`eq:congestion_metrics`). -/
def reportedSubCongestion {Hubs Time : Type*} [Fintype Hubs] [Fintype Time] (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) : ℝ :=
  ∑ t : Time, subOverloadResidual sBg sBarPlus sBarMinus x t

theorem reportedSubCongestion_def {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    reportedSubCongestion sBg sBarPlus sBarMinus x =
      ∑ t : Time, subOverloadResidual sBg sBarPlus sBarMinus x t := rfl

/-- Total reported physical congestion $C^{\mathrm{total}} = C^{\mathrm{line}} + C^{\mathrm{sub}}$
(`eq:congestion_metrics`). -/
def reportedTotalCongestion {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) : ℝ :=
  reportedLineCongestion fBg H fBar x + reportedSubCongestion sBg sBarPlus sBarMinus x

theorem reportedTotalCongestion_def {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    reportedTotalCongestion fBg H fBar sBg sBarPlus sBarMinus x =
      reportedLineCongestion fBg H fBar x + reportedSubCongestion sBg sBarPlus sBarMinus x := rfl

/-- Nonnegativity of `reportedLineCongestion`. -/
theorem reportedLineCongestion_nonneg {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    0 ≤ reportedLineCongestion fBg H fBar x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ lineOverloadResidual_nonneg _ _ _ _ _ _

/-- Nonnegativity of `reportedSubCongestion`. -/
theorem reportedSubCongestion_nonneg {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    0 ≤ reportedSubCongestion sBg sBarPlus sBarMinus x :=
  Finset.sum_nonneg fun _ _ ↦ subOverloadResidual_nonneg _ _ _ _ _

/-- Nonnegativity of `reportedTotalCongestion`. -/
theorem reportedTotalCongestion_nonneg {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) :
    0 ≤ reportedTotalCongestion fBg H fBar sBg sBarPlus sBarMinus x :=
  add_nonneg (reportedLineCongestion_nonneg _ _ _ _) (reportedSubCongestion_nonneg _ _ _ _)

private lemma convexOn_finset_sum_app {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] (s : Finset ι)
    {D : Set E} (hD : Convex ℝ D) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hD
  | @insert i s hi ih =>
    have hsum := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert hsum using 1
    ext z
    simp [Finset.sum_insert hi]

private lemma ptdfLineFlow_affine {Hubs Time Lines : Type*} [Fintype Hubs]
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (l : Lines) (t : Time)
    (x₁ x₂ : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) {a b : ℝ} (hab : a + b = 1) :
    ptdfLineFlow fBg H (a • x₁ + b • x₂) l t =
      a * ptdfLineFlow fBg H x₁ l t + b * ptdfLineFlow fBg H x₂ l t := by
  rw [ptdfLineFlow_def, ptdfLineFlow_def, ptdfLineFlow_def]
  have hpt : ∀ i : Hubs, netWithdrawal ((a • x₁ + b • x₂) i).ofLp t =
      a * netWithdrawal (x₁ i).ofLp t + b * netWithdrawal (x₂ i).ofLp t := fun i ↦ by
    have h1 : ((a • x₁ + b • x₂) i).ofLp (t, .mIn) =
        a * (x₁ i).ofLp (t, .mIn) + b * (x₂ i).ofLp (t, .mIn) := rfl
    have h2 : ((a • x₁ + b • x₂) i).ofLp (t, .mOut) =
        a * (x₁ i).ofLp (t, .mOut) + b * (x₂ i).ofLp (t, .mOut) := rfl
    simp only [netWithdrawal_def, h1, h2]
    ring
  have hsum : ∑ i : Hubs, H l i * netWithdrawal ((a • x₁ + b • x₂) i).ofLp t =
      a * ∑ i : Hubs, H l i * netWithdrawal (x₁ i).ofLp t +
        b * ∑ i : Hubs, H l i * netWithdrawal (x₂ i).ofLp t := by
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_) <;> ring
  rw [hsum]
  have hconst : fBg l t = a * fBg l t + b * fBg l t := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma substationExchange_affine {Hubs Time : Type*} [Fintype Hubs]
    (sBg : Time → ℝ) (t : Time)
    (x₁ x₂ : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) {a b : ℝ} (hab : a + b = 1) :
    substationExchange sBg (a • x₁ + b • x₂) t =
      a * substationExchange sBg x₁ t + b * substationExchange sBg x₂ t := by
  rw [substationExchange_def, substationExchange_def, substationExchange_def]
  have hpt : ∀ i : Hubs, netWithdrawal ((a • x₁ + b • x₂) i).ofLp t =
      a * netWithdrawal (x₁ i).ofLp t + b * netWithdrawal (x₂ i).ofLp t := fun i ↦ by
    have h1 : ((a • x₁ + b • x₂) i).ofLp (t, .mIn) =
        a * (x₁ i).ofLp (t, .mIn) + b * (x₂ i).ofLp (t, .mIn) := rfl
    have h2 : ((a • x₁ + b • x₂) i).ofLp (t, .mOut) =
        a * (x₁ i).ofLp (t, .mOut) + b * (x₂ i).ofLp (t, .mOut) := rfl
    simp only [netWithdrawal_def, h1, h2]
    ring
  have hsum : ∑ i : Hubs, netWithdrawal ((a • x₁ + b • x₂) i).ofLp t =
      a * ∑ i : Hubs, netWithdrawal (x₁ i).ofLp t +
        b * ∑ i : Hubs, netWithdrawal (x₂ i).ofLp t := by
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  have hconst : sBg t = a * sBg t + b * sBg t := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Global convexity of `lineOverloadResidual` in `x : HubResponseSpace Hubs _`. -/
theorem convexOn_lineOverloadResidual {Hubs Time Lines : Type*} [Fintype Hubs]
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ) (l : Lines) (t : Time) :
    ConvexOn ℝ Set.univ (fun x ↦ lineOverloadResidual fBg H fBar x l t) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [lineOverloadResidual_def, lineOverloadResidual_def, lineOverloadResidual_def,
    ptdfLineFlow_affine fBg H l t x₁ x₂ hab, smul_eq_mul]
  have habs : |a * ptdfLineFlow fBg H x₁ l t + b * ptdfLineFlow fBg H x₂ l t| - fBar l ≤
      a * (|ptdfLineFlow fBg H x₁ l t| - fBar l) +
        b * (|ptdfLineFlow fBg H x₂ l t| - fBar l) := by
    have htri : |a * ptdfLineFlow fBg H x₁ l t + b * ptdfLineFlow fBg H x₂ l t| ≤
        a * |ptdfLineFlow fBg H x₁ l t| + b * |ptdfLineFlow fBg H x₂ l t| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [show a * fBar l + b * fBar l = fBar l by rw [← add_mul, hab, one_mul]]
  refine max_le (habs.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))) ?_
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- Global convexity of `subOverloadResidual` in `x : HubResponseSpace Hubs _`. -/
theorem convexOn_subOverloadResidual {Hubs Time : Type*} [Fintype Hubs]
    (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ) (t : Time) :
    ConvexOn ℝ Set.univ
      (fun x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind) ↦
        subOverloadResidual sBg sBarPlus sBarMinus x t) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [subOverloadResidual_def, subOverloadResidual_def, subOverloadResidual_def,
    substationExchange_affine sBg t x₁ x₂ hab, smul_eq_mul]
  have h1 : a * substationExchange sBg x₁ t + b * substationExchange sBg x₂ t - sBarPlus =
      a * (substationExchange sBg x₁ t - sBarPlus) +
        b * (substationExchange sBg x₂ t - sBarPlus) := by
    have hc : sBarPlus = a * sBarPlus + b * sBarPlus := by rw [← add_mul, hab, one_mul]
    linarith
  have h2 : -(a * substationExchange sBg x₁ t + b * substationExchange sBg x₂ t) - sBarMinus =
      a * (-substationExchange sBg x₁ t - sBarMinus) +
        b * (-substationExchange sBg x₂ t - sBarMinus) := by
    have hc : sBarMinus = a * sBarMinus + b * sBarMinus := by rw [← add_mul, hab, one_mul]
    linarith
  refine max_le ?_ (max_le ?_ ?_)
  · rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · rw [h2]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) ha)
      (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hb)
  · exact add_nonneg
      (mul_nonneg ha (le_trans (le_max_right _ _) (le_max_right _ _)))
      (mul_nonneg hb (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Global convexity of `congestionObj` whenever `Γ` is globally convex and `Monotone` and
`0 ≤ αLine, αSub` (`eq:congestion_objective`). -/
theorem convexOn_congestionObj {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] {Gamma : ℝ → ℝ} (hGamma_conv : ConvexOn ℝ Set.univ Gamma)
    (hGamma_mono : Monotone Gamma) {αLine αSub : ℝ} (hαL : 0 ≤ αLine) (hαS : 0 ≤ αSub)
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ) (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) :
    ConvexOn ℝ Set.univ (congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus) := by
  have hcomp_line : ∀ l : Lines, ∀ t : Time,
      ConvexOn ℝ Set.univ (fun x ↦ Gamma (lineOverloadResidual fBg H fBar x l t)) := fun l t ↦
    ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      have hres := (convexOn_lineOverloadResidual (Hubs := Hubs) fBg H fBar l t).2
        (mem_univ x₁) (mem_univ x₂) ha hb hab
      have hG := hGamma_conv.2 (mem_univ (lineOverloadResidual fBg H fBar x₁ l t))
        (mem_univ (lineOverloadResidual fBg H fBar x₂ l t)) ha hb hab
      exact (hGamma_mono hres).trans hG⟩
  have hcomp_sub : ∀ t : Time,
      ConvexOn ℝ Set.univ (fun x ↦ Gamma (subOverloadResidual sBg sBarPlus sBarMinus x t)) :=
    fun t ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      have hres := (convexOn_subOverloadResidual (Hubs := Hubs) sBg sBarPlus sBarMinus t).2
        (mem_univ x₁) (mem_univ x₂) ha hb hab
      have hG := hGamma_conv.2 (mem_univ (subOverloadResidual sBg sBarPlus sBarMinus x₁ t))
        (mem_univ (subOverloadResidual sBg sBarPlus sBarMinus x₂ t)) ha hb hab
      exact (hGamma_mono hres).trans hG⟩
  have hL : ConvexOn ℝ Set.univ (fun x ↦
      αLine * ∑ l : Lines, ∑ t : Time, Gamma (lineOverloadResidual fBg H fBar x l t)) :=
    (convexOn_finset_sum_app Finset.univ convex_univ _ fun l _ ↦
      convexOn_finset_sum_app Finset.univ convex_univ _ fun t _ ↦ hcomp_line l t).smul hαL
  have hS : ConvexOn ℝ Set.univ (fun x ↦
      αSub * ∑ t : Time, Gamma (subOverloadResidual sBg sBarPlus sBarMinus x t)) :=
    (convexOn_finset_sum_app Finset.univ convex_univ _ fun t _ ↦ hcomp_sub t).smul hαS
  exact hL.add hS

end CongestionModel

/-! ### 3. Multi-Period Hub Operational Polyhedron $\mathcal{X}_i$
(`eq:hub_power_balance`--`eq:battery_constraints`) -/

section HubPolyhedron

/-- Multi-period energy hub model specifying technical, demand, renewable, and storage
operating bounds across `Fin T` periods (`eq:hub_power_balance`--`eq:battery_constraints`). -/
@[ext]
structure EnergyHub (T : ℕ) where
  /-- Settlement-period duration $\Delta t$. -/
  dt : ℝ
  /-- Fixed non-flexible active demand $D_{it}^{\mathrm{fix}}$ in each period $t$. -/
  dFix : Fin T → ℝ
  /-- Available photovoltaic generation $\mathrm{PV}_{it}^{\mathrm{avail}}$ prior to
  curtailment. -/
  pvAvail : Fin T → ℝ
  /-- Preferred flexible-load baseline $u_{it}^0$ in each period $t$. -/
  u0 : Fin T → ℝ
  /-- Downward flexible-load adjustment fraction $\alpha_i^{\mathrm{down}}$. -/
  alphaDown : ℝ
  /-- Upward flexible-load adjustment fraction $\alpha_i^{\mathrm{up}}$. -/
  alphaUp : ℝ
  /-- Battery charging efficiency $\eta_i^{\mathrm{ch}}$. -/
  etaCh : ℝ
  /-- Battery discharging efficiency $\eta_i^{\mathrm{dis}}$. -/
  etaDis : ℝ
  /-- Initial battery state of charge entering period `0`. -/
  eInit : ℝ
  /-- Minimum allowable battery energy level $\underline{e}_i$. -/
  eMin : ℝ
  /-- Maximum allowable battery energy level $\overline{e}_i$. -/
  eMax : ℝ
  /-- Maximum battery charging power $\overline{p}_i^{\mathrm{ch}}$. -/
  pChMax : ℝ
  /-- Maximum battery discharging power $\overline{p}_i^{\mathrm{dis}}$. -/
  pDisMax : ℝ
  /-- Joint charging-plus-discharging power cap $\overline{p}_{it}^{\mathrm{bat}}$ in period $t$. -/
  pBatMax : Fin T → ℝ
  /-- Maximum grid import capacity $\overline{m}_{it}^{\mathrm{in}}$ in period $t$. -/
  mInMax : Fin T → ℝ
  /-- Maximum grid export capacity $\overline{m}_{it}^{\mathrm{out}}$ in period $t$. -/
  mOutMax : Fin T → ℝ
  /-- Maximum PV curtailment limit $\overline{c}_{it}^{\mathrm{pv}}$ in period $t$. -/
  cPvMax : Fin T → ℝ
  /-- Maximum dispatchable generation capacity $\overline{g}_{it}$ in period $t$. -/
  gMax : Fin T → ℝ

/-- Previous state of charge entering period `t : Fin T` (`eInit` when `t.val = 0`). -/
def prevSoc {T : ℕ} (eInit : ℝ) (z : (Fin T × HubVarKind) → ℝ) (t : Fin T) : ℝ :=
  if t.val = 0 then eInit else z (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩, .e)

theorem prevSoc_def {T : ℕ} (eInit : ℝ) (z : (Fin T × HubVarKind) → ℝ) (t : Fin T) :
    prevSoc eInit z t =
      if t.val = 0 then eInit
      else z (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩, .e) := rfl

@[simp]
theorem prevSoc_zero_neZero {T : ℕ} [NeZero T] (eInit : ℝ) (z : (Fin T × HubVarKind) → ℝ) :
    prevSoc eInit z 0 = eInit := by
  simp [prevSoc]

@[simp]
theorem prevSoc_succ_fin {T : ℕ} (eInit : ℝ) (z : (Fin T × HubVarKind) → ℝ)
    {k : ℕ} (hk : k + 1 < T) :
    prevSoc eInit z (Fin.mk (k + 1) hk) = z (⟨k, Nat.lt_of_succ_lt hk⟩, .e) := by
  simp [prevSoc]

@[simp]
theorem prevSoc_one_fin {T : ℕ} (eInit : ℝ) (z : (Fin (T + 2) × HubVarKind) → ℝ) :
    prevSoc eInit z 1 = z (0, .e) := by
  simp [prevSoc]

theorem prevSoc_zero {T : ℕ} (hT : 0 < T) (eInit : ℝ) (z : (Fin T × HubVarKind) → ℝ) :
    prevSoc eInit z ⟨0, hT⟩ = eInit := by
  simp [prevSoc]

theorem prevSoc_succ {T : ℕ} (eInit : ℝ) (z : (Fin T × HubVarKind) → ℝ)
    {k : ℕ} (hk : k + 1 < T) :
    prevSoc eInit z ⟨k + 1, hk⟩ = z (⟨k, Nat.lt_of_succ_lt hk⟩, .e) := by
  simp [prevSoc]

/-- Complete 9-component operational feasibility predicate `z ∈ X_i` for hub constraints
`eq:hub_power_balance`--`eq:battery_constraints`. -/
def IsHubOperationalFeasible {T : ℕ} (p : EnergyHub T) (z : (Fin T × HubVarKind) → ℝ) : Prop :=
  (∀ t : Fin T,
    z (t, .mIn) - z (t, .mOut) + z (t, .pDis) - z (t, .pCh) + z (t, .g) - z (t, .u) - z (t, .cPv) =
      p.dFix t - p.pvAvail t) ∧
  (∀ t : Fin T,
    (1 - p.alphaDown) * p.u0 t ≤ z (t, .u) ∧ z (t, .u) ≤ (1 + p.alphaUp) * p.u0 t) ∧
  (∑ t : Fin T, z (t, .u) = ∑ t : Fin T, p.u0 t) ∧
  (∀ t : Fin T, z (t, .u) - p.u0 t ≤ z (t, .a) ∧ p.u0 t - z (t, .u) ≤ z (t, .a)) ∧
  (∀ t : Fin T,
    z (t, .e) = prevSoc p.eInit z t + p.etaCh * z (t, .pCh) * p.dt -
      p.etaDis⁻¹ * z (t, .pDis) * p.dt) ∧
  (∀ t : Fin T, p.eMin ≤ z (t, .e) ∧ z (t, .e) ≤ p.eMax) ∧
  (∀ t : Fin T, 0 ≤ z (t, .pCh) ∧ z (t, .pCh) ≤ p.pChMax) ∧
  (∀ t : Fin T, 0 ≤ z (t, .pDis) ∧ z (t, .pDis) ≤ p.pDisMax) ∧
  (∀ t : Fin T, z (t, .pCh) + z (t, .pDis) ≤ p.pBatMax t) ∧
  (∀ t : Fin T, 0 ≤ z (t, .mIn) ∧ z (t, .mIn) ≤ p.mInMax t) ∧
  (∀ t : Fin T, 0 ≤ z (t, .mOut) ∧ z (t, .mOut) ≤ p.mOutMax t) ∧
  (∀ t : Fin T, 0 ≤ z (t, .cPv) ∧ z (t, .cPv) ≤ p.cPvMax t) ∧
  (∀ t : Fin T, 0 ≤ z (t, .g) ∧ z (t, .g) ≤ p.gMax t)

/-- Hub operational feasible set $\mathcal{X}_i \subseteq \mathbb{R}^{T \times 9}$ inside
`EuclideanSpace ℝ (Fin T × HubVarKind)`. -/
def hubFeasibleSet {T : ℕ} (p : EnergyHub T) : Set (EuclideanSpace ℝ (Fin T × HubVarKind)) :=
  {x | IsHubOperationalFeasible p x.ofLp}

theorem hubFeasibleSet_def {T : ℕ} (p : EnergyHub T) :
    hubFeasibleSet p = {x | IsHubOperationalFeasible p x.ofLp} := rfl

@[simp]
theorem mem_hubFeasibleSet_iff {T : ℕ} {p : EnergyHub T}
    {x : EuclideanSpace ℝ (Fin T × HubVarKind)} :
    x ∈ hubFeasibleSet p ↔ IsHubOperationalFeasible p x.ofLp := Iff.rfl

/-- Inequality row index for the explicit polyhedral representation of `hubFeasibleSet`. -/
inductive HubIneqRow (T : ℕ) : Type
  | flexLo (t : Fin T) | flexHi (t : Fin T)
  | devPos (t : Fin T) | devNeg (t : Fin T)
  | socLo (t : Fin T) | socHi (t : Fin T)
  | pChLo (t : Fin T) | pChHi (t : Fin T)
  | pDisLo (t : Fin T) | pDisHi (t : Fin T)
  | batAnti (t : Fin T)
  | mInLo (t : Fin T) | mInHi (t : Fin T)
  | mOutLo (t : Fin T) | mOutHi (t : Fin T)
  | cPvLo (t : Fin T) | cPvHi (t : Fin T)
  | gLo (t : Fin T) | gHi (t : Fin T)
  deriving DecidableEq

/-- Equality row index for `hubFeasibleSet`. -/
inductive HubEqRow (T : ℕ) : Type
  | powerBal (t : Fin T)
  | flexEnergy
  | socDyn (t : Fin T)
  deriving DecidableEq

private def hubIneqEquiv (T : ℕ) : HubIneqRow T ≃ Fin 19 × Fin T where
  toFun
    | .flexLo t => (0, t) | .flexHi t => (1, t)
    | .devPos t => (2, t) | .devNeg t => (3, t)
    | .socLo t => (4, t) | .socHi t => (5, t)
    | .pChLo t => (6, t) | .pChHi t => (7, t)
    | .pDisLo t => (8, t) | .pDisHi t => (9, t)
    | .batAnti t => (10, t)
    | .mInLo t => (11, t) | .mInHi t => (12, t)
    | .mOutLo t => (13, t) | .mOutHi t => (14, t)
    | .cPvLo t => (15, t) | .cPvHi t => (16, t)
    | .gLo t => (17, t) | .gHi t => (18, t)
  invFun p := match p.1 with
    | 0 => .flexLo p.2 | 1 => .flexHi p.2
    | 2 => .devPos p.2 | 3 => .devNeg p.2
    | 4 => .socLo p.2 | 5 => .socHi p.2
    | 6 => .pChLo p.2 | 7 => .pChHi p.2
    | 8 => .pDisLo p.2 | 9 => .pDisHi p.2
    | 10 => .batAnti p.2
    | 11 => .mInLo p.2 | 12 => .mInHi p.2
    | 13 => .mOutLo p.2 | 14 => .mOutHi p.2
    | 15 => .cPvLo p.2 | 16 => .cPvHi p.2
    | 17 => .gLo p.2 | _ => .gHi p.2
  left_inv r := by cases r <;> rfl
  right_inv p := by rcases p with ⟨k, t⟩; fin_cases k <;> rfl

private def hubEqEquiv (T : ℕ) : HubEqRow T ≃ (Fin T ⊕ Unit) ⊕ Fin T where
  toFun
    | .powerBal t => Sum.inl (Sum.inl t)
    | .flexEnergy => Sum.inl (Sum.inr ())
    | .socDyn t => Sum.inr t
  invFun
    | Sum.inl (Sum.inl t) => .powerBal t
    | Sum.inl (Sum.inr ()) => .flexEnergy
    | Sum.inr t => .socDyn t
  left_inv r := by cases r <;> rfl
  right_inv p := by rcases p with (t | _) | t <;> rfl

instance (T : ℕ) : Finite (HubIneqRow T) := Finite.of_equiv _ (hubIneqEquiv T).symm
instance (T : ℕ) : Finite (HubEqRow T) := Finite.of_equiv _ (hubEqEquiv T).symm

/-- Explicit inequality matrix $A_i$ for `hubFeasibleSet`. -/
def hubIneqMatrix (T : ℕ) : Matrix (HubIneqRow T) (Fin T × HubVarKind) ℝ :=
  Matrix.of fun r (s, k) ↦ match r with
    | .flexLo t => if s = t ∧ k = .u then -1 else 0
    | .flexHi t => if s = t ∧ k = .u then 1 else 0
    | .devPos t => if s = t then (if k = .u then 1 else if k = .a then -1 else 0) else 0
    | .devNeg t => if s = t then (if k = .u then -1 else if k = .a then -1 else 0) else 0
    | .socLo t => if s = t ∧ k = .e then -1 else 0
    | .socHi t => if s = t ∧ k = .e then 1 else 0
    | .pChLo t => if s = t ∧ k = .pCh then -1 else 0
    | .pChHi t => if s = t ∧ k = .pCh then 1 else 0
    | .pDisLo t => if s = t ∧ k = .pDis then -1 else 0
    | .pDisHi t => if s = t ∧ k = .pDis then 1 else 0
    | .batAnti t => if s = t ∧ (k = .pCh ∨ k = .pDis) then 1 else 0
    | .mInLo t => if s = t ∧ k = .mIn then -1 else 0
    | .mInHi t => if s = t ∧ k = .mIn then 1 else 0
    | .mOutLo t => if s = t ∧ k = .mOut then -1 else 0
    | .mOutHi t => if s = t ∧ k = .mOut then 1 else 0
    | .cPvLo t => if s = t ∧ k = .cPv then -1 else 0
    | .cPvHi t => if s = t ∧ k = .cPv then 1 else 0
    | .gLo t => if s = t ∧ k = .g then -1 else 0
    | .gHi t => if s = t ∧ k = .g then 1 else 0

/-- Explicit inequality right-hand side $b_i$ for `hubFeasibleSet`. -/
def hubIneqRhs {T : ℕ} (p : EnergyHub T) : HubIneqRow T → ℝ
  | .flexLo t => -((1 - p.alphaDown) * p.u0 t)
  | .flexHi t => (1 + p.alphaUp) * p.u0 t
  | .devPos t => p.u0 t
  | .devNeg t => -p.u0 t
  | .socLo _ => -p.eMin
  | .socHi _ => p.eMax
  | .pChLo _ => 0
  | .pChHi _ => p.pChMax
  | .pDisLo _ => 0
  | .pDisHi _ => p.pDisMax
  | .batAnti t => p.pBatMax t
  | .mInLo _ => 0
  | .mInHi t => p.mInMax t
  | .mOutLo _ => 0
  | .mOutHi t => p.mOutMax t
  | .cPvLo _ => 0
  | .cPvHi t => p.cPvMax t
  | .gLo _ => 0
  | .gHi t => p.gMax t

/-- Explicit equality matrix $E_i$ for `hubFeasibleSet`. -/
noncomputable def hubEqMatrix {T : ℕ} (p : EnergyHub T) :
    Matrix (HubEqRow T) (Fin T × HubVarKind) ℝ :=
  Matrix.of fun r (s, k) ↦ match r with
    | .powerBal t =>
      if s = t then
        match k with
        | .mIn => 1 | .mOut => -1 | .pDis => 1 | .pCh => -1 | .g => 1
        | .u => -1 | .cPv => -1 | .e => 0 | .a => 0
      else 0
    | .flexEnergy => if k = .u then 1 else 0
    | .socDyn t =>
      (if s = t then
        match k with
        | .e => 1 | .pCh => -p.etaCh * p.dt | .pDis => p.etaDis⁻¹ * p.dt | _ => 0
      else 0) -
      (if t.val = 0 then 0 else if s.val = t.val - 1 ∧ k = .e then 1 else 0)

/-- Explicit equality right-hand side $d_i$ for `hubFeasibleSet`. -/
def hubEqRhs {T : ℕ} (p : EnergyHub T) : HubEqRow T → ℝ
  | .powerBal t => p.dFix t - p.pvAvail t
  | .flexEnergy => ∑ t : Fin T, p.u0 t
  | .socDyn t => if t.val = 0 then p.eInit else 0

private lemma sum_hubVar_prod {T : ℕ} (f : (Fin T × HubVarKind) → ℝ) :
    ∑ sk : Fin T × HubVarKind, f sk =
      ∑ s : Fin T, (f (s, .mIn) + f (s, .mOut) + f (s, .u) + f (s, .pCh) +
        f (s, .pDis) + f (s, .e) + f (s, .a) + f (s, .cPv) + f (s, .g)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_hubVarKind]

private lemma hub_single_var_mulVec {T : ℕ} (z : (Fin T × HubVarKind) → ℝ) (t : Fin T)
    (k₀ : HubVarKind) (c : ℝ) :
    ∑ sk : Fin T × HubVarKind, (if sk.1 = t ∧ sk.2 = k₀ then c else 0) * z sk =
      c * z (t, k₀) := by
  have heq : (fun sk : Fin T × HubVarKind ↦
        (if sk.1 = t ∧ sk.2 = k₀ then c else 0) * z sk) =
      fun sk ↦ if sk = (t, k₀) then c * z sk else 0 := by
    ext ⟨s, k⟩
    by_cases hs : s = t <;> by_cases hk : k = k₀ <;> simp [hs, hk]
  rw [Finset.sum_congr rfl fun sk _ ↦ congrFun heq sk]
  simp

private lemma isHubOperationalFeasible_iff_isQPAffineFeasible {T : ℕ} (p : EnergyHub T)
    (z : (Fin T × HubVarKind) → ℝ) :
    IsHubOperationalFeasible p z ↔
      IsQPAffineFeasible (hubIneqMatrix T) (hubIneqRhs p) (hubEqMatrix p) (hubEqRhs p) z := by
  have hineq : (∀ r : HubIneqRow T, (hubIneqMatrix T *ᵥ z) r ≤ hubIneqRhs p r) ↔
      ((∀ t, (1 - p.alphaDown) * p.u0 t ≤ z (t, .u) ∧ z (t, .u) ≤ (1 + p.alphaUp) * p.u0 t) ∧
       (∀ t, z (t, .u) - p.u0 t ≤ z (t, .a) ∧ p.u0 t - z (t, .u) ≤ z (t, .a)) ∧
       (∀ t, p.eMin ≤ z (t, .e) ∧ z (t, .e) ≤ p.eMax) ∧
       (∀ t, 0 ≤ z (t, .pCh) ∧ z (t, .pCh) ≤ p.pChMax) ∧
       (∀ t, 0 ≤ z (t, .pDis) ∧ z (t, .pDis) ≤ p.pDisMax) ∧
       (∀ t, z (t, .pCh) + z (t, .pDis) ≤ p.pBatMax t) ∧
       (∀ t, 0 ≤ z (t, .mIn) ∧ z (t, .mIn) ≤ p.mInMax t) ∧
       (∀ t, 0 ≤ z (t, .mOut) ∧ z (t, .mOut) ≤ p.mOutMax t) ∧
       (∀ t, 0 ≤ z (t, .cPv) ∧ z (t, .cPv) ≤ p.cPvMax t) ∧
       (∀ t, 0 ≤ z (t, .g) ∧ z (t, .g) ≤ p.gMax t)) := by
    have hrow : ∀ r : HubIneqRow T, (hubIneqMatrix T *ᵥ z) r ≤ hubIneqRhs p r ↔
        match r with
        | .flexLo t => (1 - p.alphaDown) * p.u0 t ≤ z (t, .u)
        | .flexHi t => z (t, .u) ≤ (1 + p.alphaUp) * p.u0 t
        | .devPos t => z (t, .u) - p.u0 t ≤ z (t, .a)
        | .devNeg t => p.u0 t - z (t, .u) ≤ z (t, .a)
        | .socLo t => p.eMin ≤ z (t, .e)
        | .socHi t => z (t, .e) ≤ p.eMax
        | .pChLo t => 0 ≤ z (t, .pCh)
        | .pChHi t => z (t, .pCh) ≤ p.pChMax
        | .pDisLo t => 0 ≤ z (t, .pDis)
        | .pDisHi t => z (t, .pDis) ≤ p.pDisMax
        | .batAnti t => z (t, .pCh) + z (t, .pDis) ≤ p.pBatMax t
        | .mInLo t => 0 ≤ z (t, .mIn)
        | .mInHi t => z (t, .mIn) ≤ p.mInMax t
        | .mOutLo t => 0 ≤ z (t, .mOut)
        | .mOutHi t => z (t, .mOut) ≤ p.mOutMax t
        | .cPvLo t => 0 ≤ z (t, .cPv)
        | .cPvHi t => z (t, .cPv) ≤ p.cPvMax t
        | .gLo t => 0 ≤ z (t, .g)
        | .gHi t => z (t, .g) ≤ p.gMax t := fun r ↦ by
      cases r with
      | devPos t =>
        simp only [mulVec, dotProduct, hubIneqMatrix, Matrix.of_apply, hubIneqRhs]
        rw [sum_hubVar_prod]
        dsimp only
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceCtorEq,
          ↓reduceIte, ite_self, zero_mul, add_zero, ite_mul, one_mul, zero_add, neg_mul]
        constructor <;> intro h <;> linarith
      | devNeg t =>
        simp only [mulVec, dotProduct, hubIneqMatrix, Matrix.of_apply, hubIneqRhs]
        rw [sum_hubVar_prod]
        dsimp only
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      | batAnti t =>
        simp only [mulVec, dotProduct, hubIneqMatrix, Matrix.of_apply, hubIneqRhs]
        rw [sum_hubVar_prod]
        dsimp only
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      | _ =>
        simp only [mulVec, dotProduct, hubIneqMatrix, Matrix.of_apply, hubIneqRhs]
        rw [hub_single_var_mulVec]
        simp
    constructor
    · intro h
      refine ⟨fun t ↦ ⟨(hrow (.flexLo t)).1 (h _), (hrow (.flexHi t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.devPos t)).1 (h _), (hrow (.devNeg t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.socLo t)).1 (h _), (hrow (.socHi t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.pChLo t)).1 (h _), (hrow (.pChHi t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.pDisLo t)).1 (h _), (hrow (.pDisHi t)).1 (h _)⟩,
        fun t ↦ (hrow (.batAnti t)).1 (h _),
        fun t ↦ ⟨(hrow (.mInLo t)).1 (h _), (hrow (.mInHi t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.mOutLo t)).1 (h _), (hrow (.mOutHi t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.cPvLo t)).1 (h _), (hrow (.cPvHi t)).1 (h _)⟩,
        fun t ↦ ⟨(hrow (.gLo t)).1 (h _), (hrow (.gHi t)).1 (h _)⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ r
      rw [hrow r]
      cases r with
      | flexLo t => exact (h1 t).1
      | flexHi t => exact (h1 t).2
      | devPos t => exact (h2 t).1
      | devNeg t => exact (h2 t).2
      | socLo t => exact (h3 t).1
      | socHi t => exact (h3 t).2
      | pChLo t => exact (h4 t).1
      | pChHi t => exact (h4 t).2
      | pDisLo t => exact (h5 t).1
      | pDisHi t => exact (h5 t).2
      | batAnti t => exact h6 t
      | mInLo t => exact (h7 t).1
      | mInHi t => exact (h7 t).2
      | mOutLo t => exact (h8 t).1
      | mOutHi t => exact (h8 t).2
      | cPvLo t => exact (h9 t).1
      | cPvHi t => exact (h9 t).2
      | gLo t => exact (h10 t).1
      | gHi t => exact (h10 t).2
  have heq : hubEqMatrix p *ᵥ z = hubEqRhs p ↔
      (∀ t : Fin T,
        z (t, .mIn) - z (t, .mOut) + z (t, .pDis) - z (t, .pCh) + z (t, .g) - z (t, .u) -
          z (t, .cPv) = p.dFix t - p.pvAvail t) ∧
      (∑ t : Fin T, z (t, .u) = ∑ t : Fin T, p.u0 t) ∧
      (∀ t : Fin T,
        z (t, .e) = prevSoc p.eInit z t + p.etaCh * z (t, .pCh) * p.dt -
          p.etaDis⁻¹ * z (t, .pDis) * p.dt) := by
    have hrow : ∀ r : HubEqRow T, (hubEqMatrix p *ᵥ z) r = hubEqRhs p r ↔
        match r with
        | .powerBal t =>
          z (t, .mIn) - z (t, .mOut) + z (t, .pDis) - z (t, .pCh) + z (t, .g) - z (t, .u) -
            z (t, .cPv) = p.dFix t - p.pvAvail t
        | .flexEnergy => ∑ t : Fin T, z (t, .u) = ∑ t : Fin T, p.u0 t
        | .socDyn t =>
          z (t, .e) = prevSoc p.eInit z t + p.etaCh * z (t, .pCh) * p.dt -
            p.etaDis⁻¹ * z (t, .pDis) * p.dt := fun r ↦ by
      cases r with
      | powerBal t =>
        simp only [mulVec, dotProduct, hubEqMatrix, Matrix.of_apply, hubEqRhs]
        rw [sum_hubVar_prod]
        dsimp only
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_mul, one_mul,
          zero_mul, neg_mul, ite_self, add_zero, ↓reduceIte]
        constructor <;> intro h <;> linarith
      | flexEnergy =>
        simp only [mulVec, dotProduct, hubEqMatrix, Matrix.of_apply, hubEqRhs]
        rw [sum_hubVar_prod]
        simp
      | socDyn t =>
        simp only [mulVec, dotProduct, hubEqMatrix, Matrix.of_apply, hubEqRhs]
        rw [sum_hubVar_prod]
        dsimp only
        by_cases ht : t.val = 0
        · simp only [ht, prevSoc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_self, ↓reduceIte, sub_self, zero_mul, add_zero, neg_mul, sub_zero, ite_mul,
            zero_add]
          constructor <;> intro h <;> linarith
        · have hprev_sum : ∑ s : Fin T, (if s.val = t.val - 1 then z (s, .e) else 0) =
              z (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩, .e) := by
            have heq_idx : ∀ s : Fin T, (s.val = t.val - 1) ↔
                s = ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := fun s ↦ by
              rw [Fin.ext_iff]
            simp only [heq_idx, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp only [ht, prevSoc, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ite_self, reduceCtorEq, and_false, ↓reduceIte,
            sub_self, zero_mul, add_zero, neg_mul, sub_zero, ite_mul, one_mul, zero_add, and_true]
          rw [hprev_sum]
          constructor <;> intro h <;> linarith
    constructor
    · intro h
      exact ⟨fun t ↦ (hrow (.powerBal t)).1 (congrFun h _),
        (hrow .flexEnergy).1 (congrFun h _),
        fun t ↦ (hrow (.socDyn t)).1 (congrFun h _)⟩
    · rintro ⟨hpb, hfe, hsd⟩
      ext r
      rw [hrow r]
      cases r with
      | powerBal t => exact hpb t
      | flexEnergy => exact hfe
      | socDyn t => exact hsd t
  rw [VariationalAnalysis.isQPAffineFeasible_iff, hineq, heq]
  exact ⟨fun ⟨hpb, hf, hfe, hd, hsd, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨⟨hf, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩, hpb, hfe, hsd⟩,
    fun ⟨⟨hf, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩, hpb, hfe, hsd⟩ ↦
      ⟨hpb, hf, hfe, hd, hsd, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Exact polyhedral identity (`eq:polyhedral_Xi`): `hubFeasibleSet p` agrees with
`qpAffineFeasibleSet (hubIneqMatrix T) (hubIneqRhs p) (hubEqMatrix p) (hubEqRhs p)`. -/
theorem hubFeasibleSet_eq_qpAffineFeasibleSet {T : ℕ} (p : EnergyHub T) :
    hubFeasibleSet p =
      qpAffineFeasibleSet (hubIneqMatrix T) (hubIneqRhs p) (hubEqMatrix p) (hubEqRhs p) := by
  ext x
  exact isHubOperationalFeasible_iff_isQPAffineFeasible p x.ofLp

/-- `hubFeasibleSet p` is a convex polyhedron. -/
theorem isConvexPolyhedron_hubFeasibleSet {T : ℕ} (p : EnergyHub T) :
    TauCeti.IsConvexPolyhedron (hubFeasibleSet p) := by
  rw [hubFeasibleSet_eq_qpAffineFeasibleSet]
  exact VariationalAnalysis.isConvexPolyhedron_qpAffineFeasibleSet _ _ _ _

/-- `hubFeasibleSet p` is closed. -/
theorem isClosed_hubFeasibleSet {T : ℕ} (p : EnergyHub T) : IsClosed (hubFeasibleSet p) := by
  rw [hubFeasibleSet_eq_qpAffineFeasibleSet]
  exact VariationalAnalysis.isClosed_qpAffineFeasibleSet _ _ _ _

/-- `hubFeasibleSet p` is convex. -/
theorem convex_hubFeasibleSet {T : ℕ} (p : EnergyHub T) : Convex ℝ (hubFeasibleSet p) := by
  rw [hubFeasibleSet_eq_qpAffineFeasibleSet]
  exact VariationalAnalysis.convex_qpAffineFeasibleSet _ _ _ _

/-- **Flexible load conservation (`eq:flex_energy`)**: for every feasible hub schedule, the sum of
deviations from the baseline `u0` over the horizon is zero. -/
theorem sum_flex_deviation_eq_zero {T : ℕ} {p : EnergyHub T}
    {x : EuclideanSpace ℝ (Fin T × HubVarKind)} (hx : x ∈ hubFeasibleSet p) :
    ∑ t : Fin T, (x (t, .u) - p.u0 t) = 0 := by
  rw [Finset.sum_sub_distrib, hx.2.2.1, sub_self]

/-- **Battery terminal energy conservation (`eq:battery_dyn`)**: telescoping the storage dynamics
equation across periods `0, ..., T - 1` yields the exact terminal state-of-charge formula
expressed with discharge multiplier `p.etaDis⁻¹`. -/
theorem battery_terminal_energy_balance {T : ℕ} (hT : 0 < T) {p : EnergyHub T}
    {x : EuclideanSpace ℝ (Fin T × HubVarKind)} (hx : x ∈ hubFeasibleSet p) :
    x (⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩, .e) =
      p.eInit + p.etaCh * p.dt * ∑ t : Fin T, x (t, .pCh) -
        p.etaDis⁻¹ * p.dt * ∑ t : Fin T, x (t, .pDis) := by
  have hdyn := hx.2.2.2.2.1
  have hind : ∀ k (hk : k < T),
      x (⟨k, hk⟩, .e) =
        p.eInit + p.etaCh * p.dt * ∑ j ∈ Finset.range (k + 1),
            (if hj : j < T then x (⟨j, hj⟩, .pCh) else 0) -
          p.etaDis⁻¹ * p.dt * ∑ j ∈ Finset.range (k + 1),
            (if hj : j < T then x (⟨j, hj⟩, .pDis) else 0) := by
    intro k hk
    induction k with
    | zero =>
      have hk0 := hdyn ⟨0, hk⟩
      rw [prevSoc_zero hT] at hk0
      simp only [Nat.zero_add, Finset.sum_range_one, hk, ↓reduceDIte]
      linarith
    | succ k ih =>
      have hkp : k < T := Nat.lt_of_succ_lt hk
      have ihk := ih hkp
      have hk1 := hdyn ⟨k + 1, hk⟩
      rw [prevSoc_succ] at hk1
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1)]
      simp only [hk, ↓reduceDIte]
      linarith
  have hterm := hind (T - 1) (Nat.sub_lt hT Nat.one_pos)
  rw [Nat.sub_add_cancel hT] at hterm
  have hch : ∑ j ∈ Finset.range T, (if hj : j < T then x (⟨j, hj⟩, .pCh) else 0) =
      ∑ t : Fin T, x (t, .pCh) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < T then x (⟨j, hj⟩, .pCh) else 0) T]
    simp only [Fin.isLt, ↓reduceDIte, Fin.eta]
  have hdis : ∑ j ∈ Finset.range T, (if hj : j < T then x (⟨j, hj⟩, .pDis) else 0) =
      ∑ t : Fin T, x (t, .pDis) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < T then x (⟨j, hj⟩, .pDis) else 0) T]
    simp only [Fin.isLt, ↓reduceDIte, Fin.eta]
  rwa [hch, hdis] at hterm

end HubPolyhedron

end Papers.arxiv_2607_03359

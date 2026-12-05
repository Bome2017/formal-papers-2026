module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MinUpDown
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Market-Based AC Optimal Power Flow, DC Approximation, and Penalized Multi-Period Formulation

This module formalizes under standard Lean axioms the base market-clearing AC optimal power flow
(ACOPF) model, polar and rectangular AC power flow identities, the conservative SOCP thermal limit
reformulation, the DC linear approximation and voltage reconstruction, and the complete penalized
multi-period unit-commitment formulation of Ata Keskin, *Comparative Evaluation of SDP, SOCP, and
QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow* (`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.PowerNetwork`, `Papers.arxiv_2602_14136.MarketParticipants`,
  `Papers.arxiv_2602_14136.MarketDispatch`: canonical carriers for meshed transmission networks,
  block-bid market participants, and real/reactive dispatch and line-flow schedules (equipped with
  a real vector space structure).
- `Papers.arxiv_2602_14136.socialWelfare`, `Papers.arxiv_2602_14136.IsBinaryCommitment`,
  `Papers.arxiv_2602_14136.IsContinuousCommitment`,
  `Papers.arxiv_2602_14136.IsMarketBidFeasible`, `Papers.arxiv_2602_14136.IsNodalBalanced`,
  `Papers.arxiv_2602_14136.convex_marketContinuousBase`: social-welfare objective, linearity and
  boundedness properties, market bid/commitment/balance predicates, and convexity of the continuous
  market base region.
- `Papers.arxiv_2602_14136.polarVoltage`, `Papers.arxiv_2602_14136.complexFlow`,
  `Papers.arxiv_2602_14136.lineCurrent`, `Papers.arxiv_2602_14136.acComplexPowerFlow`,
  `Papers.arxiv_2602_14136.acComplexPowerFlow_eq_conj_mul`,
  `Papers.arxiv_2602_14136.acComplexPowerFlow_polar_re`,
  `Papers.arxiv_2602_14136.acComplexPowerFlow_polar_im`,
  `Papers.arxiv_2602_14136.acComplexPowerFlow_rect_re`,
  `Papers.arxiv_2602_14136.acComplexPowerFlow_rect_im`: complex, lifted, polar, and repaired
  rectangular AC power flow identities.
- `Papers.arxiv_2602_14136.IsACPowerFlowConsistent`,
  `Papers.arxiv_2602_14136.IsACVoltageBounded`, `Papers.arxiv_2602_14136.IsACCurrentBounded`,
  `Papers.arxiv_2602_14136.IsSOCPThermalBounded`, `Papers.arxiv_2602_14136.IsRefBusNormalized`,
  `Papers.arxiv_2602_14136.IsClassicalACOPFFeasible`,
  `Papers.arxiv_2602_14136.IsConservativeACOPFFeasible`: operational ACOPF predicates, Lorentz
  second-order cone reformulation, and conservative thermal sufficiency.
- `Papers.arxiv_2602_14136.IsLiteralDCOPFFeasible`,
  `Papers.arxiv_2602_14136.IsSignConsistentDCOPFFeasible`,
  `Papers.arxiv_2602_14136.dcReconstructVoltage`: literal and sign-repaired DCOPF models,
  convexity, voltage phasor reconstruction, and cubic Taylor linearization error bound.
- `Papers.arxiv_2602_14136.welfareScale`, `Papers.arxiv_2602_14136.alphaPImb`,
  `Papers.arxiv_2602_14136.alphaQImb`, `Papers.arxiv_2602_14136.alphaIViol`,
  `Papers.arxiv_2602_14136.penalizedObjective`, `Papers.arxiv_2602_14136.IsSoftNodalBalanced`,
  `Papers.arxiv_2602_14136.IsSoftDCThermalBounded`,
  `Papers.arxiv_2602_14136.IsSoftSOCPThermalBounded`: penalized objective and soft constraints,
  together with exact zero-violation reductions.
- `Papers.arxiv_2602_14136.IsBinaryTrajectory`,
  `Papers.arxiv_2602_14136.IsStartUpLowerBounded`,
  `Papers.arxiv_2602_14136.IsLiteralAppendixMinUptime`,
  `Papers.arxiv_2602_14136.IsRepairedMinUptime`,
  `Papers.arxiv_2602_14136.HasMinOnlineDuration`,
  `Papers.arxiv_2602_14136.hasMinOnlineDuration_iff_exists_repairedMinUptime`: literal and
  repaired multi-period minimum-uptime constraints and exact Rajan–Takriti equivalence on binary
  commitment trajectories.

## Source correspondence

- Section 3 (`Problem Formulation`, lines 72–150): `PowerNetwork`, `PowerNetwork.seriesAdmittance`,
  `PowerNetwork.IsMeshed`, `MarketParticipants`, `MarketDispatch`, `socialWelfare`,
  `IsBinaryCommitment`, `IsContinuousCommitment`, `IsMarketBidFeasible`, `IsNodalBalanced`,
  `polarVoltage`, `complexFlow`, `lineCurrent`, `acComplexPowerFlow`, `IsACPowerFlowConsistent`,
  `IsACVoltageBounded`, `IsACCurrentBounded`, `IsRefBusNormalized`, `IsClassicalACOPFFeasible`.
- Section 4.1 (`DC Approximation`, lines 153–197): `acComplexPowerFlow_polar_re`,
  `acComplexPowerFlow_polar_im`, `IsLiteralDCOPFFeasible`, `IsSignConsistentDCOPFFeasible`,
  `dcReconstructVoltage`, `acComplexPowerFlow_dc_taylor_bound`.
- Section 4.2 (`Shor's SDP Relaxation`, lines 204–242): `acComplexPowerFlow_eq_conj_mul`,
  `IsSOCPThermalBounded`, `isSOCPThermalBounded_iff_mem_secondOrderCone`,
  `IsACCurrentBounded.of_socpThermalBounded`, `IsConservativeACOPFFeasible`.
- Section 4.3 (`Shor's SDP Relaxation (Real-Valued Version)`, lines 346–355):
  `mul_conj_re`, `mul_conj_im`, `acComplexPowerFlow_rect_re`, `acComplexPowerFlow_rect_im`.
- Appendix A (`Full Formulation`, lines 952–1077): `welfareScale`, `alphaPImb`, `alphaQImb`,
  `alphaIViol`, `penalizedObjective`, `IsSoftNodalBalanced`, `IsSoftDCThermalBounded`,
  `IsSoftSOCPThermalBounded`, `IsStartUpLowerBounded`, `IsLiteralAppendixMinUptime`,
  `HasMinOnlineDuration`, `IsRepairedMinUptime`,
  `hasMinOnlineDuration_iff_exists_repairedMinUptime`.

## Formalization Notes

1. **DC active power flow sign (`\label{p_vwt_dc}`, Section 4.1, lines 181, 187)**: Under
   `|V| = 1` and `G_{vw} = 0`, the polar active power flow equation `\label{p_vwt_polar}` reduces
   exactly to `p_{vwt} = -B_{vw} \sin(\theta_{vt} - \theta_{wt})`, whose linearization at `0` is
   `-B_{vw}(\theta_{vt} - \theta_{wt})` rather than `+B_{vw}(\theta_{vt} - \theta_{wt})`. Verified
   via `meshedThreeBusLosslessNet`, `acActiveFlow_lossless_unit`, `hasDerivAt_acActiveFlow_zero`,
   and `erratum_dc_active_flow_sign`, with sharp cubic remainder bound
   `acComplexPowerFlow_dc_taylor_bound`.
2. **Imaginary voltage product sign in rectangular power flow (`\label{p_vwt_intermediate}`,
Section 4.3, lines 343, 351–354, and Section 4.5, line 607)**:
   For `V_{vt} = V^d_{vt} + j V^q_{vt}`, `\Im(V_{vt}\overline{V_{wt}}) = V^q_{vt} V^d_{wt} -
   V^d_{vt} V^q_{wt}` (negative of line 351), and expanding `(G_{vw} - j B_{vw})(|V_{vt}|^2 -
   V_{vt}\overline{V_{wt}})` gives `- B_{vw}\Im(V_{vt}\overline{V_{wt}})` in `p_{vwt}` and
   `- G_{vw}\Im(V_{vt}\overline{V_{wt}})` in `q_{vwt}` rather than `+`. Verified on a meshed
   three-bus network in `erratum_rectangular_intermediate_sign` and repaired in
   `acComplexPowerFlow_rect_re` and `acComplexPowerFlow_rect_im`.
3. **Minimum uptime window indexing (`\label{cons:min_uptime}`, Appendix A, lines 1027–1028)**:
   Summing `\phi_{si}` over `i \in [t - T^{\mathrm{up}}_s, t - 1]` only for
   `t \ge T^{\mathrm{up}}_s` omits period `t` from the window (leaving early start-ups un-enforced
   at `t < T^{\mathrm{up}}_s` and allowing immediate shut-down before `T^{\mathrm{up}}_s` steps)
   while shifting the window one step too far into the past (forcing `T^{\mathrm{up}}_s + 1` online
   periods for interior start-ups). Verified via `erratum_min_uptime_under_enforces` (`Fin 4`,
   `T^{\mathrm{up}} = 3`) and `erratum_min_uptime_over_enforces` (`Fin 5`, `T^{\mathrm{up}} = 2`),
   and repaired via the Rajan–Takriti window `IsRepairedMinUptime` in
   `hasMinOnlineDuration_iff_exists_repairedMinUptime`.
-/

@[expose] public section

namespace Papers.arxiv_2602_14136

/-! ### 1. Power Network and Market Clearing Base Model -/

/-- Transmission power network over bus set `V`, carrying an undirected simple graph of lines, a
designated reference (slack) bus `refBus`, series conductance `gLine` and susceptance `bLine`, bus
voltage magnitude bounds `vMin` and `vMax`, and line current thermal ratings `iMax`. -/
@[ext]
structure PowerNetwork (V : Type*) where
  /-- Undirected transmission graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Reference (slack) bus `r* ∈ V` with fixed unit voltage phasor. -/
  refBus : V
  /-- Series conductance `G_{vw}` of line `(v, w)`. -/
  gLine : V → V → ℝ
  /-- Series susceptance `B_{vw}` of line `(v, w)`. -/
  bLine : V → V → ℝ
  /-- Minimum allowable voltage magnitude `V̲_v` at bus `v`. -/
  vMin : V → ℝ
  /-- Maximum allowable voltage magnitude `V̅_v` at bus `v`. -/
  vMax : V → ℝ
  /-- Maximum allowable current magnitude (thermal rating) `I̅_{vw}` on line `(v, w)`. -/
  iMax : V → V → ℝ

/-- Complex series admittance `Y_{vw} = G_{vw} + j B_{vw}` of line `(v, w)` in `net`. -/
def PowerNetwork.seriesAdmittance {V : Type*} (net : PowerNetwork V) (v w : V) : ℂ :=
  ⟨net.gLine v w, net.bLine v w⟩

/-- Definitional equality for `PowerNetwork.seriesAdmittance`. -/
lemma PowerNetwork.seriesAdmittance_def {V : Type*} (net : PowerNetwork V) :
    net.seriesAdmittance = fun v w ↦ (⟨net.gLine v w, net.bLine v w⟩ : ℂ) := rfl

/-- Pointwise evaluation of `PowerNetwork.seriesAdmittance`. -/
@[simp, grind =]
lemma PowerNetwork.seriesAdmittance_apply {V : Type*} (net : PowerNetwork V) (v w : V) :
    net.seriesAdmittance v w = ⟨net.gLine v w, net.bLine v w⟩ := rfl

/-- Real part (conductance) of `PowerNetwork.seriesAdmittance`. -/
@[simp, grind =]
lemma PowerNetwork.seriesAdmittance_re {V : Type*} (net : PowerNetwork V) (v w : V) :
    (net.seriesAdmittance v w).re = net.gLine v w := rfl

/-- Imaginary part (susceptance) of `PowerNetwork.seriesAdmittance`. -/
@[simp, grind =]
lemma PowerNetwork.seriesAdmittance_im {V : Type*} (net : PowerNetwork V) (v w : V) :
    (net.seriesAdmittance v w).im = net.bLine v w := rfl

/-- A power network is *meshed* when its transmission graph is not acyclic (contains at least one
cycle, providing multiple paths between buses as opposed to radial tree networks). -/
def PowerNetwork.IsMeshed {V : Type*} (net : PowerNetwork V) : Prop :=
  ¬ net.graph.IsAcyclic

/-- Definitional characterization of `PowerNetwork.IsMeshed`. -/
lemma PowerNetwork.isMeshed_def {V : Type*} (net : PowerNetwork V) :
    net.IsMeshed ↔ ¬ net.graph.IsAcyclic := Iff.rfl

/-- Equivalence characterization of `PowerNetwork.IsMeshed`. -/
@[simp, grind =]
lemma PowerNetwork.isMeshed_iff {V : Type*} {net : PowerNetwork V} :
    net.IsMeshed ↔ ¬ net.graph.IsAcyclic := Iff.rfl

/-- Multi-period electricity market participant data over bus set `V`, buyers `B`, sellers `S`,
buyer bid blocks `LB`, seller offer blocks `LS`, and time periods `T`. -/
@[ext]
structure MarketParticipants (V B S LB LS T : Type*) where
  /-- Set of buyers located at bus `v`. -/
  buyersAt : V → Finset B
  /-- Set of sellers (generators) located at bus `v`. -/
  sellersAt : V → Finset S
  /-- Marginal valuation `v_{btl}` of buyer `b` at period `t` for bid block `l`. -/
  valuation : B → T → LB → ℝ
  /-- Maximum block power quantity `σ_{btl}` of buyer `b` at period `t` for block `l`. -/
  buyerBlockMax : B → T → LB → ℝ
  /-- Marginal offer cost `c_{stl}` of seller `s` at period `t` for offer block `l`. -/
  sellerCost : S → T → LS → ℝ
  /-- Maximum block power quantity `σ_{stl}` of seller `s` at period `t` for block `l`. -/
  sellerBlockMax : S → T → LS → ℝ
  /-- No-load operating cost `C^{\mathrm{no-load}}_{st}` of seller `s` at period `t`. -/
  noLoadCost : S → T → ℝ
  /-- Minimum active consumption bound `p̲_{bt}` of buyer `b` at period `t`. -/
  pBuyerMin : B → T → ℝ
  /-- Maximum active consumption bound `p̅_{bt}` of buyer `b` at period `t`. -/
  pBuyerMax : B → T → ℝ
  /-- Minimum reactive consumption bound `q̲_{bt}` of buyer `b` at period `t`. -/
  qBuyerMin : B → T → ℝ
  /-- Maximum reactive consumption bound `q̅_{bt}` of buyer `b` at period `t`. -/
  qBuyerMax : B → T → ℝ
  /-- Minimum active generation bound `p̲_{st}` of seller `s` at period `t` when committed. -/
  pSellerMin : S → T → ℝ
  /-- Maximum active generation bound `p̅_{st}` of seller `s` at period `t` when committed. -/
  pSellerMax : S → T → ℝ
  /-- Minimum reactive generation bound `q̲_{st}` of seller `s` at period `t` when committed. -/
  qSellerMin : S → T → ℝ
  /-- Maximum reactive generation bound `q̅_{st}` of seller `s` at period `t` when committed. -/
  qSellerMax : S → T → ℝ

/-- Market-clearing dispatch schedule collecting block allocations, total participant active and
reactive power, unit-commitment variables, and directed real and reactive line power flows. -/
@[ext]
structure MarketDispatch (V B S LB LS T : Type*) where
  /-- Allocated active power consumption `p_{btl}` for buyer `b`, period `t`, block `l`. -/
  pBuyerBlock : B → T → LB → ℝ
  /-- Allocated active power production `p_{stl}` for seller `s`, period `t`, block `l`. -/
  pSellerBlock : S → T → LS → ℝ
  /-- Total active power consumption `p_{bt}` of buyer `b` at period `t`. -/
  pBuyer : B → T → ℝ
  /-- Total reactive power consumption `q_{bt}` of buyer `b` at period `t`. -/
  qBuyer : B → T → ℝ
  /-- Total active power production `p_{st}` of seller `s` at period `t`. -/
  pSeller : S → T → ℝ
  /-- Total reactive power production `q_{st}` of seller `s` at period `t`. -/
  qSeller : S → T → ℝ
  /-- Unit commitment status `u_{st}` of seller `s` at period `t`. -/
  u : S → T → ℝ
  /-- Directed active power flow `p_{vwt}` from bus `v` to bus `w` at period `t`. -/
  pFlow : V → V → T → ℝ
  /-- Directed reactive power flow `q_{vwt}` from bus `v` to bus `w` at period `t`. -/
  qFlow : V → V → T → ℝ

section DispatchLinear

variable {V B S LB LS T : Type*}

/-- Pointwise zero market dispatch. -/
instance : Zero (MarketDispatch V B S LB LS T) := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Pointwise addition of market dispatches. -/
instance : Add (MarketDispatch V B S LB LS T) :=
  ⟨fun d₁ d₂ ↦ ⟨d₁.pBuyerBlock + d₂.pBuyerBlock, d₁.pSellerBlock + d₂.pSellerBlock,
    d₁.pBuyer + d₂.pBuyer, d₁.qBuyer + d₂.qBuyer, d₁.pSeller + d₂.pSeller,
    d₁.qSeller + d₂.qSeller, d₁.u + d₂.u, d₁.pFlow + d₂.pFlow, d₁.qFlow + d₂.qFlow⟩⟩

/-- Pointwise negation of market dispatches. -/
instance : Neg (MarketDispatch V B S LB LS T) :=
  ⟨fun d ↦ ⟨-d.pBuyerBlock, -d.pSellerBlock, -d.pBuyer, -d.qBuyer,
    -d.pSeller, -d.qSeller, -d.u, -d.pFlow, -d.qFlow⟩⟩

/-- Pointwise subtraction of market dispatches. -/
instance : Sub (MarketDispatch V B S LB LS T) :=
  ⟨fun d₁ d₂ ↦ ⟨d₁.pBuyerBlock - d₂.pBuyerBlock, d₁.pSellerBlock - d₂.pSellerBlock,
    d₁.pBuyer - d₂.pBuyer, d₁.qBuyer - d₂.qBuyer, d₁.pSeller - d₂.pSeller,
    d₁.qSeller - d₂.qSeller, d₁.u - d₂.u, d₁.pFlow - d₂.pFlow, d₁.qFlow - d₂.qFlow⟩⟩

/-- Pointwise real scalar multiplication of market dispatches. -/
instance : SMul ℝ (MarketDispatch V B S LB LS T) :=
  ⟨fun c d ↦ ⟨c • d.pBuyerBlock, c • d.pSellerBlock, c • d.pBuyer, c • d.qBuyer,
    c • d.pSeller, c • d.qSeller, c • d.u, c • d.pFlow, c • d.qFlow⟩⟩

@[simp] private lemma zero_pBuyerBlock' : (0 : MarketDispatch V B S LB LS T).pBuyerBlock = 0 := rfl
@[simp] private lemma zero_pSellerBlock' :
    (0 : MarketDispatch V B S LB LS T).pSellerBlock = 0 := rfl
@[simp] private lemma zero_pBuyer' : (0 : MarketDispatch V B S LB LS T).pBuyer = 0 := rfl
@[simp] private lemma zero_qBuyer' : (0 : MarketDispatch V B S LB LS T).qBuyer = 0 := rfl
@[simp] private lemma zero_pSeller' : (0 : MarketDispatch V B S LB LS T).pSeller = 0 := rfl
@[simp] private lemma zero_qSeller' : (0 : MarketDispatch V B S LB LS T).qSeller = 0 := rfl
@[simp] private lemma zero_u' : (0 : MarketDispatch V B S LB LS T).u = 0 := rfl
@[simp] private lemma zero_pFlow' : (0 : MarketDispatch V B S LB LS T).pFlow = 0 := rfl
@[simp] private lemma zero_qFlow' : (0 : MarketDispatch V B S LB LS T).qFlow = 0 := rfl
@[simp] private lemma add_pBuyerBlock' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).pBuyerBlock = d₁.pBuyerBlock + d₂.pBuyerBlock := rfl
@[simp] private lemma add_pSellerBlock' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).pSellerBlock = d₁.pSellerBlock + d₂.pSellerBlock := rfl
@[simp] private lemma add_pBuyer' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).pBuyer = d₁.pBuyer + d₂.pBuyer := rfl
@[simp] private lemma add_qBuyer' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).qBuyer = d₁.qBuyer + d₂.qBuyer := rfl
@[simp] private lemma add_pSeller' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).pSeller = d₁.pSeller + d₂.pSeller := rfl
@[simp] private lemma add_qSeller' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).qSeller = d₁.qSeller + d₂.qSeller := rfl
@[simp] private lemma add_u' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).u = d₁.u + d₂.u := rfl
@[simp] private lemma add_pFlow' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).pFlow = d₁.pFlow + d₂.pFlow := rfl
@[simp] private lemma add_qFlow' (d₁ d₂ : MarketDispatch V B S LB LS T) :
    (d₁ + d₂).qFlow = d₁.qFlow + d₂.qFlow := rfl
@[simp] private lemma smul_pBuyerBlock' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).pBuyerBlock = c • d.pBuyerBlock := rfl
@[simp] private lemma smul_pSellerBlock' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).pSellerBlock = c • d.pSellerBlock := rfl
@[simp] private lemma smul_pBuyer' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).pBuyer = c • d.pBuyer := rfl
@[simp] private lemma smul_qBuyer' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).qBuyer = c • d.qBuyer := rfl
@[simp] private lemma smul_pSeller' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).pSeller = c • d.pSeller := rfl
@[simp] private lemma smul_qSeller' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).qSeller = c • d.qSeller := rfl
@[simp] private lemma smul_u' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).u = c • d.u := rfl
@[simp] private lemma smul_pFlow' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).pFlow = c • d.pFlow := rfl
@[simp] private lemma smul_qFlow' (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    (c • d).qFlow = c • d.qFlow := rfl

/-- Pointwise additive commutative group structure on `MarketDispatch`. -/
instance : AddCommGroup (MarketDispatch V B S LB LS T) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Pointwise real vector space structure on `MarketDispatch`. -/
instance : Module ℝ (MarketDispatch V B S LB LS T) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

end DispatchLinear

section MarketModel

variable {V B S LB LS T : Type*}

/-- Total market social welfare: buyer block valuations minus seller block offer costs and seller
no-load commitment costs. -/
def socialWelfare [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) : ℝ :=
  (∑ b : B, ∑ t : T, ∑ l : LB, mkt.valuation b t l * d.pBuyerBlock b t l) -
    (∑ s : S, ∑ t : T, ∑ l : LS, mkt.sellerCost s t l * d.pSellerBlock s t l) -
    (∑ s : S, ∑ t : T, mkt.noLoadCost s t * d.u s t)

/-- Definitional expansion of `socialWelfare`. -/
lemma socialWelfare_def [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) :
    socialWelfare mkt d =
      (∑ b : B, ∑ t : T, ∑ l : LB, mkt.valuation b t l * d.pBuyerBlock b t l) -
        (∑ s : S, ∑ t : T, ∑ l : LS, mkt.sellerCost s t l * d.pSellerBlock s t l) -
        (∑ s : S, ∑ t : T, mkt.noLoadCost s t * d.u s t) := rfl

/-- Social welfare vanishes at the zero dispatch. -/
@[simp, grind =]
lemma socialWelfare_zero [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) :
    socialWelfare mkt 0 = 0 := by simp [socialWelfare]

/-- Additivity of `socialWelfare` with respect to `MarketDispatch`. -/
theorem socialWelfare_add [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) (d₁ d₂ : MarketDispatch V B S LB LS T) :
    socialWelfare mkt (d₁ + d₂) = socialWelfare mkt d₁ + socialWelfare mkt d₂ := by
  simp only [socialWelfare, add_pBuyerBlock', add_pSellerBlock', add_u', Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

/-- Real homogeneity of `socialWelfare` with respect to `MarketDispatch`. -/
theorem socialWelfare_smul [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) (c : ℝ) (d : MarketDispatch V B S LB LS T) :
    socialWelfare mkt (c • d) = c * socialWelfare mkt d := by
  simp only [socialWelfare, smul_pBuyerBlock', smul_pSellerBlock', smul_u', Pi.smul_apply,
    smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
  ring

/-- `socialWelfare mkt` packaged as a real-linear functional on `MarketDispatch`. -/
def socialWelfareLinearMap [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) : MarketDispatch V B S LB LS T →ₗ[ℝ] ℝ where
  toFun := socialWelfare mkt
  map_add' := socialWelfare_add mkt
  map_smul' c d := by simp [socialWelfare_smul]

/-- Evaluation of `socialWelfareLinearMap`. -/
@[simp, grind =]
lemma socialWelfareLinearMap_apply [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) :
    socialWelfareLinearMap mkt d = socialWelfare mkt d := rfl

/-- Binary unit-commitment constraint `u_{st} ∈ {0, 1}` for all sellers and time periods. -/
def IsBinaryCommitment (d : MarketDispatch V B S LB LS T) : Prop :=
  ∀ (s : S) (t : T), d.u s t = 0 ∨ d.u s t = 1

/-- Definitional expansion of `IsBinaryCommitment`. -/
lemma isBinaryCommitment_def (d : MarketDispatch V B S LB LS T) :
    IsBinaryCommitment d ↔ ∀ (s : S) (t : T), d.u s t = 0 ∨ d.u s t = 1 := Iff.rfl

/-- Equivalence characterization of `IsBinaryCommitment`. -/
@[simp, grind =]
lemma isBinaryCommitment_iff {d : MarketDispatch V B S LB LS T} :
    IsBinaryCommitment d ↔ ∀ (s : S) (t : T), d.u s t = 0 ∨ d.u s t = 1 := Iff.rfl

/-- Relaxed continuous unit-commitment constraint `u_{st} ∈ [0, 1]` for all sellers and periods. -/
def IsContinuousCommitment (d : MarketDispatch V B S LB LS T) : Prop :=
  ∀ (s : S) (t : T), 0 ≤ d.u s t ∧ d.u s t ≤ 1

/-- Definitional expansion of `IsContinuousCommitment`. -/
lemma isContinuousCommitment_def (d : MarketDispatch V B S LB LS T) :
    IsContinuousCommitment d ↔ ∀ (s : S) (t : T), 0 ≤ d.u s t ∧ d.u s t ≤ 1 := Iff.rfl

/-- Equivalence characterization of `IsContinuousCommitment`. -/
@[simp, grind =]
lemma isContinuousCommitment_iff {d : MarketDispatch V B S LB LS T} :
    IsContinuousCommitment d ↔ ∀ (s : S) (t : T), 0 ≤ d.u s t ∧ d.u s t ≤ 1 := Iff.rfl

/-- Every binary unit-commitment schedule satisfies the relaxed continuous commitment bounds. -/
theorem IsBinaryCommitment.isContinuousCommitment {d : MarketDispatch V B S LB LS T}
    (h : IsBinaryCommitment d) : IsContinuousCommitment d := fun s t ↦ by
  rcases h s t with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Participant bid-block and active/reactive operating bound constraints for buyers and sellers. -/
def IsMarketBidFeasible [Fintype LB] [Fintype LS]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) : Prop :=
  (∀ (b : B) (t : T), (∑ l : LB, d.pBuyerBlock b t l) = d.pBuyer b t) ∧
  (∀ (b : B) (t : T) (l : LB), 0 ≤ d.pBuyerBlock b t l ∧
    d.pBuyerBlock b t l ≤ mkt.buyerBlockMax b t l) ∧
  (∀ (b : B) (t : T), mkt.pBuyerMin b t ≤ d.pBuyer b t ∧ d.pBuyer b t ≤ mkt.pBuyerMax b t) ∧
  (∀ (b : B) (t : T), mkt.qBuyerMin b t ≤ d.qBuyer b t ∧ d.qBuyer b t ≤ mkt.qBuyerMax b t) ∧
  (∀ (s : S) (t : T), (∑ l : LS, d.pSellerBlock s t l) = d.pSeller s t) ∧
  (∀ (s : S) (t : T) (l : LS), 0 ≤ d.pSellerBlock s t l ∧
    d.pSellerBlock s t l ≤ mkt.sellerBlockMax s t l * d.u s t) ∧
  (∀ (s : S) (t : T), mkt.pSellerMin s t * d.u s t ≤ d.pSeller s t ∧
    d.pSeller s t ≤ mkt.pSellerMax s t * d.u s t) ∧
  (∀ (s : S) (t : T), mkt.qSellerMin s t * d.u s t ≤ d.qSeller s t ∧
    d.qSeller s t ≤ mkt.qSellerMax s t * d.u s t)

/-- Definitional expansion of `IsMarketBidFeasible`. -/
lemma isMarketBidFeasible_def [Fintype LB] [Fintype LS]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) :
    IsMarketBidFeasible mkt d ↔
      (∀ (b : B) (t : T), (∑ l : LB, d.pBuyerBlock b t l) = d.pBuyer b t) ∧
      (∀ (b : B) (t : T) (l : LB), 0 ≤ d.pBuyerBlock b t l ∧
        d.pBuyerBlock b t l ≤ mkt.buyerBlockMax b t l) ∧
      (∀ (b : B) (t : T), mkt.pBuyerMin b t ≤ d.pBuyer b t ∧ d.pBuyer b t ≤ mkt.pBuyerMax b t) ∧
      (∀ (b : B) (t : T), mkt.qBuyerMin b t ≤ d.qBuyer b t ∧ d.qBuyer b t ≤ mkt.qBuyerMax b t) ∧
      (∀ (s : S) (t : T), (∑ l : LS, d.pSellerBlock s t l) = d.pSeller s t) ∧
      (∀ (s : S) (t : T) (l : LS), 0 ≤ d.pSellerBlock s t l ∧
        d.pSellerBlock s t l ≤ mkt.sellerBlockMax s t l * d.u s t) ∧
      (∀ (s : S) (t : T), mkt.pSellerMin s t * d.u s t ≤ d.pSeller s t ∧
        d.pSeller s t ≤ mkt.pSellerMax s t * d.u s t) ∧
      (∀ (s : S) (t : T), mkt.qSellerMin s t * d.u s t ≤ d.qSeller s t ∧
        d.qSeller s t ≤ mkt.qSellerMax s t * d.u s t) := Iff.rfl

/-- Exact nodal real and reactive power balance at every bus `v ∈ V` and period `t ∈ T`. -/
def IsNodalBalanced [Fintype V] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) : Prop :=
  (∀ (v : V) (t : T),
    (∑ w ∈ net.graph.neighborFinset v, d.pFlow v w t) =
      (∑ s ∈ mkt.sellersAt v, d.pSeller s t) - (∑ b ∈ mkt.buyersAt v, d.pBuyer b t)) ∧
  (∀ (v : V) (t : T),
    (∑ w ∈ net.graph.neighborFinset v, d.qFlow v w t) =
      (∑ s ∈ mkt.sellersAt v, d.qSeller s t) - (∑ b ∈ mkt.buyersAt v, d.qBuyer b t))

/-- Definitional expansion of `IsNodalBalanced`. -/
lemma isNodalBalanced_def [Fintype V] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) :
    IsNodalBalanced net mkt d ↔
      (∀ (v : V) (t : T),
        (∑ w ∈ net.graph.neighborFinset v, d.pFlow v w t) =
          (∑ s ∈ mkt.sellersAt v, d.pSeller s t) - (∑ b ∈ mkt.buyersAt v, d.pBuyer b t)) ∧
      (∀ (v : V) (t : T),
        (∑ w ∈ net.graph.neighborFinset v, d.qFlow v w t) =
          (∑ s ∈ mkt.sellersAt v, d.qSeller s t) - (∑ b ∈ mkt.buyersAt v, d.qBuyer b t)) := Iff.rfl

/-- Explicit finite upper bound on `socialWelfare` for every bid-feasible and continuously committed
dispatch, establishing boundedness of the welfare objective over any relaxation feasible set. -/
theorem socialWelfare_le_of_bidFeasible [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) {d : MarketDispatch V B S LB LS T}
    (hbid : IsMarketBidFeasible mkt d) (hu : IsContinuousCommitment d) :
    socialWelfare mkt d ≤
      (∑ b : B, ∑ t : T, ∑ l : LB, |mkt.valuation b t l| * mkt.buyerBlockMax b t l) +
        (∑ s : S, ∑ t : T, ∑ l : LS, |mkt.sellerCost s t l| * |mkt.sellerBlockMax s t l|) +
        (∑ s : S, ∑ t : T, |mkt.noLoadCost s t|) := by
  rcases hbid with ⟨-, hb_blk, -, -, -, hs_blk, -, -⟩
  have h1 : (∑ b : B, ∑ t : T, ∑ l : LB, mkt.valuation b t l * d.pBuyerBlock b t l) ≤
      ∑ b : B, ∑ t : T, ∑ l : LB, |mkt.valuation b t l| * mkt.buyerBlockMax b t l :=
    Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun l _ ↦
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hb_blk b t l).1).trans
        (mul_le_mul_of_nonneg_left (hb_blk b t l).2 (abs_nonneg _))
  have h2 : -(∑ s : S, ∑ t : T, ∑ l : LS, mkt.sellerCost s t l * d.pSellerBlock s t l) ≤
      ∑ s : S, ∑ t : T, ∑ l : LS, |mkt.sellerCost s t l| * |mkt.sellerBlockMax s t l| := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    have hp_le : d.pSellerBlock s t l ≤ |mkt.sellerBlockMax s t l| :=
      (hs_blk s t l).2.trans <|
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hu s t).1).trans <|
          (mul_le_mul_of_nonneg_left (hu s t).2 (abs_nonneg _)).trans_eq (mul_one _)
    calc -(mkt.sellerCost s t l * d.pSellerBlock s t l)
        = (-mkt.sellerCost s t l) * d.pSellerBlock s t l := (neg_mul _ _).symm
      _ ≤ |mkt.sellerCost s t l| * d.pSellerBlock s t l :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (hs_blk s t l).1
      _ ≤ |mkt.sellerCost s t l| * |mkt.sellerBlockMax s t l| :=
          mul_le_mul_of_nonneg_left hp_le (abs_nonneg _)
  have h3 : -(∑ s : S, ∑ t : T, mkt.noLoadCost s t * d.u s t) ≤
      ∑ s : S, ∑ t : T, |mkt.noLoadCost s t| := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    calc -(mkt.noLoadCost s t * d.u s t)
        = (-mkt.noLoadCost s t) * d.u s t := (neg_mul _ _).symm
      _ ≤ |mkt.noLoadCost s t| * d.u s t := mul_le_mul_of_nonneg_right (neg_le_abs _) (hu s t).1
      _ ≤ |mkt.noLoadCost s t| * 1 := mul_le_mul_of_nonneg_left (hu s t).2 (abs_nonneg _)
      _ = |mkt.noLoadCost s t| := mul_one _
  rw [socialWelfare_def]; linarith

private lemma convex_combo_bounds {lo hi x₁ x₂ a b : ℝ}
    (h₁ : lo ≤ x₁ ∧ x₁ ≤ hi) (h₂ : lo ≤ x₂ ∧ x₂ ≤ hi)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lo ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi :=
  ⟨by linarith [mul_le_mul_of_nonneg_left h₁.1 ha, mul_le_mul_of_nonneg_left h₂.1 hb,
        show a * lo + b * lo = lo by linear_combination lo * hab],
   by linarith [mul_le_mul_of_nonneg_left h₁.2 ha, mul_le_mul_of_nonneg_left h₂.2 hb,
        show a * hi + b * hi = hi by linear_combination hi * hab]⟩

private lemma convex_combo_scaled {lo hi x₁ x₂ u₁ u₂ a b : ℝ}
    (h₁ : lo * u₁ ≤ x₁ ∧ x₁ ≤ hi * u₁) (h₂ : lo * u₂ ≤ x₂ ∧ x₂ ≤ hi * u₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lo * (a * u₁ + b * u₂) ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi * (a * u₁ + b * u₂) :=
  ⟨by nlinarith [mul_le_mul_of_nonneg_left h₁.1 ha, mul_le_mul_of_nonneg_left h₂.1 hb],
   by nlinarith [mul_le_mul_of_nonneg_left h₁.2 ha, mul_le_mul_of_nonneg_left h₂.2 hb]⟩

/-- Convexity of the shared continuous market base feasible set combining `IsMarketBidFeasible`,
`IsContinuousCommitment`, and `IsNodalBalanced`. -/
theorem convex_marketContinuousBase [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {d : MarketDispatch V B S LB LS T |
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d} := by
  rintro d₁ ⟨⟨hba₁, hbb₁, hbp₁, hbq₁, hsa₁, hsb₁, hsp₁, hsq₁⟩, hu₁, hbal₁⟩
    d₂ ⟨⟨hba₂, hbb₂, hbp₂, hbq₂, hsa₂, hsb₂, hsp₂, hsq₂⟩, hu₂, hbal₂⟩ a b ha hb hab
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b' t; simp [Finset.sum_add_distrib, ← Finset.mul_sum, hba₁ b' t, hba₂ b' t]
  · intro b' t l; exact convex_combo_bounds (hbb₁ b' t l) (hbb₂ b' t l) ha hb hab
  · intro b' t; exact convex_combo_bounds (hbp₁ b' t) (hbp₂ b' t) ha hb hab
  · intro b' t; exact convex_combo_bounds (hbq₁ b' t) (hbq₂ b' t) ha hb hab
  · intro s t; simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsa₁ s t, hsa₂ s t]
  · intro s t l
    simpa [zero_mul] using convex_combo_scaled (lo := 0)
      ⟨by simpa using (hsb₁ s t l).1, (hsb₁ s t l).2⟩
      ⟨by simpa using (hsb₂ s t l).1, (hsb₂ s t l).2⟩ ha hb
  · intro s t; exact convex_combo_scaled (hsp₁ s t) (hsp₂ s t) ha hb
  · intro s t; exact convex_combo_scaled (hsq₁ s t) (hsq₂ s t) ha hb
  · intro s t; exact convex_combo_bounds (hu₁ s t) (hu₂ s t) ha hb hab
  · intro v t
    simp only [add_pFlow', smul_pFlow', add_pSeller', smul_pSeller', add_pBuyer', smul_pBuyer',
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hbal₁.1 v t, hbal₂.1 v t]; ring
  · intro v t
    simp only [add_qFlow', smul_qFlow', add_qSeller', smul_qSeller', add_qBuyer', smul_qBuyer',
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hbal₁.2 v t, hbal₂.2 v t]; ring

end MarketModel

/-! ### 2. Classical Non-Convex ACOPF and Polar/Rectangular Power Flow Identities -/

section ACOPF

/-- Complex bus voltage phasor `V_{vt} = |V_{vt}| exp(j θ_{vt})` in polar form. -/
noncomputable def polarVoltage (mag θ : ℝ) : ℂ :=
  (mag : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional expansion of `polarVoltage`. -/
lemma polarVoltage_def (mag θ : ℝ) :
    polarVoltage mag θ = (mag : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

/-- Real part of `polarVoltage mag θ` is `mag * cos θ`. -/
@[simp, grind =]
lemma polarVoltage_re (mag θ : ℝ) : (polarVoltage mag θ).re = mag * Real.cos θ := by
  rw [polarVoltage, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

/-- Imaginary part of `polarVoltage mag θ` is `mag * sin θ`. -/
@[simp, grind =]
lemma polarVoltage_im (mag θ : ℝ) : (polarVoltage mag θ).im = mag * Real.sin θ := by
  rw [polarVoltage, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

/-- Complex norm of `polarVoltage mag θ` equals `|mag|`. -/
@[simp, grind =]
lemma norm_polarVoltage (mag θ : ℝ) : ‖polarVoltage mag θ‖ = |mag| := by
  rw [polarVoltage, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Complex line power flow `S_{vwt} = p_{vwt} + j q_{vwt}` from real and reactive components. -/
def complexFlow (p q : ℝ) : ℂ := ⟨p, q⟩
/-- Definitional expansion of `complexFlow`. -/
lemma complexFlow_def (p q : ℝ) : complexFlow p q = ⟨p, q⟩ := rfl
/-- Real part of `complexFlow p q`. -/
@[simp, grind =] lemma complexFlow_re (p q : ℝ) : (complexFlow p q).re = p := rfl
/-- Imaginary part of `complexFlow p q`. -/
@[simp, grind =] lemma complexFlow_im (p q : ℝ) : (complexFlow p q).im = q := rfl

/-- Ohm's law complex line current `I_{vwt} = Y_{vw} (V_{vt} - V_{wt})`. -/
def lineCurrent (Y Vv Vw : ℂ) : ℂ := Y * (Vv - Vw)
/-- Definitional expansion of `lineCurrent`. -/
lemma lineCurrent_def (Y Vv Vw : ℂ) : lineCurrent Y Vv Vw = Y * (Vv - Vw) := rfl
/-- Pointwise evaluation of `lineCurrent`. -/
@[simp, grind =] lemma lineCurrent_apply (Y Vv Vw : ℂ) : lineCurrent Y Vv Vw = Y * (Vv - Vw) := rfl

/-- Fundamental AC complex power flow `S_{vwt} = V_{vt} * conj(I_{vwt})` on a directed line. -/
def acComplexPowerFlow (Y Vv Vw : ℂ) : ℂ := Vv * star (lineCurrent Y Vv Vw)
/-- Definitional expansion of `acComplexPowerFlow`. -/
lemma acComplexPowerFlow_def (Y Vv Vw : ℂ) :
    acComplexPowerFlow Y Vv Vw = Vv * star (lineCurrent Y Vv Vw) := rfl

/-- Lifted quadratic-product identity `S_{vwt} = conj(Y_{vw}) (V_{vt} conj(V_{vt}) - V_{vt}
conj(V_{wt}))` isolating voltage products for semidefinite and second-order cone relaxations. -/
theorem acComplexPowerFlow_eq_conj_mul (Y Vv Vw : ℂ) :
    acComplexPowerFlow Y Vv Vw = star Y * (Vv * star Vv - Vv * star Vw) := by
  simp only [acComplexPowerFlow, lineCurrent, star_mul', star_sub]; ring

/-- Real part of a Hermitian voltage product `V_v * conj(V_w)` in rectangular coordinates. -/
theorem mul_conj_re (Vv Vw : ℂ) : (Vv * star Vw).re = Vv.re * Vw.re + Vv.im * Vw.im := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Imaginary part of a Hermitian voltage product `V_v * conj(V_w)` in rectangular coordinates:
`Im(V_v * conj(V_w)) = V_v.im * V_w.re - V_v.re * V_w.im`. -/
theorem mul_conj_im (Vv Vw : ℂ) : (Vv * star Vw).im = Vv.im * Vw.re - Vv.re * Vw.im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Repaired rectangular real power flow identity:
`Re(S_{vwt}) = G ‖V_v‖^2 - G Re(V_v conj(V_w)) - B Im(V_v conj(V_w))`. -/
theorem acComplexPowerFlow_rect_re (G B : ℝ) (Vv Vw : ℂ) :
    (acComplexPowerFlow ⟨G, B⟩ Vv Vw).re =
      G * ‖Vv‖ ^ 2 - G * (Vv * star Vw).re - B * (Vv * star Vw).im := by
  rw [acComplexPowerFlow_eq_conj_mul, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring

/-- Repaired rectangular reactive power flow identity:
`Im(S_{vwt}) = -B ‖V_v‖^2 + B Re(V_v conj(V_w)) - G Im(V_v conj(V_w))`. -/
theorem acComplexPowerFlow_rect_im (G B : ℝ) (Vv Vw : ℂ) :
    (acComplexPowerFlow ⟨G, B⟩ Vv Vw).im =
      -B * ‖Vv‖ ^ 2 + B * (Vv * star Vw).re - G * (Vv * star Vw).im := by
  rw [acComplexPowerFlow_eq_conj_mul, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring

/-- Polar active AC power flow identity:
`p_{vwt} = |V_v|^2 G - |V_v| |V_w| (G cos(θ_v - θ_w) + B sin(θ_v - θ_w))`. -/
theorem acComplexPowerFlow_polar_re (G B mag_v mag_w θ_v θ_w : ℝ) :
    (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).re =
      mag_v ^ 2 * G -
        mag_v * mag_w * (G * Real.cos (θ_v - θ_w) + B * Real.sin (θ_v - θ_w)) := by
  rw [acComplexPowerFlow_rect_re, norm_polarVoltage, sq_abs, mul_conj_re, mul_conj_im]
  simp only [polarVoltage_re, polarVoltage_im, Real.cos_sub, Real.sin_sub]; ring

/-- Polar reactive AC power flow identity:
`q_{vwt} = -|V_v|^2 B - |V_v| |V_w| (G sin(θ_v - θ_w) - B cos(θ_v - θ_w))`. -/
theorem acComplexPowerFlow_polar_im (G B mag_v mag_w θ_v θ_w : ℝ) :
    (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).im =
      -(mag_v ^ 2 * B) -
        mag_v * mag_w * (G * Real.sin (θ_v - θ_w) - B * Real.cos (θ_v - θ_w)) := by
  rw [acComplexPowerFlow_rect_im, norm_polarVoltage, sq_abs, mul_conj_re, mul_conj_im]
  simp only [polarVoltage_re, polarVoltage_im, Real.cos_sub, Real.sin_sub]; ring

/-- Directed line flows `(pFlow, qFlow)` satisfy the exact AC power flow equation on all edges of
`net.graph`. -/
def IsACPowerFlowConsistent {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    complexFlow (pFlow v w t) (qFlow v w t) =
      acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)

/-- Definitional expansion of `IsACPowerFlowConsistent`. -/
lemma isACPowerFlowConsistent_def {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) :
    IsACPowerFlowConsistent net Vphasor pFlow qFlow ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        complexFlow (pFlow v w t) (qFlow v w t) =
          acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t) := Iff.rfl

/-- Voltage magnitude operational limits `V̲_v ≤ ‖V_{vt}‖ ≤ V̅_v` at all buses and periods. -/
def IsACVoltageBounded {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ) : Prop :=
  ∀ (v : V) (t : T), net.vMin v ≤ ‖Vphasor v t‖ ∧ ‖Vphasor v t‖ ≤ net.vMax v

/-- Definitional expansion of `IsACVoltageBounded`. -/
lemma isACVoltageBounded_def {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ) :
    IsACVoltageBounded net Vphasor ↔
      ∀ (v : V) (t : T), net.vMin v ≤ ‖Vphasor v t‖ ∧ ‖Vphasor v t‖ ≤ net.vMax v := Iff.rfl

/-- Exact thermal current magnitude limit `‖I_{vwt}‖ ≤ I̅_{vw}` on all transmission lines. -/
def IsACCurrentBounded {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)‖ ≤ net.iMax v w

/-- Definitional expansion of `IsACCurrentBounded`. -/
lemma isACCurrentBounded_def {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ) :
    IsACCurrentBounded net Vphasor ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)‖ ≤
          net.iMax v w := Iff.rfl

/-- Conservative second-order cone thermal limit `‖[p_{vwt}, q_{vwt}]‖_2 ≤ I̅_{vw} V̲_v` on all
transmission lines. -/
def IsSOCPThermalBounded {V T : Type*} (net : PowerNetwork V)
    (pFlow qFlow : V → V → T → ℝ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    ‖(!₂[pFlow v w t, qFlow v w t] : EuclideanSpace ℝ (Fin 2))‖ ≤ net.iMax v w * net.vMin v

/-- Definitional expansion of `IsSOCPThermalBounded`. -/
lemma isSOCPThermalBounded_def {V T : Type*} (net : PowerNetwork V)
    (pFlow qFlow : V → V → T → ℝ) :
    IsSOCPThermalBounded net pFlow qFlow ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        ‖(!₂[pFlow v w t, qFlow v w t] : EuclideanSpace ℝ (Fin 2))‖ ≤
          net.iMax v w * net.vMin v := Iff.rfl

/-- Equivalence between `IsSOCPThermalBounded` and membership in the Lorentz second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem isSOCPThermalBounded_iff_mem_secondOrderCone {V T : Type*} (net : PowerNetwork V)
    (pFlow qFlow : V → V → T → ℝ) :
    IsSOCPThermalBounded net pFlow qFlow ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        WithLp.toLp 2 (net.iMax v w * net.vMin v,
          (!₂[pFlow v w t, qFlow v w t] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  simp only [IsSOCPThermalBounded, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst,
    WithLp.toLp_snd]

private lemma norm_fin_two_eq_norm_complexFlow (p q : ℝ) :
    ‖(!₂[p, q] : EuclideanSpace ℝ (Fin 2))‖ = ‖complexFlow p q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [complexFlow, sq]

/-- Conservative SOCP thermal sufficiency: when minimum bus voltage bounds are strictly positive,
any AC voltage profile satisfying `IsACVoltageBounded`, `IsACPowerFlowConsistent`, and
`IsSOCPThermalBounded` satisfies the true line-current thermal bound `IsACCurrentBounded`. -/
theorem IsACCurrentBounded.of_socpThermalBounded {V T : Type*} {net : PowerNetwork V}
    {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 < net.vMin v) (hV : IsACVoltageBounded net Vphasor)
    (hPF : IsACPowerFlowConsistent net Vphasor pFlow qFlow)
    (hSOCP : IsSOCPThermalBounded net pFlow qFlow) : IsACCurrentBounded net Vphasor := by
  intro v w t hadj
  have hmul :
      net.vMin v * ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)‖ ≤
        net.vMin v * net.iMax v w := by
    calc net.vMin v * ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)‖
        ≤ ‖Vphasor v t‖ * ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)‖ :=
          mul_le_mul_of_nonneg_right (hV v t).1 (norm_nonneg _)
      _ = ‖acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)‖ := by
          rw [acComplexPowerFlow, norm_mul, norm_star]
      _ = ‖complexFlow (pFlow v w t) (qFlow v w t)‖ := by rw [← hPF v w t hadj]
      _ = ‖(!₂[pFlow v w t, qFlow v w t] : EuclideanSpace ℝ (Fin 2))‖ :=
          (norm_fin_two_eq_norm_complexFlow _ _).symm
      _ ≤ net.iMax v w * net.vMin v := hSOCP v w t hadj
      _ = net.vMin v * net.iMax v w := mul_comm _ _
  exact le_of_mul_le_mul_left hmul (hvMin v)

/-- Reference bus normalization `V_{r^* t} = 1` fixing unit magnitude and zero angle at `refBus`. -/
def IsRefBusNormalized {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ) : Prop :=
  ∀ t : T, Vphasor net.refBus t = 1

/-- Definitional expansion of `IsRefBusNormalized`. -/
lemma isRefBusNormalized_def {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ) :
    IsRefBusNormalized net Vphasor ↔ ∀ t : T, Vphasor net.refBus t = 1 := Iff.rfl

/-- Classical non-convex ACOPF network feasibility combining exact complex power flow, voltage
magnitude limits, exact line-current thermal limits, and reference-bus normalization. -/
def IsClassicalACOPFFeasible {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) : Prop :=
  IsACPowerFlowConsistent net Vphasor pFlow qFlow ∧ IsACVoltageBounded net Vphasor ∧
    IsACCurrentBounded net Vphasor ∧ IsRefBusNormalized net Vphasor

/-- Definitional expansion of `IsClassicalACOPFFeasible`. -/
lemma isClassicalACOPFFeasible_def {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) :
    IsClassicalACOPFFeasible net Vphasor pFlow qFlow ↔
      IsACPowerFlowConsistent net Vphasor pFlow qFlow ∧ IsACVoltageBounded net Vphasor ∧
        IsACCurrentBounded net Vphasor ∧ IsRefBusNormalized net Vphasor := Iff.rfl

/-- Conservative ACOPF network feasibility replacing `IsACCurrentBounded` with the SOCP thermal
limit `IsSOCPThermalBounded`, forming the exact non-convex baseline relaxed by Shor, chordal SDP,
Jabr SOCP, and QC formulations. -/
def IsConservativeACOPFFeasible {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) : Prop :=
  IsACPowerFlowConsistent net Vphasor pFlow qFlow ∧ IsACVoltageBounded net Vphasor ∧
    IsSOCPThermalBounded net pFlow qFlow ∧ IsRefBusNormalized net Vphasor

/-- Definitional expansion of `IsConservativeACOPFFeasible`. -/
lemma isConservativeACOPFFeasible_def {V T : Type*} (net : PowerNetwork V) (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) :
    IsConservativeACOPFFeasible net Vphasor pFlow qFlow ↔
      IsACPowerFlowConsistent net Vphasor pFlow qFlow ∧ IsACVoltageBounded net Vphasor ∧
        IsSOCPThermalBounded net pFlow qFlow ∧ IsRefBusNormalized net Vphasor := Iff.rfl

/-- Under positive minimum voltage bounds, `IsConservativeACOPFFeasible` is a conservative inner
restriction of `IsClassicalACOPFFeasible`. -/
theorem IsConservativeACOPFFeasible.isClassicalACOPFFeasible {V T : Type*}
    {net : PowerNetwork V} {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 < net.vMin v) (h : IsConservativeACOPFFeasible net Vphasor pFlow qFlow) :
    IsClassicalACOPFFeasible net Vphasor pFlow qFlow :=
  ⟨h.1, h.2.1, IsACCurrentBounded.of_socpThermalBounded hvMin h.2.1 h.1 h.2.2.1, h.2.2.2⟩

private lemma top_fin3_not_isAcyclic : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  intro hacyc
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)
          SimpleGraph.Walk.nil))
  exact hacyc c ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩

/-- Canonical meshed 3-bus triangle power network with uniform line conductance `gVal` and
susceptance `bVal`, voltage bounds `[9/10, 11/10]`, and thermal limit `10`. -/
noncomputable def meshedTriangleNet (gVal bVal : ℝ) : PowerNetwork (Fin 3) where
  graph := ⊤
  refBus := 0
  gLine := fun _ _ ↦ gVal
  bLine := fun _ _ ↦ bVal
  vMin := fun _ ↦ 9 / 10
  vMax := fun _ ↦ 11 / 10
  iMax := fun _ _ ↦ 10

/-- Every `meshedTriangleNet` is genuinely meshed (`¬ IsAcyclic`), witnessed by the 3-bus cycle
`0 → 1 → 2 → 0`. -/
theorem meshedTriangleNet_isMeshed (gVal bVal : ℝ) : (meshedTriangleNet gVal bVal).IsMeshed :=
  top_fin3_not_isAcyclic

/-- Counterexample on a meshed, ACOPF-feasible 3-bus network showing that the sign-flipped
rectangular expressions `V_v.re * V_w.im - V_v.im * V_w.re` and `+ B Im(V_v conj(V_w))`,
`+ G Im(V_v conj(V_w))` disagree with true AC complex power flow on non-collinear voltages. -/
theorem erratum_rectangular_intermediate_sign :
    let net := meshedTriangleNet 1 (-1)
    let Vphasor : Fin 3 → Unit → ℂ := ![fun _ ↦ 1, fun _ ↦ ⟨4 / 5, 3 / 5⟩, fun _ ↦ 1]
    let pFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).re
    let qFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).im
    net.IsMeshed ∧ IsClassicalACOPFFeasible net Vphasor pFlow qFlow ∧ net.graph.Adj 0 1 ∧
      (Vphasor 0 () * star (Vphasor 1 ())).im ≠
        (Vphasor 0 ()).re * (Vphasor 1 ()).im - (Vphasor 0 ()).im * (Vphasor 1 ()).re ∧
      pFlow 0 1 () ≠
        net.gLine 0 1 * ‖Vphasor 0 ()‖ ^ 2 -
          net.gLine 0 1 * (Vphasor 0 () * star (Vphasor 1 ())).re +
          net.bLine 0 1 * (Vphasor 0 () * star (Vphasor 1 ())).im ∧
      qFlow 0 1 () ≠
        -net.bLine 0 1 * ‖Vphasor 0 ()‖ ^ 2 +
          net.bLine 0 1 * (Vphasor 0 () * star (Vphasor 1 ())).re +
          net.gLine 0 1 * (Vphasor 0 () * star (Vphasor 1 ())).im := by
  intro net Vphasor pFlow qFlow
  have hnorm1 : ‖(⟨4 / 5, 3 / 5⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]; norm_num
  refine ⟨meshedTriangleNet_isMeshed 1 (-1), ?_,
    show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide, ?_, ?_, ?_⟩
  · refine ⟨fun v w t _ ↦ Complex.ext rfl rfl, ?_, ?_, fun _ ↦ rfl⟩
    · intro v _; fin_cases v <;> simp [net, meshedTriangleNet, Vphasor, hnorm1] <;> norm_num
    · intro v w _ _
      have hv : ‖Vphasor v ()‖ = 1 := by fin_cases v <;> simp [Vphasor, hnorm1]
      have hw : ‖Vphasor w ()‖ = 1 := by fin_cases w <;> simp [Vphasor, hnorm1]
      have hY : ‖net.seriesAdmittance v w‖ ≤ 2 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
        simp [net, meshedTriangleNet]; norm_num
      calc ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v ()) (Vphasor w ())‖
          = ‖net.seriesAdmittance v w‖ * ‖Vphasor v () - Vphasor w ()‖ := norm_mul _ _
        _ ≤ 2 * (‖Vphasor v ()‖ + ‖Vphasor w ()‖) :=
          mul_le_mul hY (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ = 4 := by rw [hv, hw]; norm_num
        _ ≤ net.iMax v w := by simp [net, meshedTriangleNet]; norm_num
  · rw [mul_conj_im]; simp [Vphasor]; norm_num
  · change (acComplexPowerFlow ⟨1, -1⟩ 1 ⟨4 / 5, 3 / 5⟩).re ≠ _
    rw [acComplexPowerFlow_rect_re, mul_conj_re, mul_conj_im]
    simp [net, meshedTriangleNet, Vphasor]; norm_num
  · change (acComplexPowerFlow ⟨1, -1⟩ 1 ⟨4 / 5, 3 / 5⟩).im ≠ _
    rw [acComplexPowerFlow_rect_im, mul_conj_re, mul_conj_im]
    simp [net, meshedTriangleNet, Vphasor]; norm_num

end ACOPF

/-! ### 3. DC Linear Approximation, Voltage Reconstruction, and Sign Discrepancy -/

section DCOPF

/-- Literal DCOPF power-flow constraints (`p_{vwt} = B_{vw}(θ_v - θ_w)`, `|p_{vwt}| ≤ I̅_{vw}`,
and `θ_{r^* t} = 0`). -/
def IsLiteralDCOPFFeasible {V T : Type*} (net : PowerNetwork V) (θ : V → T → ℝ)
    (pFlow : V → V → T → ℝ) : Prop :=
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    pFlow v w t = net.bLine v w * (θ v t - θ w t)) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w → |pFlow v w t| ≤ net.iMax v w) ∧
  (∀ t : T, θ net.refBus t = 0)

/-- Definitional expansion of `IsLiteralDCOPFFeasible`. -/
lemma isLiteralDCOPFFeasible_def {V T : Type*} (net : PowerNetwork V) (θ : V → T → ℝ)
    (pFlow : V → V → T → ℝ) :
    IsLiteralDCOPFFeasible net θ pFlow ↔
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        pFlow v w t = net.bLine v w * (θ v t - θ w t)) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w → |pFlow v w t| ≤ net.iMax v w) ∧
      (∀ t : T, θ net.refBus t = 0) := Iff.rfl

/-- Sign-consistent DCOPF power-flow constraints (`p_{vwt} = -B_{vw}(θ_v - θ_w)`,
`|p_{vwt}| ≤ I̅_{vw}`, and `θ_{r^* t} = 0`) matching the exact first-order linearization of
`acComplexPowerFlow_polar_re` under `|V| = 1` and `G_{vw} = 0`. -/
def IsSignConsistentDCOPFFeasible {V T : Type*} (net : PowerNetwork V) (θ : V → T → ℝ)
    (pFlow : V → V → T → ℝ) : Prop :=
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    pFlow v w t = -net.bLine v w * (θ v t - θ w t)) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w → |pFlow v w t| ≤ net.iMax v w) ∧
  (∀ t : T, θ net.refBus t = 0)

/-- Definitional expansion of `IsSignConsistentDCOPFFeasible`. -/
lemma isSignConsistentDCOPFFeasible_def {V T : Type*} (net : PowerNetwork V) (θ : V → T → ℝ)
    (pFlow : V → V → T → ℝ) :
    IsSignConsistentDCOPFFeasible net θ pFlow ↔
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        pFlow v w t = -net.bLine v w * (θ v t - θ w t)) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w → |pFlow v w t| ≤ net.iMax v w) ∧
      (∀ t : T, θ net.refBus t = 0) := Iff.rfl

/-- Convexity of the literal DCOPF feasible region over `(θ, pFlow)`. -/
theorem convex_isLiteralDCOPFFeasible {V T : Type*} (net : PowerNetwork V) :
    Convex ℝ {x : (V → T → ℝ) × (V → V → T → ℝ) | IsLiteralDCOPFFeasible net x.1 x.2} := by
  rintro ⟨θ₁, p₁⟩ h₁ ⟨θ₂, p₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hpf₁, hth₁, href₁⟩; rcases h₂ with ⟨hpf₂, hth₂, href₂⟩
  dsimp at hpf₁ hth₁ href₁ hpf₂ hth₂ href₂
  refine ⟨fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, fun t ↦ ?_⟩
  · change a * p₁ v w t + b * p₂ v w t =
      net.bLine v w * ((a * θ₁ v t + b * θ₂ v t) - (a * θ₁ w t + b * θ₂ w t))
    rw [hpf₁ v w t hadj, hpf₂ v w t hadj]; ring
  · change |a * p₁ v w t + b * p₂ v w t| ≤ net.iMax v w
    calc |a * p₁ v w t + b * p₂ v w t| ≤ |a * p₁ v w t| + |b * p₂ v w t| := abs_add_le _ _
      _ = a * |p₁ v w t| + b * |p₂ v w t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * net.iMax v w + b * net.iMax v w :=
          add_le_add (mul_le_mul_of_nonneg_left (hth₁ v w t hadj) ha)
            (mul_le_mul_of_nonneg_left (hth₂ v w t hadj) hb)
      _ = net.iMax v w := by linear_combination net.iMax v w * hab
  · change a * θ₁ net.refBus t + b * θ₂ net.refBus t = 0
    rw [href₁ t, href₂ t]; ring

/-- Convexity of the sign-consistent DCOPF feasible region over `(θ, pFlow)`. -/
theorem convex_isSignConsistentDCOPFFeasible {V T : Type*} (net : PowerNetwork V) :
    Convex ℝ {x : (V → T → ℝ) × (V → V → T → ℝ) | IsSignConsistentDCOPFFeasible net x.1 x.2} := by
  rintro ⟨θ₁, p₁⟩ h₁ ⟨θ₂, p₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hpf₁, hth₁, href₁⟩; rcases h₂ with ⟨hpf₂, hth₂, href₂⟩
  dsimp at hpf₁ hth₁ href₁ hpf₂ hth₂ href₂
  refine ⟨fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, fun t ↦ ?_⟩
  · change a * p₁ v w t + b * p₂ v w t =
      -net.bLine v w * ((a * θ₁ v t + b * θ₂ v t) - (a * θ₁ w t + b * θ₂ w t))
    rw [hpf₁ v w t hadj, hpf₂ v w t hadj]; ring
  · change |a * p₁ v w t + b * p₂ v w t| ≤ net.iMax v w
    calc |a * p₁ v w t + b * p₂ v w t| ≤ |a * p₁ v w t| + |b * p₂ v w t| := abs_add_le _ _
      _ = a * |p₁ v w t| + b * |p₂ v w t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * net.iMax v w + b * net.iMax v w :=
          add_le_add (mul_le_mul_of_nonneg_left (hth₁ v w t hadj) ha)
            (mul_le_mul_of_nonneg_left (hth₂ v w t hadj) hb)
      _ = net.iMax v w := by linear_combination net.iMax v w * hab
  · change a * θ₁ net.refBus t + b * θ₂ net.refBus t = 0
    rw [href₁ t, href₂ t]; ring

/-- DCOPF complex bus voltage reconstruction `V_{vt} := exp(j θ_{vt})` fixing unit voltage
magnitude and solved phase angle `θ_{vt}`. -/
noncomputable def dcReconstructVoltage {V T : Type*} (θ : V → T → ℝ) (v : V) (t : T) : ℂ :=
  Complex.exp ((θ v t : ℂ) * Complex.I)

/-- Definitional expansion of `dcReconstructVoltage`. -/
lemma dcReconstructVoltage_def {V T : Type*} (θ : V → T → ℝ) (v : V) (t : T) :
    dcReconstructVoltage θ v t = Complex.exp ((θ v t : ℂ) * Complex.I) := rfl

/-- `dcReconstructVoltage θ v t` equals `polarVoltage 1 (θ v t)`. -/
@[simp, grind =]
lemma dcReconstructVoltage_eq_polarVoltage {V T : Type*} (θ : V → T → ℝ) (v : V) (t : T) :
    dcReconstructVoltage θ v t = polarVoltage 1 (θ v t) := by
  simp [dcReconstructVoltage, polarVoltage]

/-- Every reconstructed DCOPF voltage phasor has exact unit magnitude `‖V_{vt}‖ = 1`. -/
@[grind =] theorem norm_dcReconstructVoltage {V T : Type*} (θ : V → T → ℝ) (v : V) (t : T) :
    ‖dcReconstructVoltage θ v t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ v t)

/-- When the reference bus angle vanishes (`θ_{r^* t} = 0`), DC voltage reconstruction satisfies
the ACOPF reference-bus normalization `V_{r^* t} = 1`. -/
theorem dcReconstructVoltage_refBus {V T : Type*} {net : PowerNetwork V} {θ : V → T → ℝ} {t : T}
    (href : θ net.refBus t = 0) : dcReconstructVoltage θ net.refBus t = 1 := by
  simp [dcReconstructVoltage, href]

/-- Exact AC active power flow on a lossless line (`G = 0`) with unit bus voltage magnitudes:
`p_{vwt} = -B sin(θ_v - θ_w)`. -/
theorem acActiveFlow_lossless_unit (B θ_v θ_w : ℝ) :
    (acComplexPowerFlow ⟨0, B⟩ (polarVoltage 1 θ_v) (polarVoltage 1 θ_w)).re =
      -B * Real.sin (θ_v - θ_w) := by
  rw [acComplexPowerFlow_polar_re]; ring

/-- Exact first-order Fréchet/scalar derivative at `Δθ = 0` of the lossless unit-magnitude AC
active power flow is `-B`, opposite in sign to `+B` whenever `B ≠ 0`. -/
theorem hasDerivAt_acActiveFlow_zero (B : ℝ) :
    HasDerivAt
      (fun Δθ : ℝ ↦ (acComplexPowerFlow ⟨0, B⟩ (polarVoltage 1 Δθ) (polarVoltage 1 0)).re)
      (-B) 0 := by
  have heq :
      (fun Δθ : ℝ ↦ (acComplexPowerFlow ⟨0, B⟩ (polarVoltage 1 Δθ) (polarVoltage 1 0)).re) =
        fun Δθ : ℝ ↦ -B * Real.sin Δθ := by
    ext Δθ; rw [acActiveFlow_lossless_unit, sub_zero]
  rw [heq]; simpa using (Real.hasDerivAt_sin 0).const_mul (-B)

/-- Sharp cubic Taylor remainder bound for the sign-consistent DC active power flow approximation
on a lossless unit-magnitude line:
`|p_{vwt}^{\mathrm{AC}} - (-B (θ_v - θ_w))| ≤ |B| * |θ_v - θ_w|^3 / 6`. -/
theorem acComplexPowerFlow_dc_taylor_bound (B θ_v θ_w : ℝ) :
    |(acComplexPowerFlow ⟨0, B⟩ (polarVoltage 1 θ_v) (polarVoltage 1 θ_w)).re -
        (-B * (θ_v - θ_w))| ≤ |B| * |θ_v - θ_w| ^ 3 / 6 := by
  rw [acActiveFlow_lossless_unit]
  have hrewrite : -B * Real.sin (θ_v - θ_w) - (-B * (θ_v - θ_w)) =
      B * ((θ_v - θ_w) - Real.sin (θ_v - θ_w)) := by ring
  rw [hrewrite, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le (θ_v - θ_w)) (abs_nonneg B)

/-- Canonical meshed 3-bus lossless inductive network (`G = 0`, `B = -1`, `V̲ = V̅ = 1`) satisfying
every DC assumption simultaneously. -/
def meshedThreeBusLosslessNet : PowerNetwork (Fin 3) where
  graph := ⊤
  refBus := 0
  gLine := fun _ _ ↦ 0
  bLine := fun _ _ ↦ -1
  vMin := fun _ ↦ 1
  vMax := fun _ ↦ 1
  iMax := fun _ _ ↦ 10

/-- Concrete verification on the meshed 3-bus lossless inductive network
`meshedThreeBusLosslessNet`: the network is meshed, unit-magnitude reconstructed voltages satisfy
all ACOPF operational limits, and on inductive line `(0, 1)` (`B_{01} = -1 < 0`), true AC active
flow `sin(Δθ)` has derivative `-B_{01} = +1` at `0` (strictly opposite to `B_{01} = -1`) and
strictly opposite sign to `B_{01} Δθ` at `Δθ = π / 6`. -/
theorem erratum_dc_active_flow_sign :
    let net := meshedThreeBusLosslessNet
    net.IsMeshed ∧ net.graph.Adj 0 1 ∧ net.gLine 0 1 = 0 ∧ net.bLine 0 1 = -1 ∧
      HasDerivAt
        (fun Δθ : ℝ ↦
          (acComplexPowerFlow (net.seriesAdmittance 0 1) (polarVoltage 1 Δθ) (polarVoltage 1 0)).re)
        (-net.bLine 0 1) 0 ∧
      -net.bLine 0 1 ≠ net.bLine 0 1 ∧
      0 < (acComplexPowerFlow (net.seriesAdmittance 0 1)
            (polarVoltage 1 (Real.pi / 6)) (polarVoltage 1 0)).re ∧
      net.bLine 0 1 * (Real.pi / 6 - 0) < 0 := by
  intro net
  refine ⟨top_fin3_not_isAcyclic, show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide,
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [net, meshedThreeBusLosslessNet, PowerNetwork.seriesAdmittance] using
      hasDerivAt_acActiveFlow_zero (-1)
  · simp [net, meshedThreeBusLosslessNet]; norm_num
  · change 0 < (acComplexPowerFlow ⟨0, -1⟩ (polarVoltage 1 (Real.pi / 6)) (polarVoltage 1 0)).re
    rw [acActiveFlow_lossless_unit, sub_zero, Real.sin_pi_div_six]; norm_num
  · simp only [net, meshedThreeBusLosslessNet, sub_zero]; linarith [Real.pi_pos]

end DCOPF

/-! ### 4. Penalized Formulation and Multi-Period Minimum Uptime -/

section PenalizedAndUptime

open PaperLib

variable {V B S LB LS T : Type*}

/-- Total welfare scale `α_{\mathrm{welfare}}` summing absolute buyer valuations, seller block
costs, and seller no-load commitment costs. -/
def welfareScale [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) : ℝ :=
  (∑ b : B, ∑ t : T, ∑ l : LB, |mkt.valuation b t l|) +
    (∑ s : S, ∑ t : T, ∑ l : LS, |mkt.sellerCost s t l|) +
    (∑ s : S, ∑ t : T, |mkt.noLoadCost s t|)

/-- Definitional expansion of `welfareScale`. -/
lemma welfareScale_def [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) :
    welfareScale mkt =
      (∑ b : B, ∑ t : T, ∑ l : LB, |mkt.valuation b t l|) +
        (∑ s : S, ∑ t : T, ∑ l : LS, |mkt.sellerCost s t l|) +
        (∑ s : S, ∑ t : T, |mkt.noLoadCost s t|) := rfl

/-- Nonnegativity of `welfareScale`. -/
theorem welfareScale_nonneg [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) : 0 ≤ welfareScale mkt := by
  unfold welfareScale; positivity

/-- Normalized active power imbalance penalty coefficient
`α_{p^{\mathrm{imb}}} = α_{\mathrm{welfare}} / (|V| · |T|)`. Over nonempty bus and time sets
`[Nonempty V] [Nonempty T]`, the denominator `|V| · |T|` is strictly positive (see
`alphaPImb_mul_card`). -/
noncomputable def alphaPImb [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) : ℝ :=
  welfareScale mkt / ((Fintype.card V : ℝ) * (Fintype.card T : ℝ))
/-- Definitional expansion of `alphaPImb`. -/
lemma alphaPImb_def [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) :
    alphaPImb mkt = welfareScale mkt / ((Fintype.card V : ℝ) * (Fintype.card T : ℝ)) := rfl

/-- Normalized reactive power imbalance penalty coefficient
`α_{q^{\mathrm{imb}}} = α_{\mathrm{welfare}} / (|V| · |T|)`. Over nonempty bus and time sets
`[Nonempty V] [Nonempty T]`, the denominator `|V| · |T|` is strictly positive (cf.
`alphaPImb_mul_card`). -/
noncomputable def alphaQImb [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) : ℝ :=
  welfareScale mkt / ((Fintype.card V : ℝ) * (Fintype.card T : ℝ))
/-- Definitional expansion of `alphaQImb`. -/
lemma alphaQImb_def [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) :
    alphaQImb mkt = welfareScale mkt / ((Fintype.card V : ℝ) * (Fintype.card T : ℝ)) := rfl

/-- Normalized line thermal violation penalty coefficient
`α_{I^{\mathrm{viol}}} = α_{\mathrm{welfare}} / (|V|^2 · |T|)`. Over nonempty bus and time sets
`[Nonempty V] [Nonempty T]`, the denominator `|V|^2 · |T|` is strictly positive (see
`alphaIViol_mul_card`). -/
noncomputable def alphaIViol [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) : ℝ :=
  welfareScale mkt / ((Fintype.card V : ℝ) ^ 2 * (Fintype.card T : ℝ))
/-- Definitional expansion of `alphaIViol`. -/
lemma alphaIViol_def [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) :
    alphaIViol mkt = welfareScale mkt / ((Fintype.card V : ℝ) ^ 2 * (Fintype.card T : ℝ)) := rfl

/-- Nonnegativity of `alphaPImb`. -/
theorem alphaPImb_nonneg [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) : 0 ≤ alphaPImb mkt :=
  div_nonneg (welfareScale_nonneg mkt) (by positivity)
/-- Nonnegativity of `alphaQImb`. -/
theorem alphaQImb_nonneg [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) : 0 ≤ alphaQImb mkt :=
  div_nonneg (welfareScale_nonneg mkt) (by positivity)
/-- Nonnegativity of `alphaIViol`. -/
theorem alphaIViol_nonneg [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T) : 0 ≤ alphaIViol mkt :=
  div_nonneg (welfareScale_nonneg mkt) (by positivity)

/-- Over nonempty bus and time sets `[Nonempty V] [Nonempty T]`, multiplying `alphaPImb` by
`|V| · |T|` recovers `welfareScale` without division-by-zero degeneracy. -/
theorem alphaPImb_mul_card [Fintype V] [Nonempty V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] [Nonempty T] (mkt : MarketParticipants V B S LB LS T) :
    alphaPImb mkt * ((Fintype.card V : ℝ) * (Fintype.card T : ℝ)) = welfareScale mkt := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  exact div_mul_cancel₀ _ (mul_pos hV hT).ne'

/-- Over nonempty bus and time sets `[Nonempty V] [Nonempty T]`, multiplying `alphaIViol` by
`|V|^2 · |T|` recovers `welfareScale` without division-by-zero degeneracy. -/
theorem alphaIViol_mul_card [Fintype V] [Nonempty V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] [Nonempty T] (mkt : MarketParticipants V B S LB LS T) :
    alphaIViol mkt * ((Fintype.card V : ℝ) ^ 2 * (Fintype.card T : ℝ)) = welfareScale mkt := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  exact div_mul_cancel₀ _ (by positivity)

/-- Penalized market objective subtracting scaled active/reactive nodal imbalance penalties and
directed line thermal violation penalties from `socialWelfare`. -/
noncomputable def penalizedObjective [Fintype V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T)
    (pImb qImb : V → T → ℝ) (iViol : V → V → T → ℝ) : ℝ :=
  socialWelfare mkt d - alphaPImb mkt * (∑ v : V, ∑ t : T, pImb v t) -
    alphaQImb mkt * (∑ v : V, ∑ t : T, qImb v t) -
    alphaIViol mkt * (∑ v : V, ∑ w ∈ net.graph.neighborFinset v, ∑ t : T, iViol v w t)
/-- Definitional expansion of `penalizedObjective`. -/
lemma penalizedObjective_def [Fintype V] [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T)
    (pImb qImb : V → T → ℝ) (iViol : V → V → T → ℝ) :
    penalizedObjective net mkt d pImb qImb iViol =
      socialWelfare mkt d - alphaPImb mkt * (∑ v : V, ∑ t : T, pImb v t) -
        alphaQImb mkt * (∑ v : V, ∑ t : T, qImb v t) -
        alphaIViol mkt * (∑ v : V, ∑ w ∈ net.graph.neighborFinset v, ∑ t : T, iViol v w t) := rfl

/-- Zero penalty variables reduce `penalizedObjective` identically to `socialWelfare`. -/
@[simp, grind =]
theorem penalizedObjective_zero_penalties [Fintype V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T) :
    penalizedObjective net mkt d 0 0 0 = socialWelfare mkt d := by simp [penalizedObjective]

/-- When penalty slack variables are nonnegative, `penalizedObjective` never exceeds
`socialWelfare`. -/
theorem penalizedObjective_le_socialWelfare [Fintype V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T)
    {pImb qImb : V → T → ℝ} {iViol : V → V → T → ℝ}
    (hp : ∀ v t, 0 ≤ pImb v t) (hq : ∀ v t, 0 ≤ qImb v t)
    (hi : ∀ v w t, net.graph.Adj v w → 0 ≤ iViol v w t) :
    penalizedObjective net mkt d pImb qImb iViol ≤ socialWelfare mkt d := by
  have hp_sum : 0 ≤ ∑ v : V, ∑ t : T, pImb v t :=
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun t _ ↦ hp v t
  have hq_sum : 0 ≤ ∑ v : V, ∑ t : T, qImb v t :=
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun t _ ↦ hq v t
  have hi_sum : 0 ≤ ∑ v : V, ∑ w ∈ net.graph.neighborFinset v, ∑ t : T, iViol v w t :=
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun w hw ↦
      Finset.sum_nonneg fun t _ ↦ hi v w t ((net.graph.mem_neighborFinset v w).mp hw)
  have h1 := mul_nonneg (alphaPImb_nonneg mkt) hp_sum
  have h2 := mul_nonneg (alphaQImb_nonneg mkt) hq_sum
  have h3 := mul_nonneg (alphaIViol_nonneg mkt) hi_sum
  rw [penalizedObjective_def]; linarith

/-- Soft nodal active and reactive power balance constraints controlled by imbalance slacks
`pImb`, `qImb` and scaling parameters `betaP`, `betaQ`. -/
def IsSoftNodalBalanced [Fintype V] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T)
    (betaP betaQ : ℝ) (pImb qImb : V → T → ℝ) : Prop :=
  (∀ (v : V) (t : T),
    |(∑ w ∈ net.graph.neighborFinset v, d.pFlow v w t) -
      (∑ s ∈ mkt.sellersAt v, d.pSeller s t) +
      (∑ b ∈ mkt.buyersAt v, d.pBuyer b t)| ≤ pImb v t * betaP) ∧
  (∀ (v : V) (t : T),
    |(∑ w ∈ net.graph.neighborFinset v, d.qFlow v w t) -
      (∑ s ∈ mkt.sellersAt v, d.qSeller s t) +
      (∑ b ∈ mkt.buyersAt v, d.qBuyer b t)| ≤ qImb v t * betaQ)
/-- Definitional expansion of `IsSoftNodalBalanced`. -/
lemma isSoftNodalBalanced_def [Fintype V] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (d : MarketDispatch V B S LB LS T)
    (betaP betaQ : ℝ) (pImb qImb : V → T → ℝ) :
    IsSoftNodalBalanced net mkt d betaP betaQ pImb qImb ↔
      (∀ (v : V) (t : T),
        |(∑ w ∈ net.graph.neighborFinset v, d.pFlow v w t) -
          (∑ s ∈ mkt.sellersAt v, d.pSeller s t) +
          (∑ b ∈ mkt.buyersAt v, d.pBuyer b t)| ≤ pImb v t * betaP) ∧
      (∀ (v : V) (t : T),
        |(∑ w ∈ net.graph.neighborFinset v, d.qFlow v w t) -
          (∑ s ∈ mkt.sellersAt v, d.qSeller s t) +
          (∑ b ∈ mkt.buyersAt v, d.qBuyer b t)| ≤ qImb v t * betaQ) := Iff.rfl

/-- Setting nodal imbalance slacks `pImb = 0` and `qImb = 0` reduces `IsSoftNodalBalanced`
identically to strict `IsNodalBalanced`. -/
@[simp, grind =]
theorem isSoftNodalBalanced_zero_iff [Fintype V] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) (betaP betaQ : ℝ) :
    IsSoftNodalBalanced net mkt d betaP betaQ 0 0 ↔ IsNodalBalanced net mkt d := by
  simp only [IsSoftNodalBalanced, IsNodalBalanced, Pi.zero_apply, zero_mul, abs_nonpos_iff]
  refine and_congr (forall₂_congr fun v t ↦ ?_) (forall₂_congr fun v t ↦ ?_) <;>
    constructor <;> intro h <;> linarith

/-- Soft DC active thermal limit `|p_{vwt}| ≤ I̅_{vw} (1 + I^{\mathrm{viol}}_{vwt} β_I)`. -/
def IsSoftDCThermalBounded (net : PowerNetwork V) (pFlow : V → V → T → ℝ)
    (betaI : ℝ) (iViol : V → V → T → ℝ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    |pFlow v w t| ≤ net.iMax v w * (1 + iViol v w t * betaI)
/-- Definitional expansion of `IsSoftDCThermalBounded`. -/
lemma isSoftDCThermalBounded_def (net : PowerNetwork V) (pFlow : V → V → T → ℝ)
    (betaI : ℝ) (iViol : V → V → T → ℝ) :
    IsSoftDCThermalBounded net pFlow betaI iViol ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        |pFlow v w t| ≤ net.iMax v w * (1 + iViol v w t * betaI) := Iff.rfl

/-- Setting `iViol = 0` reduces `IsSoftDCThermalBounded` identically to the strict DC thermal
limit. -/
@[simp, grind =]
theorem isSoftDCThermalBounded_zero_iff (net : PowerNetwork V) (pFlow : V → V → T → ℝ)
    (betaI : ℝ) :
    IsSoftDCThermalBounded net pFlow betaI 0 ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w → |pFlow v w t| ≤ net.iMax v w := by
  simp [IsSoftDCThermalBounded]

/-- Soft SOCP thermal limit
`‖[p_{vwt}, q_{vwt}]‖_2 ≤ I̅_{vw} V̲_v (1 + I^{\mathrm{viol}}_{vwt} β_I)`. -/
def IsSoftSOCPThermalBounded (net : PowerNetwork V) (pFlow qFlow : V → V → T → ℝ)
    (betaI : ℝ) (iViol : V → V → T → ℝ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    ‖(!₂[pFlow v w t, qFlow v w t] : EuclideanSpace ℝ (Fin 2))‖ ≤
      net.iMax v w * net.vMin v * (1 + iViol v w t * betaI)
/-- Definitional expansion of `IsSoftSOCPThermalBounded`. -/
lemma isSoftSOCPThermalBounded_def (net : PowerNetwork V) (pFlow qFlow : V → V → T → ℝ)
    (betaI : ℝ) (iViol : V → V → T → ℝ) :
    IsSoftSOCPThermalBounded net pFlow qFlow betaI iViol ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        ‖(!₂[pFlow v w t, qFlow v w t] : EuclideanSpace ℝ (Fin 2))‖ ≤
          net.iMax v w * net.vMin v * (1 + iViol v w t * betaI) := Iff.rfl

/-- Setting `iViol = 0` reduces `IsSoftSOCPThermalBounded` identically to `IsSOCPThermalBounded`. -/
@[simp, grind =]
theorem isSoftSOCPThermalBounded_zero_iff (net : PowerNetwork V) (pFlow qFlow : V → V → T → ℝ)
    (betaI : ℝ) :
    IsSoftSOCPThermalBounded net pFlow qFlow betaI 0 ↔ IsSOCPThermalBounded net pFlow qFlow := by
  simp [IsSoftSOCPThermalBounded, IsSOCPThermalBounded]

/-! #### Multi-Period Minimum Uptime -/

/-- Binary single-generator commitment trajectory `u_t ∈ {0, 1}` over horizon `Fin nT`. -/
def IsBinaryTrajectory {nT : ℕ} (u : Fin nT → ℝ) : Prop := ∀ t : Fin nT, u t = 0 ∨ u t = 1
/-- Definitional expansion of `IsBinaryTrajectory`. -/
lemma isBinaryTrajectory_def {nT : ℕ} (u : Fin nT → ℝ) :
    IsBinaryTrajectory u ↔ ∀ t : Fin nT, u t = 0 ∨ u t = 1 := Iff.rfl

/-- Start-up auxiliary variable lower bounds `ϕ_t ≥ 0` and `ϕ_t - u_t + u_{t-1} ≥ 0` for `t > 0`. -/
def IsStartUpLowerBounded {nT : ℕ} (u phi : Fin nT → ℝ) : Prop :=
  (∀ t : Fin nT, 0 ≤ phi t) ∧
    (∀ (t : Fin nT) (_ht : 0 < t.val), 0 ≤ phi t - u t + u ⟨t.val - 1, by omega⟩)
/-- Definitional expansion of `IsStartUpLowerBounded`. -/
lemma isStartUpLowerBounded_def {nT : ℕ} (u phi : Fin nT → ℝ) :
    IsStartUpLowerBounded u phi ↔
      (∀ t : Fin nT, 0 ≤ phi t) ∧
        (∀ (t : Fin nT) (_ht : 0 < t.val), 0 ≤ phi t - u t + u ⟨t.val - 1, by omega⟩) := Iff.rfl

/-- Literal shifted-window minimum-uptime inequality `\sum_{i = t - tUp}^{t - 1} ϕ_i ≤ u_t`
enforced for `t ≥ tUp`. -/
def IsLiteralAppendixMinUptime {nT : ℕ} (tUp : ℕ) (u phi : Fin nT → ℝ) : Prop :=
  ∀ t : Fin nT, tUp ≤ t.val →
    (∑ i ∈ Finset.univ.filter (fun i : Fin nT ↦ t.val - tUp ≤ i.val ∧ i.val < t.val), phi i) ≤ u t
/-- Definitional expansion of `IsLiteralAppendixMinUptime`. -/
lemma isLiteralAppendixMinUptime_def {nT : ℕ} (tUp : ℕ) (u phi : Fin nT → ℝ) :
    IsLiteralAppendixMinUptime tUp u phi ↔
      ∀ t : Fin nT, tUp ≤ t.val →
        (∑ i ∈ Finset.univ.filter (fun i : Fin nT ↦ t.val - tUp ≤ i.val ∧ i.val < t.val),
          phi i) ≤ u t := Iff.rfl

/-- Semantic minimum online duration specification: whenever the generator starts up at `t₀ > 0`
(`u_{t₀ - 1} = 0` and `u_{t₀} = 1`), it remains online (`u_t = 1`) for all `t ∈ [t₀, t₀ + tUp)`
within the horizon. -/
def HasMinOnlineDuration {nT : ℕ} (tUp : ℕ) (u : Fin nT → ℝ) : Prop :=
  ∀ (t₀ : Fin nT) (_ht₀ : 0 < t₀.val),
    u ⟨t₀.val - 1, by omega⟩ = 0 → u t₀ = 1 →
      ∀ t : Fin nT, t₀.val ≤ t.val → t.val < t₀.val + tUp → u t = 1
/-- Definitional expansion of `HasMinOnlineDuration`. -/
lemma hasMinOnlineDuration_def {nT : ℕ} (tUp : ℕ) (u : Fin nT → ℝ) :
    HasMinOnlineDuration tUp u ↔
      ∀ (t₀ : Fin nT) (_ht₀ : 0 < t₀.val),
        u ⟨t₀.val - 1, by omega⟩ = 0 → u t₀ = 1 →
          ∀ t : Fin nT, t₀.val ≤ t.val → t.val < t₀.val + tUp → u t = 1 := Iff.rfl

/-- Repaired Rajan–Takriti minimum-uptime window inequality summing start-up indicators over the
`tUp`-period backward window `(UnitCommitment.backwardWindow nT tUp t).filter (0 < ·.val)` for
all `t > 0`. -/
def IsRepairedMinUptime {nT : ℕ} (tUp : ℕ) (u phi : Fin nT → ℝ) : Prop :=
  ∀ t : Fin nT, 0 < t.val →
    (∑ i ∈ (UnitCommitment.backwardWindow nT tUp t).filter (fun i ↦ 0 < i.val), phi i) ≤ u t
/-- Definitional expansion of `IsRepairedMinUptime`. -/
lemma isRepairedMinUptime_def {nT : ℕ} (tUp : ℕ) (u phi : Fin nT → ℝ) :
    IsRepairedMinUptime tUp u phi ↔
      ∀ t : Fin nT, 0 < t.val →
        (∑ i ∈ (UnitCommitment.backwardWindow nT tUp t).filter (fun i ↦ 0 < i.val),
          phi i) ≤ u t := Iff.rfl

/-- Early start-up under-enforcement counterexample on `Fin 4` (`1 < 4`) with `tUp = 3`:
`u = ![0, 1, 0, 1]` and `phi = ![0, 1, 0, 1]` satisfy `IsBinaryTrajectory`,
`IsStartUpLowerBounded`, and `IsLiteralAppendixMinUptime 3`, yet violate `HasMinOnlineDuration 3`
because the unit starts at `t = 1` and shuts down immediately at `t = 2`. -/
theorem erratum_min_uptime_under_enforces :
    let u : Fin 4 → ℝ := ![0, 1, 0, 1]
    let phi : Fin 4 → ℝ := ![0, 1, 0, 1]
    1 < 4 ∧ IsBinaryTrajectory u ∧ IsStartUpLowerBounded u phi ∧
      IsLiteralAppendixMinUptime 3 u phi ∧ ¬ HasMinOnlineDuration 3 u := by
  intro u phi
  refine ⟨by decide, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t; fin_cases t <;> simp [u]
  · intro t; fin_cases t <;> simp [phi]
  · intro t ht; fin_cases t <;> simp at ht ⊢ <;> simp [u, phi]
  · intro t ht
    have ht3 : t = 3 := by ext; omega
    subst ht3
    have hset : Finset.univ.filter
        (fun i : Fin 4 ↦ (3 : Fin 4).val - 3 ≤ i.val ∧ i.val < (3 : Fin 4).val) = {0, 1, 2} := by
      ext i; fin_cases i <;> decide
    rw [hset]; simp [u, phi]
  · intro hdur
    have h2 := hdur 1 (by decide) (by simp [u]) (by simp [u]) 2 (by decide) (by decide)
    simp [u] at h2

/-- Interior start-up over-enforcement counterexample on `Fin 5` (`1 < 5`) with `tUp = 2`:
`u = ![0, 0, 1, 1, 0]` stays online for `2` consecutive periods (`t = 2, 3`) and satisfies
`HasMinOnlineDuration 2`, yet admits no auxiliary vector `phi : Fin 5 → ℝ` satisfying
`IsStartUpLowerBounded u phi` and `IsLiteralAppendixMinUptime 2 u phi`. -/
theorem erratum_min_uptime_over_enforces :
    let u : Fin 5 → ℝ := ![0, 0, 1, 1, 0]
    1 < 5 ∧ IsBinaryTrajectory u ∧ HasMinOnlineDuration 2 u ∧
      ¬ ∃ phi : Fin 5 → ℝ, IsStartUpLowerBounded u phi ∧ IsLiteralAppendixMinUptime 2 u phi := by
  intro u
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> simp [u]
  · rintro ⟨k₀, hk₀⟩ ht₀ hprev hu0 ⟨k, hk⟩ hlo hhi
    dsimp at ht₀ hlo hhi
    interval_cases k₀
    · simp [u] at hu0
    · interval_cases k <;> simp [u]
    · simp [u] at hprev
    · simp [u] at hu0
  · rintro ⟨phi, ⟨hphi_nn, hphi_lb⟩, hlit⟩
    have hphi2 : 1 ≤ phi 2 := by have h := hphi_lb 2 (by decide); simp [u] at h; linarith
    have hmem : (2 : Fin 5) ∈ Finset.univ.filter
        (fun i : Fin 5 ↦ (4 : Fin 5).val - 2 ≤ i.val ∧ i.val < (4 : Fin 5).val) := by decide
    have hle := Finset.single_le_sum (fun i _ ↦ hphi_nn i) hmem
    have hu4 : (∑ i ∈ Finset.univ.filter
        (fun i : Fin 5 ↦ (4 : Fin 5).val - 2 ≤ i.val ∧ i.val < (4 : Fin 5).val), phi i) ≤ 0 := by
      simpa [u] using hlit 4 (by decide)
    linarith

private lemma startUpVec_eq_one_imp {nT : ℕ} {u : Fin nT → ℝ} {i : Fin nT} (hi : 0 < i.val)
    (h1 : UnitCommitment.startUpVec u i = 1) : u ⟨i.val - 1, by omega⟩ = 0 ∧ u i = 1 := by
  rw [UnitCommitment.startUpVec_def, dite_eq_left hi] at h1
  split_ifs at h1 with hc
  · exact ⟨hc.2, hc.1⟩
  · norm_num at h1

private lemma isStartUpLowerBounded_startUpVec {nT : ℕ} {u : Fin nT → ℝ}
    (hu : IsBinaryTrajectory u) : IsStartUpLowerBounded u (UnitCommitment.startUpVec u) := by
  refine ⟨fun t ↦ UnitCommitment.startUpVec_nonneg u t, fun ⟨k, hk⟩ ht ↦ ?_⟩
  cases k with
  | zero => simp at ht
  | succ k =>
    have hk' : k < nT := Nat.lt_of_succ_lt hk
    rw [UnitCommitment.startUpVec_def, dite_eq_left ht]
    change 0 ≤ (if u ⟨k + 1, hk⟩ = 1 ∧ u ⟨k, hk'⟩ = 0 then (1 : ℝ) else 0) -
      u ⟨k + 1, hk⟩ + u ⟨k, hk'⟩
    rcases hu ⟨k + 1, hk⟩ with h1 | h1 <;> rcases hu ⟨k, hk'⟩ with h0 | h0
    · simp [h1, h0]
    · simp [h1, h0]
    · simp [h1, h0]
    · simp [h1, h0]

/-- **Repaired Rajan–Takriti minimum-uptime equivalence**: for any binary commitment trajectory
`u : Fin nT → ℝ`, `u` satisfies `HasMinOnlineDuration tUp u` if and only if there exists an
auxiliary start-up trajectory `phi : Fin nT → ℝ` satisfying `IsStartUpLowerBounded u phi` and the
repaired backward-window constraint `IsRepairedMinUptime tUp u phi`. -/
theorem hasMinOnlineDuration_iff_exists_repairedMinUptime {nT : ℕ} (tUp : ℕ)
    {u : Fin nT → ℝ} (hu : IsBinaryTrajectory u) :
    HasMinOnlineDuration tUp u ↔
      ∃ phi : Fin nT → ℝ, IsStartUpLowerBounded u phi ∧ IsRepairedMinUptime tUp u phi := by
  refine ⟨fun hdur ↦ ⟨UnitCommitment.startUpVec u, isStartUpLowerBounded_startUpVec hu, ?_⟩, ?_⟩
  · intro t ht
    let W := (UnitCommitment.backwardWindow nT tUp t).filter (fun i : Fin nT ↦ 0 < i.val)
    by_cases hex : ∃ i₀ ∈ W, UnitCommitment.startUpVec u i₀ = 1
    · obtain ⟨i₀, hi₀W, hi₀1⟩ := hex
      have hi₀_mem : (t.val + 1 ≤ i₀.val + tUp ∧ i₀.val ≤ t.val) ∧ 0 < i₀.val := by
        simpa [W, UnitCommitment.backwardWindow_def] using hi₀W
      have hi₀_tr := startUpVec_eq_one_imp hi₀_mem.2 hi₀1
      have hut : u t = 1 := hdur i₀ hi₀_mem.2 hi₀_tr.1 hi₀_tr.2 t hi₀_mem.1.2 (by omega)
      have huniq : ∀ j ∈ W, j ≠ i₀ → UnitCommitment.startUpVec u j = 0 := fun j hjW hjne ↦ by
        rcases UnitCommitment.startUpVec_binary u j with hj0 | hj1
        · exact hj0
        · exfalso
          have hj_mem : (t.val + 1 ≤ j.val + tUp ∧ j.val ≤ t.val) ∧ 0 < j.val := by
            simpa [W, UnitCommitment.backwardWindow_def] using hjW
          have hj_tr := startUpVec_eq_one_imp hj_mem.2 hj1
          rcases lt_trichotomy i₀.val j.val with hlt | heq | hgt
          · linarith [hdur i₀ hi₀_mem.2 hi₀_tr.1 hi₀_tr.2
              ⟨j.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hj_tr.1]
          · exact hjne (Fin.ext heq.symm)
          · linarith [hdur j hj_mem.2 hj_tr.1 hj_tr.2
              ⟨i₀.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hi₀_tr.1]
      have hsum : (∑ j ∈ W, UnitCommitment.startUpVec u j) = 1 := by
        rw [Finset.sum_eq_single i₀ huniq (fun hnot ↦ absurd hi₀W hnot), hi₀1]
      change (∑ j ∈ W, UnitCommitment.startUpVec u j) ≤ u t; rw [hsum, hut]
    · push Not at hex
      have hzero : (∑ j ∈ W, UnitCommitment.startUpVec u j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          (UnitCommitment.startUpVec_binary u j).resolve_right (hex j hj)
      change (∑ j ∈ W, UnitCommitment.startUpVec u j) ≤ u t; rw [hzero]
      rcases hu t with h0 | h1
      · simp [h0]
      · simp [h1]
  · rintro ⟨phi, ⟨hphi_nn, hphi_lb⟩, hrep⟩ t₀ ht₀ hprev hu0 t hlo hhi
    have hphi_t0 : 1 ≤ phi t₀ := by linarith [hphi_lb t₀ ht₀]
    have hmem : t₀ ∈ (UnitCommitment.backwardWindow nT tUp t).filter (fun i ↦ 0 < i.val) := by
      simp only [Finset.mem_filter, UnitCommitment.backwardWindow_def, Finset.mem_univ, true_and]
      omega
    have hle := Finset.single_le_sum (fun i _ ↦ hphi_nn i) hmem
    have hut_ge : 1 ≤ u t := by linarith [hrep t (by omega)]
    rcases hu t with h0 | h1
    · linarith
    · exact h1

end PenalizedAndUptime

end Papers.arxiv_2602_14136

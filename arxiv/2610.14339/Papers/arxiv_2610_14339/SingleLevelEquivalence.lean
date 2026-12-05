module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Novel
Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, and Anatoly Zlotnik, "A
Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations
and Single-level Reformulations", arXiv:2610.14339 (2026-10-09),
https://arxiv.org/abs/2610.14339. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, network formulations, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Bilevel.DualReformulation
public import Papers.arxiv_2610_14339.ConvexRelaxation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-Level Reformulations and Exactness Equivalence for Relaxed Gas Markets

Formalizes Section `\ref{sec:reform}` and Theorem `\ref{thm:exactness}`(i)–(iii) of
Dey–Jalilzadeh–Yazdandoost Hamedani–Kazi–Zlotnik (*A Bilevel Market Equilibrium Model for Natural
Gas Pipeline Network Operations: Convex Relaxations and Single-level Reformulations*,
`arXiv:2610.14339`), including:

1. **Gradient-based single-level formulations (`IsGasMPCCFeasible`, `IsGasWDPFeasibleEps`,
   `IsGasMDPFeasibleEps`, `IsGasEMDPFeasibleEps`, `IsGasLDRFeasibleEps`)**: exact specializations of
   MPCC, `ε`-WDP, `ε`-MDP, repaired `ε`-eMDP ( over all
   `GasEqIdx N = N ⊕ Unit`), and `ε`-LDR to `relaxedGasProgram`,
   with `∇`-stationarity bridged to `ParamProgram` via `fderiv_lagrangian_eq_zero_iff_gradient`.
2. **Theorem 1(i)–(iii) for relaxed gas networks**: under `∀ p : P, 0 ≤ net.resistance p`, all five
   exact single-level projections equal `net.relaxedGasProgram.certifiableSet`; every `ε`-WDP,
   `ε`-MDP, repaired `ε`-eMDP, or `ε`-LDR feasible point yields the three-term suboptimality
   bound; and `net.relaxedGasProgram.dualityGap x` is the sharp lifting
   threshold for `ε`-LDR and `ε`-WDP.
3. **Active non-vacuity and full-domain strong duality witnesses**: on `threeNodeGasNetwork`,
   `x = (2, 2)` attains strictly positive optimal surrogate compression cost `Q(y*) = 1` with zero
   duality gap and simultaneous membership in all five single-level projections; on
   `threeNodeCompleteStrongDualNet`, `𝕏_D = 𝕏` and `𝕊_{rel}(x)` is nonempty everywhere on `𝕏`,
   realizing `certifiableSet = bilevelRelaxedFeasibleSet`.
4. **Verified compiled-source discrepancy counterexamples**:
   - `erratum1_printed_emdp_unsound`: omitting the slack-node equality multiplier
     `v_slack (Π_s^z - K) = 0` in Eq. `\eqref{eq:emdp_certificate}` produces a suboptimal feasible
     point satisfying all printed `0`-eMDP constraints on `erratum1GasNetwork` with gap `1 > 0`,
     refuting the printed Theorem 1(i)–(ii) assertions for Eq. `\eqref{eq:emdp_certificate}`.
   - `erratum2_projection_eq_bilevel_while_strongDual_ne_upper`: on `erratum2GasNetwork`,
     `certifiableSet = bilevelRelaxedFeasibleSet` holds while `𝕏_D ≠ 𝕏` because `x' = (3, 3) ∈ 𝕏`
     has empty relaxed follower feasible set, refuting the unconditioned `𝕏_D = 𝕏` claim in
     Theorem 1(i).

## Main declarations

- `GasMarket.GasMarketNetwork.IsGasMPCCFeasible`,
  `GasMarket.GasMarketNetwork.IsGasWDPFeasibleEps`,
  `GasMarket.GasMarketNetwork.IsGasMDPFeasibleEps`,
  `GasMarket.GasMarketNetwork.IsGasEMDPFeasibleEps`,
  `GasMarket.GasMarketNetwork.IsGasLDRFeasibleEps`.
- `GasMarket.GasMarketNetwork.gasMPCCProj`, `GasMarket.GasMarketNetwork.gasWDPProj`,
  `GasMarket.GasMarketNetwork.gasMDPProj`, `GasMarket.GasMarketNetwork.gasEMDPProj`,
  `GasMarket.GasMarketNetwork.gasLDRProj`.
- `GasMarket.GasMarketNetwork.gas_five_formulations_proj_eq_certifiableSet`,
  `GasMarket.GasMarketNetwork.gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff`,
  `GasMarket.GasMarketNetwork.gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff_strongDualSet`.
- `GasMarket.GasMarketNetwork.gas_three_term_suboptimality_of_wdpEps`,
  `GasMarket.GasMarketNetwork.gas_three_term_suboptimality_of_mdpEps`,
  `GasMarket.GasMarketNetwork.gas_three_term_suboptimality_of_emdpEps`,
  `GasMarket.GasMarketNetwork.gas_three_term_suboptimality_of_ldrEps`.
- `GasMarket.GasMarketNetwork.gas_ldr_lift_of_dualityGap_lt`,
  `GasMarket.GasMarketNetwork.gas_not_ldr_lift_of_lt_dualityGap`,
  `GasMarket.GasMarketNetwork.gas_ldr_lift_at_dualityGap_iff`,
  `GasMarket.GasMarketNetwork.gas_not_wdp_lift_of_lt_dualityGap`,
  `GasMarket.GasMarketNetwork.gas_wdp_lift_of_dualityGap_lt_of_attained`,
  `GasMarket.GasMarketNetwork.gas_wdp_lift_at_dualityGap_iff_of_attained`,
  `GasMarket.GasMarketNetwork.gas_exact_lifts_of_mem_relaxedStrongDualSet`.
- `GasMarket.threeNodeGasNetwork_strongDual_witness`,
  `GasMarket.threeNodeCompleteStrongDualNet`,
  `GasMarket.threeNodeCompleteStrongDualNet_exact_eq`.
- `GasMarket.GasMarketNetwork.IsPrintedEMDPFeasibleEps`, `GasMarket.erratum1GasNetwork`,
  `GasMarket.erratum1_printed_emdp_unsound`, `GasMarket.erratum2GasNetwork`,
  `GasMarket.erratum2_projection_eq_bilevel_while_strongDual_ne_upper`.

## Source correspondence (`root.tex`)

- Section 4 (–): `IsGasMPCCFeasible`,
  `IsGasWDPFeasibleEps`, `IsGasMDPFeasibleEps`, `IsGasEMDPFeasibleEps`, `IsGasLDRFeasibleEps`
  and projection sets.
- Theorem `\ref{thm:exactness}`(i): `gas_five_formulations_proj_eq_certifiableSet`,
  `gas_certifiableSet_subset_bilevelRelaxedFeasibleSet`,
  `gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff`,
  `gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff_strongDualSet`.
- Theorem `\ref{thm:exactness}`(ii): `gas_three_term_suboptimality_of_wdpEps` through
  `gas_three_term_suboptimality_of_ldrEps`.
- Theorem `\ref{thm:exactness}`(iii): `gas_ldr_lift_of_dualityGap_lt` through
  `gas_exact_lifts_of_mem_relaxedStrongDualSet`.

## Formalization Notes

Two formal discrepancies from `root.tex` are disproved on concrete
gas networks and repaired in `IsGasEMDPFeasibleEps` and
`gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff` (see `README.md#formalization-notes`).
-/

@[expose] public section

open Matrix Set Optimization.Bilevel
open scoped BigOperators Gradient

namespace GasMarket

/-! ### 1. Gradient-Based Single-Level Formulations for Relaxed Gas Networks -/

section GasFormulations

variable {N G D P C : Type*} [Fintype G] [Fintype D] [Fintype P] [Fintype C] [Fintype N]

/-- KKT-based MPCC feasibility for the relaxed gas market, imposing common primal/dual bounds,
Lagrangian gradient stationarity at `y`, and inequality complementarity `u_j G_j(y) = 0`. -/
noncomputable def GasMarketNetwork.IsGasMPCCFeasible (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) : Prop :=
  net.IsUpperFeasible x ∧ net.IsRelaxedNetworkFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    ∇ (fun w ↦ net.relaxedGasProgram.lagrangian x w u v) y = 0 ∧
    ∀ j, u j * net.gasIneqCon j y = 0

/-- `ε`-relaxed Wolfe-duality feasibility for the relaxed gas market, imposing common primal/dual
bounds, Lagrangian gradient stationarity at `z`, and `Q(y) - L(x, z, u, v) ≤ ε`. -/
noncomputable def GasMarketNetwork.IsGasWDPFeasibleEps (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y z : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) : Prop :=
  net.IsUpperFeasible x ∧ net.IsRelaxedNetworkFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    ∇ (fun w ↦ net.relaxedGasProgram.lagrangian x w u v) z = 0 ∧
    net.surrLowerObj y - net.relaxedGasProgram.lagrangian x z u v ≤ ε

/-- `ε`-relaxed Mond–Weir feasibility for the relaxed gas market, separating `Q(y) - Q(z) ≤ ε` from
the aggregate multiplier-weighted constraint condition `0 ≤ ∑ u_j G_j(z) + ∑ v_i H_i(x, z)`. -/
noncomputable def GasMarketNetwork.IsGasMDPFeasibleEps (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y z : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) : Prop :=
  net.IsUpperFeasible x ∧ net.IsRelaxedNetworkFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    ∇ (fun w ↦ net.relaxedGasProgram.lagrangian x w u v) z = 0 ∧
    net.surrLowerObj y - net.surrLowerObj z ≤ ε ∧
    0 ≤ (∑ j, u j * net.gasIneqCon j z) + (∑ i, v i * net.gasEqCon x i z)

/-- Repaired `ε`-relaxed extended Mond–Weir feasibility for the relaxed gas market, enforcing
`0 ≤ u_j G_j(z)` across all inequalities and `v_i H_i(x, z) = 0` across all equality components
`i : GasEqIdx N = N ⊕ Unit` (both nodal flow balances and the slack-node pressure equation). -/
noncomputable def GasMarketNetwork.IsGasEMDPFeasibleEps (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y z : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) : Prop :=
  net.IsUpperFeasible x ∧ net.IsRelaxedNetworkFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    ∇ (fun w ↦ net.relaxedGasProgram.lagrangian x w u v) z = 0 ∧
    net.surrLowerObj y - net.surrLowerObj z ≤ ε ∧
    (∀ j, 0 ≤ u j * net.gasIneqCon j z) ∧ (∀ i : GasEqIdx N, v i * net.gasEqCon x i z = 0)

/-- `ε`-relaxed Lagrange-dual feasibility for the relaxed gas market, imposing common primal/dual
bounds and `(Q(y) : EReal) ≤ d(x, u, v) + (ε : EReal)`. -/
noncomputable def GasMarketNetwork.IsGasLDRFeasibleEps (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) : Prop :=
  net.IsUpperFeasible x ∧ net.IsRelaxedNetworkFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    (net.surrLowerObj y : EReal) ≤ net.relaxedGasProgram.dualFun x u v + (ε : EReal)

/-- Projection of gas MPCC feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasMPCCProj (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  {p | ∃ u v, net.IsGasMPCCFeasible p.1 p.2 u v}

/-- Projection of gas `ε`-WDP feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasWDPProjEps (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  {p | ∃ z u v, net.IsGasWDPFeasibleEps ε p.1 p.2 z u v}

/-- Projection of exact (`ε = 0`) gas WDP feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasWDPProj (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  net.gasWDPProjEps 0

/-- Projection of gas `ε`-MDP feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasMDPProjEps (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  {p | ∃ z u v, net.IsGasMDPFeasibleEps ε p.1 p.2 z u v}

/-- Projection of exact (`ε = 0`) gas MDP feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasMDPProj (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  net.gasMDPProjEps 0

/-- Projection of repaired gas `ε`-eMDP feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasEMDPProjEps (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  {p | ∃ z u v, net.IsGasEMDPFeasibleEps ε p.1 p.2 z u v}

/-- Projection of exact (`ε = 0`) repaired gas eMDP feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasEMDPProj (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  net.gasEMDPProjEps 0

/-- Projection of gas `ε`-LDR feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasLDRProjEps (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  {p | ∃ u v, net.IsGasLDRFeasibleEps ε p.1 p.2 u v}

/-- Projection of exact (`ε = 0`) gas LDR feasible points onto `(x, y)`. -/
noncomputable def GasMarketNetwork.gasLDRProj (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D × NetworkState P C N) :=
  net.gasLDRProjEps 0

theorem GasMarketNetwork.isGasMPCCFeasible_iff_param (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) :
    net.IsGasMPCCFeasible x y u v ↔ net.relaxedGasProgram.IsMPCCFeasible x y u v := by
  simp only [IsGasMPCCFeasible, ParamProgram.isMPCCFeasible_iff,
    ← net.isFollowerFeasible_relaxedGasProgram_iff,
    ← ParamProgram.fderiv_lagrangian_eq_zero_iff_gradient]
  rfl

theorem GasMarketNetwork.isGasWDPFeasibleEps_iff_param (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y z : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) :
    net.IsGasWDPFeasibleEps ε x y z u v ↔ net.relaxedGasProgram.IsWDPFeasibleEps ε x y z u v := by
  simp only [IsGasWDPFeasibleEps, ParamProgram.isWDPFeasibleEps_iff,
    ← net.isFollowerFeasible_relaxedGasProgram_iff,
    ← ParamProgram.fderiv_lagrangian_eq_zero_iff_gradient]
  rfl

theorem GasMarketNetwork.isGasMDPFeasibleEps_iff_param (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y z : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) :
    net.IsGasMDPFeasibleEps ε x y z u v ↔ net.relaxedGasProgram.IsMDPFeasibleEps ε x y z u v := by
  simp only [IsGasMDPFeasibleEps, ParamProgram.isMDPFeasibleEps_iff,
    ← net.isFollowerFeasible_relaxedGasProgram_iff,
    ← ParamProgram.fderiv_lagrangian_eq_zero_iff_gradient]
  rfl

theorem GasMarketNetwork.isGasEMDPFeasibleEps_iff_param (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y z : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) :
    net.IsGasEMDPFeasibleEps ε x y z u v ↔ net.relaxedGasProgram.IsEMDPFeasibleEps ε x y z u v := by
  simp only [IsGasEMDPFeasibleEps, ParamProgram.isEMDPFeasibleEps_iff,
    ← net.isFollowerFeasible_relaxedGasProgram_iff,
    ← ParamProgram.fderiv_lagrangian_eq_zero_iff_gradient]
  rfl

theorem GasMarketNetwork.isGasLDRFeasibleEps_iff_param (net : GasMarketNetwork N G D P C)
    (ε : ℝ) (x : UpperAlloc G D) (y : NetworkState P C N)
    (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) :
    net.IsGasLDRFeasibleEps ε x y u v ↔ net.relaxedGasProgram.IsLDRFeasibleEps ε x y u v := by
  simp only [IsGasLDRFeasibleEps, ParamProgram.isLDRFeasibleEps_iff,
    ← net.isFollowerFeasible_relaxedGasProgram_iff]
  rfl

theorem GasMarketNetwork.gasMPCCProj_eq_param (net : GasMarketNetwork N G D P C) :
    net.gasMPCCProj = net.relaxedGasProgram.mpccProj := by
  ext ⟨x, y⟩
  simp only [gasMPCCProj, ParamProgram.mem_mpccProj_iff, Set.mem_ofPred_eq,
    isGasMPCCFeasible_iff_param]

theorem GasMarketNetwork.gasWDPProjEps_eq_param (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    net.gasWDPProjEps ε = net.relaxedGasProgram.wdpProjEps ε := by
  ext ⟨x, y⟩
  simp only [gasWDPProjEps, ParamProgram.mem_wdpProjEps_iff, Set.mem_ofPred_eq,
    isGasWDPFeasibleEps_iff_param]

theorem GasMarketNetwork.gasMDPProjEps_eq_param (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    net.gasMDPProjEps ε = net.relaxedGasProgram.mdpProjEps ε := by
  ext ⟨x, y⟩
  simp only [gasMDPProjEps, ParamProgram.mem_mdpProjEps_iff, Set.mem_ofPred_eq,
    isGasMDPFeasibleEps_iff_param]

theorem GasMarketNetwork.gasEMDPProjEps_eq_param (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    net.gasEMDPProjEps ε = net.relaxedGasProgram.emdpProjEps ε := by
  ext ⟨x, y⟩
  simp only [gasEMDPProjEps, ParamProgram.mem_emdpProjEps_iff, Set.mem_ofPred_eq,
    isGasEMDPFeasibleEps_iff_param]

theorem GasMarketNetwork.gasLDRProjEps_eq_param (net : GasMarketNetwork N G D P C) (ε : ℝ) :
    net.gasLDRProjEps ε = net.relaxedGasProgram.ldrProjEps ε := by
  ext ⟨x, y⟩
  simp only [gasLDRProjEps, ParamProgram.mem_ldrProjEps_iff, Set.mem_ofPred_eq,
    isGasLDRFeasibleEps_iff_param]

end GasFormulations

/-! ### 2. Projection Equivalence, Suboptimality Bounds, and Lifting Specialized to Gas Networks -/

section GasEquivalenceTheorems

variable {N G D P C : Type*} [Fintype G] [Fintype D] [Fintype P] [Fintype C] [Fintype N]

/-- **Common `(x, y)`-projection of all five exact single-level formulations**: when all pipe
resistances are nonnegative, exact gas MPCC, WDP, MDP, repaired eMDP, and LDR all project onto
`net.relaxedGasProgram.certifiableSet`. -/
theorem GasMarketNetwork.gas_five_formulations_proj_eq_certifiableSet
    (net : GasMarketNetwork N G D P C) (hω : ∀ p : P, 0 ≤ net.resistance p) :
    net.gasMPCCProj = net.relaxedGasProgram.certifiableSet ∧
      net.gasWDPProj = net.relaxedGasProgram.certifiableSet ∧
      net.gasMDPProj = net.relaxedGasProgram.certifiableSet ∧
      net.gasEMDPProj = net.relaxedGasProgram.certifiableSet ∧
      net.gasLDRProj = net.relaxedGasProgram.certifiableSet := by
  have hQ_conv : ConvexOn ℝ Set.univ net.relaxedGasProgram.obj := net.convexOn_surrLowerObj
  have hQ_diff : Differentiable ℝ net.relaxedGasProgram.obj := net.differentiable_surrLowerObj
  have hG_conv : ∀ j, ConvexOn ℝ Set.univ (net.relaxedGasProgram.ineqCon j) :=
    net.convexOn_gasIneqCon hω
  have hG_diff : ∀ j, Differentiable ℝ (net.relaxedGasProgram.ineqCon j) :=
    net.differentiable_gasIneqCon
  have hH_aff : ∀ x i, ∃ (L : NetworkState P C N →L[ℝ] ℝ) (c : ℝ),
      net.relaxedGasProgram.eqCon x i = fun y ↦ L y + c :=
    net.affine_gasEqCon
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [net.gasMPCCProj_eq_param]
    exact net.relaxedGasProgram.mpccProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff
  · rw [gasWDPProj, net.gasWDPProjEps_eq_param]
    exact net.relaxedGasProgram.wdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff
  · rw [gasMDPProj, net.gasMDPProjEps_eq_param]
    exact net.relaxedGasProgram.mdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff
  · rw [gasEMDPProj, net.gasEMDPProjEps_eq_param]
    exact net.relaxedGasProgram.emdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff
  · rw [gasLDRProj, net.gasLDRProjEps_eq_param]
    exact net.relaxedGasProgram.ldrProj_eq_certifiableSet hQ_diff hG_diff hH_aff

/-- Every certifiable pair lies in the relaxed bilevel feasible set. -/
theorem GasMarketNetwork.gas_certifiableSet_subset_bilevelRelaxedFeasibleSet
    (net : GasMarketNetwork N G D P C) :
    net.relaxedGasProgram.certifiableSet ⊆ net.bilevelRelaxedFeasibleSet := by
  rw [net.bilevelRelaxedFeasibleSet_eq]
  exact net.relaxedGasProgram.certifiableSet_subset_bilevelFeasibleSet

/-- **Unconditional exactness characterization**: `certifiableSet = bilevelRelaxedFeasibleSet`
holds if and only if every upper-feasible allocation admitting a follower minimizer admits a
zero-gap dual certificate. -/
theorem GasMarketNetwork.gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff
    (net : GasMarketNetwork N G D P C) :
    net.relaxedGasProgram.certifiableSet = net.bilevelRelaxedFeasibleSet ↔
      ∀ x ∈ net.upperFeasibleSet, (net.relaxedFollowerResponse x).Nonempty →
        x ∈ net.relaxedGasProgram.strongDualSet := by
  rw [net.bilevelRelaxedFeasibleSet_eq,
    net.relaxedGasProgram.certifiableSet_eq_bilevelFeasibleSet_iff]
  simp only [net.relaxedFollowerResponse_eq]
  rfl

/-- **Conditional strong-duality biconditional**: whenever `𝕊_{rel}(x)` is nonempty for every
`x ∈ 𝕏`, `certifiableSet = bilevelRelaxedFeasibleSet` holds if and only if `𝕏_D = 𝕏`. -/
theorem GasMarketNetwork.gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff_strongDualSet
    (net : GasMarketNetwork N G D P C)
    (hne : ∀ x ∈ net.upperFeasibleSet, (net.relaxedFollowerResponse x).Nonempty) :
    net.relaxedGasProgram.certifiableSet = net.bilevelRelaxedFeasibleSet ↔
      net.relaxedGasProgram.strongDualSet = net.upperFeasibleSet := by
  rw [net.bilevelRelaxedFeasibleSet_eq]
  refine net.relaxedGasProgram.certifiableSet_eq_bilevelFeasibleSet_iff_strongDualSet fun x hx ↦ ?_
  simpa only [← net.relaxedFollowerResponse_eq] using hne x hx

/-- **Three-term suboptimality bound (WDP)**: when all pipe resistances are nonnegative, every
`ε`-WDP feasible point certifies finiteness and nonnegativity of follower suboptimality, duality
gap, and multiplier suboptimality summing to at most `ε`. -/
theorem GasMarketNetwork.gas_three_term_suboptimality_of_wdpEps
    (net : GasMarketNetwork N G D P C) (hω : ∀ p : P, 0 ≤ net.resistance p)
    {ε : ℝ} {x : UpperAlloc G D} {y z : NetworkState P C N}
    {u : GasIneqIdx N P C → ℝ} {v : GasEqIdx N → ℝ}
    (h : net.IsGasWDPFeasibleEps ε x y z u v) :
    ∃ (φ dStar duv : ℝ),
      net.relaxedGasProgram.followerOptVal x = (φ : EReal) ∧
      net.relaxedGasProgram.dualOptVal x = (dStar : EReal) ∧
      net.relaxedGasProgram.dualFun x u v = (duv : EReal) ∧
      0 ≤ net.surrLowerObj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (net.surrLowerObj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  net.relaxedGasProgram.three_term_suboptimality_of_isWDPFeasibleEps
    net.convexOn_surrLowerObj net.differentiable_surrLowerObj (net.convexOn_gasIneqCon hω)
    net.differentiable_gasIneqCon net.affine_gasEqCon
    ((net.isGasWDPFeasibleEps_iff_param ε x y z u v).1 h)

/-- **Three-term suboptimality bound (MDP)**: when all pipe resistances are nonnegative, every
`ε`-MDP feasible point certifies finiteness and nonnegativity of follower suboptimality, duality
gap, and multiplier suboptimality summing to at most `ε`. -/
theorem GasMarketNetwork.gas_three_term_suboptimality_of_mdpEps
    (net : GasMarketNetwork N G D P C) (hω : ∀ p : P, 0 ≤ net.resistance p)
    {ε : ℝ} {x : UpperAlloc G D} {y z : NetworkState P C N}
    {u : GasIneqIdx N P C → ℝ} {v : GasEqIdx N → ℝ}
    (h : net.IsGasMDPFeasibleEps ε x y z u v) :
    ∃ (φ dStar duv : ℝ),
      net.relaxedGasProgram.followerOptVal x = (φ : EReal) ∧
      net.relaxedGasProgram.dualOptVal x = (dStar : EReal) ∧
      net.relaxedGasProgram.dualFun x u v = (duv : EReal) ∧
      0 ≤ net.surrLowerObj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (net.surrLowerObj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  net.relaxedGasProgram.three_term_suboptimality_of_isMDPFeasibleEps
    net.convexOn_surrLowerObj net.differentiable_surrLowerObj (net.convexOn_gasIneqCon hω)
    net.differentiable_gasIneqCon net.affine_gasEqCon
    ((net.isGasMDPFeasibleEps_iff_param ε x y z u v).1 h)

/-- **Three-term suboptimality bound (repaired eMDP)**: when all pipe resistances are nonnegative,
every repaired `ε`-eMDP feasible point certifies finiteness and nonnegativity of follower
suboptimality, duality gap, and multiplier suboptimality summing to at most `ε`. -/
theorem GasMarketNetwork.gas_three_term_suboptimality_of_emdpEps
    (net : GasMarketNetwork N G D P C) (hω : ∀ p : P, 0 ≤ net.resistance p)
    {ε : ℝ} {x : UpperAlloc G D} {y z : NetworkState P C N}
    {u : GasIneqIdx N P C → ℝ} {v : GasEqIdx N → ℝ}
    (h : net.IsGasEMDPFeasibleEps ε x y z u v) :
    ∃ (φ dStar duv : ℝ),
      net.relaxedGasProgram.followerOptVal x = (φ : EReal) ∧
      net.relaxedGasProgram.dualOptVal x = (dStar : EReal) ∧
      net.relaxedGasProgram.dualFun x u v = (duv : EReal) ∧
      0 ≤ net.surrLowerObj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (net.surrLowerObj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  net.relaxedGasProgram.three_term_suboptimality_of_isEMDPFeasibleEps
    net.convexOn_surrLowerObj net.differentiable_surrLowerObj (net.convexOn_gasIneqCon hω)
    net.differentiable_gasIneqCon net.affine_gasEqCon
    ((net.isGasEMDPFeasibleEps_iff_param ε x y z u v).1 h)

/-- **Three-term suboptimality bound (LDR)**: every `ε`-LDR feasible point certifies finiteness and
nonnegativity of follower suboptimality, duality gap, and multiplier suboptimality summing to at
most `ε`. -/
theorem GasMarketNetwork.gas_three_term_suboptimality_of_ldrEps
    (net : GasMarketNetwork N G D P C) {ε : ℝ}
    {x : UpperAlloc G D} {y : NetworkState P C N}
    {u : GasIneqIdx N P C → ℝ} {v : GasEqIdx N → ℝ}
    (h : net.IsGasLDRFeasibleEps ε x y u v) :
    ∃ (φ dStar duv : ℝ),
      net.relaxedGasProgram.followerOptVal x = (φ : EReal) ∧
      net.relaxedGasProgram.dualOptVal x = (dStar : EReal) ∧
      net.relaxedGasProgram.dualFun x u v = (duv : EReal) ∧
      0 ≤ net.surrLowerObj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (net.surrLowerObj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  net.relaxedGasProgram.three_term_suboptimality_of_isLDRFeasibleEps
    ((net.isGasLDRFeasibleEps_iff_param ε x y u v).1 h)

/-- **LDR lifting above duality gap**: if `x ∈ 𝕏`, `y ∈ 𝕊_{rel}(x)`, and `τ(x) < ε`, then `(x, y)`
lifts to a feasible point of `ε`-LDR. -/
theorem GasMarketNetwork.gas_ldr_lift_of_dualityGap_lt (net : GasMarketNetwork N G D P C)
    {x : UpperAlloc G D} {y : NetworkState P C N} {ε : ℝ}
    (hx : x ∈ net.upperFeasibleSet) (hy : y ∈ net.relaxedFollowerResponse x)
    (hgt : net.relaxedGasProgram.dualityGap x < (ε : EReal)) :
    (x, y) ∈ net.gasLDRProjEps ε := by
  rw [net.gasLDRProjEps_eq_param]
  rw [net.relaxedFollowerResponse_eq] at hy
  exact net.relaxedGasProgram.ldr_lift_of_dualityGap_lt hx hy hgt

/-- **No LDR lift below duality gap**: if `y ∈ 𝕊_{rel}(x)` and `ε < τ(x)`, then `(x, y)` admits no
lift to `ε`-LDR. -/
theorem GasMarketNetwork.gas_not_ldr_lift_of_lt_dualityGap (net : GasMarketNetwork N G D P C)
    {x : UpperAlloc G D} {y : NetworkState P C N} {ε : ℝ}
    (hy : y ∈ net.relaxedFollowerResponse x)
    (hlt : (ε : EReal) < net.relaxedGasProgram.dualityGap x) :
    (x, y) ∉ net.gasLDRProjEps ε := by
  rw [net.gasLDRProjEps_eq_param]
  rw [net.relaxedFollowerResponse_eq] at hy
  exact net.relaxedGasProgram.not_ldr_lift_of_lt_dualityGap hy hlt

/-- **LDR lifting at threshold `ε = τ(x)`**: if `x ∈ 𝕏`, `y ∈ 𝕊_{rel}(x)`, and `ε = τ(x)`, then
`(x, y)` lifts to `ε`-LDR if and only if the dual supremum `d*(x)` is attained. -/
theorem GasMarketNetwork.gas_ldr_lift_at_dualityGap_iff (net : GasMarketNetwork N G D P C)
    {x : UpperAlloc G D} {y : NetworkState P C N} {ε : ℝ}
    (hx : x ∈ net.upperFeasibleSet) (hy : y ∈ net.relaxedFollowerResponse x)
    (heq : (ε : EReal) = net.relaxedGasProgram.dualityGap x) :
    (x, y) ∈ net.gasLDRProjEps ε ↔
      ∃ (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ),
        (∀ j, 0 ≤ u j) ∧
          net.relaxedGasProgram.dualFun x u v = net.relaxedGasProgram.dualOptVal x := by
  rw [net.gasLDRProjEps_eq_param]
  rw [net.relaxedFollowerResponse_eq] at hy
  exact net.relaxedGasProgram.ldr_lift_at_dualityGap_iff hx hy heq

/-- **No WDP lift below duality gap**: when all pipe resistances are nonnegative, if
`y ∈ 𝕊_{rel}(x)` and `ε < τ(x)`, then `(x, y)` admits no lift to `ε`-WDP. -/
theorem GasMarketNetwork.gas_not_wdp_lift_of_lt_dualityGap (net : GasMarketNetwork N G D P C)
    (hω : ∀ p : P, 0 ≤ net.resistance p)
    {x : UpperAlloc G D} {y : NetworkState P C N} {ε : ℝ}
    (hy : y ∈ net.relaxedFollowerResponse x)
    (hlt : (ε : EReal) < net.relaxedGasProgram.dualityGap x) :
    (x, y) ∉ net.gasWDPProjEps ε := by
  rw [net.gasWDPProjEps_eq_param]
  rw [net.relaxedFollowerResponse_eq] at hy
  exact net.relaxedGasProgram.not_wdp_lift_of_lt_dualityGap net.convexOn_surrLowerObj
    net.differentiable_surrLowerObj (net.convexOn_gasIneqCon hω) net.differentiable_gasIneqCon
    net.affine_gasEqCon hy hlt

/-- **WDP lifting above duality gap under Lagrangian infimum attainment**: if `x ∈ 𝕏`,
`y ∈ 𝕊_{rel}(x)`, `τ(x) < ε`, and `d(x, u, v)` is attained at lifting multipliers, then `(x, y)`
lifts to `ε`-WDP. -/
theorem GasMarketNetwork.gas_wdp_lift_of_dualityGap_lt_of_attained
    (net : GasMarketNetwork N G D P C) {x : UpperAlloc G D} {y : NetworkState P C N} {ε : ℝ}
    (hx : x ∈ net.upperFeasibleSet) (hy : y ∈ net.relaxedFollowerResponse x)
    (hgt : net.relaxedGasProgram.dualityGap x < (ε : EReal))
    (hatt : ∀ (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ), (∀ j, 0 ≤ u j) →
      (net.surrLowerObj y : EReal) ≤ net.relaxedGasProgram.dualFun x u v + (ε : EReal) →
      ∃ z : NetworkState P C N,
        net.relaxedGasProgram.dualFun x u v = (net.relaxedGasProgram.lagrangian x z u v : EReal)) :
    (x, y) ∈ net.gasWDPProjEps ε := by
  rw [net.gasWDPProjEps_eq_param]
  rw [net.relaxedFollowerResponse_eq] at hy
  exact net.relaxedGasProgram.wdp_lift_of_dualityGap_lt_of_attained hx hy
    net.differentiable_surrLowerObj net.differentiable_gasIneqCon net.affine_gasEqCon hgt hatt

/-- **WDP lifting at threshold `ε = τ(x)` under Lagrangian infimum attainment**: when all pipe
resistances are nonnegative and `d(x, u, v)` is attained at dual-optimal multipliers, a `τ(x)`-WDP
lift exists if and only if `d*(x)` is attained. -/
theorem GasMarketNetwork.gas_wdp_lift_at_dualityGap_iff_of_attained
    (net : GasMarketNetwork N G D P C) (hω : ∀ p : P, 0 ≤ net.resistance p)
    {x : UpperAlloc G D} {y : NetworkState P C N} {ε : ℝ}
    (hx : x ∈ net.upperFeasibleSet) (hy : y ∈ net.relaxedFollowerResponse x)
    (heq : (ε : EReal) = net.relaxedGasProgram.dualityGap x)
    (hatt : ∀ (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ), (∀ j, 0 ≤ u j) →
      net.relaxedGasProgram.dualFun x u v = net.relaxedGasProgram.dualOptVal x →
      ∃ z : NetworkState P C N,
        net.relaxedGasProgram.dualFun x u v = (net.relaxedGasProgram.lagrangian x z u v : EReal)) :
    (x, y) ∈ net.gasWDPProjEps ε ↔
      ∃ (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ),
        (∀ j, 0 ≤ u j) ∧
          net.relaxedGasProgram.dualFun x u v = net.relaxedGasProgram.dualOptVal x := by
  rw [net.gasWDPProjEps_eq_param]
  rw [net.relaxedFollowerResponse_eq] at hy
  exact net.relaxedGasProgram.wdp_lift_at_dualityGap_iff_of_attained hx hy
    net.convexOn_surrLowerObj net.differentiable_surrLowerObj (net.convexOn_gasIneqCon hω)
    net.differentiable_gasIneqCon net.affine_gasEqCon heq hatt

/-- **Exact lifting at strong-duality allocations**: whenever
`x ∈ net.relaxedGasProgram.strongDualSet` and `y ∈ net.relaxedFollowerResponse x`, `(x, y)` lifts
to MPCC and to all four `ε`-relaxed gas formulations for every `ε ≥ 0`. -/
theorem GasMarketNetwork.gas_exact_lifts_of_mem_relaxedStrongDualSet
    (net : GasMarketNetwork N G D P C)
    {x : UpperAlloc G D} {y : NetworkState P C N}
    (hx : x ∈ net.relaxedGasProgram.strongDualSet) (hy : y ∈ net.relaxedFollowerResponse x) :
    (x, y) ∈ net.gasMPCCProj ∧ ∀ ε : ℝ, 0 ≤ ε →
      (x, y) ∈ net.gasWDPProjEps ε ∧ (x, y) ∈ net.gasMDPProjEps ε ∧
        (x, y) ∈ net.gasEMDPProjEps ε ∧ (x, y) ∈ net.gasLDRProjEps ε := by
  rw [net.relaxedFollowerResponse_eq] at hy
  obtain ⟨hmpcc, hrest⟩ := net.relaxedGasProgram.exact_lifts_of_mem_strongDualSet hx hy
    net.differentiable_surrLowerObj net.differentiable_gasIneqCon net.affine_gasEqCon
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rwa [net.gasMPCCProj_eq_param]
  · obtain ⟨h1, h2, h3, h4⟩ := hrest ε hε
    rw [net.gasWDPProjEps_eq_param, net.gasMDPProjEps_eq_param,
      net.gasEMDPProjEps_eq_param, net.gasLDRProjEps_eq_param]
    exact ⟨h1, h2, h3, h4⟩

end GasEquivalenceTheorems

/-! ### 3. Three-Node Strong-Duality Witnesses -/

section Witnesses

private lemma sum_gasIneqIdx {N P C : Type*} [Fintype N] [Fintype P] [Fintype C]
    (f : GasIneqIdx N P C → ℝ) :
    (∑ j, f j) = (∑ p, f (.weymouthLower p)) + (∑ p, f (.weymouthUpper p)) +
      (∑ e, f (.flowNonneg e)) + (∑ e, f (.flowCap e)) + (∑ n, f (.pressMin n)) +
      (∑ n, f (.pressMax n)) + (∑ c, f (.compMin c)) + (∑ c, f (.compMax c)) := by
  have h := Fintype.sum_equiv (gasIneqIdxEquiv N P C).symm
    (fun s ↦ f ((gasIneqIdxEquiv N P C).symm s)) f (fun _ ↦ rfl)
  rw [← h]
  simp only [Fintype.sum_sum_type]
  have h1 (p : P) : (gasIneqIdxEquiv N P C).symm (Sum.inl p) = .weymouthLower p := rfl
  have h2 (p : P) : (gasIneqIdxEquiv N P C).symm (Sum.inr (Sum.inl p)) = .weymouthUpper p := rfl
  have h3 (e : P ⊕ C) :
      (gasIneqIdxEquiv N P C).symm (Sum.inr (Sum.inr (Sum.inl e))) = .flowNonneg e := rfl
  have h4 (e : P ⊕ C) :
      (gasIneqIdxEquiv N P C).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) = .flowCap e := rfl
  have h5 (n : N) :
      (gasIneqIdxEquiv N P C).symm
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))) = .pressMin n := rfl
  have h6 (n : N) :
      (gasIneqIdxEquiv N P C).symm
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))) = .pressMax n := rfl
  have h7 (c : C) :
      (gasIneqIdxEquiv N P C).symm
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))) = .compMin c :=
    rfl
  have h8 (c : C) :
      (gasIneqIdxEquiv N P C).symm
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))))) = .compMax c :=
    rfl
  simp only [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma threeNodeGasNetwork_inc_apply (f : Fin 1 ⊕ Fin 1 → ℝ) :
    (threeNodeGasNetwork.incidenceMatrix *ᵥ f) 0 = f (Sum.inr 0) ∧
    (threeNodeGasNetwork.incidenceMatrix *ᵥ f) 1 = f (Sum.inl 0) - f (Sum.inr 0) ∧
    (threeNodeGasNetwork.incidenceMatrix *ᵥ f) 2 = -(f (Sum.inl 0)) := by
  have hps : threeNodeGasNetwork.pipeSrc 0 = 1 := rfl
  have hpd : threeNodeGasNetwork.pipeDst 0 = 2 := rfl
  have hcs : threeNodeGasNetwork.compSrc 0 = 0 := rfl
  have hcd : threeNodeGasNetwork.compDst 0 = 1 := rfl
  simp only [GasMarketNetwork.incidenceMatrix_def, GasMarketNetwork.edgeSrc_inl,
    GasMarketNetwork.edgeSrc_inr, GasMarketNetwork.edgeDst_inl, GasMarketNetwork.edgeDst_inr,
    mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hps, hpd, hcs, hcd]
  refine ⟨by simp, by simp [sub_eq_add_neg], by simp⟩

private lemma threeNodeGasNetwork_prod_cons (x : UpperAlloc (Fin 1) (Fin 1)) :
    (threeNodeGasNetwork.prodPlacementMatrix *ᵥ x.1) 0 = x.1 0 ∧
    (threeNodeGasNetwork.prodPlacementMatrix *ᵥ x.1) 1 = 0 ∧
    (threeNodeGasNetwork.prodPlacementMatrix *ᵥ x.1) 2 = 0 ∧
    (threeNodeGasNetwork.consPlacementMatrix *ᵥ x.2) 0 = 0 ∧
    (threeNodeGasNetwork.consPlacementMatrix *ᵥ x.2) 1 = 0 ∧
    (threeNodeGasNetwork.consPlacementMatrix *ᵥ x.2) 2 = x.2 0 := by
  have hp : threeNodeGasNetwork.prodNode 0 = 0 := rfl
  have hc : threeNodeGasNetwork.consNode 0 = 2 := rfl
  simp only [GasMarketNetwork.prodPlacementMatrix_def, GasMarketNetwork.consPlacementMatrix_def,
    mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp, hc]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Active non-vacuity witness on `threeNodeGasNetwork`: at `x = (2, 2)`, the optimal relaxed
network state `y* = (2, 2, (4, 5, 1))` attains positive surrogate compressor work `Q(y*) = 1 > 0`
with zero duality gap (`x ∈ strongDualSet`) and simultaneous membership in all five single-level
formulations. -/
theorem threeNodeGasNetwork_strongDual_witness :
    let x : UpperAlloc (Fin 1) (Fin 1) := (fun _ ↦ 2, fun _ ↦ 2)
    let yStar : NetworkState (Fin 1) (Fin 1) (Fin 3) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 2), WithLp.toLp 2 ![4, 5, 1])
    0 < threeNodeGasNetwork.surrLowerObj yStar ∧
      x ∈ threeNodeGasNetwork.relaxedGasProgram.strongDualSet ∧
      yStar ∈ threeNodeGasNetwork.relaxedFollowerResponse x ∧
      (x, yStar) ∈ threeNodeGasNetwork.gasMPCCProj ∧
      (x, yStar) ∈ threeNodeGasNetwork.gasWDPProj ∧
      (x, yStar) ∈ threeNodeGasNetwork.gasMDPProj ∧
      (x, yStar) ∈ threeNodeGasNetwork.gasEMDPProj ∧
      (x, yStar) ∈ threeNodeGasNetwork.gasLDRProj := by
  intro x yStar
  have hposQ : 0 < threeNodeGasNetwork.surrLowerObj yStar := by
    rw [GasMarketNetwork.surrLowerObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change 0 < (1 : ℝ) * ((5 : ℝ) - 4)
    norm_num
  have hQ_val : threeNodeGasNetwork.surrLowerObj yStar = 1 := by
    rw [GasMarketNetwork.surrLowerObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (1 : ℝ) * ((5 : ℝ) - 4) = 1
    norm_num
  have hy_feas : threeNodeGasNetwork.IsRelaxedNetworkFeasible x yStar := by
    refine ⟨threeNodeGasNetwork_feasible.2.1.1, fun p ↦ ?_, fun c ↦ ?_, rfl,
        fun _ ↦ ?_, fun _ ↦ ?_, fun n ↦ ?_⟩
    · fin_cases p
      change (1 : ℝ) * 2 ^ 2 ≤ 5 - 1 ∧ (5 : ℝ) - 1 ≤ 1 * 5 * 2
      norm_num
    · fin_cases c
      change (4 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 3 * 4
      norm_num
    · change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5; norm_num
    · change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5; norm_num
    · fin_cases n <;>
        [change (1 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 16;
         change (1 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 16;
         change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 16] <;> norm_num
  have hy_resp : yStar ∈ threeNodeGasNetwork.relaxedFollowerResponse x := by
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    have hbal2 := congrFun hy'.1 2
    rcases threeNodeGasNetwork_inc_apply y'.fst with ⟨_, _, hinc2⟩
    rcases threeNodeGasNetwork_prod_cons x with ⟨_, _, hp2, _, _, hc2⟩
    have hfp : y'.fst (Sum.inl 0) = 2 := by
      change (threeNodeGasNetwork.incidenceMatrix *ᵥ y'.fst) 2 =
        (threeNodeGasNetwork.prodPlacementMatrix *ᵥ x.1) 2 -
          (threeNodeGasNetwork.consPlacementMatrix *ᵥ x.2) 2 at hbal2
      rw [hinc2, hp2, hc2] at hbal2
      change -(y'.fst (Sum.inl 0)) = 0 - 2 at hbal2
      linarith
    have hweym := (hy'.2.1 0).1
    have hpr2 := (hy'.2.2.2.2.2.2 2).1
    have hslack := hy'.2.2.2.1
    have hres : threeNodeGasNetwork.resistance 0 = 1 := rfl
    have hsrc : threeNodeGasNetwork.pipeSrc 0 = 1 := rfl
    have hdst : threeNodeGasNetwork.pipeDst 0 = 2 := rfl
    have hsl : threeNodeGasNetwork.slackNode = 0 := rfl
    have hsk : threeNodeGasNetwork.slackSqPressure = 4 := rfl
    have hmin2 : threeNodeGasNetwork.sqPressMin 2 = 1 := rfl
    rw [hres, hfp, hsrc, hdst] at hweym
    rw [hmin2] at hpr2
    rw [hsl, hsk] at hslack
    rw [hQ_val, GasMarketNetwork.surrLowerObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hs : threeNodeGasNetwork.surrScale = 1 := rfl
    have hcs : threeNodeGasNetwork.compSrc 0 = 0 := rfl
    have hcd : threeNodeGasNetwork.compDst 0 = 1 := rfl
    rw [hs, hcs, hcd, hslack]
    linarith
  have hopt_val : threeNodeGasNetwork.relaxedGasProgram.followerOptVal x = (1 : EReal) := by
    have h := ((threeNodeGasNetwork.relaxedGasProgram.mem_followerResponse_iff_followerOptVal_eq).1
      ((threeNodeGasNetwork.relaxedFollowerResponse_eq x).symm ▸ hy_resp)).2.symm
    have hobj : threeNodeGasNetwork.relaxedGasProgram.obj yStar = 1 := hQ_val
    rwa [hobj] at h
  let u : GasIneqIdx (Fin 3) (Fin 1) (Fin 1) → ℝ := fun j ↦ match j with
    | .weymouthLower _ => 1
    | .pressMin 2 => 1
    | _ => 0
  let v : GasEqIdx (Fin 3) → ℝ := fun i ↦ match i with
    | Sum.inl 0 => -4
    | Sum.inl 1 => -4
    | Sum.inl 2 => 0
    | Sum.inr () => 1
  have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ by
    rcases j with p | p | e | e | n | n | c | c
    · norm_num [u]
    · norm_num [u]
    · norm_num [u]
    · norm_num [u]
    · fin_cases n <;> norm_num [u]
    · norm_num [u]
    · norm_num [u]
    · norm_num [u]
  have hlag_eq (z : NetworkState (Fin 1) (Fin 1) (Fin 3)) :
      threeNodeGasNetwork.relaxedGasProgram.lagrangian x z u v =
        (z.fst (Sum.inl 0) - 2) ^ 2 + 1 := by
    rw [ParamProgram.lagrangian_apply]
    change threeNodeGasNetwork.surrLowerObj z +
      (∑ j, u j * threeNodeGasNetwork.gasIneqCon j z) +
      (∑ i, v i * threeNodeGasNetwork.gasEqCon x i z) = (z.fst (Sum.inl 0) - 2) ^ 2 + 1
    rw [sum_gasIneqIdx]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_three]
    rw [show (default : Unit) = () from rfl]
    rcases threeNodeGasNetwork_inc_apply z.fst with ⟨hi0, hi1, hi2⟩
    rcases threeNodeGasNetwork_prod_cons x with ⟨hp0, hp1, hp2, hc0, hc1, hc2⟩
    simp only [GasMarketNetwork.surrLowerObj_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, GasMarketNetwork.gasIneqCon_weymouthLower,
      GasMarketNetwork.gasIneqCon_weymouthUpper, GasMarketNetwork.gasIneqCon_flowNonneg,
      GasMarketNetwork.gasIneqCon_flowCap, GasMarketNetwork.gasIneqCon_pressMin,
      GasMarketNetwork.gasIneqCon_pressMax, GasMarketNetwork.gasIneqCon_compMin,
      GasMarketNetwork.gasIneqCon_compMax, GasMarketNetwork.gasEqCon_inl,
      GasMarketNetwork.gasEqCon_inr, Pi.add_apply, Pi.sub_apply, hi0, hi1, hi2,
      hp0, hp1, hp2, hc0, hc1, hc2]
    have hu_p0 : u (.pressMin 0) = 0 := rfl
    have hu_p1 : u (.pressMin 1) = 0 := rfl
    have hu_p2 : u (.pressMin 2) = 1 := rfl
    have hs : threeNodeGasNetwork.surrScale = 1 := rfl
    have hcs : threeNodeGasNetwork.compSrc 0 = 0 := rfl
    have hcd : threeNodeGasNetwork.compDst 0 = 1 := rfl
    have hres : threeNodeGasNetwork.resistance 0 = 1 := rfl
    have hps : threeNodeGasNetwork.pipeSrc 0 = 1 := rfl
    have hpd : threeNodeGasNetwork.pipeDst 0 = 2 := rfl
    have hmin2 : threeNodeGasNetwork.sqPressMin 2 = 1 := rfl
    have hsl : threeNodeGasNetwork.slackNode = 0 := rfl
    have hsk : threeNodeGasNetwork.slackSqPressure = 4 := rfl
    rw [hu_p0, hu_p1, hu_p2]
    dsimp only [u, v]
    rw [hs, hcs, hcd, hres, hps, hpd, hmin2, hsl, hsk]
    simp only [zero_mul, one_mul, add_zero, zero_add]
    have hx0 : x.1 0 = 2 := rfl
    rw [hx0]
    ring
  have hdual_eq : threeNodeGasNetwork.relaxedGasProgram.dualFun x u v = (1 : EReal) := by
    refine le_antisymm ?_ ((threeNodeGasNetwork.relaxedGasProgram.le_dualFun_iff).2 fun z ↦
        EReal.coe_le_coe_iff.2 ?_)
    · refine (threeNodeGasNetwork.relaxedGasProgram.dualFun_le_lagrangian x yStar u v).trans
        (EReal.coe_le_coe_iff.2 ?_)
      rw [hlag_eq yStar]
      change ((2 : ℝ) - 2) ^ 2 + 1 ≤ 1
      norm_num
    · rw [hlag_eq z]
      nlinarith [sq_nonneg (z.fst (Sum.inl 0) - 2)]
  have hx_sd : x ∈ threeNodeGasNetwork.relaxedGasProgram.strongDualSet :=
    ⟨threeNodeGasNetwork_feasible.1, u, v, hu_nn, hdual_eq.trans hopt_val.symm⟩
  obtain ⟨hmpcc, hrest⟩ := threeNodeGasNetwork.gas_exact_lifts_of_mem_relaxedStrongDualSet
    hx_sd hy_resp
  obtain ⟨hwdp, hmdp, hemdp, hldr⟩ := hrest 0 le_rfl
  exact ⟨hposQ, hx_sd, hy_resp, hmpcc, hwdp, hmdp, hemdp, hldr⟩

/-- Three-node network with capacities `2` and `slackSqPressure = 5` on which every upper-feasible
allocation `x ∈ 𝕏` admits a nonempty relaxed follower response and zero duality gap (`𝕏_D = 𝕏`).
-/
noncomputable def threeNodeCompleteStrongDualNet :
    GasMarketNetwork (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  prodNode := fun _ ↦ 0
  consNode := fun _ ↦ 2
  pipeSrc := fun _ ↦ 1
  pipeDst := fun _ ↦ 2
  resistance := fun _ ↦ 1
  pipeCap := fun _ ↦ 2
  compSrc := fun _ ↦ 0
  compDst := fun _ ↦ 1
  compCap := fun _ ↦ 2
  compRatioMax := 3
  slackNode := 0
  slackSqPressure := 5
  prodMin := fun _ ↦ 0
  prodMax := fun _ ↦ 2
  consMin := fun _ ↦ 0
  consMax := fun _ ↦ 2
  sqPressMin := fun _ ↦ 1
  sqPressMax := fun _ ↦ 16
  prodCost := fun _ g ↦ 2 * g
  consVal := fun _ d ↦ 5 * d
  tariffParam := 0.05
  tariffRate := 1
  elecRate := 1
  isotropicExp := 1 / 4
  surrScale := 1

private lemma threeNodeCompleteStrongDualNet_inc_apply (f : Fin 1 ⊕ Fin 1 → ℝ) :
    (threeNodeCompleteStrongDualNet.incidenceMatrix *ᵥ f) 0 = f (Sum.inr 0) ∧
    (threeNodeCompleteStrongDualNet.incidenceMatrix *ᵥ f) 1 = f (Sum.inl 0) - f (Sum.inr 0) ∧
    (threeNodeCompleteStrongDualNet.incidenceMatrix *ᵥ f) 2 = -(f (Sum.inl 0)) := by
  have hps : threeNodeCompleteStrongDualNet.pipeSrc 0 = 1 := rfl
  have hpd : threeNodeCompleteStrongDualNet.pipeDst 0 = 2 := rfl
  have hcs : threeNodeCompleteStrongDualNet.compSrc 0 = 0 := rfl
  have hcd : threeNodeCompleteStrongDualNet.compDst 0 = 1 := rfl
  simp only [GasMarketNetwork.incidenceMatrix_def, GasMarketNetwork.edgeSrc_inl,
    GasMarketNetwork.edgeSrc_inr, GasMarketNetwork.edgeDst_inl, GasMarketNetwork.edgeDst_inr,
    mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hps, hpd, hcs, hcd]
  refine ⟨by simp, by simp [sub_eq_add_neg], by simp⟩

private lemma threeNodeCompleteStrongDualNet_prod_cons (x : UpperAlloc (Fin 1) (Fin 1)) :
    (threeNodeCompleteStrongDualNet.prodPlacementMatrix *ᵥ x.1) 0 = x.1 0 ∧
    (threeNodeCompleteStrongDualNet.prodPlacementMatrix *ᵥ x.1) 1 = 0 ∧
    (threeNodeCompleteStrongDualNet.prodPlacementMatrix *ᵥ x.1) 2 = 0 ∧
    (threeNodeCompleteStrongDualNet.consPlacementMatrix *ᵥ x.2) 0 = 0 ∧
    (threeNodeCompleteStrongDualNet.consPlacementMatrix *ᵥ x.2) 1 = 0 ∧
    (threeNodeCompleteStrongDualNet.consPlacementMatrix *ᵥ x.2) 2 = x.2 0 := by
  have hp : threeNodeCompleteStrongDualNet.prodNode 0 = 0 := rfl
  have hc : threeNodeCompleteStrongDualNet.consNode 0 = 2 := rfl
  simp only [GasMarketNetwork.prodPlacementMatrix_def, GasMarketNetwork.consPlacementMatrix_def,
    mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp, hc]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

private lemma funext_fin3 {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext fun n ↦ match n with | 0 => h0 | 1 => h1 | 2 => h2

/-- Full-domain strong-duality realization on `threeNodeCompleteStrongDualNet`: `𝕊_{rel}(x)` is
nonempty for every `x ∈ 𝕏`, `𝕏_D = 𝕏`, and all five single-level projections equal the full
relaxed bilevel feasible set. -/
theorem threeNodeCompleteStrongDualNet_exact_eq :
    (∀ x ∈ threeNodeCompleteStrongDualNet.upperFeasibleSet,
      (threeNodeCompleteStrongDualNet.relaxedFollowerResponse x).Nonempty) ∧
    threeNodeCompleteStrongDualNet.relaxedGasProgram.strongDualSet =
      threeNodeCompleteStrongDualNet.upperFeasibleSet ∧
    threeNodeCompleteStrongDualNet.relaxedGasProgram.certifiableSet =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet ∧
    threeNodeCompleteStrongDualNet.gasMPCCProj =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet ∧
    threeNodeCompleteStrongDualNet.gasWDPProj =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet ∧
    threeNodeCompleteStrongDualNet.gasMDPProj =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet ∧
    threeNodeCompleteStrongDualNet.gasEMDPProj =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet ∧
    threeNodeCompleteStrongDualNet.gasLDRProj =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet := by
  have hne : ∀ x ∈ threeNodeCompleteStrongDualNet.upperFeasibleSet,
      (threeNodeCompleteStrongDualNet.relaxedFollowerResponse x).Nonempty := by
    intro x hx
    rcases (threeNodeCompleteStrongDualNet.isUpperFeasible_iff x).1 hx with ⟨hg, _, hbal⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hbal
    have hq_eq : x.1 0 = x.2 0 := sub_eq_zero.1 hbal
    have hq_bounds : 0 ≤ x.1 0 ∧ x.1 0 ≤ 2 := hg 0
    set q : ℝ := x.1 0
    let yq : NetworkState (Fin 1) (Fin 1) (Fin 3) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ q), WithLp.toLp 2 ![5, 5, 5 - q ^ 2])
    have hyq_feas : threeNodeCompleteStrongDualNet.IsRelaxedNetworkFeasible x yq := by
      refine ⟨?_, fun p ↦ ?_, fun c ↦ ?_, rfl, fun _ ↦ hq_bounds, fun _ ↦ hq_bounds,
          fun n ↦ ?_⟩
      · refine funext_fin3 ?_ ?_ ?_
        · rcases threeNodeCompleteStrongDualNet_inc_apply yq.fst with ⟨hi0, _, _⟩
          rcases threeNodeCompleteStrongDualNet_prod_cons x with ⟨hp0, _, _, hc0, _, _⟩
          simp only [Pi.sub_apply]; rw [hi0, hp0, hc0]; change q = q - 0; ring
        · rcases threeNodeCompleteStrongDualNet_inc_apply yq.fst with ⟨_, hi1, _⟩
          rcases threeNodeCompleteStrongDualNet_prod_cons x with ⟨_, hp1, _, _, hc1, _⟩
          simp only [Pi.sub_apply]; rw [hi1, hp1, hc1]; change q - q = 0 - 0; ring
        · rcases threeNodeCompleteStrongDualNet_inc_apply yq.fst with ⟨_, _, hi2⟩
          rcases threeNodeCompleteStrongDualNet_prod_cons x with ⟨_, _, hp2, _, _, hc2⟩
          simp only [Pi.sub_apply]; rw [hi2, hp2, hc2]; change -q = 0 - x.2 0; rw [hq_eq]; ring
      · fin_cases p
        change 1 * q ^ 2 ≤ (5 : ℝ) - (5 - q ^ 2) ∧ (5 : ℝ) - (5 - q ^ 2) ≤ 1 * 2 * q
        refine ⟨by linarith, ?_⟩
        nlinarith [hq_bounds.1, hq_bounds.2]
      · fin_cases c
        change (5 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 3 * 5
        norm_num
      · fin_cases n
        · change (1 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 16; norm_num
        · change (1 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 16; norm_num
        · change (1 : ℝ) ≤ 5 - q ^ 2 ∧ 5 - q ^ 2 ≤ 16
          have hqsq : q ^ 2 ≤ 4 := by nlinarith [hq_bounds.1, hq_bounds.2]
          exact ⟨by linarith, by linarith [sq_nonneg q]⟩
    have hyq_resp : yq ∈ threeNodeCompleteStrongDualNet.relaxedFollowerResponse x := by
      refine ⟨hyq_feas, fun y' hy' ↦ ?_⟩
      have hQ0 : threeNodeCompleteStrongDualNet.surrLowerObj yq = 0 := by
        rw [GasMarketNetwork.surrLowerObj_def]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        change (1 : ℝ) * ((5 : ℝ) - 5) = 0; ring
      rw [hQ0, GasMarketNetwork.surrLowerObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hs : threeNodeCompleteStrongDualNet.surrScale = 1 := rfl
      have hc := (hy'.2.2.1 0).1
      rw [hs]; linarith
    exact ⟨yq, hyq_resp⟩
  have hsd : threeNodeCompleteStrongDualNet.relaxedGasProgram.strongDualSet =
      threeNodeCompleteStrongDualNet.upperFeasibleSet := by
    refine subset_antisymm (fun _ hx ↦ hx.1) fun x hx ↦ ?_
    obtain ⟨yq, hyq_resp⟩ := hne x hx
    have hQ0 : threeNodeCompleteStrongDualNet.surrLowerObj yq = 0 := by
      have hs : threeNodeCompleteStrongDualNet.surrScale = 1 := rfl
      have hc := (hyq_resp.1.2.2.1 0).1
      have h5 : threeNodeCompleteStrongDualNet.surrLowerObj
          (WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ x.1 0),
            WithLp.toLp 2 ![5, 5, 5 - (x.1 0) ^ 2])) = 0 := by
        rw [GasMarketNetwork.surrLowerObj_def]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        change (1 : ℝ) * ((5 : ℝ) - 5) = 0; ring
      rcases (threeNodeCompleteStrongDualNet.isUpperFeasible_iff x).1 hx with ⟨hg, _, hbal⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hbal
      have hq_eq : x.1 0 = x.2 0 := sub_eq_zero.1 hbal
      have hq_bounds : 0 ≤ x.1 0 ∧ x.1 0 ≤ 2 := hg 0
      set y0 : NetworkState (Fin 1) (Fin 1) (Fin 3) :=
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ x.1 0),
          WithLp.toLp 2 ![5, 5, 5 - (x.1 0) ^ 2])
      have hy0_feas : threeNodeCompleteStrongDualNet.IsRelaxedNetworkFeasible x y0 := by
        refine ⟨?_, fun p ↦ ?_, fun c ↦ ?_, rfl, fun _ ↦ hq_bounds, fun _ ↦ hq_bounds,
            fun n ↦ ?_⟩
        · refine funext_fin3 ?_ ?_ ?_
          · rcases threeNodeCompleteStrongDualNet_inc_apply y0.fst with ⟨hi0, _, _⟩
            rcases threeNodeCompleteStrongDualNet_prod_cons x with ⟨hp0, _, _, hc0, _, _⟩
            simp only [Pi.sub_apply]; rw [hi0, hp0, hc0]; change x.1 0 = x.1 0 - 0; ring
          · rcases threeNodeCompleteStrongDualNet_inc_apply y0.fst with ⟨_, hi1, _⟩
            rcases threeNodeCompleteStrongDualNet_prod_cons x with ⟨_, hp1, _, _, hc1, _⟩
            simp only [Pi.sub_apply]; rw [hi1, hp1, hc1]; change x.1 0 - x.1 0 = 0 - 0; ring
          · rcases threeNodeCompleteStrongDualNet_inc_apply y0.fst with ⟨_, _, hi2⟩
            rcases threeNodeCompleteStrongDualNet_prod_cons x with ⟨_, _, hp2, _, _, hc2⟩
            simp only [Pi.sub_apply]
            rw [hi2, hp2, hc2]; change -(x.1 0) = 0 - x.2 0; rw [hq_eq]; ring
        · fin_cases p
          change 1 * (x.1 0) ^ 2 ≤ (5 : ℝ) - (5 - (x.1 0) ^ 2) ∧
            (5 : ℝ) - (5 - (x.1 0) ^ 2) ≤ 1 * 2 * x.1 0
          refine ⟨by linarith, ?_⟩
          nlinarith [hq_bounds.1, hq_bounds.2]
        · fin_cases c; change (5 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 3 * 5; norm_num
        · fin_cases n
          · change (1 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 16; norm_num
          · change (1 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 16; norm_num
          · change (1 : ℝ) ≤ 5 - (x.1 0) ^ 2 ∧ 5 - (x.1 0) ^ 2 ≤ 16
            have hqsq : (x.1 0) ^ 2 ≤ 4 := by nlinarith [hq_bounds.1, hq_bounds.2]
            exact ⟨by linarith, by linarith [sq_nonneg (x.1 0)]⟩
      have hle0 := hyq_resp.2 y0 hy0_feas
      rw [h5] at hle0
      have h1 : threeNodeCompleteStrongDualNet.surrLowerObj yq ≤ 0 := hle0
      rw [GasMarketNetwork.surrLowerObj_def, hs] at h1 ⊢
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 ⊢
      linarith
    have hopt_val : threeNodeCompleteStrongDualNet.relaxedGasProgram.followerOptVal x =
        (0 : EReal) := by
      have h :=
        ((ParamProgram.mem_followerResponse_iff_followerOptVal_eq
            threeNodeCompleteStrongDualNet.relaxedGasProgram).1
          ((threeNodeCompleteStrongDualNet.relaxedFollowerResponse_eq x).symm ▸ hyq_resp)).2.symm
      have hobj : threeNodeCompleteStrongDualNet.relaxedGasProgram.obj yq = 0 := hQ0
      rwa [hobj] at h
    let u : GasIneqIdx (Fin 3) (Fin 1) (Fin 1) → ℝ := fun j ↦ match j with
      | .compMin _ => 1
      | _ => 0
    have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ by
      rcases j with p | p | e | e | n | n | c | c <;> norm_num [u]
    have hlag0 (z : NetworkState (Fin 1) (Fin 1) (Fin 3)) :
        threeNodeCompleteStrongDualNet.relaxedGasProgram.lagrangian x z u 0 = 0 := by
      rw [ParamProgram.lagrangian_apply]
      change threeNodeCompleteStrongDualNet.surrLowerObj z +
        (∑ j, u j * threeNodeCompleteStrongDualNet.gasIneqCon j z) +
        (∑ i, (0 : GasEqIdx (Fin 3) → ℝ) i * threeNodeCompleteStrongDualNet.gasEqCon x i z) = 0
      rw [sum_gasIneqIdx]
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Fin.sum_univ_three, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      simp only [GasMarketNetwork.surrLowerObj_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, GasMarketNetwork.gasIneqCon_compMin]
      dsimp only [u]
      simp only [zero_mul, zero_add, add_zero, one_mul]
      change (1 : ℝ) * (z.snd 1 - z.snd 0) + (z.snd 0 - z.snd 1) = 0
      ring
    have hdual0 : threeNodeCompleteStrongDualNet.relaxedGasProgram.dualFun x u 0 = (0 : EReal) := by
      refine le_antisymm ?_ ((threeNodeCompleteStrongDualNet.relaxedGasProgram.le_dualFun_iff).2
          fun z ↦ EReal.coe_le_coe_iff.2 (by rw [hlag0 z]))
      have hle := threeNodeCompleteStrongDualNet.relaxedGasProgram.dualFun_le_lagrangian x 0 u 0
      rw [hlag0 0] at hle
      exact hle
    exact ⟨hx, u, 0, hu_nn, hdual0.trans hopt_val.symm⟩
  have hcert : threeNodeCompleteStrongDualNet.relaxedGasProgram.certifiableSet =
      threeNodeCompleteStrongDualNet.bilevelRelaxedFeasibleSet :=
    (GasMarketNetwork.gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff_strongDualSet
      threeNodeCompleteStrongDualNet hne).2 hsd
  obtain ⟨hmpcc, hwdp, hmdp, hemdp, hldr⟩ :=
    threeNodeCompleteStrongDualNet.gas_five_formulations_proj_eq_certifiableSet
      (fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num)
  exact ⟨hne, hsd, hcert, hmpcc.trans hcert, hwdp.trans hcert, hmdp.trans hcert,
    hemdp.trans hcert, hldr.trans hcert⟩

end Witnesses

/-! ### 4. Compiling Source Discrepancy Counterexamples -/

section SourceErrata

/-- Literal printed extended Mond–Weir predicate imposing `v_i H_i(x, z) = 0` only over nodal
indices `i : N` and omitting the slack-node pressure equality component `v_{slack} (Π_s^z - K) = 0`.
-/
noncomputable def GasMarketNetwork.IsPrintedEMDPFeasibleEps {N G D P C : Type*}
    [Fintype G] [Fintype D] [Fintype P] [Fintype C] [Fintype N]
    (net : GasMarketNetwork N G D P C) (ε : ℝ) (x : UpperAlloc G D)
    (y z : NetworkState P C N) (u : GasIneqIdx N P C → ℝ) (v : GasEqIdx N → ℝ) : Prop :=
  net.IsUpperFeasible x ∧ net.IsRelaxedNetworkFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    ∇ (fun w ↦ net.relaxedGasProgram.lagrangian x w u v) z = 0 ∧
    net.surrLowerObj y - net.surrLowerObj z ≤ ε ∧
    (∀ j, 0 ≤ u j * net.gasIneqCon j z) ∧
    (∀ i : N, v (Sum.inl i) * net.gasEqCon x (Sum.inl i) z = 0)

/-- Genuine two-node gas network (`0 →c 1` compressor and `1 →p 0` pipe, all parameters strictly
positive) refuting exactness of `IsPrintedEMDPFeasibleEps` when the slack-node equality
complementarity term is omitted. -/
noncomputable def erratum1GasNetwork :
    GasMarketNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  prodNode := fun _ ↦ 0
  consNode := fun _ ↦ 1
  pipeSrc := fun _ ↦ 1
  pipeDst := fun _ ↦ 0
  resistance := fun _ ↦ 1
  pipeCap := fun _ ↦ 2
  compSrc := fun _ ↦ 0
  compDst := fun _ ↦ 1
  compCap := fun _ ↦ 2
  compRatioMax := 2
  slackNode := 0
  slackSqPressure := 1
  prodMin := fun _ ↦ 0
  prodMax := fun _ ↦ 2
  consMin := fun _ ↦ 0
  consMax := fun _ ↦ 2
  sqPressMin := fun _ ↦ 1
  sqPressMax := fun _ ↦ 4
  prodCost := fun _ g ↦ g
  consVal := fun _ d ↦ 2 * d
  tariffParam := 0
  tariffRate := 1
  elecRate := 1
  isotropicExp := 1 / 4
  surrScale := 1

private lemma erratum1GasNetwork_inc_apply (f : Fin 1 ⊕ Fin 1 → ℝ) :
    (erratum1GasNetwork.incidenceMatrix *ᵥ f) 0 = f (Sum.inr 0) - f (Sum.inl 0) ∧
    (erratum1GasNetwork.incidenceMatrix *ᵥ f) 1 = f (Sum.inl 0) - f (Sum.inr 0) := by
  have hps : erratum1GasNetwork.pipeSrc 0 = 1 := rfl
  have hpd : erratum1GasNetwork.pipeDst 0 = 0 := rfl
  have hcs : erratum1GasNetwork.compSrc 0 = 0 := rfl
  have hcd : erratum1GasNetwork.compDst 0 = 1 := rfl
  simp only [GasMarketNetwork.incidenceMatrix_def, GasMarketNetwork.edgeSrc_inl,
    GasMarketNetwork.edgeSrc_inr, GasMarketNetwork.edgeDst_inl, GasMarketNetwork.edgeDst_inr,
    mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hps, hpd, hcs, hcd]
  refine ⟨by simp [sub_eq_add_neg, add_comm], by simp [sub_eq_add_neg]⟩

private lemma erratum1GasNetwork_prod_cons (x : UpperAlloc (Fin 1) (Fin 1)) :
    (erratum1GasNetwork.prodPlacementMatrix *ᵥ x.1) 0 = x.1 0 ∧
    (erratum1GasNetwork.prodPlacementMatrix *ᵥ x.1) 1 = 0 ∧
    (erratum1GasNetwork.consPlacementMatrix *ᵥ x.2) 0 = 0 ∧
    (erratum1GasNetwork.consPlacementMatrix *ᵥ x.2) 1 = x.2 0 := by
  have hp : erratum1GasNetwork.prodNode 0 = 0 := rfl
  have hc : erratum1GasNetwork.consNode 0 = 1 := rfl
  simp only [GasMarketNetwork.prodPlacementMatrix_def, GasMarketNetwork.consPlacementMatrix_def,
    mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp, hc]
  refine ⟨by simp, by simp, by simp, by simp⟩

/-- **Omitted slack-multiplier eMDP counterexample**: on `erratum1GasNetwork` at `x = (0, 0)`, the
state `y = (1, 1, (1, 2))` is relaxed- (and exact-)feasible with `Q(y) = 1`, whereas
`y₀ = (0, 0, (1, 1))` achieves `Q(y₀) = 0 = φ(x)`. Nevertheless, `(x, y, z, u, v)` satisfies
`IsPrintedEMDPFeasibleEps` at `ε = 0`, refuting both projection inclusion into
`bilevelRelaxedFeasibleSet` and the `ε = 0` suboptimality bound without the slack equality
multiplier condition. -/
theorem erratum1_printed_emdp_unsound :
    let x : UpperAlloc (Fin 1) (Fin 1) := (fun _ ↦ 0, fun _ ↦ 0)
    let y : NetworkState (Fin 1) (Fin 1) (Fin 2) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 1), WithLp.toLp 2 ![1, 2])
    let z : NetworkState (Fin 1) (Fin 1) (Fin 2) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 0), WithLp.toLp 2 ![0, 1])
    let u : GasIneqIdx (Fin 2) (Fin 1) (Fin 1) → ℝ := fun j ↦
      match j with
      | .pressMin 1 => 1
      | _ => 0
    let v : GasEqIdx (Fin 2) → ℝ := fun i ↦
      match i with
      | Sum.inl _ => 0
      | Sum.inr () => 1
    erratum1GasNetwork.IsPrintedEMDPFeasibleEps 0 x y z u v ∧
      y ∉ erratum1GasNetwork.relaxedFollowerResponse x ∧
      (x, y) ∉ erratum1GasNetwork.bilevelRelaxedFeasibleSet ∧
      erratum1GasNetwork.relaxedGasProgram.followerOptVal x = (0 : EReal) ∧
      erratum1GasNetwork.surrLowerObj y - 0 = 1 := by
  intro x y z u v
  have hx : erratum1GasNetwork.IsUpperFeasible x :=
    ⟨fun _ ↦ by change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num,
     fun _ ↦ by change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num,
     by simp [x]⟩
  have hy_feas : erratum1GasNetwork.IsRelaxedNetworkFeasible x y := by
    refine ⟨?_, fun p ↦ ?_, fun c ↦ ?_, rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun n ↦ ?_⟩
    · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rcases erratum1GasNetwork_inc_apply y.fst with ⟨hi0, _⟩
        rcases erratum1GasNetwork_prod_cons x with ⟨hp0, _, hc0, _⟩
        simp only [Pi.sub_apply]; rw [hi0, hp0, hc0]; change (1 : ℝ) - 1 = 0 - 0; norm_num
      · rcases erratum1GasNetwork_inc_apply y.fst with ⟨_, hi1⟩
        rcases erratum1GasNetwork_prod_cons x with ⟨_, hp1, _, hc1⟩
        simp only [Pi.sub_apply]; rw [hi1, hp1, hc1]; change (1 : ℝ) - 1 = 0 - 0; norm_num
    · fin_cases p; change (1 : ℝ) * 1 ^ 2 ≤ 2 - 1 ∧ (2 : ℝ) - 1 ≤ 1 * 2 * 1; norm_num
    · fin_cases c; change (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 * 1; norm_num
    · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2; norm_num
    · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2; norm_num
    · fin_cases n <;>
        [change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 4;
         change (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 4] <;> norm_num
  let y₀ : NetworkState (Fin 1) (Fin 1) (Fin 2) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 0), WithLp.toLp 2 ![1, 1])
  have hy₀_feas : erratum1GasNetwork.IsRelaxedNetworkFeasible x y₀ := by
    refine ⟨?_, fun p ↦ ?_, fun c ↦ ?_, rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun n ↦ ?_⟩
    · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rcases erratum1GasNetwork_inc_apply y₀.fst with ⟨hi0, _⟩
        rcases erratum1GasNetwork_prod_cons x with ⟨hp0, _, hc0, _⟩
        simp only [Pi.sub_apply]; rw [hi0, hp0, hc0]; change (0 : ℝ) - 0 = 0 - 0; norm_num
      · rcases erratum1GasNetwork_inc_apply y₀.fst with ⟨_, hi1⟩
        rcases erratum1GasNetwork_prod_cons x with ⟨_, hp1, _, hc1⟩
        simp only [Pi.sub_apply]; rw [hi1, hp1, hc1]; change (0 : ℝ) - 0 = 0 - 0; norm_num
    · fin_cases p; change (1 : ℝ) * 0 ^ 2 ≤ 1 - 1 ∧ (1 : ℝ) - 1 ≤ 1 * 2 * 0; norm_num
    · fin_cases c; change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 * 1; norm_num
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num
    · fin_cases n <;>
        [change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 4;
         change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 4] <;> norm_num
  have hQy : erratum1GasNetwork.surrLowerObj y = 1 := by
    rw [GasMarketNetwork.surrLowerObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (1 : ℝ) * ((2 : ℝ) - 1) = 1; norm_num
  have hQy₀ : erratum1GasNetwork.surrLowerObj y₀ = 0 := by
    rw [GasMarketNetwork.surrLowerObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (1 : ℝ) * ((1 : ℝ) - 1) = 0; norm_num
  have hQz : erratum1GasNetwork.surrLowerObj z = 1 := by
    rw [GasMarketNetwork.surrLowerObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (1 : ℝ) * ((1 : ℝ) - 0) = 1; norm_num
  have hlag0 : (fun w ↦ erratum1GasNetwork.relaxedGasProgram.lagrangian x w u v) = fun _ ↦ 0 := by
    ext w
    rw [ParamProgram.lagrangian_apply]
    change erratum1GasNetwork.surrLowerObj w +
      (∑ j, u j * erratum1GasNetwork.gasIneqCon j w) +
      (∑ i, v i * erratum1GasNetwork.gasEqCon x i w) = 0
    rw [sum_gasIneqIdx]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_two]
    rw [show (default : Unit) = () from rfl]
    simp only [GasMarketNetwork.surrLowerObj_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, GasMarketNetwork.gasIneqCon_pressMin,
      GasMarketNetwork.gasEqCon_inr]
    dsimp only [u, v]
    simp only [zero_mul, add_zero, zero_add, one_mul]
    have hs : erratum1GasNetwork.surrScale = 1 := rfl
    have hcd : erratum1GasNetwork.compDst 0 = 1 := rfl
    have hcs : erratum1GasNetwork.compSrc 0 = 0 := rfl
    have hm1 : erratum1GasNetwork.sqPressMin 1 = 1 := rfl
    have hsl : erratum1GasNetwork.slackNode = 0 := rfl
    have hsk : erratum1GasNetwork.slackSqPressure = 1 := rfl
    rw [hs, hcd, hcs, hm1, hsl, hsk]
    ring
  have hgrad : ∇ (fun w ↦ erratum1GasNetwork.relaxedGasProgram.lagrangian x w u v) z = 0 := by
    rw [← ParamProgram.fderiv_lagrangian_eq_zero_iff_gradient, hlag0]
    exact (hasFDerivAt_const (0 : ℝ) z).fderiv
  have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ by
    rcases j with p | p | e | e | n | n | c | c
    · norm_num [u]
    · norm_num [u]
    · norm_num [u]
    · norm_num [u]
    · fin_cases n <;> norm_num [u]
    · norm_num [u]
    · norm_num [u]
    · norm_num [u]
  have huG : ∀ j, 0 ≤ u j * erratum1GasNetwork.gasIneqCon j z := fun j ↦ by
    rcases j with p | p | e | e | n | n | c | c
    · simp [u]
    · simp [u]
    · simp [u]
    · simp [u]
    · fin_cases n
      · simp [u]
      · rw [GasMarketNetwork.gasIneqCon_pressMin]
        change (0 : ℝ) ≤ 1 * (1 - 1); norm_num
    · simp [u]
    · simp [u]
    · simp [u]
  have hvH : ∀ i : Fin 2, v (Sum.inl i) * erratum1GasNetwork.gasEqCon x (Sum.inl i) z = 0 :=
    fun i ↦ by fin_cases i <;> simp [v]
  have hprinted : erratum1GasNetwork.IsPrintedEMDPFeasibleEps 0 x y z u v :=
    ⟨hx, hy_feas, hu_nn, hgrad, by rw [hQy, hQz]; norm_num, huG, hvH⟩
  have hy_not_resp : y ∉ erratum1GasNetwork.relaxedFollowerResponse x := fun h ↦ by
    have hle := h.2 y₀ hy₀_feas
    linarith
  have hnot_bi : (x, y) ∉ erratum1GasNetwork.bilevelRelaxedFeasibleSet := fun h ↦
    hy_not_resp h.2
  have hopt_val : erratum1GasNetwork.relaxedGasProgram.followerOptVal x = (0 : EReal) := by
    refine le_antisymm ?_ ((erratum1GasNetwork.relaxedGasProgram.le_followerOptVal_iff).2
        fun y' hy' ↦ EReal.coe_le_coe_iff.2 ?_)
    · have hf := (erratum1GasNetwork.isFollowerFeasible_relaxedGasProgram_iff x y₀).2 hy₀_feas
      have hle := erratum1GasNetwork.relaxedGasProgram.followerOptVal_le_of_isFollowerFeasible hf
      change erratum1GasNetwork.relaxedGasProgram.followerOptVal x ≤
        (erratum1GasNetwork.surrLowerObj y₀ : EReal) at hle
      rwa [hQy₀] at hle
    · have hy'_rel := (erratum1GasNetwork.isFollowerFeasible_relaxedGasProgram_iff x y').1 hy'
      change 0 ≤ erratum1GasNetwork.surrLowerObj y'
      rw [GasMarketNetwork.surrLowerObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hs : erratum1GasNetwork.surrScale = 1 := rfl
      have hc := (hy'_rel.2.2.1 0).1
      rw [hs]; linarith
  exact ⟨hprinted, hy_not_resp, hnot_bi, hopt_val, by rw [hQy]; norm_num⟩

/-- Genuine two-node gas network (`0 →c 1` and `0 →p 1`, capacities `1`, `prodMax = consMax = 4`,
`slackSqPressure = 4`, `sqPressMax = 4`) demonstrating that projection equality can hold while
`𝕏_D ≠ 𝕏` when some upper-feasible allocation has empty follower response. -/
noncomputable def erratum2GasNetwork :
    GasMarketNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  prodNode := fun _ ↦ 0
  consNode := fun _ ↦ 1
  pipeSrc := fun _ ↦ 0
  pipeDst := fun _ ↦ 1
  resistance := fun _ ↦ 1
  pipeCap := fun _ ↦ 1
  compSrc := fun _ ↦ 0
  compDst := fun _ ↦ 1
  compCap := fun _ ↦ 1
  compRatioMax := 2
  slackNode := 0
  slackSqPressure := 4
  prodMin := fun _ ↦ 0
  prodMax := fun _ ↦ 4
  consMin := fun _ ↦ 0
  consMax := fun _ ↦ 4
  sqPressMin := fun _ ↦ 1
  sqPressMax := fun _ ↦ 4
  prodCost := fun _ g ↦ g
  consVal := fun _ d ↦ 2 * d
  tariffParam := 0
  tariffRate := 1
  elecRate := 1
  isotropicExp := 1 / 4
  surrScale := 1

private lemma erratum2GasNetwork_inc_apply (f : Fin 1 ⊕ Fin 1 → ℝ) :
    (erratum2GasNetwork.incidenceMatrix *ᵥ f) 0 = f (Sum.inl 0) + f (Sum.inr 0) ∧
    (erratum2GasNetwork.incidenceMatrix *ᵥ f) 1 = -(f (Sum.inl 0) + f (Sum.inr 0)) := by
  have hps : erratum2GasNetwork.pipeSrc 0 = 0 := rfl
  have hpd : erratum2GasNetwork.pipeDst 0 = 1 := rfl
  have hcs : erratum2GasNetwork.compSrc 0 = 0 := rfl
  have hcd : erratum2GasNetwork.compDst 0 = 1 := rfl
  simp only [GasMarketNetwork.incidenceMatrix_def, GasMarketNetwork.edgeSrc_inl,
    GasMarketNetwork.edgeSrc_inr, GasMarketNetwork.edgeDst_inl, GasMarketNetwork.edgeDst_inr,
    mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hps, hpd, hcs, hcd]
  refine ⟨by simp, ?_⟩
  rw [show -(f (Sum.inl 0) + f (Sum.inr 0)) = -f (Sum.inl 0) + -f (Sum.inr 0) by ring]
  simp

private lemma erratum2GasNetwork_prod_cons (x : UpperAlloc (Fin 1) (Fin 1)) :
    (erratum2GasNetwork.prodPlacementMatrix *ᵥ x.1) 0 = x.1 0 ∧
    (erratum2GasNetwork.prodPlacementMatrix *ᵥ x.1) 1 = 0 ∧
    (erratum2GasNetwork.consPlacementMatrix *ᵥ x.2) 0 = 0 ∧
    (erratum2GasNetwork.consPlacementMatrix *ᵥ x.2) 1 = x.2 0 := by
  have hp : erratum2GasNetwork.prodNode 0 = 0 := rfl
  have hc : erratum2GasNetwork.consNode 0 = 1 := rfl
  simp only [GasMarketNetwork.prodPlacementMatrix_def, GasMarketNetwork.consPlacementMatrix_def,
    mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp, hc]
  refine ⟨by simp, by simp, by simp, by simp⟩

/-- **Unconditioned strong-duality biconditional counterexample**: on `erratum2GasNetwork`, every
`x ∈ 𝕏` with nonempty `𝕊_{rel}(x)` admits a zero-gap dual certificate (`Q(y) = 0`), so
`certifiableSet = bilevelRelaxedFeasibleSet` (and all five single-level projections equal
`bilevelRelaxedFeasibleSet`), yet `x' = (3, 3) ∈ 𝕏` exceeds the network flow capacity
`1 + 1 = 2`, making `𝕏_D ≠ 𝕏`. -/
theorem erratum2_projection_eq_bilevel_while_strongDual_ne_upper :
    erratum2GasNetwork.relaxedGasProgram.certifiableSet =
      erratum2GasNetwork.bilevelRelaxedFeasibleSet ∧
    erratum2GasNetwork.gasMPCCProj = erratum2GasNetwork.bilevelRelaxedFeasibleSet ∧
    erratum2GasNetwork.gasWDPProj = erratum2GasNetwork.bilevelRelaxedFeasibleSet ∧
    erratum2GasNetwork.gasMDPProj = erratum2GasNetwork.bilevelRelaxedFeasibleSet ∧
    erratum2GasNetwork.gasEMDPProj = erratum2GasNetwork.bilevelRelaxedFeasibleSet ∧
    erratum2GasNetwork.gasLDRProj = erratum2GasNetwork.bilevelRelaxedFeasibleSet ∧
    erratum2GasNetwork.relaxedGasProgram.strongDualSet ≠ erratum2GasNetwork.upperFeasibleSet := by
  have hcert : erratum2GasNetwork.relaxedGasProgram.certifiableSet =
      erratum2GasNetwork.bilevelRelaxedFeasibleSet := by
    rw [erratum2GasNetwork.gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff]
    rintro x hx ⟨y, hy⟩
    have hQ0 : erratum2GasNetwork.surrLowerObj y = 0 := by
      have hslack : y.snd 0 = 4 := hy.1.2.2.2.1
      have hcomp : y.snd 0 ≤ y.snd 1 := (hy.1.2.2.1 0).1
      have hmax1 : y.snd 1 ≤ 4 := (hy.1.2.2.2.2.2.2 1).2
      have h1_eq : y.snd 1 = 4 := le_antisymm hmax1 (hslack ▸ hcomp)
      rw [GasMarketNetwork.surrLowerObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hs : erratum2GasNetwork.surrScale = 1 := rfl
      have hcs : erratum2GasNetwork.compSrc 0 = 0 := rfl
      have hcd : erratum2GasNetwork.compDst 0 = 1 := rfl
      rw [hs, hcs, hcd, hslack, h1_eq]
      ring
    have hopt_val : erratum2GasNetwork.relaxedGasProgram.followerOptVal x = (0 : EReal) := by
      have h := ((erratum2GasNetwork.relaxedGasProgram.mem_followerResponse_iff_followerOptVal_eq).1
        ((erratum2GasNetwork.relaxedFollowerResponse_eq x).symm ▸ hy)).2.symm
      have hobj : erratum2GasNetwork.relaxedGasProgram.obj y = 0 := hQ0
      rwa [hobj] at h
    let u : GasIneqIdx (Fin 2) (Fin 1) (Fin 1) → ℝ := fun j ↦
      match j with
      | .compMin _ => 1
      | _ => 0
    have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ by
      rcases j with p | p | e | e | n | n | c | c <;> norm_num [u]
    have hlag0 (z : NetworkState (Fin 1) (Fin 1) (Fin 2)) :
        erratum2GasNetwork.relaxedGasProgram.lagrangian x z u 0 = 0 := by
      rw [ParamProgram.lagrangian_apply]
      change erratum2GasNetwork.surrLowerObj z +
        (∑ j, u j * erratum2GasNetwork.gasIneqCon j z) +
        (∑ i, (0 : GasEqIdx (Fin 2) → ℝ) i * erratum2GasNetwork.gasEqCon x i z) = 0
      rw [sum_gasIneqIdx]
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Fin.sum_univ_two, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      simp only [GasMarketNetwork.surrLowerObj_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, GasMarketNetwork.gasIneqCon_compMin]
      dsimp only [u]
      simp only [zero_mul, zero_add, add_zero, one_mul]
      change (1 : ℝ) * (z.snd 1 - z.snd 0) + (z.snd 0 - z.snd 1) = 0
      ring
    have hdual0 : erratum2GasNetwork.relaxedGasProgram.dualFun x u 0 = (0 : EReal) := by
      refine le_antisymm ?_ ((erratum2GasNetwork.relaxedGasProgram.le_dualFun_iff).2 fun z ↦
          EReal.coe_le_coe_iff.2 (by rw [hlag0 z]))
      have hle := erratum2GasNetwork.relaxedGasProgram.dualFun_le_lagrangian x 0 u 0
      rw [hlag0 0] at hle
      exact hle
    exact ⟨hx, u, 0, hu_nn, hdual0.trans hopt_val.symm⟩
  have hne_sd : erratum2GasNetwork.relaxedGasProgram.strongDualSet ≠
      erratum2GasNetwork.upperFeasibleSet := by
    intro heq
    let x' : UpperAlloc (Fin 1) (Fin 1) := (fun _ ↦ 3, fun _ ↦ 3)
    have hx'_up : x' ∈ erratum2GasNetwork.upperFeasibleSet :=
      ⟨fun _ ↦ by change (0 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 4; norm_num,
       fun _ ↦ by change (0 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 4; norm_num,
       by simp [x']⟩
    have hx'_sd : x' ∈ erratum2GasNetwork.relaxedGasProgram.strongDualSet := heq ▸ hx'_up
    rcases hx'_sd with ⟨_, u, v, _, hdual⟩
    have hinf : erratum2GasNetwork.relaxedGasProgram.followerFeasibleSet x' = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
      have hy_rel := (erratum2GasNetwork.isFollowerFeasible_relaxedGasProgram_iff x' y).1 hy
      have hbal0 := congrFun hy_rel.1 0
      rcases erratum2GasNetwork_inc_apply y.fst with ⟨hi0, _⟩
      rcases erratum2GasNetwork_prod_cons x' with ⟨hp0, _, hc0, _⟩
      change (erratum2GasNetwork.incidenceMatrix *ᵥ y.fst) 0 =
        (erratum2GasNetwork.prodPlacementMatrix *ᵥ x'.1) 0 -
          (erratum2GasNetwork.consPlacementMatrix *ᵥ x'.2) 0 at hbal0
      rw [hi0, hp0, hc0] at hbal0
      have hpf : y.fst (Sum.inl 0) ≤ 1 := (hy_rel.2.2.2.2.1 0).2
      have hcf : y.fst (Sum.inr 0) ≤ 1 := (hy_rel.2.2.2.2.2.1 0).2
      change y.fst (Sum.inl 0) + y.fst (Sum.inr 0) = (3 : ℝ) - 0 at hbal0
      linarith
    have htop : erratum2GasNetwork.relaxedGasProgram.followerOptVal x' = ⊤ := by
      simp [ParamProgram.followerOptVal_def, hinf]
    have hlt := erratum2GasNetwork.relaxedGasProgram.dualFun_lt_top x' u v
    rw [hdual, htop] at hlt
    exact (lt_irrefl (⊤ : EReal)) hlt
  obtain ⟨hmpcc, hwdp, hmdp, hemdp, hldr⟩ :=
    erratum2GasNetwork.gas_five_formulations_proj_eq_certifiableSet
      (fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num)
  exact ⟨hcert, hmpcc.trans hcert, hwdp.trans hcert, hmdp.trans hcert,
    hemdp.trans hcert, hldr.trans hcert, hne_sd⟩

end SourceErrata

end GasMarket

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Nicholas Brendle, Joel T.
   Johnson, David Starobinski, "Physics-grounded Mechanism Design for Spectrum Sharing between
   Passive and Active Users", arXiv:2603.18776, https://arxiv.org/abs/2603.18776v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18776.Market

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse VCG Spectrum Procurement Mechanism (`arXiv:2603.18776v1`, Section IV-D–E & Appendix A)

Formalization of Section IV-D–E (*Reverse VCG Mechanism* and *Theoretical Properties*,
Eqs. (11)–(12) and Theorem `\ref{thm:vcg}`) and Appendix A (*Proof of Mechanism Properties*,
Eq. (13)) of Jiguang Yu, Nicholas Brendle, Joel T. Johnson, and David Starobinski,
*"Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users"*
(`arXiv:2603.18776v1`), proved under standard Lean axioms.

## Main declarations

1. **Reverse VCG mechanism and Theorem `\ref{thm:vcg}`**:
   - `SpectrumMarket.toReverseProcurementVCG`: embedding into
     `Optimization.ReverseProcurementVCG`.
   - `SpectrumMarket.IsVCGAllocRule`, `SpectrumMarket.vcgAlloc`,
     `SpectrumMarket.isVCGAllocRule_vcgAlloc`.
   - `SpectrumMarket.counterfactualWelfare`, `SpectrumMarket.informationRent`,
     `SpectrumMarket.vcgPayment`, `SpectrumMarket.vcgPayment_eq_compensatedCost_add_rent`,
     `SpectrumMarket.sellerUtility`, `SpectrumMarket.sellerUtility_eq_mixedWelfare_sub`.
   - `SpectrumMarket.vcg_dsic`, `SpectrumMarket.vcg_allocative_efficiency`,
     `SpectrumMarket.vcg_individual_rationality`, `SpectrumMarket.vcg_individual_rationality_self`,
     `SpectrumMarket.vcg_cost_le_payment`, `SpectrumMarket.vcg_cost_le_payment_self`,
     `SpectrumMarket.vcg_informationRent_nonneg`, `SpectrumMarket.vcg_payment_nonneg`,
     `SpectrumMarket.vcg_theorem`, and canonical `vcgAlloc_*` (`SpectrumMarket.vcgAlloc_theorem`).
2. **Concrete AMSR-2 spectrum market instantiation**:
   - `Papers.arxiv_2603_18776.amsr2Market`, `amsr2UnitCostProfile`, and joint non-vacuity
     theorems (`amsr2Market_vcgAlloc_mem_feasible`, `amsr2Market_vcgAlloc_ne_empty`,
     `amsr2Market_socialWelfare_pos`, `amsr2Market_dsic`, `amsr2Market_individualRationality`,
     `amsr2Market_payment_nonneg`).

## Source correspondence

Corresponds to Section IV-D–E and Appendix A of
`techreport.tex` (`arXiv:2603.18776v1`):
- `\eqref{eq:vcg-alloc}`: `SpectrumMarket.IsVCGAllocRule`, `SpectrumMarket.vcgAlloc`,
  `SpectrumMarket.isVCGAllocRule_vcgAlloc`
- `\eqref{eq:vcg-pay}`: `SpectrumMarket.counterfactualWelfare`, `SpectrumMarket.informationRent`,
  `SpectrumMarket.vcgPayment`, `SpectrumMarket.vcgPayment_eq_compensatedCost_add_rent`
- `\eqref{eq:u_decomp}`: `SpectrumMarket.sellerUtility`,
  `SpectrumMarket.sellerUtility_eq_mixedWelfare_sub`
- Theorem `\ref{thm:vcg}` (and Appendix A): `SpectrumMarket.vcg_theorem`, `SpectrumMarket.vcg_dsic`,
  `SpectrumMarket.vcg_allocative_efficiency`, `SpectrumMarket.vcg_individual_rationality`,
  `SpectrumMarket.vcg_informationRent_nonneg`, `SpectrumMarket.vcg_payment_nonneg`,
  `SpectrumMarket.vcgAlloc_theorem`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

namespace SpectrumMarket

/-! ### 1. Reverse VCG Mechanism and Economic Properties -/

section ReverseVCG

variable {J K Ω I : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]
  [Fintype I] [DecidableEq I]

/-- Canonical embedding of a spectrum procurement market `M` into the general reverse procurement
auction structure `Optimization.ReverseProcurementVCG I Ω`. -/
noncomputable abbrev toReverseProcurementVCG (M : SpectrumMarket J K Ω I) :
    Optimization.ReverseProcurementVCG I Ω where
  owner := M.owner
  feasible := M.sys.feasibleAllocs
  buyerVal := M.buyerValReal
  TypeSpace := M.TypeSpace
  cost := M.sellerCost
  cost_empty := M.sellerCost_empty
  outsideFeasible_nonempty := M.nonPivotalFeasible

/-- Seller tile sets of `M.toReverseProcurementVCG` coincide with `M.sellerTiles`. -/
theorem toReverseProcurementVCG_sellerItems (M : SpectrumMarket J K Ω I) (i : I) :
    M.toReverseProcurementVCG.sellerItems i = M.sellerTiles i :=
  rfl

/-- Real social welfare of `M.toReverseProcurementVCG.toVCGMechanism` coincides with
`M.socialWelfareReal`. -/
theorem toReverseProcurementVCG_socialWelfare (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.toReverseProcurementVCG.toVCGMechanism.socialWelfare θ S = M.socialWelfareReal θ S := by
  rw [Optimization.VCGMechanism.socialWelfare_apply, M.socialWelfareReal_eq_add_sellerVal]
  rfl

/-- Extended social welfare of `M.toReverseProcurementVCG.toVCGMechanism` coincides with
`M.socialWelfare`. -/
theorem toReverseProcurementVCG_extendedSocialWelfare (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.toReverseProcurementVCG.toVCGMechanism.extendedSocialWelfare θ S = M.socialWelfare θ S := by
  by_cases hS : S ∈ M.sys.feasibleAllocs
  · have hmem : S ∈ M.toReverseProcurementVCG.toVCGMechanism.feasible := hS
    rw [Optimization.VCGMechanism.extendedSocialWelfare_of_mem hmem,
      M.toReverseProcurementVCG_socialWelfare, M.socialWelfare_of_feasible θ hS]
  · have hnot : S ∉ M.toReverseProcurementVCG.toVCGMechanism.feasible := hS
    rw [Optimization.VCGMechanism.extendedSocialWelfare_of_notMem hnot,
      M.socialWelfare_of_not_feasible θ hS]

/-- Predicate characterizing an efficient VCG allocation rule `alloc`: for every reported seller
type profile `θhat`, `alloc θhat` is mission-feasible and maximizes reported social welfare over
`M.sys.feasibleAllocs`. -/
def IsVCGAllocRule (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) : Prop :=
  ∀ θhat, alloc θhat ∈ M.sys.feasibleAllocs ∧
    ∀ S ∈ M.sys.feasibleAllocs, M.socialWelfareReal θhat S ≤ M.socialWelfareReal θhat (alloc θhat)

/-- Definitional unfolding of `SpectrumMarket.IsVCGAllocRule`. -/
theorem isVCGAllocRule_def (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) :
    M.IsVCGAllocRule alloc =
      (∀ θhat, alloc θhat ∈ M.sys.feasibleAllocs ∧
        ∀ S ∈ M.sys.feasibleAllocs,
          M.socialWelfareReal θhat S ≤ M.socialWelfareReal θhat (alloc θhat)) :=
  rfl

/-- Logical characterization of `SpectrumMarket.IsVCGAllocRule`. -/
@[simp, grind =]
theorem isVCGAllocRule_iff (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) :
    M.IsVCGAllocRule alloc ↔
      ∀ θhat, alloc θhat ∈ M.sys.feasibleAllocs ∧
        ∀ S ∈ M.sys.feasibleAllocs,
          M.socialWelfareReal θhat S ≤ M.socialWelfareReal θhat (alloc θhat) :=
  Iff.rfl

/-- Any allocation chosen by a VCG allocation rule is mission-feasible. -/
theorem IsVCGAllocRule.feasible {M : SpectrumMarket J K Ω I}
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (θhat : M.TypeProfile) :
    alloc θhat ∈ M.sys.feasibleAllocs :=
  (halloc θhat).1

/-- Equivalence between `M.IsVCGAllocRule alloc` and `IsWelfareMaximizing` on the embedded VCG
mechanism `M.toReverseProcurementVCG.toVCGMechanism`. -/
theorem isVCGAllocRule_iff_isWelfareMaximizing (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) :
    M.IsVCGAllocRule alloc ↔
      M.toReverseProcurementVCG.toVCGMechanism.IsWelfareMaximizing alloc := by
  simp only [isVCGAllocRule_iff, Optimization.isWelfareMaximizing_iff,
    M.toReverseProcurementVCG_socialWelfare]

/-- Extended-real characterization of `SpectrumMarket.IsVCGAllocRule` via `M.socialWelfare`. -/
theorem isVCGAllocRule_iff_socialWelfare (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) :
    M.IsVCGAllocRule alloc ↔
      ∀ θhat, alloc θhat ∈ M.sys.feasibleAllocs ∧
        ∀ S, M.socialWelfare θhat S ≤ M.socialWelfare θhat (alloc θhat) := by
  refine forall_congr' fun θhat ↦ and_congr_right fun hmem ↦ ?_
  simp only [M.socialWelfare_le_of_feasible θhat hmem]

/-- Canonical welfare-maximizing VCG allocation rule `S^*(θhat)` selected from the finite
non-empty feasible allocation set `M.sys.feasibleAllocs`. -/
noncomputable def vcgAlloc [Nonempty I] (M : SpectrumMarket J K Ω I) :
    M.TypeProfile → Finset Ω :=
  M.toReverseProcurementVCG.toVCGMechanism.canonicalAlloc

/-- Definitional unfolding of `SpectrumMarket.vcgAlloc`. -/
theorem vcgAlloc_def [Nonempty I] (M : SpectrumMarket J K Ω I) :
    M.vcgAlloc = M.toReverseProcurementVCG.toVCGMechanism.canonicalAlloc :=
  rfl

/-- Allocations produced by `M.vcgAlloc` belong to `M.sys.feasibleAllocs`. -/
theorem vcgAlloc_mem_feasible [Nonempty I] (M : SpectrumMarket J K Ω I)
    (θhat : M.TypeProfile) :
    M.vcgAlloc θhat ∈ M.sys.feasibleAllocs :=
  M.toReverseProcurementVCG.toVCGMechanism.canonicalAlloc_mem_feasible θhat

/-- Allocations produced by `M.vcgAlloc` satisfy `M.sys.IsFeasibleAlloc`. -/
@[simp]
theorem isFeasibleAlloc_vcgAlloc [Nonempty I] (M : SpectrumMarket J K Ω I)
    (θhat : M.TypeProfile) :
    M.sys.IsFeasibleAlloc (M.vcgAlloc θhat) :=
  (M.sys.mem_feasibleAllocs_iff _).mp (M.vcgAlloc_mem_feasible θhat)

/-- The canonical allocation rule `M.vcgAlloc` satisfies `M.IsVCGAllocRule`. -/
theorem isVCGAllocRule_vcgAlloc [Nonempty I] (M : SpectrumMarket J K Ω I) :
    M.IsVCGAllocRule M.vcgAlloc :=
  (M.isVCGAllocRule_iff_isWelfareMaximizing M.vcgAlloc).mpr
    M.toReverseProcurementVCG.toVCGMechanism.isWelfareMaximizing_canonicalAlloc

/-- Counterfactual maximum social welfare `W_{-i}` achievable without seller `i` over the
restricted feasible set `M.withoutSellerFeasible i`. -/
noncomputable def counterfactualWelfare (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) : ℝ :=
  M.toReverseProcurementVCG.toVCGMechanism.counterfactualWelfare i θhat

/-- Definitional unfolding of `SpectrumMarket.counterfactualWelfare`. -/
theorem counterfactualWelfare_def (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) :
    M.counterfactualWelfare i θhat =
      M.toReverseProcurementVCG.toVCGMechanism.counterfactualWelfare i θhat :=
  rfl

/-- Characterization of `M.counterfactualWelfare i θhat` as the maximum of
`v_0(S) - ∑_{j ≠ i} C_j(S_j; θhat_j)` over `S ∈ M.withoutSellerFeasible i`. -/
theorem counterfactualWelfare_spec (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) :
    (∃ S ∈ M.withoutSellerFeasible i,
      M.buyerValReal S -
        ∑ j ∈ Finset.univ.erase i, M.sellerCost j (θhat j) (M.localAlloc S j) =
          M.counterfactualWelfare i θhat) ∧
    (∀ S ∈ M.withoutSellerFeasible i,
      M.buyerValReal S -
        ∑ j ∈ Finset.univ.erase i, M.sellerCost j (θhat j) (M.localAlloc S j) ≤
          M.counterfactualWelfare i θhat) := by
  have h := M.toReverseProcurementVCG.toVCGMechanism.counterfactualWelfare_spec i θhat
  simp only [Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact h

private lemma socialWelfareReal_eq_sub_erase_of_mem_withoutSellerFeasible
    (M : SpectrumMarket J K Ω I) {i : I} (θhat : M.TypeProfile) {S : Finset Ω}
    (hS : S ∈ M.withoutSellerFeasible i) :
    M.socialWelfareReal θhat S =
      M.buyerValReal S -
        ∑ j ∈ Finset.univ.erase i, M.sellerCost j (θhat j) (M.localAlloc S j) := by
  have hdisj : Disjoint S (M.sellerTiles i) := (M.mem_withoutSellerFeasible_iff.mp hS).2
  rw [socialWelfareReal_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ M.sellerCost j (θhat j) (M.localAlloc S j))
      (Finset.mem_univ i),
    M.sellerCost_localAlloc_of_disjoint i (θhat i) hdisj, zero_add]

/-- Characterization of `M.counterfactualWelfare i θhat` as the maximum of total social welfare
`M.socialWelfareReal θhat S` over `S ∈ M.withoutSellerFeasible i`. -/
theorem counterfactualWelfare_spec_welfare (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) :
    (∃ S ∈ M.withoutSellerFeasible i,
      M.socialWelfareReal θhat S = M.counterfactualWelfare i θhat) ∧
    (∀ S ∈ M.withoutSellerFeasible i,
      M.socialWelfareReal θhat S ≤ M.counterfactualWelfare i θhat) := by
  obtain ⟨⟨S₀, hS₀, heq⟩, hmax⟩ := M.counterfactualWelfare_spec i θhat
  refine ⟨⟨S₀, hS₀, ?_⟩, fun S hS ↦ ?_⟩
  · rw [M.socialWelfareReal_eq_sub_erase_of_mem_withoutSellerFeasible θhat hS₀, heq]
  · rw [M.socialWelfareReal_eq_sub_erase_of_mem_withoutSellerFeasible θhat hS]
    exact hmax S hS

/-- Counterfactual welfare `M.counterfactualWelfare i` is independent of seller `i`'s report. -/
@[simp, grind =]
theorem counterfactualWelfare_update (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) (θi : M.TypeSpace i) :
    M.counterfactualWelfare i (Function.update θhat i θi) = M.counterfactualWelfare i θhat :=
  M.toReverseProcurementVCG.toVCGMechanism.counterfactualWelfare_update i θhat θi

/-- VCG information rent `W(S^*(θhat); θhat) - W_{-i}(θhat_{-i})` earned by seller `i`. -/
noncomputable def informationRent (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) : ℝ :=
  M.socialWelfareReal θhat (alloc θhat) - M.counterfactualWelfare i θhat

/-- Definitional unfolding of `SpectrumMarket.informationRent`. -/
theorem informationRent_def (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) :
    M.informationRent alloc i θhat =
      M.socialWelfareReal θhat (alloc θhat) - M.counterfactualWelfare i θhat :=
  rfl

/-- Clarke pivot procurement payment `p_i(θhat) = C_i(S^*_i; θhat_i) + (W(S^*; θhat) - W_{-i})`
paid by the radiometer to seller `i`. -/
noncomputable def vcgPayment (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) : ℝ :=
  M.sellerCost i (θhat i) (M.localAlloc (alloc θhat) i) + M.informationRent alloc i θhat

/-- Definitional unfolding of `SpectrumMarket.vcgPayment`. -/
theorem vcgPayment_def (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) :
    M.vcgPayment alloc i θhat =
      M.sellerCost i (θhat i) (M.localAlloc (alloc θhat) i) +
        (M.socialWelfareReal θhat (alloc θhat) - M.counterfactualWelfare i θhat) :=
  rfl

/-- Decomposition of the VCG payment into compensated reported cost plus information rent. -/
theorem vcgPayment_eq_compensatedCost_add_rent (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) :
    M.vcgPayment alloc i θhat =
      M.sellerCost i (θhat i) (M.localAlloc (alloc θhat) i) + M.informationRent alloc i θhat :=
  rfl

/-- Identification of `M.vcgPayment` with `Optimization.ReverseProcurementVCG.procurementPayment`
on `M.toReverseProcurementVCG`. -/
theorem vcgPayment_eq_procurementPayment (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) :
    M.vcgPayment alloc i θhat =
      M.toReverseProcurementVCG.procurementPayment alloc i θhat := by
  rw [vcgPayment_def, Optimization.ReverseProcurementVCG.procurementPayment_def,
    M.toReverseProcurementVCG_socialWelfare, counterfactualWelfare_def]
  rfl

/-- Identification of `M.vcgPayment` with `Optimization.VCGMechanism.clarkeTransfer` on
`M.toReverseProcurementVCG.toVCGMechanism`. -/
theorem vcgPayment_eq_clarkeTransfer (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) :
    M.vcgPayment alloc i θhat =
      M.toReverseProcurementVCG.toVCGMechanism.clarkeTransfer alloc i θhat := by
  rw [M.vcgPayment_eq_procurementPayment,
    M.toReverseProcurementVCG.procurementPayment_eq_clarkeTransfer]

/-- Externality representation of `M.vcgPayment`: the welfare of the buyer and all other sellers
at `alloc θhat` minus the counterfactual welfare without seller `i`. -/
theorem vcgPayment_eq_othersWelfare_sub (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I) (θhat : M.TypeProfile) :
    M.vcgPayment alloc i θhat =
      (M.buyerValReal (alloc θhat) -
        ∑ j ∈ Finset.univ.erase i, M.sellerCost j (θhat j) (M.localAlloc (alloc θhat) j)) -
        M.counterfactualWelfare i θhat := by
  rw [vcgPayment_def, socialWelfareReal_def,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ M.sellerCost j (θhat j) (M.localAlloc (alloc θhat) j)) (Finset.mem_univ i)]
  ring

/-- Quasi-linear net utility `u_i = p_i(θhat) - C_i(S^*_i(θhat); θ_i)` of seller `i` with true
type `θi` when the reported profile is `θhat`. -/
noncomputable def sellerUtility (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) : ℝ :=
  M.vcgPayment alloc i θhat - M.sellerCost i θi (M.localAlloc (alloc θhat) i)

/-- Definitional unfolding of `SpectrumMarket.sellerUtility`. -/
theorem sellerUtility_def (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerUtility alloc i θi θhat =
      M.vcgPayment alloc i θhat - M.sellerCost i θi (M.localAlloc (alloc θhat) i) :=
  rfl

/-- Identification of `M.sellerUtility` with `Optimization.VCGMechanism.agentUtility` on
`M.toReverseProcurementVCG.toVCGMechanism`. -/
theorem sellerUtility_eq_agentUtility (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerUtility alloc i θi θhat =
      M.toReverseProcurementVCG.toVCGMechanism.agentUtility alloc i θi θhat := by
  rw [sellerUtility_def, M.vcgPayment_eq_procurementPayment]
  exact (M.toReverseProcurementVCG.procurement_agentUtility_eq alloc i θi θhat).symm

/-- Mixed-welfare decomposition of seller `i`'s utility:
`u_i = W(S^*(θhat); θ_i, θhat_{-i}) - W_{-i}(θhat_{-i})`. -/
theorem sellerUtility_eq_mixedWelfare_sub (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerUtility alloc i θi θhat =
      M.socialWelfareReal (Function.update θhat i θi) (alloc θhat) -
        M.counterfactualWelfare i θhat := by
  rw [M.sellerUtility_eq_agentUtility,
    M.toReverseProcurementVCG.toVCGMechanism.agentUtility_eq_mixedWelfare_sub,
    M.toReverseProcurementVCG_socialWelfare, counterfactualWelfare_def]

/-- Expanded mixed-welfare decomposition of seller `i`'s utility:
`u_i = (v_0(S^*(θhat)) - ∑_{j ≠ i} C_j(S^*_j; θhat_j) - C_i(S^*_i; θ_i)) - W_{-i}`. -/
theorem sellerUtility_eq_expanded (M : SpectrumMarket J K Ω I)
    (alloc : M.TypeProfile → Finset Ω) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerUtility alloc i θi θhat =
      (M.buyerValReal (alloc θhat) -
        ∑ j ∈ Finset.univ.erase i, M.sellerCost j (θhat j) (M.localAlloc (alloc θhat) j) -
        M.sellerCost i θi (M.localAlloc (alloc θhat) i)) -
        M.counterfactualWelfare i θhat := by
  rw [M.sellerUtility_eq_mixedWelfare_sub, socialWelfareReal_def,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ M.sellerCost j (Function.update θhat i θi j) (M.localAlloc (alloc θhat) j))
      (Finset.mem_univ i),
    Function.update_self]
  have hsum :
      ∑ j ∈ Finset.univ.erase i,
        M.sellerCost j (Function.update θhat i θi j) (M.localAlloc (alloc θhat) j) =
      ∑ j ∈ Finset.univ.erase i,
        M.sellerCost j (θhat j) (M.localAlloc (alloc θhat) j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum]
  ring

/-- **Dominant-Strategy Incentive Compatibility (DSIC)** for any VCG allocation rule: truthful
reporting `θi` maximizes seller `i`'s utility regardless of other sellers' reports `θhat_{-i}`. -/
theorem vcg_dsic (M : SpectrumMarket J K Ω I) {alloc : M.TypeProfile → Finset Ω}
    (halloc : M.IsVCGAllocRule alloc) (i : I) (θi θi' : M.TypeSpace i)
    (θhat : M.TypeProfile) :
    M.sellerUtility alloc i θi (Function.update θhat i θi') ≤
      M.sellerUtility alloc i θi (Function.update θhat i θi) := by
  rw [M.sellerUtility_eq_agentUtility, M.sellerUtility_eq_agentUtility]
  exact ((M.isVCGAllocRule_iff_isWelfareMaximizing alloc).mp halloc).dsic i θi θi' θhat

/-- Truthful-profile **Dominant-Strategy Incentive Compatibility (DSIC)**: deviating from a
truthful profile `θ` to any alternative report `θi'` cannot increase seller `i`'s utility. -/
theorem vcg_dsic_self (M : SpectrumMarket J K Ω I) {alloc : M.TypeProfile → Finset Ω}
    (halloc : M.IsVCGAllocRule alloc) (i : I) (θ : M.TypeProfile)
    (θi' : M.TypeSpace i) :
    M.sellerUtility alloc i (θ i) (Function.update θ i θi') ≤
      M.sellerUtility alloc i (θ i) θ := by
  simpa [Function.update_eq_self] using M.vcg_dsic halloc i (θ i) θi' θ

/-- **Allocative Efficiency** for any VCG allocation rule: under truthful reporting `θ`,
`alloc θ` maximizes social welfare over all mission-feasible allocations `S ∈ M.sys.feasibleAllocs`.
-/
theorem vcg_allocative_efficiency (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (θ : M.TypeProfile) (S : Finset Ω) (hS : S ∈ M.sys.feasibleAllocs) :
    M.socialWelfareReal θ S ≤ M.socialWelfareReal θ (alloc θ) :=
  (halloc θ).2 S hS

/-- Extended-real **Allocative Efficiency** over all subsets `S : Finset Ω` in `WithBot ℝ`. -/
theorem vcg_allocative_efficiency_extended (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.socialWelfare θ S ≤ M.socialWelfare θ (alloc θ) :=
  ((M.isVCGAllocRule_iff_socialWelfare alloc).mp halloc θ).2 S

/-- **Individual Rationality (IR)** for any VCG allocation rule: when seller `i` reports
truthfully `θi`, seller `i`'s net utility is non-negative for any reports `θhat_{-i}` of others. -/
theorem vcg_individual_rationality (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    0 ≤ M.sellerUtility alloc i θi (Function.update θhat i θi) := by
  rw [M.sellerUtility_eq_agentUtility]
  exact ((M.isVCGAllocRule_iff_isWelfareMaximizing alloc).mp halloc).individualRationality
    i θi θhat

/-- Payment-vs-cost form of **Individual Rationality**: when seller `i` reports truthfully `θi`,
the VCG payment covers seller `i`'s true opportunity cost. -/
theorem vcg_cost_le_payment (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerCost i θi (M.localAlloc (alloc (Function.update θhat i θi)) i) ≤
      M.vcgPayment alloc i (Function.update θhat i θi) := by
  have hir := M.vcg_individual_rationality halloc i θi θhat
  rw [sellerUtility_def] at hir
  exact sub_nonneg.mp hir

/-- Truthful-profile **Individual Rationality**: under truthful reporting `θ`, every seller `i`
attains non-negative net utility. -/
theorem vcg_individual_rationality_self (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θ : M.TypeProfile) :
    0 ≤ M.sellerUtility alloc i (θ i) θ := by
  simpa [Function.update_eq_self] using M.vcg_individual_rationality halloc i (θ i) θ

/-- Truthful-profile payment-vs-cost **Individual Rationality**: under truthful reporting `θ`,
seller `i`'s VCG payment is at least seller `i`'s true incurred cost. -/
theorem vcg_cost_le_payment_self (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θ : M.TypeProfile) :
    M.sellerCost i (θ i) (M.localAlloc (alloc θ) i) ≤ M.vcgPayment alloc i θ := by
  simpa [Function.update_eq_self] using M.vcg_cost_le_payment halloc i (θ i) θ

/-- Non-negativity of VCG information rent for any VCG allocation rule and reported profile `θhat`.
-/
theorem vcg_informationRent_nonneg (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θhat : M.TypeProfile) :
    0 ≤ M.informationRent alloc i θhat := by
  rw [informationRent_def, ← M.toReverseProcurementVCG_socialWelfare, counterfactualWelfare_def]
  exact M.toReverseProcurementVCG.procurement_informationRent_nonneg
    ((M.isVCGAllocRule_iff_isWelfareMaximizing alloc).mp halloc) i θhat

/-- For any VCG allocation rule and reported profile `θhat`, seller `i`'s VCG payment is at least
seller `i`'s reported opportunity cost. -/
theorem vcg_reportedCost_le_payment (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θhat : M.TypeProfile) :
    M.sellerCost i (θhat i) (M.localAlloc (alloc θhat) i) ≤ M.vcgPayment alloc i θhat := by
  rw [vcgPayment_eq_compensatedCost_add_rent]
  linarith [M.vcg_informationRent_nonneg halloc i θhat]

/-- Non-negativity of VCG procurement payments `0 ≤ M.vcgPayment alloc i θhat` for any VCG
allocation rule, seller `i`, and reported type profile `θhat`. -/
theorem vcg_payment_nonneg (M : SpectrumMarket J K Ω I)
    {alloc : M.TypeProfile → Finset Ω} (halloc : M.IsVCGAllocRule alloc)
    (i : I) (θhat : M.TypeProfile) :
    0 ≤ M.vcgPayment alloc i θhat :=
  (M.sellerCost_nonneg i (θhat i) (M.localAlloc (alloc θhat) i)).trans
    (M.vcg_reportedCost_le_payment halloc i θhat)

/-- **Dominant-Strategy Incentive Compatibility (DSIC)** for the canonical VCG allocation rule
`M.vcgAlloc`. -/
theorem vcgAlloc_dsic [Nonempty I] (M : SpectrumMarket J K Ω I) (i : I)
    (θi θi' : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerUtility M.vcgAlloc i θi (Function.update θhat i θi') ≤
      M.sellerUtility M.vcgAlloc i θi (Function.update θhat i θi) :=
  M.vcg_dsic M.isVCGAllocRule_vcgAlloc i θi θi' θhat

/-- Truthful-profile **DSIC** for the canonical VCG allocation rule `M.vcgAlloc`. -/
theorem vcgAlloc_dsic_self [Nonempty I] (M : SpectrumMarket J K Ω I) (i : I)
    (θ : M.TypeProfile) (θi' : M.TypeSpace i) :
    M.sellerUtility M.vcgAlloc i (θ i) (Function.update θ i θi') ≤
      M.sellerUtility M.vcgAlloc i (θ i) θ :=
  M.vcg_dsic_self M.isVCGAllocRule_vcgAlloc i θ θi'

/-- **Allocative Efficiency** for the canonical VCG allocation rule `M.vcgAlloc`. -/
theorem vcgAlloc_allocative_efficiency [Nonempty I] (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) (hS : S ∈ M.sys.feasibleAllocs) :
    M.socialWelfareReal θ S ≤ M.socialWelfareReal θ (M.vcgAlloc θ) :=
  M.vcg_allocative_efficiency M.isVCGAllocRule_vcgAlloc θ S hS

/-- Extended-real **Allocative Efficiency** for the canonical VCG allocation rule `M.vcgAlloc`. -/
theorem vcgAlloc_allocative_efficiency_extended [Nonempty I] (M : SpectrumMarket J K Ω I)
    (θ : M.TypeProfile) (S : Finset Ω) :
    M.socialWelfare θ S ≤ M.socialWelfare θ (M.vcgAlloc θ) :=
  M.vcg_allocative_efficiency_extended M.isVCGAllocRule_vcgAlloc θ S

/-- **Individual Rationality (IR)** for the canonical VCG allocation rule `M.vcgAlloc`. -/
theorem vcgAlloc_individual_rationality [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    0 ≤ M.sellerUtility M.vcgAlloc i θi (Function.update θhat i θi) :=
  M.vcg_individual_rationality M.isVCGAllocRule_vcgAlloc i θi θhat

/-- Payment-vs-cost **Individual Rationality** for `M.vcgAlloc`. -/
theorem vcgAlloc_cost_le_payment [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.sellerCost i θi (M.localAlloc (M.vcgAlloc (Function.update θhat i θi)) i) ≤
      M.vcgPayment M.vcgAlloc i (Function.update θhat i θi) :=
  M.vcg_cost_le_payment M.isVCGAllocRule_vcgAlloc i θi θhat

/-- Truthful-profile **Individual Rationality** for `M.vcgAlloc`. -/
theorem vcgAlloc_individual_rationality_self [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θ : M.TypeProfile) :
    0 ≤ M.sellerUtility M.vcgAlloc i (θ i) θ :=
  M.vcg_individual_rationality_self M.isVCGAllocRule_vcgAlloc i θ

/-- Truthful-profile payment-vs-cost **Individual Rationality** for `M.vcgAlloc`. -/
theorem vcgAlloc_cost_le_payment_self [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θ : M.TypeProfile) :
    M.sellerCost i (θ i) (M.localAlloc (M.vcgAlloc θ) i) ≤
      M.vcgPayment M.vcgAlloc i θ :=
  M.vcg_cost_le_payment_self M.isVCGAllocRule_vcgAlloc i θ

/-- Non-negativity of VCG information rent for `M.vcgAlloc`. -/
theorem vcgAlloc_informationRent_nonneg [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) :
    0 ≤ M.informationRent M.vcgAlloc i θhat :=
  M.vcg_informationRent_nonneg M.isVCGAllocRule_vcgAlloc i θhat

/-- Reported-cost coverage for `M.vcgAlloc`. -/
theorem vcgAlloc_reportedCost_le_payment [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) :
    M.sellerCost i (θhat i) (M.localAlloc (M.vcgAlloc θhat) i) ≤
      M.vcgPayment M.vcgAlloc i θhat :=
  M.vcg_reportedCost_le_payment M.isVCGAllocRule_vcgAlloc i θhat

/-- Non-negativity of VCG payments `0 ≤ M.vcgPayment M.vcgAlloc i θhat` for `M.vcgAlloc`. -/
theorem vcgAlloc_payment_nonneg [Nonempty I] (M : SpectrumMarket J K Ω I)
    (i : I) (θhat : M.TypeProfile) :
    0 ≤ M.vcgPayment M.vcgAlloc i θhat :=
  M.vcg_payment_nonneg M.isVCGAllocRule_vcgAlloc i θhat

/-- Bundled statement of the reverse VCG mechanism properties for any efficient allocation rule
`alloc`: dominant-strategy incentive compatibility, allocative efficiency, individual
rationality, non-negative information rent, and non-negative payments. -/
theorem vcg_theorem (M : SpectrumMarket J K Ω I) {alloc : M.TypeProfile → Finset Ω}
    (halloc : M.IsVCGAllocRule alloc) :
    (∀ i θi θi' θhat,
      M.sellerUtility alloc i θi (Function.update θhat i θi') ≤
        M.sellerUtility alloc i θi (Function.update θhat i θi)) ∧
    (∀ θ S, S ∈ M.sys.feasibleAllocs →
      M.socialWelfareReal θ S ≤ M.socialWelfareReal θ (alloc θ)) ∧
    (∀ i θi θhat,
      0 ≤ M.sellerUtility alloc i θi (Function.update θhat i θi)) ∧
    (∀ i θhat, 0 ≤ M.informationRent alloc i θhat ∧ 0 ≤ M.vcgPayment alloc i θhat) :=
  ⟨fun i θi θi' θhat ↦ M.vcg_dsic halloc i θi θi' θhat,
   fun θ S hS ↦ M.vcg_allocative_efficiency halloc θ S hS,
   fun i θi θhat ↦ M.vcg_individual_rationality halloc i θi θhat,
   fun i θhat ↦ ⟨M.vcg_informationRent_nonneg halloc i θhat,
     M.vcg_payment_nonneg halloc i θhat⟩⟩

/-- Bundled statement of the reverse VCG mechanism properties specialized to the canonical
allocation rule `M.vcgAlloc`. -/
theorem vcgAlloc_theorem [Nonempty I] (M : SpectrumMarket J K Ω I) :
    (∀ i θi θi' θhat,
      M.sellerUtility M.vcgAlloc i θi (Function.update θhat i θi') ≤
        M.sellerUtility M.vcgAlloc i θi (Function.update θhat i θi)) ∧
    (∀ θ S, S ∈ M.sys.feasibleAllocs →
      M.socialWelfareReal θ S ≤ M.socialWelfareReal θ (M.vcgAlloc θ)) ∧
    (∀ i θi θhat,
      0 ≤ M.sellerUtility M.vcgAlloc i θi (Function.update θhat i θi)) ∧
    (∀ i θhat,
      0 ≤ M.informationRent M.vcgAlloc i θhat ∧ 0 ≤ M.vcgPayment M.vcgAlloc i θhat) :=
  M.vcg_theorem M.isVCGAllocRule_vcgAlloc

end ReverseVCG

end SpectrumMarket

/-! ### 2. Concrete AMSR-2 Spectrum Market Witness -/

section BenchmarkWitness

/-- Concrete three-channel, 300-tile, four-seller AMSR-2 Integrated Water Vapor (IWV) spectrum
procurement market built on `amsr2System`. Each active user `i : Fin 4` controls 75 tiles per
channel and reports a per-tile marginal opportunity cost function `θᵢ : Fin 3 × Fin 100 → ℝ`. -/
noncomputable def amsr2Market : SpectrumMarket (Fin 3) (Fin 1) (Fin 3 × Fin 100) (Fin 4) where
  sys := amsr2System
  valScale := 10000
  valScale_pos := by norm_num
  productWeight := fun _ ↦ 1
  productWeight_nonneg := fun _ ↦ zero_le_one
  owner := fun x ↦ ⟨x.2.val % 4, Nat.mod_lt _ (by decide)⟩
  TypeSpace := fun _ ↦ Fin 3 × Fin 100 → ℝ
  sellerCost := fun _ θ S ↦ ∑ x ∈ S, max 0 (θ x)
  sellerCost_mono := fun _ θ _ _ hS ↦
    Finset.sum_le_sum_of_subset_of_nonneg hS fun x _ _ ↦ le_max_left 0 (θ x)
  sellerCost_empty := fun _ _ ↦ Finset.sum_empty
  nonPivotalFeasible := fun i ↦ by
    refine ⟨Finset.univ.filter
        (fun x : Fin 3 × Fin 100 ↦
          (⟨x.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ i),
      Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [RadiometerSystem.mem_feasibleAllocs_iff, RadiometerSystem.isFeasibleAlloc_def]
      intro k
      fin_cases k
      have hcard :
          ((Finset.univ : Finset (Fin 100)).filter
            (fun y ↦ (⟨y.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ i)).card = 75 := by
        fin_cases i <;> decide
      have hchan : ∀ x : Fin 3 × Fin 100, amsr2System.tileChannel x = x.1 := fun _ ↦ rfl
      have htau : amsr2System.tau = 1 := rfl
      have hbase : ∀ j : Fin 3, amsr2System.baseBW j = 300 := fun _ ↦ rfl
      have hnoise : ∀ j : Fin 3, amsr2System.noiseConst j = 500 := fun _ ↦ rfl
      have hrfi : ∀ j : Fin 3, amsr2System.rfiPenalty j = 0 := fun _ ↦ rfl
      have hsens : ∀ (k : Fin 1) (j : Fin 3),
          amsr2System.sensitivity k j = ![0.45, -0.20, 0.05] j := fun _ _ ↦ rfl
      have hrmse : ∀ k : Fin 1, amsr2System.maxRmse k = 0.5 := fun _ ↦ rfl
      have hbw : ∀ j : Fin 3,
          amsr2System.effectiveBandwidth
            (Finset.univ.filter
              (fun x : Fin 3 × Fin 100 ↦
                (⟨x.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ i)) j = 525 := by
        intro j
        rw [RadiometerSystem.effectiveBandwidth_def]
        have hfilt :
            (Finset.univ.filter
                (fun x : Fin 3 × Fin 100 ↦
                  (⟨x.2.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ i)).filter
                (fun x ↦ amsr2System.tileChannel x = j) =
              ((Finset.univ : Finset (Fin 100)).filter
                (fun y ↦ (⟨y.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ i)).map
                  ⟨fun y ↦ (j, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
          ext ⟨a, b⟩
          simp_rw [Finset.mem_filter, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, hchan]
          constructor
          · rintro ⟨hne, rfl⟩
            exact ⟨b, hne, rfl⟩
          · rintro ⟨y, hne, hy⟩
            rcases Prod.mk.inj hy with ⟨rfl, rfl⟩
            exact ⟨hne, rfl⟩
        have hvol : ∀ x : Fin 3 × Fin 100, amsr2System.tileSpectralVolume x = 3 := by
          intro x
          rw [RadiometerSystem.tileSpectralVolume_def]
          change (1 : ℝ) * (1 / 20) * 60 = 3
          norm_num
        rw [hfilt, Finset.sum_map]
        simp only [hvol, Finset.sum_const, hcard, nsmul_eq_mul]
        rw [hbase, htau]
        norm_num
      rw [RadiometerSystem.retrievalVar_def]
      simp_rw [RadiometerSystem.channelTotalVar_def, RadiometerSystem.thermalNoiseVar_def,
        hbw, hnoise, htau, hrfi, hsens, hrmse]
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁
      rw [Optimization.mem_sellerItems_iff] at hx₂
      exact hx₁.2 hx₂

/-- Uniform unit per-tile opportunity cost profile (`$1` per tile) for `amsr2Market`. -/
def amsr2UnitCostProfile : amsr2Market.TypeProfile :=
  fun _ _ ↦ 1

/-- Under `amsr2Market`, the canonical VCG allocation is always mission-feasible. -/
theorem amsr2Market_vcgAlloc_mem_feasible (θhat : amsr2Market.TypeProfile) :
    amsr2Market.vcgAlloc θhat ∈ amsr2System.feasibleAllocs :=
  amsr2Market.vcgAlloc_mem_feasible θhat

/-- Under `amsr2Market`, the empty allocation is infeasible, so `amsr2Market.vcgAlloc θhat`
always procures a non-empty set of quiet tiles. -/
theorem amsr2Market_vcgAlloc_ne_empty (θhat : amsr2Market.TypeProfile) :
    amsr2Market.vcgAlloc θhat ≠ ∅ := by
  intro hempty
  have hmem := amsr2Market.vcgAlloc_mem_feasible θhat
  rw [hempty, RadiometerSystem.mem_feasibleAllocs_iff] at hmem
  exact amsr2System_not_isFeasibleAlloc_empty hmem

/-- Under `amsr2Market` with unit per-tile costs `amsr2UnitCostProfile`, the canonical VCG
allocation achieves strictly positive social welfare. -/
theorem amsr2Market_socialWelfare_pos :
    0 < amsr2Market.socialWelfareReal amsr2UnitCostProfile
      (amsr2Market.vcgAlloc amsr2UnitCostProfile) := by
  have huniv_mem : (Finset.univ : Finset (Fin 3 × Fin 100)) ∈ amsr2System.feasibleAllocs :=
    (RadiometerSystem.mem_feasibleAllocs_iff amsr2System Finset.univ).mpr
      amsr2System_isFeasibleAlloc_univ
  have heff := amsr2Market.vcgAlloc_allocative_efficiency amsr2UnitCostProfile
    Finset.univ huniv_mem
  have hchan : ∀ x : Fin 3 × Fin 100, amsr2System.tileChannel x = x.1 := fun _ ↦ rfl
  have htau : amsr2System.tau = 1 := rfl
  have hbase : ∀ j : Fin 3, amsr2System.baseBW j = 300 := fun _ ↦ rfl
  have hnoise : ∀ j : Fin 3, amsr2System.noiseConst j = 500 := fun _ ↦ rfl
  have hrfi : ∀ j : Fin 3, amsr2System.rfiPenalty j = 0 := fun _ ↦ rfl
  have hsens : ∀ (k : Fin 1) (j : Fin 3),
      amsr2System.sensitivity k j = ![0.45, -0.20, 0.05] j := fun _ _ ↦ rfl
  have hrmse : ∀ k : Fin 1, amsr2System.maxRmse k = 0.5 := fun _ ↦ rfl
  have hbw : ∀ j : Fin 3,
      amsr2System.effectiveBandwidth (Finset.univ : Finset (Fin 3 × Fin 100)) j = 600 := by
    intro j
    rw [RadiometerSystem.effectiveBandwidth_def]
    have hfilt :
        (Finset.univ : Finset (Fin 3 × Fin 100)).filter
            (fun x ↦ amsr2System.tileChannel x = j) =
          (Finset.univ : Finset (Fin 100)).map
            ⟨fun y ↦ (j, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, hchan]
      constructor
      · rintro rfl
        exact ⟨b, rfl⟩
      · rintro ⟨y, hy⟩
        exact (Prod.mk.inj hy).1.symm
    have hvol : ∀ x : Fin 3 × Fin 100, amsr2System.tileSpectralVolume x = 3 := by
      intro x
      rw [RadiometerSystem.tileSpectralVolume_def]
      change (1 : ℝ) * (1 / 20) * 60 = 3
      norm_num
    rw [hfilt, Finset.sum_map]
    simp only [hvol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hbase, htau]
    norm_num
  have hbuyer : amsr2Market.buyerValReal Finset.univ = 10000 * (0.25 - 0.245 * (500 / 600)) := by
    rw [SpectrumMarket.buyerValReal_def]
    simp only [amsr2Market, Fin.sum_univ_one, Fin.isValue, one_mul,
      RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
      RadiometerSystem.thermalNoiseVar_def]
    simp_rw [hbw, hnoise, htau, hrfi, hsens, hrmse]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hcost :
      ∑ i : Fin 4,
        amsr2Market.sellerCost i (amsr2UnitCostProfile i)
          (amsr2Market.localAlloc Finset.univ i) = 300 := by
    have hlocal : ∀ i : Fin 4,
        amsr2Market.sellerCost i (amsr2UnitCostProfile i)
          (amsr2Market.localAlloc Finset.univ i) = (amsr2Market.sellerTiles i).card := by
      intro i
      simp only [amsr2Market, SpectrumMarket.localAlloc_def, Finset.univ_inter,
        amsr2UnitCostProfile]
      norm_num
    simp_rw [hlocal]
    rw [← Nat.cast_sum, ← Finset.card_biUnion amsr2Market.sellerTiles_pairwiseDisjoint,
      amsr2Market.biUnion_sellerTiles_eq_univ]
    simp
  have hw_univ : amsr2Market.socialWelfareReal amsr2UnitCostProfile Finset.univ =
      10000 * (0.25 - 0.245 * (500 / 600)) - 300 := by
    rw [SpectrumMarket.socialWelfareReal_def, hbuyer, hcost]
  linarith

/-- Truthful reporting is a dominant strategy for every active user in `amsr2Market`. -/
theorem amsr2Market_dsic (i : Fin 4)
    (θi θi' : amsr2Market.TypeSpace i) (θhat : amsr2Market.TypeProfile) :
    amsr2Market.sellerUtility amsr2Market.vcgAlloc i θi (Function.update θhat i θi') ≤
      amsr2Market.sellerUtility amsr2Market.vcgAlloc i θi (Function.update θhat i θi) :=
  amsr2Market.vcgAlloc_dsic i θi θi' θhat

/-- Every active user receives non-negative utility under truthful reporting in `amsr2Market`. -/
theorem amsr2Market_individualRationality (i : Fin 4)
    (θi : amsr2Market.TypeSpace i) (θhat : amsr2Market.TypeProfile) :
    0 ≤ amsr2Market.sellerUtility amsr2Market.vcgAlloc i θi (Function.update θhat i θi) :=
  amsr2Market.vcgAlloc_individual_rationality i θi θhat

/-- Every active user receives a non-negative VCG payment in `amsr2Market`. -/
theorem amsr2Market_payment_nonneg (i : Fin 4) (θhat : amsr2Market.TypeProfile) :
    0 ≤ amsr2Market.vcgPayment amsr2Market.vcgAlloc i θhat :=
  amsr2Market.vcgAlloc_payment_nonneg i θhat

end BenchmarkWitness

end Papers.arxiv_2603_18776

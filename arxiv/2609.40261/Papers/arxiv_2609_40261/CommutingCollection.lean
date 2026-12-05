module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Rearrangement.PhaseSpace
public import PaperLib.LinearAlgebra.GeneralLinearGroup.RealMobius
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic

/-!
# Rotational Schemes of Special Type and Commuting Collections

This module formalizes rotational interval exchange schemes of special type, positive break sizes,
adjusted linear-fractional functions, formal commutation relations in $\mathrm{PSL}(2, \mathbb{R})$
along dual cycles, endpoint determination for real linear-fractional interval exchange
transformations with stationary endpoints at the origin, and concrete non-affine $N = 1$ (`Fin 2`)
and $N = 2$ (`Fin 4`) witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.IsSpecialRotationalScheme`,
  `Papers.arxiv_2609_40261.IsSpecialRotationalScheme.dual`,
  `Papers.arxiv_2609_40261.cycleStationary`, `Papers.arxiv_2609_40261.dualCycleStationary`,
  `Papers.arxiv_2609_40261.dualCycleStationaryIdx`,
  `Papers.arxiv_2609_40261.statEquivCycle`, `Papers.arxiv_2609_40261.statEquivDualCycle`
* `Papers.arxiv_2609_40261.IsPositiveBreakSizes`, `Papers.arxiv_2609_40261.adjustedFunc`,
  `Papers.arxiv_2609_40261.chainComp`,
  `Papers.arxiv_2609_40261.chainComp_adjustedFunc_cycleTopArc_dual`,
  `Papers.arxiv_2609_40261.IsCommutingCollection`
* `Papers.arxiv_2609_40261.IsStationaryLFRealization`,
  `Papers.arxiv_2609_40261.dualStepPSL`, `Papers.arxiv_2609_40261.dualOrbitEval`,
  `Papers.arxiv_2609_40261.IsStationaryLFRealization.eq_of_isSpecialRotationalScheme`
* `Papers.arxiv_2609_40261.fin2WitnessCollection`,
  `Papers.arxiv_2609_40261.isCommutingCollection_fin2WitnessCollection`,
  `Papers.arxiv_2609_40261.isStationaryLFRealization_fin2Witness`,
  `Papers.arxiv_2609_40261.fin4SpecialScheme`,
  `Papers.arxiv_2609_40261.fin4WitnessCollection`,
  `Papers.arxiv_2609_40261.isCommutingCollection_fin4WitnessCollection`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Section 3, Subsection 3.1
  (`\label{subsect:commuting_collections}`, lines 303--345), formal commutation relations
  `\eqref{eq:commutation}` (lines 322--324), and dual-cycle endpoint determination (lines 343--344).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

/-! ### 1. Spatial arc list characterizations and rotational schemes of special type -/

private lemma arc_list_eq_of_pow {𝒜 : Type*} {τ : IRScheme 𝒜} {s : IRSide} {u₀ u₁ : IRLabel 𝒜}
    {arc xs : List 𝒜} (harc : arc ≠ []) (hxs : xs ≠ [])
    (hpair : ∀ i (hi : i < arc.length), (arc[i], s) = (τ ^ i) u₀)
    (harc_last : (arc[arc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil harc) Nat.one_pos),
      s) = u₁)
    (hu₁_flip : (τ u₁).2 = s.flip) (hu₀ : u₀ = (xs[0]'(List.length_pos_of_ne_nil hxs), s))
    (hstep : ∀ i (hi : i + 1 < xs.length), τ (xs[i], s) = (xs[i + 1], s))
    (hxs_last : (τ (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hxs) Nat.one_pos),
      s)).2 = s.flip) : arc = xs := by
  have harc_pos := List.length_pos_of_ne_nil harc
  have hxs_pos := List.length_pos_of_ne_nil hxs
  have hpow : ∀ i (hi : i < xs.length), (τ ^ i) u₀ = (xs[i], s) := fun i hi ↦ by
    induction i with
    | zero => simpa using hu₀
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hi), hstep i hi]
  have hget : ∀ i (h₁ : i < arc.length) (h₂ : i < xs.length), arc[i]'h₁ = xs[i]'h₂ :=
    fun i h₁ h₂ ↦ congrArg Prod.fst ((hpair i h₁).trans (hpow i h₂))
  refine List.ext_getElem ?_ hget
  rcases Nat.lt_trichotomy arc.length xs.length with hlt | heq | hgt
  · have hm1 : arc.length - 1 + 1 < xs.length := by omega
    have hst := hstep (arc.length - 1) hm1
    rw [← hget _ (Nat.sub_lt harc_pos Nat.one_pos) (Nat.lt_of_succ_lt hm1), harc_last] at hst
    exact False.elim (s.flip_ne_self (hu₁_flip.symm.trans (congrArg Prod.snd hst)))
  · exact heq
  · have hx1 : xs.length - 1 + 1 < arc.length := by omega
    have hst : τ (arc[xs.length - 1]'(Nat.lt_of_succ_lt hx1), s) = (arc[xs.length - 1 + 1], s) := by
      rw [hpair _ (Nat.lt_of_succ_lt hx1), hpair _ hx1, ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [hget _ (Nat.lt_of_succ_lt hx1) (Nat.sub_lt hxs_pos Nat.one_pos)] at hst
    exact False.elim (s.flip_ne_self (hxs_last.symm.trans (congrArg Prod.snd hst)))

section ArcListCharacterization
variable {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜} {c : Quotient (Equiv.Perm.SameCycle.setoid σ)}

/-- Step characterization of `cycleTopArc σ c` on a two-arc cycle. -/
theorem cycleTopArc_eq_of_steps (hc : IsTwoArcIRCycle σ c) {as : List 𝒜} (has : as ≠ [])
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
      (as[0]'(List.length_pos_of_ne_nil has), .b) = c)
    (hfirst : (σ⁻¹ (as[0]'(List.length_pos_of_ne_nil has), .b)).2 = .e)
    (hstep : ∀ i (hi : i + 1 < as.length), σ (as[i], .b) = (as[i + 1], .b))
    (hlast : (σ (as[as.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil has) Nat.one_pos),
      .b)).2 = .e) : cycleTopArc σ c = as :=
  arc_list_eq_of_pow (cycleTopArc_ne_nil hc) has (fun _ hi ↦ cycleTopArc_getElem_pair hc hi)
    (Prod.ext (cycleTopArc_getElem_last hc) (cycleLastB_snd hc).symm) (apply_cycleLastB_snd hc)
    (cycleFirstB_eq hc hmk rfl hfirst) hstep hlast

/-- Step characterization of `cycleBotArc σ c` on a two-arc cycle. -/
theorem cycleBotArc_eq_of_steps (hc : IsTwoArcIRCycle σ c) {bs : List 𝒜} (hbs : bs ≠ [])
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
      (bs[0]'(List.length_pos_of_ne_nil hbs), .e) = c)
    (hfirst : (σ (bs[0]'(List.length_pos_of_ne_nil hbs), .e)).2 = .b)
    (hstep : ∀ i (hi : i + 1 < bs.length), σ (bs[i + 1], .e) = (bs[i], .e))
    (hlast : (σ⁻¹ (bs[bs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hbs) Nat.one_pos),
      .e)).2 = .b) : cycleBotArc σ c = bs :=
  arc_list_eq_of_pow (τ := σ⁻¹) (cycleBotArc_ne_nil hc) hbs
    (fun _ hi ↦ cycleBotArc_getElem_pair hc hi)
    (Prod.ext (cycleBotArc_getElem_last hc) (cycleRightE_snd hc).symm)
    (by rw [symm_cycleRightE]; exact cycleLastB_snd hc) (cycleLastE_eq hc hmk rfl hfirst)
    (fun i hi ↦ Equiv.Perm.inv_eq_iff_eq.mpr (hstep i hi).symm) hlast

theorem cycleTopArc_eq_pair (hc : IsTwoArcIRCycle σ c) {α β : 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) = c)
    (hfirst : (σ⁻¹ (α, .b)).2 = .e) (hstep : σ (α, .b) = (β, .b))
    (hlast : (σ (β, .b)).2 = .e) : cycleTopArc σ c = [α, β] :=
  cycleTopArc_eq_of_steps hc (by simp) hmk hfirst (fun i hi ↦ by
    obtain rfl : i = 0 := by simp at hi; omega
    exact hstep) hlast

theorem cycleBotArc_eq_pair (hc : IsTwoArcIRCycle σ c) {α β : 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) = c)
    (hfirst : (σ (α, .e)).2 = .b) (hstep : σ (β, .e) = (α, .e))
    (hlast : (σ⁻¹ (β, .e)).2 = .b) : cycleBotArc σ c = [α, β] :=
  cycleBotArc_eq_of_steps hc (by simp) hmk hfirst (fun i hi ↦ by
    obtain rfl : i = 0 := by simp at hi; omega
    exact hstep) hlast

end ArcListCharacterization

section SpecialRotational
variable {𝒜 : Type*} [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜}

/-- A rotational interval exchange scheme `σ` on `𝒜` is of *special type* with stationary subset
`stat : Set 𝒜` if `|𝒜| = 2N` and `|stat| = N` (`N ≥ 1`), and every cycle of `σ` and of
`dualIRScheme σ` contains a unique stationary beginning element `(ω, .b)` with `ω ∈ stat`. -/
@[expose] def IsSpecialRotationalScheme (σ : IRScheme 𝒜) (stat : Set 𝒜) : Prop :=
  IsRotationalIRScheme σ ∧ (∃ N ≥ 1, Fintype.card 𝒜 = 2 * N ∧ Nat.card stat = N) ∧
    (∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ),
      ∃! ω : 𝒜, ω ∈ stat ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (ω, .b) = c) ∧
    (∀ z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)),
      ∃! ω : 𝒜, ω ∈ stat ∧
        Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b) = z)

theorem isSpecialRotationalScheme_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) :
    IsSpecialRotationalScheme σ stat ↔
      IsRotationalIRScheme σ ∧ (∃ N ≥ 1, Fintype.card 𝒜 = 2 * N ∧ Nat.card stat = N) ∧
        (∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ),
          ∃! ω : 𝒜, ω ∈ stat ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (ω, .b) = c) ∧
        (∀ z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)),
          ∃! ω : 𝒜, ω ∈ stat ∧
            Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b) = z) := by rfl

theorem IsSpecialRotationalScheme.dual (h : IsSpecialRotationalScheme σ stat) :
    IsSpecialRotationalScheme (dualIRScheme σ) stat :=
  ⟨(isRotationalIRScheme_dual_iff σ).mpr h.1, h.2.1, h.2.2.2,
    by rw [dualIRScheme_dualIRScheme]; exact h.2.2.1⟩

@[simp] theorem isSpecialRotationalScheme_dual_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) :
    IsSpecialRotationalScheme (dualIRScheme σ) stat ↔ IsSpecialRotationalScheme σ stat :=
  ⟨fun h ↦ dualIRScheme_dualIRScheme σ ▸ h.dual, IsSpecialRotationalScheme.dual⟩

theorem IsSpecialRotationalScheme.rotational (h : IsSpecialRotationalScheme σ stat) :
    IsRotationalIRScheme σ := h.1
theorem IsSpecialRotationalScheme.isTwoArcIRScheme (h : IsSpecialRotationalScheme σ stat) :
    IsTwoArcIRScheme σ := h.1.1.2
theorem IsSpecialRotationalScheme.isTwoArcIRScheme_dual (h : IsSpecialRotationalScheme σ stat) :
    IsTwoArcIRScheme (dualIRScheme σ) := h.1.2.2
theorem IsSpecialRotationalScheme.one_le_card_stat (h : IsSpecialRotationalScheme σ stat) :
    1 ≤ Nat.card stat := by obtain ⟨N, hN, -, hstat⟩ := h.2.1; omega
theorem IsSpecialRotationalScheme.card_alphabet_eq (h : IsSpecialRotationalScheme σ stat) :
    Fintype.card 𝒜 = 2 * Nat.card stat := by obtain ⟨N, -, hcard, hstat⟩ := h.2.1; rw [hcard, hstat]

/-- The unique stationary symbol `ω ∈ stat` with `(ω, .b)` in cycle `c` of `σ`. -/
noncomputable def cycleStationary (hspec : IsSpecialRotationalScheme σ stat)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : 𝒜 :=
  Classical.choose (hspec.2.2.1 c).exists
theorem cycleStationary_mem (hspec : IsSpecialRotationalScheme σ stat)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : cycleStationary hspec c ∈ stat :=
  (Classical.choose_spec (hspec.2.2.1 c).exists).1
theorem cycleStationary_mk (hspec : IsSpecialRotationalScheme σ stat)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleStationary hspec c, .b) = c :=
  (Classical.choose_spec (hspec.2.2.1 c).exists).2
theorem cycleStationary_eq (hspec : IsSpecialRotationalScheme σ stat)
    {c : Quotient (Equiv.Perm.SameCycle.setoid σ)} {ω : 𝒜} (hω : ω ∈ stat)
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (ω, .b) = c) :
    cycleStationary hspec c = ω :=
  (hspec.2.2.1 c).unique ⟨cycleStationary_mem hspec c, cycleStationary_mk hspec c⟩ ⟨hω, hmk⟩
@[simp] theorem cycleStationary_mk_of_mem (hspec : IsSpecialRotationalScheme σ stat) {ω : 𝒜}
    (hω : ω ∈ stat) :
    cycleStationary hspec (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (ω, .b)) = ω :=
  cycleStationary_eq hspec hω rfl

/-- The unique stationary symbol `ω ∈ stat` with `(ω, .b)` in cycle `z` of `dualIRScheme σ`. -/
noncomputable def dualCycleStationary (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) : 𝒜 :=
  cycleStationary hspec.dual z
theorem dualCycleStationary_mem (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    dualCycleStationary hspec z ∈ stat := cycleStationary_mem hspec.dual z
theorem dualCycleStationary_mk (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))
      (dualCycleStationary hspec z, .b) = z := cycleStationary_mk hspec.dual z
theorem dualCycleStationary_eq (hspec : IsSpecialRotationalScheme σ stat)
    {z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))} {ω : 𝒜} (hω : ω ∈ stat)
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b) = z) :
    dualCycleStationary hspec z = ω := cycleStationary_eq hspec.dual hω hmk
@[simp] theorem dualCycleStationary_mk_of_mem (hspec : IsSpecialRotationalScheme σ stat) {ω : 𝒜}
    (hω : ω ∈ stat) :
    dualCycleStationary hspec
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b)) = ω :=
  cycleStationary_mk_of_mem hspec.dual hω
theorem dualCycleStationary_mem_cycleTopArc (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    dualCycleStationary hspec z ∈ cycleTopArc (dualIRScheme σ) z :=
  (mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mpr (dualCycleStationary_mk hspec z)

/-- The index `k` of `dualCycleStationary hspec z` inside `cycleTopArc (dualIRScheme σ) z`. -/
noncomputable def dualCycleStationaryIdx (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) : ℕ :=
  Classical.choose (List.mem_iff_getElem.mp (dualCycleStationary_mem_cycleTopArc hspec z))
theorem dualCycleStationaryIdx_lt (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    dualCycleStationaryIdx hspec z < (cycleTopArc (dualIRScheme σ) z).length :=
  (Classical.choose_spec (List.mem_iff_getElem.mp (dualCycleStationary_mem_cycleTopArc hspec z))).1
@[simp] theorem cycleTopArc_getElem_dualCycleStationaryIdx
    (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    (cycleTopArc (dualIRScheme σ) z)[dualCycleStationaryIdx hspec z]'
      (dualCycleStationaryIdx_lt hspec z) = dualCycleStationary hspec z :=
  (Classical.choose_spec (List.mem_iff_getElem.mp (dualCycleStationary_mem_cycleTopArc hspec z))).2

theorem cycleTopArc_dual_getElem_mem_stat_iff (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {j : ℕ}
    (hj : j < (cycleTopArc (dualIRScheme σ) z).length) :
    (cycleTopArc (dualIRScheme σ) z)[j] ∈ stat ↔ j = dualCycleStationaryIdx hspec z := by
  refine ⟨fun hmem ↦ ?_, fun hjeq ↦ hjeq ▸ (cycleTopArc_getElem_dualCycleStationaryIdx hspec z).symm
    ▸ dualCycleStationary_mem hspec z⟩
  have hmk := (mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hj)
  have heq := (dualCycleStationary_eq hspec hmem hmk).symm.trans
    (cycleTopArc_getElem_dualCycleStationaryIdx hspec z).symm
  exact (List.Nodup.getElem_inj_iff (nodup_cycleTopArc (hspec.isTwoArcIRScheme_dual z))).mp heq

/-- Canonical bijection between `stat` and cycles of `σ` via `ω ↦ ⟦(ω, .b)⟧`. -/
noncomputable def statEquivCycle (hspec : IsSpecialRotationalScheme σ stat) :
    stat ≃ Quotient (Equiv.Perm.SameCycle.setoid σ) where
  toFun ω := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (ω.1, .b)
  invFun c := ⟨cycleStationary hspec c, cycleStationary_mem hspec c⟩
  left_inv ω := Subtype.ext (cycleStationary_mk_of_mem hspec ω.2)
  right_inv c := cycleStationary_mk hspec c
@[simp] theorem statEquivCycle_apply (hspec : IsSpecialRotationalScheme σ stat) (ω : stat) :
    statEquivCycle hspec ω = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (ω.1, .b) := by rfl
@[simp] theorem statEquivCycle_symm_coe (hspec : IsSpecialRotationalScheme σ stat)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ((statEquivCycle hspec).symm c : 𝒜) = cycleStationary hspec c := by rfl

/-- Canonical bijection between `stat` and cycles of `dualIRScheme σ` via `ω ↦ ⟦(ω, .b)⟧`. -/
noncomputable def statEquivDualCycle (hspec : IsSpecialRotationalScheme σ stat) :
    stat ≃ Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) :=
  statEquivCycle hspec.dual
@[simp] theorem statEquivDualCycle_apply (hspec : IsSpecialRotationalScheme σ stat) (ω : stat) :
    statEquivDualCycle hspec ω =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω.1, .b) := by rfl
@[simp] theorem statEquivDualCycle_symm_coe (hspec : IsSpecialRotationalScheme σ stat)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    ((statEquivDualCycle hspec).symm z : 𝒜) = dualCycleStationary hspec z := by rfl

theorem IsSpecialRotationalScheme.card_cycles_eq (hspec : IsSpecialRotationalScheme σ stat) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = Nat.card stat :=
  Nat.card_congr (statEquivCycle hspec).symm
theorem IsSpecialRotationalScheme.card_dualCycles_eq (hspec : IsSpecialRotationalScheme σ stat) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) = Nat.card stat :=
  hspec.dual.card_cycles_eq

end SpecialRotational

/-! ### 2. Break sizes, adjusted functions, arc compositions, and commuting collections -/

section CommutingCollection
variable {𝒜 : Type*}

/-- Predicate asserting that `ν : 𝒜 → ℝ` assigns positive break sizes `0 < ν ω` on `stat`. -/
@[expose] def IsPositiveBreakSizes (stat : Set 𝒜) (ν : 𝒜 → ℝ) : Prop := ∀ ω ∈ stat, 0 < ν ω
theorem isPositiveBreakSizes_iff (stat : Set 𝒜) (ν : 𝒜 → ℝ) :
    IsPositiveBreakSizes stat ν ↔ ∀ ω ∈ stat, 0 < ν ω := by rfl

/-- Adjusted functions $\tilde F_\alpha = F_\alpha \circ \nu_\alpha \mathrm{Id}$ for `α ∈ stat`
(`0 < ν α`) and $\tilde F_\alpha = F_\alpha$ otherwise. -/
noncomputable def adjustedFunc (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F : 𝒜 → PSL(2, ℝ)) (α : 𝒜) :
    PSL(2, ℝ) :=
  @dite _ (α ∈ stat ∧ 0 < ν α) (Classical.propDecidable _)
    (fun h ↦ F α * ProjectiveSpecialLinearGroup.scaleDiag (ν α) h.2) (fun _ ↦ F α)
theorem adjustedFunc_def (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F : 𝒜 → PSL(2, ℝ)) (α : 𝒜) :
    adjustedFunc stat ν F α =
      @dite _ (α ∈ stat ∧ 0 < ν α) (Classical.propDecidable _)
        (fun h ↦ F α * ProjectiveSpecialLinearGroup.scaleDiag (ν α) h.2) (fun _ ↦ F α) := by rfl
@[simp] theorem adjustedFunc_of_mem {stat : Set 𝒜} {ν : 𝒜 → ℝ} (F : 𝒜 → PSL(2, ℝ))
    {ω : 𝒜} (hω : ω ∈ stat) (hν : 0 < ν ω) :
    adjustedFunc stat ν F ω = F ω * ProjectiveSpecialLinearGroup.scaleDiag (ν ω) hν :=
  dite_eq_left ⟨hω, hν⟩
theorem IsPositiveBreakSizes.adjustedFunc_of_mem {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) {ω : 𝒜} (hω : ω ∈ stat) :
    adjustedFunc stat ν F ω = F ω * ProjectiveSpecialLinearGroup.scaleDiag (ν ω) (hν ω hω) :=
  Papers.arxiv_2609_40261.adjustedFunc_of_mem F hω (hν ω hω)
@[simp] theorem adjustedFunc_of_notMem {stat : Set 𝒜} {ν : 𝒜 → ℝ} (F : 𝒜 → PSL(2, ℝ))
    {α : 𝒜} (hα : α ∉ stat) : adjustedFunc stat ν F α = F α := dite_eq_right fun h ↦ hα h.1

theorem adjustedFunc_congr_apply {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F G : 𝒜 → PSL(2, ℝ)} {α : 𝒜}
    (hFG : F α = G α) : adjustedFunc stat ν F α = adjustedFunc stat ν G α := by
  by_cases h : α ∈ stat ∧ 0 < ν α <;>
    [rw [adjustedFunc_def, adjustedFunc_def, dite_eq_left h, dite_eq_left h, hFG];
     rw [adjustedFunc_def, adjustedFunc_def, dite_eq_right h, dite_eq_right h, hFG]]

theorem adjustedFunc_apply_eq_mul_of_eq (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F G : 𝒜 → PSL(2, ℝ))
    (g : PSL(2, ℝ)) {β : 𝒜} (hG : G β = g * F β) :
    adjustedFunc stat ν G β = g * adjustedFunc stat ν F β := by
  by_cases h : β ∈ stat ∧ 0 < ν β <;>
    [rw [adjustedFunc_def, adjustedFunc_def, dite_eq_left h, dite_eq_left h, hG, mul_assoc];
     rw [adjustedFunc_def, adjustedFunc_def, dite_eq_right h, dite_eq_right h, hG]]

@[simp] theorem evalReal_adjustedFunc_zero (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F : 𝒜 → PSL(2, ℝ))
    (α : 𝒜) :
    ProjectiveSpecialLinearGroup.evalReal (adjustedFunc stat ν F α) 0 =
      ProjectiveSpecialLinearGroup.evalReal (F α) 0 := by
  by_cases h : α ∈ stat ∧ 0 < ν α
  · rw [adjustedFunc_of_mem F h.1 h.2, ProjectiveSpecialLinearGroup.evalReal_def, mul_smul,
      ProjectiveSpecialLinearGroup.scaleDiag_smul_coe, mul_zero,
      ← ProjectiveSpecialLinearGroup.evalReal_def]
  · rw [adjustedFunc_def, dite_eq_right h]

/-- Ordered composition $G_{\gamma_s} \circ \dots \circ G_{\gamma_1}$ in `PSL(2, ℝ)` along a spatial
arc list `[\gamma_1, \dots, \gamma_s]`. -/
@[expose] def chainComp (G : 𝒜 → PSL(2, ℝ)) : List 𝒜 → PSL(2, ℝ)
  | [] => 1
  | α :: l => chainComp G l * G α
@[simp] theorem chainComp_nil (G : 𝒜 → PSL(2, ℝ)) : chainComp G [] = 1 := by rfl
@[simp] theorem chainComp_cons (G : 𝒜 → PSL(2, ℝ)) (α : 𝒜) (l : List 𝒜) :
    chainComp G (α :: l) = chainComp G l * G α := by rfl
theorem chainComp_singleton (G : 𝒜 → PSL(2, ℝ)) (α : 𝒜) :
    chainComp G [α] = G α := one_mul (G α)
theorem chainComp_pair (G : 𝒜 → PSL(2, ℝ)) (α β : 𝒜) :
    chainComp G [α, β] = G β * G α := by rw [chainComp_cons, chainComp_singleton]
@[simp] theorem chainComp_append (G : 𝒜 → PSL(2, ℝ)) (l₁ l₂ : List 𝒜) :
    chainComp G (l₁ ++ l₂) = chainComp G l₂ * chainComp G l₁ := by
  induction l₁ with
  | nil => simp
  | cons α l ih => rw [List.cons_append, chainComp_cons, chainComp_cons, ih, mul_assoc]
theorem chainComp_eq_reverse_map_prod (G : 𝒜 → PSL(2, ℝ)) (l : List 𝒜) :
    chainComp G l = (l.reverse.map G).prod := by
  induction l with | nil => rfl | cons α l ih => simp [ih]
theorem chainComp_congr {G₁ G₂ : 𝒜 → PSL(2, ℝ)} {l : List 𝒜}
    (h : ∀ α ∈ l, G₁ α = G₂ α) : chainComp G₁ l = chainComp G₂ l := by
  induction l with
  | nil => rfl
  | cons α l ih =>
    rw [chainComp_cons, chainComp_cons, h α List.mem_cons_self,
      ih fun β hβ ↦ h β (List.mem_cons_of_mem α hβ)]
theorem inv_chainComp (G : 𝒜 → PSL(2, ℝ)) (l : List 𝒜) :
    (chainComp G l)⁻¹ = chainComp (fun α ↦ (G α)⁻¹) l.reverse := by
  induction l with | nil => simp | cons α l ih => simp [ih]

theorem chainComp_adjustedFunc_cycleTopArc_dual [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {ν : 𝒜 → ℝ} (hspec : IsSpecialRotationalScheme σ stat) (hν : IsPositiveBreakSizes stat ν)
    (F : 𝒜 → PSL(2, ℝ)) (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    let as := cycleTopArc (dualIRScheme σ) z
    let k := dualCycleStationaryIdx hspec z
    let ω := dualCycleStationary hspec z
    chainComp (adjustedFunc stat ν F) as =
      chainComp F (as.drop (k + 1)) *
        (F ω * ProjectiveSpecialLinearGroup.scaleDiag (ν ω)
          (hν ω (dualCycleStationary_mem hspec z))) *
        chainComp F (as.take k) := by
  intro as k ω
  have hk : k < as.length := dualCycleStationaryIdx_lt hspec z
  have hω_eq : as[k]'hk = ω := cycleTopArc_getElem_dualCycleStationaryIdx hspec z
  have hsplit : as = as.take k ++ [ω] ++ as.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hω_eq, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have htake : chainComp (adjustedFunc stat ν F) (as.take k) = chainComp F (as.take k) := by
    refine chainComp_congr fun α hα ↦ adjustedFunc_of_notMem F fun hmem ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
    have hj_lt_k : j < k := lt_of_lt_of_le hj (List.length_take_le k as)
    rw [List.getElem_take] at hmem
    exact hj_lt_k.ne ((cycleTopArc_dual_getElem_mem_stat_iff hspec z (lt_trans hj_lt_k hk)).mp hmem)
  have hdrop : chainComp (adjustedFunc stat ν F) (as.drop (k + 1)) =
      chainComp F (as.drop (k + 1)) := by
    refine chainComp_congr fun α hα ↦ adjustedFunc_of_notMem F fun hmem ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
    rw [List.length_drop] at hj; rw [List.getElem_drop] at hmem
    have hj_lt : k + 1 + j < as.length := by omega
    have hjk : k + 1 + j = k := (cycleTopArc_dual_getElem_mem_stat_iff hspec z hj_lt).mp hmem
    omega
  conv_lhs => rw [hsplit]
  rw [chainComp_append, chainComp_append, hdrop, htake, chainComp_singleton,
    hν.adjustedFunc_of_mem F (dualCycleStationary_mem hspec z), ← mul_assoc]

/-- A collection `F : 𝒜 → PSL(2, ℝ)` is a *commuting collection* for `(σ, stat, ν)` if `ν` assigns
positive break sizes on `stat` and `F` satisfies `\eqref{eq:commutation}` along every dual cycle. -/
@[expose] def IsCommutingCollection (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ)
    (F : 𝒜 → PSL(2, ℝ)) : Prop :=
  IsPositiveBreakSizes stat ν ∧
    ∀ z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)),
      chainComp (adjustedFunc stat ν F) (cycleTopArc (dualIRScheme σ) z) =
        chainComp F (cycleBotArc (dualIRScheme σ) z)
theorem isCommutingCollection_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ)
    (F : 𝒜 → PSL(2, ℝ)) :
    IsCommutingCollection σ stat ν F ↔
      IsPositiveBreakSizes stat ν ∧
        ∀ z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)),
          chainComp (adjustedFunc stat ν F) (cycleTopArc (dualIRScheme σ) z) =
            chainComp F (cycleBotArc (dualIRScheme σ) z) := by rfl
theorem IsCommutingCollection.positiveBreakSizes {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {F : 𝒜 → PSL(2, ℝ)} (h : IsCommutingCollection σ stat ν F) : IsPositiveBreakSizes stat ν := h.1
theorem IsCommutingCollection.commutation_eq {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    {F : 𝒜 → PSL(2, ℝ)} (h : IsCommutingCollection σ stat ν F)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    chainComp (adjustedFunc stat ν F) (cycleTopArc (dualIRScheme σ) z) =
      chainComp F (cycleBotArc (dualIRScheme σ) z) := h.2 z

end CommutingCollection

/-! ### 3. Endpoint determination along dual cycles -/

section EndpointDetermination
variable {𝒜 : Type*}

/-- An endpoint vector `x : IRLabel 𝒜 → ℝ` realizes `(σ, stat, F)` as a pole-free real
linear-fractional interval rearrangement with stationary endpoints fixed at `0`. -/
@[expose] def IsStationaryLFRealization (σ : IRScheme 𝒜) (stat : Set 𝒜) (F : 𝒜 → PSL(2, ℝ))
    (x : IRLabel 𝒜 → ℝ) : Prop :=
  IREEndpointPositive σ x ∧ (∀ ω ∈ stat, x (ω, .b) = 0) ∧
    ∀ α : 𝒜,
      ProjectiveSpecialLinearGroup.HasNoPoleOn (F α) (Set.Icc (x (α, .b)) (x (σ (α, .b)))) ∧
        ProjectiveSpecialLinearGroup.evalReal (F α) (x (α, .b)) = x (σ (α, .e)) ∧
        ProjectiveSpecialLinearGroup.evalReal (F α) (x (σ (α, .b))) = x (α, .e)
theorem isStationaryLFRealization_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) (F : 𝒜 → PSL(2, ℝ))
    (x : IRLabel 𝒜 → ℝ) :
    IsStationaryLFRealization σ stat F x ↔
      IREEndpointPositive σ x ∧ (∀ ω ∈ stat, x (ω, .b) = 0) ∧
        ∀ α : 𝒜,
          ProjectiveSpecialLinearGroup.HasNoPoleOn (F α) (Set.Icc (x (α, .b)) (x (σ (α, .b)))) ∧
            ProjectiveSpecialLinearGroup.evalReal (F α) (x (α, .b)) = x (σ (α, .e)) ∧
            ProjectiveSpecialLinearGroup.evalReal (F α) (x (σ (α, .b))) = x (α, .e) := by rfl

/-- One-step `PSL(2, ℝ)` transition element along a dual cycle (`F α` on `.b`, `(F α)⁻¹` on `.e`).
-/
@[expose] def dualStepPSL (F : 𝒜 → PSL(2, ℝ)) : IRLabel 𝒜 → PSL(2, ℝ)
  | (α, .b) => F α
  | (α, .e) => (F α)⁻¹
@[simp] theorem dualStepPSL_b (F : 𝒜 → PSL(2, ℝ)) (α : 𝒜) : dualStepPSL F (α, .b) = F α := by rfl
@[simp] theorem dualStepPSL_e (F : 𝒜 → PSL(2, ℝ)) (α : 𝒜) :
    dualStepPSL F (α, .e) = (F α)⁻¹ := by rfl

/-- Consecutive evaluation of `dualStepPSL F` along the `dualIRScheme σ`-orbit starting at `l`. -/
noncomputable def dualOrbitEval (σ : IRScheme 𝒜) (F : 𝒜 → PSL(2, ℝ)) (l : IRLabel 𝒜) :
    ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t =>
    ProjectiveSpecialLinearGroup.evalReal (dualStepPSL F (((dualIRScheme σ) ^ n) l))
      (dualOrbitEval σ F l n t)

theorem IsStationaryLFRealization.apply_dualIRScheme {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {F : 𝒜 → PSL(2, ℝ)} {x : IRLabel 𝒜 → ℝ} (hx : IsStationaryLFRealization σ stat F x)
    (l : IRLabel 𝒜) :
    x (dualIRScheme σ l) = ProjectiveSpecialLinearGroup.evalReal (dualStepPSL F l) (x l) := by
  rcases l with ⟨α, s⟩; cases s with
  | b => rw [dualIRScheme_apply_b, dualStepPSL_b]; exact (hx.2.2 α).2.1.symm
  | e =>
    rw [dualIRScheme_apply_e, dualStepPSL_e, ← (hx.2.2 α).2.2]
    exact (ProjectiveSpecialLinearGroup.evalReal_inv_evalReal
      (ProjectiveSpecialLinearGroup.hasNoPoleOn_iff.mp (hx.2.2 α).1 _ ⟨(hx.1 α).1.le, le_rfl⟩)).symm

theorem IsStationaryLFRealization.pow_dualIRScheme_stationary {σ : IRScheme 𝒜} {stat : Set 𝒜}
    {F : 𝒜 → PSL(2, ℝ)} {x : IRLabel 𝒜 → ℝ} (hx : IsStationaryLFRealization σ stat F x)
    {ω : 𝒜} (hω : ω ∈ stat) (n : ℕ) :
    x (((dualIRScheme σ) ^ n) (ω, .b)) = dualOrbitEval σ F (ω, .b) n 0 := by
  induction n with
  | zero => simp [dualOrbitEval, hx.2.1 ω hω]
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hx.apply_dualIRScheme, ih, dualOrbitEval]

/-- **Endpoint uniqueness for linear-fractional IETs of special rotational schemes:** any two
endpoint vectors `x₁, x₂` realizing `(σ, stat, F)` with stationary endpoints fixed at `0` satisfy
`x₁ = x₂`. -/
theorem IsStationaryLFRealization.eq_of_isSpecialRotationalScheme [Fintype 𝒜] {σ : IRScheme 𝒜}
    {stat : Set 𝒜} {F : 𝒜 → PSL(2, ℝ)} {x₁ x₂ : IRLabel 𝒜 → ℝ}
    (hspec : IsSpecialRotationalScheme σ stat) (hx₁ : IsStationaryLFRealization σ stat F x₁)
    (hx₂ : IsStationaryLFRealization σ stat F x₂) : x₁ = x₂ := by
  funext l
  let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) l
  have hsame := Quotient.exact (dualCycleStationary_mk hspec z)
  obtain ⟨n, -, hn⟩ := hsame.exists_pos_pow_eq_of_mem_periodicPts
    ((dualIRScheme σ).injective.mem_periodicPts _)
  rw [← hn, hx₁.pow_dualIRScheme_stationary (dualCycleStationary_mem hspec z) n,
    hx₂.pow_dualIRScheme_stationary (dualCycleStationary_mem hspec z) n]

end EndpointDetermination

/-! ### 4. Concrete non-affine intended-domain witnesses (`Fin 2` and `Fin 4`) -/

section Witnesses

/-- Two matrices in `GL(2, ℝ)⁺` differing by a nonzero real scalar descend to the same element of
`PSL(2, ℝ)` under `glPosToPSL2R`. -/
theorem glPosToPSL2R_eq_of_coe_eq_smul {g₁ g₂ : GL(2, ℝ)⁺} {r : ℝ} (hr : r ≠ 0)
    (h : ((g₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      r • ((g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :
    glPosToPSL2R g₁ = glPosToPSL2R g₂ := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, GeneralLinearGroup.glPosToPSL2R_eq_one_iff]
  refine ⟨Units.mk0 r hr, Units.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, GeneralLinearGroup.coe_scalar, h,
    Matrix.smul_mul, Units.mul_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

private lemma glPosToPSL2R_mul_scaleDiag_eq {g₁ g₂ g₃ g₄ : GL(2, ℝ)⁺} {ν r : ℝ} (hν : 0 < ν)
    (hr : r ≠ 0)
    (h : (((g₁ * (g₂ * GeneralLinearGroup.glPosScaleDiag ν hν) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      r • (((g₃ * g₄ : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :
    glPosToPSL2R g₁ * (glPosToPSL2R g₂ * ProjectiveSpecialLinearGroup.scaleDiag ν hν) =
      glPosToPSL2R g₃ * glPosToPSL2R g₄ := by
  rw [ProjectiveSpecialLinearGroup.scaleDiag_def, ← map_mul, ← map_mul, ← map_mul]
  exact glPosToPSL2R_eq_of_coe_eq_smul hr h

private lemma chainComp_pair_adjustedFunc_eq {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F : 𝒜 → PSL(2, ℝ)}
    {z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))}
    (hzc : IsTwoArcIRCycle (dualIRScheme σ) z) {ω β δ₀ δ₁ : 𝒜}
    (hω : ω ∈ stat) (hν : 0 < ν ω) (hβ : β ∉ stat)
    (htop : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b) = z)
    (ht0 : ((dualIRScheme σ)⁻¹ (ω, .b)).2 = .e) (ht1 : dualIRScheme σ (ω, .b) = (β, .b))
    (ht2 : (dualIRScheme σ (β, .b)).2 = .e)
    (hbot : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (δ₀, .e) = z)
    (hb0 : (dualIRScheme σ (δ₀, .e)).2 = .b) (hb1 : dualIRScheme σ (δ₁, .e) = (δ₀, .e))
    (hb2 : ((dualIRScheme σ)⁻¹ (δ₁, .e)).2 = .b)
    (hmul : F β * (F ω * ProjectiveSpecialLinearGroup.scaleDiag (ν ω) hν) = F δ₁ * F δ₀) :
    chainComp (adjustedFunc stat ν F) (cycleTopArc (dualIRScheme σ) z) =
      chainComp F (cycleBotArc (dualIRScheme σ) z) := by
  rw [cycleTopArc_eq_pair hzc htop ht0 ht1 ht2, cycleBotArc_eq_pair hzc hbot hb0 hb1 hb2,
    chainComp_pair, chainComp_pair, adjustedFunc_of_notMem F hβ, adjustedFunc_of_mem F hω hν, hmul]

theorem isSpecialRotationalScheme_fin2ExchangeScheme :
    IsSpecialRotationalScheme fin2ExchangeScheme ({1} : Set (Fin 2)) :=
  ⟨isRotationalIRScheme_fin2ExchangeScheme, ⟨1, le_rfl, by decide, by simp⟩,
    by simp only [ExistsUnique, Set.mem_singleton_iff]; decide,
    by simp only [ExistsUnique, Set.mem_singleton_iff]; decide⟩

/-- Non-unit break size function `ν ≡ 4` on `Fin 2`. -/
@[expose] def fin2WitnessBreaks : Fin 2 → ℝ := fun _ ↦ 4

/-- Non-affine $N = 1$ commuting pair on `Fin 2` with break size `ν = 4 ≠ 1`. -/
noncomputable def fin2WitnessCollection : Fin 2 → PSL(2, ℝ)
  | 0 => glPosToPSL2R (GeneralLinearGroup.ofEntries 2 2 (-2) 1 (by norm_num))
  | 1 => glPosToPSL2R (GeneralLinearGroup.ofEntries 2 (-4) 1 4 (by norm_num))

/-- Real endpoint vector on `Fin 2` with stationary point `(1, .b) ↦ 0`. -/
@[expose] def fin2WitnessEndpoints : IRLabel (Fin 2) → ℝ
  | (0, .b) => -1 | (1, .b) => 0 | (0, .e) => 2 | (1, .e) => 0

theorem fin2WitnessCollection_nonAffine (i : Fin 2) :
    fin2WitnessCollection i • (∞ : OnePoint ℝ) ≠ ∞ := by
  fin_cases i <;> dsimp [fin2WitnessCollection] <;>
    rw [OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite] <;> norm_num

theorem isCommutingCollection_fin2WitnessCollection :
    IsCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) fin2WitnessBreaks
      fin2WitnessCollection := by
  refine ⟨fun _ _ ↦ by norm_num [fin2WitnessBreaks], fun z ↦ ?_⟩
  have hz : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin2ExchangeScheme)) (1, .b) =
      z := (congrArg (fun ω ↦ Quotient.mk _ (ω, IRSide.b)) (Set.mem_singleton_iff.mp
        (dualCycleStationary_mem isSpecialRotationalScheme_fin2ExchangeScheme z))).symm.trans
      (dualCycleStationary_mk isSpecialRotationalScheme_fin2ExchangeScheme z)
  have hbot := (Quotient.sound (⟨1, rfl⟩ :
    (dualIRScheme fin2ExchangeScheme).SameCycle (0, .e) (1, .b))).trans hz
  refine chainComp_pair_adjustedFunc_eq (isTwoArcIRScheme_dual_fin2ExchangeScheme z) (by simp)
    (by norm_num [fin2WitnessBreaks]) (β := 0) (δ₀ := 0) (δ₁ := 1) (by simp) hz rfl rfl rfl
    hbot rfl rfl rfl (glPosToPSL2R_mul_scaleDiag_eq (by norm_num [fin2WitnessBreaks]) (r := 2)
      (by norm_num) ?_)
  ext p q; fin_cases p <;> fin_cases q <;>
    norm_num [fin2WitnessBreaks, Matrix.mul_apply, Fin.sum_univ_two,
      GeneralLinearGroup.glPosScaleDiag_def]

theorem isStationaryLFRealization_fin2Witness :
    IsStationaryLFRealization fin2ExchangeScheme ({1} : Set (Fin 2)) fin2WitnessCollection
      fin2WitnessEndpoints := by
  refine ⟨fun α ↦ by fin_cases α <;>
      [change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 2; change (0 : ℝ) < 2 ∧ (-1 : ℝ) < 0] <;> norm_num,
    fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω]; rfl, fun α ↦ ?_⟩
  fin_cases α
  · refine ⟨ProjectiveSpecialLinearGroup.hasNoPoleOn_iff.mpr fun x hx ↦ ?_, ?_, ?_⟩
    · change (glPosToPSL2R
        (GeneralLinearGroup.ofEntries 2 2 (-2) 1 (by norm_num))).HasNoPoleAt x
      rw [ProjectiveSpecialLinearGroup.hasNoPoleAt_glPosToPSL2R_ofEntries_iff]
      change x ∈ Set.Icc (-1 : ℝ) 0 at hx; linarith [hx.2]
    · change ProjectiveSpecialLinearGroup.evalReal
        (glPosToPSL2R (GeneralLinearGroup.ofEntries 2 2 (-2) 1 (by norm_num))) (-1) = 0
      rw [ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num
    · change ProjectiveSpecialLinearGroup.evalReal
        (glPosToPSL2R (GeneralLinearGroup.ofEntries 2 2 (-2) 1 (by norm_num))) 0 = 2
      rw [ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num
  · refine ⟨ProjectiveSpecialLinearGroup.hasNoPoleOn_iff.mpr fun x hx ↦ ?_, ?_, ?_⟩
    · change (glPosToPSL2R
        (GeneralLinearGroup.ofEntries 2 (-4) 1 4 (by norm_num))).HasNoPoleAt x
      rw [ProjectiveSpecialLinearGroup.hasNoPoleAt_glPosToPSL2R_ofEntries_iff]
      change x ∈ Set.Icc (0 : ℝ) 2 at hx; linarith [hx.1]
    · change ProjectiveSpecialLinearGroup.evalReal
        (glPosToPSL2R (GeneralLinearGroup.ofEntries 2 (-4) 1 4 (by norm_num))) 0 = -1
      rw [ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num
    · change ProjectiveSpecialLinearGroup.evalReal
        (glPosToPSL2R (GeneralLinearGroup.ofEntries 2 (-4) 1 4 (by norm_num))) 2 = 0
      rw [ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num

/-- Two-cycle $N = 2$ rotational scheme of special type on `Fin 4` (`0 = ω₁`, `1 = ω₂`, `2 = α`,
`3 = β`) with cycles `[(2, 0); (1, 3)]` and `[(3, 1); (0, 2)]`. -/
@[expose] def fin4SpecialScheme : IRScheme (Fin 4) where
  toFun
    | (2, .b) => (0, .b) | (0, .b) => (3, .e) | (3, .e) => (1, .e) | (1, .e) => (2, .b)
    | (3, .b) => (1, .b) | (1, .b) => (2, .e) | (2, .e) => (0, .e) | (0, .e) => (3, .b)
  invFun
    | (0, .b) => (2, .b) | (3, .e) => (0, .b) | (1, .e) => (3, .e) | (2, .b) => (1, .e)
    | (1, .b) => (3, .b) | (2, .e) => (1, .b) | (0, .e) => (2, .e) | (3, .b) => (0, .e)
  left_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  right_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

private def fin4HorizEndpoints : IRLabel (Fin 4) → ℝ
  | (0, .b) | (1, .b) => 0 | (2, .b) => -1 | (3, .b) => -2
  | (0, .e) | (1, .e) => 2 | (2, .e) => 3 | (3, .e) => 4

private def fin4VertEndpoints : IRLabel (Fin 4) → ℝ
  | (0, .b) | (1, .b) => 0 | (2, .b) => 2 | (3, .b) => 1
  | (0, .e) | (1, .e) => 5 | (2, .e) => 3 | (3, .e) => 4

private lemma fin4DualSpecialScheme_mk_or (l : IRLabel (Fin 4)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) l =
        Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) (0, .b) ∨
      Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) l =
        Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) (1, .b) := by
  rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> decide

theorem isSpecialRotationalScheme_fin4SpecialScheme :
    IsSpecialRotationalScheme fin4SpecialScheme ({0, 1} : Set (Fin 4)) := by
  have hpos₁ : IsPositiveIRScheme fin4SpecialScheme :=
    ⟨fin4HorizEndpoints,
      ⟨fun α ↦ by fin_cases α <;> norm_num [fin4SpecialScheme, fin4HorizEndpoints],
        fun α ↦ by fin_cases α <;> norm_num [ireLength_def, fin4SpecialScheme, fin4HorizEndpoints]⟩⟩
  have hpos₂ : IsPositiveIRScheme (dualIRScheme fin4SpecialScheme) :=
    ⟨fin4VertEndpoints,
      ⟨fun α ↦ by
          fin_cases α <;> norm_num [dualIRScheme_apply, fin4SpecialScheme, fin4VertEndpoints],
        fun α ↦ by fin_cases α <;>
          norm_num [ireLength_def, dualIRScheme_apply, fin4SpecialScheme, fin4VertEndpoints]⟩⟩
  have hcard : Nat.card ({0, 1} : Set (Fin 4)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  refine ⟨⟨⟨hpos₁, by simp only [isTwoArcIRScheme_iff, isTwoArcIRCycle_iff, ExistsUnique]; decide⟩,
    ⟨hpos₂, by simp only [isTwoArcIRScheme_iff, isTwoArcIRCycle_iff, ExistsUnique]; decide⟩⟩,
    ⟨2, by decide, by decide, hcard⟩, ?_, ?_⟩ <;>
    (simp only [ExistsUnique, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- Distinct non-unit positive break sizes `ν 0 = 2`, `ν 1 = 8` on `Fin 4`. -/
@[expose] def fin4WitnessBreaks : Fin 4 → ℝ | 0 => 2 | 1 => 8 | _ => 1

/-- Non-affine $N = 2$ commuting collection on `Fin 4` with distinct non-unit breaks `2` and `8`. -/
noncomputable def fin4WitnessCollection : Fin 4 → PSL(2, ℝ)
  | 0 => glPosToPSL2R (GeneralLinearGroup.ofEntries (-1) (-1) 2 0 (by norm_num))
  | 1 => glPosToPSL2R (GeneralLinearGroup.ofEntries (-1) 4 (-1) 2 (by norm_num))
  | 2 => glPosToPSL2R (GeneralLinearGroup.ofEntries 0 1 (-1) 0 (by norm_num))
  | 3 => glPosToPSL2R (GeneralLinearGroup.ofEntries 2 (-1) 2 0 (by norm_num))

theorem fin4WitnessCollection_nonAffine (i : Fin 4) :
    fin4WitnessCollection i • (∞ : OnePoint ℝ) ≠ ∞ := by
  fin_cases i <;> dsimp [fin4WitnessCollection] <;>
    rw [OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite] <;> norm_num

theorem isCommutingCollection_fin4WitnessCollection :
    IsCommutingCollection fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
      fin4WitnessCollection := by
  refine ⟨fun ω hω ↦ by fin_cases ω <;> simp_all [fin4WitnessBreaks], fun z ↦ ?_⟩
  induction z using Quotient.inductionOn with
  | _ l =>
    have hzc := isSpecialRotationalScheme_fin4SpecialScheme.isTwoArcIRScheme_dual
    rcases fin4DualSpecialScheme_mk_or l with hz | hz <;> rw [hz]
    · have hb : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) (2, .e) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) (0, .b) :=
        Quotient.sound (⟨1, rfl⟩ : (dualIRScheme fin4SpecialScheme).SameCycle (2, .e) (0, .b))
      refine chainComp_pair_adjustedFunc_eq (hzc _) (by simp) (by norm_num [fin4WitnessBreaks])
        (β := 3) (δ₀ := 2) (δ₁ := 1) (by decide) rfl rfl rfl rfl hb rfl rfl rfl
        (glPosToPSL2R_mul_scaleDiag_eq (by norm_num [fin4WitnessBreaks]) (r := 2) (by norm_num) ?_)
      ext p q; fin_cases p <;> fin_cases q <;>
        norm_num [fin4WitnessBreaks, Matrix.mul_apply, Fin.sum_univ_two,
          GeneralLinearGroup.glPosScaleDiag_def]
    · have hb : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) (3, .e) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin4SpecialScheme)) (1, .b) :=
        Quotient.sound (⟨1, rfl⟩ : (dualIRScheme fin4SpecialScheme).SameCycle (3, .e) (1, .b))
      refine chainComp_pair_adjustedFunc_eq (hzc _) (by simp) (by norm_num [fin4WitnessBreaks])
        (β := 2) (δ₀ := 3) (δ₁ := 0) (by decide) rfl rfl rfl rfl hb rfl rfl rfl
        (glPosToPSL2R_mul_scaleDiag_eq (by norm_num [fin4WitnessBreaks]) (r := 2) (by norm_num) ?_)
      ext p q; fin_cases p <;> fin_cases q <;>
        norm_num [fin4WitnessBreaks, Matrix.mul_apply, Fin.sum_univ_two,
          GeneralLinearGroup.glPosScaleDiag_def]

end Witnesses

end Papers.arxiv_2609_40261

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc E. Pfetsch, Lea Rehlich,
   Florian Steinke, and Stefan Ulbrich, "Global Optimization of Flexible District Heating
   Networks", arXiv:2608.18046, https://arxiv.org/abs/2608.18046.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2608_18046.StorageModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Stage Storage Decomposition Transfers and Optimality

This module formalizes the solution-transfer constructions and optimality theorems from Section 6.3
and Appendix B of Pfetsch, Rehlich, Steinke, and Ulbrich (`arXiv:2608.18046`), building on
`Papers.arxiv_2608_18046.StorageModel`.

## Main declarations

* `DistrictHeating.Storage.StorageAssumption.transferToDecomp1`: first-stage transfer folding
  storage arcs into parallel heating arcs.
* `DistrictHeating.Storage.StorageAssumption.decomp1Objective_transfer_eq` and
  `DistrictHeating.Storage.StorageAssumption.exists_decomp1_of_fullFeasible`: Remark 10 and
  Lemma 9 (`lem:SolutionTransferD1`).
* `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.decomp2StorageFlow` and
  `DistrictHeating.Storage.StorageAssumption.transferToDecomp2`: repaired second-stage transfer.
* `DistrictHeating.Storage.StorageAssumption.exists_decomp2Literal_of_fullFeasible` and
  `DistrictHeating.Storage.StorageAssumption.exists_decomp2Bounded_of_fullFeasible`: literal and
  bound-complete forms of Lemma 11 (`lem:SolutionTransferD2`).
* `DistrictHeating.Storage.StorageAssumption.exists_decomp2Literal_obj_le` and
  `DistrictHeating.Storage.StorageAssumption.exists_decomp2Bounded_obj_le`: Lemma 12
  (`lem:DecompOptimal`).
* `DistrictHeating.Storage.StorageAssumption.isOptimal_mergeSolution`: Corollary 13
  (`cor:DecompOptimal`).

## Source correspondence

* Lemma 9 (`lem:SolutionTransferD1`): `exists_decomp1_of_fullFeasible`.
* Remark 10: `decomp1Objective_transfer_eq`.
* Lemma 11 (`lem:SolutionTransferD2`): `exists_decomp2Literal_of_fullFeasible`,
  `exists_decomp2Bounded_of_fullFeasible`.
* Lemma 12 (`lem:DecompOptimal`): `exists_decomp2Literal_obj_le`, `exists_decomp2Bounded_obj_le`.
* Corollary 13 (`cor:DecompOptimal`): `isOptimal_mergeSolution`.
-/

public section

namespace Papers.arxiv_2608_18046.DistrictHeating.Storage

open Finset

namespace StorageAssumption

variable {V A : Type*} {n : ℕ}

/-! ### Solution Transfer to First-Stage Model `(D')` -/

/-- Construct a first-stage storage-free state `x'` from a full state `x*` by folding each storage
arc `a` into its parallel heating arc `h(a)` and setting `T_{r(a),t}' = T^-_{R(a),t}^*`. -/
noncomputable def transferToDecomp1 {G : StorageNetwork V A} {P : StorageParams G n}
    (H : StorageAssumption G P) (x : StorageState V A n) : StorageState V A n := by
  classical
  exact
    { flow := fun e t ↦
        if G.kind e = .storage then 0
        else if G.kind e = .heating then x.flow (H.sArc e) t + x.flow e t
        else x.flow e t
      pressure := x.pressure
      nodeTemp := fun v t ↦
        if h : ∃ a, G.kind a = .storage ∧ v = G.src a then
          x.endTemp (H.retArc h.choose) t
        else x.nodeTemp v t
      startTemp := fun e t ↦
        if G.kind e = .storage then x.endTemp (H.retArc e) t
        else if G.kind e = .heating then x.endTemp (H.retArc (H.sArc e)) t
        else x.startTemp e t
      endTemp := fun e t ↦
        if G.kind e = .storage then x.endTemp (H.retArc e) t
        else if G.kind e = .heating then x.nodeTemp (G.tgt e) t
        else x.endTemp e t
      bPos := fun e t ↦ if G.kind e = .storage then 1 else x.bPos e t
      bNeg := fun e t ↦ if G.kind e = .storage then 0 else x.bNeg e t
      heatPower := fun e t ↦
        if G.kind e = .heating then x.storagePower (H.sArc e) t + x.heatPower e t
        else x.heatPower e t
      storagePower := fun e t ↦ if G.kind e = .storage then 0 else x.storagePower e t
      pumpPower := fun e t ↦
        if G.kind e = .storage then 0
        else if G.kind e = .heating then x.pumpPower (H.sArc e) t + x.pumpPower e t
        else x.pumpPower e t }

section TransferD1

variable {G : StorageNetwork V A} {P : StorageParams G n} (H : StorageAssumption G P)
variable (x : StorageState V A n)

private theorem td1_nt_src {a : A} (ha : G.kind a = .storage) (t : Fin n) :
    (transferToDecomp1 H x).nodeTemp (G.src a) t = x.endTemp (H.retArc a) t := by
  classical
  dsimp [transferToDecomp1]; split_ifs with h
  · rw [H.src_storage_inj h.choose_spec.1 ha h.choose_spec.2.symm]
  · exact absurd ⟨a, ha, rfl⟩ h

private theorem td1_nt_other {v : V} (t : Fin n)
    (hne : ∀ a, G.kind a = .storage → v ≠ G.src a) :
    (transferToDecomp1 H x).nodeTemp v t = x.nodeTemp v t := by
  classical
  dsimp [transferToDecomp1]; split_ifs with h
  · exact absurd h.choose_spec.2 (hne h.choose h.choose_spec.1)
  · rfl

@[simp, grind =] theorem transferToDecomp1_pumpPower_hArc {a : A} (ha : G.kind a = .storage)
    (t : Fin n) :
    (transferToDecomp1 H x).pumpPower (H.hArc a) t =
      x.pumpPower a t + x.pumpPower (H.hArc a) t := by
  classical simp [transferToDecomp1, H.hArc_heating ha, H.sArc_hArc ha]

@[simp, grind =] theorem transferToDecomp1_heatPower_hArc {a : A} (ha : G.kind a = .storage)
    (t : Fin n) :
    (transferToDecomp1 H x).heatPower (H.hArc a) t =
      x.storagePower a t + x.heatPower (H.hArc a) t := by
  classical simp [transferToDecomp1, H.hArc_heating ha, H.sArc_hArc ha]

@[simp, grind =] theorem transferToDecomp1_flow_hArc {a : A} (ha : G.kind a = .storage)
    (t : Fin n) :
    (transferToDecomp1 H x).flow (H.hArc a) t = x.flow a t + x.flow (H.hArc a) t := by
  classical simp [transferToDecomp1, H.hArc_heating ha, H.sArc_hArc ha]

/-- End temperature of a heating arc under `transferToDecomp1` equals `x.nodeTemp (G.tgt a) t`. -/
@[simp, grind =] theorem transferToDecomp1_endTemp_heating {a : A} (ha : G.kind a = .heating)
    (t : Fin n) :
    (transferToDecomp1 H x).endTemp a t = x.nodeTemp (G.tgt a) t := by
  classical simp [transferToDecomp1, ha]

/-- The first-stage objective of `transferToDecomp1 H x` equals the full objective of `x` minus
the net storage heat-cost credit `∑_t ∑_{a ∈ storageArcs} heatCost (h(a)) t * storagePower a t`. -/
theorem decomp1Objective_transfer_eq [Fintype A] :
    decomp1Objective G P (transferToDecomp1 H x) =
      fullObjective G P x -
        ∑ t : Fin n, ∑ a ∈ G.storageArcs, P.heatCost (H.hArc a) t * x.storagePower a t := by
  rw [H.decomp1Objective_eq_sum_storage, H.fullObjective_eq_sum_storage, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hs := G.mem_storageArcs.mp ha
  rw [transferToDecomp1_pumpPower_hArc H x hs t, transferToDecomp1_heatPower_hArc H x hs t]
  ring

/-- `transferToDecomp1` preserves positive connector flow on `R(a)` and `S(a)`. -/
theorem hasPositiveConnectorFlow_transferToDecomp1 (hpos : HasPositiveConnectorFlow H x) :
    HasPositiveConnectorFlow H (transferToDecomp1 H x) := by
  classical
  exact
    { retFlow_nonneg := fun a t ha ↦ by
        simpa [transferToDecomp1, H.retArc_kind ha] using hpos.retFlow_nonneg a t ha
      retDir := fun a t ha ↦ by
        simpa [transferToDecomp1, H.retArc_kind ha] using hpos.retDir a t ha
      supFlow_nonneg := fun a t ha ↦ by
        simpa [transferToDecomp1, H.supArc_kind ha] using hpos.supFlow_nonneg a t ha
      supDir := fun a t ha ↦ by
        simpa [transferToDecomp1, H.supArc_kind ha] using hpos.supDir a t ha }

/-- `transferToDecomp1 H x` is feasible for the first-stage storage-free model `(D')` whenever `x`
is feasible for the full model with positive connector flows and satisfies the three boundary
inequalities on `s(a)` and `r(a)`. -/
theorem isDecomp1Feasible_transferToDecomp1 [Fintype A] [DecidableEq V]
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x) (hpos : HasPositiveConnectorFlow H x)
    (hTempLe : ∀ a t, G.kind a = .storage → x.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hRetLeSup : ∀ a t, G.kind a = .storage →
      x.endTemp (H.retArc a) t ≤ x.nodeTemp (G.tgt a) t)
    (hPressRise : ∀ a t, G.kind a = .storage →
      x.pressure (G.src a) t ≤ x.pressure (G.tgt a) t) :
    IsDecomp1Feasible G P (transferToDecomp1 H x) := by
  classical
  have hpos' := hasPositiveConnectorFlow_transferToDecomp1 H x hpos
  have hfix' : ∀ e t, G.kind e = .heating ∨ G.kind e = .demand →
      (transferToDecomp1 H x).bPos e t = 1 ∧ (transferToDecomp1 H x).bNeg e t = 0 := by
    intro e t he
    have hns : G.kind e ≠ .storage := by rcases he with h | h <;> rw [h] <;> decide
    simpa [transferToDecomp1, hns] using (hx.step t).fixedDir e he
  have hheatEq : ∀ a t, G.kind a = .storage →
      x.storagePower a t + x.heatPower (H.hArc a) t =
        P.heatCap * (x.flow a t + x.flow (H.hArc a) t) *
          (x.endTemp (H.retArc a) t - x.nodeTemp (G.tgt a) t) := by
    intro a t ha
    have hh := H.hArc_heating ha
    have hbid : (G.kind a).isBidirectional = true := by simp [ha]
    have hR := H.flow_retArc_eq (fun u s ↦ (hx.step s).flowCons u) ha t
    have htmSrc := (H.tempMix_src_iff hpos (fun e s ↦ (hx.step s).fixedDir e) ha t).mp
      ((hx.step t).tempMix (G.src a))
    have htmTgt := (H.tempMix_tgt_iff hpos (fun e s ↦ (hx.step s).fixedDir e) ha t).mp
      ((hx.step t).tempMix (G.tgt a))
    have hQ := (hx.step t).heatingHeat (H.hArc a) hh; rw [H.hArc_src ha] at hQ
    have hS := (hx.step t).storageHeat a ha
    have hst := (hx.step t).startTempEq a hbid
    have hdsum := (hx.step t).dirSum a hbid
    have hfb := (hx.step t).flowBounds a hbid
    rcases ((hx.step t).dirBinary a hbid).1 with hbp0 | hbp1
    · have hbn1 : x.bNeg a t = 1 := by linarith
      have habs : |x.flow a t| = -x.flow a t :=
        abs_of_nonpos (by have := hfb.2; rw [hbp0, mul_zero] at this; exact this)
      rw [hbp0, hbn1, mul_zero, mul_one, zero_add] at hst
      rw [hbp0, zero_mul, zero_add, zero_mul, zero_add] at htmTgt
      rw [hbn1, one_mul] at htmSrc
      have key : x.flow (H.hArc a) t * (x.nodeTemp (G.src a) t - x.endTemp (H.hArc a) t) +
          (-x.flow a t) * (x.nodeTemp (G.tgt a) t - x.endTemp a t) =
          (x.flow a t + x.flow (H.hArc a) t) *
            (x.endTemp (H.retArc a) t - x.nodeTemp (G.tgt a) t) := by
        linear_combination htmTgt + htmSrc +
          (x.endTemp (H.retArc a) t - x.nodeTemp (G.src a) t) * hR
      rw [hS, habs, hst, hQ]; linear_combination P.heatCap * key
    · have hbn0 : x.bNeg a t = 0 := by linarith
      have habs : |x.flow a t| = x.flow a t :=
        abs_of_nonneg (by have := hfb.1; rw [hbn0, mul_zero] at this; linarith)
      rw [hbp1, hbn0, mul_one, mul_zero, add_zero] at hst
      rw [hbp1, one_mul] at htmTgt
      rw [hbn0, zero_mul, zero_mul, sub_zero, sub_zero] at htmSrc
      have key : x.flow a t * (x.nodeTemp (G.src a) t - x.endTemp a t) +
          x.flow (H.hArc a) t * (x.nodeTemp (G.src a) t - x.endTemp (H.hArc a) t) =
          (x.flow a t + x.flow (H.hArc a) t) *
            (x.endTemp (H.retArc a) t - x.nodeTemp (G.tgt a) t) := by
        linear_combination htmTgt + htmSrc +
          (x.endTemp (H.retArc a) t - x.nodeTemp (G.src a) t) * hR
      rw [hS, habs, hst, hQ]; linear_combination P.heatCap * key
  rw [isDecomp1Feasible_iff_forall_step hP]
  intro t
  refine ⟨H.stepFeasible_of_agree_away (hx.step t) hpos (fun _ ↦ rfl)
    (fun e hs hh ↦ by simp [transferToDecomp1, hs, hh])
    (fun e hs hh ↦ by simp [transferToDecomp1, hs, hh])
    (fun e hs hh ↦ by simp [transferToDecomp1, hs, hh])
    (fun e hs ↦ by simp [transferToDecomp1, hs]) (fun e hs ↦ by simp [transferToDecomp1, hs])
    (fun v hne ↦ td1_nt_other H x t hne)
    (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun e he ↦ ?_) (fun a ha ↦ ?_)
    (fun a ha ↦ ?_) (fun a ha ↦ ?_),
    fun a ha ↦ by simp [transferToDecomp1, ha],
    fun a ha ↦ by simp [transferToDecomp1, ha],
    fun a ha ↦ by simp [transferToDecomp1, ha]⟩
  · have hR := H.flow_retArc_eq (fun u s ↦ (hx.step s).flowCons u) ha t
    have hS := H.flow_supArc_eq (fun u s ↦ (hx.step s).flowCons u) ha t
    simp [transferToDecomp1, ha, H.hArc_heating ha, H.sArc_hArc ha, hR, hS]
  · rw [H.tempMix_src_iff hpos' hfix' ha t, td1_nt_src H x ha t]
    simp [transferToDecomp1, ha, H.retArc_kind ha]
  · rw [H.tempMix_tgt_iff hpos' hfix' ha t, td1_nt_other H x t (fun b hb h ↦ by
      have s1 := G.endpoints_valid a; have s2 := G.endpoints_valid b
      rw [ha] at s1; rw [hb] at s2; rw [h] at s1
      exact Bool.noConfusion (s1.2.symm.trans s2.1))]
    simp [transferToDecomp1, ha, H.hArc_heating ha, H.hArc_tgt ha]
  · rcases he with hh | hs
    · have ha := H.sArc_storage hh; have heq := H.hArc_sArc hh
      have hp1 := (hx.step t).pumpPowerEq (H.sArc e) (Or.inr ha)
      have hp2 := (hx.step t).pumpPowerEq e (Or.inl hh)
      rw [H.pumpEff_eq (H.sArc e) (Or.inr ha)] at hp1
      rw [H.pumpEff_eq e (Or.inl hh)] at hp2
      have hsrc : G.src (H.sArc e) = G.src e := by simpa [heq] using (H.hArc_src ha).symm
      have htgt : G.tgt (H.sArc e) = G.tgt e := by simpa [heq] using (H.hArc_tgt ha).symm
      rw [hsrc, htgt] at hp1
      have hpe : (transferToDecomp1 H x).pumpPower e t =
          x.pumpPower (H.sArc e) t + x.pumpPower e t := by simp [transferToDecomp1, hh]
      have hfe : (transferToDecomp1 H x).flow e t = x.flow (H.sArc e) t + x.flow e t := by
        simp [transferToDecomp1, hh]
      have hpre : ∀ u, (transferToDecomp1 H x).pressure u t = x.pressure u t := fun _ ↦ rfl
      rw [hpe, hfe, hpre, hpre, H.pumpEff_eq e (Or.inl hh), hp1, hp2]; ring
    · simp [transferToDecomp1, hs]
  · rw [td1_nt_src H x ha t, transferToDecomp1_heatPower_hArc H x ha t,
      transferToDecomp1_flow_hArc H x ha t]
    have het : (transferToDecomp1 H x).endTemp (H.hArc a) t = x.nodeTemp (G.tgt a) t := by
      simp [transferToDecomp1, H.hArc_heating ha, H.hArc_tgt ha]
    rw [het]; exact hheatEq a t ha
  · rw [td1_nt_src H x ha t]
    have hm := hP.maxFlow_nonneg a t (by simp [ha])
    simp [transferToDecomp1, ha, hm, (hx.step t).endTempLower (H.retArc a)]
  · rw [td1_nt_src H x ha t, transferToDecomp1_pumpPower_hArc H x ha t,
      transferToDecomp1_heatPower_hArc H x ha t, transferToDecomp1_flow_hArc H x ha t]
    have hh := H.hArc_heating ha
    have hp1 := (hx.step t).pumpPowerEq a (Or.inr ha)
    have hp2 := (hx.step t).pumpPowerEq (H.hArc a) (Or.inl hh)
    rw [H.pumpEff_eq a (Or.inr ha)] at hp1
    rw [H.pumpEff_eq (H.hArc a) (Or.inl hh), H.hArc_src ha, H.hArc_tgt ha] at hp2
    have hS := H.flow_supArc_eq (fun u s ↦ (hx.step s).flowCons u) ha t
    have hR := H.flow_retArc_eq (fun u s ↦ (hx.step s).flowCons u) ha t
    have hS_nn := hpos.supFlow_nonneg a t ha; rw [hS] at hS_nn
    have hR_nn := hpos.retFlow_nonneg a t ha
    have hden : 0 ≤ 1 / (H.constEff * P.waterDensity) := by
      have := H.constEff_pos; have := hP.waterDensity_pos; positivity
    have hpsum : x.pumpPower a t + x.pumpPower (H.hArc a) t =
        (1 / (H.constEff * P.waterDensity)) * (x.pressure (G.tgt a) t - x.pressure (G.src a) t) *
          (x.flow a t + x.flow (H.hArc a) t) := by rw [hp1, hp2]; ring
    have hstH : (transferToDecomp1 H x).startTemp (H.hArc a) t = x.endTemp (H.retArc a) t := by
      simp [transferToDecomp1, hh, H.sArc_hArc ha]
    have hetH : (transferToDecomp1 H x).endTemp (H.hArc a) t = x.nodeTemp (G.tgt a) t := by
      simp [transferToDecomp1, hh, H.hArc_tgt ha]
    rw [hstH, hetH, hpsum, hheatEq a t ha]
    refine ⟨rfl, (hx.step t).nodeTempLower (G.tgt a), hTempLe a t ha,
      mul_nonneg (mul_nonneg hden (by linarith [hPressRise a t ha])) hS_nn, ?_, hS_nn⟩
    rw [← hR]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hP.heatCap_pos) hR_nn)
      (by linarith [hRetLeSup a t ha])

/-- First-stage solution transfer: from any full feasible solution `x` with positive connector
flows satisfying the outlet-temperature, return-vs-supply, and pressure-rise bounds, there exists a
first-stage feasible solution `x'` preserving positive connector flows whose heating pump and
thermal powers equal the combined storage-plus-heating powers of `x`. -/
theorem exists_decomp1_of_fullFeasible [Fintype A] [DecidableEq V]
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x) (hpos : HasPositiveConnectorFlow H x)
    (hTempLe : ∀ a t, G.kind a = .storage → x.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hRetLeSup : ∀ a t, G.kind a = .storage →
      x.endTemp (H.retArc a) t ≤ x.nodeTemp (G.tgt a) t)
    (hPressRise : ∀ a t, G.kind a = .storage →
      x.pressure (G.src a) t ≤ x.pressure (G.tgt a) t) :
    ∃ x' : StorageState V A n,
      IsDecomp1Feasible G P x' ∧ HasPositiveConnectorFlow H x' ∧
      (∀ a t, G.kind a = .storage →
        x'.pumpPower (H.hArc a) t = x.pumpPower a t + x.pumpPower (H.hArc a) t ∧
        x'.heatPower (H.hArc a) t = x.storagePower a t + x.heatPower (H.hArc a) t) :=
  ⟨transferToDecomp1 H x,
    isDecomp1Feasible_transferToDecomp1 H x hP hx hpos hTempLe hRetLeSup hPressRise,
    hasPositiveConnectorFlow_transferToDecomp1 H x hpos,
    fun _ t ha ↦ ⟨transferToDecomp1_pumpPower_hArc H x ha t,
      transferToDecomp1_heatPower_hArc H x ha t⟩⟩

end TransferD1

/-! ### Solution Transfer to Second-Stage Model `(D'')` and Optimality -/

/-- Storage mass flow split used in the repaired second-stage transfer: an interior discharging
fraction when `storagePower a t < 0`, `-maxFlow a t` when charging (`0 < storagePower a t`), and
`0` when idle. -/
noncomputable def decomp2StorageFlow {G : StorageNetwork V A} {P : StorageParams G n}
    (H : StorageAssumption G P) (x x' : StorageState V A n) (a : A) (t : Fin n) : ℝ :=
  if x.storagePower a t < 0 then
    if x'.heatPower (H.hArc a) t < x.storagePower a t then
      min ((x.storagePower a t / x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t)
        (P.maxFlow a t)
    else min (x'.flow (H.hArc a) t / 2) (P.maxFlow a t)
  else if 0 < x.storagePower a t then -P.maxFlow a t
  else 0

/-- Construct a second-stage state `x''` from a full state `x` and any first-stage state `x'`. -/
noncomputable def transferToDecomp2 {G : StorageNetwork V A} {P : StorageParams G n}
    (H : StorageAssumption G P) (x x' : StorageState V A n) : StorageState V A n := by
  classical
  let mS : A → Fin n → ℝ := decomp2StorageFlow H x x'
  let mH : A → Fin n → ℝ := fun a t ↦ x'.flow (H.hArc a) t - mS a t
  let endS : A → Fin n → ℝ := fun a t ↦
    if x.storagePower a t < 0 then
      x'.nodeTemp (G.src a) t - x.storagePower a t / (P.heatCap * mS a t)
    else if 0 < x.storagePower a t then
      x'.nodeTemp (G.tgt a) t + x.storagePower a t / (P.heatCap * mS a t)
    else x'.nodeTemp (G.src a) t
  let nodeR : A → Fin n → ℝ := fun a t ↦
    if 0 < x.storagePower a t then
      (x'.flow (H.hArc a) t * x'.nodeTemp (G.src a) t - mS a t * endS a t) / mH a t
    else x'.nodeTemp (G.src a) t
  exact
    { flow := fun e t ↦
        if G.kind e = .storage then mS e t
        else if G.kind e = .heating then mH (H.sArc e) t
        else x'.flow e t
      pressure := x'.pressure
      nodeTemp := fun v t ↦
        if h : ∃ a, G.kind a = .storage ∧ v = G.src a then nodeR h.choose t
        else x'.nodeTemp v t
      startTemp := fun e t ↦
        if G.kind e = .storage then
          if 0 < x.storagePower e t then x'.nodeTemp (G.tgt e) t else x'.nodeTemp (G.src e) t
        else if G.kind e = .heating then nodeR (H.sArc e) t
        else x'.startTemp e t
      endTemp := fun e t ↦
        if G.kind e = .storage then endS e t
        else if G.kind e = .heating then
          if x.storagePower (H.sArc e) t < 0 then
            x'.nodeTemp (G.src (H.sArc e)) t -
              (x'.heatPower e t - x.storagePower (H.sArc e) t) / (P.heatCap * mH (H.sArc e) t)
          else if 0 < x.storagePower (H.sArc e) t then
            x'.nodeTemp (G.tgt (H.sArc e)) t
          else x'.endTemp e t
        else x'.endTemp e t
      bPos := fun e t ↦
        if G.kind e = .storage then (if 0 < x.storagePower e t then 0 else 1) else x'.bPos e t
      bNeg := fun e t ↦
        if G.kind e = .storage then (if 0 < x.storagePower e t then 1 else 0) else x'.bNeg e t
      heatPower := fun e t ↦
        if G.kind e = .heating then x'.heatPower e t - x.storagePower (H.sArc e) t
        else x'.heatPower e t
      storagePower := fun e t ↦ if G.kind e = .storage then x.storagePower e t else 0
      pumpPower := fun e t ↦
        if G.kind e = .storage then
          (1 / (H.constEff * P.waterDensity)) *
            (x'.pressure (G.tgt e) t - x'.pressure (G.src e) t) * mS e t
        else if G.kind e = .heating then
          (1 / (H.constEff * P.waterDensity)) *
            (x'.pressure (G.tgt (H.sArc e)) t - x'.pressure (G.src (H.sArc e)) t) * mH (H.sArc e) t
        else x'.pumpPower e t }

section TransferD2

variable {G : StorageNetwork V A} {P : StorageParams G n} (H : StorageAssumption G P)

private theorem td2_nt_src (x x' : StorageState V A n) {a : A} (ha : G.kind a = .storage)
    (t : Fin n) :
    (transferToDecomp2 H x x').nodeTemp (G.src a) t =
      if 0 < x.storagePower a t then
        (x'.flow (H.hArc a) t * x'.nodeTemp (G.src a) t -
          decomp2StorageFlow H x x' a t *
            (x'.nodeTemp (G.tgt a) t +
              x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t))) /
          (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t)
      else x'.nodeTemp (G.src a) t := by
  classical
  have hex : ∃ b, G.kind b = .storage ∧ G.src a = G.src b := ⟨a, ha, rfl⟩
  have hfn : (transferToDecomp2 H x x').nodeTemp (G.src a) t =
      if h : ∃ b, G.kind b = .storage ∧ G.src a = G.src b then
        if 0 < x.storagePower h.choose t then
          (x'.flow (H.hArc h.choose) t * x'.nodeTemp (G.src h.choose) t -
            decomp2StorageFlow H x x' h.choose t *
              (if x.storagePower h.choose t < 0 then
                x'.nodeTemp (G.src h.choose) t -
                  x.storagePower h.choose t / (P.heatCap * decomp2StorageFlow H x x' h.choose t)
              else if 0 < x.storagePower h.choose t then
                x'.nodeTemp (G.tgt h.choose) t +
                  x.storagePower h.choose t / (P.heatCap * decomp2StorageFlow H x x' h.choose t)
              else x'.nodeTemp (G.src h.choose) t)) /
            (x'.flow (H.hArc h.choose) t - decomp2StorageFlow H x x' h.choose t)
        else x'.nodeTemp (G.src h.choose) t
      else x'.nodeTemp (G.src a) t := rfl
  rw [hfn]
  have heq : hex.choose = a := H.src_storage_inj hex.choose_spec.1 ha hex.choose_spec.2.symm
  simp only [hex, ↓reduceDIte, heq]
  by_cases hpos : 0 < x.storagePower a t
  · have hnneg : ¬ x.storagePower a t < 0 := by linarith
    simp [hpos, hnneg]
  · simp [hpos]

private theorem td2_nt_tgt (x x' : StorageState V A n) {a : A} (ha : G.kind a = .storage)
    (t : Fin n) :
    (transferToDecomp2 H x x').nodeTemp (G.tgt a) t = x'.nodeTemp (G.tgt a) t := by
  classical
  have hno : ¬ ∃ b, G.kind b = .storage ∧ G.tgt a = G.src b := by
    intro ⟨b, hb, heq⟩
    have s1 := G.endpoints_valid a; have s2 := G.endpoints_valid b
    rw [ha] at s1; rw [hb] at s2; rw [heq] at s1
    exact Bool.noConfusion (s1.2.symm.trans s2.1)
  dsimp [transferToDecomp2]
  simp [hno]

private theorem charging_maxFlow_pos [Fintype A] [DecidableEq V] {x : StorageState V A n}
    (hx : IsFullFeasible G P x) {a : A} (ha : G.kind a = .storage) {t : Fin n}
    (hposS : 0 < x.storagePower a t) : 0 < P.maxFlow a t := by
  have hbid : (G.kind a).isBidirectional = true := by simp [ha]
  have hSH := (hx.step t).storageHeat a ha
  have hsign := (hx.step t).storageSign a ha
  have hfb := (hx.step t).flowBounds a hbid
  have hdsum := (hx.step t).dirSum a hbid
  have hf_ne : x.flow a t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, mul_zero, zero_mul] at hSH; linarith
  have hbp0 : x.bPos a t = 0 := by
    rcases ((hx.step t).dirBinary a hbid).1 with h | h
    · exact h
    · exfalso; have hbn0 : x.bNeg a t = 0 := by linarith
      have hf_nn : 0 ≤ x.flow a t := by have := hfb.1; rw [hbn0, mul_zero] at this; linarith
      have hf_pos : 0 < x.flow a t := lt_of_le_of_ne hf_nn hf_ne.symm
      nlinarith
  have hbn1 : x.bNeg a t = 1 := by linarith
  have hf_le0 : x.flow a t ≤ 0 := by have := hfb.2; rw [hbp0, mul_zero] at this; exact this
  have hf_neg : x.flow a t < 0 := lt_of_le_of_ne hf_le0 hf_ne
  have := hfb.1; rw [hbn1, mul_one] at this; linarith

private theorem discharging_maxFlow_pos [Fintype A] [DecidableEq V] {x : StorageState V A n}
    (hx : IsFullFeasible G P x) {a : A} (ha : G.kind a = .storage) {t : Fin n}
    (hnegS : x.storagePower a t < 0) : 0 < P.maxFlow a t := by
  have hbid : (G.kind a).isBidirectional = true := by simp [ha]
  have hSH := (hx.step t).storageHeat a ha
  have hsign := (hx.step t).storageSign a ha
  have hfb := (hx.step t).flowBounds a hbid
  have hdsum := (hx.step t).dirSum a hbid
  have hf_ne : x.flow a t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, mul_zero, zero_mul] at hSH; linarith
  have hbp1 : x.bPos a t = 1 := by
    rcases ((hx.step t).dirBinary a hbid).1 with h | h
    · exfalso; have hbn1 : x.bNeg a t = 1 := by linarith
      have hf_le0 : x.flow a t ≤ 0 := by have := hfb.2; rw [h, mul_zero] at this; exact this
      have hf_neg : x.flow a t < 0 := lt_of_le_of_ne hf_le0 hf_ne
      nlinarith
    · exact h
  have hbn0 : x.bNeg a t = 0 := by linarith
  have hf_nn : 0 ≤ x.flow a t := by have := hfb.1; rw [hbn0, mul_zero] at this; linarith
  have hf_pos : 0 < x.flow a t := lt_of_le_of_ne hf_nn hf_ne.symm
  have := hfb.2; rw [hbp1, mul_one] at this; linarith

private theorem d2sf_dis (x x' : StorageState V A n) (a : A) (t : Fin n)
    (h : x.storagePower a t < 0) :
    decomp2StorageFlow H x x' a t =
      if x'.heatPower (H.hArc a) t < x.storagePower a t then
        min ((x.storagePower a t / x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t)
          (P.maxFlow a t)
      else min (x'.flow (H.hArc a) t / 2) (P.maxFlow a t) := by
  simp [decomp2StorageFlow, h]

private theorem d2sf_chg (x x' : StorageState V A n) (a : A) (t : Fin n)
    (h : 0 < x.storagePower a t) :
    decomp2StorageFlow H x x' a t = -P.maxFlow a t := by
  have hn : ¬ x.storagePower a t < 0 := by linarith
  simp [decomp2StorageFlow, hn, h]

private theorem d2sf_zero (x x' : StorageState V A n) (a : A) (t : Fin n)
    (h : x.storagePower a t = 0) :
    decomp2StorageFlow H x x' a t = 0 := by
  simp [decomp2StorageFlow, h]

/-- Core verification of `transferToDecomp2` for `IsDecomp2LiteralFeasible` plus individual pump
equations, heating start temperature, and supply node temperature matching. -/
private theorem transferToDecomp2_core [Fintype A] [DecidableEq V]
    {x x' : StorageState V A n}
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x)
    (hx' : IsDecomp1Feasible G P x') (hpos' : HasPositiveConnectorFlow H x')
    (hDis : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 → 0 < x'.flow (H.hArc a) t) :
    IsDecomp2LiteralFeasible H x' (transferToDecomp2 H x x') ∧
    (∀ a t, G.kind a = .storage →
      (transferToDecomp2 H x x').storagePower a t = x.storagePower a t ∧
      (transferToDecomp2 H x x').heatPower (H.hArc a) t =
        x'.heatPower (H.hArc a) t - x.storagePower a t ∧
      (transferToDecomp2 H x x').pumpPower a t =
        (1 / (H.constEff * P.waterDensity)) *
          (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) *
          (transferToDecomp2 H x x').flow a t ∧
      (transferToDecomp2 H x x').pumpPower (H.hArc a) t =
        (1 / (H.constEff * P.waterDensity)) *
          (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) *
          (transferToDecomp2 H x x').flow (H.hArc a) t ∧
      (transferToDecomp2 H x x').pumpPower a t +
        (transferToDecomp2 H x x').pumpPower (H.hArc a) t = x'.pumpPower (H.hArc a) t ∧
      (transferToDecomp2 H x x').startTemp (H.hArc a) t =
        (transferToDecomp2 H x x').nodeTemp (G.src a) t ∧
      (transferToDecomp2 H x x').nodeTemp (G.tgt a) t = x'.nodeTemp (G.tgt a) t ∧
      0 ≤ (transferToDecomp2 H x x').flow (H.hArc a) t) := by
  classical
  let x'' := transferToDecomp2 H x x'
  have hcp_ne : P.heatCap ≠ 0 := ne_of_gt hP.heatCap_pos
  have hm_bounds : ∀ a t, G.kind a = .storage →
      (x.storagePower a t < 0 → 0 < decomp2StorageFlow H x x' a t ∧
        decomp2StorageFlow H x x' a t ≤ P.maxFlow a t ∧
        decomp2StorageFlow H x x' a t < x'.flow (H.hArc a) t) ∧
      (0 < x.storagePower a t → 0 < P.maxFlow a t ∧
        decomp2StorageFlow H x x' a t = -P.maxFlow a t) := by
    intro a t ha
    refine ⟨fun hneg ↦ ?_,
      fun hposS ↦ ⟨charging_maxFlow_pos hx ha hposS, d2sf_chg H x x' a t hposS⟩⟩
    have hf_pos := hDis a t ha hneg
    have hmax_pos := discharging_maxFlow_pos hx ha hneg
    rw [d2sf_dis H x x' a t hneg]
    split_ifs with hlt
    · have hQneg : x'.heatPower (H.hArc a) t < 0 := lt_trans hlt hneg
      have hrat_pos : 0 < x.storagePower a t / x'.heatPower (H.hArc a) t :=
        div_pos_of_neg_of_neg hneg hQneg
      have hrat_lt : x.storagePower a t / x'.heatPower (H.hArc a) t < 1 :=
        (div_lt_one_of_neg hQneg).mpr hlt
      exact ⟨lt_min (mul_pos hrat_pos hf_pos) hmax_pos, min_le_right _ _,
        lt_of_le_of_lt (min_le_left _ _) (by nlinarith)⟩
    · exact ⟨lt_min (by linarith) hmax_pos, min_le_right _ _,
        lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hfS : ∀ a t, G.kind a = .storage → x''.flow a t = decomp2StorageFlow H x x' a t :=
    fun a t ha ↦ by simp [x'', transferToDecomp2, ha]
  have hfH : ∀ a t, G.kind a = .storage →
      x''.flow (H.hArc a) t = x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t :=
    fun a t ha ↦ by simp [x'', transferToDecomp2, H.hArc_heating ha, H.sArc_hArc ha]
  have hsP : ∀ a t, G.kind a = .storage → x''.storagePower a t = x.storagePower a t :=
    fun a t ha ↦ by simp [x'', transferToDecomp2, ha]
  have hhP : ∀ a t, G.kind a = .storage →
      x''.heatPower (H.hArc a) t = x'.heatPower (H.hArc a) t - x.storagePower a t :=
    fun a t ha ↦ by simp [x'', transferToDecomp2, H.hArc_heating ha, H.sArc_hArc ha]
  have hpS : ∀ a t, G.kind a = .storage →
      x''.pumpPower a t = (1 / (H.constEff * P.waterDensity)) *
        (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) * x''.flow a t :=
    fun a t ha ↦ by simp [x'', transferToDecomp2, ha]
  have hpH : ∀ a t, G.kind a = .storage →
      x''.pumpPower (H.hArc a) t = (1 / (H.constEff * P.waterDensity)) *
        (x'.pressure (G.tgt a) t - x'.pressure (G.src a) t) * x''.flow (H.hArc a) t :=
    fun a t ha ↦ by simp [x'', transferToDecomp2, H.hArc_heating ha, H.sArc_hArc ha]
  have hpSum : ∀ a t, G.kind a = .storage →
      x''.pumpPower a t + x''.pumpPower (H.hArc a) t = x'.pumpPower (H.hArc a) t := by
    intro a t ha
    have hh := H.hArc_heating ha
    have hp' := (hx'.full.step t).pumpPowerEq (H.hArc a) (Or.inl hh)
    rw [H.pumpEff_eq (H.hArc a) (Or.inl hh), H.hArc_src ha, H.hArc_tgt ha] at hp'
    rw [hpS a t ha, hpH a t ha, hfS a t ha, hfH a t ha, hp']; ring
  have hstH : ∀ a t, G.kind a = .storage →
      x''.startTemp (H.hArc a) t = x''.nodeTemp (G.src a) t := by
    intro a t ha
    rw [td2_nt_src H x x' ha t]
    have h1 : x''.startTemp (H.hArc a) t =
        (if 0 < x.storagePower a t then
          (x'.flow (H.hArc a) t * x'.nodeTemp (G.src a) t -
            decomp2StorageFlow H x x' a t *
              (if x.storagePower a t < 0 then
                x'.nodeTemp (G.src a) t -
                  x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
              else if 0 < x.storagePower a t then
                x'.nodeTemp (G.tgt a) t +
                  x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
              else x'.nodeTemp (G.src a) t)) /
            (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t)
        else x'.nodeTemp (G.src a) t) := by
      simp [x'', transferToDecomp2, H.hArc_heating ha, H.sArc_hArc ha]
    rw [h1]
    by_cases hposS : 0 < x.storagePower a t
    · have hnneg : ¬ x.storagePower a t < 0 := by linarith
      simp [hposS, hnneg]
    · simp [hposS]
  have hmH_nn : ∀ a t, G.kind a = .storage → 0 ≤ x''.flow (H.hArc a) t := by
    intro a t ha; rw [hfH a t ha]
    have hf'_nn := (hx'.full.step t).fixedArcFlowNonneg (H.hArc a) (Or.inr (H.hArc_heating ha))
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · linarith [((hm_bounds a t ha).1 hneg).2.2]
    · rw [d2sf_zero H x x' a t hzero, sub_zero]; exact hf'_nn
    · obtain ⟨_, hm_eq⟩ := (hm_bounds a t ha).2 hposS; rw [hm_eq]; linarith
  have hcum : ∀ a t, G.kind a = .storage → cumStoragePower x'' a t = cumStoragePower x a t :=
    fun a t ha ↦ by
      rw [cumStoragePower_def, cumStoragePower_def]
      exact Finset.sum_congr rfl fun l _ ↦ hsP a l ha
  have hx'Q : ∀ a t, G.kind a = .storage →
      x'.heatPower (H.hArc a) t =
        P.heatCap * x'.flow (H.hArc a) t *
          (x'.nodeTemp (G.src a) t - x'.nodeTemp (G.tgt a) t) := by
    intro a t ha
    have hQ := (hx'.full.step t).heatingHeat (H.hArc a) (H.hArc_heating ha)
    rw [H.hArc_src ha] at hQ
    have htm := (H.tempMix_tgt_iff hpos' (fun e s ↦ (hx'.full.step s).fixedDir e) ha t).mp
      ((hx'.full.step t).tempMix (G.tgt a))
    rw [hx'.storageFlowZero a t ha, mul_zero, zero_mul, zero_add, zero_add] at htm
    rw [hQ]; linear_combination P.heatCap * htm
  refine ⟨?_, fun a t ha ↦ ⟨hsP a t ha, hhP a t ha, hpS a t ha, hpH a t ha, hpSum a t ha,
    hstH a t ha, td2_nt_tgt H x x' ha t, hmH_nn a t ha⟩⟩
  refine
    { storageHeat := fun a t ha ↦ ?_
      heatingHeat := fun a t ha ↦ ?_
      pumpPowerSum := fun a t ha ↦ by rw [hpS a t ha, hpH a t ha]; ring
      storageCapLower := fun a t ha ↦ by rw [hcum a t ha]; exact hx.storageCapLower a t ha
      storageCapUpper := fun a t ha ↦ by rw [hcum a t ha]; exact hx.storageCapUpper a t ha
      storageSign := fun a t ha ↦ ?_
      costBalance := fun a t ha ↦ by
        rw [hpSum a t ha, hsP a t ha, hhP a t ha, H.elecCost_eq ha t]; ring
      flowSum := fun a t ha ↦ by rw [hfS a t ha, hfH a t ha]; ring
      tempMixSrc := fun a t ha ↦ ?_
      tempMixTgt := fun a t ha ↦ ?_
      startTempEq := fun a t ha ↦ ?_
      dirSum := fun a t ha ↦ by simp [transferToDecomp2, ha]; split_ifs <;> ring
      flowBounds := fun a t ha ↦ ?_
      dirBinary := fun a t ha ↦ by
        simp only [transferToDecomp2, ha, ite_true]; split_ifs <;> simp }
  · rw [hsP a t ha, hfS a t ha]
    have hst : x''.startTemp a t =
        if 0 < x.storagePower a t then x'.nodeTemp (G.tgt a) t else x'.nodeTemp (G.src a) t := by
      simp [x'', transferToDecomp2, ha]
    have het : x''.endTemp a t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else if 0 < x.storagePower a t then
          x'.nodeTemp (G.tgt a) t +
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else x'.nodeTemp (G.src a) t := by simp [x'', transferToDecomp2, ha]
    rw [hst, het]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · obtain ⟨hm_pos, _, _⟩ := (hm_bounds a t ha).1 hneg
      simp only [hneg, (by linarith : ¬ 0 < x.storagePower a t), ite_true, ite_false,
        abs_of_pos hm_pos]
      have hne : P.heatCap * decomp2StorageFlow H x x' a t ≠ 0 :=
        mul_ne_zero hcp_ne (ne_of_gt hm_pos)
      field_simp [hne]; ring
    · simp [hzero, d2sf_zero H x x' a t hzero]
    · obtain ⟨hm_pos, hm_eq⟩ := (hm_bounds a t ha).2 hposS
      simp only [hposS, (by linarith : ¬ x.storagePower a t < 0), ite_true, ite_false,
        hm_eq, abs_neg, abs_of_pos hm_pos]
      have hne : P.heatCap * -P.maxFlow a t ≠ 0 :=
        mul_ne_zero hcp_ne (neg_ne_zero.mpr (ne_of_gt hm_pos))
      field_simp [hne]; ring
  · rw [hhP a t ha, hfH a t ha, hstH a t ha, td2_nt_src H x x' ha t]
    have hh := H.hArc_heating ha
    have hetH : x''.endTemp (H.hArc a) t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            (x'.heatPower (H.hArc a) t - x.storagePower a t) /
              (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t))
        else if 0 < x.storagePower a t then x'.nodeTemp (G.tgt a) t
        else x'.endTemp (H.hArc a) t := by simp [x'', transferToDecomp2, hh, H.sArc_hArc ha]
    rw [hetH]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · obtain ⟨_, _, hm_lt⟩ := (hm_bounds a t ha).1 hneg
      simp only [hneg, (by linarith : ¬ 0 < x.storagePower a t), ite_true, ite_false]
      have hne : P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t) ≠ 0 :=
        mul_ne_zero hcp_ne (by linarith)
      field_simp [hne]; ring
    · simp only [hzero, lt_self_iff_false, ite_false, sub_zero, d2sf_zero H x x' a t hzero]
      rw [← H.hArc_src ha]; exact (hx'.full.step t).heatingHeat (H.hArc a) hh
    · obtain ⟨hm_pos, hm_eq⟩ := (hm_bounds a t ha).2 hposS
      have hf'_nn := (hx'.full.step t).fixedArcFlowNonneg (H.hArc a) (Or.inr hh)
      simp only [hposS, (by linarith : ¬ x.storagePower a t < 0), ite_true, ite_false]
      have hmS_ne : decomp2StorageFlow H x x' a t ≠ 0 := by rw [hm_eq]; linarith [hm_pos]
      have hneH : x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t ≠ 0 := by
        rw [hm_eq]; linarith
      rw [hx'Q a t ha]; field_simp [hmS_ne, hneH, hcp_ne]; ring
  · rw [hsP a t ha, hfS a t ha]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) (le_of_lt ((hm_bounds a t ha).1 hneg).1)
    · rw [hzero, zero_mul]
    · obtain ⟨_, hm_eq⟩ := (hm_bounds a t ha).2 hposS; rw [hm_eq]; nlinarith
  · rw [td2_nt_src H x x' ha t, hfS a t ha]
    have hbn : x''.bNeg a t = if 0 < x.storagePower a t then 1 else 0 := by
      simp [x'', transferToDecomp2, ha]
    have het : x''.endTemp a t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else if 0 < x.storagePower a t then
          x'.nodeTemp (G.tgt a) t +
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else x'.nodeTemp (G.src a) t := by simp [x'', transferToDecomp2, ha]
    have hR := H.flow_retArc_eq (fun u s ↦ (hx'.full.step s).flowCons u) ha t
    rw [hx'.storageFlowZero a t ha, zero_add] at hR
    have htmR := (H.tempMix_src_iff hpos' (fun e s ↦ (hx'.full.step s).fixedDir e) ha t).mp
      ((hx'.full.step t).tempMix (G.src a))
    rw [hx'.storageFlowZero a t ha, mul_zero, zero_mul, sub_zero, sub_zero] at htmR
    rw [hbn, het]
    by_cases hposS : 0 < x.storagePower a t
    · obtain ⟨_, hm_eq⟩ := (hm_bounds a t ha).2 hposS
      have hf'_nn := (hx'.full.step t).fixedArcFlowNonneg (H.hArc a) (Or.inr (H.hArc_heating ha))
      have hmH_ne : x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t ≠ 0 := by
        rw [hm_eq]; linarith
      simp only [hposS, (by linarith : ¬ x.storagePower a t < 0), ite_true, ite_false, one_mul]
      rw [hR, mul_div_cancel₀ _ hmH_ne, ← hR, htmR]
    · simp only [hposS, ite_false, zero_mul, sub_zero, htmR]
  · rw [td2_nt_tgt H x x' ha t, hfS a t ha, hfH a t ha]
    have hh := H.hArc_heating ha
    have hbp : x''.bPos a t = if 0 < x.storagePower a t then 0 else 1 := by
      simp [x'', transferToDecomp2, ha]
    have hetS : x''.endTemp a t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else if 0 < x.storagePower a t then
          x'.nodeTemp (G.tgt a) t +
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else x'.nodeTemp (G.src a) t := by simp [x'', transferToDecomp2, ha]
    have hetH : x''.endTemp (H.hArc a) t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            (x'.heatPower (H.hArc a) t - x.storagePower a t) /
              (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t))
        else if 0 < x.storagePower a t then x'.nodeTemp (G.tgt a) t
        else x'.endTemp (H.hArc a) t := by simp [x'', transferToDecomp2, hh, H.sArc_hArc ha]
    rw [hbp, hetS, hetH]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · obtain ⟨hm_pos, _, hm_lt⟩ := (hm_bounds a t ha).1 hneg
      simp only [hneg, (by linarith : ¬ 0 < x.storagePower a t), ite_true, ite_false, one_mul]
      have hneS : P.heatCap * decomp2StorageFlow H x x' a t ≠ 0 :=
        mul_ne_zero hcp_ne (ne_of_gt hm_pos)
      have hneH : P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t) ≠ 0 :=
        mul_ne_zero hcp_ne (by linarith)
      rw [hx'Q a t ha]; field_simp [hneS, hneH, hcp_ne]; ring
    · have htm := (H.tempMix_tgt_iff hpos' (fun e s ↦ (hx'.full.step s).fixedDir e) ha t).mp
        ((hx'.full.step t).tempMix (G.tgt a))
      rw [hx'.storageFlowZero a t ha, mul_zero, zero_mul, zero_add, zero_add] at htm
      simp only [hzero, lt_self_iff_false, ite_false, d2sf_zero H x x' a t hzero,
        sub_zero, one_mul, htm, zero_mul, zero_add]
    · simp only [hposS, (by linarith : ¬ x.storagePower a t < 0), ite_true, ite_false,
        zero_mul, zero_add]
  · rw [td2_nt_src H x x' ha t, td2_nt_tgt H x x' ha t]
    simp only [transferToDecomp2, ha, ite_true]; split_ifs <;> ring
  · rw [hfS a t ha]
    have hbp : x''.bPos a t = if 0 < x.storagePower a t then 0 else 1 := by
      simp [x'', transferToDecomp2, ha]
    have hbn : x''.bNeg a t = if 0 < x.storagePower a t then 1 else 0 := by
      simp [x'', transferToDecomp2, ha]
    rw [hbp, hbn]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · obtain ⟨_, hm_le, _⟩ := (hm_bounds a t ha).1 hneg
      simp only [(by linarith : ¬ 0 < x.storagePower a t), ite_false, mul_zero, mul_one]
      exact ⟨by linarith, hm_le⟩
    · simp only [hzero, lt_self_iff_false, ite_false, d2sf_zero H x x' a t hzero,
        mul_zero, mul_one, le_refl, true_and]
      exact hP.maxFlow_nonneg a t (by simp [ha])
    · obtain ⟨_, hm_eq⟩ := (hm_bounds a t ha).2 hposS
      simp only [hposS, ite_true, hm_eq, mul_one, mul_zero]; exact ⟨le_refl _, by linarith⟩

/-- Second-stage solution transfer for the literal `(D'')` model: for any full feasible state `x`
and any first-stage feasible state `x'` with positive connector flows, if every discharging step
has `0 < x'.flow (h(a)) t`, there exists `x''` satisfying `IsDecomp2LiteralFeasible H x' x''` and
the power transfer equations. -/
theorem exists_decomp2Literal_of_fullFeasible [Fintype A] [DecidableEq V]
    {x x' : StorageState V A n}
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x)
    (hx' : IsDecomp1Feasible G P x') (hpos' : HasPositiveConnectorFlow H x')
    (hDis : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 → 0 < x'.flow (H.hArc a) t) :
    ∃ x'' : StorageState V A n,
      IsDecomp2LiteralFeasible H x' x'' ∧
      (∀ a t, G.kind a = .storage →
        x''.storagePower a t = x.storagePower a t ∧
        x''.heatPower (H.hArc a) t = x'.heatPower (H.hArc a) t - x.storagePower a t ∧
        x''.pumpPower a t + x''.pumpPower (H.hArc a) t = x'.pumpPower (H.hArc a) t) := by
  obtain ⟨hlit, hprops⟩ := transferToDecomp2_core H hP hx hx' hpos' hDis
  exact ⟨transferToDecomp2 H x x', hlit,
    fun a t ha ↦ ⟨(hprops a t ha).1, (hprops a t ha).2.1, (hprops a t ha).2.2.2.2.1⟩⟩

/-- Second-stage solution transfer for the bound-complete `(D'')` model: under the discharging
heat bound `x'.heatPower (h(a)) t ≤ x.storagePower a t`, charging capacity and supply-temperature
bounds, and pressure-rise bound `x'.pressure (src a) t ≤ x'.pressure (tgt a) t`,
`transferToDecomp2 H x x'` satisfies `IsDecomp2BoundedFeasible` and the power transfer equations. -/
theorem exists_decomp2Bounded_of_fullFeasible [Fintype A] [DecidableEq V]
    {x x' : StorageState V A n}
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x)
    (hx' : IsDecomp1Feasible G P x') (hpos' : HasPositiveConnectorFlow H x')
    (hDis : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 →
      x'.heatPower (H.hArc a) t ≤ x.storagePower a t)
    (hChg : ∀ a t, G.kind a = .storage → 0 < x.storagePower a t →
      x.storagePower a t ≤
        P.heatCap * P.maxFlow a t * (x'.nodeTemp (G.tgt a) t - P.ambientTemp) ∧
      x'.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hPress : ∀ a t, G.kind a = .storage → x'.pressure (G.src a) t ≤ x'.pressure (G.tgt a) t) :
    ∃ x'' : StorageState V A n,
      IsDecomp2BoundedFeasible H x' x'' ∧
      (∀ a t, G.kind a = .storage →
        x''.storagePower a t = x.storagePower a t ∧
        x''.heatPower (H.hArc a) t = x'.heatPower (H.hArc a) t - x.storagePower a t ∧
        x''.pumpPower a t + x''.pumpPower (H.hArc a) t = x'.pumpPower (H.hArc a) t) := by
  have hDisFlow : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 →
      0 < x'.flow (H.hArc a) t := by
    intro a t ha hneg
    have hqle := hDis a t ha hneg
    have hh := H.hArc_heating ha
    have hf_nn := (hx'.full.step t).fixedArcFlowNonneg (H.hArc a) (Or.inr hh)
    have hQ := (hx'.full.step t).heatingHeat (H.hArc a) hh
    have hf_ne : x'.flow (H.hArc a) t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hQ; linarith
    exact lt_of_le_of_ne hf_nn hf_ne.symm
  obtain ⟨hlit, hprops⟩ := transferToDecomp2_core H hP hx hx' hpos' hDisFlow
  let x'' := transferToDecomp2 H x x'
  have hchg_lo : ∀ a t, G.kind a = .storage → 0 < x.storagePower a t →
      P.ambientTemp ≤ x'.nodeTemp (G.tgt a) t +
        x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t) := by
    intro a t ha hposS
    have hm_pos := charging_maxFlow_pos hx ha hposS
    rw [d2sf_chg H x x' a t hposS]
    have hdiv : x.storagePower a t / (P.heatCap * -P.maxFlow a t) =
        -(x.storagePower a t / (P.heatCap * P.maxFlow a t)) := by ring
    rw [hdiv]
    have hle : x.storagePower a t / (P.heatCap * P.maxFlow a t) ≤
        x'.nodeTemp (G.tgt a) t - P.ambientTemp :=
      (div_le_iff₀ (mul_pos hP.heatCap_pos hm_pos)).mpr (by linarith [(hChg a t ha hposS).1])
    linarith
  refine ⟨x'', ?_, fun a t ha ↦ ⟨(hprops a t ha).1, (hprops a t ha).2.1, (hprops a t ha).2.2.2.2.1⟩⟩
  refine
    { literal := hlit
      storagePumpEq := fun a t ha ↦ (hprops a t ha).2.2.1
      heatingPumpEq := fun a t ha ↦ (hprops a t ha).2.2.2.1
      heatingStartTemp := fun a t ha ↦ (hprops a t ha).2.2.2.2.2.1
      tgtTempEq := fun a t ha ↦ (hprops a t ha).2.2.2.2.2.2.1
      srcTempLower := fun a t ha ↦ ?_
      storageEndTempLower := fun a t ha ↦ ?_
      heatingEndTempLower := fun a t ha ↦ ?_
      heatingEndTempUpper := fun a t ha ↦ ?_
      heatingPumpNonneg := fun a t ha ↦ ?_
      heatingHeatNonpos := fun a t ha ↦ ?_
      heatingFlowNonneg := fun a t ha ↦ (hprops a t ha).2.2.2.2.2.2.2 }
  · rw [td2_nt_src H x x' ha t]
    split_ifs with hposS
    · have hm_pos := charging_maxFlow_pos hx ha hposS
      have hm_eq := d2sf_chg H x x' a t hposS
      have hf'_nn := (hx'.full.step t).fixedArcFlowNonneg (H.hArc a) (Or.inr (H.hArc_heating ha))
      have hmH_pos : 0 < x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t := by
        rw [hm_eq]; linarith
      have het_lo := hchg_lo a t ha hposS
      have hr_lo := (hx'.full.step t).nodeTempLower (G.src a)
      rw [le_div_iff₀ hmH_pos]
      have hm_neg : decomp2StorageFlow H x x' a t < 0 := by rw [hm_eq]; linarith
      nlinarith
    · exact (hx'.full.step t).nodeTempLower (G.src a)
  · have het : x''.endTemp a t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else if 0 < x.storagePower a t then
          x'.nodeTemp (G.tgt a) t +
            x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t)
        else x'.nodeTemp (G.src a) t := by classical simp [x'', transferToDecomp2, ha]
    rw [het]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · have hf_pos := hDisFlow a t ha hneg
      have hm_pos := discharging_maxFlow_pos hx ha hneg
      have hmS_pos : 0 < decomp2StorageFlow H x x' a t := by
        rw [d2sf_dis H x x' a t hneg]
        split_ifs with hlt
        · exact lt_min (mul_pos (div_pos_of_neg_of_neg hneg (lt_trans hlt hneg)) hf_pos) hm_pos
        · exact lt_min (by linarith) hm_pos
      simp only [hneg, ite_true]
      have hdiv_neg : x.storagePower a t / (P.heatCap * decomp2StorageFlow H x x' a t) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_lt hneg)
          (le_of_lt (mul_pos hP.heatCap_pos hmS_pos))
      linarith [(hx'.full.step t).nodeTempLower (G.src a)]
    · simp only [hzero, lt_self_iff_false, ite_false]
      exact (hx'.full.step t).nodeTempLower (G.src a)
    · simp only [hposS, (by linarith : ¬ x.storagePower a t < 0), ite_false, ite_true]
      exact hchg_lo a t ha hposS
  · have hh := H.hArc_heating ha
    have hetH : x''.endTemp (H.hArc a) t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            (x'.heatPower (H.hArc a) t - x.storagePower a t) /
              (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t))
        else if 0 < x.storagePower a t then x'.nodeTemp (G.tgt a) t
        else x'.endTemp (H.hArc a) t := by
      classical simp [x'', transferToDecomp2, hh, H.sArc_hArc ha]
    rw [hetH]
    split_ifs with hneg hposS
    · have hqle := hDis a t ha hneg; have hf_pos := hDisFlow a t ha hneg
      have hm_lt : decomp2StorageFlow H x x' a t < x'.flow (H.hArc a) t := by
        rw [d2sf_dis H x x' a t hneg]
        split_ifs with hlt
        · have hrat_lt : x.storagePower a t / x'.heatPower (H.hArc a) t < 1 :=
            (div_lt_one_of_neg (lt_trans hlt hneg)).mpr hlt
          exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdiv_nonpos : (x'.heatPower (H.hArc a) t - x.storagePower a t) /
          (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith)
          (le_of_lt (mul_pos hP.heatCap_pos (by linarith)))
      linarith [(hx'.full.step t).nodeTempLower (G.src a)]
    · exact (hx'.full.step t).nodeTempLower (G.tgt a)
    · exact (hx'.full.step t).endTempLower (H.hArc a)
  · have hh := H.hArc_heating ha
    have hQ := (hx'.full.step t).heatingHeat (H.hArc a) hh; rw [H.hArc_src ha] at hQ
    have hetH : x''.endTemp (H.hArc a) t =
        if x.storagePower a t < 0 then
          x'.nodeTemp (G.src a) t -
            (x'.heatPower (H.hArc a) t - x.storagePower a t) /
              (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t))
        else if 0 < x.storagePower a t then x'.nodeTemp (G.tgt a) t
        else x'.endTemp (H.hArc a) t := by
      classical simp [x'', transferToDecomp2, hh, H.sArc_hArc ha]
    rw [hetH]
    split_ifs with hneg hposS
    · have hqle := hDis a t ha hneg; have hf_pos := hDisFlow a t ha hneg
      have het_ub := (hx'.full.step t).heatingEndTempUpper (H.hArc a) hh
      by_cases hlt : x'.heatPower (H.hArc a) t < x.storagePower a t
      · have hQneg : x'.heatPower (H.hArc a) t < 0 := lt_trans hlt hneg
        have hm_le : decomp2StorageFlow H x x' a t ≤
            (x.storagePower a t / x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t := by
          rw [d2sf_dis H x x' a t hneg]; simp only [hlt, ite_true]; exact min_le_left _ _
        have hmH_ge : ((x'.heatPower (H.hArc a) t - x.storagePower a t) /
            x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t ≤
            x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t := by
          have : 1 - x.storagePower a t / x'.heatPower (H.hArc a) t =
              (x'.heatPower (H.hArc a) t - x.storagePower a t) / x'.heatPower (H.hArc a) t := by
            field_simp [ne_of_lt hQneg]
          nlinarith
        have hnum_pos : 0 < -(x'.heatPower (H.hArc a) t - x.storagePower a t) := by linarith
        have hden1_pos : 0 < P.heatCap * (((x'.heatPower (H.hArc a) t - x.storagePower a t) /
            x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t) :=
          mul_pos hP.heatCap_pos (mul_pos (div_pos_of_neg_of_neg (by linarith) hQneg) hf_pos)
        have hdiv_le : -(x'.heatPower (H.hArc a) t - x.storagePower a t) /
            (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t)) ≤
            -(x'.heatPower (H.hArc a) t - x.storagePower a t) /
              (P.heatCap * (((x'.heatPower (H.hArc a) t - x.storagePower a t) /
                x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t)) :=
          div_le_div_of_nonneg_left (le_of_lt hnum_pos) hden1_pos
            (mul_le_mul_of_nonneg_left hmH_ge (le_of_lt hP.heatCap_pos))
        have hsimp : -(x'.heatPower (H.hArc a) t - x.storagePower a t) /
            (P.heatCap * (((x'.heatPower (H.hArc a) t - x.storagePower a t) /
              x'.heatPower (H.hArc a) t) * x'.flow (H.hArc a) t)) =
            x'.endTemp (H.hArc a) t - x'.nodeTemp (G.src a) t := by
          have h1 : x'.heatPower (H.hArc a) t - x.storagePower a t ≠ 0 := by linarith
          have h3 : x'.flow (H.hArc a) t ≠ 0 := ne_of_gt hf_pos
          have h4 : P.heatCap ≠ 0 := ne_of_gt hP.heatCap_pos
          have h5 : P.heatCap * x'.flow (H.hArc a) t *
              (x'.nodeTemp (G.src a) t - x'.endTemp (H.hArc a) t) - x.storagePower a t ≠ 0 := by
            rw [← hQ]; exact h1
          have h6 : P.heatCap * x'.flow (H.hArc a) t *
              (x'.nodeTemp (G.src a) t - x'.endTemp (H.hArc a) t) ≠ 0 := by
            rw [← hQ]; exact ne_of_lt hQneg
          rw [hQ]; field_simp [h5, h6, h3, h4]; ring
        have hneg_div : x'.nodeTemp (G.src a) t -
            (x'.heatPower (H.hArc a) t - x.storagePower a t) /
              (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t)) =
            x'.nodeTemp (G.src a) t +
              (-(x'.heatPower (H.hArc a) t - x.storagePower a t)) /
                (P.heatCap * (x'.flow (H.hArc a) t - decomp2StorageFlow H x x' a t)) := by ring
        linarith
      · have hqeq : x'.heatPower (H.hArc a) t = x.storagePower a t := by linarith
        rw [hqeq, sub_self, zero_div, sub_zero]
        have hQneg : x'.heatPower (H.hArc a) t < 0 := by linarith
        rw [hQ] at hQneg
        have : x'.nodeTemp (G.src a) t < x'.endTemp (H.hArc a) t := by
          by_contra hc; push Not at hc
          have : 0 ≤ P.heatCap * x'.flow (H.hArc a) t *
              (x'.nodeTemp (G.src a) t - x'.endTemp (H.hArc a) t) :=
            mul_nonneg (mul_nonneg (le_of_lt hP.heatCap_pos) (le_of_lt hf_pos)) (by linarith)
          linarith
        linarith
    · exact (hChg a t ha hposS).2
    · exact (hx'.full.step t).heatingEndTempUpper (H.hArc a) hh
  · rw [(hprops a t ha).2.2.2.1]
    have hden : 0 ≤ 1 / (H.constEff * P.waterDensity) := by
      have := H.constEff_pos; have := hP.waterDensity_pos; positivity
    exact mul_nonneg (mul_nonneg hden (by linarith [hPress a t ha])) (hprops a t ha).2.2.2.2.2.2.2
  · rw [(hprops a t ha).2.1]
    rcases lt_trichotomy (x.storagePower a t) 0 with hneg | hzero | hposS
    · linarith [hDis a t ha hneg]
    · rw [hzero, sub_zero]; exact (hx'.full.step t).heatingHeatNonpos (H.hArc a) (H.hArc_heating ha)
    · linarith [(hx'.full.step t).heatingHeatNonpos (H.hArc a) (H.hArc_heating ha)]

/-- Objective comparison under first-stage optimality: when `decomp1Objective G P x' ≤
decomp1Objective G P (transferToDecomp1 H x)` and `x''` satisfies the power transfer equations,
`decomp2Objective G P x'' ≤ fullObjective G P x`. -/
private theorem decomp2Objective_le_of_transfer [Fintype A]
    {x x' x'' : StorageState V A n}
    (hopt1 : decomp1Objective G P x' ≤ decomp1Objective G P (transferToDecomp1 H x))
    (htr : ∀ a t, G.kind a = .storage →
      x''.storagePower a t = x.storagePower a t ∧
      x''.heatPower (H.hArc a) t = x'.heatPower (H.hArc a) t - x.storagePower a t ∧
      x''.pumpPower a t + x''.pumpPower (H.hArc a) t = x'.pumpPower (H.hArc a) t) :
    decomp2Objective G P x'' ≤ fullObjective G P x := by
  rw [decomp2Objective_eq_fullObjective, H.fullObjective_eq_sum_storage x'']
  have hrew : ∑ t : Fin n, ∑ a ∈ G.storageArcs,
      (P.elecCost (H.hArc a) t * (x''.pumpPower a t + x''.pumpPower (H.hArc a) t) -
        P.heatCost (H.hArc a) t * x''.heatPower (H.hArc a) t) =
      decomp1Objective G P x' +
        ∑ t : Fin n, ∑ a ∈ G.storageArcs, P.heatCost (H.hArc a) t * x.storagePower a t := by
    rw [H.decomp1Objective_eq_sum_storage x', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨_, hq, hp⟩ := htr a t (G.mem_storageArcs.mp ha)
    rw [hp, hq]; ring
  rw [hrew]
  have h1 := decomp1Objective_transfer_eq H x
  linarith

/-- Second-stage objective domination for the literal `(D'')` model: if `x'` is optimal for `(D')`
(among states with positive connector flows) and `x` is a full feasible state satisfying the
first-stage boundary inequalities and `0 < x'.flow (h(a)) t` on discharging steps, there exists
`x''` feasible for `IsDecomp2LiteralFeasible H x' x''` with
`decomp2Objective G P x'' ≤ fullObjective G P x`. -/
theorem exists_decomp2Literal_obj_le [Fintype A] [DecidableEq V]
    {x x' : StorageState V A n}
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x) (hpos : HasPositiveConnectorFlow H x)
    (hx' : IsDecomp1Feasible G P x') (hpos' : HasPositiveConnectorFlow H x')
    (hopt1 : ∀ y, IsDecomp1Feasible G P y → HasPositiveConnectorFlow H y →
      decomp1Objective G P x' ≤ decomp1Objective G P y)
    (hTempLe : ∀ a t, G.kind a = .storage → x.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hRetLeSup : ∀ a t, G.kind a = .storage →
      x.endTemp (H.retArc a) t ≤ x.nodeTemp (G.tgt a) t)
    (hPressRise : ∀ a t, G.kind a = .storage →
      x.pressure (G.src a) t ≤ x.pressure (G.tgt a) t)
    (hDis : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 → 0 < x'.flow (H.hArc a) t) :
    ∃ x'' : StorageState V A n,
      IsDecomp2LiteralFeasible H x' x'' ∧ decomp2Objective G P x'' ≤ fullObjective G P x := by
  obtain ⟨x'', hfeas2, htr⟩ := exists_decomp2Literal_of_fullFeasible H hP hx hx' hpos' hDis
  have hd1 := isDecomp1Feasible_transferToDecomp1 H x hP hx hpos hTempLe hRetLeSup hPressRise
  have hd1_pos := hasPositiveConnectorFlow_transferToDecomp1 H x hpos
  exact ⟨x'', hfeas2, decomp2Objective_le_of_transfer H (hopt1 _ hd1 hd1_pos) htr⟩

/-- Second-stage objective domination for the bound-complete `(D'')` model: under the first- and
second-stage transfer conditions, there exists `x''` feasible for
`IsDecomp2BoundedFeasible H x' x''` with `decomp2Objective G P x'' ≤ fullObjective G P x`. -/
theorem exists_decomp2Bounded_obj_le [Fintype A] [DecidableEq V]
    {x x' : StorageState V A n}
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x) (hpos : HasPositiveConnectorFlow H x)
    (hx' : IsDecomp1Feasible G P x') (hpos' : HasPositiveConnectorFlow H x')
    (hopt1 : ∀ y, IsDecomp1Feasible G P y → HasPositiveConnectorFlow H y →
      decomp1Objective G P x' ≤ decomp1Objective G P y)
    (hTempLe : ∀ a t, G.kind a = .storage → x.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hRetLeSup : ∀ a t, G.kind a = .storage →
      x.endTemp (H.retArc a) t ≤ x.nodeTemp (G.tgt a) t)
    (hPressRise : ∀ a t, G.kind a = .storage →
      x.pressure (G.src a) t ≤ x.pressure (G.tgt a) t)
    (hDis : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 →
      x'.heatPower (H.hArc a) t ≤ x.storagePower a t)
    (hChg : ∀ a t, G.kind a = .storage → 0 < x.storagePower a t →
      x.storagePower a t ≤
        P.heatCap * P.maxFlow a t * (x'.nodeTemp (G.tgt a) t - P.ambientTemp) ∧
      x'.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hPress' : ∀ a t, G.kind a = .storage → x'.pressure (G.src a) t ≤ x'.pressure (G.tgt a) t) :
    ∃ x'' : StorageState V A n,
      IsDecomp2BoundedFeasible H x' x'' ∧ decomp2Objective G P x'' ≤ fullObjective G P x := by
  obtain ⟨x'', hfeas2, htr⟩ :=
    exists_decomp2Bounded_of_fullFeasible H hP hx hx' hpos' hDis hChg hPress'
  have hd1 := isDecomp1Feasible_transferToDecomp1 H x hP hx hpos hTempLe hRetLeSup hPressRise
  have hd1_pos := hasPositiveConnectorFlow_transferToDecomp1 H x hpos
  exact ⟨x'', hfeas2, decomp2Objective_le_of_transfer H (hopt1 _ hd1 hd1_pos) htr⟩

/-- Decomposition optimality in the valid-transfer regime: if `x'` is optimal for `(D')` and `x''`
is optimal for the bound-complete `(D'')` with input `x'`, then `mergeSolution H x' x''` is a
feasible solution of the full model with objective at most `fullObjective G P x` for every full
feasible state `x` satisfying the first- and second-stage transfer bounds. -/
theorem isOptimal_mergeSolution [Fintype A] [DecidableEq V]
    {x x' x'' : StorageState V A n}
    (hP : P.IsPhysical) (hx : IsFullFeasible G P x) (hpos : HasPositiveConnectorFlow H x)
    (hx' : IsDecomp1Feasible G P x') (hpos' : HasPositiveConnectorFlow H x')
    (hopt1 : ∀ y, IsDecomp1Feasible G P y → HasPositiveConnectorFlow H y →
      decomp1Objective G P x' ≤ decomp1Objective G P y)
    (hx'' : IsDecomp2BoundedFeasible H x' x'')
    (hopt2 : ∀ z, IsDecomp2BoundedFeasible H x' z →
      decomp2Objective G P x'' ≤ decomp2Objective G P z)
    (hTempLe : ∀ a t, G.kind a = .storage → x.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hRetLeSup : ∀ a t, G.kind a = .storage →
      x.endTemp (H.retArc a) t ≤ x.nodeTemp (G.tgt a) t)
    (hPressRise : ∀ a t, G.kind a = .storage →
      x.pressure (G.src a) t ≤ x.pressure (G.tgt a) t)
    (hDis : ∀ a t, G.kind a = .storage → x.storagePower a t < 0 →
      x'.heatPower (H.hArc a) t ≤ x.storagePower a t)
    (hChg : ∀ a t, G.kind a = .storage → 0 < x.storagePower a t →
      x.storagePower a t ≤
        P.heatCap * P.maxFlow a t * (x'.nodeTemp (G.tgt a) t - P.ambientTemp) ∧
      x'.nodeTemp (G.tgt a) t ≤ P.maxTemp (H.hArc a))
    (hPress' : ∀ a t, G.kind a = .storage → x'.pressure (G.src a) t ≤ x'.pressure (G.tgt a) t) :
    IsFullFeasible G P (mergeSolution H x' x'') ∧
    fullObjective G P (mergeSolution H x' x'') ≤ fullObjective G P x := by
  refine ⟨isFullFeasible_mergeSolution H x' x'' hx' hpos' hx'', ?_⟩
  rw [fullObjective_mergeSolution H x' x'']
  obtain ⟨z, hz, hz_le⟩ := exists_decomp2Bounded_obj_le H hP hx hpos hx' hpos' hopt1
    hTempLe hRetLeSup hPressRise hDis hChg hPress'
  exact le_trans (hopt2 z hz) hz_le

end TransferD2

end StorageAssumption

end Papers.arxiv_2608_18046.DistrictHeating.Storage

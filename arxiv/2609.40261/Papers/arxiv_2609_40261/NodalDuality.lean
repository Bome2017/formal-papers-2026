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

public import Papers.arxiv_2609_40261.NodalFunctions

/-!
# Nodal Correspondence (Proposition 3) and Commuting Collection Duality

This module proves Proposition 3 establishing the bijection between commuting collections and nodal
arrays satisfying Rules 1)--3), constructs the dual nodal array $\mathbf{\Phi}^*$ via diagonal
corner reflection and $\mathrm{PSL}(2, \mathbb{R})$ transposition and the dual commuting collection
$\mathbf{F}^*$, and proves the involutivity $\mathcal{I}^2 = \mathrm{Id}$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_40261.isNodalArray_nodalArray`,
  `Papers.arxiv_2609_40261.IsNodalArray.eq_nodalArray`,
  `Papers.arxiv_2609_40261.existsUnique_isNodalArray`,
  `Papers.arxiv_2609_40261.IsNodalArray.isCommutingCollection`,
  `Papers.arxiv_2609_40261.commutingCollectionEquivNodalArray`
* `Papers.arxiv_2609_40261.dualNodalArray`, `Papers.arxiv_2609_40261.IsNodalArray.dual`,
  `Papers.arxiv_2609_40261.dualCommutingCollection`,
  `Papers.arxiv_2609_40261.isCommutingCollection_dualCommutingCollection`,
  `Papers.arxiv_2609_40261.dualCommutingCollection_dualCommutingCollection`,
  `Papers.arxiv_2609_40261.commutingCollectionDualEquiv`,
  `Papers.arxiv_2609_40261.isCommutingCollection_dual_fin4WitnessCollection`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 4.2
  (`\label{subsect:Phi}`, lines 793--829, Proposition 3 `\label{prop:Phi&F}`) and Subsection 4.3
  (`\label{subsect:dual_surface}`, lines 830--903).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

section NodalArrayConstruction
variable {𝒜 : Type*} [Fintype 𝒜]

section Proposition3
variable {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F : 𝒜 → PSL(2, ℝ)}
  {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}

private lemma nodalArray_rule1_c1 (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) {ω : 𝒜} (hω : ω ∈ stat)
    (hpos : 0 < ν ω) :
    nodalArray σ stat ν F ω .c1 = ProjectiveSpecialLinearGroup.scaleDiag (ν ω) hpos := by
  let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b)
  have hstat_eq : dualCycleStationary hspec z = ω := dualCycleStationary_mk_of_mem hspec hω
  have heval := nodalArray_cycleTopArc_c1_of_le hspec hν F z (dualCycleStationaryIdx_lt hspec z)
    le_rfl
  rw [(cycleTopArc_getElem_dualCycleStationaryIdx hspec z).trans hstat_eq, Nat.sub_self,
    List.take_zero, chainComp_nil, one_mul] at heval
  rw [heval]; revert hpos; rw [← hstat_eq]; intro _; rfl

private lemma nodalArray_rule1_adj (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) {ω : 𝒜} (hω : ω ∈ stat) :
    nodalArray σ stat ν F (adjCorner σ (ω, .c1)).1 (adjCorner σ (ω, .c1)).2 = 1 := by
  let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (ω, .b)
  have hzc := hspec.isTwoArcIRScheme_dual z
  have hk := dualCycleStationaryIdx_lt hspec z
  have hω_get := (cycleTopArc_getElem_dualCycleStationaryIdx hspec z).trans
    (dualCycleStationary_mk_of_mem hspec hω)
  rcases hk_eq : dualCycleStationaryIdx hspec z with _ | i
  · have h0_eq : (cycleTopArc (dualIRScheme σ) z)[0]'
        (List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)) = ω := by
      rw [← hω_get]; congr 1; exact hk_eq.symm
    have hadj := adjCorner_dualCycle_zero hzc; rw [h0_eq] at hadj
    rw [hadj, nodalArray_cycleBotArc_c2 hspec hν F z
      (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)),
      hk_eq, List.take_zero, List.take_zero, chainComp_nil, inv_one, mul_one]
  · have hi_lt : i + 1 < (cycleTopArc (dualIRScheme σ) z).length := hk_eq ▸ hk
    have hi1_eq : (cycleTopArc (dualIRScheme σ) z)[i + 1]'hi_lt = ω := by
      rw [← hω_get]; congr 1; exact hk_eq.symm
    have hadj := adjCorner_dualCycle_top_step hzc hi_lt; rw [hi1_eq] at hadj
    rw [hadj, nodalArray_cycleTopArc_c4_of_lt hspec hν F z (Nat.lt_of_succ_lt hi_lt) (by omega),
      ← hk_eq, List.drop_eq_nil_of_le (List.length_take_le _ _), chainComp_nil, inv_one]

private lemma nodalArray_rule2_c1 (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) {α : 𝒜} (hα : α ∉ stat) :
    nodalArray σ stat ν F (adjCorner σ (α, .c1)).1 (adjCorner σ (α, .c1)).2 =
      nodalArray σ stat ν F α .c1 := by
  let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (α, .b)
  have hzc := hspec.isTwoArcIRScheme_dual z
  obtain ⟨j, hj, hjα⟩ := List.mem_iff_getElem.mp ((mem_cycleTopArc_iff hzc).mpr rfl)
  rw [← hjα]
  have hjk_ne : j ≠ dualCycleStationaryIdx hspec z := fun heq ↦
    hα (hjα ▸ (cycleTopArc_dual_getElem_mem_stat_iff hspec z hj).mpr heq)
  rcases j with _ | i
  · have hk_pos : 0 < dualCycleStationaryIdx hspec z := Nat.pos_of_ne_zero hjk_ne.symm
    rw [adjCorner_dualCycle_zero hzc, nodalArray_cycleBotArc_c2 hspec hν F z
        (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)),
      nodalArray_cycleTopArc_c1_of_lt hspec hν F z hj hk_pos,
      List.take_zero, chainComp_nil, one_mul, List.drop_zero]
  · rw [adjCorner_dualCycle_top_step hzc hj]
    rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
    · rw [nodalArray_cycleTopArc_c4_of_lt hspec hν F z (Nat.lt_of_succ_lt hj)
          (Nat.lt_of_succ_lt hlt), nodalArray_cycleTopArc_c1_of_lt hspec hν F z hj hlt]
    · have hle : dualCycleStationaryIdx hspec z ≤ i := Nat.le_of_lt_succ hgt
      rw [nodalArray_cycleTopArc_c4_of_le hspec hν F z (Nat.lt_of_succ_lt hj) hle,
        nodalArray_cycleTopArc_c1_of_le hspec hν F z hj hgt.le, Nat.succ_sub hle]

private lemma nodalArray_rule3 (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) (α : 𝒜) :
    nodalArray σ stat ν F α .c4 = F α * nodalArray σ stat ν F α .c1 ∧
      nodalArray σ stat ν F α .c3 = F α * nodalArray σ stat ν F α .c2 := by
  refine ⟨?_, ?_⟩
  · let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (α, .b)
    obtain ⟨j, hj, hjα⟩ :=
      List.mem_iff_getElem.mp ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mpr rfl)
    rw [← hjα]
    rcases lt_or_ge j (dualCycleStationaryIdx hspec z) with hlt | hge
    · rw [nodalArray_cycleTopArc_c4_of_lt hspec hν F z hj hlt,
        nodalArray_cycleTopArc_c1_of_lt hspec hν F z hj hlt,
        chainComp_take_drop_inv_step F _ (dualCycleStationaryIdx_lt hspec z) hlt]
    · have hkjd : dualCycleStationaryIdx hspec z + (j - dualCycleStationaryIdx hspec z) <
          (cycleTopArc (dualIRScheme σ) z).length := by omega
      have hget : (cycleTopArc (dualIRScheme σ) z)[dualCycleStationaryIdx hspec z +
          (j - dualCycleStationaryIdx hspec z)]'hkjd = (cycleTopArc (dualIRScheme σ) z)[j]'hj := by
        congr 1; exact Nat.add_sub_of_le hge
      rw [nodalArray_cycleTopArc_c4_of_le hspec hν F z hj hge,
        nodalArray_cycleTopArc_c1_of_le hspec hν F z hj hge,
        chainComp_drop_take_succ F _ hkjd, hget, mul_assoc]
  · let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (α, .e)
    obtain ⟨m, hm, hmα⟩ :=
      List.mem_iff_getElem.mp ((mem_cycleBotArc_iff (hspec.isTwoArcIRScheme_dual z)).mpr rfl)
    rw [← hmα, nodalArray_cycleBotArc_c3 hspec hν F z hm,
      nodalArray_cycleBotArc_c2 hspec hν F z hm, chainComp_take_succ F _ hm, mul_assoc]

private lemma dualCycle_top_closure_iff (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    nodalArray σ stat ν F
      ((cycleTopArc (dualIRScheme σ) z)[(cycleTopArc (dualIRScheme σ) z).length - 1]'
        (Nat.sub_lt (List.length_pos_of_ne_nil
          (cycleTopArc_ne_nil (hspec.isTwoArcIRScheme_dual z))) Nat.one_pos)) .c4 =
    nodalArray σ stat ν F
      ((cycleBotArc (dualIRScheme σ) z)[(cycleBotArc (dualIRScheme σ) z).length - 1]'
        (Nat.sub_lt (List.length_pos_of_ne_nil
          (cycleBotArc_ne_nil (hspec.isTwoArcIRScheme_dual z))) Nat.one_pos)) .c3 ↔
      chainComp (adjustedFunc stat ν F) (cycleTopArc (dualIRScheme σ) z) =
        chainComp F (cycleBotArc (dualIRScheme σ) z) := by
  have hzc := hspec.isTwoArcIRScheme_dual z
  let as := cycleTopArc (dualIRScheme σ) z
  let bs := cycleBotArc (dualIRScheme σ) z
  let k := dualCycleStationaryIdx hspec z
  have hk : k < as.length := dualCycleStationaryIdx_lt hspec z
  have has_pos : 0 < as.length := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)
  have hbs_pos : 0 < bs.length := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)
  rw [nodalArray_cycleTopArc_c4_of_le hspec hν F z (Nat.sub_lt has_pos Nat.one_pos)
      (Nat.le_sub_one_of_lt hk),
    nodalArray_cycleBotArc_c3 hspec hν F z (Nat.sub_lt hbs_pos Nat.one_pos),
    chainComp_adjustedFunc_cycleTopArc_dual hspec hν F z]
  have htake_as : (as.drop k).take (as.length - 1 - k + 1) = as.drop k := by
    rw [show as.length - 1 - k + 1 = (as.drop k).length by rw [List.length_drop]; omega,
      List.take_length]
  have htake_bs : bs.take (bs.length - 1 + 1) = bs := by
    rw [Nat.sub_add_cancel hbs_pos, List.take_length]
  have hdrop_k : as.drop k = dualCycleStationary hspec z :: as.drop (k + 1) := by
    rw [← cycleTopArc_getElem_dualCycleStationaryIdx hspec z]
    exact (List.cons_getElem_drop_succ (l := as) (n := k) (h := hk)).symm
  change chainComp F ((as.drop k).take (as.length - 1 - k + 1)) * _ =
      chainComp F (bs.take (bs.length - 1 + 1)) * (chainComp F (as.take k))⁻¹ ↔ _
  rw [htake_as, htake_bs, hdrop_k, chainComp_cons, mul_assoc, eq_mul_inv_iff_mul_eq]

private lemma nodalArray_rule2_c3 (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) (β : 𝒜) :
    nodalArray σ stat ν F (adjCorner σ (β, .c3)).1 (adjCorner σ (β, .c3)).2 =
      nodalArray σ stat ν F β .c3 := by
  have hν := hcomm.positiveBreakSizes
  let z := Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (β, .e)
  have hzc := hspec.isTwoArcIRScheme_dual z
  let bs := cycleBotArc (dualIRScheme σ) z
  obtain ⟨m, hm, hmβ⟩ := List.mem_iff_getElem.mp ((mem_cycleBotArc_iff hzc).mpr rfl)
  rw [← hmβ]
  by_cases hm1 : m + 1 < bs.length
  · rw [adjCorner_dualCycle_bot_step hzc hm1, nodalArray_cycleBotArc_c2 hspec hν F z hm1,
      nodalArray_cycleBotArc_c3 hspec hν F z hm]
  · have hm' : m < bs.length := hm
    have hm_last : m = bs.length - 1 := by omega
    have hbs_pos : 0 < bs.length := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)
    have hget : bs[m] = bs[bs.length - 1]'(Nat.sub_lt hbs_pos Nat.one_pos) := by congr 1
    have hm_eq : (bs[m], RectCorner.c3) =
        (bs[bs.length - 1]'(Nat.sub_lt hbs_pos Nat.one_pos), RectCorner.c3) := by congr 1
    rw [hm_eq, adjCorner_dualCycle_last hzc, hget]
    exact (dualCycle_top_closure_iff hspec hν F z).mpr (hcomm.commutation_eq z)

/-- **Existence half of Proposition 3:** for any rotational scheme of special type `σ` and commuting
collection `F` with break sizes `ν`, `nodalArray σ stat ν F` satisfies Nodal Rules 1)--3). -/
theorem isNodalArray_nodalArray (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) :
    IsNodalArray σ stat ν F (nodalArray σ stat ν F) := by
  have hν := hcomm.positiveBreakSizes
  refine ⟨hν, fun _ hω hpos ↦ nodalArray_rule1_c1 hspec hν F hω hpos,
    fun _ hω ↦ nodalArray_rule1_adj hspec hν F hω, fun k₀ hk₀ ↦ ?_, nodalArray_rule3 hspec hν F⟩
  rcases k₀ with ⟨α, p⟩; cases p
  · exact nodalArray_rule2_c1 hspec hν F (fun hα ↦ hk₀ ((isStationaryNode_c1 σ stat α).mpr hα))
  · have hk₁ : ¬ IsStationaryNode σ stat (adjCorner σ (α, .c2)) :=
      fun h ↦ hk₀ ((isStationaryNode_adjCorner_iff σ stat (α, .c2)).mp h)
    rcases hσ : σ (α, .b) with ⟨γ, s⟩; cases s
    · exact symm_rule2_of_adj (adjCorner_c2_of_apply_eq_b hσ) (nodalArray_rule2_c1 hspec hν F
        fun hγ ↦ hk₁ (adjCorner_c2_of_apply_eq_b hσ ▸ (isStationaryNode_c1 σ stat γ).mpr hγ))
    · exact symm_rule2_of_adj (adjCorner_c2_of_apply_eq_e hσ) (nodalArray_rule2_c3 hspec hcomm γ)
  · exact nodalArray_rule2_c3 hspec hcomm α
  · have hk₁ : ¬ IsStationaryNode σ stat (adjCorner σ (α, .c4)) :=
      fun h ↦ hk₀ ((isStationaryNode_adjCorner_iff σ stat (α, .c4)).mp h)
    rcases hσ : σ (α, .e) with ⟨γ, s⟩; cases s
    · exact symm_rule2_of_adj (adjCorner_c4_of_apply_eq_b hσ) (nodalArray_rule2_c1 hspec hν F
        fun hγ ↦ hk₁ (adjCorner_c4_of_apply_eq_b hσ ▸ (isStationaryNode_c1 σ stat γ).mpr hγ))
    · exact symm_rule2_of_adj (adjCorner_c4_of_apply_eq_e hσ) (nodalArray_rule2_c3 hspec hcomm γ)

private lemma eq_nodalArray_topArc (hspec : IsSpecialRotationalScheme σ stat)
    (hΦ : IsNodalArray σ stat ν F Φ)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {j : ℕ}
    (hj : j < (cycleTopArc (dualIRScheme σ) z).length) :
    Φ ((cycleTopArc (dualIRScheme σ) z)[j]) .c1 =
      nodalArray σ stat ν F ((cycleTopArc (dualIRScheme σ) z)[j]) .c1 ∧
    Φ ((cycleTopArc (dualIRScheme σ) z)[j]) .c4 =
      nodalArray σ stat ν F ((cycleTopArc (dualIRScheme σ) z)[j]) .c4 := by
  have hν := hΦ.positiveBreakSizes
  have hzc := hspec.isTwoArcIRScheme_dual z
  let as := cycleTopArc (dualIRScheme σ) z
  let k := dualCycleStationaryIdx hspec z
  have hk : k < as.length := dualCycleStationaryIdx_lt hspec z
  have hc4_of_c1 {α : 𝒜} (h : Φ α .c1 = nodalArray σ stat ν F α .c1) :
      Φ α .c4 = nodalArray σ stat ν F α .c4 := by
    rw [hΦ.rule3_c4, (nodalArray_rule3 hspec hν F α).1, h]
  have hc1_of_c4 {α : 𝒜} (h : Φ α .c4 = nodalArray σ stat ν F α .c4) :
      Φ α .c1 = nodalArray σ stat ν F α .c1 :=
    mul_left_cancel (a := F α) (by rw [← hΦ.rule3_c4, ← (nodalArray_rule3 hspec hν F α).1, h])
  have hge_ind : ∀ d (hd : k + d < as.length),
      Φ as[k + d] .c1 = nodalArray σ stat ν F as[k + d] .c1 ∧
      Φ as[k + d] .c4 = nodalArray σ stat ν F as[k + d] .c4 := fun d ↦ by
    induction d with
    | zero =>
      intro _
      have hω : as[k] ∈ stat :=
        (cycleTopArc_getElem_dualCycleStationaryIdx hspec z).symm ▸ dualCycleStationary_mem hspec z
      have hc1 := (hΦ.rule1_c1 hω).trans (nodalArray_rule1_c1 hspec hν F hω _).symm
      exact ⟨hc1, hc4_of_c1 hc1⟩
    | succ d ih =>
      intro hd
      have hd1 : k + d + 1 < as.length := hd
      have hnot : as[k + d + 1] ∉ stat := fun hm ↦ by
        have := (cycleTopArc_dual_getElem_mem_stat_iff hspec z hd1).mp hm; omega
      have h2 := (hΦ.rule2 (k := (as[k + d + 1], .c1))
        (fun hs ↦ hnot ((isStationaryNode_c1 σ stat _).mp hs))).symm
      have h2' := (nodalArray_rule2_c1 hspec hν F hnot).symm
      rw [adjCorner_dualCycle_top_step hzc hd1] at h2 h2'
      have hc1 : Φ as[k + d + 1] .c1 = nodalArray σ stat ν F as[k + d + 1] .c1 :=
        (dsimp% h2).trans ((ih (Nat.lt_of_succ_lt hd1)).2.trans (dsimp% h2').symm)
      exact ⟨hc1, hc4_of_c1 hc1⟩
  have hlt_ind : ∀ d (hd : d < k),
      let i := k - 1 - d
      have hi : i < as.length := lt_trans (by omega) hk
      Φ as[i] .c1 = nodalArray σ stat ν F as[i] .c1 ∧
      Φ as[i] .c4 = nodalArray σ stat ν F as[i] .c4 := fun d ↦ by
    induction d with
    | zero =>
      intro hd; dsimp only
      have hω : as[k] ∈ stat :=
        (cycleTopArc_getElem_dualCycleStationaryIdx hspec z).symm ▸ dualCycleStationary_mem hspec z
      have hk1 : (k - 1) + 1 < as.length := by omega
      have hadj : adjCorner σ (as[k], .c1) = (as[k - 1]'(lt_trans (by omega) hk), .c4) := by
        have hstep := adjCorner_dualCycle_top_step hzc (i := k - 1) hk1
        have heq : (as[(k - 1) + 1]'hk1, RectCorner.c1) = (as[k]'hk, RectCorner.c1) := by
          congr 1; congr 1; omega
        rwa [heq] at hstep
      have h1 := hΦ.rule1_adj hω; have h1' := nodalArray_rule1_adj hspec hν F hω
      rw [hadj] at h1 h1'
      have hc4 : Φ as[k - 1] .c4 = nodalArray σ stat ν F as[k - 1] .c4 :=
        (dsimp% h1).trans (dsimp% h1').symm
      exact ⟨hc1_of_c4 hc4, hc4⟩
    | succ d ih =>
      intro hd; dsimp only
      let i := k - 1 - (d + 1)
      have hi1_lt_k : i + 1 < k := by change k - 1 - (d + 1) + 1 < k; omega
      have hi1_len : i + 1 < as.length := lt_trans hi1_lt_k hk
      have hnot : as[i + 1] ∉ stat := fun hm ↦
        hi1_lt_k.ne ((cycleTopArc_dual_getElem_mem_stat_iff hspec z hi1_len).mp hm)
      have h2 := hΦ.rule2 (k := (as[i + 1], .c1))
        fun hs ↦ hnot ((isStationaryNode_c1 σ stat _).mp hs)
      have h2' := nodalArray_rule2_c1 hspec hν F hnot
      rw [adjCorner_dualCycle_top_step hzc hi1_len] at h2 h2'
      have hget : as[i + 1]'hi1_len = as[k - 1 - d]'(lt_trans (by omega) hk) := by
        congr 1; change k - 1 - (d + 1) + 1 = k - 1 - d; omega
      have hc4 : Φ (as[i]'(lt_trans (by omega) hk)) .c4 =
          nodalArray σ stat ν F (as[i]'(lt_trans (by omega) hk)) .c4 := by
        rw [dsimp% h2, dsimp% h2', hget, (ih (Nat.lt_of_succ_lt hd)).1]
      exact ⟨hc1_of_c4 hc4, hc4⟩
  rcases lt_or_ge j k with hlt | hge
  · have h := hlt_ind (k - 1 - j) (by omega); dsimp only at h
    have hidx : k - 1 - (k - 1 - j) = j := by omega
    simpa [hidx] using h
  · simpa [Nat.add_sub_of_le hge] using hge_ind (j - k) ((Nat.add_sub_of_le hge).symm ▸ hj)

private lemma eq_nodalArray_botArc (hspec : IsSpecialRotationalScheme σ stat)
    (hΦ : IsNodalArray σ stat ν F Φ)
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) :
    ∀ m (hm : m < (cycleBotArc (dualIRScheme σ) z).length),
      Φ ((cycleBotArc (dualIRScheme σ) z)[m]) .c2 =
        nodalArray σ stat ν F ((cycleBotArc (dualIRScheme σ) z)[m]) .c2 ∧
      Φ ((cycleBotArc (dualIRScheme σ) z)[m]) .c3 =
        nodalArray σ stat ν F ((cycleBotArc (dualIRScheme σ) z)[m]) .c3 := by
  have hν := hΦ.positiveBreakSizes
  have hzc := hspec.isTwoArcIRScheme_dual z
  let as := cycleTopArc (dualIRScheme σ) z
  let bs := cycleBotArc (dualIRScheme σ) z
  have hc3_of_c2 {β : 𝒜} (h : Φ β .c2 = nodalArray σ stat ν F β .c2) :
      Φ β .c3 = nodalArray σ stat ν F β .c3 := by
    rw [hΦ.rule3_c3, (nodalArray_rule3 hspec hν F β).2, h]
  intro m; induction m with
  | zero =>
    intro hm
    have has_pos : 0 < as.length := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)
    have hc2 : Φ bs[0] .c2 = nodalArray σ stat ν F bs[0] .c2 := by
      rcases Nat.eq_zero_or_pos (dualCycleStationaryIdx hspec z) with hk0 | hk_pos
      · have hω : as[0] ∈ stat := by
          have hget : as[0] =
              as[dualCycleStationaryIdx hspec z]'(dualCycleStationaryIdx_lt hspec z) := by
            congr 1; exact hk0.symm
          rw [hget, cycleTopArc_getElem_dualCycleStationaryIdx hspec z]
          exact dualCycleStationary_mem hspec z
        have h1 := hΦ.rule1_adj hω; have h1' := nodalArray_rule1_adj hspec hν F hω
        rw [adjCorner_dualCycle_zero hzc] at h1 h1'
        exact (dsimp% h1).trans (dsimp% h1').symm
      · have hnot : as[0] ∉ stat := fun h0 ↦
          hk_pos.ne ((cycleTopArc_dual_getElem_mem_stat_iff hspec z has_pos).mp h0)
        have h2 := hΦ.rule2 (k := (as[0], .c1))
          fun hs ↦ hnot ((isStationaryNode_c1 σ stat _).mp hs)
        have h2' := nodalArray_rule2_c1 hspec hν F hnot
        rw [adjCorner_dualCycle_zero hzc] at h2 h2'
        rw [dsimp% h2, dsimp% h2', (eq_nodalArray_topArc hspec hΦ z has_pos).1]
    exact ⟨hc2, hc3_of_c2 hc2⟩
  | succ m ih =>
    intro hm
    have hm_prev : m < bs.length := Nat.lt_of_succ_lt hm
    have h2 := hΦ.rule2 (not_isStationaryNode_c3 σ stat bs[m])
    rw [adjCorner_dualCycle_bot_step hzc hm] at h2
    have hc2 : Φ bs[m + 1] .c2 = nodalArray σ stat ν F bs[m + 1] .c2 := by
      rw [dsimp% h2, (ih hm_prev).2, nodalArray_cycleBotArc_c3 hspec hν F z hm_prev,
        nodalArray_cycleBotArc_c2 hspec hν F z hm]
    exact ⟨hc2, hc3_of_c2 hc2⟩

/-- **Uniqueness half of Proposition 3:** on a rotational scheme of special type `σ`, any array `Φ`
satisfying `IsNodalArray σ stat ν F Φ` coincides with `nodalArray σ stat ν F`. -/
theorem IsNodalArray.eq_nodalArray (hspec : IsSpecialRotationalScheme σ stat)
    (hΦ : IsNodalArray σ stat ν F Φ) : Φ = nodalArray σ stat ν F := by
  funext α p; cases p
  · obtain ⟨j, hj, hjα⟩ := List.mem_iff_getElem.mp
      ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual ⟦(α, .b)⟧)).mpr rfl)
    rw [← hjα]; exact (eq_nodalArray_topArc hspec hΦ ⟦(α, .b)⟧ hj).1
  · obtain ⟨m, hm, hmα⟩ := List.mem_iff_getElem.mp
      ((mem_cycleBotArc_iff (hspec.isTwoArcIRScheme_dual ⟦(α, .e)⟧)).mpr rfl)
    rw [← hmα]; exact (eq_nodalArray_botArc hspec hΦ ⟦(α, .e)⟧ m hm).1
  · obtain ⟨m, hm, hmα⟩ := List.mem_iff_getElem.mp
      ((mem_cycleBotArc_iff (hspec.isTwoArcIRScheme_dual ⟦(α, .e)⟧)).mpr rfl)
    rw [← hmα]; exact (eq_nodalArray_botArc hspec hΦ ⟦(α, .e)⟧ m hm).2
  · obtain ⟨j, hj, hjα⟩ := List.mem_iff_getElem.mp
      ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual ⟦(α, .b)⟧)).mpr rfl)
    rw [← hjα]; exact (eq_nodalArray_topArc hspec hΦ ⟦(α, .b)⟧ hj).2

/-- **Existence and uniqueness of the nodal array:** every commuting collection `F` on a rotational
scheme of special type `σ` admits a unique array `Φ` satisfying Nodal Rules 1)--3). -/
theorem existsUnique_isNodalArray (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) :
    ∃! Φ : 𝒜 → RectCorner → PSL(2, ℝ), IsNodalArray σ stat ν F Φ :=
  ⟨nodalArray σ stat ν F, isNodalArray_nodalArray hspec hcomm, fun _ hΦ ↦ hΦ.eq_nodalArray hspec⟩

/-- **Converse of Proposition 3:** if `Φ` and `F` satisfy `IsNodalArray σ stat ν F Φ` on a
rotational scheme of special type `σ`, then `F` is a commuting collection for `(σ, stat, ν)`. -/
theorem IsNodalArray.isCommutingCollection (hspec : IsSpecialRotationalScheme σ stat)
    (hΦ : IsNodalArray σ stat ν F Φ) : IsCommutingCollection σ stat ν F := by
  refine ⟨hΦ.positiveBreakSizes, fun z ↦
    (dualCycle_top_closure_iff hspec hΦ.positiveBreakSizes F z).mp ?_⟩
  have hzc := hspec.isTwoArcIRScheme_dual z
  have htop := hΦ.rule2 (not_isStationaryNode_c3 σ stat
    ((cycleBotArc (dualIRScheme σ) z)[(cycleBotArc (dualIRScheme σ) z).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)) Nat.one_pos)))
  rw [adjCorner_dualCycle_last hzc, hΦ.eq_nodalArray hspec] at htop; exact htop

/-- Bijective equivalence between commuting collections `F` for `(σ, stat, ν)` and arrays of nodal
functions `Φ` satisfying Nodal Rules 1)--3). -/
@[expose] noncomputable def commutingCollectionEquivNodalArray
    (hspec : IsSpecialRotationalScheme σ stat) (ν : 𝒜 → ℝ) :
    { F : 𝒜 → PSL(2, ℝ) // IsCommutingCollection σ stat ν F } ≃
      { Φ : 𝒜 → RectCorner → PSL(2, ℝ) // ∃ F, IsNodalArray σ stat ν F Φ } where
  toFun F := ⟨nodalArray σ stat ν F.1, F.1, isNodalArray_nodalArray hspec F.2⟩
  invFun Φ :=
    ⟨collectionOfNodalArray Φ.1, by
      obtain ⟨F, hΦ⟩ := Φ.2; rw [hΦ.collectionOfNodalArray_eq]
      exact hΦ.isCommutingCollection hspec⟩
  left_inv F := Subtype.ext (isNodalArray_nodalArray hspec F.2).collectionOfNodalArray_eq
  right_inv Φ := Subtype.ext <| by
    dsimp only; obtain ⟨F, hΦ⟩ := Φ.2; rw [hΦ.collectionOfNodalArray_eq, ← hΦ.eq_nodalArray hspec]

@[simp] theorem commutingCollectionEquivNodalArray_apply_coe
    (hspec : IsSpecialRotationalScheme σ stat) (ν : 𝒜 → ℝ)
    (F : { F : 𝒜 → PSL(2, ℝ) // IsCommutingCollection σ stat ν F }) :
    (commutingCollectionEquivNodalArray hspec ν F : 𝒜 → RectCorner → PSL(2, ℝ)) =
      nodalArray σ stat ν F.1 := rfl

@[simp] theorem commutingCollectionEquivNodalArray_symm_apply_coe
    (hspec : IsSpecialRotationalScheme σ stat) (ν : 𝒜 → ℝ)
    (Φ : { Φ : 𝒜 → RectCorner → PSL(2, ℝ) // ∃ F, IsNodalArray σ stat ν F Φ }) :
    ((commutingCollectionEquivNodalArray hspec ν).symm Φ : 𝒜 → PSL(2, ℝ)) =
      collectionOfNodalArray Φ.1 := rfl

end Proposition3
end NodalArrayConstruction

/-! ### 3. Dual nodal array, dual commuting collection, and duality involution -/

section Duality
variable {𝒜 : Type*}

/-- Dual nodal array $\mathbf{\Phi}^*$ obtained by reflecting rectangle corners across the identity
line via `RectCorner.dual` (`c1 ↦ c1`, `c2 ↔ c4`, `c3 ↦ c3`) and transposing in `PSL(2, ℝ)`. -/
@[expose] def dualNodalArray (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) (p : RectCorner) :
    PSL(2, ℝ) :=
  (Φ α p.dual).transpose

theorem dualNodalArray_def (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) (p : RectCorner) :
    dualNodalArray Φ α p = (Φ α p.dual).transpose := rfl
@[simp] theorem dualNodalArray_c1 (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) :
    dualNodalArray Φ α .c1 = (Φ α .c1).transpose := rfl
@[simp] theorem dualNodalArray_c2 (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) :
    dualNodalArray Φ α .c2 = (Φ α .c4).transpose := rfl
@[simp] theorem dualNodalArray_c3 (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) :
    dualNodalArray Φ α .c3 = (Φ α .c3).transpose := rfl
@[simp] theorem dualNodalArray_c4 (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) :
    dualNodalArray Φ α .c4 = (Φ α .c2).transpose := rfl

/-- Applying `dualNodalArray` twice returns the original nodal array: $\mathbf{\Phi}^{**} =
\mathbf{\Phi}$. -/
@[simp] theorem dualNodalArray_dualNodalArray (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) :
    dualNodalArray (dualNodalArray Φ) = Φ := by funext α p; simp [dualNodalArray_def]

theorem dualNodalArray_involutive : Function.Involutive (dualNodalArray (𝒜 := 𝒜)) :=
  dualNodalArray_dualNodalArray

theorem collectionOfNodalArray_dualNodalArray_apply (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) :
    collectionOfNodalArray (dualNodalArray Φ) α = ((Φ α .c1)⁻¹ * Φ α .c2).transpose := by
  rw [collectionOfNodalArray_apply, dualNodalArray_c4, dualNodalArray_c1,
    ← ProjectiveSpecialLinearGroup.transpose_inv, ← ProjectiveSpecialLinearGroup.transpose_mul]

theorem IsNodalArray.collectionOfNodalArray_dualNodalArray_eq_c4_c3 {σ : IRScheme 𝒜}
    {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F : 𝒜 → PSL(2, ℝ)} {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}
    (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    collectionOfNodalArray (dualNodalArray Φ) α = ((Φ α .c4)⁻¹ * Φ α .c3).transpose := by
  rw [collectionOfNodalArray_dualNodalArray_apply, hΦ.rule3_c4 α, hΦ.rule3_c3 α,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- **Duality preservation of Nodal Rules 1)--3):** if `Φ` is a nodal array for `(σ, stat, ν, F)`,
then `dualNodalArray Φ` is a nodal array for `(dualIRScheme σ, stat, ν)` and
`collectionOfNodalArray (dualNodalArray Φ)`. -/
theorem IsNodalArray.dual {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F : 𝒜 → PSL(2, ℝ)}
    {Φ : 𝒜 → RectCorner → PSL(2, ℝ)} (hΦ : IsNodalArray σ stat ν F Φ) :
    IsNodalArray (dualIRScheme σ) stat ν (collectionOfNodalArray (dualNodalArray Φ))
      (dualNodalArray Φ) := by
  refine ⟨hΦ.positiveBreakSizes, fun ω hω hpos ↦ ?_, fun ω hω ↦ ?_, fun k hk ↦ ?_,
    fun α ↦ ⟨?_, ?_⟩⟩
  · rw [dualNodalArray_c1, hΦ.2.1 ω hω hpos, ProjectiveSpecialLinearGroup.scaleDiag_transpose]
  · have hadj := adjCorner_dualIRScheme σ ω .c1; rw [RectCorner.dual_c1] at hadj
    rw [hadj, dualNodalArray_def, RectCorner.dual_dual, hΦ.rule1_adj hω,
      ProjectiveSpecialLinearGroup.transpose_one]
  · rcases k with ⟨α, p⟩
    have hk' : ¬ IsStationaryNode σ stat (α, p.dual) :=
      fun h ↦ hk ((isStationaryNode_dualIRScheme σ stat (α, p)).mpr h)
    have hadj := adjCorner_dualIRScheme σ α p.dual; rw [RectCorner.dual_dual] at hadj
    rw [hadj, dualNodalArray_def, dualNodalArray_def, RectCorner.dual_dual, hΦ.rule2 hk']
  · rw [collectionOfNodalArray_apply, inv_mul_cancel_right]
  · rw [hΦ.collectionOfNodalArray_dualNodalArray_eq_c4_c3 α,
      ProjectiveSpecialLinearGroup.transpose_mul, ProjectiveSpecialLinearGroup.transpose_inv,
      ← dualNodalArray_c3, ← dualNodalArray_c2, inv_mul_cancel_right]

section DualCollection
variable [Fintype 𝒜]

/-- Total dual commuting collection `dualCommutingCollection σ stat ν F` ($\mathbf{F}^* =
\mathcal{I}\mathbf{F}$), defined via the dual nodal array of `nodalArray σ stat ν F`. -/
@[expose] noncomputable def dualCommutingCollection (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ)
    (F : 𝒜 → PSL(2, ℝ)) : 𝒜 → PSL(2, ℝ) :=
  collectionOfNodalArray (dualNodalArray (nodalArray σ stat ν F))

theorem dualCommutingCollection_def (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ)
    (F : 𝒜 → PSL(2, ℝ)) :
    dualCommutingCollection σ stat ν F =
      collectionOfNodalArray (dualNodalArray (nodalArray σ stat ν F)) := rfl

section DualCollectionTheorems
variable {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F : 𝒜 → PSL(2, ℝ)}
  {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}

theorem isNodalArray_dualCommutingCollection (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) :
    IsNodalArray (dualIRScheme σ) stat ν (dualCommutingCollection σ stat ν F)
      (dualNodalArray (nodalArray σ stat ν F)) :=
  (isNodalArray_nodalArray hspec hcomm).dual

theorem nodalArray_dualCommutingCollection (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) :
    nodalArray (dualIRScheme σ) stat ν (dualCommutingCollection σ stat ν F) =
      dualNodalArray (nodalArray σ stat ν F) :=
  ((isNodalArray_dualCommutingCollection hspec hcomm).eq_nodalArray hspec.dual).symm

/-- **Dual commuting collection theorem:** if `F` is a commuting collection for `(σ, stat, ν)` on a
rotational scheme of special type, then `dualCommutingCollection σ stat ν F` is a commuting
collection for `(dualIRScheme σ, stat, ν)` with the exact same break sizes `ν`. -/
theorem isCommutingCollection_dualCommutingCollection (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) :
    IsCommutingCollection (dualIRScheme σ) stat ν (dualCommutingCollection σ stat ν F) :=
  (isNodalArray_dualCommutingCollection hspec hcomm).isCommutingCollection hspec.dual

theorem dualCommutingCollection_eq_of_isNodalArray (hspec : IsSpecialRotationalScheme σ stat)
    (hΦ : IsNodalArray σ stat ν F Φ) :
    dualCommutingCollection σ stat ν F = collectionOfNodalArray (dualNodalArray Φ) := by
  rw [dualCommutingCollection_def, ← hΦ.eq_nodalArray hspec]

/-- **Involutivity of commuting collection duality ($\mathcal{I}^2 = \mathrm{Id}$):** applying
`dualCommutingCollection` twice on a rotational scheme of special type recovers `F`. -/
theorem dualCommutingCollection_dualCommutingCollection (hspec : IsSpecialRotationalScheme σ stat)
    (hcomm : IsCommutingCollection σ stat ν F) :
    dualCommutingCollection (dualIRScheme σ) stat ν (dualCommutingCollection σ stat ν F) = F := by
  rw [dualCommutingCollection_def, nodalArray_dualCommutingCollection hspec hcomm,
    dualNodalArray_dualNodalArray, (isNodalArray_nodalArray hspec hcomm).collectionOfNodalArray_eq]

/-- Involutive equivalence between commuting collections for `(σ, stat, ν)` and commuting
collections for `(dualIRScheme σ, stat, ν)`. -/
@[expose] noncomputable def commutingCollectionDualEquiv (hspec : IsSpecialRotationalScheme σ stat)
    (ν : 𝒜 → ℝ) :
    { F : 𝒜 → PSL(2, ℝ) // IsCommutingCollection σ stat ν F } ≃
      { F' : 𝒜 → PSL(2, ℝ) // IsCommutingCollection (dualIRScheme σ) stat ν F' } where
  toFun F :=
    ⟨dualCommutingCollection σ stat ν F.1, isCommutingCollection_dualCommutingCollection hspec F.2⟩
  invFun F' :=
    ⟨dualCommutingCollection (dualIRScheme σ) stat ν F'.1, by
      have h := isCommutingCollection_dualCommutingCollection hspec.dual F'.2
      rwa [dualIRScheme_dualIRScheme] at h⟩
  left_inv F := Subtype.ext (dualCommutingCollection_dualCommutingCollection hspec F.2)
  right_inv F' := Subtype.ext <| by
    dsimp only
    have h := dualCommutingCollection_dualCommutingCollection hspec.dual F'.2
    rwa [dualIRScheme_dualIRScheme] at h

@[simp] theorem commutingCollectionDualEquiv_apply_coe (hspec : IsSpecialRotationalScheme σ stat)
    (ν : 𝒜 → ℝ) (F : { F : 𝒜 → PSL(2, ℝ) // IsCommutingCollection σ stat ν F }) :
    (commutingCollectionDualEquiv hspec ν F : 𝒜 → PSL(2, ℝ)) =
      dualCommutingCollection σ stat ν F.1 := rfl

@[simp] theorem commutingCollectionDualEquiv_symm_apply_coe
    (hspec : IsSpecialRotationalScheme σ stat) (ν : 𝒜 → ℝ)
    (F' : { F' : 𝒜 → PSL(2, ℝ) // IsCommutingCollection (dualIRScheme σ) stat ν F' }) :
    ((commutingCollectionDualEquiv hspec ν).symm F' : 𝒜 → PSL(2, ℝ)) =
      dualCommutingCollection (dualIRScheme σ) stat ν F'.1 := rfl

end DualCollectionTheorems
end DualCollection
end Duality

/-! ### 4. Concrete non-affine $N = 2$ intended-domain instantiation -/

section WitnessInstantiation

/-- Concrete $N = 2$ nodal array and dual commuting collection instantiation on `Fin 4`. -/
theorem isCommutingCollection_dual_fin4WitnessCollection :
    IsNodalArray fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessBreaks fin4WitnessCollection
        (nodalArray fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
          fin4WitnessCollection) ∧
      IsCommutingCollection (dualIRScheme fin4SpecialScheme) ({0, 1} : Set (Fin 4))
        fin4WitnessBreaks
        (dualCommutingCollection fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
          fin4WitnessCollection) ∧
      dualCommutingCollection (dualIRScheme fin4SpecialScheme) ({0, 1} : Set (Fin 4))
        fin4WitnessBreaks
        (dualCommutingCollection fin4SpecialScheme ({0, 1} : Set (Fin 4)) fin4WitnessBreaks
          fin4WitnessCollection) = fin4WitnessCollection :=
  ⟨isNodalArray_nodalArray isSpecialRotationalScheme_fin4SpecialScheme
      isCommutingCollection_fin4WitnessCollection,
    isCommutingCollection_dualCommutingCollection isSpecialRotationalScheme_fin4SpecialScheme
      isCommutingCollection_fin4WitnessCollection,
    dualCommutingCollection_dualCommutingCollection isSpecialRotationalScheme_fin4SpecialScheme
      isCommutingCollection_fin4WitnessCollection⟩

end WitnessInstantiation

end Papers.arxiv_2609_40261

end

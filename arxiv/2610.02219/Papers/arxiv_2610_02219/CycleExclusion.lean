module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Existence of an infinite family
   of substrates satisfying all the postulates of integrated information theory, exclusion
   included, with arbitrarily large integrated information", arXiv:2610.02219 (v1),
   https://arxiv.org/abs/2610.02219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
   -/

public import PaperLib.InformationTheory.Entropy.SystemIntegratedInfo
public import Papers.arxiv_2610_02219.CycleSubstrate
public import Papers.arxiv_2610_02219.DamageModel
public import Papers.arxiv_2610_02219.CyclePartitions

/-!
# Damage-Three Floor (`lem:d3`) and Exclusion (`thm:exclusion`) on the Window-3 Cycle

Formalization of the damage-three cut-count floor (`lem:d3`), the three-arc witness
$\vartheta^*$ establishing $\varphi_s(\mathscr{A}_N, s) \ge 4$ (`four_le_sysPhi_circNet`), the
shielded two-block witness (`lem:shield`) establishing $\varphi_s(S', s) < 4$ on every proper
subsystem (`lem:crude`), and the Exclusion Theorem `thm:exclusion` (`isComplex_circNet_univ`) from
Sections 3, 5, and 7 of A. Mayeux, *Existence of an infinite family of substrates satisfying all
the postulates of integrated information theory, exclusion included, with arbitrarily large
integrated information* (arXiv:2610.02219v1).

Main declarations: `sysCutCount_of_damagedCount_three` (`lem:d3`), `threeArcPartition`,
`damagedCount_threeArcPartition_le_four`, `sysCutCount_threeArcPartition_eq`,
`four_le_sysPhi_circNet`, `shieldPartition`, `damagedCount_shield_le_one`,
`damagedCount_shield_eq_one`, `sysPhi_circNet_sub_lt_four` (`lem:crude`), and
`isComplex_circNet_univ` (`thm:exclusion`).
-/

public section

namespace Papers.arxiv_2610_02219

/-! ### 1. Damage-Three Floor (`lem:d3`) -/

private lemma mod_natCast_eq {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact h

private lemma sum_outputs_add_sum_nonOutputs_card {N : ℕ} [NeZero N] (θ : FullCyclePartition N) :
    (∑ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs, q.card) +
      (∑ p ∈ θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs, p.card) = N := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not θ.part.parts
    (fun p ↦ θ.mode p = .outputs) Finset.card
  rwa [θ.part.sum_card_parts, card_univ_fullCycle] at h

private lemma cutCount_eq_sum_outputs_add_nonOutputs {N : ℕ} [NeZero N] (θ : FullCyclePartition N) :
    θ.cutCount =
      (∑ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs, q.card * (θ.cutSet q).card) +
        (∑ p ∈ θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs, p.card * (θ.cutSet p).card) := by
  classical
  rw [InformationTheory.SystemPartition.cutCount_def]
  exact (Finset.sum_filter_add_sum_filter_not θ.part.parts
    (fun p ↦ θ.mode p = .outputs) (fun p ↦ p.card * (θ.cutSet p).card)).symm

private lemma damagedCount_eq_sum_nonOutputs_add_outputs {N : ℕ} [NeZero N]
    (θ : FullCyclePartition N) : damagedCount N Finset.univ θ =
      (∑ p ∈ θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs, (p ∩ damagedSet N θ).card) +
        (∑ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs, (q ∩ damagedSet N θ).card) := by
  classical
  rw [damagedCount_eq_sum_blocks, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not θ.part.parts
    (fun p ↦ θ.mode p = .outputs) (fun p ↦ (p ∩ damagedSet N θ).card)).symm

private lemma nonOutputs_card_le_sum_damaged {N : ℕ} [NeZero N] (θ : FullCyclePartition N) :
    (θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs).card ≤
      ∑ p ∈ θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs, (p ∩ damagedSet N θ).card := by
  rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun p hp ↦
    one_le_blockDamaged_of_cutSet_eq_sdiff θ (Finset.mem_filter.1 hp).1
      (cutSet_eq_sdiff_of_mode_ne_outputs θ (Finset.mem_filter.1 hp).2)

private lemma card_eq_one_of_ne_outputs_dam_eq_one {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {θ : FullCyclePartition N} {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts)
    (hm : θ.mode p ≠ .outputs) (hd1 : (p ∩ damagedSet N θ).card = 1) : p.card = 1 :=
  card_eq_one_of_blockDamaged_eq_one hN hp (cutSet_eq_sdiff_of_mode_ne_outputs θ hm) hd1

private lemma ne_outputs_dam_pos {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts)
    (hm : θ.mode p ≠ .outputs) : 1 ≤ (p ∩ damagedSet N θ).card :=
  one_le_blockDamaged_of_cutSet_eq_sdiff θ hp (cutSet_eq_sdiff_of_mode_ne_outputs θ hm)

private lemma mem_cutSet_outputs_of_mem {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q s : Finset (Finset.univ : Finset (ZMod N))} {z : (Finset.univ : Finset (ZMod N))}
    (hmq : θ.mode q = .outputs) (hs_part : s ∈ θ.part.parts) (hne : s ≠ q)
    (hzs : z ∈ match θ.mode s with | .outputs => s | .both => s | .inputs => ∅) :
    z ∈ θ.cutSet q :=
  (θ.cutSet_outputs hmq).symm ▸ Finset.mem_biUnion.2 ⟨s, Finset.mem_erase.2 ⟨hne, hs_part⟩, hzs⟩

private lemma mem_cutSet_outputs_iff {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hmq : θ.mode q = .outputs)
    (z : (Finset.univ : Finset (ZMod N))) :
    z ∈ θ.cutSet q ↔ ∃ s ∈ θ.part.parts, s ≠ q ∧ θ.mode s ≠ .inputs ∧ z ∈ s := by
  rw [θ.cutSet_outputs hmq, Finset.mem_biUnion]; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, hzs⟩; obtain ⟨hne, hsp⟩ := Finset.mem_erase.1 hs
    have hmi : θ.mode s ≠ .inputs := fun h ↦ by rw [h] at hzs; exact Finset.notMem_empty _ hzs
    exact ⟨s, hsp, hne, hmi, by cases hms : θ.mode s <;> rw [hms] at hzs <;> simp_all⟩
  · rintro ⟨s, hsp, hne, hmi, hzs⟩
    refine ⟨s, Finset.mem_erase.2 ⟨hne, hsp⟩, ?_⟩; cases hms : θ.mode s <;> simp_all

private lemma outputs_cutSet_nonempty_of_ne {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q₁ q₂ : Finset (Finset.univ : Finset (ZMod N))} (hq₂ : q₂ ∈ θ.part.parts)
    (hm₁ : θ.mode q₁ = .outputs) (hm₂ : θ.mode q₂ = .outputs) (hne : q₁ ≠ q₂) :
    (θ.cutSet q₁).Nonempty := by
  obtain ⟨x₂, hx₂⟩ := θ.part.nonempty_of_mem_parts hq₂
  exact ⟨x₂, mem_cutSet_outputs_of_mem hm₁ hq₂ hne.symm (by rw [hm₂]; exact hx₂)⟩

private lemma exists_outputs_double_start_of_undamaged {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N}
    (hO2 : 2 ≤ (θ.part.parts.filter fun p ↦ θ.mode p = .outputs).card)
    (hallO_undam : ∀ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs,
      (q ∩ damagedSet N θ).card = 0)
    {q : Finset (Finset.univ : Finset (ZMod N))}
    (hq : q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs) :
    ∃ a ∈ q, uUnit (a.1 - 1) ∉ q ∧ uUnit (a.1 - 2) ∉ q := by
  classical
  let O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  change 2 ≤ O_parts.card at hO2; change q ∈ O_parts at hq
  obtain ⟨hq_part, _⟩ := Finset.mem_filter.1 hq; by_contra hno; push Not at hno
  have hstep : ∀ x : (Finset.univ : Finset (ZMod N)), x ∉ q → uUnit (x.1 + 1) ∈ q := by
    intro x hxq; by_contra hno1
    have hex : ∃ k : ℕ, uUnit (x.1 + ((k + 2 : ℕ) : ZMod N)) ∈ q := by
      obtain ⟨j₀, hj₀⟩ := θ.part.nonempty_of_mem_parts hq_part
      refine ⟨(j₀.1 - x.1 - 2).val, ?_⟩
      have : uUnit (x.1 + (((j₀.1 - x.1 - 2).val + 2 : ℕ) : ZMod N)) = j₀ :=
        Subtype.ext (by simp only [uUnit_val]; push_cast; rw [ZMod.natCast_zmod_val]; ring)
      rwa [this]
    let K := Nat.find hex
    have hK_in : uUnit (x.1 + ((K + 2 : ℕ) : ZMod N)) ∈ q := Nat.find_spec hex
    have hK1_not : uUnit (x.1 + ((K + 1 : ℕ) : ZMod N)) ∉ q := by
      rcases eq_or_ne K 0 with hK0 | hK0
      · rw [hK0]; simpa [uUnit_val] using hno1
      · have hmin := Nat.find_min hex (by omega : K - 1 < Nat.find hex)
        rwa [show K - 1 + 2 = K + 1 by omega] at hmin
    have hK0_not : uUnit (x.1 + (K : ZMod N)) ∉ q := by
      rcases eq_or_ne K 0 with hK0 | hK0
      · rw [hK0, show uUnit (x.1 + ((0 : ℕ) : ZMod N)) = x by apply Subtype.ext; simp [uUnit_val]]
        exact hxq
      · rcases eq_or_ne K 1 with hK1 | hK1
        · rw [hK1]; simpa [uUnit_val] using hno1
        · have hmin := Nat.find_min hex (by omega : K - 2 < Nat.find hex)
          rwa [show K - 2 + 2 = K by omega] at hmin
    have hrel1 : uUnit ((uUnit (x.1 + ((K + 2 : ℕ) : ZMod N))).1 - 1) =
        uUnit (x.1 + ((K + 1 : ℕ) : ZMod N)) :=
      Subtype.ext (by simp only [uUnit_val]; push_cast; ring)
    have hrel2 : uUnit ((uUnit (x.1 + ((K + 2 : ℕ) : ZMod N))).1 - 2) =
        uUnit (x.1 + (K : ZMod N)) := Subtype.ext (by simp only [uUnit_val]; push_cast; ring)
    exact hK0_not (hrel2 ▸ hno _ hK_in (by rwa [hrel1]))
  obtain ⟨q', hq'⟩ := Finset.card_pos.1
    (by rw [Finset.card_erase_of_mem hq]; omega : 0 < (O_parts.erase q).card)
  obtain ⟨hq'_ne, hq'_mem⟩ := Finset.mem_erase.1 hq'
  obtain ⟨hq'_part, hmq'⟩ := Finset.mem_filter.1 hq'_mem
  obtain ⟨x, hx_q'⟩ := θ.part.nonempty_of_mem_parts hq'_part
  refine Finset.disjoint_left.1
    (Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (hallO_undam q' hq'_mem)))
    hx_q' (mem_damagedSet_of_succ_mem_cutSet hq'_part hx_q'
      (mem_cutSet_outputs_of_mem hmq' hq_part (Ne.symm hq'_ne)
        (by rw [(Finset.mem_filter.1 hq).2]; exact hstep x fun hxq ↦
          hq'_ne (θ.part.eq_of_mem_parts hq'_part hq_part hx_q' hxq))))

private lemma two_le_card_of_mem_of_ne {α : Type*} {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ S.card := by
  classical
  simpa [Finset.card_pair hab] using
    Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))

private lemma mem_nonOutputs_of_outputs_eq_singleton {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} {q s : Finset (Finset.univ : Finset (ZMod N))}
    (hO : (θ.part.parts.filter fun p ↦ θ.mode p = .outputs) = {q}) (hsp : s ∈ θ.part.parts)
    (hne : s ≠ q) : s ∈ θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs :=
  Finset.mem_filter.2 ⟨hsp, fun hso ↦
    hne (Finset.mem_singleton.1 (hO ▸ Finset.mem_filter.2 ⟨hsp, hso⟩))⟩

private lemma not_damagedCount_three_two_outputs_undamaged {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    {θ : FullCyclePartition N} (hd : damagedCount N Finset.univ θ = 3)
    (hO2 : 2 ≤ (θ.part.parts.filter fun p ↦ θ.mode p = .outputs).card)
    (hO_dam0 : ∑ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs,
      (q ∩ damagedSet N θ).card = 0) : False := by
  classical
  let O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  change 2 ≤ O_parts.card at hO2; change ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0 at hO_dam0
  let O_union := O_parts.biUnion id
  have hallO_undam : ∀ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0 := fun q hq ↦
    Nat.eq_zero_of_le_zero (hO_dam0 ▸
      Finset.single_le_sum (f := fun s ↦ (s ∩ damagedSet N θ).card) (fun _ _ ↦ Nat.zero_le _) hq)
  have hpred : ∀ (a : (Finset.univ : Finset (ZMod N))) (k : ZMod N),
      uUnit ((uUnit (a.1 - k)).1 + k) = a :=
    fun a k ↦ Subtype.ext (by simp only [uUnit_val]; exact sub_add_cancel a.1 k)
  have hnot_other_O : ∀ {q : Finset (Finset.univ : Finset (ZMod N))} {a w : _},
      q ∈ O_parts → a ∈ q → w ∉ q → (uUnit (w.1 + 1) = a ∨ uUnit (w.1 + 2) = a) →
      w ∉ O_union := by
    intro q a w hq ha_q hw_not hw_to hmem
    obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 hq
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.1 hmem
    obtain ⟨hs_part, hms⟩ := Finset.mem_filter.1 hs
    rcases eq_or_ne s q with rfl | hsq
    · exact hw_not hws
    · have hmc := mem_cutSet_outputs_of_mem hms hq_part hsq.symm (by rw [hmq]; exact ha_q)
      have hdam := hw_to.elim
        (fun h1 ↦ mem_damagedSet_of_succ_mem_cutSet hs_part hws (h1.symm ▸ hmc))
        (fun h2 ↦ mem_damagedSet_of_add_two_mem_cutSet hs_part hws (h2.symm ▸ hmc))
      exact Finset.disjoint_left.1
        (Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (hallO_undam s hs))) hws hdam
  have hstart_props : ∀ {q : Finset (Finset.univ : Finset (ZMod N))}, q ∈ O_parts →
      ∃ a ∈ q, uUnit (a.1 - 1) ∉ O_union ∧ uUnit (a.1 - 2) ∉ O_union := by
    intro q hq
    obtain ⟨a, ha_q, ha1, ha2⟩ := exists_outputs_double_start_of_undamaged hO2 hallO_undam hq
    exact ⟨a, ha_q, hnot_other_O hq ha_q ha1 (Or.inl (hpred a 1)),
      hnot_other_O hq ha_q ha2 (Or.inr (hpred a 2))⟩
  have hdam_of_notMem : ∀ w ∉ O_union,
      (uUnit (w.1 + 1) ∈ O_union ∨ uUnit (w.1 + 2) ∈ O_union) → w ∈ damagedSet N θ := by
    intro w hw hnext; let rw := θ.blockOf ⟨w, Finset.mem_univ w⟩
    have hrw_part : rw ∈ θ.part.parts := θ.blockOf_mem_parts _
    have hwrw : w ∈ rw := θ.mem_blockOf _
    have hmrw : θ.mode rw ≠ .outputs := fun hmo ↦
      hw (Finset.mem_biUnion.2 ⟨rw, Finset.mem_filter.2 ⟨hrw_part, hmo⟩, hwrw⟩)
    have hnot_rw : ∀ z ∈ O_union, z ∉ rw := fun z hz hz_rw ↦ by
      obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.1 hz
      rw [θ.part.eq_of_mem_parts (Finset.mem_filter.1 hs).1 hrw_part hzs hz_rw] at hs
      exact hmrw (Finset.mem_filter.1 hs).2
    have hcut_rw := cutSet_eq_sdiff_of_mode_ne_outputs θ hmrw
    exact hnext.elim
      (fun h1 ↦ mem_damagedSet_of_succ_mem_cutSet hrw_part hwrw
        (hcut_rw.symm ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot_rw _ h1⟩))
      (fun h2 ↦ mem_damagedSet_of_add_two_mem_cutSet hrw_part hwrw
        (hcut_rw.symm ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot_rw _ h2⟩))
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1 (by omega : 0 < O_parts.card)
  obtain ⟨q₂, hq₂⟩ := Finset.card_pos.1
    (by rw [Finset.card_erase_of_mem hq₁]; omega : 0 < (O_parts.erase q₁).card)
  obtain ⟨hq₂_ne, hq₂_mem⟩ := Finset.mem_erase.1 hq₂
  obtain ⟨a₁, ha₁_q₁, ha₁_1_not, ha₁_2_not⟩ := hstart_props hq₁
  obtain ⟨a₂, ha₂_q₂, ha₂_1_not, ha₂_2_not⟩ := hstart_props hq₂_mem
  have ha_ne : a₁ ≠ a₂ := fun heq ↦ hq₂_ne (θ.part.eq_of_mem_parts
    (Finset.mem_filter.1 hq₂_mem).1 (Finset.mem_filter.1 hq₁).1 ha₂_q₂ (heq ▸ ha₁_q₁))
  let x₁ := uUnit (a₁.1 - 1); let x₂ := uUnit (a₁.1 - 2)
  let x₃ := uUnit (a₂.1 - 1); let x₄ := uUnit (a₂.1 - 2)
  have hmemU₁ : a₁ ∈ O_union := Finset.mem_biUnion.2 ⟨q₁, hq₁, ha₁_q₁⟩
  have hmemU₂ : a₂ ∈ O_union := Finset.mem_biUnion.2 ⟨q₂, hq₂_mem, ha₂_q₂⟩
  have hx₁_dam := hdam_of_notMem x₁ ha₁_1_not (Or.inl (hpred a₁ 1 ▸ hmemU₁))
  have hx₂_dam := hdam_of_notMem x₂ ha₁_2_not (Or.inr (hpred a₁ 2 ▸ hmemU₁))
  have hx₃_dam := hdam_of_notMem x₃ ha₂_1_not (Or.inl (hpred a₂ 1 ▸ hmemU₂))
  have hx₄_dam := hdam_of_notMem x₄ ha₂_2_not (Or.inr (hpred a₂ 2 ▸ hmemU₂))
  have hval_eq : ∀ {u v : (Finset.univ : Finset (ZMod N))} {c d : ZMod N},
      uUnit (u.1 - c) = uUnit (v.1 - d) → u.1 - c = v.1 - d :=
    fun h ↦ by simpa only [uUnit_val] using congrArg Subtype.val h
  have h12 : x₁ ≠ x₂ := fun h ↦ sub_two_ne_sub_one_of_two_le (by omega) a₁.1 (hval_eq h).symm
  have h34 : x₃ ≠ x₄ := fun h ↦ sub_two_ne_sub_one_of_two_le (by omega) a₂.1 (hval_eq h).symm
  have h13 : x₁ ≠ x₃ := fun h ↦ ha_ne (Subtype.ext (by have := hval_eq h; linear_combination this))
  have h24 : x₂ ≠ x₄ := fun h ↦ ha_ne (Subtype.ext (by have := hval_eq h; linear_combination this))
  have h14 : x₁ ≠ x₄ := fun h ↦ ha₂_1_not ((Subtype.ext (by
    have := hval_eq h; simp only [uUnit_val]; linear_combination -this) :
    uUnit (a₂.1 - 1) = a₁).symm ▸ hmemU₁)
  have h23 : x₂ ≠ x₃ := fun h ↦ ha₁_1_not ((Subtype.ext (by
    have := hval_eq h; simp only [uUnit_val]; linear_combination this) :
    uUnit (a₁.1 - 1) = a₂).symm ▸ hmemU₂)
  have hsub4 : ({x₁, x₂, x₃, x₄} : Finset (Finset.univ : Finset (ZMod N))) ⊆ damagedSet N θ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({x₁, x₂, x₃, x₄} : Finset (Finset.univ : Finset (ZMod N))).card = 4 := by
    simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have := hcard4 ▸ Finset.card_le_card hsub4; rw [damagedCount_eq_card_damagedSet] at hd; omega

private lemma four_mul_le_sq_pred_add_eight_pred {N C : ℕ} (hN : 8 ≤ N) (hC : C ≤ 4 * N - 6) :
    4 * C ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 8 := ⟨N - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega]; zify [show 6 ≤ 4 * (m + 8) by omega] at hC ⊢; nlinarith

private lemma four_mul_prod_le_sq_pred_add_eight_pred {N a b : ℕ} (hN : 8 ≤ N) (hab : a + b ≤ N) :
    4 * (a * b) ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 8 := ⟨N - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega]; zify at hab ⊢; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

private lemma four_mul_prod_add_pred_le {N r : ℕ} (hN : 8 ≤ N) (hr : r ≤ N) :
    4 * (r * (N - r) + (N - 1)) ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 8 := ⟨N - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega]; zify [show r ≤ m + 8 by omega] at hr ⊢
  nlinarith [sq_nonneg ((r : ℤ) - ((m : ℤ) + 8 - (r : ℤ)))]

private lemma four_mul_prod_add_two_pred_sub_le {N r : ℕ} (hN : 8 ≤ N) (hr : r ≤ N - 1) :
    4 * ((N - 1 - r) + r * (N - r) + (N - 1)) ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 8 := ⟨N - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega]
  zify [show r ≤ m + 7 by omega, show r ≤ m + 8 by omega] at hr ⊢
  nlinarith [sq_nonneg ((r : ℤ) - ((m : ℤ) + 8 - (r : ℤ)))]

private lemma four_mul_cutCount_le_of_forall_cutSet_eq_sdiff {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    {θ : FullCyclePartition N} (hd : damagedCount N Finset.univ θ = 3)
    (hall : ∀ p ∈ θ.part.parts, θ.cutSet p = Finset.univ \ p) :
    4 * θ.cutCount ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  have h2_le := θ.two_le_parts
  have hparts_le : θ.part.parts.card ≤ 3 := by
    rw [Finset.card_eq_sum_ones, ← hd, damagedCount_eq_sum_blocks N θ]
    exact Finset.sum_le_sum fun p hp ↦ one_le_blockDamaged_of_cutSet_eq_sdiff θ hp (hall p hp)
  by_cases h3 : θ.part.parts.card = 3
  · exfalso; obtain ⟨p₁, p₂, p₃, h12, h13, h23, hparts⟩ := Finset.card_eq_three.1 h3
    have hnot1 : p₁ ∉ ({p₂, p₃} : Finset _) := by simp [h12, h13]
    have hm : ∀ p ∈ ({p₁, p₂, p₃} : Finset _), p ∈ θ.part.parts := fun p hp ↦ hparts ▸ hp
    have hd_ge : ∀ p ∈ ({p₁, p₂, p₃} : Finset _), 1 ≤ (p ∩ damagedSet N θ).card :=
      fun p hp ↦ one_le_blockDamaged_of_cutSet_eq_sdiff θ (hm p hp) (hall p (hm p hp))
    have hd₁ := hd_ge p₁ (by simp); have hd₂ := hd_ge p₂ (by simp); have hd₃ := hd_ge p₃ (by simp)
    have hsum := damagedCount_eq_sum_blocks N θ
    rw [hd, hparts, Finset.sum_insert hnot1, Finset.sum_pair h23] at hsum
    have hc : ∀ p ∈ ({p₁, p₂, p₃} : Finset _), (p ∩ damagedSet N θ).card = 1 → p.card = 1 :=
      fun p hp ↦ card_eq_one_of_blockDamaged_eq_one (by omega) (hm p hp) (hall p (hm p hp))
    have hall_c := θ.part.sum_card_parts
    rw [hparts, Finset.sum_insert hnot1, Finset.sum_pair h23, hc p₁ (by simp) (by omega),
      hc p₂ (by simp) (by omega), hc p₃ (by simp) (by omega), card_univ_fullCycle] at hall_c; omega
  · obtain ⟨p₁, p₂, h12, hparts⟩ := Finset.card_eq_two.1 (by omega : θ.part.parts.card = 2)
    have hsum := damagedCount_eq_sum_blocks N θ; rw [hd, hparts, Finset.sum_pair h12] at hsum
    have hd₁ := one_le_blockDamaged_of_cutSet_eq_sdiff θ
      (hparts ▸ by simp) (hall p₁ (hparts ▸ by simp))
    have hd₂ := one_le_blockDamaged_of_cutSet_eq_sdiff θ
      (hparts ▸ by simp) (hall p₂ (hparts ▸ by simp))
    have hall_c := θ.part.sum_card_parts
    rw [hparts, Finset.sum_pair h12, card_univ_fullCycle] at hall_c
    rw [InformationTheory.SystemPartition.cutCount_def, hparts, Finset.sum_pair h12,
      hall p₁ (hparts ▸ by simp), hall p₂ (hparts ▸ by simp),
      Finset.card_sdiff_of_subset (Finset.subset_univ p₁),
      Finset.card_sdiff_of_subset (Finset.subset_univ p₂), card_univ_fullCycle]
    by_cases hd₁_1 : (p₁ ∩ damagedSet N θ).card = 1
    · have hc₁ := card_eq_one_of_blockDamaged_eq_one (by omega) (hparts ▸ by simp)
        (hall p₁ (hparts ▸ by simp)) hd₁_1
      rw [hc₁, show p₂.card = N - 1 by omega, show N - (N - 1) = 1 by omega]
      exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
    · have hc₂ := card_eq_one_of_blockDamaged_eq_one (by omega) (hparts ▸ by simp)
        (hall p₂ (hparts ▸ by simp)) (by omega)
      rw [hc₂, show p₁.card = N - 1 by omega, show N - (N - 1) = 1 by omega]
      exact four_mul_le_sq_pred_add_eight_pred hN (by omega)

private lemma damagedCount_three_of_two_outputs_sum_outputs_eq_one {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    {θ : FullCyclePartition N} (hd : damagedCount N Finset.univ θ = 3)
    (hO2 : 2 ≤ (θ.part.parts.filter fun p ↦ θ.mode p = .outputs).card)
    (hO_dam1 : ∑ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs,
      (q ∩ damagedSet N θ).card = 1) :
    4 * θ.cutCount ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  classical
  let I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  let O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  change 2 ≤ O_parts.card at hO2; change ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 1 at hO_dam1
  have hdam_split := damagedCount_eq_sum_nonOutputs_add_outputs θ
  change damagedCount N Finset.univ θ =
    (∑ p ∈ I_parts, (p ∩ damagedSet N θ).card) + (∑ q ∈ O_parts, (q ∩ damagedSet N θ).card)
    at hdam_split
  have hI_sum2 : ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card = 2 := by omega
  obtain ⟨q₂, hq₂_mem, hq₂_pos⟩ : ∃ q₂ ∈ O_parts, 1 ≤ (q₂ ∩ damagedSet N θ).card := by
    by_contra hall0; push Not at hall0
    have : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0 :=
      Finset.sum_eq_zero fun q hq ↦ Nat.lt_one_iff.1 (hall0 q hq)
    omega
  obtain ⟨hq₂_part, hm₂⟩ := Finset.mem_filter.1 hq₂_mem
  have hq₂_dam1 : (q₂ ∩ damagedSet N θ).card = 1 := by
    have := Finset.single_le_sum (f := fun s ↦ (s ∩ damagedSet N θ).card)
      (fun _ _ ↦ Nat.zero_le _) hq₂_mem; omega
  have hO_other_undam : ∀ q ∈ O_parts.erase q₂, (q ∩ damagedSet N θ).card = 0 := fun q hq ↦ by
    have hsplit := Finset.add_sum_erase O_parts (fun s ↦ (s ∩ damagedSet N θ).card) hq₂_mem
    have hle := Finset.single_le_sum (f := fun s ↦ (s ∩ damagedSet N θ).card)
      (fun _ _ ↦ Nat.zero_le _) hq; omega
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1
    (by rw [Finset.card_erase_of_mem hq₂_mem]; omega : 0 < (O_parts.erase q₂).card)
  obtain ⟨hq₁_ne, hq₁_mem⟩ := Finset.mem_erase.1 hq₁
  obtain ⟨hq₁_part, hm₁⟩ := Finset.mem_filter.1 hq₁_mem
  have hq₁_undam : (q₁ ∩ damagedSet N θ).card = 0 := hO_other_undam q₁ hq₁
  have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq₁_part hm₁
    (outputs_cutSet_nonempty_of_ne hq₂_part hm₁ hm₂ hq₁_ne) hq₁_undam
  have hJ_le : (inputsOnlyDamaged θ).card ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card := by
    rw [card_inputsOnlyDamaged_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨hr_part, by rw [hmr]; decide⟩) (fun _ _ _ ↦ Nat.zero_le _)
  have hJ_eq2 : (inputsOnlyDamaged θ).card = 2 := by omega
  have hallI_inputs : ∀ p ∈ I_parts, θ.mode p = .inputs := by
    intro p hp; obtain ⟨hp_part, hmp⟩ := Finset.mem_filter.1 hp; cases hmp' : θ.mode p
    · rfl
    · exact (hmp hmp').elim
    · exfalso; have hp1 := ne_outputs_dam_pos θ hp_part hmp
      have hdisj : Disjoint (p ∩ damagedSet N θ) (inputsOnlyDamaged θ) := by
        rw [Finset.disjoint_left]; intro z hzp hzJ
        obtain ⟨s, hs_part, hms, hzs, _⟩ := (mem_inputsOnlyDamaged_iff θ z).1 hzJ
        rw [θ.part.eq_of_mem_parts hp_part hs_part (Finset.mem_inter.1 hzp).1 hzs, hms] at hmp'
        cases hmp'
      have hunion_sub : (p ∩ damagedSet N θ) ∪ inputsOnlyDamaged θ ⊆
          I_parts.biUnion fun s ↦ s ∩ damagedSet N θ := by
        intro z hz; rcases Finset.mem_union.1 hz with hzp | hzJ
        · exact Finset.mem_biUnion.2 ⟨p, hp, hzp⟩
        · obtain ⟨s, hs_part, hms, hzs, hz_dam⟩ := (mem_inputsOnlyDamaged_iff θ z).1 hzJ
          exact Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩,
            Finset.mem_inter.2 ⟨hzs, hz_dam⟩⟩
      have hcard_u := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion] at hcard_u
      · omega
      · intro a ha b hb hab
        exact (θ.part.disjoint (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab).mono
          Finset.inter_subset_left Finset.inter_subset_left
  have hO_eq : O_parts = {q₁, q₂} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    by_contra hnot; push Not at hnot; obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 hq
    exact not_two_outputs_undamaged_of_card_inputsOnlyDamaged_eq_two (by omega)
      hq₁_part hq_part hnot.1.symm hm₁ hmq hq₁_undam
      (hO_other_undam q (Finset.mem_erase.2 ⟨hnot.2, hq⟩)) hJ_eq2
  have hcut_pair : ∀ {a b : Finset (Finset.univ : Finset (ZMod N))},
      a ∈ O_parts → b ∈ O_parts → a ≠ b → θ.cutSet a = b := by
    intro a b ha hb hab; obtain ⟨_, hma⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbp, hmb⟩ := Finset.mem_filter.1 hb
    ext z; rw [mem_cutSet_outputs_iff hma]
    refine ⟨?_, fun hz ↦ ⟨b, hbp, hab.symm, by rw [hmb]; decide, hz⟩⟩
    rintro ⟨s, hsp, hne, hmi, hzs⟩
    have hs_mem : s ∈ O_parts := Finset.mem_filter.2 ⟨hsp, by
      by_contra hno; exact hmi (hallI_inputs s (Finset.mem_filter.2 ⟨hsp, hno⟩))⟩
    rw [hO_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb hs_mem
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hs_mem with rfl | rfl <;>
      first | exact (hab rfl).elim | exact (hne rfl).elim | exact hzs
  have hcut₁_eq : θ.cutSet q₁ = q₂ := hcut_pair hq₁_mem hq₂_mem hq₁_ne
  have hcut₂_eq : θ.cutSet q₂ = q₁ := hcut_pair hq₂_mem hq₁_mem hq₁_ne.symm
  obtain ⟨y, hy_q₂, hJ_pair, hq₂_arc⟩ :=
    cutSet_eq_arc_of_outputs_undamaged_of_card_eq_two (by omega) hq₁_part hm₁
      (outputs_cutSet_nonempty_of_ne hq₂_part hm₁ hm₂ hq₁_ne) hq₁_undam hJ_eq2
  rw [hcut₁_eq] at hy_q₂ hq₂_arc
  have hq₂_c1 : q₂.card = 1 := by
    by_contra hne1
    have hq₂_pos := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hq₂_part)
    have htot := card_q_add_cutSet_add_inputsOnlyDamaged_le hq₁_part hm₁
    rw [hcut₁_eq, hJ_eq2] at htot
    let L := q₂.card
    have hL2 : 2 ≤ L := by omega
    change q₁.card + L + 2 ≤ N at htot
    have hJ_not_O : ∀ w ∈ inputsOnlyDamaged θ, w ∉ q₁ ∪ q₂ := by
      intro w hw hmem; obtain ⟨s, hs_part, hms, hws, _⟩ := (mem_inputsOnlyDamaged_iff θ w).1 hw
      rcases Finset.mem_union.1 hmem with h1 | h2
      · rw [θ.part.eq_of_mem_parts hs_part hq₁_part hws h1, hm₁] at hms; cases hms
      · rw [θ.part.eq_of_mem_parts hs_part hq₂_part hws h2, hm₂] at hms; cases hms
    let z₁ := uUnit (y.1 + ((L - 1 : ℕ) : ZMod N)); let z₂ := uUnit (y.1 + ((L - 2 : ℕ) : ZMod N))
    have hz₁_q₂ : z₁ ∈ q₂ :=
      hq₂_arc ▸ Finset.mem_image.2 ⟨_, (mem_arcAt_iff _ _ _ _).2 ⟨L - 1, by omega, rfl⟩, rfl⟩
    have hz₂_q₂ : z₂ ∈ q₂ :=
      hq₂_arc ▸ Finset.mem_image.2 ⟨_, (mem_arcAt_iff _ _ _ _).2 ⟨L - 2, by omega, rfl⟩, rfl⟩
    have hw_mem_q₁ : uUnit (y.1 + (L : ZMod N)) ∈ q₁ := by
      by_contra hw_not_q₁
      obtain ⟨x₁, hx₁_q₁⟩ := θ.part.nonempty_of_mem_parts hq₁_part
      let d : ℕ := (x₁.1 - y.1).val; have hd_lt : d < N := ZMod.val_lt (x₁.1 - y.1)
      have hxd : uUnit (y.1 + (d : ZMod N)) = x₁ :=
        Subtype.ext (by simp only [uUnit_val, d, ZMod.natCast_zmod_val]; ring)
      have hd_geL : L ≤ d := by
        by_contra hlt; exact hq₁_ne (θ.part.eq_of_mem_parts hq₁_part hq₂_part hx₁_q₁ (hq₂_arc ▸
          hxd ▸ Finset.mem_image.2 ⟨_, (mem_arcAt_iff _ _ _ _).2 ⟨d, by omega, rfl⟩, rfl⟩))
      have hex_q₁ : ∃ t : ℕ, L ≤ t ∧ uUnit (y.1 + (t : ZMod N)) ∈ q₁ :=
        ⟨d, hd_geL, hxd.symm ▸ hx₁_q₁⟩
      let T := Nat.find hex_q₁; have hT_spec := Nat.find_spec hex_q₁
      have hT_gtL : L < T :=
        (eq_or_lt_of_le hT_spec.1).elim (fun heq ↦ (hw_not_q₁ (heq ▸ hT_spec.2)).elim) id
      have hprev_not_q₁ : uUnit (y.1 + ((T - 1 : ℕ) : ZMod N)) ∉ q₁ := fun hmem ↦
        Nat.find_min hex_q₁ (by omega : T - 1 < T) ⟨by omega, hmem⟩
      have hT_ltN2 : T ≤ N - 2 := by
        by_contra hgt; have hle_d : T ≤ d := Nat.find_min' hex_q₁ ⟨hd_geL, hxd.symm ▸ hx₁_q₁⟩
        apply hJ_not_O (uUnit (y.1 + (T : ZMod N))) _ (Finset.mem_union_left _ hT_spec.2)
        rw [hJ_pair, Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : T = N - 2 ∨ T = N - 1) with hT_eq | hT_eq
        · left; apply Subtype.ext; simp only [uUnit_val]
          rw [hT_eq, Nat.cast_sub (by omega : 2 ≤ N), ZMod.natCast_self]; ring
        · right; apply Subtype.ext; simp only [uUnit_val]
          rw [hT_eq, Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self]; ring
      have hprev_not_q₂ : uUnit (y.1 + ((T - 1 : ℕ) : ZMod N)) ∉ q₂ := by
        rw [hq₂_arc]; intro hmem; obtain ⟨w₀, hw₀, heq⟩ := Finset.mem_image.1 hmem
        obtain ⟨m, hm, rfl⟩ := (mem_arcAt_iff _ _ _ _).1 hw₀
        have heq' : y.1 + (m : ZMod N) = y.1 + ((T - 1 : ℕ) : ZMod N) := by
          simpa only [uUnit_val] using congrArg Subtype.val heq
        have := mod_natCast_eq (N := N) (by omega) (by omega) (add_left_cancel heq'); omega
      let z := uUnit (y.1 + ((T - 1 : ℕ) : ZMod N))
      obtain ⟨r, hr_part, hz_r⟩ := exists_mem_parts θ z
      have hmr : θ.mode r = .inputs := hallI_inputs r (Finset.mem_filter.2 ⟨hr_part, fun hmo ↦ by
        have hmemO : r ∈ O_parts := Finset.mem_filter.2 ⟨hr_part, hmo⟩
        rw [hO_eq, Finset.mem_insert, Finset.mem_singleton] at hmemO
        rcases hmemO with rfl | rfl <;> contradiction⟩)
      have hz_in_J : z ∈ inputsOnlyDamaged θ := by
        rw [mem_inputsOnlyDamaged_iff]
        refine ⟨r, hr_part, hmr, hz_r, mem_damagedSet_of_succ_mem_cutSet hr_part hz_r ?_⟩
        rw [θ.cutSet_inputs hmr]; refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hsucc_r ↦ ?_⟩
        have hsucc_eq : uUnit (z.1 + 1) = uUnit (y.1 + (T : ZMod N)) :=
          Subtype.ext (by simp only [z, uUnit_val, Nat.cast_sub (by omega : 1 ≤ T)]; ring)
        exact hprev_not_q₁
          (θ.part.eq_of_mem_parts hr_part hq₁_part (hsucc_eq ▸ hsucc_r) hT_spec.2 ▸ hz_r)
      rw [hJ_pair, Finset.mem_insert, Finset.mem_singleton] at hz_in_J
      rcases hz_in_J with h1 | h2
      · apply sub_natCast_ne_self_of_pos_of_lt y.1 (by omega : 0 < T + 1) (by omega : T + 1 < N)
        have hv : y.1 + ((T - 1 : ℕ) : ZMod N) = y.1 - 2 := by
          simpa only [z, uUnit_val] using congrArg Subtype.val h1
        rw [Nat.cast_sub (by omega : 1 ≤ T)] at hv; push_cast; linear_combination -hv
      · apply sub_natCast_ne_self_of_pos_of_lt y.1 (by omega : 0 < T) (by omega : T < N)
        have hv : y.1 + ((T - 1 : ℕ) : ZMod N) = y.1 - 1 := by
          simpa only [z, uUnit_val] using congrArg Subtype.val h2
        rw [Nat.cast_sub (by omega : 1 ≤ T)] at hv; linear_combination -hv
    have hz₁_dam : z₁ ∈ damagedSet N θ := mem_damagedSet_of_succ_mem_cutSet hq₂_part hz₁_q₂
      (hcut₂_eq ▸ (Subtype.ext (by
        simp only [z₁, uUnit_val, Nat.cast_sub (by omega : 1 ≤ L)]; ring) :
        uUnit (z₁.1 + 1) = uUnit (y.1 + (L : ZMod N))) ▸ hw_mem_q₁)
    have hz₂_dam : z₂ ∈ damagedSet N θ := mem_damagedSet_of_add_two_mem_cutSet hq₂_part hz₂_q₂
      (hcut₂_eq ▸ (Subtype.ext (by
        simp only [z₂, uUnit_val, Nat.cast_sub (by omega : 2 ≤ L)]; ring) :
        uUnit (z₂.1 + 2) = uUnit (y.1 + (L : ZMod N))) ▸ hw_mem_q₁)
    have hz_ne : z₁ ≠ z₂ := fun heq ↦
      add_one_ne_self_of_two_le (by omega) (y.1 + ((L - 2 : ℕ) : ZMod N)) (by
        have hv : y.1 + ((L - 1 : ℕ) : ZMod N) = y.1 + ((L - 2 : ℕ) : ZMod N) := by
          simpa only [z₁, z₂, uUnit_val] using congrArg Subtype.val heq
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sub (by omega : 2 ≤ L)] at hv
        push_cast at hv ⊢; linear_combination hv)
    have h2 := two_le_card_of_mem_of_ne (Finset.mem_inter.2 ⟨hz₁_q₂, hz₁_dam⟩)
      (Finset.mem_inter.2 ⟨hz₂_q₂, hz₂_dam⟩) hz_ne; omega
  have hsum_all := sum_outputs_add_sum_nonOutputs_card θ
  change (∑ p ∈ O_parts, p.card) + (∑ p ∈ I_parts, p.card) = N at hsum_all
  rw [hO_eq, Finset.sum_pair hq₁_ne, hq₂_c1] at hsum_all
  rw [cutCount_eq_sum_outputs_add_nonOutputs θ]
  change 4 * ((∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
    (∑ p ∈ I_parts, p.card * (θ.cutSet p).card)) ≤ _
  rw [hO_eq, Finset.sum_pair hq₁_ne, hcut₁_eq, hcut₂_eq, hq₂_c1]
  by_cases hI2 : I_parts.card = 2
  · obtain ⟨r₁, r₂, h12, hI_eq⟩ := Finset.card_eq_two.1 hI2
    obtain ⟨hr₁_part, hm₁⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₁ ∈ I_parts)
    obtain ⟨hr₂_part, hm₂⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₂ ∈ I_parts)
    have hI_pair : (r₁ ∩ damagedSet N θ).card + (r₂ ∩ damagedSet N θ).card = 2 := by
      rw [← Finset.sum_pair (f := fun s ↦ (s ∩ damagedSet N θ).card) h12, ← hI_eq, hI_sum2]
    have hd₁ := ne_outputs_dam_pos θ hr₁_part hm₁; have hd₂ := ne_outputs_dam_pos θ hr₂_part hm₂
    have hc₁ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₁_part hm₁ (by omega)
    have hc₂ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₂_part hm₂ (by omega)
    rw [hI_eq, Finset.sum_pair h12, hc₁, hc₂] at hsum_all
    rw [hI_eq, Finset.sum_pair h12, card_cutSet_of_mode_ne_outputs θ hm₁,
      card_cutSet_of_mode_ne_outputs θ hm₂, hc₁, hc₂, show q₁.card = N - 3 by omega]
    exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
  · have hI_le : I_parts.card ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card :=
      nonOutputs_card_le_sum_damaged θ
    have hI1 : I_parts.card = 1 := by
      by_contra h0; have hI_emp : I_parts = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [hI_emp, Finset.sum_empty] at hI_sum2; omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hI1
    obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 (hr_eq ▸ Finset.mem_singleton_self r)
    rw [hr_eq, Finset.sum_singleton] at hsum_all
    rw [hr_eq, Finset.sum_singleton, card_cutSet_of_mode_ne_outputs θ hmr,
      show N - r.card = q₁.card + 1 by omega]
    have hsum_z : (q₁.card : ℤ) + (r.card : ℤ) = ((N - 1 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : q₁.card + r.card = N - 1)
    zify; nlinarith [sq_nonneg ((q₁.card : ℤ) - (r.card : ℤ))]

private lemma exists_path_idx_of_ne {N : ℕ} [NeZero N]
    {x₀ z : (Finset.univ : Finset (ZMod N))} (hz : z ≠ x₀) :
    ∃ k < N - 1, uUnit (x₀.1 + ((k + 1 : ℕ) : ZMod N)) = z := by
  have hpos : 0 < (z.1 - x₀.1).val := by
    by_contra h0; exact hz (Subtype.ext (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by omega))))
  refine ⟨(z.1 - x₀.1).val - 1, by have := ZMod.val_lt (z.1 - x₀.1); omega, ?_⟩
  exact Subtype.ext (by simp only [uUnit_val]; rw [Nat.sub_add_cancel hpos,
    ZMod.natCast_zmod_val, add_sub_cancel])

private lemma card_eq_one_or_eq_one_of_split_path {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    {θ : FullCyclePartition N} {x₀ : (Finset.univ : Finset (ZMod N))}
    {q₁ q₂ : Finset (Finset.univ : Finset (ZMod N))}
    (hq₁ : q₁ ∈ θ.part.parts) (hq₂ : q₂ ∈ θ.part.parts)
    (hm₁ : θ.mode q₁ = .outputs) (hm₂ : θ.mode q₂ = .outputs)
    (hdisj : Disjoint q₁ q₂) (hcov : q₁ ∪ q₂ = Finset.univ \ {x₀})
    (hd₁ : (q₁ ∩ damagedSet N θ).card = 1) (hd₂ : (q₂ ∩ damagedSet N θ).card = 1) :
    q₁.card = 1 ∨ q₂.card = 1 := by
  by_contra hboth; push Not at hboth
  have hq₁_pos := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hq₁)
  have hq₂_pos := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hq₂)
  have hq₁_ge2 : 2 ≤ q₁.card := by omega
  have hq₂_ge2 : 2 ≤ q₂.card := by omega
  let v : ℕ → (Finset.univ : Finset (ZMod N)) := fun k ↦ uUnit (x₀.1 + ((k + 1 : ℕ) : ZMod N))
  have hv_mem : ∀ k < N - 1, v k ∈ q₁ ∪ q₂ := by
    intro k hk; rw [hcov, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨Finset.mem_univ _, fun heq ↦ sub_natCast_ne_self_of_pos_of_lt x₀.1
      (by omega : 0 < k + 1) (by omega : k + 1 < N) (by
        have : x₀.1 + ((k + 1 : ℕ) : ZMod N) = x₀.1 := by
          simpa only [v, uUnit_val] using congrArg Subtype.val heq
        linear_combination -this)⟩
  have hv_inj : ∀ k₁ < N - 1, ∀ k₂ < N - 1, v k₁ = v k₂ → k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have heq' : x₀.1 + ((k₁ + 1 : ℕ) : ZMod N) = x₀.1 + ((k₂ + 1 : ℕ) : ZMod N) := by
      simpa only [v, uUnit_val] using congrArg Subtype.val heq
    have := mod_natCast_eq (N := N) (a := k₁ + 1) (b := k₂ + 1) (by omega) (by omega)
      (add_left_cancel heq'); omega
  have hfirst : ∀ {a b : Finset (Finset.univ : Finset (ZMod N))},
      a ∈ θ.part.parts → b ∈ θ.part.parts → θ.mode a = .outputs → θ.mode b = .outputs →
      Disjoint a b → a ∪ b = Finset.univ \ {x₀} → (a ∩ damagedSet N θ).card = 1 →
      ∀ m, 1 ≤ m → v (m - 1) ∉ b → (∃ k, m ≤ k ∧ k < N - 1 ∧ v k ∈ b) → v m ∈ b := by
    intro a b ha hb hma hmb hab hcov_ab hda m hm1 hm_prev hex
    let K := Nat.find hex; have hK_spec := Nat.find_spec hex
    rcases eq_or_lt_of_le hK_spec.1 with heq | hgt
    · exact heq ▸ hK_spec.2.2
    · exfalso
      have ha1 : v (K - 1) ∈ a :=
        (Finset.mem_union.1 (hcov_ab ▸ hcov ▸ hv_mem (K - 1) (by omega))).resolve_right fun h ↦
          Nat.find_min hex (show K - 1 < K by omega) ⟨by omega, by omega, h⟩
      have ha0 : v (K - 2) ∈ a :=
        (Finset.mem_union.1 (hcov_ab ▸ hcov ▸ hv_mem (K - 2) (by omega))).resolve_right fun h ↦ by
          rcases eq_or_lt_of_le (show m - 1 ≤ K - 2 by omega) with heq' | hlt'
          · exact hm_prev (heq' ▸ h)
          · exact Nat.find_min hex (show K - 2 < K by omega) ⟨by omega, by omega, h⟩
      have hab_ne : a ≠ b := fun h ↦ by
        subst h; obtain ⟨z, hz⟩ := θ.part.nonempty_of_mem_parts ha
        exact Finset.disjoint_left.1 hab hz hz
      have hcut_ab : b ⊆ θ.cutSet a := fun z hz ↦
        mem_cutSet_outputs_of_mem hma hb hab_ne.symm (by rw [hmb]; exact hz)
      have hd_1 : v (K - 1) ∈ a ∩ damagedSet N θ := Finset.mem_inter.2 ⟨ha1,
        mem_damagedSet_of_succ_mem_cutSet ha ha1 (hcut_ab ((Subtype.ext (by
          simp only [v, uUnit_val, Nat.sub_add_cancel (by omega : 1 ≤ K)]; push_cast; ring) :
          uUnit ((v (K - 1)).1 + 1) = v K) ▸ hK_spec.2.2))⟩
      have hd_0 : v (K - 2) ∈ a ∩ damagedSet N θ := Finset.mem_inter.2 ⟨ha0,
        mem_damagedSet_of_add_two_mem_cutSet ha ha0 (hcut_ab ((Subtype.ext (by
          simp only [v, uUnit_val]; rw [show K - 2 + 1 = K - 1 by omega,
            Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring) :
          uUnit ((v (K - 2)).1 + 2) = v K) ▸ hK_spec.2.2))⟩
      have h2' := two_le_card_of_mem_of_ne hd_0 hd_1 (fun h ↦ by
        have := hv_inj (K - 2) (by omega) (K - 1) (by omega) h; omega); omega
  have hmain : ∀ {a b : Finset (Finset.univ : Finset (ZMod N))},
      a ∈ θ.part.parts → b ∈ θ.part.parts → θ.mode a = .outputs → θ.mode b = .outputs →
      Disjoint a b → a ∪ b = Finset.univ \ {x₀} →
      (a ∩ damagedSet N θ).card = 1 → (b ∩ damagedSet N θ).card = 1 →
      2 ≤ a.card → 2 ≤ b.card → v 0 ∈ a → False := by
    intro a b ha hb hma hmb hab hcov_ab hda hdb ha2 hb2 hv0
    have hex_s : ∀ {s F : Finset (Finset.univ : Finset (ZMod N))},
        s ⊆ a ∪ b → F.card < s.card → ∀ m : ℕ,
        (∀ k < m, v k ∈ s → v k ∈ F) → ∃ k, m ≤ k ∧ k < N - 1 ∧ v k ∈ s := by
      intro s F hs hF_lt m hprev
      obtain ⟨z, hz_sdiff⟩ : (s \ F).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp); omega
      obtain ⟨hz_s, hz_notF⟩ := Finset.mem_sdiff.1 hz_sdiff
      have hz_u : z ∈ Finset.univ \ {x₀} := by rw [← hcov_ab]; exact hs hz_s
      obtain ⟨k, hk_lt, hvk⟩ := exists_path_idx_of_ne (by simpa using (Finset.mem_sdiff.1 hz_u).2)
      have hvk_s : v k ∈ s := by dsimp only [v]; rwa [hvk]
      exact ⟨k, by by_contra hlt; exact hz_notF (hvk ▸ hprev k (by omega) hvk_s), hk_lt, hvk_s⟩
    have hv1 : v 1 ∈ b := hfirst ha hb hma hmb hab hcov_ab hda 1 le_rfl
      (Finset.disjoint_left.1 hab hv0) (hex_s (F := ∅) Finset.subset_union_right
        (by rw [Finset.card_empty]; omega) 1 fun k hk hvk ↦ by
          obtain rfl : k = 0 := by omega
          exact (Finset.disjoint_left.1 hab hv0 hvk).elim)
    have hv2 : v 2 ∈ a := hfirst hb ha hmb hma hab.symm (Finset.union_comm a b ▸ hcov_ab) hdb 2
      (by omega) (Finset.disjoint_right.1 hab hv1) (hex_s (F := {v 0}) Finset.subset_union_left
        (by simp; omega) 2 fun k hk hvk ↦ (by omega : k = 0 ∨ k = 1).elim
          (fun h0 ↦ h0 ▸ Finset.mem_singleton_self _)
          (fun h1 ↦ (Finset.disjoint_right.1 hab hv1 (h1 ▸ hvk)).elim))
    have hv3 : v 3 ∈ b := hfirst ha hb hma hmb hab hcov_ab hda 3 (by omega)
      (Finset.disjoint_left.1 hab hv2) (hex_s (F := {v 1}) Finset.subset_union_right
        (by simp; omega) 3 fun k hk hvk ↦ by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact (Finset.disjoint_left.1 hab hv0 hvk).elim
          · exact Finset.mem_singleton_self _
          · exact (Finset.disjoint_left.1 hab hv2 hvk).elim)
    have hab_ne : a ≠ b := fun h ↦ by subst h; exact Finset.disjoint_left.1 hab hv0 hv0
    have hcut_ab : b ⊆ θ.cutSet a := fun z hz ↦
      mem_cutSet_outputs_of_mem hma hb hab_ne.symm (by rw [hmb]; exact hz)
    have hd_v0 : v 0 ∈ a ∩ damagedSet N θ := Finset.mem_inter.2 ⟨hv0,
      mem_damagedSet_of_succ_mem_cutSet ha hv0 (hcut_ab
        ((Subtype.ext (by simp only [v, uUnit_val]; push_cast; ring) :
          uUnit ((v 0).1 + 1) = v 1) ▸ hv1))⟩
    have hd_v2 : v 2 ∈ a ∩ damagedSet N θ := Finset.mem_inter.2 ⟨hv2,
      mem_damagedSet_of_succ_mem_cutSet ha hv2 (hcut_ab
        ((Subtype.ext (by simp only [v, uUnit_val]; push_cast; ring) :
          uUnit ((v 2).1 + 1) = v 3) ▸ hv3))⟩
    have h2 := two_le_card_of_mem_of_ne hd_v0 hd_v2
      (fun h ↦ absurd (hv_inj 0 (by omega) 2 (by omega) h) (by decide)); omega
  rcases Finset.mem_union.1 (hv_mem 0 (by omega)) with hv0_1 | hv0_2
  · exact hmain hq₁ hq₂ hm₁ hm₂ hdisj hcov hd₁ hd₂ hq₁_ge2 hq₂_ge2 hv0_1
  · exact hmain hq₂ hq₁ hm₂ hm₁ hdisj.symm (Finset.union_comm q₁ q₂ ▸ hcov)
      hd₂ hd₁ hq₂_ge2 hq₁_ge2 hv0_2

private lemma damagedCount_three_of_two_outputs_sum_outputs_eq_two {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    {θ : FullCyclePartition N} (hd : damagedCount N Finset.univ θ = 3)
    (hO2 : 2 ≤ (θ.part.parts.filter fun p ↦ θ.mode p = .outputs).card)
    (hO_dam2 : ∑ q ∈ θ.part.parts.filter fun p ↦ θ.mode p = .outputs,
      (q ∩ damagedSet N θ).card = 2) :
    4 * θ.cutCount ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  classical
  let I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  let O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  change 2 ≤ O_parts.card at hO2; change ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 2 at hO_dam2
  have hdam_split : damagedCount N Finset.univ θ =
      (∑ p ∈ I_parts, (p ∩ damagedSet N θ).card) + (∑ q ∈ O_parts, (q ∩ damagedSet N θ).card) :=
    damagedCount_eq_sum_nonOutputs_add_outputs θ
  have hI_sum1 : ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card = 1 := by omega
  have hI_le : I_parts.card ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card :=
    nonOutputs_card_le_sum_damaged θ
  have hI_pos : 1 ≤ I_parts.card := by
    by_contra h0; have hI_emp : I_parts = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hI_emp, Finset.sum_empty] at hI_sum1; omega
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 (by omega : I_parts.card = 1)
  obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 (hr_eq ▸ Finset.mem_singleton_self r)
  rw [hr_eq, Finset.sum_singleton] at hI_sum1
  have hr_c1 := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr_part hmr hI_sum1
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.1 hr_c1
  have hJ_le : (inputsOnlyDamaged θ).card ≤ 1 := by
    rw [card_inputsOnlyDamaged_eq_sum]
    have hsub_in : (θ.part.parts.filter fun p ↦ θ.mode p = .inputs) ⊆ I_parts := fun s hs ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, by rw [(Finset.mem_filter.1 hs).2]; decide⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun _ _ _ ↦ Nat.zero_le _) ?_
    change ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card ≤ 1; rw [hr_eq, Finset.sum_singleton, hI_sum1]
  have hO_eq2 : O_parts.card = 2 := by
    by_contra hne2; obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1 (by omega : 0 < O_parts.card)
    obtain ⟨q₂, hq₂⟩ := Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hq₁]; omega : 0 < (O_parts.erase q₁).card)
    obtain ⟨hq₂_ne, hq₂_mem⟩ := Finset.mem_erase.1 hq₂
    obtain ⟨q₃, hq₃⟩ := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hq₂, Finset.card_erase_of_mem hq₁]; omega :
      0 < ((O_parts.erase q₁).erase q₂).card)
    obtain ⟨hq₃_ne2, hq₃_er1⟩ := Finset.mem_erase.1 hq₃
    obtain ⟨hq₃_ne1, hq₃_mem⟩ := Finset.mem_erase.1 hq₃_er1
    have hnot1 : q₁ ∉ ({q₂, q₃} : Finset _) := by simp [hq₂_ne.symm, hq₃_ne1.symm]
    have hsub3 : ({q₁, q₂, q₃} : Finset _) ⊆ O_parts := fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    have hsum3 : (q₁ ∩ damagedSet N θ).card +
        ((q₂ ∩ damagedSet N θ).card + (q₃ ∩ damagedSet N θ).card) ≤ 2 := by
      rw [← Finset.sum_pair (f := fun s ↦ (s ∩ damagedSet N θ).card) hq₃_ne2.symm,
        ← Finset.sum_insert (f := fun s ↦ (s ∩ damagedSet N θ).card) hnot1, ← hO_dam2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ Nat.zero_le _
    obtain ⟨q, hq_mem, hq_undam⟩ : ∃ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0 := by
      by_cases h1 : (q₁ ∩ damagedSet N θ).card = 0
      · exact ⟨q₁, hq₁, h1⟩
      · by_cases h2 : (q₂ ∩ damagedSet N θ).card = 0
        · exact ⟨q₂, hq₂_mem, h2⟩
        · exact ⟨q₃, hq₃_mem, by omega⟩
    obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 hq_mem
    obtain ⟨q', hq'⟩ := Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hq_mem]; omega : 0 < (O_parts.erase q).card)
    obtain ⟨hq'_ne, hq'_mem⟩ := Finset.mem_erase.1 hq'
    obtain ⟨hq'_part, hmq'⟩ := Finset.mem_filter.1 hq'_mem
    have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq_part hmq
      (outputs_cutSet_nonempty_of_ne hq'_part hmq hmq' hq'_ne.symm) hq_undam; omega
  obtain ⟨q₁, q₂, h12, hO_eq⟩ := Finset.card_eq_two.1 hO_eq2
  obtain ⟨hq₁_part, hm₁⟩ := Finset.mem_filter.1 (by rw [hO_eq]; simp : q₁ ∈ O_parts)
  obtain ⟨hq₂_part, hm₂⟩ := Finset.mem_filter.1 (by rw [hO_eq]; simp : q₂ ∈ O_parts)
  have hsumO_pair : (q₁ ∩ damagedSet N θ).card + (q₂ ∩ damagedSet N θ).card = 2 := by
    rw [← Finset.sum_pair (f := fun s ↦ (s ∩ damagedSet N θ).card) h12, ← hO_eq, hO_dam2]
  have hd₁_pos : 1 ≤ (q₁ ∩ damagedSet N θ).card := by
    by_contra h0; have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq₁_part hm₁
      (outputs_cutSet_nonempty_of_ne hq₂_part hm₁ hm₂ h12) (by omega); omega
  have hd₂_pos : 1 ≤ (q₂ ∩ damagedSet N θ).card := by
    by_contra h0; have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq₂_part hm₂
      (outputs_cutSet_nonempty_of_ne hq₁_part hm₂ hm₁ h12.symm) (by omega); omega
  have hd₁ : (q₁ ∩ damagedSet N θ).card = 1 := by omega
  have hd₂ : (q₂ ∩ damagedSet N θ).card = 1 := by omega
  have hdisj : Disjoint q₁ q₂ := θ.part.disjoint hq₁_part hq₂_part h12
  have hr_ne₁ : r ≠ q₁ := fun h ↦ by rw [h, hm₁] at hmr; exact hmr rfl
  have hr_ne₂ : r ≠ q₂ := fun h ↦ by rw [h, hm₂] at hmr; exact hmr rfl
  have hcov : q₁ ∪ q₂ = Finset.univ \ {x₀} := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun hz hzx₀ ↦ hz.elim
      (fun h1 ↦ Finset.disjoint_left.1 (θ.part.disjoint hr_part hq₁_part hr_ne₁)
        (hx₀_eq ▸ Finset.mem_singleton_self _) (hzx₀ ▸ h1))
      (fun h2 ↦ Finset.disjoint_left.1 (θ.part.disjoint hr_part hq₂_part hr_ne₂)
        (hx₀_eq ▸ Finset.mem_singleton_self _) (hzx₀ ▸ h2)), fun hzx₀ ↦ ?_⟩
    obtain ⟨s, hs_part, hzs⟩ := exists_mem_parts θ z
    by_cases hso : θ.mode s = .outputs
    · have hs_mem : s ∈ O_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
      rw [hO_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl <;> simp [hzs]
    · have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
      rw [hr_eq, Finset.mem_singleton] at hs_mem
      rw [hs_mem, hx₀_eq, Finset.mem_singleton] at hzs; exact (hzx₀ hzs).elim
  have hcard_or := card_eq_one_or_eq_one_of_split_path hN hq₁_part hq₂_part
    hm₁ hm₂ hdisj hcov hd₁ hd₂
  have hsum_all := sum_outputs_add_sum_nonOutputs_card θ
  change (∑ p ∈ O_parts, p.card) + (∑ p ∈ I_parts, p.card) = N at hsum_all
  rw [hO_eq, Finset.sum_pair h12, hr_eq, Finset.sum_singleton, hr_c1] at hsum_all
  have hcut_le : ∀ q : Finset (Finset.univ : Finset (ZMod N)), (θ.cutSet q).card ≤ N - q.card :=
    fun q ↦ le_trans (Finset.card_le_card (θ.cutSet_subset_sdiff q))
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ q), card_univ_fullCycle])
  rw [cutCount_eq_sum_outputs_add_nonOutputs θ]
  change 4 * ((∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
    (∑ p ∈ I_parts, p.card * (θ.cutSet p).card)) ≤ _
  rw [hO_eq, Finset.sum_pair h12, hr_eq, Finset.sum_singleton,
    card_cutSet_of_mode_ne_outputs θ hmr, hr_c1]
  have hmul₁ := Nat.mul_le_mul_left q₁.card (hcut_le q₁)
  have hmul₂ := Nat.mul_le_mul_left q₂.card (hcut_le q₂)
  rcases hcard_or with hc₁ | hc₂
  · rw [hc₁] at hmul₁; rw [show q₂.card = N - 2 by omega, show N - (N - 2) = 2 by omega] at hmul₂
    rw [hc₁, show q₂.card = N - 2 by omega]; exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
  · rw [show q₁.card = N - 2 by omega, show N - (N - 2) = 2 by omega] at hmul₁; rw [hc₂] at hmul₂
    rw [show q₁.card = N - 2 by omega, hc₂]; exact four_mul_le_sq_pred_add_eight_pred hN (by omega)

private lemma four_mul_cutCount_le_of_one_outputs_two_inputs_undam {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    {θ : FullCyclePartition N} {q r₁ r₂ : Finset (Finset.univ : Finset (ZMod N))}
    (hO_eq : (θ.part.parts.filter fun p ↦ θ.mode p = .outputs) = {q})
    (hI_eq : (θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs) = {r₁, r₂})
    (h12 : r₁ ≠ r₂) (hq_part : q ∈ θ.part.parts) (hmq : θ.mode q = .outputs)
    (hr₁_part : r₁ ∈ θ.part.parts) (hm₁ : θ.mode r₁ ≠ .outputs)
    (hr₂_part : r₂ ∈ θ.part.parts) (hm₂ : θ.mode r₂ ≠ .outputs)
    (hq_dam0 : (q ∩ damagedSet N θ).card = 0)
    (hsumI : (r₁ ∩ damagedSet N θ).card + (r₂ ∩ damagedSet N θ).card = 3)
    (hm_in₁ : θ.mode r₁ = .inputs) : 4 * θ.cutCount ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  classical
  let I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  let O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  change O_parts = {q} at hO_eq; change I_parts = {r₁, r₂} at hI_eq
  have hd₁ := ne_outputs_dam_pos θ hr₁_part hm₁; have hd₂ := ne_outputs_dam_pos θ hr₂_part hm₂
  have hsum_all := sum_outputs_add_sum_nonOutputs_card θ
  change (∑ p ∈ O_parts, p.card) + (∑ p ∈ I_parts, p.card) = N at hsum_all
  rw [hO_eq, Finset.sum_singleton, hI_eq, Finset.sum_pair h12] at hsum_all
  rw [cutCount_eq_sum_outputs_add_nonOutputs θ]
  change 4 * ((∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
    (∑ p ∈ I_parts, p.card * (θ.cutSet p).card)) ≤ _
  rw [hO_eq, Finset.sum_singleton, hI_eq, Finset.sum_pair h12,
    card_cutSet_of_mode_ne_outputs θ hm₁, card_cutSet_of_mode_ne_outputs θ hm₂]
  by_cases hq_cut0 : θ.cutSet q = ∅
  · rw [hq_cut0, Finset.card_empty, mul_zero, zero_add]
    by_cases hd₁_1 : (r₁ ∩ damagedSet N θ).card = 1
    · rw [card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₁_part hm₁ hd₁_1, one_mul, add_comm]
      exact four_mul_prod_add_pred_le hN (by omega)
    · rw [card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₂_part hm₂ (by omega), one_mul]
      exact four_mul_prod_add_pred_le hN (by omega)
  · have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq_part hmq
      (Finset.nonempty_iff_ne_empty.2 hq_cut0) hq_dam0
    have hm_both₂ : θ.mode r₂ = .both := by
      cases hm₂' : θ.mode r₂
      · exfalso; apply hq_cut0; refine cutSet_outputs_eq_empty hmq fun s hsp hne ↦ ?_
        have hs_mem' : s ∈ I_parts := mem_nonOutputs_of_outputs_eq_singleton hO_eq hsp hne
        rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem'
        rcases hs_mem' with rfl | rfl <;> assumption
      · exact (hm₂ hm₂').elim
      · rfl
    have hJ_sub : inputsOnlyDamaged θ ⊆ r₁ ∩ damagedSet N θ := by
      intro z hz; obtain ⟨s, hs_part, hms, hzs, hz_dam⟩ := (mem_inputsOnlyDamaged_iff θ z).1 hz
      have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
      rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl
      · exact Finset.mem_inter.2 ⟨hzs, hz_dam⟩
      · rw [hm_both₂] at hms; cases hms
    have hd₁_ge2 : 2 ≤ (r₁ ∩ damagedSet N θ).card := le_trans h2J (Finset.card_le_card hJ_sub)
    have hc₂ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₂_part hm₂ (by omega)
    have hcut_sub : θ.cutSet q ⊆ r₂ := by
      intro z hz; obtain ⟨s, hsp, hne, hmi, hzs⟩ := (mem_cutSet_outputs_iff hmq z).1 hz
      have hs_mem' : s ∈ I_parts := mem_nonOutputs_of_outputs_eq_singleton hO_eq hsp hne
      rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem'
      rcases hs_mem' with rfl | rfl
      · exact (hmi hm_in₁).elim
      · exact hzs
    have hcut_le : (θ.cutSet q).card ≤ 1 := hc₂ ▸ Finset.card_le_card hcut_sub
    have hmul_q : (N - 1 - r₁.card) * (θ.cutSet q).card ≤ N - 1 - r₁.card := by
      simpa using Nat.mul_le_mul_left (N - 1 - r₁.card) hcut_le
    rw [hc₂] at hsum_all ⊢; rw [show q.card = N - 1 - r₁.card by omega]
    calc 4 * ((N - 1 - r₁.card) * (θ.cutSet q).card + (r₁.card * (N - r₁.card) + 1 * (N - 1)))
        ≤ 4 * ((N - 1 - r₁.card) + r₁.card * (N - r₁.card) + (N - 1)) := by omega
      _ ≤ (N - 1) ^ 2 + 8 * (N - 1) := four_mul_prod_add_two_pred_sub_le hN (by omega)

/-- Lemma `lem:d3`: for `8 ≤ N`, any partition of the full cycle damaging exactly `3` units
satisfies `4 * θ.cutCount ≤ (N - 1) ^ 2 + 8 * (N - 1)`. -/
theorem sysCutCount_of_damagedCount_three {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    (θ : InformationTheory.SystemPartition
      (Finset.univ : Finset (Finset.univ : Finset (ZMod N))))
    (hd : damagedCount N Finset.univ θ = 3) : 4 * θ.cutCount ≤ (N - 1) ^ 2 + 8 * (N - 1) := by
  classical
  let I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  let O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  have hdam_split : damagedCount N Finset.univ θ =
      (∑ p ∈ I_parts, (p ∩ damagedSet N θ).card) + (∑ q ∈ O_parts, (q ∩ damagedSet N θ).card) :=
    damagedCount_eq_sum_nonOutputs_add_outputs θ
  have hI_le : I_parts.card ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card :=
    nonOutputs_card_le_sum_damaged θ
  by_cases hO0 : O_parts.card = 0
  · refine four_mul_cutCount_le_of_forall_cutSet_eq_sdiff hN hd fun p hp ↦
      cutSet_eq_sdiff_of_mode_ne_outputs θ fun hmo ↦ ?_
    have : 0 < O_parts.card := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hmo⟩⟩; omega
  · by_cases hO1 : O_parts.card = 1
    · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.1 hO1
      obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 (hq_eq ▸ Finset.mem_singleton_self q)
      have hI_pos : 1 ≤ I_parts.card := by
        by_contra h0; have hI_emp : I_parts = ∅ := Finset.card_eq_zero.1 (by omega)
        have hparts_eq : O_parts.card + I_parts.card = θ.part.parts.card := by
          simpa only [Finset.card_eq_sum_ones] using Finset.sum_filter_add_sum_filter_not
            θ.part.parts (fun p ↦ θ.mode p = .outputs) (fun _ ↦ 1)
        have := θ.two_le_parts; omega
      have hsum_all : (∑ p ∈ O_parts, p.card) + (∑ p ∈ I_parts, p.card) = N :=
        sum_outputs_add_sum_nonOutputs_card θ
      have hcut_all : θ.cutCount = (∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
          (∑ p ∈ I_parts, p.card * (θ.cutSet p).card) := cutCount_eq_sum_outputs_add_nonOutputs θ
      by_cases hI2 : I_parts.card = 2
      · obtain ⟨r₁, r₂, h12, hI_eq⟩ := Finset.card_eq_two.1 hI2
        obtain ⟨hr₁_part, hm₁⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₁ ∈ I_parts)
        obtain ⟨hr₂_part, hm₂⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₂ ∈ I_parts)
        rw [hq_eq, Finset.sum_singleton, hI_eq, Finset.sum_pair h12] at hdam_split
        by_cases hq_dam0 : (q ∩ damagedSet N θ).card = 0
        · by_cases hm_in₁ : θ.mode r₁ = .inputs
          · exact four_mul_cutCount_le_of_one_outputs_two_inputs_undam hN hq_eq hI_eq h12
              hq_part hmq hr₁_part hm₁ hr₂_part hm₂ hq_dam0 (by omega) hm_in₁
          · have hm_in₂ : θ.mode r₂ = .inputs := by
              by_contra hm_in₂
              have hb₁ : θ.mode r₁ = .both := by cases hm₁' : θ.mode r₁ <;> simp_all
              have hb₂ : θ.mode r₂ = .both := by cases hm₂' : θ.mode r₂ <;> simp_all
              have hemp : inputsOnlyDamaged θ = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
                obtain ⟨s, hs_part, hms, _, _⟩ := (mem_inputsOnlyDamaged_iff θ w).1 hw
                have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
                rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem
                rcases hs_mem with rfl | rfl <;> simp_all
              obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hr₁_part
              have hne : r₁ ≠ q := fun h ↦ by rw [h, hmq] at hm₁; exact hm₁ rfl
              have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq_part hmq
                ⟨x, mem_cutSet_outputs_of_mem hmq hr₁_part hne (by rw [hb₁]; exact hx)⟩ hq_dam0
              rw [hemp, Finset.card_empty] at h2J; omega
            rw [Finset.pair_comm] at hI_eq
            exact four_mul_cutCount_le_of_one_outputs_two_inputs_undam hN hq_eq hI_eq h12.symm
              hq_part hmq hr₂_part hm₂ hr₁_part hm₁ hq_dam0 (by omega) hm_in₂
        · have hd₁ := ne_outputs_dam_pos θ hr₁_part hm₁
          have hd₂ := ne_outputs_dam_pos θ hr₂_part hm₂
          have hc₁ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₁_part hm₁ (by omega)
          have hc₂ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₂_part hm₂ (by omega)
          rw [hq_eq, Finset.sum_singleton, hI_eq, Finset.sum_pair h12, hc₁, hc₂] at hsum_all
          have hsub : θ.cutSet q ⊆ r₁ ∪ r₂ := by
            intro z hz; obtain ⟨s, hsp, hne, _, hzs⟩ := (mem_cutSet_outputs_iff hmq z).1 hz
            have hs_mem' : s ∈ I_parts := mem_nonOutputs_of_outputs_eq_singleton hq_eq hsp hne
            rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem'
            exact hs_mem'.elim (fun h1 ↦ Finset.mem_union_left _ (h1 ▸ hzs))
              (fun h2 ↦ Finset.mem_union_right _ (h2 ▸ hzs))
          have hcut_le : (θ.cutSet q).card ≤ 2 :=
            le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
          have hmul_q : (N - 2) * (θ.cutSet q).card ≤ 2 * (N - 2) := by
            rw [mul_comm 2]; exact Nat.mul_le_mul_left (N - 2) hcut_le
          rw [hcut_all, hq_eq, Finset.sum_singleton, hI_eq, Finset.sum_pair h12,
            card_cutSet_of_mode_ne_outputs θ hm₁, card_cutSet_of_mode_ne_outputs θ hm₂, hc₁, hc₂,
            show q.card = N - 2 by omega]
          exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
      · by_cases hI3 : I_parts.card = 3
        · obtain ⟨r₁, r₂, r₃, h12, h13, h23, hI_eq⟩ := Finset.card_eq_three.1 hI3
          obtain ⟨hr₁_part, hm₁⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₁ ∈ I_parts)
          obtain ⟨hr₂_part, hm₂⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₂ ∈ I_parts)
          obtain ⟨hr₃_part, hm₃⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₃ ∈ I_parts)
          have hnot1 : r₁ ∉ ({r₂, r₃} : Finset _) := by simp [h12, h13]
          rw [hq_eq, Finset.sum_singleton, hI_eq, Finset.sum_insert hnot1, Finset.sum_pair h23]
            at hdam_split
          have hd₁ := ne_outputs_dam_pos θ hr₁_part hm₁
          have hd₂ := ne_outputs_dam_pos θ hr₂_part hm₂
          have hd₃ := ne_outputs_dam_pos θ hr₃_part hm₃
          have hc₁ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₁_part hm₁ (by omega)
          have hc₂ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₂_part hm₂ (by omega)
          have hc₃ := card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr₃_part hm₃ (by omega)
          have hq_dam0 : (q ∩ damagedSet N θ).card = 0 := by omega
          have hcut_le1 : (θ.cutSet q).card ≤ 1 := by
            by_cases hcut0 : θ.cutSet q = ∅
            · rw [hcut0, Finset.card_empty]; omega
            · have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq_part hmq
                (Finset.nonempty_iff_ne_empty.2 hcut0) hq_dam0
              have hI_mem : ∀ s ∈ I_parts, ∀ z ∈ s, z ∈ r₁ ∪ (r₂ ∪ r₃) := by
                intro s hs z hzs; rw [hI_eq] at hs; simp only [Finset.mem_insert,
                  Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl <;> simp [hzs]
              have hunion_sub : θ.cutSet q ∪ inputsOnlyDamaged θ ⊆ r₁ ∪ (r₂ ∪ r₃) := by
                intro z hz; rcases Finset.mem_union.1 hz with hzc | hzJ
                · obtain ⟨s, hsp, hne, _, hzs⟩ := (mem_cutSet_outputs_iff hmq z).1 hzc
                  exact hI_mem s (mem_nonOutputs_of_outputs_eq_singleton hq_eq hsp hne) z hzs
                · obtain ⟨s, hs_part, hms, hzs, _⟩ := (mem_inputsOnlyDamaged_iff θ z).1 hzJ
                  exact hI_mem s (Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩) z hzs
              have hu_card := Finset.card_le_card hunion_sub
              rw [Finset.card_union_of_disjoint (disjoint_cutSet_inputsOnlyDamaged hmq)] at hu_card
              have h1 := Finset.card_union_le r₁ (r₂ ∪ r₃); have h2 := Finset.card_union_le r₂ r₃
              omega
          have hmul_q : (N - 3) * (θ.cutSet q).card ≤ N - 3 := by
            simpa using Nat.mul_le_mul_left (N - 3) hcut_le1
          rw [hq_eq, Finset.sum_singleton, hI_eq, Finset.sum_insert hnot1, Finset.sum_pair h23,
            hc₁, hc₂, hc₃] at hsum_all
          rw [hcut_all, hq_eq, Finset.sum_singleton, hI_eq, Finset.sum_insert hnot1,
            Finset.sum_pair h23, card_cutSet_of_mode_ne_outputs θ hm₁,
            card_cutSet_of_mode_ne_outputs θ hm₂, card_cutSet_of_mode_ne_outputs θ hm₃,
            hc₁, hc₂, hc₃, show q.card = N - 3 by omega]
          exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
        · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 (by omega : I_parts.card = 1)
          obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 (hr_eq ▸ Finset.mem_singleton_self r)
          rw [hq_eq, Finset.sum_singleton, hr_eq, Finset.sum_singleton] at hsum_all
          rw [hcut_all, hq_eq, Finset.sum_singleton, hr_eq, Finset.sum_singleton,
            card_cutSet_of_mode_ne_outputs θ hmr]
          cases hmr' : θ.mode r
          · have hq_cut0 : θ.cutSet q = ∅ := cutSet_outputs_eq_empty hmq fun s hsp hne ↦ by
              have hs_mem' : s ∈ I_parts := mem_nonOutputs_of_outputs_eq_singleton hq_eq hsp hne
              rw [hr_eq, Finset.mem_singleton] at hs_mem'; exact hs_mem' ▸ hmr'
            rw [hq_cut0, Finset.card_empty, mul_zero, zero_add, show N - r.card = q.card by omega]
            exact four_mul_prod_le_sq_pred_add_eight_pred hN (by omega)
          · exact (hmr hmr').elim
          · obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hr_part
            have hr_ne_q : r ≠ q := fun h ↦ by rw [h, hmq] at hmr'; cases hmr'
            have hq_dam1 : 1 ≤ (q ∩ damagedSet N θ).card := by
              by_contra h0
              have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged (by omega) hq_part hmq
                ⟨x, mem_cutSet_outputs_of_mem hmq hr_part hr_ne_q (by rw [hmr']; exact hx)⟩
                (by omega)
              have hJ0 : inputsOnlyDamaged θ = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
                obtain ⟨s, hs_part, hms, _, _⟩ := (mem_inputsOnlyDamaged_iff θ z).1 hz
                have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
                rw [hr_eq, Finset.mem_singleton] at hs_mem; subst hs_mem
                rw [hmr'] at hms; cases hms
              rw [hJ0, Finset.card_empty] at h2J; omega
            have hr_ge1 := ne_outputs_dam_pos θ hr_part hmr
            have hs_eq_r : ∀ (s), s ∈ θ.part.parts → s ≠ q → s = r := fun s hsp hne ↦ by
              have hs_mem' : s ∈ I_parts := mem_nonOutputs_of_outputs_eq_singleton hq_eq hsp hne
              exact Finset.mem_singleton.1 (hr_eq ▸ hs_mem')
            have hcut_q_eq : θ.cutSet q = r := by
              ext z; rw [mem_cutSet_outputs_iff hmq]
              exact ⟨fun ⟨s, hsp, hne, _, hzs⟩ ↦ hs_eq_r s hsp hne ▸ hzs,
                fun hzr ↦ ⟨r, hr_part, hr_ne_q, by rw [hmr']; decide, hzr⟩⟩
            have hcut_q_sdiff : θ.cutSet q = Finset.univ \ q := by
              rw [hcut_q_eq]; ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
              refine ⟨fun hzr hzq ↦ hr_ne_q (θ.part.eq_of_mem_parts hr_part hq_part hzr hzq),
                fun hzq ↦ ?_⟩
              obtain ⟨s, hs_part, hzs⟩ := exists_mem_parts θ z
              exact hs_eq_r s hs_part (fun h ↦ hzq (h ▸ hzs)) ▸ hzs
            rw [hq_eq, Finset.sum_singleton, hr_eq, Finset.sum_singleton] at hdam_split
            rw [hcut_q_eq]; by_cases hr_dam1 : (r ∩ damagedSet N θ).card = 1
            · rw [card_eq_one_of_ne_outputs_dam_eq_one (by omega) hr_part hmr hr_dam1]
              exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
            · have hc_q :=
                card_eq_one_of_blockDamaged_eq_one (by omega) hq_part hcut_q_sdiff (by omega)
              rw [hc_q, show N - r.card = 1 by omega]
              exact four_mul_le_sq_pred_add_eight_pred hN (by omega)
    · have hO2 : 2 ≤ O_parts.card := by omega
      by_cases hI0 : I_parts.card = 0
      · refine four_mul_cutCount_le_of_forall_cutSet_eq_sdiff hN hd fun p hp ↦
          cutSet_eq_sdiff_of_forall_outputs (fun r hr ↦ ?_) hp
        by_contra hm; have : 0 < I_parts.card := Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, hm⟩⟩
        omega
      · have hI1 : 1 ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card := by omega
        by_cases hO_dam0 : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0
        · exact (not_damagedCount_three_two_outputs_undamaged hN hd hO2 hO_dam0).elim
        · by_cases hO_dam1 : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 1
          · exact damagedCount_three_of_two_outputs_sum_outputs_eq_one hN hd hO2 hO_dam1
          · have hO_dam2 : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 2 := by omega
            exact damagedCount_three_of_two_outputs_sum_outputs_eq_two hN hd hO2 hO_dam2

/-! ### 2. Three-Arc Witness $\vartheta^*$ (`four_le_sysPhi_circNet`) -/

/-- First arc block $B_1$ of size $k = \lfloor(N+1)/3\rfloor$ (mode `.both`) in $\vartheta^*$. -/
def threeArcB₁ (N : ℕ) [NeZero N] : Finset (Finset.univ : Finset (ZMod N)) :=
  (arcAt N 0 ((N + 1) / 3)).image uUnit

/-- Second arc block $B_2$ of size $a = N - 2\lfloor(N+1)/3\rfloor$ (mode `.outputs`). -/
def threeArcB₂ (N : ℕ) [NeZero N] : Finset (Finset.univ : Finset (ZMod N)) :=
  (arcAt N (((N + 1) / 3 : ℕ) : ZMod N) (N - 2 * ((N + 1) / 3))).image uUnit

/-- Third arc block $B_3$ of size $k = \lfloor(N+1)/3\rfloor$ (mode `.inputs`) in $\vartheta^*$. -/
def threeArcB₃ (N : ℕ) [NeZero N] : Finset (Finset.univ : Finset (ZMod N)) :=
  (arcAt N ((N - (N + 1) / 3 : ℕ) : ZMod N) ((N + 1) / 3)).image uUnit

private lemma image_uUnit_arcAt_nonempty {N : ℕ} [NeZero N] (s : ZMod N) {L : ℕ} (hL : 1 ≤ L) :
    ((arcAt N s L).image uUnit).Nonempty :=
  ⟨uUnit s, Finset.mem_image.2 ⟨s, (mem_arcAt_iff _ _ _ _).2 ⟨0, by omega, by ring⟩, rfl⟩⟩

private lemma disjoint_image_uUnit_arcAt {N : ℕ} [NeZero N] {s₁ L₁ s₂ L₂ : ℕ}
    (h12 : s₁ + L₁ ≤ s₂) (h2N : s₂ + L₂ ≤ N) :
    Disjoint ((arcAt N (s₁ : ZMod N) L₁).image uUnit)
      ((arcAt N (s₂ : ZMod N) L₂).image uUnit) := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1 hz₁; obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_image.1 hz₂
  obtain ⟨m₁, hm₁, rfl⟩ := (mem_arcAt_iff _ _ _ _).1 hw₁
  obtain ⟨m₂, hm₂, rfl⟩ := (mem_arcAt_iff _ _ _ _).1 hw₂
  have hv : ((s₁ + m₁ : ℕ) : ZMod N) = ((s₂ + m₂ : ℕ) : ZMod N) := by
    have h' : (s₁ : ZMod N) + (m₁ : ZMod N) = (s₂ : ZMod N) + (m₂ : ZMod N) := by
      simpa only [uUnit_val] using (congrArg Subtype.val heq).symm
    simpa [Nat.cast_add] using h'
  have := mod_natCast_eq (N := N) (by omega) (by omega) hv; omega

private lemma threeArc_disjoint₁₂ {N : ℕ} [NeZero N] (hN : 8 ≤ N) :
    Disjoint (threeArcB₁ N) (threeArcB₂ N) := by
  rw [threeArcB₁, threeArcB₂, ← Nat.cast_zero]
  exact disjoint_image_uUnit_arcAt (N := N) (s₁ := 0) (L₁ := (N + 1) / 3)
    (s₂ := (N + 1) / 3) (L₂ := N - 2 * ((N + 1) / 3)) (by omega) (by omega)

private lemma threeArc_disjoint₁₃ {N : ℕ} [NeZero N] (hN : 8 ≤ N) :
    Disjoint (threeArcB₁ N) (threeArcB₃ N) := by
  rw [threeArcB₁, threeArcB₃, ← Nat.cast_zero]
  exact disjoint_image_uUnit_arcAt (N := N) (s₁ := 0) (L₁ := (N + 1) / 3)
    (s₂ := N - (N + 1) / 3) (L₂ := (N + 1) / 3) (by omega) (by omega)

private lemma threeArc_disjoint₂₃ {N : ℕ} [NeZero N] (hN : 8 ≤ N) :
    Disjoint (threeArcB₂ N) (threeArcB₃ N) :=
  disjoint_image_uUnit_arcAt (N := N) (s₁ := (N + 1) / 3) (L₁ := N - 2 * ((N + 1) / 3))
    (s₂ := N - (N + 1) / 3) (L₂ := (N + 1) / 3) (by omega) (by omega)

private lemma threeArc_cover {N : ℕ} [NeZero N] (hN : 8 ≤ N) :
    threeArcB₁ N ∪ threeArcB₂ N ∪ threeArcB₃ N = Finset.univ := by
  rw [threeArcB₁, threeArcB₂, threeArcB₃, ← Nat.cast_zero]
  ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  let k := (N + 1) / 3; have hv_lt : z.1.val < N := ZMod.val_lt z.1
  have hz_eq : uUnit (z.1.val : ZMod N) = z := Subtype.ext (by simp [uUnit_val])
  have hmem : ∀ (s L : ℕ), s ≤ z.1.val → z.1.val < s + L →
      z ∈ (arcAt N (s : ZMod N) L).image uUnit := fun s L hlo hhi ↦ hz_eq ▸ Finset.mem_image.2
    ⟨_, (mem_arcAt_iff _ _ _ _).2 ⟨z.1.val - s, by omega, by
      rw [← Nat.cast_add, Nat.add_sub_of_le hlo]⟩, rfl⟩
  by_cases h1 : z.1.val < k
  · exact Or.inl (Or.inl (hmem 0 k (by omega) (by omega)))
  · by_cases h2 : z.1.val < N - k
    · exact Or.inl (Or.inr (hmem k (N - 2 * k) (by omega) (by omega)))
    · exact Or.inr (hmem (N - k) k (by omega) (by omega))

/-- The three-arc witness partition $\vartheta^*$ of $\mathbb{Z}/N\mathbb{Z}$ into contiguous arcs
of sizes $k = \lfloor(N+1)/3\rfloor$, $a = N - 2\lfloor(N+1)/3\rfloor$, and
$k = \lfloor(N+1)/3\rfloor$ with modes `(.both, .outputs, .inputs)`. -/
def threeArcPartition (N : ℕ) [NeZero N] (hN : 8 ≤ N) :
    InformationTheory.SystemPartition
      (Finset.univ : Finset (Finset.univ : Finset (ZMod N))) :=
  InformationTheory.SystemPartition.ofThreeBlocks (S := Finset.univ)
    (image_uUnit_arcAt_nonempty 0 (by omega))
    (image_uUnit_arcAt_nonempty (((N + 1) / 3 : ℕ) : ZMod N) (by omega))
    (image_uUnit_arcAt_nonempty ((N - (N + 1) / 3 : ℕ) : ZMod N) (by omega))
    (threeArc_disjoint₁₂ hN) (threeArc_disjoint₁₃ hN) (threeArc_disjoint₂₃ hN)
    (threeArc_cover hN) .both .outputs .inputs

/-- Exact cut count $\mathcal{N}(\vartheta^*) = 3ak + 2k^2$ (`sysCutCount_threeArc`). -/
theorem sysCutCount_threeArcPartition_eq {N : ℕ} [NeZero N] (hN : 8 ≤ N) :
    (threeArcPartition N hN).cutCount =
      3 * (N - 2 * ((N + 1) / 3)) * ((N + 1) / 3) + 2 * ((N + 1) / 3) ^ 2 := by
  refine (InformationTheory.SystemPartition.cutCount_ofThreeBlocks_both_outputs_inputs
    (S := Finset.univ) (image_uUnit_arcAt_nonempty 0 (by omega))
    (image_uUnit_arcAt_nonempty (((N + 1) / 3 : ℕ) : ZMod N) (by omega))
    (image_uUnit_arcAt_nonempty ((N - (N + 1) / 3 : ℕ) : ZMod N) (by omega))
    (threeArc_disjoint₁₂ hN) (threeArc_disjoint₁₃ hN) (threeArc_disjoint₂₃ hN)
    (threeArc_cover hN)).trans ?_
  have hcard : ∀ (s : ZMod N) (L : ℕ), L ≤ N → ((arcAt N s L).image uUnit).card = L :=
    fun s L hL ↦ by rw [Finset.card_image_of_injective _ (uUnit_injective N), card_arcAt_of_le _ hL]
  change (threeArcB₁ N).card * ((threeArcB₂ N).card + (threeArcB₃ N).card) +
      (threeArcB₂ N).card * (threeArcB₁ N).card +
      (threeArcB₃ N).card * ((threeArcB₁ N).card + (threeArcB₂ N).card) = _
  rw [threeArcB₁, threeArcB₂, threeArcB₃, hcard _ _ (by omega), hcard _ _ (by omega),
    hcard _ _ (by omega)]; ring

private lemma card_arc_inter_damagedSet_le_two {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} {B : Finset (Finset.univ : Finset (ZMod N))}
    (hB_part : B ∈ θ.part.parts) (hB_cut : θ.cutSet B = Finset.univ \ B)
    {start L : ℕ} (_hL : L ≤ N) (hB_eq : B = (arcAt N (start : ZMod N) L).image uUnit) :
    (B ∩ damagedSet N θ).card ≤ 2 := by
  have hsub : B ∩ damagedSet N θ ⊆ ((Finset.range L).filter fun m : ℕ ↦ L ≤ m + 2).image
      (fun m : ℕ ↦ uUnit ((start + m : ℕ) : ZMod N)) := by
    intro z hz; obtain ⟨hzB, hz_dam⟩ := Finset.mem_inter.1 hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hB_eq ▸ hzB)
    obtain ⟨m, hm, rfl⟩ := (mem_arcAt_iff _ _ _ _).1 hw
    refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, ?_⟩,
      by simp [Nat.cast_add]⟩
    by_contra hlt2; obtain ⟨i, hi_eq, hi_cut⟩ :=
      (isDamaged_iff N Finset.univ θ _).1 ((mem_damagedSet_iff θ _).1 hz_dam)
    rw [InformationTheory.unitCutSet_def, θ.blockOf_eq_of_mem hB_part hzB, hB_cut,
      Finset.mem_sdiff] at hi_cut
    apply hi_cut.2; rw [hB_eq]
    rcases hi_eq with h1 | h2
    · exact ((Subtype.ext (by simp only [uUnit_val] at h1 ⊢; push_cast; linear_combination h1) :
        i = uUnit ((start : ZMod N) + ((m + 1 : ℕ) : ZMod N)))).symm ▸
        Finset.mem_image.2 ⟨_, (mem_arcAt_iff _ _ _ _).2 ⟨m + 1, by omega, rfl⟩, rfl⟩
    · exact ((Subtype.ext (by simp only [uUnit_val] at h2 ⊢; push_cast; linear_combination h2) :
        i = uUnit ((start : ZMod N) + ((m + 2 : ℕ) : ZMod N)))).symm ▸
        Finset.mem_image.2 ⟨_, (mem_arcAt_iff _ _ _ _).2 ⟨m + 2, by omega, rfl⟩, rfl⟩
  have hf_sub : (Finset.range L).filter (fun m : ℕ ↦ L ≤ m + 2) ⊆ ({L - 2, L - 1} : Finset ℕ) := by
    intro m hm; obtain ⟨hm_lt, hm_ge⟩ := Finset.mem_filter.1 hm
    rw [Finset.mem_range] at hm_lt; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le
    (le_trans (Finset.card_le_card hf_sub) (Finset.card_insert_le _ _)))

/-- The three-arc witness $\vartheta^*$ damages at most `4` units on $\mathbb{Z}/N\mathbb{Z}$. -/
theorem damagedCount_threeArcPartition_le_four {N : ℕ} [NeZero N] (hN : 8 ≤ N) :
    damagedCount N Finset.univ (threeArcPartition N hN) ≤ 4 := by
  let θ := threeArcPartition N hN; let k := (N + 1) / 3
  have hp_eq : θ.part.parts = {threeArcB₁ N, threeArcB₂ N, threeArcB₃ N} :=
    InformationTheory.SystemPartition.ofThreeBlocks_def _ _ _ _ _ _ _ _ _ _
  have hm₁ : θ.mode (threeArcB₁ N) = .both :=
    InformationTheory.SystemPartition.ofThreeBlocks_mode_first _ _ _ _ _ _ _ _ _ _
  have hm₂ : θ.mode (threeArcB₂ N) = .outputs :=
    InformationTheory.SystemPartition.ofThreeBlocks_mode_second _ _ _ _ _ _ _ _ _ _
  have hm₃ : θ.mode (threeArcB₃ N) = .inputs :=
    InformationTheory.SystemPartition.ofThreeBlocks_mode_third _ _ _ _ _ _ _ _ _ _
  have hdisj_ne : ∀ {A B : Finset (Finset.univ : Finset (ZMod N))},
      Disjoint A B → B.Nonempty → A ≠ B := fun hd ⟨x, hx⟩ h ↦ Finset.disjoint_left.1 (h ▸ hd) hx hx
  have hne₁₂ := hdisj_ne (threeArc_disjoint₁₂ hN) (θ.part.nonempty_of_mem_parts (hp_eq ▸ by simp))
  have hne₁₃ := hdisj_ne (threeArc_disjoint₁₃ hN) (θ.part.nonempty_of_mem_parts (hp_eq ▸ by simp))
  have hne₂₃ := hdisj_ne (threeArc_disjoint₂₃ hN) (θ.part.nonempty_of_mem_parts (hp_eq ▸ by simp))
  have hnot1 : threeArcB₁ N ∉ ({threeArcB₂ N, threeArcB₃ N} : Finset _) := by simp [hne₁₂, hne₁₃]
  have hcut₂ : θ.cutSet (threeArcB₂ N) = threeArcB₁ N := by
    have herase : θ.part.parts.erase (threeArcB₂ N) = {threeArcB₁ N, threeArcB₃ N} := by
      rw [hp_eq]; ext q; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hq2, h⟩ ↦ h.elim Or.inl fun h' ↦ h'.elim (fun h2 ↦ (hq2 h2).elim) Or.inr,
        fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hne₁₂, Or.inl h1⟩)
          (fun h3 ↦ ⟨h3 ▸ hne₂₃.symm, Or.inr (Or.inr h3)⟩)⟩
    rw [θ.cutSet_outputs hm₂, herase, Finset.biUnion_insert, Finset.singleton_biUnion, hm₁, hm₃,
      Finset.union_empty]
  have hdam₂ : (threeArcB₂ N ∩ damagedSet N θ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
    obtain ⟨hz₂, hz_dam⟩ := Finset.mem_inter.1 hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz₂
    obtain ⟨m, hm, rfl⟩ := (mem_arcAt_iff _ _ _ _).1 hw
    obtain ⟨i, hi_eq, hi_cut⟩ :=
      (isDamaged_iff N Finset.univ θ _).1 ((mem_damagedSet_iff θ _).1 hz_dam)
    rw [InformationTheory.unitCutSet_def, θ.blockOf_eq_of_mem (hp_eq ▸ by simp) hz₂, hcut₂]
      at hi_cut
    obtain ⟨w₁, hw₁, heq⟩ := Finset.mem_image.1 hi_cut
    obtain ⟨m₁, hm₁_lt, rfl⟩ := (mem_arcAt_iff _ _ _ _).1 hw₁
    have h_heq : (m₁ : ZMod N) = i.1 := by
      simpa only [uUnit_val, zero_add] using congrArg Subtype.val heq
    rcases hi_eq with h1 | h2
    · have hv : ((k + m + 1 : ℕ) : ZMod N) = (m₁ : ZMod N) := by
        simp only [uUnit_val] at h1; rw [← h_heq] at h1; dsimp [k] at h1 ⊢
        push_cast; linear_combination -h1
      have := mod_natCast_eq (N := N) (by omega) (by omega) hv; omega
    · have hv : ((k + m + 2 : ℕ) : ZMod N) = (m₁ : ZMod N) := by
        simp only [uUnit_val] at h2; rw [← h_heq] at h2; dsimp [k] at h2 ⊢
        push_cast; linear_combination -h2
      have := mod_natCast_eq (N := N) (by omega) (by omega) hv; omega
  have hdam₁ := card_arc_inter_damagedSet_le_two (hp_eq ▸ by simp) (θ.cutSet_both hm₁) (start := 0)
    (by omega : k ≤ N) (by simp [threeArcB₁, k])
  have hdam₃ := card_arc_inter_damagedSet_le_two (hp_eq ▸ by simp) (θ.cutSet_inputs hm₃)
    (start := N - k) (by omega : k ≤ N) (by simp [threeArcB₃, k])
  rw [damagedCount_eq_sum_blocks, hp_eq, Finset.sum_insert hnot1, Finset.sum_pair hne₂₃]
  change (threeArcB₁ N ∩ damagedSet N θ).card +
      ((threeArcB₂ N ∩ damagedSet N θ).card + (threeArcB₃ N ∩ damagedSet N θ).card) ≤ 4; omega

private lemma one_le_damagedCount_of_pos_cutCount {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} (_hpos : 0 < θ.cutCount) : 1 ≤ damagedCount N Finset.univ θ := by
  have hblock_le : ∀ p ∈ θ.part.parts, (p ∩ damagedSet N θ).card ≤ damagedCount N Finset.univ θ :=
    fun p hp ↦ (damagedCount_eq_sum_blocks N θ) ▸
      Finset.single_le_sum (f := fun s ↦ (s ∩ damagedSet N θ).card) (fun _ _ ↦ Nat.zero_le _) hp
  by_cases hallO : ∀ p ∈ θ.part.parts, θ.mode p = .outputs
  · obtain ⟨p₀, hp₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) θ.two_le_parts)
    exact le_trans (one_le_blockDamaged_of_cutSet_eq_sdiff θ hp₀
      (cutSet_eq_sdiff_of_forall_outputs hallO hp₀)) (hblock_le p₀ hp₀)
  · push Not at hallO; obtain ⟨p₀, hp₀, hm₀⟩ := hallO
    exact le_trans (ne_outputs_dam_pos θ hp₀ hm₀) (hblock_le p₀ hp₀)

private lemma threeArc_floors {N : ℕ} (hN : 8 ≤ N) :
    let C := 3 * (N - 2 * ((N + 1) / 3)) * ((N + 1) / 3) + 2 * ((N + 1) / 3) ^ 2
    0 < C ∧ 4 * (N - 1) < C ∧ N ^ 2 < 2 * C ∧ (N - 1) ^ 2 + 8 * (N - 1) < 3 * C := by
  intro C; have hk_lo : 3 * ((N + 1) / 3) ≤ N + 1 := Nat.mul_div_le (N + 1) 3
  have hk_hi : N + 1 ≤ 3 * ((N + 1) / 3) + 2 := by omega
  have hk_ge3 : 3 ≤ (N + 1) / 3 := by omega
  have h2k_le : 2 * ((N + 1) / 3) ≤ N := by omega
  have hpos_a : 1 ≤ N - 2 * ((N + 1) / 3) := by omega
  refine ⟨by positivity, ?_⟩
  dsimp only [C]; zify [show 1 ≤ N by omega, h2k_le] at hk_lo hk_hi hk_ge3 ⊢
  set k : ℤ := ((N : ℤ) + 1) / 3; set r : ℤ := (N : ℤ) - (3 * k - 1)
  have hr0 : 0 ≤ r := by dsimp only [r]; omega
  have hsq : 0 ≤ (k - 3) ^ 2 := sq_nonneg (k - 3)
  refine ⟨?_, ?_, ?_⟩
  · linarith [hsq, mul_nonneg hr0 (by omega : 0 ≤ 3 * k - 4),
      show 3 * ((N : ℤ) - 2 * k) * k + 2 * k ^ 2 - 4 * ((N : ℤ) - 1) =
        5 * (k - 3) ^ 2 + 15 * (k - 3) + 8 + r * (3 * k - 4) by dsimp [r]; ring]
  · linarith [hsq, mul_nonneg hr0 (by omega : 0 ≤ 2 - r),
      show 2 * (3 * ((N : ℤ) - 2 * k) * k + 2 * k ^ 2) - (N : ℤ) ^ 2 =
        (k - 3) ^ 2 + 6 * (k - 3) + 8 + r * (2 - r) by dsimp [r]; ring]
  · linarith [hsq, mul_nonneg hr0 (by omega : 0 ≤ 3 * k - 4 - r),
      show 3 * (3 * ((N : ℤ) - 2 * k) * k + 2 * k ^ 2) -
        (((N : ℤ) - 1) ^ 2 + 8 * ((N : ℤ) - 1)) =
        6 * (k - 3) ^ 2 + 15 * (k - 3) + 3 + r * (3 * k - 4 - r) by dsimp [r]; ring]

/-- Full-cycle lower bound (`four_le_sysPhi_circNet`): for $N \ge 8$ with $3 \nmid N$,
$\varphi_s(\mathscr{A}_N, s) \ge 4$. -/
theorem four_le_sysPhi_circNet {N : ℕ} [NeZero N] (h3 : ¬ (3 ∣ N)) (hN : 8 ≤ N) (u s : State N) :
    4 ≤ InformationTheory.sysPhi (circNet N) u Finset.univ s := by
  have hcard2 : 2 ≤ (Finset.univ : Finset (ZMod N)).card := by
    rw [Finset.card_univ, ZMod.card]; omega
  refine InformationTheory.four_le_sysPhi_of_floors (circNet N) u hcard2 s
    (damagedCount N Finset.univ) (fun θ _ ↦ sysPhiPart_circNet_univ N (by omega) h3 u s θ) ?_
  obtain ⟨hC_pos, hfloor1, hfloor2, hfloor3⟩ := threeArc_floors hN
  have hcutw := sysCutCount_threeArcPartition_eq hN
  have hdamw_le := damagedCount_threeArcPartition_le_four hN
  refine ⟨threeArcPartition N hN, hcutw ▸ hC_pos, fun θ hθ_pos hdam_le3 ↦ ?_⟩
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 (hcutw ▸ hC_pos)) (Nat.cast_pos.2 hθ_pos)]
  have hdam1_ge := one_le_damagedCount_of_pos_cutCount hθ_pos
  suffices damagedCount N Finset.univ (threeArcPartition N hN) * θ.cutCount <
      damagedCount N Finset.univ θ * (threeArcPartition N hN).cutCount by exact_mod_cast this
  by_cases hd1 : damagedCount N Finset.univ θ = 1
  · rw [hd1, sysCutCount_eq_of_damagedCount_one (by omega) θ hd1, hcutw, one_mul]; nlinarith
  · by_cases hd2 : damagedCount N Finset.univ θ = 2
    · rw [hd2]; rcases sysCutCount_of_damagedCount_two (by omega) θ hd2 with hc2 | hc2 <;>
        (rw [hcutw] at *; nlinarith)
    · have hd3 : damagedCount N Finset.univ θ = 3 := by omega
      rw [hd3, hcutw]; have := sysCutCount_of_damagedCount_three hN θ hd3; nlinarith

/-! ### 3. Shielded Witness (`lem:shield`) and Crude Competitor Bound (`lem:crude`) -/

/-- Backward cyclic arc $\{d - T, d - T + 1, \dots, d - 1\} \subseteq \mathbb{Z}/N\mathbb{Z}$. -/
def shieldArc (N : ℕ) (d : ZMod N) (T : ℕ) : Finset (ZMod N) := arcAt N (d - (T : ZMod N)) T

/-- Trace of `shieldArc N d T` on the candidate subsystem `S`. -/
def shieldBlock (N : ℕ) (S : Finset (ZMod N)) (d : ZMod N) (T : ℕ) : Finset S :=
  Finset.univ.filter fun j : S ↦ j.1 ∈ shieldArc N d T

@[simp] private lemma mem_shieldBlock_iff (N : ℕ) (S : Finset (ZMod N)) (d : ZMod N) (T : ℕ)
    (j : S) : j ∈ shieldBlock N S d T ↔ j.1 ∈ shieldArc N d T := by simp [shieldBlock]

private lemma shieldArc_succ {N : ℕ} (d : ZMod N) (T : ℕ) :
    shieldArc N d (T + 1) = insert (d - ((T + 1 : ℕ) : ZMod N)) (shieldArc N d T) := by
  ext z; simp only [shieldArc, mem_arcAt_iff, Finset.mem_insert]
  refine ⟨fun ⟨m, hm, hmeq⟩ ↦ ?_,
    fun h ↦ h.elim (fun h0 ↦ ⟨0, Nat.zero_lt_succ T, by rw [h0]; push_cast; ring⟩)
      (fun ⟨m, hm, hmeq⟩ ↦ ⟨m + 1, by omega, by rw [← hmeq]; push_cast; ring⟩)⟩
  rcases m with _ | m'
  · exact Or.inl (by rw [← hmeq]; push_cast; ring)
  · refine Or.inr ⟨m', by omega, ?_⟩; rw [← hmeq]; push_cast; ring

private lemma shieldBlock_card_le {N : ℕ} (S : Finset (ZMod N)) (d : ZMod N) {T : ℕ}
    (hT : T ≤ N) : (shieldBlock N S d T).card ≤ T := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  refine le_trans (Finset.card_le_card (t := shieldArc N d T) fun z hz ↦ ?_)
    (le_of_eq (card_arcAt_of_le _ hT))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz; exact (mem_shieldBlock_iff N S d T j).1 hj

private lemma shieldBlock_card_succ_le {N : ℕ} (S : Finset (ZMod N)) (d : ZMod N) (T : ℕ) :
    (shieldBlock N S d (T + 1)).card ≤ (shieldBlock N S d T).card + 1 := by
  by_cases hm : d - ((T + 1 : ℕ) : ZMod N) ∈ S
  · refine le_trans (Finset.card_le_card fun j hj ↦ ?_)
      (Finset.card_insert_le (⟨d - ((T + 1 : ℕ) : ZMod N), hm⟩ : S) (shieldBlock N S d T))
    simp only [mem_shieldBlock_iff, shieldArc_succ, Finset.mem_insert] at hj ⊢
    exact hj.elim (fun h1 ↦ Or.inl (Subtype.ext h1)) Or.inr
  · rw [show shieldBlock N S d (T + 1) = shieldBlock N S d T by
      ext j; simp only [mem_shieldBlock_iff, shieldArc_succ, Finset.mem_insert]
      exact ⟨fun h ↦ h.resolve_left fun h1 ↦ hm (h1 ▸ j.2), Or.inr⟩]; omega

private lemma shieldBlock_card_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {S : Finset (ZMod N)} {d : ZMod N} (hd_not : d ∉ S) :
    (shieldBlock N S d (N - 1)).card = S.card := by
  have harc : shieldArc N d (N - 1) = Finset.univ \ {d} := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rw [Finset.mem_sdiff, Finset.mem_singleton]; refine ⟨Finset.mem_univ _, fun hzd ↦ ?_⟩
      subst hzd; obtain ⟨m, hm, hmeq⟩ := (mem_arcAt_iff _ _ _ _).1 hz
      have := mod_natCast_eq (N := N) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega), ZMod.natCast_self] at hmeq ⊢; linear_combination hmeq :
          (m : ZMod N) = ((N - 1 : ℕ) : ZMod N)); omega
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
        Finset.card_singleton, shieldArc, card_arcAt_of_le _ (by omega)]
  rw [show shieldBlock N S d (N - 1) = Finset.univ by
    ext j; simp only [mem_shieldBlock_iff, harc, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true]; exact fun hjd ↦ hd_not (hjd ▸ j.2),
    Finset.card_univ, Fintype.card_coe]

/-- The shielded two-block partition of `S` induced by `shieldArc N d T` (`lem:shield`). -/
def shieldPartition {N : ℕ} (S : Finset (ZMod N)) (d : ZMod N) (T : ℕ)
    (hPne : (shieldBlock N S d T).Nonempty)
    (hPcne : (Finset.univ \ shieldBlock N S d T).Nonempty) :
    InformationTheory.SystemPartition (Finset.univ : Finset S) :=
  InformationTheory.SystemPartition.ofTwoBlocks
    (Finset.subset_univ (shieldBlock N S d T)) hPne hPcne .inputs .outputs

private lemma unitCutSet_shield_left {N : ℕ} {S : Finset (ZMod N)} {d : ZMod N} {T : ℕ}
    {hPne : (shieldBlock N S d T).Nonempty} {hPcne : (Finset.univ \ shieldBlock N S d T).Nonempty}
    {j : S} (hjP : j ∈ shieldBlock N S d T) :
    InformationTheory.unitCutSet (shieldPartition S d T hPne hPcne) j =
      Finset.univ \ shieldBlock N S d T := by
  let θ := shieldPartition S d T hPne hPcne
  have hp_eq := InformationTheory.SystemPartition.ofTwoBlocks_def
    (Finset.subset_univ (shieldBlock N S d T)) hPne hPcne .inputs .outputs
  rw [InformationTheory.unitCutSet_def,
    θ.blockOf_eq_of_mem (by dsimp only [θ, shieldPartition]; rw [hp_eq]; simp) hjP,
    θ.cutSet_inputs (InformationTheory.SystemPartition.ofTwoBlocks_mode_left _ _ _ _ _)]

private lemma unitCutSet_shield_right {N : ℕ} {S : Finset (ZMod N)} {d : ZMod N} {T : ℕ}
    {hPne : (shieldBlock N S d T).Nonempty} {hPcne : (Finset.univ \ shieldBlock N S d T).Nonempty}
    {j : S} (hj_notP : j ∉ shieldBlock N S d T) :
    InformationTheory.unitCutSet (shieldPartition S d T hPne hPcne) j = ∅ := by
  let θ := shieldPartition S d T hPne hPcne
  have hp_eq := InformationTheory.SystemPartition.ofTwoBlocks_def
    (Finset.subset_univ (shieldBlock N S d T)) hPne hPcne .inputs .outputs
  have hne_P : shieldBlock N S d T ≠ Finset.univ \ shieldBlock N S d T := fun h ↦ by
    obtain ⟨x, hx⟩ := hPne; exact (Finset.mem_sdiff.1 (h ▸ hx)).2 hx
  rw [InformationTheory.unitCutSet_def,
    θ.blockOf_eq_of_mem (by dsimp only [θ, shieldPartition]; rw [hp_eq]; simp)
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj_notP⟩),
    θ.cutSet_outputs (InformationTheory.SystemPartition.ofTwoBlocks_mode_right _ _ _ _ _)]
  dsimp only [θ, shieldPartition]
  rw [hp_eq, Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.2 hne_P.symm),
    Finset.singleton_biUnion, InformationTheory.SystemPartition.ofTwoBlocks_mode_left]

/-- Lemma `lem:shield` (upper bound): for $N \ge 3$, $d \notin S$ with $d - 1 \in S$, and
$1 \le T \le N - 2$, the shielded partition damages at most one unit of `S`. -/
theorem damagedCount_shield_le_one {N : ℕ} (_hN : 3 ≤ N)
    {S : Finset (ZMod N)} {d : ZMod N} (hd_not : d ∉ S) (hd1 : d - 1 ∈ S)
    {T : ℕ} (hT1 : 1 ≤ T) (_hT2 : T ≤ N - 2) (hPne : (shieldBlock N S d T).Nonempty)
    (hPcne : (Finset.univ \ shieldBlock N S d T).Nonempty) :
    damagedCount N S (shieldPartition S d T hPne hPcne) ≤ 1 := by
  have hsub : Finset.univ.filter (isDamaged N S (shieldPartition S d T hPne hPcne)) ⊆
      ({⟨d - 1, hd1⟩} : Finset S) := by
    intro j hj; obtain ⟨i, hi_eq, hi_cut⟩ := (isDamaged_iff N S _ j).1 (Finset.mem_filter.1 hj).2
    have hjP : j ∈ shieldBlock N S d T := by
      by_contra hj_notP; rw [unitCutSet_shield_right hj_notP] at hi_cut
      exact Finset.notMem_empty _ hi_cut
    rw [unitCutSet_shield_left hjP, Finset.mem_sdiff] at hi_cut
    obtain ⟨m, hm, hmj⟩ := (mem_arcAt_iff _ _ _ _).1 ((mem_shieldBlock_iff N S d T j).1 hjP)
    rw [Finset.mem_singleton]; apply Subtype.ext; by_cases hm_last : m = T - 1
    · rw [← hmj, hm_last, Nat.cast_sub hT1]; push_cast; ring
    · exfalso; apply hi_cut.2; rw [mem_shieldBlock_iff]
      rcases hi_eq with h1 | h2
      · rw [h1, ← hmj]; refine (mem_arcAt_iff _ _ _ _).2 ⟨m + 1, by omega, ?_⟩; push_cast; ring
      · by_cases hm_prev : m + 2 = T
        · exact (hd_not ((by rw [h2, ← hmj, ← hm_prev]; push_cast; ring : i.1 = d) ▸ i.2)).elim
        · rw [h2, ← hmj]; refine (mem_arcAt_iff _ _ _ _).2 ⟨m + 2, by omega, ?_⟩; push_cast; ring
  rw [damagedCount_def]; exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Lemma `lem:shield` (exact equality): when additionally $d + 1 \in S$, the shielded partition
damages unit `d - 1` and hence has damage count equal to `1` (`damagedCountOn_shield`). -/
theorem damagedCount_shield_eq_one {N : ℕ} (hN : 3 ≤ N)
    {S : Finset (ZMod N)} {d : ZMod N} (hd_not : d ∉ S) (hd1 : d - 1 ∈ S) (hd_succ : d + 1 ∈ S)
    {T : ℕ} (hT1 : 1 ≤ T) (hT2 : T ≤ N - 2) (hPne : (shieldBlock N S d T).Nonempty)
    (hPcne : (Finset.univ \ shieldBlock N S d T).Nonempty) :
    damagedCount N S (shieldPartition S d T hPne hPcne) = 1 := by
  refine le_antisymm (damagedCount_shield_le_one hN hd_not hd1 hT1 hT2 hPne hPcne) ?_
  have hj₀P : (⟨d - 1, hd1⟩ : S) ∈ shieldBlock N S d T := by
    rw [mem_shieldBlock_iff]; refine (mem_arcAt_iff _ _ _ _).2 ⟨T - 1, by omega, ?_⟩
    rw [Nat.cast_sub hT1]; push_cast; ring
  have hi₀_notP : (⟨d + 1, hd_succ⟩ : S) ∉ shieldBlock N S d T := by
    rw [mem_shieldBlock_iff]; intro hmem; obtain ⟨m, hm, hmeq⟩ := (mem_arcAt_iff _ _ _ _).1 hmem
    have := mod_natCast_eq (N := N) (by omega) (by omega)
      (by dsimp at hmeq; push_cast; linear_combination -hmeq :
        ((T + 1 : ℕ) : ZMod N) = (m : ZMod N)); omega
  rw [damagedCount_def]; refine Finset.card_pos.2 ⟨⟨d - 1, hd1⟩, Finset.mem_filter.2
    ⟨Finset.mem_univ _, (isDamaged_iff N S _ _).2 ⟨⟨d + 1, hd_succ⟩, Or.inr (by dsimp; ring), ?_⟩⟩⟩
  rw [unitCutSet_shield_left hj₀P, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hi₀_notP⟩

/-- Lemma `lem:crude`: on every proper subsystem $S \subsetneq \mathbb{Z}/N\mathbb{Z}$
($N \ge 3$), $\varphi_s(S, s) < 4$ (`sysPhi_circNet_lt_four`). -/
theorem sysPhi_circNet_sub_lt_four {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {S : Finset (ZMod N)} (hS_ne : S ≠ Finset.univ) (u s : State N) :
    InformationTheory.sysPhi (circNet N) u S s < 4 := by
  by_cases hS1 : S.card ≤ 1
  · rw [InformationTheory.sysPhi_eq_zero_of_card_le_one (circNet N) u hS1 s]; norm_num
  · have hS2 : 2 ≤ S.card := by omega
    obtain ⟨d₀, hd₀_not⟩ : ∃ d₀ : ZMod N, d₀ ∉ S := by
      by_contra hall; push Not at hall; exact hS_ne (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have hex_d : ∃ k : ℕ, d₀ - ((k + 1 : ℕ) : ZMod N) ∈ S := ⟨(d₀ - j₀ - 1).val, by
      rwa [show d₀ - (((d₀ - j₀ - 1).val + 1 : ℕ) : ZMod N) = j₀ by
        push_cast; rw [ZMod.natCast_zmod_val]; ring]⟩
    let K := Nat.find hex_d; let d := d₀ - (K : ZMod N)
    have hd_not : d ∉ S := by
      rcases hK : K with _ | K'
      · simpa [d, hK] using hd₀_not
      · dsimp only [d]; rw [hK]; exact Nat.find_min hex_d (by omega : K' < Nat.find hex_d)
    have hd1 : d - 1 ∈ S := by
      rw [show d - 1 = d₀ - ((K + 1 : ℕ) : ZMod N) by dsimp [d]; push_cast; ring]
      exact Nat.find_spec hex_d
    have hex_T : ∃ T : ℕ, S.card / 2 ≤ (shieldBlock N S d T).card :=
      ⟨N - 1, by rw [shieldBlock_card_sub_one hN hd_not]; omega⟩
    let T := Nat.find hex_T
    have hT_ge : S.card / 2 ≤ (shieldBlock N S d T).card := Nat.find_spec hex_T
    have hT_pos : 1 ≤ T := by
      by_contra h0; have := shieldBlock_card_le S d (Nat.zero_le N)
      rw [show T = 0 by omega] at hT_ge; omega
    have hT_card : (shieldBlock N S d T).card = S.card / 2 := by
      have hprev := Nat.lt_of_not_ge (Nat.find_min hex_T (by omega : T - 1 < T))
      have := shieldBlock_card_succ_le S d (T - 1); rw [Nat.sub_add_cancel hT_pos] at this; omega
    have hT_le2 : T ≤ N - 2 := by
      by_contra hgt; have := Nat.lt_of_not_ge (Nat.find_min hex_T (by omega : N - 2 < T))
      have hstep := shieldBlock_card_succ_le S d (N - 2)
      rw [show N - 2 + 1 = N - 1 by omega, shieldBlock_card_sub_one hN hd_not] at hstep; omega
    let P := shieldBlock N S d T
    have hPc_card : (Finset.univ \ P).card = S.card - S.card / 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_coe]
      dsimp only [P]; omega
    have hPne : P.Nonempty := Finset.card_pos.1 (by dsimp only [P]; omega)
    have hPcne : (Finset.univ \ P).Nonempty := Finset.card_pos.1 (by omega)
    let θ := shieldPartition S d T hPne hPcne
    have hcut_eq : θ.cutCount = (S.card / 2) * (S.card - S.card / 2) :=
      (InformationTheory.SystemPartition.cutCount_ofTwoBlocks_inputs_outputs
        (Finset.subset_univ P) hPne hPcne).trans (by rw [hT_card, hPc_card])
    have hcut_pos : 0 < θ.cutCount := by rw [hcut_eq]; exact Nat.mul_pos (by omega) (by omega)
    have hpart_le : InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ
        (fun j ↦ s j.1) ≤ 1 :=
      le_trans (sysPhiPart_circNet_sub_le_damagedCount N (by omega) S u s θ)
        (by exact_mod_cast damagedCount_shield_le_one hN hd_not hd1 hT_pos hT_le2 hPne hPcne)
    have hdiv : 2 * (S.card / 2) ≤ S.card ∧ S.card ≤ 2 * (S.card / 2) + 1 := by omega
    have hnat_lt : S.card * (S.card - 1) < 4 * θ.cutCount := by
      rw [hcut_eq]; zify [show 1 ≤ S.card by omega, show S.card / 2 ≤ S.card by omega] at hdiv ⊢
      nlinarith
    have hreal_lt : (S.card : ℝ) * ((S.card : ℝ) - 1) < 4 * (θ.cutCount : ℝ) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ S.card)] using
        (Nat.cast_lt.2 hnat_lt : ((S.card * (S.card - 1) : ℕ) : ℝ) < ((4 * θ.cutCount : ℕ) : ℝ))
    have hnonneg : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ S.card)))
    have hmul_le := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpart_le (by positivity : (0 : ℝ) ≤ (θ.cutCount : ℝ))) hnonneg
    rw [mul_one_div] at hmul_le
    exact lt_of_le_of_lt
      (le_trans (InformationTheory.sysPhi_le_of_witness (circNet N) u hS2 s θ hcut_pos) hmul_le)
      ((div_lt_iff₀ (Nat.cast_pos.2 hcut_pos)).2 hreal_lt)

/-! ### 4. Main Exclusion Theorem (`thm:exclusion`) -/

/-- Main Exclusion Theorem (`thm:exclusion`, `isComplex_circNet_univ`): for every $N \ge 8$ with
$3 \nmid N$, every background `u`, and every state `s`, the full cycle $\mathbb{Z}/N\mathbb{Z}$
is a complex of $\mathscr{A}_N$. -/
theorem isComplex_circNet_univ {N : ℕ} [NeZero N] (h3 : ¬ (3 ∣ N)) (hN : 8 ≤ N) (u s : State N) :
    InformationTheory.IsComplex (circNet N) u Finset.univ Finset.univ s := by
  rw [InformationTheory.IsComplex_iff]
  exact ⟨Finset.Subset.refl _, Finset.univ_nonempty, fun S' _ _ hne _ ↦
    lt_of_lt_of_le (sysPhi_circNet_sub_lt_four (by omega) hne u s)
      (four_le_sysPhi_circNet h3 hN u s)⟩

end Papers.arxiv_2610_02219

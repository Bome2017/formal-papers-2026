module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.LonelyBasic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry, Stabilizer Transitivity, and Uniform Extension for `Lonely` (`PPA`)

This module formalizes the permutation-group symmetry action of `Perm (Fin (2 * N + 1))` on
`Lonely_N`, the consistency characterization (`lonely_consistentOn_iff`), canonical smaller-endpoint
pair sets (`lonelyLowSet`), stabilizer transitivity on strata (`exists_stab_perm_lonely`), and
Condition (2c) (`lonely_uniformExtension`) for Section 4.4 (`arxiv_1.tex:769-846`).
-/

public section

namespace Papers.arxiv_2606_04697

/-! ### Symmetry Action of `Perm (Fin (2 * N + 1))` -/

/-- Action of `σ : Perm (Fin (2 * N + 1))` on `lonelyInst N` inputs by simultaneous vertex
relabeling. -/
def lonelyActInput {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1))) :
    (lonelyInst N).Input ≃ (lonelyInst N).Input where
  toFun x i := (x (σ.symm i)).map σ
  invFun y i := (y (σ i)).map σ.symm
  left_inv x := by funext i; simp [Option.map_map]
  right_inv y := by funext i; simp [Option.map_map]

/-- Action of `σ : Perm (Fin (2 * N + 1))` on `lonelyInst N` partial assignments. -/
def lonelyActPA {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1))) :
    (lonelyInst N).PA ≃ (lonelyInst N).PA where
  toFun ρ i := (ρ (σ.symm i)).map (Option.map σ)
  invFun ρ i := (ρ (σ i)).map (Option.map σ.symm)
  left_inv ρ := by
    funext i
    cases h : ρ i with
    | none => simp [h]
    | some a => cases a <;> simp [h]
  right_inv ρ := by
    funext i
    cases h : ρ i with
    | none => simp [h]
    | some a => cases a <;> simp [h]

theorem lonelyActInput_hard_iff {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1)))
    (x : (lonelyInst N).Input) :
    lonelyActInput σ x ∈ lonelyHard N ↔ x ∈ lonelyHard N := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin (2 * N + 1))) (y : (lonelyInst N).Input),
      y ∈ lonelyHard N → lonelyActInput τ y ∈ lonelyHard N := by
    intro τ y hy
    refine ⟨⟨fun i j ↦ ?_, fun i hEq ↦ ?_⟩, ?_⟩
    · simp only [lonelyActInput, Equiv.coe_fn_mk, Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨τ.symm i, by simpa [Equiv.symm_apply_apply] using (hy.1.1 (τ.symm i) a).mp ha,
          τ.apply_symm_apply i⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨τ.symm j, by simpa [Equiv.symm_apply_apply] using (hy.1.1 (τ.symm j) a).mp ha,
          τ.apply_symm_apply j⟩
    · simp only [lonelyActInput, Equiv.coe_fn_mk, Option.map_eq_some_iff] at hEq
      obtain ⟨a, ha, hτa⟩ := hEq
      have ha' : a = τ.symm i := by rw [← hτa, Equiv.symm_apply_apply]
      exact hy.1.2 (τ.symm i) (ha' ▸ ha)
    · obtain ⟨i₀, hi₀, huniq⟩ := hy.2
      refine ⟨τ i₀, by simp [lonelyActInput, hi₀], fun j hj ↦ ?_⟩
      simp only [lonelyActInput, Equiv.coe_fn_mk, Option.map_eq_none_iff] at hj
      have hEq := huniq (τ.symm j) hj
      rw [← hEq, Equiv.apply_symm_apply]
  refine ⟨fun h ↦ ?_, hfwd σ x⟩
  have hback := hfwd σ.symm (lonelyActInput σ x) h
  have hinv : lonelyActInput σ.symm (lonelyActInput σ x) = x := by
    funext i; simp [lonelyActInput, Option.map_map]
  rwa [hinv] at hback

theorem lonelyAct_extends_iff {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1)))
    (x : (lonelyInst N).Input) (ρ : (lonelyInst N).PA) :
    PartialAssignment.Extends (lonelyActInput σ x) (lonelyActPA σ ρ) ↔
      PartialAssignment.Extends x ρ := by
  simp only [PartialAssignment.extends_iff, lonelyActInput, lonelyActPA, Equiv.coe_fn_mk]
  constructor
  · intro h i a hρi
    have h1 := h (σ i) (a.map σ) (by simp [hρi])
    simp only [Equiv.symm_apply_apply] at h1
    exact Option.map_injective σ.injective h1
  · intro h i a hρi
    cases hρ : ρ (σ.symm i) with
    | none => simp [hρ] at hρi
    | some b =>
      simp only [hρ, Option.map_some, Option.some.injEq] at hρi
      rw [h (σ.symm i) b hρ, hρi]

theorem lonelyAct_extendsPA_iff {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1)))
    (κ τ : (lonelyInst N).PA) :
    PartialAssignment.ExtendsPA (lonelyActPA σ κ) (lonelyActPA σ τ) ↔
      PartialAssignment.ExtendsPA κ τ := by
  simp only [PartialAssignment.extendsPA_iff, lonelyActPA, Equiv.coe_fn_mk]
  constructor
  · intro h i a hτi
    have h1 := h (σ i) (a.map σ) (by simp [hτi])
    simp only [Equiv.symm_apply_apply] at h1
    cases hκ : κ i with
    | none => simp [hκ] at h1
    | some b =>
      simp only [hκ, Option.map_some, Option.some.injEq] at h1
      rw [Option.map_injective σ.injective h1]
  · intro h i a hτi
    cases hτ : τ (σ.symm i) with
    | none => simp [hτ] at hτi
    | some b =>
      simp only [hτ, Option.map_some, Option.some.injEq] at hτi
      rw [h (σ.symm i) b hτ, Option.map_some, hτi]

theorem lonelyAct_consistentOn_iff {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1)))
    (κ τ : (lonelyInst N).PA) :
    PartialAssignment.ConsistentOn (lonelyHard N) (lonelyActPA σ κ) (lonelyActPA σ τ) ↔
      PartialAssignment.ConsistentOn (lonelyHard N) κ τ := by
  rw [PartialAssignment.consistentOn_iff, PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨x, hxHard, hxk, hxt⟩
    refine ⟨(lonelyActInput σ).symm x, ?_, ?_, ?_⟩
    · rw [← lonelyActInput_hard_iff σ]; simpa using hxHard
    · rw [← lonelyAct_extends_iff σ]; simpa using hxk
    · rw [← lonelyAct_extends_iff σ]; simpa using hxt
  · rintro ⟨x, hxHard, hxk, hxt⟩
    exact ⟨lonelyActInput σ x, (lonelyActInput_hard_iff σ x).mpr hxHard,
      (lonelyAct_extends_iff σ x κ).mpr hxk, (lonelyAct_extends_iff σ x τ).mpr hxt⟩

theorem lonelyActPA_support {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1))) (ρ : (lonelyInst N).PA) :
    (lonelyActPA σ ρ).support = ρ.support.map σ.toEmbedding := by
  ext i
  simp only [PartialAssignment.mem_support_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    lonelyActPA, Equiv.coe_fn_mk]
  constructor
  · intro hne
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    cases hρ : ρ (σ.symm i) with
    | none => simp [hρ] at hne
    | some _ => simp
  · rintro ⟨j, hj, rfl⟩
    simp only [Equiv.symm_apply_apply]
    cases hρj : ρ j with
    | none => simp [hρj] at hj
    | some _ => simp

theorem lonelyActPA_size {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1))) (ρ : (lonelyInst N).PA) :
    (lonelyActPA σ ρ).size = ρ.size := by
  rw [PartialAssignment.size_eq_card_support, PartialAssignment.size_eq_card_support,
    lonelyActPA_support, Finset.card_map]

theorem lonelyActPA_fullPair_iff {N : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1)))
    (ρ : (lonelyInst N).PA) :
    IsLonelyFullPair N (lonelyActPA σ ρ) ↔ IsLonelyFullPair N ρ := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin (2 * N + 1))) (μ : (lonelyInst N).PA),
      IsLonelyFullPair N μ → IsLonelyFullPair N (lonelyActPA τ μ) := fun τ μ hμ ↦ by
    refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
    · simp only [lonelyActPA, Equiv.coe_fn_mk] at hnone
      cases h : μ (τ.symm i) with
      | none => simp [h] at hnone
      | some a =>
        cases a with
        | none => exact hμ.1 (τ.symm i) h
        | some k => simp [h] at hnone
    · simp only [lonelyActPA, Equiv.coe_fn_mk] at hself
      cases h : μ (τ.symm i) with
      | none => simp [h] at hself
      | some a =>
        cases a with
        | none => simp [h] at hself
        | some k =>
          simp only [h, Option.map_some, Option.some.injEq] at hself
          have hk : k = τ.symm i := by rw [← hself, Equiv.symm_apply_apply]
          exact hμ.2.1 (τ.symm i) (hk ▸ h)
    · have hpair : ∀ u v, lonelyActPA τ μ u = some (some v) →
          lonelyActPA τ μ v = some (some u) := fun u v huv ↦ by
        simp only [lonelyActPA, Equiv.coe_fn_mk] at huv ⊢
        cases h : μ (τ.symm u) with
        | none => simp [h] at huv
        | some a =>
          cases a with
          | none => simp [h] at huv
          | some k =>
            simp only [h, Option.map_some, Option.some.injEq] at huv
            have hk : k = τ.symm v := by rw [← huv, Equiv.symm_apply_apply]
            have h2 := (hμ.2.2 (τ.symm u) (τ.symm v)).mp (hk ▸ h)
            simp [h2]
      exact ⟨hpair i j, hpair j i⟩
  refine ⟨fun h ↦ ?_, hfwd σ ρ⟩
  have hback := hfwd σ.symm (lonelyActPA σ ρ) h
  have hinv : lonelyActPA σ.symm (lonelyActPA σ ρ) = ρ := by
    funext i
    cases hρ : ρ i with
    | none => simp [lonelyActPA, hρ]
    | some a => cases a <;> simp [lonelyActPA, hρ]
  rwa [hinv] at hback

theorem lonelyActPA_mem_lonelyP_iff {N m : ℕ} (σ : Equiv.Perm (Fin (2 * N + 1)))
    (ρ : (lonelyInst N).PA) :
    lonelyActPA σ ρ ∈ lonelyP N m ↔ ρ ∈ lonelyP N m := by
  rw [mem_lonelyP_iff, mem_lonelyP_iff, lonelyActPA_fullPair_iff, lonelyActPA_size]

/-- Characterization of consistency on `lonelyHard N` between two full-pair partial assignments:
they are consistent on `lonelyHard N` iff they agree on every common coordinate! -/
theorem lonely_consistentOn_iff {N : ℕ} {κ τ : (lonelyInst N).PA}
    (hκ : IsLonelyFullPair N κ) (hτ : IsLonelyFullPair N τ) :
    PartialAssignment.ConsistentOn (lonelyHard N) κ τ ↔
      ∀ i a b, κ i = some a → τ i = some b → a = b := by
  rw [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨x, _, hxk, hxt⟩ i a b h1 h2
    exact (PartialAssignment.extends_iff.mp hxk i a h1).symm.trans
      (PartialAssignment.extends_iff.mp hxt i b h2)
  · intro hagree
    let ρ := PartialAssignment.union κ τ
    have hρ : IsLonelyFullPair N ρ := by
      refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
      · simp only [ρ, PartialAssignment.union_apply] at hnone
        cases hκi : κ i with
        | none => simp only [hκi, Option.none_or] at hnone; exact hτ.1 i hnone
        | some a => simp only [hκi, Option.some_or] at hnone; exact hκ.1 i (hnone ▸ hκi)
      · simp only [ρ, PartialAssignment.union_apply] at hself
        cases hκi : κ i with
        | none => simp only [hκi, Option.none_or] at hself; exact hτ.2.1 i hself
        | some a => simp only [hκi, Option.some_or] at hself; exact hκ.2.1 i (hself ▸ hκi)
      · have hfwd : ∀ u v, ρ u = some (some v) → ρ v = some (some u) := fun u v huv ↦ by
          simp only [ρ, PartialAssignment.union_apply] at huv ⊢
          cases hκu : κ u with
          | some a =>
            simp only [hκu, Option.some_or] at huv
            have hκv : κ v = some (some u) := (hκ.2.2 u v).mp (huv ▸ hκu)
            simp [hκv]
          | none =>
            simp only [hκu, Option.none_or] at huv
            have hτv : τ v = some (some u) := (hτ.2.2 u v).mp huv
            cases hκv : κ v with
            | none => simp [hτv]
            | some b =>
              have hb : b = some u := hagree v b (some u) hκv hτv
              have hκu' : κ u = some (some v) := (hκ.2.2 v u).mp (hb ▸ hκv)
              rw [hκu] at hκu'; cases hκu'
        exact ⟨hfwd i j, hfwd j i⟩
    obtain ⟨x, hxHard, hxρ⟩ := lonely_exists_hard_extends hρ
    refine ⟨x, hxHard, PartialAssignment.extends_of_extendsPA hxρ
      (PartialAssignment.extendsPA_union_left κ τ), ?_⟩
    rw [PartialAssignment.extends_iff]
    intro i a hτi
    cases hκi : κ i with
    | none =>
      exact PartialAssignment.extends_iff.mp hxρ i a
        (by simp [ρ, PartialAssignment.union_apply, hκi, hτi])
    | some b =>
      have hba : b = a := hagree i b a hκi hτi
      exact PartialAssignment.extends_iff.mp hxρ i a
        (by simp [ρ, PartialAssignment.union_apply, hκi, hba])

/-- Canonical smaller-endpoint set of a `Lonely_N` partial assignment: vertices `i` paired with
some `j > i`. -/
def lonelyLowSet {N : ℕ} (ρ : (lonelyInst N).PA) : Finset (Fin (2 * N + 1)) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin (2 * N + 1), ρ i = some (some j) ∧ i.val < j.val

theorem mem_lonelyLowSet_iff {N : ℕ} {ρ : (lonelyInst N).PA} {i : Fin (2 * N + 1)} :
    i ∈ lonelyLowSet ρ ↔ ∃ j : Fin (2 * N + 1), ρ i = some (some j) ∧ i.val < j.val := by
  simp [lonelyLowSet]

theorem card_lonelyLowSet {N : ℕ} {ρ : (lonelyInst N).PA} (hρ : IsLonelyFullPair N ρ) :
    2 * (lonelyLowSet ρ).card = ρ.size := by
  classical
  let L := lonelyLowSet ρ
  let R := Finset.univ.filter fun i : Fin (2 * N + 1) ↦
    ∃ j : Fin (2 * N + 1), ρ i = some (some j) ∧ j.val < i.val
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨j₁, hρ₁, hlt₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨j₂, hρ₂, hlt₂⟩ := (Finset.mem_filter.mp h2).2
    have hEq := Option.some.inj (Option.some.inj (hρ₁.symm.trans hρ₂))
    subst hEq
    omega
  have hunion : L ∪ R = ρ.support := by
    ext i
    simp only [L, R, lonelyLowSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      PartialAssignment.mem_support_iff]
    constructor
    · rintro (⟨j, h, _⟩ | ⟨j, h, _⟩) <;> simp [h]
    · intro hne
      cases hρi : ρ i with
      | none => simp [hρi] at hne
      | some a =>
        cases a with
        | none => exact False.elim (hρ.1 i hρi)
        | some j =>
          have hji : j ≠ i := fun h ↦ hρ.2.1 i (h ▸ hρi)
          rcases lt_or_gt_of_ne (fun h ↦ hji (Fin.ext h.symm)) with hlt | hlt
          · exact Or.inl ⟨j, rfl, hlt⟩
          · exact Or.inr ⟨j, rfl, hlt⟩
  have hcardLR : L.card = R.card := by
    let p : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i ↦ ((ρ i).getD none).getD i
    refine Finset.card_bij (fun i _ ↦ p i) (fun i hi ↦ ?_) (fun i₁ h₁ i₂ h₂ heq ↦ ?_)
      (fun j hj ↦ ?_)
    · obtain ⟨j, hρi, hlt⟩ := (Finset.mem_filter.mp hi).2
      have hpi : p i = j := by simp [p, hρi]
      rw [hpi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (hρ.2.2 i j).mp hρi, hlt⟩
    · obtain ⟨j₁, hρ₁, _⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨j₂, hρ₂, _⟩ := (Finset.mem_filter.mp h₂).2
      have hp1 : p i₁ = j₁ := by simp [p, hρ₁]
      have hp2 : p i₂ = j₂ := by simp [p, hρ₂]
      rw [hp1, hp2] at heq
      subst heq
      exact Option.some.inj (Option.some.inj
        (((hρ.2.2 i₁ j₁).mp hρ₁).symm.trans ((hρ.2.2 i₂ j₁).mp hρ₂)))
    · obtain ⟨i, hρj, hlt⟩ := (Finset.mem_filter.mp hj).2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, (hρ.2.2 j i).mp hρj, hlt⟩, ?_⟩
      simp [p, (hρ.2.2 j i).mp hρj]
  rw [PartialAssignment.size_eq_card_support, ← hunion, Finset.card_union_of_disjoint hdisj,
    hcardLR]
  omega

/-- Any bijection `eL : lonelyLowSet ρ₁ ≃ lonelyLowSet ρ₂` between canonical smaller-endpoint sets
of full-pair partial assignments extends to a vertex permutation mapping `ρ₁` to `ρ₂`. -/
theorem exists_perm_map_lonely_of_lowEquiv {N : ℕ}
    {ρ₁ ρ₂ : (lonelyInst N).PA}
    (h₁ : IsLonelyFullPair N ρ₁) (h₂ : IsLonelyFullPair N ρ₂)
    (eL : lonelyLowSet ρ₁ ≃ lonelyLowSet ρ₂) :
    ∃ σ : Equiv.Perm (Fin (2 * N + 1)),
      (∀ i (hi : i ∈ lonelyLowSet ρ₁), σ i = (eL ⟨i, hi⟩).val) ∧
      lonelyActPA σ ρ₁ = ρ₂ := by
  classical
  let partner (ρ : (lonelyInst N).PA) (i : Fin (2 * N + 1)) : Fin (2 * N + 1) :=
    ((ρ i).getD none).getD i
  let splitSupp (ρ : (lonelyInst N).PA) (hρ : IsLonelyFullPair N ρ) :
      ρ.support ≃ lonelyLowSet ρ × Bool :=
    { toFun := fun i ↦
        if hi : i.val ∈ lonelyLowSet ρ then (⟨i.val, hi⟩, false)
        else
          have hp : partner ρ i.val ∈ lonelyLowSet ρ := by
            cases hρi : ρ i.val with
            | none =>
              have := PartialAssignment.mem_support_iff.mp i.property
              simp [hρi] at this
            | some a =>
              cases a with
              | none => exact False.elim (hρ.1 i.val hρi)
              | some j =>
                have hji : j ≠ i.val := fun h ↦ hρ.2.1 i.val (h ▸ hρi)
                have hlt : j.val < i.val.val := by
                  rcases lt_or_gt_of_ne (fun h ↦ hji (Fin.ext h.symm)) with h | h
                  · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hρi, h⟩))
                  · exact h
                have hpi : partner ρ i.val = j := by simp [partner, hρi]
                rw [hpi]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.val, (hρ.2.2 i.val j).mp hρi, hlt⟩
          (⟨partner ρ i.val, hp⟩, true)
      invFun := fun p ↦
        if p.2 then
          ⟨partner ρ p.1.val, by
            obtain ⟨j, hρi, _⟩ := (Finset.mem_filter.mp p.1.property).2
            have hp : partner ρ p.1.val = j := by simp [partner, hρi]
            rw [hp, PartialAssignment.mem_support_iff, (hρ.2.2 p.1.val j).mp hρi]
            simp⟩
        else
          ⟨p.1.val, by
            obtain ⟨j, hρi, _⟩ := (Finset.mem_filter.mp p.1.property).2
            rw [PartialAssignment.mem_support_iff, hρi]; simp⟩
      left_inv := fun i ↦ by
        apply Subtype.ext
        dsimp only
        by_cases hi : i.val ∈ lonelyLowSet ρ
        · simp [hi]
        · simp only [hi, ↓reduceDIte, ↓reduceIte]
          cases hρi : ρ i.val with
          | none =>
            have := PartialAssignment.mem_support_iff.mp i.property
            simp [hρi] at this
          | some a =>
            cases a with
            | none => exact False.elim (hρ.1 i.val hρi)
            | some j =>
              have hp1 : partner ρ i.val = j := by simp [partner, hρi]
              have hρj : ρ j = some (some i.val) := (hρ.2.2 i.val j).mp hρi
              simp [hp1, partner, hρj]
      right_inv := fun ⟨a, b⟩ ↦ by
        cases b with
        | false =>
          dsimp only
          simp [a.property]
        | true =>
          dsimp only
          obtain ⟨j, hρa, hlt⟩ := (Finset.mem_filter.mp a.property).2
          have hpa : partner ρ a.val = j := by simp [partner, hρa]
          have hρj : ρ j = some (some a.val) := (hρ.2.2 a.val j).mp hρa
          have hjnot : j ∉ lonelyLowSet ρ := fun hm ↦ by
            obtain ⟨k, hρk, hlt'⟩ := (Finset.mem_filter.mp hm).2
            have hEq := Option.some.inj (Option.some.inj (hρj.symm.trans hρk))
            subst hEq
            omega
          simp only [↓reduceIte, hpa, hjnot, ↓reduceDIte]
          refine Prod.ext (Subtype.ext ?_) rfl
          simp [partner, hρj] }
  let eS : ρ₁.support ≃ ρ₂.support :=
    ((splitSupp ρ₁ h₁).trans (Equiv.prodCongr eL (Equiv.refl Bool))).trans (splitSupp ρ₂ h₂).symm
  obtain ⟨σ, hσ⟩ := exists_perm_extending_equiv eS
  have hσ_low : ∀ i (hi : i ∈ lonelyLowSet ρ₁), σ i = (eL ⟨i, hi⟩).val := fun i hi ↦ by
    obtain ⟨j, hρi, _⟩ := (Finset.mem_filter.mp hi).2
    have hiS : i ∈ ρ₁.support := PartialAssignment.mem_support_iff.mpr (by simp [hρi])
    rw [hσ i hiS]
    simp [eS, splitSupp, hi]
  have hσ_high : ∀ i (hi : i ∈ lonelyLowSet ρ₁),
      σ (partner ρ₁ i) = partner ρ₂ (eL ⟨i, hi⟩).val := fun i hi ↦ by
    obtain ⟨j, hρi, hlt⟩ := (Finset.mem_filter.mp hi).2
    have hpi : partner ρ₁ i = j := by simp [partner, hρi]
    have hρj : ρ₁ j = some (some i) := (h₁.2.2 i j).mp hρi
    have hjS : j ∈ ρ₁.support := PartialAssignment.mem_support_iff.mpr (by simp [hρj])
    have hjnot : j ∉ lonelyLowSet ρ₁ := fun hm ↦ by
      obtain ⟨k, hρk, hlt'⟩ := (Finset.mem_filter.mp hm).2
      have hEq := Option.some.inj (Option.some.inj (hρj.symm.trans hρk))
      subst hEq
      omega
    rw [hpi, hσ j hjS]
    have hsp : splitSupp ρ₁ h₁ ⟨j, hjS⟩ = (⟨i, hi⟩, true) := by
      dsimp only [splitSupp, Equiv.coe_fn_mk]
      simp only [hjnot, ↓reduceDIte]
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [partner, hρj]
    dsimp only [eS, Equiv.trans_apply]
    rw [hsp]
    simp [splitSupp]
  refine ⟨σ, hσ_low, ?_⟩
  funext u
  by_cases hu : u ∈ ρ₂.support
  · let a := eS.symm ⟨u, hu⟩
    have hσa : σ a.val = u := by rw [hσ a.val a.property]; simp [a]
    have hsymm : σ.symm u = a.val := by rw [← hσa, Equiv.symm_apply_apply]
    simp only [lonelyActPA, Equiv.coe_fn_mk, hsymm]
    by_cases haL : a.val ∈ lonelyLowSet ρ₁
    · obtain ⟨j, hρa, _⟩ := (Finset.mem_filter.mp haL).2
      have hpa : partner ρ₁ a.val = j := by simp [partner, hρa]
      have hu_eq : u = (eL ⟨a.val, haL⟩).val := hσa.symm.trans (hσ_low a.val haL)
      obtain ⟨j₂, hρ₂u, _⟩ := (Finset.mem_filter.mp (eL ⟨a.val, haL⟩).property).2
      have hp2 : partner ρ₂ (eL ⟨a.val, haL⟩).val = j₂ := by simp [partner, hρ₂u]
      have hσj : σ j = j₂ := by rw [← hpa, hσ_high a.val haL, hp2]
      rw [hρa, Option.map_some, Option.map_some, hσj, hu_eq, hρ₂u]
    · cases hρa : ρ₁ a.val with
      | none =>
        have := PartialAssignment.mem_support_iff.mp a.property
        simp [hρa] at this
      | some v =>
        cases v with
        | none => exact False.elim (h₁.1 a.val hρa)
        | some i =>
          have hρi : ρ₁ i = some (some a.val) := (h₁.2.2 a.val i).mp hρa
          have hiL : i ∈ lonelyLowSet ρ₁ := by
            have hne : i ≠ a.val := fun h ↦ h₁.2.1 a.val (h ▸ hρa)
            rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val, hρi, hlt⟩
            · exact False.elim (haL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hρa, hlt⟩))
          have hpi : partner ρ₁ i = a.val := by simp [partner, hρi]
          have hu_eq : u = partner ρ₂ (eL ⟨i, hiL⟩).val := by
            rw [← hσa, ← hpi, hσ_high i hiL]
          obtain ⟨j₂, hρ₂e, _⟩ := (Finset.mem_filter.mp (eL ⟨i, hiL⟩).property).2
          have hp2 : partner ρ₂ (eL ⟨i, hiL⟩).val = j₂ := by simp [partner, hρ₂e]
          have hρ₂u : ρ₂ u = some (some (eL ⟨i, hiL⟩).val) := by
            rw [hu_eq, hp2]
            exact (h₂.2.2 _ j₂).mp hρ₂e
          rw [Option.map_some, Option.map_some, hσ_low i hiL, hρ₂u]
  · have hnot : σ.symm u ∉ ρ₁.support := fun hm ↦ by
      have hin : σ (σ.symm u) ∈ ρ₂.support := by
        rw [hσ (σ.symm u) hm]; exact (eS ⟨σ.symm u, hm⟩).property
      rw [Equiv.apply_symm_apply] at hin
      exact hu hin
    have h1n : ρ₁ (σ.symm u) = none :=
      Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
    have h2n : ρ₂ u = none :=
      Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
    simp [lonelyActPA, h1n, h2n]

/-- For two consistent full-pair partial assignments `κ` and `τ`, the support intersection has
even cardinality `2 * (lonelyLowSet κ ∩ lonelyLowSet τ).card`. -/
theorem lonely_inter_low_card {N : ℕ} {κ τ : (lonelyInst N).PA}
    (hκp : IsLonelyFullPair N κ) (hτp : IsLonelyFullPair N τ)
    (hc : PartialAssignment.ConsistentOn (lonelyHard N) κ τ) :
    2 * (lonelyLowSet κ ∩ lonelyLowSet τ).card = (κ.support ∩ τ.support).card := by
  classical
  have hagree := (lonely_consistentOn_iff hκp hτp).mp hc
  let μ : (lonelyInst N).PA := fun i ↦ if i ∈ κ.support ∩ τ.support then κ i else none
  have hμ_full : IsLonelyFullPair N μ := by
    refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
    · simp only [μ] at hnone; split_ifs at hnone with h; exact hκp.1 i hnone
    · simp only [μ] at hself; split_ifs at hself with h; exact hκp.2.1 i hself
    · have hfwd : ∀ u v, μ u = some (some v) → μ v = some (some u) := fun u v huv ↦ by
        simp only [μ] at huv ⊢
        split_ifs at huv with hu
        have hκv : κ v = some (some u) := (hκp.2.2 u v).mp huv
        have hτu : τ u = some (some v) := by
          cases h : τ u with
          | none =>
            have := PartialAssignment.mem_support_iff.mp (Finset.mem_inter.mp hu).2
            simp [h] at this
          | some b => rw [← hagree u (some v) b huv h]
        have hτv : τ v = some (some u) := (hτp.2.2 u v).mp hτu
        have hv : v ∈ κ.support ∩ τ.support := Finset.mem_inter.mpr
          ⟨PartialAssignment.mem_support_iff.mpr (by simp [hκv]),
           PartialAssignment.mem_support_iff.mpr (by simp [hτv])⟩
        simp only [hv, ↓reduceIte, hκv]
      exact ⟨hfwd i j, hfwd j i⟩
  have hμ_supp : μ.support = κ.support ∩ τ.support := by
    ext i
    by_cases h : i ∈ κ.support ∩ τ.support
    · have h1 : (κ i).isSome = true :=
        PartialAssignment.mem_support_iff.mp (Finset.mem_inter.mp h).1
      simp only [PartialAssignment.mem_support_iff, μ, h, ↓reduceIte, h1]
    · simp only [PartialAssignment.mem_support_iff, μ, h, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true]
  have hμ_low : lonelyLowSet μ = lonelyLowSet κ ∩ lonelyLowSet τ := by
    ext i
    rw [Finset.mem_inter, mem_lonelyLowSet_iff, mem_lonelyLowSet_iff, mem_lonelyLowSet_iff]
    constructor
    · rintro ⟨j, hEq, hlt⟩
      simp only [μ] at hEq
      split_ifs at hEq with hi
      have hτi : τ i = some (some j) := by
        cases h : τ i with
        | none =>
          have := PartialAssignment.mem_support_iff.mp (Finset.mem_inter.mp hi).2
          simp [h] at this
        | some b => rw [← hagree i (some j) b hEq h]
      exact ⟨⟨j, hEq, hlt⟩, ⟨j, hτi, hlt⟩⟩
    · rintro ⟨⟨j₁, hκi, hlt₁⟩, ⟨j₂, hτi, _⟩⟩
      have hi : i ∈ κ.support ∩ τ.support := Finset.mem_inter.mpr
        ⟨PartialAssignment.mem_support_iff.mpr (by simp [hκi]),
         PartialAssignment.mem_support_iff.mpr (by simp [hτi])⟩
      exact ⟨j₁, by simp only [μ, hi, ↓reduceIte, hκi], hlt₁⟩
  rw [← hμ_low, card_lonelyLowSet hμ_full, PartialAssignment.size_eq_card_support, hμ_supp]

/-- Stabilizer transitivity on strata for `Lonely_N`: given `τ ∈ lonelyP N r` and two
`κ₁, κ₂ ∈ lonelyP N k` consistent with `τ` on `lonelyHard N` sharing the same support overlap
size `2 * c`, there exists `σ : Perm (Fin (2 * N + 1))` fixing `τ` and mapping `κ₁` to `κ₂`. -/
theorem exists_stab_perm_lonely {N r k c : ℕ}
    {τ κ₁ κ₂ : (lonelyInst N).PA}
    (hτ : τ ∈ lonelyP N r) (hκ₁ : κ₁ ∈ lonelyP N k) (hκ₂ : κ₂ ∈ lonelyP N k)
    (hc₁ : PartialAssignment.ConsistentOn (lonelyHard N) κ₁ τ)
    (hc₂ : PartialAssignment.ConsistentOn (lonelyHard N) κ₂ τ)
    (hl₁ : (κ₁.support ∩ τ.support).card = 2 * c)
    (hl₂ : (κ₂.support ∩ τ.support).card = 2 * c) :
    ∃ σ : Equiv.Perm (Fin (2 * N + 1)),
      lonelyActPA σ τ = τ ∧ lonelyActPA σ κ₁ = κ₂ := by
  classical
  have hτp := (mem_lonelyP_iff.mp hτ).1
  have hκ₁p := (mem_lonelyP_iff.mp hκ₁).1
  have hκ₂p := (mem_lonelyP_iff.mp hκ₂).1
  have hagree₁ := (lonely_consistentOn_iff hκ₁p hτp).mp hc₁
  have hagree₂ := (lonely_consistentOn_iff hκ₂p hτp).mp hc₂
  set ρ₁ := PartialAssignment.union τ κ₁
  set ρ₂ := PartialAssignment.union τ κ₂
  have hunion_props : ∀ (κ : (lonelyInst N).PA) (hκp : IsLonelyFullPair N κ),
      (∀ i a b, κ i = some a → τ i = some b → a = b) →
      IsLonelyFullPair N (PartialAssignment.union τ κ) ∧
      lonelyLowSet (PartialAssignment.union τ κ) = lonelyLowSet τ ∪ lonelyLowSet κ := by
    intro κ hκp hagree
    have hfull : IsLonelyFullPair N (PartialAssignment.union τ κ) := by
      refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
      · simp only [PartialAssignment.union_apply] at hnone
        cases hτi : τ i with
        | none => simp only [hτi, Option.none_or] at hnone; exact hκp.1 i hnone
        | some a => simp only [hτi, Option.some_or] at hnone; exact hτp.1 i (hnone ▸ hτi)
      · simp only [PartialAssignment.union_apply] at hself
        cases hτi : τ i with
        | none => simp only [hτi, Option.none_or] at hself; exact hκp.2.1 i hself
        | some a => simp only [hτi, Option.some_or] at hself; exact hτp.2.1 i (hself ▸ hτi)
      · have hfwd : ∀ u v, PartialAssignment.union τ κ u = some (some v) →
            PartialAssignment.union τ κ v = some (some u) := fun u v huv ↦ by
          simp only [PartialAssignment.union_apply] at huv ⊢
          cases hτu : τ u with
          | some a =>
            simp only [hτu, Option.some_or] at huv
            have hτv := (hτp.2.2 u v).mp (huv ▸ hτu)
            simp [hτv]
          | none =>
            simp only [hτu, Option.none_or] at huv
            have hκv := (hκp.2.2 u v).mp huv
            cases hτv : τ v with
            | none => simp [hκv]
            | some b =>
              have hb : some u = b := hagree v (some u) b hκv hτv
              have hτu' := (hτp.2.2 v u).mp (hb ▸ hτv)
              rw [hτu] at hτu'; cases hτu'
        exact ⟨hfwd i j, hfwd j i⟩
    have hlow_union :
        lonelyLowSet (PartialAssignment.union τ κ) = lonelyLowSet τ ∪ lonelyLowSet κ := by
      ext i
      rw [Finset.mem_union, mem_lonelyLowSet_iff, mem_lonelyLowSet_iff, mem_lonelyLowSet_iff]
      simp only [PartialAssignment.union_apply]
      constructor
      · rintro ⟨j, hEq, hlt⟩
        cases hτi : τ i with
        | none =>
          simp only [hτi, Option.none_or] at hEq
          exact Or.inr ⟨j, hEq, hlt⟩
        | some a =>
          simp only [hτi, Option.some_or] at hEq
          exact Or.inl ⟨j, hEq, hlt⟩
      · rintro (⟨j, hτi, hlt⟩ | ⟨j, hκi, hlt⟩)
        · exact ⟨j, by simp [hτi], hlt⟩
        · cases hτi : τ i with
          | none => exact ⟨j, by simp [hκi], hlt⟩
          | some a =>
            have ha := hagree i (some j) a hκi hτi
            exact ⟨j, by simp [ha], hlt⟩
    exact ⟨hfull, hlow_union⟩
  obtain ⟨hρ₁_full, hρ₁_low⟩ := hunion_props κ₁ hκ₁p hagree₁
  obtain ⟨hρ₂_full, hρ₂_low⟩ := hunion_props κ₂ hκ₂p hagree₂
  have h2c₁ := lonely_inter_low_card hκ₁p hτp hc₁
  have h2c₂ := lonely_inter_low_card hκ₂p hτp hc₂
  -- Biject `lonelyLowSet ρ₁ = L(τ) ∪ L(κ₁)` onto `lonelyLowSet ρ₂ = L(τ) ∪ L(κ₂)` preserving
  -- `L(τ)` and mapping `L(κ₁) → L(κ₂)`.
  let C₁ := lonelyLowSet κ₁ ∩ lonelyLowSet τ
  let C₂ := lonelyLowSet κ₂ ∩ lonelyLowSet τ
  let A₁ := lonelyLowSet τ \ C₁
  let A₂ := lonelyLowSet τ \ C₂
  let B₁ := lonelyLowSet κ₁ \ C₁
  let B₂ := lonelyLowSet κ₂ \ C₂
  have hC : C₁.card = C₂.card := by dsimp only [C₁, C₂]; omega
  have hA : A₁.card = A₂.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hC]
  have hLκ₁ : (lonelyLowSet κ₁).card = k := by
    have := card_lonelyLowSet hκ₁p
    rw [(mem_lonelyP_iff.mp hκ₁).2] at this
    omega
  have hLκ₂ : (lonelyLowSet κ₂).card = k := by
    have := card_lonelyLowSet hκ₂p
    rw [(mem_lonelyP_iff.mp hκ₂).2] at this
    omega
  have hB : B₁.card = B₂.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset Finset.inter_subset_left, hLκ₁, hLκ₂, hC]
  let eC : C₁ ≃ C₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC])
  let eA : A₁ ≃ A₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA])
  let eB : B₁ ≃ B₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hB])
  let U₁ := lonelyLowSet τ ∪ lonelyLowSet κ₁
  let U₂ := lonelyLowSet τ ∪ lonelyLowSet κ₂
  let eU_to : U₁ → U₂ := fun x ↦
    if h1 : x.val ∈ C₁ then ⟨(eC ⟨x.val, h1⟩).val,
      Finset.mem_union_left _ (Finset.mem_inter.mp (eC ⟨x.val, h1⟩).property).2⟩
    else if h2 : x.val ∈ lonelyLowSet τ then
      ⟨(eA ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val,
        Finset.mem_union_left _ (Finset.mem_sdiff.mp (eA ⟨x.val, _⟩).property).1⟩
    else ⟨(eB ⟨x.val,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩).val,
      Finset.mem_union_right _ (Finset.mem_sdiff.mp (eB ⟨x.val, _⟩).property).1⟩
  let eU_inv : U₂ → U₁ := fun y ↦
    if h1 : y.val ∈ C₂ then ⟨(eC.symm ⟨y.val, h1⟩).val,
      Finset.mem_union_left _ (Finset.mem_inter.mp (eC.symm ⟨y.val, h1⟩).property).2⟩
    else if h2 : y.val ∈ lonelyLowSet τ then
      ⟨(eA.symm ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val,
        Finset.mem_union_left _ (Finset.mem_sdiff.mp (eA.symm ⟨y.val, _⟩).property).1⟩
    else ⟨(eB.symm ⟨y.val,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩).val,
      Finset.mem_union_right _ (Finset.mem_sdiff.mp (eB.symm ⟨y.val, _⟩).property).1⟩
  let eU : U₁ ≃ U₂ :=
    { toFun := eU_to
      invFun := eU_inv
      left_inv := fun x ↦ by
        apply Subtype.ext
        by_cases h1 : x.val ∈ C₁
        · have hmem : (eC ⟨x.val, h1⟩).val ∈ C₂ := (eC ⟨x.val, h1⟩).property
          simp [eU_to, eU_inv, h1, hmem]
        · by_cases h2 : x.val ∈ lonelyLowSet τ
          · set a := eA ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩ with ha
            have hnotC : a.val ∉ C₂ := (Finset.mem_sdiff.mp a.property).2
            have hmemT : a.val ∈ lonelyLowSet τ := (Finset.mem_sdiff.mp a.property).1
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte, ← ha, hnotC, hmemT]
            exact congrArg Subtype.val
              (eA.symm_apply_apply ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
          · set b := eB ⟨x.val,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩ with hb
            have hnotC : b.val ∉ C₂ := (Finset.mem_sdiff.mp b.property).2
            have hnotT : b.val ∉ lonelyLowSet τ := fun ht' ↦
              hnotC (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp b.property).1, ht'⟩)
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte, ← hb, hnotC, hnotT]
            exact congrArg Subtype.val
              (eB.symm_apply_apply ⟨x.val, Finset.mem_sdiff.mpr
                ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩)
      right_inv := fun y ↦ by
        apply Subtype.ext
        by_cases h1 : y.val ∈ C₂
        · have hmem : (eC.symm ⟨y.val, h1⟩).val ∈ C₁ := (eC.symm ⟨y.val, h1⟩).property
          simp [eU_to, eU_inv, h1, hmem]
        · by_cases h2 : y.val ∈ lonelyLowSet τ
          · set a := eA.symm ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩ with ha
            have hnotC : a.val ∉ C₁ := (Finset.mem_sdiff.mp a.property).2
            have hmemT : a.val ∈ lonelyLowSet τ := (Finset.mem_sdiff.mp a.property).1
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte, ← ha, hnotC, hmemT]
            exact congrArg Subtype.val
              (eA.apply_symm_apply ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
          · set b := eB.symm ⟨y.val,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩ with hb
            have hnotC : b.val ∉ C₁ := (Finset.mem_sdiff.mp b.property).2
            have hnotT : b.val ∉ lonelyLowSet τ := fun ht' ↦
              hnotC (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp b.property).1, ht'⟩)
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte, ← hb, hnotC, hnotT]
            exact congrArg Subtype.val
              (eB.apply_symm_apply ⟨y.val, Finset.mem_sdiff.mpr
                ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩) }
  let eL : lonelyLowSet ρ₁ ≃ lonelyLowSet ρ₂ :=
    ((Equiv.subtypeEquivRight fun i ↦ by rw [hρ₁_low]).trans eU).trans
      (Equiv.subtypeEquivRight fun i ↦ by rw [hρ₂_low]).symm
  obtain ⟨σ, hσ_low, hact_ρ⟩ := exists_perm_map_lonely_of_lowEquiv hρ₁_full hρ₂_full eL
  -- Check `σ` maps `τ.support` onto `τ.support` and `κ₁.support` onto `κ₂.support`.
  have hσ_low_τ : ∀ i : Fin (2 * N + 1), σ.symm i ∈ lonelyLowSet τ ↔ i ∈ lonelyLowSet τ := by
    intro i
    constructor
    · intro hm
      have h1 : σ.symm i ∈ lonelyLowSet ρ₁ := by rw [hρ₁_low]; exact Finset.mem_union_left _ hm
      have hEq : i = (eU ⟨σ.symm i, Finset.mem_union_left _ hm⟩).val :=
        (σ.apply_symm_apply i).symm.trans (hσ_low (σ.symm i) h1)
      rw [hEq]
      dsimp only [eU, eU_to, Equiv.coe_fn_mk]
      split_ifs with hc
      · exact (Finset.mem_inter.mp (eC ⟨σ.symm i, hc⟩).property).2
      · exact (Finset.mem_sdiff.mp (eA ⟨σ.symm i, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
    · intro hm
      have h2 : i ∈ U₂ := Finset.mem_union_left _ hm
      let x := eU.symm ⟨i, h2⟩
      have hx1 : x.val ∈ lonelyLowSet ρ₁ := by rw [hρ₁_low]; exact x.property
      have hσx : σ x.val = i := by
        rw [hσ_low x.val hx1]
        exact congrArg Subtype.val (eU.apply_symm_apply ⟨i, h2⟩)
      have hsymm : σ.symm i = x.val := by rw [← hσx, Equiv.symm_apply_apply]
      rw [hsymm]
      dsimp only [x, eU, eU_inv, Equiv.coe_fn_symm_mk]
      split_ifs with hc
      · exact (Finset.mem_inter.mp (eC.symm ⟨i, hc⟩).property).2
      · exact (Finset.mem_sdiff.mp (eA.symm ⟨i, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
  have hσ_low_κ : ∀ i : Fin (2 * N + 1), σ.symm i ∈ lonelyLowSet κ₁ ↔ i ∈ lonelyLowSet κ₂ := by
    intro i
    constructor
    · intro hm
      have h1 : σ.symm i ∈ lonelyLowSet ρ₁ := by rw [hρ₁_low]; exact Finset.mem_union_right _ hm
      have hEq : i = (eU ⟨σ.symm i, Finset.mem_union_right _ hm⟩).val :=
        (σ.apply_symm_apply i).symm.trans (hσ_low (σ.symm i) h1)
      rw [hEq]
      dsimp only [eU, eU_to, Equiv.coe_fn_mk]
      split_ifs with hc ht'
      · exact (Finset.mem_inter.mp (eC ⟨σ.symm i, hc⟩).property).1
      · exact False.elim (hc (Finset.mem_inter.mpr ⟨hm, ht'⟩))
      · exact (Finset.mem_sdiff.mp (eB ⟨σ.symm i, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
    · intro hm
      have h2 : i ∈ U₂ := Finset.mem_union_right _ hm
      let x := eU.symm ⟨i, h2⟩
      have hx1 : x.val ∈ lonelyLowSet ρ₁ := by rw [hρ₁_low]; exact x.property
      have hσx : σ x.val = i := by
        rw [hσ_low x.val hx1]
        exact congrArg Subtype.val (eU.apply_symm_apply ⟨i, h2⟩)
      have hsymm : σ.symm i = x.val := by rw [← hσx, Equiv.symm_apply_apply]
      rw [hsymm]
      dsimp only [x, eU, eU_inv, Equiv.coe_fn_symm_mk]
      split_ifs with hc ht'
      · exact (Finset.mem_inter.mp (eC.symm ⟨i, hc⟩).property).1
      · exact False.elim (hc (Finset.mem_inter.mpr ⟨hm, ht'⟩))
      · exact (Finset.mem_sdiff.mp (eB.symm ⟨i, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
  -- Recover `lonelyActPA σ τ = τ` and `lonelyActPA σ κ₁ = κ₂` from `hact_ρ`!
  have hrecover : ∀ (μ₁ μ₂ : (lonelyInst N).PA),
      IsLonelyFullPair N μ₁ → IsLonelyFullPair N μ₂ →
      PartialAssignment.ExtendsPA ρ₁ μ₁ → PartialAssignment.ExtendsPA ρ₂ μ₂ →
      (∀ i, σ.symm i ∈ lonelyLowSet μ₁ ↔ i ∈ lonelyLowSet μ₂) →
      lonelyActPA σ μ₁ = μ₂ := by
    intro μ₁ μ₂ hμ₁ hμ₂ hext₁ hext₂ hlow
    have hact_ext : PartialAssignment.ExtendsPA ρ₂ (lonelyActPA σ μ₁) := by
      dsimp only [ρ₂]
      rw [← hact_ρ, lonelyAct_extendsPA_iff]
      exact hext₁
    have hact_full : IsLonelyFullPair N (lonelyActPA σ μ₁) :=
      (lonelyActPA_fullPair_iff σ μ₁).mpr hμ₁
    -- Any two full-pair sub-assignments of `ρ₂` with the same `lonelyLowSet` are equal!
    -- Wait: check `lonelyActPA σ μ₁` maps `σ(i) ↔ σ(j)` for every pair `{i, j}` of `μ₁`, so
    -- its pair set `{ {u, v} }` is determined by `σ(lonelyLowSet μ₁) = lonelyLowSet μ₂`!
    have hsupp_eq : (lonelyActPA σ μ₁).support = μ₂.support := by
      ext u
      simp only [PartialAssignment.mem_support_iff]
      constructor
      · intro hne
        cases h1 : lonelyActPA σ μ₁ u with
        | none => simp [h1] at hne
        | some a =>
          cases a with
          | none => exact False.elim (hact_full.1 u h1)
          | some v =>
            have hρ₂u : ρ₂ u = some (some v) := PartialAssignment.extendsPA_iff.mp hact_ext u _ h1
            -- Either `σ.symm u ∈ lonelyLowSet μ₁` or `σ.symm v ∈ lonelyLowSet μ₁`.
            have hμ₁_u : μ₁ (σ.symm u) = some (some (σ.symm v)) := by
              simp only [lonelyActPA, Equiv.coe_fn_mk] at h1
              cases hb : μ₁ (σ.symm u) with
              | none => simp [hb] at h1
              | some b =>
                cases b with
                | none => simp [hb] at h1
                | some k =>
                  simp only [hb, Option.map_some, Option.some.injEq] at h1
                  have hk : k = σ.symm v := by rw [← h1, Equiv.symm_apply_apply]
                  rw [hk]
            have hne' : σ.symm v ≠ σ.symm u := fun h ↦ hμ₁.2.1 (σ.symm u) (h ▸ hμ₁_u)
            rcases lt_or_gt_of_ne (fun h ↦ hne' (Fin.ext h.symm)) with hlt | hlt
            · have huL : u ∈ lonelyLowSet μ₂ :=
                (hlow u).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.symm v, hμ₁_u, hlt⟩)
              obtain ⟨w, hμ₂u, _⟩ := (Finset.mem_filter.mp huL).2
              simp [hμ₂u]
            · have hμ₁_v : μ₁ (σ.symm v) = some (some (σ.symm u)) :=
                (hμ₁.2.2 (σ.symm u) (σ.symm v)).mp hμ₁_u
              have hvL : v ∈ lonelyLowSet μ₂ :=
                (hlow v).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.symm u, hμ₁_v, hlt⟩)
              obtain ⟨w, hμ₂v, _⟩ := (Finset.mem_filter.mp hvL).2
              have hρ₂v : ρ₂ v = some (some w) :=
                PartialAssignment.extendsPA_iff.mp hext₂ v _ hμ₂v
              have hρ₂v' : ρ₂ v = some (some u) := (hρ₂_full.2.2 u v).mp hρ₂u
              have hwu : w = u := Option.some.inj (Option.some.inj (hρ₂v.symm.trans hρ₂v'))
              have hμ₂u : μ₂ u = some (some v) := (hμ₂.2.2 v u).mp (hwu ▸ hμ₂v)
              simp [hμ₂u]
      · intro hne
        cases h2 : μ₂ u with
        | none => simp [h2] at hne
        | some a =>
          cases a with
          | none => exact False.elim (hμ₂.1 u h2)
          | some v =>
            have hρ₂u : ρ₂ u = some (some v) := PartialAssignment.extendsPA_iff.mp hext₂ u _ h2
            have hne' : v ≠ u := fun h ↦ hμ₂.2.1 u (h ▸ h2)
            rcases lt_or_gt_of_ne (fun h ↦ hne' (Fin.ext h.symm)) with hlt | hlt
            · have huL : σ.symm u ∈ lonelyLowSet μ₁ :=
                (hlow u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h2, hlt⟩)
              obtain ⟨w, hμ₁u, _⟩ := (Finset.mem_filter.mp huL).2
              simp [lonelyActPA, hμ₁u]
            · have hμ₂_v : μ₂ v = some (some u) := (hμ₂.2.2 u v).mp h2
              have hvL : σ.symm v ∈ lonelyLowSet μ₁ :=
                (hlow v).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hμ₂_v, hlt⟩)
              obtain ⟨w, hμ₁v, _⟩ := (Finset.mem_filter.mp hvL).2
              have hact_v : lonelyActPA σ μ₁ v = some (some (σ w)) := by
                simp [lonelyActPA, hμ₁v]
              have hρ₂v : ρ₂ v = some (some (σ w)) :=
                PartialAssignment.extendsPA_iff.mp hact_ext v _ hact_v
              have hρ₂v' : ρ₂ v = some (some u) := (hρ₂_full.2.2 u v).mp hρ₂u
              have hwu : σ w = u := Option.some.inj (Option.some.inj (hρ₂v.symm.trans hρ₂v'))
              have hact_u : lonelyActPA σ μ₁ u = some (some v) :=
                (hact_full.2.2 v u).mp (hwu ▸ hact_v)
              simp [hact_u]
    funext u
    cases h1 : lonelyActPA σ μ₁ u with
    | none =>
      have hnot : u ∉ μ₂.support := by
        rw [← hsupp_eq, PartialAssignment.mem_support_iff, h1]; simp
      exact (Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])).symm
    | some a =>
      have hu : u ∈ μ₂.support := by
        rw [← hsupp_eq, PartialAssignment.mem_support_iff, h1]; simp
      cases h2 : μ₂ u with
      | none => rw [PartialAssignment.mem_support_iff, h2] at hu; simp at hu
      | some b =>
        have ha : ρ₂ u = some a := PartialAssignment.extendsPA_iff.mp hact_ext u a h1
        have hb : ρ₂ u = some b := PartialAssignment.extendsPA_iff.mp hext₂ u b h2
        exact ha.symm.trans hb
  refine ⟨σ,
    hrecover τ τ hτp hτp (PartialAssignment.extendsPA_union_left τ κ₁)
      (PartialAssignment.extendsPA_union_left τ κ₂) hσ_low_τ,
    hrecover κ₁ κ₂ hκ₁p hκ₂p ?_ ?_ hσ_low_κ⟩
  · rw [PartialAssignment.extendsPA_iff]
    intro i a hκi
    simp only [ρ₁, PartialAssignment.union_apply]
    cases hτi : τ i with
    | none => simpa using hκi
    | some b =>
      have hEq := hagree₁ i a b hκi hτi
      simp [hEq]
  · rw [PartialAssignment.extendsPA_iff]
    intro i a hκi
    simp only [ρ₂, PartialAssignment.union_apply]
    cases hτi : τ i with
    | none => simpa using hκi
    | some b =>
      have hEq := hagree₂ i a b hκi hτi
      simp [hEq]

/-- Condition (2c) for `Lonely_N` (`arxiv_1.tex:773`):
`UniformExtension (lonelyHard N) (lonelyP N k)` whenever `k ≤ N`. -/
theorem lonely_uniformExtension {N k : ℕ} (hk : k ≤ N) :
    UniformExtension (lonelyHard N) (lonelyP N k) := by
  classical
  -- Construct witness `κ₀ ∈ lonelyP N k` pairing `2*m ↔ 2*m + 1` for `m < k`.
  let κ₀ : (lonelyInst N).PA := fun i ↦
    if hi : i.val < 2 * k then
      if hpar : i.val % 2 = 0 then some (some ⟨i.val + 1, by omega⟩)
      else some (some ⟨i.val - 1, by omega⟩)
    else none
  have hκ₀_full : IsLonelyFullPair N κ₀ := by
    refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
    · simp only [κ₀] at hnone; split_ifs at hnone <;> cases hnone
    · simp only [κ₀] at hself
      split_ifs at hself with h1 h2
      · have := congrArg Fin.val (Option.some.inj (Option.some.inj hself))
        dsimp only at this; omega
      · have := congrArg Fin.val (Option.some.inj (Option.some.inj hself))
        dsimp only at this; omega
    · have hfwd : ∀ u v, κ₀ u = some (some v) → κ₀ v = some (some u) := fun u v huv ↦ by
        simp only [κ₀] at huv ⊢
        split_ifs at huv with h1 h2
        · have hv : v.val = u.val + 1 :=
            (congrArg Fin.val (Option.some.inj (Option.some.inj huv))).symm
          have h1' : v.val < 2 * k := by omega
          have h2' : ¬ v.val % 2 = 0 := by omega
          simp only [h1', h2', ↓reduceDIte, Option.some.injEq]
          exact Fin.ext (by dsimp only; omega)
        · have hv : v.val = u.val - 1 :=
            (congrArg Fin.val (Option.some.inj (Option.some.inj huv))).symm
          have h1' : v.val < 2 * k := by omega
          have h2' : v.val % 2 = 0 := by omega
          simp only [h1', h2', ↓reduceDIte, Option.some.injEq]
          exact Fin.ext (by dsimp only; omega)
      exact ⟨hfwd i j, hfwd j i⟩
  have hκ₀_size : κ₀.size = 2 * k := by
    have hEq : κ₀.support = Finset.univ.filter fun i : Fin (2 * N + 1) ↦ i.val < 2 * k := by
      ext i
      simp only [PartialAssignment.mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        κ₀]
      split_ifs <;> simp_all
    rw [PartialAssignment.size_eq_card_support, hEq]
    refine (Finset.card_bij (fun (i : Fin (2 * N + 1)) _ ↦ i.val) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)).trans (Finset.card_range (2 * k))
    · simpa using hi
    · have hm' := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hm'], rfl⟩
  have hκ₀_mem : κ₀ ∈ lonelyP N k := mem_lonelyP_iff.mpr ⟨hκ₀_full, hκ₀_size⟩
  obtain ⟨x₀, hx₀, hext₀⟩ := lonely_exists_hard_extends hκ₀_full
  refine uniformExtension_of_symm hκ₀_mem hx₀ hext₀ ?_ ?_
  · intro κ₁ hκ₁ κ₂ hκ₂
    have h1 := mem_lonelyP_iff.mp hκ₁
    have h2 := mem_lonelyP_iff.mp hκ₂
    have hL1 : (lonelyLowSet κ₁).card = k := by
      have := card_lonelyLowSet h1.1; rw [h1.2] at this; omega
    have hL2 : (lonelyLowSet κ₂).card = k := by
      have := card_lonelyLowSet h2.1; rw [h2.2] at this; omega
    let eL : lonelyLowSet κ₁ ≃ lonelyLowSet κ₂ :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hL1, hL2])
    obtain ⟨σ, _, hact⟩ := exists_perm_map_lonely_of_lowEquiv h1.1 h2.1 eL
    refine ⟨lonelyActInput σ, fun x ↦ lonelyActInput_hard_iff σ x, fun x ↦ ?_⟩
    rw [← hact]
    exact lonelyAct_extends_iff σ x κ₁
  · intro x₁ hx₁ x₂ hx₂
    -- Convert `x₁, x₂ ∈ lonelyHard N` to full-pair PAs `ρ₁, ρ₂ ∈ lonelyP N N` by dropping the
    -- unique `none`; any `σ` mapping `ρ₁ ↦ ρ₂` automatically maps `x₁ ↦ x₂`!
    let toPA (x : (lonelyInst N).Input) : (lonelyInst N).PA := fun i ↦
      match x i with
      | none => none
      | some j => some (some j)
    have htoPA_full : ∀ x ∈ lonelyHard N, IsLonelyFullPair N (toPA x) ∧ (toPA x).size = 2 * N := by
      intro x hx
      obtain ⟨i₀, hi₀, huniq⟩ := hx.2
      refine ⟨⟨fun i h ↦ ?_, fun i h ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
      · simp only [toPA] at h; cases hxi : x i <;> simp [hxi] at h
      · simp only [toPA] at h
        cases hxi : x i with
        | none => simp [hxi] at h
        | some j =>
          simp only [hxi, Option.some.injEq] at h
          exact hx.1.2 i (h ▸ hxi)
      · simp only [toPA]
        constructor
        · intro h
          cases hxi : x i with
          | none => simp [hxi] at h
          | some k =>
            simp only [hxi, Option.some.injEq] at h
            subst h
            simp [(hx.1.1 i k).mp hxi]
        · intro h
          cases hxj : x j with
          | none => simp [hxj] at h
          | some k =>
            simp only [hxj, Option.some.injEq] at h
            subst h
            simp [(hx.1.1 j k).mp hxj]
      · have hsupp : (toPA x).support = Finset.univ.erase i₀ := by
          ext i
          simp only [PartialAssignment.mem_support_iff, Finset.mem_erase, Finset.mem_univ,
            and_true, toPA]
          cases hxi : x i with
          | none => simp [huniq i hxi]
          | some j =>
            simp only [Option.isSome_some, true_iff]
            rintro rfl
            rw [hi₀] at hxi; cases hxi
        have hlen : (lonelyInst N).inputLen = 2 * N + 1 := rfl
        rw [PartialAssignment.size_eq_card_support, hsupp,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
    obtain ⟨h1f, h1s⟩ := htoPA_full x₁ hx₁
    obtain ⟨h2f, h2s⟩ := htoPA_full x₂ hx₂
    have hL1 : (lonelyLowSet (toPA x₁)).card = N := by
      have := card_lonelyLowSet h1f; rw [h1s] at this; omega
    have hL2 : (lonelyLowSet (toPA x₂)).card = N := by
      have := card_lonelyLowSet h2f; rw [h2s] at this; omega
    let eL : lonelyLowSet (toPA x₁) ≃ lonelyLowSet (toPA x₂) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hL1, hL2])
    obtain ⟨σ, _, hact_pa⟩ := exists_perm_map_lonely_of_lowEquiv h1f h2f eL
    have hact_in : lonelyActInput σ x₁ = x₂ := by
      funext j
      have hEq := congrFun hact_pa j
      simp only [lonelyActPA, lonelyActInput, Equiv.coe_fn_mk, toPA] at hEq ⊢
      cases hx₁j : x₁ (σ.symm j) with
      | none =>
        cases hx₂j : x₂ j with
        | none => rfl
        | some k => simp [hx₁j, hx₂j] at hEq
      | some k =>
        cases hx₂j : x₂ j with
        | none => simp [hx₁j, hx₂j] at hEq
        | some k' =>
          simp only [hx₁j, hx₂j, Option.map_some, Option.some.injEq] at hEq ⊢
          exact hEq
    refine ⟨lonelyActPA σ, fun κ ↦ lonelyActPA_mem_lonelyP_iff σ κ, fun κ ↦ ?_⟩
    rw [← hact_in]
    exact lonelyAct_extends_iff σ x₁ κ

end Papers.arxiv_2606_04697

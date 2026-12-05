module

public import Papers.arxiv_2610_23478.W1EtaGraph

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Marked Encodings `mkEtaEnc` and Slot Injectivity in `W_1[η]` (§5.3)

This module constructs the canonical marked graph encoding `mkEtaEnc` and variable assignment
`mkEtaMap` for non-collapsed terms in `W_1[η]`, and proves `mkEtaMap_injOn_used` (injectivity on
all used slots).
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

section EtaMapConstruction

/-- Set of distinguished marked variable indices for `eta`-query kind `kind`. -/
noncomputable def etaMarks {n : ℕ} (kind : EtaQueryKind) (m₁ m₂ : Fin n) :
    Finset (Fin n) :=
  match kind with
  | .cube => ∅
  | .lin | .sq => {m₁}
  | .prod => {m₁, m₂}

theorem etaMarks_def {n : ℕ} (kind : EtaQueryKind) (m₁ m₂ : Fin n) :
    etaMarks kind m₁ m₂ = match kind with
      | .cube => ∅
      | .lin | .sq => {m₁}
      | .prod => {m₁, m₂} := rfl

/-- Graph position classification of the first marked variable `m₁` in `u`. -/
noncomputable def etaPos1 {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (kind : EtaQueryKind)
    (m₁ : Fin n) : MarkPos :=
  if kind = .cube then .absent
  else if m₁ ∈ u.linearVars then .lin
  else if m₁ ∈ etaLoop u then .loop
  else if m₁ ∈ etaBipVerts u then .bip1A
  else .absent

theorem etaPos1_def {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (kind : EtaQueryKind)
    (m₁ : Fin n) :
    etaPos1 u kind m₁ =
      if kind = .cube then .absent
      else if m₁ ∈ u.linearVars then .lin
      else if m₁ ∈ etaLoop u then .loop
      else if m₁ ∈ etaBipVerts u then .bip1A
      else .absent := rfl

/-- Graph position classification of the second marked variable `m₂` relative to `m₁` in `u`. -/
noncomputable def etaPos2 {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (kind : EtaQueryKind)
    (m₁ m₂ : Fin n) : MarkPos :=
  if kind ≠ .prod then .absent
  else if m₂ ∈ u.linearVars then .lin
  else if m₂ ∈ etaLoop u then .loop
  else if m₂ ∈ etaBipVerts u then
    if m₁ ∈ etaBipVerts u then
      if m₂ ∈ etaShore₀ u m₁ then .bip1A
      else if m₂ ∈ etaShore₁ u m₁ then .bip1B
      else .bip2A
    else .bip2A
  else .absent

theorem etaPos2_def {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (kind : EtaQueryKind)
    (m₁ m₂ : Fin n) :
    etaPos2 u kind m₁ m₂ =
      if kind ≠ .prod then .absent
      else if m₂ ∈ u.linearVars then .lin
      else if m₂ ∈ etaLoop u then .loop
      else if m₂ ∈ etaBipVerts u then
        if m₁ ∈ etaBipVerts u then
          if m₂ ∈ etaShore₀ u m₁ then .bip1A
          else if m₂ ∈ etaShore₁ u m₁ then .bip1B
          else .bip2A
        else .bip2A
      else .absent := rfl

/-- Canonical minimum representatives of unmarked bipartite connected components of `u`. -/
noncomputable def etaUnmReps {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (M : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (etaBipVerts u).filter fun x ↦
    (∀ y ∈ etaComp u x, x ≤ y) ∧ Disjoint (etaComp u x) M

theorem etaUnmReps_mem_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (M : Finset (Fin n)) (x : Fin n) :
    x ∈ etaUnmReps u M ↔
      x ∈ etaBipVerts u ∧ (∀ y ∈ etaComp u x, x ≤ y) ∧ Disjoint (etaComp u x) M := by
  classical
  simp [etaUnmReps]

/-- Sorted list of shore pairs `(shore₀, shore₁)` for unmarked bipartite components of `u`. -/
noncomputable def etaUnmComps {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (M : Finset (Fin n)) : List (Finset (Fin n) × Finset (Fin n)) :=
  ((etaUnmReps u M).sort (· ≤ ·)).map fun x ↦ (etaShore₀ u x, etaShore₁ u x)

theorem etaUnmComps_def {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (M : Finset (Fin n)) :
    etaUnmComps u M =
      ((etaUnmReps u M).sort (· ≤ ·)).map fun x ↦ (etaShore₀ u x, etaShore₁ u x) := rfl

/-- Six-tuple of unmarked slot variable sets `(lin, loop, bip1A, bip1B, bip2A, bip2B)`. -/
noncomputable def etaSets {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (kind : EtaQueryKind) (m₁ m₂ : Fin n) :
    Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      Finset (Fin n) × Finset (Fin n) :=
  let M := etaMarks kind m₁ m₂
  let p1 := etaPos1 u kind m₁
  let p2 := etaPos2 u kind m₁ m₂
  let linU := u.linearVars \ M
  let loopU := etaLoop u \ M
  let b1A := if p1 = .bip1A then etaShore₀ u m₁ \ M else ∅
  let b1B := if p1 = .bip1A then etaShore₁ u m₁ \ M else ∅
  let b2A := if p2 = .bip2A then etaShore₀ u m₂ \ M else ∅
  let b2B := if p2 = .bip2A then etaShore₁ u m₂ \ M else ∅
  (linU, loopU, b1A, b1B, b2A, b2B)

theorem etaSets_def {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (kind : EtaQueryKind) (m₁ m₂ : Fin n) :
    etaSets u kind m₁ m₂ =
      let M := etaMarks kind m₁ m₂
      let p1 := etaPos1 u kind m₁
      let p2 := etaPos2 u kind m₁ m₂
      (u.linearVars \ M, etaLoop u \ M,
        if p1 = .bip1A then etaShore₀ u m₁ \ M else ∅,
        if p1 = .bip1A then etaShore₁ u m₁ \ M else ∅,
        if p2 = .bip2A then etaShore₀ u m₂ \ M else ∅,
        if p2 = .bip2A then etaShore₁ u m₂ \ M else ∅) := rfl

/-- Canonical well-formed `EtaEnc` encoding associated with `(u, kind, m₁, m₂)`. -/
noncomputable def mkEtaEnc {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) : EtaEnc := by
  classical
  let M := etaMarks kind m₁ m₂
  let p1 := etaPos1 u kind m₁
  let p2 := etaPos2 u kind m₁ m₂
  let st : EtaState := ⟨kind, p1, p2, decide (etaLoop u).Nonempty⟩
  let sets := etaSets u kind m₁ m₂
  let unm := etaUnmComps u M
  let vec : EtaVec := ![sets.1.card, sets.2.1.card, sets.2.2.1.card,
    sets.2.2.2.1.card, sets.2.2.2.2.1.card, sets.2.2.2.2.2.card]
  refine ⟨⟨st, vec, unm.map fun q ↦ (q.1.card, q.2.card)⟩, ?_⟩
  have hp1_lin : p1 = .lin → m₁ ∈ u.linearVars := fun h ↦ by
    dsimp only [p1, etaPos1] at h
    split_ifs at h with h1 h2; exact h2
  have hp1_loop : p1 = .loop → m₁ ∈ etaLoop u := fun h ↦ by
    dsimp only [p1, etaPos1] at h
    split_ifs at h with h1 h2 h3; exact h3
  have hp1_bip : p1 = .bip1A ↔ kind ≠ .cube ∧ m₁ ∈ etaBipVerts u := by
    dsimp only [p1, etaPos1]
    by_cases hkc : kind = .cube
    · simp [hkc]
    · simp only [hkc, ↓reduceIte]
      by_cases hmL : m₁ ∈ u.linearVars
      · refine iff_of_false (by simp [hmL]) fun ⟨_, hmB⟩ ↦
          hnc (Or.inr ⟨m₁, hmL, (Finset.mem_filter.mp (Finset.sdiff_subset hmB)).2⟩)
      · by_cases hmLp : m₁ ∈ etaLoop u
        · simp [hmL, hmLp, etaBipVerts_def]
        · by_cases hmB : m₁ ∈ etaBipVerts u
          · simp [hmL, hmLp, hmB, hkc]
          · simp [hmL, hmLp, hmB]
  have hp2_prod : p2 ≠ .absent → kind = .prod := fun h ↦ by
    dsimp only [p2, etaPos2] at h
    by_cases hkp : kind = .prod
    · exact hkp
    · simp [hkp] at h
  have hp2_lin : p2 = .lin → kind = .prod ∧ m₂ ∈ u.linearVars := fun h ↦ by
    have hkp := hp2_prod (by simp [h])
    dsimp only [p2, etaPos2] at h
    split_ifs at h with h1 h2; exact ⟨hkp, h2⟩
  have hp2_loop : p2 = .loop → kind = .prod ∧ m₂ ∈ etaLoop u := fun h ↦ by
    have hkp := hp2_prod (by simp [h])
    dsimp only [p2, etaPos2] at h
    split_ifs at h with h1 h2 h3; exact ⟨hkp, h3⟩
  have hp2_bip1A : p2 = .bip1A →
      kind = .prod ∧ p1 = .bip1A ∧ m₂ ∈ etaShore₀ u m₁ := fun h ↦ by
    have hkp := hp2_prod (by simp [h])
    dsimp only [p2, etaPos2] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    exact ⟨hkp, hp1_bip.mpr ⟨by simp [hkp], h5⟩, h6⟩
  have hp2_bip1B : p2 = .bip1B →
      kind = .prod ∧ p1 = .bip1A ∧ m₂ ∈ etaShore₁ u m₁ := fun h ↦ by
    have hkp := hp2_prod (by simp [h])
    dsimp only [p2, etaPos2] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    exact ⟨hkp, hp1_bip.mpr ⟨by simp [hkp], h5⟩, h7⟩
  have hp2_bip2A : p2 = .bip2A →
      kind = .prod ∧ m₂ ∈ etaBipVerts u ∧
        (m₁ ∈ etaBipVerts u → m₂ ∉ etaComp u m₁) := fun h ↦ by
    have hkp := hp2_prod (by simp [h])
    dsimp only [p2, etaPos2] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · exact ⟨hkp, h4, fun _ hm ↦ by
        rcases Finset.mem_union.mp hm with hm0 | hm1
        · exact h6 hm0
        · exact h7 hm1⟩
    · exact ⟨hkp, h4, fun hmB ↦ (h5 hmB).elim⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hkc
    dsimp only [st] at hkc
    simp [st, p1, p2, etaPos1, etaPos2, hkc]
  · intro hkl
    have hne : kind ≠ .prod := by rcases hkl with rfl | rfl <;> decide
    simp [st, p2, etaPos2, hne]
  · intro hnp1
    have hnp1' : etaPos1 u kind m₁ ≠ .bip1A := hnp1
    have h2 : vec 2 = 0 := by simp [vec, sets, etaSets, hnp1']
    have h3 : vec 3 = 0 := by simp [vec, sets, etaSets, hnp1']
    refine ⟨fun h ↦ hnp1 (hp2_bip1A h).2.1, fun h ↦ hnp1 (hp2_bip1B h).2.1, h2, h3⟩
  · intro hp1
    have hp1' : etaPos1 u kind m₁ = .bip1A := hp1
    obtain ⟨hkc, hm1B⟩ := hp1_bip.mp hp1
    by_cases hp2B : p2 = .bip1B
    · simp [st, hp2B]
    · obtain ⟨y, hy⟩ := etaShore₁_nonempty hm1B
      have hym1 : y ≠ m₁ := fun h ↦
        (Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hm1B)
          (etaShore₀_mem_self hm1B)) (h ▸ hy)
      have hyM : y ∉ M := fun hyM ↦ by
        cases hkind : kind with
        | cube => exact hkc hkind
        | lin =>
          have : y = m₁ := by simpa [M, etaMarks, hkind] using hyM
          exact hym1 this
        | sq =>
          have : y = m₁ := by simpa [M, etaMarks, hkind] using hyM
          exact hym1 this
        | prod =>
          have hmem : y = m₁ ∨ y = m₂ := by simpa [M, etaMarks, hkind] using hyM
          rcases hmem with rfl | rfl
          · exact hym1 rfl
          · exfalso; apply hp2B
            have hyB : y ∈ etaBipVerts u := etaShore₁_subset_bip u m₁ hy
            have hyV := Finset.sdiff_subset hyB
            have hyL : y ∉ u.linearVars := fun hL ↦
              hnc (Or.inr ⟨y, hL, (Finset.mem_filter.mp hyV).2⟩)
            have hyLp : y ∉ etaLoop u := (Finset.mem_sdiff.mp hyB).2
            have hy0 : y ∉ etaShore₀ u m₁ := fun h0 ↦
              Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hm1B) h0 hy
            simp [p2, etaPos2, hkind, hyL, hyLp, hyB, hm1B, hy0, hy]
      have hpos : 0 < (etaShore₁ u m₁ \ M).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyM⟩⟩
      have hcard : 0 < (sets.2.2.2.1).card := by
        change 0 < (if etaPos1 u kind m₁ = .bip1A then
          etaShore₁ u m₁ \ etaMarks kind m₁ m₂ else ∅).card
        simp only [hp1', ↓reduceIte]
        exact hpos
      exact lt_of_lt_of_le hcard (Nat.le_add_right _ _)
  · intro hnp2
    have hnp2' : etaPos2 u kind m₁ m₂ ≠ .bip2A := hnp2
    simp [vec, sets, etaSets, hnp2']
  · intro hp2
    have hp2' : etaPos2 u kind m₁ m₂ = .bip2A := hp2
    obtain ⟨hkp, hm2B, _⟩ := hp2_bip2A hp2
    obtain ⟨y, hy⟩ := etaShore₁_nonempty hm2B
    have hym2 : y ≠ m₂ := fun h ↦
      (Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hm2B)
        (etaShore₀_mem_self hm2B)) (h ▸ hy)
    have hyM : y ∉ M := fun hyM ↦ by
      have hmem : y = m₁ ∨ y = m₂ := by simpa [M, etaMarks, hkp] using hyM
      rcases hmem with rfl | rfl
      · have hm1B : y ∈ etaBipVerts u := etaShore₁_subset_bip u m₂ hy
        have hcomp := etaComp_eq_of_mem (Finset.mem_union_right _ hy)
        have hm2_in : m₂ ∈ etaComp u y := by
          rw [hcomp.1]; exact etaComp_mem_self hm2B
        exact (hp2_bip2A hp2).2.2 hm1B hm2_in
      · exact hym2 rfl
    have hpos : 0 < (etaShore₁ u m₂ \ M).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyM⟩⟩
    change 0 < (if etaPos2 u kind m₁ m₂ = .bip2A then
      etaShore₁ u m₂ \ etaMarks kind m₁ m₂ else ∅).card
    simp only [hp2', ↓reduceIte]
    exact hpos
  · intro hnl
    have hemp : etaLoop u = ∅ := by
      simpa [st] using hnl
    refine ⟨by simp [vec, sets, etaSets, hemp], fun h ↦ ?_, fun h ↦ ?_⟩
    · have := hp1_loop h; simp [hemp] at this
    · have := (hp2_loop h).2; simp [hemp] at this
  · intro hlp
    have hne : (etaLoop u).Nonempty := by simpa [st] using hlp
    rcases hne with ⟨z, hz⟩
    by_cases h1 : p1 = .loop
    · simp only [st, h1, ↓reduceIte]; omega
    · by_cases h2 : p2 = .loop
      · simp only [st, h2, ↓reduceIte]; omega
      · have hzM : z ∉ M := fun hzM ↦ by
          have hzm : (kind ≠ .cube ∧ z = m₁) ∨ (kind = .prod ∧ z = m₂) := by
            cases kind <;> simp only [M, etaMarks, Finset.notMem_empty, Finset.mem_singleton,
              Finset.mem_insert] at hzM
            · exact Or.inl ⟨by decide, hzM⟩
            · exact Or.inl ⟨by decide, hzM⟩
            · exact hzM.elim (fun h ↦ Or.inl ⟨by decide, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
          rcases hzm with ⟨hkc, rfl⟩ | ⟨hkp, rfl⟩
          · apply h1
            have hzL' : z ∉ u.linearVars := fun hL ↦
              hnc (Or.inr ⟨z, hL, (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩)
            simp [p1, etaPos1, hkc, hzL', hz]
          · apply h2
            have hzL' : z ∉ u.linearVars := fun hL ↦
              hnc (Or.inr ⟨z, hL, (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩)
            simp [p2, etaPos2, hkp, hzL', hz]
        have hpos : 0 < (etaLoop u \ M).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz, hzM⟩⟩
        change 0 < (sets.2.1).card + _ + _
        dsimp only [sets, etaSets]
        exact lt_of_lt_of_le hpos (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · intro p hp
    simp only [List.mem_map, unm, etaUnmComps_def, Finset.mem_sort,
      etaUnmReps_mem_iff] at hp
    rcases hp with ⟨q, ⟨x, ⟨hxB, _, _⟩, rfl⟩, rfl⟩
    exact ⟨Finset.card_pos.mpr ⟨x, etaShore₀_mem_self hxB⟩,
      Finset.card_pos.mpr (etaShore₁_nonempty hxB)⟩
  · by_cases hlin : u.linearVars.Nonempty
    · rcases hlin with ⟨x, hxL⟩
      by_cases h1 : p1 = .lin
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : p2 = .lin
        · exact Or.inr (Or.inr (Or.inl h2))
        · left
          have hxM : x ∉ M := fun hxM ↦ by
            have hxm : (kind ≠ .cube ∧ x = m₁) ∨ (kind = .prod ∧ x = m₂) := by
              cases kind <;> simp only [M, etaMarks, Finset.notMem_empty, Finset.mem_singleton,
                Finset.mem_insert] at hxM
              · exact Or.inl ⟨by decide, hxM⟩
              · exact Or.inl ⟨by decide, hxM⟩
              · exact hxM.elim (fun h ↦ Or.inl ⟨by decide, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
            rcases hxm with ⟨hkc, rfl⟩ | ⟨hkp, rfl⟩
            · exact h1 (by simp [p1, etaPos1, hkc, hxL])
            · exact h2 (by simp [p2, etaPos2, hkp, hxL])
          exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxL, hxM⟩⟩
    · have hw_bip : ∃ a : Fin n, a ∈ etaVerts u := by
        obtain ⟨w, hw⟩ := u.wordSupport_nonempty
        have hw_le2 : w.length ≤ 2 := by
          by_contra hlt; exact hnc (Or.inl ⟨w, hw, by omega⟩)
        have hw1 : 1 ≤ w.length := by
          rw [← FreeSemigroup.length_toList]
          exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
        rcases Nat.lt_or_eq_of_le hw_le2 with hlt | hlen2
        · have h1 : w.length = 1 := by omega
          exfalso; apply hlin
          exact ⟨w.head, (Term.mem_linearVars_iff_of_mem_wordSupport u w.head).mpr
            (word_length_one_eq w h1 ▸ hw)⟩
        · obtain ⟨a, b, rfl⟩ := word_length_two_cases w hlen2
          have hab : etaEdge₀ u a b := ⟨_, hw, hlen2, by simp [FreeSemigroup.vars_mul]⟩
          exact ⟨a, (etaVerts_of_edge hab).1⟩
      obtain ⟨a, haV⟩ := hw_bip
      by_cases hlp : (etaLoop u).Nonempty
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [st, hlp]))))
      · have haB : a ∈ etaBipVerts u :=
          Finset.mem_sdiff.mpr ⟨haV, fun haL ↦ hlp ⟨a, haL⟩⟩
        by_cases h1 : p1 = .bip1A
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
        · by_cases h2 : p2 = .bip2A
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
          · right; right; right; right; right; right
            let C := etaComp u a
            let rep := C.min' ⟨a, etaComp_mem_self haB⟩
            have hrep_in : rep ∈ C := Finset.min'_mem C _
            have hrep_B : rep ∈ etaBipVerts u := etaComp_subset_bip u a hrep_in
            have hC_eq : etaComp u rep = C := (etaComp_eq_of_mem hrep_in).1
            have hdisj : Disjoint (etaComp u rep) M := by
              rw [hC_eq, Finset.disjoint_left]
              intro z hzC hzM
              have hzB : z ∈ etaBipVerts u := etaComp_subset_bip u a hzC
              have hzm : (kind ≠ .cube ∧ z = m₁) ∨ (kind = .prod ∧ z = m₂) := by
                cases kind <;> simp only [M, etaMarks, Finset.notMem_empty, Finset.mem_singleton,
                  Finset.mem_insert] at hzM
                · exact Or.inl ⟨by decide, hzM⟩
                · exact Or.inl ⟨by decide, hzM⟩
                · exact hzM.elim (fun h ↦ Or.inl ⟨by decide, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
              rcases hzm with ⟨hkc, rfl⟩ | ⟨hkp, rfl⟩
              · exact h1 (hp1_bip.mpr ⟨hkc, hzB⟩)
              · apply h2
                have hzV := Finset.sdiff_subset hzB
                have hzL : z ∉ u.linearVars := fun hL ↦
                  hnc (Or.inr ⟨z, hL, (Finset.mem_filter.mp hzV).2⟩)
                have hzLp : z ∉ etaLoop u := (Finset.mem_sdiff.mp hzB).2
                have hm1B : m₁ ∉ etaBipVerts u := fun hm1 ↦ h1 (hp1_bip.mpr ⟨by simp [hkp], hm1⟩)
                simp [p2, etaPos2, hkp, hzL, hzLp, hzB, hm1B]
            have hrep_mem : rep ∈ etaUnmReps u M :=
              (etaUnmReps_mem_iff u M rep).mpr
                ⟨hrep_B, fun y hy ↦ Finset.min'_le C y (hC_eq ▸ hy), hdisj⟩
            have hne_s : ((etaUnmReps u M).sort (· ≤ ·)) ≠ [] := by
              intro hemp
              have h1 := (Finset.mem_sort (· ≤ ·)).mpr hrep_mem
              rw [hemp] at h1; cases h1
            simp [unm, etaUnmComps, hne_s]

theorem mkEtaEnc_kind {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    (mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.1.kind = kind := rfl

theorem mkEtaEnc_pos1 {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    (mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.1.pos1 = etaPos1 u kind m₁ := rfl

theorem mkEtaEnc_pos2 {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    (mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.1.pos2 = etaPos2 u kind m₁ m₂ := rfl

theorem mkEtaEnc_vec {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    (mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.2.1 =
      let sets := etaSets u kind m₁ m₂
      ![sets.1.card, sets.2.1.card, sets.2.2.1.card,
        sets.2.2.2.1.card, sets.2.2.2.2.1.card, sets.2.2.2.2.2.card] := rfl

theorem mkEtaEnc_unm {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    (mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.2.2 =
      (etaUnmComps u (etaMarks kind m₁ m₂)).map fun q ↦ (q.1.card, q.2.card) := rfl

theorem list_map_getElem_eq {α β : Type*} {l₁ : List β} {l₂ : List α} {f : α → β}
    (h : l₁ = l₂.map f) (idx : ℕ) (h1 : idx < l₁.length) :
    ∃ h2 : idx < l₂.length, l₁[idx]'h1 = f (l₂[idx]'h2) := by
  subst h; exact ⟨by simpa using h1, List.getElem_map ..⟩

/-- Slot-to-variable assignment map realizing `mkEtaEnc` in `Fin n`. -/
noncomputable def mkEtaMap {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    EtaSlot (mkEtaEnc u hnc kind m₁ m₂ hm_ne).1 → Fin n
  | .mark1 => m₁
  | .mark2 => m₂
  | .lin i =>
    let s := (etaSets u kind m₁ m₂).1
    have hi : i.1 < s.card :=
      lt_of_lt_of_eq i.isLt (congrFun (mkEtaEnc_vec u hnc kind m₁ m₂ hm_ne) 0)
    (s.sort (· ≤ ·))[i.1]'(by simpa [s.length_sort] using hi)
  | .loop i =>
    let s := (etaSets u kind m₁ m₂).2.1
    have hi : i.1 < s.card :=
      lt_of_lt_of_eq i.isLt (congrFun (mkEtaEnc_vec u hnc kind m₁ m₂ hm_ne) 1)
    (s.sort (· ≤ ·))[i.1]'(by simpa [s.length_sort] using hi)
  | .bip1A i =>
    let s := (etaSets u kind m₁ m₂).2.2.1
    have hi : i.1 < s.card :=
      lt_of_lt_of_eq i.isLt (congrFun (mkEtaEnc_vec u hnc kind m₁ m₂ hm_ne) 2)
    (s.sort (· ≤ ·))[i.1]'(by simpa [s.length_sort] using hi)
  | .bip1B i =>
    let s := (etaSets u kind m₁ m₂).2.2.2.1
    have hi : i.1 < s.card :=
      lt_of_lt_of_eq i.isLt (congrFun (mkEtaEnc_vec u hnc kind m₁ m₂ hm_ne) 3)
    (s.sort (· ≤ ·))[i.1]'(by simpa [s.length_sort] using hi)
  | .bip2A i =>
    let s := (etaSets u kind m₁ m₂).2.2.2.2.1
    have hi : i.1 < s.card :=
      lt_of_lt_of_eq i.isLt (congrFun (mkEtaEnc_vec u hnc kind m₁ m₂ hm_ne) 4)
    (s.sort (· ≤ ·))[i.1]'(by simpa [s.length_sort] using hi)
  | .bip2B i =>
    let s := (etaSets u kind m₁ m₂).2.2.2.2.2
    have hi : i.1 < s.card :=
      lt_of_lt_of_eq i.isLt (congrFun (mkEtaEnc_vec u hnc kind m₁ m₂ hm_ne) 5)
    (s.sort (· ≤ ·))[i.1]'(by simpa [s.length_sort] using hi)
  | .unmA k i =>
    let comps := etaUnmComps u (etaMarks kind m₁ m₂)
    have hmem := list_map_getElem_eq (mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne) k.1 k.isLt
    let p := comps[k.1]'hmem.1
    have hi : i.1 < p.1.card := by
      have hget : ((mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.2.2.get k).1 =
          ((mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.2.2[k.1]'k.isLt).1 :=
        congrArg Prod.fst (List.get_eq_getElem ..)
      exact lt_of_lt_of_eq i.isLt (hget.trans (congrArg Prod.fst hmem.2))
    (p.1.sort (· ≤ ·))[i.1]'(by simpa [p.1.length_sort] using hi)
  | .unmB k i =>
    let comps := etaUnmComps u (etaMarks kind m₁ m₂)
    have hmem := list_map_getElem_eq (mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne) k.1 k.isLt
    let p := comps[k.1]'hmem.1
    have hi : i.1 < p.2.card := by
      have hget : ((mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.2.2.get k).2 =
          ((mkEtaEnc u hnc kind m₁ m₂ hm_ne).1.2.2[k.1]'k.isLt).2 :=
        congrArg Prod.snd (List.get_eq_getElem ..)
      exact lt_of_lt_of_eq i.isLt (hget.trans (congrArg Prod.snd hmem.2))
    (p.2.sort (· ≤ ·))[i.1]'(by simpa [p.2.length_sort] using hi)

theorem mkEtaMap_mark1 {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    mkEtaMap u hnc kind m₁ m₂ hm_ne .mark1 = m₁ := rfl

theorem mkEtaMap_mark2 {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    mkEtaMap u hnc kind m₁ m₂ hm_ne .mark2 = m₂ := rfl

theorem mkEtaMap_injOn_used {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) :
    ∀ s₁ s₂, s₁.used = true → s₂.used = true →
      mkEtaMap u hnc kind m₁ m₂ hm_ne s₁ = mkEtaMap u hnc kind m₁ m₂ hm_ne s₂ → s₁ = s₂ := by
  classical
  let c := mkEtaEnc u hnc kind m₁ m₂ hm_ne
  let φ := mkEtaMap u hnc kind m₁ m₂ hm_ne
  let M := etaMarks kind m₁ m₂
  let sets := etaSets u kind m₁ m₂
  let comps := etaUnmComps u M
  let reps := etaUnmReps u M
  let repOf : Fin c.1.2.2.length → Fin n := fun k ↦
    (reps.sort (· ≤ ·))[k.1]'(by
      simpa [c, mkEtaEnc_unm, comps, etaUnmComps_def, reps] using k.isLt)
  have hrep_mem : ∀ k : Fin c.1.2.2.length, repOf k ∈ reps := fun k ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hcomp_k : ∀ k : Fin c.1.2.2.length,
      comps[k.1]'(by simpa [c, mkEtaEnc_unm, comps] using k.isLt) =
        (etaShore₀ u (repOf k), etaShore₁ u (repOf k)) := fun k ↦ by
    simp [comps, etaUnmComps_def, reps, repOf]
  have hp1_bip : etaPos1 u kind m₁ = .bip1A → m₁ ∈ etaBipVerts u := fun h ↦ by
    dsimp only [etaPos1] at h; split_ifs at h with h1 h2 h3 h4; exact h4
  have hp2_bip : etaPos2 u kind m₁ m₂ = .bip2A →
      m₂ ∈ etaBipVerts u ∧ (m₁ ∈ etaBipVerts u → m₂ ∉ etaComp u m₁) := fun h ↦ by
    dsimp only [etaPos2] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · exact ⟨h4, fun _ hm ↦ by
        rcases Finset.mem_union.mp hm with hm0 | hm1 <;> [exact h6 hm0; exact h7 hm1]⟩
    · exact ⟨h4, fun hm1 ↦ (h5 hm1).elim⟩
  have hm1_of_used : EtaSlot.mark1.used (r := c.1) = true → m₁ ∈ M := fun hu ↦ by
    cases kind <;> simp [c, mkEtaEnc_kind, EtaSlot.used_mark1, M, etaMarks] at hu ⊢
  have hm2_of_used : EtaSlot.mark2.used (r := c.1) = true → m₂ ∈ M := fun hu ↦ by
    cases kind <;> simp [c, mkEtaEnc_kind, EtaSlot.used_mark2, M, etaMarks] at hu ⊢
  have hnotM : ∀ s : EtaSlot c.1, s ≠ .mark1 → s ≠ .mark2 → φ s ∉ M := by
    intro s hs1 hs2
    cases s with
    | mark1 => exact (hs1 rfl).elim
    | mark2 => exact (hs2 rfl).elim
    | lin i =>
      exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    | loop i =>
      exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    | bip1A i =>
      have hm : φ (.bip1A i) ∈ sets.2.2.1 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets, M] at hm
      split_ifs at hm
      · exact (Finset.mem_sdiff.mp hm).2
      · simp at hm
    | bip1B i =>
      have hm : φ (.bip1B i) ∈ sets.2.2.2.1 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets, M] at hm
      split_ifs at hm
      · exact (Finset.mem_sdiff.mp hm).2
      · simp at hm
    | bip2A i =>
      have hm : φ (.bip2A i) ∈ sets.2.2.2.2.1 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets, M] at hm
      split_ifs at hm
      · exact (Finset.mem_sdiff.mp hm).2
      · simp at hm
    | bip2B i =>
      have hm : φ (.bip2B i) ∈ sets.2.2.2.2.2 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets, M] at hm
      split_ifs at hm
      · exact (Finset.mem_sdiff.mp hm).2
      · simp at hm
    | unmA k i =>
      have hm : φ (.unmA k i) ∈ etaShore₀ u (repOf k) := by
        have hk_lt : k.1 < comps.length := by simpa [c, mkEtaEnc_unm, comps] using k.isLt
        have hmem : φ (.unmA k i) ∈ (comps[k.1]'hk_lt).1 :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rwa [hcomp_k k] at hmem
      exact Finset.disjoint_left.mp ((etaUnmReps_mem_iff u M _).mp (hrep_mem k)).2.2
        (Finset.mem_union_left _ hm)
    | unmB k i =>
      have hm : φ (.unmB k i) ∈ etaShore₁ u (repOf k) := by
        have hk_lt : k.1 < comps.length := by simpa [c, mkEtaEnc_unm, comps] using k.isLt
        have hmem : φ (.unmB k i) ∈ (comps[k.1]'hk_lt).2 :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rwa [hcomp_k k] at hmem
      exact Finset.disjoint_left.mp ((etaUnmReps_mem_iff u M _).mp (hrep_mem k)).2.2
        (Finset.mem_union_right _ hm)
  have hlin_mem : ∀ i : Fin (c.1.2.1 0), φ (.lin i) ∈ u.linearVars := fun i ↦
    (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
  have hloop_mem : ∀ i : Fin (c.1.2.1 1), φ (.loop i) ∈ etaLoop u := fun i ↦
    (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
  have hlin_disj : ∀ z, z ∈ u.linearVars → z ∉ etaVerts u := fun z hzL hzV ↦
    hnc (Or.inr ⟨z, hzL, (Finset.mem_filter.mp hzV).2⟩)
  let bipGroup : EtaSlot c.1 → Option (Fin n × Bool)
    | .bip1A _ => some (m₁, false)
    | .bip1B _ => some (m₁, true)
    | .bip2A _ => some (m₂, false)
    | .bip2B _ => some (m₂, true)
    | .unmA k _ => some (repOf k, false)
    | .unmB k _ => some (repOf k, true)
    | _ => none
  have hbip_spec : ∀ {s : EtaSlot c.1} {rep : Fin n} {side : Bool},
      bipGroup s = some (rep, side) →
      rep ∈ etaBipVerts u ∧
      (if side then φ s ∈ etaShore₁ u rep else φ s ∈ etaShore₀ u rep) := by
    intro s rep side hs
    cases s with
    | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hs
    | bip1A i =>
      obtain ⟨rfl, rfl⟩ := by simpa [bipGroup] using hs
      have hmem : φ (.bip1A i) ∈ sets.2.2.1 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets] at hmem
      split_ifs at hmem with hp1
      · exact ⟨hp1_bip hp1, (Finset.mem_sdiff.mp hmem).1⟩
      · simp at hmem
    | bip1B i =>
      obtain ⟨rfl, rfl⟩ := by simpa [bipGroup] using hs
      have hmem : φ (.bip1B i) ∈ sets.2.2.2.1 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets] at hmem
      split_ifs at hmem with hp1
      · exact ⟨hp1_bip hp1, (Finset.mem_sdiff.mp hmem).1⟩
      · simp at hmem
    | bip2A i =>
      obtain ⟨rfl, rfl⟩ := by simpa [bipGroup] using hs
      have hmem : φ (.bip2A i) ∈ sets.2.2.2.2.1 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets] at hmem
      split_ifs at hmem with hp2
      · exact ⟨(hp2_bip hp2).1, (Finset.mem_sdiff.mp hmem).1⟩
      · simp at hmem
    | bip2B i =>
      obtain ⟨rfl, rfl⟩ := by simpa [bipGroup] using hs
      have hmem : φ (.bip2B i) ∈ sets.2.2.2.2.2 :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      dsimp only [sets, etaSets] at hmem
      split_ifs at hmem with hp2
      · exact ⟨(hp2_bip hp2).1, (Finset.mem_sdiff.mp hmem).1⟩
      · simp at hmem
    | unmA k i =>
      obtain ⟨rfl, rfl⟩ := by simpa [bipGroup] using hs
      have hmem : φ (.unmA k i) ∈ etaShore₀ u (repOf k) := by
        have hk_lt : k.1 < comps.length := by simpa [c, mkEtaEnc_unm, comps] using k.isLt
        have hm : φ (.unmA k i) ∈ (comps[k.1]'hk_lt).1 :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rwa [hcomp_k k] at hm
      exact ⟨((etaUnmReps_mem_iff u M _).mp (hrep_mem k)).1, hmem⟩
    | unmB k i =>
      obtain ⟨rfl, rfl⟩ := by simpa [bipGroup] using hs
      have hmem : φ (.unmB k i) ∈ etaShore₁ u (repOf k) := by
        have hk_lt : k.1 < comps.length := by simpa [c, mkEtaEnc_unm, comps] using k.isLt
        have hm : φ (.unmB k i) ∈ (comps[k.1]'hk_lt).2 :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rwa [hcomp_k k] at hm
      exact ⟨((etaUnmReps_mem_iff u M _).mp (hrep_mem k)).1, hmem⟩
  have hbip_memB : ∀ {s : EtaSlot c.1} {rep : Fin n} {side : Bool},
      bipGroup s = some (rep, side) → φ s ∈ etaBipVerts u := by
    intro s rep side hs
    obtain ⟨_, hsh⟩ := hbip_spec hs
    cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hsh
    · exact etaShore₀_subset_bip u _ hsh
    · exact etaShore₁_subset_bip u _ hsh
  have hsort_inj : ∀ (S : Finset (Fin n)) (i j : Fin S.card),
      (S.sort (· ≤ ·))[i.1]'(by rw [S.length_sort]; exact i.isLt) =
      (S.sort (· ≤ ·))[j.1]'(by rw [S.length_sort]; exact j.isLt) → i = j := fun S i j h ↦
    Fin.ext ((S.sort_nodup (· ≤ ·)).getElem_inj_iff.mp h)
  have hm1_of_b1A : Fin (c.1.2.1 2) → m₁ ∈ M := fun i ↦ by
    have hm : φ (.bip1A i) ∈ sets.2.2.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    dsimp only [sets, etaSets] at hm; split_ifs at hm with hp1
    · exact hm1_of_used (by
        have hkc : kind ≠ .cube := by
          dsimp only [etaPos1] at hp1; split_ifs at hp1 with h; exact h
        simp only [c, mkEtaEnc_kind, EtaSlot.used_mark1]; exact decide_eq_true hkc)
    · simp at hm
  have hm1_of_b1B : Fin (c.1.2.1 3) → m₁ ∈ M := fun i ↦ by
    have hm : φ (.bip1B i) ∈ sets.2.2.2.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    dsimp only [sets, etaSets] at hm; split_ifs at hm with hp1
    · exact hm1_of_used (by
        have hkc : kind ≠ .cube := by
          dsimp only [etaPos1] at hp1; split_ifs at hp1 with h; exact h
        simp only [c, mkEtaEnc_kind, EtaSlot.used_mark1]; exact decide_eq_true hkc)
    · simp at hm
  have hm2_of_b2A : Fin (c.1.2.1 4) → m₂ ∈ M := fun i ↦ by
    have hm : φ (.bip2A i) ∈ sets.2.2.2.2.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    dsimp only [sets, etaSets] at hm; split_ifs at hm with hp2
    · exact hm2_of_used (by
        have hkp : kind = .prod := by
          by_contra hne; simp [etaPos2, hne] at hp2
        simp only [c, mkEtaEnc_kind, EtaSlot.used_mark2]; exact decide_eq_true hkp)
    · simp at hm
  have hm2_of_b2B : Fin (c.1.2.1 5) → m₂ ∈ M := fun i ↦ by
    have hm : φ (.bip2B i) ∈ sets.2.2.2.2.2 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    dsimp only [sets, etaSets] at hm; split_ifs at hm with hp2
    · exact hm2_of_used (by
        have hkp : kind = .prod := by
          by_contra hne; simp [etaPos2, hne] at hp2
        simp only [c, mkEtaEnc_kind, EtaSlot.used_mark2]; exact decide_eq_true hkp)
    · simp at hm
  have hφ_m1 : φ .mark1 = m₁ := mkEtaMap_mark1 u hnc kind m₁ m₂ hm_ne
  have hφ_m2 : φ .mark2 = m₂ := mkEtaMap_mark2 u hnc kind m₁ m₂ hm_ne
  intro s₁ s₂ hu₁ hu₂ heq
  change φ s₁ = φ s₂ at heq
  by_cases hm₁ : s₁ = .mark1 ∨ s₁ = .mark2
  · rcases hm₁ with rfl | rfl
    · by_cases hm₂ : s₂ = .mark1 ∨ s₂ = .mark2
      · rcases hm₂ with rfl | rfl
        · rfl
        · have hkp : kind = .prod := by
            cases kind <;> simp [mkEtaEnc_kind, EtaSlot.used_mark2] at hu₂ ⊢
          exact (hm_ne hkp (hφ_m1.symm.trans (heq.trans hφ_m2))).elim
      · push Not at hm₂
        exact (hnotM s₂ hm₂.1 hm₂.2 (heq ▸ hφ_m1.symm ▸ hm1_of_used hu₁)).elim
    · by_cases hm₂ : s₂ = .mark1 ∨ s₂ = .mark2
      · rcases hm₂ with rfl | rfl
        · have hkp : kind = .prod := by
            cases kind <;> simp [mkEtaEnc_kind, EtaSlot.used_mark2] at hu₁ ⊢
          exact (hm_ne hkp (hφ_m1.symm.trans (heq.symm.trans hφ_m2))).elim
        · rfl
      · push Not at hm₂
        exact (hnotM s₂ hm₂.1 hm₂.2 (heq ▸ hφ_m2.symm ▸ hm2_of_used hu₁)).elim
  · push Not at hm₁
    by_cases hm₂ : s₂ = .mark1 ∨ s₂ = .mark2
    · rcases hm₂ with rfl | rfl
      · exact (hnotM s₁ hm₁.1 hm₁.2 (heq.symm ▸ hφ_m1.symm ▸ hm1_of_used hu₂)).elim
      · exact (hnotM s₁ hm₁.1 hm₁.2 (heq.symm ▸ hφ_m2.symm ▸ hm2_of_used hu₂)).elim
    · push Not at hm₂
      have hnot_lin_loop : ∀ i j, φ (.lin i) = φ (.loop j) → False := fun i j h ↦
        hlin_disj _ (hlin_mem i) (h ▸ (Finset.mem_filter.mp (hloop_mem j)).1)
      have hnot_lin_bip : ∀ i s rep side, bipGroup s = some (rep, side) →
          φ (.lin i) = φ s → False := fun i s rep side hs h ↦
        hlin_disj _ (hlin_mem i) (h ▸ Finset.sdiff_subset (hbip_memB hs))
      have hnot_loop_bip : ∀ i s rep side, bipGroup s = some (rep, side) →
          φ (.loop i) = φ s → False := fun i s rep side hs h ↦
        (Finset.mem_sdiff.mp (hbip_memB hs)).2 (h ▸ hloop_mem i)
      cases hbg₁ : bipGroup s₁ with
      | none =>
        cases hbg₂ : bipGroup s₂ with
        | none =>
          cases s₁ with
          | mark1 => exact (hm₁.1 rfl).elim
          | mark2 => exact (hm₁.2 rfl).elim
          | lin i =>
            cases s₂ with
            | mark1 => exact (hm₂.1 rfl).elim
            | mark2 => exact (hm₂.2 rfl).elim
            | lin j => exact congrArg EtaSlot.lin (hsort_inj _ _ _ heq)
            | loop j => exact (hnot_lin_loop _ _ heq).elim
            | bip1A _ | bip1B _ | bip2A _ | bip2B _ | unmA _ _ | unmB _ _ =>
              simp [bipGroup] at hbg₂
          | loop i =>
            cases s₂ with
            | mark1 => exact (hm₂.1 rfl).elim
            | mark2 => exact (hm₂.2 rfl).elim
            | lin j => exact (hnot_lin_loop _ _ heq.symm).elim
            | loop j => exact congrArg EtaSlot.loop (hsort_inj _ _ _ heq)
            | bip1A _ | bip1B _ | bip2A _ | bip2B _ | unmA _ _ | unmB _ _ =>
              simp [bipGroup] at hbg₂
          | bip1A _ | bip1B _ | bip2A _ | bip2B _ | unmA _ _ | unmB _ _ =>
            simp [bipGroup] at hbg₁
        | some p₂ =>
          cases s₁ with
          | mark1 => exact (hm₁.1 rfl).elim
          | mark2 => exact (hm₁.2 rfl).elim
          | lin i => exact (hnot_lin_bip i s₂ p₂.1 p₂.2 hbg₂ heq).elim
          | loop i => exact (hnot_loop_bip i s₂ p₂.1 p₂.2 hbg₂ heq).elim
          | bip1A _ | bip1B _ | bip2A _ | bip2B _ | unmA _ _ | unmB _ _ =>
            simp [bipGroup] at hbg₁
      | some p₁ =>
        cases hbg₂ : bipGroup s₂ with
        | none =>
          cases s₂ with
          | mark1 => exact (hm₂.1 rfl).elim
          | mark2 => exact (hm₂.2 rfl).elim
          | lin i => exact (hnot_lin_bip i s₁ p₁.1 p₁.2 hbg₁ heq.symm).elim
          | loop i => exact (hnot_loop_bip i s₁ p₁.1 p₁.2 hbg₁ heq.symm).elim
          | bip1A _ | bip1B _ | bip2A _ | bip2B _ | unmA _ _ | unmB _ _ =>
            simp [bipGroup] at hbg₂
        | some p₂ =>
          obtain ⟨hrep₁B, hsh₁⟩ := hbip_spec hbg₁
          obtain ⟨hrep₂B, hsh₂⟩ := hbip_spec hbg₂
          have hzC₁ : φ s₁ ∈ etaComp u p₁.1 := by
            cases hsd : p₁.2
            · exact Finset.mem_union_left _ (by simpa [hsd] using hsh₁)
            · exact Finset.mem_union_right _ (by simpa [hsd] using hsh₁)
          have hzC₂ : φ s₂ ∈ etaComp u p₂.1 := by
            cases hsd : p₂.2
            · exact Finset.mem_union_left _ (by simpa [hsd] using hsh₂)
            · exact Finset.mem_union_right _ (by simpa [hsd] using hsh₂)
          have hcomp_eq : etaComp u p₁.1 = etaComp u p₂.1 :=
            ((etaComp_eq_of_mem hzC₁).1.symm).trans (heq ▸ (etaComp_eq_of_mem hzC₂).1)
          have hsame_side_of_rep : p₁.1 = p₂.1 → p₁.2 = p₂.2 := by
            intro hrep
            rw [hrep] at hsh₁
            cases h1 : p₁.2 <;> cases h2 : p₂.2
            · rfl
            · exfalso
              have hs1_0 : φ s₁ ∈ etaShore₀ u p₂.1 := by simpa [h1] using hsh₁
              have hs2_1 : φ s₂ ∈ etaShore₁ u p₂.1 := by simpa [h2] using hsh₂
              exact Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hrep₂B)
                hs1_0 (heq ▸ hs2_1)
            · exfalso
              have hs1_1 : φ s₁ ∈ etaShore₁ u p₂.1 := by simpa [h1] using hsh₁
              have hs2_0 : φ s₂ ∈ etaShore₀ u p₂.1 := by simpa [h2] using hsh₂
              exact Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hrep₂B)
                (heq ▸ hs2_0) hs1_1
            · rfl
          have hno_b1_b2 : ∀ s₁' s₂' : EtaSlot c.1,
              (∃ i, s₁' = EtaSlot.bip1A i) ∨ (∃ i, s₁' = EtaSlot.bip1B i) →
              (∃ j, s₂' = EtaSlot.bip2A j) ∨ (∃ j, s₂' = EtaSlot.bip2B j) →
              etaComp u m₁ = etaComp u m₂ → False := by
            intro s₁' s₂' hs₁' hs₂' hce
            have hm1_b : m₁ ∈ etaBipVerts u := by
              rcases hs₁' with ⟨i₁, rfl⟩ | ⟨i₁, rfl⟩
              · exact (hbip_spec (s := EtaSlot.bip1A i₁) rfl).1
              · exact (hbip_spec (s := EtaSlot.bip1B i₁) rfl).1
            have hm2_b : m₂ ∈ etaBipVerts u := by
              rcases hs₂' with ⟨i₂, rfl⟩ | ⟨i₂, rfl⟩
              · exact (hbip_spec (s := EtaSlot.bip2A i₂) rfl).1
              · exact (hbip_spec (s := EtaSlot.bip2B i₂) rfl).1
            have hp2_val : etaPos2 u kind m₁ m₂ = .bip2A := by
              rcases hs₂' with ⟨j, rfl⟩ | ⟨j, rfl⟩
              · have hm : φ (.bip2A j) ∈ sets.2.2.2.2.1 :=
                  (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
                dsimp only [sets, etaSets] at hm; split_ifs at hm with hp2
                · exact hp2
                · simp at hm
              · have hm : φ (.bip2B j) ∈ sets.2.2.2.2.2 :=
                  (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
                dsimp only [sets, etaSets] at hm; split_ifs at hm with hp2
                · exact hp2
                · simp at hm
            exact (hp2_bip hp2_val).2 hm1_b (hce ▸ etaComp_mem_self hm2_b)
          have hno_mark_unm : ∀ k (m : Fin n),
              m ∈ M → m ∈ etaBipVerts u → etaComp u m = etaComp u (repOf k) → False := by
            intro k m hmM hmB hce
            have hm_rep : m ∈ etaComp u (repOf k) := hce ▸ etaComp_mem_self hmB
            exact Finset.disjoint_left.mp ((etaUnmReps_mem_iff u M _).mp (hrep_mem k)).2.2
              hm_rep hmM
          cases s₁ with
          | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₁
          | bip1A i₁ =>
            cases s₂ with
            | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₂
            | bip1A i₂ => exact congrArg EtaSlot.bip1A (hsort_inj _ _ _ heq)
            | bip1B i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact absurd (hsame_side_of_rep rfl) (by simp)
            | bip2A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_b1_b2 (.bip1A i₁) (.bip2A j₂) (Or.inl ⟨i₁, rfl⟩)
                (Or.inl ⟨j₂, rfl⟩) hcomp_eq).elim
            | bip2B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_b1_b2 (.bip1A i₁) (.bip2B j₂) (Or.inl ⟨i₁, rfl⟩)
                (Or.inr ⟨j₂, rfl⟩) hcomp_eq).elim
            | unmA k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₂ m₁ (hm1_of_b1A i₁) hrep₁B hcomp_eq).elim
            | unmB k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₂ m₁ (hm1_of_b1A i₁) hrep₁B hcomp_eq).elim
          | bip1B i₁ =>
            cases s₂ with
            | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₂
            | bip1A i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact absurd (hsame_side_of_rep rfl) (by simp)
            | bip1B i₂ => exact congrArg EtaSlot.bip1B (hsort_inj _ _ _ heq)
            | bip2A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_b1_b2 (.bip1B i₁) (.bip2A j₂) (Or.inr ⟨i₁, rfl⟩)
                (Or.inl ⟨j₂, rfl⟩) hcomp_eq).elim
            | bip2B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_b1_b2 (.bip1B i₁) (.bip2B j₂) (Or.inr ⟨i₁, rfl⟩)
                (Or.inr ⟨j₂, rfl⟩) hcomp_eq).elim
            | unmA k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₂ m₁ (hm1_of_b1B i₁) hrep₁B hcomp_eq).elim
            | unmB k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₂ m₁ (hm1_of_b1B i₁) hrep₁B hcomp_eq).elim
          | bip2A i₁ =>
            cases s₂ with
            | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₂
            | bip1A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_b1_b2 (.bip1A j₂) (.bip2A i₁) (Or.inl ⟨j₂, rfl⟩)
                (Or.inl ⟨i₁, rfl⟩) hcomp_eq.symm).elim
            | bip1B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_b1_b2 (.bip1B j₂) (.bip2A i₁) (Or.inr ⟨j₂, rfl⟩)
                (Or.inl ⟨i₁, rfl⟩) hcomp_eq.symm).elim
            | bip2A i₂ => exact congrArg EtaSlot.bip2A (hsort_inj _ _ _ heq)
            | bip2B i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact absurd (hsame_side_of_rep rfl) (by simp)
            | unmA k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₂ m₂ (hm2_of_b2A i₁) hrep₁B hcomp_eq).elim
            | unmB k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₂ m₂ (hm2_of_b2A i₁) hrep₁B hcomp_eq).elim
          | bip2B i₁ =>
            cases s₂ with
            | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₂
            | bip1A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_b1_b2 (.bip1A j₂) (.bip2B i₁) (Or.inl ⟨j₂, rfl⟩)
                (Or.inr ⟨i₁, rfl⟩) hcomp_eq.symm).elim
            | bip1B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_b1_b2 (.bip1B j₂) (.bip2B i₁) (Or.inr ⟨j₂, rfl⟩)
                (Or.inr ⟨i₁, rfl⟩) hcomp_eq.symm).elim
            | bip2A i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact absurd (hsame_side_of_rep rfl) (by simp)
            | bip2B i₂ => exact congrArg EtaSlot.bip2B (hsort_inj _ _ _ heq)
            | unmA k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₂ m₂ (hm2_of_b2B i₁) hrep₁B hcomp_eq).elim
            | unmB k₂ j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₂ m₂ (hm2_of_b2B i₁) hrep₁B hcomp_eq).elim
          | unmA k₁ i₁ =>
            cases s₂ with
            | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₂
            | bip1A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₁ m₁ (hm1_of_b1A j₂) hrep₂B hcomp_eq.symm).elim
            | bip1B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₁ m₁ (hm1_of_b1B j₂) hrep₂B hcomp_eq.symm).elim
            | bip2A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₁ m₂ (hm2_of_b2A j₂) hrep₂B hcomp_eq.symm).elim
            | bip2B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₁ m₂ (hm2_of_b2B j₂) hrep₂B hcomp_eq.symm).elim
            | unmA k₂ i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              have hreq : repOf k₁ = repOf k₂ := le_antisymm
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₁)).2.1 (repOf k₂)
                  (hcomp_eq ▸ etaComp_mem_self hrep₂B))
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₂)).2.1 (repOf k₁)
                  (hcomp_eq.symm ▸ etaComp_mem_self hrep₁B))
              have hk_eq : k₁ = k₂ := Fin.ext ((reps.sort_nodup (· ≤ ·)).getElem_inj_iff.mp hreq)
              subst hk_eq
              have hi_eq : i₁ = i₂ := Fin.ext
                (((comps[k₁.1]'_).1.sort_nodup (· ≤ ·)).getElem_inj_iff.mp heq)
              subst hi_eq; rfl
            | unmB k₂ i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              have hreq : repOf k₁ = repOf k₂ := le_antisymm
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₁)).2.1 (repOf k₂)
                  (hcomp_eq ▸ etaComp_mem_self hrep₂B))
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₂)).2.1 (repOf k₁)
                  (hcomp_eq.symm ▸ etaComp_mem_self hrep₁B))
              have hk_eq : k₁ = k₂ := Fin.ext ((reps.sort_nodup (· ≤ ·)).getElem_inj_iff.mp hreq)
              subst hk_eq
              exact absurd (hsame_side_of_rep rfl) (by simp)
          | unmB k₁ i₁ =>
            cases s₂ with
            | mark1 | mark2 | lin _ | loop _ => simp [bipGroup] at hbg₂
            | bip1A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₁ m₁ (hm1_of_b1A j₂) hrep₂B hcomp_eq.symm).elim
            | bip1B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₁ m₁ (hm1_of_b1B j₂) hrep₂B hcomp_eq.symm).elim
            | bip2A j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              exact (hno_mark_unm k₁ m₂ (hm2_of_b2A j₂) hrep₂B hcomp_eq.symm).elim
            | bip2B j₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              exact (hno_mark_unm k₁ m₂ (hm2_of_b2B j₂) hrep₂B hcomp_eq.symm).elim
            | unmA k₂ i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, hfalse⟩ := hbg₂
              have hreq : repOf k₁ = repOf k₂ := le_antisymm
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₁)).2.1 (repOf k₂)
                  (hcomp_eq ▸ etaComp_mem_self hrep₂B))
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₂)).2.1 (repOf k₁)
                  (hcomp_eq.symm ▸ etaComp_mem_self hrep₁B))
              have hk_eq : k₁ = k₂ := Fin.ext ((reps.sort_nodup (· ≤ ·)).getElem_inj_iff.mp hreq)
              subst hk_eq
              exact absurd (hsame_side_of_rep rfl) (by simp)
            | unmB k₂ i₂ =>
              obtain ⟨rfl, rfl⟩ := hbg₁; obtain ⟨rfl, htrue⟩ := hbg₂
              have hreq : repOf k₁ = repOf k₂ := le_antisymm
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₁)).2.1 (repOf k₂)
                  (hcomp_eq ▸ etaComp_mem_self hrep₂B))
                (((etaUnmReps_mem_iff u M _).mp (hrep_mem k₂)).2.1 (repOf k₁)
                  (hcomp_eq.symm ▸ etaComp_mem_self hrep₁B))
              have hk_eq : k₁ = k₂ := Fin.ext ((reps.sort_nodup (· ≤ ·)).getElem_inj_iff.mp hreq)
              subst hk_eq
              have hi_eq : i₁ = i₂ := Fin.ext
                (((comps[k₁.1]'_).2.sort_nodup (· ≤ ·)).getElem_inj_iff.mp heq)
              subst hi_eq; rfl

end EtaMapConstruction

end Papers.arxiv_2610_23478

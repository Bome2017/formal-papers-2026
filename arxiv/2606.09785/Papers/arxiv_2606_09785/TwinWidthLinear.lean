module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09785.MixedMinors
public import Papers.arxiv_2606_09785.WelzlOrders
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Basic

/-!
# Bounded Twin-Width Implies Linear Neighborhood Complexity

This module proves unconditionally under standard Lean axioms that every finite graph of
twin-width at most `d` (`SimpleGraph.HasBoundedTwinWidth G d`) admits a vertex ordering avoiding
`(2 * d + 5)`-mixed minors (extracted from `Trigraph.HasContractionSeq d`), and hence by
`Papers.«arxiv-2606.09785».MixedMinors` has linear neighborhood complexity
`η_G(m) ≤ twinWidthLinearConst d * m` (`MR4623907`), yielding `O(n log² n)` biclique
decompositions (answering the question of `[CY25]`).
-/

namespace Papers.arxiv_2606_09785

public section

universe u

section ContractionMixedMinor

private def inHalfOpen (I : ℕ × ℕ) (i : ℕ) : Prop := I.1 ≤ i ∧ i < I.2

private def BagHomogeneous {V : Type u} {n : ℕ} (T : Trigraph V) (σ : Fin n ≃ V)
    (I J : ℕ × ℕ) : Prop :=
  (∀ (i j : Fin n), inHalfOpen I i.1 → inHalfOpen J j.1 → T.Adj (σ i) (σ j)) ∨
  (∀ (i j : Fin n), inHalfOpen I i.1 → inHalfOpen J j.1 → ¬ T.Union (σ i) (σ j))

private def BagMixed {V : Type u} {n : ℕ} (T : Trigraph V) (σ : Fin n ≃ V)
    (I J : ℕ × ℕ) : Prop := ¬ BagHomogeneous T σ I J

private lemma trigraph_union_comm {V : Type*} (T : Trigraph V) {x y : V} :
    T.Union x y ↔ T.Union y x :=
  ⟨fun h ↦ h.imp T.adj_comm.mp T.red_comm.mp, fun h ↦ h.imp T.adj_comm.mpr T.red_comm.mpr⟩

private structure IntervalPartitionSeq {V : Type u} {n : ℕ} (T : Trigraph V) (d : ℕ) where
  σ : Fin n ≃ V
  stages : List (Finset (ℕ × ℕ))
  stages_ne : stages ≠ []
  head_singletons : stages.head stages_ne = (Finset.range n).image fun i ↦ (i, i + 1)
  last_full : stages.getLast stages_ne = {(0, n)}
  valid_interval : ∀ P ∈ stages, ∀ I ∈ P, I.1 < I.2 ∧ I.2 ≤ n
  partition : ∀ P ∈ stages, ∀ i : Fin n, ∃! I ∈ P, inHalfOpen I i.1
  red_bounded : ∀ P ∈ stages, ∀ I ∈ P,
    ∀ [DecidablePred fun J ↦ J ≠ I ∧ BagMixed T σ I J],
      (P.filter fun J ↦ J ≠ I ∧ BagMixed T σ I J).card ≤ d
  step_merge : ∀ t (ht : t + 1 < stages.length),
    ∃ I_m ∈ stages[t + 1], ∃ I₁ ∈ stages[t]'(by omega), ∃ I₂ ∈ stages[t]'(by omega),
      (∀ J ∈ stages[t + 1], J ≠ I_m → J ∈ stages[t]'(by omega)) ∧
      (∀ i : Fin n, inHalfOpen I_m i.1 ↔ inHalfOpen I₁ i.1 ∨ inHalfOpen I₂ i.1)

private def liftHalfOpen (i₀ : ℕ) (I : ℕ × ℕ) : ℕ × ℕ :=
  (if I.1 ≤ i₀ then I.1 else I.1 + 1, if I.2 ≤ i₀ then I.2 else I.2 + 1)

private lemma exists_intervalPartitionSeq {V : Type u} {T : Trigraph V} {d : ℕ}
    (hseq : T.HasContractionSeq d) :
    ∀ [Fintype V], Nonempty (IntervalPartitionSeq (n := Fintype.card V) T d) := by
  induction hseq with
  | @single V' hne hsub T' d =>
    intro instF
    have hcard : Fintype.card V' = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary V',
      fun x ↦ Subsingleton.elim x _⟩
    let σ : Fin (Fintype.card V') ≃ V' := (Fintype.equivFin V').symm
    refine ⟨{
      σ := σ
      stages := [{(0, Fintype.card V')}]
      stages_ne := List.cons_ne_nil _ _
      head_singletons := by
        simp only [List.head_cons, hcard, Finset.range_one, Finset.image_singleton]
      last_full := by simp
      valid_interval := by
        intro P hP I hI
        simp only [List.mem_singleton] at hP; subst hP
        simp only [Finset.mem_singleton] at hI; subst hI
        omega
      partition := by
        intro P hP i
        simp only [List.mem_singleton] at hP; subst hP
        refine ⟨(0, Fintype.card V'), ⟨Finset.mem_singleton_self _, Nat.zero_le _, i.2⟩,
          fun J hJ ↦ Finset.mem_singleton.mp hJ.1⟩
      red_bounded := by
        intro P hP I hI _
        simp only [List.mem_singleton] at hP; subst hP
        simp only [Finset.mem_singleton] at hI; subst hI
        have hemp : ({(0, Fintype.card V')} : Finset (ℕ × ℕ)).filter
            (fun J ↦ J ≠ (0, Fintype.card V') ∧ BagMixed T' σ (0, Fintype.card V') J) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro J hJ
          rw [Finset.mem_singleton.mp hJ]
          exact fun h ↦ h.1 rfl
        simp only [hemp, Finset.card_empty, Nat.zero_le]
      step_merge := by intro t ht; simp at ht
    }⟩
  | @step V' T' d hT' u v huv hnext ih =>
    intro instF
    classical
    let _ : Fintype {x : V' // x ≠ v} := inferInstance
    obtain ⟨seq'⟩ := ih
    let n := Fintype.card V'
    have hn_eq : Fintype.card {x : V' // x ≠ v} + 1 = n := by
      have h1 : Fintype.card {x : V' // x ≠ v} = Fintype.card V' - 1 := by
        have := Fintype.card_subtype_compl (fun x : V' ↦ x = v)
        rwa [Fintype.card_subtype_eq] at this
      have hpos : 1 ≤ Fintype.card V' := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    let m := Fintype.card {x : V' // x ≠ v}
    have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨⟨u, huv⟩⟩
    have hn2 : 2 ≤ n := by omega
    let i₀Fin : Fin m := seq'.σ.symm ⟨u, huv⟩
    let i₀ : ℕ := i₀Fin.1
    have hi₀_lt : i₀ < m := i₀Fin.2
    have hi₀_val : (seq'.σ i₀Fin).1 = u := by simp [i₀Fin]
    let proj : Fin n → Fin m := fun i ↦
      if h : i.1 ≤ i₀ then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    have hproj_val : ∀ i : Fin n, (proj i).1 = if i.1 ≤ i₀ then i.1 else i.1 - 1 := fun i ↦ by
      dsimp only [proj]; split_ifs <;> rfl
    have hproj_in : ∀ (I' : ℕ × ℕ), I'.1 < I'.2 → I'.2 ≤ m →
        ∀ i : Fin n, inHalfOpen (liftHalfOpen i₀ I') i.1 ↔ inHalfOpen I' (proj i).1 := by
      intro I' hlt hle i
      rw [inHalfOpen, inHalfOpen, hproj_val]
      dsimp only [liftHalfOpen]
      split_ifs <;> omega
    let toV : Fin n → V' := fun i ↦
      if i.1 = i₀ + 1 then v else (seq'.σ (proj i)).1
    let ofV : V' → Fin n := fun x ↦
      if hx : x = v then ⟨i₀ + 1, by omega⟩
      else
        let k := (seq'.σ.symm ⟨x, hx⟩).1
        if k ≤ i₀ then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
    have hleft : Function.LeftInverse ofV toV := by
      intro i
      dsimp only [toV, ofV]
      by_cases hi1 : i.1 = i₀ + 1
      · simp only [hi1, ↓reduceIte, ↓reduceDIte]; exact Fin.ext hi1.symm
      · simp only [hi1, ↓reduceIte]
        have hne : (seq'.σ (proj i)).1 ≠ v := (seq'.σ (proj i)).2
        simp only [hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        apply Fin.ext
        split_ifs with hle
        · change (proj i).1 = i.1; rw [hproj_val] at hle ⊢; split_ifs at hle ⊢ <;> omega
        · change (proj i).1 + 1 = i.1; rw [hproj_val] at hle ⊢; split_ifs at hle ⊢ <;> omega
    have hright : Function.RightInverse ofV toV := by
      intro x
      dsimp only [toV, ofV]
      by_cases hx : x = v
      · simp only [hx, ↓reduceDIte, ↓reduceIte]
      · simp only [hx, ↓reduceDIte]
        by_cases h1 : (seq'.σ.symm ⟨x, hx⟩).1 ≤ i₀
        · simp only [h1, ↓reduceIte]
          have hne : (seq'.σ.symm ⟨x, hx⟩).1 ≠ i₀ + 1 := by omega
          simp only [hne, ↓reduceIte]
          have hproj : proj ⟨(seq'.σ.symm ⟨x, hx⟩).1, by omega⟩ = seq'.σ.symm ⟨x, hx⟩ := by
            apply Fin.ext; rw [hproj_val]; simp only [h1, ↓reduceIte]
          rw [hproj, Equiv.apply_symm_apply]
        · simp only [h1, ↓reduceIte]
          have hne : (seq'.σ.symm ⟨x, hx⟩).1 + 1 ≠ i₀ + 1 := by omega
          simp only [hne, ↓reduceIte]
          have hproj : proj ⟨(seq'.σ.symm ⟨x, hx⟩).1 + 1, by omega⟩ = seq'.σ.symm ⟨x, hx⟩ := by
            apply Fin.ext; rw [hproj_val]
            have hnot : ¬ ((seq'.σ.symm ⟨x, hx⟩).1 + 1 ≤ i₀) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
          rw [hproj, Equiv.apply_symm_apply]
    let σ : Fin n ≃ V' := ⟨toV, ofV, hleft, hright⟩
    have hσ_i₀ : σ ⟨i₀, by omega⟩ = u := by
      dsimp only [σ, Equiv.coe_fn_mk, toV]
      have hne : i₀ ≠ i₀ + 1 := by omega
      simp only [hne, ↓reduceIte]
      have hp : proj ⟨i₀, by omega⟩ = i₀Fin := by
        apply Fin.ext; rw [hproj_val]; simp only [le_refl, ↓reduceIte, i₀]
      rw [hp, hi₀_val]
    have hσ_i₀1 : σ ⟨i₀ + 1, by omega⟩ = v := by
      dsimp only [σ, Equiv.coe_fn_mk, toV]; simp
    have hσ_other : ∀ i : Fin n, i.1 ≠ i₀ → i.1 ≠ i₀ + 1 → σ i = (seq'.σ (proj i)).1 := by
      intro i _ h2; dsimp only [σ, Equiv.coe_fn_mk, toV]; simp [h2]
    have hproj_u : ∀ i : Fin n, (seq'.σ (proj i)).1 = u ↔ i.1 = i₀ ∨ i.1 = i₀ + 1 := by
      intro i
      have h1 : (seq'.σ (proj i)).1 = u ↔ seq'.σ (proj i) = ⟨u, huv⟩ :=
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [h1, show (⟨u, huv⟩ : {x : V' // x ≠ v}) = seq'.σ i₀Fin from
          (Equiv.apply_symm_apply _ _).symm,
        seq'.σ.injective.eq_iff, Fin.ext_iff, hproj_val]
      dsimp only [i₀]
      split_ifs <;> omega
    have hmixed_iff : ∀ {I' J' : ℕ × ℕ}, I'.1 < I'.2 → I'.2 ≤ m → J'.1 < J'.2 → J'.2 ≤ m →
        (∀ k : Fin m, ¬ (inHalfOpen I' k.1 ∧ inHalfOpen J' k.1)) →
        (BagMixed T' σ (liftHalfOpen i₀ I') (liftHalfOpen i₀ J') ↔
          BagMixed (T'.contract huv) seq'.σ I' J') := by
      intro I' J' hI1 hI2 hJ1 hJ2 hdisj
      have hproj_surj : ∀ k : Fin m, ∃ i : Fin n, proj i = k ∧ σ i = (seq'.σ k).1 := by
        intro k
        by_cases hk : k.1 ≤ i₀
        · refine ⟨⟨k.1, by omega⟩, ?_, ?_⟩
          · apply Fin.ext; rw [hproj_val]; simp only [hk, ↓reduceIte]
          · dsimp only [σ, Equiv.coe_fn_mk, toV]
            have hne : k.1 ≠ i₀ + 1 := by omega
            have hp : proj ⟨k.1, by omega⟩ = k := by
              apply Fin.ext; rw [hproj_val]; simp only [hk, ↓reduceIte]
            simp only [hne, ↓reduceIte, hp]
        · refine ⟨⟨k.1 + 1, by omega⟩, ?_, ?_⟩
          · apply Fin.ext; rw [hproj_val]
            have hnot : ¬ (k.1 + 1 ≤ i₀) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
          · dsimp only [σ, Equiv.coe_fn_mk, toV]
            have hne : k.1 + 1 ≠ i₀ + 1 := by omega
            have hp : proj ⟨k.1 + 1, by omega⟩ = k := by
              apply Fin.ext; rw [hproj_val]
              have hnot : ¬ (k.1 + 1 ≤ i₀) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
            simp only [hne, ↓reduceIte, hp]
      have hAdj : (∀ (i j : Fin n), inHalfOpen (liftHalfOpen i₀ I') i.1 →
            inHalfOpen (liftHalfOpen i₀ J') j.1 → T'.Adj (σ i) (σ j)) ↔
          (∀ (a b : Fin m), inHalfOpen I' a.1 → inHalfOpen J' b.1 →
            (T'.contract huv).Adj (seq'.σ a) (seq'.σ b)) := by
        constructor
        · intro hall a b ha hb
          have hab_ne : a ≠ b := fun h ↦ hdisj a ⟨ha, h ▸ hb⟩
          by_cases ha0 : (seq'.σ a).1 = u
          · have ha_eq : a = i₀Fin := seq'.σ.injective (Subtype.ext (ha0.trans hi₀_val.symm))
            have hb0 : (seq'.σ b).1 ≠ u := fun h ↦
              hab_ne (ha_eq.trans (seq'.σ.injective (Subtype.ext (h.trans hi₀_val.symm))).symm)
            rw [Trigraph.contract_adj_left huv ha0 hb0]
            obtain ⟨j, rfl, hjσ⟩ := hproj_surj b
            have hjJ : inHalfOpen (liftHalfOpen i₀ J') j.1 := (hproj_in J' hJ1 hJ2 j).mpr hb
            have hi0I : inHalfOpen (liftHalfOpen i₀ I') i₀ :=
              (hproj_in I' hI1 hI2 ⟨i₀, by omega⟩).mpr (by
                rw [hproj_val]; simpa only [Fin.val_mk, le_refl, ↓reduceIte, ha_eq] using ha)
            have hi1I : inHalfOpen (liftHalfOpen i₀ I') (i₀ + 1) :=
              (hproj_in I' hI1 hI2 ⟨i₀ + 1, by omega⟩).mpr (by
                rw [hproj_val]
                have hnot : ¬ (i₀ + 1 ≤ i₀) := by omega
                simpa only [Fin.val_mk, hnot, ↓reduceIte, Nat.add_sub_cancel, ha_eq] using ha)
            have h1 := hall ⟨i₀, by omega⟩ j hi0I hjJ
            have h2 := hall ⟨i₀ + 1, by omega⟩ j hi1I hjJ
            rw [hσ_i₀, hjσ] at h1
            rw [hσ_i₀1, hjσ] at h2
            exact ⟨h1, h2⟩
          · by_cases hb0 : (seq'.σ b).1 = u
            · have hb_eq : b = i₀Fin := seq'.σ.injective (Subtype.ext (hb0.trans hi₀_val.symm))
              rw [Trigraph.contract_adj_right huv ha0 hb0]
              obtain ⟨i, rfl, hiσ⟩ := hproj_surj a
              have hiI : inHalfOpen (liftHalfOpen i₀ I') i.1 := (hproj_in I' hI1 hI2 i).mpr ha
              have hj0J : inHalfOpen (liftHalfOpen i₀ J') i₀ :=
                (hproj_in J' hJ1 hJ2 ⟨i₀, by omega⟩).mpr (by
                  rw [hproj_val]; simpa only [Fin.val_mk, le_refl, ↓reduceIte, hb_eq] using hb)
              have hj1J : inHalfOpen (liftHalfOpen i₀ J') (i₀ + 1) :=
                (hproj_in J' hJ1 hJ2 ⟨i₀ + 1, by omega⟩).mpr (by
                  rw [hproj_val]
                  have hnot : ¬ (i₀ + 1 ≤ i₀) := by omega
                  simpa only [Fin.val_mk, hnot, ↓reduceIte, Nat.add_sub_cancel, hb_eq] using hb)
              exact ⟨T'.adj_comm.mp (hiσ ▸ hσ_i₀ ▸ hall i ⟨i₀, by omega⟩ hiI hj0J),
                T'.adj_comm.mp (hiσ ▸ hσ_i₀1 ▸ hall i ⟨i₀ + 1, by omega⟩ hiI hj1J)⟩
            · rw [Trigraph.contract_adj_other huv ha0 hb0]
              obtain ⟨i, rfl, hiσ⟩ := hproj_surj a
              obtain ⟨j, rfl, hjσ⟩ := hproj_surj b
              exact hiσ ▸ hjσ ▸ hall i j ((hproj_in I' hI1 hI2 i).mpr ha)
                ((hproj_in J' hJ1 hJ2 j).mpr hb)
        · intro hall i j hi hj
          have hpi : inHalfOpen I' (proj i).1 := (hproj_in I' hI1 hI2 i).mp hi
          have hpj : inHalfOpen J' (proj j).1 := (hproj_in J' hJ1 hJ2 j).mp hj
          have hne_proj : proj i ≠ proj j := fun h ↦ hdisj (proj i) ⟨hpi, h ▸ hpj⟩
          have hc := hall (proj i) (proj j) hpi hpj
          by_cases hi0 : (seq'.σ (proj i)).1 = u
          · have hj0 : (seq'.σ (proj j)).1 ≠ u := fun h ↦
              hne_proj (seq'.σ.injective (Subtype.ext (hi0.trans h.symm)))
            rw [Trigraph.contract_adj_left huv hi0 hj0] at hc
            have hj_ne : j.1 ≠ i₀ ∧ j.1 ≠ i₀ + 1 := by
              have := (hproj_u j).not.mp hj0; tauto
            rw [hσ_other j hj_ne.1 hj_ne.2]
            rcases (hproj_u i).mp hi0 with hi_eq | hi_eq
            · have : i = ⟨i₀, by omega⟩ := Fin.ext hi_eq
              rw [this, hσ_i₀]; exact hc.1
            · have : i = ⟨i₀ + 1, by omega⟩ := Fin.ext hi_eq
              rw [this, hσ_i₀1]; exact hc.2
          · by_cases hj0 : (seq'.σ (proj j)).1 = u
            · rw [Trigraph.contract_adj_right huv hi0 hj0] at hc
              have hi_ne : i.1 ≠ i₀ ∧ i.1 ≠ i₀ + 1 := by
                have := (hproj_u i).not.mp hi0; tauto
              rw [hσ_other i hi_ne.1 hi_ne.2]
              rcases (hproj_u j).mp hj0 with hj_eq | hj_eq
              · have : j = ⟨i₀, by omega⟩ := Fin.ext hj_eq
                rw [this, hσ_i₀]; exact T'.adj_comm.mp hc.1
              · have : j = ⟨i₀ + 1, by omega⟩ := Fin.ext hj_eq
                rw [this, hσ_i₀1]; exact T'.adj_comm.mp hc.2
            · rw [Trigraph.contract_adj_other huv hi0 hj0] at hc
              have hi_ne : i.1 ≠ i₀ ∧ i.1 ≠ i₀ + 1 := by
                have := (hproj_u i).not.mp hi0; tauto
              have hj_ne : j.1 ≠ i₀ ∧ j.1 ≠ i₀ + 1 := by
                have := (hproj_u j).not.mp hj0; tauto
              rw [hσ_other i hi_ne.1 hi_ne.2, hσ_other j hj_ne.1 hj_ne.2]
              exact hc
      have hNon : (∀ (i j : Fin n), inHalfOpen (liftHalfOpen i₀ I') i.1 →
            inHalfOpen (liftHalfOpen i₀ J') j.1 → ¬ T'.Union (σ i) (σ j)) ↔
          (∀ (a b : Fin m), inHalfOpen I' a.1 → inHalfOpen J' b.1 →
            ¬ (T'.contract huv).Union (seq'.σ a) (seq'.σ b)) := by
        constructor
        · intro hall a b ha hb
          have hab_ne : a ≠ b := fun h ↦ hdisj a ⟨ha, h ▸ hb⟩
          by_cases ha0 : (seq'.σ a).1 = u
          · have ha_eq : a = i₀Fin := seq'.σ.injective (Subtype.ext (ha0.trans hi₀_val.symm))
            have hb0 : (seq'.σ b).1 ≠ u := fun h ↦
              hab_ne (ha_eq.trans (seq'.σ.injective (Subtype.ext (h.trans hi₀_val.symm))).symm)
            rw [Trigraph.contract_union_left huv ha0 hb0, not_or]
            obtain ⟨j, rfl, hjσ⟩ := hproj_surj b
            have hjJ : inHalfOpen (liftHalfOpen i₀ J') j.1 := (hproj_in J' hJ1 hJ2 j).mpr hb
            have hi0I : inHalfOpen (liftHalfOpen i₀ I') i₀ :=
              (hproj_in I' hI1 hI2 ⟨i₀, by omega⟩).mpr (by
                rw [hproj_val]; simpa only [Fin.val_mk, le_refl, ↓reduceIte, ha_eq] using ha)
            have hi1I : inHalfOpen (liftHalfOpen i₀ I') (i₀ + 1) :=
              (hproj_in I' hI1 hI2 ⟨i₀ + 1, by omega⟩).mpr (by
                rw [hproj_val]
                have hnot : ¬ (i₀ + 1 ≤ i₀) := by omega
                simpa only [Fin.val_mk, hnot, ↓reduceIte, Nat.add_sub_cancel, ha_eq] using ha)
            have h1 := hall ⟨i₀, by omega⟩ j hi0I hjJ
            have h2 := hall ⟨i₀ + 1, by omega⟩ j hi1I hjJ
            rw [hσ_i₀, hjσ] at h1
            rw [hσ_i₀1, hjσ] at h2
            exact ⟨h1, h2⟩
          · by_cases hb0 : (seq'.σ b).1 = u
            · have hb_eq : b = i₀Fin := seq'.σ.injective (Subtype.ext (hb0.trans hi₀_val.symm))
              rw [trigraph_union_comm (T'.contract huv),
                Trigraph.contract_union_left huv hb0 ha0, not_or]
              obtain ⟨i, rfl, hiσ⟩ := hproj_surj a
              have hiI : inHalfOpen (liftHalfOpen i₀ I') i.1 := (hproj_in I' hI1 hI2 i).mpr ha
              have hj0J : inHalfOpen (liftHalfOpen i₀ J') i₀ :=
                (hproj_in J' hJ1 hJ2 ⟨i₀, by omega⟩).mpr (by
                  rw [hproj_val]; simpa only [Fin.val_mk, le_refl, ↓reduceIte, hb_eq] using hb)
              have hj1J : inHalfOpen (liftHalfOpen i₀ J') (i₀ + 1) :=
                (hproj_in J' hJ1 hJ2 ⟨i₀ + 1, by omega⟩).mpr (by
                  rw [hproj_val]
                  have hnot : ¬ (i₀ + 1 ≤ i₀) := by omega
                  simpa only [Fin.val_mk, hnot, ↓reduceIte, Nat.add_sub_cancel, hb_eq] using hb)
              exact ⟨(trigraph_union_comm T').not.mpr
                  (hiσ ▸ hσ_i₀ ▸ hall i ⟨i₀, by omega⟩ hiI hj0J),
                (trigraph_union_comm T').not.mpr
                  (hiσ ▸ hσ_i₀1 ▸ hall i ⟨i₀ + 1, by omega⟩ hiI hj1J)⟩
            · rw [Trigraph.union_iff, Trigraph.contract_adj_other huv ha0 hb0,
                Trigraph.contract_red_other huv ha0 hb0, ← Trigraph.union_iff]
              obtain ⟨i, rfl, hiσ⟩ := hproj_surj a
              obtain ⟨j, rfl, hjσ⟩ := hproj_surj b
              exact hiσ ▸ hjσ ▸ hall i j ((hproj_in I' hI1 hI2 i).mpr ha)
                ((hproj_in J' hJ1 hJ2 j).mpr hb)
        · intro hall i j hi hj
          have hpi : inHalfOpen I' (proj i).1 := (hproj_in I' hI1 hI2 i).mp hi
          have hpj : inHalfOpen J' (proj j).1 := (hproj_in J' hJ1 hJ2 j).mp hj
          have hne_proj : proj i ≠ proj j := fun h ↦ hdisj (proj i) ⟨hpi, h ▸ hpj⟩
          have hc := hall (proj i) (proj j) hpi hpj
          by_cases hi0 : (seq'.σ (proj i)).1 = u
          · have hj0 : (seq'.σ (proj j)).1 ≠ u := fun h ↦
              hne_proj (seq'.σ.injective (Subtype.ext (hi0.trans h.symm)))
            rw [Trigraph.contract_union_left huv hi0 hj0, not_or] at hc
            have hj_ne : j.1 ≠ i₀ ∧ j.1 ≠ i₀ + 1 := by
              have := (hproj_u j).not.mp hj0; tauto
            rw [hσ_other j hj_ne.1 hj_ne.2]
            rcases (hproj_u i).mp hi0 with hi_eq | hi_eq
            · have : i = ⟨i₀, by omega⟩ := Fin.ext hi_eq
              rw [this, hσ_i₀]; exact hc.1
            · have : i = ⟨i₀ + 1, by omega⟩ := Fin.ext hi_eq
              rw [this, hσ_i₀1]; exact hc.2
          · by_cases hj0 : (seq'.σ (proj j)).1 = u
            · rw [trigraph_union_comm (T'.contract huv),
                Trigraph.contract_union_left huv hj0 hi0, not_or] at hc
              have hi_ne : i.1 ≠ i₀ ∧ i.1 ≠ i₀ + 1 := by
                have := (hproj_u i).not.mp hi0; tauto
              rw [hσ_other i hi_ne.1 hi_ne.2]
              rcases (hproj_u j).mp hj0 with hj_eq | hj_eq
              · have : j = ⟨i₀, by omega⟩ := Fin.ext hj_eq
                rw [this, hσ_i₀]; exact (trigraph_union_comm T').not.mp hc.1
              · have : j = ⟨i₀ + 1, by omega⟩ := Fin.ext hj_eq
                rw [this, hσ_i₀1]; exact (trigraph_union_comm T').not.mp hc.2
            · rw [Trigraph.union_iff, Trigraph.contract_adj_other huv hi0 hj0,
                Trigraph.contract_red_other huv hi0 hj0, ← Trigraph.union_iff] at hc
              have hi_ne : i.1 ≠ i₀ ∧ i.1 ≠ i₀ + 1 := by
                have := (hproj_u i).not.mp hi0; tauto
              have hj_ne : j.1 ≠ i₀ ∧ j.1 ≠ i₀ + 1 := by
                have := (hproj_u j).not.mp hj0; tauto
              rw [hσ_other i hi_ne.1 hi_ne.2, hσ_other j hj_ne.1 hj_ne.2]
              exact hc
      exact not_congr (or_congr hAdj hNon)
    let singletons : Finset (ℕ × ℕ) := (Finset.range n).image fun i ↦ (i, i + 1)
    let liftedStages : List (Finset (ℕ × ℕ)) := seq'.stages.map (Finset.image (liftHalfOpen i₀))
    let stages : List (Finset (ℕ × ℕ)) := singletons :: liftedStages
    have hlift_inj : ∀ {P' : Finset (ℕ × ℕ)}, (∀ I' ∈ P', I'.1 < I'.2 ∧ I'.2 ≤ m) →
        Set.InjOn (liftHalfOpen i₀) (P' : Set (ℕ × ℕ)) := by
      intro P' hval I₁ hI₁ I₂ hI₂ hEq
      have hv1 := hval I₁ hI₁; have hv2 := hval I₂ hI₂
      dsimp only [liftHalfOpen] at hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      split_ifs at h1 <;> split_ifs at h2 <;> exact Prod.ext (by omega) (by omega)
    refine ⟨{
      σ := σ
      stages := stages
      stages_ne := List.cons_ne_nil _ _
      head_singletons := rfl
      last_full := by
        have hl : liftedStages ≠ [] := by simp [liftedStages, seq'.stages_ne]
        rw [List.getLast_cons hl]
        simp only [liftedStages, List.getLast_map, seq'.last_full, Finset.image_singleton,
          liftHalfOpen]
        have h0 : 0 ≤ i₀ := Nat.zero_le _
        have hm_not : ¬ (Fintype.card {x : V' // x ≠ v} ≤ i₀) := by omega
        simp only [h0, hm_not, ↓reduceIte, hn_eq]
        rfl
      valid_interval := by
        intro P hP I hI
        rcases List.mem_cons.mp hP with rfl | hPl
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
          rw [Finset.mem_range] at hi; omega
        · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hPl
          obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hI
          have hv := seq'.valid_interval P' hP' I' hI'
          dsimp only [liftHalfOpen]; split_ifs <;> omega
      partition := by
        intro P hP i
        rcases List.mem_cons.mp hP with rfl | hPl
        · refine ⟨(i.1, i.1 + 1), ⟨Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩,
            le_rfl, Nat.lt_succ_self _⟩, fun J ⟨hJ, h1, h2⟩ ↦ ?_⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
          exact Prod.ext (by omega) (by omega)
        · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hPl
          obtain ⟨I', ⟨hI'P, hI'in⟩, hI'uniq⟩ := seq'.partition P' hP' (proj i)
          have hval := seq'.valid_interval P' hP' I' hI'P
          refine ⟨liftHalfOpen i₀ I', ⟨Finset.mem_image.mpr ⟨I', hI'P, rfl⟩,
            (hproj_in I' hval.1 hval.2 i).mpr hI'in⟩, fun J ⟨hJP, hJin⟩ ↦ ?_⟩
          obtain ⟨J', hJ'P, rfl⟩ := Finset.mem_image.mp hJP
          have hvalJ := seq'.valid_interval P' hP' J' hJ'P
          rw [hI'uniq J' ⟨hJ'P, (hproj_in J' hvalJ.1 hvalJ.2 i).mp hJin⟩]
      red_bounded := by
        intro P hP I hI _
        rcases List.mem_cons.mp hP with rfl | hPl
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
          rw [Finset.mem_range] at hi
          have hred_card : (Finset.univ.filter fun w : V' ↦ T'.Red (σ ⟨i, hi⟩) w).card ≤ d := by
            have h1 := (hT' (σ ⟨i, hi⟩)).2
            have hEq : T'.redNeighborSet (σ ⟨i, hi⟩) =
                ((Finset.univ.filter fun w : V' ↦ T'.Red (σ ⟨i, hi⟩) w) : Set V') := by
              ext w; simp
            rwa [hEq, Set.ncard_coe_finset] at h1
          have hcard_le : (singletons.filter fun J ↦ J ≠ (i, i + 1) ∧
              BagMixed T' σ (i, i + 1) J).card ≤
              (Finset.univ.filter fun w : V' ↦ T'.Red (σ ⟨i, hi⟩) w).card := by
            have hinj : Set.InjOn (fun J : ℕ × ℕ ↦ if h : J.1 < n then σ ⟨J.1, h⟩ else u)
                ((singletons.filter fun J ↦ J ≠ (i, i + 1) ∧ BagMixed T' σ (i, i + 1) J) :
                  Set (ℕ × ℕ)) := by
              intro J₁ hJ₁ J₂ hJ₂ hEq
              obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hJ₁).1
              obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hJ₂).1
              rw [Finset.mem_range] at hj₁ hj₂
              simp only [hj₁, hj₂, ↓reduceDIte] at hEq
              have : j₁ = j₂ := congrArg Fin.val (σ.injective hEq)
              subst this; rfl
            rw [← Finset.card_image_of_injOn hinj]
            refine Finset.card_le_card fun w hw ↦ ?_
            obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨hJs, _, hJmix⟩ := Finset.mem_filter.mp hJ
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hJs
            rw [Finset.mem_range] at hj
            simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hnotRed
            apply hJmix
            by_cases hadj : T'.Adj (σ ⟨i, hi⟩) (σ ⟨j, hj⟩)
            · left
              intro a b ha hb
              have ha_eq : a = ⟨i, hi⟩ :=
                Fin.ext (by dsimp only [inHalfOpen] at ha; change a.1 = i; omega)
              have hb_eq : b = ⟨j, hj⟩ :=
                Fin.ext (by dsimp only [inHalfOpen] at hb; change b.1 = j; omega)
              rw [ha_eq, hb_eq]; exact hadj
            · right
              intro a b ha hb
              have ha_eq : a = ⟨i, hi⟩ :=
                Fin.ext (by dsimp only [inHalfOpen] at ha; change a.1 = i; omega)
              have hb_eq : b = ⟨j, hj⟩ :=
                Fin.ext (by dsimp only [inHalfOpen] at hb; change b.1 = j; omega)
              rw [ha_eq, hb_eq, Trigraph.union_iff, not_or]
              exact ⟨hadj, hnotRed⟩
          exact hcard_le.trans hred_card
        · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hPl
          obtain ⟨I', hI'P, rfl⟩ := Finset.mem_image.mp hI
          have hvalP' := seq'.valid_interval P' hP'
          have hcard_le : ((P'.image (liftHalfOpen i₀)).filter fun J ↦
              J ≠ liftHalfOpen i₀ I' ∧ BagMixed T' σ (liftHalfOpen i₀ I') J).card ≤
              (P'.filter fun J' ↦ J' ≠ I' ∧ BagMixed (T'.contract huv) seq'.σ I' J').card := by
            rw [← Finset.card_image_of_injOn
              ((hlift_inj hvalP').mono (Finset.filter_subset _ _))]
            refine Finset.card_le_card fun J hJ ↦ ?_
            obtain ⟨hJP, hJne, hJmix⟩ := Finset.mem_filter.mp hJ
            obtain ⟨J', hJ'P, rfl⟩ := Finset.mem_image.mp hJP
            have hJ'ne : J' ≠ I' := fun h ↦ hJne (h ▸ rfl)
            have hdisj : ∀ k : Fin m, ¬ (inHalfOpen I' k.1 ∧ inHalfOpen J' k.1) := fun k ⟨h1, h2⟩ ↦
              hJ'ne ((seq'.partition P' hP' k).unique ⟨hJ'P, h2⟩ ⟨hI'P, h1⟩)
            have hmix' := (hmixed_iff (hvalP' I' hI'P).1 (hvalP' I' hI'P).2
              (hvalP' J' hJ'P).1 (hvalP' J' hJ'P).2 hdisj).mp hJmix
            exact Finset.mem_image.mpr ⟨J', Finset.mem_filter.mpr ⟨hJ'P, hJ'ne, hmix'⟩, rfl⟩
          exact hcard_le.trans (seq'.red_bounded P' hP' I' hI'P)
      step_merge := by
        intro t ht
        cases t with
        | zero =>
          have hhead : stages[1] = (seq'.stages.head seq'.stages_ne).image (liftHalfOpen i₀) := by
            dsimp only [stages, liftedStages]
            rw [List.getElem_cons_succ, List.getElem_map, List.head_eq_getElem_zero]
          rw [hhead, seq'.head_singletons]
          refine ⟨(i₀, i₀ + 2), ?_, (i₀, i₀ + 1), ?_, (i₀ + 1, i₀ + 2), ?_, ?_, ?_⟩
          · refine Finset.mem_image.mpr ⟨(i₀, i₀ + 1),
              Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀_lt, rfl⟩, ?_⟩
            dsimp only [liftHalfOpen]; simp
          · exact Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨i₀ + 1, Finset.mem_range.mpr (by omega), rfl⟩
          · intro J hJ hJne
            obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hJ
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hJ'
            rw [Finset.mem_range] at hj
            by_cases hji : j < i₀
            · have : liftHalfOpen i₀ (j, j + 1) = (j, j + 1) := by
                dsimp only [liftHalfOpen]
                split_ifs <;> exact Prod.ext (by omega) (by omega)
              rw [this]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
            · by_cases hjeq : j = i₀
              · subst hjeq; exfalso; apply hJne; dsimp only [liftHalfOpen]; simp
              · have : liftHalfOpen i₀ (j, j + 1) = (j + 1, j + 2) := by
                  dsimp only [liftHalfOpen]
                  split_ifs <;> exact Prod.ext (by omega) (by omega)
                rw [this]; exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩
          · intro i; dsimp only [inHalfOpen]; omega
        | succ t =>
          have ht' : t + 1 < seq'.stages.length := by
            simp only [stages, liftedStages, List.length_cons, List.length_map] at ht; omega
          obtain ⟨Im', hIm', I1', hI1', I2', hI2', hstay', hunion'⟩ := seq'.step_merge t ht'
          have hval1 := seq'.valid_interval _ (List.getElem_mem _) I1' hI1'
          have hval2 := seq'.valid_interval _ (List.getElem_mem _) I2' hI2'
          have hvalm := seq'.valid_interval _ (List.getElem_mem _) Im' hIm'
          refine ⟨liftHalfOpen i₀ Im', ?_, liftHalfOpen i₀ I1', ?_, liftHalfOpen i₀ I2', ?_,
            ?_, ?_⟩
          · dsimp only [stages, liftedStages]
            rw [List.getElem_cons_succ, List.getElem_map]
            exact Finset.mem_image.mpr ⟨Im', hIm', rfl⟩
          · dsimp only [stages, liftedStages]
            rw [List.getElem_cons_succ, List.getElem_map]
            exact Finset.mem_image.mpr ⟨I1', hI1', rfl⟩
          · dsimp only [stages, liftedStages]
            rw [List.getElem_cons_succ, List.getElem_map]
            exact Finset.mem_image.mpr ⟨I2', hI2', rfl⟩
          · intro J hJ hJne
            dsimp only [stages, liftedStages] at hJ ⊢
            rw [List.getElem_cons_succ, List.getElem_map] at hJ ⊢
            obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hJ
            exact Finset.mem_image.mpr ⟨J', hstay' J' hJ' (fun h ↦ hJne (h ▸ rfl)), rfl⟩
          · intro i
            rw [hproj_in Im' hvalm.1 hvalm.2 i, hproj_in I1' hval1.1 hval1.2 i,
              hproj_in I2' hval2.1 hval2.2 i]
            exact hunion' (proj i)
    }⟩

private lemma card_overlapping_le_two {k : ℕ} {cl cr : Fin k → ℕ}
    (_hcl : ∀ b, cl b ≤ cr b) (hco : ∀ a b, a < b → cr a < cl b)
    (I : ℕ × ℕ) (hno : ∀ b : Fin k, ¬ (I.1 ≤ cl b ∧ cr b < I.2)) :
    (@Finset.filter _ (fun b : Fin k ↦ ∃ c : ℕ, inHalfOpen I c ∧ cl b ≤ c ∧ c ≤ cr b)
      (Classical.decPred _) Finset.univ).card ≤ 2 := by
  classical
  let S := Finset.univ.filter fun b : Fin k ↦ ∃ c : ℕ, inHalfOpen I c ∧ cl b ≤ c ∧ c ≤ cr b
  change S.card ≤ 2
  by_contra hgt
  have hge3 : 3 ≤ S.card := by omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge3
  let e : Fin 3 ≃o R := R.orderIsoOfFin hRcard
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
  have h12 : (e 1).1 < (e 2).1 := e.strictMono (by decide)
  obtain ⟨c0, ⟨hI0l, _⟩, _, hc0r⟩ := (Finset.mem_filter.mp (hRsub (e 0).2)).2
  obtain ⟨c2, ⟨_, hI2r⟩, hc2l, _⟩ := (Finset.mem_filter.mp (hRsub (e 2).2)).2
  have ho1 := hco _ _ h01
  have ho2 := hco _ _ h12
  exact hno (e 1).1 ⟨by omega, by omega⟩

private lemma not_hasMixedMinor_of_intervalPartitionSeq {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (seq : IntervalPartitionSeq (n := Fintype.card V) G.toTrigraph d) :
    ¬ HasMixedMinor (fun i j : Fin (Fintype.card V) ↦ decide (G.Adj (seq.σ i) (seq.σ j)))
        (2 * d + 5) := by
  classical
  let n := Fintype.card V
  let M : Fin n → Fin n → Bool := fun i j ↦ decide (G.Adj (seq.σ i) (seq.σ j))
  have hMsym : ∀ i j, M i j = M j i := fun i j ↦ by simp only [M, G.adj_comm]
  rintro ⟨rl, rr, cl, cr, hrl, hro, hcl, hco, hcell⟩
  let containsSome (P : Finset (ℕ × ℕ)) : Prop :=
    ∃ B ∈ P, (∃ a : Fin (2 * d + 5), B.1 ≤ rl a ∧ rr a < B.2) ∨
      (∃ b : Fin (2 * d + 5), B.1 ≤ cl b ∧ cr b < B.2)
  have hex : ∃ t : ℕ, ∃ ht : t < seq.stages.length, containsSome (seq.stages[t]'ht) := by
    refine ⟨seq.stages.length - 1, Nat.sub_lt (List.length_pos_iff.mpr seq.stages_ne) (by omega),
      (0, n), ?_, Or.inl ⟨⟨0, by omega⟩, Nat.zero_le _, (hrl ⟨0, by omega⟩).2⟩⟩
    have hlast : seq.stages[seq.stages.length - 1]'(Nat.sub_lt
        (List.length_pos_iff.mpr seq.stages_ne) (by omega)) = seq.stages.getLast seq.stages_ne :=
      (List.getLast_eq_getElem seq.stages_ne).symm
    rw [hlast, seq.last_full]
    exact Finset.mem_singleton_self _
  let t := Nat.find hex
  have ht_spec := Nat.find_spec hex
  have ht_lt : t < seq.stages.length := ht_spec.choose
  have hPt : containsSome (seq.stages[t]'ht_lt) := ht_spec.choose_spec
  have ht_min : ∀ s (hs : s < t), ¬ containsSome (seq.stages[s]'(by omega)) :=
    fun s hs hcs ↦ Nat.find_min hex hs ⟨by omega, hcs⟩
  have core : ∀ (B : ℕ × ℕ) (hB : B ∈ seq.stages[t]'ht_lt)
      (hB_not_prev : ∀ s (hs : s < t), B ∉ seq.stages[s]'(by omega))
      (al ar : ℕ) (hBal : B.1 ≤ al) (hBar : ar < B.2) (bl br : Fin (2 * d + 5) → ℕ)
      (hbl : ∀ b, bl b ≤ br b ∧ br b < n) (hbo : ∀ b₁ b₂, b₁ < b₂ → br b₁ < bl b₂)
      (hprev_no : ∀ s (hs : s < t), ∀ J ∈ seq.stages[s]'(by omega),
        ∀ b : Fin (2 * d + 5), ¬ (J.1 ≤ bl b ∧ br b < J.2))
      (hdist : ∀ b : Fin (2 * d + 5), ∃ (r₁ r₂ c : Fin n),
        al ≤ r₁.1 ∧ r₁.1 ≤ ar ∧ al ≤ r₂.1 ∧ r₂.1 ≤ ar ∧
        bl b ≤ c.1 ∧ c.1 ≤ br b ∧ M r₁ c ≠ M r₂ c), False := by
    intro B hB hB_not_prev al ar hBal hBar bl br hbl hbo hprev_no hdist
    let P := seq.stages[t]'ht_lt
    have hP_mem : P ∈ seq.stages := List.getElem_mem ht_lt
    let overlaps (I : ℕ × ℕ) : Finset (Fin (2 * d + 5)) :=
      Finset.univ.filter fun b ↦ ∃ c : ℕ, inHalfOpen I c ∧ bl b ≤ c ∧ c ≤ br b
    have hsingleton_ov : ∀ x : ℕ, (overlaps (x, x + 1)).card ≤ 1 := fun x ↦ by
      by_contra hgt
      have hge2 : 2 ≤ (overlaps (x, x + 1)).card := by omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge2
      let e : Fin 2 ≃o R := R.orderIsoOfFin hRcard
      have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
      obtain ⟨c0, ⟨hc0l, hc0r⟩, _, hc0b⟩ := (Finset.mem_filter.mp (hRsub (e 0).2)).2
      obtain ⟨c1, ⟨hc1l, hc1r⟩, hc1b, _⟩ := (Finset.mem_filter.mp (hRsub (e 1).2)).2
      have := hbo _ _ h01
      omega
    have hB_ov : (overlaps B).card ≤ 4 := by
      cases ht0 : t with
      | zero =>
        have hhead : P = (Finset.range n).image fun i ↦ (i, i + 1) := by
          dsimp only [P]
          simp only [ht0, ← List.head_eq_getElem_zero seq.stages_ne, seq.head_singletons]
          rfl
        have hB' : B ∈ (Finset.range n).image fun i ↦ (i, i + 1) := hhead ▸ hB
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB'
        exact (hsingleton_ov x).trans (by omega)
      | succ t' =>
        have ht'_lt : t' + 1 < seq.stages.length := by omega
        obtain ⟨Im, _, I1, hI1, I2, hI2, hstay, hunion⟩ := seq.step_merge t' ht'_lt
        have hB_eq_Im : B = Im := by
          by_contra hne
          exact hB_not_prev t' (by omega) (hstay B (by simpa [P, ht0] using hB) hne)
        subst hB_eq_Im
        have h1 : (overlaps I1).card ≤ 2 :=
          card_overlapping_le_two (fun b ↦ (hbl b).1) hbo I1
            (hprev_no t' (by omega) I1 hI1)
        have h2 : (overlaps I2).card ≤ 2 :=
          card_overlapping_le_two (fun b ↦ (hbl b).1) hbo I2
            (hprev_no t' (by omega) I2 hI2)
        have hsub : overlaps B ⊆ overlaps I1 ∪ overlaps I2 := by
          intro b hb
          obtain ⟨c, hcI, hclb, hcrb⟩ := (Finset.mem_filter.mp hb).2
          have hc_lt : c < n := lt_of_le_of_lt hcrb (hbl b).2
          rcases (hunion ⟨c, hc_lt⟩).mp hcI with hc1 | hc2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨c, hc1, hclb, hcrb⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨c, hc2, hclb, hcrb⟩⟩)
        exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
    have hother_ov : ∀ J ∈ P, J ≠ B → (overlaps J).card ≤ 2 := by
      intro J hJP hJB
      cases ht0 : t with
      | zero =>
        have hhead : P = (Finset.range n).image fun i ↦ (i, i + 1) := by
          dsimp only [P]
          simp only [ht0, ← List.head_eq_getElem_zero seq.stages_ne, seq.head_singletons]
          rfl
        have hJ' : J ∈ (Finset.range n).image fun i ↦ (i, i + 1) := hhead ▸ hJP
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hJ'
        exact (hsingleton_ov x).trans (by omega)
      | succ t' =>
        have ht'_lt : t' + 1 < seq.stages.length := by omega
        obtain ⟨Im, _, _, _, _, _, hstay, _⟩ := seq.step_merge t' ht'_lt
        have hB_eq_Im : B = Im := by
          by_contra hne
          exact hB_not_prev t' (by omega) (hstay B (by simpa [P, ht0] using hB) hne)
        have hJ_prev : J ∈ seq.stages[t']'(by omega) :=
          hstay J (by simpa [P, ht0] using hJP) (hB_eq_Im ▸ hJB)
        exact card_overlapping_le_two (fun b ↦ (hbl b).1) hbo J (hprev_no t' (by omega) J hJ_prev)
    let mixedJ := P.filter fun J ↦ J ≠ B ∧ BagMixed G.toTrigraph seq.σ B J
    have hmixedJ_card : mixedJ.card ≤ d := seq.red_bounded P hP_mem B hB
    have hcover : (Finset.univ : Finset (Fin (2 * d + 5))) ⊆
        overlaps B ∪ mixedJ.biUnion overlaps := by
      intro b _
      obtain ⟨r₁, r₂, c, hr1l, hr1r, hr2l, hr2r, hclb, hcrb, hne⟩ := hdist b
      obtain ⟨J, ⟨hJP, hcJ⟩, _⟩ := seq.partition P hP_mem c
      by_cases hJB : J = B
      · subst hJB
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨c.1, hcJ, hclb, hcrb⟩⟩)
      · have hmix : BagMixed G.toTrigraph seq.σ B J := by
          intro hhom
          have hr1B : inHalfOpen B r₁.1 := ⟨by omega, by omega⟩
          have hr2B : inHalfOpen B r₂.1 := ⟨by omega, by omega⟩
          rcases hhom with hall | hnon
          · have h1 : G.Adj (seq.σ r₁) (seq.σ c) := hall r₁ c hr1B hcJ
            have h2 : G.Adj (seq.σ r₂) (seq.σ c) := hall r₂ c hr2B hcJ
            apply hne
            simp only [M, h1, h2, decide_true]
          · have h1 : ¬ G.Adj (seq.σ r₁) (seq.σ c) := fun h ↦ hnon r₁ c hr1B hcJ (Or.inl h)
            have h2 : ¬ G.Adj (seq.σ r₂) (seq.σ c) := fun h ↦ hnon r₂ c hr2B hcJ (Or.inl h)
            apply hne
            simp only [M, h1, h2, decide_false]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨J, Finset.mem_filter.mpr ⟨hJP, hJB, hmix⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c.1, hcJ, hclb, hcrb⟩⟩⟩)
    have hle : 2 * d + 5 ≤ (overlaps B).card + ∑ J ∈ mixedJ, (overlaps J).card := by
      calc 2 * d + 5 = (Finset.univ : Finset (Fin (2 * d + 5))).card := by simp
        _ ≤ (overlaps B ∪ mixedJ.biUnion overlaps).card := Finset.card_le_card hcover
        _ ≤ (overlaps B).card + (mixedJ.biUnion overlaps).card := Finset.card_union_le _ _
        _ ≤ (overlaps B).card + ∑ J ∈ mixedJ, (overlaps J).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
    have hsum_le : ∑ J ∈ mixedJ, (overlaps J).card ≤ 2 * d := by
      calc ∑ J ∈ mixedJ, (overlaps J).card
          ≤ ∑ _J ∈ mixedJ, 2 := Finset.sum_le_sum fun J hJ ↦
              hother_ov J (Finset.mem_filter.mp hJ).1 (Finset.mem_filter.mp hJ).2.1
        _ = mixedJ.card * 2 := by simp
        _ ≤ d * 2 := Nat.mul_le_mul_right 2 hmixedJ_card
        _ = 2 * d := Nat.mul_comm _ _
    omega
  obtain ⟨B, hB, ⟨a₀, hBal, hBar⟩ | ⟨b₀, hBbl, hBbr⟩⟩ := hPt
  · refine core B hB (fun s hs hBs ↦ ht_min s hs ⟨B, hBs, Or.inl ⟨a₀, hBal, hBar⟩⟩)
      (rl a₀) (rr a₀) hBal hBar cl cr hcl hco
      (fun s hs J hJ b hb ↦ ht_min s hs ⟨J, hJ, Or.inr ⟨b, hb⟩⟩)
      (fun b ↦ (hcell a₀ b).1)
  · refine core B hB (fun s hs hBs ↦ ht_min s hs ⟨B, hBs, Or.inr ⟨b₀, hBbl, hBbr⟩⟩)
      (cl b₀) (cr b₀) hBbl hBbr rl rr hrl hro
      (fun s hs J hJ a ha ↦ ht_min s hs ⟨J, hJ, Or.inl ⟨a, ha⟩⟩)
      (fun a ↦ ?_)
    obtain ⟨r, c₁, c₂, hr1, hr2, hc1l, hc1r, hc2l, hc2r, hne⟩ := (hcell a b₀).2
    exact ⟨c₁, c₂, r, hc1l, hc1r, hc2l, hc2r, hr1, hr2, by rwa [hMsym c₁ r, hMsym c₂ r]⟩

/-- Constant for linear neighborhood complexity of graphs with twin-width at most `d`. -/
def twinWidthLinearConst (d : ℕ) : ℕ :=
  2 * rowBlockConst (2 * d + 5)

/-- **Unconditional linear neighborhood complexity for bounded twin-width** (`MR4623907`):
every finite simple graph `G` of twin-width at most `d` (`SimpleGraph.HasBoundedTwinWidth G d`)
has linear neighborhood complexity `η_G(m) ≤ twinWidthLinearConst d * m`. -/
theorem hasLinearNeighborhoodComplexity_of_hasBoundedTwinWidth {V : Type u} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} (htww : G.HasBoundedTwinWidth d) :
    HasLinearNeighborhoodComplexity G (twinWidthLinearConst d : ℝ) := by
  classical
  rw [hasLinearNeighborhoodComplexity_iff]
  intro m hm hmn
  have hnat : openNeighborhoodComplexity G m ≤ twinWidthLinearConst d * m := by
    rw [openNeighborhoodComplexity_le_iff]
    intro C hCm
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have htww_tri : G.HasTrigraphTwwLe d :=
      SimpleGraph.hasBoundedTwinWidth_iff_hasTrigraphTwwLe.mp htww
    obtain ⟨seq⟩ := exists_intervalPartitionSeq htww_tri
    have hno := not_hasMixedMinor_of_intervalPartitionSeq seq
    let T := openNeighborhoodTrace G C
    let rep : Finset V → V := fun X ↦
      if h : X ∈ T then ((mem_openNeighborhoodTrace G C X).mp h).choose else Classical.arbitrary V
    let U : Finset V := T.image rep
    have hU_card : U.card = T.card := by
      rw [Finset.card_image_of_injOn]
      intro X₁ hX₁ X₂ hX₂ hEq
      rw [Finset.mem_coe] at hX₁ hX₂
      have h1 := ((mem_openNeighborhoodTrace G C X₁).mp hX₁).choose_spec
      have h2 := ((mem_openNeighborhoodTrace G C X₂).mp hX₂).choose_spec
      simp only [rep, hX₁, hX₂, ↓reduceDIte] at hEq
      ext u; rw [h1 u, h2 u, hEq]
    let Upos : Finset (Fin (Fintype.card V)) := U.image seq.σ.symm
    let Cpos : Finset (Fin (Fintype.card V)) := C.image seq.σ.symm
    have hUpos_card : Upos.card = T.card := by
      rw [Finset.card_image_of_injective _ seq.σ.symm.injective, hU_card]
    have hCpos_card : Cpos.card = m := by
      rw [Finset.card_image_of_injective _ seq.σ.symm.injective, hCm]
    let eU : Fin T.card ≃o Upos := Upos.orderIsoOfFin hUpos_card
    let eC : Fin m ≃o Cpos := Cpos.orderIsoOfFin hCpos_card
    let Msub : Fin T.card → Fin m → Bool :=
      fun i j ↦ decide (G.Adj (seq.σ (eU i).1) (seq.σ (eC j).1))
    have hMsub_inj : Function.Injective Msub := by
      intro i₁ i₂ hEq
      have hmem1 : seq.σ (eU i₁).1 ∈ U := by
        obtain ⟨v, hvU, hvEq⟩ := Finset.mem_image.mp (eU i₁).2
        simpa [← hvEq] using hvU
      have hmem2 : seq.σ (eU i₂).1 ∈ U := by
        obtain ⟨v, hvU, hvEq⟩ := Finset.mem_image.mp (eU i₂).2
        simpa [← hvEq] using hvU
      obtain ⟨X₁, hX₁, hrep1⟩ := Finset.mem_image.mp hmem1
      obtain ⟨X₂, hX₂, hrep2⟩ := Finset.mem_image.mp hmem2
      have hX_eq : X₁ = X₂ := by
        have h1 := ((mem_openNeighborhoodTrace G C X₁).mp hX₁).choose_spec
        have h2 := ((mem_openNeighborhoodTrace G C X₂).mp hX₂).choose_spec
        simp only [rep, hX₁, hX₂, ↓reduceDIte] at hrep1 hrep2
        ext c
        rw [h1 c, h2 c, hrep1, hrep2]
        constructor
        · rintro ⟨hcC, hadj⟩
          refine ⟨hcC, ?_⟩
          have hcPos : seq.σ.symm c ∈ Cpos := Finset.mem_image.mpr ⟨c, hcC, rfl⟩
          let j : Fin m := eC.symm ⟨seq.σ.symm c, hcPos⟩
          have hj_eq : seq.σ (eC j).1 = c := by simp [j]
          have hbit := congrFun hEq j
          simp only [Msub, hj_eq, decide_eq_decide] at hbit
          exact hbit.mp hadj
        · rintro ⟨hcC, hadj⟩
          refine ⟨hcC, ?_⟩
          have hcPos : seq.σ.symm c ∈ Cpos := Finset.mem_image.mpr ⟨c, hcC, rfl⟩
          let j : Fin m := eC.symm ⟨seq.σ.symm c, hcPos⟩
          have hj_eq : seq.σ (eC j).1 = c := by simp [j]
          have hbit := congrFun hEq j
          simp only [Msub, hj_eq, decide_eq_decide] at hbit
          exact hbit.mpr hadj
      subst hX_eq
      have hσ_eq : seq.σ (eU i₁).1 = seq.σ (eU i₂).1 := hrep1.symm.trans hrep2
      exact eU.injective (Subtype.ext (seq.σ.injective hσ_eq))
    have hMsub_no : ¬ HasMixedMinor Msub (2 * d + 5) := by
      rintro ⟨rl, rr, cl, cr, hrl, hro, hcl, hco, hcell⟩
      refine hno ⟨fun a ↦ (eU ⟨rl a, lt_of_le_of_lt (hrl a).1 (hrl a).2⟩).1.1,
        fun a ↦ (eU ⟨rr a, (hrl a).2⟩).1.1,
        fun b ↦ (eC ⟨cl b, lt_of_le_of_lt (hcl b).1 (hcl b).2⟩).1.1,
        fun b ↦ (eC ⟨cr b, (hcl b).2⟩).1.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        exact ⟨eU.monotone (Fin.mk_le_mk.mpr (hrl a).1), (eU ⟨rr a, (hrl a).2⟩).1.2⟩
      · intro a b hab
        exact eU.strictMono (Fin.mk_lt_mk.mpr (hro a b hab))
      · intro b
        exact ⟨eC.monotone (Fin.mk_le_mk.mpr (hcl b).1), (eC ⟨cr b, (hcl b).2⟩).1.2⟩
      · intro a b hab
        exact eC.strictMono (Fin.mk_lt_mk.mpr (hco a b hab))
      · intro a b
        obtain ⟨⟨r₁, r₂, c, hr1l, hr1r, hr2l, hr2r, hclb, hcrb, hne⟩,
          ⟨r, c₁, c₂, hrl', hrr', hc1l, hc1r, hc2l, hc2r, hne2⟩⟩ := hcell a b
        exact ⟨⟨(eU r₁).1, (eU r₂).1, (eC c).1,
          eU.monotone (Fin.mk_le_mk.mpr hr1l), eU.monotone (Fin.mk_le_mk.mpr hr1r),
          eU.monotone (Fin.mk_le_mk.mpr hr2l), eU.monotone (Fin.mk_le_mk.mpr hr2r),
          eC.monotone (Fin.mk_le_mk.mpr hclb), eC.monotone (Fin.mk_le_mk.mpr hcrb), hne⟩,
          ⟨(eU r).1, (eC c₁).1, (eC c₂).1,
          eU.monotone (Fin.mk_le_mk.mpr hrl'), eU.monotone (Fin.mk_le_mk.mpr hrr'),
          eC.monotone (Fin.mk_le_mk.mpr hc1l), eC.monotone (Fin.mk_le_mk.mpr hc1r),
          eC.monotone (Fin.mk_le_mk.mpr hc2l), eC.monotone (Fin.mk_le_mk.mpr hc2r), hne2⟩⟩
    rw [openNeighborhoodComplexityOn_eq_card_trace]
    exact card_le_of_injective_rows_not_hasMixedMinor Msub hm (by omega) hMsub_inj hMsub_no
  exact_mod_cast hnat

/-- **Corollary `cor:width` (bounded twin-width, unconditional; answers `[CY25]`)**:
for every `d : ℕ`, there exists `C > 0` such that every `n`-vertex graph (`n ≥ 2`) of twin-width
at most `d` admits a biclique decomposition of size at most `C * n * (log n)^2`. -/
theorem exists_bicliqueDecomp_of_hasBoundedTwinWidth (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → G.HasBoundedTwinWidth d →
      ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  have hc : (0 : ℝ) < (twinWidthLinearConst d : ℝ) := by
    have hpos : 0 < twinWidthLinearConst d := by
      have := two_le_rowBlockConst (2 * d + 5)
      dsimp only [twinWidthLinearConst]; omega
    exact_mod_cast hpos
  obtain ⟨C, hCpos, hC⟩ := exists_bicliqueDecomp_of_linearNeighborhoodComplexity hc
  refine ⟨C, hCpos, fun G hn htww ↦ ?_⟩
  obtain ⟨ℬ, hB, _, hsz⟩ := hC G hn (hasLinearNeighborhoodComplexity_of_hasBoundedTwinWidth G htww)
  exact ⟨ℬ, hB, hsz⟩

end ContractionMixedMinor

end

end Papers.arxiv_2606_09785

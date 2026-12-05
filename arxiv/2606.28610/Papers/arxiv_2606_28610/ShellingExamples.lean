module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Dochtermann, Bennet Goeckner, Marta
   Pavelka, "Chordality, syzygies, and shellability for hypergraphic analogues of interval
   graphs", arXiv:2606.28610, https://arxiv.org/abs/2606.28610. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28610.Chordality
public import Papers.arxiv_2606_28610.DualDecomposability
public import Papers.arxiv_2606_28610.LexShelling

/-!
# Remark 4.8, Section 5 Shelling Examples, and Source Erratum Counterexample

Formal verification of Remark 4.8, the worked examples of Section 5, and a compiling counterexample
on a genuine intended-domain object for the source erratum in Dochtermann–Goeckner–Pavelka
(`arXiv:2606.28610`):
- Remark 4.8: `3 K_2` is underclosed while its cone `3 K_2 * v` is not (`threeK2_isUnderclosed`,
  `threeK2_coneOption_not_isUnderclosed`).
- Examples 5.4, 5.5, and 5.7: explicit computation of `p_F`, `q_F`, `\init(F)`, `\fin(F)`,
  `F(j)`, full lexicographic shelling of `dual(C)` on `[6]`, and the homology facets `234` and
  `345`.
- Compiling counterexample on a genuine intended-domain object for the source erratum in
  `Interval_ArXiv.tex:738` (`erratum1_bumpFacet_inter_card_ne`).

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 4, Remark 4.8 (lines 674–676): `threeK2`, `threeK2_isUnderclosed`,
    `threeK2_coneOption_not_isUnderclosed`.
  - Section 5 (`\label{ex:pandq}`, lines 763–855): `exPandQF`, `exPandQ_computations`,
    `exIllustrateF`, `exIllustrateG`, `exIllustrate_computations`, `exCompleteShellingH`,
    `exCompleteShelling_isUnderclosed`, `exCompleteShellingFacets`,
    `exCompleteShelling_lex_and_homology`.

## Formalization Notes

- `erratum1_bumpFacet_inter_card_ne`: disproves `|F(j) ∩ F| = d` (`Interval_ArXiv.tex:738`) on
  Example 5.4 (`d = 6`, `|F(7) ∩ F| = 5`).
-/

public section

namespace Papers.arxiv_2606_28610

section ShellingExamples

open Finset

private theorem antichain_of_card_eq {V : Type*} {S : Finset (Finset V)} {k : ℕ}
    (h : ∀ a ∈ S, a.card = k) :
    IsAntichain (· ⊆ ·) (S : Set (Finset V)) :=
  fun a ha b hb hab hsub ↦
    hab (Finset.eq_of_subset_of_card_le hsub (by rw [h a ha, h b hb]))

private theorem isUnderclosedWith_of_bounded {V : Type*} [LinearOrder V] {C : Clutter V}
    (h : ∀ e ∈ C.circuits, ∀ f : Finset V, f.card = e.card → f ∉ C.circuits →
      (∃ m ∈ e, m ∈ f ∧ (∀ x ∈ e, m ≤ x) ∧ (∀ y ∈ f, m ≤ y)) →
      (∀ z ∈ e, (e.filter (· ≤ z)).card ≤ (f.filter (· ≤ z)).card) →
      False) :
    C.IsUnderclosedWith := by
  intro e f he hcard hne h0 hle
  by_cases hfC : f ∈ C.circuits
  · exact hfC
  · exfalso
    have hfne : f.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hne)
    refine h e he f hcard hfC ?_ ?_
    · have h1 : f.orderEmbOfFin hcard ⟨0, Finset.card_pos.mpr hne⟩ =
          f.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hfne⟩ := by
        rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
      rw [h1, orderEmbOfFin_zero_eq_min' rfl (Finset.card_pos.mpr hfne),
        orderEmbOfFin_zero_eq_min' rfl (Finset.card_pos.mpr hne)] at h0
      refine ⟨e.min' hne, Finset.min'_mem e hne, h0 ▸ Finset.min'_mem f hfne,
        fun x hx ↦ Finset.min'_le e x hx, fun y hy ↦ h0 ▸ Finset.min'_le f y hy⟩
    · intro z hz
      have hmem : z ∈ Set.range (e.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      obtain ⟨i, rfl⟩ := hmem
      have hi_e_eq : (e.filter (· ≤ e.orderEmbOfFin rfl i)).card = i.1 + 1 := by
        apply le_antisymm _ ((orderEmbOfFin_le_iff rfl i _).mp le_rfl)
        by_cases hlast : i.1 + 1 < e.card
        · by_contra hgt
          rw [not_le] at hgt
          have hle_next := (orderEmbOfFin_le_iff rfl ⟨i.1 + 1, hlast⟩
            (e.orderEmbOfFin rfl i)).mpr hgt
          exact not_lt_of_ge hle_next ((e.orderEmbOfFin rfl).strictMono
            (by simp [Fin.lt_def]))
        · exact (Finset.card_filter_le _ _).trans (by omega)
      have hi_f : i.1 + 1 ≤ (f.filter (· ≤ e.orderEmbOfFin rfl i)).card :=
        (orderEmbOfFin_le_iff hcard i _).mp (hle i)
      omega

private theorem smallestMissing_eq_of_mem {n : ℕ} {F : Finset (Fin n)}
    (hp : (Finset.univ \ F).Nonempty) {m : Fin n}
    (hm : m ∈ Finset.univ \ F) (hle : ∀ x ∈ Finset.univ \ F, m ≤ x) :
    smallestMissing F hp = m :=
  le_antisymm (Finset.min'_le _ _ hm) (Finset.le_min' _ hp _ hle)

private theorem secondSmallestMissing_eq_of_mem {n : ℕ} {F : Finset (Fin n)}
    {hp : (Finset.univ \ F).Nonempty}
    (hq : ((Finset.univ \ F).erase (smallestMissing F hp)).Nonempty)
    {p q : Fin n} (hp_eq : smallestMissing F hp = p)
    (hq_mem : q ∈ (Finset.univ \ F).erase p)
    (hq_le : ∀ x ∈ (Finset.univ \ F).erase p, q ≤ x) :
    secondSmallestMissing F hq = q := by
  change ((Finset.univ \ F).erase (smallestMissing F hp)).min' hq = q
  apply le_antisymm
  · exact Finset.min'_le _ _ (hp_eq ▸ hq_mem)
  · refine Finset.le_min' _ hq _ fun x hx ↦ ?_
    rw [hp_eq] at hx
    exact hq_le x hx

private theorem bumpFacet_eq_of_mem {n : ℕ} {F : Finset (Fin n)} {j i : Fin n}
    (hb : ((Finset.univ \ F).filter (· < j)).Nonempty)
    (hi_mem : i ∈ (Finset.univ \ F).filter (· < j))
    (hi_ge : ∀ x ∈ (Finset.univ \ F).filter (· < j), x ≤ i) :
    bumpFacet F j hb = insert i (F.erase j) := by
  have hi_eq : bumpPred F j hb = i :=
    le_antisymm (Finset.max'_le _ hb _ hi_ge) (Finset.le_max' _ _ hi_mem)
  change insert (bumpPred F j hb) (F.erase j) = insert i (F.erase j)
  rw [hi_eq]

private theorem lexLt_of_mem {n : ℕ} {F G : Finset (Fin n)} {m : Fin n}
    (hm : m ∈ symmDiff F G) (hle : ∀ x ∈ symmDiff F G, m ≤ x) (hmF : m ∈ F) :
    LexLt F G := by
  refine ⟨⟨m, hm⟩, ?_⟩
  have hmin : (symmDiff F G).min' ⟨m, hm⟩ = m :=
    le_antisymm (Finset.min'_le _ _ hm) (Finset.le_min' _ ⟨m, hm⟩ _ hle)
  rwa [hmin]

/-! ### Remark 4.8 (`3 K_2` and its non-underclosed cone) -/

/-- The graph `3 K_2` consisting of three disjoint edges on `6` vertices (Remark 4.8, line 674). -/
def threeK2 : Clutter (Fin 6) where
  circuits := {{0, 1}, {2, 3}, {4, 5}}
  antichain := antichain_of_card_eq (k := 2) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl) <;> decide)

/-- `3 K_2` is underclosed (Remark 4.8, line 674). -/
theorem threeK2_isUnderclosed : threeK2.IsUnderclosed := by
  refine ⟨inferInstance, isUnderclosedWith_of_bounded ?_⟩
  simp only [threeK2, Finset.mem_insert, Finset.mem_singleton]
  rintro e (rfl | rfl | rfl) <;> decide

private theorem mem_threeK2_coneOption_circuits_iff {f : Finset (Option (Fin 6))} :
    f ∈ threeK2.coneOption.circuits ↔
      f ∈ ({{none, some 0, some 1}, {none, some 2, some 3}, {none, some 4, some 5}} :
        Finset (Finset (Option (Fin 6)))) := by
  rw [Clutter.mem_coneOption_circuits]
  simp only [threeK2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl, rfl⟩
    · left; ext x; cases x <;> simp [Clutter.someEmb_apply]
    · right; left; ext x; cases x <;> simp [Clutter.someEmb_apply]
    · right; right; ext x; cases x <;> simp [Clutter.someEmb_apply]
  · rintro (rfl | rfl | rfl)
    · exact ⟨{0, 1}, Or.inl rfl, by ext x; cases x <;> simp [Clutter.someEmb_apply]⟩
    · exact ⟨{2, 3}, Or.inr (Or.inl rfl), by ext x; cases x <;> simp [Clutter.someEmb_apply]⟩
    · exact ⟨{4, 5}, Or.inr (Or.inr rfl), by ext x; cases x <;> simp [Clutter.someEmb_apply]⟩

private theorem threeK2_matching_unique {x y z : Option (Fin 6)}
    (hyz : y ≠ z)
    (h1 : ({none, x, y} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits)
    (h2 : ({none, x, z} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits) :
    False := by
  rw [mem_threeK2_coneOption_circuits_iff] at h1 h2
  revert x y z hyz h1 h2; decide

private theorem threeK2_no_u_lt_none (lin : LinearOrder (Option (Fin 6)))
    (hlin : @Clutter.IsUnderclosedWith (Option (Fin 6)) lin threeK2.coneOption)
    {u v' a₁ b₁ a₂ b₂ : Option (Fin 6)}
    (hu_le : ∀ x ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} :
      Finset (Option (Fin 6))), lin.le u x)
    (hu_none : lin.lt u none)
    (hv'S : v' ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))))
    (ha₁S : a₁ ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))))
    (hb₁S : b₁ ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))))
    (ha₂S : a₂ ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))))
    (hb₂S : b₂ ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))))
    (hv'u : v' ≠ u) (ha₁u : a₁ ≠ u) (hb₁u : b₁ ≠ u) (ha₂u : a₂ ≠ u) (hb₂u : b₂ ≠ u)
    (ha₁v' : a₁ ≠ v') (hb₁v' : b₁ ≠ v') (ha₂v' : a₂ ≠ v') (hb₂v' : b₂ ≠ v')
    (ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) (hb₁b₂ : b₁ ≠ b₂) (hb₁a₂ : b₁ ≠ a₂) (hb₂a₁ : b₂ ≠ a₁)
    (hei : ({none, u, v'} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits)
    (he1 : ({none, a₁, b₁} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits)
    (he2 : ({none, a₂, b₂} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits) :
    False := by
  let lt := lin.lt
  let le := lin.le
  let trich := @lt_trichotomy (Option (Fin 6)) lin
  have hlt_of_le_ne : ∀ {x y : Option (Fin 6)}, le x y → x ≠ y → lt x y :=
    fun hle hne ↦ @lt_of_le_of_ne (Option (Fin 6)) lin.toPartialOrder _ _ hle hne
  have hle_of_lt : ∀ {x y : Option (Fin 6)}, lt x y → le x y :=
    fun hlt ↦ @le_of_lt (Option (Fin 6)) lin.toPreorder _ _ hlt
  have hne_of_lt : ∀ {x y : Option (Fin 6)}, lt x y → x ≠ y :=
    fun hlt ↦ @ne_of_lt (Option (Fin 6)) lin.toPreorder _ _ hlt
  have hrep_of : ∀ {e : Finset (Option (Fin 6))}, e ∈ threeK2.coneOption.circuits →
      ∀ (hne : e.Nonempty) {x y : Option (Fin 6)}, x ∈ e →
      lt (@Finset.min' (Option (Fin 6)) lin e hne) y → le y x → y ∉ e →
      insert y (e.erase x) ∈ threeK2.coneOption.circuits :=
    fun {e} he hne {x y} hx hminy hyx hy ↦
      @Clutter.IsUnderclosedWith.replace_mem (Option (Fin 6)) lin inferInstance
        threeK2.coneOption hlin _ he hne _ _ hx hminy hyx hy
  have h_min_none : ∀ {x y : Option (Fin 6)}, lt none x → lt none y →
      @Finset.min' (Option (Fin 6)) lin {none, x, y} (Finset.insert_nonempty none _) = none := by
    intro x y hnx hny
    apply @PartialOrder.le_antisymm (Option (Fin 6)) lin.toPartialOrder _ _
      (@Finset.min'_le (Option (Fin 6)) lin _ _ (Finset.mem_insert_self none _))
    refine @Finset.le_min' (Option (Fin 6)) lin _ _ _ fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact @le_refl (Option (Fin 6)) lin.toPreorder none
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · exact hle_of_lt hnx
      · rw [Finset.mem_singleton] at hz''; subst hz''; exact hle_of_lt hny
  have hu_lt_v' : lt u v' := hlt_of_le_ne (hu_le v' hv'S) hv'u.symm
  have hei_min : @Finset.min' (Option (Fin 6)) lin {none, u, v'}
      (Finset.insert_nonempty none _) = u := by
    apply @PartialOrder.le_antisymm (Option (Fin 6)) lin.toPartialOrder _ _
      (@Finset.min'_le (Option (Fin 6)) lin _ _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self u _)))
    refine @Finset.le_min' (Option (Fin 6)) lin _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hle_of_lt hu_none
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact @le_refl (Option (Fin 6)) lin.toPreorder x
      · rw [Finset.mem_singleton] at hx''; rw [hx'']; exact hle_of_lt hu_lt_v'
  have hnone_lt : ∀ {w : Option (Fin 6)},
      w ∈ ({some 0, some 1, some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))) →
      w ≠ u → w ≠ v' → lt none w := by
    intro w hwS hwu hwv'
    rcases trich w none with hw_none | rfl | hnone_w
    · have hu_lt_w : lt u w := hlt_of_le_ne (hu_le w hwS) hwu.symm
      have hw_notMem : w ∉ ({none, u, v'} : Finset (Option (Fin 6))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_of_lt hw_none, hwu, hwv'⟩
      have hrep := hrep_of hei (Finset.insert_nonempty none _)
        (Finset.mem_insert_self none _) (by rw [hei_min]; exact hu_lt_w)
        (hle_of_lt hw_none) hw_notMem
      have hnone_in : none ∈ insert w (({none, u, v'} : Finset (Option (Fin 6))).erase none) := by
        rw [mem_threeK2_coneOption_circuits_iff] at hrep
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrep
        rcases hrep with h | h | h <;> rw [h] <;> decide
      exact absurd (Finset.mem_of_mem_insert_of_ne hnone_in (hne_of_lt hw_none).symm)
        (Finset.notMem_erase none _)
    · exfalso; revert hwS; decide
    · exact hnone_w
  have hna₁ : lt none a₁ := hnone_lt ha₁S ha₁u ha₁v'
  have hnb₁ : lt none b₁ := hnone_lt hb₁S hb₁u hb₁v'
  have hna₂ : lt none a₂ := hnone_lt ha₂S ha₂u ha₂v'
  have hnb₂ : lt none b₂ := hnone_lt hb₂S hb₂u hb₂v'
  have he1_min : @Finset.min' (Option (Fin 6)) lin {none, a₁, b₁}
      (Finset.insert_nonempty none _) = none := h_min_none hna₁ hnb₁
  have he2_min : @Finset.min' (Option (Fin 6)) lin {none, a₂, b₂}
      (Finset.insert_nonempty none _) = none := h_min_none hna₂ hnb₂
  rcases trich b₁ b₂ with hb12 | rfl | hb21
  · have hb₁_notMem : b₁ ∉ ({none, a₂, b₂} : Finset (Option (Fin 6))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hne_of_lt hnb₁).symm, hb₁a₂, hb₁b₂⟩
    have hrep := hrep_of he2 (Finset.insert_nonempty none _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))
      (by rw [he2_min]; exact hnb₁) (hle_of_lt hb12) hb₁_notMem
    have hrep' : ({none, a₂, b₁} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
      convert hrep using 1
      ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨hne_of_lt hnb₂, Or.inl rfl⟩
        · exact Or.inr ⟨ha₂b₂, Or.inr (Or.inl rfl)⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
    exact threeK2_matching_unique (hyz := hb₁b₂) hrep' he2
  · exact hb₁b₂ rfl
  · have hb₂_notMem : b₂ ∉ ({none, a₁, b₁} : Finset (Option (Fin 6))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hne_of_lt hnb₂).symm, hb₂a₁, hb₁b₂.symm⟩
    have hrep := hrep_of he1 (Finset.insert_nonempty none _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)))
      (by rw [he1_min]; exact hnb₂) (hle_of_lt hb21) hb₂_notMem
    have hrep' : ({none, a₁, b₂} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
      convert hrep using 1
      ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨hne_of_lt hnb₁, Or.inl rfl⟩
        · exact Or.inr ⟨ha₁b₁, Or.inr (Or.inl rfl)⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
    exact threeK2_matching_unique (hyz := hb₁b₂.symm) hrep' he1

/-- The cone `3 K_2 * v` (`threeK2.coneOption`) is a `3`-uniform clutter that is **not**
underclosed (Remark 4.8, line 674). -/
theorem threeK2_coneOption_not_isUnderclosed : ¬ threeK2.coneOption.IsUnderclosed := by
  rintro ⟨lin, hlin⟩
  let lt := lin.lt
  let le := lin.le
  let trich := @lt_trichotomy (Option (Fin 6)) lin
  let trans := @lt_trans (Option (Fin 6)) lin.toPreorder
  let e₀ : Finset (Option (Fin 6)) := {none, some 0, some 1}
  let e₁ : Finset (Option (Fin 6)) := {none, some 2, some 3}
  let e₂ : Finset (Option (Fin 6)) := {none, some 4, some 5}
  have he₀ : e₀ ∈ threeK2.coneOption.circuits :=
    mem_threeK2_coneOption_circuits_iff.mpr (by decide)
  have he₁ : e₁ ∈ threeK2.coneOption.circuits :=
    mem_threeK2_coneOption_circuits_iff.mpr (by decide)
  have he₂ : e₂ ∈ threeK2.coneOption.circuits :=
    mem_threeK2_coneOption_circuits_iff.mpr (by decide)
  have hmem_only : ∀ f ∈ threeK2.coneOption.circuits, f = e₀ ∨ f = e₁ ∨ f = e₂ := by
    intro f hf
    rw [mem_threeK2_coneOption_circuits_iff] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    exact hf
  have hmem_circuit_mem : ∀ {x y : Option (Fin 6)},
      ({none, x, y} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
      (x = some 0 ∧ y = some 1) ∨ (x = some 1 ∧ y = some 0) ∨
      (x = some 2 ∧ y = some 3) ∨ (x = some 3 ∧ y = some 2) ∨
      (x = some 4 ∧ y = some 5) ∨ (x = some 5 ∧ y = some 4) := by
    intro x y h
    rw [mem_threeK2_coneOption_circuits_iff] at h
    revert x y h; decide
  have hrep_of : ∀ {e : Finset (Option (Fin 6))}, e ∈ threeK2.coneOption.circuits →
      ∀ (hne : e.Nonempty) {x y : Option (Fin 6)}, x ∈ e →
      lt (@Finset.min' (Option (Fin 6)) lin e hne) y → le y x → y ∉ e →
      insert y (e.erase x) ∈ threeK2.coneOption.circuits :=
    fun {e} he hne {x y} hx hminy hyx hy ↦
      @Clutter.IsUnderclosedWith.replace_mem (Option (Fin 6)) lin inferInstance
        threeK2.coneOption hlin _ he hne _ _ hx hminy hyx hy
  let S : Finset (Option (Fin 6)) := {some 0, some 1, some 2, some 3, some 4, some 5}
  let u := @Finset.min' (Option (Fin 6)) lin S (by decide)
  have huS : u ∈ S := @Finset.min'_mem (Option (Fin 6)) lin S (by decide)
  have hu_le : ∀ x ∈ S, le u x := fun x hx ↦ @Finset.min'_le (Option (Fin 6)) lin S x hx
  let S' := S.erase u
  have hS'ne : S'.Nonempty := by
    have huS' := huS
    change (S.erase u).Nonempty
    revert huS'
    generalize u = x
    intro hx
    fin_cases x <;> revert hx <;> decide
  let v := @Finset.min' (Option (Fin 6)) lin S' hS'ne
  have hvS' : v ∈ S' := @Finset.min'_mem (Option (Fin 6)) lin S' hS'ne
  have hvS : v ∈ S := Finset.mem_of_mem_erase hvS'
  have huv_ne : u ≠ v := (Finset.ne_of_mem_erase hvS').symm
  have hlt_of_le_ne : ∀ {a b : Option (Fin 6)}, le a b → a ≠ b → lt a b :=
    fun h1 h2 ↦ @lt_of_le_of_ne (Option (Fin 6)) lin.toPartialOrder _ _ h1 h2
  have hle_of_lt : ∀ {a b : Option (Fin 6)}, lt a b → le a b :=
    fun h ↦ @le_of_lt (Option (Fin 6)) lin.toPreorder _ _ h
  have hlt_of_lt_le : ∀ {a b c : Option (Fin 6)}, lt a b → le b c → lt a c :=
    fun h1 h2 ↦ @lt_of_lt_of_le (Option (Fin 6)) lin.toPreorder _ _ _ h1 h2
  have hle_trans : ∀ {a b c : Option (Fin 6)}, le a b → le b c → le a c :=
    fun h1 h2 ↦ @le_trans (Option (Fin 6)) lin.toPreorder _ _ _ h1 h2
  have heq_or_lt : ∀ {a b : Option (Fin 6)}, le a b → a = b ∨ lt a b :=
    fun h ↦ @eq_or_lt_of_le (Option (Fin 6)) lin.toPartialOrder _ _ h
  have hne_of_lt : ∀ {a b : Option (Fin 6)}, lt a b → a ≠ b :=
    fun h ↦ @ne_of_lt (Option (Fin 6)) lin.toPreorder _ _ h
  have huv_lt : lt u v := hlt_of_le_ne (hu_le v hvS) huv_ne
  let S'' := S'.erase v
  have hS''ne : S''.Nonempty := by
    have h1 : u ∈ S := huS
    have h2 : v ∈ S.erase u := hvS'
    change ((S.erase u).erase v).Nonempty
    revert h1 h2
    generalize u = x, v = y
    revert x y
    decide
  let w := @Finset.min' (Option (Fin 6)) lin S'' hS''ne
  have hwS'' : w ∈ S'' := @Finset.min'_mem (Option (Fin 6)) lin S'' hS''ne
  have hwS' : w ∈ S' := Finset.mem_of_mem_erase hwS''
  have hvw_ne : v ≠ w := (Finset.ne_of_mem_erase hwS'').symm
  have hvw_lt : lt v w := hlt_of_le_ne (@Finset.min'_le (Option (Fin 6)) lin S' w hwS') hvw_ne
  have h_min_none : ∀ {a b : Option (Fin 6)},
      lt none a → lt none b →
      @Finset.min' (Option (Fin 6)) lin {none, a, b} (Finset.insert_nonempty none _) = none := by
    intro a b hna hnb
    apply @PartialOrder.le_antisymm (Option (Fin 6)) lin.toPartialOrder _ _
      (@Finset.min'_le (Option (Fin 6)) lin _ _ (Finset.mem_insert_self none _))
    refine @Finset.le_min' (Option (Fin 6)) lin _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact @le_refl (Option (Fin 6)) lin.toPreorder none
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hle_of_lt hna
      · rw [Finset.mem_singleton.mp hx'']; exact hle_of_lt hnb
  have h_replace_top : lt none u →
      ∀ {a b : Option (Fin 6)}, a ∈ S → b ∈ S → a ≠ b → le u a → le v b →
      ({none, a, b} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
      ({none, u, v} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
    intro hnone_u a b _ _ hab hua hvb heab
    have hna : lt none a := hlt_of_lt_le hnone_u hua
    have hnb : lt none b := hlt_of_lt_le (trans hnone_u huv_lt) hvb
    have hnu : (none : Option (Fin 6)) ≠ u := hne_of_lt hnone_u
    have hnv : (none : Option (Fin 6)) ≠ v := hne_of_lt (trans hnone_u huv_lt)
    have hstep1 : ({none, u, b} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
      rcases heq_or_lt hua with rfl | hua_lt
      · exact heab
      · have hu_notMem : u ∉ ({none, a, b} : Finset (Option (Fin 6))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hnu.symm, hne_of_lt hua_lt, hne_of_lt (hlt_of_lt_le huv_lt hvb)⟩
        have hrep := hrep_of heab (Finset.insert_nonempty none _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self a _))
          (by rw [h_min_none hna hnb]; exact hnone_u) (hle_of_lt hua_lt) hu_notMem
        have heq : insert u (({none, a, b} : Finset (Option (Fin 6))).erase a) = {none, u, b} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr ⟨hne_of_lt hna, Or.inl rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hab.symm, Or.inr (Or.inr rfl)⟩
        rwa [heq] at hrep
    rcases heq_or_lt hvb with rfl | hvb_lt
    · exact hstep1
    · have hv_notMem : v ∉ ({none, u, b} : Finset (Option (Fin 6))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hnv.symm, (hne_of_lt huv_lt).symm, hne_of_lt hvb_lt⟩
      have hrep := hrep_of hstep1 (Finset.insert_nonempty none _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        (by rw [h_min_none hnone_u hnb]; exact trans hnone_u huv_lt)
        (hle_of_lt hvb_lt) hv_notMem
      have heq : insert v (({none, u, b} : Finset (Option (Fin 6))).erase b) = {none, u, v} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨hne_of_lt hnb, Or.inl rfl⟩
          · exact Or.inr ⟨hne_of_lt (trans huv_lt hvb_lt), Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
      rwa [heq] at hrep
  have h_two_disj_circuits : ∀ {p q a b : Option (Fin 6)},
      p ∈ S → q ∈ S → a ∈ S → b ∈ S →
      p ≠ q → p ≠ a → p ≠ b → q ≠ a → q ≠ b → a ≠ b →
      ({none, p, q} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
      ({none, a, b} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
      lt none p → lt none q → lt none a → lt none b →
      lt p q → lt p a → lt a b → False := by
    intro p q a b hpS hqS haS hbS hpq hpa hpb hqa hqb hab hei hej
      hnp hnq hna hnb hpq_lt hpa_lt hab_lt
    have hei_min : @Finset.min' (Option (Fin 6)) lin {none, p, q}
        (Finset.insert_nonempty none _) = none := h_min_none hnp hnq
    have hej_min : @Finset.min' (Option (Fin 6)) lin {none, a, b}
        (Finset.insert_nonempty none _) = none := h_min_none hna hnb
    rcases trich q b with hqb_lt | rfl | hbq_lt
    · have hq_notMem : q ∉ ({none, a, b} : Finset (Option (Fin 6))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne_of_lt hnq).symm, hqa, hqb⟩
      have hrep := hrep_of hej (Finset.insert_nonempty none _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        (by rw [hej_min]; exact hnq) (hle_of_lt hqb_lt) hq_notMem
      have hrep' : ({none, a, q} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
        convert hrep using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨hne_of_lt hnb, Or.inl rfl⟩
          · exact Or.inr ⟨hab, Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
      exact threeK2_matching_unique hqb hrep' hej
    · exact hqb rfl
    · have hb_notMem : b ∉ ({none, p, q} : Finset (Option (Fin 6))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne_of_lt hnb).symm, hpb.symm, hqb.symm⟩
      have hrep := hrep_of hei (Finset.insert_nonempty none _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
        (by rw [hei_min]; exact hnb) (hle_of_lt hbq_lt) hb_notMem
      have hrep' : ({none, p, b} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
        convert hrep using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr ⟨hne_of_lt hnq, Or.inl rfl⟩
          · exact Or.inr ⟨hpq, Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
      exact threeK2_matching_unique hqb.symm hrep' hei
  have h_four_impossible : ∀ {x₁ x₂ y₁ y₂ : Option (Fin 6)},
      x₁ ∈ S → x₂ ∈ S → y₁ ∈ S → y₂ ∈ S →
      x₁ ≠ x₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ → y₁ ≠ y₂ →
      ({none, x₁, x₂} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
      ({none, y₁, y₂} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
      lt none x₁ → lt none x₂ → lt none y₁ → lt none y₂ → False := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h12 h13 h14 h23 h24 h34 he1 he2 hn1 hn2 hn3 hn4
    have he1' : ({none, x₂, x₁} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
      convert he1 using 1; ext z; simp [or_comm]
    have he2' : ({none, y₂, y₁} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
      convert he2 using 1; ext z; simp [or_comm]
    rcases trich x₁ x₂ with hx12 | rfl | hx21
    · rcases trich y₁ y₂ with hy12 | rfl | hy21
      · rcases trich x₁ y₁ with hxy | rfl | hyx
        · exact h_two_disj_circuits hx₁ hx₂ hy₁ hy₂ h12 h13 h14 h23 h24 h34
            he1 he2 hn1 hn2 hn3 hn4 hx12 hxy hy12
        · exact h13 rfl
        · exact h_two_disj_circuits hy₁ hy₂ hx₁ hx₂ h34 h13.symm h23.symm h14.symm h24.symm h12
            he2 he1 hn3 hn4 hn1 hn2 hy12 hyx hx12
      · exact h34 rfl
      · rcases trich x₁ y₂ with hxy | rfl | hyx
        · exact h_two_disj_circuits hx₁ hx₂ hy₂ hy₁ h12 h14 h13 h24 h23 h34.symm
            he1 he2' hn1 hn2 hn4 hn3 hx12 hxy hy21
        · exact h14 rfl
        · exact h_two_disj_circuits hy₂ hy₁ hx₁ hx₂ h34.symm h14.symm h24.symm h13.symm h23.symm h12
            he2' he1 hn4 hn3 hn1 hn2 hy21 hyx hx12
    · exact h12 rfl
    · rcases trich y₁ y₂ with hy12 | rfl | hy21
      · rcases trich x₂ y₁ with hxy | rfl | hyx
        · exact h_two_disj_circuits hx₂ hx₁ hy₁ hy₂ h12.symm h23 h24 h13 h14 h34
            he1' he2 hn2 hn1 hn3 hn4 hx21 hxy hy12
        · exact h23 rfl
        · exact h_two_disj_circuits hy₁ hy₂ hx₂ hx₁ h34 h23.symm h13.symm h24.symm h14.symm h12.symm
            he2 he1' hn3 hn4 hn2 hn1 hy12 hyx hx21
      · exact h34 rfl
      · rcases trich x₂ y₂ with hxy | rfl | hyx
        · exact h_two_disj_circuits hx₂ hx₁ hy₂ hy₁ h12.symm h24 h23 h14 h13 h34.symm
            he1' he2' hn2 hn1 hn4 hn3 hx21 hxy hy21
        · exact h24 rfl
        · exact h_two_disj_circuits hy₂ hy₁ hx₂ hx₁
            h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm
            he2' he1' hn4 hn3 hn2 hn1 hy21 hyx hx21
  rcases trich none u with hnone_u | hnone_eq | hu_none
  · have huv_circ : ({none, u, v} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
      have hu_cases : u = some 0 ∨ u = some 1 ∨ u = some 2 ∨
          u = some 3 ∨ u = some 4 ∨ u = some 5 := by
        have h1 : u ∈ S := huS; revert h1; generalize u = x; revert x; decide
      have h_from_pair : ∀ {a b : Option (Fin 6)}, a ∈ S → b ∈ S → a ≠ b →
          u ≠ a → u ≠ b →
          ({none, a, b} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits →
          ({none, u, v} : Finset (Option (Fin 6))) ∈ threeK2.coneOption.circuits := by
        intro a b haS hbS hab hua hub heab
        have hv_le_b : le v b := @Finset.min'_le (Option (Fin 6)) lin S' b
          (Finset.mem_erase.mpr ⟨hub.symm, hbS⟩)
        exact h_replace_top hnone_u haS hbS hab (hu_le a haS) hv_le_b heab
      rcases hu_cases with hu0 | hu1 | hu2 | hu3 | hu4 | hu5
      · exact h_from_pair (by decide) (by decide) (by decide)
          (hu0 ▸ by decide) (hu0 ▸ by decide) he₁
      · exact h_from_pair (by decide) (by decide) (by decide)
          (hu1 ▸ by decide) (hu1 ▸ by decide) he₁
      · exact h_from_pair (by decide) (by decide) (by decide)
          (hu2 ▸ by decide) (hu2 ▸ by decide) he₀
      · exact h_from_pair (by decide) (by decide) (by decide)
          (hu3 ▸ by decide) (hu3 ▸ by decide) he₀
      · exact h_from_pair (by decide) (by decide) (by decide)
          (hu4 ▸ by decide) (hu4 ▸ by decide) he₀
      · exact h_from_pair (by decide) (by decide) (by decide)
          (hu5 ▸ by decide) (hu5 ▸ by decide) he₀
    rcases hmem_only _ huv_circ with h0 | h1 | h2
    · have hu_in : u ∈ e₀ := by rw [← h0]; simp
      have hv_in : v ∈ e₀ := by rw [← h0]; simp
      have hu_lt : ∀ x ∈ S, x ≠ u → lt u x := fun x hx hxu ↦ hlt_of_le_ne (hu_le x hx) hxu.symm
      have hne_uv : ∀ x : Option (Fin 6),
          x ∈ ({some 2, some 3, some 4, some 5} : Finset (Option (Fin 6))) →
          x ≠ u ∧ x ≠ v := by
        intro x hx
        have h1 := hu_in; have h2 := hv_in
        revert h1 h2 hx; generalize u = a, v = b; revert a b x; decide
      exact h_four_impossible (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he₁ he₂
        (trans hnone_u (hu_lt _ (by decide) (hne_uv _ (by decide)).1))
        (trans hnone_u (hu_lt _ (by decide) (hne_uv _ (by decide)).1))
        (trans hnone_u (hu_lt _ (by decide) (hne_uv _ (by decide)).1))
        (trans hnone_u (hu_lt _ (by decide) (hne_uv _ (by decide)).1))
    · have hu_in : u ∈ e₁ := by rw [← h1]; simp
      have hu_lt : ∀ x ∈ S, x ≠ u → lt u x := fun x hx hxu ↦ hlt_of_le_ne (hu_le x hx) hxu.symm
      have hne_u : ∀ x : Option (Fin 6),
          x ∈ ({some 0, some 1, some 4, some 5} : Finset (Option (Fin 6))) → x ≠ u := by
        intro x hx; have h1' := hu_in; revert h1' hx; generalize u = a; revert a x; decide
      exact h_four_impossible (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he₀ he₂
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
    · have hu_in : u ∈ e₂ := by rw [← h2]; simp
      have hu_lt : ∀ x ∈ S, x ≠ u → lt u x := fun x hx hxu ↦ hlt_of_le_ne (hu_le x hx) hxu.symm
      have hne_u : ∀ x : Option (Fin 6),
          x ∈ ({some 0, some 1, some 2, some 3} : Finset (Option (Fin 6))) → x ≠ u := by
        intro x hx; have h2' := hu_in; revert h2' hx; generalize u = a; revert a x; decide
      exact h_four_impossible (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he₀ he₁
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
        (trans hnone_u (hu_lt _ (by decide) (hne_u _ (by decide))))
  · have h1 : u ∈ S := huS
    have h2 : none = u := hnone_eq
    revert h1 h2
    generalize u = x
    revert x
    decide
  · have hu_cases : u = some 0 ∨ u = some 1 ∨ u = some 2 ∨
        u = some 3 ∨ u = some 4 ∨ u = some 5 := by
      have h1 : u ∈ S := huS; revert h1; generalize u = x; revert x; decide
    have he₀' : ({none, some 1, some 0} : Finset (Option (Fin 6))) ∈
        threeK2.coneOption.circuits := by
      convert he₀ using 1
      ext z; simp only [e₀, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have he₁' : ({none, some 3, some 2} : Finset (Option (Fin 6))) ∈
        threeK2.coneOption.circuits := by
      convert he₁ using 1
      ext z; simp only [e₁, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have he₂' : ({none, some 5, some 4} : Finset (Option (Fin 6))) ∈
        threeK2.coneOption.circuits := by
      convert he₂ using 1
      ext z; simp only [e₂, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    rcases hu_cases with hu0 | hu1 | hu2 | hu3 | hu4 | hu5
    · exact threeK2_no_u_lt_none lin hlin hu_le hu_none
        (v' := some 1) (a₁ := some 2) (b₁ := some 3) (a₂ := some 4) (b₂ := some 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu0]; decide) (by rw [hu0]; decide) (by rw [hu0]; decide)
        (by rw [hu0]; decide) (by rw [hu0]; decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu0]; exact he₀) he₁ he₂
    · exact threeK2_no_u_lt_none lin hlin hu_le hu_none
        (v' := some 0) (a₁ := some 2) (b₁ := some 3) (a₂ := some 4) (b₂ := some 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu1]; decide) (by rw [hu1]; decide) (by rw [hu1]; decide)
        (by rw [hu1]; decide) (by rw [hu1]; decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu1]; exact he₀') he₁ he₂
    · exact threeK2_no_u_lt_none lin hlin hu_le hu_none
        (v' := some 3) (a₁ := some 0) (b₁ := some 1) (a₂ := some 4) (b₂ := some 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu2]; decide) (by rw [hu2]; decide) (by rw [hu2]; decide)
        (by rw [hu2]; decide) (by rw [hu2]; decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu2]; exact he₁) he₀ he₂
    · exact threeK2_no_u_lt_none lin hlin hu_le hu_none
        (v' := some 2) (a₁ := some 0) (b₁ := some 1) (a₂ := some 4) (b₂ := some 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu3]; decide) (by rw [hu3]; decide) (by rw [hu3]; decide)
        (by rw [hu3]; decide) (by rw [hu3]; decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu3]; exact he₁') he₀ he₂
    · exact threeK2_no_u_lt_none lin hlin hu_le hu_none
        (v' := some 5) (a₁ := some 0) (b₁ := some 1) (a₂ := some 2) (b₂ := some 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu4]; decide) (by rw [hu4]; decide) (by rw [hu4]; decide)
        (by rw [hu4]; decide) (by rw [hu4]; decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu4]; exact he₂) he₀ he₁
    · exact threeK2_no_u_lt_none lin hlin hu_le hu_none
        (v' := some 4) (a₁ := some 0) (b₁ := some 1) (a₂ := some 2) (b₂ := some 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu5]; decide) (by rw [hu5]; decide) (by rw [hu5]; decide)
        (by rw [hu5]; decide) (by rw [hu5]; decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [hu5]; exact he₂') he₀ he₁

/-! ### Examples 5.4, 5.5, and 5.7 -/

/-- The facet `F = 124579` (`{0, 1, 3, 4, 6, 8}` in `Fin 9`) from Example 5.4. -/
def exPandQF : Finset (Fin 9) := {0, 1, 3, 4, 6, 8}

/-- Explicit verification of `V \ F = 368`, `p_F = 3`, `q_F = 6`, `\init(F) = {1, 2}`,
`\fin(F) = {7, 9}`, `F(7) = 124569`, `F(9) = 124578`, and `F(5) = 123479` in Example 5.4
(`\label{ex:pandq}`, lines 764–768). -/
theorem exPandQ_computations :
    ∃ (hp : (Finset.univ \ exPandQF).Nonempty)
      (hq : ((Finset.univ \ exPandQF).erase (smallestMissing exPandQF hp)).Nonempty)
      (hb6 : ((Finset.univ \ exPandQF).filter (· < (6 : Fin 9))).Nonempty)
      (hb8 : ((Finset.univ \ exPandQF).filter (· < (8 : Fin 9))).Nonempty)
      (hb4 : ((Finset.univ \ exPandQF).filter (· < (4 : Fin 9))).Nonempty),
    Finset.univ \ exPandQF = ({2, 5, 7} : Finset (Fin 9)) ∧
    smallestMissing exPandQF hp = 2 ∧
    secondSmallestMissing exPandQF hq = 5 ∧
    initSet exPandQF hp = ({0, 1} : Finset (Fin 9)) ∧
    finSet exPandQF hq = ({6, 8} : Finset (Fin 9)) ∧
    bumpFacet exPandQF 6 hb6 = ({0, 1, 3, 4, 5, 8} : Finset (Fin 9)) ∧
    bumpFacet exPandQF 8 hb8 = ({0, 1, 3, 4, 6, 7} : Finset (Fin 9)) ∧
    bumpFacet exPandQF 4 hb4 = ({0, 1, 2, 3, 6, 8} : Finset (Fin 9)) ∧
    Finset.univ \ bumpFacet exPandQF 4 hb4 = ({4, 5, 7} : Finset (Fin 9)) ∧
    LexLt (bumpFacet exPandQF 6 hb6) exPandQF ∧
    LexLt (bumpFacet exPandQF 8 hb8) exPandQF := by
  have hp : (Finset.univ \ exPandQF).Nonempty := by decide
  have hp_eq : smallestMissing exPandQF hp = 2 :=
    smallestMissing_eq_of_mem hp (by decide) (by decide)
  have hq : ((Finset.univ \ exPandQF).erase (smallestMissing exPandQF hp)).Nonempty := by
    rw [hp_eq]; decide
  have hq_eq : secondSmallestMissing exPandQF hq = 5 :=
    secondSmallestMissing_eq_of_mem hq hp_eq (by decide) (by decide)
  have hb6 : ((Finset.univ \ exPandQF).filter (· < (6 : Fin 9))).Nonempty := by decide
  have hb8 : ((Finset.univ \ exPandQF).filter (· < (8 : Fin 9))).Nonempty := by decide
  have hb4 : ((Finset.univ \ exPandQF).filter (· < (4 : Fin 9))).Nonempty := by decide
  have hb6_eq : bumpFacet exPandQF 6 hb6 = ({0, 1, 3, 4, 5, 8} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 5) hb6 (by decide) (by decide)).trans (by decide)
  have hb8_eq : bumpFacet exPandQF 8 hb8 = ({0, 1, 3, 4, 6, 7} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 7) hb8 (by decide) (by decide)).trans (by decide)
  have hb4_eq : bumpFacet exPandQF 4 hb4 = ({0, 1, 2, 3, 6, 8} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 2) hb4 (by decide) (by decide)).trans (by decide)
  refine ⟨hp, hq, hb6, hb8, hb4, by decide, hp_eq, hq_eq, ?_, ?_, hb6_eq, hb8_eq, hb4_eq,
    ?_, ?_, ?_⟩
  · change exPandQF.filter (· < smallestMissing exPandQF hp) = {0, 1}; rw [hp_eq]; decide
  · change exPandQF.filter (secondSmallestMissing exPandQF hq < ·) = {6, 8}; rw [hq_eq]; decide
  · rw [hb4_eq]; decide
  · rw [hb6_eq]; exact lexLt_of_mem (m := 5) (by decide) (by decide) (by decide)
  · rw [hb8_eq]; exact lexLt_of_mem (m := 7) (by decide) (by decide) (by decide)

/-- The facet `F = 23478` (`{1, 2, 3, 6, 7}`) on `Fin 9` from Example 5.5. -/
def exIllustrateF : Finset (Fin 9) := {1, 2, 3, 6, 7}

/-- The facet `G = 12678` (`{0, 1, 5, 6, 7}`) on `Fin 9` from Example 5.5. -/
def exIllustrateG : Finset (Fin 9) := {0, 1, 5, 6, 7}

/-- Explicit verification of `V \ F = 1569`, `p_F = 1`, `q_F = 5`, `\init(F) = \emptyset`,
`\fin(F) = {7, 8}`, `F(2) = 13478`, `F(3) = 12478`, `F(4) = 12378`, `p_G = 3`, `V \ G = 3459`,
and `V \ F(3) = 3569` in Example 5.5 (`\label{ex:Illustrate5.1}`, lines 819–831). -/
theorem exIllustrate_computations :
    ∃ (hpF : (Finset.univ \ exIllustrateF).Nonempty)
      (hqF : ((Finset.univ \ exIllustrateF).erase (smallestMissing exIllustrateF hpF)).Nonempty)
      (hb1 : ((Finset.univ \ exIllustrateF).filter (· < (1 : Fin 9))).Nonempty)
      (hb2 : ((Finset.univ \ exIllustrateF).filter (· < (2 : Fin 9))).Nonempty)
      (hb3 : ((Finset.univ \ exIllustrateF).filter (· < (3 : Fin 9))).Nonempty)
      (hpG : (Finset.univ \ exIllustrateG).Nonempty),
    Finset.univ \ exIllustrateF = ({0, 4, 5, 8} : Finset (Fin 9)) ∧
    smallestMissing exIllustrateF hpF = 0 ∧
    secondSmallestMissing exIllustrateF hqF = 4 ∧
    initSet exIllustrateF hpF = ∅ ∧
    finSet exIllustrateF hqF = ({6, 7} : Finset (Fin 9)) ∧
    bumpFacet exIllustrateF 1 hb1 = ({0, 2, 3, 6, 7} : Finset (Fin 9)) ∧
    bumpFacet exIllustrateF 2 hb2 = ({0, 1, 3, 6, 7} : Finset (Fin 9)) ∧
    bumpFacet exIllustrateF 3 hb3 = ({0, 1, 2, 6, 7} : Finset (Fin 9)) ∧
    smallestMissing exIllustrateG hpG = 2 ∧
    Finset.univ \ exIllustrateG = ({2, 3, 4, 8} : Finset (Fin 9)) ∧
    Finset.univ \ bumpFacet exIllustrateF 2 hb2 = ({2, 4, 5, 8} : Finset (Fin 9)) := by
  have hpF : (Finset.univ \ exIllustrateF).Nonempty := by decide
  have hpF_eq : smallestMissing exIllustrateF hpF = 0 :=
    smallestMissing_eq_of_mem hpF (by decide) (by decide)
  have hqF : ((Finset.univ \ exIllustrateF).erase (smallestMissing exIllustrateF hpF)).Nonempty :=
    by rw [hpF_eq]; decide
  have hqF_eq : secondSmallestMissing exIllustrateF hqF = 4 :=
    secondSmallestMissing_eq_of_mem hqF hpF_eq (by decide) (by decide)
  have hb1 : ((Finset.univ \ exIllustrateF).filter (· < (1 : Fin 9))).Nonempty := by decide
  have hb2 : ((Finset.univ \ exIllustrateF).filter (· < (2 : Fin 9))).Nonempty := by decide
  have hb3 : ((Finset.univ \ exIllustrateF).filter (· < (3 : Fin 9))).Nonempty := by decide
  have hpG : (Finset.univ \ exIllustrateG).Nonempty := by decide
  have hpG_eq : smallestMissing exIllustrateG hpG = 2 :=
    smallestMissing_eq_of_mem hpG (by decide) (by decide)
  have hb1_eq : bumpFacet exIllustrateF 1 hb1 = ({0, 2, 3, 6, 7} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 0) hb1 (by decide) (by decide)).trans (by decide)
  have hb2_eq : bumpFacet exIllustrateF 2 hb2 = ({0, 1, 3, 6, 7} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 0) hb2 (by decide) (by decide)).trans (by decide)
  have hb3_eq : bumpFacet exIllustrateF 3 hb3 = ({0, 1, 2, 6, 7} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 0) hb3 (by decide) (by decide)).trans (by decide)
  refine ⟨hpF, hqF, hb1, hb2, hb3, hpG, by decide, hpF_eq, hqF_eq, ?_, ?_, hb1_eq, hb2_eq,
    hb3_eq, hpG_eq, by decide, ?_⟩
  · change exIllustrateF.filter (· < smallestMissing exIllustrateF hpF) = ∅; rw [hpF_eq]; decide
  · change exIllustrateF.filter (secondSmallestMissing exIllustrateF hqF < ·) = {6, 7}
    rw [hqF_eq]; decide
  · rw [hb2_eq]; decide

/-- The underclosed `3`-clutter on `[6]` (`Fin 6`, `0`-indexed) with 11 circuits
`{123, 124, 125, 134, 135, 234, 235, 236, 245, 345, 346}` from Example 5.7
(`\label{ex:complete_shelling}`, line 848). -/
def exCompleteShellingH : TauCeti.UniformHypergraph 3 (Fin 6) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
            {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {2, 3, 4}, {2, 3, 5}}
  edge_card := by decide

/-- `exCompleteShellingH` is underclosed (`\label{ex:complete_shelling}`, line 850). -/
theorem exCompleteShelling_isUnderclosed :
    (toClutter exCompleteShellingH).IsUnderclosedWith := by
  refine isUnderclosedWith_of_bounded ?_
  intro e he
  rw [mem_toClutter_circuits] at he
  simp only [exCompleteShellingH, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro f hcard hfC hmin hle; rw [mem_toClutter_circuits] at hfC; revert f hcard hfC hmin hle;
     decide)

/-- The nine facets `{123, 124, 134, 135, 234, 235, 236, 245, 345}` of
`dual exCompleteShellingH` in lexicographic order (`\label{ex:complete_shelling}`, line 852). -/
def exCompleteShellingFacets : Fin 9 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 3}
  | 2 => {0, 2, 3}
  | 3 => {0, 2, 4}
  | 4 => {1, 2, 3}
  | 5 => {1, 2, 4}
  | 6 => {1, 2, 5}
  | 7 => {1, 3, 4}
  | 8 => {2, 3, 4}

/-- `exCompleteShellingFacets` is a lexicographic shelling of `dual exCompleteShellingH`, and
both `234` (index `4`, with minimum vertex `2 < 3`) and `345` (index `8`, with minimum vertex
`3 ≥ 3`) are homology facets. -/
theorem exCompleteShelling_lex_and_homology :
    IsLexShellingOrder 2 9 exCompleteShellingFacets ∧
    dual exCompleteShellingH = PreAbstractSimplicialComplex.ofFacets exCompleteShellingFacets ∧
    PreAbstractSimplicialComplex.restrictionSet exCompleteShellingFacets 4 = {1, 2, 3} ∧
    PreAbstractSimplicialComplex.restrictionSet exCompleteShellingFacets 8 = {2, 3, 4} := by
  refine ⟨⟨fun j i hij ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · change ∃ h : (symmDiff (exCompleteShellingFacets j) (exCompleteShellingFacets i)).Nonempty,
      (symmDiff (exCompleteShellingFacets j) (exCompleteShellingFacets i)).min' h ∈
        exCompleteShellingFacets j
    fin_cases j <;> fin_cases i <;> revert hij <;> decide
  · rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
    exact ⟨by decide, by intro j i hij; fin_cases j <;> fin_cases i <;> revert hij <;> decide⟩
  · refine SetLike.ext fun σ ↦ ?_
    rw [mem_dual_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff]
    by_cases hle3 : σ.card ≤ 3
    · have hcases : σ.card = 0 ∨ σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · rw [Finset.card_eq_zero.mp h0]; decide
      · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
        fin_cases a <;> decide
      · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
        fin_cases a <;> fin_cases b <;> revert hab <;> decide
      · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hab hac hbc <;> decide
    · constructor
      · intro h
        have hcard_sdiff : (Finset.univ \ σ).card ≤ 2 := by
          have hsub : (Finset.univ \ σ).card + σ.card = 6 := by
            rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ σ), Finset.card_univ,
              Fintype.card_fin]
          omega
        obtain ⟨_, f, hf3, _, hfsub⟩ := h
        have hsubf : (Finset.univ \ f).card + f.card = 6 := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ f), Finset.card_univ,
            Fintype.card_fin]
        have := Finset.card_le_card hfsub
        omega
      · rintro ⟨_, i, hi⟩
        have hle := Finset.card_le_card hi
        fin_cases i <;> simp_all [exCompleteShellingFacets] <;> omega
  · ext x
    rw [PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset]
    fin_cases x <;> decide
  · ext x
    rw [PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset]
    fin_cases x <;> decide

/-! ### Compiling Counterexamples for Source Discrepancies -/

/-- **Counterexample to Erratum 1 (`Interval_ArXiv.tex:738`)**: Lemma 5.2
(`\label{lem:F(j)_properties}`, bullet 2) states `|F(j) ∩ F| = d` where `|F| = d` (line 700),
whereas `|F(j) ∩ F| = d - 1` (already reflected in Example 5.4 at line 766, where `d = 6` and
`|F(7) ∩ F| = 5`). -/
theorem erratum1_bumpFacet_inter_card_ne :
    ∃ (hb6 : ((Finset.univ \ exPandQF).filter (· < (6 : Fin 9))).Nonempty),
    exPandQF.card = 6 ∧
    (bumpFacet exPandQF 6 hb6 ∩ exPandQF).card = 5 ∧
    (bumpFacet exPandQF 6 hb6 ∩ exPandQF).card ≠ exPandQF.card := by
  have hb6 : ((Finset.univ \ exPandQF).filter (· < (6 : Fin 9))).Nonempty := by decide
  have hb6_eq : bumpFacet exPandQF 6 hb6 = ({0, 1, 3, 4, 5, 8} : Finset (Fin 9)) :=
    (bumpFacet_eq_of_mem (i := 5) hb6 (by decide) (by decide)).trans (by decide)
  refine ⟨hb6, by decide, ?_, ?_⟩ <;> rw [hb6_eq] <;> decide

end ShellingExamples

end Papers.arxiv_2606_28610

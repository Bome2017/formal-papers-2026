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
# Worked Examples, Figures, and Infinite Coning Families (Sections 2–4)

Formal verification of the worked examples, diagrams, and infinite coning family in Sections 2–4 of
Dochtermann–Goeckner–Pavelka (`arXiv:2606.28610`):
- Example 2.2: chordal graph on `[5]`, its complement, the 5 facets of its
  dual complex, and its lexicographic shelling (`exDualH`, `exDual_isChordal`,
  `exDual_isLexShellable`).
- Example 3.5: cointerval `4`-clutter on `[6]`, its reverse-underclosed
  complement, and its `i`-layers (`exUndercointH`, `exUndercoint_isCointerval`).
- Examples 4.1 and 4.5: underclosed `4`-clutter on `[7]` whose
  deletion `C \ 7` remains underclosed while its contraction `C / 7` is not underclosed yet still
  admits the simplicial vertex `6` (`exContractionC`,
  `exContractionC_contract_six_not_isUnderclosed`, `exContractionC_contract_six_simplicial_five`).
- Figure 1 (`\label{fig:chordalnotint}`: `\label{fig:A}`) and
  the iterated coning family (`exists_chordal_not_isUnderclosed_uniform`): the 3-sun, its
  complement, the subdivided claw `S(K_{1,3})` (chordal and not underclosed), and the resulting
  infinite family of `(r + 2)`-uniform clutters that are chordal and not underclosed.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 2.2 (`\label{ex:dual}`, lines 291–293).
  - Section 3 (`\label{ex:undercoint}`, lines 392–413).
  - Section 4 (`\label{ex:contraction}`, Example 4.5, line 667,
    lines 446–670).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28610

section Examples

open Finset

/-! ### Finite-domain decision bridges -/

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

private theorem isUnderclosedWith_of_powersetCard {V : Type*} [LinearOrder V] [Fintype V]
    {C : Clutter V}
    (h : ∀ e ∈ C.circuits, ∀ f ∈ (Finset.univ : Finset V).powersetCard e.card,
      f ∉ C.circuits →
      (∃ m ∈ e, m ∈ f ∧ (∀ x ∈ e, m ≤ x) ∧ (∀ y ∈ f, m ≤ y)) →
      (∀ z ∈ e, (e.filter (· ≤ z)).card ≤ (f.filter (· ≤ z)).card) →
      False) :
    C.IsUnderclosedWith :=
  isUnderclosedWith_of_bounded fun e he f hcard hfC hmin hle ↦
    h e he f (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ f, hcard⟩) hfC hmin hle

private theorem isSimplicialVertex_of_bounded {V : Type*} [DecidableEq V]
    {C : Clutter V} {v : V}
    (h : ∀ e₁ ∈ C.circuits, ∀ e₂ ∈ C.circuits, e₁ ≠ e₂ → v ∈ e₁ → v ∈ e₂ →
      ∃ e₃ ∈ C.circuits, e₃ ⊆ (e₁ ∪ e₂).erase v) :
    C.IsSimplicialVertex v :=
  fun _ _ he₁ he₂ hne hv₁ hv₂ ↦ h _ he₁ _ he₂ hne hv₁ hv₂

private theorem isSimplicialVertex_of_subset_pair {V : Type*} [DecidableEq V]
    {D : Clutter V} {v w : V} (h : ∀ e ∈ D.circuits, v ∈ e → e ⊆ ({v, w} : Finset V)) :
    D.IsSimplicialVertex v := by
  intro e₁ e₂ he₁ he₂ hne hv₁ hv₂
  exfalso
  have hsub₁ := h e₁ he₁ hv₁
  have hsub₂ := h e₂ he₂ hv₂
  by_cases hw₁ : w ∈ e₁
  · have he₁_eq : e₁ = {v, w} := by
      refine Finset.Subset.antisymm hsub₁ ?_
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₁
      · rw [Finset.mem_singleton.mp hx']; exact hw₁
    by_cases hw₂ : w ∈ e₂
    · have he₂_eq : e₂ = {v, w} := by
        refine Finset.Subset.antisymm hsub₂ ?_
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₂
        · rw [Finset.mem_singleton.mp hx']; exact hw₂
      exact hne (he₁_eq.trans he₂_eq.symm)
    · have he₂_sub_e₁ : e₂ ⊆ e₁ := by
        intro x hx
        have hxw := hsub₂ hx
        rcases Finset.mem_insert.mp hxw with rfl | hx'
        · exact hv₁
        · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hw₂
      exact absurd he₂_sub_e₁ (D.antichain he₂ he₁ hne.symm)
  · have he₁_sub_e₂ : e₁ ⊆ e₂ := by
      intro x hx
      have hxw := hsub₁ hx
      rcases Finset.mem_insert.mp hxw with rfl | hx'
      · exact hv₂
      · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hw₁
    exact absurd he₁_sub_e₂ (D.antichain he₁ he₂ hne)

private theorem underclosed_pair_between {V : Type*} (lin : LinearOrder V) [DecidableEq V]
    {C : Clutter V} (hC : @Clutter.IsUnderclosedWith V lin C)
    {a b z : V} (hab_mem : ({a, b} : Finset V) ∈ C.circuits)
    (haz : lin.lt a z) (hzb : lin.lt z b) :
    ({a, z} : Finset V) ∈ C.circuits := by
  let : LinearOrder V := lin
  have hab : a < b := lt_trans haz hzb
  have hmin : ({a, b} : Finset V).min' (Finset.insert_nonempty a _) = a := by
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self a _))
    refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hx']; exact hab.le
  have hz_notMem : z ∉ ({a, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_gt haz, ne_of_lt hzb⟩
  have hrep := hC.replace_mem hab_mem (Finset.insert_nonempty a _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    (by rw [hmin]; exact haz) hzb.le hz_notMem
  have heq : insert z (({a, b} : Finset V).erase b) = {a, z} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨_, rfl | rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · contradiction
    · rintro (rfl | rfl)
      · exact Or.inr ⟨ne_of_lt hab, Or.inl rfl⟩
      · exact Or.inl rfl
  rwa [heq] at hrep

/-! ### Example 2.2 -/

/-- The `2`-clutter (graph) on `[5]` (`Fin 5`, `0`-indexed) with edges `{12, 13, 23, 34, 45}`
from Example 2.2 (`\label{ex:dual}`, line 292). -/
def exDualH : TauCeti.UniformHypergraph 2 (Fin 5) where
  edges := {{0, 1}, {0, 2}, {1, 2}, {2, 3}, {3, 4}}
  edge_card := by decide

/-- The complement `\overline{C}` in Example 2.2 has edges `{14, 15, 24, 25, 35}`. -/
theorem exDual_compl_edges :
    (complDual exDualH).edges.image (fun e ↦ e.map (ofDualEmb (Fin 5))) =
      ({{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 4}} : Finset (Finset (Fin 5))) := by
  decide

/-- The graph `exDualH` is chordal. -/
theorem exDual_isChordal : (toClutter exDualH).IsChordal := by
  intro W' U D hm hW'
  have hsupp := hm.supportedOn_and_disjoint (fun _ _ ↦ Finset.subset_univ _)
  by_cases h4 : (4 : Fin 5) ∈ W'
  · refine ⟨4, h4, isSimplicialVertex_of_subset_pair (w := 3) fun e he h4e ↦ ?_⟩
    obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
    have h4f : (4 : Fin 5) ∈ f := hef h4e
    simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
    · exact hef.trans (by decide)
  · by_cases h3 : (3 : Fin 5) ∈ W'
    · refine ⟨3, h3, isSimplicialVertex_of_subset_pair (w := 2) fun e he h3e ↦ ?_⟩
      obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
      have h3f : (3 : Fin 5) ∈ f := hef h3e
      simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exfalso; revert h3f; decide
      · exfalso; revert h3f; decide
      · exfalso; revert h3f; decide
      · exact hef.trans (by decide)
      · intro x hx
        have hxf := hef hx
        rcases Finset.mem_insert.mp hxf with rfl | hx4
        · decide
        · exfalso
          exact h4 (Finset.mem_singleton.mp hx4 ▸ hsupp.1 e he hx)
    · by_cases h2 : (2 : Fin 5) ∈ W'
      · by_cases h0 : (0 : Fin 5) ∈ W'
        · by_cases h1 : (1 : Fin 5) ∈ W'
          · refine ⟨2, h2, fun e₁ e₂ he₁ he₂ hne h2e₁ h2e₂ ↦ ?_⟩
            have h01_sub_WU : ({0, 1} : Finset (Fin 5)) ⊆ W' ∪ U := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact Finset.mem_union_left _ h0
              · exact Finset.mem_union_left _ (Finset.mem_singleton.mp hx1 ▸ h1)
            obtain ⟨e₃, he₃, he₃_sub⟩ :=
              hm.exists_circuit_subset_sdiff (g := {0, 1}) (by decide) h01_sub_WU
            have he₃_eq : e₃ = {0, 1} := by
              refine Finset.Subset.antisymm (he₃_sub.trans Finset.sdiff_subset) ?_
              obtain ⟨f₃, hf₃, he₃f₃, hf₃U⟩ := hm.exists_circuit_supset he₃
              have h0U : (0 : Fin 5) ∉ U := Finset.disjoint_left.mp hm.disjoint h0
              have h1U : (1 : Fin 5) ∉ U := Finset.disjoint_left.mp hm.disjoint h1
              have hf₃_sub : f₃ ⊆ {0, 1} ∪ U := by
                intro x hx
                by_cases hxe₃ : x ∈ e₃
                · exact Finset.mem_union_left _ ((he₃_sub.trans Finset.sdiff_subset) hxe₃)
                · exact Finset.mem_union_right _ (hf₃U (Finset.mem_sdiff.mpr ⟨hx, hxe₃⟩))
              simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert,
                Finset.mem_singleton] at hf₃
              rcases hf₃ with rfl | rfl | rfl | rfl | rfl
              · intro x hx
                by_contra hxe₃
                have hxU := hf₃U (Finset.mem_sdiff.mpr ⟨hx, hxe₃⟩)
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact h0U hxU
                · exact h1U (Finset.mem_singleton.mp hx1 ▸ hxU)
              · exfalso
                have h2U : (2 : Fin 5) ∈ U := by
                  have h2in := hf₃_sub (by decide : (2 : Fin 5) ∈ ({0, 2} : Finset (Fin 5)))
                  rcases Finset.mem_union.mp h2in with h201 | h2U
                  · exfalso; revert h201; decide
                  · exact h2U
                exact Finset.disjoint_left.mp hm.disjoint h2 h2U
              · exfalso
                have h2U : (2 : Fin 5) ∈ U := by
                  have h2in := hf₃_sub (by decide : (2 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)))
                  rcases Finset.mem_union.mp h2in with h201 | h2U
                  · exfalso; revert h201; decide
                  · exact h2U
                exact Finset.disjoint_left.mp hm.disjoint h2 h2U
              · exfalso
                have h2U : (2 : Fin 5) ∈ U := by
                  have h2in := hf₃_sub (by decide : (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)))
                  rcases Finset.mem_union.mp h2in with h201 | h2U
                  · exfalso; revert h201; decide
                  · exact h2U
                exact Finset.disjoint_left.mp hm.disjoint h2 h2U
              · exfalso
                have h0134 : ∀ x : Fin 5,
                    x ∈ ({0, 1} : Finset (Fin 5)) → x ∈ ({3, 4} : Finset (Fin 5)) → False := by
                  decide
                have he₃_emp : e₃ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
                  h0134 x ((he₃_sub.trans Finset.sdiff_subset) hx) (he₃f₃ hx)
                exact absurd (he₃_emp ▸ Finset.empty_subset e₁)
                  (D.antichain he₃ he₁ (he₃_emp ▸ (Finset.ne_empty_of_mem h2e₁).symm))
            have hsub012 : ∀ e ∈ D.circuits, (2 : Fin 5) ∈ e → e ⊆ {0, 1, 2} := by
              intro e he h2e
              obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
              have h2f : (2 : Fin 5) ∈ f := hef h2e
              simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert,
                Finset.mem_singleton] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl
              · exfalso; revert h2f; decide
              · exact hef.trans (by decide)
              · exact hef.trans (by decide)
              · intro x hx
                have hxf := hef hx
                rcases Finset.mem_insert.mp hxf with rfl | hx3
                · decide
                · exfalso
                  exact h3 (Finset.mem_singleton.mp hx3 ▸ hsupp.1 e he hx)
              · exfalso; revert h2f; decide
            refine ⟨{0, 1}, he₃_eq ▸ he₃, ?_⟩
            have h1sub := hsub012 e₁ he₁ h2e₁
            have h2sub := hsub012 e₂ he₂ h2e₂
            have hnot_s2 : ∀ e ∈ D.circuits, e ≠ {2} := by
              intro e he heq
              have heq1 : e = e₁ :=
                D.eq_of_subset he he₁ (heq ▸ Finset.singleton_subset_iff.mpr h2e₁)
              have heq2 : e = e₂ :=
                D.eq_of_subset he he₂ (heq ▸ Finset.singleton_subset_iff.mpr h2e₂)
              exact hne (heq1.symm.trans heq2)
            by_cases h0e₁ : (0 : Fin 5) ∈ e₁
            · by_cases h1e₁ : (1 : Fin 5) ∈ e₁
              · exfalso
                have he₁_eq : e₁ = {0, 1, 2} := by
                  refine Finset.Subset.antisymm h1sub ?_
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact h0e₁
                  · rcases Finset.mem_insert.mp hx' with rfl | hx''
                    · exact h1e₁
                    · exact Finset.mem_singleton.mp hx'' ▸ h2e₁
                exact absurd (he₁_eq ▸ by decide : ({0, 1} : Finset (Fin 5)) ⊆ e₁)
                  (D.antichain (he₃_eq ▸ he₃) he₁ (he₁_eq ▸ by decide))
              · have he₁_eq : e₁ = {0, 2} := by
                  refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
                  · have hx012 := h1sub hx
                    rcases Finset.mem_insert.mp hx012 with rfl | hx'
                    · exact Finset.mem_insert_self 0 _
                    · rcases Finset.mem_insert.mp hx' with rfl | hx''
                      · exact absurd hx h1e₁
                      · exact Finset.mem_insert_of_mem hx''
                  · rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact h0e₁
                    · exact Finset.mem_singleton.mp hx' ▸ h2e₁
                have h1e₂ : (1 : Fin 5) ∈ e₂ := by
                  by_contra h1not
                  have he₂_sub : e₂ ⊆ {0, 2} := by
                    intro x hx
                    have hx012 := h2sub hx
                    rcases Finset.mem_insert.mp hx012 with rfl | hx'
                    · exact Finset.mem_insert_self 0 _
                    · rcases Finset.mem_insert.mp hx' with rfl | hx''
                      · exact absurd hx h1not
                      · exact Finset.mem_insert_of_mem hx''
                  exact absurd (he₁_eq ▸ he₂_sub) (D.antichain he₂ he₁ hne.symm)
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_left _ h0e₁⟩
                · have hx1 := Finset.mem_singleton.mp hx'
                  subst hx1
                  exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right _ h1e₂⟩
            · have he₁_eq : e₁ = {1, 2} := by
                refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
                · have hx012 := h1sub hx
                  rcases Finset.mem_insert.mp hx012 with rfl | hx'
                  · exact absurd hx h0e₁
                  · exact hx'
                · rcases Finset.mem_insert.mp hx with rfl | hx'
                  · by_contra h1not
                    apply hnot_s2 e₁ he₁
                    refine Finset.Subset.antisymm (fun y hy ↦ ?_)
                      (Finset.singleton_subset_iff.mpr h2e₁)
                    have hy012 := h1sub hy
                    rcases Finset.mem_insert.mp hy012 with rfl | hy'
                    · exact absurd hy h0e₁
                    · rcases Finset.mem_insert.mp hy' with rfl | hy''
                      · exact absurd hy h1not
                      · exact hy''
                  · exact Finset.mem_singleton.mp hx' ▸ h2e₁
              have h0e₂ : (0 : Fin 5) ∈ e₂ := by
                by_contra h0not
                have he₂_sub : e₂ ⊆ {1, 2} := by
                  intro x hx
                  have hx012 := h2sub hx
                  rcases Finset.mem_insert.mp hx012 with rfl | hx'
                  · exact absurd hx h0not
                  · exact hx'
                exact absurd (he₁_eq ▸ he₂_sub) (D.antichain he₂ he₁ hne.symm)
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right _ h0e₂⟩
              · have hx1 := Finset.mem_singleton.mp hx'
                subst hx1
                exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_left _ (he₁_eq ▸ by simp)⟩
          · refine ⟨2, h2, isSimplicialVertex_of_subset_pair (w := 0) fun e he h2e ↦ ?_⟩
            obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
            have h2f : (2 : Fin 5) ∈ f := hef h2e
            simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert,
              Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl | rfl | rfl
            · exfalso; revert h2f; decide
            · exact hef.trans (by decide)
            · intro x hx
              have hxf := hef hx
              rcases Finset.mem_insert.mp hxf with rfl | hx2
              · exfalso; exact h1 (hsupp.1 e he hx)
              · rcases Finset.mem_singleton.mp hx2 with rfl
                exact Finset.mem_insert_self 2 _
            · intro x hx
              have hxf := hef hx
              rcases Finset.mem_insert.mp hxf with rfl | hx3
              · decide
              · exfalso; exact h3 (Finset.mem_singleton.mp hx3 ▸ hsupp.1 e he hx)
            · exfalso; revert h2f; decide
        · refine ⟨2, h2, isSimplicialVertex_of_subset_pair (w := 1) fun e he h2e ↦ ?_⟩
          obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
          have h2f : (2 : Fin 5) ∈ f := hef h2e
          simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert,
            Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl
          · exfalso; revert h2f; decide
          · intro x hx
            have hxf := hef hx
            rcases Finset.mem_insert.mp hxf with rfl | hx2
            · exfalso; exact h0 (hsupp.1 e he hx)
            · rcases Finset.mem_singleton.mp hx2 with rfl
              exact Finset.mem_insert_self 2 _
          · exact hef.trans (by decide)
          · intro x hx
            have hxf := hef hx
            rcases Finset.mem_insert.mp hxf with rfl | hx3
            · decide
            · exfalso; exact h3 (Finset.mem_singleton.mp hx3 ▸ hsupp.1 e he hx)
          · exfalso; revert h2f; decide
      · by_cases h0 : (0 : Fin 5) ∈ W'
        · refine ⟨0, h0, isSimplicialVertex_of_subset_pair (w := 1) fun e he h0e ↦ ?_⟩
          obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
          have h0f : (0 : Fin 5) ∈ f := hef h0e
          simp only [exDualH, mem_toClutter_circuits, Finset.mem_insert,
            Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl
          · exact hef
          · intro x hx
            have hxf := hef hx
            rcases Finset.mem_insert.mp hxf with rfl | hx2
            · exact Finset.mem_insert_self 0 _
            · exfalso; exact h2 (Finset.mem_singleton.mp hx2 ▸ hsupp.1 e he hx)
          · exfalso; revert h0f; decide
          · exfalso; revert h0f; decide
          · exfalso; revert h0f; decide
        · obtain ⟨v, hvW'⟩ := hW'
          have hv1 : v = 1 := by fin_cases v <;> simp_all
          subst hv1
          refine ⟨1, hvW', isSimplicialVertex_of_subset_pair (w := 1) fun e he _ ↦ ?_⟩
          intro x hx
          have hxW' := hsupp.1 e he hx
          have hx1 : x = 1 := by fin_cases x <;> simp_all
          simp [hx1]

/-- The five facets `{124, 134, 135, 234, 235}` of `dual exDualH` in lexicographic order
(`\label{ex:dual}`, line 292). -/
def exDualFacets : Fin 5 → Finset (Fin 5)
  | 0 => {0, 1, 3}
  | 1 => {0, 2, 3}
  | 2 => {0, 2, 4}
  | 3 => {1, 2, 3}
  | 4 => {1, 2, 4}

/-- The dual complex `dual exDualH` is lexicographically shellable. -/
theorem exDual_isLexShellable : IsLexShellable (dual exDualH) 2 := by
  refine ⟨5, exDualFacets, ⟨fun j i hij ↦ ?_, ?_⟩, ?_⟩
  · change ∃ h : (symmDiff (exDualFacets j) (exDualFacets i)).Nonempty,
      (symmDiff (exDualFacets j) (exDualFacets i)).min' h ∈ exDualFacets j
    fin_cases j <;> fin_cases i <;> revert hij <;> decide
  · rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
    exact ⟨by decide, by intro j i hij; fin_cases j <;> fin_cases i <;> revert hij <;> decide⟩
  · refine SetLike.ext fun σ ↦ ?_
    rw [mem_dual_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff]
    revert σ; decide

/-! ### Example 3.5 -/

/-- The `4`-clutter on `[6]` (`Fin 6`, `0`-indexed) with circuits
`{1234, 1235, 1236, 1246, 1256, 1346, 1356, 1456}` from Example 3.5. -/
def exUndercointH : TauCeti.UniformHypergraph 4 (Fin 6) where
  edges := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 5},
            {0, 1, 4, 5}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}}
  edge_card := by decide

private theorem ofDualEmb_fin6_apply (x : (Fin 6)ᵒᵈ) :
    ofDualEmb (Fin 6) x = OrderDual.ofDual x := rfl

private theorem finset_fin6_card4_eq (s : Finset (Fin 6)) (hs : s.card = 4) :
    ∃ (a b c d : Fin 6), a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} := by
  let emb := s.orderEmbOfFin hs
  refine ⟨emb 0, emb 1, emb 2, emb 3,
    emb.strictMono (by decide), emb.strictMono (by decide), emb.strictMono (by decide), ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := hmem
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s hs _

/-- Its complement `\overline{C}` is underclosed with respect to the reverse ordering on `[6]`
(`\label{ex:undercoint}`, lines 397–401). -/
theorem exUndercoint_compl_isUnderclosed :
    (toClutter (complDual exUndercointH)).IsUnderclosedWith := by
  refine isUnderclosedWith_of_bounded ?_
  intro e he f hcard hfC hmin hle
  rw [mem_toClutter_circuits, mem_complDual_edges] at he hfC
  simp only [exUndercointH, Finset.mem_insert, Finset.mem_singleton] at he hfC
  obtain ⟨m, hme, hmf, hmin_e, hmin_f⟩ := hmin
  let e' : Finset (Fin 6) := e.map (ofDualEmb (Fin 6))
  let f' : Finset (Fin 6) := f.map (ofDualEmb (Fin 6))
  let m' : Fin 6 := OrderDual.ofDual m
  have he' : e' = e.map (ofDualEmb (Fin 6)) := rfl
  have hf' : f' = f.map (ofDualEmb (Fin 6)) := rfl
  have hm'e : m' ∈ e' := Finset.mem_map.mpr ⟨m, hme, rfl⟩
  have hm'f : m' ∈ f' := Finset.mem_map.mpr ⟨m, hmf, rfl⟩
  have hmin_e' : ∀ x ∈ e', x ≤ m' := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hmin_e y hy
  have hmin_f' : ∀ y ∈ f', y ≤ m' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hmin_f x hx
  have hle' : ∀ z ∈ e', (e'.filter (z ≤ ·)).card ≤ (f'.filter (z ≤ ·)).card := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    have h1 : e'.filter (ofDualEmb (Fin 6) w ≤ ·) = (e.filter (· ≤ w)).map (ofDualEmb (Fin 6)) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_map, Finset.mem_filter, ofDualEmb_fin6_apply]
      exact ⟨fun ⟨⟨y, hy, hyx⟩, hwy⟩ ↦
        ⟨y, ⟨hy, by change OrderDual.ofDual w ≤ OrderDual.ofDual y; rw [hyx]; exact hwy⟩, hyx⟩,
        fun ⟨y, ⟨hy, hyw⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, by rw [← hyx]; exact hyw⟩⟩
    have h2 : f'.filter (ofDualEmb (Fin 6) w ≤ ·) = (f.filter (· ≤ w)).map (ofDualEmb (Fin 6)) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_map, Finset.mem_filter, ofDualEmb_fin6_apply]
      exact ⟨fun ⟨⟨y, hy, hyx⟩, hwy⟩ ↦
        ⟨y, ⟨hy, by change OrderDual.ofDual w ≤ OrderDual.ofDual y; rw [hyx]; exact hwy⟩, hyx⟩,
        fun ⟨y, ⟨hy, hyw⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, by rw [← hyx]; exact hyw⟩⟩
    rw [h1, h2, Finset.card_map, Finset.card_map]
    exact hle w hw
  have he4 : e'.card = 4 := by rw [he', Finset.card_map]; exact he.1
  have hf4 : f'.card = 4 := by rw [hf', Finset.card_map, hcard]; exact he.1
  have he_not : ¬ (e' = {0, 1, 2, 3} ∨ e' = {0, 1, 2, 4} ∨ e' = {0, 1, 2, 5} ∨
      e' = {0, 1, 3, 5} ∨ e' = {0, 1, 4, 5} ∨ e' = {0, 2, 3, 5} ∨
      e' = {0, 2, 4, 5} ∨ e' = {0, 3, 4, 5}) := he.2
  have he_seven : e' = {0, 1, 3, 4} ∨ e' = {0, 2, 3, 4} ∨ e' = {1, 2, 3, 4} ∨
      e' = {1, 2, 3, 5} ∨ e' = {1, 2, 4, 5} ∨ e' = {1, 3, 4, 5} ∨ e' = {2, 3, 4, 5} := by
    obtain ⟨a, b, c, d, hab, hbc, hcd, he_abcd⟩ := finset_fin6_card4_eq e' he4
    rw [he_abcd] at he_not ⊢
    clear he_abcd
    revert a b c d hab hbc hcd he_not; decide
  have hf_mem : f' = {0, 1, 2, 3} ∨ f' = {0, 1, 2, 4} ∨ f' = {0, 1, 2, 5} ∨
      f' = {0, 1, 3, 5} ∨ f' = {0, 1, 4, 5} ∨ f' = {0, 2, 3, 5} ∨
      f' = {0, 2, 4, 5} ∨ f' = {0, 3, 4, 5} := by
    by_contra h
    exact hfC ⟨by rw [← Finset.card_map (ofDualEmb (Fin 6))]; exact hf4, h⟩
  clear_value e' f' m'
  clear he' hf'
  rcases he_seven with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hf_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (revert hm'e hm'f hmin_e' hmin_f' hle' m'; decide)

/-- By Theorem 3.4, `exUndercointH` is cointerval
(`\label{ex:undercoint}`, line 411). -/
theorem exUndercoint_isCointerval : IsCointerval exUndercointH :=
  (isCointerval_iff_isUnderclosedWith_compl exUndercointH).mpr exUndercoint_compl_isUnderclosed

/-- The `1`-layer (`0`-indexed) of `exUndercointH` has the 8 `3`-edges
`{234, 235, 236, 246, 256, 346, 356, 456}` while the `i`-layers for `i ≥ 2` are empty
(`\label{ex:undercoint}`, lines 403–407). -/
theorem exUndercoint_layers :
    (layer exUndercointH 0).edges =
      ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 5},
        {1, 4, 5}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} : Finset (Finset (Fin 6))) ∧
    ∀ i : Fin 6, i ≠ 0 → (layer exUndercointH i).edges = ∅ := by
  decide

/-! ### Examples 4.1 and 4.5 -/

/-- The `4`-clutter on `[7]` (`Fin 7`, `0`-indexed) with circuits
`{1234, 1235, 1236, 2345, 2346, 2347, 3456, 4567}` from Example 4.1. -/
def exContractionC : Clutter (Fin 7) where
  circuits := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {1, 2, 3, 4},
               {1, 2, 3, 5}, {1, 2, 3, 6}, {2, 3, 4, 5}, {3, 4, 5, 6}}
  antichain := antichain_of_card_eq (k := 4) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)

private theorem finset_fin7_card4_eq (f : Finset (Fin 7)) (hf : f.card = 4) :
    ∃ (a b c d : Fin 7), a < b ∧ b < c ∧ c < d ∧ f = {a, b, c, d} := by
  let emb := f.orderEmbOfFin hf
  refine ⟨emb 0, emb 1, emb 2, emb 3,
    emb.strictMono (by decide), emb.strictMono (by decide), emb.strictMono (by decide), ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := hmem
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem f hf _

private def allFin7Card4 : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4},
   {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 4, 5}, {0, 1, 4, 6}, {0, 1, 5, 6},
   {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 4, 5}, {0, 2, 4, 6},
   {0, 2, 5, 6}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 4, 5, 6},
   {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 2, 4, 6},
   {1, 2, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 5, 6}, {1, 4, 5, 6},
   {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}}

private theorem finset_fin7_card4_mem_all (f : Finset (Fin 7)) (hf : f.card = 4) :
    f ∈ allFin7Card4 := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := finset_fin7_card4_eq f hf
  revert a b c d hab hbc hcd; decide

/-- `exContractionC` is underclosed under the standard ordering of `[7]`
(`\label{ex:contraction}`, line 449). -/
theorem exContractionC_isUnderclosed : exContractionC.IsUnderclosedWith := by
  refine isUnderclosedWith_of_bounded ?_
  intro e he f hcard hfC hmin hle
  simp only [exContractionC, Finset.mem_insert, Finset.mem_singleton] at he hfC
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have hf_mem := finset_fin7_card4_mem_all f hcard
     simp only [allFin7Card4, Finset.mem_insert, Finset.mem_singleton] at hf_mem
     rcases hf_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       (revert hfC hmin hle; decide))

/-- Vertex `7` (`6 : Fin 7`) is simplicial in `exContractionC`
(`\label{ex:contraction}`, line 449). -/
theorem exContractionC_simplicial_six : exContractionC.IsSimplicialVertex 6 := by
  refine isSimplicialVertex_of_bounded ?_
  simp only [exContractionC, Finset.mem_insert, Finset.mem_singleton]
  rintro e₁ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    e₂ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) hne hv₁ hv₂ <;>
    first
    | (exfalso; revert hv₁ hv₂; decide)
    | (exfalso; revert hne; decide)
    | exact ⟨{1, 2, 3, 5}, by decide, by decide⟩

/-- The deletion `C \ 7` has circuits `{1234, 1235, 1236, 2345, 2346, 3456}` and is underclosed
(`\label{ex:contraction}`, lines 451–460). -/
theorem exContractionC_del_six :
    (exContractionC.del 6).circuits =
      ({{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5},
        {1, 2, 3, 4}, {1, 2, 3, 5}, {2, 3, 4, 5}} : Finset (Finset (Fin 7))) ∧
    (exContractionC.del 6).IsUnderclosedWith := by
  refine ⟨by decide, isUnderclosedWith_of_bounded ?_⟩
  intro e he f hcard hfC hmin hle
  rw [Clutter.mem_del_circuits] at he hfC
  simp only [exContractionC, Finset.mem_insert, Finset.mem_singleton] at he hfC
  rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h6⟩ <;>
    first
    | (exfalso; revert h6; decide)
    | (have hf_mem := finset_fin7_card4_mem_all f hcard
       simp only [allFin7Card4, Finset.mem_insert, Finset.mem_singleton] at hf_mem
       rcases hf_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         (revert hfC hmin hle; decide))

/-- The contraction `C / 7` has circuits `{1235, 1236, 234, 456}`
(`\label{ex:contraction}`, lines 455–458). -/
theorem exContractionC_contract_six_circuits :
    (exContractionC.contract 6).circuits =
      ({{0, 1, 2, 4}, {0, 1, 2, 5}, {1, 2, 3}, {3, 4, 5}} : Finset (Finset (Fin 7))) := by
  decide

/-- The contraction `C / 7` is **not** underclosed under any ordering of its vertices
(`\label{ex:contraction}`, line 460). -/
theorem exContractionC_contract_six_not_isUnderclosed :
    ¬ (exContractionC.contract 6).IsUnderclosed := by
  rintro ⟨lin, hlin⟩
  let : LinearOrder (Fin 7) := lin
  let lt := lin.lt
  let le := lin.le
  have hc0124 : ({0, 1, 2, 4} : Finset (Fin 7)) ∈ (exContractionC.contract 6).circuits := by
    rw [exContractionC_contract_six_circuits]; decide
  have hc0125 : ({0, 1, 2, 5} : Finset (Fin 7)) ∈ (exContractionC.contract 6).circuits := by
    rw [exContractionC_contract_six_circuits]; decide
  have hc123 : ({1, 2, 3} : Finset (Fin 7)) ∈ (exContractionC.contract 6).circuits := by
    rw [exContractionC_contract_six_circuits]; decide
  have hc345 : ({3, 4, 5} : Finset (Fin 7)) ∈ (exContractionC.contract 6).circuits := by
    rw [exContractionC_contract_six_circuits]; decide
  have hnot : ∀ s : Finset (Fin 7),
      s ∉ ({({0, 1, 2, 4} : Finset (Fin 7)), {0, 1, 2, 5}, {1, 2, 3}, {3, 4, 5}} :
        Finset (Finset (Fin 7))) →
      s ∉ (exContractionC.contract 6).circuits := by
    intro s hs
    rw [exContractionC_contract_six_circuits]
    exact hs
  have hmin_of : ∀ {s : Finset (Fin 7)} (hne : s.Nonempty) {y : Fin 7},
      y ∈ s → (∀ x ∈ s, le y x) → @Finset.min' (Fin 7) lin s hne = y :=
    fun {s} hne {y} hy hle ↦
      @PartialOrder.le_antisymm (Fin 7) lin.toPartialOrder _ _
        (@Finset.min'_le (Fin 7) lin s y hy) (@Finset.le_min' (Fin 7) lin s hne y hle)
  have hno_share_min : ∀ {e₁ e₂ : Finset (Fin 7)},
      e₁ ∈ (exContractionC.contract 6).circuits → e₂ ∈ (exContractionC.contract 6).circuits →
      ∀ (he₁ : e₁.Nonempty) (he₂ : e₂.Nonempty),
        @Finset.min' (Fin 7) lin e₁ he₁ = @Finset.min' (Fin 7) lin e₂ he₂ →
        e₁.card = e₂.card :=
    fun h1 h2 he1 he2 hmin ↦
      @Clutter.IsUnderclosedWith.min_card_eq (Fin 7) lin _ hlin _ _ h1 h2 he1 he2 hmin
  have hrep_of : ∀ {e : Finset (Fin 7)}, e ∈ (exContractionC.contract 6).circuits →
      ∀ (hne : e.Nonempty) {x y : Fin 7}, x ∈ e →
      lt (@Finset.min' (Fin 7) lin e hne) y → le y x → y ∉ e →
      insert y (e.erase x) ∈ (exContractionC.contract 6).circuits :=
    fun {e} he hne {x y} hx hminy hyx hy ↦
      @Clutter.IsUnderclosedWith.replace_mem (Fin 7) lin inferInstance
        (exContractionC.contract 6) hlin _ he hne _ _ hx hminy hyx hy
  have hlt_of : ∀ {a b : Fin 7}, le a b → a ≠ b → lt a b :=
    fun hle hne ↦ @lt_of_le_of_ne (Fin 7) lin.toPartialOrder _ _ hle hne
  have hle_of : ∀ {a b : Fin 7}, lt a b → le a b :=
    fun hlt ↦ @le_of_lt (Fin 7) lin.toPreorder _ _ hlt
  let S : Finset (Fin 7) := {0, 1, 2, 3, 4, 5}
  let m := @Finset.min' (Fin 7) lin S (by decide)
  have hmS : m ∈ S := @Finset.min'_mem (Fin 7) lin S (by decide)
  have hm_le : ∀ x ∈ S, le m x := fun x hx ↦ @Finset.min'_le (Fin 7) lin S x hx
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
    have hmS' := hmS; revert hmS'; generalize m = x; intro hx; fin_cases x <;> revert hx <;> decide
  rcases hm_cases with hm0 | hm1 | hm2 | hm3 | hm4 | hm5
  · let T : Finset (Fin 7) := {1, 2, 3, 4, 5}
    let u := @Finset.min' (Fin 7) lin T (by decide)
    have huT : u ∈ T := @Finset.min'_mem (Fin 7) lin T (by decide)
    have hu_le : ∀ x ∈ T, le u x := fun x hx ↦ @Finset.min'_le (Fin 7) lin T x hx
    have h0_min0124 : @Finset.min' (Fin 7) lin ({0, 1, 2, 4} : Finset (Fin 7)) (by decide) = 0 :=
      hmin_of (by decide) (by decide) fun x hx ↦ hm0 ▸ hm_le x (by revert x hx; decide)
    have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by
      have huT' := huT
      revert huT'; generalize u = x; intro hx; fin_cases x <;> revert hx <;> decide
    rcases hu_cases with hu1 | hu2 | hu3 | hu4 | hu5
    · rcases @lt_trichotomy (Fin 7) lin 3 4 with h34 | h34 | h43
      · have hrep := hrep_of hc0124 (by decide)
          (by decide : (4 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
          (by rw [h0_min0124]; exact hlt_of (hm0 ▸ hm_le 3 (by decide)) (by decide))
          (hle_of h34) (by decide)
        exact absurd hrep (hnot _ (by decide))
      · exact absurd h34 (by decide)
      · have h1_min123 : @Finset.min' (Fin 7) lin ({1, 2, 3} : Finset (Fin 7)) (by decide) = 1 :=
          hmin_of (by decide) (by decide) fun x hx ↦ hu1 ▸ hu_le x (by revert x hx; decide)
        have hrep := hrep_of hc123 (by decide)
          (by decide : (3 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)))
          (by rw [h1_min123]; exact hlt_of (hu1 ▸ hu_le 4 (by decide)) (by decide))
          (hle_of h43) (by decide)
        exact absurd hrep (hnot _ (by decide))
    · rcases @lt_trichotomy (Fin 7) lin 3 4 with h34 | h34 | h43
      · have hrep := hrep_of hc0124 (by decide)
          (by decide : (4 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
          (by rw [h0_min0124]; exact hlt_of (hm0 ▸ hm_le 3 (by decide)) (by decide))
          (hle_of h34) (by decide)
        exact absurd hrep (hnot _ (by decide))
      · exact absurd h34 (by decide)
      · have h2_min123 : @Finset.min' (Fin 7) lin ({1, 2, 3} : Finset (Fin 7)) (by decide) = 2 :=
          hmin_of (by decide) (by decide) fun x hx ↦ hu2 ▸ hu_le x (by revert x hx; decide)
        have hrep := hrep_of hc123 (by decide)
          (by decide : (3 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)))
          (by rw [h2_min123]; exact hlt_of (hu2 ▸ hu_le 4 (by decide)) (by decide))
          (hle_of h43) (by decide)
        exact absurd hrep (hnot _ (by decide))
    · have hrep := hrep_of hc0124 (by decide)
        (by decide : (4 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
        (by rw [h0_min0124]; exact hlt_of (hm0 ▸ hm_le 3 (by decide)) (by decide))
        (hu3 ▸ hu_le 4 (by decide)) (by decide)
      exact absurd hrep (hnot _ (by decide))
    · rcases @lt_trichotomy (Fin 7) lin 3 1 with h31 | h31 | h13
      · have hrep := hrep_of hc0124 (by decide)
          (by decide : (1 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
          (by rw [h0_min0124]; exact hlt_of (hm0 ▸ hm_le 3 (by decide)) (by decide))
          (hle_of h31) (by decide)
        exact absurd hrep (hnot _ (by decide))
      · exact absurd h31 (by decide)
      · have h4_min345 : @Finset.min' (Fin 7) lin ({3, 4, 5} : Finset (Fin 7)) (by decide) = 4 :=
          hmin_of (by decide) (by decide) fun x hx ↦ hu4 ▸ hu_le x (by revert x hx; decide)
        have hrep := hrep_of hc345 (by decide)
          (by decide : (3 : Fin 7) ∈ ({3, 4, 5} : Finset (Fin 7)))
          (by rw [h4_min345]; exact hlt_of (hu4 ▸ hu_le 1 (by decide)) (by decide))
          (hle_of h13) (by decide)
        exact absurd hrep (hnot _ (by decide))
    · rcases @lt_trichotomy (Fin 7) lin 3 1 with h31 | h31 | h13
      · have hrep := hrep_of hc0124 (by decide)
          (by decide : (1 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
          (by rw [h0_min0124]; exact hlt_of (hm0 ▸ hm_le 3 (by decide)) (by decide))
          (hle_of h31) (by decide)
        exact absurd hrep (hnot _ (by decide))
      · exact absurd h31 (by decide)
      · have h5_min345 : @Finset.min' (Fin 7) lin ({3, 4, 5} : Finset (Fin 7)) (by decide) = 5 :=
          hmin_of (by decide) (by decide) fun x hx ↦ hu5 ▸ hu_le x (by revert x hx; decide)
        have hrep := hrep_of hc345 (by decide)
          (by decide : (3 : Fin 7) ∈ ({3, 4, 5} : Finset (Fin 7)))
          (by rw [h5_min345]; exact hlt_of (hu5 ▸ hu_le 1 (by decide)) (by decide))
          (hle_of h13) (by decide)
        exact absurd hrep (hnot _ (by decide))
  · have h1 := hmin_of (by decide) (by decide : (1 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
      fun x hx ↦ hm1 ▸ hm_le x (by revert x hx; decide)
    have h2 := hmin_of (by decide) (by decide : (1 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)))
      fun x hx ↦ hm1 ▸ hm_le x (by revert x hx; decide)
    have hc := hno_share_min hc0124 hc123 (by decide) (by decide) (h1.trans h2.symm)
    revert hc; decide
  · have h1 := hmin_of (by decide) (by decide : (2 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
      fun x hx ↦ hm2 ▸ hm_le x (by revert x hx; decide)
    have h2 := hmin_of (by decide) (by decide : (2 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)))
      fun x hx ↦ hm2 ▸ hm_le x (by revert x hx; decide)
    have hc := hno_share_min hc0124 hc123 (by decide) (by decide) (h1.trans h2.symm)
    revert hc; decide
  · have h3_min123 : @Finset.min' (Fin 7) lin ({1, 2, 3} : Finset (Fin 7)) (by decide) = 3 :=
      hmin_of (by decide) (by decide) fun x hx ↦ hm3 ▸ hm_le x (by revert x hx; decide)
    have h3_min345 : @Finset.min' (Fin 7) lin ({3, 4, 5} : Finset (Fin 7)) (by decide) = 3 :=
      hmin_of (by decide) (by decide) fun x hx ↦ hm3 ▸ hm_le x (by revert x hx; decide)
    rcases @lt_trichotomy (Fin 7) lin 1 4 with h14 | h14 | h41
    · have hrep := hrep_of hc345 (by decide)
        (by decide : (4 : Fin 7) ∈ ({3, 4, 5} : Finset (Fin 7)))
        (by rw [h3_min345]; exact hlt_of (hm3 ▸ hm_le 1 (by decide)) (by decide))
        (hle_of h14) (by decide)
      exact absurd hrep (hnot _ (by decide))
    · exact absurd h14 (by decide)
    · have hrep := hrep_of hc123 (by decide)
        (by decide : (1 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7)))
        (by rw [h3_min123]; exact hlt_of (hm3 ▸ hm_le 4 (by decide)) (by decide))
        (hle_of h41) (by decide)
      exact absurd hrep (hnot _ (by decide))
  · have h1 := hmin_of (by decide) (by decide : (4 : Fin 7) ∈ ({0, 1, 2, 4} : Finset (Fin 7)))
      fun x hx ↦ hm4 ▸ hm_le x (by revert x hx; decide)
    have h2 := hmin_of (by decide) (by decide : (4 : Fin 7) ∈ ({3, 4, 5} : Finset (Fin 7)))
      fun x hx ↦ hm4 ▸ hm_le x (by revert x hx; decide)
    have hc := hno_share_min hc0124 hc345 (by decide) (by decide) (h1.trans h2.symm)
    revert hc; decide
  · have h1 := hmin_of (by decide) (by decide : (5 : Fin 7) ∈ ({0, 1, 2, 5} : Finset (Fin 7)))
      fun x hx ↦ hm5 ▸ hm_le x (by revert x hx; decide)
    have h2 := hmin_of (by decide) (by decide : (5 : Fin 7) ∈ ({3, 4, 5} : Finset (Fin 7)))
      fun x hx ↦ hm5 ▸ hm_le x (by revert x hx; decide)
    have hc := hno_share_min hc0125 hc345 (by decide) (by decide) (h1.trans h2.symm)
    revert hc; decide

/-- Example 4.5 (lines 529–531): although `C / 7` is not underclosed, vertex `6` (`5 : Fin 7`)
is simplicial in `C / 7`. -/
theorem exContractionC_contract_six_simplicial_five :
    (exContractionC.contract 6).IsSimplicialVertex 5 := by
  refine isSimplicialVertex_of_bounded ?_
  rw [exContractionC_contract_six_circuits]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro e₁ (rfl | rfl | rfl | rfl) e₂ (rfl | rfl | rfl | rfl) hne hv₁ hv₂ <;>
    first
    | (exfalso; revert hv₁ hv₂; decide)
    | (exfalso; revert hne; decide)
    | exact ⟨{0, 1, 2, 4}, by decide, by decide⟩

/-! ### Figure 1 and Iterated Coning Family -/

/-- Figure 1(a) (`\label{fig:A}`, lines 550–575): the `3`-sun (net graph) on `6` vertices,
a chordal graph that is not an interval graph. -/
def figA : Clutter (Fin 6) where
  circuits := {{0, 1}, {1, 2}, {0, 2}, {0, 3}, {1, 4}, {2, 5}}
  antichain := antichain_of_card_eq (k := 2) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)

/-- Figure 1(b) (`\label{fig:B}`, lines 581–611): the complement of the `3`-sun on `6` vertices,
a chordal graph that is not an interval graph. -/
def figB : Clutter (Fin 6) where
  circuits := {{0, 4}, {0, 5}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}}
  antichain := antichain_of_card_eq (k := 2) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)

/-- Figure 1(c) (`\label{fig:C}`, lines 617–645): the subdivided claw `S(K_{1,3})` on `7`
vertices (`v_1, v_2, v_3 = 0, 1, 2`, center `v_4 = 3`, leaves `p_1, p_2, p_3 = 4, 5, 6`), a
tree (hence chordal) that is not an interval graph. -/
def figC : Clutter (Fin 7) where
  circuits := {{0, 4}, {1, 5}, {2, 6}, {0, 3}, {1, 3}, {2, 3}}
  antichain := antichain_of_card_eq (k := 2) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)

/-- The subdivided claw `figC` is chordal. -/
theorem figC_isChordal : figC.IsChordal := by
  intro W' U D hm hW'
  have hsupp := hm.supportedOn_and_disjoint (fun _ _ ↦ Finset.subset_univ _)
  by_cases h4 : (4 : Fin 7) ∈ W'
  · refine ⟨4, h4, isSimplicialVertex_of_subset_pair (w := 0) fun e he h4e ↦ ?_⟩
    obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
    have h4f : (4 : Fin 7) ∈ f := hef h4e
    simp only [figC, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hef.trans (by decide)
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
    · exfalso; revert h4f; decide
  · by_cases h5 : (5 : Fin 7) ∈ W'
    · refine ⟨5, h5, isSimplicialVertex_of_subset_pair (w := 1) fun e he h5e ↦ ?_⟩
      obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
      have h5f : (5 : Fin 7) ∈ f := hef h5e
      simp only [figC, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert h5f; decide
      · exact hef.trans (by decide)
      · exfalso; revert h5f; decide
      · exfalso; revert h5f; decide
      · exfalso; revert h5f; decide
      · exfalso; revert h5f; decide
    · by_cases h6 : (6 : Fin 7) ∈ W'
      · refine ⟨6, h6, isSimplicialVertex_of_subset_pair (w := 2) fun e he h6e ↦ ?_⟩
        obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
        have h6f : (6 : Fin 7) ∈ f := hef h6e
        simp only [figC, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; revert h6f; decide
        · exfalso; revert h6f; decide
        · exact hef.trans (by decide)
        · exfalso; revert h6f; decide
        · exfalso; revert h6f; decide
        · exfalso; revert h6f; decide
      · by_cases h0 : (0 : Fin 7) ∈ W'
        · refine ⟨0, h0, isSimplicialVertex_of_subset_pair (w := 3) fun e he h0e ↦ ?_⟩
          obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
          have h0f : (0 : Fin 7) ∈ f := hef h0e
          simp only [figC, Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
          · intro x hx
            have hxf := hef hx
            rcases Finset.mem_insert.mp hxf with rfl | hx4
            · exact Finset.mem_insert_self 0 _
            · exfalso
              exact h4 (Finset.mem_singleton.mp hx4 ▸ hsupp.1 e he hx)
          · exfalso; revert h0f; decide
          · exfalso; revert h0f; decide
          · exact hef
          · exfalso; revert h0f; decide
          · exfalso; revert h0f; decide
        · by_cases h1 : (1 : Fin 7) ∈ W'
          · refine ⟨1, h1, isSimplicialVertex_of_subset_pair (w := 3) fun e he h1e ↦ ?_⟩
            obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
            have h1f : (1 : Fin 7) ∈ f := hef h1e
            simp only [figC, Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
            · exfalso; revert h1f; decide
            · intro x hx
              have hxf := hef hx
              rcases Finset.mem_insert.mp hxf with rfl | hx5
              · exact Finset.mem_insert_self 1 _
              · exfalso
                exact h5 (Finset.mem_singleton.mp hx5 ▸ hsupp.1 e he hx)
            · exfalso; revert h1f; decide
            · exfalso; revert h1f; decide
            · exact hef
            · exfalso; revert h1f; decide
          · by_cases h2 : (2 : Fin 7) ∈ W'
            · refine ⟨2, h2, isSimplicialVertex_of_subset_pair (w := 3) fun e he h2e ↦ ?_⟩
              obtain ⟨f, hf, hef, _⟩ := hm.exists_circuit_supset he
              have h2f : (2 : Fin 7) ∈ f := hef h2e
              simp only [figC, Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
              · exfalso; revert h2f; decide
              · exfalso; revert h2f; decide
              · intro x hx
                have hxf := hef hx
                rcases Finset.mem_insert.mp hxf with rfl | hx6
                · exact Finset.mem_insert_self 2 _
                · exfalso
                  exact h6 (Finset.mem_singleton.mp hx6 ▸ hsupp.1 e he hx)
              · exfalso; revert h2f; decide
              · exfalso; revert h2f; decide
              · exact hef
            · obtain ⟨v, hvW'⟩ := hW'
              have hv3 : v = 3 := by fin_cases v <;> simp_all
              subst hv3
              refine ⟨3, hvW', isSimplicialVertex_of_subset_pair (w := 3) fun e he _ ↦ ?_⟩
              intro x hx
              have hxW' := hsupp.1 e he hx
              have hx3 : x = 3 := by fin_cases x <;> simp_all
              simp [hx3]

private theorem figC_not_pair (x y : Fin 7) (hx3 : x ≠ 3) (hy3 : y ≠ 3)
    (hnot : ¬ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨ (x = 1 ∧ y = 5) ∨
       (x = 5 ∧ y = 1) ∨ (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2))) :
    ({x, y} : Finset (Fin 7)) ∉ figC.circuits := by
  fin_cases x <;> fin_cases y <;> revert hx3 hy3 hnot <;> decide

private theorem figC_unique_leaf_nbr {x y b : Fin 7} (hb : b ∈ ({4, 5, 6} : Finset (Fin 7)))
    (hxb : ({x, b} : Finset (Fin 7)) ∈ figC.circuits)
    (hby : ({b, y} : Finset (Fin 7)) ∈ figC.circuits) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases b <;> revert hb hxb hby <;> decide

private theorem figC_not_3_leaf (b : Fin 7) (hb : b ∈ ({4, 5, 6} : Finset (Fin 7))) :
    ({3, b} : Finset (Fin 7)) ∉ figC.circuits := by
  fin_cases b <;> revert hb <;> decide

private theorem figC_edge_symm {x y : Fin 7} (h : ({x, y} : Finset (Fin 7)) ∈ figC.circuits) :
    ({y, x} : Finset (Fin 7)) ∈ figC.circuits := by
  rwa [Finset.pair_comm]

private theorem figC_012_ne3 {x : Fin 7} (hx : x ∈ ({0, 1, 2} : Finset (Fin 7))) : x ≠ 3 := by
  revert x hx; decide

private theorem figC_012_not_456 {x : Fin 7}
    (hx : x ∈ ({0, 1, 2} : Finset (Fin 7))) (hb : x ∈ ({4, 5, 6} : Finset (Fin 7))) : False := by
  revert x hx hb; decide

private theorem figC_012_not_pair_cond {x y : Fin 7}
    (hx : x ∈ ({0, 1, 2} : Finset (Fin 7))) (hy : y ∈ ({0, 1, 2} : Finset (Fin 7))) (hxy : x ≠ y) :
    ¬ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨ (x = 1 ∧ y = 5) ∨
       (x = 5 ∧ y = 1) ∨ (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2)) := by
  revert x y hx hy hxy; decide

private theorem figC_3_mem {x : Fin 7}
    (hx : x ∈ ({0, 1, 2} : Finset (Fin 7))) : ({3, x} : Finset (Fin 7)) ∈ figC.circuits := by
  revert x hx; decide

private theorem figC_no_two_gt3 (lin : LinearOrder (Fin 7))
    (hlin : @Clutter.IsUnderclosedWith (Fin 7) lin figC)
    {u v b : Fin 7}
    (hu : u ∈ ({0, 1, 2} : Finset (Fin 7))) (hv : v ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hb : b ∈ ({4, 5, 6} : Finset (Fin 7))) (huv : u ≠ v)
    (hub : ({u, b} : Finset (Fin 7)) ∈ figC.circuits)
    (h3u : lin.lt 3 u) (huv_lt : lin.lt u v) : False := by
  let trich := @lt_trichotomy (Fin 7) lin
  rcases trich b 3 with hb3 | rfl | h3b
  · exact figC_not_3_leaf b hb
      (figC_edge_symm (underclosed_pair_between lin hlin (figC_edge_symm hub) hb3 h3u))
  · revert hb; decide
  · rcases trich b v with hbv | rfl | hvb
    · exact figC_not_3_leaf b hb (underclosed_pair_between lin hlin (figC_3_mem hv) h3b hbv)
    · exact figC_012_not_456 hv hb
    · exact figC_not_pair u v (figC_012_ne3 hu) (figC_012_ne3 hv)
        (figC_012_not_pair_cond hu hv huv)
        (underclosed_pair_between lin hlin hub huv_lt hvb)

private theorem figC_leaf_between (lin : LinearOrder (Fin 7))
    (hlin : @Clutter.IsUnderclosedWith (Fin 7) lin figC)
    {x y b : Fin 7}
    (hx : x ∈ ({0, 1, 2} : Finset (Fin 7))) (hy : y ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hb : b ∈ ({4, 5, 6} : Finset (Fin 7))) (hxy : x ≠ y)
    (hxb : ({x, b} : Finset (Fin 7)) ∈ figC.circuits)
    (hxy_lt : lin.lt x y) (hy3 : lin.lt y 3) : lin.lt x b ∧ lin.lt b y := by
  let trich := @lt_trichotomy (Fin 7) lin
  rcases trich b x with _ | rfl | hxb_lt
  · exact False.elim (figC_not_pair x y (figC_012_ne3 hx) (figC_012_ne3 hy)
      (figC_012_not_pair_cond hx hy hxy)
      (underclosed_pair_between lin hlin (figC_edge_symm (figC_3_mem hx)) hxy_lt hy3))
  · exact False.elim (figC_012_not_456 hx hb)
  · refine ⟨hxb_lt, ?_⟩
    rcases trich b y with hby | rfl | hyb
    · exact hby
    · exact False.elim (figC_012_not_456 hy hb)
    · exact False.elim (figC_not_pair x y (figC_012_ne3 hx) (figC_012_ne3 hy)
        (figC_012_not_pair_cond hx hy hxy)
        (underclosed_pair_between lin hlin hxb hxy_lt hyb))

private theorem figC_no_case_two_lt3 (lin : LinearOrder (Fin 7))
    (hlin : @Clutter.IsUnderclosedWith (Fin 7) lin figC)
    {u v w bu bv bw : Fin 7}
    (hu : u ∈ ({0, 1, 2} : Finset (Fin 7))) (hv : v ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hw : w ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hbu : bu ∈ ({4, 5, 6} : Finset (Fin 7))) (hbv : bv ∈ ({4, 5, 6} : Finset (Fin 7)))
    (hbw : bw ∈ ({4, 5, 6} : Finset (Fin 7)))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hub : ({u, bu} : Finset (Fin 7)) ∈ figC.circuits)
    (hvb : ({v, bv} : Finset (Fin 7)) ∈ figC.circuits)
    (hwb : ({w, bw} : Finset (Fin 7)) ∈ figC.circuits)
    (huv_lt : lin.lt u v) (hv3 : lin.lt v 3) : False := by
  let trich := @lt_trichotomy (Fin 7) lin
  let trans : ∀ {a b c : Fin 7}, lin.lt a b → lin.lt b c → lin.lt a c :=
    fun hab hbc ↦ @lt_trans (Fin 7) lin.toPreorder _ _ _ hab hbc
  rcases trich w 3 with hw3 | rfl | h3w
  · rcases trich v w with hvw_lt | rfl | hwv_lt
    · have hvb_prop := figC_leaf_between lin hlin hv hw hbv hvw hvb hvw_lt hw3
      exact absurd
        (figC_unique_leaf_nbr hbv hvb (figC_edge_symm (underclosed_pair_between lin hlin
          (figC_edge_symm (figC_3_mem hu)) (trans huv_lt hvb_prop.1) (trans hvb_prop.2 hw3))))
        huv.symm
    · exact hvw rfl
    · have hwb_prop := figC_leaf_between lin hlin hw hv hbw hvw.symm hwb hwv_lt hv3
      rcases trich u w with huw_lt | rfl | hwu_lt
      · exact absurd
          (figC_unique_leaf_nbr hbw hwb (figC_edge_symm (underclosed_pair_between lin hlin
            (figC_edge_symm (figC_3_mem hu)) (trans huw_lt hwb_prop.1) (trans hwb_prop.2 hv3))))
          huw.symm
      · exact huw rfl
      · have hub_prop := figC_leaf_between lin hlin hu hv hbu huv hub huv_lt hv3
        exact absurd
          (figC_unique_leaf_nbr hbu hub (figC_edge_symm (underclosed_pair_between lin hlin
            (figC_edge_symm (figC_3_mem hw)) (trans hwu_lt hub_prop.1) (trans hub_prop.2 hv3))))
          huw
  · revert hw; decide
  · rcases trich bv 3 with hbv3 | rfl | h3bv
    · rcases trich bv v with hbv_v | rfl | hv_bv
      · rcases trich bv u with hbv_u | rfl | hu_bv
        · have hbv_edge : ({bv, v} : Finset (Fin 7)) ∈ figC.circuits := figC_edge_symm hvb
          exact absurd
            (figC_unique_leaf_nbr hbv hvb
              (underclosed_pair_between lin hlin hbv_edge hbv_u huv_lt))
            huv.symm
        · exact figC_012_not_456 hu hbv
        · exact absurd
            (figC_unique_leaf_nbr hbv hvb (figC_edge_symm
              (underclosed_pair_between lin hlin (figC_edge_symm (figC_3_mem hu)) hu_bv hbv3)))
            huv.symm
      · exact figC_012_not_456 hv hbv
      · exact absurd
          (figC_unique_leaf_nbr hbv hvb (figC_edge_symm (underclosed_pair_between lin hlin
            (figC_edge_symm (figC_3_mem hu)) (trans huv_lt hv_bv) hbv3)))
          huv.symm
    · revert hbv; decide
    · rcases trich bv w with hbv_w | rfl | hw_bv
      · exact figC_not_3_leaf bv hbv (underclosed_pair_between lin hlin (figC_3_mem hw) h3bv hbv_w)
      · exact figC_012_not_456 hw hbv
      · exact figC_not_pair v w (figC_012_ne3 hv) (figC_012_ne3 hw)
          (figC_012_not_pair_cond hv hw hvw)
          (underclosed_pair_between lin hlin hvb (trans hv3 h3w) hw_bv)

/-- The subdivided claw `figC` is **not** underclosed under any ordering of its vertices. -/
theorem figC_not_isUnderclosed : ¬ figC.IsUnderclosed := by
  rintro ⟨lin, hlin⟩
  let trich := @lt_trichotomy (Fin 7) lin
  rcases trich 0 3 with h03 | h03 | h30
  · rcases trich 1 3 with h13 | h13 | h31
    · rcases trich 0 1 with h01 | h01 | h10
      · exact figC_no_case_two_lt3 lin hlin (u := 0) (v := 1) (w := 2) (bu := 4) (bv := 5) (bw := 6)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h01 h13
      · exact absurd h01 (by decide)
      · exact figC_no_case_two_lt3 lin hlin (u := 1) (v := 0) (w := 2) (bu := 5) (bv := 4) (bw := 6)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h10 h03
    · exact absurd h13 (by decide)
    · rcases trich 2 3 with h23 | h23 | h32
      · rcases trich 0 2 with h02 | h02 | h20
        · exact figC_no_case_two_lt3 lin hlin (u := 0) (v := 2) (w := 1)
            (bu := 4) (bv := 6) (bw := 5)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h02 h23
        · exact absurd h02 (by decide)
        · exact figC_no_case_two_lt3 lin hlin (u := 2) (v := 0) (w := 1)
            (bu := 6) (bv := 4) (bw := 5)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h20 h03
      · exact absurd h23 (by decide)
      · rcases trich 1 2 with h12 | h12 | h21
        · exact figC_no_two_gt3 lin hlin (u := 1) (v := 2) (b := 5)
            (by decide) (by decide) (by decide) (by decide) (by decide) h31 h12
        · exact absurd h12 (by decide)
        · exact figC_no_two_gt3 lin hlin (u := 2) (v := 1) (b := 6)
            (by decide) (by decide) (by decide) (by decide) (by decide) h32 h21
  · exact absurd h03 (by decide)
  · rcases trich 1 3 with h13 | h13 | h31
    · rcases trich 2 3 with h23 | h23 | h32
      · rcases trich 1 2 with h12 | h12 | h21
        · exact figC_no_case_two_lt3 lin hlin (u := 1) (v := 2) (w := 0)
            (bu := 5) (bv := 6) (bw := 4)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h12 h23
        · exact absurd h12 (by decide)
        · exact figC_no_case_two_lt3 lin hlin (u := 2) (v := 1) (w := 0)
            (bu := 6) (bv := 5) (bw := 4)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h21 h13
      · exact absurd h23 (by decide)
      · rcases trich 0 2 with h02 | h02 | h20
        · exact figC_no_two_gt3 lin hlin (u := 0) (v := 2) (b := 4)
            (by decide) (by decide) (by decide) (by decide) (by decide) h30 h02
        · exact absurd h02 (by decide)
        · exact figC_no_two_gt3 lin hlin (u := 2) (v := 0) (b := 6)
            (by decide) (by decide) (by decide) (by decide) (by decide) h32 h20
    · exact absurd h13 (by decide)
    · rcases trich 0 1 with h01 | h01 | h10
      · exact figC_no_two_gt3 lin hlin (u := 0) (v := 1) (b := 4)
          (by decide) (by decide) (by decide) (by decide) (by decide) h30 h01
      · exact absurd h01 (by decide)
      · exact figC_no_two_gt3 lin hlin (u := 1) (v := 0) (b := 5)
          (by decide) (by decide) (by decide) (by decide) (by decide) h31 h10

/-- **Infinite family of chordal non-underclosed uniform clutters** (Section 4, line 667):
iteratively coning `figC` via Proposition 4.4 produces for every `r : ℕ` a
`(r + 2)`-uniform clutter that is chordal and not underclosed. -/
theorem exists_chordal_not_isUnderclosed_uniform (r : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : Clutter W),
      (∀ e ∈ C.circuits, e.card = r + 2) ∧ C.IsChordal ∧ ¬ C.IsUnderclosed := by
  induction r with
  | zero =>
    refine ⟨Fin 7, inferInstance, inferInstance, figC, ?_, figC_isChordal, figC_not_isUnderclosed⟩
    intro e he
    simp only [figC, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | succ r ih =>
    obtain ⟨W, instFin, instDec, C, hunif, hchord, hnot⟩ := ih
    let _ : Fintype W := instFin
    let _ : DecidableEq W := instDec
    refine ⟨Option W, inferInstance, inferInstance, C.coneOption, ?_,
      (C.coneOption_isChordal_and_not_isUnderclosed hchord hnot).1,
      (C.coneOption_isChordal_and_not_isUnderclosed hchord hnot).2⟩
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Clutter.mem_coneOption_circuits.mp he'
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hunif e he]

end Examples

end Papers.arxiv_2606_28610

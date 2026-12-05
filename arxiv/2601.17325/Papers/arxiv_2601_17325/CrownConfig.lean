module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17325.Defs

/-!
# Crown Hypergraph Configuration `E_4^r` (`arXiv:2601.17325v4`)

This module formalizes the `r`-uniform crown configuration $E_4^r$ (`crownHypergraph`, depicted on
the right of Figure 1 in `arXiv:2601.17325v4`), consisting of three pairwise disjoint tooth
hyperedges together with a fourth base hyperedge meeting each tooth in one vertex (`3 ≤ r`), its
linearity and subhypergraph embedding characterization inside linear `r`-uniform host hypergraphs,
and a concrete crown embedding witness inside the affine plane $S(2, 3, 9)$ (`hesseHypergraph`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_17325.crownTooth`, `Papers.arxiv_2601_17325.crownBase`,
  `Papers.arxiv_2601_17325.crownHypergraph`
- `Papers.arxiv_2601_17325.mem_edges_crownHypergraph_iff`,
  `Papers.arxiv_2601_17325.card_edges_crownHypergraph`,
  `Papers.arxiv_2601_17325.isLinear_crownHypergraph`,
  `Papers.arxiv_2601_17325.exists_isEmbed_crownHypergraph_with_base_iff`,
  `Papers.arxiv_2601_17325.embeds_crownHypergraph_iff`,
  `Papers.arxiv_2601_17325.embeds_crownHypergraph_hesseHypergraph`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 1.2 (lines 145–167 and Figure 1 right, crown configuration $E_4^r$): `crownTooth`,
    `crownBase`, `crownHypergraph`, `isLinear_crownHypergraph`, `card_edges_crownHypergraph`,
    `exists_isEmbed_crownHypergraph_with_base_iff`, `embeds_crownHypergraph_iff`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-- The `j`-th tooth hyperedge of the `r`-uniform crown $E_4^r$. -/
def crownTooth (r : ℕ) (j : Fin 3) : Finset (Fin 3 × Fin r ⊕ Fin (r - 3)) :=
  univ.map ⟨fun i : Fin r ↦ Sum.inl (j, i), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2⟩

lemma crownTooth_def (r : ℕ) (j : Fin 3) :
    crownTooth r j =
      univ.map ⟨fun i : Fin r ↦ Sum.inl (j, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2⟩ := by
  rfl

@[simp]
lemma card_crownTooth (r : ℕ) (j : Fin 3) : #(crownTooth r j) = r := by
  rw [crownTooth_def, card_map, card_univ, Fintype.card_fin]

@[simp, grind =]
lemma mem_crownTooth_iff {r : ℕ} {j : Fin 3} {z : Fin 3 × Fin r ⊕ Fin (r - 3)} :
    z ∈ crownTooth r j ↔ ∃ i : Fin r, Sum.inl (j, i) = z := by
  rw [crownTooth_def, mem_map]
  simp only [mem_univ, true_and]
  rfl

/-- The tooth map `crownTooth r` is injective whenever `1 ≤ r`. -/
lemma crownTooth_injective (r : ℕ) (hr : 1 ≤ r) : Function.Injective (crownTooth r) := by
  intro j₁ j₂ hEq
  have hm : Sum.inl (j₁, ⟨0, hr⟩) ∈ crownTooth r j₂ := by
    rw [← hEq, mem_crownTooth_iff]
    exact ⟨⟨0, hr⟩, rfl⟩
  rcases mem_crownTooth_iff.mp hm with ⟨i, hi⟩
  exact (Prod.ext_iff.mp (Sum.inl.inj hi)).1.symm

/-- The base hyperedge of the `r`-uniform crown $E_4^r$ (`3 ≤ r`), intersecting each of the three
tooth hyperedges at `Sum.inl (j, 0)`. -/
def crownBase (r : ℕ) (hr : 3 ≤ r) : Finset (Fin 3 × Fin r ⊕ Fin (r - 3)) :=
  univ.map ⟨fun j : Fin 3 ↦ Sum.inl (j, ⟨0, by omega⟩),
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).1⟩ ∪
    univ.map ⟨Sum.inr, Sum.inr_injective⟩

lemma crownBase_def (r : ℕ) (hr : 3 ≤ r) :
    crownBase r hr =
      univ.map ⟨fun j : Fin 3 ↦ Sum.inl (j, ⟨0, by omega⟩),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).1⟩ ∪
        univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  rfl

@[simp]
lemma card_crownBase (r : ℕ) (hr : 3 ≤ r) : #(crownBase r hr) = r := by
  rw [crownBase_def, card_union_of_disjoint, card_map, card_map, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  · omega
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases mem_map.mp hz₁ with ⟨_, _, rfl⟩
    rcases mem_map.mp hz₂ with ⟨_, _, h⟩
    exact nomatch h

@[simp, grind =]
lemma mem_crownBase_iff {r : ℕ} {hr : 3 ≤ r} {z : Fin 3 × Fin r ⊕ Fin (r - 3)} :
    z ∈ crownBase r hr ↔
      (∃ j : Fin 3, Sum.inl (j, ⟨0, by omega⟩) = z) ∨ (∃ k : Fin (r - 3), Sum.inr k = z) := by
  rw [crownBase_def, mem_union, mem_map, mem_map]
  simp only [mem_univ, true_and]
  rfl

private lemma crownBase_ne_crownTooth (r : ℕ) (hr : 3 ≤ r) (j : Fin 3) :
    crownBase r hr ≠ crownTooth r j := by
  intro hEq
  let j' : Fin 3 := if j = 0 then 1 else 0
  have hne : j' ≠ j := by fin_cases j <;> decide
  have hm : Sum.inl (j', ⟨0, by omega⟩) ∈ crownTooth r j := by
    rw [← hEq, mem_crownBase_iff]
    exact Or.inl ⟨j', rfl⟩
  rcases mem_crownTooth_iff.mp hm with ⟨i, hi⟩
  exact hne (Prod.ext_iff.mp (Sum.inl.inj hi)).1.symm

/-- The `r`-uniform crown hypergraph $E_4^r$ (`3 ≤ r`), consisting of three pairwise disjoint
tooth hyperedges and a fourth base hyperedge meeting each tooth in one vertex. -/
def crownHypergraph (r : ℕ) (hr : 3 ≤ r) : UniformHypergraph r (Fin 3 × Fin r ⊕ Fin (r - 3)) where
  edges := insert (crownBase r hr) (univ.map ⟨crownTooth r, crownTooth_injective r (by omega)⟩)
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he'
    · exact card_crownBase r hr
    · rcases mem_map.mp he' with ⟨j, _, rfl⟩
      exact card_crownTooth r j

lemma crownHypergraph_def (r : ℕ) (hr : 3 ≤ r) :
    crownHypergraph r hr =
      ⟨insert (crownBase r hr) (univ.map ⟨crownTooth r, crownTooth_injective r (by omega)⟩),
        fun e he ↦ by
          rcases mem_insert.mp he with rfl | he'
          · exact card_crownBase r hr
          · rcases mem_map.mp he' with ⟨j, _, rfl⟩
            exact card_crownTooth r j⟩ := by
  rfl

@[simp, grind =]
theorem mem_edges_crownHypergraph_iff {r : ℕ} {hr : 3 ≤ r}
    {e : Finset (Fin 3 × Fin r ⊕ Fin (r - 3))} :
    e ∈ (crownHypergraph r hr).edges ↔ e = crownBase r hr ∨ ∃ j : Fin 3, e = crownTooth r j := by
  rw [crownHypergraph_def, mem_insert, mem_map]
  simp only [mem_univ, Function.Embedding.coeFn_mk, true_and, eq_comm]

@[simp]
theorem card_edges_crownHypergraph (r : ℕ) (hr : 3 ≤ r) :
    #(crownHypergraph r hr).edges = 4 := by
  rw [crownHypergraph_def, card_insert_of_notMem]
  · rw [card_map, card_univ, Fintype.card_fin]
  · intro hm
    rcases mem_map.mp hm with ⟨j, _, hj⟩
    exact crownBase_ne_crownTooth r hr j hj.symm

/-- `crownHypergraph r hr` (`3 ≤ r`) is linear. -/
theorem isLinear_crownHypergraph (r : ℕ) (hr : 3 ≤ r) : (crownHypergraph r hr).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
  rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
  rcases mem_edges_crownHypergraph_iff.mp he₁ with rfl | ⟨j₁, rfl⟩ <;>
    rcases mem_edges_crownHypergraph_iff.mp he₂ with rfl | ⟨j₂, rfl⟩
  · exact (hne rfl).elim
  · rcases mem_crownTooth_iff.mp hx₂ with ⟨i₁, rfl⟩
    rcases mem_crownTooth_iff.mp hy₂ with ⟨i₂, rfl⟩
    rcases mem_crownBase_iff.mp hx₁ with ⟨a₁, ha₁⟩ | ⟨k₁, hk₁⟩
    · rcases mem_crownBase_iff.mp hy₁ with ⟨a₂, ha₂⟩ | ⟨k₂, hk₂⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj ha₁)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj ha₂)
        rfl
      · exact nomatch hk₂
    · exact nomatch hk₁
  · rcases mem_crownTooth_iff.mp hx₁ with ⟨i₁, rfl⟩
    rcases mem_crownTooth_iff.mp hy₁ with ⟨i₂, rfl⟩
    rcases mem_crownBase_iff.mp hx₂ with ⟨a₁, ha₁⟩ | ⟨k₁, hk₁⟩
    · rcases mem_crownBase_iff.mp hy₂ with ⟨a₂, ha₂⟩ | ⟨k₂, hk₂⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj ha₁)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj ha₂)
        rfl
      · exact nomatch hk₂
    · exact nomatch hk₁
  · rcases mem_crownTooth_iff.mp hx₁ with ⟨i₁, rfl⟩
    rcases mem_crownTooth_iff.mp hx₂ with ⟨i₂, hi₂⟩
    have hj : j₁ = j₂ := (Prod.ext_iff.mp (Sum.inl.inj hi₂)).1.symm
    exact (hne (congrArg (crownTooth r) hj)).elim

/-- In a linear `r`-uniform hypergraph `H` (`3 ≤ r`), `crownHypergraph r hr` admits an embedding
into `H` mapping `crownBase r hr` onto `e` if and only if `e ∈ H.edges` intersects three pairwise
disjoint hyperedges `f₀, f₁, f₂ ∈ H.edges`. -/
theorem exists_isEmbed_crownHypergraph_with_base_iff {V : Type*} [DecidableEq V] {r : ℕ}
    (hr : 3 ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear) (e : Finset V) :
    (∃ φ : (Fin 3 × Fin r ⊕ Fin (r - 3)) → V,
        (crownHypergraph r hr).IsEmbed H φ ∧ (crownBase r hr).image φ = e) ↔
      e ∈ H.edges ∧ ∃ f₀ ∈ H.edges, ∃ f₁ ∈ H.edges, ∃ f₂ ∈ H.edges,
        Disjoint f₀ f₁ ∧ Disjoint f₀ f₂ ∧ Disjoint f₁ f₂ ∧
        (e ∩ f₀).Nonempty ∧ (e ∩ f₁).Nonempty ∧ (e ∩ f₂).Nonempty := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rcases isEmbed_iff.mp hφ with ⟨hφinj, hφhom⟩
    have hmem : ∀ g, g ∈ (crownHypergraph r hr).edges → g.image φ ∈ H.edges := isHom_iff.mp hφhom
    have hdisj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
        Disjoint ((crownTooth r j₁).image φ) ((crownTooth r j₂).image φ) := by
      intro j₁ j₂ hj
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases mem_image.mp hy₁ with ⟨z₁, hz₁, rfl⟩
      rcases mem_image.mp hy₂ with ⟨z₂, hz₂, hfz⟩
      obtain rfl := hφinj hfz
      rcases mem_crownTooth_iff.mp hz₁ with ⟨i₁, rfl⟩
      rcases mem_crownTooth_iff.mp hz₂ with ⟨i₂, hi₂⟩
      exact hj (Prod.ext_iff.mp (Sum.inl.inj hi₂)).1.symm
    have hmeet : ∀ j : Fin 3,
        (((crownBase r hr).image φ) ∩ ((crownTooth r j).image φ)).Nonempty := fun j ↦
      ⟨φ (Sum.inl (j, ⟨0, by omega⟩)), mem_inter.mpr
        ⟨mem_image_of_mem φ (mem_crownBase_iff.mpr (Or.inl ⟨j, rfl⟩)),
          mem_image_of_mem φ (mem_crownTooth_iff.mpr ⟨⟨0, by omega⟩, rfl⟩)⟩⟩
    exact ⟨hmem _ (mem_edges_crownHypergraph_iff.mpr (Or.inl rfl)),
      (crownTooth r 0).image φ, hmem _ (mem_edges_crownHypergraph_iff.mpr (Or.inr ⟨0, rfl⟩)),
      (crownTooth r 1).image φ, hmem _ (mem_edges_crownHypergraph_iff.mpr (Or.inr ⟨1, rfl⟩)),
      (crownTooth r 2).image φ, hmem _ (mem_edges_crownHypergraph_iff.mpr (Or.inr ⟨2, rfl⟩)),
      hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
      hmeet 0, hmeet 1, hmeet 2⟩
  · rintro ⟨he, f₀, hf₀, f₁, hf₁, f₂, hf₂, hd01, hd02, hd12,
      ⟨v₀, hv0⟩, ⟨v₁, hv1⟩, ⟨v₂, hv2⟩⟩
    rcases mem_inter.mp hv0 with ⟨hv0e, hv0f⟩
    rcases mem_inter.mp hv1 with ⟨hv1e, hv1f⟩
    rcases mem_inter.mp hv2 with ⟨hv2e, hv2f⟩
    have hv01 : v₀ ≠ v₁ := fun hEq ↦ Finset.disjoint_left.mp hd01 hv0f (hEq ▸ hv1f)
    have hv02 : v₀ ≠ v₂ := fun hEq ↦ Finset.disjoint_left.mp hd02 hv0f (hEq ▸ hv2f)
    have hv12 : v₁ ≠ v₂ := fun hEq ↦ Finset.disjoint_left.mp hd12 hv1f (hEq ▸ hv2f)
    have he_ne_f : ∀ j : Fin 3, e ≠ (match j with | 0 => f₀ | 1 => f₁ | 2 => f₂) := by
      intro j hEq
      fin_cases j
      · exact Finset.disjoint_left.mp hd01 (by simpa [hEq] using hv1e) hv1f
      · exact Finset.disjoint_left.mp hd01 hv0f (by simpa [hEq] using hv0e)
      · exact Finset.disjoint_left.mp hd02 hv0f (by simpa [hEq] using hv0e)
    have hinter_eq : ∀ (f : Finset V) (v : V), f ∈ H.edges → e ≠ f → v ∈ e → v ∈ f →
        e ∩ f = {v} := fun f v hf hne hve hvf ↦
      eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hve, hvf⟩, fun w hw ↦
        card_le_one.mp (hH.card_inter_le_one he hf hne) w hw v (mem_inter.mpr ⟨hve, hvf⟩)⟩
    have hi0 : e ∩ f₀ = {v₀} := hinter_eq f₀ v₀ hf₀ (he_ne_f 0) hv0e hv0f
    have hi1 : e ∩ f₁ = {v₁} := hinter_eq f₁ v₁ hf₁ (he_ne_f 1) hv1e hv1f
    have hi2 : e ∩ f₂ = {v₂} := hinter_eq f₂ v₂ hf₂ (he_ne_f 2) hv2e hv2f
    have hv1_rem : v₁ ∈ e.erase v₀ := mem_erase.mpr ⟨hv01.symm, hv1e⟩
    have hv2_rem : v₂ ∈ (e.erase v₀).erase v₁ :=
      mem_erase.mpr ⟨hv12.symm, mem_erase.mpr ⟨hv02.symm, hv2e⟩⟩
    have hc_base : Fintype.card (Fin (r - 3)) =
        Fintype.card ↥(((e.erase v₀).erase v₁).erase v₂) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hv2_rem,
        card_erase_of_mem hv1_rem, card_erase_of_mem hv0e, H.edge_card e he]
      omega
    have hc_f0 : Fintype.card (Fin (r - 1)) = Fintype.card ↥(f₀.erase v₀) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hv0f, H.edge_card f₀ hf₀]
    have hc_f1 : Fintype.card (Fin (r - 1)) = Fintype.card ↥(f₁.erase v₁) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hv1f, H.edge_card f₁ hf₁]
    have hc_f2 : Fintype.card (Fin (r - 1)) = Fintype.card ↥(f₂.erase v₂) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hv2f, H.edge_card f₂ hf₂]
    let ψe : Fin (r - 3) ≃ ↥(((e.erase v₀).erase v₁).erase v₂) := Fintype.equivOfCardEq hc_base
    let ψ₀ : Fin (r - 1) ≃ ↥(f₀.erase v₀) := Fintype.equivOfCardEq hc_f0
    let ψ₁ : Fin (r - 1) ≃ ↥(f₁.erase v₁) := Fintype.equivOfCardEq hc_f1
    let ψ₂ : Fin (r - 1) ≃ ↥(f₂.erase v₂) := Fintype.equivOfCardEq hc_f2
    let fTooth : Fin 3 → Fin r → V := fun j i ↦
      if hi : i.1 = 0 then (match j with | 0 => v₀ | 1 => v₁ | 2 => v₂)
      else
        let idx : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
        match j with
        | 0 => (ψ₀ idx).1
        | 1 => (ψ₁ idx).1
        | 2 => (ψ₂ idx).1
    let φ : Fin 3 × Fin r ⊕ Fin (r - 3) → V :=
      Sum.elim (fun p ↦ fTooth p.1 p.2) (fun k ↦ (ψe k).1)
    have hfTooth_mem : ∀ j i, fTooth j i ∈ (match j with | 0 => f₀ | 1 => f₁ | 2 => f₂) := by
      intro j i
      dsimp [fTooth]
      split_ifs with hi
      · fin_cases j <;> assumption
      · fin_cases j
        · exact (mem_erase.mp (ψ₀ _).2).2
        · exact (mem_erase.mp (ψ₁ _).2).2
        · exact (mem_erase.mp (ψ₂ _).2).2
    have hψe_not_f : ∀ k : Fin (r - 3), ∀ j : Fin 3,
        (ψe k).1 ∉ (match j with | 0 => f₀ | 1 => f₁ | 2 => f₂) := by
      intro k j hm
      have hmem_e : (ψe k).1 ∈ e :=
        (mem_erase.mp (mem_erase.mp (mem_erase.mp (ψe k).2).2).2).2
      fin_cases j
      · have hmem : (ψe k).1 ∈ e ∩ f₀ := mem_inter.mpr ⟨hmem_e, hm⟩
        rw [hi0, mem_singleton] at hmem
        exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (ψe k).2).2).2).1 hmem
      · have hmem : (ψe k).1 ∈ e ∩ f₁ := mem_inter.mpr ⟨hmem_e, hm⟩
        rw [hi1, mem_singleton] at hmem
        exact (mem_erase.mp (mem_erase.mp (ψe k).2).2).1 hmem
      · have hmem : (ψe k).1 ∈ e ∩ f₂ := mem_inter.mpr ⟨hmem_e, hm⟩
        rw [hi2, mem_singleton] at hmem
        exact (mem_erase.mp (ψe k).2).1 hmem
    have hfTooth_inj : ∀ j, Function.Injective (fTooth j) := by
      intro j i₁ i₂ hEq
      dsimp [fTooth] at hEq
      split_ifs at hEq with h1 h2
      · exact Fin.ext (by omega)
      · exfalso
        fin_cases j
        · exact (mem_erase.mp (ψ₀ _).2).1 hEq.symm
        · exact (mem_erase.mp (ψ₁ _).2).1 hEq.symm
        · exact (mem_erase.mp (ψ₂ _).2).1 hEq.symm
      · exfalso
        fin_cases j
        · exact (mem_erase.mp (ψ₀ _).2).1 hEq
        · exact (mem_erase.mp (ψ₁ _).2).1 hEq
        · exact (mem_erase.mp (ψ₂ _).2).1 hEq
      · fin_cases j
        · have hi := Fin.mk.inj (ψ₀.injective (Subtype.ext hEq))
          exact Fin.ext (by omega)
        · have hi := Fin.mk.inj (ψ₁.injective (Subtype.ext hEq))
          exact Fin.ext (by omega)
        · have hi := Fin.mk.inj (ψ₂.injective (Subtype.ext hEq))
          exact Fin.ext (by omega)
    have hdisj_f : ∀ {j₁ j₂ : Fin 3}, j₁ ≠ j₂ →
        Disjoint (match j₁ with | 0 => f₀ | 1 => f₁ | 2 => f₂)
          (match j₂ with | 0 => f₀ | 1 => f₁ | 2 => f₂) := by
      intro j₁ j₂ hj
      fin_cases j₁ <;> fin_cases j₂ <;> first
        | exact absurd rfl hj
        | exact hd01 | exact hd02 | exact hd12
        | exact hd01.symm | exact hd02.symm | exact hd12.symm
    have hφinj : Function.Injective φ := by
      rintro (⟨j₁, i₁⟩ | k₁) (⟨j₂, i₂⟩ | k₂) hEq
      · by_cases hj : j₁ = j₂
        · subst hj
          exact congrArg Sum.inl (Prod.ext rfl (hfTooth_inj j₁ hEq))
        · have hm2 := hfTooth_mem j₂ i₂
          change φ (Sum.inl (j₂, i₂)) ∈ _ at hm2
          rw [← hEq] at hm2
          exact False.elim (Finset.disjoint_left.mp (hdisj_f hj) (hfTooth_mem j₁ i₁) hm2)
      · have hm1 := hfTooth_mem j₁ i₁
        change φ (Sum.inl (j₁, i₁)) ∈ _ at hm1
        rw [hEq] at hm1
        exact False.elim (hψe_not_f k₂ j₁ hm1)
      · have hm2 := hfTooth_mem j₂ i₂
        change φ (Sum.inl (j₂, i₂)) ∈ _ at hm2
        rw [← hEq] at hm2
        exact False.elim (hψe_not_f k₁ j₂ hm2)
      · exact congrArg Sum.inr (ψe.injective (Subtype.ext hEq))
    have hImgBase : (crownBase r hr).image φ = e := by
      ext z; simp only [mem_image]; constructor
      · rintro ⟨w, hw, rfl⟩
        rcases mem_crownBase_iff.mp hw with ⟨j, rfl⟩ | ⟨k, rfl⟩
        · dsimp [φ, fTooth]
          fin_cases j <;> simp [hv0e, hv1e, hv2e]
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (ψe k).2).2).2).2
      · intro hz
        by_cases hz0 : z = v₀
        · subst hz0
          exact ⟨Sum.inl (0, ⟨0, by omega⟩), mem_crownBase_iff.mpr (Or.inl ⟨0, rfl⟩),
            by simp [φ, fTooth]⟩
        · by_cases hz1 : z = v₁
          · subst hz1
            exact ⟨Sum.inl (1, ⟨0, by omega⟩), mem_crownBase_iff.mpr (Or.inl ⟨1, rfl⟩),
              by simp [φ, fTooth]⟩
          · by_cases hz2 : z = v₂
            · subst hz2
              exact ⟨Sum.inl (2, ⟨0, by omega⟩), mem_crownBase_iff.mpr (Or.inl ⟨2, rfl⟩),
                by simp [φ, fTooth]⟩
            · obtain ⟨k, hk⟩ := ψe.surjective
                ⟨z, mem_erase.mpr ⟨hz2, mem_erase.mpr ⟨hz1, mem_erase.mpr ⟨hz0, hz⟩⟩⟩⟩
              exact ⟨Sum.inr k, mem_crownBase_iff.mpr (Or.inr ⟨k, rfl⟩),
                by simpa [φ] using congrArg Subtype.val hk⟩
    refine ⟨φ, isEmbed_iff.mpr ⟨hφinj, isHom_iff.mpr fun g hg ↦ ?_⟩, hImgBase⟩
    rcases mem_edges_crownHypergraph_iff.mp hg with rfl | ⟨j, rfl⟩
    · rwa [hImgBase]
    · suffices hImg : (crownTooth r j).image φ =
          (match j with | 0 => f₀ | 1 => f₁ | 2 => f₂) by
        rw [hImg]
        fin_cases j <;> assumption
      ext z; simp only [mem_image]; constructor
      · rintro ⟨w, hw, rfl⟩
        rcases mem_crownTooth_iff.mp hw with ⟨i, rfl⟩
        fin_cases j
        · exact hfTooth_mem 0 i
        · exact hfTooth_mem 1 i
        · exact hfTooth_mem 2 i
      · intro hz
        fin_cases j
        · by_cases hz0 : z = v₀
          · subst hz0
            exact ⟨Sum.inl (0, ⟨0, by omega⟩), mem_crownTooth_iff.mpr ⟨⟨0, by omega⟩, rfl⟩,
              by simp [φ, fTooth]⟩
          · obtain ⟨idx, hidx⟩ := ψ₀.surjective ⟨z, mem_erase.mpr ⟨hz0, hz⟩⟩
            refine ⟨Sum.inl (0, ⟨idx.1 + 1, by omega⟩),
              mem_crownTooth_iff.mpr ⟨⟨idx.1 + 1, by omega⟩, rfl⟩, ?_⟩
            simpa [φ, fTooth] using congrArg Subtype.val hidx
        · by_cases hz1 : z = v₁
          · subst hz1
            exact ⟨Sum.inl (1, ⟨0, by omega⟩), mem_crownTooth_iff.mpr ⟨⟨0, by omega⟩, rfl⟩,
              by simp [φ, fTooth]⟩
          · obtain ⟨idx, hidx⟩ := ψ₁.surjective ⟨z, mem_erase.mpr ⟨hz1, hz⟩⟩
            refine ⟨Sum.inl (1, ⟨idx.1 + 1, by omega⟩),
              mem_crownTooth_iff.mpr ⟨⟨idx.1 + 1, by omega⟩, rfl⟩, ?_⟩
            simpa [φ, fTooth] using congrArg Subtype.val hidx
        · by_cases hz2 : z = v₂
          · subst hz2
            exact ⟨Sum.inl (2, ⟨0, by omega⟩), mem_crownTooth_iff.mpr ⟨⟨0, by omega⟩, rfl⟩,
              by simp [φ, fTooth]⟩
          · obtain ⟨idx, hidx⟩ := ψ₂.surjective ⟨z, mem_erase.mpr ⟨hz2, hz⟩⟩
            refine ⟨Sum.inl (2, ⟨idx.1 + 1, by omega⟩),
              mem_crownTooth_iff.mpr ⟨⟨idx.1 + 1, by omega⟩, rfl⟩, ?_⟩
            simpa [φ, fTooth] using congrArg Subtype.val hidx

/-- In a linear `r`-uniform hypergraph `H` (`3 ≤ r`), `crownHypergraph r hr` embeds into `H` if
and only if `H` contains a base hyperedge `e` intersecting three pairwise disjoint hyperedges
`f₀, f₁, f₂`. -/
theorem embeds_crownHypergraph_iff {V : Type*} [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (crownHypergraph r hr).Embeds H ↔
      ∃ e ∈ H.edges, ∃ f₀ ∈ H.edges, ∃ f₁ ∈ H.edges, ∃ f₂ ∈ H.edges,
        Disjoint f₀ f₁ ∧ Disjoint f₀ f₂ ∧ Disjoint f₁ f₂ ∧
        (e ∩ f₀).Nonempty ∧ (e ∩ f₁).Nonempty ∧ (e ∩ f₂).Nonempty := by
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
    obtain ⟨he, hrest⟩ :=
      (exists_isEmbed_crownHypergraph_with_base_iff hr hH ((crownBase r hr).image φ)).mp
        ⟨φ, hφ, rfl⟩
    exact ⟨(crownBase r hr).image φ, he, hrest⟩
  · rintro ⟨e, he, hrest⟩
    obtain ⟨φ, hφ, _⟩ :=
      (exists_isEmbed_crownHypergraph_with_base_iff hr hH e).mpr ⟨he, hrest⟩
    exact embeds_iff.mpr ⟨φ, hφ⟩

/-- The `3`-uniform crown $E_4^3$ embeds into the affine plane $S(2, 3, 9)$ (`hesseHypergraph`),
witnessed by the transversal `{0, 3, 6}` across the three parallel rows `{0, 1, 2}`, `{3, 4, 5}`,
and `{6, 7, 8}`. -/
theorem embeds_crownHypergraph_hesseHypergraph :
    (crownHypergraph 3 (by decide)).Embeds hesseHypergraph := by
  have hlin : hesseHypergraph.IsLinear := by
    rw [hesseHypergraph_def]
    exact isLinear_ofBIBD hesseBlocks_isBIBD
  have hmem : ∀ a b c : Fin (3 ^ 2), [a, b, c] ∈ hesseRawLines →
      ({a, b, c} : Finset (Fin (3 ^ 2))) ∈ hesseHypergraph.edges := by
    intro a b c h
    rw [edges_hesseHypergraph]
    exact triple_mem_hesseBlocks h
  rw [embeds_crownHypergraph_iff (by decide) hlin]
  have hdisj : ∀ (s t : Finset (Fin 9)),
      (∀ x : Fin 9, ¬ (x ∈ s ∧ x ∈ t)) → Disjoint s t :=
    fun s t h ↦ Finset.disjoint_left.mpr fun x hxs hxt ↦ h x ⟨hxs, hxt⟩
  exact ⟨{0, 3, 6}, hmem 0 3 6 (by rw [hesseRawLines_def]; decide),
    {0, 1, 2}, hmem 0 1 2 (by rw [hesseRawLines_def]; decide),
    {3, 4, 5}, hmem 3 4 5 (by rw [hesseRawLines_def]; decide),
    {6, 7, 8}, hmem 6 7 8 (by rw [hesseRawLines_def]; decide),
    hdisj _ _ (by decide), hdisj _ _ (by decide), hdisj _ _ (by decide),
    ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩⟩

end Papers.arxiv_2601_17325

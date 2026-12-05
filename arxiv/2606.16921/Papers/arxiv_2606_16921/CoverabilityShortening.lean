module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.CoverabilityOrder

/-!
# Gallai–Edmonds Persistence and Subgraph-Preserving Odd Shortening

This module formalizes Gallai–Edmonds component persistence under edge additions and
subgraph-preserving odd-cycle shortening for Subsection 3.3 of Eli Berger and Ron Holzman,
*A sharp bound on the integrality gap in the $3$-set cover problem* (`arXiv:2606.16921v1`).

## Main declarations

- **Gallai–Edmonds persistence and subgraph odd shortening**:
  `Papers.arxiv_2606_16921.exists_maxMatch_avoiding_of_card_A_add_one`,
  `Papers.arxiv_2606_16921.gallaiEdmondsComp_subset_of_le`,
  `Papers.arxiv_2606_16921.exists_oddShortening_subgraph`.

## Source correspondence

Corresponds to Subsection 3.3 (equations (464) and (469)–(477)) of
`3_cover.tex` (`arXiv:2606.16921v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u

section GallaiEdmondsAndShortening

variable {V : Type*}

/-- When `|A| + 1 = |Comps|` in a Gallai–Edmonds decomposition, any chosen vertex `w ∈ K₀` of a
component `K₀` is missed by a matching of size `|V| - 1`. -/
lemma exists_maxMatch_avoiding_of_card_A_add_one [Fintype V] (G₁ : SimpleGraph V)
    {K₀ : Finset V} (hK₀ : K₀ ∈ G₁.gallaiEdmondsComps Finset.univ)
    (hcard_eq : (G₁.gallaiEdmondsA Finset.univ).card + 1 =
      (G₁.gallaiEdmondsComps Finset.univ).card)
    {w : V} (hwK₀ : w ∈ K₀) :
    ∃ m : V → Option V, G₁.IsMatchOn Finset.univ m ∧
      matchedOn Finset.univ m = Fintype.card V - 1 ∧ m w = none := by
  classical
  let A := G₁.gallaiEdmondsA Finset.univ
  let Comps := G₁.gallaiEdmondsComps Finset.univ
  obtain ⟨φ, v, hφinj, hφne, hv⟩ := gallaiEdmonds_exists_matching_A_avoiding hK₀
  let OtherComps := Comps.erase K₀
  have hOther_card : OtherComps.card = A.card := by
    dsimp only [OtherComps, Comps, A]
    rw [Finset.card_erase_of_mem hK₀]
    omega
  let ψ : {a // a ∈ A} → {L // L ∈ OtherComps} := fun a ↦
    ⟨(φ a).1, Finset.mem_erase.mpr ⟨hφne a, (φ a).2⟩⟩
  have hψinj : Function.Injective ψ := fun a₁ a₂ h ↦ by
    have hval : (φ a₁).1 = (φ a₂).1 := congrArg (Subtype.val : {L // L ∈ OtherComps} → Finset V) h
    exact hφinj (Subtype.ext hval)
  have hψbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψinj, by simp [hOther_card]⟩
  let uK : {L // L ∈ Comps} → V := fun L ↦
    if hL : L.1 = K₀ then w
    else v (hψbij.2 ⟨L.1, Finset.mem_erase.mpr ⟨hL, L.2⟩⟩).choose
  have huK : ∀ L : {L // L ∈ Comps}, uK L ∈ L.1 := by
    intro L
    dsimp only [uK]
    split_ifs with hL
    · rw [hL]; exact hwK₀
    · let a := (hψbij.2 ⟨L.1, Finset.mem_erase.mpr ⟨hL, L.2⟩⟩).choose
      have ha_eq : ψ a = ⟨L.1, Finset.mem_erase.mpr ⟨hL, L.2⟩⟩ :=
        (hψbij.2 ⟨L.1, Finset.mem_erase.mpr ⟨hL, L.2⟩⟩).choose_spec
      have hval : (φ a).1 = L.1 :=
        congrArg (Subtype.val : {M // M ∈ OtherComps} → Finset V) ha_eq
      have hφa : φ a = L := Subtype.ext hval
      have hva := (hv a).1
      rwa [hφa] at hva
  have huK_match : ∀ a : {a // a ∈ A}, uK (φ a) = v a := by
    intro a
    dsimp only [uK]
    rw [dite_eq_right (hφne a)]
    have ha_eq : (hψbij.2 ⟨(φ a).1, Finset.mem_erase.mpr ⟨hφne a, (φ a).2⟩⟩).choose = a :=
      hψbij.1 ((hψbij.2 ⟨(φ a).1, Finset.mem_erase.mpr ⟨hφne a, (φ a).2⟩⟩).choose_spec)
    exact congrArg v ha_eq
  have hmK_ex : ∀ L : {L // L ∈ Comps},
      ∃ mL : V → Option V, G₁.IsMatchOn (L.1.erase (uK L)) mL ∧
        matchedOn (L.1.erase (uK L)) mL = (L.1.erase (uK L)).card := by
    intro L
    have hfcL := gallaiEdmonds_comp_isFactorCritical L.2
    obtain ⟨M_L, hM_L⟩ := hfcL ⟨uK L, huK L⟩
    have hpm_erase : ∃ M : (G₁.induce ((L.1.erase (uK L) : Finset V) : Set V)).Subgraph,
        M.IsPerfectMatching :=
      exists_pm_of_bij
        (fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h ↦ x.2 (Subtype.ext h), Finset.mem_coe.mp x.1.2⟩)⟩)
        (fun y ↦ ⟨⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2⟩,
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1 (congrArg Subtype.val h)⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) ⟨M_L, hM_L⟩
    exact (exists_isPerfectMatching_iff_exists_isMatchOn G₁ (L.1.erase (uK L))).mp hpm_erase
  obtain ⟨mC, hmC⟩ := (exists_isPerfectMatching_iff_exists_isMatchOn G₁
    (gallaiEdmondsC G₁ Finset.univ)).mp (gallaiEdmonds_C_has_perfectMatching G₁ Finset.univ)
  obtain ⟨m, hm_match, hmax, _, hm_none⟩ := gallaiEdmonds_isMaxMatch_of_decomp φ v hφinj hv
    uK huK huK_match (fun L ↦ (hmK_ex L).choose) (fun L ↦ (hmK_ex L).choose_spec) mC hmC
  have hmw : m w = none := by
    have h0 := hm_none ⟨K₀, hK₀⟩ (fun a h ↦ hφne a (congrArg Subtype.val h))
    have huK0 : uK ⟨K₀, hK₀⟩ = w := by dsimp [uK]; rw [dite_eq_left rfl]
    rwa [huK0] at h0
  obtain ⟨_, _, _, _, _, _, _, hunm⟩ := gallaiEdmonds_maxMatch_characterization hm_match hmax
  have hadd := matchedOn_add_unmatchedOn (Finset.univ : Finset V) m
  rw [Finset.card_univ] at hadd
  exact ⟨m, hm_match, by omega, hmw⟩

/-- Persistence of Gallai–Edmonds components under edge additions when `|A| + 1 = |Comps|` in a
graph of odd vertex cardinality. -/
lemma gallaiEdmondsComp_subset_of_le [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hodd : Odd (Fintype.card V))
    {K₀ : Finset V} (hK₀ : K₀ ∈ G₁.gallaiEdmondsComps Finset.univ)
    (hcard_eq : (G₁.gallaiEdmondsA Finset.univ).card + 1 =
      (G₁.gallaiEdmondsComps Finset.univ).card) :
    ∃ K ∈ G₂.gallaiEdmondsComps Finset.univ, K₀ ⊆ K := by
  classical
  have hsubD : K₀ ⊆ G₂.gallaiEdmondsD Finset.univ := by
    intro w hw
    obtain ⟨m, hm₁, hm_card, hmw⟩ := exists_maxMatch_avoiding_of_card_A_add_one G₁ hK₀ hcard_eq hw
    have hm₂ : G₂.IsMatchOn Finset.univ m :=
      ⟨fun a b hab ↦ ⟨(hm₁.1 a b hab).1, (hm₁.1 a b hab).2.1, hle (hm₁.1 a b hab).2.2⟩, hm₁.2⟩
    have heven := G₂.even_maxMatchedOn Finset.univ
    have hle_univ := G₂.maxMatchedOn_le_card Finset.univ
    rw [Finset.card_univ] at hle_univ
    have hle_odd : G₂.maxMatchedOn Finset.univ ≤ Fintype.card V - 1 := by
      obtain ⟨r, hr⟩ := hodd
      obtain ⟨s, hs⟩ := heven
      omega
    have hge := _root_.SimpleGraph.matchedOn_le_maxMatchedOn hm₂
    exact _root_.SimpleGraph.mem_gallaiEdmondsD.mpr
      ⟨Finset.mem_univ w, m, hm₂, by omega, hmw⟩
  obtain ⟨hC1_basic, _, _, _⟩ := G₁.gallaiEdmondsComps_props Finset.univ
  obtain ⟨hC2_basic, hC2_closed, _, hC2_un⟩ := G₂.gallaiEdmondsComps_props Finset.univ
  obtain ⟨⟨w₀, hw₀⟩, _, hconn₁⟩ := hC1_basic K₀ hK₀
  have hw₀D : w₀ ∈ G₂.gallaiEdmondsD Finset.univ := hsubD hw₀
  obtain ⟨K, hK, hw₀K⟩ := Finset.mem_biUnion.mp (hC2_un.symm ▸ hw₀D)
  refine ⟨K, hK, fun w hw ↦ ?_⟩
  obtain ⟨p⟩ := hconn₁ ⟨w₀, hw₀⟩ ⟨w, hw⟩
  have hwalk : ∀ {a b : (K₀ : Set V)} (q : (G₁.induce (K₀ : Set V)).Walk a b),
      a.1 ∈ K → b.1 ∈ K := by
    intro a b q haK
    induction q with
    | nil => exact haK
    | @cons a b c hab q ih =>
      exact ih (hC2_closed K hK a.1 haK b.1 (hsubD b.2) (hle hab))
  exact hwalk p hw₀K

/-- Odd shortening of an odd cycle `c₀` in `G₀ ≤ G` that produces an induced odd cycle `c` in `G`
while matching `Set.range c₀ \ Set.range c` inside the subgraph `G₀`. -/
lemma exists_oddShortening_subgraph {G₀ G : SimpleGraph V} (hle : G₀ ≤ G)
    {m₀ : ℕ} {c₀ : Fin (2 * m₀ + 3) → V} (hc₀ : IsOddCycle G₀ m₀ c₀) :
    ∃ (m : ℕ) (c : Fin (2 * m + 3) → V),
      IsInducedOddCycle G m c ∧ Set.range c ⊆ Set.range c₀ ∧
      IsOddShortening G c₀ c ∧
      ∃ M : (G₀.induce (Set.range c₀ \ Set.range c)).Subgraph, M.IsPerfectMatching := by
  obtain ⟨m, c, _, hshort, hind⟩ := IsOddShortening.exists_induced_of_le hle hc₀
  exact ⟨m, c, hind, hshort.range_subset, hshort, hshort.exists_perfectMatching_sdiff hc₀⟩

end GallaiEdmondsAndShortening

end Papers.arxiv_2606_16921

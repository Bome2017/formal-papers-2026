module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Pax Mallee, "Propagation
   processes on (hyper)graphs: where zero forcing and burning meet", arXiv:2602.13149 (v1),
   https://arxiv.org/abs/2602.13149v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcingComponents
public import PaperLib.Combinatorics.Hypergraph.Burning
public import Papers.arxiv_2602_13149.Preliminaries

/-!
# Bonato et al. Incidence Zero Forcing Bound and Initial Example (`arXiv:2602.13149`, Section 3)

Formalizes the first part of Section 3 of Aida Abiad and Pax Mallee,
*Propagation processes on (hyper)graphs: where zero forcing and burning meet*
(`main.tex`, `arXiv:2602.13149v1`):

1. **Bonato et al. characterization and inequality**:
   `isLazyBurningSet_iff_isZeroForcingSet_leviGraph` and
   `zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size`.
2. **Example 3.2 and Figure 4**:
   the zero forcing set `{v₁, v₂}` on `figOneHypergraph.leviGraph`
   (`isZeroForcingSet_figOneHypergraph_leviGraph_pair`), the exact zero forcing number
   `zeroForcingNumber_figOneHypergraph_leviGraph` (`Z(IG(H)) = 2`), and the improved zero
   forcing set `{v₂} ∪ E(H) \ {h₂}` (`isZeroForcingSet_figOneHypergraph_leviGraph_improved`)
   showing `Z(IG(H)) ≤ b_L(H) + |E(H)| - 1`.

## Main declarations

- `isLazyBurningSet_iff_isZeroForcingSet_leviGraph`,
  `zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size`
- `isZeroForcingSet_of_subset_zeroForcingStep_iterate`
- `isZeroForcingSet_figOneHypergraph_leviGraph_pair`,
  `zeroForcingNumber_figOneHypergraph_leviGraph`,
  `isZeroForcingSet_figOneHypergraph_leviGraph_improved`

## Source correspondence

`main.tex` (`arXiv:2602.13149v1`), Section 3
(`\label{sec:burning}`, lines 816–964).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13149

open Hypergraph

/-! ### Bonato et al. Incidence Bound and Example Construction -/

section LeviBoundAndExample

/-- A vertex subset `B ⊆ V(H)` is a lazy burning set of `H` if and only if its incidence lift
`H.leviLift B = B ∪ E(H)` is a zero forcing set of the incidence graph `H.leviGraph`. -/
theorem isLazyBurningSet_iff_isZeroForcingSet_leviGraph {V : Type*} {H : Hypergraph V}
    {B : Set V} (hB : B ⊆ V(H)) :
    H.IsLazyBurningSet B ↔ H.leviGraph.IsZeroForcingSet (H.leviLift B) :=
  Hypergraph.isLazyBurningSet_iff_isZeroForcingSet_leviGraph hB

/-- For every hypergraph `H` on a finite vertex set `V(H)`, the zero forcing number of its
incidence graph satisfies `Z(IG(H)) ≤ b_L(H) + |E(H)|`. -/
theorem zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) :
    H.leviGraph.zeroForcingNumber ≤ H.lazyBurningNumber + H.size :=
  Hypergraph.zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size hV

/-- If a zero forcing set `B` is contained in `m` synchronous zero forcing steps starting from
`B'`, then `B'` is itself a zero forcing set. -/
lemma isZeroForcingSet_of_subset_zeroForcingStep_iterate {V : Type*} {G : SimpleGraph V}
    {B B' : Set V} (hB : G.IsZeroForcingSet B) (m : ℕ)
    (hsub : B ⊆ (G.zeroForcingStep)^[m] B') : G.IsZeroForcingSet B' := by
  have hiter : ∀ n, (G.zeroForcingStep)^[n] B ⊆ (G.zeroForcingStep)^[n + m] B' := by
    intro n
    induction n with
    | zero => simpa using hsub
    | succ n ih =>
      rw [show n + 1 + m = (n + m) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact SimpleGraph.zeroForcingStep_mono ih
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure B w).mp (hB ▸ Set.mem_univ w)
  exact (G.mem_zeroForcingClosure B' w).mpr ⟨n + m, hiter n hn⟩

private def figOneE1 : E(figOneHypergraph) := ⟨{0, 1, 2}, figOneHypergraph_edgeSet ▸ Or.inl rfl⟩
private def figOneE2 : E(figOneHypergraph) :=
  ⟨{1, 3}, figOneHypergraph_edgeSet ▸ Or.inr (Or.inl rfl)⟩
private def figOneE3 : E(figOneHypergraph) :=
  ⟨{2, 3}, figOneHypergraph_edgeSet ▸ Or.inr (Or.inr rfl)⟩

private lemma figOneE_cases (e : E(figOneHypergraph)) :
    e = figOneE1 ∨ e = figOneE2 ∨ e = figOneE3 := by
  rcases e with ⟨s, hs⟩
  rw [figOneHypergraph_edgeSet] at hs
  rcases hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma figOneE1_ne_E2 : figOneE1 ≠ figOneE2 := by
  intro h
  have h0 : (0 : Fin 4) ∈ figOneE2.1 := by rw [← h]; simp [figOneE1]
  simp [figOneE2] at h0

private lemma figOneE1_ne_E3 : figOneE1 ≠ figOneE3 := by
  intro h
  have h0 : (0 : Fin 4) ∈ figOneE3.1 := by rw [← h]; simp [figOneE1]
  simp [figOneE3] at h0

private lemma figOneE2_ne_E3 : figOneE2 ≠ figOneE3 := by
  intro h
  have h1 : (1 : Fin 4) ∈ figOneE3.1 := by rw [← h]; simp [figOneE2]
  simp [figOneE3] at h1

private lemma figOne_leviAdj_inl_inr (v : V(figOneHypergraph)) (e : E(figOneHypergraph)) :
    figOneHypergraph.leviGraph.Adj (Sum.inl v) (Sum.inr e) ↔ v.1 ∈ e.1 :=
  figOneHypergraph.leviGraph_adj_inl_inr

/-- In `figOneHypergraph.leviGraph`, `{0, 1}` (`{v₁, v₂}`) is a zero forcing set via the chain
`v₁ → h₁`, `h₁ → v₃`, `v₂ → h₂`, `v₃ → h₃`, `h₂ → v₄`. -/
theorem isZeroForcingSet_figOneHypergraph_leviGraph_pair :
    figOneHypergraph.leviGraph.IsZeroForcingSet
      ({Sum.inl ⟨0, Set.mem_univ 0⟩, Sum.inl ⟨1, Set.mem_univ 1⟩} :
        Set (V(figOneHypergraph) ⊕ E(figOneHypergraph))) := by
  let S₀ : Set (V(figOneHypergraph) ⊕ E(figOneHypergraph)) :=
    {Sum.inl ⟨0, Set.mem_univ 0⟩, Sum.inl ⟨1, Set.mem_univ 1⟩}
  let v0 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inl ⟨0, Set.mem_univ 0⟩
  let v1 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inl ⟨1, Set.mem_univ 1⟩
  let v2 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inl ⟨2, Set.mem_univ 2⟩
  let v3 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inl ⟨3, Set.mem_univ 3⟩
  let h1 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inr figOneE1
  let h2 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inr figOneE2
  let h3 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inr figOneE3
  have hv0_0 : v0 ∈ S₀ := Or.inl rfl
  have hv1_0 : v1 ∈ S₀ := Or.inr rfl
  have hh1_1 : h1 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[1] S₀ := by
    rw [Function.iterate_one, SimpleGraph.mem_zeroForcingStep]
    refine Or.inr ⟨v0, hv0_0, (by simp [h1, S₀]),
      (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE1]), fun w hw _ ↦ ?_⟩
    rcases w with w' | e
    · exact absurd hw figOneHypergraph.not_leviGraph_adj_inl_inl
    · rcases figOneE_cases e with rfl | rfl | rfl
      · rfl
      · exfalso; exact absurd ((figOne_leviAdj_inl_inr _ _).mp hw) (by simp [figOneE2])
      · exfalso; exact absurd ((figOne_leviAdj_inl_inr _ _).mp hw) (by simp [figOneE3])
  have hv0_1 : v0 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[1] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv0_0
  have hv1_1 : v1 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[1] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv1_0
  have hv2_2 : v2 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀ := by
    rw [Function.iterate_succ_apply', SimpleGraph.mem_zeroForcingStep]
    by_cases hv2_1 : v2 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[1] S₀
    · exact Or.inl hv2_1
    · refine Or.inr ⟨h1, hh1_1, hv2_1,
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE1]), fun w hw hw1 ↦ ?_⟩
      rcases w with w' | e
      · have hwmem : w'.1 ∈ ({0, 1, 2} : Set (Fin 4)) :=
          figOneHypergraph.leviGraph_adj_inr_inl.mp hw
        rcases hwmem with hw0 | hw1' | hw2
        · exfalso; exact hw1 (by rw [show Sum.inl w' = v0 from
            congrArg Sum.inl (Subtype.ext hw0)]; exact hv0_1)
        · exfalso; exact hw1 (by rw [show Sum.inl w' = v1 from
            congrArg Sum.inl (Subtype.ext hw1')]; exact hv1_1)
        · exact congrArg Sum.inl (Subtype.ext hw2)
      · exact absurd hw figOneHypergraph.not_leviGraph_adj_inr_inr
  have hh2_2 : h2 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀ := by
    rw [Function.iterate_succ_apply', SimpleGraph.mem_zeroForcingStep]
    by_cases hh2_1 : h2 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[1] S₀
    · exact Or.inl hh2_1
    · refine Or.inr ⟨v1, hv1_1, hh2_1,
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE2]), fun w hw hw1 ↦ ?_⟩
      rcases w with w' | e
      · exact absurd hw figOneHypergraph.not_leviGraph_adj_inl_inl
      · rcases figOneE_cases e with rfl | rfl | rfl
        · exfalso; exact hw1 hh1_1
        · rfl
        · exfalso; exact absurd ((figOne_leviAdj_inl_inr _ _).mp hw) (by simp [figOneE3])
  have hh1_2 : h1 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hh1_1
  have hv0_2 : v0 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv0_1
  have hv1_2 : v1 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv1_1
  have hh3_3 : h3 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ := by
    rw [Function.iterate_succ_apply', SimpleGraph.mem_zeroForcingStep]
    by_cases hh3_2 : h3 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀
    · exact Or.inl hh3_2
    · refine Or.inr ⟨v2, hv2_2, hh3_2,
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE3]), fun w hw hw2 ↦ ?_⟩
      rcases w with w' | e
      · exact absurd hw figOneHypergraph.not_leviGraph_adj_inl_inl
      · rcases figOneE_cases e with rfl | rfl | rfl
        · exfalso; exact hw2 hh1_2
        · exfalso; exact absurd ((figOne_leviAdj_inl_inr _ _).mp hw) (by simp [figOneE2])
        · rfl
  have hv3_3 : v3 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ := by
    rw [Function.iterate_succ_apply', SimpleGraph.mem_zeroForcingStep]
    by_cases hv3_2 : v3 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[2] S₀
    · exact Or.inl hv3_2
    · refine Or.inr ⟨h2, hh2_2, hv3_2,
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE2]), fun w hw hw2 ↦ ?_⟩
      rcases w with w' | e
      · have hwmem : w'.1 ∈ ({1, 3} : Set (Fin 4)) :=
          figOneHypergraph.leviGraph_adj_inr_inl.mp hw
        rcases hwmem with hw1' | hw3'
        · exfalso; exact hw2 (by rw [show Sum.inl w' = v1 from
            congrArg Sum.inl (Subtype.ext hw1')]; exact hv1_2)
        · exact congrArg Sum.inl (Subtype.ext hw3')
      · exact absurd hw figOneHypergraph.not_leviGraph_adj_inr_inr
  have hh1_3 : h1 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hh1_2
  have hh2_3 : h2 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hh2_2
  have hv0_3 : v0 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv0_2
  have hv1_3 : v1 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv1_2
  have hv2_3 : v2 ∈ (figOneHypergraph.leviGraph.zeroForcingStep)^[3] S₀ :=
    figOneHypergraph.leviGraph.subset_zeroForcingStep _ hv2_2
  refine Set.eq_univ_iff_forall.mpr fun x ↦
    (figOneHypergraph.leviGraph.mem_zeroForcingClosure S₀ x).mpr ⟨3, ?_⟩
  rcases x with v | e
  · rcases v with ⟨k, hk⟩
    fin_cases k
    · exact hv0_3
    · exact hv1_3
    · exact hv2_3
    · exact hv3_3
  · rcases figOneE_cases e with rfl | rfl | rfl
    · exact hh1_3
    · exact hh2_3
    · exact hh3_3

private lemma figOne_two_adj (x : V(figOneHypergraph) ⊕ E(figOneHypergraph))
    (hx : x ≠ Sum.inl ⟨0, Set.mem_univ 0⟩) :
    ∃ a b : V(figOneHypergraph) ⊕ E(figOneHypergraph),
      a ≠ b ∧ figOneHypergraph.leviGraph.Adj x a ∧ figOneHypergraph.leviGraph.Adj x b := by
  rcases x with v | e
  · rcases v with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hx
    · exact ⟨Sum.inr figOneE1, Sum.inr figOneE2, fun h ↦ figOneE1_ne_E2 (Sum.inr.inj h),
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE1]),
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE2])⟩
    · exact ⟨Sum.inr figOneE1, Sum.inr figOneE3, fun h ↦ figOneE1_ne_E3 (Sum.inr.inj h),
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE1]),
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE3])⟩
    · exact ⟨Sum.inr figOneE2, Sum.inr figOneE3, fun h ↦ figOneE2_ne_E3 (Sum.inr.inj h),
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE2]),
        (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE3])⟩
  · rcases figOneE_cases e with rfl | rfl | rfl
    · exact ⟨Sum.inl ⟨0, Set.mem_univ 0⟩, Sum.inl ⟨1, Set.mem_univ 1⟩,
        (by intro h; exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)),
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE1]),
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE1])⟩
    · exact ⟨Sum.inl ⟨1, Set.mem_univ 1⟩, Sum.inl ⟨3, Set.mem_univ 3⟩,
        (by intro h; exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)),
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE2]),
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE2])⟩
    · exact ⟨Sum.inl ⟨2, Set.mem_univ 2⟩, Sum.inl ⟨3, Set.mem_univ 3⟩,
        (by intro h; exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)),
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE3]),
        figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE3])⟩

private lemma not_isZeroForcingSet_figOneHypergraph_leviGraph_le_one
    (B : Set (V(figOneHypergraph) ⊕ E(figOneHypergraph))) (hB : B.ncard ≤ 1) :
    ¬ figOneHypergraph.leviGraph.IsZeroForcingSet B := by
  intro hzf
  have hsub : ∃ x, B ⊆ ({x} : Set (V(figOneHypergraph) ⊕ E(figOneHypergraph))) := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨Sum.inl ⟨1, Set.mem_univ 1⟩, Set.empty_subset _⟩
    · exact ⟨x, fun y hy ↦
        ((Set.ncard_le_one_iff (Set.toFinite B)).mp hB hy hx).symm ▸ Set.mem_singleton x⟩
  obtain ⟨x, hxB⟩ := hsub
  have hzf_x := hzf.mono hxB
  by_cases hx0 : x = Sum.inl ⟨0, Set.mem_univ 0⟩
  · subst hx0
    let S₁ : Set (V(figOneHypergraph) ⊕ E(figOneHypergraph)) :=
      {Sum.inl ⟨0, Set.mem_univ 0⟩, Sum.inr figOneE1}
    have hclosed : figOneHypergraph.leviGraph.zeroForcingStep S₁ ⊆ S₁ := by
      intro w hw
      rw [SimpleGraph.mem_zeroForcingStep] at hw
      rcases hw with hwS | ⟨u, huS, hwS, hadj, huniq⟩
      · exact hwS
      · rcases huS with rfl | rfl
        · rcases w with w' | e
          · exact absurd hadj figOneHypergraph.not_leviGraph_adj_inl_inl
          · exfalso
            rcases figOneE_cases e with rfl | rfl | rfl
            · exact hwS (Or.inr rfl)
            · exact absurd ((figOne_leviAdj_inl_inr _ _).mp hadj) (by simp [figOneE2])
            · exact absurd ((figOne_leviAdj_inl_inr _ _).mp hadj) (by simp [figOneE3])
        · exfalso
          have h1S : Sum.inl ⟨1, Set.mem_univ 1⟩ ∉ S₁ := by
            rintro (h | h)
            · exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)
            · cases h
          have h2S : Sum.inl ⟨2, Set.mem_univ 2⟩ ∉ S₁ := by
            rintro (h | h)
            · exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)
            · cases h
          have hw1 := huniq _ (figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE1])) h1S
          have hw2 := huniq _ (figOneHypergraph.leviGraph_adj_inr_inl.mpr (by simp [figOneE1])) h2S
          exact absurd (congrArg Subtype.val (Sum.inl.inj (hw1.trans hw2.symm))) (by decide)
    have hiter : ∀ n, (figOneHypergraph.leviGraph.zeroForcingStep)^[n]
        {Sum.inl ⟨0, Set.mem_univ 0⟩} ⊆ S₁ := by
      intro n
      induction n with
      | zero => exact Set.singleton_subset_iff.mpr (Or.inl rfl)
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (SimpleGraph.zeroForcingStep_mono ih).trans hclosed
    have hv3 := (figOneHypergraph.leviGraph.mem_zeroForcingClosure
      {Sum.inl ⟨0, Set.mem_univ 0⟩} (Sum.inl ⟨3, Set.mem_univ 3⟩)).mp (hzf_x ▸ Set.mem_univ _)
    obtain ⟨n, hn⟩ := hv3
    rcases hiter n hn with h | h
    · exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)
    · cases h
  · obtain ⟨a, b, hab, hxa, hxb⟩ := figOne_two_adj x hx0
    have hax : a ≠ x := (figOneHypergraph.leviGraph.ne_of_adj hxa).symm
    have hbx : b ≠ x := (figOneHypergraph.leviGraph.ne_of_adj hxb).symm
    have hfix : figOneHypergraph.leviGraph.zeroForcingStep {x} ⊆ {x} := by
      intro w hw
      rw [SimpleGraph.mem_zeroForcingStep] at hw
      rcases hw with hw | ⟨u, rfl, _, _, huniq⟩
      · exact hw
      · exact absurd ((huniq a hxa hax).trans (huniq b hxb hbx).symm) hab
    have hiter : ∀ n, (figOneHypergraph.leviGraph.zeroForcingStep)^[n] {x} ⊆ {x} := by
      intro n
      induction n with
      | zero => exact Set.Subset.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (SimpleGraph.zeroForcingStep_mono ih).trans hfix
    obtain ⟨n, hn⟩ := (figOneHypergraph.leviGraph.mem_zeroForcingClosure {x}
      (Sum.inl ⟨0, Set.mem_univ 0⟩)).mp (hzf_x ▸ Set.mem_univ _)
    exact hx0 (Set.mem_singleton_iff.mp (hiter n hn)).symm

/-- The zero forcing number of `figOneHypergraph.leviGraph` is `2`. -/
theorem zeroForcingNumber_figOneHypergraph_leviGraph :
    figOneHypergraph.leviGraph.zeroForcingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := figOneHypergraph.leviGraph.zeroForcingNumber_le_of_isZeroForcingSet
      isZeroForcingSet_figOneHypergraph_leviGraph_pair
    have hcard : ({Sum.inl ⟨0, Set.mem_univ 0⟩, Sum.inl ⟨1, Set.mem_univ 1⟩} :
        Set (V(figOneHypergraph) ⊕ E(figOneHypergraph))).ncard ≤ 2 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      rw [Set.ncard_singleton]
    exact hle.trans hcard
  · rw [SimpleGraph.le_zeroForcingNumber_iff]
    intro B hB
    by_contra! hlt
    exact not_isZeroForcingSet_figOneHypergraph_leviGraph_le_one B (by omega) hB

/-- Removing `h₂ = {1, 3}` from `figOneHypergraph.leviLift {1}` yields a zero forcing set `B'` of
`figOneHypergraph.leviGraph` of cardinality `b_L(figOneHypergraph) + |E(figOneHypergraph)| - 1`. -/
theorem isZeroForcingSet_figOneHypergraph_leviGraph_improved :
    let B' : Set (V(figOneHypergraph) ⊕ E(figOneHypergraph)) :=
      figOneHypergraph.leviLift {1} \ {Sum.inr ⟨{1, 3}, Or.inr (Or.inl rfl)⟩}
    figOneHypergraph.leviGraph.IsZeroForcingSet B' ∧
      B'.ncard = figOneHypergraph.lazyBurningNumber + figOneHypergraph.size - 1 := by
  intro B'
  let v1 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inl ⟨1, Set.mem_univ 1⟩
  let h2 : V(figOneHypergraph) ⊕ E(figOneHypergraph) := Sum.inr figOneE2
  have hh2_eq : Sum.inr (⟨{1, 3}, Or.inr (Or.inl rfl)⟩ : E(figOneHypergraph)) = h2 := rfl
  have hv1B' : v1 ∈ B' := ⟨mem_leviLift_inl.mpr rfl, (by simp [v1])⟩
  have hzf : figOneHypergraph.leviGraph.ZeroForces B' v1 h2 := by
    refine ⟨hv1B', fun h ↦ h.2 rfl, (figOne_leviAdj_inl_inr _ _).mpr (by simp [figOneE2]),
      fun w hw hwB' ↦ ?_⟩
    rcases w with w' | e
    · exact absurd hw figOneHypergraph.not_leviGraph_adj_inl_inl
    · by_contra hne
      exact hwB' ⟨mem_leviLift_inr, fun heq ↦ hne heq⟩
  have hsub : figOneHypergraph.leviLift {1} ⊆ figOneHypergraph.leviGraph.zeroForcingStep B' := by
    intro x hx
    by_cases hxh2 : x = h2
    · rw [hxh2, SimpleGraph.mem_zeroForcingStep]
      exact Or.inr ⟨v1, hzf⟩
    · exact figOneHypergraph.leviGraph.subset_zeroForcingStep B' ⟨hx, hxh2⟩
  have hLB := (isLazyBurningSet_iff_isZeroForcingSet_leviGraph
    (Set.singleton_subset_iff.mpr (Set.mem_univ 1))).mp
      isLazyBurningSet_figOneHypergraph_singleton_one
  refine ⟨isZeroForcingSet_of_subset_zeroForcingStep_iterate hLB 1 (by simpa using hsub), ?_⟩
  have hcardL : (figOneHypergraph.leviLift {1}).ncard =
      ({1} : Set (Fin 4)).ncard + figOneHypergraph.size :=
    figOneHypergraph.ncard_leviLift (Set.toFinite _) (Set.singleton_subset_iff.mpr (Set.mem_univ 1))
  have hh2L : h2 ∈ figOneHypergraph.leviLift {1} := mem_leviLift_inr
  have hdiff := Set.ncard_sdiff_singleton_of_mem hh2L
  dsimp only [B']
  rw [hh2_eq, hdiff, hcardL, Set.ncard_singleton, lazyBurningNumber_figOneHypergraph]

end LeviBoundAndExample

end Papers.arxiv_2602_13149

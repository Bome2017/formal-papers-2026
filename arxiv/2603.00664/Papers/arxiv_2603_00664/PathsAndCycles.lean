module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushali Shinde, Lata Kadam, "On the
   Transversal Coalition in r-Uniform Hypergraphs", arXiv:2603.00664,
   https://arxiv.org/abs/2603.00664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00664.Defs

import Mathlib.Data.Set.Card

/-!
# Transversal Coalitions in Linear Paths and Cycles (`arXiv:2603.00664`, Section 2)

Formalizes Section 2 of Vrushali Shinde and Lata Kadam, *On the Transversal Coalition in
$r$-Uniform Hypergraphs* (`arXiv:2603.00664`): isomorphism universality for $r$-uniform linear
paths and cycles, partition lower bounds for all $r \ge 2$, exact transversal coalition numbers for
$r \in \{2, 3\}$ (and $3$-cycles for all $r \ge 2$), and explicit counterexamples and sharper lower
bounds for $r \ge 4$.

## Main declarations

- **Isomorphism universality**: `iso_linearPathHypergraph`,
  `transversalCoalitionNumber_eq_linearPathHypergraph`, `iso_linearCycleHypergraph`,
  `transversalCoalitionNumber_eq_linearCycleHypergraph`.
- **Linear paths**: `theorem5_lower_bound` (`2 * r ≤ C_τ(P_n)`), `theorem5_eq_of_r_eq_two` (`= 4`),
  `theorem5_eq_of_r_eq_three` (`= 6`), `theorem5_lower_bound_of_four_le` (`3 * r - 3 ≤ C_τ(P_n)`
  for `r ≥ 4`), and `theorem5_counterexample_P3_r4` (`9 ≤ C_τ(P_3) ≠ 8` at `r = 4`).
- **Linear cycles**: `theorem6_lower_bound_odd` (`3 * (r - 1) ≤ C_τ(C_n)`),
  `theorem6_lower_bound_even` (`2 * r ≤ C_τ(C_n)`), `theorem6_eq_of_r_eq_two_even` (`= 4`),
  `theorem6_eq_of_r_eq_two_odd` (`= 3`), `theorem6_eq_of_r_eq_three` (`= 6`),
  `theorem6_eq_of_n_eq_three` (`= 3 * (r - 1)`), `theorem6_counterexample_C4`
  (`3 * r - 3 ≤ C_τ(C_4)` for `r ≥ 4`), `theorem6_counterexample_C4_r4`, and
  `theorem6_counterexample_C5_r6` (`16 ≤ C_τ(C_5) ≠ 15` at `r = 6`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00664`, lines 160–260):
- `\label{th5}` (lines 174–222): `theorem5_lower_bound`, `theorem5_eq_of_r_eq_two`,
  `theorem5_eq_of_r_eq_three`, `theorem5_lower_bound_of_four_le`, `theorem5_counterexample_P3_r4`.
- `\label{th6}` (lines 224–260): `theorem6_lower_bound_odd`, `theorem6_lower_bound_even`,
  `theorem6_eq_of_r_eq_two_even`, `theorem6_eq_of_r_eq_two_odd`, `theorem6_eq_of_r_eq_three`,
  `theorem6_eq_of_n_eq_three`, `theorem6_counterexample_C4`, `theorem6_counterexample_C4_r4`,
  `theorem6_counterexample_C5_r6`.

## Formalization Notes

- In `\label{th5}`, the source partition establishes `C_τ(P_n) ≥ 2r` for `r ≥ 2, n ≥ 3` (exact for
  `r ∈ {2, 3}`), whereas for `r ≥ 4, n ≥ 3` a mod-`3` partition yields `C_τ(P_n) ≥ 3r - 3 > 2r`.
- In `\label{th6}`, `C_τ(C_n) = 3(r - 1)` (odd `n ≥ 3`) and `2r` (even `n ≥ 4`) holds as a general
  lower bound and as an equality for `r ∈ {2, 3}` and `n = 3` (via a coalition-graph upper bound at
  `r = 2`, odd `n`), while `C_τ(C_4) ≥ 3r - 3` (`r ≥ 4`) and `C_τ(C_5) ≥ 16` (`r = 6`).
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2603_00664

section IsomorphismUniversality

private lemma finite_vertexSet_of_isLinearPathHypergraph {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hH : IsLinearPathHypergraph H r n) : V(H).Finite := by
  rw [isLinearPathHypergraph_def] at hH
  obtain ⟨hu, e, -, hE, hV, -, -⟩ := hH
  rw [hV]
  exact Set.finite_iUnion fun i ↦ hu.finite_of_mem (hE ▸ ⟨i, rfl⟩)

private lemma finite_vertexSet_of_isLinearCycleHypergraph {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hH : IsLinearCycleHypergraph H r n) : V(H).Finite := by
  rw [isLinearCycleHypergraph_def] at hH
  obtain ⟨-, hu, e, -, hE, hV, -, -, -⟩ := hH
  rw [hV]
  exact Set.finite_iUnion fun i ↦ hu.finite_of_mem (hE ▸ ⟨i, rfl⟩)

private lemma iso_of_spine_decomp {V S : Type*} {H : Hypergraph V} {r n : ℕ}
    (hu : H.IsUniform r)
    {e : Fin n → Set V} (hE : E(H) = Set.range e) (hV : V(H) = ⋃ i, e i)
    (a b : Fin n → S) (hab : ∀ i, a i ≠ b i)
    {H₀ : Hypergraph (S ⊕ (Fin n × Fin (r - 2)))}
    (hV₀ : V(H₀) = Set.univ)
    {e₀ : Fin n → Set (S ⊕ (Fin n × Fin (r - 2)))}
    (hE₀ : E(H₀) = Set.range e₀)
    (he₀ : ∀ i, e₀ i =
      {Sum.inl (a i), Sum.inl (b i)} ∪ Set.range (fun j : Fin (r - 2) ↦ Sum.inr (i, j)))
    {u : S → V} (hu_inj : Function.Injective u)
    (hu_mem : ∀ s, ∃ i, u s ∈ e i)
    (hu_edge : ∀ i s, u s ∈ e i ↔ s = a i ∨ s = b i)
    (hinter_sub : ∀ i j, i ≠ j → e i ∩ e j ⊆ Set.range u) :
    Nonempty (H.Iso H₀) := by
  classical
  let R : Fin n → Set V := fun i ↦ e i \ {u (a i), u (b i)}
  have hfin : ∀ i, (e i).Finite := fun i ↦ hu.finite_of_mem (hE ▸ ⟨i, rfl⟩)
  have hR_fin : ∀ i, (R i).Finite := fun i ↦ (hfin i).subset Set.sdiff_subset
  have hua : ∀ i, u (a i) ∈ e i := fun i ↦ (hu_edge i (a i)).mpr (Or.inl rfl)
  have hub : ∀ i, u (b i) ∈ e i := fun i ↦ (hu_edge i (b i)).mpr (Or.inr rfl)
  have hR_card : ∀ i, ((hR_fin i).toFinset).card = r - 2 := fun i ↦ by
    rw [← Set.ncard_eq_toFinset_card (R i) (hR_fin i)]
    have hsub : ({u (a i), u (b i)} : Set V) ⊆ e i :=
      Set.insert_subset (hua i) (Set.singleton_subset_iff.mpr (hub i))
    have hne : u (a i) ≠ u (b i) := fun h ↦ hab i (hu_inj h)
    have hfin_pair : ({u (a i), u (b i)} : Set V).Finite := Set.toFinite _
    have hfin_e : (e i).Finite := hfin i
    rw [Set.ncard_sdiff hsub, hu.ncard_eq (hE ▸ ⟨i, rfl⟩), Set.ncard_pair hne]
  let g : ∀ i, Fin (r - 2) ≃ R i := fun i ↦
    (Finset.equivFinOfCardEq (hR_card i)).symm.trans
      { toFun := fun x ↦ ⟨x.1, (hR_fin i).mem_toFinset.mp x.2⟩
        invFun := fun y ↦ ⟨y.1, (hR_fin i).mem_toFinset.mpr y.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  have hdisj_uR : ∀ i s, u s ∉ R i := fun i s hs ↦
    hs.2 (by rcases (hu_edge i s).mp hs.1 with rfl | rfl <;> simp)
  have hdisj_RR : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (R i₁) (R i₂) := fun i₁ i₂ hne ↦ by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨s, rfl⟩ := hinter_sub i₁ i₂ hne ⟨hx₁.1, hx₂.1⟩
    exact hdisj_uR i₁ s hx₁
  have hu_in_V : ∀ s, u s ∈ V(H) := fun s ↦ by
    obtain ⟨i, hi⟩ := hu_mem s
    exact hV ▸ Set.mem_iUnion.mpr ⟨i, hi⟩
  have hR_in_V : ∀ i (y : R i), (y : V) ∈ V(H) := fun i y ↦
    hV ▸ Set.mem_iUnion.mpr ⟨i, y.2.1⟩
  let f : S ⊕ (Fin n × Fin (r - 2)) → V(H)
    | Sum.inl s => ⟨u s, hu_in_V s⟩
    | Sum.inr (i, j) => ⟨(g i j).1, hR_in_V i (g i j)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (s₁ | ⟨i₁, j₁⟩) (s₂ | ⟨i₂, j₂⟩) h
      · exact congrArg Sum.inl (hu_inj (congrArg Subtype.val h))
      · have hv : u s₁ = (g i₂ j₂ : V) := congrArg Subtype.val h
        exact absurd (hv ▸ (g i₂ j₂).2) (hdisj_uR i₂ s₁)
      · have hv : (g i₁ j₁ : V) = u s₂ := congrArg Subtype.val h
        exact absurd (hv ▸ (g i₁ j₁).2) (hdisj_uR i₁ s₂)
      · have hval : (g i₁ j₁ : V) = (g i₂ j₂ : V) := congrArg Subtype.val h
        have hi : i₁ = i₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj_RR i₁ i₂ hne) (g i₁ j₁).2 (hval ▸ (g i₂ j₂).2)
        subst hi
        exact congrArg (fun j ↦ Sum.inr (i₁, j)) ((g i₁).injective (Subtype.ext hval))
    · rintro ⟨x, hx⟩
      rw [hV, Set.mem_iUnion] at hx
      obtain ⟨i, hxi⟩ := hx
      by_cases hxu : x ∈ ({u (a i), u (b i)} : Set V)
      · rcases hxu with rfl | rfl
        · exact ⟨Sum.inl (a i), Subtype.ext rfl⟩
        · exact ⟨Sum.inl (b i), Subtype.ext rfl⟩
      · have hxR : x ∈ R i := ⟨hxi, hxu⟩
        refine ⟨Sum.inr (i, (g i).symm ⟨x, hxR⟩), Subtype.ext ?_⟩
        simp [f]
  let eqV₀ : V(H₀) ≃ S ⊕ (Fin n × Fin (r - 2)) :=
    { toFun := fun x ↦ x.1
      invFun := fun y ↦ ⟨y, hV₀ ▸ Set.mem_univ y⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let eqV : V(H₀) ≃ V(H) := eqV₀.trans (Equiv.ofBijective f hf_bij)
  have hmap_edge : ∀ i, Hypergraph.mapSet eqV (e₀ i) = e i := fun i ↦ by
    ext y
    rw [Hypergraph.mem_mapSet_iff]
    constructor
    · rintro ⟨⟨z, hzV⟩, hze, rfl⟩
      have hfz : (eqV ⟨z, hzV⟩ : V) = (f z : V) := rfl
      rw [hfz, he₀ i] at *
      rcases hze with (rfl | rfl) | ⟨j, rfl⟩
      · exact hua i
      · exact hub i
      · exact (g i j).2.1
    · intro hy
      by_cases hyu : y ∈ ({u (a i), u (b i)} : Set V)
      · rcases hyu with rfl | rfl
        · refine ⟨⟨Sum.inl (a i), hV₀ ▸ Set.mem_univ _⟩, ?_, rfl⟩
          rw [he₀ i]; exact Or.inl (Or.inl rfl)
        · refine ⟨⟨Sum.inl (b i), hV₀ ▸ Set.mem_univ _⟩, ?_, rfl⟩
          rw [he₀ i]; exact Or.inl (Or.inr rfl)
      · have hyR : y ∈ R i := ⟨hy, hyu⟩
        let j := (g i).symm ⟨y, hyR⟩
        refine ⟨⟨Sum.inr (i, j), hV₀ ▸ Set.mem_univ _⟩, ?_, ?_⟩
        · rw [he₀ i]; exact Or.inr ⟨j, rfl⟩
        · exact congrArg Subtype.val ((g i).apply_symm_apply ⟨y, hyR⟩)
  have hIso₀ : H₀.Iso H := Hypergraph.Iso.ofBijectiveEdges eqV
    (by
      intro x hx
      rw [hE₀] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hE ▸ ⟨i, (hmap_edge i).symm⟩)
    (by
      intro y hy
      rw [hE] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [← hmap_edge i, Hypergraph.mapSet_symm_mapSet eqV (hV₀ ▸ Set.subset_univ _)]
      exact hE₀ ▸ ⟨i, rfl⟩)
  exact ⟨hIso₀.symm⟩

/-- Every `r`-uniform linear path hypergraph `H` of length `n` (`2 ≤ r`, `1 ≤ n`) is isomorphic to
the canonical model `linearPathHypergraph r n`. -/
theorem iso_linearPathHypergraph {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hH : IsLinearPathHypergraph H r n) :
    Nonempty (H.Iso (linearPathHypergraph r n)) := by
  classical
  rw [isLinearPathHypergraph_def] at hH
  obtain ⟨hu, e, -, hE, hV, hinter, hdisj⟩ := hH
  have hfin : ∀ i, (e i).Finite := fun i ↦ hu.finite_of_mem (hE ▸ ⟨i, rfl⟩)
  have hcard : ∀ i, (e i).ncard = r := fun i ↦ hu.ncard_eq (hE ▸ ⟨i, rfl⟩)
  have hab : ∀ i : Fin n, i.castSucc ≠ i.succ := fun i h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · subst hn1
    have h0_ne : (e 0).Nonempty :=
      (Set.ncard_pos (hfin 0)).mp (by rw [hcard 0]; omega)
    obtain ⟨v₀, hv₀⟩ := h0_ne
    have hdiff_ne : (e 0 \ {v₀}).Nonempty := by
      have hfin0 : (e 0 \ {v₀}).Finite := (hfin 0).subset Set.sdiff_subset
      refine (Set.ncard_pos hfin0).mp ?_
      have hsub : ({v₀} : Set V) ⊆ e 0 := Set.singleton_subset_iff.mpr hv₀
      have hfs : ({v₀} : Set V).Finite := Set.toFinite _
      have hfe : (e 0).Finite := hfin 0
      rw [Set.ncard_sdiff hsub, hcard 0, Set.ncard_singleton]
      omega
    obtain ⟨v₁, hv₁, hv₁_ne⟩ := hdiff_ne
    rw [Set.mem_singleton_iff] at hv₁_ne
    let u : Fin 2 → V := fun s ↦ if s.1 = 0 then v₀ else v₁
    have hu_inj : Function.Injective u := by
      intro s₁ s₂ hs
      by_cases h₁ : s₁.1 = 0 <;> by_cases h₂ : s₂.1 = 0
      · exact Fin.ext (by omega)
      · simp only [u, h₁, h₂, ↓reduceIte] at hs; exact absurd hs.symm hv₁_ne
      · simp only [u, h₁, h₂, ↓reduceIte] at hs; exact absurd hs hv₁_ne
      · have := s₁.2; have := s₂.2; exact Fin.ext (by omega)
    refine iso_of_spine_decomp hu hE hV Fin.castSucc Fin.succ hab
      (linearPathHypergraph_vertexSet r 1) (linearPathHypergraph_edgeSet r 1)
      (linearPathEdge_def r 1) hu_inj
      (fun s ↦ ⟨0, by dsimp [u]; split_ifs <;> assumption⟩)
      (fun i s ↦ ?_) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    constructor
    · intro _
      have := s.2
      rcases (by omega : s.1 = 0 ∨ s.1 = 1) with hs | hs
      · exact Or.inl (Fin.ext hs)
      · exact Or.inr (Fin.ext hs)
    · intro _
      dsimp [u]; split_ifs <;> assumption
  · have hmid_ex : ∀ m : Fin (n - 1),
        ∃ x : V, e ⟨m.1, by omega⟩ ∩ e ⟨m.1 + 1, by omega⟩ = {x} := fun m ↦
      Set.ncard_eq_one.mp (hinter ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ rfl)
    choose v_mid hv_mid using hmid_ex
    have hv_mid_L : ∀ m : Fin (n - 1), v_mid m ∈ e ⟨m.1, by omega⟩ := fun m ↦
      ((hv_mid m).symm ▸ Set.mem_singleton (v_mid m)).1
    have hv_mid_R : ∀ m : Fin (n - 1), v_mid m ∈ e ⟨m.1 + 1, by omega⟩ := fun m ↦
      ((hv_mid m).symm ▸ Set.mem_singleton (v_mid m)).2
    let m₀ : Fin (n - 1) := ⟨0, by omega⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    have hstart_ex : (e i₀ \ {v_mid m₀}).Nonempty := by
      have hf : (e i₀ \ {v_mid m₀}).Finite := (hfin i₀).subset Set.sdiff_subset
      refine (Set.ncard_pos hf).mp ?_
      have hsub : ({v_mid m₀} : Set V) ⊆ e i₀ := Set.singleton_subset_iff.mpr (hv_mid_L m₀)
      have hfs : ({v_mid m₀} : Set V).Finite := Set.toFinite _
      have hfe : (e i₀).Finite := hfin i₀
      rw [Set.ncard_sdiff hsub, hcard i₀, Set.ncard_singleton]; omega
    obtain ⟨v_start, hv_start_mem, hv_start_ne⟩ := hstart_ex
    rw [Set.mem_singleton_iff] at hv_start_ne
    let m_last : Fin (n - 1) := ⟨n - 2, by omega⟩
    let i_last : Fin n := ⟨n - 1, by omega⟩
    have hv_last_in : v_mid m_last ∈ e i_last := by
      have heq : (⟨m_last.1 + 1, by omega⟩ : Fin n) = i_last :=
        Fin.ext (by dsimp [m_last, i_last]; omega)
      exact heq ▸ hv_mid_R m_last
    have hend_ex : (e i_last \ {v_mid m_last}).Nonempty := by
      have hf : (e i_last \ {v_mid m_last}).Finite := (hfin i_last).subset Set.sdiff_subset
      refine (Set.ncard_pos hf).mp ?_
      have hsub : ({v_mid m_last} : Set V) ⊆ e i_last := Set.singleton_subset_iff.mpr hv_last_in
      have hfs : ({v_mid m_last} : Set V).Finite := Set.toFinite _
      have hfe : (e i_last).Finite := hfin i_last
      rw [Set.ncard_sdiff hsub, hcard i_last, Set.ncard_singleton]; omega
    obtain ⟨v_end, hv_end_mem, hv_end_ne⟩ := hend_ex
    rw [Set.mem_singleton_iff] at hv_end_ne
    let u : Fin (n + 1) → V := fun s ↦
      if hs0 : s.1 = 0 then v_start
      else if hsn : s.1 < n then v_mid ⟨s.1 - 1, by omega⟩
      else v_end
    have hu_zero : ∀ s : Fin (n + 1), s.1 = 0 → u s = v_start := fun s hs0 ↦ by
      dsimp [u]; split_ifs; rfl
    have hu_mid : ∀ (s : Fin (n + 1)) (hs0 : s.1 ≠ 0) (hsn : s.1 < n),
        u s = v_mid ⟨s.1 - 1, by omega⟩ := fun s hs0 hsn ↦ by
      dsimp [u]; split_ifs <;> first | rfl | contradiction
    have hu_end : ∀ s : Fin (n + 1), s.1 ≠ 0 → ¬ s.1 < n → u s = v_end := fun s hs0 hsn ↦ by
      dsimp [u]; split_ifs <;> first | rfl | contradiction
    have hu_edge : ∀ (i : Fin n) (s : Fin (n + 1)),
        u s ∈ e i ↔ s = i.castSucc ∨ s = i.succ := by
      intro i s
      constructor
      · intro hus
        by_cases hs0 : s.1 = 0
        · rw [hu_zero s hs0] at hus
          rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 1 < i.1) with hi0 | hi1 | higt
          · exact Or.inl (Fin.ext (by simp [hs0, hi0]))
          · have hi_eq : i = ⟨0 + 1, by omega⟩ := Fin.ext hi1
            rw [hi_eq] at hus
            have hmem : v_start ∈ e ⟨0, by omega⟩ ∩ e ⟨0 + 1, by omega⟩ := ⟨hv_start_mem, hus⟩
            rw [hv_mid m₀, Set.mem_singleton_iff] at hmem
            exact absurd hmem hv_start_ne
          · exact absurd hus (Set.disjoint_left.mp (hdisj i₀ i (by dsimp [i₀]; omega)) hv_start_mem)
        · by_cases hsn : s.1 < n
          · rw [hu_mid s hs0 hsn] at hus
            let m : Fin (n - 1) := ⟨s.1 - 1, by omega⟩
            have hL : v_mid m ∈ e ⟨s.1 - 1, by omega⟩ := hv_mid_L m
            have hR : v_mid m ∈ e ⟨s.1, hsn⟩ := by
              have heq : (⟨m.1 + 1, by omega⟩ : Fin n) = ⟨s.1, hsn⟩ := Fin.ext (by dsimp [m]; omega)
              exact heq ▸ hv_mid_R m
            rcases (by omega : i.1 = s.1 ∨ i.1 + 1 = s.1 ∨ i.1 + 1 < s.1 ∨ s.1 < i.1) with
              h1 | h2 | h3 | h4
            · exact Or.inl (Fin.ext (by simp [h1]))
            · exact Or.inr (Fin.ext (by simp [h2]))
            · exact absurd hR (Set.disjoint_left.mp (hdisj i ⟨s.1, hsn⟩ h3) hus)
            · exact absurd hus (Set.disjoint_left.mp
                (hdisj ⟨s.1 - 1, by omega⟩ i (by dsimp; omega)) hL)
          · rw [hu_end s hs0 hsn] at hus
            have hsn_eq : s.1 = n := by have := s.2; omega
            rcases (by have := i.2; omega :
                i.1 = n - 1 ∨ i.1 = n - 2 ∨ i.1 < n - 2) with hi1 | hi2 | hilt
            · exact Or.inr (Fin.ext (by simp [hsn_eq, hi1]; omega))
            · have hi_eq : i = ⟨m_last.1, by omega⟩ := Fin.ext hi2
              have hlast_eq : i_last = ⟨m_last.1 + 1, by omega⟩ :=
                Fin.ext (by dsimp [i_last, m_last]; omega)
              have hmem : v_end ∈ e ⟨m_last.1, by omega⟩ ∩ e ⟨m_last.1 + 1, by omega⟩ :=
                ⟨hi_eq ▸ hus, hlast_eq ▸ hv_end_mem⟩
              rw [hv_mid m_last, Set.mem_singleton_iff] at hmem
              exact absurd hmem hv_end_ne
            · exact absurd hv_end_mem
                (Set.disjoint_left.mp (hdisj i i_last (by dsimp [i_last]; omega)) hus)
      · rintro (rfl | rfl)
        · by_cases hi0 : i.1 = 0
          · have hiz : i = i₀ := Fin.ext hi0
            rw [hu_zero i.castSucc (by simp [hi0]), hiz]
            exact hv_start_mem
          · rw [hu_mid i.castSucc (by simp [hi0]) (by simp [i.2])]
            let m : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
            have hmR : v_mid m ∈ e ⟨m.1 + 1, by omega⟩ := hv_mid_R m
            have heq : (⟨m.1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [m]; omega)
            rw [heq] at hmR
            simpa [m] using hmR
        · have hs0 : (i.succ).1 ≠ 0 := by simp
          by_cases hsn : i.1 + 1 < n
          · rw [hu_mid i.succ hs0 (by simpa using hsn)]
            simpa using hv_mid_L ⟨i.1, by omega⟩
          · have hi_eq : i = i_last := Fin.ext (by have := i.2; dsimp [i_last]; omega)
            rw [hu_end i.succ hs0 (by simpa using hsn), hi_eq]
            exact hv_end_mem
    have hu_adj_ne : ∀ i : Fin n, u i.castSucc ≠ u i.succ := fun i h ↦ by
      by_cases hi0 : i.1 = 0
      · have h1 : u i.castSucc = v_start := hu_zero i.castSucc (by simp [hi0])
        have hlt : i.succ.1 < n := by simp [hi0]; omega
        have h2 : u i.succ = v_mid m₀ := by
          rw [hu_mid i.succ (by simp) hlt]
          congr 1; exact Fin.ext (by simp [m₀, hi0])
        exact hv_start_ne (h1 ▸ h2 ▸ h)
      · by_cases hsn : i.1 + 1 < n
        · have h1 : u i.castSucc = v_mid ⟨i.1 - 1, by omega⟩ :=
            hu_mid i.castSucc (by simp [hi0]) (by simp [i.2])
          have h2 : u i.succ = v_mid ⟨i.1, by omega⟩ := by
            rw [hu_mid i.succ (by simp) (by simpa using hsn)]
            congr 1
          have hm1 : v_mid ⟨i.1 - 1, by omega⟩ ∈ e ⟨i.1 - 1, by omega⟩ :=
            hv_mid_L ⟨i.1 - 1, by omega⟩
          have hm2 : v_mid ⟨i.1, by omega⟩ ∈ e ⟨i.1 + 1, hsn⟩ :=
            hv_mid_R ⟨i.1, by omega⟩
          have hsame : v_mid ⟨i.1 - 1, by omega⟩ = v_mid ⟨i.1, by omega⟩ :=
            h1.symm.trans (h.trans h2)
          exact Set.disjoint_left.mp
            (hdisj ⟨i.1 - 1, by omega⟩ ⟨i.1 + 1, hsn⟩ (by dsimp; omega)) hm1 (hsame.symm ▸ hm2)
        · have hi_eq : i.1 = n - 1 := by have := i.2; omega
          have h1 : u i.castSucc = v_mid m_last := by
            rw [hu_mid i.castSucc (by simp [hi0]) (by simp [i.2])]
            congr 1; exact Fin.ext (by dsimp [m_last]; simp [hi_eq]; omega)
          have h2 : u i.succ = v_end :=
            hu_end i.succ (by simp) (by simp [Fin.val_succ]; omega)
          exact hv_end_ne (h2.symm.trans (h.symm.trans h1))
    have hu_inj : Function.Injective u := by
      intro s₁ s₂ hs
      rcases Nat.lt_trichotomy s₁.1 s₂.1 with hlt | heq | hgt
      · let i : Fin n := ⟨s₁.1, by have := s₂.2; omega⟩
        have hs₁ : s₁ = i.castSucc := Fin.ext rfl
        have hmem : u s₂ ∈ e i := hs ▸ hs₁ ▸ (hu_edge i i.castSucc).mpr (Or.inl rfl)
        rcases (hu_edge i s₂).mp hmem with h_eq | h_eq
        · exact hs₁.trans h_eq.symm
        · exact absurd (hs₁ ▸ h_eq ▸ hs) (hu_adj_ne i)
      · exact Fin.ext heq
      · let i : Fin n := ⟨s₂.1, by have := s₁.2; omega⟩
        have hs₂ : s₂ = i.castSucc := Fin.ext rfl
        have hmem : u s₁ ∈ e i := hs.symm ▸ hs₂ ▸ (hu_edge i i.castSucc).mpr (Or.inl rfl)
        rcases (hu_edge i s₁).mp hmem with h_eq | h_eq
        · exact h_eq.trans hs₂.symm
        · exact absurd (hs₂ ▸ h_eq ▸ hs.symm) (hu_adj_ne i)
    have hu_mem : ∀ s : Fin (n + 1), ∃ i : Fin n, u s ∈ e i := fun s ↦ by
      by_cases hsn : s.1 < n
      · exact ⟨⟨s.1, hsn⟩, (hu_edge ⟨s.1, hsn⟩ s).mpr (Or.inl (Fin.ext rfl))⟩
      · refine ⟨⟨n - 1, by omega⟩, (hu_edge ⟨n - 1, by omega⟩ s).mpr (Or.inr ?_)⟩
        exact Fin.ext (by have := s.2; simp; omega)
    have hinter_sub : ∀ i j : Fin n, i ≠ j → e i ∩ e j ⊆ Set.range u := by
      intro i j hij x hx
      have key : ∀ a b : Fin n, a.1 < b.1 → x ∈ e a ∩ e b → x ∈ Set.range u := by
        intro a b hab_lt hxab
        rcases (by omega : a.1 + 1 = b.1 ∨ a.1 + 1 < b.1) with h1 | h2
        · let m : Fin (n - 1) := ⟨a.1, by have := b.2; omega⟩
          have ha : e a = e ⟨m.1, by omega⟩ := congrArg e (Fin.ext rfl)
          have hb : e b = e ⟨m.1 + 1, by omega⟩ := congrArg e (Fin.ext h1.symm)
          rw [ha, hb, hv_mid m, Set.mem_singleton_iff] at hxab
          refine ⟨a.succ, ?_⟩
          rw [hu_mid a.succ (by simp) (by simp; have := b.2; omega), hxab]
          congr 1
        · exact absurd hxab.2 (Set.disjoint_left.mp (hdisj a b h2) hxab.1)
      rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact key i j hlt hx
      · exact absurd (Fin.ext heq) hij
      · exact key j i hgt ⟨hx.2, hx.1⟩
    exact iso_of_spine_decomp hu hE hV Fin.castSucc Fin.succ hab
      (linearPathHypergraph_vertexSet r n) (linearPathHypergraph_edgeSet r n)
      (linearPathEdge_def r n) hu_inj hu_mem hu_edge hinter_sub

/-- Every `r`-uniform linear path hypergraph `H` of length `n` (`2 ≤ r`, `1 ≤ n`) has the same
transversal coalition number as `linearPathHypergraph r n`. -/
theorem transversalCoalitionNumber_eq_linearPathHypergraph {V : Type*} {H : Hypergraph V}
    {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hH : IsLinearPathHypergraph H r n) :
    H.transversalCoalitionNumber = (linearPathHypergraph r n).transversalCoalitionNumber := by
  obtain ⟨φ⟩ := iso_linearPathHypergraph hr hn hH
  exact φ.transversalCoalitionNumber_eq (finite_vertexSet_of_isLinearPathHypergraph hH)
    (Set.toFinite _)

private def finPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private lemma finNext_finPrev {n : ℕ} (i : Fin n) : finNext (finPrev i) = i := by
  have hn : 0 < n := Fin.pos i
  ext
  rw [finNext_val]
  dsimp [finPrev]
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
  · have hmod : (i.1 + n - 1) % n = n - 1 := by
      rw [← hi0, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.sub_add_cancel hn, Nat.mod_self, hi0]
  · have hmod : (i.1 + n - 1) % n = i.1 - 1 := by
      have h1 : i.1 + n - 1 = n + (i.1 - 1) := by omega
      rw [h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by have := i.2; omega)
    rw [hmod, Nat.sub_add_cancel hipos, Nat.mod_eq_of_lt i.2]

private lemma finPrev_finNext {n : ℕ} (i : Fin n) : finPrev (finNext i) = i :=
  finNext_injective n (by rw [finNext_finPrev])

private lemma finNext_ne_self' {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finNext_val] at hv
  rcases Nat.lt_or_ge (i.1 + 1) n with hi | hi
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- Every `r`-uniform linear cycle hypergraph `H` of length `n` is isomorphic to the canonical
model `linearCycleHypergraph r n`. -/
theorem iso_linearCycleHypergraph {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hH : IsLinearCycleHypergraph H r n) :
    Nonempty (H.Iso (linearCycleHypergraph r n)) := by
  classical
  rw [isLinearCycleHypergraph_def] at hH
  obtain ⟨hn, hu, e, -, hE, hV, hinter, hdisj, hadj_disj⟩ := hH
  have hu_ex : ∀ s : Fin n, ∃ x : V, e (finPrev s) ∩ e s = {x} := fun s ↦ by
    have hc := hinter (finPrev s)
    rw [finNext_finPrev] at hc
    exact Set.ncard_eq_one.mp hc
  choose u hu_inter using hu_ex
  have hu_prev : ∀ s : Fin n, u s ∈ e (finPrev s) := fun s ↦
    ((hu_inter s).symm ▸ Set.mem_singleton (u s)).1
  have hu_self : ∀ s : Fin n, u s ∈ e s := fun s ↦
    ((hu_inter s).symm ▸ Set.mem_singleton (u s)).2
  have hu_edge : ∀ i s : Fin n, u s ∈ e i ↔ s = i ∨ s = finNext i := by
    intro i s
    constructor
    · intro hus
      by_cases hsi : s = i
      · exact Or.inl hsi
      · by_cases hsni : s = finNext i
        · exact Or.inr hsni
        · exfalso
          by_cases hins : i = finNext s
          · subst hins
            have h1 : u s ∈ e (finPrev s) ∩ e (finNext (finPrev s)) := by
              rw [finNext_finPrev]; exact ⟨hu_prev s, hu_self s⟩
            have h2 : u s ∈ e (finNext (finPrev s)) ∩ e (finNext (finNext (finPrev s))) := by
              rw [finNext_finPrev]; exact ⟨hu_self s, hus⟩
            exact Set.disjoint_left.mp (hadj_disj (finPrev s)) h1 h2
          · exact Set.disjoint_left.mp (hdisj s i (Ne.symm hsi) hins hsni) (hu_self s) hus
    · rintro (rfl | rfl)
      · exact hu_self s
      · have := hu_prev (finNext i)
        rwa [finPrev_finNext] at this
  have hu_inj : Function.Injective u := by
    intro s₁ s₂ hs
    have hm : u s₂ ∈ e s₁ := hs ▸ hu_self s₁
    rcases (hu_edge s₁ s₂).mp hm with rfl | rfl
    · rfl
    · exfalso
      have h1 : u s₁ ∈ e (finPrev s₁) ∩ e (finNext (finPrev s₁)) := by
        rw [finNext_finPrev]; exact ⟨hu_prev s₁, hu_self s₁⟩
      have h2 : u (finNext s₁) ∈
          e (finNext (finPrev s₁)) ∩ e (finNext (finNext (finPrev s₁))) := by
        rw [finNext_finPrev]
        have hp := hu_prev (finNext s₁)
        rw [finPrev_finNext] at hp
        exact ⟨hp, hu_self (finNext s₁)⟩
      exact Set.disjoint_left.mp (hadj_disj (finPrev s₁)) h1 (hs ▸ h2)
  have hinter_sub : ∀ i j : Fin n, i ≠ j → e i ∩ e j ⊆ Set.range u := by
    intro i j hij x hx
    by_cases hjni : j = finNext i
    · subst hjni
      have hmem : e i ∩ e (finNext i) = {u (finNext i)} := by
        simpa [finPrev_finNext] using hu_inter (finNext i)
      rw [hmem, Set.mem_singleton_iff] at hx
      exact ⟨finNext i, hx.symm⟩
    · by_cases hinj : i = finNext j
      · subst hinj
        have hmem : e j ∩ e (finNext j) = {u (finNext j)} := by
          simpa [finPrev_finNext] using hu_inter (finNext j)
        have hxj : x ∈ e j ∩ e (finNext j) := ⟨hx.2, hx.1⟩
        rw [hmem, Set.mem_singleton_iff] at hxj
        exact ⟨finNext j, hxj.symm⟩
      · exact absurd hx.2 (Set.disjoint_left.mp (hdisj i j hij.symm hjni hinj) hx.1)
  exact iso_of_spine_decomp hu hE hV id finNext (fun i ↦ (finNext_ne_self' (by omega) i).symm)
    (linearCycleHypergraph_vertexSet r n) (linearCycleHypergraph_edgeSet r n)
    (linearCycleEdge_def r n) hu_inj (fun s ↦ ⟨s, hu_self s⟩) hu_edge hinter_sub

/-- Every `r`-uniform linear cycle hypergraph `H` of length `n` has the same transversal coalition
number as `linearCycleHypergraph r n`. -/
theorem transversalCoalitionNumber_eq_linearCycleHypergraph {V : Type*} {H : Hypergraph V}
    {r n : ℕ} (hH : IsLinearCycleHypergraph H r n) :
    H.transversalCoalitionNumber = (linearCycleHypergraph r n).transversalCoalitionNumber := by
  obtain ⟨φ⟩ := iso_linearCycleHypergraph hH
  exact φ.transversalCoalitionNumber_eq (finite_vertexSet_of_isLinearCycleHypergraph hH)
    (Set.toFinite _)

end IsomorphismUniversality

section FiberCoalitionHelper

private lemma card_le_transversalCoalitionNumber_of_fiber_coalition
    {W K : Type*} [Finite W] [Fintype K]
    {H : Hypergraph W} (hV : V(H) = Set.univ)
    (c : W → K) (hsurj : Function.Surjective c)
    (hnot_vc : ∀ k : K, ∃ e ∈ E(H), ∀ w ∈ e, c w ≠ k)
    (p : K → K)
    (hcov : ∀ k : K, ∀ e ∈ E(H), ∃ w ∈ e, c w = k ∨ c w = p k) :
    Fintype.card K ≤ H.transversalCoalitionNumber := by
  classical
  let _ := Fintype.ofFinite W
  let fiber : K → Finset W := fun k ↦ Finset.univ.filter fun w ↦ c w = k
  have hfiber_mem : ∀ (k : K) (w : W), w ∈ fiber k ↔ c w = k := fun k w ↦ by
    simp [fiber]
  have hinj : Function.Injective fiber := fun k₁ k₂ h ↦ by
    obtain ⟨w, rfl⟩ := hsurj k₁
    have hw : w ∈ fiber k₂ := h ▸ (hfiber_mem (c w) w).mpr rfl
    exact (hfiber_mem k₂ w).mp hw
  let π : Finpartition (Finset.univ : Finset W) :=
    { parts := Finset.univ.image fiber
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hB
        have hk : k₁ ≠ k₂ := fun h ↦ hAB (congrArg fiber h)
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hk (((hfiber_mem k₁ w).mp hw₁).symm.trans ((hfiber_mem k₂ w).mp hw₂))
      sup_parts := by
        ext w
        simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fiber (c w), ⟨c w, rfl⟩, (hfiber_mem (c w) w).mpr rfl⟩⟩
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]
        rintro ⟨k, -, hemp⟩
        obtain ⟨w, hw⟩ := hsurj k
        exact Finset.notMem_empty w (hemp ▸ (hfiber_mem k w).mpr hw) }
  have hno_vc : ∀ k : K, ¬ H.IsVertexCover (fiber k : Set W) := fun k hvc ↦ by
    obtain ⟨e, he, hmiss⟩ := hnot_vc k
    obtain ⟨w, hwe, hwf⟩ := hvc e he
    exact hmiss w hwe ((hfiber_mem k w).mp (Finset.mem_coe.mp hwf))
  have hπ : H.IsTransversalCoalitionPartition π := by
    rw [Hypergraph.isTransversalCoalitionPartition_iff]
    refine ⟨Finset.coe_univ.trans hV.symm, fun A hA hAc ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hA
      exact absurd hAc (hno_vc k)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hA
      have hkp : k ≠ p k := fun h ↦ hno_vc k fun e he ↦ by
        obtain ⟨w, hwe, hwk⟩ := hcov k e he
        refine ⟨w, hwe, Finset.mem_coe.mpr ((hfiber_mem k w).mpr ?_)⟩
        rcases hwk with hk | hpk
        · exact hk
        · exact hpk.trans h.symm
      refine ⟨fiber (p k), Finset.mem_image_of_mem fiber (Finset.mem_univ _), ?_⟩
      rw [Hypergraph.isTransversalCoalition_iff]
      refine ⟨?_, hno_vc k, hno_vc (p k), fun e he ↦ ?_⟩
      · rw [Set.disjoint_left]
        intro w hw₁ hw₂
        exact hkp (((hfiber_mem k w).mp (Finset.mem_coe.mp hw₁)).symm.trans
          ((hfiber_mem (p k) w).mp (Finset.mem_coe.mp hw₂)))
      · obtain ⟨w, hwe, hwk⟩ := hcov k e he
        refine ⟨w, hwe, ?_⟩
        rcases hwk with hk | hpk
        · exact Or.inl (Finset.mem_coe.mpr ((hfiber_mem k w).mpr hk))
        · exact Or.inr (Finset.mem_coe.mpr ((hfiber_mem (p k) w).mpr hpk))
  have hcard_eq : π.parts.card = Fintype.card K := by
    change (Finset.univ.image fiber).card = Fintype.card K
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [← hcard_eq]
  exact Hypergraph.card_le_transversalCoalitionNumber hπ

private lemma two_mul_le_of_alternating_spine {r m n : ℕ} (hr : 2 ≤ r) (hm : 4 ≤ m) (hn : 3 ≤ n)
    {H₀ : Hypergraph (Fin m ⊕ (Fin n × Fin (r - 2)))} (hV₀ : V(H₀) = Set.univ)
    {e₀ : Fin n → Set (Fin m ⊕ (Fin n × Fin (r - 2)))} (hE₀ : E(H₀) = Set.range e₀)
    {a b : Fin n → Fin m}
    (he₀ : ∀ i, e₀ i =
      {Sum.inl (a i), Sum.inl (b i)} ∪ Set.range (fun j : Fin (r - 2) ↦ Sum.inr (i, j)))
    (ha : ∀ i : Fin n, (a i).1 = i.1)
    (hb_lt : ∀ i : Fin n, i.1 < 3 → (b i).1 = i.1 + 1)
    (hb_par : ∀ i : Fin n, (b i).1 % 2 = (i.1 + 1) % 2) :
    2 * r ≤ H₀.transversalCoalitionNumber := by
  let K := Fin 4 ⊕ (Fin 2 × Fin (r - 2))
  have hK : Fintype.card K = 2 * r := by
    simp only [K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let c : Fin m ⊕ (Fin n × Fin (r - 2)) → K
    | Sum.inl s => Sum.inl ⟨s.1 % 4, by omega⟩
    | Sum.inr (i, j) => Sum.inr (⟨i.1 % 2, by omega⟩, j)
  let p : K → K
    | Sum.inl q => Sum.inl ⟨(q.1 + 2) % 4, by omega⟩
    | Sum.inr (d, j) => Sum.inr (⟨1 - d.1, by omega⟩, j)
  have hsurj : Function.Surjective c := by
    rintro (q | ⟨d, j⟩)
    · exact ⟨Sum.inl ⟨q.1, by have := q.2; omega⟩, by simp [c, Nat.mod_eq_of_lt q.2]⟩
    · exact ⟨Sum.inr (⟨d.1, by have := d.2; omega⟩, j), by simp [c, Nat.mod_eq_of_lt d.2]⟩
  have hnot_vc : ∀ k : K, ∃ e ∈ E(H₀), ∀ w ∈ e, c w ≠ k := by
    rintro (q | ⟨d, j⟩)
    · let idx : Fin n :=
        if q.1 = 0 then ⟨1, by omega⟩ else if q.1 = 1 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      refine ⟨e₀ idx, hE₀ ▸ ⟨idx, rfl⟩, fun w hw hcw ↦ ?_⟩
      rw [he₀ idx] at hw; rcases hw with (rfl | rfl) | ⟨_, rfl⟩
      · have hv := congrArg Fin.val (Sum.inl.inj hcw); have hq := q.2
        dsimp [c] at hv; rw [ha idx] at hv; dsimp [idx] at hv
        split_ifs at hv <;> simp only at hv <;> omega
      · have hv := congrArg Fin.val (Sum.inl.inj hcw); have hq := q.2
        have hbl := hb_lt idx (by dsimp [idx]; split_ifs <;> simp only <;> omega)
        dsimp [c] at hv; rw [hbl] at hv; dsimp [idx] at hv
        split_ifs at hv <;> simp only at hv <;> omega
      · simp [c] at hcw
    · let idx : Fin n := if d.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨e₀ idx, hE₀ ▸ ⟨idx, rfl⟩, fun w hw hcw ↦ ?_⟩
      rw [he₀ idx] at hw; rcases hw with (rfl | rfl) | ⟨_, rfl⟩
      · simp [c] at hcw
      · simp [c] at hcw
      · have hv := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hcw)).1; have hd := d.2
        dsimp [c, idx] at hv; split_ifs at hv <;> simp only at hv <;> omega
  have hcov : ∀ k : K, ∀ e ∈ E(H₀), ∃ w ∈ e, c w = k ∨ c w = p k := by
    intro k e he; rw [hE₀] at he; obtain ⟨i, rfl⟩ := he
    rcases k with q | ⟨d, j⟩
    · have hq := q.2; have hai := ha i; have hbp := hb_par i
      by_cases hpar : i.1 % 2 = q.1 % 2
      · refine ⟨Sum.inl (a i), by rw [he₀ i]; exact Or.inl (Or.inl rfl), ?_⟩
        rcases (by omega : (a i).1 % 4 = q.1 ∨ (a i).1 % 4 = (q.1 + 2) % 4) with h1 | h2
        · exact Or.inl (congrArg Sum.inl (Fin.ext (by simpa [c] using h1)))
        · exact Or.inr (congrArg Sum.inl (Fin.ext (by simpa [c, p] using h2)))
      · refine ⟨Sum.inl (b i), by rw [he₀ i]; exact Or.inl (Or.inr rfl), ?_⟩
        rcases (by omega : (b i).1 % 4 = q.1 ∨ (b i).1 % 4 = (q.1 + 2) % 4) with h1 | h2
        · exact Or.inl (congrArg Sum.inl (Fin.ext (by simpa [c] using h1)))
        · exact Or.inr (congrArg Sum.inl (Fin.ext (by simpa [c, p] using h2)))
    · refine ⟨Sum.inr (i, j), by rw [he₀ i]; exact Or.inr ⟨j, rfl⟩, ?_⟩
      have hd := d.2
      rcases (by omega : i.1 % 2 = d.1 ∨ i.1 % 2 = 1 - d.1) with h1 | h2
      · exact Or.inl (congrArg Sum.inr (Prod.ext (Fin.ext h1) rfl))
      · exact Or.inr (congrArg Sum.inr (Prod.ext (Fin.ext h2) rfl))
  rw [← hK]
  exact card_le_transversalCoalitionNumber_of_fiber_coalition hV₀ c hsurj hnot_vc p hcov

end FiberCoalitionHelper

section LinearPaths

/-- For any `r`-uniform linear path hypergraph `H` of length `n` with `2 ≤ r` and `3 ≤ n`, the
transversal coalition number satisfies `2 * r ≤ H.transversalCoalitionNumber`. -/
theorem theorem5_lower_bound {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hr : 2 ≤ r) (hn : 3 ≤ n) (hH : IsLinearPathHypergraph H r n) :
    2 * r ≤ H.transversalCoalitionNumber := by
  rw [transversalCoalitionNumber_eq_linearPathHypergraph hr (by omega) hH]
  exact two_mul_le_of_alternating_spine hr (by omega) hn
    (linearPathHypergraph_vertexSet r n) (linearPathHypergraph_edgeSet r n)
    (linearPathEdge_def r n) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Every `2`-uniform linear path hypergraph `H` of length `n ≥ 3` has transversal coalition
number `4`. -/
theorem theorem5_eq_of_r_eq_two {V : Type*} {H : Hypergraph V} {n : ℕ}
    (hn : 3 ≤ n) (hH : IsLinearPathHypergraph H 2 n) :
    H.transversalCoalitionNumber = 4 := by
  have hlow : 4 ≤ H.transversalCoalitionNumber :=
    theorem5_lower_bound (by decide : 2 ≤ 2) hn hH
  have hV : V(H).Finite := finite_vertexSet_of_isLinearPathHypergraph hH
  rw [isLinearPathHypergraph_def] at hH
  obtain ⟨hu, e, -, hE, -, -, -⟩ := hH
  have hEne : E(H).Nonempty := by rw [hE]; exact ⟨e ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  exact le_antisymm (Hypergraph.transversalCoalitionNumber_le_four_of_two_uniform hu hEne hV) hlow

/-- Every `3`-uniform linear path hypergraph `H` of length `n ≥ 3` has transversal coalition
number `6`. -/
theorem theorem5_eq_of_r_eq_three {V : Type*} {H : Hypergraph V} {n : ℕ}
    (hn : 3 ≤ n) (hH : IsLinearPathHypergraph H 3 n) :
    H.transversalCoalitionNumber = 6 := by
  have hlow : 6 ≤ H.transversalCoalitionNumber :=
    theorem5_lower_bound (by decide : 2 ≤ 3) hn hH
  have hV : V(H).Finite := finite_vertexSet_of_isLinearPathHypergraph hH
  rw [isLinearPathHypergraph_def] at hH
  obtain ⟨hu, e, -, hE, -, -, -⟩ := hH
  have hEne : E(H).Nonempty := by rw [hE]; exact ⟨e ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  exact le_antisymm (Hypergraph.transversalCoalitionNumber_le_six_of_three_uniform hu hEne hV) hlow

/-- For any `r`-uniform linear path hypergraph `H` of length `n` with `4 ≤ r` and `3 ≤ n`, the
transversal coalition number satisfies `3 * r - 3 ≤ H.transversalCoalitionNumber` (exceeding `2 * r`
for all `r ≥ 4`). -/
theorem theorem5_lower_bound_of_four_le {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hr : 4 ≤ r) (hn : 3 ≤ n) (hH : IsLinearPathHypergraph H r n) :
    3 * r - 3 ≤ H.transversalCoalitionNumber := by
  rw [transversalCoalitionNumber_eq_linearPathHypergraph (by omega) (by omega) hH]
  let W := Fin (n + 1) ⊕ (Fin n × Fin (r - 2))
  let K := Fin 3 ⊕ (Fin 3 × Fin (r - 2))
  have hK : Fintype.card K = 3 * r - 3 := by
    simp only [K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let c : W → K
    | Sum.inl s => Sum.inl ⟨s.1 % 3, by omega⟩
    | Sum.inr (i, j) => Sum.inr (⟨i.1 % 3, by omega⟩, j)
  let p : K → K
    | Sum.inl m => Sum.inr (⟨(m.1 + 1) % 3, by omega⟩, ⟨0, by omega⟩)
    | Sum.inr (m, _) => Sum.inl ⟨(m.1 + 2) % 3, by omega⟩
  have hsurj : Function.Surjective c := by
    rintro (m | ⟨m, j⟩)
    · exact ⟨Sum.inl ⟨m.1, by have := m.2; omega⟩, by simp [c, Nat.mod_eq_of_lt m.2]⟩
    · exact ⟨Sum.inr (⟨m.1, by have := m.2; omega⟩, j), by simp [c, Nat.mod_eq_of_lt m.2]⟩
  have hnot_vc : ∀ k : K, ∃ e ∈ E(linearPathHypergraph r n), ∀ w ∈ e, c w ≠ k := by
    rintro (m | ⟨m, j⟩)
    · let idx : Fin n :=
        if m.1 = 0 then ⟨1, by omega⟩ else if m.1 = 1 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      refine ⟨linearPathEdge r n idx, (linearPathHypergraph_edgeSet r n) ▸ ⟨idx, rfl⟩, ?_⟩
      intro w hw hcw; rw [mem_linearPathEdge_iff] at hw
      rcases hw with rfl | rfl | ⟨_, rfl⟩
      · have hv := congrArg Fin.val (Sum.inl.inj hcw); have hm := m.2
        dsimp [c, idx] at hv; split_ifs at hv <;> simp only at hv <;> omega
      · have hv := congrArg Fin.val (Sum.inl.inj hcw); have hm := m.2
        dsimp [c, idx] at hv; split_ifs at hv <;> simp only at hv <;> omega
      · simp [c] at hcw
    · let idx : Fin n := ⟨(m.1 + 1) % 3, by omega⟩
      refine ⟨linearPathEdge r n idx, (linearPathHypergraph_edgeSet r n) ▸ ⟨idx, rfl⟩, ?_⟩
      intro w hw hcw; rw [mem_linearPathEdge_iff] at hw
      rcases hw with rfl | rfl | ⟨_, rfl⟩
      · simp [c] at hcw
      · simp [c] at hcw
      · have hv := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hcw)).1; have hm := m.2
        dsimp [c, idx] at hv; omega
  have hcov : ∀ k : K, ∀ e ∈ E(linearPathHypergraph r n), ∃ w ∈ e, c w = k ∨ c w = p k := by
    intro k e he; rw [linearPathHypergraph_edgeSet] at he; obtain ⟨i, rfl⟩ := he
    rcases k with m | ⟨m, j⟩
    · have hm := m.2
      rcases (by omega :
          i.1 % 3 = m.1 ∨ (i.1 + 1) % 3 = m.1 ∨ i.1 % 3 = (m.1 + 1) % 3) with h1 | h2 | h3
      · exact ⟨Sum.inl i.castSucc, mem_linearPathEdge_iff.mpr (Or.inl rfl),
          Or.inl (congrArg Sum.inl (Fin.ext (by simpa [c] using h1)))⟩
      · exact ⟨Sum.inl i.succ, mem_linearPathEdge_iff.mpr (Or.inr (Or.inl rfl)),
          Or.inl (congrArg Sum.inl (Fin.ext (by simpa [c] using h2)))⟩
      · refine ⟨Sum.inr (i, ⟨0, by omega⟩),
          mem_linearPathEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)), ?_⟩
        exact Or.inr (congrArg Sum.inr (Prod.ext (Fin.ext h3) rfl))
    · have hm := m.2
      rcases (by omega :
          i.1 % 3 = m.1 ∨ i.1 % 3 = (m.1 + 2) % 3 ∨ (i.1 + 1) % 3 = (m.1 + 2) % 3) with
        h1 | h2 | h3
      · exact ⟨Sum.inr (i, j), mem_linearPathEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl (congrArg Sum.inr (Prod.ext (Fin.ext h1) rfl))⟩
      · exact ⟨Sum.inl i.castSucc, mem_linearPathEdge_iff.mpr (Or.inl rfl),
          Or.inr (congrArg Sum.inl (Fin.ext (by simpa [c, p] using h2)))⟩
      · exact ⟨Sum.inl i.succ, mem_linearPathEdge_iff.mpr (Or.inr (Or.inl rfl)),
          Or.inr (congrArg Sum.inl (Fin.ext (by simpa [c, p] using h3)))⟩
  rw [← hK]
  exact card_le_transversalCoalitionNumber_of_fiber_coalition
    (linearPathHypergraph_vertexSet r n) c hsurj hnot_vc p hcov

/-- The `4`-uniform linear path of length `3` satisfies
`9 ≤ (linearPathHypergraph 4 3).transversalCoalitionNumber`, refuting the value `2 * 4 = 8`. -/
theorem theorem5_counterexample_P3_r4 :
    9 ≤ (linearPathHypergraph 4 3).transversalCoalitionNumber ∧
      (linearPathHypergraph 4 3).transversalCoalitionNumber ≠ 8 := by
  have h : 9 ≤ (linearPathHypergraph 4 3).transversalCoalitionNumber :=
    theorem5_lower_bound_of_four_le (by decide : 4 ≤ 4) (by decide : 3 ≤ 3)
      (isLinearPathHypergraph_linearPathHypergraph (by decide) (by decide))
  exact ⟨h, by omega⟩

end LinearPaths

section LinearCycles

private lemma finNext_val_of_lt {n : ℕ} {i : Fin n} (h : i.1 + 1 < n) :
    (finNext i).1 = i.1 + 1 := by
  rw [finNext_val, Nat.mod_eq_of_lt h]

private lemma finNext_val_of_last {n : ℕ} {i : Fin n} (h : i.1 = n - 1) :
    (finNext i).1 = 0 := by
  have hn : 0 < n := Fin.pos i
  rw [finNext_val, show i.1 + 1 = n by omega, Nat.mod_self]

/-- For any `r`-uniform linear cycle hypergraph `H` of odd length `n` with `2 ≤ r` and `3 ≤ n`,
the transversal coalition number satisfies `3 * (r - 1) ≤ H.transversalCoalitionNumber`. -/
theorem theorem6_lower_bound_odd {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hr : 2 ≤ r) (hn : 3 ≤ n) (hodd : Odd n) (hH : IsLinearCycleHypergraph H r n) :
    3 * (r - 1) ≤ H.transversalCoalitionNumber := by
  obtain ⟨m_odd, hm_odd⟩ := hodd
  rw [transversalCoalitionNumber_eq_linearCycleHypergraph hH]
  let W := Fin n ⊕ (Fin n × Fin (r - 2))
  let K := Fin 3 ⊕ (Fin 3 × Fin (r - 2))
  have hK : Fintype.card K = 3 * (r - 1) := by
    simp only [K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let c : W → K
    | Sum.inl s => Sum.inl (if s.1 = 0 then 0 else if s.1 % 2 = 1 then 1 else 2)
    | Sum.inr (i, j) => Sum.inr (if i.1 = 0 then 0 else if i.1 < n - 1 then 1 else 2, j)
  let p : K → K
    | Sum.inl m => if m = 0 then Sum.inl 1 else Sum.inl 0
    | Sum.inr (m, _) =>
      if m = 0 then Sum.inl 2 else if m = 1 then Sum.inl 0 else Sum.inl 1
  have hc_inl0 : ∀ s : Fin n, s.1 = 0 → c (Sum.inl s) = Sum.inl 0 := fun s h ↦ by simp [c, h]
  have hc_inl1 : ∀ s : Fin n, s.1 ≠ 0 → s.1 % 2 = 1 → c (Sum.inl s) = Sum.inl 1 :=
    fun s h0 h1 ↦ by simp [c, h0, h1]
  have hc_inl2 : ∀ s : Fin n, s.1 ≠ 0 → s.1 % 2 ≠ 1 → c (Sum.inl s) = Sum.inl 2 :=
    fun s h0 h1 ↦ by simp [c, h0, h1]
  have hsurj : Function.Surjective c := by
    rintro (m | ⟨m, j⟩) <;>
      rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2) with hm | hm | hm
    · exact ⟨Sum.inl ⟨0, by omega⟩, congrArg Sum.inl (Fin.ext (by simp [hm]))⟩
    · exact ⟨Sum.inl ⟨1, by omega⟩, congrArg Sum.inl (Fin.ext (by simp [hm]))⟩
    · exact ⟨Sum.inl ⟨2, by omega⟩, congrArg Sum.inl (Fin.ext (by simp [hm]))⟩
    · exact ⟨Sum.inr (⟨0, by omega⟩, j), congrArg Sum.inr (Prod.ext (Fin.ext (by simp [hm])) rfl)⟩
    · have hlt : 1 < n - 1 := by omega
      exact ⟨Sum.inr (⟨1, by omega⟩, j),
        congrArg Sum.inr (Prod.ext (Fin.ext (by simp [hlt, hm])) rfl)⟩
    · have hne : n - 1 ≠ 0 := by omega
      exact ⟨Sum.inr (⟨n - 1, by omega⟩, j),
        congrArg Sum.inr (Prod.ext (Fin.ext (by simp [hne, hm])) rfl)⟩
  have hnot_vc : ∀ k : K, ∃ e ∈ E(linearCycleHypergraph r n), ∀ w ∈ e, c w ≠ k := by
    rintro (m | ⟨m, j⟩)
    · rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2) with hm | hm | hm
      · let idx : Fin n := ⟨1, by omega⟩
        refine ⟨linearCycleEdge r n idx, (linearCycleHypergraph_edgeSet r n) ▸ ⟨idx, rfl⟩, ?_⟩
        intro w hw hcw; rw [mem_linearCycleEdge_iff] at hw; rcases hw with rfl | rfl | ⟨_, rfl⟩
        · have hv := congrArg Fin.val (Sum.inl.inj hcw); simp [idx, hm] at hv
        · have hv := congrArg Fin.val (Sum.inl.inj hcw)
          rw [finNext_val_of_lt (by dsimp [idx]; omega)] at hv; simp [idx, hm] at hv
        · simp [c] at hcw
      · let idx : Fin n := ⟨n - 1, by omega⟩
        refine ⟨linearCycleEdge r n idx, (linearCycleHypergraph_edgeSet r n) ▸ ⟨idx, rfl⟩, ?_⟩
        intro w hw hcw; rw [mem_linearCycleEdge_iff] at hw; rcases hw with rfl | rfl | ⟨_, rfl⟩
        · have hv := congrArg Fin.val (Sum.inl.inj hcw)
          have h0 : idx.1 ≠ 0 := by dsimp [idx]; omega
          have hev : idx.1 % 2 ≠ 1 := by dsimp [idx]; omega
          simp [h0, hev, hm] at hv
        · have hv := congrArg Fin.val (Sum.inl.inj hcw)
          rw [finNext_val_of_last rfl] at hv; simp [hm] at hv
        · simp [c] at hcw
      · let idx : Fin n := ⟨0, by omega⟩
        refine ⟨linearCycleEdge r n idx, (linearCycleHypergraph_edgeSet r n) ▸ ⟨idx, rfl⟩, ?_⟩
        intro w hw hcw; rw [mem_linearCycleEdge_iff] at hw; rcases hw with rfl | rfl | ⟨_, rfl⟩
        · have hv := congrArg Fin.val (Sum.inl.inj hcw); simp [idx, hm] at hv
        · have hv := congrArg Fin.val (Sum.inl.inj hcw)
          rw [finNext_val_of_lt (by dsimp [idx]; omega)] at hv; simp [idx, hm] at hv
        · simp [c] at hcw
    · let idx : Fin n := if m.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨linearCycleEdge r n idx, (linearCycleHypergraph_edgeSet r n) ▸ ⟨idx, rfl⟩, ?_⟩
      intro w hw hcw; rw [mem_linearCycleEdge_iff] at hw; rcases hw with rfl | rfl | ⟨_, rfl⟩
      · simp [c] at hcw
      · simp [c] at hcw
      · have hv := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hcw)).1
        by_cases hm0 : m.1 = 0
        · have hlt : 1 < n - 1 := by omega
          simp [idx, hm0, hlt] at hv
        · simp [idx, hm0] at hv; exact hm0 hv.symm
  have hcov_1 : ∀ i : Fin n, i.1 ≠ n - 1 →
      ∃ w ∈ linearCycleEdge r n i, c w = Sum.inl 1 := fun i hlast ↦ by
    have hfn := finNext_val_of_lt (by have := i.2; omega : i.1 + 1 < n)
    by_cases hi1 : i.1 % 2 = 1
    · exact ⟨Sum.inl i, mem_linearCycleEdge_iff.mpr (Or.inl rfl), hc_inl1 i (by omega) hi1⟩
    · exact ⟨Sum.inl (finNext i), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl rfl)),
        hc_inl1 _ (by omega) (by omega)⟩
  have hcov_01 : ∀ i : Fin n,
      ∃ w ∈ linearCycleEdge r n i, c w = Sum.inl 0 ∨ c w = Sum.inl 1 := fun i ↦ by
    by_cases hlast : i.1 = n - 1
    · exact ⟨Sum.inl (finNext i), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl rfl)),
        Or.inl (hc_inl0 _ (finNext_val_of_last hlast))⟩
    · obtain ⟨w, hw, hcw⟩ := hcov_1 i hlast; exact ⟨w, hw, Or.inr hcw⟩
  have hcov_2 : ∀ i : Fin n, i.1 ≠ 0 →
      ∃ w ∈ linearCycleEdge r n i, c w = Sum.inl 2 := fun i hi0 ↦ by
    by_cases hlast : i.1 = n - 1
    · exact ⟨Sum.inl i, mem_linearCycleEdge_iff.mpr (Or.inl rfl), hc_inl2 i hi0 (by omega)⟩
    · have hfn := finNext_val_of_lt (by have := i.2; omega : i.1 + 1 < n)
      by_cases hi1 : i.1 % 2 = 1
      · exact ⟨Sum.inl (finNext i), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl rfl)),
          hc_inl2 _ (by omega) (by omega)⟩
      · exact ⟨Sum.inl i, mem_linearCycleEdge_iff.mpr (Or.inl rfl), hc_inl2 i hi0 hi1⟩
  have hcov : ∀ k : K, ∀ e ∈ E(linearCycleHypergraph r n), ∃ w ∈ e, c w = k ∨ c w = p k := by
    intro k e he; rw [linearCycleHypergraph_edgeSet] at he; obtain ⟨i, rfl⟩ := he
    rcases k with m | ⟨m, j⟩ <;>
      rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2) with hm | hm | hm
    · have hm' : m = 0 := Fin.ext hm; subst hm'; simpa [p] using hcov_01 i
    · have hm' : m = 1 := Fin.ext hm; subst hm'
      obtain ⟨w, hw, hcw⟩ := hcov_01 i; exact ⟨w, hw, by simpa [p, or_comm] using hcw⟩
    · have hm' : m = 2 := Fin.ext hm; subst hm'
      by_cases hi0 : i.1 = 0
      · exact ⟨Sum.inl i, mem_linearCycleEdge_iff.mpr (Or.inl rfl),
          Or.inr (by simpa [p] using hc_inl0 i hi0)⟩
      · obtain ⟨w, hw, hcw⟩ := hcov_2 i hi0; exact ⟨w, hw, Or.inl hcw⟩
    · have hm' : m = 0 := Fin.ext hm; subst hm'
      by_cases hi0 : i.1 = 0
      · exact ⟨Sum.inr (i, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl (by simp [c, hi0])⟩
      · obtain ⟨w, hw, hcw⟩ := hcov_2 i hi0; exact ⟨w, hw, Or.inr (by simpa [p] using hcw)⟩
    · have hm' : m = 1 := Fin.ext hm; subst hm'
      by_cases hi0 : i.1 = 0
      · exact ⟨Sum.inl i, mem_linearCycleEdge_iff.mpr (Or.inl rfl),
          Or.inr (by simpa [p] using hc_inl0 i hi0)⟩
      · by_cases hilt : i.1 < n - 1
        · exact ⟨Sum.inr (i, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
            Or.inl (by simp [c, hi0, hilt])⟩
        · have hlast : i.1 = n - 1 := by have := i.2; omega
          exact ⟨Sum.inl (finNext i), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl rfl)),
            Or.inr (by simpa [p] using hc_inl0 _ (finNext_val_of_last hlast))⟩
    · have hm' : m = 2 := Fin.ext hm; subst hm'
      have hp2 : p (Sum.inr (2, j)) = Sum.inl 1 := by simp [p]
      by_cases hlast : i.1 = n - 1
      · have hi0 : i.1 ≠ 0 := by omega
        have hnlt : ¬ i.1 < n - 1 := by omega
        exact ⟨Sum.inr (i, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl (by simp [c, hi0, hnlt])⟩
      · obtain ⟨w, hw, hcw⟩ := hcov_1 i hlast; exact ⟨w, hw, Or.inr (hp2.symm ▸ hcw)⟩
  rw [← hK]
  exact card_le_transversalCoalitionNumber_of_fiber_coalition
    (linearCycleHypergraph_vertexSet r n) c hsurj hnot_vc p hcov

/-- For any `r`-uniform linear cycle hypergraph `H` of even length `n` with `2 ≤ r` and `4 ≤ n`,
the transversal coalition number satisfies `2 * r ≤ H.transversalCoalitionNumber`. -/
theorem theorem6_lower_bound_even {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hr : 2 ≤ r) (hn : 4 ≤ n) (heven : Even n) (hH : IsLinearCycleHypergraph H r n) :
    2 * r ≤ H.transversalCoalitionNumber := by
  obtain ⟨m_ev, hm_ev⟩ := heven
  rw [transversalCoalitionNumber_eq_linearCycleHypergraph hH]
  refine two_mul_le_of_alternating_spine hr hn (by omega)
    (linearCycleHypergraph_vertexSet r n) (linearCycleHypergraph_edgeSet r n)
    (linearCycleEdge_def r n) (fun _ ↦ rfl)
    (fun i hi ↦ finNext_val_of_lt (by omega)) (fun i ↦ ?_)
  by_cases hlast : i.1 = n - 1
  · rw [finNext_val_of_last hlast]; omega
  · rw [finNext_val_of_lt (by have := i.2; omega)]

/-- Every `2`-uniform linear cycle hypergraph `H` of even length `n ≥ 4` has transversal coalition
number `4`. -/
theorem theorem6_eq_of_r_eq_two_even {V : Type*} {H : Hypergraph V} {n : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hH : IsLinearCycleHypergraph H 2 n) :
    H.transversalCoalitionNumber = 4 := by
  have hlow : 4 ≤ H.transversalCoalitionNumber :=
    theorem6_lower_bound_even (by decide : 2 ≤ 2) hn heven hH
  have hV : V(H).Finite := finite_vertexSet_of_isLinearCycleHypergraph hH
  rw [isLinearCycleHypergraph_def] at hH
  obtain ⟨-, hu, e, -, hE, -, -, -, -⟩ := hH
  have hEne : E(H).Nonempty := by rw [hE]; exact ⟨e ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  exact le_antisymm (Hypergraph.transversalCoalitionNumber_le_four_of_two_uniform hu hEne hV) hlow

private lemma no_disjoint_vertexCovers_cycle_two_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {X Y : Set (Fin n ⊕ (Fin n × Fin 0))} (hdisj : Disjoint X Y)
    (hX : (linearCycleHypergraph 2 n).IsVertexCover X)
    (hY : (linearCycleHypergraph 2 n).IsVertexCover Y) : False := by
  have hstep : ∀ i : Fin n, Sum.inl (finNext i) ∈ X ↔ Sum.inl i ∉ X := fun i ↦ by
    constructor
    · intro hni hi
      obtain ⟨w, hwe, hwY⟩ := hY (linearCycleEdge 2 n i)
        ((linearCycleHypergraph_edgeSet 2 n) ▸ ⟨i, rfl⟩)
      rw [mem_linearCycleEdge_iff] at hwe
      rcases hwe with rfl | rfl | ⟨j, -⟩
      · exact Set.disjoint_left.mp hdisj hi hwY
      · exact Set.disjoint_left.mp hdisj hni hwY
      · exact Fin.elim0 j
    · intro hni
      obtain ⟨w, hwe, hwX⟩ := hX (linearCycleEdge 2 n i)
        ((linearCycleHypergraph_edgeSet 2 n) ▸ ⟨i, rfl⟩)
      rw [mem_linearCycleEdge_iff] at hwe
      rcases hwe with rfl | rfl | ⟨j, -⟩
      · exact absurd hwX hni
      · exact hwX
      · exact Fin.elim0 j
  let i₀ : Fin n := ⟨0, by omega⟩
  have hind : ∀ k : ℕ, ∀ hk : k < n,
      (Sum.inl (⟨k, hk⟩ : Fin n) ∈ X ↔ (k % 2 = 0 ↔ Sum.inl i₀ ∈ X)) := by
    intro k
    induction k with
    | zero => intro _; simp [i₀]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hs := hstep ⟨k, hk'⟩
      rw [show finNext ⟨k, hk'⟩ = ⟨k + 1, hk⟩ from Fin.ext (finNext_val_of_lt hk), ih hk'] at hs
      rcases (by omega : k % 2 = 0 ∧ (k + 1) % 2 = 1 ∨ k % 2 ≠ 0 ∧ (k + 1) % 2 = 0) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, Nat.one_ne_zero, false_iff] at hs ⊢; tauto
      · simp only [h1, h2, false_iff, true_iff] at hs ⊢; tauto
  obtain ⟨m, rfl⟩ := hodd
  have hlast_lt : 2 * m < 2 * m + 1 := by omega
  have h1 := hind (2 * m) hlast_lt
  rw [show (2 * m) % 2 = 0 by omega] at h1
  have h2 := hstep ⟨2 * m, hlast_lt⟩
  rw [show finNext (⟨2 * m, hlast_lt⟩ : Fin (2 * m + 1)) = i₀ from
    Fin.ext (finNext_val_of_last rfl)] at h2
  tauto

private lemma no_three_coalition_partners_of_two_uniform {W : Type*} {H : Hypergraph W}
    (hu : H.IsUniform 2) {A B₁ B₂ B₃ : Set W}
    (hd₁₂ : Disjoint B₁ B₂) (hd₁₃ : Disjoint B₁ B₃) (hd₂₃ : Disjoint B₂ B₃)
    (h₁ : H.IsTransversalCoalition A B₁)
    (h₂ : H.IsTransversalCoalition A B₂)
    (h₃ : H.IsTransversalCoalition A B₃) : False := by
  have hncov := h₁.not_isVertexCover_left
  rw [Hypergraph.isVertexCover_iff] at hncov
  push Not at hncov
  obtain ⟨e, he, hemp⟩ := hncov
  have hnotA : ∀ x ∈ e, x ∉ A := fun x hxe hxA ↦ by
    have hm : x ∈ e ∩ A := ⟨hxe, hxA⟩
    rw [hemp] at hm; exact hm
  obtain ⟨x₁, hx₁e, hx₁AB⟩ := h₁.isVertexCover_union e he
  have hx₁B : x₁ ∈ B₁ := hx₁AB.resolve_left (hnotA x₁ hx₁e)
  obtain ⟨x₂, hx₂e, hx₂AB⟩ := h₂.isVertexCover_union e he
  have hx₂B : x₂ ∈ B₂ := hx₂AB.resolve_left (hnotA x₂ hx₂e)
  obtain ⟨x₃, hx₃e, hx₃AB⟩ := h₃.isVertexCover_union e he
  have hx₃B : x₃ ∈ B₃ := hx₃AB.resolve_left (hnotA x₃ hx₃e)
  have hne₁₂ : x₁ ≠ x₂ := fun h ↦ Set.disjoint_left.mp hd₁₂ hx₁B (h ▸ hx₂B)
  have hne₁₃ : x₁ ≠ x₃ := fun h ↦ Set.disjoint_left.mp hd₁₃ hx₁B (h ▸ hx₃B)
  have hne₂₃ : x₂ ≠ x₃ := fun h ↦ Set.disjoint_left.mp hd₂₃ hx₂B (h ▸ hx₃B)
  have hsub : ({x₁, x₂, x₃} : Set W) ⊆ e := by
    intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard3 : ({x₁, x₂, x₃} : Set W).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne₁₂, hne₁₃]), Set.ncard_pair hne₂₃]
  have hle := Set.ncard_le_ncard hsub (hu.finite_of_mem he)
  rw [hcard3, hu.ncard_eq he] at hle
  omega

private lemma fin_four_fourth_choice (b c d j : Fin 4)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hjc : j ≠ c) (hjd : j ≠ d) : j = 0 ∨ j = b := by
  simp only [Fin.ext_iff, Fin.val_zero] at *
  omega

private lemma matching_of_deg_one_two_fin_four {R : Fin 4 → Fin 4 → Prop}
    (hirr : ∀ i, ¬ R i i) (hsym : ∀ i j, R i j → R j i) (hdeg : ∀ i, ∃ j, R i j)
    (hno3 : ∀ i j₁ j₂ j₃, j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ → ¬ (R i j₁ ∧ R i j₂ ∧ R i j₃)) :
    (R 0 1 ∧ R 2 3) ∨ (R 0 2 ∧ R 1 3) ∨ (R 0 3 ∧ R 1 2) := by
  have hex : ∀ i : Fin 4, R i 0 ∨ R i 1 ∨ R i 2 ∨ R i 3 := fun i ↦ by
    obtain ⟨j, hj⟩ := hdeg i
    rcases (by have := j.2; omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) with h | h | h | h
    · exact Or.inl ((Fin.ext h : j = 0) ▸ hj)
    · exact Or.inr (Or.inl ((Fin.ext h : j = 1) ▸ hj))
    · exact Or.inr (Or.inr (Or.inl ((Fin.ext h : j = 2) ▸ hj)))
    · exact Or.inr (Or.inr (Or.inr ((Fin.ext h : j = 3) ▸ hj)))
  have hstep : ∀ (b c d : Fin 4), b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c → b ≠ d → c ≠ d →
      R 0 b → (R 0 b ∧ R c d) ∨ (R 0 c ∧ R b d) ∨ (R 0 d ∧ R b c) := by
    intro b c d hb0 hc0 hd0 hbc hbd hcd h0b
    by_cases hrcd : R c d
    · exact Or.inl ⟨h0b, hrcd⟩
    · have hrc : R c 0 ∨ R c b := by
        obtain ⟨j, hj⟩ := hdeg c
        rcases fin_four_fourth_choice b c d j hb0 hc0 hd0 hbc hbd hcd
            (fun h ↦ hirr c (h ▸ hj)) (fun h ↦ hrcd (h ▸ hj)) with rfl | rfl
        · exact Or.inl hj
        · exact Or.inr hj
      have hrd : R d 0 ∨ R d b := by
        obtain ⟨j, hj⟩ := hdeg d
        rcases fin_four_fourth_choice b c d j hb0 hc0 hd0 hbc hbd hcd
            (fun h ↦ hrcd (hsym d c (h ▸ hj))) (fun h ↦ hirr d (h ▸ hj)) with rfl | rfl
        · exact Or.inl hj
        · exact Or.inr hj
      rcases hrc with hrc0 | hrcb <;> rcases hrd with hrd0 | hrdb
      · exact absurd ⟨h0b, hsym c 0 hrc0, hsym d 0 hrd0⟩ (hno3 0 b c d hbc hbd hcd)
      · exact Or.inr (Or.inl ⟨hsym c 0 hrc0, hsym d b hrdb⟩)
      · exact Or.inr (Or.inr ⟨hsym d 0 hrd0, hsym c b hrcb⟩)
      · exact absurd ⟨hsym 0 b h0b, hsym c b hrcb, hsym d b hrdb⟩
          (hno3 b 0 c d hc0.symm hd0.symm hcd)
  rcases hex 0 with h00 | h01 | h02 | h03
  · exact absurd h00 (hirr 0)
  · exact hstep 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01
  · rcases hstep 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02
      with h | ⟨h1, h2⟩ | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h.1, hsym 2 1 h.2⟩)
  · rcases hstep 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03
      with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨h1, hsym 3 2 h2⟩
    · exact Or.inr (Or.inl ⟨h1, hsym 3 1 h2⟩)

/-- Every `2`-uniform linear cycle hypergraph `H` of odd length `n ≥ 3` has transversal coalition
number `3`. -/
theorem theorem6_eq_of_r_eq_two_odd {V : Type*} {H : Hypergraph V} {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hH : IsLinearCycleHypergraph H 2 n) :
    H.transversalCoalitionNumber = 3 := by
  rw [transversalCoalitionNumber_eq_linearCycleHypergraph hH]
  let W := Fin n ⊕ (Fin n × Fin (2 - 2))
  set H₀ : Hypergraph W := linearCycleHypergraph 2 n
  have hH₀ : IsLinearCycleHypergraph H₀ 2 n :=
    isLinearCycleHypergraph_linearCycleHypergraph (by decide) hn
  have hlow : 3 ≤ H₀.transversalCoalitionNumber :=
    theorem6_lower_bound_odd (by decide) hn hodd hH₀
  have hu₀ : H₀.IsUniform 2 := ((isLinearCycleHypergraph_def H₀ 2 n).mp hH₀).2.1
  have hEne₀ : E(H₀).Nonempty := by
    rw [linearCycleHypergraph_edgeSet]
    exact ⟨linearCycleEdge 2 n ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  have hle4 : H₀.transversalCoalitionNumber ≤ 4 :=
    Hypergraph.transversalCoalitionNumber_le_four_of_two_uniform hu₀ hEne₀ (Set.toFinite _)
  suffices hne4 : H₀.transversalCoalitionNumber ≠ 4 by omega
  intro h4
  classical
  have hex : ∃ π : Finpartition (Finset.univ : Finset W),
      H₀.IsTransversalCoalitionPartition π := by
    by_contra hno
    have hemp : {k : ℕ | ∃ (s : Finset W) (π : Finpartition s),
        H₀.IsTransversalCoalitionPartition π ∧ π.parts.card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s π hπ _
      have hs : s = Finset.univ := Finset.coe_injective
        (hπ.vertexSet_eq.trans ((linearCycleHypergraph_vertexSet 2 n).trans Finset.coe_univ.symm))
      subst hs; exact hno ⟨π, hπ⟩
    rw [Hypergraph.transversalCoalitionNumber_def, hemp, csSup_empty, Nat.bot_eq_zero] at h4
    omega
  obtain ⟨π, hπ, hπcard⟩ := Hypergraph.exists_isTransversalCoalitionPartition_card_eq hex
  rw [h4] at hπcard
  have hno_sing_vc : ∀ w : W, ¬ H₀.IsVertexCover ({w} : Set W) := by
    rintro (k | ⟨_, j⟩) hvc
    · obtain ⟨y, hye, hyw⟩ := hvc (linearCycleEdge 2 n (finNext k))
        ((linearCycleHypergraph_edgeSet 2 n) ▸ ⟨finNext k, rfl⟩)
      rw [Set.mem_singleton_iff] at hyw; subst hyw
      rw [mem_linearCycleEdge_iff] at hye
      rcases hye with h | h | ⟨j, -⟩
      · exact finNext_ne_self' (by omega) k (Sum.inl.inj h).symm
      · have hv := congrArg Fin.val (Sum.inl.inj h)
        rw [finNext_val, finNext_val, Nat.mod_add_mod, Nat.add_assoc] at hv
        rcases Nat.lt_or_ge (k.1 + 2) n with hk | hk
        · rw [Nat.mod_eq_of_lt hk] at hv; omega
        · rw [Nat.mod_eq_sub_mod hk, Nat.mod_eq_of_lt (by have := k.2; omega)] at hv; omega
      · exact Fin.elim0 j
    · exact Fin.elim0 j
  have hno_vc_parts : ∀ A ∈ π.parts, ¬ H₀.IsVertexCover (A : Set W) := fun A hA hAc ↦ by
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (hπ.card_eq_one_of_isVertexCover hA hAc)
    exact hno_sing_vc w (by simpa using hAc)
  let eqP : Fin 4 ≃ π.parts := (Fintype.equivFinOfCardEq (by simp [hπcard])).symm
  let P : Fin 4 → Set W := fun a ↦ ((eqP a).1 : Set W)
  have hP_disj : ∀ a b : Fin 4, a ≠ b → Disjoint (P a) (P b) := fun a b hab ↦
    Finset.disjoint_coe.mpr (π.disjoint (eqP a).2 (eqP b).2 fun h ↦
      hab (eqP.injective (Subtype.ext h)))
  let R : Fin 4 → Fin 4 → Prop := fun a b ↦ H₀.IsTransversalCoalition (P a) (P b)
  have hmatch := matching_of_deg_one_two_fin_four (R := R)
    (fun _ h ↦ h.ne rfl) (fun _ _ h ↦ h.symm)
    (fun a ↦ by
      obtain ⟨B, hB, hAB⟩ := hπ.exists_isTransversalCoalition (eqP a).2
        (hno_vc_parts (eqP a).1 (eqP a).2)
      refine ⟨eqP.symm ⟨B, hB⟩, ?_⟩
      dsimp [R, P]; rwa [congrArg Subtype.val (eqP.apply_symm_apply ⟨B, hB⟩)])
    (fun _ j₁ j₂ j₃ h₁₂ h₁₃ h₂₃ ⟨h₁, h₂, h₃⟩ ↦
      no_three_coalition_partners_of_two_uniform hu₀
        (hP_disj j₁ j₂ h₁₂) (hP_disj j₁ j₃ h₁₃) (hP_disj j₂ j₃ h₂₃) h₁ h₂ h₃)
  have hkill : ∀ a₁ b₁ a₂ b₂ : Fin 4,
      a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ → R a₁ b₁ → R a₂ b₂ → False :=
    fun a₁ b₁ a₂ b₂ haa hab hba hbb hr₁ hr₂ ↦
      no_disjoint_vertexCovers_cycle_two_odd hn hodd
        (Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_right.mpr ⟨hP_disj a₁ a₂ haa, hP_disj a₁ b₂ hab⟩,
           Set.disjoint_union_right.mpr ⟨hP_disj b₁ a₂ hba, hP_disj b₁ b₂ hbb⟩⟩)
        hr₁.isVertexCover_union hr₂.isVertexCover_union
  rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hkill 0 1 2 3 (by decide) (by decide) (by decide) (by decide) h1 h2
  · exact hkill 0 2 1 3 (by decide) (by decide) (by decide) (by decide) h1 h2
  · exact hkill 0 3 1 2 (by decide) (by decide) (by decide) (by decide) h1 h2

/-- Every `3`-uniform linear cycle hypergraph `H` of length `n ≥ 3` has transversal coalition
number `6`. -/
theorem theorem6_eq_of_r_eq_three {V : Type*} {H : Hypergraph V} {n : ℕ}
    (hn : 3 ≤ n) (hH : IsLinearCycleHypergraph H 3 n) :
    H.transversalCoalitionNumber = 6 := by
  have hlow : 6 ≤ H.transversalCoalitionNumber := by
    rcases Nat.even_or_odd n with heven | hodd
    · have hn4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
      exact theorem6_lower_bound_even (by decide : 2 ≤ 3) hn4 heven hH
    · exact theorem6_lower_bound_odd (by decide : 2 ≤ 3) hn hodd hH
  have hV : V(H).Finite := finite_vertexSet_of_isLinearCycleHypergraph hH
  rw [isLinearCycleHypergraph_def] at hH
  obtain ⟨-, hu, e, -, hE, -, -, -, -⟩ := hH
  have hEne : E(H).Nonempty := by rw [hE]; exact ⟨e ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  exact le_antisymm (Hypergraph.transversalCoalitionNumber_le_six_of_three_uniform hu hEne hV) hlow

/-- Every `r`-uniform linear `3`-cycle hypergraph `H` (`2 ≤ r`) has transversal coalition number
`3 * (r - 1)` (equal to `|V(H)|`). -/
theorem theorem6_eq_of_n_eq_three {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hH : IsLinearCycleHypergraph H r 3) :
    H.transversalCoalitionNumber = 3 * (r - 1) := by
  rw [transversalCoalitionNumber_eq_linearCycleHypergraph hH]
  have hlow : 3 * (r - 1) ≤ (linearCycleHypergraph r 3).transversalCoalitionNumber :=
    theorem6_lower_bound_odd hr (by decide) (by decide)
      (isLinearCycleHypergraph_linearCycleHypergraph hr (by decide))
  have hup : (linearCycleHypergraph r 3).transversalCoalitionNumber ≤ 3 * (r - 1) := by
    refine (Hypergraph.transversalCoalitionNumber_le_order (Set.toFinite _)).trans_eq ?_
    rw [Hypergraph.order_def, linearCycleHypergraph_vertexSet, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  exact le_antisymm hup hlow

/-- For every `r ≥ 4`, the canonical `r`-uniform linear `4`-cycle `linearCycleHypergraph r 4` has
`3 * r - 3 ≤ (linearCycleHypergraph r 4).transversalCoalitionNumber` (exceeding `2 * r`). -/
theorem theorem6_counterexample_C4 {r : ℕ} (hr : 4 ≤ r) :
    3 * r - 3 ≤ (linearCycleHypergraph r 4).transversalCoalitionNumber := by
  let W := Fin 4 ⊕ (Fin 4 × Fin (r - 2))
  let K := Fin 3 ⊕ (Fin 3 × Fin (r - 2))
  have hK : Fintype.card K = 3 * r - 3 := by
    simp only [K, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let c : W → K
    | Sum.inl s => if s.1 ≤ 1 then Sum.inl 0 else if s.1 = 2 then Sum.inl 1 else Sum.inl 2
    | Sum.inr (i, j) =>
      if i.1 = 0 then if j.1 = 0 then Sum.inl 1 else if j.1 = 1 then Sum.inl 2 else Sum.inl 0
      else Sum.inr (⟨i.1 - 1, by have := i.2; omega⟩, j)
  let p : K → K
    | Sum.inl m => if m = 0 then Sum.inl 1 else Sum.inl 0
    | Sum.inr (m, _) => if m = 0 then Sum.inl 2 else if m = 1 then Sum.inl 0 else Sum.inl 1
  have hfn0 : finNext (0 : Fin 4) = 1 := Fin.ext (by simp)
  have hfn1 : finNext (1 : Fin 4) = 2 := Fin.ext (by simp)
  have hfn2 : finNext (2 : Fin 4) = 3 := Fin.ext (by simp)
  have hfn3 : finNext (3 : Fin 4) = 0 := Fin.ext (by simp)
  have hsurj : Function.Surjective c := by
    rintro (m | ⟨m, j⟩)
    · rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2) with hm | hm | hm
      · exact ⟨Sum.inl 0, congrArg Sum.inl (Fin.ext (by simp [hm]))⟩
      · exact ⟨Sum.inl 2, congrArg Sum.inl (Fin.ext (by simp [hm]))⟩
      · exact ⟨Sum.inl 3, congrArg Sum.inl (Fin.ext (by simp [hm]))⟩
    · exact ⟨Sum.inr (⟨m.1 + 1, by have := m.2; omega⟩, j), by simp [c]⟩
  have hnot_vc : ∀ k : K, ∃ e ∈ E(linearCycleHypergraph r 4), ∀ w ∈ e, c w ≠ k := by
    rintro (m | ⟨m, j⟩)
    · rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2) with hm | hm | hm
      · have hm' : m = 0 := Fin.ext hm; subst hm'
        refine ⟨linearCycleEdge r 4 2, (linearCycleHypergraph_edgeSet r 4) ▸ ⟨2, rfl⟩, ?_⟩
        intro w hw; rw [mem_linearCycleEdge_iff] at hw
        rcases hw with rfl | rfl | ⟨_, rfl⟩ <;> simp [K, c, hfn2]
      · have hm' : m = 1 := Fin.ext hm; subst hm'
        refine ⟨linearCycleEdge r 4 3, (linearCycleHypergraph_edgeSet r 4) ▸ ⟨3, rfl⟩, ?_⟩
        intro w hw; rw [mem_linearCycleEdge_iff] at hw
        rcases hw with rfl | rfl | ⟨_, rfl⟩ <;> simp [K, c, hfn3]
      · have hm' : m = 2 := Fin.ext hm; subst hm'
        refine ⟨linearCycleEdge r 4 1, (linearCycleHypergraph_edgeSet r 4) ▸ ⟨1, rfl⟩, ?_⟩
        intro w hw; rw [mem_linearCycleEdge_iff] at hw
        rcases hw with rfl | rfl | ⟨_, rfl⟩ <;> simp [K, c, hfn1]
    · refine ⟨linearCycleEdge r 4 0, (linearCycleHypergraph_edgeSet r 4) ▸ ⟨0, rfl⟩, ?_⟩
      intro w hw hcw; rw [mem_linearCycleEdge_iff] at hw
      rcases hw with rfl | rfl | ⟨k, rfl⟩
      · simp [c] at hcw
      · rw [hfn0] at hcw; simp [c] at hcw
      · by_cases hk0 : k.1 = 0 <;> by_cases hk1 : k.1 = 1 <;> simp [c, hk0, hk1] at hcw
  have hP0_cov : ∀ i : Fin 4, i ≠ 2 → ∃ w ∈ linearCycleEdge r 4 i, c w = Sum.inl 0 := fun i hi ↦ by
    rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
    · exact (Fin.ext h : i = 0) ▸ ⟨Sum.inl 0, mem_linearCycleEdge_iff.mpr (Or.inl rfl), rfl⟩
    · exact (Fin.ext h : i = 1) ▸ ⟨Sum.inl 1, mem_linearCycleEdge_iff.mpr (Or.inl rfl), rfl⟩
    · exact absurd (Fin.ext h) hi
    · exact (Fin.ext h : i = 3) ▸ ⟨Sum.inl 0,
        mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl (congrArg Sum.inl hfn3.symm))), rfl⟩
  have hP1_cov : ∀ i : Fin 4, i ≠ 3 → ∃ w ∈ linearCycleEdge r 4 i, c w = Sum.inl 1 := fun i hi ↦ by
    rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
    · exact (Fin.ext h : i = 0) ▸ ⟨Sum.inr (0, ⟨0, by omega⟩),
        mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)), rfl⟩
    · exact (Fin.ext h : i = 1) ▸ ⟨Sum.inl 2,
        mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl (congrArg Sum.inl hfn1.symm))), rfl⟩
    · exact (Fin.ext h : i = 2) ▸ ⟨Sum.inl 2, mem_linearCycleEdge_iff.mpr (Or.inl rfl), rfl⟩
    · exact absurd (Fin.ext h) hi
  have hP2_cov : ∀ i : Fin 4, i ≠ 1 → ∃ w ∈ linearCycleEdge r 4 i, c w = Sum.inl 2 := fun i hi ↦ by
    rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
    · exact (Fin.ext h : i = 0) ▸ ⟨Sum.inr (0, ⟨1, by omega⟩),
        mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨⟨1, by omega⟩, rfl⟩)), rfl⟩
    · exact absurd (Fin.ext h) hi
    · exact (Fin.ext h : i = 2) ▸ ⟨Sum.inl 3,
        mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl (congrArg Sum.inl hfn2.symm))), rfl⟩
    · exact (Fin.ext h : i = 3) ▸ ⟨Sum.inl 3, mem_linearCycleEdge_iff.mpr (Or.inl rfl), rfl⟩
  have hcov : ∀ k : K, ∀ e ∈ E(linearCycleHypergraph r 4), ∃ w ∈ e, c w = k ∨ c w = p k := by
    intro k e he; rw [linearCycleHypergraph_edgeSet] at he; obtain ⟨i, rfl⟩ := he
    rcases k with m | ⟨m, j⟩ <;>
      rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2) with hm | hm | hm
    · have hm' : m = 0 := Fin.ext hm; subst hm'
      by_cases hi2 : i = 2
      · subst hi2; obtain ⟨w, hw, hcw⟩ := hP1_cov 2 (by decide); exact ⟨w, hw, Or.inr hcw⟩
      · obtain ⟨w, hw, hcw⟩ := hP0_cov i hi2; exact ⟨w, hw, Or.inl hcw⟩
    · have hm' : m = 1 := Fin.ext hm; subst hm'
      by_cases hi3 : i = 3
      · subst hi3; obtain ⟨w, hw, hcw⟩ := hP0_cov 3 (by decide); exact ⟨w, hw, Or.inr hcw⟩
      · obtain ⟨w, hw, hcw⟩ := hP1_cov i hi3; exact ⟨w, hw, Or.inl hcw⟩
    · have hm' : m = 2 := Fin.ext hm; subst hm'
      by_cases hi1 : i = 1
      · subst hi1; obtain ⟨w, hw, hcw⟩ := hP0_cov 1 (by decide); exact ⟨w, hw, Or.inr hcw⟩
      · obtain ⟨w, hw, hcw⟩ := hP2_cov i hi1; exact ⟨w, hw, Or.inl hcw⟩
    · have hm' : m = 0 := Fin.ext hm; subst hm'
      by_cases hi1 : i = 1
      · exact hi1 ▸ ⟨Sum.inr (1, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl rfl⟩
      · obtain ⟨w, hw, hcw⟩ := hP2_cov i hi1; exact ⟨w, hw, Or.inr hcw⟩
    · have hm' : m = 1 := Fin.ext hm; subst hm'
      by_cases hi2 : i = 2
      · exact hi2 ▸ ⟨Sum.inr (2, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl rfl⟩
      · obtain ⟨w, hw, hcw⟩ := hP0_cov i hi2; exact ⟨w, hw, Or.inr hcw⟩
    · have hm' : m = 2 := Fin.ext hm; subst hm'
      by_cases hi3 : i = 3
      · exact hi3 ▸ ⟨Sum.inr (3, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl rfl⟩
      · obtain ⟨w, hw, hcw⟩ := hP1_cov i hi3; exact ⟨w, hw, Or.inr hcw⟩
  rw [← hK]
  exact card_le_transversalCoalitionNumber_of_fiber_coalition
    (linearCycleHypergraph_vertexSet r 4) c hsurj hnot_vc p hcov

/-- The `4`-uniform linear `4`-cycle satisfies
`9 ≤ (linearCycleHypergraph 4 4).transversalCoalitionNumber`, refuting the value `2 * 4 = 8`. -/
theorem theorem6_counterexample_C4_r4 :
    9 ≤ (linearCycleHypergraph 4 4).transversalCoalitionNumber ∧
      (linearCycleHypergraph 4 4).transversalCoalitionNumber ≠ 8 := by
  have h : 9 ≤ (linearCycleHypergraph 4 4).transversalCoalitionNumber :=
    theorem6_counterexample_C4 (by decide : 4 ≤ 4)
  exact ⟨h, by omega⟩

private def c5R6Color : Fin 5 ⊕ (Fin 5 × Fin 4) → Fin 4 ⊕ (Fin 4 × Fin 3)
  | Sum.inl s =>
    if s.1 = 0 ∨ s.1 = 3 then Sum.inl 1
    else if s.1 = 1 then Sum.inl 2
    else Sum.inl 0
  | Sum.inr (i, j) =>
    if hi : i.1 < 4 then
      if j.1 = 0 then
        if i.1 = 3 then Sum.inl 2 else Sum.inl 3
      else Sum.inr (⟨i.1, hi⟩, ⟨j.1 - 1, by have := j.2; omega⟩)
    else
      if j.1 = 0 then Sum.inl 2 else if j.1 = 1 then Sum.inl 3 else Sum.inl 0

private lemma c5R6Color_inl_hit_decide :
    ∀ (m : Fin 4) (i : Fin 5),
      (c5R6Color (Sum.inl i) = Sum.inl m ∨
        c5R6Color (Sum.inl ⟨(i.1 + 1) % 5, by omega⟩) = Sum.inl m ∨
        ∃ j : Fin 4, c5R6Color (Sum.inr (i, j)) = Sum.inl m) ↔ i.1 ≠ m.1 := by
  decide

private lemma c5R6Color_inl_hit (m : Fin 4) (i : Fin 5) :
    (∃ w ∈ linearCycleEdge 6 5 i, c5R6Color w = Sum.inl m) ↔ i.1 ≠ m.1 := by
  rw [← c5R6Color_inl_hit_decide m i]
  have hfn : finNext i = ⟨(i.1 + 1) % 5, by omega⟩ := Fin.ext (finNext_val i)
  constructor
  · rintro ⟨w, hw, hcw⟩; rw [mem_linearCycleEdge_iff] at hw
    rcases hw with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inl hcw
    · exact Or.inr (Or.inl (hfn ▸ hcw))
    · exact Or.inr (Or.inr ⟨j, hcw⟩)
  · rintro (hcw | hcw | ⟨j, hcw⟩)
    · exact ⟨Sum.inl i, mem_linearCycleEdge_iff.mpr (Or.inl rfl), hcw⟩
    · exact ⟨Sum.inl (finNext i), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inl rfl)), hfn.symm ▸ hcw⟩
    · exact ⟨Sum.inr (i, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)), hcw⟩

/-- The `6`-uniform linear `5`-cycle satisfies
`16 ≤ (linearCycleHypergraph 6 5).transversalCoalitionNumber`, refuting the value
`3 * (6 - 1) = 15`. -/
theorem theorem6_counterexample_C5_r6 :
    16 ≤ (linearCycleHypergraph 6 5).transversalCoalitionNumber ∧
      (linearCycleHypergraph 6 5).transversalCoalitionNumber ≠ 15 := by
  suffices h16 : 16 ≤ (linearCycleHypergraph 6 5).transversalCoalitionNumber from ⟨h16, by omega⟩
  let K := Fin 4 ⊕ (Fin 4 × Fin 3)
  have hK : Fintype.card K = 16 := by decide
  let p : K → K
    | Sum.inl m => if m = 0 then Sum.inl 1 else Sum.inl 0
    | Sum.inr (m, _) => Sum.inl m
  have hsurj : Function.Surjective c5R6Color := by
    rintro (m | ⟨m, q⟩)
    · rcases (by have := m.2; omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 ∨ m.1 = 3) with h | h | h | h
      · exact ⟨Sum.inl 2, congrArg Sum.inl (Fin.ext (by simp [h]))⟩
      · exact ⟨Sum.inl 0, congrArg Sum.inl (Fin.ext (by simp [h]))⟩
      · exact ⟨Sum.inl 1, congrArg Sum.inl (Fin.ext (by simp [h]))⟩
      · exact ⟨Sum.inr (0, 0), congrArg Sum.inl (Fin.ext (by simp [h]))⟩
    · refine ⟨Sum.inr (⟨m.1, by have := m.2; omega⟩, ⟨q.1 + 1, by have := q.2; omega⟩), ?_⟩
      have hm4 : m.1 < 4 := m.2
      simp [c5R6Color, hm4]
  have hnot_vc : ∀ k : K, ∃ e ∈ E(linearCycleHypergraph 6 5), ∀ w ∈ e, c5R6Color w ≠ k := by
    rintro (m | ⟨m, q⟩)
    · let idx : Fin 5 := ⟨m.1, by have := m.2; omega⟩
      refine ⟨linearCycleEdge 6 5 idx, (linearCycleHypergraph_edgeSet 6 5) ▸ ⟨idx, rfl⟩, ?_⟩
      intro w hw hcw
      exact ((c5R6Color_inl_hit m idx).mp ⟨w, hw, hcw⟩) rfl
    · refine ⟨linearCycleEdge 6 5 4, (linearCycleHypergraph_edgeSet 6 5) ▸ ⟨4, rfl⟩, ?_⟩
      intro w hw hcw; rw [mem_linearCycleEdge_iff] at hw
      rcases hw with rfl | rfl | ⟨j, rfl⟩
      · simp [c5R6Color] at hcw
      · have hfn : finNext (4 : Fin 5) = 0 := Fin.ext (by simp)
        rw [hfn] at hcw; simp [c5R6Color] at hcw
      · by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;> simp [c5R6Color, hj0, hj1] at hcw
  have hcov : ∀ k : K, ∀ e ∈ E(linearCycleHypergraph 6 5),
      ∃ w ∈ e, c5R6Color w = k ∨ c5R6Color w = p k := by
    intro k e he; rw [linearCycleHypergraph_edgeSet] at he; obtain ⟨i, rfl⟩ := he
    rcases k with m | ⟨m, q⟩
    · by_cases him : i.1 = m.1
      · let m' : Fin 4 := if m = 0 then 1 else 0
        have hp_eq : p (Sum.inl m) = Sum.inl m' := by dsimp [p, m']; split_ifs <;> rfl
        have hne : i.1 ≠ m'.1 := by
          dsimp [m']; split_ifs with hm0
          · subst hm0; simp [him]
          · have : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h); simp [him, this]
        obtain ⟨w, hw, hcw⟩ := (c5R6Color_inl_hit m' i).mpr hne
        exact ⟨w, hw, Or.inr (hp_eq ▸ hcw)⟩
      · obtain ⟨w, hw, hcw⟩ := (c5R6Color_inl_hit m i).mpr him
        exact ⟨w, hw, Or.inl hcw⟩
    · by_cases him : i.1 = m.1
      · let j : Fin 4 := ⟨q.1 + 1, by have := q.2; omega⟩
        refine ⟨Sum.inr (i, j), mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩)),
          Or.inl ?_⟩
        have hi4 : i.1 < 4 := by have := m.2; omega
        have hj0 : j.1 ≠ 0 := by dsimp [j]; omega
        simp only [c5R6Color, hi4, ↓reduceDIte, hj0, ↓reduceIte]
        congr 1
        exact Prod.ext (Fin.ext him) (Fin.ext (by simp [j]))
      · obtain ⟨w, hw, hcw⟩ := (c5R6Color_inl_hit m i).mpr him
        exact ⟨w, hw, Or.inr hcw⟩
  rw [← hK]
  exact card_le_transversalCoalitionNumber_of_fiber_coalition
    (linearCycleHypergraph_vertexSet 6 5) c5R6Color hsurj hnot_vc p hcov

end LinearCycles

end Papers.arxiv_2603_00664

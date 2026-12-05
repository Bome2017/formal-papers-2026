module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Admissibility
import PaperLib.Combinatorics.SimpleGraph.PathPacking
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum

/-!
# Planar Edge Bounds, 5-Degeneracy, Bounded Expansion, and Dvořák Admissibility

This module formalizes the planar density, degeneracy, bounded expansion, and shallow-minor
admissibility bounds needed for Section 4.4 of Yi-Jun Chang, Yi-Xuan Lee, and Meng-Tsung Tsai,
*"Local Certification of Vertex and Edge Connectivity"* (`arXiv:2607.13677`, `main.tex:804-815`,
`main.tex:1256`), unconditionally under standard Lean axioms:

1. **Planar edge bound, 5-degeneracy, and bounded expansion**:
   - `planar_edge_bound_add_six`: every finite Wagner-planar graph with `|V| ≥ 3` satisfies
     `|E| + 6 ≤ 3|V|` (via `PlanarTwoSum` + Euler's formula `PlanarMap.dartEulerChar_eq_two`).
   - `planar_isDegenerate_five` and `not_isVertexConnected_six_of_isWagnerPlanar`.
   - `hasBoundedExpansion_isWagnerPlanar`: planar graphs form a class of bounded expansion.
2. **Dvořák admissibility bound**:
   - `admissibility_le_of_shallowMinor_bound`: bounded `r`-shallow minor edge density implies
     bounded `G.admissibility r`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Planar Edge Bound, 5-Degeneracy, and Bounded Expansion -/

section PlanarEdgeBound

variable {V : Type*}

/-- Helper: in a finite `2`-vertex-connected planar map, every vertex has an incident dart. -/
private lemma exists_dart_fst_eq_of_twoConnected [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (v : V) : ∃ d : G.Dart, d.fst = v := by
  obtain ⟨w, _, hvw⟩ := h2.exists_adj_compl_of_two v v
  exact ⟨⟨(v, w), hvw⟩, rfl⟩

/-- Helper: in a finite `2`-vertex-connected planar map `M`, `|E| + 6 ≤ 3|V|`. -/
private lemma planarMap_edge_bound_of_twoConnected [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Finite G.Dart := M.finite_dart
  have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have _ : Finite (Face M) := finite_face M
  have _ : Fintype (Face M) := Fintype.ofFinite (Face M)
  -- 1. `orbitCount M.rot = Nat.card V` via `⟦d⟧ ↦ d.fst`.
  have hrot_count : TauCeti.orbitCount M.rot = Nat.card V := by
    rw [TauCeti.orbitCount_def]
    let f : Quotient (Equiv.Perm.SameCycle.setoid M.rot) → V :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ hsc ↦ by
        obtain ⟨k, rfl⟩ := hsc
        induction k with
        | zero => simp
        | succ n ih =>
          rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
            Equiv.Perm.mul_apply, M.rot_fst, ih]
        | pred n ih =>
          have h1 : ((M.rot ^ (-(n : ℤ) - 1)) d₁).fst = ((M.rot ^ (-(n : ℤ))) d₁).fst := by
            have := M.rot_fst ((M.rot ^ (-(n : ℤ) - 1)) d₁)
            have h2' : M.rot ((M.rot ^ (-(n : ℤ) - 1)) d₁) = (M.rot ^ (-(n : ℤ))) d₁ := by
              rw [← Equiv.Perm.mul_apply, show M.rot * M.rot ^ (-(n : ℤ) - 1) =
                M.rot ^ ((1 : ℤ) + (-(n : ℤ) - 1)) by rw [zpow_add, zpow_one]]
              congr 2; omega
            rw [h2'] at this
            exact this.symm
          exact ih.trans h1.symm
    have hf_bij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun v ↦ ?_⟩
      · refine Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦ ?_) hq
        exact Quotient.sound (M.sameCycle_of_fst_eq d₁ d₂ h)
      · obtain ⟨d, rfl⟩ := exists_dart_fst_eq_of_twoConnected h2 v
        exact ⟨Quotient.mk _ d, rfl⟩
    exact Nat.card_eq_of_bijective f hf_bij
  -- 2. `orbitCount G.dartSymmPerm = G.edgeSet.ncard` via `⟦d⟧ ↦ ⟨d.edge, d.edge_mem⟩`.
  have hsymm_count : TauCeti.orbitCount G.dartSymmPerm = G.edgeSet.ncard := by
    rw [TauCeti.orbitCount_def, ← Nat.card_coe_set_eq]
    let f : Quotient (Equiv.Perm.SameCycle.setoid G.dartSymmPerm) → G.edgeSet :=
      Quotient.lift (fun d : G.Dart ↦ ⟨d.edge, d.edge_mem⟩) fun d₁ d₂ hsc ↦ by
        obtain ⟨k, rfl⟩ := hsc
        apply Subtype.ext
        have hinv : G.dartSymmPerm ^ (2 : ℤ) = 1 :=
          Equiv.Perm.ext fun d ↦ by
            rw [zpow_two, Equiv.Perm.mul_apply, G.dartSymmPerm_apply, G.dartSymmPerm_apply,
              SimpleGraph.Dart.symm_symm, Equiv.Perm.one_apply]
        have hmod : G.dartSymmPerm ^ k = 1 ∨ G.dartSymmPerm ^ k = G.dartSymmPerm := by
          rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · left
            rw [show m + m = 2 * m by omega, zpow_mul, hinv, one_zpow]
          · right
            rw [zpow_add, zpow_mul, hinv, one_zpow, one_mul, zpow_one]
        rcases hmod with h | h
        · simp [h]
        · simp [h, G.dartSymmPerm_apply]
    have hf_bij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · refine Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦ ?_) hq
        have hedge : d₁.edge = d₂.edge := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have heq : d₁ = d₂ := SimpleGraph.Dart.ext d₁ d₂ (Prod.ext h1 h2')
          subst heq; exact Quotient.sound (Equiv.Perm.SameCycle.refl _ _)
        · have heq : d₁.symm = d₂ := SimpleGraph.Dart.ext d₁.symm d₂ (Prod.ext h2' h1)
          exact Quotient.sound ⟨1, by simp [G.dartSymmPerm_apply, heq]⟩
      · induction e using Sym2.ind with | _ u v =>
        exact ⟨Quotient.mk _ ⟨(u, v), he⟩, Subtype.ext rfl⟩
    exact Nat.card_eq_of_bijective f hf_bij
  -- 3. `Fintype.card G.Dart = 2 * G.edgeSet.ncard`.
  have hdart_card : Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
    have _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hfib : ∀ e : G.edgeSet,
        (Finset.univ.filter fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e).card = 2 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), he⟩
      have hset : (Finset.univ.filter fun d : G.Dart ↦
          (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = ⟨s(u, v), he⟩) = {d₀, d₀.symm} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hedge
          rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · exact Or.inl (SimpleGraph.Dart.ext d d₀ (Prod.ext h1 h2'))
          · exact Or.inr (SimpleGraph.Dart.ext d d₀.symm (Prod.ext h1 h2'))
        · rintro (rfl | rfl)
          · rfl
          · exact Sym2.eq_swap
      rw [hset, Finset.card_pair d₀.symm_ne.symm]
    rw [Finset.card_univ] at h1
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
    rw [h1, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  -- 4. Every face fiber has size `≥ 3`, so `3 * orbitCount M.facePerm ≤ Fintype.card G.Dart`.
  have hface_bound : 3 * TauCeti.orbitCount M.facePerm ≤ Fintype.card G.Dart := by
    have hfc : TauCeti.orbitCount M.facePerm = Fintype.card (Face M) := by
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    rw [hfc]
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := faceOf M) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at h1
    have hge3 : ∀ f : Face M, 3 ≤ (Finset.univ.filter fun d : G.Dart ↦ faceOf M d = f).card := by
      intro f
      obtain ⟨d, rfl⟩ := faceOf_surjective M f
      let d₁ := M.facePerm d
      let d₂ := M.facePerm d₁
      have hdisj := M.facePerm_disjoint_of_fst_eq h2 (v := d.fst) (e := d) rfl
      have hne01 : d ≠ d₁ := fun h ↦ hdisj.1 (congrArg (fun q : G.Dart ↦ q.fst) h.symm)
      have hne02 : d ≠ d₂ := fun h ↦ hdisj.2 (by
        have := congrArg (fun q : G.Dart ↦ q.fst) h.symm
        rwa [M.facePerm_fst d₁] at this)
      have hne12 : d₁ ≠ d₂ := fun h ↦ hne01 (M.facePerm.injective h)
      have hsub : ({d, d₁, d₂} : Finset G.Dart) ⊆
          Finset.univ.filter fun e : G.Dart ↦ faceOf M e = faceOf M d := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he with rfl | rfl | rfl
        · rfl
        · exact faceOf_facePerm M d
        · exact (faceOf_facePerm M d₁).trans (faceOf_facePerm M d)
      have hcard3 : ({d, d₁, d₂} : Finset G.Dart).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
        simp [hne01, hne02]
      exact hcard3 ▸ Finset.card_le_card hsub
    calc 3 * Fintype.card (Face M)
        = ∑ _f : Face M, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ f : Face M, (Finset.univ.filter fun d : G.Dart ↦ faceOf M d = f).card :=
          Finset.sum_le_sum fun f _ ↦ hge3 f
      _ = Fintype.card G.Dart := h1.symm
  -- 5. Combine with Euler's formula `V + E + F - 2E = 2`.
  have heuler := M.dartEulerChar_eq_two
  rw [dartEulerChar_eq_sum_sub_card_mul_right, ← PlanarMap.facePerm_def,
    hrot_count, hsymm_count, hdart_card] at heuler
  omega

/-- Helper: edge count of any graph on `≤ 2` vertices. -/
private lemma edgeSet_ncard_le_of_card_le_two [Finite V] (G : SimpleGraph V) :
    (Nat.card V ≤ 1 → G.edgeSet.ncard = 0) ∧
    (Nat.card V = 2 → G.edgeSet.ncard ≤ 1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro h1
    have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp
      (by rwa [← Nat.card_eq_fintype_card])
    have hemp : G.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hadj; exact hadj.ne (Subsingleton.elim u v)
    simp [hemp]
  · intro h2
    have hcard : (Finset.univ : Finset V).card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h2
    obtain ⟨u, v, _, huniv⟩ := Finset.card_eq_two.mp hcard
    have hsub : G.edgeSet ⊆ {s(u, v)} := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      have ha : a = u ∨ a = v := by
        have := Finset.mem_univ a; rw [huniv] at this; simpa using this
      have hb : b = u ∨ b = v := by
        have := Finset.mem_univ b; rw [huniv] at this; simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (he.ne rfl).elim
      · exact Set.mem_singleton _
      · exact Set.mem_singleton_iff.mpr Sym2.eq_swap
      · exact (he.ne rfl).elim
    exact le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton _)) (by simp)

/-- **Euler edge bound for finite Wagner-planar graphs** (`main.tex:809-814`):
every finite Wagner-planar simple graph with `|V| ≥ 3` satisfies `|E| + 6 ≤ 3|V|`. -/
theorem planar_edge_bound_add_six [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h3 : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := by
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsWagnerPlanar → 3 ≤ n → H.edgeSet.ncard + 6 ≤ 3 * n from
    h (Nat.card V) G rfl hW h3
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ H hn hHW hn3
    classical
    by_cases h2 : H.IsVertexConnected 2
    · obtain ⟨H', hHH', _, hH'2, ⟨M⟩⟩ :=
        exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2 hHW
      have hsub : H.edgeSet ⊆ H'.edgeSet := SimpleGraph.edgeSet_mono hHH'
      have hle : H.edgeSet.ncard ≤ H'.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hbound := planarMap_edge_bound_of_twoConnected hH'2 M
      omega
    · have hcut : ∃ S : Set W, S.ncard ≤ 1 ∧ ¬ (H.induce Sᶜ).Preconnected := by
        rw [isVertexConnected_iff] at h2
        push Not at h2
        obtain ⟨S, hS_card, hS_disc⟩ := h2 (by
          rw [ENat.card_eq_coe_natCard, hn]; exact_mod_cast (by omega : 2 + 1 ≤ n))
        have hS_lt : S.ncard < 2 := by
          have hfin : S.Finite := Set.toFinite S
          rw [← hfin.cast_ncard_eq] at hS_card
          exact_mod_cast hS_card
        exact ⟨S, by omega, hS_disc⟩
      obtain ⟨S, hS_card, hS_disc⟩ := hcut
      have hSc_nonempty : (Sᶜ : Set W).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hSu : S = Set.univ := Set.compl_empty_iff.mp hemp
        have h1 : Nat.card W ≤ 1 := by simpa [hSu] using hS_card
        omega
      obtain ⟨x₀val, hx₀val⟩ := hSc_nonempty
      let x₀ : (Sᶜ : Set W) := ⟨x₀val, hx₀val⟩
      let C₀ : (H.induce Sᶜ).ConnectedComponent := (H.induce Sᶜ).connectedComponentMk x₀
      have hex_other : ∃ x : (Sᶜ : Set W), (H.induce Sᶜ).connectedComponentMk x ≠ C₀ := by
        by_contra hall; push Not at hall
        apply hS_disc
        intro x y
        exact ConnectedComponent.exact ((hall x).trans (hall y).symm)
      obtain ⟨x₁, hx₁⟩ := hex_other
      let A : Set W := S ∪ {w : W | ∃ h : w ∉ S, (H.induce Sᶜ).connectedComponentMk ⟨w, h⟩ = C₀}
      let B : Set W := S ∪ {w : W | ∃ h : w ∉ S, (H.induce Sᶜ).connectedComponentMk ⟨w, h⟩ ≠ C₀}
      have hAB_union : A ∪ B = Set.univ := by
        ext w; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq]
        by_cases hw : w ∈ S
        · exact Or.inl (Or.inl hw)
        · by_cases hc : (H.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = C₀
          · exact Or.inl (Or.inr ⟨hw, hc⟩)
          · exact Or.inr (Or.inr ⟨hw, hc⟩)
      have hAB_inter : A ∩ B = S := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, A, B]
        constructor
        · rintro ⟨h1 | ⟨_, hc1⟩, h2' | ⟨_, hc2⟩⟩ <;> try assumption
          exact (hc2 hc1).elim
        · intro hw; exact ⟨Or.inl hw, Or.inl hw⟩
      have hsum : A.ncard + B.ncard = n + S.ncard := by
        have h := Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B)
        rw [hAB_union, hAB_inter, Set.ncard_univ, hn] at h
        exact h.symm
      have hx₁_not_A : x₁.1 ∉ A := by
        rintro (hxS | ⟨_, hc⟩)
        · exact x₁.2 hxS
        · exact hx₁ hc
      have hx₀_not_B : x₀.1 ∉ B := by
        rintro (hxS | ⟨_, hc⟩)
        · exact x₀.2 hxS
        · exact hc rfl
      have hA_lt : A.ncard < n := by
        have hss : A ⊂ Set.univ := ⟨Set.subset_univ _, fun h ↦ hx₁_not_A (h (Set.mem_univ _))⟩
        simpa [Set.ncard_univ, hn] using Set.ncard_lt_ncard hss Set.finite_univ
      have hB_lt : B.ncard < n := by
        have hss : B ⊂ Set.univ := ⟨Set.subset_univ _, fun h ↦ hx₀_not_B (h (Set.mem_univ _))⟩
        simpa [Set.ncard_univ, hn] using Set.ncard_lt_ncard hss Set.finite_univ
      let embA : (H.induce A).edgeSet → H.edgeSet :=
        fun e ↦ ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ u v => exact he⟩
      let embB : (H.induce B).edgeSet → H.edgeSet :=
        fun e ↦ ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ u v => exact he⟩
      have hcover : (Set.univ : Set H.edgeSet) ⊆ Set.range embA ∪ Set.range embB := by
        rintro ⟨e, he⟩ _
        induction e using Sym2.ind with | _ u v =>
        by_cases hu : u ∈ S
        · by_cases hv : v ∈ S
          · exact Or.inl ⟨⟨s(⟨u, Or.inl hu⟩, ⟨v, Or.inl hv⟩), he⟩, Subtype.ext rfl⟩
          · by_cases hc : (H.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ = C₀
            · exact Or.inl ⟨⟨s(⟨u, Or.inl hu⟩, ⟨v, Or.inr ⟨hv, hc⟩⟩), he⟩, Subtype.ext rfl⟩
            · exact Or.inr ⟨⟨s(⟨u, Or.inl hu⟩, ⟨v, Or.inr ⟨hv, hc⟩⟩), he⟩, Subtype.ext rfl⟩
        · by_cases hv : v ∈ S
          · by_cases hc : (H.induce Sᶜ).connectedComponentMk ⟨u, hu⟩ = C₀
            · exact Or.inl ⟨⟨s(⟨u, Or.inr ⟨hu, hc⟩⟩, ⟨v, Or.inl hv⟩), he⟩, Subtype.ext rfl⟩
            · exact Or.inr ⟨⟨s(⟨u, Or.inr ⟨hu, hc⟩⟩, ⟨v, Or.inl hv⟩), he⟩, Subtype.ext rfl⟩
          · have hsame : (H.induce Sᶜ).connectedComponentMk ⟨u, hu⟩ =
                (H.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ :=
              ConnectedComponent.sound (Adj.reachable (G := H.induce Sᶜ) he)
            by_cases hc : (H.induce Sᶜ).connectedComponentMk ⟨u, hu⟩ = C₀
            · exact Or.inl ⟨⟨s(⟨u, Or.inr ⟨hu, hc⟩⟩, ⟨v, Or.inr ⟨hv, hsame.symm.trans hc⟩⟩), he⟩,
                Subtype.ext rfl⟩
            · exact Or.inr ⟨⟨s(⟨u, Or.inr ⟨hu, hc⟩⟩, ⟨v, Or.inr ⟨hv, hsame.symm ▸ hc⟩⟩), he⟩,
                Subtype.ext rfl⟩
      have hedge_le : H.edgeSet.ncard ≤
          (H.induce A).edgeSet.ncard + (H.induce B).edgeSet.ncard := by
        have h1 : (Set.univ : Set H.edgeSet).ncard ≤
            (Set.range embA).ncard + (Set.range embB).ncard :=
          le_trans (Set.ncard_le_ncard hcover (Set.toFinite _)) (Set.ncard_union_le _ _)
        rw [Set.ncard_univ, Nat.card_coe_set_eq] at h1
        have hA' : (Set.range embA).ncard ≤ (H.induce A).edgeSet.ncard := by
          rw [← Set.image_univ]
          exact le_trans (Set.ncard_image_le (Set.toFinite _))
            (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
        have hB' : (Set.range embB).ncard ≤ (H.induce B).edgeSet.ncard := by
          rw [← Set.image_univ]
          exact le_trans (Set.ncard_image_le (Set.toFinite _))
            (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
        omega
      have hA_W : (H.induce A).IsWagnerPlanar :=
        hHW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
      have hB_W : (H.induce B).IsWagnerPlanar :=
        hHW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
      have hA_card_eq : Nat.card A = A.ncard := Nat.card_coe_set_eq A
      have hB_card_eq : Nat.card B = B.ncard := Nat.card_coe_set_eq B
      have hA_bound : (A.ncard ≤ 1 → (H.induce A).edgeSet.ncard = 0) ∧
          (A.ncard = 2 → (H.induce A).edgeSet.ncard ≤ 1) ∧
          (3 ≤ A.ncard → (H.induce A).edgeSet.ncard + 6 ≤ 3 * A.ncard) :=
        ⟨fun h ↦ (edgeSet_ncard_le_of_card_le_two (H.induce A)).1 (hA_card_eq ▸ h),
         fun h ↦ (edgeSet_ncard_le_of_card_le_two (H.induce A)).2 (hA_card_eq ▸ h),
         fun h ↦ ih A.ncard hA_lt (H.induce A) hA_card_eq hA_W h⟩
      have hB_bound : (B.ncard ≤ 1 → (H.induce B).edgeSet.ncard = 0) ∧
          (B.ncard = 2 → (H.induce B).edgeSet.ncard ≤ 1) ∧
          (3 ≤ B.ncard → (H.induce B).edgeSet.ncard + 6 ≤ 3 * B.ncard) :=
        ⟨fun h ↦ (edgeSet_ncard_le_of_card_le_two (H.induce B)).1 (hB_card_eq ▸ h),
         fun h ↦ (edgeSet_ncard_le_of_card_le_two (H.induce B)).2 (hB_card_eq ▸ h),
         fun h ↦ ih B.ncard hB_lt (H.induce B) hB_card_eq hB_W h⟩
      have hA_ge_S : S.ncard + 1 ≤ A.ncard := by
        have hss : insert x₀.1 S ⊆ A := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hwS
          · exact Or.inr ⟨x₀.2, rfl⟩
          · exact Or.inl hwS
        have hle := Set.ncard_le_ncard hss (Set.toFinite A)
        rwa [Set.ncard_insert_of_notMem x₀.2 (Set.toFinite S)] at hle
      have hB_ge_S : S.ncard + 1 ≤ B.ncard := by
        have hss : insert x₁.1 S ⊆ B := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hwS
          · exact Or.inr ⟨x₁.2, hx₁⟩
          · exact Or.inl hwS
        have hle := Set.ncard_le_ncard hss (Set.toFinite B)
        rwa [Set.ncard_insert_of_notMem x₁.2 (Set.toFinite S)] at hle
      omega

/-- Every finite Wagner-planar simple graph satisfies `|E| ≤ 3|V|`. -/
theorem planar_edge_bound [Finite V] {G : SimpleGraph V} (hW : G.IsWagnerPlanar) :
    G.edgeSet.ncard ≤ 3 * Nat.card V := by
  by_cases h3 : 3 ≤ Nat.card V
  · have := planar_edge_bound_add_six hW h3; omega
  · have hle := edgeSet_ncard_le_of_card_le_two G
    omega

/-- Every finite nonempty Wagner-planar simple graph has a vertex of degree at most `5`
(`main.tex:813-814`). -/
theorem planar_exists_degree_le_five [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hW : G.IsWagnerPlanar) :
    ∃ v : V, G.degree v ≤ 5 := by
  by_cases h3 : 3 ≤ Fintype.card V
  · by_contra hgt; push Not at hgt
    have hsum : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc 6 * Fintype.card V
          = ∑ _v : V, 6 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hgt v
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    have hb := planar_edge_bound_add_six hW (by rwa [Nat.card_eq_fintype_card])
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hb
    omega
  · obtain ⟨v⟩ := ‹Nonempty V›
    have := G.degree_lt_card_verts v
    exact ⟨v, by omega⟩

/-- Every finite Wagner-planar simple graph is `5`-degenerate (`G.IsDegenerate 5`)
(`main.tex:1256`). -/
theorem planar_isDegenerate_five [Finite V] {G : SimpleGraph V} (hW : G.IsWagnerPlanar) :
    G.IsDegenerate 5 := by
  classical
  rw [← isSubgraphDegenerate_iff_isDegenerate, isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  have _ : Nonempty (S : Set V) := hS.coe_sort
  have hSW : (G.induce (S : Set V)).IsWagnerPlanar :=
    hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
  exact planar_exists_degree_le_five hSW

/-- No finite Wagner-planar simple graph is `6`-vertex-connected (`main.tex:813-814`). -/
theorem not_isVertexConnected_six_of_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) : ¬ G.IsVertexConnected 6 := by
  classical
  intro h6
  have _ : Fintype V := Fintype.ofFinite V
  have h7 : 7 ≤ Fintype.card V := by
    have := h6.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := planar_exists_degree_le_five hW
  let S : Set V := G.neighborSet v
  have hnc : S.ncard = G.degree v := by
    simp [S, SimpleGraph.degree, SimpleGraph.neighborFinset]
  have hS_card : S.encard < 6 := by
    have hfin : S.Finite := Set.toFinite S
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast (by omega : S.ncard < 6)
  have hv_not_S : v ∉ S := fun h ↦ G.ne_of_adj h rfl
  have hex_w : ∃ w : V, w ≠ v ∧ w ∉ S := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set V) ⊆ insert v S := by
      intro w _
      by_cases hwv : w = v
      · exact Set.mem_insert_iff.mpr (Or.inl hwv)
      · exact Set.mem_insert_of_mem _ (hall w hwv)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_insert_of_notMem hv_not_S (Set.toFinite S)] at hle
    omega
  obtain ⟨w, hwv, hwS⟩ := hex_w
  have hconn := (isVertexConnected_iff.mp h6).2 hS_card
  obtain ⟨p⟩ := hconn ⟨v, hv_not_S⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ u _ hadj _ => exact u.2 hadj

/-- Planar graphs form a class of bounded expansion (`main.tex:809`). -/
theorem hasBoundedExpansion_isWagnerPlanar.{u} :
    HasBoundedExpansion (fun ⦃V : Type u⦄ (G : SimpleGraph V) ↦ G.IsWagnerPlanar) := by
  rw [hasBoundedExpansion_iff]
  refine ⟨fun _ ↦ 3, fun r V _ G hG W _ H hHG ↦ ?_⟩
  exact planar_edge_bound (hG.of_isMinor hHG.isMinor)

end PlanarEdgeBound

/-! ### 2. Dvořák Admissibility Bound from Shallow-Minor Density -/

section AdmissibilityFromShallowMinors

variable {V : Type*}

/-- Valid growth state on a finset `U` used in Dvořák's admissibility proof:
an `r`-shallow minor model `(H, B)` on `↥U` with `grow u` recording how many times `B u` grew. -/
private structure ShallowGrowState (G : SimpleGraph V) (r C : ℕ) (U : Finset V) where
  H : SimpleGraph U
  B : U → Set V
  grow : U → ℕ
  mem_self : ∀ u : U, (u : V) ∈ B u
  rad : ∀ u : U, ∀ x : B u, ∃ p : (G.induce (B u)).Walk ⟨u.1, mem_self u⟩ x, p.length ≤ r
  disj : Pairwise fun u v : U ↦ Disjoint (B u) (B v)
  adj_witness : ∀ ⦃u v : U⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y
  card_le : ∀ u : U, (B u).ncard ≤ 1 + (r - 1) * grow u
  grow_le_deg : ∀ u : U, grow u ≤ (H.neighborSet u).ncard
  grow_le_cap : ∀ u : U, grow u ≤ C + 1

/-- Any `ShallowGrowState` realizes `st.H` as an `r`-shallow minor of `G`. -/
private lemma ShallowGrowState.isShallowMinor {G : SimpleGraph V} {r C : ℕ} {U : Finset V}
    (st : ShallowGrowState G r C U) : IsShallowMinor r st.H G :=
  isShallowMinor_iff.mpr ⟨st.B, Subtype.val, st.mem_self, st.rad, st.disj, st.adj_witness⟩

/-- Lifting a walk `q : G.Walk a y` whose support lies in `S` to a walk in `G.induce S`. -/
def walkLiftInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {a y : V} (q : G.Walk a y) (hq : ∀ x ∈ q.support, x ∈ S),
      (G.induce S).Walk ⟨a, hq a q.start_mem_support⟩ ⟨y, hq y q.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := b) h q', hq =>
    .cons (show (G.induce S).Adj ⟨_, _⟩ ⟨b, hq b (List.mem_cons_of_mem _ q'.start_mem_support)⟩
      from h) (walkLiftInduce q' fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))

/-- `walkLiftInduce` preserves walk length. -/
theorem walkLiftInduce_length {G : SimpleGraph V} {S : Set V} {a y : V}
    (q : G.Walk a y) (hq : ∀ x ∈ q.support, x ∈ S) :
    (walkLiftInduce q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [walkLiftInduce, ih]

/-- Mapping the support of `walkLiftInduce q hq` back to `V` recovers `q.support`. -/
theorem walkLiftInduce_support_map {G : SimpleGraph V} {S : Set V} {a y : V}
    (q : G.Walk a y) (hq : ∀ x ∈ q.support, x ∈ S) :
    (walkLiftInduce q hq).support.map Subtype.val = q.support := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [walkLiftInduce, ih]

/-- **Dvořák's admissibility bound from shallow-minor edge density**:
if every `r`-shallow minor `H` of `G` on a vertex type in the same universe as `V` satisfies
`|E(H)| ≤ c * |V(H)|`, then for `1 ≤ r`,
`G.admissibility r ≤ (2 * c) * (1 + (r - 1) * (2 * c + 1))`. -/
theorem admissibility_le_of_shallowMinor_bound.{u} {V : Type u} [Finite V] {G : SimpleGraph V}
    {r c : ℕ} (hr : 1 ≤ r)
    (hdens : ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W),
      IsShallowMinor r H G → H.edgeSet.ncard ≤ c * Nat.card W) :
    G.admissibility r ≤ (2 * c) * (1 + (r - 1) * (2 * c + 1)) := by
  classical
  rw [G.admissibility_le_iff_forall_nonempty_finset hr]
  intro U hU
  let C := 2 * c
  let M := C * (1 + (r - 1) * (C + 1))
  let ESet : Set ℕ := {m : ℕ | ∃ st : ShallowGrowState G r C U, st.H.edgeSet.ncard = m}
  have hESet_ne : ESet.Nonempty := by
    refine ⟨0, ⟨⊥, fun u ↦ {(u : V)}, fun _ ↦ 0,
      fun _ ↦ Set.mem_singleton _,
      fun u ⟨x, hx⟩ ↦ by
        cases Set.mem_singleton_iff.mp hx; exact ⟨Walk.nil, by simp⟩,
      fun u v huv ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr huv),
      fun _ _ h ↦ h.elim,
      fun _ ↦ by simp,
      fun _ ↦ by simp,
      fun _ ↦ Nat.zero_le _⟩, by simp⟩
  have hESet_fin : ESet.Finite :=
    Set.Finite.subset (Set.finite_Iic (c * Nat.card U)) fun m ⟨st, hst⟩ ↦
      hst ▸ hdens st.H st.isShallowMinor
  obtain ⟨m_max, hm_mem', hm_max'⟩ :=
    Finset.exists_max_image hESet_fin.toFinset id (hESet_fin.toFinset_nonempty.mpr hESet_ne)
  have hm_mem : m_max ∈ ESet := (Set.Finite.mem_toFinset hESet_fin).mp hm_mem'
  have hm_max : ∀ m ∈ ESet, m ≤ m_max := fun m hm ↦
    hm_max' m ((Set.Finite.mem_toFinset hESet_fin).mpr hm)
  obtain ⟨st, hst_edges⟩ := hm_mem
  have _ : Nonempty U := hU.coe_sort
  have hex_u : ∃ u : U, (st.H.neighborSet u).ncard ≤ C := by
    by_contra hgt; push Not at hgt
    have hsum : (C + 1) * Fintype.card U ≤ ∑ u : U, st.H.degree u := by
      calc (C + 1) * Fintype.card U
          = ∑ _u : U, (C + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ u : U, st.H.degree u := Finset.sum_le_sum fun u _ ↦ by
            have hdeg : (st.H.neighborSet u).ncard = st.H.degree u := by
              simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
            have := hgt u; omega
    rw [st.H.sum_degrees_eq_twice_card_edges] at hsum
    have hb := hdens st.H st.isShallowMinor
    rw [← st.H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hb
    have hpos : 0 < Fintype.card U := Fintype.card_pos
    have : (2 * c + 1) * Fintype.card U ≤ 2 * c * Fintype.card U := by
      calc (2 * c + 1) * Fintype.card U ≤ 2 * st.H.edgeFinset.card := hsum
        _ ≤ 2 * (c * Fintype.card U) := Nat.mul_le_mul_left 2 hb
        _ = 2 * c * Fintype.card U := by ring
    nlinarith
  obtain ⟨u, hu_deg⟩ := hex_u
  refine ⟨u.1, u.2, ?_⟩
  by_contra hgt_pack
  push Not at hgt_pack
  obtain ⟨P, hP, hPcard⟩ := G.exists_isPathPacking_card_eq r (U : Set V) u.1
  let Bad : Set V := ⋃ v ∈ st.H.neighborFinset u, st.B v
  have hBad_card : Bad.ncard ≤ M := by
    have hbi : ∀ s : Finset U, (⋃ v ∈ s, st.B v).ncard ≤ ∑ v ∈ s, (st.B v).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have heq : (⋃ v ∈ insert a s, st.B v) = st.B a ∪ ⋃ v ∈ s, st.B v := by
          ext x; simp
        rw [heq]
        exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
    have hdeg_eq : (st.H.neighborFinset u).card = (st.H.neighborSet u).ncard := by
      rw [← Set.ncard_coe_finset]; simp [SimpleGraph.neighborFinset]
    calc Bad.ncard
        ≤ ∑ v ∈ st.H.neighborFinset u, (st.B v).ncard := hbi _
      _ ≤ ∑ _v ∈ st.H.neighborFinset u, (1 + (r - 1) * (C + 1)) :=
          Finset.sum_le_sum fun v _ ↦ le_trans (st.card_le v)
            (Nat.add_le_add_left (Nat.mul_le_mul_left (r - 1) (st.grow_le_cap v)) 1)
      _ = (st.H.neighborFinset u).card * (1 + (r - 1) * (C + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ C * (1 + (r - 1) * (C + 1)) := by
          rw [hdeg_eq]; exact Nat.mul_le_mul_right _ hu_deg
  have hu_not_Bad : u.1 ∉ Bad := by
    simp only [Bad, Set.mem_iUnion, SimpleGraph.mem_neighborFinset]
    rintro ⟨v, hvu, huBv⟩
    exact Set.disjoint_left.mp (st.disj (st.H.ne_of_adj hvu)) (st.mem_self u) huBv
  have hex_good : ∃ p ∈ P, ∀ x ∈ p.walk.support, x ∉ Bad := by
    by_contra hall; push Not at hall
    let pick : P → Bad := fun p ↦
      ⟨(hall p.1 p.2).choose, (hall p.1 p.2).choose_spec.2⟩
    have hpick_inj : Function.Injective pick := by
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      apply Subtype.ext
      by_contra hne
      have hval : (hall p₁ hp₁).choose = (hall p₂ hp₂).choose := congrArg Subtype.val heq
      have h1 := (hall p₁ hp₁).choose_spec.1
      have h2' := (hall p₂ hp₂).choose_spec.1
      have hmeet := (isPathPacking_iff.mp hP).2 hp₁ hp₂ hne _ h1 (hval ▸ h2')
      exact hu_not_Bad (hmeet ▸ (hall p₁ hp₁).choose_spec.2)
    have _ : Finite Bad := (Set.toFinite Bad).to_subtype
    have hle := Nat.card_le_card_of_injective pick hpick_inj
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
    dsimp only [M, C] at hBad_card
    omega
  obtain ⟨p, hpP, hp_avoid⟩ := hex_good
  let T : Set V := ⋃ (v : U) (_ : v ≠ u), st.B v
  have hu_not_T : u.1 ∉ T := by
    simp only [T, Set.mem_iUnion]
    rintro ⟨v, hvu, huBv⟩
    exact Set.disjoint_left.mp (st.disj hvu.symm) (st.mem_self u) huBv
  have htarget_T : p.target ∈ T := by
    have hpack := (isPathPacking_iff.mp hP).1 p hpP
    have hne_root := hP.target_ne_root hpP
    have htU : p.target ∈ U := hpack.2.2.2.1
    refine Set.mem_iUnion.mpr ⟨⟨p.target, htU⟩,
      Set.mem_iUnion.mpr ⟨?_, st.mem_self ⟨p.target, htU⟩⟩⟩
    intro heq; exact hne_root (congrArg Subtype.val heq)
  have hz_mem_and : ∃ (y z : V) (q : G.Walk u.1 y),
      G.Adj y z ∧ z ∈ T ∧ z ∈ p.walk.support ∧
      q.length + 1 ≤ p.walk.length ∧ ∀ x ∈ q.support, x ∉ T := by
    suffices ∀ {a' b' : V} (w : G.Walk a' b'), a' ∉ T → b' ∈ T →
        ∃ (y z : V) (q : G.Walk a' y), G.Adj y z ∧ z ∈ T ∧ z ∈ w.support ∧
          q.length + 1 ≤ w.length ∧ ∀ x ∈ q.support, x ∉ T from
      this p.walk hu_not_T htarget_T
    intro a' b' w ha' hb'
    induction w with
    | nil => exact (ha' hb').elim
    | @cons a₁ a₂ b₁ h12 w' ih =>
      by_cases ha₂ : a₂ ∈ T
      · refine ⟨a₁, a₂, Walk.nil, h12, ha₂,
          List.mem_cons_of_mem _ w'.start_mem_support, by simp, ?_⟩
        intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; rwa [hx]
      · obtain ⟨y, z, q', hyz, hzT, hzm, hql, hqa⟩ := ih ha₂ hb'
        refine ⟨y, z, Walk.cons h12 q', hyz, hzT, List.mem_cons_of_mem _ hzm, by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha'
        · exact hqa x hx'
  obtain ⟨y, z, q, hyz, hzT, hz_supp, hqlen, hqavoid⟩ := hz_mem_and
  obtain ⟨v, hvu, hzBv⟩ : ∃ v : U, v ≠ u ∧ z ∈ st.B v := by simpa [T] using hzT
  have hnot_adj : ¬ st.H.Adj u v := fun huv ↦
    hp_avoid z hz_supp (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hzBv⟩⟩)
  have hplen : p.walk.length ≤ r := ((isPathPacking_iff.mp hP).1 p hpP).2.2.1
  let QSet : Set V := {x : V | x ∈ q.support}
  let B' : U → Set V := fun w ↦ if w = u then st.B u ∪ QSet else st.B w
  let H' : SimpleGraph U := st.H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let grow' : U → ℕ := fun w ↦ if w = u then st.grow u + 1 else st.grow w
  have hmem' : ∀ w : U, (w : V) ∈ B' w := by
    intro w; dsimp only [B']; split_ifs with hw
    · subst w; exact Or.inl (st.mem_self u)
    · exact st.mem_self w
  have hrad' : ∀ w : U, ∀ x : B' w,
      ∃ pw : (G.induce (B' w)).Walk ⟨w.1, hmem' w⟩ x, pw.length ≤ r := by
    intro w ⟨x, hx⟩
    by_cases hw : w = u
    · subst w
      have hx' : x ∈ st.B u ∪ QSet := by simpa [B'] using hx
      rcases hx' with hxB | hxQ
      · obtain ⟨pw, hpw⟩ := st.rad u ⟨x, hxB⟩
        let hom : G.induce (st.B u) →g G.induce (B' u) :=
          ⟨fun t ↦ ⟨t.1, by simp [B', t.2]⟩, fun h ↦ h⟩
        refine ⟨pw.map hom, ?_⟩
        simpa using hpw
      · have hsubQ : ∀ t ∈ (q.takeUntil x hxQ).support, t ∈ B' u := by
          intro t ht
          simp only [B', ↓reduceIte]
          exact Or.inr (Walk.support_takeUntil_subset_support q hxQ ht)
        refine ⟨walkLiftInduce (q.takeUntil x hxQ) hsubQ, ?_⟩
        rw [walkLiftInduce_length]
        have h1 := Walk.length_takeUntil_le_length q hxQ
        omega
    · have hx' : x ∈ st.B w := by simpa [B', hw] using hx
      obtain ⟨pw, hpw⟩ := st.rad w ⟨x, hx'⟩
      let hom : G.induce (st.B w) →g G.induce (B' w) :=
        ⟨fun t ↦ ⟨t.1, by simp [B', hw, t.2]⟩, fun h ↦ h⟩
      refine ⟨pw.map hom, ?_⟩
      simpa using hpw
  have hdisj' : Pairwise fun w₁ w₂ : U ↦ Disjoint (B' w₁) (B' w₂) := by
    intro w₁ w₂ hne
    dsimp only [B']
    split_ifs with h1 h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · subst w₁
      rw [Set.disjoint_union_left]
      refine ⟨st.disj hne, Set.disjoint_left.mpr fun x hxQ hxB ↦ ?_⟩
      exact hqavoid x hxQ (Set.mem_iUnion.mpr ⟨w₂, Set.mem_iUnion.mpr ⟨hne.symm, hxB⟩⟩)
    · subst w₂
      rw [Set.disjoint_union_right]
      refine ⟨st.disj hne, Set.disjoint_right.mpr fun x hxQ hxB ↦ ?_⟩
      exact hqavoid x hxQ (Set.mem_iUnion.mpr ⟨w₁, Set.mem_iUnion.mpr ⟨hne, hxB⟩⟩)
    · exact st.disj hne
  have hadj' : ∀ ⦃w₁ w₂ : U⦄, H'.Adj w₁ w₂ → ∃ x ∈ B' w₁, ∃ y' ∈ B' w₂, G.Adj x y' := by
    intro w₁ w₂ h
    rcases h with hst | hnew
    · obtain ⟨x, hx, y', hy', hxy⟩ := st.adj_witness hst
      refine ⟨x, ?_, y', ?_, hxy⟩
      · dsimp only [B']; split_ifs with h1
        · exact Or.inl (h1 ▸ hx)
        · exact hx
      · dsimp only [B']; split_ifs with h2'
        · exact Or.inl (h2' ▸ hy')
        · exact hy'
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      rcases Sym2.eq_iff.mp hnew.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨y, by simp [B', QSet, Walk.end_mem_support], z, by simp [B', hvu, hzBv], hyz⟩
      · exact ⟨z, by simp [B', hvu, hzBv], y, by simp [B', QSet, Walk.end_mem_support], hyz.symm⟩
  have hcard' : ∀ w : U, (B' w).ncard ≤ 1 + (r - 1) * grow' w := by
    intro w; dsimp only [B', grow']; split_ifs with hw
    · subst w
      have hBU : st.B u ∪ QSet = st.B u ∪ (QSet \ {u.1}) := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (hx | hx)
          · exact Or.inl hx
          · by_cases hxu : x = u.1
            · exact Or.inl (hxu ▸ st.mem_self u)
            · exact Or.inr ⟨hx, hxu⟩
        · rintro (hx | ⟨hx, _⟩)
          · exact Or.inl hx
          · exact Or.inr hx
      have hQdiff_card : (QSet \ {u.1}).ncard ≤ r - 1 := by
        have hu_mem : u.1 ∈ q.support.toFinset := List.mem_toFinset.mpr q.start_mem_support
        have hdiff : QSet \ {u.1} = ((q.support.toFinset.erase u.1 : Finset V) : Set V) := by
          ext x; simp [QSet]
        rw [hdiff, Set.ncard_coe_finset, Finset.card_erase_of_mem hu_mem]
        have hlen_toFinset : q.support.toFinset.card ≤ q.support.length := List.toFinset_card_le _
        have hsupp_len : q.support.length = q.length + 1 := Walk.length_support q
        omega
      calc (st.B u ∪ QSet).ncard
          = (st.B u ∪ (QSet \ {u.1})).ncard := by rw [hBU]
        _ ≤ (st.B u).ncard + (QSet \ {u.1}).ncard := Set.ncard_union_le _ _
        _ ≤ (1 + (r - 1) * st.grow u) + (r - 1) := Nat.add_le_add (st.card_le u) hQdiff_card
        _ = 1 + (r - 1) * (st.grow u + 1) := by ring
    · exact st.card_le w
  have hdeg' : ∀ w : U, grow' w ≤ (H'.neighborSet w).ncard := by
    intro w; dsimp only [grow']; split_ifs with hw
    · subst w
      have hsub : insert v (st.H.neighborSet u) ⊆ H'.neighborSet u := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxH
        · exact Or.inr ⟨Set.mem_singleton _, hvu.symm⟩
        · exact Or.inl hxH
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hnot_adj (Set.toFinite _)] at hle
      have := st.grow_le_deg u; omega
    · have hsub : st.H.neighborSet w ⊆ H'.neighborSet w := fun x hx ↦ Or.inl hx
      exact le_trans (st.grow_le_deg w) (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hcap' : ∀ w : U, grow' w ≤ C + 1 := by
    intro w; dsimp only [grow']; split_ifs with hw
    · subst w; have := st.grow_le_deg u; omega
    · exact st.grow_le_cap w
  let st' : ShallowGrowState G r C U :=
    ⟨H', B', grow', hmem', hrad', hdisj', hadj', hcard', hdeg', hcap'⟩
  have hss : st.H.edgeSet ⊂ st'.H.edgeSet := by
    refine ⟨SimpleGraph.edgeSet_mono le_sup_left, fun h ↦ hnot_adj ?_⟩
    have hmem : s(u, v) ∈ st'.H.edgeSet := Or.inr ⟨Set.mem_singleton _, hvu.symm⟩
    exact h hmem
  have hlt : st.H.edgeSet.ncard < st'.H.edgeSet.ncard :=
    Set.ncard_lt_ncard hss (Set.toFinite _)
  have hle_max : st'.H.edgeSet.ncard ≤ m_max := hm_max st'.H.edgeSet.ncard ⟨st', rfl⟩
  omega

end AdmissibilityFromShallowMinors

end Papers.arxiv_2607_13677

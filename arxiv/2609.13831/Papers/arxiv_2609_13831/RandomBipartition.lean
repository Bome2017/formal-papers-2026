module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, "A Bound Below 2.8 for Tuza's
   Conjecture", arXiv:2609.13831, https://arxiv.org/abs/2609.13831. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13831.ColoredFamilies

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random Bipartition Transversal and Inequality (I2)

This module formalizes the random vertex bipartition argument in Section 3 of Sichen Wang,
*A Bound Below 2.8 for Tuza's Conjecture* (`arXiv:2609.13831`, `Tuza.tex:129-143`):
* Uniform counting over all bipartitions `c : V → Bool` via a `Fin k` coordinate-splitting
  equivalence, yielding exact counts `1/2` for non-crossing edges and `3/8` for the four-vertex
  book event `c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x)`.
* `exists_bipartition_transversal`: existence of a vertex bipartition `c : V → Bool` whose
  associated transversal of `G'` satisfies
  `8 * |T| + 8 * |Q| ≤ 4 * |O'| + 12 * |B*| + 3 * h`.
* `bipartition_transversal_bound`: the resulting bound on `G'.minTriangleTransversal`.
-/

public section

namespace Papers.arxiv_2609_13831

open Finset SimpleGraph

section BipartitionCounting

variable {V : Type*}

/-- Predicate testing whether an edge `e` is non-crossing (both endpoints receive the same bit)
under a vertex bipartition `c : V → Bool`. -/
def isNonCrossing (c : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y => decide (c x = c y), fun x y => by simp [eq_comm]⟩

/-- Evaluation of `isNonCrossing` on an explicit edge `s(x, y)`. -/
@[simp]
theorem isNonCrossing_mk (c : V → Bool) (x y : V) :
    isNonCrossing c s(x, y) = decide (c x = c y) := by rfl

/-- Characterization of `isNonCrossing c s(x, y) = true`. -/
theorem isNonCrossing_mk_iff (c : V → Bool) (x y : V) :
    isNonCrossing c s(x, y) = true ↔ c x = c y := by
  simp

variable [Fintype V] [DecidableEq V]

private noncomputable def splitBoolFun {k : ℕ} {f : Fin k → V} (hf : Function.Injective f) :
    (V → Bool) ≃ (Fin k → Bool) × ({v : V // v ∉ Set.range f} → Bool) := by
  classical
  exact
    { toFun := fun c => (fun i => c (f i), fun v => c v.1)
      invFun := fun p v =>
        if h : ∃ i, f i = v then p.1 h.choose else p.2 ⟨v, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩
      left_inv := fun c => by
        funext v
        by_cases h : ∃ i, f i = v
        · simp only [h, ↓reduceDIte]
          rw [h.choose_spec]
        · simp only [h, ↓reduceDIte]
      right_inv := fun p => by
        ext i
        · have h : ∃ j, f j = f i := ⟨i, rfl⟩
          simp only [h, ↓reduceDIte]
          have heq : h.choose = i := hf h.choose_spec
          rw [heq]
        · have h : ¬ ∃ j, f j = i.1 := fun ⟨j, hj⟩ => i.2 ⟨j, hj⟩
          simp only [h, ↓reduceDIte] }

private lemma card_boolFun_filter_comp {k : ℕ} {f : Fin k → V} (hf : Function.Injective f)
    (P : (Fin k → Bool) → Bool) :
    2 ^ k * #(Finset.univ.filter (fun c : V → Bool => P (fun i => c (f i)) = true)) =
      #(Finset.univ.filter (fun b : Fin k → Bool => P b = true)) * Fintype.card (V → Bool) := by
  classical
  let e := splitBoolFun hf
  let R := {v : V // v ∉ Set.range f} → Bool
  have hcard_tot : Fintype.card (V → Bool) = 2 ^ k * Fintype.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hcard_sub :
      #(Finset.univ.filter (fun c : V → Bool => P (fun i => c (f i)) = true)) =
        #(Finset.univ.filter (fun b : Fin k → Bool => P b = true)) * Fintype.card R := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => (⟨(e c).1, hc⟩, (e c).2)
        invFun := fun ⟨⟨b, hb⟩, r⟩ => ⟨e.symm (b, r), by
          have h1 : (fun i => e.symm (b, r) (f i)) = b := by
            funext i
            have := congrArg (fun p => p.1 i) (e.apply_symm_apply (b, r))
            exact this
          rw [h1]; exact hb⟩
        left_inv := fun ⟨c, _⟩ => by
          ext v
          exact congrFun (e.symm_apply_apply c) v
        right_inv := fun ⟨⟨b, _⟩, r⟩ => by
          have h := e.apply_symm_apply (b, r)
          ext i
          · exact congrArg (fun p => p.1 i) h
          · exact congrArg (fun p => p.2 i) h }
  rw [hcard_sub, hcard_tot]
  ring

/-- Exact 1/2 count for non-crossing non-diagonal edges: among all vertex bipartitions
`c : V → Bool`, exactly half make a given edge `e` non-crossing. -/
theorem two_mul_card_nonCrossing {e : Sym2 V} (hnd : ¬ e.IsDiag) :
    2 * #(Finset.univ.filter (fun c : V → Bool => isNonCrossing c e = true)) =
      Fintype.card (V → Bool) := by
  induction e using Sym2.ind with | _ x y =>
  have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hnd
  let f : Fin 2 → V := fun i => match i with | 0 => x | 1 => y
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy
    · exact absurd hij.symm hxy
    · rfl
  let P : (Fin 2 → Bool) → Bool := fun b => decide (b 0 = b 1)
  have hP : #(Finset.univ.filter (fun b : Fin 2 → Bool => P b = true)) = 2 := by decide
  have hmain := card_boolFun_filter_comp hf P
  rw [hP] at hmain
  have heq : Finset.univ.filter (fun c : V → Bool => isNonCrossing c s(x, y) = true) =
      Finset.univ.filter (fun c : V → Bool => P (fun i => c (f i)) = true) := by
    ext c; simp [P, f]
  rw [heq]
  omega

/-- Exact 3/8 count for the four-vertex book event: for pairwise distinct `u, v, x, y : V`,
`c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x)` holds for 3/8 of all vertex bipartitions `c : V → Bool`. -/
theorem eight_mul_card_book_event {u v x y : V}
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    8 * #(Finset.univ.filter
        (fun c : V → Bool => decide (c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x)) = true)) =
      3 * Fintype.card (V → Bool) := by
  let f : Fin 4 → V := fun i => match i with | 0 => u | 1 => v | 2 => x | 3 => y
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
      first | rfl
            | exact absurd hij huv | exact absurd hij.symm huv
            | exact absurd hij hux | exact absurd hij.symm hux
            | exact absurd hij huy | exact absurd hij.symm huy
            | exact absurd hij hvx | exact absurd hij.symm hvx
            | exact absurd hij hvy | exact absurd hij.symm hvy
            | exact absurd hij hxy | exact absurd hij.symm hxy
  let P : (Fin 4 → Bool) → Bool :=
    fun b => decide (b 2 = b 3 ∧ (b 0 ≠ b 2 ∨ b 1 ≠ b 2))
  have hP : #(Finset.univ.filter (fun b : Fin 4 → Bool => P b = true)) = 6 := by decide
  have hmain := card_boolFun_filter_comp hf P
  rw [hP] at hmain
  have heq : Finset.univ.filter
      (fun c : V → Bool => decide (c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x)) = true) =
      Finset.univ.filter (fun c : V → Bool => P (fun i => c (f i)) = true) := by
    ext c; simp [P, f]
  rw [heq]
  omega

/-- Predicate for a two-page book `{uvx, uvy}` being activated by vertex bipartition `c`:
`x` and `y` receive the same bit, while at least one of `u, v` receives the opposite bit. -/
def IsBookActivated (c : V → Bool) (B : Book V) : Prop :=
  ∃ u v x y : V,
    B.spine = s(u, v) ∧ B.pages = {{u, v, x}, {u, v, y}} ∧
      c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x)

omit [Fintype V] in
private lemma triple_ne_of_card_three_rb {u v x : V} (hc : #({u, v, x} : Finset V) = 3) :
    u ≠ v ∧ u ≠ x ∧ v ≠ x := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h
    have : #({u, u, x} : Finset V) ≤ 2 := by
      have : ({u, u, x} : Finset V) = {u, x} := by ext z; simp
      rw [this]; exact card_le_two
    omega
  · intro h; subst h
    have : #({u, v, u} : Finset V) ≤ 2 := by
      have : ({u, v, u} : Finset V) = {u, v} := by ext z; simp [or_comm]
      rw [this]; exact card_le_two
    omega
  · intro h; subst h
    have : #({u, v, v} : Finset V) ≤ 2 := by
      have : ({u, v, v} : Finset V) = {u, v} := by ext z; simp
      rw [this]; exact card_le_two
    omega

/-- Any valid two-page book is activated by exactly 3/8 of all vertex bipartitions. -/
theorem eight_mul_card_isBookActivated {G : SimpleGraph V} {B : Book V}
    (hB : B.IsValid G) (h2 : #B.pages = 2) :
    8 * #(Finset.univ.filter (fun c : V → Bool =>
        @decide (IsBookActivated c B) (Classical.propDecidable _) = true)) =
      3 * Fintype.card (V → Bool) := by
  classical
  obtain ⟨u, v, hsp⟩ : ∃ u v : V, B.spine = s(u, v) := by
    induction h : B.spine using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  obtain ⟨p₁, p₂, hp₁p₂, hpg⟩ := Finset.card_eq_two.mp h2
  have hp₁ : p₁ ∈ B.pages := hpg ▸ by simp
  have hp₂ : p₂ ∈ B.pages := hpg ▸ by simp
  obtain ⟨x, hxu, hxv, rfl⟩ :=
    exists_third_vertex (hB.isNClique hp₁).card_eq (hsp ▸ hB.spine_mem_triEdges hp₁)
  obtain ⟨y, hyu, hyv, rfl⟩ :=
    exists_third_vertex (hB.isNClique hp₂).card_eq (hsp ▸ hB.spine_mem_triEdges hp₂)
  obtain ⟨huv, _, _⟩ := triple_ne_of_card_three_rb (hB.isNClique hp₁).card_eq
  have hxy : x ≠ y := fun h => hp₁p₂ (by subst h; rfl)
  have hiff : ∀ c : V → Bool,
      IsBookActivated c B ↔ c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x) := by
    intro c
    constructor
    · rintro ⟨u', v', x', y', hsp', hpg', hxy', huv'⟩
      have hsp_eq : s(u, v) = s(u', v') := hsp.symm.trans hsp'
      have hpg_eq : ({{u, v, x}, {u, v, y}} : Finset (Finset V)) =
          {{u', v', x'}, {u', v', y'}} := hpg.symm.trans hpg'
      have hpg_norm : ({{u, v, x}, {u, v, y}} : Finset (Finset V)) =
          {{u, v, x'}, {u, v, y'}} := by
        rw [hpg_eq]
        rcases Sym2.eq_iff.mp hsp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · have h1 : ({v, u, x'} : Finset V) = {u, v, x'} := by ext z; simp; tauto
          have h2' : ({v, u, y'} : Finset V) = {u, v, y'} := by ext z; simp; tauto
          rw [h1, h2']
      have hx_in : ({u, v, x} : Finset V) = {u, v, x'} ∨ ({u, v, x} : Finset V) = {u, v, y'} := by
        have : ({u, v, x} : Finset V) ∈ ({{u, v, x'}, {u, v, y'}} : Finset (Finset V)) :=
          hpg_norm ▸ by simp
        simpa using this
      have hy_in : ({u, v, y} : Finset V) = {u, v, x'} ∨ ({u, v, y} : Finset V) = {u, v, y'} := by
        have : ({u, v, y} : Finset V) ∈ ({{u, v, x'}, {u, v, y'}} : Finset (Finset V)) :=
          hpg_norm ▸ by simp
        simpa using this
      have hxy_eq : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
        rcases hx_in with hx | hx <;> rcases hy_in with hy | hy
        · exact absurd ((third_vertex_eq hxu hxv hx).trans (third_vertex_eq hyu hyv hy).symm) hxy
        · exact Or.inl ⟨third_vertex_eq hxu hxv hx, third_vertex_eq hyu hyv hy⟩
        · exact Or.inr ⟨third_vertex_eq hxu hxv hx, third_vertex_eq hyu hyv hy⟩
        · exact absurd ((third_vertex_eq hxu hxv hx).trans (third_vertex_eq hyu hyv hy).symm) hxy
      rcases Sym2.eq_iff.mp hsp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hxy', huv'⟩
      · exact ⟨hxy'.symm, by rwa [← hxy']⟩
      · exact ⟨hxy', huv'.symm⟩
      · exact ⟨hxy'.symm, by rw [← hxy']; exact huv'.symm⟩
    · rintro ⟨hxy', huv'⟩
      exact ⟨u, v, x, y, hsp, hpg, hxy', huv'⟩
  have hfilt :
      Finset.univ.filter (fun c : V → Bool =>
        @decide (IsBookActivated c B) (Classical.propDecidable _) = true) =
      Finset.univ.filter (fun c : V → Bool =>
        decide (c x = c y ∧ (c u ≠ c x ∨ c v ≠ c x)) = true) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact hiff c
  rw [hfilt]
  exact eight_mul_card_book_event huv hxu.symm hyu.symm hxv.symm hyv.symm hxy

end BipartitionCounting

section BipartitionTransversal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_of_bool_ne_both {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **Random bipartition transversal bound** (`Tuza.tex:129-140`):
In a graph `G'` with old edges `O' ⊆ G'.edgeFinset` and red edges `R = G'.edgeFinset \ O'` such
that every triangle of `G'` has at most one red edge (type 2 or type 3), given a maximum packing
`Bstar` in `ℱ(G')`, a subfamily `𝒮 ⊆ (ℱ(G'))_{Bstar}`, and a packing `Q` in `𝒮`, there exists a
vertex bipartition `c : V → Bool` yielding a triangle transversal `T` of `G'` with
`8 * #T + 8 * #Q ≤ 4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q R`. -/
theorem exists_bipartition_transversal {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {O' : Finset (Sym2 V)} (hO'_sub : O' ⊆ G'.edgeFinset)
    (h23 : ∀ t ∈ G'.cliqueFinset 3, #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 1)
    {Bstar 𝒮 Q : Finset (Finset V)}
    (hBstar : IsMaxFamilyPacking G' (coloredTriangles G' (G'.edgeFinset \ O')) Bstar)
    (h𝒮_sub : 𝒮 ⊆ survivingTriangles G' (G'.edgeFinset \ O') Bstar)
    (hQ : IsFamilyPacking G' 𝒮 Q) :
    ∃ E' : Finset (Sym2 V), G'.IsTriangleTransversal E' ∧
      8 * #E' + 8 * #Q ≤
        4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q (G'.edgeFinset \ O') := by
  classical
  set R : Finset (Sym2 V) := G'.edgeFinset \ O'
  set ℬ : Finset (Book V) := pairedBooks R Bstar Q
  have hℬ_mem : ∀ {B}, B ∈ ℬ →
      ∃ e ∈ redEdges Bstar R, B = ⟨e, (Bstar ∪ Q).filter (fun t => e ∈ triEdges t)⟩ := by
    intro B hB
    have hB' : B ∈ pairedBooks R Bstar Q := hB
    rw [pairedBooks_def, Finset.mem_image] at hB'
    obtain ⟨e, he, hEq⟩ := hB'
    exact ⟨e, he, hEq.symm⟩
  have hQ_surv : IsFamilyPacking G' (survivingTriangles G' R Bstar) Q :=
    IsFamilyPacking.mk (hQ.subset.trans h𝒮_sub) hQ.isEdgeDisjoint
  obtain ⟨hvalid, hle2, hdisj, hcard_ℬ, hcard_2, hmax⟩ := pairedBooks_props hBstar hQ_surv
  have hle3 : ∀ B ∈ ℬ, #B.pages ≤ 3 := fun B hB => (hle2 B hB).trans (by omega)
  set N : Finset (Sym2 V) := redEdges Bstar R
  have hN_card : #N = #Bstar := card_redEdges hBstar.packing
  have hN_sub_R : N ⊆ R := fun _ he => (mem_redEdges_iff.mp he).2
  set ℬ₁ : Finset (Book V) := ℬ.filter (fun B => #B.pages = 1)
  set W : Finset (Sym2 V) := ℬ₁.biUnion (fun B => B.support \ R)
  have hW_sub_O' : W ⊆ O' := by
    intro e he
    obtain ⟨B, hB₁, heB⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heSup, heR⟩ := Finset.mem_sdiff.mp heB
    obtain ⟨t, ht, het⟩ := Book.mem_support_iff.mp heSup
    have heG' : e ∈ G'.edgeFinset :=
      mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges
        ((hvalid B (Finset.mem_filter.mp hB₁).1).isNClique ht) het)
    by_contra heO'
    exact heR (Finset.mem_sdiff.mpr ⟨heG', heO'⟩)
  have hℬ₁_card : #ℬ₁ + #Q = #Bstar := by
    have hpart : #ℬ₁ + #(ℬ.filter (fun B => #B.pages = 2)) = #ℬ := by
      have heq : ℬ.filter (fun B => #B.pages = 2) = ℬ.filter (fun B => ¬ #B.pages = 1) := by
        ext B
        simp only [Finset.mem_filter]
        refine and_congr_right fun hB => ?_
        have hpos : 1 ≤ #B.pages := Finset.card_pos.mpr (hvalid B hB).nonempty
        have hle := hle2 B hB
        omega
      rw [heq, Finset.card_filter_add_card_filter_not]
    rw [hcard_2, hcard_ℬ] at hpart
    exact hpart
  have hW_card : #W = 2 * #ℬ₁ := by
    rw [Finset.card_biUnion]
    · calc
        ∑ B ∈ ℬ₁, #(B.support \ R) = ∑ _B ∈ ℬ₁, 2 := by
          refine Finset.sum_congr rfl fun B hB₁ => ?_
          obtain ⟨hBℬ, h1⟩ := Finset.mem_filter.mp hB₁
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
          have ht_mem : t ∈ B.pages := by rw [ht]; exact mem_singleton_self t
          have hsup : B.support = triEdges t := by
            rw [Book.support_def, packingEdges_def, ht, Finset.singleton_biUnion]
          rw [hsup]
          obtain ⟨e, _, hBeq⟩ := hℬ_mem hBℬ
          have htPQ : t ∈ Bstar ∪ Q := by
            rw [hBeq] at ht_mem
            exact (Finset.mem_filter.mp ht_mem).1
          have htF : t ∈ coloredTriangles G' R := by
            rcases Finset.mem_union.mp htPQ with h | h
            · exact hBstar.packing.subset h
            · exact survivingTriangles_subset R Bstar (hQ_surv.subset h)
          exact card_blue_triEdges htF
        _ = #ℬ₁ * 2 := by simp
        _ = 2 * #ℬ₁ := mul_comm _ _
    · intro B₁ hB₁ B₂ hB₂ hne
      exact (hdisj (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne).mono
        Finset.sdiff_subset Finset.sdiff_subset
  have hcore_sub : bookCore ℬ ⊆ W ∪ N := by
    intro e he
    rw [bookCore_def, Finset.mem_biUnion] at he
    obtain ⟨B, hBℬ, heB⟩ := he
    obtain ⟨sp, hspN, hBeq⟩ := hℬ_mem hBℬ
    have hsp_eq : B.spine = sp := by rw [hBeq]
    split_ifs at heB with h1
    · by_cases heR : e ∈ R
      · obtain ⟨t, ht, het⟩ := Book.mem_support_iff.mp heB
        have htPQ : t ∈ Bstar ∪ Q := by
          rw [hBeq] at ht; exact (Finset.mem_filter.mp ht).1
        have htF : t ∈ coloredTriangles G' R := by
          rcases Finset.mem_union.mp htPQ with h | h
          · exact hBstar.packing.subset h
          · exact survivingTriangles_subset R Bstar (hQ_surv.subset h)
        have hsp_t : sp ∈ triEdges t := hsp_eq ▸ (hvalid B hBℬ).spine_mem_triEdges ht
        have hsp_R : sp ∈ R := (mem_redEdges_iff.mp hspN).2
        obtain ⟨_, _, huniq⟩ := exists_unique_red_edge htF
        have hesp : e = sp := (huniq e ⟨het, heR⟩).trans (huniq sp ⟨hsp_t, hsp_R⟩).symm
        exact Finset.mem_union_right _ (hesp ▸ hspN)
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBℬ, h1⟩,
            Finset.mem_sdiff.mpr ⟨heB, heR⟩⟩)
    · rw [Finset.mem_singleton.mp heB, hsp_eq]
      exact Finset.mem_union_right _ hspN
  -- Define the bipartition transversal `T c = S₀ c ∪ Add c`
  let S₀ : (V → Bool) → Finset (Sym2 V) :=
    fun c => W ∪ (O' \ W).filter (fun e => isNonCrossing c e = true)
  let Add : (V → Bool) → Finset (Sym2 V) :=
    fun c => R.filter (fun e => ∃ T ∈ coloredTriangles G' R,
      e ∈ triEdges T ∧ Disjoint (triEdges T) (S₀ c))
  have hS₀_of_O' : ∀ c e, e ∈ O' → isNonCrossing c e = true → e ∈ S₀ c := by
    intro c e heO' hnc
    by_cases heW : e ∈ W
    · exact Finset.mem_union_left _ heW
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heO', heW⟩, hnc⟩)
  have htrans : ∀ c : V → Bool, G'.IsTriangleTransversal (S₀ c ∪ Add c) := by
    intro c
    rw [← isFamilyTransversal_cliqueFinset_iff]
    apply IsFamilyTransversal.mk
    · intro e he
      rcases Finset.mem_union.mp he with heS | heA
      · rcases Finset.mem_union.mp heS with heW | heF
        · exact mem_edgeFinset.mp (hO'_sub (hW_sub_O' heW))
        · exact mem_edgeFinset.mp (hO'_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp heF).1).1)
      · exact mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp heA).1).1
    · intro T hT
      have hT_cl : G'.IsNClique 3 T := mem_cliqueFinset_iff.mp hT
      have hred_le : #(triEdges T ∩ R) ≤ 1 := h23 T hT
      by_cases h0 : #(triEdges T ∩ R) = 0
      · -- Type-3 triangle: all edges lie in `O'`, and two vertices get the same bit.
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT_cl.card_eq
        have hall_O' : ∀ e ∈ triEdges ({x, y, z} : Finset V), e ∈ O' := by
          intro e he
          have heG' : e ∈ G'.edgeFinset :=
            mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hT_cl he)
          have henotR : e ∉ R := fun heR => by
            have hpos : 0 < #(triEdges ({x, y, z} : Finset V) ∩ R) :=
              Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, heR⟩⟩
            omega
          by_contra heO'
          exact henotR (Finset.mem_sdiff.mpr ⟨heG', heO'⟩)
        have hpair : c x = c y ∨ c x = c z ∨ c y = c z := by
          cases hcx : c x <;> cases hcy : c y <;> cases hcz : c z <;> simp
        rcases hpair with h | h | h
        · have he : s(x, y) ∈ triEdges ({x, y, z} : Finset V) :=
            mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hxy⟩
          exact ⟨s(x, y), Finset.mem_union_left _
            (hS₀_of_O' c _ (hall_O' _ he) (isNonCrossing_mk_iff c x y |>.mpr h)), he⟩
        · have he : s(x, z) ∈ triEdges ({x, y, z} : Finset V) :=
            mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hxz⟩
          exact ⟨s(x, z), Finset.mem_union_left _
            (hS₀_of_O' c _ (hall_O' _ he) (isNonCrossing_mk_iff c x z |>.mpr h)), he⟩
        · have he : s(y, z) ∈ triEdges ({x, y, z} : Finset V) :=
            mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hyz⟩
          exact ⟨s(y, z), Finset.mem_union_left _
            (hS₀_of_O' c _ (hall_O' _ he) (isNonCrossing_mk_iff c y z |>.mpr h)), he⟩
      · -- Type-2 triangle: either hit by `S₀ c` or its unique red edge is added to `Add c`.
        have h1 : #(triEdges T ∩ R) = 1 := by omega
        have hTF : T ∈ coloredTriangles G' R := mem_coloredTriangles_iff.mpr ⟨hT_cl, h1⟩
        by_cases hhit : ¬ Disjoint (triEdges T) (S₀ c)
        · rw [Finset.not_disjoint_iff] at hhit
          obtain ⟨e, heT, heS⟩ := hhit
          exact ⟨e, Finset.mem_union_left _ heS, heT⟩
        · push Not at hhit
          obtain ⟨e, ⟨heT, heR⟩, _⟩ := exists_unique_red_edge hTF
          exact ⟨e, Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨heR, T, hTF, heT, hhit⟩), heT⟩
  -- Bound Part 1: `Add c ∩ N ⊆ N.filter (isNonCrossing c)`
  have hAdd_inter_sub : ∀ c : V → Bool,
      Add c ∩ N ⊆ N.filter (fun e => isNonCrossing c e = true) := by
    intro c e he
    obtain ⟨heA, heN⟩ := Finset.mem_inter.mp he
    obtain ⟨heR, T, hTF, heT, hdisjS⟩ := Finset.mem_filter.mp heA
    refine Finset.mem_filter.mpr ⟨heN, ?_⟩
    induction e using Sym2.ind with | _ x y =>
    have hTcl := isNClique_of_mem_coloredTriangles hTF
    obtain ⟨z, hzx, hzy, rfl⟩ := exists_third_vertex hTcl.card_eq heT
    obtain ⟨hxy, _, _⟩ := triple_ne_of_card_three_rb hTcl.card_eq
    have hxz_T : s(x, z) ∈ triEdges ({x, y, z} : Finset V) :=
      mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hzx.symm⟩
    have hyz_T : s(y, z) ∈ triEdges ({x, y, z} : Finset V) :=
      mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hzy.symm⟩
    have hxz_notR : s(x, z) ∉ R := fun hR => by
      obtain ⟨_, _, huniq⟩ := exists_unique_red_edge hTF
      have heq : s(x, z) = s(x, y) := (huniq _ ⟨hxz_T, hR⟩).trans (huniq _ ⟨heT, heR⟩).symm
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hzy h
      · exact hxy h
    have hyz_notR : s(y, z) ∉ R := fun hR => by
      obtain ⟨_, _, huniq⟩ := exists_unique_red_edge hTF
      have heq : s(y, z) = s(x, y) := (huniq _ ⟨hyz_T, hR⟩).trans (huniq _ ⟨heT, heR⟩).symm
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hxy h.symm
      · exact hzx h
    have hxz_O' : s(x, z) ∈ O' := by
      have hG' : s(x, z) ∈ G'.edgeFinset :=
        mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hTcl hxz_T)
      by_contra h; exact hxz_notR (Finset.mem_sdiff.mpr ⟨hG', h⟩)
    have hyz_O' : s(y, z) ∈ O' := by
      have hG' : s(y, z) ∈ G'.edgeFinset :=
        mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hTcl hyz_T)
      by_contra h; exact hyz_notR (Finset.mem_sdiff.mpr ⟨hG', h⟩)
    have hxz_cross : c z ≠ c x := fun h =>
      Finset.disjoint_left.mp hdisjS hxz_T
        (hS₀_of_O' c _ hxz_O' ((isNonCrossing_mk_iff c x z).mpr h.symm))
    have hyz_cross : c z ≠ c y := fun h =>
      Finset.disjoint_left.mp hdisjS hyz_T
        (hS₀_of_O' c _ hyz_O' ((isNonCrossing_mk_iff c y z).mpr h.symm))
    rw [isNonCrossing_mk_iff]
    exact eq_of_bool_ne_both hxz_cross hyz_cross
  -- Bound Part 2: `Add c \ N` is bounded by activated books in `ℬpriv`
  set ℬpriv : Finset (Book V) := ℬ.filter (fun B => #B.pages = 2 ∧ IsPrivateEdge 𝒮 B.spine)
  have hℬpriv_le : #ℬpriv ≤ privateRedCount 𝒮 Q R := by
    have hsub : ℬpriv.image Book.spine ⊆ redEdges (privateRedTriangles 𝒮 Q R) R := by
      intro e he
      obtain ⟨B, hBpriv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hBℬ, h2, hpriv⟩ := Finset.mem_filter.mp hBpriv
      obtain ⟨e', he'N, hBeq⟩ := hℬ_mem hBℬ
      subst hBeq
      have he'R : e' ∈ R := (mem_redEdges_iff.mp he'N).2
      have hexQ : ∃ t ∈ Q, e' ∈ triEdges t := by
        by_contra hno
        push Not at hno
        have hsubP : (Bstar ∪ Q).filter (fun r => e' ∈ triEdges r) ⊆
            Bstar.filter (fun r => e' ∈ triEdges r) := by
          intro r hr
          obtain ⟨hrPQ, her⟩ := Finset.mem_filter.mp hr
          rcases Finset.mem_union.mp hrPQ with hrP | hrQ
          · exact Finset.mem_filter.mpr ⟨hrP, her⟩
          · exact absurd her (hno r hrQ)
        have hle1 : #(Bstar.filter (fun r => e' ∈ triEdges r)) ≤ 1 :=
          Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ =>
            eq_of_mem_triEdges_of_packing hBstar.packing.isEdgeDisjoint
              (Finset.mem_filter.mp hs₁).1 (Finset.mem_filter.mp hs₂).1
              (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2
        have hcard_le := (Finset.card_le_card hsubP).trans hle1
        change #((Bstar ∪ Q).filter (fun r => e' ∈ triEdges r)) = 2 at h2
        omega
      obtain ⟨t, htQ, het⟩ := hexQ
      exact mem_redEdges_iff.mpr
        ⟨⟨t, mem_privateRedTriangles_iff.mpr ⟨htQ, e', het, he'R, hpriv⟩, het⟩, he'R⟩
    have hinj : Set.InjOn Book.spine (ℬpriv : Set (Book V)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      obtain ⟨e₁, _, hB₁eq⟩ := hℬ_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)).1
      obtain ⟨e₂, _, hB₂eq⟩ := hℬ_mem (Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)).1
      rw [hB₁eq, hB₂eq] at heq ⊢
      dsimp at heq; subst heq; rfl
    have hcard_h : #(redEdges (privateRedTriangles 𝒮 Q R) R) = privateRedCount 𝒮 Q R := by
      rw [privateRedCount_def]
      exact card_redEdges
        (IsFamilyPacking.mk
          ((privateRedTriangles_subset 𝒮 Q R).trans
            (hQ_surv.subset.trans (survivingTriangles_subset R Bstar)))
          (hQ.isEdgeDisjoint.subset (privateRedTriangles_subset 𝒮 Q R)))
    calc #ℬpriv = #(ℬpriv.image Book.spine) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(redEdges (privateRedTriangles 𝒮 Q R) R) := Finset.card_le_card hsub
      _ = privateRedCount 𝒮 Q R := hcard_h
  have hAdd_sdiff_le : ∀ c : V → Bool,
      #(Add c \ N) ≤ #(ℬpriv.filter (fun B => IsBookActivated c B)) := by
    intro c
    refine card_opposite_edges_le
      (fun B hB => hvalid B (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1) ?_
    intro e he
    obtain ⟨heA, henotN⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heR, T, hTF, heT, hdisjS⟩ := Finset.mem_filter.mp heA
    have hdisjW : Disjoint (triEdges T) W :=
      hdisjS.mono_right Finset.subset_union_left
    have hdisjN : Disjoint (triEdges T) N := by
      rw [Finset.disjoint_left]
      intro f hfT hfN
      obtain ⟨_, _, huniq⟩ := exists_unique_red_edge hTF
      have hfe : f = e :=
        (huniq f ⟨hfT, hN_sub_R hfN⟩).trans (huniq e ⟨heT, heR⟩).symm
      exact henotN (hfe ▸ hfN)
    have hdisjC : Disjoint (triEdges T) (bookCore ℬ) :=
      (Finset.disjoint_union_right.mpr ⟨hdisjW, hdisjN⟩).mono_right hcore_sub
    obtain ⟨B, hBℬ, u, v, x, y, h2, hsp, hpg, hT_eq⟩ :=
      lemma_books_avoiding hvalid hle3 (fun t ht => isNClique_of_mem_coloredTriangles ht)
        hmax hTF hdisjC
    obtain ⟨sp, hspN, hBeq⟩ := hℬ_mem hBℬ
    have hsp_R : s(u, v) ∈ R := by
      have : s(u, v) = sp := hsp.symm.trans (by rw [hBeq])
      rw [this]; exact (mem_redEdges_iff.mp hspN).2
    have hx_pg : ({u, v, x} : Finset V) ∈ B.pages := hpg ▸ by simp
    have hy_pg : ({u, v, y} : Finset V) ∈ B.pages := hpg ▸ by simp
    have hx_PQ : ({u, v, x} : Finset V) ∈ Bstar ∪ Q := by
      rw [hBeq] at hx_pg; exact (Finset.mem_filter.mp hx_pg).1
    have hy_PQ : ({u, v, y} : Finset V) ∈ Bstar ∪ Q := by
      rw [hBeq] at hy_pg; exact (Finset.mem_filter.mp hy_pg).1
    have hxy_tne : ({u, v, x} : Finset V) ≠ {u, v, y} := by
      intro heq
      have : #B.pages = 1 := by rw [hpg, heq]; simp
      omega
    have hx_F : ({u, v, x} : Finset V) ∈ coloredTriangles G' R := by
      rcases Finset.mem_union.mp hx_PQ with h | h
      · exact hBstar.packing.subset h
      · exact survivingTriangles_subset R Bstar (hQ_surv.subset h)
    have hy_F : ({u, v, y} : Finset V) ∈ coloredTriangles G' R := by
      rcases Finset.mem_union.mp hy_PQ with h | h
      · exact hBstar.packing.subset h
      · exact survivingTriangles_subset R Bstar (hQ_surv.subset h)
    obtain ⟨huv, hux, hvx⟩ :=
      triple_ne_of_card_three_rb (mem_coloredTriangles_iff.mp hx_F).1.card_eq
    obtain ⟨_, huy, hvy⟩ :=
      triple_ne_of_card_three_rb (mem_coloredTriangles_iff.mp hy_F).1.card_eq
    have hT_cl := isNClique_of_mem_coloredTriangles hTF
    have hxy_ne : x ≠ y := by
      rcases hT_eq with rfl | rfl <;>
        exact (triple_ne_of_card_three_rb hT_cl.card_eq).2.2
    have hnotR_edge : ∀ {t : Finset V} {f : Sym2 V},
        t ∈ coloredTriangles G' R → s(u, v) ∈ triEdges t → f ∈ triEdges t →
        f ≠ s(u, v) → f ∉ R := by
      intro t f ht huvt hft hne hfR
      obtain ⟨_, _, huniq⟩ := exists_unique_red_edge ht
      exact hne ((huniq f ⟨hft, hfR⟩).trans (huniq s(u, v) ⟨huvt, hsp_R⟩).symm)
    have hux_notR : s(u, x) ∉ R :=
      hnotR_edge hx_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
        (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux⟩) (by simp [hvx.symm, hux.symm])
    have huy_notR : s(u, y) ∉ R :=
      hnotR_edge hy_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
        (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huy⟩) (by simp [hvy.symm, huy.symm])
    have hvx_notR : s(v, x) ∉ R :=
      hnotR_edge hx_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
        (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvx⟩) (by simp [hux.symm, hvx.symm])
    have hvy_notR : s(v, y) ∉ R :=
      hnotR_edge hy_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
        (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvy⟩) (by simp [huy.symm, hvy.symm])
    have he_eq_xy : e = s(x, y) := by
      rcases hT_eq with rfl | rfl
      · rw [triEdges_triple hux huy hxy_ne] at heT
        simp only [mem_insert, mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact absurd heR hux_notR
        · exact absurd heR huy_notR
        · rfl
      · rw [triEdges_triple hvx hvy hxy_ne] at heT
        simp only [mem_insert, mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact absurd heR hvx_notR
        · exact absurd heR hvy_notR
        · rfl
    subst he_eq_xy
    have hxy_edge : s(x, y) ∈ G'.edgeSet := mem_edgeSet_of_mem_triEdges hT_cl heT
    have hxy_adj : G'.Adj x y := G'.mem_edgeSet.mp hxy_edge
    have huv_priv_𝒮 : IsPrivateEdge 𝒮 s(u, v) := by
      rcases Finset.mem_union.mp hx_PQ with hxP | hxQ <;>
        rcases Finset.mem_union.mp hy_PQ with hyP | hyQ
      · exact absurd (eq_of_mem_triEdges_of_packing hBstar.packing.isEdgeDisjoint hxP hyP
          (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
          (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)) hxy_tne
      · have hpriv_surv :=
          lemma_unique hBstar hxP hsp_R (hQ_surv.subset hyQ) hxy_adj heR henotN
        exact hpriv_surv.mono_subfamily h𝒮_sub (hQ.subset hyQ)
          (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
      · have hpriv_surv :=
          lemma_unique hBstar hyP hsp_R (hQ_surv.subset hxQ) hxy_adj.symm
            (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
        exact hpriv_surv.mono_subfamily h𝒮_sub (hQ.subset hxQ)
          (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
      · exact absurd (eq_of_mem_triEdges_of_packing hQ.isEdgeDisjoint hxQ hyQ
          (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
          (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)) hxy_tne
    have hact : IsBookActivated c B := by
      refine ⟨u, v, x, y, hsp, hpg, ?_⟩
      rcases hT_eq with rfl | rfl
      · have hux_T : s(u, x) ∈ triEdges ({u, x, y} : Finset V) :=
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux⟩
        have huy_T : s(u, y) ∈ triEdges ({u, x, y} : Finset V) :=
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huy⟩
        have hux_O' : s(u, x) ∈ O' := by
          have hG' := mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hT_cl hux_T)
          by_contra h; exact hux_notR (Finset.mem_sdiff.mpr ⟨hG', h⟩)
        have huy_O' : s(u, y) ∈ O' := by
          have hG' := mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hT_cl huy_T)
          by_contra h; exact huy_notR (Finset.mem_sdiff.mpr ⟨hG', h⟩)
        have hux_c : c u ≠ c x := fun h =>
          Finset.disjoint_left.mp hdisjS hux_T
            (hS₀_of_O' c _ hux_O' ((isNonCrossing_mk_iff c u x).mpr h))
        have huy_c : c u ≠ c y := fun h =>
          Finset.disjoint_left.mp hdisjS huy_T
            (hS₀_of_O' c _ huy_O' ((isNonCrossing_mk_iff c u y).mpr h))
        exact ⟨eq_of_bool_ne_both hux_c huy_c, Or.inl hux_c⟩
      · have hvx_T : s(v, x) ∈ triEdges ({v, x, y} : Finset V) :=
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvx⟩
        have hvy_T : s(v, y) ∈ triEdges ({v, x, y} : Finset V) :=
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvy⟩
        have hvx_O' : s(v, x) ∈ O' := by
          have hG' := mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hT_cl hvx_T)
          by_contra h; exact hvx_notR (Finset.mem_sdiff.mpr ⟨hG', h⟩)
        have hvy_O' : s(v, y) ∈ O' := by
          have hG' := mem_edgeFinset.mpr (mem_edgeSet_of_mem_triEdges hT_cl hvy_T)
          by_contra h; exact hvy_notR (Finset.mem_sdiff.mpr ⟨hG', h⟩)
        have hvx_c : c v ≠ c x := fun h =>
          Finset.disjoint_left.mp hdisjS hvx_T
            (hS₀_of_O' c _ hvx_O' ((isNonCrossing_mk_iff c v x).mpr h))
        have hvy_c : c v ≠ c y := fun h =>
          Finset.disjoint_left.mp hdisjS hvy_T
            (hS₀_of_O' c _ hvy_O' ((isNonCrossing_mk_iff c v y).mpr h))
        exact ⟨eq_of_bool_ne_both hvx_c hvy_c, Or.inr hvx_c⟩
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBℬ, h2, hsp ▸ huv_priv_𝒮⟩, hact⟩,
      Book.isOppositeEdge_def.mpr ⟨h2, hxy_edge, u, v, x, y, hsp, rfl, hpg⟩⟩
  -- Sum the 4 terms over all `c : V → Bool`
  let M : ℕ := Fintype.card (V → Bool)
  have hM_pos : 0 < M := Fintype.card_pos
  have hsum_O'W :
      2 * ∑ c : V → Bool, #((O' \ W).filter (fun e => isNonCrossing c e = true)) =
        #(O' \ W) * M := by
    have hswap :
        ∑ c : V → Bool, #((O' \ W).filter (fun e => isNonCrossing c e = true)) =
          ∑ e ∈ O' \ W, #(Finset.univ.filter (fun c : V → Bool => isNonCrossing c e = true)) := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      ∑ e ∈ O' \ W, 2 * #(Finset.univ.filter (fun c : V → Bool => isNonCrossing c e = true)) =
          ∑ _e ∈ O' \ W, M := by
        refine Finset.sum_congr rfl fun e he => two_mul_card_nonCrossing ?_
        exact G'.not_isDiag_of_mem_edgeSet
          (mem_edgeFinset.mp (hO'_sub (Finset.mem_sdiff.mp he).1))
      _ = #(O' \ W) * M := by simp
  have hsum_N :
      2 * ∑ c : V → Bool, #(Add c ∩ N) ≤ #Bstar * M := by
    have hle : ∑ c : V → Bool, #(Add c ∩ N) ≤
        ∑ c : V → Bool, #(N.filter (fun e => isNonCrossing c e = true)) :=
      Finset.sum_le_sum fun c _ => Finset.card_le_card (hAdd_inter_sub c)
    have hswap :
        ∑ c : V → Bool, #(N.filter (fun e => isNonCrossing c e = true)) =
          ∑ e ∈ N, #(Finset.univ.filter (fun c : V → Bool => isNonCrossing c e = true)) := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h2N : 2 * ∑ c : V → Bool, #(N.filter (fun e => isNonCrossing c e = true)) = #N * M := by
      rw [hswap, Finset.mul_sum]
      calc
        ∑ e ∈ N, 2 * #(Finset.univ.filter (fun c : V → Bool => isNonCrossing c e = true)) =
            ∑ _e ∈ N, M := by
          refine Finset.sum_congr rfl fun e he => two_mul_card_nonCrossing ?_
          exact G'.not_isDiag_of_mem_edgeSet
            (mem_edgeFinset.mp (Finset.mem_sdiff.mp (hN_sub_R he)).1)
        _ = #N * M := by simp
    rw [hN_card] at h2N
    omega
  have hsum_sdiff :
      8 * ∑ c : V → Bool, #(Add c \ N) ≤ 3 * privateRedCount 𝒮 Q R * M := by
    have hle : ∑ c : V → Bool, #(Add c \ N) ≤
        ∑ c : V → Bool, #(ℬpriv.filter (fun B => IsBookActivated c B)) :=
      Finset.sum_le_sum fun c _ => hAdd_sdiff_le c
    have hswap :
        ∑ c : V → Bool, #(ℬpriv.filter (fun B => IsBookActivated c B)) =
          ∑ B ∈ ℬpriv, #(Finset.univ.filter (fun c : V → Bool =>
            @decide (IsBookActivated c B) (Classical.propDecidable _) = true)) := by
      simp only [Finset.card_filter, decide_eq_true_eq]
      exact Finset.sum_comm
    have h8B :
        8 * ∑ c : V → Bool, #(ℬpriv.filter (fun B => IsBookActivated c B)) =
          3 * #ℬpriv * M := by
      rw [hswap, Finset.mul_sum]
      calc
        ∑ B ∈ ℬpriv, 8 * #(Finset.univ.filter (fun c : V → Bool =>
            @decide (IsBookActivated c B) (Classical.propDecidable _) = true)) =
            ∑ _B ∈ ℬpriv, (3 * M) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          obtain ⟨hBℬ, h2, _⟩ := Finset.mem_filter.mp hB
          exact eight_mul_card_isBookActivated (hvalid B hBℬ) h2
        _ = #ℬpriv * (3 * M) := by simp
        _ = 3 * #ℬpriv * M := by ring
    have hmul : 3 * #ℬpriv * M ≤ 3 * privateRedCount 𝒮 Q R * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_left 3 hℬpriv_le)
    omega
  have hcard_bound : ∀ c : V → Bool,
      #(S₀ c ∪ Add c) ≤
        #W + #((O' \ W).filter (fun e => isNonCrossing c e = true)) +
          #(Add c ∩ N) + #(Add c \ N) := by
    intro c
    have h1 : #(S₀ c ∪ Add c) ≤ #(S₀ c) + #(Add c) := Finset.card_union_le _ _
    have h2 : #(S₀ c) ≤ #W + #((O' \ W).filter (fun e => isNonCrossing c e = true)) :=
      Finset.card_union_le _ _
    have h3 : #(Add c \ N) + #(Add c ∩ N) = #(Add c) := Finset.card_sdiff_add_card_inter _ _
    omega
  have hsum_total :
      8 * ∑ c : V → Bool, #(S₀ c ∪ Add c) + 8 * #Q * M ≤
        (4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q R) * M := by
    have hle_sum :
        ∑ c : V → Bool, #(S₀ c ∪ Add c) ≤
          ∑ c : V → Bool,
            (#W + #((O' \ W).filter (fun e => isNonCrossing c e = true)) +
              #(Add c ∩ N) + #(Add c \ N)) :=
      Finset.sum_le_sum fun c _ => hcard_bound c
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle_sum
    have hO'_split : #(O' \ W) + #W = #O' := Finset.card_sdiff_add_card_eq_card hW_sub_O'
    have hW_eq : #W * M + 2 * #Q * M = 2 * #Bstar * M := by
      have : #W + 2 * #Q = 2 * #Bstar := by omega
      nlinarith
    have hO'W_eq : #(O' \ W) * M + #W * M = #O' * M := by nlinarith
    have hsum_W : M * #W = #W * M := mul_comm _ _
    nlinarith
  -- By averaging, some bipartition `c` achieves the bound.
  have hex_c : ∃ c : V → Bool,
      8 * #(S₀ c ∪ Add c) + 8 * #Q ≤ 4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q R := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _c : V → Bool, (4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q R) <
        ∑ c : V → Bool, (8 * #(S₀ c ∪ Add c) + 8 * #Q) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hall c
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hlt
    have hM_eq : Fintype.card (V → Bool) = M := rfl
    rw [hM_eq] at hlt
    nlinarith
  obtain ⟨c, hc⟩ := hex_c
  exact ⟨S₀ c ∪ Add c, htrans c, hc⟩

/-- **Inequality (I2) on `G'`** (`Tuza.tex:137-140`):
`8 * τ(G') + 8 * |Q| ≤ 4 * |O'| + 12 * |B*| + 3 * h`. -/
theorem bipartition_transversal_bound {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {O' : Finset (Sym2 V)} (hO'_sub : O' ⊆ G'.edgeFinset)
    (h23 : ∀ t ∈ G'.cliqueFinset 3, #(triEdges t ∩ (G'.edgeFinset \ O')) ≤ 1)
    {Bstar 𝒮 Q : Finset (Finset V)}
    (hBstar : IsMaxFamilyPacking G' (coloredTriangles G' (G'.edgeFinset \ O')) Bstar)
    (h𝒮_sub : 𝒮 ⊆ survivingTriangles G' (G'.edgeFinset \ O') Bstar)
    (hQ : IsFamilyPacking G' 𝒮 Q) :
    8 * G'.minTriangleTransversal + 8 * #Q ≤
      4 * #O' + 12 * #Bstar + 3 * privateRedCount 𝒮 Q (G'.edgeFinset \ O') := by
  obtain ⟨E', hE', hcard⟩ := exists_bipartition_transversal hO'_sub h23 hBstar h𝒮_sub hQ
  have hle := hE'.minTriangleTransversal_le
  omega

end BipartitionTransversal

end Papers.arxiv_2609_13831

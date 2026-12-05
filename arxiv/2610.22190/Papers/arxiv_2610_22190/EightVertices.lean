module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Connectivity Bounds for GHZ Graphs", arXiv:2610.22190 (v1),
   https://arxiv.org/abs/2610.22190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Papers.arxiv_2610_22190.Basic
import Papers.arxiv_2610_22190.SixVertices

/-!
# Eight-Vertex Upper Bound for Simple GHZ Graphs

This module formalizes the eight-vertex case of Theorem `thm:six_eight_vertices` from
L. Sunil Chandran and Rishikesh Gajjala, "Connectivity Bounds for GHZ Graphs" (arXiv:2610.22190v1):
every finite simple graph on `8` vertices has matching index at most `3`.

## Main declarations

* `matchingIndex_le_three_of_card_eq_eight`: if `Fintype.card V = 8`, then `G.matchingIndex ≤ 3`.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u

/-! ### 1. Simple GHZ Graphs on `Fin 8`, Relabeling, and Small-Set Weight Lemmas -/

private structure GhzSimple8 where
  G : SimpleGraph (Fin 8)
  c : Sym2 (Fin 8) → ℕ
  w : Sym2 (Fin 8) → ℂ
  hghz : (Graph.ofSimpleGraph G).IsGhzGraph c w

private def GhzSimple8.hasColor (S : GhzSimple8) (x y : Fin 8) (k : ℕ) : Prop :=
  S.G.Adj x y ∧ S.c s(x, y) = k

private theorem GhzSimple8.hasColor_symm {S : GhzSimple8} {x y : Fin 8} {k : ℕ}
    (h : S.hasColor x y k) : S.hasColor y x k :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

private theorem GhzSimple8.hasColor_ne {S : GhzSimple8} {x y : Fin 8} {k : ℕ}
    (h : S.hasColor x y k) : x ≠ y :=
  h.1.ne

private theorem GhzSimple8.hasColor_unique {S : GhzSimple8} {x y : Fin 8} {k₁ k₂ : ℕ}
    (h1 : S.hasColor x y k₁) (h2 : S.hasColor x y k₂) : k₁ = k₂ :=
  h1.2.symm.trans h2.2

private theorem GhzSimple8.not_hasColor_of_hasColor_ne {S : GhzSimple8} {x y : Fin 8}
    {k₁ k₂ : ℕ} (h : S.hasColor x y k₁) (hne : k₁ ≠ k₂) : ¬ S.hasColor x y k₂ :=
  fun h2 ↦ hne (S.hasColor_unique h h2)

private theorem GhzSimple8.weight_ne_zero_of_hasColor {S : GhzSimple8} {x y : Fin 8} {k : ℕ}
    (h : S.hasColor x y k) : S.w s(x, y) ≠ 0 := by
  have he : s(x, y) ∈ E(Graph.ofSimpleGraph S.G) := by
    rw [Graph.edgeSet_ofSimpleGraph]; exact h.1
  exact S.hghz.weight_ne_zero he

private def GhzSimple8.IsMonoPM (S : GhzSimple8) (k : ℕ) (f : Fin 8 → Fin 8) : Prop :=
  (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧ (∀ x, S.hasColor x (f x) k)

private theorem GhzSimple8.IsMonoPM.injective {S : GhzSimple8} {k : ℕ} {f : Fin 8 → Fin 8}
    (hf : S.IsMonoPM k f) : Function.Injective f :=
  Function.LeftInverse.injective hf.1

private theorem GhzSimple8.IsMonoPM.disjoint_of_ne {S : GhzSimple8} {k₁ k₂ : ℕ}
    {f₁ f₂ : Fin 8 → Fin 8} (hf₁ : S.IsMonoPM k₁ f₁) (hf₂ : S.IsMonoPM k₂ f₂)
    (hne : k₁ ≠ k₂) (x : Fin 8) : f₁ x ≠ f₂ x := by
  intro heq
  exact hne (S.hasColor_unique (hf₁.2.2 x) (heq ▸ hf₂.2.2 x))

private theorem GhzSimple8.exists_isMonoPM_of_nonempty (S : GhzSimple8) {k : ℕ}
    (hne : ((Graph.ofSimpleGraph S.G).matchingsOfColoring S.c (fun _ ↦ k)).Nonempty) :
    ∃ f : Fin 8 → Fin 8, S.IsMonoPM k f := by
  classical
  obtain ⟨M, hM⟩ := hne
  have hM' := ((Graph.ofSimpleGraph S.G).mem_matchingsOfColoring_iff S.c (fun _ ↦ k) M).1 hM
  have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
  have hpair : ∀ x : Fin 8, ∃ y : Fin 8, ∃ e ∈ M,
      (Graph.ofSimpleGraph S.G).IsLink e.1 x y ∧ S.c e.1 = k := by
    intro x
    obtain ⟨e, heM, ⟨y, hxy⟩, hec⟩ := hM'.2 ⟨x, trivial⟩
    exact ⟨y, e, heM, hxy, hec⟩
  let f : Fin 8 → Fin 8 := fun x ↦ Classical.choose (hpair x)
  have hf_spec (x : Fin 8) : ∃ e ∈ M, (Graph.ofSimpleGraph S.G).IsLink e.1 x (f x) ∧ S.c e.1 = k :=
    Classical.choose_spec (hpair x)
  refine ⟨f, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨e₁, he₁M, hxy₁, _⟩ := hf_spec x
    obtain ⟨e₂, he₂M, hxy₂, _⟩ := hf_spec (f x)
    have heq : e₁ = e₂ := hmatch.eq_of_inc he₁M he₂M hxy₁.inc_right hxy₂.inc_left
    exact (heq ▸ hxy₁.symm).right_unique hxy₂ |>.symm
  · obtain ⟨e, _, hxy, _⟩ := hf_spec x
    rw [Graph.ofSimpleGraph_isLink] at hxy
    have hadj : S.G.Adj x (f x) := by
      simpa only [SimpleGraph.mem_edgeSet, hxy.1] using hxy.2
    exact hadj.ne.symm
  · obtain ⟨e, _, hxy, hec⟩ := hf_spec x
    rw [Graph.ofSimpleGraph_isLink] at hxy
    exact ⟨by simpa only [SimpleGraph.mem_edgeSet, hxy.1] using hxy.2, hxy.1 ▸ hec⟩

private theorem isPerfectMatching_image_of_iso {A B EA EB : Type*} {G₁ : Graph A EA}
    {G₂ : Graph B EB} (ψ : G₁.Iso G₂) {N : Set E(G₁)} (hN : G₁.IsPerfectMatching N) :
    G₂.IsPerfectMatching (ψ.edgeEquiv '' N) := by
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def] at hN ⊢
  have hxy (y : V(G₂)) : (ψ.vertexEquiv (ψ.vertexEquiv.symm y)).1 = y.1 :=
    congrArg Subtype.val (ψ.vertexEquiv.apply_symm_apply y)
  refine ⟨⟨?_, ?_⟩, fun v ↦ let ⟨e, heN, hev⟩ := hN.2 (ψ.vertexEquiv.symm v)
    ⟨ψ.edgeEquiv e, ⟨e, heN, rfl⟩,
      by simpa only [Equiv.apply_symm_apply] using (ψ.map_inc_iff e _).2 hev⟩⟩
  · rintro _ ⟨e, he, rfl⟩ y hy
    by_cases hy2 : y ∈ V(G₂)
    · exact hN.1.1 e he (ψ.vertexEquiv.symm ⟨y, hy2⟩).1 <| by
        rw [← Graph.isLink_self_iff, ← ψ.map_isLink_iff, Graph.isLink_self_iff,
          hxy ⟨y, hy2⟩]
        exact hy
    · exact hy2 hy.vertex_mem
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hef y ⟨hey, hfy⟩
    let x := ψ.vertexEquiv.symm ⟨y, hey.vertex_mem⟩
    exact hN.1.2 e he f hf (fun h ↦ hef (congrArg ψ.edgeEquiv h)) x.1
      ⟨(ψ.map_inc_iff e x).1 ((hxy ⟨y, hey.vertex_mem⟩).symm ▸ hey),
       (ψ.map_inc_iff f x).1 ((hxy ⟨y, hey.vertex_mem⟩).symm ▸ hfy)⟩

private theorem isGhzGraph_of_iso {V E V' E' : Type*} {G : Graph V E} {H : Graph V' E'}
    [Finite E(G)] [Finite E(H)] (φ : G.Iso H) {c : E → ℕ} {w : E → ℂ}
    {c' : E' → ℕ} {w' : E' → ℂ} (hghz : H.IsGhzGraph c' w')
    (hc : ∀ e : E(G), c e.1 = c' (φ.edgeEquiv e).1)
    (hw : ∀ e : E(G), w e.1 = w' (φ.edgeEquiv e).1) :
    G.IsGhzGraph c w := by
  classical
  have hpm_iff (M : Set E(G)) : H.IsPerfectMatching (φ.edgeEquiv '' M) ↔ G.IsPerfectMatching M :=
    ⟨fun h ↦ by simpa [Set.image_image, Graph.Iso.symm_edgeEquiv_apply_edgeEquiv] using
      isPerfectMatching_image_of_iso φ.symm h, isPerfectMatching_image_of_iso φ⟩
  have hmc (vc : V(G) → ℕ) : H.matchingsOfColoring c' (vc ∘ φ.vertexEquiv.symm) =
      (fun M ↦ φ.edgeEquiv '' M) '' G.matchingsOfColoring c vc := by
    ext M'
    rw [H.mem_matchingsOfColoring_iff]
    refine ⟨fun ⟨hpm', hcov'⟩ ↦ ⟨φ.edgeEquiv.symm '' M',
        (G.mem_matchingsOfColoring_iff _ _ _).2
          ⟨(hpm_iff _).1 (by simpa [Set.image_image] using hpm'), fun v ↦ ?_⟩,
        by ext; simp⟩,
      fun ⟨M, hM, hMM'⟩ ↦ ?_⟩
    · obtain ⟨e', he', he'v, he'c⟩ := hcov' (φ.vertexEquiv v)
      have hc'' := hc (φ.edgeEquiv.symm e')
      simp only [Equiv.apply_symm_apply] at hc''
      exact ⟨φ.edgeEquiv.symm e', ⟨e', he', rfl⟩,
        (φ.map_inc_iff _ v).1 (by simpa using he'v), by simpa using hc''.trans he'c⟩
    · obtain ⟨hpm, hcov⟩ := (G.mem_matchingsOfColoring_iff _ _ _).1 hM
      dsimp only at hMM'; subst hMM'
      refine ⟨(hpm_iff M).2 hpm, fun v' ↦ ?_⟩
      obtain ⟨e, heM, hev, hec⟩ := hcov (φ.vertexEquiv.symm v')
      exact ⟨φ.edgeEquiv e, ⟨e, heM, rfl⟩,
        by simpa only [Equiv.apply_symm_apply] using (φ.map_inc_iff e _).2 hev,
        by rw [← hc e, hec]; rfl⟩
  have hmw (M : Set E(G)) : H.matchingWeight w' (φ.edgeEquiv '' M) = G.matchingWeight w M := by
    rw [Graph.matchingWeight_def, Graph.matchingWeight_def,
      show (Set.toFinite (φ.edgeEquiv '' M)).toFinset =
        (Set.toFinite M).toFinset.image φ.edgeEquiv by
        ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_image]; rfl,
      Finset.prod_image fun _ _ _ _ h ↦ φ.edgeEquiv.injective h]
    exact Finset.prod_congr rfl fun e _ ↦ (hw e).symm
  have hcw (vc : V(G) → ℕ) :
      G.coloringWeight c w vc = H.coloringWeight c' w' (vc ∘ φ.vertexEquiv.symm) := by
    rw [Graph.coloringWeight_def, Graph.coloringWeight_def, hmc vc,
      show (Set.toFinite ((fun M ↦ φ.edgeEquiv '' M) '' G.matchingsOfColoring c vc)).toFinset =
        (Set.toFinite (G.matchingsOfColoring c vc)).toFinset.image (fun M ↦ φ.edgeEquiv '' M) by
        ext; simp,
      Finset.sum_image fun _ _ _ _ h ↦ φ.edgeEquiv.injective.image_injective h]
    exact Finset.sum_congr rfl fun M _ ↦ (hmw M).symm
  have hmono_iff (vc : V(G) → ℕ) :
      Graph.IsMonochromaticColoring (vc ∘ φ.vertexEquiv.symm) ↔
        Graph.IsMonochromaticColoring vc := by
    rw [Graph.isMonochromaticColoring_def, Graph.isMonochromaticColoring_def]
    exact ⟨fun h u v ↦ by
        simpa [Equiv.symm_apply_apply] using h (φ.vertexEquiv u) (φ.vertexEquiv v),
      fun h _ _ ↦ h _ _⟩
  refine (Graph.isGhzGraph_def G c w).2 ⟨fun e he ↦ ?_, fun vc hne hm ↦ ?_, fun vc hnm ↦ ?_⟩
  · rw [hw ⟨e, he⟩]; exact hghz.weight_ne_zero (φ.edgeEquiv ⟨e, he⟩).2
  · rw [hcw vc]
    have hne' : (H.matchingsOfColoring c' (vc ∘ φ.vertexEquiv.symm)).Nonempty := by
      rw [hmc vc]; exact hne.image _
    exact hghz.monochromatic_weight_eq_one hne' ((hmono_iff vc).2 hm)
  · rw [hcw vc]
    exact hghz.nonmonochromatic_weight_eq_zero (fun h ↦ hnm ((hmono_iff vc).1 h))

private def GhzSimple8.relabel (S : GhzSimple8) (σ : Equiv.Perm (Fin 8)) : GhzSimple8 where
  G := S.G.comap σ
  c := fun e ↦ S.c (Sym2.map σ e)
  w := fun e ↦ S.w (Sym2.map σ e)
  hghz := by
    have hmap_mem (e : Sym2 (Fin 8)) :
        e ∈ E(Graph.ofSimpleGraph (S.G.comap σ)) ↔ Sym2.map σ e ∈ E(Graph.ofSimpleGraph S.G) := by
      rw [Graph.edgeSet_ofSimpleGraph, Graph.edgeSet_ofSimpleGraph]
      induction e using Sym2.ind with
      | _ x y => simp [SimpleGraph.comap]
    let edgeEq : E(Graph.ofSimpleGraph (S.G.comap σ)) ≃ E(Graph.ofSimpleGraph S.G) :=
      { toFun := fun e ↦ ⟨Sym2.map σ e.1, (hmap_mem e.1).1 e.2⟩
        invFun := fun e ↦ ⟨Sym2.map σ.symm e.1, (hmap_mem _).2 (by
          rw [Sym2.map_map]; simpa using e.2)⟩
        left_inv := fun e ↦ Subtype.ext (by dsimp only; rw [Sym2.map_map]; simp)
        right_inv := fun e ↦ Subtype.ext (by dsimp only; rw [Sym2.map_map]; simp) }
    let φ : (Graph.ofSimpleGraph (S.G.comap σ)).Iso (Graph.ofSimpleGraph S.G) :=
      { vertexEquiv := ⟨fun x ↦ ⟨σ x.1, trivial⟩, fun y ↦ ⟨σ.symm y.1, trivial⟩,
          fun _ ↦ Subtype.ext (σ.symm_apply_apply _),
          fun _ ↦ Subtype.ext (σ.apply_symm_apply _)⟩
        edgeEquiv := edgeEq
        map_isLink_iff := fun e x y ↦ by
          simp only [Graph.ofSimpleGraph_isLink, Equiv.coe_fn_mk, edgeEq]
          rw [show s(σ x.1, σ y.1) = Sym2.map σ s(x.1, y.1) from rfl,
            (Sym2.map.injective σ.injective).eq_iff]
          have h1 : e.1 ∈ (S.G.comap σ).edgeSet := by
            simpa only [Graph.edgeSet_ofSimpleGraph] using e.2
          have h2 : Sym2.map σ e.1 ∈ S.G.edgeSet := by
            simpa only [Graph.edgeSet_ofSimpleGraph] using (hmap_mem e.1).1 e.2
          exact ⟨fun h ↦ ⟨h.1, h1⟩, fun h ↦ ⟨h.1, h2⟩⟩ }
    exact isGhzGraph_of_iso φ S.hghz (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem GhzSimple8.relabel_hasColor (S : GhzSimple8) (σ : Equiv.Perm (Fin 8))
    (x y : Fin 8) (k : ℕ) :
    (S.relabel σ).hasColor x y k ↔ S.hasColor (σ x) (σ y) k :=
  Iff.rfl

private theorem GhzSimple8.relabel_isMonoPM (S : GhzSimple8) (σ : Equiv.Perm (Fin 8))
    {k : ℕ} {f : Fin 8 → Fin 8} (hf : S.IsMonoPM k f) :
    (S.relabel σ).IsMonoPM k (fun x ↦ σ.symm (f (σ x))) := by
  refine ⟨fun x ↦ by simp [hf.1], fun x h ↦ hf.2.1 (σ x) (by simpa using congrArg σ h),
    fun x ↦ ?_⟩
  rw [relabel_hasColor, Equiv.apply_symm_apply]
  exact hf.2.2 (σ x)

private theorem GhzSimple8.inducedColoringWeight_pair (S : GhzSimple8) {x y : Fin 8} {k : ℕ}
    (h : S.hasColor x y k) :
    inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w {x, y} k = S.w s(x, y) := by
  refine inducedColoringWeight_pair_of_unique (Graph.ofSimpleGraph S.G) S.c S.w h.1.ne
    (by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, h.1⟩) h.2 fun f hf _ ↦ ?_
  rw [Graph.ofSimpleGraph_isLink] at hf
  exact hf.1

private theorem GhzSimple8.inducedColoringWeight_pair_ne_zero (S : GhzSimple8) {x y : Fin 8}
    {k : ℕ} (h : S.hasColor x y k) :
    inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w {x, y} k ≠ 0 := by
  rw [S.inducedColoringWeight_pair h]
  exact S.weight_ne_zero_of_hasColor h

private theorem GhzSimple8.inducedColoringWeight_four_ne_zero (S : GhzSimple8)
    {a b c' d : Fin 8} {k : ℕ}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d) (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d)
    (h1 : S.hasColor a b k) (h2 : S.hasColor c' d k)
    (hno1 : ¬ (S.hasColor a c' k ∧ S.hasColor b d k))
    (hno2 : ¬ (S.hasColor a d k ∧ S.hasColor b c' k)) :
    inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w
      ({a, b, c', d} : Set (Fin 8)) k ≠ 0 := by
  classical
  let A : Set (Fin 8) := {a, b, c', d}
  let H := (Graph.ofSimpleGraph S.G).induce A
  have : Finite E(H) := finite_edgeSet_induce (Graph.ofSimpleGraph S.G) A
  have haA : a ∈ A := by simp [A]
  have hbA : b ∈ A := by simp [A]
  have hcA : c' ∈ A := by simp [A]
  have hdA : d ∈ A := by simp [A]
  let e1 : E(H) := ⟨s(a, b), (Graph.edgeSet_induce _ _).symm ▸
    ⟨a, b, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, h1.1⟩, haA, hbA⟩⟩
  let e2 : E(H) := ⟨s(c', d), (Graph.edgeSet_induce _ _).symm ▸
    ⟨c', d, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, h2.1⟩, hcA, hdA⟩⟩
  let M0 : Set E(H) := {e1, e2}
  have hM0_uniq : H.matchingsOfColoring S.c (fun _ ↦ k) = {M0} := by
    ext M
    rw [Graph.mem_matchingsOfColoring_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpm, hcov⟩
      have hmatch := (Graph.isPerfectMatching_def.1 hpm).1
      have hmate : ∀ x : V(H), ∃ y ∈ A, ∃ e ∈ M,
          H.IsLink e.1 x.1 y ∧ S.hasColor x.1 y k ∧ e.1 = s(x.1, y) := fun x ↦ by
        obtain ⟨e, heM, ⟨y, hxy⟩, hec⟩ := hcov x
        have hxy1 := hxy.1; rw [Graph.ofSimpleGraph_isLink] at hxy1
        exact ⟨y, hxy.2.2, e, heM, hxy,
          ⟨by simpa only [SimpleGraph.mem_edgeSet, hxy1.1] using hxy1.2, hxy1.1 ▸ hec⟩, hxy1.1⟩
      have hdisj_end {ea eb : E(H)} {u v x y : Fin 8} (hea : ea ∈ M) (heb : eb ∈ M)
          (hla : H.IsLink ea.1 u v) (hlb : H.IsLink eb.1 x y) (hxu : x ≠ u) (hxv : x ≠ v) :
          y ≠ u ∧ y ≠ v := by
        refine ⟨fun hyu ↦ ?_, fun hyv ↦ ?_⟩
        · have hl := (hmatch.eq_of_inc heb hea (hyu ▸ hlb.inc_right) hla.inc_left) ▸ hlb
          exact (hl.left_eq_or_eq hla).elim hxu hxv
        · have hl := (hmatch.eq_of_inc heb hea (hyv ▸ hlb.inc_right) hla.inc_right) ▸ hlb
          exact (hl.left_eq_or_eq hla).elim hxu hxv
      obtain ⟨ya, hyaA, ea, heaM, hlinka, hcola, heqa⟩ := hmate ⟨a, haA⟩
      rcases hyaA with hya | hya | hya | hya
      · exact (hcola.1.ne.symm hya).elim
      · rw [hya] at hlinka heqa
        obtain ⟨yc, hycA, ec, hecM, hlinkc, hcolc, heqc⟩ := hmate ⟨c', hcA⟩
        have ⟨hca, hcb⟩ := hdisj_end heaM hecM hlinka hlinkc hac.symm hbc.symm
        have hyc_eq : yc = d := by
          rcases hycA with h | h | h | h
          · exact (hca h).elim
          · exact (hcb h).elim
          · exact (hcolc.1.ne.symm h).elim
          · exact h
        rw [hyc_eq] at hlinkc heqc
        have hea_eq : ea = e1 := Subtype.ext heqa
        have hec_eq : ec = e2 := Subtype.ext heqc
        ext f
        refine ⟨fun hfM ↦ ?_, fun hfM0 ↦ by rcases hfM0 with rfl | rfl <;>
          [exact hea_eq ▸ heaM; exact hec_eq ▸ hecM]⟩
        obtain ⟨u, _, huv⟩ := H.exists_isLink_of_mem_edgeSet f.2
        rcases huv.2.1 with hu | hu | hu | hu <;> rw [hu] at huv
        · exact Or.inl (hea_eq ▸ hmatch.eq_of_inc hfM heaM huv.inc_left hlinka.inc_left)
        · exact Or.inl (hea_eq ▸ hmatch.eq_of_inc hfM heaM huv.inc_left hlinka.inc_right)
        · exact Or.inr (hec_eq ▸ hmatch.eq_of_inc hfM hecM huv.inc_left hlinkc.inc_left)
        · exact Or.inr (hec_eq ▸ hmatch.eq_of_inc hfM hecM huv.inc_left hlinkc.inc_right)
      · rw [hya] at hlinka hcola
        obtain ⟨yb, hybA, eb, hebM, hlinkb, hcolb, _⟩ := hmate ⟨b, hbA⟩
        have ⟨hba, hbc'⟩ := hdisj_end heaM hebM hlinka hlinkb hab.symm hbc
        have hyb_eq : yb = d := by
          rcases hybA with h | h | h | h
          · exact (hba h).elim
          · exact (hcolb.1.ne.symm h).elim
          · exact (hbc' h).elim
          · exact h
        exact (hno1 ⟨hcola, hyb_eq ▸ hcolb⟩).elim
      · rw [hya] at hlinka hcola
        obtain ⟨yb, hybA, eb, hebM, hlinkb, hcolb, _⟩ := hmate ⟨b, hbA⟩
        have ⟨hba, hbd'⟩ := hdisj_end heaM hebM hlinka hlinkb hab.symm hbd
        have hyb_eq : yb = c' := by
          rcases hybA with h | h | h | h
          · exact (hba h).elim
          · exact (hcolb.1.ne.symm h).elim
          · exact h
          · exact (hbd' h).elim
        exact (hno2 ⟨hcola, hyb_eq ▸ hcolb⟩).elim
    · rintro rfl
      have hlink1 : H.IsLink e1.1 a b :=
        ⟨by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, h1.1⟩, haA, hbA⟩
      have hlink2 : H.IsLink e2.1 c' d :=
        ⟨by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, h2.1⟩, hcA, hdA⟩
      have hcov : ∀ v : V(H), ∃ e ∈ M0, H.Inc e.1 v.1 ∧ S.c e.1 = k := fun ⟨v, hv⟩ ↦ by
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨e1, Or.inl rfl, hlink1.inc_left, h1.2⟩
        · exact ⟨e1, Or.inl rfl, hlink1.inc_right, h1.2⟩
        · exact ⟨e2, Or.inr rfl, hlink2.inc_left, h2.2⟩
        · exact ⟨e2, Or.inr rfl, hlink2.inc_right, h2.2⟩
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
        let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩
      · intro e _ x hx
        have hx1 := hx.1; rw [Graph.ofSimpleGraph_isLink] at hx1
        exact (show S.G.Adj x x by simpa only [SimpleGraph.mem_edgeSet, hx1.1] using hx1.2).ne rfl
      · intro e he f hf hef x ⟨hx1, hx2⟩
        have hmem {u v : Fin 8} {g : E(H)} (hg : g.1 = s(u, v)) (hinc : H.Inc g.1 x) :
            x = u ∨ x = v := by
          obtain ⟨w, hw⟩ := hinc; have hw1 := hw.1; rw [Graph.ofSimpleGraph_isLink] at hw1
          exact Sym2.mem_iff.1 (by rw [← hg, hw1.1]; exact Sym2.mem_mk_left x w)
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact (hef rfl).elim
        · rcases hmem rfl hx1 with rfl | rfl <;> rcases hmem rfl hx2 with h | h <;>
            first | exact hac h | exact had h | exact hbc h | exact hbd h
        · rcases hmem rfl hx2 with rfl | rfl <;> rcases hmem rfl hx1 with h | h <;>
            first | exact hac h | exact had h | exact hbc h | exact hbd h
        · exact (hef rfl).elim
  rw [inducedColoringWeight_def, H.coloringWeight_eq_single S.c S.w hM0_uniq]
  exact H.matchingWeight_ne_zero (fun e he ↦ S.hghz.weight_ne_zero
    ((Graph.ofSimpleGraph S.G).induce_le (Set.subset_univ A) |>.edgeSet_mono he)) M0

private theorem GhzSimple8.inducedColoringWeight_four_forces (S : GhzSimple8)
    {a b c' d : Fin 8} {k : ℕ}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d) (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d)
    (h1 : S.hasColor a b k) (h2 : S.hasColor c' d k)
    (hno2 : ¬ (S.hasColor a d k ∧ S.hasColor b c' k))
    (hzero : inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w
      ({a, b, c', d} : Set (Fin 8)) k = 0) :
    S.hasColor a c' k ∧ S.hasColor b d k := by
  by_contra hno1
  exact S.inducedColoringWeight_four_ne_zero hab hac had hbc hbd hcd h1 h2 hno1 hno2 hzero

private theorem GhzSimple8.mul_two_eq_zero (S : GhzSimple8) {A B : Set (Fin 8)}
    {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (hU : A ∪ B = Set.univ) :
    inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w A k₁ *
      inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w B k₂ = 0 := by
  classical
  let H := Graph.ofSimpleGraph S.G
  have hB_eq : V(H) \ A = B := by
    ext x
    simp only [Graph.vertexSet_ofSimpleGraph, Set.mem_sdiff, Set.mem_univ, true_and, H]
    refine ⟨fun hxA ↦ ?_, fun hxB ↦ hdisj.notMem_of_mem_right hxB⟩
    have : x ∈ A ∪ B := by rw [hU]; trivial
    exact this.resolve_left hxA
  have hmul := coloringWeight_eq_mul_of_ite H S.c S.w (S := A) (Set.subset_univ A) hk
  rw [hB_eq] at hmul
  rw [← hmul]
  refine S.hghz.nonmonochromatic_weight_eq_zero fun hmono ↦ ?_
  rw [Graph.isMonochromaticColoring_def] at hmono
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hEq := hmono ⟨a, trivial⟩ ⟨b, trivial⟩
  simp only [ha, ↓reduceIte, hdisj.notMem_of_mem_right hb] at hEq
  exact hk hEq

private theorem GhzSimple8.mul_three_eq_zero (S : GhzSimple8) {A B C : Set (Fin 8)}
    {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hU : A ∪ B ∪ C = Set.univ) :
    inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w A k₁ *
      inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w B k₂ *
      inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w C k₃ = 0 := by
  classical
  let H := Graph.ofSimpleGraph S.G
  have hC_eq : V(H) \ (A ∪ B) = C := by
    ext x
    simp only [Graph.vertexSet_ofSimpleGraph, Set.mem_sdiff, Set.mem_univ, true_and, H]
    refine ⟨fun hxAB ↦ ?_, fun hxC h ↦ h.elim (fun ha ↦ hAC.notMem_of_mem_left ha hxC)
      (fun hb ↦ hBC.notMem_of_mem_left hb hxC)⟩
    have : x ∈ A ∪ B ∪ C := by rw [hU]; trivial
    exact this.resolve_left hxAB
  have hmul := coloringWeight_eq_mul_of_ite_three H S.c S.w (S₁ := A) (S₂ := B)
    (Set.subset_univ A) (Set.subset_univ B) hAB h12 h13 h23
  rw [hC_eq] at hmul
  rw [← hmul]
  refine S.hghz.nonmonochromatic_weight_eq_zero fun hmono ↦ ?_
  rw [Graph.isMonochromaticColoring_def] at hmono
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hEq := hmono ⟨a, trivial⟩ ⟨b, trivial⟩
  simp only [ha, ↓reduceIte, hAB.notMem_of_mem_right hb, hb] at hEq
  exact h12 hEq

private theorem GhzSimple8.IsMonoPM.edge {S : GhzSimple8} {k : ℕ} {f : Fin 8 → Fin 8}
    (hf : S.IsMonoPM k f) (x y : Fin 8) (h : f x = y) : S.hasColor x y k :=
  h ▸ hf.2.2 x

private theorem GhzSimple8.two_four_contra (S : GhzSimple8) (a b c d e f g h : Fin 8) {c1 c2 : ℕ}
    (hc12 : c1 ≠ c2)
    (hpart : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      (e ≠ f ∧ e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h ∧ g ≠ h) ∧
      (∀ x : Fin 8, (x = a ∨ x = b ∨ x = c ∨ x = d) → ¬ (x = e ∨ x = f ∨ x = g ∨ x = h)) ∧
      (∀ x : Fin 8, (x = a ∨ x = b ∨ x = c ∨ x = d) ∨ (x = e ∨ x = f ∨ x = g ∨ x = h)))
    (hA1 : S.hasColor a b c1) (hA2 : S.hasColor c d c1)
    (hAno1 : ¬ (S.hasColor a c c1 ∧ S.hasColor b d c1))
    (hAno2 : ¬ (S.hasColor a d c1 ∧ S.hasColor b c c1))
    (hB1 : S.hasColor e f c2) (hB2 : S.hasColor g h c2)
    (hBno1 : ¬ (S.hasColor e g c2 ∧ S.hasColor f h c2))
    (hBno2 : ¬ (S.hasColor e h c2 ∧ S.hasColor f g c2)) : False := by
  have hmul := S.mul_two_eq_zero (A := {a, b, c, d}) (B := {e, f, g, h}) hc12
    ⟨a, by simp⟩ ⟨e, by simp⟩
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      exact hpart.2.2.1 x hx1 hx2)
    (Set.ext fun x ↦ by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact hpart.2.2.2 x)
  have hwA := S.inducedColoringWeight_four_ne_zero hpart.1.1 hpart.1.2.1 hpart.1.2.2.1
    hpart.1.2.2.2.1 hpart.1.2.2.2.2.1 hpart.1.2.2.2.2.2 hA1 hA2 hAno1 hAno2
  have hwB := S.inducedColoringWeight_four_ne_zero hpart.2.1.1 hpart.2.1.2.1 hpart.2.1.2.2.1
    hpart.2.1.2.2.2.1 hpart.2.1.2.2.2.2.1 hpart.2.1.2.2.2.2.2 hB1 hB2 hBno1 hBno2
  exact mul_ne_zero hwA hwB hmul

private theorem GhzSimple8.two_two_four_contra (S : GhzSimple8) (p q u v a b c d : Fin 8)
    {c1 c2 c3 : ℕ} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hpart : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      (∀ x : Fin 8, (x = p ∨ x = q) → ¬ (x = u ∨ x = v)) ∧
      (∀ x : Fin 8, (x = p ∨ x = q) → ¬ (x = a ∨ x = b ∨ x = c ∨ x = d)) ∧
      (∀ x : Fin 8, (x = u ∨ x = v) → ¬ (x = a ∨ x = b ∨ x = c ∨ x = d)) ∧
      (∀ x : Fin 8, (x = p ∨ x = q) ∨ (x = u ∨ x = v) ∨ (x = a ∨ x = b ∨ x = c ∨ x = d)))
    (hP : S.hasColor p q c1) (hQ : S.hasColor u v c2)
    (hC1 : S.hasColor a b c3) (hC2 : S.hasColor c d c3)
    (hno1 : ¬ (S.hasColor a c c3 ∧ S.hasColor b d c3))
    (hno2 : ¬ (S.hasColor a d c3 ∧ S.hasColor b c c3)) : False := by
  have hmul := S.mul_three_eq_zero (A := {p, q}) (B := {u, v}) (C := {a, b, c, d})
    h12 h13 h23 ⟨p, by simp⟩ ⟨u, by simp⟩
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      exact hpart.2.1 x hx1 hx2)
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      exact hpart.2.2.1 x hx1 hx2)
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      exact hpart.2.2.2.1 x hx1 hx2)
    (Set.ext fun x ↦ by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases hpart.2.2.2.2 x with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
  have hwP := S.inducedColoringWeight_pair_ne_zero hP
  have hwQ := S.inducedColoringWeight_pair_ne_zero hQ
  have hwC := S.inducedColoringWeight_four_ne_zero hpart.1.1 hpart.1.2.1 hpart.1.2.2.1
    hpart.1.2.2.2.1 hpart.1.2.2.2.2.1 hpart.1.2.2.2.2.2 hC1 hC2 hno1 hno2
  exact mul_ne_zero (mul_ne_zero hwP hwQ) hwC hmul

/-! ### 2. Union of Two Edge-Disjoint Perfect Matchings on `Fin 8` -/

private def pmRed (x : Fin 8) : Fin 8 :=
  if x.1 % 2 = 0 then x + 1 else x - 1

private def pmGreenCycle (x : Fin 8) : Fin 8 :=
  if x.1 % 2 = 0 then x - 1 else x + 1

private def pmGreenFour : Fin 8 → Fin 8
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4

private def altWalk (f₁ f₂ : Fin 8 → Fin 8) (x₀ : Fin 8) : ℕ → Fin 8
  | 0 => x₀
  | n + 1 => if n % 2 = 0 then f₁ (altWalk f₁ f₂ x₀ n) else f₂ (altWalk f₁ f₂ x₀ n)

private theorem altWalk_ne_of_odd_sub {f₁ f₂ : Fin 8 → Fin 8}
    (h1 : ∀ x, f₁ (f₁ x) = x) (h2 : ∀ x, f₂ (f₂ x) = x)
    (h1ne : ∀ x, f₁ x ≠ x) (h2ne : ∀ x, f₂ x ≠ x) (x₀ : Fin 8) :
    ∀ d m n, n - m = d → m < n → d % 2 = 1 → altWalk f₁ f₂ x₀ m ≠ altWalk f₁ f₂ x₀ n := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m n hsub hlt hodd heq
    by_cases hd1 : d = 1
    · have hn : n = m + 1 := by omega
      subst hn
      simp only [altWalk] at heq
      split_ifs at heq
      · exact h1ne _ heq.symm
      · exact h2ne _ heq.symm
    · have hmlt : m + 1 < n - 1 := by omega
      have hsub' : (n - 1) - (m + 1) = d - 2 := by omega
      have hodd' : (d - 2) % 2 = 1 := by omega
      have hn1 : n = (n - 1) + 1 := by omega
      have heq' : altWalk f₁ f₂ x₀ (m + 1) = altWalk f₁ f₂ x₀ (n - 1) := by
        have hstep : altWalk f₁ f₂ x₀ n =
            if (n - 1) % 2 = 0 then f₁ (altWalk f₁ f₂ x₀ (n - 1))
            else f₂ (altWalk f₁ f₂ x₀ (n - 1)) := by
          conv_lhs => rw [hn1, altWalk]
        have hpar : (n - 1) % 2 = m % 2 := by omega
        rw [hpar] at hstep
        simp only [altWalk]
        split_ifs with hm
        · simp only [hm, ↓reduceIte] at hstep
          have := congrArg f₁ (heq.trans hstep)
          simpa only [h1] using this
        · simp only [hm, ↓reduceIte] at hstep
          have := congrArg f₂ (heq.trans hstep)
          simpa only [h2] using this
      exact ih (d - 2) (by omega) (m + 1) (n - 1) hsub' hmlt hodd' heq'

private theorem altWalk_ne_add_two {f₁ f₂ : Fin 8 → Fin 8}
    (h1 : ∀ x, f₁ (f₁ x) = x) (h2 : ∀ x, f₂ (f₂ x) = x)
    (hdisj : ∀ x, f₁ x ≠ f₂ x) (x₀ : Fin 8) (m : ℕ) :
    altWalk f₁ f₂ x₀ m ≠ altWalk f₁ f₂ x₀ (m + 2) := by
  intro heq
  simp only [altWalk] at heq
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte, hm1] at heq
    have := congrArg f₂ heq
    rw [h2] at this
    exact hdisj _ this.symm
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte, hm1] at heq
    have := congrArg f₁ heq
    rw [h1] at this
    exact hdisj _ this

private theorem altWalk_step_inj {f₁ f₂ : Fin 8 → Fin 8}
    (h1 : ∀ x, f₁ (f₁ x) = x) (h2 : ∀ x, f₂ (f₂ x) = x) (x₀ : Fin 8)
    {m n : ℕ} (hpar : m % 2 = n % 2)
    (heq : altWalk f₁ f₂ x₀ (m + 1) = altWalk f₁ f₂ x₀ (n + 1)) :
    altWalk f₁ f₂ x₀ m = altWalk f₁ f₂ x₀ n := by
  simp only [altWalk, hpar] at heq
  split_ifs at heq
  · exact Function.LeftInverse.injective h1 heq
  · exact Function.LeftInverse.injective h2 heq

private theorem hasAlt8Cycle_of_exists_ne {f₁ f₂ : Fin 8 → Fin 8}
    (h1 : ∀ x, f₁ (f₁ x) = x) (h2 : ∀ x, f₂ (f₂ x) = x)
    (h1ne : ∀ x, f₁ x ≠ x) (h2ne : ∀ x, f₂ x ≠ x)
    (hdisj : ∀ x, f₁ x ≠ f₂ x)
    (hex : ∃ x₀, f₂ (f₁ (f₂ (f₁ x₀))) ≠ x₀) :
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ x, σ.symm (f₁ (σ x)) = pmRed x) ∧ (∀ x, σ.symm (f₂ (σ x)) = pmGreenCycle x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hex
  let a := altWalk f₁ f₂ x₀
  have hodd {m n : ℕ} (hlt : m < n) (hp : (n - m) % 2 = 1) : a m ≠ a n :=
    altWalk_ne_of_odd_sub h1 h2 h1ne h2ne x₀ (n - m) m n rfl hlt hp
  have htwo (m : ℕ) : a m ≠ a (m + 2) := altWalk_ne_add_two h1 h2 hdisj x₀ m
  have h40 : a 4 ≠ a 0 := by simpa [a, altWalk] using hx₀
  have h60 : a 6 ≠ a 0 := by
    intro h60
    let S : Finset (Fin 8) := Finset.image (fun i : Fin 6 ↦ a i.1) Finset.univ
    have hinj6 : Function.Injective (fun i : Fin 6 ↦ a i.1) := by
      have hlt_ne : ∀ (i j : Fin 6), i.1 < j.1 → a i.1 ≠ a j.1 := by
        intro i j hlt hij
        by_cases hp : (j.1 - i.1) % 2 = 1
        · exact hodd hlt hp hij
        · have hdiff : j.1 - i.1 = 2 ∨ j.1 - i.1 = 4 := by omega
          rcases hdiff with hd | hd
          · exact htwo i.1 (by simpa [show j.1 = i.1 + 2 by omega] using hij)
          · have hi : i.1 = 0 ∨ i.1 = 1 := by omega
            rcases hi with hi0 | hi1
            · have hj : j.1 = 4 := by omega
              rw [hi0, hj] at hij
              exact h40 hij.symm
            · have hj : j.1 = 5 := by omega
              rw [hi1, hj] at hij
              exact h40 (altWalk_step_inj h1 h2 x₀ (by decide) hij).symm
      intro i j hij
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact (hlt_ne i j h hij).elim
      · exact Fin.ext h
      · exact (hlt_ne j i h hij.symm).elim
    have hcardS : S.card = 6 := by
      rw [Finset.card_image_of_injective _ hinj6, Finset.card_univ, Fintype.card_fin]
    have hclosed₁ : ∀ x ∈ S, f₁ x ∈ S := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      fin_cases i
      · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [a, altWalk, h1]⟩
      · exact Finset.mem_image.2 ⟨3, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, by simp [a, altWalk, h1]⟩
      · exact Finset.mem_image.2 ⟨5, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨4, Finset.mem_univ _, by simp [a, altWalk, h1]⟩
    have hclosed₂ : ∀ x ∈ S, f₂ x ∈ S := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      fin_cases i
      · exact Finset.mem_image.2 ⟨5, Finset.mem_univ _, by
          have : f₂ (a 5) = a 6 := rfl
          have h := congrArg f₂ (this.trans h60)
          simpa [h2] using h⟩
      · exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp [a, altWalk, h2]⟩
      · exact Finset.mem_image.2 ⟨4, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨3, Finset.mem_univ _, by simp [a, altWalk, h2]⟩
      · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, h60.symm⟩
    have hcomp_card : (Finset.univ \ S).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hcardS]
    have hcomp_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y, hy⟩ := hcomp_ne
    have hyS : y ∉ S := (Finset.mem_sdiff.1 hy).2
    have h1y : f₁ y ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h ↦ hyS (h1 y ▸ hclosed₁ _ h)⟩
    have h2y : f₂ y ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h ↦ hyS (h2 y ▸ hclosed₂ _ h)⟩
    have hsub3 : ({y, f₁ y, f₂ y} : Finset (Fin 8)) ⊆ Finset.univ \ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({y, f₁ y, f₂ y} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (hdisj y)]
      simp [h1ne y |>.symm, h2ne y |>.symm]
    have hle := Finset.card_le_card hsub3
    omega
  have hinj8 : Function.Injective (fun i : Fin 8 ↦ a i.1) := by
    have hlt_ne : ∀ (i j : Fin 8), i.1 < j.1 → a i.1 ≠ a j.1 := by
      intro i j hlt hij
      by_cases hp : (j.1 - i.1) % 2 = 1
      · exact hodd hlt hp hij
      · have hdiff : j.1 - i.1 = 2 ∨ j.1 - i.1 = 4 ∨ j.1 - i.1 = 6 := by omega
        rcases hdiff with hd | hd | hd
        · exact htwo i.1 (by simpa [show j.1 = i.1 + 2 by omega] using hij)
        · have hstep4 : ∀ k, a k = a (k + 4) → a 0 = a 4 := by
            intro k
            induction k with
            | zero => exact id
            | succ k ih =>
              intro h
              exact ih (altWalk_step_inj h1 h2 x₀ (by omega) h)
          exact h40 (hstep4 i.1 (by simpa [show j.1 = i.1 + 4 by omega] using hij)).symm
        · have hstep6 : ∀ k, a k = a (k + 6) → a 0 = a 6 := by
            intro k
            induction k with
            | zero => exact id
            | succ k ih =>
              intro h
              exact ih (altWalk_step_inj h1 h2 x₀ (by omega) h)
          exact h60 (hstep6 i.1 (by simpa [show j.1 = i.1 + 6 by omega] using hij)).symm
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (hlt_ne i j h hij).elim
    · exact Fin.ext h
    · exact (hlt_ne j i h hij.symm).elim
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun i : Fin 8 ↦ a i.1)
    ((Finite.injective_iff_bijective).1 hinj8)
  have h80 : a 8 = a 0 := by
    obtain ⟨i, hi⟩ := σ.surjective (a 8)
    have hia : a i.1 = a 8 := hi
    fin_cases i
    · exact hia.symm
    · exact (hodd (by decide) (by decide) hia).elim
    · have h1' := altWalk_step_inj h1 h2 x₀ (by decide) hia
      have h2' := altWalk_step_inj h1 h2 x₀ (by decide) h1'
      exact (h60 h2'.symm).elim
    · exact (hodd (by decide) (by decide) hia).elim
    · have h1' := altWalk_step_inj h1 h2 x₀ (by decide) hia
      have h2' := altWalk_step_inj h1 h2 x₀ (by decide) h1'
      have h3' := altWalk_step_inj h1 h2 x₀ (by decide) h2'
      have h4' := altWalk_step_inj h1 h2 x₀ (by decide) h3'
      exact (h40 h4'.symm).elim
    · exact (hodd (by decide) (by decide) hia).elim
    · exact (htwo 6 hia).elim
    · exact (hodd (by decide) (by decide) hia).elim
  refine ⟨σ, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply σ.injective
    rw [Equiv.apply_symm_apply]
    change f₁ (a x.1) = a (pmRed x).1
    fin_cases x <;> simp [pmRed, a, altWalk, h1]
  · apply σ.injective
    rw [Equiv.apply_symm_apply]
    change f₂ (a x.1) = a (pmGreenCycle x).1
    fin_cases x
    · have : f₂ (a 7) = a 8 := rfl
      have := congrArg f₂ (this.trans h80)
      simpa [pmGreenCycle, h2] using this.symm
    · rfl
    · simp [pmGreenCycle, a, altWalk, h2]
    · rfl
    · simp [pmGreenCycle, a, altWalk, h2]
    · rfl
    · simp [pmGreenCycle, a, altWalk, h2]
    · exact h80

private theorem hasTwoAlt4Cycles_of_forall_eq {f₁ f₂ : Fin 8 → Fin 8}
    (h1 : ∀ x, f₁ (f₁ x) = x) (h2 : ∀ x, f₂ (f₂ x) = x)
    (h1ne : ∀ x, f₁ x ≠ x) (h2ne : ∀ x, f₂ x ≠ x)
    (hdisj : ∀ x, f₁ x ≠ f₂ x)
    (hall : ∀ x, f₂ (f₁ (f₂ (f₁ x))) = x) :
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ x, σ.symm (f₁ (σ x)) = pmRed x) ∧ (∀ x, σ.symm (f₂ (σ x)) = pmGreenFour x) := by
  classical
  have h4inj (y : Fin 8) : Function.Injective (fun i : Fin 4 ↦ altWalk f₁ f₂ y i.1) := by
    have hlt_ne : ∀ (i j : Fin 4), i.1 < j.1 → altWalk f₁ f₂ y i.1 ≠ altWalk f₁ f₂ y j.1 := by
      intro i j hlt hij
      by_cases hp : (j.1 - i.1) % 2 = 1
      · exact altWalk_ne_of_odd_sub h1 h2 h1ne h2ne y (j.1 - i.1) i.1 j.1 rfl hlt hp hij
      · exact altWalk_ne_add_two h1 h2 hdisj y i.1
          (by simpa [show j.1 = i.1 + 2 by omega] using hij)
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (hlt_ne i j h hij).elim
    · exact Fin.ext h
    · exact (hlt_ne j i h hij.symm).elim
  have h4eq (y : Fin 8) : altWalk f₁ f₂ y 4 = y := by simpa [altWalk] using hall y
  let a := altWalk f₁ f₂ 0
  let S : Finset (Fin 8) := Finset.image (fun i : Fin 4 ↦ a i.1) Finset.univ
  have hcardS : S.card = 4 := by
    rw [Finset.card_image_of_injective _ (h4inj 0), Finset.card_univ, Fintype.card_fin]
  have hclosed₁ : ∀ x ∈ S, f₁ x ∈ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    fin_cases i
    · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [a, altWalk, h1]⟩
    · exact Finset.mem_image.2 ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, by simp [a, altWalk, h1]⟩
  have hclosed₂ : ∀ x ∈ S, f₂ x ∈ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    fin_cases i
    · exact Finset.mem_image.2 ⟨3, Finset.mem_univ _, by
        have : f₂ (a 3) = a 4 := rfl
        have h := congrArg f₂ (this.trans (h4eq 0))
        simpa [a, altWalk, h2] using h⟩
    · exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp [a, altWalk, h2]⟩
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, (h4eq 0).symm⟩
  have hcomp_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hcardS]; omega)
  obtain ⟨y₀, hy₀⟩ := hcomp_ne
  have hy₀S : y₀ ∉ S := (Finset.mem_sdiff.1 hy₀).2
  let b := altWalk f₁ f₂ y₀
  have hb_notMem : ∀ k, b k ∉ S := by
    intro k
    induction k with
    | zero => exact hy₀S
    | succ k ih =>
      simp only [b, altWalk]
      split_ifs
      · intro h
        have h' := hclosed₁ _ h
        rw [h1] at h'
        exact ih h'
      · intro h
        have h' := hclosed₂ _ h
        rw [h2] at h'
        exact ih h'
  let g : Fin 8 → Fin 8 := fun i ↦ if i.1 < 4 then a i.1 else b (i.1 - 4)
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    split_ifs at hij with hi hj hj
    · have h4 : (⟨i.1, hi⟩ : Fin 4) = ⟨j.1, hj⟩ := h4inj 0 hij
      have hv : i.1 = j.1 := congrArg (Fin.val : Fin 4 → ℕ) h4
      exact Fin.ext hv
    · exact (hb_notMem (j.1 - 4)
        (hij ▸ Finset.mem_image.2 ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩)).elim
    · exact (hb_notMem (i.1 - 4)
        (hij.symm ▸ Finset.mem_image.2 ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)).elim
    · have hi' : i.1 - 4 < 4 := by omega
      have hj' : j.1 - 4 < 4 := by omega
      have h4 : (⟨i.1 - 4, hi'⟩ : Fin 4) = ⟨j.1 - 4, hj'⟩ := h4inj y₀ hij
      have hv : i.1 - 4 = j.1 - 4 := congrArg Fin.val h4
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective g ((Finite.injective_iff_bijective).1 hginj)
  refine ⟨σ, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply σ.injective
    rw [Equiv.apply_symm_apply]
    change f₁ (g x) = g (pmRed x)
    fin_cases x <;> simp [g, pmRed, a, b, altWalk, h1]
  · apply σ.injective
    rw [Equiv.apply_symm_apply]
    change f₂ (g x) = g (pmGreenFour x)
    fin_cases x
    · have : f₂ (a 3) = a 4 := rfl
      have := congrArg f₂ (this.trans (h4eq 0))
      simpa [g, pmGreenFour, a, altWalk, h2] using this.symm
    · rfl
    · simp [g, pmGreenFour, a, altWalk, h2]
    · exact h4eq 0
    · have : f₂ (b 3) = b 4 := rfl
      have := congrArg f₂ (this.trans (h4eq y₀))
      simpa [g, pmGreenFour, b, altWalk, h2] using this.symm
    · rfl
    · simp [g, pmGreenFour, b, altWalk, h2]
    · exact h4eq y₀

/-! ### 3. Case 1: No Pair of Monochromatic Perfect Matchings Forms an Alternating 8-Cycle -/

private theorem case1_standard_contradiction (S : GhzSimple8) {r g b : ℕ}
    (hrg : r ≠ g) (hrb : r ≠ b) (hgb : g ≠ b)
    (hno8 : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ f₁ f₂, S.IsMonoPM k₁ f₁ → S.IsMonoPM k₂ f₂ →
      ∀ x, f₂ (f₁ (f₂ (f₁ x))) = x)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenFour)
    (hblue : ∃ fb, S.IsMonoPM b fb)
    (hr02 : S.hasColor 0 2 r) : False := by
  have hr01 : S.hasColor 0 1 r := hred.2.2 0
  have hr23 : S.hasColor 2 3 r := hred.2.2 2
  have hr45 : S.hasColor 4 5 r := hred.2.2 4
  have hr67 : S.hasColor 6 7 r := hred.2.2 6
  have hg03 : S.hasColor 0 3 g := hgreen.2.2 0
  have hg12 : S.hasColor 1 2 g := hgreen.2.2 1
  have hg47 : S.hasColor 4 7 g := hgreen.2.2 4
  have hgreen03_ne : inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w
      ({0, 3, 1, 2} : Set (Fin 8)) g ≠ 0 :=
    S.inducedColoringWeight_four_ne_zero
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hg03 hg12 (fun h ↦ hrg (S.hasColor_unique hr01 h.1))
      (fun h ↦ hrg (S.hasColor_unique hr02 h.1))
  have hset0123 : ({0, 3, 1, 2} : Set (Fin 8)) = {0, 1, 2, 3} := by
    ext x; fin_cases x <;> simp
  rw [hset0123] at hgreen03_ne
  have hmul := S.mul_two_eq_zero (A := {0, 1, 2, 3}) (B := {4, 5, 6, 7}) hrg.symm
    ⟨0, by simp⟩ ⟨4, by simp⟩
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by fin_cases x <;> simp_all)
    (Set.ext fun x ↦ by fin_cases x <;> simp)
  have hzero47 : inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w
      ({4, 5, 6, 7} : Set (Fin 8)) r = 0 :=
    (mul_eq_zero.1 hmul).resolve_left hgreen03_ne
  have ⟨hr46, hr57⟩ := S.inducedColoringWeight_four_forces
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hr45 hr67 (fun h ↦ hrg (S.hasColor_unique h.1 hg47)) hzero47
  let pmRedAlt : Fin 8 → Fin 8
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5
  have hredAlt : S.IsMonoPM r pmRedAlt := by
    refine ⟨fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> decide, fun x ↦ ?_⟩
    fin_cases x
    · exact hr01
    · exact S.hasColor_symm hr01
    · exact hr23
    · exact S.hasColor_symm hr23
    · exact hr46
    · exact hr57
    · exact S.hasColor_symm hr46
    · exact S.hasColor_symm hr57
  obtain ⟨fb, hfb⟩ := hblue
  have hcomm1 : fb 1 = pmRed (fb 0) := by
    have h := hno8 r b hrb pmRed fb hred hfb 0
    have h' := congrArg fb h
    rw [hfb.1] at h'
    have h'' := congrArg pmRed h'
    have hpm0 : pmRed 0 = 1 := rfl
    have hpm_inv : ∀ y, pmRed (pmRed y) = y := hred.1
    rw [hpm_inv, hpm0] at h''
    exact h''
  have hcomm2 : fb 1 = pmRedAlt (fb 0) := by
    have h := hno8 r b hrb pmRedAlt fb hredAlt hfb 0
    have h' := congrArg fb h
    rw [hfb.1] at h'
    have h'' := congrArg pmRedAlt h'
    have hpm0 : pmRedAlt 0 = 1 := rfl
    have hpm_inv : ∀ y, pmRedAlt (pmRedAlt y) = y := hredAlt.1
    rw [hpm_inv, hpm0] at h''
    exact h''
  have hsame : pmRed (fb 0) = pmRedAlt (fb 0) := hcomm1.symm.trans hcomm2
  have h0b : S.hasColor 0 (fb 0) b := hfb.2.2 0
  generalize hy : fb 0 = y at hsame h0b
  fin_cases y
  · exact h0b.1.ne rfl
  · exact hrb (S.hasColor_unique hr01 h0b)
  · exact hrb (S.hasColor_unique hr02 h0b)
  · exact hgb (S.hasColor_unique hg03 h0b)
  · exact absurd hsame (by decide)
  · exact absurd hsame (by decide)
  · exact absurd hsame (by decide)
  · exact absurd hsame (by decide)

private theorem relabel_no8 {S : GhzSimple8} (σ : Equiv.Perm (Fin 8))
    (hno8 : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ f₁ f₂, S.IsMonoPM k₁ f₁ → S.IsMonoPM k₂ f₂ →
      ∀ x, f₂ (f₁ (f₂ (f₁ x))) = x) :
    ∀ k₁ k₂, k₁ ≠ k₂ → ∀ f₁ f₂, (S.relabel σ).IsMonoPM k₁ f₁ → (S.relabel σ).IsMonoPM k₂ f₂ →
      ∀ x, f₂ (f₁ (f₂ (f₁ x))) = x := by
  intro k₁ k₂ hk f₁ f₂ hf₁ hf₂ x
  have hlift {k : ℕ} {f : Fin 8 → Fin 8} (hf : (S.relabel σ).IsMonoPM k f) :
      S.IsMonoPM k (fun y ↦ σ (f (σ.symm y))) := by
    have h := (S.relabel σ).relabel_isMonoPM σ.symm hf
    exact ⟨fun y ↦ by simpa using h.1 y, fun y ↦ by simpa using h.2.1 y,
      fun y ↦ by simpa [GhzSimple8.relabel_hasColor] using h.2.2 y⟩
  simpa using congrArg σ.symm (hno8 k₁ k₂ hk _ _ (hlift hf₁) (hlift hf₂) (σ x))

private theorem case1_contradiction (S : GhzSimple8) {r g b : ℕ}
    (hrg : r ≠ g) (hrb : r ≠ b) (hgb : g ≠ b)
    (hno8 : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ f₁ f₂, S.IsMonoPM k₁ f₁ → S.IsMonoPM k₂ f₂ →
      ∀ x, f₂ (f₁ (f₂ (f₁ x))) = x)
    (hred : ∃ fr, S.IsMonoPM r fr) (hgreen : ∃ fg, S.IsMonoPM g fg)
    (hblue : ∃ fb, S.IsMonoPM b fb) : False := by
  obtain ⟨fr, hfr⟩ := hred; obtain ⟨fg, hfg⟩ := hgreen; obtain ⟨fb, hfb⟩ := hblue
  obtain ⟨σ, hσr, hσg⟩ := hasTwoAlt4Cycles_of_forall_eq hfr.1 hfg.1 hfr.2.1 hfg.2.1
    (hfr.disjoint_of_ne hfg hrg) (hno8 r g hrg fr fg hfr hfg)
  let S' := S.relabel σ
  have hno8' := relabel_no8 σ hno8
  have hred' : S'.IsMonoPM r pmRed := by
    have := S.relabel_isMonoPM σ hfr
    rwa [show (fun x ↦ σ.symm (fr (σ x))) = pmRed from funext hσr] at this
  have hgreen' : S'.IsMonoPM g pmGreenFour := by
    have := S.relabel_isMonoPM σ hfg
    rwa [show (fun x ↦ σ.symm (fg (σ x))) = pmGreenFour from funext hσg] at this
  have hblue' : ∃ fb', S'.IsMonoPM b fb' := ⟨_, S.relabel_isMonoPM σ hfb⟩
  have hmul := S'.mul_two_eq_zero (A := {0, 1, 2, 3}) (B := {4, 5, 6, 7}) hrg
    ⟨0, by simp⟩ ⟨4, by simp⟩
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by fin_cases x <;> simp_all)
    (Set.ext fun x ↦ by fin_cases x <;> simp)
  rcases mul_eq_zero.1 hmul with h0 | h0
  · have ⟨hr02, _⟩ := S'.inducedColoringWeight_four_forces
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hred'.edge 0 1 rfl) (hred'.edge 2 3 rfl)
      (fun h ↦ hrg (S'.hasColor_unique h.1 (hgreen'.edge 0 3 rfl))) h0
    exact case1_standard_contradiction S' hrg hrb hgb hno8' hred' hgreen' hblue' hr02
  · rw [show ({4, 5, 6, 7} : Set (Fin 8)) = {4, 7, 6, 5} by ext x; fin_cases x <;> simp] at h0
    have ⟨_, hg75⟩ := S'.inducedColoringWeight_four_forces
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hgreen'.edge 4 7 rfl) (hgreen'.edge 6 5 rfl)
      (fun h ↦ hrg (S'.hasColor_unique (hred'.edge 4 5 rfl) h.1)) h0
    let τf : Fin 8 → Fin 8
      | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 4 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 0
    let τinv : Fin 8 → Fin 8
      | 0 => 7 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 3 | 5 => 0 | 6 => 1 | 7 => 2
    let τ : Equiv.Perm (Fin 8) :=
      ⟨τf, τinv, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    let S'' := S'.relabel τ
    have hgreen'' : S''.IsMonoPM g pmRed := by
      have := S'.relabel_isMonoPM τ hgreen'
      rwa [show (fun x ↦ τ.symm (pmGreenFour (τ x))) = pmRed from funext fun x ↦ by
        fin_cases x <;> rfl] at this
    have hred'' : S''.IsMonoPM r pmGreenFour := by
      have := S'.relabel_isMonoPM τ hred'
      rwa [show (fun x ↦ τ.symm (pmRed (τ x))) = pmGreenFour from funext fun x ↦ by
        fin_cases x <;> dsimp only [τ, τf, τinv, pmRed, pmGreenFour] <;> decide] at this
    obtain ⟨fb', hfb'⟩ := hblue'
    exact case1_standard_contradiction S'' hrg.symm hgb hrb (relabel_no8 τ hno8')
      hgreen'' hred'' ⟨_, S'.relabel_isMonoPM τ hfb'⟩ (S'.hasColor_symm hg75)

/-! ### 4. Case 2: Fixed Alternating Red-Green Hamiltonian 8-Cycle -/

private def isCrossing (x y : Fin 8) : Prop :=
  y - x = 3 ∨ x - y = 3

private def pmCrossA : Fin 8 → Fin 8
  | 0 => 5 | 1 => 4 | 2 => 7 | 3 => 6 | 4 => 1 | 5 => 0 | 6 => 3 | 7 => 2

private def pmCrossA' : Fin 8 → Fin 8
  | 0 => 3 | 1 => 6 | 2 => 5 | 3 => 0 | 4 => 7 | 5 => 2 | 6 => 1 | 7 => 4

private def pmCrossC0 : Fin 8 → Fin 8
  | 0 => 4 | 1 => 5 | 2 => 7 | 3 => 6 | 4 => 0 | 5 => 1 | 6 => 3 | 7 => 2

private def pmCrossC1 : Fin 8 → Fin 8
  | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 0 | 4 => 7 | 5 => 1 | 6 => 2 | 7 => 4

private def pmCrossC2 : Fin 8 → Fin 8
  | 0 => 5 | 1 => 4 | 2 => 6 | 3 => 7 | 4 => 1 | 5 => 0 | 6 => 2 | 7 => 3

private def pmCrossC3 : Fin 8 → Fin 8
  | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 7 | 4 => 0 | 5 => 2 | 6 => 1 | 7 => 3

private theorem crossing_base (S : GhzSimple8) {r g k : ℕ}
    (hrg : r ≠ g) (hkr : k ≠ r) (hkg : k ≠ g)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {f : Fin 8 → Fin 8} (hf : S.IsMonoPM k f) (h72 : f 7 = 2) :
    (S.hasColor 3 5 g ∧ S.hasColor 4 6 g) ∧ (f = pmCrossA ∨ f = pmCrossC0) := by
  have h27 : f 2 = 7 := by rw [← h72, hf.1]
  have hk72 : S.hasColor 7 2 k := hf.edge 7 2 h72
  have hr01 : S.hasColor 0 1 r := hred.edge 0 1 rfl
  have hr45 : S.hasColor 4 5 r := hred.edge 4 5 rfl
  have hg34 : S.hasColor 3 4 g := hgreen.edge 3 4 rfl
  have hg56 : S.hasColor 5 6 g := hgreen.edge 5 6 rfl
  have hmul := S.mul_three_eq_zero (A := {7, 2}) (B := {0, 1}) (C := {3, 4, 5, 6})
    hkr hkg hrg ⟨7, by simp⟩ ⟨0, by simp⟩
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by fin_cases x <;> simp_all)
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by fin_cases x <;> simp_all)
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ by fin_cases x <;> simp_all)
    (Set.ext fun x ↦ by fin_cases x <;> simp)
  have hzero : inducedColoringWeight (Graph.ofSimpleGraph S.G) S.c S.w
      ({3, 4, 5, 6} : Set (Fin 8)) g = 0 :=
    (mul_eq_zero.1 hmul).resolve_left
      (mul_ne_zero (S.inducedColoringWeight_pair_ne_zero hk72)
        (S.inducedColoringWeight_pair_ne_zero hr01))
  have ⟨hg35, hg46⟩ := S.inducedColoringWeight_four_forces
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hg34 hg56 (fun h ↦ hrg (S.hasColor_unique hr45 h.2)) hzero
  have hf4 : f 4 = 0 ∨ f 4 = 1 := by
    have h4 := hf.2.2 4
    have hne2 : f 4 ≠ 2 := fun h ↦ absurd (hf.injective (h.trans h72.symm)) (by decide)
    have hne7 : f 4 ≠ 7 := fun h ↦ absurd (hf.injective (h.trans h27.symm)) (by decide)
    generalize hy : f 4 = y at h4 hne2 hne7
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hne2 rfl).elim
    · exact (hkg (S.hasColor_unique h4 (S.hasColor_symm hg34))).elim
    · exact (h4.1.ne rfl).elim
    · exact (hkr (S.hasColor_unique h4 hr45)).elim
    · exact (hkg (S.hasColor_unique h4 hg46)).elim
    · exact (hne7 rfl).elim
  have hf5 : f 5 = 0 ∨ f 5 = 1 := by
    have h5 := hf.2.2 5
    have hne2 : f 5 ≠ 2 := fun h ↦ absurd (hf.injective (h.trans h72.symm)) (by decide)
    have hne7 : f 5 ≠ 7 := fun h ↦ absurd (hf.injective (h.trans h27.symm)) (by decide)
    generalize hy : f 5 = y at h5 hne2 hne7
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hne2 rfl).elim
    · exact (hkg (S.hasColor_unique h5 (S.hasColor_symm hg35))).elim
    · exact (hkr (S.hasColor_unique h5 (S.hasColor_symm hr45))).elim
    · exact (h5.1.ne rfl).elim
    · exact (hkg (S.hasColor_unique h5 hg56)).elim
    · exact (hne7 rfl).elim
  have hfix3 {a b : Fin 8} (h0a : f 4 = a) (h1b : f 5 = b)
      (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) : f 3 = 6 := by
    have hfa : f a = 4 := by rw [← h0a, hf.1]
    have hfb : f b = 5 := by rw [← h1b, hf.1]
    have h3 := hf.2.2 3
    have hne (y : Fin 8) (z : Fin 8) (hz : z ≠ 3) (hfy : f z = y) : f 3 ≠ y :=
      fun h ↦ hz (hf.injective (hfy.trans h.symm))
    have hne2 := hne 2 7 (by decide) h72
    have hne7 := hne 7 2 (by decide) h27
    have hne4 := hne 4 a (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hfa
    have hne5 := hne 5 b (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hfb
    have hne0 : f 3 ≠ 0 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne 0 4 (by decide) h0a
      · exact hne 0 5 (by decide) h1b
    have hne1 : f 3 ≠ 1 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne 1 5 (by decide) h1b
      · exact hne 1 4 (by decide) h0a
    generalize hy : f 3 = y at h3 hne0 hne1 hne2 hne4 hne5 hne7
    fin_cases y <;> first | rfl | exact (h3.1.ne rfl).elim | exact (by simp_all)
  refine ⟨⟨hg35, hg46⟩, ?_⟩
  rcases hf4 with h40 | h41 <;> rcases hf5 with h50 | h51
  · exact absurd (hf.injective (h40.trans h50.symm)) (by decide)
  · have h04 : f 0 = 4 := by rw [← h40, hf.1]
    have h15 : f 1 = 5 := by rw [← h51, hf.1]
    have h36 : f 3 = 6 := hfix3 h40 h51 (Or.inl ⟨rfl, rfl⟩)
    have h63 : f 6 = 3 := by rw [← h36, hf.1]
    exact Or.inr (funext fun x ↦ by fin_cases x <;> assumption)
  · have h14 : f 1 = 4 := by rw [← h41, hf.1]
    have h05 : f 0 = 5 := by rw [← h50, hf.1]
    have h36 : f 3 = 6 := hfix3 h41 h50 (Or.inr ⟨rfl, rfl⟩)
    have h63 : f 6 = 3 := by rw [← h36, hf.1]
    exact Or.inl (funext fun x ↦ by fin_cases x <;> assumption)
  · exact absurd (hf.injective (h41.trans h51.symm)) (by decide)

private theorem shift_pmCross (t : Fin 8) (f : Fin 8 → Fin 8)
    (h : (fun x ↦ f (x + (t + 1)) - (t + 1)) = pmCrossA ∨
      (fun x ↦ f (x + (t + 1)) - (t + 1)) = pmCrossC0) :
    f = pmCrossA ∨ f = pmCrossA' ∨ f = pmCrossC0 ∨ f = pmCrossC1 ∨
      f = pmCrossC2 ∨ f = pmCrossC3 := by
  have hfx (g : Fin 8 → Fin 8) (hg : (fun x ↦ f (x + (t + 1)) - (t + 1)) = g) (x : Fin 8) :
      f x = g (x - (t + 1)) + (t + 1) := by
    have := congrFun hg (x - (t + 1))
    rw [sub_add_cancel] at this
    exact eq_add_of_sub_eq this
  rcases h with h | h <;> fin_cases t <;> first
    | (left; funext x; rw [hfx _ h x]; fin_cases x <;> decide)
    | (right; left; funext x; rw [hfx _ h x]; fin_cases x <;> decide)
    | (right; right; left; funext x; rw [hfx _ h x]; fin_cases x <;> decide)
    | (right; right; right; left; funext x; rw [hfx _ h x]; fin_cases x <;> decide)
    | (right; right; right; right; left; funext x; rw [hfx _ h x]; fin_cases x <;> decide)
    | (right; right; right; right; right; funext x; rw [hfx _ h x]; fin_cases x <;> decide)

private theorem crossing_at_t (S : GhzSimple8) {r g k : ℕ}
    (hrg : r ≠ g) (hkr : k ≠ r) (hkg : k ≠ g)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {f : Fin 8 → Fin 8} (hf : S.IsMonoPM k f) {t : Fin 8} (ht : f t = t + 3) :
    (if t.1 % 2 = 1 then S.hasColor (t + 4) (t + 6) g ∧ S.hasColor (t + 5) (t + 7) g
      else S.hasColor (t + 4) (t + 6) r ∧ S.hasColor (t + 5) (t + 7) r) ∧
    (f = pmCrossA ∨ f = pmCrossA' ∨ f = pmCrossC0 ∨ f = pmCrossC1 ∨
      f = pmCrossC2 ∨ f = pmCrossC3) := by
  let σ : Equiv.Perm (Fin 8) :=
    ⟨fun x ↦ x + (t + 1), fun x ↦ x - (t + 1), fun x ↦ by simp, fun x ↦ by simp⟩
  let S' := S.relabel σ
  let f' : Fin 8 → Fin 8 := fun x ↦ f (x + (t + 1)) - (t + 1)
  have hf' : S'.IsMonoPM k f' := S.relabel_isMonoPM σ hf
  have h72 : f' 7 = 2 := by
    change f (7 + (t + 1)) - (t + 1) = 2
    have h1 : (7 : Fin 8) + (t + 1) = t := by fin_cases t <;> decide
    have h2 : (t + 3) - (t + 1) = (2 : Fin 8) := by fin_cases t <;> decide
    rw [h1, ht, h2]
  have hshift3 : (3 : Fin 8) + (t + 1) = t + 4 := by fin_cases t <;> decide
  have hshift4 : (4 : Fin 8) + (t + 1) = t + 5 := by fin_cases t <;> decide
  have hshift5 : (5 : Fin 8) + (t + 1) = t + 6 := by fin_cases t <;> decide
  have hshift6 : (6 : Fin 8) + (t + 1) = t + 7 := by fin_cases t <;> decide
  by_cases hpar : t.1 % 2 = 1
  · have hred' : S'.IsMonoPM r pmRed := by
      have := S.relabel_isMonoPM σ hred
      have heq : (fun x ↦ σ.symm (pmRed (σ x))) = pmRed := by
        funext x; change pmRed (x + (t + 1)) - (t + 1) = pmRed x
        fin_cases t <;> first | exact absurd hpar (by decide) | (fin_cases x <;> decide)
      rwa [heq] at this
    have hgreen' : S'.IsMonoPM g pmGreenCycle := by
      have := S.relabel_isMonoPM σ hgreen
      have heq : (fun x ↦ σ.symm (pmGreenCycle (σ x))) = pmGreenCycle := by
        funext x; change pmGreenCycle (x + (t + 1)) - (t + 1) = pmGreenCycle x
        fin_cases t <;> first | exact absurd hpar (by decide) | (fin_cases x <;> decide)
      rwa [heq] at this
    obtain ⟨⟨hd1, hd2⟩, hcls⟩ := crossing_base S' hrg hkr hkg hred' hgreen' hf' h72
    refine ⟨?_, shift_pmCross t f hcls⟩
    simp only [hpar, ↓reduceIte]
    exact ⟨by simpa only [S', GhzSimple8.relabel_hasColor, σ, Equiv.coe_fn_mk,
        hshift3, hshift5] using hd1,
      by simpa only [S', GhzSimple8.relabel_hasColor, σ, Equiv.coe_fn_mk,
        hshift4, hshift6] using hd2⟩
  · have hgreen' : S'.IsMonoPM g pmRed := by
      have := S.relabel_isMonoPM σ hgreen
      have heq : (fun x ↦ σ.symm (pmGreenCycle (σ x))) = pmRed := by
        funext x; change pmGreenCycle (x + (t + 1)) - (t + 1) = pmRed x
        fin_cases t <;> first | exact absurd (by decide) hpar | (fin_cases x <;> decide)
      rwa [heq] at this
    have hred' : S'.IsMonoPM r pmGreenCycle := by
      have := S.relabel_isMonoPM σ hred
      have heq : (fun x ↦ σ.symm (pmRed (σ x))) = pmGreenCycle := by
        funext x; change pmRed (x + (t + 1)) - (t + 1) = pmGreenCycle x
        fin_cases t <;> first | exact absurd (by decide) hpar | (fin_cases x <;> decide)
      rwa [heq] at this
    obtain ⟨⟨hd1, hd2⟩, hcls⟩ := crossing_base S' hrg.symm hkg hkr hgreen' hred' hf' h72
    refine ⟨?_, shift_pmCross t f hcls⟩
    simp only [hpar, ↓reduceIte]
    exact ⟨by simpa only [S', GhzSimple8.relabel_hasColor, σ, Equiv.coe_fn_mk,
        hshift3, hshift5] using hd1,
      by simpa only [S', GhzSimple8.relabel_hasColor, σ, Equiv.coe_fn_mk,
        hshift4, hshift6] using hd2⟩

private theorem nonCrossing_parity (S : GhzSimple8) {r g k : ℕ}
    (hkr : k ≠ r) (hkg : k ≠ g) (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {f : Fin 8 → Fin 8} (hf : S.IsMonoPM k f) (hnc : ∀ x, ¬ isCrossing x (f x)) :
    ∀ x : Fin 8, (f x).1 % 2 = x.1 % 2 := by
  intro x
  have h := hf.2.2 x; have hncx := hnc x
  generalize hy : f x = y at h hncx
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | exact (hncx (Or.inl (by decide))).elim
    | exact (hncx (Or.inr (by decide))).elim
    | exact (hkr (S.hasColor_unique h (hred.edge _ _ rfl))).elim
    | exact (hkg (S.hasColor_unique h (hgreen.edge _ _ rfl))).elim

private theorem nonCrossing_pair_rest {f : Fin 8 → Fin 8} (hinv : ∀ x, f (f x) = x)
    (hfix : ∀ x, f x ≠ x) (heven : ∀ x : Fin 8, (f x).1 % 2 = x.1 % 2)
    (a b c d : Fin 8) (hab : f a = b)
    (hchk : c.1 % 2 = a.1 % 2 ∧ a ≠ c ∧ b ≠ c ∧
      ∀ x : Fin 8, x.1 % 2 = a.1 % 2 → x = a ∨ x = b ∨ x = c ∨ x = d) : f c = d := by
  have hinj : Function.Injective f := Function.LeftInverse.injective hinv
  have hba : f b = a := by rw [← hab, hinv]
  rcases hchk.2.2.2 (f c) ((heven c).trans hchk.1) with h | h | h | h
  · exact (hchk.2.2.1 (hinj (hba.trans h.symm))).elim
  · exact (hchk.2.1 (hinj (hab.trans h.symm))).elim
  · exact (hfix c h).elim
  · exact h

private theorem nonCrossing_eq_antipodal (S : GhzSimple8) {r g k : ℕ}
    (hrg : r ≠ g) (hkr : k ≠ r) (hkg : k ≠ g)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {f : Fin 8 → Fin 8} (hf : S.IsMonoPM k f) (hnc : ∀ x, ¬ isCrossing x (f x)) :
    ∀ x, f x = x + 4 := by
  have heven := nonCrossing_parity S hkr hkg hred hgreen hf hnc
  have h0 : f 0 = 2 ∨ f 0 = 4 ∨ f 0 = 6 := by
    have hp := heven 0; have hne := hf.2.1 0
    generalize hy : f 0 = y at hp hne
    fin_cases y <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact (hne rfl).elim
      | exact absurd hp (by decide)
  have h1 : f 1 = 3 ∨ f 1 = 5 ∨ f 1 = 7 := by
    have hp := heven 1; have hne := hf.2.1 1
    generalize hy : f 1 = y at hp hne
    fin_cases y <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact (hne rfl).elim
      | exact absurd hp (by decide)
  rcases h0 with h02 | h04 | h06 <;> rcases h1 with h13 | h15 | h17
  · have h46 := nonCrossing_pair_rest hf.1 hf.2.1 heven 0 2 4 6 h02 (by decide)
    exact False.elim (S.two_four_contra 0 2 1 3 4 5 6 7 hkr (by decide)
      (hf.edge 0 2 h02) (hf.edge 1 3 h13)
      (fun h ↦ hkr (S.hasColor_unique h.1 (hred.edge 0 1 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.2 (hgreen.edge 2 1 rfl)))
      (hred.edge 4 5 rfl) (hred.edge 6 7 rfl)
      (fun h ↦ hkr (S.hasColor_unique (hf.edge 4 6 h46) h.1))
      (fun h ↦ hrg.symm (S.hasColor_unique (hgreen.edge 5 6 rfl) h.2)))
  · have h46 := nonCrossing_pair_rest hf.1 hf.2.1 heven 0 2 4 6 h02 (by decide)
    exact False.elim (S.two_two_four_contra 2 3 7 0 1 5 4 6 hrg hkr.symm hkg.symm (by decide)
      (hred.edge 2 3 rfl) (hgreen.edge 7 0 rfl) (hf.edge 1 5 h15) (hf.edge 4 6 h46)
      (fun h ↦ hkg (S.hasColor_unique h.2 (hgreen.edge 5 6 rfl)))
      (fun h ↦ hkr (S.hasColor_unique h.2 (hred.edge 5 4 rfl))))
  · have h35 := nonCrossing_pair_rest hf.1 hf.2.1 heven 1 7 3 5 h17 (by decide)
    exact False.elim (S.two_four_contra 0 2 1 7 3 4 5 6 hkg (by decide)
      (hf.edge 0 2 h02) (hf.edge 1 7 h17)
      (fun h ↦ hkr (S.hasColor_unique h.1 (hred.edge 0 1 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.1 (hgreen.edge 0 7 rfl)))
      (hgreen.edge 3 4 rfl) (hgreen.edge 5 6 rfl)
      (fun h ↦ hkg (S.hasColor_unique (hf.edge 3 5 h35) h.1))
      (fun h ↦ hrg (S.hasColor_unique (hred.edge 4 5 rfl) h.2)))
  · have h26 := nonCrossing_pair_rest hf.1 hf.2.1 heven 0 4 2 6 h04 (by decide)
    have h57 := nonCrossing_pair_rest hf.1 hf.2.1 heven 1 3 5 7 h13 (by decide)
    exact False.elim (S.two_two_four_contra 0 1 3 4 2 6 5 7 hrg hkr.symm hkg.symm (by decide)
      (hred.edge 0 1 rfl) (hgreen.edge 3 4 rfl) (hf.edge 2 6 h26) (hf.edge 5 7 h57)
      (fun h ↦ hkr (S.hasColor_unique h.2 (hred.edge 6 7 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.2 (hgreen.edge 6 5 rfl))))
  · have h26 := nonCrossing_pair_rest hf.1 hf.2.1 heven 0 4 2 6 h04 (by decide)
    have h37 := nonCrossing_pair_rest hf.1 hf.2.1 heven 1 5 3 7 h15 (by decide)
    have h40 : f 4 = 0 := by rw [← h04, hf.1]
    have h51 : f 5 = 1 := by rw [← h15, hf.1]
    have h62 : f 6 = 2 := by rw [← h26, hf.1]
    have h73 : f 7 = 3 := by rw [← h37, hf.1]
    intro x; fin_cases x <;> assumption
  · have h35 := nonCrossing_pair_rest hf.1 hf.2.1 heven 1 7 3 5 h17 (by decide)
    exact False.elim (S.two_two_four_contra 1 2 6 7 0 4 3 5 hrg.symm hkg.symm hkr.symm (by decide)
      (hgreen.edge 1 2 rfl) (hred.edge 6 7 rfl) (hf.edge 0 4 h04) (hf.edge 3 5 h35)
      (fun h ↦ hkr (S.hasColor_unique h.2 (hred.edge 4 5 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.2 (hgreen.edge 4 3 rfl))))
  · have h57 := nonCrossing_pair_rest hf.1 hf.2.1 heven 1 3 5 7 h13 (by decide)
    exact False.elim (S.two_four_contra 0 6 5 7 1 2 3 4 hkg (by decide)
      (hf.edge 0 6 h06) (hf.edge 5 7 h57)
      (fun h ↦ hkr (S.hasColor_unique h.2 (hred.edge 6 7 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.2 (hgreen.edge 6 5 rfl)))
      (hgreen.edge 1 2 rfl) (hgreen.edge 3 4 rfl)
      (fun h ↦ hkg (S.hasColor_unique (hf.edge 1 3 h13) h.1))
      (fun h ↦ hrg (S.hasColor_unique (hred.edge 2 3 rfl) h.2)))
  · have h37 := nonCrossing_pair_rest hf.1 hf.2.1 heven 1 5 3 7 h15 (by decide)
    exact False.elim (S.two_two_four_contra 1 2 4 5 0 6 3 7 hrg.symm hkg.symm hkr.symm (by decide)
      (hgreen.edge 1 2 rfl) (hred.edge 4 5 rfl) (hf.edge 0 6 h06) (hf.edge 3 7 h37)
      (fun h ↦ hkr (S.hasColor_unique h.2 (hred.edge 6 7 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.1 (hgreen.edge 0 7 rfl))))
  · have h24 := nonCrossing_pair_rest hf.1 hf.2.1 heven 0 6 2 4 h06 (by decide)
    exact False.elim (S.two_four_contra 0 6 1 7 2 3 4 5 hkr (by decide)
      (hf.edge 0 6 h06) (hf.edge 1 7 h17)
      (fun h ↦ hkr (S.hasColor_unique h.1 (hred.edge 0 1 rfl)))
      (fun h ↦ hkg (S.hasColor_unique h.1 (hgreen.edge 0 7 rfl)))
      (hred.edge 2 3 rfl) (hred.edge 4 5 rfl)
      (fun h ↦ hkr (S.hasColor_unique (hf.edge 2 4 h24) h.1))
      (fun h ↦ hrg.symm (S.hasColor_unique (hgreen.edge 3 4 rfl) h.2)))

private theorem antipodal_vs_crossing_contra (S : GhzSimple8) {r g k₁ k₂ : ℕ}
    (hrg : r ≠ g) (h1r : k₁ ≠ r) (h1g : k₁ ≠ g) (h2r : k₂ ≠ r) (h2g : k₂ ≠ g) (h12 : k₁ ≠ k₂)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {f₁ f₂ : Fin 8 → Fin 8} (hf1 : S.IsMonoPM k₁ f₁) (hf2 : S.IsMonoPM k₂ f₂)
    (hant : ∀ x, f₂ x = x + 4) {t : Fin 8} (ht : f₁ t = t + 3) : False := by
  have hdisj := hf1.disjoint_of_ne hf2 h12
  have hcls := (crossing_at_t S hrg h1r h1g hred hgreen hf1 ht).2
  rcases hcls with rfl | rfl | rfl | rfl | rfl | rfl
  · exact S.two_four_contra 0 5 1 4 2 6 3 7 h12 (by decide)
      (hf1.edge 0 5 rfl) (hf1.edge 1 4 rfl)
      (fun h ↦ h1r (S.hasColor_unique h.1 (hred.edge 0 1 rfl)))
      (fun h ↦ h12 (S.hasColor_unique h.1 (hf2.edge 0 4 (hant 0))))
      (hf2.edge 2 6 (hant 2)) (hf2.edge 3 7 (hant 3))
      (fun h ↦ h2r (S.hasColor_unique h.1 (hred.edge 2 3 rfl)))
      (fun h ↦ h12 (S.hasColor_unique (hf1.edge 2 7 rfl) h.1))
  · exact S.two_four_contra 1 6 2 5 3 7 0 4 h12 (by decide)
      (hf1.edge 1 6 rfl) (hf1.edge 2 5 rfl)
      (fun h ↦ h1g (S.hasColor_unique h.1 (hgreen.edge 1 2 rfl)))
      (fun h ↦ h12 (S.hasColor_unique h.1 (hf2.edge 1 5 (hant 1))))
      (hf2.edge 3 7 (hant 3)) (hf2.edge 0 4 (hant 0))
      (fun h ↦ h12 (S.hasColor_unique (hf1.edge 3 0 rfl) h.1))
      (fun h ↦ h2g (S.hasColor_unique h.1 (hgreen.edge 3 4 rfl)))
  · exact hdisj 0 (by simp [pmCrossC0, hant 0])
  · exact hdisj 1 (by simp [pmCrossC1, hant 1])
  · exact hdisj 2 (by simp [pmCrossC2, hant 2])
  · exact hdisj 0 (by simp [pmCrossC3, hant 0])

private theorem two_crossing_contra (S : GhzSimple8) {r g b br : ℕ}
    (hrg : r ≠ g) (hrb : r ≠ b) (hrbr : r ≠ br) (hgb : g ≠ b) (hgbr : g ≠ br) (hbbr : b ≠ br)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {fb fbr : Fin 8 → Fin 8} (hfb : S.IsMonoPM b fb) (hfbr : S.IsMonoPM br fbr)
    {tb tbr : Fin 8} (htb : fb tb = tb + 3) (htbr : fbr tbr = tbr + 3) : False := by
  have hcross_pair {k₁ k₂ : ℕ} {f₁ f₂ : Fin 8 → Fin 8} (h1r : k₁ ≠ r) (h1g : k₁ ≠ g)
      (h2r : k₂ ≠ r) (h2g : k₂ ≠ g) (hf1 : S.IsMonoPM k₁ f₁) (hf2 : S.IsMonoPM k₂ f₂)
      (t : Fin 8) (htodd : t.1 % 2 = 1) (h1 : f₁ t = t + 3) (h2 : f₂ (t + 1) = (t + 1) + 3) :
      False := by
    have hd1 := (crossing_at_t S hrg h1r h1g hred hgreen hf1 h1).1
    simp only [htodd, ↓reduceIte] at hd1
    have hd2 := (crossing_at_t S hrg h2r h2g hred hgreen hf2 h2).1
    have hteven : (t + 1).1 % 2 ≠ 1 := by fin_cases t <;> simp_all
    simp only [hteven, ↓reduceIte] at hd2
    have hs1 : (t + 1) + 4 = t + 5 := by fin_cases t <;> decide
    have hs2 : (t + 1) + 6 = t + 7 := by fin_cases t <;> decide
    rw [hs1, hs2] at hd2
    exact hrg (S.hasColor_unique hd2.1 hd1.2)
  have hC0C2 {k₁ k₂ : ℕ} {f₁ f₂ : Fin 8 → Fin 8} (h1r : k₁ ≠ r) (h2r : k₂ ≠ r) (h12 : k₁ ≠ k₂)
      (hf1 : S.IsMonoPM k₁ f₁) (hf2 : S.IsMonoPM k₂ f₂)
      (heq1 : f₁ = pmCrossC0) (heq2 : f₂ = pmCrossC2) : False := by
    subst heq1 heq2
    exact S.two_four_contra 0 1 4 5 2 6 3 7 h2r.symm (by decide)
      (hred.edge 0 1 rfl) (hred.edge 4 5 rfl)
      (fun h ↦ h1r (S.hasColor_unique (hf1.edge 0 4 rfl) h.1))
      (fun h ↦ h2r (S.hasColor_unique (hf2.edge 0 5 rfl) h.1))
      (hf2.edge 2 6 rfl) (hf2.edge 3 7 rfl)
      (fun h ↦ h2r (S.hasColor_unique h.1 (hred.edge 2 3 rfl)))
      (fun h ↦ h12 (S.hasColor_unique (hf1.edge 2 7 rfl) h.1))
  have hC1C3 {k₁ k₂ : ℕ} {f₁ f₂ : Fin 8 → Fin 8} (h1g : k₁ ≠ g) (h2g : k₂ ≠ g) (h12 : k₁ ≠ k₂)
      (hf1 : S.IsMonoPM k₁ f₁) (hf2 : S.IsMonoPM k₂ f₂)
      (heq1 : f₁ = pmCrossC1) (heq2 : f₂ = pmCrossC3) : False := by
    subst heq1 heq2
    exact S.two_four_contra 1 2 5 6 3 7 0 4 h2g.symm (by decide)
      (hgreen.edge 1 2 rfl) (hgreen.edge 5 6 rfl)
      (fun h ↦ h1g (S.hasColor_unique (hf1.edge 1 5 rfl) h.1))
      (fun h ↦ h2g (S.hasColor_unique (hf2.edge 1 6 rfl) h.1))
      (hf2.edge 3 7 rfl) (hf2.edge 0 4 rfl)
      (fun h ↦ h12 (S.hasColor_unique (hf1.edge 3 0 rfl) h.1))
      (fun h ↦ h2g (S.hasColor_unique h.1 (hgreen.edge 3 4 rfl)))
  have hdisj := hfb.disjoint_of_ne hfbr hbbr
  have hcb_cls := (crossing_at_t S hrg hrb.symm hgb.symm hred hgreen hfb htb).2
  have hcbr_cls := (crossing_at_t S hrg hrbr.symm hgbr.symm hred hgreen hfbr htbr).2
  rcases hcb_cls with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcbr_cls with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact hdisj 0 rfl | exact hdisj 1 rfl | exact hdisj 2 rfl | exact hdisj 3 rfl
    | exact hcross_pair hrb.symm hgb.symm hrbr.symm hgbr.symm hfb hfbr 7 (by decide) rfl rfl
    | exact hcross_pair hrb.symm hgb.symm hrbr.symm hgbr.symm hfb hfbr 1 (by decide) rfl rfl
    | exact hcross_pair hrbr.symm hgbr.symm hrb.symm hgb.symm hfbr hfb 7 (by decide) rfl rfl
    | exact hcross_pair hrbr.symm hgbr.symm hrb.symm hgb.symm hfbr hfb 1 (by decide) rfl rfl
    | exact hC0C2 hrb.symm hrbr.symm hbbr hfb hfbr rfl rfl
    | exact hC0C2 hrbr.symm hrb.symm hbbr.symm hfbr hfb rfl rfl
    | exact hC1C3 hgb.symm hgbr.symm hbbr hfb hfbr rfl rfl
    | exact hC1C3 hgbr.symm hgb.symm hbbr.symm hfbr hfb rfl rfl

private theorem case2_contradiction (S : GhzSimple8) {r g b br : ℕ}
    (hrg : r ≠ g) (hrb : r ≠ b) (hrbr : r ≠ br) (hgb : g ≠ b) (hgbr : g ≠ br) (hbbr : b ≠ br)
    (hred : S.IsMonoPM r pmRed) (hgreen : S.IsMonoPM g pmGreenCycle)
    {fb fbr : Fin 8 → Fin 8} (hfb : S.IsMonoPM b fb) (hfbr : S.IsMonoPM br fbr) : False := by
  have hex_shift {k : ℕ} {f : Fin 8 → Fin 8} (hf : S.IsMonoPM k f)
      (hx : ∃ x, isCrossing x (f x)) : ∃ t, f t = t + 3 := by
    obtain ⟨x, h | h⟩ := hx
    · exact ⟨x, add_comm 3 x ▸ eq_add_of_sub_eq h⟩
    · exact ⟨f x, by rw [hf.1]; exact add_comm 3 (f x) ▸ eq_add_of_sub_eq h⟩
  by_cases hcb : ∃ x, isCrossing x (fb x)
  · obtain ⟨tb, htb⟩ := hex_shift hfb hcb
    by_cases hcbr : ∃ x, isCrossing x (fbr x)
    · obtain ⟨tbr, htbr⟩ := hex_shift hfbr hcbr
      exact two_crossing_contra S hrg hrb hrbr hgb hgbr hbbr hred hgreen hfb hfbr htb htbr
    · push Not at hcbr
      have hant := nonCrossing_eq_antipodal S hrg hrbr.symm hgbr.symm hred hgreen hfbr hcbr
      exact antipodal_vs_crossing_contra S hrg hrb.symm hgb.symm hrbr.symm hgbr.symm hbbr
        hred hgreen hfb hfbr hant htb
  · push Not at hcb
    have hant := nonCrossing_eq_antipodal S hrg hrb.symm hgb.symm hred hgreen hfb hcb
    by_cases hcbr : ∃ x, isCrossing x (fbr x)
    · obtain ⟨tbr, htbr⟩ := hex_shift hfbr hcbr
      exact antipodal_vs_crossing_contra S hrg hrbr.symm hgbr.symm hrb.symm hgb.symm hbbr.symm
        hred hgreen hfbr hfb hant htbr
    · push Not at hcbr
      have hant2 := nonCrossing_eq_antipodal S hrg hrbr.symm hgbr.symm hred hgreen hfbr hcbr
      exact hfb.disjoint_of_ne hfbr hbbr 0 ((hant 0).trans (hant2 0).symm)

/-! ### 5. Eight-Vertex Upper Bound -/

/-- Every simple graph on `8` vertices has matching index at most `3`. -/
theorem matchingIndex_le_three_of_card_eq_eight {V : Type u} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = 8) : G.matchingIndex ≤ 3 := by
  classical
  let e : Fin 8 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let G8 : SimpleGraph (Fin 8) := G.comap e
  let φ : G8 ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  rw [← φ.matchingIndex_eq, SimpleGraph.matchingIndex_def]
  by_contra hgt
  have hge4 : 4 ≤ (Graph.ofSimpleGraph G8).matchingIndex := by omega
  obtain ⟨c, w, hghz, hc⟩ :=
    (Graph.ofSimpleGraph G8).exists_isGhzGraph_ghzDimension_eq_matchingIndex
  let S : GhzSimple8 := ⟨G8, c, w, hghz⟩
  let K : Set ℕ := {k : ℕ | ((Graph.ofSimpleGraph G8).matchingsOfColoring c (fun _ ↦ k)).Nonempty}
  have hKfin : K.Finite := by
    refine (Set.finite_range c).subset fun k ⟨M, hM⟩ ↦ ?_
    have hM' := ((Graph.ofSimpleGraph G8).mem_matchingsOfColoring_iff c (fun _ ↦ k) M).1 hM
    obtain ⟨e0, -, -, hec⟩ := hM'.2 ⟨0, trivial⟩
    exact ⟨e0.1, hec⟩
  have hKcard : 4 ≤ hKfin.toFinset.card := by
    have hdim := (Graph.ofSimpleGraph G8).ghzDimension_eq_ncard_colors c ⟨0, trivial⟩
    rw [hc] at hdim
    change (Graph.ofSimpleGraph G8).matchingIndex = K.ncard at hdim
    rw [Set.ncard_eq_toFinset_card K hKfin] at hdim
    omega
  have hpm (k : ℕ) (hk : k ∈ hKfin.toFinset) : ∃ f, S.IsMonoPM k f :=
    S.exists_isMonoPM_of_nonempty ((Set.Finite.mem_toFinset hKfin).1 hk)
  by_cases hno8 : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ f₁ f₂, S.IsMonoPM k₁ f₁ → S.IsMonoPM k₂ f₂ →
      ∀ x, f₂ (f₁ (f₂ (f₁ x))) = x
  · obtain ⟨r, hrK⟩ := Finset.card_pos.1 (by omega : 0 < hKfin.toFinset.card)
    have h1 : 3 ≤ (hKfin.toFinset.erase r).card := by rw [Finset.card_erase_of_mem hrK]; omega
    obtain ⟨g, hgK1⟩ := Finset.card_pos.1 (by omega : 0 < (hKfin.toFinset.erase r).card)
    have h2 : 2 ≤ ((hKfin.toFinset.erase r).erase g).card := by
      rw [Finset.card_erase_of_mem hgK1]; omega
    obtain ⟨b, hbK2⟩ := Finset.card_pos.1 (by omega : 0 < ((hKfin.toFinset.erase r).erase g).card)
    have hbK1 : b ∈ hKfin.toFinset.erase r := Finset.mem_of_mem_erase hbK2
    exact case1_contradiction S (Finset.ne_of_mem_erase hgK1).symm
      (Finset.ne_of_mem_erase hbK1).symm (Finset.ne_of_mem_erase hbK2).symm hno8
      (hpm r hrK) (hpm g (Finset.mem_of_mem_erase hgK1)) (hpm b (Finset.mem_of_mem_erase hbK1))
  · push Not at hno8
    obtain ⟨k₁, k₂, hk12, f₁, f₂, hf₁, hf₂, x₀, hx₀⟩ := hno8
    have hcard_er (s : Finset ℕ) (a : ℕ) : s.card - 1 ≤ (s.erase a).card := by
      by_cases ha : a ∈ s
      · rw [Finset.card_erase_of_mem ha]
      · rw [Finset.erase_eq_of_notMem ha]; omega
    have hRcard : 2 ≤ ((hKfin.toFinset.erase k₁).erase k₂).card := by
      have h1 := hcard_er hKfin.toFinset k₁
      have h2 := hcard_er (hKfin.toFinset.erase k₁) k₂
      omega
    obtain ⟨k₃, hk3R⟩ := Finset.card_pos.1
      (by omega : 0 < ((hKfin.toFinset.erase k₁).erase k₂).card)
    have hR2 : 1 ≤ (((hKfin.toFinset.erase k₁).erase k₂).erase k₃).card := by
      rw [Finset.card_erase_of_mem hk3R]; omega
    obtain ⟨k₄, hk4R3⟩ := Finset.card_pos.1
      (by omega : 0 < (((hKfin.toFinset.erase k₁).erase k₂).erase k₃).card)
    have hk4R : k₄ ∈ (hKfin.toFinset.erase k₁).erase k₂ := Finset.mem_of_mem_erase hk4R3
    obtain ⟨f₃, hf₃⟩ := hpm k₃ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk3R))
    obtain ⟨f₄, hf₄⟩ := hpm k₄ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk4R))
    obtain ⟨σ, hσ1, hσ2⟩ := hasAlt8Cycle_of_exists_ne hf₁.1 hf₂.1 hf₁.2.1 hf₂.2.1
      (hf₁.disjoint_of_ne hf₂ hk12) ⟨x₀, hx₀⟩
    let S' := S.relabel σ
    have hred' : S'.IsMonoPM k₁ pmRed := by
      have := S.relabel_isMonoPM σ hf₁
      rwa [show (fun x ↦ σ.symm (f₁ (σ x))) = pmRed from funext hσ1] at this
    have hgreen' : S'.IsMonoPM k₂ pmGreenCycle := by
      have := S.relabel_isMonoPM σ hf₂
      rwa [show (fun x ↦ σ.symm (f₂ (σ x))) = pmGreenCycle from funext hσ2] at this
    exact case2_contradiction S' hk12
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk3R)).symm
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk4R)).symm
      (Finset.ne_of_mem_erase hk3R).symm (Finset.ne_of_mem_erase hk4R).symm
      (Finset.ne_of_mem_erase hk4R3).symm hred' hgreen'
      (S.relabel_isMonoPM σ hf₃) (S.relabel_isMonoPM σ hf₄)

/-- Theorem 6 (`thm:six_eight_vertices`): every finite simple graph on `6` vertices has matching
index at most `2`, and every finite simple graph on `8` vertices has matching index at most `3`. -/
theorem thm_six_eight_vertices {V : Type u} (G : SimpleGraph V) [Fintype V] :
    (Fintype.card V = 6 → G.matchingIndex ≤ 2) ∧ (Fintype.card V = 8 → G.matchingIndex ≤ 3) :=
  ⟨matchingIndex_le_two_of_card_eq_six G, matchingIndex_le_three_of_card_eq_eight G⟩

end Papers.arxiv_2610_22190

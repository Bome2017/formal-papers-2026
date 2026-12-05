module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28118.Constructions
public import Papers.arxiv_2609_28118.Defs

import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Digon-Smoothing Reduction for Bridgeless Claw-Free Cubic Multigraphs

This module proves the Hakobyan--Mkrtchyan digon-smoothing reduction under standard Lean axioms:
every finite connected loopless bridgeless claw-free cubic multigraph `G` is either simple,
isomorphic to `K₂³`, or obtained by replacing an edge of a strictly smaller finite connected
loopless bridgeless claw-free cubic multigraph `G'` by a digon.

## Main declarations

* `Papers.arxiv_2609_28118.digon_smoothing_reduction`: the Hakobyan--Mkrtchyan structural
  reduction for finite connected loopless bridgeless claw-free cubic multigraphs.

## Source correspondence

Corresponds to the Hakobyan--Mkrtchyan digon-replacement reduction in Subsection 2.1
(`Manuscript.tex:481-503`) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Papers.arxiv_2609_28118

section Helpers

variable {α : Type u} {β : Type v}

private theorem ncard_incidenceSet_eq_three {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) {x : α} (hx : x ∈ V(G)) : (G.incidenceSet x).ncard = 3 := by
  have hdeg := (isCubic_def G).mp hcubic x hx
  rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.loopSet_eq_empty, Set.ncard_empty,
    add_zero] at hdeg
  exact hdeg

private theorem exists_unique_third_of_ncard_eq_three {γ : Type*} {s : Set γ} {a b : γ}
    (hs : s.Finite) (hcard : s.ncard = 3) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c, c ∈ s ∧ c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  have hsub : ({a, b} : Set γ) ⊆ s := by
    intro z hz
    rcases hz with rfl | rfl <;> assumption
  have hdiff_add : (s \ {a, b}).ncard + ({a, b} : Set γ).ncard = s.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub hs
  have hpair : ({a, b} : Set γ).ncard = 2 := Set.ncard_pair hab
  have hdiff_one : (s \ {a, b}).ncard = 1 := by omega
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hdiff_one
  have hc_mem : c ∈ s \ {a, b} := by rw [hc]; exact Set.mem_singleton c
  have hcs : c ∈ s := hc_mem.1
  have hca : c ≠ a := fun h ↦ hc_mem.2 (Or.inl h)
  have hcb : c ≠ b := fun h ↦ hc_mem.2 (Or.inr h)
  refine ⟨c, hcs, hca, hcb, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · have hzdiff : z ∈ s \ {a, b} := ⟨hz, by simp [hza, hzb]⟩
        rw [hc, Set.mem_singleton_iff] at hzdiff
        exact Or.inr (Or.inr hzdiff)
  · rintro (rfl | rfl | rfl) <;> assumption

private theorem exists_parallel_of_not_simple {G : Graph α β} [G.Loopless] (hns : ¬ G.Simple) :
    ∃ e₁ e₂ x y, G.IsLink e₁ x y ∧ G.IsLink e₂ x y ∧ e₁ ≠ e₂ := by
  by_contra h
  push Not at h
  exact hns ⟨fun e f x y he hf ↦ h e f x y he hf⟩

private theorem iso_k2Three_of_triple_edge {G : Graph α β} [G.Loopless]
    (hconn : G.Connected) {x y : α} {e₁ e₂ e₃ : β}
    (he₁ : G.IsLink e₁ x y) (he₂ : G.IsLink e₂ x y) (he₃ : G.IsLink e₃ x y)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hincx : G.incidenceSet x = {e₁, e₂, e₃}) (hincy : G.incidenceSet y = {e₁, e₂, e₃}) :
    Nonempty (G.Iso k2ThreeGraph) := by
  classical
  have hxy : x ≠ y := he₁.ne
  have hxV : x ∈ V(G) := he₁.left_mem
  have hyV : y ∈ V(G) := he₁.right_mem
  have hcut : G.edgeCut {x, y} = ∅ := by
    ext e
    simp only [Graph.mem_edgeCut_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro a b hab ha hb
    rcases ha with ha | ha
    · subst ha
      have he : e ∈ G.incidenceSet a := hab.inc_left
      rw [hincx] at he
      rcases he with rfl | rfl | rfl
      · exact hb (Or.inr (he₁.right_unique hab).symm)
      · exact hb (Or.inr (he₂.right_unique hab).symm)
      · exact hb (Or.inr (he₃.right_unique hab).symm)
    · subst ha
      have he : e ∈ G.incidenceSet a := hab.inc_left
      rw [hincy] at he
      rcases he with rfl | rfl | rfl
      · exact hb (Or.inl (he₁.symm.right_unique hab).symm)
      · exact hb (Or.inl (he₂.symm.right_unique hab).symm)
      · exact hb (Or.inl (he₃.symm.right_unique hab).symm)
  have hV : ∀ z ∈ V(G), z = x ∨ z = y := fun z hz ↦
    (hconn.reachable hxV hz).mem_of_edgeCut_eq_empty hcut (Or.inl rfl)
  have hE : ∀ e ∈ E(G), e = e₁ ∨ e = e₂ ∨ e = e₃ := by
    intro e he
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
    rcases hV a hab.left_mem with ha | ha
    · have : e ∈ G.incidenceSet x := ha ▸ hab.inc_left
      rwa [hincx] at this
    · have : e ∈ G.incidenceSet y := ha ▸ hab.inc_left
      rwa [hincy] at this
  have hVk : ∀ b : Bool, b ∈ V(k2ThreeGraph) := fun b ↦ by
    rw [k2ThreeGraph_def]; cases b <;> simp
  have hEk : ∀ i : Fin 3, i ∈ E(k2ThreeGraph) := fun i ↦ by
    rw [k2ThreeGraph_def]; simp
  let vEquiv : V(G) ≃ V(k2ThreeGraph) :=
    { toFun := fun z ↦ ⟨if z.1 = x then false else true, hVk _⟩
      invFun := fun b ↦ if b.1 = false then ⟨x, hxV⟩ else ⟨y, hyV⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        rcases hV z.1 z.2 with hz | hz <;> simp [hz, hxy.symm]
      right_inv := fun b ↦ by
        apply Subtype.ext
        cases hb : b.1
        · simp [hb]
        · simp [hb, hxy.symm] }
  let eEquiv : E(G) ≃ E(k2ThreeGraph) :=
    { toFun := fun e ↦
        ⟨if e.1 = e₁ then (0 : Fin 3) else if e.1 = e₂ then 1 else 2, hEk _⟩
      invFun := fun i ↦
        match i.1 with
        | ⟨0, _⟩ => ⟨e₁, he₁.edge_mem⟩
        | ⟨1, _⟩ => ⟨e₂, he₂.edge_mem⟩
        | ⟨2, _⟩ => ⟨e₃, he₃.edge_mem⟩
      left_inv := fun e ↦ by
        apply Subtype.ext
        rcases hE e.1 e.2 with he | he | he
        · simp [he]
        · simp [he, h12.symm]
        · simp [he, h13.symm, h23.symm]
      right_inv := fun i ↦ by
        apply Subtype.ext
        rcases i with ⟨⟨n, hn⟩, _⟩
        match n, hn with
        | 0, _ => simp
        | 1, _ => simp [h12.symm]
        | 2, _ => simp [h13.symm, h23.symm] }
  refine ⟨⟨vEquiv, eEquiv, fun e a b ↦ ?_⟩⟩
  have hbanana : k2ThreeGraph.IsLink (eEquiv e).1 (vEquiv a).1 (vEquiv b).1 ↔
      ((vEquiv a).1 = false ∧ (vEquiv b).1 = true) ∨
      ((vEquiv a).1 = true ∧ (vEquiv b).1 = false) := by
    simp [k2ThreeGraph_def]
  have helink : G.IsLink e.1 x y := by
    rcases hE e.1 e.2 with h | h | h <;> rw [h] <;> assumption
  have hlink_iff : G.IsLink e.1 a.1 b.1 ↔ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x) := by
    rw [helink.isLink_iff_sym2_eq, Sym2.eq_iff]
    tauto
  rw [hbanana, hlink_iff]
  simp only [vEquiv, Equiv.coe_fn_mk]
  rcases hV a.1 a.2 with ha | ha <;> rcases hV b.1 b.2 with hb | hb <;>
    simp [ha, hb, hxy, hxy.symm]

private structure DigonCfg (G : Graph α β) where
  x : α
  y : α
  u : α
  v : α
  e₁ : β
  e₂ : β
  e_ux : β
  e_yv : β
  he₁ : G.IsLink e₁ x y
  he₂ : G.IsLink e₂ x y
  he_ux : G.IsLink e_ux x u
  he_yv : G.IsLink e_yv y v
  hxy : x ≠ y
  hux : u ≠ x
  huy : u ≠ y
  hvx : v ≠ x
  hvy : v ≠ y
  huv : u ≠ v
  h12 : e₁ ≠ e₂
  h1ux : e₁ ≠ e_ux
  h1yv : e₁ ≠ e_yv
  h2ux : e₂ ≠ e_ux
  h2yv : e₂ ≠ e_yv
  huxyv : e_ux ≠ e_yv
  hincx : G.incidenceSet x = {e₁, e₂, e_ux}
  hincy : G.incidenceSet y = {e₁, e₂, e_yv}

private def DigonCfg.smooth {G : Graph α β} (c : DigonCfg G) : Graph α β where
  vertexSet := V(G) \ {c.x, c.y}
  IsLink e a b :=
    (e = c.e_ux ∧ ((a = c.u ∧ b = c.v) ∨ (a = c.v ∧ b = c.u))) ∨
    (e ≠ c.e_ux ∧ e ≠ c.e_yv ∧ e ≠ c.e₁ ∧ e ≠ c.e₂ ∧ G.IsLink e a b)
  isLink_symm := by
    intro e _
    refine ⟨fun a b h ↦ ?_⟩
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e a b p q h1 h2
    rcases h1 with ⟨rfl, h1⟩ | ⟨hne, _, _, _, h1⟩
    · rcases h2 with ⟨_, h2⟩ | ⟨hne, _⟩
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp
      · exact absurd rfl hne
    · rcases h2 with ⟨rfl, _⟩ | ⟨_, _, _, _, h2⟩
      · exact absurd rfl hne
      · exact h1.left_eq_or_eq h2
  left_mem_of_isLink := by
    intro e a b h
    rcases h with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨c.he_ux.right_mem, by simp [c.hux, c.huy]⟩
    · exact ⟨c.he_yv.right_mem, by simp [c.hvx, c.hvy]⟩
    · refine ⟨h5.left_mem, ?_⟩
      rintro (ha | ha)
      · have : e ∈ G.incidenceSet c.x := ha ▸ h5.inc_left
        rw [c.hincx] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      · have : e ∈ G.incidenceSet c.y := ha ▸ h5.inc_left
        rw [c.hincy] at this
        rcases this with rfl | rfl | rfl <;> contradiction

private theorem DigonCfg.smooth_isLink_new {G : Graph α β} (c : DigonCfg G) :
    c.smooth.IsLink c.e_ux c.u c.v :=
  Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem DigonCfg.smooth_edgeSet {G : Graph α β} (c : DigonCfg G) :
    E(c.smooth) = E(G) \ {c.e₁, c.e₂, c.e_yv} := by
  ext e
  constructor
  · rintro ⟨a, b, h⟩
    rcases h with ⟨rfl, _⟩ | ⟨_, hyv, h1, h2, hlink⟩
    · exact ⟨c.he_ux.edge_mem, by simp [c.h1ux.symm, c.h2ux.symm, c.huxyv]⟩
    · exact ⟨hlink.edge_mem, by simp [h1, h2, hyv]⟩
  · rintro ⟨heG, hnot⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    rcases hnot with ⟨h1, h2, hyv⟩
    by_cases hux_eq : e = c.e_ux
    · subst hux_eq
      exact c.smooth_isLink_new.edge_mem
    · obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact ⟨a, b, Or.inr ⟨hux_eq, hyv, h1, h2, hab⟩⟩

private theorem DigonCfg.smooth_loopless {G : Graph α β} [G.Loopless] (c : DigonCfg G) :
    c.smooth.Loopless := ⟨fun e a h ↦ by
  rw [← Graph.isLink_self_iff] at h
  rcases h with ⟨_, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨_, _, _, _, hlink⟩
  · exact c.huv heq
  · exact c.huv heq.symm
  · exact G.not_isLoopAt e a hlink⟩

private theorem DigonCfg.smooth_edgeCut_eq {G : Graph α β} (c : DigonCfg G)
    {S T : Set α} (huv_iff : c.u ∈ S ↔ c.v ∈ S)
    (hT_V : ∀ w ∈ V(c.smooth), w ∈ T ↔ w ∈ S)
    (hxT : c.x ∈ T ↔ c.u ∈ S) (hyT : c.y ∈ T ↔ c.u ∈ S) :
    G.edgeCut T = c.smooth.edgeCut S := by
  have huV' : c.u ∈ V(c.smooth) := ⟨c.he_ux.right_mem, by simp [c.hux, c.huy]⟩
  have hvV' : c.v ∈ V(c.smooth) := ⟨c.he_yv.right_mem, by simp [c.hvx, c.hvy]⟩
  have huT : c.u ∈ T ↔ c.u ∈ S := hT_V c.u huV'
  have hvT : c.v ∈ T ↔ c.u ∈ S := (hT_V c.v hvV').trans huv_iff.symm
  ext e
  by_cases he1 : e = c.e₁
  · subst he1
    rw [c.he₁.mem_edgeCut_iff, Graph.mem_edgeCut_iff]
    refine iff_of_false (by rw [hxT, hyT]; tauto) ?_
    rintro ⟨a, b, ⟨h, _⟩ | ⟨_, _, hne, _⟩, _⟩
    · exact c.h1ux h
    · exact hne rfl
  · by_cases he2 : e = c.e₂
    · subst he2
      rw [c.he₂.mem_edgeCut_iff, Graph.mem_edgeCut_iff]
      refine iff_of_false (by rw [hxT, hyT]; tauto) ?_
      rintro ⟨a, b, ⟨h, _⟩ | ⟨_, _, _, hne, _⟩, _⟩
      · exact c.h2ux h
      · exact hne rfl
    · by_cases heux : e = c.e_ux
      · subst heux
        rw [c.he_ux.mem_edgeCut_iff, c.smooth_isLink_new.mem_edgeCut_iff, hxT, huT]
        tauto
      · by_cases heyv : e = c.e_yv
        · subst heyv
          rw [c.he_yv.mem_edgeCut_iff, Graph.mem_edgeCut_iff]
          refine iff_of_false (by rw [hyT, hvT]; tauto) ?_
          rintro ⟨a, b, ⟨h, _⟩ | ⟨_, hne, _⟩, _⟩
          · exact c.huxyv h.symm
          · exact hne rfl
        · rw [Graph.mem_edgeCut_iff, Graph.mem_edgeCut_iff]
          constructor
          · rintro ⟨a, b, hab, haT, hbT⟩
            have hlink' : c.smooth.IsLink e a b := Or.inr ⟨heux, heyv, he1, he2, hab⟩
            exact ⟨a, b, hlink', (hT_V a hlink'.left_mem).mp haT,
              mt (hT_V b hlink'.right_mem).mpr hbT⟩
          · rintro ⟨a, b, hab', haS, hbS⟩
            rcases hab' with ⟨rfl, _⟩ | ⟨_, _, _, _, hab⟩
            · exact absurd rfl heux
            · have hlink' : c.smooth.IsLink e a b := Or.inr ⟨heux, heyv, he1, he2, hab⟩
              exact ⟨a, b, hab, (hT_V a hlink'.left_mem).mpr haS,
                mt (hT_V b hlink'.right_mem).mp hbS⟩

private theorem DigonCfg.smooth_isCubic {G : Graph α β} [Finite E(G)] [G.Loopless]
    (c : DigonCfg G) (hcubic : IsCubic G) : IsCubic c.smooth := by
  have hloopless : c.smooth.Loopless := c.smooth_loopless
  have hfinE' : Finite E(c.smooth) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset (c.smooth_edgeSet ▸ Set.sdiff_subset))
  rw [isCubic_def]
  intro z hz
  have hzG : z ∈ V(G) := hz.1
  have hzx : z ≠ c.x := fun h ↦ hz.2 (Or.inl h)
  have hzy : z ≠ c.y := fun h ↦ hz.2 (Or.inr h)
  have hdegG : (G.incidenceSet z).ncard = 3 := ncard_incidenceSet_eq_three hcubic hzG
  rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.loopSet_eq_empty, Set.ncard_empty, add_zero]
  by_cases hzv : z = c.v
  · subst hzv
    have hset : c.smooth.incidenceSet c.v = insert c.e_ux (G.incidenceSet c.v \ {c.e_yv}) := by
      ext e
      simp only [Graph.mem_incidenceSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases heux : e = c.e_ux
      · subst heux; exact iff_of_true c.smooth_isLink_new.inc_right (Or.inl rfl)
      · by_cases heyv : e = c.e_yv
        · subst heyv
          refine iff_of_false ?_ (by simp [c.huxyv.symm])
          rintro ⟨w, ⟨h, _⟩ | ⟨_, hne, _⟩⟩
          · exact c.huxyv h.symm
          · exact hne rfl
        · by_cases he1 : e = c.e₁
          · subst he1
            refine iff_of_false ?_ ?_
            · rintro ⟨w, ⟨h, _⟩ | ⟨_, _, hne, _⟩⟩
              · exact c.h1ux h
              · exact hne rfl
            · rintro (h | ⟨⟨w, hw⟩, _⟩)
              · exact c.h1ux h
              · rcases hw.left_eq_or_eq c.he₁ with h1 | h1
                · exact c.hvx h1
                · exact c.hvy h1
          · by_cases he2 : e = c.e₂
            · subst he2
              refine iff_of_false ?_ ?_
              · rintro ⟨w, ⟨h, _⟩ | ⟨_, _, _, hne, _⟩⟩
                · exact c.h2ux h
                · exact hne rfl
              · rintro (h | ⟨⟨w, hw⟩, _⟩)
                · exact c.h2ux h
                · rcases hw.left_eq_or_eq c.he₂ with h1 | h1
                  · exact c.hvx h1
                  · exact c.hvy h1
            · constructor
              · rintro ⟨w, ⟨rfl, _⟩ | ⟨_, _, _, _, hw⟩⟩
                · exact absurd rfl heux
                · exact Or.inr ⟨⟨w, hw⟩, heyv⟩
              · rintro (rfl | ⟨⟨w, hw⟩, _⟩)
                · exact absurd rfl heux
                · exact ⟨w, Or.inr ⟨heux, heyv, he1, he2, hw⟩⟩
    have hnotmem : c.e_ux ∉ G.incidenceSet c.v \ {c.e_yv} := by
      rintro ⟨⟨w, hw⟩, _⟩
      rcases hw.left_eq_or_eq c.he_ux with h | h
      · exact c.hvx h
      · exact c.huv h.symm
    have hfinv : (G.incidenceSet c.v).Finite := G.finite_incidenceSet c.v
    rw [hset, Set.ncard_insert_of_notMem hnotmem (hfinv.subset Set.sdiff_subset),
      Set.ncard_sdiff_singleton_add_one c.he_yv.inc_right hfinv, hdegG]
  · have hset : c.smooth.incidenceSet z = G.incidenceSet z := by
      ext e
      simp only [Graph.mem_incidenceSet]
      by_cases heux : e = c.e_ux
      · subst heux
        constructor
        · rintro ⟨w, ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hne, _⟩⟩
          · exact c.he_ux.inc_right
          · exact absurd rfl hzv
          · exact absurd rfl hne
        · rintro ⟨w, hw⟩
          rcases hw.left_eq_or_eq c.he_ux with rfl | rfl
          · exact absurd rfl hzx
          · exact c.smooth_isLink_new.inc_left
      · by_cases heyv : e = c.e_yv
        · subst heyv
          refine iff_of_false ?_ ?_
          · rintro ⟨w, ⟨h, _⟩ | ⟨_, hne, _⟩⟩
            · exact c.huxyv h.symm
            · exact hne rfl
          · rintro ⟨w, hw⟩
            rcases hw.left_eq_or_eq c.he_yv with h1 | h1
            · exact hzy h1
            · exact hzv h1
        · by_cases he1 : e = c.e₁
          · subst he1
            refine iff_of_false ?_ ?_
            · rintro ⟨w, ⟨h, _⟩ | ⟨_, _, hne, _⟩⟩
              · exact c.h1ux h
              · exact hne rfl
            · rintro ⟨w, hw⟩
              rcases hw.left_eq_or_eq c.he₁ with h1 | h1
              · exact hzx h1
              · exact hzy h1
          · by_cases he2 : e = c.e₂
            · subst he2
              refine iff_of_false ?_ ?_
              · rintro ⟨w, ⟨h, _⟩ | ⟨_, _, _, hne, _⟩⟩
                · exact c.h2ux h
                · exact hne rfl
              · rintro ⟨w, hw⟩
                rcases hw.left_eq_or_eq c.he₂ with h1 | h1
                · exact hzx h1
                · exact hzy h1
            · constructor
              · rintro ⟨w, ⟨rfl, _⟩ | ⟨_, _, _, _, hw⟩⟩
                · exact absurd rfl heux
                · exact ⟨w, hw⟩
              · rintro ⟨w, hw⟩
                exact ⟨w, Or.inr ⟨heux, heyv, he1, he2, hw⟩⟩
    rw [hset, hdegG]

private theorem DigonCfg.smooth_isClawFree {G : Graph α β} [G.Loopless]
    (c : DigonCfg G) (hcf : IsClawFree G) : IsClawFree c.smooth := by
  have hloopless : c.smooth.Loopless := c.smooth_loopless
  have hadj_of_G : ∀ {p q : α}, p ∈ V(c.smooth) → q ∈ V(c.smooth) →
      G.Adj p q → c.smooth.Adj p q := by
    rintro p q hp hq ⟨e, he⟩
    have hpx : p ≠ c.x := fun h ↦ hp.2 (Or.inl h)
    have hpy : p ≠ c.y := fun h ↦ hp.2 (Or.inr h)
    have hqx : q ≠ c.x := fun h ↦ hq.2 (Or.inl h)
    have hqy : q ≠ c.y := fun h ↦ hq.2 (Or.inr h)
    refine ⟨e, Or.inr ⟨?_, ?_, ?_, ?_, he⟩⟩
    · rintro rfl; rcases he.left_eq_or_eq c.he_ux with rfl | h
      · exact hpx rfl
      · rcases he.symm.left_eq_or_eq c.he_ux with rfl | h2
        · exact hqx rfl
        · exact he.ne (h.trans h2.symm)
    · rintro rfl; rcases he.left_eq_or_eq c.he_yv with rfl | h
      · exact hpy rfl
      · rcases he.symm.left_eq_or_eq c.he_yv with rfl | h2
        · exact hqy rfl
        · exact he.ne (h.trans h2.symm)
    · rintro rfl; rcases he.left_eq_or_eq c.he₁ with rfl | rfl <;> contradiction
    · rintro rfl; rcases he.left_eq_or_eq c.he₂ with rfl | rfl <;> contradiction
  have hnot_adj_x : ∀ {a : α}, a ∈ V(c.smooth) → a ≠ c.u → ¬ G.Adj a c.x := by
    rintro a ha hau ⟨e, he⟩
    have hmem : e ∈ G.incidenceSet c.x := he.inc_right
    rw [c.hincx] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ha.2 (Or.inr (c.he₁.right_unique he.symm).symm)
    · exact ha.2 (Or.inr (c.he₂.right_unique he.symm).symm)
    · exact hau (c.he_ux.right_unique he.symm).symm
  have hnot_adj_y : ∀ {a : α}, a ∈ V(c.smooth) → a ≠ c.v → ¬ G.Adj a c.y := by
    rintro a ha hav ⟨e, he⟩
    have hmem : e ∈ G.incidenceSet c.y := he.inc_right
    rw [c.hincy] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ha.2 (Or.inl (c.he₁.symm.right_unique he.symm).symm)
    · exact ha.2 (Or.inl (c.he₂.symm.right_unique he.symm).symm)
    · exact hav (c.he_yv.right_unique he.symm).symm
  have hcfG := (isClawFree_iff_forall_adj G).mp hcf
  have hu_pair : ∀ {a b : α}, c.smooth.Adj c.u a → c.smooth.Adj c.u b →
      a ≠ b → a ≠ c.v → b ≠ c.v → c.smooth.Adj a b := by
    intro a b hua hub hab hav hbv
    have haG : G.Adj c.u a := by
      rcases hua with ⟨e, ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, hlink⟩⟩
      · exact absurd rfl hav
      · exact absurd h1 c.huv
      · exact ⟨e, hlink⟩
    have hbG : G.Adj c.u b := by
      rcases hub with ⟨e, ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, hlink⟩⟩
      · exact absurd rfl hbv
      · exact absurd h1 c.huv
      · exact ⟨e, hlink⟩
    have hax : a ≠ c.x := fun h ↦ hua.right_mem.2 (Or.inl h)
    have hbx : b ≠ c.x := fun h ↦ hub.right_mem.2 (Or.inl h)
    rcases hcfG c.u a b c.x haG hbG c.he_ux.symm.adj hab hax hbx with h1 | h2 | h3
    · exact hadj_of_G hua.right_mem hub.right_mem h1
    · exact absurd h2 (hnot_adj_x hua.right_mem hua.ne.symm)
    · exact absurd h3 (hnot_adj_x hub.right_mem hub.ne.symm)
  have hv_pair : ∀ {a b : α}, c.smooth.Adj c.v a → c.smooth.Adj c.v b →
      a ≠ b → a ≠ c.u → b ≠ c.u → c.smooth.Adj a b := by
    intro a b hva hvb hab hau hbu
    have haG : G.Adj c.v a := by
      rcases hva with ⟨e, ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, _, hlink⟩⟩
      · exact absurd h1 c.huv.symm
      · exact absurd rfl hau
      · exact ⟨e, hlink⟩
    have hbG : G.Adj c.v b := by
      rcases hvb with ⟨e, ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, _, hlink⟩⟩
      · exact absurd h1 c.huv.symm
      · exact absurd rfl hbu
      · exact ⟨e, hlink⟩
    have hay : a ≠ c.y := fun h ↦ hva.right_mem.2 (Or.inr h)
    have hby : b ≠ c.y := fun h ↦ hvb.right_mem.2 (Or.inr h)
    rcases hcfG c.v a b c.y haG hbG c.he_yv.symm.adj hab hay hby with h1 | h2 | h3
    · exact hadj_of_G hva.right_mem hvb.right_mem h1
    · exact absurd h2 (hnot_adj_y hva.right_mem hva.ne.symm)
    · exact absurd h3 (hnot_adj_y hvb.right_mem hvb.ne.symm)
  rw [isClawFree_iff_forall_adj]
  intro z a b w hza hzb hzw hab haw hbw
  by_cases hzu : z = c.u
  · subst hzu
    by_cases hav : a = c.v
    · exact Or.inr (Or.inr (hu_pair hzb hzw hbw (hav ▸ hab.symm) (hav ▸ haw.symm)))
    · by_cases hbv : b = c.v
      · exact Or.inr (Or.inl (hu_pair hza hzw haw hav (hbv ▸ hbw.symm)))
      · exact Or.inl (hu_pair hza hzb hab hav hbv)
  · by_cases hzv : z = c.v
    · subst hzv
      by_cases hau : a = c.u
      · exact Or.inr (Or.inr (hv_pair hzb hzw hbw (hau ▸ hab.symm) (hau ▸ haw.symm)))
      · by_cases hbu : b = c.u
        · exact Or.inr (Or.inl (hv_pair hza hzw haw hau (hbu ▸ hbw.symm)))
        · exact Or.inl (hv_pair hza hzb hab hau hbu)
    · have htoG : ∀ {q}, c.smooth.Adj z q → G.Adj z q := by
        rintro q ⟨e, ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, hlink⟩⟩
        · exact absurd h1 hzu
        · exact absurd h1 hzv
        · exact ⟨e, hlink⟩
      rcases hcfG z a b w (htoG hza) (htoG hzb) (htoG hzw) hab haw hbw with h1 | h2 | h3
      · exact Or.inl (hadj_of_G hza.right_mem hzb.right_mem h1)
      · exact Or.inr (Or.inl (hadj_of_G hza.right_mem hzw.right_mem h2))
      · exact Or.inr (Or.inr (hadj_of_G hzb.right_mem hzw.right_mem h3))

private theorem DigonCfg.smooth_iso_digonReplace {G : Graph α β} (c : DigonCfg G) :
    Nonempty (G.Iso (digonReplace c.smooth c.smooth_isLink_new)) := by
  classical
  let H := digonReplace c.smooth c.smooth_isLink_new
  have hE' : E(c.smooth) = E(G) \ {c.e₁, c.e₂, c.e_yv} := c.smooth_edgeSet
  have hV_inl : ∀ {w : α}, w ∈ V(c.smooth) → Sum.inl w ∈ V(H) := fun {w} hw ↦ by
    rw [vertexSet_digonReplace]; exact Or.inl ⟨w, hw, rfl⟩
  have hV_inr : ∀ d : DigonVert, Sum.inr d ∈ V(H) := fun d ↦ by
    rw [vertexSet_digonReplace]; exact Or.inr ⟨d, trivial, rfl⟩
  have hE_inl : ∀ {e : β}, e ∈ E(c.smooth) → e ≠ c.e_ux → Sum.inl e ∈ E(H) := fun {e} he hne ↦ by
    rw [edgeSet_digonReplace]; exact Or.inl ⟨e, ⟨he, hne⟩, rfl⟩
  have hE_inr : ∀ de : DigonEdge, Sum.inr de ∈ E(H) := fun de ↦ by
    rw [edgeSet_digonReplace]; exact Or.inr ⟨de, trivial, rfl⟩
  let vTo : V(G) → V(H) := fun z ↦
    if hz1 : z.1 = c.x then ⟨Sum.inr .head, hV_inr .head⟩
    else if hz2 : z.1 = c.y then ⟨Sum.inr .tail, hV_inr .tail⟩
    else ⟨Sum.inl z.1, hV_inl ⟨z.2, by simp [hz1, hz2]⟩⟩
  let vInv : V(H) → V(G) := fun ⟨w, hw⟩ ↦
    match w with
    | Sum.inl a =>
        ⟨a, by
          rw [vertexSet_digonReplace] at hw
          rcases hw with ⟨b, hb, hba⟩ | ⟨_, _, h⟩
          · cases hba; exact hb.1
          · cases h⟩
    | Sum.inr .head => ⟨c.x, c.he₁.left_mem⟩
    | Sum.inr .tail => ⟨c.y, c.he₁.right_mem⟩
  let vEquiv : V(G) ≃ V(H) :=
    { toFun := vTo
      invFun := vInv
      left_inv := fun z ↦ by
        by_cases h1 : z.1 = c.x
        · have hv : vTo z = ⟨Sum.inr .head, hV_inr .head⟩ := Subtype.ext (by simp [vTo, h1])
          rw [hv]; exact Subtype.ext h1.symm
        · by_cases h2 : z.1 = c.y
          · have hv : vTo z = ⟨Sum.inr .tail, hV_inr .tail⟩ :=
              Subtype.ext (by simp [vTo, h2, c.hxy.symm])
            rw [hv]; exact Subtype.ext h2.symm
          · have hv : vTo z = ⟨Sum.inl z.1, hV_inl ⟨z.2, by simp [h1, h2]⟩⟩ :=
              Subtype.ext (by simp [vTo, h1, h2])
            rw [hv]
      right_inv := fun w ↦ by
        apply Subtype.ext
        rcases w with ⟨a | d, hw⟩
        · have ha : a ∈ V(c.smooth) := by
            rw [vertexSet_digonReplace] at hw
            rcases hw with ⟨b, hb, hba⟩ | ⟨_, _, h⟩
            · cases hba; exact hb
            · cases h
          have hax : a ≠ c.x := fun h ↦ ha.2 (Or.inl h)
          have hay : a ≠ c.y := fun h ↦ ha.2 (Or.inr h)
          simp [vTo, vInv, hax, hay]
        · cases d
          · simp [vTo, vInv]
          · simp [vTo, vInv, c.hxy.symm] }
  let eTo : E(G) → E(H) := fun e ↦
    if hux_e : e.1 = c.e_ux then ⟨Sum.inr .ux, hE_inr .ux⟩
    else if h1_e : e.1 = c.e₁ then ⟨Sum.inr .e1, hE_inr .e1⟩
    else if h2_e : e.1 = c.e₂ then ⟨Sum.inr .e2, hE_inr .e2⟩
    else if hyv_e : e.1 = c.e_yv then ⟨Sum.inr .yv, hE_inr .yv⟩
    else ⟨Sum.inl e.1, hE_inl (by rw [hE']; exact ⟨e.2, by simp [h1_e, h2_e, hyv_e]⟩) hux_e⟩
  let eInv : E(H) → E(G) := fun ⟨f, hf⟩ ↦
    match f with
    | Sum.inl e =>
        ⟨e, by
          rw [edgeSet_digonReplace, hE'] at hf
          rcases hf with ⟨e', ⟨⟨he', _⟩, _⟩, hee'⟩ | ⟨_, _, h⟩
          · cases hee'; exact he'
          · cases h⟩
    | Sum.inr .ux => ⟨c.e_ux, c.he_ux.edge_mem⟩
    | Sum.inr .e1 => ⟨c.e₁, c.he₁.edge_mem⟩
    | Sum.inr .e2 => ⟨c.e₂, c.he₂.edge_mem⟩
    | Sum.inr .yv => ⟨c.e_yv, c.he_yv.edge_mem⟩
  let eEquiv : E(G) ≃ E(H) :=
    { toFun := eTo
      invFun := eInv
      left_inv := fun e ↦ by
        by_cases h0 : e.1 = c.e_ux
        · have he : eTo e = ⟨Sum.inr .ux, hE_inr .ux⟩ := Subtype.ext (by simp [eTo, h0])
          rw [he]; exact Subtype.ext h0.symm
        · by_cases h1 : e.1 = c.e₁
          · have he : eTo e = ⟨Sum.inr .e1, hE_inr .e1⟩ :=
              Subtype.ext (by simp [eTo, h1, c.h1ux])
            rw [he]; exact Subtype.ext h1.symm
          · by_cases h2 : e.1 = c.e₂
            · have he : eTo e = ⟨Sum.inr .e2, hE_inr .e2⟩ :=
                Subtype.ext (by simp [eTo, h2, c.h2ux, c.h12.symm])
              rw [he]; exact Subtype.ext h2.symm
            · by_cases h3 : e.1 = c.e_yv
              · have he : eTo e = ⟨Sum.inr .yv, hE_inr .yv⟩ :=
                  Subtype.ext (by simp [eTo, h3, c.huxyv.symm, c.h1yv.symm, c.h2yv.symm])
                rw [he]; exact Subtype.ext h3.symm
              · have he : eTo e = ⟨Sum.inl e.1,
                    hE_inl (by rw [hE']; exact ⟨e.2, by simp [h1, h2, h3]⟩) h0⟩ :=
                  Subtype.ext (by simp [eTo, h0, h1, h2, h3])
                rw [he]
      right_inv := fun f ↦ by
        apply Subtype.ext
        rcases f with ⟨e | de, hf⟩
        · have he : e ∈ E(c.smooth) \ {c.e_ux} := by
            rw [edgeSet_digonReplace] at hf
            rcases hf with ⟨e', he', hee'⟩ | ⟨_, _, h⟩
            · cases hee'; exact he'
            · cases h
          rw [hE'] at he
          have h0 : e ≠ c.e_ux := he.2
          have h1 : e ≠ c.e₁ := fun h ↦ he.1.2 (Or.inl h)
          have h2 : e ≠ c.e₂ := fun h ↦ he.1.2 (Or.inr (Or.inl h))
          have h3 : e ≠ c.e_yv := fun h ↦ he.1.2 (Or.inr (Or.inr h))
          simp [eTo, eInv, h0, h1, h2, h3]
        · cases de
          · simp [eTo, eInv]
          · simp [eTo, eInv, c.h1ux]
          · simp [eTo, eInv, c.h2ux, c.h12.symm]
          · simp [eTo, eInv, c.huxyv.symm, c.h1yv.symm, c.h2yv.symm] }
  have hv_head : ∀ z : V(G), (vEquiv z).1 = Sum.inr .head ↔ z.1 = c.x := fun z ↦ by
    dsimp only [vEquiv, vTo, Equiv.coe_fn_mk]
    split_ifs <;> simp_all
  have hv_tail : ∀ z : V(G), (vEquiv z).1 = Sum.inr .tail ↔ z.1 = c.y := fun z ↦ by
    dsimp only [vEquiv, vTo, Equiv.coe_fn_mk]
    split_ifs <;> simp_all [c.hxy]
  have hv_inl_u : ∀ z : V(G), (vEquiv z).1 = Sum.inl c.u ↔ z.1 = c.u := fun z ↦ by
    dsimp only [vEquiv, vTo, Equiv.coe_fn_mk]
    split_ifs <;> simp_all [c.hux.symm, c.huy.symm]
  have hv_inl_v : ∀ z : V(G), (vEquiv z).1 = Sum.inl c.v ↔ z.1 = c.v := fun z ↦ by
    dsimp only [vEquiv, vTo, Equiv.coe_fn_mk]
    split_ifs <;> simp_all [c.hvx.symm, c.hvy.symm]
  refine ⟨⟨vEquiv, eEquiv, fun e a b ↦ ?_⟩⟩
  by_cases h0 : e.1 = c.e_ux
  · have he_val : (eEquiv e).1 = Sum.inr .ux := by
      dsimp only [eEquiv, eTo, Equiv.coe_fn_mk]; split_ifs; rfl
    rw [he_val, digonReplace_isLink_inr, h0, c.he_ux.isLink_iff_sym2_eq, Sym2.eq_iff]
    simp only [hv_inl_u, hv_head]
    tauto
  · by_cases h1 : e.1 = c.e₁
    · have he_val : (eEquiv e).1 = Sum.inr .e1 := by
        dsimp only [eEquiv, eTo, Equiv.coe_fn_mk]; split_ifs; rfl
      rw [he_val, digonReplace_isLink_inr, h1, c.he₁.isLink_iff_sym2_eq, Sym2.eq_iff]
      simp only [hv_head, hv_tail]
      tauto
    · by_cases h2 : e.1 = c.e₂
      · have he_val : (eEquiv e).1 = Sum.inr .e2 := by
          dsimp only [eEquiv, eTo, Equiv.coe_fn_mk]; split_ifs; rfl
        rw [he_val, digonReplace_isLink_inr, h2, c.he₂.isLink_iff_sym2_eq, Sym2.eq_iff]
        simp only [hv_head, hv_tail]
        tauto
      · by_cases h3 : e.1 = c.e_yv
        · have he_val : (eEquiv e).1 = Sum.inr .yv := by
            dsimp only [eEquiv, eTo, Equiv.coe_fn_mk]; split_ifs; rfl
          rw [he_val, digonReplace_isLink_inr, h3, c.he_yv.isLink_iff_sym2_eq, Sym2.eq_iff]
          simp only [hv_tail, hv_inl_v]
          tauto
        · have he_val : (eEquiv e).1 = Sum.inl e.1 := by
            dsimp only [eEquiv, eTo, Equiv.coe_fn_mk]; split_ifs; rfl
          rw [he_val]
          have hnot_inc : ∀ w, G.IsLink e.1 w c.x ∨ G.IsLink e.1 w c.y → False := by
            rintro w (hw | hw)
            · have : e.1 ∈ G.incidenceSet c.x := hw.inc_right
              rw [c.hincx] at this
              rcases this with h | h | h <;> contradiction
            · have : e.1 ∈ G.incidenceSet c.y := hw.inc_right
              rw [c.hincy] at this
              rcases this with h | h | h <;> contradiction
          by_cases hax : a.1 = c.x
          · rw [(hv_head a).mpr hax]
            refine iff_of_false
              (digonReplace_not_isLink_inl_inr_left c.smooth c.smooth_isLink_new e.1 .head _) ?_
            intro hab; exact hnot_inc b.1 (Or.inl (hax ▸ hab.symm))
          · by_cases hay : a.1 = c.y
            · rw [(hv_tail a).mpr hay]
              refine iff_of_false
                (digonReplace_not_isLink_inl_inr_left c.smooth c.smooth_isLink_new e.1 .tail _) ?_
              intro hab; exact hnot_inc b.1 (Or.inr (hay ▸ hab.symm))
            · by_cases hbx : b.1 = c.x
              · rw [(hv_head b).mpr hbx]
                refine iff_of_false
                  (digonReplace_not_isLink_inl_inr_right c.smooth c.smooth_isLink_new e.1 _ .head)
                  ?_
                intro hab; exact hnot_inc a.1 (Or.inl (hbx ▸ hab))
              · by_cases hby : b.1 = c.y
                · rw [(hv_tail b).mpr hby]
                  refine iff_of_false
                    (digonReplace_not_isLink_inl_inr_right c.smooth c.smooth_isLink_new e.1 _ .tail)
                    ?_
                  intro hab; exact hnot_inc a.1 (Or.inr (hby ▸ hab))
                · have ha_val : (vEquiv a).1 = Sum.inl a.1 := by
                    dsimp only [vEquiv, vTo, Equiv.coe_fn_mk]; split_ifs; rfl
                  have hb_val : (vEquiv b).1 = Sum.inl b.1 := by
                    dsimp only [vEquiv, vTo, Equiv.coe_fn_mk]; split_ifs; rfl
                  rw [ha_val, hb_val, digonReplace_isLink_inl_inl_inl]
                  constructor
                  · rintro ⟨_, ⟨h, _⟩ | ⟨_, _, _, _, hab⟩⟩
                    · exact absurd h h0
                    · exact hab
                  · intro hab
                    exact ⟨h0, Or.inr ⟨h0, h3, h1, h2, hab⟩⟩

end Helpers

/-- **Digon-smoothing reduction (Hakobyan--Mkrtchyan)**: every finite connected loopless
bridgeless claw-free cubic multigraph `G` is either simple, isomorphic to `K₂³`, or obtained by
replacing an edge `e₀` of a strictly smaller finite connected loopless bridgeless claw-free cubic
multigraph `G'` (on the same ambient types `α, β`) by a digon. -/
theorem digon_smoothing_reduction {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hconn : G.Connected) (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G) :
    G.Simple ∨ Nonempty (G.Iso k2ThreeGraph) ∨
      ∃ (G' : Graph α β) (e₀ : β) (u v : α) (huv : G'.IsLink e₀ u v),
        Finite V(G') ∧ Finite E(G') ∧ G'.Loopless ∧ G'.Connected ∧
          IsCubic G' ∧ IsBridgeless G' ∧ IsClawFree G' ∧
          V(G').ncard < V(G).ncard ∧ Nonempty (G.Iso (digonReplace G' huv)) := by
  classical
  by_cases hsimp : G.Simple
  · exact Or.inl hsimp
  obtain ⟨e₁, e₂, x, y, he₁, he₂, h12⟩ := exists_parallel_of_not_simple hsimp
  have hxy : x ≠ y := he₁.ne
  have hxV : x ∈ V(G) := he₁.left_mem
  have hyV : y ∈ V(G) := he₁.right_mem
  obtain ⟨e_ux, he_ux_inc, hux1, hux2, hincx⟩ :=
    exists_unique_third_of_ncard_eq_three (G.finite_incidenceSet x)
      (ncard_incidenceSet_eq_three hcubic hxV) he₁.inc_left he₂.inc_left h12
  obtain ⟨u, he_ux⟩ := he_ux_inc
  have hux : u ≠ x := he_ux.ne.symm
  by_cases huy : u = y
  · subst u
    have hincy : G.incidenceSet y = {e₁, e₂, e_ux} := by
      have hsub : ({e₁, e₂, e_ux} : Set β) ⊆ G.incidenceSet y := by
        intro e he
        rcases he with rfl | rfl | rfl
        · exact he₁.inc_right
        · exact he₂.inc_right
        · exact he_ux.inc_right
      have hcard_le : (G.incidenceSet y).ncard ≤ ({e₁, e₂, e_ux} : Set β).ncard := by
        rw [ncard_incidenceSet_eq_three hcubic hyV]
        have h1 : e₁ ∉ ({e₂, e_ux} : Set β) := by simp [h12, hux1.symm]
        rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _), Set.ncard_pair hux2.symm]
      exact (Set.eq_of_subset_of_ncard_le hsub hcard_le (G.finite_incidenceSet y)).symm
    exact Or.inr (Or.inl (iso_k2Three_of_triple_edge hconn he₁ he₂ he_ux h12 hux1.symm hux2.symm
      hincx hincy))
  obtain ⟨e_yv, he_yv_inc, hyv1, hyv2, hincy⟩ :=
    exists_unique_third_of_ncard_eq_three (G.finite_incidenceSet y)
      (ncard_incidenceSet_eq_three hcubic hyV) he₁.inc_right he₂.inc_right h12
  obtain ⟨v, he_yv⟩ := he_yv_inc
  have hvy : v ≠ y := he_yv.ne.symm
  have hvx : v ≠ x := by
    intro hvx_eq
    have hmem : e_yv ∈ G.incidenceSet x := hvx_eq ▸ he_yv.inc_right
    rw [hincx] at hmem
    rcases hmem with h | h | h
    · exact hyv1 h
    · exact hyv2 h
    · have hlink : G.IsLink e_ux x y := (h ▸ hvx_eq ▸ he_yv).symm
      exact huy (he_ux.right_unique hlink)
  have huxyv : e_ux ≠ e_yv := by
    rintro rfl
    rcases he_ux.left_eq_or_eq he_yv with h | h
    · exact hxy h
    · exact hvx h.symm
  have huv : u ≠ v := by
    intro huv_eq
    have huV : u ∈ V(G) := he_ux.right_mem
    have he_yu : G.IsLink e_yv y u := huv_eq ▸ he_yv
    obtain ⟨e_w, he_w_inc, hw_ux, hw_yv, hincu⟩ :=
      exists_unique_third_of_ncard_eq_three (G.finite_incidenceSet u)
        (ncard_incidenceSet_eq_three hcubic huV) he_ux.inc_right he_yu.inc_right huxyv
    obtain ⟨w, he_w⟩ := he_w_inc
    have hwu : w ≠ u := he_w.ne.symm
    have hwx : w ≠ x := by
      intro hwx_eq
      have hmem : e_w ∈ G.incidenceSet x := hwx_eq ▸ he_w.inc_right
      rw [hincx] at hmem
      rcases hmem with rfl | rfl | rfl
      · rcases he_w.left_eq_or_eq he₁ with h | h <;> contradiction
      · rcases he_w.left_eq_or_eq he₂ with h | h <;> contradiction
      · exact hw_ux rfl
    have hwy : w ≠ y := by
      intro hwy_eq
      have hmem : e_w ∈ G.incidenceSet y := hwy_eq ▸ he_w.inc_right
      rw [hincy] at hmem
      rcases hmem with rfl | rfl | rfl
      · rcases he_w.left_eq_or_eq he₁ with h | h <;> contradiction
      · rcases he_w.left_eq_or_eq he₂ with h | h <;> contradiction
      · exact hw_yv rfl
    have hcut : G.edgeCut {x, y, u} = {e_w} := by
      ext e
      simp only [Graph.mem_edgeCut_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rcases ha with ha | ha | ha
        · have hmem : e ∈ G.incidenceSet x := ha ▸ hab.inc_left
          rw [hincx] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd (Or.inr (Or.inl (he₁.right_unique (ha ▸ hab)).symm)) hb
          · exact absurd (Or.inr (Or.inl (he₂.right_unique (ha ▸ hab)).symm)) hb
          · exact absurd (Or.inr (Or.inr (he_ux.right_unique (ha ▸ hab)).symm)) hb
        · have hmem : e ∈ G.incidenceSet y := ha ▸ hab.inc_left
          rw [hincy] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd (Or.inl (he₁.symm.right_unique (ha ▸ hab)).symm) hb
          · exact absurd (Or.inl (he₂.symm.right_unique (ha ▸ hab)).symm) hb
          · exact absurd (Or.inr (Or.inr (he_yu.right_unique (ha ▸ hab)).symm)) hb
        · have hmem : e ∈ G.incidenceSet u := ha ▸ hab.inc_left
          rw [hincu] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd (Or.inl (he_ux.symm.right_unique (ha ▸ hab)).symm) hb
          · exact absurd (Or.inr (Or.inl (he_yu.symm.right_unique (ha ▸ hab)).symm)) hb
          · rfl
      · rintro rfl
        exact ⟨u, w, he_w, Or.inr (Or.inr rfl), by simp [hwx, hwy, hwu]⟩
    exact (isBridgeless_def G).mp hbr e_w (Graph.isEdgeCut_iff.mpr ⟨{x, y, u}, hcut⟩)
  let c : DigonCfg G :=
    { x, y, u, v, e₁, e₂, e_ux, e_yv, he₁, he₂, he_ux, he_yv,
      hxy, hux, huy, hvx, hvy, huv, h12,
      h1ux := hux1.symm, h1yv := hyv1.symm, h2ux := hux2.symm, h2yv := hyv2.symm,
      huxyv, hincx, hincy }
  have hfinV' : Finite V(c.smooth) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset Set.sdiff_subset)
  have hfinE' : Finite E(c.smooth) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset (c.smooth_edgeSet ▸ Set.sdiff_subset))
  have hlift : ∀ (S : Set α), (u ∈ S ↔ v ∈ S) →
      let T : Set α := if u ∈ S then (S ∩ V(c.smooth)) ∪ {x, y} else S ∩ V(c.smooth)
      G.edgeCut T = c.smooth.edgeCut S := fun S huv_iff ↦ by
    refine c.smooth_edgeCut_eq huv_iff (fun w hw ↦ ?_) ?_ ?_
    · have hwx : w ≠ x := fun h ↦ hw.2 (Or.inl h)
      have hwy : w ≠ y := fun h ↦ hw.2 (Or.inr h)
      by_cases huS : u ∈ S <;> simp [huS, hw, hwx, hwy]
    · by_cases huS : u ∈ S <;> simp [huS, DigonCfg.smooth, c]
    · by_cases huS : u ∈ S <;> simp [huS, DigonCfg.smooth, c]
  have hG'conn : c.smooth.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨u, c.smooth_isLink_new.left_mem⟩, fun a b ha hb ↦ ?_⟩
    let S : Set α := {z | c.smooth.Reachable a z}
    have hcutS : c.smooth.edgeCut S = ∅ := Graph.edgeCut_setOf_reachable c.smooth a
    have huv_iff : u ∈ S ↔ v ∈ S := by
      have hnot : e_ux ∉ c.smooth.edgeCut S := by rw [hcutS]; exact Set.notMem_empty e_ux
      rw [c.smooth_isLink_new.mem_edgeCut_iff] at hnot
      tauto
    let T : Set α := if u ∈ S then (S ∩ V(c.smooth)) ∪ {x, y} else S ∩ V(c.smooth)
    have hcutT : G.edgeCut T = ∅ := (hlift S huv_iff).trans hcutS
    have haS : a ∈ S := (Graph.reachable_self_iff (G := c.smooth)).mpr ha
    have haT : a ∈ T := by
      by_cases huS : u ∈ S <;> simp [T, huS, haS, ha]
    have hbT : b ∈ T := (hconn.reachable ha.1 hb.1).mem_of_edgeCut_eq_empty hcutT haT
    by_cases huS : u ∈ S
    · simp only [T, huS, ↓reduceIte, Set.mem_union, Set.mem_inter_iff] at hbT
      rcases hbT with ⟨hbS, _⟩ | hxy_b
      · exact hbS
      · exact absurd hxy_b hb.2
    · simp only [T, huS, ↓reduceIte, Set.mem_inter_iff] at hbT
      exact hbT.1
  have hG'br : IsBridgeless c.smooth := by
    rw [isBridgeless_def]
    intro e hbe
    by_cases heux : e = e_ux
    · subst heux
      obtain ⟨S, -, hcutS, huS, hvS⟩ :=
        hbe.isEdgeCut_singleton.exists_of_isLink c.smooth_isLink_new (Set.mem_singleton e)
      let T : Set α := (S ∩ V(c.smooth)) ∪ {x, y}
      have hmem_of_V' : ∀ {w : α}, w ∈ V(c.smooth) → (w ∈ T ↔ w ∈ S) := fun {w} hw ↦ by
        have hwx : w ≠ x := fun h ↦ hw.2 (Or.inl h)
        have hwy : w ≠ y := fun h ↦ hw.2 (Or.inr h)
        simp [T, hw, hwx, hwy]
      have huT : u ∈ T := (hmem_of_V' c.smooth_isLink_new.left_mem).mpr huS
      have hvT : v ∉ T := mt (hmem_of_V' c.smooth_isLink_new.right_mem).mp hvS
      have hxT : x ∈ T := Or.inr (Or.inl rfl)
      have hyT : y ∈ T := Or.inr (Or.inr rfl)
      have hcutT : G.edgeCut T = {e_yv} := by
        ext f
        simp only [Set.mem_singleton_iff]
        by_cases hf1 : f = e₁
        · subst hf1; rw [he₁.mem_edgeCut_iff]
          exact iff_of_false (by tauto) hyv1.symm
        · by_cases hf2 : f = e₂
          · subst hf2; rw [he₂.mem_edgeCut_iff]
            exact iff_of_false (by tauto) hyv2.symm
          · by_cases hfux : f = e
            · subst hfux; rw [he_ux.mem_edgeCut_iff]
              exact iff_of_false (by tauto) huxyv
            · by_cases hfyv : f = e_yv
              · subst hfyv; rw [he_yv.mem_edgeCut_iff]
                exact iff_of_true (Or.inl ⟨hyT, hvT⟩) rfl
              · rw [Graph.mem_edgeCut_iff]
                refine iff_of_false ?_ hfyv
                rintro ⟨a, b, hab, haT, hbT⟩
                have hlink' : c.smooth.IsLink f a b := Or.inr ⟨hfux, hfyv, hf1, hf2, hab⟩
                have hfcut : f ∈ c.smooth.edgeCut S :=
                  Graph.mem_edgeCut_iff.mpr ⟨a, b, hlink', (hmem_of_V' hlink'.left_mem).mp haT,
                    mt (hmem_of_V' hlink'.right_mem).mpr hbT⟩
                rw [hcutS, Set.mem_singleton_iff] at hfcut
                exact hfux hfcut
      exact (isBridgeless_def G).mp hbr e_yv (Graph.isEdgeCut_iff.mpr ⟨T, hcutT⟩)
    · obtain ⟨S, hcutS⟩ := Graph.isEdgeCut_iff.mp hbe.isEdgeCut_singleton
      have huv_iff : u ∈ S ↔ v ∈ S := by
        have hnot : e_ux ∉ c.smooth.edgeCut S := by
          rw [hcutS, Set.mem_singleton_iff]
          exact fun h ↦ heux h.symm
        rw [c.smooth_isLink_new.mem_edgeCut_iff] at hnot
        tauto
      let T : Set α := if u ∈ S then (S ∩ V(c.smooth)) ∪ {x, y} else S ∩ V(c.smooth)
      have hcutT : G.edgeCut T = {e} := (hlift S huv_iff).trans hcutS
      exact (isBridgeless_def G).mp hbr e (Graph.isEdgeCut_iff.mpr ⟨T, hcutT⟩)
  have hlt : V(c.smooth).ncard < V(G).ncard := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite V(G))
    exact ⟨Set.sdiff_subset, fun hsub ↦ (hsub hxV).2 (Or.inl rfl)⟩
  exact Or.inr (Or.inr ⟨c.smooth, e_ux, u, v, c.smooth_isLink_new, hfinV', hfinE',
    c.smooth_loopless, hG'conn, c.smooth_isCubic hcubic, hG'br, c.smooth_isClawFree hcf,
    hlt, c.smooth_iso_digonReplace⟩)

end Papers.arxiv_2609_28118

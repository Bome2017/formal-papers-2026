module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Bartłomiej Bosek, Yann
   Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna
   Zych-Pawlewicz, "Online and Incremental Fractional Vertex Cover on Trees", arXiv:2608.24630,
   https://arxiv.org/abs/2608.24630, DOI: https://doi.org/10.4230/LIPIcs.ESA.2026.158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24630.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: The Online RGB Algorithm

This module formalizes Section 2 of `arXiv:2608.24630`
("Online and Incremental Fractional Vertex Cover on Trees"):

- `RGBColor`, `rgbChooseColor`, `rgbProcess`, `rgbWeightFromFlags`, `rgbCoverList`, `rgbCover`:
  Definition `def:rgb` (lines 245–263) and Algorithm 1 (`alg:rgb`, lines 265–278).
- `rgbCover_online`: prefix-only (online) dependence of `rgbCover`.
- `rgbCover_isIncrementalFracVertexCover`: Lemma (lines 282–303) — the RGB algorithm maintains
  a valid increasing fractional vertex cover after every edge arrival.
- `rgb_competitive`: Theorem (lines 307–390) — the RGB algorithm is `11/6`-competitive on forests,
  proved via the paper's discharging construction of a fractional matching of weight `(6/11) * alg`
  and weak LP duality.
- `rgb_witness_star3`: non-degenerate witness on the 4-vertex star `K_{1,3}` exercising all three
  edge colors (`red`, `green`, `blue`).
-/

public section

namespace Papers.arxiv_2608_24630

open SimpleGraph

/-! ### Definition of the RGB Algorithm (`def:rgb`, `alg:rgb`) -/

/-- The three edge colors used by the RGB algorithm (`red = 1`, `green = 2`, `blue = 3`;
Definition `def:rgb`, line 246). -/
inductive RGBColor : Type
  /-- First available color (`red = 1`). -/
  | red
  /-- Second available color (`green = 2`). -/
  | green
  /-- Third (fallback) color (`blue = 3`). -/
  | blue
  deriving DecidableEq, Repr

section RGBDefs

variable {V : Type*}

/-- Predicate asserting that vertex `v` is incident to at least one edge of color `c`
in the list of already-colored edges `colored`. -/
def hasColorIncident (colored : List (Sym2 V × RGBColor)) (v : V) (c : RGBColor) : Prop :=
  ∃ p ∈ colored, v ∈ p.1 ∧ p.2 = c

/-- Color assigned to an arriving edge `e` given previously colored edges `colored`
(Algorithm 1, line 272): `red` if no endpoint is incident to a `red` edge, else `green`
if no endpoint is incident to a `green` edge, else `blue`. -/
noncomputable def rgbChooseColor (colored : List (Sym2 V × RGBColor)) (e : Sym2 V) : RGBColor := by
  classical
  exact
    if ∀ v ∈ e, ¬ hasColorIncident colored v .red then .red
    else if ∀ v ∈ e, ¬ hasColorIncident colored v .green then .green
    else .blue

/-- Processes an online sequence of edges, coloring each edge irrevocably on arrival. -/
noncomputable def rgbProcess (edges : List (Sym2 V)) : List (Sym2 V × RGBColor) :=
  edges.foldl (fun acc e ↦ acc ++ [(e, rgbChooseColor acc e)]) []

/-- The prefix of the first `t` edges in an edge arrival order `ord`. -/
def rgbPrefixEdges {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) (t : ℕ) : List (Sym2 V) :=
  (List.ofFn ord.edge).take t

/-- The list of colored edges produced by RGB after the first `t` edges of `ord`. -/
noncomputable def rgbColored {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m) (t : ℕ) :
    List (Sym2 V × RGBColor) :=
  rgbProcess (rgbPrefixEdges ord t)

/-- Vertex weight assigned by the RGB algorithm from the booleans indicating whether `red`,
`green`, and `blue` edges are incident to the vertex (Definition `def:rgb`, lines 252–261). -/
noncomputable def rgbWeightFromFlags (hasRed hasGreen hasBlue : Bool) : ℝ :=
  match hasRed, hasGreen, hasBlue with
  | true,  true,  true  => 1
  | true,  true,  false => 5 / 6
  | true,  false, true  => 4 / 6
  | false, true,  true  => 2 / 6
  | true,  false, false => 3 / 6
  | false, true,  false => 1 / 6
  | false, false, true  => 0
  | false, false, false => 0

/-- Online fractional vertex cover produced by RGB after seeing the edge list `edges`. -/
noncomputable def rgbCoverList (edges : List (Sym2 V)) (v : V) : ℝ := by
  classical
  let col := rgbProcess edges
  exact rgbWeightFromFlags
    (decide (hasColorIncident col v .red))
    (decide (hasColorIncident col v .green))
    (decide (hasColorIncident col v .blue))

/-- The sequence of fractional vertex covers maintained by the RGB algorithm on `(G, ord)`. -/
noncomputable def rgbCover {G : SimpleGraph V} {m : ℕ} (ord : EdgeOrder G m)
    (t : Fin (m + 1)) (v : V) : ℝ :=
  rgbCoverList (rgbPrefixEdges ord t.val) v

/-- **Online property**: `rgbCover ord t` depends only on the first `t` arriving edges and has
no knowledge of edges arriving after step `t` (Section 2, line 226). -/
theorem rgbCover_online {G₁ G₂ : SimpleGraph V} {m₁ m₂ : ℕ}
    (ord₁ : EdgeOrder G₁ m₁) (ord₂ : EdgeOrder G₂ m₂)
    (t : ℕ) (ht₁ : t ≤ m₁) (ht₂ : t ≤ m₂)
    (hagree : ∀ i : ℕ, (hi : i < t) →
      ord₁.edge ⟨i, lt_of_lt_of_le hi ht₁⟩ = ord₂.edge ⟨i, lt_of_lt_of_le hi ht₂⟩) :
    rgbCover ord₁ ⟨t, Nat.lt_succ_of_le ht₁⟩ = rgbCover ord₂ ⟨t, Nat.lt_succ_of_le ht₂⟩ := by
  have hpref : rgbPrefixEdges ord₁ t = rgbPrefixEdges ord₂ t := by
    apply List.ext_getElem
    · simp [rgbPrefixEdges, ht₁, ht₂]
    · intro i h1 h2
      have hit : i < t := by
        simp only [rgbPrefixEdges, List.length_take, List.length_ofFn] at h1
        omega
      simp only [rgbPrefixEdges, List.getElem_take, List.getElem_ofFn]
      exact hagree i hit
  funext v
  simp [rgbCover, hpref]

/-! ### Helper Properties of `rgbProcess` and `rgbWeightFromFlags` -/

private lemma rgbProcess_nil : rgbProcess ([] : List (Sym2 V)) = [] := rfl

private lemma rgbProcess_concat (es : List (Sym2 V)) (e : Sym2 V) :
    rgbProcess (es ++ [e]) = rgbProcess es ++ [(e, rgbChooseColor (rgbProcess es) e)] := by
  simp [rgbProcess]

private lemma rgbProcess_map_fst (es : List (Sym2 V)) :
    (rgbProcess es).map Prod.fst = es := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    rw [rgbProcess_concat, List.map_append, ih]
    simp

private lemma rgbProcess_append_prefix (es₁ es₂ : List (Sym2 V)) :
    ∃ tail, rgbProcess (es₁ ++ es₂) = rgbProcess es₁ ++ tail := by
  induction es₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton es₂ e ih =>
    obtain ⟨tail, htail⟩ := ih
    refine ⟨tail ++ [(e, rgbChooseColor (rgbProcess (es₁ ++ es₂)) e)], ?_⟩
    rw [← List.append_assoc, rgbProcess_concat, htail, List.append_assoc]

private lemma hasColorIncident_mono {l₁ l₂ : List (Sym2 V × RGBColor)}
    (hsub : ∀ p ∈ l₁, p ∈ l₂) {v : V} {c : RGBColor}
    (h : hasColorIncident l₁ v c) : hasColorIncident l₂ v c := by
  obtain ⟨p, hp, hvp, hpc⟩ := h
  exact ⟨p, hsub p hp, hvp, hpc⟩

private lemma rgbWeightFromFlags_bounds (r g b : Bool) :
    0 ≤ rgbWeightFromFlags r g b ∧ rgbWeightFromFlags r g b ≤ 1 := by
  cases r <;> cases g <;> cases b <;> constructor <;> norm_num [rgbWeightFromFlags]

private lemma rgbWeightFromFlags_mono {r₁ r₂ g₁ g₂ b₁ b₂ : Bool}
    (hr : r₁ ≤ r₂) (hg : g₁ ≤ g₂) (hb : b₁ ≤ b₂) :
    rgbWeightFromFlags r₁ g₁ b₁ ≤ rgbWeightFromFlags r₂ g₂ b₂ := by
  cases r₁ <;> cases r₂ <;> cases g₁ <;> cases g₂ <;> cases b₁ <;> cases b₂ <;>
    first
    | exact absurd hr (by decide)
    | exact absurd hg (by decide)
    | exact absurd hb (by decide)
    | norm_num [rgbWeightFromFlags]

private lemma rgbChooseColor_eq_red_iff (colored : List (Sym2 V × RGBColor)) (e : Sym2 V) :
    rgbChooseColor colored e = .red ↔ ∀ v ∈ e, ¬ hasColorIncident colored v .red := by
  classical
  unfold rgbChooseColor
  split_ifs with h1 h2
  · simp only [true_iff]; exact h1
  · simp [h1]
  · simp [h1]

private lemma rgbChooseColor_eq_green_iff (colored : List (Sym2 V × RGBColor)) (e : Sym2 V) :
    rgbChooseColor colored e = .green ↔
      (∃ v ∈ e, hasColorIncident colored v .red) ∧
      ∀ v ∈ e, ¬ hasColorIncident colored v .green := by
  classical
  unfold rgbChooseColor
  split_ifs with h1 h2
  · simp only [false_iff, not_and]
    intro ⟨v, hv, hvr⟩
    exact absurd hvr (h1 v hv)
  · simp only [true_iff]
    refine ⟨?_, h2⟩
    push Not at h1
    exact h1
  · simp only [false_iff, not_and]
    intro _
    exact h2

private lemma rgbChooseColor_eq_blue_iff (colored : List (Sym2 V × RGBColor)) (e : Sym2 V) :
    rgbChooseColor colored e = .blue ↔
      (∃ v ∈ e, hasColorIncident colored v .red) ∧
      (∃ w ∈ e, hasColorIncident colored w .green) := by
  classical
  unfold rgbChooseColor
  split_ifs with h1 h2
  · simp only [false_iff, not_and]
    intro ⟨v, hv, hvr⟩
    exact absurd hvr (h1 v hv)
  · simp only [false_iff, not_and]
    intro _ ⟨w, hw, hwg⟩
    exact absurd hwg (h2 w hw)
  · simp only [true_iff]
    push Not at h1 h2
    exact ⟨h1, h2⟩

private lemma rgbProcess_trigger_invariants (es : List (Sym2 V)) :
    (∀ p ∈ rgbProcess es, p.2 = .green →
      ∃ v ∈ p.1, hasColorIncident (rgbProcess es) v .red) ∧
    (∀ p ∈ rgbProcess es, p.2 = .blue →
      (∃ v ∈ p.1, hasColorIncident (rgbProcess es) v .red) ∧
      (∃ w ∈ p.1, hasColorIncident (rgbProcess es) w .green)) := by
  induction es using List.reverseRecOn with
  | nil => simp [rgbProcess_nil]
  | append_singleton es e ih =>
    rw [rgbProcess_concat]
    have hsub : ∀ q ∈ rgbProcess es,
        q ∈ rgbProcess es ++ [(e, rgbChooseColor (rgbProcess es) e)] :=
      fun q hq ↦ List.mem_append_left _ hq
    refine ⟨?_, ?_⟩
    · intro p hp hpg
      rcases List.mem_append.mp hp with hmem | hmem
      · obtain ⟨v, hvp, hvred⟩ := ih.1 p hmem hpg
        exact ⟨v, hvp, hasColorIncident_mono hsub hvred⟩
      · simp only [List.mem_singleton] at hmem
        subst hmem
        obtain ⟨⟨v, hve, hvred⟩, _⟩ := (rgbChooseColor_eq_green_iff _ _).mp hpg
        exact ⟨v, hve, hasColorIncident_mono hsub hvred⟩
    · intro p hp hpb
      rcases List.mem_append.mp hp with hmem | hmem
      · obtain ⟨⟨v, hvp, hvred⟩, ⟨w, hwp, hwgreen⟩⟩ := ih.2 p hmem hpb
        exact ⟨⟨v, hvp, hasColorIncident_mono hsub hvred⟩,
          ⟨w, hwp, hasColorIncident_mono hsub hwgreen⟩⟩
      · simp only [List.mem_singleton] at hmem
        subst hmem
        obtain ⟨⟨v, hve, hvred⟩, ⟨w, hwe, hwgreen⟩⟩ := (rgbChooseColor_eq_blue_iff _ _).mp hpb
        exact ⟨⟨v, hve, hasColorIncident_mono hsub hvred⟩,
          ⟨w, hwe, hasColorIncident_mono hsub hwgreen⟩⟩

private lemma rgbProcess_unique_red_green (es : List (Sym2 V)) (hnodup : es.Nodup) :
    (∀ e₁ e₂, (e₁, .red) ∈ rgbProcess es → (e₂, .red) ∈ rgbProcess es →
      ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) ∧
    (∀ e₁ e₂, (e₁, .green) ∈ rgbProcess es → (e₂, .green) ∈ rgbProcess es →
      ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) := by
  induction es using List.reverseRecOn with
  | nil => simp [rgbProcess_nil]
  | append_singleton es e ih =>
    have hnd : es.Nodup := (List.nodup_append.mp hnodup).1
    obtain ⟨ihR, ihG⟩ := ih hnd
    rw [rgbProcess_concat]
    refine ⟨?_, ?_⟩
    · intro e₁ e₂ h1 h2 v hv1 hv2
      rcases List.mem_append.mp h1 with h1' | h1' <;>
        rcases List.mem_append.mp h2 with h2' | h2'
      · exact ihR e₁ e₂ h1' h2' v hv1 hv2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2'
        rcases h2' with ⟨rfl, hc⟩
        have hno := (rgbChooseColor_eq_red_iff _ _).mp hc.symm
        exact absurd ⟨(e₁, .red), h1', hv1, rfl⟩ (hno v hv2)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1'
        rcases h1' with ⟨rfl, hc⟩
        have hno := (rgbChooseColor_eq_red_iff _ _).mp hc.symm
        exact absurd ⟨(e₂, .red), h2', hv2, rfl⟩ (hno v hv1)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1' h2'
        exact h1'.1.trans h2'.1.symm
    · intro e₁ e₂ h1 h2 v hv1 hv2
      rcases List.mem_append.mp h1 with h1' | h1' <;>
        rcases List.mem_append.mp h2 with h2' | h2'
      · exact ihG e₁ e₂ h1' h2' v hv1 hv2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2'
        rcases h2' with ⟨rfl, hc⟩
        have hno := ((rgbChooseColor_eq_green_iff _ _).mp hc.symm).2
        exact absurd ⟨(e₁, .green), h1', hv1, rfl⟩ (hno v hv2)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1'
        rcases h1' with ⟨rfl, hc⟩
        have hno := ((rgbChooseColor_eq_green_iff _ _).mp hc.symm).2
        exact absurd ⟨(e₂, .green), h2', hv2, rfl⟩ (hno v hv1)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1' h2'
        exact h1'.1.trans h2'.1.symm

private lemma rgbProcess_color_unique (es : List (Sym2 V)) (hnodup : es.Nodup)
    {e : Sym2 V} {c₁ c₂ : RGBColor}
    (h1 : (e, c₁) ∈ rgbProcess es) (h2 : (e, c₂) ∈ rgbProcess es) : c₁ = c₂ := by
  induction es using List.reverseRecOn with
  | nil => simp [rgbProcess_nil] at h1
  | append_singleton es e' ih =>
    have hnd := List.nodup_append.mp hnodup
    have hnotin : e' ∉ es := fun hmem ↦ hnd.2.2 e' hmem e' (List.mem_singleton_self _) rfl
    rw [rgbProcess_concat] at h1 h2
    rcases List.mem_append.mp h1 with h1' | h1' <;>
      rcases List.mem_append.mp h2 with h2' | h2'
    · exact ih hnd.1 h1' h2'
    · simp only [List.mem_singleton, Prod.mk.injEq] at h2'
      exfalso
      have he_mem : e ∈ (rgbProcess es).map Prod.fst := List.mem_map.mpr ⟨(e, c₁), h1', rfl⟩
      rw [rgbProcess_map_fst, h2'.1] at he_mem
      exact hnotin he_mem
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1'
      exfalso
      have he_mem : e ∈ (rgbProcess es).map Prod.fst := List.mem_map.mpr ⟨(e, c₂), h2', rfl⟩
      rw [rgbProcess_map_fst, h1'.1] at he_mem
      exact hnotin he_mem
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1' h2'
      exact h1'.2.trans h2'.2.symm

private lemma rgbPrefixEdges_nodup {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (t : ℕ) : (rgbPrefixEdges ord t).Nodup := by
  unfold rgbPrefixEdges
  refine List.Nodup.sublist (List.take_sublist t _) ?_
  rw [List.nodup_ofFn]
  exact ord.injective

private lemma mem_rgbPrefixEdges_iff {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) (t : ℕ) {e : Sym2 V} :
    e ∈ rgbPrefixEdges ord t ↔ e ∈ (ord.prefixGraph t).edgeSet := by
  rw [ord.mem_edgeSet_prefixGraph_iff]
  unfold rgbPrefixEdges
  constructor
  · intro hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, List.length_ofFn] at hi
    have hit : i < t := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have him : i < m := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    simp only [List.getElem_take, List.getElem_ofFn] at hget
    exact ⟨⟨i, him⟩, hit, hget⟩
  · rintro ⟨i, hi, rfl⟩
    have hlen : i.val < ((List.ofFn ord.edge).take t).length := by
      simp [lt_min hi i.isLt]
    have hget : ((List.ofFn ord.edge).take t)[i.val]'hlen = ord.edge i := by
      simp
    rw [← hget]
    exact List.getElem_mem hlen

/-! ### Correctness of RGB (Section 2, Lemma @ lines 282–303) -/

private lemma rgbCoverList_covers_pair (es : List (Sym2 V)) {u v : V}
    (hmem : s(u, v) ∈ es) : 1 ≤ rgbCoverList es u + rgbCoverList es v := by
  classical
  have hcol_mem : ∃ c, (s(u, v), c) ∈ rgbProcess es := by
    have h1 : s(u, v) ∈ (rgbProcess es).map Prod.fst := by
      rwa [rgbProcess_map_fst]
    obtain ⟨⟨e', c⟩, hmem', heq⟩ := List.mem_map.mp h1
    simp only at heq
    exact ⟨c, heq ▸ hmem'⟩
  obtain ⟨c, hc⟩ := hcol_mem
  have hinv := rgbProcess_trigger_invariants es
  have hu_c : hasColorIncident (rgbProcess es) u c := ⟨(s(u, v), c), hc, Sym2.mem_mk_left u v, rfl⟩
  have hv_c : hasColorIncident (rgbProcess es) v c := ⟨(s(u, v), c), hc, Sym2.mem_mk_right u v, rfl⟩
  unfold rgbCoverList
  dsimp only
  cases c with
  | red =>
    have hru : decide (hasColorIncident (rgbProcess es) u .red) = true := decide_eq_true hu_c
    have hrv : decide (hasColorIncident (rgbProcess es) v .red) = true := decide_eq_true hv_c
    rw [hru, hrv]
    cases decide (hasColorIncident (rgbProcess es) u .green) <;>
      cases decide (hasColorIncident (rgbProcess es) u .blue) <;>
      cases decide (hasColorIncident (rgbProcess es) v .green) <;>
      cases decide (hasColorIncident (rgbProcess es) v .blue) <;>
      norm_num [rgbWeightFromFlags]
  | green =>
    have hgu : decide (hasColorIncident (rgbProcess es) u .green) = true := decide_eq_true hu_c
    have hgv : decide (hasColorIncident (rgbProcess es) v .green) = true := decide_eq_true hv_c
    obtain ⟨w, hwu, hwred⟩ := hinv.1 (s(u, v), .green) hc rfl
    rcases Sym2.mem_iff.mp hwu with hwu' | hwu'
    · rw [hwu'] at hwred
      have hru : decide (hasColorIncident (rgbProcess es) u .red) = true := decide_eq_true hwred
      rw [hru, hgu, hgv]
      cases decide (hasColorIncident (rgbProcess es) u .blue) <;>
        cases decide (hasColorIncident (rgbProcess es) v .red) <;>
        cases decide (hasColorIncident (rgbProcess es) v .blue) <;>
        norm_num [rgbWeightFromFlags]
    · rw [hwu'] at hwred
      have hrv : decide (hasColorIncident (rgbProcess es) v .red) = true := decide_eq_true hwred
      rw [hgu, hrv, hgv]
      cases decide (hasColorIncident (rgbProcess es) u .red) <;>
        cases decide (hasColorIncident (rgbProcess es) u .blue) <;>
        cases decide (hasColorIncident (rgbProcess es) v .blue) <;>
        norm_num [rgbWeightFromFlags]
  | blue =>
    have hbu : decide (hasColorIncident (rgbProcess es) u .blue) = true := decide_eq_true hu_c
    have hbv : decide (hasColorIncident (rgbProcess es) v .blue) = true := decide_eq_true hv_c
    obtain ⟨⟨w₁, hw₁, hw₁r⟩, ⟨w₂, hw₂, hw₂g⟩⟩ := hinv.2 (s(u, v), .blue) hc rfl
    rcases Sym2.mem_iff.mp hw₁ with hw₁' | hw₁' <;> rcases Sym2.mem_iff.mp hw₂ with hw₂' | hw₂'
    · rw [hw₁'] at hw₁r; rw [hw₂'] at hw₂g
      have hru : decide (hasColorIncident (rgbProcess es) u .red) = true := decide_eq_true hw₁r
      have hgu : decide (hasColorIncident (rgbProcess es) u .green) = true := decide_eq_true hw₂g
      rw [hru, hgu, hbu, hbv]
      cases decide (hasColorIncident (rgbProcess es) v .red) <;>
        cases decide (hasColorIncident (rgbProcess es) v .green) <;>
        norm_num [rgbWeightFromFlags]
    · rw [hw₁'] at hw₁r; rw [hw₂'] at hw₂g
      have hru : decide (hasColorIncident (rgbProcess es) u .red) = true := decide_eq_true hw₁r
      have hgv : decide (hasColorIncident (rgbProcess es) v .green) = true := decide_eq_true hw₂g
      rw [hru, hbu, hgv, hbv]
      cases decide (hasColorIncident (rgbProcess es) u .green) <;>
        cases decide (hasColorIncident (rgbProcess es) v .red) <;>
        norm_num [rgbWeightFromFlags]
    · rw [hw₁'] at hw₁r; rw [hw₂'] at hw₂g
      have hrv : decide (hasColorIncident (rgbProcess es) v .red) = true := decide_eq_true hw₁r
      have hgu : decide (hasColorIncident (rgbProcess es) u .green) = true := decide_eq_true hw₂g
      rw [hgu, hbu, hrv, hbv]
      cases decide (hasColorIncident (rgbProcess es) u .red) <;>
        cases decide (hasColorIncident (rgbProcess es) v .green) <;>
        norm_num [rgbWeightFromFlags]
    · rw [hw₁'] at hw₁r; rw [hw₂'] at hw₂g
      have hrv : decide (hasColorIncident (rgbProcess es) v .red) = true := decide_eq_true hw₁r
      have hgv : decide (hasColorIncident (rgbProcess es) v .green) = true := decide_eq_true hw₂g
      rw [hbu, hrv, hgv, hbv]
      cases decide (hasColorIncident (rgbProcess es) u .red) <;>
        cases decide (hasColorIncident (rgbProcess es) u .green) <;>
        norm_num [rgbWeightFromFlags]

/-- **Section 2, Lemma (lines 282–303)**: The RGB algorithm maintains a valid increasing
fractional vertex cover after every edge arrival (on any simple graph `G`). -/
theorem rgbCover_isIncrementalFracVertexCover {G : SimpleGraph V} {m : ℕ}
    (ord : EdgeOrder G m) :
    IsIncrementalFracVertexCover ord (rgbCover ord) := by
  classical
  rw [isIncrementalFracVertexCover_iff]
  refine ⟨fun t ↦ isFracVertexCover_iff.mpr ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩, fun s t hst v ↦ ?_⟩
  · exact rgbWeightFromFlags_bounds _ _ _
  · exact rgbCoverList_covers_pair (rgbPrefixEdges ord t.val)
      ((mem_rgbPrefixEdges_iff ord t.val).mpr hadj)
  · have hpref : ∃ rest, rgbPrefixEdges ord t.val = rgbPrefixEdges ord s.val ++ rest := by
      have hle : s.val ≤ t.val := hst
      refine ⟨((List.ofFn ord.edge).drop s.val).take (t.val - s.val), ?_⟩
      unfold rgbPrefixEdges
      have hsplit : (List.ofFn ord.edge).take t.val =
          ((List.ofFn ord.edge).take s.val ++ (List.ofFn ord.edge).drop s.val).take t.val := by
        rw [List.take_append_drop]
      rw [hsplit, List.take_append]
      have hlen : ((List.ofFn ord.edge).take s.val).length = s.val := by
        simp [Nat.lt_succ_iff.mp s.isLt]
      rw [hlen, List.take_of_length_le (by rw [hlen]; exact hle)]
    obtain ⟨rest, hrest⟩ := hpref
    obtain ⟨tail, htail⟩ := rgbProcess_append_prefix (rgbPrefixEdges ord s.val) rest
    have hsub : ∀ p ∈ rgbColored ord s.val, p ∈ rgbColored ord t.val := by
      intro p hp
      change p ∈ rgbProcess (rgbPrefixEdges ord t.val)
      rw [hrest, htail]
      exact List.mem_append_left _ hp
    have hmonoBool : ∀ c : RGBColor,
        decide (hasColorIncident (rgbColored ord s.val) v c) ≤
        decide (hasColorIncident (rgbColored ord t.val) v c) := by
      intro c
      by_cases h : hasColorIncident (rgbColored ord s.val) v c
      · simp [h, hasColorIncident_mono hsub h]
      · simp [h]
    exact rgbWeightFromFlags_mono (hmonoBool .red) (hmonoBool .green) (hmonoBool .blue)

/-! ### Discharging Proof of `11/6`-Competitiveness on Forests (Section 2, Theorem) -/

private lemma three_step_discharge_sum {y a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : y ≤ a + b + c) :
    let d1 := min y a
    let d2 := min (y - d1) b
    let d3 := min (y - d1 - d2) c
    d1 + d2 + d3 = y := by
  dsimp only
  by_cases c1 : y ≤ a
  · rw [min_eq_left c1, sub_self, min_eq_left hb, sub_zero, min_eq_left hc]
    ring
  · push Not at c1
    rw [min_eq_right c1.le]
    by_cases c2 : y - a ≤ b
    · rw [min_eq_left c2]
      have h0 : y - a - (y - a) = 0 := by ring
      rw [h0, min_eq_left hc]
      ring
    · push Not at c2
      rw [min_eq_right c2.le]
      have c3 : y - a - b ≤ c := by linarith
      rw [min_eq_left c3]
      ring

private lemma three_step_third_zero {y a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : y ≤ a + b) :
    let d1 := min y a
    let d2 := min (y - d1) b
    min (y - d1 - d2) c = 0 := by
  dsimp only
  by_cases c1 : y ≤ a
  · rw [min_eq_left c1, sub_self, min_eq_left hb, sub_zero, min_eq_left hc]
  · push Not at c1
    rw [min_eq_right c1.le]
    have c2 : y - a ≤ b := by linarith
    rw [min_eq_left c2]
    have h0 : y - a - (y - a) = 0 := by ring
    rw [h0, min_eq_left hc]

/-- **Section 2, Theorem (lines 307–390)**: The RGB algorithm is `11/6`-competitive on forests. -/
theorem rgb_competitive [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hG : G.IsAcyclic) (ord : EdgeOrder G m) :
    IsCompetitive ord (rgbCover ord) (11 / 6) := by
  classical
  rw [isCompetitive_iff]
  intro t _ht
  set H := ord.prefixGraph t.val
  have hH : H.IsAcyclic := ord.isAcyclic_prefixGraph hG t.val
  obtain ⟨roots, hroots⟩ := exists_forestRoots H
  set col := rgbColored ord t.val
  have hnd : (rgbPrefixEdges ord t.val).Nodup := rgbPrefixEdges_nodup ord t.val
  have huniqRG := rgbProcess_unique_red_green (rgbPrefixEdges ord t.val) hnd
  have hcol_iff : ∀ e : Sym2 V, (∃ c, (e, c) ∈ col) ↔ e ∈ H.edgeSet := by
    intro e
    rw [← mem_rgbPrefixEdges_iff ord t.val, ← rgbProcess_map_fst (rgbPrefixEdges ord t.val)]
    simp [col, rgbColored]
  -- Helper: unique red / green / chosen blue neighbor of each vertex v
  let hasRed (v : V) : Prop := hasColorIncident col v .red
  let hasGreen (v : V) : Prop := hasColorIncident col v .green
  let hasBlue (v : V) : Prop := hasColorIncident col v .blue
  have exists_nbr : ∀ (v : V) (c : RGBColor), hasColorIncident col v c →
      ∃ u : V, (s(u, v), c) ∈ col := by
    intro v c ⟨⟨e, c'⟩, hmem, hve, hc'⟩
    simp only at hve hc'
    rcases hc' with rfl
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, by rwa [Sym2.eq_swap]⟩
    · exact ⟨a, hmem⟩
  let redNbr (v : V) : Option V :=
    if h : hasRed v then some (Classical.choose (exists_nbr v .red h)) else none
  let greenNbr (v : V) : Option V :=
    if h : hasGreen v then some (Classical.choose (exists_nbr v .green h)) else none
  let blueNbr (v : V) : Option V :=
    if h : hasBlue v then some (Classical.choose (exists_nbr v .blue h)) else none
  have redNbr_spec : ∀ {v u : V}, redNbr v = some u → (s(u, v), .red) ∈ col := by
    intro v u h
    dsimp only [redNbr] at h
    split_ifs at h with hv
    cases h
    exact Classical.choose_spec (exists_nbr v .red hv)
  have greenNbr_spec : ∀ {v u : V}, greenNbr v = some u → (s(u, v), .green) ∈ col := by
    intro v u h
    dsimp only [greenNbr] at h
    split_ifs at h with hv
    cases h
    exact Classical.choose_spec (exists_nbr v .green hv)
  have blueNbr_spec : ∀ {v u : V}, blueNbr v = some u → (s(u, v), .blue) ∈ col := by
    intro v u h
    dsimp only [blueNbr] at h
    split_ifs at h with hv
    cases h
    exact Classical.choose_spec (exists_nbr v .blue hv)
  have redNbr_eq_of_mem : ∀ {v u : V}, (s(u, v), .red) ∈ col → redNbr v = some u := by
    intro v u hmem
    have hv : hasRed v := ⟨(s(u, v), .red), hmem, Sym2.mem_mk_right u v, rfl⟩
    dsimp only [redNbr]
    simp only [hv, ↓reduceDIte]
    congr 1
    set u' := Classical.choose (exists_nbr v .red hv)
    have hmem' : (s(u', v), .red) ∈ col := Classical.choose_spec (exists_nbr v .red hv)
    have heq := huniqRG.1 s(u', v) s(u, v) hmem' hmem v (Sym2.mem_mk_right u' v)
      (Sym2.mem_mk_right u v)
    have hadj : H.Adj u v := (hcol_iff s(u, v)).mp ⟨.red, hmem⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2.symm hadj.ne
  have greenNbr_eq_of_mem : ∀ {v u : V}, (s(u, v), .green) ∈ col → greenNbr v = some u := by
    intro v u hmem
    have hv : hasGreen v := ⟨(s(u, v), .green), hmem, Sym2.mem_mk_right u v, rfl⟩
    dsimp only [greenNbr]
    simp only [hv, ↓reduceDIte]
    congr 1
    set u' := Classical.choose (exists_nbr v .green hv)
    have hmem' : (s(u', v), .green) ∈ col := Classical.choose_spec (exists_nbr v .green hv)
    have heq := huniqRG.2 s(u', v) s(u, v) hmem' hmem v (Sym2.mem_mk_right u' v)
      (Sym2.mem_mk_right u v)
    have hadj : H.Adj u v := (hcol_iff s(u, v)).mp ⟨.green, hmem⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2.symm hadj.ne
  -- Caps and three-step discharge amounts per vertex (lines 320–324)
  let capRed (v : V) : ℝ :=
    match redNbr v with
    | none => 0
    | some u => 4 / 6 - if IsForestParent H roots u v then 1 / 6 else 0
  let capGreen (v : V) : ℝ :=
    match greenNbr v with
    | none => 0
    | some u => 2 / 6 - if IsForestParent H roots u v then 1 / 6 else 0
  let capBlue (v : V) : ℝ :=
    match blueNbr v with
    | none => 0
    | some u => 1 / 6 - if IsForestParent H roots u v then 1 / 6 else 0
  let y (v : V) : ℝ := rgbCover ord t v
  let dR (v : V) : ℝ := min (y v) (capRed v)
  let dG (v : V) : ℝ := min (y v - dR v) (capGreen v)
  let dB (v : V) : ℝ := min (y v - dR v - dG v) (capBlue v)
  have hcapR_nn : ∀ v, 0 ≤ capRed v := by
    intro v; dsimp only [capRed]
    cases redNbr v with | none => norm_num | some u => dsimp only; split_ifs <;> norm_num
  have hcapG_nn : ∀ v, 0 ≤ capGreen v := by
    intro v; dsimp only [capGreen]
    cases greenNbr v with | none => norm_num | some u => dsimp only; split_ifs <;> norm_num
  have hcapB_nn : ∀ v, 0 ≤ capBlue v := by
    intro v; dsimp only [capBlue]
    cases blueNbr v with | none => norm_num | some u => dsimp only; split_ifs <;> norm_num
  have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ (rgbWeightFromFlags_bounds _ _ _).1
  have hdR_nn : ∀ v, 0 ≤ dR v := fun v ↦ le_min (hy_nn v) (hcapR_nn v)
  have hdG_nn : ∀ v, 0 ≤ dG v := fun v ↦ le_min (sub_nonneg.mpr (min_le_left _ _)) (hcapG_nn v)
  have hdB_nn : ∀ v, 0 ≤ dB v := fun v ↦ le_min (sub_nonneg.mpr (min_le_left _ _)) (hcapB_nn v)
  -- Key uniqueness: among redNbr, greenNbr, blueNbr of v, they are pairwise distinct if present
  have hRG_ne : ∀ {v u₁ u₂ : V}, redNbr v = some u₁ → greenNbr v = some u₂ → u₁ ≠ u₂ := by
    intro v u₁ u₂ h1 h2 heq
    subst heq
    have hc := rgbProcess_color_unique _ hnd (redNbr_spec h1) (greenNbr_spec h2)
    cases hc
  have hRB_ne : ∀ {v u₁ u₂ : V}, redNbr v = some u₁ → blueNbr v = some u₂ → u₁ ≠ u₂ := by
    intro v u₁ u₂ h1 h2 heq
    subst heq
    have hc := rgbProcess_color_unique _ hnd (redNbr_spec h1) (blueNbr_spec h2)
    cases hc
  have hGB_ne : ∀ {v u₁ u₂ : V}, greenNbr v = some u₁ → blueNbr v = some u₂ → u₁ ≠ u₂ := by
    intro v u₁ u₂ h1 h2 heq
    subst heq
    have hc := rgbProcess_color_unique _ hnd (greenNbr_spec h1) (blueNbr_spec h2)
    cases hc
  -- Step 1: Total discharge per vertex equals y v (lines 327–360)
  have hsum_d : ∀ v, dR v + dG v + dB v = y v := by
    intro v
    apply three_step_discharge_sum (hcapG_nn v) (hcapB_nn v)
    change rgbWeightFromFlags
      (decide (hasRed v)) (decide (hasGreen v)) (decide (hasBlue v)) ≤
      capRed v + capGreen v + capBlue v
    by_cases hR : hasRed v <;> by_cases hG' : hasGreen v <;> by_cases hB : hasBlue v
    · simp only [hR, hG', hB, decide_true, rgbWeightFromFlags]
      have hred : redNbr v = some (Classical.choose (exists_nbr v .red hR)) := by
        simp [redNbr, hR]
      have hgreen : greenNbr v = some (Classical.choose (exists_nbr v .green hG')) := by
        simp [greenNbr, hG']
      have hblue : blueNbr v = some (Classical.choose (exists_nbr v .blue hB)) := by
        simp [blueNbr, hB]
      dsimp only [capRed, capGreen, capBlue]
      rw [hred, hgreen, hblue]
      dsimp only
      by_cases hpR : IsForestParent H roots (Classical.choose (exists_nbr v .red hR)) v <;>
        by_cases hpG : IsForestParent H roots (Classical.choose (exists_nbr v .green hG')) v <;>
        by_cases hpB : IsForestParent H roots (Classical.choose (exists_nbr v .blue hB)) v
      · exact absurd (hpR.unique hH hroots hpG) (hRG_ne hred hgreen)
      · exact absurd (hpR.unique hH hroots hpG) (hRG_ne hred hgreen)
      · exact absurd (hpR.unique hH hroots hpB) (hRB_ne hred hblue)
      · simp only [hpR, hpG, hpB, ↓reduceIte]; norm_num
      · exact absurd (hpG.unique hH hroots hpB) (hGB_ne hgreen hblue)
      · simp only [hpR, hpG, hpB, ↓reduceIte]; norm_num
      · simp only [hpR, hpG, hpB, ↓reduceIte]; norm_num
      · simp only [hpR, hpG, hpB, ↓reduceIte]; norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hred : redNbr v = some (Classical.choose (exists_nbr v .red hR)) := by
        simp [redNbr, hR]
      have hgreen : greenNbr v = some (Classical.choose (exists_nbr v .green hG')) := by
        simp [greenNbr, hG']
      have hblue : blueNbr v = none := by simp [blueNbr, hB]
      dsimp only [capRed, capGreen, capBlue]
      rw [hred, hgreen, hblue]
      dsimp only
      split_ifs with hpR hpG
      · exact absurd (hpR.unique hH hroots hpG) (hRG_ne hred hgreen)
      · norm_num
      · norm_num
      · norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hred : redNbr v = some (Classical.choose (exists_nbr v .red hR)) := by
        simp [redNbr, hR]
      have hgreen : greenNbr v = none := by simp [greenNbr, hG']
      have hblue : blueNbr v = some (Classical.choose (exists_nbr v .blue hB)) := by
        simp [blueNbr, hB]
      dsimp only [capRed, capGreen, capBlue]
      rw [hred, hgreen, hblue]
      dsimp only
      split_ifs with hpR hpB
      · exact absurd (hpR.unique hH hroots hpB) (hRB_ne hred hblue)
      · norm_num
      · norm_num
      · norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hred : redNbr v = some (Classical.choose (exists_nbr v .red hR)) := by
        simp [redNbr, hR]
      have hgreen : greenNbr v = none := by simp [greenNbr, hG']
      have hblue : blueNbr v = none := by simp [blueNbr, hB]
      dsimp only [capRed, capGreen, capBlue]
      rw [hred, hgreen, hblue]
      dsimp only
      split_ifs <;> norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hred : redNbr v = none := by simp [redNbr, hR]
      have hgreen : greenNbr v = some (Classical.choose (exists_nbr v .green hG')) := by
        simp [greenNbr, hG']
      have hblue : blueNbr v = some (Classical.choose (exists_nbr v .blue hB)) := by
        simp [blueNbr, hB]
      dsimp only [capRed, capGreen, capBlue]
      rw [hred, hgreen, hblue]
      dsimp only
      split_ifs with hpG hpB
      · exact absurd (hpG.unique hH hroots hpB) (hGB_ne hgreen hblue)
      · norm_num
      · norm_num
      · norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hred : redNbr v = none := by simp [redNbr, hR]
      have hgreen : greenNbr v = some (Classical.choose (exists_nbr v .green hG')) := by
        simp [greenNbr, hG']
      have hblue : blueNbr v = none := by simp [blueNbr, hB]
      dsimp only [capRed, capGreen, capBlue]
      rw [hred, hgreen, hblue]
      dsimp only
      split_ifs <;> norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      linarith [hcapR_nn v, hcapG_nn v, hcapB_nn v]
    · simp only [hR, hG', hB, decide_false, rgbWeightFromFlags]
      linarith [hcapR_nn v, hcapG_nn v, hcapB_nn v]
  -- Key blue-parent vanishing property (Case 1, line 366): if v has a blue edge to its parent,
  -- then y v ≤ capRed v + capGreen v, so dB v = 0!
  have hdB_zero_of_blue_parent : ∀ {v p : V}, IsForestParent H roots p v →
      (s(p, v), .blue) ∈ col → dB v = 0 := by
    intro v p hpv hblue_pv
    apply three_step_third_zero (hcapG_nn v) (hcapB_nn v)
    change rgbWeightFromFlags
      (decide (hasRed v)) (decide (hasGreen v)) (decide (hasBlue v)) ≤
      capRed v + capGreen v
    have hB : hasBlue v := ⟨(s(p, v), .blue), hblue_pv, Sym2.mem_mk_right p v, rfl⟩
    have hnot_pR : ∀ u, redNbr v = some u → ¬ IsForestParent H roots u v := by
      intro u hu hup
      have hpu : u = p := hup.unique hH hroots hpv
      subst hpu
      have hc := rgbProcess_color_unique _ hnd (redNbr_spec hu) hblue_pv
      cases hc
    have hnot_pG : ∀ u, greenNbr v = some u → ¬ IsForestParent H roots u v := by
      intro u hu hup
      have hpu : u = p := hup.unique hH hroots hpv
      subst hpu
      have hc := rgbProcess_color_unique _ hnd (greenNbr_spec hu) hblue_pv
      cases hc
    by_cases hR : hasRed v <;> by_cases hG' : hasGreen v
    · simp only [hR, hG', hB, decide_true, rgbWeightFromFlags]
      have hred : redNbr v = some (Classical.choose (exists_nbr v .red hR)) := by
        simp [redNbr, hR]
      have hgreen : greenNbr v = some (Classical.choose (exists_nbr v .green hG')) := by
        simp [greenNbr, hG']
      dsimp only [capRed, capGreen]
      rw [hred, hgreen]
      simp only [hnot_pR _ hred, hnot_pG _ hgreen, ↓reduceIte]
      norm_num
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hred : redNbr v = some (Classical.choose (exists_nbr v .red hR)) := by
        simp [redNbr, hR]
      dsimp only [capRed]
      rw [hred]
      simp only [hnot_pR _ hred, ↓reduceIte]
      linarith [hcapG_nn v]
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      have hgreen : greenNbr v = some (Classical.choose (exists_nbr v .green hG')) := by
        simp [greenNbr, hG']
      dsimp only [capGreen]
      rw [hgreen]
      simp only [hnot_pG _ hgreen, ↓reduceIte]
      linarith [hcapR_nn v]
    · simp only [hR, hG', hB, decide_true, decide_false, rgbWeightFromFlags]
      linarith [hcapR_nn v, hcapG_nn v]
  -- Directional discharge from vertex v onto edge e
  let dirR (v : V) (e : Sym2 V) : ℝ :=
    match redNbr v with | some u => if e = s(u, v) then dR v else 0 | none => 0
  let dirG (v : V) (e : Sym2 V) : ℝ :=
    match greenNbr v with | some u => if e = s(u, v) then dG v else 0 | none => 0
  let dirB (v : V) (e : Sym2 V) : ℝ :=
    match blueNbr v with | some u => if e = s(u, v) then dB v else 0 | none => 0
  let dir (v : V) (e : Sym2 V) : ℝ := dirR v e + dirG v e + dirB v e
  let mRaw (e : Sym2 V) : ℝ := ∑ v : V, dir v e
  let mMatch (e : Sym2 V) : ℝ := (6 / 11 : ℝ) * mRaw e
  -- Basic nonnegativity and support properties
  have hdirR_nn : ∀ v e, 0 ≤ dirR v e := by
    intro v e; dsimp only [dirR]
    cases redNbr v with
    | none => exact le_rfl
    | some u => dsimp only; split_ifs <;> [exact hdR_nn v; exact le_rfl]
  have hdirG_nn : ∀ v e, 0 ≤ dirG v e := by
    intro v e; dsimp only [dirG]
    cases greenNbr v with
    | none => exact le_rfl
    | some u => dsimp only; split_ifs <;> [exact hdG_nn v; exact le_rfl]
  have hdirB_nn : ∀ v e, 0 ≤ dirB v e := by
    intro v e; dsimp only [dirB]
    cases blueNbr v with
    | none => exact le_rfl
    | some u => dsimp only; split_ifs <;> [exact hdB_nn v; exact le_rfl]
  have hdir_nn : ∀ v e, 0 ≤ dir v e := fun v e ↦ by
    dsimp only [dir]; linarith [hdirR_nn v e, hdirG_nn v e, hdirB_nn v e]
  have hdirR_eq_zero_of_not_red : ∀ v e, (e, .red) ∉ col → dirR v e = 0 := by
    intro v e hne; dsimp only [dirR]
    cases hr : redNbr v with
    | none => rfl
    | some u =>
      have hne' : e ≠ s(u, v) := by rintro rfl; exact hne (redNbr_spec hr)
      simp only [hne', ↓reduceIte]
  have hdirG_eq_zero_of_not_green : ∀ v e, (e, .green) ∉ col → dirG v e = 0 := by
    intro v e hne; dsimp only [dirG]
    cases hg : greenNbr v with
    | none => rfl
    | some u =>
      have hne' : e ≠ s(u, v) := by rintro rfl; exact hne (greenNbr_spec hg)
      simp only [hne', ↓reduceIte]
  have hdirB_eq_zero_of_not_blue : ∀ v e, (e, .blue) ∉ col → dirB v e = 0 := by
    intro v e hne; dsimp only [dirB]
    cases hb : blueNbr v with
    | none => rfl
    | some u =>
      have hne' : e ≠ s(u, v) := by rintro rfl; exact hne (blueNbr_spec hb)
      simp only [hne', ↓reduceIte]
  have hdir_zero_of_not_mem : ∀ v e, v ∉ e → dir v e = 0 := by
    intro v e hve
    have h1 : dirR v e = 0 := by
      dsimp only [dirR]; cases redNbr v with
      | none => rfl
      | some u =>
        have hne' : e ≠ s(u, v) := by rintro rfl; exact hve (Sym2.mem_mk_right u v)
        simp only [hne', ↓reduceIte]
    have h2 : dirG v e = 0 := by
      dsimp only [dirG]; cases greenNbr v with
      | none => rfl
      | some u =>
        have hne' : e ≠ s(u, v) := by rintro rfl; exact hve (Sym2.mem_mk_right u v)
        simp only [hne', ↓reduceIte]
    have h3 : dirB v e = 0 := by
      dsimp only [dirB]; cases blueNbr v with
      | none => rfl
      | some u =>
        have hne' : e ≠ s(u, v) := by rintro rfl; exact hve (Sym2.mem_mk_right u v)
        simp only [hne', ↓reduceIte]
    simp [dir, h1, h2, h3]
  have hmRaw_pair : ∀ {u v : V}, u ≠ v → mRaw s(u, v) = dir u s(u, v) + dir v s(u, v) := by
    intro u v huv
    dsimp only [mRaw]
    have hsum : ∑ x : V, dir x s(u, v) = ∑ x ∈ ({u, v} : Finset V), dir x s(u, v) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
      apply hdir_zero_of_not_mem
      intro hmem
      rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp at hx
    rw [hsum, Finset.sum_pair huv]
  -- Bound on mRaw for each colored edge s(p, c) with p parent of c
  have hmRaw_red_le : ∀ {p c : V}, IsForestParent H roots p c → (s(p, c), .red) ∈ col →
      mRaw s(p, c) ≤ 7 / 6 := by
    intro p c hpc hred
    rw [hmRaw_pair hpc.ne]
    have hnotG : (s(p, c), .green) ∉ col := fun h ↦ by
      cases rgbProcess_color_unique _ hnd hred h
    have hnotB : (s(p, c), .blue) ∉ col := fun h ↦ by
      cases rgbProcess_color_unique _ hnd hred h
    have hp_dir : dir p s(p, c) ≤ 4 / 6 := by
      dsimp only [dir]
      rw [hdirG_eq_zero_of_not_green p _ hnotG, hdirB_eq_zero_of_not_blue p _ hnotB]
      have hpR : redNbr p = some c := redNbr_eq_of_mem (by rwa [Sym2.eq_swap])
      dsimp only [dirR]
      rw [hpR]
      simp only [Sym2.eq_swap, ↓reduceIte, add_zero]
      have hcap : capRed p ≤ 4 / 6 := by
        dsimp only [capRed]; rw [hpR]; dsimp only; split_ifs <;> norm_num
      exact (min_le_right _ _).trans hcap
    have hc_dir : dir c s(p, c) ≤ 3 / 6 := by
      dsimp only [dir]
      rw [hdirG_eq_zero_of_not_green c _ hnotG, hdirB_eq_zero_of_not_blue c _ hnotB]
      have hcR : redNbr c = some p := redNbr_eq_of_mem hred
      dsimp only [dirR]
      rw [hcR]
      simp only [↓reduceIte, add_zero]
      have hcap : capRed c = 3 / 6 := by
        dsimp only [capRed]; rw [hcR]; dsimp only; simp only [hpc, ↓reduceIte]; norm_num
      exact (min_le_right _ _).trans hcap.le
    linarith
  have hmRaw_green_le : ∀ {p c : V}, IsForestParent H roots p c → (s(p, c), .green) ∈ col →
      mRaw s(p, c) ≤ 3 / 6 := by
    intro p c hpc hgrn
    rw [hmRaw_pair hpc.ne]
    have hnotR : (s(p, c), .red) ∉ col := fun h ↦ by
      cases rgbProcess_color_unique _ hnd hgrn h
    have hnotB : (s(p, c), .blue) ∉ col := fun h ↦ by
      cases rgbProcess_color_unique _ hnd hgrn h
    have hp_dir : dir p s(p, c) ≤ 2 / 6 := by
      dsimp only [dir]
      rw [hdirR_eq_zero_of_not_red p _ hnotR, hdirB_eq_zero_of_not_blue p _ hnotB]
      have hpG : greenNbr p = some c := greenNbr_eq_of_mem (by rwa [Sym2.eq_swap])
      dsimp only [dirG]
      rw [hpG]
      simp only [Sym2.eq_swap, ↓reduceIte, zero_add, add_zero]
      have hcap : capGreen p ≤ 2 / 6 := by
        dsimp only [capGreen]; rw [hpG]; dsimp only; split_ifs <;> norm_num
      exact (min_le_right _ _).trans hcap
    have hc_dir : dir c s(p, c) ≤ 1 / 6 := by
      dsimp only [dir]
      rw [hdirR_eq_zero_of_not_red c _ hnotR, hdirB_eq_zero_of_not_blue c _ hnotB]
      have hcG : greenNbr c = some p := greenNbr_eq_of_mem hgrn
      dsimp only [dirG]
      rw [hcG]
      simp only [↓reduceIte, zero_add, add_zero]
      have hcap : capGreen c = 1 / 6 := by
        dsimp only [capGreen]; rw [hcG]; dsimp only; simp only [hpc, ↓reduceIte]; norm_num
      exact (min_le_right _ _).trans hcap.le
    linarith
  have hmRaw_blue_eq : ∀ {p c : V}, IsForestParent H roots p c → (s(p, c), .blue) ∈ col →
      mRaw s(p, c) = dirB p s(p, c) := by
    intro p c hpc hblu
    rw [hmRaw_pair hpc.ne]
    have hnotR : (s(p, c), .red) ∉ col := fun h ↦ by
      cases rgbProcess_color_unique _ hnd hblu h
    have hnotG : (s(p, c), .green) ∉ col := fun h ↦ by
      cases rgbProcess_color_unique _ hnd hblu h
    have hc_dB : dB c = 0 := hdB_zero_of_blue_parent hpc hblu
    have hc_dirB : dirB c s(p, c) = 0 := by
      dsimp only [dirB]
      cases blueNbr c <;> [rfl; simp [hc_dB]]
    dsimp only [dir]
    rw [hdirR_eq_zero_of_not_red p _ hnotR, hdirG_eq_zero_of_not_green p _ hnotG,
      hdirR_eq_zero_of_not_red c _ hnotR, hdirG_eq_zero_of_not_green c _ hnotG, hc_dirB]
    ring
  -- Show mMatch is a valid fractional matching of H
  have hmMatch_valid : IsFracMatching H mMatch := by
    rw [isFracMatching_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e
      dsimp only [mMatch, mRaw]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ ↦ hdir_nn v e)
    · intro e heH
      dsimp only [mMatch, mRaw]
      have hzero : ∀ v : V, dir v e = 0 := by
        intro v
        have hnr : (e, .red) ∉ col := fun h ↦ heH ((hcol_iff e).mp ⟨.red, h⟩)
        have hng : (e, .green) ∉ col := fun h ↦ heH ((hcol_iff e).mp ⟨.green, h⟩)
        have hnb : (e, .blue) ∉ col := fun h ↦ heH ((hcol_iff e).mp ⟨.blue, h⟩)
        simp [dir, hdirR_eq_zero_of_not_red v e hnr,
          hdirG_eq_zero_of_not_green v e hng, hdirB_eq_zero_of_not_blue v e hnb]
      simp [hzero]
    · intro v
      -- Bound incidentEdgeWeight mRaw v ≤ 11/6 by splitting over red, green, blue edges
      have hraw_le : incidentEdgeWeight mRaw v ≤ 11 / 6 := by
        rw [incidentEdgeWeight_eq_sum]
        let fR (e : Sym2 V) : ℝ := if v ∈ e ∧ (e, .red) ∈ col then mRaw e else 0
        let fG (e : Sym2 V) : ℝ := if v ∈ e ∧ (e, .green) ∈ col then mRaw e else 0
        let fB (e : Sym2 V) : ℝ := if v ∈ e ∧ (e, .blue) ∈ col then mRaw e else 0
        have hsplit : ∀ e : Sym2 V,
            (if v ∈ e then mRaw e else 0) = fR e + fG e + fB e := by
          intro e
          dsimp only [fR, fG, fB]
          by_cases hve : v ∈ e
          · by_cases heH : e ∈ H.edgeSet
            · obtain ⟨c, hc⟩ := (hcol_iff e).mpr heH
              cases c with
              | red =>
                have hg : (e, .green) ∉ col := fun h ↦ by cases rgbProcess_color_unique _ hnd hc h
                have hb : (e, .blue) ∉ col := fun h ↦ by cases rgbProcess_color_unique _ hnd hc h
                simp [hve, hc, hg, hb]
              | green =>
                have hr : (e, .red) ∉ col := fun h ↦ by cases rgbProcess_color_unique _ hnd hc h
                have hb : (e, .blue) ∉ col := fun h ↦ by cases rgbProcess_color_unique _ hnd hc h
                simp [hve, hc, hr, hb]
              | blue =>
                have hr : (e, .red) ∉ col := fun h ↦ by cases rgbProcess_color_unique _ hnd hc h
                have hg : (e, .green) ∉ col := fun h ↦ by cases rgbProcess_color_unique _ hnd hc h
                simp [hve, hc, hr, hg]
            · have hr : (e, .red) ∉ col := fun h ↦ heH ((hcol_iff e).mp ⟨.red, h⟩)
              have hg : (e, .green) ∉ col := fun h ↦ heH ((hcol_iff e).mp ⟨.green, h⟩)
              have hb : (e, .blue) ∉ col := fun h ↦ heH ((hcol_iff e).mp ⟨.blue, h⟩)
              have hm0 : mRaw e = 0 := by
                dsimp only [mRaw]
                exact Finset.sum_eq_zero fun x _ ↦ by
                  simp [dir, hdirR_eq_zero_of_not_red x e hr,
                    hdirG_eq_zero_of_not_green x e hg, hdirB_eq_zero_of_not_blue x e hb]
              simp [hve, hr, hg, hb, hm0]
          · simp [hve]
        have hsum_eq : (∑ e : Sym2 V, if v ∈ e then mRaw e else 0) =
            (∑ e : Sym2 V, fR e) + (∑ e : Sym2 V, fG e) + (∑ e : Sym2 V, fB e) := by
          simp_rw [hsplit, Finset.sum_add_distrib]
        -- Red sum ≤ 7/6
        have hR_le : ∑ e : Sym2 V, fR e ≤ 7 / 6 := by
          cases hr : redNbr v with
          | none =>
            have h0 : ∀ e : Sym2 V, fR e = 0 := by
              intro e; dsimp only [fR]
              have hnot : ¬ (v ∈ e ∧ (e, .red) ∈ col) := by
                rintro ⟨hve, hred⟩
                rcases e with ⟨a, b⟩
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · have := redNbr_eq_of_mem (by rwa [Sym2.eq_swap]); rw [hr] at this; cases this
                · have := redNbr_eq_of_mem hred; rw [hr] at this; cases this
              simp only [hnot, ↓reduceIte]
            simp only [h0, Finset.sum_const_zero]; norm_num
          | some u =>
            have hmem : (s(u, v), .red) ∈ col := redNbr_spec hr
            have hsingle : (∑ e : Sym2 V, fR e) = fR s(u, v) := by
              refine Finset.sum_eq_single s(u, v) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
              intro e _ hne; dsimp only [fR]
              have hnot : ¬ (v ∈ e ∧ (e, .red) ∈ col) := by
                rintro ⟨hve, hred⟩
                exact hne (huniqRG.1 e s(u, v) hred hmem v hve (Sym2.mem_mk_right u v))
              simp only [hnot, ↓reduceIte]
            rw [hsingle]
            dsimp only [fR]
            have hcond : v ∈ s(u, v) ∧ (s(u, v), .red) ∈ col := ⟨Sym2.mem_mk_right u v, hmem⟩
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            have hadj : H.Adj u v := (hcol_iff s(u, v)).mp ⟨.red, hmem⟩
            rcases (adj_iff_isForestParent_or hH hroots).mp hadj with hpc | hpc
            · exact hmRaw_red_le hpc hmem
            · rw [Sym2.eq_swap]; exact hmRaw_red_le hpc (by rwa [Sym2.eq_swap])
        -- Green sum ≤ 3/6
        have hG_le : ∑ e : Sym2 V, fG e ≤ 3 / 6 := by
          cases hg : greenNbr v with
          | none =>
            have h0 : ∀ e : Sym2 V, fG e = 0 := by
              intro e; dsimp only [fG]
              have hnot : ¬ (v ∈ e ∧ (e, .green) ∈ col) := by
                rintro ⟨hve, hgrn⟩
                rcases e with ⟨a, b⟩
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · have := greenNbr_eq_of_mem (by rwa [Sym2.eq_swap]); rw [hg] at this; cases this
                · have := greenNbr_eq_of_mem hgrn; rw [hg] at this; cases this
              simp only [hnot, ↓reduceIte]
            simp only [h0, Finset.sum_const_zero]; norm_num
          | some u =>
            have hmem : (s(u, v), .green) ∈ col := greenNbr_spec hg
            have hsingle : (∑ e : Sym2 V, fG e) = fG s(u, v) := by
              refine Finset.sum_eq_single s(u, v) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
              intro e _ hne; dsimp only [fG]
              have hnot : ¬ (v ∈ e ∧ (e, .green) ∈ col) := by
                rintro ⟨hve, hgrn⟩
                exact hne (huniqRG.2 e s(u, v) hgrn hmem v hve (Sym2.mem_mk_right u v))
              simp only [hnot, ↓reduceIte]
            rw [hsingle]
            dsimp only [fG]
            have hcond : v ∈ s(u, v) ∧ (s(u, v), .green) ∈ col := ⟨Sym2.mem_mk_right u v, hmem⟩
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            have hadj : H.Adj u v := (hcol_iff s(u, v)).mp ⟨.green, hmem⟩
            rcases (adj_iff_isForestParent_or hH hroots).mp hadj with hpc | hpc
            · exact hmRaw_green_le hpc hmem
            · rw [Sym2.eq_swap]; exact hmRaw_green_le hpc (by rwa [Sym2.eq_swap])
        -- Blue sum ≤ 1/6 (Cases 1 and 2, lines 364–369)
        have hB_le : ∑ e : Sym2 V, fB e ≤ 1 / 6 := by
          by_cases hbp : ∃ p, IsForestParent H roots p v ∧ (s(p, v), .blue) ∈ col
          · -- Case (1): v has a blue edge to its parent p
            obtain ⟨p, hpv, hblu_pv⟩ := hbp
            have hdBv0 : dB v = 0 := hdB_zero_of_blue_parent hpv hblu_pv
            have hsingle : (∑ e : Sym2 V, fB e) = fB s(p, v) := by
              refine Finset.sum_eq_single s(p, v) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
              intro e _ hne
              dsimp only [fB]
              split_ifs with hcond
              · obtain ⟨hve, hblu⟩ := hcond
                have hex : ∃ u, e = s(u, v) := by
                  rcases e with ⟨a, b⟩
                  rcases Sym2.mem_iff.mp hve with rfl | rfl
                  · exact ⟨b, Sym2.eq_swap⟩
                  · exact ⟨a, rfl⟩
                obtain ⟨u, rfl⟩ := hex
                have hadj' : H.Adj u v := (hcol_iff s(u, v)).mp ⟨.blue, hblu⟩
                rcases (adj_iff_isForestParent_or hH hroots).mp hadj' with huv | hvu
                · exact absurd (congrArg (fun x ↦ s(x, v)) (huv.unique hH hroots hpv)) hne
                · rw [Sym2.eq_swap, hmRaw_blue_eq hvu (by rwa [Sym2.eq_swap])]
                  dsimp only [dirB]
                  cases blueNbr v <;> [rfl; simp [hdBv0]]
              · rfl
            rw [hsingle]
            dsimp only [fB]
            have hcond : v ∈ s(p, v) ∧ (s(p, v), .blue) ∈ col := ⟨Sym2.mem_mk_right p v, hblu_pv⟩
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            rw [hmRaw_blue_eq hpv hblu_pv]
            dsimp only [dirB]
            cases hbp' : blueNbr p with
            | none => dsimp only; norm_num
            | some c' =>
              dsimp only
              split_ifs
              · have hcap : capBlue p ≤ 1 / 6 := by
                  dsimp only [capBlue]; rw [hbp']; dsimp only; split_ifs <;> norm_num
                exact (min_le_right _ _).trans hcap
              · norm_num
          · -- Case (2): v has no blue edge to its parent
            push Not at hbp
            have hle_dirB : ∀ e : Sym2 V, fB e ≤ dirB v e := by
              intro e
              dsimp only [fB]
              split_ifs with hcond
              · obtain ⟨hve, hblu⟩ := hcond
                have hex : ∃ u, e = s(u, v) := by
                  rcases e with ⟨a, b⟩
                  rcases Sym2.mem_iff.mp hve with rfl | rfl
                  · exact ⟨b, Sym2.eq_swap⟩
                  · exact ⟨a, rfl⟩
                obtain ⟨u, rfl⟩ := hex
                have hadj' : H.Adj u v := (hcol_iff s(u, v)).mp ⟨.blue, hblu⟩
                rcases (adj_iff_isForestParent_or hH hroots).mp hadj' with huv | hvu
                · exact absurd hblu (hbp u huv)
                · rw [Sym2.eq_swap, hmRaw_blue_eq hvu (by rwa [Sym2.eq_swap])]
              · exact hdirB_nn v e
            have hsum_dirB : ∑ e : Sym2 V, dirB v e ≤ 1 / 6 := by
              cases hbv : blueNbr v with
              | none =>
                have h0 : ∀ e, dirB v e = 0 := fun e ↦ by simp [dirB, hbv]
                simp only [h0, Finset.sum_const_zero]; norm_num
              | some u =>
                have hsingle : (∑ e : Sym2 V, dirB v e) = dirB v s(u, v) := by
                  refine Finset.sum_eq_single s(u, v) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
                  intro e _ hne
                  simp [dirB, hbv, hne]
                rw [hsingle]
                dsimp only [dirB]
                rw [hbv]
                dsimp only
                simp only [↓reduceIte]
                have hcap : capBlue v ≤ 1 / 6 := by
                  dsimp only [capBlue]; rw [hbv]; dsimp only; split_ifs <;> norm_num
                exact (min_le_right _ _).trans hcap
            exact (Finset.sum_le_sum fun e _ ↦ hle_dirB e).trans hsum_dirB
        linarith
      -- Scale by 6/11
      have hscale : incidentEdgeWeight mMatch v = (6 / 11 : ℝ) * incidentEdgeWeight mRaw v :=
        incidentEdgeWeight_const_mul (6 / 11 : ℝ) mRaw v
      rw [hscale]
      linarith
  -- Compute total weight of mMatch: fracMatchingWeight mMatch = (6/11) * alg_t
  have hweight_raw : fracMatchingWeight mRaw = fracVertexCoverWeight (rgbCover ord t) := by
    rw [fracMatchingWeight_eq_sum, fracVertexCoverWeight_eq_sum]
    have hcomm : (∑ e : Sym2 V, mRaw e) = ∑ v : V, ∑ e : Sym2 V, dir v e := by
      dsimp only [mRaw]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsumR : ∑ e : Sym2 V, dirR v e = dR v := by
      cases hr : redNbr v with
      | none =>
        have hcap0 : capRed v = 0 := by simp [capRed, hr]
        have hd0 : dR v = 0 := le_antisymm ((min_le_right _ _).trans hcap0.le) (hdR_nn v)
        simp [dirR, hr, hd0]
      | some u =>
        rw [Finset.sum_eq_single s(u, v)]
        · simp [dirR, hr]
        · intro e _ hne; simp [dirR, hr, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsumG : ∑ e : Sym2 V, dirG v e = dG v := by
      cases hg : greenNbr v with
      | none =>
        have hcap0 : capGreen v = 0 := by simp [capGreen, hg]
        have hd0 : dG v = 0 := le_antisymm ((min_le_right _ _).trans hcap0.le) (hdG_nn v)
        simp [dirG, hg, hd0]
      | some u =>
        rw [Finset.sum_eq_single s(u, v)]
        · simp [dirG, hg]
        · intro e _ hne; simp [dirG, hg, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hsumB : ∑ e : Sym2 V, dirB v e = dB v := by
      cases hb : blueNbr v with
      | none =>
        have hcap0 : capBlue v = 0 := by simp [capBlue, hb]
        have hd0 : dB v = 0 := le_antisymm ((min_le_right _ _).trans hcap0.le) (hdB_nn v)
        simp [dirB, hb, hd0]
      | some u =>
        rw [Finset.sum_eq_single s(u, v)]
        · simp [dirB, hb]
        · intro e _ hne; simp [dirB, hb, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [dir]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumR, hsumG, hsumB]
    exact hsum_d v
  have hweight_match :
      fracMatchingWeight mMatch = (6 / 11 : ℝ) * fracVertexCoverWeight (rgbCover ord t) := by
    rw [← hweight_raw]
    exact fracMatchingWeight_const_mul (6 / 11 : ℝ) mRaw
  have hdual := fracMatchingWeight_le_optFrac hmMatch_valid
  rw [hweight_match] at hdual
  linarith

/-! ### Non-Degenerate Witness on `K_{1,3}` -/

/-- The 4-vertex star graph `K_{1,3}` on `Fin 4` centered at `0`. -/
def starThreeGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ i = 0 ∧ j ≠ 0

private lemma starThreeGraph_adj_iff {i j : Fin 4} :
    starThreeGraph.Adj i j ↔ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) := by
  simp only [starThreeGraph, fromRel_adj, ne_eq]
  constructor
  · rintro ⟨_, ⟨rfl, hj⟩ | ⟨rfl, hi⟩⟩
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨rfl, hi⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
    · exact ⟨Ne.symm hj, Or.inl ⟨rfl, hj⟩⟩
    · exact ⟨hi, Or.inr ⟨rfl, hi⟩⟩

/-- `K_{1,3}` is a forest (indeed a tree). -/
theorem starThreeGraph_isAcyclic : starThreeGraph.IsAcyclic := by
  have heq : starThreeGraph = SimpleGraph.parentTree (fun _ : Fin 4 ↦ (0 : Fin 4)) := by
    ext i j
    rw [starThreeGraph_adj_iff, SimpleGraph.parentTree_adj (fun k hk ↦ Fin.pos_of_ne_zero hk)]
    tauto
  rw [heq]
  exact (SimpleGraph.parentTree_isTree (fun k hk ↦ Fin.pos_of_ne_zero hk)).isAcyclic

/-- Edge presentation order `s(0,1), s(0,2), s(0,3)` for `K_{1,3}`. -/
def starThreeOrder : EdgeOrder starThreeGraph 3 where
  edge i := match i with
    | ⟨0, _⟩ => s(0, 1)
    | ⟨1, _⟩ => s(0, 2)
    | ⟨2, _⟩ => s(0, 3)
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  mem_edgeSet := by
    intro i
    fin_cases i <;> simp [starThreeGraph_adj_iff]
  surj_edgeSet := by
    intro e he
    rcases e with ⟨a, b⟩
    have hadj : starThreeGraph.Adj a b := he
    rcases starThreeGraph_adj_iff.mp hadj with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · fin_cases b
      · exact absurd rfl hb
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
    · fin_cases a
      · exact absurd rfl ha
      · exact ⟨⟨0, by omega⟩, Sym2.eq_swap⟩
      · exact ⟨⟨1, by omega⟩, Sym2.eq_swap⟩
      · exact ⟨⟨2, by omega⟩, Sym2.eq_swap⟩

/-- Non-degenerate witness: on `K_{1,3}` with arrival order `s(0,1), s(0,2), s(0,3)`,
the RGB algorithm assigns all three colors (`red`, `green`, `blue`), maintains a valid
incremental fractional vertex cover, and is `11/6`-competitive. -/
theorem rgb_witness_star3 :
    starThreeGraph.IsAcyclic ∧
    IsIncrementalFracVertexCover starThreeOrder (rgbCover starThreeOrder) ∧
    IsCompetitive starThreeOrder (rgbCover starThreeOrder) (11 / 6) ∧
    rgbCover starThreeOrder ⟨3, by omega⟩ 0 = 1 := by
  refine ⟨starThreeGraph_isAcyclic, rgbCover_isIncrementalFracVertexCover starThreeOrder,
    rgb_competitive starThreeGraph_isAcyclic starThreeOrder, ?_⟩
  classical
  have hpref : rgbPrefixEdges starThreeOrder 3 = [s(0, 1), s(0, 2), s(0, 3)] := by
    simp [rgbPrefixEdges, starThreeOrder, List.ofFn_succ]
  have h1 : rgbChooseColor ([] : List (Sym2 (Fin 4) × RGBColor)) s((0 : Fin 4), 1) = .red :=
    (rgbChooseColor_eq_red_iff _ _).mpr fun v _ ⟨p, hp, _⟩ ↦ List.not_mem_nil hp
  have h2 : rgbChooseColor [(s((0 : Fin 4), 1), .red)] s((0 : Fin 4), 2) = .green := by
    refine (rgbChooseColor_eq_green_iff _ _).mpr ⟨?_, ?_⟩
    · exact ⟨0, Sym2.mem_mk_left _ _, ⟨(s(0, 1), .red), List.mem_singleton_self _,
        Sym2.mem_mk_left _ _, rfl⟩⟩
    · intro v _ ⟨p, hp, _, hpg⟩
      simp only [List.mem_singleton] at hp
      subst hp; cases hpg
  have h3 : rgbChooseColor [(s((0 : Fin 4), 1), .red), (s((0 : Fin 4), 2), .green)]
      s((0 : Fin 4), 3) = .blue := by
    refine (rgbChooseColor_eq_blue_iff _ _).mpr ⟨?_, ?_⟩
    · exact ⟨0, Sym2.mem_mk_left _ _, ⟨(s(0, 1), .red), by simp, Sym2.mem_mk_left _ _, rfl⟩⟩
    · exact ⟨0, Sym2.mem_mk_left _ _, ⟨(s(0, 2), .green), by simp, Sym2.mem_mk_left _ _, rfl⟩⟩
  have hcol : rgbProcess [s((0 : Fin 4), 1), s(0, 2), s(0, 3)] =
      [(s(0, 1), .red), (s(0, 2), .green), (s(0, 3), .blue)] := by
    have hstep1 : rgbProcess [s((0 : Fin 4), 1)] = [(s(0, 1), .red)] := by
      have := rgbProcess_concat ([] : List (Sym2 (Fin 4))) s(0, 1)
      rw [List.nil_append, rgbProcess_nil, List.nil_append, h1] at this
      exact this
    have hstep2 : rgbProcess [s((0 : Fin 4), 1), s(0, 2)] =
        [(s(0, 1), .red), (s(0, 2), .green)] := by
      have := rgbProcess_concat [s((0 : Fin 4), 1)] s(0, 2)
      rw [hstep1, h2] at this
      exact this
    have hstep3 := rgbProcess_concat [s((0 : Fin 4), 1), s(0, 2)] s(0, 3)
    rw [hstep2, h3] at hstep3
    exact hstep3
  have hr : hasColorIncident (rgbProcess [s((0 : Fin 4), 1), s(0, 2), s(0, 3)]) 0 .red := by
    rw [hcol]; exact ⟨(s(0, 1), .red), by simp, Sym2.mem_mk_left _ _, rfl⟩
  have hg : hasColorIncident (rgbProcess [s((0 : Fin 4), 1), s(0, 2), s(0, 3)]) 0 .green := by
    rw [hcol]; exact ⟨(s(0, 2), .green), by simp, Sym2.mem_mk_left _ _, rfl⟩
  have hb : hasColorIncident (rgbProcess [s((0 : Fin 4), 1), s(0, 2), s(0, 3)]) 0 .blue := by
    rw [hcol]; exact ⟨(s(0, 3), .blue), by simp, Sym2.mem_mk_left _ _, rfl⟩
  unfold rgbCover rgbCoverList
  rw [hpref]
  dsimp only
  rw [decide_eq_true hr, decide_eq_true hg, decide_eq_true hb]
  rfl

end RGBDefs

end Papers.arxiv_2608_24630

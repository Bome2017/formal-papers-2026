module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.CoreSaving
public import Papers.arxiv_2610_09648.RadiusAndEdgeCover
import Mathlib.Tactic.Zify

/-!
# Joining Rooted Paths and Initial Diameter Estimate (`arXiv:2610.09648`)

Formalizes the parameterized odd- and even-diameter joining estimates (`odd_core_pair_bound`,
`even_core_diam_le`), the initial central-subgraph state (`initialCoreState`), and Lemma 4.2
(`\label{lem:initial-estimate}`, `lem_initial_estimate`) for Section 4 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.coreGlobalOrientation_dist_join`: triangle-inequality gluing of an
  outside source walk, a core `H` distance, and an outside target walk in `coreGlobalOrientation`.
* `Papers.arxiv_2610_09648.odd_core_pair_bound`: parameterized odd-diameter pairwise bound
  reducing noncritical pairs to `L + T + 4 - 2γ`, leaving only `(Q_t, Q_{t+1})`.
* `Papers.arxiv_2610_09648.even_core_diam_le`: parameterized even-diameter global diameter bound
  from the 9-entry cost table.
* `initialCoreState`, `lem_initial_estimate`: Lemma 4.2, including the odd edge-cover case,
  explicit odd/even formulas,
  and the threshold bound `δ ≥ r + t - 8 → diam ≤ L + d + 18`.

## Source correspondence

* `new.tex`, Section 4 (`\label{sec:joining-paths}`, `\eqref{eq:initial-odd}`,
  `\eqref{eq:initial-even}`,
  `\eqref{eq:even-path-costs}`, lines 350–428).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2

section GlobalJoiningHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Distance in `coreGlobalOrientation` between core vertices is bounded by `S.oH.dist`. -/
lemma coreGlobalOrientation_dist_le_core [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (S : CoreState G p) (u v : V(S.H)) :
    (coreGlobalOrientation hG hbridge heven S).dist ⟨u.1, trivial⟩ ⟨v.1, trivial⟩ ≤
      S.oH.dist u v := by
  let oG := coreGlobalOrientation hG hbridge heven S
  have hrest : oG.restrict S.hHG = S.oH := coreGlobalOrientation_restrict hG hbridge heven S
  have hscG := coreGlobalOrientation_isStronglyConnected hG hbridge heven S
  rw [← Nat.cast_le (α := ℕ∞), oG.natCast_dist_eq_edist_of_isStronglyConnected hscG,
    S.oH.natCast_dist_eq_edist_of_isStronglyConnected S.hoH]
  simpa [hrest] using oG.edist_le_restrict S.hHG u v

/-- Joining an oriented `x →* u` walk, a directed `u →* v` path in `S.H`, and an oriented
`v →* y` walk bounds `oG.dist x y` in `coreGlobalOrientation`. -/
lemma coreGlobalOrientation_dist_join [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V} (S : CoreState G p)
    {x u v y : V} (huH : u ∈ V(S.H)) (hvH : v ∈ V(S.H))
    {w₁ : (Graph.ofSimpleGraph G).Walk x u}
    (hw₁ : w₁.FollowsOrientation (coreGlobalOrientation hG hbridge heven S))
    {w₂ : (Graph.ofSimpleGraph G).Walk v y}
    (hw₂ : w₂.FollowsOrientation (coreGlobalOrientation hG hbridge heven S)) :
    (coreGlobalOrientation hG hbridge heven S).dist ⟨x, trivial⟩ ⟨y, trivial⟩ ≤
      w₁.length + S.oH.dist ⟨u, huH⟩ ⟨v, hvH⟩ + w₂.length := by
  let oG := coreGlobalOrientation hG hbridge heven S
  have hscG := coreGlobalOrientation_isStronglyConnected hG hbridge heven S
  have hd1 : oG.dist ⟨x, trivial⟩ ⟨u, trivial⟩ ≤ w₁.length :=
    (oG.dist_le_length_of_isStronglyConnected hscG (w₁.toOriented hw₁ trivial)).trans_eq
      (Graph.Walk.length_toOriented w₁ hw₁ trivial)
  have hd2 : oG.dist ⟨u, trivial⟩ ⟨v, trivial⟩ ≤ S.oH.dist ⟨u, huH⟩ ⟨v, hvH⟩ :=
    coreGlobalOrientation_dist_le_core hG hbridge heven S ⟨u, huH⟩ ⟨v, hvH⟩
  have hd3 : oG.dist ⟨v, trivial⟩ ⟨y, trivial⟩ ≤ w₂.length :=
    (oG.dist_le_length_of_isStronglyConnected hscG (w₂.toOriented hw₂ trivial)).trans_eq
      (Graph.Walk.length_toOriented w₂ hw₂ trivial)
  have htri1 := oG.dist_triangle_of_isStronglyConnected hscG ⟨x, trivial⟩ ⟨u, trivial⟩ ⟨y, trivial⟩
  have htri2 := oG.dist_triangle_of_isStronglyConnected hscG ⟨u, trivial⟩ ⟨v, trivial⟩ ⟨y, trivial⟩
  dsimp only [oG] at hd1 hd2 hd3 htri1 htri2 ⊢
  omega

/-- Lifting a uniform integer pairwise distance bound to `oG.diam ≤ D`. -/
lemma coreGlobalOrientation_diam_le_of_int_le [Finite V] (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) {p : V} (S : CoreState G p)
    {D : ℕ}
    (hdist : ∀ x y : V,
      ((coreGlobalOrientation hG hbridge heven S).dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤ D) :
    (coreGlobalOrientation hG hbridge heven S).diam ≤ D := by
  let oG := coreGlobalOrientation hG hbridge heven S
  have hscG := coreGlobalOrientation_isStronglyConnected hG hbridge heven S
  rw [Graph.Orientation.diam_le_iff_of_isStronglyConnected hscG]
  rintro ⟨x, -⟩ ⟨y, -⟩
  exact Int.ofNat_le.mp (hdist x y)

end GlobalJoiningHelpers

section OddCoreJoining

variable {V : Type*} {G : SimpleGraph V}

private lemma odd_aux_to_source [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p) (x : V) :
    let oG := coreGlobalOrientation hG hbridge heven S
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    ∃ u ∈ V(S.H), ∃ w : (Graph.ofSimpleGraph G).Walk x u, w.FollowsOrientation oG ∧
      ((u ∈ partX G p S.q ∧
        (((w.length : ℤ) - potential G p S.q u ≤ (r : ℤ) ^ 2 - (r + t + 1) - paramGamma t + 2) ∨
         ((w.length : ℤ) - potential G p S.q u ≤
            (r : ℤ) ^ 2 - (r + t + 1) - paramGamma t + (2 * r + 1) ∧
          (w.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t ∧
          G.dist S.q u = r + 1))) ∨
       (u ∈ partY G p S.q ∧
        (w.length : ℤ) - potential G p S.q u ≤ (r : ℤ) ^ 2 - (r + t + 1) - paramGamma t - 1)) := by
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  have hrad := radNat_eq hG
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam
  have hd_int : (G.diam : ℤ) = 2 * r + 1 := by
    exact_mod_cast (by dsimp only [r]; omega : G.diam = 2 * r + 1)
  have htr : t ≤ r := excessRad_le_halfDiam hG
  have hge7 : paramGamma t ≤ 2 * r - 7 :=
    (paramGamma_le_two_sub_seven t).trans (by dsimp only [r, t] at *; omega)
  have h2t7 : paramGamma t ≤ 2 * t - 7 := paramGamma_le_two_sub_seven t
  have hR_lt : r < radNat G := by dsimp only [r]; omega
  have hlam : G.diam ≤ radNat G + r := by dsimp only [r]; omega
  have hrt : radNat G + r - G.diam = t := by dsimp only [r, t]; omega
  by_cases hxH : x ∈ V(S.H)
  · refine ⟨x, hxH, .nil, Graph.Walk.followsOrientation_nil _, ?_⟩
    by_cases hxX : x ∈ partX G p S.q
    · left; refine ⟨hxX, ?_⟩
      have hw := attWeight_le_on_partX hG hxX
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q x)
        (zero_add _).le).1 hxX
      by_cases hw0 : attWeight G p S.q x = 0
      · right
        have hmx : attWeight G p S.q x ≤ boundA r - paramGamma t :=
          (core_vertex_tail_bounds_of_le (w := attWeight G p S.q x)
            (by dsimp only [r]; omega) hge7).1
        have hpA := paramGamma_le_boundA htr
        have hdq := halfDiam_add_one_le_dist_of_mem_partX hG S.hpq hxX
        rw [attWeight_of_mem_partX hxX] at hw0
        have hm1 : (attWeight G p S.q x : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have ht1 : (0 : ℤ) - potential G p S.q x ≤ (attWeight G p S.q x : ℤ) - t := by
          have hs := htail.1; rw [hodd] at hs; dsimp only [t]; omega
        refine ⟨by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
            odd_source_zeroX_le (r := r) (t := t) hm1 ht1,
          by simp only [Graph.Walk.length_nil, Nat.cast_zero]; dsimp only [r, t] at *; omega,
          by dsimp only [r] at *; omega⟩
      · left
        have hmF : attWeight G p S.q x ≤ boundF r - paramGamma t :=
          (core_vertex_tail_bounds_of_le (w := attWeight G p S.q x)
            (by dsimp only [r]; omega) hge7).2.1
        have hpF := paramGamma_le_boundF htr
        have hm1 : (attWeight G p S.q x : ℤ) ≤ (boundF r : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have ht1 : (0 : ℤ) - potential G p S.q x ≤ (attWeight G p S.q x : ℤ) - t := by
          have hs := htail.1; rw [hodd] at hs; dsimp only [t]; omega
        simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
          odd_source_posX_le (r := r) (t := t) hm1 ht1
    · have hxY : x ∈ partY G p S.q := notMem_partX_iff.mp hxX
      right; refine ⟨hxY, ?_⟩
      have hw := attWeight_le_on_partY hG hp hxY
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q x)
        (zero_add _).le).2 hxY
      have hmA : attWeight G p S.q x ≤ boundA r - paramGamma t :=
        (core_vertex_tail_bounds_of_le (w := attWeight G p S.q x) hw hge7).1
      have hpA := paramGamma_le_boundA htr
      have hm1 : (attWeight G p S.q x : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
        dsimp only [r, t] at *; omega
      have ht1 : (0 : ℤ) - potential G p S.q x ≤
          (attWeight G p S.q x : ℤ) - (2 * r + 1) - t - 1 := by
        have hs := htail.1; rw [hodd] at hs; dsimp only [r, t] at *; omega
      simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
        odd_source_Y_le (r := r) (t := t) hm1 ht1
  · have hxD : x ∈ V((Graph.ofSimpleGraph G).deleteVerts V(S.H)) := by
      simp [Graph.vertexSet_deleteVerts, hxH]
    let Comp := ((Graph.ofSimpleGraph G).deleteVerts V(S.H)).connectedComponentOf x hxD
    let K := Comp.1; have hK := Comp.2
    have hxK : x ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self hxD
    let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
    have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
    have hx_ord : Sum.inl x ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨x, hxK, rfl⟩
    let hagree := coreGlobalOrientation_agrees_comp hG hbridge heven S K hK
    rcases comp_and_attachments_subset_partX_or_partY S.hcross hK with hX | hY
    · have hecc := compAuxGraph_ecc_le_of_partX hG hbridge S.hpq heven S.hcross hK hX
      rw [hodd, Nat.add_sub_cancel] at hecc
      obtain ⟨-, q, hqc, _, hqA, -, -⟩ := lem_ambient_savings true hA hG
        (dist_le_diam_all hG) (exists_radNat_far_all hG) hecc hR_lt hlam hx_ord
      rw [hrt] at hqc hqA
      have hqd := (candValid_def ..).mp hqc
      have hqfo : q.FollowsOrientation (coreCompOrient hG hbridge heven S K hK) := by
        rw [coreCompOrient_odd_partX hG hbridge heven hodd S hK hX]; exact hqd.2.1
      rcases hqd.2.2 with hqz | ⟨s', _, _, _, hqF⟩
      · have hqz' : IsZeroReturn J (coreCompOrient hG hbridge heven S K hK) q := by
          rw [coreCompOrient_odd_partX hG hbridge heven hodd S hK hX]; exact hqz
        obtain ⟨u, huS, w, _, hwfo, hw0, hwlen⟩ :=
          restoreZeroReturnPath hG hbridge S.hpq heven S.hcross hK hagree hxK hqz'
        have huH : u ∈ V(S.H) := (mem_compAttachments_iff.mp huS).1
        have huX : u ∈ partX G p S.q := hX (Or.inr huS)
        have hpA := paramGamma_le_boundA htr
        have hm1 : (q.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q.length)
          (by omega)).1 huX
        have ht1 : (w.length : ℤ) - potential G p S.q u ≤ (q.length : ℤ) - t := by
          have hs := htail.1; rw [hodd] at hs; dsimp only [t]; omega
        have hdq := halfDiam_add_one_le_dist_of_mem_partX hG S.hpq huX
        rw [attWeight_of_mem_partX huX] at hw0
        refine ⟨u, huH, w, hwfo, Or.inl ⟨huX, Or.inr ⟨odd_source_zeroX_le (r := r) (t := t)
          hm1 ht1, by dsimp only [r, t] at *; omega, by dsimp only [r] at *; omega⟩⟩⟩
      · obtain ⟨u, huS, w, _, hwfo, hwlen, -⟩ :=
          restoreReturnPath hG hbridge S.hpq heven S.hcross hK hagree hxK hqd.1 hqfo
        have huH : u ∈ V(S.H) := (mem_compAttachments_iff.mp huS).1
        have huX : u ∈ partX G p S.q := hX (Or.inr huS)
        have hm1 : (q.length : ℤ) ≤ (boundF r : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q.length)
          hwlen.le).1 huX
        have ht1 : (w.length : ℤ) - potential G p S.q u ≤ (q.length : ℤ) - t := by
          have hs := htail.1; rw [hodd] at hs; dsimp only [t]; omega
        exact ⟨u, huH, w, hwfo, Or.inl ⟨huX, Or.inl (odd_source_posX_le (r := r) (t := t) hm1 ht1)⟩⟩
    · have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
      obtain ⟨⟨p_in, hp_p, hp_fo, -, hp_A, -⟩, -⟩ := lem_ambient_savings false hA hG
        (dist_le_diam_all hG) (exists_radNat_far_all hG) hecc hR_lt hlam hx_ord
      rw [hrt] at hp_A
      have hp_fo' : p_in.reverse.FollowsOrientation
          (coreCompOrient hG hbridge heven S K hK) := by
        rw [coreCompOrient_odd_partY hG hbridge heven hodd S hK hY]
        exact (Graph.Walk.followsOrientation_reverse p_in).mpr hp_fo
      obtain ⟨u, huS, w, _, hwfo, hwlen, -⟩ :=
        restoreReturnPath hG hbridge S.hpq heven S.hcross hK hagree hxK
          ((Graph.Walk.isPath_reverse p_in).mpr hp_p) hp_fo'
      rw [Graph.Walk.length_reverse] at hwlen
      have huH : u ∈ V(S.H) := (mem_compAttachments_iff.mp huS).1
      have huY : u ∈ partY G p S.q := hY (Or.inr huS)
      have hpA := paramGamma_le_boundA htr
      have hm1 : (p_in.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
        dsimp only [r, t] at *; omega
      have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := p_in.length)
        hwlen.le).2 huY
      have ht1 : (w.length : ℤ) - potential G p S.q u ≤
          (p_in.length : ℤ) - (2 * r + 1) - t - 1 := by
        have hs := htail.1; rw [hodd] at hs; dsimp only [r, t] at *; omega
      exact ⟨u, huH, w, hwfo, Or.inr ⟨huY, odd_source_Y_le (r := r) (t := t) hm1 ht1⟩⟩

private lemma odd_aux_to_target [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p) (y : V) :
    let oG := coreGlobalOrientation hG hbridge heven S
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    let δ := coreSaving hG hbridge heven hp S
    ∃ v ∈ V(S.H), ∃ w : (Graph.ofSimpleGraph G).Walk v y, w.FollowsOrientation oG ∧
      ((v ∈ partX G p S.q ∧
        (w.length : ℤ) + potential G p S.q v ≤ (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t) ∨
       (v ∈ partY G p S.q ∧
        (((w.length : ℤ) + potential G p S.q v ≤ (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + 2) ∨
         ((w.length : ℤ) + potential G p S.q v ≤
            (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + (2 * r + 1) ∧
          (w.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t ∧
          G.dist p v = t + 1 ∧ v ≠ S.Q.getVert (t + 1)) ∨
         ((w.length : ℤ) + potential G p S.q v ≤
            (r : ℤ) ^ 2 + (r + t + 1) - δ + (2 * r + 1) ∧
          (w.length : ℤ) ≤ (boundA r : ℤ) - δ ∧
          G.dist p v = t + 1 ∧ v = S.Q.getVert (t + 1))))) := by
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  let δ := coreSaving hG hbridge heven hp S
  have hrad := radNat_eq hG
  have hd_int : (G.diam : ℤ) = 2 * r + 1 := by
    have := eq_two_mul_halfDiam_add_diamParity G.diam
    exact_mod_cast (by dsimp only [r]; omega : G.diam = 2 * r + 1)
  have htr : t ≤ r := excessRad_le_halfDiam hG
  have hge7 : paramGamma t ≤ 2 * r - 7 :=
    (paramGamma_le_two_sub_seven t).trans (by dsimp only [r, t] at *; omega)
  have h2t7 : paramGamma t ≤ 2 * t - 7 := paramGamma_le_two_sub_seven t
  have h2t7_F : 2 * t - 7 ≤ boundF r := by
    have := (core_vertex_tail_bounds (w := 0) (R := r) (Nat.zero_le _)).2.2.1
    dsimp only [r, t] at *; omega
  have h2t7_bd : 2 * t - 7 ≤ boundA r := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have : t = 0 := by dsimp only [r, t] at *; omega
      simp [this]
    · exact h2t7_F.trans (boundF_le_boundA hr)
  have hγF : paramGamma t ≤ boundF r := paramGamma_le_boundF htr
  have hγA : paramGamma t ≤ boundA r := paramGamma_le_boundA htr
  have hR_lt : r < radNat G := by dsimp only [r]; omega
  have hlam : G.diam ≤ radNat G + r := by dsimp only [r]; omega
  have hrt : radNat G + r - G.diam = t := by dsimp only [r, t]; omega
  have hc_eq : critIdx G.diam (radNat G) = t := by rw [critIdx_def, hodd]; dsimp only [t]; omega
  by_cases hyH : y ∈ V(S.H)
  · refine ⟨y, hyH, .nil, Graph.Walk.followsOrientation_nil _, ?_⟩
    by_cases hyX : y ∈ partX G p S.q
    · left
      have hw := attWeight_le_on_partX hG hyX
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q y)
        (zero_add _).le).1 hyX
      have hmA : attWeight G p S.q y ≤ boundA r - paramGamma t :=
        (core_vertex_tail_bounds_of_le (w := attWeight G p S.q y)
          (by dsimp only [r]; omega) hge7).1
      have hpA := paramGamma_le_boundA htr
      have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
        dsimp only [r, t] at *; omega
      have ht1 : (0 : ℤ) + potential G p S.q y ≤ (attWeight G p S.q y : ℤ) + t + 1 := by
        have hs := htail.2; rw [hodd] at hs; dsimp only [t]; omega
      exact ⟨hyX, by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
        odd_target_X_le (r := r) (t := t) hm1 ht1⟩
    · have hyY : y ∈ partY G p S.q := notMem_partX_iff.mp hyX
      right; refine ⟨hyY, ?_⟩
      have hw := attWeight_le_on_partY hG hp hyY
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q y)
        (zero_add _).le).2 hyY
      by_cases hw0 : attWeight G p S.q y = 0
      · have hdp : G.dist p y = t + 1 := by
          have := critIdx_add_one_le_dist_of_mem_partY hG heven S.hpq hyY
          rw [attWeight_of_mem_partY hyY, hodd] at hw0
          rw [hc_eq] at this; dsimp only [t] at *; omega
        by_cases hyt : y = S.Q.getVert (t + 1)
        · right; right
          have hδA : δ ≤ boundA r := coreSaving_le_boundA hG hbridge heven hp S
          have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundA r : ℤ) - δ := by
            dsimp only [r, δ] at *; omega
          have ht1 : (0 : ℤ) + potential G p S.q y ≤
              (attWeight G p S.q y : ℤ) + (2 * r + 1) + t + 1 := by
            have hs := htail.2; rw [hodd] at hs; dsimp only [r, t] at *; omega
          refine ⟨by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
              odd_target_zeroY_le (r := r) (t := t) hm1 ht1,
            by simp only [Graph.Walk.length_nil, Nat.cast_zero]; dsimp only [r, δ] at *; omega,
            hdp, hyt⟩
        · right; left
          have hmA : attWeight G p S.q y ≤ boundA r - paramGamma t :=
            (core_vertex_tail_bounds_of_le (w := attWeight G p S.q y) hw hge7).1
          have hpA := paramGamma_le_boundA htr
          have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
            dsimp only [r, t] at *; omega
          have ht1 : (0 : ℤ) + potential G p S.q y ≤
              (attWeight G p S.q y : ℤ) + (2 * r + 1) + t + 1 := by
            have hs := htail.2; rw [hodd] at hs; dsimp only [r, t] at *; omega
          refine ⟨by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
              odd_target_zeroY_le (r := r) (t := t) hm1 ht1,
            by simp only [Graph.Walk.length_nil, Nat.cast_zero]; dsimp only [r, t] at *; omega,
            hdp, hyt⟩
      · left
        have hmF : attWeight G p S.q y ≤ boundF r - paramGamma t :=
          (core_vertex_tail_bounds_of_le (w := attWeight G p S.q y) hw hge7).2.1
        have hpF := paramGamma_le_boundF htr
        have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundF r : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have ht1 : (0 : ℤ) + potential G p S.q y ≤
            (attWeight G p S.q y : ℤ) + (2 * r + 1) + t + 1 := by
          have hs := htail.2; rw [hodd] at hs; dsimp only [r, t] at *; omega
        simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
          odd_target_posY_le (r := r) (t := t) hm1 ht1
  · have hyD : y ∈ V((Graph.ofSimpleGraph G).deleteVerts V(S.H)) := by
      simp [Graph.vertexSet_deleteVerts, hyH]
    let Comp := ((Graph.ofSimpleGraph G).deleteVerts V(S.H)).connectedComponentOf y hyD
    let K := Comp.1; have hK := Comp.2
    have hyK : y ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self hyD
    let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
    have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
    have hy_ord : Sum.inl y ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨y, hyK, rfl⟩
    let hagree := coreGlobalOrientation_agrees_comp hG hbridge heven S K hK
    rcases comp_and_attachments_subset_partX_or_partY S.hcross hK with hX | hY
    · have hecc := compAuxGraph_ecc_le_of_partX hG hbridge S.hpq heven S.hcross hK hX
      rw [hodd, Nat.add_sub_cancel] at hecc
      obtain ⟨⟨p_in, hp_p, hp_fo, -, hp_A, -⟩, -⟩ := lem_ambient_savings true hA hG
        (dist_le_diam_all hG) (exists_radNat_far_all hG) hecc hR_lt hlam hy_ord
      rw [hrt] at hp_A
      have hp_fo' : p_in.FollowsOrientation (coreCompOrient hG hbridge heven S K hK) := by
        rw [coreCompOrient_odd_partX hG hbridge heven hodd S hK hX]; exact hp_fo
      obtain ⟨v, hvS, w, _, hwfo, hwlen, -⟩ :=
        restoreInputPath hG hbridge S.hpq heven S.hcross hK hagree hyK hp_p hp_fo'
      have hvH : v ∈ V(S.H) := (mem_compAttachments_iff.mp hvS).1
      have hvX : v ∈ partX G p S.q := hX (Or.inr hvS)
      have hpA := paramGamma_le_boundA htr
      have hm1 : (p_in.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
        dsimp only [r, t] at *; omega
      have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := p_in.length)
        hwlen.le).1 hvX
      have ht1 : (w.length : ℤ) + potential G p S.q v ≤ (p_in.length : ℤ) + t + 1 := by
        have hs := htail.2; rw [hodd] at hs; dsimp only [t]; omega
      exact ⟨v, hvH, w, hwfo, Or.inl ⟨hvX, odd_target_X_le (r := r) (t := t) hm1 ht1⟩⟩
    · let q_sel := oddSelectedYReturn hG hbridge heven hodd hp S hK hY hyK
      obtain ⟨-, -, hqA⟩ := oddSelectedYReturn_spec hG hbridge heven hodd hp S hK hY hyK
      obtain ⟨hvS, w, _, hwfo, hwlen, hcase⟩ :=
        oddSelectedYAtt_spec hG hbridge heven hodd hp S hK hY hyK
      let v := oddSelectedYAtt hG hbridge heven hodd hp S hK hY hyK
      have hvH : v ∈ V(S.H) := (mem_compAttachments_iff.mp hvS).1
      have hvY : v ∈ partY G p S.q := hY (Or.inr hvS)
      have hpA := paramGamma_le_boundA htr
      rcases hcase with ⟨hw0, _⟩ | hqF
      · have hdp : G.dist p v = t + 1 := by
          have := critIdx_add_one_le_dist_of_mem_partY hG heven S.hpq hvY
          rw [attWeight_of_mem_partY hvY, hodd] at hw0; rw [hc_eq] at this
          dsimp only [t, v] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q_sel.length)
          hwlen.le).2 hvY
        have hq_bd : q_sel.length ≤ boundA r := hqA.trans (Nat.sub_le _ _)
        have ht1 : (w.length : ℤ) + potential G p S.q v ≤
            (q_sel.length : ℤ) + (2 * r + 1) + t + 1 := by
          have hs := htail.2; rw [hodd] at hs
          dsimp only [r, t, q_sel, v] at *; omega
        by_cases hvt : v = S.Q.getVert (t + 1)
        · have hδ_le : δ ≤ boundA r - q_sel.length := by
            refine coreSaving_le_of_mem hG hbridge heven hp S ?_
            rw [coreSavingSet_odd_eq hG hbridge heven hodd hp S]
            exact Or.inr ⟨K, hK, hY, y, hyK, hvt, rfl⟩
          have hm1 : (q_sel.length : ℤ) ≤ (boundA r : ℤ) - δ := by
            dsimp only [r, δ, q_sel] at *; omega
          exact ⟨v, hvH, w, hwfo, Or.inr ⟨hvY, Or.inr (Or.inr
            ⟨odd_target_zeroY_le (r := r) (t := t) hm1 ht1,
              by dsimp only [r, δ, q_sel] at *; omega, hdp, hvt⟩)⟩⟩
        · have hm1 : (q_sel.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
            dsimp only [r, t, q_sel] at *; omega
          exact ⟨v, hvH, w, hwfo, Or.inr ⟨hvY, Or.inr (Or.inl
            ⟨odd_target_zeroY_le (r := r) (t := t) hm1 ht1,
              by dsimp only [r, t, q_sel] at *; omega, hdp, hvt⟩)⟩⟩
      · have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q_sel.length)
          hwlen.le).2 hvY
        have hm1 : (q_sel.length : ℤ) ≤ (boundF r : ℤ) - paramGamma t := by
          dsimp only [r, t, q_sel] at *; omega
        have ht1 : (w.length : ℤ) + potential G p S.q v ≤
            (q_sel.length : ℤ) + (2 * r + 1) + t + 1 := by
          have hs := htail.2; rw [hodd] at hs
          dsimp only [r, t, q_sel, v] at *; omega
        exact ⟨v, hvH, w, hwfo, Or.inr ⟨hvY, Or.inl (odd_target_posY_le (r := r) (t := t) hm1 ht1)⟩⟩

/-- Parameterized odd-diameter pairwise distance bound for any `CoreState`: every pair `(x, y)`
satisfies either the noncritical bound `L + T + 4 - 2γ` or the critical-pair decomposition through
`(Q_t, Q_{t+1})` with outside lengths `≤ A_r - γ` and `≤ A_r - δ`. -/
theorem odd_core_pair_bound [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hodd : diamParity G.diam = 1) {p : V} (hp : p ∈ G.center) (S : CoreState G p) (T : ℕ)
    (hH_gen : ∀ u v : V(S.H),
      (S.oH.dist u v : ℤ) ≤ potential G p S.q v.1 - potential G p S.q u.1 + (G.diam : ℤ) + T)
    (hH_src : ∀ {u : V(S.H)}, u.1 ∈ partX G p S.q → G.dist S.q u.1 = halfDiam G.diam + 1 →
      ∀ v : V(S.H), (S.oH.dist u v : ℤ) ≤
        potential G p S.q v.1 - potential G p S.q u.1 + (T + 1))
    (hH_tgt : ∀ (u : V(S.H)) {v : V(S.H)}, v.1 ∈ partY G p S.q →
      G.dist p v.1 = excessRad G.diam (radNat G) + 1 →
      (S.oH.dist u v : ℤ) ≤ potential G p S.q v.1 - potential G p S.q u.1 + T)
    (hH_both : ∀ {u v : V(S.H)}, u.1 ∈ partX G p S.q → G.dist S.q u.1 = halfDiam G.diam + 1 →
      v.1 ∈ partY G p S.q → G.dist p v.1 = excessRad G.diam (radNat G) + 1 →
      (u.1, v.1) ≠ (S.Q.getVert (excessRad G.diam (radNat G)),
        S.Q.getVert (excessRad G.diam (radNat G) + 1)) → S.oH.dist u v ≤ T + 1)
    (x y : V) :
    let oG := coreGlobalOrientation hG hbridge heven S
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    let δ := coreSaving hG hbridge heven hp S
    (oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
      (quadBound G.diam : ℤ) + T + 4 - 2 * paramGamma t ∨
    ∃ (u v : V(S.H)) (lSrc lTgt : ℕ),
      u.1 = S.Q.getVert t ∧ v.1 = S.Q.getVert (t + 1) ∧
      oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ ≤ lSrc + S.oH.dist u v + lTgt ∧
      (lSrc : ℤ) ≤ (boundA r : ℤ) - paramGamma t ∧
      (lTgt : ℤ) ≤ (boundA r : ℤ) - δ := by
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  let δ := coreSaving hG hbridge heven hp S
  have hd_eq : G.diam = 2 * r + 1 := by
    have := eq_two_mul_halfDiam_add_diamParity G.diam; dsimp only [r]; omega
  have hγδ : paramGamma t ≤ δ :=
    (paramGamma_le_paramBeta t).trans (coreSaving_ge_paramBeta hG hbridge heven hp S)
  obtain ⟨u, huH, w₁, hw₁, hsrc⟩ := odd_aux_to_source hG hbridge heven hodd hp S x
  obtain ⟨v, hvH, w₂, hw₂, htgt⟩ := odd_aux_to_target hG hbridge heven hodd hp S y
  have hjoin_nat := coreGlobalOrientation_dist_join hG hbridge heven S huH hvH hw₁ hw₂
  have hjoin : (oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
      w₁.length + S.oH.dist ⟨u, huH⟩ ⟨v, hvH⟩ + w₂.length := by
    exact_mod_cast hjoin_nat
  have hgen : (S.oH.dist ⟨u, huH⟩ ⟨v, hvH⟩ : ℤ) ≤
      potential G p S.q v - potential G p S.q u + (2 * (r : ℤ) + 1 + T) := by
    have h1 := hH_gen ⟨u, huH⟩ ⟨v, hvH⟩
    rw [hd_eq] at h1; dsimp only [r] at *; omega
  have hl_eq : quadBound G.diam = quadBound (2 * r + 1) := by rw [hd_eq]
  rcases hsrc with ⟨huX, hposX | ⟨hzeroX, hw₁A, hbu⟩⟩ | ⟨huY, hY⟩
  · left
    rcases htgt with ⟨_, hX⟩ | ⟨hvY, hposY | ⟨hzeroY, _, hdp, _⟩ | ⟨hzeroY, _, hdp, _⟩⟩
    · have hX' : (w₂.length : ℤ) + potential G p S.q v ≤
          (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + 2 := by dsimp only [r, t] at *; omega
      have := odd_join_no_zero (r := r) (t := t) (T := T) hposX hX' hgen
      dsimp only [oG, r, t] at *; omega
    · have := odd_join_no_zero (r := r) (t := t) (T := T) hposX hposY hgen
      dsimp only [oG, r, t] at *; omega
    · have ht := hH_tgt ⟨u, huH⟩ (v := ⟨v, hvH⟩) hvY hdp
      have := odd_join_zeroY_only (r := r) (t := t) (T := T) hposX hzeroY ht
      dsimp only [oG, r, t] at *; omega
    · have ht := hH_tgt ⟨u, huH⟩ (v := ⟨v, hvH⟩) hvY hdp
      have hzY' : (w₂.length : ℤ) + potential G p S.q v ≤
          (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + (2 * r + 1) := by
        dsimp only [r, t, δ] at *; omega
      have := odd_join_zeroY_only (r := r) (t := t) (T := T) hposX hzY' ht
      dsimp only [oG, r, t] at *; omega
  · rcases htgt with ⟨_, hX⟩ | ⟨hvY, hposY | ⟨_, hw₂A, hdp, hne_v⟩ | ⟨_, hw₂A, hdp, hvt⟩⟩
    · left
      have hs := hH_src (u := ⟨u, huH⟩) huX hbu ⟨v, hvH⟩
      have hX' : (w₂.length : ℤ) + potential G p S.q v ≤
          (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + 2 := by dsimp only [r, t] at *; omega
      have := odd_join_zeroX_only (r := r) (t := t) (T := T) hzeroX hX' hs
      dsimp only [oG, r, t] at *; omega
    · left
      have hs := hH_src (u := ⟨u, huH⟩) huX hbu ⟨v, hvH⟩
      have := odd_join_zeroX_only (r := r) (t := t) (T := T) hzeroX hposY hs
      dsimp only [oG, r, t] at *; omega
    · left
      have hne : (u, v) ≠ (S.Q.getVert t, S.Q.getVert (t + 1)) := fun h ↦
        hne_v (congrArg Prod.snd h)
      have hbt := hH_both (u := ⟨u, huH⟩) (v := ⟨v, hvH⟩) huX hbu hvY hdp hne
      have := odd_join_double_zero_noncrit (r := r) (t := t) (T := T) hw₁A hw₂A hbt
      dsimp only [oG, r, t] at *; omega
    · by_cases hut : u = S.Q.getVert t
      · right; exact ⟨⟨u, huH⟩, ⟨v, hvH⟩, w₁.length, w₂.length, hut, hvt, hjoin_nat, hw₁A, hw₂A⟩
      · left
        have hne : (u, v) ≠ (S.Q.getVert t, S.Q.getVert (t + 1)) := fun h ↦
          hut (congrArg Prod.fst h)
        have hbt := hH_both (u := ⟨u, huH⟩) (v := ⟨v, hvH⟩) huX hbu hvY hdp hne
        have hw₂A' : (w₂.length : ℤ) ≤ (boundA r : ℤ) - paramGamma t := by
          dsimp only [r, t, δ] at *; omega
        have := odd_join_double_zero_noncrit (r := r) (t := t) (T := T) hw₁A hw₂A' hbt
        dsimp only [oG, r, t] at *; omega
  · left
    have hY' : (w₁.length : ℤ) - potential G p S.q u ≤
        (r : ℤ) ^ 2 - (r + t + 1) - paramGamma t + 2 := by dsimp only [r, t] at *; omega
    rcases htgt with ⟨_, hX⟩ | ⟨hvY, hposY | ⟨hzeroY, _, hdp, _⟩ | ⟨hzeroY, _, hdp, _⟩⟩
    · have hX' : (w₂.length : ℤ) + potential G p S.q v ≤
          (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + 2 := by dsimp only [r, t] at *; omega
      have := odd_join_no_zero (r := r) (t := t) (T := T) hY' hX' hgen
      dsimp only [oG, r, t] at *; omega
    · have := odd_join_no_zero (r := r) (t := t) (T := T) hY' hposY hgen
      dsimp only [oG, r, t] at *; omega
    · have ht := hH_tgt ⟨u, huH⟩ (v := ⟨v, hvH⟩) hvY hdp
      have := odd_join_zeroY_only (r := r) (t := t) (T := T) hY' hzeroY ht
      dsimp only [oG, r, t] at *; omega
    · have ht := hH_tgt ⟨u, huH⟩ (v := ⟨v, hvH⟩) hvY hdp
      have hzY' : (w₂.length : ℤ) + potential G p S.q v ≤
          (r : ℤ) ^ 2 + (r + t + 1) - paramGamma t + (2 * r + 1) := by
        dsimp only [r, t, δ] at *; omega
      have := odd_join_zeroY_only (r := r) (t := t) (T := T) hY' hzY' ht
      dsimp only [oG, r, t] at *; omega

end OddCoreJoining

section EvenCoreJoining

variable {V : Type*} {G : SimpleGraph V}

private lemma even_aux_to_source [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (heven0 : diamParity G.diam = 0) (ht1 : 1 ≤ excessRad G.diam (radNat G))
    (h3 : 3 ≤ G.diam) {p : V} (hp : p ∈ G.center) (S : CoreState G p) (x : V) :
    let oG := coreGlobalOrientation hG hbridge heven S
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    let δ := coreSaving hG hbridge heven hp S
    ∃ u ∈ V(S.H), ∃ w : (Graph.ofSimpleGraph G).Walk x u, w.FollowsOrientation oG ∧
      ((u ∈ partX G p S.q ∧
        (((w.length : ℤ) - potential G p S.q u ≤
            (r : ℤ) ^ 2 - 3 * r - t + 4 - paramGamma t) ∨
         ((w.length : ℤ) - potential G p S.q u ≤
            (r : ℤ) ^ 2 - r - t + 1 - paramGamma t ∧
          (w.length : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t ∧
          G.dist S.q u = r + 1))) ∨
       (u ∈ partY G p S.q ∧
        (w.length : ℤ) - potential G p S.q u ≤ (r : ℤ) ^ 2 - r - t + 1 - δ)) := by
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  let δ := coreSaving hG hbridge heven hp S
  have hrad := radNat_eq hG
  have hd_int : (G.diam : ℤ) = 2 * r := by
    have := eq_two_mul_halfDiam_add_diamParity G.diam
    exact_mod_cast (by dsimp only [r]; omega : G.diam = 2 * r)
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have htr : t ≤ r := excessRad_le_halfDiam hG
  have hge_pred := paramGamma_le_two_mul_pred_sub_seven htr
  have hge_y := paramBeta_le_two_mul_sub_seven htr
  have hR_lt : r < radNat G := by dsimp only [r]; omega
  have hlam : G.diam ≤ radNat G + r := by dsimp only [r]; omega
  have hrt : radNat G + r - G.diam = t := by dsimp only [r, t]; omega
  have hR_pred_lt : r - 1 < radNat G := by dsimp only [r]; omega
  have hlam_pred : G.diam ≤ radNat G + (r - 1) := by dsimp only [r]; omega
  have hrt_pred : radNat G + (r - 1) - G.diam = t - 1 := by dsimp only [r, t]; omega
  by_cases hxH : x ∈ V(S.H)
  · refine ⟨x, hxH, .nil, Graph.Walk.followsOrientation_nil _, ?_⟩
    by_cases hxX : x ∈ partX G p S.q
    · left; refine ⟨hxX, ?_⟩
      have hw := attWeight_le_on_partX hG hxX
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q x)
        (zero_add _).le).1 hxX
      have hcb := core_vertex_tail_bounds_of_le (R := r - 1) (g := paramGamma t)
        (by dsimp only [r]; omega : attWeight G p S.q x ≤ r - 1) hge_pred
      have hpA := paramGamma_le_boundA_pred htr
      have hpF := paramGamma_le_boundF_pred htr
      by_cases hw0 : attWeight G p S.q x = 0
      · right
        have hdq := halfDiam_add_one_le_dist_of_mem_partX hG S.hpq hxX
        rw [attWeight_of_mem_partX hxX] at hw0
        have hm1 : (attWeight G p S.q x : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have ht1 : (0 : ℤ) - potential G p S.q x ≤ (attWeight G p S.q x : ℤ) - t + 1 := by
          have hs := htail.1; rw [heven0] at hs; dsimp only [t]; omega
        refine ⟨by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
            even_source_zeroX_le (r := r) (t := t) hm1 ht1,
          by simp only [Graph.Walk.length_nil, Nat.cast_zero]; dsimp only [r, t] at *; omega,
          by dsimp only [r] at *; omega⟩
      · left
        have hm1 : (attWeight G p S.q x : ℤ) ≤ (boundF (r - 1) : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have ht1 : (0 : ℤ) - potential G p S.q x ≤ (attWeight G p S.q x : ℤ) - t + 1 := by
          have hs := htail.1; rw [heven0] at hs; dsimp only [t]; omega
        simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
          even_source_posX_le (r := r) (t := t) (by dsimp only [r]; omega) hm1 ht1
    · have hxY : x ∈ partY G p S.q := notMem_partX_iff.mp hxX
      right; refine ⟨hxY, ?_⟩
      have hw := attWeight_le_on_partY hG hp hxY
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q x)
        (zero_add _).le).2 hxY
      have hδ_le : δ ≤ boundA r - attWeight G p S.q x := by
        refine coreSaving_le_of_mem hG hbridge heven hp S ?_
        rw [coreSavingSet_even_eq hG hbridge heven heven0 hp S]
        exact Or.inl (Or.inr ⟨x, hxH, hxY, Or.inl rfl⟩)
      have hwA := (core_vertex_tail_bounds hw).1
      have hm1 : (attWeight G p S.q x : ℤ) ≤ (boundA r : ℤ) - δ := by
        dsimp only [r, δ] at *; omega
      have ht1 : (0 : ℤ) - potential G p S.q x ≤
          (attWeight G p S.q x : ℤ) - 2 * r - t + 1 := by
        have hs := htail.1; rw [heven0] at hs; dsimp only [r, t] at *; omega
      simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
        even_source_Y_le (r := r) (t := t) (b₀ := δ) hm1 ht1
  · have hxD : x ∈ V((Graph.ofSimpleGraph G).deleteVerts V(S.H)) := by
      simp [Graph.vertexSet_deleteVerts, hxH]
    let Comp := ((Graph.ofSimpleGraph G).deleteVerts V(S.H)).connectedComponentOf x hxD
    let K := Comp.1; have hK := Comp.2
    have hxK : x ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self hxD
    let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
    have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
    have hx_ord : Sum.inl x ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨x, hxK, rfl⟩
    let hagree := coreGlobalOrientation_agrees_comp hG hbridge heven S K hK
    rcases comp_and_attachments_subset_partX_or_partY S.hcross hK with hX | hY
    · have hecc := compAuxGraph_ecc_le_of_partX hG hbridge S.hpq heven S.hcross hK hX
      rw [heven0, add_zero] at hecc
      have hstep := lem_independent_root_step hA hG (dist_le_diam_all hG)
        (exists_radNat_far_all hG) hecc hR_pred_lt hlam_pred hx_ord
      dsimp only at hstep
      have hg_eq : 2 * (radNat G + (r - 1) - G.diam) - 9 = paramGamma t := by
        rw [paramGamma_def, hrt_pred]; dsimp only [t] at *; omega
      rw [hg_eq] at hstep
      set q_ret := indepSelectedReturn J (r - 1) (paramGamma t) hx_ord
      have hqd := (candValid_def ..).mp hstep.2.1
      have hqfo : q_ret.FollowsOrientation (coreCompOrient hG hbridge heven S K hK) := by
        rw [coreCompOrient_even_partX hG hbridge heven heven0 S hK hX]; exact hqd.2.1
      have hpA := paramGamma_le_boundA_pred htr
      rcases hqd.2.2 with hqz | ⟨s', _, _, _, hqF⟩
      · have hqz' : IsZeroReturn J (coreCompOrient hG hbridge heven S K hK) q_ret := by
          rw [coreCompOrient_even_partX hG hbridge heven heven0 S hK hX]; exact hqz
        obtain ⟨u, huS, w, _, hwfo, hw0, hwlen⟩ :=
          restoreZeroReturnPath hG hbridge S.hpq heven S.hcross hK hagree hxK hqz'
        have huH : u ∈ V(S.H) := (mem_compAttachments_iff.mp huS).1
        have huX : u ∈ partX G p S.q := hX (Or.inr huS)
        have hqA := hstep.2.2.2.1
        have hm1 : (q_ret.length : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q_ret.length)
          (by omega)).1 huX
        have ht1 : (w.length : ℤ) - potential G p S.q u ≤ (q_ret.length : ℤ) - t + 1 := by
          have hs := htail.1; rw [heven0] at hs; dsimp only [t]; omega
        have hdq := halfDiam_add_one_le_dist_of_mem_partX hG S.hpq huX
        rw [attWeight_of_mem_partX huX] at hw0
        refine ⟨u, huH, w, hwfo, Or.inl ⟨huX, Or.inr ⟨even_source_zeroX_le (r := r) (t := t)
          hm1 ht1, by dsimp only [r, t] at *; omega, by dsimp only [r] at *; omega⟩⟩⟩
      · obtain ⟨u, huS, w, _, hwfo, hwlen, -⟩ :=
          restoreReturnPath hG hbridge S.hpq heven S.hcross hK hagree hxK hqd.1 hqfo
        have huH : u ∈ V(S.H) := (mem_compAttachments_iff.mp huS).1
        have huX : u ∈ partX G p S.q := hX (Or.inr huS)
        have hm1 : (q_ret.length : ℤ) ≤ (boundF (r - 1) : ℤ) - paramGamma t := by
          dsimp only [r, t] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q_ret.length)
          hwlen.le).1 huX
        have ht1 : (w.length : ℤ) - potential G p S.q u ≤ (q_ret.length : ℤ) - t + 1 := by
          have hs := htail.1; rw [heven0] at hs; dsimp only [t]; omega
        exact ⟨u, huH, w, hwfo, Or.inl ⟨huX, Or.inl
          (even_source_posX_le (r := r) (t := t) (by dsimp only [r]; omega) hm1 ht1)⟩⟩
    · have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
      have hstep := lem_independent_root_step hA hG (dist_le_diam_all hG)
        (exists_radNat_far_all hG) hecc hR_lt hlam hx_ord
      dsimp only at hstep
      have hg_eq : 2 * (radNat G + r - G.diam) - 9 = paramBeta t := by
        rw [paramBeta_def, hrt]
      rw [hg_eq] at hstep
      set p_in := indepSelectedInput J r (paramBeta t) hx_ord
      have hp_fo' : p_in.reverse.FollowsOrientation
          (coreCompOrient hG hbridge heven S K hK) := by
        rw [coreCompOrient_even_partY hG hbridge heven heven0 S hK hY]
        exact (Graph.Walk.followsOrientation_reverse p_in).mpr hstep.1.2.1
      obtain ⟨u, huS, w, _, hwfo, hwlen, -⟩ :=
        restoreReturnPath hG hbridge S.hpq heven S.hcross hK hagree hxK
          ((Graph.Walk.isPath_reverse p_in).mpr hstep.1.1) hp_fo'
      rw [Graph.Walk.length_reverse] at hwlen
      have huH : u ∈ V(S.H) := (mem_compAttachments_iff.mp huS).1
      have huY : u ∈ partY G p S.q := hY (Or.inr huS)
      have hδ_le : δ ≤ boundA r - p_in.length := by
        refine coreSaving_le_of_mem hG hbridge heven hp S ?_
        rw [coreSavingSet_even_eq hG hbridge heven heven0 hp S]
        exact Or.inr ⟨K, hK, hY, x, hxK, Or.inl rfl⟩
      have hp_bd : p_in.length ≤ boundA r := hstep.1.2.2.2.1.trans (Nat.sub_le _ _)
      have hm1 : (p_in.length : ℤ) ≤ (boundA r : ℤ) - δ := by
        dsimp only [r, δ] at *; omega
      have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := p_in.length)
        hwlen.le).2 huY
      have ht1 : (w.length : ℤ) - potential G p S.q u ≤ (p_in.length : ℤ) - 2 * r - t + 1 := by
        have hs := htail.1; rw [heven0] at hs; dsimp only [r, t] at *; omega
      exact ⟨u, huH, w, hwfo, Or.inr ⟨huY, even_source_Y_le (r := r) (t := t) (b₀ := δ) hm1 ht1⟩⟩

private lemma even_aux_to_target [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (heven0 : diamParity G.diam = 0) (ht1 : 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) (S : CoreState G p) (y : V) :
    let oG := coreGlobalOrientation hG hbridge heven S
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    let δ := coreSaving hG hbridge heven hp S
    ∃ v ∈ V(S.H), ∃ w : (Graph.ofSimpleGraph G).Walk v y, w.FollowsOrientation oG ∧
      ((v ∈ partX G p S.q ∧
        (w.length : ℤ) + potential G p S.q v ≤ (r : ℤ) ^ 2 - r + t - 1 - paramGamma t) ∨
       (v ∈ partY G p S.q ∧
        (((w.length : ℤ) + potential G p S.q v ≤ (r : ℤ) ^ 2 + r + t + 1 - δ) ∨
         ((w.length : ℤ) + potential G p S.q v ≤ (r : ℤ) ^ 2 + 3 * r + t - δ ∧
          (w.length : ℤ) ≤ (boundA r : ℤ) - δ ∧
          G.dist p v = critIdx G.diam (radNat G) + 1)))) := by
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  let δ := coreSaving hG hbridge heven hp S
  have hrad := radNat_eq hG
  have hd_int : (G.diam : ℤ) = 2 * r := by
    have := eq_two_mul_halfDiam_add_diamParity G.diam
    exact_mod_cast (by dsimp only [r]; omega : G.diam = 2 * r)
  have htr : t ≤ r := excessRad_le_halfDiam hG
  have hge_pred := paramGamma_le_two_mul_pred_sub_seven htr
  have hc_eq : critIdx G.diam (radNat G) + 1 = t := by
    rw [critIdx_def, heven0]; dsimp only [t] at *; omega
  have hR_lt : r < radNat G := by dsimp only [r]; omega
  have hlam : G.diam ≤ radNat G + r := by dsimp only [r]; omega
  have hrt : radNat G + r - G.diam = t := by dsimp only [r, t]; omega
  have hR_pred_lt : r - 1 < radNat G := by dsimp only [r]; omega
  have hlam_pred : G.diam ≤ radNat G + (r - 1) := by dsimp only [r]; omega
  have hrt_pred : radNat G + (r - 1) - G.diam = t - 1 := by dsimp only [r, t]; omega
  by_cases hyH : y ∈ V(S.H)
  · refine ⟨y, hyH, .nil, Graph.Walk.followsOrientation_nil _, ?_⟩
    by_cases hyX : y ∈ partX G p S.q
    · left
      have hw := attWeight_le_on_partX hG hyX
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q y)
        (zero_add _).le).1 hyX
      have hmA := (core_vertex_tail_bounds_of_le (R := r - 1) (g := paramGamma t)
        (by dsimp only [r]; omega : attWeight G p S.q y ≤ r - 1) hge_pred).1
      have hpA := paramGamma_le_boundA_pred htr
      have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t := by
        dsimp only [r, t] at *; omega
      have ht1' : (0 : ℤ) + potential G p S.q y ≤ (attWeight G p S.q y : ℤ) + t - 1 := by
        have hs := htail.2; rw [heven0] at hs; dsimp only [t]; omega
      exact ⟨hyX, by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
        even_target_X_le (r := r) (t := t) hm1 ht1'⟩
    · have hyY : y ∈ partY G p S.q := notMem_partX_iff.mp hyX
      right; refine ⟨hyY, ?_⟩
      have hw := attWeight_le_on_partY hG hp hyY
      have htail := (lem_tail_estimates hG S.hpq (l := 0) (m := attWeight G p S.q y)
        (zero_add _).le).2 hyY
      by_cases hw0 : attWeight G p S.q y = 0
      · right
        have hdp : G.dist p y = critIdx G.diam (radNat G) + 1 := by
          have := critIdx_add_one_le_dist_of_mem_partY hG heven S.hpq hyY
          rw [attWeight_of_mem_partY hyY, heven0] at hw0; dsimp only [t] at *; omega
        have hδA := coreSaving_le_boundA hG hbridge heven hp S
        have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundA r : ℤ) - δ := by
          dsimp only [r, δ] at *; omega
        have ht1' : (0 : ℤ) + potential G p S.q y ≤
            (attWeight G p S.q y : ℤ) + 2 * r + t := by
          have hs := htail.2; rw [heven0] at hs; dsimp only [r, t] at *; omega
        refine ⟨by simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
            even_target_zeroY_le (r := r) (t := t) (b₀ := δ) hm1 ht1',
          by simp only [Graph.Walk.length_nil, Nat.cast_zero]; dsimp only [r, δ] at *; omega, hdp⟩
      · left
        have hδ_le : δ ≤ boundF r - attWeight G p S.q y := by
          refine coreSaving_le_of_mem hG hbridge heven hp S ?_
          rw [coreSavingSet_even_eq hG hbridge heven heven0 hp S]
          exact Or.inl (Or.inr ⟨y, hyH, hyY, Or.inr ⟨Nat.one_le_iff_ne_zero.mpr hw0, rfl⟩⟩)
        have hwF := (core_vertex_tail_bounds hw).2.2.2.1
        have hwF' : attWeight G p S.q y ≤ boundF r := hwF.trans (Nat.sub_le _ _)
        have hm1 : (attWeight G p S.q y : ℤ) ≤ (boundF r : ℤ) - δ := by
          dsimp only [r, δ] at *; omega
        have ht1' : (0 : ℤ) + potential G p S.q y ≤
            (attWeight G p S.q y : ℤ) + 2 * r + t := by
          have hs := htail.2; rw [heven0] at hs; dsimp only [r, t] at *; omega
        simpa only [Graph.Walk.length_nil, Nat.cast_zero] using
          even_target_posY_le (r := r) (t := t) (b₀ := δ) hm1 ht1'
  · have hyD : y ∈ V((Graph.ofSimpleGraph G).deleteVerts V(S.H)) := by
      simp [Graph.vertexSet_deleteVerts, hyH]
    let Comp := ((Graph.ofSimpleGraph G).deleteVerts V(S.H)).connectedComponentOf y hyD
    let K := Comp.1; have hK := Comp.2
    have hyK : y ∈ V(K) := Graph.mem_vertexSet_connectedComponentOf_self hyD
    let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
    have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
    have hy_ord : Sum.inl y ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨y, hyK, rfl⟩
    let hagree := coreGlobalOrientation_agrees_comp hG hbridge heven S K hK
    rcases comp_and_attachments_subset_partX_or_partY S.hcross hK with hX | hY
    · have hecc := compAuxGraph_ecc_le_of_partX hG hbridge S.hpq heven S.hcross hK hX
      rw [heven0, add_zero] at hecc
      have hstep := lem_independent_root_step hA hG (dist_le_diam_all hG)
        (exists_radNat_far_all hG) hecc hR_pred_lt hlam_pred hy_ord
      dsimp only at hstep
      have hg_eq : 2 * (radNat G + (r - 1) - G.diam) - 9 = paramGamma t := by
        rw [paramGamma_def, hrt_pred]; dsimp only [t] at *; omega
      rw [hg_eq] at hstep
      set p_in := indepSelectedInput J (r - 1) (paramGamma t) hy_ord
      have hp_fo' : p_in.FollowsOrientation (coreCompOrient hG hbridge heven S K hK) := by
        rw [coreCompOrient_even_partX hG hbridge heven heven0 S hK hX]; exact hstep.1.2.1
      obtain ⟨v, hvS, w, _, hwfo, hwlen, -⟩ :=
        restoreInputPath hG hbridge S.hpq heven S.hcross hK hagree hyK hstep.1.1 hp_fo'
      have hvH : v ∈ V(S.H) := (mem_compAttachments_iff.mp hvS).1
      have hvX : v ∈ partX G p S.q := hX (Or.inr hvS)
      have hpA := paramGamma_le_boundA_pred htr
      have hlenA := hstep.1.2.2.2.1
      have hm1 : (p_in.length : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t := by
        dsimp only [r, t] at *; omega
      have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := p_in.length)
        hwlen.le).1 hvX
      have ht1' : (w.length : ℤ) + potential G p S.q v ≤ (p_in.length : ℤ) + t - 1 := by
        have hs := htail.2; rw [heven0] at hs; dsimp only [t]; omega
      exact ⟨v, hvH, w, hwfo, Or.inl ⟨hvX, even_target_X_le (r := r) (t := t) hm1 ht1'⟩⟩
    · have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
      have hstep := lem_independent_root_step hA hG (dist_le_diam_all hG)
        (exists_radNat_far_all hG) hecc hR_lt hlam hy_ord
      dsimp only at hstep
      have hg_eq : 2 * (radNat G + r - G.diam) - 9 = paramBeta t := by
        rw [paramBeta_def, hrt]
      rw [hg_eq] at hstep
      set q_ret := indepSelectedReturn J r (paramBeta t) hy_ord
      have hqd := (candValid_def ..).mp hstep.2.1
      rcases hqd.2.2 with hqz | ⟨s', hpos, _, _, hqF⟩
      · have hagree_rev : ∀ e ∈ compRealEdges G K, ∀ (heJ : Sum.inl e ∈ E(J.graph))
            (heG : e ∈ E(Graph.ofSimpleGraph G)) (a b : V),
            ((indepRootOrient J).tail ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p S.q S.H a →
            ((indepRootOrient J).head ⟨Sum.inl e, heJ⟩ : V ⊕ ℕ) = mapRealVert G p S.q S.H b →
            e = s(a, b) →
            (oG.reverse.tail ⟨e, heG⟩ : V) = a ∧ (oG.reverse.head ⟨e, heG⟩ : V) = b := by
          intro e heK heJ heG a b ht hh hab
          have hc := coreCompOrient_even_partY hG hbridge heven heven0 S hK hY
          rw [Graph.Orientation.reverse_tail, Graph.Orientation.reverse_head]
          refine (hagree e heK heJ heG b a ?_ ?_ (hab.trans Sym2.eq_swap)).symm
          · rw [hc, Graph.Orientation.reverse_tail]; exact hh
          · rw [hc, Graph.Orientation.reverse_head]; exact ht
        obtain ⟨v, hvS, w, _, hwfo, hw0, hwlen⟩ :=
          restoreZeroInputPath hG hbridge S.hpq heven S.hcross hK hagree_rev hyK hqz
        have hwfo' : w.FollowsOrientation oG := by
          simpa [Graph.Orientation.reverse_reverse] using hwfo
        have hvH : v ∈ V(S.H) := (mem_compAttachments_iff.mp hvS).1
        have hvY : v ∈ partY G p S.q := hY (Or.inr hvS)
        have hdp : G.dist p v = critIdx G.diam (radNat G) + 1 := by
          have := critIdx_add_one_le_dist_of_mem_partY hG heven S.hpq hvY
          rw [attWeight_of_mem_partY hvY, heven0] at hw0; dsimp only [t] at *; omega
        have hδ_le : δ ≤ boundA r - q_ret.length := by
          refine coreSaving_le_of_mem hG hbridge heven hp S ?_
          rw [coreSavingSet_even_eq hG hbridge heven heven0 hp S]
          exact Or.inr ⟨K, hK, hY, y, hyK, Or.inr (Or.inl ⟨hqz, rfl⟩)⟩
        have hq_bd : q_ret.length ≤ boundA r := hstep.2.2.2.1.trans (Nat.sub_le _ _)
        have hm1 : (q_ret.length : ℤ) ≤ (boundA r : ℤ) - δ := by
          dsimp only [r, δ] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q_ret.length)
          (by omega)).2 hvY
        have ht1' : (w.length : ℤ) + potential G p S.q v ≤
            (q_ret.length : ℤ) + 2 * r + t := by
          have hs := htail.2; rw [heven0] at hs; dsimp only [r, t] at *; omega
        refine ⟨v, hvH, w, hwfo', Or.inr ⟨hvY, Or.inr ⟨even_target_zeroY_le (r := r) (t := t)
          (b₀ := δ) hm1 ht1', by dsimp only [r, δ] at *; omega, hdp⟩⟩⟩
      · have hq_fo' : q_ret.reverse.FollowsOrientation
            (coreCompOrient hG hbridge heven S K hK) := by
          rw [coreCompOrient_even_partY hG hbridge heven heven0 S hK hY]
          exact (Graph.Walk.followsOrientation_reverse q_ret).mpr hqd.2.1
        obtain ⟨v, hvS, w, _, hwfo, hwlen, -⟩ :=
          restoreInputPath hG hbridge S.hpq heven S.hcross hK hagree hyK
            ((Graph.Walk.isPath_reverse q_ret).mpr hqd.1) hq_fo'
        rw [Graph.Walk.length_reverse] at hwlen
        have hvH : v ∈ V(S.H) := (mem_compAttachments_iff.mp hvS).1
        have hvY : v ∈ partY G p S.q := hY (Or.inr hvS)
        have hδ_le : δ ≤ boundF r - q_ret.length := by
          refine coreSaving_le_of_mem hG hbridge heven hp S ?_
          rw [coreSavingSet_even_eq hG hbridge heven heven0 hp S]
          exact Or.inr ⟨K, hK, hY, y, hyK, Or.inr (Or.inr ⟨⟨s', hpos⟩, rfl⟩)⟩
        have hβ_F := paramBeta_le_boundF htr
        have hq_Fbd : q_ret.length ≤ boundF r := by dsimp only [r, t] at *; omega
        have hm1 : (q_ret.length : ℤ) ≤ (boundF r : ℤ) - δ := by
          dsimp only [r, δ] at *; omega
        have htail := (lem_tail_estimates hG S.hpq (l := w.length) (m := q_ret.length)
          hwlen.le).2 hvY
        have ht1' : (w.length : ℤ) + potential G p S.q v ≤
            (q_ret.length : ℤ) + 2 * r + t := by
          have hs := htail.2; rw [heven0] at hs; dsimp only [r, t] at *; omega
        exact ⟨v, hvH, w, hwfo, Or.inr ⟨hvY, Or.inl
          (even_target_posY_le (r := r) (t := t) (b₀ := δ) hm1 ht1')⟩⟩

/-- Parameterized even-diameter global pairwise bound for any `CoreState`: combines all 9 entries
of `\eqref{eq:even-path-costs}` from `JoiningAlgebra`, accepting a specialized double-zero bound
`h00` to cover both `even_cost_zeroX_zeroY_initial` and `even_cost_zeroX_zeroY`. -/
theorem even_core_diam_le [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (heven0 : diamParity G.diam = 0) (ht1 : 1 ≤ excessRad G.diam (radNat G))
    (h3 : 3 ≤ G.diam) {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    (T K_H : ℕ) (M : ℤ)
    (hH_gen : ∀ u v : V(S.H), (S.oH.dist u v : ℤ) ≤
      potential G p S.q v.1 - potential G p S.q u.1 + (2 * (halfDiam G.diam : ℤ) + T + K_H))
    (hH_src : ∀ {u : V(S.H)}, u.1 ∈ partX G p S.q → G.dist S.q u.1 = halfDiam G.diam + 1 →
      ∀ v : V(S.H), (S.oH.dist u v : ℤ) ≤
        potential G p S.q v.1 - potential G p S.q u.1 + (T + K_H))
    (hH_tgt : ∀ (u : V(S.H)) {v : V(S.H)}, v.1 ∈ partY G p S.q →
      G.dist p v.1 = critIdx G.diam (radNat G) + 1 →
      (S.oH.dist u v : ℤ) ≤ potential G p S.q v.1 - potential G p S.q u.1 + (T + 1))
    (hM_table :
      let r := halfDiam G.diam
      let t := excessRad G.diam (radNat G)
      let b₀ : ℤ := coreSaving hG hbridge heven hp S
      (-2 * (r : ℤ) + 3 + T + K_H - 2 * paramGamma t ≤ M) ∧
      (5 + (T : ℤ) + K_H - paramGamma t - b₀ ≤ M) ∧
      (5 + (T : ℤ) - paramGamma t - b₀ ≤ M) ∧
      (-2 * (r : ℤ) + T + K_H - 2 * paramGamma t ≤ M) ∧
      (2 + (T : ℤ) + K_H - paramGamma t - b₀ ≤ M) ∧
      ((T : ℤ) + K_H - b₀ - paramGamma t ≤ M) ∧
      (2 * (r : ℤ) + 2 + T + K_H - 2 * b₀ ≤ M) ∧
      (2 * (r : ℤ) + 2 + T - 2 * b₀ ≤ M))
    (h00 :
      let r := halfDiam G.diam
      let t := excessRad G.diam (radNat G)
      let δ := coreSaving hG hbridge heven hp S
      ∀ {u v : V(S.H)}, u.1 ∈ partX G p S.q → G.dist S.q u.1 = r + 1 →
        v.1 ∈ partY G p S.q → G.dist p v.1 = critIdx G.diam (radNat G) + 1 →
        ∀ {lSrc lTgt : ℕ},
          (lSrc : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t →
          (lTgt : ℤ) ≤ (boundA r : ℤ) - δ →
          (lSrc : ℤ) - potential G p S.q u.1 ≤ (r : ℤ) ^ 2 - r - t + 1 - paramGamma t →
          (lTgt : ℤ) + potential G p S.q v.1 ≤ (r : ℤ) ^ 2 + 3 * r + t - δ →
          (lSrc : ℤ) + (S.oH.dist u v : ℤ) + (lTgt : ℤ) ≤ (quadBound G.diam : ℤ) + M) :
    ∀ x y : V,
      ((coreGlobalOrientation hG hbridge heven S).dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
        (quadBound G.diam : ℤ) + M := by
  intro x y
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  let δ := coreSaving hG hbridge heven hp S
  have hd_eq : G.diam = 2 * r := by
    have := eq_two_mul_halfDiam_add_diamParity G.diam; dsimp only [r]; omega
  have hl_eq : quadBound G.diam = quadBound (2 * r) := by rw [hd_eq]
  obtain ⟨u, huH, w₁, hw₁, hsrc⟩ := even_aux_to_source hG hbridge heven heven0 ht1 h3 hp S x
  obtain ⟨v, hvH, w₂, hw₂, htgt⟩ := even_aux_to_target hG hbridge heven heven0 ht1 hp S y
  have hjoin : (oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
      w₁.length + S.oH.dist ⟨u, huH⟩ ⟨v, hvH⟩ + w₂.length := by
    exact_mod_cast coreGlobalOrientation_dist_join hG hbridge heven S huH hvH hw₁ hw₂
  obtain ⟨h1, h2, h3m, h4, h5, h7, h8, h9⟩ := hM_table
  rcases hsrc with ⟨huX, hposX | ⟨hzeroX, hw₁A, hbu⟩⟩ | ⟨huY, hY⟩
  · rcases htgt with ⟨_, hX⟩ | ⟨hvY, hposY | ⟨hzeroY, _, hdp⟩⟩
    · have := even_cost_posX_X (r := r) (t := t) (T := T) (K := K_H) hposX hX
        (hH_gen ⟨u, huH⟩ ⟨v, hvH⟩)
      dsimp only [oG, r, t] at *; omega
    · have := even_cost_posX_posY (r := r) (t := t) (T := T) (K := K_H) (b₀ := δ) hposX hposY
        (hH_gen ⟨u, huH⟩ ⟨v, hvH⟩)
      dsimp only [oG, r, t, δ] at *; omega
    · have := even_cost_posX_zeroY (r := r) (t := t) (T := T) (b₀ := δ) hposX hzeroY
        (hH_tgt ⟨u, huH⟩ (v := ⟨v, hvH⟩) hvY hdp)
      dsimp only [oG, r, t, δ] at *; omega
  · rcases htgt with ⟨_, hX⟩ | ⟨hvY, hposY | ⟨hzeroY, hw₂A, hdp⟩⟩
    · have := even_cost_zeroX_X (r := r) (t := t) (T := T) (K := K_H) hzeroX hX
        (hH_src (u := ⟨u, huH⟩) huX hbu ⟨v, hvH⟩)
      dsimp only [oG, r, t] at *; omega
    · have := even_cost_zeroX_posY (r := r) (t := t) (T := T) (K := K_H) (b₀ := δ) hzeroX hposY
        (hH_src (u := ⟨u, huH⟩) huX hbu ⟨v, hvH⟩)
      dsimp only [oG, r, t, δ] at *; omega
    · have := h00 (u := ⟨u, huH⟩) (v := ⟨v, hvH⟩) huX hbu hvY hdp hw₁A hw₂A hzeroX hzeroY
      dsimp only [oG] at *; omega
  · rcases htgt with ⟨_, hX⟩ | ⟨hvY, hposY | ⟨hzeroY, _, hdp⟩⟩
    · have := even_cost_Y_X (r := r) (t := t) (T := T) (K := K_H) (b₀ := δ) hY hX
        (hH_gen ⟨u, huH⟩ ⟨v, hvH⟩)
      dsimp only [oG, r, t, δ] at *; omega
    · have := even_cost_Y_posY (r := r) (t := t) (T := T) (K := K_H) (b₀ := δ) hY hposY
        (hH_gen ⟨u, huH⟩ ⟨v, hvH⟩)
      dsimp only [oG, r, t, δ] at *; omega
    · have := even_cost_Y_zeroY (r := r) (t := t) (T := T) (b₀ := δ) hY hzeroY
        (hH_tgt ⟨u, huH⟩ (v := ⟨v, hvH⟩) hvY hdp)
      dsimp only [oG, r, t, δ] at *; omega

end EvenCoreJoining

section InitialEstimate

variable {V : Type*} {G : SimpleGraph V}

/-- Congruence of orientation distances across equal subgraphs and heterogeneous-equal
orientations. -/
lemma graphOrient_dist_congr {H₁ H₂ : Graph V (Sym2 V)} (hH : H₁ = H₂)
    {o₁ : H₁.Orientation} {o₂ : H₂.Orientation} (ho : HEq o₁ o₂) (u v : V(H₁)) :
    o₁.dist u v = o₂.dist ⟨u.1, hH ▸ u.2⟩ ⟨v.1, hH ▸ v.2⟩ := by
  subst hH; cases ho; rfl

/-- Initial `CoreState G p` built from `initialAlignedTrees` along `Q`. -/
noncomputable def initialCoreState [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q)
    (hQ : Q.length = radNat G) : CoreState G p :=
  let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  have hc := central_core hG hbridge hd heven hpq Q hQ hp
  { q := q
    hpq := hpq
    Q := Q
    hQ := hQ
    H := T.coreGraph
    hHG := hc.1
    hHconn := hc.2.1
    hHbr := hc.2.2.1
    hcross := fun x hx y hy hadj ↦
      ⟨(hc.2.2.2.1 x hx y hy hadj).left_mem, (hc.2.2.2.1 x hx y hy hadj).right_mem⟩
    oH := T.coreOrient
    hoH := hc.2.2.2.2.2.1.1 }

lemma initialCoreState_q [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q)
    (hQ : Q.length = radNat G) :
    (initialCoreState hG hbridge hd heven hp hpq Q hQ).q = q := by
  unfold initialCoreState; rfl

lemma initialCoreState_getVert [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q)
    (hQ : Q.length = radNat G) (i : ℕ) :
    (initialCoreState hG hbridge hd heven hp hpq Q hQ).Q.getVert i = Q.getVert i := by
  unfold initialCoreState; rfl

lemma initialCoreState_H [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q)
    (hQ : Q.length = radNat G) :
    (initialCoreState hG hbridge hd heven hp hpq Q hQ).H =
      (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).coreGraph := by
  unfold initialCoreState; rfl

lemma initialCoreState_oH_heq [Finite V] (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hd : 1 ≤ G.diam) (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q)
    (hQ : Q.length = radNat G) :
    HEq (initialCoreState hG hbridge hd heven hp hpq Q hQ).oH
      (initialAlignedTrees G hG hbridge hd heven hpq Q hQ).coreOrient := by
  unfold initialCoreState; rfl

/-- Edge-cover branch of Lemma 4.2: when `d` is odd and some edge
`uv` has covering radius `≤ r`, `Graph.ofSimpleGraph G` admits a strong orientation of diameter at
most `L + d - 1`. -/
theorem lem_initial_estimate_edge_cover [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hodd : diamParity G.diam = 1)
    {u v : V} (hadj : G.Adj u v) (hcov : edgeCoverRadius G u v ≤ halfDiam G.diam) :
    ∃ o : (Graph.ofSimpleGraph G).Orientation,
      @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph G) ⟨o.Hom⟩ ∧
      o.diam ≤ quadBound G.diam + G.diam - 1 := by
  obtain ⟨o, hsc, hdiam⟩ := lem_edge_cover_orientation hG hbridge hadj hcov
  have hd_eq : G.diam = 2 * halfDiam G.diam + 1 := by
    have := eq_two_mul_halfDiam_add_diamParity G.diam; omega
  have hL : quadBound G.diam = 2 * halfDiam G.diam * (halfDiam G.diam + 1) + 1 := by
    have := quadBound_odd (halfDiam G.diam)
    rwa [← hd_eq] at this
  have hr_bd : o.diam ≤ 2 * halfDiam G.diam ^ 2 + 4 * halfDiam G.diam + 1 :=
    hdiam.trans (by gcongr)
  have heq_bd : quadBound G.diam + G.diam - 1 =
      2 * halfDiam G.diam ^ 2 + 4 * halfDiam G.diam + 1 := by
    have h1 : 1 ≤ quadBound G.diam + G.diam := by omega
    zify [h1]
    have hd_z : (G.diam : ℤ) = 2 * halfDiam G.diam + 1 := by exact_mod_cast hd_eq
    have hL_z : (quadBound G.diam : ℤ) =
        2 * (halfDiam G.diam : ℤ) * (halfDiam G.diam + 1) + 1 := by
      exact_mod_cast hL
    rw [hL_z, hd_z]; ring
  exact ⟨o, hsc, hr_bd.trans_eq heq_bd.symm⟩

/-- Lemma 4.2 (`\label{lem:initial-estimate}`, `new.tex` lines 389–402), initial central-subgraph
case: under `d ≥ 3` (with `t ≥ 1` when `d` is even) and a noncritical crossing edge of quantity
`m ≤ r + ε`, the initial orientation `oG = coreGlobalOrientation ... (initialCoreState ...)`
satisfies `\eqref{eq:initial-odd}` when `d` is odd, `\eqref{eq:initial-even}` for every integer
`b₀ ≤ δ` when `d` is even, and `oG.diam ≤ L + d + 18` whenever `δ ≥ r + t - 8`. -/
theorem lem_initial_estimate [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) (hd3 : 3 ≤ G.diam)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hp : p ∈ G.center) (hpq : G.dist p q = radNat G) (Q : G.Walk p q)
    (hQ : Q.length = radNat G)
    (hm_noncrit : ∃ x y : V,
      (initialAlignedTrees G hG hbridge (by omega) heven hpq Q hQ).IsNoncritCross x y ∧
      G.dist p x + 1 + G.dist q y - radNat G ≤ halfDiam G.diam + diamParity G.diam) :
    let S := initialCoreState hG hbridge (by omega) heven hp hpq Q hQ
    let oG := coreGlobalOrientation hG hbridge heven S
    let r := halfDiam G.diam
    let t := excessRad G.diam (radNat G)
    let δ := coreSaving hG hbridge heven hp S
    (diamParity G.diam = 1 →
      (oG.diam : ℤ) ≤ (quadBound G.diam : ℤ) +
        max (2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t)
          (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ)) ∧
    (diamParity G.diam = 0 → ∀ b₀ : ℤ, b₀ ≤ δ →
      (oG.diam : ℤ) ≤ (quadBound G.diam : ℤ) +
        max (2 * (t : ℤ) + 3 - 2 * paramGamma t)
          (max (2 * (r : ℤ) + 2 * t + 5 - paramGamma t - b₀)
            (max (4 * (r : ℤ) + 2 * t + 2 - 2 * b₀)
              (3 * (r : ℤ) + 2 * t - paramGamma t - b₀ - 1)))) ∧
    ((r : ℤ) + t - 8 ≤ δ → oG.diam ≤ quadBound G.diam + G.diam + 18) := by
  dsimp only
  let hd : 1 ≤ G.diam := by omega
  let T := initialAlignedTrees G hG hbridge hd heven hpq Q hQ
  let S := initialCoreState hG hbridge hd heven hp hpq Q hQ
  let oG := coreGlobalOrientation hG hbridge heven S
  let r := halfDiam G.diam; let t := excessRad G.diam (radNat G)
  let δ := coreSaving hG hbridge heven hp S
  let h := T.qSpan
  have hS_q : S.q = q := initialCoreState_q hG hbridge hd heven hp hpq Q hQ
  have hS_getVert : ∀ i, S.Q.getVert i = Q.getVert i :=
    initialCoreState_getVert hG hbridge hd heven hp hpq Q hQ
  have hS_H : S.H = T.coreGraph := initialCoreState_H hG hbridge hd heven hp hpq Q hQ
  have hS_oH : HEq S.oH T.coreOrient := initialCoreState_oH_heq hG hbridge hd heven hp hpq Q hQ
  have hdist_congr : ∀ u v : V(S.H),
      S.oH.dist u v = T.coreOrient.dist ⟨u.1, hS_H ▸ u.2⟩ ⟨v.1, hS_H ▸ v.2⟩ :=
    graphOrient_dist_congr hS_H hS_oH
  have hrad := radNat_eq hG
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam
  have hpar := diamParity_eq_zero_or_one G.diam
  have hh_le : h ≤ radNat G := T.qSpan_le_radNat
  have hcrit :
      T.coreOrient.dist ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩
        ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ ≤
        2 * h + r + diamParity G.diam - 1 := by
    obtain ⟨xc, yc, hxy, hm⟩ := hm_noncrit
    have hci := initialCore_dist_critPair hG hbridge hd heven hpq Q hQ hxy
    have h1 := T.one_le_qSpan
    dsimp only [h, T, r] at hci h1 ⊢
    omega
  have hodd_imp : diamParity G.diam = 1 →
      (oG.diam : ℤ) ≤ (quadBound G.diam : ℤ) +
        max (2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t)
          (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ) := fun hodd ↦ by
    have hd_o : G.diam = 2 * r + 1 := by dsimp only [r]; omega
    have hL : quadBound G.diam = quadBound (2 * r + 1) := by rw [hd_o]
    suffices ∀ x y : V, (oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
        (quadBound G.diam : ℤ) +
          max (2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t)
            (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ) by
      have hnonneg : (0 : ℤ) ≤ (quadBound G.diam : ℤ) +
          max (2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t)
            (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ) := by
        obtain ⟨x₀⟩ := hG.nonempty
        have := this x₀ x₀; omega
      have hbd := coreGlobalOrientation_diam_le_of_int_le hG hbridge heven S
        (D := ((quadBound G.diam : ℤ) +
          max (2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t)
            (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ)).toNat)
        (fun x y ↦ (this x y).trans (by omega))
      have hbd_z : (oG.diam : ℤ) ≤
          (((quadBound G.diam : ℤ) +
            max (2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t)
              (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ)).toNat : ℤ) :=
        Int.ofNat_le.mpr hbd
      rwa [Int.toNat_of_nonneg hnonneg] at hbd_z
    intro x y
    have hc_eq : T.c = t := by rw [AlignedTrees.c_def, critIdx_def, hodd]; dsimp only [t]; omega
    have hpair := odd_core_pair_bound hG hbridge heven hodd hp S (2 * h)
      (fun u v ↦ by
        have hle := initialCore_dist_le hG hbridge hd heven hpq Q hQ hp
          ⟨u.1, hS_H ▸ u.2⟩ ⟨v.1, hS_H ▸ v.2⟩
        dsimp only at hle
        rw [hdist_congr u v, hS_q]
        dsimp only [h, T] at hle ⊢; omega)
      (fun {u} huX hbu v ↦ by
        rw [hS_q] at huX hbu
        have hle := initialCore_dist_of_source_shallow hG hbridge hd heven hpq Q hQ hp
          (u := ⟨u.1, hS_H ▸ u.2⟩) huX hbu ⟨v.1, hS_H ▸ v.2⟩
        dsimp only at hle; rw [hodd] at hle
        rw [hdist_congr u v, hS_q]
        dsimp only [h, T] at hle ⊢; omega)
      (fun u {v} hvY hdp ↦ by
        rw [hS_q] at hvY
        have hdp' : G.dist p v.1 = critIdx G.diam (radNat G) + 1 := by
          rw [critIdx_def, hodd]; simpa using hdp
        have hle := initialCore_dist_of_target_shallow hG hbridge hd heven hpq Q hQ hp
          ⟨u.1, hS_H ▸ u.2⟩ (v := ⟨v.1, hS_H ▸ v.2⟩) hvY hdp'
        dsimp only at hle; rw [hodd] at hle
        rw [hdist_congr u v, hS_q]
        dsimp only [h, T] at hle ⊢; omega)
      (fun {u v} huX hbu hvY hdp hne ↦ by
        rw [hS_q] at huX hbu hvY; rw [hS_getVert, hS_getVert] at hne
        have hdp' : G.dist p v.1 = critIdx G.diam (radNat G) + 1 := by
          rw [critIdx_def, hodd]; simpa using hdp
        have hne' : (u.1, v.1) ≠ (Q.getVert T.c, Q.getVert (T.c + 1)) := by rwa [hc_eq]
        have hle := initialCore_dist_of_both_shallow hG hbridge hd heven hpq Q hQ
          (u := ⟨u.1, hS_H ▸ u.2⟩) (v := ⟨v.1, hS_H ▸ v.2⟩) huX hbu hvY hdp' hne'
        rw [hdist_congr u v]
        dsimp only [h, T] at hle ⊢; exact hle)
      x y
    dsimp only at hpair
    rcases hpair with hnc | ⟨u, v, lSrc, lTgt, hu_eq, hv_eq, hjn, hsrcA, htgtA⟩
    · have hh_bd : h ≤ r + t + 1 := by dsimp only [r, t] at *; omega
      dsimp only [oG, r, t] at hnc ⊢; omega
    · rw [hS_getVert] at hu_eq hv_eq
      have hu' : (⟨u.1, hS_H ▸ u.2⟩ : V(T.coreGraph)) =
          ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩ :=
        Subtype.ext (hu_eq.trans (congrArg Q.getVert hc_eq.symm))
      have hv' : (⟨v.1, hS_H ▸ v.2⟩ : V(T.coreGraph)) =
          ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ :=
        Subtype.ext (hv_eq.trans (congrArg Q.getVert (by dsimp only [t] at *; omega)))
      have hcrit' : S.oH.dist u v ≤ 2 * h + r := by
        rw [hdist_congr u v, hu', hv']
        rw [hodd] at hcrit
        dsimp only [h, T, r] at hcrit ⊢; omega
      have hj_le : (oG.dist ⟨x, trivial⟩ ⟨y, trivial⟩ : ℤ) ≤
          (lSrc : ℤ) + S.oH.dist u v + lTgt := by
        dsimp only [oG] at *; exact_mod_cast hjn
      have hcp := odd_join_critPair_initial (r := r) (t := t) (h := h) (δ := δ)
        (lSrc := lSrc) (lH := S.oH.dist u v) (lTgt := lTgt) hsrcA htgtA
        (by exact_mod_cast hcrit') (by dsimp only [r, t] at *; omega)
      rw [← hL] at hcp; dsimp only [oG, r, t, δ] at *; omega
  have heven_imp : diamParity G.diam = 0 → ∀ b₀ : ℤ, b₀ ≤ δ →
      (oG.diam : ℤ) ≤ (quadBound G.diam : ℤ) +
        max (2 * (t : ℤ) + 3 - 2 * paramGamma t)
          (max (2 * (r : ℤ) + 2 * t + 5 - paramGamma t - b₀)
            (max (4 * (r : ℤ) + 2 * t + 2 - 2 * b₀)
              (3 * (r : ℤ) + 2 * t - paramGamma t - b₀ - 1))) := fun heven0 b₀ hb₀ ↦ by
    have ht1 : 1 ≤ t := heven heven0
    have hr2 : 2 ≤ r := by dsimp only [r]; omega
    have hd_e : G.diam = 2 * r := by dsimp only [r]; omega
    have hL : quadBound G.diam = quadBound (2 * r) := by rw [hd_e]
    let M : ℤ := max (2 * (t : ℤ) + 3 - 2 * paramGamma t)
      (max (2 * (r : ℤ) + 2 * t + 5 - paramGamma t - b₀)
        (max (4 * (r : ℤ) + 2 * t + 2 - 2 * b₀)
          (3 * (r : ℤ) + 2 * t - paramGamma t - b₀ - 1)))
    let Mδ : ℤ := max (2 * (t : ℤ) + 3 - 2 * paramGamma t)
      (max (2 * (r : ℤ) + 2 * t + 5 - paramGamma t - δ)
        (max (4 * (r : ℤ) + 2 * t + 2 - 2 * δ)
          (3 * (r : ℤ) + 2 * t - paramGamma t - δ - 1)))
    have hMM : Mδ ≤ M := by
      dsimp only [M, Mδ]; omega
    have htbl := even_initial_table_le (r := r) (t := t) (h := h) (b₀ := δ)
      (by dsimp only [r, t] at *; omega)
    dsimp only at htbl
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := htbl
    have hdist := even_core_diam_le hG hbridge heven heven0 ht1 hd3 hp S (2 * h) 0 Mδ
      (fun u v ↦ by
        have hle := initialCore_dist_le hG hbridge hd heven hpq Q hQ hp
          ⟨u.1, hS_H ▸ u.2⟩ ⟨v.1, hS_H ▸ v.2⟩
        dsimp only at hle
        rw [hdist_congr u v, hS_q]
        dsimp only [h, T] at hle ⊢; omega)
      (fun {u} huX hbu v ↦ by
        rw [hS_q] at huX hbu
        have hle := initialCore_dist_of_source_shallow hG hbridge hd heven hpq Q hQ hp
          (u := ⟨u.1, hS_H ▸ u.2⟩) huX hbu ⟨v.1, hS_H ▸ v.2⟩
        dsimp only at hle; rw [heven0] at hle
        rw [hdist_congr u v, hS_q]
        dsimp only [h, T] at hle ⊢; omega)
      (fun u {v} hvY hdp ↦ by
        rw [hS_q] at hvY
        have hle := initialCore_dist_of_target_shallow hG hbridge hd heven hpq Q hQ hp
          ⟨u.1, hS_H ▸ u.2⟩ (v := ⟨v.1, hS_H ▸ v.2⟩) hvY hdp
        dsimp only at hle; rw [heven0] at hle
        rw [hdist_congr u v, hS_q]
        dsimp only [h, T] at hle ⊢; omega)
      ⟨by simpa [Mδ, r, t, δ] using t1,
       by simpa [Mδ, r, t, δ] using t2,
       by simpa [Mδ, r, t, δ] using t3,
       by simpa [Mδ, r, t, δ] using t4,
       by simpa [Mδ, r, t, δ] using t5,
       by simpa [Mδ, r, t, δ] using t7,
       by simpa [Mδ, r, t, δ] using t8,
       by simpa [Mδ, r, t, δ] using t9⟩
      (fun {u v} huX hbu hvY hdp {lSrc lTgt} hsrcA htgtA _ _ ↦ by
        rw [hS_q] at huX hbu hvY
        have hH_le : S.oH.dist u v ≤ 2 * h + r - 1 := by
          by_cases hne : (u.1, v.1) = (Q.getVert T.c, Q.getVert (T.c + 1))
          · rcases Prod.ext_iff.mp hne with ⟨hu_eq, hv_eq⟩
            have hu' : (⟨u.1, hS_H ▸ u.2⟩ : V(T.coreGraph)) =
                ⟨Q.getVert T.c, T.coreGraph_isLink_criticalEdge.left_mem⟩ :=
              Subtype.ext hu_eq
            have hv' : (⟨v.1, hS_H ▸ v.2⟩ : V(T.coreGraph)) =
                ⟨Q.getVert (T.c + 1), T.coreGraph_isLink_criticalEdge.right_mem⟩ :=
              Subtype.ext hv_eq
            rw [hdist_congr u v, hu', hv']
            rw [heven0] at hcrit; dsimp only [h, T] at hcrit ⊢; exact hcrit
          · have hbs := initialCore_dist_of_both_shallow hG hbridge hd heven hpq Q hQ
              (u := ⟨u.1, hS_H ▸ u.2⟩) (v := ⟨v.1, hS_H ▸ v.2⟩) huX hbu hvY hdp hne
            rw [hdist_congr u v]
            dsimp only [h, T] at hbs ⊢; omega
        have h00 := even_cost_zeroX_zeroY_initial (r := r) (t := t) (h := h) (b₀ := δ)
          hsrcA htgtA hH_le (by dsimp only [r]; omega)
        rw [← hL] at h00
        dsimp only [r, t, δ, Mδ] at h00 t6 ⊢; omega)
    have hnonneg : (0 : ℤ) ≤ (quadBound G.diam : ℤ) + M := by
      obtain ⟨x₀⟩ := hG.nonempty
      have := hdist x₀ x₀; dsimp only [Mδ, M] at *; omega
    have hbd := coreGlobalOrientation_diam_le_of_int_le hG hbridge heven S
      (D := ((quadBound G.diam : ℤ) + M).toNat)
      (fun x y ↦ (hdist x y).trans (by omega))
    have hbd_z : (oG.diam : ℤ) ≤ (((quadBound G.diam : ℤ) + M).toNat : ℤ) :=
      Int.ofNat_le.mpr hbd
    rwa [Int.toNat_of_nonneg hnonneg] at hbd_z
  refine ⟨hodd_imp, heven_imp, fun hδ ↦ ?_⟩
  rcases hpar with h0 | h1
  · have hbound := even_initial_bound_le_of_saving r t
    dsimp only at hbound
    have hle := heven_imp h0 ((r : ℤ) + t - 8) hδ
    have hd_e : (G.diam : ℤ) = 2 * r := by
      exact_mod_cast (by dsimp only [r]; omega : G.diam = 2 * r)
    exact Int.ofNat_le.mp (by dsimp only [oG, S, r, t] at *; omega)
  · have hbound := odd_initial_diam_le_of_saving (r := r) (t := t) (δ := δ) hδ
    have hle := hodd_imp h1
    have hd_o : (G.diam : ℤ) = 2 * r + 1 := by
      exact_mod_cast (by dsimp only [r]; omega : G.diam = 2 * r + 1)
    exact Int.ofNat_le.mp (by dsimp only [oG, S, r, t, δ] at *; omega)

end InitialEstimate

end Papers.arxiv_2610_09648

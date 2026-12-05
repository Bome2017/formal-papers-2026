module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06968.Drawings

import Mathlib.Tactic.Linarith

/-!
# Linear Cylindric Drawings (Style 5) and Markov Locality Across All Five Styles

This module formalizes layer-respecting linear cylindric drawings (Style 5, unrolled cylinder) and
establishes the Markov locality properties enabling layer-by-layer dynamic programming across all
five drawing styles from Sections 1, 2.2, 3.3, and the Appendix of Chiu, Eppstein, Goodrich, and
Liu, *Layer-Respecting Linear Graph Layouts* (`arXiv:2607.06968`,
`main.tex`).

## Main definitions

- `Style5Drawing`, `mkStyle5Drawing`: layer-respecting unrolled linear cylindric drawings with four
  edge modes (`arcBelowTop`, `arcAboveBot`, `straightUp`, `straightDown`).
- `localLayerPos`: two-layer local vertex coordinate map depending only on the permutations of
  layers `i - 1` and `i`.

## Main results

- `Style5Drawing.crossings_eq_comb`, `mkStyle5Drawing_crossings`: exact geometric-to-combinatorial
  crossing equivalence and realization for Style 5 (via Lemmas 3, 4, and 5).
- `arcCombCrosses_layer_dist_le_one`, `layeredCombCrosses_layer_dist_le_one`,
  `cylindricCombCrosses_layer_dist_le_one`: edges separated by at least two layers never cross in
  any of the five styles.
- `localLayerPos_lt_iff`: exact order agreement between `localLayerPos` and the global
  layer-respecting layout `σ` on all vertex pairs involved in transitions between layers `i - 1`
  and `i`.
-/

public section

namespace Papers.arxiv_2607_06968

section CylindricStyle

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Style 5 drawing** (layer-respecting linear cylindric drawing represented as an unrolled
cylinder with duplicated top and bottom lines satisfying Constraints 1–3, `main.tex:181-205`,
`350`, `376`, `489-498`, `615-622`). -/
@[ext]
structure Style5Drawing (G : SimpleGraph V) (L : Layering G) where
  /-- Bijective horizontal vertex placement `σ : V ≃ Fin |V|` shared by top and bottom lines. -/
  layout : V ≃ Fin (Fintype.card V)
  /-- Vertices of earlier layers appear strictly to the left of later layers. -/
  layerRespecting : IsLayerRespecting L layout
  /-- Choice of one of the four unrolled-cylinder drawing modes for each edge. -/
  edgeMode : G.edgeSet → CylindricEdgeMode
  /-- Vertical coordinate of the top line. -/
  yTop : ℝ
  /-- Vertical coordinate of the bottom line. -/
  yBot : ℝ
  /-- The top line lies strictly above the bottom line. -/
  yBot_lt_yTop : yBot < yTop
  /-- Constraint 2: straight line segments between top and bottom lines have angle at least 45°. -/
  constraint2_angle : ∀ u v : V, |((layout u).val : ℝ) - ((layout v).val : ℝ)| ≤ yTop - yBot
  /-- Constraint 3: arcs below the top line do not meet arcs above the bottom line. -/
  constraint3_clearance : ∀ u v : V,
    (Real.sqrt 2 - 1) * |((layout u).val : ℝ) - ((layout v).val : ℝ)| < yTop - yBot

/-- Open plane curve in `ℝ × ℝ` representing an edge in a Style 5 unrolled cylindric drawing. -/
noncomputable def Style5Drawing.edgeCurve {L : Layering G} (D : Style5Drawing G L)
    (e : G.edgeSet) : Set (ℝ × ℝ) :=
  let a := chordLo (fun v ↦ ((D.layout v).val : ℝ)) e.1
  let b := chordHi (fun v ↦ ((D.layout v).val : ℝ)) e.1
  match D.edgeMode e with
  | .arcBelowTop => openQuarterCircleArc a b D.yTop .below
  | .arcAboveBot => openQuarterCircleArc a b D.yBot .above
  | .straightUp => openSegment2D (b, D.yTop) (a, D.yBot)
  | .straightDown => openSegment2D (a, D.yTop) (b, D.yBot)

/-- Geometric crossing count of a Style 5 drawing. -/
noncomputable def Style5Drawing.crossings {L : Layering G} (D : Style5Drawing G L) : ℕ :=
  geometricCrossingCount G D.edgeCurve

private lemma Style5Drawing.chord_bounds {L : Layering G} (D : Style5Drawing G L) (e : G.edgeSet) :
    chordLo (fun v ↦ ((D.layout v).val : ℝ)) e.1 <
      chordHi (fun v ↦ ((D.layout v).val : ℝ)) e.1 ∧
    chordHi (fun v ↦ ((D.layout v).val : ℝ)) e.1 -
      chordLo (fun v ↦ ((D.layout v).val : ℝ)) e.1 ≤ D.yTop - D.yBot ∧
    (Real.sqrt 2 - 1) * (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e.1 -
      chordLo (fun v ↦ ((D.layout v).val : ℝ)) e.1) < D.yTop - D.yBot := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : ((D.layout u).val : ℝ) ≠ ((D.layout v).val : ℝ) :=
      fun h ↦ G.ne_of_adj he (D.layout.injective (Fin.ext (Nat.cast_injective h)))
    have hdiff : chordHi (fun v ↦ ((D.layout v).val : ℝ)) s(u, v) -
        chordLo (fun v ↦ ((D.layout v).val : ℝ)) s(u, v) =
        |((D.layout u).val : ℝ) - ((D.layout v).val : ℝ)| := by
      simp only [chordHi_mk, chordLo_mk]
      rcases le_total ((D.layout u).val : ℝ) ((D.layout v).val : ℝ) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
    refine ⟨by simp only [chordLo_mk, chordHi_mk]; exact min_lt_max.mpr hne, ?_, ?_⟩
    · rw [hdiff]; exact D.constraint2_angle u v
    · rw [hdiff]; exact D.constraint3_clearance u v

/-- Exact geometric-to-combinatorial crossing equivalence for Style 5 (from Lemmas 3, 4, and 5). -/
theorem Style5Drawing.crossings_eq_comb {L : Layering G} (D : Style5Drawing G L) :
    D.crossings = cylindricCombCrossings G (fun v ↦ (D.layout v).val) D.edgeMode := by
  classical
  unfold Style5Drawing.crossings
  rw [geometricCrossingCount_eq_unorderedPairCount, cylindricCombCrossings_eq_unorderedPairCount]
  refine unorderedPairCount_congr _ _ (fun e₁ e₂ ↦ ?_)
  have hinj : Function.Injective (fun v : V ↦ ((D.layout v).val : ℝ)) :=
    fun a b h ↦ D.layout.injective (Fin.ext (Nat.cast_injective h))
  have hcast_lo : ∀ e : Sym2 V,
      chordLo (fun v ↦ ((D.layout v).val : ℝ)) e =
        ((chordLo (fun v ↦ (D.layout v).val) e : ℕ) : ℝ) :=
    fun e ↦ chordLo_comp_strictMono (fun v ↦ (D.layout v).val) Nat.strictMono_cast e
  have hcast_hi : ∀ e : Sym2 V,
      chordHi (fun v ↦ ((D.layout v).val : ℝ)) e =
        ((chordHi (fun v ↦ (D.layout v).val) e : ℕ) : ℝ) :=
    fun e ↦ chordHi_comp_strictMono (fun v ↦ (D.layout v).val) Nat.strictMono_cast e
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hb₁ := D.chord_bounds e₁
  have hb₂ := D.chord_bounds e₂
  by_cases heq : e₁ = e₂
  · subst heq
    have hirr := (cylindricCombCrosses_irrefl (fun v ↦ (D.layout v).val) D.edgeMode).irrefl e₁
    simp only [geomEdgeCrosses_iff, ne_eq, not_true_eq_false, false_and, hirr]
  · simp only [geomEdgeCrosses_iff, heq, ne_eq, not_false_eq_true, true_and]
    have hval_ne : e₁.1 ≠ e₂.1 := fun h ↦ heq (Subtype.ext h)
    have hend_ne : chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₁.1 ≠
        chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₂.1 ∨
        chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₁.1 ≠
        chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₂.1 := by
      rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          by_contra h; push Not at h; rcases h with ⟨hlo, hhi⟩
          simp only [chordLo_mk, chordHi_mk] at hlo hhi
          apply hval_ne
          dsimp only
          rcases le_total ((D.layout u₁).val : ℝ) ((D.layout v₁).val : ℝ) with h1 | h1 <;>
            rcases le_total ((D.layout u₂).val : ℝ) ((D.layout v₂).val : ℝ) with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2] at hlo; rw [max_eq_right h1, max_eq_right h2] at hhi
            rw [hinj hlo, hinj hhi]
          · rw [min_eq_left h1, min_eq_right h2] at hlo; rw [max_eq_right h1, max_eq_left h2] at hhi
            rw [hinj hlo, hinj hhi, Sym2.eq_swap]
          · rw [min_eq_right h1, min_eq_left h2] at hlo; rw [max_eq_left h1, max_eq_right h2] at hhi
            rw [hinj hlo, hinj hhi, Sym2.eq_swap]
          · rw [min_eq_right h1, min_eq_right h2] at hlo; rw [max_eq_left h1, max_eq_left h2] at hhi
            rw [hinj hlo, hinj hhi]
    have hqc_same : ∀ side : ArcSide, ∀ y₀ : ℝ,
        ¬ Disjoint (openQuarterCircleArc (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₁.1)
          (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₁.1) y₀ side)
          (openQuarterCircleArc (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₂.1)
          (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₂.1) y₀ side) ↔
        IsChordCrossing (fun v ↦ (D.layout v).val) e₁.1 e₂.1 := by
      intro side y₀
      rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hlem := openQuarterCircleArc_disjoint_iff_not_isChordCrossing
            (fun v ↦ ((D.layout v).val : ℝ)) hinj (G.ne_of_adj he₁) (G.ne_of_adj he₂)
            hval_ne y₀ side
          have hreal := isChordCrossing_comp_strictMono_iff (fun v ↦ (D.layout v).val)
            (Nat.strictMono_cast (α := ℝ)) s(u₁, v₁) s(u₂, v₂)
          rw [hlem, not_not]
          exact hreal
    have hqc_opp : Disjoint
        (openQuarterCircleArc (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₁.1)
          (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₁.1) D.yTop .below)
        (openQuarterCircleArc (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₂.1)
          (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₂.1) D.yBot .above) := by
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rw [mem_openQuarterCircleArc_iff] at hp₁ hp₂
      rcases hp₁ with ⟨ha₁, hb₁', hy₁⟩
      rcases hp₂ with ⟨ha₂, hb₂', hy₂⟩
      have hq₁ := quarterCircleHeight_le_apex ha₁.le hb₁'.le
      have hq₂ := quarterCircleHeight_le_apex ha₂.le hb₂'.le
      simp only [ArcSide.sign_below, ArcSide.sign_above, neg_mul, one_mul] at hy₁ hy₂
      nlinarith
    have hseg_pair : ∀ (t₁ b₁ t₂ b₂ : ℕ), (t₁ : ℝ) ≠ t₂ ∨ (b₁ : ℝ) ≠ b₂ →
        (¬ Disjoint (openSegment2D ((t₁ : ℝ), D.yTop) ((b₁ : ℝ), D.yBot))
          (openSegment2D ((t₂ : ℝ), D.yTop) ((b₂ : ℝ), D.yBot)) ↔
        (t₁ < t₂ ∧ b₂ < b₁) ∨ (t₂ < t₁ ∧ b₁ < b₂)) := by
      intro t₁ b₁ t₂ b₂ hne'
      have hlem := lemma_interlayer_cross_iff (V := Unit ⊕ Unit ⊕ Unit ⊕ Unit)
        (fun s ↦ match s with
          | .inl () => (t₁ : ℝ)
          | .inr (.inl ()) => (b₁ : ℝ)
          | .inr (.inr (.inl ())) => (t₂ : ℝ)
          | .inr (.inr (.inr ())) => (b₂ : ℝ))
        D.yBot_lt_yTop (u := .inl ()) (v := .inr (.inl ()))
        (u' := .inr (.inr (.inl ()))) (v' := .inr (.inr (.inr ()))) hne'
      dsimp only at hlem
      rw [hlem.not, not_le]
      constructor
      · intro hneg
        rcases lt_or_gt_of_ne (by intro h0; rw [h0, zero_mul] at hneg; linarith :
            (t₁ : ℝ) - t₂ ≠ 0) with hlt | hgt
        · have ht : (t₁ : ℝ) < t₂ := by linarith
          have hb : (b₂ : ℝ) < b₁ := by nlinarith
          exact Or.inl ⟨Nat.cast_lt.mp ht, Nat.cast_lt.mp hb⟩
        · have ht : (t₂ : ℝ) < t₁ := by linarith
          have hb : (b₁ : ℝ) < b₂ := by nlinarith
          exact Or.inr ⟨Nat.cast_lt.mp ht, Nat.cast_lt.mp hb⟩
      · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
        · have : (t₁ : ℝ) < t₂ := Nat.cast_lt.mpr h1'
          have : (b₂ : ℝ) < b₁ := Nat.cast_lt.mpr h2'
          nlinarith
        · have : (t₂ : ℝ) < t₁ := Nat.cast_lt.mpr h1'
          have : (b₁ : ℝ) < b₂ := Nat.cast_lt.mpr h2'
          nlinarith
    unfold Style5Drawing.edgeCurve
    rw [cylindricCombCrosses_iff]
    cases hm₁ : D.edgeMode e₁ <;> cases hm₂ : D.edgeMode e₂ <;> dsimp only
    · exact hqc_same .below D.yTop
    · exact iff_of_false (not_not.mpr hqc_opp) id
    · rw [disjoint_comm, lemma_mixed_belowTop_cross_iff D.yBot_lt_yTop hb₁.1
        (by rw [abs_of_pos (sub_pos.mpr hb₂.1)]; exact hb₂.2.1) (by nlinarith), not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · rw [disjoint_comm, lemma_mixed_belowTop_cross_iff D.yBot_lt_yTop hb₁.1
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hb₂.1)]; exact hb₂.2.1) (by nlinarith),
        not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · have hqc_opp' : Disjoint
          (openQuarterCircleArc (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₂.1)
            (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₂.1) D.yTop .below)
          (openQuarterCircleArc (chordLo (fun v ↦ ((D.layout v).val : ℝ)) e₁.1)
            (chordHi (fun v ↦ ((D.layout v).val : ℝ)) e₁.1) D.yBot .above) := by
        rw [Set.disjoint_left]
        intro p hp₂ hp₁
        rw [mem_openQuarterCircleArc_iff] at hp₁ hp₂
        rcases hp₂ with ⟨ha₂, hb₂', hy₂⟩
        rcases hp₁ with ⟨ha₁, hb₁', hy₁⟩
        have hq₁ := quarterCircleHeight_le_apex ha₁.le hb₁'.le
        have hq₂ := quarterCircleHeight_le_apex ha₂.le hb₂'.le
        simp only [ArcSide.sign_below, ArcSide.sign_above, neg_mul, one_mul] at hy₁ hy₂
        nlinarith
      exact iff_of_false (not_not.mpr hqc_opp'.symm) id
    · exact hqc_same .above D.yBot
    · rw [disjoint_comm, lemma_mixed_aboveBot_cross_iff D.yBot_lt_yTop hb₁.1
        (by rw [abs_of_pos (sub_pos.mpr hb₂.1)]; exact hb₂.2.1) (by nlinarith), not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · rw [disjoint_comm, lemma_mixed_aboveBot_cross_iff D.yBot_lt_yTop hb₁.1
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hb₂.1)]; exact hb₂.2.1) (by nlinarith),
        not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · rw [lemma_mixed_belowTop_cross_iff D.yBot_lt_yTop hb₂.1
        (by rw [abs_of_pos (sub_pos.mpr hb₁.1)]; exact hb₁.2.1) (by nlinarith), not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · rw [lemma_mixed_aboveBot_cross_iff D.yBot_lt_yTop hb₂.1
        (by rw [abs_of_pos (sub_pos.mpr hb₁.1)]; exact hb₁.2.1) (by nlinarith), not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · simp only [cylTopPos_straightUp, cylBotPos_straightUp, hcast_lo, hcast_hi]
      exact hseg_pair _ _ _ _
        (by rw [← hcast_lo, ← hcast_hi, ← hcast_lo, ← hcast_hi]; exact hend_ne.symm)
    · simp only [cylTopPos_straightUp, cylTopPos_straightDown, cylBotPos_straightUp,
        cylBotPos_straightDown, hcast_lo, hcast_hi]
      refine hseg_pair _ _ _ _ ?_
      by_cases h1 : ((chordHi (fun v ↦ (D.layout v).val) e₁.1 : ℕ) : ℝ) ≠
          ((chordLo (fun v ↦ (D.layout v).val) e₂.1 : ℕ) : ℝ)
      · exact Or.inl h1
      · right
        push Not at h1
        rw [← hcast_hi, ← hcast_lo] at h1
        rw [← hcast_lo, ← hcast_hi]
        linarith [hb₁.1, hb₂.1]
    · rw [lemma_mixed_belowTop_cross_iff D.yBot_lt_yTop hb₂.1
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hb₁.1)]; exact hb₁.2.1) (by nlinarith),
        not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · rw [lemma_mixed_aboveBot_cross_iff D.yBot_lt_yTop hb₂.1
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hb₁.1)]; exact hb₁.2.1) (by nlinarith),
        not_not]
      simp only [hcast_lo, hcast_hi, Nat.cast_lt]
    · simp only [cylTopPos_straightUp, cylTopPos_straightDown, cylBotPos_straightUp,
        cylBotPos_straightDown, hcast_lo, hcast_hi]
      refine hseg_pair _ _ _ _ ?_
      by_cases h1 : ((chordLo (fun v ↦ (D.layout v).val) e₁.1 : ℕ) : ℝ) ≠
          ((chordHi (fun v ↦ (D.layout v).val) e₂.1 : ℕ) : ℝ)
      · exact Or.inl h1
      · right
        push Not at h1
        rw [← hcast_lo, ← hcast_hi] at h1
        rw [← hcast_hi, ← hcast_lo]
        linarith [hb₁.1, hb₂.1]
    · simp only [cylTopPos_straightDown, cylBotPos_straightDown, hcast_lo, hcast_hi]
      exact hseg_pair _ _ _ _
        (by rw [← hcast_lo, ← hcast_hi, ← hcast_lo, ← hcast_hi]; exact hend_ne)

/-- Construct a concrete Style 5 unrolled cylindric drawing from any per-layer ordering `π` and
edge mode assignment `edgeMode`. -/
noncomputable def mkStyle5Drawing {L : Layering G} (π : LayerOrdering L)
    (edgeMode : G.edgeSet → CylindricEdgeMode) : Style5Drawing G L where
  layout := linearLayoutOfLayerOrdering L π
  layerRespecting := isLayerRespecting_linearLayoutOfLayerOrdering L π
  edgeMode := edgeMode
  yTop := (Fintype.card V : ℝ) + 1
  yBot := 0
  yBot_lt_yTop := by positivity
  constraint2_angle u v := by
    rw [sub_zero, abs_le]
    have hu : ((linearLayoutOfLayerOrdering L π u).val : ℝ) < Fintype.card V :=
      Nat.cast_lt.mpr (linearLayoutOfLayerOrdering L π u).isLt
    have hv : ((linearLayoutOfLayerOrdering L π v).val : ℝ) < Fintype.card V :=
      Nat.cast_lt.mpr (linearLayoutOfLayerOrdering L π v).isLt
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π u).val,
      Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π v).val]
  constraint3_clearance u v := by
    rw [sub_zero]
    have hbound : |((linearLayoutOfLayerOrdering L π u).val : ℝ) -
        ((linearLayoutOfLayerOrdering L π v).val : ℝ)| ≤ (Fintype.card V : ℝ) := by
      rw [abs_le]
      have hu : ((linearLayoutOfLayerOrdering L π u).val : ℝ) < Fintype.card V :=
        Nat.cast_lt.mpr (linearLayoutOfLayerOrdering L π u).isLt
      have hv : ((linearLayoutOfLayerOrdering L π v).val : ℝ) < Fintype.card V :=
        Nat.cast_lt.mpr (linearLayoutOfLayerOrdering L π v).isLt
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π u).val,
        Nat.cast_nonneg (α := ℝ) (linearLayoutOfLayerOrdering L π v).val]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcard_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith

theorem mkStyle5Drawing_crossings {L : Layering G} (π : LayerOrdering L)
    (edgeMode : G.edgeSet → CylindricEdgeMode) :
    (mkStyle5Drawing π edgeMode).crossings =
      cylindricCombCrossings G (fun v ↦ (linearLayoutOfLayerOrdering L π v).val) edgeMode :=
  (mkStyle5Drawing π edgeMode).crossings_eq_comb

end CylindricStyle

/-! ### Markov locality across all five styles -/

section MarkovLocality

/-- Markov locality for layered drawings (Styles 1 and 3): edges introduced at layers at distance
`≥ 2` never cross. -/
theorem layeredCombCrosses_layer_dist_le_one {V α : Type*} [LinearOrder α] {G : SimpleGraph V}
    {L : Layering G} (pos : V → α) (side : G.edgeSet → ArcSide) {e₁ e₂ : G.edgeSet}
    (h : layeredCombCrosses L pos side e₁ e₂) :
    Nat.dist (L.edgeMaxLayer e₁).val (L.edgeMaxLayer e₂).val ≤ 1 := by
  rw [layeredCombCrosses_iff] at h
  rw [Nat.dist]
  split_ifs at h with h₁ h₂ h₃
  · rw [h.1]; omega
  · have s₂ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₂
    rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> (rw [heq]; omega)
  · have s₁ := L.edgeMaxLayer_eq_add_one_of_not_intralayer h₁
    rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> (rw [heq]; omega)
  · rw [h.1]; omega

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma endpoints_separated_of_layer_dist_ge_two {L : Layering G}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsLayerRespecting L σ)
    {e₁ e₂ : G.edgeSet} (hfar : (L.edgeMaxLayer e₁).val + 2 ≤ (L.edgeMaxLayer e₂).val) :
    chordHi (fun v ↦ (σ v).val) e₁.1 < chordLo (fun v ↦ (σ v).val) e₂.1 := by
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hspan₂ : Nat.dist (L.layer u₂).val (L.layer v₂).val ≤ 1 := L.span_le_one he₂
      rw [Nat.dist] at hspan₂
      have hm₁ : max (L.layer u₁).val (L.layer v₁).val =
          (L.edgeMaxLayer ⟨s(u₁, v₁), he₁⟩).val := by
        simp [Layering.edgeMaxLayer_mk, Fin.val_max]
      have hm₂ : max (L.layer u₂).val (L.layer v₂).val =
          (L.edgeMaxLayer ⟨s(u₂, v₂), he₂⟩).val := by
        simp [Layering.edgeMaxLayer_mk, Fin.val_max]
      have hlt : ∀ a ∈ ({u₁, v₁} : Set V), ∀ b ∈ ({u₂, v₂} : Set V), (σ a).val < (σ b).val := by
        intro a ha b hb
        have hlay : L.layer a < L.layer b := by
          change (L.layer a).val < (L.layer b).val
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
        exact hσ.lt_of_layer_lt hlay
      simp only [chordHi_mk, chordLo_mk, lt_min_iff, max_lt_iff]
      exact ⟨⟨hlt u₁ (Or.inl rfl) u₂ (Or.inl rfl), hlt v₁ (Or.inr rfl) u₂ (Or.inl rfl)⟩,
        ⟨hlt u₁ (Or.inl rfl) v₂ (Or.inr rfl), hlt v₁ (Or.inr rfl) v₂ (Or.inr rfl)⟩⟩

/-- Markov locality for arc diagrams (Styles 2 and 4): edges introduced at layers at distance
`≥ 2` never cross. -/
theorem arcCombCrosses_layer_dist_le_one {L : Layering G}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsLayerRespecting L σ)
    (side : G.edgeSet → ArcSide) {e₁ e₂ : G.edgeSet}
    (h : arcCombCrosses (fun v ↦ (σ v).val) side e₁ e₂) :
    Nat.dist (L.edgeMaxLayer e₁).val (L.edgeMaxLayer e₂).val ≤ 1 := by
  by_contra hfar
  rw [Nat.dist] at hfar
  rw [arcCombCrosses_iff] at h
  rcases h with ⟨_, hc⟩
  rw [isChordCrossing_iff] at hc
  have hcases : (L.edgeMaxLayer e₁).val + 2 ≤ (L.edgeMaxLayer e₂).val ∨
      (L.edgeMaxLayer e₂).val + 2 ≤ (L.edgeMaxLayer e₁).val := by omega
  rcases hcases with h12 | h21
  · have hsep := endpoints_separated_of_layer_dist_ge_two hσ h12
    rcases hc with ⟨_, hmid, _⟩ | ⟨hlo, _, _⟩
    · omega
    · have : chordLo (fun v ↦ (σ v).val) e₁.1 ≤ chordHi (fun v ↦ (σ v).val) e₁.1 := by
        rcases e₁ with ⟨e₁, _⟩
        induction e₁ using Sym2.ind with | _ u v => simp
      omega
  · have hsep := endpoints_separated_of_layer_dist_ge_two hσ h21
    rcases hc with ⟨hlo, _, _⟩ | ⟨_, hmid, _⟩
    · have : chordLo (fun v ↦ (σ v).val) e₂.1 ≤ chordHi (fun v ↦ (σ v).val) e₂.1 := by
        rcases e₂ with ⟨e₂, _⟩
        induction e₂ using Sym2.ind with | _ u v => simp
      omega
    · omega

/-- Markov locality for linear cylindric drawings (Style 5): edges introduced at layers at distance
`≥ 2` never cross. -/
theorem cylindricCombCrosses_layer_dist_le_one {L : Layering G}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsLayerRespecting L σ)
    (mode : G.edgeSet → CylindricEdgeMode) {e₁ e₂ : G.edgeSet}
    (h : cylindricCombCrosses (fun v ↦ (σ v).val) mode e₁ e₂) :
    Nat.dist (L.edgeMaxLayer e₁).val (L.edgeMaxLayer e₂).val ≤ 1 := by
  by_contra hfar
  rw [Nat.dist] at hfar
  have hle : ∀ e : G.edgeSet,
      chordLo (fun v ↦ (σ v).val) e.1 ≤ chordHi (fun v ↦ (σ v).val) e.1 := by
    intro ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp
  have hcases : (L.edgeMaxLayer e₁).val + 2 ≤ (L.edgeMaxLayer e₂).val ∨
      (L.edgeMaxLayer e₂).val + 2 ≤ (L.edgeMaxLayer e₁).val := by omega
  have hno : ∀ {a b : G.edgeSet},
      chordHi (fun v ↦ (σ v).val) a.1 < chordLo (fun v ↦ (σ v).val) b.1 →
      ¬ cylindricCombCrosses (fun v ↦ (σ v).val) mode a b := by
    intro a b hsep hc
    have ha := hle a
    have hb := hle b
    rw [cylindricCombCrosses_iff] at hc
    cases hm₁ : mode a <;> cases hm₂ : mode b <;>
      simp only [hm₁, hm₂, isChordCrossing_iff, cylTopPos_straightUp, cylTopPos_straightDown,
        cylBotPos_straightUp, cylBotPos_straightDown] at hc
    all_goals omega
  rcases hcases with h12 | h21
  · exact hno (endpoints_separated_of_layer_dist_ge_two hσ h12) h
  · exact hno (endpoints_separated_of_layer_dist_ge_two hσ h21)
      ((cylindricCombCrosses_symm _ mode).symm _ _ h)

/-- Local two-layer vertex position map at step `i` (`0 < i`), depending only on the permutations
of layers `i - 1` and `i` (and assigning `0` to all earlier layers `< i - 1`). -/
noncomputable def localLayerPos (L : Layering G) (i : Fin L.height) (hi : 0 < i.val)
    (πPrev : {v : V // L.layer v = ⟨i.val - 1, by omega⟩} ≃
      Fin (L.layerFinset ⟨i.val - 1, by omega⟩).card)
    (πCurr : {v : V // L.layer v = i} ≃ Fin (L.layerFinset i).card) (v : V) : ℕ :=
  if hprev : L.layer v = ⟨i.val - 1, by omega⟩ then
    1 + (πPrev ⟨v, hprev⟩).val
  else if hcurr : L.layer v = i then
    1 + (L.layerFinset ⟨i.val - 1, by omega⟩).card + (πCurr ⟨v, hcurr⟩).val
  else
    0

theorem localLayerPos_of_eq_prev {L : Layering G} (i : Fin L.height) (hi : 0 < i.val)
    (πPrev : {v : V // L.layer v = ⟨i.val - 1, by omega⟩} ≃
      Fin (L.layerFinset ⟨i.val - 1, by omega⟩).card)
    (πCurr : {v : V // L.layer v = i} ≃ Fin (L.layerFinset i).card)
    {v : V} (hp : L.layer v = ⟨i.val - 1, by omega⟩) :
    localLayerPos L i hi πPrev πCurr v = 1 + (πPrev ⟨v, hp⟩).val := by
  simp only [localLayerPos, hp, ↓reduceDIte]

theorem localLayerPos_of_eq_curr {L : Layering G} (i : Fin L.height) (hi : 0 < i.val)
    (πPrev : {v : V // L.layer v = ⟨i.val - 1, by omega⟩} ≃
      Fin (L.layerFinset ⟨i.val - 1, by omega⟩).card)
    (πCurr : {v : V // L.layer v = i} ≃ Fin (L.layerFinset i).card)
    {v : V} (hc : L.layer v = i) :
    localLayerPos L i hi πPrev πCurr v =
      1 + (L.layerFinset ⟨i.val - 1, by omega⟩).card + (πCurr ⟨v, hc⟩).val := by
  have hi_ne : i ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only at hval; omega
  simp only [localLayerPos, hc, hi_ne, ↓reduceDIte]

theorem localLayerPos_of_ne {L : Layering G} (i : Fin L.height) (hi : 0 < i.val)
    (πPrev : {v : V // L.layer v = ⟨i.val - 1, by omega⟩} ≃
      Fin (L.layerFinset ⟨i.val - 1, by omega⟩).card)
    (πCurr : {v : V // L.layer v = i} ≃ Fin (L.layerFinset i).card)
    {v : V} (hp : L.layer v ≠ ⟨i.val - 1, by omega⟩) (hc : L.layer v ≠ i) :
    localLayerPos L i hi πPrev πCurr v = 0 := by
  simp only [localLayerPos, hp, hc, ↓reduceDIte]

/-- Key locality lemma: for any pair of vertices `u, v` at layer `≤ i` that are not both strictly
before layer `i - 1`, `localLayerPos` agrees strictly with the global layout `σ` on `<`. -/
theorem localLayerPos_lt_iff {L : Layering G} (π : LayerOrdering L)
    (i : Fin L.height) (hi : 0 < i.val) {u v : V}
    (hu : (L.layer u).val ≤ i.val) (hv : (L.layer v).val ≤ i.val)
    (hnotboth : ¬ ((L.layer u).val < i.val - 1 ∧ (L.layer v).val < i.val - 1)) :
    localLayerPos L i hi (π ⟨i.val - 1, by omega⟩) (π i) u <
      localLayerPos L i hi (π ⟨i.val - 1, by omega⟩) (π i) v ↔
    (linearLayoutOfLayerOrdering L π u).val < (linearLayoutOfLayerOrdering L π v).val := by
  have hσ := isLayerRespecting_linearLayoutOfLayerOrdering L π
  unfold localLayerPos
  set prev : Fin L.height := ⟨i.val - 1, by omega⟩
  have hi_ne_prev : i ≠ prev := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only [prev] at hval; omega
  by_cases hu_prev : L.layer u = prev <;> by_cases hu_curr : L.layer u = i <;>
    by_cases hv_prev : L.layer v = prev <;> by_cases hv_curr : L.layer v = i
  all_goals try {
    exfalso
    have hval := congrArg Fin.val (hu_prev.symm.trans hu_curr)
    dsimp only [prev] at hval; omega
  }
  all_goals try {
    exfalso
    have hval := congrArg Fin.val (hv_prev.symm.trans hv_curr)
    dsimp only [prev] at hval; omega
  }
  all_goals simp only [hu_prev, hu_curr, hv_prev, hv_curr, hi_ne_prev, ↓reduceDIte]
  · have hlt := linearLayoutOfLayerOrdering_lt_iff_same_layer L π (hu_prev.trans hv_prev.symm)
    have hcu := layerOrdering_apply_val_eq π hu_prev
    have hcv := layerOrdering_apply_val_eq π hv_prev
    change (1 + (π prev ⟨u, hu_prev⟩).val < 1 + (π prev ⟨v, hv_prev⟩).val) ↔
      linearLayoutOfLayerOrdering L π u < linearLayoutOfLayerOrdering L π v
    rw [hlt, hcu, hcv]; omega
  · have hlt1 : L.layer u < L.layer v := by
      change (L.layer u).val < (L.layer v).val; rw [hu_prev, hv_curr]; dsimp only [prev]; omega
    have hlt2 : (π prev ⟨u, hu_prev⟩).val < (L.layerFinset ⟨i.val - 1, by omega⟩).card :=
      (π prev ⟨u, hu_prev⟩).isLt
    exact iff_of_true (by omega) (hσ.lt_of_layer_lt hlt1)
  · have hlt1 : L.layer v < L.layer u := by
      change (L.layer v).val < (L.layer u).val
      have : (L.layer v).val ≠ i.val - 1 := fun h ↦ hv_prev (Fin.ext h)
      have : (L.layer v).val ≠ i.val := fun h ↦ hv_curr (Fin.ext h)
      rw [hu_prev]; dsimp only [prev]; omega
    exact iff_of_false (by omega) (lt_asymm (hσ.lt_of_layer_lt hlt1))
  · have hlt1 : L.layer v < L.layer u := by
      change (L.layer v).val < (L.layer u).val; rw [hu_curr, hv_prev]; dsimp only [prev]; omega
    have hlt2 : (π prev ⟨v, hv_prev⟩).val < (L.layerFinset ⟨i.val - 1, by omega⟩).card :=
      (π prev ⟨v, hv_prev⟩).isLt
    exact iff_of_false (by omega) (lt_asymm (hσ.lt_of_layer_lt hlt1))
  · have hlt := linearLayoutOfLayerOrdering_lt_iff_same_layer L π (hu_curr.trans hv_curr.symm)
    have hcu := layerOrdering_apply_val_eq π hu_curr
    have hcv := layerOrdering_apply_val_eq π hv_curr
    change (1 + (L.layerFinset prev).card + (π i ⟨u, hu_curr⟩).val <
        1 + (L.layerFinset prev).card + (π i ⟨v, hv_curr⟩).val) ↔
      linearLayoutOfLayerOrdering L π u < linearLayoutOfLayerOrdering L π v
    rw [hlt, hcu, hcv]; omega
  · have hlt1 : L.layer v < L.layer u := by
      change (L.layer v).val < (L.layer u).val
      have : (L.layer v).val ≠ i.val - 1 := fun h ↦ hv_prev (Fin.ext h)
      have : (L.layer v).val ≠ i.val := fun h ↦ hv_curr (Fin.ext h)
      rw [hu_curr]; omega
    exact iff_of_false (by omega) (lt_asymm (hσ.lt_of_layer_lt hlt1))
  · have hlt1 : L.layer u < L.layer v := by
      change (L.layer u).val < (L.layer v).val
      have : (L.layer u).val ≠ i.val - 1 := fun h ↦ hu_prev (Fin.ext h)
      have : (L.layer u).val ≠ i.val := fun h ↦ hu_curr (Fin.ext h)
      rw [hv_prev]; dsimp only [prev]; omega
    exact iff_of_true (by omega) (hσ.lt_of_layer_lt hlt1)
  · have hlt1 : L.layer u < L.layer v := by
      change (L.layer u).val < (L.layer v).val
      have : (L.layer u).val ≠ i.val - 1 := fun h ↦ hu_prev (Fin.ext h)
      have : (L.layer u).val ≠ i.val := fun h ↦ hu_curr (Fin.ext h)
      rw [hv_curr]; omega
    exact iff_of_true (by omega) (hσ.lt_of_layer_lt hlt1)
  · exfalso
    have : (L.layer u).val ≠ i.val - 1 := fun h ↦ hu_prev (Fin.ext h)
    have : (L.layer u).val ≠ i.val := fun h ↦ hu_curr (Fin.ext h)
    have : (L.layer v).val ≠ i.val - 1 := fun h ↦ hv_prev (Fin.ext h)
    have : (L.layer v).val ≠ i.val := fun h ↦ hv_curr (Fin.ext h)
    exact hnotboth ⟨by omega, by omega⟩

end MarkovLocality

end Papers.arxiv_2607_06968

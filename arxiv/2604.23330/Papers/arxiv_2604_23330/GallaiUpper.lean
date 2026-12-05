module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Mathlib.Data.Finset.Basic

import CslibFrontier.Foundations.Analysis.Brouwer.KKMS
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gallai-Type Upper Bounds for Segments and Anti-Segments

This module formalizes Observation 3.2 (`main.tex:271-277`) and Open Question 1 with its
consequence remark (`conj:2lines`, `main.tex:594-598`) of `arXiv:2604.23330`.

All results are proved unconditionally under standard Lean axioms by first establishing both
cited planar Gallai-type theorems for finite families of nonempty compact connected sets:

* **Eckhoff (1973)**: `T(4) ⇒` pierceable by `2` lines, proved via the KKM lemma
  (`Cslib.Brouwer.exists_mem_iInter_of_kkmCover`) on `Δ³`.
* **McGinnis–Zerbib (2022)**: `T(3) ⇒` pierceable by `3` lines, proved via Shapley's KKMS
  theorem (`Cslib.Brouwer.exists_balanced_inter_of_kkmCover`) on `Δ⁵`.

Combining either theorem on the segment subfamily with a single far-away line non-parallel to all
anti-segments yields Observation 3.2.

## Main definitions

* `HasTkProperty`: the `T(k)` line-transversal property for families of planar sets.
* `PierceableBy`: existence of at most `p` lines piercing every set in a family.
* `OpenQuestionTwoLines`: Open Question 1 (`conj:2lines`, `main.tex:594-596`).

## Main results

* `exists_line_piercing_all_antiSegments`: one Euclidean line suffices to pierce any finite
  family of anti-segments.
* `eckhoff_two_lines_of_T4`: Eckhoff's `T(4) ⇒ 2` lines theorem for finite families of compact
  connected planar sets.
* `mcginnis_zerbib_three_lines_of_T3`: McGinnis–Zerbib's `T(3) ⇒ 3` lines theorem for finite
  families of compact connected planar sets.
* `obs_gallai_segments_antisegments`: Observation 3.2 (`main.tex:271-277`).
* `openQuestionTwoLines_implies_three_lines`: the remark at `main.tex:598`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_23330

/-! ### `T(k)` property and `p`-pierceability -/

/-- A family `F` of subsets of `ℝ²` has the `T(k)` property if every finite subfamily of size at
most `k` is pierced by a single line. -/
@[expose] def HasTkProperty (k : ℕ) (F : Set (Set Pt)) : Prop :=
  ∀ G : Finset (Set Pt), (G : Set (Set Pt)) ⊆ F → G.card ≤ k →
    ∃ ℓ : Line2D, ∀ S ∈ G, ℓ.Pierces S

/-- A family `F` of subsets of `ℝ²` is pierceable by `p` lines if there exist at most `p` lines
collectively intersecting every member of `F`. -/
@[expose] def PierceableBy (p : ℕ) (F : Set (Set Pt)) : Prop :=
  ∃ L : Finset Line2D, L.card ≤ p ∧ ∀ S ∈ F, ∃ ℓ ∈ L, ℓ.Pierces S

theorem hasTkProperty_mono {k : ℕ} {F₁ F₂ : Set (Set Pt)} (hsub : F₁ ⊆ F₂)
    (h : HasTkProperty k F₂) : HasTkProperty k F₁ :=
  fun G hG hcard ↦ h G (hG.trans hsub) hcard

theorem pierceableBy_mono {p₁ p₂ : ℕ} {F₁ F₂ : Set (Set Pt)} (hp : p₁ ≤ p₂) (hsub : F₁ ⊆ F₂)
    (h : PierceableBy p₁ F₂) : PierceableBy p₂ F₁ := by
  obtain ⟨L, hcard, hpierce⟩ := h
  exact ⟨L, hcard.trans hp, fun S hS ↦ hpierce S (hsub hS)⟩

theorem pierceableBy_union {p₁ p₂ : ℕ} {F₁ F₂ : Set (Set Pt)}
    (h₁ : PierceableBy p₁ F₁) (h₂ : PierceableBy p₂ F₂) :
    PierceableBy (p₁ + p₂) (F₁ ∪ F₂) := by
  classical
  obtain ⟨L₁, hc₁, hp₁⟩ := h₁
  obtain ⟨L₂, hc₂, hp₂⟩ := h₂
  refine ⟨L₁ ∪ L₂, (Finset.card_union_le L₁ L₂).trans (Nat.add_le_add hc₁ hc₂), fun S hS ↦ ?_⟩
  rcases hS with hS₁ | hS₂
  · obtain ⟨ℓ, hℓ, hp⟩ := hp₁ S hS₁
    exact ⟨ℓ, Finset.mem_union_left L₂ hℓ, hp⟩
  · obtain ⟨ℓ, hℓ, hp⟩ := hp₂ S hS₂
    exact ⟨ℓ, Finset.mem_union_right L₁ hℓ, hp⟩

theorem hasTkProperty_three_iff (F : Set (Set Pt)) :
    HasTkProperty 3 F ↔
      ∀ S₁ ∈ F, ∀ S₂ ∈ F, ∀ S₃ ∈ F,
        ∃ ℓ : Line2D, ℓ.Pierces S₁ ∧ ℓ.Pierces S₂ ∧ ℓ.Pierces S₃ := by
  classical
  constructor
  · intro h S₁ h₁ S₂ h₂ S₃ h₃
    let G : Finset (Set Pt) := {S₁, S₂, S₃}
    have hG : (G : Set (Set Pt)) ⊆ F := by
      intro S hS; simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hS; rcases hS with rfl | rfl | rfl <;> assumption
    have hcard : G.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    obtain ⟨ℓ, hℓ⟩ := h G hG hcard
    exact ⟨ℓ, hℓ S₁ (by simp [G]), hℓ S₂ (by simp [G]), hℓ S₃ (by simp [G])⟩
  · intro h G hG hcard
    have hlen : G.toList.length ≤ 3 := by rwa [Finset.length_toList]
    have hmem : ∀ S, S ∈ G ↔ S ∈ G.toList := fun S ↦ (Finset.mem_toList).symm
    match hL : G.toList with
    | [] => exact ⟨Line2D.horizontal 0, fun S hS ↦ by simp [hmem, hL] at hS⟩
    | [a] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      obtain ⟨ℓ, h1, -, -⟩ := h a ha a ha a ha
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_singleton] at hS; exact hS ▸ h1⟩
    | [a, b] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      have hb : b ∈ F := hG ((hmem b).2 (by simp [hL]))
      obtain ⟨ℓ, h1, h2, -⟩ := h a ha b hb b hb
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl <;> assumption⟩
    | [a, b, c] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      have hb : b ∈ F := hG ((hmem b).2 (by simp [hL]))
      have hc : c ∈ F := hG ((hmem c).2 (by simp [hL]))
      obtain ⟨ℓ, h1, h2, h3⟩ := h a ha b hb c hc
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl <;> assumption⟩
    | _ :: _ :: _ :: _ :: _ => simp [hL] at hlen; omega

theorem hasTkProperty_four_iff (F : Set (Set Pt)) :
    HasTkProperty 4 F ↔
      ∀ S₁ ∈ F, ∀ S₂ ∈ F, ∀ S₃ ∈ F, ∀ S₄ ∈ F,
        ∃ ℓ : Line2D, ℓ.Pierces S₁ ∧ ℓ.Pierces S₂ ∧ ℓ.Pierces S₃ ∧ ℓ.Pierces S₄ := by
  classical
  constructor
  · intro h S₁ h₁ S₂ h₂ S₃ h₃ S₄ h₄
    let G : Finset (Set Pt) := {S₁, S₂, S₃, S₄}
    have hG : (G : Set (Set Pt)) ⊆ F := by
      intro S hS; simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hS; rcases hS with rfl | rfl | rfl | rfl <;> assumption
    have hcard : G.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    obtain ⟨ℓ, hℓ⟩ := h G hG hcard
    exact ⟨ℓ, hℓ S₁ (by simp [G]), hℓ S₂ (by simp [G]),
      hℓ S₃ (by simp [G]), hℓ S₄ (by simp [G])⟩
  · intro h G hG hcard
    have hlen : G.toList.length ≤ 4 := by rwa [Finset.length_toList]
    have hmem : ∀ S, S ∈ G ↔ S ∈ G.toList := fun S ↦ (Finset.mem_toList).symm
    match hL : G.toList with
    | [] => exact ⟨Line2D.horizontal 0, fun S hS ↦ by simp [hmem, hL] at hS⟩
    | [a] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      obtain ⟨ℓ, h1, -, -, -⟩ := h a ha a ha a ha a ha
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_singleton] at hS; exact hS ▸ h1⟩
    | [a, b] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      have hb : b ∈ F := hG ((hmem b).2 (by simp [hL]))
      obtain ⟨ℓ, h1, h2, -, -⟩ := h a ha b hb b hb b hb
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl <;> assumption⟩
    | [a, b, c] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      have hb : b ∈ F := hG ((hmem b).2 (by simp [hL]))
      have hc : c ∈ F := hG ((hmem c).2 (by simp [hL]))
      obtain ⟨ℓ, h1, h2, h3, -⟩ := h a ha b hb c hc c hc
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl <;> assumption⟩
    | [a, b, c, d] =>
      have ha : a ∈ F := hG ((hmem a).2 (by simp [hL]))
      have hb : b ∈ F := hG ((hmem b).2 (by simp [hL]))
      have hc : c ∈ F := hG ((hmem c).2 (by simp [hL]))
      have hd : d ∈ F := hG ((hmem d).2 (by simp [hL]))
      obtain ⟨ℓ, h1, h2, h3, h4⟩ := h a ha b hb c hc d hd
      exact ⟨ℓ, fun S hS ↦ by
        rw [hmem, hL] at hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> assumption⟩
    | _ :: _ :: _ :: _ :: _ :: _ => simp [hL] at hlen; omega

/-! ### Piercing all anti-segments with a single Euclidean line -/

private theorem abs_coord_le_norm (p : Pt) : |p 0| ≤ ‖p‖ ∧ |p 1| ≤ ‖p‖ := by
  have hsq := norm_sq_pt p
  have h0 : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [sq_abs, hsq]; linarith [sq_nonneg (p 1)]
  have h1 : |p 1| ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [sq_abs, hsq]; linarith [sq_nonneg (p 0)]
  exact ⟨le_of_sq_le_sq h0 (norm_nonneg p), le_of_sq_le_sq h1 (norm_nonneg p)⟩

/-- Any finite family of anti-segments in `ℝ²` can be pierced by a single Euclidean line (placed
far outside the bounding ball of the complement segments, with slope avoiding all supporting-line
slopes; cf. `main.tex:269`). -/
theorem exists_line_piercing_all_antiSegments (A : Finset AntiSegment2D) :
    ∃ ℓ : Line2D, ∀ a ∈ A, ℓ.Pierces a.toSet := by
  classical
  let B : ℝ := 1 + ∑ a ∈ A, (‖a.comp.p‖ + ‖a.comp.q‖)
  have hB_pos : 0 < B := by
    dsimp [B]
    have hsum : 0 ≤ ∑ a ∈ A, (‖a.comp.p‖ + ‖a.comp.q‖) :=
      Finset.sum_nonneg fun a _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hB_bound : ∀ a ∈ A, ∀ x ∈ a.comp.toClosedSet, ‖x‖ < B := by
    intro a ha x hx
    rw [Segment2D.toClosedSet_eq_segment, segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    have h1t : 0 ≤ 1 - t := by linarith
    have hnorm : ‖(1 - t) • a.comp.p + t • a.comp.q‖ ≤ ‖a.comp.p‖ + ‖a.comp.q‖ := by
      calc ‖(1 - t) • a.comp.p + t • a.comp.q‖
          ≤ ‖(1 - t) • a.comp.p‖ + ‖t • a.comp.q‖ := norm_add_le _ _
        _ = (1 - t) * ‖a.comp.p‖ + t * ‖a.comp.q‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
        _ ≤ 1 * ‖a.comp.p‖ + 1 * ‖a.comp.q‖ := by
            nlinarith [norm_nonneg a.comp.p, norm_nonneg a.comp.q]
        _ = ‖a.comp.p‖ + ‖a.comp.q‖ := by ring
    have hle : ‖a.comp.p‖ + ‖a.comp.q‖ ≤ ∑ b ∈ A, (‖b.comp.p‖ + ‖b.comp.q‖) :=
      Finset.single_le_sum (f := fun b : AntiSegment2D ↦ ‖b.comp.p‖ + ‖b.comp.q‖)
        (fun b _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) ha
    dsimp [B]; linarith
  let bad : Finset ℝ := A.image fun a ↦ -a.comp.supportingLine.a / a.comp.supportingLine.b
  obtain ⟨m, -, hm_not⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finset bad
  let R : ℝ := B * (|m| + 1) + 1
  let ℓ : Line2D := ⟨m, -1, R, Or.inr (by norm_num)⟩
  refine ⟨ℓ, fun a ha ↦ ?_⟩
  set ℓa := a.comp.supportingLine
  have hdet : -ℓa.a - m * ℓa.b ≠ 0 := by
    intro hzero
    by_cases hb : ℓa.b = 0
    · rw [hb, mul_zero, sub_zero, neg_eq_zero] at hzero
      rcases ℓa.nondegenerate with hne | hne
      · exact hne hzero
      · exact hne hb
    · apply hm_not
      refine Finset.mem_image.2 ⟨a, ha, ?_⟩
      rw [div_eq_iff hb]
      linarith
  let d := -ℓa.a - m * ℓa.b
  let q : Pt := mkPt ((-ℓa.c - ℓa.b * R) / d) ((ℓa.a * R - m * ℓa.c) / d)
  have hqℓ : q ∈ ℓ.toSet := by
    rw [Line2D.mem_toSet_iff]
    simp only [ℓ, q, mkPt_zero, mkPt_one]
    have hd : d ≠ 0 := hdet
    field_simp [hd]
    dsimp [d]; ring
  have hqℓa : q ∈ ℓa.toSet := by
    rw [Line2D.mem_toSet_iff]
    simp only [q, mkPt_zero, mkPt_one]
    have hd : d ≠ 0 := hdet
    field_simp [hd]
    dsimp [d]; ring
  have hq_norm : B < ‖q‖ := by
    have hqeq : m * q 0 - q 1 = R := by
      have h := (Line2D.mem_toSet_iff ℓ q).1 hqℓ
      simp only [ℓ] at h; linarith
    have habs : R ≤ (|m| + 1) * ‖q‖ := by
      have hRpos : 0 ≤ R := by dsimp [R]; positivity
      have htri : |m * q 0 - q 1| ≤ |m| * |q 0| + |q 1| := by
        calc |m * q 0 - q 1| = |m * q 0 + -q 1| := by ring_nf
          _ ≤ |m * q 0| + |-q 1| := abs_add_le _ _
          _ = |m| * |q 0| + |q 1| := by rw [abs_mul, abs_neg]
      have ⟨hc0, hc1⟩ := abs_coord_le_norm q
      calc R = |R| := (abs_of_nonneg hRpos).symm
        _ = |m * q 0 - q 1| := by rw [hqeq]
        _ ≤ |m| * |q 0| + |q 1| := htri
        _ ≤ |m| * ‖q‖ + ‖q‖ := by nlinarith [abs_nonneg m]
        _ = (|m| + 1) * ‖q‖ := by ring
    have hm1 : 0 < |m| + 1 := by positivity
    have hlt : B * (|m| + 1) < (|m| + 1) * ‖q‖ := by dsimp [R] at habs; linarith
    nlinarith
  have hq_not_closed : q ∉ a.comp.toClosedSet := fun hmem ↦
    not_lt_of_ge hq_norm.le (hB_bound a ha q hmem)
  refine ⟨q, hqℓ, ?_⟩
  cases hflag : a.openComplement
  · rw [AntiSegment2D.toSet_openComplement_false hflag]
    exact ⟨hqℓa, hq_not_closed⟩
  · rw [AntiSegment2D.toSet_openComplement_true hflag]
    exact ⟨hqℓa, fun hopen ↦ hq_not_closed (a.comp.toOpenSet_subset_toClosedSet hopen)⟩

/-! ### Smooth unit-normal chords on the unit disk -/

/-- Smooth unit-normal signed distance function for the chord connecting `(cos α, sin α)` and
`(cos β, sin β)` on `S¹`:
`chordVal α β p = p₀ cos((α + β)/2) + p₁ sin((α + β)/2) - cos((β - α)/2)`.
Positive on the open cap bounded by the CCW arc `[α, β]`. -/
private def chordVal (α β : ℝ) (p : Pt) : ℝ :=
  p 0 * Real.cos ((α + β) / 2) + p 1 * Real.sin ((α + β) / 2) - Real.cos ((β - α) / 2)

private theorem chordVal_swap (α β : ℝ) (p : Pt) :
    chordVal β (α + 2 * Real.pi) p = -chordVal α β p := by
  dsimp [chordVal]
  have h1 : (β + (α + 2 * Real.pi)) / 2 = (α + β) / 2 + Real.pi := by ring
  have h2 : (α + 2 * Real.pi - β) / 2 = Real.pi - (β - α) / 2 := by ring
  rw [h1, h2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_sub]
  ring

private theorem chordVal_add_two_pi (α β : ℝ) (p : Pt) :
    chordVal (α + 2 * Real.pi) (β + 2 * Real.pi) p = chordVal α β p := by
  dsimp [chordVal]
  have h1 : (α + 2 * Real.pi + (β + 2 * Real.pi)) / 2 = (α + β) / 2 + 2 * Real.pi := by ring
  have h2 : (β + 2 * Real.pi - (α + 2 * Real.pi)) / 2 = (β - α) / 2 := by ring
  rw [h1, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Core trigonometric identity: if `α ≤ β ≤ γ ≤ α + 2π` and `‖p‖ < 1`, then the strict cap of
`[α, β]` is contained in the strict cap of `[α, γ]` (both `≥ 0 → ≥ 0` and `> 0 → > 0`). -/
private theorem chordVal_mono_right {α β γ : ℝ} {p : Pt} (hp : ‖p‖ < 1)
    (h1 : α ≤ β) (h2 : β ≤ γ) (h3 : γ ≤ α + 2 * Real.pi) :
    (0 < chordVal α β p → 0 < chordVal α γ p) ∧
    (0 ≤ chordVal α β p → 0 ≤ chordVal α γ p) := by
  set x : ℝ := p 0 * Real.cos α + p 1 * Real.sin α
  set y : ℝ := -p 0 * Real.sin α + p 1 * Real.cos α
  have hxy_sq : x ^ 2 + y ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_pt]
    dsimp [x, y]
    have hcs := Real.sin_sq_add_cos_sq α
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hx_lt : x < 1 := by
    have hsq : x ^ 2 < 1 := by nlinarith [sq_nonneg y, norm_nonneg p]
    nlinarith [sq_nonneg (x - 1)]
  set b : ℝ := (β - α) / 2
  set c : ℝ := (γ - α) / 2
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hbc : b ≤ c := by dsimp [b, c]; linarith
  have hc_pi : c ≤ Real.pi := by dsimp [c]; linarith
  have hE1 : chordVal α β p = (x - 1) * Real.cos b + y * Real.sin b := by
    dsimp [chordVal, x, y, b]
    have hsum : (α + β) / 2 = α + (β - α) / 2 := by ring
    rw [hsum, Real.cos_add, Real.sin_add]
    ring
  have hE2 : chordVal α γ p = (x - 1) * Real.cos c + y * Real.sin c := by
    dsimp [chordVal, x, y, c]
    have hsum : (α + γ) / 2 = α + (γ - α) / 2 := by ring
    rw [hsum, Real.cos_add, Real.sin_add]
    ring
  have hid : Real.sin c * chordVal α β p - Real.sin b * chordVal α γ p =
      (x - 1) * Real.sin (c - b) := by
    rw [hE1, hE2, Real.sin_sub]
    ring
  have hstep : ∀ (hpos : (0 < chordVal α β p ∧ chordVal α γ p ≤ 0) ∨
      (0 ≤ chordVal α β p ∧ chordVal α γ p < 0)), False := by
    intro hpos
    rcases eq_or_lt_of_le hbc with heq | hlt
    · have hEq : chordVal α β p = chordVal α γ p := by rw [hE1, hE2, heq]
      rcases hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
    · rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
      · have hval : chordVal α β p = x - 1 := by
          rw [hE1, ← hb_eq, Real.cos_zero, Real.sin_zero]; ring
        rcases hpos with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
      · rcases eq_or_lt_of_le hc_pi with hc_eq | hc_lt
        · have hval : chordVal α γ p = 1 - x := by
            rw [hE2, hc_eq, Real.cos_pi, Real.sin_pi]; ring
          rcases hpos with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith
        · have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb_pos (by linarith)
          have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi (by linarith) hc_lt
          have hscb : 0 < Real.sin (c - b) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hrhs : (x - 1) * Real.sin (c - b) < 0 := mul_neg_of_neg_of_pos (by linarith) hscb
          rcases hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  exact ⟨fun h ↦ by by_contra hle; exact hstep (Or.inl ⟨h, not_lt.1 hle⟩),
         fun h ↦ by by_contra hlt; exact hstep (Or.inr ⟨h, not_le.1 hlt⟩)⟩

/-- Disjoint arcs on `S¹` produce disjoint positive caps on the open unit disk `D°`. -/
private theorem chordVal_disjoint_caps {α₁ β₁ α₂ β₂ : ℝ} {p : Pt} (hp : ‖p‖ < 1)
    (h1 : α₁ ≤ β₁) (h2 : β₁ ≤ α₂) (h3 : α₂ ≤ β₂) (h4 : β₂ ≤ α₁ + 2 * Real.pi)
    (hp1 : 0 < chordVal α₁ β₁ p) (hp2 : 0 < chordVal α₂ β₂ p) : False := by
  -- First enlarge [α₂, β₂] to [α₂, α₁ + 2π], then compare via swap with [β₁, α₁ + 2π].
  have hA : 0 < chordVal α₂ (α₁ + 2 * Real.pi) p :=
    (chordVal_mono_right hp h3 h4 (by linarith)).1 hp2
  -- Swap [α₂, α₁ + 2π] and [β₁, α₁ + 2π]: we have α₁ + 2π ≤ β₁ + 2π ≤ α₂ + 2π ≤ α₁ + 4π.
  have hB : chordVal (α₁ + 2 * Real.pi) (α₂ + 2 * Real.pi) p < 0 := by
    have hs := chordVal_swap α₂ (α₁ + 2 * Real.pi) p
    have heq : α₂ + 2 * Real.pi = α₂ + 2 * Real.pi := rfl
    linarith
  have hC : 0 < chordVal (α₁ + 2 * Real.pi) (β₁ + 2 * Real.pi) p := by
    rwa [chordVal_add_two_pi]
  have hD : 0 < chordVal (α₁ + 2 * Real.pi) (α₂ + 2 * Real.pi) p :=
    (chordVal_mono_right hp (by linarith) (by linarith) (by linarith)).1 hC
  linarith

/-! ### Scaling and compactness margin -/

/-- A unit-normal line `x cos θ + y sin θ = t`. -/
private def unitLine (θ t : ℝ) : Line2D where
  a := Real.cos θ
  b := Real.sin θ
  c := t
  nondegenerate := by
    by_contra h
    push Not at h
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [h.1, h.2] at hcs
    norm_num at hcs

/-- Constant-sign lemma for a continuous function bounded away from zero on a preconnected set. -/
private theorem const_sign_of_abs_ge {K : Set Pt} (hconn : IsPreconnected K) {f : Pt → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (habs : ∀ y ∈ K, ε ≤ |f y|) :
    (∀ y ∈ K, ε ≤ f y) ∨ (∀ y ∈ K, f y ≤ -ε) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨y₁, hy₁K, hy₁⟩, ⟨y₂, hy₂K, hy₂⟩⟩ := hnot
  have hy₁_neg : f y₁ < 0 := by
    have h := habs y₁ hy₁K
    rcases le_total (f y₁) 0 with hle | hge
    · rw [abs_of_nonpos hle] at h; linarith
    · rw [abs_of_nonneg hge] at h; linarith
  have hy₂_pos : 0 < f y₂ := by
    have h := habs y₂ hy₂K
    rcases le_total (f y₂) 0 with hle | hge
    · rw [abs_of_nonpos hle] at h; linarith
    · rw [abs_of_nonneg hge] at h; linarith
  have hU : IsOpen {y : Pt | 0 < f y} := isOpen_lt continuous_const hf
  have hV : IsOpen {y : Pt | f y < 0} := isOpen_lt hf continuous_const
  have hsub : K ⊆ {y : Pt | 0 < f y} ∪ {y : Pt | f y < 0} := fun y hy ↦ by
    have h := habs y hy
    rcases lt_or_gt_of_ne (show f y ≠ 0 by intro hz; rw [hz, abs_zero] at h; linarith) with
      hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  obtain ⟨z, -, hzU, hzV⟩ := hconn _ _ hU hV hsub ⟨y₂, hy₂K, hy₂_pos⟩ ⟨y₁, hy₁K, hy₁_neg⟩
  simp only [Set.mem_ofPred_eq] at hzU hzV
  linarith

/-- Compactness margin lemma: if a finite family `F` of compact subsets of the open unit disk is
not pierceable by `p` lines, then there exists `ε > 0` such that for any `p` unit-normal lines,
some member `K ∈ F` stays at distance at least `ε` from all `p` lines. -/
private theorem exists_margin_of_not_pierceable {p : ℕ} (F : Finset (Set Pt))
    (hcomp : ∀ K ∈ F, IsCompact K)
    (hball : ∀ K ∈ F, ∀ y ∈ K, ‖y‖ < 1)
    (hnot : ¬PierceableBy p (F : Set (Set Pt))) :
    ∃ ε > 0, ∀ (θ t : Fin p → ℝ), ∃ K ∈ F, ∀ (j : Fin p), ∀ y ∈ K,
      ε ≤ |y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j) - t j| := by
  classical
  by_contra hall
  push Not at hall
  -- For each n : ℕ, choose θ_n, t_n missing by < 1 / (n + 2)
  have hex : ∀ n : ℕ, ∃ x : Fin p → ℝ × ℝ,
      (∀ j, (x j).1 ∈ Set.Icc 0 (2 * Real.pi) ∧ (x j).2 ∈ Set.Icc (-2 : ℝ) 2) ∧
      ∀ K ∈ F, ∃ j : Fin p, ∃ y ∈ K,
        |y 0 * Real.cos (x j).1 + y 1 * Real.sin (x j).1 - (x j).2| <
          1 / ((n : ℝ) + 2) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    obtain ⟨θ, t, hmiss⟩ := hall (1 / ((n : ℝ) + 2)) hε
    let twoPi : ℝ := 2 * Real.pi
    have h2pi : 0 < twoPi := by dsimp [twoPi]; positivity
    let θ' : Fin p → ℝ := fun j ↦ θ j - (Int.floor (θ j / twoPi) : ℝ) * twoPi
    let t' : Fin p → ℝ := fun j ↦ max (-2) (min 2 (t j))
    refine ⟨fun j ↦ (θ' j, t' j), fun j ↦ ⟨?_, ?_⟩, fun K hK ↦ ?_⟩
    · have hfl := Int.floor_le (θ j / twoPi)
      have hlt := Int.lt_floor_add_one (θ j / twoPi)
      have hle1 : (Int.floor (θ j / twoPi) : ℝ) * twoPi ≤ θ j :=
        (le_div_iff₀ h2pi).1 hfl
      have hle2 : θ j < ((Int.floor (θ j / twoPi) : ℝ) + 1) * twoPi :=
        (div_lt_iff₀ h2pi).1 hlt
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ', twoPi] at *; linarith⟩
    · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · obtain ⟨j, y, hyK, hy⟩ := hmiss K hK
      have hcos : Real.cos (θ' j) = Real.cos (θ j) := by
        dsimp [θ', twoPi]
        rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
        exact Real.cos_add_int_mul_two_pi (θ j) _
      have hsin : Real.sin (θ' j) = Real.sin (θ j) := by
        dsimp [θ', twoPi]
        rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
        exact Real.sin_add_int_mul_two_pi (θ j) _
      have hdot_le : |y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j)| < 1 := by
        have hcs : (y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j)) ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [norm_sq_pt]
          have h1 := Real.sin_sq_add_cos_sq (θ j)
          nlinarith [sq_nonneg (y 0 * Real.sin (θ j) - y 1 * Real.cos (θ j))]
        have hlt1 : (y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j)) ^ 2 < 1 ^ 2 := by
          have hy1 := hball K hK y hyK
          nlinarith [norm_nonneg y]
        rw [← sq_abs] at hlt1
        nlinarith [abs_nonneg (y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j))]
      have ht_bound : |t j| ≤ 2 := by
        have hhalf : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have htri : |t j| ≤ |y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j)| +
            |y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j) - t j| := by
          have := abs_sub (y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j))
            (y 0 * Real.cos (θ j) + y 1 * Real.sin (θ j) - t j)
          simpa using this
        linarith
      have hteq : t' j = t j := by
        dsimp [t']
        rw [abs_le] at ht_bound
        rw [min_eq_right ht_bound.2, max_eq_right ht_bound.1]
      exact ⟨j, y, hyK, by dsimp only; rw [hcos, hsin, hteq]; exact hy⟩
  choose x hx_mem hx_miss using hex
  let Box : Set (Fin p → ℝ × ℝ) :=
    Set.pi Set.univ fun _ : Fin p ↦ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-2 : ℝ) 2
  have hBox : IsCompact Box :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_Icc
  have hx_in : ∀ n, x n ∈ Box := fun n j _ ↦ hx_mem n j
  obtain ⟨xStar, -, φ, hφ_mono, hφ_lim⟩ := hBox.tendsto_subseq hx_in
  let L : Finset Line2D := Finset.univ.image fun j : Fin p ↦ unitLine (xStar j).1 (xStar j).2
  apply hnot
  refine ⟨L, (Finset.card_image_le).trans (by simp), fun K hK ↦ ?_⟩
  have hKF : K ∈ F := hK
  have hchoose : ∀ m : ℕ, ∃ jy : Fin p × Pt, jy.2 ∈ K ∧
      |jy.2 0 * Real.cos (x (φ m) jy.1).1 + jy.2 1 * Real.sin (x (φ m) jy.1).1 -
        (x (φ m) jy.1).2| < 1 / ((φ m : ℝ) + 2) := by
    intro m
    obtain ⟨j, y, hyK, hy⟩ := hx_miss (φ m) K hKF
    exact ⟨(j, y), hyK, hy⟩
  choose jy hjyK hjy_lt using hchoose
  have hProdComp : IsCompact ((Set.univ : Set (Fin p)) ×ˢ K) :=
    isCompact_univ.prod (hcomp K hKF)
  obtain ⟨⟨jStar, yStar⟩, ⟨-, hyStarK⟩, ψ, hψ_mono, hψ_lim⟩ :=
    hProdComp.tendsto_subseq (fun m ↦ ⟨Set.mem_univ _, hjyK m⟩)
  have hj_lim : Filter.Tendsto (fun k ↦ (jy (ψ k)).1) Filter.atTop (nhds jStar) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hy_lim : Filter.Tendsto (fun k ↦ (jy (ψ k)).2) Filter.atTop (nhds yStar) :=
    continuous_snd.continuousAt.tendsto.comp hψ_lim
  have hj_ev : ∀ᶠ k in Filter.atTop, (jy (ψ k)).1 = jStar :=
    Filter.tendsto_pure.1 (by rwa [nhds_discrete] at hj_lim)
  have hx_lim_j : Filter.Tendsto (fun k ↦ x (φ (ψ k)) jStar) Filter.atTop (nhds (xStar jStar)) :=
    ((continuous_apply jStar).continuousAt.tendsto.comp hφ_lim).comp hψ_mono.tendsto_atTop
  have hval_lim : Filter.Tendsto
      (fun k ↦ |(jy (ψ k)).2 0 * Real.cos (x (φ (ψ k)) jStar).1 +
        (jy (ψ k)).2 1 * Real.sin (x (φ (ψ k)) jStar).1 - (x (φ (ψ k)) jStar).2|)
      Filter.atTop
      (nhds |yStar 0 * Real.cos (xStar jStar).1 +
        yStar 1 * Real.sin (xStar jStar).1 - (xStar jStar).2|) := by
    have h0 : Filter.Tendsto (fun k ↦ (jy (ψ k)).2 0) Filter.atTop (nhds (yStar 0)) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.tendsto.comp hy_lim
    have h1 : Filter.Tendsto (fun k ↦ (jy (ψ k)).2 1) Filter.atTop (nhds (yStar 1)) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.tendsto.comp hy_lim
    have hc : Filter.Tendsto (fun k ↦ Real.cos (x (φ (ψ k)) jStar).1) Filter.atTop
        (nhds (Real.cos (xStar jStar).1)) :=
      (Real.continuous_cos.comp continuous_fst).continuousAt.tendsto.comp hx_lim_j
    have hs : Filter.Tendsto (fun k ↦ Real.sin (x (φ (ψ k)) jStar).1) Filter.atTop
        (nhds (Real.sin (xStar jStar).1)) :=
      (Real.continuous_sin.comp continuous_fst).continuousAt.tendsto.comp hx_lim_j
    have ht : Filter.Tendsto (fun k ↦ (x (φ (ψ k)) jStar).2) Filter.atTop
        (nhds (xStar jStar).2) :=
      continuous_snd.continuousAt.tendsto.comp hx_lim_j
    exact (((h0.mul hc).add (h1.mul hs)).sub ht).abs
  have hzero_lim : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ (ψ k) : ℝ) + 2))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    exact hsub.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hle0 : |yStar 0 * Real.cos (xStar jStar).1 +
      yStar 1 * Real.sin (xStar jStar).1 - (xStar jStar).2| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hval_lim hzero_lim ?_
    filter_upwards [hj_ev] with k hk
    have hlt := hjy_lt (ψ k)
    rw [hk] at hlt
    exact hlt.le
  have heq0 : yStar 0 * Real.cos (xStar jStar).1 +
      yStar 1 * Real.sin (xStar jStar).1 - (xStar jStar).2 = 0 :=
    abs_nonpos_iff.1 hle0
  refine ⟨unitLine (xStar jStar).1 (xStar jStar).2,
    Finset.mem_image.2 ⟨jStar, Finset.mem_univ _, rfl⟩,
    yStar, ?_, hyStarK⟩
  rw [Line2D.mem_toSet_iff]
  dsimp [unitLine]; linarith

/-- Scaling a family of subsets of `ℝ²` by a nonzero scalar `c` preserves `HasTkProperty` and
`PierceableBy`. -/
private theorem scale_family_into_ball (F : Finset (Set Pt))
    (hcomp : ∀ K ∈ F, IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ K ∈ F, ∀ y ∈ K, ‖c • y‖ < 1 := by
  have hbd : ∀ K ∈ F, ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ K, ‖y‖ ≤ R := by
    intro K hK
    obtain ⟨R, hR⟩ := (hcomp K hK).isBounded.subset_closedBall (0 : Pt)
    refine ⟨max 0 R, le_max_left _ _, fun y hy ↦ ?_⟩
    have hmem := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right _ _)
  choose R hR0 hR using hbd
  let M : ℝ := 1 + ∑ K ∈ F.attach, R K.1 K.2
  have hM : 0 < M := by
    dsimp [M]
    have hsum : 0 ≤ ∑ K ∈ F.attach, R K.1 K.2 :=
      Finset.sum_nonneg fun K _ ↦ hR0 K.1 K.2
    linarith
  refine ⟨M⁻¹, inv_pos.mpr hM, fun K hK y hy ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_lt_iff₀ hM, mul_one]
  have hle : R K hK ≤ ∑ K' ∈ F.attach, R K'.1 K'.2 :=
    Finset.single_le_sum (f := fun K' : {K // K ∈ F} ↦ R K'.1 K'.2)
      (fun K' _ ↦ hR0 K'.1 K'.2) (Finset.mem_attach F ⟨K, hK⟩)
  have hyR := hR K hK y hy
  dsimp [M]; linarith

private theorem scale_line_pierces {c : ℝ} (hc : 0 < c) (ℓ : Line2D) (K : Set Pt) :
    ℓ.Pierces ((fun y : Pt ↦ c • y) '' K) ↔
      (⟨ℓ.a * c, ℓ.b * c, ℓ.c, by
        rcases ℓ.nondegenerate with h | h
        · exact Or.inl (mul_ne_zero h hc.ne')
        · exact Or.inr (mul_ne_zero h hc.ne')⟩ : Line2D).Pierces K := by
  constructor
  · rintro ⟨_, hℓ, y, hyK, rfl⟩
    refine ⟨y, ?_, hyK⟩
    rw [Line2D.mem_toSet_iff] at hℓ ⊢
    simp only [PiLp.smul_apply, smul_eq_mul] at hℓ
    linarith
  · rintro ⟨y, hℓ, hyK⟩
    refine ⟨c • y, ?_, y, hyK, rfl⟩
    rw [Line2D.mem_toSet_iff] at hℓ ⊢
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith

/-- Affine evaluation of `chordVal` along any line `ℓ` in terms of the linear line coordinate
`t(p) = -ℓ.b * p 0 + ℓ.a * p 1`. -/
private theorem chordVal_affine_on_line (α β : ℝ) (ℓ : Line2D) :
    ∃ A B : ℝ, ∀ p ∈ ℓ.toSet,
      (ℓ.a ^ 2 + ℓ.b ^ 2) * chordVal α β p = A * (-ℓ.b * p 0 + ℓ.a * p 1) + B := by
  let u₀ := Real.cos ((α + β) / 2)
  let u₁ := Real.sin ((α + β) / 2)
  let d := Real.cos ((β - α) / 2)
  refine ⟨-u₀ * ℓ.b + u₁ * ℓ.a,
    (u₀ * ℓ.a + u₁ * ℓ.b) * ℓ.c - (ℓ.a ^ 2 + ℓ.b ^ 2) * d, fun p hp ↦ ?_⟩
  rw [Line2D.mem_toSet_iff] at hp
  dsimp [chordVal, u₀, u₁, d]
  linear_combination (Real.cos ((α + β) / 2) * ℓ.a + Real.sin ((α + β) / 2) * ℓ.b) * hp

private theorem line_norm_sq_pos (ℓ : Line2D) : 0 < ℓ.a ^ 2 + ℓ.b ^ 2 := by
  rcases ℓ.nondegenerate with h | h
  · have := sq_pos_of_ne_zero h; linarith [sq_nonneg ℓ.b]
  · have := sq_pos_of_ne_zero h; linarith [sq_nonneg ℓ.a]

/-! ### Eckhoff's Theorem (1973): `T(4) ⇒ 2` lines via KKM on `Δ³` -/

/-- No line can meet four points whose strict sign patterns under two chords are all four
quadrants `(+, -)`, `(+, +)`, `(-, +)`, `(-, -)`. -/
private theorem not_collinear_four_quadrants {α₀ β₀ α₁ β₁ : ℝ} {x₀ x₁ x₂ x₃ : Pt}
    (h00 : 0 < chordVal α₀ β₀ x₀) (h01 : chordVal α₁ β₁ x₀ < 0)
    (h10 : 0 < chordVal α₀ β₀ x₁) (h11 : 0 < chordVal α₁ β₁ x₁)
    (h20 : chordVal α₀ β₀ x₂ < 0) (h21 : 0 < chordVal α₁ β₁ x₂)
    (h30 : chordVal α₀ β₀ x₃ < 0) (h31 : chordVal α₁ β₁ x₃ < 0)
    (ℓ : Line2D) (hl0 : x₀ ∈ ℓ.toSet) (hl1 : x₁ ∈ ℓ.toSet)
    (hl2 : x₂ ∈ ℓ.toSet) (hl3 : x₃ ∈ ℓ.toSet) : False := by
  have hD := line_norm_sq_pos ℓ
  obtain ⟨A₀, B₀, hf₀⟩ := chordVal_affine_on_line α₀ β₀ ℓ
  obtain ⟨A₁, B₁, hf₁⟩ := chordVal_affine_on_line α₁ β₁ ℓ
  let t : Pt → ℝ := fun p ↦ -ℓ.b * p 0 + ℓ.a * p 1
  have f00 : 0 < A₀ * t x₀ + B₀ := by rw [← hf₀ x₀ hl0]; exact mul_pos hD h00
  have f01 : A₁ * t x₀ + B₁ < 0 := by rw [← hf₁ x₀ hl0]; exact mul_neg_of_pos_of_neg hD h01
  have f10 : 0 < A₀ * t x₁ + B₀ := by rw [← hf₀ x₁ hl1]; exact mul_pos hD h10
  have f11 : 0 < A₁ * t x₁ + B₁ := by rw [← hf₁ x₁ hl1]; exact mul_pos hD h11
  have f20 : A₀ * t x₂ + B₀ < 0 := by rw [← hf₀ x₂ hl2]; exact mul_neg_of_pos_of_neg hD h20
  have f21 : 0 < A₁ * t x₂ + B₁ := by rw [← hf₁ x₂ hl2]; exact mul_pos hD h21
  have f30 : A₀ * t x₃ + B₀ < 0 := by rw [← hf₀ x₃ hl3]; exact mul_neg_of_pos_of_neg hD h30
  have f31 : A₁ * t x₃ + B₁ < 0 := by rw [← hf₁ x₃ hl3]; exact mul_neg_of_pos_of_neg hD h31
  rcases lt_trichotomy A₀ 0 with hA0 | hA0 | hA0 <;>
    rcases lt_trichotomy A₁ 0 with hA1 | hA1 | hA1 <;>
    nlinarith

private theorem eckhoff_unit_ball (F : Finset (Set Pt))
    (hne : ∀ K ∈ F, K.Nonempty)
    (hcomp : ∀ K ∈ F, IsCompact K)
    (hconn : ∀ K ∈ F, IsPreconnected K)
    (hball : ∀ K ∈ F, ∀ y ∈ K, ‖y‖ < 1)
    (hT4 : HasTkProperty 4 (F : Set (Set Pt))) :
    PierceableBy 2 (F : Set (Set Pt)) := by
  classical
  by_contra hnot
  obtain ⟨ε, hε, hmargin⟩ := exists_margin_of_not_pierceable F hcomp hball hnot
  -- Parameterize 4 angles on [0, 2π] from q : Fin 4 → ℝ
  let θ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun q k ↦
    match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2 * Real.pi * q 0
    | ⟨2, _⟩ => 2 * Real.pi * (q 0 + q 1)
    | ⟨3, _⟩ => 2 * Real.pi * (q 0 + q 1 + q 2)
  let g0 : (Fin 4 → ℝ) → Pt → ℝ := fun q p ↦ chordVal (θ q 0) (θ q 2) p
  let g1 : (Fin 4 → ℝ) → Pt → ℝ := fun q p ↦ chordVal (θ q 1) (θ q 3) p
  have hg0_cont : ∀ p : Pt, Continuous fun q ↦ g0 q p := fun p ↦ by
    dsimp [g0, chordVal, θ]; fun_prop
  have hg1_cont : ∀ p : Pt, Continuous fun q ↦ g1 q p := fun p ↦ by
    dsimp [g1, chordVal, θ]; fun_prop
  let inReg : Fin 4 → (Fin 4 → ℝ) → Pt → Prop := fun i q p ↦
    match i with
    | ⟨0, _⟩ => ε ≤ g0 q p ∧ g1 q p ≤ -ε
    | ⟨1, _⟩ => ε ≤ g0 q p ∧ ε ≤ g1 q p
    | ⟨2, _⟩ => g0 q p ≤ -ε ∧ ε ≤ g1 q p
    | ⟨3, _⟩ => g0 q p ≤ -ε ∧ g1 q p ≤ -ε
  let cover : Fin 4 → Set (Fin 4 → ℝ) := fun i ↦
    ⋃ K ∈ F, ⋂ y ∈ K, {q | inReg i q y}
  have hclosed : ∀ i : Fin 4, IsClosed (cover i) := by
    intro i
    refine isClosed_biUnion_finset fun K _ ↦ isClosed_biInter fun y _ ↦ ?_
    fin_cases i
    · exact (isClosed_le continuous_const (hg0_cont y)).inter
        (isClosed_le (hg1_cont y) continuous_const)
    · exact (isClosed_le continuous_const (hg0_cont y)).inter
        (isClosed_le continuous_const (hg1_cont y))
    · exact (isClosed_le (hg0_cont y) continuous_const).inter
        (isClosed_le continuous_const (hg1_cont y))
    · exact (isClosed_le (hg0_cont y) continuous_const).inter
        (isClosed_le (hg1_cont y) continuous_const)
  have hcover : ∀ T : Finset (Fin 4), T.Nonempty → ∀ q : Fin 4 → ℝ,
      (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∀ i ∉ T, q i = 0) →
      ∃ i ∈ T, q ∈ cover i := by
    intro T _ q hq0 hq1 hqout
    have hsum4 : q 0 + q 1 + q 2 + q 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hq1
    -- Apply compactness margin to the two chord lines g0(q), g1(q)
    let θL : Fin 2 → ℝ := ![((θ q 0) + (θ q 2)) / 2, ((θ q 1) + (θ q 3)) / 2]
    let tL : Fin 2 → ℝ := ![Real.cos (((θ q 2) - (θ q 0)) / 2),
                            Real.cos (((θ q 3) - (θ q 1)) / 2)]
    obtain ⟨K, hKF, hKdist⟩ := hmargin θL tL
    have hK0 : ∀ y ∈ K, ε ≤ |g0 q y| := fun y hy ↦ by
      simpa [g0, chordVal, θL, tL] using hKdist 0 y hy
    have hK1 : ∀ y ∈ K, ε ≤ |g1 q y| := fun y hy ↦ by
      simpa [g1, chordVal, θL, tL] using hKdist 1 y hy
    have hg0_pt : Continuous fun y : Pt ↦ g0 q y := by
      dsimp [g0, chordVal]
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.mul continuous_const).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul continuous_const)).sub continuous_const
    have hg1_pt : Continuous fun y : Pt ↦ g1 q y := by
      dsimp [g1, chordVal]
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.mul continuous_const).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul continuous_const)).sub continuous_const
    have hsign0 := const_sign_of_abs_ge (hconn K hKF) hg0_pt hε hK0
    have hsign1 := const_sign_of_abs_ge (hconn K hKF) hg1_pt hε hK1
    obtain ⟨y₀, hy₀K⟩ := hne K hKF
    have hy₀ : ‖y₀‖ < 1 := hball K hKF y₀ hy₀K
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle01 : θ q 0 ≤ θ q 1 := by dsimp [θ]; nlinarith [hq0 0]
    have hle12 : θ q 1 ≤ θ q 2 := by dsimp [θ]; nlinarith [hq0 1]
    have hle23 : θ q 2 ≤ θ q 3 := by dsimp [θ]; nlinarith [hq0 2]
    have hle34 : θ q 3 ≤ θ q 0 + 2 * Real.pi := by dsimp [θ]; nlinarith [hq0 3]
    rcases hsign0 with h0p | h0n <;> rcases hsign1 with h1p | h1n
    · -- (+, +) -> i = 1
      refine ⟨1, by_contra fun h1T ↦ ?_,
        Set.mem_biUnion hKF (Set.mem_biInter fun y hy ↦ ⟨h0p y hy, h1p y hy⟩)⟩
      have hq1_0 : q 1 = 0 := hqout 1 h1T
      have heq12 : θ q 2 = θ q 1 := by dsimp [θ]; rw [hq1_0]; ring
      have h1p' : 0 < chordVal (θ q 2) (θ q 3) y₀ := by
        rw [heq12]; exact lt_of_lt_of_le hε (h1p y₀ hy₀K)
      exact chordVal_disjoint_caps hy₀ (by linarith) (by linarith) hle23 hle34
        (lt_of_lt_of_le hε (h0p y₀ hy₀K)) h1p'
    · -- (+, -) -> i = 0
      refine ⟨0, by_contra fun h0T ↦ ?_,
        Set.mem_biUnion hKF (Set.mem_biInter fun y hy ↦ ⟨h0p y hy, h1n y hy⟩)⟩
      have hq0_0 : q 0 = 0 := hqout 0 h0T
      have heq01 : θ q 1 = θ q 0 := by dsimp [θ]; rw [hq0_0]; ring
      have hgt : 0 < chordVal (θ q 0) (θ q 3) y₀ :=
        (chordVal_mono_right hy₀ (by linarith) hle23 hle34).1
          (lt_of_lt_of_le hε (h0p y₀ hy₀K))
      have hlt : chordVal (θ q 0) (θ q 3) y₀ < 0 := by
        rw [← heq01]; exact lt_of_le_of_lt (h1n y₀ hy₀K) (by linarith)
      linarith
    · -- (-, +) -> i = 2
      refine ⟨2, by_contra fun h2T ↦ ?_,
        Set.mem_biUnion hKF (Set.mem_biInter fun y hy ↦ ⟨h0n y hy, h1p y hy⟩)⟩
      have hq2_0 : q 2 = 0 := hqout 2 h2T
      have heq23 : θ q 3 = θ q 2 := by dsimp [θ]; rw [hq2_0]; ring
      have hneg0 : 0 < chordVal (θ q 2) (θ q 0 + 2 * Real.pi) y₀ := by
        rw [chordVal_swap]; linarith [h0n y₀ hy₀K]
      have h1p' : 0 < chordVal (θ q 1) (θ q 2) y₀ := by
        rw [← heq23]; exact lt_of_lt_of_le hε (h1p y₀ hy₀K)
      exact chordVal_disjoint_caps hy₀ hle12 (by linarith) (by linarith) (by linarith)
        h1p' hneg0
    · -- (-, -) -> i = 3
      refine ⟨3, by_contra fun h3T ↦ ?_,
        Set.mem_biUnion hKF (Set.mem_biInter fun y hy ↦ ⟨h0n y hy, h1n y hy⟩)⟩
      have hq3_0 : q 3 = 0 := hqout 3 h3T
      have hsum3 : q 0 + q 1 + q 2 = 1 := by linarith
      have heq34 : θ q 3 = θ q 0 + 2 * Real.pi := by dsimp [θ]; rw [hsum3]; ring
      have hneg0 : 0 < chordVal (θ q 2) (θ q 0 + 2 * Real.pi) y₀ := by
        rw [chordVal_swap]; linarith [h0n y₀ hy₀K]
      have hneg1 : 0 < chordVal (θ q 3) (θ q 1 + 2 * Real.pi) y₀ := by
        rw [chordVal_swap]; linarith [h1n y₀ hy₀K]
      exact chordVal_disjoint_caps hy₀ (by linarith) (by linarith) (by linarith) (by linarith)
        hneg0 hneg1
  obtain ⟨q, -, hqAll⟩ := Cslib.Brouwer.exists_mem_iInter_of_kkmCover cover hclosed hcover
  have hexK : ∀ i : Fin 4, ∃ K ∈ F, ∀ y ∈ K, inReg i q y := fun i ↦ by
    have hi := hqAll i
    simp only [cover, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hi
    obtain ⟨K, hKF, hKy⟩ := hi
    exact ⟨K, hKF, hKy⟩
  obtain ⟨K₀, hK₀, hR₀⟩ := hexK 0
  obtain ⟨K₁, hK₁, hR₁⟩ := hexK 1
  obtain ⟨K₂, hK₂, hR₂⟩ := hexK 2
  obtain ⟨K₃, hK₃, hR₃⟩ := hexK 3
  obtain ⟨ℓ, hp₀, hp₁, hp₂, hp₃⟩ :=
    (hasTkProperty_four_iff _).1 hT4 K₀ hK₀ K₁ hK₁ K₂ hK₂ K₃ hK₃
  obtain ⟨x₀, hl₀, hx₀⟩ := hp₀
  obtain ⟨x₁, hl₁, hx₁⟩ := hp₁
  obtain ⟨x₂, hl₂, hx₂⟩ := hp₂
  obtain ⟨x₃, hl₃, hx₃⟩ := hp₃
  have r0 := hR₀ x₀ hx₀; have r1 := hR₁ x₁ hx₁
  have r2 := hR₂ x₂ hx₂; have r3 := hR₃ x₃ hx₃
  exact not_collinear_four_quadrants
    (lt_of_lt_of_le hε r0.1) (lt_of_le_of_lt r0.2 (by linarith))
    (lt_of_lt_of_le hε r1.1) (lt_of_lt_of_le hε r1.2)
    (lt_of_le_of_lt r2.1 (by linarith)) (lt_of_lt_of_le hε r2.2)
    (lt_of_le_of_lt r3.1 (by linarith)) (lt_of_le_of_lt r3.2 (by linarith))
    ℓ hl₀ hl₁ hl₂ hl₃

/-- Reduction from arbitrary finite families of compact connected planar sets to families inside
the open unit disk by positive scaling. -/
private theorem scale_reduce_to_ball {k p : ℕ}
    (hunit : ∀ F' : Finset (Set Pt),
      (∀ K ∈ F', K.Nonempty) → (∀ K ∈ F', IsCompact K) →
      (∀ K ∈ F', IsPreconnected K) → (∀ K ∈ F', ∀ y ∈ K, ‖y‖ < 1) →
      HasTkProperty k (F' : Set (Set Pt)) → PierceableBy p (F' : Set (Set Pt)))
    (F : Finset (Set Pt))
    (hne : ∀ K ∈ F, K.Nonempty) (hcomp : ∀ K ∈ F, IsCompact K)
    (hconn : ∀ K ∈ F, IsPreconnected K) (hTk : HasTkProperty k (F : Set (Set Pt))) :
    PierceableBy p (F : Set (Set Pt)) := by
  classical
  obtain ⟨c, hc, hball⟩ := scale_family_into_ball F hcomp
  let f : Pt → Pt := fun y ↦ c • y
  have hf_cont : Continuous f := continuous_const_smul c
  let F' : Finset (Set Pt) := F.image (Set.image f)
  have hne' : ∀ K' ∈ F', K'.Nonempty := by
    intro K' hK'; obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.1 hK'; exact (hne K hKF).image f
  have hcomp' : ∀ K' ∈ F', IsCompact K' := by
    intro K' hK'; obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.1 hK'
    exact (hcomp K hKF).image hf_cont
  have hconn' : ∀ K' ∈ F', IsPreconnected K' := by
    intro K' hK'; obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.1 hK'
    exact (hconn K hKF).image f hf_cont.continuousOn
  have hball' : ∀ K' ∈ F', ∀ y ∈ K', ‖y‖ < 1 := by
    intro K' hK' y hy; obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.1 hK'
    obtain ⟨x, hxK, rfl⟩ := hy; exact hball K hKF x hxK
  have hTk' : HasTkProperty k (F' : Set (Set Pt)) := by
    intro G' hG' hcard
    have hpre : ∀ S' ∈ G', ∃ K ∈ F, f '' K = S' := fun S' hS' ↦
      Finset.mem_image.1 (Finset.mem_coe.1 (hG' hS'))
    let G : Finset (Set Pt) := G'.attach.image fun s ↦ (hpre s.1 s.2).choose
    have hGF : (G : Set (Set Pt)) ⊆ (F : Set (Set Pt)) := by
      intro K hK
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
      exact (hpre s.1 s.2).choose_spec.1
    have hGcard : G.card ≤ k :=
      (Finset.card_image_le).trans (by rw [Finset.card_attach]; exact hcard)
    obtain ⟨ℓ, hℓ⟩ := hTk G hGF hGcard
    let ℓ' : Line2D := ⟨ℓ.a, ℓ.b, c * ℓ.c, ℓ.nondegenerate⟩
    refine ⟨ℓ', fun S' hS' ↦ ?_⟩
    let K := (hpre S' hS').choose
    have hKG : K ∈ G := Finset.mem_image.2 ⟨⟨S', hS'⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨x, hxℓ, hxK⟩ := hℓ K hKG
    refine ⟨c • x, ?_, ?_⟩
    · rw [Line2D.mem_toSet_iff] at hxℓ ⊢
      simp only [ℓ', PiLp.smul_apply, smul_eq_mul]; linear_combination c * hxℓ
    · rw [← (hpre S' hS').choose_spec.2]; exact ⟨x, hxK, rfl⟩
  obtain ⟨L', hL'card, hL'pierce⟩ := hunit F' hne' hcomp' hconn' hball' hTk'
  let unscale : Line2D → Line2D := fun ℓ ↦
    ⟨ℓ.a * c, ℓ.b * c, ℓ.c, by
      rcases ℓ.nondegenerate with h | h
      · exact Or.inl (mul_ne_zero h hc.ne')
      · exact Or.inr (mul_ne_zero h hc.ne')⟩
  refine ⟨L'.image unscale, (Finset.card_image_le).trans hL'card, fun K hK ↦ ?_⟩
  have hK' : f '' K ∈ (F' : Set (Set Pt)) := Finset.mem_coe.2 (Finset.mem_image.2 ⟨K, hK, rfl⟩)
  obtain ⟨ℓ, hℓL, hp⟩ := hL'pierce (f '' K) hK'
  exact ⟨unscale ℓ, Finset.mem_image.2 ⟨ℓ, hℓL, rfl⟩, (scale_line_pierces hc ℓ K).1 hp⟩

/-- **Eckhoff's Theorem (1973)** (`main.tex:267`): if a finite family of nonempty compact
connected sets in `ℝ²` satisfies `T(4)`, then it can be pierced by `2` lines. -/
theorem eckhoff_two_lines_of_T4 (F : Finset (Set Pt))
    (hne : ∀ K ∈ F, K.Nonempty)
    (hcomp : ∀ K ∈ F, IsCompact K)
    (hconn : ∀ K ∈ F, IsPreconnected K)
    (hT4 : HasTkProperty 4 (F : Set (Set Pt))) :
    PierceableBy 2 (F : Set (Set Pt)) :=
  scale_reduce_to_ball eckhoff_unit_ball F hne hcomp hconn hT4

/-! ### McGinnis–Zerbib Theorem (2022): `T(3) ⇒ 3` lines via KKMS on `Δ⁵` -/

private theorem affine_between_pos {A B t₁ t₂ t₃ : ℝ}
    (h1 : 0 < A * t₁ + B) (h3 : 0 < A * t₃ + B) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    0 < A * t₂ + B := by
  rcases le_total A 0 with hA | hA <;> nlinarith

private theorem affine_between_neg {A B t₁ t₂ t₃ : ℝ}
    (h1 : A * t₁ + B < 0) (h3 : A * t₃ + B < 0) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    A * t₂ + B < 0 := by
  rcases le_total A 0 with hA | hA <;> nlinarith

/-- No line can pierce three points whose sign patterns under three chords are
`(+, -, -)`, `(+, +, +)`, `(-, -, +)` (the three even outer regions `R₀, R₂, R₄`). -/
private theorem not_collinear_even_triple {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ} {x₀ x₂ x₄ : Pt}
    (h00 : 0 < chordVal α₀ β₀ x₀) (h01 : chordVal α₁ β₁ x₀ < 0) (h02 : chordVal α₂ β₂ x₀ < 0)
    (h20 : 0 < chordVal α₀ β₀ x₂) (h21 : 0 < chordVal α₁ β₁ x₂) (h22 : 0 < chordVal α₂ β₂ x₂)
    (h40 : chordVal α₀ β₀ x₄ < 0) (h41 : chordVal α₁ β₁ x₄ < 0) (h42 : 0 < chordVal α₂ β₂ x₄)
    (ℓ : Line2D) (hl0 : x₀ ∈ ℓ.toSet) (hl2 : x₂ ∈ ℓ.toSet) (hl4 : x₄ ∈ ℓ.toSet) : False := by
  have hD := line_norm_sq_pos ℓ
  obtain ⟨A₀, B₀, hf₀⟩ := chordVal_affine_on_line α₀ β₀ ℓ
  obtain ⟨A₁, B₁, hf₁⟩ := chordVal_affine_on_line α₁ β₁ ℓ
  obtain ⟨A₂, B₂, hf₂⟩ := chordVal_affine_on_line α₂ β₂ ℓ
  let t : Pt → ℝ := fun p ↦ -ℓ.b * p 0 + ℓ.a * p 1
  have f00 : 0 < A₀ * t x₀ + B₀ := by rw [← hf₀ x₀ hl0]; exact mul_pos hD h00
  have f01 : A₁ * t x₀ + B₁ < 0 := by rw [← hf₁ x₀ hl0]; exact mul_neg_of_pos_of_neg hD h01
  have f02 : A₂ * t x₀ + B₂ < 0 := by rw [← hf₂ x₀ hl0]; exact mul_neg_of_pos_of_neg hD h02
  have f20 : 0 < A₀ * t x₂ + B₀ := by rw [← hf₀ x₂ hl2]; exact mul_pos hD h20
  have f21 : 0 < A₁ * t x₂ + B₁ := by rw [← hf₁ x₂ hl2]; exact mul_pos hD h21
  have f22 : 0 < A₂ * t x₂ + B₂ := by rw [← hf₂ x₂ hl2]; exact mul_pos hD h22
  have f40 : A₀ * t x₄ + B₀ < 0 := by rw [← hf₀ x₄ hl4]; exact mul_neg_of_pos_of_neg hD h40
  have f41 : A₁ * t x₄ + B₁ < 0 := by rw [← hf₁ x₄ hl4]; exact mul_neg_of_pos_of_neg hD h41
  have f42 : 0 < A₂ * t x₄ + B₂ := by rw [← hf₂ x₄ hl4]; exact mul_pos hD h42
  have hmid : (t x₂ ≤ t x₀ ∧ t x₀ ≤ t x₄) ∨ (t x₄ ≤ t x₀ ∧ t x₀ ≤ t x₂) ∨
      (t x₀ ≤ t x₂ ∧ t x₂ ≤ t x₄) ∨ (t x₄ ≤ t x₂ ∧ t x₂ ≤ t x₀) ∨
      (t x₀ ≤ t x₄ ∧ t x₄ ≤ t x₂) ∨ (t x₂ ≤ t x₄ ∧ t x₄ ≤ t x₀) := by
    rcases le_total (t x₀) (t x₂) with h02' | h20' <;>
      rcases le_total (t x₂) (t x₄) with h24' | h42' <;>
      rcases le_total (t x₀) (t x₄) with h04' | h40' <;> tauto
  rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lt_asymm f02 (affine_between_pos f22 f42 h1 h2)
  · exact lt_asymm f02 (affine_between_pos f42 f22 h1 h2)
  · exact lt_asymm f21 (affine_between_neg f01 f41 h1 h2)
  · exact lt_asymm f21 (affine_between_neg f41 f01 h1 h2)
  · exact lt_asymm f40 (affine_between_pos f00 f20 h1 h2)
  · exact lt_asymm f40 (affine_between_pos f20 f00 h1 h2)

/-- Symmetric impossibility for the three odd outer regions `R₁, R₃, R₅`:
`(+, +, -)`, `(-, +, +)`, `(-, -, -)`. -/
private theorem not_collinear_odd_triple {α₀ β₀ α₁ β₁ α₂ β₂ : ℝ} {x₁ x₃ x₅ : Pt}
    (h10 : 0 < chordVal α₀ β₀ x₁) (h11 : 0 < chordVal α₁ β₁ x₁) (h12 : chordVal α₂ β₂ x₁ < 0)
    (h30 : chordVal α₀ β₀ x₃ < 0) (h31 : 0 < chordVal α₁ β₁ x₃) (h32 : 0 < chordVal α₂ β₂ x₃)
    (h50 : chordVal α₀ β₀ x₅ < 0) (h51 : chordVal α₁ β₁ x₅ < 0) (h52 : chordVal α₂ β₂ x₅ < 0)
    (ℓ : Line2D) (hl1 : x₁ ∈ ℓ.toSet) (hl3 : x₃ ∈ ℓ.toSet) (hl5 : x₅ ∈ ℓ.toSet) : False := by
  have hD := line_norm_sq_pos ℓ
  obtain ⟨A₀, B₀, hf₀⟩ := chordVal_affine_on_line α₀ β₀ ℓ
  obtain ⟨A₁, B₁, hf₁⟩ := chordVal_affine_on_line α₁ β₁ ℓ
  obtain ⟨A₂, B₂, hf₂⟩ := chordVal_affine_on_line α₂ β₂ ℓ
  let t : Pt → ℝ := fun p ↦ -ℓ.b * p 0 + ℓ.a * p 1
  have f10 : 0 < A₀ * t x₁ + B₀ := by rw [← hf₀ x₁ hl1]; exact mul_pos hD h10
  have f11 : 0 < A₁ * t x₁ + B₁ := by rw [← hf₁ x₁ hl1]; exact mul_pos hD h11
  have f12 : A₂ * t x₁ + B₂ < 0 := by rw [← hf₂ x₁ hl1]; exact mul_neg_of_pos_of_neg hD h12
  have f30 : A₀ * t x₃ + B₀ < 0 := by rw [← hf₀ x₃ hl3]; exact mul_neg_of_pos_of_neg hD h30
  have f31 : 0 < A₁ * t x₃ + B₁ := by rw [← hf₁ x₃ hl3]; exact mul_pos hD h31
  have f32 : 0 < A₂ * t x₃ + B₂ := by rw [← hf₂ x₃ hl3]; exact mul_pos hD h32
  have f50 : A₀ * t x₅ + B₀ < 0 := by rw [← hf₀ x₅ hl5]; exact mul_neg_of_pos_of_neg hD h50
  have f51 : A₁ * t x₅ + B₁ < 0 := by rw [← hf₁ x₅ hl5]; exact mul_neg_of_pos_of_neg hD h51
  have f52 : A₂ * t x₅ + B₂ < 0 := by rw [← hf₂ x₅ hl5]; exact mul_neg_of_pos_of_neg hD h52
  have hmid : (t x₃ ≤ t x₁ ∧ t x₁ ≤ t x₅) ∨ (t x₅ ≤ t x₁ ∧ t x₁ ≤ t x₃) ∨
      (t x₁ ≤ t x₃ ∧ t x₃ ≤ t x₅) ∨ (t x₅ ≤ t x₃ ∧ t x₃ ≤ t x₁) ∨
      (t x₁ ≤ t x₅ ∧ t x₅ ≤ t x₃) ∨ (t x₃ ≤ t x₅ ∧ t x₅ ≤ t x₁) := by
    rcases le_total (t x₁) (t x₃) with h13 | h31 <;>
      rcases le_total (t x₃) (t x₅) with h35 | h53 <;>
      rcases le_total (t x₁) (t x₅) with h15 | h51 <;> tauto
  rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lt_asymm f10 (affine_between_neg f30 f50 h1 h2)
  · exact lt_asymm f10 (affine_between_neg f50 f30 h1 h2)
  · exact lt_asymm f32 (affine_between_neg f12 f52 h1 h2)
  · exact lt_asymm f32 (affine_between_neg f52 f12 h1 h2)
  · exact lt_asymm f51 (affine_between_pos f11 f31 h1 h2)
  · exact lt_asymm f51 (affine_between_pos f31 f11 h1 h2)

/-- The two central triangle regions `(+, -, +)` and `(-, +, -)` of three ordered chords on `S¹`
cannot simultaneously be nonempty inside the open unit disk `D°`. -/
private theorem not_both_central_triangles {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ : ℝ} {p₁ p₂ : Pt}
    (hp1 : ‖p₁‖ < 1) (hp2 : ‖p₂‖ < 1)
    (h01 : θ₀ ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (h34 : θ₃ ≤ θ₄)
    (h45 : θ₄ ≤ θ₅) (h56 : θ₅ ≤ θ₀ + 2 * Real.pi)
    (h1a : 0 < chordVal θ₀ θ₃ p₁) (h1b : chordVal θ₁ θ₄ p₁ < 0) (h1c : 0 < chordVal θ₂ θ₅ p₁)
    (h2a : chordVal θ₀ θ₃ p₂ < 0) (h2b : 0 < chordVal θ₁ θ₄ p₂)
    (h2c : chordVal θ₂ θ₅ p₂ < 0) : False := by
  -- Strict separation of all six arcs follows from nonemptiness of both central triangles.
  have hlt01 : θ₀ < θ₁ := lt_of_le_of_ne h01 fun h ↦ by
    have := (chordVal_mono_right hp1 (by linarith) h34 (by linarith)).1 h1a
    rw [h] at this; linarith
  have hlt12 : θ₁ < θ₂ := lt_of_le_of_ne h12 fun h ↦ by
    have := (chordVal_mono_right hp2 (by linarith) h45 (by linarith)).1 h2b
    rw [h] at this; linarith
  have hlt23 : θ₂ < θ₃ := lt_of_le_of_ne h23 fun h ↦
    chordVal_disjoint_caps hp1 (by linarith) (by linarith) (by linarith) (by linarith) h1a h1c
  have hlt34 : θ₃ < θ₄ := lt_of_le_of_ne h34 fun h ↦ by
    have hneg : 0 < chordVal θ₃ (θ₀ + 2 * Real.pi) p₂ := by rw [chordVal_swap]; linarith
    exact chordVal_disjoint_caps hp2 (by linarith) (by linarith) (by linarith) (by linarith)
      h2b hneg
  have hlt45 : θ₄ < θ₅ := lt_of_le_of_ne h45 fun h ↦ by
    have hneg : 0 < chordVal θ₄ (θ₁ + 2 * Real.pi) p₁ := by rw [chordVal_swap]; linarith
    exact chordVal_disjoint_caps hp1 (by linarith) (by linarith) (by linarith) (by linarith)
      h1c hneg
  have hlt56 : θ₅ < θ₀ + 2 * Real.pi := lt_of_le_of_ne h56 fun h ↦ by
    have hneg0 : 0 < chordVal θ₃ (θ₀ + 2 * Real.pi) p₂ := by rw [chordVal_swap]; linarith
    have hneg2 : 0 < chordVal θ₅ (θ₂ + 2 * Real.pi) p₂ := by rw [chordVal_swap]; linarith
    exact chordVal_disjoint_caps hp2 (by linarith) (by linarith) (by linarith) (by linarith)
      hneg0 hneg2
  set μ₀ : ℝ := (θ₀ + θ₃) / 2
  set μ₁ : ℝ := (θ₁ + θ₄) / 2
  set μ₂ : ℝ := (θ₂ + θ₅) / 2
  set α : ℝ := μ₁ - μ₀
  set β : ℝ := μ₂ - μ₁
  have hα_pos : 0 < α := by dsimp [α, μ₀, μ₁]; linarith
  have hβ_pos : 0 < β := by dsimp [β, μ₁, μ₂]; linarith
  have hαβ_lt : α + β < Real.pi := by dsimp [α, β, μ₀, μ₁, μ₂]; linarith
  have ha : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)
  have hb : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hc : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ_lt
  -- Key normal-vector linear relation: sin β * u(μ₀) + sin α * u(μ₂) = sin (α + β) * u(μ₁).
  have hcos_rel : Real.sin β * Real.cos μ₀ + Real.sin α * Real.cos μ₂ =
      Real.sin (α + β) * Real.cos μ₁ := by
    have h0 : μ₀ = μ₁ - α := by dsimp [α]; ring
    have h2 : μ₂ = μ₁ + β := by dsimp [β]; ring
    rw [h0, h2, Real.cos_sub μ₁ α, Real.cos_add μ₁ β, Real.sin_add α β]
    ring
  have hsin_rel : Real.sin β * Real.sin μ₀ + Real.sin α * Real.sin μ₂ =
      Real.sin (α + β) * Real.sin μ₁ := by
    have h0 : μ₀ = μ₁ - α := by dsimp [α]; ring
    have h2 : μ₂ = μ₁ + β := by dsimp [β]; ring
    rw [h0, h2, Real.sin_sub μ₁ α, Real.sin_add μ₁ β, Real.sin_add α β]
    ring
  -- Hence sin β * g₀(p) - sin (α + β) * g₁(p) + sin α * g₂(p) is independent of p!
  have hconst : ∀ p : Pt,
      Real.sin β * chordVal θ₀ θ₃ p - Real.sin (α + β) * chordVal θ₁ θ₄ p +
        Real.sin α * chordVal θ₂ θ₅ p =
      -(Real.sin β * Real.cos ((θ₃ - θ₀) / 2)) +
        Real.sin (α + β) * Real.cos ((θ₄ - θ₁) / 2) -
        Real.sin α * Real.cos ((θ₅ - θ₂) / 2) := by
    intro p
    dsimp [chordVal]
    change Real.sin β * (p 0 * Real.cos μ₀ + p 1 * Real.sin μ₀ - Real.cos ((θ₃ - θ₀) / 2)) -
        Real.sin (α + β) * (p 0 * Real.cos μ₁ + p 1 * Real.sin μ₁ - Real.cos ((θ₄ - θ₁) / 2)) +
        Real.sin α * (p 0 * Real.cos μ₂ + p 1 * Real.sin μ₂ - Real.cos ((θ₅ - θ₂) / 2)) = _
    linear_combination p 0 * hcos_rel + p 1 * hsin_rel
  have hpos1 : 0 < Real.sin β * chordVal θ₀ θ₃ p₁ - Real.sin (α + β) * chordVal θ₁ θ₄ p₁ +
      Real.sin α * chordVal θ₂ θ₅ p₁ := by nlinarith
  have hneg2 : Real.sin β * chordVal θ₀ θ₃ p₂ - Real.sin (α + β) * chordVal θ₁ θ₄ p₂ +
      Real.sin α * chordVal θ₂ θ₅ p₂ < 0 := by nlinarith
  rw [hconst p₁] at hpos1
  rw [hconst p₂] at hneg2
  linarith

/-- The 8 active coalitions of `Fin 6` indexed by the 3 chord-sign bits `(s₀, s₁, s₂)`:
six singleton arc coalitions and two central-triangle coalitions `{0, 2, 4}` and `{1, 3, 5}`. -/
private def coalOfSigns : Bool × Bool × Bool → Finset (Fin 6)
  | (true, false, false) => {0}
  | (true, true, false) => {1}
  | (true, true, true) => {2}
  | (false, true, true) => {3}
  | (false, false, true) => {4}
  | (false, false, false) => {5}
  | (true, false, true) => {0, 2, 4}
  | (false, true, false) => {1, 3, 5}

private theorem coalOfSigns_injective : Function.Injective coalOfSigns := by
  intro a b h
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  revert h
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem mcginnis_zerbib_unit_ball (F : Finset (Set Pt))
    (hne : ∀ K ∈ F, K.Nonempty)
    (hcomp : ∀ K ∈ F, IsCompact K)
    (hconn : ∀ K ∈ F, IsPreconnected K)
    (hball : ∀ K ∈ F, ∀ y ∈ K, ‖y‖ < 1)
    (hT3 : HasTkProperty 3 (F : Set (Set Pt))) :
    PierceableBy 3 (F : Set (Set Pt)) := by
  classical
  by_contra hnot
  obtain ⟨ε, hε, hmargin⟩ := exists_margin_of_not_pierceable F hcomp hball hnot
  let θ : (Fin 6 → ℝ) → Fin 6 → ℝ := fun q k ↦
    match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2 * Real.pi * q 0
    | ⟨2, _⟩ => 2 * Real.pi * (q 0 + q 1)
    | ⟨3, _⟩ => 2 * Real.pi * (q 0 + q 1 + q 2)
    | ⟨4, _⟩ => 2 * Real.pi * (q 0 + q 1 + q 2 + q 3)
    | ⟨5, _⟩ => 2 * Real.pi * (q 0 + q 1 + q 2 + q 3 + q 4)
  let g0 : (Fin 6 → ℝ) → Pt → ℝ := fun q p ↦ chordVal (θ q 0) (θ q 3) p
  let g1 : (Fin 6 → ℝ) → Pt → ℝ := fun q p ↦ chordVal (θ q 1) (θ q 4) p
  let g2 : (Fin 6 → ℝ) → Pt → ℝ := fun q p ↦ chordVal (θ q 2) (θ q 5) p
  have hg0_cont : ∀ p : Pt, Continuous fun q ↦ g0 q p := fun p ↦ by
    dsimp [g0, chordVal, θ]; fun_prop
  have hg1_cont : ∀ p : Pt, Continuous fun q ↦ g1 q p := fun p ↦ by
    dsimp [g1, chordVal, θ]; fun_prop
  have hg2_cont : ∀ p : Pt, Continuous fun q ↦ g2 q p := fun p ↦ by
    dsimp [g2, chordVal, θ]; fun_prop
  let reg : Bool × Bool × Bool → Set (Fin 6 → ℝ) := fun s ↦
    ⋃ K ∈ F, ⋂ y ∈ K, {q |
      (if s.1 then ε ≤ g0 q y else g0 q y ≤ -ε) ∧
      (if s.2.1 then ε ≤ g1 q y else g1 q y ≤ -ε) ∧
      (if s.2.2 then ε ≤ g2 q y else g2 q y ≤ -ε)}
  let cover : Finset (Fin 6) → Set (Fin 6 → ℝ) := fun S ↦
    ⋃ (s : Bool × Bool × Bool) (_ : S = coalOfSigns s), reg s
  have hcover_eq : ∀ s : Bool × Bool × Bool, cover (coalOfSigns s) = reg s := by
    intro s; ext q
    simp only [cover, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨s', hs', hq⟩ ↦ coalOfSigns_injective hs' ▸ hq, fun hq ↦ ⟨s, rfl, hq⟩⟩
  have hclosed_reg : ∀ s : Bool × Bool × Bool, IsClosed (reg s) := by
    rintro ⟨s0, s1, s2⟩
    refine isClosed_biUnion_finset fun K _ ↦ isClosed_biInter fun y _ ↦ ?_
    have hc0 : IsClosed {q | if s0 then ε ≤ g0 q y else g0 q y ≤ -ε} := by
      cases s0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_le (hg0_cont y) continuous_const
      · exact isClosed_le continuous_const (hg0_cont y)
    have hc1 : IsClosed {q | if s1 then ε ≤ g1 q y else g1 q y ≤ -ε} := by
      cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_le (hg1_cont y) continuous_const
      · exact isClosed_le continuous_const (hg1_cont y)
    have hc2 : IsClosed {q | if s2 then ε ≤ g2 q y else g2 q y ≤ -ε} := by
      cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_le (hg2_cont y) continuous_const
      · exact isClosed_le continuous_const (hg2_cont y)
    exact hc0.inter (hc1.inter hc2)
  have hclosed : ∀ S : Finset (Fin 6), S.Nonempty → IsClosed (cover S) := fun _ _ ↦
    isClosed_iUnion_of_finite fun s ↦ isClosed_iUnion_of_finite fun _ ↦ hclosed_reg s
  have hcover : ∀ T : Finset (Fin 6), T.Nonempty → ∀ q : Fin 6 → ℝ,
      (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∀ i ∉ T, q i = 0) →
      ∃ S ⊆ T, S.Nonempty ∧ q ∈ cover S := by
    intro T _ q hq0 hq1 hqout
    have hsum6 : q 0 + q 1 + q 2 + q 3 + q 4 + q 5 = 1 := by
      simpa [Fin.sum_univ_six, add_assoc] using hq1
    let θL : Fin 3 → ℝ := ![((θ q 0) + (θ q 3)) / 2,
                            ((θ q 1) + (θ q 4)) / 2,
                            ((θ q 2) + (θ q 5)) / 2]
    let tL : Fin 3 → ℝ := ![Real.cos (((θ q 3) - (θ q 0)) / 2),
                            Real.cos (((θ q 4) - (θ q 1)) / 2),
                            Real.cos (((θ q 5) - (θ q 2)) / 2)]
    obtain ⟨K, hKF, hKdist⟩ := hmargin θL tL
    have hK0 : ∀ y ∈ K, ε ≤ |g0 q y| := fun y hy ↦ by
      simpa [g0, chordVal, θL, tL] using hKdist 0 y hy
    have hK1 : ∀ y ∈ K, ε ≤ |g1 q y| := fun y hy ↦ by
      simpa [g1, chordVal, θL, tL] using hKdist 1 y hy
    have hK2 : ∀ y ∈ K, ε ≤ |g2 q y| := fun y hy ↦ by
      simpa [g2, chordVal, θL, tL] using hKdist 2 y hy
    have hg0_pt : Continuous fun y : Pt ↦ g0 q y := by
      dsimp [g0, chordVal]
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.mul continuous_const).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul continuous_const)).sub continuous_const
    have hg1_pt : Continuous fun y : Pt ↦ g1 q y := by
      dsimp [g1, chordVal]
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.mul continuous_const).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul continuous_const)).sub continuous_const
    have hg2_pt : Continuous fun y : Pt ↦ g2 q y := by
      dsimp [g2, chordVal]
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.mul continuous_const).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul continuous_const)).sub continuous_const
    have hsign0 := const_sign_of_abs_ge (hconn K hKF) hg0_pt hε hK0
    have hsign1 := const_sign_of_abs_ge (hconn K hKF) hg1_pt hε hK1
    have hsign2 := const_sign_of_abs_ge (hconn K hKF) hg2_pt hε hK2
    obtain ⟨y₀, hy₀K⟩ := hne K hKF
    have hy₀ : ‖y₀‖ < 1 := hball K hKF y₀ hy₀K
    have hpi : 0 < Real.pi := Real.pi_pos
    have h01 : θ q 0 ≤ θ q 1 := by dsimp [θ]; nlinarith [hq0 0]
    have h12 : θ q 1 ≤ θ q 2 := by dsimp [θ]; nlinarith [hq0 1]
    have h23 : θ q 2 ≤ θ q 3 := by dsimp [θ]; nlinarith [hq0 2]
    have h34 : θ q 3 ≤ θ q 4 := by dsimp [θ]; nlinarith [hq0 3]
    have h45 : θ q 4 ≤ θ q 5 := by dsimp [θ]; nlinarith [hq0 4]
    have h56 : θ q 5 ≤ θ q 0 + 2 * Real.pi := by dsimp [θ]; nlinarith [hq0 5]
    have h0_mem : 0 < g0 q y₀ → g1 q y₀ < 0 → (0 : Fin 6) ∈ T := fun hp0 hn1 ↦
      by_contra fun h0T ↦ by
        have heq : θ q 1 = θ q 0 := by dsimp [θ]; rw [hqout 0 h0T]; ring
        have hgt := (chordVal_mono_right hy₀ (by linarith) h34 (by linarith)).1 hp0
        rw [← heq] at hgt; linarith
    have h1_mem : 0 < g1 q y₀ → g2 q y₀ < 0 → (1 : Fin 6) ∈ T := fun hp1 hn2 ↦
      by_contra fun h1T ↦ by
        have heq : θ q 2 = θ q 1 := by dsimp [θ]; rw [hqout 1 h1T]; ring
        have hgt := (chordVal_mono_right hy₀ (by linarith) h45 (by linarith)).1 hp1
        rw [← heq] at hgt; linarith
    have h2_mem : 0 < g0 q y₀ → 0 < g2 q y₀ → (2 : Fin 6) ∈ T := fun hp0 hp2 ↦
      by_contra fun h2T ↦ by
        have heq : θ q 3 = θ q 2 := by dsimp [θ]; rw [hqout 2 h2T]; ring
        have hp2' : 0 < chordVal (θ q 3) (θ q 5) y₀ := by rw [heq]; exact hp2
        exact chordVal_disjoint_caps hy₀ (by linarith) (by linarith) (by linarith) (by linarith)
          hp0 hp2'
    have h3_mem : g0 q y₀ < 0 → 0 < g1 q y₀ → (3 : Fin 6) ∈ T := fun hn0 hp1 ↦
      by_contra fun h3T ↦ by
        have heq : θ q 4 = θ q 3 := by dsimp [θ]; rw [hqout 3 h3T]; ring
        have hneg0 : 0 < chordVal (θ q 3) (θ q 0 + 2 * Real.pi) y₀ := by
          rw [chordVal_swap]; linarith
        have hp1' : 0 < chordVal (θ q 1) (θ q 3) y₀ := by rw [← heq]; exact hp1
        exact chordVal_disjoint_caps hy₀ (by linarith) (by linarith) (by linarith) (by linarith)
          hp1' hneg0
    have h4_mem : g1 q y₀ < 0 → 0 < g2 q y₀ → (4 : Fin 6) ∈ T := fun hn1 hp2 ↦
      by_contra fun h4T ↦ by
        have heq : θ q 5 = θ q 4 := by dsimp [θ]; rw [hqout 4 h4T]; ring
        have hneg1 : 0 < chordVal (θ q 4) (θ q 1 + 2 * Real.pi) y₀ := by
          rw [chordVal_swap]; linarith
        have hp2' : 0 < chordVal (θ q 2) (θ q 4) y₀ := by rw [← heq]; exact hp2
        exact chordVal_disjoint_caps hy₀ (by linarith) (by linarith) (by linarith) (by linarith)
          hp2' hneg1
    have h5_mem : g0 q y₀ < 0 → g2 q y₀ < 0 → (5 : Fin 6) ∈ T := fun hn0 hn2 ↦
      by_contra fun h5T ↦ by
        have hsum5 : q 0 + q 1 + q 2 + q 3 + q 4 = 1 := by linarith [hqout 5 h5T]
        have heq : θ q 5 = θ q 0 + 2 * Real.pi := by dsimp [θ]; rw [hsum5]; ring
        have hneg0 : 0 < chordVal (θ q 3) (θ q 0 + 2 * Real.pi) y₀ := by
          rw [chordVal_swap]; linarith
        have hneg2 : 0 < chordVal (θ q 5) (θ q 2 + 2 * Real.pi) y₀ := by
          rw [chordVal_swap]; linarith
        exact chordVal_disjoint_caps hy₀ (by linarith) (by linarith) (by linarith) (by linarith)
          hneg0 hneg2
    have mk_cov : ∀ (s : Bool × Bool × Bool), coalOfSigns s ⊆ T →
        (coalOfSigns s).Nonempty →
        (∀ y ∈ K,
          (if s.1 then ε ≤ g0 q y else g0 q y ≤ -ε) ∧
          (if s.2.1 then ε ≤ g1 q y else g1 q y ≤ -ε) ∧
          (if s.2.2 then ε ≤ g2 q y else g2 q y ≤ -ε)) →
        ∃ S ⊆ T, S.Nonempty ∧ q ∈ cover S := fun s hST hSne hKreg ↦
      ⟨coalOfSigns s, hST, hSne, by
        rw [hcover_eq]
        exact Set.mem_biUnion hKF (Set.mem_biInter fun y hy ↦ hKreg y hy)⟩
    rcases hsign0 with h0p | h0n <;> rcases hsign1 with h1p | h1n <;>
      rcases hsign2 with h2p | h2n
    · exact mk_cov (true, true, true)
        (Finset.singleton_subset_iff.2
          (h2_mem (lt_of_lt_of_le hε (h0p y₀ hy₀K)) (lt_of_lt_of_le hε (h2p y₀ hy₀K))))
        (by decide) fun y hy ↦ ⟨h0p y hy, h1p y hy, h2p y hy⟩
    · exact mk_cov (true, true, false)
        (Finset.singleton_subset_iff.2
          (h1_mem (lt_of_lt_of_le hε (h1p y₀ hy₀K)) (lt_of_le_of_lt (h2n y₀ hy₀K) (by linarith))))
        (by decide) fun y hy ↦ ⟨h0p y hy, h1p y hy, h2n y hy⟩
    · have hm0 := h0_mem (lt_of_lt_of_le hε (h0p y₀ hy₀K))
        (lt_of_le_of_lt (h1n y₀ hy₀K) (by linarith))
      have hm2 := h2_mem (lt_of_lt_of_le hε (h0p y₀ hy₀K)) (lt_of_lt_of_le hε (h2p y₀ hy₀K))
      have hm4 := h4_mem (lt_of_le_of_lt (h1n y₀ hy₀K) (by linarith))
        (lt_of_lt_of_le hε (h2p y₀ hy₀K))
      exact mk_cov (true, false, true)
        (by intro i hi; simp only [coalOfSigns, Finset.mem_insert,
              Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> assumption)
        (by decide) fun y hy ↦ ⟨h0p y hy, h1n y hy, h2p y hy⟩
    · exact mk_cov (true, false, false)
        (Finset.singleton_subset_iff.2
          (h0_mem (lt_of_lt_of_le hε (h0p y₀ hy₀K)) (lt_of_le_of_lt (h1n y₀ hy₀K) (by linarith))))
        (by decide) fun y hy ↦ ⟨h0p y hy, h1n y hy, h2n y hy⟩
    · exact mk_cov (false, true, true)
        (Finset.singleton_subset_iff.2
          (h3_mem (lt_of_le_of_lt (h0n y₀ hy₀K) (by linarith)) (lt_of_lt_of_le hε (h1p y₀ hy₀K))))
        (by decide) fun y hy ↦ ⟨h0n y hy, h1p y hy, h2p y hy⟩
    · have hm1 := h1_mem (lt_of_lt_of_le hε (h1p y₀ hy₀K))
        (lt_of_le_of_lt (h2n y₀ hy₀K) (by linarith))
      have hm3 := h3_mem (lt_of_le_of_lt (h0n y₀ hy₀K) (by linarith))
        (lt_of_lt_of_le hε (h1p y₀ hy₀K))
      have hm5 := h5_mem (lt_of_le_of_lt (h0n y₀ hy₀K) (by linarith))
        (lt_of_le_of_lt (h2n y₀ hy₀K) (by linarith))
      exact mk_cov (false, true, false)
        (by intro i hi; simp only [coalOfSigns, Finset.mem_insert,
              Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> assumption)
        (by decide) fun y hy ↦ ⟨h0n y hy, h1p y hy, h2n y hy⟩
    · exact mk_cov (false, false, true)
        (Finset.singleton_subset_iff.2
          (h4_mem (lt_of_le_of_lt (h1n y₀ hy₀K) (by linarith)) (lt_of_lt_of_le hε (h2p y₀ hy₀K))))
        (by decide) fun y hy ↦ ⟨h0n y hy, h1n y hy, h2p y hy⟩
    · exact mk_cov (false, false, false)
        (Finset.singleton_subset_iff.2
          (h5_mem (lt_of_le_of_lt (h0n y₀ hy₀K) (by linarith))
            (lt_of_le_of_lt (h2n y₀ hy₀K) (by linarith))))
        (by decide) fun y hy ↦ ⟨h0n y hy, h1n y hy, h2n y hy⟩
  obtain ⟨q, ⟨hq0, hq1⟩, w, hw0, -, hw_bal, hq_supp⟩ :=
    Cslib.Brouwer.exists_balanced_inter_of_kkmCover cover hclosed hcover
  have hnot_both : ¬(q ∈ cover {0, 2, 4} ∧ q ∈ cover {1, 3, 5}) := by
    rintro ⟨he, ho⟩
    change q ∈ cover (coalOfSigns (true, false, true)) at he
    change q ∈ cover (coalOfSigns (false, true, false)) at ho
    rw [hcover_eq] at he ho
    simp only [reg, Bool.false_eq_true, ↓reduceIte, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq] at he ho
    obtain ⟨Ke, hKeF, hKe⟩ := he
    obtain ⟨Ko, hKoF, hKo⟩ := ho
    obtain ⟨p₁, hp₁K⟩ := hne Ke hKeF
    obtain ⟨p₂, hp₂K⟩ := hne Ko hKoF
    have hsum6 : q 0 + q 1 + q 2 + q 3 + q 4 + q 5 = 1 := by
      simpa [Fin.sum_univ_six, add_assoc] using hq1
    have hpi : 0 < Real.pi := Real.pi_pos
    exact not_both_central_triangles (hball Ke hKeF p₁ hp₁K) (hball Ko hKoF p₂ hp₂K)
      (by dsimp [θ]; nlinarith [hq0 0]) (by dsimp [θ]; nlinarith [hq0 1])
      (by dsimp [θ]; nlinarith [hq0 2]) (by dsimp [θ]; nlinarith [hq0 3])
      (by dsimp [θ]; nlinarith [hq0 4]) (by dsimp [θ]; nlinarith [hq0 5])
      (lt_of_lt_of_le hε (hKe p₁ hp₁K).1) (lt_of_le_of_lt (hKe p₁ hp₁K).2.1 (by linarith))
      (lt_of_lt_of_le hε (hKe p₁ hp₁K).2.2)
      (lt_of_le_of_lt (hKo p₂ hp₂K).1 (by linarith)) (lt_of_lt_of_le hε (hKo p₂ hp₂K).2.1)
      (lt_of_le_of_lt (hKo p₂ hp₂K).2.2 (by linarith))
  have hw_active : ∀ S : Finset (Fin 6), 0 < w S → ∃ s, S = coalOfSigns s := by
    intro S hS
    have hmem := hq_supp S hS
    simp only [cover, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨s, hs, -⟩ := hmem
    exact ⟨s, hs⟩
  have hsing_of_zero : ∀ (tri : Finset (Fin 6)), w tri = 0 →
      (∀ s : Bool × Bool × Bool, ∀ i ∈ tri, i ∈ coalOfSigns s →
        coalOfSigns s = {i} ∨ coalOfSigns s = tri) →
      ∀ i ∈ tri, 0 < w {i} := by
    intro tri hwtri honly i hi
    suffices w {i} = 1 by linarith
    rw [← hw_bal i, Finset.sum_eq_single {i} (fun S hS hSne ↦ ?_) (by simp)]
    refine le_antisymm (not_lt.1 fun hwS ↦ ?_) (hw0 S)
    obtain ⟨s, rfl⟩ := hw_active S hwS
    rcases honly s i hi (Finset.mem_filter.1 hS).2 with heq | heq
    · exact hSne heq
    · rw [heq] at hwS; linarith
  by_cases hEven : q ∈ cover {0, 2, 4}
  · have hOdd_not : q ∉ cover {1, 3, 5} := fun ho ↦ hnot_both ⟨hEven, ho⟩
    have hw_odd : w {1, 3, 5} = 0 :=
      le_antisymm (not_lt.1 fun hpos ↦ hOdd_not (hq_supp _ hpos)) (hw0 _)
    have hpos := hsing_of_zero {1, 3, 5} hw_odd (by
      rintro ⟨s0, s1, s2⟩ i; cases s0 <;> cases s1 <;> cases s2 <;> fin_cases i <;> decide)
    have h1' : q ∈ reg (true, true, false) :=
      hcover_eq _ ▸ hq_supp {1} (hpos 1 (by decide))
    have h3' : q ∈ reg (false, true, true) :=
      hcover_eq _ ▸ hq_supp {3} (hpos 3 (by decide))
    have h5' : q ∈ reg (false, false, false) :=
      hcover_eq _ ▸ hq_supp {5} (hpos 5 (by decide))
    simp only [reg, Bool.false_eq_true, ↓reduceIte, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq] at h1' h3' h5'
    obtain ⟨K₁, hK₁, hR₁⟩ := h1'; obtain ⟨K₃, hK₃, hR₃⟩ := h3'; obtain ⟨K₅, hK₅, hR₅⟩ := h5'
    obtain ⟨ℓ, ⟨x₁, hl₁, hx₁⟩, ⟨x₃, hl₃, hx₃⟩, ⟨x₅, hl₅, hx₅⟩⟩ :=
      (hasTkProperty_three_iff _).1 hT3 K₁ hK₁ K₃ hK₃ K₅ hK₅
    have r1 := hR₁ x₁ hx₁; have r3 := hR₃ x₃ hx₃; have r5 := hR₅ x₅ hx₅
    exact not_collinear_odd_triple
      (lt_of_lt_of_le hε r1.1) (lt_of_lt_of_le hε r1.2.1) (lt_of_le_of_lt r1.2.2 (by linarith))
      (lt_of_le_of_lt r3.1 (by linarith)) (lt_of_lt_of_le hε r3.2.1) (lt_of_lt_of_le hε r3.2.2)
      (lt_of_le_of_lt r5.1 (by linarith)) (lt_of_le_of_lt r5.2.1 (by linarith))
      (lt_of_le_of_lt r5.2.2 (by linarith)) ℓ hl₁ hl₃ hl₅
  · have hw_even : w {0, 2, 4} = 0 :=
      le_antisymm (not_lt.1 fun hpos ↦ hEven (hq_supp _ hpos)) (hw0 _)
    have hpos := hsing_of_zero {0, 2, 4} hw_even (by
      rintro ⟨s0, s1, s2⟩ i; cases s0 <;> cases s1 <;> cases s2 <;> fin_cases i <;> decide)
    have h0' : q ∈ reg (true, false, false) :=
      hcover_eq _ ▸ hq_supp {0} (hpos 0 (by decide))
    have h2' : q ∈ reg (true, true, true) :=
      hcover_eq _ ▸ hq_supp {2} (hpos 2 (by decide))
    have h4' : q ∈ reg (false, false, true) :=
      hcover_eq _ ▸ hq_supp {4} (hpos 4 (by decide))
    simp only [reg, Bool.false_eq_true, ↓reduceIte, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq] at h0' h2' h4'
    obtain ⟨K₀, hK₀, hR₀⟩ := h0'; obtain ⟨K₂, hK₂, hR₂⟩ := h2'; obtain ⟨K₄, hK₄, hR₄⟩ := h4'
    obtain ⟨ℓ, ⟨x₀, hl₀, hx₀⟩, ⟨x₂, hl₂, hx₂⟩, ⟨x₄, hl₄, hx₄⟩⟩ :=
      (hasTkProperty_three_iff _).1 hT3 K₀ hK₀ K₂ hK₂ K₄ hK₄
    have r0 := hR₀ x₀ hx₀; have r2 := hR₂ x₂ hx₂; have r4 := hR₄ x₄ hx₄
    exact not_collinear_even_triple
      (lt_of_lt_of_le hε r0.1) (lt_of_le_of_lt r0.2.1 (by linarith))
      (lt_of_le_of_lt r0.2.2 (by linarith))
      (lt_of_lt_of_le hε r2.1) (lt_of_lt_of_le hε r2.2.1) (lt_of_lt_of_le hε r2.2.2)
      (lt_of_le_of_lt r4.1 (by linarith)) (lt_of_le_of_lt r4.2.1 (by linarith))
      (lt_of_lt_of_le hε r4.2.2) ℓ hl₀ hl₂ hl₄

/-- **McGinnis–Zerbib Theorem (2022)** (`main.tex:267`): if a finite family of nonempty compact
connected sets in `ℝ²` satisfies `T(3)`, then it can be pierced by `3` lines. -/
theorem mcginnis_zerbib_three_lines_of_T3 (F : Finset (Set Pt))
    (hne : ∀ K ∈ F, K.Nonempty)
    (hcomp : ∀ K ∈ F, IsCompact K)
    (hconn : ∀ K ∈ F, IsPreconnected K)
    (hT3 : HasTkProperty 3 (F : Set (Set Pt))) :
    PierceableBy 3 (F : Set (Set Pt)) :=
  scale_reduce_to_ball mcginnis_zerbib_unit_ball F hne hcomp hconn hT3

/-! ### Observation 3.2 (`main.tex:271-277`) and Open Question 1 (`main.tex:594-598`) -/

private theorem segment2D_compact_connected (s : Segment2D) :
    s.toClosedSet.Nonempty ∧ IsCompact s.toClosedSet ∧ IsPreconnected s.toClosedSet := by
  refine ⟨⟨s.p, left_mem_segment ℝ s.p s.q⟩, ?_, (convex_segment s.p s.q).isPreconnected⟩
  rw [Segment2D.toClosedSet_eq_segment, segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- **Observation 3.2 (`main.tex:271-277`)**: for any finite family `F` of segments and
anti-segments in `ℝ²`:
1. If any three elements of `F` can be pierced by a line (`T(3)`), then `F` can be pierced by
   four lines.
2. If any four elements of `F` can be pierced by a line (`T(4)`), then `F` can be pierced by
   three lines. -/
theorem obs_gallai_segments_antisegments (F : Finset GeoObj) :
    (HasTkProperty 3 (GeoObj.toSet '' (F : Set GeoObj)) →
      PierceableBy 4 (GeoObj.toSet '' (F : Set GeoObj))) ∧
    (HasTkProperty 4 (GeoObj.toSet '' (F : Set GeoObj)) →
      PierceableBy 3 (GeoObj.toSet '' (F : Set GeoObj))) := by
  classical
  let segs : Finset (Set Pt) := F.biUnion fun g ↦
    match g with | .seg s => {s.toClosedSet} | .antiSeg _ => ∅
  let antis : Finset AntiSegment2D := F.biUnion fun g ↦
    match g with | .seg _ => ∅ | .antiSeg a => {a}
  have hsegs_sub : (segs : Set (Set Pt)) ⊆ GeoObj.toSet '' (F : Set GeoObj) := by
    intro S hS
    simp only [Finset.mem_coe, segs, Finset.mem_biUnion] at hS
    obtain ⟨g, hgF, hgS⟩ := hS
    cases g with
    | seg s =>
      simp only [Finset.mem_singleton] at hgS
      exact ⟨.seg s, hgF, hgS.symm⟩
    | antiSeg a => exact absurd hgS (Finset.notMem_empty _)
  have hsplit : GeoObj.toSet '' (F : Set GeoObj) ⊆
      (segs : Set (Set Pt)) ∪ (AntiSegment2D.toSet '' (antis : Set AntiSegment2D)) := by
    rintro _ ⟨g, hgF, rfl⟩
    cases g with
    | seg s =>
      left
      simp only [Finset.mem_coe, segs, Finset.mem_biUnion]
      exact ⟨.seg s, hgF, Finset.mem_singleton_self _⟩
    | antiSeg a =>
      right
      refine ⟨a, ?_, rfl⟩
      simp only [Finset.mem_coe, antis, Finset.mem_biUnion]
      exact ⟨.antiSeg a, hgF, Finset.mem_singleton_self _⟩
  have hanti1 : PierceableBy 1 (AntiSegment2D.toSet '' (antis : Set AntiSegment2D)) := by
    obtain ⟨ℓ, hℓ⟩ := exists_line_piercing_all_antiSegments antis
    exact ⟨{ℓ}, by simp, fun _ ⟨a, ha, hEq⟩ ↦ ⟨ℓ, Finset.mem_singleton_self _, hEq ▸ hℓ a ha⟩⟩
  have hseg_props : ∀ K ∈ segs, K.Nonempty ∧ IsCompact K ∧ IsPreconnected K := by
    intro K hK
    simp only [segs, Finset.mem_biUnion] at hK
    obtain ⟨g, _, hgK⟩ := hK
    cases g with
    | seg s =>
      simp only [Finset.mem_singleton] at hgK
      subst hgK; exact segment2D_compact_connected s
    | antiSeg a => exact absurd hgK (Finset.notMem_empty _)
  constructor
  · intro hT3
    have h3 : PierceableBy 3 (segs : Set (Set Pt)) :=
      mcginnis_zerbib_three_lines_of_T3 segs
        (fun K hK ↦ (hseg_props K hK).1)
        (fun K hK ↦ (hseg_props K hK).2.1)
        (fun K hK ↦ (hseg_props K hK).2.2)
        (hasTkProperty_mono hsegs_sub hT3)
    exact pierceableBy_mono le_rfl hsplit (pierceableBy_union h3 hanti1)
  · intro hT4
    have h2 : PierceableBy 2 (segs : Set (Set Pt)) :=
      eckhoff_two_lines_of_T4 segs
        (fun K hK ↦ (hseg_props K hK).1)
        (fun K hK ↦ (hseg_props K hK).2.1)
        (fun K hK ↦ (hseg_props K hK).2.2)
        (hasTkProperty_mono hsegs_sub hT4)
    exact pierceableBy_mono le_rfl hsplit (pierceableBy_union h2 hanti1)

/-- **Open Question 1 (`conj:2lines`, `main.tex:594-596`)**: does every finite family of line
segments in the plane with the `T(3)` property admit a piercing by two lines? -/
@[expose] def OpenQuestionTwoLines : Prop :=
  ∀ S : Finset Segment2D,
    HasTkProperty 3 (Segment2D.toClosedSet '' (S : Set Segment2D)) →
    PierceableBy 2 (Segment2D.toClosedSet '' (S : Set Segment2D))

/-- Remark after Open Question 1 (`main.tex:598`): a positive answer to `OpenQuestionTwoLines`
implies that any finite `T(3)` family of segments and anti-segments can be pierced by `3` lines,
making Theorem 3.3 (`thm:3lines_necessary`) tight. -/
theorem openQuestionTwoLines_implies_three_lines (hOQ : OpenQuestionTwoLines)
    (F : Finset GeoObj) (hT3 : HasTkProperty 3 (GeoObj.toSet '' (F : Set GeoObj))) :
    PierceableBy 3 (GeoObj.toSet '' (F : Set GeoObj)) := by
  classical
  let segs : Finset Segment2D := F.biUnion fun g ↦
    match g with | .seg s => {s} | .antiSeg _ => ∅
  let antis : Finset AntiSegment2D := F.biUnion fun g ↦
    match g with | .seg _ => ∅ | .antiSeg a => {a}
  have hsegs_sub : Segment2D.toClosedSet '' (segs : Set Segment2D) ⊆
      GeoObj.toSet '' (F : Set GeoObj) := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [Finset.mem_coe, segs, Finset.mem_biUnion] at hs
    obtain ⟨g, hgF, hg⟩ := hs
    cases g with
    | seg s' =>
      simp only [Finset.mem_singleton] at hg
      exact ⟨.seg s', hgF, hg ▸ rfl⟩
    | antiSeg a => exact absurd hg (Finset.notMem_empty _)
  have hsplit : GeoObj.toSet '' (F : Set GeoObj) ⊆
      (Segment2D.toClosedSet '' (segs : Set Segment2D)) ∪
      (AntiSegment2D.toSet '' (antis : Set AntiSegment2D)) := by
    rintro _ ⟨g, hgF, rfl⟩
    cases g with
    | seg s =>
      left
      refine ⟨s, ?_, rfl⟩
      simp only [Finset.mem_coe, segs, Finset.mem_biUnion]
      exact ⟨.seg s, hgF, Finset.mem_singleton_self _⟩
    | antiSeg a =>
      right
      refine ⟨a, ?_, rfl⟩
      simp only [Finset.mem_coe, antis, Finset.mem_biUnion]
      exact ⟨.antiSeg a, hgF, Finset.mem_singleton_self _⟩
  have h2 := hOQ segs (hasTkProperty_mono hsegs_sub hT3)
  have hanti1 : PierceableBy 1 (AntiSegment2D.toSet '' (antis : Set AntiSegment2D)) := by
    obtain ⟨ℓ, hℓ⟩ := exists_line_piercing_all_antiSegments antis
    exact ⟨{ℓ}, by simp, fun _ ⟨a, ha, hEq⟩ ↦ ⟨ℓ, Finset.mem_singleton_self _, hEq ▸ hℓ a ha⟩⟩
  exact pierceableBy_mono le_rfl hsplit (pierceableBy_union h2 hanti1)

end Papers.arxiv_2604_23330

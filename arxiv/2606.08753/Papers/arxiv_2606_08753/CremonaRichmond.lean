module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Tight-Binding Spectra of
   Finite Incidence Geometries: From Spatial Localization to $SU(6)$ Flavor Symmetry",
   arXiv:2606.08753 (v1), https://arxiv.org/abs/2606.08753. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.DoubleSix
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Sets
public import Papers.arxiv_2606_08753.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Spectral Analysis of the Cremona–Richmond $15_3$ Configuration

Formalization of Part IIa (§6–§7) and Part III (§10) of `arXiv:2606.08753v1` (P. Nurowski,
*Tight-Binding Spectra of Finite Incidence Geometries: From Spatial Localization to $SU(6)$
Flavor Symmetry*) under standard Lean axioms: the $15_3$ configuration ($GQ(2,2)$) and Tutte
8-cage girth, collineation group `S_6` vs. order-1440 full Levi automorphism group (erratum to
§6), Kneser graph `KG(6,2)` reduction, complete 30-dimensional tight-binding spectrum with §7
flat-band normalization erratum, and completion to the 27 lines of the cubic surface.
-/

namespace Papers.arxiv_2606_08753

public section

open scoped Matrix

/-! ### Section 1: Cremona–Richmond $15_3$ Configuration, $GQ(2,2)$, and Tutte 8-Cage -/

section Configuration

open Configuration

/-- The 15 tritangent planes (duads / unordered pairs from `Fin 6`), matching the vertex type of
`SimpleGraph.kneserGraph (Fin 6) 2`. -/
abbrev CremonaPlane : Type := {s : Finset (Fin 6) // s.card = 2}

/-- The 15 lines (synthemes / partitions of `Fin 6` into 3 pairwise disjoint pairs). -/
abbrev CremonaLine : Type :=
  {S : Finset CremonaPlane // S.card = 3 ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p.1 q.1}

/-- Incidence: a plane `p` is incident with a line `l` iff the duad `p` belongs to `l`. -/
scoped instance instMembershipCremona : Membership CremonaPlane CremonaLine where mem l p := p ∈ l.1

/-- Decidability of incidence in the Cremona–Richmond configuration. -/
scoped instance instDecidableMemCremona (p : CremonaPlane) (l : CremonaLine) :
    Decidable (p ∈ l) := inferInstanceAs (Decidable (p ∈ l.1))

/-- Local finiteness of the Cremona–Richmond Levi graph. -/
noncomputable scoped instance instLocallyFiniteCremonaLeviGraph :
    (leviGraph CremonaPlane CremonaLine).LocallyFinite := fun _ ↦ Fintype.ofFinite _

@[simp] lemma mem_cremonaLine_iff (p : CremonaPlane) (l : CremonaLine) : p ∈ l ↔ p ∈ l.1 := by rfl

private def mkPair (a b : Fin 6) (h : a ≠ b) : CremonaPlane := ⟨{a, b}, Finset.card_pair h⟩
private lemma mkPair_val (a b : Fin 6) (h : a ≠ b) : (mkPair a b h).1 = {a, b} := rfl
private lemma pair_nonempty (p : CremonaPlane) : p.1.Nonempty :=
  Finset.card_pos.mp (by rw [p.2]; omega)
private def pairMin (p : CremonaPlane) : Fin 6 := p.1.min' (pair_nonempty p)
private def pairMax (p : CremonaPlane) : Fin 6 := p.1.max' (pair_nonempty p)
private lemma pairMin_lt_pairMax (p : CremonaPlane) : pairMin p < pairMax p := by
  obtain ⟨a, b, hab, hpab⟩ := Finset.card_eq_two.mp p.2
  rcases lt_or_eq_of_le (Finset.min'_le _ _ (Finset.max'_mem p.1 (pair_nonempty p))) with
    hlt | heq
  · exact hlt
  · have hall : ∀ x ∈ p.1, x = pairMin p := fun x hx ↦
      le_antisymm ((Finset.le_max' p.1 x hx).trans_eq heq.symm) (Finset.min'_le p.1 x hx)
    exact absurd ((hall a (by rw [hpab]; simp)).trans (hall b (by rw [hpab]; simp)).symm) hab
private lemma pair_eq_pairMin_pairMax (p : CremonaPlane) : p.1 = {pairMin p, pairMax p} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [p.2, Finset.card_pair (ne_of_lt (pairMin_lt_pairMax p))])).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx.elim (fun h ↦ h ▸ Finset.min'_mem p.1 _) (fun h ↦ h ▸ Finset.max'_mem p.1 _)
private lemma disjoint_pair_ne {p q : CremonaPlane} (h : Disjoint p.1 q.1) : p ≠ q := by
  rintro rfl; obtain ⟨x, hx⟩ := pair_nonempty p; exact Finset.disjoint_left.mp h hx hx
private def complementPair (p q : CremonaPlane) (h : Disjoint p.1 q.1) : CremonaPlane :=
  ⟨Finset.univ \ (p.1 ∪ q.1), by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint h, p.2, q.2]⟩
private lemma complementPair_disj_l (p q : CremonaPlane) (h : Disjoint p.1 q.1) :
    Disjoint p.1 (complementPair p q h).1 :=
  Finset.disjoint_left.mpr fun _ hx hx' ↦ by simp [complementPair, hx] at hx'
private lemma complementPair_disj_r (p q : CremonaPlane) (h : Disjoint p.1 q.1) :
    Disjoint q.1 (complementPair p q h).1 :=
  Finset.disjoint_left.mpr fun _ hx hx' ↦ by simp [complementPair, hx] at hx'
private def mkSyntheme (p q : CremonaPlane) (h : Disjoint p.1 q.1) : CremonaLine :=
  ⟨{p, q, complementPair p q h}, by
    have hpq : p ≠ q := disjoint_pair_ne h
    have hpr : p ≠ complementPair p q h := disjoint_pair_ne (complementPair_disj_l p q h)
    have hqr : q ≠ complementPair p q h := disjoint_pair_ne (complementPair_disj_r p q h)
    refine ⟨by rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton], fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hdl := complementPair_disj_l p q h; have hdr := complementPair_disj_r p q h
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact h | exact h.symm | exact hdl | exact hdl.symm |
        exact hdr | exact hdr.symm⟩
private lemma mem_mkSyntheme_left (p q : CremonaPlane) (h : Disjoint p.1 q.1) :
    p ∈ mkSyntheme p q h := by simp [mkSyntheme]
private lemma mem_mkSyntheme_right (p q : CremonaPlane) (h : Disjoint p.1 q.1) :
    q ∈ mkSyntheme p q h := by simp [mkSyntheme]

/-- The three constituent pairs of any syntheme partition `Fin 6`. -/
theorem cremonaLine_biUnion_eq_univ (l : CremonaLine) :
    l.1.biUnion Subtype.val = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun p hp q hq hpq ↦ l.2.2 p hp q hq hpq),
    Finset.sum_congr rfl (fun p _ ↦ p.2), Finset.sum_const, smul_eq_mul, l.2.1, Fintype.card_fin]

private lemma cremonaLine_eq_mkSyntheme {p q : CremonaPlane} {l : CremonaLine}
    (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) : l = mkSyntheme p q (l.2.2 p hp q hq hpq) := by
  have hdisj := l.2.2 p hp q hq hpq
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show ((l.1.erase p).erase q).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp, l.2.1])
  have hrm : r ∈ (l.1.erase p).erase q := by rw [hr]; simp
  have hr_l : r ∈ l.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrm)
  have hl_eq : l.1 = {p, q, r} := Finset.ext fun x ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩
    by_cases hxp : x = p; · exact Or.inl hxp
    by_cases hxq : x = q; · exact Or.inr (Or.inl hxq)
    exact Or.inr (Or.inr (Finset.mem_singleton.mp
      (hr ▸ Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr ⟨hxp, hx⟩⟩)))
  have hr_eq : r = complementPair p q hdisj := Subtype.ext <| Finset.ext fun a ↦ by
    simp only [complementPair, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      not_or]
    refine ⟨fun ha ↦ ⟨Finset.disjoint_right.mp (l.2.2 p hp r hr_l
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrm)).1.symm) ha,
      Finset.disjoint_right.mp (l.2.2 q hq r hr_l (Finset.mem_erase.mp hrm).1.symm) ha⟩,
      fun ⟨hap, haq⟩ ↦ ?_⟩
    have huniv : a ∈ ({p, q, r} : Finset CremonaPlane).biUnion Subtype.val := by
      rw [← hl_eq, cremonaLine_biUnion_eq_univ]; exact Finset.mem_univ a
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at huniv
    rcases huniv with ⟨_, rfl | rfl | rfl, has⟩
    · exact absurd has hap
    · exact absurd has haq
    · exact has
  exact Subtype.ext (by change l.1 = {p, q, complementPair p q hdisj}; rw [hl_eq, hr_eq])

/-- There are exactly 15 planes (duads) in the Cremona–Richmond configuration. -/
theorem card_cremonaPlane : Fintype.card CremonaPlane = 15 := by
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]; decide

/-- The Cremona–Richmond configuration is partial linear. -/
theorem cremona_partialLinear : PartialLinear CremonaPlane CremonaLine := by
  rw [partialLinear_iff]; intro p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · exact Or.inr ((cremonaLine_eq_mkSyntheme h₁₁ h₂₁ hp).trans
      (cremonaLine_eq_mkSyntheme h₁₂ h₂₂ hp).symm)

private lemma card_disjoint_pairs (p : CremonaPlane) :
    (Finset.univ.filter fun q : CremonaPlane ↦ Disjoint p.1 q.1).card = 6 := by
  have heq : (Finset.univ.filter fun q : CremonaPlane ↦ Disjoint p.1 q.1).card =
      ((Finset.univ \ p.1).powersetCard 2).card :=
    Finset.card_bij (fun q _ ↦ q.1)
      (fun q hq ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, Finset.disjoint_right.mp (Finset.mem_filter.mp hq).2 hx⟩, q.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.disjoint_right.mpr
          fun x hx ↦ (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hs).1 hx)).2⟩, rfl⟩)
  rw [heq, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, p.2]; decide
private lemma card_linesThrough_cremona (p : CremonaPlane) :
    (Finset.univ.filter fun l : CremonaLine ↦ p ∈ l).card = 3 := by
  have hdouble : ∑ l ∈ Finset.univ.filter (fun l : CremonaLine ↦ p ∈ l), (l.1.erase p).card =
      (Finset.univ.filter fun q : CremonaPlane ↦ Disjoint p.1 q.1).card := by
    rw [← Finset.card_biUnion]
    · apply congrArg Finset.card; ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, mem_cremonaLine_iff]
      exact ⟨fun ⟨l, hpl, hqp, hql⟩ ↦ l.2.2 p hpl q hql hqp.symm,
        fun hdisj ↦ ⟨mkSyntheme p q hdisj, mem_mkSyntheme_left p q hdisj,
          (disjoint_pair_ne hdisj).symm, mem_mkSyntheme_right p q hdisj⟩⟩
    · intro l₁ hl₁ l₂ hl₂ hne
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
      rw [Finset.mem_erase] at hq₁ hq₂
      exact hne ((cremonaLine_eq_mkSyntheme hl₁ hq₁.2 hq₁.1.symm).trans
        (cremonaLine_eq_mkSyntheme hl₂ hq₂.2 hq₂.1.symm).symm)
  have hsum : ∑ l ∈ Finset.univ.filter (fun l : CremonaLine ↦ p ∈ l), (l.1.erase p).card =
      2 * (Finset.univ.filter fun l : CremonaLine ↦ p ∈ l).card := by
    rw [Finset.sum_congr rfl (fun l hl ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hl).2, l.2.1]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [card_disjoint_pairs, hsum] at hdouble; omega

/-- The Cremona–Richmond configuration is a symmetric `15_3` configuration. -/
theorem cremona_isSymmetricConfig : IsSymmetricConfig CremonaPlane CremonaLine 3 := by
  rw [isSymmetricConfig_iff]
  refine ⟨⟨fun _ ↦ Finite.of_fintype _, fun p ↦ ?_⟩, ⟨fun _ ↦ Finite.of_fintype _, fun l ↦ ?_⟩⟩
  · rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_linesThrough_cremona p
  · rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa [Finset.filter_mem_eq_inter] using l.2.1
/-- There are exactly 15 lines (synthemes) in the Cremona–Richmond configuration. -/
theorem card_cremonaLine : Fintype.card CremonaLine = 15 := by
  have : IsSymmetricConfig CremonaPlane CremonaLine 3 := cremona_isSymmetricConfig
  rw [← IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
    (P := CremonaPlane) (L := CremonaLine) (k := 3) (by omega), card_cremonaPlane]
/-- The Cremona–Richmond Levi graph has exactly 30 vertices. -/
theorem card_cremonaVertices : Fintype.card (CremonaPlane ⊕ CremonaLine) = 30 := by
  rw [Fintype.card_sum, card_cremonaPlane, card_cremonaLine]
/-- The Cremona–Richmond Levi graph is 3-regular. -/
theorem isRegular_cremonaLeviGraph : (leviGraph CremonaPlane CremonaLine).IsRegularOfDegree 3 :=
  isRegularOfDegree_leviGraph_iff.mpr cremona_isSymmetricConfig
/-- The Cremona–Richmond Levi graph has exactly 45 edges. -/
theorem card_cremonaEdges : (leviGraph CremonaPlane CremonaLine).edgeFinset.card = 45 := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (leviGraph CremonaPlane CremonaLine)
  rw [Finset.sum_congr rfl fun v _ ↦ by convert isRegular_cremonaLeviGraph v, Finset.sum_const,
    Finset.card_univ, card_cremonaVertices] at h
  norm_num at h; omega

/-- The generalized quadrangle $GQ(2,2)$ axiom for the Cremona–Richmond configuration. -/
theorem cremona_gq22_axiom (p : CremonaPlane) (l : CremonaLine) (hpl : p ∉ l) :
    ∃! pl : CremonaPlane × CremonaLine, p ∈ pl.2 ∧ pl.1 ∈ pl.2 ∧ pl.1 ∈ l := by
  obtain ⟨a, b, hab, hpab⟩ := Finset.card_eq_two.mp p.2
  obtain ⟨q₁, hq₁l, haq₁⟩ :=
    Finset.mem_biUnion.mp (cremonaLine_biUnion_eq_univ l ▸ Finset.mem_univ a)
  obtain ⟨q₂, hq₂l, hbq₂⟩ :=
    Finset.mem_biUnion.mp (cremonaLine_biUnion_eq_univ l ▸ Finset.mem_univ b)
  have hq₁₂ : q₁ ≠ q₂ := by
    rintro rfl
    have hsub : p.1 ⊆ q₁.1 := fun x hx ↦ by
      rw [hpab, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hpl ((Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [p.2, q₁.2]))) ▸ hq₁l)
  obtain ⟨q₃, hq₃⟩ := Finset.card_eq_one.mp (show ((l.1.erase q₁).erase q₂).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq₁₂.symm, hq₂l⟩),
      Finset.card_erase_of_mem hq₁l, l.2.1])
  have hq₃m : q₃ ∈ (l.1.erase q₁).erase q₂ := by rw [hq₃]; simp
  have hq₃l : q₃ ∈ l.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq₃m)
  have hdisj : Disjoint p.1 q₃.1 := by
    rw [hpab, Finset.disjoint_left]; intro x hx hxq₃
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.disjoint_left.mp (l.2.2 q₁ hq₁l q₃ hq₃l
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq₃m)).1.symm) haq₁ hxq₃
    · exact Finset.disjoint_left.mp (l.2.2 q₂ hq₂l q₃ hq₃l
        (Finset.mem_erase.mp hq₃m).1.symm) hbq₂ hxq₃
  refine ⟨(q₃, mkSyntheme p q₃ hdisj),
    ⟨mem_mkSyntheme_left p q₃ hdisj, mem_mkSyntheme_right p q₃ hdisj, hq₃l⟩, ?_⟩
  rintro ⟨q, m⟩ ⟨hpm, hqm, hql⟩
  have hpq : p ≠ q := fun h ↦ hpl (h ▸ hql); have hdisjq : Disjoint p.1 q.1 := m.2.2 p hpm q hqm hpq
  have hq_eq : q = q₃ := Finset.mem_singleton.mp (hq₃ ▸ Finset.mem_erase.mpr
    ⟨fun h ↦ Finset.disjoint_left.mp hdisjq (by rw [hpab]; simp) (h ▸ hbq₂),
     Finset.mem_erase.mpr ⟨fun h ↦ Finset.disjoint_left.mp hdisjq (by rw [hpab]; simp)
       (h ▸ haq₁), hql⟩⟩)
  subst hq_eq; exact Prod.ext rfl (cremonaLine_eq_mkSyntheme hpm hqm hpq)

/-- The Cremona–Richmond configuration satisfies `Configuration.IsGeneralizedQuadrangle`. -/
theorem cremona_isGeneralizedQuadrangle : IsGeneralizedQuadrangle CremonaPlane CremonaLine := by
  rw [isGeneralizedQuadrangle_iff]
  refine ⟨cremona_partialLinear, ⟨mkPair 0 1 (by decide)⟩, ?_, ?_, ?_⟩
  · intro p l hpl; obtain ⟨⟨q, m⟩, ⟨hpm, hqm, hql⟩, huniq⟩ := cremona_gq22_axiom p l hpl
    exact ⟨q, ⟨hql, m, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦
      congrArg Prod.fst (huniq (q', m') ⟨hpm', hq'm', hq'l⟩)⟩
  · intro l; obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hl⟩ := Finset.card_eq_three.mp l.2.1
    refine ⟨p₁, p₂, p₃, ?_, ?_, ?_, h₁₂, h₁₃, h₂₃⟩ <;> simp [mem_cremonaLine_iff, hl]
  · intro p
    obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃, hl⟩ := Finset.card_eq_three.mp (card_linesThrough_cremona p)
    have hm : ∀ l ∈ ({l₁, l₂, l₃} : Finset CremonaLine), p ∈ l := fun l hx ↦ by
      rw [← hl] at hx; exact (Finset.mem_filter.mp hx).2
    exact ⟨l₁, l₂, l₃, hm l₁ (by simp), hm l₂ (by simp), hm l₃ (by simp), h₁₂, h₁₃, h₂₃⟩

private lemma not_isCycle_length_six_cremona (u : CremonaPlane ⊕ CremonaLine)
    (w : (leviGraph CremonaPlane CremonaLine).Walk u u) (hw : w.IsCycle) : w.length ≠ 6 := by
  have hnotri := (hasNoTriangles_iff (P := CremonaPlane) (L := CremonaLine)).mp
    (@IsGeneralizedQuadrangle.hasNoTriangles _ _ _ cremona_isGeneralizedQuadrangle)
  intro hlen
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅; have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases u with a₁ | b₁
  · cases v₁ with | inl _ => exact not_leviGraph_adj_inl_inl h₁ | inr b₁ =>
    cases v₂ with | inr _ => exact not_leviGraph_adj_inr_inr h₂ | inl a₂ =>
    cases v₃ with | inl _ => exact not_leviGraph_adj_inl_inl h₃ | inr b₂ =>
    cases v₄ with | inr _ => exact not_leviGraph_adj_inr_inr h₄ | inl a₃ =>
    cases v₅ with | inl _ => exact not_leviGraph_adj_inl_inl h₅ | inr b₃ =>
    obtain ⟨⟨_, h13, _, h15, _⟩, ⟨_, h24, _, h2u⟩, ⟨_, h35, _⟩, ⟨_, h4u⟩, _, _⟩ := hnd
    exact hnotri a₁ a₂ a₃ b₁ b₂ b₃ (fun h ↦ h2u (congrArg _ h.symm))
      (fun h ↦ h4u (congrArg _ h.symm)) (fun h ↦ h24 (congrArg _ h)) (fun h ↦ h13 (congrArg _ h))
      (fun h ↦ h15 (congrArg _ h)) (fun h ↦ h35 (congrArg _ h)) (leviGraph_adj_inl_inr.mp h₁)
      (leviGraph_adj_inr_inl.mp h₂) (leviGraph_adj_inl_inr.mp h₃) (leviGraph_adj_inr_inl.mp h₄)
      (leviGraph_adj_inl_inr.mp h₅) (leviGraph_adj_inr_inl.mp h₆)
  · cases v₁ with | inr _ => exact not_leviGraph_adj_inr_inr h₁ | inl a₁ =>
    cases v₂ with | inl _ => exact not_leviGraph_adj_inl_inl h₂ | inr b₂ =>
    cases v₃ with | inr _ => exact not_leviGraph_adj_inr_inr h₃ | inl a₂ =>
    cases v₄ with | inl _ => exact not_leviGraph_adj_inl_inl h₄ | inr b₃ =>
    cases v₅ with | inr _ => exact not_leviGraph_adj_inr_inr h₅ | inl a₃ =>
    obtain ⟨⟨_, h13, _, h15, _⟩, ⟨_, h24, _, h2u⟩, ⟨_, h35, _⟩, ⟨_, h4u⟩, _, _⟩ := hnd
    exact hnotri a₁ a₂ a₃ b₂ b₃ b₁ (fun h ↦ h13 (congrArg _ h)) (fun h ↦ h15 (congrArg _ h))
      (fun h ↦ h35 (congrArg _ h)) (fun h ↦ h24 (congrArg _ h)) (fun h ↦ h2u (congrArg _ h))
      (fun h ↦ h4u (congrArg _ h)) (leviGraph_adj_inl_inr.mp h₂) (leviGraph_adj_inr_inl.mp h₃)
      (leviGraph_adj_inl_inr.mp h₄) (leviGraph_adj_inr_inl.mp h₅) (leviGraph_adj_inl_inr.mp h₆)
      (leviGraph_adj_inr_inl.mp h₁)

/-- The Levi graph of the Cremona–Richmond configuration (the Tutte 8-cage) has extended
girth `8`. -/
theorem egirth_cremonaLeviGraph : (leviGraph CremonaPlane CremonaLine).egirth = 8 := by
  refine le_antisymm ?_ ?_
  · let p₁ := mkPair 0 1 (by decide); let p₂ := mkPair 2 3 (by decide)
    let p₃ := mkPair 0 4 (by decide); let p₄ := mkPair 3 5 (by decide)
    let l₁ := mkSyntheme p₁ p₂ (by decide); let l₂ := mkSyntheme p₂ p₃ (by decide)
    let l₃ := mkSyntheme p₃ p₄ (by decide); let l₄ := mkSyntheme p₄ p₁ (by decide)
    let c : (leviGraph CremonaPlane CremonaLine).Walk (Sum.inl p₁) (Sum.inl p₁) :=
      .cons (leviGraph_adj_inl_inr.mpr (mem_mkSyntheme_left p₁ p₂ (by decide)))
        (.cons (leviGraph_adj_inr_inl.mpr (mem_mkSyntheme_right p₁ p₂ (by decide)))
          (.cons (leviGraph_adj_inl_inr.mpr (mem_mkSyntheme_left p₂ p₃ (by decide)))
            (.cons (leviGraph_adj_inr_inl.mpr (mem_mkSyntheme_right p₂ p₃ (by decide)))
              (.cons (leviGraph_adj_inl_inr.mpr (mem_mkSyntheme_left p₃ p₄ (by decide)))
                (.cons (leviGraph_adj_inr_inl.mpr (mem_mkSyntheme_right p₃ p₄ (by decide)))
                  (.cons (leviGraph_adj_inl_inr.mpr (mem_mkSyntheme_left p₄ p₁ (by decide)))
                    (.cons (leviGraph_adj_inr_inl.mpr (mem_mkSyntheme_right p₄ p₁ (by decide)))
                      .nil)))))))
    have ⟨hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄⟩ :
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
        l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ := by decide
    have hc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [c, l₁, l₂, l₃, l₄, SimpleGraph.Walk.isPath_def, hp₁₂.symm, hp₁₃.symm, hp₁₄.symm,
        hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄], by simp [c]⟩
    exact hc.egirth_le_length
  · rw [SimpleGraph.le_egirth]; intro u w hw
    have h4 := four_le_length_of_isCycle_leviGraph hw
    have hne4 := forall_isCycle_length_ne_four_leviGraph_iff_partialLinear.mpr
      cremona_partialLinear u w hw
    have hne6 := not_isCycle_length_six_cremona u w hw
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
    change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞); exact Nat.cast_le.mpr (by omega)

/-- The `ℕ`-valued girth of the Cremona–Richmond Levi graph equals `8`. -/
theorem girth_cremonaLeviGraph : (leviGraph CremonaPlane CremonaLine).girth = 8 := by
  rw [SimpleGraph.girth, egirth_cremonaLeviGraph]; rfl

end Configuration

/-! ### Section 2: Automorphism Group, Explicit Duality, and Erratum to §6 -/

section Automorphisms

open Configuration

private abbrev crG := leviGraph CremonaPlane CremonaLine

private def permPlaneEquiv (σ : Equiv.Perm (Fin 6)) : CremonaPlane ≃ CremonaPlane :=
  (SimpleGraph.kneserGraphIso σ 2).toEquiv
private lemma permPlaneEquiv_val (σ : Equiv.Perm (Fin 6)) (p : CremonaPlane) :
    (permPlaneEquiv σ p).1 = p.1.map σ.toEmbedding := SimpleGraph.kneserGraphIso_apply_val σ 2 p
private def permLineMap (σ : Equiv.Perm (Fin 6)) (l : CremonaLine) : CremonaLine :=
  ⟨l.1.map (permPlaneEquiv σ).toEmbedding, by
    refine ⟨by rw [Finset.card_map, l.2.1], fun p hp q hq hpq ↦ ?_⟩
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp; obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    change Disjoint (permPlaneEquiv σ p').1 (permPlaneEquiv σ q').1
    rw [permPlaneEquiv_val, permPlaneEquiv_val]
    exact (Finset.disjoint_map σ.toEmbedding).mpr
      (l.2.2 p' hp' q' hq' (fun h ↦ hpq (congrArg _ h)))⟩
private lemma permPlaneEquiv_comp (σ τ : Equiv.Perm (Fin 6)) (p : CremonaPlane) :
    permPlaneEquiv (σ * τ) p = permPlaneEquiv σ (permPlaneEquiv τ p) := Subtype.ext <| by
  ext x; simp only [permPlaneEquiv_val, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨τ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩
private lemma permPlaneEquiv_one (p : CremonaPlane) : permPlaneEquiv 1 p = p :=
  Subtype.ext <| Finset.ext fun x ↦ by
    rw [permPlaneEquiv_val, Finset.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ (show a = x from h) ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
private lemma permLineMap_comp (σ τ : Equiv.Perm (Fin 6)) (l : CremonaLine) :
    permLineMap (σ * τ) l = permLineMap σ (permLineMap τ l) := Subtype.ext <| Finset.ext fun p ↦ by
  simp only [permLineMap, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨permPlaneEquiv τ q, ⟨q, hq, rfl⟩,
      (permPlaneEquiv_comp σ τ q).symm.trans h⟩,
    fun ⟨_, ⟨q, hq, rfl⟩, h⟩ ↦ ⟨q, hq, (permPlaneEquiv_comp σ τ q).trans h⟩⟩
private lemma permLineMap_one (l : CremonaLine) : permLineMap 1 l = l :=
  Subtype.ext <| Finset.ext fun p ↦ by
    simp only [permLineMap, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨q, hq, h⟩ ↦ (permPlaneEquiv_one q ▸ h) ▸ hq, fun hp ↦ ⟨p, hp, permPlaneEquiv_one p⟩⟩
private def permLineEquiv (σ : Equiv.Perm (Fin 6)) : CremonaLine ≃ CremonaLine :=
  ⟨permLineMap σ, permLineMap σ⁻¹,
    fun l ↦ by rw [← permLineMap_comp, inv_mul_cancel, permLineMap_one],
    fun l ↦ by rw [← permLineMap_comp, mul_inv_cancel, permLineMap_one]⟩

/-- Group homomorphism embedding `S_6` into the collineation group of the Cremona–Richmond
configuration. -/
def permToCollineation :
    Equiv.Perm (Fin 6) →* Collineation CremonaPlane CremonaLine where
  toFun σ := ⟨permPlaneEquiv σ, permLineEquiv σ,
    fun {p l} ↦ by simp [mem_cremonaLine_iff, permLineEquiv, permLineMap]⟩
  map_one' := Collineation.ext (Equiv.ext permPlaneEquiv_one) (Equiv.ext permLineMap_one)
  map_mul' σ τ := Collineation.ext
    (Equiv.ext (permPlaneEquiv_comp σ τ)) (Equiv.ext (permLineMap_comp σ τ))

private def planeStar (a : Fin 6) : Finset CremonaPlane :=
  Finset.univ.filter fun p : CremonaPlane ↦ a ∈ p.1
private lemma card_planeStar (a : Fin 6) : (planeStar a).card = 5 := by revert a; decide
private lemma planeStar_injective : Function.Injective planeStar := by
  intro a b h; revert a b h; decide
private lemma eq_planeStar_of_intersecting_card_five {F : Finset CremonaPlane}
    (hcard : F.card = 5) (hint : ∀ p ∈ F, ∀ q ∈ F, ¬ Disjoint p.1 q.1) :
    ∃ a : Fin 6, F = planeStar a := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨a, b, hab, hpab⟩ := Finset.card_eq_two.mp p.2
  have hstar : ∀ x : Fin 6, (∀ q ∈ F, x ∈ q.1) → F = planeStar x := fun x hx ↦
    Finset.eq_of_subset_of_card_le (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, hx q hq⟩)
      (by rw [hcard, card_planeStar])
  by_cases ha : ∀ q ∈ F, a ∈ q.1; · exact ⟨a, hstar a ha⟩
  by_cases hb : ∀ q ∈ F, b ∈ q.1; · exact ⟨b, hstar b hb⟩
  push Not at ha hb; obtain ⟨q₁, hq₁F, haq₁⟩ := ha; obtain ⟨q₂, hq₂F, hbq₂⟩ := hb
  have hmem_other : ∀ {r s : CremonaPlane} {u v : Fin 6}, r.1 = {u, v} → ¬ Disjoint r.1 s.1 →
      u ∉ s.1 → v ∈ s.1 := fun hr hnd hu ↦ by
    obtain ⟨x, hxr, hxs⟩ := Finset.not_disjoint_iff.mp hnd
    rw [hr, Finset.mem_insert, Finset.mem_singleton] at hxr
    exact hxr.elim (fun h ↦ absurd (h ▸ hxs) hu) (fun h ↦ h ▸ hxs)
  have hbq₁ : b ∈ q₁.1 := hmem_other hpab (hint p hp q₁ hq₁F) haq₁
  have haq₂ : a ∈ q₂.1 := hmem_other (hpab.trans (Finset.pair_comm a b)) (hint p hp q₂ hq₂F) hbq₂
  obtain ⟨c, hcq₁, hcq₂⟩ := Finset.not_disjoint_iff.mp (hint q₁ hq₁F q₂ hq₂F)
  have hca : c ≠ a := fun h ↦ haq₁ (h ▸ hcq₁); have hcb : c ≠ b := fun h ↦ hbq₂ (h ▸ hcq₂)
  have pair_of_mem : ∀ {r : CremonaPlane} {u v : Fin 6}, u ≠ v → u ∈ r.1 → v ∈ r.1 →
      r.1 = {u, v} := fun {r _ _} huv hu hv ↦ (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (by rw [r.2, Finset.card_pair huv])).symm
  have hq₁_eq : q₁.1 = {b, c} := pair_of_mem hcb.symm hbq₁ hcq₁
  have hq₂_eq : q₂.1 = {a, c} := pair_of_mem hca.symm haq₂ hcq₂
  have hsub : F ⊆ {p, q₁, q₂} := fun r hrF ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, hxp, hxr⟩ := Finset.not_disjoint_iff.mp (hint p hp r hrF)
    rw [hpab, Finset.mem_insert, Finset.mem_singleton] at hxp; rcases hxp with rfl | rfl
    · by_cases hbr : b ∈ r.1
      · exact Or.inl (Subtype.ext ((pair_of_mem hab hxr hbr).trans hpab.symm))
      · exact Or.inr (Or.inr (Subtype.ext ((pair_of_mem hca.symm hxr
          (hmem_other hq₁_eq (hint q₁ hq₁F r hrF) hbr)).trans hq₂_eq.symm)))
    · by_cases har : a ∈ r.1
      · exact Or.inl (Subtype.ext ((pair_of_mem hab har hxr).trans hpab.symm))
      · exact Or.inr (Or.inl (Subtype.ext ((pair_of_mem hcb.symm hxr
          (hmem_other hq₂_eq (hint q₂ hq₂F r hrF) har)).trans hq₁_eq.symm)))
  have hle3 : F.card ≤ 3 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))); omega

private lemma permToCollineation_bijective : Function.Bijective permToCollineation := by
  constructor
  · intro σ τ h; refine Equiv.ext fun a ↦ ?_
    have hpt : ∀ p : CremonaPlane, permPlaneEquiv σ p = permPlaneEquiv τ p := fun p ↦
      congrArg (fun g : Collineation CremonaPlane CremonaLine ↦ g.pointEquiv p) h
    let b : Fin 6 := a + 1; let c : Fin 6 := a + 2
    have ⟨hba, hca, hbc⟩ : b ≠ a ∧ c ≠ a ∧ b ≠ c := by fin_cases a <;> decide
    have h1 := congrArg Subtype.val (hpt (mkPair a b hba.symm))
    have h2 := congrArg Subtype.val (hpt (mkPair a c hca.symm))
    simp only [permPlaneEquiv_val, mkPair_val, Finset.map_insert, Finset.map_singleton,
      Equiv.coe_toEmbedding] at h1 h2
    have hm1 : σ a ∈ ({τ a, τ b} : Finset (Fin 6)) := by rw [← h1]; simp
    have hm2 : σ a ∈ ({τ a, τ c} : Finset (Fin 6)) := by rw [← h2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    exact hm1.elim id fun h1' ↦ hm2.elim id fun h2' ↦
      absurd (τ.injective (h1'.symm.trans h2')) hbc
  · intro g
    have hcol : ∀ u v : CremonaPlane,
        Disjoint u.1 v.1 ↔ u ≠ v ∧ ∃ l : CremonaLine, u ∈ l ∧ v ∈ l := fun u v ↦
      ⟨fun h ↦ ⟨disjoint_pair_ne h, mkSyntheme u v h, mem_mkSyntheme_left u v h,
        mem_mkSyntheme_right u v h⟩, fun ⟨hne, l, hu, hv⟩ ↦ l.2.2 u hu v hv hne⟩
    have hdisj_iff : ∀ p q : CremonaPlane,
        Disjoint (g.pointEquiv p).1 (g.pointEquiv q).1 ↔ Disjoint p.1 q.1 := fun p q ↦ by
      rw [hcol, hcol]
      refine ⟨fun ⟨hne, l, hu, hv⟩ ↦ ⟨fun h ↦ hne (congrArg _ h), g.lineEquiv.symm l,
        by simpa using (g.mem_iff' (p := p) (l := g.lineEquiv.symm l)).mp (by simpa using hu),
        by simpa using (g.mem_iff' (p := q) (l := g.lineEquiv.symm l)).mp (by simpa using hv)⟩,
        fun ⟨hne, l, hu, hv⟩ ↦ ⟨fun h ↦ hne (g.pointEquiv.injective h), g.lineEquiv l,
          g.mem_iff'.mpr hu, g.mem_iff'.mpr hv⟩⟩
    have hstar : ∀ a : Fin 6, ∃ b : Fin 6, (planeStar a).image g.pointEquiv = planeStar b :=
      fun a ↦ eq_planeStar_of_intersecting_card_five
        (by rw [Finset.card_image_of_injective _ g.pointEquiv.injective, card_planeStar])
        (fun p hp q hq ↦ by
          obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
          rw [hdisj_iff, Finset.not_disjoint_iff]
          exact ⟨a, (Finset.mem_filter.mp hp').2, (Finset.mem_filter.mp hq').2⟩)
    choose f hf using hstar
    have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ planeStar_injective <| by
      have h1 : (planeStar a₁).image g.pointEquiv = (planeStar a₂).image g.pointEquiv := by
        rw [hf a₁, hf a₂, h]
      exact Finset.ext fun p ↦ ⟨fun hp ↦ by
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (h1 ▸ Finset.mem_image_of_mem _ hp)
        exact (g.pointEquiv.injective hqp) ▸ hq, fun hp ↦ by
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (h1.symm ▸ Finset.mem_image_of_mem _ hp)
        exact (g.pointEquiv.injective hqp) ▸ hq⟩
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hpt : (permToCollineation σ).pointEquiv = g.pointEquiv :=
      Equiv.ext fun p ↦ Subtype.ext <| by
      obtain ⟨a, b, hab, hpab⟩ := Finset.card_eq_two.mp p.2
      have hfm : ∀ x ∈ p.1, f x ∈ (g.pointEquiv p).1 := fun x hx ↦
        (Finset.mem_filter.mp (show g.pointEquiv p ∈ planeStar (f x) by
          rw [← hf x]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hx⟩))).2
      change (permPlaneEquiv σ p).1 = (g.pointEquiv p).1; rw [permPlaneEquiv_val, hpab]
      exact Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding,
          Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact hfm _ (by rw [hpab]; simp))
        (by rw [(g.pointEquiv p).2, Finset.card_map, Finset.card_pair hab])
    refine ⟨σ, Collineation.ext hpt (Equiv.ext fun l ↦ Subtype.ext (Finset.ext fun p ↦ ?_))⟩
    have h1 : p = (permToCollineation σ).pointEquiv ((permToCollineation σ).pointEquiv.symm p) :=
      by simp
    change p ∈ (permToCollineation σ).lineEquiv l ↔ p ∈ g.lineEquiv l
    conv_lhs => rw [h1]
    conv_rhs => rw [show p = g.pointEquiv (g.pointEquiv.symm p) by simp]
    rw [(permToCollineation σ).mem_iff', g.mem_iff', hpt]

/-- The collineation group of the Cremona–Richmond $15_3$ configuration is isomorphic to `S_6`. -/
noncomputable def cremonaCollineationEquiv :
    Collineation CremonaPlane CremonaLine ≃* Equiv.Perm (Fin 6) :=
  (MulEquiv.ofBijective permToCollineation permToCollineation_bijective).symm

/-- The collineation group of the Cremona–Richmond configuration has order `720`. -/
theorem card_cremonaCollineation : Nat.card (Collineation CremonaPlane CremonaLine) = 720 := by
  rw [Nat.card_congr cremonaCollineationEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]; decide

/-! #### Explicit involutive duality (outer automorphism of `S_6`) -/

private def polarityRaw (a b : Fin 6) : Finset (Finset (Fin 6)) :=
  match a.val, b.val with
  | 0, 5 => {{0, 5}, {1, 4}, {2, 3}} | 1, 5 => {{1, 5}, {0, 2}, {3, 4}}
  | 2, 5 => {{2, 5}, {1, 3}, {0, 4}} | 3, 5 => {{3, 5}, {2, 4}, {0, 1}}
  | 4, 5 => {{4, 5}, {0, 3}, {1, 2}} | 0, 1 => {{3, 5}, {0, 4}, {1, 2}}
  | 1, 2 => {{4, 5}, {0, 1}, {2, 3}} | 2, 3 => {{0, 5}, {1, 2}, {3, 4}}
  | 3, 4 => {{1, 5}, {2, 3}, {0, 4}} | 0, 4 => {{2, 5}, {3, 4}, {0, 1}}
  | 0, 2 => {{1, 5}, {0, 3}, {2, 4}} | 1, 3 => {{2, 5}, {1, 4}, {0, 3}}
  | 2, 4 => {{3, 5}, {0, 2}, {1, 4}} | 0, 3 => {{4, 5}, {1, 3}, {0, 2}}
  | 1, 4 => {{0, 5}, {2, 4}, {1, 3}} | _, _ => {{0, 1}, {2, 3}, {4, 5}}
private lemma polarityRaw_valid (a b : Fin 6) (hab : a < b) :
    (polarityRaw a b).card = 3 ∧ (∀ s ∈ polarityRaw a b, s.card = 2) ∧
    (∀ s ∈ polarityRaw a b, ∀ t ∈ polarityRaw a b, s ≠ t → Disjoint s t) := by
  revert a b hab; decide
private lemma polarityRaw_symm (a b c d : Fin 6) (hab : a < b) (hcd : c < d) :
    ({a, b} : Finset (Fin 6)) ∈ polarityRaw c d ↔
      ({c, d} : Finset (Fin 6)) ∈ polarityRaw a b := by revert a b c d hab hcd; decide
private lemma polarityRaw_inj (a b c d : Fin 6) (hab : a < b) (hcd : c < d) :
    polarityRaw a b = polarityRaw c d → a = c ∧ b = d := by revert a b c d hab hcd; decide
private def polarityMap (p : CremonaPlane) : CremonaLine :=
  let S := polarityRaw (pairMin p) (pairMax p)
  have hv := polarityRaw_valid (pairMin p) (pairMax p) (pairMin_lt_pairMax p)
  ⟨S.attach.image (fun x ↦ ⟨x.1, hv.2.1 x.1 x.2⟩), by
    have hinj : Function.Injective
        (fun x : {s // s ∈ S} ↦ (⟨x.1, hv.2.1 x.1 x.2⟩ : CremonaPlane)) :=
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hv.1],
      fun u hu v hv' huv ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv'
    exact hv.2.2 x.1 x.2 y.1 y.2 (fun h ↦ huv (Subtype.ext h))⟩
private lemma mem_polarityMap_iff (p q : CremonaPlane) :
    p ∈ polarityMap q ↔ p.1 ∈ polarityRaw (pairMin q) (pairMax q) := by
  simp only [mem_cremonaLine_iff, polarityMap, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨_, hs, hsp⟩ ↦ congrArg Subtype.val hsp ▸ hs, fun hp ↦ ⟨p.1, hp, Subtype.ext rfl⟩⟩
private lemma polarityMap_symm (p q : CremonaPlane) : p ∈ polarityMap q ↔ q ∈ polarityMap p := by
  rw [mem_polarityMap_iff, mem_polarityMap_iff, pair_eq_pairMin_pairMax p,
    pair_eq_pairMin_pairMax q]
  exact polarityRaw_symm _ _ _ _ (pairMin_lt_pairMax p) (pairMin_lt_pairMax q)
private lemma polarityMap_bijective : Function.Bijective polarityMap := by
  refine (Fintype.bijective_iff_injective_and_card polarityMap).mpr
    ⟨fun p q h ↦ ?_, by rw [card_cremonaPlane, card_cremonaLine]⟩
  have hraw : polarityRaw (pairMin p) (pairMax p) = polarityRaw (pairMin q) (pairMax q) :=
    Finset.ext fun s ↦ ⟨fun hs ↦ (mem_polarityMap_iff ⟨s,
        (polarityRaw_valid _ _ (pairMin_lt_pairMax p)).2.1 s hs⟩ q).mp
      (h ▸ (mem_polarityMap_iff _ p).mpr hs), fun hs ↦ (mem_polarityMap_iff ⟨s,
        (polarityRaw_valid _ _ (pairMin_lt_pairMax q)).2.1 s hs⟩ p).mp
      (h.symm ▸ (mem_polarityMap_iff _ q).mpr hs)⟩
  obtain ⟨hmin, hmax⟩ := polarityRaw_inj _ _ _ _ (pairMin_lt_pairMax p) (pairMin_lt_pairMax q) hraw
  exact Subtype.ext (by rw [pair_eq_pairMin_pairMax p, pair_eq_pairMin_pairMax q, hmin, hmax])
private noncomputable def polarityEquiv : CremonaPlane ≃ CremonaLine :=
  Equiv.ofBijective polarityMap polarityMap_bijective

/-- Explicit involutive duality automorphism of the 30-vertex Tutte 8-cage swapping the 15
planes and the 15 lines. -/
noncomputable def cremonaDuality :
    leviGraph CremonaPlane CremonaLine ≃g leviGraph CremonaPlane CremonaLine where
  toFun := Sum.elim (fun p ↦ Sum.inr (polarityEquiv p)) (fun l ↦ Sum.inl (polarityEquiv.symm l))
  invFun := Sum.elim (fun p ↦ Sum.inr (polarityEquiv p)) (fun l ↦ Sum.inl (polarityEquiv.symm l))
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp
  map_rel_iff' := fun {u v} ↦ by
    have haux : ∀ (p : CremonaPlane) (l : CremonaLine),
        polarityEquiv.symm l ∈ polarityEquiv p ↔ p ∈ l := fun p l ↦ by
      conv_rhs => rw [← polarityEquiv.apply_symm_apply l]
      exact polarityMap_symm (polarityEquiv.symm l) p
    cases u <;> cases v <;>
      simp [not_leviGraph_adj_inl_inl, not_leviGraph_adj_inr_inr,
        leviGraph_adj_inr_inl, leviGraph_adj_inl_inr, haux]

/-- `cremonaDuality` maps every plane vertex `Sum.inl p` to a line vertex `Sum.inr _`. -/
theorem cremonaDuality_inl (p : CremonaPlane) :
    ∃ l : CremonaLine, cremonaDuality (Sum.inl p) = Sum.inr l := ⟨polarityEquiv p, rfl⟩
/-- `cremonaDuality` maps every line vertex `Sum.inr l` to a plane vertex `Sum.inl _`. -/
theorem cremonaDuality_inr (l : CremonaLine) :
    ∃ p : CremonaPlane, cremonaDuality (Sum.inr l) = Sum.inl p := ⟨polarityEquiv.symm l, rfl⟩
/-- `cremonaDuality` is an involution on the Tutte 8-cage. -/
@[simp] theorem cremonaDuality_involutive (u : CremonaPlane ⊕ CremonaLine) :
    cremonaDuality (cremonaDuality u) = u := by cases u <;> simp [cremonaDuality]

/-- The Cremona–Richmond Levi graph (Tutte 8-cage) is connected. -/
theorem connected_cremonaLeviGraph : (leviGraph CremonaPlane CremonaLine).Connected := by
  have hstep : ∀ p q : CremonaPlane, Disjoint p.1 q.1 → crG.Reachable (Sum.inl p) (Sum.inl q) :=
    fun p q h ↦ (SimpleGraph.Adj.reachable (leviGraph_adj_inl_inr.mpr
      (mem_mkSyntheme_left p q h))).trans
      (SimpleGraph.Adj.reachable (leviGraph_adj_inr_inl.mpr (mem_mkSyntheme_right p q h)))
  have hreach_planes : ∀ p q : CremonaPlane, crG.Reachable (Sum.inl p) (Sum.inl q) := fun p q ↦ by
    by_cases hpq : p = q; · subst hpq; exact SimpleGraph.Reachable.refl _
    by_cases hdisj : Disjoint p.1 q.1; · exact hstep p q hdisj
    obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hdisj
    have h1 : 1 ≤ (p.1 ∩ q.1).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxp, hxq⟩⟩
    have hu := Finset.card_union_add_card_inter p.1 q.1; rw [p.2, q.2] at hu
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (show 2 ≤ (Finset.univ \
      (p.1 ∪ q.1)).card by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]; omega)
    let r : CremonaPlane := ⟨s, hs_card⟩
    exact (hstep p r (Finset.disjoint_right.mpr fun z hz ↦ (not_or.mp
        (Finset.mem_union.not.mp (Finset.mem_sdiff.mp (hs_sub hz)).2)).1)).trans
      (hstep r q (Finset.disjoint_left.mpr fun z hz ↦ (not_or.mp
        (Finset.mem_union.not.mp (Finset.mem_sdiff.mp (hs_sub hz)).2)).2))
  have hline : ∀ l : CremonaLine, ∃ p : CremonaPlane, crG.Adj (Sum.inr l) (Sum.inl p) := fun l ↦ by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [l.2.1]; omega : 0 < l.1.card)
    exact ⟨p, leviGraph_adj_inr_inl.mpr hp⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨Sum.inl (mkPair 0 1 (by decide))⟩
  cases u with
  | inl p => cases v with
    | inl q => exact hreach_planes p q
    | inr l => obtain ⟨q, hql⟩ := hline l; exact (hreach_planes p q).trans hql.symm.reachable
  | inr l₁ => obtain ⟨p₁, hp₁⟩ := hline l₁; cases v with
    | inl p₂ => exact hp₁.reachable.trans (hreach_planes p₁ p₂)
    | inr l₂ => obtain ⟨p₂, hp₂⟩ := hline l₂
                exact (hp₁.reachable.trans (hreach_planes p₁ p₂)).trans hp₂.symm.reachable

private lemma leviAut_bipartition_dichotomy (φ : crG ≃g crG) :
    (∀ u, (φ u).isLeft = u.isLeft) ∨ (∀ u, (φ u).isLeft = !u.isLeft) := by
  let p₀ : CremonaPlane := mkPair 0 1 (by decide)
  have hstep : ∀ u v, crG.Adj u v → v.isLeft = !u.isLeft := fun u v huv ↦ by
    cases u <;> cases v <;>
      first | rfl | exact absurd huv not_leviGraph_adj_inl_inl |
        exact absurd huv not_leviGraph_adj_inr_inr
  have hwalk : ∀ {a b} (w : crG.Walk a b),
      ((φ b).isLeft == b.isLeft) = ((φ a).isLeft == a.isLeft) := fun w ↦ by
    induction w with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      rw [ih, hstep _ _ hxy, hstep _ _ (φ.map_rel_iff.mpr hxy)]
      cases (φ x).isLeft <;> cases x.isLeft <;> rfl
  cases h0 : (φ (Sum.inl p₀)).isLeft
  · right; intro u; obtain ⟨w⟩ := connected_cremonaLeviGraph (Sum.inl p₀) u
    have hw := hwalk w; rw [h0] at hw
    cases hφu : (φ u).isLeft <;> cases hu : u.isLeft <;> simp [hφu, hu] at hw ⊢
  · left; intro u; obtain ⟨w⟩ := connected_cremonaLeviGraph (Sum.inl p₀) u
    have hw := hwalk w; rw [h0] at hw
    cases hφu : (φ u).isLeft <;> cases hu : u.isLeft <;> simp [hφu, hu] at hw ⊢
private def extractInl {α β : Type*} (u : α ⊕ β) (hu : u.isLeft = true) : α :=
  match u with | Sum.inl a => a | Sum.inr _ => False.elim (by simp at hu)
private def extractInr {α β : Type*} (u : α ⊕ β) (hu : u.isLeft = false) : β :=
  match u with | Sum.inl _ => False.elim (by simp at hu) | Sum.inr b => b
private lemma inl_extractInl {α β : Type*} (u : α ⊕ β) (hu : u.isLeft = true) :
    Sum.inl (extractInl u hu) = u := by cases u with | inl _ => rfl | inr _ => simp at hu
private lemma inr_extractInr {α β : Type*} (u : α ⊕ β) (hu : u.isLeft = false) :
    Sum.inr (extractInr u hu) = u := by cases u with | inl _ => simp at hu | inr _ => rfl
private def collineationOfPreserving (φ : crG ≃g crG) (hpres : ∀ u, (φ u).isLeft = u.isLeft) :
    Collineation CremonaPlane CremonaLine := by
  have hs : ∀ u, (φ.symm u).isLeft = u.isLeft := fun u ↦ by
    have := hpres (φ.symm u); simpa using this.symm
  have hL : ∀ p, (φ (Sum.inl p)).isLeft = true := fun p ↦ hpres _
  have hLs : ∀ p, (φ.symm (Sum.inl p)).isLeft = true := fun p ↦ hs _
  have hR : ∀ l, (φ (Sum.inr l)).isLeft = false := fun l ↦ hpres _
  have hRs : ∀ l, (φ.symm (Sum.inr l)).isLeft = false := fun l ↦ hs _
  exact ⟨⟨fun p ↦ extractInl (φ (Sum.inl p)) (hL p),
      fun p ↦ extractInl (φ.symm (Sum.inl p)) (hLs p),
      fun p ↦ Sum.inl_injective (by dsimp; rw [inl_extractInl, inl_extractInl]; simp),
      fun p ↦ Sum.inl_injective (by dsimp; rw [inl_extractInl, inl_extractInl]; simp)⟩,
    ⟨fun l ↦ extractInr (φ (Sum.inr l)) (hR l),
      fun l ↦ extractInr (φ.symm (Sum.inr l)) (hRs l),
      fun l ↦ Sum.inr_injective (by dsimp; rw [inr_extractInr, inr_extractInr]; simp),
      fun l ↦ Sum.inr_injective (by dsimp; rw [inr_extractInr, inr_extractInr]; simp)⟩,
    fun {p l} ↦ by
      rw [← leviGraph_adj_inl_inr, ← leviGraph_adj_inl_inr]; dsimp only [Equiv.coe_fn_mk]
      rw [inl_extractInl, inr_extractInr]; exact φ.map_rel_iff⟩
private lemma leviGraphIso_collineationOfPreserving (φ : crG ≃g crG)
    (hpres : ∀ u, (φ u).isLeft = u.isLeft) :
    (collineationOfPreserving φ hpres).toIso.leviGraphIso = φ := by
  ext u; cases u with
  | inl p => rw [Iso.leviGraphIso_apply_inl]; exact inl_extractInl (φ (Sum.inl p)) (hpres _)
  | inr l => rw [Iso.leviGraphIso_apply_inr]; exact inr_extractInr (φ (Sum.inr l)) (hpres _)
private lemma collineation_eq_of_leviGraphIso_eq {g₁ g₂ : Collineation CremonaPlane CremonaLine}
    (h : g₁.toIso.leviGraphIso = g₂.toIso.leviGraphIso) : g₁ = g₂ :=
  Collineation.ext
    (Equiv.ext fun p ↦ Sum.inl_injective <| by
      simpa only [Iso.leviGraphIso_apply_inl] using congrArg (fun f ↦ f (Sum.inl p)) h)
    (Equiv.ext fun l ↦ Sum.inr_injective <| by
      simpa only [Iso.leviGraphIso_apply_inr] using congrArg (fun f ↦ f (Sum.inr l)) h)
private lemma cremonaDuality_isLeft (u : CremonaPlane ⊕ CremonaLine) :
    (cremonaDuality u).isLeft = !u.isLeft := by cases u <;> rfl

/-- Bijection decomposing the full automorphism group of the 30-vertex Tutte 8-cage into
bipartition-preserving collineations (`false`) and duality-composed collineations (`true`). -/
noncomputable def cremonaLeviAutEquiv :
    (leviGraph CremonaPlane CremonaLine ≃g leviGraph CremonaPlane CremonaLine) ≃
      Bool × Collineation CremonaPlane CremonaLine := by
  let toF : (crG ≃g crG) → Bool × Collineation CremonaPlane CremonaLine := fun φ ↦
    if h : ∀ u, (φ u).isLeft = u.isLeft then (false, collineationOfPreserving φ h)
    else (true, collineationOfPreserving (φ.trans cremonaDuality) (fun u ↦ by
      rw [RelIso.trans_apply, cremonaDuality_isLeft,
        (leviAut_bipartition_dichotomy φ).resolve_left h u, Bool.not_not]))
  let invF : Bool × Collineation CremonaPlane CremonaLine → (crG ≃g crG) := fun p ↦
    if p.1 then p.2.toIso.leviGraphIso.trans cremonaDuality else p.2.toIso.leviGraphIso
  refine ⟨toF, invF, fun φ ↦ ?_, fun ⟨b, g⟩ ↦ ?_⟩
  · dsimp only [toF]; split_ifs with h
    · dsimp only [invF]; exact leviGraphIso_collineationOfPreserving φ h
    · dsimp only [invF]; rw [leviGraphIso_collineationOfPreserving]
      ext u; simp [RelIso.trans_apply]
  · cases b
    · change toF g.toIso.leviGraphIso = (false, g); dsimp only [toF]; split_ifs with h
      · exact Prod.ext rfl (collineation_eq_of_leviGraphIso_eq
          (leviGraphIso_collineationOfPreserving _ h))
      · exfalso; apply h; intro u; cases u <;>
          simp [Iso.leviGraphIso_apply_inl, Iso.leviGraphIso_apply_inr]
    · change toF (g.toIso.leviGraphIso.trans cremonaDuality) = (true, g)
      dsimp only [toF]; split_ifs with h
      · exfalso; have h0 := h (Sum.inl (mkPair 0 1 (by decide)))
        rw [RelIso.trans_apply, cremonaDuality_isLeft, Iso.leviGraphIso_apply_inl] at h0; simp at h0
      · refine Prod.ext rfl (collineation_eq_of_leviGraphIso_eq ?_)
        rw [leviGraphIso_collineationOfPreserving]; ext u; simp [RelIso.trans_apply]

/-- The full graph automorphism group of the 30-vertex Tutte 8-cage has order `1440`. -/
theorem card_cremonaLeviAut :
    Nat.card (leviGraph CremonaPlane CremonaLine ≃g leviGraph CremonaPlane CremonaLine) = 1440 := by
  rw [Nat.card_congr cremonaLeviAutEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_bool, card_cremonaCollineation]

/-- **Erratum to §6**: the full automorphism group of the 30-vertex Tutte 8-cage has order
`1440` and is therefore not isomorphic to `S_6` of order `720`. -/
theorem cremona_leviAut_not_iso_permSix :
    IsEmpty ((leviGraph CremonaPlane CremonaLine ≃g
      leviGraph CremonaPlane CremonaLine) ≃* Equiv.Perm (Fin 6)) := by
  refine ⟨fun e ↦ ?_⟩; have h1 := card_cremonaLeviAut
  have h2 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rw [Nat.card_congr e.toEquiv, h2] at h1; omega

end Automorphisms

/-! ### Section 3: Exact Kneser Graph `KG(6,2)` Reduction -/

section KneserReduction

/-- Exact matrix reduction `B * Bᵀ = 3 I + A_{KG(6,2)}` over any semiring `K`. -/
theorem incidenceMatrix_mul_transpose_cremona (K : Type*) [Semiring K] :
    incidenceMatrix CremonaPlane CremonaLine K *
      (incidenceMatrix CremonaPlane CremonaLine K)ᵀ =
      3 • (1 : Matrix CremonaPlane CremonaPlane K) +
      (SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix K := by
  ext p q
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, nsmul_eq_mul]
  have hsum : (∑ l : CremonaLine, incidenceMatrix CremonaPlane CremonaLine K p l *
        (incidenceMatrix CremonaPlane CremonaLine K)ᵀ l q) =
      ((Finset.univ.filter fun l : CremonaLine ↦ p ∈ l ∧ q ∈ l).card : K) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [Matrix.transpose_apply, incidenceMatrix_apply]
      by_cases hp : p ∈ l <;> by_cases hq : q ∈ l <;> simp [hp, hq]
  rw [hsum]
  by_cases hpq : p = q
  · subst hpq
    rw [show (Finset.univ.filter fun l : CremonaLine ↦ p ∈ l ∧ p ∈ l) =
      Finset.univ.filter fun l : CremonaLine ↦ p ∈ l from by ext l; simp,
      card_linesThrough_cremona p]; simp
  · by_cases hdisj : Disjoint p.1 q.1
    · have hfilt : (Finset.univ.filter fun l : CremonaLine ↦ p ∈ l ∧ q ∈ l) =
          {mkSyntheme p q hdisj} := Finset.ext fun l ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hp, hq⟩ ↦ cremonaLine_eq_mkSyntheme hp hq hpq,
          fun h ↦ h ▸ ⟨mem_mkSyntheme_left p q hdisj, mem_mkSyntheme_right p q hdisj⟩⟩
      rw [hfilt, Finset.card_singleton]; simp [SimpleGraph.kneserGraph_adj, hpq, hdisj]
    · have hfilt : (Finset.univ.filter fun l : CremonaLine ↦ p ∈ l ∧ q ∈ l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun l _ ⟨hp, hq⟩ ↦ hdisj (l.2.2 p hp q hq hpq)
      rw [hfilt, Finset.card_empty]; simp [SimpleGraph.kneserGraph_adj, hpq, hdisj]

/-- On the plane sublattice, the squared tight-binding Hamiltonian equals
`t² • (3 I + A_{KG(6,2)})`. -/
theorem sq_tightBindingOp_cremona_plane {K : Type*} [CommRing K] (t : K)
    (ψ : CremonaPlane ⊕ CremonaLine → K) (p : CremonaPlane) :
    ((tightBindingOp CremonaPlane CremonaLine t) ^ 2) ψ (Sum.inl p) =
      t ^ 2 * ((3 • (1 : Matrix CremonaPlane CremonaPlane K) +
        (SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix K) *ᵥ (ψ ∘ Sum.inl)) p := by
  rw [sq_tightBindingOp_apply_inl, incidenceMatrix_mul_transpose_cremona]

end KneserReduction

/-! ### Section 4: Exact Spectral Decomposition on `ℂ^{30}` and Flat-Band Erratum -/

section SpectralDecomposition

private lemma sum_ordered_pairs_eq_two_mul_cremonaPlane {α : Type*} [AddCommMonoid α]
    (f : Fin 6 → Fin 6 → α) (hsym : ∀ a b, f a b = f b a) :
    (∑ a : Fin 6, ∑ b : Fin 6, if a = b then 0 else f a b) =
      2 • ∑ p : CremonaPlane, f (pairMin p) (pairMax p) := by
  have hlt : (∑ a : Fin 6, ∑ b : Fin 6, if a < b then f a b else 0) =
      ∑ p : CremonaPlane, f (pairMin p) (pairMax p) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun p _ ↦ (pairMin p, pairMax p))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairMin_lt_pairMax p⟩)
      (fun p₁ _ p₂ _ h ↦ Subtype.ext (by
        rw [pair_eq_pairMin_pairMax p₁, pair_eq_pairMin_pairMax p₂,
          (Prod.mk.inj h).1, (Prod.mk.inj h).2])) (fun ⟨a, b⟩ hab ↦ ?_) (fun _ _ ↦ rfl)
    have hlt' : a < b := (Finset.mem_filter.mp hab).2
    let p := mkPair a b (ne_of_lt hlt')
    refine ⟨p, Finset.mem_univ _, Prod.ext
      (le_antisymm (Finset.min'_le p.1 a (by simp [p, mkPair]))
        (Finset.le_min' p.1 (pair_nonempty p) a fun x hx ↦ by
          simp only [p, mkPair_val, Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ le_of_lt hlt')))
      (le_antisymm (Finset.max'_le p.1 (pair_nonempty p) b fun x hx ↦ by
          simp only [p, mkPair_val, Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (fun h ↦ h ▸ le_of_lt hlt') (fun h ↦ h ▸ le_rfl))
        (Finset.le_max' p.1 b (by simp [p, mkPair])))⟩
  have hgt : (∑ a : Fin 6, ∑ b : Fin 6, if b < a then f a b else 0) =
      ∑ p : CremonaPlane, f (pairMin p) (pairMax p) := by
    rw [← hlt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      by_cases h : a < b <;> simp [h, hsym a b]
  have hsplit : ∀ a b : Fin 6, (if a = b then (0 : α) else f a b) =
      (if a < b then f a b else 0) + (if b < a then f a b else 0) := fun a b ↦ by
    rcases lt_trichotomy a b with h | rfl | h <;> simp_all [ne_of_lt, ne_of_gt, lt_asymm]
  simp only [hsplit, Finset.sum_add_distrib, hlt, hgt, two_smul]

/-- The two normalized isotropic singlet eigenstates (`+3t` for `true`, `-3t` for `false`). -/
noncomputable def cremonaSinglet (s : Bool) : CremonaPlane ⊕ CremonaLine → ℂ :=
  (1 / (Real.sqrt 30 : ℂ)) • Sum.elim (fun _ ↦ 1) (fun _ ↦ if s then -1 else 1)

lemma cremonaSinglet_def (s : Bool) :
    cremonaSinglet s =
      (1 / (Real.sqrt 30 : ℂ)) • Sum.elim (fun _ ↦ 1) (fun _ ↦ if s then -1 else 1) := by rfl
@[simp] lemma cremonaSinglet_apply_inl (s : Bool) (p : CremonaPlane) :
    cremonaSinglet s (Sum.inl p) = 1 / (Real.sqrt 30 : ℂ) := by simp [cremonaSinglet_def]
@[simp] lemma cremonaSinglet_apply_inr (s : Bool) (l : CremonaLine) :
    cremonaSinglet s (Sum.inr l) = (if s then -1 else 1) / (Real.sqrt 30 : ℂ) := by
  simp [cremonaSinglet_def, div_eq_mul_inv, mul_comm]

/-- Each isotropic singlet `cremonaSinglet s` has unit squared Euclidean norm. -/
theorem cremonaSinglet_sqNorm (s : Bool) : sqNorm (cremonaSinglet s) = 1 := by
  rw [cremonaSinglet_def, sqNorm_smul]
  have hbase : sqNorm (Sum.elim (fun _ : CremonaPlane ↦ (1 : ℂ))
      (fun _ : CremonaLine ↦ if s then (-1 : ℂ) else 1)) = 30 := by
    rw [sqNorm_def, Fintype.sum_sum_type]
    cases s <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, norm_neg,
      norm_one, one_pow, Finset.sum_const, Finset.card_univ, card_cremonaPlane,
      card_cremonaLine] <;> norm_num
  rw [hbase, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 30),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)]; norm_num

/-- Each isotropic singlet `cremonaSinglet s` is nonzero. -/
theorem cremonaSinglet_ne_zero (s : Bool) : cremonaSinglet s ≠ 0 := fun h ↦ by
  have h1 := cremonaSinglet_sqNorm s; rw [h, sqNorm_def] at h1; simp at h1

/-- `cremonaSinglet true` is a `+3t` eigenstate and `cremonaSinglet false` is a `-3t`
eigenstate of the Cremona–Richmond tight-binding Hamiltonian. -/
theorem cremonaSinglet_mem_eigenspace (t : ℝ) (s : Bool) :
    cremonaSinglet s ∈ Module.End.eigenspace
      (tightBindingOp CremonaPlane CremonaLine (t : ℂ))
      (if s then 3 * (t : ℂ) else -3 * (t : ℂ)) := by
  rw [Module.End.mem_eigenspace_iff]; ext u; cases u with
  | inl p =>
    rw [tightBindingOp_apply_inl]
    have hsum : (∑ l : CremonaLine, if p ∈ l then cremonaSinglet s (Sum.inr l) else 0) =
        3 * ((if s then (-1 : ℂ) else 1) / (Real.sqrt 30 : ℂ)) := by
      simp only [cremonaSinglet_apply_inr, ← Finset.sum_filter, Finset.sum_const,
        card_linesThrough_cremona p, nsmul_eq_mul]; norm_cast
    rw [hsum, Pi.smul_apply, smul_eq_mul, cremonaSinglet_apply_inl]; cases s <;> simp <;> ring
  | inr l =>
    rw [tightBindingOp_apply_inr]
    have hsum : (∑ p : CremonaPlane, if p ∈ l then cremonaSinglet s (Sum.inl p) else 0) =
        3 * (1 / (Real.sqrt 30 : ℂ)) := by
      have hcard : (Finset.univ.filter fun p : CremonaPlane ↦ p ∈ l).card = 3 := by
        simpa [Finset.filter_mem_eq_inter] using l.2.1
      simp only [cremonaSinglet_apply_inl, ← Finset.sum_filter, Finset.sum_const, hcard,
        nsmul_eq_mul]; norm_cast
    rw [hsum, Pi.smul_apply, smul_eq_mul, cremonaSinglet_apply_inr]; cases s <;> simp <;> ring

/-! #### Tensor multiplet (`E = ±2t`, multiplicity 9 each) -/

/-- The 9-dimensional parameter space of symmetric zero-diagonal `6 × 6` complex matrices
whose rows sum to zero. -/
def cremonaTensorSpace : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ) where
  carrier := {W | W.IsSymm ∧ (∀ a, W a a = 0) ∧ (∀ a, ∑ b : Fin 6, W a b = 0)}
  add_mem' := fun ⟨hs₁, hd₁, hr₁⟩ ⟨hs₂, hd₂, hr₂⟩ ↦ ⟨hs₁.add hs₂, fun a ↦ by simp [hd₁ a, hd₂ a],
    fun a ↦ by simp [Finset.sum_add_distrib, hr₁ a, hr₂ a]⟩
  zero_mem' := ⟨Matrix.isSymm_zero, fun _ ↦ rfl, fun _ ↦ by simp⟩
  smul_mem' := fun c _ ⟨hs, hd, hr⟩ ↦
    ⟨hs.smul c, fun a ↦ by simp [hd a], fun a ↦ by simp [← Finset.mul_sum, hr a]⟩

@[simp] lemma mem_cremonaTensorSpace_iff (W : Matrix (Fin 6) (Fin 6) ℂ) :
    W ∈ cremonaTensorSpace ↔
      W.IsSymm ∧ (∀ a, W a a = 0) ∧ (∀ a, ∑ b : Fin 6, W a b = 0) := by rfl

/-- Linear map extracting a plane-sublattice amplitude from a `6 × 6` matrix via the
manifestly symmetric formula `φ_W({a, b}) = (1/2) * ∑_{x,y ∈ {a,b}} W_{xy}`. -/
noncomputable def tensorToPlane : Matrix (Fin 6) (Fin 6) ℂ →ₗ[ℂ] (CremonaPlane → ℂ) where
  toFun W p := (1 / 2 : ℂ) * ∑ a ∈ p.1, ∑ b ∈ p.1, W a b
  map_add' _ _ := by ext p; simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    ext p; simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      ← Finset.mul_sum]; ring

@[simp] lemma tensorToPlane_apply (W : Matrix (Fin 6) (Fin 6) ℂ) (p : CremonaPlane) :
    tensorToPlane W p = (1 / 2 : ℂ) * ∑ a ∈ p.1, ∑ b ∈ p.1, W a b := by rfl

private lemma tensorToPlane_apply_pair {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hs : W.IsSymm) (hd : ∀ a, W a a = 0) {a b : Fin 6} (hab : a ≠ b) :
    tensorToPlane W (mkPair a b hab) = W a b := by
  have hba : W b a = W a b := congrFun (congrFun hs a) b
  simp only [tensorToPlane_apply, mkPair_val, Finset.sum_pair hab, hd, zero_add, add_zero, hba]
  ring
private lemma tensorToPlane_apply_minMax {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hs : W.IsSymm) (hd : ∀ a, W a a = 0) (p : CremonaPlane) :
    tensorToPlane W p = W (pairMin p) (pairMax p) := by
  have hp : p = mkPair (pairMin p) (pairMax p) (ne_of_lt (pairMin_lt_pairMax p)) :=
    Subtype.ext (pair_eq_pairMin_pairMax p)
  conv_lhs => rw [hp]
  exact tensorToPlane_apply_pair hs hd (ne_of_lt (pairMin_lt_pairMax p))

/-- Linear map reconstructing a symmetric zero-diagonal `6 × 6` matrix from a plane-sublattice
amplitude `φ : CremonaPlane → ℂ`. -/
def planeToMatrix : (CremonaPlane → ℂ) →ₗ[ℂ] Matrix (Fin 6) (Fin 6) ℂ where
  toFun φ := Matrix.of fun a b ↦ if h : a = b then 0 else φ (mkPair a b h)
  map_add' _ _ := by ext a b; by_cases h : a = b <;> simp [h]
  map_smul' _ _ := by ext a b; by_cases h : a = b <;> simp [h]

private lemma planeToMatrix_isSymm (φ : CremonaPlane → ℂ) : (planeToMatrix φ).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, planeToMatrix, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceDIte]; exact congrArg φ (Subtype.ext (Finset.pair_comm b a))
private lemma planeToMatrix_diag (φ : CremonaPlane → ℂ) (a : Fin 6) :
    planeToMatrix φ a a = 0 := by simp [planeToMatrix]
private lemma tensorToPlane_planeToMatrix (φ : CremonaPlane → ℂ) :
    tensorToPlane (planeToMatrix φ) = φ := by
  ext p; obtain ⟨a, b, hab, hpab⟩ := Finset.card_eq_two.mp p.2
  rw [show p = mkPair a b hab from Subtype.ext hpab,
    tensorToPlane_apply_pair (planeToMatrix_isSymm φ) (planeToMatrix_diag φ) hab]
  simp [planeToMatrix, hab]
private lemma planeToMatrix_tensorToPlane {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hs : W.IsSymm) (hd : ∀ a, W a a = 0) : planeToMatrix (tensorToPlane W) = W := by
  ext a b; by_cases h : a = b
  · subst h; simp [planeToMatrix, hd]
  · simp only [planeToMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, h, ↓reduceDIte]
    exact tensorToPlane_apply_pair hs hd h
private def planeRowSum : (CremonaPlane → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun φ a := ∑ b : Fin 6, planeToMatrix φ a b
  map_add' _ _ := by ext a; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext a; simp [Finset.mul_sum]
private lemma planeRowSum_surjective : Function.Surjective planeRowSum := by
  have hsingle : ∀ a : Fin 6, ∃ φ : CremonaPlane → ℂ, planeRowSum φ = Pi.single a (1 : ℂ) := by
    intro a; let b : Fin 6 := a + 1; let c : Fin 6 := a + 2
    let E (u v : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.single u v (1 : ℂ)
    let W : Matrix (Fin 6) (Fin 6) ℂ :=
      (1 / 2 : ℂ) • (E a b + E b a + E a c + E c a - E b c - E c b)
    have hWs : W.IsSymm := by
      simp only [W, E, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_add, Matrix.transpose_single]; congr 1; abel
    have hWd : ∀ x, W x x = 0 := fun x ↦ by fin_cases a <;> fin_cases x <;> simp [W, E, b, c]
    refine ⟨tensorToPlane W, funext fun x ↦ ?_⟩
    change ∑ y : Fin 6, planeToMatrix (tensorToPlane W) x y = (Pi.single a (1 : ℂ) : Fin 6 → ℂ) x
    rw [planeToMatrix_tensorToPlane hWs hWd]
    have hEsum : ∀ u v : Fin 6, (∑ y : Fin 6, E u v x y) = if x = u then 1 else 0 := fun u v ↦ by
      by_cases hxu : x = u
      · subst hxu; simp [E, Matrix.single_apply]
      · have hux : u ≠ x := Ne.symm hxu; simp [E, hxu, hux]
    simp only [W, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hEsum, Pi.single_apply]
    by_cases hxa : x = a <;> simp [hxa]; ring
  intro y; choose φ hφ using hsingle
  exact ⟨∑ a : Fin 6, y a • φ a, by rw [map_sum]; ext x; simp [hφ, Pi.single_apply]⟩

/-- The Cremona–Richmond tensor parameter space `cremonaTensorSpace` has complex dimension `9`. -/
theorem finrank_cremonaTensorSpace : Module.finrank ℂ cremonaTensorSpace = 9 := by
  let e : cremonaTensorSpace ≃ₗ[ℂ] LinearMap.ker planeRowSum :=
    { toFun := fun W ↦ ⟨tensorToPlane W.1, LinearMap.mem_ker.mpr <| funext fun a ↦ by
        change ∑ b : Fin 6, planeToMatrix (tensorToPlane W.1) a b = 0
        rw [planeToMatrix_tensorToPlane W.2.1 W.2.2.1]; exact W.2.2.2 a⟩
      invFun := fun φ ↦ ⟨planeToMatrix φ.1,
        ⟨planeToMatrix_isSymm φ.1, planeToMatrix_diag φ.1, fun a ↦ congrFun φ.2 a⟩⟩
      map_add' := fun W₁ W₂ ↦ Subtype.ext (map_add tensorToPlane W₁.1 W₂.1)
      map_smul' := fun c W ↦ Subtype.ext (map_smul tensorToPlane c W.1)
      left_inv := fun W ↦ Subtype.ext (planeToMatrix_tensorToPlane W.2.1 W.2.2.1)
      right_inv := fun φ ↦ Subtype.ext (tensorToPlane_planeToMatrix φ.1) }
  rw [e.finrank_eq]; have hrn := LinearMap.finrank_range_add_finrank_ker planeRowSum
  rw [LinearMap.range_eq_top.mpr planeRowSum_surjective, finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, card_cremonaPlane] at hrn; omega

/-- Every tensor matrix `W ∈ cremonaTensorSpace` induces an eigenvector of
`3 I + A_{KG(6,2)}` with eigenvalue `4`. -/
theorem kneser_mulVec_tensorToPlane {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hW : W ∈ cremonaTensorSpace) :
    (3 • (1 : Matrix CremonaPlane CremonaPlane ℂ) +
      (SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix ℂ) *ᵥ tensorToPlane W =
      (4 : ℂ) • tensorToPlane W := by
  obtain ⟨hs, hd, hr⟩ := hW; ext p
  obtain ⟨a, b, hab, hpab⟩ := Finset.card_eq_two.mp p.2
  have hp : p = mkPair a b hab := Subtype.ext hpab; subst hp
  let S : Finset (Fin 6) := Finset.univ \ {a, b}
  have hsym : ∀ x y, W x y = W y x := fun x y ↦ congrFun (congrFun hs y) x
  have hdisj_iff : ∀ q : CremonaPlane,
      Disjoint (mkPair a b hab).1 q.1 ↔ pairMin q ∈ S ∧ pairMax q ∈ S := fun q ↦ by
    rw [pair_eq_pairMin_pairMax q, mkPair_val, Finset.disjoint_right]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ _ hz ↦ hz.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2)⟩
  have hdouble : (2 : ℂ) * ((SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix ℂ *ᵥ tensorToPlane W)
      (mkPair a b hab) = ∑ x ∈ S, ∑ y ∈ S, W x y := by
    have hmul : ((SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix ℂ *ᵥ tensorToPlane W)
        (mkPair a b hab) = ∑ q : CremonaPlane,
          if pairMin q ∈ S ∧ pairMax q ∈ S then W (pairMin q) (pairMax q) else 0 := by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
        SimpleGraph.kneserGraph_adj_iff_disjoint (by omega : 1 ≤ 2), hdisj_iff]
      exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp [tensorToPlane_apply_minMax hs hd]
    rw [hmul]
    have h2 := sum_ordered_pairs_eq_two_mul_cremonaPlane
      (fun x y ↦ if x ∈ S ∧ y ∈ S then W x y else 0)
      (fun x y ↦ by by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, hsym x y])
    rw [nsmul_eq_mul] at h2; push_cast at h2; rw [← h2]
    have hfS : (Finset.univ.filter fun x : Fin 6 ↦ x ∈ S) = S := by ext x; simp
    conv_rhs => rw [← hfS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]; conv_rhs => rw [← hfS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; by_cases hy : x ∈ S <;> simp [hy, hd x]
      · by_cases hy : y ∈ S <;> simp [hxy, hy]
    · simp only [hx, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by by_cases hxy : x = y <;> simp [hxy]
  have hcalc : ∑ x ∈ S, ∑ y ∈ S, W x y = 2 * W a b := by
    have hinner : ∀ x : Fin 6, ∑ y ∈ S, W x y = -(W x a + W x b) := fun x ↦ by
      have hpart := Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset (Fin 6))) (f := W x)
      rw [Finset.sum_pair hab, hr x] at hpart; linear_combination hpart
    have hSa : ∑ x ∈ S, W x a = -W a b := by
      rw [Finset.sum_congr rfl fun x _ ↦ hsym x a, hinner a, hd a, zero_add]
    have hSb : ∑ x ∈ S, W x b = -W a b := by
      rw [Finset.sum_congr rfl fun x _ ↦ hsym x b, hinner b, hd b, add_zero, hsym b a]
    simp only [hinner, Finset.sum_neg_distrib, Finset.sum_add_distrib, hSa, hSb]; ring
  have hsum_adj : ((SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix ℂ *ᵥ tensorToPlane W)
      (mkPair a b hab) = W a b := by rw [hcalc] at hdouble; linear_combination (1 / 2 : ℂ) * hdouble
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    nsmul_eq_mul, hsum_adj, Pi.smul_apply, smul_eq_mul, tensorToPlane_apply_pair hs hd hab]
  push_cast; ring

/-- Tensor multiplet eigenstate for a `6 × 6` matrix `W` (`+2t` for `true`, `-2t` for `false`). -/
noncomputable def cremonaTensorMode (s : Bool) :
    Matrix (Fin 6) (Fin 6) ℂ →ₗ[ℂ] (CremonaPlane ⊕ CremonaLine → ℂ) where
  toFun W := Sum.elim (tensorToPlane W)
    (fun l ↦ (if s then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) * ∑ p ∈ l.1, tensorToPlane W p)
  map_add' _ _ := by ext u; cases u <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    ext u; cases u with
    | inl _ => simp
    | inr _ => simp only [Sum.elim_inr, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← Finset.mul_sum]; ring

@[simp] lemma cremonaTensorMode_apply_inl (s : Bool) (W : Matrix (Fin 6) (Fin 6) ℂ)
    (p : CremonaPlane) : cremonaTensorMode s W (Sum.inl p) = tensorToPlane W p := by rfl
@[simp] lemma cremonaTensorMode_apply_inr (s : Bool) (W : Matrix (Fin 6) (Fin 6) ℂ)
    (l : CremonaLine) : cremonaTensorMode s W (Sum.inr l) =
      (if s then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) * ∑ p ∈ l.1, tensorToPlane W p := by rfl

/-- For `t ≠ 0`, `cremonaTensorMode s W` coincides with `bipartitePointLift` at `E = ±2t`. -/
lemma cremonaTensorMode_eq_bipartitePointLift {t : ℝ} (ht : t ≠ 0) (s : Bool)
    (W : Matrix (Fin 6) (Fin 6) ℂ) :
    cremonaTensorMode s W =
      bipartitePointLift CremonaPlane CremonaLine (t : ℂ)
        (if s then 2 * (t : ℂ) else -2 * (t : ℂ)) (tensorToPlane W) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  ext u; cases u with
  | inl _ => simp
  | inr l =>
    rw [cremonaTensorMode_apply_inr, bipartitePointLift_apply_inr,
      show (∑ p : CremonaPlane, if p ∈ l then tensorToPlane W p else 0) =
        ∑ p ∈ l.1, tensorToPlane W p by rw [← Finset.sum_filter]; congr 1; ext p; simp]
    cases s <;> (simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; field_simp [htC])

/-- For every `W ∈ cremonaTensorSpace`, `cremonaTensorMode s W` is an exact `±2t` eigenstate. -/
theorem cremonaTensorMode_mem_eigenspace (t : ℝ) (s : Bool) {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hW : W ∈ cremonaTensorSpace) :
    cremonaTensorMode s W ∈ Module.End.eigenspace
      (tightBindingOp CremonaPlane CremonaLine (t : ℂ))
      (if s then 2 * (t : ℂ) else -2 * (t : ℂ)) := by
  by_cases ht : t = 0
  · subst ht; rw [Module.End.mem_eigenspace_iff]; ext u; cases u <;> simp
  · rw [cremonaTensorMode_eq_bipartitePointLift ht s W]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    exact bipartitePointLift_mem_eigenspace CremonaPlane CremonaLine (c := (4 : ℂ))
      (by cases s <;> simp [htC]) (by cases s <;> simp <;> ring)
      (by rw [incidenceMatrix_mul_transpose_cremona]; exact kneser_mulVec_tensorToPlane hW)

private lemma finrank_map_of_inj {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (S : Submodule ℂ V)
    (hf : Function.Injective (f.domRestrict S)) :
    Module.finrank ℂ (S.map f) = Module.finrank ℂ S := by
  rw [show S.map f = LinearMap.range (f.domRestrict S) from by ext x; simp [Submodule.mem_map]]
  exact LinearMap.finrank_range_of_inj hf
private lemma finrank_map_cremonaTensorMode (s : Bool) :
    Module.finrank ℂ (cremonaTensorSpace.map (cremonaTensorMode s)) = 9 := by
  rw [finrank_map_of_inj _ _ fun W₁ W₂ h ↦ Subtype.ext <| by
    have htp : tensorToPlane W₁.1 = tensorToPlane W₂.1 := by ext p; exact congrFun h (Sum.inl p)
    rw [← planeToMatrix_tensorToPlane W₁.2.1 W₁.2.2.1,
      ← planeToMatrix_tensorToPlane W₂.2.1 W₂.2.2.1, htp], finrank_cremonaTensorSpace]

/-! #### Geometric flat band (`E = 0`, multiplicity 10 = 5 plane + 5 line) and Erratum -/

/-- The 5-dimensional subspace of traceless vectors in `ℂ^6` (`∑ a, v a = 0`). -/
def tracelessSixSpace : Submodule ℂ (Fin 6 → ℂ) where
  carrier := {v | ∑ a : Fin 6, v a = 0}
  add_mem' := fun {u v} hu hv ↦ by
    change ∑ a : Fin 6, (u a + v a) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {v} hv ↦ by
    change ∑ a : Fin 6, c * v a = 0; rw [← Finset.mul_sum, hv, mul_zero]

@[simp] lemma mem_tracelessSixSpace_iff (v : Fin 6 → ℂ) :
    v ∈ tracelessSixSpace ↔ ∑ a : Fin 6, v a = 0 := by rfl

/-- `tracelessSixSpace` has complex dimension `5`. -/
theorem finrank_tracelessSixSpace : Module.finrank ℂ tracelessSixSpace = 5 := by
  let f : (Fin 6 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ∑ a : Fin 6, v a
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [← Finset.mul_sum] }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨Pi.single 0 c, by simp [f]⟩), finrank_top,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    show LinearMap.ker f = tracelessSixSpace from by ext v; rfl] at hrn; omega

/-- Plane-localized flat-band mode associated to `v : Fin 6 → ℂ`: amplitude `v_a + v_b` on
each duad `{a, b}` and `0` on all synthemes. -/
def cremonaPlaneFlatMode : (Fin 6 → ℂ) →ₗ[ℂ] (CremonaPlane ⊕ CremonaLine → ℂ) where
  toFun v := Sum.elim (fun p ↦ ∑ a ∈ p.1, v a) (fun _ ↦ 0)
  map_add' _ _ := by ext x; cases x <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext x; cases x <;> simp [← Finset.mul_sum]

@[simp] lemma cremonaPlaneFlatMode_apply_inl (v : Fin 6 → ℂ) (p : CremonaPlane) :
    cremonaPlaneFlatMode v (Sum.inl p) = ∑ a ∈ p.1, v a := by rfl
@[simp] lemma cremonaPlaneFlatMode_apply_inr (v : Fin 6 → ℂ) (l : CremonaLine) :
    cremonaPlaneFlatMode v (Sum.inr l) = 0 := by rfl

/-- `cremonaPlaneFlatMode` is injective on `Fin 6 → ℂ`. -/
theorem cremonaPlaneFlatMode_injective : Function.Injective cremonaPlaneFlatMode := by
  intro u v huv; ext a
  have hpair : ∀ x y : Fin 6, x ≠ y → u x + u y = v x + v y := fun x y hxy ↦ by
    simpa [mkPair_val, Finset.sum_pair hxy] using congrFun huv (Sum.inl (mkPair x y hxy))
  let b : Fin 6 := a + 1; let c : Fin 6 := a + 2
  have ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by fin_cases a <;> decide
  linear_combination (1 / 2 : ℂ) * (hpair a b hab + hpair a c hac - hpair b c hbc)

/-- For every traceless `v ∈ tracelessSixSpace`, `cremonaPlaneFlatMode v` is a strictly
plane-localized zero-energy eigenstate. -/
theorem cremonaPlaneFlatMode_mem_ker_inf_pointSubspace (t : ℝ) {v : Fin 6 → ℂ}
    (hv : v ∈ tracelessSixSpace) :
    cremonaPlaneFlatMode v ∈
      LinearMap.ker (tightBindingOp CremonaPlane CremonaLine (t : ℂ)) ⊓
      pointSubspace CremonaPlane CremonaLine ℂ := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_pointSubspace_iff]
  refine ⟨funext fun u ↦ ?_, fun _ ↦ rfl⟩
  cases u with
  | inl _ => simp
  | inr l =>
    rw [tightBindingOp_apply_inr]
    have hsum : (∑ p : CremonaPlane, if p ∈ l then cremonaPlaneFlatMode v (Sum.inl p) else 0) =
        ∑ p ∈ l.1, ∑ a ∈ p.1, v a := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
    rw [hsum, ← Finset.sum_biUnion (fun p hp q hq hpq ↦ l.2.2 p hp q hq hpq),
      cremonaLine_biUnion_eq_univ, (mem_tracelessSixSpace_iff v).mp hv, mul_zero]; rfl

/-- Line-localized flat-band mode obtained by transporting `cremonaPlaneFlatMode` through
`cremonaDuality`. -/
noncomputable def cremonaLineFlatMode :
    (Fin 6 → ℂ) →ₗ[ℂ] (CremonaPlane ⊕ CremonaLine → ℂ) :=
  (leviPermOp cremonaDuality).comp cremonaPlaneFlatMode

/-- `cremonaLineFlatMode` is injective on `Fin 6 → ℂ`. -/
theorem cremonaLineFlatMode_injective : Function.Injective cremonaLineFlatMode := fun u v huv ↦
  cremonaPlaneFlatMode_injective <| by
    ext x; simpa [cremonaLineFlatMode] using congrFun huv (cremonaDuality x)

/-- For every traceless `v ∈ tracelessSixSpace`, `cremonaLineFlatMode v` is a strictly
line-localized zero-energy eigenstate. -/
theorem cremonaLineFlatMode_mem_ker_inf_lineSubspace (t : ℝ) {v : Fin 6 → ℂ}
    (hv : v ∈ tracelessSixSpace) :
    cremonaLineFlatMode v ∈
      LinearMap.ker (tightBindingOp CremonaPlane CremonaLine (t : ℂ)) ⊓
      lineSubspace CremonaPlane CremonaLine ℂ := by
  have hp := cremonaPlaneFlatMode_mem_ker_inf_pointSubspace t hv
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_lineSubspace_iff]
  refine ⟨?_, fun p ↦ ?_⟩
  · change tightBindingOp CremonaPlane CremonaLine (t : ℂ)
      (leviPermOp cremonaDuality (cremonaPlaneFlatMode v)) = 0
    rw [tightBindingOp_comm_leviPermOp, LinearMap.mem_ker.mp hp.1, map_zero]
  · rw [cremonaLineFlatMode, LinearMap.comp_apply, leviPermOp_apply]
    exact cremonaPlaneFlatMode_apply_inr v (polarityEquiv p)

/-- Exact squared Euclidean norm identity: for any traceless `v : Fin 6 → ℂ`,
`‖cremonaPlaneFlatMode v‖² = 4 * ‖v‖²`. -/
theorem cremonaPlaneFlatMode_sqNorm {v : Fin 6 → ℂ} (hv : ∑ a : Fin 6, v a = 0) :
    sqNorm (cremonaPlaneFlatMode v) = 4 * sqNorm v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← innerProd_self_eq_sqNorm,
    ← innerProd_self_eq_sqNorm]
  have hplane : innerProd (cremonaPlaneFlatMode v) (cremonaPlaneFlatMode v) =
      ∑ p : CremonaPlane,
        star (v (pairMin p) + v (pairMax p)) * (v (pairMin p) + v (pairMax p)) := by
    simp only [innerProd_def, Fintype.sum_sum_type, cremonaPlaneFlatMode_apply_inl,
      cremonaPlaneFlatMode_apply_inr, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [pair_eq_pairMin_pairMax p, Finset.sum_pair (ne_of_lt (pairMin_lt_pairMax p))]
  rw [hplane]
  have hdouble := sum_ordered_pairs_eq_two_mul_cremonaPlane
    (fun a b ↦ star (v a + v b) * (v a + v b)) (fun a b ↦ by rw [add_comm (v a) (v b)])
  rw [nsmul_eq_mul] at hdouble; push_cast at hdouble
  have hall : (∑ a : Fin 6, ∑ b : Fin 6, if a = b then (0 : ℂ) else
        star (v a + v b) * (v a + v b)) +
      (∑ a : Fin 6, star (v a + v a) * (v a + v a)) =
      ∑ a : Fin 6, ∑ b : Fin 6, star (v a + v b) * (v a + v b) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ star (v a + v b) * (v a + v b))
        (Finset.mem_univ a), ← Finset.add_sum_erase Finset.univ
        (fun b ↦ if a = b then (0 : ℂ) else star (v a + v b) * (v a + v b)) (Finset.mem_univ a)]
    simp only [↓reduceIte, zero_add]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1.symm]
  have hstar_sum : ∑ a : Fin 6, star (v a) = 0 := by rw [← star_sum, hv, star_zero]
  have hfull : (∑ a : Fin 6, ∑ b : Fin 6, star (v a + v b) * (v a + v b)) =
      12 * innerProd v v := by
    have hexp : ∀ a b : Fin 6, star (v a + v b) * (v a + v b) =
        star (v a) * v a + star (v b) * v b + star (v a) * v b + star (v b) * v a :=
      fun a b ↦ by rw [star_add]; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hv, hstar_sum, mul_zero, zero_mul,
      add_zero, innerProd_def]; ring
  have hdiag : (∑ a : Fin 6, star (v a + v a) * (v a + v a)) = 4 * innerProd v v := by
    simp only [show ∀ a : Fin 6, star (v a + v a) * (v a + v a) = 4 * (star (v a) * v a) from
      fun a ↦ by rw [star_add]; ring, ← Finset.mul_sum, innerProd_def]
  rw [hfull, hdiag] at hall; linear_combination (1 / 2 : ℂ) * (hall - hdouble)

/-- **Erratum to §7 (flat-band normalization)**: multiplying `cremonaPlaneFlatMode v` by
`1 / √20` produces squared norm `(1 / 5) * sqNorm v`. -/
theorem cremona_flatBand_normalization_erratum {v : Fin 6 → ℂ} (hv : ∑ a : Fin 6, v a = 0) :
    sqNorm ((1 / (Real.sqrt 20 : ℂ)) • cremonaPlaneFlatMode v) = (1 / 5) * sqNorm v := by
  rw [sqNorm_smul, cremonaPlaneFlatMode_sqNorm hv, one_div, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 20), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20)]; ring

/-- Explicit counterexample to unit normalization of the `1 / √20` flat-band formula on the
standard traceless vector `v = e_0 - e_1`: the squared norm is `2 / 5 ≠ 1`. -/
theorem cremona_flatBand_normalization_counterexample :
    let v : Fin 6 → ℂ := Pi.single 0 1 - Pi.single 1 1
    (∑ a : Fin 6, v a = 0) ∧
    sqNorm ((1 / (Real.sqrt 20 : ℂ)) • cremonaPlaneFlatMode v) = 2 / 5 ∧
    sqNorm ((1 / (Real.sqrt 20 : ℂ)) • cremonaPlaneFlatMode v) ≠ 1 := by
  intro v
  have hv : ∑ a : Fin 6, v a = 0 := by simp [v, Finset.sum_sub_distrib]
  have hnv : sqNorm v = 2 := by rw [sqNorm_def, Fin.sum_univ_six]; simp [v]; norm_num
  have hsq : sqNorm ((1 / (Real.sqrt 20 : ℂ)) • cremonaPlaneFlatMode v) = 2 / 5 := by
    rw [cremona_flatBand_normalization_erratum hv, hnv]; norm_num
  exact ⟨hv, hsq, by rw [hsq]; norm_num⟩

/-! #### Complete 30-dimensional spectral theorem -/

/-- **Complete Spectral Decomposition of the Cremona–Richmond $15_3$ Tight-Binding
Hamiltonian**: for any nonzero `t : ℝ`, the 30-dimensional Hilbert space decomposes into
`±3t` (mult 1 each), `±2t` (mult 9 each), and `0` (mult 10 = 5 plane + 5 line), with no
other eigenvalues. -/
theorem cremona_spectrum_complete {t : ℝ} (ht : t ≠ 0) :
    let H := tightBindingOp CremonaPlane CremonaLine (t : ℂ)
    Module.finrank ℂ (Module.End.eigenspace H (3 * (t : ℂ))) = 1 ∧
    Module.finrank ℂ (Module.End.eigenspace H (-3 * (t : ℂ))) = 1 ∧
    Module.finrank ℂ (Module.End.eigenspace H (2 * (t : ℂ))) = 9 ∧
    Module.finrank ℂ (Module.End.eigenspace H (-2 * (t : ℂ))) = 9 ∧
    Module.finrank ℂ (Module.End.eigenspace H 0) = 10 ∧
    Module.finrank ℂ ↥(LinearMap.ker H ⊓ pointSubspace CremonaPlane CremonaLine ℂ) = 5 ∧
    Module.finrank ℂ ↥(LinearMap.ker H ⊓ lineSubspace CremonaPlane CremonaLine ℂ) = 5 ∧
    (∀ lam : ℂ, Module.End.HasEigenvalue H lam ↔
      lam ∈ ({-3 * (t : ℂ), -2 * (t : ℂ), 0, 2 * (t : ℂ), 3 * (t : ℂ)} : Set ℂ)) := by
  intro H; have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  let c : Fin 5 → ℂ := ![(-3 : ℂ), -2, 0, 2, 3]
  let μ : Fin 5 → ℂ := fun i ↦ c i * (t : ℂ)
  have hμ : Function.Injective μ := fun i j hij ↦ by
    have hc : c i = c j := mul_right_cancel₀ htC hij
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [c] at hc)
  let W : Fin 5 → Submodule ℂ (CremonaPlane ⊕ CremonaLine → ℂ) :=
    ![ℂ ∙ cremonaSinglet false, cremonaTensorSpace.map (cremonaTensorMode false), LinearMap.ker H,
      cremonaTensorSpace.map (cremonaTensorMode true), ℂ ∙ cremonaSinglet true]
  have hW : ∀ i : Fin 5, W i ≤ Module.End.eigenspace H (μ i) := fun i ↦ by
    fin_cases i
    · simpa [W, μ, c] using (Submodule.span_singleton_le_iff_mem _ _).mpr
        (cremonaSinglet_mem_eigenspace t false)
    · exact Submodule.map_le_iff_le_comap.mpr fun _ hM ↦ by
        simpa [μ, c] using cremonaTensorMode_mem_eigenspace t false hM
    · simp [W, μ, c]
    · exact Submodule.map_le_iff_le_comap.mpr fun _ hM ↦ by
        simpa [μ, c] using cremonaTensorMode_mem_eigenspace t true hM
    · simpa [W, μ, c] using (Submodule.span_singleton_le_iff_mem _ _).mpr
        (cremonaSinglet_mem_eigenspace t true)
  have hdim0 : Module.finrank ℂ (W 0) = 1 := finrank_span_singleton (cremonaSinglet_ne_zero false)
  have hdim4 : Module.finrank ℂ (W 4) = 1 := finrank_span_singleton (cremonaSinglet_ne_zero true)
  have hdim1 : Module.finrank ℂ (W 1) = 9 := finrank_map_cremonaTensorMode false
  have hdim3 : Module.finrank ℂ (W 3) = 9 := finrank_map_cremonaTensorMode true
  have hflat : ∀ (f : (Fin 6 → ℂ) →ₗ[ℂ] (CremonaPlane ⊕ CremonaLine → ℂ))
      (S : Submodule ℂ (CremonaPlane ⊕ CremonaLine → ℂ)),
      Function.Injective f → (∀ v ∈ tracelessSixSpace, f v ∈ S) → 5 ≤ Module.finrank ℂ S :=
    fun f S hf hmem ↦ by
      have h1 := Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr hmem)
      rwa [finrank_map_of_inj f tracelessSixSpace (fun _ _ h ↦ Subtype.ext (hf h)),
        finrank_tracelessSixSpace] at h1
  have hdim_plane_ge := hflat cremonaPlaneFlatMode
    (LinearMap.ker H ⊓ pointSubspace CremonaPlane CremonaLine ℂ) cremonaPlaneFlatMode_injective
    fun _ hv ↦ cremonaPlaneFlatMode_mem_ker_inf_pointSubspace t hv
  have hdim_line_ge := hflat cremonaLineFlatMode
    (LinearMap.ker H ⊓ lineSubspace CremonaPlane CremonaLine ℂ) cremonaLineFlatMode_injective
    fun _ hv ↦ cremonaLineFlatMode_mem_ker_inf_lineSubspace t hv
  have hsplit : Module.finrank ℂ (W 2) =
      Module.finrank ℂ ↥(LinearMap.ker H ⊓ pointSubspace CremonaPlane CremonaLine ℂ) +
      Module.finrank ℂ ↥(LinearMap.ker H ⊓ lineSubspace CremonaPlane CremonaLine ℂ) :=
    finrank_ker_tightBindingOp CremonaPlane CremonaLine (t : ℂ)
  have hcard : Fintype.card (CremonaPlane ⊕ CremonaLine) ≤ ∑ i : Fin 5, Module.finrank ℂ (W i) := by
    rw [card_cremonaVertices, Fin.sum_univ_five, hdim0, hdim1, hdim3, hdim4]; omega
  obtain ⟨heq, _, hspec⟩ := spectrum_complete_of_finrank_sum hμ hW hcard
  have hsum_le : ∑ i : Fin 5, Module.finrank ℂ (W i) ≤ 30 := by
    have hle := Submodule.finrank_le (⨆ i : Fin 5, (Module.End.eigenspace H ∘ μ) i)
    rw [Module.finrank_fintype_fun_eq_card, card_cremonaVertices,
      TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
        ((Module.End.eigenspaces_iSupIndep H).comp hμ)] at hle
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [Function.comp_apply, heq i]).trans_le hle
  have hdim2 : Module.finrank ℂ (W 2) = 10 := by
    rw [Fin.sum_univ_five, hdim0, hdim1, hdim3, hdim4] at hsum_le; omega
  have hdim_eq : ∀ i : Fin 5, Module.finrank ℂ (Module.End.eigenspace H (μ i)) =
      Module.finrank ℂ (W i) := fun i ↦ by rw [← heq i]
  have hμ0 : μ 0 = -3 * (t : ℂ) := (by simp [μ, c]); have hμ1 : μ 1 = -2 * (t : ℂ) := by simp [μ, c]
  have hμ2 : μ 2 = 0 := (by simp [μ, c]); have hμ3 : μ 3 = 2 * (t : ℂ) := by simp [μ, c]
  have hμ4 : μ 4 = 3 * (t : ℂ) := by simp [μ, c]
  refine ⟨by have h := hdim_eq 4; rwa [hμ4, hdim4] at h,
    by have h := hdim_eq 0; rwa [hμ0, hdim0] at h, by have h := hdim_eq 3; rwa [hμ3, hdim3] at h,
    by have h := hdim_eq 1; rwa [hμ1, hdim1] at h, by have h := hdim_eq 2; rwa [hμ2, hdim2] at h,
    by omega, by omega, fun lam ↦ ?_⟩
  rw [hspec lam]
  refine ⟨fun ⟨i, hi, _⟩ ↦ by subst hi; fin_cases i <;> simp [μ, c], fun hlam ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hlam
  have hne : ∀ {S : Submodule ℂ (CremonaPlane ⊕ CremonaLine → ℂ)},
      0 < Module.finrank ℂ S → S ≠ ⊥ := fun hpos hbot ↦ by rw [hbot, finrank_bot] at hpos; omega
  rcases hlam with rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨0, hμ0.symm, hne (by omega)⟩ | exact ⟨1, hμ1.symm, hne (by omega)⟩ |
      exact ⟨2, hμ2.symm, hne (by omega)⟩ | exact ⟨3, hμ3.symm, hne (by omega)⟩ |
      exact ⟨4, hμ4.symm, hne (by omega)⟩
end SpectralDecomposition

/-! ### Section 5: Part III §10 — Completion to the 27 Lines of the Cubic Surface -/

section CubicSurface27Lines
open AlgebraicGeometry
/-- The residual `(-1)`-class `H - E_a - E_b` on the cubic surface (`r = 6`) indexed
canonically by an unordered pair `p = {a, b} : CremonaPlane`. -/
def cremonaResidualLine (p : CremonaPlane) : ℤ × (Fin 6 → ℤ) :=
  (1, fun k ↦ if k ∈ p.1 then -1 else 0)
lemma cremonaResidualLine_def (p : CremonaPlane) :
    cremonaResidualLine p = (1, fun k ↦ if k ∈ p.1 then -1 else 0) := by rfl
@[simp] lemma cremonaResidualLine_fst (p : CremonaPlane) : (cremonaResidualLine p).1 = 1 := by rfl
@[simp] lemma cremonaResidualLine_snd_apply (p : CremonaPlane) (k : Fin 6) :
    (cremonaResidualLine p).2 k = if k ∈ p.1 then -1 else 0 := by rfl
/-- `cremonaResidualLine` agrees with `AlgebraicGeometry.standardResidualLine i j` on `{i, j}`. -/
theorem cremonaResidualLine_pair {i j : Fin 6} (hij : i ≠ j) :
    cremonaResidualLine ⟨{i, j}, Finset.card_pair hij⟩ = standardResidualLine i j := by
  ext <;> simp [standardResidualLine_fst, standardResidualLine_snd_apply]
/-- Every `cremonaResidualLine p` is a `(-1)`-curve on the cubic surface (`r = 6`). -/
theorem isDelPezzoMinusOne_cremonaResidualLine (p : CremonaPlane) :
    IsDelPezzoMinusOne 6 (cremonaResidualLine p) := by
  obtain ⟨i, j, hij, hp⟩ := Finset.card_eq_two.mp p.2
  rw [show p = ⟨{i, j}, Finset.card_pair hij⟩ from Subtype.ext hp, cremonaResidualLine_pair hij]
  exact isDelPezzoMinusOne_standardResidualLine hij

/-- Exact intersection number of two residual lines in `Pic(S)`: `c_p · c_q = 1 - |p ∩ q|`. -/
theorem delPezzoForm_cremonaResidualLine (p q : CremonaPlane) :
    delPezzoForm 6 (cremonaResidualLine p) (cremonaResidualLine q) =
      1 - ((p.1 ∩ q.1).card : ℤ) := by
  rw [delPezzoForm_apply]; simp only [cremonaResidualLine_fst, cremonaResidualLine_snd_apply,
    one_mul]; congr 1
  have hfilt : p.1 ∩ q.1 = Finset.univ.filter fun k : Fin 6 ↦ k ∈ p.1 ∧ k ∈ q.1 := by ext k; simp
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    by_cases hp : k ∈ p.1 <;> by_cases hq : k ∈ q.1 <;> simp [hp, hq]

/-- Two residual lines `cremonaResidualLine p` and `cremonaResidualLine q` intersect
(`c_p · c_q = 1`) if and only if `p` and `q` are adjacent in the Kneser graph `KG(6,2)`. -/
theorem delPezzoForm_cremonaResidualLine_eq_one_iff (p q : CremonaPlane) :
    delPezzoForm 6 (cremonaResidualLine p) (cremonaResidualLine q) = 1 ↔
      (SimpleGraph.kneserGraph (Fin 6) 2).Adj p q := by
  rw [delPezzoForm_cremonaResidualLine,
    SimpleGraph.kneserGraph_adj_iff_disjoint (by omega : 1 ≤ 2),
    Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega

/-- Every syntheme `l : CremonaLine` corresponds to a tritangent plane of the cubic surface:
its three residual lines are mutually intersecting (`c_p · c_q = 1`) and sum to `-K_6`. -/
theorem cremonaLine_tritangent_plane (l : CremonaLine) :
    (∀ p ∈ l, ∀ q ∈ l, p ≠ q →
      delPezzoForm 6 (cremonaResidualLine p) (cremonaResidualLine q) = 1) ∧
    (∑ p ∈ l.1, cremonaResidualLine p = delPezzoAnticanonical 6) := by
  refine ⟨fun p hp q hq hpq ↦ by
    rw [delPezzoForm_cremonaResidualLine_eq_one_iff,
      SimpleGraph.kneserGraph_adj_iff_disjoint (by omega : 1 ≤ 2)]
    exact l.2.2 p hp q hq hpq, Prod.ext
    (by rw [Prod.fst_sum, delPezzoAnticanonical_fst]; simp [l.2.1]) (funext fun k ↦ ?_)⟩
  rw [Prod.snd_sum, Finset.sum_apply, delPezzoAnticanonical_snd_apply]
  obtain ⟨p₀, hp₀l, hkp₀⟩ := Finset.mem_biUnion.mp (show k ∈ l.1.biUnion Subtype.val by
    rw [cremonaLine_biUnion_eq_univ]; exact Finset.mem_univ k)
  rw [← Finset.add_sum_erase l.1 _ hp₀l]
  have hother : ∑ p ∈ l.1.erase p₀, (cremonaResidualLine p).2 k = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have hnot : k ∉ p.1 := Finset.disjoint_left.mp
        (l.2.2 p₀ hp₀l p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1.symm) hkp₀
      simp [hnot]
  rw [hother, add_zero]; simp [hkp₀]

/-- Explicit bijection between the union of the Schläfli double six (`Fin 6 ⊕ Fin 6`, 12 lines)
and the Cremona–Richmond residual lines (`CremonaPlane`, 15 lines) and `delPezzoMinusOneSet 6`
(all 27 lines of the cubic surface). -/
noncomputable def cubicSurface27LinesEquiv :
    (Fin 6 ⊕ Fin 6 ⊕ CremonaPlane) ≃ delPezzoMinusOneSet 6 := by
  let f : (Fin 6 ⊕ Fin 6 ⊕ CremonaPlane) → delPezzoMinusOneSet 6 :=
    Sum.elim (fun i ↦ ⟨standardSixTupleA i, mem_delPezzoMinusOneSet_iff.mpr
        (isDelPezzoSkewSixTuple_standardSixTupleA.1 i)⟩)
      (Sum.elim (fun j ↦ ⟨standardSixTupleB j, mem_delPezzoMinusOneSet_iff.mpr
          (isDelPezzoSkewSixTuple_standardSixTupleB.1 j)⟩)
        (fun p ↦ ⟨cremonaResidualLine p, mem_delPezzoMinusOneSet_iff.mpr
          (isDelPezzoMinusOne_cremonaResidualLine p)⟩))
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hval := congrArg Subtype.val hxy; have hfst := congrArg Prod.fst hval
    rcases x with i₁ | (j₁ | p₁) <;> rcases y with i₂ | (j₂ | p₂) <;>
      simp [f, standardSixTupleA_fst, standardSixTupleB_fst] at hfst
    · exact congrArg Sum.inl
        (injective_of_isDelPezzoSkewSixTuple isDelPezzoSkewSixTuple_standardSixTupleA hval)
    · exact congrArg (Sum.inr ∘ Sum.inl)
        (injective_of_isDelPezzoSkewSixTuple isDelPezzoSkewSixTuple_standardSixTupleB hval)
    · refine congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Finset.ext fun k ↦ ?_))
      have hk := congrFun (congrArg Prod.snd hval) k
      simp only [f, Sum.elim_inr, cremonaResidualLine_snd_apply] at hk
      by_cases h1 : k ∈ p₁.1 <;> by_cases h2 : k ∈ p₂.1 <;> simp [h1, h2] at hk ⊢
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_cremonaPlane,
      card_delPezzoMinusOneSet_six]⟩)

/-- The 12 lines of the Schläfli double six together with the 15 Cremona–Richmond residual
lines yield all `27` lines of the cubic surface. -/
theorem card_cubicSurface_27_lines :
    Fintype.card (Fin 6 ⊕ Fin 6 ⊕ CremonaPlane) = 27 ∧
    Fintype.card (delPezzoMinusOneSet 6) = 27 :=
  ⟨by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_cremonaPlane],
    card_delPezzoMinusOneSet_six⟩

end CubicSurface27Lines

end

end Papers.arxiv_2606_08753

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2602_19057.TorusCode

import Mathlib.Tactic.FinCases

/-!
# Odd-Multiplicity Difference Lattices and Principal Ancilla-Coset Lattices

Formalizes the infinite checkerboard lattice, ordered-pair and full-pair difference multiplicities
and lattices, principal ancilla-coset lattices, and benchmark word classifications under standard
Lean axioms, following Rowshan (`arXiv:2602.19057v1`, Sections III and X.A–B):

1. **Infinite checkerboard lattice (`ℤ × ℤ`)**: `InfDataSite`, `InfAncillaSite`, `InfLayout`,
   `infRowAlternatingLayout`, `infTranslatedSupport`, `infStepOverlap`, `IsInfStepSumCommuting`,
   `IsInfSetSupportCommuting`, and `isInfStepSumCommuting_iff_setSupport`.
2. **Difference multiplicities and lattices**: `diffMultiplicity`, `oddDiffSet`, `oddDiffLattice`,
   `fullDiffMultiplicity`, `fullOddDiffSet`, `fullOddDiffLattice`,
   `fullOddDiffLattice_le_oddDiffLattice`, and `fullOddDiffLattice_eq_oddDiffLattice`.
3. **Principal lattices, Figure 4, Table I, and Figure 9**: `evenSquareLattice` (index `4`, `2`
   ancilla cosets), `shearedFourTwoLattice` (index `8`, `4` ancilla cosets), Figure 4 odd-overlap
   witness `example_NE2N_odd_overlap_2_0`, and all five benchmark words.

## Main declarations

* `Papers.arxiv_2602_19057.InfDataSite`, `Papers.arxiv_2602_19057.InfAncillaSite`,
  `Papers.arxiv_2602_19057.InfLayout`, `Papers.arxiv_2602_19057.infRowAlternatingLayout`,
  `Papers.arxiv_2602_19057.infTranslatedSupport`, `Papers.arxiv_2602_19057.infStepOverlap`,
  `Papers.arxiv_2602_19057.IsInfStepSumCommuting`,
  `Papers.arxiv_2602_19057.IsInfSetSupportCommuting`.
* `Papers.arxiv_2602_19057.diffMultiplicity`, `Papers.arxiv_2602_19057.oddDiffSet`,
  `Papers.arxiv_2602_19057.oddDiffLattice`, `Papers.arxiv_2602_19057.fullDiffMultiplicity`,
  `Papers.arxiv_2602_19057.fullOddDiffSet`, `Papers.arxiv_2602_19057.fullOddDiffLattice`.
* `Papers.arxiv_2602_19057.intToTorusAddMonoidHom`,
  `Papers.arxiv_2602_19057.evenSquareLattice`, `Papers.arxiv_2602_19057.shearedFourTwoLattice`,
  `Papers.arxiv_2602_19057.example_NE2N_odd_overlap_2_0`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the difference-multiplicity invariants, principal lattices, and benchmark classifications.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset

/-! ### Infinite checkerboard lattice and static overlap -/

/-- Data-qubit sublattice predicate on `ℤ × ℤ`: `x + y` is even. -/
@[expose] def isInfDataSite (p : ℤ × ℤ) : Prop := Even (p.1 + p.2)

/-- Ancilla sublattice predicate on `ℤ × ℤ`: `x + y` is odd. -/
@[expose] def isInfAncillaSite (p : ℤ × ℤ) : Prop := Odd (p.1 + p.2)

theorem isInfDataSite_def (p : ℤ × ℤ) : isInfDataSite p ↔ Even (p.1 + p.2) := Iff.rfl
theorem isInfAncillaSite_def (p : ℤ × ℤ) : isInfAncillaSite p ↔ Odd (p.1 + p.2) := Iff.rfl

instance instDecidablePredIsInfDataSite : DecidablePred isInfDataSite :=
  fun p ↦ decidable_of_iff ((p.1 + p.2) % 2 = 0) Int.even_iff.symm

instance instDecidablePredIsInfAncillaSite : DecidablePred isInfAncillaSite :=
  fun p ↦ decidable_of_iff ((p.1 + p.2) % 2 = 1) Int.odd_iff.symm

/-- Data-qubit sites on the infinite checkerboard lattice `ℤ × ℤ`. -/
abbrev InfDataSite := {p : ℤ × ℤ // isInfDataSite p}

/-- Ancilla sites on the infinite checkerboard lattice `ℤ × ℤ`. -/
abbrev InfAncillaSite := {p : ℤ × ℤ // isInfAncillaSite p}

/-- Pauli check layout on the infinite ancilla sublattice. -/
abbrev InfLayout := InfAncillaSite → PauliType

/-- Row-alternating layout on `ℤ × ℤ`: even-`y` ancillas measure `X`, odd-`y` measure `Z`. -/
@[expose] def infRowAlternatingLayout : InfLayout :=
  fun a ↦ if Even a.1.2 then PauliType.X else PauliType.Z

theorem infRowAlternatingLayout_def :
    infRowAlternatingLayout = fun a ↦ if Even a.1.2 then PauliType.X else PauliType.Z := rfl

@[simp, grind =]
theorem infRowAlternatingLayout_apply (a : InfAncillaSite) :
    infRowAlternatingLayout a = if Even a.1.2 then PauliType.X else PauliType.Z := rfl

/-- Translates an infinite-lattice ancilla `a` by an odd-sum integer offset `q`. -/
@[expose] def translateInfAncillaByOffset (a : InfAncillaSite) (q : ℤ × ℤ)
    (hq : Odd (q.1 + q.2)) : InfDataSite :=
  ⟨a.1 + q, by
    rw [isInfDataSite_def]
    have hsum : (a.1 + q).1 + (a.1 + q).2 = (a.1.1 + a.1.2) + (q.1 + q.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    exact hsum ▸ a.2.add_odd hq⟩

@[simp, grind =]
theorem coe_translateInfAncillaByOffset (a : InfAncillaSite) (q : ℤ × ℤ) (hq : Odd (q.1 + q.2)) :
    (translateInfAncillaByOffset a q hq).1 = a.1 + q := rfl

/-- Translated support `a + P(W)` on `InfDataSite`. -/
def infTranslatedSupport (W : DirectionWord) (a : InfAncillaSite) : Finset InfDataSite :=
  (supportPattern W).attach.image fun q ↦
    translateInfAncillaByOffset a q.1 (odd_sum_of_mem_supportPattern q.2)

theorem infTranslatedSupport_def (W : DirectionWord) (a : InfAncillaSite) :
    infTranslatedSupport W a = (supportPattern W).attach.image fun q ↦
      translateInfAncillaByOffset a q.1 (odd_sum_of_mem_supportPattern q.2) := by rfl

@[simp, grind =]
theorem mem_infTranslatedSupport_iff {W : DirectionWord} {a : InfAncillaSite} {d : InfDataSite} :
    d ∈ infTranslatedSupport W a ↔ d.1 - a.1 ∈ supportPattern W := by
  rw [infTranslatedSupport_def]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Subtype.ext_iff,
    coe_translateInfAncillaByOffset]
  exact ⟨fun ⟨q, hq, hd⟩ ↦ by rwa [← hd, add_sub_cancel_left],
    fun h ↦ ⟨d.1 - a.1, h, add_sub_cancel _ _⟩⟩

/-- Mod-2 step-sum overlap on `ℤ × ℤ` between checks anchored at ancillas `a` and `b`. -/
def infStepOverlap (W : DirectionWord) (a b : InfAncillaSite) : ZMod 2 :=
  ∑ i : Fin W.length, ∑ j : Fin W.length,
    if routeOffset W i - routeOffset W j = b.1 - a.1 then 1 else 0

theorem infStepOverlap_def (W : DirectionWord) (a b : InfAncillaSite) :
    infStepOverlap W a b = ∑ i : Fin W.length, ∑ j : Fin W.length,
      if routeOffset W i - routeOffset W j = b.1 - a.1 then 1 else 0 := by rfl

/-- Static CSS commutation on `ℤ × ℤ` under mod-2 step-sum parity checks. -/
def IsInfStepSumCommuting (W : DirectionWord) (α : InfLayout) : Prop :=
  ∀ a b : InfAncillaSite, α a = PauliType.X → α b = PauliType.Z → infStepOverlap W a b = 0

theorem isInfStepSumCommuting_def (W : DirectionWord) (α : InfLayout) :
    IsInfStepSumCommuting W α ↔
      ∀ a b : InfAncillaSite, α a = PauliType.X → α b = PauliType.Z →
        infStepOverlap W a b = 0 := by rfl

/-- Static CSS commutation on `ℤ × ℤ` under set-support parity checks `a + P(W)`. -/
def IsInfSetSupportCommuting (W : DirectionWord) (α : InfLayout) : Prop :=
  ∀ a b : InfAncillaSite, α a = PauliType.X → α b = PauliType.Z →
    Even (infTranslatedSupport W a ∩ infTranslatedSupport W b).card

theorem isInfSetSupportCommuting_def (W : DirectionWord) (α : InfLayout) :
    IsInfSetSupportCommuting W α ↔
      ∀ a b : InfAncillaSite, α a = PauliType.X → α b = PauliType.Z →
        Even (infTranslatedSupport W a ∩ infTranslatedSupport W b).card := by rfl

/-- When `routeOffsets W` has no repeated offsets, mod-2 step-sum commutation on `ℤ × ℤ` is
equivalent to even set-support intersection cardinality. -/
theorem isInfStepSumCommuting_iff_setSupport {W : DirectionWord} {α : InfLayout}
    (hnodup : (routeOffsets W).Nodup) :
    IsInfStepSumCommuting W α ↔ IsInfSetSupportCommuting W α := by
  have hinj : Function.Injective (fun i : Fin W.length ↦ routeOffset W i) := by
    rw [routeOffsets_def] at hnodup; intro i j hij
    exact Fin.ext ((hnodup.getElem_inj_iff (i := i.1) (j := j.1)
      (hi := by simp) (hj := by simp)).mp (by simpa using hij))
  rw [isInfStepSumCommuting_def, isInfSetSupportCommuting_def]
  refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  let S := (Finset.univ : Finset (Fin W.length × Fin W.length)).filter
    fun p ↦ routeOffset W p.1 - routeOffset W p.2 = b.1 - a.1
  have hoverlap : infStepOverlap W a b = (S.card : ZMod 2) := by
    rw [infStepOverlap_def, ← Finset.sum_product']
    simp only [S, Finset.univ_product_univ, Finset.sum_boole]
  have hcard : S.card = (infTranslatedSupport W a ∩ infTranslatedSupport W b).card := by
    refine Finset.card_bij
      (fun p _ ↦ translateInfAncillaByOffset a (routeOffset W p.1)
        (odd_routeOffset_sum W p.1.isLt))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun d hd ↦ ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_inter, mem_infTranslatedSupport_iff, mem_infTranslatedSupport_iff,
        coe_translateInfAncillaByOffset, add_sub_cancel_left, mem_supportPattern_iff,
        mem_supportPattern_iff]
      exact ⟨⟨p.1.1, p.1.2, rfl⟩, p.2.1, p.2.2, by
        calc routeOffset W p.2 = routeOffset W p.1 - (b.1 - a.1) := by rw [← hp']; abel
          _ = a.1 + routeOffset W p.1 - b.1 := by abel⟩
    · have h1 : routeOffset W p₁.1 = routeOffset W p₂.1 := add_left_cancel (congrArg Subtype.val h)
      have hdiff := (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
      rw [h1, sub_right_inj] at hdiff
      exact Prod.ext (hinj h1) (hinj hdiff)
    · rw [Finset.mem_inter, mem_infTranslatedSupport_iff, mem_infTranslatedSupport_iff,
        mem_supportPattern_iff, mem_supportPattern_iff] at hd
      obtain ⟨⟨i, hi, hqi⟩, ⟨j, hj, hqj⟩⟩ := hd
      refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · dsimp only; rw [hqi, hqj]; abel
      · simp only [coe_translateInfAncillaByOffset, hqi, add_sub_cancel]
  rw [hoverlap, hcard, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-! ### Ordered-pair vs full-pair difference multiplicities and lattices -/

private def allOffsetDiffs (W : DirectionWord) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin W.length × Fin W.length)).image
    fun p ↦ routeOffset W p.2 - routeOffset W p.1

/-- Ordered-pair difference multiplicity `μ(v) = |{(i, j) : i < j, Q_j - Q_i = v}|`. -/
def diffMultiplicity (W : DirectionWord) (v : ℤ × ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin W.length × Fin W.length)).filter
    fun p ↦ p.1 < p.2 ∧ routeOffset W p.2 - routeOffset W p.1 = v).card

theorem diffMultiplicity_def (W : DirectionWord) (v : ℤ × ℤ) :
    diffMultiplicity W v = ((Finset.univ : Finset (Fin W.length × Fin W.length)).filter
      fun p ↦ p.1 < p.2 ∧ routeOffset W p.2 - routeOffset W p.1 = v).card := by rfl

/-- Finite set `Δ_odd(W)` of integer vectors `v` with odd ordered-pair multiplicity `μ(v)`. -/
def oddDiffSet (W : DirectionWord) : Finset (ℤ × ℤ) :=
  (allOffsetDiffs W).filter fun v ↦ Odd (diffMultiplicity W v)

theorem oddDiffSet_def (W : DirectionWord) :
    oddDiffSet W = ((Finset.univ : Finset (Fin W.length × Fin W.length)).image
      fun p ↦ routeOffset W p.2 - routeOffset W p.1).filter
      fun v ↦ Odd (diffMultiplicity W v) := by rfl

@[simp, grind =]
theorem mem_oddDiffSet_iff {W : DirectionWord} {v : ℤ × ℤ} :
    v ∈ oddDiffSet W ↔ Odd (diffMultiplicity W v) := by
  rw [oddDiffSet_def, Finset.mem_filter]; refine ⟨fun h ↦ h.2, fun hodd ↦ ⟨?_, hodd⟩⟩
  have hpos : 0 < diffMultiplicity W v := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (diffMultiplicity_def W v ▸ hpos)
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, (Finset.mem_filter.mp hp).2.2⟩

private lemma even_routeOffset_sub_sum (W : DirectionWord) (i j : Fin W.length) :
    Even ((routeOffset W j - routeOffset W i).1 + (routeOffset W j - routeOffset W i).2) := by
  have hsub : (routeOffset W j - routeOffset W i).1 + (routeOffset W j - routeOffset W i).2 =
      ((routeOffset W j).1 + (routeOffset W j).2) -
        ((routeOffset W i).1 + (routeOffset W i).2) := by
    simp only [Prod.fst_sub, Prod.snd_sub]; ring
  exact hsub ▸ (odd_routeOffset_sum W j.isLt).sub_odd (odd_routeOffset_sum W i.isLt)

/-- Every element of `oddDiffSet W` has even coordinate sum `v_x + v_y`. -/
theorem even_sum_of_mem_oddDiffSet {W : DirectionWord} {v : ℤ × ℤ}
    (hv : v ∈ oddDiffSet W) : Even (v.1 + v.2) := by
  have hpos : 0 < diffMultiplicity W v := by obtain ⟨k, hk⟩ := mem_oddDiffSet_iff.mp hv; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (diffMultiplicity_def W v ▸ hpos)
  exact (Finset.mem_filter.mp hp).2.2 ▸ even_routeOffset_sub_sum W p.1 p.2

/-- Forced-equality difference lattice `L(W) = span_ℤ(Δ_odd(W))` as a `ℤ`-submodule of `ℤ × ℤ`. -/
def oddDiffLattice (W : DirectionWord) : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ (oddDiffSet W : Set (ℤ × ℤ))

theorem oddDiffLattice_def (W : DirectionWord) :
    oddDiffLattice W = Submodule.span ℤ (oddDiffSet W : Set (ℤ × ℤ)) := by rfl

private lemma even_sum_of_mem_span {S : Set (ℤ × ℤ)} (hS : ∀ v ∈ S, Even (v.1 + v.2))
    {v : ℤ × ℤ} (hv : v ∈ Submodule.span ℤ S) : Even (v.1 + v.2) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact Even.zero
  | add x y _ _ hx hy =>
    have hsum : (x + y).1 + (x + y).2 = (x.1 + x.2) + (y.1 + y.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    exact hsum ▸ hx.add hy
  | smul c x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨c * k, by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, hk]⟩

/-- Every vector in `oddDiffLattice W` has even coordinate sum `v_x + v_y`. -/
theorem even_sum_of_mem_oddDiffLattice {W : DirectionWord} {v : ℤ × ℤ}
    (hv : v ∈ oddDiffLattice W) : Even (v.1 + v.2) :=
  even_sum_of_mem_span (fun _ hx ↦ even_sum_of_mem_oddDiffSet hx) (oddDiffLattice_def W ▸ hv)

private lemma card_filter_prodComm {α : Type*} [Fintype α] (P : α → α → Prop)
    [DecidablePred fun p : α × α ↦ P p.1 p.2] [DecidablePred fun p : α × α ↦ P p.2 p.1] :
    ((Finset.univ : Finset (α × α)).filter fun p ↦ P p.1 p.2).card =
      ((Finset.univ : Finset (α × α)).filter fun p ↦ P p.2 p.1).card :=
  Finset.card_equiv (Equiv.prodComm α α) fun _ ↦ by simp

/-- Full pair difference multiplicity `|{(i, j) : Q_j - Q_i = v}|` over all step pairs. -/
def fullDiffMultiplicity (W : DirectionWord) (v : ℤ × ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin W.length × Fin W.length)).filter
    fun p ↦ routeOffset W p.2 - routeOffset W p.1 = v).card

theorem fullDiffMultiplicity_def (W : DirectionWord) (v : ℤ × ℤ) :
    fullDiffMultiplicity W v = ((Finset.univ : Finset (Fin W.length × Fin W.length)).filter
      fun p ↦ routeOffset W p.2 - routeOffset W p.1 = v).card := by rfl

@[simp, grind =]
theorem fullDiffMultiplicity_neg (W : DirectionWord) (v : ℤ × ℤ) :
    fullDiffMultiplicity W (-v) = fullDiffMultiplicity W v := by
  rw [fullDiffMultiplicity_def, fullDiffMultiplicity_def,
    card_filter_prodComm (fun i j : Fin W.length ↦ routeOffset W j - routeOffset W i = -v)]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ by rw [← neg_sub, h, neg_neg], fun h ↦ by rw [← neg_sub, h]⟩

/-- For `v ≠ 0`, full pair multiplicity splits as `μ(v) + μ(-v)`. -/
theorem fullDiffMultiplicity_eq_add (W : DirectionWord) {v : ℤ × ℤ} (hv : v ≠ 0) :
    fullDiffMultiplicity W v = diffMultiplicity W v + diffMultiplicity W (-v) := by
  rw [fullDiffMultiplicity_def, diffMultiplicity_def, diffMultiplicity_def]
  let A := (Finset.univ : Finset (Fin W.length × Fin W.length)).filter
    fun p ↦ p.1 < p.2 ∧ routeOffset W p.2 - routeOffset W p.1 = v
  let B := (Finset.univ : Finset (Fin W.length × Fin W.length)).filter
    fun p ↦ p.2 < p.1 ∧ routeOffset W p.2 - routeOffset W p.1 = v
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hpA hpB ↦
    lt_asymm (Finset.mem_filter.mp hpA).2.1 (Finset.mem_filter.mp hpB).2.1
  have hunion : ((Finset.univ : Finset (Fin W.length × Fin W.length)).filter
      fun p ↦ routeOffset W p.2 - routeOffset W p.1 = v) = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.right And.right⟩
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl ⟨hlt, hp⟩
    · rw [heq, sub_self] at hp; exact absurd hp.symm hv
    · exact Or.inr ⟨hgt, hp⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_filter_prodComm (fun i j : Fin W.length ↦ j < i ∧ routeOffset W j - routeOffset W i = v)]
  congr 2; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [← neg_sub, h], fun h ↦ by rw [← neg_sub, h, neg_neg]⟩

/-- Finite set of nonzero integer vectors `v ≠ 0` with odd full-pair multiplicity. -/
def fullOddDiffSet (W : DirectionWord) : Finset (ℤ × ℤ) :=
  (allOffsetDiffs W).filter fun v ↦ v ≠ 0 ∧ Odd (fullDiffMultiplicity W v)

theorem fullOddDiffSet_def (W : DirectionWord) :
    fullOddDiffSet W = ((Finset.univ : Finset (Fin W.length × Fin W.length)).image
      fun p ↦ routeOffset W p.2 - routeOffset W p.1).filter
      fun v ↦ v ≠ 0 ∧ Odd (fullDiffMultiplicity W v) := by rfl

@[simp, grind =]
theorem mem_fullOddDiffSet_iff {W : DirectionWord} {v : ℤ × ℤ} :
    v ∈ fullOddDiffSet W ↔ v ≠ 0 ∧ Odd (fullDiffMultiplicity W v) := by
  rw [fullOddDiffSet_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hne, hodd⟩ ↦ ⟨?_, hne, hodd⟩⟩
  have hpos : 0 < fullDiffMultiplicity W v := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (fullDiffMultiplicity_def W v ▸ hpos)
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩

theorem even_sum_of_mem_fullOddDiffSet {W : DirectionWord} {v : ℤ × ℤ}
    (hv : v ∈ fullOddDiffSet W) : Even (v.1 + v.2) := by
  have hpos : 0 < fullDiffMultiplicity W v := by
    obtain ⟨k, hk⟩ := (mem_fullOddDiffSet_iff.mp hv).2; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (fullDiffMultiplicity_def W v ▸ hpos)
  exact (Finset.mem_filter.mp hp).2 ▸ even_routeOffset_sub_sum W p.1 p.2

/-- Lattice generated by `fullOddDiffSet W` governing static step-sum CSS commutation on `ℤ²`. -/
def fullOddDiffLattice (W : DirectionWord) : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ (fullOddDiffSet W : Set (ℤ × ℤ))

theorem fullOddDiffLattice_def (W : DirectionWord) :
    fullOddDiffLattice W = Submodule.span ℤ (fullOddDiffSet W : Set (ℤ × ℤ)) := by rfl

/-- The static full-pair lattice is always a sublattice of `oddDiffLattice W`. -/
theorem fullOddDiffLattice_le_oddDiffLattice (W : DirectionWord) :
    fullOddDiffLattice W ≤ oddDiffLattice W := by
  rw [fullOddDiffLattice_def, oddDiffLattice_def, Submodule.span_le]; intro v hv
  obtain ⟨hne, hodd⟩ := mem_fullOddDiffSet_iff.mp hv
  rw [fullDiffMultiplicity_eq_add W hne] at hodd
  by_cases h1 : Odd (diffMultiplicity W v)
  · exact Submodule.subset_span (mem_oddDiffSet_iff.mpr h1)
  · have h2 : Odd (diffMultiplicity W (-v)) := by
      obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp h1
      exact ⟨k - m, by omega⟩
    simpa using neg_mem (Submodule.subset_span (mem_oddDiffSet_iff.mpr h2))

/-- When `oddDiffSet W` contains no opposite pair `v` and `-v`, `fullOddDiffLattice W` equals
`oddDiffLattice W`. -/
theorem fullOddDiffLattice_eq_oddDiffLattice {W : DirectionWord}
    (hdisj : Disjoint (oddDiffSet W) ((oddDiffSet W).image Neg.neg)) :
    fullOddDiffLattice W = oddDiffLattice W := by
  apply le_antisymm (fullOddDiffLattice_le_oddDiffLattice W)
  rw [oddDiffLattice_def, fullOddDiffLattice_def, Submodule.span_le]; intro v hv
  have hv_fin : v ∈ oddDiffSet W := hv
  have hne : v ≠ 0 := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hv_fin (Finset.mem_image.mpr ⟨0, hv_fin, neg_zero⟩)
  have hnot_neg : -v ∉ oddDiffSet W := fun hneg ↦
    Finset.disjoint_left.mp hdisj hv_fin (Finset.mem_image.mpr ⟨-v, hneg, neg_neg v⟩)
  have hev_neg : Even (diffMultiplicity W (-v)) :=
    Nat.not_odd_iff_even.mp (mt mem_oddDiffSet_iff.mpr hnot_neg)
  exact Submodule.subset_span (mem_fullOddDiffSet_iff.mpr ⟨hne,
    fullDiffMultiplicity_eq_add W hne ▸ (mem_oddDiffSet_iff.mp hv_fin).add_even hev_neg⟩)

/-! ### Principal lattices, Example 2, Table I, and Figure 9 -/

/-- Canonical additive group homomorphism projecting `ℤ × ℤ` onto `ZMod Lx × ZMod Ly`. -/
def intToTorusAddMonoidHom (Lx Ly : ℕ) : (ℤ × ℤ) →+ TorusSite Lx Ly where
  toFun v := ((v.1 : ZMod Lx), (v.2 : ZMod Ly))
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp

@[simp, grind =]
theorem intToTorusAddMonoidHom_apply (Lx Ly : ℕ) (v : ℤ × ℤ) :
    intToTorusAddMonoidHom Lx Ly v = ((v.1 : ZMod Lx), (v.2 : ZMod Ly)) := by rfl

/-- Principal even square lattice `2ℤ × 2ℤ = span_ℤ {(2, 0), (0, 2)}`. -/
def evenSquareLattice : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ ({(2, 0), (0, 2)} : Set (ℤ × ℤ))

theorem evenSquareLattice_def :
    evenSquareLattice = Submodule.span ℤ ({(2, 0), (0, 2)} : Set (ℤ × ℤ)) := by rfl

@[simp, grind =]
theorem mem_evenSquareLattice_iff {v : ℤ × ℤ} :
    v ∈ evenSquareLattice ↔ 2 ∣ v.1 ∧ 2 ∣ v.2 := by
  rw [evenSquareLattice_def]; constructor
  · intro hv; induction hv using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> exact ⟨by omega, by omega⟩
    | zero => exact ⟨dvd_zero 2, dvd_zero 2⟩
    | add _ _ _ _ hx hy => exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩
    | smul c _ _ hx => exact ⟨hx.1.mul_left c, hx.2.mul_left c⟩
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have hv : v = k • ((2, 0) : ℤ × ℤ) + l • ((0, 2) : ℤ × ℤ) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> omega
    exact hv ▸ add_mem (Submodule.smul_mem _ k (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ l (Submodule.subset_span (by simp)))

/-- The index `[ℤ² : 2ℤ × 2ℤ]` equals `4`. -/
theorem card_quotient_evenSquareLattice : Nat.card ((ℤ × ℤ) ⧸ evenSquareLattice) = 4 := by
  let φ := intToTorusAddMonoidHom 2 2
  have hker : evenSquareLattice.toAddSubgroup = φ.ker := by
    ext v; simp [φ, AddMonoidHom.mem_ker, Prod.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective φ := fun p ↦ ⟨(p.1.val, p.2.val), by ext <;> simp [φ]⟩
  have e : ((ℤ × ℤ) ⧸ evenSquareLattice) ≃ ZMod 2 × ZMod 2 :=
    (Equiv.cast (congrArg (fun N : AddSubgroup (ℤ × ℤ) ↦ (ℤ × ℤ) ⧸ N) hker)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- Ancilla coset invariant `y mod 2 ∈ Fin 2` for `evenSquareLattice` on `ℤ × ℤ`. -/
def evenSquareAncillaClass (a : InfAncillaSite) : Fin 2 := ⟨(a.1.2 % 2).toNat, by omega⟩

theorem evenSquareLattice_ancilla_iff (a b : InfAncillaSite) :
    a.1 - b.1 ∈ evenSquareLattice ↔ evenSquareAncillaClass a = evenSquareAncillaClass b := by
  rw [mem_evenSquareLattice_iff, Prod.fst_sub, Prod.snd_sub, Fin.ext_iff]
  dsimp only [evenSquareAncillaClass]
  have := Int.odd_iff.mp a.2; have := Int.odd_iff.mp b.2; omega

theorem evenSquareAncillaClass_surjective : Function.Surjective evenSquareAncillaClass := by
  intro i; fin_cases i
  · exact ⟨⟨(1, 0), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 1), by decide⟩, by decide⟩

/-- Principal sheared index-8 lattice `span_ℤ {(4, 0), (2, 2)}`. -/
def shearedFourTwoLattice : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ ({(4, 0), (2, 2)} : Set (ℤ × ℤ))

theorem shearedFourTwoLattice_def :
    shearedFourTwoLattice = Submodule.span ℤ ({(4, 0), (2, 2)} : Set (ℤ × ℤ)) := by rfl

@[simp, grind =]
theorem mem_shearedFourTwoLattice_iff {v : ℤ × ℤ} :
    v ∈ shearedFourTwoLattice ↔ 2 ∣ v.2 ∧ 4 ∣ (v.1 - v.2) := by
  rw [shearedFourTwoLattice_def]; constructor
  · intro hv; induction hv using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> exact ⟨by omega, by omega⟩
    | zero => exact ⟨dvd_zero 2, by simp⟩
    | add x y _ _ hx hy =>
      have hsub : (x + y).1 - (x + y).2 = (x.1 - x.2) + (y.1 - y.2) := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      exact ⟨hx.1.add hy.1, hsub ▸ hx.2.add hy.2⟩
    | smul c x _ hx =>
      have hsub : (c • x).1 - (c • x).2 = c * (x.1 - x.2) := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨hx.1.mul_left c, hsub ▸ hx.2.mul_left c⟩
  · rintro ⟨⟨l, hl⟩, ⟨k, hk⟩⟩
    have hv : v = k • ((4, 0) : ℤ × ℤ) + l • ((2, 2) : ℤ × ℤ) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> omega
    exact hv ▸ add_mem (Submodule.smul_mem _ k (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ l (Submodule.subset_span (by simp)))

/-- The index `[ℤ² : span {(4, 0), (2, 2)}]` equals `8`. -/
theorem card_quotient_shearedFourTwoLattice :
    Nat.card ((ℤ × ℤ) ⧸ shearedFourTwoLattice) = 8 := by
  let ψ : (ℤ × ℤ) →+ ZMod 2 × ZMod 4 :=
    { toFun := fun v ↦ ((v.2 : ZMod 2), ((v.1 - v.2 : ℤ) : ZMod 4))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_sub]; ring }
  have hker : shearedFourTwoLattice.toAddSubgroup = ψ.ker := by
    ext v
    simp only [Submodule.mem_toAddSubgroup, mem_shearedFourTwoLattice_iff, ψ,
      AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  have hsurj : Function.Surjective ψ := fun p ↦
    ⟨((p.2.val : ℤ) + (p.1.val : ℤ), (p.1.val : ℤ)), by ext <;> simp [ψ]⟩
  have e : ((ℤ × ℤ) ⧸ shearedFourTwoLattice) ≃ ZMod 2 × ZMod 4 :=
    (Equiv.cast (congrArg (fun N : AddSubgroup (ℤ × ℤ) ↦ (ℤ × ℤ) ⧸ N) hker)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- Residue characterization of ancilla cosets for `shearedFourTwoLattice`. -/
theorem shearedFourTwoLattice_ancilla_iff (a b : InfAncillaSite) :
    a.1 - b.1 ∈ shearedFourTwoLattice ↔
      a.1.2 % 2 = b.1.2 % 2 ∧ (a.1.1 - a.1.2) % 4 = (b.1.1 - b.1.2) % 4 := by
  rw [mem_shearedFourTwoLattice_iff, Prod.fst_sub, Prod.snd_sub]; omega

/-- Four-class ancilla invariant `(y mod 2, ((x - y - 1) / 2) mod 2) ∈ Fin 2 × Fin 2`. -/
def shearedAncillaClass (a : InfAncillaSite) : Fin 2 × Fin 2 :=
  (⟨(a.1.2 % 2).toNat, by omega⟩, ⟨(((a.1.1 - a.1.2 - 1) / 2) % 2).toNat, by omega⟩)

theorem shearedFourTwoLattice_ancilla_class_iff (a b : InfAncillaSite) :
    a.1 - b.1 ∈ shearedFourTwoLattice ↔ shearedAncillaClass a = shearedAncillaClass b := by
  rw [shearedFourTwoLattice_ancilla_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  dsimp only [shearedAncillaClass]
  have := Int.odd_iff.mp a.2; have := Int.odd_iff.mp b.2; omega

theorem shearedAncillaClass_surjective : Function.Surjective shearedAncillaClass := by
  rintro ⟨i, j⟩; fin_cases i <;> fin_cases j
  · exact ⟨⟨(1, 0), by decide⟩, by decide⟩
  · exact ⟨⟨(3, 0), by decide⟩, by decide⟩
  · exact ⟨⟨(2, 1), by decide⟩, by decide⟩
  · exact ⟨⟨(0, 1), by decide⟩, by decide⟩

private lemma span_eq_pair {S : Finset (ℤ × ℤ)} {L : Submodule ℤ (ℤ × ℤ)} {g₁ g₂ : ℤ × ℤ}
    (hL : L = Submodule.span ℤ ({g₁, g₂} : Set (ℤ × ℤ)))
    (hsub : ∀ v ∈ S, v ∈ L) (hg₁ : g₁ ∈ Submodule.span ℤ (S : Set (ℤ × ℤ)))
    (hg₂ : g₂ ∈ Submodule.span ℤ (S : Set (ℤ × ℤ))) :
    Submodule.span ℤ (S : Set (ℤ × ℤ)) = L := by
  apply le_antisymm (Submodule.span_le.mpr fun v hv ↦ hsub v hv)
  rw [hL, Submodule.span_le]; rintro v (rfl | rfl) <;> assumption

theorem oddDiffSet_wordNE2N : oddDiffSet wordNE2N = {(2, 0), (4, 2)} := by decide
theorem oddDiffSet_wordNE3N : oddDiffSet wordNE3N = {(4, 0), (6, 2)} := by decide
theorem oddDiffSet_wordN2E2N2 : oddDiffSet wordN2E2N2 = {(2, 0), (4, 2), (4, 6)} := by decide
theorem oddDiffSet_wordN2E3N2 : oddDiffSet wordN2E3N2 = {(4, 0), (6, 2), (6, 6)} := by decide
theorem oddDiffSet_wordNE2NE2N : oddDiffSet wordNE2NE2N = {(2, 2), (6, 2), (8, 4)} := by decide

theorem oddDiffLattice_wordNE2N : oddDiffLattice wordNE2N = evenSquareLattice := by
  rw [oddDiffLattice_def, oddDiffSet_wordNE2N]
  refine span_eq_pair evenSquareLattice_def (fun v hv ↦ ?_) (Submodule.subset_span (by simp)) ?_
  · simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp
  · exact (show ((0, 2) : ℤ × ℤ) = (4, 2) - (2 : ℤ) • (2, 0) by decide) ▸
      sub_mem (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ 2 (Submodule.subset_span (by simp)))

theorem oddDiffLattice_wordNE3N : oddDiffLattice wordNE3N = shearedFourTwoLattice := by
  rw [oddDiffLattice_def, oddDiffSet_wordNE3N]
  refine span_eq_pair shearedFourTwoLattice_def (fun v hv ↦ ?_) (Submodule.subset_span (by simp)) ?_
  · simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> rw [mem_shearedFourTwoLattice_iff] <;> omega
  · exact (show ((2, 2) : ℤ × ℤ) = (6, 2) - (4, 0) by decide) ▸
      sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

theorem oddDiffLattice_wordN2E2N2 : oddDiffLattice wordN2E2N2 = evenSquareLattice := by
  rw [oddDiffLattice_def, oddDiffSet_wordN2E2N2]
  refine span_eq_pair evenSquareLattice_def (fun v hv ↦ ?_) (Submodule.subset_span (by simp)) ?_
  · simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [mem_evenSquareLattice_iff] <;> omega
  · exact (show ((0, 2) : ℤ × ℤ) = (4, 2) - (2 : ℤ) • (2, 0) by decide) ▸
      sub_mem (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ 2 (Submodule.subset_span (by simp)))

theorem oddDiffLattice_wordN2E3N2 : oddDiffLattice wordN2E3N2 = shearedFourTwoLattice := by
  rw [oddDiffLattice_def, oddDiffSet_wordN2E3N2]
  refine span_eq_pair shearedFourTwoLattice_def (fun v hv ↦ ?_) (Submodule.subset_span (by simp)) ?_
  · simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [mem_shearedFourTwoLattice_iff] <;> omega
  · exact (show ((2, 2) : ℤ × ℤ) = (6, 2) - (4, 0) by decide) ▸
      sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

theorem oddDiffLattice_wordNE2NE2N : oddDiffLattice wordNE2NE2N = shearedFourTwoLattice := by
  rw [oddDiffLattice_def, oddDiffSet_wordNE2NE2N]
  refine span_eq_pair shearedFourTwoLattice_def (fun v hv ↦ ?_) ?_ (Submodule.subset_span (by simp))
  · simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [mem_shearedFourTwoLattice_iff] <;> omega
  · exact (show ((4, 0) : ℤ × ℤ) = (6, 2) - (2, 2) by decide) ▸
      sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

theorem fullOddDiffLattice_wordNE2N : fullOddDiffLattice wordNE2N = oddDiffLattice wordNE2N :=
  fullOddDiffLattice_eq_oddDiffLattice (by decide)
theorem fullOddDiffLattice_wordNE3N : fullOddDiffLattice wordNE3N = oddDiffLattice wordNE3N :=
  fullOddDiffLattice_eq_oddDiffLattice (by decide)
theorem fullOddDiffLattice_wordN2E2N2 :
    fullOddDiffLattice wordN2E2N2 = oddDiffLattice wordN2E2N2 :=
  fullOddDiffLattice_eq_oddDiffLattice (by decide)
theorem fullOddDiffLattice_wordN2E3N2 :
    fullOddDiffLattice wordN2E3N2 = oddDiffLattice wordN2E3N2 :=
  fullOddDiffLattice_eq_oddDiffLattice (by decide)
theorem fullOddDiffLattice_wordNE2NE2N :
    fullOddDiffLattice wordNE2NE2N = oddDiffLattice wordNE2NE2N :=
  fullOddDiffLattice_eq_oddDiffLattice (by decide)

/-- For `W = wordNE2N`, infinite-lattice anchors `(1, 0)` and `(3, 0)` separated by `(2, 0)`
have translated supports intersecting in the unique data site `(4, 2)` of cardinality `1`. -/
theorem example_NE2N_odd_overlap_2_0 :
    let a : InfAncillaSite := ⟨(1, 0), by decide⟩
    let b : InfAncillaSite := ⟨(3, 0), by decide⟩
    (infTranslatedSupport wordNE2N a ∩ infTranslatedSupport wordNE2N b).image Subtype.val =
      {(4, 2)} ∧
      (infTranslatedSupport wordNE2N a ∩ infTranslatedSupport wordNE2N b).card = 1 := by
  dsimp only
  have hinter :
      infTranslatedSupport wordNE2N ⟨(1, 0), by decide⟩ ∩
        infTranslatedSupport wordNE2N ⟨(3, 0), by decide⟩ = {⟨(4, 2), by decide⟩} := by
    ext d
    simp only [Finset.mem_inter, mem_infTranslatedSupport_iff, Finset.mem_singleton,
      Subtype.ext_iff, supportPattern_wordNE2N, Finset.mem_insert, Prod.ext_iff,
      Prod.fst_sub, Prod.snd_sub]
    omega
  rw [hinter]
  simp

end Papers.arxiv_2602_19057

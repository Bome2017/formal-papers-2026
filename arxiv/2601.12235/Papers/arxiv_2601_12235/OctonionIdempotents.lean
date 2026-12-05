module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Octonion.Basic

import Mathlib.Tactic.FinCases

/-!
# Complementary idempotent pairs and the octonion $G_2(2)$-graph

This module introduces nontrivial idempotents in the split octonion algebra
`TauCeti.Octonion (ZMod 2)`, proves there are `72` nontrivial idempotents (`tr(e) = 1`, `N(e) = 0`)
forming `36` complementary pairs `{e, 1 + e}` (`IdempotentPair`), establishes the bijection
`equivOrthogonalVecPairs` with orthogonal vector pairs `(v, w) ∈ 𝔽₂³ × 𝔽₂³`, and defines the
$36$-vertex graph `g2TwoGraph`.
-/

public section

namespace Papers.arxiv_2601_12235

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private theorem zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

private theorem oct_add_self (x : TauCeti.Octonion (ZMod 2)) : x + x = 0 := by
  refine TauCeti.Octonion.ext (zmod2_add_self _) (zmod2_add_self _)
    (funext fun _ ↦ zmod2_add_self _) (funext fun _ ↦ zmod2_add_self _)

private theorem oct_sub_eq_add (x y : TauCeti.Octonion (ZMod 2)) : x - y = x + y := by
  refine TauCeti.Octonion.ext (zmod2_sub_eq_add _ _) (zmod2_sub_eq_add _ _)
    (funext fun _ ↦ zmod2_sub_eq_add _ _) (funext fun _ ↦ zmod2_sub_eq_add _ _)

private theorem oct_neg_eq (x : TauCeti.Octonion (ZMod 2)) : -x = x := by
  refine TauCeti.Octonion.ext (zmod2_neg_eq _) (zmod2_neg_eq _)
    (funext fun _ ↦ zmod2_neg_eq _) (funext fun _ ↦ zmod2_neg_eq _)

/-! ### Nontrivial idempotents in `Octonion (ZMod 2)` -/

/-- A nontrivial idempotent in `TauCeti.Octonion (ZMod 2)`: an element `e` satisfying `e * e = e`,
`e ≠ 0`, and `e ≠ 1`. -/
def IsNontrivialIdempotent (e : TauCeti.Octonion (ZMod 2)) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ e ≠ 1

/-- Definitional unfolding of `IsNontrivialIdempotent`. -/
theorem isNontrivialIdempotent_def (e : TauCeti.Octonion (ZMod 2)) :
    IsNontrivialIdempotent e = (e * e = e ∧ e ≠ 0 ∧ e ≠ 1) := by
  rfl

/-- Equivalence characterization of `IsNontrivialIdempotent`. -/
@[simp]
theorem isNontrivialIdempotent_iff (e : TauCeti.Octonion (ZMod 2)) :
    IsNontrivialIdempotent e ↔ e * e = e ∧ e ≠ 0 ∧ e ≠ 1 :=
  Iff.rfl

private theorem trace_one_zmod2 : TauCeti.Octonion.trace (1 : TauCeti.Octonion (ZMod 2)) = 0 := by
  rw [TauCeti.Octonion.trace_one, zmod2_two_eq_zero]

/-- Characterization of nontrivial idempotents in `TauCeti.Octonion (ZMod 2)` by trace `1` and
norm `0`. -/
theorem isNontrivialIdempotent_iff_trace_norm (e : TauCeti.Octonion (ZMod 2)) :
    IsNontrivialIdempotent e ↔
      TauCeti.Octonion.trace e = 1 ∧ TauCeti.Octonion.norm e = 0 := by
  constructor
  · rintro ⟨hee, hne0, hne1⟩
    have hmul := TauCeti.Octonion.mul_self e
    rw [hee] at hmul
    rcases zmod2_eq_zero_or_one (TauCeti.Octonion.trace e) with ht | ht <;>
      rcases zmod2_eq_zero_or_one (TauCeti.Octonion.norm e) with hn | hn
    · simp only [ht, hn, zero_smul, sub_zero] at hmul
      exact absurd hmul hne0
    · simp only [ht, hn, zero_smul, one_smul, zero_sub, oct_neg_eq] at hmul
      exact absurd hmul hne1
    · exact ⟨ht, hn⟩
    · simp only [ht, hn, one_smul, oct_sub_eq_add] at hmul
      have ha := congrArg TauCeti.Octonion.a hmul
      simp at ha
  · rintro ⟨ht, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [TauCeti.Octonion.mul_self, ht, hn, one_smul, zero_smul, sub_zero]
    · rintro rfl
      simp at ht
    · rintro rfl
      rw [trace_one_zmod2] at ht
      exact zero_ne_one ht

/-- Conjugation on a nontrivial idempotent in `TauCeti.Octonion (ZMod 2)` equals `1 + e`. -/
theorem one_add_eq_conj {e : TauCeti.Octonion (ZMod 2)} (he : IsNontrivialIdempotent e) :
    TauCeti.Octonion.conj e = 1 + e := by
  obtain ⟨ht, _⟩ := (isNontrivialIdempotent_iff_trace_norm e).mp he
  rw [TauCeti.Octonion.conj_eq_trace_smul_one_sub, ht, one_smul, oct_sub_eq_add]

/-- The complement `1 + e` of a nontrivial idempotent is also a nontrivial idempotent. -/
theorem one_add_mem_of_isNontrivialIdempotent {e : TauCeti.Octonion (ZMod 2)}
    (he : IsNontrivialIdempotent e) : IsNontrivialIdempotent (1 + e) := by
  rw [← one_add_eq_conj he, isNontrivialIdempotent_iff_trace_norm, TauCeti.Octonion.trace_conj,
    TauCeti.Octonion.norm_conj]
  exact (isNontrivialIdempotent_iff_trace_norm e).mp he

/-- Coordinate relations satisfied by any nontrivial idempotent `e`. -/
theorem isNontrivialIdempotent_coords {e : TauCeti.Octonion (ZMod 2)}
    (he : IsNontrivialIdempotent e) :
    e.b = 1 + e.a ∧ e.v ⬝ᵥ e.w = 0 := by
  obtain ⟨ht, hn⟩ := (isNontrivialIdempotent_iff_trace_norm e).mp he
  rw [TauCeti.Octonion.trace_apply] at ht
  have hb : e.b = 1 + e.a := by
    calc e.b = (e.a + e.a) + e.b := by rw [zmod2_add_self, zero_add]
      _ = e.a + (e.a + e.b) := add_assoc _ _ _
      _ = e.a + 1 := by rw [ht]
      _ = 1 + e.a := add_comm _ _
  have hab : e.a * e.b = 0 := by
    rcases zmod2_eq_zero_or_one e.a with ha | ha
    · simp [hb, ha]
    · simp [hb, ha, zmod2_add_self]
  rw [TauCeti.Octonion.norm_def, hab, zero_sub, zmod2_neg_eq] at hn
  exact ⟨hb, hn⟩

/-- Constructing a nontrivial idempotent from `a : ZMod 2` and orthogonal vectors `v ⬝ᵥ w = 0`. -/
theorem mk_isNontrivialIdempotent (a : ZMod 2) {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    IsNontrivialIdempotent ⟨a, 1 + a, v, w⟩ := by
  rw [isNontrivialIdempotent_iff_trace_norm, TauCeti.Octonion.trace_apply,
    TauCeti.Octonion.norm_def]
  have hab : a * (1 + a) = 0 := by fin_cases a <;> rfl
  refine ⟨?_, ?_⟩
  · calc a + (1 + a) = (a + a) + 1 := by ring
      _ = 1 := by rw [zmod2_add_self, zero_add]
  · simp [hab, hvw]

/-- The distinguished nontrivial idempotent `⟨1, 0, 0, 0⟩`. -/
def baseIdemp : TauCeti.Octonion (ZMod 2) := ⟨1, 0, 0, 0⟩

/-- Definitional unfolding of `baseIdemp`. -/
theorem baseIdemp_def : baseIdemp = (⟨1, 0, 0, 0⟩ : TauCeti.Octonion (ZMod 2)) := by rfl

@[simp]
theorem baseIdemp_a : baseIdemp.a = 1 := by rfl

@[simp]
theorem baseIdemp_b : baseIdemp.b = 0 := by rfl

@[simp]
theorem baseIdemp_v : baseIdemp.v = 0 := by rfl

@[simp]
theorem baseIdemp_w : baseIdemp.w = 0 := by rfl

/-- `baseIdemp` is a nontrivial idempotent. -/
theorem isNontrivialIdempotent_baseIdemp : IsNontrivialIdempotent baseIdemp := by
  simpa [baseIdemp_def, zmod2_add_self] using
    mk_isNontrivialIdempotent 1 (v := 0) (w := 0) (by simp)

private def orthogonalVecPairEquiv :
    {p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) // p.1 ⬝ᵥ p.2 = 0} ≃
      Σ v : Fin 3 → ZMod 2, {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun s := ⟨(s.1, s.2.1), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_orthogonal_to_nonzero {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
    Fintype.card {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} = 4 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hvi : v i = 1 := (zmod2_eq_zero_or_one (v i)).resolve_left hi
  let flip : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun w ↦ Function.update w i (w i + 1)
  have hflip_dot : ∀ w : Fin 3 → ZMod 2, v ⬝ᵥ flip w = v ⬝ᵥ w + 1 := by
    intro w
    simp only [dotProduct, flip]
    have hsum : ∑ j : Fin 3, v j * Function.update w i (w i + 1) j =
        (∑ j : Fin 3, v j * w j) + v i * 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, v j * Function.update w i (w i + 1) j =
          ∑ j ∈ Finset.univ.erase i, v j * w j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self, mul_add, mul_one]
      ring
    rw [hsum, hvi, mul_one]
  let e : {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} ≃ {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 1} :=
    { toFun := fun w ↦ ⟨flip w.1, by rw [hflip_dot, w.2, zero_add]⟩
      invFun := fun w ↦ ⟨flip w.1, by rw [hflip_dot, w.2]; exact zmod2_add_self 1⟩
      left_inv := fun w ↦ Subtype.ext (by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [flip, add_assoc, zmod2_add_self 1]
        · simp [flip, hj])
      right_inv := fun w ↦ Subtype.ext (by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [flip, add_assoc, zmod2_add_self 1]
        · simp [flip, hj]) }
  let splitEquiv : (Fin 3 → ZMod 2) ≃
      {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} ⊕ {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 1} :=
    { toFun := fun w ↦ if h : v ⬝ᵥ w = 0 then Sum.inl ⟨w, h⟩ else
        Sum.inr ⟨w, (zmod2_eq_zero_or_one _).resolve_left h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun w ↦ by by_cases h : v ⬝ᵥ w = 0 <;> simp [h]
      right_inv := by
        rintro (⟨w, hw⟩ | ⟨w, hw⟩)
        · simp [hw]
        · simp [hw] }
  have hcard : Fintype.card (Fin 3 → ZMod 2) =
      Fintype.card {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} +
        Fintype.card {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 1} := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_sum]
  rw [← Fintype.card_congr e] at hcard
  have h8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp [ZMod.card]
  omega

private theorem card_orthogonalVecPairs :
    Fintype.card {p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) // p.1 ⬝ᵥ p.2 = 0} = 36 := by
  classical
  rw [Fintype.card_congr orthogonalVecPairEquiv, Fintype.card_sigma]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2))]
  have hzero : Fintype.card {w : Fin 3 → ZMod 2 // (0 : Fin 3 → ZMod 2) ⬝ᵥ w = 0} = 8 := by
    have heq : {w : Fin 3 → ZMod 2 // (0 : Fin 3 → ZMod 2) ⬝ᵥ w = 0} ≃ (Fin 3 → ZMod 2) :=
      Equiv.subtypeUnivEquiv fun w ↦ by simp
    rw [Fintype.card_congr heq]
    simp [ZMod.card]
  have hsum : ∑ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2),
      Fintype.card {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} = 7 * 4 := by
    have hconst : ∀ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2),
        Fintype.card {w : Fin 3 → ZMod 2 // v ⬝ᵥ w = 0} = 4 :=
      fun v hv ↦ card_orthogonal_to_nonzero (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard7 : (Finset.univ.erase (0 : Fin 3 → ZMod 2)).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have h8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp [ZMod.card]
      omega
    rw [hcard7]
  rw [hzero, hsum]

private def nontrivialIdempEquiv :
    {e : TauCeti.Octonion (ZMod 2) // IsNontrivialIdempotent e} ≃
      ZMod 2 × {p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) // p.1 ⬝ᵥ p.2 = 0} where
  toFun e := ⟨e.1.a, ⟨(e.1.v, e.1.w), (isNontrivialIdempotent_coords e.2).2⟩⟩
  invFun q := ⟨⟨q.1, 1 + q.1, q.2.1.1, q.2.1.2⟩, mk_isNontrivialIdempotent q.1 q.2.2⟩
  left_inv e := by
    ext
    · rfl
    · exact (isNontrivialIdempotent_coords e.2).1.symm
    · rfl
    · rfl
  right_inv q := by
    ext <;> rfl

/-- There are exactly `72` nontrivial idempotents in `TauCeti.Octonion (ZMod 2)`. -/
theorem card_nontrivialIdempotent :
    Nat.card {e : TauCeti.Octonion (ZMod 2) // IsNontrivialIdempotent e} = 72 := by
  classical
  rw [Nat.card_congr nontrivialIdempEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, card_orthogonalVecPairs]

/-! ### Complementary idempotent pairs and the `G₂(2)`-graph -/

/-- A complementary pair `{e, 1 + e}` of nontrivial idempotents in `TauCeti.Octonion (ZMod 2)`.
These `36` pairs form the vertices of the `G₂(2)`-graph. -/
@[ext]
structure IdempotentPair where
  /-- The two-element carrier finset `{e, 1 + e}`. -/
  carrier : Finset (TauCeti.Octonion (ZMod 2))
  /-- Existence of a generating nontrivial idempotent. -/
  exists_idem : ∃ e, IsNontrivialIdempotent e ∧
    carrier = @insert _ (Finset _) (@Finset.instInsert _ (Classical.decEq _)) e {1 + e}

/-- Membership of an octonion element in a complementary idempotent pair. -/
instance : Membership (TauCeti.Octonion (ZMod 2)) IdempotentPair where
  mem p e := e ∈ p.carrier

/-- Membership characterization for `IdempotentPair`. -/
theorem mem_idempotentPair_iff (p : IdempotentPair) (e : TauCeti.Octonion (ZMod 2)) :
    e ∈ p ↔ e ∈ p.carrier :=
  Iff.rfl

/-- Construct the complementary pair `{e, 1 + e}` from a nontrivial idempotent `e`. -/
noncomputable def mkPair (e : TauCeti.Octonion (ZMod 2)) (he : IsNontrivialIdempotent e) :
    IdempotentPair where
  carrier := @insert _ (Finset _) (@Finset.instInsert _ (Classical.decEq _)) e {1 + e}
  exists_idem := ⟨e, he, rfl⟩

/-- Definitional unfolding of `mkPair`. -/
theorem mkPair_def (e : TauCeti.Octonion (ZMod 2)) (he : IsNontrivialIdempotent e) :
    mkPair e he =
      ⟨@insert _ (Finset _) (@Finset.instInsert _ (Classical.decEq _)) e {1 + e},
        ⟨e, he, rfl⟩⟩ := by
  rfl

/-- Membership in `mkPair e he` means equality with `e` or `1 + e`. -/
@[simp]
theorem mem_mkPair_iff (e : TauCeti.Octonion (ZMod 2)) (he : IsNontrivialIdempotent e)
    (f : TauCeti.Octonion (ZMod 2)) : f ∈ mkPair e he ↔ f = e ∨ f = 1 + e := by
  rw [mem_idempotentPair_iff, mkPair_def]
  change f ∈ @insert _ (Finset _) (@Finset.instInsert _ (Classical.decEq _)) e {1 + e} ↔ _
  rw [@Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton]

/-- Complementing the generator preserves `mkPair`. -/
theorem mkPair_one_add (e : TauCeti.Octonion (ZMod 2)) (he : IsNontrivialIdempotent e) :
    mkPair (1 + e) (one_add_mem_of_isNontrivialIdempotent he) = mkPair e he := by
  ext x
  rw [← mem_idempotentPair_iff, ← mem_idempotentPair_iff, mem_mkPair_iff, mem_mkPair_iff]
  have hadd : 1 + (1 + e) = e := by
    calc 1 + (1 + e) = (1 + 1 : TauCeti.Octonion (ZMod 2)) + e := (add_assoc _ _ _).symm
      _ = e := by rw [oct_add_self, zero_add]
  rw [hadd, or_comm]

/-- Equality criterion for `mkPair`. -/
theorem mkPair_eq_iff {e f : TauCeti.Octonion (ZMod 2)} (he : IsNontrivialIdempotent e)
    (hf : IsNontrivialIdempotent f) : mkPair e he = mkPair f hf ↔ f = e ∨ f = 1 + e := by
  constructor
  · intro h
    have hmem : f ∈ mkPair e he := by
      rw [h]
      exact (mem_mkPair_iff f hf f).mpr (Or.inl rfl)
    exact (mem_mkPair_iff e he f).mp hmem
  · rintro (rfl | rfl)
    · rfl
    · exact (mkPair_one_add e he).symm

/-- Every member of an `IdempotentPair` is a nontrivial idempotent. -/
theorem isNontrivialIdempotent_of_mem {p : IdempotentPair} {e : TauCeti.Octonion (ZMod 2)}
    (he : e ∈ p) : IsNontrivialIdempotent e := by
  obtain ⟨e₀, he₀, hc⟩ := p.exists_idem
  have hmem : e ∈ @insert _ (Finset _) (@Finset.instInsert _ (Classical.decEq _)) e₀ {1 + e₀} :=
    hc ▸ he
  rw [@Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact he₀
  · exact one_add_mem_of_isNontrivialIdempotent he₀

/-- Any `IdempotentPair` equals `mkPair e _` for any element `e ∈ p`. -/
theorem eq_mkPair_of_mem {p : IdempotentPair} {e : TauCeti.Octonion (ZMod 2)} (he : e ∈ p) :
    p = mkPair e (isNontrivialIdempotent_of_mem he) := by
  have he' := isNontrivialIdempotent_of_mem he
  obtain ⟨e₀, he₀, hc⟩ := p.exists_idem
  have hp : p = mkPair e₀ he₀ := IdempotentPair.ext hc
  have hmem : e ∈ mkPair e₀ he₀ := hp ▸ he
  calc p = mkPair e₀ he₀ := hp
    _ = mkPair e he' := (mkPair_eq_iff he₀ he').mpr ((mem_mkPair_iff e₀ he₀ e).mp hmem)

/-- Canonical bijection between `IdempotentPair` and orthogonal vector pairs `(v, w)` with
`v ⬝ᵥ w = 0`. -/
noncomputable def equivOrthogonalVecPairs :
    IdempotentPair ≃ {p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) // p.1 ⬝ᵥ p.2 = 0} where
  toFun p :=
    let e := Classical.choose p.exists_idem
    ⟨(e.v, e.w), (isNontrivialIdempotent_coords (Classical.choose_spec p.exists_idem).1).2⟩
  invFun q :=
    mkPair ⟨1, 0, q.1.1, q.1.2⟩ (by simpa [zmod2_add_self] using mk_isNontrivialIdempotent 1 q.2)
  left_inv p := by
    set e := Classical.choose p.exists_idem
    have hspec := Classical.choose_spec p.exists_idem
    have hp : p = mkPair e hspec.1 := IdempotentPair.ext hspec.2
    have hcoords := isNontrivialIdempotent_coords hspec.1
    rcases zmod2_eq_zero_or_one e.a with ha | ha
    · have hb : e.b = 1 := by rw [hcoords.1, ha, add_zero]
      have h1e : 1 + e = ⟨1, 0, e.v, e.w⟩ := by
        refine TauCeti.Octonion.ext ?_ ?_ (by simp) (by simp)
        · simp [ha]
        · simp [hb, zmod2_add_self]
      calc mkPair ⟨1, 0, e.v, e.w⟩ _
          = mkPair (1 + e) (one_add_mem_of_isNontrivialIdempotent hspec.1) := by
            congr 1; exact h1e.symm
        _ = mkPair e hspec.1 := mkPair_one_add e hspec.1
        _ = p := hp.symm
    · have hb : e.b = 0 := by rw [hcoords.1, ha]; exact zmod2_add_self 1
      have heeq : e = ⟨1, 0, e.v, e.w⟩ := TauCeti.Octonion.ext ha hb rfl rfl
      calc mkPair ⟨1, 0, e.v, e.w⟩ _ = mkPair e hspec.1 := by congr 1; exact heeq.symm
        _ = p := hp.symm
  right_inv q := by
    let x : TauCeti.Octonion (ZMod 2) := ⟨1, 0, q.1.1, q.1.2⟩
    have hx : IsNontrivialIdempotent x := by
      simpa [x, zmod2_add_self] using mk_isNontrivialIdempotent 1 q.2
    let p := mkPair x hx
    set e := Classical.choose p.exists_idem
    have hspec := Classical.choose_spec p.exists_idem
    have hmem : e ∈ p := by
      change e ∈ p.carrier
      rw [hspec.2]
      exact @Finset.mem_insert_self _ (Classical.decEq _) _ _
    rw [mem_mkPair_iff] at hmem
    ext i
    · change e.v i = q.1.1 i
      rcases hmem with h | h
      · rw [h]
      · rw [h]; simp [x]
    · change e.w i = q.1.2 i
      rcases hmem with h | h
      · rw [h]
      · rw [h]; simp [x]

/-- Value of `equivOrthogonalVecPairs` on `mkPair ⟨a, 1 + a, v, w⟩`. -/
theorem equivOrthogonalVecPairs_mkPair (a : ZMod 2) {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    (equivOrthogonalVecPairs (mkPair ⟨a, 1 + a, v, w⟩ (mk_isNontrivialIdempotent a hvw))).1 =
      (v, w) := by
  let x : TauCeti.Octonion (ZMod 2) := ⟨a, 1 + a, v, w⟩
  have hx := mk_isNontrivialIdempotent a hvw
  let p := mkPair x hx
  set e := Classical.choose p.exists_idem
  have hspec := Classical.choose_spec p.exists_idem
  have hmem : e ∈ p := by
    change e ∈ p.carrier
    rw [hspec.2]
    exact @Finset.mem_insert_self _ (Classical.decEq _) _ _
  rw [mem_mkPair_iff] at hmem
  change (e.v, e.w) = (v, w)
  rcases hmem with h | h
  · rw [h]
  · rw [h]; simp [x]

/-- Canonical complementary pair `{⟨1, 0, v, w⟩, ⟨0, 1, v, w⟩}` associated to `v ⬝ᵥ w = 0`. -/
noncomputable def mkPair10 (v w : Fin 3 → ZMod 2) (hvw : v ⬝ᵥ w = 0) : IdempotentPair :=
  mkPair ⟨1, 0, v, w⟩ (by simpa [zmod2_add_self] using mk_isNontrivialIdempotent 1 hvw)

/-- Definitional unfolding of `mkPair10`. -/
theorem mkPair10_def (v w : Fin 3 → ZMod 2) (hvw : v ⬝ᵥ w = 0) :
    mkPair10 v w hvw =
      mkPair ⟨1, 0, v, w⟩ (by simpa [zmod2_add_self] using mk_isNontrivialIdempotent 1 hvw) := by
  rfl

/-- Every `IdempotentPair` equals `mkPair10` of its `equivOrthogonalVecPairs` coordinates. -/
theorem eq_mkPair_equiv (p : IdempotentPair) :
    p = mkPair10 (equivOrthogonalVecPairs p).1.1 (equivOrthogonalVecPairs p).1.2
      (equivOrthogonalVecPairs p).2 :=
  (equivOrthogonalVecPairs.symm_apply_apply p).symm

/-- Value of `equivOrthogonalVecPairs` on `mkPair10 v w hvw`. -/
theorem equivOrthogonalVecPairs_mkPair10 {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    (equivOrthogonalVecPairs (mkPair10 v w hvw)).1 = (v, w) := by
  simpa [mkPair10_def, zmod2_add_self] using equivOrthogonalVecPairs_mkPair 1 hvw

/-- Injectivity of `mkPair10` in `(v, w)`. -/
theorem mkPair10_inj {v₁ w₁ v₂ w₂ : Fin 3 → ZMod 2}
    {h₁ : v₁ ⬝ᵥ w₁ = 0} {h₂ : v₂ ⬝ᵥ w₂ = 0}
    (h : mkPair10 v₁ w₁ h₁ = mkPair10 v₂ w₂ h₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  have heq := congrArg (fun p ↦ (equivOrthogonalVecPairs p).1) h
  rw [equivOrthogonalVecPairs_mkPair10, equivOrthogonalVecPairs_mkPair10] at heq
  exact Prod.ext_iff.mp heq

/-- Decidable equality on complementary idempotent pairs inherited from
`equivOrthogonalVecPairs`. -/
noncomputable instance : DecidableEq IdempotentPair :=
  equivOrthogonalVecPairs.decidableEq

/-- Fintype instance on complementary idempotent pairs inherited from
`equivOrthogonalVecPairs`. -/
noncomputable instance : Fintype IdempotentPair :=
  Fintype.ofEquiv _ equivOrthogonalVecPairs.symm

/-- There are `36` complementary idempotent pairs. -/
theorem card_idempotentPair : Fintype.card IdempotentPair = 36 := by
  rw [Fintype.card_congr equivOrthogonalVecPairs, card_orthogonalVecPairs]

/-- The base complementary pair `{⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩}`. -/
noncomputable def baseIdempPair : IdempotentPair :=
  mkPair baseIdemp isNontrivialIdempotent_baseIdemp

/-- Definitional unfolding of `baseIdempPair`. -/
theorem baseIdempPair_def :
    baseIdempPair = mkPair baseIdemp isNontrivialIdempotent_baseIdemp := by
  rfl

/-- The `G₂(2)`-graph on the `36` complementary pairs of nontrivial idempotents: distinct pairs
`p ≠ q` are adjacent iff there exist `e ∈ p` and `f ∈ q` with `e * f = 0`. -/
def g2TwoGraph : SimpleGraph IdempotentPair where
  Adj p q := p ≠ q ∧ ∃ e ∈ p, ∃ f ∈ q, e * f = 0
  symm := ⟨by
    intro p q
    rintro ⟨hpq, e, hep, f, hfq, hef⟩
    have he := isNontrivialIdempotent_of_mem hep
    have hf := isNontrivialIdempotent_of_mem hfq
    have h1f : 1 + f ∈ q := by
      rw [eq_mkPair_of_mem hfq, mem_mkPair_iff]
      exact Or.inr rfl
    have h1e : 1 + e ∈ p := by
      rw [eq_mkPair_of_mem hep, mem_mkPair_iff]
      exact Or.inr rfl
    refine ⟨hpq.symm, 1 + f, h1f, 1 + e, h1e, ?_⟩
    rw [← one_add_eq_conj hf, ← one_add_eq_conj he, ← TauCeti.Octonion.conj_mul, hef,
      map_zero]⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `g2TwoGraph`. -/
theorem g2TwoGraph_def :
    g2TwoGraph.Adj = fun p q ↦ p ≠ q ∧ ∃ e ∈ p, ∃ f ∈ q, e * f = 0 := by
  rfl

/-- Adjacency characterization for `g2TwoGraph`. -/
@[simp]
theorem g2TwoGraph_adj (p q : IdempotentPair) :
    g2TwoGraph.Adj p q ↔ p ≠ q ∧ ∃ e ∈ p, ∃ f ∈ q, e * f = 0 := by
  rw [g2TwoGraph_def]

/-- Decidability of adjacency in `g2TwoGraph`. -/
noncomputable instance : DecidableRel g2TwoGraph.Adj :=
  Classical.decRel _

end Papers.arxiv_2601_12235

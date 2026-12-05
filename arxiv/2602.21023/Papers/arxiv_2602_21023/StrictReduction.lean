module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import Papers.arxiv_2602_21023.Defs

import Mathlib.Order.Prod.Lex.Basic

/-!
# Reduction from General Robinson Spaces to Strict Robinson Spaces

This module formalizes Section 5 (`\label{sec:strictrobinsonian}`, `Lemma 7`) of
`arXiv:2602.21023v1`: the strict-mapping construction `RobinsonSpace.strictMapping` on a finite
linearly ordered dissimilarity space `(S, ρ)` and the proof that it yields a strict Robinson space
preserving the chosen compatible order and pulling back every valid drawing (including real-tree
and caterpillar valid drawings) to the original space.

## Main declarations

- `RobinsonSpace.strictMapping`: ranks all strictly ordered pairs `(i, j)` (`i < j`)
  lexicographically by `(ρ i j, OrderDual.toDual i, j)` and extends symmetrically with `0` on the
  diagonal.
- `RobinsonSpace.strictMapping_self`, `RobinsonSpace.strictMapping_symm`,
  `RobinsonSpace.strictMapping_pos_of_ne`, `RobinsonSpace.strictMapping_mem_Icc`,
  `RobinsonSpace.isStrictDissimilarity_strictMapping`, `RobinsonSpace.strictMapping_lt_of_lt`:
  structural and strictness API for `strictMapping`.
- `RobinsonSpace.isRobinsonWithOrder_strictMapping`, `RobinsonSpace.isStrictRobinson_strictMapping`,
  `RobinsonSpace.ValidDrawing.of_strictMapping`,
  `RobinsonSpace.admitsRealTreeValidDrawing_of_strictMapping`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_strictMapping`,
  `RobinsonSpace.exists_strictRobinson_validDrawing_reduction`: compatibility preservation and
  valid-drawing transfer (`Lemma 7`).
- `RobinsonSpace.exists_compatibleOrder_not_preserved_strictMapping`: counterexample on `Fin 3`
  showing that an unrelated second compatible order of a tied Robinson space need not remain
  compatible after tie-breaking.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 5: strict-mapping construction and `Lemma 7`.

## Formalization Notes

- In `Lemma 7` (`\label{lema: relacion-dibujos-construccion}`, line 544 of `sn-article.tex`), the
  first bullet states that *every* compatible order for `(S, ρ)` is compatible for
  `(S, strictMapping ρ)`. This holds for the compatible order used to construct `strictMapping ρ`
  (formalized in `RobinsonSpace.isRobinsonWithOrder_strictMapping`), though a non-strict space
  with ties can admit a second compatible order broken by the tie-breaking rule
  (`RobinsonSpace.exists_compatibleOrder_not_preserved_strictMapping`).
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

private abbrev StrictPair (S : Type*) [LinearOrder S] : Type _ :=
  {p : S × S // p.1 < p.2}

section StrictPairKey

variable {S : Type*} [LinearOrder S]

private noncomputable def strictPairKey (ρ : S → S → ℝ) (p : StrictPair S) :
    ℝ ×ₗ (Sᵒᵈ ×ₗ S) :=
  toLex (ρ p.1.1 p.1.2, toLex (OrderDual.toDual p.1.1, p.1.2))

private lemma strictPairKey_injective (ρ : S → S → ℝ) :
    Function.Injective (strictPairKey ρ) := by
  intro p q hpq
  have hpq' := congrArg ofLex hpq
  have h12 := congrArg ofLex (congrArg Prod.snd hpq')
  ext
  · exact congrArg OrderDual.ofDual (congrArg Prod.fst h12)
  · exact congrArg Prod.snd h12

private lemma strictPairKey_lt_of_fst_lt {ρ : S → S → ℝ} {p q : StrictPair S}
    (h : ρ p.1.1 p.1.2 < ρ q.1.1 q.1.2) :
    strictPairKey ρ p < strictPairKey ρ q :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private lemma strictPairKey_lt_of_fst_le_of_left_gt {ρ : S → S → ℝ} {p q : StrictPair S}
    (hle : ρ p.1.1 p.1.2 ≤ ρ q.1.1 q.1.2) (hgt : q.1.1 < p.1.1) :
    strictPairKey ρ p < strictPairKey ρ q := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact strictPairKey_lt_of_fst_lt hlt
  · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, ?_⟩)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hgt)

private lemma strictPairKey_lt_of_fst_le_of_left_eq_of_right_lt {ρ : S → S → ℝ}
    {p q : StrictPair S} (hle : ρ p.1.1 p.1.2 ≤ ρ q.1.1 q.1.2) (hl : p.1.1 = q.1.1)
    (hr : p.1.2 < q.1.2) :
    strictPairKey ρ p < strictPairKey ρ q := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact strictPairKey_lt_of_fst_lt hlt
  · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, ?_⟩)
    refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨?_, hr⟩)
    exact congrArg OrderDual.toDual hl

end StrictPairKey

section StrictMapping

variable {S : Type*} [LinearOrder S] [Fintype S]

/-- The *strict mapping* of a dissimilarity `ρ` on a finite linear order `S`: each strictly
increasing pair `(i, j)` (`i < j`) is assigned its 1-based rank in the lexicographic order on
`(ρ i j, OrderDual.toDual i, j)`, extended symmetrically with `0` on the diagonal. -/
noncomputable def strictMapping (ρ : S → S → ℝ) (i j : S) : ℝ :=
  if i < j then
    ((Finset.univ.filter fun q : {p : S × S // p.1 < p.2} ↦
      toLex (ρ q.1.1 q.1.2, toLex (OrderDual.toDual q.1.1, q.1.2)) ≤
      toLex (ρ i j, toLex (OrderDual.toDual i, j))).card : ℝ)
  else if j < i then
    ((Finset.univ.filter fun q : {p : S × S // p.1 < p.2} ↦
      toLex (ρ q.1.1 q.1.2, toLex (OrderDual.toDual q.1.1, q.1.2)) ≤
      toLex (ρ j i, toLex (OrderDual.toDual j, i))).card : ℝ)
  else 0

/-- Definitional unfolding of `RobinsonSpace.strictMapping`. -/
theorem strictMapping_def (ρ : S → S → ℝ) (i j : S) :
    strictMapping ρ i j =
      if i < j then
        ((Finset.univ.filter fun q : {p : S × S // p.1 < p.2} ↦
          toLex (ρ q.1.1 q.1.2, toLex (OrderDual.toDual q.1.1, q.1.2)) ≤
          toLex (ρ i j, toLex (OrderDual.toDual i, j))).card : ℝ)
      else if j < i then
        ((Finset.univ.filter fun q : {p : S × S // p.1 < p.2} ↦
          toLex (ρ q.1.1 q.1.2, toLex (OrderDual.toDual q.1.1, q.1.2)) ≤
          toLex (ρ j i, toLex (OrderDual.toDual j, i))).card : ℝ)
      else 0 :=
  rfl

private noncomputable def strictRank (ρ : S → S → ℝ) (p : StrictPair S) : ℕ :=
  (Finset.univ.filter fun q : StrictPair S ↦ strictPairKey ρ q ≤ strictPairKey ρ p).card

private lemma strictMapping_of_lt (ρ : S → S → ℝ) {i j : S} (hij : i < j) :
    strictMapping ρ i j = (strictRank ρ ⟨(i, j), hij⟩ : ℝ) := by
  simp only [strictMapping, hij, ↓reduceIte, strictRank, strictPairKey]
  congr 2

private lemma strictMapping_of_gt (ρ : S → S → ℝ) {i j : S} (hji : j < i) :
    strictMapping ρ i j = (strictRank ρ ⟨(j, i), hji⟩ : ℝ) := by
  simp only [strictMapping, hji.not_gt, ↓reduceIte, hji, strictRank, strictPairKey]
  congr 2

private lemma strictRank_pos (ρ : S → S → ℝ) (p : StrictPair S) : 0 < strictRank ρ p := by
  rw [strictRank, Finset.card_pos]
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl⟩⟩

private lemma strictRank_lt_of_key_lt {ρ : S → S → ℝ} {p q : StrictPair S}
    (hpq : strictPairKey ρ p < strictPairKey ρ q) :
    strictRank ρ p < strictRank ρ q := by
  unfold strictRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, le_rfl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact hpq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.trans hpq.le

private lemma strictRank_ne_of_ne (ρ : S → S → ℝ) {p q : StrictPair S} (hpq : p ≠ q) :
    strictRank ρ p ≠ strictRank ρ q := by
  have hkey : strictPairKey ρ p ≠ strictPairKey ρ q := fun h ↦
    hpq (strictPairKey_injective ρ h)
  rcases lt_or_gt_of_ne hkey with h | h
  · exact (strictRank_lt_of_key_lt h).ne
  · exact (strictRank_lt_of_key_lt h).ne'

private lemma card_strictPair_eq :
    2 * Fintype.card (StrictPair S) = Fintype.card S * (Fintype.card S - 1) := by
  classical
  let A : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ p.1 < p.2
  let B : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ p.2 < p.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hpB
    exact lt_asymm hpA hpB
  have hunion : A ∪ B = (Finset.univ : Finset S).offDiag := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_iff_lt_or_gt]
  have hBA : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simpa only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] using hp
    · intro p _ q _ hpq
      exact Prod.swap_injective hpq
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simpa only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] using hp
  have hAcard : A.card = Fintype.card (StrictPair S) := (Fintype.card_subtype _).symm
  have hoff : (Finset.univ : Finset S).offDiag.card =
      Fintype.card S * (Fintype.card S - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  calc
    2 * Fintype.card (StrictPair S) = A.card + B.card := by rw [← hAcard, hBA, two_mul]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = (Finset.univ : Finset S).offDiag.card := by rw [hunion]
    _ = Fintype.card S * (Fintype.card S - 1) := hoff

@[simp, grind =]
theorem strictMapping_self (ρ : S → S → ℝ) (i : S) : strictMapping ρ i i = 0 := by
  simp [strictMapping]

/-- Symmetry of `RobinsonSpace.strictMapping`. -/
theorem strictMapping_symm (ρ : S → S → ℝ) (i j : S) :
    strictMapping ρ i j = strictMapping ρ j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [strictMapping_of_lt ρ hij, strictMapping_of_gt ρ hij]
  · rfl
  · rw [strictMapping_of_gt ρ hji, strictMapping_of_lt ρ hji]

/-- Nonnegativity of `RobinsonSpace.strictMapping`. -/
theorem strictMapping_nonneg (ρ : S → S → ℝ) (i j : S) : 0 ≤ strictMapping ρ i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [strictMapping_of_lt ρ hij]
    exact Nat.cast_nonneg _
  · rw [strictMapping_self]
  · rw [strictMapping_of_gt ρ hji]
    exact Nat.cast_nonneg _

/-- Distinct elements receive strictly positive values under `RobinsonSpace.strictMapping`. -/
theorem strictMapping_pos_of_ne (ρ : S → S → ℝ) {i j : S} (hij : i ≠ j) :
    0 < strictMapping ρ i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [strictMapping_of_lt ρ h]
    exact Nat.cast_pos.mpr (strictRank_pos ρ ⟨(i, j), h⟩)
  · rw [strictMapping_of_gt ρ h]
    exact Nat.cast_pos.mpr (strictRank_pos ρ ⟨(j, i), h⟩)

/-- Off-diagonal values of `RobinsonSpace.strictMapping` lie in `[1, n(n - 1) / 2]` where
`n = Fintype.card S`. -/
theorem strictMapping_mem_Icc (ρ : S → S → ℝ) {i j : S} (hij : i ≠ j) :
    strictMapping ρ i j ∈
      Set.Icc (1 : ℝ) ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) / 2) := by
  have hn : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard :
      (Fintype.card (StrictPair S) : ℝ) =
        (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) / 2 := by
    have h2 : (2 * Fintype.card (StrictPair S) : ℝ) =
        ((Fintype.card S * (Fintype.card S - 1) : ℕ) : ℝ) := by
      exact_mod_cast (card_strictPair_eq (S := S))
    rw [Nat.cast_mul, Nat.cast_sub hn] at h2
    push_cast at h2
    linarith
  have hbound : ∀ p : StrictPair S, (1 : ℝ) ≤ (strictRank ρ p : ℝ) ∧
      (strictRank ρ p : ℝ) ≤ (Fintype.card (StrictPair S) : ℝ) := by
    intro p
    refine ⟨?_, ?_⟩
    · exact_mod_cast strictRank_pos ρ p
    · exact_mod_cast (by
        exact (Finset.card_filter_le (Finset.univ : Finset (StrictPair S)) _).trans_eq
          Finset.card_univ)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [strictMapping_of_lt ρ h, ← hcard]
    exact hbound ⟨(i, j), h⟩
  · rw [strictMapping_of_gt ρ h, ← hcard]
    exact hbound ⟨(j, i), h⟩

/-- `RobinsonSpace.strictMapping ρ` is a strict dissimilarity for every `ρ`. -/
theorem isStrictDissimilarity_strictMapping (ρ : S → S → ℝ) :
    IsStrictDissimilarity (strictMapping ρ) := by
  have hdis : IsDissimilarity (strictMapping ρ) := by
    refine ⟨strictMapping_nonneg ρ, strictMapping_symm ρ, fun i j ↦ ?_⟩
    constructor
    · intro h0
      by_contra hne
      exact (strictMapping_pos_of_ne ρ hne).ne' h0
    · rintro rfl
      exact strictMapping_self ρ i
  refine isStrictDissimilarity_of_lt_pairwise_ne hdis fun x y u v hxy huv hne ↦ ?_
  rw [strictMapping_of_lt ρ hxy, strictMapping_of_lt ρ huv]
  refine Nat.cast_injective.ne (strictRank_ne_of_ne ρ ?_)
  intro heq
  apply hne
  have h1 := congrArg (fun p : StrictPair S ↦ p.1.1) heq
  have h2 := congrArg (fun p : StrictPair S ↦ p.1.2) heq
  exact Prod.ext h1 h2

/-- Under `IsDissimilarity ρ`, `strictMapping ρ` strictly preserves all dissimilarity inequalities
`ρ x y < ρ u v`. -/
theorem strictMapping_lt_of_lt {ρ : S → S → ℝ} (hρ : IsDissimilarity ρ)
    {x y u v : S} (hlt : ρ x y < ρ u v) :
    strictMapping ρ x y < strictMapping ρ u v := by
  have huv : u ≠ v := by
    rintro rfl
    rw [hρ.self u] at hlt
    exact (hρ.nonneg x y).not_gt hlt
  by_cases hxy : x = y
  · subst hxy
    rw [strictMapping_self]
    exact strictMapping_pos_of_ne ρ huv
  · rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;> rcases lt_or_gt_of_ne huv with huv' | hvu'
    · rw [strictMapping_of_lt ρ hxy', strictMapping_of_lt ρ huv']
      exact Nat.cast_lt.mpr (strictRank_lt_of_key_lt (strictPairKey_lt_of_fst_lt hlt))
    · rw [strictMapping_of_lt ρ hxy', strictMapping_of_gt ρ hvu']
      have hlt' : ρ x y < ρ v u := by simpa only [hρ.symm v u] using hlt
      exact Nat.cast_lt.mpr (strictRank_lt_of_key_lt (strictPairKey_lt_of_fst_lt hlt'))
    · rw [strictMapping_of_gt ρ hyx', strictMapping_of_lt ρ huv']
      have hlt' : ρ y x < ρ u v := by simpa only [hρ.symm y x] using hlt
      exact Nat.cast_lt.mpr (strictRank_lt_of_key_lt (strictPairKey_lt_of_fst_lt hlt'))
    · rw [strictMapping_of_gt ρ hyx', strictMapping_of_gt ρ hvu']
      have hlt' : ρ y x < ρ v u := by simpa only [hρ.symm y x, hρ.symm v u] using hlt
      exact Nat.cast_lt.mpr (strictRank_lt_of_key_lt (strictPairKey_lt_of_fst_lt hlt'))

/-- Compatibility of the linear order `(· < ·)` is preserved by `RobinsonSpace.strictMapping`. -/
theorem isRobinsonWithOrder_strictMapping {ρ : S → S → ℝ}
    (hR : IsRobinsonWithOrder ρ (· < ·)) :
    IsRobinsonWithOrder (strictMapping ρ) (· < ·) := by
  refine ⟨inferInstance, fun x y z hxy hyz ↦ ?_⟩
  have hxz : x < z := hxy.trans hyz
  have hmax : max (ρ x y) (ρ y z) ≤ ρ x z := hR.max_le hxy hyz
  have hle1 : ρ x y ≤ ρ x z := le_trans (le_max_left _ _) hmax
  have hle2 : ρ y z ≤ ρ x z := le_trans (le_max_right _ _) hmax
  rw [strictMapping_of_lt ρ hxy, strictMapping_of_lt ρ hyz, strictMapping_of_lt ρ hxz]
  have h1 : strictRank ρ ⟨(x, y), hxy⟩ < strictRank ρ ⟨(x, z), hxz⟩ :=
    strictRank_lt_of_key_lt (strictPairKey_lt_of_fst_le_of_left_eq_of_right_lt hle1 rfl hyz)
  have h2 : strictRank ρ ⟨(y, z), hyz⟩ < strictRank ρ ⟨(x, z), hxz⟩ :=
    strictRank_lt_of_key_lt (strictPairKey_lt_of_fst_le_of_left_gt hle2 hxy)
  exact max_le (Nat.cast_le.mpr h1.le) (Nat.cast_le.mpr h2.le)

/-- `RobinsonSpace.strictMapping ρ` defines a strict Robinson space whenever `ρ` is compatible
with `(· < ·)`. -/
theorem isStrictRobinson_strictMapping {ρ : S → S → ℝ}
    (hR : IsRobinsonWithOrder ρ (· < ·)) :
    IsStrictRobinson (strictMapping ρ) :=
  ⟨isStrictDissimilarity_strictMapping ρ, ⟨(· < ·), isRobinsonWithOrder_strictMapping hR⟩⟩

/-- Every valid drawing of the strict mapping `(S, strictMapping ρ)` is also a valid drawing of
`(S, ρ)`. -/
theorem ValidDrawing.of_strictMapping {X : Type*} [MetricSpace X] {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) {I : S → X} (hI : ValidDrawing (strictMapping ρ) I) :
    ValidDrawing ρ I :=
  ⟨hI.injective, fun _ _ _ h ↦ hI.dist_lt (strictMapping_lt_of_lt hρ h)⟩

/-- If `(S, strictMapping ρ)` admits a real-tree valid drawing, then so does `(S, ρ)`. -/
theorem admitsRealTreeValidDrawing_of_strictMapping {ρ : S → S → ℝ} (hρ : IsDissimilarity ρ)
    (h : AdmitsRealTreeValidDrawing (strictMapping ρ)) :
    AdmitsRealTreeValidDrawing ρ := by
  rcases h with ⟨T, instT, hT, I, hI⟩
  let _ := instT
  let _ := hT
  exact ⟨T, instT, hT, I, hI.of_strictMapping hρ⟩

/-- If `(S, strictMapping ρ)` admits a caterpillar valid drawing, then so does `(S, ρ)`. -/
theorem admitsCaterpillarValidDrawing_of_strictMapping {ρ : S → S → ℝ} (hρ : IsDissimilarity ρ)
    (h : AdmitsCaterpillarValidDrawing (strictMapping ρ)) :
    AdmitsCaterpillarValidDrawing ρ := by
  obtain ⟨V, instV, G, instLF, hG, w, hw, I, hI⟩ := h.exists_validDrawing
  exact AdmitsCaterpillarValidDrawing.of_validDrawing hG hw (hI.of_strictMapping hρ)

end StrictMapping

section Reduction

universe u

/-- For any finite Robinson space `(S, ρ)`, there exists a strict Robinson dissimilarity `ρ'` on
`S` sharing a compatible order with `ρ` such that every valid drawing (including real-tree and
caterpillar drawings) of `(S, ρ')` is also a valid drawing of `(S, ρ)`. -/
theorem exists_strictRobinson_validDrawing_reduction {S : Type u} [Finite S]
    {ρ : S → S → ℝ} (hR : IsRobinson ρ) :
    ∃ ρ' : S → S → ℝ, IsStrictRobinson ρ' ∧
      (∃ r : S → S → Prop, IsRobinsonWithOrder ρ r ∧ IsRobinsonWithOrder ρ' r) ∧
      (AdmitsRealTreeValidDrawing ρ' → AdmitsRealTreeValidDrawing ρ) ∧
      (AdmitsCaterpillarValidDrawing ρ' → AdmitsCaterpillarValidDrawing ρ) ∧
      (∀ {X : Type u} [MetricSpace X] {I : S → X}, ValidDrawing ρ' I → ValidDrawing ρ I) := by
  classical
  let _ := Fintype.ofFinite S
  rcases hR with ⟨hρ, r, hRr⟩
  let _ := hRr.isStrictTotalOrder
  let _ : LinearOrder S := linearOrderOfSTO r
  have hlt_iff : ∀ x y : S, x < y ↔ r x y := fun x y ↦ by
    rw [lt_iff_le_not_ge]
    change (x = y ∨ r x y) ∧ ¬ (y = x ∨ r y x) ↔ r x y
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · exact absurd (Or.inl rfl) h2
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, ?_⟩
      rintro (rfl | h2)
      · exact hRr.isStrictTotalOrder.irrefl _ h1
      · exact hRr.isStrictTotalOrder.irrefl _ (hRr.isStrictTotalOrder.trans _ _ _ h1 h2)
  have hR_lt : IsRobinsonWithOrder ρ (· < ·) :=
    ⟨inferInstance, fun x y z h1 h2 ↦ hRr.max_le ((hlt_iff x y).mp h1) ((hlt_iff y z).mp h2)⟩
  have hR'_lt : IsRobinsonWithOrder (strictMapping ρ) (· < ·) :=
    isRobinsonWithOrder_strictMapping hR_lt
  have hR'_r : IsRobinsonWithOrder (strictMapping ρ) r :=
    ⟨hRr.isStrictTotalOrder,
      fun x y z h1 h2 ↦ hR'_lt.max_le ((hlt_iff x y).mpr h1) ((hlt_iff y z).mpr h2)⟩
  refine ⟨strictMapping ρ, ⟨isStrictDissimilarity_strictMapping ρ, ⟨r, hR'_r⟩⟩,
    ⟨r, hRr, hR'_r⟩, admitsRealTreeValidDrawing_of_strictMapping hρ,
    admitsCaterpillarValidDrawing_of_strictMapping hρ, ?_⟩
  exact fun hI ↦ hI.of_strictMapping hρ

/-- **Counterexample to universal compatible-order preservation under strict mapping**: on
`Fin 3`, the constant-`1` off-diagonal dissimilarity `ρ₀` is compatible with both `(· < ·)` and
the order `0 <' 2 <' 1`, whereas `strictMapping ρ₀` (built along `(· < ·)`) breaks the tie in
favor of `strictMapping ρ₀ 0 1 < strictMapping ρ₀ 0 2` and is therefore not Robinson for
`0 <' 2 <' 1`. -/
theorem exists_compatibleOrder_not_preserved_strictMapping :
    ∃ (ρ : Fin 3 → Fin 3 → ℝ) (r₁ r₂ : Fin 3 → Fin 3 → Prop),
      IsDissimilarity ρ ∧
      IsRobinsonWithOrder ρ r₁ ∧
      IsRobinsonWithOrder ρ r₂ ∧
      ¬ IsRobinsonWithOrder (strictMapping ρ) r₂ := by
  let ρ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
  let idx : Fin 3 → ℕ := fun i ↦ if i = 0 then 0 else if i = 2 then 1 else 2
  let r₂ : Fin 3 → Fin 3 → Prop := fun i j ↦ idx i < idx j
  have hρ : IsDissimilarity ρ := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [ρ]
    · fin_cases i <;> fin_cases j <;> simp [ρ]
    · fin_cases i <;> fin_cases j <;> simp [ρ]
  have hr₁ : IsRobinsonWithOrder ρ (· < ·) := by
    refine ⟨inferInstance, fun x y z hxy hyz ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [ρ]
  have hr₂_sto : IsStrictTotalOrder (Fin 3) r₂ :=
    { trichotomous := fun a b h1 h2 ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [r₂, idx]
      irrefl := fun a h ↦ Nat.lt_irrefl _ h
      trans := fun a b c h1 h2 ↦ Nat.lt_trans h1 h2 }
  have hr₂ : IsRobinsonWithOrder ρ r₂ := by
    refine ⟨hr₂_sto, fun x y z hxy hyz ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [ρ, r₂, idx]
  refine ⟨ρ, (· < ·), r₂, hρ, hr₁, hr₂, fun hR₂ ↦ ?_⟩
  have h02 : r₂ 0 2 := by decide
  have h21 : r₂ 2 1 := by decide
  have hmax := hR₂.max_le h02 h21
  have hlt : strictMapping ρ 0 1 < strictMapping ρ 0 2 := by
    rw [strictMapping_of_lt ρ (by decide : (0 : Fin 3) < 1),
      strictMapping_of_lt ρ (by decide : (0 : Fin 3) < 2)]
    exact Nat.cast_lt.mpr (strictRank_lt_of_key_lt
      (strictPairKey_lt_of_fst_le_of_left_eq_of_right_lt (by simp [ρ]) rfl
        (by decide : (1 : Fin 3) < 2)))
  linarith [le_max_left (strictMapping ρ 0 2) (strictMapping ρ 2 1)]

end Reduction

end RobinsonSpace

end Papers.arxiv_2602_21023

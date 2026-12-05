module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Tactic.FinCases

/-!
# Multiset Permutations, Fixed Points, and Derangements

Formalization of the multiset permutation carrier, fixed points, derangements, and concrete
examples from Section 1 (together with the position set $\Gamma$ from Section 2) of Dudley Stark,
*Poisson approximations of the number of fixed points in random multiset permutations*
(`arXiv:2608.00710`).

## Main declarations

- **Canonical multiset position and permutation carriers**:
  - `Papers.arxiv_2608_00710.MultisetPos`,
    `Papers.arxiv_2608_00710.multisetPosEquivSigma`,
    `Papers.arxiv_2608_00710.multisetPosOrderIsoFin`: lexicographically ordered position set
    $\Gamma = \{(i, j) : i \in [k], j \in [a_i]\}$ and its order isomorphism onto
    `Fin (∑ i, a i)`.
  - `Papers.arxiv_2608_00710.MultisetPerm`,
    `Papers.arxiv_2608_00710.instMeasurableSpaceMultisetPerm`,
    `Papers.arxiv_2608_00710.instDiscreteMeasurableSpaceMultisetPerm`,
    `Papers.arxiv_2608_00710.multisetPermEquivFinFun`,
    `Papers.arxiv_2608_00710.canonicalSortedList`,
    `Papers.arxiv_2608_00710.canonicalMultiset`,
    `Papers.arxiv_2608_00710.multisetPermEquivListPerm`,
    `Papers.arxiv_2608_00710.card_multisetPerm`,
    `Papers.arxiv_2608_00710.card_multisetPerm_eq_countPerms`,
    `Papers.arxiv_2608_00710.multisetPermOnesEquivPerm`: canonical multiset permutations,
    discrete measurable structure, bridges to `Fin n → Fin k` and `List.Perm`, multinomial and
    `Multiset.countPerms` cardinality formulas, and equivalence with `Equiv.Perm (Fin n)` when all
    multiplicities equal `1`.
- **Fixed points and derangements**:
  - `Papers.arxiv_2608_00710.MultisetPerm.fixedPointFinset`,
    `Papers.arxiv_2608_00710.MultisetPerm.fixedPointCount`,
    `Papers.arxiv_2608_00710.MultisetPerm.isDerangement`,
    `Papers.arxiv_2608_00710.MultisetPerm.derangementsFinset`,
    `Papers.arxiv_2608_00710.MultisetPerm.derangementCount`,
    `Papers.arxiv_2608_00710.MultisetPerm.derangementCount_ones`: fixed-point sets, counts,
    derangements, and specialization to `numDerangements n`.
  - `Papers.arxiv_2608_00710.derangementCount_example_1_2_1`,
    `Papers.arxiv_2608_00710.fixedPointCount_example_3_2_1`: Section 1 concrete examples for
    `{1, 2^2, 3}` and `231121` on `{1^3, 2^2, 3^1}`.

## Source correspondence

- `multiset_fixed-f2.tex`:
  - Section 1 (`lines 243–296`) and Section 2 `\label{Gammadef}` (`line 330`).

## Formalization Notes

- Minor notational slips in the source TeX (`k(n)` on line 244 and `\sum_{i=1}^n a_i` for
  `\sum_{i=1}^k a_i` on line 260) are formalized in their intended mathematical form.
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open scoped BigOperators Finset

section MultisetPositions

/-- The canonical index set $\Gamma = \{(i, j) : i \in \mathrm{Fin}\ k,\ j \in \mathrm{Fin}\
(a\ i)\}$ labeling the positions of the weakly increasing multiset word. -/
structure MultisetPos {k : ℕ} (a : Fin k → ℕ) : Type where
  /-- Letter block index $i \in \mathrm{Fin}\ k$. -/
  fst : Fin k
  /-- Copy index $j \in \mathrm{Fin}\ (a\ i)$ within block $i$. -/
  snd : Fin (a fst)
  deriving DecidableEq

/-- Extensionality for `MultisetPos a`. -/
@[ext (iff := false)]
theorem MultisetPos.ext {k : ℕ} {a : Fin k → ℕ} {p q : MultisetPos a}
    (h1 : p.1 = q.1) (h2 : h1 ▸ p.2 = q.2) : p = q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Canonical equivalence between `MultisetPos a` and `(i : Fin k) × Fin (a i)`. -/
def multisetPosEquivSigma {k : ℕ} (a : Fin k → ℕ) :
    MultisetPos a ≃ (i : Fin k) × Fin (a i) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `multisetPosEquivSigma`. -/
@[simp]
theorem multisetPosEquivSigma_apply {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) :
    multisetPosEquivSigma a p = ⟨p.1, p.2⟩ :=
  rfl

/-- Evaluation of `(multisetPosEquivSigma a).symm`. -/
@[simp]
theorem multisetPosEquivSigma_symm_apply {k : ℕ} (a : Fin k → ℕ) (p : (i : Fin k) × Fin (a i)) :
    (multisetPosEquivSigma a).symm p = ⟨p.1, p.2⟩ :=
  rfl

instance instFintypeMultisetPos {k : ℕ} (a : Fin k → ℕ) : Fintype (MultisetPos a) :=
  Fintype.ofEquiv ((i : Fin k) × Fin (a i)) (multisetPosEquivSigma a).symm

/-- The cardinality of `MultisetPos a` equals $\sum_{i} a_i$. -/
@[simp]
theorem card_multisetPos {k : ℕ} (a : Fin k → ℕ) :
    Fintype.card (MultisetPos a) = ∑ i : Fin k, a i := by
  rw [Fintype.card_congr (multisetPosEquivSigma a), Fintype.card_sigma]
  simp

/-- Lexicographic `≤` relation on `MultisetPos a`. -/
def multisetPosLe {k : ℕ} {a : Fin k → ℕ} (p q : MultisetPos a) : Prop :=
  (p.1 : ℕ) < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) ≤ q.2)

/-- Lexicographic `<` relation on `MultisetPos a`. -/
def multisetPosLt {k : ℕ} {a : Fin k → ℕ} (p q : MultisetPos a) : Prop :=
  (p.1 : ℕ) < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < q.2)

instance instDecidableMultisetPosLe {k : ℕ} {a : Fin k → ℕ} (p q : MultisetPos a) :
    Decidable (multisetPosLe p q) :=
  inferInstanceAs <| Decidable ((p.1 : ℕ) < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) ≤ q.2))

instance instDecidableMultisetPosLt {k : ℕ} {a : Fin k → ℕ} (p q : MultisetPos a) :
    Decidable (multisetPosLt p q) :=
  inferInstanceAs <| Decidable ((p.1 : ℕ) < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < q.2))

instance instLEMultisetPos {k : ℕ} {a : Fin k → ℕ} : LE (MultisetPos a) where
  le := multisetPosLe

instance instLTMultisetPos {k : ℕ} {a : Fin k → ℕ} : LT (MultisetPos a) where
  lt := multisetPosLt

/-- Characterization of the lexicographic `≤` relation on `MultisetPos a`. -/
theorem multisetPos_le_iff {k : ℕ} {a : Fin k → ℕ} (p q : MultisetPos a) :
    p ≤ q ↔ (p.1 : ℕ) < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) ≤ q.2) :=
  Iff.rfl

/-- Characterization of the lexicographic `<` relation on `MultisetPos a`. -/
theorem multisetPos_lt_iff {k : ℕ} {a : Fin k → ℕ} (p q : MultisetPos a) :
    p < q ↔ (p.1 : ℕ) < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < q.2) :=
  Iff.rfl

instance instLinearOrderMultisetPos {k : ℕ} (a : Fin k → ℕ) : LinearOrder (MultisetPos a) where
  le_refl p := show (p.1 : ℕ) < p.1 ∨ (p.1 = p.1 ∧ (p.2 : ℕ) ≤ p.2) from Or.inr ⟨rfl, le_rfl⟩
  le_trans p q r hpq hqr := by
    rw [multisetPos_le_iff] at hpq hqr ⊢
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩
  lt_iff_le_not_ge p q := by
    rw [multisetPos_lt_iff, multisetPos_le_iff, multisetPos_le_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inl h, fun hqp ↦ by
          rcases hqp with h' | ⟨h1', _⟩
          · omega
          · rw [h1'] at h; exact lt_irrefl _ h⟩
      · exact ⟨Or.inr ⟨h1, h2.le⟩, fun hqp ↦ by
          rcases hqp with h' | ⟨_, h2'⟩
          · rw [h1] at h'; exact lt_irrefl _ h'
          · omega⟩
    · rintro ⟨hpq, hnqp⟩
      rcases hpq with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, lt_of_le_of_ne h2 fun heq ↦ hnqp ?_⟩
        exact Or.inr ⟨h1.symm, heq.ge⟩
  le_antisymm p q hpq hqp := by
    rw [multisetPos_le_iff] at hpq hqp
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
    · exact absurd (lt_trans h1 h3) (lt_irrefl _)
    · rw [h3] at h1; exact absurd h1 (lt_irrefl _)
    · rw [h1] at h3; exact absurd h3 (lt_irrefl _)
    · rcases p with ⟨i, j₁⟩
      rcases q with ⟨i', j₂⟩
      dsimp only at h1 h2 h4
      subst h1
      exact congrArg (MultisetPos.mk i) (Fin.ext (le_antisymm h2 h4))
  le_total p q := by
    rw [multisetPos_le_iff, multisetPos_le_iff]
    rcases lt_trichotomy (p.1 : ℕ) (q.1 : ℕ) with h | h | h
    · exact Or.inl (Or.inl h)
    · have h1 : p.1 = q.1 := Fin.ext h
      rcases le_total (p.2 : ℕ) (q.2 : ℕ) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := instDecidableMultisetPosLe
  toDecidableLT := instDecidableMultisetPosLt
  toDecidableEq := inferInstance

private lemma sum_fin_castLE_add_lt_sum_fin_castLE {k : ℕ} {a : Fin k → ℕ}
    {i₁ : Fin k} (j₁ : Fin (a i₁)) :
    ∀ {m : ℕ} (hm : m ≤ k), i₁.1 < m →
      ∑ r : Fin i₁.1, a (Fin.castLE i₁.2.le r) + (j₁ : ℕ) <
        ∑ r : Fin m, a (Fin.castLE hm r) := by
  intro m hm him
  induction m with
  | zero => exact absurd him (Nat.not_lt_zero _)
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hlt : i₁.1 < m
    · exact lt_of_lt_of_le (ih (Nat.le_of_succ_le hm) hlt) (Nat.le_add_right _ _)
    · have heq : i₁.1 = m := Nat.eq_of_lt_succ_of_not_lt him hlt
      subst heq
      have hj : (j₁ : ℕ) < a ⟨i₁.1, hm⟩ := j₁.2
      have hsum : ∑ r : Fin i₁.1, a (Fin.castLE i₁.2.le r) =
          ∑ r : Fin i₁.1, a (Fin.castLE hm (Fin.castSucc r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ rfl
      rw [hsum]
      exact Nat.add_lt_add_left hj _

/-- Canonical order isomorphism between `MultisetPos a` (ordered lexicographically) and
`Fin (∑ i, a i)`. -/
def multisetPosOrderIsoFin {k : ℕ} (a : Fin k → ℕ) :
    MultisetPos a ≃o Fin (∑ i : Fin k, a i) where
  toEquiv := (multisetPosEquivSigma a).trans finSigmaFinEquiv
  map_rel_iff' {p q} := by
    change (finSigmaFinEquiv ⟨p.1, p.2⟩ : ℕ) ≤ (finSigmaFinEquiv ⟨q.1, q.2⟩ : ℕ) ↔ p ≤ q
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, multisetPos_le_iff]
    dsimp only
    rcases lt_trichotomy (p.1 : ℕ) (q.1 : ℕ) with hpq | hpq | hqp
    · constructor
      · intro _; exact Or.inl hpq
      · intro _
        exact le_trans
          (le_of_lt (sum_fin_castLE_add_lt_sum_fin_castLE p.2 q.1.2.le hpq))
          (Nat.le_add_right _ _)
    · have h1 : p.1 = q.1 := Fin.ext hpq
      rcases p with ⟨i, j₁⟩
      rcases q with ⟨i', j₂⟩
      dsimp only at h1 hpq
      subst h1
      simp only [or_iff_right (lt_irrefl _), true_and, Nat.add_le_add_iff_left]
    · constructor
      · intro hle
        exfalso
        have hlt := sum_fin_castLE_add_lt_sum_fin_castLE q.2 p.1.2.le hqp
        omega
      · rintro (h | ⟨h1, _⟩)
        · omega
        · rw [h1] at hqp; exact absurd hqp (lt_irrefl _)

/-- Underlying equivalence of `multisetPosOrderIsoFin`. -/
theorem multisetPosOrderIsoFin_toEquiv {k : ℕ} (a : Fin k → ℕ) :
    (multisetPosOrderIsoFin a).toEquiv = (multisetPosEquivSigma a).trans finSigmaFinEquiv :=
  rfl

end MultisetPositions

section MultisetPermCarrier

/-- A multiset permutation of `{1^{a_1}, ..., k^{a_k}}` (0-indexed over `Fin k`), represented
as a map `MultisetPos a → Fin k` sending each position to a letter so that every letter `i`
occurs exactly `a i` times. -/
structure MultisetPerm {k : ℕ} (a : Fin k → ℕ) where
  /-- The letter placed at each position in `MultisetPos a`. -/
  toFun : MultisetPos a → Fin k
  /-- Every letter `i : Fin k` appears exactly `a i` times. -/
  card_filter_eq : ∀ i : Fin k, (Finset.univ.filter (fun p ↦ toFun p = i)).card = a i

instance instFunLikeMultisetPerm {k : ℕ} {a : Fin k → ℕ} :
    DFunLike (MultisetPerm a) (MultisetPos a) (fun _ ↦ Fin k) where
  coe := MultisetPerm.toFun
  coe_injective w₁ w₂ h := by
    cases w₁
    cases w₂
    congr

/-- Coercion of `MultisetPerm.mk f h` evaluates to `f`. -/
@[simp]
theorem MultisetPerm.coe_mk {k : ℕ} {a : Fin k → ℕ} (f : MultisetPos a → Fin k)
    (hf : ∀ i : Fin k, (Finset.univ.filter (fun p ↦ f p = i)).card = a i) :
    ((⟨f, hf⟩ : MultisetPerm a) : MultisetPos a → Fin k) = f :=
  rfl

/-- Extensionality for `MultisetPerm a`: two multiset permutations are equal iff they agree at
every position in `MultisetPos a`. -/
@[ext]
theorem MultisetPerm.ext {k : ℕ} {a : Fin k → ℕ} {w₁ w₂ : MultisetPerm a}
    (h : ∀ p : MultisetPos a, w₁ p = w₂ p) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

/-- Multiplicity condition in terms of function application `w p`. -/
@[simp]
theorem MultisetPerm.card_filter {k : ℕ} {a : Fin k → ℕ} (w : MultisetPerm a) (i : Fin k) :
    (Finset.univ.filter (fun p ↦ w p = i)).card = a i :=
  w.card_filter_eq i

/-- Canonical equivalence between `MultisetPerm a` and the subtype of multiplicity-preserving
functions `MultisetPos a → Fin k`. -/
def multisetPermEquivSubtype {k : ℕ} (a : Fin k → ℕ) :
    MultisetPerm a ≃
      {w : MultisetPos a → Fin k // ∀ i : Fin k, (Finset.univ.filter (fun p ↦ w p = i)).card = a i}
    where
  toFun w := ⟨w, w.card_filter_eq⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqMultisetPerm {k : ℕ} (a : Fin k → ℕ) : DecidableEq (MultisetPerm a) :=
  fun w₁ w₂ ↦ decidable_of_iff (∀ p : MultisetPos a, w₁ p = w₂ p) MultisetPerm.ext_iff.symm

instance instFintypeMultisetPerm {k : ℕ} (a : Fin k → ℕ) : Fintype (MultisetPerm a) :=
  Fintype.ofEquiv _ (multisetPermEquivSubtype a).symm

/-- The weakly increasing (original) multiset permutation sending `(i, j)` to `i`. -/
def MultisetPerm.original {k : ℕ} (a : Fin k → ℕ) : MultisetPerm a where
  toFun p := p.1
  card_filter_eq i := by
    let emb : Fin (a i) ↪ MultisetPos a :=
      ⟨fun j ↦ ⟨i, j⟩, fun j₁ j₂ h ↦ by
        cases h
        rfl⟩
    have heq : Finset.univ.filter (fun p : MultisetPos a ↦ p.1 = i) = Finset.univ.map emb := by
      ext ⟨i', j'⟩
      constructor
      · intro hp
        have hi' : i' = i := (Finset.mem_filter.mp hp).2
        subst hi'
        exact Finset.mem_map.mpr ⟨j', Finset.mem_univ _, rfl⟩
      · intro hp
        rcases Finset.mem_map.mp hp with ⟨j, _, hj⟩
        have hi' : i = i' := congrArg MultisetPos.fst hj
        subst hi'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Evaluation of `MultisetPerm.original a` at `p`. -/
@[simp]
theorem MultisetPerm.original_apply {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) :
    MultisetPerm.original a p = p.1 :=
  rfl

instance instNonemptyMultisetPerm {k : ℕ} (a : Fin k → ℕ) : Nonempty (MultisetPerm a) :=
  ⟨MultisetPerm.original a⟩

/-- Canonical discrete measurable space `⊤` on `MultisetPerm a`. -/
instance instMeasurableSpaceMultisetPerm {k : ℕ} (a : Fin k → ℕ) :
    MeasurableSpace (MultisetPerm a) :=
  ⊤

/-- `MultisetPerm a` is a discrete measurable space. -/
instance instDiscreteMeasurableSpaceMultisetPerm {k : ℕ} (a : Fin k → ℕ) :
    DiscreteMeasurableSpace (MultisetPerm a) :=
  ⟨fun _ ↦ trivial⟩

/-- Equivalence between `MultisetPerm a` and multiplicity-constrained words
`Fin (∑ i, a i) → Fin k`, obtained via `multisetPosOrderIsoFin a`. -/
def multisetPermEquivFinFun {k : ℕ} (a : Fin k → ℕ) :
    MultisetPerm a ≃
      {w : Fin (∑ i, a i) → Fin k //
        ∀ i : Fin k, (Finset.univ.filter (fun pos ↦ w pos = i)).card = a i} where
  toFun w :=
    ⟨fun pos ↦ w ((multisetPosOrderIsoFin a).symm pos), fun i ↦ by
      have heq :
          (Finset.univ.filter (fun pos : Fin (∑ j, a j) ↦
            w ((multisetPosOrderIsoFin a).symm pos) = i)) =
            (Finset.univ.filter (fun p : MultisetPos a ↦ w p = i)).map
              (multisetPosOrderIsoFin a).toEquiv.toEmbedding := by
        ext pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · intro hw
          exact ⟨(multisetPosOrderIsoFin a).symm pos, hw, by simp⟩
        · rintro ⟨p, hp, rfl⟩
          simpa using hp
      rw [heq, Finset.card_map]
      exact w.card_filter i⟩
  invFun w :=
    ⟨fun p ↦ w.1 (multisetPosOrderIsoFin a p), fun i ↦ by
      have heq :
          (Finset.univ.filter (fun p : MultisetPos a ↦ w.1 (multisetPosOrderIsoFin a p) = i)) =
            (Finset.univ.filter (fun pos : Fin (∑ j, a j) ↦ w.1 pos = i)).map
              (multisetPosOrderIsoFin a).toEquiv.symm.toEmbedding := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · intro hw
          exact ⟨multisetPosOrderIsoFin a p, hw, by simp⟩
        · rintro ⟨pos, hpos, rfl⟩
          simpa using hpos
      rw [heq, Finset.card_map]
      exact w.2 i⟩
  left_inv w := by
    ext p
    simp
  right_inv w := by
    ext pos
    simp

/-- Evaluation of `multisetPermEquivFinFun`. -/
@[simp]
theorem multisetPermEquivFinFun_apply {k : ℕ} (a : Fin k → ℕ) (w : MultisetPerm a)
    (pos : Fin (∑ i, a i)) :
    (multisetPermEquivFinFun a w).1 pos = w ((multisetPosOrderIsoFin a).symm pos) :=
  rfl

/-- Evaluation of `(multisetPermEquivFinFun a).symm`. -/
@[simp]
theorem multisetPermEquivFinFun_symm_apply {k : ℕ} (a : Fin k → ℕ)
    (w : {w : Fin (∑ i, a i) → Fin k //
      ∀ i : Fin k, (Finset.univ.filter (fun pos ↦ w pos = i)).card = a i})
    (p : MultisetPos a) :
    (multisetPermEquivFinFun a).symm w p = w.1 (multisetPosOrderIsoFin a p) :=
  rfl

/-- The canonical weakly increasing list associated to multiplicity tuple `a : Fin k → ℕ`. -/
def canonicalSortedList {k : ℕ} (a : Fin k → ℕ) : List (Fin k) :=
  List.ofFn (fun pos : Fin (∑ i, a i) ↦ ((multisetPosOrderIsoFin a).symm pos).1)

/-- Definitional unfolding of `canonicalSortedList`. -/
theorem canonicalSortedList_def {k : ℕ} (a : Fin k → ℕ) :
    canonicalSortedList a =
      List.ofFn (fun pos : Fin (∑ i, a i) ↦ ((multisetPosOrderIsoFin a).symm pos).1) :=
  rfl

/-- Length of `canonicalSortedList a`. -/
@[simp]
theorem length_canonicalSortedList {k : ℕ} (a : Fin k → ℕ) :
    (canonicalSortedList a).length = ∑ i, a i := by
  simp [canonicalSortedList_def]

/-- `canonicalSortedList a` is weakly increasing (`Pairwise (· ≤ ·)`). -/
theorem canonicalSortedList_pairwise_le {k : ℕ} (a : Fin k → ℕ) :
    (canonicalSortedList a).Pairwise (· ≤ ·) := by
  rw [canonicalSortedList_def, List.pairwise_ofFn]
  intro i j hij
  have hlt : (multisetPosOrderIsoFin a).symm i < (multisetPosOrderIsoFin a).symm j :=
    (multisetPosOrderIsoFin a).symm.strictMono hij
  rcases (multisetPos_lt_iff _ _).mp hlt with h | ⟨h1, _⟩
  · exact le_of_lt h
  · exact le_of_eq h1

private lemma count_ofFn_eq_card_filter {m k : ℕ} (f : Fin m → Fin k) (i : Fin k) :
    (List.ofFn f).count i = (Finset.univ.filter (fun pos : Fin m ↦ f pos = i)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    by_cases h0 : f 0 = i
    · rw [ite_eq_left h0, beq_iff_eq.mpr h0]
      simp [add_comm]
    · rw [ite_eq_right h0, beq_false_of_ne h0]
      simp

/-- Multiplicity of each letter `i : Fin k` in `canonicalSortedList a` equals `a i`. -/
@[simp]
theorem count_canonicalSortedList {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    (canonicalSortedList a).count i = a i := by
  rw [canonicalSortedList_def, count_ofFn_eq_card_filter]
  have heq :
      (Finset.univ.filter (fun pos : Fin (∑ j, a j) ↦
          ((multisetPosOrderIsoFin a).symm pos).1 = i)) =
        (Finset.univ.filter (fun p : MultisetPos a ↦ p.1 = i)).map
          (multisetPosOrderIsoFin a).toEquiv.toEmbedding := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hp
      exact ⟨(multisetPosOrderIsoFin a).symm pos, hp, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
  rw [heq, Finset.card_map]
  exact (MultisetPerm.original a).card_filter i

/-- The canonical multiset `{1^{a_1}, ..., k^{a_k}}` over `Fin k`. -/
def canonicalMultiset {k : ℕ} (a : Fin k → ℕ) : Multiset (Fin k) :=
  (canonicalSortedList a : Multiset (Fin k))

/-- Definitional unfolding of `Papers.arxiv_2608_00710.canonicalMultiset`. -/
theorem canonicalMultiset_def {k : ℕ} (a : Fin k → ℕ) :
    canonicalMultiset a = (canonicalSortedList a : Multiset (Fin k)) := rfl

/-- Multiplicity of `i : Fin k` in `canonicalMultiset a` equals `a i`. -/
@[simp]
theorem count_canonicalMultiset {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    (canonicalMultiset a).count i = a i := by
  rw [canonicalMultiset, Multiset.coe_count, count_canonicalSortedList]

/-- The number of list permutations of `canonicalMultiset a` equals
`Nat.multinomial Finset.univ a`. -/
theorem countPerms_canonicalMultiset {k : ℕ} (a : Fin k → ℕ) :
    (canonicalMultiset a).countPerms = Nat.multinomial Finset.univ a := by
  rw [Multiset.countPerms, ← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  refine Nat.multinomial_congr fun i _ ↦ ?_
  rw [Multiset.toFinsupp_apply, count_canonicalMultiset]

/-- Equivalence between `MultisetPerm a` and list permutations
`{l : List (Fin k) // l.Perm (canonicalSortedList a)}`. -/
def multisetPermEquivListPerm {k : ℕ} (a : Fin k → ℕ) :
    MultisetPerm a ≃ {l : List (Fin k) // l.Perm (canonicalSortedList a)} where
  toFun w :=
    ⟨List.ofFn (fun pos : Fin (∑ i, a i) ↦ w ((multisetPosOrderIsoFin a).symm pos)), by
      rw [List.perm_iff_count]
      intro i
      rw [count_ofFn_eq_card_filter, count_canonicalSortedList]
      exact (multisetPermEquivFinFun a w).2 i⟩
  invFun l :=
    have hlen : l.1.length = ∑ j, a j := l.2.length_eq.trans (length_canonicalSortedList a)
    (multisetPermEquivFinFun a).symm
      ⟨fun pos ↦ l.1[pos.1]'(lt_of_lt_of_eq pos.2 hlen.symm), fun i ↦ by
        have hperm := List.perm_iff_count.mp l.2 i
        rw [count_canonicalSortedList] at hperm
        have hlist : List.ofFn (fun pos : Fin (∑ j, a j) ↦
            l.1[pos.1]'(lt_of_lt_of_eq pos.2 hlen.symm)) = l.1 := by
          refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ ?_
          simp
        rw [← count_ofFn_eq_card_filter, hlist, hperm]⟩
  left_inv w := by
    apply (multisetPermEquivFinFun a).injective
    rw [Equiv.apply_symm_apply]
    ext pos
    dsimp only
    rw [List.getElem_ofFn]
    rfl
  right_inv l := by
    ext1
    have hlen : l.1.length = ∑ j, a j := l.2.length_eq.trans (length_canonicalSortedList a)
    refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ ?_
    simp

/-- Evaluation of `(multisetPermEquivListPerm a w).1` as a list. -/
@[simp]
theorem multisetPermEquivListPerm_apply_coe {k : ℕ} (a : Fin k → ℕ) (w : MultisetPerm a) :
    (multisetPermEquivListPerm a w).1 =
      List.ofFn (fun pos : Fin (∑ i, a i) ↦ w ((multisetPosOrderIsoFin a).symm pos)) :=
  rfl

private noncomputable def complFinEquiv {n r : ℕ} (S : Finset (Fin n)) (h : S.card + r = n) :
    {pos : Fin n // pos ∉ S} ≃ Fin r :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_of_subtype Sᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl, Fintype.card_fin]
    omega)

private lemma complFinEquiv_heq {n r : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    (h₁ : S₁.card + r = n) (h₂ : S₂.card + r = n) (pos : Fin r) :
    ((complFinEquiv S₁ h₁).symm pos : Fin n) = ((complFinEquiv S₂ h₂).symm pos : Fin n) := by
  subst hS
  rfl

private noncomputable def finFunRestrictEquivProd {k : ℕ} (a : Fin (k + 1) → ℕ) :
    {w : Fin (∑ i, a i) → Fin (k + 1) //
      ∀ i, (Finset.univ.filter (fun pos ↦ w pos = i)).card = a i} ≃
      (Finset.powersetCard (a 0) (Finset.univ : Finset (Fin (∑ i, a i)))) ×
        {w' : Fin (∑ i : Fin k, a i.succ) → Fin k //
          ∀ i : Fin k, (Finset.univ.filter (fun pos ↦ w' pos = i)).card = a i.succ} :=
  { toFun := fun w ↦
      let S : Finset (Fin (∑ i, a i)) := Finset.univ.filter (fun pos ↦ w.1 pos = 0)
      have hScard : S.card = a 0 := w.2 0
      have hSmem : S ∈ Finset.powersetCard (a 0) Finset.univ :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      have hsum : S.card + ∑ i : Fin k, a i.succ = ∑ i, a i := by
        rw [hScard, Fin.sum_univ_succ]
      let eCompl := complFinEquiv S hsum
      let w' : Fin (∑ i : Fin k, a i.succ) → Fin k := fun pos ↦
        (w.1 (eCompl.symm pos).1).pred (fun h0 ↦ by
          have hmem : (eCompl.symm pos).1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          exact (eCompl.symm pos).2 hmem)
      ⟨⟨S, hSmem⟩, ⟨w', fun i ↦ by
        have heq :
            Fintype.card {pos : Fin (∑ j : Fin k, a j.succ) // w' pos = i} =
              Fintype.card {pos : Fin (∑ j, a j) // w.1 pos = i.succ} := by
          refine Fintype.card_congr ?_
          refine
            { toFun := fun pos ↦ ⟨(eCompl.symm pos.1).1, by
                have hpred : (w.1 (eCompl.symm pos.1).1).pred _ = i := pos.2
                simpa using congrArg Fin.succ hpred⟩
              invFun := fun pos ↦
                have hnot : pos.1 ∉ S := fun hmem ↦
                  Fin.succ_ne_zero i (pos.2.symm.trans (Finset.mem_filter.mp hmem).2)
                ⟨eCompl ⟨pos.1, hnot⟩, by
                  have hcoe : (eCompl.symm (eCompl ⟨pos.1, hnot⟩)).1 = pos.1 := by simp
                  apply Fin.succ_injective
                  have hw := pos.2
                  simp [w', hw]⟩
              left_inv := fun pos ↦ by ext; simp
              right_inv := fun pos ↦ by ext; simp }
        rw [← Fintype.card_subtype, heq, Fintype.card_subtype]
        exact w.2 i.succ⟩⟩
    invFun := fun p ↦
      let S := p.1.1
      have hScard : S.card = a 0 := (Finset.mem_powersetCard.mp p.1.2).2
      have hsum : S.card + ∑ i : Fin k, a i.succ = ∑ i, a i := by
        rw [hScard, Fin.sum_univ_succ]
      let eCompl := complFinEquiv S hsum
      let w : Fin (∑ i, a i) → Fin (k + 1) := fun pos ↦
        if h : pos ∈ S then 0 else (p.2.1 (eCompl ⟨pos, h⟩)).succ
      ⟨w, fun i ↦ by
        induction i using Fin.cases with
        | zero =>
          have heq : Finset.univ.filter (fun pos ↦ w pos = 0) = S := by
            ext pos
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
            split_ifs with h
            · simp [h]
            · simp [h, Fin.succ_ne_zero]
          rw [heq, hScard]
        | succ i =>
          have heq :
              Fintype.card {pos : Fin (∑ j, a j) // w pos = i.succ} =
                Fintype.card {pos : Fin (∑ j : Fin k, a j.succ) // p.2.1 pos = i} := by
            refine Fintype.card_congr ?_
            refine
              { toFun := fun pos ↦
                  have hnmem : pos.1 ∉ S := fun hmem ↦ by
                    have h0 : w pos.1 = 0 := by simp [w, dite_eq_left hmem]
                    exact Fin.succ_ne_zero i (pos.2.symm.trans h0)
                  ⟨eCompl ⟨pos.1, hnmem⟩, by
                    have hw := pos.2
                    dsimp only [w] at hw
                    rw [dite_eq_right hnmem] at hw
                    exact Fin.succ_injective _ hw⟩
                invFun := fun pos ↦ ⟨(eCompl.symm pos.1).1, by
                  dsimp only [w]
                  rw [dite_eq_right (eCompl.symm pos.1).2]
                  simp [pos.2]⟩
                left_inv := fun pos ↦ by ext; simp
                right_inv := fun pos ↦ by ext; simp }
          rw [← Fintype.card_subtype, heq, Fintype.card_subtype]
          exact p.2.2 i⟩
    left_inv := fun w ↦ by
      ext pos
      dsimp only
      split_ifs with h
      · exact congrArg Fin.val ((Finset.mem_filter.mp h).2).symm
      · simp
    right_inv := fun p ↦ by
      rcases p with ⟨⟨S, hS⟩, ⟨w', hw'⟩⟩
      have hScard : S.card = a 0 := (Finset.mem_powersetCard.mp hS).2
      have hsum : S.card + ∑ i : Fin k, a i.succ = ∑ i, a i := by
        rw [hScard, Fin.sum_univ_succ]
      let w0 : Fin (∑ i, a i) → Fin (k + 1) := fun pos ↦
        if h : pos ∈ S then 0 else (w' (complFinEquiv S hsum ⟨pos, h⟩)).succ
      have hSeq : Finset.univ.filter (fun pos ↦ w0 pos = 0) = S := by
        ext pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w0]
        split_ifs with h
        · simp [h]
        · simp [h, Fin.succ_ne_zero]
      have hsum' : (Finset.univ.filter (fun pos ↦ w0 pos = 0)).card + ∑ i : Fin k, a i.succ =
          ∑ i, a i := by
        rw [hSeq, hsum]
      refine Prod.ext (Subtype.ext hSeq) (Subtype.ext (funext fun pos ↦ ?_))
      dsimp only
      have hpos_val :
          ((complFinEquiv (Finset.univ.filter (fun pos ↦ w0 pos = 0)) hsum').symm pos :
            Fin (∑ i, a i)) =
          ((complFinEquiv S hsum).symm pos : Fin (∑ i, a i)) :=
        complFinEquiv_heq hSeq hsum' hsum pos
      have hnmem : ((complFinEquiv S hsum).symm pos : Fin (∑ i, a i)) ∉ S :=
        ((complFinEquiv S hsum).symm pos).2
      apply Fin.succ_injective
      change ((w0 ((complFinEquiv _ hsum').symm pos).1).pred _).succ = (w' pos).succ
      rw [Fin.succ_pred, hpos_val]
      dsimp only [w0]
      rw [dite_eq_right hnmem]
      simp }

/-- The number of multiset permutations of `{1^{a_1}, ..., k^{a_k}}` equals the multinomial
coefficient $\binom{\sum a_i}{a_1, \dots, a_k}$. -/
theorem card_multisetPerm {k : ℕ} (a : Fin k → ℕ) :
    Fintype.card (MultisetPerm a) = Nat.multinomial Finset.univ a := by
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
    rw [huniv, Nat.multinomial_empty]
    have huniq : Unique (MultisetPerm a) :=
      { default := MultisetPerm.original a
        uniq := fun w ↦ by
          ext p
          exact p.1.elim0 }
    exact Fintype.card_unique
  | succ k ih =>
    rw [Fintype.card_congr (multisetPermEquivFinFun a),
      Fintype.card_congr (finFunRestrictEquivProd a), Fintype.card_prod,
      ← Fintype.card_congr (multisetPermEquivFinFun (fun i : Fin k ↦ a i.succ)), ih]
    simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hfin : (Finset.univ : Finset (Fin (k + 1))) =
        Finset.cons 0 (Finset.univ.map (Fin.succEmb k)) (by simp) := by
      ext x
      cases x using Fin.cases <;> simp
    rw [hfin, Nat.multinomial_cons, Finset.sum_cons, Finset.sum_map]
    have hmult : Nat.multinomial (Finset.map (Fin.succEmb k) Finset.univ) a =
        Nat.multinomial Finset.univ (fun i : Fin k ↦ a i.succ) := by
      rw [Nat.multinomial, Nat.multinomial, Finset.sum_map, Finset.prod_map]
      rfl
    simp only [Fin.coe_succEmb, hmult]

/-- The number of multiset permutations `MultisetPerm a` equals
`(canonicalMultiset a).countPerms`. -/
theorem card_multisetPerm_eq_countPerms {k : ℕ} (a : Fin k → ℕ) :
    Fintype.card (MultisetPerm a) = (canonicalMultiset a).countPerms := by
  rw [card_multisetPerm, countPerms_canonicalMultiset]

/-- Canonical equivalence between multiset permutations of `{1^1, ..., n^1}` and ordinary
permutations `Equiv.Perm (Fin n)`. -/
noncomputable def multisetPermOnesEquivPerm (n : ℕ) :
    MultisetPerm (fun _ : Fin n ↦ 1) ≃ Equiv.Perm (Fin n) where
  toFun w :=
    let f : Fin n → Fin n := fun i ↦ w ⟨i, 0⟩
    have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hcard := w.card_filter (f i₁)
      have hmem1 : (⟨i₁, 0⟩ : MultisetPos (fun _ : Fin n ↦ 1)) ∈
          Finset.univ.filter (fun p ↦ w p = f i₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmem2 : (⟨i₂, 0⟩ : MultisetPos (fun _ : Fin n ↦ 1)) ∈
          Finset.univ.filter (fun p ↦ w p = f i₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩
      have heq := Finset.card_le_one.mp (by rw [hcard]) _ hmem1 _ hmem2
      exact congrArg MultisetPos.fst heq
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  invFun σ :=
    { toFun := fun p ↦ σ p.1
      card_filter_eq := fun j ↦ by
        let target : MultisetPos (fun _ : Fin n ↦ 1) := ⟨σ.symm j, 0⟩
        have heq :
            Finset.univ.filter (fun p : MultisetPos (fun _ : Fin n ↦ 1) ↦ σ p.1 = j) =
              {target} := by
          ext ⟨i, r⟩
          have hr : r = 0 := Fin.eq_zero r
          subst hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, target]
          constructor
          · intro h
            have hi : i = σ.symm j := σ.injective (by simpa using h)
            subst hi
            rfl
          · intro h
            have hi : i = σ.symm j := congrArg MultisetPos.fst h
            simp [hi]
        rw [heq, Finset.card_singleton] }
  left_inv w := by
    ext ⟨i, r⟩
    have hr : r = 0 := Fin.eq_zero r
    subst hr
    rfl
  right_inv σ := by
    ext i
    rfl

/-- Evaluation of `multisetPermOnesEquivPerm`. -/
@[simp]
theorem multisetPermOnesEquivPerm_apply {n : ℕ} (w : MultisetPerm (fun _ : Fin n ↦ 1))
    (i : Fin n) :
    multisetPermOnesEquivPerm n w i = w ⟨i, 0⟩ :=
  rfl

/-- Evaluation of `(multisetPermOnesEquivPerm n).symm`. -/
@[simp]
theorem multisetPermOnesEquivPerm_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : MultisetPos (fun _ : Fin n ↦ 1)) :
    (multisetPermOnesEquivPerm n).symm σ p = σ p.1 :=
  rfl

end MultisetPermCarrier

namespace MultisetPerm

section FixedPointsAndDerangements

variable {k : ℕ} {a : Fin k → ℕ}

/-- The finite set of fixed-point positions `{p ∈ MultisetPos a | w p = p.1}` of a multiset
permutation `w : MultisetPerm a`. -/
def fixedPointFinset (w : MultisetPerm a) : Finset (MultisetPos a) :=
  Finset.univ.filter (fun p ↦ w p = p.1)

/-- Definitional unfolding of `MultisetPerm.fixedPointFinset`. -/
theorem fixedPointFinset_def (w : MultisetPerm a) :
    w.fixedPointFinset = Finset.univ.filter (fun p ↦ w p = p.1) :=
  rfl

/-- A position `p : MultisetPos a` belongs to `w.fixedPointFinset` iff `w p = p.1`. -/
@[simp, grind =]
theorem mem_fixedPointFinset_iff {w : MultisetPerm a} {p : MultisetPos a} :
    p ∈ w.fixedPointFinset ↔ w p = p.1 := by
  simp [fixedPointFinset_def]

/-- The number of fixed points of `w : MultisetPerm a`. -/
def fixedPointCount (w : MultisetPerm a) : ℕ :=
  w.fixedPointFinset.card

/-- Definitional unfolding of `MultisetPerm.fixedPointCount`. -/
theorem fixedPointCount_def (w : MultisetPerm a) :
    w.fixedPointCount = w.fixedPointFinset.card :=
  rfl

/-- `w.fixedPointCount` equals the cardinality of `{p : MultisetPos a | w p = p.1}`. -/
theorem fixedPointCount_eq_card_filter (w : MultisetPerm a) :
    w.fixedPointCount = (Finset.univ.filter (fun p : MultisetPos a ↦ w p = p.1)).card :=
  rfl

/-- A multiset permutation `w : MultisetPerm a` is a derangement if it has no fixed points. -/
def isDerangement (w : MultisetPerm a) : Prop :=
  w.fixedPointCount = 0

/-- Definitional unfolding of `MultisetPerm.isDerangement`. -/
theorem isDerangement_def (w : MultisetPerm a) :
    w.isDerangement ↔ w.fixedPointCount = 0 :=
  Iff.rfl

instance instDecidablePredIsDerangement (a : Fin k → ℕ) :
    DecidablePred (@isDerangement k a) :=
  fun w ↦ inferInstanceAs <| Decidable (w.fixedPointCount = 0)

/-- `w` is a derangement iff its fixed-point finset is empty. -/
theorem isDerangement_iff_fixedPointFinset_eq_empty {w : MultisetPerm a} :
    w.isDerangement ↔ w.fixedPointFinset = ∅ := by
  rw [isDerangement_def, fixedPointCount_def, Finset.card_eq_zero]

/-- `w` is a derangement iff `w p ≠ p.1` for every position `p : MultisetPos a`. -/
theorem isDerangement_iff_forall_ne {w : MultisetPerm a} :
    w.isDerangement ↔ ∀ p : MultisetPos a, w p ≠ p.1 := by
  rw [isDerangement_iff_fixedPointFinset_eq_empty, Finset.eq_empty_iff_forall_notMem]
  simp [mem_fixedPointFinset_iff]

variable (a) in
/-- The finite set of all derangements of `MultisetPerm a`. -/
def derangementsFinset : Finset (MultisetPerm a) :=
  Finset.univ.filter isDerangement

variable (a) in
/-- Definitional unfolding of `MultisetPerm.derangementsFinset`. -/
theorem derangementsFinset_def :
    derangementsFinset a = Finset.univ.filter isDerangement :=
  rfl

/-- Membership in `derangementsFinset a` is equivalent to `isDerangement`. -/
@[simp, grind =]
theorem mem_derangementsFinset_iff {w : MultisetPerm a} :
    w ∈ derangementsFinset a ↔ w.isDerangement := by
  simp [derangementsFinset_def]

variable (a) in
/-- The number $D(\mathbf{a})$ of derangements of the multiset $\{1^{a_1}, \dots, k^{a_k}\}$. -/
def derangementCount : ℕ :=
  (derangementsFinset a).card

/-- Definitional unfolding of `MultisetPerm.derangementCount`. -/
theorem derangementCount_def (a : Fin k → ℕ) :
    derangementCount a = (derangementsFinset a).card :=
  rfl

/-- `multisetPermOnesEquivPerm n` preserves `fixedPointCount`. -/
@[simp]
theorem fixedPointCount_multisetPermOnesEquivPerm (n : ℕ)
    (w : MultisetPerm (fun _ : Fin n ↦ 1)) :
    (multisetPermOnesEquivPerm n w).fixedPointCount = w.fixedPointCount := by
  rw [fixedPointCount_def, Equiv.Perm.fixedPointCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun i ↦ ⟨⟨i.1, 0⟩, by
        rw [mem_fixedPointFinset_iff]
        have hi := Equiv.Perm.mem_fixedPointFinset_iff.mp i.2
        rw [multisetPermOnesEquivPerm_apply] at hi
        exact hi⟩
      invFun := fun p ↦ ⟨p.1.1, by
        have hp : w p.1 = p.1.1 := mem_fixedPointFinset_iff.mp p.2
        have hr : p.1.2 = 0 := Fin.eq_zero p.1.2
        have hp' : w ⟨p.1.1, 0⟩ = p.1.1 := by
          convert hp using 2
          exact MultisetPos.ext rfl (by simp [hr])
        rw [Equiv.Perm.mem_fixedPointFinset_iff, multisetPermOnesEquivPerm_apply]
        exact hp'⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun ⟨⟨i, r⟩, hp⟩ ↦ by
        have hr : r = 0 := Fin.eq_zero r
        subst hr
        rfl }

/-- `multisetPermOnesEquivPerm n` preserves derangements. -/
theorem isDerangement_iff_mem_derangements (n : ℕ)
    (w : MultisetPerm (fun _ : Fin n ↦ 1)) :
    w.isDerangement ↔ multisetPermOnesEquivPerm n w ∈ derangements (Fin n) := by
  rw [isDerangement_def, Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero,
    fixedPointCount_multisetPermOnesEquivPerm]

/-- For $a = (1, \dots, 1)$ on `Fin n`, `derangementCount` equals `numDerangements n`. -/
@[simp]
theorem derangementCount_ones (n : ℕ) :
    derangementCount (fun _ : Fin n ↦ 1) = numDerangements n := by
  rw [derangementCount_def, ← Equiv.Perm.card_toFinset_derangements_fin n, ← Fintype.card_coe,
    ← Fintype.card_coe]
  refine Fintype.card_congr <|
    Equiv.subtypeEquiv (multisetPermOnesEquivPerm n) fun w ↦ by
      simp [isDerangement_iff_mem_derangements]

end FixedPointsAndDerangements

end MultisetPerm

section SectionOneExamples

private lemma multisetPos_1_2_1_vals (pos : Fin 4) :
    ((multisetPosOrderIsoFin ![1, 2, 1]).symm
      (Fin.cast (by decide : 4 = ∑ i, (![1, 2, 1] : Fin 3 → ℕ) i) pos)).1 =
      (![0, 1, 1, 2] : Fin 4 → Fin 3) pos := by
  fin_cases pos <;> decide

private lemma multisetPos_3_2_1_vals (pos : Fin 6) :
    ((multisetPosOrderIsoFin ![3, 2, 1]).symm
      (Fin.cast (by decide : 6 = ∑ i, (![3, 2, 1] : Fin 3 → ℕ) i) pos)).1 =
      (![0, 0, 0, 1, 1, 2] : Fin 6 → Fin 3) pos := by
  fin_cases pos <;> decide

/-- Section 1 example (lines 261–262): the multiset $\{1, 2^2, 3\}$ (`a = ![1, 2, 1]`) has
exactly `2` derangements, corresponding to `[1, 0, 2, 1]` and `[1, 2, 0, 1]` (i.e. `2132` and
`2312` in 1-based notation). -/
theorem derangementCount_example_1_2_1 :
    MultisetPerm.derangementCount (![1, 2, 1] : Fin 3 → ℕ) = 2 ∧
      ∀ w : MultisetPerm (![1, 2, 1] : Fin 3 → ℕ),
        w.isDerangement ↔
          (multisetPermEquivListPerm _ w).1 = [1, 0, 2, 1] ∨
            (multisetPermEquivListPerm _ w).1 = [1, 2, 0, 1] := by
  have hsum : ∑ i, (![1, 2, 1] : Fin 3 → ℕ) i = 4 := by decide
  have hchar : ∀ w : MultisetPerm (![1, 2, 1] : Fin 3 → ℕ),
      w.isDerangement ↔
        (multisetPermEquivListPerm _ w).1 = [1, 0, 2, 1] ∨
          (multisetPermEquivListPerm _ w).1 = [1, 2, 0, 1] := by
    intro w
    let f : Fin 4 → Fin 3 := fun pos ↦
      (multisetPermEquivFinFun _ w).1 (Fin.cast hsum.symm pos)
    have hf_list : (multisetPermEquivListPerm _ w).1 = [f 0, f 1, f 2, f 3] := by
      rw [multisetPermEquivListPerm_apply_coe]
      refine List.ext_getElem (by simp [hsum]) fun idx h1 h2 ↦ ?_
      have hidx : idx < 4 := by simpa using h2
      have hfin_eq : ∀ i : Fin 4,
          (List.ofFn (fun pos : Fin (∑ i, (![1, 2, 1] : Fin 3 → ℕ) i) ↦
            w ((multisetPosOrderIsoFin _).symm pos)))[i.1]'(by simp [hsum, i.2]) =
          ([f 0, f 1, f 2, f 3] : List (Fin 3))[i.1]'i.2 := by
        intro i
        rw [List.getElem_ofFn]
        change f ⟨i.1, i.2⟩ = ([f 0, f 1, f 2, f 3] : List (Fin 3))[i.1]'i.2
        fin_cases i <;> rfl
      exact hfin_eq ⟨idx, hidx⟩
    have hcount_eq : ∀ i : Fin 3,
        (Finset.univ.filter (fun pos : Fin 4 ↦ f pos = i)).card = (![1, 2, 1] : Fin 3 → ℕ) i := by
      intro i
      have hcard := (multisetPermEquivFinFun _ w).2 i
      have heq :
          Finset.univ.filter (fun pos : Fin 4 ↦ f pos = i) =
            (Finset.univ.filter (fun pos ↦ (multisetPermEquivFinFun _ w).1 pos = i)).map
              (finCongr hsum).toEmbedding := by
        ext pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · intro h
          exact ⟨Fin.cast hsum.symm pos, h, by simp⟩
        · rintro ⟨pos', h', rfl⟩
          simpa [f] using h'
      rw [heq, Finset.card_map, hcard]
    have hcount0 : (Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 0)).card = 1 := hcount_eq 0
    have hcount1 : (Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 1)).card = 2 := hcount_eq 1
    have hcount2 : (Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 2)).card = 1 := hcount_eq 2
    constructor
    · intro hw
      rw [MultisetPerm.isDerangement_iff_forall_ne] at hw
      have hw_f : ∀ pos : Fin 4, f pos ≠ (![0, 1, 1, 2] : Fin 4 → Fin 3) pos := fun pos ↦ by
        have hne := hw ((multisetPosOrderIsoFin _).symm (Fin.cast hsum.symm pos))
        rw [multisetPos_1_2_1_vals] at hne
        simpa [f] using hne
      have h0 : f 0 ≠ 0 := hw_f 0
      have h1 : f 1 ≠ 1 := hw_f 1
      have h2 : f 2 ≠ 1 := hw_f 2
      have h3 : f 3 ≠ 2 := hw_f 3
      have hsub1 : Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 1) ⊆ {0, 3} := by
        intro pos hpos
        have hfp : f pos = 1 := (Finset.mem_filter.mp hpos).2
        fin_cases pos <;> simp_all
      have heq1 : Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 1) = {0, 3} :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hcount1]; decide)
      have h0mem : (0 : Fin 4) ∈ Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 1) := by
        rw [heq1]; decide
      have h3mem : (3 : Fin 4) ∈ Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 1) := by
        rw [heq1]; decide
      have hf0 : f 0 = 1 := (Finset.mem_filter.mp h0mem).2
      have hf3 : f 3 = 1 := (Finset.mem_filter.mp h3mem).2
      have hf1 : f 1 = 0 ∨ f 1 = 2 := by
        have hx : (f 1 : ℕ) < 3 := (f 1).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx2 | hx2
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with hx1 | hx1
          · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hx1))
          · exact absurd (Fin.ext hx1) h1
        · exact Or.inr (Fin.ext hx2)
      have hf2 : f 2 = 0 ∨ f 2 = 2 := by
        have hx : (f 2 : ℕ) < 3 := (f 2).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx2 | hx2
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with hx1 | hx1
          · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hx1))
          · exact absurd (Fin.ext hx1) h2
        · exact Or.inr (Fin.ext hx2)
      have hne12 : f 1 ≠ f 2 := by
        intro heq
        rcases hf1 with hf1' | hf1'
        · have hsub0 : ({1, 2} : Finset (Fin 4)) ⊆
              Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 0) := by
            intro pos hpos
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
            rcases hpos with rfl | rfl <;> simp [hf1', ← heq]
          have hcard := Finset.card_le_card hsub0
          rw [hcount0] at hcard
          revert hcard; decide
        · have hsub2 : ({1, 2} : Finset (Fin 4)) ⊆
              Finset.univ.filter (fun pos : Fin 4 ↦ f pos = 2) := by
            intro pos hpos
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
            rcases hpos with rfl | rfl <;> simp [hf1', ← heq]
          have hcard := Finset.card_le_card hsub2
          rw [hcount2] at hcard
          revert hcard; decide
      rw [hf_list]
      rcases hf1 with hf1' | hf1' <;> rcases hf2 with hf2' | hf2'
      · exact absurd (hf1'.trans hf2'.symm) hne12
      · exact Or.inl (by simp [hf0, hf1', hf2', hf3])
      · exact Or.inr (by simp [hf0, hf1', hf2', hf3])
      · exact absurd (hf1'.trans hf2'.symm) hne12
    · intro hl
      have hne1 : ∀ idx : Fin 4,
          (![1, 0, 2, 1] : Fin 4 → Fin 3) idx ≠ (![0, 1, 1, 2] : Fin 4 → Fin 3) idx := by
        intro idx; fin_cases idx <;> decide
      have hne2 : ∀ idx : Fin 4,
          (![1, 2, 0, 1] : Fin 4 → Fin 3) idx ≠ (![0, 1, 1, 2] : Fin 4 → Fin 3) idx := by
        intro idx; fin_cases idx <;> decide
      have hf_vals : (∀ idx : Fin 4, f idx = (![1, 0, 2, 1] : Fin 4 → Fin 3) idx) ∨
          (∀ idx : Fin 4, f idx = (![1, 2, 0, 1] : Fin 4 → Fin 3) idx) := by
        rw [hf_list] at hl
        rcases hl with hl | hl
        · left
          intro idx
          have hc := congrArg (fun l : List (Fin 3) ↦ l[idx.1]?) hl
          fin_cases idx <;> simpa using hc
        · right
          intro idx
          have hc := congrArg (fun l : List (Fin 3) ↦ l[idx.1]?) hl
          fin_cases idx <;> simpa using hc
      rw [MultisetPerm.isDerangement_iff_forall_ne]
      intro p
      have hp : p = (multisetPosOrderIsoFin _).symm (multisetPosOrderIsoFin _ p) := by simp
      rw [hp]
      let idx : Fin 4 := Fin.cast hsum (multisetPosOrderIsoFin (![1, 2, 1] : Fin 3 → ℕ) p)
      have hpos : multisetPosOrderIsoFin (![1, 2, 1] : Fin 3 → ℕ) p = Fin.cast hsum.symm idx := by
        ext; rfl
      rw [hpos, multisetPos_1_2_1_vals idx]
      have hfp : w ((multisetPosOrderIsoFin _).symm (Fin.cast hsum.symm idx)) = f idx := by
        simp [f]
      rw [hfp]
      rcases hf_vals with hfv | hfv
      · rw [hfv idx]; exact hne1 idx
      · rw [hfv idx]; exact hne2 idx
  refine ⟨?_, hchar⟩
  rw [MultisetPerm.derangementCount_def]
  let l1 : {l : List (Fin 3) // l.Perm (canonicalSortedList ![1, 2, 1])} :=
    ⟨[1, 0, 2, 1], List.perm_iff_count.mpr fun i ↦ by
      rw [count_canonicalSortedList]
      fin_cases i <;> decide⟩
  let l2 : {l : List (Fin 3) // l.Perm (canonicalSortedList ![1, 2, 1])} :=
    ⟨[1, 2, 0, 1], List.perm_iff_count.mpr fun i ↦ by
      rw [count_canonicalSortedList]
      fin_cases i <;> decide⟩
  let w1 : MultisetPerm (![1, 2, 1] : Fin 3 → ℕ) := (multisetPermEquivListPerm _).symm l1
  let w2 : MultisetPerm (![1, 2, 1] : Fin 3 → ℕ) := (multisetPermEquivListPerm _).symm l2
  have hne : w1 ≠ w2 := by
    intro heq
    have hc := congrArg (fun w ↦ (multisetPermEquivListPerm _ w).1) heq
    simp [w1, w2, l1, l2] at hc
  have hset : MultisetPerm.derangementsFinset (![1, 2, 1] : Fin 3 → ℕ) = {w1, w2} := by
    ext w
    rw [MultisetPerm.mem_derangementsFinset_iff, hchar w, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left; apply (multisetPermEquivListPerm _).injective; ext1; simpa [w1, l1] using h
      · right; apply (multisetPermEquivListPerm _).injective; ext1; simpa [w2, l2] using h
    · rintro (rfl | rfl)
      · left; simp [w1, l1]
      · right; simp [w2, l2]
  rw [hset, Finset.card_pair hne]

/-- Section 1 example (line 289): the word `231121` (i.e. `[1, 2, 0, 0, 1, 0]`) of the multiset
$\{1^3, 2^2, 3^1\}$ (`a = ![3, 2, 1]`) has `2` fixed points, at 0-based positions `2` and `4`
(1-based positions `3` and `5`). -/
theorem fixedPointCount_example_3_2_1 :
    ∃ w : MultisetPerm (![3, 2, 1] : Fin 3 → ℕ),
      (multisetPermEquivListPerm _ w).1 = [1, 2, 0, 0, 1, 0] ∧
        w.fixedPointCount = 2 ∧
        w.fixedPointFinset.image (fun p ↦ (multisetPosOrderIsoFin ![3, 2, 1] p : ℕ)) = {2, 4} := by
  have hsum : ∑ i, (![3, 2, 1] : Fin 3 → ℕ) i = 6 := by decide
  have hperm : ([1, 2, 0, 0, 1, 0] : List (Fin 3)).Perm (canonicalSortedList ![3, 2, 1]) :=
    List.perm_iff_count.mpr fun i ↦ by
      rw [count_canonicalSortedList]
      fin_cases i <;> decide
  let w : MultisetPerm (![3, 2, 1] : Fin 3 → ℕ) :=
    (multisetPermEquivListPerm _).symm ⟨[1, 2, 0, 0, 1, 0], hperm⟩
  have hw_list : (multisetPermEquivListPerm _ w).1 = [1, 2, 0, 0, 1, 0] := by
    simp [w]
  have hw_eval : ∀ pos : Fin 6,
      w ((multisetPosOrderIsoFin _).symm (Fin.cast hsum.symm pos)) =
        (![1, 2, 0, 0, 1, 0] : Fin 6 → Fin 3) pos := by
    intro pos
    have hget : (multisetPermEquivListPerm _ w).1[pos.1]'(by simp [hsum, pos.2]) =
        ([1, 2, 0, 0, 1, 0] : List (Fin 3))[pos.1]'(pos.2) := by
      simp [hw_list]
    have hlhs : (multisetPermEquivListPerm _ w).1[pos.1]'(by simp [hsum, pos.2]) =
        w ((multisetPosOrderIsoFin _).symm (Fin.cast hsum.symm pos)) := by
      simp only [multisetPermEquivListPerm_apply_coe, List.getElem_ofFn]
      rfl
    rw [hlhs] at hget
    rw [hget]
    fin_cases pos <;> decide
  have hfix_dec : ∀ idx : Fin 6,
      (![1, 2, 0, 0, 1, 0] : Fin 6 → Fin 3) idx = (![0, 0, 0, 1, 1, 2] : Fin 6 → Fin 3) idx →
        idx.1 = 2 ∨ idx.1 = 4 := by
    intro idx
    fin_cases idx <;> decide
  have himg : w.fixedPointFinset.image (fun p ↦ (multisetPosOrderIsoFin ![3, 2, 1] p : ℕ)) =
      {2, 4} := by
    ext n
    simp only [Finset.mem_image, MultisetPerm.mem_fixedPointFinset_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p = (multisetPosOrderIsoFin _).symm (multisetPosOrderIsoFin _ p) := by simp
      rw [hp'] at hp
      let idx : Fin 6 := Fin.cast hsum (multisetPosOrderIsoFin (![3, 2, 1] : Fin 3 → ℕ) p)
      have hp'' : (multisetPosOrderIsoFin _ p) = Fin.cast hsum.symm idx := by ext; rfl
      rw [hp'', hw_eval idx, multisetPos_3_2_1_vals idx] at hp
      exact hfix_dec idx hp
    · rintro (rfl | rfl)
      · refine ⟨(multisetPosOrderIsoFin _).symm (Fin.cast hsum.symm (2 : Fin 6)), ?_, by simp⟩
        rw [hw_eval, multisetPos_3_2_1_vals]
        decide
      · refine ⟨(multisetPosOrderIsoFin _).symm (Fin.cast hsum.symm (4 : Fin 6)), ?_, by simp⟩
        rw [hw_eval, multisetPos_3_2_1_vals]
        decide
  have hinj : Set.InjOn (fun p ↦ (multisetPosOrderIsoFin ![3, 2, 1] p : ℕ))
      (w.fixedPointFinset : Set (MultisetPos ![3, 2, 1])) := fun p₁ _ p₂ _ h ↦
    (multisetPosOrderIsoFin _).injective (Fin.ext h)
  refine ⟨w, hw_list, ?_, himg⟩
  rw [MultisetPerm.fixedPointCount_def, ← Finset.card_image_of_injOn hinj, himg]
  decide

end SectionOneExamples

end Papers.arxiv_2608_00710

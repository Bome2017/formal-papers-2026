module

public import Papers.arxiv_2607_22946.Monoids
public import Papers.arxiv_2607_22946.OrbitReduction

/-!
# Partial and Total Actions of Monoids $M_1$ ($\mathbb{Z}_2$ with Zero) and $M_2$

Complete classification of all partial and total monoid actions of `MonoidM1` ($\{1, -1, 0\}$)
and `MonoidM2` ($\{1, a, 0\}$ with $a^2 = a$) on finite sets of cardinalities $1$, $2$, and $3$,
along with canonical simple and indecomposable realizations, exact isomorphism-class counts, and
compiled-source erratum witnesses for Section 4.1 and Section 4.2 of `arXiv:2607.22946v1`.

## Main declarations

- **Monoid $M_1$ ($\mathbb{Z}_2$ with zero)**: `m1TableOfPair`, `isM1Pair`, `m1PointTotalAction`,
  `m1PointPartialAction`, `m1SwapBot2Action`, `m1_fin1_card`, `m1_fin1_classes_card`,
  `m1_fin2_card`, `m1_fin2_classes_card`, `m1_fin2_simple_and_indec`, `m1_fin3_card`,
  `m1_fin3_classes_card`, `m1_fin3_no_simple`, `m1_card_one_two_three_counts`.
- **Monoid $M_2$ (idempotent and zero)**: `m2TableOfPair`, `isM2Pair`, `m2PointTotalAction`,
  `m2PointPartialAAction`, `m2PointPartialBotAction`, `m2_fin1_card`, `m2_fin1_classes_card`,
  `m2_fin2_card`, `m2_fin2_classes_card`, `m2_fin2_no_simple`, `m2_fin3_card`,
  `m2_fin3_classes_card`, `m2_fin3_no_simple`, `m2_card_one_two_three_counts`.
- **Compiled-source erratum witnesses**: `isIndecomposable_m1SwapBot2Action` (Section 4.1,
  line 262), `not_isActionTable_m1_row11` (Section 4.1, line 331), `not_isActionTable_m2_row4`,
  `not_isActionTable_m2_row9`, and `not_isActionTable_m2_row10` (Section 4.2, lines 400, 432, 437).

## Source correspondence

- `arXiv:2607.22946v1`, Section 4.1 (lines 196–344) and Section 4.2 (lines 347–549).

## Formalization Notes

- Section 4.1, line 262 (`arXiv:2607.22946v1`): the $2$-element partial action of $M_1$ with
  $(-1) \cdot x = y$, $(-1) \cdot y = x$, and $0 \cdot x = 0 \cdot y = \emptyset$ is marked
  `Simple: YES` and `Indecomposable: NO`, whereas every simple action is indecomposable
  (`isSimple_m1SwapBot2Action`, `isIndecomposable_m1SwapBot2Action`).
- Section 4.1, line 331 (`arXiv:2607.22946v1`): the $10$th $3$-element table (of $11$),
  $(-1) \mapsto (y, x, z)$, $0 \mapsto (z, z, \emptyset)$, fails
  $(0 \cdot 0) \cdot x = 0 \cdot (0 \cdot x)$
  (`not_isActionTable_m1_row11`), so there are $32$ valid actions and $10$ isomorphism classes
  rather than $35$ and $11$.
- Section 4.2, lines 378–455 (`arXiv:2607.22946v1`): three listed $2$-element tables for $M_2$
  fail $(0 \cdot a) \cdot y = 0 \cdot (a \cdot y)$ (`not_isActionTable_m2_row4`,
  `not_isActionTable_m2_row9`, `not_isActionTable_m2_row10`), two entries are duplicates, and two
  genuine classes are omitted; the true counts are $15$ actions and $9$ classes (and $102$ actions,
  $24$ classes on $|X| = 3$).
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Section 4.1: Partial and Total Actions of $M_1$ ($\mathbb{Z}_2$ with Zero) -/

section MonoidM1Actions

/-- Expand a generator pair `(r₁, r₂)` (`r₁ = act (-1)`, `r₂ = act 0`) into an action table for
`MonoidM1`. -/
def m1TableOfPair {n : ℕ} (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    MonoidM1 → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .negOne => p.1
  | .zero => p.2

/-- Computable Boolean characterization of valid `MonoidM1` generator pairs `(r₁, r₂)`. -/
def isM1Pair {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦
    (compOpt r₁ r₁ x == some x) &&
    (compOpt r₁ r₂ x == r₂ x) &&
    (compOpt r₂ r₁ x == r₂ x) &&
    (compOpt r₂ r₂ x == r₂ x)

theorem isM1Pair_iff {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) :
    isM1Pair r₁ r₂ = true ↔
      ∀ x : Fin n, compOpt r₁ r₁ x = some x ∧ compOpt r₁ r₂ x = r₂ x ∧
        compOpt r₂ r₁ x = r₂ x ∧ compOpt r₂ r₂ x = r₂ x := by
  simp [isM1Pair, List.all_eq_true, and_assoc]

theorem isActionTable_m1TableOfPair_iff {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    IsActionTable MonoidM1 n (m1TableOfPair p) ↔ isM1Pair p.1 p.2 = true := by
  rw [isActionTable_def, isM1Pair_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    exact ⟨by simpa [m1TableOfPair] using (hmul .negOne .negOne x).symm,
      by simpa [m1TableOfPair] using (hmul .negOne .zero x).symm,
      by simpa [m1TableOfPair] using (hmul .zero .negOne x).symm,
      by simpa [m1TableOfPair] using (hmul .zero .zero x).symm⟩
  · intro h
    refine ⟨fun _ ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [MonoidM1.one_mul, m1TableOfPair, m1TableOfPair, compOpt_some_left]
    · rw [MonoidM1.one_mul, m1TableOfPair, m1TableOfPair, compOpt_some_left]
    · rw [MonoidM1.mul_one, m1TableOfPair, m1TableOfPair, compOpt_some_right]
    · exact (h x).1.symm
    · exact (h x).2.1.symm
    · rw [MonoidM1.mul_one, m1TableOfPair, m1TableOfPair, compOpt_some_right]
    · exact (h x).2.2.1.symm
    · exact (h x).2.2.2.symm

lemma m1TableOfPair_eval {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    m1TableOfPair p .negOne = p.1 ∧ m1TableOfPair p .zero = p.2 := ⟨rfl, rfl⟩

lemma m1TableOfPair_reconstruct {n : ℕ} (α : PartialMonoidAction MonoidM1 (Fin n)) :
    m1TableOfPair (toActionTable α .negOne, toActionTable α .zero) = toActionTable α := by
  funext m x; cases m
  · exact ((toActionTable_isActionTable α).1 x).symm
  · rfl
  · rfl

lemma m1TableOfPair_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    conjTable σ (m1TableOfPair p) = m1TableOfPair (conjRow σ p.1, conjRow σ p.2) := by
  funext m y; cases m
  · rw [conjTable_apply, m1TableOfPair, m1TableOfPair]
    exact congrFun (conjRow_some σ) y
  · rfl
  · rfl

/-- Total 1-point action of `MonoidM1` (`-1 ↦ x, 0 ↦ x`). -/
def m1PointTotalAction : PartialMonoidAction MonoidM1 (Fin 1) :=
  ofActionTable (m1TableOfPair (fun _ ↦ some 0, fun _ ↦ some 0))
    ((isActionTable_m1TableOfPair_iff _).mpr (by decide))

/-- Partial 1-point action of `MonoidM1` (`-1 ↦ x, 0 ↦ ∅`). -/
def m1PointPartialAction : PartialMonoidAction MonoidM1 (Fin 1) :=
  ofActionTable (m1TableOfPair (fun _ ↦ some 0, fun _ ↦ none))
    ((isActionTable_m1TableOfPair_iff _).mpr (by decide))

/-- The unique simple 2-element action of `MonoidM1` (`-1 ↦ (y, x), 0 ↦ (∅, ∅)`). -/
def m1SwapBot2Action : PartialMonoidAction MonoidM1 (Fin 2) :=
  ofActionTable (m1TableOfPair (fun | 0 => some 1 | 1 => some 0, fun _ ↦ none))
    ((isActionTable_m1TableOfPair_iff _).mpr (by decide))

theorem isSimple_m1SwapBot2Action : m1SwapBot2Action.IsSimple := by
  rw [m1SwapBot2Action, isSimple_ofActionTable2_iff]; decide

/-- Compiled-source erratum witness (`arXiv:2607.22946v1`, Section 4.1, line 262):
`m1SwapBot2Action` is simple and therefore indecomposable. -/
theorem isIndecomposable_m1SwapBot2Action : m1SwapBot2Action.IsIndecomposable :=
  isSimple_m1SwapBot2Action.isIndecomposable

/-- Compiled-source erratum witness (`arXiv:2607.22946v1`, Section 4.1, line 331):
the 10th 3-element table (of 11), `(-1) ↦ (y, x, z)`, `0 ↦ (z, z, ∅)`, is not a valid action table
because `0 • (0 • x) = ∅ ≠ z = (0 * 0) • x`. -/
theorem not_isActionTable_m1_row11 :
    ¬ IsActionTable MonoidM1 3
      (m1TableOfPair (fun | 0 => some 1 | 1 => some 0 | 2 => some 2,
        fun | 0 => some 2 | 1 => some 2 | 2 => none)) := by
  rw [isActionTable_m1TableOfPair_iff]; decide

/-- There are `2` valid actions (`1` total, `1` partial) of `MonoidM1` on `Fin 1`. -/
theorem m1_fin1_card : Nat.card (PartialMonoidAction MonoidM1 (Fin 1)) = 2 := by
  let e1 := pairActionEquiv (n := 1) .negOne .zero m1TableOfPair isM1Pair
    m1TableOfPair_eval isActionTable_m1TableOfPair_iff m1TableOfPair_reconstruct
  let e2 : { p : (Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1)) // isM1Pair p.1 p.2 = true } ≃
      { c : Fin 2 × Fin 2 // isM1Pair (row1Equiv c.1) (row1Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row1Equiv.symm row1Equiv.symm) fun p ↦ by
      simp [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM1` actions on `Fin 1`. -/
def m1Rep1 : List ((Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1))) :=
  [(fun _ ↦ some 0, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM1 (Fin 1)) ≃ Fin 2`. -/
noncomputable def m1Fin1ClassesEquiv : Quotient (isoSetoid MonoidM1 (Fin 1)) ≃ Fin 2 :=
  pairSmallClassifyEquiv .negOne .zero m1TableOfPair isM1Pair m1TableOfPair_eval
    isActionTable_m1TableOfPair_iff m1TableOfPair_reconstruct m1TableOfPair_conj m1Rep1
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM1Pair (row1Equiv (row1Equiv.symm p.1)) (row1Equiv (row1Equiv.symm p.2)) = true := by
        simpa [row1Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 2, isM1Pair (row1Equiv a) (row1Equiv b) = true →
          ∃ k : Fin m1Rep1.length,
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = m1Rep1[k].1 ∧
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv b) = m1Rep1[k].2 := by decide
      obtain ⟨k, hk1, hk2⟩ := haux (row1Equiv.symm p.1) (row1Equiv.symm p.2) hp'
      rw [row1Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, 1, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ _ h2
      rw [Subsingleton.elim σ 1, conjRow_one] at h2
      fin_cases k₁ <;> fin_cases k₂ <;>
        first | rfl | exact absurd (congrFun h2 0) (by decide))

/-- There are `2` isomorphism classes of partial monoid actions of `MonoidM1` on `Fin 1`. -/
theorem m1_fin1_classes_card : Nat.card (Quotient (isoSetoid MonoidM1 (Fin 1))) = 2 :=
  (Nat.card_congr m1Fin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Out of `81` candidate tables on `Fin 2`, `7` define valid partial monoid actions of
`MonoidM1` (`3` total, `4` partial). -/
theorem m1_fin2_card : Nat.card (PartialMonoidAction MonoidM1 (Fin 2)) = 7 := by
  let e1 := pairActionEquiv (n := 2) .negOne .zero m1TableOfPair isM1Pair
    m1TableOfPair_eval isActionTable_m1TableOfPair_iff m1TableOfPair_reconstruct
  let e2 : { p : (Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2)) // isM1Pair p.1 p.2 = true } ≃
      { c : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        isM1Pair (row2Equiv c.1) (row2Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row2Equiv.symm row2Equiv.symm) fun p ↦ by
      simp [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM1` actions on `Fin 2`. -/
def m1Rep2 : List ((Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2))) :=
  [(fun x ↦ some x, fun _ ↦ none),
   (fun x ↦ some x, fun | 0 => none | 1 => some 1),
   (fun x ↦ some x, fun _ ↦ some 0),
   (fun x ↦ some x, fun x ↦ some x),
   (fun | 0 => some 1 | 1 => some 0, fun _ ↦ none)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM1 (Fin 2)) ≃ Fin 5`. -/
noncomputable def m1Fin2ClassesEquiv : Quotient (isoSetoid MonoidM1 (Fin 2)) ≃ Fin 5 :=
  pairSmallClassifyEquiv .negOne .zero m1TableOfPair isM1Pair m1TableOfPair_eval
    isActionTable_m1TableOfPair_iff m1TableOfPair_reconstruct m1TableOfPair_conj m1Rep2
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM1Pair (row2Equiv (row2Equiv.symm p.1)) (row2Equiv (row2Equiv.symm p.2)) = true := by
        simpa [row2Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 3 × Fin 3, isM1Pair (row2Equiv a) (row2Equiv b) = true →
          ∃ (k : Fin m1Rep2.length) (j : Fin 2),
            conjRow (perm2 j) (row2Equiv a) = m1Rep2[k].1 ∧
            conjRow (perm2 j) (row2Equiv b) = m1Rep2[k].2 := by decide
      obtain ⟨k, j, hk1, hk2⟩ := haux (row2Equiv.symm p.1) (row2Equiv.symm p.2) hp'
      rw [row2Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, perm2 j, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
      have haux : ∀ a b : Fin m1Rep2.length, ∀ i : Fin 2,
          conjRow (perm2 i) m1Rep2[a].1 = m1Rep2[b].1 →
          conjRow (perm2 i) m1Rep2[a].2 = m1Rep2[b].2 → a = b := by decide
      exact haux k₁ k₂ j h1 h2)

/-- There are `5` isomorphism classes of partial monoid actions of `MonoidM1` on `Fin 2`. -/
theorem m1_fin2_classes_card : Nat.card (Quotient (isoSetoid MonoidM1 (Fin 2))) = 5 :=
  (Nat.card_congr m1Fin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Exact simplicity (`k = 4`) and indecomposability (`k = 2` or `k = 4`) classification across all
`5` isomorphism classes of `MonoidM1` actions on `Fin 2`. -/
theorem m1_fin2_simple_and_indec (q : Quotient (isoSetoid MonoidM1 (Fin 2))) :
    (Quotient.lift (fun α : PartialMonoidAction MonoidM1 (Fin 2) ↦ α.IsSimple)
        (fun _ _ h ↦ propext (Classical.choice h).isSimple_iff) q ↔ m1Fin2ClassesEquiv q = 4) ∧
      (Quotient.lift (fun α : PartialMonoidAction MonoidM1 (Fin 2) ↦ α.IsIndecomposable)
        (fun _ _ h ↦ propext (Classical.choice h).isIndecomposable_iff) q ↔
        m1Fin2ClassesEquiv q = 2 ∨ m1Fin2ClassesEquiv q = 4) := by
  refine Quotient.inductionOn q fun α ↦ ?_
  let q0 : Quotient (isoSetoid MonoidM1 (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m1Fin2ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  simp only [Quotient.lift_mk]
  rw [e.isSimple_iff, e.isIndecomposable_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff, isIndecomposable_ofActionTable2_iff]
  have hfin : ∀ k : Fin 5,
      (isSimpleTable2 MonoidM1 (m1TableOfPair m1Rep2[k]) = true ↔ k = 4) ∧
      (isIndecTable2 MonoidM1 (m1TableOfPair m1Rep2[k]) = true ↔ k = 2 ∨ k = 4) := by decide
  exact hfin (m1Fin2ClassesEquiv q0)

private lemma isM1Pair_isInvol3 {r₁ r₂ : Fin 3 → Option (Fin 3)} (h : isM1Pair r₁ r₂ = true) :
    isInvol3 r₁ = true := by
  rw [isInvol3_iff]; intro x; exact ((isM1Pair_iff r₁ r₂).mp h x).1

/-- Fiber representatives for `0 = act 0` over the `2` involutive `S_3`-orbits on `Fin 3`. -/
def m1FiberReps3 : Fin 2 → List (Fin 3 → Option (Fin 3))
  | 0 => [fun _ ↦ none,
          fun | 0 => none | 1 => none | 2 => some 2,
          fun | 0 => none | 1 => some 1 | 2 => some 1,
          fun | 0 => none | 1 => some 1 | 2 => some 2,
          fun _ ↦ some 0,
          fun | 0 => some 0 | 1 => some 0 | 2 => some 2,
          fun x ↦ some x]
  | 1 => [fun _ ↦ none,
          fun | 0 => none | 1 => none | 2 => some 2,
          fun _ ↦ some 2]

/-- Explicit bijection
`Quotient (isoSetoid MonoidM1 (Fin 3)) ≃ Σ j : Fin 2, Fin (m1FiberReps3 j).length`
(`7 + 3 = 10` isomorphism classes). -/
noncomputable def m1Fin3ClassesEquiv :
    Quotient (isoSetoid MonoidM1 (Fin 3)) ≃ Σ j : Fin 2, Fin (m1FiberReps3 j).length :=
  pairClassifyEquiv .negOne .zero m1TableOfPair isM1Pair m1TableOfPair_eval
    isActionTable_m1TableOfPair_iff m1TableOfPair_reconstruct m1TableOfPair_conj
    invol3Rep invol3_orbit_disjoint m1FiberReps3
    (by intro j; fin_cases j <;> decide)
    (by
      rintro ⟨⟨r₁, r₂⟩, hp⟩
      let q := invol3OrbitEquiv.symm ⟨r₁, isM1Pair_isInvol3 hp⟩
      let σ₀ := perm3 (invol3OrbitPerm q.1 q.2)
      have h1 : conjRow σ₀ (invol3Rep q.1) = r₁ :=
        congrArg Subtype.val (invol3OrbitEquiv.right_inv ⟨r₁, isM1Pair_isInvol3 hp⟩)
      have h1' : conjRow σ₀⁻¹ r₁ = invol3Rep q.1 := ((conjRow_eq_iff σ₀ _ _).mp h1).symm
      have hrow : row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) = conjRow σ₀⁻¹ r₂ :=
        row3Equiv.right_inv _
      have hp' :
          isM1Pair (invol3Rep q.1) (row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂))) = true := by
        rw [hrow, ← h1', ← isActionTable_m1TableOfPair_iff (conjRow σ₀⁻¹ r₁, conjRow σ₀⁻¹ r₂),
          ← m1TableOfPair_conj σ₀⁻¹ (r₁, r₂), isActionTable_conjTable_iff,
          isActionTable_m1TableOfPair_iff]
        exact hp
      have hfib : ∀ (j : Fin 2) (c : Fin 4 × Fin 4 × Fin 4),
          isM1Pair (invol3Rep j) (row3OfTriple c) = true →
          ∃ (k : Fin (m1FiberReps3 j).length) (i : Fin 6),
            conjRow (perm3 i) (invol3Rep j) = invol3Rep j ∧
            conjRow (perm3 i) (row3OfTriple c) = (m1FiberReps3 j)[k] := by
        intro j; fin_cases j <;> decide
      obtain ⟨k, i, hi1, hi2⟩ := hfib q.1 (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) hp'
      rw [hrow] at hi2
      refine ⟨q.1, k, perm3 i * σ₀⁻¹, ?_, ?_⟩
      · rw [conjRow_mul, h1', hi1]
      · rw [conjRow_mul, hi2])
    (by
      intro j k₁ k₂ σ h1 h2
      obtain ⟨i, rfl⟩ := perm3Equiv.surjective σ
      have haux : ∀ (a : Fin 2) (x y : Fin (m1FiberReps3 a).length) (τ : Fin 6),
          conjRow (perm3 τ) (invol3Rep a) = invol3Rep a →
          conjRow (perm3 τ) (m1FiberReps3 a)[x] = (m1FiberReps3 a)[y] → x = y := by
        intro a; fin_cases a <;> decide
      exact haux j k₁ k₂ i h1 h2)

/-- Out of `4096` candidate tables on `Fin 3`, `32` define valid partial monoid actions of
`MonoidM1` (`13` total, `19` partial). -/
theorem m1_fin3_card : Nat.card (PartialMonoidAction MonoidM1 (Fin 3)) = 32 := by
  let e1 := pairActionEquiv (n := 3) .negOne .zero m1TableOfPair isM1Pair
    m1TableOfPair_eval isActionTable_m1TableOfPair_iff m1TableOfPair_reconstruct
  let e2 := invol3FiberEquiv isM1Pair
    (fun σ r₁ r₂ ↦ by
      rw [Bool.eq_iff_iff]
      have h1 := isActionTable_m1TableOfPair_iff (conjRow σ r₁, conjRow σ r₂)
      have h2 := isActionTable_m1TableOfPair_iff (r₁, r₂)
      rw [← m1TableOfPair_conj σ (r₁, r₂), isActionTable_conjTable_iff] at h1
      exact h1.symm.trans h2)
    (fun _ _ h ↦ isM1Pair_isInvol3 h)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `10` isomorphism classes of partial monoid actions of `MonoidM1` on `Fin 3`. -/
theorem m1_fin3_classes_card : Nat.card (Quotient (isoSetoid MonoidM1 (Fin 3))) = 10 :=
  (Nat.card_congr m1Fin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM1` on `Fin 3` is simple. -/
theorem m1_fin3_no_simple (α : PartialMonoidAction MonoidM1 (Fin 3)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM1 (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m1Fin3ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff]
  have hfin : ∀ (j : Fin 2) (k : Fin (m1FiberReps3 j).length),
      ¬ isSimpleTable3 MonoidM1 (m1TableOfPair (invol3Rep j, (m1FiberReps3 j)[k])) = true := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  exact hfin (m1Fin3ClassesEquiv q0).1 (m1Fin3ClassesEquiv q0).2

end MonoidM1Actions

/-! ### Section 4.2: Partial and Total Actions of $M_2$ (Idempotent and Zero) -/

section MonoidM2Actions

/-- Expand a generator pair `(r₁, r₂)` (`r₁ = act a`, `r₂ = act 0`) into an action table for
`MonoidM2`. -/
def m2TableOfPair {n : ℕ} (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    MonoidM2 → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .a => p.1
  | .zero => p.2

/-- Computable Boolean characterization of valid `MonoidM2` generator pairs `(r₁, r₂)`. -/
def isM2Pair {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦
    (compOpt r₁ r₁ x == r₁ x) &&
    (compOpt r₁ r₂ x == r₂ x) &&
    (compOpt r₂ r₁ x == r₂ x) &&
    (compOpt r₂ r₂ x == r₂ x)

theorem isM2Pair_iff {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) :
    isM2Pair r₁ r₂ = true ↔
      ∀ x : Fin n, compOpt r₁ r₁ x = r₁ x ∧ compOpt r₁ r₂ x = r₂ x ∧
        compOpt r₂ r₁ x = r₂ x ∧ compOpt r₂ r₂ x = r₂ x := by
  simp [isM2Pair, List.all_eq_true, and_assoc]

theorem isActionTable_m2TableOfPair_iff {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    IsActionTable MonoidM2 n (m2TableOfPair p) ↔ isM2Pair p.1 p.2 = true := by
  rw [isActionTable_def, isM2Pair_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    exact ⟨by simpa [m2TableOfPair] using (hmul .a .a x).symm,
      by simpa [m2TableOfPair] using (hmul .a .zero x).symm,
      by simpa [m2TableOfPair] using (hmul .zero .a x).symm,
      by simpa [m2TableOfPair] using (hmul .zero .zero x).symm⟩
  · intro h
    refine ⟨fun _ ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [MonoidM2.one_mul, m2TableOfPair, m2TableOfPair, compOpt_some_left]
    · rw [MonoidM2.one_mul, m2TableOfPair, m2TableOfPair, compOpt_some_left]
    · rw [MonoidM2.mul_one, m2TableOfPair, m2TableOfPair, compOpt_some_right]
    · exact (h x).1.symm
    · exact (h x).2.1.symm
    · rw [MonoidM2.mul_one, m2TableOfPair, m2TableOfPair, compOpt_some_right]
    · exact (h x).2.2.1.symm
    · exact (h x).2.2.2.symm

lemma m2TableOfPair_eval {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    m2TableOfPair p .a = p.1 ∧ m2TableOfPair p .zero = p.2 := ⟨rfl, rfl⟩

lemma m2TableOfPair_reconstruct {n : ℕ} (α : PartialMonoidAction MonoidM2 (Fin n)) :
    m2TableOfPair (toActionTable α .a, toActionTable α .zero) = toActionTable α := by
  funext m x; cases m
  · exact ((toActionTable_isActionTable α).1 x).symm
  · rfl
  · rfl

lemma m2TableOfPair_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    conjTable σ (m2TableOfPair p) = m2TableOfPair (conjRow σ p.1, conjRow σ p.2) := by
  funext m y; cases m
  · rw [conjTable_apply, m2TableOfPair, m2TableOfPair]
    exact congrFun (conjRow_some σ) y
  · rfl
  · rfl

/-- Compiled-source erratum witness (`arXiv:2607.22946v1`, Section 4.2, line 400):
table `a ↦ (x, x), 0 ↦ (x, y)` fails `(0 * a) • y = 0 • (a • y)`. -/
theorem not_isActionTable_m2_row4 :
    ¬ IsActionTable MonoidM2 2 (m2TableOfPair (fun _ ↦ some 0, fun x ↦ some x)) := by
  rw [isActionTable_m2TableOfPair_iff]; decide

/-- Compiled-source erratum witness (`arXiv:2607.22946v1`, Section 4.2, line 432):
table `a ↦ (x, ∅), 0 ↦ (x, y)` fails `(0 * a) • y = 0 • (a • y)`. -/
theorem not_isActionTable_m2_row9 :
    ¬ IsActionTable MonoidM2 2
      (m2TableOfPair (fun | 0 => some 0 | 1 => none, fun x ↦ some x)) := by
  rw [isActionTable_m2TableOfPair_iff]; decide

/-- Compiled-source erratum witness (`arXiv:2607.22946v1`, Section 4.2, line 437):
table `a ↦ (x, ∅), 0 ↦ (x, x)` fails `(0 * a) • y = 0 • (a • y)`. -/
theorem not_isActionTable_m2_row10 :
    ¬ IsActionTable MonoidM2 2
      (m2TableOfPair (fun | 0 => some 0 | 1 => none, fun _ ↦ some 0)) := by
  rw [isActionTable_m2TableOfPair_iff]; decide

/-- There are `3` valid actions (`1` total, `2` partial) of `MonoidM2` on `Fin 1`, all simple. -/
theorem m2_fin1_card : Nat.card (PartialMonoidAction MonoidM2 (Fin 1)) = 3 := by
  let e1 := pairActionEquiv (n := 1) .a .zero m2TableOfPair isM2Pair
    m2TableOfPair_eval isActionTable_m2TableOfPair_iff m2TableOfPair_reconstruct
  let e2 : { p : (Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1)) // isM2Pair p.1 p.2 = true } ≃
      { c : Fin 2 × Fin 2 // isM2Pair (row1Equiv c.1) (row1Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row1Equiv.symm row1Equiv.symm) fun p ↦ by
      simp [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM2` actions on `Fin 1`. -/
def m2Rep1 : List ((Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM2 (Fin 1)) ≃ Fin 3`. -/
noncomputable def m2Fin1ClassesEquiv : Quotient (isoSetoid MonoidM2 (Fin 1)) ≃ Fin 3 :=
  pairSmallClassifyEquiv .a .zero m2TableOfPair isM2Pair m2TableOfPair_eval
    isActionTable_m2TableOfPair_iff m2TableOfPair_reconstruct m2TableOfPair_conj m2Rep1
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM2Pair (row1Equiv (row1Equiv.symm p.1)) (row1Equiv (row1Equiv.symm p.2)) = true := by
        simpa [row1Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 2, isM2Pair (row1Equiv a) (row1Equiv b) = true →
          ∃ k : Fin m2Rep1.length,
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = m2Rep1[k].1 ∧
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv b) = m2Rep1[k].2 := by decide
      obtain ⟨k, hk1, hk2⟩ := haux (row1Equiv.symm p.1) (row1Equiv.symm p.2) hp'
      rw [row1Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, 1, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      rw [Subsingleton.elim σ 1, conjRow_one] at h1 h2
      fin_cases k₁ <;> fin_cases k₂ <;>
        first | rfl | exact absurd (congrFun h1 0) (by decide) |
          exact absurd (congrFun h2 0) (by decide))

/-- There are `3` isomorphism classes of partial monoid actions of `MonoidM2` on `Fin 1`. -/
theorem m2_fin1_classes_card : Nat.card (Quotient (isoSetoid MonoidM2 (Fin 1))) = 3 :=
  (Nat.card_congr m2Fin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Out of `81` candidate tables on `Fin 2`, `15` define valid partial monoid actions of
`MonoidM2` (`5` total, `10` partial). -/
theorem m2_fin2_card : Nat.card (PartialMonoidAction MonoidM2 (Fin 2)) = 15 := by
  let e1 := pairActionEquiv (n := 2) .a .zero m2TableOfPair isM2Pair
    m2TableOfPair_eval isActionTable_m2TableOfPair_iff m2TableOfPair_reconstruct
  let e2 :
      { p : (Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2)) // isM2Pair p.1 p.2 = true } ≃
      { c : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        isM2Pair (row2Equiv c.1) (row2Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row2Equiv.symm row2Equiv.symm) fun p ↦ by
      simp [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM2` actions on `Fin 2`. -/
def m2Rep2 : List ((Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun | 0 => none | 1 => some 1, fun _ ↦ none),
   (fun | 0 => none | 1 => some 1, fun | 0 => none | 1 => some 1),
   (fun _ ↦ some 0, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0),
   (fun x ↦ some x, fun _ ↦ none),
   (fun x ↦ some x, fun | 0 => none | 1 => some 1),
   (fun x ↦ some x, fun _ ↦ some 0),
   (fun x ↦ some x, fun x ↦ some x)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM2 (Fin 2)) ≃ Fin 9`. -/
noncomputable def m2Fin2ClassesEquiv : Quotient (isoSetoid MonoidM2 (Fin 2)) ≃ Fin 9 :=
  pairSmallClassifyEquiv .a .zero m2TableOfPair isM2Pair m2TableOfPair_eval
    isActionTable_m2TableOfPair_iff m2TableOfPair_reconstruct m2TableOfPair_conj m2Rep2
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM2Pair (row2Equiv (row2Equiv.symm p.1)) (row2Equiv (row2Equiv.symm p.2)) = true := by
        simpa [row2Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 3 × Fin 3, isM2Pair (row2Equiv a) (row2Equiv b) = true →
          ∃ (k : Fin m2Rep2.length) (j : Fin 2),
            conjRow (perm2 j) (row2Equiv a) = m2Rep2[k].1 ∧
            conjRow (perm2 j) (row2Equiv b) = m2Rep2[k].2 := by decide
      obtain ⟨k, j, hk1, hk2⟩ := haux (row2Equiv.symm p.1) (row2Equiv.symm p.2) hp'
      rw [row2Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, perm2 j, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
      have haux : ∀ a b : Fin m2Rep2.length, ∀ i : Fin 2,
          conjRow (perm2 i) m2Rep2[a].1 = m2Rep2[b].1 →
          conjRow (perm2 i) m2Rep2[a].2 = m2Rep2[b].2 → a = b := by decide
      exact haux k₁ k₂ j h1 h2)

/-- There are `9` isomorphism classes of partial monoid actions of `MonoidM2` on `Fin 2`. -/
theorem m2_fin2_classes_card : Nat.card (Quotient (isoSetoid MonoidM2 (Fin 2))) = 9 :=
  (Nat.card_congr m2Fin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM2` on `Fin 2` is simple. -/
theorem m2_fin2_no_simple (α : PartialMonoidAction MonoidM2 (Fin 2)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM2 (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m2Fin2ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff]
  have hfin : ∀ k : Fin 9, ¬ isSimpleTable2 MonoidM2 (m2TableOfPair m2Rep2[k]) = true := by
    decide
  exact hfin (m2Fin2ClassesEquiv q0)

private lemma isM2Pair_isIdem3 {r₁ r₂ : Fin 3 → Option (Fin 3)} (h : isM2Pair r₁ r₂ = true) :
    isIdem3 r₁ = true := by
  rw [isIdem3_iff]; intro x; exact ((isM2Pair_iff r₁ r₂).mp h x).1

/-- Fiber representatives for `0 = act 0` over the `7` idempotent `S_3`-orbits on `Fin 3`. -/
def m2FiberReps3 : Fin 7 → List (Fin 3 → Option (Fin 3))
  | 0 => [fun _ ↦ none]
  | 1 => [fun _ ↦ none, fun | 0 => none | 1 => none | 2 => some 2]
  | 2 => [fun _ ↦ none, fun | 0 => none | 1 => some 1 | 2 => some 1]
  | 3 => [fun _ ↦ none,
          fun | 0 => none | 1 => none | 2 => some 2,
          fun | 0 => none | 1 => some 1 | 2 => some 1,
          fun | 0 => none | 1 => some 1 | 2 => some 2]
  | 4 => [fun _ ↦ none, fun _ ↦ some 0]
  | 5 => [fun _ ↦ none,
          fun | 0 => none | 1 => none | 2 => some 2,
          fun | 0 => some 0 | 1 => some 0 | 2 => none,
          fun _ ↦ some 0,
          fun | 0 => some 0 | 1 => some 0 | 2 => some 2,
          fun _ ↦ some 2]
  | 6 => [fun _ ↦ none,
          fun | 0 => none | 1 => none | 2 => some 2,
          fun | 0 => none | 1 => some 1 | 2 => some 1,
          fun | 0 => none | 1 => some 1 | 2 => some 2,
          fun _ ↦ some 0,
          fun | 0 => some 0 | 1 => some 0 | 2 => some 2,
          fun x ↦ some x]

/-- Explicit bijection
`Quotient (isoSetoid MonoidM2 (Fin 3)) ≃ Σ j : Fin 7, Fin (m2FiberReps3 j).length`
(`1 + 2 + 2 + 4 + 2 + 6 + 7 = 24` isomorphism classes). -/
noncomputable def m2Fin3ClassesEquiv :
    Quotient (isoSetoid MonoidM2 (Fin 3)) ≃ Σ j : Fin 7, Fin (m2FiberReps3 j).length :=
  pairClassifyEquiv .a .zero m2TableOfPair isM2Pair m2TableOfPair_eval
    isActionTable_m2TableOfPair_iff m2TableOfPair_reconstruct m2TableOfPair_conj
    idem3Rep idem3_orbit_disjoint m2FiberReps3
    (by intro j; fin_cases j <;> decide)
    (by
      rintro ⟨⟨r₁, r₂⟩, hp⟩
      let q := idem3OrbitEquiv.symm ⟨r₁, isM2Pair_isIdem3 hp⟩
      let σ₀ := perm3 (idem3OrbitPerm q.1 q.2)
      have h1 : conjRow σ₀ (idem3Rep q.1) = r₁ :=
        congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨r₁, isM2Pair_isIdem3 hp⟩)
      have h1' : conjRow σ₀⁻¹ r₁ = idem3Rep q.1 := ((conjRow_eq_iff σ₀ _ _).mp h1).symm
      have hrow : row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) = conjRow σ₀⁻¹ r₂ :=
        row3Equiv.right_inv _
      have hp' :
          isM2Pair (idem3Rep q.1) (row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂))) = true := by
        rw [hrow, ← h1', ← isActionTable_m2TableOfPair_iff (conjRow σ₀⁻¹ r₁, conjRow σ₀⁻¹ r₂),
          ← m2TableOfPair_conj σ₀⁻¹ (r₁, r₂), isActionTable_conjTable_iff,
          isActionTable_m2TableOfPair_iff]
        exact hp
      have hfib : ∀ (j : Fin 7) (c : Fin 4 × Fin 4 × Fin 4),
          isM2Pair (idem3Rep j) (row3OfTriple c) = true →
          ∃ (k : Fin (m2FiberReps3 j).length) (i : Fin 6),
            conjRow (perm3 i) (idem3Rep j) = idem3Rep j ∧
            conjRow (perm3 i) (row3OfTriple c) = (m2FiberReps3 j)[k] := by
        intro j; fin_cases j <;> decide
      obtain ⟨k, i, hi1, hi2⟩ := hfib q.1 (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) hp'
      rw [hrow] at hi2
      refine ⟨q.1, k, perm3 i * σ₀⁻¹, ?_, ?_⟩
      · rw [conjRow_mul, h1', hi1]
      · rw [conjRow_mul, hi2])
    (by
      intro j k₁ k₂ σ h1 h2
      obtain ⟨i, rfl⟩ := perm3Equiv.surjective σ
      have haux : ∀ (a : Fin 7) (x y : Fin (m2FiberReps3 a).length) (τ : Fin 6),
          conjRow (perm3 τ) (idem3Rep a) = idem3Rep a →
          conjRow (perm3 τ) (m2FiberReps3 a)[x] = (m2FiberReps3 a)[y] → x = y := by
        intro a; fin_cases a <;> decide
      exact haux j k₁ k₂ i h1 h2)

/-- Out of `4096` candidate tables on `Fin 3`, `102` define valid partial monoid actions of
`MonoidM2` (`31` total, `71` partial). -/
theorem m2_fin3_card : Nat.card (PartialMonoidAction MonoidM2 (Fin 3)) = 102 := by
  let e1 := pairActionEquiv (n := 3) .a .zero m2TableOfPair isM2Pair
    m2TableOfPair_eval isActionTable_m2TableOfPair_iff m2TableOfPair_reconstruct
  let e2 := idem3FiberEquiv isM2Pair
    (fun σ r₁ r₂ ↦ by
      rw [Bool.eq_iff_iff]
      have h1 := isActionTable_m2TableOfPair_iff (conjRow σ r₁, conjRow σ r₂)
      have h2 := isActionTable_m2TableOfPair_iff (r₁, r₂)
      rw [← m2TableOfPair_conj σ (r₁, r₂), isActionTable_conjTable_iff] at h1
      exact h1.symm.trans h2)
    (fun _ _ h ↦ isM2Pair_isIdem3 h)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `24` isomorphism classes of partial monoid actions of `MonoidM2` on `Fin 3`. -/
theorem m2_fin3_classes_card : Nat.card (Quotient (isoSetoid MonoidM2 (Fin 3))) = 24 :=
  (Nat.card_congr m2Fin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM2` on `Fin 3` is simple. -/
theorem m2_fin3_no_simple (α : PartialMonoidAction MonoidM2 (Fin 3)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM2 (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m2Fin3ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff]
  have hfin : ∀ (j : Fin 7) (k : Fin (m2FiberReps3 j).length),
      ¬ isSimpleTable3 MonoidM2 (m2TableOfPair (idem3Rep j, (m2FiberReps3 j)[k])) = true := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  exact hfin (m2Fin3ClassesEquiv q0).1 (m2Fin3ClassesEquiv q0).2

end MonoidM2Actions

/-! ### Arbitrary-Carrier Summary Counts for $M_1$ and $M_2$ -/

section M1M2ArbitraryCarrier

/-- Arbitrary-carrier counts for `MonoidM1` on finite sets of cardinalities `1`, `2`, and `3`. -/
theorem m1_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction MonoidM1 X) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM1 X)) = 2) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction MonoidM1 X) = 7 ∧
      Nat.card (Quotient (isoSetoid MonoidM1 X)) = 5) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction MonoidM1 X) = 32 ∧
      Nat.card (Quotient (isoSetoid MonoidM1 X)) = 10) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m1_fin1_card, m1_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m1_fin2_card, m1_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m1_fin3_card, m1_fin3_classes_card⟩

/-- Arbitrary-carrier counts for `MonoidM2` on finite sets of cardinalities `1`, `2`, and `3`. -/
theorem m2_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction MonoidM2 X) = 3 ∧
      Nat.card (Quotient (isoSetoid MonoidM2 X)) = 3) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction MonoidM2 X) = 15 ∧
      Nat.card (Quotient (isoSetoid MonoidM2 X)) = 9) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction MonoidM2 X) = 102 ∧
      Nat.card (Quotient (isoSetoid MonoidM2 X)) = 24) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m2_fin1_card, m2_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m2_fin2_card, m2_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m2_fin3_card, m2_fin3_classes_card⟩

end M1M2ArbitraryCarrier

end Papers.arxiv_2607_22946

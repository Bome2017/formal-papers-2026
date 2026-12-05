module

public import Papers.arxiv_2607_22946.Monoids
public import Papers.arxiv_2607_22946.OrbitReduction

/-!
# Partial and Total Actions of Monoids $M_3$ and $M_4$

Complete classification of all partial and total monoid actions of the two non-commutative
order-3 monoids `MonoidM3` ($ab = a, ba = b$) and `MonoidM4` ($ab = b, ba = a$) on finite sets
of cardinalities $1$, $2$, and $3$, along with canonical realizations (`m3Simple2Action`,
`m4OmittedMixed2Action`), exact isomorphism-class counts, and discrepancy witnesses for
Sections 4.3, 4.4, and 4.7 of `arXiv:2607.22946v1`.

## Main declarations

- **Monoid $M_3$ ($ab = a, ba = b$)**: `m3TableOfPair`, `isM3Pair`, `m3Simple2Action`,
  `isTotal_m3Simple2Action`, `isSimple_m3Simple2Action`, `m3_fin1_card`, `m3_fin1_classes_card`,
  `m3_fin2_card`, `m3_fin2_classes_card`, `m3_fin2_simple_iff`, `m3_fin3_card`,
  `m3_fin3_classes_card`, `m3_fin3_no_simple`, `m3_card_one_two_three_counts`.
- **Monoid $M_4$ ($ab = b, ba = a$)**: `m4TableOfPair`, `isM4Pair`, `m4OmittedMixed2Action`,
  `m4_fin1_card`, `m4_fin1_classes_card`, `m4_fin2_card`, `m4_fin2_classes_card`,
  `m4_fin2_no_simple`, `m4_fin3_card`, `m4_fin3_classes_card`, `m4_fin3_no_simple`,
  `m4_card_one_two_three_counts`.

## Source correspondence

- `arXiv:2607.22946v1`, Section 4.3 (lines 551–682), Section 4.4 (lines 686–769), and
  Section 4.7 (lines 945–960).

## Formalization Notes

- Section 4.3, line 581 and Section 4.7, line 947 (`arXiv:2607.22946v1`): for $M_3$ on $|X| = 2$,
  the five listed isomorphism classes have orbit sizes $1 + 2 + 2 + 1 + 2 = 8$ actions ($5$ total,
  $3$ partial), whereas line 581 states `5 actions, 3 classes`; on $|X| = 3$, line 614 states
  `41 actions (22 total and 19 non-total partial)` and `10 isomorphism classes`, whereas the
  Global Summary table (line 947) lists only the total counts `22` and `5`.
- Section 4.4, lines 709–768 (`arXiv:2607.22946v1`): for $M_4$, non-trivial partial actions such
  as `m4OmittedMixed2Action` ($a \mapsto (x, \emptyset)$, $b \mapsto (x, x)$) are omitted from
  the tables on $|X| = 2$ and $|X| = 3$; the true counts are $10$ actions ($6$ classes) on $|X| = 2$
  and $77$ actions ($17$ classes) on $|X| = 3$.
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Section 4.3: Partial and Total Actions of $M_3$ -/

section MonoidM3Actions

/-- Expand a generator pair `(r₁, r₂)` (`r₁ = act a`, `r₂ = act b`) into an action table for
`MonoidM3`. -/
def m3TableOfPair {n : ℕ} (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    MonoidM3 → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .a => p.1
  | .b => p.2

/-- Computable Boolean characterization of valid `MonoidM3` generator pairs `(r₁, r₂)`. -/
def isM3Pair {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦
    (compOpt r₁ r₁ x == r₁ x) &&
    (compOpt r₁ r₂ x == r₁ x) &&
    (compOpt r₂ r₁ x == r₂ x) &&
    (compOpt r₂ r₂ x == r₂ x)

theorem isM3Pair_iff {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) :
    isM3Pair r₁ r₂ = true ↔
      ∀ x : Fin n, compOpt r₁ r₁ x = r₁ x ∧ compOpt r₁ r₂ x = r₁ x ∧
        compOpt r₂ r₁ x = r₂ x ∧ compOpt r₂ r₂ x = r₂ x := by
  simp [isM3Pair, List.all_eq_true, and_assoc]

theorem isActionTable_m3TableOfPair_iff {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    IsActionTable MonoidM3 n (m3TableOfPair p) ↔ isM3Pair p.1 p.2 = true := by
  rw [isActionTable_def, isM3Pair_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    exact ⟨by simpa [m3TableOfPair] using (hmul .a .a x).symm,
      by simpa [m3TableOfPair] using (hmul .a .b x).symm,
      by simpa [m3TableOfPair] using (hmul .b .a x).symm,
      by simpa [m3TableOfPair] using (hmul .b .b x).symm⟩
  · intro h
    refine ⟨fun _ ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [MonoidM3.one_mul, m3TableOfPair, m3TableOfPair, compOpt_some_left]
    · rw [MonoidM3.one_mul, m3TableOfPair, m3TableOfPair, compOpt_some_left]
    · rw [MonoidM3.mul_one, m3TableOfPair, m3TableOfPair, compOpt_some_right]
    · exact (h x).1.symm
    · exact (h x).2.1.symm
    · rw [MonoidM3.mul_one, m3TableOfPair, m3TableOfPair, compOpt_some_right]
    · exact (h x).2.2.1.symm
    · exact (h x).2.2.2.symm

lemma m3TableOfPair_eval {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    m3TableOfPair p .a = p.1 ∧ m3TableOfPair p .b = p.2 := ⟨rfl, rfl⟩

lemma m3TableOfPair_reconstruct {n : ℕ} (α : PartialMonoidAction MonoidM3 (Fin n)) :
    m3TableOfPair (toActionTable α .a, toActionTable α .b) = toActionTable α := by
  funext m x; cases m
  · exact ((toActionTable_isActionTable α).1 x).symm
  · rfl
  · rfl

lemma m3TableOfPair_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    conjTable σ (m3TableOfPair p) = m3TableOfPair (conjRow σ p.1, conjRow σ p.2) := by
  funext m y; cases m
  · rw [conjTable_apply, m3TableOfPair, m3TableOfPair]
    exact congrFun (conjRow_some σ) y
  · rfl
  · rfl

/-- The unique simple 2-element total action of `MonoidM3` (`a ↦ (y, y), b ↦ (x, x)`). -/
def m3Simple2Action : PartialMonoidAction MonoidM3 (Fin 2) :=
  ofActionTable (m3TableOfPair (fun _ ↦ some 1, fun _ ↦ some 0))
    ((isActionTable_m3TableOfPair_iff _).mpr (by decide))

theorem isTotal_m3Simple2Action : m3Simple2Action.IsTotal := by
  rw [m3Simple2Action, isTotal_ofActionTable_iff]; decide

theorem isSimple_m3Simple2Action : m3Simple2Action.IsSimple := by
  rw [m3Simple2Action, isSimple_ofActionTable2_iff]; decide

/-- There are `2` valid actions (`1` total, `1` partial) of `MonoidM3` on `Fin 1`, both simple. -/
theorem m3_fin1_card : Nat.card (PartialMonoidAction MonoidM3 (Fin 1)) = 2 := by
  let e1 := pairActionEquiv (M := MonoidM3) (n := 1) .a .b m3TableOfPair isM3Pair
    m3TableOfPair_eval isActionTable_m3TableOfPair_iff m3TableOfPair_reconstruct
  let e2 : { p : (Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1)) // isM3Pair p.1 p.2 = true } ≃
      { c : Fin 2 × Fin 2 // isM3Pair (row1Equiv c.1) (row1Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row1Equiv.symm row1Equiv.symm) fun p ↦ by
      simp [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM3` actions on `Fin 1`. -/
def m3Rep1 : List ((Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM3 (Fin 1)) ≃ Fin 2`. -/
noncomputable def m3Fin1ClassesEquiv : Quotient (isoSetoid MonoidM3 (Fin 1)) ≃ Fin 2 :=
  pairSmallClassifyEquiv .a .b m3TableOfPair isM3Pair m3TableOfPair_eval
    isActionTable_m3TableOfPair_iff m3TableOfPair_reconstruct m3TableOfPair_conj m3Rep1
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM3Pair (row1Equiv (row1Equiv.symm p.1)) (row1Equiv (row1Equiv.symm p.2)) = true := by
        simpa [row1Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 2, isM3Pair (row1Equiv a) (row1Equiv b) = true →
          ∃ k : Fin m3Rep1.length,
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = m3Rep1[k].1 ∧
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv b) = m3Rep1[k].2 := by decide
      obtain ⟨k, hk1, hk2⟩ := haux (row1Equiv.symm p.1) (row1Equiv.symm p.2) hp'
      rw [row1Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, 1, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 _
      rw [Subsingleton.elim σ 1, conjRow_one] at h1
      fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd (congrFun h1 0) (by decide))

/-- There are `2` isomorphism classes of partial monoid actions of `MonoidM3` on `Fin 1`. -/
theorem m3_fin1_classes_card : Nat.card (Quotient (isoSetoid MonoidM3 (Fin 1))) = 2 :=
  (Nat.card_congr m3Fin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Out of `81` candidate tables on `Fin 2`, `8` define valid partial monoid actions of
`MonoidM3` (`5` total, `3` partial). -/
theorem m3_fin2_card : Nat.card (PartialMonoidAction MonoidM3 (Fin 2)) = 8 := by
  let e1 := pairActionEquiv (M := MonoidM3) (n := 2) .a .b m3TableOfPair isM3Pair
    m3TableOfPair_eval isActionTable_m3TableOfPair_iff m3TableOfPair_reconstruct
  let e2 :
      { p : (Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2)) // isM3Pair p.1 p.2 = true } ≃
      { c : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        isM3Pair (row2Equiv c.1) (row2Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row2Equiv.symm row2Equiv.symm) fun p ↦ by
      simp [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM3` actions on `Fin 2`. -/
def m3Rep2 : List ((Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun | 0 => none | 1 => some 1, fun | 0 => none | 1 => some 1),
   (fun _ ↦ some 0, fun _ ↦ some 0),
   (fun _ ↦ some 0, fun _ ↦ some 1),
   (fun x ↦ some x, fun x ↦ some x)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM3 (Fin 2)) ≃ Fin 5`. -/
noncomputable def m3Fin2ClassesEquiv : Quotient (isoSetoid MonoidM3 (Fin 2)) ≃ Fin 5 :=
  pairSmallClassifyEquiv .a .b m3TableOfPair isM3Pair m3TableOfPair_eval
    isActionTable_m3TableOfPair_iff m3TableOfPair_reconstruct m3TableOfPair_conj m3Rep2
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM3Pair (row2Equiv (row2Equiv.symm p.1)) (row2Equiv (row2Equiv.symm p.2)) = true := by
        simpa [row2Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 3 × Fin 3, isM3Pair (row2Equiv a) (row2Equiv b) = true →
          ∃ (k : Fin m3Rep2.length) (j : Fin 2),
            conjRow (perm2 j) (row2Equiv a) = m3Rep2[k].1 ∧
            conjRow (perm2 j) (row2Equiv b) = m3Rep2[k].2 := by decide
      obtain ⟨k, j, hk1, hk2⟩ := haux (row2Equiv.symm p.1) (row2Equiv.symm p.2) hp'
      rw [row2Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, perm2 j, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
      have haux : ∀ a b : Fin m3Rep2.length, ∀ i : Fin 2,
          conjRow (perm2 i) m3Rep2[a].1 = m3Rep2[b].1 →
          conjRow (perm2 i) m3Rep2[a].2 = m3Rep2[b].2 → a = b := by decide
      exact haux k₁ k₂ j h1 h2)

/-- There are `5` isomorphism classes of partial monoid actions of `MonoidM3` on `Fin 2`. -/
theorem m3_fin2_classes_card : Nat.card (Quotient (isoSetoid MonoidM3 (Fin 2))) = 5 :=
  (Nat.card_congr m3Fin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Among the `5` isomorphism classes of `MonoidM3` actions on `Fin 2`, the unique simple class
is `k = 3` (`m3Simple2Action`). -/
theorem m3_fin2_simple_iff (q : Quotient (isoSetoid MonoidM3 (Fin 2))) :
    Quotient.lift (fun α : PartialMonoidAction MonoidM3 (Fin 2) ↦ α.IsSimple)
        (fun _ _ h ↦ propext (Classical.choice h).isSimple_iff) q ↔ m3Fin2ClassesEquiv q = 3 := by
  refine Quotient.inductionOn q fun α ↦ ?_
  let q0 : Quotient (isoSetoid MonoidM3 (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m3Fin2ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  simp only [Quotient.lift_mk]
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff]
  have hfin : ∀ k : Fin 5, isSimpleTable2 MonoidM3 (m3TableOfPair m3Rep2[k]) = true ↔ k = 3 := by
    decide
  exact hfin (m3Fin2ClassesEquiv q0)

private lemma isM3Pair_isIdem3 {r₁ r₂ : Fin 3 → Option (Fin 3)} (h : isM3Pair r₁ r₂ = true) :
    isIdem3 r₁ = true := by
  rw [isIdem3_iff]; intro x; exact ((isM3Pair_iff r₁ r₂).mp h x).1

/-- Fiber representatives for `b = act b` over the `7` idempotent `S_3`-orbits on `Fin 3`. -/
def m3FiberReps3 : Fin 7 → List (Fin 3 → Option (Fin 3))
  | 0 => [fun _ ↦ none]
  | 1 => [fun | 0 => none | 1 => none | 2 => some 2]
  | 2 => [fun | 0 => none | 1 => some 1 | 2 => some 1,
          fun | 0 => none | 1 => some 2 | 2 => some 2]
  | 3 => [fun | 0 => none | 1 => some 1 | 2 => some 2]
  | 4 => [fun _ ↦ some 0, fun _ ↦ some 1]
  | 5 => [fun | 0 => some 0 | 1 => some 0 | 2 => some 2,
          fun | 0 => some 1 | 1 => some 1 | 2 => some 2]
  | 6 => [fun x ↦ some x]

/-- Explicit bijection
`Quotient (isoSetoid MonoidM3 (Fin 3)) ≃ Σ j : Fin 7, Fin (m3FiberReps3 j).length`
(`1 + 1 + 2 + 1 + 2 + 2 + 1 = 10` isomorphism classes). -/
noncomputable def m3Fin3ClassesEquiv :
    Quotient (isoSetoid MonoidM3 (Fin 3)) ≃ Σ j : Fin 7, Fin (m3FiberReps3 j).length :=
  pairClassifyEquiv .a .b m3TableOfPair isM3Pair m3TableOfPair_eval
    isActionTable_m3TableOfPair_iff m3TableOfPair_reconstruct m3TableOfPair_conj
    idem3Rep idem3_orbit_disjoint m3FiberReps3
    (by intro j; fin_cases j <;> decide)
    (by
      rintro ⟨⟨r₁, r₂⟩, hp⟩
      let q := idem3OrbitEquiv.symm ⟨r₁, isM3Pair_isIdem3 hp⟩
      let σ₀ := perm3 (idem3OrbitPerm q.1 q.2)
      have h1 : conjRow σ₀ (idem3Rep q.1) = r₁ :=
        congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨r₁, isM3Pair_isIdem3 hp⟩)
      have h1' : conjRow σ₀⁻¹ r₁ = idem3Rep q.1 := ((conjRow_eq_iff σ₀ _ _).mp h1).symm
      have hrow : row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) = conjRow σ₀⁻¹ r₂ :=
        row3Equiv.right_inv _
      have hp' :
          isM3Pair (idem3Rep q.1) (row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂))) = true := by
        rw [hrow, ← h1', ← isActionTable_m3TableOfPair_iff (conjRow σ₀⁻¹ r₁, conjRow σ₀⁻¹ r₂),
          ← m3TableOfPair_conj σ₀⁻¹ (r₁, r₂), isActionTable_conjTable_iff,
          isActionTable_m3TableOfPair_iff]
        exact hp
      have hfib : ∀ (j : Fin 7) (c : Fin 4 × Fin 4 × Fin 4),
          isM3Pair (idem3Rep j) (row3OfTriple c) = true →
          ∃ (k : Fin (m3FiberReps3 j).length) (i : Fin 6),
            conjRow (perm3 i) (idem3Rep j) = idem3Rep j ∧
            conjRow (perm3 i) (row3OfTriple c) = (m3FiberReps3 j)[k] := by
        intro j; fin_cases j <;> decide
      obtain ⟨k, i, hi1, hi2⟩ := hfib q.1 (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) hp'
      rw [hrow] at hi2
      refine ⟨q.1, k, perm3 i * σ₀⁻¹, ?_, ?_⟩
      · rw [conjRow_mul, h1', hi1]
      · rw [conjRow_mul, hi2])
    (by
      intro j k₁ k₂ σ h1 h2
      obtain ⟨i, rfl⟩ := perm3Equiv.surjective σ
      have haux : ∀ (a : Fin 7) (x y : Fin (m3FiberReps3 a).length) (τ : Fin 6),
          conjRow (perm3 τ) (idem3Rep a) = idem3Rep a →
          conjRow (perm3 τ) (m3FiberReps3 a)[x] = (m3FiberReps3 a)[y] → x = y := by
        intro a; fin_cases a <;> decide
      exact haux j k₁ k₂ i h1 h2)

/-- Out of `4096` candidate tables on `Fin 3`, `41` define valid partial monoid actions of
`MonoidM3` (`22` total, `19` partial). -/
theorem m3_fin3_card : Nat.card (PartialMonoidAction MonoidM3 (Fin 3)) = 41 := by
  let e1 := pairActionEquiv (M := MonoidM3) (n := 3) .a .b m3TableOfPair isM3Pair
    m3TableOfPair_eval isActionTable_m3TableOfPair_iff m3TableOfPair_reconstruct
  let e2 := idem3FiberEquiv isM3Pair
    (fun σ r₁ r₂ ↦ by
      rw [Bool.eq_iff_iff]
      have h1 := isActionTable_m3TableOfPair_iff (conjRow σ r₁, conjRow σ r₂)
      have h2 := isActionTable_m3TableOfPair_iff (r₁, r₂)
      rw [← m3TableOfPair_conj σ (r₁, r₂), isActionTable_conjTable_iff] at h1
      exact h1.symm.trans h2)
    (fun _ _ h ↦ isM3Pair_isIdem3 h)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `10` isomorphism classes of partial monoid actions of `MonoidM3` on `Fin 3`
(`5` total, `5` partial). -/
theorem m3_fin3_classes_card : Nat.card (Quotient (isoSetoid MonoidM3 (Fin 3))) = 10 :=
  (Nat.card_congr m3Fin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM3` on `Fin 3` is simple. -/
theorem m3_fin3_no_simple (α : PartialMonoidAction MonoidM3 (Fin 3)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM3 (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m3Fin3ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff]
  have hfin : ∀ (j : Fin 7) (k : Fin (m3FiberReps3 j).length),
      ¬ isSimpleTable3 MonoidM3 (m3TableOfPair (idem3Rep j, (m3FiberReps3 j)[k])) = true := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  exact hfin (m3Fin3ClassesEquiv q0).1 (m3Fin3ClassesEquiv q0).2

end MonoidM3Actions

/-! ### Section 4.4: Partial and Total Actions of $M_4$ -/

section MonoidM4Actions

/-- Expand a generator pair `(r₁, r₂)` (`r₁ = act a`, `r₂ = act b`) into an action table for
`MonoidM4`. -/
def m4TableOfPair {n : ℕ} (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    MonoidM4 → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .a => p.1
  | .b => p.2

/-- Computable Boolean characterization of valid `MonoidM4` generator pairs `(r₁, r₂)`. -/
def isM4Pair {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦
    (compOpt r₁ r₁ x == r₁ x) &&
    (compOpt r₁ r₂ x == r₂ x) &&
    (compOpt r₂ r₁ x == r₁ x) &&
    (compOpt r₂ r₂ x == r₂ x)

theorem isM4Pair_iff {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) :
    isM4Pair r₁ r₂ = true ↔
      ∀ x : Fin n, compOpt r₁ r₁ x = r₁ x ∧ compOpt r₁ r₂ x = r₂ x ∧
        compOpt r₂ r₁ x = r₁ x ∧ compOpt r₂ r₂ x = r₂ x := by
  simp [isM4Pair, List.all_eq_true, and_assoc]

theorem isActionTable_m4TableOfPair_iff {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    IsActionTable MonoidM4 n (m4TableOfPair p) ↔ isM4Pair p.1 p.2 = true := by
  rw [isActionTable_def, isM4Pair_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    exact ⟨by simpa [m4TableOfPair] using (hmul .a .a x).symm,
      by simpa [m4TableOfPair] using (hmul .a .b x).symm,
      by simpa [m4TableOfPair] using (hmul .b .a x).symm,
      by simpa [m4TableOfPair] using (hmul .b .b x).symm⟩
  · intro h
    refine ⟨fun _ ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [MonoidM4.one_mul, m4TableOfPair, m4TableOfPair, compOpt_some_left]
    · rw [MonoidM4.one_mul, m4TableOfPair, m4TableOfPair, compOpt_some_left]
    · rw [MonoidM4.mul_one, m4TableOfPair, m4TableOfPair, compOpt_some_right]
    · exact (h x).1.symm
    · exact (h x).2.1.symm
    · rw [MonoidM4.mul_one, m4TableOfPair, m4TableOfPair, compOpt_some_right]
    · exact (h x).2.2.1.symm
    · exact (h x).2.2.2.symm

lemma m4TableOfPair_eval {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    m4TableOfPair p .a = p.1 ∧ m4TableOfPair p .b = p.2 := ⟨rfl, rfl⟩

lemma m4TableOfPair_reconstruct {n : ℕ} (α : PartialMonoidAction MonoidM4 (Fin n)) :
    m4TableOfPair (toActionTable α .a, toActionTable α .b) = toActionTable α := by
  funext m x; cases m
  · exact ((toActionTable_isActionTable α).1 x).symm
  · rfl
  · rfl

lemma m4TableOfPair_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    conjTable σ (m4TableOfPair p) = m4TableOfPair (conjRow σ p.1, conjRow σ p.2) := by
  funext m y; cases m
  · rw [conjTable_apply, m4TableOfPair, m4TableOfPair]
    exact congrFun (conjRow_some σ) y
  · rfl
  · rfl

/-- Genuine non-trivial partial action of `MonoidM4` on `Fin 2` (`a ↦ (x, ∅), b ↦ (x, x)`),
omitted from Section 4.4 of `arXiv:2607.22946v1`. -/
def m4OmittedMixed2Action : PartialMonoidAction MonoidM4 (Fin 2) :=
  ofActionTable (m4TableOfPair (fun | 0 => some 0 | 1 => none, fun _ ↦ some 0))
    ((isActionTable_m4TableOfPair_iff _).mpr (by decide))

theorem not_isTotal_m4OmittedMixed2Action : ¬ m4OmittedMixed2Action.IsTotal := by
  rw [m4OmittedMixed2Action, isTotal_ofActionTable_iff]; decide

theorem isIndecomposable_m4OmittedMixed2Action : m4OmittedMixed2Action.IsIndecomposable := by
  rw [m4OmittedMixed2Action, isIndecomposable_ofActionTable2_iff]; decide

/-- There are `2` valid actions (`1` total, `1` partial) of `MonoidM4` on `Fin 1`, both simple. -/
theorem m4_fin1_card : Nat.card (PartialMonoidAction MonoidM4 (Fin 1)) = 2 := by
  let e1 := pairActionEquiv (M := MonoidM4) (n := 1) .a .b m4TableOfPair isM4Pair
    m4TableOfPair_eval isActionTable_m4TableOfPair_iff m4TableOfPair_reconstruct
  let e2 : { p : (Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1)) // isM4Pair p.1 p.2 = true } ≃
      { c : Fin 2 × Fin 2 // isM4Pair (row1Equiv c.1) (row1Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row1Equiv.symm row1Equiv.symm) fun p ↦ by
      simp [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM4` actions on `Fin 1`. -/
def m4Rep1 : List ((Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM4 (Fin 1)) ≃ Fin 2`. -/
noncomputable def m4Fin1ClassesEquiv : Quotient (isoSetoid MonoidM4 (Fin 1)) ≃ Fin 2 :=
  pairSmallClassifyEquiv .a .b m4TableOfPair isM4Pair m4TableOfPair_eval
    isActionTable_m4TableOfPair_iff m4TableOfPair_reconstruct m4TableOfPair_conj m4Rep1
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM4Pair (row1Equiv (row1Equiv.symm p.1)) (row1Equiv (row1Equiv.symm p.2)) = true := by
        simpa [row1Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 2, isM4Pair (row1Equiv a) (row1Equiv b) = true →
          ∃ k : Fin m4Rep1.length,
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = m4Rep1[k].1 ∧
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv b) = m4Rep1[k].2 := by decide
      obtain ⟨k, hk1, hk2⟩ := haux (row1Equiv.symm p.1) (row1Equiv.symm p.2) hp'
      rw [row1Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, 1, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 _
      rw [Subsingleton.elim σ 1, conjRow_one] at h1
      fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd (congrFun h1 0) (by decide))

/-- There are `2` isomorphism classes of partial monoid actions of `MonoidM4` on `Fin 1`. -/
theorem m4_fin1_classes_card : Nat.card (Quotient (isoSetoid MonoidM4 (Fin 1))) = 2 :=
  (Nat.card_congr m4Fin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Out of `81` candidate tables on `Fin 2`, `10` define valid partial monoid actions of
`MonoidM4` (`3` total, `7` partial). -/
theorem m4_fin2_card : Nat.card (PartialMonoidAction MonoidM4 (Fin 2)) = 10 := by
  let e1 := pairActionEquiv (M := MonoidM4) (n := 2) .a .b m4TableOfPair isM4Pair
    m4TableOfPair_eval isActionTable_m4TableOfPair_iff m4TableOfPair_reconstruct
  let e2 :
      { p : (Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2)) // isM4Pair p.1 p.2 = true } ≃
      { c : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        isM4Pair (row2Equiv c.1) (row2Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row2Equiv.symm row2Equiv.symm) fun p ↦ by
      simp [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM4` actions on `Fin 2`. -/
def m4Rep2 : List ((Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun | 0 => none | 1 => some 1, fun | 0 => none | 1 => some 1),
   (fun | 0 => none | 1 => some 1, fun _ ↦ some 1),
   (fun _ ↦ some 0, fun | 0 => some 0 | 1 => none),
   (fun _ ↦ some 0, fun _ ↦ some 0),
   (fun x ↦ some x, fun x ↦ some x)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM4 (Fin 2)) ≃ Fin 6`. -/
noncomputable def m4Fin2ClassesEquiv : Quotient (isoSetoid MonoidM4 (Fin 2)) ≃ Fin 6 :=
  pairSmallClassifyEquiv .a .b m4TableOfPair isM4Pair m4TableOfPair_eval
    isActionTable_m4TableOfPair_iff m4TableOfPair_reconstruct m4TableOfPair_conj m4Rep2
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM4Pair (row2Equiv (row2Equiv.symm p.1)) (row2Equiv (row2Equiv.symm p.2)) = true := by
        simpa [row2Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 3 × Fin 3, isM4Pair (row2Equiv a) (row2Equiv b) = true →
          ∃ (k : Fin m4Rep2.length) (j : Fin 2),
            conjRow (perm2 j) (row2Equiv a) = m4Rep2[k].1 ∧
            conjRow (perm2 j) (row2Equiv b) = m4Rep2[k].2 := by decide
      obtain ⟨k, j, hk1, hk2⟩ := haux (row2Equiv.symm p.1) (row2Equiv.symm p.2) hp'
      rw [row2Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, perm2 j, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
      have haux : ∀ a b : Fin m4Rep2.length, ∀ i : Fin 2,
          conjRow (perm2 i) m4Rep2[a].1 = m4Rep2[b].1 →
          conjRow (perm2 i) m4Rep2[a].2 = m4Rep2[b].2 → a = b := by decide
      exact haux k₁ k₂ j h1 h2)

/-- There are `6` isomorphism classes of partial monoid actions of `MonoidM4` on `Fin 2`. -/
theorem m4_fin2_classes_card : Nat.card (Quotient (isoSetoid MonoidM4 (Fin 2))) = 6 :=
  (Nat.card_congr m4Fin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM4` on `Fin 2` is simple. -/
theorem m4_fin2_no_simple (α : PartialMonoidAction MonoidM4 (Fin 2)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM4 (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m4Fin2ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff]
  have hfin : ∀ k : Fin 6, ¬ isSimpleTable2 MonoidM4 (m4TableOfPair m4Rep2[k]) = true := by
    decide
  exact hfin (m4Fin2ClassesEquiv q0)

private lemma isM4Pair_isIdem3 {r₁ r₂ : Fin 3 → Option (Fin 3)} (h : isM4Pair r₁ r₂ = true) :
    isIdem3 r₁ = true := by
  rw [isIdem3_iff]; intro x; exact ((isM4Pair_iff r₁ r₂).mp h x).1

/-- Fiber representatives for `b = act b` over the `7` idempotent `S_3`-orbits on `Fin 3`. -/
def m4FiberReps3 : Fin 7 → List (Fin 3 → Option (Fin 3))
  | 0 => [fun _ ↦ none]
  | 1 => [fun | 0 => none | 1 => none | 2 => some 2,
          fun | 0 => none | 1 => some 2 | 2 => some 2,
          fun _ ↦ some 2]
  | 2 => [fun | 0 => none | 1 => some 1 | 2 => none,
          fun | 0 => none | 1 => some 1 | 2 => some 1,
          fun | 0 => some 1 | 1 => some 1 | 2 => none,
          fun _ ↦ some 1]
  | 3 => [fun | 0 => none | 1 => some 1 | 2 => some 2,
          fun | 0 => some 1 | 1 => some 1 | 2 => some 2]
  | 4 => [fun | 0 => some 0 | 1 => none | 2 => none,
          fun | 0 => some 0 | 1 => none | 2 => some 0,
          fun _ ↦ some 0]
  | 5 => [fun | 0 => some 0 | 1 => none | 2 => some 2,
          fun | 0 => some 0 | 1 => some 0 | 2 => some 2,
          fun | 0 => some 0 | 1 => some 2 | 2 => some 2]
  | 6 => [fun x ↦ some x]

/-- Explicit bijection
`Quotient (isoSetoid MonoidM4 (Fin 3)) ≃ Σ j : Fin 7, Fin (m4FiberReps3 j).length`
(`1 + 3 + 4 + 2 + 3 + 3 + 1 = 17` isomorphism classes). -/
noncomputable def m4Fin3ClassesEquiv :
    Quotient (isoSetoid MonoidM4 (Fin 3)) ≃ Σ j : Fin 7, Fin (m4FiberReps3 j).length :=
  pairClassifyEquiv .a .b m4TableOfPair isM4Pair m4TableOfPair_eval
    isActionTable_m4TableOfPair_iff m4TableOfPair_reconstruct m4TableOfPair_conj
    idem3Rep idem3_orbit_disjoint m4FiberReps3
    (by intro j; fin_cases j <;> decide)
    (by
      rintro ⟨⟨r₁, r₂⟩, hp⟩
      let q := idem3OrbitEquiv.symm ⟨r₁, isM4Pair_isIdem3 hp⟩
      let σ₀ := perm3 (idem3OrbitPerm q.1 q.2)
      have h1 : conjRow σ₀ (idem3Rep q.1) = r₁ :=
        congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨r₁, isM4Pair_isIdem3 hp⟩)
      have h1' : conjRow σ₀⁻¹ r₁ = idem3Rep q.1 := ((conjRow_eq_iff σ₀ _ _).mp h1).symm
      have hrow : row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) = conjRow σ₀⁻¹ r₂ :=
        row3Equiv.right_inv _
      have hp' :
          isM4Pair (idem3Rep q.1) (row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂))) = true := by
        rw [hrow, ← h1', ← isActionTable_m4TableOfPair_iff (conjRow σ₀⁻¹ r₁, conjRow σ₀⁻¹ r₂),
          ← m4TableOfPair_conj σ₀⁻¹ (r₁, r₂), isActionTable_conjTable_iff,
          isActionTable_m4TableOfPair_iff]
        exact hp
      have hfib : ∀ (j : Fin 7) (c : Fin 4 × Fin 4 × Fin 4),
          isM4Pair (idem3Rep j) (row3OfTriple c) = true →
          ∃ (k : Fin (m4FiberReps3 j).length) (i : Fin 6),
            conjRow (perm3 i) (idem3Rep j) = idem3Rep j ∧
            conjRow (perm3 i) (row3OfTriple c) = (m4FiberReps3 j)[k] := by
        intro j; fin_cases j <;> decide
      obtain ⟨k, i, hi1, hi2⟩ := hfib q.1 (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) hp'
      rw [hrow] at hi2
      refine ⟨q.1, k, perm3 i * σ₀⁻¹, ?_, ?_⟩
      · rw [conjRow_mul, h1', hi1]
      · rw [conjRow_mul, hi2])
    (by
      intro j k₁ k₂ σ h1 h2
      obtain ⟨i, rfl⟩ := perm3Equiv.surjective σ
      have haux : ∀ (a : Fin 7) (x y : Fin (m4FiberReps3 a).length) (τ : Fin 6),
          conjRow (perm3 τ) (idem3Rep a) = idem3Rep a →
          conjRow (perm3 τ) (m4FiberReps3 a)[x] = (m4FiberReps3 a)[y] → x = y := by
        intro a; fin_cases a <;> decide
      exact haux j k₁ k₂ i h1 h2)

/-- Out of `4096` candidate tables on `Fin 3`, `77` define valid partial monoid actions of
`MonoidM4` (`16` total, `61` partial). -/
theorem m4_fin3_card : Nat.card (PartialMonoidAction MonoidM4 (Fin 3)) = 77 := by
  let e1 := pairActionEquiv (M := MonoidM4) (n := 3) .a .b m4TableOfPair isM4Pair
    m4TableOfPair_eval isActionTable_m4TableOfPair_iff m4TableOfPair_reconstruct
  let e2 := idem3FiberEquiv isM4Pair
    (fun σ r₁ r₂ ↦ by
      rw [Bool.eq_iff_iff]
      have h1 := isActionTable_m4TableOfPair_iff (conjRow σ r₁, conjRow σ r₂)
      have h2 := isActionTable_m4TableOfPair_iff (r₁, r₂)
      rw [← m4TableOfPair_conj σ (r₁, r₂), isActionTable_conjTable_iff] at h1
      exact h1.symm.trans h2)
    (fun _ _ h ↦ isM4Pair_isIdem3 h)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `17` isomorphism classes of partial monoid actions of `MonoidM4` on `Fin 3`. -/
theorem m4_fin3_classes_card : Nat.card (Quotient (isoSetoid MonoidM4 (Fin 3))) = 17 :=
  (Nat.card_congr m4Fin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM4` on `Fin 3` is simple. -/
theorem m4_fin3_no_simple (α : PartialMonoidAction MonoidM4 (Fin 3)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM4 (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m4Fin3ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff]
  have hfin : ∀ (j : Fin 7) (k : Fin (m4FiberReps3 j).length),
      ¬ isSimpleTable3 MonoidM4 (m4TableOfPair (idem3Rep j, (m4FiberReps3 j)[k])) = true := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  exact hfin (m4Fin3ClassesEquiv q0).1 (m4Fin3ClassesEquiv q0).2

end MonoidM4Actions

/-! ### Arbitrary-Carrier Summary Counts for $M_3$ and $M_4$ -/

section M3M4ArbitraryCarrier

/-- Arbitrary-carrier counts for `MonoidM3` on finite sets of cardinalities `1`, `2`, and `3`. -/
theorem m3_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction MonoidM3 X) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM3 X)) = 2) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction MonoidM3 X) = 8 ∧
      Nat.card (Quotient (isoSetoid MonoidM3 X)) = 5) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction MonoidM3 X) = 41 ∧
      Nat.card (Quotient (isoSetoid MonoidM3 X)) = 10) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m3_fin1_card, m3_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m3_fin2_card, m3_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m3_fin3_card, m3_fin3_classes_card⟩

/-- Arbitrary-carrier counts for `MonoidM4` on finite sets of cardinalities `1`, `2`, and `3`. -/
theorem m4_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction MonoidM4 X) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM4 X)) = 2) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction MonoidM4 X) = 10 ∧
      Nat.card (Quotient (isoSetoid MonoidM4 X)) = 6) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction MonoidM4 X) = 77 ∧
      Nat.card (Quotient (isoSetoid MonoidM4 X)) = 17) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m4_fin1_card, m4_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m4_fin2_card, m4_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m4_fin3_card, m4_fin3_classes_card⟩

end M3M4ArbitraryCarrier

end Papers.arxiv_2607_22946

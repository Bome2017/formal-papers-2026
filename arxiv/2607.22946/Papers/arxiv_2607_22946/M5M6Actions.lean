module

public import Papers.arxiv_2607_22946.Monoids
public import Papers.arxiv_2607_22946.OrbitReduction

/-!
# Partial and Total Actions of Monoids $M_5$ and $M_6$

Complete classification of all partial and total monoid actions of `MonoidM5` ($a^2 = b$, $b$
absorbing) and `MonoidM6` ($\{1\} \sqcup \mathbb{Z}_2$) on finite sets of cardinalities $1$, $2$,
and $3$, along with canonical realizations (`m5OmittedPartial2Action`, `m6Simple2Action`), exact
isomorphism-class counts, and discrepancy witnesses for Sections 4.5, 4.6, and 4.7 of
`arXiv:2607.22946v1`.

## Main declarations

- **Monoid $M_5$ ($a^2 = b$, $b$ absorbing)**: `m5TableOfPair`, `isM5Pair`,
  `m5OmittedPartial2Action`, `m5_fin1_card`, `m5_fin1_classes_card`, `m5_fin2_card`,
  `m5_fin2_classes_card`, `m5_fin2_no_simple`, `m5_fin3_card`, `m5_fin3_classes_card`,
  `m5_fin3_no_simple`, `m5_card_one_two_three_counts`.
- **Monoid $M_6$ ($\{1\} \sqcup \mathbb{Z}_2$)**: `m6TableOfPair`, `isM6Pair`, `m6Simple2Action`,
  `isTotal_m6Simple2Action`, `isSimple_m6Simple2Action`, `m6_fin1_card`, `m6_fin1_classes_card`,
  `m6_fin2_card`, `m6_fin2_classes_card`, `m6_fin2_simple_iff`, `m6_fin3_card`,
  `m6_fin3_classes_card`, `m6_fin3_no_simple`, `m6_card_one_two_three_counts`.

## Source correspondence

- `arXiv:2607.22946v1`, Section 4.5 (lines 771–838), Section 4.6 (lines 840–927), and
  Section 4.7 (lines 961–968).

## Formalization Notes

- Section 4.5, lines 794–837 (`arXiv:2607.22946v1`): for $M_5$, non-trivial partial actions such
  as `m5OmittedPartial2Action` ($a \mapsto (\emptyset, x)$, $b \mapsto (\emptyset, \emptyset)$)
  are omitted from the tables on $|X| = 2$ and $|X| = 3$; the true counts are $8$ actions
  ($5$ classes) on $|X| = 2$ and $44$ actions ($11$ classes) on $|X| = 3$.
- Section 4.6, lines 863–926 (`arXiv:2607.22946v1`): for $M_6$, partial actions where $a$ is not
  total (e.g. $a \mapsto (\emptyset, y)$, $b \mapsto (\emptyset, y)$ on $|X| = 2$) are omitted;
  the true counts are $7$ actions ($5$ classes) on $|X| = 2$ and $35$ actions ($10$ classes) on
  $|X| = 3$.
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Section 4.5: Partial and Total Actions of $M_5$ -/

section MonoidM5Actions

/-- Expand a generator pair `(r₁, r₂)` (`r₁ = act a`, `r₂ = act b`) into an action table for
`MonoidM5`. -/
def m5TableOfPair {n : ℕ} (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    MonoidM5 → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .a => p.1
  | .b => p.2

/-- Computable Boolean characterization of valid `MonoidM5` generator pairs `(r₁, r₂)`. -/
def isM5Pair {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦
    (compOpt r₁ r₁ x == r₂ x) &&
    (compOpt r₁ r₂ x == r₂ x) &&
    (compOpt r₂ r₁ x == r₂ x) &&
    (compOpt r₂ r₂ x == r₂ x)

theorem isM5Pair_iff {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) :
    isM5Pair r₁ r₂ = true ↔
      ∀ x : Fin n, compOpt r₁ r₁ x = r₂ x ∧ compOpt r₁ r₂ x = r₂ x ∧
        compOpt r₂ r₁ x = r₂ x ∧ compOpt r₂ r₂ x = r₂ x := by
  simp [isM5Pair, List.all_eq_true, and_assoc]

theorem isActionTable_m5TableOfPair_iff {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    IsActionTable MonoidM5 n (m5TableOfPair p) ↔ isM5Pair p.1 p.2 = true := by
  rw [isActionTable_def, isM5Pair_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    exact ⟨by simpa [m5TableOfPair] using (hmul .a .a x).symm,
      by simpa [m5TableOfPair] using (hmul .a .b x).symm,
      by simpa [m5TableOfPair] using (hmul .b .a x).symm,
      by simpa [m5TableOfPair] using (hmul .b .b x).symm⟩
  · intro h
    refine ⟨fun _ ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [MonoidM5.one_mul, m5TableOfPair, m5TableOfPair, compOpt_some_left]
    · rw [MonoidM5.one_mul, m5TableOfPair, m5TableOfPair, compOpt_some_left]
    · rw [MonoidM5.mul_one, m5TableOfPair, m5TableOfPair, compOpt_some_right]
    · exact (h x).1.symm
    · exact (h x).2.1.symm
    · rw [MonoidM5.mul_one, m5TableOfPair, m5TableOfPair, compOpt_some_right]
    · exact (h x).2.2.1.symm
    · exact (h x).2.2.2.symm

lemma m5TableOfPair_eval {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    m5TableOfPair p .a = p.1 ∧ m5TableOfPair p .b = p.2 := ⟨rfl, rfl⟩

lemma m5TableOfPair_reconstruct {n : ℕ} (α : PartialMonoidAction MonoidM5 (Fin n)) :
    m5TableOfPair (toActionTable α .a, toActionTable α .b) = toActionTable α := by
  funext m x; cases m
  · exact ((toActionTable_isActionTable α).1 x).symm
  · rfl
  · rfl

lemma m5TableOfPair_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    conjTable σ (m5TableOfPair p) = m5TableOfPair (conjRow σ p.1, conjRow σ p.2) := by
  funext m y; cases m
  · rw [conjTable_apply, m5TableOfPair, m5TableOfPair]
    exact congrFun (conjRow_some σ) y
  · rfl
  · rfl

/-- Genuine non-trivial partial action of `MonoidM5` on `Fin 2` (`a ↦ (∅, x), b ↦ (∅, ∅)`),
omitted from Section 4.5 of `arXiv:2607.22946v1`. -/
def m5OmittedPartial2Action : PartialMonoidAction MonoidM5 (Fin 2) :=
  ofActionTable (m5TableOfPair (fun | 0 => none | 1 => some 0, fun _ ↦ none))
    ((isActionTable_m5TableOfPair_iff _).mpr (by decide))

theorem not_isTotal_m5OmittedPartial2Action : ¬ m5OmittedPartial2Action.IsTotal := by
  rw [m5OmittedPartial2Action, isTotal_ofActionTable_iff]; decide

theorem isIndecomposable_m5OmittedPartial2Action : m5OmittedPartial2Action.IsIndecomposable := by
  rw [m5OmittedPartial2Action, isIndecomposable_ofActionTable2_iff]; decide

/-- There are `2` valid actions (`1` total, `1` partial) of `MonoidM5` on `Fin 1`, both simple. -/
theorem m5_fin1_card : Nat.card (PartialMonoidAction MonoidM5 (Fin 1)) = 2 := by
  let e1 := pairActionEquiv (M := MonoidM5) (n := 1) .a .b m5TableOfPair isM5Pair
    m5TableOfPair_eval isActionTable_m5TableOfPair_iff m5TableOfPair_reconstruct
  let e2 : { p : (Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1)) // isM5Pair p.1 p.2 = true } ≃
      { c : Fin 2 × Fin 2 // isM5Pair (row1Equiv c.1) (row1Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row1Equiv.symm row1Equiv.symm) fun p ↦ by
      simp [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM5` actions on `Fin 1`. -/
def m5Rep1 : List ((Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM5 (Fin 1)) ≃ Fin 2`. -/
noncomputable def m5Fin1ClassesEquiv : Quotient (isoSetoid MonoidM5 (Fin 1)) ≃ Fin 2 :=
  pairSmallClassifyEquiv .a .b m5TableOfPair isM5Pair m5TableOfPair_eval
    isActionTable_m5TableOfPair_iff m5TableOfPair_reconstruct m5TableOfPair_conj m5Rep1
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM5Pair (row1Equiv (row1Equiv.symm p.1)) (row1Equiv (row1Equiv.symm p.2)) = true := by
        simpa [row1Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 2, isM5Pair (row1Equiv a) (row1Equiv b) = true →
          ∃ k : Fin m5Rep1.length,
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = m5Rep1[k].1 ∧
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv b) = m5Rep1[k].2 := by decide
      obtain ⟨k, hk1, hk2⟩ := haux (row1Equiv.symm p.1) (row1Equiv.symm p.2) hp'
      rw [row1Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, 1, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 _
      rw [Subsingleton.elim σ 1, conjRow_one] at h1
      fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd (congrFun h1 0) (by decide))

/-- There are `2` isomorphism classes of partial monoid actions of `MonoidM5` on `Fin 1`. -/
theorem m5_fin1_classes_card : Nat.card (Quotient (isoSetoid MonoidM5 (Fin 1))) = 2 :=
  (Nat.card_congr m5Fin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Out of `81` candidate tables on `Fin 2`, `8` define valid partial monoid actions of
`MonoidM5` (`3` total, `5` partial). -/
theorem m5_fin2_card : Nat.card (PartialMonoidAction MonoidM5 (Fin 2)) = 8 := by
  let e1 := pairActionEquiv (M := MonoidM5) (n := 2) .a .b m5TableOfPair isM5Pair
    m5TableOfPair_eval isActionTable_m5TableOfPair_iff m5TableOfPair_reconstruct
  let e2 :
      { p : (Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2)) // isM5Pair p.1 p.2 = true } ≃
      { c : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        isM5Pair (row2Equiv c.1) (row2Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row2Equiv.symm row2Equiv.symm) fun p ↦ by
      simp [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM5` actions on `Fin 2`. -/
def m5Rep2 : List ((Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun | 0 => none | 1 => some 0, fun _ ↦ none),
   (fun | 0 => none | 1 => some 1, fun | 0 => none | 1 => some 1),
   (fun _ ↦ some 0, fun _ ↦ some 0),
   (fun x ↦ some x, fun x ↦ some x)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM5 (Fin 2)) ≃ Fin 5`. -/
noncomputable def m5Fin2ClassesEquiv : Quotient (isoSetoid MonoidM5 (Fin 2)) ≃ Fin 5 :=
  pairSmallClassifyEquiv .a .b m5TableOfPair isM5Pair m5TableOfPair_eval
    isActionTable_m5TableOfPair_iff m5TableOfPair_reconstruct m5TableOfPair_conj m5Rep2
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM5Pair (row2Equiv (row2Equiv.symm p.1)) (row2Equiv (row2Equiv.symm p.2)) = true := by
        simpa [row2Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 3 × Fin 3, isM5Pair (row2Equiv a) (row2Equiv b) = true →
          ∃ (k : Fin m5Rep2.length) (j : Fin 2),
            conjRow (perm2 j) (row2Equiv a) = m5Rep2[k].1 ∧
            conjRow (perm2 j) (row2Equiv b) = m5Rep2[k].2 := by decide
      obtain ⟨k, j, hk1, hk2⟩ := haux (row2Equiv.symm p.1) (row2Equiv.symm p.2) hp'
      rw [row2Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, perm2 j, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
      have haux : ∀ a b : Fin m5Rep2.length, ∀ i : Fin 2,
          conjRow (perm2 i) m5Rep2[a].1 = m5Rep2[b].1 →
          conjRow (perm2 i) m5Rep2[a].2 = m5Rep2[b].2 → a = b := by decide
      exact haux k₁ k₂ j h1 h2)

/-- There are `5` isomorphism classes of partial monoid actions of `MonoidM5` on `Fin 2`. -/
theorem m5_fin2_classes_card : Nat.card (Quotient (isoSetoid MonoidM5 (Fin 2))) = 5 :=
  (Nat.card_congr m5Fin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM5` on `Fin 2` is simple. -/
theorem m5_fin2_no_simple (α : PartialMonoidAction MonoidM5 (Fin 2)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM5 (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m5Fin2ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff]
  have hfin : ∀ k : Fin 5, ¬ isSimpleTable2 MonoidM5 (m5TableOfPair m5Rep2[k]) = true := by
    decide
  exact hfin (m5Fin2ClassesEquiv q0)

private lemma isM5Pair_isIdem3_snd {r₁ r₂ : Fin 3 → Option (Fin 3)} (h : isM5Pair r₁ r₂ = true) :
    isIdem3 r₂ = true := by
  rw [isIdem3_iff]; intro x; exact ((isM5Pair_iff r₁ r₂).mp h x).2.2.2

/-- Fiber representatives for `a = act a` over the `7` idempotent `S_3`-orbits of `b = act b` on
`Fin 3`. -/
def m5FiberReps3 : Fin 7 → List (Fin 3 → Option (Fin 3))
  | 0 => [fun _ ↦ none,
          fun | 0 => none | 1 => none | 2 => some 0,
          fun | 0 => none | 1 => some 0 | 2 => some 0]
  | 1 => [fun | 0 => none | 1 => none | 2 => some 2,
          fun | 0 => none | 1 => some 0 | 2 => some 2]
  | 2 => [fun | 0 => none | 1 => some 1 | 2 => some 1]
  | 3 => [fun | 0 => none | 1 => some 1 | 2 => some 2]
  | 4 => [fun _ ↦ some 0, fun | 0 => some 0 | 1 => some 0 | 2 => some 1]
  | 5 => [fun | 0 => some 0 | 1 => some 0 | 2 => some 2]
  | 6 => [fun x ↦ some x]

/-- Explicit bijection
`Quotient (isoSetoid MonoidM5 (Fin 3)) ≃ Σ j : Fin 7, Fin (m5FiberReps3 j).length`
(`3 + 2 + 1 + 1 + 2 + 1 + 1 = 11` isomorphism classes, indexed by `r₂ = act b`). -/
noncomputable def m5Fin3ClassesEquiv :
    Quotient (isoSetoid MonoidM5 (Fin 3)) ≃ Σ j : Fin 7, Fin (m5FiberReps3 j).length :=
  (pairQuotientEquiv .a .b m5TableOfPair isM5Pair m5TableOfPair_eval
    isActionTable_m5TableOfPair_iff m5TableOfPair_reconstruct m5TableOfPair_conj).trans <|
  (Quotient.congr (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun _ ↦ Iff.rfl)
    (by
      intro a b
      exact ⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h2, h1⟩, fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h2, h1⟩⟩)).trans <|
  fiberClassifyEquiv idem3Rep (fun a b ↦ isM5Pair b a) idem3_orbit_disjoint m5FiberReps3
    (by intro j; fin_cases j <;> decide)
    (by
      rintro ⟨⟨r₂, r₁⟩, hp⟩
      let q := idem3OrbitEquiv.symm ⟨r₂, isM5Pair_isIdem3_snd hp⟩
      let σ₀ := perm3 (idem3OrbitPerm q.1 q.2)
      have h2 : conjRow σ₀ (idem3Rep q.1) = r₂ :=
        congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨r₂, isM5Pair_isIdem3_snd hp⟩)
      have h2' : conjRow σ₀⁻¹ r₂ = idem3Rep q.1 := ((conjRow_eq_iff σ₀ _ _).mp h2).symm
      have hrow : row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₁)) = conjRow σ₀⁻¹ r₁ :=
        row3Equiv.right_inv _
      have hp' :
          isM5Pair (row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₁))) (idem3Rep q.1) = true := by
        rw [hrow, ← h2', ← isActionTable_m5TableOfPair_iff (conjRow σ₀⁻¹ r₁, conjRow σ₀⁻¹ r₂),
          ← m5TableOfPair_conj σ₀⁻¹ (r₁, r₂), isActionTable_conjTable_iff,
          isActionTable_m5TableOfPair_iff]
        exact hp
      have hfib : ∀ (j : Fin 7) (c : Fin 4 × Fin 4 × Fin 4),
          isM5Pair (row3OfTriple c) (idem3Rep j) = true →
          ∃ (k : Fin (m5FiberReps3 j).length) (i : Fin 6),
            conjRow (perm3 i) (idem3Rep j) = idem3Rep j ∧
            conjRow (perm3 i) (row3OfTriple c) = (m5FiberReps3 j)[k] := by
        intro j; fin_cases j <;> decide
      obtain ⟨k, i, hi1, hi2⟩ := hfib q.1 (tripleOfRow3 (conjRow σ₀⁻¹ r₁)) hp'
      rw [hrow] at hi2
      refine ⟨q.1, k, perm3 i * σ₀⁻¹, ?_, ?_⟩
      · rw [conjRow_mul, h2', hi1]
      · rw [conjRow_mul, hi2])
    (by
      intro j k₁ k₂ σ h1 h2
      obtain ⟨i, rfl⟩ := perm3Equiv.surjective σ
      have haux : ∀ (a : Fin 7) (x y : Fin (m5FiberReps3 a).length) (τ : Fin 6),
          conjRow (perm3 τ) (idem3Rep a) = idem3Rep a →
          conjRow (perm3 τ) (m5FiberReps3 a)[x] = (m5FiberReps3 a)[y] → x = y := by
        intro a; fin_cases a <;> decide
      exact haux j k₁ k₂ i h1 h2)

/-- Out of `4096` candidate tables on `Fin 3`, `44` define valid partial monoid actions of
`MonoidM5` (`16` total, `28` partial). -/
theorem m5_fin3_card : Nat.card (PartialMonoidAction MonoidM5 (Fin 3)) = 44 := by
  let e1 := pairActionEquiv (M := MonoidM5) (n := 3) .a .b m5TableOfPair isM5Pair
    m5TableOfPair_eval isActionTable_m5TableOfPair_iff m5TableOfPair_reconstruct
  let e2 := idem3FiberEquivSnd isM5Pair
    (fun σ r₁ r₂ ↦ by
      rw [Bool.eq_iff_iff]
      have h1 := isActionTable_m5TableOfPair_iff (conjRow σ r₁, conjRow σ r₂)
      have h2 := isActionTable_m5TableOfPair_iff (r₁, r₂)
      rw [← m5TableOfPair_conj σ (r₁, r₂), isActionTable_conjTable_iff] at h1
      exact h1.symm.trans h2)
    (fun _ _ h ↦ isM5Pair_isIdem3_snd h)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `11` isomorphism classes of partial monoid actions of `MonoidM5` on `Fin 3`. -/
theorem m5_fin3_classes_card : Nat.card (Quotient (isoSetoid MonoidM5 (Fin 3))) = 11 :=
  (Nat.card_congr m5Fin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM5` on `Fin 3` is simple. -/
theorem m5_fin3_no_simple (α : PartialMonoidAction MonoidM5 (Fin 3)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM5 (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m5Fin3ClassesEquiv.left_inv q0).symm
  simp only [Equiv.subtypeEquiv, Equiv.toFun_as_coe, Equiv.prodComm_symm,
    Equiv.prodComm_apply, pairActionEquiv_symm_apply] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff]
  have hfin : ∀ (j : Fin 7) (k : Fin (m5FiberReps3 j).length),
      ¬ isSimpleTable3 MonoidM5
        (m5TableOfPair ((m5FiberReps3 j)[k], idem3Rep j)) = true := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  exact hfin (m5Fin3ClassesEquiv q0).1 (m5Fin3ClassesEquiv q0).2

end MonoidM5Actions

/-! ### Section 4.6: Partial and Total Actions of $M_6$ -/

section MonoidM6Actions

/-- Expand a generator pair `(r₁, r₂)` (`r₁ = act a`, `r₂ = act b`) into an action table for
`MonoidM6`. -/
def m6TableOfPair {n : ℕ} (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    MonoidM6 → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .a => p.1
  | .b => p.2

/-- Computable Boolean characterization of valid `MonoidM6` generator pairs `(r₁, r₂)`. -/
def isM6Pair {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦
    (compOpt r₁ r₁ x == r₁ x) &&
    (compOpt r₁ r₂ x == r₂ x) &&
    (compOpt r₂ r₁ x == r₂ x) &&
    (compOpt r₂ r₂ x == r₁ x)

theorem isM6Pair_iff {n : ℕ} (r₁ r₂ : Fin n → Option (Fin n)) :
    isM6Pair r₁ r₂ = true ↔
      ∀ x : Fin n, compOpt r₁ r₁ x = r₁ x ∧ compOpt r₁ r₂ x = r₂ x ∧
        compOpt r₂ r₁ x = r₂ x ∧ compOpt r₂ r₂ x = r₁ x := by
  simp [isM6Pair, List.all_eq_true, and_assoc]

theorem isActionTable_m6TableOfPair_iff {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    IsActionTable MonoidM6 n (m6TableOfPair p) ↔ isM6Pair p.1 p.2 = true := by
  rw [isActionTable_def, isM6Pair_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    exact ⟨by simpa [m6TableOfPair] using (hmul .a .a x).symm,
      by simpa [m6TableOfPair] using (hmul .a .b x).symm,
      by simpa [m6TableOfPair] using (hmul .b .a x).symm,
      by simpa [m6TableOfPair] using (hmul .b .b x).symm⟩
  · intro h
    refine ⟨fun _ ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [MonoidM6.one_mul, m6TableOfPair, m6TableOfPair, compOpt_some_left]
    · rw [MonoidM6.one_mul, m6TableOfPair, m6TableOfPair, compOpt_some_left]
    · rw [MonoidM6.mul_one, m6TableOfPair, m6TableOfPair, compOpt_some_right]
    · exact (h x).1.symm
    · exact (h x).2.1.symm
    · rw [MonoidM6.mul_one, m6TableOfPair, m6TableOfPair, compOpt_some_right]
    · exact (h x).2.2.1.symm
    · exact (h x).2.2.2.symm

lemma m6TableOfPair_eval {n : ℕ}
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    m6TableOfPair p .a = p.1 ∧ m6TableOfPair p .b = p.2 := ⟨rfl, rfl⟩

lemma m6TableOfPair_reconstruct {n : ℕ} (α : PartialMonoidAction MonoidM6 (Fin n)) :
    m6TableOfPair (toActionTable α .a, toActionTable α .b) = toActionTable α := by
  funext m x; cases m
  · exact ((toActionTable_isActionTable α).1 x).symm
  · rfl
  · rfl

lemma m6TableOfPair_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))) :
    conjTable σ (m6TableOfPair p) = m6TableOfPair (conjRow σ p.1, conjRow σ p.2) := by
  funext m y; cases m
  · rw [conjTable_apply, m6TableOfPair, m6TableOfPair]
    exact congrFun (conjRow_some σ) y
  · rfl
  · rfl

/-- The unique simple 2-element total action of `MonoidM6` (`a ↦ (x, y), b ↦ (y, x)`). -/
def m6Simple2Action : PartialMonoidAction MonoidM6 (Fin 2) :=
  ofActionTable (m6TableOfPair (fun x ↦ some x, fun | 0 => some 1 | 1 => some 0))
    ((isActionTable_m6TableOfPair_iff _).mpr (by decide))

theorem isTotal_m6Simple2Action : m6Simple2Action.IsTotal := by
  rw [m6Simple2Action, isTotal_ofActionTable_iff]; decide

theorem isSimple_m6Simple2Action : m6Simple2Action.IsSimple := by
  rw [m6Simple2Action, isSimple_ofActionTable2_iff]; decide

/-- There are `2` valid actions (`1` total, `1` partial) of `MonoidM6` on `Fin 1`, both simple. -/
theorem m6_fin1_card : Nat.card (PartialMonoidAction MonoidM6 (Fin 1)) = 2 := by
  let e1 := pairActionEquiv (M := MonoidM6) (n := 1) .a .b m6TableOfPair isM6Pair
    m6TableOfPair_eval isActionTable_m6TableOfPair_iff m6TableOfPair_reconstruct
  let e2 : { p : (Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1)) // isM6Pair p.1 p.2 = true } ≃
      { c : Fin 2 × Fin 2 // isM6Pair (row1Equiv c.1) (row1Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row1Equiv.symm row1Equiv.symm) fun p ↦ by
      simp [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM6` actions on `Fin 1`. -/
def m6Rep1 : List ((Fin 1 → Option (Fin 1)) × (Fin 1 → Option (Fin 1))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun _ ↦ some 0, fun _ ↦ some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM6 (Fin 1)) ≃ Fin 2`. -/
noncomputable def m6Fin1ClassesEquiv : Quotient (isoSetoid MonoidM6 (Fin 1)) ≃ Fin 2 :=
  pairSmallClassifyEquiv .a .b m6TableOfPair isM6Pair m6TableOfPair_eval
    isActionTable_m6TableOfPair_iff m6TableOfPair_reconstruct m6TableOfPair_conj m6Rep1
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM6Pair (row1Equiv (row1Equiv.symm p.1)) (row1Equiv (row1Equiv.symm p.2)) = true := by
        simpa [row1Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 2, isM6Pair (row1Equiv a) (row1Equiv b) = true →
          ∃ k : Fin m6Rep1.length,
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = m6Rep1[k].1 ∧
            conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv b) = m6Rep1[k].2 := by decide
      obtain ⟨k, hk1, hk2⟩ := haux (row1Equiv.symm p.1) (row1Equiv.symm p.2) hp'
      rw [row1Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, 1, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 _
      rw [Subsingleton.elim σ 1, conjRow_one] at h1
      fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd (congrFun h1 0) (by decide))

/-- There are `2` isomorphism classes of partial monoid actions of `MonoidM6` on `Fin 1`. -/
theorem m6_fin1_classes_card : Nat.card (Quotient (isoSetoid MonoidM6 (Fin 1))) = 2 :=
  (Nat.card_congr m6Fin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Out of `81` candidate tables on `Fin 2`, `7` define valid partial monoid actions of
`MonoidM6` (`4` total, `3` partial). -/
theorem m6_fin2_card : Nat.card (PartialMonoidAction MonoidM6 (Fin 2)) = 7 := by
  let e1 := pairActionEquiv (M := MonoidM6) (n := 2) .a .b m6TableOfPair isM6Pair
    m6TableOfPair_eval isActionTable_m6TableOfPair_iff m6TableOfPair_reconstruct
  let e2 :
      { p : (Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2)) // isM6Pair p.1 p.2 = true } ≃
      { c : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        isM6Pair (row2Equiv c.1) (row2Equiv c.2) = true } :=
    Equiv.subtypeEquiv (Equiv.prodCongr row2Equiv.symm row2Equiv.symm) fun p ↦ by
      simp [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Canonical isomorphism-class representatives for `MonoidM6` actions on `Fin 2`. -/
def m6Rep2 : List ((Fin 2 → Option (Fin 2)) × (Fin 2 → Option (Fin 2))) :=
  [(fun _ ↦ none, fun _ ↦ none),
   (fun | 0 => none | 1 => some 1, fun | 0 => none | 1 => some 1),
   (fun _ ↦ some 0, fun _ ↦ some 0),
   (fun x ↦ some x, fun x ↦ some x),
   (fun x ↦ some x, fun | 0 => some 1 | 1 => some 0)]

/-- Explicit bijection `Quotient (isoSetoid MonoidM6 (Fin 2)) ≃ Fin 5`. -/
noncomputable def m6Fin2ClassesEquiv : Quotient (isoSetoid MonoidM6 (Fin 2)) ≃ Fin 5 :=
  pairSmallClassifyEquiv .a .b m6TableOfPair isM6Pair m6TableOfPair_eval
    isActionTable_m6TableOfPair_iff m6TableOfPair_reconstruct m6TableOfPair_conj m6Rep2
    (by decide)
    (by
      rintro ⟨p, hp⟩
      have hp' :
          isM6Pair (row2Equiv (row2Equiv.symm p.1)) (row2Equiv (row2Equiv.symm p.2)) = true := by
        simpa [row2Equiv.apply_symm_apply] using hp
      have haux : ∀ a b : Fin 3 × Fin 3, isM6Pair (row2Equiv a) (row2Equiv b) = true →
          ∃ (k : Fin m6Rep2.length) (j : Fin 2),
            conjRow (perm2 j) (row2Equiv a) = m6Rep2[k].1 ∧
            conjRow (perm2 j) (row2Equiv b) = m6Rep2[k].2 := by decide
      obtain ⟨k, j, hk1, hk2⟩ := haux (row2Equiv.symm p.1) (row2Equiv.symm p.2) hp'
      rw [row2Equiv.apply_symm_apply] at hk1 hk2
      exact ⟨k, perm2 j, hk1, hk2⟩)
    (by
      intro k₁ k₂ σ h1 h2
      obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
      have haux : ∀ a b : Fin m6Rep2.length, ∀ i : Fin 2,
          conjRow (perm2 i) m6Rep2[a].1 = m6Rep2[b].1 →
          conjRow (perm2 i) m6Rep2[a].2 = m6Rep2[b].2 → a = b := by decide
      exact haux k₁ k₂ j h1 h2)

/-- There are `5` isomorphism classes of partial monoid actions of `MonoidM6` on `Fin 2`. -/
theorem m6_fin2_classes_card : Nat.card (Quotient (isoSetoid MonoidM6 (Fin 2))) = 5 :=
  (Nat.card_congr m6Fin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Among the `5` isomorphism classes of `MonoidM6` actions on `Fin 2`, the unique simple class
is `k = 4` (`m6Simple2Action`). -/
theorem m6_fin2_simple_iff (q : Quotient (isoSetoid MonoidM6 (Fin 2))) :
    Quotient.lift (fun α : PartialMonoidAction MonoidM6 (Fin 2) ↦ α.IsSimple)
        (fun _ _ h ↦ propext (Classical.choice h).isSimple_iff) q ↔ m6Fin2ClassesEquiv q = 4 := by
  refine Quotient.inductionOn q fun α ↦ ?_
  let q0 : Quotient (isoSetoid MonoidM6 (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m6Fin2ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  simp only [Quotient.lift_mk]
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff]
  have hfin : ∀ k : Fin 5, isSimpleTable2 MonoidM6 (m6TableOfPair m6Rep2[k]) = true ↔ k = 4 := by
    decide
  exact hfin (m6Fin2ClassesEquiv q0)

private lemma isM6Pair_isIdem3 {r₁ r₂ : Fin 3 → Option (Fin 3)} (h : isM6Pair r₁ r₂ = true) :
    isIdem3 r₁ = true := by
  rw [isIdem3_iff]; intro x; exact ((isM6Pair_iff r₁ r₂).mp h x).1

/-- Fiber representatives for `b = act b` over the `7` idempotent `S_3`-orbits on `Fin 3`. -/
def m6FiberReps3 : Fin 7 → List (Fin 3 → Option (Fin 3))
  | 0 => [fun _ ↦ none]
  | 1 => [fun | 0 => none | 1 => none | 2 => some 2]
  | 2 => [fun | 0 => none | 1 => some 1 | 2 => some 1]
  | 3 => [fun | 0 => none | 1 => some 1 | 2 => some 2,
          fun | 0 => none | 1 => some 2 | 2 => some 1]
  | 4 => [fun _ ↦ some 0]
  | 5 => [fun | 0 => some 0 | 1 => some 0 | 2 => some 2,
          fun | 0 => some 2 | 1 => some 2 | 2 => some 0]
  | 6 => [fun x ↦ some x,
          fun | 0 => some 0 | 1 => some 2 | 2 => some 1]

/-- Explicit bijection
`Quotient (isoSetoid MonoidM6 (Fin 3)) ≃ Σ j : Fin 7, Fin (m6FiberReps3 j).length`
(`1 + 1 + 1 + 2 + 1 + 2 + 2 = 10` isomorphism classes). -/
noncomputable def m6Fin3ClassesEquiv :
    Quotient (isoSetoid MonoidM6 (Fin 3)) ≃ Σ j : Fin 7, Fin (m6FiberReps3 j).length :=
  pairClassifyEquiv .a .b m6TableOfPair isM6Pair m6TableOfPair_eval
    isActionTable_m6TableOfPair_iff m6TableOfPair_reconstruct m6TableOfPair_conj
    idem3Rep idem3_orbit_disjoint m6FiberReps3
    (by intro j; fin_cases j <;> decide)
    (by
      rintro ⟨⟨r₁, r₂⟩, hp⟩
      let q := idem3OrbitEquiv.symm ⟨r₁, isM6Pair_isIdem3 hp⟩
      let σ₀ := perm3 (idem3OrbitPerm q.1 q.2)
      have h1 : conjRow σ₀ (idem3Rep q.1) = r₁ :=
        congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨r₁, isM6Pair_isIdem3 hp⟩)
      have h1' : conjRow σ₀⁻¹ r₁ = idem3Rep q.1 := ((conjRow_eq_iff σ₀ _ _).mp h1).symm
      have hrow : row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) = conjRow σ₀⁻¹ r₂ :=
        row3Equiv.right_inv _
      have hp' :
          isM6Pair (idem3Rep q.1) (row3OfTriple (tripleOfRow3 (conjRow σ₀⁻¹ r₂))) = true := by
        rw [hrow, ← h1', ← isActionTable_m6TableOfPair_iff (conjRow σ₀⁻¹ r₁, conjRow σ₀⁻¹ r₂),
          ← m6TableOfPair_conj σ₀⁻¹ (r₁, r₂), isActionTable_conjTable_iff,
          isActionTable_m6TableOfPair_iff]
        exact hp
      have hfib : ∀ (j : Fin 7) (c : Fin 4 × Fin 4 × Fin 4),
          isM6Pair (idem3Rep j) (row3OfTriple c) = true →
          ∃ (k : Fin (m6FiberReps3 j).length) (i : Fin 6),
            conjRow (perm3 i) (idem3Rep j) = idem3Rep j ∧
            conjRow (perm3 i) (row3OfTriple c) = (m6FiberReps3 j)[k] := by
        intro j; fin_cases j <;> decide
      obtain ⟨k, i, hi1, hi2⟩ := hfib q.1 (tripleOfRow3 (conjRow σ₀⁻¹ r₂)) hp'
      rw [hrow] at hi2
      refine ⟨q.1, k, perm3 i * σ₀⁻¹, ?_, ?_⟩
      · rw [conjRow_mul, h1', hi1]
      · rw [conjRow_mul, hi2])
    (by
      intro j k₁ k₂ σ h1 h2
      obtain ⟨i, rfl⟩ := perm3Equiv.surjective σ
      have haux : ∀ (a : Fin 7) (x y : Fin (m6FiberReps3 a).length) (τ : Fin 6),
          conjRow (perm3 τ) (idem3Rep a) = idem3Rep a →
          conjRow (perm3 τ) (m6FiberReps3 a)[x] = (m6FiberReps3 a)[y] → x = y := by
        intro a; fin_cases a <;> decide
      exact haux j k₁ k₂ i h1 h2)

/-- Out of `4096` candidate tables on `Fin 3`, `35` define valid partial monoid actions of
`MonoidM6` (`19` total, `16` partial). -/
theorem m6_fin3_card : Nat.card (PartialMonoidAction MonoidM6 (Fin 3)) = 35 := by
  let e1 := pairActionEquiv (M := MonoidM6) (n := 3) .a .b m6TableOfPair isM6Pair
    m6TableOfPair_eval isActionTable_m6TableOfPair_iff m6TableOfPair_reconstruct
  let e2 := idem3FiberEquiv isM6Pair
    (fun σ r₁ r₂ ↦ by
      rw [Bool.eq_iff_iff]
      have h1 := isActionTable_m6TableOfPair_iff (conjRow σ r₁, conjRow σ r₂)
      have h2 := isActionTable_m6TableOfPair_iff (r₁, r₂)
      rw [← m6TableOfPair_conj σ (r₁, r₂), isActionTable_conjTable_iff] at h1
      exact h1.symm.trans h2)
    (fun _ _ h ↦ isM6Pair_isIdem3 h)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `10` isomorphism classes of partial monoid actions of `MonoidM6` on `Fin 3`. -/
theorem m6_fin3_classes_card : Nat.card (Quotient (isoSetoid MonoidM6 (Fin 3))) = 10 :=
  (Nat.card_congr m6Fin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No partial or total action of `MonoidM6` on `Fin 3` is simple. -/
theorem m6_fin3_no_simple (α : PartialMonoidAction MonoidM6 (Fin 3)) : ¬ α.IsSimple := by
  let q0 : Quotient (isoSetoid MonoidM6 (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (m6Fin3ClassesEquiv.left_inv q0).symm
  simp only [pairActionEquiv_symm_apply, Equiv.toFun_as_coe] at e
  rw [e.isSimple_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff]
  have hfin : ∀ (j : Fin 7) (k : Fin (m6FiberReps3 j).length),
      ¬ isSimpleTable3 MonoidM6 (m6TableOfPair (idem3Rep j, (m6FiberReps3 j)[k])) = true := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  exact hfin (m6Fin3ClassesEquiv q0).1 (m6Fin3ClassesEquiv q0).2

end MonoidM6Actions

/-! ### Arbitrary-Carrier Summary Counts for $M_5$ and $M_6$ -/

section M5M6ArbitraryCarrier

/-- Arbitrary-carrier counts for `MonoidM5` on finite sets of cardinalities `1`, `2`, and `3`. -/
theorem m5_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction MonoidM5 X) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM5 X)) = 2) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction MonoidM5 X) = 8 ∧
      Nat.card (Quotient (isoSetoid MonoidM5 X)) = 5) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction MonoidM5 X) = 44 ∧
      Nat.card (Quotient (isoSetoid MonoidM5 X)) = 11) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m5_fin1_card, m5_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m5_fin2_card, m5_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m5_fin3_card, m5_fin3_classes_card⟩

/-- Arbitrary-carrier counts for `MonoidM6` on finite sets of cardinalities `1`, `2`, and `3`. -/
theorem m6_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction MonoidM6 X) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM6 X)) = 2) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction MonoidM6 X) = 7 ∧
      Nat.card (Quotient (isoSetoid MonoidM6 X)) = 5) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction MonoidM6 X) = 35 ∧
      Nat.card (Quotient (isoSetoid MonoidM6 X)) = 10) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m6_fin1_card, m6_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m6_fin2_card, m6_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨m6_fin3_card, m6_fin3_classes_card⟩

end M5M6ArbitraryCarrier

end Papers.arxiv_2607_22946

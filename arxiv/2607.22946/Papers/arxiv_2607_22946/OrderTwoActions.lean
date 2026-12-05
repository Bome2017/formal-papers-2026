module

public import Papers.arxiv_2607_22946.Monoids
public import Papers.arxiv_2607_22946.OrbitReduction

/-!
# Partial and Total Actions of the Non-Group Monoid of Order Two

Complete classification of all partial and total monoid actions of `OrderTwoMonoid` ($\{1, a\}$
with $a^2 = a$) on finite sets of cardinalities $1$, $2$, and $3$, along with canonical
realizations (`orderTwoPointTotalAction`, `orderTwoPointPartialAction`, `orderTwoIdentity2Action`,
`orderTwoReset2Action`, `orderTwoBot2Action`, `orderTwoMixed2Action`), simplicity and
indecomposability counts, and the compiled-source erratum witness
`not_isIndecomposable_orderTwoMixed2Action`.

## Main declarations

- **Action-table & quotient equivalences**: `isOrderTwoRow`, `orderTwoTableOfRow`,
  `orderTwoActionEquivRow`, `orderTwoQuotientEquiv`.
- **Canonical realizations**: `orderTwoPointTotalAction`, `orderTwoPointPartialAction`,
  `orderTwoIdentity2Action`, `orderTwoReset2Action`, `orderTwoBot2Action`,
  `orderTwoMixed2Action`.
- **Cardinality-1 classification**: `orderTwo_fin1_card`, `orderTwo_fin1_classes_card`,
  `orderTwo_fin1_simple_and_indec`.
- **Cardinality-2 classification**: `orderTwo_fin2_card`, `orderTwo_fin2_classes_card`,
  `orderTwo_fin2_simple_and_indec`.
- **Cardinality-3 classification**: `orderTwo_fin3_card`, `orderTwo_fin3_classes_card`,
  `orderTwo_fin3_simple_and_indec`.
- **Arbitrary-carrier & general theorems**: `orderTwo_card_one_two_three_counts`,
  `orderTwo_no_simple_of_two_le_card`.
- **Compiled-source erratum witness**: `not_isIndecomposable_orderTwoMixed2Action`.

## Source correspondence

- `arXiv:2607.22946v1`, Section 3 (lines 144–189): exhaustive classification of partial and total
  actions of `OrderTwoMonoid` on $1$-, $2$-, and $3$-element sets and absence of simple actions
  for $|X| \ge 2$.

## Formalization Notes

- Section 3, line 181 (`arXiv:2607.22946v1`): the $2$-element partial action sending $a \cdot x = x$
  and leaving $a \cdot y$ undefined is reported as `Indecomposable: YES`, whereas $\{x\}$ and
  $\{y\}$ are both nonempty invariant subsets, decomposing $X = \{x\} \sqcup \{y\}$. Disproved in
  `not_isIndecomposable_orderTwoMixed2Action`.
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Action-Table Equivalence for `OrderTwoMonoid` -/

section OrderTwoModel

/-- Single-row characterization of valid `OrderTwoMonoid` action tables on `Fin n`. -/
def isOrderTwoRow {n : ℕ} (r : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦ compOpt r r x == r x

theorem isOrderTwoRow_iff {n : ℕ} (r : Fin n → Option (Fin n)) :
    isOrderTwoRow r = true ↔ ∀ x : Fin n, compOpt r r x = r x := by
  simp [isOrderTwoRow, List.all_eq_true]

theorem isOrderTwoRow_conjRow {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n → Option (Fin n)) :
    isOrderTwoRow (conjRow σ r) = isOrderTwoRow r := by
  rw [Bool.eq_iff_iff, isOrderTwoRow_iff, isOrderTwoRow_iff]
  constructor
  · intro h x
    have hx := h (σ x)
    have h1 := congrFun (conjRow_compOpt σ r r) (σ x)
    rw [← h1] at hx
    simp only [conjRow_apply, Equiv.symm_apply_apply] at hx
    cases hrx : compOpt r r x <;> cases hry : r x
    · rfl
    · rw [hrx, hry] at hx; cases hx
    · rw [hrx, hry] at hx; cases hx
    · rw [hrx, hry] at hx
      exact congrArg some (σ.injective (Option.some.inj hx))
  · intro h y
    have h1 := congrFun (conjRow_compOpt σ r r) y
    rw [← h1]
    change conjRow σ (compOpt r r) y = conjRow σ r y
    simp only [conjRow_apply, h (σ.symm y)]

/-- Expand a single idempotent row `r : Fin n → Option (Fin n)` into a table on `OrderTwoMonoid`. -/
def orderTwoTableOfRow {n : ℕ} (r : Fin n → Option (Fin n)) :
    OrderTwoMonoid → Fin n → Option (Fin n)
  | .one => fun x ↦ some x
  | .a => r

theorem isActionTable_orderTwoTableOfRow_iff {n : ℕ} (r : Fin n → Option (Fin n)) :
    IsActionTable OrderTwoMonoid n (orderTwoTableOfRow r) ↔ isOrderTwoRow r = true := by
  rw [isActionTable_def, isOrderTwoRow_iff]
  constructor
  · rintro ⟨_, hmul⟩ x
    simpa [orderTwoTableOfRow] using (hmul .a .a x).symm
  · intro h
    refine ⟨fun x ↦ rfl, fun m₁ m₂ x ↦ ?_⟩
    cases m₁ <;> cases m₂
    · rfl
    · rw [OrderTwoMonoid.one_mul, orderTwoTableOfRow, orderTwoTableOfRow, compOpt_some_left]
    · rw [OrderTwoMonoid.mul_one, orderTwoTableOfRow, orderTwoTableOfRow, compOpt_some_right]
    · exact (h x).symm

/-- Canonical equivalence between `PartialMonoidAction OrderTwoMonoid (Fin n)` and idempotent
partial maps `Fin n → Option (Fin n)`. -/
noncomputable def orderTwoActionEquivRow (n : ℕ) :
    PartialMonoidAction OrderTwoMonoid (Fin n) ≃
      { r : Fin n → Option (Fin n) // isOrderTwoRow r = true } where
  toFun α := ⟨toActionTable α .a, (isActionTable_orderTwoTableOfRow_iff _).mp <| by
    have ht := toActionTable_isActionTable α
    have heq : orderTwoTableOfRow (toActionTable α .a) = toActionTable α := by
      funext m x; cases m
      · exact (ht.1 x).symm
      · rfl
    rwa [heq]⟩
  invFun r := ofActionTable (orderTwoTableOfRow r.1)
    ((isActionTable_orderTwoTableOfRow_iff r.1).mpr r.2)
  left_inv α := PartialMonoidAction.ext_mem fun m x y ↦ by
    rw [mem_act_ofActionTable_iff]
    cases m
    · change some x = some y ↔ y ∈ α.act 1 x
      rw [α.mem_act_one_iff, Option.some.injEq, eq_comm]
    · rw [orderTwoTableOfRow, toActionTable_eq_some_iff]
  right_inv r := Subtype.ext <| funext fun x ↦ by
    cases h : r.1 x with
    | none =>
      by_contra hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      have hy' := (toActionTable_eq_some_iff _).mp hy
      rw [mem_act_ofActionTable_iff] at hy'
      simp [orderTwoTableOfRow, h] at hy'
    | some y =>
      exact (toActionTable_eq_some_iff _).mpr ((mem_act_ofActionTable_iff _ _).mpr h)

theorem conjTable_orderTwo {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n → Option (Fin n)) :
    conjTable σ (orderTwoTableOfRow r) = orderTwoTableOfRow (conjRow σ r) := by
  funext m y
  cases m
  · rw [conjTable_apply, orderTwoTableOfRow, orderTwoTableOfRow]
    exact congrFun (conjRow_some σ) y
  · rfl

theorem nonempty_equiv_orderTwo_iff {n : ℕ} {r₁ r₂ : Fin n → Option (Fin n)}
    (hr₁ : isOrderTwoRow r₁ = true) (hr₂ : isOrderTwoRow r₂ = true) :
    Nonempty (PartialMonoidAction.Equiv
      (ofActionTable _ ((isActionTable_orderTwoTableOfRow_iff r₁).mpr hr₁))
      (ofActionTable _ ((isActionTable_orderTwoTableOfRow_iff r₂).mpr hr₂))) ↔
      ∃ σ : Equiv.Perm (Fin n), conjRow σ r₁ = r₂ := by
  rw [nonempty_equiv_ofActionTable_iff]
  refine exists_congr fun σ ↦ ?_
  rw [conjTable_orderTwo]
  constructor
  · intro h; exact congrFun h .a
  · intro h; rw [h]

/-- Quotient of valid `OrderTwoMonoid` rows modulo `Equiv.Perm (Fin n)` is equivalent to
`Quotient (isoSetoid OrderTwoMonoid (Fin n))`. -/
noncomputable def orderTwoQuotientEquiv (n : ℕ) :
    Quotient (isoSetoid OrderTwoMonoid (Fin n)) ≃
      Quotient (Setoid.mk
        (fun a b : { r : Fin n → Option (Fin n) // isOrderTwoRow r = true } ↦
          ∃ σ : Equiv.Perm (Fin n), conjRow σ a.1 = b.1)
        ⟨fun a ↦ ⟨1, conjRow_one _⟩,
         fun ⟨σ, h⟩ ↦ ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h).symm⟩,
         fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂ * σ₁, by rw [conjRow_mul, h₁, h₂]⟩⟩) := by
  let e := orderTwoActionEquivRow n
  refine Quotient.congr e fun α β ↦ ?_
  change Nonempty (PartialMonoidAction.Equiv α β) ↔
    ∃ σ : Equiv.Perm (Fin n), conjRow σ (e α).1 = (e β).1
  have hα : Nonempty (PartialMonoidAction.Equiv α (e.symm (e α))) :=
    ⟨equivOfEq (e.left_inv α).symm⟩
  have hβ : Nonempty (PartialMonoidAction.Equiv β (e.symm (e β))) :=
    ⟨equivOfEq (e.left_inv β).symm⟩
  have hiff : Nonempty (PartialMonoidAction.Equiv α β) ↔
      Nonempty (PartialMonoidAction.Equiv (e.symm (e α)) (e.symm (e β))) := by
    obtain ⟨e₁⟩ := hα; obtain ⟨e₂⟩ := hβ
    exact ⟨fun ⟨φ⟩ ↦ ⟨e₁.symm.trans (φ.trans e₂)⟩, fun ⟨ψ⟩ ↦ ⟨e₁.trans (ψ.trans e₂.symm)⟩⟩
  rw [hiff]
  exact nonempty_equiv_orderTwo_iff (e α).2 (e β).2

end OrderTwoModel

/-! ### Canonical Realizations and Erratum Witness -/

section CanonicalRealizations

/-- Total 1-point action of `OrderTwoMonoid` (`1 ↦ x, a ↦ x`). -/
def orderTwoPointTotalAction : PartialMonoidAction OrderTwoMonoid (Fin 1) :=
  ofActionTable (orderTwoTableOfRow (fun _ ↦ some 0))
    ((isActionTable_orderTwoTableOfRow_iff _).mpr (by decide))

/-- Partial 1-point action of `OrderTwoMonoid` (`1 ↦ x, a ↦ ∅`). -/
def orderTwoPointPartialAction : PartialMonoidAction OrderTwoMonoid (Fin 1) :=
  ofActionTable (orderTwoTableOfRow (fun _ ↦ none))
    ((isActionTable_orderTwoTableOfRow_iff _).mpr (by decide))

/-- Class 1 on `Fin 2`: identity total action (`1 ↦ (0, 1), a ↦ (0, 1)`). -/
def orderTwoIdentity2Action : PartialMonoidAction OrderTwoMonoid (Fin 2) :=
  ofActionTable (orderTwoTableOfRow (fun x ↦ some x))
    ((isActionTable_orderTwoTableOfRow_iff _).mpr (by decide))

/-- Class 2 on `Fin 2`: reset total action (`1 ↦ (0, 1), a ↦ (1, 1)`). -/
def orderTwoReset2Action : PartialMonoidAction OrderTwoMonoid (Fin 2) :=
  ofActionTable (orderTwoTableOfRow (fun _ ↦ some 1))
    ((isActionTable_orderTwoTableOfRow_iff _).mpr (by decide))

/-- Class 3 on `Fin 2`: empty partial action (`1 ↦ (0, 1), a ↦ (∅, ∅)`). -/
def orderTwoBot2Action : PartialMonoidAction OrderTwoMonoid (Fin 2) :=
  ofActionTable (orderTwoTableOfRow (fun _ ↦ none))
    ((isActionTable_orderTwoTableOfRow_iff _).mpr (by decide))

/-- Class 4 on `Fin 2`: mixed partial action (`1 ↦ (0, 1), a ↦ (0, ∅)`). -/
def orderTwoMixed2Action : PartialMonoidAction OrderTwoMonoid (Fin 2) :=
  ofActionTable (orderTwoTableOfRow (fun | 0 => some 0 | 1 => none))
    ((isActionTable_orderTwoTableOfRow_iff _).mpr (by decide))

theorem isTotal_orderTwoPointTotalAction : orderTwoPointTotalAction.IsTotal := by
  rw [orderTwoPointTotalAction, isTotal_ofActionTable_iff]; decide

theorem not_isTotal_orderTwoPointPartialAction : ¬ orderTwoPointPartialAction.IsTotal := by
  rw [orderTwoPointPartialAction, isTotal_ofActionTable_iff]; decide

theorem isSimple_orderTwoPointTotalAction : orderTwoPointTotalAction.IsSimple :=
  PartialMonoidAction.isSimple_of_subsingleton _

theorem isSimple_orderTwoPointPartialAction : orderTwoPointPartialAction.IsSimple :=
  PartialMonoidAction.isSimple_of_subsingleton _

theorem isIndecomposable_orderTwoReset2Action : orderTwoReset2Action.IsIndecomposable := by
  rw [orderTwoReset2Action, isIndecomposable_ofActionTable2_iff]; decide

theorem not_isSimple_orderTwoReset2Action : ¬ orderTwoReset2Action.IsSimple := by
  rw [orderTwoReset2Action, isSimple_ofActionTable2_iff]; decide

/-- Compiled-source erratum witness (`arXiv:2607.22946v1`, Section 3, line 181):
`orderTwoMixed2Action` (`a ↦ (x, ∅)`) is NOT indecomposable because `{0}` and `{1}` are both
nonempty invariant subsets decomposing `Fin 2 = {0} ⊔ {1}`. -/
theorem not_isIndecomposable_orderTwoMixed2Action : ¬ orderTwoMixed2Action.IsIndecomposable := by
  rw [orderTwoMixed2Action, isIndecomposable_ofActionTable2_iff]; decide

theorem not_isSimple_orderTwoMixed2Action : ¬ orderTwoMixed2Action.IsSimple := by
  rw [orderTwoMixed2Action, isSimple_ofActionTable2_iff]; decide

end CanonicalRealizations

/-! ### Exhaustive Classification on Cardinalities 1, 2, and 3 -/

section ClassificationCounts

/-- Canonical representatives of the `2` isomorphism classes of `OrderTwoMonoid` actions on
`Fin 1`. -/
def orderTwoRow1Rep : Fin 2 → (Fin 1 → Option (Fin 1))
  | 0 => fun _ ↦ some 0
  | 1 => fun _ ↦ none

/-- Validity of each canonical representative on `Fin 1`. -/
theorem orderTwoRow1Rep_valid (k : Fin 2) : isOrderTwoRow (orderTwoRow1Rep k) = true := by
  fin_cases k <;> decide

/-- Explicit bijection `Quotient (isoSetoid OrderTwoMonoid (Fin 1)) ≃ Fin 2`. -/
noncomputable def orderTwoFin1ClassesEquiv :
    Quotient (isoSetoid OrderTwoMonoid (Fin 1)) ≃ Fin 2 := by
  classical
  have hsurj : ∀ r : { r : Fin 1 → Option (Fin 1) // isOrderTwoRow r = true },
      ∃ (k : Fin 2) (σ : Equiv.Perm (Fin 1)), conjRow σ r.1 = orderTwoRow1Rep k := by
    rintro ⟨r, hr⟩
    have hr' : isOrderTwoRow (row1Equiv (row1Equiv.symm r)) = true := by
      rw [row1Equiv.apply_symm_apply]; exact hr
    have haux : ∀ a : Fin 2, isOrderTwoRow (row1Equiv a) = true →
        ∃ k : Fin 2, conjRow (1 : Equiv.Perm (Fin 1)) (row1Equiv a) = orderTwoRow1Rep k := by
      decide
    obtain ⟨k, hk⟩ := haux (row1Equiv.symm r) hr'
    rw [row1Equiv.apply_symm_apply] at hk
    exact ⟨k, 1, hk⟩
  refine (orderTwoQuotientEquiv 1).trans
    ⟨Quotient.lift (fun r ↦ (hsurj r).choose) ?_,
     fun k ↦ Quotient.mk _ ⟨orderTwoRow1Rep k, orderTwoRow1Rep_valid k⟩, ?_, ?_⟩
  · rintro a b ⟨σ, h⟩
    obtain ⟨σa, ha⟩ := (hsurj a).choose_spec
    obtain ⟨σb, hb⟩ := (hsurj b).choose_spec
    have heq : orderTwoRow1Rep (hsurj a).choose = orderTwoRow1Rep (hsurj b).choose := by
      rw [← ha, ← hb, ← h, Subsingleton.elim σa (σb * σ), conjRow_mul]
    have hinj : ∀ k₁ k₂ : Fin 2, orderTwoRow1Rep k₁ = orderTwoRow1Rep k₂ → k₁ = k₂ := by decide
    exact hinj _ _ heq
  · intro q
    refine Quotient.inductionOn q fun r ↦ Quotient.sound ?_
    obtain ⟨σ, h⟩ := (hsurj r).choose_spec
    exact ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h).symm⟩
  · intro k
    let r : { r : Fin 1 → Option (Fin 1) // isOrderTwoRow r = true } :=
      ⟨orderTwoRow1Rep k, orderTwoRow1Rep_valid k⟩
    obtain ⟨σ, h⟩ := (hsurj r).choose_spec
    have heq : orderTwoRow1Rep (hsurj r).choose = orderTwoRow1Rep k := by
      rw [← h, Subsingleton.elim σ 1, conjRow_one]
    have hinj : ∀ k₁ k₂ : Fin 2, orderTwoRow1Rep k₁ = orderTwoRow1Rep k₂ → k₁ = k₂ := by decide
    exact hinj _ _ heq

/-- There are `2` valid actions (`1` total, `1` partial) of `OrderTwoMonoid` on `Fin 1`. -/
theorem orderTwo_fin1_card : Nat.card (PartialMonoidAction OrderTwoMonoid (Fin 1)) = 2 := by
  let e : { r : Fin 1 → Option (Fin 1) // isOrderTwoRow r = true } ≃
      { a : Fin 2 // isOrderTwoRow (row1Equiv a) = true } :=
    Equiv.subtypeEquiv row1Equiv.symm fun r ↦ by rw [row1Equiv.apply_symm_apply]
  rw [Nat.card_congr (orderTwoActionEquivRow 1), Nat.card_congr e]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `2` isomorphism classes of actions of `OrderTwoMonoid` on `Fin 1`. -/
theorem orderTwo_fin1_classes_card : Nat.card (Quotient (isoSetoid OrderTwoMonoid (Fin 1))) = 2 :=
  (Nat.card_congr orderTwoFin1ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Both isomorphism classes on `Fin 1` are simple and indecomposable. -/
theorem orderTwo_fin1_simple_and_indec (q : Quotient (isoSetoid OrderTwoMonoid (Fin 1))) :
    Quotient.lift (fun α : PartialMonoidAction OrderTwoMonoid (Fin 1) ↦ α.IsSimple)
      (fun _ _ h ↦ propext (Classical.choice h).isSimple_iff) q ∧
    Quotient.lift (fun α : PartialMonoidAction OrderTwoMonoid (Fin 1) ↦ α.IsIndecomposable)
      (fun _ _ h ↦ propext (Classical.choice h).isIndecomposable_iff) q := by
  refine Quotient.inductionOn q fun α ↦ ?_
  exact ⟨PartialMonoidAction.isSimple_of_subsingleton α,
    (PartialMonoidAction.isSimple_of_subsingleton α).isIndecomposable⟩

/-- Canonical representatives of the `4` isomorphism classes of `OrderTwoMonoid` actions on
`Fin 2`. -/
def orderTwoRow2Rep : Fin 4 → (Fin 2 → Option (Fin 2))
  | 0 => fun x ↦ some x
  | 1 => fun _ ↦ some 1
  | 2 => fun _ ↦ none
  | 3 => fun | 0 => some 0 | 1 => none

/-- Validity of each canonical representative on `Fin 2`. -/
theorem orderTwoRow2Rep_valid (k : Fin 4) : isOrderTwoRow (orderTwoRow2Rep k) = true := by
  fin_cases k <;> decide

/-- Explicit bijection `Quotient (isoSetoid OrderTwoMonoid (Fin 2)) ≃ Fin 4`. -/
noncomputable def orderTwoFin2ClassesEquiv :
    Quotient (isoSetoid OrderTwoMonoid (Fin 2)) ≃ Fin 4 := by
  classical
  have hsurj : ∀ r : { r : Fin 2 → Option (Fin 2) // isOrderTwoRow r = true },
      ∃ (k : Fin 4) (σ : Equiv.Perm (Fin 2)), conjRow σ r.1 = orderTwoRow2Rep k := by
    rintro ⟨r, hr⟩
    have hr' : isOrderTwoRow (row2Equiv (row2Equiv.symm r)) = true := by
      rw [row2Equiv.apply_symm_apply]; exact hr
    have haux : ∀ c : Fin 3 × Fin 3, isOrderTwoRow (row2Equiv c) = true →
        ∃ (k : Fin 4) (j : Fin 2), conjRow (perm2 j) (row2Equiv c) = orderTwoRow2Rep k := by
      decide
    obtain ⟨k, j, hk⟩ := haux (row2Equiv.symm r) hr'
    rw [row2Equiv.apply_symm_apply] at hk
    exact ⟨k, perm2 j, hk⟩
  have hinj : ∀ (k₁ k₂ : Fin 4) (σ : Equiv.Perm (Fin 2)),
      conjRow σ (orderTwoRow2Rep k₁) = orderTwoRow2Rep k₂ → k₁ = k₂ := by
    intro k₁ k₂ σ h
    obtain ⟨j, rfl⟩ := perm2Equiv.surjective σ
    have haux : ∀ a b : Fin 4, ∀ i : Fin 2,
        conjRow (perm2 i) (orderTwoRow2Rep a) = orderTwoRow2Rep b → a = b := by decide
    exact haux k₁ k₂ j h
  refine (orderTwoQuotientEquiv 2).trans
    ⟨Quotient.lift (fun r ↦ (hsurj r).choose) ?_,
     fun k ↦ Quotient.mk _ ⟨orderTwoRow2Rep k, orderTwoRow2Rep_valid k⟩, ?_, ?_⟩
  · rintro a b ⟨σ, h⟩
    obtain ⟨σa, ha⟩ := (hsurj a).choose_spec
    obtain ⟨σb, hb⟩ := (hsurj b).choose_spec
    refine hinj _ _ (σb * σ * σa⁻¹) ?_
    rw [conjRow_mul, conjRow_mul, ((conjRow_eq_iff σa _ _).mp ha).symm, h, hb]
  · intro q
    refine Quotient.inductionOn q fun r ↦ Quotient.sound ?_
    obtain ⟨σ, h⟩ := (hsurj r).choose_spec
    exact ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h).symm⟩
  · intro k
    let r : { r : Fin 2 → Option (Fin 2) // isOrderTwoRow r = true } :=
      ⟨orderTwoRow2Rep k, orderTwoRow2Rep_valid k⟩
    obtain ⟨σ, h⟩ := (hsurj r).choose_spec
    exact (hinj k (hsurj r).choose σ h).symm

/-- Out of `9` candidate action tables on `Fin 2`, `6` define valid partial monoid actions of
`OrderTwoMonoid` (`3` total, `3` partial). -/
theorem orderTwo_fin2_card : Nat.card (PartialMonoidAction OrderTwoMonoid (Fin 2)) = 6 := by
  let e : { r : Fin 2 → Option (Fin 2) // isOrderTwoRow r = true } ≃
      { c : Fin 3 × Fin 3 // isOrderTwoRow (row2Equiv c) = true } :=
    Equiv.subtypeEquiv row2Equiv.symm fun r ↦ by rw [row2Equiv.apply_symm_apply]
  rw [Nat.card_congr (orderTwoActionEquivRow 2), Nat.card_congr e]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `4` isomorphism classes of partial monoid actions of `OrderTwoMonoid` on `Fin 2`. -/
theorem orderTwo_fin2_classes_card : Nat.card (Quotient (isoSetoid OrderTwoMonoid (Fin 2))) = 4 :=
  (Nat.card_congr orderTwoFin2ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No action of `OrderTwoMonoid` on `Fin 2` is simple, and the unique indecomposable class is
`orderTwoReset2Action` (`k = 1`). -/
theorem orderTwo_fin2_simple_and_indec (q : Quotient (isoSetoid OrderTwoMonoid (Fin 2))) :
    ¬ Quotient.lift (fun α : PartialMonoidAction OrderTwoMonoid (Fin 2) ↦ α.IsSimple)
        (fun _ _ h ↦ propext (Classical.choice h).isSimple_iff) q ∧
      (Quotient.lift (fun α : PartialMonoidAction OrderTwoMonoid (Fin 2) ↦ α.IsIndecomposable)
        (fun _ _ h ↦ propext (Classical.choice h).isIndecomposable_iff) q ↔
        orderTwoFin2ClassesEquiv q = 1) := by
  refine Quotient.inductionOn q fun α ↦ ?_
  let q0 : Quotient (isoSetoid OrderTwoMonoid (Fin 2)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (orderTwoFin2ClassesEquiv.left_inv q0).symm
  simp only [orderTwoActionEquivRow, Equiv.coe_fn_symm_mk, Equiv.toFun_as_coe] at e
  simp only [Quotient.lift_mk]
  rw [e.isSimple_iff, e.isIndecomposable_iff]
  clear e
  simp only [isSimple_ofActionTable2_iff, isIndecomposable_ofActionTable2_iff]
  have hfin : ∀ k : Fin 4,
      ¬ isSimpleTable2 OrderTwoMonoid (orderTwoTableOfRow (orderTwoRow2Rep k)) = true ∧
        (isIndecTable2 OrderTwoMonoid (orderTwoTableOfRow (orderTwoRow2Rep k)) = true ↔ k = 1) := by
    decide
  exact hfin (orderTwoFin2ClassesEquiv q0)

lemma isIdem3_eq_isOrderTwoRow (r : Fin 3 → Option (Fin 3)) :
    isIdem3 r = isOrderTwoRow r := by
  rw [Bool.eq_iff_iff, isIdem3_iff, isOrderTwoRow_iff]

/-- Validity of each `idem3Rep` representative for `OrderTwoMonoid`. -/
theorem idem3Rep_orderTwo_valid (j : Fin 7) : isOrderTwoRow (idem3Rep j) = true := by
  fin_cases j <;> decide

/-- Explicit bijection `Quotient (isoSetoid OrderTwoMonoid (Fin 3)) ≃ Fin 7`. -/
noncomputable def orderTwoFin3ClassesEquiv :
    Quotient (isoSetoid OrderTwoMonoid (Fin 3)) ≃ Fin 7 := by
  classical
  have hsurj : ∀ r : { r : Fin 3 → Option (Fin 3) // isOrderTwoRow r = true },
      ∃ (j : Fin 7) (σ : Equiv.Perm (Fin 3)), conjRow σ r.1 = idem3Rep j := by
    rintro ⟨r, hr⟩
    have hr3 : isIdem3 r = true := (isIdem3_eq_isOrderTwoRow r).trans hr
    let q := idem3OrbitEquiv.symm ⟨r, hr3⟩
    let σ := perm3 (idem3OrbitPerm q.1 q.2)
    have h1 : conjRow σ (idem3Rep q.1) = r :=
      congrArg Subtype.val (idem3OrbitEquiv.right_inv ⟨r, hr3⟩)
    exact ⟨q.1, σ⁻¹, ((conjRow_eq_iff σ _ _).mp h1).symm⟩
  refine (orderTwoQuotientEquiv 3).trans
    ⟨Quotient.lift (fun r ↦ (hsurj r).choose) ?_,
     fun j ↦ Quotient.mk _ ⟨idem3Rep j, idem3Rep_orderTwo_valid j⟩, ?_, ?_⟩
  · rintro a b ⟨σ, h⟩
    obtain ⟨σa, ha⟩ := (hsurj a).choose_spec
    obtain ⟨σb, hb⟩ := (hsurj b).choose_spec
    refine idem3_orbit_disjoint _ _ (σb * σ * σa⁻¹) ?_
    rw [conjRow_mul, conjRow_mul, ((conjRow_eq_iff σa _ _).mp ha).symm, h, hb]
  · intro q
    refine Quotient.inductionOn q fun r ↦ Quotient.sound ?_
    obtain ⟨σ, h⟩ := (hsurj r).choose_spec
    exact ⟨σ⁻¹, ((conjRow_eq_iff σ _ _).mp h).symm⟩
  · intro j
    let r : { r : Fin 3 → Option (Fin 3) // isOrderTwoRow r = true } :=
      ⟨idem3Rep j, idem3Rep_orderTwo_valid j⟩
    obtain ⟨σ, h⟩ := (hsurj r).choose_spec
    exact (idem3_orbit_disjoint j (hsurj r).choose σ h).symm

/-- Out of `64` candidate action tables on `Fin 3`, `23` define valid partial monoid actions of
`OrderTwoMonoid` (`10` total, `13` partial). -/
theorem orderTwo_fin3_card : Nat.card (PartialMonoidAction OrderTwoMonoid (Fin 3)) = 23 := by
  let e1 : { r : Fin 3 → Option (Fin 3) // isOrderTwoRow r = true } ≃
      { r : Fin 3 → Option (Fin 3) // isIdem3 r = true } :=
    Equiv.subtypeEquivRight fun r ↦ by rw [isIdem3_eq_isOrderTwoRow]
  rw [Nat.card_congr (orderTwoActionEquivRow 3), Nat.card_congr e1,
    Nat.card_congr idem3OrbitEquiv.symm]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- There are `7` isomorphism classes of partial monoid actions of `OrderTwoMonoid` on `Fin 3`. -/
theorem orderTwo_fin3_classes_card : Nat.card (Quotient (isoSetoid OrderTwoMonoid (Fin 3))) = 7 :=
  (Nat.card_congr orderTwoFin3ClassesEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- No action of `OrderTwoMonoid` on `Fin 3` is simple, and the unique indecomposable class is
the constant total action (`j = 4`). -/
theorem orderTwo_fin3_simple_and_indec (q : Quotient (isoSetoid OrderTwoMonoid (Fin 3))) :
    ¬ Quotient.lift (fun α : PartialMonoidAction OrderTwoMonoid (Fin 3) ↦ α.IsSimple)
        (fun _ _ h ↦ propext (Classical.choice h).isSimple_iff) q ∧
      (Quotient.lift (fun α : PartialMonoidAction OrderTwoMonoid (Fin 3) ↦ α.IsIndecomposable)
        (fun _ _ h ↦ propext (Classical.choice h).isIndecomposable_iff) q ↔
        orderTwoFin3ClassesEquiv q = 4) := by
  refine Quotient.inductionOn q fun α ↦ ?_
  let q0 : Quotient (isoSetoid OrderTwoMonoid (Fin 3)) := Quotient.mk _ α
  obtain ⟨e⟩ := Quotient.exact (orderTwoFin3ClassesEquiv.left_inv q0).symm
  simp only [orderTwoActionEquivRow, Equiv.coe_fn_symm_mk, Equiv.toFun_as_coe] at e
  simp only [Quotient.lift_mk]
  rw [e.isSimple_iff, e.isIndecomposable_iff]
  clear e
  simp only [isSimple_ofActionTable3_iff, isIndecomposable_ofActionTable3_iff]
  have hfin : ∀ j : Fin 7,
      ¬ isSimpleTable3 OrderTwoMonoid (orderTwoTableOfRow (idem3Rep j)) = true ∧
        (isIndecTable3 OrderTwoMonoid (orderTwoTableOfRow (idem3Rep j)) = true ↔ j = 4) := by
    decide
  exact hfin (orderTwoFin3ClassesEquiv q0)

/-- Arbitrary-carrier counts for `OrderTwoMonoid` actions on finite sets of cardinalities
`1`, `2`, and `3`. -/
theorem orderTwo_card_one_two_three_counts {X : Type*} :
    (Nat.card X = 1 →
      Nat.card (PartialMonoidAction OrderTwoMonoid X) = 2 ∧
      Nat.card (Quotient (isoSetoid OrderTwoMonoid X)) = 2) ∧
    (Nat.card X = 2 →
      Nat.card (PartialMonoidAction OrderTwoMonoid X) = 6 ∧
      Nat.card (Quotient (isoSetoid OrderTwoMonoid X)) = 4) ∧
    (Nat.card X = 3 →
      Nat.card (PartialMonoidAction OrderTwoMonoid X) = 23 ∧
      Nat.card (Quotient (isoSetoid OrderTwoMonoid X)) = 7) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 1 := Finite.equivFinOfCardEq h1
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨orderTwo_fin1_card, orderTwo_fin1_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨orderTwo_fin2_card, orderTwo_fin2_classes_card⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    rw [natCard_partialMonoidAction_eq_of_equiv e, natCard_quotient_isoSetoid_eq_of_equiv e]
    exact ⟨orderTwo_fin3_card, orderTwo_fin3_classes_card⟩

/-- General non-simplicity theorem for `OrderTwoMonoid` (Section 3.2): for every finite set $X$
with $|X| \ge 2$ (`2 ≤ Nat.card X`), no partial or total action of `OrderTwoMonoid` on $X$ is
simple. -/
theorem orderTwo_no_simple_of_two_le_card {X : Type*} [Finite X] (hcard : 2 ≤ Nat.card X)
    (α : PartialMonoidAction OrderTwoMonoid X) : ¬ α.IsSimple := by
  intro hsimp
  by_cases h2 : Nat.card X = 2
  · let e : X ≃ Fin 2 := Finite.equivFinOfCardEq h2
    have h2simp : (transportAction e α).IsSimple :=
      (transportActionEquiv e α).isSimple_iff.mp hsimp
    exact (orderTwo_fin2_simple_and_indec (Quotient.mk _ (transportAction e α))).1 h2simp
  · have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
    have hle := α.natCard_le_natCard_of_isSimple hsimp
    have hM : Nat.card OrderTwoMonoid = 2 := Nat.card_eq_fintype_card.trans card_orderTwoMonoid
    omega

end ClassificationCounts

end Papers.arxiv_2607_22946

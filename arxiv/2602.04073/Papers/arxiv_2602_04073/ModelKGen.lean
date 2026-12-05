module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.OrderModelK
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Generalized Ordering Model $\mathcal{K}_{\mathrm{gen}}$ and Stalnakerian Quasi-Selection Models

Formalizes the generalized ordering/quasi-selection countermodel construction supporting
Sections 4 and 5.2 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.ModelKGenWorld`, `finsetCode`, `finsetCode_inj`: worlds
  $\{-\infty\} \cup \mathcal{P}_{\mathrm{fin}}(\mathbb{N}) \cup \mathbb{Z}^-$ and their
  strictly ordered binary encoding.
* `Papers.arxiv_2602_04073.modelKGenFrame`, `modelKGenInterp`, `modelKGenOrderModel`:
  generalized ordering frame and model parametrized by `dBot` and `gBot`.
* `Papers.arxiv_2602_04073.complNatEquiv`, `negLeEquiv`, `isoDom`,
  `modelKGenOrderModel_formula_sla`: explicit domain involution between `.neg k` and `.wStar A`
  and the resulting formula-wise Strong Limit Assumption.
* `Papers.arxiv_2602_04073.quasiModelK`, `quasiModelK_isStalnakerian`, `quasiModelKRel`,
  `quasiModelKVar`: induced Stalnakerian quasi-selection models satisfying `dsRelFormula` (with
  globally and locally constant domains) and `dsFormula` (with variable domains).

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` Sections 4 and 5.2, lines 871–1272 and 1410–1435.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Worlds, Binary Finset Encoding, and Linear Order -/

/-- Worlds of the generalized ordering model: $-\infty$ (`.bot`), finite sets `A : Finset ℕ`
(`.wStar A`), and negative integers `k : NegInt` (`.neg k`). -/
inductive ModelKGenWorld : Type
  | bot
  | wStar (A : Finset ℕ)
  | neg (k : NegInt)
  deriving DecidableEq

/-- Inhabitedness of `ModelKGenWorld` via `.bot`. -/
instance instInhabitedModelKGenWorld : Inhabited ModelKGenWorld := ⟨.bot⟩

/-- Binary code $\sum_{n \in A} 2^n$ of a finite set of natural numbers. -/
def finsetCode (A : Finset ℕ) : ℕ :=
  A.sum (fun n ↦ 2 ^ n)

theorem finsetCode_def (A : Finset ℕ) : finsetCode A = A.sum (fun n ↦ 2 ^ n) := by rfl

private theorem finsetCode_erase_add {S : Finset ℕ} {N : ℕ} (hN : N ∈ S) :
    finsetCode S = finsetCode (S.erase N) + 2 ^ N := by
  simpa [finsetCode] using (Finset.sum_erase_add S (fun n ↦ 2 ^ n) hN).symm

private theorem finsetCode_lt_two_pow {S : Finset ℕ} {N : ℕ} (hS : ∀ x ∈ S, x < N) :
    finsetCode S < 2 ^ N := by
  induction N generalizing S with
  | zero =>
      have hEmp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        absurd (hS x hx) (Nat.not_lt_zero x)
      subst hEmp; simp [finsetCode]
  | succ N ih =>
      have hS' : ∀ x ∈ S.erase N, x < N := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hS x hxS)) hne
      have hlt := ih hS'
      by_cases hN : N ∈ S
      · rw [finsetCode_erase_add hN, Nat.pow_succ, Nat.mul_two]; omega
      · rw [Finset.erase_eq_self.mpr hN] at hlt
        have hpow : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ N)
        omega

private theorem finsetCode_eq_of_lt {N : ℕ} :
    ∀ {A B : Finset ℕ}, (∀ x ∈ A, x < N) → (∀ x ∈ B, x < N) →
      finsetCode A = finsetCode B → A = B := by
  induction N with
  | zero =>
      intro A B hA hB _
      have hAe : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        absurd (hA x hx) (Nat.not_lt_zero x)
      have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        absurd (hB x hx) (Nat.not_lt_zero x)
      rw [hAe, hBe]
  | succ N ih =>
      intro A B hA hB hcode
      have erase_lt : ∀ {S : Finset ℕ}, (∀ x ∈ S, x < N + 1) → ∀ x ∈ S.erase N, x < N :=
        fun hS x hx ↦ by
          rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hS x hxS)) hne
      have hA' := erase_lt hA; have hB' := erase_lt hB
      have hltA := finsetCode_lt_two_pow hA'; have hltB := finsetCode_lt_two_pow hB'
      by_cases hNA : N ∈ A <;> by_cases hNB : N ∈ B
      · rw [finsetCode_erase_add hNA, finsetCode_erase_add hNB] at hcode
        have heq := ih hA' hB' (by omega)
        rw [← Finset.insert_erase hNA, ← Finset.insert_erase hNB, heq]
      · rw [finsetCode_erase_add hNA] at hcode
        rw [Finset.erase_eq_self.mpr hNB] at hltB; omega
      · rw [finsetCode_erase_add hNB] at hcode
        rw [Finset.erase_eq_self.mpr hNA] at hltA; omega
      · rw [Finset.erase_eq_self.mpr hNA] at hA'
        rw [Finset.erase_eq_self.mpr hNB] at hB'
        exact ih hA' hB' hcode

/-- Binary encoding `finsetCode` is injective on `Finset ℕ`. -/
theorem finsetCode_inj : Function.Injective finsetCode := by
  intro A B hcode
  let U := A ∪ B
  let N := if hU : U.Nonempty then U.max' hU + 1 else 0
  have hbound : ∀ S : Finset ℕ, S ⊆ U → ∀ x ∈ S, x < N := fun S hSU x hx ↦ by
    dsimp [N]; split_ifs with hU
    exacts [Nat.lt_succ_of_le (Finset.le_max' U x (hSU hx)), absurd ⟨x, hSU hx⟩ hU]
  exact finsetCode_eq_of_lt (hbound A Finset.subset_union_left)
    (hbound B Finset.subset_union_right) hcode

/-- Comparison predicate for the linear order on `ModelKGenWorld`. -/
def ModelKGenWorld.le : ModelKGenWorld → ModelKGenWorld → Prop
  | .bot, _ => True
  | .wStar _, .bot => False
  | .wStar A, .wStar B => finsetCode A ≤ finsetCode B
  | .wStar _, .neg _ => True
  | .neg _, .bot => False
  | .neg _, .wStar _ => False
  | .neg j, .neg k => j ≤ k

/-- Decidability of `ModelKGenWorld.le`. -/
@[instance_reducible]
def ModelKGenWorld.decLe : DecidableRel ModelKGenWorld.le
  | .bot, _ => isTrue trivial
  | .wStar _, .bot => isFalse id
  | .wStar A, .wStar B => inferInstanceAs (Decidable (finsetCode A ≤ finsetCode B))
  | .wStar _, .neg _ => isTrue trivial
  | .neg _, .bot => isFalse id
  | .neg _, .wStar _ => isFalse id
  | .neg j, .neg k => inferInstanceAs (Decidable (j ≤ k))

/-- Linear order on `ModelKGenWorld`: `.bot < .wStar A` (ordered by `finsetCode`) `< .neg k`. -/
@[instance_reducible]
instance instLinearOrderModelKGenWorld : LinearOrder ModelKGenWorld where
  le := ModelKGenWorld.le
  lt a b := ModelKGenWorld.le a b ∧ ¬ ModelKGenWorld.le b a
  le_refl a := by cases a <;> first | trivial | exact le_rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      first | trivial | exact Nat.le_trans hab hbc | exact le_trans hab hbc
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b hab hba := by
    cases a <;> cases b <;>
      first | rfl | exact absurd hab id | exact absurd hba id |
        exact congrArg ModelKGenWorld.wStar (finsetCode_inj (Nat.le_antisymm hab hba)) |
        exact congrArg ModelKGenWorld.neg (le_antisymm hab hba)
  le_total a b := by
    cases a <;> cases b <;>
      first | exact Or.inl trivial | exact Or.inr trivial | exact Nat.le_total _ _ |
        exact le_total _ _
  toDecidableLE := ModelKGenWorld.decLe
  toDecidableEq := inferInstance

@[simp] theorem ModelKGenWorld.bot_le (w : ModelKGenWorld) : ModelKGenWorld.bot ≤ w := by
  change ModelKGenWorld.le .bot w; trivial

@[simp] theorem ModelKGenWorld.le_bot_iff {w : ModelKGenWorld} : w ≤ .bot ↔ w = .bot := by
  change ModelKGenWorld.le w .bot ↔ _; cases w <;> simp [ModelKGenWorld.le]

@[simp] theorem ModelKGenWorld.wStar_le_wStar_iff (A B : Finset ℕ) :
    ModelKGenWorld.wStar A ≤ .wStar B ↔ finsetCode A ≤ finsetCode B := by rfl

@[simp] theorem ModelKGenWorld.wStar_le_neg (A : Finset ℕ) (k : NegInt) :
    ModelKGenWorld.wStar A ≤ .neg k := by
  change ModelKGenWorld.le (.wStar A) (.neg k); trivial

theorem ModelKGenWorld.not_neg_le_wStar (k : NegInt) (A : Finset ℕ) :
    ¬ ModelKGenWorld.neg k ≤ .wStar A := by
  change ¬ ModelKGenWorld.le (.neg k) (.wStar A); exact id

@[simp] theorem ModelKGenWorld.neg_le_neg_iff (j k : NegInt) :
    ModelKGenWorld.neg j ≤ .neg k ↔ j ≤ k := by rfl

@[simp] theorem ModelKGenWorld.bot_lt_wStar (A : Finset ℕ) :
    ModelKGenWorld.bot < .wStar A := ⟨trivial, id⟩

@[simp] theorem ModelKGenWorld.bot_lt_neg (k : NegInt) :
    ModelKGenWorld.bot < .neg k := ⟨trivial, id⟩

@[simp] theorem ModelKGenWorld.wStar_lt_neg (A : Finset ℕ) (k : NegInt) :
    ModelKGenWorld.wStar A < .neg k := ⟨trivial, id⟩

@[simp] theorem ModelKGenWorld.wStar_lt_wStar_iff (A B : Finset ℕ) :
    ModelKGenWorld.wStar A < .wStar B ↔ finsetCode A < finsetCode B := by
  change (finsetCode A ≤ finsetCode B ∧ ¬ finsetCode B ≤ finsetCode A) ↔ _; omega

@[simp] theorem ModelKGenWorld.neg_lt_neg_iff (j k : NegInt) :
    ModelKGenWorld.neg j < .neg k ↔ j < k := by
  change (j ≤ k ∧ ¬ k ≤ j) ↔ _; exact lt_iff_le_not_ge.symm

/-! ### Generalized Ordering Frame and Model -/

/-- Predicate interpretation of the generalized ordering model, parametrized by `gBot` for the
interpretation of `G` at `.bot`. -/
def modelKGenInterp (gBot : Set (NegInt ⊕ ℕ)) : PredicateInterp ModelKGenWorld (NegInt ⊕ ℕ)
  | 1, 0, .bot => ∅
  | 1, 0, .wStar A => {args | ∃ m : ℕ, args 0 = Sum.inr m ∧ m ∉ A}
  | 1, 0, .neg k => {args | ∃ j : NegInt, args 0 = Sum.inl j ∧ j ≤ k}
  | 1, 1, .bot => {args | args 0 ∈ gBot}
  | 1, 1, .wStar _ => Set.univ
  | 1, 1, .neg _ => Set.univ
  | _, _, _ => ∅

/-- Generalized ordering frame parametrized by the local domain `dBot` at `.bot`. -/
abbrev modelKGenFrame (dBot : Set (NegInt ⊕ ℕ)) : OrderFrame.{0, 0} where
  World := ModelKGenWorld
  Domain := NegInt ⊕ ℕ
  nonempty_world := ⟨.bot⟩
  nonempty_domain := ⟨Sum.inl negOne⟩
  rel w x := w = .bot ∨ x = w
  leWorld w x y := (w = .bot ∧ x ≤ y) ∨ (w ≠ .bot ∧ x = w ∧ y = w)
  localDomain w := match w with | .bot => dBot | _ => Set.univ
  leWorld_sub_rel _ _ _ h := by rcases h with ⟨rfl, _⟩ | ⟨_, rfl, rfl⟩ <;> simp

/-- Generalized ordering model parametrized by `dBot` and `gBot`. -/
abbrev modelKGenOrderModel (dBot gBot : Set (NegInt ⊕ ℕ)) : OrderModel.{0, 0} where
  frame := modelKGenFrame dBot
  interp := modelKGenInterp gBot

@[simp] theorem modelKGenFrame_rel_iff (dBot : Set (NegInt ⊕ ℕ)) (w x : ModelKGenWorld) :
    (modelKGenFrame dBot).rel w x ↔ w = .bot ∨ x = w := by rfl

@[simp] theorem modelKGenFrame_leWorld_iff (dBot : Set (NegInt ⊕ ℕ)) (w x y : ModelKGenWorld) :
    (modelKGenFrame dBot).leWorld w x y ↔
      (w = .bot ∧ x ≤ y) ∨ (w ≠ .bot ∧ x = w ∧ y = w) := by rfl

@[simp] theorem modelKGenFrame_relSet_bot (dBot : Set (NegInt ⊕ ℕ)) :
    (modelKGenFrame dBot).relSet .bot = Set.univ := by
  ext x; rw [OrderFrame.mem_relSet_iff, modelKGenFrame_rel_iff]; simp

theorem modelKGenFrame_relSet_of_ne_bot (dBot : Set (NegInt ⊕ ℕ)) {w : ModelKGenWorld}
    (hw : w ≠ .bot) : (modelKGenFrame dBot).relSet w = {w} := by
  ext x; rw [OrderFrame.mem_relSet_iff, modelKGenFrame_rel_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.resolve_left hw, Or.inr⟩

@[simp] theorem modelKGenFrame_relSet_wStar (dBot : Set (NegInt ⊕ ℕ)) (A : Finset ℕ) :
    (modelKGenFrame dBot).relSet (.wStar A) = {.wStar A} :=
  modelKGenFrame_relSet_of_ne_bot dBot (by simp)

@[simp] theorem modelKGenFrame_relSet_neg (dBot : Set (NegInt ⊕ ℕ)) (k : NegInt) :
    (modelKGenFrame dBot).relSet (.neg k) = {.neg k} :=
  modelKGenFrame_relSet_of_ne_bot dBot (by simp)

@[simp] theorem modelKGenFrame_localDomain_bot (dBot : Set (NegInt ⊕ ℕ)) :
    (modelKGenFrame dBot).localDomain .bot = dBot := by rfl

@[simp] theorem modelKGenFrame_localDomain_wStar (dBot : Set (NegInt ⊕ ℕ)) (A : Finset ℕ) :
    (modelKGenFrame dBot).localDomain (.wStar A) = Set.univ := by rfl

@[simp] theorem modelKGenFrame_localDomain_neg (dBot : Set (NegInt ⊕ ℕ)) (k : NegInt) :
    (modelKGenFrame dBot).localDomain (.neg k) = Set.univ := by rfl

/-- `modelKGenFrame dBot` is a Lewisian ordering frame. -/
theorem modelKGenFrame_isLewisian (dBot : Set (NegInt ⊕ ℕ)) :
    (modelKGenFrame dBot).IsLewisian where
  refl _ := Or.inr rfl
  trans _ _ _ hxy hyz := by
    rcases hxy with ⟨rfl, hxy⟩ | ⟨hw, rfl, rfl⟩ <;> rcases hyz with ⟨h, hyz⟩ | ⟨hw', _, rfl⟩
    exacts [Or.inl ⟨rfl, le_trans hxy hyz⟩, absurd rfl hw', absurd h hw, Or.inr ⟨hw, rfl, rfl⟩]
  stronglyConnected {w _ _} hx hy := by
    by_cases hw : w = .bot
    · subst hw; exact (le_total _ _).imp (fun h ↦ Or.inl ⟨rfl, h⟩) (fun h ↦ Or.inl ⟨rfl, h⟩)
    · rw [hx.resolve_left hw, hy.resolve_left hw]; exact Or.inl (Or.inr ⟨hw, rfl, rfl⟩)
  weakCentering {w _} hx := by
    by_cases hw : w = .bot
    · subst hw; exact Or.inl ⟨rfl, ModelKGenWorld.bot_le _⟩
    · rw [hx.resolve_left hw]; exact Or.inr ⟨hw, rfl, rfl⟩
  strongCentering {w x} hxw := by
    rcases hxw with ⟨rfl, h2⟩ | h
    · exact ModelKGenWorld.le_bot_iff.mp h2
    · exact h.2.1

theorem modelKGenFrame_leWorld_antisymm (dBot : Set (NegInt ⊕ ℕ)) {w x y : ModelKGenWorld}
    (hxy : (modelKGenFrame dBot).leWorld w x y)
    (hyx : (modelKGenFrame dBot).leWorld w y x) : x = y := by
  rcases hxy with ⟨rfl, h1⟩ | ⟨hw, rfl, rfl⟩
  · rcases hyx with ⟨_, h2⟩ | ⟨hne, _⟩
    exacts [le_antisymm h1 h2, absurd rfl hne]
  · rcases hyx with ⟨h, _⟩ | ⟨_, h2, h3⟩
    exacts [absurd h hw, h2.trans h3.symm]

@[simp] theorem modelKGenOrderModel_not_satisfies_predF_bot {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (g : VarAssignment (NegInt ⊕ ℕ)) (x : ℕ) :
    ¬ (modelKGenOrderModel dBot gBot).Satisfies .bot g (.predF x : Formula s) := by
  rw [Formula.predF_def, Formula.unaryPred_def, OrderModel.satisfies_pred]
  exact Set.notMem_empty _

@[simp] theorem modelKGenOrderModel_satisfies_predF_wStar {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (A : Finset ℕ) (g : VarAssignment (NegInt ⊕ ℕ)) (x : ℕ) :
    (modelKGenOrderModel dBot gBot).Satisfies (.wStar A) g (.predF x : Formula s) ↔
      ∃ m : ℕ, g x = Sum.inr m ∧ m ∉ A := by
  rw [Formula.predF_def, Formula.unaryPred_def, OrderModel.satisfies_pred]; rfl

@[simp] theorem modelKGenOrderModel_satisfies_predF_neg {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (k : NegInt) (g : VarAssignment (NegInt ⊕ ℕ)) (x : ℕ) :
    (modelKGenOrderModel dBot gBot).Satisfies (.neg k) g (.predF x : Formula s) ↔
      ∃ j : NegInt, g x = Sum.inl j ∧ j ≤ k := by
  rw [Formula.predF_def, Formula.unaryPred_def, OrderModel.satisfies_pred]; rfl

@[simp] theorem modelKGenOrderModel_satisfies_predG_bot {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (g : VarAssignment (NegInt ⊕ ℕ)) (x : ℕ) :
    (modelKGenOrderModel dBot gBot).Satisfies .bot g (.predG x : Formula s) ↔ g x ∈ gBot := by
  rw [Formula.predG_def, Formula.unaryPred_def, OrderModel.satisfies_pred]; rfl

@[simp] theorem modelKGenOrderModel_satisfies_predG_wStar {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (A : Finset ℕ) (g : VarAssignment (NegInt ⊕ ℕ)) (x : ℕ) :
    (modelKGenOrderModel dBot gBot).Satisfies (.wStar A) g (.predG x : Formula s) := by
  rw [Formula.predG_def, Formula.unaryPred_def, OrderModel.satisfies_pred]; trivial

@[simp] theorem modelKGenOrderModel_satisfies_predG_neg {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (k : NegInt) (g : VarAssignment (NegInt ⊕ ℕ)) (x : ℕ) :
    (modelKGenOrderModel dBot gBot).Satisfies (.neg k) g (.predG x : Formula s) := by
  rw [Formula.predG_def, Formula.unaryPred_def, OrderModel.satisfies_pred]; trivial

theorem modelKGenOrderModel_satisfies_would_of_ne_bot {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) {w : ModelKGenWorld} (hw : w ≠ .bot)
    (g : VarAssignment (NegInt ⊕ ℕ)) (φ ψ : Formula s) :
    (modelKGenOrderModel dBot gBot).Satisfies w g (.would φ ψ) ↔
      ((modelKGenOrderModel dBot gBot).Satisfies w g φ →
        (modelKGenOrderModel dBot gBot).Satisfies w g ψ) := by
  let M := modelKGenOrderModel dBot gBot
  rw [OrderModel.satisfies_would, modelKGenFrame_relSet_of_ne_bot dBot hw,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨?_, fun himp ↦ ?_⟩
  · rintro (hempty | ⟨x, ⟨hxφ, hxw⟩, hxψ⟩) hwφ
    · exact False.elim (hempty w ⟨(OrderModel.mem_truthSet_iff M).mpr hwφ, rfl⟩)
    · rw [Set.mem_singleton_iff] at hxw; rw [hxw] at hxψ
      exact (OrderModel.mem_truthSet_iff M).mp
        (hxψ w ((OrderModel.mem_truthSet_iff M).mpr hwφ) (Or.inr ⟨hw, rfl, rfl⟩))
  · by_cases hwφ : M.Satisfies w g φ
    · refine Or.inr ⟨w, ⟨(OrderModel.mem_truthSet_iff M).mpr hwφ, rfl⟩, fun y _ hyw ↦ ?_⟩
      rcases hyw with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
      exacts [absurd rfl hw, (OrderModel.mem_truthSet_iff M).mpr (himp hwφ)]
    · exact Or.inl fun u ⟨huφ, huw⟩ ↦
        hwφ ((Set.mem_singleton_iff.mp huw) ▸ (OrderModel.mem_truthSet_iff M).mp huφ)

/-- At every non-`.bot` world `w`, conditional truth reduces to `φ.replaceWouldWithImp`. -/
theorem modelKGenOrderModel_satisfies_ne_bot {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) {w : ModelKGenWorld} (hw : w ≠ .bot)
    (g : VarAssignment (NegInt ⊕ ℕ)) (φ : Formula s) :
    (modelKGenOrderModel dBot gBot).Satisfies w g φ ↔
      (modelKGenOrderModel dBot gBot).Satisfies w g φ.replaceWouldWithImp := by
  induction φ generalizing g with
  | pred _ _ _ | extra _ => simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ =>
      rw [modelKGenOrderModel_satisfies_would_of_ne_bot _ _ hw, Formula.replaceWouldWithImp_would,
        OrderModel.satisfies_imp, ih₁, ih₂]
  | all x _ ih =>
      simp only [Formula.replaceWouldWithImp_all, OrderModel.satisfies_all]
      exact forall₂_congr fun a _ ↦ ih (Function.update g x a)

/-! ### Explicit Domain Isomorphism `.neg k` ↔ `.wStar A` and Formula-wise SLA -/

private def complBound (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.max' h + 1 else 0

private theorem lt_complBound_of_mem {A : Finset ℕ} {m : ℕ} (hm : m ∈ A) : m < complBound A := by
  dsimp [complBound]; split_ifs with h
  exacts [Nat.lt_succ_of_le (Finset.le_max' A m hm), absurd ⟨m, hm⟩ h]

private def complGaps (A : Finset ℕ) : List ℕ :=
  (List.range (complBound A)).filter (fun m ↦ !decide (m ∈ A))

private theorem mem_complGaps_iff {A : Finset ℕ} {m : ℕ} :
    m ∈ complGaps A ↔ m < complBound A ∧ m ∉ A := by
  simp [complGaps, List.mem_filter, List.mem_range]

private theorem nodup_complGaps (A : Finset ℕ) : (complGaps A).Nodup :=
  List.nodup_range.filter _

/-- Explicit equivalence `ℕ ≃ {m : ℕ // m ∉ A}` for any finite set `A : Finset ℕ`. -/
def complNatEquiv (A : Finset ℕ) : ℕ ≃ {m : ℕ // m ∉ A} where
  toFun n :=
    if hn : n < (complGaps A).length then
      ⟨(complGaps A)[n], (mem_complGaps_iff.mp (List.getElem_mem hn)).2⟩
    else
      ⟨complBound A + (n - (complGaps A).length), fun hm ↦ by
        have := lt_complBound_of_mem hm; omega⟩
  invFun x :=
    if x.1 < complBound A then (complGaps A).idxOf x.1
    else (complGaps A).length + (x.1 - complBound A)
  left_inv n := by
    dsimp only; split_ifs with hn hlt₁ hlt₂
    · have hidx_lt : (complGaps A).idxOf (complGaps A)[n] < (complGaps A).length :=
        List.idxOf_lt_length_iff.mpr (List.getElem_mem hn)
      have helem : (complGaps A)[(complGaps A).idxOf (complGaps A)[n]] = (complGaps A)[n] :=
        List.getElem_idxOf hidx_lt
      exact (nodup_complGaps A).getElem_inj_iff.mp helem
    · exact absurd (mem_complGaps_iff.mp (List.getElem_mem hn)).1 hlt₁
    · dsimp only at hlt₂; omega
    · dsimp only; omega
  right_inv x := by
    rcases x with ⟨m, hm⟩; dsimp only; split_ifs with hmB hn
    · exact Subtype.ext (List.getElem_idxOf hn)
    · exact absurd (List.idxOf_lt_length_iff.mpr (mem_complGaps_iff.mpr ⟨hmB, hm⟩)) hn
    · omega
    · exact Subtype.ext (by dsimp only; omega)

/-- Explicit equivalence `{j : NegInt // j ≤ k} ≃ ℕ` sending `j ↦ (k - j).toNat`. -/
def negLeEquiv (k : NegInt) : {j : NegInt // j ≤ k} ≃ ℕ where
  toFun j := (k.1 - j.1.1).toNat
  invFun n := ⟨⟨k.1 - (n : ℤ), by have := k.2; omega⟩, by change k.1 - (n : ℤ) ≤ k.1; omega⟩
  left_inv j := by
    rcases j with ⟨⟨j, hj0⟩, hj⟩
    change j ≤ k.1 at hj
    apply Subtype.ext; apply Subtype.ext; dsimp only; omega
  right_inv n := by dsimp only; omega

private def isoDomFun (k : NegInt) (A : Finset ℕ) : NegInt ⊕ ℕ → NegInt ⊕ ℕ
  | .inl j => if h : j ≤ k then .inr (complNatEquiv A (negLeEquiv k ⟨j, h⟩)).1 else .inl j
  | .inr m => if h : m ∈ A then .inr m else .inl (negLeEquiv k |>.symm
      ((complNatEquiv A).symm ⟨m, h⟩)).1

private theorem isoDomFun_involutive (k : NegInt) (A : Finset ℕ) :
    Function.Involutive (isoDomFun k A) := by
  intro x; cases x with
  | inl j =>
      by_cases hj : j ≤ k
      · have hnot := (complNatEquiv A (negLeEquiv k ⟨j, hj⟩)).2
        simp [isoDomFun, hj, hnot]
      · simp [isoDomFun, hj]
  | inr m =>
      by_cases hm : m ∈ A
      · simp [isoDomFun, hm]
      · have hle := ((negLeEquiv k).symm ((complNatEquiv A).symm ⟨m, hm⟩)).2
        simp [isoDomFun, hm, hle]

/-- Explicit domain involution on `NegInt ⊕ ℕ` swapping `{Sum.inl j | j ≤ k}` with
`{Sum.inr m | m ∉ A}` and fixing `{Sum.inl j | k < j}` and `{Sum.inr m | m ∈ A}`. -/
def isoDom (k : NegInt) (A : Finset ℕ) : (NegInt ⊕ ℕ) ≃ (NegInt ⊕ ℕ) where
  toFun := isoDomFun k A
  invFun := isoDomFun k A
  left_inv := isoDomFun_involutive k A
  right_inv := isoDomFun_involutive k A

theorem isoDom_involutive (k : NegInt) (A : Finset ℕ) :
    Function.Involutive (isoDom k A) :=
  isoDomFun_involutive k A

theorem isoDom_apply_inl_of_le (k : NegInt) (A : Finset ℕ) {j : NegInt} (hj : j ≤ k) :
    isoDom k A (.inl j) = .inr (complNatEquiv A (negLeEquiv k ⟨j, hj⟩)).1 := by
  change isoDomFun k A (.inl j) = _; simp [isoDomFun, hj]

theorem isoDom_apply_inl_of_gt (k : NegInt) (A : Finset ℕ) {j : NegInt} (hj : k < j) :
    isoDom k A (.inl j) = .inl j := by
  change isoDomFun k A (.inl j) = _; simp [isoDomFun, not_le.mpr hj]

theorem isoDom_apply_inr_of_mem (k : NegInt) (A : Finset ℕ) {m : ℕ} (hm : m ∈ A) :
    isoDom k A (.inr m) = .inr m := by
  change isoDomFun k A (.inr m) = _; simp [isoDomFun, hm]

theorem isoDom_apply_inr_of_notMem (k : NegInt) (A : Finset ℕ) {m : ℕ} (hm : m ∉ A) :
    isoDom k A (.inr m) =
      .inl ((negLeEquiv k).symm ((complNatEquiv A).symm ⟨m, hm⟩)).1 := by
  change isoDomFun k A (.inr m) = _; simp [isoDomFun, hm]

private theorem isoDom_mem_F_iff (k : NegInt) (A : Finset ℕ) (d : NegInt ⊕ ℕ) :
    (∃ m : ℕ, isoDom k A d = .inr m ∧ m ∉ A) ↔ (∃ j : NegInt, d = .inl j ∧ j ≤ k) := by
  cases d with
  | inl j =>
      by_cases hj : j ≤ k
      · rw [isoDom_apply_inl_of_le k A hj]
        exact ⟨fun _ ↦ ⟨j, rfl, hj⟩, fun _ ↦ ⟨_, rfl, (complNatEquiv A _).2⟩⟩
      · rw [isoDom_apply_inl_of_gt k A (lt_of_not_ge hj)]
        constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨j', h, hj'⟩; cases h; exact absurd hj' hj
  | inr m =>
      by_cases hm : m ∈ A
      · rw [isoDom_apply_inr_of_mem k A hm]
        constructor
        · rintro ⟨m', h, hm'⟩; cases h; exact absurd hm hm'
        · rintro ⟨_, h, _⟩; cases h
      · rw [isoDom_apply_inr_of_notMem k A hm]
        constructor <;> rintro ⟨_, h, _⟩ <;> cases h

/-- Domain isomorphism invariance: for any `>`-free formula `ψ`, satisfaction at `.neg k` under
`g'` equals satisfaction at `.wStar A` under `isoDom k A ∘ g'`. -/
theorem modelKGenOrderModel_satisfies_neg_iff_wStar {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (k : NegInt) (A : Finset ℕ) {ψ : Formula s}
    (hψ : ψ.IsWouldFree) (g' : VarAssignment (NegInt ⊕ ℕ)) :
    (modelKGenOrderModel dBot gBot).Satisfies (.neg k) g' ψ ↔
      (modelKGenOrderModel dBot gBot).Satisfies (.wStar A) (isoDom k A ∘ g') ψ := by
  induction ψ generalizing g' with
  | pred n i xs =>
      rw [OrderModel.satisfies_pred, OrderModel.satisfies_pred]
      rcases eq_or_ne n 1 with rfl | hn
      · rcases eq_or_ne i 0 with rfl | hi0
        · exact (isoDom_mem_F_iff k A (g' (xs 0))).symm
        · rcases eq_or_ne i 1 with rfl | hi1
          · simp [modelKGenOrderModel, modelKGenInterp]
          · change _ ∈ modelKGenInterp gBot 1 i (.neg k) ↔
              _ ∈ modelKGenInterp gBot 1 i (.wStar A)
            rcases i with _ | _ | i <;> simp_all [modelKGenInterp]
      · change _ ∈ modelKGenInterp gBot n i (.neg k) ↔
          _ ∈ modelKGenInterp gBot n i (.wStar A)
        rcases n with _ | _ | n <;> simp_all [modelKGenInterp]
  | extra a =>
      cases a with
      | exAtom x => simp
      | eqAtom x y => simp [(isoDom k A).apply_eq_iff_eq]
  | neg _ ih =>
      rw [Formula.isWouldFree_neg] at hψ
      rw [OrderModel.satisfies_neg, OrderModel.satisfies_neg, ih hψ]
  | imp _ _ ih₁ ih₂ =>
      rw [Formula.isWouldFree_imp] at hψ
      rw [OrderModel.satisfies_imp, OrderModel.satisfies_imp, ih₁ hψ.1, ih₂ hψ.2]
  | would _ _ => simp at hψ
  | all x _ ih =>
      rw [Formula.isWouldFree_all] at hψ
      simp only [OrderModel.satisfies_all, Set.mem_univ, forall_true_left]
      have hcomp : ∀ a, Function.update (isoDom k A ∘ g') x (isoDom k A a) =
          isoDom k A ∘ Function.update g' x a := fun a ↦ by
        funext u; by_cases hux : u = x <;> simp [hux]
      refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
      · rcases (isoDom k A).surjective b with ⟨a, rfl⟩
        rw [hcomp a]; exact (ih hψ (Function.update g' x a)).mp (h a)
      · have h' := h (isoDom k A a); rw [hcomp a] at h'
        exact (ih hψ (Function.update g' x a)).mpr h'

/-- Finite set of `ℕ`-coordinates assigned to free variables of `φ` under `g`. -/
def freeInrFinset {s : LangSig} (φ : Formula s) (g : VarAssignment (NegInt ⊕ ℕ)) : Finset ℕ :=
  φ.freeVars.biUnion fun x ↦ match g x with | .inr m => {m} | .inl _ => ∅

private theorem mem_freeInrFinset_of_eq {s : LangSig} {φ : Formula s}
    {g : VarAssignment (NegInt ⊕ ℕ)} {x m : ℕ} (hx : x ∈ φ.freeVars) (hgx : g x = .inr m) :
    m ∈ freeInrFinset φ g := by
  rw [freeInrFinset, Finset.mem_biUnion]
  exact ⟨x, hx, by simp [hgx]⟩

/-- Strict lower bound in `NegInt` below all `NegInt`-coordinates assigned to free variables of
`φ` under `g`. -/
def freeInlLowerBound {s : LangSig} (φ : Formula s)
    (g : VarAssignment (NegInt ⊕ ℕ)) : NegInt :=
  let J : Finset NegInt := insert negOne (φ.freeVars.biUnion fun x ↦
    match g x with | .inl j => {j} | .inr _ => ∅)
  predNeg (J.min' ⟨negOne, Finset.mem_insert_self _ _⟩)

private theorem freeInlLowerBound_lt {s : LangSig} {φ : Formula s}
    {g : VarAssignment (NegInt ⊕ ℕ)} {x : ℕ} {j : NegInt}
    (hx : x ∈ φ.freeVars) (hgx : g x = .inl j) :
    freeInlLowerBound φ g < j := by
  dsimp only [freeInlLowerBound]
  have hj : j ∈ insert negOne (φ.freeVars.biUnion fun x ↦
      match g x with | .inl j => {j} | .inr _ => ∅) :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, by simp [hgx]⟩)
  exact lt_of_lt_of_le (predNeg_lt _) (Finset.min'_le _ _ hj)

/-- Whenever `k ≤ freeInlLowerBound φ g`, `.neg k` and `.wStar (freeInrFinset φ g)` agree on `φ`
under `g`. -/
theorem modelKGenOrderModel_satisfies_neg_iff_wStar_free {s : LangSig}
    (dBot gBot : Set (NegInt ⊕ ℕ)) (φ : Formula s) (g : VarAssignment (NegInt ⊕ ℕ))
    {k : NegInt} (hk : k ≤ freeInlLowerBound φ g) :
    (modelKGenOrderModel dBot gBot).Satisfies (.neg k) g φ ↔
      (modelKGenOrderModel dBot gBot).Satisfies (.wStar (freeInrFinset φ g)) g φ := by
  let M := modelKGenOrderModel dBot gBot
  let A := freeInrFinset φ g
  rw [modelKGenOrderModel_satisfies_ne_bot dBot gBot (by simp) g φ,
    modelKGenOrderModel_satisfies_ne_bot dBot gBot (by simp) g φ,
    modelKGenOrderModel_satisfies_neg_iff_wStar dBot gBot k A
      (Formula.isWouldFree_replaceWouldWithImp φ) g]
  apply M.satisfies_congr
  intro x hx
  rw [Formula.freeVars_replaceWouldWithImp] at hx
  rcases hgx : g x with j | m
  · simp only [Function.comp_apply, hgx]
    exact isoDom_apply_inl_of_gt k A (lt_of_le_of_lt hk (freeInlLowerBound_lt hx hgx))
  · simp only [Function.comp_apply, hgx]
    exact isoDom_apply_inr_of_mem k A (mem_freeInrFinset_of_eq hx hgx)

/-- Formula-wise Strong Limit Assumption for `modelKGenOrderModel`: every formula's truth set
within `relSet w` is either empty or has a `leWorld w`-minimum element. -/
theorem modelKGenOrderModel_formula_sla {s : LangSig} (dBot gBot : Set (NegInt ⊕ ℕ))
    (φ : Formula s) (g : VarAssignment (NegInt ⊕ ℕ)) (w : ModelKGenWorld) :
    (modelKGenOrderModel dBot gBot).truthSet φ g ∩ (modelKGenFrame dBot).relSet w = ∅ ∨
      ((modelKGenFrame dBot).minWorlds w
        ((modelKGenOrderModel dBot gBot).truthSet φ g)).Nonempty := by
  classical
  let M := modelKGenOrderModel dBot gBot
  by_cases hw : w = .bot
  · subst hw
    by_cases hempty : M.truthSet φ g ∩ (modelKGenFrame dBot).relSet .bot = ∅
    · exact Or.inl hempty
    · right
      rw [modelKGenFrame_relSet_bot, Set.inter_univ, ← ne_eq,
        ← Set.nonempty_iff_ne_empty] at hempty
      by_cases hbot : ModelKGenWorld.bot ∈ M.truthSet φ g
      · refine ⟨.bot, (OrderFrame.mem_minWorlds_iff _).mpr
          ⟨hbot, Or.inl rfl, fun y _ _ ↦ Or.inl ⟨rfl, ModelKGenWorld.bot_le y⟩⟩⟩
      · by_cases hwStar : ∃ B : Finset ℕ, ModelKGenWorld.wStar B ∈ M.truthSet φ g
        · let P : ℕ → Prop := fun n ↦ ∃ B : Finset ℕ, finsetCode B = n ∧
            ModelKGenWorld.wStar B ∈ M.truthSet φ g
          have hP : ∃ n, P n := let ⟨B, hB⟩ := hwStar; ⟨finsetCode B, B, rfl, hB⟩
          rcases Nat.find_spec hP with ⟨B₀, hB₀_code, hB₀_mem⟩
          refine ⟨.wStar B₀, (OrderFrame.mem_minWorlds_iff _).mpr
            ⟨hB₀_mem, Or.inl rfl, fun y hy _ ↦ Or.inl ⟨rfl, ?_⟩⟩⟩
          cases y with
          | bot => exact absurd hy hbot
          | wStar B =>
              exact ModelKGenWorld.wStar_le_wStar_iff _ _ |>.mpr
                (hB₀_code.symm ▸ Nat.find_min' hP ⟨B, rfl, hy⟩)
          | neg j => exact ModelKGenWorld.wStar_le_neg B₀ j
        · push Not at hwStar
          let k₀ := freeInlLowerBound φ g
          have hneg_gt : ∀ j : NegInt, ModelKGenWorld.neg j ∈ M.truthSet φ g → k₀ < j := by
            intro j hj; by_contra hle; rw [not_lt] at hle
            have hsat : M.Satisfies (.neg j) g φ := (OrderModel.mem_truthSet_iff M).mp hj
            have hwS :=
              (modelKGenOrderModel_satisfies_neg_iff_wStar_free dBot gBot φ g hle).mp hsat
            exact hwStar (freeInrFinset φ g) ((OrderModel.mem_truthSet_iff M).mpr hwS)
          let Q : ℕ → Prop := fun n ↦ ∃ j : NegInt, (j.1 - k₀.1).toNat = n ∧
            ModelKGenWorld.neg j ∈ M.truthSet φ g
          have hQ : ∃ n, Q n := by
            rcases hempty with ⟨y, hy⟩; cases y with
            | bot => exact absurd hy hbot
            | wStar B => exact absurd hy (hwStar B)
            | neg j => exact ⟨(j.1 - k₀.1).toNat, j, rfl, hy⟩
          rcases Nat.find_spec hQ with ⟨j₀, hj₀_code, hj₀_mem⟩
          have hj₀_gt : k₀ < j₀ := hneg_gt j₀ hj₀_mem
          refine ⟨.neg j₀, (OrderFrame.mem_minWorlds_iff _).mpr
            ⟨hj₀_mem, Or.inl rfl, fun y hy _ ↦ Or.inl ⟨rfl, ?_⟩⟩⟩
          cases y with
          | bot => exact absurd hy hbot
          | wStar B => exact absurd hy (hwStar B)
          | neg j =>
              have hj_gt : k₀ < j := hneg_gt j hy
              have hle : (j₀.1 - k₀.1).toNat ≤ (j.1 - k₀.1).toNat :=
                hj₀_code.symm ▸ Nat.find_min' hQ ⟨j, rfl, hy⟩
              change k₀.1 < j₀.1 at hj₀_gt
              change k₀.1 < j.1 at hj_gt
              change j₀.1 ≤ j.1
              omega
  · by_cases hw_mem : w ∈ M.truthSet φ g
    · refine Or.inr ⟨w, (OrderFrame.mem_minWorlds_iff _).mpr ⟨hw_mem, Or.inr rfl, ?_⟩⟩
      intro y _ hyR
      rw [← OrderFrame.mem_relSet_iff, modelKGenFrame_relSet_of_ne_bot dBot hw,
        Set.mem_singleton_iff] at hyR
      subst hyR; exact Or.inr ⟨hw, rfl, rfl⟩
    · refine Or.inl ?_
      rw [modelKGenFrame_relSet_of_ne_bot dBot hw]
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hx rfl; exact hw_mem hx

/-! ### Induced Stalnakerian Quasi-Selection Models -/

/-- Stalnakerian quasi-selection model induced by `modelKGenOrderModel dBot gBot` via formula-wise
minimal worlds. -/
abbrev quasiModelK (s : LangSig) (dBot gBot : Set (NegInt ⊕ ℕ)) :
    QuasiSelectionModel.{0, 0} s where
  frame :=
    { World := ModelKGenWorld
      Domain := NegInt ⊕ ℕ
      nonempty_world := ⟨.bot⟩
      nonempty_domain := ⟨Sum.inl negOne⟩
      rel := (modelKGenFrame dBot).rel
      sel := fun φ w g ↦
        (modelKGenFrame dBot).minWorlds w ((modelKGenOrderModel dBot gBot).truthSet φ g)
      localDomain := (modelKGenFrame dBot).localDomain
      sel_subset_rel := fun _ _ _ _ hx ↦ ((OrderFrame.mem_minWorlds_iff _).mp hx).2.1 }
  interp := modelKGenInterp gBot

/-- Truth sets in `quasiModelK s dBot gBot` coincide with those in `modelKGenOrderModel`. -/
theorem quasiModelK_truthSet_eq {s : LangSig} (dBot gBot : Set (NegInt ⊕ ℕ))
    (φ : Formula s) (g : VarAssignment (NegInt ⊕ ℕ)) :
    (quasiModelK s dBot gBot).truthSet φ g = (modelKGenOrderModel dBot gBot).truthSet φ g := by
  let Q := quasiModelK s dBot gBot
  let M := modelKGenOrderModel dBot gBot
  induction φ generalizing g with
  | pred _ _ _ => ext w; rw [QuasiSelectionModel.mem_truthSet_iff,
      QuasiSelectionModel.satisfies_pred, OrderModel.mem_truthSet_iff, OrderModel.satisfies_pred]
  | extra a => cases a with
    | exAtom _ => ext w; rw [← Formula.exPred_def, QuasiSelectionModel.mem_truthSet_iff,
        QuasiSelectionModel.satisfies_exPred, OrderModel.mem_truthSet_iff,
        OrderModel.satisfies_exPred]
    | eqAtom _ _ => ext w; rw [← Formula.eqPred_def, QuasiSelectionModel.mem_truthSet_iff,
        QuasiSelectionModel.satisfies_eqPred, OrderModel.mem_truthSet_iff,
        OrderModel.satisfies_eqPred]
  | neg _ ih => ext w; rw [QuasiSelectionModel.mem_truthSet_iff,
      QuasiSelectionModel.satisfies_neg, ← QuasiSelectionModel.mem_truthSet_iff, ih,
      OrderModel.mem_truthSet_iff, ← OrderModel.satisfies_neg, ← OrderModel.mem_truthSet_iff]
  | imp _ _ ih₁ ih₂ => ext w; rw [QuasiSelectionModel.mem_truthSet_iff,
      QuasiSelectionModel.satisfies_imp, ← QuasiSelectionModel.mem_truthSet_iff,
      ← QuasiSelectionModel.mem_truthSet_iff, ih₁, ih₂, OrderModel.mem_truthSet_iff,
      OrderModel.mem_truthSet_iff, ← OrderModel.satisfies_imp, ← OrderModel.mem_truthSet_iff]
  | would φ ψ _ ih₂ =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_would,
        OrderModel.mem_truthSet_iff]
      rcases modelKGenOrderModel_formula_sla dBot gBot φ g w with hempty | hmin
      · have hmin_empty : (modelKGenFrame dBot).minWorlds w (M.truthSet φ g) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            rw [OrderFrame.mem_minWorlds_iff] at hu
            have hmem : u ∈ M.truthSet φ g ∩ (modelKGenFrame dBot).relSet w :=
              ⟨hu.1, (OrderFrame.mem_relSet_iff _).mpr hu.2.1⟩
            rw [hempty] at hmem; exact hmem
        have h1 : Q.frame.sel φ w g ⊆ Q.truthSet ψ g := by
          change (modelKGenFrame dBot).minWorlds w (M.truthSet φ g) ⊆ _
          rw [hmin_empty]; exact Set.empty_subset _
        have h2 : M.Satisfies w g (.would φ ψ) :=
          (OrderModel.satisfies_would M w g φ ψ).mpr (Or.inl hempty)
        exact iff_of_true h1 h2
      · rw [M.satisfies_would_iff_minWorlds_subset_of_nonempty
          (fun h1 h2 ↦ modelKGenFrame_leWorld_antisymm dBot h1 h2) hmin, ih₂]
  | all _ _ ih =>
      ext w; rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_all,
        OrderModel.mem_truthSet_iff, OrderModel.satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← QuasiSelectionModel.mem_truthSet_iff, ih, OrderModel.mem_truthSet_iff]

theorem quasiModelK_satisfies_iff {s : LangSig} (dBot gBot : Set (NegInt ⊕ ℕ))
    (w : ModelKGenWorld) (g : VarAssignment (NegInt ⊕ ℕ)) (φ : Formula s) :
    (quasiModelK s dBot gBot).Satisfies w g φ ↔
      (modelKGenOrderModel dBot gBot).Satisfies w g φ := by
  rw [QuasiSelectionModel.satisfies_def, quasiModelK_truthSet_eq, ← OrderModel.satisfies_def]

/-- `quasiModelK s dBot gBot` is a Stalnakerian quasi-selection model for every `s`, `dBot`, and
`gBot`. -/
theorem quasiModelK_isStalnakerian (s : LangSig) (dBot gBot : Set (NegInt ⊕ ℕ)) :
    (quasiModelK s dBot gBot).IsStalnakerian where
  success φ w g ⦃_⦄ hx := by
    rw [quasiModelK_truthSet_eq]
    exact ((OrderFrame.mem_minWorlds_iff _).mp hx).1
  weakCentering φ w g hw := by
    rw [quasiModelK_truthSet_eq] at hw
    exact (OrderFrame.mem_minWorlds_iff _).mpr ⟨hw, (modelKGenFrame_isLewisian dBot).refl w,
      fun _ _ hyR ↦ (modelKGenFrame_isLewisian dBot).weakCentering hyR⟩
  limitAssumption φ w g hempty := by
    rw [quasiModelK_truthSet_eq]
    rcases modelKGenOrderModel_formula_sla dBot gBot φ g w with hcap | ⟨m, hm⟩
    · rw [Set.eq_empty_iff_forall_notMem] at hcap ⊢
      intro x hx; exact hcap x ⟨hx.1, (OrderFrame.mem_relSet_iff _).mpr hx.2⟩
    · exfalso; change m ∈ (quasiModelK s dBot gBot).frame.sel φ w g at hm
      rw [hempty] at hm; exact hm
  uniformity φ ψ w g hφψ hψφ := by
    rw [quasiModelK_truthSet_eq] at hφψ hψφ
    let M := modelKGenOrderModel dBot gBot
    let F := modelKGenFrame dBot
    have hL := modelKGenFrame_isLewisian dBot
    have hdir : ∀ {α β : Formula s},
        F.minWorlds w (M.truthSet α g) ⊆ M.truthSet β g →
        F.minWorlds w (M.truthSet β g) ⊆ M.truthSet α g →
        F.minWorlds w (M.truthSet α g) ⊆ F.minWorlds w (M.truthSet β g) := by
      intro α β hαβ hβα x hx
      rcases (OrderFrame.mem_minWorlds_iff F).mp hx with ⟨_, hxR, hxmin⟩
      refine (OrderFrame.mem_minWorlds_iff F).mpr ⟨hαβ hx, hxR, fun y hyβ hyR ↦ ?_⟩
      rcases modelKGenOrderModel_formula_sla dBot gBot β g w with hcap | ⟨m, hm⟩
      · exfalso
        have hmem : y ∈ M.truthSet β g ∩ F.relSet w :=
          ⟨hyβ, (OrderFrame.mem_relSet_iff F).mpr hyR⟩
        rw [hcap] at hmem; exact hmem
      · rcases (OrderFrame.mem_minWorlds_iff F).mp hm with ⟨_, hmR, hm_min⟩
        exact hL.trans hxR hmR hyR (hxmin m (hβα hm) hmR) (hm_min y hyβ hyR)
    exact Set.Subset.antisymm (hdir hφψ hψφ) (hdir hψφ hφψ)
  uniqueness φ w g ⦃_⦄ hx ⦃_⦄ hy := by
    have hx' := (OrderFrame.mem_minWorlds_iff _).mp hx
    have hy' := (OrderFrame.mem_minWorlds_iff _).mp hy
    exact modelKGenFrame_leWorld_antisymm dBot (hx'.2.2 _ hy'.1 hy'.2.1)
      (hy'.2.2 _ hx'.1 hx'.2.1)
  sel_congr {_} w {_ _} h := by
    dsimp [quasiModelK]
    rw [(modelKGenOrderModel dBot gBot).truthSet_congr h]

private theorem modelKGen_satisfies_pos_predF_bot {s : LangSig} (dBot gBot : Set (NegInt ⊕ ℕ))
    (g : VarAssignment (NegInt ⊕ ℕ)) (j : NegInt) :
    (modelKGenOrderModel dBot gBot).Satisfies .bot (Function.update g 0 (.inl j))
      (Formula.predF 0 : Formula s).pos := by
  let M := modelKGenOrderModel dBot gBot
  rw [Formula.pos_def, OrderModel.satisfies_neg, OrderModel.satisfies_would,
    modelKGenFrame_relSet_bot, Set.inter_univ]
  rintro (hempty | ⟨x, hxφ, hbot⟩)
  · have hmem : ModelKGenWorld.neg j ∈ M.truthSet (.predF 0 : Formula s)
        (Function.update g 0 (.inl j)) := by
      rw [OrderModel.mem_truthSet_iff, modelKGenOrderModel_satisfies_predF_neg]
      exact ⟨j, by simp, le_rfl⟩
    rw [hempty] at hmem; exact hmem
  · exact OrderModel.not_satisfies_bot M x _
      ((OrderModel.mem_truthSet_iff M).mp (hbot x hxφ (Or.inl ⟨rfl, le_rfl⟩)))

private theorem modelKGen_satisfies_dsStep_bot {s : LangSig} (dBot gBot : Set (NegInt ⊕ ℕ))
    (g : VarAssignment (NegInt ⊕ ℕ)) (j : NegInt) :
    (modelKGenOrderModel dBot gBot).Satisfies .bot
      (Function.update (Function.update g 0 (.inl j)) 1 (.inl (predNeg j)))
      (.would ((Formula.predF 0 : Formula s).or (.predF 1)) (.neg (.predF 0))) := by
  let g' := Function.update (Function.update g 0 (.inl j)) 1 (.inl (predNeg j))
  rw [OrderModel.satisfies_would, modelKGenFrame_relSet_bot, Set.inter_univ]
  refine Or.inr ⟨.neg (predNeg j), ?_, fun y hy hyle ↦ ?_⟩
  · rw [OrderModel.mem_truthSet_iff, OrderModel.satisfies_or]
    refine Or.inr ?_
    rw [modelKGenOrderModel_satisfies_predF_neg]
    exact ⟨predNeg j, by simp, le_rfl⟩
  · rw [OrderModel.mem_truthSet_iff, OrderModel.satisfies_neg]
    cases y with
    | bot => exact modelKGenOrderModel_not_satisfies_predF_bot _ _ g' 0
    | wStar B =>
        rw [modelKGenOrderModel_satisfies_predF_wStar]
        rintro ⟨m, hm, _⟩; simp at hm
    | neg r =>
        rw [modelKGenOrderModel_satisfies_predF_neg]
        rintro ⟨j', hj', hj'r⟩
        have hj'j : j' = j := by simpa using hj'.symm
        rw [hj'j] at hj'r
        rcases hyle with ⟨_, hle⟩ | ⟨hne, _⟩
        · rw [ModelKGenWorld.neg_le_neg_iff] at hle
          exact not_lt_of_ge (le_trans hj'r hle) (predNeg_lt j)
        · exact absurd rfl hne

/-- Globally constant Stalnakerian quasi-selection model for `dsRelFormula`:
`dBot = Set.univ`, `gBot = Set.range Sum.inl`. -/
abbrev quasiModelKRel (s : LangSig) : QuasiSelectionModel.{0, 0} s :=
  quasiModelK s Set.univ (Set.range Sum.inl)

theorem quasiModelKRel_isStalnakerian (s : LangSig) : (quasiModelKRel s).IsStalnakerian :=
  quasiModelK_isStalnakerian s Set.univ (Set.range Sum.inl)

theorem quasiModelKRel_isGloballyConstant (s : LangSig) :
    (quasiModelKRel s).frame.IsGloballyConstant := by
  rw [QuasiSelectionFrame.isGloballyConstant_def]; intro w; cases w <;> rfl

theorem quasiModelKRel_isLocallyConstant (s : LangSig) :
    (quasiModelKRel s).frame.IsLocallyConstant := by
  rw [QuasiSelectionFrame.isLocallyConstant_def]; intro w v _; cases w <;> cases v <;> rfl

/-- `quasiModelKRel s` satisfies `dsRelFormula` at `.bot` under every variable assignment `g`. -/
theorem quasiModelKRel_satisfies_dsRelFormula (s : LangSig)
    (g : VarAssignment (NegInt ⊕ ℕ)) :
    (quasiModelKRel s).Satisfies .bot g dsRelFormula := by
  rw [quasiModelK_satisfies_iff, dsRelFormula_def, OrderModel.satisfies_and,
    OrderModel.satisfies_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [OrderModel.satisfies_ex]
    exact ⟨.inl negOne, trivial, by simp⟩
  · rw [OrderModel.satisfies_all]
    rintro a _; rw [OrderModel.satisfies_imp, modelKGenOrderModel_satisfies_predG_bot]
    rintro ⟨j, rfl⟩
    exact modelKGen_satisfies_pos_predF_bot _ _ g j
  · rw [OrderModel.satisfies_all]
    rintro a _; rw [OrderModel.satisfies_imp, modelKGenOrderModel_satisfies_predG_bot]
    rintro ⟨j, rfl⟩
    rw [OrderModel.satisfies_ex]
    exact ⟨.inl (predNeg j), trivial, (OrderModel.satisfies_and _ _ _ _ _).mpr
      ⟨by simp, modelKGen_satisfies_dsStep_bot _ _ g j⟩⟩

/-- Variable-domain Stalnakerian quasi-selection model for `dsFormula`:
`dBot = Set.range Sum.inl`, `gBot = ∅`. -/
abbrev quasiModelKVar (s : LangSig) : QuasiSelectionModel.{0, 0} s :=
  quasiModelK s (Set.range Sum.inl) ∅

theorem quasiModelKVar_isStalnakerian (s : LangSig) : (quasiModelKVar s).IsStalnakerian :=
  quasiModelK_isStalnakerian s (Set.range Sum.inl) ∅

/-- `quasiModelKVar s` satisfies `dsFormula` at `.bot` under every variable assignment `g`. -/
theorem quasiModelKVar_satisfies_dsFormula (s : LangSig)
    (g : VarAssignment (NegInt ⊕ ℕ)) :
    (quasiModelKVar s).Satisfies .bot g dsFormula := by
  rw [quasiModelK_satisfies_iff, dsFormula_def, OrderModel.satisfies_and,
    OrderModel.satisfies_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [OrderModel.satisfies_ex]
    exact ⟨.inl negOne, ⟨negOne, rfl⟩, OrderModel.satisfies_top _ _ _⟩
  · rw [OrderModel.satisfies_all]
    rintro _ ⟨j, rfl⟩
    exact modelKGen_satisfies_pos_predF_bot _ _ g j
  · rw [OrderModel.satisfies_all]
    rintro _ ⟨j, rfl⟩
    rw [OrderModel.satisfies_ex]
    exact ⟨.inl (predNeg j), ⟨predNeg j, rfl⟩, modelKGen_satisfies_dsStep_bot _ _ g j⟩

end Papers.arxiv_2602_04073

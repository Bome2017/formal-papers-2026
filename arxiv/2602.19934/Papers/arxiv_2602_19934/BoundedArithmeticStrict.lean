module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.BoundedArithmeticPV0
import Mathlib.Tactic.FinCases

/-!
# Strict Normal Forms and Quantifier Exchange in Bounded Arithmetic

This module establishes the strict prenexification closure properties for `sΣ^b_i` / `sΠ^b_i`
formulas over `TPV 0` (`PV_1`) and proves the sharply bounded quantifier exchange propositions from
Section 1 (`preliminaries.tex:97-113`):

* Quantifier-free guarding (`strict_guard_and`, `strict_guard_imp`), negation (`strict_neg`),
  level lifting (`strict_lift_prev`, `strict_lift_le`), quantifier merging (`strict_merge_bdEx`,
  `strict_merge_bdAll`), Boolean closure (`strict_inf_sup`), and `b`-sharply bounded universal
  absorption (`strict_bSbdAll_of_pi`).
* `prop_bd_exchange` (`preliminaries.tex:103-113`): over `TPV 0 + BB(sΣ^b_{i+1}, b)`, every
  `bΣ^b_{i+1}` (resp. `bΠ^b_{i+1}`) formula is equivalent to a strict `sΣ^b_{i+1}` (resp.
  `sΠ^b_{i+1}`) formula.
* `prop_exchange` (`preliminaries.tex:97-99`): over `TPV 0 + BB(sΣ^b_{i+1})`, every `Σ^b_{i+1}`
  (resp. `Π^b_{i+1}`) formula is equivalent to a strict `sΣ^b_{i+1}` (resp. `sΠ^b_{i+1}`)
  formula.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

/-! ### Formula-class preservation under simultaneous substitution `substVar` -/

section SubstVar

variable {L : FirstOrder.Language.{0, 0}}

theorem isQF_substVar {α β : Type} {k n : ℕ} (f : α ⊕ Fin k → L.Term (β ⊕ Fin n))
    {φ : L.BoundedFormula α k} (h : φ.IsQF) : (substVar f φ).IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem isSharpBounded_substVar {α β : Type} {k : ℕ} {φ : (PVLang 0).BoundedFormula α k}
    (h : IsSharpBounded φ) :
    ∀ {n : ℕ} (f : α ⊕ Fin k → (PVLang 0).Term (β ⊕ Fin n)),
      IsSharpBounded (substVar f φ) := by
  induction h with
  | of_isQF hqf => intro _ f; exact .of_isQF (isQF_substVar f hqf)
  | imp _ _ ih₁ ih₂ => intro _ f; exact .imp (ih₁ f) (ih₂ f)
  | sbdEx _ _ ih => intro _ f; rw [substVar_sbdEx]; exact .sbdEx _ (ih _)
  | sbdAll _ _ ih => intro _ f; rw [substVar_sbdAll]; exact .sbdAll _ (ih _)

theorem isBArith_substVar {α β : Type} {pol : Bool} {i k : ℕ}
    {φ : (PVLang 0).BoundedFormula α k} (h : IsBArith pol i φ) :
    ∀ {n : ℕ} (f : α ⊕ Fin k → (PVLang 0).Term (β ⊕ Fin n)),
      IsBArith pol i (substVar f φ) := by
  induction h with
  | zero h0 => intro _ f; exact .zero (isSharpBounded_substVar h0 f)
  | of_prev _ ih => intro _ f; exact .of_prev (ih f)
  | bdEx _ _ ih => intro _ f; rw [substVar_bdEx]; exact .bdEx _ (ih _)
  | bdAll _ _ ih => intro _ f; rw [substVar_bdAll]; exact .bdAll _ (ih _)
  | not _ ih => intro _ f; exact .not (ih f)
  | sbdEx _ _ ih => intro _ f; rw [substVar_sbdEx]; exact .sbdEx _ (ih _)
  | sbdAll _ _ ih => intro _ f; rw [substVar_sbdAll]; exact .sbdAll _ (ih _)
  | inf _ _ ih₁ ih₂ => intro _ f; exact .inf (ih₁ f) (ih₂ f)
  | sup _ _ ih₁ ih₂ => intro _ f; exact .sup (ih₁ f) (ih₂ f)

theorem isStrictBArith_substVar {α β : Type} {pol : Bool} {i k : ℕ}
    {φ : (PVLang 0).BoundedFormula α k} (h : IsStrictBArith pol i φ) :
    ∀ {n : ℕ} (f : α ⊕ Fin k → (PVLang 0).Term (β ⊕ Fin n)),
      IsStrictBArith pol i (substVar f φ) := by
  induction h with
  | zero h0 => intro _ f; exact .zero (isSharpBounded_substVar h0 f)
  | bdEx _ _ ih => intro _ f; rw [substVar_bdEx]; exact .bdEx _ (ih _)
  | bdAll _ _ ih => intro _ f; rw [substVar_bdAll]; exact .bdAll _ (ih _)

theorem isBBArith_substVar {b : PVFunc 0 1} {α β : Type} {pol : Bool} {i k : ℕ}
    {φ : (PVLang 0).BoundedFormula α k} (h : IsBBArith b pol i φ) :
    ∀ {n : ℕ} (f : α ⊕ Fin k → (PVLang 0).Term (β ⊕ Fin n)),
      IsBBArith b pol i (substVar f φ) := by
  induction h with
  | of_strict hs => intro _ f; exact .of_strict (isStrictBArith_substVar hs f)
  | bSbdEx _ _ ih => intro _ f; rw [substVar_bSbdEx]; exact .bSbdEx _ (ih _)
  | bSbdAll _ _ ih => intro _ f; rw [substVar_bSbdAll]; exact .bSbdAll _ (ih _)
  | inf _ _ ih₁ ih₂ => intro _ f; exact .inf (ih₁ f) (ih₂ f)
  | sup _ _ ih₁ ih₂ => intro _ f; exact .sup (ih₁ f) (ih₂ f)

/-- Lift a formula by adding one unused bound variable at the end (`Fin.last n`). -/
@[expose]
def liftFormula1 {α : Type} {n : ℕ} (φ : L.BoundedFormula α n) : L.BoundedFormula α (n + 1) :=
  substVar (fun x => Term.var (Sum.map id Fin.castSucc x)) φ

theorem realize_liftFormula1 {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) (y : M) :
    (liftFormula1 φ).Realize v (Fin.snoc xs y) ↔ φ.Realize v xs := by
  rw [liftFormula1, realize_substVar]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; rfl) (by
    ext j; simp [Term.realize]))

/-- Substitute a single term `s` for the last bound variable `Fin.last n`. -/
@[expose]
def substLast {α : Type} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (s : L.Term (α ⊕ Fin n)) :
    L.BoundedFormula α n :=
  substVar (Sum.elim (fun a => Term.var (Sum.inl a))
    (Fin.lastCases s (fun j => Term.var (Sum.inr j)))) φ

theorem realize_substLast {M : Type*} [L.Structure M] {α : Type} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (s : L.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) :
    (substLast φ s).Realize v xs ↔ φ.Realize v (Fin.snoc xs (s.realize (Sum.elim v xs))) := by
  rw [substLast, realize_substVar]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; rfl) ?_)
  ext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp
  · simp

end SubstVar

/-! ### Strict prenexification and closure properties over `TPV 0` -/

/-- Guard a strict formula with a quantifier-free conjunction `q ⊓ φ` (preserving strictness). -/
theorem strict_guard_and {pol : Bool} {i : ℕ} :
    ∀ {m n : ℕ} (q : (PVLang 0).BoundedFormula (Fin m) n) (_ : q.IsQF)
      (φ : (PVLang 0).BoundedFormula (Fin m) n) (_ : IsStrictBArith pol i φ),
      ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol i ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
          (q ⊓ φ).Realize v xs ↔ ψ.Realize v xs := by
  induction i generalizing pol with
  | zero =>
    intro m n q hq φ hφ
    cases hφ with
    | zero hs =>
      exact ⟨q ⊓ φ, .zero ((IsSharpBounded.of_isQF hq).inf hs), fun _ _ _ _ _ => Iff.rfl⟩
  | succ i ih =>
    intro m n q hq φ hφ
    cases hφ with
    | @bdEx _ _ t φ0 hφ0 =>
      obtain ⟨ψ0, hψ0, heq0⟩ := ih (liftFormula1 q) (isQF_substVar _ hq) φ0 hφ0
      refine ⟨bdEx pvId t ψ0, .bdEx t hψ0, fun M _ _ v xs => ?_⟩
      rw [BoundedFormula.realize_inf, realize_bdEx, realize_bdEx]
      constructor
      · rintro ⟨hqv, y, hy, hφy⟩
        exact ⟨y, hy, (heq0 M v (Fin.snoc xs y)).mp
          ((BoundedFormula.realize_inf ..).mpr
            ⟨(realize_liftFormula1 q v xs y).mpr hqv, hφy⟩)⟩
      · rintro ⟨y, hy, hψy⟩
        obtain ⟨hqy, hφy⟩ :=
          (BoundedFormula.realize_inf ..).mp ((heq0 M v (Fin.snoc xs y)).mpr hψy)
        exact ⟨(realize_liftFormula1 q v xs y).mp hqy, y, hy, hφy⟩
    | @bdAll _ _ t φ0 hφ0 =>
      obtain ⟨ψ0, hψ0, heq0⟩ := ih (liftFormula1 q) (isQF_substVar _ hq) φ0 hφ0
      refine ⟨bdAll pvId t ψ0, .bdAll t hψ0, fun M _ _ v xs => ?_⟩
      rw [BoundedFormula.realize_inf, realize_bdAll, realize_bdAll]
      constructor
      · rintro ⟨hqv, hall⟩ y hy
        exact (heq0 M v (Fin.snoc xs y)).mp
          ((BoundedFormula.realize_inf ..).mpr
            ⟨(realize_liftFormula1 q v xs y).mpr hqv, hall y hy⟩)
      · intro hall
        have h0 := hall (Structure.funMap (pvId.onFunction (pvZero 0)) ![]) (pv0_zero_le _)
        obtain ⟨hq0, _⟩ := (BoundedFormula.realize_inf ..).mp ((heq0 M v _).mpr h0)
        refine ⟨(realize_liftFormula1 q v xs _).mp hq0, fun y hy => ?_⟩
        exact ((BoundedFormula.realize_inf ..).mp ((heq0 M v (Fin.snoc xs y)).mpr (hall y hy))).2

/-- Guard a strict formula with a quantifier-free implication `q ⟹ φ` (preserving strictness). -/
theorem strict_guard_imp {pol : Bool} {i : ℕ} :
    ∀ {m n : ℕ} (q : (PVLang 0).BoundedFormula (Fin m) n) (_ : q.IsQF)
      (φ : (PVLang 0).BoundedFormula (Fin m) n) (_ : IsStrictBArith pol i φ),
      ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol i ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
          (q ⟹ φ).Realize v xs ↔ ψ.Realize v xs := by
  induction i generalizing pol with
  | zero =>
    intro m n q hq φ hφ
    cases hφ with
    | zero hs =>
      exact ⟨q ⟹ φ, .zero ((IsSharpBounded.of_isQF hq).imp hs), fun _ _ _ _ _ => Iff.rfl⟩
  | succ i ih =>
    intro m n q hq φ hφ
    cases hφ with
    | @bdEx _ _ t φ0 hφ0 =>
      obtain ⟨ψ0, hψ0, heq0⟩ := ih (liftFormula1 q) (isQF_substVar _ hq) φ0 hφ0
      refine ⟨bdEx pvId t ψ0, .bdEx t hψ0, fun M _ _ v xs => ?_⟩
      rw [BoundedFormula.realize_imp, realize_bdEx, realize_bdEx]
      constructor
      · intro himp
        by_cases hqv : q.Realize v xs
        · obtain ⟨y, hy, hφy⟩ := himp hqv
          exact ⟨y, hy, (heq0 M v (Fin.snoc xs y)).mp
            ((BoundedFormula.realize_imp ..).mpr fun _ => hφy)⟩
        · refine ⟨Structure.funMap (pvId.onFunction (pvZero 0)) ![], pv0_zero_le _, ?_⟩
          exact (heq0 M v _).mp ((BoundedFormula.realize_imp ..).mpr fun hq' =>
            absurd ((realize_liftFormula1 q v xs _).mp hq') hqv)
      · rintro ⟨y, hy, hψy⟩ hqv
        have himp := (BoundedFormula.realize_imp ..).mp ((heq0 M v (Fin.snoc xs y)).mpr hψy)
        exact ⟨y, hy, himp ((realize_liftFormula1 q v xs y).mpr hqv)⟩
    | @bdAll _ _ t φ0 hφ0 =>
      obtain ⟨ψ0, hψ0, heq0⟩ := ih (liftFormula1 q) (isQF_substVar _ hq) φ0 hφ0
      refine ⟨bdAll pvId t ψ0, .bdAll t hψ0, fun M _ _ v xs => ?_⟩
      rw [BoundedFormula.realize_imp, realize_bdAll, realize_bdAll]
      constructor
      · intro himp y hy
        exact (heq0 M v (Fin.snoc xs y)).mp ((BoundedFormula.realize_imp ..).mpr fun hqy =>
          himp ((realize_liftFormula1 q v xs y).mp hqy) y hy)
      · intro hall hqv y hy
        have himp := (BoundedFormula.realize_imp ..).mp ((heq0 M v (Fin.snoc xs y)).mpr (hall y hy))
        exact himp ((realize_liftFormula1 q v xs y).mpr hqv)

/-- Negating a strict `sΣ^b_i` / `sΠ^b_i` formula produces an equivalent strict formula of
opposite polarity. -/
theorem strict_neg {pol : Bool} {i : ℕ} :
    ∀ {m n : ℕ} (φ : (PVLang 0).BoundedFormula (Fin m) n) (_ : IsStrictBArith pol i φ),
      ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith (!pol) i ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
          (∼φ).Realize v xs ↔ ψ.Realize v xs := by
  induction i generalizing pol with
  | zero =>
    intro m n φ hφ
    cases hφ with
    | zero hs => exact ⟨∼φ, .zero hs.not, fun _ _ _ _ _ => Iff.rfl⟩
  | succ i ih =>
    intro m n φ hφ
    cases hφ with
    | @bdEx _ _ t φ0 hφ0 =>
      obtain ⟨ψ0, hψ0, heq0⟩ := ih φ0 hφ0
      refine ⟨bdAll pvId t ψ0, .bdAll t hψ0, fun M _ _ v xs => ?_⟩
      simp only [BoundedFormula.realize_not, realize_bdEx, realize_bdAll, not_exists, not_and]
      exact forall_congr' fun y => imp_congr_right fun _ => heq0 M v (Fin.snoc xs y)
    | @bdAll _ _ t φ0 hφ0 =>
      obtain ⟨ψ0, hψ0, heq0⟩ := ih φ0 hφ0
      refine ⟨bdEx pvId t ψ0, .bdEx t hψ0, fun M _ _ v xs => ?_⟩
      simp only [BoundedFormula.realize_not, realize_bdAll, realize_bdEx, not_forall]
      refine exists_congr fun y => ?_
      rw [exists_prop, ← BoundedFormula.realize_not, heq0 M v (Fin.snoc xs y)]

/-- Insert one dummy `0`-bounded quantifier to flip polarity and raise the strict level by 1. -/
private theorem strict_dummy_step {p : Bool} {j m n : ℕ}
    {ψ0 : (PVLang 0).BoundedFormula (Fin m) n}
    (hψ0 : IsStrictBArith p j ψ0) :
    ∃ ψ1 : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith (!p) (j + 1) ψ1 ∧
      ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
        ψ0.Realize v xs ↔ ψ1.Realize v xs := by
  cases p
  · refine ⟨bdEx pvId (pvZeroT pvId) (liftFormula1 ψ0),
      .bdEx _ (isStrictBArith_substVar hψ0 _), fun M _ _ v xs => ?_⟩
    rw [realize_bdEx]
    constructor
    · intro h
      exact ⟨Structure.funMap (pvId.onFunction (pvZero 0)) ![],
        by rw [realize_pvZeroT]; exact pv0_le_refl _,
        (realize_liftFormula1 ψ0 v xs _).mpr h⟩
    · rintro ⟨y, _, hy⟩; exact (realize_liftFormula1 ψ0 v xs y).mp hy
  · refine ⟨bdAll pvId (pvZeroT pvId) (liftFormula1 ψ0),
      .bdAll _ (isStrictBArith_substVar hψ0 _), fun M _ _ v xs => ?_⟩
    rw [realize_bdAll]
    constructor
    · intro h y _; exact (realize_liftFormula1 ψ0 v xs y).mpr h
    · intro hall
      exact (realize_liftFormula1 ψ0 v xs _).mp
        (hall (Structure.funMap (pvId.onFunction (pvZero 0)) ![])
          (by rw [realize_pvZeroT]; exact pv0_le_refl _))

/-- Lift any strict formula at level `i` to an equivalent strict formula at level `i + 1` of
either polarity. -/
theorem strict_lift_prev {pol pol' : Bool} {i : ℕ} :
    ∀ {m n : ℕ} (φ : (PVLang 0).BoundedFormula (Fin m) n) (_ : IsStrictBArith pol' i φ),
      ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol (i + 1) ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
          φ.Realize v xs ↔ ψ.Realize v xs := by
  induction i generalizing pol pol' with
  | zero =>
    intro m n φ hφ
    cases hφ with
    | zero hs =>
      obtain ⟨ψ, hψ, hEq⟩ := strict_dummy_step (IsStrictBArith.zero (pol := !pol) hs)
      rw [Bool.not_not] at hψ
      exact ⟨ψ, hψ, hEq⟩
  | succ i ih =>
    intro m n φ hφ
    by_cases hpp : pol = !pol'
    · subst hpp; exact strict_dummy_step hφ
    · have heq : pol = pol' := by cases pol <;> cases pol' <;> simp_all
      subst heq
      cases hφ with
      | @bdEx _ _ t φ0 hφ0 =>
        obtain ⟨ψ0, hψ0, h0⟩ := ih (pol := false) (pol' := false) φ0 hφ0
        refine ⟨bdEx pvId t ψ0, .bdEx t hψ0, fun M _ _ v xs => ?_⟩
        rw [realize_bdEx, realize_bdEx]
        exact exists_congr fun y => and_congr_right fun _ => h0 M v (Fin.snoc xs y)
      | @bdAll _ _ t φ0 hφ0 =>
        obtain ⟨ψ0, hψ0, h0⟩ := ih (pol := true) (pol' := true) φ0 hφ0
        refine ⟨bdAll pvId t ψ0, .bdAll t hψ0, fun M _ _ v xs => ?_⟩
        rw [realize_bdAll, realize_bdAll]
        exact forall_congr' fun y => imp_congr_right fun _ => h0 M v (Fin.snoc xs y)

/-- Lift any strict formula at level `j ≤ i` to an equivalent strict formula at level `i`. -/
theorem strict_lift_le {pol pol' : Bool} {j i m n : ℕ} (hji : j ≤ i)
    (φ : (PVLang 0).BoundedFormula (Fin m) n) (hφ : IsStrictBArith pol' j φ) :
    (j = i → pol = pol') →
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol i ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
        φ.Realize v xs ↔ ψ.Realize v xs := by
  induction hji generalizing pol with
  | refl =>
    intro heq
    have hpol := heq rfl
    subst hpol
    exact ⟨φ, hφ, fun _ _ _ _ _ => Iff.rfl⟩
  | @step k hjk ih =>
    intro _
    obtain ⟨ψ1, hψ1, h1⟩ := ih (pol := pol') (fun _ => rfl)
    obtain ⟨ψ2, hψ2, h2⟩ := strict_lift_prev (pol := pol) ψ1 hψ1
    exact ⟨ψ2, hψ2, fun M _ _ v xs => (h1 M v xs).trans (h2 M v xs)⟩

/-- Merge an outer bounded existential `∃ y ≤ t` with a strict `sΣ^b_{i+1}` body using pairing
and monotone term bounding. -/
theorem strict_merge_bdEx {i m n : ℕ} (t : (PVLang 0).Term (Fin m ⊕ Fin n))
    (φ : (PVLang 0).BoundedFormula (Fin m) (n + 1)) (hφ : IsStrictSigmaB (i + 1) φ) :
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictSigmaB (i + 1) ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
        (bdEx pvId t φ).Realize v xs ↔ ψ.Realize v xs := by
  cases hφ with
  | @bdEx _ _ s φ0 hφ0 =>
    obtain ⟨sB, hsB⟩ := exists_pvTerm_monotone_bound s t
    let pBound : (PVLang 0).Term (Fin m ⊕ Fin n) := pvFuncT pvId (pvPairBound 0) ![t, sB]
    let pVar : (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
    let yT : (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) := pvFuncT pvId (pvFst 0) ![pVar]
    let zT : (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) := pvFuncT pvId (pvSnd 0) ![pVar]
    let sub : Fin m ⊕ Fin (n + 2) → (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) :=
      Sum.elim (fun a => Term.var (Sum.inl a))
        (Fin.lastCases zT (Fin.lastCases yT (fun j => Term.var (Sum.inr j.castSucc))))
    let sub1 : Fin m ⊕ Fin (n + 1) → (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) :=
      Sum.elim (fun a => Term.var (Sum.inl a))
        (Fin.lastCases yT (fun j => Term.var (Sum.inr j.castSucc)))
    let guard : (PVLang 0).BoundedFormula (Fin m) (n + 1) :=
      pvLe pvId yT (liftTerm1 t) ⊓ pvLe pvId zT (s.subst sub1)
    have hguard : guard.IsQF :=
      (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
    obtain ⟨body, hbody, hbodyEq⟩ :=
      strict_guard_and guard hguard (substVar sub φ0) (isStrictBArith_substVar hφ0 sub)
    refine ⟨bdEx pvId pBound body, .bdEx pBound hbody, fun M _ _ v xs => ?_⟩
    rw [realize_bdEx, realize_bdEx]
    have hsub1 : ∀ p : M, (s.subst sub1).realize (Sum.elim v (Fin.snoc xs p)) =
        s.realize (Sum.elim v (Fin.snoc xs (Structure.funMap (pvId.onFunction (pvFst 0)) ![p]))) :=
      fun p => by
        rw [Term.realize_subst]
        congr 1; ext (a | j)
        · rfl
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [sub1, yT, realize_pvFuncT1, pVar, Term.realize]
          · simp [sub1]
    have hsubR : ∀ p : M, (substVar sub φ0).Realize v (Fin.snoc xs p) ↔
        φ0.Realize v (Fin.snoc (Fin.snoc xs (Structure.funMap (pvId.onFunction (pvFst 0)) ![p]))
          (Structure.funMap (pvId.onFunction (pvSnd 0)) ![p])) := fun p => by
      rw [realize_substVar]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ0) (by ext a; rfl) ?_)
      ext j
      refine Fin.lastCases ?_ (fun j1 => ?_) j
      · simp [sub, zT, realize_pvFuncT1, pVar, Term.realize]
      · refine Fin.lastCases ?_ (fun j2 => ?_) j1
        · simp [sub, yT, realize_pvFuncT1, pVar, Term.realize]
        · simp [sub]
    constructor
    · rintro ⟨y, hy, hφy⟩
      rw [realize_bdEx] at hφy
      obtain ⟨z, hz, hφyz⟩ := hφy
      let p : M := Structure.funMap (pvId.onFunction (pvPair 0)) ![y, z]
      refine ⟨p, ?_, ?_⟩
      · rw [realize_pvFuncT2]
        exact pv0_pair_le_bound hy (pv0_le_trans hz (hsB M v xs y hy))
      · rw [← hbodyEq M v (Fin.snoc xs p), BoundedFormula.realize_inf,
          BoundedFormula.realize_inf, realize_pvLe, realize_pvLe, realize_liftTerm1, hsub1, hsubR]
        simp only [yT, zT, realize_pvFuncT1, pVar, Term.realize, Sum.elim_inr, Fin.snoc_last,
          p, pv0_fst_pair, pv0_snd_pair]
        exact ⟨⟨hy, hz⟩, hφyz⟩
    · rintro ⟨p, _, hbp⟩
      rw [← hbodyEq M v (Fin.snoc xs p), BoundedFormula.realize_inf, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvLe, realize_liftTerm1, hsub1, hsubR] at hbp
      simp only [yT, zT, realize_pvFuncT1, pVar, Term.realize, Sum.elim_inr, Fin.snoc_last] at hbp
      obtain ⟨⟨hy, hz⟩, hφyz⟩ := hbp
      refine ⟨Structure.funMap (pvId.onFunction (pvFst 0)) ![p], hy, ?_⟩
      rw [realize_bdEx]
      exact ⟨Structure.funMap (pvId.onFunction (pvSnd 0)) ![p], hz, hφyz⟩

/-- Merge an outer bounded universal `∀ y ≤ t` with a strict `sΠ^b_{i+1}` body (dual of
`strict_merge_bdEx`). -/
theorem strict_merge_bdAll {i m n : ℕ} (t : (PVLang 0).Term (Fin m ⊕ Fin n))
    (φ : (PVLang 0).BoundedFormula (Fin m) (n + 1)) (hφ : IsStrictPiB (i + 1) φ) :
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictPiB (i + 1) ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
        (bdAll pvId t φ).Realize v xs ↔ ψ.Realize v xs := by
  obtain ⟨φn, hφn, hne⟩ := strict_neg φ hφ
  obtain ⟨ψn, hψn, hme⟩ := strict_merge_bdEx t φn hφn
  obtain ⟨ψ, hψ, hne2⟩ := strict_neg ψn hψn
  refine ⟨ψ, hψ, fun M _ _ v xs => ?_⟩
  rw [← hne2 M v xs, BoundedFormula.realize_not, ← hme M v xs, realize_bdEx, realize_bdAll]
  simp only [not_exists, not_and]
  exact forall_congr' fun y => imp_congr_right fun _ => by
    rw [← hne M v (Fin.snoc xs y), BoundedFormula.realize_not, Classical.not_not]

/-- Conjunction and disjunction closure of `sΣ^b_i` and `sΠ^b_i` over `TPV 0`. -/
theorem strict_inf_sup :
    ∀ (i : ℕ) (pol : Bool) {m n : ℕ}
      (φ₁ φ₂ : (PVLang 0).BoundedFormula (Fin m) n),
      IsStrictBArith pol i φ₁ → IsStrictBArith pol i φ₂ →
      (∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol i ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
          (φ₁ ⊓ φ₂).Realize v xs ↔ ψ.Realize v xs) ∧
      (∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol i ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
          (φ₁ ⊔ φ₂).Realize v xs ↔ ψ.Realize v xs) := by
  intro i
  induction i with
  | zero =>
    intro pol m n φ₁ φ₂ h₁ h₂
    cases h₁ with | zero hs₁ =>
    cases h₂ with | zero hs₂ =>
    exact ⟨⟨φ₁ ⊓ φ₂, .zero (hs₁.inf hs₂), fun _ _ _ _ _ => Iff.rfl⟩,
      ⟨φ₁ ⊔ φ₂, .zero (hs₁.sup hs₂), fun _ _ _ _ _ => Iff.rfl⟩⟩
  | succ i ih =>
    have htrue : ∀ {m n : ℕ} (φ₁ φ₂ : (PVLang 0).BoundedFormula (Fin m) n),
        IsStrictSigmaB (i + 1) φ₁ → IsStrictSigmaB (i + 1) φ₂ →
        (∃ ψ, IsStrictSigmaB (i + 1) ψ ∧
          ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M)
            (xs : Fin n → M), (φ₁ ⊓ φ₂).Realize v xs ↔ ψ.Realize v xs) ∧
        (∃ ψ, IsStrictSigmaB (i + 1) ψ ∧
          ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M)
            (xs : Fin n → M), (φ₁ ⊔ φ₂).Realize v xs ↔ ψ.Realize v xs) := by
      intro m n φ₁ φ₂ h₁ h₂
      cases h₁ with | @bdEx _ _ t₁ ψ₁ hψ₁ =>
      cases h₂ with | @bdEx _ _ t₂ ψ₂ hψ₂ =>
      constructor
      · let pBound := pvFuncT pvId (pvPairBound 0) ![t₁, t₂]
        let pVar : (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
        let y₁T := pvFuncT pvId (pvFst 0) ![pVar]
        let y₂T := pvFuncT pvId (pvSnd 0) ![pVar]
        let sub₁ : Fin m ⊕ Fin (n + 1) → (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) :=
          Sum.elim (fun a => Term.var (Sum.inl a))
            (Fin.lastCases y₁T (fun j => Term.var (Sum.inr j.castSucc)))
        let sub₂ : Fin m ⊕ Fin (n + 1) → (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) :=
          Sum.elim (fun a => Term.var (Sum.inl a))
            (Fin.lastCases y₂T (fun j => Term.var (Sum.inr j.castSucc)))
        obtain ⟨conj0, hconj0, hconjEq⟩ :=
          (ih false (substVar sub₁ ψ₁) (substVar sub₂ ψ₂)
            (isStrictBArith_substVar hψ₁ sub₁) (isStrictBArith_substVar hψ₂ sub₂)).1
        let guard := pvLe pvId y₁T (liftTerm1 t₁) ⊓ pvLe pvId y₂T (liftTerm1 t₂)
        have hguard : guard.IsQF :=
          (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
        obtain ⟨body, hbody, hbodyEq⟩ := strict_guard_and guard hguard conj0 hconj0
        refine ⟨bdEx pvId pBound body, .bdEx pBound hbody, fun M _ _ v xs => ?_⟩
        have hsubR : ∀ (ψ : (PVLang 0).BoundedFormula (Fin m) (n + 1))
            (g : PVFunc 0 1) (p : M),
            (substVar (Sum.elim (fun a => Term.var (Sum.inl a))
              (Fin.lastCases (pvFuncT pvId g ![pVar]) (fun j => Term.var (Sum.inr j.castSucc))))
              ψ).Realize v (Fin.snoc xs p) ↔
            ψ.Realize v (Fin.snoc xs (Structure.funMap (pvId.onFunction g) ![p])) :=
          fun ψ g p => by
          rw [realize_substVar]
          refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) (by ext a; rfl) ?_)
          ext j; refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [realize_pvFuncT1, pVar, Term.realize]
          · simp
        rw [BoundedFormula.realize_inf, realize_bdEx, realize_bdEx, realize_bdEx]
        constructor
        · rintro ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
          let p := Structure.funMap (pvId.onFunction (pvPair 0)) ![y₁, y₂]
          refine ⟨p, by rw [realize_pvFuncT2]; exact pv0_pair_le_bound hy₁ hy₂, ?_⟩
          rw [← hbodyEq M v (Fin.snoc xs p), BoundedFormula.realize_inf,
            ← hconjEq M v (Fin.snoc xs p), BoundedFormula.realize_inf, BoundedFormula.realize_inf,
            realize_pvLe, realize_pvLe, realize_liftTerm1, realize_liftTerm1, hsubR, hsubR]
          simp only [y₁T, y₂T, realize_pvFuncT1, pVar, Term.realize, Sum.elim_inr,
            Fin.snoc_last, p, pv0_fst_pair, pv0_snd_pair]
          exact ⟨⟨hy₁, hy₂⟩, h1, h2⟩
        · rintro ⟨p, _, hp⟩
          rw [← hbodyEq M v (Fin.snoc xs p), BoundedFormula.realize_inf,
            ← hconjEq M v (Fin.snoc xs p), BoundedFormula.realize_inf, BoundedFormula.realize_inf,
            realize_pvLe, realize_pvLe, realize_liftTerm1, realize_liftTerm1, hsubR, hsubR] at hp
          simp only [y₁T, y₂T, realize_pvFuncT1, pVar, Term.realize, Sum.elim_inr,
            Fin.snoc_last] at hp
          obtain ⟨⟨hy₁, hy₂⟩, h1, h2⟩ := hp
          exact ⟨⟨_, hy₁, h1⟩, ⟨_, hy₂, h2⟩⟩
      · let sBound := pvFuncT pvId (pvAdd 0) ![t₁, t₂]
        let yVar : (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
        obtain ⟨g₁, hg₁, hg₁Eq⟩ := strict_guard_and (pvLe pvId yVar (liftTerm1 t₁))
          (BoundedFormula.IsAtomic.rel _ _).isQF ψ₁ hψ₁
        obtain ⟨g₂, hg₂, hg₂Eq⟩ := strict_guard_and (pvLe pvId yVar (liftTerm1 t₂))
          (BoundedFormula.IsAtomic.rel _ _).isQF ψ₂ hψ₂
        obtain ⟨body, hbody, hbodyEq⟩ := (ih false g₁ g₂ hg₁ hg₂).2
        refine ⟨bdEx pvId sBound body, .bdEx sBound hbody, fun M _ _ v xs => ?_⟩
        rw [BoundedFormula.realize_sup, realize_bdEx, realize_bdEx, realize_bdEx]
        constructor
        · rintro (⟨y, hy, h1⟩ | ⟨y, hy, h2⟩)
          · refine ⟨y, pv0_le_trans hy (by rw [realize_pvFuncT2]; exact pv0_le_add_right _ _),
              ?_⟩
            rw [← hbodyEq M v (Fin.snoc xs y), BoundedFormula.realize_sup]
            left; rw [← hg₁Eq M v (Fin.snoc xs y), BoundedFormula.realize_inf, realize_pvLe,
              realize_liftTerm1]
            exact ⟨by simpa [yVar, Term.realize] using hy, h1⟩
          · refine ⟨y, pv0_le_trans hy (by rw [realize_pvFuncT2]; exact pv0_le_add_left _ _),
              ?_⟩
            rw [← hbodyEq M v (Fin.snoc xs y), BoundedFormula.realize_sup]
            right; rw [← hg₂Eq M v (Fin.snoc xs y), BoundedFormula.realize_inf, realize_pvLe,
              realize_liftTerm1]
            exact ⟨by simpa [yVar, Term.realize] using hy, h2⟩
        · rintro ⟨y, _, hy⟩
          rw [← hbodyEq M v (Fin.snoc xs y), BoundedFormula.realize_sup] at hy
          rcases hy with h1 | h2
          · rw [← hg₁Eq M v (Fin.snoc xs y), BoundedFormula.realize_inf, realize_pvLe,
              realize_liftTerm1] at h1
            left; exact ⟨y, by simpa [yVar, Term.realize] using h1.1, h1.2⟩
          · rw [← hg₂Eq M v (Fin.snoc xs y), BoundedFormula.realize_inf, realize_pvLe,
              realize_liftTerm1] at h2
            right; exact ⟨y, by simpa [yVar, Term.realize] using h2.1, h2.2⟩
    intro pol m n φ₁ φ₂ h₁ h₂
    cases pol
    · obtain ⟨n₁, hn₁, hne₁⟩ := strict_neg φ₁ h₁
      obtain ⟨n₂, hn₂, hne₂⟩ := strict_neg φ₂ h₂
      obtain ⟨⟨dInf, hdInf, hdInfEq⟩, ⟨dSup, hdSup, hdSupEq⟩⟩ :=
        htrue n₁ n₂ hn₁ hn₂
      obtain ⟨ψInf, hψInf, hψInfEq⟩ := strict_neg dSup hdSup
      obtain ⟨ψSup, hψSup, hψSupEq⟩ := strict_neg dInf hdInf
      refine ⟨⟨ψInf, hψInf, fun M _ _ v xs => ?_⟩,
        ⟨ψSup, hψSup, fun M _ _ v xs => ?_⟩⟩
      · rw [← hψInfEq M v xs, BoundedFormula.realize_not, ← hdSupEq M v xs,
          BoundedFormula.realize_sup, ← hne₁ M v xs, ← hne₂ M v xs,
          BoundedFormula.realize_not, BoundedFormula.realize_not, BoundedFormula.realize_inf]
        tauto
      · rw [← hψSupEq M v xs, BoundedFormula.realize_not, ← hdInfEq M v xs,
          BoundedFormula.realize_inf, ← hne₁ M v xs, ← hne₂ M v xs,
          BoundedFormula.realize_not, BoundedFormula.realize_not, BoundedFormula.realize_sup]
        tauto
    · exact htrue φ₁ φ₂ h₁ h₂

/-- A `b`-sharply bounded universal `∀ y ≤ b(|t|), φ` over a strict `sΠ^b_i` formula `φ` is
`TPV 0`-equivalent to a strict `sΠ^b_i` formula (for any `IsValidBound b`). -/
theorem strict_bSbdAll_of_pi {b : PVFunc 0 1} (hb : IsValidBound b) {i m n : ℕ}
    (t : (PVLang 0).Term (Fin m ⊕ Fin n))
    (φ : (PVLang 0).BoundedFormula (Fin m) (n + 1)) (hφ : IsStrictPiB i φ) :
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictPiB i ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0] (v : Fin m → M) (xs : Fin n → M),
        (bSbdAll pvId b t φ).Realize v xs ↔ ψ.Realize v xs := by
  cases i with
  | zero =>
    cases hφ with
    | zero hs =>
      let yVar : (PVLang 0).Term (Fin m ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
      let bt := liftTerm1 (pvFuncT pvId b ![pvBitLenT pvId t])
      refine ⟨sbdAll pvId t (pvLe pvId yVar bt ⟹ φ),
        .zero (.sbdAll t ((IsSharpBounded.of_isQF (BoundedFormula.IsAtomic.rel _ _).isQF).imp hs)),
        fun M _ _ v xs => ?_⟩
      rw [realize_bSbdAll, realize_sbdAll]
      refine forall_congr' fun y => ?_
      rw [BoundedFormula.realize_imp, realize_pvLe, realize_liftTerm1]
      simp only [yVar, Term.realize, Sum.elim_inr, Fin.snoc_last]
      constructor
      · intro h _ hle; exact h hle
      · intro h hle
        have hle' : Structure.RelMap (pvId.onRelation PVRel.le)
            ![y, (pvBitLenT pvId t).realize (Sum.elim v xs)] := by
          rw [realize_pvFuncT1] at hle
          exact pv0_le_trans hle (pv0_b_le_id hb _)
        exact h hle' hle
  | succ i =>
    exact strict_merge_bdAll (pvFuncT pvId b ![pvBitLenT pvId t]) φ hφ

/-! ### Sharply bounded quantifier exchange (`preliminaries.tex:97-113`) -/

/-- One exchange step: over `TPV 0 + BB(sΣ^b_{i+1}, b)`, a `b`-sharply bounded universal quantifier
`∀ j ≤ b(|t|), φ` in front of an `sΣ^b_{i+1}` formula `φ` is equivalent to an `sΣ^b_{i+1}`
formula. -/
private theorem strict_exchange_step {b : PVFunc 0 1} (hb : IsValidBound b) {i m n : ℕ}
    (t : (PVLang 0).Term (Fin m ⊕ Fin n))
    (φ : (PVLang 0).BoundedFormula (Fin m) (n + 1)) (hφ : IsStrictSigmaB (i + 1) φ) :
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictSigmaB (i + 1) ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M]
        [M ⊨ (TPV 0 ∪ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ))]
        (v : Fin m → M) (xs : Fin n → M),
        (bSbdAll pvId b t φ).Realize v xs ↔ ψ.Realize v xs := by
  cases hφ with
  | @bdEx _ _ s φ0 hφ0 =>
    obtain ⟨sB, hsB⟩ := exists_pvTerm_monotone_bound s (pvFuncT pvId b ![pvBitLenT pvId t])
    let t2p1 : (PVLang 0).Term (Fin m ⊕ Fin n) :=
      pvFuncT pvId (pvAdd 0)
        ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], t], pvOneT pvId]
    let wBound : (PVLang 0).Term (Fin m ⊕ Fin n) :=
      pvFuncT pvId (pvSeqBound 0) ![t2p1, sB]
    let wVar : (PVLang 0).Term (Fin m ⊕ Fin (n + 2)) :=
      Term.var (Sum.inr (Fin.castSucc (Fin.last n)))
    let jVar : (PVLang 0).Term (Fin m ⊕ Fin (n + 2)) :=
      Term.var (Sum.inr (Fin.last (n + 1)))
    let wjT : (PVLang 0).Term (Fin m ⊕ Fin (n + 2)) := pvSeqGetT pvId wVar jVar
    let sub1 : Fin m ⊕ Fin (n + 1) → (PVLang 0).Term (Fin m ⊕ Fin (n + 2)) :=
      Sum.elim (fun a => Term.var (Sum.inl a))
        (Fin.lastCases jVar (fun r => Term.var (Sum.inr r.castSucc.castSucc)))
    let sub2 : Fin m ⊕ Fin (n + 2) → (PVLang 0).Term (Fin m ⊕ Fin (n + 2)) :=
      Sum.elim (fun a => Term.var (Sum.inl a))
        (Fin.lastCases wjT (Fin.lastCases jVar (fun r => Term.var (Sum.inr r.castSucc.castSucc))))
    obtain ⟨innerG, hinnerG, hinnerGEq⟩ := strict_guard_and
      (pvLe pvId wjT (s.subst sub1)) (BoundedFormula.IsAtomic.rel _ _).isQF
      (substVar sub2 φ0) (isStrictBArith_substVar hφ0 sub2)
    obtain ⟨innerAll, hinnerAll, hinnerAllEq⟩ :=
      strict_bSbdAll_of_pi hb (liftTerm1 t) innerG hinnerG
    refine ⟨bdEx pvId wBound innerAll, .bdEx wBound hinnerAll, fun M _ hM v xs => ?_⟩
    have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
    let eSum : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
    let subBB1 : Fin m ⊕ Fin (n + 1) → (PVLang 0).Term (Fin (m + n) ⊕ Fin 2) :=
      Sum.elim (fun a => Term.var (Sum.inl (eSum (Sum.inl a))))
        (Fin.lastCases (Term.var (Sum.inr 0)) (fun r => Term.var (Sum.inl (eSum (Sum.inr r)))))
    let subBB2 : Fin m ⊕ Fin (n + 2) → (PVLang 0).Term (Fin (m + n) ⊕ Fin 2) :=
      Sum.elim (fun a => Term.var (Sum.inl (eSum (Sum.inl a))))
        (Fin.lastCases (Term.var (Sum.inr 1))
          (Fin.lastCases (Term.var (Sum.inr 0))
            (fun r => Term.var (Sum.inl (eSum (Sum.inr r))))))
    obtain ⟨χ0, hχ0, hχ0Eq⟩ := strict_guard_and
      (pvLe pvId (Term.var (Sum.inr 1)) (s.subst subBB1))
      (BoundedFormula.IsAtomic.rel _ _).isQF
      (substVar subBB2 φ0) (isStrictBArith_substVar hφ0 subBB2)
    obtain ⟨χ, hχ, hχEq⟩ := strict_lift_prev (pol := true) χ0 hχ0
    have hbb := (realize_bbBAxiom pvId b χ).mp
      (hM.realize_of_mem _ (Or.inr ⟨m + n, χ, hχ, rfl⟩))
    have hχ_real : ∀ (j y : M), χ.Realize (Sum.elim v xs ∘ eSum.symm) ![j, y] ↔
        Structure.RelMap (pvId.onRelation PVRel.le) ![y, s.realize (Sum.elim v (Fin.snoc xs j))] ∧
          φ0.Realize v (Fin.snoc (Fin.snoc xs j) y) := fun j y => by
      have hsBB1 : (s.subst subBB1).realize (Sum.elim (Sum.elim v xs ∘ eSum.symm) ![j, y]) =
          s.realize (Sum.elim v (Fin.snoc xs j)) := by
        rw [Term.realize_subst]
        congr 1; funext x
        cases x with
        | inl a => simp [subBB1]
        | inr r =>
          refine Fin.lastCases (by simp [subBB1]) (fun r' => by simp [subBB1]) r
      rw [← hχEq M (Sum.elim v xs ∘ eSum.symm) ![j, y],
        ← hχ0Eq M (Sum.elim v xs ∘ eSum.symm) ![j, y],
        BoundedFormula.realize_inf, realize_pvLe, realize_substVar, hsBB1]
      refine and_congr (by simp [Term.realize])
        (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ0) ?_ ?_))
      · ext a; simp [subBB2]
      · ext k
        refine Fin.lastCases (by simp [subBB2]) (fun k1 =>
          Fin.lastCases (by simp [subBB2]) (fun k2 => by simp [subBB2]) k1) k
    have hinner_real : ∀ (w j : M), innerG.Realize v (Fin.snoc (Fin.snoc xs w) j) ↔
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j],
            s.realize (Sum.elim v (Fin.snoc xs j))] ∧
        φ0.Realize v (Fin.snoc (Fin.snoc xs j)
          (Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j])) := fun w j => by
      have hs1 : (s.subst sub1).realize (Sum.elim v (Fin.snoc (Fin.snoc xs w) j)) =
          s.realize (Sum.elim v (Fin.snoc xs j)) := by
        rw [Term.realize_subst]
        congr 1; funext x
        cases x with
        | inl a => rfl
        | inr r =>
          refine Fin.lastCases (by simp [sub1, jVar]) (fun r' => by simp [sub1]) r
      have hwj : wjT.realize (Sum.elim v (Fin.snoc (Fin.snoc xs w) j)) =
          Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j] := by
        simp [wjT, realize_pvSeqGetT, wVar, jVar, Term.realize]
      rw [← hinnerGEq M v (Fin.snoc (Fin.snoc xs w) j), BoundedFormula.realize_inf, realize_pvLe,
        realize_substVar, hwj, hs1]
      refine and_congr Iff.rfl (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ0) ?_ ?_))
      · ext a; rfl
      · ext k
        refine Fin.lastCases ?_ (fun k1 => Fin.lastCases ?_ (fun k2 => ?_) k1) k
        · simp [sub2, hwj]
        · simp [sub2, jVar]
        · simp [sub2]
    rw [realize_bSbdAll, realize_bdEx]
    constructor
    · intro hall
      have hprem : ∀ j : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![j, Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![t.realize (Sum.elim v xs)] ] ] →
          ∃ y : M, Structure.RelMap (pvId.onRelation PVRel.le)
              ![y, sB.realize (Sum.elim v xs)] ∧
            χ.Realize (Sum.elim v xs ∘ eSum.symm) ![j, y] := by
        intro j hj
        have hj' : Structure.RelMap (pvId.onRelation PVRel.le)
            ![j, (pvFuncT pvId b ![pvBitLenT pvId t]).realize (Sum.elim v xs)] := by
          simpa [realize_pvFuncT1, realize_pvBitLenT] using hj
        obtain ⟨y, hy, hφy⟩ := (realize_bdEx pvId s φ0 v (Fin.snoc xs j)).mp (hall j hj')
        exact ⟨y, pv0_le_trans hy (hsB M v xs j hj'), (hχ_real j y).mpr ⟨hy, hφy⟩⟩
      obtain ⟨w0, hw0⟩ := hbb (Sum.elim v xs ∘ eSum.symm) (t.realize (Sum.elim v xs))
        (sB.realize (Sum.elim v xs)) hprem
      let tVal := t.realize (Sum.elim v xs)
      let capVal := sB.realize (Sum.elim v xs)
      let bx := Structure.funMap (pvId.onFunction b)
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![tVal] ]
      let t2p1Val := t2p1.realize (Sum.elim v xs)
      let w : M := Structure.funMap (pvId.onFunction (pvSeqTrunc 0))
        ![w0, Structure.funMap (pvId.onFunction (pvSucc 0)) ![bx], t2p1Val, capVal]
      have hw_le : Structure.RelMap (pvId.onRelation PVRel.le)
          ![w, wBound.realize (Sum.elim v xs)] := by
        simpa [w, wBound, t2p1Val, realize_pvFuncT2, capVal] using
          pv0_seqTrunc_le_bound w0 (Structure.funMap (pvId.onFunction (pvSucc 0)) ![bx])
            t2p1Val capVal
      refine ⟨w, hw_le, ?_⟩
      rw [← hinnerAllEq M v (Fin.snoc xs w), realize_bSbdAll]
      intro j hj
      have hj' : Structure.RelMap (pvId.onRelation PVRel.le) ![j, bx] := by
        simpa [realize_pvFuncT1, realize_pvBitLenT, realize_liftTerm1, bx, tVal] using hj
      have hχj := (hχ_real j _).mp (hw0 j hj')
      have hj_t : Structure.RelMap (pvId.onRelation PVRel.le)
          ![j, (pvFuncT pvId b ![pvBitLenT pvId t]).realize (Sum.elim v xs)] := by
        simpa [realize_pvFuncT1, realize_pvBitLenT] using hj'
      have hcap : Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w0, j], capVal] :=
        pv0_le_trans hχj.1 (hsB M v xs j hj_t)
      have hget := pv0_seqGet_trunc_b hb w0 tVal j capVal hj' hcap
      have hw_eq : w = Structure.funMap (pvId.onFunction (pvSeqTrunc 0))
          ![w0, Structure.funMap (pvId.onFunction (pvSucc 0)) ![bx],
            Structure.funMap (pvId.onFunction (pvAdd 0))
              ![Structure.funMap (pvId.onFunction (pvMul 0))
                  ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], tVal],
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ], capVal] := by
        simp [w, t2p1Val, t2p1, realize_pvFuncT2, realize_pvFuncT0, realize_pvOneT, tVal]
      rw [hinner_real w j, hw_eq, hget]
      exact hχj
    · rintro ⟨w, _, hbw⟩ j hj
      rw [← hinnerAllEq M v (Fin.snoc xs w), realize_bSbdAll] at hbw
      have hj' : Structure.RelMap (pvId.onRelation PVRel.le)
          ![j, (pvFuncT pvId b ![pvBitLenT pvId (liftTerm1 t)]).realize
            (Sum.elim v (Fin.snoc xs w))] := by
        simpa [realize_pvFuncT1, realize_pvBitLenT, realize_liftTerm1] using hj
      have hgj := (hinner_real w j).mp (hbw j hj')
      rw [realize_bdEx]
      exact ⟨Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j], hgj.1, hgj.2⟩

/-- **Proposition (`prop:bd-exchange`, `preliminaries.tex:103-113`)**: Over
`TPV 0 + BB(sΣ^b_{i+1}, b)` (for any `IsValidBound b`), every `bΣ^b_{i+1}` formula is equivalent
to a strict `sΣ^b_{i+1}` formula (and every `bΠ^b_{i+1}` formula to a strict `sΠ^b_{i+1}`
formula). -/
theorem prop_bd_exchange {b : PVFunc 0 1} (hb : IsValidBound b) {i : ℕ} {pol : Bool} {m n : ℕ}
    (φ : (PVLang 0).BoundedFormula (Fin m) n) (hφ : IsBBArith b pol (i + 1) φ) :
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol (i + 1) ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M]
        [M ⊨ (TPV 0 ∪ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ))]
        (v : Fin m → M) (xs : Fin n → M),
        φ.Realize v xs ↔ ψ.Realize v xs := by
  induction hφ with
  | of_strict hs => exact ⟨_, hs, fun _ _ _ _ _ => Iff.rfl⟩
  | @inf _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, h1⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, h2⟩ := ih₂
    obtain ⟨ψ, hψ, hEq⟩ := (strict_inf_sup (i + 1) pol ψ₁ ψ₂ hψ₁ hψ₂).1
    refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
    have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
    rw [BoundedFormula.realize_inf, h1 M v xs, h2 M v xs, ← BoundedFormula.realize_inf,
      hEq M v xs]
  | @sup _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, h1⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, h2⟩ := ih₂
    obtain ⟨ψ, hψ, hEq⟩ := (strict_inf_sup (i + 1) pol ψ₁ ψ₂ hψ₁ hψ₂).2
    refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
    have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
    rw [BoundedFormula.realize_sup, h1 M v xs, h2 M v xs, ← BoundedFormula.realize_sup,
      hEq M v xs]
  | @bSbdEx _ t φ0 _ ih =>
    obtain ⟨ψ0, hψ0, h0⟩ := ih
    cases pol
    · obtain ⟨ψn, hψn, hne⟩ := strict_neg ψ0 hψ0
      obtain ⟨ψe, hψe, hex⟩ := strict_exchange_step hb t ψn hψn
      obtain ⟨ψ, hψ, hne2⟩ := strict_neg ψe hψe
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [← hne2 M v xs, BoundedFormula.realize_not, ← hex M v xs, realize_bSbdEx, realize_bSbdAll]
      simp only [not_forall]
      refine exists_congr fun y => ?_
      rw [exists_prop, h0 M v (Fin.snoc xs y), ← hne M v (Fin.snoc xs y),
        BoundedFormula.realize_not, Classical.not_not]
    · obtain ⟨ψ, hψ, hme⟩ := strict_merge_bdEx (pvFuncT pvId b ![pvBitLenT pvId t]) ψ0 hψ0
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [← hme M v xs, realize_bSbdEx, realize_bdEx]
      exact exists_congr fun y => and_congr_right fun _ => h0 M v (Fin.snoc xs y)
  | @bSbdAll _ t φ0 _ ih =>
    obtain ⟨ψ0, hψ0, h0⟩ := ih
    cases pol
    · obtain ⟨ψ, hψ, hme⟩ := strict_merge_bdAll (pvFuncT pvId b ![pvBitLenT pvId t]) ψ0 hψ0
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [← hme M v xs, realize_bSbdAll, realize_bdAll]
      exact forall_congr' fun y => imp_congr_right fun _ => h0 M v (Fin.snoc xs y)
    · obtain ⟨ψ, hψ, hex⟩ := strict_exchange_step hb t ψ0 hψ0
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      rw [← hex M v xs]
      simp only [realize_bSbdAll]
      exact forall_congr' fun y => imp_congr_right fun _ => h0 M v (Fin.snoc xs y)

/-- **Proposition (`preliminaries.tex:97-99`)**: Over `TPV 0 + BB(sΣ^b_{i+1})`, every `Σ^b_{i+1}`
formula is equivalent to a strict `sΣ^b_{i+1}` formula (and every `Π^b_{i+1}` formula to a strict
`sΠ^b_{i+1}` formula). -/
theorem prop_exchange {i : ℕ} {pol : Bool} {m n : ℕ}
    (φ : (PVLang 0).BoundedFormula (Fin m) n) (hφ : IsBArith pol (i + 1) φ) :
    ∃ ψ : (PVLang 0).BoundedFormula (Fin m) n, IsStrictBArith pol (i + 1) ψ ∧
      ∀ (M : Type) [(PVLang 0).Structure M]
        [M ⊨ (TPV 0 ∪ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ))]
        (v : Fin m → M) (xs : Fin n → M),
        φ.Realize v xs ↔ ψ.Realize v xs := by
  have hgen : ∀ {j : ℕ} (_ : j ≤ i + 1) {pol' : Bool} {k : ℕ}
      (χ : (PVLang 0).BoundedFormula (Fin m) k),
      IsBArith pol' j χ →
      ∃ ψ : (PVLang 0).BoundedFormula (Fin m) k, IsStrictBArith pol' j ψ ∧
        ∀ (M : Type) [(PVLang 0).Structure M]
          [M ⊨ (TPV 0 ∪ bbScheme pvId (fun {_} ξ => IsStrictSigmaB (i + 1) ξ))]
          (v : Fin m → M) (xs : Fin k → M),
          χ.Realize v xs ↔ ψ.Realize v xs := by
    intro j hj pol' k χ hχ
    have hbb_le : ∀ {j0 : ℕ} (_ : j0 ≤ i) (M : Type) [(PVLang 0).Structure M]
        [M ⊨ (TPV 0 ∪ bbScheme pvId (fun {_} ξ => IsStrictSigmaB (i + 1) ξ))],
        M ⊨ (TPV 0 ∪ bbBScheme pvId (pvIdFn 0) (fun {_} ξ => IsStrictSigmaB (j0 + 1) ξ)) := by
      intro j0 hj0 M _ hM
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with h0 | ⟨m0, ξ, hξ, rfl⟩
      · exact hM0.realize_of_mem _ h0
      · obtain ⟨ξ', hξ', hξEq⟩ := strict_lift_le (pol := true) (Nat.succ_le_succ hj0) ξ hξ
          (fun _ => rfl)
        have hbb := (realize_bbBAxiom pvId (pvIdFn 0) ξ').mp
          (hM.realize_of_mem _ (Or.inr ⟨m0, ξ', hξ', rfl⟩))
        rw [realize_bbBAxiom]
        intro p x t
        dsimp only
        intro hprem
        obtain ⟨w, hw⟩ := hbb p x t (fun u hu => by
          obtain ⟨y, hy, hξy⟩ := hprem u hu
          exact ⟨y, hy, (hξEq M p ![u, y]).mp hξy⟩)
        exact ⟨w, fun u hu => (hξEq M p ![u, _]).mpr (hw u hu)⟩
    induction hχ with
    | zero hs => exact ⟨_, .zero hs, fun _ _ _ _ _ => Iff.rfl⟩
    | @of_prev pol1 pol2 j0 _ χ0 _ ih =>
      obtain ⟨ψ0, hψ0, h0⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨ψ, hψ, h1⟩ := strict_lift_prev (pol := pol1) ψ0 hψ0
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      exact (h0 M v xs).trans (h1 M v xs)
    | @bdEx j0 _ t χ0 _ ih =>
      obtain ⟨ψ0, hψ0, h0⟩ := ih hj
      obtain ⟨ψ, hψ, hme⟩ := strict_merge_bdEx t ψ0 hψ0
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [← hme M v xs, realize_bdEx, realize_bdEx]
      exact exists_congr fun y => and_congr_right fun _ => h0 M v (Fin.snoc xs y)
    | @bdAll j0 _ t χ0 _ ih =>
      obtain ⟨ψ0, hψ0, h0⟩ := ih hj
      obtain ⟨ψ, hψ, hme⟩ := strict_merge_bdAll t ψ0 hψ0
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [← hme M v xs, realize_bdAll, realize_bdAll]
      exact forall_congr' fun y => imp_congr_right fun _ => h0 M v (Fin.snoc xs y)
    | @not pol1 j0 _ χ0 _ ih =>
      obtain ⟨ψ0, hψ0, h0⟩ := ih hj
      obtain ⟨ψ, hψ, hne⟩ := strict_neg ψ0 hψ0
      have hp : (!(!pol1)) = pol1 := Bool.not_not pol1
      rw [hp] at hψ
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [BoundedFormula.realize_not, h0 M v xs, ← BoundedFormula.realize_not, hne M v xs]
    | @inf pol1 j0 _ χ₁ χ₂ _ _ ih₁ ih₂ =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih₁ hj
      obtain ⟨ψ₂, hψ₂, h2⟩ := ih₂ hj
      obtain ⟨ψ, hψ, hEq⟩ := (strict_inf_sup (j0 + 1) pol1 ψ₁ ψ₂ hψ₁ hψ₂).1
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [BoundedFormula.realize_inf, h1 M v xs, h2 M v xs, ← BoundedFormula.realize_inf,
        hEq M v xs]
    | @sup pol1 j0 _ χ₁ χ₂ _ _ ih₁ ih₂ =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih₁ hj
      obtain ⟨ψ₂, hψ₂, h2⟩ := ih₂ hj
      obtain ⟨ψ, hψ, hEq⟩ := (strict_inf_sup (j0 + 1) pol1 ψ₁ ψ₂ hψ₁ hψ₂).2
      refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
      have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
      rw [BoundedFormula.realize_sup, h1 M v xs, h2 M v xs, ← BoundedFormula.realize_sup,
        hEq M v xs]
    | @sbdEx pol1 j0 _ t χ0 _ ih =>
      obtain ⟨ψ0, hψ0, h0⟩ := ih hj
      cases pol1
      · obtain ⟨ψn, hψn, hne⟩ := strict_neg ψ0 hψ0
        obtain ⟨ψe, hψe, hex⟩ := strict_exchange_step isValidBound_pvIdFn t ψn hψn
        obtain ⟨ψ, hψ, hne2⟩ := strict_neg ψe hψe
        refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
        have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
        have hMj := hbb_le (Nat.le_of_succ_le_succ hj) M
        rw [← hne2 M v xs, BoundedFormula.realize_not, ← hex M v xs, realize_sbdEx, realize_bSbdAll]
        simp only [not_forall]
        refine exists_congr fun y => ?_
        rw [exists_prop, h0 M v (Fin.snoc xs y), ← hne M v (Fin.snoc xs y),
          BoundedFormula.realize_not, Classical.not_not]
        refine and_congr_left' ?_
        rw [realize_pvFuncT1, pv0_id_eq]
      · obtain ⟨ψ, hψ, hme⟩ := strict_merge_bdEx (pvBitLenT pvId t) ψ0 hψ0
        refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
        have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
        rw [← hme M v xs, realize_sbdEx, realize_bdEx]
        exact exists_congr fun y => and_congr_right fun _ => h0 M v (Fin.snoc xs y)
    | @sbdAll pol1 j0 _ t χ0 _ ih =>
      obtain ⟨ψ0, hψ0, h0⟩ := ih hj
      cases pol1
      · obtain ⟨ψ, hψ, hme⟩ := strict_merge_bdAll (pvBitLenT pvId t) ψ0 hψ0
        refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
        have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
        rw [← hme M v xs, realize_sbdAll, realize_bdAll]
        exact forall_congr' fun y => imp_congr_right fun _ => h0 M v (Fin.snoc xs y)
      · obtain ⟨ψ, hψ, hex⟩ := strict_exchange_step isValidBound_pvIdFn t ψ0 hψ0
        refine ⟨ψ, hψ, fun M _ hM v xs => ?_⟩
        have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
        have hMj := hbb_le (Nat.le_of_succ_le_succ hj) M
        rw [← hex M v xs, realize_sbdAll, realize_bSbdAll]
        refine forall_congr' fun y => imp_congr ?_ (h0 M v (Fin.snoc xs y))
        rw [realize_pvFuncT1, pv0_id_eq]
  exact hgen le_rfl φ hφ

end Papers.arxiv_2602_19934

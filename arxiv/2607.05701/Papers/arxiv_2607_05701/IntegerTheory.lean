module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2607_05701.Defs
public import Papers.arxiv_2607_05701.RealTheory

import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Integer Additive Theory and the Ginsburg–Spanier Theorem (Section 4)

This module formalizes Section 4 (`sec:integer`) of Finkel and Leroux,
*Extending the Ginsburg--Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`).

We build directly on Mathlib's semilinear set theory
(`Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic`), which establishes closure of
`IsSemilinearSet` under finite union, finite intersection, complement, projection, and linear
equations in any finitely generated commutative additive monoid.

## Main results

- `addMonoid_fg_fun_int`: for any finite index type `α`, `α → ℤ` is a finitely generated
  additive monoid.
- `thm_GS` (Theorem `thm:GS`, `main.tex:419-422`, Ginsburg–Spanier on `ℤ^n`): a subset of `ℤ^n`
  is definable in `FO(ℤ, +, ≤)` if and only if it is semilinear.
- `intAddDefinable_iff_pureAddOrder`: `FO(ℤ, 0, 1, +, ≤)` and pure `FO(ℤ, +, ≤)` without
  constants define the exact same subsets of `ℤ^n`.
- `thm_integer` (Theorem `thm:integer`, `main.tex:429-454`): definable functions in
  `FO(ℤ, +, ≤)` are exactly the `FO(ℤ, +, ≤)`-piecewise `ℚ`-linear functions.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Matrix Set

/-! ### Finite Generation of `α → ℤ` as an Additive Monoid -/

/-- For any finite type `α`, the additive monoid `α → ℤ` is finitely generated (by `{±e_i}`). -/
theorem addMonoid_fg_fun_int {α : Type*} [Finite α] : AddMonoid.FG (α → ℤ) :=
  inferInstance

/-! ### Term Helpers for `addOrderLang` over `ℤ` -/

private def intNatTerm {α : Type*} : ℕ → addOrderLang.Term α
  | 0 => addOrderZero
  | k + 1 => addOrderAdd (intNatTerm k) addOrderOne

private theorem realize_intNatTerm {α : Type*} (v : α → ℤ) (k : ℕ) :
    Term.realize v (intNatTerm k) = (k : ℤ) := by
  induction k with
  | zero => simp [intNatTerm]
  | succ k ih => simp [intNatTerm, ih]

private def intNsmulTerm {α : Type*} : ℕ → addOrderLang.Term α → addOrderLang.Term α
  | 0, _ => addOrderZero
  | k + 1, t => addOrderAdd (intNsmulTerm k t) t

private theorem realize_intNsmulTerm {α : Type*} (v : α → ℤ) (k : ℕ) (t : addOrderLang.Term α) :
    Term.realize v (intNsmulTerm k t) = (k : ℤ) * Term.realize v t := by
  induction k with
  | zero => simp [intNsmulTerm]
  | succ k ih =>
    simp only [intNsmulTerm, realize_addOrderAdd_int, ih, Nat.cast_add, Nat.cast_one]
    ring

private def intListSumTerm {α : Type*} : List (addOrderLang.Term α) → addOrderLang.Term α
  | [] => addOrderZero
  | t :: ts => addOrderAdd t (intListSumTerm ts)

private theorem realize_intListSumTerm {α : Type*} (v : α → ℤ) (ts : List (addOrderLang.Term α)) :
    Term.realize v (intListSumTerm ts) = (ts.map (Term.realize v)).sum := by
  induction ts with
  | nil => simp [intListSumTerm]
  | cons t ts ih => simp [intListSumTerm, ih]

private theorem addOrder_term_realize_int {α : Type*} [Fintype α] (t : addOrderLang.Term α) :
    ∃ (k : ℕ) (u : α → ℕ), ∀ v : α → ℤ,
      t.realize v = (k : ℤ) + ∑ i : α, (u i : ℤ) * v i := by
  classical
  induction t with
  | var a =>
    refine ⟨0, Pi.single a 1, fun v ↦ ?_⟩
    simp only [Term.realize_var, Nat.cast_zero, zero_add]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  | @func l f ts ih =>
    cases f with
    | zero => exact ⟨0, 0, fun v ↦ by simp⟩
    | one => exact ⟨1, 0, fun v ↦ by simp⟩
    | add =>
      rcases ih 0 with ⟨k₀, u₀, h₀⟩
      rcases ih 1 with ⟨k₁, u₁, h₁⟩
      refine ⟨k₀ + k₁, u₀ + u₁, fun v ↦ ?_⟩
      simp only [realize_addOrderFunc_add_int, h₀, h₁, Pi.add_apply, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      ring

/-! ### Theorem `thm:GS`: Ginsburg–Spanier Theorem on `ℤ^n` -/

private theorem isLinearSet_intAddDefinable {n : ℕ} {L : Set (Fin n → ℤ)}
    (hL : IsLinearSet L) : IsIntAddDefinable L := by
  classical
  rw [isLinearSet_iff] at hL
  rcases hL with ⟨b, P, rfl⟩
  rw [isIntAddDefinable_iff, Set.empty_definable_iff]
  let e : Fin P.card ≃ P := P.equivFin.symm
  let nonnegConj : addOrderLang.BoundedFormula (Fin n) P.card :=
    BoundedFormula.iInf fun j : Fin P.card ↦
      addOrderLe addOrderZero (Term.var (Sum.inr j))
  let eqConj : addOrderLang.BoundedFormula (Fin n) P.card :=
    BoundedFormula.iInf fun i : Fin n ↦
      (addOrderAdd (Term.var (Sum.inl i))
        (addOrderAdd (intNatTerm (-b i).toNat)
          (intListSumTerm ((List.finRange P.card).map fun j ↦
            intNsmulTerm (-(e j).1 i).toNat (Term.var (Sum.inr j)))))).bdEqual
      (addOrderAdd (intNatTerm (b i).toNat)
        (intListSumTerm ((List.finRange P.card).map fun j ↦
          intNsmulTerm ((e j).1 i).toNat (Term.var (Sum.inr j)))))
  let φ : addOrderLang.Formula (Fin n) := (nonnegConj ⊓ eqConj).exs
  refine ⟨φ, ?_⟩
  ext x
  simp only [Set.mem_vadd_set, SetLike.mem_coe, AddSubmonoid.mem_closure_finset', vadd_eq_add,
    Set.mem_ofPred_eq, φ, BoundedFormula.realize_exs, BoundedFormula.realize_inf,
    nonnegConj, eqConj, BoundedFormula.realize_iInf, realize_addOrderLe_int,
    realize_addOrderZero_int, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    BoundedFormula.realize_bdEqual, realize_addOrderAdd_int, realize_intNatTerm,
    realize_intListSumTerm, List.map_map]
  have hsum_neg : ∀ (xs : Fin P.card → ℤ) (i : Fin n),
      (List.map ((fun t ↦ Term.realize (Sum.elim x xs) t) ∘
        fun j : Fin P.card ↦ intNsmulTerm (-(e j).1 i).toNat (Term.var (Sum.inr j)))
        (List.finRange P.card)).sum =
      ∑ j : Fin P.card, ((-(e j).1 i).toNat : ℤ) * xs j := by
    intro xs i
    rw [← Fin.sum_univ_def]
    congr 1; ext j
    simp [realize_intNsmulTerm]
  have hsum_pos : ∀ (xs : Fin P.card → ℤ) (i : Fin n),
      (List.map ((fun t ↦ Term.realize (Sum.elim x xs) t) ∘
        fun j : Fin P.card ↦ intNsmulTerm ((e j).1 i).toNat (Term.var (Sum.inr j)))
        (List.finRange P.card)).sum =
      ∑ j : Fin P.card, (((e j).1 i).toNat : ℤ) * xs j := by
    intro xs i
    rw [← Fin.sum_univ_def]
    congr 1; ext j
    simp [realize_intNsmulTerm]
  simp only [hsum_neg, hsum_pos]
  constructor
  · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun j ↦ (c (e j) : ℤ), fun j ↦ Nat.cast_nonneg _, fun i ↦ ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    have hsum_eq :
        ∑ p : P, (c p : ℤ) * p.1 i = ∑ j : Fin P.card, (c (e j) : ℤ) * (e j).1 i :=
      (Fintype.sum_equiv e (fun j ↦ (c (e j) : ℤ) * (e j).1 i)
        (fun p ↦ (c p : ℤ) * p.1 i) fun _ ↦ rfl).symm
    rw [hsum_eq]
    have hdiff_b : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := Int.toNat_sub_toNat_neg (b i)
    have hdiff_p :
        ∑ j : Fin P.card, ((((e j).1 i).toNat : ℤ) * (c (e j) : ℤ) -
          ((-(e j).1 i).toNat : ℤ) * (c (e j) : ℤ)) =
        ∑ j : Fin P.card, (c (e j) : ℤ) * (e j).1 i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := Int.toNat_sub_toNat_neg ((e j).1 i)
      linarith [(show ((((e j).1 i).toNat : ℤ) - ((-(e j).1 i).toNat : ℤ)) * (c (e j) : ℤ) =
        (e j).1 i * (c (e j) : ℤ) by rw [h])]
    rw [Finset.sum_sub_distrib] at hdiff_p
    linarith
  · rintro ⟨xs, hnonneg, heqs⟩
    refine ⟨∑ p ∈ P.attach, (xs (e.symm p)).toNat • p.1,
      ⟨fun p ↦ (xs (e.symm p)).toNat, rfl⟩, ?_⟩
    ext i
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    have hPsum : (∑ p ∈ P.attach, ((xs (e.symm p)).toNat : ℤ) * p.1 i) =
        ∑ j : Fin P.card, (xs j) * (e j).1 i := by
      change (∑ p : P, ((xs (e.symm p)).toNat : ℤ) * p.1 i) = _
      rw [← Fintype.sum_equiv e (fun j ↦ xs j * (e j).1 i)
        (fun p ↦ ((xs (e.symm p)).toNat : ℤ) * p.1 i)]
      intro j
      simp [Int.toNat_of_nonneg (hnonneg j)]
    rw [hPsum]
    have hdiff_b : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := Int.toNat_sub_toNat_neg (b i)
    have hdiff_p :
        ∑ j : Fin P.card, ((((e j).1 i).toNat : ℤ) * xs j -
          ((-(e j).1 i).toNat : ℤ) * xs j) =
        ∑ j : Fin P.card, xs j * (e j).1 i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := Int.toNat_sub_toNat_neg ((e j).1 i)
      linarith [(show ((((e j).1 i).toNat : ℤ) - ((-(e j).1 i).toNat : ℤ)) * xs j =
        (e j).1 i * xs j by rw [h])]
    rw [Finset.sum_sub_distrib] at hdiff_p
    linarith [heqs i]

private theorem boundedFormula_int_isSemilinearSet {n m : ℕ}
    (φ : addOrderLang.BoundedFormula (Fin n) m) :
    IsSemilinearSet
      { w : Fin (n + m) → ℤ |
        φ.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
  induction φ with
  | @falsum m =>
    convert IsSemilinearSet.empty using 1
    ext w
    simp [BoundedFormula.Realize]
  | @equal m t₁ t₂ =>
    rcases addOrder_term_realize_int t₁ with ⟨k₁, u₁, h₁⟩
    rcases addOrder_term_realize_int t₂ with ⟨k₂, u₂, h₂⟩
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fun_int
    let f₁ : (Fin (n + m) → ℤ) →+ ℤ :=
      { toFun := fun w ↦ ∑ i : Fin n, (u₁ (Sum.inl i) : ℤ) * w (Fin.castAdd m i) +
          ∑ j : Fin m, (u₁ (Sum.inr j) : ℤ) * w (Fin.natAdd n j)
        map_zero' := by simp
        map_add' := fun a b ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    let f₂ : (Fin (n + m) → ℤ) →+ ℤ :=
      { toFun := fun w ↦ ∑ i : Fin n, (u₂ (Sum.inl i) : ℤ) * w (Fin.castAdd m i) +
          ∑ j : Fin m, (u₂ (Sum.inr j) : ℤ) * w (Fin.natAdd n j)
        map_zero' := by simp
        map_add' := fun a b ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    convert isSemilinearSet_setOfPred_eq (k₁ : ℤ) (k₂ : ℤ) f₁ f₂ using 1
    ext w
    change (t₁.realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j))) =
        t₂.realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)))) ↔
      (k₁ : ℤ) + f₁ w = (k₂ : ℤ) + f₂ w
    simp only [h₁, h₂, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, f₁, f₂,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  | @rel m l R ts =>
    cases R with
    | le =>
      rcases addOrder_term_realize_int (ts 0) with ⟨k₁, u₁, h₁⟩
      rcases addOrder_term_realize_int (ts 1) with ⟨k₂, u₂, h₂⟩
      have : AddMonoid.FG (Fin (n + m) ⊕ Fin 1 → ℤ) := addMonoid_fg_fun_int
      let f₁ : (Fin (n + m) ⊕ Fin 1 → ℤ) →+ ℤ :=
        { toFun := fun v ↦
            (∑ i : Fin n, (u₁ (Sum.inl i) : ℤ) * v (Sum.inl (Fin.castAdd m i))) +
            (∑ j : Fin m, (u₁ (Sum.inr j) : ℤ) * v (Sum.inl (Fin.natAdd n j))) +
            v (Sum.inr 0)
          map_zero' := by simp
          map_add' := fun a b ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            ring }
      let f₂ : (Fin (n + m) ⊕ Fin 1 → ℤ) →+ ℤ :=
        { toFun := fun v ↦
            (∑ i : Fin n, (u₂ (Sum.inl i) : ℤ) * v (Sum.inl (Fin.castAdd m i))) +
            (∑ j : Fin m, (u₂ (Sum.inr j) : ℤ) * v (Sum.inl (Fin.natAdd n j)))
          map_zero' := by simp
          map_add' := fun a b ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            ring }
      have heq_sl : IsSemilinearSet { v : Fin (n + m) ⊕ Fin 1 → ℤ |
          (k₁ : ℤ) + f₁ v = (k₂ : ℤ) + f₂ v } :=
        isSemilinearSet_setOfPred_eq (k₁ : ℤ) (k₂ : ℤ) f₁ f₂
      have hnonneg_Z : IsSemilinearSet { d : ℤ | 0 ≤ d } := by
        convert IsSemilinearSet.closure_of_finite (Set.finite_singleton (1 : ℤ)) using 1
        ext d
        simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton,
          nsmul_eq_mul, mul_one]
        exact ⟨fun hd ↦ ⟨d.toNat, Int.toNat_of_nonneg hd⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ Nat.cast_nonneg k⟩
      let evalR : (Fin (n + m) ⊕ Fin 1 → ℤ) →+ ℤ :=
        { toFun := fun v ↦ v (Sum.inr 0)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hnonneg_sl : IsSemilinearSet { v : Fin (n + m) ⊕ Fin 1 → ℤ | 0 ≤ v (Sum.inr 0) } :=
        hnonneg_Z.preimage evalR
      have hproj := (hnonneg_sl.inter heq_sl).proj
      convert hproj using 1
      ext w
      simp only [Set.mem_ofPred_eq, realize_addOrderRel_le_int, h₁, h₂, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Set.mem_inter_iff, f₁, f₂, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk]
      constructor
      · intro hle
        refine ⟨fun _ ↦ ((k₂ : ℤ) + (∑ i : Fin n, (u₂ (Sum.inl i) : ℤ) * w (Fin.castAdd m i) +
            ∑ j : Fin m, (u₂ (Sum.inr j) : ℤ) * w (Fin.natAdd n j))) -
          ((k₁ : ℤ) + (∑ i : Fin n, (u₁ (Sum.inl i) : ℤ) * w (Fin.castAdd m i) +
            ∑ j : Fin m, (u₁ (Sum.inr j) : ℤ) * w (Fin.natAdd n j))), ?_, ?_⟩
        · linarith
        · ring
      · rintro ⟨d, hd, heq⟩
        linarith
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fun_int
    have heq :
        { w : Fin (n + m) → ℤ |
          (φ₁.imp φ₂).Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } =
        { w : Fin (n + m) → ℤ |
          φ₁.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ ∪
        { w : Fin (n + m) → ℤ |
          φ₂.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext w
      simp [imp_iff_not_or]
    rw [heq]
    exact ih₁.compl.union ih₂
  | @all m φ ih =>
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fun_int
    have : AddMonoid.FG (Fin (n + (m + 1)) → ℤ) := addMonoid_fg_fun_int
    let e : Fin (n + m) ⊕ Fin 1 ≃ Fin (n + (m + 1)) :=
      { toFun := Sum.elim (fun k ↦ (Fin.last (n + m)).succAbove k) (fun _ ↦ Fin.last (n + m))
        invFun := fun k ↦
          if hk : k = Fin.last (n + m) then Sum.inr 0
          else Sum.inl (k.castPred hk)
        left_inv := fun s ↦ by
          rcases s with k | j
          · have hne : (Fin.last (n + m)).succAbove k ≠ Fin.last (n + m) :=
              Fin.succAbove_ne (Fin.last (n + m)) k
            simp only [Sum.elim_inl, hne, ↓reduceDIte, Sum.inl.injEq]
            ext; simp [Fin.succAbove_last]
          · fin_cases j; simp
        right_inv := fun k ↦ by
          by_cases hk : k = Fin.last (n + m)
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Sum.elim_inl]
            ext; simp [Fin.succAbove_last] }
    have hcomp : IsSemilinearSet
        ((fun w : Fin (n + (m + 1)) → ℤ ↦ w ∘ e) ''
          { w : Fin (n + (m + 1)) → ℤ |
            φ.Realize (fun i ↦ w (Fin.castAdd (m + 1) i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ) :=
      ih.compl.image (LinearEquiv.funCongrLeft ℤ ℤ e)
    have hproj := hcomp.proj.compl
    convert hproj using 1
    ext w
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_all, Set.mem_compl_iff, Set.mem_image,
      not_exists, not_and]
    constructor
    · intro hall y w' hw' heq_w
      apply hw'
      have hleft : (fun i : Fin n ↦ w' (Fin.castAdd (m + 1) i)) =
          (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
        ext i
        have h1 := congr_fun heq_w (Sum.inl (Fin.castAdd m i))
        have hcast : e (Sum.inl (Fin.castAdd m i)) = Fin.castAdd (m + 1) i := by
          ext; simp [e, Fin.succAbove_last]
        simpa [Function.comp_apply, hcast] using h1
      have hright : (fun j : Fin (m + 1) ↦ w' (Fin.natAdd n j)) =
          Fin.snoc (fun j : Fin m ↦ w (Fin.natAdd n j)) (y 0) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have h1 := congr_fun heq_w (Sum.inr 0)
          have hlast : e (Sum.inr 0) = Fin.natAdd n (Fin.last m) := by ext; simp [e]
          simpa [Function.comp_apply, hlast, Fin.snoc_last] using h1
        · have h1 := congr_fun heq_w (Sum.inl (Fin.natAdd n j'))
          have hcs : e (Sum.inl (Fin.natAdd n j')) = Fin.natAdd n j'.castSucc := by
            ext; simp [e, Fin.succAbove_last]
          simpa [Function.comp_apply, hcs, Fin.snoc_castSucc] using h1
      rw [hleft, hright]
      exact hall (y 0)
    · intro h r
      by_contra hnr
      let w' : Fin (n + (m + 1)) → ℤ := (Sum.elim w (fun _ : Fin 1 ↦ r)) ∘ e.symm
      apply h (fun _ ↦ r) w'
      · have hleft : (fun i : Fin n ↦ w' (Fin.castAdd (m + 1) i)) =
            (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
          ext i
          have hcast : e (Sum.inl (Fin.castAdd m i)) = Fin.castAdd (m + 1) i := by
            ext; simp [e, Fin.succAbove_last]
          simp [w', ← hcast]
        have hright : (fun j : Fin (m + 1) ↦ w' (Fin.natAdd n j)) =
            Fin.snoc (fun j : Fin m ↦ w (Fin.natAdd n j)) r := by
          ext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · have hlast : e (Sum.inr 0) = Fin.natAdd n (Fin.last m) := by ext; simp [e]
            simp [w', ← hlast]
          · have hcs : e (Sum.inl (Fin.natAdd n j')) = Fin.natAdd n j'.castSucc := by
              ext; simp [e, Fin.succAbove_last]
            simp [w', ← hcs]
        rw [hleft, hright]
        exact hnr
      · ext s
        simp [w']

/-- **Theorem `thm:GS` (Ginsburg–Spanier Theorem on `ℤ^n`, Section 4.1, `main.tex:419-422`).**
The sets definable in `FO(ℤ, +, ≤)` are exactly the semilinear subsets of `ℤ^n`. -/
theorem thm_GS {n : ℕ} {S : Set (Fin n → ℤ)} :
    IsIntAddDefinable S ↔ IsSemilinearSet S := by
  constructor
  · intro hS
    rw [isIntAddDefinable_iff, Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    have h := boundedFormula_int_isSemilinearSet φ
    have heq :
        Set.ofPred φ.Realize =
        { w : Fin n → ℤ | BoundedFormula.Realize φ
            (fun i ↦ w (Fin.castAdd 0 i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext x
      simp only [Set.mem_ofPred_eq, Formula.Realize]
      have h1 : (fun i : Fin n ↦ x (Fin.castAdd 0 i)) = x := by ext i; rfl
      rw [h1]
      exact Iff.of_eq (congr_arg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _))
    exact heq.symm ▸ h
  · intro hS
    rw [isSemilinearSet_iff] at hS
    rcases hS with ⟨Lfin, hL, rfl⟩
    induction Lfin using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.sUnion_empty]
      exact IsIntAddDefinable.empty n
    | insert L Lfin' _ ih =>
      simp_rw [Finset.mem_insert, forall_eq_or_imp] at hL
      rw [Finset.coe_insert, Set.sUnion_insert]
      exact (isLinearSet_intAddDefinable hL.1).union (ih hL.2)

/-! ### Equivalence of `FO(ℤ, 0, 1, +, ≤)` and Pure `FO(ℤ, +, ≤)` Without Constants -/

private def pureAddOrderToAddOrder : pureAddOrderLang →ᴸ addOrderLang where
  onFunction
    | 2, .add => FirstOrder.presburgerFunc.add
  onRelation
    | 2, .le => Language.orderRel.le

private theorem pureAddOrderToAddOrder_isExpansionOn_int :
    pureAddOrderToAddOrder.IsExpansionOn ℤ where
  map_onFunction f x := by cases f; rfl
  map_onRelation R x := by cases R; rfl

private def liftPureTerm {α : Type*} :
    addOrderLang.Term α → pureAddOrderLang.Term (Fin 2 ⊕ α)
  | .var a => .var (Sum.inr a)
  | .func .zero _ => .var (Sum.inl 0)
  | .func .one _ => .var (Sum.inl 1)
  | .func .add ts =>
    Term.func (L := pureAddOrderLang) (l := 2) (PureAddFunc.add : pureAddOrderLang.Functions 2)
      ![liftPureTerm (ts 0), liftPureTerm (ts 1)]

private theorem realize_liftPureTerm {α : Type*} (v : α → ℤ) (t : addOrderLang.Term α) :
    (liftPureTerm t).realize (Sum.elim ![0, 1] v) = t.realize v := by
  induction t with
  | var a => rfl
  | @func l f ts ih =>
    cases f with
    | zero => rfl
    | one => rfl
    | add =>
      change (liftPureTerm (ts 0)).realize (Sum.elim ![0, 1] v) +
          (liftPureTerm (ts 1)).realize (Sum.elim ![0, 1] v) =
        (ts 0).realize v + (ts 1).realize v
      rw [ih 0, ih 1]

private def liftPureBForm {α : Type*} :
    {m : ℕ} → addOrderLang.BoundedFormula α m → pureAddOrderLang.BoundedFormula (Fin 2 ⊕ α) m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    let e := Equiv.sumAssoc (Fin 2) α (Fin _)
    ((liftPureTerm t₁).relabel e.symm).bdEqual ((liftPureTerm t₂).relabel e.symm)
  | _, .rel .le ts =>
    let e := Equiv.sumAssoc (Fin 2) α (Fin _)
    BoundedFormula.rel (L := pureAddOrderLang) (l := 2)
      (Language.orderRel.le : pureAddOrderLang.Relations 2)
      ![(liftPureTerm (ts 0)).relabel e.symm, (liftPureTerm (ts 1)).relabel e.symm]
  | _, .imp φ₁ φ₂ => (liftPureBForm φ₁).imp (liftPureBForm φ₂)
  | _, .all φ => (liftPureBForm φ).all

private theorem realize_liftPureBForm {α : Type*} {m : ℕ}
    (φ : addOrderLang.BoundedFormula α m) (v : α → ℤ) (xs : Fin m → ℤ) :
    (liftPureBForm φ).Realize (Sum.elim ![0, 1] v) xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | @equal m t₁ t₂ =>
    have hrel : ∀ t : addOrderLang.Term (α ⊕ Fin m),
        ((liftPureTerm t).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![0, 1] v) xs) = t.realize (Sum.elim v xs) := by
      intro t
      rw [Term.realize_relabel, ← realize_liftPureTerm (Sum.elim v xs) t]
      congr 1
      ext s
      rcases s with i | (a | j) <;> rfl
    change ((liftPureTerm t₁).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![0, 1] v) xs) =
        ((liftPureTerm t₂).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![0, 1] v) xs) ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
    rw [hrel, hrel]
  | @rel m l R ts =>
    cases R with
    | le =>
      have hrel : ∀ t : addOrderLang.Term (α ⊕ Fin m),
          ((liftPureTerm t).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
            (Sum.elim (Sum.elim ![0, 1] v) xs) = t.realize (Sum.elim v xs) := by
        intro t
        rw [Term.realize_relabel, ← realize_liftPureTerm (Sum.elim v xs) t]
        congr 1
        ext s
        rcases s with i | (a | j) <;> rfl
      change ((liftPureTerm (ts 0)).relabel _).realize (Sum.elim (Sum.elim ![0, 1] v) xs) ≤
          ((liftPureTerm (ts 1)).relabel _).realize (Sum.elim (Sum.elim ![0, 1] v) xs) ↔
        (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs)
      rw [hrel, hrel]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [liftPureBForm, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [liftPureBForm, BoundedFormula.realize_all, ih]

/-- **Language invariance for Presburger arithmetic.**
`FO(ℤ, 0, 1, +, ≤)` and pure `FO(ℤ, +, ≤)` without constant symbols define the exact same
subsets of `ℤ^n`, since `0` and `1` are definable from `+` and `≤` over `ℤ`. -/
theorem intAddDefinable_iff_pureAddOrder {n : ℕ} {S : Set (Fin n → ℤ)} :
    IsIntAddDefinable S ↔ (∅ : Set ℤ).Definable pureAddOrderLang S := by
  constructor
  · intro hS
    rw [isIntAddDefinable_iff, Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    let ψ_pre : pureAddOrderLang.Formula (Fin n ⊕ Fin 2) :=
      Formula.relabel (Equiv.sumComm (Fin 2) (Fin n)) (liftPureBForm φ)
    have hψ_def : (∅ : Set ℤ).Definable pureAddOrderLang
        { u : Fin n ⊕ Fin 2 → ℤ |
          u (Sum.inr 0) + u (Sum.inr 0) = u (Sum.inr 0) ∧
          (u (Sum.inr 0) < u (Sum.inr 1) ∧ ∀ y : ℤ, u (Sum.inr 0) < y → u (Sum.inr 1) ≤ y) ∧
          ψ_pre.Realize u } := by
      have h1 : (∅ : Set ℤ).Definable pureAddOrderLang
          { u : Fin n ⊕ Fin 2 → ℤ | u (Sum.inr 0) + u (Sum.inr 0) = u (Sum.inr 0) } := by
        rw [Set.empty_definable_iff]
        refine ⟨(Term.func (L := pureAddOrderLang) (l := 2)
            (PureAddFunc.add : pureAddOrderLang.Functions 2)
            ![Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 0))]).bdEqual
            (Term.var (Sum.inl (Sum.inr 0))), ?_⟩
        ext u; rfl
      have h2 : (∅ : Set ℤ).Definable pureAddOrderLang
          { u : Fin n ⊕ Fin 2 → ℤ | u (Sum.inr 0) < u (Sum.inr 1) ∧
            ∀ y : ℤ, u (Sum.inr 0) < y → u (Sum.inr 1) ≤ y } := by
        rw [Set.empty_definable_iff]
        let le0 {m : ℕ} (t₁ t₂ : pureAddOrderLang.Term ((Fin n ⊕ Fin 2) ⊕ Fin m)) :
            pureAddOrderLang.BoundedFormula (Fin n ⊕ Fin 2) m :=
          BoundedFormula.rel (L := pureAddOrderLang) (l := 2)
            (Language.orderRel.le : pureAddOrderLang.Relations 2) ![t₁, t₂]
        let lt0 {m : ℕ} (t₁ t₂ : pureAddOrderLang.Term ((Fin n ⊕ Fin 2) ⊕ Fin m)) :
            pureAddOrderLang.BoundedFormula (Fin n ⊕ Fin 2) m :=
          le0 t₁ t₂ ⊓ ∼(le0 t₂ t₁)
        refine ⟨lt0 (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inr 1))) ⊓
          (lt0 (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inr 0)) ⟹
            le0 (Term.var (Sum.inl (Sum.inr 1))) (Term.var (Sum.inr 0))).all, ?_⟩
        ext u
        simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
          lt0, le0]
        change (u (Sum.inr 0) < u (Sum.inr 1) ∧ ∀ y : ℤ, u (Sum.inr 0) < y → u (Sum.inr 1) ≤ y) ↔
          (u (Sum.inr 0) ≤ u (Sum.inr 1) ∧ ¬ u (Sum.inr 1) ≤ u (Sum.inr 0)) ∧
          ∀ y : ℤ, (u (Sum.inr 0) ≤ y ∧ ¬ y ≤ u (Sum.inr 0)) → u (Sum.inr 1) ≤ y
        simp only [lt_iff_le_not_ge]
      have h3 : (∅ : Set ℤ).Definable pureAddOrderLang (Set.ofPred ψ_pre.Realize) :=
        Set.empty_definable_iff.mpr ⟨ψ_pre, rfl⟩
      convert h1.inter (h2.inter h3) using 1
      ext u; rfl
    have hex := hψ_def.exists_of_finite
    convert hex using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨![0, 1], by simp, ⟨by simp, fun y hy ↦ by simp at hy ⊢; omega⟩, ?_⟩
      rw [Formula.realize_relabel, Formula.Realize]
      have hcomp : Sum.elim x ![0, 1] ∘ Equiv.sumComm (Fin 2) (Fin n) = Sum.elim ![0, 1] x := by
        ext s; rcases s with i | j <;> rfl
      rw [hcomp, realize_liftPureBForm]
      exact hx
    · rintro ⟨z, hz0, ⟨hzlt, hzmin⟩, hreal⟩
      simp only [Sum.elim_inr] at hz0 hzlt hzmin
      have h0 : z 0 = 0 := by linarith
      have h1 : z 1 = 1 := by
        have hge : 1 ≤ z 1 := by omega
        have hle : z 1 ≤ 1 := hzmin 1 (by omega)
        omega
      have hz_eq : z = ![0, 1] := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [Formula.realize_relabel, Formula.Realize] at hreal
      have hcomp : Sum.elim x z ∘ Equiv.sumComm (Fin 2) (Fin n) = Sum.elim ![0, 1] x := by
        rw [hz_eq]; ext s; rcases s with i | j <;> rfl
      rw [hcomp, realize_liftPureBForm] at hreal
      exact hreal
  · intro hS
    rw [isIntAddDefinable_iff]
    let : pureAddOrderToAddOrder.IsExpansionOn ℤ := pureAddOrderToAddOrder_isExpansionOn_int
    exact hS.map_expansion pureAddOrderToAddOrder

/-! ### Theorem `thm:integer`: Presburger Functions Are Piecewise Linear -/

/-- Core linearity lemma for Theorem `thm:integer`: if the graph of `f : ℤ^n →. ℤ^q` is a single
linear set `(x₀, y₀) + M`, then `f` is `ℚ`-linear and `dom(f)` is linear. -/
private theorem isIntQLinear_of_isLinearSet_graph {n q : ℕ} (f : (Fin n → ℤ) →. (Fin q → ℤ))
    (hG : IsLinearSet (graphSet f)) :
    IsLinearSet f.Dom ∧ IsIntQLinear f := by
  have hDom_eq : f.Dom = (fun w : Fin (n + q) → ℤ ↦ fun i ↦ w (Fin.castAdd q i)) '' graphSet f := by
    ext x
    simp only [PFun.mem_dom, Set.mem_image, mem_graphSet_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Fin.append x y, mem_graphSet_iff.mp (append_mem_graphSet_iff.mpr hy),
        by ext i; simp [Fin.append_left]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun j ↦ w (Fin.natAdd n j), hw⟩
  let projL : (Fin (n + q) → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun w i ↦ w (Fin.castAdd q i)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hDom_lin : IsLinearSet f.Dom := by
    rw [hDom_eq]
    exact hG.image projL
  refine ⟨hDom_lin, ?_⟩
  rw [isLinearSet_iff_exists_fg_eq_vadd] at hG
  rcases hG with ⟨w₀, P, _, hG_eq⟩
  let x₀ : Fin n → ℤ := fun i ↦ w₀ (Fin.castAdd q i)
  let y₀ : Fin q → ℤ := fun j ↦ w₀ (Fin.natAdd n j)
  -- Shifted real partial function `h(d) = f(x₀ + d) - y₀` on `{intVecToReal d | x₀ + d ∈ dom(f)}`.
  let hDomPred (d : Fin n → ℝ) : Prop :=
    ∃ dz : Fin n → ℤ, intVecToReal dz = d ∧ x₀ + dz ∈ f.Dom
  let h : (Fin n → ℝ) →. (Fin q → ℝ) := fun d ↦
    ⟨hDomPred d, fun hd ↦ intVecToReal (f.fn (x₀ + hd.choose) hd.choose_spec.2 - y₀)⟩
  have hmem_h : ∀ (d : Fin n → ℝ) (y : Fin q → ℝ),
      y ∈ h d ↔ ∃ (dz : Fin n → ℤ) (dy : Fin q → ℤ),
        intVecToReal dz = d ∧ intVecToReal dy = y ∧ Fin.append dz dy ∈ P := by
    intro d y
    constructor
    · rintro ⟨hd, rfl⟩
      set dz := hd.choose
      have hdz_eq : intVecToReal dz = d := hd.choose_spec.1
      have hdz_dom : x₀ + dz ∈ f.Dom := hd.choose_spec.2
      set dy := f.fn (x₀ + dz) hdz_dom - y₀
      refine ⟨dz, dy, hdz_eq, rfl, ?_⟩
      have hmem_f : y₀ + dy ∈ f (x₀ + dz) := by
        have : y₀ + dy = f.fn (x₀ + dz) hdz_dom := by simp [dy]
        rw [this]
        exact Part.get_mem hdz_dom
      have hmem_G : Fin.append (x₀ + dz) (y₀ + dy) ∈ graphSet f :=
        append_mem_graphSet_iff.mpr hmem_f
      rw [hG_eq, Set.mem_vadd_set] at hmem_G
      rcases hmem_G with ⟨m, hmP, hm_eq⟩
      have hm_eq' : Fin.append dz dy = m := by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have hk := congr_fun hm_eq (Fin.castAdd q i)
          simp only [vadd_eq_add, Pi.add_apply, Fin.append_left, x₀] at hk ⊢
          linarith
        · have hk := congr_fun hm_eq (Fin.natAdd n j)
          simp only [vadd_eq_add, Pi.add_apply, Fin.append_right, y₀] at hk ⊢
          linarith
      rwa [hm_eq']
    · rintro ⟨dz, dy, rfl, rfl, hmP⟩
      have hmem_G : w₀ + Fin.append dz dy ∈ graphSet f := by
        rw [hG_eq, Set.mem_vadd_set]
        exact ⟨Fin.append dz dy, hmP, rfl⟩
      have hmem_f : y₀ + dy ∈ f (x₀ + dz) := by
        have h := mem_graphSet_iff.mp hmem_G
        have h1 : (fun i ↦ (w₀ + Fin.append dz dy) (Fin.castAdd q i)) = x₀ + dz := by
          ext i; simp [x₀, Fin.append_left]
        have h2 : (fun j ↦ (w₀ + Fin.append dz dy) (Fin.natAdd n j)) = y₀ + dy := by
          ext j; simp [y₀, Fin.append_right]
        rwa [h1, h2] at h
      have hdom : hDomPred (intVecToReal dz) := ⟨dz, rfl, (PFun.mem_dom f _).mpr ⟨_, hmem_f⟩⟩
      refine ⟨hdom, ?_⟩
      have hdz' : hdom.choose = dz := intVecToReal_injective hdom.choose_spec.1
      change intVecToReal (f.fn (x₀ + hdom.choose) hdom.choose_spec.2 - y₀) = intVecToReal dy
      congr 1
      have hget : f.fn (x₀ + hdom.choose) hdom.choose_spec.2 ∈ f (x₀ + dz) := by
        have hg : f.fn (x₀ + hdom.choose) hdom.choose_spec.2 ∈ f (x₀ + hdom.choose) :=
          Part.get_mem hdom.choose_spec.2
        convert hg using 2
        rw [hdz']
      have heq_f : f.fn (x₀ + hdom.choose) hdom.choose_spec.2 = y₀ + dy :=
        Part.mem_unique hget hmem_f
      rw [heq_f, add_sub_cancel_left]
  have hstab : IsStableByAdd h := by
    rw [isStableByAdd_iff]
    intro a₁ y₁ a₂ y₂ h₁ h₂
    rcases (hmem_h a₁ y₁).mp h₁ with ⟨dz₁, dy₁, rfl, rfl, hm₁⟩
    rcases (hmem_h a₂ y₂).mp h₂ with ⟨dz₂, dy₂, rfl, rfl, hm₂⟩
    rw [← intVecToReal_add, ← intVecToReal_add, hmem_h]
    refine ⟨dz₁ + dz₂, dy₁ + dy₂, rfl, rfl, ?_⟩
    have hsum : Fin.append (dz₁ + dz₂) (dy₁ + dy₂) = Fin.append dz₁ dy₁ + Fin.append dz₂ dy₂ := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [hsum]
    exact P.add_mem hm₁ hm₂
  have hrat : ∀ a y, y ∈ h a → a ∈ rationalVecSet n ∧ y ∈ rationalVecSet q := by
    intro a y hy
    rcases (hmem_h a y).mp hy with ⟨dz, dy, rfl, rfl, _⟩
    exact ⟨intVecToReal_mem_rationalVecSet dz, intVecToReal_mem_rationalVecSet dy⟩
  rcases prop_stable h hstab hrat with ⟨M, hM⟩
  rw [isIntQLinear_iff]
  refine ⟨M, intVecToRat y₀ - M *ᵥ intVecToRat x₀, fun x y hy ↦ ?_⟩
  have hmem_G : Fin.append x y ∈ graphSet f := append_mem_graphSet_iff.mpr hy
  rw [hG_eq, Set.mem_vadd_set] at hmem_G
  rcases hmem_G with ⟨m, hmP, hm_eq⟩
  have hdz_dy : Fin.append (x - x₀) (y - y₀) = m := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hk := congr_fun hm_eq (Fin.castAdd q i)
      simp only [vadd_eq_add, Pi.add_apply, Fin.append_left, Pi.sub_apply, x₀] at hk ⊢; linarith
    · have hk := congr_fun hm_eq (Fin.natAdd n j)
      simp only [vadd_eq_add, Pi.add_apply, Fin.append_right, Pi.sub_apply, y₀] at hk ⊢; linarith
  have hmem_h_xy : intVecToReal (y - y₀) ∈ h (intVecToReal (x - x₀)) :=
    (hmem_h _ _).mpr ⟨x - x₀, y - y₀, rfl, rfl, hdz_dy.symm ▸ hmP⟩
  have hM_xy : ratMatToReal M *ᵥ intVecToReal (x - x₀) ∈ h (intVecToReal (x - x₀)) :=
    hM _ ((PFun.mem_dom h _).mpr ⟨_, hmem_h_xy⟩)
  have heq_R : intVecToReal (y - y₀) = ratMatToReal M *ᵥ intVecToReal (x - x₀) :=
    Part.mem_unique hmem_h_xy hM_xy
  ext j
  have hj := congr_fun heq_R j
  have hj_rat : ((intVecToRat (y - y₀) j : ℚ) : ℝ) =
      (((M *ᵥ intVecToRat (x - x₀)) j : ℚ) : ℝ) := by
    simpa [intVecToReal_apply, intVecToRat_apply, Matrix.mulVec, dotProduct,
      ratMatToReal_apply] using hj
  have hq_eq : intVecToRat (y - y₀) j = (M *ᵥ intVecToRat (x - x₀)) j := Rat.cast_injective hj_rat
  have hsub_x : intVecToRat (x - x₀) = intVecToRat x - intVecToRat x₀ := by
    ext i; simp [intVecToRat_apply]
  have hsub_y : intVecToRat (y - y₀) j = intVecToRat y j - intVecToRat y₀ j := by
    simp [intVecToRat_apply]
  rw [hsub_x, hsub_y] at hq_eq
  have hmul_sub : (M *ᵥ (intVecToRat x - intVecToRat x₀)) j =
      (M *ᵥ intVecToRat x) j - (M *ᵥ intVecToRat x₀) j := by
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hmul_sub] at hq_eq
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

/-- Every `ℚ`-linear partial function `ℤ^n →. ℤ^q` on an `FO(ℤ, +, ≤)`-definable domain has an
`FO(ℤ, +, ≤)`-definable graph. -/
private theorem isIntAddDefinable_graph_of_isIntQLinear {n q : ℕ}
    {f : (Fin n → ℤ) →. (Fin q → ℤ)} (hdom : IsIntAddDefinable f.Dom)
    (hlin : IsIntQLinear f) : IsIntAddDefinable (graphSet f) := by
  rw [isIntQLinear_iff] at hlin
  rcases hlin with ⟨M, v, hMv⟩
  have hdom_pre :
      IsIntAddDefinable { w : Fin (n + q) → ℤ | (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom } := by
    rw [isIntAddDefinable_iff] at hdom ⊢
    exact hdom.preimage_comp (Fin.castAdd q)
  -- Express each coordinate equation `y j = ∑ i, M j i * x i + v j` over `ℤ` by clearing
  -- denominators, obtaining a semilinear (hence `FO(ℤ, +, ≤)`-definable) set.
  have heq_coord : ∀ j : Fin q,
      IsIntAddDefinable { w : Fin (n + q) → ℤ |
        (w (Fin.natAdd n j) : ℚ) =
          (∑ i : Fin n, M j i * (w (Fin.castAdd q i) : ℚ)) + v j } := by
    intro j
    rw [thm_GS]
    have : AddMonoid.FG (Fin (n + q) → ℤ) := addMonoid_fg_fun_int
    let D : ℕ := (v j).den * ∏ i : Fin n, (M j i).den
    have hD_pos : 0 < D :=
      Nat.mul_pos (v j).pos (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.ne_of_gt (M j i).pos))
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
    have ha_int : ∀ i : Fin n, ∃ a : ℤ, (a : ℚ) = (D : ℚ) * M j i := by
      intro i
      have hdvd : (M j i).den ∣ D :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k ↦ (M j k).den) (Finset.mem_univ i))
          (v j).den
      rcases hdvd with ⟨m, hm⟩
      refine ⟨(m : ℤ) * (M j i).num, ?_⟩
      calc
        (((m : ℤ) * (M j i).num : ℤ) : ℚ) = (m : ℚ) * ((M j i).num : ℚ) := by push_cast; ring
        _ = (m : ℚ) * (M j i * ((M j i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((M j i).den * m : ℕ) * M j i := by push_cast; ring
        _ = (D : ℚ) * M j i := by rw [← hm]
    have hb_int : ∃ b : ℤ, (b : ℚ) = (D : ℚ) * v j := by
      refine ⟨((∏ i : Fin n, (M j i).den : ℕ) : ℤ) * (v j).num, ?_⟩
      calc
        ((((∏ i : Fin n, (M j i).den : ℕ) : ℤ) * (v j).num : ℤ) : ℚ)
            = ((∏ i : Fin n, (M j i).den : ℕ) : ℚ) * ((v j).num : ℚ) := by push_cast; ring
        _ = ((∏ i : Fin n, (M j i).den : ℕ) : ℚ) * (v j * ((v j).den : ℚ)) := by
            rw [Rat.mul_den_eq_num]
        _ = (D : ℚ) * v j := by
            change ((∏ i : Fin n, (M j i).den : ℕ) : ℚ) * (v j * ((v j).den : ℚ)) =
              (((v j).den * ∏ i : Fin n, (M j i).den : ℕ) : ℚ) * v j
            push_cast; ring
    choose a ha using ha_int
    rcases hb_int with ⟨b, hb⟩
    let lhsHom : (Fin (n + q) → ℤ) →+ ℤ :=
      { toFun := fun w ↦ (D : ℤ) * w (Fin.natAdd n j)
        map_zero' := by simp
        map_add' := fun u₁ u₂ ↦ by simp [mul_add] }
    let rhsHom : (Fin (n + q) → ℤ) →+ ℤ :=
      { toFun := fun w ↦ ∑ i : Fin n, a i * w (Fin.castAdd q i)
        map_zero' := by simp
        map_add' := fun u₁ u₂ ↦ by simp [mul_add, Finset.sum_add_distrib] }
    convert isSemilinearSet_setOfPred_eq (0 : ℤ) b lhsHom rhsHom using 1
    ext w
    simp only [Set.mem_ofPred_eq, zero_add, lhsHom, rhsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro hq
      have hmul : (D : ℚ) * (w (Fin.natAdd n j) : ℚ) =
          (D : ℚ) * ((∑ i : Fin n, M j i * (w (Fin.castAdd q i) : ℚ)) + v j) :=
        congr_arg ((D : ℚ) * ·) hq
      have hcast :
          (((D : ℤ) * w (Fin.natAdd n j) : ℤ) : ℚ) =
          ((b + ∑ i : Fin n, a i * w (Fin.castAdd q i) : ℤ) : ℚ) := by
        push_cast
        rw [hmul, mul_add, Finset.mul_sum, hb]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ha i]; ring
      exact Int.cast_injective hcast
    · intro hz
      have hcast :
          (((D : ℤ) * w (Fin.natAdd n j) : ℤ) : ℚ) =
          ((b + ∑ i : Fin n, a i * w (Fin.castAdd q i) : ℤ) : ℚ) :=
        congr_arg ((↑) : ℤ → ℚ) hz
      push_cast at hcast
      have hmul : (D : ℚ) * (w (Fin.natAdd n j) : ℚ) =
          (D : ℚ) * ((∑ i : Fin n, M j i * (w (Fin.castAdd q i) : ℚ)) + v j) := by
        rw [hcast, mul_add, Finset.mul_sum, hb, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ha i]; ring
      exact mul_left_cancel₀ hD_ne hmul
  have heq_all : IsIntAddDefinable
      (⋂ j : Fin q, { w : Fin (n + q) → ℤ |
        (w (Fin.natAdd n j) : ℚ) =
          (∑ i : Fin n, M j i * (w (Fin.castAdd q i) : ℚ)) + v j }) := by
    rw [isIntAddDefinable_iff]
    exact Set.definable_iInter_of_finite fun j ↦ isIntAddDefinable_iff.mp (heq_coord j)
  have hgraph_eq : graphSet f =
      { w : Fin (n + q) → ℤ | (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom } ∩
      (⋂ j : Fin q, { w : Fin (n + q) → ℤ |
        (w (Fin.natAdd n j) : ℚ) =
          (∑ i : Fin n, M j i * (w (Fin.castAdd q i) : ℚ)) + v j }) := by
    ext w
    simp only [mem_graphSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hw
      refine ⟨(PFun.mem_dom f _).mpr ⟨_, hw⟩, fun j ↦ ?_⟩
      have := congr_fun (hMv _ _ hw) j
      simpa [intVecToRat_apply, Matrix.mulVec, dotProduct] using this
    · rintro ⟨hdom_w, heqs⟩
      rcases (PFun.mem_dom f _).mp hdom_w with ⟨y, hy⟩
      have hy_eq : (fun j ↦ w (Fin.natAdd n j)) = y := by
        ext j
        have h1 := congr_fun (hMv _ _ hy) j
        simp only [intVecToRat_apply, Pi.add_apply, Matrix.mulVec, dotProduct] at h1
        have h2 := heqs j
        exact Int.cast_injective (h2.trans h1.symm)
      rwa [hy_eq]
  rw [hgraph_eq]
  exact hdom_pre.inter heq_all

/-- **Theorem `thm:integer` (Section 4.2, `main.tex:429-454`).**
A partial function `f : ℤ^n →. ℤ^q` is definable in `FO(ℤ, +, ≤)` if and only if it is
`FO(ℤ, +, ≤)`-piecewise `ℚ`-linear. -/
theorem thm_integer {n q : ℕ} (f : (Fin n → ℤ) →. (Fin q → ℤ)) :
    IsIntAddDefinableFun f ↔ IsIntPiecewiseLinear addOrderLang f := by
  classical
  rw [isIntAddDefinableFun_iff, isIntPiecewiseLinear_iff]
  constructor
  · intro hf
    rw [thm_GS, isSemilinearSet_iff] at hf
    rcases hf with ⟨Lfin, hL, hgraph_eq⟩
    let e : Fin Lfin.card ≃ Lfin := Lfin.equivFin.symm
    let G : Fin Lfin.card → Set ((Fin n → ℤ) × (Fin q → ℤ)) :=
      fun idx ↦ { p | Fin.append p.1 p.2 ∈ (e idx).1 }
    have hf_graph : f.graph = ⋃ idx, G idx := by
      ext ⟨x, y⟩
      simp only [PFun.graph, Set.mem_ofPred_eq, Set.mem_iUnion, G]
      rw [← append_mem_graphSet_iff, hgraph_eq, Set.mem_sUnion]
      constructor
      · rintro ⟨L, hLin, hmem⟩
        exact ⟨e.symm ⟨L, hLin⟩, by simpa using hmem⟩
      · rintro ⟨idx, hmem⟩
        exact ⟨(e idx).1, (e idx).2, hmem⟩
    have hdecomp := graph_union_to_dom_union f G hf_graph
    let D : Fin Lfin.card → Set (Fin n → ℤ) := fun idx ↦ domOfGraph (G idx)
    have hD_sub : ∀ idx, D idx ⊆ f.Dom := hdecomp.1
    have hD_graph_lin : ∀ idx, IsLinearSet (graphSet (f.restrict (hD_sub idx))) := by
      intro idx
      have heq_set : graphSet (f.restrict (hD_sub idx)) = (e idx).1 := by
        ext w
        have hgi := hdecomp.2.2 idx (hD_sub idx)
        have h1 : w ∈ graphSet (f.restrict (hD_sub idx)) ↔
            ((fun i ↦ w (Fin.castAdd q i)), (fun j ↦ w (Fin.natAdd n j))) ∈
              (f.restrict (hD_sub idx)).graph := by
          rw [mem_graphSet_iff]; rfl
        rw [h1, ← hgi]
        simp only [G, Set.mem_ofPred_eq, append_left_right_eq]
      rw [heq_set]
      exact hL (e idx).1 (e idx).2
    have hD_lin : ∀ idx, IsIntAddDefinable (D idx) ∧ IsIntQLinear (f.restrict (hD_sub idx)) := by
      intro idx
      have hcore := isIntQLinear_of_isLinearSet_graph (f.restrict (hD_sub idx)) (hD_graph_lin idx)
      rw [PFun.dom_restrict] at hcore
      exact ⟨thm_GS.mpr hcore.1.isSemilinearSet, hcore.2⟩
    rcases exists_disjoint_partition_of_finite_cover
      (fun S : Set (Fin n → ℤ) ↦ IsIntAddDefinable S)
      (IsIntAddDefinable.empty n)
      (fun _ _ h₁ h₂ ↦ h₁.union h₂)
      (fun _ _ h₁ h₂ ↦ h₁.sdiff h₂)
      D (fun idx ↦ (hD_lin idx).1) with ⟨P, hP_part, hP_def, hP_sub⟩
    rw [← hdecomp.2.1] at hP_part
    have hP_dp : IsDefinablePartition addOrderLang P f.Dom :=
      isDefinablePartition_iff.mpr ⟨hP_part, fun X hX ↦ isIntAddDefinable_iff.mp (hP_def X hX)⟩
    refine ⟨P, hP_dp, fun X hX ↦ ?_⟩
    rcases hP_sub X hX with ⟨idx, hX_sub⟩
    have hlin_idx := (isIntQLinear_restrict_iff (hD_sub idx)).mp (hD_lin idx).2
    rw [isIntQLinear_restrict_iff]
    rcases hlin_idx with ⟨M, v, hMv⟩
    exact ⟨M, v, fun a ha y hy ↦ hMv a (hX_sub ha) y hy⟩
  · rintro ⟨P, hP, hlin⟩
    have hP_fp := isFinitePartition_iff.mp hP.isFinitePartition
    have hP_def := (isDefinablePartition_iff.mp hP).2
    have hgraph_eq : graphSet f = ⋃ X ∈ P,
        { w : Fin (n + q) → ℤ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) } := by
      ext w
      simp only [mem_graphSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hw
        have hdom : (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom := (PFun.mem_dom f _).mpr ⟨_, hw⟩
        rw [← hP_fp.2.2.2, Set.mem_sUnion] at hdom
        rcases hdom with ⟨X, hXP, hxX⟩
        exact ⟨X, hXP, hxX, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    rw [hgraph_eq, isIntAddDefinable_iff]
    let : Fintype P := hP_fp.1.fintype
    have : (⋃ X ∈ P, { w : Fin (n + q) → ℤ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) }) =
        ⋃ X : P, graphSet (f.restrict (hP.subset_of_mem X.2)) := by
      ext w
      simp only [Set.mem_iUnion, mem_graphSet_iff, PFun.mem_restrict, Set.mem_ofPred_eq,
        Subtype.exists, exists_prop]
    rw [this]
    refine Set.definable_iUnion_of_finite fun X ↦ ?_
    have hdomX : IsIntAddDefinable (f.restrict (hP.subset_of_mem X.2)).Dom := by
      rw [PFun.dom_restrict, isIntAddDefinable_iff]
      exact hP_def X.1 X.2
    exact isIntAddDefinable_iff.mp
      (isIntAddDefinable_graph_of_isIntQLinear hdomX (hlin X.1 X.2))

end Papers.arxiv_2607_05701

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Glover, Jan Hoffmann, "LFPL:
   Revisited and Mechanized", arXiv:2605.12893, https://arxiv.org/abs/2605.12893. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12893.PolynomialStack
import Mathlib.Tactic

/-!
# LFPL Polynomial Iteration, Diamond-Free Completeness, and Diamond Division (Section 3.3 & 3.4)

This module formalizes Subsection 3.3 (`sec:completeness-poly-iter`) and the lossless diamond
division / stack-rescaling combinators of Subsection 3.4 (`sec:completeness-general-thm`) of
Glover and Hoffmann, *"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), under standard Lean
axioms:

* Lemma 3.9 (`linear_iterator`): linear iteration `f♯` of any closed
  `f : A ⊗ L(1) ⊸ A ⊗ L(1)`.
* Lemma 3.10 (`polynomial_iterator`): polynomial iteration
  `f^{♯P}` of any closed `f : A ⊗ L(1) ⊸ A ⊗ L(1)` for any polynomial `P : Polynomial ℕ`.
* Diamond-free value and function completeness (`diamFree_complete_val` and
  `diamFree_complete_fun`, `sections/completeness.tex:229-236`).
* Lossless `(d + 1)`-chunking on `L(A)` (`chunkSplitTyped`) and parameter-rescaled `k`-stacks
  (`scaleStack`, `scaleStack_isCorrect`) for Subsection 3.4.
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPL

/-! ## Helper Combinators -/

private theorem unit_list_eq_replicate (u : List Unit) :
    u = List.replicate u.length () := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x
    exact congrArg (List.cons ()) ih

private theorem unit_list_eq_of_length_eq {u₁ u₂ : List Unit} (h : u₁.length = u₂.length) :
    u₁ = u₂ := by
  rw [unit_list_eq_replicate u₁, unit_list_eq_replicate u₂, h]

/-- Closed identity combinator `λ x. x : T ⊸ T`. -/
def idTyped (T : Ty) : TypedTerm [] (.arrow T T) :=
  TypedTerm.lam T (TypedTerm.var0 T [])

@[simp]
theorem idTyped_sem (T : Ty) (x : tpSem T) :
    (idTyped T).sem () x = x := by
  simp [idTyped]

/-- Closed function composition combinator `λ x. g (f x) : T₁ ⊸ T₃`. -/
def compTyped {T₁ T₂ T₃ : Ty} (g : TypedTerm [] (.arrow T₂ T₃))
    (f : TypedTerm [] (.arrow T₁ T₂)) : TypedTerm [] (.arrow T₁ T₃) :=
  TypedTerm.lam T₁ <|
    TypedTerm.appClosed g (TypedTerm.appClosed f (TypedTerm.var0 T₁ []))

@[simp]
theorem compTyped_sem {T₁ T₂ T₃ : Ty} (g : TypedTerm [] (.arrow T₂ T₃))
    (f : TypedTerm [] (.arrow T₁ T₂)) (x : tpSem T₁) :
    (compTyped g f).sem () x = g.sem () (f.sem () x) := by
  simp [compTyped]

/-! ## Section 3.3: Linear and Polynomial Iteration (Lemmas 3.9 & 3.10) -/

/-- Auxiliary `g : L(1) ⊸ (A ⊗ L(1)) ⊸ (A ⊗ L(1))` in the proof of Lemma 3.9
(`sections/completeness.tex:202-206`). -/
def linearIterAuxTyped {A : Ty}
    (f : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit)))) :
    TypedTerm [] (.arrow (.list .unit)
      (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit)))) :=
  let State := Ty.tensor A (.list .unit)
  let Endo := Ty.arrow State State
  TypedTerm.lam (.list .unit) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list .unit])
      (TypedTerm.var0 (.list .unit) [])
      (idTyped State)
      (TypedTerm.lam State <|
        TypedTerm.letp (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
          (TypedTerm.var0 State [])
          (TypedTerm.appClosed f
            (TypedTerm.app (.keepRight (.keepRight (.keepRight (.keepRight (.keepLeft .nil)))))
              (TypedTerm.var0 Endo [])
              (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
                (TypedTerm.var0 A [])
                (have hsp3 : Split3By ⟨[true, false, true], [true, false]⟩
                    ([Ty.list .unit, Ty.diam, Ty.unit] : Ctx)
                    [Ty.diam] [Ty.unit] [Ty.list .unit] :=
                  ⟨[Ty.list .unit, Ty.unit],
                    .keepRight (.keepLeft (.keepRight .nil)),
                    .keepRight (.keepLeft .nil)⟩
                TypedTerm.cons hsp3
                  (TypedTerm.var0 .diam [])
                  (TypedTerm.var0 .unit [])
                  (TypedTerm.var0 (.list .unit) []))))))

theorem linearIterAuxTyped_sem {A : Ty}
    (f : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))))
    (m : List Unit) (x : tpSem A) (acc : List Unit) :
    (linearIterAuxTyped f).sem () m (x, acc) =
      (f.sem ())^[m.length] (x, m ++ acc) := by
  have hFun : ∀ m : List Unit,
      (linearIterAuxTyped f).sem () m =
        fun p : tpSem A × List Unit => (f.sem ())^[m.length] (p.1, m ++ p.2) := by
    intro m
    simp only [linearIterAuxTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec,
      ctxSemSplit_cons_false, ctxSemSplit_empty, TypedTerm.sem_var0]
    induction m with
    | nil =>
      funext ⟨x', acc'⟩
      simp
    | cons u ms ih =>
      funext ⟨x', acc'⟩
      rw [listIter_cons, ih]
      simp only [TypedTerm.sem_lam, TypedTerm.sem_letp, ctxSemSplit_cons_false,
        ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_appClosed,
        TypedTerm.sem_app, TypedTerm.sem_pair, TypedTerm.sem_cons, ctxSemSplit3_mk_simp,
        List.length_cons]
      have hListEq : ms ++ (() :: acc') = (u :: ms) ++ acc' :=
        unit_list_eq_of_length_eq (by simp [Nat.add_assoc])
      rw [hListEq, Function.iterate_succ_apply']
  exact congrFun (hFun m) (x, acc)

/-- Lemma 3.9 (`sections/completeness.tex:195-208`):
Closed linear iterator `f♯ : (A ⊗ L(1)) ⊸ (A ⊗ L(1))`. -/
def linearIterTyped {A : Ty}
    (f : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit)))) :
    TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))) :=
  let State := Ty.tensor A (.list .unit)
  TypedTerm.lam State <|
    TypedTerm.letp (SplitBy.allLeft [State])
      (TypedTerm.var0 State [])
      (TypedTerm.app (.keepRight (.keepLeft .nil))
        (TypedTerm.appClosed (linearIterAuxTyped f) (TypedTerm.var0 (.list .unit) []))
        (TypedTerm.pair (SplitBy.allLeft [A])
          (TypedTerm.var0 A [])
          (TypedTerm.nil .unit [])))

theorem linearIterTyped_sem {A : Ty}
    (f : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))))
    (x : tpSem A) (n : List Unit) :
    (linearIterTyped f).sem () (x, n) = (f.sem ())^[n.length] (x, n) := by
  simp only [linearIterTyped, TypedTerm.sem_lam, TypedTerm.sem_letp, ctxSemSplit_cons_false,
    ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_app,
    TypedTerm.sem_appClosed, TypedTerm.sem_pair, TypedTerm.sem_nil]
  rw [linearIterAuxTyped_sem, List.append_nil]

/-- Lemma 3.9 (`sections/completeness.tex:195-198`):
Let `f : A ⊗ L(1) ⊸ A ⊗ L(1)` be a closed term. Then there exists a closed term
`f♯ : A ⊗ L(1) ⊸ A ⊗ L(1)` such that `⟦f♯⟧(·)(x, n) = (⟦f⟧(·))^{|n|}(x, n)`. -/
theorem linear_iterator {A : Ty} {f : Term}
    (hf : HasType [] f (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit)))) :
    ∃ (fSharp : Term)
      (hfSharp : HasType [] fSharp (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit)))),
      ∀ (x : tpSem A) (n : List Unit),
        termSem hfSharp () (x, n) = (termSem hf ())^[n.length] (x, n) := by
  rcases hf with ⟨df⟩
  let fT : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))) := ⟨f, df⟩
  refine ⟨(linearIterTyped fT).term, (linearIterTyped fT).hasType, fun x n => ?_⟩
  rw [TypedTerm.termSem_eq, linearIterTyped_sem]
  have hEq : termSem ⟨df⟩ () = fT.sem () := TypedTerm.termSem_eq fT ()
  rw [hEq]

/-- Lifting `f : T ⊸ T` to `step_f : ((T ⊸ T) ⊗ L(1)) ⊸ ((T ⊸ T) ⊗ L(1))` via
`λ ⟨h, n⟩. ⟨λ s. f (h s), n⟩`, which unconditionally preserves `n` in the second component. -/
private def liftStepTyped {T : Ty} (f : TypedTerm [] (.arrow T T)) :
    TypedTerm [] (.arrow (.tensor (.arrow T T) (.list .unit))
      (.tensor (.arrow T T) (.list .unit))) :=
  let Endo := Ty.arrow T T
  TypedTerm.lam (.tensor Endo (.list .unit)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor Endo (.list .unit)])
      (TypedTerm.var0 (.tensor Endo (.list .unit)) [])
      (TypedTerm.pair (.keepLeft (.keepRight .nil))
        (TypedTerm.lam T
          (TypedTerm.appClosed f
            (TypedTerm.app (.keepRight (.keepLeft .nil))
              (TypedTerm.var0 Endo [])
              (TypedTerm.var0 T []))))
        (TypedTerm.var0 (.list .unit) []))

private theorem liftStepTyped_sem {T : Ty} (f : TypedTerm [] (.arrow T T))
    (h : tpSem T → tpSem T) (n : List Unit) :
    (liftStepTyped f).sem () (h, n) = (f.sem () ∘ h, n) := by
  simp only [liftStepTyped, TypedTerm.sem_lam, TypedTerm.sem_letp, ctxSemSplit_cons_false,
    ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_pair,
    Prod.mk.injEq, and_true]
  funext s
  simp

private theorem iterate_add_comp {α : Type*} (g : α → α) (a b : ℕ) :
    (g^[a]) ∘ (g^[b]) = g^[a + b] := by
  funext x
  exact (Function.iterate_add_apply g a b x).symm

/-- Monomial lifted iterator `monomialStepTyped f i` computing `((f)^(|n|^i) ∘ h, n)`. -/
private def monomialStepTyped {T : Ty} (f : TypedTerm [] (.arrow T T)) : ℕ →
    TypedTerm [] (.arrow (.tensor (.arrow T T) (.list .unit))
      (.tensor (.arrow T T) (.list .unit)))
  | 0 => liftStepTyped f
  | i + 1 => linearIterTyped (monomialStepTyped f i)

private theorem monomialStepTyped_sem {T : Ty} (f : TypedTerm [] (.arrow T T)) (i : ℕ)
    (h : tpSem T → tpSem T) (n : List Unit) :
    (monomialStepTyped f i).sem () (h, n) = ((f.sem ())^[n.length ^ i] ∘ h, n) := by
  induction i generalizing h n with
  | zero =>
    simpa [monomialStepTyped] using liftStepTyped_sem f h n
  | succ i ih =>
    rw [monomialStepTyped, linearIterTyped_sem]
    have hIter : ∀ (t : ℕ) (h₀ : tpSem T → tpSem T),
        ((monomialStepTyped f i).sem ())^[t] (h₀, n) =
          ((f.sem ())^[t * n.length ^ i] ∘ h₀, n) := by
      intro t
      induction t with
      | zero => intro h₀; simp
      | succ t iht =>
        intro h₀
        rw [Function.iterate_succ_apply', iht h₀, ih]
        rw [← Function.comp_assoc, iterate_add_comp]
        have hMul : n.length ^ i + t * n.length ^ i = (t + 1) * n.length ^ i := by ring
        rw [hMul]
    rw [hIter n.length h]
    have hPow : n.length * n.length ^ i = n.length ^ (i + 1) := by ring
    rw [hPow]

/-- Scaled monomial lifted iterator `coeffMonomialStepTyped f c i` computing
`((f)^(c * |n|^i) ∘ h, n)`. -/
private def coeffMonomialStepTyped {T : Ty} (f : TypedTerm [] (.arrow T T)) : ℕ → ℕ →
    TypedTerm [] (.arrow (.tensor (.arrow T T) (.list .unit))
      (.tensor (.arrow T T) (.list .unit)))
  | 0, _ => idTyped (.tensor (.arrow T T) (.list .unit))
  | c + 1, i => compTyped (monomialStepTyped f i) (coeffMonomialStepTyped f c i)

private theorem coeffMonomialStepTyped_sem {T : Ty} (f : TypedTerm [] (.arrow T T)) (c i : ℕ)
    (h : tpSem T → tpSem T) (n : List Unit) :
    (coeffMonomialStepTyped f c i).sem () (h, n) =
      ((f.sem ())^[c * n.length ^ i] ∘ h, n) := by
  induction c generalizing h with
  | zero =>
    simp [coeffMonomialStepTyped]
  | succ c ih =>
    rw [coeffMonomialStepTyped, compTyped_sem, ih, monomialStepTyped_sem]
    rw [← Function.comp_assoc, iterate_add_comp]
    have hMul : n.length ^ i + c * n.length ^ i = (c + 1) * n.length ^ i := by ring
    rw [hMul]

/-- Partial polynomial lifted iterator over `∑_{i < m} P.coeff i * |n|^i`. -/
private noncomputable def sumRangeStepTyped {T : Ty} (f : TypedTerm [] (.arrow T T))
    (P : Polynomial ℕ) : ℕ →
    TypedTerm [] (.arrow (.tensor (.arrow T T) (.list .unit))
      (.tensor (.arrow T T) (.list .unit)))
  | 0 => idTyped (.tensor (.arrow T T) (.list .unit))
  | m + 1 => compTyped (coeffMonomialStepTyped f (P.coeff m) m) (sumRangeStepTyped f P m)

private theorem sumRangeStepTyped_sem {T : Ty} (f : TypedTerm [] (.arrow T T))
    (P : Polynomial ℕ) (m : ℕ) (h : tpSem T → tpSem T) (n : List Unit) :
    (sumRangeStepTyped f P m).sem () (h, n) =
      ((f.sem ())^[∑ i ∈ Finset.range m, P.coeff i * n.length ^ i] ∘ h, n) := by
  induction m generalizing h with
  | zero =>
    simp [sumRangeStepTyped]
  | succ m ih =>
    rw [sumRangeStepTyped, compTyped_sem, ih, coeffMonomialStepTyped_sem]
    rw [← Function.comp_assoc, iterate_add_comp, Finset.sum_range_succ, Nat.add_comm]

/-- Lemma 3.10 (`sections/completeness.tex:210-216`):
Closed polynomial iterator `f^{♯P} : (A ⊗ L(1)) ⊸ (A ⊗ L(1))`. -/
noncomputable def polyIterTyped {A : Ty}
    (f : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))))
    (P : Polynomial ℕ) :
    TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))) :=
  let State := Ty.tensor A (.list .unit)
  let Endo := Ty.arrow State State
  let stepAll := sumRangeStepTyped f P (P.natDegree + 1)
  TypedTerm.lam State <|
    TypedTerm.letp (SplitBy.allLeft [State])
      (TypedTerm.var0 State [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.appClosed stepAll
          (TypedTerm.pair (SplitBy.allRight [Ty.list .unit])
            (idTyped State)
            (TypedTerm.var0 (.list .unit) [])))
        (TypedTerm.app (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.var0 Endo [])
          (TypedTerm.pair (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 A [])
            (TypedTerm.var0 (.list .unit) []))))

theorem polyIterTyped_sem {A : Ty}
    (f : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))))
    (P : Polynomial ℕ) (x : tpSem A) (n : List Unit) :
    (polyIterTyped f P).sem () (x, n) = (f.sem ())^[P.eval n.length] (x, n) := by
  simp only [polyIterTyped, TypedTerm.sem_lam, TypedTerm.sem_letp, ctxSemSplit_cons_false,
    ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_appClosed,
    TypedTerm.sem_pair, TypedTerm.sem_app]
  have hId : (idTyped (A.tensor Ty.unit.list)).sem () = id := by
    funext z; simp
  rw [hId, sumRangeStepTyped_sem, Function.comp_id]
  have hEval : (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * n.length ^ i) =
      P.eval n.length :=
    (Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree) n.length).symm
  rw [hEval]

/-- Lemma 3.10 (`sections/completeness.tex:210-213`):
Let `f : A ⊗ L(1) ⊸ A ⊗ L(1)` be a closed term and `P : Polynomial ℕ` be a polynomial. Then there
exists a closed term `f^{♯P} : A ⊗ L(1) ⊸ A ⊗ L(1)` such that
`⟦f^{♯P}⟧(·)(x, n) = (⟦f⟧(·))^{P(|n|)}(x, n)`. -/
theorem polynomial_iterator {A : Ty} {f : Term}
    (hf : HasType [] f (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))))
    (P : Polynomial ℕ) :
    ∃ (fPoly : Term)
      (hfPoly : HasType [] fPoly (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit)))),
      ∀ (x : tpSem A) (n : List Unit),
        termSem hfPoly () (x, n) = (termSem hf ())^[P.eval n.length] (x, n) := by
  rcases hf with ⟨df⟩
  let fT : TypedTerm [] (.arrow (.tensor A (.list .unit)) (.tensor A (.list .unit))) := ⟨f, df⟩
  refine ⟨(polyIterTyped fT P).term, (polyIterTyped fT P).hasType, fun x n => ?_⟩
  rw [TypedTerm.termSem_eq, polyIterTyped_sem]
  have hEq : termSem ⟨df⟩ () = fT.sem () := TypedTerm.termSem_eq fT ()
  rw [hEq]

/-! ## Section 3.3: Diamond-Free Value and Function Completeness -/

/-- Closed term encoding any semantic value `a : tpSem A` of a diamond-free type `A`
(`sections/completeness.tex:229-231`). -/
def diamFreeValTyped : ∀ {A : Ty}, DiamFree A → tpSem A → TypedTerm [] A
  | .diam, h, _ => nomatch h
  | .unit, _, () => TypedTerm.null []
  | .sum _ A₂, h, Sum.inl a₁ =>
      TypedTerm.inj1 A₂ (diamFreeValTyped h.sum_inv.1 a₁)
  | .sum A₁ _, h, Sum.inr a₂ =>
      TypedTerm.inj2 A₁ (diamFreeValTyped h.sum_inv.2 a₂)
  | .tensor _ _, h, (a₁, a₂) =>
      TypedTerm.pair .nil
        (diamFreeValTyped h.tensor_inv.1 a₁)
        (diamFreeValTyped h.tensor_inv.2 a₂)
  | .arrow _ _, h, _ => nomatch h
  | .list _, h, _ => nomatch h

@[simp]
theorem diamFreeValTyped_sem {A : Ty} (hA : DiamFree A) (a : tpSem A) :
    (diamFreeValTyped hA a).sem () = a := by
  induction hA with
  | unit =>
    cases a
    simp [diamFreeValTyped]
  | sum h₁ h₂ ih₁ ih₂ =>
    cases a with
    | inl a₁ => simp [diamFreeValTyped, ih₁ a₁]
    | inr a₂ => simp [diamFreeValTyped, ih₂ a₂]
  | tensor h₁ h₂ ih₁ ih₂ =>
    rcases a with ⟨a₁, a₂⟩
    simp [diamFreeValTyped, ih₁ a₁, ih₂ a₂]

/-- Lemma (`sections/completeness.tex:229-231`):
Suppose `DiamFree A`. Then for every `a ∈ ⟦A⟧`, there exists a closed term `M_a : A` such that
`⟦M_a⟧(·) = a`. -/
theorem diamFree_complete_val {A : Ty} (hA : DiamFree A) (a : tpSem A) :
    ∃ (Ma : Term) (hMa : HasType [] Ma A), termSem hMa () = a :=
  ⟨(diamFreeValTyped hA a).term, (diamFreeValTyped hA a).hasType, by
    rw [TypedTerm.termSem_eq, diamFreeValTyped_sem]⟩

/-- Closed term encoding any function `f : tpSem A → tpSem B` out of a diamond-free type `A`,
given closed encoders for every element of `tpSem B` (`sections/completeness.tex:233-236`). -/
def diamFreeFunTyped : ∀ {A B : Ty}, DiamFree A →
    (tpSem B → TypedTerm [] B) → (tpSem A → tpSem B) → TypedTerm [] (.arrow A B)
  | .diam, _, h, _, _ => nomatch h
  | .unit, _, _, encB, f =>
      TypedTerm.lam .unit (TypedTerm.ofClosed (encB (f ())) [Ty.unit])
  | .sum A₁ A₂, _, h, encB, f =>
      let m₁ := diamFreeFunTyped h.sum_inv.1 encB (fun a₁ => f (Sum.inl a₁))
      let m₂ := diamFreeFunTyped h.sum_inv.2 encB (fun a₂ => f (Sum.inr a₂))
      TypedTerm.lam (.sum A₁ A₂) <|
        TypedTerm.case (SplitBy.allLeft [Ty.sum A₁ A₂])
          (TypedTerm.var0 (.sum A₁ A₂) [])
          (TypedTerm.appClosed m₁ (TypedTerm.var0 A₁ []))
          (TypedTerm.appClosed m₂ (TypedTerm.var0 A₂ []))
  | .tensor A₁ A₂, B, h, encB, f =>
      let encArrow : (tpSem A₂ → tpSem B) → TypedTerm [] (.arrow A₂ B) :=
        diamFreeFunTyped h.tensor_inv.2 encB
      let mCurr := diamFreeFunTyped h.tensor_inv.1 encArrow (fun a₁ a₂ => f (a₁, a₂))
      TypedTerm.lam (.tensor A₁ A₂) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor A₁ A₂])
          (TypedTerm.var0 (.tensor A₁ A₂) [])
          (TypedTerm.app (.keepLeft (.keepRight .nil))
            (TypedTerm.appClosed mCurr (TypedTerm.var0 A₁ []))
            (TypedTerm.var0 A₂ []))
  | .arrow _ _, _, h, _, _ => nomatch h
  | .list _, _, h, _, _ => nomatch h

theorem diamFreeFunTyped_sem {A B : Ty} (hA : DiamFree A)
    (encB : tpSem B → TypedTerm [] B) (hencB : ∀ b, (encB b).sem () = b)
    (f : tpSem A → tpSem B) :
    (diamFreeFunTyped hA encB f).sem () = f := by
  induction hA generalizing B with
  | unit =>
    funext u
    cases u
    simp [diamFreeFunTyped, hencB]
  | sum h₁ h₂ ih₁ ih₂ =>
    funext x
    cases x with
    | inl a₁ => simp [diamFreeFunTyped, ih₁ encB hencB]
    | inr a₂ => simp [diamFreeFunTyped, ih₂ encB hencB]
  | @tensor A₁ A₂ h₁ h₂ ih₁ ih₂ =>
    funext ⟨a₁, a₂⟩
    have hEncArrow : ∀ g : tpSem A₂ → tpSem B,
        (diamFreeFunTyped h₂ encB g).sem () = g :=
      fun g => ih₂ encB hencB g
    have hCurr :=
      ih₁ (B := .arrow A₂ B) (diamFreeFunTyped h₂ encB) hEncArrow (fun x₁ x₂ => f (x₁, x₂))
    simp [diamFreeFunTyped, hCurr]

/-- Lemma (`sections/completeness.tex:233-235`):
Suppose `DiamFree A` and every `b ∈ ⟦B⟧` is denoted by a closed term of type `B`. Then for every
`f : ⟦A⟧ → ⟦B⟧`, there exists a closed term `M_f : A ⊸ B` such that `⟦M_f⟧(·) = f`. -/
theorem diamFree_complete_fun {A B : Ty} (hA : DiamFree A)
    (hB : ∀ b : tpSem B, ∃ (Mb : Term) (hMb : HasType [] Mb B), termSem hMb () = b)
    (f : tpSem A → tpSem B) :
    ∃ (Mf : Term) (hMf : HasType [] Mf (.arrow A B)), termSem hMf () = f := by
  let encB : tpSem B → TypedTerm [] B := fun b =>
    let Mb := Classical.choose (hB b)
    let hMb := Classical.choose (Classical.choose_spec (hB b))
    ⟨Mb, Classical.choice hMb⟩
  have hencB : ∀ b, (encB b).sem () = b := by
    intro b
    have hSpec := Classical.choose_spec (Classical.choose_spec (hB b))
    rwa [← TypedTerm.termSem_eq]
  refine ⟨(diamFreeFunTyped hA encB f).term, (diamFreeFunTyped hA encB f).hasType, ?_⟩
  rw [TypedTerm.termSem_eq, diamFreeFunTyped_sem hA encB hencB f]

/-! ## Section 3.4: Lossless `(d + 1)`-Chunking, Diamond Division, and Stack Rescaling -/

/-- Right-nested `j`-tuple type `A^j = A ⊗ ⋯ ⊗ (A ⊗ 1)`. -/
@[reducible, expose] def tuplePow : ℕ → Ty → Ty
  | 0, _ => .unit
  | j + 1, A => .tensor A (tuplePow j A)

/-- Semantic conversion from `tpSem (tuplePow j A)` to a `List (tpSem A)` of length `j`. -/
@[expose] def tupleToList : ∀ {j : ℕ} {A : Ty}, tpSem (tuplePow j A) → List (tpSem A)
  | 0, _, () => []
  | _ + 1, _, (a, rest) => a :: tupleToList rest

@[simp]
theorem tupleToList_length : ∀ {j : ℕ} {A : Ty} (t : tpSem (tuplePow j A)),
    (tupleToList t).length = j
  | 0, _, () => rfl
  | _ + 1, _, (_, rest) => congrArg Nat.succ (tupleToList_length rest)

/-- Bounded partial-chunk buffer `bufTy j A` holding `0 ≤ c ≤ j` diamond-paired elements
`(⋄, A)`. -/
@[reducible, expose] def bufTy : ℕ → Ty → Ty
  | 0, _ => .unit
  | j + 1, A => .sum .unit (.tensor (.tensor .diam A) (bufTy j A))

/-- Semantic list of elements currently stored in `bufTy j A` (of length `≤ j`). -/
@[expose] def bufToList : ∀ {j : ℕ} {A : Ty}, tpSem (bufTy j A) → List (tpSem A)
  | 0, _, () => []
  | _ + 1, _, Sum.inl () => []
  | _ + 1, _, Sum.inr (((), a), sub) => a :: bufToList sub

theorem bufToList_length_le : ∀ {j : ℕ} {A : Ty} (b : tpSem (bufTy j A)),
    (bufToList b).length ≤ j
  | 0, _, () => le_rfl
  | _ + 1, _, Sum.inl () => Nat.zero_le _
  | _ + 1, _, Sum.inr (((), _), sub) => Nat.succ_le_succ (bufToList_length_le sub)

/-- Empty partial-chunk buffer of capacity `j`. -/
def bufEmptyTyped : ∀ (j : ℕ) (A : Ty), TypedTerm [] (bufTy j A)
  | 0, _ => TypedTerm.null []
  | j + 1, A => TypedTerm.inj1 (.tensor (.tensor .diam A) (bufTy j A)) (TypedTerm.null [])

@[simp]
theorem bufToList_empty (j : ℕ) (A : Ty) :
    bufToList ((bufEmptyTyped j A).sem ()) = [] := by
  cases j <;> simp [bufEmptyTyped, bufToList]

/-- Flushing the `≤ j` buffered `(⋄, A)` elements of `bufTy j A` back into `L(A)`. -/
def bufFlushTyped : ∀ (j : ℕ) (A : Ty), TypedTerm [] (.arrow (bufTy j A) (.list A))
  | 0, A =>
      TypedTerm.lam .unit (TypedTerm.nil A [Ty.unit])
  | j + 1, A =>
      let recFlush := bufFlushTyped j A
      have hsp3 : Split3By ⟨[false, true, true], [false, true]⟩
          ([Ty.diam, A, bufTy j A] : Ctx) [Ty.diam] [A] [bufTy j A] :=
        ⟨[A, bufTy j A],
          .keepLeft (.keepRight (.keepRight .nil)),
          .keepLeft (.keepRight .nil)⟩
      TypedTerm.lam (bufTy (j + 1) A) <|
        TypedTerm.case (SplitBy.allLeft [bufTy (j + 1) A])
          (TypedTerm.var0 (bufTy (j + 1) A) [])
          (TypedTerm.nil A [Ty.unit])
          (TypedTerm.letp (SplitBy.allLeft [Ty.tensor (.tensor .diam A) (bufTy j A)])
            (TypedTerm.var0 (.tensor (.tensor .diam A) (bufTy j A)) [])
            (TypedTerm.letp (.keepLeft (.keepRight .nil))
              (TypedTerm.var0 (.tensor .diam A) [])
              (TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.var0 A [])
                (TypedTerm.appClosed recFlush (TypedTerm.var0 (bufTy j A) [])))))

@[simp]
theorem bufFlushTyped_sem : ∀ (j : ℕ) (A : Ty) (b : tpSem (bufTy j A)),
    (bufFlushTyped j A).sem () b = bufToList b
  | 0, _, () => by simp [bufFlushTyped, bufToList]
  | j + 1, A, Sum.inl () => by simp [bufFlushTyped, bufToList]
  | j + 1, A, Sum.inr (((), a), sub) => by
      simp [bufFlushTyped, bufFlushTyped_sem j A sub, bufToList]

/-- Prepending `(d, a)` onto `bufTy j A`: either returns an updated buffer `inl buf'` when
`|buf| < j`, or emits a full `(j + 1)`-chunk `(d_top, (tup, diams_j))` when `|buf| = j`. -/
def bufStepTyped : ∀ (j : ℕ) (A : Ty),
    TypedTerm [] (.arrow (.tensor (.tensor .diam A) (bufTy j A))
      (.sum (bufTy j A) (.tensor .diam (.tensor (tuplePow (j + 1) A) (tuplePow j .diam)))))
  | 0, A =>
      let InTy := Ty.tensor (.tensor .diam A) .unit
      TypedTerm.lam InTy <|
        TypedTerm.letp (SplitBy.allLeft [InTy])
          (TypedTerm.var0 InTy [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 (.tensor .diam A) [])
            (TypedTerm.inj2 .unit
              (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                (TypedTerm.var0 .diam [])
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.pair (SplitBy.allLeft [A])
                    (TypedTerm.var0 A [])
                    (TypedTerm.null []))
                  (TypedTerm.null [Ty.unit])))))
  | j + 1, A =>
      let InTy := Ty.tensor (.tensor .diam A) (bufTy (j + 1) A)
      let SubEmit := Ty.tensor .diam (.tensor (tuplePow (j + 1) A) (tuplePow j .diam))
      let EmitTy := Ty.tensor .diam (.tensor (tuplePow (j + 2) A) (tuplePow (j + 1) .diam))
      let recStep := bufStepTyped j A
      TypedTerm.lam InTy <|
        TypedTerm.letp (SplitBy.allLeft [InTy])
          (TypedTerm.var0 InTy [])
          (TypedTerm.case (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 (bufTy (j + 1) A) [])
            (TypedTerm.inj1 EmitTy
              (TypedTerm.inj2 .unit
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 (.tensor .diam A) [])
                  (TypedTerm.ofClosed (bufEmptyTyped j A) [Ty.unit]))))
            (TypedTerm.case (.keepLeft (.keepRight .nil))
              (TypedTerm.appClosed recStep
                (TypedTerm.var0 (.tensor (.tensor .diam A) (bufTy j A)) []))
              (TypedTerm.inj1 EmitTy
                (TypedTerm.inj2 .unit
                  (TypedTerm.pair (.keepRight (.keepLeft .nil))
                    (TypedTerm.var0 (.tensor .diam A) [])
                    (TypedTerm.var0 (bufTy j A) []))))
              (TypedTerm.letp (.keepLeft (.keepRight .nil))
                (TypedTerm.var0 SubEmit [])
                (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                  (TypedTerm.var0 (.tensor (tuplePow (j + 1) A) (tuplePow j .diam)) [])
                  (TypedTerm.letp (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
                    (TypedTerm.var0 (.tensor .diam A) [])
                    (TypedTerm.inj2 (bufTy (j + 1) A)
                      (TypedTerm.pair
                        (.keepLeft (.keepRight (.keepRight (.keepRight (.keepRight .nil)))))
                        (TypedTerm.var0 .diam [])
                        (TypedTerm.pair
                          (.keepLeft (.keepLeft (.keepRight (.keepRight .nil))))
                          (TypedTerm.pair (.keepLeft (.keepRight .nil))
                            (TypedTerm.var0 A [])
                            (TypedTerm.var0 (tuplePow (j + 1) A) []))
                          (TypedTerm.pair (.keepRight (.keepLeft .nil))
                            (TypedTerm.var0 .diam [])
                            (TypedTerm.var0 (tuplePow j .diam) []))))))))))

theorem bufStepTyped_spec : ∀ (j : ℕ) (A : Ty) (a : tpSem A) (b : tpSem (bufTy j A)),
    ((bufToList b).length < j →
      ∃ b' : tpSem (bufTy j A),
        (bufStepTyped j A).sem () (((), a), b) = Sum.inl b' ∧
        bufToList b' = a :: bufToList b) ∧
    ((bufToList b).length = j →
      ∃ (tup : tpSem (tuplePow (j + 1) A)) (diams : tpSem (tuplePow j .diam)),
        (bufStepTyped j A).sem () (((), a), b) = Sum.inr ((), (tup, diams)) ∧
        tupleToList tup = a :: bufToList b)
  | 0, A, a, () =>
      ⟨fun h => absurd h (Nat.not_lt_zero _),
       fun _ => ⟨(a, ()), (), by simp [bufStepTyped], rfl⟩⟩
  | j + 1, A, a, Sum.inl () =>
      ⟨fun _ => ⟨Sum.inr (((), a), (bufEmptyTyped j A).sem ()),
        by simp [bufStepTyped],
        by simp [bufToList]⟩,
       fun h => by simp [bufToList] at h⟩
  | j + 1, A, a, Sum.inr (((), x₁), sub) => by
      have ih := bufStepTyped_spec j A x₁ sub
      refine ⟨fun hlt => ?_, fun heq => ?_⟩
      · have hsubLt : (bufToList sub).length < j := by
          simp only [bufToList, List.length_cons] at hlt
          omega
        obtain ⟨sub', hsemSub, hlistSub⟩ := ih.1 hsubLt
        refine ⟨Sum.inr (((), a), sub'), ?_, ?_⟩
        · simp [bufStepTyped, hsemSub]
        · simp [bufToList, hlistSub]
      · have hsubEq : (bufToList sub).length = j := by
          simp only [bufToList, List.length_cons] at heq
          omega
        obtain ⟨tup, diams, hsemSub, hlistSub⟩ := ih.2 hsubEq
        refine ⟨(a, tup), ((), diams), ?_, ?_⟩
        · simp [bufStepTyped, hsemSub]
        · rcases tup with ⟨t_hd, t_tl⟩
          simp only [bufToList, tupleToList] at hlistSub ⊢
          rw [hlistSub]

/-- Prepending `j` diamonds (`tuplePow j .diam`) onto `unitListPow j`, sending `mVal q j` to
`mVal (q + 1) j`. -/
def consUnitPowTyped : ∀ (j : ℕ),
    TypedTerm [] (.arrow (.tensor (tuplePow j .diam) (unitListPow j)) (unitListPow j))
  | 0 =>
      TypedTerm.lam (.tensor .unit .unit) (TypedTerm.null [Ty.tensor .unit .unit])
  | j + 1 =>
      let recCons := consUnitPowTyped j
      let D := tuplePow (j + 1) .diam
      let U := unitListPow (j + 1)
      have hsp3 : Split3By ⟨[true, false], [true]⟩
          ([Ty.list .unit, Ty.diam] : Ctx) [Ty.diam] [] [Ty.list .unit] :=
        ⟨[Ty.list .unit],
          .keepRight (.keepLeft .nil),
          .keepRight .nil⟩
      TypedTerm.lam (.tensor D U) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor D U])
          (TypedTerm.var0 (.tensor D U) [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 D [])
            (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.var0 U [])
              (TypedTerm.pair
                (.keepLeft (.keepRight (.keepLeft (.keepRight .nil))))
                (TypedTerm.cons hsp3
                  (TypedTerm.var0 .diam [])
                  (TypedTerm.null [])
                  (TypedTerm.var0 (.list .unit) []))
                (TypedTerm.appClosed recCons
                  (TypedTerm.pair (.keepRight (.keepLeft .nil))
                    (TypedTerm.var0 (tuplePow j .diam) [])
                    (TypedTerm.var0 (unitListPow j) []))))))

theorem consUnitPowTyped_mVal : ∀ (j q : ℕ) (diams : tpSem (tuplePow j .diam)),
    (consUnitPowTyped j).sem () (diams, mVal q j) = mVal (q + 1) j
  | 0, _, () => by simp [consUnitPowTyped, mVal]
  | j + 1, q, ((), diams) => by
      have ih := consUnitPowTyped_mVal j q diams
      simp only [consUnitPowTyped, mVal_succ, TypedTerm.sem_lam, TypedTerm.sem_letp,
        ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0,
        TypedTerm.sem_pair, TypedTerm.sem_cons, ctxSemSplit3_mk_simp,
        TypedTerm.sem_null, TypedTerm.sem_appClosed, List.replicate_succ]
      exact congrArg (Prod.mk (() :: List.replicate q ())) ih

/-- Empty `unitListPow j` (`mVal 0 j`). -/
def emptyUnitPowTyped : ∀ (j : ℕ), TypedTerm [] (unitListPow j)
  | 0 => TypedTerm.null []
  | j + 1 => TypedTerm.pair .nil (TypedTerm.nil .unit []) (emptyUnitPowTyped j)

@[simp]
theorem emptyUnitPowTyped_sem : ∀ (j : ℕ),
    (emptyUnitPowTyped j).sem () = mVal 0 j
  | 0 => by simp [emptyUnitPowTyped, mVal]
  | j + 1 => by simp [emptyUnitPowTyped, mVal_succ, emptyUnitPowTyped_sem j]

/-- Lossless `(d + 1)`-chunking combinator on `L(A)`:
`L(A) ⊸ L(A) ⊗ (L(tuplePow (d + 1) A) ⊗ unitListPow d)`, splitting a list `xs` of length `n` into
`(rem, (chunks, mVal (n / (d + 1)) d))` where `|rem| = n % (d + 1)`, `|chunks| = n / (d + 1)`,
and `rem ++ (chunks.map tupleToList).flatten = xs` (preserving all `n` diamonds!). -/
def chunkSplitTyped (d : ℕ) (A : Ty) :
    TypedTerm [] (.arrow (.list A)
      (.tensor (.list A) (.tensor (.list (tuplePow (d + 1) A)) (unitListPow d)))) :=
  let Tup := tuplePow (d + 1) A
  let Chunks := Ty.list Tup
  let U := unitListPow d
  let Buf := bufTy d A
  let Acc := Ty.tensor Buf (.tensor Chunks U)
  let Emit := Ty.tensor .diam (.tensor Tup (tuplePow d .diam))
  let baseAcc : TypedTerm [] Acc :=
    TypedTerm.pair .nil (bufEmptyTyped d A)
      (TypedTerm.pair .nil (TypedTerm.nil Tup []) (emptyUnitPowTyped d))
  have hsp3 : Split3By ⟨[true, false, true], [false, true]⟩
      ([Tup, Ty.diam, Chunks] : Ctx) [Ty.diam] [Tup] [Chunks] :=
    ⟨[Tup, Chunks],
      .keepRight (.keepLeft (.keepRight .nil)),
      .keepLeft (.keepRight .nil)⟩
  let stepAcc : TypedTerm [.diam, A, Acc] Acc :=
    TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 Acc [])
      (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
        (TypedTerm.var0 (.tensor Chunks U) [])
        (TypedTerm.case
          (.keepRight (.keepRight (.keepLeft (.keepLeft (.keepLeft .nil)))))
          (TypedTerm.appClosed (bufStepTyped d A)
            (TypedTerm.pair (.keepRight (.keepLeft (.keepLeft .nil)))
              (TypedTerm.pair (.keepLeft (.keepRight .nil))
                (TypedTerm.var0 .diam [])
                (TypedTerm.var0 A []))
              (TypedTerm.var0 Buf [])))
          (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
            (TypedTerm.var0 Buf [])
            (TypedTerm.pair (.keepLeft (.keepRight .nil))
              (TypedTerm.var0 Chunks [])
              (TypedTerm.var0 U [])))
          (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
            (TypedTerm.var0 Emit [])
            (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
              (TypedTerm.var0 (.tensor Tup (tuplePow d .diam)) [])
              (TypedTerm.pair
                (SplitBy.allRight [Tup, tuplePow d .diam, Ty.diam, Chunks, U])
                (bufEmptyTyped d A)
                (TypedTerm.pair
                  (.keepLeft (.keepRight (.keepLeft (.keepLeft (.keepRight .nil)))))
                  (TypedTerm.cons hsp3
                    (TypedTerm.var0 .diam [])
                    (TypedTerm.var0 Tup [])
                    (TypedTerm.var0 Chunks []))
                  (TypedTerm.appClosed (consUnitPowTyped d)
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 (tuplePow d .diam) [])
                      (TypedTerm.var0 U [])))))))))
  TypedTerm.lam (.list A) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.list A])
      (TypedTerm.lrec (SplitBy.allLeft [Ty.list A])
        (TypedTerm.var0 (.list A) [])
        baseAcc
        stepAcc)
      (TypedTerm.pair (.keepLeft (.keepRight .nil))
        (TypedTerm.appClosed (bufFlushTyped d A) (TypedTerm.var0 Buf []))
        (TypedTerm.var0 (.tensor Chunks U) []))

theorem chunkSplitTyped_spec (d : ℕ) (A : Ty) (xs : List (tpSem A)) :
    let res := (chunkSplitTyped d A).sem () xs
    res.1.length = xs.length % (d + 1) ∧
    res.2.1.length = xs.length / (d + 1) ∧
    res.2.2 = mVal (xs.length / (d + 1)) d ∧
    res.1 ++ (res.2.1.map tupleToList).flatten = xs := by
  let Tup := tuplePow (d + 1) A
  let Chunks := Ty.list Tup
  let U := unitListPow d
  let Buf := bufTy d A
  let stepFn : tpSem A → tpSem Buf × (List (tpSem Tup) × tpSem U) →
      tpSem Buf × (List (tpSem Tup) × tpSem U) :=
    fun a acc =>
      match (bufStepTyped d A).sem () (((), a), acc.1) with
      | Sum.inl b' => (b', (acc.2.1, acc.2.2))
      | Sum.inr ((), (tup, diams)) =>
          ((bufEmptyTyped d A).sem (),
            (tup :: acc.2.1, (consUnitPowTyped d).sem () (diams, acc.2.2)))
  have hSemEq : ∀ ws : List (tpSem A),
      (chunkSplitTyped d A).sem () ws =
        let res := listIter ws ((bufEmptyTyped d A).sem (), ([], mVal 0 d)) stepFn
        (bufToList res.1, res.2) := by
    intro ws
    simp only [chunkSplitTyped, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_lrec,
      TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_nil, TypedTerm.sem_appClosed,
      TypedTerm.sem_case, TypedTerm.sem_cons, ctxSemSplit_cons_false, ctxSemSplit_cons_true,
      ctxSemSplit_empty, ctxSemSplit3_mk_simp,
      emptyUnitPowTyped_sem, bufFlushTyped_sem]
    refine congrArg
      (fun res : tpSem Buf × (List (tpSem Tup) × tpSem U) => (bufToList res.1, res.2)) ?_
    induction ws with
    | nil => rfl
    | cons z zs ih =>
      simp only [listIter_cons, ih, stepFn]
      cases (bufStepTyped d A).sem ()
        (((), z), (listIter zs ((bufEmptyTyped d A).sem (), ([], mVal 0 d)) stepFn).1) with
      | inl _ => rfl
      | inr p => rcases p with ⟨⟨⟩, tup, diams⟩; rfl
  suffices ∀ ws : List (tpSem A),
      ∃ (buf : tpSem Buf) (chunks : List (tpSem Tup)),
        listIter ws ((bufEmptyTyped d A).sem (), ([], mVal 0 d)) stepFn =
          (buf, (chunks, mVal (ws.length / (d + 1)) d)) ∧
        (bufToList buf).length = ws.length % (d + 1) ∧
        chunks.length = ws.length / (d + 1) ∧
        bufToList buf ++ (chunks.map tupleToList).flatten = ws by
    obtain ⟨buf, chunks, hIter, hr, hc, hf⟩ := this xs
    dsimp only
    rw [hSemEq xs, hIter]
    exact ⟨hr, hc, rfl, hf⟩
  intro ws
  induction ws with
  | nil =>
    exact ⟨(bufEmptyTyped d A).sem (), [], by simp, by simp, by simp, by simp⟩
  | cons a ws ih =>
    obtain ⟨buf, chunks, hIter, hremLen, hchLen, hflat⟩ := ih
    rw [listIter_cons, hIter]
    have hSpec := bufStepTyped_spec d A a buf
    let q := ws.length / (d + 1)
    let r := ws.length % (d + 1)
    have hqr : ws.length + 1 = (r + 1) + q * (d + 1) := by
      dsimp only [q, r]
      have hdm := Nat.div_add_mod' ws.length (d + 1)
      omega
    by_cases hlt : r < d
    · have hbufLt : (bufToList buf).length < d := by omega
      obtain ⟨buf', hstep, hlist⟩ := hSpec.1 hbufLt
      have hr1Lt : r + 1 < d + 1 := by omega
      have hDivEq : (ws.length + 1) / (d + 1) = q := by
        rw [hqr, Nat.add_mul_div_right _ _ (Nat.succ_pos d),
          Nat.div_eq_of_lt hr1Lt, Nat.zero_add]
      have hModEq : (ws.length + 1) % (d + 1) = r + 1 := by
        rw [hqr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1Lt]
      refine ⟨buf', chunks, ?_, ?_, ?_, ?_⟩
      · simp only [stepFn, hstep, List.length_cons, hDivEq, q]
      · simp only [hlist, List.length_cons, hremLen, hModEq, r]
      · simp only [List.length_cons, hDivEq, hchLen, q]
      · rw [hlist, List.cons_append, hflat]
    · have hmodD : r = d := by
        have hltSucc : r < d + 1 := Nat.mod_lt ws.length (Nat.succ_pos d)
        omega
      have hbufEq : (bufToList buf).length = d := by omega
      obtain ⟨tup, diams, hstep, hlist⟩ := hSpec.2 hbufEq
      have hMult : ws.length + 1 = (q + 1) * (d + 1) := by
        rw [hqr, hmodD]; ring
      have hDivEq : (ws.length + 1) / (d + 1) = q + 1 := by
        rw [hMult, Nat.mul_div_left _ (Nat.succ_pos d)]
      have hModEq : (ws.length + 1) % (d + 1) = 0 := by
        rw [hMult, Nat.mul_mod_left]
      refine ⟨(bufEmptyTyped d A).sem (), tup :: chunks, ?_, ?_, ?_, ?_⟩
      · simp only [stepFn, hstep, consUnitPowTyped_mVal, List.length_cons, hDivEq, q]
      · simp only [bufToList_empty, List.length_nil, List.length_cons, hModEq]
      · simp only [List.length_cons, hchLen, hDivEq, q]
      · simp [hlist, hflat]

/-- Converting `L(tuplePow (d + 1) .unit)` of length `q` into `L(1)` of length `q` by discarding
the unit payload in each cons cell. -/
private def chunksUnitToListTyped (d : ℕ) :
    TypedTerm [] (.arrow (.list (tuplePow (d + 1) .unit)) (.list .unit)) :=
  let Tup := tuplePow (d + 1) .unit
  have hsp3 : Split3By ⟨[false, true], [true]⟩
      ([Ty.diam, Ty.list .unit] : Ctx) [Ty.diam] [] [Ty.list .unit] :=
    ⟨[Ty.list .unit], .keepLeft (.keepRight .nil), .keepRight .nil⟩
  TypedTerm.lam (.list Tup) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list Tup])
      (TypedTerm.var0 (.list Tup) [])
      (TypedTerm.nil .unit [])
      (TypedTerm.weakenSplit (.keepRight (.keepLeft (.keepRight .nil)))
        (TypedTerm.cons hsp3
          (TypedTerm.var0 .diam [])
          (TypedTerm.null [])
          (TypedTerm.var0 (.list .unit) [])))

private theorem chunksUnitToListTyped_sem (d : ℕ) (cs : List (tpSem (tuplePow (d + 1) .unit))) :
    (chunksUnitToListTyped d).sem () cs = List.replicate cs.length () := by
  simp only [chunksUnitToListTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec,
    ctxSemSplit_cons_false, ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_nil]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [listIter_cons, ih]
    simp [List.replicate_succ]

/-- Appending all `j` unit lists in `unitListPow j` onto an accumulator `L(1)`. -/
private def appendUnitPowTyped : ∀ (j : ℕ),
    TypedTerm [] (.arrow (.tensor (unitListPow j) (.list .unit)) (.list .unit))
  | 0 =>
      TypedTerm.lam (.tensor .unit (.list .unit)) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor .unit (.list .unit)])
          (TypedTerm.var0 (.tensor .unit (.list .unit)) [])
          (TypedTerm.dropHead .unit (TypedTerm.var0 (.list .unit) []))
  | j + 1 =>
      let recApp := appendUnitPowTyped j
      let U := unitListPow (j + 1)
      TypedTerm.lam (.tensor U (.list .unit)) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor U (.list .unit)])
          (TypedTerm.var0 (.tensor U (.list .unit)) [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 U [])
            (TypedTerm.app (.keepLeft (.keepRight (.keepRight .nil)))
              (TypedTerm.appClosed (appendTyped .unit) (TypedTerm.var0 (.list .unit) []))
              (TypedTerm.appClosed recApp
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 (unitListPow j) [])
                  (TypedTerm.var0 (.list .unit) [])))))

private theorem appendUnitPowTyped_mVal : ∀ (j q : ℕ) (acc : List Unit),
    (appendUnitPowTyped j).sem () (mVal q j, acc) =
      List.replicate (j * q + acc.length) ()
  | 0, _, acc => by
      simp only [appendUnitPowTyped, TypedTerm.sem_lam, TypedTerm.sem_letp,
        ctxSemSplit_cons_false, ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_dropHead,
        Nat.zero_mul, Nat.zero_add]
      exact unit_list_eq_replicate acc
  | j + 1, q, acc => by
      have ih := appendUnitPowTyped_mVal j q acc
      simp only [appendUnitPowTyped, TypedTerm.sem_lam, TypedTerm.sem_letp,
        ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0,
        TypedTerm.sem_app, TypedTerm.sem_appClosed, TypedTerm.sem_pair, append_sem, mVal_succ]
      change List.replicate q () ++ (appendUnitPowTyped j).sem () (mVal q j, acc) = _
      rw [ih]
      refine unit_list_eq_of_length_eq ?_
      simp only [List.length_append, List.length_replicate]
      ring

/-- Splitting a single `L(1)` of length `n` into `(q_list : L(1), side : L(1) ⊗ unitListPow d)`
where `|q_list| = n / (d + 1)`. -/
private def splitOneUnitListTyped (d : ℕ) :
    TypedTerm [] (.arrow (.list .unit)
      (.tensor (.list .unit) (.tensor (.list .unit) (unitListPow d)))) :=
  let Tup := tuplePow (d + 1) .unit
  let U := unitListPow d
  TypedTerm.lam (.list .unit) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.list .unit])
      (TypedTerm.appClosed (chunkSplitTyped d .unit) (TypedTerm.var0 (.list .unit) []))
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor (.list Tup) U) [])
        (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.appClosed (chunksUnitToListTyped d) (TypedTerm.var0 (.list Tup) []))
          (TypedTerm.pair (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 (.list .unit) [])
            (TypedTerm.var0 U []))))

/-- Recombining `(q_list : L(1), (rem : L(1), m_sub : unitListPow d))` back into `L(1)` of length
`(d + 1) * q + r = n`. -/
private def joinOneUnitListTyped (d : ℕ) :
    TypedTerm [] (.arrow (.tensor (.list .unit) (.tensor (.list .unit) (unitListPow d)))
      (.list .unit)) :=
  let Side := Ty.tensor (.list .unit) (unitListPow d)
  TypedTerm.lam (.tensor (.list .unit) Side) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor (.list .unit) Side])
      (TypedTerm.var0 (.tensor (.list .unit) Side) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 Side [])
        (TypedTerm.app (.keepRight (.keepRight (.keepLeft .nil)))
          (TypedTerm.appClosed (appendTyped .unit) (TypedTerm.var0 (.list .unit) []))
          (TypedTerm.appClosed (appendUnitPowTyped d)
            (TypedTerm.pair (.keepRight (.keepLeft .nil))
              (TypedTerm.var0 (unitListPow d) [])
              (TypedTerm.var0 (.list .unit) [])))))

private theorem split_join_oneUnitList (d n : ℕ) :
    let sp := (splitOneUnitListTyped d).sem () (List.replicate n ())
    sp.1 = List.replicate (n / (d + 1)) () ∧
    (joinOneUnitListTyped d).sem () (List.replicate (n / (d + 1)) (), sp.2) =
      List.replicate n () := by
  have hChunk := chunkSplitTyped_spec d .unit (List.replicate n ())
  simp only [List.length_replicate] at hChunk
  rcases hChunk with ⟨hRemLen, hChLen, hMVal, _⟩
  refine ⟨?_, ?_⟩
  · simp [splitOneUnitListTyped, chunksUnitToListTyped_sem, hChLen]
  · simp only [splitOneUnitListTyped, joinOneUnitListTyped, TypedTerm.sem_lam, TypedTerm.sem_letp,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0,
      TypedTerm.sem_appClosed, TypedTerm.sem_pair, TypedTerm.sem_app, append_sem, hMVal]
    rw [appendUnitPowTyped_mVal, hRemLen]
    refine unit_list_eq_of_length_eq ?_
    simp only [List.length_append, List.length_replicate]
    have hdm := Nat.div_add_mod n (d + 1)
    have hAddMul : n / (d + 1) + d * (n / (d + 1)) = (d + 1) * (n / (d + 1)) := by ring
    omega

/-- Side-diamond carrier holding the remaining `j` side pieces when dividing `unitListPow j` by
`d + 1`. -/
@[reducible, expose] def sidePowTy (d : ℕ) : ℕ → Ty
  | 0 => .unit
  | j + 1 => .tensor (.tensor (.list .unit) (unitListPow d)) (sidePowTy d j)

/-- Componentwise division of `unitListPow j` (`mVal n j`) into `(mVal (n / (d + 1)) j, side)`. -/
def splitUnitPowTyped (d : ℕ) : ∀ (j : ℕ),
    TypedTerm [] (.arrow (unitListPow j) (.tensor (unitListPow j) (sidePowTy d j)))
  | 0 =>
      TypedTerm.lam .unit
        (TypedTerm.pair (SplitBy.allLeft [Ty.unit])
          (TypedTerm.var0 .unit [])
          (TypedTerm.null []))
  | j + 1 =>
      let recSp := splitUnitPowTyped d j
      let U := unitListPow (j + 1)
      let Side1 := Ty.tensor (.list .unit) (unitListPow d)
      TypedTerm.lam U <|
        TypedTerm.letp (SplitBy.allLeft [U])
          (TypedTerm.var0 U [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.appClosed (splitOneUnitListTyped d) (TypedTerm.var0 (.list .unit) []))
            (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed recSp (TypedTerm.var0 (unitListPow j) []))
              (TypedTerm.pair
                (.keepLeft (.keepRight (.keepLeft (.keepRight .nil))))
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 (.list .unit) [])
                  (TypedTerm.var0 (unitListPow j) []))
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 Side1 [])
                  (TypedTerm.var0 (sidePowTy d j) [])))))

/-- Componentwise recombination of `(mVal (n / (d + 1)) j, side)` back into `mVal n j`. -/
def joinUnitPowTyped (d : ℕ) : ∀ (j : ℕ),
    TypedTerm [] (.arrow (.tensor (unitListPow j) (sidePowTy d j)) (unitListPow j))
  | 0 =>
      TypedTerm.lam (.tensor .unit .unit) (TypedTerm.null [Ty.tensor .unit .unit])
  | j + 1 =>
      let recJn := joinUnitPowTyped d j
      let U := unitListPow (j + 1)
      let Side := sidePowTy d (j + 1)
      let Side1 := Ty.tensor (.list .unit) (unitListPow d)
      TypedTerm.lam (.tensor U Side) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor U Side])
          (TypedTerm.var0 (.tensor U Side) [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 U [])
            (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.var0 Side [])
              (TypedTerm.pair
                (.keepLeft (.keepRight (.keepLeft (.keepRight .nil))))
                (TypedTerm.appClosed (joinOneUnitListTyped d)
                  (TypedTerm.pair (.keepRight (.keepLeft .nil))
                    (TypedTerm.var0 (.list .unit) [])
                    (TypedTerm.var0 Side1 [])))
                (TypedTerm.appClosed recJn
                  (TypedTerm.pair (.keepRight (.keepLeft .nil))
                    (TypedTerm.var0 (unitListPow j) [])
                    (TypedTerm.var0 (sidePowTy d j) []))))))

theorem split_join_unitPow (d : ℕ) : ∀ (j n : ℕ),
    let sp := (splitUnitPowTyped d j).sem () (mVal n j)
    sp.1 = mVal (n / (d + 1)) j ∧
    (joinUnitPowTyped d j).sem () (mVal (n / (d + 1)) j, sp.2) = mVal n j
  | 0, _ => ⟨by simp [splitUnitPowTyped, mVal_zero], by simp [joinUnitPowTyped, mVal_zero]⟩
  | j + 1, n => by
      have h1 := split_join_oneUnitList d n
      have hj := split_join_unitPow d j n
      refine ⟨?_, ?_⟩
      · simp only [splitUnitPowTyped, mVal_succ, TypedTerm.sem_lam, TypedTerm.sem_letp,
          ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty, TypedTerm.sem_var0,
          TypedTerm.sem_appClosed, TypedTerm.sem_pair]
        exact Prod.ext h1.1 hj.1
      · simp only [splitUnitPowTyped, joinUnitPowTyped, mVal_succ, TypedTerm.sem_lam,
          TypedTerm.sem_letp, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
          TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_pair]
        exact Prod.ext h1.2 hj.2

/-- Rescaling a `j`-stack `impl` by constant divisor `d + 1` so that parameter `n` delegates to
`impl` at parameter `n / (d +
  1)` while preserving the identical carrier `impl.S` and `impl.empty`. -/
@[reducible, expose] noncomputable def scaleStack (d : ℕ) {j : ℕ} {Elem : Ty}
    (impl : BoundedStackImpl j Elem) : BoundedStackImpl j Elem :=
  let S := impl.S
  let M := unitListPow j
  let Side := sidePowTy d j
  let pushT : TypedTerm [] (pushSig j Elem S) :=
    TypedTerm.lam M <|
      TypedTerm.lam (.tensor Elem S) <|
        TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.appClosed (splitUnitPowTyped d j) (TypedTerm.var0 M []))
          (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
            (TypedTerm.app (.keepLeft (.keepRight .nil))
              (TypedTerm.appClosed impl.pushTyped (TypedTerm.var0 M []))
              (TypedTerm.var0 (.tensor Elem S) []))
            (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed (joinUnitPowTyped d j)
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 Side [])))
              (TypedTerm.var0 (.tensor S (.sum Elem .unit)) [])))
  let popT : TypedTerm [] (popSig j Elem S) :=
    TypedTerm.lam M <|
      TypedTerm.lam S <|
        TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.appClosed (splitUnitPowTyped d j) (TypedTerm.var0 M []))
          (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
            (TypedTerm.app (.keepLeft (.keepRight .nil))
              (TypedTerm.appClosed impl.popTyped (TypedTerm.var0 M []))
              (TypedTerm.var0 S []))
            (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed (joinUnitPowTyped d j)
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 Side [])))
              (TypedTerm.var0 (.tensor S (.sum .unit Elem)) [])))
  BoundedStackImpl.ofTyped impl.emptyTyped pushT popT

/-- If `impl` is a correct `j`-stack with capacity bound `B`, then `scaleStack d impl` is a
correct `j`-stack with capacity bound `fun n => B (n / (d + 1))`, and at every `n` shares the
exact validity predicate and item function of `impl` at `n / (d + 1)`. -/
theorem scaleStack_specAt (d : ℕ) {j : ℕ} {Elem : Ty} {impl : BoundedStackImpl j Elem}
    {Bq : ℕ} (n : ℕ) {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem Elem)}
    (hSpec : impl.SpecAt Bq (n / (d + 1)) Vq Iq) :
    (scaleStack d impl).SpecAt Bq n Vq Iq := by
  have hSJ := split_join_unitPow d j n
  refine
    { empty_valid := by simpa [scaleStack] using hSpec.empty_valid
      empty_items := by simpa [scaleStack] using hSpec.empty_items
      push_full := fun x s hv hlen => by
        have hp := hSpec.push_full x s hv hlen
        simp only [scaleStack, BoundedStackImpl.ofTyped_pushSem, TypedTerm.sem_lam,
          TypedTerm.sem_letp, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
          TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_app, TypedTerm.sem_pair,
          BoundedStackImpl.pushTyped_sem]
        rw [hSJ.1, hp]
        exact Prod.ext hSJ.2 rfl
      push_lt := fun x s hv hlt => by
        obtain ⟨s', hp, hv', hi'⟩ := hSpec.push_lt x s hv hlt
        refine ⟨s', ?_, hv', hi'⟩
        simp only [scaleStack, BoundedStackImpl.ofTyped_pushSem, TypedTerm.sem_lam,
          TypedTerm.sem_letp, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
          TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_app, TypedTerm.sem_pair,
          BoundedStackImpl.pushTyped_sem]
        rw [hSJ.1, hp]
        exact Prod.ext hSJ.2 rfl
      pop_nil := fun s hv hnil => by
        have hp := hSpec.pop_nil s hv hnil
        simp only [scaleStack, BoundedStackImpl.ofTyped_popSem, TypedTerm.sem_lam,
          TypedTerm.sem_letp, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
          TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_app, TypedTerm.sem_pair,
          BoundedStackImpl.popTyped_sem]
        rw [hSJ.1, hp]
        exact Prod.ext hSJ.2 rfl
      pop_cons := fun s x ℓ hv hcons => by
        obtain ⟨s', hp, hv', hi'⟩ := hSpec.pop_cons s x ℓ hv hcons
        refine ⟨s', ?_, hv', hi'⟩
        simp only [scaleStack, BoundedStackImpl.ofTyped_popSem, TypedTerm.sem_lam,
          TypedTerm.sem_letp, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
          TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_app, TypedTerm.sem_pair,
          BoundedStackImpl.popTyped_sem]
        rw [hSJ.1, hp]
        exact Prod.ext hSJ.2 rfl }

theorem scaleStack_isCorrect (d : ℕ) {j : ℕ} {Elem : Ty} {impl : BoundedStackImpl j Elem}
    {B : ℕ → ℕ} (h : impl.IsCorrect B) :
    (scaleStack d impl).IsCorrect (fun n => B (n / (d + 1))) := by
  intro n
  obtain ⟨Vq, Iq, hSpec⟩ := h (n / (d + 1))
  exact ⟨Vq, Iq, scaleStack_specAt d n hSpec⟩

/-- Destructing `L(B)` into `1 + (⋄ ⊗ (B ⊗ L(B)))` via `lrec`. -/
def unconsListTyped (B : Ty) :
    TypedTerm [] (.arrow (.list B) (.sum .unit (.tensor .diam (.tensor B (.list B))))) :=
  let Cell := Ty.tensor .diam (.tensor B (.list B))
  let Out := Ty.sum .unit Cell
  have hsp3 : Split3By ⟨[true, true, false], [false, true]⟩
      ([B, Ty.list B, Ty.diam] : Ctx) [Ty.diam] [B] [Ty.list B] :=
    ⟨[B, Ty.list B],
      .keepRight (.keepRight (.keepLeft .nil)),
      .keepLeft (.keepRight .nil)⟩
  TypedTerm.lam (.list B) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list B])
      (TypedTerm.var0 (.list B) [])
      (TypedTerm.inj1 Cell (TypedTerm.null []))
      (TypedTerm.case (.keepRight (.keepRight (.keepLeft .nil)))
        (TypedTerm.var0 Out [])
        (TypedTerm.dropHead .unit
          (TypedTerm.inj2 .unit
            (TypedTerm.pair (.keepLeft (.keepRight .nil))
              (TypedTerm.var0 .diam [])
              (TypedTerm.pair (SplitBy.allLeft [B])
                (TypedTerm.var0 B [])
                (TypedTerm.nil B [])))))
        (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.var0 Cell [])
          (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 (.tensor B (.list B)) [])
            (TypedTerm.inj2 .unit
              (TypedTerm.pair
                (.keepRight (.keepRight (.keepRight (.keepLeft (.keepRight .nil)))))
                (TypedTerm.var0 .diam [])
                (TypedTerm.pair
                  (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
                  (TypedTerm.var0 B [])
                  (TypedTerm.cons hsp3
                    (TypedTerm.var0 .diam [])
                    (TypedTerm.var0 B [])
                    (TypedTerm.var0 (.list B) []))))))))

theorem unconsListTyped_sem (B : Ty) : ∀ (xs : List (tpSem B)),
    (unconsListTyped B).sem () xs =
      match xs with
      | [] => Sum.inl ()
      | x :: tl => Sum.inr ((), (x, tl))
  | [] => by simp [unconsListTyped]
  | x :: tl => by
      have ih := unconsListTyped_sem B tl
      simp only [unconsListTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_cons_false,
        ctxSemSplit_empty, TypedTerm.sem_var0, listIter_cons] at ih ⊢
      rw [ih]
      cases tl with
      | nil => simp
      | cons y tl' => simp

/-- Popping one diamond from each of the `j` unit lists in `unitListPow j`, sending `mVal (q + 1) j`
to `Sum.inr (diams, mVal q j)`. -/
def popUnitPowTyped : ∀ (j : ℕ),
    TypedTerm [] (.arrow (unitListPow j) (.sum .unit (.tensor (tuplePow j .diam) (unitListPow j))))
  | 0 =>
      TypedTerm.lam .unit
        (TypedTerm.inj2 .unit
          (TypedTerm.pair (SplitBy.allRight [Ty.unit])
            (TypedTerm.null [])
            (TypedTerm.var0 .unit [])))
  | j + 1 =>
      let recPop := popUnitPowTyped j
      let U := unitListPow (j + 1)
      let Cell1 := Ty.tensor .diam (.tensor .unit (.list .unit))
      TypedTerm.lam U <|
        TypedTerm.letp (SplitBy.allLeft [U])
          (TypedTerm.var0 U [])
          (TypedTerm.case (.keepLeft (.keepRight .nil))
            (TypedTerm.appClosed (unconsListTyped .unit) (TypedTerm.var0 (.list .unit) []))
            (TypedTerm.weakenSplit (.keepRight (.keepLeft .nil))
              (TypedTerm.inj1 (.tensor (tuplePow (j + 1) .diam) U)
                (TypedTerm.var0 .unit [])))
            (TypedTerm.letp (.keepLeft (.keepRight .nil))
              (TypedTerm.var0 Cell1 [])
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                (TypedTerm.var0 (.tensor .unit (.list .unit)) [])
                (TypedTerm.dropHead .unit
                  (TypedTerm.case (.keepRight (.keepRight (.keepLeft .nil)))
                    (TypedTerm.appClosed recPop (TypedTerm.var0 (unitListPow j) []))
                    (TypedTerm.weakenSplit (.keepRight (.keepLeft (.keepLeft .nil)))
                      (TypedTerm.inj1 (.tensor (tuplePow (j + 1) .diam) U)
                        (TypedTerm.var0 .unit [])))
                    (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
                      (TypedTerm.var0 (.tensor (tuplePow j .diam) (unitListPow j)) [])
                      (TypedTerm.inj2 .unit
                        (TypedTerm.pair
                          (.keepLeft (.keepRight (.keepRight (.keepLeft .nil))))
                          (TypedTerm.pair (.keepRight (.keepLeft .nil))
                            (TypedTerm.var0 .diam [])
                            (TypedTerm.var0 (tuplePow j .diam) []))
                          (TypedTerm.pair (.keepRight (.keepLeft .nil))
                            (TypedTerm.var0 (.list .unit) [])
                            (TypedTerm.var0 (unitListPow j) []))))))))))

theorem popUnitPowTyped_mVal_succ : ∀ (j q : ℕ),
    ∃ diams : tpSem (tuplePow j .diam),
      (popUnitPowTyped j).sem () (mVal (q + 1) j) = Sum.inr (diams, mVal q j)
  | 0, _ => ⟨(), by simp [popUnitPowTyped, mVal]⟩
  | j + 1, q => by
      obtain ⟨diams, ih⟩ := popUnitPowTyped_mVal_succ j q
      refine ⟨((), diams), ?_⟩
      simp [popUnitPowTyped, mVal_succ, List.replicate_succ, unconsListTyped_sem, ih]

/-- Prepending all `j + 1` elements of `tuplePow (j + 1) B` onto `L(B)` using `1 + j` diamonds. -/
def consTupleTyped : ∀ (j : ℕ) (B : Ty),
    TypedTerm [] (.arrow
      (.tensor (.tensor .diam (tuplePow (j + 1) B)) (.tensor (tuplePow j .diam) (.list B)))
      (.list B))
  | 0, B =>
      let InTy := Ty.tensor (.tensor .diam (tuplePow 1 B)) (.tensor .unit (.list B))
      have hsp3 : Split3By ⟨[true, true, false], [true, false]⟩
          ([Ty.list B, B, Ty.diam] : Ctx) [Ty.diam] [B] [Ty.list B] :=
        ⟨[Ty.list B, B],
          .keepRight (.keepRight (.keepLeft .nil)),
          .keepRight (.keepLeft .nil)⟩
      TypedTerm.lam InTy <|
        TypedTerm.letp (SplitBy.allLeft [InTy])
          (TypedTerm.var0 InTy [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 (.tensor .diam (tuplePow 1 B)) [])
            (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.var0 (tuplePow 1 B) [])
              (TypedTerm.letp (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
                (TypedTerm.var0 (.tensor .unit (.list B)) [])
                (TypedTerm.dropHead .unit
                  (TypedTerm.weakenSplit (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                    (TypedTerm.cons hsp3
                      (TypedTerm.var0 .diam [])
                      (TypedTerm.var0 B [])
                      (TypedTerm.var0 (.list B) [])))))))
  | j + 1, B =>
      let recCons := consTupleTyped j B
      let InTy := Ty.tensor (.tensor .diam (tuplePow (j + 2) B))
        (.tensor (tuplePow (j + 1) .diam) (.list B))
      let RemCtx : Ctx := [Ty.diam, tuplePow j .diam, Ty.list B, B, tuplePow (j + 1) B]
      have hsp3 : Split3By ⟨[true, true, true, true, true, false], [true, true, true, false, true]⟩
          ([Ty.diam, tuplePow j .diam, Ty.list B, B, tuplePow (j + 1) B, Ty.diam] : Ctx)
          [Ty.diam] [B] [Ty.diam, tuplePow j .diam, Ty.list B, tuplePow (j + 1) B] :=
        ⟨RemCtx,
          .keepRight (.keepRight (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))),
          .keepRight (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))⟩
      TypedTerm.lam InTy <|
        TypedTerm.letp (SplitBy.allLeft [InTy])
          (TypedTerm.var0 InTy [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 (.tensor .diam (tuplePow (j + 2) B)) [])
            (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.var0 (tuplePow (j + 2) B) [])
              (TypedTerm.letp (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
                (TypedTerm.var0 (.tensor (tuplePow (j + 1) .diam) (.list B)) [])
                (TypedTerm.letp (.keepLeft (.keepRight (.keepRight (.keepRight (.keepRight .nil)))))
                  (TypedTerm.var0 (tuplePow (j + 1) .diam) [])
                  (TypedTerm.cons hsp3
                    (TypedTerm.var0 .diam [])
                    (TypedTerm.var0 B [])
                    (TypedTerm.appClosed recCons
                      (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepLeft .nil))))
                        (TypedTerm.pair (.keepLeft (.keepRight .nil))
                          (TypedTerm.var0 .diam [])
                          (TypedTerm.var0 (tuplePow (j + 1) B) []))
                        (TypedTerm.pair (.keepLeft (.keepRight .nil))
                          (TypedTerm.var0 (tuplePow j .diam) [])
                          (TypedTerm.var0 (.list B) [])))))))))

theorem consTupleTyped_sem : ∀ (j : ℕ) (B : Ty) (tup : tpSem (tuplePow (j + 1) B))
    (diams : tpSem (tuplePow j .diam)) (acc : List (tpSem B)),
    (consTupleTyped j B).sem () (((), tup), (diams, acc)) = tupleToList tup ++ acc
  | 0, B, (b, ()), (), acc => by
      simp [consTupleTyped, tupleToList]
  | j + 1, B, (b, tup), ((), diams), acc => by
      have ih := consTupleTyped_sem j B tup diams acc
      simp only [consTupleTyped, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_cons,
        TypedTerm.sem_appClosed, TypedTerm.sem_pair, TypedTerm.sem_var0,
        ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
        ctxSemSplit3_mk_simp]
      rw [ih]
      rcases tup with ⟨b₂, tup'⟩
      rfl

/-- Unpacking `(chunks : L(tuplePow (d + 1) B), mVal chunks.length d)` into the flat list
`(chunks.map tupleToList).flatten : L(B)`. -/
def chunkUnpackTyped (d : ℕ) (B : Ty) :
    TypedTerm [] (.arrow (.tensor (.list (tuplePow (d + 1) B)) (unitListPow d)) (.list B)) :=
  let Tup := tuplePow (d + 1) B
  let U := unitListPow d
  let Acc := Ty.tensor U (.list B)
  let stepUnpack : TypedTerm [.diam, Tup, Acc] Acc :=
    TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 Acc [])
      (TypedTerm.case (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
        (TypedTerm.appClosed (popUnitPowTyped d) (TypedTerm.var0 U []))
        (TypedTerm.weakenSplit (.keepLeft (.keepRight (.keepLeft (.keepLeft .nil))))
          (TypedTerm.pair (SplitBy.allRight [Ty.list B])
            (emptyUnitPowTyped d)
            (TypedTerm.var0 (.list B) [])))
        (TypedTerm.letp (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
          (TypedTerm.var0 (.tensor (tuplePow d .diam) U) [])
          (TypedTerm.pair (.keepRight (.keepLeft (.keepRight (.keepRight (.keepRight .nil)))))
            (TypedTerm.var0 U [])
            (TypedTerm.appClosed (consTupleTyped d B)
              (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepLeft .nil))))
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 .diam [])
                  (TypedTerm.var0 Tup []))
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 (tuplePow d .diam) [])
                  (TypedTerm.var0 (.list B) [])))))))
  TypedTerm.lam (.tensor (.list Tup) U) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor (.list Tup) U])
      (TypedTerm.var0 (.tensor (.list Tup) U) [])
      (TypedTerm.letp (SplitBy.allLeft [Ty.list Tup, U])
        (TypedTerm.lrec (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 (.list Tup) [])
          (TypedTerm.pair (SplitBy.allLeft [U])
            (TypedTerm.var0 U [])
            (TypedTerm.nil B []))
          stepUnpack)
        (TypedTerm.dropHead U (TypedTerm.var0 (.list B) [])))

theorem chunkUnpackTyped_spec (d : ℕ) (B : Ty) (chunks : List (tpSem (tuplePow (d + 1) B))) :
    (chunkUnpackTyped d B).sem () (chunks, mVal chunks.length d) =
      (chunks.map tupleToList).flatten := by
  let Tup := tuplePow (d + 1) B
  let U := unitListPow d
  let stepFn : tpSem Tup → tpSem U × List (tpSem B) → tpSem U × List (tpSem B) :=
    fun tup acc =>
      match (popUnitPowTyped d).sem () acc.1 with
      | Sum.inl () => (mVal 0 d, acc.2)
      | Sum.inr (diams, m') => (m', tupleToList tup ++ acc.2)
  have hSemEq :
      (chunkUnpackTyped d B).sem () (chunks, mVal chunks.length d) =
        (listIter chunks (mVal chunks.length d, []) stepFn).2 := by
    simp only [chunkUnpackTyped, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_lrec,
      TypedTerm.sem_pair, TypedTerm.sem_nil, TypedTerm.sem_var0, TypedTerm.sem_dropHead,
      TypedTerm.sem_case, TypedTerm.sem_appClosed, TypedTerm.sem_weakenSplit,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
      emptyUnitPowTyped_sem]
    refine congrArg Prod.snd ?_
    generalize (mVal chunks.length d, ([] : List (tpSem B))) = b₀
    induction chunks with
    | nil => rfl
    | cons c cs ih =>
      simp only [listIter_cons, ih, stepFn]
      cases (popUnitPowTyped d).sem () (listIter cs b₀ stepFn).1 with
      | inl u => cases u; rfl
      | inr p =>
        rcases p with ⟨diams, m'⟩
        exact Prod.ext rfl (consTupleTyped_sem d B c diams _)
  -- Oops, let's prove equality of `listIter cs b₀ ...` for arbitrary `b₀` cleanly below!
  suffices ∀ (cs : List (tpSem Tup)) (k : ℕ), cs.length ≤ k →
      listIter cs (mVal k d, []) stepFn =
        (mVal (k - cs.length) d, (cs.map tupleToList).flatten) by
    rw [hSemEq, (this chunks chunks.length le_rfl)]
  intro cs
  induction cs with
  | nil =>
    intro k _
    simp
  | cons c cs ih =>
    intro k hk
    simp only [List.length_cons] at hk
    have hcsLe : cs.length ≤ k := by omega
    rw [listIter_cons, ih k hcsLe]
    have hSubSucc : k - cs.length = (k - (cs.length + 1)) + 1 := by omega
    rw [hSubSucc]
    obtain ⟨diams, hpop⟩ := popUnitPowTyped_mVal_succ d (k - (cs.length + 1))
    simp [stepFn, hpop]

end LFPL

end Papers.arxiv_2605_12893

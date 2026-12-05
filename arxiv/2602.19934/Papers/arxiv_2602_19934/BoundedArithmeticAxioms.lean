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

public import Papers.arxiv_2602_19934.BoundedArithmetic
import Mathlib.Tactic.FinCases

/-!
# Bounded Arithmetic Axiom Schemes and Theories `S^i_2`, `T^i_2`

This module defines the bounded arithmetic axiom schemes from Section 1 (`preliminaries.tex:34-85`)
over arbitrary languages extending `PVLang 0`: `IND`, `LIND`, `PIND`, `MIN`, `LMIN`, `MAX`, `LMAX`
(plus `lmaxAxiomLiteral_tautology`), `BB`, their `b`-bounded variants, `LLIND`, and Buss theories
`S2 i` and `T2 i`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Bounded arithmetic axiom schemes (`preliminaries.tex:34-85`) -/

section AxiomSchemes

variable {L : FirstOrder.Language.{0, 0}} (e : PVLang 0 →ᴸ L)

/-- Lift a formula `φ : L.BoundedFormula (Fin m) 1` to take extra parameter `x` (`Fin.last m`)
and retain its 1 bound variable. -/
private def addParam1 {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    L.BoundedFormula (Fin (m + 1)) 1 :=
  φ.relabel (fun i : Fin m => (Sum.inl i.castSucc : Fin (m + 1) ⊕ Fin 0))

private theorem realize_addParam1 {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1) (v : Fin (m + 1) → M) (a : M) :
    (addParam1 φ).Realize v ![a] ↔ φ.Realize (v ∘ Fin.castSucc) ![a] := by
  rw [addParam1, BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext i; rfl) ?_)
  ext i; fin_cases i; rfl

/-- Realization of substituting terms into `ψ.toFormula` and relabeling to `BoundedFormula β n`. -/
theorem realize_relabel_id_subst {α β : Type} {k n : ℕ} {M : Type*} [L.Structure M]
    (ψ : L.BoundedFormula α k) (t : α ⊕ Fin k → L.Term (β ⊕ Fin n))
    (v : β → M) (xs : Fin n → M) :
    ((ψ.toFormula.subst t).relabel id).Realize v xs ↔
      ψ.Realize (fun a => (t (Sum.inl a)).realize (Sum.elim v xs))
        (fun i => (t (Sum.inr i)).realize (Sum.elim v xs)) := by
  rw [BoundedFormula.realize_relabel]
  have hcast : xs ∘ Fin.castAdd 0 = xs := by ext i; rfl
  have hnat : (xs ∘ Fin.natAdd n : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [hcast, hnat, BoundedFormula.realize_subst]
  exact BoundedFormula.realize_toFormula ψ _

private theorem realize_substBound1_bf {M : Type*} [L.Structure M] {α : Type}
    (φ : L.BoundedFormula α 1) (t : L.Term α) (v : α → M) :
    BoundedFormula.Realize (substBound1 φ t) v default ↔ φ.Realize v ![t.realize v] :=
  realize_substBound1 φ t v

/-- `IND(φ)` (`preliminaries.tex:37`):
`∀ p̄ x, (φ(p̄, 0) ∧ ∀ n < x, (φ(p̄, n) → φ(p̄, n + 1))) → φ(p̄, x)`. -/
def indAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT0 : L.Term (Fin (m + 1)) := Term.var (Fin.last m)
  let base : L.Formula (Fin (m + 1)) := substBound1 φ' (pvZeroT e)
  let stepBody : L.BoundedFormula (Fin (m + 1)) 1 :=
    φ' ⟹ (φ'.toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
      (fun _ => pvSuccT e (Term.var (Sum.inr 0))))).relabel id
  let step : L.Formula (Fin (m + 1)) := bdAllLt e xT stepBody
  let concl : L.Formula (Fin (m + 1)) := substBound1 φ' xT0
  closeAllFin ((base ⊓ step) ⟹ concl)

private theorem fin_snoc_default {M : Type*} (n : M) :
    Fin.snoc (default : Fin 0 → M) n = ![n] := by
  ext i; fin_cases i; rfl

private theorem fin_snoc_comp_castSucc {M : Type*} {m : ℕ} (p : Fin m → M) (x : M) :
    Fin.snoc p x ∘ Fin.castSucc = p := by
  ext i; simp

theorem realize_indAxiom {M : Type*} [L.Structure M] {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ indAxiom e φ ↔
      ∀ (p : Fin m → M) (x : M),
        (φ.Realize p ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] ∧
          ∀ n : M,
            (Structure.RelMap (e.onRelation PVRel.le) ![n, x] ∧ n ≠ x) →
            φ.Realize p ![n] →
            φ.Realize p ![Structure.funMap (e.onFunction (pvSucc 0)) ![n] ]) →
        φ.Realize p ![x] := by
  rw [indAxiom, realize_closeAllFin]
  have hsucc : ∀ (v : Fin (m + 1) → M) (n : M),
      (((addParam1 φ).toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
        (fun _ => pvSuccT e (Term.var (Sum.inr 0))))).relabel id).Realize v ![n] ↔
      φ.Realize (v ∘ Fin.castSucc) ![Structure.funMap (e.onFunction (pvSucc 0)) ![n] ] := by
    intro v n
    rw [realize_relabel_id_subst]
    refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize (addParam1 φ)) (by ext i; rfl) (by
      ext i; fin_cases i
      dsimp only [Sum.elim_inr, Matrix.cons_val_fin_one]
      rw [realize_pvSuccT]; simp [Term.realize]))).trans (realize_addParam1 φ v _)
  constructor
  · intro h p x hpre
    have hv := h (Fin.snoc p x)
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_substBound1_bf, realize_bdAllLt, realize_pvZeroT, hsucc, fin_snoc_default,
      realize_addParam1, fin_snoc_comp_castSucc, Term.realize, Sum.elim_inl, Fin.snoc_last] at hv
    exact hv hpre
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_substBound1_bf, realize_bdAllLt, realize_pvZeroT, hsucc, fin_snoc_default,
      realize_addParam1, Term.realize, Sum.elim_inl]
    exact h (v ∘ Fin.castSucc) (v (Fin.last m))

/-- `LIND(φ, b)` (`preliminaries.tex:81`):
`∀ p̄ x, (φ(p̄, 0) ∧ ∀ n < b(|x|), (φ(p̄, n) → φ(p̄, n + 1))) → φ(p̄, b(|x|))`. -/
def lindBAxiom (b : PVFunc 0 1) {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let bxT : L.Term (Fin (m + 1) ⊕ Fin 0) :=
    pvFuncT e b ![pvBitLenT e (Term.var (Sum.inl (Fin.last m)))]
  let bxT0 : L.Term (Fin (m + 1)) := pvFuncT e b ![pvBitLenT e (Term.var (Fin.last m))]
  let base : L.Formula (Fin (m + 1)) := substBound1 φ' (pvZeroT e)
  let stepBody : L.BoundedFormula (Fin (m + 1)) 1 :=
    φ' ⟹ (φ'.toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
      (fun _ => pvSuccT e (Term.var (Sum.inr 0))))).relabel id
  let step : L.Formula (Fin (m + 1)) := bdAllLt e bxT stepBody
  let concl : L.Formula (Fin (m + 1)) := substBound1 φ' bxT0
  closeAllFin ((base ⊓ step) ⟹ concl)

theorem realize_lindBAxiom (b : PVFunc 0 1) {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ lindBAxiom e b φ ↔
      ∀ (p : Fin m → M) (x : M),
        let bx := Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]
        (φ.Realize p ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] ∧
          ∀ n : M,
            (Structure.RelMap (e.onRelation PVRel.le) ![n, bx] ∧ n ≠ bx) →
            φ.Realize p ![n] →
            φ.Realize p ![Structure.funMap (e.onFunction (pvSucc 0)) ![n] ]) →
        φ.Realize p ![bx] := by
  rw [lindBAxiom, realize_closeAllFin]
  have hsucc : ∀ (v : Fin (m + 1) → M) (n : M),
      (((addParam1 φ).toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
        (fun _ => pvSuccT e (Term.var (Sum.inr 0))))).relabel id).Realize v ![n] ↔
      φ.Realize (v ∘ Fin.castSucc) ![Structure.funMap (e.onFunction (pvSucc 0)) ![n] ] := by
    intro v n
    rw [realize_relabel_id_subst]
    refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize (addParam1 φ)) (by ext i; rfl) (by
      ext i; fin_cases i
      dsimp only [Sum.elim_inr, Matrix.cons_val_fin_one]
      rw [realize_pvSuccT]; simp [Term.realize]))).trans (realize_addParam1 φ v _)
  constructor
  · intro h p x
    dsimp only
    intro hpre
    have hv := h (Fin.snoc p x)
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_substBound1_bf, realize_bdAllLt, realize_pvZeroT, realize_pvBitLenT, realize_pvFuncT1,
      hsucc, fin_snoc_default, realize_addParam1, fin_snoc_comp_castSucc, Term.realize,
        Sum.elim_inl, Fin.snoc_last] at hv
    exact hv hpre
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_substBound1_bf, realize_bdAllLt, realize_pvZeroT, realize_pvBitLenT, realize_pvFuncT1,
      hsucc, fin_snoc_default, realize_addParam1, Term.realize, Sum.elim_inl]
    exact h (v ∘ Fin.castSucc) (v (Fin.last m))

/-- Identity unary `PV_1` function symbol `x ↦ x`. -/
def pvIdFn (i : ℕ) : PVFunc i 1 := pvUnary id ComputableInPolyTime.id'

theorem pvIdFn_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvIdFn i).fn v = v 0 := by
  rw [pvIdFn, pvUnary_fn]; rfl

/-- `LIND(φ)` (`preliminaries.tex:38`): `LIND(φ, id)`. -/
@[expose]
def lindAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  lindBAxiom e (pvIdFn 0) φ

/-- `LLIND(φ)`: `LIND(φ, |·|)`. -/
@[expose]
def llindAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  lindBAxiom e (pvBitLen 0) φ

/-- `PIND(φ)` (`preliminaries.tex:39`):
`∀ p̄ x, (φ(p̄, 0) ∧ ∀ n ≤ x, (φ(p̄, ⌊n/2⌋) → φ(p̄, n))) → φ(p̄, x)`. -/
def pindAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT0 : L.Term (Fin (m + 1)) := Term.var (Fin.last m)
  let base : L.Formula (Fin (m + 1)) := substBound1 φ' (pvZeroT e)
  let halfPhi : L.BoundedFormula (Fin (m + 1)) 1 :=
    (φ'.toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
      (fun _ => pvHalfT e (Term.var (Sum.inr 0))))).relabel id
  let step : L.Formula (Fin (m + 1)) := bdAll e xT (halfPhi ⟹ φ')
  let concl : L.Formula (Fin (m + 1)) := substBound1 φ' xT0
  closeAllFin ((base ⊓ step) ⟹ concl)

theorem realize_pindAxiom {M : Type*} [L.Structure M] {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ pindAxiom e φ ↔
      ∀ (p : Fin m → M) (x : M),
        (φ.Realize p ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] ∧
          ∀ n : M, Structure.RelMap (e.onRelation PVRel.le) ![n, x] →
            φ.Realize p ![Structure.funMap (e.onFunction (pvHalf 0)) ![n] ] →
            φ.Realize p ![n]) →
        φ.Realize p ![x] := by
  rw [pindAxiom, realize_closeAllFin]
  have hhalf : ∀ (v : Fin (m + 1) → M) (n : M),
      (((addParam1 φ).toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
        (fun _ => pvHalfT e (Term.var (Sum.inr 0))))).relabel id).Realize v ![n] ↔
      φ.Realize (v ∘ Fin.castSucc) ![Structure.funMap (e.onFunction (pvHalf 0)) ![n] ] := by
    intro v n
    rw [realize_relabel_id_subst]
    refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize (addParam1 φ)) (by ext i; rfl) (by
      ext i; fin_cases i
      dsimp only [Sum.elim_inr, Matrix.cons_val_fin_one]
      rw [realize_pvHalfT]; simp [Term.realize]))).trans (realize_addParam1 φ v _)
  constructor
  · intro h p x hpre
    have hv := h (Fin.snoc p x)
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_substBound1_bf, realize_bdAll, realize_pvZeroT, hhalf, fin_snoc_default,
      realize_addParam1, fin_snoc_comp_castSucc, Term.realize, Sum.elim_inl, Fin.snoc_last] at hv
    exact hv hpre
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_substBound1_bf, realize_bdAll, realize_pvZeroT, hhalf, fin_snoc_default,
      realize_addParam1, Term.realize, Sum.elim_inl]
    exact h (v ∘ Fin.castSucc) (v (Fin.last m))

/-- Helper to evaluate `addParam1 φ` at variable `Fin.last 1` (the `m` bound variable in a
2-bound-variable formula). -/
private def phiAtVar1 {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    L.BoundedFormula (Fin (m + 1)) 2 :=
  ((addParam1 φ).toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl i))
    (fun _ => Term.var (Sum.inr (Fin.last 1))))).relabel id

private theorem realize_phiAtVar1 {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1) (v : Fin (m + 1) → M) (xs : Fin 1 → M) (k : M) :
    (phiAtVar1 φ).Realize v (Fin.snoc xs k) ↔ φ.Realize (v ∘ Fin.castSucc) ![k] := by
  rw [phiAtVar1, realize_relabel_id_subst]
  refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize (addParam1 φ)) (by ext i; rfl) (by
    ext i; fin_cases i
    dsimp only [Sum.elim_inr, Term.realize, Matrix.cons_val_fin_one]
    exact Fin.snoc_last (α := fun _ => M) k xs))).trans (realize_addParam1 φ v k)

/-- `MIN(φ)` (`preliminaries.tex:40`):
`∀ p̄ x, φ(p̄, x) → ∃ n ≤ x, φ(p̄, n) ∧ ∀ m < n, ¬φ(p̄, m)`. -/
def minAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT0 : L.Term (Fin (m + 1)) := Term.var (Fin.last m)
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' xT0
  let noSmaller : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAllLt e (Term.var (Sum.inr 0)) (∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e xT (φ' ⊓ noSmaller)
  closeAllFin (prem ⟹ concl)

theorem realize_minAxiom {M : Type*} [L.Structure M] {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ minAxiom e φ ↔
      ∀ (p : Fin m → M) (x : M), φ.Realize p ![x] →
        ∃ n : M, Structure.RelMap (e.onRelation PVRel.le) ![n, x] ∧
          φ.Realize p ![n] ∧
          ∀ k : M, (Structure.RelMap (e.onRelation PVRel.le) ![k, n] ∧ k ≠ n) →
            ¬φ.Realize p ![k] := by
  rw [minAxiom, realize_closeAllFin]
  constructor
  · intro h p x hpx
    have hv := h (Fin.snoc p x)
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
      BoundedFormula.realize_inf, realize_bdAllLt, BoundedFormula.realize_not, realize_phiAtVar1,
      fin_snoc_default, realize_addParam1, fin_snoc_comp_castSucc, Term.realize, Sum.elim_inl,
        Sum.elim_inr,
      Fin.snoc_last, Matrix.cons_val_fin_one] at hv
    exact hv hpx
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
      BoundedFormula.realize_inf, realize_bdAllLt, BoundedFormula.realize_not, realize_phiAtVar1,
      fin_snoc_default, realize_addParam1, Term.realize, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_fin_one]
    exact h (v ∘ Fin.castSucc) (v (Fin.last m))

/-- `MAX(φ)` (`preliminaries.tex:42`):
`∀ p̄ x, φ(p̄, 0) → ∃ n ≤ x, φ(p̄, n) ∧ ∀ m ≤ x, n < m → ¬φ(p̄, m)`. -/
def maxAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT1 : L.Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' (pvZeroT e)
  let noLarger : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAll e xT1 (pvLt e (Term.var (Sum.inr 0)) (Term.var (Sum.inr (Fin.last 1))) ⟹
      ∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e xT (φ' ⊓ noLarger)
  closeAllFin (prem ⟹ concl)

private theorem fin_snoc_one_zero {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) ![a] b 0 = a := rfl

private theorem realize_extremum_core {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1)
    (t0 : L.Term (Fin (m + 1))) (bT : L.Term (Fin (m + 1) ⊕ Fin 0))
    (bT1 : L.Term (Fin (m + 1) ⊕ Fin 1))
    (cmp : L.BoundedFormula (Fin (m + 1)) 2) :
    M ⊨ closeAllFin (substBound1 (addParam1 φ) t0 ⟹
      bdEx e bT (addParam1 φ ⊓ bdAll e bT1 (cmp ⟹ ∼(phiAtVar1 φ)))) ↔
      ∀ (p : Fin m → M) (x : M),
        φ.Realize p ![t0.realize (Fin.snoc p x)] →
        ∃ n : M, Structure.RelMap (e.onRelation PVRel.le)
            ![n, bT.realize (Sum.elim (Fin.snoc p x) default)] ∧
          φ.Realize p ![n] ∧
          ∀ k : M, Structure.RelMap (e.onRelation PVRel.le)
              ![k, bT1.realize (Sum.elim (Fin.snoc p x) ![n])] →
            cmp.Realize (Fin.snoc p x) (Fin.snoc ![n] k) → ¬φ.Realize p ![k] := by
  rw [realize_closeAllFin]
  constructor
  · intro h p x hp0
    have hv := h (Fin.snoc p x)
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
      BoundedFormula.realize_inf, realize_bdAll, BoundedFormula.realize_not, realize_phiAtVar1,
      fin_snoc_default, realize_addParam1, fin_snoc_comp_castSucc] at hv
    exact hv hp0
  · intro h v
    have hEq : Fin.snoc (v ∘ Fin.castSucc) (v (Fin.last m)) = v := Fin.snoc_init_self v
    have hv := h (v ∘ Fin.castSucc) (v (Fin.last m))
    rw [hEq] at hv
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
      BoundedFormula.realize_inf, realize_bdAll, BoundedFormula.realize_not, realize_phiAtVar1,
      fin_snoc_default, realize_addParam1]
    exact hv

theorem realize_maxAxiom {M : Type*} [L.Structure M] {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ maxAxiom e φ ↔
      ∀ (p : Fin m → M) (x : M),
        φ.Realize p ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] →
        ∃ n : M, Structure.RelMap (e.onRelation PVRel.le) ![n, x] ∧
          φ.Realize p ![n] ∧
          ∀ k : M, Structure.RelMap (e.onRelation PVRel.le) ![k, x] →
            (Structure.RelMap (e.onRelation PVRel.le) ![n, k] ∧ n ≠ k) → ¬φ.Realize p ![k] := by
  rw [maxAxiom, realize_extremum_core]
  simp only [realize_pvZeroT, realize_pvLt, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, fin_snoc_one_zero]

/-- `LMIN(φ)` (`preliminaries.tex:41`):
`∀ p̄ x, φ(p̄, x) → ∃ n ≤ x, φ(p̄, n) ∧ ∀ m ≤ x, |m| < |n| → ¬φ(p̄, m)`. -/
def lminAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT1 : L.Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
  let xT0 : L.Term (Fin (m + 1)) := Term.var (Fin.last m)
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' xT0
  let noShorter : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAll e xT1
      (pvLt e (pvBitLenT e (Term.var (Sum.inr (Fin.last 1))))
        (pvBitLenT e (Term.var (Sum.inr 0))) ⟹ ∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e xT (φ' ⊓ noShorter)
  closeAllFin (prem ⟹ concl)

theorem realize_lminAxiom {M : Type*} [L.Structure M] {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ lminAxiom e φ ↔
      ∀ (p : Fin m → M) (x : M), φ.Realize p ![x] →
        ∃ n : M, Structure.RelMap (e.onRelation PVRel.le) ![n, x] ∧
          φ.Realize p ![n] ∧
          ∀ k : M, Structure.RelMap (e.onRelation PVRel.le) ![k, x] →
            (Structure.RelMap (e.onRelation PVRel.le)
                ![Structure.funMap (e.onFunction (pvBitLen 0)) ![k],
                  Structure.funMap (e.onFunction (pvBitLen 0)) ![n] ] ∧
              Structure.funMap (e.onFunction (pvBitLen 0)) ![k] ≠
                Structure.funMap (e.onFunction (pvBitLen 0)) ![n]) →
            ¬φ.Realize p ![k] := by
  rw [lminAxiom, realize_extremum_core]
  simp only [realize_pvLt, realize_pvBitLenT, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, fin_snoc_one_zero]

/-- Repaired `LMAX(φ)` (`preliminaries.tex:43` with premise `φ(0)` instead of the tautological
`φ(x)`): `∀ p̄ x, φ(p̄, 0) → ∃ n ≤ x, φ(p̄, n) ∧ ∀ m ≤ x, |n| < |m| → ¬φ(p̄, m)`. -/
def lmaxAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT1 : L.Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' (pvZeroT e)
  let noLonger : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAll e xT1
      (pvLt e (pvBitLenT e (Term.var (Sum.inr 0)))
        (pvBitLenT e (Term.var (Sum.inr (Fin.last 1)))) ⟹ ∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e xT (φ' ⊓ noLonger)
  closeAllFin (prem ⟹ concl)

theorem realize_lmaxAxiom {M : Type*} [L.Structure M] {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ lmaxAxiom e φ ↔
      ∀ (p : Fin m → M) (x : M),
        φ.Realize p ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] →
        ∃ n : M, Structure.RelMap (e.onRelation PVRel.le) ![n, x] ∧
          φ.Realize p ![n] ∧
          ∀ k : M, Structure.RelMap (e.onRelation PVRel.le) ![k, x] →
            (Structure.RelMap (e.onRelation PVRel.le)
                ![Structure.funMap (e.onFunction (pvBitLen 0)) ![n],
                  Structure.funMap (e.onFunction (pvBitLen 0)) ![k] ] ∧
              Structure.funMap (e.onFunction (pvBitLen 0)) ![n] ≠
                Structure.funMap (e.onFunction (pvBitLen 0)) ![k]) →
            ¬φ.Realize p ![k] := by
  rw [lmaxAxiom, realize_extremum_core]
  simp only [realize_pvZeroT, realize_pvLt, realize_pvBitLenT, Term.realize, Sum.elim_inl,
    Sum.elim_inr, Fin.snoc_last, fin_snoc_one_zero]

/-- Literal `LMAX(φ)` as printed in `preliminaries.tex:43` (with premise `φ(x)` instead of `φ(0)`),
which is vacuously satisfied by taking `n = x` in every model of `PV_1`. -/
def lmaxAxiomLiteral {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let xT : L.Term (Fin (m + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m))
  let xT1 : L.Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
  let xT0 : L.Term (Fin (m + 1)) := Term.var (Fin.last m)
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' xT0
  let noLonger : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAll e xT1
      (pvLt e (pvBitLenT e (Term.var (Sum.inr 0)))
        (pvBitLenT e (Term.var (Sum.inr (Fin.last 1)))) ⟹ ∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e xT (φ' ⊓ noLonger)
  closeAllFin (prem ⟹ concl)

/-- **Disproof / tautology witness for `preliminaries.tex:43`**: The literal `LMAX(φ)` with
premise `φ(x)` is a theorem of `PV_1` for *every* formula `φ` (witnessed by `n = x`), so it
cannot be equivalent to `LIND(Σ^b_i)` without changing the premise to `φ(0)`. -/
theorem lmaxAxiomLiteral_tautology {m : ℕ} (φ : (PVLang 0).BoundedFormula (Fin m) 1) :
    TPV 0 ⊨ᵇ lmaxAxiomLiteral pvId φ := by
  rw [Theory.models_sentence_iff]
  intro M
  have hM : M ⊨ pvId.onTheory (TPV 0) := (LHom.onTheory_model pvId (TPV 0)).mpr M.is_model
  have hnatF : ∀ {k} (f : PVFunc 0 k) (u : Fin k → ℕ),
      @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) u = f.fn u :=
    fun f u => pvNatStructure_funMap f u
  have hnatR : ∀ (u : Fin 2 → ℕ),
      @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) u =
        (u 0 ≤ u 1) := fun u => propext (pvNatStructure_relMap_le u)
  rw [lmaxAxiomLiteral, realize_closeAllFin]
  intro v
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
    BoundedFormula.realize_inf, realize_bdAll, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_not, realize_phiAtVar1, fin_snoc_default, realize_addParam1,
    realize_pvBitLenT, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
  intro hpx
  have hrefl := (pvId.realize_onFormula (M := M) _).mp (tpv_fact pvId hM
    (pvLe pvId (Term.var (Sum.inl 0)) (Term.var (Sum.inl 0)))
    (BoundedFormula.IsAtomic.rel _ _).isQF
    (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      rw [Formula.Realize, realize_pvLe, hnatR]; exact le_refl (w 0)) ![v (Fin.last m)])
  rw [Formula.Realize, realize_pvLe] at hrefl
  refine ⟨v (Fin.last m), hrefl, hpx, fun k hk ⟨hle_len, hne_len⟩ _ => ?_⟩
  have hsnoc0 : Fin.snoc (α := fun _ => M) ![v (Fin.last m)] k 0 = v (Fin.last m) := by
    simp [Fin.snoc]
  rw [hsnoc0] at hle_len hne_len
  have hmono := (pvId.realize_onFormula (M := M) _).mp (tpv_fact pvId hM
    (pvLe pvId (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⟹
      pvLe pvId (pvBitLenT pvId (Term.var (Sum.inl 0)))
        (pvBitLenT pvId (Term.var (Sum.inl 1))))
    ((BoundedFormula.IsAtomic.rel _ _).isQF.imp (BoundedFormula.IsAtomic.rel _ _).isQF)
    (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvBitLenT,
        hnatF, hnatR, pvBitLen_fn, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact fun h => Nat.size_le_size h) ![k, v (Fin.last m)])
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvBitLenT,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one] at hmono
  have hkl : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![k],
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![v (Fin.last m)] ] :=
    hmono hk
  have hanti := (pvId.realize_onFormula (M := M) _).mp (tpv_fact pvId hM
    ((pvLe pvId (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⊓
      pvLe pvId (Term.var (Sum.inl 1)) (Term.var (Sum.inl 0))) ⟹
      (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)))
    (((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).imp
      (BoundedFormula.IsAtomic.equal _ _).isQF)
    (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, BoundedFormula.realize_bdEqual, hnatR, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact fun ⟨h1, h2⟩ => Nat.le_antisymm h1 h2)
    ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![v (Fin.last m)],
      Structure.funMap (pvId.onFunction (pvBitLen 0)) ![k] ])
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pvLe, BoundedFormula.realize_bdEqual, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hanti
  exact hne_len (hanti ⟨hle_len, hkl⟩)

/-- `b`-bounded `LMIN(φ, b)`:
`∀ p̄ x, φ(p̄, b(|x|)) → ∃ t ≤ b(|x|), φ(p̄, t) ∧ ∀ u < t, ¬φ(p̄, u)`. -/
def lminBAxiom (b : PVFunc 0 1) {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let bxT : L.Term (Fin (m + 1) ⊕ Fin 0) :=
    pvFuncT e b ![pvBitLenT e (Term.var (Sum.inl (Fin.last m)))]
  let bxT0 : L.Term (Fin (m + 1)) := pvFuncT e b ![pvBitLenT e (Term.var (Fin.last m))]
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' bxT0
  let noSmaller : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAllLt e (Term.var (Sum.inr 0)) (∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e bxT (φ' ⊓ noSmaller)
  closeAllFin (prem ⟹ concl)

theorem realize_lminBAxiom (b : PVFunc 0 1) {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ lminBAxiom e b φ ↔
      ∀ (p : Fin m → M) (x : M),
        let bx := Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]
        φ.Realize p ![bx] →
        ∃ t : M, Structure.RelMap (e.onRelation PVRel.le) ![t, bx] ∧
          φ.Realize p ![t] ∧
          ∀ u : M, (Structure.RelMap (e.onRelation PVRel.le) ![u, t] ∧ u ≠ t) →
            ¬φ.Realize p ![u] := by
  rw [lminBAxiom, realize_closeAllFin]
  constructor
  · intro h p x
    dsimp only
    intro hpx
    have hv := h (Fin.snoc p x)
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
      BoundedFormula.realize_inf, realize_bdAllLt, BoundedFormula.realize_not, realize_phiAtVar1,
      fin_snoc_default, realize_addParam1, fin_snoc_comp_castSucc, realize_pvBitLenT,
        realize_pvFuncT1, Term.realize, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_fin_one] at hv
    exact hv hpx
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_substBound1_bf, realize_bdEx,
      BoundedFormula.realize_inf, realize_bdAllLt, BoundedFormula.realize_not, realize_phiAtVar1,
      fin_snoc_default, realize_addParam1, realize_pvBitLenT, realize_pvFuncT1, Term.realize,
        Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_fin_one]
    exact h (v ∘ Fin.castSucc) (v (Fin.last m))

/-- `b`-bounded `LMAX(φ, b)` (`separations.tex:28`):
`∀ p̄ x, φ(p̄, 0) → ∃ t ≤ b(|x|), φ(p̄, t) ∧ ∀ u ≤ b(|x|), t < u → ¬φ(p̄, u)`. -/
def lmaxBAxiom (b : PVFunc 0 1) {m : ℕ} (φ : L.BoundedFormula (Fin m) 1) : L.Sentence :=
  let φ' := addParam1 φ
  let bxT : L.Term (Fin (m + 1) ⊕ Fin 0) :=
    pvFuncT e b ![pvBitLenT e (Term.var (Sum.inl (Fin.last m)))]
  let bxT1 : L.Term (Fin (m + 1) ⊕ Fin 1) :=
    pvFuncT e b ![pvBitLenT e (Term.var (Sum.inl (Fin.last m)))]
  let prem : L.Formula (Fin (m + 1)) := substBound1 φ' (pvZeroT e)
  let noLarger : L.BoundedFormula (Fin (m + 1)) 1 :=
    bdAll e bxT1 (pvLt e (Term.var (Sum.inr 0)) (Term.var (Sum.inr (Fin.last 1))) ⟹
      ∼(phiAtVar1 φ))
  let concl : L.Formula (Fin (m + 1)) := bdEx e bxT (φ' ⊓ noLarger)
  closeAllFin (prem ⟹ concl)

theorem realize_lmaxBAxiom (b : PVFunc 0 1) {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1) :
    M ⊨ lmaxBAxiom e b φ ↔
      ∀ (p : Fin m → M) (x : M),
        let bx := Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]
        φ.Realize p ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] →
        ∃ t : M, Structure.RelMap (e.onRelation PVRel.le) ![t, bx] ∧
          φ.Realize p ![t] ∧
          ∀ u : M, Structure.RelMap (e.onRelation PVRel.le) ![u, bx] →
            (Structure.RelMap (e.onRelation PVRel.le) ![t, u] ∧ t ≠ u) → ¬φ.Realize p ![u] := by
  rw [lmaxBAxiom, realize_extremum_core]
  simp only [realize_pvZeroT, realize_pvLt, realize_pvBitLenT, realize_pvFuncT1, Term.realize,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, fin_snoc_one_zero]

/-- `BB(φ, b)` (`preliminaries.tex:84`):
`∀ p̄ x t, (∀ j ≤ b(|x|), ∃ y ≤ t, φ(p̄, j, y)) → ∃ w, ∀ j ≤ b(|x|), φ(p̄, j, (w)_j)`. -/
def bbBAxiom (b : PVFunc 0 1) {m : ℕ} (φ : L.BoundedFormula (Fin m) 2) : L.Sentence :=
  -- Parameters in `Fin (m + 2)`: `0..m-1` are `p̄`, `m` is `x`, `m+1` is `t`.
  let xIdx : Fin (m + 2) := Fin.castSucc (Fin.last m)
  let tIdx : Fin (m + 2) := Fin.last (m + 1)
  let bxT0 : L.Term (Fin (m + 2) ⊕ Fin 0) := pvFuncT e b ![pvBitLenT e (Term.var (Sum.inl xIdx))]
  let bxT1 : L.Term (Fin (m + 2) ⊕ Fin 1) := pvFuncT e b ![pvBitLenT e (Term.var (Sum.inl xIdx))]
  let tT1 : L.Term (Fin (m + 2) ⊕ Fin 1) := Term.var (Sum.inl tIdx)
  let φPrem : L.BoundedFormula (Fin (m + 2)) 2 :=
    φ.relabel (fun i : Fin m => (Sum.inl i.castSucc.castSucc : Fin (m + 2) ⊕ Fin 0))
  let prem : L.Formula (Fin (m + 2)) := bdAll e bxT0 (bdEx e tT1 φPrem)
  let φConcl : L.BoundedFormula (Fin (m + 2)) 2 :=
    (φ.toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl (Fin.castSucc (Fin.castSucc i))))
      ![Term.var (Sum.inr (Fin.last 1)),
        pvSeqGetT e (Term.var (Sum.inr 0)) (Term.var (Sum.inr (Fin.last 1)))])).relabel id
  let concl : L.Formula (Fin (m + 2)) := (bdAll e bxT1 φConcl).ex
  closeAllFin (prem ⟹ concl)

theorem realize_bbBAxiom (b : PVFunc 0 1) {M : Type*} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 2) :
    M ⊨ bbBAxiom e b φ ↔
      ∀ (p : Fin m → M) (x t : M),
        let bx := Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]
        (∀ j : M, Structure.RelMap (e.onRelation PVRel.le) ![j, bx] →
          ∃ y : M, Structure.RelMap (e.onRelation PVRel.le) ![y, t] ∧ φ.Realize p ![j, y]) →
        ∃ w : M, ∀ j : M, Structure.RelMap (e.onRelation PVRel.le) ![j, bx] →
          φ.Realize p ![j, Structure.funMap (e.onFunction (pvSeqGet 0)) ![w, j] ] := by
  rw [bbBAxiom, realize_closeAllFin]
  have hpremR : ∀ (v : Fin (m + 2) → M) (j y : M),
      (φ.relabel (fun i : Fin m => (Sum.inl i.castSucc.castSucc : Fin (m + 2) ⊕ Fin 0))).Realize
        v (Fin.snoc (Fin.snoc default j) y) ↔
      φ.Realize (v ∘ Fin.castSucc ∘ Fin.castSucc) ![j, y] := by
    intro v j y
    rw [BoundedFormula.realize_relabel]
    exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext i; rfl) (by
      ext k; fin_cases k <;> rfl))
  have hconcl : ∀ (v : Fin (m + 2) → M) (w j : M),
      ((φ.toFormula.subst (Sum.elim (fun i => Term.var (Sum.inl (Fin.castSucc (Fin.castSucc i))))
        ![Term.var (Sum.inr (Fin.last 1)),
          pvSeqGetT e (Term.var (Sum.inr 0))
            (Term.var (Sum.inr (Fin.last 1)))])).relabel id).Realize
        v (Fin.snoc (Fin.snoc default w) j) ↔
      φ.Realize (v ∘ Fin.castSucc ∘ Fin.castSucc)
        ![j, Structure.funMap (e.onFunction (pvSeqGet 0)) ![w, j] ] := by
    intro v w j
    rw [realize_relabel_id_subst]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext i; rfl) (by
      ext k; fin_cases k
      · simp only [Fin.zero_eta, Sum.elim_inr, Matrix.cons_val_zero, Term.realize]
        exact Fin.snoc_last (α := fun _ => M) j _
      · simp only [Fin.mk_one, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          realize_pvSeqGetT, Term.realize]
        congr 1))
  constructor
  · intro h p x t
    dsimp only
    intro hprem
    let v : Fin (m + 2) → M := Fin.snoc (Fin.snoc p x) t
    have hv := h v
    have hpv : v ∘ Fin.castSucc ∘ Fin.castSucc = p := by ext i; simp [v]
    have hxv : v (Fin.castSucc (Fin.last m)) = x := by simp [v]
    have htv : v (Fin.last (m + 1)) = t := by simp [v]
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_bdAll, realize_bdEx,
      BoundedFormula.realize_ex, hpremR, hconcl, hpv, realize_pvBitLenT, realize_pvFuncT1,
        Term.realize,
      Sum.elim_inl, hxv, htv] at hv
    exact hv hprem
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_bdAll, realize_bdEx,
      BoundedFormula.realize_ex, hpremR, hconcl, realize_pvBitLenT, realize_pvFuncT1, Term.realize,
      Sum.elim_inl]
    exact h (v ∘ Fin.castSucc ∘ Fin.castSucc)
      (v (Fin.castSucc (Fin.last m))) (v (Fin.last (m + 1)))

/-- `BB(φ)` (`preliminaries.tex:44`): `BB(φ, id)`. -/
@[expose]
def bbAxiom {m : ℕ} (φ : L.BoundedFormula (Fin m) 2) : L.Sentence :=
  bbBAxiom e (pvIdFn 0) φ

/-- Induction scheme `IND(Γ)` for a formula class `Γ`. -/
@[expose]
def indScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = indAxiom e φ}

/-- `b`-bounded length induction scheme `LIND(Γ, b)` for a formula class `Γ`. -/
@[expose]
def lindBScheme (b : PVFunc 0 1)
    (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = lindBAxiom e b φ}

/-- Length induction scheme `LIND(Γ)` (`LIND(Γ, |x|)`) for a formula class `Γ`. -/
@[expose]
def lindScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  lindBScheme e (pvIdFn 0) Γ

/-- Double-length induction scheme `LLIND(Γ)` (`LIND(Γ, ‖x‖)`) for a formula class `Γ`. -/
@[expose]
def llindScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  lindBScheme e (pvBitLen 0) Γ

/-- Polynomial induction scheme `PIND(Γ)` for a formula class `Γ`. -/
@[expose]
def pindScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = pindAxiom e φ}

/-- Least-number principle scheme `MIN(Γ)` for a formula class `Γ`. -/
@[expose]
def minScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = minAxiom e φ}

/-- Greatest-number principle scheme `MAX(Γ)` for a formula class `Γ`. -/
@[expose]
def maxScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = maxAxiom e φ}

/-- Length least-number principle scheme `LMIN(Γ)` for a formula class `Γ`. -/
@[expose]
def lminScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = lminAxiom e φ}

/-- Length greatest-number principle scheme `LMAX(Γ)` for a formula class `Γ`. -/
@[expose]
def lmaxScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = lmaxAxiom e φ}

/-- `b`-bounded length least-number principle scheme `LMIN(Γ, b)` for a formula class `Γ`. -/
@[expose]
def lminBScheme (b : PVFunc 0 1)
    (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = lminBAxiom e b φ}

/-- `b`-bounded length greatest-number principle scheme `LMAX(Γ, b)` for a formula class `Γ`. -/
@[expose]
def lmaxBScheme (b : PVFunc 0 1)
    (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 1 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 1), Γ φ ∧ σ = lmaxBAxiom e b φ}

/-- `b`-bounded replacement scheme `BB(Γ, b)` for a formula class `Γ`. -/
@[expose]
def bbBScheme (b : PVFunc 0 1)
    (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 2 → Prop) : L.Theory :=
  {σ | ∃ (m : ℕ) (φ : L.BoundedFormula (Fin m) 2), Γ φ ∧ σ = bbBAxiom e b φ}

/-- Bounded replacement scheme `BB(Γ)` (`BB(Γ, |x|)`) for a formula class `Γ`. -/
@[expose]
def bbScheme (Γ : ∀ {m : ℕ}, L.BoundedFormula (Fin m) 2 → Prop) : L.Theory :=
  bbBScheme e (pvIdFn 0) Γ

end AxiomSchemes

/-- Standing condition on a `PV_1` bound symbol `b` (`preliminaries.tex:78`):
`b` is monotone increasing and `b(x) ≤ x` on `ℕ` (hence provably in `TPV 0`). -/
structure IsValidBound (b : PVFunc 0 1) : Prop where
  /-- `b` is non-decreasing. -/
  mono : ∀ x y : ℕ, x ≤ y → b.fn ![x] ≤ b.fn ![y]
  /-- `b(x) ≤ x` for all `x`. -/
  le_id : ∀ x : ℕ, b.fn ![x] ≤ x

theorem isValidBound_pvIdFn : IsValidBound (pvIdFn 0) :=
  ⟨fun _ _ h => by simpa [pvIdFn_fn] using h, fun _ => by simp [pvIdFn_fn]⟩

theorem isValidBound_pvBitLen : IsValidBound (pvBitLen 0) :=
  ⟨fun _ _ h => by simpa [pvBitLen_fn] using Nat.size_le_size h, fun x => by
    rw [pvBitLen_fn]
    exact Nat.size_le.2 (Nat.lt_two_pow_self (n := x))⟩

/-- Buss's theory `S^i_2 := PV_1 + LIND(Σ^b_i)` over `PVLang 0`. -/
@[expose]
def S2 (i : ℕ) : (PVLang 0).Theory :=
  TPV 0 ∪ lindScheme pvId (fun {_} φ => IsSigmaB i φ)

/-- Buss's theory `T^i_2 := PV_1 + IND(Σ^b_i)` over `PVLang 0`. -/
@[expose]
def T2 (i : ℕ) : (PVLang 0).Theory :=
  TPV 0 ∪ indScheme pvId (fun {_} φ => IsSigmaB i φ)


end Papers.arxiv_2602_19934

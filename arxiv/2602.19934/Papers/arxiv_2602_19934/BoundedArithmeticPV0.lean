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

public import Papers.arxiv_2602_19934.BoundedArithmeticQE
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FinCases

/-!
# `PV_1` Model Facts, Simultaneous Substitution, and Monotone Term Bounding

This module provides reusable model-theoretic and syntactic infrastructure over `TPV 0` (`PV_1`):

* Universal `TPV 0` transfer (`pv0_fact`) and arithmetic, order, bit-length, prefix, pairing,
  sequence-coding, capped-truncation (`pvSeqTrunc`), and capped power-of-two (`pvPow2Cap`) laws
  valid in arbitrary models `M ⊨ TPV 0`.
* Simultaneous bounded-formula term substitution (`liftSubst`, `substVar`, `liftFormula1`,
  `substLast`) preserving `IsQF`, `IsSharpBounded`, `IsBArith`, `IsStrictBArith`, and `IsBBArith`.
* Uniform monotone bounding of `PVLang 0` terms (`exists_pvTerm_monotone_bound`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Universal `PV_1` (`TPV 0`) facts in arbitrary models -/

section PV0Facts

/-- Transfer any true quantifier-free `PVLang 0` formula on `ℕ` to every model `M ⊨ TPV 0`. -/
theorem pv0_fact {M : Type*} [(PVLang 0).Structure M] [hM : M ⊨ TPV 0] {m : ℕ}
    (φ : (PVLang 0).Formula (Fin m)) (hqf : φ.IsQF)
    (hnat : ∀ v : Fin m → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) φ v) :
    ∀ v : Fin m → M, φ.Realize v := by
  have hM' : M ⊨ pvId.onTheory (TPV 0) := (LHom.onTheory_model pvId (TPV 0)).mpr hM
  intro v
  exact (pvId.realize_onFormula (M := M) φ).mp (tpv_fact pvId hM' φ hqf hnat v)

variable {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0]

private theorem pv0_nat_rel (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

/-- Shorthand for free variable `r : Fin m` in a formula over `Fin m`. -/
private abbrev fv {m : ℕ} (r : Fin m) : (PVLang 0).Term (Fin m ⊕ Fin 0) := Term.var (Sum.inl r)

private theorem isQF_rel {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLe pvId t₁ t₂).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_lt {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLt pvId t₁ t₂).IsQF :=
  (isQF_rel _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem isQF_eq {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (t₁ =' t₂ : (PVLang 0).Formula (Fin m)).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem pv0_le_refl (a : M) :
    Structure.RelMap (pvId.onRelation PVRel.le) ![a, a] := by
  have h := pv0_fact (M := M) (pvLe pvId (fv 0) (fv 0)) (isQF_rel _ _) (fun v => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [Formula.Realize, realize_pvLe, fv, Term.realize, Sum.elim_inl, pv0_nat_rel]
    exact le_refl _) ![a]
  simpa only [Formula.Realize, realize_pvLe, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_fin_one] using h

theorem pv0_le_trans {a b c : M}
    (hab : Structure.RelMap (pvId.onRelation PVRel.le) ![a, b])
    (hbc : Structure.RelMap (pvId.onRelation PVRel.le) ![b, c]) :
    Structure.RelMap (pvId.onRelation PVRel.le) ![a, c] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (fv 0) (fv 1) ⊓ pvLe pvId (fv 1) (fv 2)) ⟹ pvLe pvId (fv 0) (fv 2))
    (((isQF_rel _ _).inf (isQF_rel _ _)).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, fv, Term.realize, Sum.elim_inl, pv0_nat_rel]
      exact fun ⟨h1, h2⟩ => le_trans h1 h2) ![a, b, c]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pvLe, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  exact h ⟨hab, hbc⟩

theorem pv0_le_antisymm {a b : M}
    (hab : Structure.RelMap (pvId.onRelation PVRel.le) ![a, b])
    (hba : Structure.RelMap (pvId.onRelation PVRel.le) ![b, a]) : a = b := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (fv 0) (fv 1) ⊓ pvLe pvId (fv 1) (fv 0)) ⟹ (fv 0 =' fv 1))
    (((isQF_rel _ _).inf (isQF_rel _ _)).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, BoundedFormula.realize_bdEqual, fv, Term.realize, Sum.elim_inl, pv0_nat_rel]
      exact fun ⟨h1, h2⟩ => le_antisymm h1 h2) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pvLe, BoundedFormula.realize_bdEqual, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h ⟨hab, hba⟩

theorem pv0_le_total (a b : M) :
    Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ∨
    Structure.RelMap (pvId.onRelation PVRel.le) ![b, a] := by
  have h := pv0_fact (M := M) (pvLe pvId (fv 0) (fv 1) ⊔ pvLe pvId (fv 1) (fv 0))
    ((isQF_rel _ _).sup (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_sup, realize_pvLe, fv, Term.realize,
        Sum.elim_inl, pv0_nat_rel]
      exact le_total _ _) ![a, b]
  simpa only [Formula.Realize, BoundedFormula.realize_sup, realize_pvLe, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

theorem pv0_zero_le (a : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvZero 0)) ![], a] := by
  have h := pv0_fact (M := M) (pvLe pvId (pvZeroT pvId) (fv 0)) (isQF_rel _ _) (fun v => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [Formula.Realize, realize_pvLe, realize_pvZeroT, fv, Term.realize, Sum.elim_inl,
      pv0_nat_rel, pv0_nat_fun, pvZero_fn]
    exact Nat.zero_le _) ![a]
  simpa only [Formula.Realize, realize_pvLe, realize_pvZeroT, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_fin_one] using h

theorem pv0_zero_ne_one :
    Structure.funMap (pvId.onFunction (pvZero 0)) (![] : Fin 0 → M) ≠
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (∼((pvZeroT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)) =' pvOneT pvId))
    (isQF_eq _ _).not (fun _ => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        realize_pvZeroT, realize_pvOneT, pv0_nat_fun, pvZero_fn, pvOne_fn]
      decide) Fin.elim0
  simpa only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_pvZeroT, realize_pvOneT] using h

theorem pv0_not_lt_zero (a : M) :
    ¬(Structure.RelMap (pvId.onRelation PVRel.le)
        ![a, Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] ∧
      a ≠ Structure.funMap (pvId.onFunction (pvZero 0)) ![]) := by
  rintro ⟨hle, hne⟩
  exact hne (pv0_le_antisymm hle (pv0_zero_le a))

theorem pv0_lt_succ_self (a : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![a, Structure.funMap (pvId.onFunction (pvSucc 0)) ![a] ] ∧
    a ≠ Structure.funMap (pvId.onFunction (pvSucc 0)) ![a] := by
  have h := pv0_fact (M := M) (pvLt pvId (fv 0) (pvSuccT pvId (fv 0))) (isQF_lt _ _) (fun v => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [Formula.Realize, realize_pvLt, realize_pvSuccT, fv, Term.realize,
      Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSucc_fn, Matrix.cons_val_fin_one]
    omega) ![a]
  simpa only [Formula.Realize, realize_pvLt, realize_pvSuccT, realize_pvFuncT1, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_succ_le_of_lt {a b : M}
    (hlt : Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ∧ a ≠ b) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![a], b] := by
  have h := pv0_fact (M := M) (pvLt pvId (fv 0) (fv 1) ⟹ pvLe pvId (pvSuccT pvId (fv 0)) (fv 1))
    ((isQF_lt _ _).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt, realize_pvLe,
        realize_pvSuccT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSucc_fn,
        Matrix.cons_val_fin_one]
      omega) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt, realize_pvLe,
    realize_pvSuccT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hlt

theorem pv0_le_of_lt_succ {a b : M}
    (hlt : Structure.RelMap (pvId.onRelation PVRel.le)
        ![a, Structure.funMap (pvId.onFunction (pvSucc 0)) ![b] ] ∧
      a ≠ Structure.funMap (pvId.onFunction (pvSucc 0)) ![b]) :
    Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] := by
  have h := pv0_fact (M := M) (pvLt pvId (fv 0) (pvSuccT pvId (fv 1)) ⟹ pvLe pvId (fv 0) (fv 1))
    ((isQF_lt _ _).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt, realize_pvLe,
        realize_pvSuccT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSucc_fn,
        Matrix.cons_val_fin_one]
      omega) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt, realize_pvLe,
    realize_pvSuccT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hlt

theorem pv0_lt_of_succ_le {a b : M}
    (hle : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![a], b]) :
    Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ∧ a ≠ b := by
  have h := pv0_fact (M := M) (pvLe pvId (pvSuccT pvId (fv 0)) (fv 1) ⟹ pvLt pvId (fv 0) (fv 1))
    ((isQF_rel _ _).imp (isQF_lt _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvLt,
        realize_pvSuccT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSucc_fn,
        Matrix.cons_val_fin_one]
      omega) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvLt,
    realize_pvSuccT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hle

theorem pv0_sub_zero (a : M) :
    Structure.funMap (pvId.onFunction (pvSub 0))
      ![a, Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] = a := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvSub 0) ![fv 0, pvZeroT pvId] =' fv 0) (isQF_eq _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvZero_fn, pvSub_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Nat.sub_zero _) ![a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_sub_self (a : M) :
    Structure.funMap (pvId.onFunction (pvSub 0)) ![a, a] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvSub 0) ![fv 0, fv 0] =' pvZeroT pvId) (isQF_eq _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvZero_fn, pvSub_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Nat.sub_self _) ![a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_sub_le (a b : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSub 0)) ![a, b], a] := by
  have h := pv0_fact (M := M) (pvLe pvId (pvFuncT pvId (pvSub 0) ![fv 0, fv 1]) (fv 0))
    (isQF_rel _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvSub_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact Nat.sub_le _ _) ![a, b]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

theorem pv0_succ_sub_succ {a b : M}
    (hlt : Structure.RelMap (pvId.onRelation PVRel.le) ![b, a] ∧ b ≠ a) :
    Structure.funMap (pvId.onFunction (pvSucc 0))
      ![Structure.funMap (pvId.onFunction (pvSub 0))
        ![a, Structure.funMap (pvId.onFunction (pvSucc 0)) ![b] ] ] =
      Structure.funMap (pvId.onFunction (pvSub 0)) ![a, b] := by
  have h := pv0_fact (M := M)
    (pvLt pvId (fv 1) (fv 0) ⟹
      (pvSuccT pvId (pvFuncT pvId (pvSub 0) ![fv 0, pvSuccT pvId (fv 1)]) ='
        pvFuncT pvId (pvSub 0) ![fv 0, fv 1]))
    ((isQF_lt _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSucc_fn, pvSub_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvFuncT2, fv,
      Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h hlt

theorem pv0_sub_lt_of_lt {a b c : M}
    (hba : Structure.RelMap (pvId.onRelation PVRel.le) ![b, a])
    (hca : Structure.RelMap (pvId.onRelation PVRel.le) ![c, a])
    (hbc : Structure.RelMap (pvId.onRelation PVRel.le) ![b, c] ∧ b ≠ c) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSub 0)) ![a, c],
        Structure.funMap (pvId.onFunction (pvSub 0)) ![a, b] ] ∧
    Structure.funMap (pvId.onFunction (pvSub 0)) ![a, c] ≠
      Structure.funMap (pvId.onFunction (pvSub 0)) ![a, b] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (fv 1) (fv 0) ⊓ pvLe pvId (fv 2) (fv 0) ⊓ pvLt pvId (fv 1) (fv 2)) ⟹
      pvLt pvId (pvFuncT pvId (pvSub 0) ![fv 0, fv 2]) (pvFuncT pvId (pvSub 0) ![fv 0, fv 1]))
    ((((isQF_rel _ _).inf (isQF_rel _ _)).inf (isQF_lt _ _)).imp (isQF_lt _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvLt, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel,
        pv0_nat_fun, pvSub_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega) ![a, b, c]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvLt, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h ⟨⟨hba, hca⟩, hbc⟩

theorem pv0_sub_sub_cancel {a b : M}
    (hba : Structure.RelMap (pvId.onRelation PVRel.le) ![b, a]) :
    Structure.funMap (pvId.onFunction (pvSub 0))
      ![a, Structure.funMap (pvId.onFunction (pvSub 0)) ![a, b] ] = b := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 1) (fv 0) ⟹
      (pvFuncT pvId (pvSub 0) ![fv 0, pvFuncT pvId (pvSub 0) ![fv 0, fv 1] ] =' fv 1))
    ((isQF_rel _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
        BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvSub_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
    BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h hba

theorem pv0_add_zero (a : M) :
    Structure.funMap (pvId.onFunction (pvAdd 0))
      ![a, Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] = a := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvAdd 0) ![fv 0, pvZeroT pvId] =' fv 0) (isQF_eq _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvZero_fn, pvAdd_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Nat.add_zero _) ![a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_zero_add (a : M) :
    Structure.funMap (pvId.onFunction (pvAdd 0))
      ![Structure.funMap (pvId.onFunction (pvZero 0)) ![], a] = a := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvAdd 0) ![pvZeroT pvId, fv 0] =' fv 0) (isQF_eq _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvZero_fn, pvAdd_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Nat.zero_add _) ![a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_le_add_right (a b : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![a, Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, b] ] := by
  have h := pv0_fact (M := M) (pvLe pvId (fv 0) (pvFuncT pvId (pvAdd 0) ![fv 0, fv 1]))
    (isQF_rel _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact Nat.le_add_right _ _) ![a, b]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

theorem pv0_le_add_left (a b : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![b, Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, b] ] := by
  have h := pv0_fact (M := M) (pvLe pvId (fv 1) (pvFuncT pvId (pvAdd 0) ![fv 0, fv 1]))
    (isQF_rel _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact Nat.le_add_left _ _) ![a, b]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

theorem pv0_add_assoc (a b c : M) :
    Structure.funMap (pvId.onFunction (pvAdd 0))
      ![Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, b], c] =
      Structure.funMap (pvId.onFunction (pvAdd 0))
        ![a, Structure.funMap (pvId.onFunction (pvAdd 0)) ![b, c] ] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvAdd 0) ![pvFuncT pvId (pvAdd 0) ![fv 0, fv 1], fv 2] ='
      pvFuncT pvId (pvAdd 0) ![fv 0, pvFuncT pvId (pvAdd 0) ![fv 1, fv 2] ])
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_fun, pvAdd_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega) ![a, b, c]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h

theorem pv0_add_sub_cancel_left {a b : M}
    (hab : Structure.RelMap (pvId.onRelation PVRel.le) ![a, b]) :
    Structure.funMap (pvId.onFunction (pvAdd 0))
      ![a, Structure.funMap (pvId.onFunction (pvSub 0)) ![b, a] ] = b := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 0) (fv 1) ⟹
      (pvFuncT pvId (pvAdd 0) ![fv 0, pvFuncT pvId (pvSub 0) ![fv 1, fv 0] ] =' fv 1))
    ((isQF_rel _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
        BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvAdd_fn, pvSub_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
    BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h hab

theorem pv0_len_zero :
    Structure.funMap (pvId.onFunction (pvBitLen 0))
      ![Structure.funMap (pvId.onFunction (pvZero 0)) (![] : Fin 0 → M) ] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvBitLenT pvId (pvZeroT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)) =' pvZeroT pvId)
    (isQF_eq _ _) (fun _ => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvBitLenT,
        realize_pvZeroT, pv0_nat_fun, pvZero_fn, pvBitLen_fn, Matrix.cons_val_fin_one]
      decide) Fin.elim0
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT1,
    realize_pvZeroT] using h

theorem pv0_len_mono {a b : M}
    (hab : Structure.RelMap (pvId.onRelation PVRel.le) ![a, b]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![a],
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![b] ] := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 0) (fv 1) ⟹ pvLe pvId (pvBitLenT pvId (fv 0)) (pvBitLenT pvId (fv 1)))
    ((isQF_rel _ _).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvBitLenT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvBitLen_fn,
        Matrix.cons_val_fin_one]
      exact Nat.size_le_size) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvBitLenT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hab

theorem pv0_len_half {a : M}
    (ha : a ≠ Structure.funMap (pvId.onFunction (pvZero 0)) ![]) :
    Structure.funMap (pvId.onFunction (pvSucc 0))
      ![Structure.funMap (pvId.onFunction (pvBitLen 0))
        ![Structure.funMap (pvId.onFunction (pvHalf 0)) ![a] ] ] =
      Structure.funMap (pvId.onFunction (pvBitLen 0)) ![a] := by
  have h := pv0_fact (M := M)
    ((∼(fv 0 =' pvZeroT pvId)) ⟹
      (pvSuccT pvId (pvBitLenT pvId (pvHalfT pvId (fv 0))) =' pvBitLenT pvId (fv 0)))
    ((isQF_eq _ _).not.imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvBitLenT, realize_pvHalfT,
          realize_pvZeroT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvZero_fn, pvSucc_fn,
        pvBitLen_fn, pvHalf_fn, Matrix.cons_val_fin_one]
      intro hne
      have hpos : 0 < (v 0).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hne)
      have hle : (v 0 / 2).size ≤ (v 0).size - 1 := by
        rw [Nat.size_le]
        have hlt : v 0 < 2 ^ (v 0).size := Nat.lt_size_self (v 0)
        have hpow : 2 ^ (v 0).size = 2 * 2 ^ ((v 0).size - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        omega
      have hge : (v 0).size - 1 ≤ (v 0 / 2).size := by
        by_cases h1 : (v 0).size = 1
        · omega
        · have h2 : 2 ≤ (v 0).size := by omega
          have hlo : 2 ^ ((v 0).size - 1) ≤ v 0 := Nat.lt_size.mp (by omega)
          have hpow : 2 ^ ((v 0).size - 1) = 2 * 2 ^ ((v 0).size - 2) := by
            rw [← pow_succ']; congr 1; omega
          have hlt2 : (v 0).size - 2 < (v 0 / 2).size := Nat.lt_size.mpr (by omega)
          omega
      omega) ![a]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvBitLenT, realize_pvHalfT,
      realize_pvZeroT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] at h
  exact h ha

theorem pv0_prefix_zero (x : M) :
    Structure.funMap (pvId.onFunction (pvPrefix 0))
      ![x, Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvPrefix 0) ![fv 0, pvZeroT pvId] =' pvZeroT pvId)
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvZero_fn, pvPrefix_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvPrefixFn_zero _) ![x]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_prefix_len (x : M) :
    Structure.funMap (pvId.onFunction (pvPrefix 0))
      ![x, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] = x := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvPrefix 0) ![fv 0, pvBitLenT pvId (fv 0)] =' fv 0)
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2,
        realize_pvBitLenT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvBitLen_fn, pvPrefix_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvPrefixFn_size _) ![x]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvBitLenT,
    realize_pvFuncT1, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_prefix_le (x k : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvPrefix 0)) ![x, k], x] := by
  have h := pv0_fact (M := M) (pvLe pvId (pvFuncT pvId (pvPrefix 0) ![fv 0, fv 1]) (fv 0))
    (isQF_rel _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvPrefix_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact pvPrefixFn_le _ _) ![x, k]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

theorem pv0_prefix_succ_half {x k : M}
    (hk : Structure.RelMap (pvId.onRelation PVRel.le)
        ![k, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ∧
      k ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x]) :
    Structure.funMap (pvId.onFunction (pvHalf 0))
      ![Structure.funMap (pvId.onFunction (pvPrefix 0))
        ![x, Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ] ] =
      Structure.funMap (pvId.onFunction (pvPrefix 0)) ![x, k] := by
  have h := pv0_fact (M := M)
    (pvLt pvId (fv 1) (pvBitLenT pvId (fv 0)) ⟹
      (pvHalfT pvId (pvFuncT pvId (pvPrefix 0) ![fv 0, pvSuccT pvId (fv 1)]) ='
        pvFuncT pvId (pvPrefix 0) ![fv 0, fv 1]))
    ((isQF_lt _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvHalfT, realize_pvSuccT,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvBitLen_fn,
        pvHalf_fn, pvSucc_fn, pvPrefix_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rintro ⟨hle, hne⟩
      exact pvPrefixFn_succ_div_two (Nat.lt_of_le_of_ne hle hne)) ![x, k]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvHalfT, realize_pvSuccT,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hk

theorem pv0_len_prefix {x k : M}
    (hk : Structure.RelMap (pvId.onRelation PVRel.le)
      ![k, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]) :
    Structure.funMap (pvId.onFunction (pvBitLen 0))
      ![Structure.funMap (pvId.onFunction (pvPrefix 0)) ![x, k] ] = k := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 1) (pvBitLenT pvId (fv 0)) ⟹
      (pvBitLenT pvId (pvFuncT pvId (pvPrefix 0) ![fv 0, fv 1]) =' fv 1))
    ((isQF_rel _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
        BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvBitLen_fn, pvPrefix_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvPrefixFn_size_eq) ![x, k]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
    BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT2, fv,
      Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h hk

theorem pv0_id_eq (a : M) :
    Structure.funMap (pvId.onFunction (pvIdFn 0)) ![a] = a := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvIdFn 0) ![fv 0] =' fv 0) (isQF_eq _ _) (fun v => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, fv, Term.realize,
      Sum.elim_inl, pv0_nat_fun, pvIdFn_fn, Matrix.cons_val_fin_one]) ![a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_b_mono {b : PVFunc 0 1} (hb : IsValidBound b) {x y : M}
    (hxy : Structure.RelMap (pvId.onRelation PVRel.le) ![x, y]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction b) ![x], Structure.funMap (pvId.onFunction b) ![y] ] := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 0) (fv 1) ⟹ pvLe pvId (pvFuncT pvId b ![fv 0]) (pvFuncT pvId b ![fv 1]))
    ((isQF_rel _ _).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvFuncT1, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun]
      exact hb.mono _ _) ![x, y]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvFuncT1, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hxy

theorem pv0_b_le_id {b : PVFunc 0 1} (hb : IsValidBound b) (x : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction b) ![x], x] := by
  have h := pv0_fact (M := M) (pvLe pvId (pvFuncT pvId b ![fv 0]) (fv 0)) (isQF_rel _ _)
    (fun v => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [Formula.Realize, realize_pvLe, realize_pvFuncT1, fv, Term.realize, Sum.elim_inl,
      pv0_nat_rel, pv0_nat_fun]
    exact hb.le_id _) ![x]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT1, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_fin_one] using h

theorem pv0_b_zero {b : PVFunc 0 1} (hb : IsValidBound b) :
    Structure.funMap (pvId.onFunction b)
      ![Structure.funMap (pvId.onFunction (pvZero 0)) (![] : Fin 0 → M) ] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] :=
  pv0_le_antisymm (pv0_b_le_id hb _) (pv0_zero_le _)

theorem pv0_fst_pair (a b : M) :
    Structure.funMap (pvId.onFunction (pvFst 0))
      ![Structure.funMap (pvId.onFunction (pvPair 0)) ![a, b] ] = a := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvFst 0) ![pvFuncT pvId (pvPair 0) ![fv 0, fv 1] ] =' fv 0) (isQF_eq _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvPair_fn, pvFst_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvFstFn_pair _ _) ![a, b]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT2,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_snd_pair (a b : M) :
    Structure.funMap (pvId.onFunction (pvSnd 0))
      ![Structure.funMap (pvId.onFunction (pvPair 0)) ![a, b] ] = b := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSnd 0) ![pvFuncT pvId (pvPair 0) ![fv 0, fv 1] ] =' fv 1) (isQF_eq _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvPair_fn, pvSnd_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvSndFn_pair _ _) ![a, b]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT2,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_pair_le_bound {a b A B : M}
    (ha : Structure.RelMap (pvId.onRelation PVRel.le) ![a, A])
    (hb : Structure.RelMap (pvId.onRelation PVRel.le) ![b, B]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvPair 0)) ![a, b],
        Structure.funMap (pvId.onFunction (pvPairBound 0)) ![A, B] ] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (fv 0) (fv 2) ⊓ pvLe pvId (fv 1) (fv 3)) ⟹
      pvLe pvId (pvFuncT pvId (pvPair 0) ![fv 0, fv 1])
        (pvFuncT pvId (pvPairBound 0) ![fv 2, fv 3]))
    (((isQF_rel _ _).inf (isQF_rel _ _)).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun,
        pvPair_fn, pvPairBound_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact fun ⟨h1, h2⟩ => pvPairFn_le_pvPairBoundFn h1 h2) ![a, b, A, B]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h
  exact h ⟨ha, hb⟩

/-! ### `PV_1` sequence and capped power-of-two laws in arbitrary models -/

theorem pv0_seqTrunc_le_bound (w0 len x cap : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![w0, len, x, cap],
        Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![x, cap] ] := by
  have h := pv0_fact (M := M)
    (pvLe pvId (pvFuncT pvId (pvSeqTrunc 0) ![fv 0, fv 1, fv 2, fv 3])
      (pvFuncT pvId (pvSeqBound 0) ![fv 2, fv 3]))
    (isQF_rel _ _) (fun u => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT4, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSeqTrunc_fn, pvSeqBound_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      exact pvSeqTruncFn_le_pvSeqBoundFn _ _ _ _) ![w0, len, x, cap]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT4, realize_pvFuncT2, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h

theorem pv0_seqGet_trunc_b {b : PVFunc 0 1} (hb : IsValidBound b) (w0 tVal j capVal : M)
    (hj : Structure.RelMap (pvId.onRelation PVRel.le)
      ![j, Structure.funMap (pvId.onFunction b)
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![tVal] ] ])
    (hcap : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w0, j], capVal]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqTrunc 0))
          ![w0, Structure.funMap (pvId.onFunction (pvSucc 0))
              ![Structure.funMap (pvId.onFunction b)
                ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![tVal] ] ],
            Structure.funMap (pvId.onFunction (pvAdd 0))
              ![Structure.funMap (pvId.onFunction (pvMul 0))
                  ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], tVal],
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ], capVal], j] =
      Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w0, j] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (fv 2) (pvFuncT pvId b ![pvBitLenT pvId (fv 1)]) ⊓
        pvLe pvId (pvSeqGetT pvId (fv 0) (fv 2)) (fv 3)) ⟹
      (pvSeqGetT pvId
          (pvFuncT pvId (pvSeqTrunc 0)
            ![fv 0, pvSuccT pvId (pvFuncT pvId b ![pvBitLenT pvId (fv 1)]),
              pvFuncT pvId (pvAdd 0)
                ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], fv 1], pvOneT pvId],
              fv 3]) (fv 2) ='
        pvSeqGetT pvId (fv 0) (fv 2)))
    (((isQF_rel _ _).inf (isQF_rel _ _)).imp (isQF_eq _ _)) (fun u => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvSuccT,
          realize_pvBitLenT,
        realize_pvFuncT4, realize_pvFuncT2, realize_pvFuncT1, realize_pvFuncT0, realize_pvOneT,
        fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSeqGet_fn, pvSeqTrunc_fn,
        pvSucc_fn, pvBitLen_fn, pvAdd_fn, pvMul_fn, pvConst_fn, pvOne_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one]
      rintro ⟨h1, h2⟩
      have hb_le := hb.le_id (u 1).size
      have hsz : (u 1).size < (2 * u 1 + 1).size := by
        rw [Nat.lt_size]
        by_cases hz : u 1 = 0
        · simp [hz]
        · have hpos : 0 < (u 1).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hz)
          have hlo : 2 ^ ((u 1).size - 1) ≤ u 1 := Nat.lt_size.mp (by omega)
          have hpow : 2 ^ (u 1).size = 2 * 2 ^ ((u 1).size - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          omega
      have hmin : u 2 < min (b.fn ![(u 1).size] + 1) (2 * u 1 + 1).size := by omega
      rw [pvSeqGetFn_trunc hmin, Nat.min_eq_left h2]) ![w0, tVal, j, capVal]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvSuccT, realize_pvBitLenT,
      realize_pvFuncT4,
    realize_pvFuncT2, realize_pvFuncT1, realize_pvFuncT0, realize_pvOneT, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  exact h ⟨hj, hcap⟩

theorem pv0_seqIs_empty :
    Structure.funMap (pvId.onFunction (pvSeqIs 0))
      ![Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) (![] : Fin 0 → M) ] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId (pvSeqEmpty 0) ![] ] ='
      (pvOneT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)))
    (isQF_eq _ _) (fun _ => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT0, realize_pvOneT, pv0_nat_fun, pvSeqIs_fn, pvSeqEmpty_fn, pvOne_fn,
        Matrix.cons_val_fin_one]
      exact pvSeqIsFn_empty) Fin.elim0
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT0,
    realize_pvOneT] using h

theorem pv0_seqLen_empty :
    Structure.funMap (pvId.onFunction (pvSeqLen 0))
      ![Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) (![] : Fin 0 → M) ] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqEmpty 0) ![] ] ='
      (pvZeroT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)))
    (isQF_eq _ _) (fun _ => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT0, realize_pvZeroT, pv0_nat_fun, pvSeqLen_fn, pvSeqEmpty_fn, pvZero_fn,
        Matrix.cons_val_fin_one]
      exact pvSeqLenFn_empty) Fin.elim0
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT0,
    realize_pvZeroT] using h

theorem pv0_seqMax_empty :
    Structure.funMap (pvId.onFunction (pvSeqMax 0))
      ![Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) (![] : Fin 0 → M) ] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqMax 0) ![pvFuncT pvId (pvSeqEmpty 0) ![] ] ='
      (pvZeroT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)))
    (isQF_eq _ _) (fun _ => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT0, realize_pvZeroT, pv0_nat_fun, pvSeqMax_fn, pvSeqEmpty_fn, pvZero_fn,
        Matrix.cons_val_fin_one]
      exact pvSeqMaxFn_empty) Fin.elim0
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT0,
    realize_pvZeroT] using h

theorem pv0_seqIs_ext (s a : M) :
    Structure.funMap (pvId.onFunction (pvSeqIs 0))
      ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![s, a] ] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId (pvSeqExt 0) ![fv 0, fv 1] ] =' pvOneT pvId)
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, realize_pvOneT, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvSeqIs_fn,
        pvSeqExt_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvSeqIsFn_ext _ _) ![s, a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT2,
    realize_pvOneT, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_seqLen_ext (s a : M) :
    Structure.funMap (pvId.onFunction (pvSeqLen 0))
      ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![s, a] ] =
      Structure.funMap (pvId.onFunction (pvSucc 0))
        ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s] ] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqExt 0) ![fv 0, fv 1] ] ='
      pvSuccT pvId (pvFuncT pvId (pvSeqLen 0) ![fv 0]))
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvSeqLen_fn, pvSeqExt_fn,
        pvSucc_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvSeqLenFn_ext _ _) ![s, a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvFuncT1,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_seqMax_ext_le {s a cap : M}
    (hs : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![s], cap])
    (ha : Structure.RelMap (pvId.onRelation PVRel.le) ![a, cap]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0))
          ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![s, a] ], cap] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![fv 0]) (fv 2) ⊓ pvLe pvId (fv 1) (fv 2)) ⟹
      pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![pvFuncT pvId (pvSeqExt 0) ![fv 0, fv 1] ]) (fv 2))
    (((isQF_rel _ _).inf (isQF_rel _ _)).imp (isQF_rel _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvFuncT1, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvSeqMax_fn, pvSeqExt_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨h1, h2⟩
      rw [pvSeqMaxFn_ext]; exact max_le h1 h2) ![s, a, cap]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvFuncT1, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h ⟨hs, ha⟩

theorem pv0_seqGet_ext_lt {s a j : M}
    (hj : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![s, a], j] =
      Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![s, j] := by
  have h := pv0_fact (M := M)
    (pvLt pvId (fv 2) (pvFuncT pvId (pvSeqLen 0) ![fv 0]) ⟹
      (pvSeqGetT pvId (pvFuncT pvId (pvSeqExt 0) ![fv 0, fv 1]) (fv 2) ='
        pvSeqGetT pvId (fv 0) (fv 2)))
    ((isQF_lt _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSeqLen_fn, pvSeqGet_fn,
        pvSeqExt_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨h1, h2⟩
      exact pvSeqGetFn_ext_lt _ _ (Nat.lt_of_le_of_ne h1 h2)) ![s, a, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2, fv,
      Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h hj

theorem pv0_seqGet_ext_last (s a : M) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![s, a],
        Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s] ] = a := by
  have h := pv0_fact (M := M)
    (pvSeqGetT pvId (pvFuncT pvId (pvSeqExt 0) ![fv 0, fv 1])
      (pvFuncT pvId (pvSeqLen 0) ![fv 0]) =' fv 1)
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSeqGetT,
        realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvSeqGet_fn, pvSeqExt_fn,
        pvSeqLen_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvSeqGetFn_ext_eq _ _) ![s, a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_seqIs_append (u v : M) :
    Structure.funMap (pvId.onFunction (pvSeqIs 0))
      ![Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![u, v] ] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId (pvSeqAppend 0) ![fv 0, fv 1] ] =' pvOneT pvId)
    (isQF_eq _ _) (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, realize_pvOneT, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvSeqIs_fn,
        pvSeqAppend_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact pvSeqIsFn_append _ _) ![u, v]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT2,
    realize_pvOneT, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_seqLen_append (u v : M) :
    Structure.funMap (pvId.onFunction (pvSeqLen 0))
      ![Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![u, v] ] =
      Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u],
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![v] ] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqAppend 0) ![fv 0, fv 1] ] ='
      pvFuncT pvId (pvAdd 0)
        ![pvFuncT pvId (pvSeqLen 0) ![fv 0], pvFuncT pvId (pvSeqLen 0) ![fv 1] ])
    (isQF_eq _ _) (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvSeqLen_fn, pvSeqAppend_fn,
        pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact pvSeqLenFn_append _ _) ![u, v]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT2,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

theorem pv0_seqMax_append_le {u v cap : M}
    (hu : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![u], cap])
    (hv : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![v], cap]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0))
          ![Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![u, v] ], cap] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![fv 0]) (fv 2) ⊓
        pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![fv 1]) (fv 2)) ⟹
      pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![pvFuncT pvId (pvSeqAppend 0) ![fv 0, fv 1] ]) (fv 2))
    (((isQF_rel _ _).inf (isQF_rel _ _)).imp (isQF_rel _ _)) (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvFuncT1, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvSeqMax_fn, pvSeqAppend_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨h1, h2⟩
      rw [pvSeqMaxFn_append]; exact max_le h1 h2) ![u, v, cap]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvFuncT1, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h ⟨hu, hv⟩

theorem pv0_seqGet_append_left {u v j : M}
    (hj : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![u, v], j] =
      Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![u, j] := by
  have h := pv0_fact (M := M)
    (pvLt pvId (fv 2) (pvFuncT pvId (pvSeqLen 0) ![fv 0]) ⟹
      (pvSeqGetT pvId (pvFuncT pvId (pvSeqAppend 0) ![fv 0, fv 1]) (fv 2) ='
        pvSeqGetT pvId (fv 0) (fv 2)))
    ((isQF_lt _ _).imp (isQF_eq _ _)) (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSeqLen_fn, pvSeqGet_fn,
        pvSeqAppend_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨h1, h2⟩
      exact pvSeqGetFn_append_left (Nat.lt_of_le_of_ne h1 h2)) ![u, v, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2, fv,
      Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h hj

theorem pv0_seqGet_append_right {u v j : M}
    (hge : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u], j])
    (hlt : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvAdd 0))
          ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u],
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![v] ] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u],
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![v] ]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![u, v], j] =
      Structure.funMap (pvId.onFunction (pvSeqGet 0))
        ![v, Structure.funMap (pvId.onFunction (pvSub 0))
          ![j, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![u] ] ] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (pvFuncT pvId (pvSeqLen 0) ![fv 0]) (fv 2) ⊓
        pvLt pvId (fv 2) (pvFuncT pvId (pvAdd 0)
          ![pvFuncT pvId (pvSeqLen 0) ![fv 0], pvFuncT pvId (pvSeqLen 0) ![fv 1] ])) ⟹
      (pvSeqGetT pvId (pvFuncT pvId (pvSeqAppend 0) ![fv 0, fv 1]) (fv 2) ='
        pvSeqGetT pvId (fv 1)
          (pvFuncT pvId (pvSub 0) ![fv 2, pvFuncT pvId (pvSeqLen 0) ![fv 0] ])))
    (((isQF_rel _ _).inf (isQF_lt _ _)).imp (isQF_eq _ _)) (fun w => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvLt, BoundedFormula.realize_bdEqual, realize_pvSeqGetT,
          realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSeqLen_fn,
        pvSeqGet_fn, pvSeqAppend_fn, pvAdd_fn, pvSub_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rintro ⟨h1, h2, h3⟩
      exact pvSeqGetFn_append_right h1 (Nat.lt_of_le_of_ne h2 h3)) ![u, v, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvLt, BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1,
      realize_pvFuncT2, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h ⟨hge, hlt⟩

theorem pv0_seq_le_bound {w x cap : M}
    (his : Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![w] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![])
    (hlen : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w],
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ])
    (hmax : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![w], cap]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![w, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![x, cap] ] := by
  have h := pv0_fact (M := M)
    (((pvFuncT pvId (pvSeqIs 0) ![fv 0] =' pvOneT pvId) ⊓
        pvLe pvId (pvFuncT pvId (pvSeqLen 0) ![fv 0]) (pvBitLenT pvId (fv 1)) ⊓
        pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![fv 0]) (fv 2)) ⟹
      pvLe pvId (fv 0) (pvFuncT pvId (pvSeqBound 0) ![fv 1, fv 2]))
    ((((isQF_eq _ _).inf (isQF_rel _ _)).inf (isQF_rel _ _)).imp (isQF_rel _ _)) (fun u => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvBitLenT,
          realize_pvFuncT1,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvSeqIs_fn,
        pvOne_fn, pvSeqLen_fn, pvBitLen_fn, pvSeqMax_fn, pvSeqBound_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact pvSeq_le_pvSeqBoundFn h1 h2 h3) ![w, x, cap]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvBitLenT,
      realize_pvFuncT1,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact h ⟨⟨his, hlen⟩, hmax⟩

theorem pv0_pow2Cap_zero (x : M) :
    Structure.funMap (pvId.onFunction (pvPow2Cap 0))
      ![Structure.funMap (pvId.onFunction (pvZero 0)) ![], x] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M) (pvFuncT pvId (pvPow2Cap 0) ![pvZeroT pvId, fv 0] =' pvOneT pvId)
    (isQF_eq _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
        realize_pvOneT, fv, Term.realize, Sum.elim_inl, pv0_nat_fun, pvPow2Cap_fn, pvZero_fn,
        pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pvPow2CapFn_eq]
      simp) ![x]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvZeroT,
    realize_pvOneT, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_pow2Cap_succ {k x : M}
    (hk : Structure.RelMap (pvId.onRelation PVRel.le)
        ![k, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ∧
      k ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x]) :
    Structure.funMap (pvId.onFunction (pvPow2Cap 0))
      ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![k], x] =
      Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, x],
          Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, x] ] := by
  have h := pv0_fact (M := M)
    (pvLt pvId (fv 0) (pvBitLenT pvId (fv 1)) ⟹
      (pvFuncT pvId (pvPow2Cap 0) ![pvSuccT pvId (fv 0), fv 1] ='
        pvFuncT pvId (pvAdd 0)
          ![pvFuncT pvId (pvPow2Cap 0) ![fv 0, fv 1], pvFuncT pvId (pvPow2Cap 0) ![fv 0, fv 1] ]))
    ((isQF_lt _ _).imp (isQF_eq _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvSuccT,
          realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel, pv0_nat_fun, pvBitLen_fn, pvPow2Cap_fn, pvSucc_fn,
        pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pvPow2CapFn_eq]
      rintro ⟨h1, h2⟩
      have hlt : v 0 < (v 1).size := Nat.lt_of_le_of_ne h1 h2
      rw [Nat.min_eq_left hlt, Nat.min_eq_left (Nat.le_of_lt hlt), pow_succ, Nat.mul_two]) ![k, x]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvSuccT,
      realize_pvFuncT2, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hk

theorem pv0_len_lt_pow2Cap_lenlen (x : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSucc 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ],
        Structure.funMap (pvId.onFunction (pvPow2Cap 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0))
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ],
            Structure.funMap (pvId.onFunction (pvAdd 0))
              ![Structure.funMap (pvId.onFunction (pvMul 0))
                  ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ] ] := by
  have h := pv0_fact (M := M)
    (pvLe pvId (pvSuccT pvId (pvBitLenT pvId (fv 0)))
      (pvFuncT pvId (pvPow2Cap 0)
        ![pvBitLenT pvId (pvBitLenT pvId (fv 0)),
          pvFuncT pvId (pvAdd 0)
            ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], fv 0], pvOneT pvId] ]))
    (isQF_rel _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvSuccT, realize_pvBitLenT,
        realize_pvFuncT2,
        realize_pvFuncT0, realize_pvOneT, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel, pv0_nat_fun, pvSucc_fn, pvBitLen_fn, pvPow2Cap_fn, pvAdd_fn, pvMul_fn,
        pvConst_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pvPow2CapFn_eq]
      have hsz_le : (v 0).size ≤ 2 * v 0 + 1 := by
        have h1 : (v 0).size ≤ v 0 := Nat.size_le_self (v 0)
        omega
      have hmin : min (v 0).size.size (2 * v 0 + 1).size = (v 0).size.size :=
        Nat.min_eq_left (Nat.size_le_size hsz_le)
      rw [hmin]
      exact Nat.lt_size_self (v 0).size) ![x]
  simpa only [Formula.Realize, realize_pvLe, realize_pvSuccT, realize_pvBitLenT, realize_pvFuncT2,
    realize_pvFuncT1,
    realize_pvFuncT0, realize_pvOneT, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] using
    h

end PV0Facts

/-! ### Uniform monotone bounding of `PVLang 0` terms in `TPV 0` -/

private theorem computableInPolyTime_encFinVec_len :
    ∀ n : ℕ, ComputableInPolyTime
      (fun w : Fin n → ℕ => (encFinVec encNat n w).length)
      (encFinVec encNat n) encUnary
  | 0 =>
    (ComputableInPolyTime.const 0).of_enc_eq fun w => congrArg encUnary (by
      simp [encFinVec_apply, encList_nil])
  | n + 1 => by
    have hhd : ComputableInPolyTime (fun w : Fin (n + 1) → ℕ => 2 * (w 0).size + 1)
        (encFinVec encNat (n + 1)) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
          (ComputableInPolyTime.binary_size.comp
            (computableInPolyTime_finVec_apply 0 0)))).prod (ComputableInPolyTime.const 1))
    have htailVec : ComputableInPolyTime
        (fun w : Fin (n + 1) → ℕ => (fun r : Fin n => w r.succ))
        (encFinVec encNat (n + 1)) (encFinVec encNat n) :=
      computableInPolyTime_finVec_mk fun r =>
        (computableInPolyTime_finVec_apply 0 r.succ).of_enc_eq fun _ => congrArg encNat rfl
    have htl := (computableInPolyTime_encFinVec_len n).comp htailVec
    exact (ComputableInPolyTime.unary_add.comp (hhd.prod htl)).of_enc_eq fun w =>
      congrArg encUnary (by
        simp only [encFinVec_apply, Function.comp_apply, List.ofFn_succ, encList_cons,
          List.length_append, length_frame, encNat_apply, Nat.size_eq_bits_len])

private theorem encFinVec_length_mono {n : ℕ} {w₁ w₂ : Fin n → ℕ}
    (h : ∀ r, w₁ r ≤ w₂ r) :
    (encFinVec encNat n w₁).length ≤ (encFinVec encNat n w₂).length := by
  induction n with
  | zero => simp [encFinVec_apply, encList_nil]
  | succ k ih =>
    simp only [encFinVec_apply, List.ofFn_succ, encList_cons, List.length_append, length_frame,
      encNat_apply, Nat.size_eq_bits_len]
    have h0 : (w₁ 0).size ≤ (w₂ 0).size := Nat.size_le_size (h 0)
    have ht := ih (fun r => h r.succ)
    simp only [encFinVec_apply] at ht
    omega

/-- **Uniform monotone term bounding in `TPV 0`**: For any `PVLang 0` term `t(v, xs, y)` and
bound term `s(v, xs)`, there is a `PVLang 0` term `tB(v, xs)` such that in every model
`M ⊨ TPV 0`, `y ≤ s(v, xs) → t(v, xs, y) ≤ tB(v, xs)`. -/
theorem exists_pvTerm_monotone_bound {m k : ℕ}
    (t : (PVLang 0).Term (Fin m ⊕ Fin (k + 1))) (s : (PVLang 0).Term (Fin m ⊕ Fin k)) :
    ∃ tB : (PVLang 0).Term (Fin m ⊕ Fin k),
      ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ TPV 0]
        (v : Fin m → M) (xs : Fin k → M) (y : M),
        Structure.RelMap (pvId.onRelation PVRel.le) ![y, s.realize (Sum.elim v xs)] →
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![t.realize (Sum.elim v (Fin.snoc xs y)), tB.realize (Sum.elim v xs)] := by
  let eSum1 : Fin m ⊕ Fin (k + 1) ≃ Fin (m + (k + 1)) := finSumFinEquiv
  have ht0 : ComputableInPolyTime
      (fun w : Fin (m + (k + 1)) → ℕ =>
        @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ w (t.relabel eSum1))
      (encFinVec encNat (m + (k + 1))) encNat :=
    ComputableInPolyTimeWithOracle.computableInPolyTime
      (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
      (pvTerm_computable (t.relabel eSum1))
  obtain ⟨c, d, hcd⟩ := (ComputableInPolyTime.binary_size.comp ht0).polyBounded.exists_le
  let boundFn : (Fin (m + (k + 1)) → ℕ) → ℕ := fun w =>
    2 ^ (c * ((encFinVec encNat (m + (k + 1)) w).length + 1) ^ d)
  have hboundComp : ComputableInPolyTime boundFn (encFinVec encNat (m + (k + 1))) encNat := by
    have hlen := computableInPolyTime_encFinVec_len (m + (k + 1))
    have hexp : ComputableInPolyTime
        (fun w : Fin (m + (k + 1)) → ℕ =>
          c * ((encFinVec encNat (m + (k + 1)) w).length + 1) ^ d)
        (encFinVec encNat (m + (k + 1))) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const c).prod
          ((ComputableInPolyTime.unary_pow d).comp
            (ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 1)))))
    exact ComputableInPolyTime.binary_two_pow.comp hexp
  let bSym : PVFunc 0 (m + (k + 1)) := pvFuncOfPlain boundFn hboundComp
  let args : Fin (m + (k + 1)) → (PVLang 0).Term (Fin m ⊕ Fin k) := fun r =>
    match eSum1.symm r with
    | Sum.inl a => Term.var (Sum.inl a)
    | Sum.inr j => Fin.lastCases s (fun j' => Term.var (Sum.inr j')) j
  let tB : (PVLang 0).Term (Fin m ⊕ Fin k) := Term.func bSym args
  refine ⟨tB, fun M _ _ v xs y hy => ?_⟩
  let fForm : (PVLang 0).Formula (Fin (m + (k + 1))) :=
    let yVar : (PVLang 0).Term (Fin (m + (k + 1)) ⊕ Fin 0) :=
      Term.var (Sum.inl (eSum1 (Sum.inr (Fin.last k))))
    let liftK : Fin m ⊕ Fin k → Fin (m + (k + 1)) ⊕ Fin 0 := fun x =>
      Sum.inl (eSum1 (Sum.map id Fin.castSucc x))
    let tSub : (PVLang 0).Term (Fin (m + (k + 1)) ⊕ Fin 0) :=
      t.relabel (fun x => Sum.inl (eSum1 x))
    pvLe pvId yVar (s.relabel liftK) ⟹ pvLe pvId tSub (tB.relabel liftK)
  have hf_qf : fForm.IsQF := (isQF_rel _ _).imp (isQF_rel _ _)
  have hf_nat : ∀ w : Fin (m + (k + 1)) → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) _ fForm w := by
    intro w
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    let u : Fin m → ℕ := fun a => w (eSum1 (Sum.inl a))
    let ys : Fin k → ℕ := fun b => w (eSum1 (Sum.inr b.castSucc))
    let y0 : ℕ := w (eSum1 (Sum.inr (Fin.last k)))
    have hpair : ∀ d0 : Fin 0 → ℕ, (Sum.elim w d0 ∘
        fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim u ys := fun _ => by
      ext (a | b) <;> rfl
    rw [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvLe,
      pv0_nat_rel, pv0_nat_rel]
    intro hy0
    rw [Term.realize_relabel, hpair] at hy0
    have hy0' : y0 ≤ s.realize (Sum.elim u ys) := hy0
    let w' : Fin (m + (k + 1)) → ℕ :=
      Sum.elim u (Fin.snoc ys (s.realize (Sum.elim u ys))) ∘ eSum1.symm
    have hw_le : ∀ r, w r ≤ w' r := by
      intro r
      have hr_eq : w r = w (eSum1 (eSum1.symm r)) := by simp
      rw [hr_eq]
      cases hsr : eSum1.symm r with
      | inl a => simp [w', hsr, u]
      | inr j =>
        revert hsr
        refine Fin.lastCases (fun hsr => ?_) (fun j' hsr => ?_) j
        · simp only [w', Function.comp_apply, hsr, Sum.elim_inr, Fin.snoc_last]; exact hy0'
        · simp only [w', Function.comp_apply, hsr, Sum.elim_inr, Fin.snoc_castSucc]; exact le_rfl
    have hlen_le := encFinVec_length_mono hw_le
    have h1 : (t.relabel eSum1).realize w ≤ boundFn w := by
      have hlt := Nat.lt_size_self ((t.relabel eSum1).realize w)
      have hsz := hcd w
      exact le_trans (Nat.le_of_lt hlt) (Nat.pow_le_pow_right (by omega) hsz)
    have h2 : boundFn w ≤ boundFn w' :=
      Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_le 1) d))
    have ht_eq : ∀ d0 : Fin 0 → ℕ, (t.relabel (fun x => Sum.inl (eSum1 x))).realize
        (Sum.elim w d0) = (t.relabel eSum1).realize w := fun _ => by
      rw [Term.realize_relabel, Term.realize_relabel]; congr 1
    have hb_eq : ∀ d0 : Fin 0 → ℕ,
        (tB.relabel (fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x)))).realize
          (Sum.elim w d0) = boundFn w' := fun _ => by
      rw [Term.realize_relabel, hpair]
      simp only [tB, Term.realize, pvNatStructure_funMap, bSym, pvFuncOfPlain_fn]
      congr 1; funext r
      cases hsr : eSum1.symm r with
      | inl a => simp [args, w', hsr]
      | inr j =>
        revert hsr
        refine Fin.lastCases (fun hsr => ?_) (fun j' hsr => ?_) j
        · simp [args, w', hsr]
        · simp [args, w', hsr]
    rw [ht_eq, hb_eq]
    exact le_trans h1 h2
  have hM := pv0_fact (M := M) fForm hf_qf hf_nat (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm)
  rw [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvLe] at hM
  have hpairM : ∀ d0 : Fin 0 → M,
      (Sum.elim (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) d0 ∘
        fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim v xs := fun _ => by
    ext (a | b) <;> simp
  have hres := hM (by
    rw [Term.realize_relabel, hpairM]
    simpa [Term.realize] using hy)
  rw [Term.realize_relabel, Term.realize_relabel, hpairM] at hres
  have htM : ∀ d0 : Fin 0 → M, (Sum.elim (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) d0 ∘
      fun x => Sum.inl (eSum1 x)) = Sum.elim v (Fin.snoc xs y) := fun _ => by
    ext (a | b) <;> simp
  rw [htM] at hres
  exact hres

end Papers.arxiv_2602_19934

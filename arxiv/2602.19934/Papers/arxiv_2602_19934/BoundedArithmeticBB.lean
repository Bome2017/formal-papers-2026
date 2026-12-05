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

public import Papers.arxiv_2602_19934.BoundedArithmeticSchemes
import Mathlib.Tactic.FinCases

/-!
# Bounded Collection (`BB`), `S^i_2`, and `LLIND` Implications

This module proves the bounded-collection and length-induction implications from Section 1
(`preliminaries.tex:117-150`) and Introduction (`introduction.tex:318`), plus the sharp-domain
witness for `prop:axioms`:

* `tpv_lind_strict_proves_bb_strict` and `theorem_llind_proves_bb` (`preliminaries.tex:123-143`):
  `T^i_2 + LIND(sΣ^b_{i+1}, b) ⊢ BB(bΣ^b_{i+1}, b)`.
* `theorem_sot_proves_bb1` (`preliminaries.tex:117-119`, Buss Thm. 14):
  `S^{i+1}_2 ⊢ BB(Σ^b_{i+1})`.
* `pv1_min_sigma0_proves_T1`: `PV_1 + MIN(Σ^b_0) ⊢ T^1_2`, witnessing why `i ≥ 1` is sharp in
  `prop:axioms` (`preliminaries.tex:60-66`).
* `theorem_bb_proves_lind` (`preliminaries.tex:148-150`, Buss Thm. 16):
  for `i ≥ 1`, `S^1_2 + BB(Σ^b_{i+1}) ⊢ S^i_2`.
* `allen_llind_proves_bb` (`introduction.tex:318`, Allen 1991):
  `PV_1 + LLIND(Σ^b_{i+1}) ⊢ BB(Σ^b_{i+1})`.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

section BBHelpers

variable {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0]

private theorem pv0_nat_rel' (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun' {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

private abbrev fv {m : ℕ} (r : Fin m) : (PVLang 0).Term (Fin m ⊕ Fin 0) := Term.var (Sum.inl r)

private theorem isQF_rel' {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLe pvId t₁ t₂).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_lt' {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLt pvId t₁ t₂).IsQF :=
  (isQF_rel' _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem isQF_eq' {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (t₁ =' t₂ : (PVLang 0).Formula (Fin m)).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem pv0_zero_lt_one :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvZero 0)) (![] : Fin 0 → M),
        Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] :=
  pv0_zero_le _

private theorem pv0_succ_zero :
    Structure.funMap (pvId.onFunction (pvSucc 0))
      ![Structure.funMap (pvId.onFunction (pvZero 0)) (![] : Fin 0 → M) ] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvSuccT pvId (pvZeroT pvId : (PVLang 0).Term (Fin 0 ⊕ Fin 0)) =' pvOneT pvId)
    (isQF_eq' _ _) (fun _ => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT,
        realize_pvZeroT, realize_pvOneT, pv0_nat_fun', pvSucc_fn, pvZero_fn, pvOne_fn,
        Matrix.cons_val_fin_one]) Fin.elim0
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT, realize_pvFuncT1,
    realize_pvZeroT, realize_pvOneT] using h

private theorem pv0_add_one (a : M) :
    Structure.funMap (pvId.onFunction (pvAdd 0))
      ![a, Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] =
      Structure.funMap (pvId.onFunction (pvSucc 0)) ![a] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvAdd 0) ![fv 0, pvOneT pvId] =' pvSuccT pvId (fv 0)) (isQF_eq' _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvOneT,
        realize_pvSuccT, fv, Term.realize, Sum.elim_inl, pv0_nat_fun', pvAdd_fn,
        pvOne_fn, pvSucc_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one])
    ![a]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, realize_pvOneT,
    realize_pvSuccT, realize_pvFuncT1, fv, Term.realize, Sum.elim_inl,
      Matrix.cons_val_fin_one] using h

private theorem pv0_sub_lt_iff {a j d : M}
    (haj : Structure.RelMap (pvId.onRelation PVRel.le) ![a, j]) :
    (Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a], d] ∧
      Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ≠ d) ↔
    (Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d]) := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 0) (fv 1) ⟹
      ((pvLt pvId (pvFuncT pvId (pvSub 0) ![fv 1, fv 0]) (fv 2) ⟹
          pvLt pvId (fv 1) (pvFuncT pvId (pvAdd 0) ![fv 0, fv 2])) ⊓
        (pvLt pvId (fv 1) (pvFuncT pvId (pvAdd 0) ![fv 0, fv 2]) ⟹
          pvLt pvId (pvFuncT pvId (pvSub 0) ![fv 1, fv 0]) (fv 2))))
    ((isQF_rel' _ _).imp (((isQF_lt' _ _).imp (isQF_lt' _ _)).inf
      ((isQF_lt' _ _).imp (isQF_lt' _ _))))
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvLt, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel',
        pv0_nat_fun', pvSub_fn, pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      intro h01; constructor <;> omega) ![a, j, d]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvLt, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact ⟨(h haj).1, (h haj).2⟩

private theorem pv0_sub_sub_eq_sub_add (j a d : M) :
    Structure.funMap (pvId.onFunction (pvSub 0))
      ![Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a], d] =
      Structure.funMap (pvId.onFunction (pvSub 0))
        ![j, Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d] ] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSub 0) ![pvFuncT pvId (pvSub 0) ![fv 0, fv 1], fv 2] ='
      pvFuncT pvId (pvSub 0) ![fv 0, pvFuncT pvId (pvAdd 0) ![fv 1, fv 2] ])
    (isQF_eq' _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_fun', pvSub_fn, pvAdd_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Nat.sub_sub _ _ _) ![j, a, d]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT2, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h

private theorem pv0_le_sub_iff {a j d : M}
    (haj : Structure.RelMap (pvId.onRelation PVRel.le) ![a, j]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
        ![d, Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ] ↔
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d], j] := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 0) (fv 1) ⟹
      ((pvLe pvId (fv 2) (pvFuncT pvId (pvSub 0) ![fv 1, fv 0]) ⟹
          pvLe pvId (pvFuncT pvId (pvAdd 0) ![fv 0, fv 2]) (fv 1)) ⊓
        (pvLe pvId (pvFuncT pvId (pvAdd 0) ![fv 0, fv 2]) (fv 1) ⟹
          pvLe pvId (fv 2) (pvFuncT pvId (pvSub 0) ![fv 1, fv 0]))))
    ((isQF_rel' _ _).imp (((isQF_rel' _ _).imp (isQF_rel' _ _)).inf
      ((isQF_rel' _ _).imp (isQF_rel' _ _))))
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun',
        pvSub_fn, pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro h01; constructor <;> omega) ![a, j, d]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact ⟨(h haj).1, (h haj).2⟩

private theorem pv0_pow2Cap_allen_bounds {x k : M}
    (hk : Structure.RelMap (pvId.onRelation PVRel.le)
      ![k, Structure.funMap (pvId.onFunction (pvBitLen 0))
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ]) :
    let t2p1 := Structure.funMap (pvId.onFunction (pvAdd 0))
      ![Structure.funMap (pvId.onFunction (pvMul 0))
          ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
        Structure.funMap (pvId.onFunction (pvOne 0)) ![] ]
    let capX := Structure.funMap (pvId.onFunction (pvSmash 0)) ![t2p1, t2p1]
    Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, t2p1],
          Structure.funMap (pvId.onFunction (pvBitLen 0)) ![capX] ] ∧
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![k, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![t2p1] ] := by
  let t2p1T : (PVLang 0).Term (Fin 2 ⊕ Fin 0) :=
    pvFuncT pvId (pvAdd 0)
      ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], fv 0], pvOneT pvId]
  let capXT : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId (pvSmash 0) ![t2p1T, t2p1T]
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 1) (pvBitLenT pvId (pvBitLenT pvId (fv 0))) ⟹
      (pvLe pvId (pvFuncT pvId (pvPow2Cap 0) ![fv 1, t2p1T]) (pvBitLenT pvId capXT) ⊓
        pvLe pvId (fv 1) (pvBitLenT pvId t2p1T)))
    ((isQF_rel' _ _).imp ((isQF_rel' _ _).inf (isQF_rel' _ _))) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLe, realize_pvBitLenT, realize_pvFuncT2, realize_pvFuncT0,
        realize_pvOneT, t2p1T, capXT, fv, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun',
        pvBitLen_fn, pvPow2Cap_fn, pvSmash_fn, pvAdd_fn, pvMul_fn, pvConst_fn, pvOne_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pvPow2CapFn_eq]
      intro hkv
      have hsz1 : (v 0).size ≤ 2 * v 0 + 1 := by
        have hlt : (v 0).size ≤ v 0 := Nat.size_le.mpr Nat.lt_two_pow_self
        omega
      have hsz2 : (v 0).size.size ≤ (2 * v 0 + 1).size := Nat.size_le_size hsz1
      have hmin : min (v 1) (2 * v 0 + 1).size = v 1 := Nat.min_eq_left (le_trans hkv hsz2)
      rw [hmin]
      refine ⟨?_, le_trans hkv hsz2⟩
      have hpow_le : 2 ^ v 1 ≤ 2 ^ (v 0).size.size := Nat.pow_le_pow_right (by omega) hkv
      have h2sz : 2 ^ (v 0).size.size ≤ 2 * (v 0).size + 1 := by
        by_cases h0 : (v 0).size = 0
        · simp [h0]
        · have hpos : 0 < (v 0).size.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h0)
          have hlo : 2 ^ ((v 0).size.size - 1) ≤ (v 0).size := Nat.lt_size.mp (by omega)
          have hpw : 2 ^ (v 0).size.size = 2 * 2 ^ ((v 0).size.size - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          omega
      have h2p1 : (v 0).size + 1 ≤ (2 * v 0 + 1).size := by
        have hlt : (v 0).size < (2 * v 0 + 1).size := by
          rw [Nat.lt_size]
          by_cases hz : v 0 = 0
          · simp [hz]
          · have hpos : 0 < (v 0).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hz)
            have hlo : 2 ^ ((v 0).size - 1) ≤ v 0 := Nat.lt_size.mp (by omega)
            have hpw : 2 ^ (v 0).size = 2 * 2 ^ ((v 0).size - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            omega
        omega
      have hsm : (2 * v 0 + 1).size * (2 * v 0 + 1).size <
          (2 ^ ((2 * v 0 + 1).size * (2 * v 0 + 1).size)).size := by
        rw [Nat.lt_size]
      have hsq : 2 * (v 0).size + 1 ≤ (2 * v 0 + 1).size * (2 * v 0 + 1).size + 1 := by
        have hmul : ((v 0).size + 1) * ((v 0).size + 1) ≤
            (2 * v 0 + 1).size * (2 * v 0 + 1).size := Nat.mul_le_mul h2p1 h2p1
        nlinarith
      omega) ![x, k]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_pvLe,
    realize_pvBitLenT, realize_pvFuncT2, realize_pvFuncT0, realize_pvOneT, t2p1T,
      capXT,
    fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hk

end BBHelpers

/-- Helper: `TPV 0 + LIND(sΣ^b_{i+1}, b)` models `BB(sΣ^b_{i+1}, b)` for every `i : ℕ` and every
valid bound `b`. -/
theorem tpv_lind_strict_proves_bb_strict {b : PVFunc 0 1} (hb : IsValidBound b) (i : ℕ)
    {M : Type} [(PVLang 0).Structure M]
    [hM : M ⊨ (TPV 0 ∪ lindBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ))] :
    M ⊨ bbBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ) := by
  have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
  refine ⟨fun τ hτ => ?_⟩
  rcases hτ with ⟨m, φ, hφ, rfl⟩
  cases hφ with
  | @bdEx _ _ s φ0 hφ0 =>
    rw [realize_bbBAxiom]
    intro p x t
    dsimp only
    intro hprem
    -- Uniformly bound `s(p, j, y)` over `y ≤ t` and `j ≤ b(|x|)` by `sB(p, t, x)`.
    let s1 : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
      s.relabel (Sum.map (fun r : Fin m => r.castSucc) id)
    obtain ⟨sB1, hsB1⟩ := exists_pvTerm_monotone_bound s1 (Term.var (Sum.inl (Fin.last m)))
    let sB1' : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
      sB1.relabel (Sum.map (fun r : Fin (m + 1) => r.castSucc) id)
    obtain ⟨sB, hsB⟩ := exists_pvTerm_monotone_bound sB1'
      (pvFuncT pvId b ![pvBitLenT pvId (Term.var (Sum.inl (Fin.last (m + 1))))])
    -- Build strict `sΣ^b_{i+1}` invariant `inv(p, x, t, u)` encoding sequences `(w, z)` of length
    -- `u`
    -- witnessing `φ0(p, j, w_j, z_j)` for all `j < u`.
    let xT : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
      Term.var (Sum.inl (Fin.castSucc (Fin.last m)))
    let tT : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last (m + 1)))
    let sBT : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
      sB.relabel (fun a => match a with
        | Sum.inl r =>
          Sum.inl (Fin.lastCases (Fin.castSucc (Fin.last m))
            (fun r1 => Fin.lastCases (Fin.last (m + 1)) (fun r2 => r2.castSucc.castSucc) r1) r)
        | Sum.inr j => j.elim0)
    let wBT := pvFuncT pvId (pvSeqBound 0) ![xT, tT]
    let zBT := pvFuncT pvId (pvSeqBound 0) ![xT, sBT]
    let pBT := pvFuncT pvId (pvPairBound 0) ![wBT, zBT]
    let qVar : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) := Term.var (Sum.inr 1)
    let uVar : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) := Term.var (Sum.inr 0)
    let wT := pvFuncT pvId (pvFst 0) ![qVar]
    let zT := pvFuncT pvId (pvSnd 0) ![qVar]
    let qfHdr : (PVLang 0).BoundedFormula (Fin (m + 2)) 2 :=
      (pvFuncT pvId (pvSeqIs 0) ![wT] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqIs 0) ![zT] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![wT] =' uVar) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![zT] =' uVar) ⊓
      pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![wT]) (liftTerm1 tT) ⊓
      pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![zT]) (liftTerm1 sBT)
    have hqfHdr : qfHdr.IsQF :=
      (((((BoundedFormula.IsAtomic.equal _ _).isQF.inf
        (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        (BoundedFormula.IsAtomic.rel _ _).isQF).inf (BoundedFormula.IsAtomic.rel _ _).isQF
    let jVar3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) := Term.var (Sum.inr 2)
    let wj3 := pvSeqGetT pvId (liftTerm1 wT) jVar3
    let zj3 := pvSeqGetT pvId (liftTerm1 zT) jVar3
    let subS : Fin m ⊕ Fin 2 → (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc.castSucc))
        (Fin.lastCases wj3 (fun _ => jVar3))
    let subC : Fin m ⊕ Fin 3 → (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc.castSucc))
        (Fin.lastCases zj3 (Fin.lastCases wj3 (fun _ => jVar3)))
    let guardJ : (PVLang 0).BoundedFormula (Fin (m + 2)) 3 :=
      pvLe pvId wj3 (liftTerm1 (liftTerm1 tT)) ⊓ pvLe pvId zj3 (s.subst subS)
    have hguardJ : guardJ.IsQF :=
      (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
    obtain ⟨conjJ, hconjJ, hconjJEq⟩ :=
      strict_guard_and guardJ hguardJ (substVar subC φ0) (isStrictBArith_substVar hφ0 subC)
    obtain ⟨impJ, himpJ, himpJEq⟩ :=
      strict_guard_imp (pvLt pvId jVar3 (liftTerm1 uVar))
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not)
        conjJ hconjJ
    obtain ⟨allJ, hallJ, hallJEq⟩ := strict_bSbdAll_of_pi hb (liftTerm1 xT) impJ himpJ
    obtain ⟨bodyQ, hbodyQ, hbodyQEq⟩ := strict_guard_and qfHdr hqfHdr allJ hallJ
    let inv : (PVLang 0).BoundedFormula (Fin (m + 2)) 1 := bdEx pvId pBT bodyQ
    have hinv : IsStrictSigmaB (i + 1) inv := .bdEx pBT hbodyQ
    let pv : Fin (m + 2) → M := Fin.snoc (Fin.snoc p x) t
    let sBVal := sB.realize (Sum.elim (Fin.snoc (Fin.snoc p t) x) Fin.elim0)
    have hsBT_val : ∀ u : M, sBT.realize (Sum.elim pv ![u]) = sBVal := fun _ => by
      dsimp only [sBT]
      rw [Term.realize_relabel]
      congr 1; ext (r | j)
      · refine Fin.lastCases ?_ (fun r1 => Fin.lastCases ?_ (fun r2 => ?_) r1) r
        · simp [pv]
        · simp [pv]
        · simp [pv]
      · exact j.elim0
    have hs_le_sB : ∀ (j y : M),
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![j, Structure.funMap (pvId.onFunction b)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] →
        Structure.RelMap (pvId.onRelation PVRel.le) ![y, t] →
        Structure.RelMap (pvId.onRelation PVRel.le) ![s.realize (Sum.elim p ![j, y]), sBVal] :=
      fun j y hj hy => by
        have h1 := hsB1 M (Fin.snoc p t) ![j] y (by simpa [Term.realize] using hy)
        have h2 := hsB M (Fin.snoc (Fin.snoc p t) x) Fin.elim0 j
          (by simpa [realize_pvBitLenT, realize_pvFuncT1, Term.realize] using hj)
        have hs1_eq : s1.realize (Sum.elim (Fin.snoc p t) (Fin.snoc ![j] y)) =
            s.realize (Sum.elim p ![j, y]) := by
          dsimp only [s1]
          rw [Term.realize_relabel]
          congr 1; ext (a | r)
          · simp
          · fin_cases r <;> rfl
        have hsB1'_eq :
            sB1'.realize (Sum.elim (Fin.snoc (Fin.snoc p t) x) (Fin.snoc Fin.elim0 j)) =
            sB1.realize (Sum.elim (Fin.snoc p t) ![j]) := by
          dsimp only [sB1']
          rw [Term.realize_relabel]
          congr 1; ext (a | r)
          · simp
          · fin_cases r; rfl
        rw [hs1_eq] at h1
        rw [hsB1'_eq] at h2
        exact pv0_le_trans h1 h2
    have himpR : ∀ (u q j : M),
        impJ.Realize pv (Fin.snoc (Fin.snoc ![u] q) j) ↔
          ((Structure.RelMap (pvId.onRelation PVRel.le) ![j, u] ∧ j ≠ u) →
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                  ![Structure.funMap (pvId.onFunction (pvFst 0)) ![q], j], t] ∧
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                  ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![q], j],
                s.realize (Sum.elim p ![j,
                  Structure.funMap (pvId.onFunction (pvSeqGet 0))
                    ![Structure.funMap (pvId.onFunction (pvFst 0)) ![q], j] ])] ∧
            φ0.Realize p ![j,
              Structure.funMap (pvId.onFunction (pvSeqGet 0))
                ![Structure.funMap (pvId.onFunction (pvFst 0)) ![q], j],
              Structure.funMap (pvId.onFunction (pvSeqGet 0))
                ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![q], j] ]) := fun u q j => by
      rw [← himpJEq M pv (Fin.snoc (Fin.snoc ![u] q) j), BoundedFormula.realize_imp, realize_pvLt,
        ← hconjJEq M pv (Fin.snoc (Fin.snoc ![u] q) j), BoundedFormula.realize_inf,
        BoundedFormula.realize_inf, realize_pvLe, realize_pvLe, realize_substVar,
          Term.realize_subst]
      have hwj3 : wj3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) =
          Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvFst 0)) ![q], j] := by
        dsimp only [wj3]
        rw [realize_pvSeqGetT, realize_liftTerm1]
        simp [wT, realize_pvFuncT1, qVar, jVar3]
      have hzj3 : zj3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) =
          Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![q], j] := by
        dsimp only [zj3]
        rw [realize_pvSeqGetT, realize_liftTerm1]
        simp [zT, realize_pvFuncT1, qVar, jVar3]
      have hsubS : (fun a => (subS a).realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j))) =
          Sum.elim p ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvFst 0)) ![q], j] ] := by
        ext (a | r)
        · simp [subS, pv]
        · fin_cases r
          · change jVar3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) = j
            simp [jVar3]
          · change wj3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) = _
            exact hwj3
      have hsubC1 : (fun a => (subC (Sum.inl a)).realize
          (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j))) = p := by
        ext a; simp [subC, pv]
      have hsubC2 : (fun r => (subC (Sum.inr r)).realize
          (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j))) =
          ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![Structure.funMap (pvId.onFunction (pvFst 0)) ![q], j],
            Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![q], j] ] := by
        ext r
        fin_cases r
        · change jVar3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) = j
          simp [jVar3]
        · change wj3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) = _
          exact hwj3
        · change zj3.realize (Sum.elim pv (Fin.snoc (Fin.snoc ![u] q) j)) = _
          exact hzj3
      rw [hwj3, hzj3, hsubS, hsubC1, hsubC2, realize_liftTerm1, realize_liftTerm1,
        realize_liftTerm1]
      simp [jVar3, uVar, tT, pv, Term.realize, and_assoc]
    have hinv_real : ∀ u : M,
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![u, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] →
        (inv.Realize pv ![u] ↔
          ∃ w z : M,
            Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![w] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![z] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w] = u ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![z] = u ∧
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![w], t] ∧
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![z], sBVal] ∧
            ∀ j : M,
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![j, Structure.funMap (pvId.onFunction b)
                  ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] →
              (Structure.RelMap (pvId.onRelation PVRel.le) ![j, u] ∧ j ≠ u) →
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j], t] ∧
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![z, j],
                  s.realize (Sum.elim p ![j,
                    Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j] ])] ∧
              φ0.Realize p ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j],
                Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![z, j] ]) := fun u hu => by
      rw [realize_bdEx]
      constructor
      · rintro ⟨q, _, hq⟩
        rw [← hbodyQEq M pv (Fin.snoc ![u] q), BoundedFormula.realize_inf,
          ← hallJEq M pv (Fin.snoc ![u] q), realize_bSbdAll] at hq
        obtain ⟨hhdr, hall⟩ := hq
        simp only [qfHdr, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_pvLe,
          realize_pvFuncT1, realize_pvOneT, realize_liftTerm1, wT, zT, qVar, uVar, tT, pv,
          hsBT_val, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last] at hhdr
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hhdr
        refine ⟨_, _, h1, h2, h3, h4, h5, h6, fun j hj => ?_⟩
        have hbx_eq : (pvFuncT pvId b ![pvBitLenT pvId (liftTerm1 xT)]).realize
            (Sum.elim pv (Fin.snoc ![u] q)) =
            Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] := by
          rw [realize_pvFuncT1, realize_pvBitLenT, realize_liftTerm1]
          simp [xT, pv]
        have hj' : Structure.RelMap (pvId.onRelation PVRel.le)
            ![j, (pvFuncT pvId b ![pvBitLenT pvId (liftTerm1 xT)]).realize
              (Sum.elim pv (Fin.snoc ![u] q))] := by
          rwa [hbx_eq]
        exact (himpR u q j).mp (hall j hj')
      · rintro ⟨w, z, h1, h2, h3, h4, h5, h6, hall⟩
        let q := Structure.funMap (pvId.onFunction (pvPair 0)) ![w, z]
        have hw_le : Structure.RelMap (pvId.onRelation PVRel.le)
            ![w, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![x, t] ] :=
          pv0_seq_le_bound h1 (by rw [h3]; exact hu) h5
        have hz_le : Structure.RelMap (pvId.onRelation PVRel.le)
            ![z, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![x, sBVal] ] :=
          pv0_seq_le_bound h2 (by rw [h4]; exact hu) h6
        refine ⟨q, ?_, ?_⟩
        · have hpb : pBT.realize (Sum.elim pv ![u]) =
              Structure.funMap (pvId.onFunction (pvPairBound 0))
                ![Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![x, t],
                  Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![x, sBVal] ] := by
            simp [pBT, wBT, zBT, realize_pvFuncT2, xT, tT, pv, hsBT_val, Term.realize]
          rw [hpb]; exact pv0_pair_le_bound hw_le hz_le
        · rw [← hbodyQEq M pv (Fin.snoc ![u] q), BoundedFormula.realize_inf,
            ← hallJEq M pv (Fin.snoc ![u] q), realize_bSbdAll]
          refine ⟨?_, fun j hj => ?_⟩
          · have hq1 : (Fin.snoc (α := fun _ => M) ![u] q) 1 = q := by simp
            have hq0 : (Fin.snoc (α := fun _ => M) ![u] q) 0 = u := by simp
            simp only [qfHdr, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
              realize_pvLe, realize_pvFuncT1, realize_pvOneT, realize_liftTerm1, wT, zT, qVar,
              uVar, tT, pv, hsBT_val, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
              hq1, hq0, q, pv0_fst_pair, pv0_snd_pair]
            exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          · have hbx_eq : (pvFuncT pvId b ![pvBitLenT pvId (liftTerm1 xT)]).realize
                (Sum.elim pv (Fin.snoc ![u] q)) =
                Structure.funMap (pvId.onFunction b)
                  ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] := by
              rw [realize_pvFuncT1, realize_pvBitLenT, realize_liftTerm1]
              simp [xT, pv]
            have hj' : Structure.RelMap (pvId.onRelation PVRel.le)
                ![j, Structure.funMap (pvId.onFunction b)
                  ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] := by
              rwa [hbx_eq] at hj
            rw [himpR u q j]
            simpa only [q, pv0_fst_pair, pv0_snd_pair] using hall j hj'
    have hlind := (realize_lindBAxiom pvId b inv).mp
      (hM.realize_of_mem _ (Or.inr ⟨m + 2, inv, hinv, rfl⟩)) pv x
    dsimp only at hlind
    have hbase : inv.Realize pv ![Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] := by
      rw [hinv_real _ (pv0_zero_le _)]
      exact ⟨_, _, pv0_seqIs_empty, pv0_seqIs_empty, pv0_seqLen_empty, pv0_seqLen_empty,
        by rw [pv0_seqMax_empty]; exact pv0_zero_le _,
        by rw [pv0_seqMax_empty]; exact pv0_zero_le _,
        fun j _ hlt => (pv0_not_lt_zero j hlt).elim⟩
    have hstep : ∀ u : M,
        (Structure.RelMap (pvId.onRelation PVRel.le)
            ![u, Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
          u ≠ Structure.funMap (pvId.onFunction b)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]) →
        inv.Realize pv ![u] →
        inv.Realize pv ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![u] ] := by
      intro u hu hiu
      have hu_len : Structure.RelMap (pvId.onRelation PVRel.le)
          ![u, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] :=
        pv0_le_trans hu.1 (pv0_b_le_id hb _)
      have hu1_len : Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![u],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] :=
        pv0_le_trans (pv0_succ_le_of_lt hu) (pv0_b_le_id hb _)
      obtain ⟨w, z, h1, h2, h3, h4, h5, h6, hall⟩ := (hinv_real u hu_len).mp hiu
      obtain ⟨y, hy, hφy⟩ := hprem u hu.1
      obtain ⟨zv, hzv, hφ0y⟩ := (realize_bdEx pvId s φ0 p ![u, y]).mp hφy
      rw [hinv_real _ hu1_len]
      refine ⟨Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![w, y],
        Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![z, zv],
        pv0_seqIs_ext w y, pv0_seqIs_ext z zv,
        by rw [pv0_seqLen_ext, h3], by rw [pv0_seqLen_ext, h4],
        pv0_seqMax_ext_le h5 hy, pv0_seqMax_ext_le h6 (pv0_le_trans hzv (hs_le_sB u y hu.1 hy)),
        fun j hj hjlt => ?_⟩
      have hju := pv0_le_of_lt_succ hjlt
      by_cases heq : j = u
      · subst heq
        have hgw : Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![w, y], j] = y := by
          rw [← h3]; exact pv0_seqGet_ext_last w y
        have hgz : Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![z, zv], j] = zv := by
          rw [← h4]; exact pv0_seqGet_ext_last z zv
        have hsnoc3 : Fin.snoc ![j, y] zv = ![j, y, zv] := by ext r; fin_cases r <;> rfl
        rw [hsnoc3] at hφ0y
        rw [hgw, hgz]; exact ⟨hy, hzv, hφ0y⟩
      · have hgw : Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![w, y], j] =
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j] :=
          pv0_seqGet_ext_lt (by rw [h3]; exact ⟨hju, heq⟩)
        have hgz : Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![z, zv], j] =
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![z, j] :=
          pv0_seqGet_ext_lt (by rw [h4]; exact ⟨hju, heq⟩)
        rw [hgw, hgz]; exact hall j hj ⟨hju, heq⟩
    obtain ⟨w, z, _, _, hlenw, _, _, _, hall⟩ := (hinv_real _ (pv0_b_le_id hb _)).mp
      (hlind ⟨hbase, hstep⟩)
    obtain ⟨yLast, _, hφLast⟩ := hprem _ (pv0_le_refl _)
    refine ⟨Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![w, yLast], fun j hj => ?_⟩
    by_cases heq : j = Structure.funMap (pvId.onFunction b)
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]
    · rw [heq]
      have hgw : Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![w, yLast],
            Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] = yLast := by
        rw [← hlenw]; exact pv0_seqGet_ext_last w yLast
      rwa [hgw]
    · have hgw : Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![w, yLast], j] =
          Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j] :=
        pv0_seqGet_ext_lt (by rw [hlenw]; exact ⟨hj, heq⟩)
      rw [hgw, realize_bdEx]
      obtain ⟨_, hz, h0⟩ := hall j hj ⟨hj, heq⟩
      have hsnoc3 : Fin.snoc ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j] ]
          (Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![z, j]) =
          ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j],
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![z, j] ] := by
        ext r; fin_cases r <;> rfl
      exact ⟨Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![z, j], hz, by rwa [hsnoc3]⟩

/-- **Theorem (`theoremllindprovesbb`, `preliminaries.tex:123-143`)**: For all `i ≥ 0` and any
valid bound `b`, `T^i_2 + LIND(sΣ^b_{i+1}, b) ⊢ BB(bΣ^b_{i+1}, b)`. -/
theorem theorem_llind_proves_bb {b : PVFunc 0 1} (hb : IsValidBound b) (i : ℕ) :
    ∀ σ ∈ bbBScheme pvId b (fun {_} φ => IsBSigmaB b (i + 1) φ),
      (T2 i ∪ lindBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ)) ⊨ᵇ σ := by
  intro σ hσ
  rcases hσ with ⟨m, φ, hφ, rfl⟩
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 :=
    Theory.Model.mono M.is_model (Set.subset_union_of_subset_left Set.subset_union_left _)
  have hMlind :
      M.Carrier ⊨ (TPV 0 ∪ lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) (fun h => M.is_model.realize_of_mem _ (Or.inr h))⟩
  have hBBStrict : M.Carrier ⊨ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ) :=
    tpv_lind_strict_proves_bb_strict hb i (M := M.Carrier)
  have hMBB : M.Carrier ⊨ (TPV 0 ∪ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) (hBBStrict.realize_of_mem _)⟩
  obtain ⟨ψ, hψ, hEq⟩ := prop_bd_exchange hb φ hφ
  have hbbψ := (realize_bbBAxiom pvId b ψ).mp (hBBStrict.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩)
  rw [realize_bbBAxiom]
  intro p x t
  dsimp only
  intro hprem
  obtain ⟨w, hw⟩ := hbbψ p x t (fun j hj => by
    obtain ⟨y, hy, hφy⟩ := hprem j hj
    exact ⟨y, hy, (hEq M.Carrier p ![j, y]).mp hφy⟩)
  exact ⟨w, fun j hj => (hEq M.Carrier p ![j, _]).mpr (hw j hj)⟩

/-- **Theorem (`theoremsotprovesbb1`, `preliminaries.tex:117-119`, Buss 1985 Thm. 14)**:
For all `i ≥ 0`, `S^{i+1}_2 ⊢ BB(Σ^b_{i+1})`. -/
theorem theorem_sot_proves_bb1 (i : ℕ) :
    ∀ σ ∈ bbScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ), S2 (i + 1) ⊨ᵇ σ := by
  intro σ hσ
  rcases hσ with ⟨m, φ, hφ, rfl⟩
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
  have hMlind : M.Carrier ⊨ (TPV 0 ∪ lindBScheme pvId (pvIdFn 0)
      (fun {_} χ => IsStrictSigmaB (i + 1) χ)) := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with h0 | ⟨m', χ, hχ, rfl⟩
    · exact hM0.realize_of_mem _ h0
    · exact M.is_model.realize_of_mem _ (Or.inr ⟨m', χ, hχ.isBArith, rfl⟩)
  have hBBStrict : M.Carrier ⊨ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ) :=
    tpv_lind_strict_proves_bb_strict isValidBound_pvIdFn i (M := M.Carrier)
  have hMBB : M.Carrier ⊨ (TPV 0 ∪ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) (hBBStrict.realize_of_mem _)⟩
  obtain ⟨ψ, hψ, hEq⟩ := prop_exchange φ hφ
  have hbbψ := (realize_bbBAxiom pvId (pvIdFn 0) ψ).mp (hBBStrict.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩)
  rw [realize_bbBAxiom]
  intro p x t
  dsimp only
  intro hprem
  obtain ⟨w, hw⟩ := hbbψ p x t (fun j hj => by
    obtain ⟨y, hy, hφy⟩ := hprem j hj
    exact ⟨y, hy, (hEq M.Carrier p ![j, y]).mp hφy⟩)
  exact ⟨w, fun j hj => (hEq M.Carrier p ![j, _]).mpr (hw j hj)⟩

/-- **Sharp-domain witness for `prop:axioms` (`preliminaries.tex:60-66`)**:
Unlike `IND(Σ^b_0)` (already proved by `PV_1`), adding `MIN(Σ^b_0)` to `PV_1` proves `MIN(sΣ^b_1)`,
hence `IND(sΣ^b_1)`, `BB(sΣ^b_1)`, and the full theory `T^1_2` (`IND(Σ^b_1)`). Thus `i ≥ 1` is
sharp in `prop:axioms`. -/
theorem pv1_min_sigma0_proves_T1 :
    ∀ σ ∈ T2 1, (TPV 0 ∪ minScheme pvId (fun {_} φ => IsSigmaB 0 φ)) ⊨ᵇ σ := by
  have hlex : ∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (k y tB : M),
      Structure.RelMap (pvId.onRelation PVRel.le) ![y, tB] →
      let z := Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvMul 0))
            ![k, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y]
      Structure.funMap (pvId.onFunction (pvDiv 0))
          ![z, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ] = k ∧
        Structure.funMap (pvId.onFunction (pvMod 0))
          ![z, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ] = y := by
    intro M _ _ k y tB hy
    let sB : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := pvSuccT pvId (fv 2)
    let zT : (PVLang 0).Term (Fin 3 ⊕ Fin 0) :=
      pvFuncT pvId (pvAdd 0) ![pvFuncT pvId (pvMul 0) ![fv 0, sB], fv 1]
    have h := pv0_fact (M := M)
      (pvLe pvId (fv 1) (fv 2) ⟹
        ((pvFuncT pvId (pvDiv 0) ![zT, sB] =' fv 0) ⊓
          (pvFuncT pvId (pvMod 0) ![zT, sB] =' fv 1)))
      ((isQF_rel' _ _).imp ((isQF_eq' _ _).inf (isQF_eq' _ _))) (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_pvLe, BoundedFormula.realize_bdEqual, zT, sB, realize_pvSuccT, realize_pvFuncT2,
          fv, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvAdd_fn,
          pvMul_fn, pvSucc_fn, pvDiv_fn, pvMod_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        intro h12
        have hlt : v 1 < v 2 + 1 := by omega
        constructor
        · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
        · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]) ![k, y, tB]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_pvLe, BoundedFormula.realize_bdEqual, zT, sB, realize_pvSuccT, realize_pvFuncT2,
      fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    exact h hy
  have hlex_lt : ∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (k₁ y₁ k₂ y₂ tB : M),
      Structure.RelMap (pvId.onRelation PVRel.le) ![y₁, tB] →
      (Structure.RelMap (pvId.onRelation PVRel.le) ![k₁, k₂] ∧ k₁ ≠ k₂) →
      let z₁ := Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvMul 0))
            ![k₁, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y₁]
      let z₂ := Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvMul 0))
            ![k₂, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y₂]
      Structure.RelMap (pvId.onRelation PVRel.le) ![z₁, z₂] ∧ z₁ ≠ z₂ := by
    intro M _ _ k₁ y₁ k₂ y₂ tB hy₁ hlt
    let sB : (PVLang 0).Term (Fin 5 ⊕ Fin 0) := pvSuccT pvId (fv 4)
    let z₁T := pvFuncT pvId (pvAdd 0) ![pvFuncT pvId (pvMul 0) ![fv 0, sB], fv 1]
    let z₂T := pvFuncT pvId (pvAdd 0) ![pvFuncT pvId (pvMul 0) ![fv 2, sB], fv 3]
    have h := pv0_fact (M := M)
      ((pvLe pvId (fv 1) (fv 4) ⊓ pvLt pvId (fv 0) (fv 2)) ⟹ pvLt pvId z₁T z₂T)
      (((isQF_rel' _ _).inf (isQF_lt' _ _)).imp (isQF_lt' _ _)) (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_pvLe, realize_pvLt, z₁T, z₂T, sB, realize_pvSuccT, realize_pvFuncT2,
          fv, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvAdd_fn, pvMul_fn,
          pvSucc_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rintro ⟨h1, h2, h3⟩
        have hlt' : v 0 + 1 ≤ v 2 := by omega
        have hmul : (v 0 + 1) * (v 4 + 1) ≤ v 2 * (v 4 + 1) := Nat.mul_le_mul_right _ hlt'
        exact ⟨by nlinarith, by nlinarith⟩) ![k₁, y₁, k₂, y₂, tB]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_pvLe, realize_pvLt, z₁T, z₂T, sB, realize_pvSuccT, realize_pvFuncT2,
        fv,
      Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h
    exact h ⟨hy₁, hlt⟩
  intro σ hσ
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
  have hMinStrict : M.Carrier ⊨ minScheme pvId (fun {_} φ => IsStrictSigmaB 1 φ) := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with ⟨m, φ, hφ, rfl⟩
    cases hφ with
    | @bdEx _ _ s φ0 hφ0 =>
      cases hφ0 with
      | zero hsb =>
        rw [realize_minAxiom]
        intro p x hφx
        obtain ⟨y₀, hy₀, hφ0x⟩ := (realize_bdEx pvId s φ0 p ![x]).mp hφx
        let s1 : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
          s.relabel (Sum.map (fun r : Fin m => r.castSucc) id)
        obtain ⟨sB, hsB⟩ := exists_pvTerm_monotone_bound s1 (Term.var (Sum.inl (Fin.last m)))
        let tB := sB.realize (Sum.elim (Fin.snoc p x) Fin.elim0)
        let sBT : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
          pvSuccT pvId (Term.var (Sum.inl (Fin.last (m + 1))))
        let kT : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
          pvFuncT pvId (pvDiv 0) ![Term.var (Sum.inr 0), sBT]
        let yT : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
          pvFuncT pvId (pvMod 0) ![Term.var (Sum.inr 0), sBT]
        let sub1 : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
          Sum.elim (fun r => Term.var (Sum.inl r.castSucc.castSucc)) (fun _ => kT)
        let sub2 : Fin m ⊕ Fin 2 → (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
          Sum.elim (fun r => Term.var (Sum.inl r.castSucc.castSucc))
            (Fin.lastCases yT (fun _ => kT))
        let θ : (PVLang 0).BoundedFormula (Fin (m + 2)) 1 :=
          pvLe pvId yT (s.subst sub1) ⊓ substVar sub2 φ0
        have hθ : IsSigmaB 0 θ :=
          IsBArith.zero ((IsSharpBounded.of_isQF (BoundedFormula.IsAtomic.rel _ _).isQF).inf
            (isSharpBounded_substVar hsb sub2))
        let params : Fin (m + 2) → M.Carrier := Fin.snoc (Fin.snoc p x) tB
        have hsnoc2 : ∀ a b : M.Carrier, Fin.snoc ![a] b = ![a, b] := fun a b => by
          ext r; fin_cases r <;> rfl
        have hθ_real : ∀ (k y : M.Carrier),
            Structure.RelMap (pvId.onRelation PVRel.le) ![y, tB] →
            (θ.Realize params ![Structure.funMap (pvId.onFunction (pvAdd 0))
              ![Structure.funMap (pvId.onFunction (pvMul 0))
                  ![k, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y] ] ↔
            Structure.RelMap (pvId.onRelation PVRel.le) ![y, s.realize (Sum.elim p ![k])] ∧
              φ0.Realize p ![k, y]) := fun k y hy => by
          let z := Structure.funMap (pvId.onFunction (pvAdd 0))
            ![Structure.funMap (pvId.onFunction (pvMul 0))
                ![k, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y]
          obtain ⟨hdiv, hmod⟩ := hlex k y tB hy
          rw [BoundedFormula.realize_inf, realize_pvLe, realize_substVar, Term.realize_subst]
          have hkT : kT.realize (Sum.elim params ![z]) = k := by
            simpa [kT, sBT, params, realize_pvSuccT, realize_pvFuncT2, realize_pvFuncT1,
              Term.realize] using
              hdiv
          have hyT : yT.realize (Sum.elim params ![z]) = y := by
            simpa [yT, sBT, params, realize_pvSuccT, realize_pvFuncT2, realize_pvFuncT1,
              Term.realize] using
              hmod
          change (Structure.RelMap (pvId.onRelation PVRel.le)
              ![yT.realize (Sum.elim params ![z]),
                s.realize (fun a => (sub1 a).realize (Sum.elim params ![z]))] ∧
            φ0.Realize (fun a => (sub2 (Sum.inl a)).realize (Sum.elim params ![z]))
              (fun j => (sub2 (Sum.inr j)).realize (Sum.elim params ![z]))) ↔ _
          rw [hyT]
          have hs1 : (fun a => (sub1 a).realize (Sum.elim params ![z])) = Sum.elim p ![k] := by
            ext (a | j)
            · simp [sub1, params]
            · fin_cases j; simpa [sub1] using hkT
          rw [hs1]
          refine and_congr Iff.rfl (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ0)
            (by ext a; simp [sub2, params]) ?_))
          ext j; fin_cases j
          · change kT.realize (Sum.elim params ![z]) = k; exact hkT
          · change yT.realize (Sum.elim params ![z]) = y; exact hyT
        have hs_le_tB : ∀ k : M.Carrier,
            Structure.RelMap (pvId.onRelation PVRel.le) ![k, x] →
            Structure.RelMap (pvId.onRelation PVRel.le) ![s.realize (Sum.elim p ![k]), tB] :=
          fun k hkx => by
            have h1 := hsB M.Carrier (Fin.snoc p x) Fin.elim0 k (by simpa [Term.realize] using hkx)
            have hs1_eq : s1.realize (Sum.elim (Fin.snoc p x) (Fin.snoc Fin.elim0 k)) =
                s.realize (Sum.elim p ![k]) := by
              dsimp only [s1]
              rw [Term.realize_relabel]; congr 1; ext (a | r)
              · simp
              · fin_cases r; rfl
            rwa [hs1_eq] at h1
        have hy₀_le : Structure.RelMap (pvId.onRelation PVRel.le) ![y₀, tB] :=
          pv0_le_trans hy₀ (hs_le_tB x (pv0_le_refl _))
        let z₀ := Structure.funMap (pvId.onFunction (pvAdd 0))
          ![Structure.funMap (pvId.onFunction (pvMul 0))
              ![x, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y₀]
        obtain ⟨z, hz_le, hθz, hminz⟩ := (realize_minAxiom pvId θ).mp
          (M.is_model.realize_of_mem _ (Or.inr ⟨m + 2, θ, hθ, rfl⟩)) params z₀
          ((hθ_real x y₀ hy₀_le).mpr ⟨hy₀, by rwa [← hsnoc2]⟩)
        let k := Structure.funMap (pvId.onFunction (pvDiv 0))
          ![z, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ]
        let y := Structure.funMap (pvId.onFunction (pvMod 0))
          ![z, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ]
        have hkx : Structure.RelMap (pvId.onRelation PVRel.le) ![k, x] := by
          have h := pv0_fact (M := M.Carrier)
            ((pvLe pvId (fv 2) (fv 3) ⊓ pvLe pvId (fv 0)
                (pvFuncT pvId (pvAdd 0)
                  ![pvFuncT pvId (pvMul 0) ![fv 1, pvSuccT pvId (fv 3)], fv 2])) ⟹
              pvLe pvId (pvFuncT pvId (pvDiv 0) ![fv 0, pvSuccT pvId (fv 3)]) (fv 1))
            (((isQF_rel' _ _).inf (isQF_rel' _ _)).imp (isQF_rel' _ _)) (fun v => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
                realize_pvLe, realize_pvSuccT, realize_pvFuncT2, fv, Term.realize,
                Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvAdd_fn, pvMul_fn, pvSucc_fn, pvDiv_fn,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rintro ⟨h1, h2⟩
              have hdiv_lt : v 0 / (v 3 + 1) < v 1 + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
              omega) ![z, x, y₀, tB]
          simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            realize_pvLe, realize_pvSuccT, realize_pvFuncT2, fv, Term.realize,
            Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
          exact h ⟨hy₀_le, hz_le⟩
        have hz_eq : z = Structure.funMap (pvId.onFunction (pvAdd 0))
            ![Structure.funMap (pvId.onFunction (pvMul 0))
                ![k, Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y] := by
          have h := pv0_fact (M := M.Carrier)
            (fv 0 =' pvFuncT pvId (pvAdd 0)
              ![pvFuncT pvId (pvMul 0)
                  ![pvFuncT pvId (pvDiv 0) ![fv 0, pvSuccT pvId (fv 1)], pvSuccT pvId (fv 1)],
                pvFuncT pvId (pvMod 0) ![fv 0, pvSuccT pvId (fv 1)] ])
            (isQF_eq' _ _) (fun v => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT,
                realize_pvFuncT2,
                fv, Term.realize, Sum.elim_inl, pv0_nat_fun', pvAdd_fn, pvMul_fn,
                pvDiv_fn, pvMod_fn, pvSucc_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              have := Nat.div_add_mod (v 0) (v 1 + 1)
              rw [Nat.mul_comm] at this; exact this.symm) ![z, tB]
          simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT,
            realize_pvFuncT2,
            realize_pvFuncT1, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, k, y] using h
        have hy_le : Structure.RelMap (pvId.onRelation PVRel.le) ![y, tB] := by
          have h := pv0_fact (M := M.Carrier)
            (pvLe pvId (pvFuncT pvId (pvMod 0) ![fv 0, pvSuccT pvId (fv 1)]) (fv 1))
            (isQF_rel' _ _) (fun v => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, realize_pvLe, realize_pvSuccT, realize_pvFuncT2,
                fv, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvMod_fn, pvSucc_fn,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) ![z, tB]
          simpa only [Formula.Realize, realize_pvLe, realize_pvSuccT, realize_pvFuncT2,
            realize_pvFuncT1,
            fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, y] using h
        rw [hz_eq] at hθz
        obtain ⟨hy_s, hφ0k⟩ := (hθ_real k y hy_le).mp hθz
        refine ⟨k, hkx, (realize_bdEx pvId s φ0 p ![k]).mpr ⟨y, hy_s, by rwa [hsnoc2]⟩,
          fun k' hk' hφk' => ?_⟩
        obtain ⟨y', hy's, hφ0k'⟩ := (realize_bdEx pvId s φ0 p ![k']).mp hφk'
        have hy'_le := pv0_le_trans hy's (hs_le_tB k' (pv0_le_trans hk'.1 hkx))
        let z' := Structure.funMap (pvId.onFunction (pvAdd 0))
          ![Structure.funMap (pvId.onFunction (pvMul 0))
              ![k', Structure.funMap (pvId.onFunction (pvSucc 0)) ![tB] ], y']
        exact hminz z' (by rw [hz_eq]; exact hlex_lt k' y' k y tB hy'_le hk')
          ((hθ_real k' y' hy'_le).mpr ⟨hy's, by rwa [← hsnoc2]⟩)
  have hIndStrict : M.Carrier ⊨ indScheme pvId (fun {_} φ => IsStrictSigmaB 1 φ) := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with ⟨m, φ, hφ, rfl⟩
    rw [realize_indAxiom]
    intro p x ⟨h0, hstep⟩
    let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc))
        (fun _ => pvFuncT pvId (pvSub 0) ![xT, Term.var (Sum.inr 0)])
    let ψ := substVar fSub φ
    have hψ : IsStrictSigmaB 1 ψ := isStrictBArith_substVar hφ fSub
    have hψ_real : ∀ k : M.Carrier, ψ.Realize (Fin.snoc p x) ![k] ↔
        φ.Realize p ![Structure.funMap (pvId.onFunction (pvSub 0)) ![x, k] ] := fun k => by
      rw [realize_substVar]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub]) ?_)
      ext r; fin_cases r; simp [fSub, xT, realize_pvFuncT2, Term.realize]
    obtain ⟨t, htx, hψt, hmint⟩ := (realize_minAxiom pvId ψ).mp
      (hMinStrict.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
      ((hψ_real x).mpr (by rw [pv0_sub_self]; exact h0))
    rw [hψ_real] at hψt
    by_cases ht0 : t = Structure.funMap (pvId.onFunction (pvZero 0)) ![]
    · rwa [ht0, pv0_sub_zero] at hψt
    · obtain ⟨hlt_sub, hsucc_eq⟩ := pv0_sub_pred_succ htx ht0
      have hnext := hstep _ hlt_sub hψt
      rw [hsucc_eq] at hnext
      exact (hmint _ (pv0_pred_lt ht0) ((hψ_real _).mpr hnext)).elim
  have hMlind : M.Carrier ⊨ (TPV 0 ∪ lindBScheme pvId (pvIdFn 0)
      (fun {_} φ => IsStrictSigmaB 1 φ)) := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with h0 | ⟨m, φ, hφ, rfl⟩
    · exact hM0.realize_of_mem _ h0
    · rw [realize_lindBAxiom]; intro p x; dsimp only; rw [pv0_id_eq]
      exact (realize_indAxiom pvId φ).mp (hIndStrict.realize_of_mem _ ⟨m, φ, hφ, rfl⟩) p _
  have hBBStrict : M.Carrier ⊨ bbScheme pvId (fun {_} χ => IsStrictSigmaB 1 χ) :=
    tpv_lind_strict_proves_bb_strict isValidBound_pvIdFn 0 (M := M.Carrier)
  have hMBB : M.Carrier ⊨ (TPV 0 ∪ bbScheme pvId (fun {_} χ => IsStrictSigmaB 1 χ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) (hBBStrict.realize_of_mem _)⟩
  rcases hσ with h0 | ⟨m, φ, hφ, rfl⟩
  · exact hM0.realize_of_mem _ h0
  · obtain ⟨ψ, hψ, hEq⟩ := prop_exchange φ hφ
    have hindψ := (realize_indAxiom pvId ψ).mp (hIndStrict.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩)
    rw [realize_indAxiom]
    intro p x ⟨h0, hstep⟩
    exact (hEq M.Carrier p ![x]).mpr (hindψ p x ⟨(hEq M.Carrier p ![_]).mp h0,
      fun n hn hψn => (hEq M.Carrier p ![_]).mp (hstep n hn ((hEq M.Carrier p ![n]).mpr hψn))⟩)

/-! ### Buss's Theorem 16 (`theorem_bb_proves_lind`) and Allen 1991 (`allen_llind_proves_bb`) -/

/-- **Theorem (`theorembbproveslind`, `preliminaries.tex:148-150`, Buss 1985 Thm. 16)**:
For all `i ≥ 1` (`i + 1`), `S^1_2 + BB(Σ^b_{i+2}) ⊢ S^{i+1}_2` (already over `TPV 0`). -/
theorem theorem_bb_proves_lind (i : ℕ) :
    ∀ σ ∈ S2 (i + 1), (S2 1 ∪ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ)) ⊨ᵇ σ := by
  intro σ hσ
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 :=
    Theory.Model.mono M.is_model (Set.subset_union_of_subset_left Set.subset_union_left _)
  rcases hσ with h0 | ⟨m, φ, hφ, rfl⟩
  · exact hM0.realize_of_mem _ h0
  · rw [realize_lindBAxiom]
    intro p x
    dsimp only
    rw [pv0_id_eq]
    intro ⟨h0, hstep⟩
    let jVar : (PVLang 0).Term (Fin m ⊕ Fin 2) := Term.var (Sum.inr 0)
    let yVar : (PVLang 0).Term (Fin m ⊕ Fin 2) := Term.var (Sum.inr 1)
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin m ⊕ Fin 2) :=
      Sum.elim (fun r => Term.var (Sum.inl r)) (fun _ => jVar)
    let φJ := substVar fSub φ
    have hφJ : IsSigmaB (i + 1) φJ := isBArith_substVar hφ fSub
    let θ : (PVLang 0).BoundedFormula (Fin m) 2 :=
      ((yVar =' pvOneT pvId) ⊓ φJ) ⊔ ((yVar =' pvZeroT pvId) ⊓ ∼φJ)
    have hθ : IsSigmaB (i + 2) θ :=
      IsBArith.sup
        (IsBArith.inf (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF)) (IsBArith.of_prev hφJ))
        (IsBArith.inf (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF))
          (IsBArith.of_prev (IsBArith.not (pol := false) hφJ)))
    have hθ_real : ∀ n y : M.Carrier, θ.Realize p ![n, y] ↔
        (y = Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧ φ.Realize p ![n]) ∨
        (y = Structure.funMap (pvId.onFunction (pvZero 0)) ![] ∧ ¬φ.Realize p ![n]) :=
      fun n y => by
        simp only [θ, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdEqual, BoundedFormula.realize_not, realize_pvOneT,
          realize_pvZeroT, φJ, realize_substVar, yVar, Term.realize, Sum.elim_inr,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hφn : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim p ![n, y]))
            (fun r => (fSub (Sum.inr r)).realize (Sum.elim p ![n, y])) ↔ φ.Realize p ![n] :=
          iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; rfl)
            (by ext r; fin_cases r; simp [fSub, jVar]))
        rw [hφn]
    have hbb := (realize_bbBAxiom pvId (pvIdFn 0) θ).mp
      (M.is_model.realize_of_mem _ (Or.inr ⟨m, θ, hθ, rfl⟩)) p x
      (Structure.funMap (pvId.onFunction (pvOne 0)) ![])
    dsimp only at hbb
    rw [pv0_id_eq] at hbb
    obtain ⟨w, hw⟩ := hbb (fun n _ => by
      by_cases hfn : φ.Realize p ![n]
      · exact ⟨_, pv0_le_refl _, (hθ_real n _).mpr (Or.inl ⟨rfl, hfn⟩)⟩
      · exact ⟨_, pv0_zero_lt_one, (hθ_real n _).mpr (Or.inr ⟨rfl, hfn⟩)⟩)
    have hiff : ∀ n : M.Carrier,
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![n, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] →
        (Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, n] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ↔ φ.Realize p ![n]) := fun n hn => by
      rcases (hθ_real n _).mp (hw n hn) with ⟨h1, hfn⟩ | ⟨h0', hnfn⟩
      · exact ⟨fun _ => hfn, fun _ => h1⟩
      · exact ⟨fun h1 => absurd (h0'.symm.trans h1) pv0_zero_ne_one, fun hfn => (hnfn hfn).elim⟩
    -- Now apply open `IND` in `TPV 0` to `χ(w, n) := (w)_n = 1`.
    let χ : (PVLang 0).BoundedFormula (Fin 1) 1 :=
      pvSeqGetT pvId (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)) =' pvOneT pvId
    have hχ_qf : χ.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
    have hhom0 : pvLangHom (Nat.zero_le 0) = pvId := by
      ext k f
      · exact (pvLangHom_onFunction (Nat.zero_le 0) f).trans
          (PVFunc.ext (funext (pvFuncLift_fn (Nat.zero_le 0) f)))
      · exact pvLangHom_onRelation (Nat.zero_le 0) f
    have hind_raw := (Theory.models_sentence_iff.mp (TPV_models_ind_of_isQF (i := 0) χ hχ_qf))
      (Theory.ModelType.of (TPV 0) M.Carrier)
    rw [hhom0] at hind_raw
    change M.Carrier ⊨ indAxiom pvId χ at hind_raw
    have hindχ := (realize_indAxiom pvId χ).mp hind_raw ![w]
      (Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x])
    have hχ_real : ∀ n : M.Carrier, χ.Realize ![w] ![n] ↔
        Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, n] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] := fun n => by
      simp [χ, realize_pvSeqGetT, realize_pvOneT, Term.realize]
    have hfinal := hindχ ⟨(hχ_real _).mpr ((hiff _ (pv0_zero_le _)).mpr h0), fun n hn hχn => by
      rw [hχ_real] at hχn ⊢
      exact (hiff _ (pv0_succ_le_of_lt hn)).mpr (hstep n hn ((hiff n hn.1).mp hχn))⟩
    exact (hiff _ (pv0_le_refl _)).mp ((hχ_real _).mp hfinal)

private theorem allen_llind_formula {i m : ℕ} (φ : (PVLang 0).BoundedFormula (Fin m) 2)
    (hφ : IsSigmaB (i + 1) φ) :
    ∃ χ : (PVLang 0).BoundedFormula (Fin (m + 2)) 1, IsSigmaB (i + 1) χ ∧
      ∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (p : Fin m → M) (x t k t2p1Val : M),
        t2p1Val = Structure.funMap (pvId.onFunction (pvAdd 0))
          ![Structure.funMap (pvId.onFunction (pvMul 0))
              ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
            Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] →
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![k, Structure.funMap (pvId.onFunction (pvBitLen 0))
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] →
        (χ.Realize (Fin.snoc (Fin.snoc p x) t) ![k] ↔
          ∀ a : M, Structure.RelMap (pvId.onRelation PVRel.le)
              ![a, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] →
            ∃ w : M,
              Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![w] =
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
              Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w] =
                Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, t2p1Val] ∧
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![w], t] ∧
              ∀ j : M, Structure.RelMap (pvId.onRelation PVRel.le)
                  ![j, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] →
                Structure.RelMap (pvId.onRelation PVRel.le) ![a, j] →
                (Structure.RelMap (pvId.onRelation PVRel.le)
                    ![j, Structure.funMap (pvId.onFunction (pvAdd 0))
                      ![a, Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, t2p1Val] ] ] ∧
                  j ≠ Structure.funMap (pvId.onFunction (pvAdd 0))
                    ![a, Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, t2p1Val] ]) →
                φ.Realize p ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0))
                  ![w, Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ] ]) := by
  let xT1 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 1) :=
    Term.var (Sum.inl (Fin.castSucc (Fin.last m)))
  let xT2 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) :=
    Term.var (Sum.inl (Fin.castSucc (Fin.last m)))
  let tT2 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) := Term.var (Sum.inl (Fin.last (m + 1)))
  let t2p1T2 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) :=
    pvFuncT pvId (pvAdd 0)
      ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], xT2], pvOneT pvId]
  let capXT2 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) :=
    pvFuncT pvId (pvSmash 0) ![t2p1T2, t2p1T2]
  let wBT2 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 2) := pvFuncT pvId (pvSeqBound 0) ![capXT2, tT2]
  let kVar3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let wVar3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let xT3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) :=
    Term.var (Sum.inl (Fin.castSucc (Fin.last m)))
  let tT3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) := Term.var (Sum.inl (Fin.last (m + 1)))
  let t2p1T3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) :=
    pvFuncT pvId (pvAdd 0)
      ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], xT3], pvOneT pvId]
  let dT3 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 3) :=
    pvFuncT pvId (pvPow2Cap 0) ![kVar3, t2p1T3]
  let kVar4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) := Term.var (Sum.inr 0)
  let aVar4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) := Term.var (Sum.inr 1)
  let wVar4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) := Term.var (Sum.inr 2)
  let jVar4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) := Term.var (Sum.inr 3)
  let xT4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) :=
    Term.var (Sum.inl (Fin.castSucc (Fin.last m)))
  let t2p1T4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) :=
    pvFuncT pvId (pvAdd 0)
      ![pvFuncT pvId (pvMul 0) ![pvFuncT pvId (pvConst 2) ![], xT4], pvOneT pvId]
  let dT4 : (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) :=
    pvFuncT pvId (pvPow2Cap 0) ![kVar4, t2p1T4]
  let subPhi : Fin m ⊕ Fin 2 → (PVLang 0).Term (Fin (m + 2) ⊕ Fin 4) :=
    Sum.elim (fun r => Term.var (Sum.inl r.castSucc.castSucc))
      (Fin.lastCases (pvSeqGetT pvId wVar4 (pvFuncT pvId (pvSub 0) ![jVar4, aVar4]))
        (fun _ => jVar4))
  let guard4 : (PVLang 0).BoundedFormula (Fin (m + 2)) 4 :=
    pvLe pvId aVar4 jVar4 ⊓ pvLt pvId jVar4 (pvFuncT pvId (pvAdd 0) ![aVar4, dT4])
  have hguard4 : guard4.IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF.inf
      ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not)
  let hdr3 : (PVLang 0).BoundedFormula (Fin (m + 2)) 3 :=
    (pvFuncT pvId (pvSeqIs 0) ![wVar3] =' pvOneT pvId) ⊓
    (pvFuncT pvId (pvSeqLen 0) ![wVar3] =' dT3) ⊓
    pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![wVar3]) tT3
  have hhdr3 : hdr3.IsQF :=
    ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
      (BoundedFormula.IsAtomic.equal _ _).isQF).inf (BoundedFormula.IsAtomic.rel _ _).isQF
  let χ : (PVLang 0).BoundedFormula (Fin (m + 2)) 1 :=
    sbdAll pvId xT1 (bdEx pvId wBT2 (hdr3 ⊓ sbdAll pvId xT3 (∼guard4 ⊔ substVar subPhi φ)))
  have hχ : IsSigmaB (i + 1) χ :=
    IsBArith.sbdAll xT1 (IsBArith.bdEx wBT2 (IsBArith.inf
      (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF hhdr3))
      (IsBArith.sbdAll xT3 (IsBArith.sup
        (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF hguard4.not))
        (isBArith_substVar hφ subPhi)))))
  refine ⟨χ, hχ, fun {M} _ _ p x t k t2p1Val ht2p1 hk => ?_⟩
  subst ht2p1
  let pv : Fin (m + 2) → M := Fin.snoc (Fin.snoc p x) t
  let capXVal := Structure.funMap (pvId.onFunction (pvSmash 0))
    ![Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvMul 0))
            ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ],
      Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvMul 0))
            ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ]
  have hpow_le := (pv0_pow2Cap_allen_bounds hk).1
  dsimp only [χ]
  rw [realize_sbdAll]
  refine forall_congr' fun a => ?_
  have ha_bd : (pvBitLenT pvId xT1).realize (Sum.elim pv ![k]) =
      Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] := by
    simp [realize_pvBitLenT, xT1, pv]
  rw [ha_bd]
  refine imp_congr_right fun _ => ?_
  rw [realize_bdEx]
  have hwB_eq : wBT2.realize (Sum.elim pv (Fin.snoc ![k] a)) =
      Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![capXVal, t] := by
    simp [wBT2, capXT2, t2p1T2, xT2, tT2, realize_pvFuncT2, realize_pvFuncT0, realize_pvOneT,
      pv, capXVal, Term.realize]
  rw [hwB_eq]
  have hinner : ∀ w : M,
      (hdr3 ⊓ sbdAll pvId xT3 (∼guard4 ⊔ substVar subPhi φ)).Realize pv
        (Fin.snoc (Fin.snoc ![k] a) w) ↔
      Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![w] =
        Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
      Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w] =
        Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k,
          Structure.funMap (pvId.onFunction (pvAdd 0))
            ![Structure.funMap (pvId.onFunction (pvMul 0))
                ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ] ∧
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![w], t] ∧
      ∀ j : M, Structure.RelMap (pvId.onRelation PVRel.le)
          ![j, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] →
        Structure.RelMap (pvId.onRelation PVRel.le) ![a, j] →
        (Structure.RelMap (pvId.onRelation PVRel.le)
            ![j, Structure.funMap (pvId.onFunction (pvAdd 0))
              ![a, Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k,
                Structure.funMap (pvId.onFunction (pvAdd 0))
                  ![Structure.funMap (pvId.onFunction (pvMul 0))
                      ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
                    Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ] ] ] ∧
          j ≠ Structure.funMap (pvId.onFunction (pvAdd 0))
            ![a, Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k,
              Structure.funMap (pvId.onFunction (pvAdd 0))
                ![Structure.funMap (pvId.onFunction (pvMul 0))
                    ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
                  Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ] ]) →
        φ.Realize p ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![w, Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ] ] := fun w => by
    rw [BoundedFormula.realize_inf, realize_sbdAll]
    have hhdrR : hdr3.Realize pv (Fin.snoc (Fin.snoc ![k] a) w) ↔
        (Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![w] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
        Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w] =
          Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k,
            Structure.funMap (pvId.onFunction (pvAdd 0))
              ![Structure.funMap (pvId.onFunction (pvMul 0))
                  ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ]) ∧
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![w], t] := by
      simp [hdr3, dT3, t2p1T3, xT3, tT3, kVar3, wVar3, realize_pvLe, realize_pvFuncT2,
        realize_pvFuncT1, realize_pvFuncT0, realize_pvOneT, pv, Term.realize]
    have hx3 : (pvBitLenT pvId xT3).realize (Sum.elim pv (Fin.snoc (Fin.snoc ![k] a) w)) =
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] := by
      simp [realize_pvBitLenT, xT3, pv]
    rw [hhdrR, hx3, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => ?_
    rw [BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_inf,
      realize_pvLe, realize_pvLt, realize_substVar]
    have hsub1 : (fun r => (subPhi (Sum.inl r)).realize
        (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j))) = p := by
      ext r; simp [subPhi, pv]
    have hsub2 : (fun r => (subPhi (Sum.inr r)).realize
        (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j))) =
        ![j, Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![w, Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ] ] := by
      ext r
      fin_cases r
      · change jVar4.realize (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j)) = j
        simp [jVar4]
      · change (pvSeqGetT pvId wVar4 (pvFuncT pvId (pvSub 0) ![jVar4, aVar4])).realize
          (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j)) = _
        rw [realize_pvSeqGetT, realize_pvFuncT2]
        simp [wVar4, jVar4, aVar4]
    rw [hsub1, hsub2]
    have ha4 : aVar4.realize (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j)) = a := by
      simp [aVar4]
    have hj4 : jVar4.realize (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j)) = j := by
      simp [jVar4]
    have hd4 : dT4.realize (Sum.elim pv (Fin.snoc (Fin.snoc (Fin.snoc ![k] a) w) j)) =
        Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k,
          Structure.funMap (pvId.onFunction (pvAdd 0))
            ![Structure.funMap (pvId.onFunction (pvMul 0))
                ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ] := by
      simp [dT4, t2p1T4, xT4, kVar4, realize_pvFuncT2, realize_pvFuncT0, realize_pvOneT, pv,
        Term.realize]
    rw [realize_pvFuncT2, ha4, hj4, hd4]
    tauto
  constructor
  · rintro ⟨w, _, hw⟩; exact ⟨w, (hinner w).mp hw⟩
  · rintro ⟨w, h1, h2, h3, h4⟩
    exact ⟨w, pv0_seq_le_bound h1 (by rw [h2]; exact hpow_le) h3,
      (hinner w).mpr ⟨h1, h2, h3, h4⟩⟩

/-- **Allen's Theorem (`introduction.tex:318`, Allen 1991)**:
For all `i ≥ 0`, `PV_1 + LLIND(Σ^b_{i+1}) ⊢ BB(Σ^b_{i+1})` (via divide-and-conquer sequence
concatenation on `k ≤ ||x||`). -/
theorem allen_llind_proves_bb (i : ℕ) :
    ∀ σ ∈ bbScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ),
      (TPV 0 ∪ llindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) ⊨ᵇ σ := by
  intro σ hσ
  rcases hσ with ⟨m, φ, hφ, rfl⟩
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
  rw [realize_bbBAxiom]
  intro p x t
  dsimp only
  rw [pv0_id_eq]
  intro hprem
  obtain ⟨χ, hχ, hχ_spec⟩ := allen_llind_formula φ hφ
  let pv : Fin (m + 2) → M.Carrier := Fin.snoc (Fin.snoc p x) t
  let t2p1Val := Structure.funMap (pvId.onFunction (pvAdd 0))
    ![Structure.funMap (pvId.onFunction (pvMul 0))
        ![Structure.funMap (pvId.onFunction (pvConst 2)) ![], x],
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] ]
  have hχ_real := fun k hk => hχ_spec p x t k t2p1Val rfl hk
  have hllind := (realize_lindBAxiom pvId (pvBitLen 0) χ).mp
    (M.is_model.realize_of_mem _ (Or.inr ⟨m + 2, χ, hχ, rfl⟩)) pv x
  dsimp only at hllind
  have hbase : χ.Realize pv ![Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] := by
    rw [hχ_real _ (pv0_zero_le _)]
    intro a ha
    obtain ⟨y, hy, hφy⟩ := hprem a ha
    refine ⟨Structure.funMap (pvId.onFunction (pvSeqExt 0))
      ![Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) ![], y],
      pv0_seqIs_ext _ y,
      by rw [pv0_seqLen_ext, pv0_seqLen_empty, pv0_succ_zero, pv0_pow2Cap_zero],
      pv0_seqMax_ext_le (by rw [pv0_seqMax_empty]; exact pv0_zero_le _) hy,
      fun j _ haj hjlt => ?_⟩
    rw [pv0_pow2Cap_zero, pv0_add_one] at hjlt
    have hja : j = a := pv0_le_antisymm (pv0_le_of_lt_succ hjlt) haj
    subst hja
    rw [pv0_sub_self]
    have hget : Structure.funMap (pvId.onFunction (pvSeqGet 0))
        ![Structure.funMap (pvId.onFunction (pvSeqExt 0))
            ![Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) ![], y],
          Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] = y := by
      rw [← pv0_seqLen_empty]; exact pv0_seqGet_ext_last _ y
    rwa [hget]
  have hstep : ∀ k : M.Carrier,
      (Structure.RelMap (pvId.onRelation PVRel.le)
          ![k, Structure.funMap (pvId.onFunction (pvBitLen 0))
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
        k ≠ Structure.funMap (pvId.onFunction (pvBitLen 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]) →
      χ.Realize pv ![k] →
      χ.Realize pv ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ] := by
    intro k hk hχk
    have hk_t2p1 : Structure.RelMap (pvId.onRelation PVRel.le)
          ![k, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![t2p1Val] ] ∧
        k ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![t2p1Val] :=
      pv0_lt_of_succ_le (pv0_pow2Cap_allen_bounds (pv0_succ_le_of_lt hk)).2
    have hpow_succ := pv0_pow2Cap_succ hk_t2p1
    have hprev := (hχ_real k hk.1).mp hχk
    rw [hχ_real _ (pv0_succ_le_of_lt hk)]
    intro a ha
    let d := Structure.funMap (pvId.onFunction (pvPow2Cap 0)) ![k, t2p1Val]
    obtain ⟨w₁, h1is, h1len, h1max, h1all⟩ := hprev a ha
    by_cases had : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d],
          Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]
    · obtain ⟨w₂, h2is, h2len, h2max, h2all⟩ := hprev _ had
      refine ⟨Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![w₁, w₂],
        pv0_seqIs_append w₁ w₂,
        by rw [pv0_seqLen_append, h1len, h2len, hpow_succ],
        pv0_seqMax_append_le h1max h2max, fun j hj haj hjlt => ?_⟩
      rw [hpow_succ] at hjlt
      rcases pv0_le_total (Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d]) j with hge | hle
      · have hsub_ge : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁],
              Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ] := by
          rw [h1len]; exact (pv0_le_sub_iff haj).mpr hge
        have hsub_lt : Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a],
                Structure.funMap (pvId.onFunction (pvAdd 0))
                  ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁],
                    Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₂] ] ] ∧
            Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ≠
              Structure.funMap (pvId.onFunction (pvAdd 0))
                ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁],
                  Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₂] ] := by
          rw [h1len, h2len]
          exact (pv0_sub_lt_iff haj).mpr hjlt
        rw [pv0_seqGet_append_right hsub_ge hsub_lt, h1len, pv0_sub_sub_eq_sub_add]
        exact h2all j hj hge (by rwa [pv0_add_assoc])
      · by_cases heq : j = Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d]
        · subst heq
          have hsub_ge : Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁],
                Structure.funMap (pvId.onFunction (pvSub 0))
                  ![Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d], a] ] := by
            rw [h1len]; exact (pv0_le_sub_iff haj).mpr (pv0_le_refl _)
          have hsub_lt : Structure.RelMap (pvId.onRelation PVRel.le)
                ![Structure.funMap (pvId.onFunction (pvSub 0))
                    ![Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d], a],
                  Structure.funMap (pvId.onFunction (pvAdd 0))
                    ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁],
                      Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₂] ] ] ∧
              Structure.funMap (pvId.onFunction (pvSub 0))
                  ![Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d], a] ≠
                Structure.funMap (pvId.onFunction (pvAdd 0))
                  ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁],
                    Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₂] ] := by
            rw [h1len, h2len]; exact (pv0_sub_lt_iff haj).mpr hjlt
          rw [pv0_seqGet_append_right hsub_ge hsub_lt, h1len, pv0_sub_sub_eq_sub_add]
          exact h2all _ hj (pv0_le_refl _) (by rwa [pv0_add_assoc])
        · have hsub_lt : Structure.RelMap (pvId.onRelation PVRel.le)
                ![Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a],
                  Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁] ] ∧
              Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ≠
                Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁] := by
            rw [h1len]; exact (pv0_sub_lt_iff haj).mpr ⟨hle, heq⟩
          rw [pv0_seqGet_append_left hsub_lt]
          exact h1all j hj haj ⟨hle, heq⟩
    · refine ⟨Structure.funMap (pvId.onFunction (pvSeqAppend 0)) ![w₁, w₁],
        pv0_seqIs_append w₁ w₁,
        by rw [pv0_seqLen_append, h1len, hpow_succ],
        pv0_seqMax_append_le h1max h1max, fun j hj haj _ => ?_⟩
      have hj_lt : Structure.RelMap (pvId.onRelation PVRel.le)
            ![j, Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d] ] ∧
          j ≠ Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d] := by
        rcases pv0_le_total j (Structure.funMap (pvId.onFunction (pvAdd 0)) ![a, d]) with h1 | h2
        · exact ⟨h1, fun heq => had (by rw [← heq]; exact hj)⟩
        · exact (had (pv0_le_trans h2 hj)).elim
      have hsub_lt : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a],
              Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁] ] ∧
          Structure.funMap (pvId.onFunction (pvSub 0)) ![j, a] ≠
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![w₁] := by
        rw [h1len]; exact (pv0_sub_lt_iff haj).mpr hj_lt
      rw [pv0_seqGet_append_left hsub_lt]
      exact h1all j hj haj hj_lt
  have hdone := (hχ_real _ (pv0_le_refl _)).mp (hllind ⟨hbase, hstep⟩)
  obtain ⟨w, _, _, _, hall⟩ := hdone (Structure.funMap (pvId.onFunction (pvZero 0)) ![])
    (pv0_zero_le _)
  refine ⟨w, fun j hj => ?_⟩
  have hjlt : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvAdd 0))
          ![Structure.funMap (pvId.onFunction (pvZero 0)) ![],
            Structure.funMap (pvId.onFunction (pvPow2Cap 0))
              ![Structure.funMap (pvId.onFunction (pvBitLen 0))
                  ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ], t2p1Val] ] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvAdd 0))
        ![Structure.funMap (pvId.onFunction (pvZero 0)) ![],
          Structure.funMap (pvId.onFunction (pvPow2Cap 0))
            ![Structure.funMap (pvId.onFunction (pvBitLen 0))
                ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ], t2p1Val] ] := by
    rw [pv0_zero_add]
    have hlt := pv0_lt_of_succ_le (pv0_len_lt_pow2Cap_lenlen x)
    exact ⟨pv0_le_trans hj hlt.1,
      fun heq => hlt.2 (pv0_le_antisymm hlt.1 (by rw [← heq]; exact hj))⟩
  have hres := hall j hj (pv0_zero_le _) hjlt
  rwa [pv0_sub_zero] at hres

end Papers.arxiv_2602_19934

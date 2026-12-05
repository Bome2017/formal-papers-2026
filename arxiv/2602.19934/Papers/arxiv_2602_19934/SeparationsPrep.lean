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

public import Papers.arxiv_2602_19934.SeparationsSeq
public import Papers.arxiv_2602_19934.BoundedArithmeticSchemes
public import Papers.arxiv_2602_19934.BoundedArithmeticQE
public import Papers.arxiv_2602_19934.StudentTeacherBase
public import Papers.arxiv_2602_19934.WitnessingUtils
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.FinCases

/-!
# Separation Preliminaries: Propositions `prop:phi`, `prop:psi`, and `Σ^p_{i+1}` Formulas

Preparatory theorems for Section 4 (`separations.tex`):

* `prop_phi` (`separations.tex:17-46`): `TPV 0 + LIND(sΣ^b_{i+1}, b) ⊢ Φ_b` via
  `LMAX(sΣ^b_{i+1}, b)` and the bounded pigeonhole principle in `TPV 0`.
* `prop_psi` (`separations.tex:49-59`): `TPV 0 + BB(sΣ^b_{i+1}, b) ⊢ Ψ_b`.
* `exists_strictBArith_of_alternation` and `exists_strictPiB_verifier_of_mem_SigmaP_succ`:
  faithful representation of every `L ∈ Σ^p_{i+1}` by a `Δ^p_{i+1}` verifier and a strict
  `sΠ^b_i` formula in `PVLang 0`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

private abbrev fv {m : ℕ} (r : Fin m) : (PVLang 0).Term (Fin m ⊕ Fin 0) := Term.var (Sum.inl r)

private theorem isQF_rel0 {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLe pvId t₁ t₂).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_lt0 {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLt pvId t₁ t₂).IsQF :=
  (isQF_rel0 _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem isQF_eq0 {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (t₁ =' t₂ : (PVLang 0).Formula (Fin m)).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem pv0_nat_rel0 (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun0 {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

private theorem pv0_bitLen_le_self {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0] (a : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![a], a] := by
  have h := pv0_fact (M := M) (pvLe pvId (pvBitLenT pvId (fv 0)) (fv 0)) (isQF_rel0 _ _)
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvBitLenT, fv,
        Term.realize,
        Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvBitLen_fn, Matrix.cons_val_fin_one]
      exact Nat.size_le.mpr Nat.lt_two_pow_self) ![a]
  simpa only [Formula.Realize, realize_pvLe, realize_pvBitLenT, realize_pvFuncT1, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_fin_one] using h

/-! ### Propositions `prop:phi` and `prop:psi` (`separations.tex:17-59`) -/

/-- **Proposition (`prop:phi`, `separations.tex:17-46`)**:
For any valid bound `b`, witness bound `wBnd`, `i : ℕ`, and `φ : sΣ^b_{i+1}`,
`TPV 0 + LIND(sΣ^b_{i+1}, b) ⊢ Φ_b` (and hence `T^i_2 + LIND(sΣ^b_{i+1}, b) ⊢ Φ_b`). -/
theorem prop_phi {b : PVFunc 0 1} (hb : IsValidBound b) (wBnd : PVFunc 0 1) {i : ℕ}
    (φ : (PVLang 0).BoundedFormula (Fin 0) 2) (hφ : IsStrictSigmaB (i + 1) φ) :
    (TPV 0 ∪ lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ
      phiSentence b wBnd φ := by
  cases hφ with
  | @bdEx _ _ s φ0 hφ0 =>
    let s2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := s.relabel (Sum.elim Fin.elim0 Sum.inr)
    obtain ⟨sB1, hsB1⟩ := exists_pvTerm_monotone_bound s2
      (pvFuncT pvId wBnd ![Term.var (Sum.inl 0)])
    obtain ⟨sB, hsB⟩ := exists_pvTerm_monotone_bound sB1
      (pvFuncT pvId (pvSeqMax 0) ![Term.var (Sum.inl 1)])
    have hsB_spec : ∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (N X u z : M),
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![u, Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![X] ] →
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![z, Structure.funMap (pvId.onFunction wBnd) ![N] ] →
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![s.realize (Sum.elim Fin.elim0 ![u, z]), sB.realize (Sum.elim ![N, X] Fin.elim0)] := by
      intro M _ _ N X u z hu hz
      have h1 := hsB1 M ![N, X] ![u] z (by simpa [realize_pvFuncT1] using hz)
      have h2 := hsB M ![N, X] Fin.elim0 u (by simpa [realize_pvFuncT1] using hu)
      have hsn : Fin.snoc ![u] z = ![u, z] := by ext r; fin_cases r <;> rfl
      have hsn0 : Fin.snoc (Fin.elim0 : Fin 0 → M) u = ![u] := by ext r; fin_cases r; rfl
      have hs2_eq : s2.realize (Sum.elim ![N, X] ![u, z]) =
        s.realize (Sum.elim Fin.elim0 ![u, z]) := by
        dsimp only [s2]; rw [Term.realize_relabel]; congr 1; ext (a | r)
        · exact Fin.elim0 a
        · rfl
      rw [hsn, hs2_eq] at h1
      rw [hsn0] at h2
      exact pv0_le_trans h1 h2
    -- Build strict `sΣ^b_{i+1}` formula `ψ(N, X; t)` (`Fin 2` params, 1 bound var `t`).
    let nT1 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
    let wBT1 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId wBnd ![nT1]
    let sBT1 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := sB.relabel (Sum.elim Sum.inl Fin.elim0)
    let pairB1 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId (pvPairBound 0) ![wBT1, sBT1]
    let yUB1 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId (pvSeqBound 0) ![nT1, pairB1]
    let idxB1 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId (pvSeqBound 0) ![nT1, nT1]
    let pBoundT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId (pvPairBound 0) ![yUB1, idxB1]
    let nT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inl 0)
    let tT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 0)
    let pT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 1)
    let yUT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := pvFuncT pvId (pvFst 0) ![pT2]
    let idxT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := pvFuncT pvId (pvSnd 0) ![pT2]
    let hdr2 : (PVLang 0).BoundedFormula (Fin 2) 2 :=
      (pvFuncT pvId (pvSeqIs 0) ![yUT2] =' pvOneT pvId) ⊓
        (pvFuncT pvId (pvSeqIs 0) ![idxT2] =' pvOneT pvId) ⊓
        (pvFuncT pvId (pvSeqLen 0) ![yUT2] =' tT2) ⊓
        (pvFuncT pvId (pvSeqLen 0) ![idxT2] =' tT2)
    have hhdr2 : hdr2.IsQF :=
      ((((BoundedFormula.IsAtomic.equal _ _).isQF.inf
        (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF)
    let nT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inl 0)
    let xT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inl 1)
    let bnT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := pvFuncT pvId b ![pvBitLenT pvId nT3]
    let wBT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := pvFuncT pvId wBnd ![nT3]
    let tT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inr 0)
    let pT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inr 1)
    let kT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inr 2)
    let yUT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := pvFuncT pvId (pvFst 0) ![pT3]
    let idxT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := pvFuncT pvId (pvSnd 0) ![pT3]
    let idxkT3 := pvSeqGetT pvId idxT3 kT3
    let yUkT3 := pvSeqGetT pvId yUT3 kT3
    let ykT3 := pvFuncT pvId (pvFst 0) ![yUkT3]
    let wkT3 := pvFuncT pvId (pvSnd 0) ![yUkT3]
    let xIdxkT3 := pvSeqGetT pvId xT3 idxkT3
    let sValT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := s.subst (Sum.elim Fin.elim0 ![xIdxkT3, ykT3])
    let pT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 4) := Term.var (Sum.inr 1)
    let kT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 4) := Term.var (Sum.inr 2)
    let lT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 4) := Term.var (Sum.inr 3)
    let idxT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 4) := pvFuncT pvId (pvSnd 0) ![pT4]
    let distForm : (PVLang 0).BoundedFormula (Fin 2) 3 :=
      sbdAll pvId nT3 (pvLt pvId lT4 kT4 ⟹
        ∼(pvSeqGetT pvId idxT4 lT4 =' pvSeqGetT pvId idxT4 kT4))
    have hdist0 : IsStrictPiB 0 distForm :=
      .zero (.sbdAll nT3 ((IsSharpBounded.of_isQF
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
          (BoundedFormula.IsAtomic.equal _ _).isQF.not)).imp
        (IsSharpBounded.of_isQF (BoundedFormula.IsAtomic.equal _ _).isQF.not)))
    obtain ⟨distPi, hdistPi, hdistEq⟩ := strict_lift_le (pol := false) (Nat.zero_le i) distForm
      hdist0 (fun _ => rfl)
    let φ0Sub : (PVLang 0).BoundedFormula (Fin 2) 3 :=
      substVar (Sum.elim Fin.elim0 ![xIdxkT3, ykT3, wkT3]) φ0
    have hφ0Sub : IsStrictPiB i φ0Sub := isStrictBArith_substVar hφ0 _
    obtain ⟨conj3, hconj3, hconjEq⟩ := (strict_inf_sup i false distPi φ0Sub hdistPi hφ0Sub).1
    let chk3 : (PVLang 0).BoundedFormula (Fin 2) 3 :=
      pvLt pvId idxkT3 bnT3 ⊓ pvLe pvId ykT3 wBT3 ⊓ pvLe pvId wkT3 sValT3
    have hchk3 : chk3.IsQF :=
      (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
        (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        (BoundedFormula.IsAtomic.rel _ _).isQF
    obtain ⟨body3a, hbody3a, hbody3aEq⟩ := strict_guard_and chk3 hchk3 conj3 hconj3
    obtain ⟨body3, hbody3, hbody3Eq⟩ :=
      strict_guard_imp (pvLt pvId kT3 tT3)
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not)
        body3a hbody3a
    obtain ⟨allK, hallK, hallKEq⟩ := strict_bSbdAll_of_pi hb nT2 body3 hbody3
    obtain ⟨inner2, hinner2, hinner2Eq⟩ := strict_guard_and hdr2 hhdr2 allK hallK
    let ψ : (PVLang 0).BoundedFormula (Fin 2) 1 := bdEx pvId pBoundT inner2
    have hψ : IsStrictSigmaB (i + 1) ψ := .bdEx pBoundT hinner2
    rw [Theory.models_sentence_iff]
    intro M
    have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
    have hLmax : M.Carrier ⊨ lmaxBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ) :=
      @lind_strict_proves_lmaxB b i M.Carrier _ M.is_model
    rw [realize_phiSentence]
    intro N X bN wB hprem
    have hψ_real : ∀ t : M.Carrier,
        Structure.RelMap (pvId.onRelation PVRel.le) ![t, bN] →
        (ψ.Realize ![N, X] ![t] ↔
          ∃ yU idx : M.Carrier,
            Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![yU] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![idx] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![yU] = t ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idx] = t ∧
            ∀ k : M.Carrier, (Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t) →
              let ik := Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, k]
              let yk := Structure.funMap (pvId.onFunction (pvFst 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ]
              let wk := Structure.funMap (pvId.onFunction (pvSnd 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ]
              (Structure.RelMap (pvId.onRelation PVRel.le) ![ik, bN] ∧ ik ≠ bN) ∧
              Structure.RelMap (pvId.onRelation PVRel.le) ![yk, wB] ∧
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![wk, s.realize (Sum.elim Fin.elim0
                  ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, ik], yk])] ∧
              (∀ l : M.Carrier, (Structure.RelMap (pvId.onRelation PVRel.le) ![l, k] ∧ l ≠ k) →
                Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, l] ≠ ik) ∧
              φ0.Realize Fin.elim0
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, ik], yk, wk]) := by
      intro t htLe
      have hsn2 : ∀ p : M.Carrier, Fin.snoc ![t] p = ![t, p] := fun p => by
        ext r; fin_cases r <;> rfl
      have hsn3 : ∀ p k : M.Carrier, Fin.snoc ![t, p] k = ![t, p, k] := fun p k => by
        ext r; fin_cases r <;> rfl
      have hsn4 : ∀ p k l : M.Carrier, Fin.snoc ![t, p, k] l = ![t, p, k, l] := fun p k l => by
        ext r; fin_cases r <;> rfl
      have hinner_real : ∀ p : M.Carrier,
          inner2.Realize ![N, X] ![t, p] ↔
            let yU := Structure.funMap (pvId.onFunction (pvFst 0)) ![p]
            let idx := Structure.funMap (pvId.onFunction (pvSnd 0)) ![p]
            Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![yU] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![idx] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![yU] = t ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idx] = t ∧
            ∀ k : M.Carrier, (Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t) →
              let ik := Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, k]
              let yk := Structure.funMap (pvId.onFunction (pvFst 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ]
              let wk := Structure.funMap (pvId.onFunction (pvSnd 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ]
              (Structure.RelMap (pvId.onRelation PVRel.le) ![ik, bN] ∧ ik ≠ bN) ∧
              Structure.RelMap (pvId.onRelation PVRel.le) ![yk, wB] ∧
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![wk, s.realize (Sum.elim Fin.elim0
                  ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, ik], yk])] ∧
              (∀ l : M.Carrier, (Structure.RelMap (pvId.onRelation PVRel.le) ![l, k] ∧ l ≠ k) →
                Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, l] ≠ ik) ∧
              φ0.Realize Fin.elim0
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, ik], yk, wk] := by
        intro p
        rw [← hinner2Eq M.Carrier ![N, X] ![t, p], BoundedFormula.realize_inf,
          ← hallKEq M.Carrier ![N, X] ![t, p], realize_bSbdAll]
        have hhdrR : hdr2.Realize ![N, X] ![t, p] ↔
            Structure.funMap (pvId.onFunction (pvSeqIs 0))
                ![Structure.funMap (pvId.onFunction (pvFst 0)) ![p] ] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqIs 0))
                ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![p] ] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0))
                ![Structure.funMap (pvId.onFunction (pvFst 0)) ![p] ] = t ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0))
                ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![p] ] = t := by
          simp only [hdr2, yUT2, idxT2, tT2, pT2, BoundedFormula.realize_inf,
            BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvOneT, Term.realize,
            Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
            fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        rw [hhdrR]
        have hbodyR : ∀ k : M.Carrier,
            (Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t) →
            (body3.Realize ![N, X] ![t, p, k] ↔
              let yU := Structure.funMap (pvId.onFunction (pvFst 0)) ![p]
              let idx := Structure.funMap (pvId.onFunction (pvSnd 0)) ![p]
              let ik := Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, k]
              let yk := Structure.funMap (pvId.onFunction (pvFst 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ]
              let wk := Structure.funMap (pvId.onFunction (pvSnd 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ]
              (Structure.RelMap (pvId.onRelation PVRel.le) ![ik, bN] ∧ ik ≠ bN) ∧
              Structure.RelMap (pvId.onRelation PVRel.le) ![yk, wB] ∧
              Structure.RelMap (pvId.onRelation PVRel.le)
                ![wk, s.realize (Sum.elim Fin.elim0
                  ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, ik], yk])] ∧
              (∀ l : M.Carrier, (Structure.RelMap (pvId.onRelation PVRel.le) ![l, k] ∧ l ≠ k) →
                Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, l] ≠ ik) ∧
              φ0.Realize Fin.elim0
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, ik], yk, wk]) := by
          intro k hkt
          rw [← hbody3Eq M.Carrier ![N, X] ![t, p, k], BoundedFormula.realize_imp, realize_pvLt]
          have hkt' : Structure.RelMap (pvId.onRelation PVRel.le)
              ![kT3.realize (Sum.elim ![N, X] ![t, p, k]),
                tT3.realize (Sum.elim ![N, X] ![t, p, k])] ∧
              kT3.realize (Sum.elim ![N, X] ![t, p, k]) ≠
                tT3.realize (Sum.elim ![N, X] ![t, p, k]) := by
            simpa [kT3, tT3, Term.realize] using hkt
          rw [imp_iff_right hkt', ← hbody3aEq M.Carrier ![N, X] ![t, p, k],
            BoundedFormula.realize_inf, ← hconjEq M.Carrier ![N, X] ![t, p, k],
            BoundedFormula.realize_inf (φ := distPi),
            ← hdistEq M.Carrier ![N, X] ![t, p, k] ]
          have hdistR : distForm.Realize ![N, X] ![t, p, k] ↔
              ∀ l : M.Carrier, (Structure.RelMap (pvId.onRelation PVRel.le) ![l, k] ∧ l ≠ k) →
                Structure.funMap (pvId.onFunction (pvSeqGet 0))
                    ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![p], l] ≠
                  Structure.funMap (pvId.onFunction (pvSeqGet 0))
                    ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![p], k] := by
            dsimp only [distForm]
            rw [realize_sbdAll]
            constructor
            · intro h l hlk
              have hlN : Structure.RelMap (pvId.onRelation PVRel.le)
                  ![l, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] :=
                pv0_le_trans hlk.1 (pv0_le_trans hkt.1 (pv0_le_trans htLe (pv0_b_le_id hb _)))
              have h1 := h l (by simpa [realize_pvBitLenT, realize_pvFuncT1, nT3] using hlN)
              rw [hsn4, BoundedFormula.realize_imp, realize_pvLt, BoundedFormula.realize_not,
                BoundedFormula.realize_bdEqual] at h1
              simpa [lT4, kT4, idxT4, pT4, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2,
                Term.realize] using h1 (by simpa [lT4, kT4, Term.realize] using hlk)
            · intro h l _
              rw [hsn4, BoundedFormula.realize_imp, realize_pvLt, BoundedFormula.realize_not,
                BoundedFormula.realize_bdEqual]
              intro hlk
              simpa [lT4, kT4, idxT4, pT4, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2,
                Term.realize] using h l (by simpa [lT4, kT4, Term.realize] using hlk)
          have hφ0R : φ0Sub.Realize ![N, X] ![t, p, k] ↔
              φ0.Realize Fin.elim0
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                    ![X, Structure.funMap (pvId.onFunction (pvSeqGet 0))
                      ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![p], k] ],
                  Structure.funMap (pvId.onFunction (pvFst 0))
                    ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                      ![Structure.funMap (pvId.onFunction (pvFst 0)) ![p], k] ],
                  Structure.funMap (pvId.onFunction (pvSnd 0))
                    ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                      ![Structure.funMap (pvId.onFunction (pvFst 0)) ![p], k] ] ] := by
            dsimp only [φ0Sub]
            rw [realize_substVar]
            refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ0)
              (by ext a; exact Fin.elim0 a) ?_)
            ext r; fin_cases r <;>
              simp [xIdxkT3, ykT3, wkT3, idxkT3, yUkT3, yUT3, idxT3, xT3, pT3, kT3,
                realize_pvSeqGetT,
                realize_pvFuncT1, Term.realize]
          have hsValR : sValT3.realize (Sum.elim ![N, X] ![t, p, k]) =
              s.realize (Sum.elim Fin.elim0
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                    ![X, Structure.funMap (pvId.onFunction (pvSeqGet 0))
                      ![Structure.funMap (pvId.onFunction (pvSnd 0)) ![p], k] ],
                  Structure.funMap (pvId.onFunction (pvFst 0))
                    ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                      ![Structure.funMap (pvId.onFunction (pvFst 0)) ![p], k] ] ]) := by
            dsimp only [sValT3]
            rw [Term.realize_subst]
            congr 1; ext (a | r)
            · exact Fin.elim0 a
            · fin_cases r <;>
                simp [xIdxkT3, ykT3, idxkT3, yUkT3, yUT3, idxT3, xT3, pT3, kT3, realize_pvSeqGetT,
                  realize_pvFuncT1, Term.realize]
          rw [hdistR, hφ0R]
          simp only [chk3, BoundedFormula.realize_inf, realize_pvLt, realize_pvLe, hsValR,
            idxkT3, ykT3, wkT3, yUkT3, yUT3, idxT3, bnT3, wBT3, nT3, pT3, kT3, realize_pvBitLenT,
            realize_pvSeqGetT, realize_pvFuncT1, Term.realize, Sum.elim_inl,
            Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
            fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩
        refine ⟨fun ⟨hh, hall⟩ => ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, fun k hkt => ?_⟩,
          fun ⟨h1, h2, h3, h4, hall⟩ => ⟨⟨h1, h2, h3, h4⟩, fun k hk => ?_⟩⟩
        · have hkB : Structure.RelMap (pvId.onRelation PVRel.le)
              ![k, (pvFuncT pvId b ![pvBitLenT pvId nT2]).realize (Sum.elim ![N, X] ![t, p])] := by
            simpa [realize_pvBitLenT, realize_pvFuncT1, nT2] using pv0_le_trans hkt.1 htLe
          have h1 := hall k hkB
          rw [hsn3] at h1
          exact (hbodyR k hkt).mp h1
        · rw [hsn3, ← hbody3Eq M.Carrier ![N, X] ![t, p, k], BoundedFormula.realize_imp,
          realize_pvLt]
          intro hkt
          have hkt' : Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t := by
            simpa [kT3, tT3, Term.realize] using hkt
          have h1 := (hbodyR k hkt').mpr (hall k hkt')
          rw [← hbody3Eq M.Carrier ![N, X] ![t, p, k], BoundedFormula.realize_imp,
            realize_pvLt] at h1
          exact h1 hkt
      dsimp only [ψ]
      rw [realize_bdEx]
      constructor
      · rintro ⟨p, _, hp⟩
        rw [hsn2, hinner_real] at hp
        exact ⟨_, _, hp⟩
      · rintro ⟨yU, idx, _, _, hyUlen, _, hall⟩
        let sBVal := sB.realize (Sum.elim ![N, X] Fin.elim0)
        let pairCap := Structure.funMap (pvId.onFunction (pvPairBound 0)) ![wB, sBVal]
        let idx' := Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![idx, t, N, N]
        have htN : Structure.RelMap (pvId.onRelation PVRel.le)
            ![t, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] :=
          pv0_le_trans htLe (pv0_b_le_id hb _)
        let rePairFn : ℕ → ℕ := fun a => pvPairFn (pvFstFn a) (pvSndFn a)
        have hrePairComp : ComputableInPolyTime rePairFn encNat encNat :=
          computableInPolyTime_pvPairFn.comp
            (computableInPolyTime_pvFstFn.prod computableInPolyTime_pvSndFn)
        let rePairSym : PVFunc 0 1 := pvUnary rePairFn hrePairComp
        let yUcan := Structure.funMap (pvId.onFunction (pvSeqApply rePairSym)) ![yU]
        have hyUcan_get : ∀ k : M.Carrier,
            (Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t) →
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yUcan, k] =
              Structure.funMap (pvId.onFunction (pvPair 0))
                ![Structure.funMap (pvId.onFunction (pvFst 0))
                    ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ],
                  Structure.funMap (pvId.onFunction (pvSnd 0))
                    ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ] ] := by
          intro k hk
          have h := pv0_fact (M := M)
            (pvLt pvId (fv 1) (pvFuncT pvId (pvSeqLen 0) ![fv 0]) ⟹
              (pvSeqGetT pvId (pvFuncT pvId (pvSeqApply rePairSym) ![fv 0]) (fv 1) ='
                pvFuncT pvId (pvPair 0)
                  ![pvFuncT pvId (pvFst 0) ![pvSeqGetT pvId (fv 0) (fv 1)],
                    pvFuncT pvId (pvSnd 0) ![pvSeqGetT pvId (fv 0) (fv 1)] ]))
            ((isQF_lt0 _ _).imp (isQF_eq0 _ _)) (fun v => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
                BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1,
                  realize_pvFuncT2, fv,
                Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqLen_fn, pvSeqGet_fn,
                pvSeqApply_fn, rePairSym, pvUnary_fn, pvPair_fn, pvFst_fn, pvSnd_fn,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rintro ⟨h1, h2⟩
              exact pvSeqGetFn_apply _ (Nat.lt_of_le_of_ne h1 h2)) ![yU, k]
          simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
            BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2,
              fv,
            Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hyUlen] at h
          exact h hk
        let yUfin := Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![yUcan, t, N, pairCap]
        let p := Structure.funMap (pvId.onFunction (pvPair 0)) ![yUfin, idx']
        have hyUfin_le : Structure.RelMap (pvId.onRelation PVRel.le)
            ![yUfin, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![N, pairCap] ] :=
          pv0_seq_le_bound (pv0_seqIs_trunc ..) (by rw [pv0_seqLen_trunc_of_le htN]; exact htN)
            (pv0_seqMax_trunc_le ..)
        have hidx'_le : Structure.RelMap (pvId.onRelation PVRel.le)
            ![idx', Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![N, N] ] :=
          pv0_seq_le_bound (pv0_seqIs_trunc ..) (by rw [pv0_seqLen_trunc_of_le htN]; exact htN)
            (pv0_seqMax_trunc_le ..)
        have hp_le : Structure.RelMap (pvId.onRelation PVRel.le)
            ![p, pBoundT.realize (Sum.elim ![N, X] ![t])] := by
          have hsB_eq : sBT1.realize (Sum.elim ![N, X] ![t]) = sBVal := by
            dsimp only [sBT1, sBVal]; rw [Term.realize_relabel]; congr 1; ext (a | r)
            · rfl
            · exact Fin.elim0 r
          simpa only [pBoundT, yUB1, idxB1, pairB1, wBT1, nT1, realize_pvFuncT2, realize_pvFuncT1,
            hsB_eq, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] using pv0_pair_le_bound hyUfin_le hidx'_le
        refine ⟨p, hp_le, ?_⟩
        rw [hsn2, hinner_real]
        simp only [p, pv0_fst_pair, pv0_snd_pair]
        refine ⟨pv0_seqIs_trunc .., pv0_seqIs_trunc .., pv0_seqLen_trunc_of_le htN,
          pv0_seqLen_trunc_of_le htN, fun k hkt => ?_⟩
        obtain ⟨hikB, hykW, hwkS, hdist, hφ0k⟩ := hall k hkt
        have hkN : Structure.RelMap (pvId.onRelation PVRel.le)
            ![k, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] ∧
            k ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] :=
          ⟨pv0_le_trans hkt.1 htN,
            fun heq => hkt.2 (pv0_le_antisymm hkt.1 (by rw [heq]; exact htN))⟩
        have hikN : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, k], N] :=
          pv0_le_trans hikB.1 (pv0_le_trans (pv0_b_le_id hb _) (pv0_bitLen_le_self N))
        have hidx'_k : Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx', k] =
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, k] :=
          pv0_seqGet_trunc_lt hkt hkN hikN
        have hwk_sB : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSnd 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU, k] ], sBVal] :=
          pv0_le_trans hwkS (hsB_spec N X _ _ (pv0_seqGet_le_seqMax hprem.1 _) hykW)
        have hyUk_le : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yUcan, k], pairCap] := by
          rw [hyUcan_get k hkt]
          exact pv0_pair_le_bound hykW hwk_sB
        have hyUfin_k : Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yUfin, k] =
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yUcan, k] :=
          pv0_seqGet_trunc_lt hkt hkN hyUk_le
        rw [hidx'_k, hyUfin_k, hyUcan_get k hkt, pv0_fst_pair, pv0_snd_pair]
        refine ⟨hikB, hykW, hwkS, fun l hlk => ?_, hφ0k⟩
        have hlt : Structure.RelMap (pvId.onRelation PVRel.le) ![l, t] ∧ l ≠ t :=
          ⟨pv0_le_trans hlk.1 hkt.1, fun heq => hlk.2 (pv0_le_antisymm hlk.1
            (by rw [heq]; exact hkt.1))⟩
        have hlN : Structure.RelMap (pvId.onRelation PVRel.le)
            ![l, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] ∧
            l ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] :=
          ⟨pv0_le_trans hlt.1 htN, fun heq => hlt.2 (pv0_le_antisymm hlt.1
            (by rw [heq]; exact htN))⟩
        have hilB := (hall l hlt).1
        have hilN : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx, l], N] :=
          pv0_le_trans hilB.1 (pv0_le_trans (pv0_b_le_id hb _) (pv0_bitLen_le_self N))
        rw [pv0_seqGet_trunc_lt hlt hlN hilN]
        exact hdist l hlk
    -- Apply `LMAX(sΣ^b_{i+1}, b)` to `ψ` starting at `t = 0`.
    have hψ0 : ψ.Realize ![N, X] ![Structure.funMap (pvId.onFunction (pvZero 0)) ![] ] := by
      rw [hψ_real _ (pv0_zero_le _)]
      refine ⟨Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) ![],
        Structure.funMap (pvId.onFunction (pvSeqEmpty 0)) ![],
        pv0_seqIs_empty, pv0_seqIs_empty, pv0_seqLen_empty, pv0_seqLen_empty, fun k hk => ?_⟩
      exact absurd (pv0_le_antisymm hk.1 (pv0_zero_le _)) hk.2
    obtain ⟨t, htb, hψt, hmax⟩ := (realize_lmaxBAxiom pvId b ψ).mp
      (hLmax.realize_of_mem _ ⟨2, ψ, hψ, rfl⟩) ![N, X] N hψ0
    obtain ⟨yU, idx, _, _, hyUlen, hidxlen, hall⟩ := (hψ_real t htb).mp hψt
    let ys := Structure.funMap (pvId.onFunction (pvSeqApply (pvFst 0))) ![yU]
    let Y0 := Structure.funMap (pvId.onFunction (pvSeqCompose 0)) ![ys, idx, bN, N]
    let Y := Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![Y0, bN, N, wB]
    have hysLen : Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![ys] = t := by
      rw [pv0_seqLen_apply_fst, hyUlen]
    have hYis : Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![Y] =
        Structure.funMap (pvId.onFunction (pvOne 0)) ![] := pv0_seqIs_trunc ..
    have hYlen : Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![Y] = bN :=
      pv0_seqLen_trunc_of_le (pv0_b_le_id hb _)
    have hYmax : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![Y], wB] := pv0_seqMax_trunc_le ..
    have hYbound : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Y, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![N, wB] ] :=
      pv0_seq_le_bound hYis (by rw [hYlen]; exact pv0_b_le_id hb _) hYmax
    refine ⟨Y, hYbound, ⟨hYis, hYlen, hYmax⟩, fun j hj z hz hφz => ?_⟩
    by_cases hfound : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j],
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idx] ] ∧
        Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ≠
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idx]
    · have hjN : Structure.RelMap (pvId.onRelation PVRel.le)
          ![j, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] ∧
          j ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] :=
        ⟨pv0_le_trans hj.1 (pv0_b_le_id hb _),
          fun heq => hj.2 (pv0_le_antisymm hj.1 (by rw [heq]; exact pv0_b_le_id hb _))⟩
      obtain ⟨hidx_r, hY0_r⟩ := pv0_seqFirstIdx_hit (by rw [hysLen, hidxlen]) hj hjN hfound
        fun l k hlk hkl => (hall k (by rwa [hidxlen] at hkl)).2.2.2.1 l hlk
      have hrlt : Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j], t] ∧
          Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ≠ t := by
        rwa [hidxlen] at hfound
      have hys_r : Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![ys, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ] =
          Structure.funMap (pvId.onFunction (pvFst 0))
            ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![yU, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ] ] :=
        pv0_seqGet_apply_fst (by rwa [hyUlen])
      obtain ⟨_, hykW, hwkS, _, hφ0r⟩ := hall _ hrlt
      have hY_r : Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j] =
          Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y0, j] :=
        pv0_seqGet_trunc_lt hj hjN (by rw [hY0_r, hys_r]; exact hykW)
      rw [realize_bdEx]
      refine ⟨Structure.funMap (pvId.onFunction (pvSnd 0))
        ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![yU, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ] ], ?_, ?_⟩
      · rw [hY_r, hY0_r, hys_r]; simpa [hidx_r] using hwkS
      · have hsn : Fin.snoc ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
            Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j] ]
            (Structure.funMap (pvId.onFunction (pvSnd 0))
              ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                ![yU, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ] ]) =
            ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
              Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j],
              Structure.funMap (pvId.onFunction (pvSnd 0))
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
                  ![yU, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idx, j] ] ] ] := by
          ext r; fin_cases r <;> rfl
        rw [hsn, hY_r, hY0_r, hys_r]; simpa [hidx_r] using hφ0r
    · exfalso
      have htLt : Structure.RelMap (pvId.onRelation PVRel.le) ![t, bN] ∧ t ≠ bN := by
        rw [← hidxlen]
        exact pv0_pigeon_lt hj fun k hk => by
          have hkt : Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t := by
            rwa [hidxlen] at hk
          obtain ⟨hikB, _, _, hdist, _⟩ := hall k hkt
          exact ⟨hikB, pv0_seqFirstIdx_miss hfound hk, hdist⟩
      have ht1Le : Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![t], bN] :=
        pv0_succ_le_of_lt htLt
      rw [realize_bdEx] at hφz
      obtain ⟨w, hwS, hφ0w⟩ := hφz
      have hψt1 : ψ.Realize ![N, X] ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![t] ] := by
        rw [hψ_real _ ht1Le]
        let yU' := Structure.funMap (pvId.onFunction (pvSeqExt 0))
          ![yU, Structure.funMap (pvId.onFunction (pvPair 0)) ![z, w] ]
        let idx' := Structure.funMap (pvId.onFunction (pvSeqExt 0)) ![idx, j]
        refine ⟨yU', idx', pv0_seqIs_ext .., pv0_seqIs_ext ..,
          by rw [pv0_seqLen_ext, hyUlen], by rw [pv0_seqLen_ext, hidxlen], fun k hk => ?_⟩
        have hkLe : Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] := pv0_le_of_lt_succ hk
        by_cases hkt : k = t
        · subst hkt
          have hgetY : Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![yU', k] =
              Structure.funMap (pvId.onFunction (pvPair 0)) ![z, w] := by
            rw [← hyUlen]; exact pv0_seqGet_ext_last ..
          have hgetI : Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idx', k] = j := by
            rw [← hidxlen]; exact pv0_seqGet_ext_last ..
          rw [hgetY, hgetI, pv0_fst_pair, pv0_snd_pair]
          refine ⟨hj, hz, hwS, fun l hlk => ?_, ?_⟩
          · rw [pv0_seqGet_ext_lt (by rwa [hidxlen])]
            exact pv0_seqFirstIdx_miss hfound (by rwa [hidxlen])
          · have hsn : Fin.snoc ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z] w =
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z, w] := by
              ext r; fin_cases r <;> rfl
            rwa [hsn] at hφ0w
        · have hklt : Structure.RelMap (pvId.onRelation PVRel.le) ![k, t] ∧ k ≠ t := ⟨hkLe, hkt⟩
          rw [pv0_seqGet_ext_lt (s := yU) (by rwa [hyUlen]),
            pv0_seqGet_ext_lt (s := idx) (by rwa [hidxlen])]
          obtain ⟨hikB, hykW, hwkS, hdist, hφ0k⟩ := hall k hklt
          refine ⟨hikB, hykW, hwkS, fun l hlk => ?_, hφ0k⟩
          have hlt : Structure.RelMap (pvId.onRelation PVRel.le) ![l, t] ∧ l ≠ t :=
            ⟨pv0_le_trans hlk.1 hklt.1, fun heq => hlk.2 (pv0_le_antisymm hlk.1
              (by rw [heq]; exact hklt.1))⟩
          rw [pv0_seqGet_ext_lt (by rwa [hidxlen])]
          exact hdist l hlk
      exact hmax _ ht1Le (pv0_lt_succ_self t) hψt1

/-- **Proposition (`prop:psi`, `separations.tex:49-59`)**:
For any valid bound `b`, witness bound `wBnd`, `i : ℕ`, and `φ : sΣ^b_{i+1}`,
`TPV 0 + BB(sΣ^b_{i+1}, b) ⊢ Ψ_b` (and hence `T^i_2 + BB(sΣ^b_{i+1}, b) ⊢ Ψ_b`). -/
theorem prop_psi {b : PVFunc 0 1} (hb : IsValidBound b) (wBnd : PVFunc 0 1) {i : ℕ}
    (φ : (PVLang 0).BoundedFormula (Fin 0) 2) (hφ : IsStrictSigmaB (i + 1) φ) :
    (TPV 0 ∪ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ
      psiSentence b wBnd φ := by
  let nT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inl 0)
  let xT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inl 1)
  let bnT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := pvFuncT pvId b ![pvBitLenT pvId nT2]
  let wBT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := pvFuncT pvId wBnd ![nT2]
  let jT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 0)
  let zT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 1)
  let φSub : (PVLang 0).BoundedFormula (Fin 2) 2 :=
    substVar (Sum.elim Fin.elim0 ![pvSeqGetT pvId xT2 jT2, zT2]) φ
  have hφSub : IsStrictSigmaB (i + 1) φSub := isStrictBArith_substVar hφ _
  obtain ⟨θ1, hθ1, hθ1Eq⟩ := strict_guard_and (pvLe pvId zT2 wBT2)
    (BoundedFormula.IsAtomic.rel _ _).isQF φSub hφSub
  obtain ⟨θ, hθ, hθEq⟩ := strict_guard_imp (pvLt pvId jT2 bnT2)
    ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not)
    θ1 hθ1
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
  rw [realize_psiSentence]
  intro N X bN wB _
  by_cases hA : ∃ j : M.Carrier,
      (Structure.RelMap (pvId.onRelation PVRel.le) ![j, bN] ∧ j ≠ bN) ∧
      ∀ z : M.Carrier, Structure.RelMap (pvId.onRelation PVRel.le) ![z, wB] →
        ¬φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z]
  · exact Or.inl hA
  · right
    push Not at hA
    have hθR : ∀ j z : M.Carrier, θ.Realize ![N, X] ![j, z] ↔
        ((Structure.RelMap (pvId.onRelation PVRel.le) ![j, bN] ∧ j ≠ bN) →
          Structure.RelMap (pvId.onRelation PVRel.le) ![z, wB] ∧
            φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z]) := by
      intro j z
      have hφSubR : φSub.Realize ![N, X] ![j, z] ↔
          φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z] := by
        dsimp only [φSub]
        rw [realize_substVar]
        refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a) ?_)
        ext r; fin_cases r <;>
          simp [xT2, jT2, zT2, realize_pvSeqGetT, Term.realize]
      rw [← hθEq M.Carrier ![N, X] ![j, z], BoundedFormula.realize_imp, realize_pvLt,
        ← hθ1Eq M.Carrier ![N, X] ![j, z], BoundedFormula.realize_inf, realize_pvLe, hφSubR]
      simp only [jT2, zT2, bnT2, wBT2, nT2, realize_pvBitLenT, realize_pvFuncT1, Term.realize,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rfl
    have hbb := (realize_bbBAxiom pvId b θ).mp
      (M.is_model.realize_of_mem _ (Or.inr ⟨2, θ, hθ, rfl⟩)) ![N, X] N wB
    dsimp only at hbb
    obtain ⟨W, hW⟩ := hbb fun j hj => by
      by_cases hlt : j = bN
      · refine ⟨Structure.funMap (pvId.onFunction (pvZero 0)) ![], pv0_zero_le _, ?_⟩
        rw [hθR]; intro hcon; exact absurd hlt hcon.2
      · obtain ⟨z, hz, hφz⟩ := hA j ⟨hj, hlt⟩
        exact ⟨z, hz, (hθR j z).mpr fun _ => ⟨hz, hφz⟩⟩
    let Y := Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![W, bN, N, wB]
    have hYis : Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![Y] =
        Structure.funMap (pvId.onFunction (pvOne 0)) ![] := pv0_seqIs_trunc ..
    have hYlen : Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![Y] = bN :=
      pv0_seqLen_trunc_of_le (pv0_b_le_id hb _)
    have hYmax : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![Y], wB] := pv0_seqMax_trunc_le ..
    have hYb : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Y, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![N, wB] ] :=
      pv0_seq_le_bound hYis (by rw [hYlen]; exact pv0_b_le_id hb _) hYmax
    refine ⟨Y, hYb, ⟨hYis, hYlen, hYmax⟩, fun j hj => ?_⟩
    obtain ⟨hWjLe, hφj⟩ := (hθR j _).mp (hW j hj.1) hj
    have hjN : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] ∧
        j ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] :=
      ⟨pv0_le_trans hj.1 (pv0_b_le_id hb _),
        fun heq => hj.2 (pv0_le_antisymm hj.1 (by rw [heq]; exact pv0_b_le_id hb _))⟩
    rwa [pv0_seqGet_trunc_lt hj hjN hWjLe]


/-! ### Representing `Π^p_i` relations by strict `sΠ^b_i` formulas in `PVLang 0` -/

theorem bitsToCode0_lt_two_pow (w : List Bool) : bitsToCode0 w < 2 ^ (w.length + 1) :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (bitsToCode0_size_le w))

/-- Every `Alternation pol ps V` over a polynomial-time verifier `V` on `(ℕ × ℕ) × List Bool`
(encoded via `codeToBits0`) is represented on `ℕ` by a strict `sΣ^b_k` / `sΠ^b_k` formula in
`PVLang 0` (`k = ps.length`). -/
theorem exists_strictBArith_of_alternation :
    ∀ (ps : List (Polynomial ℕ)) (pol : Bool) (acc : ℕ)
      (V : (List Bool × List Bool) × List Bool → Bool)
      (_ : ComputableInPolyTime V (encPair (encPair encBits encBits) encBits) encBool),
      ∃ φ : (PVLang 0).BoundedFormula (Fin 2) acc,
        IsStrictBArith pol ps.length φ ∧
        ∀ (a b : ℕ) (us : Fin acc → ℕ),
          @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) acc φ ![a, b] us ↔
            Alternation pol
              (ps.map fun p => p.eval (codeToBits0 a).length)
              (fun w => V ((codeToBits0 a, codeToBits0 b),
                ((List.ofFn fun j : Fin acc => codeToBits0 (us j)).flatten ++ w)) = true) := by
  intro ps
  induction ps with
  | nil =>
    intro pol acc V hV
    let eSum : Fin 2 ⊕ Fin acc ≃ Fin (2 + acc) := finSumFinEquiv
    let fn : (Fin (2 + acc) → ℕ) → ℕ := fun v =>
      let a := codeToBits0 (v (eSum (Sum.inl 0)))
      let b := codeToBits0 (v (eSum (Sum.inl 1)))
      let pref := (List.ofFn fun j : Fin acc => codeToBits0 (v (eSum (Sum.inr j)))).flatten
      if V ((a, b), pref) then 1 else 0
    have hfnComp : ComputableInPolyTime fn (encFinVec encNat (2 + acc)) encNat := by
      have ha := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply 0 (eSum (Sum.inl 0)))
      have hb := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply 0 (eSum (Sum.inl 1)))
      have hlist : ComputableInPolyTime
          (fun v : Fin (2 + acc) → ℕ =>
            List.ofFn fun j : Fin acc => codeToBits0 (v (eSum (Sum.inr j))))
          (encFinVec encNat (2 + acc)) (encList encBits) := by
        have hgo : ∀ (r : ℕ) (f : Fin r → Fin (2 + acc)),
            ComputableInPolyTime
              (fun v : Fin (2 + acc) → ℕ => List.ofFn fun j : Fin r => codeToBits0 (v (f j)))
              (encFinVec encNat (2 + acc)) (encList encBits) := by
          intro r
          induction r with
          | zero => intro _; exact .const []
          | succ r ihr =>
            intro f
            have h0 := computableInPolyTime_codeToBits0.comp
              (computableInPolyTime_finVec_apply 0 (f 0))
            have htl := ihr (fun j => f j.succ)
            convert (ComputableInPolyTime.cons encBits).comp (h0.prod htl) using 1
            funext v; simp [List.ofFn_succ]
        exact hgo acc (fun j => eSum (Sum.inr j))
      have hpref := computableInPolyTime_flattenBits.comp hlist
      have hval := hV.comp ((ha.prod hb).prod hpref)
      exact ComputableInPolyTime.ite' hval (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)
    let fSym : PVFunc 0 (2 + acc) := pvFuncOfPlain fn hfnComp
    let φ : (PVLang 0).BoundedFormula (Fin 2) acc :=
      Term.func fSym (fun r => Term.var (eSum.symm r)) =' pvOneT pvId
    refine ⟨φ, .zero (.of_isQF (BoundedFormula.IsAtomic.equal _ _).isQF), fun a b us => ?_⟩
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [φ, BoundedFormula.realize_bdEqual, Term.realize, realize_pvOneT, pv0_nat_fun0,
      pvNatStructure_funMap, pvOne_fn, fSym, pvFuncOfPlain_fn, List.map_nil, alternation_nil,
      List.append_nil, fn, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    cases V ((codeToBits0 a, codeToBits0 b),
      (List.ofFn fun j : Fin acc => codeToBits0 (us j)).flatten) <;> simp
  | cons p ps ih =>
    intro pol acc V hV
    obtain ⟨φ', hφ', hφ'Real⟩ := ih (!pol) (acc + 1) V hV
    let lenFn : (Fin 2 → ℕ) → ℕ := fun v => p.eval (codeToBits0 (v 0)).length
    have hlenComp : ComputableInPolyTime lenFn (encFinVec encNat 2) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        (ComputableInPolyTime.length_bits.comp
          (computableInPolyTime_codeToBits0.comp (computableInPolyTime_finVec_apply 0 0)))
    let bndFn : (Fin 2 → ℕ) → ℕ := fun v => 2 ^ (lenFn v + 1)
    have hbndComp : ComputableInPolyTime bndFn (encFinVec encNat 2) encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add.comp (hlenComp.prod (.const 1)))
    let bndSym : PVFunc 0 2 := pvFuncOfPlain bndFn hbndComp
    let chkFn : (Fin 3 → ℕ) → ℕ := fun v =>
      if (codeToBits0 (v 2)).length = lenFn ![v 0, v 1] then 1 else 0
    have hchkComp : ComputableInPolyTime chkFn (encFinVec encNat 3) encNat := by
      have h0 := computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 0
      have h1 := computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 1
      have h2 := computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 2
      have hpair01 : ComputableInPolyTime (fun v : Fin 3 → ℕ => ![v 0, v 1])
          (encFinVec encNat 3) (encFinVec encNat 2) :=
        computableInPolyTime_finVec_mk fun j => by
          fin_cases j
          · exact h0
          · exact h1
      have hl1 := ComputableInPolyTime.length_bits.comp (computableInPolyTime_codeToBits0.comp h2)
      have hl2 := hlenComp.comp hpair01
      have hcond := ComputableInPolyTime.decide_eq' hl1 hl2
      exact (ComputableInPolyTime.ite' hcond (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)).of_enc_eq fun v => congrArg encNat (by
          simp only [chkFn, decide_eq_true_eq, Function.comp_apply])
    let chkSym : PVFunc 0 3 := pvFuncOfPlain chkFn hchkComp
    let bndT : (PVLang 0).Term (Fin 2 ⊕ Fin acc) :=
      Term.func bndSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]
    let chkForm : (PVLang 0).BoundedFormula (Fin 2) (acc + 1) :=
      Term.func chkSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1),
        Term.var (Sum.inr (Fin.last acc))] =' pvOneT pvId
    have hchkQF : chkForm.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
    have hchkReal : ∀ (a b : ℕ) (us : Fin acc → ℕ) (u : ℕ),
        @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) (acc + 1) chkForm
          ![a, b] (Fin.snoc us u) ↔ (codeToBits0 u).length = lenFn ![a, b] := by
      intro a b us u
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [chkForm, BoundedFormula.realize_bdEqual, Term.realize, realize_pvOneT,
        pv0_nat_fun0, pvNatStructure_funMap, pvOne_fn, chkSym, pvFuncOfPlain_fn]
      have hv : (fun r : Fin 3 => (![Term.var (Sum.inl 0), Term.var (Sum.inl 1),
          (Term.var (Sum.inr (Fin.last acc)) : (PVLang 0).Term (Fin 2 ⊕ Fin (acc + 1)))] r).realize
          (Sum.elim ![a, b] (Fin.snoc us u))) = ![a, b, u] := by
        ext r; fin_cases r <;> simp
      rw [hv]
      simp only [chkFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      split_ifs with h <;> simp
    have hflat_snoc : ∀ (us : Fin acc → ℕ) (u : ℕ) (rest : List Bool),
        (List.ofFn fun j : Fin (acc + 1) => codeToBits0 (Fin.snoc (α := fun _ => ℕ) us u j)).flatten
            ++ rest =
          (List.ofFn fun j : Fin acc => codeToBits0 (us j)).flatten ++ (codeToBits0 u ++ rest) := by
      intro us u rest
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        List.append_assoc]
      simp
    cases pol
    · obtain ⟨body, hbody, hbodyEq⟩ := strict_guard_imp chkForm hchkQF φ' hφ'
      refine ⟨bdAll pvId bndT body, .bdAll bndT hbody, fun a b us => ?_⟩
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      have hNat0 : ℕ ⊨ TPV 0 := nat_models_TPV 0
      rw [realize_bdAll, List.map_cons, alternation_false_cons]
      have hbndR : bndT.realize (Sum.elim ![a, b] us) = bndFn ![a, b] := by
        simp only [bndT, Term.realize, pvNatStructure_funMap, bndSym, pvFuncOfPlain_fn]
        congr 1
      constructor
      · intro hall w hw
        have huLe : bitsToCode0 w ≤ bndFn ![a, b] := by
          simp only [bndFn, lenFn, Matrix.cons_val_zero]
          rw [← hw]; exact Nat.le_of_lt (bitsToCode0_lt_two_pow w)
        have h1 := hall (bitsToCode0 w) (by rw [pv0_nat_rel0, hbndR]; exact huLe)
        rw [← hbodyEq ℕ ![a, b] (Fin.snoc us (bitsToCode0 w)), BoundedFormula.realize_imp,
          hchkReal, codeToBits0_bitsToCode0] at h1
        have h2 := (hφ'Real a b (Fin.snoc us (bitsToCode0 w))).mp (h1 hw)
        refine (alternation_congr fun rest => ?_).mp h2
        rw [hflat_snoc, codeToBits0_bitsToCode0]
      · intro hall u _
        rw [← hbodyEq ℕ ![a, b] (Fin.snoc us u), BoundedFormula.realize_imp, hchkReal]
        intro hlen
        have h1 := hall (codeToBits0 u) hlen
        exact (hφ'Real a b (Fin.snoc us u)).mpr
          ((alternation_congr fun rest => by rw [hflat_snoc]).mpr h1)
    · obtain ⟨body, hbody, hbodyEq⟩ := strict_guard_and chkForm hchkQF φ' hφ'
      refine ⟨bdEx pvId bndT body, .bdEx bndT hbody, fun a b us => ?_⟩
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      have hNat0 : ℕ ⊨ TPV 0 := nat_models_TPV 0
      rw [realize_bdEx, List.map_cons, alternation_true_cons]
      have hbndR : bndT.realize (Sum.elim ![a, b] us) = bndFn ![a, b] := by
        simp only [bndT, Term.realize, pvNatStructure_funMap, bndSym, pvFuncOfPlain_fn]
        congr 1
      constructor
      · rintro ⟨u, _, hbu⟩
        rw [← hbodyEq ℕ ![a, b] (Fin.snoc us u), BoundedFormula.realize_inf, hchkReal] at hbu
        refine ⟨codeToBits0 u, hbu.1, ?_⟩
        exact (alternation_congr fun rest => by rw [hflat_snoc]).mp
          ((hφ'Real a b (Fin.snoc us u)).mp hbu.2)
      · rintro ⟨w, hw, hrest⟩
        have huLe : bitsToCode0 w ≤ bndFn ![a, b] := by
          simp only [bndFn, lenFn, Matrix.cons_val_zero]
          rw [← hw]; exact Nat.le_of_lt (bitsToCode0_lt_two_pow w)
        refine ⟨bitsToCode0 w, by rw [pv0_nat_rel0, hbndR]; exact huLe, ?_⟩
        rw [← hbodyEq ℕ ![a, b] (Fin.snoc us (bitsToCode0 w)), BoundedFormula.realize_inf,
          hchkReal, codeToBits0_bitsToCode0]
        refine ⟨hw, (hφ'Real a b (Fin.snoc us (bitsToCode0 w))).mpr ?_⟩
        exact (alternation_congr fun rest => by rw [hflat_snoc, codeToBits0_bitsToCode0]).mpr hrest

/-- Every language `L ∈ Σ^p_{i+1}` has a polynomial witness length `pL`, a `Δ^p_{i+1}` verifier
`V` computable in polynomial time with `canonicalSigmaPOracle i`, and a strict `sΠ^b_i` formula
`φ` in `PVLang 0` agreeing on `ℕ` with `(codeToBits0 y).length = pL.eval (codeToBits0 x).length ∧
V (codeToBits0 x, codeToBits0 y) = true`. -/
theorem exists_strictPiB_verifier_of_mem_SigmaP_succ {i : ℕ} {L : Set (List Bool)}
    (hL : L ∈ SigmaP (i + 1) encBits) :
    ∃ (pL : Polynomial ℕ) (V : List Bool × List Bool → Bool)
      (_ : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
        (encPair encBits encBits) encBool)
      (φ : (PVLang 0).BoundedFormula (Fin 0) 2),
      IsStrictPiB i φ ∧
      (∀ x : List Bool, x ∈ L ↔ ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true) ∧
      (∀ a b : ℕ,
        @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 0) 2 φ Fin.elim0 ![a, b] ↔
          (codeToBits0 b).length = pL.eval (codeToBits0 a).length ∧
            V (codeToBits0 a, codeToBits0 b) = true) := by
  classical
  obtain ⟨ps, V0, hpsLen, hV0, hAlt⟩ := (mem_SigmaP (k := i + 1)).mp hL
  cases ps with
  | nil => simp at hpsLen
  | cons pL ps' =>
    simp only [List.length_cons, Nat.succ.injEq] at hpsLen
    let V0' : (List Bool × List Bool) × List Bool → Bool := fun t => V0 (t.1.1, t.1.2 ++ t.2)
    have hV0' : ComputableInPolyTime V0' (encPair (encPair encBits encBits) encBits) encBool := by
      have h1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
      have h2 := ComputableInPolyTime.snd (encPair encBits encBits) encBits
      exact hV0.comp (h1.fst'.prod (ComputableInPolyTime.bitsAppend h1.snd' h2))
    obtain ⟨φ0, hφ0, hφ0Real⟩ := exists_strictBArith_of_alternation ps' false 0 V0' hV0'
    rw [hpsLen] at hφ0
    let φ0' : (PVLang 0).BoundedFormula (Fin 0) 2 :=
      substVar (Sum.elim ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] Fin.elim0) φ0
    have hφ0' : IsStrictPiB i φ0' := isStrictBArith_substVar hφ0 _
    -- Eliminate `φ0'` into a QF `PVLang i` formula and extract a `Δ^p_{i+1}` decider `V`!
    obtain ⟨φ0QF, hφ0QF, hφ0QFEq⟩ := pv_elim_sigmaB_piB (i := i) φ0' hφ0'.isBArith
    let φ0Empty : (PVLang i).BoundedFormula Empty 2 :=
      substVar (Sum.elim Fin.elim0 ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]) φ0QF
    have hφ0EmptyQF : φ0Empty.IsQF := isQF_substVar _ hφ0QF
    obtain ⟨dec, hdecComp, hdecSpec⟩ := pvQF_decidable_polyTime φ0Empty hφ0EmptyQF
    let V : List Bool × List Bool → Bool := fun q => dec ![bitsToCode0 q.1, bitsToCode0 q.2]
    have hV_comp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
        (encPair encBits encBits) encBool := by
      have hvec : ComputableInPolyTime (fun q : List Bool × List Bool =>
          ![bitsToCode0 q.1, bitsToCode0 q.2]) (encPair encBits encBits) (encFinVec encNat 2) :=
        computableInPolyTime_finVec_mk fun j => by
          fin_cases j
          · exact computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.fst encBits encBits)
          · exact computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.snd encBits encBits)
      exact hdecComp.preprocess hvec
    have hφ0'V : ∀ a b : ℕ,
        @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 0) 2 φ0' Fin.elim0 ![a, b] ↔
          V (codeToBits0 a, codeToBits0 b) = true := fun a b => by
      let _ : (PVLang i).Structure ℕ := pvNatStructure i
      have hNatI : ℕ ⊨ TPV i := nat_models_TPV i
      have h1 : @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 0) 2 φ0' Fin.elim0
          ![a, b] ↔ φ0QF.Realize Fin.elim0 ![a, b] := by
        rw [← pvLangHom_realize_boundedFormula (Nat.zero_le i)]
        exact hφ0QFEq ℕ Fin.elim0 ![a, b]
      have h2 : φ0QF.Realize Fin.elim0 ![a, b] ↔ φ0Empty.Realize Empty.elim ![a, b] := by
        dsimp only [φ0Empty]
        rw [realize_substVar]
        refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ0QF) (by ext x; exact Fin.elim0 x) ?_)
        ext r; fin_cases r <;> rfl
      rw [h1, h2, ← hdecSpec ![a, b] ]
      simp [V, bitsToCode0_codeToBits0]
    let lenChkFn : (Fin 2 → ℕ) → ℕ := fun v =>
      if (codeToBits0 (v 1)).length = pL.eval (codeToBits0 (v 0)).length then 1 else 0
    have hlenChkComp : ComputableInPolyTime lenChkFn (encFinVec encNat 2) encNat := by
      have ha := ComputableInPolyTime.length_bits.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0))
      have hb := ComputableInPolyTime.length_bits.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1))
      have hcond := ComputableInPolyTime.decide_eq' hb
        ((ComputableInPolyTime.unary_eval pL).comp ha)
      exact (ComputableInPolyTime.ite' hcond (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)).of_enc_eq fun v => congrArg encNat (by
          simp only [lenChkFn, decide_eq_true_eq, Function.comp_apply])
    let lenChkSym : PVFunc 0 2 := pvFuncOfPlain lenChkFn hlenChkComp
    let lenForm : (PVLang 0).BoundedFormula (Fin 0) 2 :=
      Term.func lenChkSym ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] =' pvOneT pvId
    obtain ⟨φ, hφ, hφEq⟩ := strict_guard_and lenForm (BoundedFormula.IsAtomic.equal _ _).isQF
      φ0' hφ0'
    refine ⟨pL, V, hV_comp, φ, hφ, fun x => ?_, fun a b => ?_⟩
    · rw [hAlt x, List.map_cons, alternation_true_cons]
      refine exists_congr fun y => and_congr_right fun _ => ?_
      have hsub := (hφ0'V (bitsToCode0 x) (bitsToCode0 y)).symm
      rw [codeToBits0_bitsToCode0, codeToBits0_bitsToCode0] at hsub
      rw [hsub]
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      dsimp only [φ0']
      rw [realize_substVar]
      let σ0 : Fin 2 ⊕ Fin 0 → (PVLang 0).Term (Fin 0 ⊕ Fin 2) :=
        Sum.elim ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] Fin.elim0
      have h1 : (fun r : Fin 2 =>
          (σ0 (Sum.inl r)).realize (Sum.elim Fin.elim0 ![bitsToCode0 x, bitsToCode0 y])) =
          ![bitsToCode0 x, bitsToCode0 y] := by ext r; fin_cases r <;> rfl
      have h2 : (fun r : Fin 0 =>
          (σ0 (Sum.inr r)).realize (Sum.elim Fin.elim0 ![bitsToCode0 x, bitsToCode0 y])) =
          Fin.elim0 := by
        ext r; exact Fin.elim0 r
      change _ ↔ φ0.Realize
        (fun r => (σ0 (Sum.inl r)).realize (Sum.elim Fin.elim0 ![bitsToCode0 x, bitsToCode0 y]))
        (fun r => (σ0 (Sum.inr r)).realize (Sum.elim Fin.elim0 ![bitsToCode0 x, bitsToCode0 y]))
      rw [h1, h2, hφ0Real (bitsToCode0 x) (bitsToCode0 y) Fin.elim0]
      simp [V0', codeToBits0_bitsToCode0]
    · let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      have hNat0 : ℕ ⊨ TPV 0 := nat_models_TPV 0
      rw [← hφEq ℕ Fin.elim0 ![a, b], BoundedFormula.realize_inf, hφ0'V a b]
      have hlenR : lenForm.Realize Fin.elim0 ![a, b] ↔
          (codeToBits0 b).length = pL.eval (codeToBits0 a).length := by
        simp only [lenForm, BoundedFormula.realize_bdEqual, Term.realize, realize_pvOneT,
          pv0_nat_fun0, pvNatStructure_funMap, pvOne_fn, lenChkSym, pvFuncOfPlain_fn]
        have hv : (fun r : Fin 2 =>
            (![(Term.var (Sum.inr 0) : (PVLang 0).Term (Fin 0 ⊕ Fin 2)),
              Term.var (Sum.inr 1)] r).realize (Sum.elim Fin.elim0 ![a, b])) = ![a, b] := by
          ext r; fin_cases r <;> rfl
        rw [hv]; simp only [lenChkFn, Matrix.cons_val_zero, Matrix.cons_val_one]
        split_ifs with h <;> simp [h]
      rw [hlenR]

end Papers.arxiv_2602_19934

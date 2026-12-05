module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.GeneratorsFSBounds
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initialization & Order-Finding Specs for `generatorsFSProg`

Provides the Phase 2 subgroup-chain invariant `GenFSInv`, first-component deterministic FS-RAM
reduction lemmas (`execDetFS_*_fst`), Phase 1 correctness (`genFSInitProg_detFS_spec`), and
Phase 2a order-finding loop correctness (`genFSOrderLoop_spec`), supporting `GeneratorsFS.lean`.

## Main definitions

* `GenFSInv`: subgroup-chain invariant maintained across the outer sweep of `generatorsFSProg`.

## Main results

* `genFSInitProg_detFS_spec`: Phase 1 (`genFSInitProg`) establishes `GenFSInv g 0`.
* `genFSOrderLoop_spec`: Phase 2a order-finding loop computes the minimal relative order
  `k = orderOf (QuotientGroup.mk (eG x))` and populates `arrPow[1..k-1]`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

/-! ### Subgroup Chain Invariant & Deterministic FS-RAM State Projections -/

/-- Subgroup-chain invariant maintained across iterations `m = 0..n` of `genFSMainProg n`. -/
public structure GenFSInv {n : ℕ} (g : CommGroup (Fin n)) (m : ℕ) (s : RAMState) : Type where
  /-- Current number of generators `t`. -/
  t : ℕ
  /-- Relative orders `K i ≥ 2`. -/
  K : Fin t → ℕ
  /-- Triangular relation exponents `L i j < K j` (`j < i`). -/
  L : Fin t → Fin t → ℕ
  /-- Discovered generator handles `a i : Fin n`. -/
  a : Fin t → Fin n
  /-- Each relative order is at least `2`. -/
  hK2 : ∀ i, 2 ≤ K i
  /-- Strictly lower-triangular exponents satisfy `L i j < K j`. -/
  hLlt : ∀ i j : Fin t, j < i → L i j < K j
  /-- Each generator power `a i ^ K i` equals the triangular monomial product. -/
  hrel : ∀ i : Fin t,
    ((onGroupEquiv g).symm (a i)) ^ K i =
      ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), ((onGroupEquiv g).symm (a j)) ^ L i j
  /-- The evaluation homomorphism `Γ(K, L) →* OnGroup g` is injective. -/
  hinj : Function.Injective
    (evalHom K L (fun i => by have := hK2 i; omega) (fun i => (onGroupEquiv g).symm (a i)) hrel)
  /-- Register `regN` holds `n`. -/
  hN : s.regs regN = n
  /-- Register `regB` holds `Nat.log 2 n + 1`. -/
  hB : s.regs regB = Nat.log 2 n + 1
  /-- Register `regT` holds `t`. -/
  hT : s.regs regT = t
  /-- Register `regM` holds `∏ i, K i`. -/
  hM : s.regs regM = ∏ i : Fin t, K i
  /-- Register `regOk` remains `1`. -/
  hOk : s.regs regOk = 1
  /-- Remaining query budget invariant `2 * n ≤ regBudget + 2 * (M - 1)`. -/
  hBudget : 2 * n ≤ s.regs regBudget + 2 * (∏ i : Fin t, K i - 1)
  /-- Array `arrGen` stores the generator handles. -/
  hGen : ∀ i : Fin t, s.arrs arrGen i.val = (a i).val
  /-- Array `arrK` stores the relative orders. -/
  hKarr : ∀ i : Fin t, s.arrs arrK i.val = K i
  /-- Array `arrLFlat` stores the triangular exponents with stride `Nat.log 2 n + 1`. -/
  hLFarr : ∀ i j : Fin t, j < i → s.arrs arrLFlat (i.val * (Nat.log 2 n + 1) + j.val) = L i j
  /-- Array `arrInH` is the exact membership indicator of the generated subgroup `H`. -/
  hInH : ∀ y : Fin n,
    s.arrs arrInH y.val =
      if ∃ u : MonomialGroup K L (fun i => by have := hK2 i; omega),
          evalHom K L (fun i => by have := hK2 i; omega)
            (fun i => (onGroupEquiv g).symm (a i)) hrel u = (onGroupEquiv g).symm y
      then 1 else 0
  /-- Every entry of `arrHList[0..M-1]` is `< n`. -/
  hHList_lt : ∀ idx < ∏ i : Fin t, K i, s.arrs arrHList idx < n
  /-- Entries of `arrHList[0..M-1]` are pairwise distinct. -/
  hHList_nodup : ∀ idx₁ idx₂, idx₁ < ∏ i : Fin t, K i → idx₂ < ∏ i : Fin t, K i →
    s.arrs arrHList idx₁ = s.arrs arrHList idx₂ → idx₁ = idx₂
  /-- Every entry of `arrHList[0..M-1]` lies in `H`. -/
  hHList_mem : ∀ idx (hidx : idx < ∏ i : Fin t, K i),
    ∃ u : MonomialGroup K L (fun i => by have := hK2 i; omega),
      evalHom K L (fun i => by have := hK2 i; omega)
        (fun i => (onGroupEquiv g).symm (a i)) hrel u =
        (onGroupEquiv g).symm ⟨s.arrs arrHList idx, hHList_lt idx hidx⟩
  /-- Array `arrCoord` stores exact `MonomialGroup` coordinates for every element of `H`. -/
  hCoord : ∀ (y : Fin n) (u : MonomialGroup K L (fun i => by have := hK2 i; omega)),
    evalHom K L (fun i => by have := hK2 i; omega)
      (fun i => (onGroupEquiv g).symm (a i)) hrel u = (onGroupEquiv g).symm y →
    ∀ j : Fin t, s.arrs arrCoord (y.val * (Nat.log 2 n + 1) + j.val) = (u.exp j).val
  /-- Unused trailing coordinate slots `[t..B-1]` for elements of `H` are zero. -/
  hCoordZero : ∀ (y : Fin n) (u : MonomialGroup K L (fun i => by have := hK2 i; omega)),
    evalHom K L (fun i => by have := hK2 i; omega)
      (fun i => (onGroupEquiv g).symm (a i)) hrel u = (onGroupEquiv g).symm y →
    ∀ j, t ≤ j → j < Nat.log 2 n + 1 → s.arrs arrCoord (y.val * (Nat.log 2 n + 1) + j) = 0
  /-- Every element `y : Fin n` with `y.val < m` is covered by `H`. -/
  hCovered : ∀ y : Fin n, y.val < m →
    ∃ u : MonomialGroup K L (fun i => by have := hK2 i; omega),
      evalHom K L (fun i => by have := hK2 i; omega)
        (fun i => (onGroupEquiv g).symm (a i)) hrel u = (onGroupEquiv g).symm y

/-- Injectivity of `evalHom` implies `∏ K i ≤ n`. -/
theorem prod_K_le_n_of_inj {n t : ℕ} {g : CommGroup (Fin n)} {K : Fin t → ℕ}
    {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i} {a : Fin t → Fin n}
    {hrel : ∀ i : Fin t, ((onGroupEquiv g).symm (a i)) ^ K i =
      ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), ((onGroupEquiv g).symm (a j)) ^ L i j}
    (hinj : Function.Injective (evalHom K L hK (fun i => (onGroupEquiv g).symm (a i)) hrel)) :
    ∏ i : Fin t, K i ≤ n := by
  have hle := Fintype.card_le_of_injective _ hinj; rw [card_monomialGroup] at hle
  have hcg : Fintype.card (OnGroup g) = n :=
    (Fintype.card_congr (onGroupEquiv g)).trans (Fintype.card_fin n)
  omega

/-- If every `K i ≥ 2`, then `2 ^ t ≤ ∏ K i`. -/
theorem pow_two_le_prod_K {t : ℕ} {K : Fin t → ℕ} (hK2 : ∀ i, 2 ≤ K i) :
    2 ^ t ≤ ∏ i : Fin t, K i :=
  (by simp : 2 ^ t = ∏ _ : Fin t, (2 : ℕ)).trans_le (Finset.prod_le_prod fun i _ => hK2 i)

/-- Positive-branch first-component reduction for `execDetFSLoop`. -/
theorem execDetFSLoop_succ_fst_pos {step : RAMState → RAMState × ℕ × ℕ} {cond : RAMExpr}
    {k : ℕ} {s : RAMState} (h : cond.eval s ≠ 0) :
    (RAMStmt.execDetFSLoop step cond (k + 1) s).1 =
      (RAMStmt.execDetFSLoop step cond k (step s).1).1 := by
  simp only [execDetFSLoop_succ]; split_ifs; rfl

/-- First-component reduction for `execDetFS` on `.seq`. -/
theorem execDetFS_seq_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (p q : RAMStmt) : ((p.seq q).execDetFS op s).1 = (q.execDetFS op (p.execDetFS op s).1).1 := rfl

/-- First-component reduction for `execDetFS` on `.ite`. -/
theorem execDetFS_ite_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (c : RAMExpr) (p q : RAMStmt) :
    ((RAMStmt.ite c p q).execDetFS op s).1 =
      if c.eval s ≠ 0 then (p.execDetFS op s).1 else (q.execDetFS op s).1 := by
  simp only [execDetFS_ite]; split_ifs <;> rfl

/-- First-component reduction for `execDetFS` on `.whileBound`. -/
theorem execDetFS_whileBound_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s : RAMState) (maxIter cond : RAMExpr) (body : RAMStmt) :
    ((RAMStmt.whileBound maxIter cond body).execDetFS op s).1 =
      (RAMStmt.execDetFSLoop (fun st => body.execDetFS op st) cond (maxIter.eval s) s).1 := rfl

/-- First-component reduction for `execDetFS` on `.assign`. -/
theorem execDetFS_assign_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (r : ℕ) (e : RAMExpr) : ((RAMStmt.assign r e).execDetFS op s).1 = s.setReg r (e.eval s) := rfl

/-- First-component reduction for `execDetFS` on `.store`. -/
theorem execDetFS_store_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (a : ℕ) (i v : RAMExpr) :
    ((RAMStmt.store a i v).execDetFS op s).1 = s.setArr a (i.eval s) (v.eval s) := rfl

/-- First-component reduction for `execDetFS` on `.oracleMul`. -/
theorem execDetFS_oracleMul_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s : RAMState) (r : ℕ) (e₁ e₂ : RAMExpr) :
    ((RAMStmt.oracleMul r e₁ e₂).execDetFS op s).1 =
      s.setReg r (op ⟨e₁.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩
        ⟨e₂.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩).val := rfl

/-- First-component reduction for `execDetFS` on a pure statement. -/
theorem execDetFS_pure_fst {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {p : RAMStmt} (hp : p.IsPure) (s : RAMState) : (p.execDetFS op s).1 = (p.execPure s).1 := by
  rw [RAMStmt.execDetFS_pure op hp s]

/-- Setting an unused register preserves `GenFSInv`. -/
def genFSInv_setReg_other {n : ℕ} {g : CommGroup (Fin n)} {m : ℕ} {s : RAMState}
    (h : GenFSInv g m s) (r v : ℕ) (h1 : r ≠ regN) (h2 : r ≠ regB) (h3 : r ≠ regT)
    (h4 : r ≠ regM) (h5 : r ≠ regOk) (h6 : r ≠ regBudget) : GenFSInv g m (s.setReg r v) :=
  ⟨h.t, h.K, h.L, h.a, h.hK2, h.hLlt, h.hrel, h.hinj,
   by rw [RAMState.setReg_regs_ne _ h1.symm]; exact h.hN,
   by rw [RAMState.setReg_regs_ne _ h2.symm]; exact h.hB,
   by rw [RAMState.setReg_regs_ne _ h3.symm]; exact h.hT,
   by rw [RAMState.setReg_regs_ne _ h4.symm]; exact h.hM,
   by rw [RAMState.setReg_regs_ne _ h5.symm]; exact h.hOk,
   by rw [RAMState.setReg_regs_ne _ h6.symm]; exact h.hBudget,
   by simpa [RAMState.setReg_arrs] using h.hGen, by simpa [RAMState.setReg_arrs] using h.hKarr,
   by simpa [RAMState.setReg_arrs] using h.hLFarr, by simpa [RAMState.setReg_arrs] using h.hInH,
   by simpa [RAMState.setReg_arrs] using h.hHList_lt,
   by simpa [RAMState.setReg_arrs] using h.hHList_nodup,
   by simpa [RAMState.setReg_arrs] using h.hHList_mem,
   by simpa [RAMState.setReg_arrs] using h.hCoord,
   by simpa [RAMState.setReg_arrs] using h.hCoordZero, h.hCovered⟩

/-- Every coordinate of the identity element `1 : MonomialGroup K L hK` is zero. -/
theorem monomialGroup_one_exp {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (i : Fin t) :
    ((1 : MonomialGroup K L hK).exp i).val = 0 := by
  let z0 : MonomialGroup K L hK := ⟨fun m => ⟨0, hK m⟩⟩
  have hz0 : z0.toIntVec = 0 := by ext m; simp [monomialGroup_toIntVec_apply, z0]
  have h1z : (1 : MonomialGroup K L hK) = z0 := by
    rw [monomialGroup_one, ← hz0, reduce_toIntVec]
  rw [h1z]

/-! ### Phase 1 Correctness (`genFSInitProg`) -/

/-- Phase 1 (`genFSInitProg n`) finds the group identity `e` and establishes `GenFSInv g 0`. -/
theorem genFSInitProg_detFS_spec {n : ℕ} [NeZero n] (g : CommGroup (Fin n)) (s₀ : RAMState) :
    let op : Fin n → Fin n → Fin n :=
      fun x y => (onGroupEquiv g) ((onGroupEquiv g).symm x * (onGroupEquiv g).symm y)
    Nonempty (GenFSInv g 0 ((genFSInitProg n).execDetFS op s₀).1) := by
  intro op
  set B := Nat.log 2 n + 1
  let eG := (onGroupEquiv g).symm
  let e : Fin n := eG.symm 1
  have hop_e : ∀ x : Fin n, op x ⟨0, NeZero.pos n⟩ = ⟨0, NeZero.pos n⟩ ↔ x = e := by
    intro x; constructor
    · intro h
      have h1 : eG x * eG ⟨0, NeZero.pos n⟩ = eG ⟨0, NeZero.pos n⟩ := by
        simpa [op, eG] using congrArg eG h
      have h2 : eG x = 1 := mul_right_cancel (b := eG ⟨0, NeZero.pos n⟩) (by simpa using h1)
      exact eG.injective (by simp [e, h2])
    · rintro rfl; simp [op, e, eG]
  set sA := (((((((s₀.setReg regN n).setReg regB B).setReg regT 0).setReg regM 1).setReg regOk
    1).setReg regBudget (2 * n)).setReg regFoundId 0).setReg regId 0
  let initBody : RAMStmt := ramSeq
    [ .store arrInH (.reg regX) (.const 0), .oracleMul regTmp (.reg regX) (.const 0),
      .ite (.eq (.reg regTmp) (.const 0))
        (ramSeq [.assign regId (.reg regX), .assign regFoundId (.const 1)]) .skip ]
  let Inv1 (m : ℕ) (s : RAMState) : Prop :=
    s.regs regN = n ∧ s.regs regB = B ∧ s.regs regT = 0 ∧ s.regs regM = 1 ∧
    s.regs regOk = 1 ∧ s.regs regBudget = 2 * n ∧
    (∀ y : Fin n, y.val < m → s.arrs arrInH y.val = 0) ∧
    (if e.val < m then s.regs regFoundId = 1 ∧ s.regs regId = e.val else s.regs regFoundId = 0)
  have hLoop := forUpProg_detFS_spec op (by decide : regX ≠ regXLim) (.const n) initBody sA Inv1
    ⟨by simp [sA], by simp [sA], by simp [sA], by simp [sA], by simp [sA], by simp [sA],
     fun _ h => absurd h (Nat.not_lt_zero _), by simp [sA]⟩
    (fun i s hilt hi hlim ⟨hN, hB, hT, hM, hOk, hBud, hZero, hFid⟩ => by
      have hin : i < n := by simpa using hilt
      have hval : (op ⟨i, hin⟩ ⟨0, NeZero.pos n⟩).val = 0 ↔ i = e.val :=
        ⟨fun h0 => congrArg Fin.val ((hop_e ⟨i, hin⟩).mp (Fin.ext h0)),
         fun hEq => by rw [(hop_e ⟨i, hin⟩).mpr (Fin.ext hEq)]⟩
      simp only [initBody, ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq, execDetFS_store,
        execDetFS_oracleMul, execDetFS_ite, execDetFS_assign, execDetFS_skip, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_eq, RAMState.setArr_regs, RAMState.setReg_regs_same, hi,
        Nat.mod_eq_of_lt hin, Nat.zero_mod]
      by_cases hie : i = e.val
      · have hv0 : (op ⟨i, hin⟩ ⟨0, NeZero.pos n⟩).val = 0 := hval.mpr hie
        simp only [hv0, ↓reduceIte, ite_one_ne_zero,
          RAMState.setReg_regs_ne _ (by decide : regX ≠ regTmp)]
        refine ⟨by simp [hi], by simp [hlim],
          ⟨by simp [hN], by simp [hB], by simp [hT], by simp [hM], by simp [hOk], by simp [hBud],
           fun y hy => by
             by_cases hyi : y.val = i
             · simp [hyi]
             · simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_idx _ _ hyi]
               exact hZero y (by omega),
           by simp [hi, hie]⟩⟩
      · have hvne : (op ⟨i, hin⟩ ⟨0, NeZero.pos n⟩).val ≠ 0 := fun h => hie (hval.mp h)
        simp only [hvne, ↓reduceIte, ite_zero_ne_zero]
        refine ⟨by simp [hi], by simp [hlim],
          ⟨by simp [hN], by simp [hB], by simp [hT], by simp [hM], by simp [hOk], by simp [hBud],
           fun y hy => by
             by_cases hyi : y.val = i
             · simp [hyi]
             · simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_idx _ _ hyi]
               exact hZero y (by omega),
           by
             simp only [show (e.val < i + 1) ↔ (e.val < i) by omega]
             split_ifs at hFid ⊢ <;> simp [hFid]⟩⟩)
  set sL := ((forUpProg regX regXLim (.const n) initBody).execDetFS op sA).1
  have hInvL : Inv1 n sL := by simpa [sL] using hLoop.2.2
  have hFid1 : sL.regs regFoundId = 1 ∧ sL.regs regId = e.val := by
    simpa [e.isLt] using hInvL.2.2.2.2.2.2.2
  let tailBody := forUpProg regJ regJLim (.const B)
    (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0))
  set sT0 := (sL.setArr arrInH e.val 1).setArr arrHList 0 e.val
  have hTailLoop := forUpProg_spec (by decide : regJ ≠ regJLim) (.const B)
    (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0)) sT0
    (fun m u => (∀ r, r ≠ regJ → r ≠ regJLim → u.regs r = sT0.regs r) ∧
      (∀ j, j < m → u.arrs arrCoord (e.val * B + j) = 0)) 12
    ⟨fun r h1 h2 => by simp [h1, h2], fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun j u _ hJ hJL ⟨hreg, hcz⟩ =>
      ⟨by simp [hJ], by simp [hJL],
       ⟨fun r h1 h2 => by simp [h1, hreg r h1 h2],
        fun j' hj' => by
          have hid : u.regs regId = e.val := by
            rw [hreg regId (by decide) (by decide)]; simp [sT0, hFid1.2]
          simp only [RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg,
            RAMExpr.eval_add, RAMExpr.eval_mul, hid, hJ, RAMState.setReg_arrs]
          by_cases hjeq : j' = j
          · subst hjeq; simp
          · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hcz j' (by omega)⟩,
       by simp⟩)
  have hTailArr : ∀ a, a ≠ arrCoord → (tailBody.execPure sT0).1.arrs a = sT0.arrs a := by
    intro a ha
    have hA := forUpProg_spec (by decide : regJ ≠ regJLim) (.const B)
      (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0)) sT0
      (fun _ u => u.arrs a = sT0.arrs a) 12 (by simp)
      (fun _ u _ hJ hJL hua =>
        ⟨by simp [hJ], by simp [hJL],
         by ext idx; simp [RAMState.setArr_arrs_ne_arr _ ha, hua],
         by simp⟩)
    exact hA.2.2.1
  have hfin_eq : ((genFSInitProg n).execDetFS op s₀).1 = (tailBody.execPure sT0).1 := by
    have hL_eq : ((forUpProg regX regXLim (.const n) initBody).execDetFS op sA).1 = sL := rfl
    simp only [initBody, ramSeq_cons_cons, ramSeq_singleton] at hL_eq
    simp only [genFSInitProg_eq, ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq_fst,
      execDetFS_assign_fst, execDetFS_ite_fst, execDetFS_store_fst, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMState.setArr_regs,
      show (((((((s₀.setReg regN n).setReg regB (Nat.log 2 n + 1)).setReg regT 0).setReg regM
        1).setReg regOk 1).setReg regBudget (2 * n)).setReg regFoundId 0).setReg regId 0 = sA
        from rfl,
      hL_eq, hFid1.1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hFid1.2,
      execDetFS_pure_fst op (forUpProg_isPure trivial : tailBody.IsPure), sT0, tailBody, B]
  rw [hfin_eq]
  have hregT : ∀ r, r ≠ regJ → r ≠ regJLim → (tailBody.execPure sT0).1.regs r = sT0.regs r :=
    hTailLoop.2.2.1.1
  have hczT : ∀ j, j < B → (tailBody.execPure sT0).1.arrs arrCoord (e.val * B + j) = 0 :=
    hTailLoop.2.2.1.2
  refine ⟨{
    t := 0, K := Fin.elim0, L := fun i => Fin.elim0 i, a := Fin.elim0,
    hK2 := fun i => Fin.elim0 i, hLlt := fun i => Fin.elim0 i, hrel := fun i => Fin.elim0 i,
    hinj := fun u v _ => by ext i; exact Fin.elim0 i,
    hN := by rw [hregT regN (by decide) (by decide)]; simp [sT0, hInvL.1],
    hB := by rw [hregT regB (by decide) (by decide)]; simp [sT0, hInvL.2.1, B],
    hT := by rw [hregT regT (by decide) (by decide)]; simp [sT0, hInvL.2.2.1],
    hM := by rw [hregT regM (by decide) (by decide)]; simp [sT0, hInvL.2.2.2.1],
    hOk := by rw [hregT regOk (by decide) (by decide)]; simp [sT0, hInvL.2.2.2.2.1],
    hBudget := by rw [hregT regBudget (by decide) (by decide)]; simp [sT0, hInvL.2.2.2.2.2.1],
    hGen := fun i => Fin.elim0 i, hKarr := fun i => Fin.elim0 i, hLFarr := fun i => Fin.elim0 i,
    hInH := fun y => by
      rw [hTailArr arrInH (by decide)]
      have hmem_iff : (∃ u : MonomialGroup Fin.elim0 (fun i => Fin.elim0 i)
            (fun i => Fin.elim0 i),
          evalHom Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            (fun i => (onGroupEquiv g).symm (Fin.elim0 i)) (fun i => Fin.elim0 i) u =
            (onGroupEquiv g).symm y) ↔ y = e := by
        constructor
        · rintro ⟨u, hu⟩
          have h1 : evalHom Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
              (fun i => (onGroupEquiv g).symm (Fin.elim0 i)) (fun i => Fin.elim0 i) u = 1 := by
            rw [evalHom_apply]; simp
          rw [h1] at hu
          exact eG.injective (by simp [e, eG, hu])
        · intro hy; subst hy
          exact ⟨1, by rw [evalHom_apply]; simp [e, eG]⟩
      by_cases hye : y = e
      · subst hye
        simp only [hmem_iff.mpr rfl, ↓reduceIte, sT0,
          RAMState.setArr_arrs_ne_arr _ (by decide : arrInH ≠ arrHList),
          RAMState.setArr_arrs_same]
      · have hne : y.val ≠ e.val := fun h => hye (Fin.ext h)
        have hnot : ¬ (∃ u : MonomialGroup Fin.elim0 (fun i => Fin.elim0 i)
            (fun i => Fin.elim0 i),
            evalHom Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
              (fun i => (onGroupEquiv g).symm (Fin.elim0 i)) (fun i => Fin.elim0 i) u =
              (onGroupEquiv g).symm y) :=
          fun h => hye (hmem_iff.mp h)
        simp only [hnot, ↓reduceIte, sT0,
          RAMState.setArr_arrs_ne_arr _ (by decide : arrInH ≠ arrHList),
          RAMState.setArr_arrs_ne_idx _ _ hne]
        exact hInvL.2.2.2.2.2.2.1 y y.isLt,
    hHList_lt := fun idx hidx => by
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; rw [hTailArr arrHList (by decide)]; simp [sT0, e.isLt],
    hHList_nodup := fun idx₁ idx₂ h1 h2 _ => by simp at h1 h2; omega,
    hHList_mem := fun idx hidx => by
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; refine ⟨1, ?_⟩
      have hval : (tailBody.execPure sT0).1.arrs arrHList 0 = e.val := by
        rw [hTailArr arrHList (by decide)]; simp [sT0]
      rw [evalHom_apply]; simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hfin : (⟨(tailBody.execPure sT0).1.arrs arrHList 0,
        by rw [hval]; exact e.isLt⟩ : Fin n) = e := Fin.ext hval
      change (1 : OnGroup g) = (onGroupEquiv g).symm ⟨(tailBody.execPure sT0).1.arrs arrHList 0,
        by rw [hval]; exact e.isLt⟩
      rw [hfin]; simp [e, eG],
    hCoord := fun _ _ _ j => Fin.elim0 j,
    hCoordZero := fun y u hu j _ hjB => by
      have h1 : evalHom Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          (fun i => (onGroupEquiv g).symm (Fin.elim0 i)) (fun i => Fin.elim0 i) u = 1 := by
        rw [evalHom_apply]; simp
      rw [h1] at hu
      have hye : y = e := eG.injective (by simp [e, eG, hu])
      rw [hye]; exact hczT j hjB,
    hCovered := fun _ h => absurd h (Nat.not_lt_zero _) }⟩

/-! ### Phase 2a Correctness (Order-Finding Loop) -/

/-- Specification of the Phase 2a order-finding loop inside `genFSStepProg n`: starting from
`s0` with `regCur = m`, `regK = 1`, `regHit = 0`, `arrPow[1] = m`, it terminates at the minimal
exponent `k ≥ 2` with `x^k ∈ H`, setting `regK = k`, `regCur = x^k`, `regHit = 1`, deducting
`k - 1` from `regBudget`, storing `x^r` in `arrPow[r]` for `1 ≤ r < k`, and preserving all other
arrays. -/
theorem genFSOrderLoop_spec {n : ℕ} [NeZero n] (g : CommGroup (Fin n)) (m : ℕ) (hmn : m < n)
    (s : RAMState) {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {a : Fin t → Fin n}
    (hK2 : ∀ i, 2 ≤ K i)
    (hrel : ∀ i : Fin t, ((onGroupEquiv g).symm (a i)) ^ K i =
      ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i), ((onGroupEquiv g).symm (a j)) ^ L i j)
    (hN : s.regs regN = n) (hB : s.regs regB = Nat.log 2 n + 1) (hT : s.regs regT = t)
    (hM : s.regs regM = ∏ i : Fin t, K i) (hOk : s.regs regOk = 1)
    (hX : s.regs regX = m) (hXL : s.regs regXLim = n)
    (hInH : ∀ y : Fin n, s.arrs arrInH y.val =
      if ∃ u : MonomialGroup K L (fun i => by have := hK2 i; omega),
          evalHom K L (fun i => by have := hK2 i; omega)
            (fun i => (onGroupEquiv g).symm (a i)) hrel u = (onGroupEquiv g).symm y
      then 1 else 0)
    (k : ℕ) (hk_ge2 : 2 ≤ k) (hk_le_n : k ≤ n) (hbud_ge : k - 1 < s.regs regBudget)
    (hpow_not_H : ∀ r : ℕ, 1 ≤ r → r < k →
      ¬ ∃ u : MonomialGroup K L (fun i => by have := hK2 i; omega),
          evalHom K L (fun i => by have := hK2 i; omega)
            (fun i => (onGroupEquiv g).symm (a i)) hrel u = ((onGroupEquiv g).symm ⟨m, hmn⟩) ^ r)
    (u_k : MonomialGroup K L (fun i => by have := hK2 i; omega))
    (hu_k : evalHom K L (fun i => by have := hK2 i; omega)
      (fun i => (onGroupEquiv g).symm (a i)) hrel u_k = ((onGroupEquiv g).symm ⟨m, hmn⟩) ^ k) :
    let op : Fin n → Fin n → Fin n :=
      fun x y => (onGroupEquiv g) ((onGroupEquiv g).symm x * (onGroupEquiv g).symm y)
    let eG := (onGroupEquiv g).symm
    let x : Fin n := ⟨m, hmn⟩
    let s0 := (((s.setReg regCur m).setReg regK 1).setReg regHit 0).setArr arrPow 1 m
    let sW := (RAMStmt.execDetFSLoop (fun st => genFSOrderBody.execDetFS op st)
      (.mul (.reg regOk) (.eq (.reg regHit) (.const 0))) n s0).1
    sW.regs regT = t ∧ sW.regs regN = n ∧ sW.regs regB = Nat.log 2 n + 1 ∧
    sW.regs regM = ∏ i : Fin t, K i ∧ sW.regs regOk = 1 ∧ sW.regs regX = m ∧
    sW.regs regXLim = n ∧ sW.regs regBudget + (k - 1) = s.regs regBudget ∧
    sW.regs regK = k ∧ sW.regs regCur = (eG.symm ((eG x) ^ k)).val ∧ sW.regs regHit = 1 ∧
    (∀ r, 1 ≤ r → r < k → sW.arrs arrPow r = (eG.symm ((eG x) ^ r)).val) ∧
    (∀ ar, ar ≠ arrPow → sW.arrs ar = s.arrs ar) := by
  intro op eG x s0 sW
  set B := Nat.log 2 n + 1
  set M := ∏ i : Fin t, K i
  let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
  let φ : MonomialGroup K L hK →* OnGroup g := evalHom K L hK (fun i => eG (a i)) hrel
  let OrdInv (j : ℕ) (u : RAMState) : Prop :=
    u.regs regT = t ∧ u.regs regN = n ∧ u.regs regB = B ∧ u.regs regM = M ∧
    u.regs regOk = 1 ∧ u.regs regX = m ∧ u.regs regXLim = n ∧
    u.regs regBudget + j = s.regs regBudget ∧ u.regs regK = j + 1 ∧
    u.regs regCur = (eG.symm ((eG x) ^ (j + 1))).val ∧
    u.regs regHit = (if j + 1 = k then 1 else 0) ∧
    (∀ r, 1 ≤ r → r ≤ j + 1 → r < k → u.arrs arrPow r = (eG.symm ((eG x) ^ r)).val) ∧
    (∀ ar, ar ≠ arrPow → u.arrs ar = s.arrs ar)
  have hOrd0 : OrdInv 0 s0 :=
    ⟨by simp [s0, hT], by simp [s0, hN], by simp [s0, hB, B], by simp [s0, hM, M],
     by simp [s0, hOk], by simp [s0, hX], by simp [s0, hXL], by simp [s0], by simp [s0],
     by simp [s0, x, eG], by simp [s0, show 1 ≠ k by omega],
     fun r hr1 hrle _ => by
       have hr1' : r = 1 := by omega
       subst hr1'; simp [s0, x, eG],
     fun ar ha => by ext idx; simp [s0, RAMState.setArr_arrs_ne_arr _ ha]⟩
  have hOrdLoop : ∀ (rem j : ℕ) (u : RAMState), j ≤ k - 1 → k - 1 - j ≤ rem → OrdInv j u →
      OrdInv (k - 1)
        (RAMStmt.execDetFSLoop (fun st => genFSOrderBody.execDetFS op st)
          (.mul (.reg regOk) (.eq (.reg regHit) (.const 0))) rem u).1 := by
    intro rem
    induction rem with
    | zero =>
      intro j u hj hrem hO
      have hjk : j = k - 1 := by omega
      subst hjk; exact hO
    | succ rem ih =>
      intro j u hj hrem hO
      by_cases hdone : j = k - 1
      · subst hdone
        have hhit1 : u.regs regHit = 1 := by
          simpa [show k - 1 + 1 = k by omega] using hO.2.2.2.2.2.2.2.2.2.2.1
        have hc0 : (RAMExpr.mul (.reg regOk) (.eq (.reg regHit) (.const 0))).eval u = 0 := by
          simp [hhit1]
        simpa [execDetFSLoop_zero, execDetFSLoop_succ, hc0] using hO
      · have hjlt : j + 1 < k := by omega
        have hhit0 : u.regs regHit = 0 := by
          simpa [show j + 1 ≠ k by omega] using hO.2.2.2.2.2.2.2.2.2.2.1
        have hcond : (RAMExpr.mul (.reg regOk) (.eq (.reg regHit) (.const 0))).eval u ≠ 0 := by
          simp [hO.2.2.2.2.1, hhit0]
        have hbud_pos : 0 < u.regs regBudget := by have := hO.2.2.2.2.2.2.2.1; omega
        have hcur_eq : (⟨u.regs regCur % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
            eG.symm ((eG x) ^ (j + 1)) := by
          apply Fin.ext; dsimp only
          rw [hO.2.2.2.2.2.2.2.2.2.1, Nat.mod_eq_of_lt (eG.symm ((eG x) ^ (j + 1))).isLt]
        have hx_eq : (⟨u.regs regX % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = x := by
          apply Fin.ext; dsimp only; rw [hO.2.2.2.2.2.1, Nat.mod_eq_of_lt hmn]
        have hop_next : op ⟨u.regs regCur % n, Nat.mod_lt _ (NeZero.pos n)⟩
            ⟨u.regs regX % n, Nat.mod_lt _ (NeZero.pos n)⟩ = eG.symm ((eG x) ^ (j + 2)) := by
          rw [hcur_eq, hx_eq]; simp [op, eG, pow_succ]
        have hnext_inH : u.arrs arrInH (eG.symm ((eG x) ^ (j + 2))).val =
            if j + 2 = k then 1 else 0 := by
          rw [hO.2.2.2.2.2.2.2.2.2.2.2.2 arrInH (by decide)]
          have h := hInH (eG.symm ((eG x) ^ (j + 2)))
          simp only [eG, Equiv.apply_symm_apply] at h
          by_cases h2k : j + 2 = k
          · rw [h2k] at h ⊢
            have hex : ∃ u : MonomialGroup K L hK, φ u = (eG x) ^ k := ⟨u_k, hu_k⟩
            simpa [φ, hex, eG] using h
          · have hnot : ¬ ∃ u : MonomialGroup K L hK, φ u = (eG x) ^ (j + 2) :=
              hpow_not_H (j + 2) (by omega) (by omega)
            simpa [φ, hnot, h2k, eG] using h
        rw [execDetFSLoop_succ_fst_pos hcond]
        set u1 := ((u.setReg regBudget (u.regs regBudget - 1)).setReg regCur
          (eG.symm ((eG x) ^ (j + 2))).val).setReg regK (j + 2)
        have hstep_eq : (genFSOrderBody.execDetFS op u).1 =
            if j + 2 = k then u1.setReg regHit 1
            else u1.setArr arrPow (j + 2) (eG.symm ((eG x) ^ (j + 2))).val := by
          simp only [genFSOrderBody_eq, execDetFS_ite_fst, RAMExpr.eval_const, RAMExpr.eval_reg,
            RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_sub, RAMExpr.eval_lt, hbud_pos,
            ↓reduceIte, ite_one_ne_zero, ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq_fst,
            execDetFS_assign_fst, execDetFS_oracleMul_fst, execDetFS_store_fst,
            RAMState.setReg_regs_ne _ (by decide : regCur ≠ regBudget),
            RAMState.setReg_regs_ne _ (by decide : regX ≠ regBudget), hop_next,
            RAMState.setReg_regs_ne _ (by decide : regK ≠ regCur),
            RAMState.setReg_regs_ne _ (by decide : regK ≠ regBudget), hO.2.2.2.2.2.2.2.2.1,
            RAMState.setReg_arrs, RAMState.setReg_regs_ne _ (by decide : regCur ≠ regK),
            RAMState.setReg_regs_same, hnext_inH, u1]
          by_cases h2k : j + 2 = k <;> simp [h2k]
        rw [hstep_eq]
        rcases hO with ⟨o1, o2, o3, o4, o5, o6, o7, o8, _, _, _, o12, o13⟩
        have h2 : j + 2 = j + 1 + 1 := by omega
        by_cases h2k : j + 2 = k
        · have hite : (if j + 2 = k then u1.setReg regHit 1
              else u1.setArr arrPow (j + 2) (eG.symm ((eG x) ^ (j + 2))).val) =
              u1.setReg regHit 1 := by simp only [h2k, ↓reduceIte]
          rw [hite]
          refine ih (j + 1) (u1.setReg regHit 1) (by omega) (by omega) ?_
          have hreg : ∀ r, r ≠ regHit → r ≠ regK → r ≠ regCur → r ≠ regBudget →
              (u1.setReg regHit 1).regs r = u.regs r := fun r h1 h2' h3 h4 => by
            simp only [u1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2',
              RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4]
          exact ⟨(hreg regT (by decide) (by decide) (by decide) (by decide)).trans o1,
            (hreg regN (by decide) (by decide) (by decide) (by decide)).trans o2,
            (hreg regB (by decide) (by decide) (by decide) (by decide)).trans o3,
            (hreg regM (by decide) (by decide) (by decide) (by decide)).trans o4,
            (hreg regOk (by decide) (by decide) (by decide) (by decide)).trans o5,
            (hreg regX (by decide) (by decide) (by decide) (by decide)).trans o6,
            (hreg regXLim (by decide) (by decide) (by decide) (by decide)).trans o7,
            by simp only [u1, RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regHit),
              RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regK),
              RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regCur),
              RAMState.setReg_regs_same]; omega,
            by simp only [u1, RAMState.setReg_regs_ne _ (by decide : regK ≠ regHit),
              RAMState.setReg_regs_same, h2],
            by simp only [u1, RAMState.setReg_regs_ne _ (by decide : regCur ≠ regHit),
              RAMState.setReg_regs_ne _ (by decide : regCur ≠ regK),
              RAMState.setReg_regs_same, h2],
            by simp only [RAMState.setReg_regs_same, show j + 1 + 1 = k by omega, ↓reduceIte],
            fun r hr1 hrle hrk => by
              simp only [u1, RAMState.setReg_arrs]; exact o12 r hr1 (by omega) hrk,
            fun ar ha => by simp only [u1, RAMState.setReg_arrs]; exact o13 ar ha⟩
        · have hite : (if j + 2 = k then u1.setReg regHit 1
              else u1.setArr arrPow (j + 2) (eG.symm ((eG x) ^ (j + 2))).val) =
              u1.setArr arrPow (j + 2) (eG.symm ((eG x) ^ (j + 2))).val := by
            simp only [h2k, ↓reduceIte]
          rw [hite]
          refine ih (j + 1) _ (by omega) (by omega) ?_
          have hreg : ∀ r, r ≠ regK → r ≠ regCur → r ≠ regBudget →
              (u1.setArr arrPow (j + 2) (eG.symm ((eG x) ^ (j + 2))).val).regs r =
                u.regs r := fun r h1 h2' h3 => by
            simp only [u1, RAMState.setArr_regs, RAMState.setReg_regs_ne _ h1,
              RAMState.setReg_regs_ne _ h2', RAMState.setReg_regs_ne _ h3]
          exact ⟨(hreg regT (by decide) (by decide) (by decide)).trans o1,
            (hreg regN (by decide) (by decide) (by decide)).trans o2,
            (hreg regB (by decide) (by decide) (by decide)).trans o3,
            (hreg regM (by decide) (by decide) (by decide)).trans o4,
            (hreg regOk (by decide) (by decide) (by decide)).trans o5,
            (hreg regX (by decide) (by decide) (by decide)).trans o6,
            (hreg regXLim (by decide) (by decide) (by decide)).trans o7,
            by simp only [u1, RAMState.setArr_regs,
              RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regK),
              RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regCur),
              RAMState.setReg_regs_same]; omega,
            by simp only [u1, RAMState.setArr_regs, RAMState.setReg_regs_same, h2],
            by simp only [u1, RAMState.setArr_regs,
              RAMState.setReg_regs_ne _ (by decide : regCur ≠ regK),
              RAMState.setReg_regs_same, h2],
            by rw [hreg regHit (by decide) (by decide) (by decide), hhit0]
               simp only [show j + 1 + 1 ≠ k by omega, ↓reduceIte],
            fun r hr1 hrle hrk => by
              by_cases hreq : r = j + 2
              · subst hreq; simp only [RAMState.setArr_arrs_same]
              · simp only [u1, RAMState.setArr_arrs_ne_idx _ _ hreq, RAMState.setReg_arrs]
                exact o12 r hr1 (by omega) hrk,
            fun ar ha => by
              ext idx; simp only [u1, RAMState.setArr_arrs_ne_arr _ ha, RAMState.setReg_arrs]
              rw [o13 ar ha]⟩
  have hOrdFin : OrdInv (k - 1) sW := hOrdLoop n 0 s0 (by omega) (by omega) hOrd0
  rcases hOrdFin with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩
  have hk1 : k - 1 + 1 = k := by omega
  exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, by omega, by rwa [hk1] at w10,
    by simpa [hk1] using w11, fun r hr1 hrk => w12 r hr1 (by omega) hrk, w13⟩

end Papers.arxiv_2606_23162

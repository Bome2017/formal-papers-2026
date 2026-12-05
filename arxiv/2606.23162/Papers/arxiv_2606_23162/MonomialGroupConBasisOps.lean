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

public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupSNF
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Pure Oracle RAM Elementary Operations for Modular Smith Normal Form

Implements the pure `RAMStmt` initialization (`initSNFProg`) and elementary matrix/basis
operations (`snfSwapRowsProg`, `snfSwapColsProg`, `snfSubRowModProg`, `snfAddRowModProg`,
`snfSubColModProg`) mirroring `MonomialGroupSNF.lean`, used to build the `poly(t, log n)`
canonical-basis algorithm `conBasisProg` (`Lemma \ref{ConBasis}`).

## Main definitions

* `RAMHasSNF`: state predicate coupling `(arrMat, arrBasis)` to an `SNFState`.
* `initSNFProg`, `snfSwapRowsProg`, `snfSwapColsProg`, `snfSubRowModProg`, `snfAddRowModProg`,
  `snfSubColModProg`.

## Main results

* `initSNFProg_spec`, `snfSwapRowsProg_spec`, `snfSwapColsProg_spec`, `snfSubRowModProg_spec`,
  `snfAddRowModProg_spec`, `snfSubColModProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

/-! ### Register Constants and `RAMHasSNF` Predicate -/

/-- Parameter register 1 for elementary SNF RAM subroutines (`r₁` / `c₁` / `p`). -/
abbrev regSNFArg1 : ℕ := 20
/-- Parameter register 2 for elementary SNF RAM subroutines (`r₂` / `c₂`). -/
abbrev regSNFArg2 : ℕ := 21
/-- Quotient parameter register for `snfSubRowModProg` / `snfSubColModProg`. -/
abbrev regSNFArgQ : ℕ := 22

private theorem execPure_skip (s : RAMState) :
    RAMStmt.execPure s .skip = (s, 1) := rfl

private theorem execPure_assign (s : RAMState) (r : ℕ) (e : RAMExpr) :
    RAMStmt.execPure s (.assign r e) = (s.setReg r (e.eval s), 1 + e.cost) := rfl

private theorem execPure_store (s : RAMState) (a : ℕ) (idx val : RAMExpr) :
    RAMStmt.execPure s (.store a idx val) =
      (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost) := rfl

private theorem execPure_seq (s : RAMState) (p q : RAMStmt) :
    RAMStmt.execPure s (.seq p q) =
      let (s₁, c₁) := p.execPure s
      let (s₂, c₂) := q.execPure s₁
      (s₂, c₁ + c₂) := rfl

private theorem execPure_ite (s : RAMState) (cond : RAMExpr) (tBranch fBranch : RAMStmt) :
    RAMStmt.execPure s (.ite cond tBranch fBranch) =
      if cond.eval s ≠ 0 then
        let (s₁, c₁) := tBranch.execPure s
        (s₁, cond.cost + c₁)
      else
        let (s₁, c₁) := fBranch.execPure s
        (s₁, cond.cost + c₁) := rfl

private theorem execPure_whileBound (s : RAMState) (bound cond : RAMExpr) (body : RAMStmt) :
    RAMStmt.execPure s (.whileBound bound cond body) =
      let (s', c') := RAMStmt.execPureLoop (fun st => body.execPure st) cond (bound.eval s) s
      (s', bound.cost + c') := rfl

/-- State predicate coupling a `RAMState` to `st : SNFState K L hK`: holds the presentation
`(t, K, L)`, order `N = ∏ K`, bit-length `Nat.log 2 N + 1`, relation matrix `arrMat`, and
generating basis `arrBasis`. -/
@[expose]
def RAMHasSNF {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) (s : RAMState) : Prop :=
  RAMHasKL K L s ∧
  s.regs regN = ∏ i : Fin t, K i ∧
  s.regs regBits = Nat.log 2 (∏ i : Fin t, K i) + 1 ∧
  (∀ r c : Fin t, s.arrs arrMat (r.val * t + c.val) = st.mat r c) ∧
  (∀ c j : Fin t, s.arrs arrBasis (c.val * t + j.val) = ((st.basis c).exp j).val)

/-! ### Row/Column Address Injectivity Helper -/

private theorem mat_idx_inj {t : ℕ} (r₁ c₁ r₂ c₂ : Fin t)
    (h : r₁.val * t + c₁.val = r₂.val * t + c₂.val) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hc₁ := c₁.isLt
  have hc₂ := c₂.isLt
  have hq : r₁.val = r₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : r₁.val * t + c₁.val < (r₁.val + 1) * t := by rw [add_mul, one_mul]; omega
      have : (r₁.val + 1) * t ≤ r₂.val * t := Nat.mul_le_mul_right t (by omega)
      omega
    · have : r₂.val * t + c₂.val < (r₂.val + 1) * t := by rw [add_mul, one_mul]; omega
      have : (r₂.val + 1) * t ≤ r₁.val * t := Nat.mul_le_mul_right t (by omega)
      omega
  exact ⟨Fin.ext hq, Fin.ext (by rw [hq] at h; omega)⟩

/-! ### Initialization (`initSNFProg`) -/

private def initBitLenLoop : RAMStmt :=
  .whileBound (.reg regN) (.lt (.const 0) (.reg 10))
    (.seq (.assign 10 (.div (.reg 10) (.const 2)))
          (.assign regBits (.add (.reg regBits) (.const 1))))

private def initMatCellBody : RAMStmt :=
  .ite (.eq (.reg 12) (.reg 10))
    (.store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg 12))
      (.mod (.load arrK (.reg 10)) (.reg regN)))
    (.ite (.lt (.reg 12) (.reg 10))
      (.store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg 12))
        (.mod (.sub (.reg regN)
          (.mod (.load arrL (.add (.mul (.reg 10) (.reg regT)) (.reg 12))) (.reg regN)))
          (.reg regN)))
      (.store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg 12)) (.const 0)))

private def initBasisCellBody : RAMStmt :=
  .store arrBasis (.add (.mul (.reg 10) (.reg regT)) (.reg 12))
    (.eq (.reg 12) (.reg 10))

/-- Pure `RAMStmt` initializing `regN := ∏ K`, `regBits := Nat.log 2 N + 1`, `arrMat` to
`(initSNF K L hK).mat`, and `arrBasis` to the standard generators `monomialGen K L hK`.
Uses only scratch registers `10..13` and writes only `regN, regBits, arrMat, arrBasis`. -/
def initSNFProg : RAMStmt :=
  ramSeq
    [ .assign regN (.const 1),
      forUpProg 10 11 (.reg regT) (.assign regN (.mul (.reg regN) (.load arrK (.reg 10)))),
      .assign 10 (.reg regN),
      .assign regBits (.const 0),
      initBitLenLoop,
      forUpProg 10 11 (.reg regT)
        (forUpProg 12 13 (.reg regT) (.seq initMatCellBody initBasisCellBody)) ]

/-- `initSNFProg` is pure. -/
theorem initSNFProg_isPure : initSNFProg.IsPure := by
  unfold initSNFProg initBitLenLoop initMatCellBody initBasisCellBody
  refine ramSeq_isPure fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact forUpProg_isPure trivial
  · trivial
  · trivial
  · exact ⟨trivial, trivial⟩
  · exact forUpProg_isPure (forUpProg_isPure ⟨⟨trivial, trivial, trivial⟩, trivial⟩)

private theorem bitLenLoop_spec :
    ∀ (k : ℕ) (s : RAMState),
      0 < s.regs 10 → s.regs 10 ≤ k →
      let body : RAMStmt :=
        .seq (.assign 10 (.div (.reg 10) (.const 2)))
          (.assign regBits (.add (.reg regBits) (.const 1)))
      let res := RAMStmt.execPureLoop (fun st => body.execPure st) (.lt (.const 0) (.reg 10)) k s
      res.1.regs regBits = s.regs regBits + (Nat.log 2 (s.regs 10) + 1) ∧
      (∀ r, r ≠ 10 → r ≠ regBits → res.1.regs r = s.regs r) ∧
      res.1.arrs = s.arrs ∧
      res.2 ≤ 15 * (Nat.log 2 (s.regs 10) + 2) := by
  set body : RAMStmt :=
    .seq (.assign 10 (.div (.reg 10) (.const 2)))
      (.assign regBits (.add (.reg regBits) (.const 1)))
  set cond : RAMExpr := .lt (.const 0) (.reg 10)
  intro k
  induction k with
  | zero => intro s hpos hle; omega
  | succ k ih =>
    intro s hpos hle
    set x := s.regs 10 with hx_def
    change let res := RAMStmt.execPureLoop (fun st => body.execPure st) cond (k + 1) s; _
    simp only [RAMStmt.execPureLoop_succ, cond, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
    simp only [← hx_def, hpos, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    have hstep : body.execPure s =
        ((s.setReg 10 (x / 2)).setReg regBits (s.regs regBits + 1), 8) := by
      simp only [body, execPure_seq, execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_add, RAMExpr.eval_div, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_add, RAMExpr.cost_div, ← hx_def,
        RAMState.setReg_regs_ne _ (by decide : regBits ≠ 10)]
    rw [hstep]
    dsimp only
    set s₁ := (s.setReg 10 (x / 2)).setReg regBits (s.regs regBits + 1)
    by_cases hx1 : x = 1
    · have hdiv0 : x / 2 = 0 := by omega
      have hs₁_10 : s₁.regs 10 = 0 := by simp [s₁, hdiv0]
      cases k with
      | zero =>
        simp only [RAMStmt.execPureLoop_zero]
        refine ⟨by simp [s₁, hx1], fun r hr1 hr2 => by simp [s₁, hr1, hr2], by simp [s₁],
          by omega⟩
      | succ k' =>
        simp only [RAMStmt.execPureLoop_succ, RAMExpr.eval_const, RAMExpr.eval_reg,
          RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
        simp only [hs₁_10, lt_irrefl, ↓reduceIte, ne_eq, not_true_eq_false]
        refine ⟨by simp [s₁, hx1], fun r hr1 hr2 => by simp [s₁, hr1, hr2], by simp [s₁],
          by omega⟩
    · have hx2 : 2 ≤ x := by omega
      have hdiv_pos : 0 < x / 2 := Nat.div_pos hx2 (by decide)
      have hdiv_lt : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      have hlog : Nat.log 2 x = Nat.log 2 (x / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hx2
      have hs₁_10 : s₁.regs 10 = x / 2 := by simp [s₁]
      have hrec := ih s₁ (by omega) (by omega)
      rw [hs₁_10] at hrec
      have hs₁_b : s₁.regs regBits = s.regs regBits + 1 := by simp [s₁]
      refine ⟨by rw [hrec.1, hs₁_b, hlog]; omega,
        fun r hr1 hr2 => by rw [hrec.2.1 r hr1 hr2]; simp [s₁, hr1, hr2],
        by rw [hrec.2.2.1]; simp [s₁],
        by have hc := hrec.2.2.2; dsimp only [cond] at hc; rw [hlog]; omega⟩

private theorem monomialGen_exp_of_two_le {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK2 : ∀ i, 2 ≤ K i) (c j : Fin t) :
    let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
    ((monomialGen K L hK c).exp j).val = if j = c then 1 else 0 := by
  classical
  intro hK
  let u : MonomialGroup K L hK :=
    ⟨fun m => ⟨if m = c then 1 else 0, by split_ifs <;> have := hK2 m <;> omega⟩⟩
  have hu : u.toIntVec = Pi.single c (1 : ℤ) := by
    ext m
    rw [monomialGroup_toIntVec_apply]
    by_cases hmc : m = c
    · subst hmc; simp [u]
    · simp [u, hmc]
  have hgen : monomialGen K L hK c = u := by
    rw [monomialGen_eq_reduce, ← hu, reduce_toIntVec]
  rw [hgen]

/-- **Specification of `initSNFProg`**: initializes `RAMHasSNF (initSNF K L hK)` from `RAMHasKL`,
preserving all registers outside `{regN, regBits, 10..13}` and all arrays outside
`{arrMat, arrBasis}`, in at most `50 * (t + 1)² + 15 * (Nat.log 2 N + 3)` RAM steps. -/
theorem initSNFProg_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK2 : ∀ i, 2 ≤ K i) (s₀ : RAMState) (hKL : RAMHasKL K L s₀) :
    let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
    let N := ∏ i : Fin t, K i
    RAMHasSNF (initSNF K L hK) (initSNFProg.execPure s₀).1 ∧
    (∀ r, r ≠ regN → r ≠ regBits → (r < 10 ∨ 14 ≤ r) →
      (initSNFProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → a ≠ arrBasis → (initSNFProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (initSNFProg.execPure s₀).2 ≤ 50 * (t + 1) ^ 2 + 15 * (Nat.log 2 N + 3) := by
  intro hK N
  obtain ⟨ht, hKa, hLa⟩ := hKL
  have hN_pos : 0 < N := prod_K_pos K hK
  -- Stage 1: compute regN := ∏ i : Fin t, K i
  set s1 := s₀.setReg regN 1
  let prodBody : RAMStmt := .assign regN (.mul (.reg regN) (.load arrK (.reg 10)))
  let prodLoop := forUpProg 10 11 (.reg regT) prodBody
  let InvP (m : ℕ) (s : RAMState) : Prop :=
    s.regs regN = ∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < m), K i ∧
    (∀ r, r ≠ regN → (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    s.arrs = s₀.arrs
  have hP := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) prodBody s1 InvP 6
    ⟨by simp [s1], fun r hrN hr => by simp [s1, hrN, show r ≠ 10 by omega, show r ≠ 11 by omega],
      by simp [s1]⟩
    (fun i s hilt h10 h11 ⟨hN, hr, ha⟩ => by
      have hit : i < t := by simpa [s1, ht] using hilt
      refine ⟨by simpa [prodBody, execPure_assign] using h10,
        by simpa [prodBody, execPure_assign] using h11, ⟨?_, ?_, ?_⟩,
        by simp [prodBody]⟩
      · simp only [prodBody, execPure_assign, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_mul, RAMState.setReg_regs_ne _ (by decide : regN ≠ 10),
          RAMState.setReg_regs_same, hN, ha, h10]
        rw [hKa ⟨i, hit⟩]
        have hflt : Finset.univ.filter (fun j : Fin t => j.val < i + 1) =
            insert ⟨i, hit⟩ (Finset.univ.filter (fun j : Fin t => j.val < i)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.prod_insert (by simp), mul_comm]
      · intro r hrN hrr
        simp [prodBody, hrN, show r ≠ 10 by omega, hr r hrN hrr]
      · simp [prodBody, ha])
  set s2 := (prodLoop.execPure s1).1
  set c2 := (prodLoop.execPure s1).2
  have hs1_t : RAMExpr.eval s1 (.reg regT) = t := by simp [s1, ht]
  have hs2_inv : InvP t s2 := by simpa [hs1_t] using hP.2.2.1
  have hs2_c : c2 ≤ 1 + 6 + t * (6 + 7) := by simpa [hs1_t] using hP.2.2.2
  have hs2_N : s2.regs regN = N := by
    rw [hs2_inv.1]; simp [N]
  -- Stage 2: compute regBits := Nat.log 2 N + 1 via initBitLenLoop
  set s3 := (s2.setReg 10 N).setReg regBits 0
  have hs3_N : s3.regs regN = N := by simp [s3, hs2_N]
  have hs3_10 : s3.regs 10 = N := by simp [s3]
  have hs3_b : s3.regs regBits = 0 := by simp [s3]
  have hB := bitLenLoop_spec N s3 (by rw [hs3_10]; exact hN_pos) (by rw [hs3_10])
  rw [hs3_10, hs3_b, zero_add] at hB
  set s4 := (initBitLenLoop.execPure s3).1
  set c4 := (initBitLenLoop.execPure s3).2
  have hs4_eq : s4 = (RAMStmt.execPureLoop (fun st =>
      (RAMStmt.seq (.assign 10 (.div (.reg 10) (.const 2)))
        (.assign regBits (.add (.reg regBits) (.const 1)))).execPure st)
      (.lt (.const 0) (.reg 10)) N s3).1 ∧
      c4 = 1 + (RAMStmt.execPureLoop (fun st =>
      (RAMStmt.seq (.assign 10 (.div (.reg 10) (.const 2)))
        (.assign regBits (.add (.reg regBits) (.const 1)))).execPure st)
      (.lt (.const 0) (.reg 10)) N s3).2 := by
    simp only [s4, c4, initBitLenLoop, execPure_whileBound, RAMExpr.eval_reg, RAMExpr.cost_reg,
      hs3_N]
    exact ⟨trivial, trivial⟩
  have hs4_b : s4.regs regBits = Nat.log 2 N + 1 := by rw [hs4_eq.1]; exact hB.1
  have hs4_N : s4.regs regN = N := by rw [hs4_eq.1, hB.2.1 regN (by decide) (by decide), hs3_N]
  have hs4_regs : ∀ r, r ≠ regN → r ≠ regBits → (r < 10 ∨ 12 ≤ r) → s4.regs r = s₀.regs r := by
    intro r hrN hrB hr
    rw [hs4_eq.1, hB.2.1 r (by omega) hrB]
    simp [s3, hrB, show r ≠ 10 by omega, hs2_inv.2.1 r hrN hr]
  have hs4_arrs : s4.arrs = s₀.arrs := by rw [hs4_eq.1, hB.2.2.1]; simp [s3, hs2_inv.2.2]
  have hs4_c : c4 ≤ 1 + 15 * (Nat.log 2 N + 2) := by rw [hs4_eq.2]; have := hB.2.2.2; omega
  -- Stage 3: nested loop filling arrMat and arrBasis
  let cellStmt := RAMStmt.seq initMatCellBody initBasisCellBody
  let innerLoop := forUpProg 12 13 (.reg regT) cellStmt
  let outerLoop := forUpProg 10 11 (.reg regT) innerLoop
  let InvOut (m : ℕ) (s : RAMState) : Prop :=
    s.regs regN = N ∧ s.regs regBits = Nat.log 2 N + 1 ∧
    (∀ r, r ≠ regN → r ≠ regBits → (r < 10 ∨ 14 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → a ≠ arrBasis → s.arrs a = s₀.arrs a) ∧
    (∀ r c : Fin t, r.val < m → s.arrs arrMat (r.val * t + c.val) = (initSNF K L hK).mat r c) ∧
    (∀ c j : Fin t, c.val < m →
      s.arrs arrBasis (c.val * t + j.val) = ((monomialGen K L hK c).exp j).val)
  have hs4_t : RAMExpr.eval s4 (.reg regT) = t := by
    simp [hs4_regs regT (by decide) (by decide) (Or.inl (by decide)), ht]
  have hOut := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) innerLoop s4 InvOut
    (7 + t * 40)
    ⟨by simp [hs4_N], by simp [hs4_b],
     fun r hrN hrB hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega,
       hs4_regs r hrN hrB (by omega)],
     fun a _ _ => by simp [hs4_arrs],
     fun _ _ hr => absurd hr (Nat.not_lt_zero _),
     fun _ _ hc => absurd hc (Nat.not_lt_zero _)⟩
    (fun r s hrlt h10 h11 ⟨hN, hbits, hregs, harrs, hmat, hbas⟩ => by
      have hrt : r < t := by rwa [hs4_t] at hrlt
      have hs_t : RAMExpr.eval s (.reg regT) = t := by
        simp [hregs regT (by decide) (by decide) (Or.inl (by decide)), ht]
      let InvIn (m : ℕ) (st : RAMState) : Prop :=
        st.regs 10 = r ∧ st.regs 11 = RAMExpr.eval s4 (.reg regT) ∧
        st.regs regN = N ∧ st.regs regBits = Nat.log 2 N + 1 ∧
        (∀ rr, rr ≠ regN → rr ≠ regBits → (rr < 10 ∨ 14 ≤ rr) → st.regs rr = s₀.regs rr) ∧
        (∀ a, a ≠ arrMat → a ≠ arrBasis → st.arrs a = s₀.arrs a) ∧
        (∀ r' c' : Fin t, (r'.val < r ∨ (r'.val = r ∧ c'.val < m)) →
          st.arrs arrMat (r'.val * t + c'.val) = (initSNF K L hK).mat r' c') ∧
        (∀ c' j' : Fin t, (c'.val < r ∨ (c'.val = r ∧ j'.val < m)) →
          st.arrs arrBasis (c'.val * t + j'.val) = ((monomialGen K L hK c').exp j').val)
      have hIn := forUpProg_spec (by decide : 12 ≠ 13) (.reg regT) cellStmt s InvIn 33
        ⟨by simp [h10], by simp [h11], by simp [hN], by simp [hbits],
         fun rr hrN hrB hrr => by simp [show rr ≠ 12 by omega, show rr ≠ 13 by omega,
           hregs rr hrN hrB hrr],
         fun a haM haB => by simp [harrs a haM haB],
         fun r' c' h => by
           rcases h with h1 | ⟨_, h2⟩
           · simp [hmat r' c' h1]
           · omega,
         fun c' j' h => by
           rcases h with h1 | ⟨_, h2⟩
           · simp [hbas c' j' h1]
           · omega⟩
        (fun c st hclt h12 h13 ⟨hi10, hi11, hiN, hiB, hiregs, hiarrs, himat, hibas⟩ => by
          have hct : c < t := by rwa [hs_t] at hclt
          have hst_t : st.regs regT = t := by
            rw [hiregs regT (by decide) (by decide) (Or.inl (by decide)), ht]
          have hst_K : st.arrs arrK r = K ⟨r, hrt⟩ := by
            rw [hiarrs arrK (by decide) (by decide)]; exact hKa ⟨r, hrt⟩
          have hst_L : st.arrs arrL (r * t + c) = L ⟨r, hrt⟩ ⟨c, hct⟩ := by
            rw [hiarrs arrL (by decide) (by decide)]; exact hLa ⟨r, hrt⟩ ⟨c, hct⟩
          have hcell : cellStmt.execPure st =
              ((st.setArr arrMat (r * t + c) ((initSNF K L hK).mat ⟨r, hrt⟩ ⟨c, hct⟩)).setArr
                arrBasis (r * t + c) (if c = r then 1 else 0),
                if c = r then 22 else if c < r then 33 else 22) := by
            simp only [cellStmt, initMatCellBody, initBasisCellBody, execPure_seq, execPure_ite,
              execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
              RAMExpr.eval_add, RAMExpr.eval_sub, RAMExpr.eval_mul, RAMExpr.eval_mod,
              RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_sub, RAMExpr.cost_mul,
              RAMExpr.cost_mod, RAMExpr.cost_eq, RAMExpr.cost_lt, hi10, h12, hst_t, hiN, hst_K,
              hst_L]
            by_cases hcr : c = r
            · simp only [hcr, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
                RAMState.setArr_regs, initSNF_mat]
              simp only [hi10, h12, hst_t, hcr, ↓reduceIte]; rfl
            · have hNe : (⟨c, hct⟩ : Fin t) ≠ ⟨r, hrt⟩ := fun h => hcr (congrArg Fin.val h)
              by_cases hcl : c < r
              · have hLt : (⟨c, hct⟩ : Fin t) < ⟨r, hrt⟩ := hcl
                simp only [hcr, hcl, ↓reduceIte, ne_eq, not_true_eq_false, one_ne_zero,
                  not_false_eq_true, RAMState.setArr_regs, initSNF_mat, hNe, hLt, subMod_eq,
                  zero_add]
                simp only [hi10, h12, hst_t, hcr, ↓reduceIte]; rfl
              · have hNotLt : ¬ (⟨c, hct⟩ : Fin t) < ⟨r, hrt⟩ := hcl
                simp only [hcr, hcl, ↓reduceIte, ne_eq, not_true_eq_false, RAMState.setArr_regs,
                  initSNF_mat, hNe, hNotLt]
                simp only [hi10, h12, hst_t, hcr, ↓reduceIte]
          rw [hcell]
          dsimp only
          refine ⟨by simp [h12], by simp [h13], ⟨by simp [hi10], by simp [hi11], by simp [hiN],
            by simp [hiB],
            fun rr hrN hrB hrr => by simp [show rr ≠ 12 by omega, hiregs rr hrN hrB hrr],
            fun a haM haB => by
              ext idx
              rw [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ haB,
                RAMState.setArr_arrs_ne_arr _ haM, hiarrs a haM haB], ?_, ?_⟩,
            by split_ifs <;> omega⟩
          · intro r' c' hcond
            rw [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ (by decide : arrMat ≠ arrBasis)]
            by_cases hidx : r'.val * t + c'.val = r * t + c
            · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' ⟨r, hrt⟩ ⟨c, hct⟩ hidx
              subst hr_eq; subst hc_eq
              rw [hidx, RAMState.setArr_arrs_same]
            · rw [RAMState.setArr_arrs_ne_idx _ _ hidx]
              refine himat r' c' ?_
              rcases hcond with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · refine Or.inr ⟨h1, ?_⟩
                have hcne : c'.val ≠ c := fun hc' => hidx (by rw [h1, hc'])
                omega
          · intro c' j' hcond
            rw [RAMState.setReg_arrs]
            by_cases hidx : c'.val * t + j'.val = r * t + c
            · obtain ⟨hc_eq, hj_eq⟩ := mat_idx_inj c' j' ⟨r, hrt⟩ ⟨c, hct⟩ hidx
              subst hc_eq; subst hj_eq
              rw [hidx, RAMState.setArr_arrs_same, monomialGen_exp_of_two_le K L hK2]
              by_cases hcr : c = r
              · simp [hcr]
              · have hNe : (⟨c, hct⟩ : Fin t) ≠ ⟨r, hrt⟩ := fun h => hcr (congrArg Fin.val h)
                simp [hcr, hNe]
            · rw [RAMState.setArr_arrs_ne_idx _ _ hidx,
                RAMState.setArr_arrs_ne_arr _ (by decide : arrBasis ≠ arrMat)]
              refine hibas c' j' ?_
              rcases hcond with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · refine Or.inr ⟨h1, ?_⟩
                have hjne : j'.val ≠ c := fun hj' => hidx (by rw [h1, hj'])
                omega)
      have hIn_inv : InvIn t (innerLoop.execPure s).1 := by simpa [hs_t] using hIn.2.2.1
      have hIn_c : (innerLoop.execPure s).2 ≤ 1 + 6 + t * (33 + 7) := by
        simpa [hs_t] using hIn.2.2.2
      refine ⟨hIn_inv.1, hIn_inv.2.1, ⟨by simp [hIn_inv.2.2.1], by simp [hIn_inv.2.2.2.1],
        fun rr hrN hrB hrr => by simp [show rr ≠ 10 by omega, hIn_inv.2.2.2.2.1 rr hrN hrB hrr],
        fun a haM haB => by simp [hIn_inv.2.2.2.2.2.1 a haM haB],
        fun r' c' hr' => by
          rw [RAMState.setReg_arrs]
          exact hIn_inv.2.2.2.2.2.2.1 r' c' (by
            by_cases hlt : r'.val < r
            · exact Or.inl hlt
            · exact Or.inr ⟨by omega, c'.isLt⟩),
        fun c' j' hc' => by
          rw [RAMState.setReg_arrs]
          exact hIn_inv.2.2.2.2.2.2.2 c' j' (by
            by_cases hlt : c'.val < r
            · exact Or.inl hlt
            · exact Or.inr ⟨by omega, j'.isLt⟩)⟩, by omega⟩)
  have hOut_inv : InvOut t (outerLoop.execPure s4).1 := by simpa [hs4_t] using hOut.2.2.1
  have hOut_c : (outerLoop.execPure s4).2 ≤ 1 + 6 + t * (7 + t * 40 + 7) := by
    simpa [hs4_t] using hOut.2.2.2
  have hexec : initSNFProg.execPure s₀ =
      ((outerLoop.execPure s4).1, 2 + (c2 + (2 + (2 + (c4 + (outerLoop.execPure s4).2))))) := by
    unfold initSNFProg
    simp only [ramSeq_cons_cons, ramSeq_singleton, execPure_seq, execPure_assign,
      RAMExpr.eval_const, RAMExpr.cost_const]
    change let (sf, cf) := (RAMStmt.seq (.assign 10 (.reg regN))
      (RAMStmt.seq (.assign regBits (.const 0)) (RAMStmt.seq initBitLenLoop outerLoop))).execPure s2
      (sf, 2 + (c2 + cf)) = _
    simp only [execPure_seq, execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.cost_const, RAMExpr.cost_reg, hs2_N]
    rfl
  rw [hexec]
  dsimp only
  refine ⟨⟨⟨by rw [hOut_inv.2.2.1 regT (by decide) (by decide) (Or.inl (by decide)), ht],
      fun i => by rw [hOut_inv.2.2.2.1 arrK (by decide) (by decide)]; exact hKa i,
      fun i j => by rw [hOut_inv.2.2.2.1 arrL (by decide) (by decide)]; exact hLa i j⟩,
      hOut_inv.1, hOut_inv.2.1,
      fun r c => hOut_inv.2.2.2.2.1 r c r.isLt,
      fun c j => hOut_inv.2.2.2.2.2 c j c.isLt⟩,
    hOut_inv.2.2.1, hOut_inv.2.2.2.1, by nlinarith⟩

/-! ### Elementary Row & Column Swaps (`snfSwapRowsProg`, `snfSwapColsProg`) -/

/-- Pure `RAMStmt` swapping rows `regSNFArg1` and `regSNFArg2` of `arrMat`. Uses scratch registers
`10..13` and writes only `arrMat`. -/
def snfSwapRowsProg : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (ramSeq
      [ .assign 12 (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))),
        .assign 13 (.load arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))),
        .store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)) (.reg 13),
        .store arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10)) (.reg 12) ])

/-- `snfSwapRowsProg` is pure. -/
theorem snfSwapRowsProg_isPure : snfSwapRowsProg.IsPure :=
  forUpProg_isPure (ramSeq_isPure fun _ hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> trivial)

/-- Specification of `snfSwapRowsProg`: exactly mirrors `swapRows r₁ r₂ st` in at most
`35 * (t + 1)` RAM steps. -/
theorem snfSwapRowsProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) (r₁ r₂ : Fin t) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hr₁ : s₀.regs regSNFArg1 = r₁.val)
    (hr₂ : s₀.regs regSNFArg2 = r₂.val) :
    RAMHasSNF (swapRows r₁ r₂ st) (snfSwapRowsProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 14 ≤ r) → (snfSwapRowsProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → (snfSwapRowsProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfSwapRowsProg.execPure s₀).2 ≤ 35 * (t + 1) := by
  obtain ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ := hSNF
  let body := ramSeq
    [ .assign 12 (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))),
      .assign 13 (.load arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))),
      .store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)) (.reg 13),
      .store arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10)) (.reg 12) ]
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 14 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → s.arrs a = s₀.arrs a) ∧
    (∀ r c : Fin t, s.arrs arrMat (r.val * t + c.val) =
      if c.val < m then (swapRows r₁ r₂ st).mat r c else st.mat r c)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 28
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun r c => by simp [hmat r c]⟩
    (fun c s hclt h10 h11 ⟨hregs, harrs, hm⟩ => by
      have hct : c < t := by simpa [ht] using hclt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_r1 : s.regs regSNFArg1 = r₁.val := by
        rw [hregs regSNFArg1 (Or.inr (by decide)), hr₁]
      have hs_r2 : s.regs regSNFArg2 = r₂.val := by
        rw [hregs regSNFArg2 (Or.inr (by decide)), hr₂]
      have hval1 : s.arrs arrMat (r₁.val * t + c) = st.mat r₁ ⟨c, hct⟩ := by
        simpa using hm r₁ ⟨c, hct⟩
      have hval2 : s.arrs arrMat (r₂.val * t + c) = st.mat r₂ ⟨c, hct⟩ := by
        simpa using hm r₂ ⟨c, hct⟩
      have hstep : body.execPure s =
          ((((s.setReg 12 (st.mat r₁ ⟨c, hct⟩)).setReg 13 (st.mat r₂ ⟨c, hct⟩)).setArr
            arrMat (r₁.val * t + c) (st.mat r₂ ⟨c, hct⟩)).setArr
            arrMat (r₂.val * t + c) (st.mat r₁ ⟨c, hct⟩), 28) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execPure_seq, execPure_assign,
          execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_mul, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
          RAMExpr.cost_mul, hs_t, hs_r1, hs_r2, h10, hval1, hval2,
          RAMState.setReg_regs_ne _ (by decide : regSNFArg1 ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : regSNFArg2 ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : regT ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : 10 ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : regSNFArg1 ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : regSNFArg2 ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : regT ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : 10 ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : 12 ≠ 13), RAMState.setReg_regs_same,
          RAMState.setReg_arrs, RAMState.setArr_regs]
      rw [hstep]
      dsimp only
      refine ⟨by simp [h10], by simp [h11], ⟨fun r hr => by
          simp [show r ≠ 10 by omega, show r ≠ 12 by omega, show r ≠ 13 by omega, hregs r hr],
        fun a ha => by
          ext idx
          simp only [RAMState.setArr_arrs_ne_arr _ ha, RAMState.setReg_arrs]
          rw [harrs a ha], ?_⟩, le_rfl⟩
      intro r' c'
      rw [RAMState.setReg_arrs]
      by_cases h2 : r'.val * t + c'.val = r₂.val * t + c
      · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' r₂ ⟨c, hct⟩ h2
        subst hr_eq; subst hc_eq
        rw [h2, RAMState.setArr_arrs_same]
        simp [swapRows_mat]
      · rw [RAMState.setArr_arrs_ne_idx _ _ h2]
        by_cases h1 : r'.val * t + c'.val = r₁.val * t + c
        · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' r₁ ⟨c, hct⟩ h1
          subst hr_eq; subst hc_eq
          rw [h1, RAMState.setArr_arrs_same]
          simp [swapRows_mat]
        · rw [RAMState.setArr_arrs_ne_idx _ _ h1, RAMState.setReg_arrs, RAMState.setReg_arrs,
            hm r' c']
          by_cases hc_lt : c'.val < c
          · simp [hc_lt, show c'.val < c + 1 by omega]
          · by_cases hc_eq : c'.val = c
            · have hr1_ne : r' ≠ r₁ := fun h => h1 (by rw [h, hc_eq])
              have hr2_ne : r' ≠ r₂ := fun h => h2 (by rw [h, hc_eq])
              simp [hc_lt, show c'.val < c + 1 by omega, swapRows_mat,
                Equiv.swap_apply_of_ne_of_ne hr1_ne hr2_ne]
            · simp [hc_lt, show ¬ c'.val < c + 1 by omega])
  have hfin : Inv t (snfSwapRowsProg.execPure s₀).1 := by
    simpa [snfSwapRowsProg, ht] using hL.2.2.1
  have hc : (snfSwapRowsProg.execPure s₀).2 ≤ 1 + 6 + t * (28 + 7) := by
    simpa [snfSwapRowsProg, ht] using hL.2.2.2
  refine ⟨⟨⟨by rw [hfin.1 regT (Or.inl (by decide)), ht],
      fun i => by rw [hfin.2.1 arrK (by decide)]; exact hKa i,
      fun i j => by rw [hfin.2.1 arrL (by decide)]; exact hLa i j⟩,
      by rw [hfin.1 regN (Or.inl (by decide)), hN],
      by rw [hfin.1 regBits (Or.inl (by decide)), hB],
      fun r c => by simpa [c.isLt] using hfin.2.2 r c,
      fun c j => by rw [hfin.2.1 arrBasis (by decide)]; exact hbas c j⟩,
    hfin.1, hfin.2.1, by omega⟩

/-- Pure `RAMStmt` swapping columns `regSNFArg1` and `regSNFArg2` of `arrMat` and basis vectors
`regSNFArg1` and `regSNFArg2` of `arrBasis`. Uses scratch registers `10..13`. -/
def snfSwapColsProg : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (ramSeq
      [ .assign 12 (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1))),
        .assign 13 (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg2))),
        .store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1)) (.reg 13),
        .store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg2)) (.reg 12),
        .assign 12 (.load arrBasis (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))),
        .assign 13 (.load arrBasis (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))),
        .store arrBasis (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)) (.reg 13),
        .store arrBasis (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10)) (.reg 12) ])

/-- `snfSwapColsProg` is pure. -/
theorem snfSwapColsProg_isPure : snfSwapColsProg.IsPure :=
  forUpProg_isPure (ramSeq_isPure fun _ hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- Specification of `snfSwapColsProg`: exactly mirrors `swapCols c₁ c₂ st` in at most
`65 * (t + 1)` RAM steps. -/
theorem snfSwapColsProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) (c₁ c₂ : Fin t) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hc₁ : s₀.regs regSNFArg1 = c₁.val)
    (hc₂ : s₀.regs regSNFArg2 = c₂.val) :
    RAMHasSNF (swapCols c₁ c₂ st) (snfSwapColsProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 14 ≤ r) → (snfSwapColsProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → a ≠ arrBasis → (snfSwapColsProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfSwapColsProg.execPure s₀).2 ≤ 65 * (t + 1) := by
  obtain ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ := hSNF
  let body := ramSeq
    [ .assign 12 (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1))),
      .assign 13 (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg2))),
      .store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1)) (.reg 13),
      .store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg2)) (.reg 12),
      .assign 12 (.load arrBasis (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))),
      .assign 13 (.load arrBasis (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))),
      .store arrBasis (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)) (.reg 13),
      .store arrBasis (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10)) (.reg 12) ]
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 14 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → a ≠ arrBasis → s.arrs a = s₀.arrs a) ∧
    (∀ r c : Fin t, s.arrs arrMat (r.val * t + c.val) =
      if r.val < m then (swapCols c₁ c₂ st).mat r c else st.mat r c) ∧
    (∀ c j : Fin t, s.arrs arrBasis (c.val * t + j.val) =
      if j.val < m then ((swapCols c₁ c₂ st).basis c |>.exp j).val else ((st.basis c).exp j).val)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 56
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ _ => by simp, fun r c => by simp [hmat r c], fun c j => by simp [hbas c j]⟩
    (fun k s hklt h10 h11 ⟨hregs, harrs, hm, hb⟩ => by
      have hkt : k < t := by simpa [ht] using hklt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_c1 : s.regs regSNFArg1 = c₁.val := by
        rw [hregs regSNFArg1 (Or.inr (by decide)), hc₁]
      have hs_c2 : s.regs regSNFArg2 = c₂.val := by
        rw [hregs regSNFArg2 (Or.inr (by decide)), hc₂]
      have hm1 : s.arrs arrMat (k * t + c₁.val) = st.mat ⟨k, hkt⟩ c₁ := by
        simpa using hm ⟨k, hkt⟩ c₁
      have hm2 : s.arrs arrMat (k * t + c₂.val) = st.mat ⟨k, hkt⟩ c₂ := by
        simpa using hm ⟨k, hkt⟩ c₂
      have hb1 : s.arrs arrBasis (c₁.val * t + k) = ((st.basis c₁).exp ⟨k, hkt⟩).val := by
        simpa using hb c₁ ⟨k, hkt⟩
      have hb2 : s.arrs arrBasis (c₂.val * t + k) = ((st.basis c₂).exp ⟨k, hkt⟩).val := by
        simpa using hb c₂ ⟨k, hkt⟩
      have hstep : body.execPure s =
          ((((((((s.setReg 12 (st.mat ⟨k, hkt⟩ c₁)).setReg 13 (st.mat ⟨k, hkt⟩ c₂)).setArr
            arrMat (k * t + c₁.val) (st.mat ⟨k, hkt⟩ c₂)).setArr
            arrMat (k * t + c₂.val) (st.mat ⟨k, hkt⟩ c₁)).setReg
            12 ((st.basis c₁).exp ⟨k, hkt⟩).val).setReg
            13 ((st.basis c₂).exp ⟨k, hkt⟩).val).setArr
            arrBasis (c₁.val * t + k) ((st.basis c₂).exp ⟨k, hkt⟩).val).setArr
            arrBasis (c₂.val * t + k) ((st.basis c₁).exp ⟨k, hkt⟩).val, 56) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execPure_seq, execPure_assign,
          execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_mul, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
          RAMExpr.cost_mul, hs_t, hs_c1, hs_c2, h10, hm1, hm2, hb1, hb2,
          RAMState.setReg_regs_ne _ (by decide : regSNFArg1 ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : regSNFArg2 ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : regT ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : 10 ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : regSNFArg1 ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : regSNFArg2 ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : regT ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : 10 ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : 12 ≠ 13), RAMState.setReg_regs_same,
          RAMState.setReg_arrs, RAMState.setArr_regs,
          RAMState.setArr_arrs_ne_arr _ (by decide : arrBasis ≠ arrMat)]
      rw [hstep]
      dsimp only
      refine ⟨by simp [h10], by simp [h11], ⟨fun r hr => by
          simp [show r ≠ 10 by omega, show r ≠ 12 by omega, show r ≠ 13 by omega, hregs r hr],
        fun a haM haB => by
          ext idx
          simp only [RAMState.setArr_arrs_ne_arr _ haB, RAMState.setArr_arrs_ne_arr _ haM,
            RAMState.setReg_arrs]
          rw [harrs a haM haB], ?_, ?_⟩, le_rfl⟩
      · intro r' c'
        rw [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ (by decide : arrMat ≠ arrBasis),
          RAMState.setArr_arrs_ne_arr _ (by decide : arrMat ≠ arrBasis),
          RAMState.setReg_arrs, RAMState.setReg_arrs]
        by_cases h2 : r'.val * t + c'.val = k * t + c₂.val
        · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' ⟨k, hkt⟩ c₂ h2
          subst hr_eq; subst hc_eq
          rw [h2, RAMState.setArr_arrs_same]; simp [swapCols_mat]
        · rw [RAMState.setArr_arrs_ne_idx _ _ h2]
          by_cases h1 : r'.val * t + c'.val = k * t + c₁.val
          · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' ⟨k, hkt⟩ c₁ h1
            subst hr_eq; subst hc_eq
            rw [h1, RAMState.setArr_arrs_same]; simp [swapCols_mat]
          · rw [RAMState.setArr_arrs_ne_idx _ _ h1, RAMState.setReg_arrs, RAMState.setReg_arrs,
              hm r' c']
            by_cases hr_lt : r'.val < k
            · simp [hr_lt, show r'.val < k + 1 by omega]
            · by_cases hr_eq : r'.val = k
              · have hc1_ne : c' ≠ c₁ := fun h => h1 (by rw [h, hr_eq])
                have hc2_ne : c' ≠ c₂ := fun h => h2 (by rw [h, hr_eq])
                simp [hr_lt, show r'.val < k + 1 by omega, swapCols_mat,
                  Equiv.swap_apply_of_ne_of_ne hc1_ne hc2_ne]
              · simp [hr_lt, show ¬ r'.val < k + 1 by omega]
      · intro c' j'
        rw [RAMState.setReg_arrs]
        by_cases h2 : c'.val * t + j'.val = c₂.val * t + k
        · obtain ⟨hc_eq, hj_eq⟩ := mat_idx_inj c' j' c₂ ⟨k, hkt⟩ h2
          subst hc_eq; subst hj_eq
          rw [h2, RAMState.setArr_arrs_same]; simp [swapCols_basis]
        · rw [RAMState.setArr_arrs_ne_idx _ _ h2]
          by_cases h1 : c'.val * t + j'.val = c₁.val * t + k
          · obtain ⟨hc_eq, hj_eq⟩ := mat_idx_inj c' j' c₁ ⟨k, hkt⟩ h1
            subst hc_eq; subst hj_eq
            rw [h1, RAMState.setArr_arrs_same]; simp [swapCols_basis]
          · rw [RAMState.setArr_arrs_ne_idx _ _ h1, RAMState.setReg_arrs, RAMState.setReg_arrs,
              RAMState.setArr_arrs_ne_arr _ (by decide : arrBasis ≠ arrMat),
              RAMState.setArr_arrs_ne_arr _ (by decide : arrBasis ≠ arrMat),
              RAMState.setReg_arrs, RAMState.setReg_arrs, hb c' j']
            by_cases hj_lt : j'.val < k
            · simp [hj_lt, show j'.val < k + 1 by omega]
            · by_cases hj_eq : j'.val = k
              · have hc1_ne : c' ≠ c₁ := fun h => h1 (by rw [h, hj_eq])
                have hc2_ne : c' ≠ c₂ := fun h => h2 (by rw [h, hj_eq])
                simp [hj_lt, show j'.val < k + 1 by omega, swapCols_basis,
                  Equiv.swap_apply_of_ne_of_ne hc1_ne hc2_ne]
              · simp [hj_lt, show ¬ j'.val < k + 1 by omega])
  have hfin : Inv t (snfSwapColsProg.execPure s₀).1 := by
    simpa [snfSwapColsProg, ht] using hL.2.2.1
  have hc : (snfSwapColsProg.execPure s₀).2 ≤ 1 + 6 + t * (56 + 7) := by
    simpa [snfSwapColsProg, ht] using hL.2.2.2
  refine ⟨⟨⟨by rw [hfin.1 regT (Or.inl (by decide)), ht],
      fun i => by rw [hfin.2.1 arrK (by decide) (by decide)]; exact hKa i,
      fun i j => by rw [hfin.2.1 arrL (by decide) (by decide)]; exact hLa i j⟩,
      by rw [hfin.1 regN (Or.inl (by decide)), hN],
      by rw [hfin.1 regBits (Or.inl (by decide)), hB],
      fun r c => by simpa [r.isLt] using hfin.2.2.1 r c,
      fun c j => by simpa [j.isLt] using hfin.2.2.2 c j⟩,
    hfin.1, hfin.2.1, by omega⟩

/-! ### Row Subtraction and Addition (`snfSubRowModProg`, `snfAddRowModProg`) -/

/-- Pure `RAMStmt` subtracting `regSNFArgQ` times row `regSNFArg2` from row `regSNFArg1` modulo
`regN` (`r₁ ≠ r₂`). Uses scratch registers `10, 11` and writes only `arrMat`. -/
def snfSubRowModProg : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (.store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))
      (.mod
        (.add
          (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)))
          (.sub (.reg regN)
            (.mod
              (.mul (.reg regSNFArgQ)
                (.load arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))))
              (.reg regN))))
        (.reg regN)))

private theorem storeStep_frame {dst : ℕ} {idx val : RAMExpr} {s s₀ : RAMState} {c l C : ℕ}
    {P : Prop} (h10 : s.regs 10 = c) (h11 : s.regs 11 = l)
    (hregs : ∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r)
    (harrs : ∀ a, a ≠ dst → s.arrs a = s₀.arrs a)
    (hcost : 1 + idx.cost + val.cost ≤ C) (hP : P) :
    ((RAMStmt.store dst idx val).execPure s).1.regs 10 = c ∧
      ((RAMStmt.store dst idx val).execPure s).1.regs 11 = l ∧
      ((∀ r, (r < 10 ∨ 12 ≤ r) →
          (((RAMStmt.store dst idx val).execPure s).1.setReg 10 (c + 1)).regs r = s₀.regs r) ∧
       (∀ a, a ≠ dst →
          (((RAMStmt.store dst idx val).execPure s).1.setReg 10 (c + 1)).arrs a = s₀.arrs a) ∧
       P) ∧
      ((RAMStmt.store dst idx val).execPure s).2 ≤ C := by
  refine ⟨by simpa using h10, by simpa using h11,
    ⟨fun r hr => by
       simpa [RAMState.setReg_regs_ne _ (by omega : r ≠ 10)] using hregs r hr,
     fun a ha => by
       ext k; simpa [RAMState.setArr_arrs_ne_arr _ ha] using congrFun (harrs a ha) k, hP⟩,
    hcost⟩

/-- `snfSubRowModProg` is pure. -/
theorem snfSubRowModProg_isPure : snfSubRowModProg.IsPure := forUpProg_isPure trivial

private def snfMatLoopInv {t : ℕ} (s₀ : RAMState) (matOld matNew : Fin t → Fin t → ℕ)
    (upd : ℕ → Fin t → Fin t → Prop) [∀ m r c, Decidable (upd m r c)]
    (m : ℕ) (s : RAMState) : Prop :=
  (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
  (∀ a, a ≠ arrMat → s.arrs a = s₀.arrs a) ∧
  (∀ r c : Fin t, s.arrs arrMat (r.val * t + c.val) = if upd m r c then matNew r c else matOld r c)

private theorem ramHasSNF_of_matOnly {t b : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {st st' : SNFState K L hK} {s₀ s : RAMState}
    (hSNF : RAMHasSNF st s₀) (hbasEq : st'.basis = st.basis)
    (hregs : ∀ r, (r < 10 ∨ b ≤ r) → s.regs r = s₀.regs r)
    (harrs : ∀ a, a ≠ arrMat → s.arrs a = s₀.arrs a)
    (hmat' : ∀ r c : Fin t, s.arrs arrMat (r.val * t + c.val) = st'.mat r c) :
    RAMHasSNF st' s :=
  ⟨⟨by rw [hregs regT (Or.inl (by decide)), hSNF.1.1],
    fun i => by rw [harrs arrK (by decide)]; exact hSNF.1.2.1 i,
    fun i j => by rw [harrs arrL (by decide)]; exact hSNF.1.2.2 i j⟩,
   by rw [hregs regN (Or.inl (by decide)), hSNF.2.1],
   by rw [hregs regBits (Or.inl (by decide)), hSNF.2.2.1],
   hmat', fun c j => by rw [harrs arrBasis (by decide), hbasEq]; exact hSNF.2.2.2.2 c j⟩

private theorem snfRowLoop_init {t b : ℕ} (hb : 12 ≤ b) {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {st : SNFState K L hK} {s₀ : RAMState} {val : Fin t → Fin t → ℕ}
    {cond : Fin t → Fin t → Prop} [∀ r c, Decidable (cond r c)] (hcond : ∀ r c, ¬ cond r c)
    (hmat : ∀ r c : Fin t, s₀.arrs arrMat (r.val * t + c.val) = st.mat r c) :
    let s := (s₀.setReg 11 (RAMExpr.eval s₀ (.reg regT))).setReg 10 0
    (∀ r, (r < 10 ∨ b ≤ r) → s.regs r = s₀.regs r) ∧
      (∀ a, a ≠ arrMat → s.arrs a = s₀.arrs a) ∧
      (∀ r c : Fin t, s.arrs arrMat (r.val * t + c.val) =
        if cond r c then val r c else st.mat r c) :=
  ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
   fun _ _ => by simp, fun r c => by simp [hcond r c, hmat r c]⟩

/-- Specification of `snfSubRowModProg`: mirrors `subRowMod r₁ r₂ q st` (`r₁ ≠ r₂`) in at most
`35 * (t + 1)` RAM steps. -/
theorem snfSubRowModProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) {r₁ r₂ : Fin t} (hne : r₁ ≠ r₂) (q : ℕ) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hr₁ : s₀.regs regSNFArg1 = r₁.val)
    (hr₂ : s₀.regs regSNFArg2 = r₂.val) (hq : s₀.regs regSNFArgQ = q) :
    RAMHasSNF (subRowMod r₁ r₂ q st) (snfSubRowModProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → (snfSubRowModProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → (snfSubRowModProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfSubRowModProg.execPure s₀).2 ≤ 35 * (t + 1) := by
  obtain ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ := hSNF
  let body : RAMStmt :=
    .store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))
      (.mod
        (.add
          (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)))
          (.sub (.reg regN)
            (.mod
              (.mul (.reg regSNFArgQ)
                (.load arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))))
              (.reg regN))))
        (.reg regN))
  let Inv := snfMatLoopInv s₀ st.mat (subRowMod r₁ r₂ q st).mat (fun m r c => r = r₁ ∧ c.val < m)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 27
    (snfRowLoop_init le_rfl (fun _ _ => by simp) hmat)
    (fun c s hclt h10 h11 ⟨hregs, harrs, hm⟩ => by
      have hct : c < t := by simpa [ht] using hclt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_N : s.regs regN = ∏ i : Fin t, K i := by rw [hregs regN (Or.inl (by decide)), hN]
      have hs_r1 : s.regs regSNFArg1 = r₁.val := by
        rw [hregs regSNFArg1 (Or.inr (by decide)), hr₁]
      have hs_r2 : s.regs regSNFArg2 = r₂.val := by
        rw [hregs regSNFArg2 (Or.inr (by decide)), hr₂]
      have hs_q : s.regs regSNFArgQ = q := by
        rw [hregs regSNFArgQ (Or.inr (by decide)), hq]
      have hm1 : s.arrs arrMat (r₁.val * t + c) = st.mat r₁ ⟨c, hct⟩ := by
        simpa using hm r₁ ⟨c, hct⟩
      have hm2 : s.arrs arrMat (r₂.val * t + c) = st.mat r₂ ⟨c, hct⟩ := by
        simpa [hne.symm] using hm r₂ ⟨c, hct⟩
      dsimp only [body, Inv, snfMatLoopInv]
      refine storeStep_frame h10 h11 hregs harrs ?_ ?_
      · simp
      intro r' c'
      simp only [RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_sub, RAMExpr.eval_mul, RAMExpr.eval_mod, RAMState.setReg_arrs, hs_t, hs_N,
        hs_r1, hs_r2, hs_q, h10, hm1, hm2]
      by_cases hidx : r'.val * t + c'.val = r₁.val * t + c
      · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' r₁ ⟨c, hct⟩ hidx
        subst hr_eq; subst hc_eq
        rw [hidx, RAMState.setArr_arrs_same]
        simp [subRowMod_mat, subMod_eq]
      · rw [RAMState.setArr_arrs_ne_idx _ _ hidx, hm r' c']
        by_cases hr1' : r' = r₁
        · subst hr1'
          have hcne : c'.val ≠ c := fun h => hidx (by rw [h])
          by_cases hlt : c'.val < c
          · simp [hlt, show c'.val < c + 1 by omega]
          · simp [hlt, show ¬ c'.val < c + 1 by omega]
        · simp [hr1'])
  have hfin : Inv t (snfSubRowModProg.execPure s₀).1 := by
    simpa [snfSubRowModProg, ht] using hL.2.2.1
  have hc : (snfSubRowModProg.execPure s₀).2 ≤ 1 + 6 + t * (27 + 7) := by
    simpa [snfSubRowModProg, ht] using hL.2.2.2
  refine ⟨ramHasSNF_of_matOnly ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ (subRowMod_basis _ _ _ _)
      hfin.1 hfin.2.1
      fun r c => by
        have := hfin.2.2 r c
        by_cases hr : r = r₁
        · simpa [hr, c.isLt] using this
        · simpa [hr, subRowMod_mat] using this,
    hfin.1, hfin.2.1, by omega⟩

/-- Pure `RAMStmt` adding row `regSNFArg2` to row `regSNFArg1` modulo `regN` (`r₁ ≠ r₂`).
Uses scratch registers `10, 11` and writes only `arrMat`. -/
def snfAddRowModProg : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (.store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))
      (.mod
        (.add
          (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)))
          (.load arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))))
        (.reg regN)))

/-- `snfAddRowModProg` is pure. -/
theorem snfAddRowModProg_isPure : snfAddRowModProg.IsPure := forUpProg_isPure trivial

/-- Specification of `snfAddRowModProg`: mirrors `addRowMod r₁ r₂ st` (`r₁ ≠ r₂`) in at most
`30 * (t + 1)` RAM steps. -/
theorem snfAddRowModProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) {r₁ r₂ : Fin t} (hne : r₁ ≠ r₂) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hr₁ : s₀.regs regSNFArg1 = r₁.val)
    (hr₂ : s₀.regs regSNFArg2 = r₂.val) :
    RAMHasSNF (addRowMod r₁ r₂ st) (snfAddRowModProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → (snfAddRowModProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → (snfAddRowModProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfAddRowModProg.execPure s₀).2 ≤ 30 * (t + 1) := by
  obtain ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ := hSNF
  let body : RAMStmt :=
    .store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10))
      (.mod
        (.add
          (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg 10)))
          (.load arrMat (.add (.mul (.reg regSNFArg2) (.reg regT)) (.reg 10))))
        (.reg regN))
  let Inv := snfMatLoopInv s₀ st.mat (addRowMod r₁ r₂ st).mat (fun m r c => r = r₁ ∧ c.val < m)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 21
    (snfRowLoop_init le_rfl (fun _ _ => by simp) hmat)
    (fun c s hclt h10 h11 ⟨hregs, harrs, hm⟩ => by
      have hct : c < t := by simpa [ht] using hclt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_N : s.regs regN = ∏ i : Fin t, K i := by rw [hregs regN (Or.inl (by decide)), hN]
      have hs_r1 : s.regs regSNFArg1 = r₁.val := by
        rw [hregs regSNFArg1 (Or.inr (by decide)), hr₁]
      have hs_r2 : s.regs regSNFArg2 = r₂.val := by
        rw [hregs regSNFArg2 (Or.inr (by decide)), hr₂]
      have hm1 : s.arrs arrMat (r₁.val * t + c) = st.mat r₁ ⟨c, hct⟩ := by
        simpa using hm r₁ ⟨c, hct⟩
      have hm2 : s.arrs arrMat (r₂.val * t + c) = st.mat r₂ ⟨c, hct⟩ := by
        simpa [hne.symm] using hm r₂ ⟨c, hct⟩
      dsimp only [body, Inv, snfMatLoopInv]
      refine storeStep_frame h10 h11 hregs harrs ?_ ?_
      · simp
      intro r' c'
      simp only [RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMExpr.eval_mod, RAMState.setReg_arrs, hs_t, hs_N, hs_r1, hs_r2, h10,
        hm1, hm2]
      by_cases hidx : r'.val * t + c'.val = r₁.val * t + c
      · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' r₁ ⟨c, hct⟩ hidx
        subst hr_eq; subst hc_eq
        rw [hidx, RAMState.setArr_arrs_same]
        simp [addRowMod_mat]
      · rw [RAMState.setArr_arrs_ne_idx _ _ hidx, hm r' c']
        by_cases hr1' : r' = r₁
        · subst hr1'
          have hcne : c'.val ≠ c := fun h => hidx (by rw [h])
          by_cases hlt : c'.val < c
          · simp [hlt, show c'.val < c + 1 by omega]
          · simp [hlt, show ¬ c'.val < c + 1 by omega]
        · simp [hr1'])
  have hfin : Inv t (snfAddRowModProg.execPure s₀).1 := by
    simpa [snfAddRowModProg, ht] using hL.2.2.1
  have hc : (snfAddRowModProg.execPure s₀).2 ≤ 1 + 6 + t * (21 + 7) := by
    simpa [snfAddRowModProg, ht] using hL.2.2.2
  refine ⟨ramHasSNF_of_matOnly ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ (addRowMod_basis _ _ _)
      hfin.1 hfin.2.1
      fun r c => by
        have := hfin.2.2 r c
        by_cases hr : r = r₁
        · simpa [hr, c.isLt] using this
        · simpa [hr, addRowMod_mat] using this,
    hfin.1, hfin.2.1, by omega⟩

/-! ### Column Subtraction & Basis Update (`snfSubColModProg`) -/

private def subColMatLoop : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (.store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1))
      (.mod
        (.add
          (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1)))
          (.sub (.reg regN)
            (.mod
              (.mul (.reg regSNFArgQ)
                (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg2))))
              (.reg regN))))
        (.reg regN)))

private def loadBasisToArr (argReg dstArr : ℕ) : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (.store dstArr (.reg 10) (.load arrBasis (.add (.mul (.reg argReg) (.reg regT)) (.reg 10))))

private def copyWtoY : RAMStmt :=
  forUpProg 10 11 (.reg regT) (.store arrY (.reg 10) (.load arrW (.reg 10)))

private def storeArrToBasis (argReg srcArr : ℕ) : RAMStmt :=
  forUpProg 10 11 (.reg regT)
    (.store arrBasis (.add (.mul (.reg argReg) (.reg regT)) (.reg 10)) (.load srcArr (.reg 10)))

/-- Pure `RAMStmt` subtracting `regSNFArgQ` times column `regSNFArg2` from column `regSNFArg1`
modulo `regN`, and updating `basis[regSNFArg2] := basis[regSNFArg2] * basis[regSNFArg1] ^ q` using
`monomialPowProg` and `monomialMulProg`. Uses only registers `regExp, 10..18` and arrays
`{arrX..arrW, arrMat, arrBasis}`. -/
def snfSubColModProg : RAMStmt :=
  ramSeq
    [ subColMatLoop,
      loadBasisToArr regSNFArg1 arrX,
      .assign regExp (.reg regSNFArgQ),
      monomialPowProg,
      loadBasisToArr regSNFArg2 arrX,
      copyWtoY,
      monomialMulProg,
      storeArrToBasis regSNFArg2 arrZ ]

/-- `snfSubColModProg` is pure. -/
theorem snfSubColModProg_isPure : snfSubColModProg.IsPure := by
  unfold snfSubColModProg subColMatLoop loadBasisToArr copyWtoY storeArrToBasis
  refine ramSeq_isPure fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forUpProg_isPure trivial
  · exact forUpProg_isPure trivial
  · trivial
  · exact monomialPowProg_isPure
  · exact forUpProg_isPure trivial
  · exact forUpProg_isPure trivial
  · exact monomialMulProg_isPure
  · exact forUpProg_isPure trivial

private theorem loadBasisToArr_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (argReg dstArr : ℕ) (harg : 12 ≤ argReg) (hdst : dstArr ≠ arrBasis)
    (c : Fin t) (x : MonomialGroup K L hK) (s₀ : RAMState)
    (ht : s₀.regs regT = t) (hargVal : s₀.regs argReg = c.val)
    (hbas : ∀ j : Fin t, s₀.arrs arrBasis (c.val * t + j.val) = (x.exp j).val) :
    RAMHasElem dstArr x ((loadBasisToArr argReg dstArr).execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → ((loadBasisToArr argReg dstArr).execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ dstArr → ((loadBasisToArr argReg dstArr).execPure s₀).1.arrs a = s₀.arrs a) ∧
    ((loadBasisToArr argReg dstArr).execPure s₀).2 ≤ 17 * (t + 1) := by
  unfold loadBasisToArr
  let body : RAMStmt :=
    .store dstArr (.reg 10) (.load arrBasis (.add (.mul (.reg argReg) (.reg regT)) (.reg 10)))
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ dstArr → s.arrs a = s₀.arrs a) ∧
    (∀ j : Fin t, j.val < m → s.arrs dstArr j.val = (x.exp j).val)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 9
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun j s hjlt h10 h11 ⟨hregs, harrs, hd⟩ => by
      have hjt : j < t := by simpa [ht] using hjlt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_a : s.regs argReg = c.val := by rw [hregs argReg (Or.inr harg), hargVal]
      dsimp only [body, Inv, snfMatLoopInv]
      refine storeStep_frame h10 h11 hregs harrs ?_ ?_
      · simp
      intro j' hj'
      simp only [RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMState.setReg_arrs, hs_t, hs_a, h10]
      by_cases hEq : j'.val = j
      · have hj_eq : j' = ⟨j, hjt⟩ := Fin.ext hEq
        rw [hEq, RAMState.setArr_arrs_same, harrs arrBasis hdst.symm, hj_eq]
        exact hbas ⟨j, hjt⟩
      · rw [RAMState.setArr_arrs_ne_idx _ _ hEq]
        exact hd j' (by omega))
  have hfin : Inv t ((forUpProg 10 11 (.reg regT) body).execPure s₀).1 := by
    simpa [ht] using hL.2.2.1
  have hc : ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ 1 + 6 + t * (9 + 7) := by
    simpa [ht] using hL.2.2.2
  exact ⟨fun j => hfin.2.2 j j.isLt, hfin.1, hfin.2.1,
    by change ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ _; omega⟩

private theorem storeArrToBasis_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (argReg srcArr : ℕ) (harg : 12 ≤ argReg) (hsrc : srcArr ≠ arrBasis)
    (c : Fin t) (x : MonomialGroup K L hK) (s₀ : RAMState)
    (ht : s₀.regs regT = t) (hargVal : s₀.regs argReg = c.val) (hx : RAMHasElem srcArr x s₀) :
    (∀ c' j' : Fin t, ((storeArrToBasis argReg srcArr).execPure s₀).1.arrs arrBasis
        (c'.val * t + j'.val) =
        if c' = c then (x.exp j').val else s₀.arrs arrBasis (c'.val * t + j'.val)) ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → ((storeArrToBasis argReg srcArr).execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrBasis → ((storeArrToBasis argReg srcArr).execPure s₀).1.arrs a = s₀.arrs a) ∧
    ((storeArrToBasis argReg srcArr).execPure s₀).2 ≤ 17 * (t + 1) := by
  unfold storeArrToBasis
  let body : RAMStmt :=
    .store arrBasis (.add (.mul (.reg argReg) (.reg regT)) (.reg 10)) (.load srcArr (.reg 10))
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrBasis → s.arrs a = s₀.arrs a) ∧
    (∀ c' j' : Fin t, s.arrs arrBasis (c'.val * t + j'.val) =
      if c' = c ∧ j'.val < m then (x.exp j').val else s₀.arrs arrBasis (c'.val * t + j'.val))
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 9
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun _ _ => by simp⟩
    (fun j s hjlt h10 h11 ⟨hregs, harrs, hb⟩ => by
      have hjt : j < t := by simpa [ht] using hjlt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_a : s.regs argReg = c.val := by rw [hregs argReg (Or.inr harg), hargVal]
      dsimp only [body, Inv, snfMatLoopInv]
      refine storeStep_frame h10 h11 hregs harrs ?_ ?_
      · simp
      intro c' j'
      simp only [RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMState.setReg_arrs, hs_t, hs_a, h10]
      by_cases hidx : c'.val * t + j'.val = c.val * t + j
      · obtain ⟨hc_eq, hj_eq⟩ := mat_idx_inj c' j' c ⟨j, hjt⟩ hidx
        subst hc_eq; subst hj_eq
        rw [hidx, RAMState.setArr_arrs_same, harrs srcArr hsrc]
        simpa using hx ⟨j, hjt⟩
      · rw [RAMState.setArr_arrs_ne_idx _ _ hidx, hb c' j']
        by_cases hc' : c' = c
        · subst hc'
          have hjne : j'.val ≠ j := fun h => hidx (by rw [h])
          by_cases hlt : j'.val < j
          · simp [hlt, show j'.val < j + 1 by omega]
          · simp [hlt, show ¬ j'.val < j + 1 by omega]
        · simp [hc'])
  have hfin : Inv t ((forUpProg 10 11 (.reg regT) body).execPure s₀).1 := by
    simpa [ht] using hL.2.2.1
  have hc : ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ 1 + 6 + t * (9 + 7) := by
    simpa [ht] using hL.2.2.2
  exact ⟨fun c' j' => by simpa [j'.isLt] using hfin.2.2 c' j', hfin.1, hfin.2.1,
    by change ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ _; omega⟩

private theorem subColMatLoop_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) {c₁ c₂ : Fin t} (hne : c₁ ≠ c₂) (q : ℕ)
    (s₀ : RAMState) (hSNF : RAMHasSNF st s₀) (hc₁ : s₀.regs regSNFArg1 = c₁.val)
    (hc₂ : s₀.regs regSNFArg2 = c₂.val) (hq : s₀.regs regSNFArgQ = q) :
    (∀ r c : Fin t, (subColMatLoop.execPure s₀).1.arrs arrMat (r.val * t + c.val) =
      (subColMod c₁ c₂ q st).mat r c) ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → (subColMatLoop.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → (subColMatLoop.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (subColMatLoop.execPure s₀).2 ≤ 35 * (t + 1) := by
  obtain ⟨⟨ht, _, _⟩, hN, _, hmat, _⟩ := hSNF
  unfold subColMatLoop
  let body : RAMStmt :=
    .store arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1))
      (.mod
        (.add
          (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg1)))
          (.sub (.reg regN)
            (.mod
              (.mul (.reg regSNFArgQ)
                (.load arrMat (.add (.mul (.reg 10) (.reg regT)) (.reg regSNFArg2))))
              (.reg regN))))
        (.reg regN))
  let Inv := snfMatLoopInv s₀ st.mat (subColMod c₁ c₂ q st).mat (fun m r c => c = c₁ ∧ r.val < m)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 27
    (snfRowLoop_init le_rfl (fun _ _ => by simp) hmat)
    (fun r s hrlt h10 h11 ⟨hregs, harrs, hm⟩ => by
      have hrt : r < t := by simpa [ht] using hrlt
      have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
      have hs_N : s.regs regN = ∏ i : Fin t, K i := by rw [hregs regN (Or.inl (by decide)), hN]
      have hs_c1 : s.regs regSNFArg1 = c₁.val := by
        rw [hregs regSNFArg1 (Or.inr (by decide)), hc₁]
      have hs_c2 : s.regs regSNFArg2 = c₂.val := by
        rw [hregs regSNFArg2 (Or.inr (by decide)), hc₂]
      have hs_q : s.regs regSNFArgQ = q := by
        rw [hregs regSNFArgQ (Or.inr (by decide)), hq]
      have hm1 : s.arrs arrMat (r * t + c₁.val) = st.mat ⟨r, hrt⟩ c₁ := by
        simpa using hm ⟨r, hrt⟩ c₁
      have hm2 : s.arrs arrMat (r * t + c₂.val) = st.mat ⟨r, hrt⟩ c₂ := by
        simpa [hne.symm] using hm ⟨r, hrt⟩ c₂
      refine ⟨by simpa [body, execPure_store] using h10,
        by simpa [body, execPure_store] using h11,
        ⟨fun rr hr => by simp [body, show rr ≠ 10 by omega, hregs rr hr],
         fun a ha => by
           ext idx
           simp only [body, execPure_store, RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
           rw [harrs a ha], ?_⟩,
        by simp [body]⟩
      intro r' c'
      simp only [body, execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_sub, RAMExpr.eval_mul, RAMExpr.eval_mod, RAMState.setReg_arrs, hs_t, hs_N,
        hs_c1, hs_c2, hs_q, h10, hm1, hm2]
      by_cases hidx : r'.val * t + c'.val = r * t + c₁.val
      · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj r' c' ⟨r, hrt⟩ c₁ hidx
        subst hr_eq; subst hc_eq
        rw [hidx, RAMState.setArr_arrs_same]
        simp [subColMod_mat, subMod_eq]
      · rw [RAMState.setArr_arrs_ne_idx _ _ hidx, hm r' c']
        by_cases hc1' : c' = c₁
        · subst hc1'
          have hrne : r'.val ≠ r := fun h => hidx (by rw [h])
          by_cases hlt : r'.val < r
          · simp [hlt, show r'.val < r + 1 by omega]
          · simp [hlt, show ¬ r'.val < r + 1 by omega]
        · simp [hc1'])
  have hfin : Inv t ((forUpProg 10 11 (.reg regT) body).execPure s₀).1 := by
    simpa [ht] using hL.2.2.1
  have hc : ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ 1 + 6 + t * (27 + 7) := by
    simpa [ht] using hL.2.2.2
  refine ⟨fun r c => ?_, hfin.1, hfin.2.1,
    by change ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ _; omega⟩
  have := hfin.2.2 r c
  by_cases hc' : c = c₁
  · simpa [hc', r.isLt] using this
  · simpa [hc', subColMod_mat, subColMod_basis] using this

private theorem copyWtoY_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (x : MonomialGroup K L hK) (s₀ : RAMState) (ht : s₀.regs regT = t)
    (hx : RAMHasElem arrW x s₀) :
    RAMHasElem arrY x (copyWtoY.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → (copyWtoY.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrY → (copyWtoY.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (copyWtoY.execPure s₀).2 ≤ 15 * (t + 1) := by
  unfold copyWtoY
  let body : RAMStmt := .store arrY (.reg 10) (.load arrW (.reg 10))
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrY → s.arrs a = s₀.arrs a) ∧
    (∀ i : Fin t, i.val < m → s.arrs arrY i.val = (x.exp i).val)
  have hL := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 5
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun i s hilt h10 h11 ⟨hregs, harrs, hy⟩ => by
      have hit : i < t := by simpa [ht] using hilt
      dsimp only [body, Inv, snfMatLoopInv]
      refine storeStep_frame h10 h11 hregs harrs ?_ ?_
      · simp
      intro j hj
      simp only [RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
        RAMState.setReg_arrs, h10]
      by_cases hEq : j.val = i
      · have hj_eq : j = ⟨i, hit⟩ := Fin.ext hEq
        rw [hEq, RAMState.setArr_arrs_same, harrs arrW (by decide), hj_eq]; exact hx ⟨i, hit⟩
      · rw [RAMState.setArr_arrs_ne_idx _ _ hEq]; exact hy j (by omega))
  have hfin : Inv t ((forUpProg 10 11 (.reg regT) body).execPure s₀).1 := by
    simpa [ht] using hL.2.2.1
  have hc : ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ 1 + 6 + t * (5 + 7) := by
    simpa [ht] using hL.2.2.2
  exact ⟨fun i => hfin.2.2 i i.isLt, hfin.1, hfin.2.1,
    by change ((forUpProg 10 11 (.reg regT) body).execPure s₀).2 ≤ _; omega⟩

/-- Specification of `snfSubColModProg`: mirrors `subColMod c₁ c₂ q st` (`c₁ ≠ c₂`, `q < ∏ K`) in
at most `250 * (Nat.log 2 (∏ K) + 2) * (t + 1)²` RAM steps. -/
theorem snfSubColModProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) {c₁ c₂ : Fin t} (hne : c₁ ≠ c₂) {q : ℕ} (hqlt : q < ∏ i : Fin t, K i)
    (s₀ : RAMState) (hSNF : RAMHasSNF st s₀) (hc₁ : s₀.regs regSNFArg1 = c₁.val)
    (hc₂ : s₀.regs regSNFArg2 = c₂.val) (hq : s₀.regs regSNFArgQ = q) :
    RAMHasSNF (subColMod c₁ c₂ q st) (snfSubColModProg.execPure s₀).1 ∧
    (∀ r, r ≠ regExp → (r < 10 ∨ 19 ≤ r) → (snfSubColModProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      (snfSubColModProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfSubColModProg.execPure s₀).2 ≤ 250 * (Nat.log 2 (∏ i : Fin t, K i) + 2) * (t + 1) ^ 2 := by
  obtain ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ := hSNF
  set N := ∏ i : Fin t, K i
  set k := Nat.log 2 N + 1
  have hq2k : q < 2 ^ k := lt_trans hqlt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  have h1 := subColMatLoop_spec st hne q s₀ ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ hc₁ hc₂ hq
  set s1 := (subColMatLoop.execPure s₀).1
  have hs1_t : s1.regs regT = t := by rw [h1.2.1 regT (Or.inl (by decide)), ht]
  have hs1_c1 : s1.regs regSNFArg1 = c₁.val := by rw [h1.2.1 regSNFArg1 (Or.inr (by decide)), hc₁]
  have hs1_b : ∀ j : Fin t, s1.arrs arrBasis (c₁.val * t + j.val) = ((st.basis c₁).exp j).val :=
    fun j => by rw [h1.2.2.1 arrBasis (by decide)]; exact hbas c₁ j
  have h2 := loadBasisToArr_spec regSNFArg1 arrX (by decide) (by decide) c₁ (st.basis c₁) s1
    hs1_t hs1_c1 hs1_b
  set s2 := ((loadBasisToArr regSNFArg1 arrX).execPure s1).1
  have hs2_q : s2.regs regSNFArgQ = q := by
    rw [h2.2.1 regSNFArgQ (Or.inr (by decide)), h1.2.1 regSNFArgQ (Or.inr (by decide)), hq]
  set s3 := s2.setReg regExp q
  have hs3_KL : RAMHasKL K L s3 :=
    ⟨by simp [s3, h2.2.1 regT (Or.inl (by decide)), hs1_t],
     fun i => by simp [s3, h2.2.2.1 arrK (by decide), h1.2.2.1 arrK (by decide), hKa i],
     fun i j => by simp [s3, h2.2.2.1 arrL (by decide), h1.2.2.1 arrL (by decide), hLa i j]⟩
  have hs3_X : RAMHasElem arrX (st.basis c₁) s3 := fun i => by simp [s3, h2.1 i]
  have hs3_B : s3.regs regBits = k := by
    simp [s3, h2.2.1 regBits (Or.inl (by decide)), h1.2.1 regBits (Or.inl (by decide)), hB]
  have h4 := monomialPowProg_spec K L hK (st.basis c₁) q k hq2k s3 hs3_KL hs3_X
    (by simp [s3]) hs3_B
  set s4 := (monomialPowProg.execPure s3).1
  have hs4_t : s4.regs regT = t := by rw [h4.2.1 regT (Or.inl (by decide)), hs3_KL.1]
  have hs4_c2 : s4.regs regSNFArg2 = c₂.val := by
    rw [h4.2.1 regSNFArg2 (Or.inr (by decide)),
      RAMState.setReg_regs_ne _ (by decide : regSNFArg2 ≠ regExp),
      h2.2.1 regSNFArg2 (Or.inr (by decide)), h1.2.1 regSNFArg2 (Or.inr (by decide)), hc₂]
  have hs4_b : ∀ j : Fin t, s4.arrs arrBasis (c₂.val * t + j.val) = ((st.basis c₂).exp j).val :=
    fun j => by
      rw [h4.2.2.1 arrBasis (by decide) (by decide) (by decide) (by decide)]
      simp [s3, h2.2.2.1 arrBasis (by decide), h1.2.2.1 arrBasis (by decide), hbas c₂ j]
  have h5 := loadBasisToArr_spec regSNFArg2 arrX (by decide) (by decide) c₂ (st.basis c₂) s4
    hs4_t hs4_c2 hs4_b
  set s5 := ((loadBasisToArr regSNFArg2 arrX).execPure s4).1
  have hs5_t : s5.regs regT = t := by rw [h5.2.1 regT (Or.inl (by decide)), hs4_t]
  have hs5_W : RAMHasElem arrW (st.basis c₁ ^ q) s5 := fun j => by
    rw [h5.2.2.1 arrW (by decide)]; exact h4.1 j
  have h6 := copyWtoY_spec (st.basis c₁ ^ q) s5 hs5_t hs5_W
  set s6 := (copyWtoY.execPure s5).1
  have hs6_KL : RAMHasKL K L s6 :=
    ⟨by rw [h6.2.1 regT (Or.inl (by decide)), hs5_t],
     fun i => by
       rw [h6.2.2.1 arrK (by decide), h5.2.2.1 arrK (by decide),
         h4.2.2.1 arrK (by decide) (by decide) (by decide) (by decide)]
       exact hs3_KL.2.1 i,
     fun i j => by
       rw [h6.2.2.1 arrL (by decide), h5.2.2.1 arrL (by decide),
         h4.2.2.1 arrL (by decide) (by decide) (by decide) (by decide)]
       exact hs3_KL.2.2 i j⟩
  have hs6_X : RAMHasElem arrX (st.basis c₂) s6 := fun j => by
    rw [h6.2.2.1 arrX (by decide)]; exact h5.1 j
  have h7 := monomialMulProg_spec K L hK (st.basis c₂) (st.basis c₁ ^ q) s6 hs6_KL hs6_X h6.1
  set s7 := (monomialMulProg.execPure s6).1
  have hs7_t : s7.regs regT = t := by rw [h7.2.1 regT (Or.inl (by decide)), hs6_KL.1]
  have hs7_c2 : s7.regs regSNFArg2 = c₂.val := by
    rw [h7.2.1 regSNFArg2 (Or.inr (by decide)), h6.2.1 regSNFArg2 (Or.inr (by decide)),
      h5.2.1 regSNFArg2 (Or.inr (by decide)), hs4_c2]
  have h8 := storeArrToBasis_spec regSNFArg2 arrZ (by decide) (by decide) c₂
    (st.basis c₂ * st.basis c₁ ^ q) s7 hs7_t hs7_c2 h7.1
  set s8 := ((storeArrToBasis regSNFArg2 arrZ).execPure s7).1
  have hexec : snfSubColModProg.execPure s₀ =
      (s8, (subColMatLoop.execPure s₀).2 +
        (((loadBasisToArr regSNFArg1 arrX).execPure s1).2 +
          (2 + ((monomialPowProg.execPure s3).2 +
            (((loadBasisToArr regSNFArg2 arrX).execPure s4).2 +
              ((copyWtoY.execPure s5).2 +
                ((monomialMulProg.execPure s6).2 +
                  ((storeArrToBasis regSNFArg2 arrZ).execPure s7).2))))))) := by
    simp only [snfSubColModProg, ramSeq_cons_cons, ramSeq_singleton, execPure_seq,
      execPure_assign, RAMExpr.eval_reg, RAMExpr.cost_reg]
    have hq' : ((loadBasisToArr regSNFArg1 arrX).execPure (subColMatLoop.execPure s₀).1).1.regs
        regSNFArgQ = q := hs2_q
    rw [hq']
  rw [hexec]
  dsimp only
  have hregs8 : ∀ r, r ≠ regExp → (r < 10 ∨ 19 ≤ r) → s8.regs r = s₀.regs r := by
    intro r hrE hr
    rw [h8.2.1 r (by omega), h7.2.1 r (by omega), h6.2.1 r (by omega), h5.2.1 r (by omega),
      h4.2.1 r hr]
    simp [s3, hrE, h2.2.1 r (by omega), h1.2.1 r (by omega)]
  have harrs8 : ∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      s8.arrs a = s₀.arrs a := by
    intro a hX hY hZ hW hM hBa
    rw [h8.2.2.1 a hBa, h7.2.2.1 a hZ, h6.2.2.1 a hY, h5.2.2.1 a hX,
      h4.2.2.1 a hX hY hZ hW]
    simp [s3, h2.2.2.1 a hX, h1.2.2.1 a hM]
  refine ⟨⟨⟨by rw [hregs8 regT (by decide) (Or.inl (by decide)), ht],
      fun i => by
        rw [harrs8 arrK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hKa i,
      fun i j => by
        rw [harrs8 arrL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hLa i j⟩,
      by rw [hregs8 regN (by decide) (Or.inl (by decide)), hN],
      by rw [hregs8 regBits (by decide) (Or.inl (by decide)), hB],
      fun r c => by
        rw [h8.2.2.1 arrMat (by decide), h7.2.2.1 arrMat (by decide), h6.2.2.1 arrMat (by decide),
          h5.2.2.1 arrMat (by decide),
          h4.2.2.1 arrMat (by decide) (by decide) (by decide) (by decide)]
        simp [s3, h2.2.2.1 arrMat (by decide), h1.1 r c],
      fun c j => by
        rw [h8.1 c j]
        by_cases hc : c = c₂
        · subst hc; simp [subColMod_basis]
        · simp only [hc, ↓reduceIte, subColMod_basis]
          rw [h7.2.2.1 arrBasis (by decide), h6.2.2.1 arrBasis (by decide),
            h5.2.2.1 arrBasis (by decide),
            h4.2.2.1 arrBasis (by decide) (by decide) (by decide) (by decide)]
          simp [s3, h2.2.2.1 arrBasis (by decide), h1.2.2.1 arrBasis (by decide), hbas c j]⟩,
    hregs8, harrs8, ?_⟩
  have hcost : ∀ c₁ c₂ c₄ c₅ c₆ c₇ c₈ : ℕ,
      c₁ ≤ 35 * (t + 1) → c₂ ≤ 17 * (t + 1) → c₄ ≤ 120 * (k + 1) * (t + 1) ^ 2 →
      c₅ ≤ 17 * (t + 1) → c₆ ≤ 15 * (t + 1) → c₇ ≤ 25 * (t + 1) ^ 2 → c₈ ≤ 17 * (t + 1) →
      c₁ + (c₂ + (2 + (c₄ + (c₅ + (c₆ + (c₇ + c₈)))))) ≤
        250 * (Nat.log 2 N + 2) * (t + 1) ^ 2 := by
    intro c₁ c₂ c₄ c₅ c₆ c₇ c₈ hc1 hc2 hc4 hc5 hc6 hc7 hc8
    have h1le : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 (t + 1) (Nat.succ_pos t)
    have htle : t + 1 ≤ (t + 1) ^ 2 := by
      simp [pow_two]
    have h25 : 25 * (t + 1) ^ 2 ≤ 25 * (Nat.log 2 N + 2) * (t + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have h103 : 103 * (t + 1) ^ 2 ≤ 103 * (Nat.log 2 N + 2) * (t + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have h120 : 120 * (k + 1) * (t + 1) ^ 2 = 120 * (Nat.log 2 N + 2) * (t + 1) ^ 2 := rfl
    have h101 : 101 * (t + 1) ≤ 101 * (t + 1) ^ 2 := Nat.mul_le_mul_left 101 htle
    have hsum : 103 * (Nat.log 2 N + 2) * (t + 1) ^ 2 + 25 * (Nat.log 2 N + 2) * (t + 1) ^ 2 +
        120 * (Nat.log 2 N + 2) * (t + 1) ^ 2 ≤ 250 * (Nat.log 2 N + 2) * (t + 1) ^ 2 := by
      calc 103 * (Nat.log 2 N + 2) * (t + 1) ^ 2 + 25 * (Nat.log 2 N + 2) * (t + 1) ^ 2 +
            120 * (Nat.log 2 N + 2) * (t + 1) ^ 2
          = 248 * (Nat.log 2 N + 2) * (t + 1) ^ 2 := by simp only [← add_mul]
        _ ≤ 250 * (Nat.log 2 N + 2) * (t + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  exact hcost _ _ _ _ _ _ _ h1.2.2.2 h2.2.2.2 h4.2.2.2 h5.2.2.2 h6.2.2.2 h7.2.2.2 h8.2.2.2

end Papers.arxiv_2606_23162

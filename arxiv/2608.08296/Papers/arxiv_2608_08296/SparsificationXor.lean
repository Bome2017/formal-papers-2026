module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.SparsificationSub
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Directed-Edge XOR Constraint Construction for Two-Graph Sparsification

This module implements and verifies `twoGraphBuildXorProg`, which constructs the `2 m'`
directed-edge XOR bit-pair constraints (`cu, cv, cwEq, cwNe` in `arr 10..13`) for an induced
subgraph slice `G[A]` in `O(n' + m')` work and `O(1)` depth on a CREW PRAM (`main.tex` L391–419).

## Main definitions

- `twoGraphBuildXorProg`: allocates and fills the `2 m'` directed-edge XOR constraints via
  `parFor` over active vertices `i < n'`.

## Main results

- `eval_twoGraphBuildXorProg`: exact constraint values, strict CREW isolation, `O(n' + m')` work,
  and `O(1)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

private def xorNbrExpr : WExpr :=
  .load 1 (.add (.reg 11) (.reg 15))

private def xorSameSigmaExpr : WExpr :=
  .eq (.reg 9) (.load 5 xorNbrExpr)

private def twoGraphXorSetupProg : PRAMProg :=
  .seq (.setReg 10 (.load 0 (.add (.reg 1) (.reg 14)))) <|
  .seq (.setReg 11 (.load 2 (.reg 10))) <|
  .seq (.setReg 12 (.load 6 (.reg 14))) <|
  .seq (.setReg 13 (.load 7 (.reg 14))) <|
  .seq (.setReg 8 (.load 4 (.reg 10))) <|
  .setReg 9 (.load 5 (.reg 10))

private def twoGraphXorWriteProg : PRAMProg :=
  .seq (.parWrite 15 (.reg 12) (.const 1) 10 (.add (.reg 13) (.reg 15)) (.reg 8)) <|
  .seq (.parWrite 15 (.reg 12) (.const 1) 11 (.add (.reg 13) (.reg 15)) (.load 4 xorNbrExpr)) <|
  .seq (.parWrite 15 (.reg 12) (.const 1) 12 (.add (.reg 13) (.reg 15))
    (.ite xorSameSigmaExpr (.const 0) (.const 1))) <|
  .parWrite 15 (.reg 12) (.const 1) 13 (.add (.reg 13) (.reg 15))
    (.ite xorSameSigmaExpr (.const 1) (.const 0))

/-- Per-vertex `parFor` thread body (`i = reg 14`) populating slots `[edgeOff[i], edgeOff[i+1])`
of `cu, cv, cwEq, cwNe` (`arr 10..13`). -/
private def twoGraphXorVertexProg : PRAMProg :=
  .seq twoGraphXorSetupProg twoGraphXorWriteProg

/-- Allocates `cu, cv, cwEq, cwNe` (`arr 10..13`, length `twoM = reg 2`) and populates all `2 m'`
directed-edge XOR constraints in parallel via `parFor`. -/
def twoGraphBuildXorProg : PRAMProg :=
  .seq (.allocFill 10 15 (.reg 2) (.const 0)) <|
  .seq (.allocFill 11 15 (.reg 2) (.const 0)) <|
  .seq (.allocFill 12 15 (.reg 2) (.const 0)) <|
  .seq (.allocFill 13 15 (.reg 2) (.const 0)) <|
  .parFor 14 (.reg 0) twoGraphXorVertexProg

private theorem eval_twoGraphXorSetupProg {w n n' actStart pCount i off_i : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)} {s : PRAMState}
    (hBound : 16 * (n + inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (hi : i < n') (hpBound : pCount ≤ n)
    (he1 : s.env 1 = actStart) (he14 : s.env 14 = i)
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n')
    (hPair : ∀ v ∈ A, s.mem (s.arrEnv 4) v.1 < pCount ∧ s.mem (s.arrEnv 5) v.1 ≤ 1)
    (hDeg : s.mem (s.arrEnv 6) i =
      inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩)
    (hOff : s.mem (s.arrEnv 7) i = off_i)
    (hOffBound : off_i + inducedDeg G A
      ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ ≤ 2 * inducedEdgeCount G A) :
    let u : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
    let ld := s.mem (s.arrEnv 2) u.1
    let deg := inducedDeg G A u
    ∃ s' R,
      Eval .crew w twoGraphXorSetupProg s s' 14 14 R (fun _ ↦ False) ∧
      s'.mem = s.mem ∧ s'.arrEnv = s.arrEnv ∧
      s'.env 8 = s.mem (s.arrEnv 4) u.1 ∧
      s'.env 9 = s.mem (s.arrEnv 5) u.1 ∧
      s'.env 11 = ld ∧ s'.env 12 = deg ∧ s'.env 13 = off_i ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
        (p.1 = s.arrEnv 2 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        p.1 = s.arrEnv 6 ∨ p.1 = s.arrEnv 7) := by
  intro u ld deg
  have huA : u ∈ A := (hSlice.act_mem u).mpr ⟨i, hi, rfl⟩
  have hn'Le : n' ≤ n := by
    rw [← hSlice.card_eq]; exact le_trans (Finset.card_le_univ A) (by simp)
  have hDelU := hSlice.del_le u huA
  have hPu : s.mem (s.arrEnv 4) u.1 < pCount := (hPair u huA).1
  have hSu : s.mem (s.arrEnv 5) u.1 ≤ 1 := (hPair u huA).2
  change off_i + deg ≤ 2 * inducedEdgeCount G A at hOffBound
  let s1 := s.setReg 10 u.1
  have hE1 : Eval .crew w (.setReg 10 (.load 0 (.add (.reg 1) (.reg 14)))) s s1 4 4
      (fun p ↦ p = (s.arrEnv 0, actStart + i)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load
        (WExpr.fits_add (WExpr.fits_reg (by rw [he1]; omega)) (WExpr.fits_reg (by rw [he14]; omega))
          (by simp [he1, he14]; omega))
        (by
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, he1, he14]
          change u.1 < 2 ^ w; have := u.isLt; omega))
      (by simp [he1, he14, u])
      (by funext p; simp [he1, he14])
  let s2 := s1.setReg 11 ld
  have hE2 : Eval .crew w (.setReg 11 (.load 2 (.reg 10))) s1 s2 2 2
      (fun p ↦ p = (s.arrEnv 2, u.1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [s1]; have := u.isLt; omega))
        (by
          have hEv : (WExpr.reg 10).eval w s1.mem s1.arrEnv s1.env = u.1 := by
            simp [s1]
          rw [hEv]; change ld < 2 ^ w; omega))
      (by simp [s1, ld])
      (by funext p; simp [s1])
  let s3 := s2.setReg 12 deg
  have hE3 : Eval .crew w (.setReg 12 (.load 6 (.reg 14))) s2 s3 2 2
      (fun p ↦ p = (s.arrEnv 6, i)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [s2, s1, he14]; omega))
        (by
          have hEv : (WExpr.reg 14).eval w s2.mem s2.arrEnv s2.env = i := by
            simp [s2, s1, he14]
          rw [hEv]; change s.mem (s.arrEnv 6) i < 2 ^ w; rw [hDeg]; change deg < 2 ^ w; omega))
      (by simp [s2, s1, he14, hDeg, deg, u])
      (by funext p; simp [s2, s1, he14])
  let s4 := s3.setReg 13 off_i
  have hE4 : Eval .crew w (.setReg 13 (.load 7 (.reg 14))) s3 s4 2 2
      (fun p ↦ p = (s.arrEnv 7, i)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [s3, s2, s1, he14]; omega))
        (by simp [s3, s2, s1, he14, hOff]; omega))
      (by simp [s3, s2, s1, he14, hOff])
      (by funext p; simp [s3, s2, s1, he14])
  let s5 := s4.setReg 8 (s.mem (s.arrEnv 4) u.1)
  have hE5 : Eval .crew w (.setReg 8 (.load 4 (.reg 10))) s4 s5 2 2
      (fun p ↦ p = (s.arrEnv 4, u.1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load
        (WExpr.fits_reg (by simp [s4, s3, s2, s1]; have := u.isLt; omega))
        (by simp [s4, s3, s2, s1]; omega))
      (by simp [s4, s3, s2, s1])
      (by funext p; simp [s4, s3, s2, s1])
  let s6 := s5.setReg 9 (s.mem (s.arrEnv 5) u.1)
  have hE6 : Eval .crew w (.setReg 9 (.load 5 (.reg 10))) s5 s6 2 2
      (fun p ↦ p = (s.arrEnv 5, u.1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load
        (WExpr.fits_reg (by simp [s5, s4, s3, s2, s1]; have := u.isLt; omega))
        (by simp [s5, s4, s3, s2, s1]; omega))
      (by simp [s5, s4, s3, s2, s1])
      (by funext p; simp [s5, s4, s3, s2, s1])
  have hTFalse : (fun _ : ArrId × ℕ ↦ False ∨ False ∨ False ∨ False ∨ False ∨ False) =
      fun _ ↦ False := by funext _; simp
  have hFull := Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hE6))))
  rw [hTFalse] at hFull
  refine ⟨s6, _, hFull, rfl, rfl,
    by simp [s6, s5], by simp [s6],
    by simp [s6, s5, s4, s3, s2],
    by simp [s6, s5, s4, s3],
    by simp [s6, s5, s4],
    fun p hp ↦ ?_⟩
  rcases hp with h | h | h | h | h | h
  · rw [h]; exact Or.inl ⟨rfl, by omega, by omega⟩
  · rw [h]; exact Or.inr (Or.inl ⟨rfl, u, huA, rfl⟩)
  · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rw [h]; exact Or.inr (Or.inr (Or.inl ⟨rfl, u, huA, rfl⟩))
  · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, u, huA, rfl⟩)))

private theorem eval_twoGraphXorWriteProg {w n n' actStart pCount off_i : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)} {u : Fin n}
    {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (n + inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (huA : u ∈ A) (hpBound : pCount ≤ n)
    (he8 : s.env 8 = s.mem (s.arrEnv 4) u.1)
    (he9 : s.env 9 = s.mem (s.arrEnv 5) u.1)
    (he11 : s.env 11 = s.mem (s.arrEnv 2) u.1)
    (he12 : s.env 12 = inducedDeg G A u)
    (he13 : s.env 13 = off_i)
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n')
    (hPair : ∀ v ∈ A, s.mem (s.arrEnv 4) v.1 < pCount ∧ s.mem (s.arrEnv 5) v.1 ≤ 1)
    (hOffBound : off_i + inducedDeg G A u ≤ 2 * inducedEdgeCount G A)
    (hArrDisj : ∀ a ∈ [10, 11, 12, 13], ∀ b ∈ [1, 4, 5], s.arrEnv a ≠ s.arrEnv b)
    (hPairDisj : ∀ a ∈ [10, 11, 12, 13], ∀ b ∈ [10, 11, 12, 13], a ≠ b →
      s.arrEnv a ≠ s.arrEnv b) :
    let ld := s.mem (s.arrEnv 2) u.1
    let deg := inducedDeg G A u
    ∃ s' W D R T,
      Eval .crew w twoGraphXorWriteProg s s' W D R T ∧
      (∀ q < deg,
        let nbr := s.mem (s.arrEnv 1) (ld + q)
        s'.mem (s.arrEnv 10) (off_i + q) = s.mem (s.arrEnv 4) u.1 ∧
        s'.mem (s.arrEnv 11) (off_i + q) = s.mem (s.arrEnv 4) nbr ∧
        s'.mem (s.arrEnv 12) (off_i + q) =
          (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 0 else 1) ∧
        s'.mem (s.arrEnv 13) (off_i + q) =
          (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 1 else 0)) ∧
      (∀ p, T p → (p.1 = s.arrEnv 10 ∨ p.1 = s.arrEnv 11 ∨ p.1 = s.arrEnv 12 ∨ p.1 = s.arrEnv 13) ∧
        off_i ≤ p.2 ∧ p.2 < off_i + deg) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 1 ∧ ∃ v ∈ A, s.mem (s.arrEnv 2) v.1 ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 3) v.1) ∨
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1)) ∧
      W ≤ 50 * (deg + 1) ∧ D ≤ 60 := by
  intro ld deg
  have hDelU := hSlice.del_le u huA
  have hDegU : s.mem (s.arrEnv 3) u.1 - ld = deg := hSlice.deg_eq huA
  have hPu : s.mem (s.arrEnv 4) u.1 < pCount := (hPair u huA).1
  have hSu : s.mem (s.arrEnv 5) u.1 ≤ 1 := (hPair u huA).2
  have hNbrSpec : ∀ (st : PRAMState) (q : ℕ), q < deg →
      st.env 9 = s.mem (s.arrEnv 5) u.1 → st.env 11 = ld → st.arrEnv = s.arrEnv →
      (∀ reg ∈ [1, 4, 5], ∀ j, st.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j) →
      let env' := Function.update st.env 15 q
      let nbr := s.mem (s.arrEnv 1) (ld + q)
      xorNbrExpr.Fits w st.mem st.arrEnv env' ∧
      xorNbrExpr.eval w st.mem st.arrEnv env' = nbr ∧
      (WExpr.load 4 xorNbrExpr).Fits w st.mem st.arrEnv env' ∧
      (WExpr.load 4 xorNbrExpr).eval w st.mem st.arrEnv env' = s.mem (s.arrEnv 4) nbr ∧
      xorSameSigmaExpr.Fits w st.mem st.arrEnv env' ∧
      xorSameSigmaExpr.eval w st.mem st.arrEnv env' =
        (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 1 else 0) := by
    intro st q hq h9 h11 hArr hMem
    dsimp only
    set env' := Function.update st.env 15 q
    have hqRd : ld + q < s.mem (s.arrEnv 3) u.1 := by omega
    have hNbrLt : s.mem (s.arrEnv 1) (ld + q) < n := hSlice.adj_lt u huA (ld + q) (by omega) hqRd
    set wV : Fin n := ⟨s.mem (s.arrEnv 1) (ld + q), hNbrLt⟩
    have hwA : wV ∈ A := ((hSlice.adj_mem u huA wV).mpr ⟨ld + q, by omega, hqRd, rfl⟩).1
    have hPw := hPair wV hwA
    have hAddF : (WExpr.add (.reg 11) (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_add (WExpr.fits_reg (by simp [env', h11]; omega))
        (WExpr.fits_reg (by simp [env']; omega)) (by simp [env', h11]; omega)
    have hNbrEv : xorNbrExpr.eval w st.mem st.arrEnv env' = wV.1 := by
      simp [xorNbrExpr, env', h11, hArr, hMem 1 (by decide), wV]
    have hNbrF : xorNbrExpr.Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hAddF (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, env', Function.update_self,
            Function.update_of_ne (by decide : (11 : ℕ) ≠ 15), h11, hArr, hMem 1 (by decide)]
        omega)
    have hL4Ev : (WExpr.load 4 xorNbrExpr).eval w st.mem st.arrEnv env' =
        s.mem (s.arrEnv 4) wV.1 := by
      change st.mem (st.arrEnv 4) (xorNbrExpr.eval w st.mem st.arrEnv env') = _
      rw [hNbrEv, hArr, hMem 4 (by decide)]
    have hL4F : (WExpr.load 4 xorNbrExpr).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hNbrF (by
        rw [hNbrEv, hArr, hMem 4 (by decide)]; have := hPw.1; omega)
    have hL5Ev : (WExpr.load 5 xorNbrExpr).eval w st.mem st.arrEnv env' =
        s.mem (s.arrEnv 5) wV.1 := by
      change st.mem (st.arrEnv 5) (xorNbrExpr.eval w st.mem st.arrEnv env') = _
      rw [hNbrEv, hArr, hMem 5 (by decide)]
    have hL5F : (WExpr.load 5 xorNbrExpr).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hNbrF (by
        rw [hNbrEv, hArr, hMem 5 (by decide)]; have := hPw.2; omega)
    have hEqF : xorSameSigmaExpr.Fits w st.mem st.arrEnv env' :=
      WExpr.fits_eq (by omega) (WExpr.fits_reg (by simp [env', h9]; omega)) hL5F
    have hEqEv : xorSameSigmaExpr.eval w st.mem st.arrEnv env' =
        (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) wV.1 then 1 else 0) := by
      change (if (WExpr.reg 9).eval w st.mem st.arrEnv env' =
          (WExpr.load 5 xorNbrExpr).eval w st.mem st.arrEnv env' then 1 else 0) = _
      rw [hL5Ev]; simp [env', h9]
    exact ⟨hNbrF, hNbrEv, hL4F, hL4Ev, hEqF, hEqEv⟩
  have hIdxFit : ∀ (st : PRAMState) (q : ℕ), q < deg → st.env 13 = off_i →
      (WExpr.add (.reg 13) (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 q) :=
    fun st q hq h13 ↦ WExpr.fits_add (WExpr.fits_reg (by simp [h13]; omega))
      (WExpr.fits_reg (by simp; omega)) (by simp [h13]; omega)
  have hIdxInj : ∀ (st : PRAMState) (q₁ q₂ : ℕ), st.env 13 = off_i →
      (WExpr.add (.reg 13) (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 q₁) =
      (WExpr.add (.reg 13) (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 q₂) →
      q₁ = q₂ := fun st q₁ q₂ h13 hEq ↦ by
    simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), h13] at hEq
    omega
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 12)
      (condExpr := .const 1) (arrReg := 10) (idxExpr := .add (.reg 13) (.reg 15))
      (valExpr := .reg 8) (s := s) (WExpr.fits_reg (by rw [he12]; omega))
      (fun q hq ↦ by
        have hqd : q < deg := by simpa [he12] using hq
        exact ⟨by omega, WExpr.fits_const (by omega),
          fun _ ↦ ⟨hIdxFit s q hqd he13, WExpr.fits_reg (by simp [he8]; omega)⟩⟩)
      (fun q₁ _ q₂ _ _ _ hEq ↦ hIdxInj s q₁ q₂ he13 hEq) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState := { s with mem := mem1 }
  have hs1_12 : s1.env 12 = deg := he12
  have hs1_m : ∀ reg ∈ [1, 4, 5], ∀ j, s1.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ ho1 _ _ (Or.inl (Ne.symm (hArrDisj 10 (by decide) reg hreg)))
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 12)
      (condExpr := .const 1) (arrReg := 11) (idxExpr := .add (.reg 13) (.reg 15))
      (valExpr := .load 4 xorNbrExpr) (s := s1) (WExpr.fits_reg (by rw [hs1_12]; omega))
      (fun q hq ↦ by
        have hqd : q < deg := by simpa [hs1_12] using hq
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨hIdxFit s1 q hqd he13, (hNbrSpec s1 q hqd he9 he11 rfl hs1_m).2.2.1⟩⟩)
      (fun q₁ _ q₂ _ _ _ hEq ↦ hIdxInj s1 q₁ q₂ he13 hEq) with ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState := { s1 with mem := mem2 }
  have hs2_12 : s2.env 12 = deg := he12
  have hs2_m : ∀ reg ∈ [1, 4, 5], ∀ j, s2.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ (ho2 _ _ (Or.inl (Ne.symm (hArrDisj 11 (by decide) reg hreg)))).trans
      (hs1_m reg hreg j)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 12)
      (condExpr := .const 1) (arrReg := 12) (idxExpr := .add (.reg 13) (.reg 15))
      (valExpr := .ite xorSameSigmaExpr (.const 0) (.const 1)) (s := s2)
      (WExpr.fits_reg (by rw [hs2_12]; omega))
      (fun q hq ↦ by
        have hqd : q < deg := by simpa [hs2_12] using hq
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨hIdxFit s2 q hqd he13, WExpr.fits_ite
            (hNbrSpec s2 q hqd he9 he11 rfl hs2_m).2.2.2.2.1
            (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ WExpr.fits_const (by omega))⟩⟩)
      (fun q₁ _ q₂ _ _ _ hEq ↦ hIdxInj s2 q₁ q₂ he13 hEq) with ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  have hs3_12 : s3.env 12 = deg := he12
  have hs3_m : ∀ reg ∈ [1, 4, 5], ∀ j, s3.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ (ho3 _ _ (Or.inl (Ne.symm (hArrDisj 12 (by decide) reg hreg)))).trans
      (hs2_m reg hreg j)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 12)
      (condExpr := .const 1) (arrReg := 13) (idxExpr := .add (.reg 13) (.reg 15))
      (valExpr := .ite xorSameSigmaExpr (.const 1) (.const 0)) (s := s3)
      (WExpr.fits_reg (by rw [hs3_12]; omega))
      (fun q hq ↦ by
        have hqd : q < deg := by simpa [hs3_12] using hq
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨hIdxFit s3 q hqd he13, WExpr.fits_ite
            (hNbrSpec s3 q hqd he9 he11 rfl hs3_m).2.2.2.2.1
            (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ WExpr.fits_const (by omega))⟩⟩)
      (fun q₁ _ q₂ _ _ _ hEq ↦ hIdxInj s3 q₁ q₂ he13 hEq) with ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState := { s3 with mem := mem4 }
  have hReadsNbr : ∀ (st : PRAMState) (q : ℕ) (p : ArrId × ℕ), q < deg →
      st.env 11 = ld → st.arrEnv = s.arrEnv →
      xorNbrExpr.Reads w st.mem st.arrEnv (Function.update st.env 15 q) p →
      p.1 = s.arrEnv 1 ∧ ∃ v ∈ A, s.mem (s.arrEnv 2) v.1 ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 3) v.1 := by
    intro st q p hq h11 hArr hr
    simp only [xorNbrExpr, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
        WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
        Function.update_of_ne (by decide : (11 : ℕ) ≠ 15), h11, hArr, false_or, or_false] at hr
    rw [hr]; exact ⟨rfl, u, huA, by omega, by omega⟩
  have hReadsSame : ∀ (st : PRAMState) (q : ℕ) (p : ArrId × ℕ), q < deg →
      st.env 11 = ld → st.arrEnv = s.arrEnv →
      (∀ j, st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j) →
      xorSameSigmaExpr.Reads w st.mem st.arrEnv (Function.update st.env 15 q) p →
      (p.1 = s.arrEnv 1 ∧ ∃ v ∈ A, s.mem (s.arrEnv 2) v.1 ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 3) v.1) ∨
      (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) := by
    intro st q p hq h11 hArr hm1 hr
    simp only [xorSameSigmaExpr, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
        false_or] at hr
    rcases hr with hr1 | hr5
    · exact Or.inl (hReadsNbr st q p hq h11 hArr hr1)
    · right
      have hNbrEv : xorNbrExpr.eval w st.mem st.arrEnv (Function.update st.env 15 q) =
          s.mem (s.arrEnv 1) (ld + q) := by
        simp [xorNbrExpr, h11, hArr, hm1]
      rw [hr5, hNbrEv, hArr]
      have hqRd : ld + q < s.mem (s.arrEnv 3) u.1 := by omega
      have hLt := hSlice.adj_lt u huA (ld + q) (by omega) hqRd
      exact ⟨rfl, ⟨s.mem (s.arrEnv 1) (ld + q), hLt⟩,
        ((hSlice.adj_mem u huA _).mpr ⟨ld + q, by omega, hqRd, rfl⟩).1, rfl⟩
  have hC1 : (WExpr.load 4 xorNbrExpr).cost = 5 := by decide
  have hC2 : (WExpr.ite xorSameSigmaExpr (.const 0) (.const 1)).cost = 10 := by decide
  have hC3 : (WExpr.ite xorSameSigmaExpr (.const 1) (.const 0)).cost = 10 := by decide
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)), ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hE1v := hw1 q (by simpa [he12] using hq) (by simp)
    have hE2v := hw2 q (by simpa [hs1_12] using hq) (by simp)
    have hE3v := hw3 q (by simpa [hs2_12] using hq) (by simp)
    have hE4v := hw4 q (by simpa [hs3_12] using hq) (by simp)
    have hIdxEv : ∀ st : PRAMState, st.env 13 = off_i →
        (WExpr.add (.reg 13) (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 q) =
          off_i + q := fun st h13 ↦ by
      simp [h13]
    rw [hIdxEv s he13] at hE1v
    rw [hIdxEv s1 he13] at hE2v
    rw [hIdxEv s2 he13] at hE3v
    rw [hIdxEv s3 he13] at hE4v
    have hN1 := hNbrSpec s1 q hq he9 he11 rfl hs1_m
    have hN2 := hNbrSpec s2 q hq he9 he11 rfl hs2_m
    have hN3 := hNbrSpec s3 q hq he9 he11 rfl hs3_m
    refine ⟨?_, ?_, ?_, ?_⟩
    · change mem4 (s.arrEnv 10) (off_i + q) = _
      rw [ho4 _ _ (Or.inl (hPairDisj 10 (by decide) 13 (by decide) (by omega)))]
      change mem3 (s.arrEnv 10) (off_i + q) = _
      rw [ho3 _ _ (Or.inl (hPairDisj 10 (by decide) 12 (by decide) (by omega)))]
      change mem2 (s.arrEnv 10) (off_i + q) = _
      rw [ho2 _ _ (Or.inl (hPairDisj 10 (by decide) 11 (by decide) (by omega)))]
      change mem1 (s.arrEnv 10) (off_i + q) = _
      rw [hE1v]
      simp [he8]
    · change mem4 (s.arrEnv 11) (off_i + q) = _
      rw [ho4 _ _ (Or.inl (hPairDisj 11 (by decide) 13 (by decide) (by omega)))]
      change mem3 (s.arrEnv 11) (off_i + q) = _
      rw [ho3 _ _ (Or.inl (hPairDisj 11 (by decide) 12 (by decide) (by omega)))]
      change mem2 (s.arrEnv 11) (off_i + q) = _
      rw [hE2v]
      exact hN1.2.2.2.1
    · change mem4 (s.arrEnv 12) (off_i + q) = _
      rw [ho4 _ _ (Or.inl (hPairDisj 12 (by decide) 13 (by decide) (by omega)))]
      change mem3 (s.arrEnv 12) (off_i + q) = _
      rw [hE3v]
      change (if xorSameSigmaExpr.eval w s2.mem s2.arrEnv (Function.update s2.env 15 q) ≠ 0
        then 0 else 1) = _
      rw [hN2.2.2.2.2.2]
      by_cases hEq : s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) (ld + q)) <;>
        simp [hEq]
    · change mem4 (s.arrEnv 13) (off_i + q) = _
      rw [hE4v]
      change (if xorSameSigmaExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 q) ≠ 0
        then 1 else 0) = _
      rw [hN3.2.2.2.2.2]
      by_cases hEq : s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) (ld + q)) <;>
        simp [hEq]
  · intro p hp
    rcases hp with h | h | h | h
    · rcases h with ⟨ha, q, hq, _, hIdx⟩
      have hqd : q < deg := by simpa [he12] using hq
      simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), he13] at hIdx
      exact ⟨Or.inl ha, by omega, by omega⟩
    · rcases h with ⟨ha, q, hq, _, hIdx⟩
      have hqd : q < deg := by simpa [hs1_12] using hq
      have hs1_13 : s1.env 13 = off_i := he13
      simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), hs1_13] at hIdx
      exact ⟨Or.inr (Or.inl ha), by omega, by omega⟩
    · rcases h with ⟨ha, q, hq, _, hIdx⟩
      have hqd : q < deg := by simpa [hs2_12] using hq
      have hs2_13 : s2.env 13 = off_i := he13
      simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), hs2_13] at hIdx
      exact ⟨Or.inr (Or.inr (Or.inl ha)), by omega, by omega⟩
    · rcases h with ⟨ha, q, hq, _, hIdx⟩
      have hqd : q < deg := by simpa [hs3_12] using hq
      have hs3_13 : s3.env 13 = off_i := he13
      simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), hs3_13] at hIdx
      exact ⟨Or.inr (Or.inr (Or.inr ha)), by omega, by omega⟩
  · intro p hp
    rcases hp with h | h | h | h
    · rcases h with hr | ⟨_, _, hc | ⟨_, hri | hrv⟩⟩
      · exact False.elim hr
      · exact False.elim hc
      · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hri)
      · exact False.elim hrv
    · rcases h with hr | ⟨q, hq, hc | ⟨_, hri | hrv⟩⟩
      · exact False.elim hr
      · exact False.elim hc
      · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hri)
      · have hqd : q < deg := by simpa [hs1_12] using hq
        simp only [WExpr.reads_load] at hrv
        rcases hrv with h1 | h4
        · exact Or.inl (hReadsNbr s1 q p hqd he11 rfl h1)
        · have hEv := (hNbrSpec s1 q hqd he9 he11 rfl hs1_m).2.1
          rw [h4, hEv]
          have hqRd : ld + q < s.mem (s.arrEnv 3) u.1 := by omega
          have hLt := hSlice.adj_lt u huA (ld + q) (by omega) hqRd
          exact Or.inr (Or.inl ⟨rfl, ⟨s.mem (s.arrEnv 1) (ld + q), hLt⟩,
            ((hSlice.adj_mem u huA _).mpr ⟨ld + q, by omega, hqRd, rfl⟩).1, rfl⟩)
    · rcases h with hr | ⟨q, hq, hc | ⟨_, hri | hrv⟩⟩
      · exact False.elim hr
      · exact False.elim hc
      · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hri)
      · have hqd : q < deg := by simpa [hs2_12] using hq
        rcases hrv with hs | hbr
        · rcases hReadsSame s2 q p hqd he11 rfl (hs2_m 1 (by decide)) hs with h1 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inr h5)
        · split_ifs at hbr <;> exact False.elim hbr
    · rcases h with hr | ⟨q, hq, hc | ⟨_, hri | hrv⟩⟩
      · exact False.elim hr
      · exact False.elim hc
      · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hri)
      · have hqd : q < deg := by simpa [hs3_12] using hq
        rcases hrv with hs | hbr
        · rcases hReadsSame s3 q p hqd he11 rfl (hs3_m 1 (by decide)) hs with h1 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inr h5)
        · split_ifs at hbr <;> exact False.elim hbr
  · have hL0 : (WExpr.reg 12).eval w s.mem s.arrEnv s.env = deg := he12
    have hL1 : (WExpr.reg 12).eval w s1.mem s1.arrEnv s1.env = deg := he12
    have hL2 : (WExpr.reg 12).eval w s2.mem s2.arrEnv s2.env = deg := he12
    have hL3 : (WExpr.reg 12).eval w s3.mem s3.arrEnv s3.env = deg := he12
    rw [hL0, hL1, hL2, hL3, hC1, hC2, hC3]
    simp; omega
  · rw [hC1, hC2, hC3]
    simp

/-- Full specification of `twoGraphBuildXorProg`: constructs the `2 m'` directed-edge XOR
constraints in `arr 10..13` in `O(n' + m')` work and `O(1)` depth on a CREW PRAM. -/
theorem eval_twoGraphBuildXorProg {w n n' actStart pCount : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (hpBound : pCount ≤ n) (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n') (he1 : s.env 1 = actStart)
    (he2 : s.env 2 = 2 * inducedEdgeCount G A) (he6 : s.env 6 = pCount)
    (hFresh : ∀ reg ≤ 7, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hAlloc67 : AllocUnder sc baseNext (s.arrEnv 6) ∧ AllocUnder sc baseNext (s.arrEnv 7))
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n')
    (hPair : ∀ v ∈ A, s.mem (s.arrEnv 4) v.1 < pCount ∧ s.mem (s.arrEnv 5) v.1 ≤ 1)
    (hDeg : ∀ (i : ℕ) (hi : i < n'),
      s.mem (s.arrEnv 6) i =
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩)
    (hOff : ∀ i ≤ n',
      s.mem (s.arrEnv 7) i =
        ∑ j ∈ Finset.range i,
          if hj : j < n' then
            inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + j), hSlice.act_lt j hj⟩
          else 0) :
    ∃ s' W D R T,
      Eval .crew w twoGraphBuildXorProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = actStart ∧ s'.env 2 = 2 * inducedEdgeCount G A ∧
      s'.env 6 = pCount ∧
      (∀ reg ≤ 7, s'.arrEnv reg = s.arrEnv reg) ∧
      (∀ reg ∈ [10, 11, 12, 13], AllocUnder sc baseNext (s'.arrEnv reg)) ∧
      (∀ reg ∈ [10, 11, 12, 13], ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv reg)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (i : ℕ) (hi : i < n'),
        let u : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
        let ld := s.mem (s.arrEnv 2) u.1
        let off_i := s.mem (s.arrEnv 7) i
        ∀ q < inducedDeg G A u,
          let nbr := s.mem (s.arrEnv 1) (ld + q)
          s'.mem (s'.arrEnv 10) (off_i + q) = s.mem (s.arrEnv 4) u.1 ∧
          s'.mem (s'.arrEnv 11) (off_i + q) = s.mem (s.arrEnv 4) nbr ∧
          s'.mem (s'.arrEnv 12) (off_i + q) =
            (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 0 else 1) ∧
          s'.mem (s'.arrEnv 13) (off_i + q) =
            (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 1 else 0)) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
        (p.1 = s.arrEnv 1 ∧ ∃ v ∈ A, s.mem (s.arrEnv 2) v.1 ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 3) v.1) ∨
        (p.1 = s.arrEnv 2 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 180 * (n' + inducedEdgeCount G A + 1) ∧
      D ≤ 100 := by
  have hn'Le : n' ≤ n := by
    rw [← hSlice.card_eq]; exact le_trans (Finset.card_le_univ A) (by simp)
  set m' := inducedEdgeCount G A
  let a10 : ArrId := s.nextArr :: s.scope
  let a11 : ArrId := (s.nextArr + 1) :: s.scope
  let a12 : ArrId := (s.nextArr + 2) :: s.scope
  let a13 : ArrId := (s.nextArr + 3) :: s.scope
  have hA10 : AllocUnder sc baseNext a10 := hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope _)
  have hA11 : AllocUnder sc baseNext a11 :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope _)
  have hA12 : AllocUnder sc baseNext a12 :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope _)
  have hA13 : AllocUnder sc baseNext a13 :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope _)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 10) (var := 15)
      (lenExpr := .reg 2) (initExpr := .const 0) (s := s)
      (WExpr.fits_reg (by rw [he2]; omega))
      (fun q hq ↦ by
        have hqm : q < 2 * m' := by simpa [he2] using hq
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem1, hE1, _, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 10 a10, nextArr := s.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 11) (var := 15)
      (lenExpr := .reg 2) (initExpr := .const 0) (s := s1)
      (WExpr.fits_reg (by simp [s1, he2]; omega))
      (fun q hq ↦ by
        have hqm : q < 2 * m' := by simpa [s1, he2] using hq
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem2, hE2, _, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 11 a11, nextArr := s1.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 12) (var := 15)
      (lenExpr := .reg 2) (initExpr := .const 0) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1, he2]; omega))
      (fun q hq ↦ by
        have hqm : q < 2 * m' := by simpa [s2, s1, he2] using hq
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem3, hE3, _, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 12 a12, nextArr := s2.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 13) (var := 15)
      (lenExpr := .reg 2) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3, s2, s1, he2]; omega))
      (fun q hq ↦ by
        have hqm : q < 2 * m' := by simpa [s3, s2, s1, he2] using hq
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := mem4, arrEnv := Function.update s3.arrEnv 13 a13, nextArr := s3.nextArr + 1 }
  have hs4_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ by
      have h4 := ho4 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 3)))))
      have h3 := ho3 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)))))
      have h2 := ho2 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))
      have h1 := ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))
      exact h4.trans (h3.trans (h2.trans h1))
  have hs4_a7 : ∀ reg ≤ 7, s4.arrEnv reg = s.arrEnv reg := fun reg hreg ↦ by
    simp [s4, s3, s2, s1, Function.update_of_ne (by omega : reg ≠ 13),
      Function.update_of_ne (by omega : reg ≠ 12),
      Function.update_of_ne (by omega : reg ≠ 11),
      Function.update_of_ne (by omega : reg ≠ 10)]
  have hs4_a10 : s4.arrEnv 10 = a10 := by simp [s4, s3, s2, s1]
  have hs4_a11 : s4.arrEnv 11 = a11 := by simp [s4, s3, s2]
  have hs4_a12 : s4.arrEnv 12 = a12 := by simp [s4, s3]
  have hs4_a13 : s4.arrEnv 13 = a13 := by simp [s4]
  have hs4_mem7 : ∀ reg ≤ 7, ∀ j, s4.mem (s4.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ by rw [hs4_a7 reg hreg]; exact hs4_pres _ j (hFresh reg hreg)
  have hs4_slice : SubgraphSlice G A w s4.mem (s4.arrEnv 0) (s4.arrEnv 1) (s4.arrEnv 2)
      (s4.arrEnv 3) actStart n' := by
    refine ⟨fun i hi ↦ by rw [hs4_mem7 0 (by omega)]; exact hSlice.act_lt i hi,
      fun i₁ h₁ i₂ h₂ hEq ↦ by
        rw [hs4_mem7 0 (by omega), hs4_mem7 0 (by omega)] at hEq
        exact hSlice.act_inj i₁ h₁ i₂ h₂ hEq,
      fun v ↦ by simp only [hs4_mem7 0 (by omega)]; exact hSlice.act_mem v,
      fun v hv ↦ by
        rw [hs4_mem7 2 (by omega), hs4_mem7 3 (by omega)]; exact hSlice.del_le v hv,
      fun v hv j h1 h2 ↦ by
        rw [hs4_mem7 2 (by omega)] at h1; rw [hs4_mem7 3 (by omega)] at h2
        rw [hs4_mem7 1 (by omega)]; exact hSlice.adj_lt v hv j h1 h2,
      fun v hv j₁ j₂ h1 h2 h3 h4 hEq ↦ by
        rw [hs4_mem7 2 (by omega)] at h1 h3; rw [hs4_mem7 3 (by omega)] at h2 h4
        rw [hs4_mem7 1 (by omega), hs4_mem7 1 (by omega)] at hEq
        exact hSlice.adj_nodup v hv j₁ j₂ h1 h2 h3 h4 hEq,
      fun v hv u ↦ by
        simp only [hs4_mem7 1 (by omega), hs4_mem7 2 (by omega), hs4_mem7 3 (by omega)]
        exact hSlice.adj_mem v hv u⟩
  let degOf : ℕ → ℕ := fun i ↦
    if hi : i < n' then inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
    else 0
  have hOffMono : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ ≤ n' → s.mem (s.arrEnv 7) i₁ ≤ s.mem (s.arrEnv 7) i₂ :=
    fun i₁ i₂ h12 h2 ↦ by
      rw [hOff i₁ (by omega), hOff i₂ h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12)
        (fun _ _ _ ↦ Nat.zero_le _)
  have hOffStep : ∀ i < n', s.mem (s.arrEnv 7) i + degOf i = s.mem (s.arrEnv 7) (i + 1) :=
    fun i hi ↦ by
      rw [hOff i (by omega), hOff (i + 1) (by omega), Finset.sum_range_succ]
  have hOffEnd : s.mem (s.arrEnv 7) n' = 2 * m' := by
    rw [hOff n' (le_refl n'), ← hSlice.sum_deg_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    simp only [hin, dite_true]
    exact (hSlice.deg_eq ((hSlice.act_mem _).mpr ⟨i, hin, rfl⟩)).symm
  let Post : ℕ → PRAMState → Prop := fun i st ↦
    ∀ (hi : i < n'),
      let u : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
      let ld := s.mem (s.arrEnv 2) u.1
      let off_i := s.mem (s.arrEnv 7) i
      ∀ q < inducedDeg G A u,
        let nbr := s.mem (s.arrEnv 1) (ld + q)
        st.mem a10 (off_i + q) = s.mem (s.arrEnv 4) u.1 ∧
        st.mem a11 (off_i + q) = s.mem (s.arrEnv 4) nbr ∧
        st.mem a12 (off_i + q) =
          (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 0 else 1) ∧
        st.mem a13 (off_i + q) =
          (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 1 else 0)
  let Tb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    (p.1 = a10 ∨ p.1 = a11 ∨ p.1 = a12 ∨ p.1 = a13) ∧
    s.mem (s.arrEnv 7) i ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 7) i + degOf i
  let Rb : ℕ → ArrId × ℕ → Prop := fun _ p ↦
    (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
    (p.1 = s.arrEnv 1 ∧ ∃ v ∈ A, s.mem (s.arrEnv 2) v.1 ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 3) v.1) ∨
    (p.1 = s.arrEnv 2 ∧ ∃ v ∈ A, p.2 = v.1) ∨
    (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
    (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
    p.1 = s.arrEnv 6 ∨ p.1 = s.arrEnv 7
  have hNewNeOld : ∀ a ∈ [10, 11, 12, 13], ∀ b ∈ [1, 4, 5],
      s4.arrEnv a ≠ s4.arrEnv b := fun a ha b hb ↦ by
    have hb7 : b ≤ 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> omega
    rw [hs4_a7 b hb7]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rw [hs4_a10]; exact (AllocUnder.ne_of_not (hFresh b hb7) (AllocUnder.self s.scope _)).symm
    · rw [hs4_a11]
      exact (AllocUnder.ne_of_not (hFresh b hb7)
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))).symm
    · rw [hs4_a12]
      exact (AllocUnder.ne_of_not (hFresh b hb7)
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)))).symm
    · rw [hs4_a13]
      exact (AllocUnder.ne_of_not (hFresh b hb7)
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 3)))).symm
  have hConsNe : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → (k₁ :: s.scope) ≠ (k₂ :: s.scope) :=
    fun _ _ h hEq ↦ h (List.cons.inj hEq).1
  have hNewDisj : ∀ a ∈ [10, 11, 12, 13], ∀ b ∈ [10, 11, 12, 13], a ≠ b →
      s4.arrEnv a ≠ s4.arrEnv b := fun a ha b hb hab ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exact absurd rfl hab
    · rw [hs4_a10, hs4_a11]; exact hConsNe _ _ (by omega)
    · rw [hs4_a10, hs4_a12]; exact hConsNe _ _ (by omega)
    · rw [hs4_a10, hs4_a13]; exact hConsNe _ _ (by omega)
    · rw [hs4_a11, hs4_a10]; exact hConsNe _ _ (by omega)
    · exact absurd rfl hab
    · rw [hs4_a11, hs4_a12]; exact hConsNe _ _ (by omega)
    · rw [hs4_a11, hs4_a13]; exact hConsNe _ _ (by omega)
    · rw [hs4_a12, hs4_a10]; exact hConsNe _ _ (by omega)
    · rw [hs4_a12, hs4_a11]; exact hConsNe _ _ (by omega)
    · exact absurd rfl hab
    · rw [hs4_a12, hs4_a13]; exact hConsNe _ _ (by omega)
    · rw [hs4_a13, hs4_a10]; exact hConsNe _ _ (by omega)
    · rw [hs4_a13, hs4_a11]; exact hConsNe _ _ (by omega)
    · rw [hs4_a13, hs4_a12]; exact hConsNe _ _ (by omega)
    · exact absurd rfl hab
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 14) (countExpr := .reg 0)
      (body := twoGraphXorVertexProg) (s := s4)
      (WExpr.fits_reg (by simp [s4, s3, s2, s1, he0]; omega))
      Post (fun i ↦ 65 * (degOf i + 1)) (fun _ ↦ 80) Rb Tb
      (fun i hi ↦ by
        have hin : i < n' := by simpa [s4, s3, s2, s1, he0] using hi
        let stIn : PRAMState :=
          { s4 with
            env := Function.update s4.env 14 i
            scope := i :: s4.nextArr :: s4.scope
            nextArr := 0 }
        have hEq0 : stIn.mem (stIn.arrEnv 0) (actStart + i) = s.mem (s.arrEnv 0) (actStart + i) :=
          hs4_mem7 0 (by omega) _
        have hOffB : s.mem (s.arrEnv 7) i + inducedDeg G A
            ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hin⟩ ≤ 2 * m' := by
          have h1 := hOffStep i hin
          have h2 := hOffMono (i + 1) n' (by omega) (le_refl n')
          rw [hOffEnd] at h2
          simp only [degOf, hin, dite_true] at h1
          omega
        rcases eval_twoGraphXorSetupProg (w := w) (n := n) (n' := n') (actStart := actStart)
            (pCount := pCount) (i := i) (off_i := s.mem (s.arrEnv 7) i) (G := G) (A := A)
            (s := stIn) hBound hin hpBound (by simp [stIn, s4, s3, s2, s1, he1]) (by simp [stIn])
            hs4_slice
            (fun v hv ↦ by
              rw [show stIn.mem (stIn.arrEnv 4) v.1 = s.mem (s.arrEnv 4) v.1 from
                  hs4_mem7 4 (by omega) v.1,
                show stIn.mem (stIn.arrEnv 5) v.1 = s.mem (s.arrEnv 5) v.1 from
                  hs4_mem7 5 (by omega) v.1]
              exact hPair v hv)
            (by
              rw [show stIn.mem (stIn.arrEnv 6) i = s.mem (s.arrEnv 6) i from
                hs4_mem7 6 (by omega) i]
              simpa [hEq0] using hDeg i hin)
            (hs4_mem7 7 (by omega) i)
            (by simpa [hEq0] using hOffB) with
          ⟨stMid, Rmid, hESet, hMidMem, hMidArr, hMid8, hMid9, hMid11, hMid12, hMid13, hRmid⟩
        set uV : Fin n := ⟨stIn.mem (stIn.arrEnv 0) (actStart + i), hs4_slice.act_lt i hin⟩
        have huA : uV ∈ A := (hs4_slice.act_mem uV).mpr ⟨i, hin, rfl⟩
        rcases eval_twoGraphXorWriteProg (w := w) (n := n) (n' := n') (actStart := actStart)
            (pCount := pCount) (off_i := s.mem (s.arrEnv 7) i) (G := G) (A := A) (u := uV)
            (s := stMid) hw hBound huA hpBound
            (by rw [hMidMem, hMidArr]; exact hMid8)
            (by rw [hMidMem, hMidArr]; exact hMid9)
            (by rw [hMidMem, hMidArr]; exact hMid11)
            hMid12 hMid13
            (by rw [hMidMem, hMidArr]; exact hs4_slice)
            (fun v hv ↦ by
              rw [hMidMem, hMidArr,
                show stIn.mem (stIn.arrEnv 4) v.1 = s.mem (s.arrEnv 4) v.1 from
                  hs4_mem7 4 (by omega) v.1,
                show stIn.mem (stIn.arrEnv 5) v.1 = s.mem (s.arrEnv 5) v.1 from
                  hs4_mem7 5 (by omega) v.1]
              exact hPair v hv)
            (by simpa [uV, hEq0] using hOffB)
            (by rw [hMidArr]; exact hNewNeOld) (by rw [hMidArr]; exact hNewDisj) with
          ⟨stOut, Ww, Dw, Rw, Tw, hEWr, hVals, hTw, hRw, hWw, hDw⟩
        refine ⟨by omega, stOut, 14 + Ww, 14 + Dw, _, _, Eval.seq hESet hEWr, ?_, ?_, by omega,
          ?_, ?_⟩
        · intro hi'
          dsimp only [Post]
          intro q hq
          have hv := hVals q (by simpa [uV, hEq0] using hq)
          have hld : stIn.mem (stIn.arrEnv 2) uV.1 =
              s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) (actStart + i)) := by
            simp only [uV, hEq0]; exact hs4_mem7 2 (by omega) _
          have hnbr : stIn.mem (stIn.arrEnv 1) (stIn.mem (stIn.arrEnv 2) uV.1 + q) =
              s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) (actStart + i)) + q) := by
            rw [hld]; exact hs4_mem7 1 (by omega) _
          have hm4 : ∀ j, stIn.mem (stIn.arrEnv 4) j = s.mem (s.arrEnv 4) j := hs4_mem7 4 (by omega)
          have hm5 : ∀ j, stIn.mem (stIn.arrEnv 5) j = s.mem (s.arrEnv 5) j := hs4_mem7 5 (by omega)
          dsimp only at hv
          rw [hMidMem, hMidArr, show stIn.arrEnv 10 = a10 from hs4_a10,
            show stIn.arrEnv 11 = a11 from hs4_a11, show stIn.arrEnv 12 = a12 from hs4_a12,
            show stIn.arrEnv 13 = a13 from hs4_a13, hnbr, hm4, hm4, hm5, hm5] at hv
          simpa [uV, hEq0] using hv
        · have hDegEq : inducedDeg G A uV = degOf i := by simp [uV, hEq0, degOf, hin]
          rw [hDegEq] at hWw; omega
        · intro p hp
          rcases hp with h1 | h2
          · rcases hRmid p h1 with h | h | h | h | h | h
            · rw [show stIn.arrEnv 0 = s.arrEnv 0 from hs4_a7 0 (by omega)] at h
              exact Or.inl h
            · rw [show stIn.arrEnv 2 = s.arrEnv 2 from hs4_a7 2 (by omega)] at h
              exact Or.inr (Or.inr (Or.inl h))
            · rw [show stIn.arrEnv 4 = s.arrEnv 4 from hs4_a7 4 (by omega)] at h
              exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · rw [show stIn.arrEnv 5 = s.arrEnv 5 from hs4_a7 5 (by omega)] at h
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · rw [show stIn.arrEnv 6 = s.arrEnv 6 from hs4_a7 6 (by omega)] at h
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · rw [show stIn.arrEnv 7 = s.arrEnv 7 from hs4_a7 7 (by omega)] at h
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          · rcases hRw p h2 with h | h | h
            · rw [hMidMem, hMidArr] at h
              rcases h with ⟨ha1, v, hv, h2', h3'⟩
              rw [show stIn.arrEnv 1 = s.arrEnv 1 from hs4_a7 1 (by omega)] at ha1
              rw [hs4_mem7 2 (by omega)] at h2'
              rw [hs4_mem7 3 (by omega)] at h3'
              exact Or.inr (Or.inl ⟨ha1, v, hv, h2', h3'⟩)
            · rw [hMidArr, show stIn.arrEnv 4 = s.arrEnv 4 from hs4_a7 4 (by omega)] at h
              exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · rw [hMidArr, show stIn.arrEnv 5 = s.arrEnv 5 from hs4_a7 5 (by omega)] at h
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · intro p hp
          rcases hp with h1 | h2
          · exact False.elim h1
          · rcases hTw p h2 with ⟨ha, h1', h2'⟩
            rw [hMidArr, show stIn.arrEnv 10 = a10 from hs4_a10,
              show stIn.arrEnv 11 = a11 from hs4_a11, show stIn.arrEnv 12 = a12 from hs4_a12,
              show stIn.arrEnv 13 = a13 from hs4_a13] at ha
            refine ⟨ha, h1', ?_⟩
            simpa [uV, degOf, hin, hEq0] using h2')
      (fun i₁ hi1 i₂ hi2 hne p ⟨h1, h2⟩ ↦ by
        have h1' : i₁ < n' := by simpa [s4, s3, s2, s1, he0] using hi1
        have h2' : i₂ < n' := by simpa [s4, s3, s2, s1, he0] using hi2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hM := hOffMono (i₁ + 1) i₂ (by omega) (by omega)
          have hS := hOffStep i₁ h1'
          omega
        · have hM := hOffMono (i₂ + 1) i₁ (by omega) (by omega)
          have hS := hOffStep i₂ h2'
          omega)
      (fun _ _ _ _ _ p ⟨hR, hT⟩ ↦ by
        have hNew : p.1 = a10 ∨ p.1 = a11 ∨ p.1 = a12 ∨ p.1 = a13 := hT.1
        have hAu : AllocUnder s.scope s.nextArr p.1 := by
          rcases hNew with h | h | h | h <;> rw [h]
          · exact AllocUnder.self s.scope s.nextArr
          · exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1))
          · exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2))
          · exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 3))
        rcases hR with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h | h
        · exact hFresh 0 (by omega) (h ▸ hAu)
        · exact hFresh 1 (by omega) (h ▸ hAu)
        · exact hFresh 2 (by omega) (h ▸ hAu)
        · exact hFresh 4 (by omega) (h ▸ hAu)
        · exact hFresh 5 (by omega) (h ▸ hAu)
        · exact hFresh 6 (by omega) (h ▸ hAu)
        · exact hFresh 7 (by omega) (h ▸ hAu)) with
    ⟨mem5, st, W5, D5, R5, T5, hE5, hPost, hw5, ho5, hW5, hD5, hR5, hT5⟩
  have hCnt : (WExpr.reg 0).eval w s4.mem s4.arrEnv s4.env = n' := he0
  rw [hCnt] at hPost hw5 ho5 hW5 hD5 hR5 hT5
  let s5 : PRAMState := { s4 with mem := mem5, nextArr := s4.nextArr + 1 }
  have hSumW : ∑ i ∈ Finset.range n', 65 * (degOf i + 1) = 65 * (2 * m' + n') := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    have hD : ∑ i ∈ Finset.range n', degOf i = 2 * m' := by
      rw [← hOffEnd, hOff n' (le_refl n')]
    rw [hD]
  have hSupD : (Finset.range n').sup (fun _ ↦ 80) ≤ 80 := Finset.sup_le fun _ _ ↦ le_refl 80
  have hL2 : (WExpr.reg 2).eval w s.mem s.arrEnv s.env = 2 * m' := he2
  have hL2_1 : (WExpr.reg 2).eval w s1.mem s1.arrEnv s1.env = 2 * m' := he2
  have hL2_2 : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = 2 * m' := he2
  have hL2_3 : (WExpr.reg 2).eval w s3.mem s3.arrEnv s3.env = 2 * m' := he2
  refine ⟨s5, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    hsc, by change s.nextArr < s.nextArr + 5; omega,
    he0, he1, he2, he6, hs4_a7,
    fun reg hreg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl
      · exact hs4_a10 ▸ hA10
      · exact hs4_a11 ▸ hA11
      · exact hs4_a12 ▸ hA12
      · exact hs4_a13 ▸ hA13,
    fun reg hreg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl
      · rw [show s5.arrEnv 10 = a10 from hs4_a10]
        change ¬ AllocUnder s.scope (s.nextArr + 5) a10
        exact not_allocUnder_cons_of_lt (by omega)
      · rw [show s5.arrEnv 11 = a11 from hs4_a11]
        change ¬ AllocUnder s.scope (s.nextArr + 5) a11
        exact not_allocUnder_cons_of_lt (by omega)
      · rw [show s5.arrEnv 12 = a12 from hs4_a12]
        change ¬ AllocUnder s.scope (s.nextArr + 5) a12
        exact not_allocUnder_cons_of_lt (by omega)
      · rw [show s5.arrEnv 13 = a13 from hs4_a13]
        change ¬ AllocUnder s.scope (s.nextArr + 5) a13
        exact not_allocUnder_cons_of_lt (by omega),
    fun aid j hAu ↦ by
      have hNone : ∀ i < n', ¬ Tb i (aid, j) := fun i _ ht ↦ by
        rcases ht.1 with h | h | h | h <;> (dsimp only at h; rw [h] at hAu)
        · exact hAu (AllocUnder.self s.scope s.nextArr)
        · exact hAu (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))
        · exact hAu (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)))
        · exact hAu (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 3)))
      exact (ho5 aid j hNone).trans (hs4_pres aid j hAu),
    fun i hi q hq ↦ by
      have hIn : s.mem (s.arrEnv 7) i + q < s.mem (s.arrEnv 7) i + degOf i := by
        simp only [degOf, hi, dite_true]; omega
      have hP := hPost i hi hi q hq
      have h10 := hw5 i hi a10 (s.mem (s.arrEnv 7) i + q) ⟨Or.inl rfl, by omega, hIn⟩
      have h11 := hw5 i hi a11 (s.mem (s.arrEnv 7) i + q) ⟨Or.inr (Or.inl rfl), by omega, hIn⟩
      have h12 := hw5 i hi a12 (s.mem (s.arrEnv 7) i + q)
        ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, hIn⟩
      have h13 := hw5 i hi a13 (s.mem (s.arrEnv 7) i + q)
        ⟨Or.inr (Or.inr (Or.inr rfl)), by omega, hIn⟩
      rw [show s5.arrEnv 10 = a10 from hs4_a10, show s5.arrEnv 11 = a11 from hs4_a11,
        show s5.arrEnv 12 = a12 from hs4_a12, show s5.arrEnv 13 = a13 from hs4_a13]
      change mem5 a10 _ = _ ∧ mem5 a11 _ = _ ∧ mem5 a12 _ = _ ∧ mem5 a13 _ = _
      rw [h10, h11, h12, h13]; exact hP,
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · rw [h.1]; exact hA10
      · rw [h.1]; exact hA11
      · rw [h.1]; exact hA12
      · rw [h.1]; exact hA13
      · rcases hT5 p h with ⟨_, _, ht, _, _⟩
        rcases ht with h | h | h | h <;> rw [h]
        · exact hA10
        · exact hA11
        · exact hA12
        · exact hA13,
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · rcases h with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
      · rcases h with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
      · rcases h with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
      · rcases h with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
      · rcases hR5 p h with hr | ⟨_, _, hrb⟩
        · exact False.elim hr
        · rcases hrb with h0 | h1 | h2 | h4 | h5 | h6 | h7
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h6 ▸ hAlloc67.1)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h7 ▸ hAlloc67.2))))),
    by
      rw [hL2, hL2_1, hL2_2, hL2_3]
      rw [hSumW] at hW5
      simp at hW5 ⊢
      omega,
    by
      simp at hD5 ⊢
      omega⟩

end Papers.arxiv_2608_08296

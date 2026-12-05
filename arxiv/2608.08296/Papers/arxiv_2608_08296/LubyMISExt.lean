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

public import Papers.arxiv_2608_08296.BootstrappingBase
public import Papers.arxiv_2608_08296.Primitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Property (A) Helpers and Isolated-Vertex Resolution for MIS

This module defines the partial-solution and reduced-instance predicates for Maximal Independent
Set (`MISSolValid`, `MISIsInstance`, `MISInstSolValid`), the empty-solution initializer
`misInitSolProg`, the shared per-vertex strict-CREW cut-dominance helper `misVertexCutProg`, and
the isolated-vertex resolution program `misResolveIsoProg` (Section 5, `main.tex` L472–477).

## Main definitions

- `MISSolValid`: validity of a partial MIS indicator on `G[S]` (zero outside `S`).
- `MISIsInstance`: validity of a reduced MIS instance on `H` (a CSR graph).
- `MISInstSolValid`: validity of an MIS indicator `subSol` on all of `H`.
- `misInitSolProg`: initializes an all-zero MIS indicator array for `∅`.
- `misVertexCutProg`: strict-CREW per-vertex check for whether `N_G(v) ∩ U ∩ M = ∅`.
- `misResolveIsoProg`: strict-CREW Property (A1) isolated-vertex resolution.

## Main results

- `eval_misInitSolProg`: exact specification of `misInitSolProg`.
- `eval_misVertexCutProg`: exact specification of `misVertexCutProg`.
- `eval_misResolveIsoProg`: exact specification of `misResolveIsoProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### MIS Predicates -/

/-- A partial Maximal Independent Set indicator on `G[S]` stored in `solArr`: entries are in
`{0, 1}`, vanish outside `S`, form an independent set on `S`, and dominate every `v ∈ S`. -/
@[expose] def MISSolValid {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (mem : Mem) (solArr : ArrId) : Prop :=
  (∀ v : Fin n, mem solArr v.1 ≤ 1) ∧
  (∀ v : Fin n, v ∉ S → mem solArr v.1 = 0) ∧
  (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → mem solArr u.1 = 1 → mem solArr v.1 = 0) ∧
  (∀ v ∈ S, mem solArr v.1 = 0 → ∃ u ∈ S, G.Adj v u ∧ mem solArr u.1 = 1)

/-- A reduced MIS instance on `H`: simply a CSR graph `(hOff, hData)`. -/
@[expose] def MISIsInstance {n' : ℕ} (w : ℕ) (H : SimpleGraph (Fin n')) [DecidableRel H.Adj]
    (mem : Mem) (hOff hData _aux0 _aux1 : ArrId) : Prop :=
  CSRGraph H w mem hOff hData

/-- A valid solution `subSol` to a reduced MIS instance on `H`: a full MIS indicator on `H`. -/
@[expose] def MISInstSolValid {n' : ℕ} (_w : ℕ) (H : SimpleGraph (Fin n'))
    (mem : Mem) (_hOff _hData _aux0 _aux1 subSol : ArrId) : Prop :=
  MISSolValid H Finset.univ mem subSol

/-! ### Empty-Solution Initializer (`misInitSolProg`) -/

/-- Allocates a length-`n` zero-initialized MIS indicator array `arr 0` for `MISSolValid G ∅`. -/
def misInitSolProg : PRAMProg :=
  .allocFill 0 15 (.reg 0) (.const 0)

/-- Exact strict-CREW specification of `misInitSolProg`. -/
theorem eval_misInitSolProg {w n : ℕ} (G : SimpleGraph (Fin n))
    {s : PRAMState} (_hw : 4 ≤ w) (hBound : 64 * (n + 2) < 2 ^ w) (he0 : s.env 0 = n) :
    ∃ s' W D R T,
      Eval .crew w misInitSolProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      MISSolValid G ∅ s'.mem (s'.arrEnv 0) ∧
      (∀ v < n, s'.mem (s'.arrEnv 0) v < 2 ^ w) ∧
      W ≤ 10 * (n + 1) ∧ D ≤ 10 := by
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [he0] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨mem', hE, hW, hO⟩
  set s' : PRAMState :=
    { s with
      mem := mem'
      arrEnv := Function.update s.arrEnv 0 (s.nextArr :: s.scope)
      nextArr := s.nextArr + 1 }
  have hA0 : s'.arrEnv 0 = s.nextArr :: s.scope := by simp [s']
  have hZero : ∀ v < n, s'.mem (s'.arrEnv 0) v = 0 := fun v hv ↦ by
    change mem' (s'.arrEnv 0) v = 0
    rw [hA0, hW v (by rw [WExpr.eval_reg, he0]; exact hv)]; rfl
  refine ⟨s', _, _, _, _, hE, rfl, Nat.lt_succ_self _, by rw [hA0]; exact AllocUnder.self _ _,
    fun aid j hNA ↦ hO aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))),
    ⟨fun v ↦ by rw [hZero v.1 v.isLt]; omega, fun v _ ↦ hZero v.1 v.isLt,
      fun u hu ↦ absurd hu (Finset.notMem_empty u), fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩,
    fun v hv ↦ by rw [hZero v hv]; exact Nat.two_pow_pos w, ?_, ?_⟩
  · rw [show (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n from he0]
    simp; omega
  · simp

/-! ### Shared Strict-CREW Per-Vertex Cut-Dominance Check (`misVertexCutProg`) -/

/-- Strict-CREW helper checking whether vertex `v` (`env 0 = v`) has NO neighbor in `U ∩ M`.
Inputs: `env 0 = v`, `arr 0..3 = [adjOff, adjData, leftDel, solArr]`.
Output: `env 0 = 1` iff `∀ u ∈ U, G.Adj v u → solArr[u] = 0`, else `env 0 = 0`. -/
def misVertexCutProg : PRAMProg :=
  .seq (.setReg 1 (.load 0 (.reg 0))) <|
  .seq (.setReg 2 (.sub (.load 2 (.reg 0)) (.reg 1))) <|
  .seq (.allocFill 4 15 (.reg 2) (.load 3 (.load 1 (.add (.reg 1) (.reg 15))))) <|
  .seq (.call [.reg 2] [4] [3] [5] prefixSumProg) <|
  .setReg 0 (.eq (.reg 3) (.const 0))

/-- Exact strict-CREW specification of `misVertexCutProg`. -/
theorem eval_misVertexCutProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U Wset : Finset (Fin n)} {rightDel listArr : ArrId} {s : PRAMState} {v : Fin n}
    (hw : 4 ≤ w)
    (hBound : 8 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = v.1)
    (_hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U Wset s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      rightDel listArr lo hi)
    (hvW : v ∈ Wset)
    (hSol01 : ∀ u : Fin n, s.mem (s.arrEnv 3) u.1 ≤ 1) :
    let deg := G.degree v
    ∃ s' W D R T,
      Eval .crew w misVertexCutProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        aid = s.arrEnv 0 ∨ aid = s.arrEnv 1 ∨ aid = s.arrEnv 2 ∨
        (aid = s.arrEnv 3 ∧ ∃ hu : j < n, ⟨j, hu⟩ ∈ U) ∨
        AllocUnder s.scope s.nextArr aid) ∧
      s'.env 0 ≤ 1 ∧
      (s'.env 0 = 1 ↔ ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 3) u.1 = 0) ∧
      W ≤ 400 * (deg + 1) ∧
      D ≤ 200 * (Nat.clog 2 (n + 2) + 1) := by
  intro deg
  let vOff := s.mem (s.arrEnv 0) v.1
  let cutDeg := s.mem (s.arrEnv 2) v.1 - vOff
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hStep := hCut.csr.off_succ v
  have hdb := hCut.del_bounds v
  have hOffV1 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * G.edgeFinset.card :=
    hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n)
  have hDegLeN : deg ≤ n := le_of_lt (by simpa using G.degree_lt_card_verts v)
  have hCutLeDeg : cutDeg ≤ deg := by omega
  have hCutNbr : ∀ t < cutDeg,
      ∃ hu : s.mem (s.arrEnv 1) (vOff + t) < n,
        ⟨s.mem (s.arrEnv 1) (vOff + t), hu⟩ ∈ U := fun t ht ↦
    (hCut.cut_mem v hvW (vOff + t) (by omega) (by omega)).mp (by omega)
  -- Step 1: `reg 1 := adjOff[v]`
  let s1 := s.setReg 1 vOff
  have hE1 : Eval .crew w (.setReg 1 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; have := v.isLt; omega))
        (by rw [WExpr.eval_reg, he0]; omega))
      (by simp [he0, vOff]) (by funext q; rfl)
  -- Step 2: `reg 2 := leftDel[v] - reg 1 = cutDeg`
  let s2 := s1.setReg 2 cutDeg
  have hs1E0 : s1.env 0 = v.1 := by simp [s1, he0]
  have hs1E1 : s1.env 1 = vOff := by simp [s1]
  have hE2 : Eval .crew w (.setReg 2 (.sub (.load 2 (.reg 0)) (.reg 1))) s1 s2 4 4 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load (WExpr.fits_reg (by rw [hs1E0]; have := v.isLt; omega))
          (by simp only [WExpr.eval_reg, hs1E0]; change s.mem (s.arrEnv 2) v.1 < 2 ^ w; omega))
        (WExpr.fits_reg (by rw [hs1E1]; omega)))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub, hs1E0,
          hs1E1]; rfl) (by funext q; rfl)
  have hs2E1 : s2.env 1 = vOff := by simp [s2, hs1E1]
  have hs2E2 : s2.env 2 = cutDeg := by simp [s2]
  -- Step 3: `allocFill 4` (`cutBits[t] := solArr[adjData[vOff + t]]`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 15)
      (lenExpr := .reg 2) (initExpr := .load 3 (.load 1 (.add (.reg 1) (.reg 15)))) (s := s2)
      (WExpr.fits_reg (by rw [hs2E2]; omega))
      (fun t ht ↦ by
        have htc : t < cutDeg := by simpa [hs2E2] using ht
        rcases hCutNbr t htc with ⟨hu, _⟩
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp [hs2E1]; omega))
              (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self,
                  Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs2E1]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs2E1]
                change s.mem (s.arrEnv 1) (vOff + t) < 2 ^ w; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs2E1]
              change s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1) (vOff + t)) < 2 ^ w
              have h01 := hSol01 ⟨s.mem (s.arrEnv 1) (vOff + t), hu⟩
              dsimp only at h01; omega)⟩) with
    ⟨mem3, hE3, hW3, _⟩
  set s3 : PRAMState :=
    { s2 with
      mem := mem3
      arrEnv := Function.update s2.arrEnv 4 (s2.nextArr :: s2.scope)
      nextArr := s2.nextArr + 1 }
  have hs3Sc : s3.scope = s.scope := rfl
  have hs3Nx : s3.nextArr = s.nextArr + 1 := rfl
  have hs3A4 : s3.arrEnv 4 = s.nextArr :: s.scope := by simp [s3, s2, s1]
  have hs3Bits : ∀ t < cutDeg,
      s3.mem (s3.arrEnv 4) t = s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1) (vOff + t)) := fun t ht ↦ by
    change mem3 (s3.arrEnv 4) t = _
    rw [hs3A4, show s.nextArr :: s.scope = s2.nextArr :: s2.scope from rfl,
      hW3 t (by simpa [hs2E2] using ht)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs2E1]; rfl
  -- Step 4: `call prefixSumProg` on `cutBits`
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ ([WExpr.reg 2].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([4].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = cutDeg := by
    change WExpr.eval w s3.mem s3.arrEnv s3.env (.reg 2) = cutDeg; exact hs2E2
  have hSumLe : ∑ t ∈ Finset.range cutDeg, s3.mem (s3.arrEnv 4) t ≤ cutDeg := by
    calc ∑ t ∈ Finset.range cutDeg, s3.mem (s3.arrEnv 4) t
        ≤ ∑ _t ∈ Finset.range cutDeg, 1 := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htc := Finset.mem_range.mp ht
          rcases hCutNbr t htc with ⟨hu, _⟩
          rw [hs3Bits t htc]; exact hSol01 ⟨s.mem (s.arrEnv 1) (vOff + t), hu⟩
      _ = cutDeg := by simp
  rcases eval_prefixSumProg (w := w) (s := sc4) hw (by rw [hsc4_0]; omega)
      (by rw [hsc4_0]; change ∑ t ∈ Finset.range cutDeg, s3.mem (s3.arrEnv 4) t < 2 ^ w; omega) with
    ⟨sb4, W4, D4, R4, T4, hEb4, _, _, _, hTb4, hRb4, hsb4E0, _, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2]) (arrArgs := [4])
    (retRegs := [3]) (retArrs := [5]) (body := prefixSumProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by change s2.env 2 < 2 ^ w; rw [hs2E2]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [3] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [5] ((List.range 1).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  set total := ∑ t ∈ Finset.range cutDeg, s3.mem (s3.arrEnv 4) t
  have hs4E3 : s4.env 3 = total := by
    change sb4.env 0 = total; rw [hsb4E0, hsc4_0]; rfl
  -- Step 5: `reg 0 := (reg 3 == 0)`
  let s5 := s4.setReg 0 (if total = 0 then 1 else 0)
  have hE5 : Eval .crew w (.setReg 0 (.eq (.reg 3) (.const 0))) s4 s5 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_eq (by omega) (WExpr.fits_reg (by rw [hs4E3]; omega))
        (WExpr.fits_const (c := 0) (by omega)))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_eq,
          hs4E3]) (by funext q; rfl)
  have hZeroIff : total = 0 ↔ ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 3) u.1 = 0 := by
    rw [show total = ∑ t ∈ Finset.range cutDeg, s3.mem (s3.arrEnv 4) t from rfl,
      Finset.sum_eq_zero_iff]
    constructor
    · intro hAll u huU hadj
      rcases hCut.csr.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
      have hjLt : j < s.mem (s.arrEnv 2) v.1 :=
        (hCut.cut_mem v hvW j hj1 hj2).mpr ⟨hjd.symm ▸ u.isLt, by simpa [hjd] using huU⟩
      have h0 := hAll (j - vOff) (Finset.mem_range.mpr (by omega))
      rw [hs3Bits (j - vOff) (by omega), Nat.add_sub_of_le hj1, hjd] at h0
      exact h0
    · intro hAll t ht
      have htc := Finset.mem_range.mp ht
      rcases hCutNbr t htc with ⟨hu, huU⟩
      have hadj : G.Adj v ⟨s.mem (s.arrEnv 1) (vOff + t), hu⟩ :=
        (hCut.csr.adj_mem v (vOff + t) (by omega) (by omega)).2
      rw [hs3Bits t htc]
      exact hAll ⟨s.mem (s.arrEnv 1) (vOff + t), hu⟩ huU hadj
  refine ⟨s5, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hCall4 hE5))),
    rfl, by change s.nextArr < s.nextArr + 1 + 1; omega,
    fun aid j hT ↦ by
      simp only [false_or, or_false] at hT
      rcases hT with ⟨rfl, _⟩ | hT4
      · exact AllocUnder.self _ _
      · exact AllocUnder.mono (by omega) (hs3Sc ▸ AllocUnder.of_child (hTb4 aid j hT4)),
    fun aid j hR ↦ by
      rcases hR with h1 | h2 | h3 | h4 | h5
      · simp only [WExpr.reads_reg, WExpr.reads_load,
          false_or] at h1; exact Or.inl (congrArg Prod.fst h1)
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, s1, PRAMState.setReg_mem,
          PRAMState.setReg_env, PRAMState.setReg_arrEnv, or_false, false_or] at h2
        exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h2)))
      · rcases h3 with h3a | ⟨t, ht, h3b⟩
        · simp at h3a
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
            WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs2E1, or_false, false_or] at h3b
          rcases h3b with hEq | hEq
          · exact Or.inr (Or.inl (congrArg Prod.fst hEq))
          · rcases Prod.mk.inj hEq with ⟨hA, hJ⟩
            have htc : t < cutDeg := by simpa [hs2E2] using ht
            change j = s.mem (s.arrEnv 1) (vOff + t) at hJ
            subst hJ
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hCutNbr t htc⟩)))
      · rcases h4 with ⟨e, he, h4a⟩ | h4b
        · simp only [List.mem_singleton] at he; subst he; simp at h4a
        · rcases hRb4 aid j h4b with ⟨hEq, _⟩ | hCh
          · change aid = s3.arrEnv 4 at hEq
            rw [hEq, hs3A4]; exact Or.inr (Or.inr (Or.inr (Or.inr (AllocUnder.self _ _))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (AllocUnder.mono (by omega) (hs3Sc ▸ AllocUnder.of_child hCh)))))
      · simp at h5,
    by change (if total = 0 then 1 else 0) ≤ 1; split_ifs <;> omega,
    by change (if total = 0 then 1 else 0) = 1 ↔ _; rw [← hZeroIff]
       by_cases ht : total = 0 <;> simp [ht],
    ?_, ?_⟩
  · rw [hsc4_0] at hW4
    have hL2 : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = cutDeg := hs2E2
    rw [hL2]
    simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    have hM : max 1 cutDeg ≤ deg + 1 := max_le (by omega) (by omega)
    have hW4' : W4 ≤ 360 * (cutDeg + 1) := hW4
    omega
  · rw [hsc4_0] at hD4
    simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil]
    have hC : Nat.clog 2 cutDeg ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have hD4' : D4 ≤ 160 * (Nat.clog 2 cutDeg + 1) := hD4
    omega

/-! ### Property (A1): Strict-CREW Isolated-Vertex Resolution (`misResolveIsoProg`) -/

/-- Strict-CREW Property (A1) program resolving an independent set `W_iso` of isolated vertices
against cut `(U, W_iso)`.
Inputs: `env 0..2 = [n, lo, hi]`, `arr 0..4 = [adjOff, adjData, leftDel, isoData, solArr]`. -/
def misResolveIsoProg : PRAMProg :=
  .seq (.setReg 3 (.sub (.reg 2) (.reg 1))) <|
  .parFor 10 (.reg 3)
    (.seq (.setReg 11 (.load 3 (.add (.reg 1) (.reg 10)))) <|
     .seq (.call [.reg 11] [0, 1, 2, 4] [12] [] misVertexCutProg) <|
     .parWrite 15 (.const 1) (.const 1) 4 (.reg 11) (.reg 12))

/-- Exact strict-CREW specification of `misResolveIsoProg`, matching
`ExtendableGraphProblem.resolveIso_spec`. -/
theorem eval_misResolveIsoProg {w n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W_iso : Finset (Fin n)) {rightDel : ArrId} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (_he0 : s.env 0 = n) (he1 : s.env 1 = lo) (he2 : s.env 2 = hi)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hNe4 : ∀ r ∈ [0, 1, 2, 3], s.arrEnv r ≠ s.arrEnv 4)
    (hCut : OrderedCutAccess G w U W_iso s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) rightDel
      (s.arrEnv 3) lo hi)
    (hIso : ∀ v ∈ W_iso, s.mem (s.arrEnv 2) v.1 = s.mem rightDel v.1)
    (hSolU : MISSolValid G U s.mem (s.arrEnv 4))
    (hSolFit : ∀ v < n, s.mem (s.arrEnv 4) v < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w misResolveIsoProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 4 →
        s'.mem aid j = s.mem aid j) ∧
      MISSolValid G (U ∪ W_iso) s'.mem (s.arrEnv 4) ∧
      (∀ v < n, s'.mem (s.arrEnv 4) v < 2 ^ w) ∧
      W ≤ 500 * (∑ v ∈ W_iso, (1 + G.degree v) + 1) ∧
      D ≤ 300 * Nat.clog 2 (n + 2) + 300 + 1 := by
  have hSl := hCut.slice_le
  set k := hi - lo
  let s1 := s.setReg 3 k
  have hE1 : Eval .crew w (.setReg 3 (.sub (.reg 2) (.reg 1))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by rw [he2]; omega)) (WExpr.fits_reg (by rw [he1]; omega)))
      (by simp [he1, he2, k]) (by funext q; rfl)
  let body := PRAMProg.seq (.setReg 11 (.load 3 (.add (.reg 1) (.reg 10))))
    (.seq (.call [.reg 11] [0, 1, 2, 4] [12] [] misVertexCutProg)
      (.parWrite 15 (.const 1) (.const 1) 4 (.reg 11) (.reg 12)))
  let Post : ℕ → PRAMState → Prop := fun i stI ↦
    ∃ hv : s.mem (s.arrEnv 3) (lo + i) < n,
      let v : Fin n := ⟨s.mem (s.arrEnv 3) (lo + i), hv⟩
      stI.mem (s.arrEnv 4) v.1 ≤ 1 ∧
      (stI.mem (s.arrEnv 4) v.1 = 1 ↔ ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 4) u.1 = 0)
  let Wb : ℕ → ℕ := fun i ↦
    if hi' : i < k then
      450 * (G.degree
        ⟨s.mem (s.arrEnv 3) (lo + i), hCut.list_lt (lo + i) (by omega) (by omega)⟩ + 1)
    else 0
  let Db : ℕ → ℕ := fun _ ↦ 200 * (Nat.clog 2 (n + 2) + 1) + 30
  let Rb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    p.1 = s.arrEnv 0 ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
    (p.1 = s.arrEnv 4 ∧ ∃ hu : p.2 < n, ⟨p.2, hu⟩ ∈ U) ∨
    AllocUnder (i :: s.nextArr :: s.scope) 0 p.1
  let Tb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    (p.1 = s.arrEnv 4 ∧ p.2 = s.mem (s.arrEnv 3) (lo + i)) ∨
    AllocUnder (i :: s.nextArr :: s.scope) 0 p.1
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 10) (countExpr := .reg 3)
      (body := body) (s := s1) (WExpr.fits_reg (by simp [s1]; omega))
      Post Wb Db Rb Tb
      (fun i hi' ↦ by
        have hik : i < k := by simpa [s1] using hi'
        have hvLt : s.mem (s.arrEnv 3) (lo + i) < n := hCut.list_lt (lo + i) (by omega) (by omega)
        let v : Fin n := ⟨s.mem (s.arrEnv 3) (lo + i), hvLt⟩
        have hvW : v ∈ W_iso := (hCut.list_mem v).mpr ⟨lo + i, by omega, by omega, rfl⟩
        refine ⟨by omega, ?_⟩
        let st0 : PRAMState :=
          { s1 with
            env := Function.update s1.env 10 i
            scope := i :: s1.nextArr :: s1.scope
            nextArr := 0 }
        have hst0E1 : st0.env 1 = lo := by simp [st0, s1, he1]
        have hst0E10 : st0.env 10 = i := by simp [st0]
        let st1 := st0.setReg 11 v.1
        have hSt1 : Eval .crew w (.setReg 11 (.load 3 (.add (.reg 1) (.reg 10))))
            st0 st1 4 4 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by rw [hst0E1]; omega))
                (WExpr.fits_reg (by rw [hst0E10]; omega))
                (by simp only [WExpr.eval_reg, hst0E1, hst0E10]; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hst0E1, hst0E10]
                  change s.mem (s.arrEnv 3) (lo + i) < 2 ^ w; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                hst0E1, hst0E10]; rfl)
            (by funext q; rfl)
        let sc2 : PRAMState :=
          { mem := st1.mem
            env := fun q ↦ ([WExpr.reg 11].map (WExpr.eval w st1.mem st1.arrEnv st1.env)).getD q 0
            arrEnv := fun q ↦ st1.arrEnv ([0, 1, 2, 4].getD q 0)
            scope := st1.nextArr :: st1.scope
            nextArr := 0 }
        have hsc2_0 : sc2.env 0 = v.1 := by
          simp only [sc2, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, st1,
              PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
              Function.update_self]
        rcases eval_misVertexCutProg (w := w) (G := G) (U := U) (Wset := W_iso)
            (rightDel := rightDel) (listArr := s.arrEnv 3) (s := sc2) (v := v)
            hw (by omega) hsc2_0
            (fun r hr hA ↦ by
              have hL : AllocUnder s.scope s.nextArr (sc2.arrEnv r) :=
                AllocUnder.of_parChild (AllocUnder.of_child hA)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact hFresh 0 (by decide) hL
              · exact hFresh 1 (by decide) hL
              · exact hFresh 2 (by decide) hL
              · exact hFresh 4 (by decide) hL)
            hCut hvW hSolU.1 with
          ⟨sb2, W2, D2, R2, T2, hEb2, _, _, hTb2, hRb2, hBit01, hBitIff, hW2, hD2⟩
        have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 11])
          (arrArgs := [0, 1, 2, 4]) (retRegs := [12]) (retArrs := [])
          (body := misVertexCutProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he
            exact WExpr.fits_reg (by simp [st1]; omega)) hEb2
        set st2 : PRAMState :=
          { st1 with
            mem := sb2.mem
            env := writeRegs st1.env [12] ((List.range 1).map sb2.env)
            arrEnv := writeRegs st1.arrEnv [] ((List.range 0).map sb2.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hst2A4 : st2.arrEnv 4 = s.arrEnv 4 := rfl
        have hst2E11 : st2.env 11 = v.1 := by
          simp [st2, List.range_one, st1]
        have hst2E12 : st2.env 12 = sb2.env 0 := by simp [st2, List.range_one]
        rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15)
            (countExpr := .const 1) (condExpr := .const 1) (arrReg := 4) (idxExpr := .reg 11)
            (valExpr := .reg 12) (s := st2) (WExpr.fits_const (c := 1) (by omega))
            (fun t ht ↦ by
              have ht0 : t = 0 := by simp at ht; omega
              exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
                ⟨WExpr.fits_reg (by simp [hst2E11]; omega),
                 WExpr.fits_reg (by simp [hst2E12]; omega)⟩⟩)
            (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by
              simp at ht₁ ht₂; omega) with
          ⟨mem3, hE3, hWr3, _⟩
        set st3 : PRAMState := { st2 with mem := mem3 }
        have hWrV : st3.mem (s.arrEnv 4) v.1 = sb2.env 0 := by
          have hw3 := hWr3 0 (by simp) (by simp)
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (11 : ℕ) ≠ 15),
              Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst2E11, hst2E12, hst2A4] at hw3
          exact hw3
        refine ⟨st3, _, _, _, _, Eval.seq hSt1 (Eval.seq hCall2 hE3),
          ⟨hvLt, by rw [hWrV]; exact hBit01, by rw [hWrV]; exact hBitIff⟩,
          by simp only [Wb, hik, ↓reduceDIte, WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
             have hW2' : W2 ≤ 400 * (G.degree ⟨s.mem (s.arrEnv 3) (lo + i), hvLt⟩ + 1) := hW2
             omega,
          by simp only [Db, WExpr.cost_const, WExpr.cost_reg, List.map_cons, List.map_nil,
              List.foldr_cons, List.foldr_nil]
             omega,
          fun p hp ↦ by
            rcases hp with h1 | (⟨e, he, h2a⟩ | h2b) | h3
            · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, st0, s1,
                PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv, or_false,
                false_or]
                at h1
              exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Prod.fst h1))))
            · simp only [List.mem_singleton] at he; subst he; simp at h2a
            · rcases hRb2 p.1 p.2 h2b with h | h | h | ⟨h, hu⟩ | hCh
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hu⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (AllocUnder.of_child hCh)))))
            · rcases h3 with h3a | ⟨t, _, h3b | ⟨_, h3c | h3d⟩⟩
              · simp at h3a
              · simp at h3b
              · simp at h3c
              · simp at h3d,
          fun p hp ↦ by
            simp only [false_or] at hp
            rcases hp with hT2 | ⟨hA, t, _, _, hIdx⟩
            · exact Or.inr (AllocUnder.of_child (hTb2 p.1 p.2 hT2))
            · simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (11 : ℕ) ≠ 15), hst2E11]
                at hIdx
              exact Or.inl ⟨hst2A4 ▸ hA, hIdx.symm⟩⟩)
      (fun t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩ ↦ by
        have h1k : t₁ < k := by simpa [s1] using ht₁
        have h2k : t₂ < k := by simpa [s1] using ht₂
        rcases h1 with ⟨ha1, hp1⟩ | hAl1 <;> rcases h2 with ⟨ha2, hp2⟩ | hAl2
        · have := hCut.list_nodup (lo + t₁) (lo + t₂) (by omega) (by omega) (by omega) (by omega)
            (hp1.symm.trans hp2)
          omega
        · exact hFresh 4 (by decide) (ha1 ▸ AllocUnder.of_parChild hAl2)
        · exact hFresh 4 (by decide) (ha2 ▸ AllocUnder.of_parChild hAl1)
        · exact not_allocUnder_both_of_ne hne ⟨hAl1, hAl2⟩)
      (fun t₁ _ t₂ ht₂ hne p ⟨hR, hT⟩ ↦ by
        have h2k : t₂ < k := by simpa [s1] using ht₂
        rcases hT with ⟨ha, hp⟩ | hAl2
        · rcases hR with h0 | h1 | h2 | h3 | ⟨_, hu, huU⟩ | hAl1
          · exact hNe4 0 (by decide) (h0.symm.trans ha)
          · exact hNe4 1 (by decide) (h1.symm.trans ha)
          · exact hNe4 2 (by decide) (h2.symm.trans ha)
          · exact hNe4 3 (by decide) (h3.symm.trans ha)
          · have hInW : (⟨p.2, hu⟩ : Fin n) ∈ W_iso :=
              (hCut.list_mem ⟨p.2, hu⟩).mpr ⟨lo + t₂, by omega, by omega, hp.symm⟩
            exact Finset.disjoint_left.mp hCut.disj huU hInW
          · exact hFresh 4 (by decide) (ha ▸ AllocUnder.of_parChild hAl1)
        · rcases hR with h0 | h1 | h2 | h3 | ⟨h4, _⟩ | hAl1
          · exact hFresh 0 (by decide) (h0 ▸ AllocUnder.of_parChild hAl2)
          · exact hFresh 1 (by decide) (h1 ▸ AllocUnder.of_parChild hAl2)
          · exact hFresh 2 (by decide) (h2 ▸ AllocUnder.of_parChild hAl2)
          · exact hFresh 3 (by decide) (h3 ▸ AllocUnder.of_parChild hAl2)
          · exact hFresh 4 (by decide) (h4 ▸ AllocUnder.of_parChild hAl2)
          · exact not_allocUnder_both_of_ne hne ⟨hAl1, hAl2⟩) with
    ⟨mem', stF, Wp, Dp, _, _, hEp, hPost, hWr, hOth, hWp, hDp, _, _⟩
  set s' : PRAMState := { s1 with mem := mem', nextArr := s1.nextArr + 1 }
  have hSolNotW : ∀ v : Fin n, v ∉ W_iso →
      s'.mem (s.arrEnv 4) v.1 = s.mem (s.arrEnv 4) v.1 := fun v hvNW ↦
    hOth (s.arrEnv 4) v.1 fun i hi' hT ↦ by
      have hik : i < k := by simpa [s1] using hi'
      rcases hT with ⟨_, hEq⟩ | hAl
      · exact hvNW ((hCut.list_mem v).mpr ⟨lo + i, by omega, by omega, hEq.symm⟩)
      · exact hFresh 4 (by decide) (AllocUnder.of_parChild hAl)
  have hSolU_eq : ∀ u ∈ U, s'.mem (s.arrEnv 4) u.1 = s.mem (s.arrEnv 4) u.1 := fun u huU ↦
    hSolNotW u (Finset.disjoint_left.mp hCut.disj huU)
  have hSolW_spec : ∀ v ∈ W_iso,
      s'.mem (s.arrEnv 4) v.1 ≤ 1 ∧
      (s'.mem (s.arrEnv 4) v.1 = 1 ↔ ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 4) u.1 = 0) :=
    fun v hvW ↦ by
      rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
      have hi : idx - lo < (WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env := by
        simp [s1]; omega
      have hlo : lo + (idx - lo) = idx := by omega
      rcases hPost (idx - lo) hi with ⟨hvLt, h01, hIff⟩
      have hvEq : (⟨s.mem (s.arrEnv 3) (lo + (idx - lo)), hvLt⟩ : Fin n) = v :=
        Fin.ext (show s.mem (s.arrEnv 3) (lo + (idx - lo)) = v.1 by rw [hlo]; exact hEq)
      have hMemEq : s'.mem (s.arrEnv 4) v.1 = (stF (idx - lo)).mem (s.arrEnv 4) v.1 :=
        hWr (idx - lo) hi (s.arrEnv 4) v.1 (Or.inl ⟨rfl, by rw [hlo]; exact hEq.symm⟩)
      rw [hMemEq, ← hvEq]; exact ⟨h01, hIff⟩
  have hNoIsoAdj : ∀ u ∈ W_iso, ∀ v ∈ W_iso, ¬ G.Adj u v := fun u huW v hvW hadj ↦ by
    rcases hCut.csr.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
    have hInt := (hCut.internal_mem u huW j hj1 hj2).mpr
      ⟨hjd.symm ▸ v.isLt, by simpa [hjd] using hvW⟩
    have hEqLR := hIso u huW
    omega
  refine ⟨s', _, _, _, _, Eval.seq hE1 hEp, rfl, by change s.nextArr ≤ s.nextArr + 1; omega,
    fun aid j hNA hne4 ↦ hOth aid j fun i _ hT ↦ by
      rcases hT with ⟨hA, _⟩ | hAl
      · exact hne4 hA
      · exact hNA (AllocUnder.of_parChild hAl),
    ⟨fun v ↦ by
      by_cases hvW : v ∈ W_iso
      · exact (hSolW_spec v hvW).1
      · rw [hSolNotW v hvW]; exact hSolU.1 v,
     fun v hv ↦ by
      rw [Finset.mem_union, not_or] at hv
      rw [hSolNotW v hv.2]; exact hSolU.2.1 v hv.1,
     fun u hu v hv hadj hu1 ↦ by
      rcases Finset.mem_union.mp hu with huU | huW <;>
        rcases Finset.mem_union.mp hv with hvU | hvW
      · rw [hSolU_eq u huU] at hu1; rw [hSolU_eq v hvU]; exact hSolU.2.2.1 u huU v hvU hadj hu1
      · rw [hSolU_eq u huU] at hu1
        have h01 := (hSolW_spec v hvW).1
        have hIff := (hSolW_spec v hvW).2
        by_contra hne
        have hv1 : s'.mem (s.arrEnv 4) v.1 = 1 := by omega
        have := hIff.mp hv1 u huU hadj.symm; omega
      · rw [hSolU_eq v hvU]
        exact (hSolW_spec u huW).2.mp hu1 v hvU hadj
      · exact absurd hadj (hNoIsoAdj u huW v hvW),
     fun v hv hv0 ↦ by
      rcases Finset.mem_union.mp hv with hvU | hvW
      · rw [hSolU_eq v hvU] at hv0
        rcases hSolU.2.2.2 v hvU hv0 with ⟨u, huU, hadj, hu1⟩
        exact ⟨u, Finset.mem_union_left _ huU, hadj, by rw [hSolU_eq u huU]; exact hu1⟩
      · have hNotAll : ¬ ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 4) u.1 = 0 := fun hAll ↦ by
          have := (hSolW_spec v hvW).2.mpr hAll; omega
        push Not at hNotAll
        rcases hNotAll with ⟨u, huU, hadj, hne0⟩
        have h01 := hSolU.1 u
        exact ⟨u, Finset.mem_union_left _ huU, hadj, by rw [hSolU_eq u huU]; omega⟩⟩,
    fun v hv ↦ by
      by_cases hvW : (⟨v, hv⟩ : Fin n) ∈ W_iso
      · have := (hSolW_spec ⟨v, hv⟩ hvW).1; dsimp only at this; omega
      · rw [hSolNotW ⟨v, hv⟩ hvW]; exact hSolFit v hv,
    ?_, ?_⟩
  · have hSumEq : ∑ i ∈ Finset.range k, Wb i = 450 * ∑ v ∈ W_iso, (1 + G.degree v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun i hi ↦ (⟨s.mem (s.arrEnv 3) (lo + i),
          hCut.list_lt (lo + i) (by omega) (by have := Finset.mem_range.mp hi; omega)⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro i hi
        have hik := Finset.mem_range.mp hi
        exact (hCut.list_mem _).mpr ⟨lo + i, by omega, by omega, rfl⟩
      · intro i₁ h1 i₂ h2 hEq
        have h1k := Finset.mem_range.mp h1; have h2k := Finset.mem_range.mp h2
        have := hCut.list_nodup (lo + i₁) (lo + i₂) (by omega) (by omega) (by omega) (by omega)
          (congrArg Fin.val hEq)
        omega
      · intro v hvW
        rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
        exact ⟨idx - lo, Finset.mem_range.mpr (by omega),
          Fin.ext (show s.mem (s.arrEnv 3) (lo + (idx - lo)) = v.1 by
            rw [show lo + (idx - lo) = idx by omega]; exact hEq)⟩
      · intro i hi
        have hik := Finset.mem_range.mp hi
        simp only [Wb, hik, ↓reduceDIte]; ring
    rw [show (WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env = k from by simp [s1], hSumEq] at hWp
    simp at hWp ⊢
    omega
  · have hSup : (Finset.range ((WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env)).sup Db ≤
        200 * (Nat.clog 2 (n + 2) + 1) + 30 := Finset.sup_le fun _ _ ↦ le_refl _
    simp only [WExpr.cost_reg] at hDp ⊢
    omega

end Papers.arxiv_2608_08296

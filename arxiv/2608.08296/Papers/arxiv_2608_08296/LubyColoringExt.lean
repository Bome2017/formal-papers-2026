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
public import Papers.arxiv_2608_08296.LubyColoringMath
public import Papers.arxiv_2608_08296.Primitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# COMMON CRCW Property (A) Helpers and Isolated-Vertex Resolution for `(deg + 1)`-Coloring

This module defines the partial-solution and reduced-instance predicates for `(deg + 1)`-coloring
(`ColoringSolValid`, `ColoringIsInstance`, `ColoringInstSolValid`), the empty-solution initializer
`coloringInitSolProg`, the shared per-vertex COMMON CRCW palette-filtering helper
`coloringVertexAvailProg`, and the isolated-vertex resolution program `coloringResolveIsoProg`
(Section 5, `main.tex` L479–488).

## Main definitions

- `ColoringSolValid`: validity of a partial `(deg + 1)`-coloring on `G[S]`.
- `ColoringIsInstance`: validity of a reduced sorted `(deg + 1)`-list coloring instance on `H`.
- `ColoringInstSolValid`: validity of a solution to a reduced list-coloring instance on `H`.
- `coloringInitSolProg`: initializes an empty partial coloring array.
- `coloringVertexAvailProg`: COMMON CRCW per-vertex available-color filter.
- `coloringResolveIsoProg`: COMMON CRCW Property (A1) isolated-vertex resolution.

## Main results

- `eval_coloringInitSolProg`: specification of `coloringInitSolProg`.
- `eval_coloringVertexAvailProg`: exact specification of `coloringVertexAvailProg`.
- `eval_coloringResolveIsoProg`: exact specification of `coloringResolveIsoProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### `(deg + 1)`-Coloring Predicates -/

/-- A partial `(deg + 1)`-coloring of `G[S]` stored in `solArr`: every `v ∈ S` has color
`< G.degree v + 1`, and adjacent vertices in `S` have distinct colors. -/
@[expose] def ColoringSolValid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (mem : Mem) (solArr : ArrId) : Prop :=
  (∀ v ∈ S, mem solArr v.1 < G.degree v + 1) ∧
  (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → mem solArr u.1 ≠ mem solArr v.1)

/-- A reduced instance of `(deg + 1)`-coloring on `H`: a CSR representation `(hOff, hData)` and a
strictly increasing `(deg_H + 1)`-palette `(aux0, aux1)`. -/
@[expose] def ColoringIsInstance {n' : ℕ} (w : ℕ) (H : SimpleGraph (Fin n')) [DecidableRel H.Adj]
    (mem : Mem) (hOff hData aux0 aux1 : ArrId) : Prop :=
  CSRGraph H w mem hOff hData ∧ SortedPalette H w (2 ^ w) mem aux0 aux1

/-- A valid solution `subSol` to a reduced sorted `(deg_H + 1)`-list coloring instance on `H`:
every vertex receives a color from its palette slice and adjacent vertices get distinct colors. -/
@[expose] def ColoringInstSolValid {n' : ℕ} (_w : ℕ) (H : SimpleGraph (Fin n'))
    (mem : Mem) (_hOff _hData aux0 aux1 subSol : ArrId) : Prop :=
  (∀ v : Fin n',
    ∃ i, mem aux0 v.1 ≤ i ∧ i < mem aux0 (v.1 + 1) ∧ mem subSol v.1 = mem aux1 i) ∧
  (∀ u v : Fin n', H.Adj u v → mem subSol u.1 ≠ mem subSol v.1)

/-! ### Empty-Solution Initializer (`coloringInitSolProg`) -/

/-- Allocates a length-`n` zero-initialized solution array `arr 0` for `ColoringSolValid G ∅`. -/
def coloringInitSolProg : PRAMProg :=
  .allocFill 0 15 (.reg 0) (.const 0)

/-- Exact COMMON CRCW specification of `coloringInitSolProg`. -/
theorem eval_coloringInitSolProg {w n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : PRAMState} (_hw : 4 ≤ w) (hBound : 64 * (n + 2) < 2 ^ w) (he0 : s.env 0 = n) :
    ∃ s' W D R T,
      Eval .commonCRCW w coloringInitSolProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      ColoringSolValid G ∅ s'.mem (s'.arrEnv 0) ∧
      (∀ v < n, s'.mem (s'.arrEnv 0) v < 2 ^ w) ∧
      W ≤ 10 * (n + 1) ∧ D ≤ 10 := by
  rcases Eval.allocFill_exists (mode := .commonCRCW) (w := w) (dstArr := 0) (var := 15)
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
  refine ⟨s', _, _, _, _, hE, rfl, Nat.lt_succ_self _, by rw [hA0]; exact AllocUnder.self _ _,
    fun aid j hNA ↦ hO aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))),
    ⟨fun v hv ↦ absurd hv (Finset.notMem_empty v), fun u hu ↦ absurd hu (Finset.notMem_empty u)⟩,
    fun v hv ↦ by
      change mem' (s'.arrEnv 0) v < 2 ^ w
      rw [hA0, hW v (by rw [WExpr.eval_reg, he0]; exact hv)]; simp,
    ?_, ?_⟩
  · rw [show (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n from he0]
    simp; omega
  · simp

/-! ### Shared COMMON CRCW Per-Vertex Available-Color Filter -/

private def coloringVertexMarkProg : PRAMProg :=
  .seq (.setReg 1 (.load 0 (.reg 0))) <|
  .seq (.setReg 2 (.sub (.load 0 (.add (.reg 0) (.const 1))) (.reg 1))) <|
  .seq (.setReg 3 (.add (.reg 2) (.const 1))) <|
  .seq (.setReg 4 (.sub (.load 2 (.reg 0)) (.reg 1))) <|
  .seq (.allocFill 4 15 (.reg 3) (.const 0)) <|
  .parWrite 15 (.reg 4)
    (.lt (.load 3 (.load 1 (.add (.reg 1) (.reg 15)))) (.reg 3))
    4 (.load 3 (.load 1 (.add (.reg 1) (.reg 15)))) (.const 1)

private def coloringVertexFilterProg : PRAMProg :=
  .seq (.allocFill 5 15 (.reg 3) (.reg 15)) <|
  .seq (.allocFill 6 15 (.reg 3) (.eq (.load 4 (.reg 15)) (.const 0))) <|
  .seq (.call [.reg 3] [5, 6] [5] [7] filterProg) <|
  .seq (.copyArrReg 0 7) <|
  .setReg 0 (.reg 5)

/-- COMMON CRCW PRAM helper that, given vertex `v` (`env 0 = v`) and arrays
`[adjOff, adjData, leftDel, solArr]`, marks all colors in `{0, ..., deg_G(v)}` used by cut
neighbors `N_G(v) ∩ U` in `O(1)` depth using COMMON CRCW writes, then filters out marked colors
via `filterProg`. Outputs: `env 0 = availLen`, fresh `arr 0 = avail` (strictly increasing). -/
def coloringVertexAvailProg : PRAMProg :=
  .seq coloringVertexMarkProg coloringVertexFilterProg

private theorem eval_coloringVertexMarkProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U Wset : Finset (Fin n)} {rightDel listArr : ArrId} {s : PRAMState}
    {v : Fin n} (hw : 4 ≤ w)
    (hBound : 8 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = v.1)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U Wset s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      rightDel listArr lo hi)
    (hvW : v ∈ Wset)
    (hSolFit : ∀ u < n, s.mem (s.arrEnv 3) u < 2 ^ w) :
    let vOff := s.mem (s.arrEnv 0) v.1
    let deg := G.degree v
    let cutDeg := s.mem (s.arrEnv 2) v.1 - vOff
    ∃ s6 W D R T,
      Eval .commonCRCW w coloringVertexMarkProg s s6 W D R T ∧
      s6.scope = s.scope ∧ s6.nextArr = s.nextArr + 1 ∧
      s6.env 3 = deg + 1 ∧
      AllocUnder s.scope s.nextArr (s6.arrEnv 4) ∧
      ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv 4) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        aid = s.arrEnv 0 ∨ aid = s.arrEnv 1 ∨ aid = s.arrEnv 2 ∨
        (aid = s.arrEnv 3 ∧ ∃ hu : j < n, ⟨j, hu⟩ ∈ U) ∨
        AllocUnder s.scope s.nextArr aid) ∧
      (∀ c < deg + 1, s6.mem (s6.arrEnv 4) c ≤ 1) ∧
      (∀ c < deg + 1, s6.mem (s6.arrEnv 4) c = 1 ↔
        ∃ t < cutDeg, s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1) (vOff + t)) = c) ∧
      W ≤ 40 * (deg + 1) ∧ D ≤ 40 := by
  intro vOff deg cutDeg
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hStep := hCut.csr.off_succ v
  have hdb := hCut.del_bounds v
  have hOffV1 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * G.edgeFinset.card :=
    hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n)
  have hDegLe : deg ≤ 2 * G.edgeFinset.card := by omega
  have hCutLeDeg : cutDeg ≤ deg := by omega
  -- Step 1: `reg 1 := adjOff[v]`
  let s1 := s.setReg 1 vOff
  have hE1 : Eval .commonCRCW w (.setReg 1 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; have := v.isLt; omega))
        (by rw [WExpr.eval_reg, he0]; omega))
      (by simp [he0, vOff]) (by funext q; rfl)
  -- Step 2: `reg 2 := adjOff[v + 1] - reg 1 = deg`
  let s2 := s1.setReg 2 deg
  have hs1E0 : s1.env 0 = v.1 := by simp [s1, he0]
  have hs1E1 : s1.env 1 = vOff := by simp [s1]
  have hE2 : Eval .commonCRCW w (.setReg 2 (.sub (.load 0 (.add (.reg 0) (.const 1))) (.reg 1)))
      s1 s2 6 6 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by rw [hs1E0]; have := v.isLt; omega))
            (WExpr.fits_const (c := 1) (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, hs1E0]; have := v.isLt; omega))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              hs1E0]
              change s.mem (s.arrEnv 0) (v.1 + 1) < 2 ^ w; omega))
        (WExpr.fits_reg (by rw [hs1E1]; omega)))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_sub, WordBinOp.eval_add, hs1E0, hs1E1]
          change s.mem (s.arrEnv 0) (v.1 + 1) - vOff = deg
          dsimp only [vOff, deg]; omega)
      (by funext q; rfl)
  -- Step 3: `reg 3 := reg 2 + 1 = deg + 1`
  let s3 := s2.setReg 3 (deg + 1)
  have hs2E2 : s2.env 2 = deg := by simp [s2]
  have hE3 : Eval .commonCRCW w (.setReg 3 (.add (.reg 2) (.const 1))) s2 s3 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs2E2]; omega))
        (WExpr.fits_const (c := 1) (by omega)) (by
          simp only [WExpr.eval_const, WExpr.eval_reg, hs2E2]; omega))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
          hs2E2]) (by funext q; rfl)
  -- Step 4: `reg 4 := leftDel[v] - reg 1 = cutDeg`
  let s4 := s3.setReg 4 cutDeg
  have hs3E0 : s3.env 0 = v.1 := by simp [s3, s2, hs1E0]
  have hs3E1 : s3.env 1 = vOff := by simp [s3, s2, hs1E1]
  have hE4 : Eval .commonCRCW w (.setReg 4 (.sub (.load 2 (.reg 0)) (.reg 1))) s3 s4 4 4 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load
          (WExpr.fits_reg (by rw [hs3E0]; have := v.isLt; omega))
          (by simp only [WExpr.eval_reg, hs3E0]
              change s.mem (s.arrEnv 2) v.1 < 2 ^ w; omega))
        (WExpr.fits_reg (by rw [hs3E1]; omega)))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub, hs3E0,
          hs3E1]; rfl)
      (by funext q; rfl)
  -- Step 5: `allocFill 4` (`used := 0`, length `deg + 1`)
  have hs4E : s4.env 1 = vOff ∧ s4.env 3 = deg + 1 ∧ s4.env 4 = cutDeg := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s4, s3, s2, s1]
  rcases Eval.allocFill_exists (mode := .commonCRCW) (w := w) (dstArr := 4) (var := 15)
      (lenExpr := .reg 3) (initExpr := .const 0) (s := s4)
      (WExpr.fits_reg (by rw [hs4E.2.1]; omega))
      (fun c hc ↦ by
        have hcd : c < deg + 1 := by simpa [hs4E.2.1] using hc
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨mem5, hE5, hW5, hO5⟩
  set s5 : PRAMState :=
    { s4 with
      mem := mem5
      arrEnv := Function.update s4.arrEnv 4 (s4.nextArr :: s4.scope)
      nextArr := s4.nextArr + 1 }
  have hs5Sc : s5.scope = s.scope := rfl
  have hs5Nx : s5.nextArr = s.nextArr + 1 := rfl
  have hs5Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hO5 aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)))
  have hs5A : s5.arrEnv 1 = s.arrEnv 1 ∧ s5.arrEnv 3 = s.arrEnv 3 ∧
      s5.arrEnv 4 = s.nextArr :: s.scope := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s5, s4, s3, s2, s1]
  -- Step 6: COMMON CRCW `parWrite` marking cut neighbors' colors
  have hCutNbr : ∀ t < cutDeg,
      ∃ hu : s.mem (s.arrEnv 1) (vOff + t) < n,
        ⟨s.mem (s.arrEnv 1) (vOff + t), hu⟩ ∈ U := fun t ht ↦
    (hCut.cut_mem v hvW (vOff + t) (by omega) (by omega)).mp (by omega)
  rcases Eval.parWrite_exists (mode := .commonCRCW) (w := w) (var := 15) (countExpr := .reg 4)
      (condExpr := .lt (.load 3 (.load 1 (.add (.reg 1) (.reg 15)))) (.reg 3)) (arrReg := 4)
      (idxExpr := .load 3 (.load 1 (.add (.reg 1) (.reg 15)))) (valExpr := .const 1) (s := s5)
      (WExpr.fits_reg (by change s4.env 4 < 2 ^ w; rw [hs4E.2.2]; omega))
      (fun t ht ↦ by
        have htc : t < cutDeg := by simpa [s5, hs4E.2.2] using ht
        rcases hCutNbr t htc with ⟨hu, _⟩
        have hF3 : (WExpr.load 3 (.load 1 (.add (.reg 1) (.reg 15)))).Fits w s5.mem s5.arrEnv
            (Function.update s5.env 15 t) :=
          WExpr.fits_load
            (WExpr.fits_load
              (WExpr.fits_add
                (WExpr.fits_reg (by simp [s5, hs4E.1]; omega))
                (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self,
                    Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5, hs4E.1]; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5,
                  hs4E.1]
                  change s5.mem (s.arrEnv 1) (vOff + t) < 2 ^ w
                  rw [hs5Pres _ _ (hFresh 1 (by decide))]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5, hs4E.1]
                change s5.mem (s.arrEnv 3) (s5.mem (s.arrEnv 1) (vOff + t)) < 2 ^ w
                rw [hs5Pres _ _ (hFresh 1 (by decide)), hs5Pres _ _ (hFresh 3 (by decide))]
                exact hSolFit _ hu)
        exact ⟨by omega,
          WExpr.fits_lt (by omega) hF3
            (WExpr.fits_reg (by simp [s5, hs4E.2.1]; omega)),
          fun _ ↦ ⟨hF3, WExpr.fits_const (c := 1) (by omega)⟩⟩)
      (fun _ _ _ _ _ _ _ ↦ rfl) with
    ⟨mem6, hE6, hWr6, hOth6⟩
  set s6 : PRAMState := { s5 with mem := mem6 }
  have hUsedIff : ∀ c < deg + 1,
      (s6.mem (s6.arrEnv 4) c = 1 ↔
        ∃ t < cutDeg, s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1) (vOff + t)) = c) ∧
      s6.mem (s6.arrEnv 4) c ≤ 1 := fun c hc ↦ by
    by_cases hEx : ∃ t < cutDeg, s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1) (vOff + t)) = c
    · rcases hEx with ⟨t, htc, hEq⟩
      have hw6 := hWr6 t (by simpa [s5, hs4E.2.2] using htc) (by
        simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt,
            WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 15),
            Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), s5, hs4E.1, hs4E.2.1]
        change (if s5.mem (s.arrEnv 3) (s5.mem (s.arrEnv 1) (vOff + t)) < deg + 1 then 1 else 0) ≠ 0
        rw [hs5Pres _ _ (hFresh 1 (by decide)), hs5Pres _ _ (hFresh 3 (by decide)), hEq]
        simp only [hc, ↓reduceIte]; decide)
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5, hs4E.1] at hw6
      change mem6 (s5.arrEnv 4) (s5.mem (s.arrEnv 3) (s5.mem (s.arrEnv 1) (vOff + t))) = 1 at hw6
      rw [hs5Pres _ _ (hFresh 1 (by decide)), hs5Pres _ _ (hFresh 3 (by decide)), hEq] at hw6
      exact ⟨⟨fun _ ↦ ⟨t, htc, hEq⟩, fun _ ↦ hw6⟩, by change mem6 (s5.arrEnv 4) c ≤ 1; omega⟩
    · have ho6 := hOth6 (s5.arrEnv 4) c (Or.inr fun t ht _ hIdx ↦ by
        have htc : t < cutDeg := by simpa [s5, hs4E.2.2] using ht
        simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
            Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5,
            hs4E.1] at hIdx
        change s5.mem (s.arrEnv 3) (s5.mem (s.arrEnv 1) (vOff + t)) = c at hIdx
        rw [hs5Pres _ _ (hFresh 1 (by decide)), hs5Pres _ _ (hFresh 3 (by decide))] at hIdx
        exact hEx ⟨t, htc, hIdx⟩)
      have h0 : mem5 (s5.arrEnv 4) c = 0 := by
        rw [hs5A.2.2]
        exact hW5 c (by simpa [hs4E.2.1] using hc)
      have hVal0 : s6.mem (s6.arrEnv 4) c = 0 := ho6.trans h0
      exact ⟨⟨fun h1 ↦ by omega, fun h ↦ absurd h hEx⟩, by omega⟩
  refine ⟨s6, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hE6)))),
    hs5Sc, hs5Nx, hs4E.2.1,
    by change AllocUnder s.scope s.nextArr (s5.arrEnv 4); rw [hs5A.2.2]; exact AllocUnder.self _ _,
    by change ¬ AllocUnder s.scope (s.nextArr + 1) (s5.arrEnv 4); rw [hs5A.2.2]
       exact not_allocUnder_cons_of_lt (Nat.lt_succ_self _),
    fun aid j hT ↦ by
      simp only [false_or] at hT
      rcases hT with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact AllocUnder.self _ _
      · rw [hs5A.2.2]; exact AllocUnder.self _ _,
    fun aid j hR ↦ by
      rcases hR with h1 | h2 | h3 | h4 | h5 | h6
      · simp only [WExpr.reads_reg, WExpr.reads_load,
          false_or] at h1; exact Or.inl (congrArg Prod.fst h1)
      · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, s1,
          PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv, or_false, false_or]
          at h2
        exact Or.inl (congrArg Prod.fst h2)
      · simp at h3
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, s3, s2, s1,
          PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv, or_false,
          false_or] at h4
        exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h4)))
      · simp at h5
      · rcases h6 with h6a | ⟨t, ht, h6b | ⟨_, h6c | h6d⟩⟩
        · simp at h6a
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
            WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5, hs4E.1, or_false, false_or] at h6b
          rcases h6b with hEq | hEq
          · exact Or.inr (Or.inl ((congrArg Prod.fst hEq).trans hs5A.1))
          · rcases Prod.mk.inj hEq with ⟨hA, hJ⟩
            have hA' : aid = s.arrEnv 3 := hA.trans hs5A.2.1
            have htc : t < cutDeg := by simpa [s5, hs4E.2.2] using ht
            change j = s5.mem (s5.arrEnv 1) (vOff + t) at hJ
            rw [hs5A.1, hs5Pres _ _ (hFresh 1 (by decide))] at hJ
            subst hJ
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA', hCutNbr t htc⟩)))
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
            WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), s5, hs4E.1, or_false, false_or] at h6c
          rcases h6c with hEq | hEq
          · exact Or.inr (Or.inl ((congrArg Prod.fst hEq).trans hs5A.1))
          · rcases Prod.mk.inj hEq with ⟨hA, hJ⟩
            have hA' : aid = s.arrEnv 3 := hA.trans hs5A.2.1
            have htc : t < cutDeg := by simpa [s5, hs4E.2.2] using ht
            change j = s5.mem (s5.arrEnv 1) (vOff + t) at hJ
            rw [hs5A.1, hs5Pres _ _ (hFresh 1 (by decide))] at hJ
            subst hJ
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA', hCutNbr t htc⟩)))
        · simp at h6d,
    fun c hc ↦ (hUsedIff c hc).2,
    fun c hc ↦ (hUsedIff c hc).1,
    ?_, ?_⟩
  · have hL4 : (WExpr.reg 3).eval w s4.mem s4.arrEnv s4.env = deg + 1 := hs4E.2.1
    have hL5 : (WExpr.reg 4).eval w s5.mem s5.arrEnv s5.env = cutDeg := hs4E.2.2
    rw [hL4, hL5]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop]
    have hM1 : max 1 (deg + 1) = deg + 1 := max_eq_right (Nat.succ_pos deg)
    have hM2 : max 1 cutDeg ≤ deg + 1 := max_le (Nat.succ_pos deg) (by omega)
    omega
  · simp

/-- Exact COMMON CRCW specification of `coloringVertexAvailProg`. -/
theorem eval_coloringVertexAvailProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U Wset : Finset (Fin n)} {rightDel listArr : ArrId} {s : PRAMState}
    {v : Fin n} (hw : 4 ≤ w)
    (hBound : 8 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = v.1)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U Wset s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      rightDel listArr lo hi)
    (hvW : v ∈ Wset)
    (hSolFit : ∀ u < n, s.mem (s.arrEnv 3) u < 2 ^ w) :
    let deg := G.degree v
    let cutDeg := s.mem (s.arrEnv 2) v.1 - s.mem (s.arrEnv 0) v.1
    ∃ s' W D R T,
      Eval .commonCRCW w coloringVertexAvailProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        aid = s.arrEnv 0 ∨ aid = s.arrEnv 1 ∨ aid = s.arrEnv 2 ∨
        (aid = s.arrEnv 3 ∧ ∃ hu : j < n, ⟨j, hu⟩ ∈ U) ∨
        AllocUnder s.scope s.nextArr aid) ∧
      deg + 1 - cutDeg ≤ s'.env 0 ∧ s'.env 0 ≤ deg + 1 ∧
      (∀ a < s'.env 0, s'.mem (s'.arrEnv 0) a < deg + 1) ∧
      (∀ a b, a < b → b < s'.env 0 → s'.mem (s'.arrEnv 0) a < s'.mem (s'.arrEnv 0) b) ∧
      (∀ a < s'.env 0, ∀ u ∈ U, G.Adj v u → s'.mem (s'.arrEnv 0) a ≠ s.mem (s.arrEnv 3) u.1) ∧
      W ≤ 900 * (deg + 1) ∧
      D ≤ 280 * (Nat.clog 2 (n + 2) + 1) := by
  intro deg cutDeg
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hStep := hCut.csr.off_succ v
  have hdb := hCut.del_bounds v
  have hDegLeN : deg ≤ n := le_of_lt (by simpa using G.degree_lt_card_verts v)
  have hOffV1 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * G.edgeFinset.card :=
    hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n)
  rcases eval_coloringVertexMarkProg hw hBound he0 hFresh hCut hvW hSolFit with
    ⟨s6, Wm, Dm, Rm, Tm, hEm, hs6Sc, hs6Nx, hs6E3, hs6A4, hs6NA4, hTm, hRm, hUsed01, hUsedIff,
      hWm, hDm⟩
  -- Step 7: `allocFill 5` (`cand[c] := c`)
  rcases Eval.allocFill_exists (mode := .commonCRCW) (w := w) (dstArr := 5) (var := 15)
      (lenExpr := .reg 3) (initExpr := .reg 15) (s := s6)
      (WExpr.fits_reg (by rw [hs6E3]; omega))
      (fun c hc ↦ by
        have hcd : c < deg + 1 := by simpa [hs6E3] using hc
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨mem7, hE7, hW7, hO7⟩
  set s7 : PRAMState :=
    { s6 with
      mem := mem7
      arrEnv := Function.update s6.arrEnv 5 (s6.nextArr :: s6.scope)
      nextArr := s6.nextArr + 1 }
  have hs7A4 : s7.arrEnv 4 = s6.arrEnv 4 := by simp [s7]
  have hs7M4 : ∀ c, s7.mem (s7.arrEnv 4) c = s6.mem (s6.arrEnv 4) c := fun c ↦ by
    rw [hs7A4]; exact hO7 _ c (Or.inl (AllocUnder.ne_of_not hs6NA4 (AllocUnder.self _ _)))
  -- Step 8: `allocFill 6` (`flag[c] := (used[c] == 0)`)
  rcases Eval.allocFill_exists (mode := .commonCRCW) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 3) (initExpr := .eq (.load 4 (.reg 15)) (.const 0)) (s := s7)
      (WExpr.fits_reg (by change s6.env 3 < 2 ^ w; rw [hs6E3]; omega))
      (fun c hc ↦ by
        have hcd : c < deg + 1 := by simpa [s7, hs6E3] using hc
        exact ⟨by omega, WExpr.fits_eq (by omega)
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                hs7M4]; have := hUsed01 c hcd; omega))
          (WExpr.fits_const (c := 0) (by omega))⟩) with
    ⟨mem8, hE8, hW8, hO8⟩
  set s8 : PRAMState :=
    { s7 with
      mem := mem8
      arrEnv := Function.update s7.arrEnv 6 (s7.nextArr :: s7.scope)
      nextArr := s7.nextArr + 1 }
  have hs8Sc : s8.scope = s.scope := hs6Sc
  have hs8Nx : s8.nextArr = s.nextArr + 3 := by change s6.nextArr + 1 + 1 = _; omega
  have hs8A5 : s8.arrEnv 5 = (s.nextArr + 1) :: s.scope := by
    simp [s8, s7, hs6Sc, hs6Nx]
  have hs8A6 : s8.arrEnv 6 = (s.nextArr + 2) :: s.scope := by
    simp [s8, s7, hs6Sc, hs6Nx]
  have hs8Cand : ∀ c < deg + 1, s8.mem (s8.arrEnv 5) c = c := fun c hc ↦ by
    rw [hs8A5]
    have hne : ((s.nextArr + 1) :: s.scope) ≠ s7.nextArr :: s7.scope := by
      have : s7.nextArr = s.nextArr + 2 := by change s6.nextArr + 1 = _; omega
      rw [this, show s7.scope = s.scope from hs6Sc]
      intro h; have := List.cons.inj h; omega
    change mem8 _ c = c; rw [hO8 _ c (Or.inl hne)]
    have hId : ((s.nextArr + 1) :: s.scope) = s6.nextArr :: s6.scope := by rw [hs6Sc, hs6Nx]
    change mem7 ((s.nextArr + 1) :: s.scope) c = c
    rw [hId, hW7 c (by simpa [hs6E3] using hc)]; simp
  let Pav : ℕ → Bool := fun c ↦ decide (s6.mem (s6.arrEnv 4) c = 0)
  have hs8Flag : ∀ c < deg + 1, s8.mem (s8.arrEnv 6) c = if Pav c then 1 else 0 := fun c hc ↦ by
    rw [hs8A6]
    have hId : ((s.nextArr + 2) :: s.scope) = s7.nextArr :: s7.scope := by
      change _ = (s6.nextArr + 1) :: s6.scope; rw [hs6Sc, hs6Nx]
    change mem8 ((s.nextArr + 2) :: s.scope) c = _
    rw [hId, hW8 c (by simpa [s7, hs6E3] using hc)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_eq, Function.update_self, hs7M4, Pav, decide_eq_true_eq]
  -- Step 9: `call filterProg` on `(cand, flag)` (lifted from `.crew` to `.commonCRCW`!)
  let sc9 : PRAMState :=
    { mem := s8.mem
      env := fun i ↦ ([WExpr.reg 3].map (WExpr.eval w s8.mem s8.arrEnv s8.env)).getD i 0
      arrEnv := fun i ↦ s8.arrEnv ([5, 6].getD i 0)
      scope := s8.nextArr :: s8.scope
      nextArr := 0 }
  have hsc9_0 : sc9.env 0 = deg + 1 := by
    change WExpr.eval w s8.mem s8.arrEnv s8.env (.reg 3) = deg + 1
    exact hs6E3
  rcases eval_filterProg (w := w) (s := sc9) hw (by rw [hsc9_0]; omega)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s8.scope s8.nextArr (s8.arrEnv 5) at hL
        rw [hs8Sc, hs8Nx, hs8A5] at hL; exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s8.scope s8.nextArr (s8.arrEnv 6) at hL
        rw [hs8Sc, hs8Nx, hs8A6] at hL; exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun c hc ↦ by
        rw [hsc9_0] at hc; change s8.mem (s8.arrEnv 5) c < 2 ^ w
        rw [hs8Cand c hc]; omega)
      (fun c hc ↦ by
        rw [hsc9_0] at hc; change s8.mem (s8.arrEnv 6) c ≤ 1
        rw [hs8Flag c hc]; split_ifs <;> omega) with
    ⟨sb9, W9, D9, R9, T9, hEb9, _, _, hsb9A0, hTb9, hRb9, hsb9E0, hsb9Out, hW9, hD9⟩
  have hCall9 := Eval.call (mode := .commonCRCW) (w := w) (argExprs := [.reg 3])
    (arrArgs := [5, 6]) (retRegs := [5]) (retArrs := [7]) (body := filterProg) (s := s8)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by change s6.env 3 < 2 ^ w; rw [hs6E3]; omega)) hEb9.toCommonCRCW
  set s9 : PRAMState :=
    { s8 with
      mem := sb9.mem
      env := writeRegs s8.env [5] ((List.range 1).map sb9.env)
      arrEnv := writeRegs s8.arrEnv [7] ((List.range 1).map sb9.arrEnv)
      nextArr := s8.nextArr + 1 }
  let s10 := s9.setArr 0 (s9.arrEnv 7)
  have hE10 : Eval .commonCRCW w (.copyArrReg 0 7) s9 s10 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 7 s9
  have hFl9 : (List.range (deg + 1)).filter (fun c ↦ decide (sc9.mem (sc9.arrEnv 1) c ≠ 0)) =
      (List.range (deg + 1)).filter Pav := by
    refine List.filter_congr fun c hc ↦ ?_
    change decide (s8.mem (s8.arrEnv 6) c ≠ 0) = Pav c
    rw [hs8Flag c (List.mem_range.mp hc)]; cases Pav c <;> simp
  have hs9E5 : s9.env 5 = filterCount Pav (deg + 1) := by
    have h1 : s9.env 5 = sb9.env 0 := by simp [s9, List.range_one]
    rw [h1, hsb9E0, hsc9_0]; exact congrArg List.length hFl9
  have hAvLe : filterCount Pav (deg + 1) ≤ deg + 1 := filterCount_le Pav (deg + 1)
  let s11 := s10.setReg 0 (filterCount Pav (deg + 1))
  have hE11 : Eval .commonCRCW w (.setReg 0 (.reg 5)) s10 s11 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s9.env 5 < 2 ^ w; rw [hs9E5]; omega)) hs9E5
      (by funext q; rfl)
  -- Lower bound `deg + 1 - cutDeg ≤ filterCount Pav (deg + 1)`
  have hAvGe : deg + 1 - cutDeg ≤ filterCount Pav (deg + 1) := by
    set Av := (Finset.range (deg + 1)).filter fun c ↦ s6.mem (s6.arrEnv 4) c = 0
    set Mk := (Finset.range (deg + 1)).filter fun c ↦ s6.mem (s6.arrEnv 4) c = 1
    have hAvEq : filterCount Pav (deg + 1) = Av.card := by
      rw [filterCount_eq_sum, Finset.card_filter]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Pav]
    have hSum : Mk.card + Av.card = deg + 1 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      have hU : Mk ∪ Av = Finset.range (deg + 1) := by
        ext c; simp only [Mk, Av, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hc
          have h01 := hUsed01 c hc
          by_cases h1 : s6.mem (s6.arrEnv 4) c = 1
          · exact Or.inl ⟨hc, h1⟩
          · exact Or.inr ⟨hc, by omega⟩
      rw [hU, Finset.card_range]
    have hMkLe : Mk.card ≤ cutDeg := by
      have hEx : ∀ c ∈ Mk, ∃ t < cutDeg,
          s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 0) v.1 + t)) = c :=
        fun c hc ↦ by
          rcases Finset.mem_filter.mp hc with ⟨hcR, h1⟩
          exact (hUsedIff c (Finset.mem_range.mp hcR)).mp h1
      classical
      let f : ℕ → ℕ := fun c ↦ if hc : c ∈ Mk then (hEx c hc).choose else 0
      calc Mk.card ≤ (Finset.range cutDeg).card :=
            Finset.card_le_card_of_injOn f
              (fun c hc ↦ by
                simp only [f, Finset.mem_coe.mp hc, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
                exact (hEx c (Finset.mem_coe.mp hc)).choose_spec.1)
              (fun c₁ h1 c₂ h2 hEq ↦ by
                have hc1 : s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1)
                    (s.mem (s.arrEnv 0) v.1 + f c₁)) = c₁ := by
                  simp only [f, Finset.mem_coe.mp h1, ↓reduceDIte]
                  exact (hEx c₁ (Finset.mem_coe.mp h1)).choose_spec.2
                have hc2 : s.mem (s.arrEnv 3) (s.mem (s.arrEnv 1)
                    (s.mem (s.arrEnv 0) v.1 + f c₂)) = c₂ := by
                  simp only [f, Finset.mem_coe.mp h2, ↓reduceDIte]
                  exact (hEx c₂ (Finset.mem_coe.mp h2)).choose_spec.2
                rw [← hc1, ← hc2, hEq])
        _ = cutDeg := Finset.card_range cutDeg
    omega
  have hOutVal : ∀ a (ha : a < filterCount Pav (deg + 1)),
      s11.mem (s11.arrEnv 0) a = ((List.range (deg + 1)).filter Pav)[a]'ha := fun a ha ↦ by
    have ha0 : s11.arrEnv 0 = sb9.arrEnv 0 := by
      simp [s11, s10, s9, List.range_one]
    rw [ha0]; change sb9.mem (sb9.arrEnv 0) a = _
    have ha9 : a < filterCount (fun c ↦ decide (sc9.mem (sc9.arrEnv 1) c ≠ 0)) (sc9.env 0) := by
      rw [hsc9_0]; exact lt_of_lt_of_eq ha (congrArg List.length hFl9.symm)
    rw [hsb9Out a ha9]
    have hIdx : ((List.range (sc9.env 0)).filter
        (fun c ↦ decide (sc9.mem (sc9.arrEnv 1) c ≠ 0)))[a]'ha9 =
        ((List.range (deg + 1)).filter Pav)[a]'ha := by
      congr 1; rw [hsc9_0]; exact hFl9
    rw [hIdx]
    have hMem := List.getElem_mem ha
    rw [List.mem_filter, List.mem_range] at hMem
    exact hs8Cand _ hMem.1
  have hA0Alloc : AllocUnder s.scope s.nextArr (s11.arrEnv 0) := by
    have ha0 : s11.arrEnv 0 = sb9.arrEnv 0 := by
      simp [s11, s10, s9, List.range_one]
    rw [ha0]
    have hCh : AllocUnder s.scope s8.nextArr (sb9.arrEnv 0) := hs8Sc ▸ AllocUnder.of_child hsb9A0
    exact AllocUnder.mono (by omega) hCh
  refine ⟨s11, _, _, _, _,
    Eval.seq hEm (Eval.seq hE7 (Eval.seq hE8 (Eval.seq hCall9 (Eval.seq hE10 hE11)))),
    hs8Sc, by change s.nextArr < s8.nextArr + 1; omega, hA0Alloc,
    fun aid j hT ↦ by
      simp only [or_false] at hT
      rcases hT with hT1 | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hT9
      · exact hTm aid j hT1
      · rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · change AllocUnder s.scope s.nextArr ((s6.nextArr + 1) :: s6.scope)
        rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · exact AllocUnder.mono (by omega) (hs8Sc ▸ AllocUnder.of_child (hTb9 aid j hT9)),
    fun aid j hR ↦ by
      rcases hR with hR1 | hR7 | hR8 | hR9 | hR10 | hR11
      · exact hRm aid j hR1
      · simp at hR7
      · rcases hR8 with h8a | ⟨c, _, h8b⟩
        · simp at h8a
        · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, hs7A4,
            or_false, false_or] at h8b
          rcases h8b with ⟨rfl, _⟩; exact Or.inr (Or.inr (Or.inr (Or.inr hs6A4)))
      · rcases hR9 with ⟨e, he, h9a⟩ | h9b
        · simp only [List.mem_singleton] at he; subst he; simp at h9a
        · rcases hRb9 aid j h9b with ⟨hEq, _⟩ | ⟨hEq, _⟩ | hCh
          · rw [hEq]
            exact Or.inr (Or.inr (Or.inr (Or.inr (by
              change AllocUnder s.scope s.nextArr (s8.arrEnv 5)
              rw [hs8A5]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))))
          · rw [hEq]
            exact Or.inr (Or.inr (Or.inr (Or.inr (by
              change AllocUnder s.scope s.nextArr (s8.arrEnv 6)
              rw [hs8A6]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (AllocUnder.mono (by omega) (hs8Sc ▸ AllocUnder.of_child hCh)))))
      · exact False.elim hR10
      · simp at hR11,
    by simpa [s11] using hAvGe,
    by simpa [s11] using hAvLe,
    fun a ha ↦ by
      have ha' : a < filterCount Pav (deg + 1) := by simpa [s11] using ha
      rw [hOutVal a ha']
      have hMem := List.getElem_mem ha'
      rw [List.mem_filter, List.mem_range] at hMem
      exact hMem.1,
    fun a b hab hb ↦ by
      have hb' : b < filterCount Pav (deg + 1) := by simpa [s11] using hb
      rw [hOutVal a (lt_trans hab hb'), hOutVal b hb']
      exact List.pairwise_iff_getElem.mp (List.Pairwise.filter Pav List.pairwise_lt_range)
        a b (lt_trans hab hb') hb' hab,
    fun a ha u huU hadj hEq ↦ by
      have ha' : a < filterCount Pav (deg + 1) := by simpa [s11] using ha
      rw [hOutVal a ha'] at hEq
      have hMem := List.getElem_mem ha'
      rw [List.mem_filter, List.mem_range] at hMem
      have hc0 : s6.mem (s6.arrEnv 4) (((List.range (deg + 1)).filter Pav)[a]'ha') = 0 := by
        simpa [Pav] using hMem.2
      rcases hCut.csr.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
      have hjLt : j < s.mem (s.arrEnv 2) v.1 :=
        (hCut.cut_mem v hvW j hj1 hj2).mpr ⟨hjd.symm ▸ u.isLt, by simpa [hjd] using huU⟩
      have h1 : s6.mem (s6.arrEnv 4) (((List.range (deg + 1)).filter Pav)[a]'ha') = 1 :=
        (hUsedIff _ hMem.1).mpr ⟨j - s.mem (s.arrEnv 0) v.1, by omega, by
          rw [Nat.add_sub_of_le hj1, hjd]; exact hEq.symm⟩
      omega,
    ?_, ?_⟩
  · rw [hsc9_0] at hW9
    have hL6 : (WExpr.reg 3).eval w s6.mem s6.arrEnv s6.env = deg + 1 := hs6E3
    have hL7 : (WExpr.reg 3).eval w s7.mem s7.arrEnv s7.env = deg + 1 := hs6E3
    rw [hL6, hL7]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hM : max 1 (deg + 1) = deg + 1 := max_eq_right (Nat.succ_pos deg)
    have hWm' : Wm ≤ 40 * (deg + 1) := hWm
    have hW9' : W9 ≤ 400 * (deg + 1 + 1) := hW9
    omega
  · rw [hsc9_0] at hD9
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.foldr_cons, List.foldr_nil]
    have hC : Nat.clog 2 (deg + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have hDm' : Dm ≤ 40 := hDm
    have hD9' : D9 ≤ 200 * (Nat.clog 2 (deg + 1) + 1) := hD9
    omega

/-! ### Property (A1): Isolated-Vertex Resolution (`coloringResolveIsoProg`) -/

/-- COMMON CRCW Property (A1) program resolving an independent set `W_iso` of isolated vertices
against cut `(U, W_iso)`.
Inputs: `env 0..2 = [n, lo, hi]`, `arr 0..4 = [adjOff, adjData, leftDel, isoData, solArr]`.
Writes only to `solArr[v]` for `v ∈ W_iso` so `ColoringSolValid G (U ∪ W_iso)` holds. -/
def coloringResolveIsoProg : PRAMProg :=
  .seq (.setReg 3 (.sub (.reg 2) (.reg 1))) <|
  .parFor 10 (.reg 3)
    (.seq (.setReg 11 (.load 3 (.add (.reg 1) (.reg 10)))) <|
     .seq (.call [.reg 11] [0, 1, 2, 4] [12] [5] coloringVertexAvailProg) <|
     .parWrite 15 (.const 1) (.const 1) 4 (.reg 11) (.load 5 (.const 0)))

/-- Exact COMMON CRCW specification of `coloringResolveIsoProg`, matching
`ExtendableGraphProblem.resolveIso_spec`. -/
theorem eval_coloringResolveIsoProg {w n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W_iso : Finset (Fin n)) {rightDel : ArrId} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = lo) (he2 : s.env 2 = hi)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hNe4 : ∀ r ∈ [0, 1, 2, 3], s.arrEnv r ≠ s.arrEnv 4)
    (hCut : OrderedCutAccess G w U W_iso s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) rightDel
      (s.arrEnv 3) lo hi)
    (hIso : ∀ v ∈ W_iso, s.mem (s.arrEnv 2) v.1 = s.mem rightDel v.1)
    (hSolU : ColoringSolValid G U s.mem (s.arrEnv 4))
    (hSolFit : ∀ v < n, s.mem (s.arrEnv 4) v < 2 ^ w) :
    ∃ s' W D R T,
      Eval .commonCRCW w coloringResolveIsoProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 4 →
        s'.mem aid j = s.mem aid j) ∧
      ColoringSolValid G (U ∪ W_iso) s'.mem (s.arrEnv 4) ∧
      (∀ v < n, s'.mem (s.arrEnv 4) v < 2 ^ w) ∧
      W ≤ 1000 * (∑ v ∈ W_iso, (1 + G.degree v) + 1) ∧
      D ≤ 350 * Nat.clog 2 (n + 2) + 350 + 1 := by
  have hSl := hCut.slice_le
  set k := hi - lo
  let s1 := s.setReg 3 k
  have hE1 : Eval .commonCRCW w (.setReg 3 (.sub (.reg 2) (.reg 1))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by rw [he2]; omega)) (WExpr.fits_reg (by rw [he1]; omega)))
      (by simp [he1, he2, k]) (by funext q; rfl)
  let body := PRAMProg.seq (.setReg 11 (.load 3 (.add (.reg 1) (.reg 10))))
    (.seq (.call [.reg 11] [0, 1, 2, 4] [12] [5] coloringVertexAvailProg)
      (.parWrite 15 (.const 1) (.const 1) 4 (.reg 11) (.load 5 (.const 0))))
  let Post : ℕ → PRAMState → Prop := fun i stI ↦
    ∃ hv : s.mem (s.arrEnv 3) (lo + i) < n,
      let v : Fin n := ⟨s.mem (s.arrEnv 3) (lo + i), hv⟩
      stI.mem (s.arrEnv 4) v.1 < G.degree v + 1 ∧
      ∀ u ∈ U, G.Adj v u → stI.mem (s.arrEnv 4) v.1 ≠ s.mem (s.arrEnv 4) u.1
  let Wb : ℕ → ℕ := fun i ↦
    if hi' : i < k then
      950 * (G.degree
        ⟨s.mem (s.arrEnv 3) (lo + i), hCut.list_lt (lo + i) (by omega) (by omega)⟩ + 1)
    else 0
  let Db : ℕ → ℕ := fun _ ↦ 280 * (Nat.clog 2 (n + 2) + 1) + 30
  let Rb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    p.1 = s.arrEnv 0 ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
    (p.1 = s.arrEnv 4 ∧ ∃ hu : p.2 < n, ⟨p.2, hu⟩ ∈ U) ∨
    AllocUnder (i :: s.nextArr :: s.scope) 0 p.1
  let Tb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    (p.1 = s.arrEnv 4 ∧ p.2 = s.mem (s.arrEnv 3) (lo + i)) ∨
    AllocUnder (i :: s.nextArr :: s.scope) 0 p.1
  rcases Eval.parFor_of_spec (mode := .commonCRCW) (w := w) (var := 10) (countExpr := .reg 3)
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
        have hSt1 : Eval .commonCRCW w (.setReg 11 (.load 3 (.add (.reg 1) (.reg 10))))
            st0 st1 4 4 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_load
              (WExpr.fits_add
                (WExpr.fits_reg (by rw [hst0E1]; omega))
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
        rcases eval_coloringVertexAvailProg (w := w) (G := G) (U := U) (Wset := W_iso)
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
            hCut hvW hSolFit with
          ⟨sb2, W2, D2, R2, T2, hEb2, _, _, hsb2A0, hTb2, hRb2, hAvGe, hAvLe, hAvLt, _, hAvNe,
            hW2, hD2⟩
        have hCall2 := Eval.call (mode := .commonCRCW) (w := w) (argExprs := [.reg 11])
          (arrArgs := [0, 1, 2, 4]) (retRegs := [12]) (retArrs := [5])
          (body := coloringVertexAvailProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he
            exact WExpr.fits_reg (by simp [st1]; omega)) hEb2
        set st2 : PRAMState :=
          { st1 with
            mem := sb2.mem
            env := writeRegs st1.env [12] ((List.range 1).map sb2.env)
            arrEnv := writeRegs st1.arrEnv [5] ((List.range 1).map sb2.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hAvPos : 1 ≤ sb2.env 0 := by
          have hdb := hCut.del_bounds v
          have hStep := hCut.csr.off_succ v
          have hAvGe' : G.degree v + 1 -
              (s.mem (s.arrEnv 2) v.1 - s.mem (s.arrEnv 0) v.1) ≤ sb2.env 0 := hAvGe
          omega
        have hst2A5 : st2.arrEnv 5 = sb2.arrEnv 0 := by simp [st2, List.range_one]
        have hst2A4 : st2.arrEnv 4 = s.arrEnv 4 := by
          simp [st2, List.range_one, st1, st0, s1]
        have hst2E11 : st2.env 11 = v.1 := by
          simp [st2, List.range_one, st1]
        rcases Eval.parWrite_exists (mode := .commonCRCW) (w := w) (var := 15)
            (countExpr := .const 1) (condExpr := .const 1) (arrReg := 4) (idxExpr := .reg 11)
            (valExpr := .load 5 (.const 0)) (s := st2) (WExpr.fits_const (c := 1) (by omega))
            (fun t ht ↦ by
              have ht0 : t = 0 := by simp at ht; omega
              exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
                ⟨WExpr.fits_reg (by simp [hst2E11]; omega),
                 WExpr.fits_load (WExpr.fits_const (c := 0) (by omega))
                  (by simp only [WExpr.eval_const, hst2A5]
                      change sb2.mem (sb2.arrEnv 0) 0 < 2 ^ w
                      have := hAvLt 0 hAvPos
                      have := G.degree_lt_card_verts v; simp only [Fintype.card_fin] at this
                      omega)⟩⟩)
            (fun _ _ _ _ _ _ _ ↦ rfl) with
          ⟨mem3, hE3, hWr3, _⟩
        set st3 : PRAMState := { st2 with mem := mem3 }
        have hWrV : st3.mem (s.arrEnv 4) v.1 = sb2.mem (sb2.arrEnv 0) 0 := by
          have hw3 := hWr3 0 (by simp) (by simp)
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
              Function.update_of_ne (by decide : (11 : ℕ) ≠ 15), hst2E11, hst2A4, hst2A5] at hw3
          exact hw3
        refine ⟨st3, _, _, _, _, Eval.seq hSt1 (Eval.seq hCall2 hE3),
          ⟨hvLt, by rw [hWrV]; exact hAvLt 0 hAvPos, fun u huU hadj ↦ by
            rw [hWrV]; exact hAvNe 0 hAvPos u huU hadj⟩,
          by simp only [Wb, hik, ↓reduceDIte, WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg,
              WExpr.cost_load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
             have hW2' : W2 ≤ 900 * (G.degree
               ⟨s.mem (s.arrEnv 3) (lo + i), hvLt⟩ + 1) := hW2
             omega,
          by simp only [Db, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, List.map_cons,
              List.map_nil, List.foldr_cons, List.foldr_nil]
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
              · simp only [WExpr.reads_const, WExpr.reads_load, hst2A5, false_or] at h3d
                dsimp only [Rb]; rw [congrArg Prod.fst h3d]
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (AllocUnder.of_child hsb2A0))))),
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
      (fun t₁ ht₁ t₂ ht₂ hne p ⟨hR, hT⟩ ↦ by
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
  have hSolU_eq : ∀ u ∈ U, s'.mem (s.arrEnv 4) u.1 = s.mem (s.arrEnv 4) u.1 := fun u huU ↦
    hOth (s.arrEnv 4) u.1 fun i hi' hT ↦ by
      have hik : i < k := by simpa [s1] using hi'
      rcases hT with ⟨_, hEq⟩ | hAl
      · have hInW : u ∈ W_iso := (hCut.list_mem u).mpr ⟨lo + i, by omega, by omega, hEq.symm⟩
        exact Finset.disjoint_left.mp hCut.disj huU hInW
      · exact hFresh 4 (by decide) (AllocUnder.of_parChild hAl)
  have hSolW_spec : ∀ v ∈ W_iso,
      s'.mem (s.arrEnv 4) v.1 < G.degree v + 1 ∧
      ∀ u ∈ U, G.Adj v u → s'.mem (s.arrEnv 4) v.1 ≠ s.mem (s.arrEnv 4) u.1 := fun v hvW ↦ by
    rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
    have hi : idx - lo < (WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env := by
      simp [s1]; omega
    have hlo : lo + (idx - lo) = idx := by omega
    rcases hPost (idx - lo) hi with ⟨hvLt, hDeg, hNeU⟩
    have hvEq : (⟨s.mem (s.arrEnv 3) (lo + (idx - lo)), hvLt⟩ : Fin n) = v :=
      Fin.ext (show s.mem (s.arrEnv 3) (lo + (idx - lo)) = v.1 by rw [hlo]; exact hEq)
    have hMemEq : s'.mem (s.arrEnv 4) v.1 = (stF (idx - lo)).mem (s.arrEnv 4) v.1 :=
      hWr (idx - lo) hi (s.arrEnv 4) v.1 (Or.inl ⟨rfl, by rw [hlo]; exact hEq.symm⟩)
    rw [hMemEq]; rw [← hvEq]; exact ⟨hDeg, hNeU⟩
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
    ⟨fun v hv ↦ by
      rcases Finset.mem_union.mp hv with hvU | hvW
      · rw [hSolU_eq v hvU]; exact hSolU.1 v hvU
      · exact (hSolW_spec v hvW).1,
     fun u hu v hv hadj ↦ by
      rcases Finset.mem_union.mp hu with huU | huW <;>
        rcases Finset.mem_union.mp hv with hvU | hvW
      · rw [hSolU_eq u huU, hSolU_eq v hvU]; exact hSolU.2 u huU v hvU hadj
      · rw [hSolU_eq u huU]; exact ((hSolW_spec v hvW).2 u huU hadj.symm).symm
      · rw [hSolU_eq v hvU]; exact (hSolW_spec u huW).2 v hvU hadj
      · exact absurd hadj (hNoIsoAdj u huW v hvW)⟩,
    fun v hv ↦ by
      by_cases hvW : (⟨v, hv⟩ : Fin n) ∈ W_iso
      · have h1 := (hSolW_spec ⟨v, hv⟩ hvW).1
        dsimp only at h1
        have h2 := G.degree_lt_card_verts ⟨v, hv⟩; simp only [Fintype.card_fin] at h2; omega
      · have hEq : s'.mem (s.arrEnv 4) v = s.mem (s.arrEnv 4) v :=
          hOth (s.arrEnv 4) v fun i hi' hT ↦ by
            have hik : i < k := by simpa [s1] using hi'
            rcases hT with ⟨_, hEq⟩ | hAl
            · exact hvW ((hCut.list_mem ⟨v, hv⟩).mpr ⟨lo + i, by omega, by omega, hEq.symm⟩)
            · exact hFresh 4 (by decide) (AllocUnder.of_parChild hAl)
        rw [hEq]; exact hSolFit v hv,
    ?_, ?_⟩
  · have hSumEq : ∑ i ∈ Finset.range k, Wb i = 950 * ∑ v ∈ W_iso, (1 + G.degree v) := by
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
        280 * (Nat.clog 2 (n + 2) + 1) + 30 := Finset.sup_le fun _ _ ↦ le_refl _
    simp only [WExpr.cost_reg] at hDp ⊢
    omega

end Papers.arxiv_2608_08296

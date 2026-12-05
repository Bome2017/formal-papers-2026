module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.WordRAMGeneralMSRSub
import Mathlib.Tactic.Ring

/-!
# Word-RAM General-Graph Source Mapping and Reachability Lifting Subroutines

This module compiles the source-mapping and reachability-lifting subroutines used in the
general-graph reduction of `WordRAMGeneralMSR.lean`:

* `mapSourcesCode` (`Code .standard 10`): maps source vertices `S i` to their SCC indices
  `sccIndex G (S i)` in `O(a)` instructions.
* `liftReachCode` (`Code .standard 16`): lifts condensation-DAG reachability and
  `sccHasInternalEdge` back to exact general-graph non-reflexive reachability in `O(a * n)`
  instructions.

## Main results

* `Papers.arxiv_2606_25612.mapSourcesCode_spec`
* `Papers.arxiv_2606_25612.liftReachCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM

/-! ### Constructive decidability of non-reflexive reachability on finite digraphs -/

/-- Constructive Boolean test for non-reflexive reachability in a finite digraph via `bfsAux`. -/
@[expose] def reachableBool {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : Bool :=
  (List.finRange n).any fun w ↦ decide (G.Adj u w) && ((bfsAux G (fun _ ↦ true) w n).1 v).isSome

private theorem reflTransGen_of_bfsAux_some {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n) :
    ∀ (d : ℕ) (v : Fin n), (bfsAux G (fun _ ↦ true) w n).1 v = some d →
      Relation.ReflTransGen G.Adj w v := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have h0 := ((bfsAux_sound G (fun _ ↦ true) w rfl n).2 v 0 hv).2.2.1 rfl
    subst h0; exact .refl
  | succ d ih =>
    intro v hv
    obtain ⟨x, _, hdx, hadj⟩ := ((bfsAux_sound G (fun _ ↦ true) w rfl n).2 v (d + 1) hv).2.2.2
      (Nat.succ_pos d)
    exact (ih x (by simpa using hdx)).tail hadj

private theorem relatesInSteps_all_true {n : ℕ} (G : Digraph (Fin n)) {w v : Fin n} {k : ℕ}
    (h : Relation.RelatesInSteps G.Adj w v k) :
    Relation.RelatesInSteps (fun x y ↦ true = true ∧ true = true ∧ G.Adj x y) w v k := by
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hadj ih => exact .tail _ _ _ _ ih ⟨rfl, rfl, hadj⟩

/-- `reachableBool G u v = true` iff `Reachable G u v`. -/
theorem reachableBool_eq_true_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : reachableBool G u v = true ↔ Reachable G u v := by
  simp only [reachableBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨w, hadj, d, hbd⟩
    have hrt := reflTransGen_of_bfsAux_some G w d v hbd
    exact Relation.TransGen.head' hadj hrt
  · intro hr
    have hhead : ∀ x y, Relation.TransGen G.Adj x y →
        ∃ w, G.Adj x w ∧ Relation.ReflTransGen G.Adj w y := by
      intro x y hxy
      induction hxy with
      | single h => exact ⟨_, h, .refl⟩
      | tail _ h ih =>
        obtain ⟨w, hw, hrt⟩ := ih
        exact ⟨w, hw, hrt.tail h⟩
    obtain ⟨w, hadj, hrt⟩ := hhead u v hr
    obtain ⟨k, hkn, hsteps⟩ := exists_relatesInSteps_le_of_reflTransGen hrt
    obtain ⟨d, _, hbd⟩ :=
      bfsAux_complete G (fun _ ↦ true) w rfl k v (relatesInSteps_all_true G hsteps)
    exact ⟨w, hadj, d, bfsAux_mono G (fun _ ↦ true) w hkn hbd⟩

/-- Constructive `DecidableRel` instance for non-reflexive `Reachable G` on finite digraphs. -/
instance instDecidableRelReachable {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (Reachable G) :=
  fun u v ↦ decidable_of_iff (reachableBool G u v = true) (reachableBool_eq_true_iff G u v)

/-! ### 1. `mapSourcesCode`: map sources `S i` to SCC indices `sccIndex G (S i)` (`O(a)`) -/

section MapSources

private abbrev mA : Fin 10 := 0
private abbrev mBS : Fin 10 := 1
private abbrev mComp : Fin 10 := 2
private abbrev mOut : Fin 10 := 3
private abbrev m1 : Fin 10 := 4
private abbrev mI : Fin 10 := 5
private abbrev mAddr : Fin 10 := 6
private abbrev mVal : Fin 10 := 7

private def mapSourcesBody : Code .standard 10 :=
  ram[
    mAddr ← mBS + mI;
    mVal ← *mAddr;
    mAddr ← mComp + mVal;
    mVal ← *mAddr;
    mAddr ← mOut + mI;
    *mAddr ← mVal;
    mI ← mI + m1
  ]

/-- Map source vertices `S[0..a)` through `comp[0..n)` into `condS[0..a)` in `O(a)` instructions. -/
def mapSourcesCode : Code .standard 10 :=
  .seq (ram[ m1 ← #1; mI ← #0 ]) (.loop (.lt mI mA) mapSourcesBody)

theorem isRandFree_mapSourcesCode : mapSourcesCode.IsRandFree := by
  simp [mapSourcesCode, mapSourcesBody, Code.IsRandFree]

theorem not_readsWidth_mapSourcesCode : ¬ mapSourcesCode.ReadsWidth := by
  simp [mapSourcesCode, mapSourcesBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `mapSourcesCode`: writes `comp (S i)` to `baseOut + i` in `a * 9 + 4`
instructions. -/
theorem mapSourcesCode_spec {a n baseS baseComp baseOut w : ℕ}
    (S : Fin a → Fin n) (comp : Fin n → ℕ)
    (hdOS : DisjointRange baseOut a baseS a) (hdOC : DisjointRange baseOut a baseComp n)
    (hfit : Fits w (max (max (baseS + a) (baseComp + n)) (baseOut + a) + a + 2))
    {x : Data 10}
    (hA : x.regs 0 = a) (hBS : x.regs 1 = baseS)
    (hComp : x.regs 2 = baseComp) (hOut : x.regs 3 = baseOut)
    (hS : ∀ i : Fin a, x.mem (baseS + i.val) = (S i).val)
    (hC : ∀ u : Fin n, x.mem (baseComp + u.val) = comp u) :
    ∃ y : Data 10,
      ExecWithin w mapSourcesCode x y (a * 9 + 4) ∧
      (∀ i : Fin a, y.mem (baseOut + i.val) = comp (S i)) ∧
      (∀ addr, ¬ (baseOut ≤ addr ∧ addr < baseOut + a) → y.mem addr = x.mem addr) := by
  have hfS : Fits w (baseS + a) :=
    hfit.of_le (by have := le_max_left (baseS + a) (baseComp + n)
                   have := le_max_left (max (baseS + a) (baseComp + n)) (baseOut + a); omega)
  have hfC : Fits w (baseComp + n) :=
    hfit.of_le (by have := le_max_right (baseS + a) (baseComp + n)
                   have := le_max_left (max (baseS + a) (baseComp + n)) (baseOut + a); omega)
  have hfO : Fits w (baseOut + a) :=
    hfit.of_le (by have := le_max_right (max (baseS + a) (baseComp + n)) (baseOut + a); omega)
  let s1 := x.set m1 1
  let s2 := s1.set mI 0
  have es1 : ExecWithin (B := .standard) w (.op (.const m1 1)) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have es2 : ExecWithin (B := .standard) w (.op (.const mI 0)) s1 s2 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let Inv : ℕ → Data 10 → Prop := fun i s ↦
    s.regs mA = a ∧ s.regs mBS = baseS ∧ s.regs mComp = baseComp ∧ s.regs mOut = baseOut ∧
    s.regs m1 = 1 ∧ (∀ i' : Fin a, i'.val < i → s.mem (baseOut + i'.val) = comp (S i')) ∧
    (∀ addr, ¬ (baseOut ≤ addr ∧ addr < baseOut + a) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := 7)
    (index := mI) (limit := mA) (body := mapSourcesBody) (x := s2) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hi_lt ↦ by
      set i := s.regs mI with hi_eq
      let iFin : Fin a := ⟨i, hi_lt⟩
      have hSi : s.mem (baseS + i) = (S iFin).val := by
        rw [hs.2.2.2.2.2.2 _ (hdOS.symm.not_mem_of_mem ⟨by omega, by omega⟩)]; exact hS iFin
      have hCi : s.mem (baseComp + (S iFin).val) = comp (S iFin) := by
        rw [hs.2.2.2.2.2.2 _ (hdOC.symm.not_mem_of_mem ⟨by omega, by have := (S iFin).isLt; omega⟩)]
        exact hC (S iFin)
      let t1 := s.set mAddr (baseS + i)
      let t2 := t1.set mVal (S iFin).val
      let t3 := t2.set mAddr (baseComp + (S iFin).val)
      let t4 := t3.set mVal (comp (S iFin))
      let t5 := t4.set mAddr (baseOut + i)
      let t6 := t5.write (baseOut + i) (comp (S iFin))
      let t7 := t6.set mI (i + 1)
      have e1 : ExecWithin (B := .standard) w (.op (.bin .add mAddr mBS mI)) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.2.1, hi_eq.symm]) (hfS.of_le (by omega))
      have e2 : ExecWithin (B := .standard) w (.op (.load mVal mAddr)) t1 t2 1 :=
        execLoad (addr := baseS + i) (by simp [t1]) (by simpa [t1] using hSi)
      have e3 : ExecWithin (B := .standard) w (.op (.bin .add mAddr mComp mVal)) t2 t3 1 :=
        execBin (by simp [BinOp.eval, t2, t1, mComp, mVal, mAddr, hs.2.2.1])
          (hfC.of_le (by have := (S iFin).isLt; omega))
      have e4 : ExecWithin (B := .standard) w (.op (.load mVal mAddr)) t3 t4 1 :=
        execLoad (addr := baseComp + (S iFin).val) (by simp [t3])
          (by simpa [t3, t2, t1] using hCi)
      have e5 : ExecWithin (B := .standard) w (.op (.bin .add mAddr mOut mI)) t4 t5 1 :=
        execBin (by simp [BinOp.eval, t4, t3, t2, t1, mOut, mI, mVal, mAddr, hs.2.2.2.1,
          hi_eq.symm]) (hfO.of_le (by omega))
      have e6 : ExecWithin (B := .standard) w (.op (.store mAddr mVal)) t5 t6 1 :=
        execStore (by simp [t5]) (by simp [t5, t4, mAddr, mVal])
      have e7 : ExecWithin (B := .standard) w (.op (.bin .add mI mI m1)) t6 t7 1 :=
        execBin (by simp [BinOp.eval, t6, t5, t4, t3, t2, t1, mI, m1, mVal, mAddr, hi_eq.symm,
          hs.2.2.2.2.1]) (hfit.of_le (by omega))
      refine ⟨t7, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono (by decide),
        ⟨by simp [t7, t6, t5, t4, t3, t2, t1, mA, mI, mAddr, mVal, hs.1],
         by simp [t7, t6, t5, t4, t3, t2, t1, mBS, mI, mAddr, mVal, hs.2.1],
         by simp [t7, t6, t5, t4, t3, t2, t1, mComp, mI, mAddr, mVal, hs.2.2.1],
         by simp [t7, t6, t5, t4, t3, t2, t1, mOut, mI, mAddr, mVal, hs.2.2.2.1],
         by simp [t7, t6, t5, t4, t3, t2, t1, m1, mI, mAddr, mVal, hs.2.2.2.2.1],
         fun i' hi' ↦ by
           by_cases heq : i'.val = i
           · have hieq : i' = iFin := Fin.ext heq; subst hieq; simp [t7, t6, iFin]
           · have hne : baseOut + i'.val ≠ baseOut + i := by omega
             simp only [t7, t6, t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
               Function.update_of_ne hne]
             exact hs.2.2.2.2.2.1 i' (by omega),
         fun addr hout ↦ by
           have hne : addr ≠ baseOut + i := by omega
           simp only [t7, t6, t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
             Function.update_of_ne hne]
           exact hs.2.2.2.2.2.2 addr hout⟩, by simp [t7]⟩)
    (by simp [s2])
    ⟨by simp [s2, s1, mA, mI, m1, hA], by simp [s2, s1, mBS, mI, m1, hBS],
     by simp [s2, s1, mComp, mI, m1, hComp], by simp [s2, s1, mOut, mI, m1, hOut],
     by simp [s2, s1, m1, mI], fun _ h ↦ by simp [s2] at h, fun _ _ ↦ rfl⟩
  have hz_ex' : ExecWithin w (.loop (.lt mI mA) mapSourcesBody) s2 z (a * 9 + 2) :=
    hz_ex.mono (by simp [s2])
  exact ⟨z, ((es1.seq es2).seq hz_ex').mono (by omega), fun i ↦ hzP.2.2.2.2.2.1 i i.isLt,
    hzP.2.2.2.2.2.2⟩

end MapSources

/-! ### 2. `liftReachCode`: lift condensation reachability back to `G` (`O(a * n)`) -/

section LiftReach

private abbrev lA : Fin 16 := 0
private abbrev lN : Fin 16 := 1
private abbrev lPadN : Fin 16 := 2
private abbrev lCondS : Fin 16 := 3
private abbrev lComp : Fin 16 := 4
private abbrev lInt : Fin 16 := 5
private abbrev lCondR : Fin 16 := 6
private abbrev lR : Fin 16 := 7
private abbrev l0 : Fin 16 := 8
private abbrev l1 : Fin 16 := 9
private abbrev lI : Fin 16 := 10
private abbrev lV : Fin 16 := 11
private abbrev lCS : Fin 16 := 12
private abbrev lRowCR : Fin 16 := 13
private abbrev lRowR : Fin 16 := 14
private abbrev lAddr : Fin 16 := 15

private def liftReachInner : Code .standard 16 :=
  ram[
    lAddr ← lComp + lV;
    lAddr ← *lAddr;
    if lCS = lAddr then [
      lAddr ← lInt + lCS;
      lAddr ← *lAddr
    ] else [
      lAddr ← lRowCR + lAddr;
      lAddr ← *lAddr
    ];
    l0 ← lRowR + lV;
    *l0 ← lAddr;
    lV ← lV + l1
  ]

private def liftReachOuter : Code .standard 16 :=
  .seq (ram[
    lAddr ← lCondS + lI;
    lCS ← *lAddr;
    lRowCR ← lI * lPadN;
    lRowCR ← lCondR + lRowCR;
    lRowR ← lI * lN;
    lRowR ← lR + lRowR;
    lV ← #0
  ]) (.seq (.loop (.lt lV lN) liftReachInner) (ram[ lI ← lI + l1 ]))

/-- Lift condensation-DAG reachability `R'` and same-SCC internal-edge flags `hasInt` back to the
exact `a × n` reachability matrix of general digraph `G` in `O(a * n)` instructions. -/
def liftReachCode : Code .standard 16 :=
  .seq (ram[ l1 ← #1; lI ← #0 ]) (.loop (.lt lI lA) liftReachOuter)

theorem isRandFree_liftReachCode : liftReachCode.IsRandFree := by
  simp [liftReachCode, liftReachOuter, liftReachInner, Code.IsRandFree]

theorem not_readsWidth_liftReachCode : ¬ liftReachCode.ReadsWidth := by
  simp [liftReachCode, liftReachOuter, liftReachInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `liftReachCode`: writes
`BoolMatAt (fun i v ↦ decide (Reachable G (S i) v))` at `baseR` in `a * (n * 11 + 12) + 4`
instructions. -/
theorem liftReachCode_spec {a n N baseCondS baseComp baseHasInt baseCondR baseR w : ℕ}
    (hnN : n ≤ N) (G : Digraph (Fin n)) [DecidableRel G.Adj] (S : Fin a → Fin n)
    (hdRS : DisjointRange baseR (a * n) baseCondS a)
    (hdRC : DisjointRange baseR (a * n) baseComp n)
    (hdRI : DisjointRange baseR (a * n) baseHasInt N)
    (hdRCR : DisjointRange baseR (a * n) baseCondR (a * N))
    (hfit : Fits w (max (max (max (baseCondS + a) (baseComp + n)) (baseHasInt + N))
      (max (baseCondR + a * N) (baseR + a * n)) + a + n + 4))
    {x : Data 16}
    (hA : x.regs 0 = a) (hN : x.regs 1 = n)
    (hPadN : x.regs 2 = N)
    (hCondS : x.regs 3 = baseCondS) (hComp : x.regs 4 = baseComp)
    (hInt : x.regs 5 = baseHasInt) (hCondR : x.regs 6 = baseCondR)
    (hR : x.regs 7 = baseR)
    (hCS : ∀ i : Fin a, x.mem (baseCondS + i.val) = (sccIndex G (S i)).val)
    (hC : ∀ v : Fin n, x.mem (baseComp + v.val) = (sccIndex G v).val)
    (hHI : ∀ c : Fin (sccList G).length,
      x.mem (baseHasInt + c.val) = if sccHasInternalEdge G c then 1 else 0)
    (hCR : ∀ (i : Fin a) (c : Fin (sccList G).length),
      x.mem (baseCondR + i.val * N + c.val) =
        if Reachable (condensationDigraph G) (sccIndex G (S i)) c then 1 else 0) :
    ∃ y : Data 16,
      ExecWithin w liftReachCode x y (a * (n * 11 + 12) + 4) ∧
      BoolMatAt (Matrix.of fun i v ↦ decide (Reachable G (S i) v)) baseR y.mem ∧
      (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * n) → y.mem addr = x.mem addr) := by
  have hm : (sccList G).length ≤ N := le_trans (sccList_length_le G) hnN
  have hfCS : Fits w (baseCondS + a) :=
    hfit.of_le (by have := le_max_left (baseCondS + a) (baseComp + n)
                   have := le_max_left (max (baseCondS + a) (baseComp + n)) (baseHasInt + N)
                   have := le_max_left (max (max (baseCondS + a) (baseComp + n)) (baseHasInt + N))
                     (max (baseCondR + a * N) (baseR + a * n)); omega)
  have hfC : Fits w (baseComp + n) :=
    hfit.of_le (by have := le_max_right (baseCondS + a) (baseComp + n)
                   have := le_max_left (max (baseCondS + a) (baseComp + n)) (baseHasInt + N)
                   have := le_max_left (max (max (baseCondS + a) (baseComp + n)) (baseHasInt + N))
                     (max (baseCondR + a * N) (baseR + a * n)); omega)
  have hfI : Fits w (baseHasInt + N) :=
    hfit.of_le (by have := le_max_right (max (baseCondS + a) (baseComp + n)) (baseHasInt + N)
                   have := le_max_left (max (max (baseCondS + a) (baseComp + n)) (baseHasInt + N))
                     (max (baseCondR + a * N) (baseR + a * n)); omega)
  have hfCR : Fits w (baseCondR + a * N) :=
    hfit.of_le (by have := le_max_left (baseCondR + a * N) (baseR + a * n)
                   have := le_max_right (max (max (baseCondS + a) (baseComp + n)) (baseHasInt + N))
                     (max (baseCondR + a * N) (baseR + a * n)); omega)
  have hfR : Fits w (baseR + a * n) :=
    hfit.of_le (by have := le_max_right (baseCondR + a * N) (baseR + a * n)
                   have := le_max_right (max (max (baseCondS + a) (baseComp + n)) (baseHasInt + N))
                     (max (baseCondR + a * N) (baseR + a * n)); omega)
  let s1 := x.set l1 1
  let s2 := s1.set lI 0
  have es1 : ExecWithin (B := .standard) w (.op (.const l1 1)) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have es2 : ExecWithin (B := .standard) w (.op (.const lI 0)) s1 s2 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let OInv : ℕ → Data 16 → Prop := fun i s ↦
    s.regs lA = a ∧ s.regs lN = n ∧ s.regs lPadN = N ∧ s.regs lCondS = baseCondS ∧
    s.regs lComp = baseComp ∧ s.regs lInt = baseHasInt ∧ s.regs lCondR = baseCondR ∧
    s.regs lR = baseR ∧ s.regs l1 = 1 ∧
    (∀ i' : Fin a, i'.val < i → ∀ v : Fin n,
      s.mem (baseR + i'.val * n + v.val) = if Reachable G (S i') v then 1 else 0) ∧
    (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * n) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := n * 11 + 10)
    (index := lI) (limit := lA) (body := liftReachOuter) (x := s2) OInv
    (fun s hs ↦ hs.1)
    (fun s hs hi_lt ↦ by
      set i := s.regs lI with hi_eq
      let iFin : Fin a := ⟨i, hi_lt⟩
      let cs := (sccIndex G (S iFin)).val
      have hcs_lt : cs < N := lt_of_lt_of_le (sccIndex G (S iFin)).isLt hm
      have hiN : (i + 1) * N ≤ a * N := Nat.mul_le_mul_right N hi_lt
      have hiN2 : i * N + N = (i + 1) * N := by ring
      have hin : (i + 1) * n ≤ a * n := Nat.mul_le_mul_right n hi_lt
      have hin2 : i * n + n = (i + 1) * n := by ring
      have hCS_mem : s.mem (baseCondS + i) = cs := by
        rw [hs.2.2.2.2.2.2.2.2.2.2 _
          (hdRS.symm.not_mem_of_mem (x := baseCondS + i) ⟨by omega, by omega⟩)]
        exact hCS iFin
      let p1 := s.set lAddr (baseCondS + i)
      let p2 := p1.set lCS cs
      let p3 := p2.set lRowCR (i * N)
      let p4 := p3.set lRowCR (baseCondR + i * N)
      let p5 := p4.set lRowR (i * n)
      let p6 := p5.set lRowR (baseR + i * n)
      let p7 := p6.set lV 0
      have ep1 : ExecWithin (B := .standard) w (.op (.bin .add lAddr lCondS lI)) s p1 1 :=
        execBin (by simp [BinOp.eval, hs.2.2.2.1, hi_eq.symm]) (hfCS.of_le (by omega))
      have ep2 : ExecWithin (B := .standard) w (.op (.load lCS lAddr)) p1 p2 1 :=
        execLoad (addr := baseCondS + i) (by simp [p1]) (by simpa [p1] using hCS_mem)
      have ep3 : ExecWithin (B := .standard) w (.op (.bin .mul lRowCR lI lPadN)) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, lI, lPadN, lCS, lAddr, hi_eq.symm, hs.2.2.1])
          (hfCR.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w (.op (.bin .add lRowCR lCondR lRowCR)) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, lRowCR, lCondR, lCS, lAddr, hs.2.2.2.2.2.2.1])
          (hfCR.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w (.op (.bin .mul lRowR lI lN)) p4 p5 1 :=
        execBin (by simp [BinOp.eval, p4, p3, p2, p1, lI, lN, lRowCR, lCS, lAddr,
          hi_eq.symm, hs.2.1]) (hfR.of_le (by omega))
      have ep6 : ExecWithin (B := .standard) w (.op (.bin .add lRowR lR lRowR)) p5 p6 1 :=
        execBin (by simp [BinOp.eval, p5, p4, p3, p2, p1, lRowR, lR, lRowCR, lCS, lAddr,
          hs.2.2.2.2.2.2.2.1]) (hfR.of_le (by omega))
      have ep7 : ExecWithin (B := .standard) w (.op (.const lV 0)) p6 p7 1 :=
        execConst (hfit.of_le (Nat.zero_le _))
      let IInv : ℕ → Data 16 → Prop := fun v t ↦
        t.regs lA = a ∧ t.regs lN = n ∧ t.regs lPadN = N ∧ t.regs lCondS = baseCondS ∧
        t.regs lComp = baseComp ∧ t.regs lInt = baseHasInt ∧ t.regs lCondR = baseCondR ∧
        t.regs lR = baseR ∧ t.regs l1 = 1 ∧ t.regs lI = i ∧ t.regs lCS = cs ∧
        t.regs lRowCR = baseCondR + i * N ∧ t.regs lRowR = baseR + i * n ∧
        (∀ i' : Fin a, i'.val < i → ∀ v' : Fin n,
          t.mem (baseR + i'.val * n + v'.val) = if Reachable G (S i') v' then 1 else 0) ∧
        (∀ v' : Fin n, v'.val < v →
          t.mem (baseR + i * n + v'.val) = if Reachable G (S iFin) v' then 1 else 0) ∧
        (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * n) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := 9)
        (index := lV) (limit := lN) (body := liftReachInner) (x := p7) IInv
        (fun t ht ↦ ht.2.1)
        (fun t ht hv_lt ↦ by
          set v := t.regs lV with hv_eq
          let vFin : Fin n := ⟨v, hv_lt⟩
          let cv := (sccIndex G vFin).val
          have hcv_lt : cv < N := lt_of_lt_of_le (sccIndex G vFin).isLt hm
          have hCv_mem : t.mem (baseComp + v) = cv := by
            rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _
              (hdRC.symm.not_mem_of_mem (x := baseComp + v) ⟨by omega, by omega⟩)]
            exact hC vFin
          let t1 := t.set lAddr (baseComp + v)
          let t2 := t1.set lAddr cv
          have et1 : ExecWithin (B := .standard) w (.op (.bin .add lAddr lComp lV)) t t1 1 :=
            execBin (by simp [BinOp.eval, ht.2.2.2.2.1, hv_eq.symm]) (hfC.of_le (by omega))
          have et2 : ExecWithin (B := .standard) w (.op (.load lAddr lAddr)) t1 t2 1 :=
            execLoad (addr := baseComp + v) (by simp [t1]) (by simpa [t1] using hCv_mem)
          let rVal : ℕ := if Reachable G (S iFin) vFin then 1 else 0
          have hbr : ∃ t4 : Data 16,
              ExecWithin w (.branch (.eq lCS lAddr)
                (.seq (.op (.bin .add lAddr lInt lCS)) (.op (.load lAddr lAddr)))
                (.seq (.op (.bin .add lAddr lRowCR lAddr)) (.op (.load lAddr lAddr)))) t2 t4 4 ∧
              t4.regs lAddr = rVal ∧ t4.mem = t.mem ∧
              (∀ reg : Fin 16, reg ≠ lAddr → t4.regs reg = t.regs reg) := by
            have ht2_cs : t2.regs lCS = cs := by
              simp [t2, t1, lCS, lAddr, ht.2.2.2.2.2.2.2.2.2.2.1]
            by_cases hsame : cs = cv
            · have hscc_eq : sccIndex G (S iFin) = sccIndex G vFin := Fin.ext hsame
              have hval_eq :
                  (if sccHasInternalEdge G (sccIndex G (S iFin)) then 1 else 0) = rVal := by
                have hiff : Reachable G (S iFin) vFin ↔
                    sccHasInternalEdge G (sccIndex G (S iFin)) := by
                  rw [reachable_iff_condensation]
                  simp [hscc_eq]
                simp [rVal, hiff]
              have hHI_mem : t2.mem (baseHasInt + cs) = rVal := by
                rw [show t2.mem _ = t.mem _ from rfl,
                  ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _
                    (hdRI.symm.not_mem_of_mem (x := baseHasInt + cs) ⟨by omega, by omega⟩),
                  hHI (sccIndex G (S iFin)), hval_eq]
              let t3 := t2.set lAddr (baseHasInt + cs)
              let t4 := t3.set lAddr rVal
              have et3 : ExecWithin (B := .standard) w (.op (.bin .add lAddr lInt lCS)) t2 t3 1 :=
                execBin (by simp [BinOp.eval, ht2_cs, t2, t1, lInt, lAddr, ht.2.2.2.2.2.1])
                  (hfI.of_le (by omega))
              have et4 : ExecWithin (B := .standard) w (.op (.load lAddr lAddr)) t3 t4 1 :=
                execLoad (addr := baseHasInt + cs) (by simp [t3]) (by simpa [t3] using hHI_mem)
              refine ⟨t4, (ExecWithin.branch_pos (T := 2)
                (by rw [Cond.holds_eq, ht2_cs]; simp [t2, hsame]) (et3.seq et4)).mono (by decide),
                by simp [t4], rfl, fun reg hne ↦ by
                  simp [t4, t3, t2, t1, Data.set_regs, Function.update_of_ne hne]⟩
            · have hscc_ne : sccIndex G (S iFin) ≠ sccIndex G vFin :=
                fun h ↦ hsame (congrArg Fin.val h)
              have hval_eq : (if Reachable (condensationDigraph G) (sccIndex G (S iFin))
                  (sccIndex G vFin) then 1 else 0) = rVal := by
                have hiff : Reachable G (S iFin) vFin ↔
                    Reachable (condensationDigraph G) (sccIndex G (S iFin)) (sccIndex G vFin) := by
                  rw [reachable_iff_condensation]
                  simp [hscc_ne]
                simp [rVal, hiff]
              have hCR_mem : t2.mem (baseCondR + i * N + cv) = rVal := by
                rw [show t2.mem _ = t.mem _ from rfl,
                  ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _
                    (hdRCR.symm.not_mem_of_mem (x := baseCondR + i * N + cv) ⟨by omega, by omega⟩),
                  hCR iFin (sccIndex G vFin), hval_eq]
              let t3 := t2.set lAddr (baseCondR + i * N + cv)
              let t4 := t3.set lAddr rVal
              have et3 : ExecWithin (B := .standard) w
                  (.op (.bin .add lAddr lRowCR lAddr)) t2 t3 1 :=
                execBin (by simp [BinOp.eval, t2, t1, lRowCR, lAddr, ht.2.2.2.2.2.2.2.2.2.2.2.1])
                  (hfCR.of_le (by omega))
              have et4 : ExecWithin (B := .standard) w (.op (.load lAddr lAddr)) t3 t4 1 :=
                execLoad (addr := baseCondR + i * N + cv) (by simp [t3])
                  (by simpa [t3] using hCR_mem)
              refine ⟨t4, (ExecWithin.branch_neg (T := 2)
                (by rw [Cond.holds_eq, ht2_cs]; simp [t2, hsame]) (et3.seq et4)).mono (by decide),
                by simp [t4], rfl, fun reg hne ↦ by
                  simp [t4, t3, t2, t1, Data.set_regs, Function.update_of_ne hne]⟩
          obtain ⟨t4, ht4_ex, ht4_val, ht4_mem, ht4_reg⟩ := hbr
          let t5 := t4.set l0 (baseR + i * n + v)
          let t6 := t5.write (baseR + i * n + v) rVal
          let t7 := t6.set lV (v + 1)
          have et5 : ExecWithin (B := .standard) w (.op (.bin .add l0 lRowR lV)) t4 t5 1 :=
            execBin (by simp [BinOp.eval, ht4_reg lRowR (by decide), ht4_reg lV (by decide),
              ht.2.2.2.2.2.2.2.2.2.2.2.2.1, hv_eq.symm]) (hfR.of_le (by omega))
          have et6 : ExecWithin (B := .standard) w (.op (.store l0 lAddr)) t5 t6 1 :=
            execStore (by simp [t5]) (by simp [t5, l0, lAddr, ht4_val])
          have et7 : ExecWithin (B := .standard) w (.op (.bin .add lV lV l1)) t6 t7 1 :=
            execBin (by simp [BinOp.eval, t6, t5, lV, l0, l1, ht4_reg lV (by decide),
              ht4_reg l1 (by decide), hv_eq.symm, ht.2.2.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
          refine ⟨t7, (et1.seq (et2.seq (ht4_ex.seq (et5.seq (et6.seq et7))))).mono (by decide),
            ⟨by simp [t7, t6, t5, lA, lV, l0, ht4_reg lA (by decide), ht.1],
             by simp [t7, t6, t5, lN, lV, l0, ht4_reg lN (by decide), ht.2.1],
             by simp [t7, t6, t5, lPadN, lV, l0, ht4_reg lPadN (by decide), ht.2.2.1],
             by simp [t7, t6, t5, lCondS, lV, l0, ht4_reg lCondS (by decide), ht.2.2.2.1],
             by simp [t7, t6, t5, lComp, lV, l0, ht4_reg lComp (by decide), ht.2.2.2.2.1],
             by simp [t7, t6, t5, lInt, lV, l0, ht4_reg lInt (by decide), ht.2.2.2.2.2.1],
             by simp [t7, t6, t5, lCondR, lV, l0, ht4_reg lCondR (by decide), ht.2.2.2.2.2.2.1],
             by simp [t7, t6, t5, lR, lV, l0, ht4_reg lR (by decide), ht.2.2.2.2.2.2.2.1],
             by simp [t7, t6, t5, l1, lV, l0, ht4_reg l1 (by decide), ht.2.2.2.2.2.2.2.2.1],
             by simp [t7, t6, t5, lI, lV, l0, ht4_reg lI (by decide), ht.2.2.2.2.2.2.2.2.2.1],
             by simp [t7, t6, t5, lCS, lV, l0, ht4_reg lCS (by decide), ht.2.2.2.2.2.2.2.2.2.2.1],
             by simp [t7, t6, t5, lRowCR, lV, l0, ht4_reg lRowCR (by decide),
               ht.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp [t7, t6, t5, lRowR, lV, l0, ht4_reg lRowR (by decide),
               ht.2.2.2.2.2.2.2.2.2.2.2.2.1],
             fun i' hi' v' ↦ by
               have hne : baseR + i'.val * n + v'.val ≠ baseR + i * n + v := by
                 have h1 := Nat.mul_le_mul_right n (by omega : i'.val + 1 ≤ i)
                 have h2 : i'.val * n + n = (i'.val + 1) * n := by ring
                 have := v'.isLt; omega
               simp only [t7, t6, t5, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
                 ht4_mem]
               exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i' hi' v',
             fun v' hv' ↦ by
               by_cases hveq : v'.val = v
               · have hve : v' = vFin := Fin.ext hveq; subst hve; simp [t7, t6, rVal, vFin]
               · have hne : baseR + i * n + v'.val ≠ baseR + i * n + v := by omega
                 simp only [t7, t6, t5, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
                   ht4_mem]
                 exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v' (by omega),
             fun addr hout ↦ by
               have hne : addr ≠ baseR + i * n + v := by omega
               simp only [t7, t6, t5, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
                 ht4_mem]
               exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 addr hout⟩, by simp [t7]⟩)
        (by simp [p7])
        ⟨by simp [p7, p6, p5, p4, p3, p2, p1, lA, lV, lRowR, lRowCR, lCS, lAddr, hs.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lN, lV, lRowR, lRowCR, lCS, lAddr, hs.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lPadN, lV, lRowR, lRowCR, lCS, lAddr, hs.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lCondS, lV, lRowR, lRowCR, lCS, lAddr, hs.2.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lComp, lV, lRowR, lRowCR, lCS, lAddr, hs.2.2.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lInt, lV, lRowR, lRowCR, lCS, lAddr, hs.2.2.2.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lCondR, lV, lRowR, lRowCR, lCS, lAddr,
           hs.2.2.2.2.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lR, lV, lRowR, lRowCR, lCS, lAddr,
           hs.2.2.2.2.2.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, l1, lV, lRowR, lRowCR, lCS, lAddr,
           hs.2.2.2.2.2.2.2.2.1],
         by simp [p7, p6, p5, p4, p3, p2, p1, lI, lV, lRowR, lRowCR, lCS, lAddr, hi_eq.symm],
         by simp [p7, p6, p5, p4, p3, p2, lCS, lV, lRowR, lRowCR],
         by simp [p7, p6, p5, p4, lRowCR, lV, lRowR], by simp [p7, p6, lRowR, lV],
         hs.2.2.2.2.2.2.2.2.2.1, fun _ hv ↦ by simp [p7] at hv, hs.2.2.2.2.2.2.2.2.2.2⟩
      let q1 := q.set lI (i + 1)
      have eq1 : ExecWithin (B := .standard) w (.op (.bin .add lI lI l1)) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.2.2.2.2.2.2.2.2.1, hqP.2.2.2.2.2.2.2.2.1])
          (hfit.of_le (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt lV lN) liftReachInner) p7 q (n * 11 + 2) :=
        hq_ex.mono (by simp [p7])
      refine ⟨q1, ((ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq ep7)))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨by simp [q1, lA, lI, hqP.1], by simp [q1, lN, lI, hqP.2.1],
         by simp [q1, lPadN, lI, hqP.2.2.1], by simp [q1, lCondS, lI, hqP.2.2.2.1],
         by simp [q1, lComp, lI, hqP.2.2.2.2.1], by simp [q1, lInt, lI, hqP.2.2.2.2.2.1],
         by simp [q1, lCondR, lI, hqP.2.2.2.2.2.2.1], by simp [q1, lR, lI, hqP.2.2.2.2.2.2.2.1],
         by simp [q1, l1, lI, hqP.2.2.2.2.2.2.2.2.1],
         fun i' hi' v' ↦ by
           by_cases hieq : i'.val = i
           · have hfeq : i' = iFin := Fin.ext hieq; subst hfeq
             exact hqP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v' v'.isLt
           · exact hqP.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i' (by omega) v',
         hqP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s2])
    ⟨by simp [s2, s1, lA, lI, l1, hA], by simp [s2, s1, lN, lI, l1, hN],
     by simp [s2, s1, lPadN, lI, l1, hPadN], by simp [s2, s1, lCondS, lI, l1, hCondS],
     by simp [s2, s1, lComp, lI, l1, hComp], by simp [s2, s1, lInt, lI, l1, hInt],
     by simp [s2, s1, lCondR, lI, l1, hCondR], by simp [s2, s1, lR, lI, l1, hR],
     by simp [s2, s1, l1, lI], fun _ h _ ↦ by simp [s2] at h, fun _ _ ↦ rfl⟩
  have hz_ex' : ExecWithin w (.loop (.lt lI lA) liftReachOuter) s2 z (a * (n * 11 + 12) + 2) :=
    hz_ex.mono (by simp [s2])
  exact ⟨z, ((es1.seq es2).seq hz_ex').mono (by omega),
    fun i v ↦ by simpa using hzP.2.2.2.2.2.2.2.2.2.1 i i.isLt v,
    hzP.2.2.2.2.2.2.2.2.2.2⟩

end LiftReach

end Papers.arxiv_2606_25612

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

public import Papers.arxiv_2608_08296.DegreeSort
public import Papers.arxiv_2608_08296.Primitives
public import Papers.arxiv_2608_08296.SparsificationMath
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Subgraph Two-Graph Sparsification Prep & Pairing Phases

This module implements and verifies the preprocessing and degree-sorted involution phases of
`Lemma~\ref{lem:two-graph-sparsification}` (`main.tex` L264–269, L310–419) on any induced
subgraph `G[A]` stored via a slice `actData[actStart .. actStart + n')` and internal CSR
delimiters `[leftDel[v], rightDel[v])`:

1. `SubgraphSlice`: predicate capturing a valid induced-subgraph slice in PRAM memory.
2. `twoGraphPrepProg`: computes internal degrees, exclusive prefix sums `edgeOff` (`twoM = 2 m'`),
   and maximum degree `(Δ, iMax)` in `O(n')` work and `O(log n')` depth.
3. `twoGraphPairProg`: sorts vertices by degree via `degreeSortArrayProg` and populates the
   involution pair maps `pairOf[v]` and `inSigma[v]` (only at `v ∈ A`) in `O(n' + m')` work and
   `O(log n')` depth.

## Main definitions

- `SubgraphSlice`: induced subgraph representation on a slice of `actData` with CSR delimiters.
- `twoGraphPrepProg`, `twoGraphPairProg`.

## Main results

- `eval_twoGraphPrepProg`, `eval_twoGraphPairProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Induced subgraph slice representation in PRAM memory -/

/-- Predicate asserting that `actData[actStart .. actStart + n')` lists the distinct vertices of
`A : Finset (Fin n)` and for every `v ∈ A`, `adjData[leftDel[v] .. rightDel[v])` is a duplicate-free
list of all neighbors of `v` in `A`. -/
structure SubgraphSlice {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (w : ℕ) (mem : Mem)
    (actData adjData leftDel rightDel : ArrId) (actStart n' : ℕ) : Prop where
  /-- Every active entry in the slice is a valid vertex `< n`. -/
  act_lt : ∀ i < n', mem actData (actStart + i) < n
  /-- Distinct slice positions hold distinct vertices. -/
  act_inj : ∀ i₁ < n', ∀ i₂ < n',
    mem actData (actStart + i₁) = mem actData (actStart + i₂) → i₁ = i₂
  /-- Exact vertex set membership in `A`. -/
  act_mem : ∀ v : Fin n,
    v ∈ A ↔ ∃ i < n', mem actData (actStart + i) = v.1
  /-- Delimiter ordering and word fitting for every `v ∈ A`. -/
  del_le : ∀ v ∈ A, mem leftDel v.1 ≤ mem rightDel v.1 ∧ mem rightDel v.1 < 2 ^ w
  /-- Every internal adjacency entry is a valid vertex `< n`. -/
  adj_lt : ∀ v ∈ A, ∀ j, mem leftDel v.1 ≤ j → j < mem rightDel v.1 → mem adjData j < n
  /-- No duplicate neighbors within `v`'s internal slice. -/
  adj_nodup : ∀ v ∈ A, ∀ j₁ j₂,
    mem leftDel v.1 ≤ j₁ → j₁ < mem rightDel v.1 →
    mem leftDel v.1 ≤ j₂ → j₂ < mem rightDel v.1 →
    mem adjData j₁ = mem adjData j₂ → j₁ = j₂
  /-- Exact internal neighborhood characterization for every `v ∈ A`. -/
  adj_mem : ∀ v ∈ A, ∀ u : Fin n,
    (u ∈ A ∧ G.Adj v u) ↔
      ∃ j, mem leftDel v.1 ≤ j ∧ j < mem rightDel v.1 ∧ mem adjData j = u.1

theorem SubgraphSlice.card_eq {n w actStart n' : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {mem : Mem} {actData adjData leftDel rightDel : ArrId}
    (h : SubgraphSlice G A w mem actData adjData leftDel rightDel actStart n') :
    A.card = n' := by
  let f : Fin n' → Fin n := fun i ↦ ⟨mem actData (actStart + i.1), h.act_lt i.1 i.2⟩
  have hfInj : Function.Injective f := fun i₁ i₂ heq ↦
    Fin.ext (h.act_inj i₁.1 i₁.2 i₂.1 i₂.2 (congrArg Fin.val heq))
  have hImg : Finset.univ.image f = A := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, h.act_mem v]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨i, hi, hv⟩; exact ⟨⟨i, hi⟩, Fin.ext hv⟩
  rw [← hImg, Finset.card_image_of_injective _ hfInj, Finset.card_fin]

theorem SubgraphSlice.deg_eq {n w actStart n' : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {mem : Mem} {actData adjData leftDel rightDel : ArrId}
    (h : SubgraphSlice G A w mem actData adjData leftDel rightDel actStart n')
    {v : Fin n} (hv : v ∈ A) :
    mem rightDel v.1 - mem leftDel v.1 = inducedDeg G A v := by
  set lo := mem leftDel v.1
  set hi := mem rightDel v.1
  have hle : lo ≤ hi := (h.del_le v hv).1
  let f : Fin (hi - lo) → Fin n := fun q ↦ ⟨mem adjData (lo + q.1),
    h.adj_lt v hv (lo + q.1) (by omega) (by omega)⟩
  have hfInj : Function.Injective f := fun q₁ q₂ heq ↦ by
    have h1 := h.adj_nodup v hv (lo + q₁.1) (lo + q₂.1) (by omega) (by omega)
      (by omega) (by omega) (congrArg Fin.val heq)
    exact Fin.ext (by omega)
  have hImg : Finset.univ.image f = A.filter (G.Adj v) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, h.adj_mem v hv u]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨lo + q.1, by omega, by omega, rfl⟩
    · rintro ⟨j, hj1, hj2, hju⟩
      exact ⟨⟨j - lo, by omega⟩, Fin.ext (by
        change mem adjData (lo + (j - lo)) = u.1
        rw [Nat.add_sub_of_le hj1]; exact hju)⟩
  rw [inducedDeg_eq_card_filter, ← hImg, Finset.card_image_of_injective _ hfInj, Finset.card_fin]

theorem SubgraphSlice.sum_deg_eq {n w actStart n' : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Finset (Fin n)} {mem : Mem}
    {actData adjData leftDel rightDel : ArrId}
    (h : SubgraphSlice G A w mem actData adjData leftDel rightDel actStart n') :
    ∑ i ∈ Finset.range n',
      (mem rightDel (mem actData (actStart + i)) - mem leftDel (mem actData (actStart + i))) =
      2 * inducedEdgeCount G A := by
  rw [two_mul_inducedEdgeCount]
  let f : Fin n' → Fin n := fun i ↦ ⟨mem actData (actStart + i.1), h.act_lt i.1 i.2⟩
  have hfInj : Function.Injective f := fun i₁ i₂ heq ↦
    Fin.ext (h.act_inj i₁.1 i₁.2 i₂.1 i₂.2 (congrArg Fin.val heq))
  have hImg : Finset.univ.image f = A := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, h.act_mem v]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨i, hi, hv⟩; exact ⟨⟨i, hi⟩, Fin.ext hv⟩
  have hSumEq : ∑ v ∈ A, inducedDeg G A v = ∑ i : Fin n', inducedDeg G A (f i) := by
    have h1 := Finset.sum_image (f := inducedDeg G A) (s := Finset.univ) (g := f)
      (fun a _ b _ heq ↦ hfInj heq)
    rwa [hImg] at h1
  rw [hSumEq, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin' := Finset.mem_range.mp hi
  simp only [hin', dite_true]
  have hMem : f ⟨i, hin'⟩ ∈ A := (h.act_mem _).mpr ⟨i, hin', rfl⟩
  exact h.deg_eq hMem

theorem SubgraphSlice.sum_neighbors_eq {n w actStart n' : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Finset (Fin n)} {mem : Mem}
    {actData adjData leftDel rightDel : ArrId}
    (h : SubgraphSlice G A w mem actData adjData leftDel rightDel actStart n')
    {v : Fin n} (hv : v ∈ A) (g : Fin n → ℕ) :
    ∑ q ∈ Finset.range (mem rightDel v.1 - mem leftDel v.1),
      (if hu : mem adjData (mem leftDel v.1 + q) < n then
        g ⟨mem adjData (mem leftDel v.1 + q), hu⟩
      else 0) =
      ∑ u ∈ A, if G.Adj v u then g u else 0 := by
  set lo := mem leftDel v.1
  set hi := mem rightDel v.1
  have hle : lo ≤ hi := (h.del_le v hv).1
  let f : Fin (hi - lo) → Fin n := fun q ↦ ⟨mem adjData (lo + q.1),
    h.adj_lt v hv (lo + q.1) (by omega) (by omega)⟩
  have hfInj : Function.Injective f := fun q₁ q₂ heq ↦ by
    have h1 := h.adj_nodup v hv (lo + q₁.1) (lo + q₂.1) (by omega) (by omega)
      (by omega) (by omega) (congrArg Fin.val heq)
    exact Fin.ext (by omega)
  have hImg : Finset.univ.image f = A.filter (G.Adj v) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, h.adj_mem v hv u]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨lo + q.1, by omega, by omega, rfl⟩
    · rintro ⟨j, hj1, hj2, hju⟩
      exact ⟨⟨j - lo, by omega⟩, Fin.ext (by
        change mem adjData (lo + (j - lo)) = u.1
        rw [Nat.add_sub_of_le hj1]; exact hju)⟩
  rw [← Finset.sum_filter, ← hImg, Finset.sum_image (fun a _ b _ heq ↦ hfInj heq),
    Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hql := Finset.mem_range.mp hq
  have hu : mem adjData (lo + q) < n := h.adj_lt v hv (lo + q) (by omega) (by omega)
  simp [hql, hu, f]

/-! ### Phase 1: `twoGraphPrepProg` (degrees, edge offsets, max degree) -/

/-- Computes `deg[i] = rightDel[v_i] - leftDel[v_i]` (`arr 6`), prefix sums `edgeOff` (`arr 7`)
with total `twoM = 2 m'` (`reg 2`), and `(Δ, iMax)` (`reg 3, reg 4`) for `n' ≥ 1`. -/
def twoGraphPrepProg : PRAMProg :=
  .seq (.allocFill 6 15 (.reg 0)
    (.sub (.load 3 (.load 0 (.add (.reg 1) (.reg 15))))
      (.load 2 (.load 0 (.add (.reg 1) (.reg 15)))))) <|
  .seq (.call [.reg 0] [6] [2] [7] prefixSumProg) <|
  .call [.reg 0] [6] [3, 4] [] argMaxProg

theorem eval_twoGraphPrepProg {w n n' actStart : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hn'Pos : 1 ≤ n')
    (hBound : 16 * (n + inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n') (he1 : s.env 1 = actStart)
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n') :
    ∃ s' W D R T,
      Eval .crew w twoGraphPrepProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = actStart ∧
      s'.env 2 = 2 * inducedEdgeCount G A ∧
      s'.env 3 = inducedMaxDeg G A ∧
      (∃ h4 : s'.env 4 < n',
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + s'.env 4), hSlice.act_lt _ h4⟩ =
          inducedMaxDeg G A) ∧
      (∀ reg ≤ 5, s'.arrEnv reg = s.arrEnv reg) ∧
      AllocUnder sc baseNext (s'.arrEnv 6) ∧
      AllocUnder sc baseNext (s'.arrEnv 7) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 6) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 7) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (i : ℕ) (hi : i < n'),
        s'.mem (s'.arrEnv 6) i =
          inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩) ∧
      (∀ i ≤ n',
        s'.mem (s'.arrEnv 7) i =
          ∑ j ∈ Finset.range i,
            if hj : j < n' then
              inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + j), hSlice.act_lt j hj⟩
            else 0) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
        (p.1 = s.arrEnv 2 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 3 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 720 * (n' + 1) ∧
      D ≤ 320 * (Nat.clog 2 n' + 1) := by
  have hn'Le : n' ≤ n := by
    rw [← hSlice.card_eq]
    exact le_trans (Finset.card_le_univ A) (by simp)
  set m' := inducedEdgeCount G A
  let degArr : ArrId := s.nextArr :: s.scope
  have hDegA : AllocUnder sc baseNext degArr :=
    hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope s.nextArr)
  let degE : WExpr :=
    .sub (.load 3 (.load 0 (.add (.reg 1) (.reg 15))))
      (.load 2 (.load 0 (.add (.reg 1) (.reg 15))))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 0) (initExpr := degE) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hin : i < n' := by simpa [he0] using hi
        set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hin⟩
        have hvA : v ∈ A := (hSlice.act_mem v).mpr ⟨i, hin, rfl⟩
        have hAddF : (WExpr.add (.reg 1) (.reg 15)).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_add (WExpr.fits_reg (by simp [he1]; omega))
            (WExpr.fits_reg (by simp; omega)) (by simp [he1]; omega)
        have hVEv : (WExpr.load 0 (.add (.reg 1) (.reg 15))).eval w s.mem s.arrEnv
            (Function.update s.env 15 i) = v.1 := by
          simp [he1, v]
        have hVF : (WExpr.load 0 (.add (.reg 1) (.reg 15))).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_load hAddF (by
            change (WExpr.load 0 (.add (.reg 1) (.reg 15))).eval w s.mem s.arrEnv
              (Function.update s.env 15 i) < 2 ^ w
            rw [hVEv]; have := v.isLt; omega)
        have hDel := hSlice.del_le v hvA
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load hVF (by rw [hVEv]; omega))
          (WExpr.fits_load hVF (by rw [hVEv]; omega))⟩) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 6 degArr, nextArr := s.nextArr + 1 }
  have hs1_deg : ∀ (i : ℕ) (hi : i < n'),
      s1.mem degArr i = inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ := by
    intro i hi
    have hw := hw1 i (by simpa [he0] using hi)
    change mem1 degArr i = _
    rw [hw]
    simp only [degE, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        WordBinOp.eval_add, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15),
        he1]
    set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
    exact hSlice.deg_eq ((hSlice.act_mem v).mpr ⟨i, hi, rfl⟩)
  have hs1_sum : ∑ i ∈ Finset.range n', s1.mem degArr i = 2 * m' := by
    rw [← hSlice.sum_deg_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    rw [hs1_deg i hin]
    exact (hSlice.deg_eq ((hSlice.act_mem _).mpr ⟨i, hin, rfl⟩)).symm
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([6].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = n' := he0
  have hsc2_a0 : sc2.arrEnv 0 = degArr := by simp [sc2, s1]
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0, hsc2_a0, hs1_sum]; omega) with
    ⟨sb2, W2, D2, R2, T2, hEb2, _, _, hsb2A0, hTb2, hRb2, hsb2_0, hsb2_mem, hW2, hD2⟩
  rw [hsc2_0, hsc2_a0, hs1_sum] at hsb2_0
  rw [hsc2_0] at hW2 hD2
  have hCall2 : Eval .crew w (.call [.reg 0] [6] [2] [7] prefixSumProg) s1 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1, he0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [2] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [7] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs2Nx : s2.nextArr = s.nextArr + 2 := rfl
  have hs2_pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb2 fun hT ↦
      hAu (AllocUnder.of_child (hTb2 aid j hT))
  have hs2_deg : ∀ (i : ℕ) (hi : i < n'),
      s2.mem degArr i = inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ :=
    fun i hi ↦ (hs2_pres1 degArr i (not_allocUnder_cons_of_lt (by omega))).trans (hs1_deg i hi)
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv ([6].getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = n' := by
    change (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n'
    simp [s2, s1, he0]
  have hsc3_a0 : sc3.arrEnv 0 = degArr := by simp [sc3, s2, s1]
  rcases eval_argMaxProg (w := w) (s := sc3) hw (by rw [hsc3_0]; exact hn'Pos)
      (by rw [hsc3_0]; omega)
      (fun i hi ↦ by
        rw [hsc3_0] at hi; rw [hsc3_a0]; change s2.mem degArr i < 2 ^ w
        rw [hs2_deg i hi]
        have hLe := inducedDeg_le_n G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
        omega) with
    ⟨sb3, W3, D3, R3, T3, hEb3, _, _, hTb3, hRb3, hsb3_1, hsb3_0, hsb3_ge, hW3, hD3⟩
  rw [hsc3_0] at hsb3_1 hW3 hD3
  have hMaxEq : sb3.env 0 = inducedMaxDeg G A := by
    have hVal : sb3.env 0 =
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + sb3.env 1), hSlice.act_lt _ hsb3_1⟩ := by
      rw [hsb3_0, hsc3_a0]; exact hs2_deg _ hsb3_1
    refine le_antisymm ?_ ?_
    · rw [hVal]
      exact inducedDeg_le_inducedMaxDeg G A ((hSlice.act_mem _).mpr ⟨sb3.env 1, hsb3_1, rfl⟩)
    · refine inducedMaxDeg_le fun v hv ↦ ?_
      rcases (hSlice.act_mem v).mp hv with ⟨i, hi, hvi⟩
      have hge := hsb3_ge i (by rw [hsc3_0]; exact hi)
      rw [hsc3_a0] at hge
      have hd := hs2_deg i hi
      have hveq : (⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ : Fin n) = v :=
        Fin.ext hvi
      rw [hveq] at hd
      exact hd ▸ hge
  have hCall3 : Eval .crew w (.call [.reg 0] [6] [3, 4] [] argMaxProg) s2 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s2, s1, he0]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [3, 4] ((List.range 2).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [] ((List.range 0).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hRng2 : List.range 2 = [0, 1] := rfl
  have hs3_pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb3 fun hT ↦
      hAu (AllocUnder.of_child (hTb3 aid j hT))
  have hs3_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs3_pres2 aid j fun hA ↦ hAu (AllocUnder.mono (by omega) hA)).trans
        ((hs2_pres1 aid j fun hA ↦ hAu (AllocUnder.mono (by omega) hA)).trans
          (ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))))
  have hCostE : degE.cost = 11 := by decide
  have hL1 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n' := he0
  have hs3_e4 : s3.env 4 = sb3.env 1 := by simp [s3, hRng2]
  refine ⟨s3, _, _, _, _, Eval.seq hE1 (Eval.seq hCall2 hCall3),
    hsc, by change s.nextArr < s.nextArr + 3; omega,
    by simp [s3, s2, s1, hRng2, he0],
    by simp [s3, s2, s1, hRng2, he1],
    by simp [s3, s2, hRng2, hsb2_0],
    by simp [s3, hRng2, hMaxEq],
    ⟨by rw [hs3_e4]; exact hsb3_1, by
      simp only [hs3_e4]
      rw [← hMaxEq, hsb3_0, hsc3_a0]
      exact (hs2_deg _ hsb3_1).symm⟩,
    fun reg hreg ↦ by
      simp [s3, s2, s1, Function.update_of_ne (by omega : reg ≠ 6),
          Function.update_of_ne (by omega : reg ≠ 7)],
    by simpa [s3, s2, s1] using hDegA,
    by
      have ha7 : s3.arrEnv 7 = sb2.arrEnv 0 := by simp [s3, s2]
      rw [ha7]; exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child hsb2A0),
    by
      have ha6 : s3.arrEnv 6 = degArr := by simp [s3, s2, s1]
      rw [ha6]; change ¬ AllocUnder s.scope (s.nextArr + 3) degArr
      exact not_allocUnder_cons_of_lt (by omega),
    by
      have ha7 : s3.arrEnv 7 = sb2.arrEnv 0 := by simp [s3, s2]
      rw [ha7]; change ¬ AllocUnder s.scope (s.nextArr + 3) (sb2.arrEnv 0)
      intro hA
      exact not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA),
    hs3_pres,
    fun i hi ↦ by
      have ha6 : s3.arrEnv 6 = degArr := by simp [s3, s2, s1]
      rw [ha6, hs3_pres2 degArr i (not_allocUnder_cons_of_lt (by omega))]
      exact hs2_deg i hi,
    fun i hi ↦ by
      have ha7 : s3.arrEnv 7 = sb2.arrEnv 0 := by simp [s3, s2]
      rw [ha7, hs3_pres2 (sb2.arrEnv 0) i (not_allocUnder_succ_of_child hsb2A0)]
      have hm := hsb2_mem i (by rw [hsc2_0]; exact hi)
      rw [hsc2_a0] at hm
      change sb2.mem (sb2.arrEnv 0) i = _
      rw [hm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n' := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
      simp only [hjn, dite_true]
      exact hs1_deg j hjn,
    fun p hp ↦ by
      rcases hp with h | h | h
      · rw [h.1]; exact hDegA
      · exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child (hTb2 p.1 p.2 h))
      · exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child (hTb3 p.1 p.2 h)),
    fun p hp ↦ by
      rcases hp with h | h | h
      · rcases h with hr | ⟨i, hi, hri⟩
        · exact False.elim hr
        · have hin : i < n' := by simpa [he0] using hi
          simp only [degE, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), he1, false_or, or_false] at hri
          rcases hri with (h0 | h3) | (h0 | h2)
          · left; rw [h0]; exact ⟨rfl, by omega, by omega⟩
          · right; right; left; rw [h3]
            exact ⟨rfl, ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hin⟩,
              (hSlice.act_mem _).mpr ⟨i, hin, rfl⟩, rfl⟩
          · left; rw [h0]; exact ⟨rfl, by omega, by omega⟩
          · right; left; rw [h2]
            exact ⟨rfl, ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hin⟩,
              (hSlice.act_mem _).mpr ⟨i, hin, rfl⟩, rfl⟩
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb2 p.1 p.2 hrc with ⟨ha, _⟩ | hAu
          · right; right; right; rw [ha, hsc2_a0]; exact hDegA
          · right; right; right; exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child hAu)
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb3 p.1 p.2 hrc with ⟨ha, _⟩ | hAu
          · right; right; right; rw [ha, hsc3_a0]; exact hDegA
          · right; right; right; exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child hAu),
    by
      rw [hL1, hCostE]
      simp; omega,
    by
      rw [hCostE]
      simp; omega⟩

/-! ### Phase 2: `twoGraphPairProg` (degree sort + involution pair encoding) -/

/-- Sorts active vertices by internal degree via `degreeSortArrayProg`, computes `odd = n' % 2`
(`reg 5`) and `pCount = (n' + 1) / 2` (`reg 6`), and writes `pairOf[v]` (`arr 4`) and
`inSigma[v]` (`arr 5`) for all `v ∈ A`. -/
def twoGraphPairProg : PRAMProg :=
  .seq (.call [.reg 0] [6] [] [8, 9] degreeSortArrayProg) <|
  .seq (.setReg 5 (.mod (.reg 0) (.const 2))) <|
  .seq (.setReg 6 (.div (.add (.reg 0) (.const 1)) (.const 2))) <|
  .seq (.parWrite 15 (.reg 0) (.const 1) 4
    (.load 0 (.add (.reg 1) (.load 8 (.reg 15))))
    (.div (.add (.reg 15) (.reg 5)) (.const 2))) <|
  .parWrite 15 (.reg 0) (.const 1) 5
    (.load 0 (.add (.reg 1) (.load 8 (.reg 15))))
    (.mod (.add (.reg 15) (.reg 5)) (.const 2))

theorem eval_twoGraphPairProg {w n n' actStart : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w)
    (hBound : 16 * (n + inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n') (he1 : s.env 1 = actStart) (he2 : s.env 2 = 2 * inducedEdgeCount G A)
    (hNe45 : s.arrEnv 4 ≠ s.arrEnv 5)
    (hDisj45 : ∀ reg ∈ [0, 1, 2, 3, 6, 7],
      s.arrEnv reg ≠ s.arrEnv 4 ∧ s.arrEnv reg ≠ s.arrEnv 5)
    (hFresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hAlloc67 : AllocUnder sc baseNext (s.arrEnv 6) ∧ AllocUnder sc baseNext (s.arrEnv 7))
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n')
    (hDeg : ∀ (i : ℕ) (hi : i < n'),
      s.mem (s.arrEnv 6) i =
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩) :
    let pCount := (n' + 1) / 2
    ∃ s' W D R T, ∃ perm : ℕ → ℕ,
      Eval .crew w twoGraphPairProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = actStart ∧ s'.env 2 = 2 * inducedEdgeCount G A ∧
      s'.env 5 = n' % 2 ∧ s'.env 6 = pCount ∧
      (∀ reg ≤ 7, s'.arrEnv reg = s.arrEnv reg) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 4 → aid ≠ s.arrEnv 5 →
        s'.mem aid j = s.mem aid j) ∧
      (∀ aid j, (aid = s.arrEnv 4 ∨ aid = s.arrEnv 5) →
        (∀ v ∈ A, v.1 ≠ j) → s'.mem aid j = s.mem aid j) ∧
      IsStableSortPerm n'
        (fun i ↦ if hi : i < n' then
          inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ else 0)
        perm ∧
      (∀ pos < n',
        let v := s.mem (s.arrEnv 0) (actStart + perm pos)
        s'.mem (s'.arrEnv 4) v = (pos + n' % 2) / 2 ∧
        s'.mem (s'.arrEnv 5) v = (pos + n' % 2) % 2) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 370000 * (n' + inducedEdgeCount G A + 1) ∧
      D ≤ 11100 * (Nat.clog 2 n' + 1) := by
  intro pCount
  have hn'Le : n' ≤ n := by
    rw [← hSlice.card_eq]
    exact le_trans (Finset.card_le_univ A) (by simp)
  set m' := inducedEdgeCount G A
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([6].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = n' := he0
  have hsc1_a0 : sc1.arrEnv 0 = s.arrEnv 6 := rfl
  have hSumDeg : ∑ i ∈ Finset.range (sc1.env 0), sc1.mem (sc1.arrEnv 0) i = 2 * m' := by
    rw [hsc1_0, hsc1_a0, ← hSlice.sum_deg_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    rw [hDeg i hin]
    exact (hSlice.deg_eq ((hSlice.act_mem _).mpr ⟨i, hin, rfl⟩)).symm
  rcases eval_degreeSortArrayProg (w := w) (s := sc1) (sumDeg := 2 * m') hw
      (by rw [hsc1_0]; omega)
      (fun hA ↦ hFresh 6 (by decide) (AllocUnder.of_child (hsc1_a0 ▸ hA)))
      (fun i hi ↦ by
        rw [hsc1_0] at hi; rw [hsc1_a0]; change s.mem (s.arrEnv 6) i < 2 ^ w
        rw [hDeg i hi]
        have hLe := inducedDeg_le_n G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
        omega)
      hSumDeg with
    ⟨sb1, W1, D1, R1, T1, hEb1, _, _, hsb1A0, _, hTb1, hRb1, hPerm, _, hW1, hD1⟩
  rw [hsc1_0] at hPerm hW1 hD1
  have hCall1 : Eval .crew w (.call [.reg 0] [6] [] [8, 9] degreeSortArrayProg) s _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [] ((List.range 0).map sb1.env)
      arrEnv := writeRegs s.arrEnv [8, 9] ((List.range 2).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hRng2 : List.range 2 = [0, 1] := rfl
  have hs1_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb1 fun hT ↦
      hAu (AllocUnder.of_child (hTb1 aid j hT))
  let ordArr : ArrId := sb1.arrEnv 0
  have hs1_a8 : s1.arrEnv 8 = ordArr := by simp [s1, hRng2, ordArr]
  have hOrdAlloc : AllocUnder sc baseNext ordArr :=
    hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hsb1A0)
  let perm : ℕ → ℕ := fun pos ↦ sb1.mem ordArr pos
  have hPermS : IsStableSortPerm n'
      (fun i ↦ if hi : i < n' then
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ else 0)
      perm := by
    refine ⟨hPerm.1, hPerm.2.1, ?_, ?_⟩
    · intro p₁ p₂ hle hp₂
      have h1 := hPerm.2.2.1 p₁ p₂ hle hp₂
      have hp1 : perm p₁ < n' := hPerm.1 p₁ (by omega)
      have hp2 : perm p₂ < n' := hPerm.1 p₂ hp₂
      simpa [sc1, hsc1_a0, perm, ordArr, hp1, hp2, hDeg (perm p₁) hp1,
        hDeg (perm p₂) hp2] using h1
    · intro p₁ p₂ hlt hp₂ heq
      have hp1 : perm p₁ < n' := hPerm.1 p₁ (by omega)
      have hp2 : perm p₂ < n' := hPerm.1 p₂ hp₂
      exact hPerm.2.2.2 p₁ p₂ hlt hp₂ (by
        simpa [sc1, hsc1_a0, perm, ordArr, hp1, hp2, hDeg (perm p₁) hp1,
          hDeg (perm p₂) hp2] using heq)
  let s2 := s1.setReg 5 (n' % 2)
  have hE2 : Eval .crew w (.setReg 5 (.mod (.reg 0) (.const 2))) s1 s2 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_mod (WExpr.fits_reg (by simp [s1, he0]; omega))
        (WExpr.fits_const (by omega)) (by simp))
      (by simp [s1, he0])
      (by funext p; simp)
  let s3 := s2.setReg 6 pCount
  have hE3 : Eval .crew w (.setReg 6 (.div (.add (.reg 0) (.const 1)) (.const 2))) s2 s3 5 5
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_div
        (WExpr.fits_add (WExpr.fits_reg (by simp [s2, s1, he0]; omega))
          (WExpr.fits_const (by omega))
          (by simp [s2, s1, he0]; omega))
        (WExpr.fits_const (by omega)) (by simp))
      (by simp [s2, s1, he0, pCount])
      (by funext p; simp)
  have hs3_e0 : s3.env 0 = n' := by simp [s3, s2, s1, he0]
  have hs3_e1 : s3.env 1 = actStart := by simp [s3, s2, s1, he1]
  have hs3_e5 : s3.env 5 = n' % 2 := by simp [s3, s2]
  have hs3_a0 : s3.arrEnv 0 = s.arrEnv 0 := by simp [s3, s2, s1, hRng2]
  have hs3_a4 : s3.arrEnv 4 = s.arrEnv 4 := by simp [s3, s2, s1, hRng2]
  have hs3_a5 : s3.arrEnv 5 = s.arrEnv 5 := by simp [s3, s2, s1, hRng2]
  have hs3_a8 : s3.arrEnv 8 = ordArr := hs1_a8
  have hs3_mem0 : ∀ j, s3.mem (s.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦
    hs1_pres _ j (hFresh 0 (by decide))
  let vIdxE : WExpr := .load 0 (.add (.reg 1) (.load 8 (.reg 15)))
  have hvIdxSpec : ∀ (st : PRAMState) (pos : ℕ), pos < n' →
      st.env 1 = actStart → st.arrEnv 0 = s.arrEnv 0 → st.arrEnv 8 = ordArr →
      (∀ j, st.mem (s.arrEnv 0) j = s.mem (s.arrEnv 0) j) →
      (∀ j, st.mem ordArr j = sb1.mem ordArr j) →
      vIdxE.Fits w st.mem st.arrEnv (Function.update st.env 15 pos) ∧
      vIdxE.eval w st.mem st.arrEnv (Function.update st.env 15 pos) =
        s.mem (s.arrEnv 0) (actStart + perm pos) := by
    intro st pos hpos h1 ha0 ha8 hm0 hm8
    have hpLt : perm pos < n' := hPermS.1 pos hpos
    have hL8Ev : (WExpr.load 8 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 pos) =
        perm pos := by
      simp [ha8, hm8, perm]
    have hL8F : (WExpr.load 8 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 pos) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega))
        (by rw [ha8, hm8]; change perm pos < 2 ^ w; omega)
    have hAddF : (WExpr.add (.reg 1) (.load 8 (.reg 15))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 pos) :=
      WExpr.fits_add (WExpr.fits_reg (by simp [h1]; omega)) hL8F
        (by
          rw [hL8Ev]
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), h1]; omega)
    have hAddEv : (WExpr.add (.reg 1) (.load 8 (.reg 15))).eval w st.mem st.arrEnv
        (Function.update st.env 15 pos) = actStart + perm pos := by
      change (WExpr.reg 1).eval w st.mem st.arrEnv (Function.update st.env 15 pos) +
          (WExpr.load 8 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 pos) = _
      rw [hL8Ev]; simp [h1]
    have hEv : vIdxE.eval w st.mem st.arrEnv (Function.update st.env 15 pos) =
        s.mem (s.arrEnv 0) (actStart + perm pos) := by
      change st.mem (st.arrEnv 0) ((WExpr.add (.reg 1) (.load 8 (.reg 15))).eval w st.mem st.arrEnv
        (Function.update st.env 15 pos)) = _
      rw [ha0, hAddEv, hm0]
    have hF : vIdxE.Fits w st.mem st.arrEnv (Function.update st.env 15 pos) :=
      WExpr.fits_load hAddF (by
        rw [ha0, hAddEv, hm0]
        have := hSlice.act_lt (perm pos) hpLt; omega)
    exact ⟨hF, hEv⟩
  rcases hPermS.exists_perm with ⟨ePerm, hePerm⟩
  have hInjPos : ∀ pos₁ < n', ∀ pos₂ < n',
      s.mem (s.arrEnv 0) (actStart + perm pos₁) = s.mem (s.arrEnv 0) (actStart + perm pos₂) →
      pos₁ = pos₂ := fun pos₁ hp1 pos₂ hp2 heq ↦ by
    have hPeq : perm pos₁ = perm pos₂ :=
      hSlice.act_inj (perm pos₁) (hPermS.1 pos₁ hp1) (perm pos₂) (hPermS.1 pos₂ hp2) heq
    have hEeq : ePerm ⟨pos₁, hp1⟩ = ePerm ⟨pos₂, hp2⟩ :=
      Fin.ext (by rw [hePerm, hePerm]; exact hPeq)
    exact congrArg Fin.val (ePerm.injective hEeq)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 0)
      (condExpr := .const 1) (arrReg := 4) (idxExpr := vIdxE)
      (valExpr := .div (.add (.reg 15) (.reg 5)) (.const 2)) (s := s3)
      (WExpr.fits_reg (by rw [hs3_e0]; omega))
      (fun pos hpos ↦ by
        have hpn : pos < n' := by simpa [hs3_e0] using hpos
        have hv := hvIdxSpec s3 pos hpn hs3_e1 hs3_a0 hs3_a8 hs3_mem0 (fun _ ↦ rfl)
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨hv.1, WExpr.fits_div
          (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [hs3_e5]; omega)) (by simp [hs3_e5]; omega))
          (WExpr.fits_const (by omega)) (by simp)⟩⟩)
      (fun p₁ hp1 p₂ hp2 _ _ hEq ↦ by
        have hp1' : p₁ < n' := by simpa [hs3_e0] using hp1
        have hp2' : p₂ < n' := by simpa [hs3_e0] using hp2
        rw [(hvIdxSpec s3 p₁ hp1' hs3_e1 hs3_a0 hs3_a8 hs3_mem0 (fun _ ↦ rfl)).2,
          (hvIdxSpec s3 p₂ hp2' hs3_e1 hs3_a0 hs3_a8 hs3_mem0 (fun _ ↦ rfl)).2] at hEq
        exact hInjPos p₁ hp1' p₂ hp2' hEq) with ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState := { s3 with mem := mem4 }
  have hNe04 : s.arrEnv 0 ≠ s.arrEnv 4 := (hDisj45 0 (by decide)).1
  have hNeOrd4 : ordArr ≠ s.arrEnv 4 :=
    (AllocUnder.ne_of_not (hFresh 4 (by decide)) (AllocUnder.of_child hsb1A0)).symm
  have hs4_mem0 : ∀ j, s4.mem (s.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦
    (ho4 (s.arrEnv 0) j (Or.inl (hs3_a4 ▸ hNe04))).trans (hs3_mem0 j)
  have hs4_mem8 : ∀ j, s4.mem ordArr j = sb1.mem ordArr j := fun j ↦
    ho4 ordArr j (Or.inl (hs3_a4 ▸ hNeOrd4))
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 0)
      (condExpr := .const 1) (arrReg := 5) (idxExpr := vIdxE)
      (valExpr := .mod (.add (.reg 15) (.reg 5)) (.const 2)) (s := s4)
      (WExpr.fits_reg (by rw [show s4.env 0 = n' from hs3_e0]; omega))
      (fun pos hpos ↦ by
        have hpn : pos < n' := by simpa [s4, hs3_e0] using hpos
        have hv := hvIdxSpec s4 pos hpn hs3_e1 hs3_a0 hs3_a8 hs4_mem0 hs4_mem8
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨hv.1, WExpr.fits_mod
          (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [s4, hs3_e5]; omega))
            (by simp [s4, hs3_e5]; omega))
          (WExpr.fits_const (by omega)) (by simp)⟩⟩)
      (fun p₁ hp1 p₂ hp2 _ _ hEq ↦ by
        have hp1' : p₁ < n' := by simpa [s4, hs3_e0] using hp1
        have hp2' : p₂ < n' := by simpa [s4, hs3_e0] using hp2
        rw [(hvIdxSpec s4 p₁ hp1' hs3_e1 hs3_a0 hs3_a8 hs4_mem0 hs4_mem8).2,
          (hvIdxSpec s4 p₂ hp2' hs3_e1 hs3_a0 hs3_a8 hs4_mem0 hs4_mem8).2] at hEq
        exact hInjPos p₁ hp1' p₂ hp2' hEq) with ⟨mem5, hE5, hw5, ho5⟩
  let s5 : PRAMState := { s4 with mem := mem5 }
  have hCostIdx : vIdxE.cost = 5 := by decide
  have hCostDiv : (WExpr.div (.add (.reg 15) (.reg 5)) (.const 2)).cost = 5 := by decide
  have hCostMod : (WExpr.mod (.add (.reg 15) (.reg 5)) (.const 2)).cost = 5 := by decide
  have hReadsIdx : ∀ (st : PRAMState) (pos : ℕ) (p : ArrId × ℕ), pos < n' →
      st.env 1 = actStart → st.arrEnv 0 = s.arrEnv 0 → st.arrEnv 8 = ordArr →
      (∀ j, st.mem ordArr j = sb1.mem ordArr j) →
      vIdxE.Reads w st.mem st.arrEnv (Function.update st.env 15 pos) p →
      (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨ AllocUnder sc baseNext p.1 := by
    intro st pos p hpn h1 ha0 ha8 hm8 hr
    simp only [vIdxE, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
        WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), h1, ha0, ha8, hm8, false_or] at hr
    rcases hr with h8 | h0
    · right; rw [h8]; exact hOrdAlloc
    · left; rw [h0]; have := hPermS.1 pos hpn
      exact ⟨rfl, by omega, by change actStart + perm pos < actStart + n'; omega⟩
  refine ⟨s5, _, _, _, _, perm,
    Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    hsc, by change s.nextArr < s.nextArr + 1; omega,
    hs3_e0, hs3_e1, by simp [s5, s4, s3, s2, s1, he2],
    hs3_e5, by simp [s5, s4, s3],
    fun reg hreg ↦ by
      have hne8 : reg ≠ 8 := by omega
      have hne9 : reg ≠ 9 := by omega
      simp [s5, s4, s3, s2, s1, hRng2, Function.update_of_ne hne8, Function.update_of_ne hne9],
    fun aid j hAu hne4 hne5 ↦ by
      have h5 := ho5 aid j (Or.inl (hs3_a5 ▸ hne5))
      have h4 := ho4 aid j (Or.inl (hs3_a4 ▸ hne4))
      exact h5.trans (h4.trans (hs1_pres aid j hAu)),
    fun aid j h45 hNotA ↦ by
      have h5 : mem5 aid j = mem4 aid j := ho5 aid j (Or.inr fun pos hpos _ hIdx ↦ by
        have hpn : pos < n' := by simpa [s4, hs3_e0] using hpos
        rw [(hvIdxSpec s4 pos hpn hs3_e1 hs3_a0 hs3_a8 hs4_mem0 hs4_mem8).2] at hIdx
        set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + perm pos),
          hSlice.act_lt (perm pos) (hPermS.1 pos hpn)⟩
        exact hNotA v ((hSlice.act_mem v).mpr ⟨perm pos, hPermS.1 pos hpn, rfl⟩) hIdx)
      have h4 : mem4 aid j = s3.mem aid j := ho4 aid j (Or.inr fun pos hpos _ hIdx ↦ by
        have hpn : pos < n' := by simpa [hs3_e0] using hpos
        rw [(hvIdxSpec s3 pos hpn hs3_e1 hs3_a0 hs3_a8 hs3_mem0 (fun _ ↦ rfl)).2] at hIdx
        set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + perm pos),
          hSlice.act_lt (perm pos) (hPermS.1 pos hpn)⟩
        exact hNotA v ((hSlice.act_mem v).mpr ⟨perm pos, hPermS.1 pos hpn, rfl⟩) hIdx)
      have h1 : s3.mem aid j = s.mem aid j := by
        rcases h45 with rfl | rfl
        · exact hs1_pres _ j (hFresh 4 (by decide))
        · exact hs1_pres _ j (hFresh 5 (by decide))
      exact h5.trans (h4.trans h1),
    hPermS,
    fun pos hpos ↦ by
      have hEv3 := (hvIdxSpec s3 pos hpos hs3_e1 hs3_a0 hs3_a8 hs3_mem0 (fun _ ↦ rfl)).2
      have hEv4 := (hvIdxSpec s4 pos hpos hs3_e1 hs3_a0 hs3_a8 hs4_mem0 hs4_mem8).2
      have hw4' := hw4 pos (by simpa [hs3_e0] using hpos) (by simp)
      have hw5' := hw5 pos (by simpa [s4, hs3_e0] using hpos) (by simp)
      rw [hEv3, hs3_a4] at hw4'
      rw [hEv4, hs3_a5] at hw5'
      constructor
      · change mem5 (s3.arrEnv 4) _ = _
        rw [hs3_a4, ho5 (s.arrEnv 4) _ (Or.inl (hs3_a5 ▸ hNe45))]
        change mem4 (s.arrEnv 4) _ = _
        rw [hw4']
        simp [hs3_e5]
      · change mem5 (s3.arrEnv 5) _ = _
        rw [hs3_a5, hw5']
        simp [s4, hs3_e5],
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · exact Or.inr (Or.inr (hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child (hTb1 p.1 p.2 h))))
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨ha, pos, hpos, _, hIdx⟩
        have hpn : pos < n' := by simpa [hs3_e0] using hpos
        rw [(hvIdxSpec s3 pos hpn hs3_e1 hs3_a0 hs3_a8 hs3_mem0 (fun _ ↦ rfl)).2] at hIdx
        left; refine ⟨ha.trans hs3_a4,
          ⟨s.mem (s.arrEnv 0) (actStart + perm pos), hSlice.act_lt _ (hPermS.1 pos hpn)⟩,
          (hSlice.act_mem _).mpr ⟨perm pos, hPermS.1 pos hpn, rfl⟩, hIdx.symm⟩
      · rcases h with ⟨ha, pos, hpos, _, hIdx⟩
        have hpn : pos < n' := by simpa [s4, hs3_e0] using hpos
        rw [(hvIdxSpec s4 pos hpn hs3_e1 hs3_a0 hs3_a8 hs4_mem0 hs4_mem8).2] at hIdx
        right; left; refine ⟨ha.trans hs3_a5,
          ⟨s.mem (s.arrEnv 0) (actStart + perm pos), hSlice.act_lt _ (hPermS.1 pos hpn)⟩,
          (hSlice.act_mem _).mpr ⟨perm pos, hPermS.1 pos hpn, rfl⟩, hIdx.symm⟩,
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb1 p.1 p.2 hrc with ⟨ha, _⟩ | hAu
          · right; rw [ha, hsc1_a0]; exact hAlloc67.1
          · right; exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hAu)
      · exact False.elim h
      · exact False.elim h
      · rcases h with hr | ⟨pos, hpos, hrc | ⟨_, hri | hrv⟩⟩
        · exact False.elim hr
        · exact False.elim hrc
        · exact hReadsIdx s3 pos p (by simpa [hs3_e0] using hpos)
            hs3_e1 hs3_a0 hs3_a8 (fun _ ↦ rfl) hri
        · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hrv)
      · rcases h with hr | ⟨pos, hpos, hrc | ⟨_, hri | hrv⟩⟩
        · exact False.elim hr
        · exact False.elim hrc
        · exact hReadsIdx s4 pos p (by simpa [s4, hs3_e0] using hpos)
            hs3_e1 hs3_a0 hs3_a8 hs4_mem8 hri
        · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hrv),
    by
      have hL3 : (WExpr.reg 0).eval w s3.mem s3.arrEnv s3.env = n' := hs3_e0
      have hL4 : (WExpr.reg 0).eval w s4.mem s4.arrEnv s4.env = n' := hs3_e0
      rw [hL3, hL4, hCostIdx, hCostDiv, hCostMod]
      simp; omega,
    by
      rw [hCostIdx, hCostDiv, hCostMod]
      simp; omega⟩

end Papers.arxiv_2608_08296

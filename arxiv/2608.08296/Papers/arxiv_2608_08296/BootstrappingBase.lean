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

public import Papers.arxiv_2608_08296.AggregateSparsification
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bootstrapping Extendable Graph Problems (`Theorem~\ref{thm:extendable-linear}`)

This module formalizes the abstract bootstrapping theorem (**Theorem~\ref{thm:extendable-linear}**,
`main.tex` L428–471): any graph problem `Π` satisfying Properties (A) (linear-in-degree cut
extension onto a subgraph of `G[W]` with `O(1)` isolated-vertex resolution) and (B) (a
deterministic subroutine running in `O((n' + m') * log^a n + 1)` work and `O(polylog n)` depth)
can be solved deterministically in `O(n + m + 1)` work and `O(polylog n)` depth on a PRAM of the
same concurrency mode (`PRAMMode.crew` or `PRAMMode.commonCRCW`).

## Main definitions

- `aggregateSparsificationCallProg`: `.call`-normalized wrapper around
  `aggregateSparsificationProg`.
- `powClogProg`: register-only PRAM program computing `(Nat.clog 2 (n + 2)) ^ a`.
- `OrderedCutAccess`: exact CSR slice interface for cut `(U, W)` and induced subgraph `G[W]`.
- `ExtendableGraphProblem`: faithful specification of Properties (A) and (B) of
  `Theorem~\ref{thm:extendable-linear}` parameterized over `mode : PRAMMode`.

## Main results

- `one_le_clog_add_two`, `pow_le_two_pow_mul`, and `clog_pow_le_const_mul`: elementary
  polylogarithmic-vs-linear bounds.
- `OrderedSparsePartition.iso_cutAccess` and `OrderedSparsePartition.act_cutAccess`: cut-access
  adapters connecting `aggregate_sparsification` to `ExtendableGraphProblem`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Elementary polylogarithmic-vs-linear bounds and mode lifting -/

/-- For every `q : ℕ`, `q + 1 ≤ 2 ^ q`. -/
theorem add_one_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- Elementary bound `x ^ e ≤ (e + 1) ^ e * 2 ^ x` for all `e x : ℕ`. -/
theorem pow_le_two_pow_mul (e x : ℕ) : x ^ e ≤ (e + 1) ^ e * 2 ^ x := by
  set q := x / (e + 1)
  have h1 : x ≤ (e + 1) * (q + 1) := by
    have hdiv : (e + 1) * q + x % (e + 1) = x := Nat.div_add_mod x (e + 1)
    have hmod : x % (e + 1) < e + 1 := Nat.mod_lt x (Nat.succ_pos e)
    rw [Nat.mul_add, mul_one]; omega
  have h2 : x ≤ (e + 1) * 2 ^ q := le_trans h1 (Nat.mul_le_mul_left (e + 1) (add_one_le_two_pow q))
  have h3 : x ^ e ≤ ((e + 1) * 2 ^ q) ^ e := Nat.pow_le_pow_left h2 e
  rw [mul_pow, ← pow_mul] at h3
  have hqe : q * e ≤ x := by
    have hmul : (e + 1) * q ≤ x := Nat.mul_div_le x (e + 1)
    have hle : q * e ≤ (e + 1) * q := by
      rw [mul_comm (e + 1) q]
      exact Nat.mul_le_mul_left q (Nat.le_succ e)
    exact le_trans hle hmul
  exact le_trans h3 (Nat.mul_le_mul_left ((e + 1) ^ e) (two_pow_le_of_le hqe))

/-- Any constant power `(Nat.clog 2 (n + 2)) ^ e` is linearly bounded in `n + 1`:
`(Nat.clog 2 (n + 2)) ^ e ≤ 4 * (e + 1) ^ e * (n + 1)`. -/
theorem clog_pow_le_const_mul (e n : ℕ) :
    (Nat.clog 2 (n + 2)) ^ e ≤ 4 * (e + 1) ^ e * (n + 1) := by
  have hPow : 2 ^ Nat.clog 2 (n + 2) ≤ 4 * (n + 1) := by
    have hlt := pow_clog_lt_two_mul (k := n + 2) (by omega)
    omega
  calc (Nat.clog 2 (n + 2)) ^ e
      ≤ (e + 1) ^ e * 2 ^ Nat.clog 2 (n + 2) := pow_le_two_pow_mul e (Nat.clog 2 (n + 2))
    _ ≤ (e + 1) ^ e * (4 * (n + 1)) := Nat.mul_le_mul_left _ hPow
    _ = 4 * (e + 1) ^ e * (n + 1) := by ring

/-- `1 ≤ Nat.clog 2 (n + 2)` for every `n : ℕ`. -/
theorem one_le_clog_add_two (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) :=
  Nat.clog_pos (by omega) (by omega)

/-- `Nat.clog 2 (2 * G.edgeFinset.card + 1) ≤ 2 * Nat.clog 2 (n + 2)` for any graph on `Fin n`. -/
theorem clog_two_mul_edges_add_one_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat.clog 2 (2 * G.edgeFinset.card + 1) ≤ 2 * Nat.clog 2 (n + 2) := by
  have hDegSum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have h2mLe : 2 * G.edgeFinset.card ≤ n * n := by
    rw [← hDegSum]
    calc ∑ v : Fin n, G.degree v
        ≤ ∑ _v : Fin n, n :=
          Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using G.degree_lt_card_verts v)
      _ = n * n := by simp
  have hPow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega) (n + 2)
  refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
  calc 2 * G.edgeFinset.card + 1
      ≤ (n + 2) * (n + 2) := by
        have : n * n + 1 ≤ (n + 2) * (n + 2) := by nlinarith
        omega
    _ ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (n + 2) := Nat.mul_le_mul hPow hPow
    _ = 2 ^ (2 * Nat.clog 2 (n + 2)) := by rw [← pow_add, two_mul]

/-- Any CREW PRAM execution is also valid in any `mode : PRAMMode`. -/
theorem Eval.liftMode {mode : PRAMMode} {w : ℕ} {p : PRAMProg} {s s' : PRAMState} {W D : ℕ}
    {R T : ArrId × ℕ → Prop} (h : Eval .crew w p s s' W D R T) :
    Eval mode w p s s' W D R T := by
  cases mode with
  | crew => exact h
  | commonCRCW => exact h.toCommonCRCW

/-! ### Graph partition accounting lemmas -/

/-- Sum of `1 + deg_G(v)` over all parts of any `P`-partition equals `n + 2 * |E(G)|`. -/
theorem sum_parts_one_add_deg {n P : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (partOf : Fin n → Fin P) :
    ∑ p : Fin P, ∑ v ∈ Finset.univ.filter (fun v ↦ partOf v = p), (1 + G.degree v) =
      n + 2 * G.edgeFinset.card := by
  have hFib : ∑ p : Fin P, ∑ v ∈ Finset.univ.filter (fun v ↦ partOf v = p), (1 + G.degree v) =
      ∑ v : Fin n, (1 + G.degree v) :=
    Finset.sum_fiberwise Finset.univ partOf (fun v ↦ 1 + G.degree v)
  rw [hFib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, SimpleGraph.sum_degrees_eq_twice_card_edges G]

/-- Monotonicity of `inducedEdgeCount` under subset inclusion. -/
theorem inducedEdgeCount_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    inducedEdgeCount G A ≤ inducedEdgeCount G B := by
  have hA := two_mul_inducedEdgeCount G A
  have hB := two_mul_inducedEdgeCount G B
  have hDeg : ∀ u ∈ A, inducedDeg G A u ≤ inducedDeg G B u := fun u _ ↦ by
    rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
    exact Finset.card_le_card fun v hv ↦ by
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hAB hv.1, hv.2⟩
  have hSum : ∑ u ∈ A, inducedDeg G A u ≤ ∑ u ∈ B, inducedDeg G B u :=
    le_trans (Finset.sum_le_sum hDeg)
      (Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ Nat.zero_le _)
  omega

/-- Every active vertex `v` in part `p` has `inducedDeg G V_p v = rightDel[v] - leftDel[v]`. -/
theorem OrderedSparsePartition.inducedDeg_part_eq {n w P L : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel : ArrId}
    {actOff actData isoOff isoData : ArrId}
    (osp : OrderedSparsePartition G w mem adjOff adjData leftDel rightDel
      actOff actData isoOff isoData P L)
    (p : Fin P) (v : Fin n) (hv : osp.partOf v = p) :
    inducedDeg G (Finset.univ.filter fun u ↦ osp.partOf u = p) v =
      mem rightDel v.1 - mem leftDel v.1 := by
  have hdb := osp.del_bounds v
  let Vp := Finset.univ.filter (fun u : Fin n ↦ osp.partOf u = p)
  have hSub : ∀ j ∈ Finset.Ico (mem leftDel v.1) (mem rightDel v.1),
      ∃ hu : mem adjData j < n, ⟨mem adjData j, hu⟩ ∈ Vp ∧ G.Adj v ⟨mem adjData j, hu⟩ := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rcases osp.internal_ordered v j hj.1 hj.2 with ⟨hu, hpEq⟩
    have hAdj := (osp.csr.adj_mem v j (le_trans hdb.1 hj.1) (lt_of_lt_of_le hj.2 hdb.2.2)).2
    exact ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq.trans hv⟩, hAdj⟩
  let f : ℕ → Fin n := fun j ↦
    if h : j ∈ Finset.Ico (mem leftDel v.1) (mem rightDel v.1) then
      ⟨mem adjData j, (osp.internal_ordered v j (Finset.mem_Ico.mp h).1
        (Finset.mem_Ico.mp h).2).1⟩
    else v
  have hCard : (Finset.Ico (mem leftDel v.1) (mem rightDel v.1)).card =
      ((G.neighborFinset v).filter (· ∈ Vp)).card := by
    refine Finset.card_bij (fun j _ ↦ f j) ?_ ?_ ?_
    · intro j hj
      rcases hSub j hj with ⟨hu, huVp, hAdj⟩
      simp only [f, hj, dite_true, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hAdj, huVp⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [f, hj₁, hj₂, dite_true] at hEq
      rw [Finset.mem_Ico] at hj₁ hj₂
      exact osp.csr.adj_nodup v j₁ j₂ (le_trans hdb.1 hj₁.1) (lt_of_lt_of_le hj₁.2 hdb.2.2)
        (le_trans hdb.1 hj₂.1) (lt_of_lt_of_le hj₂.2 hdb.2.2) (congrArg Fin.val hEq)
    · intro u hu
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
      rcases osp.csr.exists_pos_of_adj hu.1 with ⟨j, hj1, hj2, hju⟩
      have huP : osp.partOf u = p := (Finset.mem_filter.mp hu.2).2
      have hGe : mem leftDel v.1 ≤ j := by
        by_contra hLt
        rcases osp.left_ordered v j hj1 (by omega) with ⟨hU, hLtP⟩
        have hEqU : (⟨mem adjData j, hU⟩ : Fin n) = u := Fin.ext hju
        rw [hEqU, huP, hv] at hLtP
        exact lt_irrefl p hLtP
      have hLt : j < mem rightDel v.1 := by
        by_contra hGeR
        rcases osp.right_ordered v j (by omega) hj2 with ⟨hU, hGtP⟩
        have hEqU : (⟨mem adjData j, hU⟩ : Fin n) = u := Fin.ext hju
        rw [hEqU, huP, hv] at hGtP
        exact lt_irrefl p hGtP
      have hjI : j ∈ Finset.Ico (mem leftDel v.1) (mem rightDel v.1) :=
        Finset.mem_Ico.mpr ⟨hGe, hLt⟩
      exact ⟨j, hjI, by simp only [f, hjI, dite_true]; exact Fin.ext hju⟩
  rw [Nat.card_Ico] at hCard
  rw [inducedDeg_eq_card_filter, hCard]
  congr 1; ext u
  simp [Vp, SimpleGraph.mem_neighborFinset, and_comm]

/-- Active vertices of part `p` satisfy `|A_p| ≤ 2 * |E(G[V_p])|`. -/
theorem OrderedSparsePartition.card_act_le_two_mul_edges {n w P L : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel : ArrId}
    {actOff actData isoOff isoData : ArrId}
    (osp : OrderedSparsePartition G w mem adjOff adjData leftDel rightDel
      actOff actData isoOff isoData P L)
    (p : Fin P) :
    let Vp := Finset.univ.filter (fun u : Fin n ↦ osp.partOf u = p)
    let Ap := Finset.univ.filter fun u : Fin n ↦
      osp.partOf u = p ∧ mem leftDel u.1 < mem rightDel u.1
    Ap.card ≤ 2 * inducedEdgeCount G Vp := by
  intro Vp Ap
  have hSub : Ap ⊆ Vp := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hPos : ∀ u ∈ Ap, 1 ≤ inducedDeg G Vp u := fun u hu ↦ by
    rcases (Finset.mem_filter.mp hu).2 with ⟨hup, hlt⟩
    rw [osp.inducedDeg_part_eq p u hup]; omega
  calc Ap.card = ∑ _u ∈ Ap, 1 := by simp
    _ ≤ ∑ u ∈ Ap, inducedDeg G Vp u := Finset.sum_le_sum hPos
    _ ≤ ∑ u ∈ Vp, inducedDeg G Vp u :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦ Nat.zero_le _
    _ = 2 * inducedEdgeCount G Vp := (two_mul_inducedEdgeCount G Vp).symm

/-- The active list length `actOff[p+1] - actOff[p]` equals the cardinality `|A_p|`. -/
theorem OrderedSparsePartition.act_slice_card {n w P L : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel : ArrId}
    {actOff actData isoOff isoData : ArrId}
    (osp : OrderedSparsePartition G w mem adjOff adjData leftDel rightDel
      actOff actData isoOff isoData P L)
    (p : Fin P) :
    mem actOff (p.1 + 1) - mem actOff p.1 =
      (Finset.univ.filter fun u : Fin n ↦
        osp.partOf u = p ∧ mem leftDel u.1 < mem rightDel u.1).card := by
  rw [← Nat.card_Ico (mem actOff p.1) (mem actOff (p.1 + 1))]
  refine Finset.card_bij
    (fun i hi ↦ (⟨mem actData i,
      osp.act_lt p i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2⟩ : Fin n)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (osp.act_mem p ⟨mem actData i, osp.act_lt p i hi.1 hi.2⟩).mp
      ⟨i, hi.1, hi.2, rfl⟩⟩
  · intro i₁ h1 i₂ h2 hEq
    rw [Finset.mem_Ico] at h1 h2
    exact osp.act_nodup p i₁ i₂ h1.1 h1.2 h2.1 h2.2 (congrArg Fin.val hEq)
  · intro v hv
    rcases (osp.act_mem p v).mpr (Finset.mem_filter.mp hv).2 with ⟨i, hi1, hi2, hiv⟩
    exact ⟨i, Finset.mem_Ico.mpr ⟨hi1, hi2⟩, Fin.ext hiv⟩

/-! ### `.call`-normalized wrapper for `aggregateSparsificationProg` and `powClogProg` -/

/-- `.call`-normalized wrapper for `aggregateSparsificationProg`.
Inputs: `env 0 = n`, `env 1 = k` (`1 ≤ k`), `arr 0 = adjOff`, `arr 1 = adjData`.
Outputs: `env 0 = P`, `arr 0 = adjOff`, `arr 1 = adjData'`, `arr 2 = leftDel`,
`arr 3 = rightDel`, `arr 4 = actOff`, `arr 5 = actData`, `arr 6 = isoOff`, `arr 7 = isoData`. -/
def aggregateSparsificationCallProg : PRAMProg :=
  .seq aggregateSparsificationProg <|
  .seq (.setReg 0 (.reg 2)) <|
  .seq (.copyArrReg 5 0) <|
  .seq (.copyArrReg 0 10) <|
  .seq (.copyArrReg 4 7) <|
  .seq (.copyArrReg 6 15) <|
  .copyArrReg 7 16

/-- Exact specification of `aggregateSparsificationCallProg` for `.call` invocation. -/
theorem eval_aggregateSparsificationCallProg {w n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hk : 1 ≤ k)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 80 * k ^ 5 + 2) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = k)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let P := 2 ^ (4 * Nat.clog 2 k)
    ∃ s' W D R T,
      Eval .crew w aggregateSparsificationCallProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = P ∧ P ≤ 16 * k ^ 4 ∧
      s'.arrEnv 0 = s.arrEnv 0 ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid idx = s.mem aid idx) ∧
      (∀ r ∈ [1, 2, 3, 4, 5, 6, 7],
        AllocUnder s.scope s.nextArr (s'.arrEnv r) ∧
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      Nonempty (OrderedSparsePartition G w s'.mem (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 2)
        (s'.arrEnv 3) (s'.arrEnv 4) (s'.arrEnv 5) (s'.arrEnv 6) (s'.arrEnv 7) P k) ∧
      W ≤ 25000010 * (n + G.edgeFinset.card + k ^ 5 + 1) ∧
      D ≤ 70010 * (Nat.clog 2 k + 1) *
        ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) +
          Nat.clog 2 k + 1) := by
  intro P
  rcases aggregate_sparsification (w := w) (n := n) (k := k) (G := G) (s := s)
      hw hk hBound he0 he1 hFresh0 hCSR with
    ⟨s1, W1, D1, R1, T1, hE1, hs1Sc, hs1Nx, hs1E2, hPLe, hs1A10, hs1Pres, hs1Fresh,
      hOSP, hW1, hD1⟩
  have hPPos : P < 2 ^ w := by
    have : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by omega)
    omega
  let s2 := s1.setReg 0 P
  have hE2 : Eval .crew w (.setReg 0 (.reg 2)) s1 s2 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by rw [hs1E2]; exact hPPos)) hs1E2 (by funext q; rfl)
  let s3 := s2.setArr 5 (s2.arrEnv 0)
  have hE3 : Eval .crew w (.copyArrReg 5 0) s2 s3 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 5 0 s2
  let s4 := s3.setArr 0 (s3.arrEnv 10)
  have hE4 : Eval .crew w (.copyArrReg 0 10) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 10 s3
  let s5 := s4.setArr 4 (s4.arrEnv 7)
  have hE5 : Eval .crew w (.copyArrReg 4 7) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 4 7 s4
  let s6 := s5.setArr 6 (s5.arrEnv 15)
  have hE6 : Eval .crew w (.copyArrReg 6 15) s5 s6 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 6 15 s5
  let s7 := s6.setArr 7 (s6.arrEnv 16)
  have hE7 : Eval .crew w (.copyArrReg 7 16) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 7 16 s6
  have hs7A : s7.arrEnv 0 = s1.arrEnv 10 ∧ s7.arrEnv 1 = s1.arrEnv 1 ∧
      s7.arrEnv 2 = s1.arrEnv 2 ∧ s7.arrEnv 3 = s1.arrEnv 3 ∧
      s7.arrEnv 4 = s1.arrEnv 7 ∧ s7.arrEnv 5 = s1.arrEnv 0 ∧
      s7.arrEnv 6 = s1.arrEnv 15 ∧ s7.arrEnv 7 = s1.arrEnv 16 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s7, s6, s5, s4, s3, s2]
  have hs7Mem : s7.mem = s1.mem := rfl
  refine ⟨s7, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 hE7))))),
    hs1Sc, hs1Nx,
    by simp [s7, s6, s5, s4, s3, s2], hPLe,
    hs7A.1.trans hs1A10, hs1Pres,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs7A.2.1]; exact hs1Fresh 1 (by decide)
      · rw [hs7A.2.2.1]; exact hs1Fresh 2 (by decide)
      · rw [hs7A.2.2.2.1]; exact hs1Fresh 3 (by decide)
      · rw [hs7A.2.2.2.2.1]; exact hs1Fresh 7 (by decide)
      · rw [hs7A.2.2.2.2.2.1]; exact hs1Fresh 0 (by decide)
      · rw [hs7A.2.2.2.2.2.2.1]; exact hs1Fresh 15 (by decide)
      · rw [hs7A.2.2.2.2.2.2.2]; exact hs1Fresh 16 (by decide),
    by
      rw [hs7Mem, hs7A.1, hs7A.2.1, hs7A.2.2.1, hs7A.2.2.2.1, hs7A.2.2.2.2.1,
        hs7A.2.2.2.2.2.1, hs7A.2.2.2.2.2.2.1, hs7A.2.2.2.2.2.2.2]
      exact hOSP,
    by omega,
    by
      set F := (Nat.clog 2 k + 1) *
        ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) +
          Nat.clog 2 k + 1)
      have hPos : 1 ≤ F := Nat.mul_pos (Nat.succ_pos _) (by omega)
      have hD1' : D1 ≤ 70000 * F := by
        simpa only [F, mul_assoc] using hD1
      have hGoal : 70010 * (Nat.clog 2 k + 1) *
          ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) +
            Nat.clog 2 k + 1) = 70010 * F := by
        simp only [F, mul_assoc]
      rw [hGoal]; omega⟩

/-- Register-only PRAM program computing `(Nat.clog 2 (n + 2)) ^ a` in `env 1`.
Input: `env 0 = n`. Preserves `env 0`, all arrays, and all memory. -/
def powClogProg (a : ℕ) : PRAMProg :=
  .seq (.setReg 3 (.add (.reg 0) (.const 2))) <|
  .seq (.call [.reg 3] [] [4, 5] [] ceilLog2Prog) <|
  .seq (.setReg 1 (.const 1)) <|
  .forLoop 6 (.const a) (.setReg 1 (.mul (.reg 1) (.reg 4)))

/-- Exact specification of `powClogProg a` on a CREW PRAM. -/
theorem eval_powClogProg {w n a : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (ha : a < 2 ^ w)
    (hBound : 2 * (n + 2) < 2 ^ w)
    (hPowBound : (Nat.clog 2 (n + 2)) ^ a < 2 ^ w)
    (he0 : s.env 0 = n) :
    ∃ s' W D R T,
      Eval .crew w (powClogProg a) s s' W D R T ∧
      s'.mem = s.mem ∧ s'.arrEnv = s.arrEnv ∧
      s'.scope = s.scope ∧ s'.nextArr = s.nextArr + 1 ∧
      s'.env 0 = n ∧ s'.env 1 = (Nat.clog 2 (n + 2)) ^ a ∧
      W ≤ 20 * (Nat.clog 2 (n + 2) + a + 1) ∧
      D ≤ 20 * (Nat.clog 2 (n + 2) + a + 1) := by
  set lg := Nat.clog 2 (n + 2)
  have hLgPos : 1 ≤ lg := one_le_clog_add_two n
  have hLgLe : lg < 2 ^ w := by
    have : lg ≤ n + 2 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt (Nat.lt_pow_self (by omega)))
    omega
  -- Step 1: `env 3 := n + 2`
  let s1 := s.setReg 3 (n + 2)
  have hE1 : Eval .crew w (.setReg 3 (.add (.reg 0) (.const 2))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add (WExpr.fits_reg (by rw [he0]; omega))
        (WExpr.fits_const (c := 2) (by omega)) (by simp [he0]; omega))
      (by simp [he0]) (by funext q; rfl)
  -- Step 2: `call ceilLog2Prog` on `n + 2`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 3].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv (([] : List ℕ).getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = n + 2 := by simp [sc2, s1]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc2) (by omega)
      (by rw [hsc2_0]; exact hBound) with
    ⟨sb2, W2, D2, R2, T2, hEb2, hMem2, _, _, _, hCe0, _, hW2, hD2, _, _⟩
  rw [hsc2_0] at hCe0 hW2 hD2
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 3]) (arrArgs := [])
    (retRegs := [4, 5]) (retArrs := []) (body := ceilLog2Prog) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [4, 5] ((List.range 2).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [] ((List.range 0).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Mem : s2.mem = s.mem := hMem2
  have hs2Arr : s2.arrEnv = s.arrEnv := rfl
  have hs2E0 : s2.env 0 = n := by simp [s2, s1, List.range_succ, he0]
  have hs2E4 : s2.env 4 = lg := by simp [s2, List.range_succ, hCe0, lg]
  -- Step 3: `env 1 := 1`
  let s3 := s2.setReg 1 1
  have hE3 : Eval .crew w (.setReg 1 (.const 1)) s2 s3 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext q; rfl)
  -- Step 4: `forLoop 6 (.const a) (env 1 := env 1 * env 4)`
  let Inv : ℕ → PRAMState → Prop := fun j st ↦
    st.mem = s.mem ∧ st.arrEnv = s.arrEnv ∧ st.scope = s.scope ∧
    st.nextArr = s.nextArr + 1 ∧ st.env 0 = n ∧ st.env 4 = lg ∧ st.env 1 = lg ^ j
  have hInv0 : Inv 0 s3 :=
    ⟨hs2Mem, hs2Arr, rfl, rfl, by simp [s3, hs2E0],
      by simp [s3, hs2E4], by simp [s3]⟩
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 6) (countExpr := .const a)
      (body := .setReg 1 (.mul (.reg 1) (.reg 4))) (s := s3) (WExpr.fits_const ha)
      Inv (fun _ ↦ 3) (fun _ ↦ 3) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun j hj st hI ↦ by
        have hja : j < a := hj
        rcases hI with ⟨hM, hA, hSc, hNx, h0, h4, h1⟩
        have hPowLe : lg ^ (j + 1) ≤ lg ^ a := Nat.pow_le_pow_right hLgPos hja
        have hPowJLe : lg ^ j ≤ lg ^ a := Nat.pow_le_pow_right hLgPos (le_of_lt hja)
        let stIn := st.setReg 6 j
        have hIn1 : stIn.env 1 = lg ^ j := by simp [stIn, h1]
        have hIn4 : stIn.env 4 = lg := by simp [stIn, h4]
        let stOut := stIn.setReg 1 (lg ^ (j + 1))
        have hStep : Eval .crew w (.setReg 1 (.mul (.reg 1) (.reg 4))) stIn stOut 3 3 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_mul (WExpr.fits_reg (by rw [hIn1]; omega))
              (WExpr.fits_reg (by rw [hIn4]; exact hLgLe))
              (by simp only [WExpr.eval_reg, hIn1, hIn4, ← pow_succ]; omega))
            (by simp [hIn1, hIn4, pow_succ])
            (by funext q; rfl)
        exact ⟨by omega, stOut, 3, 3, _, _, hStep,
          ⟨hM, hA, hSc, hNx, by simp [stOut, stIn, h0],
            by simp [stOut, stIn, h4], by simp [stOut]⟩,
          le_refl 3, le_refl 3, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s4, W4, D4, R4, T4, hE4, hInv4, hW4, hD4, _, _⟩
  rcases hInv4 with ⟨hs4M, hs4A, hs4Sc, hs4Nx, hs4E0, _, hs4E1⟩
  have hSum3 : ∑ _i ∈ Finset.range a, (3 : ℕ) = 3 * a := by simp [mul_comm]
  rw [show (WExpr.const a).eval w s3.mem s3.arrEnv s3.env = a from rfl, hSum3] at hW4 hD4
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 hE4)),
    hs4M, hs4A, hs4Sc, hs4Nx, hs4E0, hs4E1, ?_, ?_⟩ <;>
  · simp at hW4 hD4 ⊢
    omega

/-! ### Abstract Extendable Graph Problem Interface (`Theorem~\ref{thm:extendable-linear}`) -/

/-- Exact ordered cut and induced-subgraph CSR interface exposed to Property (A) of
`Theorem~\ref{thm:extendable-linear}` (`main.tex` L431–440) for disjoint vertex sets `U, W ⊆ V(G)`.
Every `v ∈ W` has its cut neighbors `N_G(v) ∩ U` in `adjData[adjOff[v]..leftDel[v])` and its
internal neighbors `N_G(v) ∩ W` in `adjData[leftDel[v]..rightDel[v])`, while `listArr[lo..hi)`
lists the distinct vertices of `W`. -/
structure OrderedCutAccess {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (U W : Finset (Fin n)) (mem : Mem)
    (adjOff adjData leftDel rightDel listArr : ArrId) (lo hi : ℕ) : Prop where
  /-- `U` and `W` are disjoint subsets of `V(G)`. -/
  disj : Disjoint U W
  /-- `(adjOff, adjData)` is a valid CSR representation of `G`. -/
  csr : CSRGraph G w mem adjOff adjData
  /-- Delimiters partition each vertex's adjacency slice. -/
  del_bounds : ∀ v : Fin n,
    mem adjOff v.1 ≤ mem leftDel v.1 ∧
    mem leftDel v.1 ≤ mem rightDel v.1 ∧
    mem rightDel v.1 ≤ mem adjOff (v.1 + 1)
  /-- Slice bounds `lo ≤ hi ≤ n`. -/
  slice_le : lo ≤ hi ∧ hi ≤ n
  /-- Entries in `listArr[lo..hi)` are valid vertices `< n`. -/
  list_lt : ∀ i, lo ≤ i → i < hi → mem listArr i < n
  /-- Entries in `listArr[lo..hi)` are pairwise distinct. -/
  list_nodup : ∀ i₁ i₂, lo ≤ i₁ → i₁ < hi → lo ≤ i₂ → i₂ < hi →
    mem listArr i₁ = mem listArr i₂ → i₁ = i₂
  /-- Exact characterization of `W` by `listArr[lo..hi)`. -/
  list_mem : ∀ v : Fin n,
    v ∈ W ↔ ∃ i, lo ≤ i ∧ i < hi ∧ mem listArr i = v.1
  /-- For `v ∈ W`, `[adjOff[v], leftDel[v])` holds exactly the cut neighbors `N_G(v) ∩ U`. -/
  cut_mem : ∀ v ∈ W, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) →
    (j < mem leftDel v.1 ↔
      ∃ hu : mem adjData j < n, ⟨mem adjData j, hu⟩ ∈ U)
  /-- For `v ∈ W`, `[leftDel[v], rightDel[v])` holds exactly the internal neighbors `N_G(v) ∩ W`. -/
  internal_mem : ∀ v ∈ W, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) →
    ((mem leftDel v.1 ≤ j ∧ j < mem rightDel v.1) ↔
      ∃ hu : mem adjData j < n, ⟨mem adjData j, hu⟩ ∈ W)

/-- An **extendable graph problem** satisfying Properties (A) and (B) of
**Theorem~\ref{thm:extendable-linear}** (`main.tex` L428–449) on a PRAM of concurrency mode
`mode` (`.crew` for MIS; `.commonCRCW` for `(deg + 1)`-coloring). -/
structure ExtendableGraphProblem (mode : PRAMMode) where
  /-- Polylogarithmic work overhead exponent `a` of the Property (B) subroutine. -/
  a : ℕ
  /-- Constant work/depth factor for Property (A) extension and isolated resolution. -/
  cA : ℕ
  /-- Polylogarithmic depth exponent for Property (A). -/
  dA : ℕ
  /-- Constant work/depth factor for the Property (B) subroutine. -/
  cB : ℕ
  /-- Polylogarithmic depth exponent for Property (B). -/
  dB : ℕ
  /-- Constant word-width scale factor (`≥ 64`). -/
  wordScale : ℕ
  /-- `64 ≤ wordScale`. -/
  wordScale_ge : 64 ≤ wordScale
  /-- Constant polynomial word-width exponent (`≥ 1`; models `O(log n)`-bit words). -/
  wordExp : ℕ
  /-- `1 ≤ wordExp`. -/
  wordExp_pos : 1 ≤ wordExp
  /-- Validity predicate for a partial solution of `Π` on `G[S]` stored in `solArr`. -/
  SolValid : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Finset (Fin n) → Mem → ArrId → Prop
  /-- Validity predicate for a self-contained reduced instance of `prob` on `H` stored in
  `(hOff, hData, aux0, aux1)`. -/
  IsInstance : ∀ {n' : ℕ}, ℕ → (H : SimpleGraph (Fin n')) → [DecidableRel H.Adj] →
    Mem → ArrId → ArrId → ArrId → ArrId → Prop
  /-- Validity predicate for a solution `subSol` of a reduced instance on `H`. -/
  InstSolValid : ∀ {n' : ℕ}, ℕ → (H : SimpleGraph (Fin n')) → [DecidableRel H.Adj] →
    Mem → ArrId → ArrId → ArrId → ArrId → ArrId → Prop
  /-- Initializes an empty-set solution array `solArr` for a graph on `n` vertices. -/
  initSolProg : PRAMProg
  /-- Property (A1): resolves an independent set `W_iso` of isolated vertices in `O(1)` per vertex
  after inspecting cut `(U, W_iso)` in `O(∑_{v ∈ W_iso} (1 + deg_G v) + 1)` work. -/
  resolveIsoProg : PRAMProg
  /-- Property (A2): extends `s` on `U` across cut `(U, W_act)` to construct a reduced instance on
  a subgraph of `G[W_act]` in `O(∑_{v ∈ W_act} (1 + deg_G v) + 1)` work. -/
  extendActProg : PRAMProg
  /-- Property (B): deterministic subroutine solving any valid instance with `n'` vertices and `m'`
  edges in `O((n' + m') * log^a n + 1)` work and `O(log^{dB} n)` depth. -/
  subroutineProg : PRAMProg
  /-- Specification of `initSolProg`: input `env 0 = n`; returns fresh `arr 0 = solArr` valid on
  `∅`, preserving all pre-existing memory, in `O(n + 1)` work and `O(1)` depth. -/
  initSol_spec : ∀ {w n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s : PRAMState},
    4 ≤ w → wordScale * (n + 2) < 2 ^ w → s.env 0 = n →
    ∃ s' W D R T,
      Eval mode w initSolProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      SolValid G ∅ s'.mem (s'.arrEnv 0) ∧
      (∀ v < n, s'.mem (s'.arrEnv 0) v < 2 ^ w) ∧
      W ≤ cA * (n + 1) ∧ D ≤ cA + 1
  /-- Specification of `resolveIsoProg`: inputs `env 0..2 = [n, lo, hi]`,
  `arr 0..4 = [adjOff, adjData, leftDel, isoData, solArr]` where `W_iso` is an independent set
  (`∀ v ∈ W_iso, leftDel[v] = rightDel[v]`). Writes only to `solArr` (preserving all other
  pre-existing arrays) so that `SolValid G (U ∪ W_iso)` holds. -/
  resolveIso_spec : ∀ {w n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W_iso : Finset (Fin n)) {rightDel : ArrId} {s : PRAMState},
    4 ≤ w → wordScale * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w →
    s.env 0 = n → s.env 1 = lo → s.env 2 = hi →
    (∀ r ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r)) →
    (∀ r ∈ [0, 1, 2, 3], s.arrEnv r ≠ s.arrEnv 4) →
    OrderedCutAccess G w U W_iso s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) rightDel
      (s.arrEnv 3) lo hi →
    (∀ v ∈ W_iso, s.mem (s.arrEnv 2) v.1 = s.mem rightDel v.1) →
    SolValid G U s.mem (s.arrEnv 4) →
    (∀ v < n, s.mem (s.arrEnv 4) v < 2 ^ w) →
    ∃ s' W D R T,
      Eval mode w resolveIsoProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 4 →
        s'.mem aid j = s.mem aid j) ∧
      SolValid G (U ∪ W_iso) s'.mem (s.arrEnv 4) ∧
      (∀ v < n, s'.mem (s.arrEnv 4) v < 2 ^ w) ∧
      W ≤ cA * (∑ v ∈ W_iso, (1 + G.degree v) + 1) ∧
      D ≤ cA * (Nat.clog 2 (n + 2)) ^ dA + cA + 1
  /-- Specification of `extendActProg`: inputs `env 0..2 = [n, lo, hi]`,
  `arr 0..5 = [adjOff, adjData, leftDel, rightDel, actData, solArr]`.
  Produces `(env 0 = n', env 1 = m')` and fresh arrays `arr 0..4` (`hOff, hData, origId, aux0,
  aux1`) forming a valid instance on a subgraph `H` of `G[W_act]`
  (`n' ≤ |W_act|`, `m' ≤ |E(G[W_act])|`), preserving all pre-existing memory, such that combining
  any solution of `H` with `solArr` solves `G[U ∪ W_act]`. -/
  extendAct_spec : ∀ {w n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W_act : Finset (Fin n)) {s : PRAMState},
    4 ≤ w → wordScale * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w →
    s.env 0 = n → s.env 1 = lo → s.env 2 = hi →
    (∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r)) →
    OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      (s.arrEnv 4) lo hi →
    SolValid G U s.mem (s.arrEnv 5) →
    (∀ v < n, s.mem (s.arrEnv 5) v < 2 ^ w) →
    ∃ s' W D R T, ∃ (n' : ℕ) (H : SimpleGraph (Fin n')) (_ : DecidableRel H.Adj),
      Eval mode w extendActProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = H.edgeFinset.card ∧
      n' ≤ W_act.card ∧ H.edgeFinset.card ≤ inducedEdgeCount G W_act ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      IsInstance w H s'.mem (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4) ∧
      (∀ i < n', s'.mem (s'.arrEnv 2) i < n) ∧
      (∀ i₁ < n', ∀ i₂ < n', s'.mem (s'.arrEnv 2) i₁ = s'.mem (s'.arrEnv 2) i₂ → i₁ = i₂) ∧
      (∀ (memSub : Mem) (subSol : ArrId),
        (∀ r ∈ [0, 1, 2, 3, 4], ∀ j, memSub (s'.arrEnv r) j = s'.mem (s'.arrEnv r) j) →
        (∀ j, memSub (s.arrEnv 5) j = s'.mem (s.arrEnv 5) j) →
        InstSolValid w H memSub (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4) subSol →
        ∀ (memComb : Mem),
          (∀ i < n', memComb (s.arrEnv 5) (s'.mem (s'.arrEnv 2) i) = memSub subSol i) →
          (∀ v < n, (∀ i < n', s'.mem (s'.arrEnv 2) i ≠ v) →
            memComb (s.arrEnv 5) v = s'.mem (s.arrEnv 5) v) →
          SolValid G (U ∪ W_act) memComb (s.arrEnv 5)) ∧
      W ≤ cA * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ cA * (Nat.clog 2 (n + 2)) ^ dA + cA + 1
  /-- Specification of `subroutineProg` (Property B): inputs `env 0..2 = [n', m', n]`,
  `arr 0..3 = [hOff, hData, aux0, aux1]` encoding any valid instance on `H` (`n' ≤ n`).
  Returns fresh `arr 0 = subSol` solving `H`, preserving all pre-existing memory, in
  `O((n' + m') * (Nat.clog 2 (n + 2)) ^ a + 1)` work and `O((Nat.clog 2 (n + 2)) ^ dB)` depth. -/
  subroutine_spec : ∀ {w n' n : ℕ} (H : SimpleGraph (Fin n')) [DecidableRel H.Adj]
    {s : PRAMState},
    4 ≤ w → n' ≤ n →
    wordScale * ((n + 2) ^ wordExp + 2 * H.edgeFinset.card + 2) < 2 ^ w →
    s.env 0 = n' → s.env 1 = H.edgeFinset.card → s.env 2 = n →
    (∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r)) →
    IsInstance w H s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3) →
    ∃ s' W D R T,
      Eval mode w subroutineProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      InstSolValid w H s'.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3) (s'.arrEnv 0) ∧
      (∀ i < n', s'.mem (s'.arrEnv 0) i < 2 ^ w) ∧
      W ≤ cB * ((n' + H.edgeFinset.card) * (Nat.clog 2 (n + 2)) ^ a + 1) ∧
      D ≤ cB * (Nat.clog 2 (n + 2)) ^ dB + cB + 1

/-! ### Helper: `OrderedCutAccess` from `OrderedSparsePartition` -/

/-- Isolated vertices of part `p` inherit exact `OrderedCutAccess` against `U = V_{<p}`. -/
theorem OrderedSparsePartition.iso_cutAccess {n w P L : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel : ArrId}
    {actOff actData isoOff isoData : ArrId}
    (osp : OrderedSparsePartition G w mem adjOff adjData leftDel rightDel
      actOff actData isoOff isoData P L) (p : Fin P) :
    let U := Finset.univ.filter (fun u : Fin n ↦ (osp.partOf u).1 < p.1)
    let W_iso := Finset.univ.filter (fun u : Fin n ↦
      osp.partOf u = p ∧ mem leftDel u.1 = mem rightDel u.1)
    OrderedCutAccess G w U W_iso mem adjOff adjData leftDel rightDel isoData
      (mem isoOff p.1) (mem isoOff (p.1 + 1)) := by
  intro U W_iso
  have hIsoEnd : mem isoOff (p.1 + 1) ≤ n := by
    have hMono : ∀ a b, a ≤ b → b ≤ P → mem isoOff a ≤ mem isoOff b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_refl _
      | succ k ih =>
        by_cases hEq : a = k + 1
        · subst hEq; exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (osp.iso_off_mono k (by omega))
    exact le_trans (hMono (p.1 + 1) P p.isLt (le_refl P)) osp.iso_off_end
  refine ⟨Finset.disjoint_left.mpr fun v hvU hvW ↦ by
      have h1 := (Finset.mem_filter.mp hvU).2
      have h2 := (Finset.mem_filter.mp hvW).2.1
      rw [h2] at h1; omega,
    osp.csr, osp.del_bounds, ⟨osp.iso_off_mono p.1 p.isLt, hIsoEnd⟩,
    osp.iso_lt p, osp.iso_nodup p,
    fun v ↦ by rw [Finset.mem_filter]; simpa [Finset.mem_univ] using (osp.iso_mem p v).symm,
    fun v hvW j hj1 hj2 ↦ by
      rcases (Finset.mem_filter.mp hvW).2 with ⟨hvp, _⟩
      have hdb := osp.del_bounds v
      constructor
      · intro hjLt
        rcases osp.left_ordered v j hj1 hjLt with ⟨hu, hlt⟩
        rw [hvp] at hlt
        exact ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      · rintro ⟨hu, huU⟩
        have hlt := (Finset.mem_filter.mp huU).2
        by_contra hGe
        by_cases hLtR : j < mem rightDel v.1
        · rcases osp.internal_ordered v j (by omega) hLtR with ⟨hu', hpEq⟩
          have : (⟨mem adjData j, hu'⟩ : Fin n) = ⟨mem adjData j, hu⟩ := rfl
          rw [this, hvp] at hpEq; omega
        · rcases osp.right_ordered v j (by omega) hj2 with ⟨hu', hgt⟩
          have : (⟨mem adjData j, hu'⟩ : Fin n) = ⟨mem adjData j, hu⟩ := rfl
          rw [this, hvp] at hgt; omega,
    fun v hvW j hj1 hj2 ↦ by
      rcases (Finset.mem_filter.mp hvW).2 with ⟨hvp, hEqLR⟩
      constructor
      · intro ⟨h1, h2⟩; omega
      · rintro ⟨hu, huW⟩
        have hAdj := (osp.csr.adj_mem v j hj1 hj2).2
        have hDeg := osp.inducedDeg_part_eq p v hvp
        rw [hEqLR, Nat.sub_self] at hDeg
        have hPos : 0 < inducedDeg G (Finset.univ.filter fun u ↦ osp.partOf u = p) v := by
          rw [inducedDeg_eq_card_filter]
          exact Finset.card_pos.mpr ⟨⟨mem adjData j, hu⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huW).2.1⟩, hAdj⟩⟩
        omega⟩

/-- Active vertices of part `p` inherit exact `OrderedCutAccess` against `U ∪ W_iso`. -/
theorem OrderedSparsePartition.act_cutAccess {n w P L : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel : ArrId}
    {actOff actData isoOff isoData : ArrId}
    (osp : OrderedSparsePartition G w mem adjOff adjData leftDel rightDel
      actOff actData isoOff isoData P L) (p : Fin P) :
    let U := Finset.univ.filter (fun u : Fin n ↦ (osp.partOf u).1 < p.1)
    let W_iso := Finset.univ.filter (fun u : Fin n ↦
      osp.partOf u = p ∧ mem leftDel u.1 = mem rightDel u.1)
    let W_act := Finset.univ.filter (fun u : Fin n ↦
      osp.partOf u = p ∧ mem leftDel u.1 < mem rightDel u.1)
    OrderedCutAccess G w (U ∪ W_iso) W_act mem adjOff adjData leftDel rightDel actData
      (mem actOff p.1) (mem actOff (p.1 + 1)) := by
  intro U W_iso W_act
  have hActEnd : mem actOff (p.1 + 1) ≤ n := by
    have hMono : ∀ a b, a ≤ b → b ≤ P → mem actOff a ≤ mem actOff b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_refl _
      | succ k ih =>
        by_cases hEq : a = k + 1
        · subst hEq; exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (osp.act_off_mono k (by omega))
    exact le_trans (hMono (p.1 + 1) P p.isLt (le_refl P)) osp.act_off_end
  have hNoIsoEdge : ∀ v ∈ W_act, ∀ u ∈ W_iso, ¬ G.Adj v u := by
    intro v hvA u huI hAdj
    rcases (Finset.mem_filter.mp huI).2 with ⟨hup, hEqLR⟩
    have hDeg := osp.inducedDeg_part_eq p u hup
    rw [hEqLR, Nat.sub_self] at hDeg
    have hPos : 0 < inducedDeg G (Finset.univ.filter fun x ↦ osp.partOf x = p) u := by
      rw [inducedDeg_eq_card_filter]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvA).2.1⟩, hAdj.symm⟩⟩
    omega
  refine ⟨Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      rcases Finset.mem_union.mp hv1 with hvU | hvI
      · have h1 := (Finset.mem_filter.mp hvU).2
        have h2 := (Finset.mem_filter.mp hv2).2.1
        rw [h2] at h1; omega
      · have h1 := (Finset.mem_filter.mp hvI).2.2
        have h2 := (Finset.mem_filter.mp hv2).2.2
        omega,
    osp.csr, osp.del_bounds, ⟨osp.act_off_mono p.1 p.isLt, hActEnd⟩,
    osp.act_lt p, osp.act_nodup p,
    fun v ↦ by rw [Finset.mem_filter]; simpa [Finset.mem_univ] using (osp.act_mem p v).symm,
    fun v hvA j hj1 hj2 ↦ by
      rcases (Finset.mem_filter.mp hvA).2 with ⟨hvp, _⟩
      constructor
      · intro hjLt
        rcases osp.left_ordered v j hj1 hjLt with ⟨hu, hlt⟩
        rw [hvp] at hlt
        exact ⟨hu, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩
      · rintro ⟨hu, huUI⟩
        rcases Finset.mem_union.mp huUI with huU | huI
        · have hlt := (Finset.mem_filter.mp huU).2
          by_contra hGe
          by_cases hLtR : j < mem rightDel v.1
          · rcases osp.internal_ordered v j (by omega) hLtR with ⟨hu', hpEq⟩
            have : (⟨mem adjData j, hu'⟩ : Fin n) = ⟨mem adjData j, hu⟩ := rfl
            rw [this, hvp] at hpEq; omega
          · rcases osp.right_ordered v j (by omega) hj2 with ⟨hu', hgt⟩
            have : (⟨mem adjData j, hu'⟩ : Fin n) = ⟨mem adjData j, hu⟩ := rfl
            rw [this, hvp] at hgt; omega
        · exact absurd (osp.csr.adj_mem v j hj1 hj2).2 (hNoIsoEdge v hvA ⟨mem adjData j, hu⟩ huI),
    fun v hvA j hj1 hj2 ↦ by
      rcases (Finset.mem_filter.mp hvA).2 with ⟨hvp, _⟩
      constructor
      · rintro ⟨h1, h2⟩
        rcases osp.internal_ordered v j h1 h2 with ⟨hu, hpEq⟩
        rw [hvp] at hpEq
        have hdbU := osp.del_bounds ⟨mem adjData j, hu⟩
        dsimp only at hdbU
        have hLtU : mem leftDel (mem adjData j) < mem rightDel (mem adjData j) := by
          by_contra hGeU
          have hEqU : mem leftDel (mem adjData j) = mem rightDel (mem adjData j) := by omega
          exact hNoIsoEdge v hvA ⟨mem adjData j, hu⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq, hEqU⟩)
            (osp.csr.adj_mem v j hj1 hj2).2
        exact ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq, hLtU⟩⟩
      · rintro ⟨hu, huA⟩
        have hup := (Finset.mem_filter.mp huA).2.1
        constructor
        · by_contra hLt
          rcases osp.left_ordered v j hj1 (by omega) with ⟨hu', hlt⟩
          have : (⟨mem adjData j, hu'⟩ : Fin n) = ⟨mem adjData j, hu⟩ := rfl
          rw [this, hup, hvp] at hlt; exact lt_irrefl p hlt
        · by_contra hGe
          rcases osp.right_ordered v j (by omega) hj2 with ⟨hu', hgt⟩
          have : (⟨mem adjData j, hu'⟩ : Fin n) = ⟨mem adjData j, hu⟩ := rfl
          rw [this, hup, hvp] at hgt; exact lt_irrefl p hgt⟩

end Papers.arxiv_2608_08296

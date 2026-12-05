module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14915.AmpTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural and 3-regularity proofs for `fourLinToCubic`

Proves that the output graph of `fourLinToCubic tbl F` has a clean undirected edge list
(`fourLinToCubic_clean`), satisfies `10 ≤ n ≤ K ≤ 3 * n`, and is `3`-regular
(`fourLinToCubic_cubic`).
-/

public section

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

namespace Papers.arxiv_2602_14915

/-! ### Structural and cut-size proofs for `fourLinToCubic` -/

theorem varOcc_pos_of_mem_distinctVars {F : CSP Bool ℕ} {v : ℕ}
    (hv : v ∈ F.distinctVars) : 1 ≤ varOcc F v := by
  have hmem := CSP.mem_distinctVars.1 hv
  simp only [CSP.vars, List.mem_flatMap] at hmem
  rcases hmem with ⟨c, hcF, hvc⟩
  have hpos : 0 < F.countP (fun c => decide (v ∈ c.scope)) :=
    List.countP_pos_iff.2 ⟨c, hcF, decide_eq_true hvc⟩
  exact hpos

private theorem csp_nodup_distinctVars {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) :
    F.distinctVars.Nodup :=
  CSP.distinctVars_varCNF F ▸ CNF.nodup_distinctVars F.varCNF

theorem list_countP_flatMap {α β : Type*} (L : List α) (f : α → List β) (P : β → Bool) :
    (L.flatMap f).countP P = (L.map fun a => (f a).countP P).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.countP_append, ih]

theorem list_map_fst_zipIdx {α : Type*} (L : List α) :
    L.zipIdx.map Prod.fst = L := by
  have h : ∀ (L : List α) (k : ℕ), (L.zipIdx k).map Prod.fst = L := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x xs ih => intro k; simp [ih]
  exact h L 0

private theorem count_four_nodup (a b c d x : ℕ) (P : Prop) [Decidable P]
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (if a = x ∧ P then 1 else 0) + (if b = x ∧ P then 1 else 0) +
      (if c = x ∧ P then 1 else 0) + (if d = x ∧ P then 1 else 0) =
    if (x = a ∨ x = b ∨ x = c ∨ x = d) ∧ P then 1 else 0 := by
  by_cases hP : P
  · by_cases h0 : a = x
    · subst h0; simp [hab.symm, hac.symm, had.symm, hP]
    · by_cases h1 : b = x
      · subst h1; simp [h0, hbc.symm, hbd.symm, hP]
      · by_cases h2 : c = x
        · subst h2; simp [h0, h1, hcd.symm, hP]
        · by_cases h3 : d = x
          · subst h3; simp [h0, h1, h2, hP]
          · simp [h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, hP]
  · simp [hP]

private theorem gadgetNumVerts_le_72 (b : Bool) : gadgetNumVerts b ≤ 72 := by
  cases b <;> decide

theorem sum_varOcc_eq_four_mul {B : ℕ} {F : CSP Bool ℕ} (hF : IsBoundedFourLin B F) :
    (F.distinctVars.map (varOcc F)).sum = 4 * F.length := by
  -- Double count `(v, c)` with `v ∈ F.distinctVars`, `c ∈ F`, `v ∈ c.scope`.
  have hnd : F.distinctVars.Nodup := csp_nodup_distinctVars F
  have hswap : ∀ L : List (Constraint Bool ℕ),
      (∀ c ∈ L, c.scope.length = 4 ∧ c.scope.Nodup) →
      (∀ c ∈ L, ∀ v ∈ c.scope, v ∈ F.distinctVars) →
      (F.distinctVars.map fun v =>
        L.countP (fun c => decide (v ∈ c.scope))).sum = 4 * L.length := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons c cs ih =>
      intro hlen hsub
      have h1 := hlen c (List.mem_cons_self ..)
      have hsub1 := hsub c (List.mem_cons_self ..)
      have hih := ih (fun c' hc' => hlen c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc'))
      have hstep : (F.distinctVars.map fun v =>
            (c :: cs).countP (fun c' => decide (v ∈ c'.scope))).sum =
          (F.distinctVars.map fun v => if v ∈ c.scope then 1 else 0).sum +
            (F.distinctVars.map fun v => cs.countP (fun c' => decide (v ∈ c'.scope))).sum := by
        clear ih hih hlen hsub h1 hsub1
        induction F.distinctVars with
        | nil => simp
        | cons x xs ixs =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          by_cases hx : x ∈ c.scope <;> simp [hx] <;> omega
      have hhead : (F.distinctVars.map fun v => if v ∈ c.scope then 1 else 0).sum = 4 := by
        have hcnt : (F.distinctVars.map fun v => if v ∈ c.scope then 1 else 0).sum =
            F.distinctVars.countP (fun v => decide (v ∈ c.scope)) := by
          clear h1 hsub1 hnd
          induction F.distinctVars with
          | nil => simp
          | cons x xs ixs =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, ixs]
            by_cases hx : x ∈ c.scope
            · simp [hx, Nat.add_comm]
            · simp [hx]
        rw [hcnt, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
        have hset : (F.distinctVars.filter fun v => decide (v ∈ c.scope)).toFinset =
            c.scope.toFinset := by
          ext v; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hsub1 v h, h⟩⟩
        rw [hset, List.toFinset_card_of_nodup h1.2, h1.1]
      rw [hstep, hhead, hih, List.length_cons]
      omega
  exact hswap F hF.2.1 fun c hc v hv =>
    CSP.mem_distinctVars.2 (List.mem_flatMap.2 ⟨c, hc, hv⟩)

theorem occBefore_lt_varOcc {F : CSP Bool ℕ} {ei : ℕ} (hei : ei < F.length) {v : ℕ}
    (hv : v ∈ F[ei].scope) : occBefore F ei v < varOcc F v := by
  rw [occBefore_eq, varOcc_eq]
  have htake : F.take (ei + 1) = F.take ei ++ [F[ei]] := List.take_succ_eq_append_getElem hei
  have hsub : (F.take (ei + 1)).countP (fun c => decide (v ∈ c.scope)) ≤
      F.countP (fun c => decide (v ∈ c.scope)) := by
    have hsp : F = F.take (ei + 1) ++ F.drop (ei + 1) := (List.take_append_drop _ _).symm
    conv_rhs => rw [hsp]
    rw [List.countP_append]; omega
  rw [htake, List.countP_append, List.countP_cons, List.countP_nil, decide_eq_true hv] at hsub
  simp only [↓reduceIte] at hsub
  omega

theorem occBefore_strictMono {F : CSP Bool ℕ} {i j : ℕ} (hij : i < j) (hj : j < F.length)
    {v : ℕ} (hi : v ∈ F[i].scope) : occBefore F i v < occBefore F j v := by
  rw [occBefore_eq, occBefore_eq]
  have h1 : F.take (i + 1) = F.take i ++ [F[i]] := List.take_succ_eq_append_getElem (by omega)
  have h2 : F.take j = F.take (i + 1) ++ (F.drop (i + 1)).take (j - (i + 1)) := by
    have := List.take_add (i := i + 1) (j := j - (i + 1)) (l := F)
    rwa [show i + 1 + (j - (i + 1)) = j by omega] at this
  rw [h2, h1, List.countP_append, List.countP_append, List.countP_cons, List.countP_nil,
    decide_eq_true hi]
  simp only [↓reduceIte]
  omega

theorem exists_eq_of_lt_varOcc {F : CSP Bool ℕ} {v r : ℕ} (hr : r < varOcc F v) :
    ∃ (ei : ℕ) (hei : ei < F.length), v ∈ F[ei].scope ∧ occBefore F ei v = r := by
  -- Induction on prefix `k`: let `ei` be minimal with `occBefore F (ei + 1) v = r + 1`.
  have haux : ∀ (k : ℕ) (hk : k ≤ F.length),
      r < (F.take k).countP (fun c => decide (v ∈ c.scope)) →
      ∃ (ei : ℕ) (hei : ei < k), v ∈ (F[ei]'(by omega)).scope ∧ occBefore F ei v = r := by
    intro k
    induction k with
    | zero => intro _ h; simp at h
    | succ k ih =>
      intro hk hlt
      by_cases hprev : r < (F.take k).countP (fun c => decide (v ∈ c.scope))
      · obtain ⟨ei, hei, hv, hocc⟩ := ih (by omega) hprev
        exact ⟨ei, by omega, hv, hocc⟩
      · have htk : F.take (k + 1) = F.take k ++ [F[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [htk, List.countP_append, List.countP_cons, List.countP_nil] at hlt
        have hmem : v ∈ (F[k]'(by omega)).scope := by
          by_contra hn
          simp [hn] at hlt; omega
        refine ⟨k, Nat.lt_succ_self k, hmem, ?_⟩
        simp only [decide_eq_true hmem, ↓reduceIte] at hlt
        rw [occBefore_eq]; omega
  have hfull : (F.take F.length).countP (fun c => decide (v ∈ c.scope)) = varOcc F v := by
    simp [varOcc_eq]
  obtain ⟨ei, hei, hv, hocc⟩ := haux F.length le_rfl (by omega)
  exact ⟨ei, hei, hv, hocc⟩

theorem fourLinBase_eq_sum {T : ℕ} (F : CSP Bool ℕ) :
    fourLinBase T F = 48 * T * F.length + T * (F.map fun c => gadgetBase c.rel).sum := by
  rw [fourLinBase_eq]
  congr 1; congr 1
  induction F with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    have hbase : gadgetBase c.rel = if c.rel then 97 else 102 := by cases c.rel <;> rfl
    rw [hbase]
    cases c.rel <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      omega

theorem fourLinToCubic_clean {B T : ℕ} (tbl : AmpTable B T) {F : CSP Bool ℕ}
    (hF : IsBoundedFourLin B F) :
    CleanEdgeList (fourLinToCubic tbl F).1 ∧
    10 ≤ (fourLinToCubic tbl F).1.vertices.length ∧
    (fourLinToCubic tbl F).1.vertices.length ≤ (fourLinToCubic tbl F).2 ∧
    (fourLinToCubic tbl F).2 ≤ 3 * (fourLinToCubic tbl F).1.vertices.length := by
  set G := (fourLinToCubic tbl F).1
  set K := (fourLinToCubic tbl F).2
  have hnd_vars : F.distinctVars.Nodup := csp_nodup_distinctVars F
  have hstride_pos : 0 < tbl.stride := by rw [AmpTable.stride_eq]; omega
  -- Helper: injectivity of `ampVid` and `eqVid`.
  have hamp_inj : ∀ vi1 u1 vi2 u2, u1 < tbl.stride → u2 < tbl.stride →
      ampVid tbl.stride vi1 u1 = ampVid tbl.stride vi2 u2 → vi1 = vi2 ∧ u1 = u2 := by
    intro vi1 u1 vi2 u2 hu1 hu2 h
    simp only [ampVid_eq] at h
    have hdiv : vi1 * tbl.stride + u1 = vi2 * tbl.stride + u2 := by omega
    have h1 : (vi1 * tbl.stride + u1) / tbl.stride = vi1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hu1, add_zero]
    have h2 : (vi2 * tbl.stride + u2) / tbl.stride = vi2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hu2, add_zero]
    have hvi : vi1 = vi2 := by rw [← h1, ← h2, hdiv]
    subst hvi
    exact ⟨rfl, by omega⟩
  have heq_inj : ∀ ei1 t1 w1 ei2 t2 w2, t1 < T → t2 < T → w1 < 72 → w2 < 72 →
      eqVid T ei1 t1 w1 = eqVid T ei2 t2 w2 → ei1 = ei2 ∧ t1 = t2 ∧ w1 = w2 := by
    intro ei1 t1 w1 ei2 t2 w2 ht1 ht2 hw1 hw2 h
    simp only [eqVid_eq] at h
    have h1 : (ei1 * T + t1) * 72 + w1 = (ei2 * T + t2) * 72 + w2 := by omega
    have hw : w1 = w2 := by omega
    have het : ei1 * T + t1 = ei2 * T + t2 := by omega
    have hT : 0 < T := tbl.hT
    have hd1 : (ei1 * T + t1) / T = ei1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt ht1, add_zero]
    have hd2 : (ei2 * T + t2) / T = ei2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt ht2, add_zero]
    have hei : ei1 = ei2 := by rw [← hd1, ← hd2, het]
    subst hei
    exact ⟨rfl, by omega, hw⟩
  -- Helper: exact membership in `buildAmpVerts` and `buildEqVerts`.
  have hampV_spec : ∀ p ∈ F.distinctVars.zipIdx,
      let d := varOcc F p.1
      ∃ (hd1 : 1 ≤ d) (hdB : d ≤ B),
        tbl.nVertsList.getD d 0 = (tbl.spec d hd1 hdB).nVerts ∧
        tbl.edgesList.getD d [] = (tbl.spec d hd1 hdB).edges ∧
        (tbl.spec d hd1 hdB).nVerts < tbl.stride := by
    intro p hp
    have hmem : p.1 ∈ F.distinctVars := by
      rcases list_mem_zipIdx hp with ⟨hlt, hget⟩
      have := List.getElem_mem (l := F.distinctVars) (n := p.2) (by omega)
      simpa [hget] using this
    have hd1 := varOcc_pos_of_mem_distinctVars hmem
    have hdB := hF.2.2 p.1
    refine ⟨hd1, hdB, tbl.nVertsList_getD hd1 hdB, tbl.edgesList_getD hd1 hdB, ?_⟩
    have hle := (tbl.spec (varOcc F p.1) hd1 hdB).nVerts_le
    rw [AmpTable.stride_eq]
    have : 9 * (varOcc F p.1 * T) ≤ 9 * B * T := by
      have := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 9 hdB); linarith
    omega
  -- 1. `G.vertices.Nodup`: even amp vertices + odd eq vertices, each duplicate-free.
  have hampV_nd : (buildAmpVerts tbl F).Nodup := by
    rw [buildAmpVerts_eq]
    refine List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩
    · refine List.Nodup.map (fun u1 u2 h => ?_) List.nodup_range
      simp only [ampVid_eq] at h; omega
    · refine List.Pairwise.imp_of_mem (R := fun p1 p2 => p1.2 ≠ p2.2) ?_ ?_
      · intro p1 p2 hp1 hp2 hne x hx1 hx2
        rcases List.mem_map.1 hx1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.1 hx2 with ⟨u2, hu2, h⟩
        obtain ⟨_, _, hn1, _, hs1⟩ := hampV_spec p1 hp1
        obtain ⟨_, _, hn2, _, hs2⟩ := hampV_spec p2 hp2
        have hu1' : u1 < tbl.stride := by
          have := List.mem_range.1 hu1; change u1 < tbl.nVertsList.getD (varOcc F p1.1) 0 at this
          omega
        have hu2' : u2 < tbl.stride := by
          have := List.mem_range.1 hu2; change u2 < tbl.nVertsList.getD (varOcc F p2.1) 0 at this
          omega
        exact hne (hamp_inj _ _ _ _ hu1' hu2' h.symm).1
      · refine List.Pairwise.imp_of_mem ?_ (list_nodup_zipIdx F.distinctVars)
        intro p1 p2 hp1 hp2 hne heq
        exact hne (list_zipIdx_eq_of_snd_eq hp1 hp2 heq)
  have heqV_nd : (buildEqVerts T F).Nodup := by
    rw [buildEqVerts_eq]
    refine List.nodup_flatMap.2 ⟨fun p _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun t _ => ?_, ?_⟩
      · refine List.Nodup.map (fun w1 w2 h => ?_) List.nodup_range
        simp only [eqVid_eq] at h; omega
      · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
        intro t1 t2 ht1 ht2 hne x hx1 hx2
        rcases List.mem_map.1 hx1 with ⟨w1, hw1, rfl⟩
        rcases List.mem_map.1 hx2 with ⟨w2, hw2, h⟩
        have hw1' : w1 < 72 := lt_of_lt_of_le (List.mem_range.1 hw1) (gadgetNumVerts_le_72 _)
        have hw2' : w2 < 72 := lt_of_lt_of_le (List.mem_range.1 hw2) (gadgetNumVerts_le_72 _)
        exact hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht1) (List.mem_range.1 ht2)
          hw1' hw2' h.symm).2.1
    · refine List.Pairwise.imp_of_mem (R := fun p1 p2 => p1.2 ≠ p2.2) ?_ ?_
      · intro p1 p2 _ _ hne x hx1 hx2
        rcases List.mem_flatMap.1 hx1 with ⟨t1, ht1, hx1'⟩
        rcases List.mem_map.1 hx1' with ⟨w1, hw1, rfl⟩
        rcases List.mem_flatMap.1 hx2 with ⟨t2, ht2, hx2'⟩
        rcases List.mem_map.1 hx2' with ⟨w2, hw2, h⟩
        have hw1' : w1 < 72 := lt_of_lt_of_le (List.mem_range.1 hw1) (gadgetNumVerts_le_72 _)
        have hw2' : w2 < 72 := lt_of_lt_of_le (List.mem_range.1 hw2) (gadgetNumVerts_le_72 _)
        exact hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht1) (List.mem_range.1 ht2)
          hw1' hw2' h.symm).1
      · refine List.Pairwise.imp_of_mem ?_ (list_nodup_zipIdx F)
        intro p1 p2 hp1 hp2 hne heq
        exact hne (list_zipIdx_eq_of_snd_eq hp1 hp2 heq)
  have hV_nd : G.vertices.Nodup := by
    refine List.nodup_append.2 ⟨hampV_nd, heqV_nd, fun x hx1 y hy2 heq => ?_⟩
    subst heq
    rcases List.mem_flatMap.1 hx1 with ⟨p1, _, hx1'⟩
    rcases List.mem_map.1 hx1' with ⟨u, _, rfl⟩
    rcases List.mem_flatMap.1 hy2 with ⟨p2, _, hx2'⟩
    rcases List.mem_flatMap.1 hx2' with ⟨t, _, hx2''⟩
    rcases List.mem_map.1 hx2'' with ⟨w, _, h⟩
    simp only [ampVid_eq, eqVid_eq] at h; omega
  -- 2. Parity/order properties of the 3 edge lists:
  -- `buildAmpEdges`: both even, `e.1 < e.2`; `buildEqIntEdges`: both odd, `e.1 < e.2`;
  -- `buildEqExtEdges`: `e.1` even, `e.2` odd!
  have hampE_shape : ∀ e ∈ buildAmpEdges tbl F,
      e.1 % 2 = 0 ∧ e.2 % 2 = 0 ∧ e.1 < e.2 ∧
      e.1 ∈ buildAmpVerts tbl F ∧ e.2 ∈ buildAmpVerts tbl F := by
    intro e he
    rcases List.mem_flatMap.1 he with ⟨p, hp, he'⟩
    rcases List.mem_map.1 he' with ⟨e0, he0, rfl⟩
    obtain ⟨hd1, hdB, hn, hed, _⟩ := hampV_spec p hp
    change e0 ∈ tbl.edgesList.getD (varOcc F p.1) [] at he0
    rw [hed] at he0
    have hord := (tbl.spec (varOcc F p.1) hd1 hdB).edges_ordered e0 he0
    refine ⟨by simp only [ampVid_eq]; omega, by simp only [ampVid_eq]; omega,
      by simp only [ampVid_eq]; omega, ?_, ?_⟩
    · exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨e0.1,
        List.mem_range.2 (by change e0.1 < tbl.nVertsList.getD (varOcc F p.1) 0; omega), rfl⟩⟩
    · exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨e0.2,
        List.mem_range.2 (by change e0.2 < tbl.nVertsList.getD (varOcc F p.1) 0; omega), rfl⟩⟩
  have heqIntE_shape : ∀ e ∈ buildEqIntEdges T F,
      e.1 % 2 = 1 ∧ e.2 % 2 = 1 ∧ e.1 < e.2 ∧
      e.1 ∈ buildEqVerts T F ∧ e.2 ∈ buildEqVerts T F := by
    intro e he
    rcases List.mem_flatMap.1 he with ⟨p, hp, he1⟩
    rcases List.mem_flatMap.1 he1 with ⟨t, ht, he2⟩
    rcases List.mem_map.1 he2 with ⟨e0, he0, rfl⟩
    have hord := gadgetInternalEdges_ordered p.1.rel e0 he0
    refine ⟨by simp only [eqVid_eq]; omega, by simp only [eqVid_eq]; omega,
      by simp only [eqVid_eq]; omega, ?_, ?_⟩
    · exact List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨t, ht,
        List.mem_map.2 ⟨e0.1, List.mem_range.2 (by omega), rfl⟩⟩⟩
    · exact List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨t, ht,
        List.mem_map.2 ⟨e0.2, List.mem_range.2 hord.2, rfl⟩⟩⟩
  have heqExtE_shape : ∀ e ∈ buildEqExtEdges tbl F,
      e.1 % 2 = 0 ∧ e.2 % 2 = 1 ∧
      e.1 ∈ buildAmpVerts tbl F ∧ e.2 ∈ buildEqVerts T F := by
    intro e he
    rcases List.mem_flatMap.1 he with ⟨p, hp, he1⟩
    rcases List.mem_flatMap.1 he1 with ⟨t, ht, he2⟩
    have htT : t < T := List.mem_range.1 ht
    rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
    have hpF : p.1 ∈ F := by rw [← hpGet]; exact List.getElem_mem (by omega)
    have hsc4 : p.1.scope.length = 4 := (hF.2.1 p.1 hpF).1
    have hslot : ∀ j : Fin 4,
        let vj := p.1.scope.getD j.val 0
        ampVid tbl.stride (F.distinctVars.idxOf vj) (occBefore F p.2 vj * T + t) ∈
          buildAmpVerts tbl F ∧
        eqVid T p.2 t (gadgetPort p.1.rel j) ∈ buildEqVerts T F := by
      intro j
      have hj4 : j.val < p.1.scope.length := by omega
      have hvj_eq : p.1.scope.getD j.val 0 = p.1.scope[j.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj4, Option.getD_some]
      have hvj_mem_sc : p.1.scope.getD j.val 0 ∈ p.1.scope := by
        rw [hvj_eq]; exact List.getElem_mem hj4
      have hvj_mem_vars : p.1.scope.getD j.val 0 ∈ F.distinctVars :=
        CSP.mem_distinctVars.2 (List.mem_flatMap.2 ⟨p.1, hpF, hvj_mem_sc⟩)
      set vj := p.1.scope.getD j.val 0
      set vi := F.distinctVars.idxOf vj
      have hvi_lt : vi < F.distinctVars.length := List.idxOf_lt_length_of_mem hvj_mem_vars
      have hzip_mem : (vj, vi) ∈ F.distinctVars.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [vi, hvi_lt, List.getElem_idxOf]
      obtain ⟨hd1, hdB, hn, _, _⟩ := hampV_spec (vj, vi) hzip_mem
      have hocc_lt : occBefore F p.2 vj < varOcc F vj :=
        occBefore_lt_varOcc (by omega) (by simpa [hpGet] using hvj_mem_sc)
      have hct_lt : occBefore F p.2 vj * T + t < varOcc F vj * T := by
        have : (occBefore F p.2 vj + 1) * T ≤ varOcc F vj * T :=
          Nat.mul_le_mul_right T (by omega)
        linarith
      have hct_nv : occBefore F p.2 vj * T + t < tbl.nVertsList.getD (varOcc F vj) 0 := by
        have hk_le := (tbl.spec (varOcc F vj) hd1 hdB).k_le
        dsimp only at hn; omega
      constructor
      · exact List.mem_flatMap.2 ⟨(vj, vi), hzip_mem,
          List.mem_map.2 ⟨occBefore F p.2 vj * T + t, List.mem_range.2 hct_nv, rfl⟩⟩
      · exact List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨t, ht,
          List.mem_map.2 ⟨gadgetPort p.1.rel j, List.mem_range.2 (gadgetPort_lt p.1.rel j), rfl⟩⟩⟩
    rw [buildEqExtEdgesCopy_eq] at he2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
    rcases he2 with rfl | rfl | rfl | rfl
    · exact ⟨by rw [ampVid_eq]; omega, by rw [eqVid_eq]; omega, (hslot 0).1, (hslot 0).2⟩
    · exact ⟨by rw [ampVid_eq]; omega, by rw [eqVid_eq]; omega, (hslot 1).1, (hslot 1).2⟩
    · exact ⟨by rw [ampVid_eq]; omega, by rw [eqVid_eq]; omega, (hslot 2).1, (hslot 2).2⟩
    · exact ⟨by rw [ampVid_eq]; omega, by rw [eqVid_eq]; omega, (hslot 3).1, (hslot 3).2⟩
  -- 3. `G.edges.Nodup`
  have hampE_nd : (buildAmpEdges tbl F).Nodup := by
    rw [buildAmpEdges_eq]
    refine List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨hd1, hdB, _, hed, _⟩ := hampV_spec p hp
      have hnd : (tbl.edgesList.getD (varOcc F p.1) []).Nodup := by
        rw [hed]; exact (tbl.spec (varOcc F p.1) hd1 hdB).edges_nodup
      refine List.Nodup.map (fun e1 e2 h => ?_) hnd
      simp only [Prod.mk.injEq, ampVid_eq] at h
      exact Prod.ext (by omega) (by omega)
    · refine List.Pairwise.imp_of_mem (R := fun p1 p2 => p1.2 ≠ p2.2) ?_ ?_
      · intro p1 p2 hp1 hp2 hne e he1 he2
        rcases List.mem_map.1 he1 with ⟨e1, he1', rfl⟩
        rcases List.mem_map.1 he2 with ⟨e2, he2', h⟩
        obtain ⟨hd1, hdB1, _, hed1, hs1⟩ := hampV_spec p1 hp1
        obtain ⟨hd2, hdB2, _, hed2, hs2⟩ := hampV_spec p2 hp2
        change e1 ∈ tbl.edgesList.getD (varOcc F p1.1) [] at he1'
        change e2 ∈ tbl.edgesList.getD (varOcc F p2.1) [] at he2'
        rw [hed1] at he1'; rw [hed2] at he2'
        have ho1 := (tbl.spec _ hd1 hdB1).edges_ordered e1 he1'
        have ho2 := (tbl.spec _ hd2 hdB2).edges_ordered e2 he2'
        exact hne (hamp_inj _ _ _ _ (by omega) (by omega) (congrArg Prod.fst h).symm).1
      · refine List.Pairwise.imp_of_mem ?_ (list_nodup_zipIdx F.distinctVars)
        intro p1 p2 hp1 hp2 hne heq
        exact hne (list_zipIdx_eq_of_snd_eq hp1 hp2 heq)
  have heqIntE_nd : (buildEqIntEdges T F).Nodup := by
    rw [buildEqIntEdges_eq]
    refine List.nodup_flatMap.2 ⟨fun p _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun t _ => ?_, ?_⟩
      · refine List.Nodup.map (fun e1 e2 h => ?_) (gadgetInternalEdges_nodup p.1.rel)
        simp only [Prod.mk.injEq, eqVid_eq] at h
        exact Prod.ext (by omega) (by omega)
      · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
        intro t1 t2 ht1 ht2 hne e he1 he2
        rcases List.mem_map.1 he1 with ⟨e1, he1', rfl⟩
        rcases List.mem_map.1 he2 with ⟨e2, he2', h⟩
        have ho1 := gadgetInternalEdges_ordered p.1.rel e1 he1'
        have ho2 := gadgetInternalEdges_ordered p.1.rel e2 he2'
        have h72 : gadgetNumVerts p.1.rel ≤ 72 := by cases p.1.rel <;> decide
        exact hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht1) (List.mem_range.1 ht2)
          (by omega) (by omega) (congrArg Prod.fst h).symm).2.1
    · refine List.Pairwise.imp_of_mem (R := fun p1 p2 => p1.2 ≠ p2.2) ?_ ?_
      · intro p1 p2 _ _ hne e he1 he2
        rcases List.mem_flatMap.1 he1 with ⟨t1, ht1, he1'⟩
        rcases List.mem_map.1 he1' with ⟨e1, he1'', rfl⟩
        rcases List.mem_flatMap.1 he2 with ⟨t2, ht2, he2'⟩
        rcases List.mem_map.1 he2' with ⟨e2, he2'', h⟩
        have ho1 := gadgetInternalEdges_ordered p1.1.rel e1 he1''
        have ho2 := gadgetInternalEdges_ordered p2.1.rel e2 he2''
        have h721 : gadgetNumVerts p1.1.rel ≤ 72 := by cases p1.1.rel <;> decide
        have h722 : gadgetNumVerts p2.1.rel ≤ 72 := by cases p2.1.rel <;> decide
        exact hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht1) (List.mem_range.1 ht2)
          (by omega) (by omega) (congrArg Prod.fst h).symm).1
      · refine List.Pairwise.imp_of_mem ?_ (list_nodup_zipIdx F)
        intro p1 p2 hp1 hp2 hne heq
        exact hne (list_zipIdx_eq_of_snd_eq hp1 hp2 heq)
  have heqExtE_nd : (buildEqExtEdges tbl F).Nodup := by
    -- Every external edge has a distinct second endpoint `eqVid T p.2 t (gadgetPort p.1.rel j)`!
    rw [buildEqExtEdges_eq]
    have hcopy_nd : ∀ c ei t, (buildEqExtEdgesCopy tbl.stride T F c ei t).Nodup := by
      intro c ei t
      rw [buildEqExtEdgesCopy_eq]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, Prod.mk.injEq, eqVid_eq]
      cases c.rel <;> simp [gadgetPort_eq]
    have hcopy_snd : ∀ c ei t e, e ∈ buildEqExtEdgesCopy tbl.stride T F c ei t →
        ∃ j : Fin 4, e.2 = eqVid T ei t (gadgetPort c.rel j) := by
      intro c ei t e he
      rw [buildEqExtEdgesCopy_eq] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    refine List.nodup_flatMap.2 ⟨fun p _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun t _ => hcopy_nd p.1 p.2 t, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro t1 t2 ht1 ht2 hne e he1 he2
      obtain ⟨j1, hj1⟩ := hcopy_snd p.1 p.2 t1 e he1
      obtain ⟨j2, hj2⟩ := hcopy_snd p.1 p.2 t2 e he2
      have hlt1 : gadgetPort p.1.rel j1 < 72 :=
        lt_of_lt_of_le (gadgetPort_lt p.1.rel j1) (gadgetNumVerts_le_72 _)
      have hlt2 : gadgetPort p.1.rel j2 < 72 :=
        lt_of_lt_of_le (gadgetPort_lt p.1.rel j2) (gadgetNumVerts_le_72 _)
      exact hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht1) (List.mem_range.1 ht2)
        hlt1 hlt2 (hj1.symm.trans hj2)).2.1
    · refine List.Pairwise.imp_of_mem (R := fun p1 p2 => p1.2 ≠ p2.2) ?_ ?_
      · intro p1 p2 _ _ hne e he1 he2
        rcases List.mem_flatMap.1 he1 with ⟨t1, ht1, he1'⟩
        rcases List.mem_flatMap.1 he2 with ⟨t2, ht2, he2'⟩
        obtain ⟨j1, hj1⟩ := hcopy_snd p1.1 p1.2 t1 e he1'
        obtain ⟨j2, hj2⟩ := hcopy_snd p2.1 p2.2 t2 e he2'
        have hlt1 : gadgetPort p1.1.rel j1 < 72 :=
          lt_of_lt_of_le (gadgetPort_lt p1.1.rel j1) (gadgetNumVerts_le_72 _)
        have hlt2 : gadgetPort p2.1.rel j2 < 72 :=
          lt_of_lt_of_le (gadgetPort_lt p2.1.rel j2) (gadgetNumVerts_le_72 _)
        exact hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht1) (List.mem_range.1 ht2)
          hlt1 hlt2 (hj1.symm.trans hj2)).1
      · refine List.Pairwise.imp_of_mem ?_ (list_nodup_zipIdx F)
        intro p1 p2 hp1 hp2 hne heq
        exact hne (list_zipIdx_eq_of_snd_eq hp1 hp2 heq)
  have hE_nd : G.edges.Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hampE_nd, heqIntE_nd,
      fun e h1 e' h2 heq => ?_⟩, heqExtE_nd, fun e h1 e' h2 heq => ?_⟩
    · subst heq; have s1 := hampE_shape e h1; have s2 := heqIntE_shape e h2; omega
    · subst heq; have s2 := heqExtE_shape e h2
      rcases List.mem_append.1 h1 with h1a | h1b
      · have s1 := hampE_shape e h1a; omega
      · have s1 := heqIntE_shape e h1b; omega
  have hclean : CleanEdgeList G := by
    refine ⟨hV_nd, hE_nd, fun e he => ?_, fun e he => ?_, fun e he hrev => ?_⟩
    · rcases List.mem_append.1 he with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · have s := hampE_shape e h1a
          exact ⟨List.mem_append_left _ s.2.2.2.1, List.mem_append_left _ s.2.2.2.2⟩
        · have s := heqIntE_shape e h1b
          exact ⟨List.mem_append_right _ s.2.2.2.1, List.mem_append_right _ s.2.2.2.2⟩
      · have s := heqExtE_shape e h2
        exact ⟨List.mem_append_left _ s.2.2.1, List.mem_append_right _ s.2.2.2⟩
    · rcases List.mem_append.1 he with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · have s := hampE_shape e h1a; omega
        · have s := heqIntE_shape e h1b; omega
      · have s := heqExtE_shape e h2; omega
    · rcases List.mem_append.1 he with h1 | h2 <;> rcases List.mem_append.1 hrev with r1 | r2
      · rcases List.mem_append.1 h1 with h1a | h1b <;>
          rcases List.mem_append.1 r1 with r1a | r1b
        · have s1 := hampE_shape e h1a; have s2 := hampE_shape (e.2, e.1) r1a; dsimp at s2; omega
        · have s1 := hampE_shape e h1a; have s2 := heqIntE_shape (e.2, e.1) r1b; dsimp at s2; omega
        · have s1 := heqIntE_shape e h1b; have s2 := hampE_shape (e.2, e.1) r1a; dsimp at s2; omega
        · have s1 := heqIntE_shape e h1b; have s2 := heqIntE_shape (e.2, e.1) r1b; dsimp at s2
          omega
      · have s2 := heqExtE_shape (e.2, e.1) r2; dsimp at s2
        rcases List.mem_append.1 h1 with h1a | h1b
        · have s1 := hampE_shape e h1a; omega
        · have s1 := heqIntE_shape e h1b; omega
      · have s1 := heqExtE_shape e h2
        rcases List.mem_append.1 r1 with r1a | r1b
        · have s2 := hampE_shape (e.2, e.1) r1a; dsimp at s2; omega
        · have s2 := heqIntE_shape (e.2, e.1) r1b; dsimp at s2; omega
      · have s1 := heqExtE_shape e h2; have s2 := heqExtE_shape (e.2, e.1) r2; dsimp at s2; omega
  -- 4. Vertex count bounds: `10 ≤ G.vertices.length ≤ K`.
  have hM_pos : 1 ≤ F.length := List.length_pos_of_ne_nil hF.1
  have hT_pos : 1 ≤ T := tbl.hT
  have hlen_eqV_ge : 68 * T * F.length ≤ (buildEqVerts T F).length := by
    rw [buildEqVerts_eq]
    simp only [List.length_flatMap, List.length_map, List.length_range]
    have h1 : ∀ p ∈ F.zipIdx,
        68 * T ≤ ((List.range T).map fun _ => gadgetNumVerts p.1.rel).sum := by
      intro p _
      have hg : 68 ≤ gadgetNumVerts p.1.rel := by cases p.1.rel <;> decide
      calc 68 * T = ((List.range T).map fun _ => 68).sum := by simp [mul_comm]
        _ ≤ _ := List.sum_le_sum fun _ _ => hg
    calc 68 * T * F.length = (F.zipIdx.map fun _ => 68 * T).sum := by simp [mul_comm]
      _ ≤ _ := List.sum_le_sum h1
  have hlen_eqV_le : (buildEqVerts T F).length ≤ 72 * T * F.length := by
    rw [buildEqVerts_eq]
    simp only [List.length_flatMap, List.length_map, List.length_range]
    have h1 : ∀ p ∈ F.zipIdx,
        ((List.range T).map fun _ => gadgetNumVerts p.1.rel).sum ≤ 72 * T := by
      intro p _
      have hg : gadgetNumVerts p.1.rel ≤ 72 := by cases p.1.rel <;> decide
      calc _ ≤ ((List.range T).map fun _ => 72).sum := List.sum_le_sum fun _ _ => hg
        _ = 72 * T := by simp [mul_comm]
    calc _ ≤ (F.zipIdx.map fun _ => 72 * T).sum := List.sum_le_sum h1
      _ = 72 * T * F.length := by simp [mul_comm]
  have hlen_ampV_le : (buildAmpVerts tbl F).length ≤ 36 * T * F.length := by
    rw [buildAmpVerts_eq]
    simp only [List.length_flatMap, List.length_map, List.length_range]
    have hsum : (F.distinctVars.zipIdx.map fun p => tbl.nVertsList.getD (varOcc F p.1) 0).sum ≤
        (F.distinctVars.zipIdx.map fun p => 9 * (varOcc F p.1 * T)).sum := by
      refine List.sum_le_sum fun p hp => ?_
      obtain ⟨hd1, hdB, hn, _, _⟩ := hampV_spec p hp
      rw [hn]; exact (tbl.spec (varOcc F p.1) hd1 hdB).nVerts_le
    have hmap_zip : ∀ (L : List ℕ) (f : ℕ → ℕ),
        (L.zipIdx.map fun p => f p.1).sum = (L.map f).sum := by
      intro L f
      rw [show (fun p : ℕ × ℕ => f p.1) = f ∘ Prod.fst from rfl, ← List.map_map,
        list_map_fst_zipIdx]
    have h9 : (F.distinctVars.map fun v => 9 * (varOcc F v * T)).sum =
        9 * T * (F.distinctVars.map (varOcc F)).sum := by
      induction F.distinctVars with
      | nil => simp
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have htot := sum_varOcc_eq_four_mul hF
    calc (F.distinctVars.zipIdx.map fun p =>
            tbl.nVertsList.getD (F.countP fun c => decide (p.1 ∈ c.scope)) 0).sum
        ≤ (F.distinctVars.zipIdx.map fun p => 9 * (varOcc F p.1 * T)).sum := hsum
      _ = (F.distinctVars.map fun v => 9 * (varOcc F v * T)).sum :=
          hmap_zip F.distinctVars (fun v => 9 * (varOcc F v * T))
      _ = 9 * T * (4 * F.length) := by rw [h9, htot]
      _ = 36 * T * F.length := by ring
  set N := T * F.length
  have hN_pos : 1 ≤ N := Nat.mul_pos hT_pos hM_pos
  have hlen_eqV_ge' : 68 * N ≤ (buildEqVerts T F).length := by
    simpa only [N, mul_assoc] using hlen_eqV_ge
  have hlen_eqV_le' : (buildEqVerts T F).length ≤ 72 * N := by
    simpa only [N, mul_assoc] using hlen_eqV_le
  have hlen_ampV_le' : (buildAmpVerts tbl F).length ≤ 36 * N := by
    simpa only [N, mul_assoc] using hlen_ampV_le
  have hbase_ge : 145 * N ≤ fourLinBase T F := by
    rw [fourLinBase_eq_sum]
    have hg : 97 * F.length ≤ (F.map fun c => gadgetBase c.rel).sum := by
      calc 97 * F.length = (F.map fun _ => 97).sum := by simp [mul_comm]
        _ ≤ _ := List.sum_le_sum fun c _ => by cases c.rel <;> decide
    have h1 : 97 * N ≤ T * (F.map fun c => gadgetBase c.rel).sum := by
      calc 97 * N = T * (97 * F.length) := by dsimp only [N]; ring
        _ ≤ _ := Nat.mul_le_mul_left T hg
    have h48 : 48 * T * F.length = 48 * N := by dsimp only [N]; ring
    omega
  have hlen_V : G.vertices.length = (buildAmpVerts tbl F).length + (buildEqVerts T F).length :=
    List.length_append
  have hbase_le : fourLinBase T F ≤ 150 * N := by
    rw [fourLinBase_eq_sum]
    have hg : (F.map fun c => gadgetBase c.rel).sum ≤ 102 * F.length := by
      calc _ ≤ (F.map fun _ => 102).sum := List.sum_le_sum fun c _ => by cases c.rel <;> decide
        _ = 102 * F.length := by simp [mul_comm]
    have h1 : T * (F.map fun c => gadgetBase c.rel).sum ≤ 102 * N := by
      calc T * (F.map fun c => gadgetBase c.rel).sum ≤ T * (102 * F.length) :=
            Nat.mul_le_mul_left T hg
        _ = 102 * N := by dsimp only [N]; ring
    have h48 : 48 * T * F.length = 48 * N := by dsimp only [N]; ring
    omega
  refine ⟨hclean, ?_, ?_, ?_⟩
  · omega
  · have hdiv_le : N / 1000 ≤ N := Nat.div_le_self _ _
    have hK_eq : K = fourLinBase T F - N / 1000 := rfl
    omega
  · have hK_eq : K = fourLinBase T F - N / 1000 := rfl
    omega

theorem fourLinToCubic_cubic {B T : ℕ} (tbl : AmpTable B T) {F : CSP Bool ℕ}
    (hF : IsBoundedFourLin B F) :
    (fourLinToCubic tbl F).1.induced.IsRegularOfDegree 3 := by
  classical
  have hclean := (fourLinToCubic_clean tbl hF).1
  set G := (fourLinToCubic tbl F).1
  have hstride_pos : 0 < tbl.stride := by rw [AmpTable.stride_eq]; omega
  have hamp_inj : ∀ vi1 u1 vi2 u2, u1 < tbl.stride → u2 < tbl.stride →
      ampVid tbl.stride vi1 u1 = ampVid tbl.stride vi2 u2 → vi1 = vi2 ∧ u1 = u2 := by
    intro vi1 u1 vi2 u2 hu1 hu2 h
    simp only [ampVid_eq] at h
    have hdiv : vi1 * tbl.stride + u1 = vi2 * tbl.stride + u2 := by omega
    have h1 : (vi1 * tbl.stride + u1) / tbl.stride = vi1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hu1, add_zero]
    have h2 : (vi2 * tbl.stride + u2) / tbl.stride = vi2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hu2, add_zero]
    have hvi : vi1 = vi2 := by rw [← h1, ← h2, hdiv]
    subst hvi; exact ⟨rfl, by omega⟩
  have heq_inj : ∀ ei1 t1 w1 ei2 t2 w2, t1 < T → t2 < T → w1 < 72 → w2 < 72 →
      eqVid T ei1 t1 w1 = eqVid T ei2 t2 w2 → ei1 = ei2 ∧ t1 = t2 ∧ w1 = w2 := by
    intro ei1 t1 w1 ei2 t2 w2 ht1 ht2 hw1 hw2 h
    simp only [eqVid_eq] at h
    have hw : w1 = w2 := by omega
    have het : ei1 * T + t1 = ei2 * T + t2 := by omega
    have hT : 0 < T := tbl.hT
    have hd1 : (ei1 * T + t1) / T = ei1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt ht1, add_zero]
    have hd2 : (ei2 * T + t2) / T = ei2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt ht2, add_zero]
    have hei : ei1 = ei2 := by rw [← hd1, ← hd2, het]
    subst hei; exact ⟨rfl, by omega, hw⟩
  have hcountP_flatMap : ∀ {α β : Type} (L : List α) (f : α → List β) (P : β → Bool),
      (L.flatMap f).countP P = (L.map fun a => (f a).countP P).sum :=
    fun L f P => list_countP_flatMap L f P
  have hsum_single : ∀ {α : Type} (L : List α) (hnd : L.Nodup) (a : α) (ha : a ∈ L)
      (f : α → ℕ), (∀ b ∈ L, b ≠ a → f b = 0) → (L.map f).sum = f a := by
    intro α L
    induction L with
    | nil => intro _ _ ha; simp at ha
    | cons x xs ih =>
      intro hnd a ha f hzero
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 ha with rfl | hmem
      · have hz : (xs.map f).sum = 0 :=
          List.sum_eq_zero_iff.2 fun y hy => by
            rcases List.mem_map.1 hy with ⟨b, hb, rfl⟩
            exact hzero b (List.mem_cons_of_mem _ hb) (fun h => hnd.1 (h ▸ hb))
        omega
      · have hfx : f x = 0 := hzero x (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hmem))
        rw [hfx, zero_add]
        exact ih hnd.2 a hmem f fun b hb hne => hzero b (List.mem_cons_of_mem _ hb) hne
  intro ⟨x, hx⟩
  rw [hclean.degree_eq_countP ⟨x, hx⟩]
  change (buildAmpEdges tbl F ++ buildEqIntEdges T F ++ buildEqExtEdges tbl F).countP
    (fun e => e.1 == x || e.2 == x) = 3
  rw [List.countP_append, List.countP_append]
  rcases List.mem_append.1 hx with hxAmp | hxEq
  · -- Case 1: `x = ampVid tbl.stride vi u` (even).
    rcases List.mem_flatMap.1 hxAmp with ⟨p, hp, hx1⟩
    rcases List.mem_map.1 hx1 with ⟨u, hu, rfl⟩
    rcases list_mem_zipIdx hp with ⟨hpLen, hpGet⟩
    have hv_mem : p.1 ∈ F.distinctVars := by rw [← hpGet]; exact List.getElem_mem (by omega)
    have hd1 : 1 ≤ varOcc F p.1 := varOcc_pos_of_mem_distinctVars hv_mem
    have hdB : varOcc F p.1 ≤ B := hF.2.2 p.1
    set A := tbl.spec (varOcc F p.1) hd1 hdB
    have hu_lt : u < A.nVerts := by
      have := List.mem_range.1 hu
      change u < tbl.nVertsList.getD (varOcc F p.1) 0 at this
      rwa [tbl.nVertsList_getD hd1 hdB] at this
    have hA_str : A.nVerts < tbl.stride := by
      have hle := A.nVerts_le
      rw [AmpTable.stride_eq]
      have : 9 * (varOcc F p.1 * T) ≤ 9 * B * T := by
        have := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 9 hdB); linarith
      omega
    -- 1a. `buildEqIntEdges` contributes 0 (all endpoints odd).
    have hzero_int : (buildEqIntEdges T F).countP
        (fun e => e.1 == ampVid tbl.stride p.2 u || e.2 == ampVid tbl.stride p.2 u) = 0 := by
      rw [List.countP_eq_zero]
      intro e he
      rcases List.mem_flatMap.1 he with ⟨q, _, h1⟩
      rcases List.mem_flatMap.1 h1 with ⟨t, _, h2⟩
      rcases List.mem_map.1 h2 with ⟨e0, _, rfl⟩
      simp only [Bool.or_eq_true, beq_iff_eq, ampVid_eq, eqVid_eq]; omega
    -- 1b. `buildAmpEdges` contributes `A.edges.countP (e.1 == u || e.2 == u)`.
    have hcnt_amp : (buildAmpEdges tbl F).countP
        (fun e => e.1 == ampVid tbl.stride p.2 u || e.2 == ampVid tbl.stride p.2 u) =
        A.edges.countP (fun e => e.1 == u || e.2 == u) := by
      rw [buildAmpEdges_eq]
      rw [hcountP_flatMap, hsum_single _ ((list_nodup_zipIdx _)) p hp]
      · change ((tbl.edgesList.getD (varOcc F p.1) []).map
          fun e => (ampVid tbl.stride p.2 e.1, ampVid tbl.stride p.2 e.2)).countP _ = _
        rw [tbl.edgesList_getD hd1 hdB, List.countP_map]
        refine List.countP_congr fun e _ => ?_
        simp only [Function.comp_apply, Bool.or_eq_true, beq_iff_eq, ampVid_eq]
        omega
      · intro q hq hne
        rw [List.countP_eq_zero]
        intro e he
        rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
        rcases list_mem_zipIdx hq with ⟨hqLen, hqGet⟩
        have hqv : q.1 ∈ F.distinctVars := by rw [← hqGet]; exact List.getElem_mem (by omega)
        have hqd1 := varOcc_pos_of_mem_distinctVars hqv
        have hqdB := hF.2.2 q.1
        change e0 ∈ tbl.edgesList.getD (varOcc F q.1) [] at he0
        rw [tbl.edgesList_getD hqd1 hqdB] at he0
        have hqo := (tbl.spec _ hqd1 hqdB).edges_ordered e0 he0
        have hq_str : (tbl.spec _ hqd1 hqdB).nVerts < tbl.stride := by
          have := (tbl.spec _ hqd1 hqdB).nVerts_le
          rw [AmpTable.stride_eq]
          have : 9 * (varOcc F q.1 * T) ≤ 9 * B * T := by
            have := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 9 hqdB); linarith
          omega
        have hqne2 : q.2 ≠ p.2 := fun h => hne (list_zipIdx_eq_of_snd_eq hq hp h)
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        exact ⟨fun h => hqne2 (hamp_inj _ _ _ _ (by omega) (by omega) h).1,
               fun h => hqne2 (hamp_inj _ _ _ _ (by omega) (by omega) h).1⟩
    -- 1c. `buildEqExtEdges` contributes `1` if `u < varOcc F p.1 * T`, else `0`!
    have hcnt_ext : (buildEqExtEdges tbl F).countP
        (fun e => e.1 == ampVid tbl.stride p.2 u || e.2 == ampVid tbl.stride p.2 u) =
        if u < varOcc F p.1 * T then 1 else 0 := by
      have hidx_p : F.distinctVars.idxOf p.1 = p.2 := by
        have hnd := csp_nodup_distinctVars F
        have hlt : p.2 < F.distinctVars.length := by omega
        have := hnd.idxOf_getElem p.2 hlt
        simpa [hpGet] using this
      have hhit : ∀ q ∈ F.zipIdx, ∀ t ∈ List.range T,
          (buildEqExtEdgesCopy tbl.stride T F q.1 q.2 t).countP
            (fun e => e.1 == ampVid tbl.stride p.2 u || e.2 == ampVid tbl.stride p.2 u) =
          if p.1 ∈ q.1.scope ∧ occBefore F q.2 p.1 * T + t = u then 1 else 0 := by
        intro q hq t ht
        have htT : t < T := List.mem_range.1 ht
        rcases list_mem_zipIdx hq with ⟨hqLen, hqGet⟩
        have hqF : q.1 ∈ F := by rw [← hqGet]; exact List.getElem_mem (by omega)
        have hsc4 := (hF.2.1 q.1 hqF).1
        have hscNd := (hF.2.1 q.1 hqF).2
        have hslot_eq : ∀ j : Fin 4,
            (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD j.val 0))
                (occBefore F q.2 (q.1.scope.getD j.val 0) * T + t) == ampVid tbl.stride p.2 u ||
              eqVid T q.2 t (gadgetPort q.1.rel j) == ampVid tbl.stride p.2 u) =
            decide (q.1.scope.getD j.val 0 = p.1 ∧ occBefore F q.2 p.1 * T + t = u) := by
          intro j
          have hj4 : j.val < q.1.scope.length := by omega
          have hvj_mem : q.1.scope.getD j.val 0 ∈ q.1.scope := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj4, Option.getD_some]
            exact List.getElem_mem hj4
          have hvj_vars : q.1.scope.getD j.val 0 ∈ F.distinctVars :=
            CSP.mem_distinctVars.2 (List.mem_flatMap.2 ⟨q.1, hqF, hvj_mem⟩)
          have hvj_ei : q.1.scope.getD j.val 0 ∈ F[q.2].scope := by
            rw [hqGet]; exact hvj_mem
          have hocc_lt := occBefore_lt_varOcc hqLen hvj_ei
          have hocc_B := hF.2.2 (q.1.scope.getD j.val 0)
          have hct_str : occBefore F q.2 (q.1.scope.getD j.val 0) * T + t < tbl.stride := by
            rw [AmpTable.stride_eq]
            have : (occBefore F q.2 (q.1.scope.getD j.val 0) + 1) * T ≤ B * T :=
              Nat.mul_le_mul_right T (by omega)
            nlinarith
          have hodd :
              (eqVid T q.2 t (gadgetPort q.1.rel j) == ampVid tbl.stride p.2 u) = false := by
            rw [beq_eq_false_iff_ne]; simp only [eqVid_eq, ampVid_eq]; omega
          rw [hodd, Bool.or_false, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
          constructor
          · intro h
            obtain ⟨hvi, hct⟩ := hamp_inj _ _ _ _ hct_str (by omega) h
            have hv_eq : q.1.scope.getD j.val 0 = p.1 := by
              rw [← hidx_p] at hvi
              exact (List.idxOf_inj hvj_vars).1 hvi
            exact ⟨hv_eq, by rwa [hv_eq] at hct⟩
          · rintro ⟨hv_eq, hct⟩
            rw [hv_eq, hidx_p, hct]
        have hs0 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 0 0))
              (occBefore F q.2 (q.1.scope.getD 0 0) * T + t) == ampVid tbl.stride p.2 u ||
            eqVid T q.2 t (gadgetPort q.1.rel 0) == ampVid tbl.stride p.2 u) =
            decide (q.1.scope.getD 0 0 = p.1 ∧ occBefore F q.2 p.1 * T + t = u) := hslot_eq 0
        have hs1 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 1 0))
              (occBefore F q.2 (q.1.scope.getD 1 0) * T + t) == ampVid tbl.stride p.2 u ||
            eqVid T q.2 t (gadgetPort q.1.rel 1) == ampVid tbl.stride p.2 u) =
            decide (q.1.scope.getD 1 0 = p.1 ∧ occBefore F q.2 p.1 * T + t = u) := hslot_eq 1
        have hs2 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 2 0))
              (occBefore F q.2 (q.1.scope.getD 2 0) * T + t) == ampVid tbl.stride p.2 u ||
            eqVid T q.2 t (gadgetPort q.1.rel 2) == ampVid tbl.stride p.2 u) =
            decide (q.1.scope.getD 2 0 = p.1 ∧ occBefore F q.2 p.1 * T + t = u) := hslot_eq 2
        have hs3 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 3 0))
              (occBefore F q.2 (q.1.scope.getD 3 0) * T + t) == ampVid tbl.stride p.2 u ||
            eqVid T q.2 t (gadgetPort q.1.rel 3) == ampVid tbl.stride p.2 u) =
            decide (q.1.scope.getD 3 0 = p.1 ∧ occBefore F q.2 p.1 * T + t = u) := hslot_eq 3
        rw [buildEqExtEdgesCopy_eq]
        dsimp only
        simp only [List.countP_cons, List.countP_nil]
        rw [hs0, hs1, hs2, hs3]
        simp only [decide_eq_true_eq]
        -- Since `q.1.scope` has length 4 and is Nodup, `p.1` equals at most one of `scope[0..3]`.
        set s0 := q.1.scope.getD 0 0
        set s1 := q.1.scope.getD 1 0
        set s2 := q.1.scope.getD 2 0
        set s3 := q.1.scope.getD 3 0
        have hsc_eq : q.1.scope = [s0, s1, s2, s3] := by
          dsimp only [s0, s1, s2, s3]
          match hs : q.1.scope, hsc4 with
          | [a, b, c, d], _ => rfl
        rw [hsc_eq] at hscNd ⊢
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hscNd
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hres := count_four_nodup s0 s1 s2 s3 p.1 (occBefore F q.2 p.1 * T + t = u)
          hscNd.1.1 hscNd.1.2.1 hscNd.1.2.2 hscNd.2.1.1 hscNd.2.1.2 hscNd.2.2.1
        omega
      rw [buildEqExtEdges_eq]
      rw [hcountP_flatMap]
      have hinner : ∀ q ∈ F.zipIdx,
          ((List.range T).flatMap fun t => buildEqExtEdgesCopy tbl.stride T F q.1 q.2 t).countP
            (fun e => e.1 == ampVid tbl.stride p.2 u || e.2 == ampVid tbl.stride p.2 u) =
          if p.1 ∈ q.1.scope ∧ occBefore F q.2 p.1 = u / T ∧ u % T < T then
            if u < varOcc F p.1 * T then 1 else 0
          else 0 := by
        intro q hq
        rw [hcountP_flatMap]
        have hTpos : 0 < T := tbl.hT
        have hmod : u % T < T := Nat.mod_lt u hTpos
        rw [congrArg List.sum (List.map_congr_left fun t ht => hhit q hq t ht)]
        by_cases hcond : p.1 ∈ q.1.scope ∧ occBefore F q.2 p.1 = u / T
        · have hlt : u < varOcc F p.1 * T := by
            rcases list_mem_zipIdx hq with ⟨hqLen, hqGet⟩
            have hocc := occBefore_lt_varOcc (by omega) (by simpa [hqGet] using hcond.1)
            have : (u / T + 1) * T ≤ varOcc F p.1 * T := Nat.mul_le_mul_right T (by omega)
            have hdm := Nat.div_add_mod u T
            linarith
          simp only [hcond.1, hcond.2, hmod, hlt, and_self, ↓reduceIte]
          rw [hsum_single _ List.nodup_range (u % T) (List.mem_range.2 hmod)]
          · have hdm : u / T * T + u % T = u := by linarith [Nat.div_add_mod u T]
            simp [hdm]
          · intro t ht hne
            have hne_u : u / T * T + t ≠ u := fun h => hne (by
              have hdm := Nat.div_add_mod u T
              rw [mul_comm] at hdm
              omega)
            simp [hne_u]
        · simp only [hmod, and_true, hcond, ↓reduceIte]
          refine List.sum_eq_zero_iff.2 fun y hy => ?_
          rcases List.mem_map.1 hy with ⟨t, ht, rfl⟩
          have htT := List.mem_range.1 ht
          have hno : ¬ (p.1 ∈ q.1.scope ∧ occBefore F q.2 p.1 * T + t = u) := by
            rintro ⟨hm, heq⟩
            have hd : occBefore F q.2 p.1 = u / T := by
              have : (occBefore F q.2 p.1 * T + t) / T = occBefore F q.2 p.1 := by
                rw [Nat.mul_comm, Nat.mul_add_div hTpos, Nat.div_eq_of_lt htT, add_zero]
              rw [← this, heq]
            exact hcond ⟨hm, hd⟩
          simp [hno]
      rw [congrArg List.sum (List.map_congr_left hinner)]
      split_ifs with hu_ct
      · have hTpos : 0 < T := tbl.hT
        have hr_lt : u / T < varOcc F p.1 :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        obtain ⟨ei, hei, hv_ei, hocc_ei⟩ := exists_eq_of_lt_varOcc hr_lt
        have hq_mem : (F[ei], ei) ∈ F.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; simp [hei]
        rw [hsum_single _ ((list_nodup_zipIdx _)) (F[ei], ei) hq_mem]
        · simp [hv_ei, hocc_ei, Nat.mod_lt u hTpos]
        · intro q hq hne
          rcases list_mem_zipIdx hq with ⟨hqLen, hqGet⟩
          have hne2 : q.2 ≠ ei := fun h => hne (list_zipIdx_eq_of_snd_eq hq hq_mem h)
          by_cases hmq : p.1 ∈ q.1.scope
          · have hneq_occ : occBefore F q.2 p.1 ≠ u / T := by
              rw [← hocc_ei]
              rcases lt_or_gt_of_ne hne2 with hlt | hgt
              · exact (occBefore_strictMono hlt hei (by simpa [hqGet] using hmq)).ne
              · exact (occBefore_strictMono hgt (by omega) hv_ei).ne'
            simp [hneq_occ]
          · simp [hmq]
      · refine List.sum_eq_zero_iff.2 fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨q, _, rfl⟩
        simp
    rw [hzero_int, hcnt_amp, hcnt_ext]
    by_cases hct : u < varOcc F p.1 * T
    · simp only [hct, ↓reduceIte]; rw [A.deg_contact u hct]
    · simp only [hct, ↓reduceIte]; rw [A.deg_internal u (by omega) hu_lt]
  · -- Case 2: `x = eqVid T ei t w` (odd).
    rcases List.mem_flatMap.1 hxEq with ⟨p, hp, hx1⟩
    rcases List.mem_flatMap.1 hx1 with ⟨t, ht, hx2⟩
    rcases List.mem_map.1 hx2 with ⟨w, hw, rfl⟩
    have htT : t < T := List.mem_range.1 ht
    have hw_lt : w < gadgetNumVerts p.1.rel := List.mem_range.1 hw
    have hw72 : w < 72 := lt_of_lt_of_le hw_lt (gadgetNumVerts_le_72 _)
    -- 2a. `buildAmpEdges` contributes 0 (all endpoints even).
    have hzero_amp : (buildAmpEdges tbl F).countP
        (fun e => e.1 == eqVid T p.2 t w || e.2 == eqVid T p.2 t w) = 0 := by
      rw [List.countP_eq_zero]
      intro e he
      rcases List.mem_flatMap.1 he with ⟨q, _, h1⟩
      rcases List.mem_map.1 h1 with ⟨e0, _, rfl⟩
      simp only [Bool.or_eq_true, beq_iff_eq, ampVid_eq, eqVid_eq]; omega
    -- 2b. `buildEqIntEdges` gives `(gadgetInternalEdges p.1.rel).countP (e.1 == w || e.2 == w)`.
    have hcnt_int : (buildEqIntEdges T F).countP
        (fun e => e.1 == eqVid T p.2 t w || e.2 == eqVid T p.2 t w) =
        (gadgetInternalEdges p.1.rel).countP (fun e => e.1 == w || e.2 == w) := by
      rw [buildEqIntEdges_eq]
      rw [hcountP_flatMap, hsum_single _ (list_nodup_zipIdx _) p hp]
      · rw [hcountP_flatMap, hsum_single _ List.nodup_range t ht]
        · rw [List.countP_map]
          refine List.countP_congr fun e _ => ?_
          simp only [Function.comp_apply, Bool.or_eq_true, beq_iff_eq, eqVid_eq]; omega
        · intro t' ht' hne
          rw [List.countP_eq_zero]
          intro e he
          rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
          have ho := gadgetInternalEdges_ordered p.1.rel e0 he0
          have h72 : gadgetNumVerts p.1.rel ≤ 72 := gadgetNumVerts_le_72 _
          simp only [Bool.or_eq_true, beq_iff_eq, not_or]
          exact ⟨fun h => hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht') htT
            (by omega) hw72 h).2.1,
                 fun h => hne (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht') htT
            (by omega) hw72 h).2.1⟩
      · intro q hq hne
        rw [List.countP_eq_zero]
        intro e he
        rcases List.mem_flatMap.1 he with ⟨t', ht', h1⟩
        rcases List.mem_map.1 h1 with ⟨e0, he0, rfl⟩
        have hne2 : q.2 ≠ p.2 := fun h => hne (list_zipIdx_eq_of_snd_eq hq hp h)
        have ho := gadgetInternalEdges_ordered q.1.rel e0 he0
        have h72 : gadgetNumVerts q.1.rel ≤ 72 := gadgetNumVerts_le_72 _
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        exact ⟨fun h => hne2 (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht') htT
          (by omega) hw72 h).1,
               fun h => hne2 (heq_inj _ _ _ _ _ _ (List.mem_range.1 ht') htT
          (by omega) hw72 h).1⟩
    -- 2c. `buildEqExtEdges` contributes the number of ports `j : Fin 4` equal to `w`.
    have hcnt_ext : (buildEqExtEdges tbl F).countP
        (fun e => e.1 == eqVid T p.2 t w || e.2 == eqVid T p.2 t w) =
        (if w = gadgetPort p.1.rel 0 then 1 else 0) +
        (if w = gadgetPort p.1.rel 1 then 1 else 0) +
        (if w = gadgetPort p.1.rel 2 then 1 else 0) +
        (if w = gadgetPort p.1.rel 3 then 1 else 0) := by
      have hcopy : ∀ q ∈ F.zipIdx, ∀ t' ∈ List.range T,
          (buildEqExtEdgesCopy tbl.stride T F q.1 q.2 t').countP
            (fun e => e.1 == eqVid T p.2 t w || e.2 == eqVid T p.2 t w) =
          if q.2 = p.2 ∧ t' = t then
            (if w = gadgetPort q.1.rel 0 then 1 else 0) +
            (if w = gadgetPort q.1.rel 1 then 1 else 0) +
            (if w = gadgetPort q.1.rel 2 then 1 else 0) +
            (if w = gadgetPort q.1.rel 3 then 1 else 0)
          else 0 := by
        intro q hq t' ht'
        have ht'T := List.mem_range.1 ht'
        have hslot : ∀ j : Fin 4, ∀ a : ℕ,
            (ampVid tbl.stride a (occBefore F q.2 (q.1.scope.getD j.val 0) * T + t') ==
              eqVid T p.2 t w ||
             eqVid T q.2 t' (gadgetPort q.1.rel j) == eqVid T p.2 t w) =
            decide (q.2 = p.2 ∧ t' = t ∧ w = gadgetPort q.1.rel j) := by
          intro j a
          have heven : (ampVid tbl.stride a
              (occBefore F q.2 (q.1.scope.getD j.val 0) * T + t') == eqVid T p.2 t w) = false := by
            rw [beq_eq_false_iff_ne]; simp only [ampVid_eq, eqVid_eq]; omega
          rw [heven, Bool.false_or, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
          have hjp : gadgetPort q.1.rel j < 72 :=
            lt_of_lt_of_le (gadgetPort_lt q.1.rel j) (gadgetNumVerts_le_72 _)
          constructor
          · intro h
            obtain ⟨h1, h2, h3⟩ := heq_inj _ _ _ _ _ _ ht'T htT hjp hw72 h
            exact ⟨h1, h2, h3.symm⟩
          · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
        have hs0 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 0 0))
              (occBefore F q.2 (q.1.scope.getD 0 0) * T + t') == eqVid T p.2 t w ||
            eqVid T q.2 t' (gadgetPort q.1.rel 0) == eqVid T p.2 t w) =
            decide (q.2 = p.2 ∧ t' = t ∧ w = gadgetPort q.1.rel 0) := hslot 0 _
        have hs1 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 1 0))
              (occBefore F q.2 (q.1.scope.getD 1 0) * T + t') == eqVid T p.2 t w ||
            eqVid T q.2 t' (gadgetPort q.1.rel 1) == eqVid T p.2 t w) =
            decide (q.2 = p.2 ∧ t' = t ∧ w = gadgetPort q.1.rel 1) := hslot 1 _
        have hs2 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 2 0))
              (occBefore F q.2 (q.1.scope.getD 2 0) * T + t') == eqVid T p.2 t w ||
            eqVid T q.2 t' (gadgetPort q.1.rel 2) == eqVid T p.2 t w) =
            decide (q.2 = p.2 ∧ t' = t ∧ w = gadgetPort q.1.rel 2) := hslot 2 _
        have hs3 : (ampVid tbl.stride (F.distinctVars.idxOf (q.1.scope.getD 3 0))
              (occBefore F q.2 (q.1.scope.getD 3 0) * T + t') == eqVid T p.2 t w ||
            eqVid T q.2 t' (gadgetPort q.1.rel 3) == eqVid T p.2 t w) =
            decide (q.2 = p.2 ∧ t' = t ∧ w = gadgetPort q.1.rel 3) := hslot 3 _
        rw [buildEqExtEdgesCopy_eq]
        dsimp only
        simp only [List.countP_cons, List.countP_nil]
        rw [hs0, hs1, hs2, hs3]
        simp only [decide_eq_true_eq]
        by_cases hqt : q.2 = p.2 ∧ t' = t
        · simp only [hqt, true_and, ↓reduceIte]; omega
        · have hno : ∀ j, ¬ (q.2 = p.2 ∧ t' = t ∧ w = gadgetPort q.1.rel j) := fun j h =>
            hqt ⟨h.1, h.2.1⟩
          simp [hqt, hno]
      rw [buildEqExtEdges_eq]
      rw [hcountP_flatMap, hsum_single _ (list_nodup_zipIdx _) p hp]
      · rw [hcountP_flatMap, hsum_single _ List.nodup_range t ht]
        · rw [hcopy p hp t ht]; simp
        · intro t' ht' hne; rw [hcopy p hp t' ht']; simp [hne]
      · intro q hq hne
        have hne2 : q.2 ≠ p.2 := fun h => hne (list_zipIdx_eq_of_snd_eq hq hp h)
        rw [hcountP_flatMap]
        refine List.sum_eq_zero_iff.2 fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨t', ht', rfl⟩
        rw [hcopy q hq t' ht']; simp [hne2]
    rw [hzero_amp, hcnt_int, hcnt_ext, zero_add]
    have hdeg := gadget_degree_three p.1.rel ⟨w, hw_lt⟩
    dsimp only at hdeg
    omega


end Papers.arxiv_2602_14915

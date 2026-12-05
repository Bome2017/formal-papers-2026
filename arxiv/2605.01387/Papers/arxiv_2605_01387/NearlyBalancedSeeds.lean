module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.ReducedCentralizer

/-!
# Sharp Nearly Balanced Seed Bricks for the `(4, 5)`-Sector

Constructs explicit unimodular integer realizations and right-inverse certificates for the four
sharp seed bricks `(4, 4, 5; 2)`, `(4, 6, 5; 3)`, `E_{4, 5} = (4, 7, 5; 3)`, and `(4, 9, 5; 4)`
of `arXiv:2605.01387v4` (`Stack_simplified.tex`, Section 5, lines 1812--2075), establishing their
realizability over every field `K`, and derives the remaining three residue representatives
`(4, 5, 5; 3)`, `(4, 8, 5; 4)`, and `(4, 10, 5; 5)` by one-dimensional middle extension.
-/

public section

namespace Papers.arxiv_2605_01387

open _root_.Matrix

/-! ### 1. Row-Combination Verifier for Reduced-Centralizer Certificates -/

section CertificateVerifier

private def matOfRows {m n : ℕ} (rows : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (rows.getD i.1 []).getD j.1 0

private def matOfRowFn {m n : ℕ} (rowFn : ℕ → List ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (rowFn i.1).getD j.1 0

private def addScaledList (c : ℤ) (xs acc : List ℤ) : List ℤ :=
  if c == 0 then acc else List.zipWith (fun x a ↦ c * x + a) xs acc

private lemma addScaledList_length (c : ℤ) (xs acc : List ℤ) (h : xs.length = acc.length) :
    (addScaledList c xs acc).length = acc.length := by
  unfold addScaledList; split_ifs; · rfl
  · simp [h]

private lemma addScaledList_getD (c : ℤ) (xs acc : List ℤ) (h : xs.length = acc.length)
    (j : ℕ) (hj : j < acc.length) :
    (addScaledList c xs acc).getD j 0 = c * xs.getD j 0 + acc.getD j 0 := by
  unfold addScaledList; split_ifs with hc
  · simp [beq_iff_eq.mp hc]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem (h.symm ▸ hj), List.getElem?_eq_getElem hj]

private lemma foldl_addScaledList {α : Type*} (rowFn : ℕ → List ℤ) (m N : ℕ)
    (hrows : ∀ k < N, (rowFn k).length = m) (f : α → ℤ) (idx : α → ℕ)
    (hidx : ∀ x, idx x < N) :
    ∀ (l : List α) (acc : List ℤ), acc.length = m →
      (l.foldl (fun a x ↦ addScaledList (f x) (rowFn (idx x)) a) acc).length = m ∧
      ∀ j : Fin m,
        (l.foldl (fun a x ↦ addScaledList (f x) (rowFn (idx x)) a) acc).getD j.1 0 =
          acc.getD j.1 0 + (l.map fun x ↦ f x * (rowFn (idx x)).getD j.1 0).sum
  | [], acc, hlen => ⟨hlen, fun _ ↦ by simp⟩
  | x :: xs, acc, hlen => by
    have hxlen : (rowFn (idx x)).length = acc.length := by rw [hrows _ (hidx x), hlen]
    have hacc' : (addScaledList (f x) (rowFn (idx x)) acc).length = m := by
      rw [addScaledList_length _ _ _ hxlen, hlen]
    obtain ⟨hL, hG⟩ := foldl_addScaledList rowFn m N hrows f idx hidx xs _ hacc'
    refine ⟨hL, fun j ↦ ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hG j, addScaledList_getD _ _ _ hxlen j.1 (hlen.symm ▸ j.2)]; ring

private def decodePsiRows {a c d m : ℕ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (ids : List ℕ) : Fin m → Fin d × Fin c × Fin a := fun r ↦
  let idx := ids.getD r.1 0
  (⟨(idx / (c * a)) % d, Nat.mod_lt _ hd⟩,
   ⟨(idx % (c * a)) / a,
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos ha hc))⟩,
   ⟨idx % a, Nat.mod_lt _ ha⟩)

private def computePsiRow (a b c d m : ℕ) (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (rowFn : ℕ → List ℤ)
    (k : Fin d) (i : Fin c) (j₀ : Fin a) : List ℤ :=
  let acc1 := (List.finRange b).foldl (fun acc pRow ↦
    addScaledList (-B k i pRow) (rowFn (pRow.1 * a + j₀.1)) acc) (List.replicate m 0)
  (List.finRange b).foldl (fun acc sCol ↦
    addScaledList (A k sCol j₀) (rowFn (b * a + i.1 * b + sCol.1)) acc) acc1

private def basisRow (m r : ℕ) : List ℤ :=
  (List.range m).map fun j ↦ if r == j then 1 else 0

private def checkPsiRange (a b c d m : ℕ) (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (psiRows : Fin m → Fin d × Fin c × Fin a)
    (rowFn : ℕ → List ℤ) (lo hi : ℕ) : Bool :=
  (List.finRange m).all fun r ↦
    if lo ≤ r.1 && r.1 < hi then
      let (k, i, j₀) := psiRows r
      computePsiRow a b c d m A B rowFn k i j₀ == basisRow m r.1
    else true

private lemma rowLen_of_check {N m : ℕ} (rowFn : ℕ → List ℤ)
    (h : ((List.range N).all fun k ↦ (rowFn k).length == m) = true) :
    ∀ k < N, (rowFn k).length = m := by
  simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at h; exact h

private lemma domEquiv_eq (a b c : ℕ) :
    reducedCentralizerDomEquiv a b c =
      (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv := rfl

private lemma domEquiv_inl_val {a b c : ℕ} (pRow : Fin b) (pCol : Fin a) :
    (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))).1 = pRow.1 * a + pCol.1 := by
  rw [domEquiv_eq]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk]; ring

private lemma domEquiv_inr_val {a b c : ℕ} (sRow : Fin c) (sCol : Fin b) :
    (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 = b * a + sRow.1 * b + sCol.1 := by
  rw [domEquiv_eq]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.val_natAdd, finProdFinEquiv, Equiv.coe_fn_mk]; ring

private lemma intSub_eq {a b c d m : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (psiRows : Fin m → Fin d × Fin c × Fin a)
    (r : Fin m) (col : Fin (b * a + c * b)) :
    intReducedCentralizerSubmatrix A B psiRows r col =
      let (k, i, j) := psiRows r
      if h : col.1 < b * a then
        have ha : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
        let p := natDivModAux a col.1
        let pRow : Fin b := ⟨p.1, by
          dsimp only [p]; rw [natDivModAux_eq ha col.1]; exact (Nat.div_lt_iff_lt_mul ha).mpr h⟩
        if p.2 = j.1 then -B k i pRow else 0
      else
        let q := col.1 - b * a
        have hq : q < c * b := by omega
        have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
        let p := natDivModAux b q
        let sCol : Fin b := ⟨p.2, by
          dsimp only [p]; rw [natDivModAux_eq hb q]; exact Nat.mod_lt q hb⟩
        if p.1 = i.1 then A k sCol j else 0 := rfl

private lemma intSub_inl {a b c d m : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (psiRows : Fin m → Fin d × Fin c × Fin a)
    (r : Fin m) (pRow : Fin b) (pCol : Fin a) :
    intReducedCentralizerSubmatrix A B psiRows r
        (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))) =
      if pCol = (psiRows r).2.2 then -B (psiRows r).1 (psiRows r).2.1 pRow else 0 := by
  have ha : 0 < a := Nat.zero_lt_of_lt pCol.2
  have hlt : (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))).1 < b * a :=
    (finProdFinEquiv (pRow, pCol)).isLt
  have hp : natDivModAux a (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))).1 =
      (pRow.1, pCol.1) := by
    rw [natDivModAux_eq ha, domEquiv_inl_val, mul_comm pRow.1 a, Nat.mul_add_div ha,
      Nat.div_eq_of_lt pCol.2, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt pCol.2]
  rw [intSub_eq]; simp only [dite_eq_left hlt]
  rw [show (⟨(natDivModAux a _).1, _⟩ : Fin b) = pRow from Fin.ext (by dsimp; rw [hp])]
  simp [hp, Fin.ext_iff]

private lemma intSub_inr {a b c d m : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (psiRows : Fin m → Fin d × Fin c × Fin a)
    (r : Fin m) (sRow : Fin c) (sCol : Fin b) :
    intReducedCentralizerSubmatrix A B psiRows r
        (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))) =
      if sRow = (psiRows r).2.1 then A (psiRows r).1 sCol (psiRows r).2.2 else 0 := by
  have hb : 0 < b := Nat.zero_lt_of_lt sCol.2
  have hval : (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 =
      b * a + (b * sRow.1 + sCol.1) := by rw [domEquiv_inr_val]; ring
  have hnot : ¬ (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 < b * a := by omega
  have hp : natDivModAux b ((reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 - b * a) =
      (sRow.1, sCol.1) := by
    rw [natDivModAux_eq hb, show _ - b * a = b * sRow.1 + sCol.1 by omega, Nat.mul_add_div hb,
      Nat.div_eq_of_lt sCol.2, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt sCol.2]
  rw [intSub_eq]; simp only [dite_eq_right hnot]
  rw [show (⟨(natDivModAux b _).2, _⟩ : Fin b) = sCol from Fin.ext (by dsimp; rw [hp])]
  simp [hp, Fin.ext_iff]

private lemma row_eq_of_checkPsiRange {a b c d m : ℕ}
    (A : Fin d → Matrix (Fin b) (Fin a) ℤ) (B : Fin d → Matrix (Fin c) (Fin b) ℤ)
    (psiRows : Fin m → Fin d × Fin c × Fin a) (rowFn : ℕ → List ℤ) {lo hi : ℕ}
    (h : checkPsiRange a b c d m A B psiRows rowFn lo hi = true)
    (r : Fin m) (hlo : lo ≤ r.1) (hhi : r.1 < hi) :
    computePsiRow a b c d m A B rowFn (psiRows r).1 (psiRows r).2.1 (psiRows r).2.2 =
      basisRow m r.1 := by
  simp only [checkPsiRange, List.all_eq_true] at h
  simpa [hlo, hhi] using h r (List.mem_finRange r)

private theorem psiCert_of_row_eq {a b c d m : ℕ}
    (A : Fin d → Matrix (Fin b) (Fin a) ℤ) (B : Fin d → Matrix (Fin c) (Fin b) ℤ)
    (psiRows : Fin m → Fin d × Fin c × Fin a) (rowFn : ℕ → List ℤ)
    (hrowlen : ((List.range (b * a + c * b)).all fun k ↦ (rowFn k).length == m) = true)
    (hcheck : ∀ r : Fin m,
      computePsiRow a b c d m A B rowFn (psiRows r).1 (psiRows r).2.1 (psiRows r).2.2 =
        basisRow m r.1) :
    intReducedCentralizerSubmatrix A B psiRows *
        (matOfRowFn (m := b * a + c * b) (n := m) rowFn) =
      (1 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  let R : Matrix (Fin (b * a + c * b)) (Fin m) ℤ := matOfRowFn rowFn
  have hlen := rowLen_of_check rowFn hrowlen
  ext r j; rcases hrow : psiRows r with ⟨k, i, j₀⟩
  have hr_eq : computePsiRow a b c d m A B rowFn k i j₀ = basisRow m r.1 := by
    simpa [hrow] using hcheck r
  have h1 := foldl_addScaledList rowFn m (b * a + c * b) hlen (fun pRow : Fin b ↦ -B k i pRow)
    (fun pRow : Fin b ↦ pRow.1 * a + j₀.1)
    (fun pRow ↦ by
      rw [← domEquiv_inl_val (c := c) pRow j₀]
      exact (reducedCentralizerDomEquiv a b c (.inl (pRow, j₀))).2)
    (List.finRange b) (List.replicate m 0) (List.length_replicate)
  have h2 := foldl_addScaledList rowFn m (b * a + c * b) hlen (fun sCol : Fin b ↦ A k sCol j₀)
    (fun sCol : Fin b ↦ b * a + i.1 * b + sCol.1)
    (fun sCol ↦ by
      rw [← domEquiv_inr_val (a := a) i sCol]
      exact (reducedCentralizerDomEquiv a b c (.inr (i, sCol))).2)
    (List.finRange b) _ h1.1
  have hcomp : (computePsiRow a b c d m A B rowFn k i j₀).getD j.1 0 =
      (∑ pRow : Fin b,
        (-B k i pRow) * R (reducedCentralizerDomEquiv a b c (.inl (pRow, j₀))) j) +
      (∑ sCol : Fin b,
        (A k sCol j₀) * R (reducedCentralizerDomEquiv a b c (.inr (i, sCol))) j) := by
    dsimp only [computePsiRow]; rw [h2.2 j, h1.2 j]
    have hrep : (List.replicate m (0 : ℤ)).getD j.1 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, j.2]
    rw [hrep, zero_add, Fin.sum_univ_def, Fin.sum_univ_def]
    congr 1 <;> refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
    · simp [R, matOfRowFn, domEquiv_inl_val]
    · simp [R, matOfRowFn, domEquiv_inr_val]
  have hmul : (intReducedCentralizerSubmatrix A B psiRows * R) r j =
      (computePsiRow a b c d m A B rowFn k i j₀).getD j.1 0 := by
    rw [hcomp, Matrix.mul_apply, ← Equiv.sum_comp (reducedCentralizerDomEquiv a b c),
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · exact Finset.sum_congr rfl fun pRow _ ↦ by simp [intSub_inl, hrow]
    · rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [intSub_inr, hrow, hx]) (by simp)]
      exact Finset.sum_congr rfl fun sCol _ ↦ by simp [intSub_inr, hrow]
  change (intReducedCentralizerSubmatrix A B psiRows * R) r j = _
  rw [hmul, hr_eq]
  simp only [basisRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
    Option.map_some, Option.getD_some, one_smul, Matrix.one_apply, beq_iff_eq, Fin.ext_iff]

end CertificateVerifier

/-! ### 2. The `(4, 4, 5; 2)` seed brick `T_{4,4,5;2}` -/

section BrickT4452

/-- Lower `(1, 0)` integer generator blocks `A_m` for `T_{4,4,5;2}` (`(4, 4, 5; 2)`). -/
def seedT4452A : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => matOfRows [[1,0,0,0],[0,0,0,1],[0,1,0,0],[0,-1,0,0]]
  | 1 => matOfRows [[0,0,0,0],[0,1,0,0],[1,0,0,0],[0,0,0,1]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `T_{4,4,5;2}` (`(4, 4, 5; 2)`). -/
def seedT4452B : Fin 2 → Matrix (Fin 5) (Fin 4) ℤ
  | 0 => matOfRows [[1,0,0,0],[0,0,1,0],[0,0,0,1],[0,1,0,0],[0,-1,0,0]]
  | 1 => matOfRows [[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
private def seedT4452Coord : Fin 2 → Fin 4 × Fin 4
  | 0 => (0,0) | 1 => (1,1)
private def seedT4452WPairs : Fin 4 → Fin 2 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (1,0) | 3 => (1,3)
private def seedT4452ZTriples : Fin 5 → Fin 2 × Fin 2 × Fin 4
  | 0 => (0,0,0) | 1 => (0,1,0) | 2 => (0,1,3) | 3 => (1,1,0) | 4 => (1,1,3)
private def seedT4452RZ : Matrix (Fin 5) (Fin 5) ℤ :=
  matOfRows [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]
private def seedT4452PsiRowIds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39]
private def seedT4452PsiRows : Fin 34 → Fin 2 × Fin 5 × Fin 4 :=
  decodePsiRows (a := 4) (c := 5) (d := 2) (by decide) (by decide) (by decide)
    seedT4452PsiRowIds
private def seedT4452RPsi0 : List (List ℤ) :=
  [[0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,-1,0,1,0,0,0,0,-1,0,0,0,0], [0,-1,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
   0,0,0,0], [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,1,0,0,0,0,-1,0], [0,0,0,0,0,
   0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0], [0,-1,0,0,0,0,0,-1,0,0,0,1,0,1,0,0,0,0,0,1,0,-1,0,1,0,0,-1,0,-1,0,1,0,0,-1],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0], [0,0,0,0,0,0,-1,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,
   0,-1,0,1,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,
   0,-1,0,1], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0], [0,0,0,0,0,
   0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1], [1,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,-1,0,1,0,
   0,0,0,-1,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def seedT4452RPsi1 : List (List ℤ) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,0,0,1,0,0,-1,0,0,0,1,0,1,0,0,0,0,0,1,0,
   -1,0,1,0,0,-1,0,-1,0,1,0,0,-1], [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,1,0,0,0,0,0,
   0,0,0,0,0], [0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,0,0,1,0,0,0,0,-1,0,0,0,0], [0,0,0,
   -1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,1,0,0,-1,0,
   0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,1], [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,-1], [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,1,0,
   0,1,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,1,0,0,0,0,-1,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,0,0,0,0,0,-1,0,0,0,1,0,1,0,0,0,0,0,1,0,-1,0,1,0,0,-1,0,0,0,
   1,0,0,-1], [0,-1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,1,0,0,0,0,0,0,1,0,0,0], [0,0,0,0,
   0,0,0,0,0,-1,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,1,0,-1,0,0,0,0,1,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,
   0,1,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def seedT4452RPsiRow (idx : ℕ) : List ℤ :=
  match idx / 18 with
  | 0 => seedT4452RPsi0.getD (idx % 18) []
  | 1 => seedT4452RPsi1.getD (idx % 18) []
  | _ => []
private theorem seedT4452_comm :
    ∀ i j, seedT4452B i * seedT4452A j = seedT4452B j * seedT4452A i := by decide
private theorem seedT4452_coord :
    intCoordMatrix seedT4452A seedT4452Coord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedT4452_W :
    intWSpanMatrix seedT4452A seedT4452WPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedT4452_Z :
    intZSpanMatrix seedT4452A seedT4452B seedT4452ZTriples * seedT4452RZ =
      (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem seedT4452_Psi_0 :
    checkPsiRange 4 4 5 2 34 seedT4452A seedT4452B seedT4452PsiRows
      seedT4452RPsiRow 0 34 = true := by decide
private theorem seedT4452_Psi :
    intReducedCentralizerSubmatrix seedT4452A seedT4452B seedT4452PsiRows *
      matOfRowFn seedT4452RPsiRow = (1 : ℤ) • (1 : Matrix (Fin 34) (Fin 34) ℤ) := by
  refine psiCert_of_row_eq seedT4452A seedT4452B seedT4452PsiRows seedT4452RPsiRow
    (by decide) (fun r ↦ ?_)
  exact row_eq_of_checkPsiRange _ _ _ _ seedT4452_Psi_0 r (by omega) r.2
/-- Realizability of the sharp brick `T_{4,4,5;2} = (4, 4, 5; 2)` over every field `K`. -/
theorem isRealizableParamType_4_4_5_2 (K : Type*) [Field K] :
    IsRealizableParamType K 4 4 5 2 :=
  isRealizableParamType_of_int_certificate (a := 4) (b := 4) (c := 5) (d := 2)
    (by decide) (by decide) (by decide) seedT4452A seedT4452B seedT4452_comm
    seedT4452Coord 1 1 seedT4452_coord seedT4452WPairs 1 1 seedT4452_W
    seedT4452ZTriples seedT4452RZ 1 seedT4452_Z
    seedT4452PsiRows (matOfRowFn seedT4452RPsiRow) 1 seedT4452_Psi
    (by simp) (by simp) (by simp) (by simp)

end BrickT4452

/-! ### 3. The `(4, 6, 5; 3)` seed brick `T_{4,6,5;3}` -/

section BrickT4653

/-- Lower `(1, 0)` integer generator blocks `A_m` for `T_{4,6,5;3}` (`(4, 6, 5; 3)`). -/
def seedT4653A : Fin 3 → Matrix (Fin 6) (Fin 4) ℤ
  | 0 => matOfRows [[1,0,0,0],[0,0,-1,0],[0,0,0,0],[0,0,0,0],[0,1,0,0],[0,0,0,0]]
  | 1 => matOfRows [[0,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0],[1,0,0,-1],[0,0,1,0]]
  | 2 => matOfRows [[0,1,0,0],[0,0,0,0],[0,0,1,0],[0,0,0,1],[0,0,0,0],[1,0,0,0]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `T_{4,6,5;3}` (`(4, 6, 5; 3)`). -/
def seedT4653B : Fin 3 → Matrix (Fin 5) (Fin 6) ℤ
  | 0 => matOfRows [[0,-1,0,0,0,0],[0,0,0,0,0,-1],[0,1,0,0,0,-1],[1,0,0,0,0,0],[0,-1,0,0,0,0]]
  | 1 => matOfRows [[0,0,0,0,-1,0],[0,1,1,0,0,0],[0,1,0,0,1,0],[0,0,0,-1,0,1],[0,0,0,0,-1,0]]
  | 2 => matOfRows [[0,0,0,0,0,0],[-1,0,-1,0,0,1],[-1,0,0,-1,0,0],[0,0,0,0,1,0],[0,0,-1,0,0,0]]
private def seedT4653Coord : Fin 3 → Fin 6 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (2,2)
private def seedT4653WPairs : Fin 6 → Fin 3 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (2,2) | 3 => (2,3) | 4 => (0,1) | 5 => (2,0)
private def seedT4653ZTriples : Fin 5 → Fin 3 × Fin 3 × Fin 4
  | 0 => (0,0,0) | 1 => (1,2,2) | 2 => (2,2,3) | 3 => (2,2,2) | 4 => (0,0,2)
private def seedT4653RZ : Matrix (Fin 5) (Fin 5) ℤ :=
  matOfRows [[0,0,0,1,0],[1,1,0,0,-1],[-1,0,-1,0,0],[1,0,0,0,-1],[1,0,0,0,0]]
private def seedT4653PsiRowIds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,
   38,40,42,43,44,45,46,47,48,49,50,51,52,54,55,58,59]
private def seedT4653PsiRows : Fin 51 → Fin 3 × Fin 5 × Fin 4 :=
  decodePsiRows (a := 4) (c := 5) (d := 3) (by decide) (by decide) (by decide)
    seedT4653PsiRowIds
private def seedT4653RPsi0 : List (List ℤ) :=
  [[0,1,-1,1,-1,0,1,0,0,1,-1,0,1,0,0,0,0,-1,0,-1,-1,1,0,1,0,0,0,-1,-1,1,-1,0,0,0,0,1,0,0,0,1,0,0,
   1,0,0,0,0,0,0,0,0], [0,1,-2,2,-2,1,2,0,0,1,-2,0,1,0,0,0,0,0,1,-2,-1,2,-1,2,1,0,1,-2,-1,2,-1,0,
   0,0,0,1,0,0,-1,2,0,0,1,0,0,0,0,0,0,1,0], [0,-2,1,-1,1,0,-1,0,-1,-2,1,0,0,-1,0,0,0,0,1,1,0,-1,
   0,-1,0,0,1,1,0,-1,0,-1,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   -1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,-1,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,1,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,
   0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0], [0,1,0,0,0,-1,0,0,0,
   1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,
   1,-1,1,0,-1,0,0,-1,1,0,-1,0,0,0,0,0,0,1,0,-1,0,-1,0,0,0,1,0,-1,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,
   0,0,0,0,0,0], [0,-1,1,0,1,0,-1,0,-1,-1,1,0,0,0,0,0,0,0,1,1,0,0,0,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,
   0,0,-1,0,0,0,1,0,0,0,0,0,0,0]]
private def seedT4653RPsi1 : List (List ℤ) :=
  [[0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
   -1,0,0,0,0], [0,1,-2,2,-2,1,2,1,0,1,-2,0,2,0,0,0,0,0,1,-2,-1,2,-1,2,1,0,1,-2,-1,2,-1,0,0,1,0,
   1,0,0,-1,2,0,0,1,0,0,0,0,0,0,1,0], [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,-1,
   1,-1,1,1,0,0,0,-1,0,1,0,0,0,0,0,1,-1,-1,1,-1,1,1,0,1,-1,-1,1,-1,0,0,0,0,1,0,0,-1,1,0,0,1,0,0,
   0,0,0,0,1,0], [0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0], [0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
   1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
   0]]
private def seedT4653RPsi2 : List (List ℤ) :=
  [[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0], [0,0,1,-1,2,-1,-1,0,0,0,1,0,-1,0,0,0,0,0,-1,1,1,-1,1,-1,-1,0,-1,1,1,
   -1,1,0,0,0,0,-1,0,0,1,-1,0,0,-1,0,0,0,0,0,0,-1,0], [0,0,1,0,0,0,-1,0,0,0,1,0,0,0,0,0,1,0,0,1,
   0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,2,0,1,-1,0,1,0,1,2,0,0,0,1,
   0,0,1,0,-1,0,0,1,0,1,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,1,1,0,0,-1,0,0,0,0,0,-1,0], [0,-1,0,0,0,1,
   0,1,0,-1,0,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
   [0,-1,0,-1,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,1,0], [0,0,1,-2,1,-1,-1,0,1,0,1,0,-1,0,0,0,0,0,-2,1,1,-2,1,-1,-1,0,-2,1,
   1,-2,1,0,0,0,0,-1,0,0,1,-1,0,0,-1,0,0,0,0,0,0,-1,0], [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,
   1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,1,-2,1,-1,0,1,0,1,2,-2,0,
   0,1,0,0,0,0,0,-2,0,1,0,1,0,0,-1,-2,0,1,0,1,-1,0,0,0,0,0,0,1,0,0,0,-1,1,0,1,0,0,0,0], [0,-1,2,
   -2,2,-1,-2,-1,0,-1,2,0,-2,0,1,0,0,0,-1,2,1,-2,1,-2,-1,0,-1,2,1,-2,1,0,0,-1,0,-1,0,0,1,-2,0,0,
   -1,0,0,1,0,0,0,-1,0], [0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,-1,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,
   0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def seedT4653RPsi3 : List (List ℤ) :=
  [[0,1,-1,1,-1,0,1,0,0,1,-1,1,1,0,0,0,0,-1,0,-1,-1,1,0,1,0,0,0,-1,-1,1,-1,0,0,0,0,1,0,0,0,1,0,0,
   1,0,0,0,0,0,0,0,0], [0,2,-1,1,-1,0,1,0,1,2,-1,0,0,0,0,0,0,0,-1,-1,0,1,0,1,0,0,-1,-1,0,1,0,1,0,
   0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0], [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,
   0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0], [0,1,-2,2,-2,1,2,0,0,1,-2,0,2,
   0,0,0,0,0,1,-2,-1,2,-1,2,1,0,1,-2,-1,2,-1,0,0,0,0,1,0,0,-1,2,0,0,1,0,0,0,0,0,0,1,0], [0,-1,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
   0], [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,
   1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def seedT4653RPsiRow (idx : ℕ) : List ℤ :=
  match idx / 14 with
  | 0 => seedT4653RPsi0.getD (idx % 14) []
  | 1 => seedT4653RPsi1.getD (idx % 14) []
  | 2 => seedT4653RPsi2.getD (idx % 14) []
  | 3 => seedT4653RPsi3.getD (idx % 14) []
  | _ => []
private theorem seedT4653_comm :
    ∀ i j, seedT4653B i * seedT4653A j = seedT4653B j * seedT4653A i := by decide
private theorem seedT4653_coord :
    intCoordMatrix seedT4653A seedT4653Coord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedT4653_W :
    intWSpanMatrix seedT4653A seedT4653WPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedT4653_Z :
    intZSpanMatrix seedT4653A seedT4653B seedT4653ZTriples * seedT4653RZ =
      (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem seedT4653_Psi_0 :
    checkPsiRange 4 6 5 3 51 seedT4653A seedT4653B seedT4653PsiRows
      seedT4653RPsiRow 0 26 = true := by decide
private theorem seedT4653_Psi_1 :
    checkPsiRange 4 6 5 3 51 seedT4653A seedT4653B seedT4653PsiRows
      seedT4653RPsiRow 26 51 = true := by decide
private theorem seedT4653_Psi :
    intReducedCentralizerSubmatrix seedT4653A seedT4653B seedT4653PsiRows *
      matOfRowFn seedT4653RPsiRow = (1 : ℤ) • (1 : Matrix (Fin 51) (Fin 51) ℤ) := by
  refine psiCert_of_row_eq seedT4653A seedT4653B seedT4653PsiRows seedT4653RPsiRow
    (by decide) (fun r ↦ ?_)
  by_cases h0 : r.1 < 26
  · exact row_eq_of_checkPsiRange _ _ _ _ seedT4653_Psi_0 r (by omega) h0
  exact row_eq_of_checkPsiRange _ _ _ _ seedT4653_Psi_1 r (by omega) r.2
/-- Realizability of the sharp brick `T_{4,6,5;3} = (4, 6, 5; 3)` over every field `K`. -/
theorem isRealizableParamType_4_6_5_3 (K : Type*) [Field K] :
    IsRealizableParamType K 4 6 5 3 :=
  isRealizableParamType_of_int_certificate (a := 4) (b := 6) (c := 5) (d := 3)
    (by decide) (by decide) (by decide) seedT4653A seedT4653B seedT4653_comm
    seedT4653Coord 1 1 seedT4653_coord seedT4653WPairs 1 1 seedT4653_W
    seedT4653ZTriples seedT4653RZ 1 seedT4653_Z
    seedT4653PsiRows (matOfRowFn seedT4653RPsiRow) 1 seedT4653_Psi
    (by simp) (by simp) (by simp) (by simp)

end BrickT4653

/-! ### 4. The primitive equality brick `E_{4,5} = (4, 7, 5; 3)` -/

section BrickE45

/-- Lower `(1, 0)` integer generator blocks `A_m` for `E_{4,5}` (`(4, 7, 5; 3)`). -/
def seedE45A : Fin 3 → Matrix (Fin 7) (Fin 4) ℤ
  | 0 => matOfRows [[1,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,1]]
  | 1 => matOfRows [[0,0,0,-1],[0,1,0,0],[0,0,0,1],[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]
  | 2 => matOfRows [[0,0,0,0],[0,0,0,0],[0,0,1,1],[0,0,0,0],[-1,0,0,0],[0,0,0,0],[0,1,0,0]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `E_{4,5}` (`(4, 7, 5; 3)`). -/
def seedE45B : Fin 3 → Matrix (Fin 5) (Fin 7) ℤ
  | 0 => matOfRows
      [[0,0,0,0,0,1,0], [0,-1,0,0,1,-1,0], [1,1,0,0,-1,0,1], [0,-1,0,0,0,-1,1], [1,0,0,0,0,0,0]]
  | 1 => matOfRows
      [[1,0,1,0,0,0,0], [-1,-1,-1,0,-1,0,0], [0,0,0,-1,1,-1,-1], [-1,1,-1,0,-1,1,0], [0,0,0,1,0,
       0,-1]]
  | 2 => matOfRows
      [[0,0,1,1,0,0,0], [-1,0,-2,-1,0,1,0], [1,-1,1,0,1,-1,0], [0,0,-1,-1,1,1,0], [0,-1,0,0,0,0,
       0]]
private def seedE45Coord : Fin 3 → Fin 7 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (2,2)
private def seedE45WPairs : Fin 7 → Fin 3 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (2,2) | 3 => (1,2) | 4 => (0,1) | 5 => (1,0) | 6 => (2,1)
private def seedE45ZTriples : Fin 5 → Fin 3 × Fin 3 × Fin 4
  | 0 => (0,0,0) | 1 => (0,0,1) | 2 => (0,0,3) | 3 => (0,1,0) | 4 => (0,1,1)
private def seedE45RZ : Matrix (Fin 5) (Fin 5) ℤ :=
  matOfRows [[0,0,0,0,1],[1,2,1,-1,-1],[1,1,1,0,-1],[1,0,0,0,0],[0,1,1,-1,-1]]
private def seedE45PsiRowIds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,
   34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
private def seedE45PsiRows : Fin 60 → Fin 3 × Fin 5 × Fin 4 :=
  decodePsiRows (a := 4) (c := 5) (d := 3) (by decide) (by decide) (by decide)
    seedE45PsiRowIds
private def seedE45RPsi0 : List (List ℤ) :=
  [[-1,0,0,0,0,-2,1,0,0,-1,1,-1,0,1,-1,0,-1,1,-1,2,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,
   0,1,-2,0,0,-1,-2,1,0,-1,1,0,0,0,1,-2,1,0], [2,0,0,0,-1,2,0,0,-1,2,-1,0,1,-2,1,0,1,-3,1,-2,0,0,
   0,2,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,-1,-1,2,0,-2,3,2,0,-2,3,-2,0,1,-2,-3,2,0,-1], [0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0], [1,0,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,-1,0,1,0,-1,1,1,0,-1,1,-1,0,0,-1,-1,1,0,0], [2,0,0,0,-1,2,0,0,-1,2,-1,0,1,
   -2,1,0,1,-2,1,-2,0,0,0,2,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,-1,-1,2,0,-2,3,2,0,-2,3,-2,0,1,
   -2,-2,2,0,-1], [-1,0,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,1,0,-1,0,1,-1,-1,0,1,-1,1,0,0,1,1,0,0,0], [0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,
   0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,-1,1], [1,1,0,1,0,3,-1,1,0,2,-1,1,0,-2,1,0,1,-2,1,-2,0,0,0,1,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,1,1,-1,0,-1,3,-1,0,0,2,-1,0,0,-2,0,0,0,-2,2,-1,0], [-2,0,1,-1,1,-2,2,-2,1,-2,2,
   -1,-1,2,-2,1,-1,3,-2,3,0,0,0,-2,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,0,1,0,2,-2,2,1,-2,-2,1,1,-2,
   2,-1,-1,2,3,-3,1,0], [0,0,-1,0,-1,1,-1,0,0,1,-1,0,0,-1,1,0,0,-1,2,-1,0,0,0,0,0,0,0,-1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,1,-1,1,0,1,0,1,0,0,0,-1,0,0,-1,-1,1,-1,1], [-1,0,-1,0,-1,0,-1,0,0,0,-1,0,
   0,0,1,0,0,0,1,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,1,-1,0,
   0,0,0], [-1,-2,0,-1,0,-3,0,0,0,-2,0,0,0,2,0,-1,-1,2,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,-1,-2,1,0,1,-3,0,0,0,-2,0,0,0,2,1,0,0,2,-1,0,1]]
private def seedE45RPsi1 : List (List ℤ) :=
  [[2,0,-2,2,-1,2,-2,2,-1,2,-2,1,1,-2,2,-1,1,-3,2,-3,0,0,0,2,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,0,
   -2,0,-2,2,-2,-2,3,2,-1,-2,3,-2,1,2,-3,-3,3,0,-1], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,-1,1,0,0,0,0,0,0,1,0,0,0,1,-1], [1,0,0,0,0,
   1,0,0,0,1,0,0,0,-1,0,0,0,-1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,1,0,
   0,0,-1,0,0,0,-1,1,0,0], [1,0,-1,0,-1,1,-2,0,-1,1,-2,0,1,-1,2,0,1,-1,2,-1,0,0,0,1,0,0,0,-1,0,0,
   0,-1,0,0,0,1,0,0,0,1,0,0,0,-1,1,0,-1,2,1,0,-1,2,-1,0,1,-1,-1,1,-1,0], [0,0,0,1,0,-1,0,1,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,-1,0,-1,-1,0,0,-1,0,0,0,
   0,0,0,0,0], [0,0,-1,0,0,0,-2,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,-1,0,0,0,-2,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,0,0,0,0,-1,1], [-1,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,-1,0,0,1,
   -1,0,0,0,1,0,0,0,0], [0,0,0,0,0,0,1,-1,0,0,1,-1,0,0,-1,1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,1,-1], [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,
   -1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,
   0,0,-1,1,0,0,1,-1,0,0,1,-1], [1,0,-2,0,-1,2,-3,0,-1,2,-2,0,0,-2,2,0,1,-2,2,-2,0,0,0,1,0,0,0,
   -1,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,1,-2,2,0,0,1,2,0,0,1,-2,0,1,-1,-2,2,-1,0], [-1,-1,1,0,1,-2,2,
   0,1,-2,2,0,-1,1,-2,0,-1,2,-2,1,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,-1,0,0,1,-2,0,1,-2,
   -2,0,1,-2,1,0,-1,1,2,-1,1,0]]
private def seedE45RPsi2 : List (List ℤ) :=
  [[0,0,-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,-1,1,0,-1,0,0,0,0,0,-1,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,-1,0,0,1,-1,0,0,0,1,0,
   0,0,0], [0,0,1,-1,0,0,2,-2,0,0,1,-1,0,0,-1,1,0,0,-1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,1,-1,1,0,2,-1,1,0,1,-1,1,0,-1,0,0,0,-1,1,-1], [0,0,-1,0,-1,1,-1,0,0,1,-1,0,0,-1,1,0,0,-1,1,
   -1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,1,1,0,0,0,-1,0,1,-1,-1,1,0,0], [0,0,
   -1,0,-1,1,-1,0,0,1,-1,0,0,-1,1,0,0,-1,1,-1,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,
   1,0,1,0,1,0,0,0,-1,0,0,-1,-1,1,-1,1], [0,1,0,0,0,0,1,-1,0,0,1,-1,0,0,-1,1,0,0,-1,1,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,1,-1], [0,1,0,1,0,1,0,1,0,
   1,0,0,0,-1,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,1,-1,0,-1,0,0,0,-1,
   -1,0,0,0,-1,0,0,0], [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,-1,1,0,0,-1,1,0,0,1,-1,0,0,1,-1], [0,0,-1,0,1,-1,-2,0,0,-1,-1,0,0,1,1,0,0,
   1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,-1,-1,1],
   [1,0,-1,0,0,2,-2,1,0,1,-1,1,0,-1,1,-1,0,-1,1,-1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   -1,2,-1,0,1,2,-1,0,1,-1,1,0,-1,-1,1,-1,1], [0,0,1,0,2,-2,2,0,0,-2,2,0,0,2,-2,0,0,2,-2,2,0,0,0,
   0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-2,0,0,-1,-2,0,0,0,2,0,-1,2,2,-2,1,-1], [0,0,2,0,1,
   -1,4,0,0,-1,3,0,0,1,-3,0,0,1,-3,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-1,0,-1,0,
   -1,0,0,0,1,0,0,1,1,-1,1,-1]]
private def seedE45RPsi3 : List (List ℤ) :=
  [[1,0,0,1,0,1,-1,2,0,1,-1,1,0,-1,1,-1,0,-1,1,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,
   -1,0,0,-2,-1,0,0,-1,-1,0,-1,1,0,-1,-1,1,-1,1], [-3,-1,1,-1,2,-4,2,-1,2,-4,3,0,-2,4,-3,0,-2,4,
   -3,3,0,0,0,-3,1,0,0,2,0,0,0,2,0,0,0,-2,0,0,0,-2,-1,1,1,2,-4,1,3,-4,-3,0,3,-4,4,0,-2,3,4,-3,1,
   1], [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
   -1,0,0,2,-2,0,0,2,-2,0,0,-1,1,0,0,-1,1], [1,0,-1,0,-1,1,0,0,0,2,0,-1,0,-2,0,0,0,-2,0,-1,0,0,0,
   1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,-1,1,1,1,-1,1,-2,0,1,-2,-2,1,1,-1], [-1,1,1,
   -1,0,-1,-1,0,0,0,-1,0,0,1,1,0,0,1,1,1,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,1,-1,0,1,
   -2,-1,0,1,-2,1,0,-1,2,1,-1,-2,2], [0,0,-1,0,-1,1,-2,0,0,1,-1,0,0,-1,1,0,0,-1,1,-1,0,0,0,0,0,0,
   0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,0,1,0,1,0,1,0,-1,0,0,-1,-1,1,-1,1], [0,0,1,0,0,0,-1,0,
   0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,1,-1,0,0,0,0,0,0,
   -1,0,0,0,-1,1], [0,-1,1,-1,0,0,2,-1,0,0,1,0,0,0,-1,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,-1,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1,1,-1], [2,2,1,1,0,2,1,0,0,1,0,0,1,-1,0,1,1,-1,
   0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,1,2,-1,-2,0,2,0,-2,2,1,0,-2,2,-1,-1,0,-1,-1,0,0,-1],
   [1,0,1,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,1,0,
   0,-2,1,0,1,-2,1,-1,0,0,-1,-1,0,0,0], [0,0,-2,0,0,0,-3,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,0,0,0,0,-1,1], [-1,0,-1,0,0,0,-1,
   0,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,-1,0,0,2,-1,0,0,2,
   -1,1,0,0,1,1,0,0,0], [0,0,-1,0,1,-1,-1,0,0,-1,0,0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,-1,0,0,0,1,0,0,1,1,-1,0,0]]
private def seedE45RPsi4 : List (List ℤ) :=
  [[0,0,1,0,1,-1,2,0,0,-1,1,0,0,1,-1,0,0,1,-1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,1,
   -1,0,-1,0,-1,0,0,0,1,0,0,1,1,-1,1,-1], [0,-1,1,0,1,-1,1,1,1,-1,1,1,-1,1,-1,-1,-1,1,-1,0,0,0,0,
   0,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,-1,0,-1,1,-1,-1,0,-1,-1,-1,0,-1,0,1,-1,0,1,0,0,1], [0,-1,
   1,-1,0,0,2,-1,0,0,1,0,0,0,-1,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,1,0,0,0,1,
   0,1,1,0,0,1,0,0,0,0,0,1,1,-1], [0,0,1,0,0,-1,1,0,0,0,1,-1,0,0,-1,1,0,0,-1,1,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,-2,-1,1,1,-2,0,0,-1,1,0,-1,0,0], [-1,0,0,0,0,-2,1,0,0,-1,
   1,-1,0,1,-1,0,0,1,-1,2,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,-2,0,0,-1,-2,1,0,-1,
   1,0,0,0,1,-2,1,0], [3,1,-3,2,-2,4,-4,2,-2,4,-4,1,2,-3,4,-1,2,-5,4,-4,0,0,0,3,0,0,0,-2,0,0,0,
   -2,0,0,0,2,0,1,0,2,1,-2,0,-3,4,-2,-3,5,4,-1,-3,5,-3,1,3,-4,-5,4,-1,-1], [0,0,0,0,0,0,1,0,0,0,
   1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,1,0], [0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
   0,-1,1,0,0,-1,1,0,0,0,0,0,0,1,0,0,0,1,-1], [2,0,0,0,-1,2,0,0,-1,2,-1,0,1,-2,1,0,1,-2,1,-2,0,0,
   0,2,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,-1,-1,2,0,-2,3,2,0,-2,3,-2,0,1,-2,-3,2,0,-1], [-2,
   -2,2,-1,1,-5,3,0,1,-4,2,0,0,4,-2,-1,-2,4,-2,3,0,0,0,-2,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,-2,-2,1,
   -1,3,-5,0,0,-1,-4,0,0,-1,4,1,-1,1,4,-3,1,1], [1,0,0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,
   1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,-1,1,1,0,-1,1,-1,0,0,-1,-1,1,0,0]]
private def seedE45RPsiRow (idx : ℕ) : List ℤ :=
  match idx / 13 with
  | 0 => seedE45RPsi0.getD (idx % 13) []
  | 1 => seedE45RPsi1.getD (idx % 13) []
  | 2 => seedE45RPsi2.getD (idx % 13) []
  | 3 => seedE45RPsi3.getD (idx % 13) []
  | 4 => seedE45RPsi4.getD (idx % 13) []
  | _ => []
private theorem seedE45_comm :
    ∀ i j, seedE45B i * seedE45A j = seedE45B j * seedE45A i := by decide
private theorem seedE45_coord :
    intCoordMatrix seedE45A seedE45Coord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedE45_W :
    intWSpanMatrix seedE45A seedE45WPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedE45_Z :
    intZSpanMatrix seedE45A seedE45B seedE45ZTriples * seedE45RZ =
      (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem seedE45_Psi_0 :
    checkPsiRange 4 7 5 3 60 seedE45A seedE45B seedE45PsiRows
      seedE45RPsiRow 0 20 = true := by decide
private theorem seedE45_Psi_1 :
    checkPsiRange 4 7 5 3 60 seedE45A seedE45B seedE45PsiRows
      seedE45RPsiRow 20 40 = true := by decide
private theorem seedE45_Psi_2 :
    checkPsiRange 4 7 5 3 60 seedE45A seedE45B seedE45PsiRows
      seedE45RPsiRow 40 60 = true := by decide
private theorem seedE45_Psi :
    intReducedCentralizerSubmatrix seedE45A seedE45B seedE45PsiRows *
      matOfRowFn seedE45RPsiRow = (1 : ℤ) • (1 : Matrix (Fin 60) (Fin 60) ℤ) := by
  refine psiCert_of_row_eq seedE45A seedE45B seedE45PsiRows seedE45RPsiRow
    (by decide) (fun r ↦ ?_)
  by_cases h0 : r.1 < 20
  · exact row_eq_of_checkPsiRange _ _ _ _ seedE45_Psi_0 r (by omega) h0
  by_cases h1 : r.1 < 40
  · exact row_eq_of_checkPsiRange _ _ _ _ seedE45_Psi_1 r (by omega) h1
  exact row_eq_of_checkPsiRange _ _ _ _ seedE45_Psi_2 r (by omega) r.2
/-- Realizability of the sharp brick `E_{4,5} = (4, 7, 5; 3)` over every field `K`. -/
theorem isRealizableParamType_4_7_5_3 (K : Type*) [Field K] :
    IsRealizableParamType K 4 7 5 3 :=
  isRealizableParamType_of_int_certificate (a := 4) (b := 7) (c := 5) (d := 3)
    (by decide) (by decide) (by decide) seedE45A seedE45B seedE45_comm
    seedE45Coord 1 1 seedE45_coord seedE45WPairs 1 1 seedE45_W
    seedE45ZTriples seedE45RZ 1 seedE45_Z
    seedE45PsiRows (matOfRowFn seedE45RPsiRow) 1 seedE45_Psi
    (by simp) (by simp) (by simp) (by simp)

end BrickE45

/-! ### 5. The `(4, 9, 5; 4)` seed brick `T_{4,9,5;4}` -/

section BrickT4954

/-- Lower `(1, 0)` integer generator blocks `A_m` for `T_{4,9,5;4}` (`(4, 9, 5; 4)`). -/
def seedT4954A : Fin 4 → Matrix (Fin 9) (Fin 4) ℤ
  | 0 => matOfRows
      [[1,0,0,0], [0,0,0,0], [0,0,0,0], [0,0,0,0], [0,0,0,0], [0,0,1,0], [0,0,0,0], [0,0,0,0],
       [0,0,0,1]]
  | 1 => matOfRows
      [[0,0,0,0], [0,1,0,0], [0,0,0,0], [0,0,0,0], [-1,0,0,0], [-1,0,0,0], [1,0,0,1], [0,0,0,0],
       [0,0,0,0]]
  | 2 => matOfRows
      [[0,0,0,1], [0,0,0,0], [0,0,1,0], [0,0,0,0], [0,0,0,0], [0,0,0,0], [1,0,0,0], [0,1,0,0],
       [0,0,0,0]]
  | 3 => matOfRows
      [[0,0,0,0], [0,0,0,0], [0,0,0,0], [0,0,0,1], [1,0,0,0], [0,0,0,0], [0,-1,0,0], [0,0,1,0],
       [0,0,0,0]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `T_{4,9,5;4}` (`(4, 9, 5; 4)`). -/
def seedT4954B : Fin 4 → Matrix (Fin 5) (Fin 9) ℤ
  | 0 => matOfRows
      [[0,0,1,1,0,0,0,0,0], [0,0,-1,0,0,0,0,0,1], [1,0,-2,1,-1,2,0,0,0], [1,0,1,0,0,-1,0,0,1],
       [0,0,2,1,0,0,0,0,0]]
  | 1 => matOfRows
      [[0,0,0,0,0,0,-1,0,0], [0,-1,0,0,0,0,1,0,0], [-1,0,0,0,-1,0,1,0,0], [1,0,0,0,0,0,0,0,0],
       [0,-1,0,-1,0,0,-1,0,0]]
  | 2 => matOfRows
      [[0,0,0,0,0,1,0,0,0], [0,0,1,0,0,-1,0,0,0], [0,0,1,-1,0,-2,-1,1,1], [0,0,0,0,0,1,1,0,1],
       [0,0,0,0,-1,2,0,0,0]]
  | 3 => matOfRows
      [[0,1,0,1,0,0,0,0,1], [0,-1,0,1,0,0,0,0,0], [-1,-1,1,0,1,0,0,1,1], [0,0,0,-1,0,0,0,-1,0],
       [0,1,0,0,-1,0,-1,0,1]]
private def seedT4954Coord : Fin 4 → Fin 9 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (2,2) | 3 => (3,3)
private def seedT4954WPairs : Fin 9 → Fin 4 × Fin 4
  | 0 => (0,0) | 1 => (1,1) | 2 => (2,2) | 3 => (3,3) | 4 => (3,0)
  | 5 => (0,2) | 6 => (1,3) | 7 => (3,2) | 8 => (0,3)
private def seedT4954ZTriples : Fin 5 → Fin 4 × Fin 4 × Fin 4
  | 0 => (0,3,3) | 1 => (2,3,0) | 2 => (0,0,3) | 3 => (0,0,2) | 4 => (1,1,0)
private def seedT4954RZ : Matrix (Fin 5) (Fin 5) ℤ :=
  matOfRows [[0,-2,1,2,0],[1,0,0,0,-1],[1,3,-1,-2,0],[1,3,-1,-3,0],[-1,-2,1,2,0]]
private def seedT4954PsiRowIds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,
   34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,
   65,66,67,68,69,70,71,72,73,75,77,79]
private def seedT4954PsiRows : Fin 77 → Fin 4 × Fin 5 × Fin 4 :=
  decodePsiRows (a := 4) (c := 5) (d := 4) (by decide) (by decide) (by decide)
    seedT4954PsiRowIds
private def seedT4954RPsi0 : List (List ℤ) :=
  [[-7,-3,1,0,0,-7,1,0,0,3,-1,0,-1,0,0,0,4,-4,0,-1,1,0,15,4,1,0,10,0,-1,0,1,3,0,0,2,3,0,0,-4,-1,
   -1,-1,0,7,0,5,0,0,-1,0,0,0,0,0,0,1,0,0,0,-4,1,4,1,0,1,1,-5,0,-1,3,0,0,0,3,0,0,-1], [0,-1,0,0,
   0,1,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0], [-19,-11,2,0,0,-18,2,0,0,7,-2,0,0,0,-3,0,10,-7,0,0,3,0,36,10,2,0,
   24,0,-2,0,2,10,-3,0,7,9,0,0,-10,0,-1,-1,0,19,3,12,0,0,-2,0,0,0,1,0,0,1,0,0,0,-10,3,12,1,0,2,5,
   -12,0,-2,7,0,0,-3,7,0,0,0], [-14,-7,2,0,0,-14,2,0,0,5,-1,0,0,0,-2,0,7,-6,0,0,2,0,29,7,2,0,19,
   0,-1,0,1,7,-2,0,4,7,0,0,-9,0,0,0,0,14,2,10,0,0,-1,0,0,0,0,0,0,0,0,0,0,-7,2,9,0,0,2,4,-10,0,-1,
   5,0,0,-2,5,0,0,0], [0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,-2,0,0,0,-2,1,0,0,0,0,0,0,0,0,
   0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,-3,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,
   0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
   1,0,0,0,0,0,0,0,0,0,0,0], [0,3,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
   [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [17,9,-3,0,0,16,-2,0,0,-5,1,0,
   0,0,3,0,-8,5,0,0,-2,0,-27,-8,-2,0,-18,0,1,0,-1,-8,3,0,-5,-8,0,0,8,0,0,1,0,-17,-3,-10,0,0,1,0,
   0,0,0,0,0,1,0,0,0,8,-2,-10,-1,0,-2,-5,10,0,1,-5,0,0,3,-5,0,0,0], [-11,-6,1,0,1,-11,1,0,0,4,-1,
   0,0,0,-2,0,6,-4,0,0,1,0,21,6,1,0,14,0,-1,0,1,6,-2,0,4,6,0,0,-6,0,0,-1,0,11,2,7,0,-1,-1,0,0,0,
   0,0,0,0,0,0,0,-6,1,7,1,0,1,3,-7,0,-1,4,0,0,-2,4,0,0,0]]
private def seedT4954RPsi1 : List (List ℤ) :=
  [[-2,1,0,0,0,-2,0,0,0,1,0,0,0,0,0,0,1,-2,0,0,0,0,6,1,0,0,4,0,0,0,0,1,0,0,0,1,0,0,-2,0,0,0,0,2,
   0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0,-2,0,0,1,0,0,0,1,0,0,0], [0,-2,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,
   -1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0], [2,4,0,0,0,2,0,0,0,-2,0,0,0,0,0,0,0,-2,0,-1,0,0,-6,-2,0,0,-4,0,0,0,0,0,0,0,0,0,0,
   0,2,0,0,0,0,-2,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0], [2,2,0,0,
   0,0,0,0,0,-2,0,0,0,0,0,0,0,-2,0,-2,0,0,-4,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,2,-2,-2,0,0,-2,0,-2,
   0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0], [0,-3,0,0,0,1,0,0,0,1,0,0,0,
   -1,0,0,0,2,0,0,0,0,9,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,-3,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,-3,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
   0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0], [0,1,0,0,0,-2,0,0,0,1,0,0,0,0,0,0,0,-2,0,0,0,0,6,1,0,0,4,0,0,0,0,1,0,0,0,1,0,0,-2,0,0,
   0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-2,0,0,1,0,0,0,1,0,0,0], [0,1,0,0,0,-1,0,0,
   0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,2,0,0,0,2,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,
   0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,-1,0,0,0,0,0,0,0,0,0,0], [13,6,-2,0,0,12,-1,0,0,-4,0,0,-1,0,3,0,-6,4,0,-1,-2,0,-20,-6,-1,0,
   -14,0,0,0,0,-7,3,0,-3,-7,0,0,6,-1,0,0,0,-13,-3,-8,0,0,1,0,0,0,0,0,0,1,0,0,0,6,-2,-8,0,0,-1,-4,
   8,0,0,-4,0,0,3,-4,0,0,-1], [-1,4,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,1,-3,0,0,0,0,6,1,0,0,4,0,0,0,0,
   1,0,0,0,1,0,0,-2,0,-1,0,0,1,-1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,-1,-2,0,0,1,0,0,0,1,0,
   0,0]]
private def seedT4954RPsi2 : List (List ℤ) :=
  [[-9,-5,1,0,0,-8,1,0,0,4,-1,0,0,0,-1,0,5,-4,0,1,2,0,19,5,1,0,12,1,-1,0,1,5,-1,0,3,5,0,0,-6,1,0,
   0,0,9,1,7,0,0,-1,0,0,0,0,0,0,1,0,0,0,-5,2,5,0,0,1,3,-7,0,-1,4,0,0,-1,4,0,0,0], [-2,4,0,0,0,-2,
   0,0,0,1,0,0,0,1,0,0,0,-2,0,1,0,0,-3,0,0,0,-2,-1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,2,0,-1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0], [0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,-2,1,0,0,-2,1,0,0,0,0,
   0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
   [18,11,-2,0,0,17,-2,0,0,-6,2,0,0,0,4,0,-9,5,0,0,-2,0,-30,-9,-2,0,-20,0,2,0,-2,-9,4,0,-8,-9,0,
   0,8,0,0,2,0,-18,-3,-10,0,0,1,0,0,0,-1,0,0,0,0,0,0,9,-2,-11,-2,0,-2,-5,10,0,2,-6,0,0,4,-6,0,0,
   0], [-19,-9,2,0,0,-18,2,0,0,7,-2,0,0,0,-3,0,10,-8,0,0,3,0,36,10,2,0,24,0,-2,0,2,10,-3,0,7,10,
   0,0,-10,0,-1,-1,0,19,3,12,0,0,-2,0,0,0,1,0,0,1,0,0,0,-10,3,12,1,0,2,5,-12,0,-2,7,0,0,-3,8,0,0,
   0], [-34,-21,5,0,0,-33,4,0,0,11,-3,0,0,-1,-6,0,18,-11,0,-1,5,0,56,18,4,0,39,1,-3,0,2,18,-6,0,
   10,18,0,0,-15,-1,-1,-3,0,34,6,20,0,0,-3,1,0,0,1,0,0,0,0,0,0,-18,5,22,3,0,4,11,-20,0,-3,12,-1,
   0,-6,13,0,-1,0], [16,20,-2,0,-1,13,-2,0,1,-3,2,0,-1,0,4,0,-7,-3,0,0,-2,0,-12,-7,-2,0,-8,-1,2,
   0,-2,-7,4,0,-8,-7,0,0,2,1,-1,2,0,-16,-4,-4,0,1,2,0,0,-1,0,0,0,1,-1,0,0,7,-2,-10,-2,0,-2,-7,4,
   0,2,-3,0,0,4,-3,0,0,0], [-10,-7,1,0,0,-9,1,0,0,3,-1,0,0,0,-2,0,5,-2,0,0,1,0,15,5,1,0,10,0,-1,
   0,1,5,-2,0,4,5,0,0,-4,0,0,-1,0,10,2,5,0,0,-1,0,0,0,0,0,0,0,0,0,0,-5,1,6,1,0,1,3,-5,0,-1,3,0,0,
   -2,3,0,0,0], [0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,1,0,0,0,1,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0], [-16,-11,2,0,0,-14,2,0,0,5,-2,0,0,0,-2,0,
   8,-4,0,-1,2,0,24,7,2,0,16,0,-2,0,2,7,-2,0,6,7,0,0,-6,-1,0,-2,0,16,2,8,0,0,-2,0,0,0,0,0,0,0,0,
   0,0,-8,2,9,2,0,2,4,-8,0,-2,5,0,0,-2,5,0,0,-1]]
private def seedT4954RPsi3 : List (List ℤ) :=
  [[-1,4,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,1,-3,0,0,0,0,6,1,0,0,4,0,0,0,0,1,0,0,0,1,0,0,-2,0,-1,0,0,2,
   -1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,-1,-2,0,0,1,0,0,0,1,0,0,0], [2,-4,0,0,0,2,0,0,0,
   -1,0,0,0,-1,0,0,0,2,0,-1,0,1,3,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,-2,0,1,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,-1,0], [13,6,-2,0,0,12,-1,0,0,-4,0,0,-1,0,3,0,-6,
   4,0,-1,-2,0,-20,-6,-1,0,-14,0,0,0,0,-7,3,0,-3,-7,0,0,6,-1,0,0,1,-13,-3,-8,0,0,1,0,0,0,0,0,0,1,
   0,0,0,6,-2,-8,0,0,-1,-4,8,0,0,-4,0,0,3,-4,0,0,-1], [-14,-10,2,0,0,-13,2,0,0,3,-2,0,0,0,-2,0,8,
   -5,0,-2,2,0,18,6,2,0,12,1,-2,0,2,7,-2,0,6,7,0,0,-4,-1,0,-2,0,14,2,6,0,0,-2,0,0,0,0,0,0,0,0,0,
   0,-8,2,8,2,1,2,5,-6,0,-2,5,0,0,-2,5,0,0,-1], [-26,-13,3,0,0,-25,3,0,0,9,-2,0,0,0,-4,0,13,-10,
   0,0,3,0,50,13,3,0,33,0,-2,0,2,13,-4,0,8,13,0,0,-15,0,0,-1,0,26,4,17,0,0,-2,0,0,0,0,0,0,0,0,0,
   0,-13,4,16,1,0,3,7,-17,0,-2,9,0,0,-4,9,0,0,0], [17,9,-2,0,0,16,-2,0,0,-5,1,0,0,0,3,0,-8,5,0,0,
   -2,0,-29,-8,-2,0,-19,0,1,0,-1,-8,3,0,-5,-8,0,0,9,0,0,1,0,-17,-3,-10,0,0,1,0,0,0,0,0,0,1,0,0,0,
   8,-2,-10,-1,0,-2,-5,10,0,1,-5,0,0,3,-5,0,0,0], [0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0,
   0,2,0,0,0,2,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1,
   0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,
   0,0,0,0,-1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0], [-9,
   -2,1,1,1,-9,1,0,0,2,-1,0,0,0,-2,0,6,-6,0,-1,1,0,15,4,1,0,10,0,-1,0,1,6,-2,0,4,6,0,0,-4,0,0,-1,
   0,9,2,5,0,-1,-1,0,0,0,0,0,0,0,0,0,0,-6,1,5,1,0,1,3,-5,0,-1,4,0,0,-2,4,0,0,0], [-10,-10,1,0,1,
   -10,1,0,0,3,-1,0,0,0,-2,0,5,-1,0,0,1,0,15,5,1,0,10,0,-1,0,1,5,-2,0,4,5,0,0,-4,0,1,-1,0,10,3,5,
   0,0,-1,0,0,0,0,0,0,0,0,0,0,-5,1,7,1,0,1,4,-5,0,-1,3,0,0,-2,3,0,0,0], [-2,4,0,0,0,-4,0,0,0,1,0,
   0,0,1,0,0,0,-3,0,0,0,0,-1,0,0,1,0,-2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,-1,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,2,0,0,0,-2,1,0,0,0,0,0,0,0,0,1,0], [4,3,-1,0,0,4,-1,0,0,-1,1,0,1,0,0,0,-2,1,0,1,0,0,
   -7,-2,-1,0,-4,0,1,0,-1,-1,0,0,-2,-1,0,0,2,1,0,1,0,-4,0,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,-2,-1,
   0,-1,-1,2,0,1,-1,0,0,0,-1,0,0,1]]
private def seedT4954RPsi4 : List (List ℤ) :=
  [[2,7,0,0,0,3,0,0,0,-2,0,0,0,0,0,0,0,-3,0,-1,0,0,-6,-3,0,0,-4,-1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,
   -2,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,0,0,-1,2,1,0,0,0,0,0,0,0,0,0], [12,8,-2,0,0,12,-2,
   0,0,-4,1,0,0,0,2,0,-6,4,0,0,-2,0,-23,-6,-2,0,-15,0,1,0,-1,-6,2,0,-4,-6,0,0,7,0,0,0,0,-12,-2,
   -8,0,0,1,0,0,0,0,0,0,0,0,0,0,6,-2,-8,0,0,-1,-4,8,0,1,-4,0,0,2,-4,0,0,0], [-17,-8,3,0,0,-16,3,
   0,0,5,-1,0,0,0,-3,0,8,-6,0,0,2,0,31,8,2,0,20,0,-1,0,1,8,-3,0,5,8,0,0,-10,0,0,0,0,17,3,11,0,0,
   -1,0,0,0,0,0,0,-1,0,0,0,-8,2,10,0,0,2,5,-11,0,-1,5,0,0,-3,5,0,0,0], [0,2,0,0,0,2,0,0,0,0,0,0,
   0,0,0,0,0,0,0,1,0,0,-2,0,0,0,-2,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,0,
   0,-2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
   0,0,0,0,0,0], [-5,-5,1,0,-1,-3,1,1,0,1,-1,0,0,0,0,0,2,0,0,-1,1,0,3,1,1,0,2,0,-1,0,1,1,0,0,2,1,
   0,0,0,-1,0,-1,0,5,0,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,-2,1,2,1,0,1,1,-1,0,-1,1,0,0,0,1,0,0,-1],
   [-11,-8,1,0,0,-13,1,0,1,6,-1,0,-1,0,0,0,5,-4,0,-1,1,0,29,5,1,0,20,-2,-1,0,1,4,0,0,2,4,0,0,-8,
   -1,1,-1,0,11,2,9,0,0,-1,0,0,0,0,0,0,1,-1,0,0,-5,1,9,1,0,1,1,-9,0,-1,4,0,0,0,4,0,0,-1], [-2,8,
   0,0,0,-4,0,0,0,0,0,0,0,3,0,0,0,-5,0,1,0,0,-15,0,0,0,-10,-1,0,1,0,0,0,0,0,0,0,0,5,1,0,0,0,2,0,
   -5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,5,0,0,0,0,0,0,0,0,1,0], [-43,-23,6,0,0,-41,4,0,0,
   14,-2,0,2,-1,-9,0,22,-15,0,1,7,0,74,22,4,0,52,1,-2,0,1,24,-9,0,11,24,0,0,-22,1,-1,-1,0,43,9,
   27,0,0,-4,1,1,0,1,0,0,-1,0,0,0,-22,7,28,1,0,4,14,-27,0,-2,15,-1,0,-9,16,0,-1,2], [8,18,-1,0,0,
   5,-1,0,1,0,1,0,-1,0,3,0,-3,-7,0,-1,-2,0,3,-4,-1,0,2,-2,1,0,-1,-3,3,0,-5,-2,0,0,-2,0,0,0,0,-8,
   -3,1,0,0,1,0,0,-1,-1,0,0,0,-1,0,0,3,-2,-6,0,0,-1,-6,-1,0,1,0,0,1,3,0,0,0,-1], [31,19,-4,0,0,
   30,-4,0,0,-13,3,0,1,0,4,0,-15,10,0,-1,-4,0,-63,-15,-4,0,-41,0,3,0,-3,-14,4,0,-10,-14,0,0,19,
   -1,-2,2,0,-31,-4,-22,0,0,2,0,0,0,-1,0,0,-1,1,0,0,15,-4,-19,-2,0,-4,-8,22,0,4,-11,0,0,4,-11,0,
   0,1], [-8,-6,2,0,0,-8,2,0,0,2,-1,0,-2,0,0,0,4,-2,0,-2,0,0,11,4,2,0,7,0,-2,0,1,2,0,0,2,2,0,0,
   -3,-2,0,-2,0,8,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,0,4,2,0,2,2,-4,0,-2,2,0,0,0,2,0,0,-2]]
private def seedT4954RPsi5 : List (List ℤ) :=
  [[19,9,-2,0,0,21,-2,0,0,-8,2,0,0,0,3,0,-10,10,0,1,-3,0,-44,-10,-2,0,-30,1,2,0,-2,-10,3,0,-7,
   -10,0,0,12,1,1,1,0,-19,-3,-14,0,0,2,0,0,0,-1,0,0,-1,0,0,0,10,-3,-14,-1,0,-2,-4,14,0,2,-8,0,0,
   3,-8,0,0,0], [-17,-11,2,0,0,-17,2,0,0,6,-2,0,0,-1,-3,0,10,-7,0,-1,3,0,33,10,2,0,22,1,-2,0,2,
   10,-3,0,7,10,0,0,-9,-1,-1,-1,0,17,3,11,0,0,-2,1,0,0,1,0,0,1,0,0,0,-10,3,12,1,0,2,6,-11,0,-2,7,
   0,0,-3,8,0,-1,0], [3,12,0,0,-2,6,0,0,0,-2,0,1,0,0,1,0,0,-5,0,-1,1,0,-6,-3,0,0,-4,0,0,0,0,-1,1,
   0,-1,-2,0,0,2,0,-3,1,0,-3,-3,-2,0,2,0,0,0,0,1,0,0,1,0,0,0,0,1,-5,-1,0,0,-3,2,0,0,0,0,0,1,0,0,
   0,0], [-17,-8,2,0,0,-14,2,0,0,6,-2,0,0,0,-2,0,9,-6,0,0,2,0,28,9,2,0,18,1,-2,0,2,8,-2,0,6,8,0,
   0,-8,0,-1,-2,0,17,1,10,0,0,-2,0,0,0,0,0,0,1,0,0,0,-9,2,8,2,0,2,4,-10,0,-2,6,0,0,-2,6,0,0,-1],
   [0,-1,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,
   1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0], [13,7,-2,0,0,12,-1,0,0,-4,
   0,0,-1,0,3,0,-6,3,0,-1,-2,0,-15,-6,-1,0,-12,0,0,0,0,-7,3,0,-3,-7,0,0,4,-1,0,1,0,-13,-3,-7,0,0,
   1,0,0,0,0,0,1,1,0,0,0,6,-2,-8,-1,0,-1,-4,7,0,0,-4,0,0,3,-4,0,0,-1], [-18,-24,2,0,1,-15,2,0,-1,
   5,-2,0,1,0,-4,0,7,5,0,1,2,0,18,9,2,0,12,1,-2,0,2,7,-4,0,8,7,0,0,-4,-1,1,-2,0,18,4,6,0,-1,-2,0,
   0,1,0,0,0,-1,1,0,0,-7,2,12,2,0,2,7,-6,0,-2,3,0,0,-4,3,1,0,0], [-16,-12,2,0,0,-15,2,0,0,5,-2,0,
   0,0,-4,0,8,-3,0,0,2,0,24,8,2,0,16,0,-2,0,2,8,-4,0,8,8,0,0,-6,0,0,-2,0,16,3,8,0,0,-1,0,0,0,1,0,
   0,0,0,0,0,-8,2,10,2,0,2,5,-8,0,-2,5,0,0,-3,5,0,0,0], [4,4,-1,0,0,4,-1,0,0,-1,1,0,1,0,1,0,-2,0,
   0,1,0,0,-3,-2,-1,0,-2,0,1,0,-1,-1,0,0,-3,-1,0,0,0,1,0,2,0,-4,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
   0,-2,-2,0,-1,-1,1,0,1,-1,0,0,0,-1,0,0,1], [-19,-11,2,0,0,-18,2,0,0,7,-2,0,0,0,-3,0,10,-7,0,0,
   3,0,36,10,2,0,24,0,-2,0,2,10,-3,0,7,10,0,0,-10,0,-1,-1,0,19,3,12,0,0,-2,0,0,0,1,0,0,1,0,0,0,
   -10,3,12,1,0,2,5,-12,0,-2,7,0,0,-3,7,0,0,0], [-2,6,0,0,0,-3,0,0,0,1,0,0,0,1,0,0,0,-4,0,1,0,0,
   0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,
   0,0,0,0,0,0,0,1,0], [-45,-32,5,0,1,-42,5,0,0,15,-5,0,0,0,-7,1,23,-12,0,-1,6,0,75,22,5,0,50,0,
   -5,0,5,22,-7,0,17,21,0,0,-20,-1,0,-4,0,45,8,25,0,-1,-5,0,0,0,1,0,0,1,0,0,0,-23,6,28,4,0,5,13,
   -25,0,-5,15,0,0,-7,15,0,0,-1]]
private def seedT4954RPsi6 : List (List ℤ) :=
  [[-2,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,-4,0,0,0,0,6,1,0,0,4,0,0,0,0,1,0,0,0,1,0,0,-2,0,-2,0,0,2,
   -2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,-2,-2,0,0,1,0,0,0,1,0,0,0], [2,-2,0,0,0,0,0,0,0,
   -1,0,0,0,-1,0,0,0,0,0,-2,0,0,5,0,0,0,4,0,0,0,0,0,0,0,0,0,0,1,-1,-2,0,0,0,-2,0,1,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,2,0,0,0,0,-1,0,0,0,0,0,0,0,0,-1,0], [26,12,-4,0,0,24,-2,0,0,-8,0,0,-2,0,6,0,
   -12,8,0,-2,-4,0,-41,-12,-2,0,-28,0,0,0,-1,-14,6,0,-7,-14,0,0,12,-2,0,0,0,-26,-6,-16,0,0,2,0,0,
   0,0,0,0,2,0,0,1,12,-4,-16,0,0,-2,-8,16,0,0,-8,0,0,6,-8,0,0,-2], [-16,-14,2,0,0,-14,2,0,0,4,-2,
   0,0,0,-2,0,8,-2,0,-2,2,0,20,6,2,0,14,0,-2,0,2,6,-2,0,6,6,0,0,-4,-2,0,-2,0,16,2,6,0,0,-2,0,0,0,
   0,0,0,0,0,0,0,-8,2,10,2,0,2,4,-6,0,-2,4,0,0,-2,4,0,0,0], [-61,-29,9,0,0,-58,7,0,0,22,-4,0,0,0,
   -9,0,29,-22,-1,1,8,0,118,29,7,0,78,-1,-4,0,4,29,-9,0,17,29,-1,0,-36,1,0,-2,0,61,9,41,0,0,-4,0,
   0,0,0,0,0,-1,0,0,0,-29,8,37,2,0,7,15,-41,0,-4,20,0,0,-9,20,0,0,0], [34,18,-6,0,0,32,-4,0,0,
   -10,2,0,0,0,6,0,-16,10,1,0,-4,0,-56,-16,-4,0,-37,0,2,0,-2,-16,6,0,-10,-16,0,0,17,0,0,2,0,-34,
   -6,-20,0,0,2,0,0,0,0,0,0,2,0,0,0,16,-4,-20,-2,0,-4,-10,20,0,2,-10,0,0,6,-10,0,0,0], [-2,0,0,0,
   0,-2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,6,-2,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,2,0,2,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,-2,-2,0,0,0,0,0,0,0,0,0,0], [0,5,0,0,0,-1,0,0,0,-1,0,0,0,1,0,
   0,0,-4,0,0,0,0,-3,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
   0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0], [-20,-8,2,0,2,-20,2,0,0,6,-2,0,0,0,-4,0,12,-10,0,0,2,0,36,
   10,2,0,24,0,-2,0,2,12,-4,0,8,12,0,0,-10,0,0,-2,0,20,4,12,0,-2,-2,0,0,0,0,0,0,0,0,0,0,-12,2,12,
   2,0,2,6,-12,0,-2,8,0,0,-4,8,0,0,0]]
private def seedT4954RPsiRow (idx : ℕ) : List ℤ :=
  match idx / 12 with
  | 0 => seedT4954RPsi0.getD (idx % 12) []
  | 1 => seedT4954RPsi1.getD (idx % 12) []
  | 2 => seedT4954RPsi2.getD (idx % 12) []
  | 3 => seedT4954RPsi3.getD (idx % 12) []
  | 4 => seedT4954RPsi4.getD (idx % 12) []
  | 5 => seedT4954RPsi5.getD (idx % 12) []
  | 6 => seedT4954RPsi6.getD (idx % 12) []
  | _ => []
private theorem seedT4954_comm :
    ∀ i j, seedT4954B i * seedT4954A j = seedT4954B j * seedT4954A i := by decide
private theorem seedT4954_coord :
    intCoordMatrix seedT4954A seedT4954Coord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedT4954_W :
    intWSpanMatrix seedT4954A seedT4954WPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem seedT4954_Z :
    intZSpanMatrix seedT4954A seedT4954B seedT4954ZTriples * seedT4954RZ =
      (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem seedT4954_Psi_0 :
    checkPsiRange 4 9 5 4 77 seedT4954A seedT4954B seedT4954PsiRows
      seedT4954RPsiRow 0 20 = true := by decide
private theorem seedT4954_Psi_1 :
    checkPsiRange 4 9 5 4 77 seedT4954A seedT4954B seedT4954PsiRows
      seedT4954RPsiRow 20 40 = true := by decide
private theorem seedT4954_Psi_2 :
    checkPsiRange 4 9 5 4 77 seedT4954A seedT4954B seedT4954PsiRows
      seedT4954RPsiRow 40 60 = true := by decide
private theorem seedT4954_Psi_3 :
    checkPsiRange 4 9 5 4 77 seedT4954A seedT4954B seedT4954PsiRows
      seedT4954RPsiRow 60 77 = true := by decide
private theorem seedT4954_Psi :
    intReducedCentralizerSubmatrix seedT4954A seedT4954B seedT4954PsiRows *
      matOfRowFn seedT4954RPsiRow = (1 : ℤ) • (1 : Matrix (Fin 77) (Fin 77) ℤ) := by
  refine psiCert_of_row_eq seedT4954A seedT4954B seedT4954PsiRows seedT4954RPsiRow
    (by decide) (fun r ↦ ?_)
  by_cases h0 : r.1 < 20
  · exact row_eq_of_checkPsiRange _ _ _ _ seedT4954_Psi_0 r (by omega) h0
  by_cases h1 : r.1 < 40
  · exact row_eq_of_checkPsiRange _ _ _ _ seedT4954_Psi_1 r (by omega) h1
  by_cases h2 : r.1 < 60
  · exact row_eq_of_checkPsiRange _ _ _ _ seedT4954_Psi_2 r (by omega) h2
  exact row_eq_of_checkPsiRange _ _ _ _ seedT4954_Psi_3 r (by omega) r.2
/-- Realizability of the sharp brick `T_{4,9,5;4} = (4, 9, 5; 4)` over every field `K`. -/
theorem isRealizableParamType_4_9_5_4 (K : Type*) [Field K] :
    IsRealizableParamType K 4 9 5 4 :=
  isRealizableParamType_of_int_certificate (a := 4) (b := 9) (c := 5) (d := 4)
    (by decide) (by decide) (by decide) seedT4954A seedT4954B seedT4954_comm
    seedT4954Coord 1 1 seedT4954_coord seedT4954WPairs 1 1 seedT4954_W
    seedT4954ZTriples seedT4954RZ 1 seedT4954_Z
    seedT4954PsiRows (matOfRowFn seedT4954RPsiRow) 1 seedT4954_Psi
    (by simp) (by simp) (by simp) (by simp)

end BrickT4954

/-! ### 6. Middle-Extended Residue Representatives -/

/-- Realizability of the sharp residue representative `(4, 5, 5; 3)` over every field `K`,
obtained from `(4, 4, 5; 2)` by one-dimensional middle extension. -/
theorem isRealizableParamType_4_5_5_3 (K : Type*) [Field K] :
    IsRealizableParamType K 4 5 5 3 :=
  middle_extension (isRealizableParamType_4_4_5_2 K) 1

/-- Realizability of the sharp residue representative `(4, 8, 5; 4)` over every field `K`,
obtained from `E_{4,5} = (4, 7, 5; 3)` by one-dimensional middle extension. -/
theorem isRealizableParamType_4_8_5_4 (K : Type*) [Field K] :
    IsRealizableParamType K 4 8 5 4 :=
  middle_extension (isRealizableParamType_4_7_5_3 K) 1

/-- Realizability of the sharp residue representative `(4, 10, 5; 5)` over every field `K`,
obtained from `(4, 9, 5; 4)` by one-dimensional middle extension. -/
theorem isRealizableParamType_4_10_5_5 (K : Type*) [Field K] :
    IsRealizableParamType K 4 10 5 5 :=
  middle_extension (isRealizableParamType_4_9_5_4 K) 1

end Papers.arxiv_2605_01387

end

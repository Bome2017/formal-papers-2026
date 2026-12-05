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
# Explicit Small Sharp Bricks `F`, `C_4`, and `C_8`

Constructs explicit unimodular integer realizations and right-inverse certificates for the three
small sharp bricks `F = (2, 4, 3; 3)`, `C_4 = (3, 4, 3; 3)`, and `C_8 = (3, 8, 3; 5)` of
`arXiv:2605.01387v4` (`Stack_simplified.tex`, lines 2510--2558), establishing their realizability
over every field `K`.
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
  unfold addScaledList; split_ifs <;> simp [h]
private lemma addScaledList_getD (c : ℤ) (xs acc : List ℤ) (h : xs.length = acc.length)
    (j : ℕ) (hj : j < acc.length) :
    (addScaledList c xs acc).getD j 0 = c * xs.getD j 0 + acc.getD j 0 := by
  unfold addScaledList; split_ifs with hc
  · simp [beq_iff_eq.mp hc]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem (h.symm ▸ hj), List.getElem?_eq_getElem hj]
private lemma foldl_addScaledList {α : Type*} (rowFn : ℕ → List ℤ) (m N : ℕ)
    (hrows : ∀ k < N, (rowFn k).length = m) (f : α → ℤ) (idx : α → ℕ) (hidx : ∀ x, idx x < N) :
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
private def basisRow (m r : ℕ) : List ℤ := (List.range m).map fun j ↦ if r == j then 1 else 0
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
  simp only [checkPsiRange, List.all_eq_true] at h; simpa [hlo, hhi] using h r (List.mem_finRange r)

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

/-! ### 2. The Small Sharp Brick `F = (2, 4, 3; 3)` -/

section BrickF

/-- Lower `(1, 0)` integer generator blocks `A_m` for `F = (2, 4, 3; 3)`. -/
def brickFA : Fin 3 → Matrix (Fin 4) (Fin 2) ℤ
  | 0 => matOfRows [[1,0], [0,0], [0,0], [0,1]]
  | 1 => matOfRows [[0,0], [1,1], [0,0], [0,1]]
  | 2 => matOfRows [[0,-1], [0,0], [1,-1], [0,1]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `F = (2, 4, 3; 3)`. -/
def brickFB : Fin 3 → Matrix (Fin 3) (Fin 4) ℤ
  | 0 => matOfRows [[-1,1,-1,-1], [0,1,0,0], [1,0,1,0]]
  | 1 => matOfRows [[1,1,-1,0], [1,0,0,1], [0,1,1,0]]
  | 2 => matOfRows [[-1,-1,0,1], [0,0,0,0], [1,1,0,-2]]
private def brickFCoord : Fin 3 → Fin 4 × Fin 2 | 0 => (0,0) | 1 => (1,0) | 2 => (2,0)
private def brickFWPairs : Fin 4 → Fin 3 × Fin 2
  | 0 => (0,0) | 1 => (1,0) | 2 => (2,0) | 3 => (0,1)
private def brickFZTriples : Fin 3 → Fin 3 × Fin 3 × Fin 2
  | 0 => (0,0,0) | 1 => (0,0,1) | 2 => (0,1,0)
private def brickFRZ : Matrix (Fin 3) (Fin 3) ℤ := matOfRows [[0,0,1], [-1,1,-1], [0,1,0]]
private def brickFPsiRowIds : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
private def brickFPsiRows : Fin 17 → Fin 3 × Fin 3 × Fin 2 :=
  decodePsiRows (a := 2) (c := 3) (d := 3) (by decide) (by decide) (by decide) brickFPsiRowIds
private def brickFRPsi0 : List (List ℤ) :=
  [[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,-1,1,0,0,1,-1,0,0,1,-1,0,0,-1,-1,0], [0,0,-1,0,0,0,0,
   0,0,0,0,0,0,0,-1,-1,0], [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,2,-2,0,-1,-1,1,0,0,-2,2,0,0,
   2,2,0], [-1,-1,4,-4,0,-3,-1,1,0,0,-2,2,-1,-1,4,4,0], [0,1,-2,1,0,1,1,-1,-1,1,1,-1,0,0,-2,-2,0],
   [0,1,-1,1,0,1,0,0,0,0,0,0,0,0,-1,-1,0], [1,-1,-1,0,0,0,0,0,1,-1,1,-1,0,0,-1,-1,0], [0,0,-3,3,0,
   1,2,-1,0,0,2,-2,0,0,-3,-3,0], [0,1,-1,0,0,1,1,-1,-1,1,1,-1,1,0,-1,-1,0], [1,1,-2,1,0,2,0,0,0,0,
   1,-1,1,1,-2,-2,0]]
private def brickFRPsi1 : List (List ℤ) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0], [0,1,-2,2,0,1,1,-1,0,1,1,-1,0,0,-2,-2,0], [0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,1,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,2,-1,1,-1,-1,1,0,0,-2,2,0,0,
   2,2,0], [0,0,1,-2,0,-1,-1,1,0,0,-1,2,0,0,1,1,0], [0,-2,3,-1,0,-2,-2,2,2,-2,-2,2,0,0,3,3,1],
   [-1,-1,3,-3,0,-2,0,0,0,0,-1,1,-1,-1,3,3,0]]
private def brickFRPsiRow (idx : ℕ) : List ℤ :=
  ([brickFRPsi0, brickFRPsi1].getD (idx / 12) []).getD (idx % 12) []
private theorem brickF_comm : ∀ i j, brickFB i * brickFA j = brickFB j * brickFA i := by decide
private theorem brickF_coord :
    intCoordMatrix brickFA brickFCoord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem brickF_W :
    intWSpanMatrix brickFA brickFWPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem brickF_Z :
    intZSpanMatrix brickFA brickFB brickFZTriples * brickFRZ = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private theorem brickF_Psi_0 :
    checkPsiRange 2 4 3 3 17 brickFA brickFB brickFPsiRows brickFRPsiRow 0 17 = true := by decide
private theorem brickF_Psi :
    intReducedCentralizerSubmatrix brickFA brickFB brickFPsiRows * matOfRowFn brickFRPsiRow =
      (1 : ℤ) • (1 : Matrix (Fin 17) (Fin 17) ℤ) :=
  psiCert_of_row_eq brickFA brickFB brickFPsiRows brickFRPsiRow (by decide) fun r ↦
    row_eq_of_checkPsiRange _ _ _ _ brickF_Psi_0 r (by omega) r.2

/-- Realizability of the sharp brick `F = (2, 4, 3; 3)` over every field `K`. -/
theorem isRealizableParamType_brickF (K : Type*) [Field K] : IsRealizableParamType K 2 4 3 3 :=
  isRealizableParamType_of_int_certificate (a := 2) (b := 4) (c := 3) (d := 3)
    (by decide) (by decide) (by decide) brickFA brickFB brickF_comm
    brickFCoord 1 1 brickF_coord brickFWPairs 1 1 brickF_W brickFZTriples brickFRZ 1 brickF_Z
    brickFPsiRows (matOfRowFn brickFRPsiRow) 1 brickF_Psi (by simp) (by simp) (by simp) (by simp)

end BrickF

/-! ### 3. The Small Sharp Brick `C_4 = (3, 4, 3; 3)` -/

section BrickC4

/-- Lower `(1, 0)` integer generator blocks `A_m` for `C_4 = (3, 4, 3; 3)`. -/
def brickC4A : Fin 3 → Matrix (Fin 4) (Fin 3) ℤ
  | 0 => matOfRows [[1,0,0], [0,0,0], [0,0,0], [0,1,-1]]
  | 1 => matOfRows [[0,0,-1], [1,0,-1], [0,1,1], [0,0,0]]
  | 2 => matOfRows [[0,0,0], [0,1,1], [1,0,0], [0,-1,0]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `C_4 = (3, 4, 3; 3)`. -/
def brickC4B : Fin 3 → Matrix (Fin 3) (Fin 4) ℤ
  | 0 => matOfRows [[-1,1,0,2], [1,-1,0,-2], [-2,0,-1,0]]
  | 1 => matOfRows [[1,0,0,0], [-1,1,0,0], [0,-1,2,-1]]
  | 2 => matOfRows [[0,0,0,-1], [0,0,1,1], [-1,2,0,0]]
private def brickC4Coord : Fin 3 → Fin 4 × Fin 3 | 0 => (0,0) | 1 => (1,0) | 2 => (2,0)
private def brickC4WPairs : Fin 4 → Fin 3 × Fin 3
  | 0 => (0,0) | 1 => (1,0) | 2 => (2,0) | 3 => (0,1)
private def brickC4ZTriples : Fin 3 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0,0,0) | 1 => (0,1,1) | 2 => (1,1,0)
private def brickC4RZ : Matrix (Fin 3) (Fin 3) ℤ := matOfRows [[-1,0,0], [1,-1,-1], [1,1,0]]
private def brickC4PsiRowIds : List ℕ := [0,1,2,3,4,6,7,8,9,10,11,12,13,15,16,17,18,19,20,22,24]
private def brickC4PsiRows : Fin 21 → Fin 3 × Fin 3 × Fin 3 :=
  decodePsiRows (a := 3) (c := 3) (d := 3) (by decide) (by decide) (by decide) brickC4PsiRowIds
private def brickC4RPsi0 : List (List ℤ) :=
  [[1,4,0,0,8,0,1,0,-3,-3,1,-7,0,0,-4,0,2,4,0,8,3], [0,-1,0,0,-2,0,0,0,1,0,0,2,0,0,1,0,0,-1,0,-2,
   -1], [-1,-3,0,0,-6,0,-1,0,2,3,-1,6,0,0,3,0,-2,-3,0,-6,-2], [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
   0,0,0,-1], [3,10,1,0,20,1,2,1,-7,-8,3,-20,0,0,-10,1,5,9,1,20,9], [2,9,0,0,16,1,1,1,-6,-5,2,-16,
   0,0,-8,1,3,9,-1,16,8], [-2,-8,0,0,-16,0,0,-1,6,6,-2,16,0,-1,7,0,-4,-8,0,-16,-7], [0,-1,0,0,-1,
   0,1,0,1,0,0,1,0,0,0,0,0,-1,0,-1,-1], [2,9,0,0,17,0,2,1,-7,-6,2,-17,0,0,-8,0,4,9,0,17,7], [0,1,
   0,0,2,0,0,0,-1,-1,0,-2,0,0,-1,0,1,1,0,2,1], [-2,-8,-1,0,-14,-1,-1,-1,6,5,-2,15,0,0,7,-1,-3,-7,
   -1,-14,-7], [-1,-4,0,0,-8,0,-1,0,2,3,-1,7,0,0,4,0,-2,-4,1,-8,-3]]
private def brickC4RPsi1 : List (List ℤ) :=
  [[0,-2,0,0,-4,0,0,0,1,1,-1,3,0,0,2,0,0,-2,0,-4,-2], [1,4,0,0,8,0,1,0,-2,-3,1,-7,0,0,-4,0,2,4,0,
   8,3], [0,-1,0,0,-2,0,0,0,1,1,0,2,0,0,1,0,0,-1,0,-2,-1], [-1,-4,-1,0,-6,-1,0,-1,4,2,-1,8,0,0,3,
   -1,-1,-4,-1,-6,-4], [1,2,0,1,4,0,0,0,-1,-1,1,-3,0,0,-2,0,0,2,0,4,2], [-1,-4,0,0,-8,0,0,0,3,3,
   -1,8,0,0,4,0,-2,-4,0,-8,-4], [3,11,1,0,22,1,2,1,-8,-8,3,-22,1,0,-11,1,5,10,1,22,10], [1,5,1,0,
   7,1,0,1,-4,-2,1,-8,0,0,-3,1,1,4,1,6,4], [0,0,0,0,0,1,-2,1,0,0,0,-2,0,1,1,0,0,0,0,0,1], [-4,-17,
   0,0,-34,0,-1,-2,13,13,-4,34,0,-1,15,0,-9,-17,0,-34,-14], [-1,-4,0,0,-8,0,1,0,3,3,-1,7,0,0,4,0,
   -2,-4,0,-8,-4], [0,3,0,0,5,0,0,0,-3,0,0,-5,0,0,-2,0,0,3,0,5,3]]
private def brickC4RPsiRow (idx : ℕ) : List ℤ :=
  ([brickC4RPsi0, brickC4RPsi1].getD (idx / 12) []).getD (idx % 12) []
private theorem brickC4_comm : ∀ i j, brickC4B i * brickC4A j = brickC4B j * brickC4A i := by decide
private theorem brickC4_coord :
    intCoordMatrix brickC4A brickC4Coord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem brickC4_W :
    intWSpanMatrix brickC4A brickC4WPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem brickC4_Z :
    intZSpanMatrix brickC4A brickC4B brickC4ZTriples * brickC4RZ = (1 : ℤ) • (1 : Matrix _ _ ℤ) :=
  by decide
private theorem brickC4_Psi_0 :
    checkPsiRange 3 4 3 3 21 brickC4A brickC4B brickC4PsiRows brickC4RPsiRow 0 11 = true := by
  decide
private theorem brickC4_Psi_1 :
    checkPsiRange 3 4 3 3 21 brickC4A brickC4B brickC4PsiRows brickC4RPsiRow 11 21 = true := by
  decide
private theorem brickC4_Psi :
    intReducedCentralizerSubmatrix brickC4A brickC4B brickC4PsiRows * matOfRowFn brickC4RPsiRow =
      (1 : ℤ) • (1 : Matrix (Fin 21) (Fin 21) ℤ) := by
  refine psiCert_of_row_eq brickC4A brickC4B brickC4PsiRows brickC4RPsiRow (by decide) fun r ↦ ?_
  by_cases h0 : r.1 < 11
  · exact row_eq_of_checkPsiRange _ _ _ _ brickC4_Psi_0 r (by omega) h0
  exact row_eq_of_checkPsiRange _ _ _ _ brickC4_Psi_1 r (by omega) r.2

/-- Realizability of the sharp brick `C_4 = (3, 4, 3; 3)` over every field `K`. -/
theorem isRealizableParamType_brickC4 (K : Type*) [Field K] : IsRealizableParamType K 3 4 3 3 :=
  isRealizableParamType_of_int_certificate (a := 3) (b := 4) (c := 3) (d := 3)
    (by decide) (by decide) (by decide) brickC4A brickC4B brickC4_comm
    brickC4Coord 1 1 brickC4_coord brickC4WPairs 1 1 brickC4_W brickC4ZTriples brickC4RZ 1 brickC4_Z
    brickC4PsiRows (matOfRowFn brickC4RPsiRow) 1 brickC4_Psi
    (by simp) (by simp) (by simp) (by simp)

end BrickC4

/-! ### 4. The Small Sharp Brick `C_8 = (3, 8, 3; 5)` -/

section BrickC8

/-- Lower `(1, 0)` integer generator blocks `A_m` for `C_8 = (3, 8, 3; 5)`. -/
def brickC8A : Fin 5 → Matrix (Fin 8) (Fin 3) ℤ
  | 0 => matOfRows [[1,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,1,0], [0,0,1], [0,0,0]]
  | 1 => matOfRows [[0,0,-1], [1,0,0], [0,0,0], [0,0,1], [0,0,0], [0,0,0], [0,0,0], [0,1,-1]]
  | 2 => matOfRows [[0,0,0], [0,0,0], [1,0,0], [0,-1,0], [0,0,-1], [0,0,0], [0,0,0], [0,-1,0]]
  | 3 => matOfRows [[0,0,0], [0,0,0], [0,0,-1], [1,-1,0], [0,1,0], [0,1,0], [0,0,0], [0,0,0]]
  | 4 => matOfRows [[0,1,0], [0,0,-1], [0,0,0], [0,0,0], [1,0,0], [0,0,0], [0,0,-1], [0,0,1]]
/-- Lower `(2, 1)` integer generator blocks `B_m` for `C_8 = (3, 8, 3; 5)`. -/
def brickC8B : Fin 5 → Matrix (Fin 3) (Fin 8) ℤ
  | 0 => matOfRows [[1,-1,0,0,0,0,1,0], [0,0,0,0,0,1,-1,-1], [0,0,0,0,0,0,-1,-1]]
  | 1 => matOfRows [[-1,-1,0,0,0,0,-1,0], [0,-2,1,0,1,-1,1,-1], [0,-1,0,0,0,-1,1,0]]
  | 2 => matOfRows [[0,0,1,0,0,0,0,0], [0,1,0,0,0,1,0,1], [0,0,0,0,1,1,0,0]]
  | 3 => matOfRows [[0,0,0,0,1,0,0,0], [0,0,0,-1,0,1,0,0], [0,0,0,-1,0,0,0,-1]]
  | 4 => matOfRows [[0,0,0,1,0,1,0,-1], [0,1,0,0,0,0,0,0], [0,0,1,0,0,0,0,0]]
private def brickC8Coord : Fin 5 → Fin 8 × Fin 3
  | 0 => (0,0) | 1 => (1,0) | 2 => (2,0) | 3 => (3,0) | 4 => (4,0)
private def brickC8WPairs : Fin 8 → Fin 5 × Fin 3
  | 0 => (0,0) | 1 => (1,0) | 2 => (2,0) | 3 => (3,0) | 4 => (4,0) | 5 => (0,1) | 6 => (0,2)
  | 7 => (1,1)
private def brickC8ZTriples : Fin 3 → Fin 5 × Fin 5 × Fin 3
  | 0 => (0,0,0) | 1 => (0,0,1) | 2 => (0,0,2)
private def brickC8RZ : Matrix (Fin 3) (Fin 3) ℤ := matOfRows [[1,0,1], [0,1,-1], [0,0,-1]]
private def brickC8PsiRowIds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,
   35,36,37,38,39,40,42,43]
private def brickC8PsiRows : Fin 43 → Fin 5 × Fin 3 × Fin 3 :=
  decodePsiRows (a := 3) (c := 3) (d := 5) (by decide) (by decide) (by decide) brickC8PsiRowIds
private def brickC8RPsi0 : List (List ℤ) :=
  [[-1,-2,0,4,0,0,-4,0,0,0,-2,0,0,-4,0,0,3,1,1,-2,0,0,-3,0,0,2,0,0,2,1,-3,0,0,2,0,0,-1,1,0,0,-4,
   -1,5], [0,0,0,-3,0,0,3,0,0,0,1,0,0,1,0,0,0,0,1,1,0,0,2,0,0,-1,-1,0,-1,1,2,0,0,-1,0,0,1,0,0,0,2,
   -1,-3], [-1,-2,-1,5,-1,0,-6,0,0,-1,-2,0,0,-4,0,0,3,1,-4,-3,0,-2,-4,0,1,2,4,-1,2,-4,-3,1,-2,1,0,
   1,-2,1,-1,-1,-5,4,7], [0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,1,0,0,-1,0,0,0,0,1,0,0,-1,
   0,0,0,0,0,0,0,0,-1], [1,1,1,-1,-1,0,1,1,0,1,1,1,0,1,1,0,-1,-1,3,1,-1,0,0,3,1,0,-4,-1,-1,3,0,1,
   0,0,-1,1,0,0,1,2,2,-3,-2], [0,0,0,1,1,0,-1,-1,0,0,0,0,0,-1,-1,0,1,1,-1,0,1,1,-1,-2,-1,1,2,1,1,
   -1,-1,-1,1,1,1,-1,0,0,0,-1,-1,1,2], [1,0,1,0,0,0,1,0,0,1,0,1,0,1,0,0,-1,0,2,0,0,0,0,2,1,-1,-3,
   -1,0,2,0,0,0,0,0,1,0,0,1,2,1,-3,-1], [2,1,2,-2,-1,0,2,1,0,2,1,2,0,1,1,0,-1,-1,6,1,-1,0,0,5,2,0,
   -7,-2,-1,6,0,1,0,0,-1,2,0,0,2,4,3,-6,-3], [0,-1,0,1,1,0,-1,-1,0,0,-1,0,0,-2,-1,0,2,1,0,-1,0,0,
   -1,-1,0,1,1,0,1,0,-1,-1,0,0,1,0,0,0,0,0,-2,0,2], [0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,-1,0,1], [0,0,0,0,-1,0,-1,0,0,0,0,0,0,-1,1,0,0,-1,1,0,-1,
   0,-1,1,0,1,-1,0,0,1,-1,1,0,0,0,0,0,0,0,0,0,-1,0], [-2,-1,-2,2,1,0,-1,-1,0,-2,-1,-2,0,-1,-1,0,1,
   1,-5,-1,1,1,0,-5,-2,0,6,2,1,-5,0,-1,1,0,1,-2,0,0,-2,-4,-3,5,2]]
private def brickC8RPsi1 : List (List ℤ) :=
  [[-1,-1,-1,1,0,0,-1,0,0,-1,-1,-1,0,-1,0,0,1,0,-2,-1,0,0,0,-2,-1,0,2,0,0,-2,0,0,0,0,0,-1,0,0,-1,
   -2,-2,2,1], [0,1,0,-1,0,0,1,0,0,0,1,0,0,1,0,0,-1,0,0,1,0,0,1,0,0,-1,0,0,-1,0,1,0,0,0,0,0,0,0,0,
   0,1,0,-1], [-1,0,-1,0,0,0,-1,0,0,-1,0,-1,0,-1,0,0,1,0,-3,0,0,0,0,-2,-1,1,3,1,0,-3,0,0,0,0,0,-1,
   0,0,-1,-2,-1,3,1], [-1,0,-1,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,-3,0,0,0,0,-2,-1,0,3,1,0,-3,0,0,0,
   0,0,-1,0,0,-1,-2,0,3,0], [0,-1,0,2,1,0,-1,0,0,0,-1,0,0,-1,0,0,1,1,1,-1,0,0,0,0,0,0,0,0,1,1,-1,
   -1,0,1,0,0,-1,0,0,1,-2,-1,2], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,1,0,
   0,0,0,0,0,0,0,0,0,0,-1,0], [-1,0,-1,0,0,0,1,0,0,-1,0,-1,0,1,0,0,-1,0,-3,0,0,0,1,-2,-1,-1,3,1,0,
   -3,1,0,0,-1,0,-1,0,0,-1,-2,0,3,-1], [0,-1,0,3,0,0,-3,0,0,0,-1,0,0,-2,0,0,1,0,0,-1,0,0,-2,0,0,1,
   0,0,1,0,-2,0,0,1,0,0,-1,0,0,0,-3,0,3], [0,1,0,-2,1,0,3,0,0,0,1,0,0,2,0,0,-2,0,1,1,0,1,2,-1,-1,
   -1,0,1,0,1,1,-1,1,0,0,-1,1,0,0,0,3,-1,-3], [-1,-1,-1,2,1,0,-2,-1,0,-1,-1,-1,0,-2,-1,0,2,1,-3,
   -1,1,0,-1,-3,-1,1,4,1,1,-3,-1,-1,0,1,1,-1,0,0,-1,-2,-3,3,3], [1,1,1,-2,0,0,2,0,0,1,1,1,0,2,1,0,
   -2,-1,4,1,-1,0,2,3,1,-1,-4,-1,-1,4,1,0,0,-1,0,1,0,0,1,3,2,-4,-3], [0,0,0,-1,-1,0,0,1,0,0,0,0,0,
   0,1,0,0,-1,0,0,-1,-1,0,1,1,0,-1,-1,-1,0,0,1,-1,0,-1,1,0,0,0,0,1,0,-1]]
private def brickC8RPsi2 : List (List ℤ) :=
  [[-1,-2,-1,4,0,0,-4,0,0,-1,-2,-1,0,-4,0,0,3,1,-2,-2,0,0,-3,-2,-1,2,3,1,2,-2,-3,0,0,2,0,-1,-1,1,
   -1,-2,-4,2,5], [2,2,1,-4,0,0,2,0,0,2,2,1,0,2,0,0,-1,-1,2,2,0,0,1,2,1,0,-3,-1,-2,2,1,0,0,0,0,1,
   1,-1,1,2,4,-2,-3], [1,0,1,0,0,0,1,0,0,1,0,1,0,1,0,0,-1,0,3,0,0,0,0,2,1,-1,-3,-1,0,2,0,0,0,0,0,
   1,0,0,1,2,1,-3,-1], [-1,-1,-1,1,0,0,-1,0,0,-1,-1,-1,0,-1,0,0,1,0,-2,-1,0,0,0,-2,-1,0,2,1,0,-2,
   0,0,0,0,0,-1,0,0,-1,-2,-2,2,1], [0,1,0,-1,-1,0,1,1,0,0,1,0,0,2,1,0,-2,-1,0,1,-1,0,1,1,0,-1,-1,
   0,-1,0,1,1,0,0,-1,0,0,0,0,0,2,0,-2], [-1,-1,-1,1,1,0,-1,-1,0,-1,-1,-1,0,-2,-1,0,2,1,-2,-1,1,0,
   0,-3,-1,0,3,1,1,-2,0,-1,0,0,1,-1,0,0,-1,-2,-3,2,2], [-1,-1,0,2,-1,0,-2,1,0,-1,-1,0,0,-1,1,0,0,
   0,-2,-2,-1,-2,-1,1,1,0,2,-1,1,-2,-1,1,-2,0,-1,1,-1,1,-1,0,-1,2,2], [-1,0,-1,1,1,0,-1,-1,0,-1,0,
   -1,0,0,-1,0,0,1,-4,-1,1,0,0,-3,-1,0,5,1,1,-4,0,-1,0,0,1,-1,0,0,-1,-2,-1,4,2], [1,1,1,-1,-1,0,1,
   1,0,1,1,1,0,1,1,0,-1,-1,3,1,-1,0,0,3,1,0,-4,-1,-1,3,0,1,0,0,-1,1,0,0,1,2,3,-3,-2], [1,0,1,-1,
   -1,0,1,1,0,1,0,1,1,1,1,0,-1,-1,3,0,-1,0,0,3,1,-1,-5,-2,-1,3,0,1,0,0,-1,1,0,0,1,2,2,-4,-2], [-2,
   -1,-2,2,1,0,-1,-1,0,-2,-1,-2,0,-1,-1,0,1,1,-6,-1,1,1,0,-5,-2,0,7,2,1,-6,0,-1,0,0,1,-2,0,0,-2,
   -4,-3,6,2], [-1,0,-1,-1,0,0,1,0,0,-1,0,-1,0,0,0,0,0,0,-3,0,0,0,0,-2,-1,0,3,1,0,-3,1,0,0,-1,0,
   -1,1,0,-1,-2,1,3,-1]]
private def brickC8RPsi3 : List (List ℤ) :=
  [[0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,1,0,0,-1,0,0,0,0,1,0,0,-1,0,0,0,0,0,1,0,0,-1],
   [-1,-1,-1,1,2,0,0,0,0,-1,-1,-1,0,-1,-1,0,2,2,-3,-1,1,0,0,-3,-1,0,4,1,1,-3,0,-1,0,1,0,-1,0,0,-1,
   -2,-1,3,2], [0,-1,0,3,0,1,-3,-1,0,0,-1,0,0,-2,-1,0,2,1,0,-1,1,0,-2,0,0,1,0,0,1,0,-1,0,0,0,1,0,
   -1,0,0,0,-4,0,4], [-1,-1,-1,2,0,0,-3,-1,0,-1,-1,-1,0,-2,-2,0,2,1,-5,-1,2,0,-3,-4,-1,1,5,1,1,-5,
   -1,0,0,1,1,-1,0,0,-1,-4,-3,5,4], [2,1,2,-2,-1,0,2,1,0,2,1,2,0,1,1,0,-1,-1,6,1,-1,0,0,5,2,0,-7,
   -2,-1,6,0,1,0,0,-1,2,0,0,2,4,3,-6,-2], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [-2,-1,-2,1,0,0,-1,0,0,-2,-1,-2,0,-1,0,0,1,0,-5,-1,0,0,0,-4,
   -1,0,5,1,0,-5,0,0,0,0,0,-2,0,0,-2,-4,-2,5,1], [1,1,1,-3,-1,0,3,1,0,1,1,1,0,2,1,0,-2,-1,3,1,-1,
   0,1,3,1,-1,-4,-1,-1,3,1,1,0,-1,-1,1,1,0,1,2,4,-3,-4], [1,0,1,0,0,0,1,0,0,1,0,1,0,1,0,0,-1,0,2,
   0,0,0,0,2,1,-1,-3,-1,0,2,0,0,0,0,0,1,0,0,1,2,1,-2,-1], [-1,0,-1,-1,0,0,1,1,0,-1,0,-1,0,0,-1,0,
   1,1,-4,0,1,0,0,-3,-1,0,4,1,0,-4,1,0,0,0,0,-1,1,0,-1,-3,1,4,0], [0,-1,0,3,0,0,-3,-1,1,0,-1,0,0,
   -2,-1,0,2,1,-1,-1,1,0,-2,0,0,1,1,0,1,-1,-1,0,0,0,1,0,-1,0,0,0,-4,1,4], [-1,-1,-1,2,0,0,-3,-1,0,
   -1,-1,-1,0,-2,-1,0,2,0,-4,-1,1,0,-2,-3,-1,1,4,1,1,-4,-1,0,0,0,1,-1,0,0,-1,-3,-3,4,3]]
private def brickC8RPsiRow (idx : ℕ) : List ℤ :=
  ([brickC8RPsi0, brickC8RPsi1, brickC8RPsi2, brickC8RPsi3].getD (idx / 12) []).getD (idx % 12) []
private theorem brickC8_comm : ∀ i j, brickC8B i * brickC8A j = brickC8B j * brickC8A i := by decide
private theorem brickC8_coord :
    intCoordMatrix brickC8A brickC8Coord * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem brickC8_W :
    intWSpanMatrix brickC8A brickC8WPairs * 1 = (1 : ℤ) • (1 : Matrix _ _ ℤ) := by decide
private theorem brickC8_Z :
    intZSpanMatrix brickC8A brickC8B brickC8ZTriples * brickC8RZ = (1 : ℤ) • (1 : Matrix _ _ ℤ) :=
  by decide
private theorem brickC8_Psi_0 :
    checkPsiRange 3 8 3 5 43 brickC8A brickC8B brickC8PsiRows brickC8RPsiRow 0 15 = true := by
  decide
private theorem brickC8_Psi_1 :
    checkPsiRange 3 8 3 5 43 brickC8A brickC8B brickC8PsiRows brickC8RPsiRow 15 30 = true := by
  decide
private theorem brickC8_Psi_2 :
    checkPsiRange 3 8 3 5 43 brickC8A brickC8B brickC8PsiRows brickC8RPsiRow 30 43 = true := by
  decide
private theorem brickC8_Psi :
    intReducedCentralizerSubmatrix brickC8A brickC8B brickC8PsiRows * matOfRowFn brickC8RPsiRow =
      (1 : ℤ) • (1 : Matrix (Fin 43) (Fin 43) ℤ) := by
  refine psiCert_of_row_eq brickC8A brickC8B brickC8PsiRows brickC8RPsiRow (by decide) fun r ↦ ?_
  by_cases h0 : r.1 < 15
  · exact row_eq_of_checkPsiRange _ _ _ _ brickC8_Psi_0 r (by omega) h0
  by_cases h1 : r.1 < 30
  · exact row_eq_of_checkPsiRange _ _ _ _ brickC8_Psi_1 r (by omega) h1
  exact row_eq_of_checkPsiRange _ _ _ _ brickC8_Psi_2 r (by omega) r.2

/-- Realizability of the sharp brick `C_8 = (3, 8, 3; 5)` over every field `K`. -/
theorem isRealizableParamType_brickC8 (K : Type*) [Field K] : IsRealizableParamType K 3 8 3 5 :=
  isRealizableParamType_of_int_certificate (a := 3) (b := 8) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) brickC8A brickC8B brickC8_comm
    brickC8Coord 1 1 brickC8_coord brickC8WPairs 1 1 brickC8_W brickC8ZTriples brickC8RZ 1 brickC8_Z
    brickC8PsiRows (matOfRowFn brickC8RPsiRow) 1 brickC8_Psi
    (by simp) (by simp) (by simp) (by simp)

end BrickC8

end Papers.arxiv_2605_01387

end

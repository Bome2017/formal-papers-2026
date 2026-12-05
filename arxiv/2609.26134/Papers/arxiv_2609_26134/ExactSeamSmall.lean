module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.MomentsAndDelta
public import Papers.arxiv_2609_26134.PeelingAndMarking
public import Papers.arxiv_2609_26134.ForestEgf
import Mathlib.Tactic

/-!
# Exact Combinatorial Seam for Small Complete Graphs ($0 \le n \le 80$)

This module proves an exact structural dynamic-programming computation of $A(n)$, $S_c(n)$,
$S_{cc}(n)$, $S_D(n)$, $N_e(n)$, $N_{\mathrm{adj}}(n)$, and $N_{\mathrm{dis}}(n)$ for all
$0 \le n \le 80$ directly from `forestCount_recurrence`, `sumComp_recurrence`,
`sumCompFalling_recurrence`, `sumDegSq_eq_linear_forestCount_sumComp`, and the moment
identities in `MomentsAndDelta`, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Small exact values and anchors**: OEIS A001858 prefix $A(0..10)$, anchors at $n = 4$
  `((38, 14, 4, 5))` and $n = 7$ `((36961, 9193, 1763, 2251))`, and $a_4 = 19 / 8$.
* **Range certificates for $0 \le n \le 80$**: $1.647767 \le a_n$ ($2 \le n \le 80$),
  $a_n \le 5 / 2$ ($1 \le n \le 80$, strict $< 5 / 2$), $a_{80} \in (1.700555369, 1.700555370)$
  (sharp threshold $a_{80} > 17 / 10$), $\mathbf{E}[c_n] \le 2$ ($1 \le n \le 80$),
  $\mathbf{E}[c_{40}] \in (1.561838942, 1.561838943) > 1.5604$, $\mathbf{E}[c_{41}] \in
  (1.560354926, 1.560354927)$ and $\mathbf{E}[c_j] \le 1.5604$ ($41 \le j \le 80$),
  degree-square sharpness ($\mathbf{E}[D_n] < 5 n - 29 / 2$ for $7 \le n \le 23$ and
  $\mathbf{E}[D_n] \ge 5 n - 29 / 2$ for $24 \le n \le 80$).
* **Pair-count and correlation checks for $n \le 80$**: strict `ADJ_n` and monotone decreasing
  adjacent ratio (`max = 7 / 9` at `n = 3`) on $3 \le n \le 80$ with `adjRatio(80) > 0.7530`,
  strict `DIS_n` and monotone increasing disjoint ratio on $4 \le n \le 80$ with
  `disRatio(80) < 0.999846`.

The continuation to $81 \le n \le 1200$ lives in `ExactSeam`.
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

private def treeFormulaFast (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k ≤ 2 then 1 else k ^ (k - 2)

private theorem treeFormulaFast_eq (k : ℕ) : treeFormulaFast k = treeFormula k := by
  rw [treeFormulaFast, treeFormula_def]

private def pascalNextAuxS : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x :: xs => (prev + x) :: pascalNextAuxS x xs

private def pascalNextS (row : List ℕ) : List ℕ := pascalNextAuxS 0 row

private theorem pascalNextAuxS_length (prev : ℕ) (row : List ℕ) :
    (pascalNextAuxS prev row).length = row.length + 1 := by
  induction row generalizing prev <;> simp [pascalNextAuxS, *]

private theorem pascalNextAuxS_getD (prev : ℕ) (row : List ℕ) (k : ℕ) :
    (pascalNextAuxS prev row).getD k 0 =
      (if k = 0 then prev else row.getD (k - 1) 0) + row.getD k 0 := by
  induction row generalizing prev k with
  | nil => cases k <;> simp [pascalNextAuxS]
  | cons x xs ih =>
    cases k with
    | zero => simp [pascalNextAuxS]
    | succ j => simp only [pascalNextAuxS, List.getD_cons_succ, ih x j]; cases j <;> simp

private def dotWeighted (k : ℕ) : List ℕ → List ℕ → ℕ
  | c :: cs, v :: vs => c * treeFormulaFast k * v + dotWeighted (k + 1) cs vs
  | _, _ => 0

private theorem dotWeighted_eq_sum (k : ℕ) (cs vs : List ℕ) (h : cs.length = vs.length) :
    dotWeighted k cs vs =
      ∑ i ∈ Finset.range cs.length, cs.getD i 0 * treeFormula (k + i) * vs.getD i 0 := by
  induction cs generalizing k vs with
  | nil => simp [dotWeighted]
  | cons c cs ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [dotWeighted, List.length_cons, Finset.sum_range_succ', add_zero,
        List.getD_cons_zero, List.getD_cons_succ, ih (k + 1) vs h, treeFormulaFast_eq]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + (i + 1) = k + 1 + i by omega]

private theorem sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private structure SeamDPState where
  row : List ℕ
  aRev : List ℕ
  scRev : List ℕ
  sccRev : List ℕ

private def seamDPStep (st : SeamDPState) : SeamDPState :=
  let rowNext := pascalNextS st.row
  let aNext := dotWeighted 1 st.row st.aRev
  let scNext := dotWeighted 1 rowNext.tail st.aRev
  let sccNext := dotWeighted 1 rowNext.tail st.scRev
  { row := rowNext
    aRev := aNext :: st.aRev
    scRev := scNext :: st.scRev
    sccRev := sccNext :: st.sccRev }

private def seamDPState : ℕ → SeamDPState
  | 0 => { row := [1], aRev := [1], scRev := [0], sccRev := [0] }
  | n + 1 => seamDPStep (seamDPState n)

private theorem sumCompFalling_zero_nat : sumCompFalling 0 = 0 := by
  rw [sumCompFalling_def]
  refine Finset.sum_eq_zero fun F _ ↦ ?_
  have : IsEmpty F.ConnectedComponent := ⟨fun C ↦ by
    obtain ⟨v, _⟩ := C.exists_rep; exact Fin.elim0 v⟩
  simp [compCount_def]

private theorem seamDPState_inv (n : ℕ) :
    (seamDPState n).row.length = n + 1 ∧
      (∀ k, (seamDPState n).row.getD k 0 = n.choose k) ∧
      (seamDPState n).aRev.length = n + 1 ∧
      (∀ i ≤ n, (seamDPState n).aRev.getD i 0 = forestCount (n - i)) ∧
      (seamDPState n).scRev.length = n + 1 ∧
      (∀ i ≤ n, (seamDPState n).scRev.getD i 0 = sumComp (n - i)) ∧
      (seamDPState n).sccRev.length = n + 1 ∧
      (∀ i ≤ n, (seamDPState n).sccRev.getD i 0 = sumCompFalling (n - i)) := by
  induction n with
  | zero =>
    refine ⟨rfl, (fun k ↦ by cases k <;> simp [seamDPState]), rfl,
      (fun i hi ↦ by simp [Nat.le_zero.mp hi, seamDPState, forestCount_zero]),
      rfl, (fun i hi ↦ by simp [Nat.le_zero.mp hi, seamDPState, sumComp_zero]),
      rfl, (fun i hi ↦ by simp [Nat.le_zero.mp hi, seamDPState, sumCompFalling_zero_nat])⟩
  | succ n ih =>
    obtain ⟨hr_len, hr_get, ha_len, ha_get, hsc_len, hsc_get, hscc_len, hscc_get⟩ := ih
    have haNext : dotWeighted 1 (seamDPState n).row (seamDPState n).aRev =
        forestCount (n + 1) := by
      rw [dotWeighted_eq_sum 1 _ _ (hr_len.trans ha_len.symm), hr_len,
        forestCount_recurrence (by omega), sum_Icc_one_eq_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hr_get i, ha_get i (by have := Finset.mem_range.mp hi; omega)]; simp [add_comm 1 i]
    have hrNext_len : (pascalNextS (seamDPState n).row).length = n + 2 := by
      rw [pascalNextS, pascalNextAuxS_length, hr_len]
    have hrNext_get : ∀ k, (pascalNextS (seamDPState n).row).getD k 0 =
        (n + 1).choose k := fun k ↦ by
      rw [pascalNextS, pascalNextAuxS_getD]; cases k with
      | zero => rw [hr_get 0]; simp
      | succ j =>
        rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, hr_get j, hr_get (j + 1),
          Nat.choose_succ_succ, add_comm]
    have htail_len : (pascalNextS (seamDPState n).row).tail.length = n + 1 := by
      rw [List.length_tail, hrNext_len]; omega
    have htail_get : ∀ k, (pascalNextS (seamDPState n).row).tail.getD k 0 =
        (n + 1).choose (k + 1) := fun k ↦ by
      cases hpn : pascalNextS (seamDPState n).row with
      | nil => exact absurd (congrArg List.length hpn) (by simp [hrNext_len])
      | cons _ _ => simpa [hpn] using hrNext_get (k + 1)
    have hscNext : dotWeighted 1 (pascalNextS (seamDPState n).row).tail (seamDPState n).aRev =
        sumComp (n + 1) := by
      rw [dotWeighted_eq_sum 1 _ _ (htail_len.trans ha_len.symm), htail_len,
        sumComp_recurrence, sum_Icc_one_eq_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [htail_get i, ha_get i (by have := Finset.mem_range.mp hi; omega)]; simp [add_comm 1 i]
    have hsccNext : dotWeighted 1 (pascalNextS (seamDPState n).row).tail (seamDPState n).scRev =
        sumCompFalling (n + 1) := by
      rw [dotWeighted_eq_sum 1 _ _ (htail_len.trans hsc_len.symm), htail_len,
        sumCompFalling_recurrence, sum_Icc_one_eq_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [htail_get i, hsc_get i (by have := Finset.mem_range.mp hi; omega)]; simp [add_comm 1 i]
    refine ⟨hrNext_len, hrNext_get, by simp [seamDPState, seamDPStep, ha_len],
      fun i hi ↦ ?_, by simp [seamDPState, seamDPStep, hsc_len], fun i hi ↦ ?_,
      by simp [seamDPState, seamDPStep, hscc_len], fun i hi ↦ ?_⟩
    · cases i with
      | zero => simpa [seamDPState, seamDPStep] using haNext
      | succ j => simpa [seamDPState, seamDPStep,
          show n + 1 - (j + 1) = n - j by omega] using ha_get j (by omega)
    · cases i with
      | zero => simpa [seamDPState, seamDPStep] using hscNext
      | succ j => simpa [seamDPState, seamDPStep,
          show n + 1 - (j + 1) = n - j by omega] using hsc_get j (by omega)
    · cases i with
      | zero => simpa [seamDPState, seamDPStep] using hsccNext
      | succ j => simpa [seamDPState, seamDPStep,
          show n + 1 - (j + 1) = n - j by omega] using hscc_get j (by omega)

private def stateToLists (st : SeamDPState) : List (ℕ × ℕ × ℕ) :=
  (st.aRev.zip (st.scRev.zip st.sccRev)).reverse

private theorem getD_reverse_eq {α : Type*} (d : α) {l : List α} {n i : ℕ}
    (hlen : l.length = n + 1) (hi : i ≤ n) :
    l.reverse.getD i d = l.getD (n - i) d := by
  have hi_lt : i < l.reverse.length := by rw [List.length_reverse, hlen]; omega
  have hni_lt : n - i < l.length := by rw [hlen]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
    List.getElem?_eq_getElem hni_lt, Option.getD_some, List.getElem_reverse]
  congr 1; omega

private theorem getD_zip_eq {α β : Type*} (a₀ : α) (b₀ : β) (xs : List α) (ys : List β)
    (i : ℕ) (h : xs.length = ys.length) (hi : i < xs.length) :
    (xs.zip ys).getD i (a₀, b₀) = (xs.getD i a₀, ys.getD i b₀) := by
  have hi2 : i < ys.length := h ▸ hi
  have hiz : i < (xs.zip ys).length := by rw [List.length_zip, ← h, min_self]; exact hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiz,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2, Option.getD_some,
    List.getElem_zip]

private def sdFrom (n a sc : ℕ) : ℕ := 8 * n * a - (2 * n + 6) * sc

private theorem sdFrom_eq_sumDegSq {n : ℕ} (hn : 1 ≤ n) :
    sdFrom n (forestCount n) (sumComp n) = sumDegSq n := by
  have h := sumDegSq_eq_linear_forestCount_sumComp hn
  have hz : ((sumDegSq n : ℕ) : ℤ) =
      8 * (n : ℤ) * (forestCount n : ℤ) - (2 * (n : ℤ) + 6) * (sumComp n : ℤ) := by
    exact_mod_cast h
  have hle : (2 * n + 6) * sumComp n ≤ 8 * n * forestCount n := by
    have hz_le : ((2 * n + 6 : ℕ) : ℤ) * (sumComp n : ℤ) ≤
        (8 * n : ℤ) * (forestCount n : ℤ) := by
      have h0 : (0 : ℤ) ≤ (sumDegSq n : ℤ) := Nat.cast_nonneg _
      push_cast; linarith
    exact_mod_cast hz_le
  rw [sdFrom]
  zify [hle]
  linarith

private def neFrom (n a sc : ℕ) : ℕ :=
  if n < 2 then 0 else (2 * (n * a - sc)) / (n * (n - 1))

private theorem neFrom_eq_edgeForestCount (n : ℕ) :
    neFrom n (forestCount n) (sumComp n) = edgeForestCount n := by
  rw [neFrom]
  split_ifs with hlt
  · exact (edgeForestCount_of_lt_two hlt).symm
  · have hn2 : 2 ≤ n := by omega
    have hden : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    rw [← mul_edgeForestCount_eq_two_mul_sub n, Nat.mul_div_cancel_left _ hden]

private def nadjFrom (n a sc sd : ℕ) : ℕ :=
  if n < 3 then 0 else (sd - 2 * (n * a - sc)) / (n * (n - 1) * (n - 2))

private theorem nadjFrom_eq_adjForestCount {n : ℕ} (hn : 1 ≤ n) :
    nadjFrom n (forestCount n) (sumComp n) (sdFrom n (forestCount n) (sumComp n)) =
      adjForestCount n := by
  rw [nadjFrom, sdFrom_eq_sumDegSq hn]
  split_ifs with hlt
  · exact (adjForestCount_of_lt_three hlt).symm
  · have hn3 : 3 ≤ n := by omega
    have hden : 0 < n * (n - 1) * (n - 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [← mul_adjForestCount_eq_sumDegSq_sub n, Nat.mul_div_cancel_left _ hden]

private def ndisFrom (n a sc scc sd : ℕ) : ℕ :=
  if n < 4 then 0 else
    4 * (n * n * a + scc + sc - 2 * n * sc + (n * a - sc) - sd) /
      (n * (n - 1) * (n - 2) * (n - 3))

private theorem ndisFrom_eq_disForestCount {n : ℕ} (hn : 1 ≤ n) :
    ndisFrom n (forestCount n) (sumComp n) (sumCompFalling n)
        (sdFrom n (forestCount n) (sumComp n)) =
      disForestCount n := by
  rw [ndisFrom, sdFrom_eq_sumDegSq hn]
  split_ifs with hlt
  · exact (disForestCount_of_lt_four hlt).symm
  · have hn4 : 4 ≤ n := by omega
    have hden : 0 < n * (n - 1) * (n - 2) * (n - 3) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hmul_dis := mul_disForestCount_eq n
    have hnum_eq :
        n * n * forestCount n + sumCompFalling n + sumComp n - 2 * n * sumComp n +
            (n * forestCount n - sumComp n) - sumDegSq n =
          (n ^ 2 * forestCount n + sumCompFalling n + sumComp n - 2 * n * sumComp n) +
            (n * forestCount n - sumComp n) - sumDegSq n := by
      rw [Nat.pow_two]
    rw [hnum_eq, ← hmul_dis, Nat.mul_div_cancel_left _ hden]

private def powBase80 (n : ℕ) : ℕ :=
  if n ≤ 2 then 1 else n ^ (n - 2)

private structure SmallCheckState where
  okA001858 : Bool
  okAnchors : Bool
  okLower : Bool
  okUpperLt52 : Bool
  okUpperA80 : Bool
  okMeanLe2 : Bool
  okMeanC40 : Bool
  okMeanC41 : Bool
  okMean41_80 : Bool
  okDegSqFail7_23 : Bool
  okDegSqGe24_80 : Bool
  okAdj3_80 : Bool
  okAdjTerm3_80 : Bool
  okAdjMono : Bool
  okAdj80Bridge : Bool
  okDis4_80 : Bool
  okDisMono : Bool
  okDis80Bridge : Bool
  prevAdjNum : ℕ
  prevAdjDen : ℕ
  prevDisNum : ℕ
  prevDisDen : ℕ

private def initSmallCheck : SmallCheckState where
  okA001858 := true
  okAnchors := true
  okLower := true
  okUpperLt52 := true
  okUpperA80 := true
  okMeanLe2 := true
  okMeanC40 := true
  okMeanC41 := true
  okMean41_80 := true
  okDegSqFail7_23 := true
  okDegSqGe24_80 := true
  okAdj3_80 := true
  okAdjTerm3_80 := true
  okAdjMono := true
  okAdj80Bridge := true
  okDis4_80 := true
  okDisMono := true
  okDis80Bridge := true
  prevAdjNum := 1
  prevAdjDen := 1
  prevDisNum := 0
  prevDisDen := 1

private def a001858Expected (n : ℕ) : ℕ :=
  [1, 1, 2, 7, 38, 291, 2932, 36961, 561948, 10026505, 205608536].getD n 0

private def checkStep (n : ℕ) (triple : ℕ × ℕ × ℕ) (st : SmallCheckState) : SmallCheckState :=
  let a := triple.1
  let sc := triple.2.1
  let scc := triple.2.2
  let sd := sdFrom n a sc
  let ne := neFrom n a sc
  let nadj := nadjFrom n a sc sd
  let ndis := ndisFrom n a sc scc sd
  let p := powBase80 n
  let okOEIS := st.okA001858 && (if n ≤ 10 then a == a001858Expected n else true)
  let okAnc := st.okAnchors &&
    (if n == 4 then a == 38 && ne == 14 && nadj == 4 && ndis == 5 else true) &&
    (if n == 7 then a == 36961 && ne == 9193 && nadj == 1763 && ndis == 2251 else true)
  let okLo := st.okLower &&
    (if 2 ≤ n then 1647767 * p ≤ 10 ^ 6 * a else true)
  let okUp := st.okUpperLt52 &&
    (if 1 ≤ n then 2 * a < 5 * p && (if n == 4 then 8 * a == 19 * p else true) else true)
  let okA80 := st.okUpperA80 &&
    (if n == 80 then 1700555369 * p < 10 ^ 9 * a && 10 ^ 9 * a < 1700555370 * p else true)
  let okM2 := st.okMeanLe2 && (if 1 ≤ n then sc ≤ 2 * a else true)
  let okC40 := st.okMeanC40 &&
    (if n == 40 then 1561838942 * a < 10 ^ 9 * sc && 10 ^ 9 * sc < 1561838943 * a else true)
  let okC41 := st.okMeanC41 &&
    (if n == 41 then 1560354926 * a < 10 ^ 9 * sc && 10 ^ 9 * sc < 1560354927 * a else true)
  let okM41 := st.okMean41_80 && (if 41 ≤ n then 10 ^ 4 * sc ≤ 15604 * a else true)
  let okD7 := st.okDegSqFail7_23 &&
    (if 7 ≤ n && n ≤ 23 then 2 * sd < (10 * n - 29) * a else true)
  let okD24 := st.okDegSqGe24_80 &&
    (if 24 ≤ n then (10 * n - 29) * a ≤ 2 * sd else true)
  let adjNum := nadj * a
  let adjDen := ne ^ 2
  let disNum := ndis * a
  let disDen := ne ^ 2
  let okAdj := st.okAdj3_80 && (if 3 ≤ n then adjNum < adjDen else true)
  let okAdjT := st.okAdjTerm3_80 && (if 3 ≤ n then 2 * (n - 2) * nadj < 3 * ne else true)
  let okAdjM := st.okAdjMono &&
    (if 4 ≤ n then adjNum * st.prevAdjDen < st.prevAdjNum * adjDen else true)
  let okAdj80 := st.okAdj80Bridge &&
    (if n == 80 then 7530 * adjDen < 10 ^ 4 * adjNum else true)
  let okDis := st.okDis4_80 && (if 4 ≤ n then disNum < disDen else true)
  let okDisM := st.okDisMono &&
    (if 5 ≤ n then st.prevDisNum * disDen < disNum * st.prevDisDen else true)
  let okDis80 := st.okDis80Bridge &&
    (if n == 80 then 10 ^ 6 * disNum < 999846 * disDen else true)
  { okA001858 := okOEIS
    okAnchors := okAnc
    okLower := okLo
    okUpperLt52 := okUp
    okUpperA80 := okA80
    okMeanLe2 := okM2
    okMeanC40 := okC40
    okMeanC41 := okC41
    okMean41_80 := okM41
    okDegSqFail7_23 := okD7
    okDegSqGe24_80 := okD24
    okAdj3_80 := okAdj
    okAdjTerm3_80 := okAdjT
    okAdjMono := okAdjM
    okAdj80Bridge := okAdj80
    okDis4_80 := okDis
    okDisMono := okDisM
    okDis80Bridge := okDis80
    prevAdjNum := if 3 ≤ n then adjNum else st.prevAdjNum
    prevAdjDen := if 3 ≤ n then adjDen else st.prevAdjDen
    prevDisNum := if 4 ≤ n then disNum else st.prevDisNum
    prevDisDen := if 4 ≤ n then disDen else st.prevDisDen }

private def foldSmallCheck : ℕ → List (ℕ × ℕ × ℕ) → SmallCheckState → SmallCheckState
  | _, [], st => st
  | n, x :: xs, st => foldSmallCheck (n + 1) xs (checkStep n x st)

private def allSmallChecksOk (st : SmallCheckState) : Bool :=
  st.okA001858 && st.okAnchors && st.okLower && st.okUpperLt52 && st.okUpperA80 &&
    st.okMeanLe2 && st.okMeanC40 && st.okMeanC41 && st.okMean41_80 &&
    st.okDegSqFail7_23 && st.okDegSqGe24_80 && st.okAdj3_80 && st.okAdjTerm3_80 &&
    st.okAdjMono && st.okAdj80Bridge && st.okDis4_80 && st.okDisMono && st.okDis80Bridge

private def runSmallSeamCheck : Bool :=
  let list := stateToLists (seamDPState 80)
  let st := foldSmallCheck 0 list initSmallCheck
  list.length == 81 && allSmallChecksOk st

private theorem smallSeam_kernel_ok : runSmallSeamCheck = true := by
  exact Eq.refl true

private def InvCheckAt (n : ℕ) (st : SmallCheckState) : Prop :=
  (st.okA001858 = true → ∀ m < n, m ≤ 10 → forestCount m = a001858Expected m) ∧
  (st.okAnchors = true →
    ((4 < n → forestCount 4 = 38 ∧ edgeForestCount 4 = 14 ∧ adjForestCount 4 = 4 ∧
        disForestCount 4 = 5) ∧
     (7 < n → forestCount 7 = 36961 ∧ edgeForestCount 7 = 9193 ∧ adjForestCount 7 = 1763 ∧
        disForestCount 7 = 2251))) ∧
  (st.okLower = true → ∀ m < n, 2 ≤ m →
    1647767 * powBase80 m ≤ 10 ^ 6 * forestCount m) ∧
  (st.okUpperLt52 = true → ∀ m < n, 1 ≤ m →
    2 * forestCount m < 5 * powBase80 m ∧ (m = 4 → 8 * forestCount m = 19 * powBase80 m)) ∧
  (st.okUpperA80 = true → 80 < n →
    1700555369 * powBase80 80 < 10 ^ 9 * forestCount 80 ∧
      10 ^ 9 * forestCount 80 < 1700555370 * powBase80 80) ∧
  (st.okMeanLe2 = true → ∀ m < n, 1 ≤ m → sumComp m ≤ 2 * forestCount m) ∧
  (st.okMeanC40 = true → 40 < n →
    1561838942 * forestCount 40 < 10 ^ 9 * sumComp 40 ∧
      10 ^ 9 * sumComp 40 < 1561838943 * forestCount 40) ∧
  (st.okMeanC41 = true → 41 < n →
    1560354926 * forestCount 41 < 10 ^ 9 * sumComp 41 ∧
      10 ^ 9 * sumComp 41 < 1560354927 * forestCount 41) ∧
  (st.okMean41_80 = true → ∀ m < n, 41 ≤ m → 10 ^ 4 * sumComp m ≤ 15604 * forestCount m) ∧
  (st.okDegSqFail7_23 = true → ∀ m < n, 7 ≤ m → m ≤ 23 →
    2 * sumDegSq m < (10 * m - 29) * forestCount m) ∧
  (st.okDegSqGe24_80 = true → ∀ m < n, 24 ≤ m →
    (10 * m - 29) * forestCount m ≤ 2 * sumDegSq m) ∧
  (st.okAdj3_80 = true → ∀ m < n, 3 ≤ m →
    adjForestCount m * forestCount m < (edgeForestCount m) ^ 2) ∧
  (st.okAdjTerm3_80 = true → ∀ m < n, 3 ≤ m →
    2 * (m - 2) * adjForestCount m < 3 * edgeForestCount m) ∧
  (st.okAdjMono = true →
    (3 < n → st.prevAdjNum = adjForestCount (n - 1) * forestCount (n - 1) ∧
      st.prevAdjDen = (edgeForestCount (n - 1)) ^ 2) ∧
    ∀ m, 4 ≤ m → m < n →
      adjForestCount m * forestCount m * (edgeForestCount (m - 1)) ^ 2 <
        adjForestCount (m - 1) * forestCount (m - 1) * (edgeForestCount m) ^ 2) ∧
  (st.okAdj80Bridge = true → 80 < n →
    7530 * (edgeForestCount 80) ^ 2 < 10 ^ 4 * (adjForestCount 80 * forestCount 80)) ∧
  (st.okDis4_80 = true → ∀ m < n, 4 ≤ m →
    disForestCount m * forestCount m < (edgeForestCount m) ^ 2) ∧
  (st.okDisMono = true →
    (4 < n → st.prevDisNum = disForestCount (n - 1) * forestCount (n - 1) ∧
      st.prevDisDen = (edgeForestCount (n - 1)) ^ 2) ∧
    ∀ m, 5 ≤ m → m < n →
      disForestCount (m - 1) * forestCount (m - 1) * (edgeForestCount m) ^ 2 <
        disForestCount m * forestCount m * (edgeForestCount (m - 1)) ^ 2) ∧
  (st.okDis80Bridge = true → 80 < n →
    10 ^ 6 * (disForestCount 80 * forestCount 80) < 999846 * (edgeForestCount 80) ^ 2)

private theorem invCheckAt_zero : InvCheckAt 0 initSmallCheck := by
  refine ⟨fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ ↦ ⟨fun hm ↦ absurd hm (by omega), fun hm ↦ absurd hm (by omega)⟩,
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ hm ↦ absurd hm (by omega),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ hm ↦ absurd hm (by omega),
    fun _ hm ↦ absurd hm (by omega),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ _ hm _ _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ ↦ ⟨fun hm ↦ absurd hm (by omega), fun _ _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩,
    fun _ hm ↦ absurd hm (by omega),
    fun _ _ hm _ ↦ absurd hm (Nat.not_lt_zero _),
    fun _ ↦ ⟨fun hm ↦ absurd hm (by omega), fun _ _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩,
    fun _ hm ↦ absurd hm (by omega)⟩

private theorem checkStep_preserves {n : ℕ} {st : SmallCheckState}
    (hinv : InvCheckAt n st) (x : ℕ × ℕ × ℕ)
    (hx : x = (forestCount n, sumComp n, sumCompFalling n)) :
    InvCheckAt (n + 1) (checkStep n x st) := by
  subst hx
  rcases hinv with ⟨hOEIS, hAnc, hLo, hUp, hA80, hM2, hC40, hC41, hM41, hD7, hD24,
    hAdj, hAdjT, hAdjM, hAdj80, hDis, hDisM, hDis80⟩
  dsimp only [checkStep]
  have hsd_eq : ∀ (hn1 : 1 ≤ n),
      sdFrom n (forestCount n) (sumComp n) = sumDegSq n := fun hn1 ↦ sdFrom_eq_sumDegSq hn1
  have hne_eq : neFrom n (forestCount n) (sumComp n) = edgeForestCount n :=
    neFrom_eq_edgeForestCount n
  have hnadj_eq : ∀ (hn1 : 1 ≤ n),
      nadjFrom n (forestCount n) (sumComp n) (sdFrom n (forestCount n) (sumComp n)) =
        adjForestCount n := fun hn1 ↦ nadjFrom_eq_adjForestCount hn1
  have hndis_eq : ∀ (hn1 : 1 ≤ n),
      ndisFrom n (forestCount n) (sumComp n) (sumCompFalling n)
          (sdFrom n (forestCount n) (sumComp n)) = disForestCount n :=
    fun hn1 ↦ ndisFrom_eq_disForestCount hn1
  have b_and : ∀ b₁ b₂ : Bool, (b₁ && b₂) = true → b₁ = true ∧ b₂ = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hb m hm hm10
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hOEIS hb1 m hlt hm10
    · simpa [hm10] using hb2
  · intro hb
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    obtain ⟨hb1a, hb1b⟩ := b_and _ _ hb1
    refine ⟨fun h4 ↦ ?_, fun h7 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h4 with hlt | heq
      · exact (hAnc hb1a).1 hlt
      · have hn4 : n = 4 := by omega
        subst hn4
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb1b
        rw [hne_eq, hnadj_eq (by omega), hndis_eq (by omega)] at hb1b
        exact ⟨hb1b.1.1.1, hb1b.1.1.2, hb1b.1.2, hb1b.2⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with hlt | heq
      · exact (hAnc hb1a).2 hlt
      · have hn7 : n = 7 := by omega
        subst hn7
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2
        rw [hne_eq, hnadj_eq (by omega), hndis_eq (by omega)] at hb2
        exact ⟨hb2.1.1.1, hb2.1.1.2, hb2.1.2, hb2.2⟩
  · intro hb m hm hm2
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hLo hb1 m hlt hm2
    · simpa [hm2] using hb2
  · intro hb m hm hm1
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hUp hb1 m hlt hm1
    · simp only [hm1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb2
      refine ⟨hb2.1, fun hm4 ↦ by subst hm4; simpa using hb2.2⟩
  · intro hb h80
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp h80 with hlt | heq
    · exact hA80 hb1 hlt
    · have hn80 : n = 80 := by omega
      subst hn80
      simpa using hb2
  · intro hb m hm hm1
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hM2 hb1 m hlt hm1
    · simpa [hm1] using hb2
  · intro hb h40
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp h40 with hlt | heq
    · exact hC40 hb1 hlt
    · have hn40 : n = 40 := by omega
      subst hn40
      simpa using hb2
  · intro hb h41
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp h41 with hlt | heq
    · exact hC41 hb1 hlt
    · have hn41 : n = 41 := by omega
      subst hn41
      simpa using hb2
  · intro hb m hm hm41
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hM41 hb1 m hlt hm41
    · simpa [hm41] using hb2
  · intro hb m hm hm7 hm23
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hD7 hb1 m hlt hm7 hm23
    · rw [hsd_eq (by omega)] at hb2
      simpa [hm7, hm23] using hb2
  · intro hb m hm hm24
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hD24 hb1 m hlt hm24
    · rw [hsd_eq (by omega)] at hb2
      simpa [hm24] using hb2
  · intro hb m hm hm3
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hAdj hb1 m hlt hm3
    · rw [hne_eq, hnadj_eq (by omega)] at hb2
      simpa [hm3] using hb2
  · intro hb m hm hm3
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hAdjT hb1 m hlt hm3
    · rw [hne_eq, hnadj_eq (by omega)] at hb2
      simpa [hm3] using hb2
  · intro hb
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    refine ⟨fun h3 ↦ ?_, fun m hm4 hmn ↦ ?_⟩
    · have hn3 : 3 ≤ n := by omega
      simp only [hn3, ↓reduceIte, hne_eq, hnadj_eq (by omega), Nat.add_sub_cancel, true_and]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact (hAdjM hb1).2 m hm4 hlt
      · have hprev := (hAdjM hb1).1 (by omega : 3 < m)
        simp only [show 4 ≤ m by omega, ↓reduceIte, decide_eq_true_eq] at hb2
        rw [hne_eq, hnadj_eq (by omega), hprev.1, hprev.2] at hb2
        exact hb2
  · intro hb h80
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp h80 with hlt | heq
    · exact hAdj80 hb1 hlt
    · have hn80 : n = 80 := by omega
      subst hn80
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hb2
      rw [hne_eq, hnadj_eq (by omega)] at hb2
      exact hb2
  · intro hb m hm hm4
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hDis hb1 m hlt hm4
    · rw [hne_eq, hndis_eq (by omega)] at hb2
      simpa [hm4] using hb2
  · intro hb
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    refine ⟨fun h4 ↦ ?_, fun m hm5 hmn ↦ ?_⟩
    · have hn4 : 4 ≤ n := by omega
      simp only [hn4, ↓reduceIte, hne_eq, hndis_eq (by omega), Nat.add_sub_cancel, true_and]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact (hDisM hb1).2 m hm5 hlt
      · have hprev := (hDisM hb1).1 (by omega : 4 < m)
        simp only [show 5 ≤ m by omega, ↓reduceIte, decide_eq_true_eq] at hb2
        rw [hne_eq, hndis_eq (by omega), hprev.1, hprev.2] at hb2
        exact hb2
  · intro hb h80
    obtain ⟨hb1, hb2⟩ := b_and _ _ hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp h80 with hlt | heq
    · exact hDis80 hb1 hlt
    · have hn80 : n = 80 := by omega
      subst hn80
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hb2
      rw [hne_eq, hndis_eq (by omega)] at hb2
      exact hb2

private theorem foldSmallCheck_inv (xs : List (ℕ × ℕ × ℕ)) (n : ℕ) (st : SmallCheckState)
    (hinv : InvCheckAt n st)
    (hxs : ∀ i < xs.length, xs.getD i (0, 0, 0) =
      (forestCount (n + i), sumComp (n + i), sumCompFalling (n + i))) :
    InvCheckAt (n + xs.length) (foldSmallCheck n xs st) := by
  induction xs generalizing n st with
  | nil => simpa [foldSmallCheck] using hinv
  | cons x xs ih =>
    have hx : x = (forestCount n, sumComp n, sumCompFalling n) := by
      simpa using hxs 0 (by simp)
    have hstep := checkStep_preserves hinv x hx
    have hrest : ∀ i < xs.length, xs.getD i (0, 0, 0) =
        (forestCount (n + 1 + i), sumComp (n + 1 + i), sumCompFalling (n + 1 + i)) :=
      fun i hi ↦ by simpa [show n + (i + 1) = n + 1 + i by omega] using hxs (i + 1) (by simp; omega)
    simpa [foldSmallCheck, List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using
      ih (n + 1) (checkStep n x st) hstep hrest

private theorem invCheckAt_81 :
    InvCheckAt 81 (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck) := by
  obtain ⟨_, _, ha_len, ha_get, hsc_len, hsc_get, hscc_len, hscc_get⟩ := seamDPState_inv 80
  have hzip1 : ((seamDPState 80).scRev.zip (seamDPState 80).sccRev).length = 81 := by
    rw [List.length_zip, hsc_len, hscc_len, min_self]
  have hzip2 : ((seamDPState 80).aRev.zip
      ((seamDPState 80).scRev.zip (seamDPState 80).sccRev)).length = 81 := by
    rw [List.length_zip, ha_len, hzip1, min_self]
  have hlen_rev : (stateToLists (seamDPState 80)).length = 81 := by
    rw [stateToLists, List.length_reverse, hzip2]
  have hget_rev : ∀ i < (stateToLists (seamDPState 80)).length,
      (stateToLists (seamDPState 80)).getD i (0, 0, 0) =
        (forestCount (0 + i), sumComp (0 + i), sumCompFalling (0 + i)) := fun i hi ↦ by
    rw [hlen_rev] at hi
    rw [stateToLists, getD_reverse_eq _ hzip2 (by omega),
      getD_zip_eq _ _ _ _ (80 - i) (ha_len.trans hzip1.symm) (by omega),
      getD_zip_eq _ _ _ _ (80 - i) (hsc_len.trans hscc_len.symm) (by omega),
      ha_get (80 - i) (by omega), hsc_get (80 - i) (by omega), hscc_get (80 - i) (by omega)]
    simp [show 80 - (80 - i) = i by omega]
  simpa [hlen_rev] using
    foldSmallCheck_inv (stateToLists (seamDPState 80)) 0 initSmallCheck invCheckAt_zero hget_rev

private theorem smallCheckState_all_ok :
    allSmallChecksOk (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck) = true := by
  have h := smallSeam_kernel_ok
  rw [runSmallSeamCheck, Bool.and_eq_true] at h
  exact h.2

private theorem powBase80_cast {n : ℕ} (hn : 1 ≤ n) :
    (powBase80 n : ℝ) = (n : ℝ) ^ ((n : ℤ) - 2) := by
  rw [powBase80]
  by_cases hn2 : n ≤ 2
  · have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> norm_num
  · have hexp : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
    simp only [hn2, ↓reduceIte, hexp, zpow_natCast, Nat.cast_pow]

private theorem powBase80_pos (n : ℕ) : 0 < (powBase80 n : ℝ) := by
  rw [powBase80]
  by_cases h : n ≤ 2
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (by omega)) _

/-- Exact verification of OEIS A001858 entries $A(0..10)$. -/
theorem forestCount_oeis_head :
    (forestCount 0, forestCount 1, forestCount 2, forestCount 3, forestCount 4,
      forestCount 5, forestCount 6, forestCount 7, forestCount 8, forestCount 9,
      forestCount 10) =
      (1, 1, 2, 7, 38, 291, 2932, 36961, 561948, 10026505, 205608536) := by
  have h := invCheckAt_81.1
  have hb : (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okA001858 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hget := h hb
  refine Prod.ext (hget 0 (by omega) (by omega)) (Prod.ext (hget 1 (by omega) (by omega))
    (Prod.ext (hget 2 (by omega) (by omega)) (Prod.ext (hget 3 (by omega) (by omega))
    (Prod.ext (hget 4 (by omega) (by omega)) (Prod.ext (hget 5 (by omega) (by omega))
    (Prod.ext (hget 6 (by omega) (by omega)) (Prod.ext (hget 7 (by omega) (by omega))
    (Prod.ext (hget 8 (by omega) (by omega)) (Prod.ext (hget 9 (by omega) (by omega))
    (hget 10 (by omega) (by omega)))))))))))

/-- Published exact anchor values at $n = 4$ and $n = 7$. -/
theorem forest_anchors_four_seven :
    (forestCount 4 = 38 ∧ edgeForestCount 4 = 14 ∧ adjForestCount 4 = 4 ∧
        disForestCount 4 = 5) ∧
      (forestCount 7 = 36961 ∧ edgeForestCount 7 = 9193 ∧ adjForestCount 7 = 1763 ∧
        disForestCount 7 = 2251) := by
  have h := invCheckAt_81.2.1
  have hb : (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okAnchors = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have ⟨h4, h7⟩ := h hb
  exact ⟨h4 (by omega), h7 (by omega)⟩

/-- Exact lower bound $1.647767 \le a_n$ for all $2 \le n \le 80$. -/
theorem normForestCount_ge_small {n : ℕ} (hn2 : 2 ≤ n) (hn80 : n ≤ 80) :
    (1647767 / 10 ^ 6 : ℝ) ≤ normForestCount n := by
  have hb : (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okLower = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnat := invCheckAt_81.2.2.1 hb n (by omega) hn2
  have hr : (1647767 : ℝ) * (powBase80 n : ℝ) ≤ 10 ^ 6 * (forestCount n : ℝ) := by
    exact_mod_cast hnat
  rw [normForestCount_def, ← powBase80_cast (by omega), le_div_iff₀ (powBase80_pos n)]
  linarith

/-- Strict upper bound $a_n < 5 / 2$ for all $1 \le n \le 80$, and exact maximum $a_4 = 19 / 8$. -/
theorem normForestCount_lt_five_halves_small {n : ℕ} (hn1 : 1 ≤ n) (hn80 : n ≤ 80) :
    normForestCount n < 5 / 2 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okUpperLt52 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnat := (invCheckAt_81.2.2.2.1 hb n (by omega) hn1).1
  have hr : 2 * (forestCount n : ℝ) < 5 * (powBase80 n : ℝ) := by exact_mod_cast hnat
  rw [normForestCount_def, ← powBase80_cast hn1, div_lt_iff₀ (powBase80_pos n)]
  linarith

/-- Exact value $a_4 = 19 / 8$ (`\label{cor:52}`, `\label{comp:vals}`). -/
theorem normForestCount_four_eq : normForestCount 4 = 19 / 8 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okUpperLt52 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnat := (invCheckAt_81.2.2.2.1 hb 4 (by omega) (by omega)).2 rfl
  have hr : 8 * (forestCount 4 : ℝ) = 19 * (powBase80 4 : ℝ) := by exact_mod_cast hnat
  rw [normForestCount_def, ← powBase80_cast (by omega), div_eq_iff (powBase80_pos 4).ne']
  linarith

/-- Exact nine-decimal enclosure and threshold sharpness at $n = 80$:
$1.700555369 < a_{80} < 1.700555370$ and hence $17 / 10 < a_{80}$ (`\label{thm:U}`,
`\label{comp:vals}`). -/
theorem normForestCount_eighty_bounds :
    (1700555369 / 10 ^ 9 : ℝ) < normForestCount 80 ∧
      normForestCount 80 < 1700555370 / 10 ^ 9 ∧ (17 / 10 : ℝ) < normForestCount 80 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okUpperA80 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have ⟨h1, h2⟩ := invCheckAt_81.2.2.2.2.1 hb (by omega)
  have h1r : (1700555369 : ℝ) * (powBase80 80 : ℝ) < 10 ^ 9 * (forestCount 80 : ℝ) := by
    exact_mod_cast h1
  have h2r : 10 ^ 9 * (forestCount 80 : ℝ) < (1700555370 : ℝ) * (powBase80 80 : ℝ) := by
    exact_mod_cast h2
  rw [normForestCount_def, ← powBase80_cast (by omega), lt_div_iff₀ (powBase80_pos 80),
    div_lt_iff₀ (powBase80_pos 80)]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lt_div_iff₀ (powBase80_pos 80)]; linarith

/-- Uniform upper bound $\mathbf{E}[c_n] \le 2$ for all $1 \le n \le 80$. -/
theorem meanComp_le_two_small {n : ℕ} (hn1 : 1 ≤ n) (hn80 : n ≤ 80) : meanComp n ≤ 2 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okMeanLe2 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnat := invCheckAt_81.2.2.2.2.2.1 hb n (by omega) hn1
  have hr : (sumComp n : ℝ) ≤ 2 * (forestCount n : ℝ) := by exact_mod_cast hnat
  rw [meanComp_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith

/-- Exact nine-decimal enclosure for $\mathbf{E}[c_{40}]$ showing threshold sharpness at $K = 40$:
$1.561838942 < \mathbf{E}[c_{40}] < 1.561838943$ and $1.5604 < \mathbf{E}[c_{40}]$
(`\label{cor:M}`, `\label{comp:vals}`). -/
theorem meanComp_forty_bounds :
    (1561838942 / 10 ^ 9 : ℝ) < meanComp 40 ∧ meanComp 40 < 1561838943 / 10 ^ 9 ∧
      (15604 / 10 ^ 4 : ℝ) < meanComp 40 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okMeanC40 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.1.2
  have ⟨h1, h2⟩ := invCheckAt_81.2.2.2.2.2.2.1 hb (by omega)
  have h1r : (1561838942 : ℝ) * (forestCount 40 : ℝ) < 10 ^ 9 * (sumComp 40 : ℝ) := by
    exact_mod_cast h1
  have h2r : 10 ^ 9 * (sumComp 40 : ℝ) < (1561838943 : ℝ) * (forestCount 40 : ℝ) := by
    exact_mod_cast h2
  have hA : (0 : ℝ) < (forestCount 40 : ℝ) := Nat.cast_pos.mpr (forestCount_pos 40)
  rw [meanComp_eq_div, lt_div_iff₀ hA, div_lt_iff₀ hA]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lt_div_iff₀ hA]; linarith

/-- Exact nine-decimal enclosure for $\mathbf{E}[c_{41}]$ (`\label{cor:M}`, `\label{comp:vals}`):
$1.560354926 < \mathbf{E}[c_{41}] < 1.560354927$. -/
theorem meanComp_forty_one_bounds :
    (1560354926 / 10 ^ 9 : ℝ) < meanComp 41 ∧ meanComp 41 < 1560354927 / 10 ^ 9 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okMeanC41 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.1.2
  have ⟨h1, h2⟩ := invCheckAt_81.2.2.2.2.2.2.2.1 hb (by omega)
  have h1r : (1560354926 : ℝ) * (forestCount 41 : ℝ) < 10 ^ 9 * (sumComp 41 : ℝ) := by
    exact_mod_cast h1
  have h2r : 10 ^ 9 * (sumComp 41 : ℝ) < (1560354927 : ℝ) * (forestCount 41 : ℝ) := by
    exact_mod_cast h2
  have hA : (0 : ℝ) < (forestCount 41 : ℝ) := Nat.cast_pos.mpr (forestCount_pos 41)
  rw [meanComp_eq_div, lt_div_iff₀ hA, div_lt_iff₀ hA]
  exact ⟨by linarith, by linarith⟩

/-- Upper bound $\mathbf{E}[c_j] \le 1.5604$ for $41 \le j \le 80$ (`\label{cor:M}`). -/
theorem meanComp_le_tail_small {j : ℕ} (hj41 : 41 ≤ j) (hj80 : j ≤ 80) :
    meanComp j ≤ 15604 / 10 ^ 4 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okMean41_80 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.1.2
  have hnat := invCheckAt_81.2.2.2.2.2.2.2.2.1 hb j (by omega) hj41
  have hr : 10 ^ 4 * (sumComp j : ℝ) ≤ (15604 : ℝ) * (forestCount j : ℝ) := by exact_mod_cast hnat
  rw [meanComp_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (forestCount_pos j))]
  linarith

/-- Sharpness of Theorem 6.1 (`\label{thm:D}`): $\mathbf{E}[D_n] < 5 n - 29 / 2$ for every
$7 \le n \le 23$. -/
theorem meanDegSq_lt_of_seven_le_le_twentyThree {n : ℕ} (hn7 : 7 ≤ n) (hn23 : n ≤ 23) :
    meanDegSq n < 5 * (n : ℝ) - 29 / 2 := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okDegSqFail7_23 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.1.2
  have hnat := invCheckAt_81.2.2.2.2.2.2.2.2.2.1 hb n (by omega) hn7 hn23
  have hr : 2 * (sumDegSq n : ℝ) < (10 * (n : ℝ) - 29) * (forestCount n : ℝ) := by
    have hlt : 2 * (sumDegSq n : ℝ) < ((10 * n - 29 : ℕ) : ℝ) * (forestCount n : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 29 ≤ 10 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hlt
  rw [meanDegSq_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith

/-- Degree-square lower bound $\mathbf{E}[D_n] \ge 5 n - 29 / 2$ for $24 \le n \le 80$. -/
theorem meanDegSq_ge_small {n : ℕ} (hn24 : 24 ≤ n) (hn80 : n ≤ 80) :
    5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okDegSqGe24_80 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.1.2
  have hnat := invCheckAt_81.2.2.2.2.2.2.2.2.2.2.1 hb n (by omega) hn24
  have hr : (10 * (n : ℝ) - 29) * (forestCount n : ℝ) ≤ 2 * (sumDegSq n : ℝ) := by
    have hle : ((10 * n - 29 : ℕ) : ℝ) * (forestCount n : ℝ) ≤ 2 * (sumDegSq n : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 29 ≤ 10 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hle
  rw [meanDegSq_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith

/-- Strict adjacent-orbit negative correlation for $3 \le n \le 80$ (`\label{comp:seam}`). -/
theorem strictAdjOrbitIneq_small {n : ℕ} (hn3 : 3 ≤ n) (hn80 : n ≤ 80) :
    StrictAdjOrbitIneq n := by
  have hb :
      (foldSmallCheck 0 (stateToLists (seamDPState 80)) initSmallCheck).okAdj3_80 = true := by
    have ha := smallCheckState_all_ok
    simp only [allSmallChecksOk, Bool.and_eq_true] at ha
    exact ha.1.1.1.1.1.1.2
  exact strictAdjOrbitIneq_iff.mpr (invCheckAt_81.2.2.2.2.2.2.2.2.2.2.2.1 hb n (by omega) hn3)

/-- Monotone decreasing adjacent correlation ratio on $3 \le m \le 80$, and bridge bound
`adjRatio(80) > 7530 / 10000`. -/
theorem adjRatio_strict_anti_small :
    (∀ m, 4 ≤ m → m ≤ 80 →
      adjForestCount m * forestCount m * (edgeForestCount (m - 1)) ^ 2 <
        adjForestCount (m - 1) * forestCount (m - 1) * (edgeForestCount m) ^ 2) ∧
      7530 * (edgeForestCount 80) ^ 2 < 10 ^ 4 * (adjForestCount 80 * forestCount 80) := by
  have ha := smallCheckState_all_ok
  simp only [allSmallChecksOk, Bool.and_eq_true] at ha
  refine ⟨fun m hm4 hm80 ↦
      (invCheckAt_81.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.1.1.1.1.2).2 m hm4 (by omega),
    invCheckAt_81.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.1.1.1.2 (by omega)⟩

/-- Strict disjoint-orbit negative correlation for $4 \le n \le 80$ (`\label{comp:seam}`). -/
theorem strictDisOrbitIneq_small {n : ℕ} (hn4 : 4 ≤ n) (hn80 : n ≤ 80) :
    StrictDisOrbitIneq n := by
  have ha := smallCheckState_all_ok
  simp only [allSmallChecksOk, Bool.and_eq_true] at ha
  exact strictDisOrbitIneq_iff.mpr
    (invCheckAt_81.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.1.1.2 n (by omega) hn4)

/-- Monotone increasing disjoint correlation ratio on $4 \le m \le 80$, and bridge bound
`disRatio(80) < 999846 / 1000000`. -/
theorem disRatio_strict_mono_small :
    (∀ m, 5 ≤ m → m ≤ 80 →
      disForestCount (m - 1) * forestCount (m - 1) * (edgeForestCount m) ^ 2 <
        disForestCount m * forestCount m * (edgeForestCount (m - 1)) ^ 2) ∧
      10 ^ 6 * (disForestCount 80 * forestCount 80) < 999846 * (edgeForestCount 80) ^ 2 := by
  have ha := smallCheckState_all_ok
  simp only [allSmallChecksOk, Bool.and_eq_true] at ha
  exact ⟨fun m hm5 hm80 ↦
      (invCheckAt_81.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.1.2).2 m hm5 (by omega),
    invCheckAt_81.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ha.2 (by omega)⟩

end Papers.arxiv_2609_26134

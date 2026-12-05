module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.StringsAndSpots

/-!
# Block Insertion into Spots, Multiplicity Vectors, and Injectivity

Formalizes `repeatPair`, `multAtSpot`, the multiplicity vector correspondence `multOfQ` /
`ofMultOfQ` for $Q_a(\lambda)$, gap-wise block insertion `insertSpots`, canonical-word and
highest-weight preservation under `insertSpots`, prefix/suffix splitting API (`insertAbove`,
`spotsAbove`, `prefBelow`), and injectivity `insertSpots_injective`. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset TauCeti NormalCrystal
open scoped BigOperators

/-! ### 1. Repeated Pairs, Spot Multiplicities, `multOfQ`, and Block Insertion -/

/-- Repeats the two-bit pair `[x, y]` `n` times. -/
def repeatPair (x y : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => x :: y :: repeatPair x y n

theorem repeatPair_def (x y : Bool) :
    repeatPair x y = fun n ↦ Nat.rec [] (fun _ acc ↦ x :: y :: acc) n := by
  funext n; induction n <;> simp [repeatPair, *]

@[simp] theorem repeatPair_zero (x y : Bool) : repeatPair x y 0 = [] := (rfl)

@[simp] theorem repeatPair_succ (x y : Bool) (n : ℕ) :
    repeatPair x y (n + 1) = x :: y :: repeatPair x y n := (rfl)

theorem repeatPair_succ_right (x y : Bool) (n : ℕ) :
    repeatPair x y (n + 1) = repeatPair x y n ++ [x, y] := by
  induction n with | zero => rfl | succ _ ih => exact congrArg (x :: y :: ·) ih

@[simp] theorem repeatPair_length (x y : Bool) (n : ℕ) :
    (repeatPair x y n).length = 2 * n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]; omega

theorem repeatPair_add (x y : Bool) (m n : ℕ) :
    repeatPair x y (m + n) = repeatPair x y m ++ repeatPair x y n := by
  induction m with | zero => simp | succ _ ih => simp [Nat.succ_add, ih]

@[simp] theorem repeatPair_eq_nil_iff {x y : Bool} {n : ℕ} :
    repeatPair x y n = [] ↔ n = 0 := by cases n <;> simp

theorem head?_repeatPair {x y : Bool} {n : ℕ} (hn : 0 < n) :
    (repeatPair x y n).head? = some x := by cases n with | zero => omega | succ _ => rfl

theorem getLast?_repeatPair {x y : Bool} {n : ℕ} (hn : 0 < n) :
    (repeatPair x y n).getLast? = some y := by
  cases n with | zero => omega | succ _ => rw [repeatPair_succ_right]; simp

theorem repeatPair_false_cons_true_false (c : ℕ) :
    false :: repeatPair true false c = repeatPair false true c ++ [false] := by
  induction c with | zero => rfl | succ _ ih => exact congrArg (false :: true :: ·) ih

theorem repeatPair_true_false_append_true (c : ℕ) :
    repeatPair true false c ++ [true] = true :: repeatPair false true c := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [repeatPair_succ, List.cons_append, List.cons_append, ih, repeatPair_succ]

theorem repeatPair_true_false_succ_eq (c : ℕ) :
    repeatPair true false (c + 1) = [true] ++ repeatPair false true c ++ [false] := by
  rw [repeatPair_succ_right, List.singleton_append]
  simpa [List.append_assoc] using congrArg (· ++ [false]) (repeatPair_true_false_append_true c)

@[simp] theorem numZeroOne_repeatPair_false_true (n : ℕ) :
    numZeroOne (repeatPair false true n) = n := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [repeatPair_succ, numZeroOne_cons_cons, hRight_false_true, numZeroOne_cons_true, ih]; omega

@[simp] theorem numZeroOne_repeatPair_true_false (n : ℕ) :
    numZeroOne (repeatPair true false n) = n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [repeatPair_true_false_succ_eq, List.append_assoc, List.singleton_append,
      numZeroOne_cons_true]
    induction n with
    | zero => simp
    | succ _ ih =>
      rw [repeatPair_succ, List.cons_append, List.cons_append, numZeroOne_cons_cons,
        hRight_false_true, numZeroOne_cons_true, ih]; omega

theorem reduceZeroOne_repeatPair_false_true_append (n : ℕ) (v : List Bool) :
    reduceZeroOne (repeatPair false true n ++ v) = reduceZeroOne v := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [repeatPair_succ, List.cons_append, List.cons_append]
    simpa [List.append_assoc] using (reduceZeroOne_middle_zero_one [] _).trans ih

theorem reduceZeroOne_middle_repeatPair_false_true (u : List Bool) (n : ℕ) (v : List Bool) :
    reduceZeroOne (u ++ repeatPair false true n ++ v) = reduceZeroOne (u ++ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := reduceZeroOne_middle_zero_one u (repeatPair false true n ++ v)
    rw [← List.append_assoc u (repeatPair false true n) v] at h1
    simpa [repeatPair_succ, List.append_assoc] using h1.trans ih

private lemma lookup_zip_eq_none_of_not_mem {α β : Type*} [BEq α] [LawfulBEq α]
    (ks : List α) (vs : List β) {k : α} (hk : k ∉ ks) : List.lookup k (ks.zip vs) = none := by
  induction ks generalizing vs with
  | nil => simp
  | cons a ks ih => cases vs with | nil => simp | cons _ vs =>
    have hne : a ≠ k := fun h ↦ hk (h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne hne.symm]
    exact ih vs fun h ↦ hk (List.mem_cons_of_mem a h)

private lemma lookup_zip_getElem {α β : Type*} [BEq α] [LawfulBEq α]
    {ks : List α} (hnodup : ks.Nodup) (vs : List β) {i : ℕ} (hi : i < ks.length) :
    List.lookup ks[i] (ks.zip vs) = vs[i]? := by
  induction ks generalizing vs i with
  | nil => simp at hi
  | cons a ks ih => cases vs with | nil => simp | cons _ vs =>
    obtain ⟨ha, hnodup'⟩ := List.nodup_cons.mp hnodup
    cases i with | zero => simp | succ i =>
      have hi' : i < ks.length := by simp at hi; omega
      have hne : ks[i]'hi' ≠ a := fun h ↦ ha (h ▸ List.getElem_mem hi')
      simp only [List.zip_cons_cons, List.lookup_cons, List.getElem_cons_succ,
        List.getElem?_cons_succ, beq_false_of_ne hne]
      exact ih hnodup' vs hi'

/-- Multiplicity assigned to `spot` in `mult` aligned with `spotsOfWord a w` (`0` if absent). -/
def multAtSpot (a : Fin 2) (w : List Bool) (mult : List ℕ) (spot : ℕ × Bool) : ℕ :=
  (List.lookup spot ((spotsOfWord a w).zip mult)).getD 0

theorem multAtSpot_def (a : Fin 2) (w : List Bool) (mult : List ℕ) (spot : ℕ × Bool) :
    multAtSpot a w mult spot = (List.lookup spot ((spotsOfWord a w).zip mult)).getD 0 := (rfl)

@[simp] theorem multAtSpot_nil (a : Fin 2) (w : List Bool) (spot : ℕ × Bool) :
    multAtSpot a w [] spot = 0 := by rw [multAtSpot_def]; cases spotsOfWord a w <;> rfl

theorem multAtSpot_eq_zero_of_not_mem {a : Fin 2} {w : List Bool} {mult : List ℕ}
    {spot : ℕ × Bool} (h : spot ∉ spotsOfWord a w) : multAtSpot a w mult spot = 0 := by
  rw [multAtSpot_def, lookup_zip_eq_none_of_not_mem _ _ h]; rfl

theorem multAtSpot_getElem_of_lt {a : Fin 2} {w : List Bool} (mult : List ℕ) {i : ℕ}
    (hi : i < (spotsOfWord a w).length) :
    multAtSpot a w mult (spotsOfWord a w)[i] = mult[i]?.getD 0 := by
  rw [multAtSpot_def, lookup_zip_getElem (spotsOfWord_nodup a w) mult hi]

theorem multAtSpot_getElem {a : Fin 2} {w : List Bool} {mult : List ℕ}
    (hm : mult.length = (spotsOfWord a w).length) {i : ℕ} (hi : i < (spotsOfWord a w).length) :
    multAtSpot a w mult (spotsOfWord a w)[i] = mult[i]'(hm ▸ hi) := by
  rw [multAtSpot_getElem_of_lt mult hi, List.getElem?_eq_getElem (hm ▸ hi)]; rfl

@[simp] theorem multAtSpot_replicate_zero (a : Fin 2) (w : List Bool) (n : ℕ)
    (spot : ℕ × Bool) : multAtSpot a w (List.replicate n 0) spot = 0 := by
  by_cases hmem : spot ∈ spotsOfWord a w
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    rw [multAtSpot_getElem_of_lt _ hi]; by_cases hin : i < n <;> simp [hin]
  · exact multAtSpot_eq_zero_of_not_mem hmem

theorem multAtSpot_set {a : Fin 2} {w : List Bool} {mult : List ℕ} {idx : ℕ}
    (hidx : idx < (spotsOfWord a w).length) (hm : mult.length = (spotsOfWord a w).length)
    (val : ℕ) (spot : ℕ × Bool) :
    multAtSpot a w (mult.set idx val) spot =
      if spot = (spotsOfWord a w)[idx] then val else multAtSpot a w mult spot := by
  by_cases hmem : spot ∈ spotsOfWord a w
  · obtain ⟨j, hj, hspot⟩ := List.getElem_of_mem hmem
    rw [← hspot, multAtSpot_getElem (by simp [hm]) hj, multAtSpot_getElem hm hj]
    by_cases hij : idx = j
    · subst hij; simp
    · have hne : (spotsOfWord a w)[j] ≠ (spotsOfWord a w)[idx] :=
        fun h ↦ hij ((spotsOfWord_nodup a w).getElem_inj_iff.mp h).symm
      simp [List.getElem_set_ne hij, hne]
  · have hne : spot ≠ (spotsOfWord a w)[idx] := fun h ↦ hmem (h ▸ List.getElem_mem hidx)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      multAtSpot_eq_zero_of_not_mem hmem, multAtSpot_eq_zero_of_not_mem hmem]

/-- Multiplicity vector `[m_1, ..., m_M]` of part sizes `1, ..., M` in `Q`. -/
def multOfQ (M : ℕ) (Q : YoungDiagram) : List ℕ :=
  List.ofFn fun i : Fin M ↦ Q.rowMult (i.1 + 1)

theorem multOfQ_def (M : ℕ) (Q : YoungDiagram) :
    multOfQ M Q = List.ofFn fun i : Fin M ↦ Q.rowMult (i.1 + 1) := (rfl)

@[simp] theorem multOfQ_length (M : ℕ) (Q : YoungDiagram) : (multOfQ M Q).length = M := by
  simp [multOfQ_def]

@[simp] theorem multOfQ_getElem (M : ℕ) (Q : YoungDiagram) {i : ℕ}
    (hi : i < (multOfQ M Q).length) : (multOfQ M Q)[i] = Q.rowMult (i + 1) := by
  simp [multOfQ_def]

theorem multOfQ_getElem! (M : ℕ) (Q : YoungDiagram) {i : ℕ} (hi : i < M) :
    (multOfQ M Q)[i]! = Q.rowMult (i + 1) := by
  have hlt : i < (multOfQ M Q).length := by simpa using hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; simp

theorem sum_mul_multOfQ {M : ℕ} {Q : YoungDiagram} (hQ : Q.rowLen 0 ≤ M) :
    ∑ i : Fin M, (i.1 + 1) * (multOfQ M Q)[i.1]'(by simp) = Q.card := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hcol : Q.colLen 0 = 0 := by
      by_contra hne
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)); omega
    simp [card_eq_sum_range_rowLen Q le_rfl, hcol]
  rw [card_eq_sum_range_rowLen Q le_rfl]
  let g : ℕ → Fin M := fun j ↦ if hj : j < Q.colLen 0 then
    ⟨Q.rowLen j - 1, by
      have hp : 0 < Q.rowLen j := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hj)
      have := Q.rowLen_anti 0 j j.zero_le; omega⟩ else ⟨0, hM⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin M)))
    (g := g) (fun _ _ ↦ Finset.mem_univ _) Q.rowLen]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hflt : (Finset.range (Q.colLen 0)).filter (fun j ↦ g j = i) =
      (Finset.range (Q.colLen 0)).filter (fun j ↦ Q.rowLen j = i.1 + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hj, heq⟩ ↦ ⟨hj, ?_⟩, fun ⟨hj, heq⟩ ↦ ⟨hj, ?_⟩⟩
    · simp only [g, hj, ↓reduceDIte, Fin.ext_iff] at heq
      have hp : 0 < Q.rowLen j := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hj); omega
    · simp only [g, hj, ↓reduceDIte, Fin.ext_iff]; omega
  rw [multOfQ_getElem, ← show ∑ j ∈ (Finset.range (Q.colLen 0)).filter
      (fun j ↦ Q.rowLen j = i.1 + 1), Q.rowLen j = (i.1 + 1) * Q.rowMult (i.1 + 1) by
    rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2),
      Finset.sum_const, smul_eq_mul, mul_comm, ← rowMult_def]]
  exact Finset.sum_congr hflt.symm fun _ _ ↦ rfl

/-- Decreasing list of row lengths built from multiplicity vector `mult = [m_1, ..., m_M]`. -/
def rowLensOfMult (mult : List ℕ) : List ℕ :=
  (List.range mult.length).reverse.flatMap fun i ↦ List.replicate mult[i]! (i + 1)

theorem rowLensOfMult_def (mult : List ℕ) : rowLensOfMult mult =
    (List.range mult.length).reverse.flatMap fun i ↦ List.replicate mult[i]! (i + 1) := (rfl)

private lemma rowLensOfMult_pos (mult : List ℕ) : ∀ p ∈ rowLensOfMult mult, 0 < p := by
  intro p hp; rw [rowLensOfMult_def, List.mem_flatMap] at hp; obtain ⟨_, _, hp'⟩ := hp
  rw [(List.mem_replicate.mp hp').2]; exact Nat.succ_pos _

/-- `rowLensOfMult mult` is sorted in non-increasing order. -/
theorem rowLensOfMult_sortedGE (mult : List ℕ) : (rowLensOfMult mult).SortedGE := by
  refine List.Pairwise.sortedGE ?_; rw [rowLensOfMult_def, List.pairwise_flatMap]
  refine ⟨fun _ _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  have hrev : (List.range mult.length).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (List.pairwise_iff_getElem.mpr fun i j _ hj hij ↦ by
      simp only [List.getElem_range, gt_iff_lt]; exact hij)
  exact hrev.imp fun {a b} hab x hx y hy ↦ by
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]; omega

/-- Reconstructs a Young diagram `Q` from its multiplicity vector `[m_1, ..., m_M]`. -/
def ofMultOfQ (mult : List ℕ) : YoungDiagram :=
  ofRowLens (rowLensOfMult mult) (rowLensOfMult_sortedGE mult)

theorem ofMultOfQ_def (mult : List ℕ) :
    ofMultOfQ mult = ofRowLens (rowLensOfMult mult) (rowLensOfMult_sortedGE mult) := (rfl)

theorem rowLens_ofMultOfQ (mult : List ℕ) : (ofMultOfQ mult).rowLens = rowLensOfMult mult :=
  rowLens_ofRowLens_eq_self (rowLensOfMult_pos mult)

private lemma count_flatMap_replicate {l : List ℕ} (hl : l.Nodup) (f : ℕ → ℕ) (k : ℕ) :
    (l.flatMap fun i ↦ List.replicate (f i) (i + 1)).count k =
      if k - 1 ∈ l ∧ 0 < k then f (k - 1) else 0 := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.count_append, ih ht, List.count_replicate]
    by_cases hka : k = a + 1
    · subst hka; simp [ha]
    · simp only [beq_false_of_ne (Ne.symm hka), List.mem_cons]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hne : k - 1 ≠ a := by omega
        simp [hne, Nat.pos_of_ne_zero hk0]

theorem rowMult_ofMultOfQ (mult : List ℕ) (k : ℕ) :
    (ofMultOfQ mult).rowMult k = if 1 ≤ k ∧ k ≤ mult.length then mult[k - 1]! else 0 := by
  rw [rowMult_eq_count_rowLens, rowLens_ofMultOfQ, rowLensOfMult_def, Multiset.coe_count,
    count_flatMap_replicate (List.nodup_reverse.mpr List.nodup_range)]
  simp only [List.mem_reverse, List.mem_range]; split_ifs <;> [rfl; omega; omega; rfl]

@[simp] theorem rowMult_ofMultOfQ_succ (mult : List ℕ) (i : ℕ) :
    (ofMultOfQ mult).rowMult (i + 1) = if i < mult.length then mult[i]! else 0 := by
  rw [rowMult_ofMultOfQ]; split_ifs <;> [congr 1; omega; omega; rfl]

theorem ofMultOfQ_rowLen_le (mult : List ℕ) : (ofMultOfQ mult).rowLen 0 ≤ mult.length := by
  by_cases hlen : 0 < (ofMultOfQ mult).rowLens.length
  · have hm := get_rowLens ▸ List.getElem_mem hlen
    rw [rowLens_ofMultOfQ, rowLensOfMult_def, List.mem_flatMap] at hm
    obtain ⟨i, hi, hp⟩ := hm; rw [List.mem_reverse, List.mem_range] at hi
    rw [(List.mem_replicate.mp hp).2]; omega
  · rw [length_rowLens] at hlen; rw [rowLen_eq_zero_of_colLen_le (by omega)]; exact Nat.zero_le _

@[simp] theorem multOfQ_ofMultOfQ (mult : List ℕ) :
    multOfQ mult.length (ofMultOfQ mult) = mult := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [multOfQ_getElem _ _ hi₁, rowMult_ofMultOfQ_succ, ite_eq_left_iff.mpr (by omega),
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]; rfl

@[simp] theorem ofMultOfQ_multOfQ {M : ℕ} {Q : YoungDiagram} (hQ : Q.rowLen 0 ≤ M) :
    ofMultOfQ (multOfQ M Q) = Q := by
  refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
  rw [rowMult_ofMultOfQ, multOfQ_length]; split_ifs with hk
  · rw [multOfQ_getElem! M Q (by omega), Nat.sub_add_cancel hk.1]
  · rcases Nat.eq_zero_or_pos k with rfl | _
    · exact (rowMult_zero Q).symm
    · exact (rowMult_eq_zero_of_rowLen_zero_lt (lt_of_le_of_lt hQ (by omega))).symm

theorem card_ofMultOfQ (mult : List ℕ) :
    (ofMultOfQ mult).card = ∑ i : Fin mult.length, (i.1 + 1) * mult[i.1] := by
  have h := sum_mul_multOfQ (ofMultOfQ_rowLen_le mult)
  simp only [multOfQ_ofMultOfQ] at h; exact h.symm

/-- Inserted `(10)` and `(01)` blocks at gap `k` immediately to the right of `B_k`. -/
def gapPairs (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) : List Bool :=
  let c := multAtSpot a w mult (k, false)
  let d := multAtSpot a w mult (k, true)
  if bitAt a w (2 * k - 1) = false then
    repeatPair true false c ++ repeatPair false true d
  else
    repeatPair false true d ++ repeatPair true false c

theorem gapPairs_def (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    gapPairs a w mult k =
      let c := multAtSpot a w mult (k, false)
      let d := multAtSpot a w mult (k, true)
      if bitAt a w (2 * k - 1) = false then
        repeatPair true false c ++ repeatPair false true d
      else repeatPair false true d ++ repeatPair true false c := (rfl)

@[simp] theorem gapPairs_length (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    (gapPairs a w mult k).length =
      2 * (multAtSpot a w mult (k, false) + multAtSpot a w mult (k, true)) := by
  rw [gapPairs_def]; split_ifs <;> simp <;> omega

@[simp] theorem gapPairs_replicate_zero (a : Fin 2) (w : List Bool) (n k : ℕ) :
    gapPairs a w (List.replicate n 0) k = [] := by rw [gapPairs_def]; simp

/-- Recursive suffix of `insertSpots` emitting blocks `B_m, ..., B_1` and their right gaps. -/
def insertDownTo (a : Fin 2) (w : List Bool) (mult : List ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    [bitAt a w (2 * (k + 1)), bitAt a w (2 * (k + 1) - 1)] ++
      gapPairs a w mult (k + 1) ++ insertDownTo a w mult k

@[simp] theorem insertDownTo_zero (a : Fin 2) (w : List Bool) (mult : List ℕ) :
    insertDownTo a w mult 0 = [] := (rfl)

@[simp] theorem insertDownTo_succ (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    insertDownTo a w mult (k + 1) =
      [bitAt a w (2 * (k + 1)), bitAt a w (2 * (k + 1) - 1)] ++
        gapPairs a w mult (k + 1) ++ insertDownTo a w mult k := (rfl)

theorem insertDownTo_length_mod_two (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    (insertDownTo a w mult k).length % 2 = 0 := by
  induction k with | zero => simp | succ _ ih =>
    rw [insertDownTo_succ]; simp only [List.length_append, List.length_cons, List.length_nil,
      gapPairs_length]; omega

/-- Inserts `(10)` and `(01)` blocks into `w` at the spots of `spotsOfWord a w` with
multiplicities given by `mult`. -/
def insertSpots (a : Fin 2) (w : List Bool) (mult : List ℕ) : List Bool :=
  (if a.val = 1 ∧ 0 < w.length then [w[0]!] else []) ++
    gapPairs a w mult (w.length / 2 + 1) ++ insertDownTo a w mult (w.length / 2)

theorem insertSpots_def (a : Fin 2) (w : List Bool) (mult : List ℕ) :
    insertSpots a w mult =
      (if a.val = 1 ∧ 0 < w.length then [w[0]!] else []) ++
        gapPairs a w mult (w.length / 2 + 1) ++ insertDownTo a w mult (w.length / 2) := (rfl)

theorem insertSpots_length_mod_two {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val)
    (mult : List ℕ) : (insertSpots a w mult).length % 2 = a.val := by
  rw [insertSpots_def]; have hdt := insertDownTo_length_mod_two a w mult (w.length / 2)
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · simp only [Fin.val_zero] at hw ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by decide))]
    simp only [List.nil_append, List.length_append, gapPairs_length]; omega
  · have hpos : 0 < w.length := by simp at hw; omega
    simp only [Fin.val_one, true_and, hpos, ↓reduceIte, List.length_append,
      List.length_singleton, gapPairs_length] at hw ⊢; omega

private lemma bitAt_pair_append_drop (a : Fin 2) (w : List Bool) {k : ℕ}
    (hk : 2 * (k + 1) ≤ w.length) :
    [bitAt a w (2 * (k + 1)), bitAt a w (2 * (k + 1) - 1)] ++ w.drop (w.length - 2 * k) =
      w.drop (w.length - 2 * (k + 1)) := by
  have heq1 : w[w.length - (2 * (k + 1) - 1)]'(by omega) =
      w[w.length - 2 * (k + 1) + 1]'(by omega) := by congr 1; omega
  have heq2 : w.drop (w.length - 2 * k) = w.drop (w.length - 2 * (k + 1) + 1 + 1) := by
    congr 1; omega
  rw [bitAt_of_mem a w (by omega) (by omega), bitAt_of_mem a w (by omega) (by omega),
    List.cons_append, List.singleton_append, heq1, heq2,
    List.getElem_cons_drop (by omega), List.getElem_cons_drop (by omega)]

private lemma insertDownTo_replicate_zero {a : Fin 2} {w : List Bool} (n k : ℕ)
    (hk : 2 * k ≤ w.length) :
    insertDownTo a w (List.replicate n 0) k = w.drop (w.length - 2 * k) := by
  induction k with | zero => simp | succ k ih =>
    rw [insertDownTo_succ, gapPairs_replicate_zero, List.append_nil, ih (by omega)]
    exact bitAt_pair_append_drop a w hk

@[simp] theorem insertSpots_zero {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val) :
    insertSpots a w (List.replicate (spotsOfWord a w).length 0) = w := by
  rw [insertSpots_def, gapPairs_replicate_zero, List.append_nil,
    insertDownTo_replicate_zero _ _ (by omega)]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · simp only [Fin.val_zero] at hw; simp [show w.length - 2 * (w.length / 2) = 0 by omega]
  · simp only [Fin.val_one] at hw
    have hpos : 0 < w.length := by omega
    simp only [Fin.val_one, true_and, hpos, ↓reduceIte, List.singleton_append]
    rw [show w.length - 2 * (w.length / 2) = 1 by omega, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hpos]
    simpa using List.getElem_cons_drop hpos

private lemma bitAt_eq_getElem! (a : Fin 2) (w : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) : bitAt a w j = w[w.length - j]! := by
  rw [bitAt_of_mem a w hj1 hj2, getElem!_pos w (w.length - j) (by omega)]

theorem isCanonWord_insertSpots {a : Fin 2} {w : List Bool} (hcanon : IsCanonWord a w)
    (mult : List ℕ) : IsCanonWord a (insertSpots a w mult) := by
  have hwmod := ((isCanonWord_iff a w).mp hcanon).1
  have hnop := ((isCanonWord_iff a w).mp hcanon).2
  refine (isCanonWord_iff a _).mpr ⟨insertSpots_length_mod_two hwmod mult, ?_⟩
  rw [insertSpots_def]; set m := w.length / 2
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · simp only [Fin.val_zero] at hwmod ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by decide)), List.nil_append]
    have hnd : multAtSpot 0 w mult (m + 1, true) = 0 := multAtSpot_eq_zero_of_not_mem fun hm ↦
      not_isBlockSpot01_zero_top hwmod (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)
    have hgap : gapPairs 0 w mult (m + 1) =
        repeatPair true false (multAtSpot 0 w mult (m + 1, false)) := by
      rw [gapPairs_def, hnd]; dsimp only; split_ifs <;> simp
    rw [hgap]; cases multAtSpot 0 w mult (m + 1, false) with
    | succ _ => rw [repeatPair_succ]; intro ⟨_, h⟩; simp at h
    | zero =>
      rw [repeatPair_zero, List.nil_append]; rcases hm : m with _ | m'; · simp
      · have hlen : 2 ≤ w.length := by simp [m] at hwmod hm; omega
        rw [insertDownTo_succ, bitAt_eq_getElem! 0 w (by omega) (by omega),
          bitAt_eq_getElem! 0 w (by omega) (by omega),
          show w.length - 2 * (m' + 1) = 0 by simp [m] at hwmod hm; omega,
          show w.length - (2 * (m' + 1) - 1) = 1 by simp [m] at hwmod hm; omega]
        rcases w with _ | ⟨_, _ | ⟨_, v⟩⟩ <;> try (simp at hlen; done)
        intro ⟨_, ht⟩; simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        exact hnop ⟨v, ht.1 ▸ ht.2.1 ▸ rfl⟩
  · have hpos : 0 < w.length := by simp at hwmod; omega
    simp only [Fin.val_one, true_and, hpos, ↓reduceIte] at hwmod ⊢; cases h0 : w[0]! with
    | true => intro ⟨_, h⟩; simp at h
    | false =>
      have hnc : multAtSpot 1 w mult (m + 1, false) = 0 := multAtSpot_eq_zero_of_not_mem fun hm ↦
        by have ht := (isBlockSpot10_one_top_iff hwmod).mp
             (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)
           rw [h0] at ht; exact Bool.false_ne_true ht.2.1
      have hb1 : bitAt 1 w (2 * (m + 1) - 1) = false := by
        rw [bitAt_eq_getElem! 1 w (by omega) (by omega),
          show w.length - (2 * (m + 1) - 1) = 0 by omega, h0]
      rw [gapPairs_def, hnc, hb1]; dsimp only
      rw [ite_eq_left rfl, repeatPair_zero, List.nil_append]
      cases multAtSpot 1 w mult (m + 1, true) with
      | succ _ => rw [repeatPair_succ]; intro ⟨_, h⟩; simp at h
      | zero =>
        rw [repeatPair_zero, List.append_nil]; rcases hm : m with _ | m'; · simp
        · have hlen : 2 ≤ w.length := by simp [m] at hwmod hm; omega
          rw [insertDownTo_succ, bitAt_eq_getElem! 1 w (by omega) (by omega),
            show w.length - 2 * (m' + 1) = 1 by simp [m] at hwmod hm; omega]
          rcases w with _ | ⟨_, _ | ⟨_, v⟩⟩ <;> try (simp at hlen; done)
          simp only [List.getElem!_cons_zero] at h0
          intro ⟨_, ht⟩; simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
          exact hnop ⟨v, h0 ▸ ht.2.1 ▸ rfl⟩

/-! ### 1b. Prefix/Suffix Splits, Crystal Reduction, and Highest-Weight Preservation -/

/-- Optional leading parity-1 bit left of the topmost insertion gap. -/
def l0Prefix (a : Fin 2) (w : List Bool) : List Bool :=
  if a.val = 1 ∧ 0 < w.length then [w[0]!] else []

theorem l0Prefix_def (a : Fin 2) (w : List Bool) :
    l0Prefix a w = if a.val = 1 ∧ 0 < w.length then [w[0]!] else [] := (rfl)

theorem l0Prefix_eq_take {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val) :
    l0Prefix a w = w.take (w.length - 2 * (w.length / 2)) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · simp [l0Prefix_def, show w.length - 2 * (w.length / 2) = 0 by simp at hw; omega]
  · rcases w with _ | ⟨x, xs⟩; · simp at hw
    · have hlen : (x :: xs).length - 2 * ((x :: xs).length / 2) = 1 := by simp at hw ⊢; omega
      rw [hlen, l0Prefix_def]; simp

/-- Portion of `insertDownTo a w mult j` emitted for blocks strictly above gap `k`. -/
def insertAbove (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) : ℕ → List Bool
  | 0 => []
  | j + 1 => if j + 1 ≤ k then [] else
    [bitAt a w (2 * (j + 1)), bitAt a w (2 * (j + 1) - 1)] ++
      gapPairs a w mult (j + 1) ++ insertAbove a w mult k j

@[simp] theorem insertAbove_zero (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    insertAbove a w mult k 0 = [] := (rfl)

theorem insertAbove_succ (a : Fin 2) (w : List Bool) (mult : List ℕ) (k j : ℕ) :
    insertAbove a w mult k (j + 1) = if j + 1 ≤ k then [] else
      [bitAt a w (2 * (j + 1)), bitAt a w (2 * (j + 1) - 1)] ++
        gapPairs a w mult (j + 1) ++ insertAbove a w mult k j := (rfl)

/-- Portion of `spotsDownTo a w j` with block index strictly above `k`. -/
def spotsAbove (a : Fin 2) (w : List Bool) (k : ℕ) : ℕ → List (ℕ × Bool)
  | 0 => []
  | j + 1 => if j + 1 ≤ k then [] else spotsAtGap a w (j + 1) ++ spotsAbove a w k j

@[simp] theorem spotsAbove_zero (a : Fin 2) (w : List Bool) (k : ℕ) :
    spotsAbove a w k 0 = [] := (rfl)

theorem spotsAbove_succ (a : Fin 2) (w : List Bool) (k j : ℕ) :
    spotsAbove a w k (j + 1) =
      if j + 1 ≤ k then [] else spotsAtGap a w (j + 1) ++ spotsAbove a w k j := (rfl)

/-- Prefix of `insertSpots a w mult` strictly to the left of block `B_k`. -/
def prefBelow (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) : List Bool :=
  l0Prefix a w ++ gapPairs a w mult (w.length / 2 + 1) ++ insertAbove a w mult k (w.length / 2)

theorem prefBelow_def (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    prefBelow a w mult k =
      l0Prefix a w ++ gapPairs a w mult (w.length / 2 + 1) ++
        insertAbove a w mult k (w.length / 2) := (rfl)

theorem insertAbove_of_le (a : Fin 2) (w : List Bool) (mult : List ℕ) {k j : ℕ}
    (h : j ≤ k) : insertAbove a w mult k j = [] := by
  cases j with | zero => rfl | succ j => simp [insertAbove, h]

theorem insertAbove_add_downTo (a : Fin 2) (w : List Bool) (mult : List ℕ)
    {k j : ℕ} (hk : k ≤ j) :
    insertAbove a w mult k j ++ insertDownTo a w mult k = insertDownTo a w mult j := by
  induction j with
  | zero => cases k with | zero => rfl | succ _ => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [insertAbove_of_le]
    · rw [insertAbove, ite_eq_right_iff.mpr (by omega), insertDownTo_succ, List.append_assoc,
        ih (by omega)]

theorem insertAbove_succ_step (a : Fin 2) (w : List Bool) (mult : List ℕ)
    {k j : ℕ} (hk : k < j) :
    insertAbove a w mult k j = insertAbove a w mult (k + 1) j ++
      [bitAt a w (2 * (k + 1)), bitAt a w (2 * (k + 1) - 1)] ++ gapPairs a w mult (k + 1) := by
  induction j with | zero => omega | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [insertAbove, ite_eq_right_iff.mpr (by omega),
        insertAbove, ite_eq_right_iff.mpr (by omega), ih hlt]; simp only [List.append_assoc]
    · rw [insertAbove, ite_eq_right_iff.mpr (by omega),
        insertAbove_of_le _ _ _ le_rfl, insertAbove_of_le _ _ _ le_rfl]; simp

theorem spotsAbove_of_le (a : Fin 2) (w : List Bool) {k j : ℕ} (h : j ≤ k) :
    spotsAbove a w k j = [] := by cases j with | zero => rfl | succ j => simp [spotsAbove, h]

theorem spotsAbove_add_downTo (a : Fin 2) (w : List Bool) {k j : ℕ} (hk : k ≤ j) :
    spotsAbove a w k j ++ spotsDownTo a w k = spotsDownTo a w j := by
  induction j with
  | zero => cases k with | zero => rfl | succ _ => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [spotsAbove_of_le]
    · rw [spotsAbove, ite_eq_right_iff.mpr (by omega), spotsDownTo_succ, List.append_assoc,
        ih (by omega)]

theorem spotsAbove_succ_step (a : Fin 2) (w : List Bool) {k j : ℕ} (hk : k < j) :
    spotsAbove a w k j = spotsAbove a w (k + 1) j ++ spotsAtGap a w (k + 1) := by
  induction j with | zero => omega | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [spotsAbove, ite_eq_right_iff.mpr (by omega),
        spotsAbove, ite_eq_right_iff.mpr (by omega), ih hlt, List.append_assoc]
    · rw [spotsAbove, ite_eq_right_iff.mpr (by omega),
        spotsAbove_of_le _ _ le_rfl, spotsAbove_of_le _ _ le_rfl]; simp

theorem insertSpots_split (a : Fin 2) (w : List Bool) (mult : List ℕ)
    {k : ℕ} (hk : k ≤ w.length / 2) :
    insertSpots a w mult = prefBelow a w mult k ++ insertDownTo a w mult k := by
  rw [insertSpots_def, prefBelow_def]; change (l0Prefix a w ++ _ ++ _) = _
  rw [List.append_assoc (l0Prefix a w ++ _), insertAbove_add_downTo a w mult hk]

theorem prefBelow_succ_step (a : Fin 2) (w : List Bool) (mult : List ℕ)
    {k : ℕ} (hk : k < w.length / 2) :
    prefBelow a w mult k = prefBelow a w mult (k + 1) ++
      [bitAt a w (2 * (k + 1)), bitAt a w (2 * (k + 1) - 1)] ++ gapPairs a w mult (k + 1) := by
  simp only [prefBelow_def, insertAbove_succ_step a w mult hk, List.append_assoc]

theorem wordEps1_eq_of_reduceZeroOne_eq {u v : List Bool}
    (h : reduceZeroOne u = reduceZeroOne v) : wordEps1 u = wordEps1 v := by
  simpa [reduceZeroOne_eq_replicate, List.count_append, List.count_replicate] using
    congrArg (List.count true) h

theorem wordPhi1_eq_of_reduceZeroOne_eq {u v : List Bool}
    (h : reduceZeroOne u = reduceZeroOne v) : wordPhi1 u = wordPhi1 v := by
  simpa [reduceZeroOne_eq_replicate, List.count_append, List.count_replicate] using
    congrArg (List.count false) h

theorem reduceZeroOne_append_left_congr (u : List Bool) {v₁ v₂ : List Bool}
    (h : reduceZeroOne v₁ = reduceZeroOne v₂) :
    reduceZeroOne (u ++ v₁) = reduceZeroOne (u ++ v₂) := by
  simp only [reduceZeroOne_eq_replicate, wordEps1_append, wordPhi1_append,
    wordEps1_eq_of_reduceZeroOne_eq h, wordPhi1_eq_of_reduceZeroOne_eq h]

private lemma reduceZeroOne_gapPairs_append {a : Fin 2} {w : List Bool}
    (mult : List ℕ) {k : ℕ} {L R : List Bool}
    (hL : bitAt a w (2 * k - 1) = false → L.getLast? = some false)
    (hR : multAtSpot a w mult (k, false) > 0 → bitAt a w (2 * k - 1) = true →
      R.head? = some true) :
    reduceZeroOne (L ++ gapPairs a w mult k ++ R) = reduceZeroOne (L ++ R) := by
  rw [gapPairs_def]; dsimp only
  set c := multAtSpot a w mult (k, false); set d := multAtSpot a w mult (k, true)
  split_ifs with hb
  · obtain ⟨L', rfl⟩ : ∃ L', L = L' ++ [false] := by
      have hL_last := hL hb
      cases L using List.reverseRecOn with
      | nil => simp at hL_last
      | append_singleton L' x =>
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
          Option.some.injEq] at hL_last; exact ⟨L', hL_last ▸ rfl⟩
    have hcat : L' ++ [false] ++ (repeatPair true false c ++ repeatPair false true d) ++ R =
        L' ++ repeatPair false true c ++ (([false] ++ repeatPair false true d) ++ R) := by
      rw [List.append_assoc L' [false], ← List.append_assoc [false] (repeatPair true false c),
        show [false] ++ repeatPair true false c = repeatPair false true c ++ [false] from
          repeatPair_false_cons_true_false c]; simp only [List.append_assoc]
    rw [hcat, reduceZeroOne_middle_repeatPair_false_true,
      show L' ++ (([false] ++ repeatPair false true d) ++ R) =
        (L' ++ [false]) ++ repeatPair false true d ++ R by simp only [List.append_assoc],
      reduceZeroOne_middle_repeatPair_false_true]
  · rw [show L ++ (repeatPair false true d ++ repeatPair true false c) ++ R =
        L ++ repeatPair false true d ++ (repeatPair true false c ++ R) by
        simp only [List.append_assoc], reduceZeroOne_middle_repeatPair_false_true]
    cases hc : c with
    | zero => simp
    | succ c' =>
      have hRhd := hR (by omega) (Bool.eq_true_of_not_eq_false hb)
      rcases R with _ | ⟨x, R'⟩; · simp at hRhd
      simp only [List.head?_cons, Option.some.injEq] at hRhd; subst hRhd
      rw [repeatPair_true_false_succ_eq]
      have h2 := reduceZeroOne_middle_repeatPair_false_true
        (L ++ [true]) c' ([false] ++ (true :: R'))
      simpa [List.append_assoc] using h2.trans
        (by simpa [List.append_assoc] using reduceZeroOne_middle_zero_one (L ++ [true]) R')

private lemma head?_eq_true_of_pos_mult_c {a : Fin 2} {w : List Bool} (mult : List ℕ) {k : ℕ}
    (hc : multAtSpot a w mult (k, false) > 0) (hb : bitAt a w (2 * k - 1) = true) :
    bitAt a w (2 * k - 2) = true := by
  have hmem : (k, false) ∈ spotsOfWord a w := by
    by_contra hnot; have := multAtSpot_eq_zero_of_not_mem (mult := mult) hnot; omega
  have hspot := (isBlockSpot10_def a w k).mp (by simpa using (mem_spotsOfWord_iff.mp hmem).2.2)
  rcases hspot.2.2 with h | h
  · exact absurd (hb.symm.trans h) (by decide)
  · exact h

private lemma head?_insertDownTo_of_bitAt {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {j : ℕ} (hj : 1 ≤ j) : (insertDownTo a w mult j).head? = some (bitAt a w (2 * j)) := by
  cases j with | zero => omega | succ _ => simp

theorem reduceZeroOne_insertDownTo {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {k : ℕ} (hk : 2 * k ≤ w.length) :
    reduceZeroOne (insertDownTo a w mult k) = reduceZeroOne (w.drop (w.length - 2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [insertDownTo_succ]
    have hgap := reduceZeroOne_gapPairs_append mult (a := a) (w := w) (k := k + 1)
      (L := [bitAt a w (2 * (k + 1)), bitAt a w (2 * (k + 1) - 1)])
      (R := insertDownTo a w mult k) (fun hb ↦ by simp [hb]) (fun hc hb ↦ by
        have hb2 := head?_eq_true_of_pos_mult_c mult hc hb
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at hb2
        have hkpos : 1 ≤ k := by
          obtain hk0 | hk1 := Nat.eq_zero_or_pos k
          · rw [hk0] at hb2; simp at hb2
          · exact hk1
        rw [head?_insertDownTo_of_bitAt mult hkpos, hb2])
    refine hgap.trans ((reduceZeroOne_append_left_congr _ (ih (by omega))).trans ?_)
    rw [bitAt_pair_append_drop a w hk]

@[simp] theorem reduceZeroOne_insertSpots {a : Fin 2} {w : List Bool}
    (hw : w.length % 2 = a.val) (mult : List ℕ) :
    reduceZeroOne (insertSpots a w mult) = reduceZeroOne w := by
  set m := w.length / 2
  have htop := reduceZeroOne_gapPairs_append mult (a := a) (w := w) (k := m + 1)
    (L := l0Prefix a w) (R := insertDownTo a w mult m)
    (fun hb ↦ by
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · rw [bitAt_of_gt 0 w (by simp [m]; omega), groundBit_pos 0 (by omega)] at hb
        simp only [Fin.val_zero, show (2 * (m + 1) - 1 + 0) % 2 = 1 by omega, decide_true] at hb
        cases hb
      · have hpos : 0 < w.length := by simp at hw; omega
        rw [bitAt_eq_getElem! 1 w (by omega) (by simp [m] at hw ⊢; omega),
          show w.length - (2 * (m + 1) - 1) = 0 by simp [m] at hw ⊢; omega] at hb
        simp only [l0Prefix_def, Fin.val_one, true_and, hpos, ↓reduceIte,
          List.getLast?_singleton, hb])
    (fun hc hb ↦ by
      have hb2 := head?_eq_true_of_pos_mult_c mult hc hb
      rw [show 2 * (m + 1) - 2 = 2 * m by omega] at hb2
      have hmpos : 1 ≤ m := by
        obtain hm0 | hm1 := Nat.eq_zero_or_pos m
        · rw [hm0] at hb2; simp at hb2
        · exact hm1
      rw [head?_insertDownTo_of_bitAt mult hmpos, hb2])
  rw [insertSpots_def]
  change reduceZeroOne (l0Prefix a w ++ gapPairs a w mult (m + 1) ++ _) = _
  refine htop.trans ((reduceZeroOne_append_left_congr _
    (reduceZeroOne_insertDownTo mult (by omega))).trans ?_)
  rw [l0Prefix_eq_take hw, List.take_append_drop]

@[simp] theorem wordEps1_insertSpots {a : Fin 2} {w : List Bool}
    (hw : w.length % 2 = a.val) (mult : List ℕ) :
    wordEps1 (insertSpots a w mult) = wordEps1 w :=
  wordEps1_eq_of_reduceZeroOne_eq (reduceZeroOne_insertSpots hw mult)

@[simp] theorem wordPhi1_insertSpots {a : Fin 2} {w : List Bool}
    (hw : w.length % 2 = a.val) (mult : List ℕ) :
    wordPhi1 (insertSpots a w mult) = wordPhi1 w :=
  wordPhi1_eq_of_reduceZeroOne_eq (reduceZeroOne_insertSpots hw mult)

theorem wordIsF1Highest_insertSpots {a : Fin 2} {w : List Bool}
    (hw : w.length % 2 = a.val) (mult : List ℕ)
    (hhigh : wordIsF1Highest w) : wordIsF1Highest (insertSpots a w mult) := by
  rw [wordIsF1Highest_iff_wordEps1_eq_zero, wordEps1_insertSpots hw,
    ← wordIsF1Highest_iff_wordEps1_eq_zero]; exact hhigh

/-! ### 1c. Injectivity of `insertSpots` -/

private def countLeadingPairs (x y : Bool) : List Bool → ℕ
  | a :: b :: rest => if a = x ∧ b = y then 1 + countLeadingPairs x y rest else 0
  | _ => 0

private lemma countLeadingPairs_repeatPair (x y : Bool) (n : ℕ) (rest : List Bool) :
    countLeadingPairs x y (repeatPair x y n ++ rest) = n + countLeadingPairs x y rest := by
  induction n with
  | zero => simp
  | succ _ ih =>
    simp only [repeatPair_succ, List.cons_append, countLeadingPairs, ih, and_self, ↓reduceIte]
    omega

private lemma countLeadingPairs_cons_ne {x y z : Bool} (hz : z ≠ x) (rest : List Bool) :
    countLeadingPairs x y (z :: rest) = 0 := by cases rest <;> simp [countLeadingPairs, hz]

private lemma countLeadingPairs_append_pair_ne {x y z₁ z₂ : Bool} (h : (z₁, z₂) ≠ (x, y))
    (rest : List Bool) : countLeadingPairs x y ([z₁, z₂] ++ rest) = 0 := by
  simp only [List.cons_append, List.nil_append, countLeadingPairs]
  split_ifs with hp
  · exact absurd (Prod.ext hp.1 hp.2) h
  · rfl

private lemma bitAt_even_of_mem_spot {a : Fin 2} {w : List Bool} {k : ℕ} {b : Bool}
    (hmem : (k, !b) ∈ spotsOfWord a w) (hb1 : bitAt a w (2 * k - 1) = b) :
    bitAt a w (2 * (k - 1)) = b := by
  have hk1 := (mem_spotsOfWord_iff.mp hmem).1
  have hs := (mem_spotsOfWord_iff.mp hmem).2.2
  rw [show 2 * (k - 1) = 2 * k - 2 by omega]
  cases b with
  | false =>
    rcases ((isBlockSpot01_def a w k).mp (by simpa using hs)).2.2 with h | h
    · exact absurd (hb1.symm.trans h) (by decide)
    · exact h
  | true =>
    rcases ((isBlockSpot10_def a w k).mp (by simpa using hs)).2.2 with h | h
    · exact absurd (hb1.symm.trans h) (by decide)
    · exact h

private lemma countLeadingPairs_gap_eq_zero (a : Fin 2) (w : List Bool) (m : List ℕ)
    {k : ℕ} (b : Bool) (hmem : (k, !b) ∈ spotsOfWord a w) (hb1 : bitAt a w (2 * k - 1) = b) :
    countLeadingPairs (!b) b
      (repeatPair b (!b) (multAtSpot a w m (k, !b)) ++ insertDownTo a w m (k - 1)) = 0 := by
  have hbit := bitAt_even_of_mem_spot hmem hb1
  cases hd : multAtSpot a w m (k, !b) with
  | succ _ =>
    rw [repeatPair_succ, List.cons_append]
    exact countLeadingPairs_cons_ne (by cases b <;> decide) _
  | zero =>
    rw [repeatPair_zero, List.nil_append]
    cases hk' : k - 1 with
    | zero => rfl
    | succ _ =>
      rw [insertDownTo_succ, List.cons_append]
      exact countLeadingPairs_cons_ne (by rw [← hk', hbit]; cases b <;> decide) _

private lemma countLeadingPairs_insertDownTo (a : Fin 2) (w : List Bool)
    (mult₁ mult₂ : List ℕ) (j : ℕ) :
    countLeadingPairs true false (insertDownTo a w mult₁ j) =
        countLeadingPairs true false (insertDownTo a w mult₂ j) ∧
      countLeadingPairs false true (insertDownTo a w mult₁ j) =
        countLeadingPairs false true (insertDownTo a w mult₂ j) := by
  induction j with
  | zero => simp [countLeadingPairs]
  | succ j ih =>
    rw [insertDownTo_succ, insertDownTo_succ, List.append_assoc, List.append_assoc]
    have hstep (x y : Bool)
        (hpair : (bitAt a w (2 * (j + 1)), bitAt a w (2 * (j + 1) - 1)) = (x, y) →
          countLeadingPairs x y
              (gapPairs a w mult₁ (j + 1) ++ insertDownTo a w mult₁ j) =
            countLeadingPairs x y
              (gapPairs a w mult₂ (j + 1) ++ insertDownTo a w mult₂ j)) :
        countLeadingPairs x y ([bitAt a w (2 * (j + 1)), bitAt a w (2 * (j + 1) - 1)] ++
            (gapPairs a w mult₁ (j + 1) ++ insertDownTo a w mult₁ j)) =
          countLeadingPairs x y ([bitAt a w (2 * (j + 1)), bitAt a w (2 * (j + 1) - 1)] ++
            (gapPairs a w mult₂ (j + 1) ++ insertDownTo a w mult₂ j)) := by
      by_cases hp : (bitAt a w (2 * (j + 1)), bitAt a w (2 * (j + 1) - 1)) = (x, y)
      · have hp' := hp; obtain ⟨hb₂, hb₁⟩ := Prod.mk.inj hp
        rw [hb₂, hb₁]
        simp only [List.cons_append, List.nil_append, countLeadingPairs, and_self, ↓reduceIte]
        rw [hpair hp']
      · exact (countLeadingPairs_append_pair_ne hp _).trans
          (countLeadingPairs_append_pair_ne hp _).symm
    refine ⟨hstep true false ?_, hstep false true ?_⟩
    · intro hp; have hb₁ := (Prod.mk.inj hp).2
      have hc0 (m : List ℕ) : multAtSpot a w m (j + 1, false) = 0 :=
        multAtSpot_eq_zero_of_not_mem fun hm ↦
          ((isBlockSpot10_def a w (j + 1)).mp (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)).2.1
            (by rw [blockAt_def]; exact hp)
      simp only [gapPairs_def, hc0, repeatPair_zero, List.nil_append, hb₁, ↓reduceIte]
      by_cases h01 : (j + 1, true) ∈ spotsOfWord a w
      · have hz := fun m ↦ countLeadingPairs_gap_eq_zero a w m false h01 hb₁
        simp only [Bool.not_false, Nat.add_sub_cancel] at hz
        exact (hz mult₁).trans (hz mult₂).symm
      · simp only [multAtSpot_eq_zero_of_not_mem h01, repeatPair_zero, List.nil_append]
        exact ih.1
    · intro hp; have hb₁ := (Prod.mk.inj hp).2
      have hd0 (m : List ℕ) : multAtSpot a w m (j + 1, true) = 0 :=
        multAtSpot_eq_zero_of_not_mem fun hm ↦
          ((isBlockSpot01_def a w (j + 1)).mp (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)).2.1
            (by rw [blockAt_def]; exact hp)
      simp only [gapPairs_def, hd0, repeatPair_zero, List.nil_append, hb₁, Bool.true_eq_false,
        ↓reduceIte]
      by_cases h10 : (j + 1, false) ∈ spotsOfWord a w
      · have hz := fun m ↦ countLeadingPairs_gap_eq_zero a w m true h10 hb₁
        simp only [Bool.not_true, Nat.add_sub_cancel] at hz
        exact (hz mult₁).trans (hz mult₂).symm
      · simp only [multAtSpot_eq_zero_of_not_mem h10, repeatPair_zero, List.nil_append]
        exact ih.2

private lemma gap_eq_of_gapPairs_append {a : Fin 2} {w : List Bool} {mult₁ mult₂ : List ℕ}
    {k : ℕ} (heq : gapPairs a w mult₁ k ++ insertDownTo a w mult₁ (k - 1) =
      gapPairs a w mult₂ k ++ insertDownTo a w mult₂ (k - 1)) :
    multAtSpot a w mult₁ (k, false) = multAtSpot a w mult₂ (k, false) ∧
      multAtSpot a w mult₁ (k, true) = multAtSpot a w mult₂ (k, true) ∧
      insertDownTo a w mult₁ (k - 1) = insertDownTo a w mult₂ (k - 1) := by
  have hcl := countLeadingPairs_insertDownTo a w mult₁ mult₂ (k - 1)
  cases hb1 : bitAt a w (2 * k - 1)
  · simp only [gapPairs_def, hb1, ↓reduceIte, List.append_assoc] at heq
    have hc_eq : multAtSpot a w mult₁ (k, false) = multAtSpot a w mult₂ (k, false) := by
      have hcnt := congrArg (countLeadingPairs true false) heq
      rw [countLeadingPairs_repeatPair, countLeadingPairs_repeatPair] at hcnt
      by_cases h01 : (k, true) ∈ spotsOfWord a w
      · have hz := fun m ↦ countLeadingPairs_gap_eq_zero a w m false h01 hb1
        simp only [Bool.not_false] at hz; rw [hz mult₁, hz mult₂] at hcnt; omega
      · simp only [multAtSpot_eq_zero_of_not_mem h01, repeatPair_zero, List.nil_append, hcl.1]
          at hcnt
        omega
    rw [hc_eq] at heq; have heq' := List.append_cancel_left heq
    have hd_eq : multAtSpot a w mult₁ (k, true) = multAtSpot a w mult₂ (k, true) := by
      have hcnt := congrArg (countLeadingPairs false true) heq'
      rw [countLeadingPairs_repeatPair, countLeadingPairs_repeatPair, hcl.2] at hcnt; omega
    rw [hd_eq] at heq'; exact ⟨hc_eq, hd_eq, List.append_cancel_left heq'⟩
  · simp only [gapPairs_def, hb1, Bool.true_eq_false, ↓reduceIte, List.append_assoc] at heq
    have hd_eq : multAtSpot a w mult₁ (k, true) = multAtSpot a w mult₂ (k, true) := by
      have hcnt := congrArg (countLeadingPairs false true) heq
      rw [countLeadingPairs_repeatPair, countLeadingPairs_repeatPair] at hcnt
      by_cases h10 : (k, false) ∈ spotsOfWord a w
      · have hz := fun m ↦ countLeadingPairs_gap_eq_zero a w m true h10 hb1
        simp only [Bool.not_true] at hz; rw [hz mult₁, hz mult₂] at hcnt; omega
      · simp only [multAtSpot_eq_zero_of_not_mem h10, repeatPair_zero, List.nil_append, hcl.2]
          at hcnt
        omega
    rw [hd_eq] at heq; have heq' := List.append_cancel_left heq
    have hc_eq : multAtSpot a w mult₁ (k, false) = multAtSpot a w mult₂ (k, false) := by
      have hcnt := congrArg (countLeadingPairs true false) heq'
      rw [countLeadingPairs_repeatPair, countLeadingPairs_repeatPair, hcl.1] at hcnt; omega
    rw [hc_eq] at heq'; exact ⟨hc_eq, hd_eq, List.append_cancel_left heq'⟩

theorem insertSpots_injective {a : Fin 2} {w : List Bool} {mult₁ mult₂ : List ℕ}
    (heq : insertSpots a w mult₁ = insertSpots a w mult₂)
    (hm₁ : mult₁.length = (spotsOfWord a w).length)
    (hm₂ : mult₂.length = (spotsOfWord a w).length) : mult₁ = mult₂ := by
  rw [insertSpots_def, insertSpots_def, List.append_assoc, List.append_assoc] at heq
  have htop := gap_eq_of_gapPairs_append (List.append_cancel_left heq)
  have hdown : ∀ k, insertDownTo a w mult₁ k = insertDownTo a w mult₂ k →
      ∀ j, 1 ≤ j → j ≤ k → ∀ b,
        multAtSpot a w mult₁ (j, b) = multAtSpot a w mult₂ (j, b) := by
    intro k hk; induction k with
    | zero => intro _ _ _; omega
    | succ k ih =>
      rw [insertDownTo_succ, insertDownTo_succ, List.append_assoc, List.append_assoc] at hk
      have hstep := gap_eq_of_gapPairs_append (List.append_cancel_left hk)
      intro j hj1 hjk b; rcases eq_or_lt_of_le hjk with rfl | _
      · cases b <;> [exact hstep.1; exact hstep.2.1]
      · exact ih hstep.2.2 j hj1 (by omega) b
  refine List.ext_getElem (hm₁.trans hm₂.symm) fun i hi₁ _ ↦ ?_
  have his : i < (spotsOfWord a w).length := hm₁ ▸ hi₁
  rw [← multAtSpot_getElem hm₁ his, ← multAtSpot_getElem hm₂ his]
  rcases hsp : (spotsOfWord a w)[i] with ⟨k, b⟩
  have hm_spot := mem_spotsOfWord_iff.mp (hsp ▸ List.getElem_mem his)
  rcases eq_or_lt_of_le hm_spot.2.1 with htop_eq | hlt
  · rw [htop_eq]; cases b <;> [exact htop.1; exact htop.2.1]
  · exact hdown _ htop.2.2 _ hm_spot.1 (Nat.lt_succ_iff.mp hlt) _

end Papers.arxiv_2605_30806

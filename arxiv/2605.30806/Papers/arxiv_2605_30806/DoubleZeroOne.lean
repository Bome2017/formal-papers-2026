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

public import Papers.arxiv_2605_30806.Energy

/-!
# The `01 ↦ 0011` Doubling Map, Energy Identities, and `0011` Characterization

Formalizes the bit-string doubling map replacing each adjacent `01` (`[false, true]`) pair with
`0011` (`[false, false, true, true]`), its crystal commutation with $\tilde{e}_1, \tilde{f}_1$
and string-length invariance, the quadratic right-energy and left-energy shift formulas, and the
complete inverse characterization of its image via the `0011`-property (§4 and §6 of
arXiv:2605.30806v1). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open TauCeti NormalCrystal Finset

/-! ### 1. The `01 ↦ 0011` map and basic invariants -/

/-- Replaces every adjacent `[false, true]` (`01`) pair in a bit word with
`[false, false, true, true]` (`0011`). -/
def doubleZeroOne : List Bool → List Bool
  | false :: true :: rest => false :: false :: true :: true :: doubleZeroOne rest
  | b :: rest => b :: doubleZeroOne rest
  | [] => []

@[simp] theorem doubleZeroOne_nil : doubleZeroOne [] = [] := (rfl)

@[simp] theorem doubleZeroOne_cons_true (rest : List Bool) :
    doubleZeroOne (true :: rest) = true :: doubleZeroOne rest := (rfl)

@[simp] theorem doubleZeroOne_cons_false_true (rest : List Bool) :
    doubleZeroOne (false :: true :: rest) =
      false :: false :: true :: true :: doubleZeroOne rest := (rfl)

@[simp] theorem doubleZeroOne_cons_false_false (rest : List Bool) :
    doubleZeroOne (false :: false :: rest) = false :: doubleZeroOne (false :: rest) := (rfl)

@[simp] theorem doubleZeroOne_cons_false_singleton :
    doubleZeroOne [false] = [false] := (rfl)

theorem doubleZeroOne_false_true_append (rest : List Bool) :
    doubleZeroOne ([false, true] ++ rest) =
      [false, false, true, true] ++ doubleZeroOne rest := (rfl)

theorem doubleZeroOne_cons_false_of_head?_ne_true {rest : List Bool}
    (h : rest.head? ≠ some true) :
    doubleZeroOne (false :: rest) = false :: doubleZeroOne rest := by
  cases rest with
  | nil => rfl
  | cons b v => cases b with
    | false => rfl
    | true => exact absurd rfl h

/-- Custom structural induction principle following the branches of `doubleZeroOne`. -/
theorem doubleZeroOne_ind {P : List Bool → Prop}
    (nil : P [])
    (cons_true : ∀ rest, P rest → P (true :: rest))
    (cons_false_true : ∀ rest, P rest → P (false :: true :: rest))
    (cons_false_false : ∀ rest, P (false :: rest) → P (false :: false :: rest))
    (cons_false_singleton : P [false]) : ∀ w, P w
  | [] => nil
  | true :: rest =>
    cons_true rest
      (doubleZeroOne_ind nil cons_true cons_false_true cons_false_false cons_false_singleton rest)
  | false :: true :: rest =>
    cons_false_true rest
      (doubleZeroOne_ind nil cons_true cons_false_true cons_false_false cons_false_singleton rest)
  | false :: false :: rest =>
    cons_false_false rest
      (doubleZeroOne_ind nil cons_true cons_false_true cons_false_false
        cons_false_singleton (false :: rest))
  | [false] => cons_false_singleton

@[simp] theorem head?_doubleZeroOne (w : List Bool) :
    (doubleZeroOne w).head? = w.head? := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

theorem doubleZeroOne_starts_false_false {w : List Bool}
    (hw : w.head? = some false) (hlen : 2 ≤ w.length) :
    ∃ u, doubleZeroOne w = false :: false :: u := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, rest⟩⟩
  · simp at hw
  · simp at hlen
  · have hhd : (doubleZeroOne (false :: rest)).head? = some false := by simp
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hhd
    rw [doubleZeroOne_cons_false_false, ht]
    exact ⟨t, rfl⟩
  · exact ⟨true :: true :: doubleZeroOne rest, rfl⟩
  · simp at hw
  · simp at hw
  · simp at hw

theorem not_prefix_false_true_doubleZeroOne (w : List Bool) :
    ¬ ([false, true] <+: doubleZeroOne w) := by
  intro ⟨t, ht⟩
  rcases w with _ | ⟨_ | _, _ | ⟨y, rest⟩⟩
  · simp at ht
  · simp at ht
  · obtain ⟨u, hu⟩ := doubleZeroOne_starts_false_false (w := false :: y :: rest) rfl (by simp)
    rw [hu] at ht; simp at ht
  · have hhd := congrArg List.head? ht; simp at hhd
  · have hhd := congrArg List.head? ht; simp at hhd

private lemma numZeroOne_cons_false_of_head?_eq_false {u : List Bool}
    (hu : u.head? = some false) : numZeroOne (false :: u) = numZeroOne u := by
  rcases u with _ | ⟨_ | _, v⟩ <;> simp at hu
  rw [numZeroOne_cons_cons, hRight_false_false, zero_add]

@[simp] theorem numZeroOne_doubleZeroOne (w : List Bool) :
    numZeroOne (doubleZeroOne w) = numZeroOne w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih => simp [ih]
  | cons_false_true rest ih =>
    rw [doubleZeroOne_cons_false_true, numZeroOne_cons_cons, hRight_false_false, zero_add,
      numZeroOne_cons_cons, hRight_false_true, numZeroOne_cons_cons, hRight_true, zero_add,
      numZeroOne_cons_true, ih, numZeroOne_cons_cons, hRight_false_true, numZeroOne_cons_true]
  | cons_false_false rest ih =>
    rw [doubleZeroOne_cons_false_false,
      numZeroOne_cons_false_of_head?_eq_false (by simp), ih,
      numZeroOne_cons_cons, hRight_false_false, zero_add]
  | cons_false_singleton => simp

theorem length_doubleZeroOne (w : List Bool) :
    (doubleZeroOne w).length = w.length + 2 * numZeroOne w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih =>
    simp only [doubleZeroOne_cons_true, List.length_cons, numZeroOne_cons_true, ih]; omega
  | cons_false_true rest ih =>
    simp only [doubleZeroOne_cons_false_true, List.length_cons, ih,
      numZeroOne_cons_cons, hRight_false_true, numZeroOne_cons_true]; omega
  | cons_false_false rest ih =>
    simp only [doubleZeroOne_cons_false_false, List.length_cons, ih,
      numZeroOne_cons_cons, hRight_false_false, zero_add]; omega
  | cons_false_singleton => simp

theorem length_doubleZeroOne_mod_two (w : List Bool) :
    (doubleZeroOne w).length % 2 = w.length % 2 := by
  rw [length_doubleZeroOne]; omega

theorem count_true_doubleZeroOne (w : List Bool) :
    (doubleZeroOne w).count true = w.count true + numZeroOne w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih =>
    simp only [doubleZeroOne_cons_true, List.count_cons, numZeroOne_cons_true, ih]; simp; omega
  | cons_false_true rest ih =>
    simp only [doubleZeroOne_cons_false_true, List.count_cons, ih, numZeroOne_cons_cons,
      hRight_false_true, numZeroOne_cons_true]
    simp; omega
  | cons_false_false rest ih =>
    simp only [doubleZeroOne_cons_false_false, List.count_cons, ih, numZeroOne_cons_cons,
      hRight_false_false, zero_add]
    simp
  | cons_false_singleton => simp

theorem count_false_doubleZeroOne (w : List Bool) :
    (doubleZeroOne w).count false = w.count false + numZeroOne w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih =>
    simp only [doubleZeroOne_cons_true, List.count_cons, numZeroOne_cons_true, ih]; simp
  | cons_false_true rest ih =>
    simp only [doubleZeroOne_cons_false_true, List.count_cons, ih, numZeroOne_cons_cons,
      hRight_false_true, numZeroOne_cons_true]
    simp; omega
  | cons_false_false rest ih =>
    simp only [doubleZeroOne_cons_false_false, List.count_cons, ih, numZeroOne_cons_cons,
      hRight_false_false, zero_add]
    simp; omega
  | cons_false_singleton => simp

/-! ### 2. Crystal properties, commutation with `ẽ₁` / `f̃₁`, and injectivity -/

theorem reduceZeroOne_doubleZeroOne (w : List Bool) :
    reduceZeroOne (doubleZeroOne w) = reduceZeroOne w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih => simp [ih]
  | cons_false_true rest ih =>
    rw [doubleZeroOne_cons_false_true, reduceZeroOne_cons_false, reduceZeroOne_cons_false,
      reduceZeroOne_cons_true, reduceZeroOne_cons_true, ih]
    cases h : reduceZeroOne rest with
    | nil => rw [reduceZeroOne_cons_false, reduceZeroOne_cons_true, h]
    | cons b u => rw [reduceZeroOne_cons_false, reduceZeroOne_cons_true, h]
  | cons_false_false rest ih =>
    rw [doubleZeroOne_cons_false_false, reduceZeroOne_cons_false, ih, ← reduceZeroOne_cons_false]
  | cons_false_singleton => simp

@[simp] theorem wordEps1_doubleZeroOne (w : List Bool) :
    wordEps1 (doubleZeroOne w) = wordEps1 w := by
  have h := congrArg (List.count true) (reduceZeroOne_doubleZeroOne w)
  simpa [reduceZeroOne_eq_replicate, List.count_append, List.count_replicate] using h

@[simp] theorem wordPhi1_doubleZeroOne (w : List Bool) :
    wordPhi1 (doubleZeroOne w) = wordPhi1 w := by
  have h := congrArg (List.count false) (reduceZeroOne_doubleZeroOne w)
  simpa [reduceZeroOne_eq_replicate, List.count_append, List.count_replicate] using h

theorem wordIsF1Highest_doubleZeroOne_iff (w : List Bool) :
    wordIsF1Highest (doubleZeroOne w) ↔ wordIsF1Highest w := by
  simp [wordIsF1Highest_iff_wordEps1_eq_zero]

private lemma wordCrystal_wt_doubleZeroOne (w : List Bool) :
    typeAOneStdCrystal.wordCrystal.wt (doubleZeroOne w) =
      typeAOneStdCrystal.wordCrystal.wt w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih => simp [ih]
  | cons_false_true rest ih =>
    simp only [doubleZeroOne_cons_false_true, wordCrystal_wt_cons, ih]
    funext k; simp [typeAOneStdCrystal_wt]
  | cons_false_false rest ih => simp [ih]
  | cons_false_singleton => simp

private lemma wordE1_zero_zero_one_one_append (u : List Bool) :
    wordE1 ([false, false, true, true] ++ u) =
      (wordE1 u).map ([false, false, true, true] ++ ·) := by
  rw [wordE1_append, show wordPhi1 [false, false, true, true] = 0 by simp]
  split_ifs with h
  · rw [(wordE1_eq_none_iff [false, false, true, true]).mpr (by simp),
      (wordE1_eq_none_iff u).mpr (Nat.le_zero.mp h)]
    rfl
  · rfl

private lemma head?_of_wordE1_cons_false {rest r : List Bool}
    (h : wordE1 (false :: rest) = some r) : r.head? = some false := by
  rw [wordE1_cons_false] at h
  by_cases hle : wordEps1 rest ≤ 1
  · simp [hle] at h
  · rw [ite_eq_right hle, Option.map_eq_some_iff] at h
    obtain ⟨_, _, hr⟩ := h
    rw [← hr]; rfl

theorem wordE1_doubleZeroOne (w : List Bool) :
    wordE1 (doubleZeroOne w) = (wordE1 w).map doubleZeroOne := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih =>
    rw [doubleZeroOne_cons_true, wordE1_cons_true, wordE1_cons_true, wordEps1_doubleZeroOne, ih]
    split_ifs with h
    · have hne : rest.head? ≠ some true := fun hhd ↦ by
        rcases rest with _ | ⟨_ | _, _⟩ <;> simp at hhd
        simp at h
      simp [doubleZeroOne_cons_false_of_head?_ne_true hne]
    · simp [Option.map_map, Function.comp_def]
  | cons_false_true rest ih =>
    rw [doubleZeroOne_cons_false_true,
      show false :: false :: true :: true :: doubleZeroOne rest =
        [false, false, true, true] ++ doubleZeroOne rest from rfl,
      wordE1_zero_zero_one_one_append, ih,
      show false :: true :: rest = [false, true] ++ rest from rfl,
      wordE1_false_true_append, Option.map_map, Option.map_map]
    rfl
  | cons_false_false rest ih =>
    rw [doubleZeroOne_cons_false_false, wordE1_cons_false, wordE1_cons_false,
      wordEps1_doubleZeroOne, ih]
    split_ifs
    · simp
    · cases he : wordE1 (false :: rest) with
      | none => simp
      | some r =>
        have hhd := head?_of_wordE1_cons_false he
        have hne : r.head? ≠ some true := by rw [hhd]; decide
        simp [doubleZeroOne_cons_false_of_head?_ne_true hne]
  | cons_false_singleton => simp [wordE1_cons_false]

/-- `doubleZeroOne` is a strict crystal endomorphism of `typeAOneStdCrystal.wordCrystal`. -/
def doubleZeroOneHom :
    StrictHom typeAOneStdCrystal.wordCrystal typeAOneStdCrystal.wordCrystal where
  toFun := doubleZeroOne
  wt_toFun := wordCrystal_wt_doubleZeroOne
  e_toFun i w := by
    rw [sl2SimpleNode_eq i, ← wordE1_def, ← wordE1_def]
    exact wordE1_doubleZeroOne w

theorem doubleZeroOneHom_def :
    doubleZeroOneHom.toFun = doubleZeroOne := (rfl)

@[simp] theorem doubleZeroOneHom_apply (w : List Bool) :
    doubleZeroOneHom w = doubleZeroOne w := (rfl)

theorem wordF1_doubleZeroOne (w : List Bool) :
    wordF1 (doubleZeroOne w) = (wordF1 w).map doubleZeroOne := by
  rw [wordF1_def, wordF1_def]
  exact doubleZeroOneHom.f_apply sl2SimpleNode w

theorem eIter_doubleZeroOne (k : ℕ) (w : List Bool) :
    typeAOneStdCrystal.wordCrystal.eIter sl2SimpleNode k (doubleZeroOne w) =
      (typeAOneStdCrystal.wordCrystal.eIter sl2SimpleNode k w).map doubleZeroOne :=
  doubleZeroOneHom.eIter_apply sl2SimpleNode w k

theorem fIter_doubleZeroOne (k : ℕ) (w : List Bool) :
    typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode k (doubleZeroOne w) =
      (typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode k w).map doubleZeroOne :=
  doubleZeroOneHom.fIter_apply sl2SimpleNode w k

theorem eIter_wordE1_doubleZeroOne {k : ℕ} {w u : List Bool}
    (h : typeAOneStdCrystal.wordCrystal.eIter sl2SimpleNode k w = some u) :
    typeAOneStdCrystal.wordCrystal.eIter sl2SimpleNode k (doubleZeroOne w) =
      some (doubleZeroOne u) := by
  rw [eIter_doubleZeroOne, h, Option.map_some]

theorem fIter_wordF1_doubleZeroOne {k : ℕ} {w u : List Bool}
    (h : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode k w = some u) :
    typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode k (doubleZeroOne w) =
      some (doubleZeroOne u) := by
  rw [fIter_doubleZeroOne, h, Option.map_some]

/-! ### 3. Right and left energy shift identities -/

private lemma rightEnergy_cons_false_of_head?_eq_false {u : List Bool}
    (hu : u.head? = some false) :
    rightEnergy (false :: u) = rightEnergy u + numZeroOne u := by
  rcases u with _ | ⟨_ | _, v⟩ <;> simp at hu
  rw [rightEnergy_cons_cons, hRight_false_false, zero_add]

theorem rightEnergy_doubleZeroOne (w : List Bool) :
    rightEnergy (doubleZeroOne w) = rightEnergy w + numZeroOne w * numZeroOne w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih =>
    rw [doubleZeroOne_cons_true, rightEnergy_cons_true, numZeroOne_doubleZeroOne, ih,
      rightEnergy_cons_true, numZeroOne_cons_true]; ring
  | cons_false_true rest ih =>
    rw [doubleZeroOne_cons_false_true,
      rightEnergy_cons_cons false false, hRight_false_false, zero_add,
      rightEnergy_cons_cons false true, hRight_false_true,
      rightEnergy_cons_true, rightEnergy_cons_true,
      numZeroOne_cons_cons false true, hRight_false_true,
      numZeroOne_cons_true, numZeroOne_cons_true, numZeroOne_cons_true,
      numZeroOne_doubleZeroOne, ih,
      show false :: true :: rest = [false, true] ++ rest from rfl,
      rightEnergy_false_true_append, numZeroOne_false_true_append]
    ring
  | cons_false_false rest ih =>
    rw [doubleZeroOne_cons_false_false,
      rightEnergy_cons_false_of_head?_eq_false (by simp), numZeroOne_doubleZeroOne, ih,
      rightEnergy_cons_cons, hRight_false_false, zero_add,
      numZeroOne_cons_cons, hRight_false_false, zero_add]
    ring
  | cons_false_singleton => simp

theorem leftEnergyWord_doubleZeroOne {a : Fin 2} {w : List Bool} {n : ℕ}
    (hw : w.length = 2 * n + a.val) :
    leftEnergyWord a (doubleZeroOne w) =
      (rightEnergy w : ℤ) + (n : ℤ) * ((n : ℤ) + a.val) := by
  have hlen : (doubleZeroOne w).length = 2 * (n + numZeroOne w) + a.val := by
    rw [length_doubleZeroOne, hw]; omega
  rw [leftEnergyWord_eq_rightEnergy_sub hlen, rightEnergy_doubleZeroOne, length_doubleZeroOne,
    numZeroOne_doubleZeroOne, hw]
  push_cast; ring

theorem isCanonWord_doubleZeroOne {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val) :
    IsCanonWord a (doubleZeroOne w) :=
  (isCanonWord_iff a (doubleZeroOne w)).mpr
    ⟨(length_doubleZeroOne_mod_two w).trans hw, not_prefix_false_true_doubleZeroOne w⟩

theorem toWord_ofWord_doubleZeroOne {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    toWord (ofWord a (doubleZeroOne w) ((length_doubleZeroOne_mod_two w).trans hw)) =
      doubleZeroOne w :=
  toWord_ofWord_canon _ (isCanonWord_doubleZeroOne hw)

theorem leftEnergy_ofWord_doubleZeroOne {a : Fin 2} {w : List Bool} {n : ℕ}
    (hw : w.length = 2 * n + a.val) :
    leftEnergy (ofWord a (doubleZeroOne w)
      ((length_doubleZeroOne_mod_two w).trans (by rw [hw]; omega))) =
      rightEnergy w + n * (n + a.val) := by
  zify
  rw [leftEnergy_ofWord, Int.toNat_of_nonneg (by
    rw [leftEnergyWord_doubleZeroOne hw]; positivity), leftEnergyWord_doubleZeroOne hw]

theorem repDim_ofWord_doubleZeroOne {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) :
    repDim (ofWord a (doubleZeroOne w) ((length_doubleZeroOne_mod_two w).trans hw)) =
      repDim (ofWord a w hw) := by
  rw [repDim_ofWord, repDim_ofWord, wordEps1_doubleZeroOne, wordPhi1_doubleZeroOne]

/-! ### 4. Image characterization via `ZeroZeroOneOneProp` and inverse `collapseDoubleZeroOne` -/

/-- A bit word satisfies `ZeroZeroOneOneProp` if every adjacent `[false, true]` (`01`) pair
is immediately preceded by `false` and immediately followed by `true` (forming `0011`). -/
def ZeroZeroOneOneProp (w : List Bool) : Prop :=
  ∀ i : ℕ, i + 1 < w.length → w[i]! = false → w[i + 1]! = true →
    0 < i ∧ i + 2 < w.length ∧ w[i - 1]! = false ∧ w[i + 2]! = true

theorem zeroZeroOneOneProp_def (w : List Bool) :
    ZeroZeroOneOneProp w ↔
      ∀ i : ℕ, i + 1 < w.length → w[i]! = false → w[i + 1]! = true →
        0 < i ∧ i + 2 < w.length ∧ w[i - 1]! = false ∧ w[i + 2]! = true := Iff.rfl

@[simp] theorem zeroZeroOneOneProp_nil : ZeroZeroOneOneProp [] := fun _ h ↦ by simp at h

@[simp] theorem zeroZeroOneOneProp_singleton (b : Bool) :
    ZeroZeroOneOneProp [b] := fun _ h ↦ by simp at h

@[simp] theorem not_zeroZeroOneOneProp_cons_false_true (rest : List Bool) :
    ¬ ZeroZeroOneOneProp (false :: true :: rest) := fun h ↦ by
  have h0 := (zeroZeroOneOneProp_def _).mp h 0 (by simp) rfl rfl
  omega

private lemma zeroZeroOneOneProp_tail_of_head_true {u : List Bool}
    (hu : ZeroZeroOneOneProp (true :: u)) : ZeroZeroOneOneProp u := by
  intro j hj h0 h1
  have h := (zeroZeroOneOneProp_def _).mp hu (j + 1) (by simp; omega)
    (by simpa using h0) (by simpa using h1)
  rcases h with ⟨_, hlen, hprev, hnext⟩
  have hjpos : 0 < j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    simp at hprev
  refine ⟨hjpos, by simp at hlen; omega, ?_, ?_⟩
  · simpa [show j + 1 - 1 = (j - 1) + 1 by omega] using hprev
  · simpa [show j + 1 + 2 = (j + 2) + 1 by omega] using hnext

@[simp] theorem zeroZeroOneOneProp_cons_true_iff (rest : List Bool) :
    ZeroZeroOneOneProp (true :: rest) ↔ ZeroZeroOneOneProp rest := by
  refine ⟨zeroZeroOneOneProp_tail_of_head_true, fun h i hi h0 h1 ↦ ?_⟩
  cases i with
  | zero => simp at h0
  | succ j =>
    obtain ⟨hjpos, hlen, hprev, hnext⟩ := (zeroZeroOneOneProp_def _).mp h j
      (by simp only [List.length_cons] at hi; omega) (by simpa using h0) (by simpa using h1)
    refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [show j = (j - 1) + 1 by omega] at hprev ⊢; simpa using hprev
    · rw [show j + 3 = (j + 2) + 1 by omega]; simpa using hnext

private lemma zeroZeroOneOneProp_tail_of_zero_zero_one_one {u : List Bool}
    (hu : ZeroZeroOneOneProp (false :: false :: true :: true :: u)) :
    ZeroZeroOneOneProp u := by
  intro j hj h0 h1
  have h := (zeroZeroOneOneProp_def _).mp hu (j + 4) (by simp only [List.length_cons]; omega)
    (by simpa using h0) (by simpa using h1)
  rcases h with ⟨_, hlen, hprev, hnext⟩
  have hjpos : 0 < j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    simp at hprev
  refine ⟨hjpos, by simp only [List.length_cons] at hlen; omega, ?_, ?_⟩
  · rw [show j + 4 - 1 = (j - 1) + 4 by omega] at hprev; simpa using hprev
  · rw [show j + 4 + 2 = (j + 2) + 4 by omega] at hnext; simpa using hnext

@[simp] theorem zeroZeroOneOneProp_zero_zero_one_one_iff (rest : List Bool) :
    ZeroZeroOneOneProp (false :: false :: true :: true :: rest) ↔ ZeroZeroOneOneProp rest := by
  refine ⟨zeroZeroOneOneProp_tail_of_zero_zero_one_one, fun h i hi h0 h1 ↦ ?_⟩
  rcases i with _ | _ | _ | _ | j
  · simp at h1
  · exact ⟨by omega, by simp, rfl, rfl⟩
  · simp at h0
  · simp at h0
  · obtain ⟨hjpos, hlen, hprev, hnext⟩ := (zeroZeroOneOneProp_def _).mp h j
      (by simp only [List.length_cons] at hi; omega) (by simpa using h0) (by simpa using h1)
    refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [show j + 4 - 1 = (j - 1) + 4 by omega]; simpa using hprev
    · rw [show j + 4 + 2 = (j + 2) + 4 by omega]; simpa using hnext

private lemma zeroZeroOneOneProp_cons_false_of_head?_eq_false {u : List Bool}
    (hu_hd : u.head? = some false) (hu : ZeroZeroOneOneProp u) :
    ZeroZeroOneOneProp (false :: u) := by
  rcases u with _ | ⟨_ | _, v⟩ <;> simp at hu_hd
  intro i hi h0 h1
  cases i with
  | zero => simp at h1
  | succ j =>
    obtain ⟨hjpos, hlen, hprev, hnext⟩ := (zeroZeroOneOneProp_def _).mp hu j
      (by simp only [List.length_cons] at hi ⊢; omega)
      (by simpa using h0) (by simpa using h1)
    refine ⟨by omega, by simp only [List.length_cons] at hlen ⊢; omega, ?_, ?_⟩
    · rw [show j = (j - 1) + 1 by omega] at hprev ⊢; simpa using hprev
    · rw [show j + 3 = (j + 2) + 1 by omega]; simpa using hnext

@[simp] theorem zeroZeroOneOneProp_doubleZeroOne (w : List Bool) :
    ZeroZeroOneOneProp (doubleZeroOne w) := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih => simp [ih]
  | cons_false_true rest ih => simp [ih]
  | cons_false_false rest ih =>
    rw [doubleZeroOne_cons_false_false]
    exact zeroZeroOneOneProp_cons_false_of_head?_eq_false (by simp) ih
  | cons_false_singleton => simp

/-- Inverse to `doubleZeroOne`: collapses each leading `[false, false, true, true]` (`0011`)
to `[false, true]` (`01`). -/
def collapseDoubleZeroOne : List Bool → List Bool
  | false :: false :: true :: true :: rest => false :: true :: collapseDoubleZeroOne rest
  | b :: rest => b :: collapseDoubleZeroOne rest
  | [] => []

@[simp] theorem collapseDoubleZeroOne_nil : collapseDoubleZeroOne [] = [] := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_true (rest : List Bool) :
    collapseDoubleZeroOne (true :: rest) = true :: collapseDoubleZeroOne rest := (rfl)

@[simp] theorem collapseDoubleZeroOne_zero_zero_one_one (rest : List Bool) :
    collapseDoubleZeroOne (false :: false :: true :: true :: rest) =
      false :: true :: collapseDoubleZeroOne rest := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_false_singleton :
    collapseDoubleZeroOne [false] = [false] := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_false_true (rest : List Bool) :
    collapseDoubleZeroOne (false :: true :: rest) =
      false :: true :: collapseDoubleZeroOne rest := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_false_false_singleton :
    collapseDoubleZeroOne [false, false] = [false, false] := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_false_false_true_singleton :
    collapseDoubleZeroOne [false, false, true] = [false, false, true] := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_false_false_false (rest : List Bool) :
    collapseDoubleZeroOne (false :: false :: false :: rest) =
      false :: collapseDoubleZeroOne (false :: false :: rest) := (rfl)

@[simp] theorem collapseDoubleZeroOne_cons_false_false_true_false (rest : List Bool) :
    collapseDoubleZeroOne (false :: false :: true :: false :: rest) =
      false :: false :: true :: collapseDoubleZeroOne (false :: rest) := (rfl)

theorem collapseDoubleZeroOne_cons_false_of_not_prefix {rest : List Bool}
    (h : ¬ ([false, false, true, true] <+: false :: rest)) :
    collapseDoubleZeroOne (false :: rest) = false :: collapseDoubleZeroOne rest := by
  match rest with
  | false :: true :: true :: v => exact absurd ⟨v, rfl⟩ h
  | [] | true :: _ | false :: [] | [false, true]
  | false :: false :: _ | false :: true :: false :: _ => rfl

/-- Induction principle matching the three branches of `collapseDoubleZeroOne` (with an explicit
non-prefix guard on the `false :: rest` fallthrough). -/
theorem collapseDoubleZeroOne_ind {P : List Bool → Prop}
    (nil : P [])
    (zero_zero_one_one : ∀ rest, P rest → P (false :: false :: true :: true :: rest))
    (cons_true : ∀ rest, P rest → P (true :: rest))
    (cons_false : ∀ rest, ¬ ([false, false, true, true] <+: false :: rest) →
      P rest → P (false :: rest)) : ∀ w, P w
  | [] => nil
  | false :: false :: true :: true :: rest =>
    zero_zero_one_one rest
      (collapseDoubleZeroOne_ind nil zero_zero_one_one cons_true cons_false rest)
  | true :: rest =>
    cons_true rest
      (collapseDoubleZeroOne_ind nil zero_zero_one_one cons_true cons_false rest)
  | false :: [] =>
    cons_false [] (fun ⟨_, h⟩ ↦ by simp at h) nil
  | false :: true :: rest =>
    cons_false (true :: rest) (fun ⟨_, h⟩ ↦ by simp at h)
      (cons_true rest (collapseDoubleZeroOne_ind nil zero_zero_one_one cons_true cons_false rest))
  | false :: false :: [] =>
    cons_false [false] (fun ⟨_, h⟩ ↦ by simp at h)
      (cons_false [] (fun ⟨_, h⟩ ↦ by simp at h) nil)
  | false :: false :: [true] =>
    cons_false [false, true] (fun ⟨_, h⟩ ↦ by simp at h)
      (cons_false [true] (fun ⟨_, h⟩ ↦ by simp at h)
        (cons_true [] nil))
  | false :: false :: false :: rest =>
    cons_false (false :: false :: rest) (fun ⟨_, h⟩ ↦ by simp at h)
      (collapseDoubleZeroOne_ind nil zero_zero_one_one cons_true cons_false
        (false :: false :: rest))
  | false :: false :: true :: false :: rest =>
    cons_false (false :: true :: false :: rest) (fun ⟨_, h⟩ ↦ by simp at h)
      (collapseDoubleZeroOne_ind nil zero_zero_one_one cons_true cons_false
        (false :: true :: false :: rest))

@[simp] theorem head?_collapseDoubleZeroOne (w : List Bool) :
    (collapseDoubleZeroOne w).head? = w.head? := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;> rfl

@[simp] theorem collapseDoubleZeroOne_doubleZeroOne (w : List Bool) :
    collapseDoubleZeroOne (doubleZeroOne w) = w := by
  induction w using doubleZeroOne_ind with
  | nil => simp
  | cons_true rest ih => simp [ih]
  | cons_false_true rest ih => simp [ih]
  | cons_false_false rest ih =>
    have hno : ¬ ([false, false, true, true] <+: doubleZeroOne (false :: false :: rest)) := by
      intro ⟨t, ht⟩
      rw [doubleZeroOne_cons_false_false] at ht
      exact not_prefix_false_true_doubleZeroOne (false :: rest)
        ⟨true :: t, by simpa using congrArg List.tail ht⟩
    rw [doubleZeroOne_cons_false_false] at hno ⊢
    rw [collapseDoubleZeroOne_cons_false_of_not_prefix hno, ih]
  | cons_false_singleton => simp

theorem doubleZeroOne_injective : Function.Injective doubleZeroOne :=
  Function.LeftInverse.injective collapseDoubleZeroOne_doubleZeroOne

private lemma head?_ne_true_of_zeroZeroOneOneProp_cons_false {rest : List Bool}
    (h : ZeroZeroOneOneProp (false :: rest)) : rest.head? ≠ some true := by
  intro hhd
  rcases rest with _ | ⟨_ | _, v⟩ <;> simp at hhd
  exact not_zeroZeroOneOneProp_cons_false_true v h

private lemma zeroZeroOneOneProp_tail_of_cons_false_of_not_prefix {rest : List Bool}
    (hno : ¬ ([false, false, true, true] <+: false :: rest))
    (hu : ZeroZeroOneOneProp (false :: rest)) : ZeroZeroOneOneProp rest := by
  intro j hj h0 h1
  have h := (zeroZeroOneOneProp_def _).mp hu (j + 1)
    (by simp only [List.length_cons]; omega) (by simpa using h0) (by simpa using h1)
  rcases h with ⟨_, hlen, hprev, hnext⟩
  have hjpos : 0 < j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    rcases rest with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, v⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hlen
    · omega
    · omega
    · omega
    · change b₀ = false at h0
      change b₁ = true at h1
      change b₂ = true at hnext
      subst h0 h1 hnext
      exact hno ⟨v, rfl⟩
  refine ⟨hjpos, by simp only [List.length_cons] at hlen; omega, ?_, ?_⟩
  · rw [show j + 1 - 1 = (j - 1) + 1 by omega] at hprev; simpa using hprev
  · rw [show j + 1 + 2 = (j + 2) + 1 by omega] at hnext; simpa using hnext

theorem doubleZeroOne_collapseDoubleZeroOne {u : List Bool} (hu : ZeroZeroOneOneProp u) :
    doubleZeroOne (collapseDoubleZeroOne u) = u := by
  induction u using collapseDoubleZeroOne_ind with
  | nil => simp
  | zero_zero_one_one rest ih =>
    rw [collapseDoubleZeroOne_zero_zero_one_one, doubleZeroOne_cons_false_true,
      ih ((zeroZeroOneOneProp_zero_zero_one_one_iff rest).mp hu)]
  | cons_true rest ih =>
    rw [collapseDoubleZeroOne_cons_true, doubleZeroOne_cons_true,
      ih ((zeroZeroOneOneProp_cons_true_iff rest).mp hu)]
  | cons_false rest hno ih =>
    have hrest : ZeroZeroOneOneProp rest :=
      zeroZeroOneOneProp_tail_of_cons_false_of_not_prefix hno hu
    have hhd : (collapseDoubleZeroOne rest).head? ≠ some true := by
      rw [head?_collapseDoubleZeroOne]
      exact head?_ne_true_of_zeroZeroOneOneProp_cons_false hu
    rw [collapseDoubleZeroOne_cons_false_of_not_prefix hno,
      doubleZeroOne_cons_false_of_head?_ne_true hhd, ih hrest]

theorem doubleZeroOne_range_iff {u : List Bool} :
    (∃ w, doubleZeroOne w = u) ↔ ZeroZeroOneOneProp u :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ zeroZeroOneOneProp_doubleZeroOne w,
   fun hu ↦ ⟨collapseDoubleZeroOne u, doubleZeroOne_collapseDoubleZeroOne hu⟩⟩

/-- Equivalence between arbitrary bit strings and bit strings satisfying `ZeroZeroOneOneProp`. -/
def doubleZeroOneEquiv : List Bool ≃ {u : List Bool // ZeroZeroOneOneProp u} where
  toFun w := ⟨doubleZeroOne w, zeroZeroOneOneProp_doubleZeroOne w⟩
  invFun u := collapseDoubleZeroOne u.1
  left_inv := collapseDoubleZeroOne_doubleZeroOne
  right_inv u := Subtype.ext (doubleZeroOne_collapseDoubleZeroOne u.2)

theorem doubleZeroOneEquiv_def :
    (doubleZeroOneEquiv : List Bool → {u : List Bool // ZeroZeroOneOneProp u}) =
      fun w ↦ ⟨doubleZeroOne w, zeroZeroOneOneProp_doubleZeroOne w⟩ := (rfl)

@[simp] theorem doubleZeroOneEquiv_apply_val (w : List Bool) :
    (doubleZeroOneEquiv w).1 = doubleZeroOne w := (rfl)

@[simp] theorem doubleZeroOneEquiv_symm_apply (u : {u : List Bool // ZeroZeroOneOneProp u}) :
    doubleZeroOneEquiv.symm u = collapseDoubleZeroOne u.1 := (rfl)

end Papers.arxiv_2605_30806

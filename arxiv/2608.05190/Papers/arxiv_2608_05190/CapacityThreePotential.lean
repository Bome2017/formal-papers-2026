module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05190.OrderCounting

/-!
# Capacity-Three Bridge and Torch DP Potential (Section 3)

Exact dynamic-programming potential function `pot3Cost` for the capacity-`3` bridge and torch
problem in Section 3 of *"Some Generalizations of the Bridge and Torch Problem"*
(`arXiv:2608.05190v1`) by Pang Ern Thang and Gerard Sayson, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_05190.fastMask4`: 4-bit mask of `{0, 1, 2, 3} ∩ u.left`.
- `Papers.arxiv_2608_05190.rem3Base`, `Papers.arxiv_2608_05190.rem3Cost`: exact DP remainder
  table and periodic extension (`+19` per `+6` slow people for `r ≥ 9`).
- `Papers.arxiv_2608_05190.pot3Cost`: capacity-`3` cost potential
  `normStride 3 5 (slowSet 4 u) + rem3Cost u.torch (fastMask4 u) (slowSet 4 u).card`.
- `Papers.arxiv_2608_05190.pot3_step`, `Papers.arxiv_2608_05190.pot3_schedule`:
  step and schedule potential inequalities, with strict `+1` gap on slow returns.
- `Papers.arxiv_2608_05190.BridgeSchedule.hasSlowReturn`,
  `Papers.arxiv_2608_05190.pot3_schedule_of_hasSlowReturn`: strict `+1` lower bound when any
  backward step carries a person of crossing time at least `5`.
- `Papers.arxiv_2608_05190.pot3Cost_terminal`,
  `Papers.arxiv_2608_05190.pot3Cost_canonicalState_init`,
  `Papers.arxiv_2608_05190.pot3Cost_canonicalState_eq`: exact closed-form potential values on
  terminal and canonical states `S_k`.

## Source correspondence

- Structural potential lower bound underlying Lemma 7, Proposition 8, and Theorem 4 (Section 3 of
  `arXiv:2608.05190v1`).

## Formalization Notes

None in the potential invariants; see `README.md#formalization-notes` for Section 3.
-/

public section

namespace Papers.arxiv_2608_05190

/-! ### Row Binary Tree and Remainder Table `rem3Cost` -/

private inductive RowBT3 : Type
  | leaf : List ℕ → RowBT3
  | node : RowBT3 → RowBT3 → RowBT3

private def RowBT3.get : ℕ → RowBT3 → ℕ → List ℕ
  | _, .leaf xs, _ => xs
  | 0, .node l _, _ => RowBT3.get 0 l 0
  | d + 1, .node l r, idx =>
    let half := 2 ^ d
    if idx < half then RowBT3.get d l idx else RowBT3.get d r (idx - half)

private def rem3Tree : RowBT3 :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.leaf [0, 5, 5, 5, 11, 11, 15, 18, 21, 24, 28,
              30, 34, 37, 40, 43, 47, 49, 53, 56, 59])
            (.leaf [1, 5, 5, 9, 12, 15, 18, 22, 24, 28, 31,
              34, 37, 41, 43, 47, 50, 53, 56, 60, 62]))
          (.node
            (.leaf [2, 5, 5, 8, 11, 14, 17, 21, 23, 27, 30,
              33, 36, 40, 42, 46, 49, 52, 55, 59, 61])
            (.leaf [2, 5, 8, 11, 15, 17, 21, 24, 27, 30, 34,
              36, 40, 43, 46, 49, 53, 55, 59, 62, 65])))
        (.node
          (.node
            (.leaf [3, 5, 5, 9, 11, 15, 16, 21, 22, 26, 29,
              32, 35, 39, 41, 45, 48, 51, 54, 58, 60])
            (.leaf [3, 5, 9, 10, 15, 16, 20, 23, 26, 29, 33,
              35, 39, 42, 45, 48, 52, 54, 58, 61, 64]))
          (.node
            (.leaf [3, 5, 8, 9, 14, 15, 19, 22, 25, 28, 32,
              34, 38, 41, 44, 47, 51, 53, 57, 60, 63])
            (.leaf [3, 8, 9, 13, 16, 19, 22, 26, 28, 32, 35,
              38, 41, 45, 47, 51, 54, 57, 60, 64, 66]))))
      (.node
        (.node
          (.node
            (.leaf [4, 5, 5, 10, 11, 15, 17, 21, 23, 27, 30,
              33, 36, 40, 42, 46, 49, 52, 55, 59, 61])
            (.leaf [4, 5, 9, 11, 15, 17, 21, 24, 27, 30, 34,
              36, 40, 43, 46, 49, 53, 55, 59, 62, 65]))
          (.node
            (.leaf [4, 5, 8, 10, 14, 16, 20, 23, 26, 29, 33,
              35, 39, 42, 45, 48, 52, 54, 58, 61, 64])
            (.leaf [4, 8, 10, 14, 17, 20, 23, 27, 29, 33, 36,
              39, 42, 46, 48, 52, 55, 58, 61, 65, 67])))
        (.node
          (.node
            (.leaf [4, 5, 9, 10, 15, 16, 20, 22, 26, 28, 32,
              34, 38, 41, 44, 47, 51, 53, 57, 60, 63])
            (.leaf [4, 9, 10, 14, 16, 20, 22, 26, 28, 32, 35,
              38, 41, 45, 47, 51, 54, 57, 60, 64, 66]))
          (.node
            (.leaf [4, 8, 9, 13, 15, 19, 21, 25, 27, 31, 34,
              37, 40, 44, 46, 50, 53, 56, 59, 63, 65])
            (.leaf [7, 9, 13, 15, 19, 21, 25, 28, 31, 34, 38,
              40, 44, 47, 50, 53, 57, 59, 63, 66, 69])))))
    (.node
      (.node
        (.node
          (.node
            (.leaf [0, 6, 6, 10, 13, 16, 19, 23, 25, 29, 32,
              35, 38, 42, 44, 48, 51, 54, 57, 61, 63])
            (.leaf [4, 7, 10, 13, 17, 19, 23, 26, 29, 32, 36,
              38, 42, 45, 48, 51, 55, 57, 61, 64, 67]))
          (.node
            (.leaf [3, 6, 9, 12, 16, 18, 22, 25, 28, 31, 35,
              37, 41, 44, 47, 50, 54, 56, 60, 63, 66])
            (.leaf [6, 11, 12, 16, 19, 22, 25, 29, 31, 35, 38,
              41, 44, 48, 50, 54, 57, 60, 63, 67, 69])))
        (.node
          (.node
            (.leaf [4, 6, 10, 11, 16, 17, 21, 24, 27, 30, 34,
              36, 40, 43, 46, 49, 53, 55, 59, 62, 65])
            (.leaf [5, 10, 11, 15, 18, 21, 24, 28, 30, 34, 37,
              40, 43, 47, 49, 53, 56, 59, 62, 66, 68]))
          (.node
            (.leaf [4, 9, 10, 14, 17, 20, 23, 27, 29, 33, 36,
              39, 42, 46, 48, 52, 55, 58, 61, 65, 67])
            (.leaf [11, 13, 17, 19, 23, 25, 29, 32, 35, 38, 42,
              44, 48, 51, 54, 57, 61, 63, 67, 70, 73]))))
      (.node
        (.node
          (.node
            (.leaf [5, 6, 10, 12, 16, 18, 22, 25, 28, 31, 35,
              37, 41, 44, 47, 50, 54, 56, 60, 63, 66])
            (.leaf [6, 10, 12, 16, 19, 22, 25, 29, 31, 35, 38,
              41, 44, 48, 50, 54, 57, 60, 63, 67, 69]))
          (.node
            (.leaf [5, 9, 11, 15, 18, 21, 24, 28, 30, 34, 37,
              40, 43, 47, 49, 53, 56, 59, 62, 66, 68])
            (.leaf [10, 12, 16, 18, 22, 24, 28, 31, 34, 37, 41,
              43, 47, 50, 53, 56, 60, 62, 66, 69, 72])))
        (.node
          (.node
            (.leaf [5, 10, 11, 15, 17, 21, 23, 27, 29, 33, 36,
              39, 42, 46, 48, 52, 55, 58, 61, 65, 67])
            (.leaf [9, 11, 15, 17, 21, 23, 27, 30, 33, 36, 40,
              42, 46, 49, 52, 55, 59, 61, 65, 68, 71]))
          (.node
            (.leaf [8, 10, 14, 16, 20, 22, 26, 29, 32, 35, 39,
              41, 45, 48, 51, 54, 58, 60, 64, 67, 70])
            (.leaf [13, 17, 19, 23, 25, 29, 32, 35, 38, 42, 44,
              48, 51, 54, 57, 61, 63, 67, 70, 73, 76])))))

private def bankIdx : Bank → ℕ
  | .left => 0
  | .right => 1

private def rem3Row (side : Bank) (S : ℕ) : List ℕ :=
  RowBT3.get 5 rem3Tree (bankIdx side * 16 + S)

/-- Base table values `rem3Base side S r` (`r < 15`) for the capacity-`3` DP potential. -/
def rem3Base (side : Bank) (S r : ℕ) : ℕ :=
  (rem3Row side S).getD r 0

/-- Exact DP remainder `rem3Cost side S r` for the capacity-`3` cost lower bound. -/
def rem3Cost (side : Bank) (S r : ℕ) : ℕ :=
  if r < 15 then rem3Base side S r
  else 19 * ((r - 9) / 6) + rem3Base side S (9 + (r - 9) % 6)

theorem rem3Cost_def (side : Bank) (S r : ℕ) :
    rem3Cost side S r =
      if r < 15 then rem3Base side S r
      else 19 * ((r - 9) / 6) + rem3Base side S (9 + (r - 9) % 6) := by
  rfl

private def checkRowPeriod (xs : List ℕ) : Bool :=
  xs.length == 21 &&
  (List.range 6).all fun i ↦
    xs.getD (15 + i) 0 == xs.getD (9 + i) 0 + 19

private lemma rem3Tree_period :
    (List.range 2).all (fun side ↦
      (List.range 16).all fun S ↦
        checkRowPeriod (RowBT3.get 5 rem3Tree (side * 16 + S))) = true := by
  decide

private lemma rem3Row_period (side : Bank) {S i : ℕ} (hS : S < 16) (hi : i < 6) :
    (rem3Row side S).getD (15 + i) 0 = (rem3Row side S).getD (9 + i) 0 + 19 := by
  have hall := List.all_eq_true.mp rem3Tree_period (bankIdx side)
    (List.mem_range.mpr (by cases side <;> simp [bankIdx]))
  have hS' := List.all_eq_true.mp hall S (List.mem_range.mpr hS)
  simp only [checkRowPeriod, Bool.and_eq_true, beq_iff_eq] at hS'
  exact beq_iff_eq.mp (List.all_eq_true.mp hS'.2 i (List.mem_range.mpr hi))

private lemma rem3Cost_eq_getD_lt21 (side : Bank) {S r : ℕ} (hS : S < 16) (hr : r < 21) :
    rem3Cost side S r = (rem3Row side S).getD r 0 := by
  by_cases hr15 : r < 15
  · simp [rem3Cost, rem3Base, hr15]
  · have hi : r - 15 < 6 := by omega
    have hdiv : (r - 9) / 6 = 1 := by omega
    have hmod : 9 + (r - 9) % 6 = 9 + (r - 15) := by omega
    have hr_eq : r = 15 + (r - 15) := by omega
    have hp := rem3Row_period side hS hi
    rw [← hr_eq] at hp
    rw [rem3Cost, ite_eq_right_iff.mpr (fun h ↦ absurd h hr15),
      hdiv, hmod, Nat.mul_one, hp, rem3Base]
    omega

private lemma rem3Cost_add_six (side : Bank) (S m : ℕ) (hm : 9 ≤ m) :
    rem3Cost side S (m + 6) = rem3Cost side S m + 19 := by
  by_cases hm15 : m < 15
  · have hm15' : ¬ (m + 6 < 15) := by omega
    have hdiv : (m + 6 - 9) / 6 = 1 := by omega
    have hmod : 9 + (m + 6 - 9) % 6 = m := by omega
    simp only [rem3Cost, hm15, hm15', ↓reduceIte, hdiv, hmod]
    omega
  · have hm15' : ¬ (m + 6 < 15) := by omega
    have hdiv : (m + 6 - 9) / 6 = (m - 9) / 6 + 1 := by omega
    have hmod : (m + 6 - 9) % 6 = (m - 9) % 6 := by omega
    simp only [rem3Cost, hm15, hm15', ↓reduceIte, hdiv, hmod]
    ring

private lemma rem3Cost_add_mul_six (side : Bank) (S m q : ℕ) (hm : 9 ≤ m) :
    rem3Cost side S (m + 6 * q) = rem3Cost side S m + 19 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : m + 6 * (q + 1) = (m + 6 * q) + 6 := by ring
    rw [h1, rem3Cost_add_six side S (m + 6 * q) (by omega), ih]
    ring

/-! ### 4-Bit Fast-Person Bitmasks and Row-Zipped Verification -/

/-- Fast bitmask of the fastest 4 people `{0, 1, 2, 3}` present on `u.left` (in `0..15`). -/
def fastMask4 {n : ℕ} (u : BridgeState n) : ℕ :=
  (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ u.left then 1 else 0 else 0) +
  (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ u.left then 2 else 0 else 0) +
  (if h2 : 2 < n then if (⟨2, h2⟩ : Fin n) ∈ u.left then 4 else 0 else 0) +
  (if h3 : 3 < n then if (⟨3, h3⟩ : Fin n) ∈ u.left then 8 else 0 else 0)

theorem fastMask4_def {n : ℕ} (u : BridgeState n) :
    fastMask4 u =
      (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ u.left then 1 else 0 else 0) +
      (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ u.left then 2 else 0 else 0) +
      (if h2 : 2 < n then if (⟨2, h2⟩ : Fin n) ∈ u.left then 4 else 0 else 0) +
      (if h3 : 3 < n then if (⟨3, h3⟩ : Fin n) ∈ u.left then 8 else 0 else 0) := by
  rfl

theorem fastMask4_lt {n : ℕ} (u : BridgeState n) : fastMask4 u < 16 := by
  rw [fastMask4_def]
  split_ifs <;> omega

private def pop4 (m : ℕ) : ℕ :=
  (if m % 2 = 1 then 1 else 0) +
  (if (m / 2) % 2 = 1 then 1 else 0) +
  (if (m / 4) % 2 = 1 then 1 else 0) +
  (if (m / 8) % 2 = 1 then 1 else 0)

private def maxFast4 (m : ℕ) : ℕ :=
  if (m / 8) % 2 = 1 then 4
  else if (m / 4) % 2 = 1 then 3
  else if (m / 2) % 2 = 1 then 2
  else if m % 2 = 1 then 1
  else 0

private def bitAnd4 (a b : ℕ) : ℕ :=
  (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) +
  (if (a / 2) % 2 = 1 ∧ (b / 2) % 2 = 1 then 2 else 0) +
  (if (a / 4) % 2 = 1 ∧ (b / 4) % 2 = 1 then 4 else 0) +
  (if (a / 8) % 2 = 1 ∧ (b / 8) % 2 = 1 then 8 else 0)

private def bitXor4 (a b : ℕ) : ℕ :=
  (if a % 2 ≠ b % 2 then 1 else 0) +
  (if (a / 2) % 2 ≠ (b / 2) % 2 then 2 else 0) +
  (if (a / 4) % 2 ≠ (b / 4) % 2 then 4 else 0) +
  (if (a / 8) % 2 ≠ (b / 8) % 2 then 8 else 0)

private def zipCheckLeft (kU maxF : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, _, [], _ => false
  | _ + 1, _, _, [] => false
  | n + 1, r, a :: as, b :: bs =>
    let g := if kU == 0 then maxF else if r % 3 == 1 && kU == 2 then 6 else 5
    Nat.ble a (g + b) && zipCheckLeft kU maxF n (r + 1) as bs

private def zipCheckRight (g : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | n + 1, a :: as, b :: bs =>
    Nat.ble a (g + b) && zipCheckRight g n as bs

private def checkSide0S (S : ℕ) : Bool :=
  let rowCur := rem3Row .left S
  (List.range 16).all fun mask ↦
    if bitAnd4 mask S != mask then true
    else
      let kS := pop4 mask
      let maxF := maxFast4 mask
      let rowNext := rem3Row .right (bitXor4 S mask)
      (List.range 4).all fun kU ↦
        if !(1 ≤ kS + kU && kS + kU ≤ 3) then true
        else zipCheckLeft kU maxF (18 - kU) kU (rowCur.drop kU) rowNext

private def checkSide1S (S : ℕ) : Bool :=
  let rowCur := rem3Row .right S
  let avail := bitXor4 15 S
  (List.range 16).all fun mask ↦
    if bitAnd4 mask avail != mask then true
    else
      let kS := pop4 mask
      let maxF := maxFast4 mask
      let rowNext := rem3Row .left (bitXor4 S mask)
      (List.range 4).all fun kU ↦
        if !(1 ≤ kS + kU && kS + kU ≤ 3) then true
        else
          let g := if kU == 0 then maxF else 4
          zipCheckRight g 18 rowCur (rowNext.drop kU)

private lemma ok0 : (List.range 16).all checkSide0S = true := by decide

private lemma ok1 : (List.range 16).all checkSide1S = true := by decide

private lemma getD_drop (xs : List ℕ) (k t : ℕ) :
    (xs.drop k).getD t 0 = xs.getD (k + t) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma zipCheckLeft_ok (kU maxF : ℕ) :
    ∀ (n r : ℕ) (xs ys : List ℕ),
      zipCheckLeft kU maxF n r xs ys = true →
      ∀ t < n,
        xs.getD t 0 ≤
          (if kU = 0 then maxF else 5 + if (r + t) % 3 = 1 ∧ kU = 2 then 1 else 0) +
            ys.getD t 0 := by
  intro n
  induction n with
  | zero =>
    intro r xs ys _ t ht
    omega
  | succ n ih =>
    intro r xs ys h t ht
    rcases xs with _ | ⟨a, as⟩
    · simp [zipCheckLeft] at h
    · rcases ys with _ | ⟨b, bs⟩
      · simp [zipCheckLeft] at h
      · simp only [zipCheckLeft, Bool.and_eq_true, Nat.ble_eq] at h
        rcases t with _ | t
        · simp only [List.getD_cons_zero, Nat.add_zero]
          have h1 := h.1
          by_cases hk0 : kU = 0
          · simp_all
          · by_cases hmod : r % 3 = 1 ∧ kU = 2
            · simp_all
            · simp only [beq_iff_eq, hk0, ↓reduceIte] at h1
              simp only [hk0, ↓reduceIte, hmod]
              split_ifs at h1
              omega
        · have hsub := ih (r + 1) as bs h.2 t (by omega)
          have hidx : r + (t + 1) = r + 1 + t := by omega
          simpa [List.getD_cons_succ, hidx] using hsub

private lemma zipCheckRight_ok (g : ℕ) :
    ∀ (n : ℕ) (xs ys : List ℕ),
      zipCheckRight g n xs ys = true →
      ∀ t < n, xs.getD t 0 ≤ g + ys.getD t 0 := by
  intro n
  induction n with
  | zero =>
    intro xs ys _ t ht
    omega
  | succ n ih =>
    intro xs ys h t ht
    rcases xs with _ | ⟨a, as⟩
    · simp [zipCheckRight] at h
    · rcases ys with _ | ⟨b, bs⟩
      · simp [zipCheckRight] at h
      · simp only [zipCheckRight, Bool.and_eq_true, Nat.ble_eq] at h
        rcases t with _ | t
        · simpa using h.1
        · simpa [List.getD_cons_succ] using ih as bs h.2 t (by omega)

private lemma bitXor4_lt16 (a b : ℕ) : bitXor4 a b < 16 := by
  dsimp [bitXor4]
  split_ifs <;> omega

private lemma validStep3_left_lt18 {S r mask kU : ℕ}
    (hS : S < 16) (hr : r < 18) (hmask : mask < 16) (hkU : kU < 4)
    (hokMask : bitAnd4 mask S = mask)
    (hkMin : 1 ≤ pop4 mask + kU) (hkMax : pop4 mask + kU ≤ 3) (hle : kU ≤ r) :
    rem3Cost .left S r ≤
      (if kU = 0 then maxFast4 mask else 5 + if r % 3 = 1 ∧ kU = 2 then 1 else 0) +
        rem3Cost .right (bitXor4 S mask) (r - kU) := by
  have hSnext : bitXor4 S mask < 16 := bitXor4_lt16 S mask
  have h0 := List.all_eq_true.mp ok0 S (List.mem_range.mpr hS)
  dsimp only [checkSide0S] at h0
  have hm := List.all_eq_true.mp h0 mask (List.mem_range.mpr hmask)
  have hm' : ((List.range 4).all fun kU ↦
      if !(1 ≤ pop4 mask + kU && pop4 mask + kU ≤ 3) then true
      else zipCheckLeft kU (maxFast4 mask) (18 - kU) kU
        ((rem3Row .left S).drop kU) (rem3Row .right (bitXor4 S mask))) = true := by
    have hpre : (bitAnd4 mask S != mask) = false := by simp [hokMask]
    simpa [hpre] using hm
  have hk : zipCheckLeft kU (maxFast4 mask) (18 - kU) kU
      ((rem3Row .left S).drop kU) (rem3Row .right (bitXor4 S mask)) = true := by
    have hpre : (!(decide (1 ≤ pop4 mask + kU) && decide (pop4 mask + kU ≤ 3))) = false := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hkMin, hkMax⟩
    simpa [hpre] using List.all_eq_true.mp hm' kU (List.mem_range.mpr hkU)
  have hzip := zipCheckLeft_ok kU (maxFast4 mask) (18 - kU) kU
    ((rem3Row .left S).drop kU) (rem3Row .right (bitXor4 S mask)) hk (r - kU) (by omega)
  rw [getD_drop] at hzip
  have hr1 : kU + (r - kU) = r := by omega
  rw [hr1] at hzip
  rw [rem3Cost_eq_getD_lt21 .left hS (by omega),
    rem3Cost_eq_getD_lt21 .right hSnext (by omega)]
  simpa [hr1] using hzip

private lemma validStep3_right_lt18 {S r mask kU : ℕ}
    (hS : S < 16) (hr : r < 18) (hmask : mask < 16) (hkU : kU < 4)
    (hokMask : bitAnd4 mask (bitXor4 15 S) = mask)
    (hkMin : 1 ≤ pop4 mask + kU) (hkMax : pop4 mask + kU ≤ 3) :
    rem3Cost .right S r ≤
      (if kU = 0 then maxFast4 mask else 4) +
        rem3Cost .left (bitXor4 S mask) (r + kU) := by
  have hSnext : bitXor4 S mask < 16 := bitXor4_lt16 S mask
  have h1 := List.all_eq_true.mp ok1 S (List.mem_range.mpr hS)
  dsimp only [checkSide1S] at h1
  have hm := List.all_eq_true.mp h1 mask (List.mem_range.mpr hmask)
  have hm' : ((List.range 4).all fun kU ↦
      if !(1 ≤ pop4 mask + kU && pop4 mask + kU ≤ 3) then true
      else zipCheckRight (if kU == 0 then maxFast4 mask else 4) 18
        (rem3Row .right S) ((rem3Row .left (bitXor4 S mask)).drop kU)) = true := by
    have hpre : (bitAnd4 mask (bitXor4 15 S) != mask) = false := by simp [hokMask]
    simpa [hpre] using hm
  have hk : zipCheckRight (if kU == 0 then maxFast4 mask else 4) 18
      (rem3Row .right S) ((rem3Row .left (bitXor4 S mask)).drop kU) = true := by
    have hpre : (!(decide (1 ≤ pop4 mask + kU) && decide (pop4 mask + kU ≤ 3))) = false := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hkMin, hkMax⟩
    simpa [hpre] using List.all_eq_true.mp hm' kU (List.mem_range.mpr hkU)
  have hzip := zipCheckRight_ok (if kU == 0 then maxFast4 mask else 4) 18
    (rem3Row .right S) ((rem3Row .left (bitXor4 S mask)).drop kU) hk r hr
  rw [getD_drop] at hzip
  have hr1 : kU + r = r + kU := by omega
  rw [hr1] at hzip
  rw [rem3Cost_eq_getD_lt21 .right hS (by omega),
    rem3Cost_eq_getD_lt21 .left hSnext (by omega)]
  simpa using hzip

private lemma validStep3_all_nat (side : Bank) {S r mask kU : ℕ}
    (hS : S < 16) (hmask : mask < 16) (hkU : kU ≤ 3)
    (hokMask : match side with
      | .left => bitAnd4 mask S = mask
      | .right => bitAnd4 mask (bitXor4 15 S) = mask)
    (hkMin : 1 ≤ pop4 mask + kU) (hkMax : pop4 mask + kU ≤ 3)
    (hle : side = .left → kU ≤ r) :
    let opp : Bank := match side with | .left => .right | .right => .left
    let Snext := bitXor4 S mask
    let rnext := match side with | .left => r - kU | .right => r + kU
    let gain := if kU = 0 then maxFast4 mask
      else match side with
        | .left => 5 + if r % 3 = 1 ∧ kU = 2 then 1 else 0
        | .right => 4
    rem3Cost side S r ≤ gain + rem3Cost opp Snext rnext := by
  rcases side with _ | _
  · by_cases hr18 : r < 18
    · exact validStep3_left_lt18 hS hr18 hmask (by omega) hokMask hkMin hkMax (hle rfl)
    · set q := (r - 12) / 6
      set r0 := 12 + (r - 12) % 6
      have hr_eq : r = r0 + 6 * q := by omega
      have hr0_ge : 9 ≤ r0 := by omega
      have hr0_lt : r0 < 18 := by omega
      have hsub : r - kU = (r0 - kU) + 6 * q := by omega
      have hsub_ge : 9 ≤ r0 - kU := by omega
      have hmod : r % 3 = r0 % 3 := by omega
      have h0 := validStep3_left_lt18 hS hr0_lt hmask (by omega) hokMask hkMin hkMax (by omega)
      have h1 : rem3Cost .left S r = rem3Cost .left S r0 + 19 * q := by
        rw [hr_eq, rem3Cost_add_mul_six .left S r0 q hr0_ge]
      have h2 : rem3Cost .right (bitXor4 S mask) (r - kU) =
          rem3Cost .right (bitXor4 S mask) (r0 - kU) + 19 * q := by
        rw [hsub, rem3Cost_add_mul_six .right (bitXor4 S mask) (r0 - kU) q hsub_ge]
      dsimp only
      rw [h1, h2, hmod]
      omega
  · by_cases hr18 : r < 18
    · exact validStep3_right_lt18 hS hr18 hmask (by omega) hokMask hkMin hkMax
    · set q := (r - 12) / 6
      set r0 := 12 + (r - 12) % 6
      have hr_eq : r = r0 + 6 * q := by omega
      have hr0_ge : 9 ≤ r0 := by omega
      have hr0_lt : r0 < 18 := by omega
      have hadd : r + kU = (r0 + kU) + 6 * q := by omega
      have h0 := validStep3_right_lt18 hS hr0_lt hmask (by omega) hokMask hkMin hkMax
      have h1 : rem3Cost .right S r = rem3Cost .right S r0 + 19 * q := by
        rw [hr_eq, rem3Cost_add_mul_six .right S r0 q hr0_ge]
      have h2 : rem3Cost .left (bitXor4 S mask) (r + kU) =
          rem3Cost .left (bitXor4 S mask) (r0 + kU) + 19 * q := by
        rw [hadd, rem3Cost_add_mul_six .left (bitXor4 S mask) (r0 + kU) q (by omega)]
      dsimp only
      rw [h1, h2]
      omega

private def stepFastMask4 {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ A then 1 else 0 else 0) +
  (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ A then 2 else 0 else 0) +
  (if h2 : 2 < n then if (⟨2, h2⟩ : Fin n) ∈ A then 4 else 0 else 0) +
  (if h3 : 3 < n then if (⟨3, h3⟩ : Fin n) ∈ A then 8 else 0 else 0)

private lemma stepFastMask4_lt {n : ℕ} (A : Finset (Fin n)) : stepFastMask4 A < 16 := by
  dsimp [stepFastMask4]
  split_ifs <;> omega

private def bitQuad (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) +
  (if b2 then 4 else 0) + (if b3 then 8 else 0)

private lemma bitQuad_mod2 (b0 b1 b2 b3 : Bool) :
    bitQuad b0 b1 b2 b3 % 2 = if b0 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bitQuad_div2_mod2 (b0 b1 b2 b3 : Bool) :
    (bitQuad b0 b1 b2 b3 / 2) % 2 = if b1 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bitQuad_div4_mod2 (b0 b1 b2 b3 : Bool) :
    (bitQuad b0 b1 b2 b3 / 4) % 2 = if b2 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bitQuad_div8_mod2 (b0 b1 b2 b3 : Bool) :
    (bitQuad b0 b1 b2 b3 / 8) % 2 = if b3 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bitXor4_bitQuad (b0 b1 b2 b3 a0 a1 a2 a3 : Bool) :
    bitXor4 (bitQuad b0 b1 b2 b3) (bitQuad a0 a1 a2 a3) =
      bitQuad (bne b0 a0) (bne b1 a1) (bne b2 a2) (bne b3 a3) := by
  dsimp only [bitXor4]
  rw [bitQuad_mod2, bitQuad_mod2, bitQuad_div2_mod2, bitQuad_div2_mod2,
    bitQuad_div4_mod2, bitQuad_div4_mod2, bitQuad_div8_mod2, bitQuad_div8_mod2]
  have e0 : (if (if b0 then 1 else 0) ≠ (if a0 then 1 else 0) then 1 else 0) =
      if bne b0 a0 then 1 else 0 := by cases b0 <;> cases a0 <;> rfl
  have e1 : (if (if b1 then 1 else 0) ≠ (if a1 then 1 else 0) then 2 else 0) =
      if bne b1 a1 then 2 else 0 := by cases b1 <;> cases a1 <;> rfl
  have e2 : (if (if b2 then 1 else 0) ≠ (if a2 then 1 else 0) then 4 else 0) =
      if bne b2 a2 then 4 else 0 := by cases b2 <;> cases a2 <;> rfl
  have e3 : (if (if b3 then 1 else 0) ≠ (if a3 then 1 else 0) then 8 else 0) =
      if bne b3 a3 then 8 else 0 := by cases b3 <;> cases a3 <;> rfl
  rw [e0, e1, e2, e3]
  rfl

private lemma bitAnd4_bitQuad (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    bitAnd4 (bitQuad a0 a1 a2 a3) (bitQuad b0 b1 b2 b3) =
      bitQuad (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) := by
  dsimp only [bitAnd4]
  rw [bitQuad_mod2, bitQuad_mod2, bitQuad_div2_mod2, bitQuad_div2_mod2,
    bitQuad_div4_mod2, bitQuad_div4_mod2, bitQuad_div8_mod2, bitQuad_div8_mod2]
  have e0 : (if (if a0 then 1 else 0) = 1 ∧ (if b0 then 1 else 0) = 1 then 1 else 0) =
      if a0 && b0 then 1 else 0 := by cases a0 <;> cases b0 <;> rfl
  have e1 : (if (if a1 then 1 else 0) = 1 ∧ (if b1 then 1 else 0) = 1 then 2 else 0) =
      if a1 && b1 then 2 else 0 := by cases a1 <;> cases b1 <;> rfl
  have e2 : (if (if a2 then 1 else 0) = 1 ∧ (if b2 then 1 else 0) = 1 then 4 else 0) =
      if a2 && b2 then 4 else 0 := by cases a2 <;> cases b2 <;> rfl
  have e3 : (if (if a3 then 1 else 0) = 1 ∧ (if b3 then 1 else 0) = 1 then 8 else 0) =
      if a3 && b3 then 8 else 0 := by cases a3 <;> cases b3 <;> rfl
  rw [e0, e1, e2, e3]
  rfl

private lemma bitXor4_15_bitQuad (b0 b1 b2 b3 : Bool) :
    bitXor4 15 (bitQuad b0 b1 b2 b3) = bitQuad (!b0) (!b1) (!b2) (!b3) := by
  have h15 : (15 : ℕ) = bitQuad true true true true := rfl
  rw [h15, bitXor4_bitQuad]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bitAnd4_xor15_bitQuad (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    bitAnd4 (bitQuad a0 a1 a2 a3) (bitXor4 15 (bitQuad b0 b1 b2 b3)) =
      bitQuad (a0 && !b0) (a1 && !b1) (a2 && !b2) (a3 && !b3) := by
  rw [bitXor4_15_bitQuad, bitAnd4_bitQuad]

private lemma bool_sdiff_eq (b a : Bool) (h : a = true → b = true) :
    (b && !a) = bne b a ∧ (a && b) = a := by
  cases b <;> cases a <;> simp_all

private lemma bool_union_eq (b a : Bool) (h : a = true → b = false) :
    (b || a) = bne b a ∧ (a && !b) = a := by
  cases b <;> cases a <;> simp_all

private def memBit {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Bool :=
  if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ s) else false

private lemma memBit_sdiff {n : ℕ} (k : ℕ) (L A : Finset (Fin n)) :
    memBit k (L \ A) = (memBit k L && !(memBit k A)) := by
  by_cases h : k < n <;> simp [memBit, h, Finset.mem_sdiff]

private lemma memBit_union {n : ℕ} (k : ℕ) (L A : Finset (Fin n)) :
    memBit k (L ∪ A) = (memBit k L || memBit k A) := by
  by_cases h : k < n <;> simp [memBit, h, Finset.mem_union]

private lemma fastMask4_eq_bitQuad {n : ℕ} (u : BridgeState n) :
    fastMask4 u = bitQuad (memBit 0 u.left) (memBit 1 u.left)
      (memBit 2 u.left) (memBit 3 u.left) := by
  simp only [fastMask4_def, bitQuad, memBit]
  congr 1
  · congr 1
    · congr 1
      · split_ifs <;> simp_all
      · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma stepFastMask4_eq_bitQuad {n : ℕ} (A : Finset (Fin n)) :
    stepFastMask4 A = bitQuad (memBit 0 A) (memBit 1 A) (memBit 2 A) (memBit 3 A) := by
  simp only [stepFastMask4, bitQuad, memBit]
  congr 1
  · congr 1
    · congr 1
      · split_ifs <;> simp_all
      · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma memBit_subset_imp {n : ℕ} {A L : Finset (Fin n)} (hsub : A ⊆ L) (k : ℕ) :
    memBit k A = true → memBit k L = true := by
  intro ha
  simp only [memBit] at ha ⊢
  split_ifs at ha ⊢ with h
  exact decide_eq_true (hsub (of_decide_eq_true ha))

private lemma memBit_compl_imp {n : ℕ} {A L : Finset (Fin n)} (hsub : A ⊆ Lᶜ) (k : ℕ) :
    memBit k A = true → memBit k L = false := by
  intro ha
  simp only [memBit] at ha ⊢
  split_ifs at ha ⊢ with h
  exact decide_eq_false (Finset.mem_compl.mp (hsub (of_decide_eq_true ha)))

private lemma fastMask4_sdiff {n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ L) :
    fastMask4 (⟨L \ A, .right⟩ : BridgeState n) =
      bitXor4 (fastMask4 ⟨L, .left⟩) (stepFastMask4 A) ∧
    bitAnd4 (stepFastMask4 A) (fastMask4 ⟨L, .left⟩) = stepFastMask4 A := by
  have h0 := bool_sdiff_eq (memBit 0 L) (memBit 0 A) (memBit_subset_imp hsub 0)
  have h1 := bool_sdiff_eq (memBit 1 L) (memBit 1 A) (memBit_subset_imp hsub 1)
  have h2 := bool_sdiff_eq (memBit 2 L) (memBit 2 A) (memBit_subset_imp hsub 2)
  have h3 := bool_sdiff_eq (memBit 3 L) (memBit 3 A) (memBit_subset_imp hsub 3)
  rw [fastMask4_eq_bitQuad, fastMask4_eq_bitQuad, stepFastMask4_eq_bitQuad]
  simp only [memBit_sdiff]
  rw [h0.1, h1.1, h2.1, h3.1, bitXor4_bitQuad, bitAnd4_bitQuad, h0.2, h1.2, h2.2, h3.2]
  exact ⟨rfl, rfl⟩

private lemma fastMask4_union {n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ Lᶜ) :
    fastMask4 (⟨L ∪ A, .left⟩ : BridgeState n) =
      bitXor4 (fastMask4 ⟨L, .right⟩) (stepFastMask4 A) ∧
    bitAnd4 (stepFastMask4 A) (bitXor4 15 (fastMask4 ⟨L, .right⟩)) = stepFastMask4 A := by
  have h0 := bool_union_eq (memBit 0 L) (memBit 0 A) (memBit_compl_imp hsub 0)
  have h1 := bool_union_eq (memBit 1 L) (memBit 1 A) (memBit_compl_imp hsub 1)
  have h2 := bool_union_eq (memBit 2 L) (memBit 2 A) (memBit_compl_imp hsub 2)
  have h3 := bool_union_eq (memBit 3 L) (memBit 3 A) (memBit_compl_imp hsub 3)
  rw [fastMask4_eq_bitQuad, fastMask4_eq_bitQuad, stepFastMask4_eq_bitQuad]
  simp only [memBit_union]
  rw [h0.1, h1.1, h2.1, h3.1, bitXor4_bitQuad, bitAnd4_xor15_bitQuad,
    h0.2, h1.2, h2.2, h3.2]
  exact ⟨rfl, rfl⟩

private lemma pop4_bitQuad (b0 b1 b2 b3 : Bool) :
    pop4 (bitQuad b0 b1 b2 b3) =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma pop4_stepFastMask4 {n : ℕ} (A : Finset (Fin n)) :
    pop4 (stepFastMask4 A) = (A.filter (fun i : Fin n ↦ i.val < 4)).card := by
  have hbij : (A.filter (fun i : Fin n ↦ i.val < 4)).card =
      ((Finset.range 4).filter (fun k ↦ memBit k A = true)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi.2, by simp [memBit, i.isLt, hi.1]⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hkn : k < n := by
        by_contra hnot
        simp [memBit, hnot] at hk
      have hkmem : (⟨k, hkn⟩ : Fin n) ∈ A := by
        simpa [memBit, hkn] using hk.2
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨hkmem, hk.1⟩, rfl⟩
  rw [hbij, Finset.card_filter, stepFastMask4_eq_bitQuad, pop4_bitQuad]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.add_assoc]

private lemma card_split_fast4 {n : ℕ} (A : Finset (Fin n)) :
    pop4 (stepFastMask4 A) + (stepSlowSet 4 A).card = A.card := by
  have hslow : (stepSlowSet 4 A).card = (A.filter (fun i : Fin n ↦ 4 ≤ i.val)).card := by
    rw [stepSlowSet_def]
    exact Finset.card_image_of_injective _ strictMono_crossingTime.injective
  have hcongr : A.filter (fun i : Fin n ↦ ¬ i.val < 4) =
      A.filter (fun i : Fin n ↦ 4 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
  rw [pop4_stepFastMask4, hslow, ← hcongr,
    Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ i.val < 4)]

private lemma maxFast4_bitQuad (b0 b1 b2 b3 : Bool) :
    maxFast4 (bitQuad b0 b1 b2 b3) =
      if b3 then 4 else if b2 then 3 else if b1 then 2 else if b0 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma maxFast4_le_moveCost {n : ℕ} (A : Finset (Fin n)) :
    maxFast4 (stepFastMask4 A) ≤ moveCost A := by
  rw [stepFastMask4_eq_bitQuad, maxFast4_bitQuad]
  have hmem : ∀ (k : ℕ), memBit k A = true → k + 1 ≤ moveCost A := by
    intro k hk
    simp only [memBit] at hk
    split_ifs at hk with hkn
    have hi : (⟨k, hkn⟩ : Fin n) ∈ A := of_decide_eq_true hk
    have hle := crossingTime_le_moveCost hi
    rw [crossingTime_def] at hle
    exact hle
  split_ifs with h3 h2 h1 h0
  · exact hmem 3 h3
  · exact hmem 2 h2
  · exact hmem 1 h1
  · exact hmem 0 h0
  · omega

/-! ### Exact Capacity-3 Cost Potential and Step/Schedule Invariants -/

/-- Exact capacity-`3` cost potential `pot3Cost u : ℤ`. -/
def pot3Cost {n : ℕ} (u : BridgeState n) : ℤ :=
  normStride 3 5 (slowSet 4 u) + (rem3Cost u.torch (fastMask4 u) (slowSet 4 u).card : ℤ)

theorem pot3Cost_def {n : ℕ} (u : BridgeState n) :
    pot3Cost u =
      normStride 3 5 (slowSet 4 u) + (rem3Cost u.torch (fastMask4 u) (slowSet 4 u).card : ℤ) := by
  rfl

/-- Core step invariant for capacity `c = 3`: every valid crossing `BridgeStep 3 n u v A`
satisfies `pot3Cost u + (1 on slow return) ≤ moveCost A + pot3Cost v`. -/
theorem pot3_step {n : ℕ} {u v : BridgeState n} {A : Finset (Fin n)}
    (hstep : BridgeStep 3 n u v A) :
    pot3Cost u + (if u.torch = .right ∧ (stepSlowSet 4 A).Nonempty then (1 : ℤ) else 0) ≤
      (moveCost A : ℤ) + pot3Cost v := by
  have hne : A.Nonempty := hstep.nonempty
  have hcap : A.card ≤ 3 := hstep.card_le
  have hcard_split := card_split_fast4 A
  have hk_min : 1 ≤ pop4 (stepFastMask4 A) + (stepSlowSet 4 A).card := by
    have := hne.card_pos
    omega
  have hk_max : pop4 (stepFastMask4 A) + (stepSlowSet 4 A).card ≤ 3 := by omega
  cases hstep with
  | @forward L A hsub hne hcap =>
    obtain ⟨hmask_next, hokMask⟩ := fastMask4_sdiff hsub
    obtain ⟨hDslow, hsdiff_eq⟩ := stepSlowSet_sdiff (K := 4) hsub
    have hrem := validStep3_all_nat .left (S := fastMask4 ⟨L, .left⟩)
      (r := (slowSet 4 ⟨L, .left⟩).card)
      (mask := stepFastMask4 A) (kU := (stepSlowSet 4 A).card)
      (fastMask4_lt _) (stepFastMask4_lt A) (by omega)
      hokMask hk_min hk_max (fun _ ↦ Finset.card_le_card hDslow)
    have hrnext : (slowSet 4 (⟨L \ A, .right⟩ : BridgeState n)).card =
        (slowSet 4 ⟨L, .left⟩).card - (stepSlowSet 4 A).card := by
      rw [hsdiff_eq, Finset.card_sdiff_of_subset hDslow]
    have hbonus : (if (⟨L, .left⟩ : BridgeState n).torch = .right ∧
        (stepSlowSet 4 A).Nonempty then (1 : ℤ) else 0) = 0 := by
      simp
    rw [hbonus, add_zero]
    rcases Nat.eq_zero_or_pos (stepSlowSet 4 A).card with hk0 | hkpos
    · have hDslow_empty : stepSlowSet 4 A = ∅ := Finset.card_eq_zero.mp hk0
      have hU_eq : slowSet 4 (⟨L \ A, .right⟩ : BridgeState n) = slowSet 4 ⟨L, .left⟩ := by
        rw [hsdiff_eq, hDslow_empty, Finset.sdiff_empty]
      have hmf : (maxFast4 (stepFastMask4 A) : ℤ) ≤ (moveCost A : ℤ) :=
        Int.ofNat_le.mpr (maxFast4_le_moveCost A)
      simp only [hk0, ↓reduceIte, Nat.sub_zero] at hrem
      have hremZ : (rem3Cost .left (fastMask4 ⟨L, .left⟩) (slowSet 4 ⟨L, .left⟩).card : ℤ) ≤
          (maxFast4 (stepFastMask4 A) : ℤ) +
            (rem3Cost .right (bitXor4 (fastMask4 ⟨L, .left⟩) (stepFastMask4 A))
              (slowSet 4 ⟨L, .left⟩).card : ℤ) := by
        exact_mod_cast hrem
      simp only [pot3Cost_def, hmask_next, hU_eq]
      omega
    · have Dne : (stepSlowSet 4 A).Nonempty := Finset.card_pos.mp hkpos
      have hnorm := normStride_sdiff_le (c := 3) (by omega) 5 hDslow Dne (by omega)
        (fun x hx ↦ slowSet_ge hx)
      rw [← hsdiff_eq] at hnorm
      have hd0_le : ((stepSlowSet 4 A).max' Dne : ℤ) ≤ (moveCost A : ℤ) := by
        have hmem : (stepSlowSet 4 A).max' Dne ∈
            (A.filter (fun i : Fin n ↦ 4 ≤ i.val)).image crossingTime := by
          rw [← stepSlowSet_def]
          exact Finset.max'_mem _ Dne
        rcases Finset.mem_image.mp hmem with ⟨i, hi, hi_eq⟩
        rw [Finset.mem_filter] at hi
        exact Int.ofNat_le.mpr (hi_eq ▸ crossingTime_le_moveCost hi.1)
      have hk_ne : (stepSlowSet 4 A).card ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte] at hrem
      have hremZ : (rem3Cost .left (fastMask4 ⟨L, .left⟩) (slowSet 4 ⟨L, .left⟩).card : ℤ) ≤
          5 + (if (slowSet 4 ⟨L, .left⟩).card % 3 = 1 ∧ (stepSlowSet 4 A).card = 2
            then (1 : ℤ) else 0) +
            (rem3Cost .right (bitXor4 (fastMask4 ⟨L, .left⟩) (stepFastMask4 A))
              ((slowSet 4 ⟨L, .left⟩).card - (stepSlowSet 4 A).card) : ℤ) := by
        exact_mod_cast hrem
      simp only [pot3Cost_def, hmask_next, hrnext]
      split_ifs at hnorm hremZ <;> omega
  | @backward L A hsub hne hcap =>
    obtain ⟨hmask_next, hokMask⟩ := fastMask4_union hsub
    obtain ⟨hdisj, hunion_eq⟩ := stepSlowSet_union (K := 4) hsub
    have hrem := validStep3_all_nat .right (S := fastMask4 ⟨L, .right⟩)
      (r := (slowSet 4 ⟨L, .right⟩).card)
      (mask := stepFastMask4 A) (kU := (stepSlowSet 4 A).card)
      (fastMask4_lt _) (stepFastMask4_lt A) (by omega)
      hokMask hk_min hk_max (fun h ↦ by contradiction)
    have hrnext : (slowSet 4 (⟨L ∪ A, .left⟩ : BridgeState n)).card =
        (slowSet 4 ⟨L, .right⟩).card + (stepSlowSet 4 A).card := by
      rw [hunion_eq, Finset.card_union_of_disjoint hdisj]
    rcases Nat.eq_zero_or_pos (stepSlowSet 4 A).card with hk0 | hkpos
    · have hDslow_empty : stepSlowSet 4 A = ∅ := Finset.card_eq_zero.mp hk0
      have hU_eq : slowSet 4 (⟨L ∪ A, .left⟩ : BridgeState n) = slowSet 4 ⟨L, .right⟩ := by
        rw [hunion_eq, hDslow_empty, Finset.union_empty]
      have hnot : ¬ (stepSlowSet 4 A).Nonempty := by simp [hDslow_empty]
      have hmf : (maxFast4 (stepFastMask4 A) : ℤ) ≤ (moveCost A : ℤ) :=
        Int.ofNat_le.mpr (maxFast4_le_moveCost A)
      simp only [hk0, ↓reduceIte, Nat.add_zero] at hrem
      have hremZ : (rem3Cost .right (fastMask4 ⟨L, .right⟩) (slowSet 4 ⟨L, .right⟩).card : ℤ) ≤
          (maxFast4 (stepFastMask4 A) : ℤ) +
            (rem3Cost .left (bitXor4 (fastMask4 ⟨L, .right⟩) (stepFastMask4 A))
              (slowSet 4 ⟨L, .right⟩).card : ℤ) := by
        exact_mod_cast hrem
      simp only [pot3Cost_def, hmask_next, hU_eq, hnot, and_false, ↓reduceIte]
      omega
    · have Dne : (stepSlowSet 4 A).Nonempty := Finset.card_pos.mp hkpos
      have hsubU : slowSet 4 (⟨L, .right⟩ : BridgeState n) ⊆
          slowSet 4 (⟨L ∪ A, .left⟩ : BridgeState n) := by
        rw [hunion_eq]
        exact Finset.subset_union_left
      have hnorm : normStride 3 5 (slowSet 4 (⟨L, .right⟩ : BridgeState n)) ≤
          normStride 3 5 (slowSet 4 (⟨L ∪ A, .left⟩ : BridgeState n)) :=
        normStride_subset_le (by omega) 5 hsubU (fun x hx ↦ slowSet_ge hx)
      have h5_le : (5 : ℤ) ≤ (moveCost A : ℤ) := by
        obtain ⟨d0, hd0⟩ := Dne
        have hd0_ge : 5 ≤ d0 := stepSlowSet_ge hd0
        rw [stepSlowSet_def, Finset.mem_image] at hd0
        rcases hd0 with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        have hle := crossingTime_le_moveCost hi.1
        omega
      have hk_ne : (stepSlowSet 4 A).card ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte] at hrem
      have hremZ : (rem3Cost .right (fastMask4 ⟨L, .right⟩) (slowSet 4 ⟨L, .right⟩).card : ℤ) ≤
          4 + (rem3Cost .left (bitXor4 (fastMask4 ⟨L, .right⟩) (stepFastMask4 A))
            ((slowSet 4 ⟨L, .right⟩).card + (stepSlowSet 4 A).card) : ℤ) := by
        exact_mod_cast hrem
      simp only [pot3Cost_def, hmask_next, hrnext, Dne, and_true, ↓reduceIte]
      omega

/-- Schedule potential lower bound for capacity `c = 3`. -/
theorem pot3_schedule {n : ℕ} {u v : BridgeState n} (s : BridgeSchedule 3 n u v) :
    pot3Cost u ≤ (s.cost : ℤ) + pot3Cost v := by
  induction s with
  | nil => simp
  | @cons u v w A h rest ih =>
    have h1 := pot3_step h
    have hnonneg : (0 : ℤ) ≤
        if u.torch = .right ∧ (stepSlowSet 4 A).Nonempty then 1 else 0 := by
      split_ifs <;> omega
    rw [BridgeSchedule.cost_cons]
    push_cast
    omega

/-- Predicate asserting that a capacity-`c` schedule performs at least one backward trip from the
right bank to the left bank with crossing time at least `5` (i.e., carrying a slow person). -/
def BridgeSchedule.hasSlowReturn {c n : ℕ} :
    {u v : BridgeState n} → BridgeSchedule c n u v → Prop
  | _, _, .nil _ => False
  | u, _, .cons A _ rest => (u.torch = .right ∧ 5 ≤ moveCost A) ∨ rest.hasSlowReturn

@[simp]
theorem BridgeSchedule.hasSlowReturn_nil {c n : ℕ} (u : BridgeState n) :
    (BridgeSchedule.nil u : BridgeSchedule c n u u).hasSlowReturn ↔ False :=
  Iff.rfl

@[simp]
theorem BridgeSchedule.hasSlowReturn_cons {c n : ℕ} {u v w : BridgeState n}
    (A : Finset (Fin n)) (h : BridgeStep c n u v A) (rest : BridgeSchedule c n v w) :
    (BridgeSchedule.cons A h rest).hasSlowReturn ↔
      (u.torch = .right ∧ 5 ≤ moveCost A) ∨ rest.hasSlowReturn :=
  Iff.rfl

private lemma stepSlowSet_nonempty_of_five_le {n : ℕ} {A : Finset (Fin n)}
    (h5 : 5 ≤ moveCost A) : (stepSlowSet 4 A).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hle : moveCost A ≤ 4 := moveCost_le_iff.mpr fun i hi ↦ by
    by_contra! hgt
    rw [crossingTime_def] at hgt
    have hmem : crossingTime i ∈ stepSlowSet 4 A := by
      rw [stepSlowSet_def]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩, rfl⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  omega

/-- Strict `+1` potential lower bound when a capacity-`3` schedule executes at least one slow
backward crossing (`torch = .right` and `5 ≤ moveCost A`). -/
theorem pot3_schedule_of_hasSlowReturn {n : ℕ} {u v : BridgeState n}
    {s : BridgeSchedule 3 n u v} (hslow : s.hasSlowReturn) :
    pot3Cost u + 1 ≤ (s.cost : ℤ) + pot3Cost v := by
  induction s with
  | nil => simp at hslow
  | @cons u v w A h rest ih =>
    rw [BridgeSchedule.hasSlowReturn_cons] at hslow
    rw [BridgeSchedule.cost_cons]
    rcases hslow with ⟨htorch, h5⟩ | hrest
    · have hne : (stepSlowSet 4 A).Nonempty := stepSlowSet_nonempty_of_five_le h5
      have h1 := pot3_step h
      have h2 := pot3_schedule rest
      simp only [htorch, hne, and_self, ↓reduceIte] at h1
      push_cast
      omega
    · have h1 := pot3_step h
      have h2 := ih hrest
      have hnonneg : (0 : ℤ) ≤
          if u.torch = .right ∧ (stepSlowSet 4 A).Nonempty then 1 else 0 := by
        split_ifs <;> omega
      push_cast
      omega

/-! ### Exact Evaluation on Terminal and Canonical States `S_k` -/

@[simp]
theorem pot3Cost_terminal (n : ℕ) : pot3Cost (terminalState n) = 0 := by
  have hs : slowSet 4 (terminalState n) = ∅ := by simp [slowSet_def, terminalState_def]
  have hf : fastMask4 (terminalState n) = 0 := by simp [fastMask4_def, terminalState_def]
  have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
  have htorch : (terminalState n).torch = .right := by simp [terminalState_def]
  rw [pot3Cost_def, hs, hf, htorch, normStride_def, hd, strideSum_nil, Finset.card_empty,
    ceilDiv_zero_left]
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
  rfl

private lemma fastMask4_canonicalState {n k : ℕ} (hkn : k ≤ n) :
    fastMask4 (canonicalState n k) =
      (if 0 < k then 1 else 0) + (if 1 < k then 2 else 0) +
      (if 2 < k then 4 else 0) + (if 3 < k then 8 else 0) := by
  rw [fastMask4_def, canonicalState_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  congr 1
  · congr 1
    · congr 1
      · split_ifs <;> omega
      · split_ifs <;> omega
    · split_ifs <;> omega
  · split_ifs <;> omega

/-- Exact potential values `pot3Cost (canonicalState n k)` for `1 ≤ k ≤ 6` (`k ≤ n`):
`1, 2, 3, 7, 9, 14`. -/
theorem pot3Cost_canonicalState_init {n k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hkn : k ≤ n) :
    pot3Cost (canonicalState n k) = match k with
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 7
      | 5 => 9
      | _ => 14 := by
  have htorch : (canonicalState n k).torch = .left := by simp [canonicalState_def]
  have hf := fastMask4_canonicalState hkn
  have hs : slowSet 4 (canonicalState n k) = Finset.Icc 5 k := slowSet_canonicalState 4 n k hkn
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hIcc : Finset.Icc 5 1 = ∅ := rfl
    have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
    have hf1 : fastMask4 (canonicalState n 1) = 1 := by simp [hf]
    rw [pot3Cost_def, htorch, hf1, hs, hIcc, normStride_def, hd, strideSum_nil,
      Finset.card_empty, ceilDiv_zero_left]
    rfl
  · have hIcc : Finset.Icc 5 2 = ∅ := rfl
    have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
    have hf2 : fastMask4 (canonicalState n 2) = 3 := by simp [hf]
    rw [pot3Cost_def, htorch, hf2, hs, hIcc, normStride_def, hd, strideSum_nil,
      Finset.card_empty, ceilDiv_zero_left]
    rfl
  · have hIcc : Finset.Icc 5 3 = ∅ := rfl
    have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
    have hf3 : fastMask4 (canonicalState n 3) = 7 := by simp [hf]
    rw [pot3Cost_def, htorch, hf3, hs, hIcc, normStride_def, hd, strideSum_nil,
      Finset.card_empty, ceilDiv_zero_left]
    rfl
  · have hIcc : Finset.Icc 5 4 = ∅ := rfl
    have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
    have hf4 : fastMask4 (canonicalState n 4) = 15 := by simp [hf]
    rw [pot3Cost_def, htorch, hf4, hs, hIcc, normStride_def, hd, strideSum_nil,
      Finset.card_empty, ceilDiv_zero_left]
    rfl
  · have hIcc : Finset.Icc 5 4 = ∅ := rfl
    have hd : descList (Finset.Icc 5 5) = [5] := by
      rw [descList_Icc_cons 5 5 (by omega) (by omega), hIcc]
      simp [descList_def]
    have hcard : (Finset.Icc 5 5).card = 1 := by simp
    have hceil : ceilDiv 1 3 = 1 := by simp [ceilDiv_def]
    have hf5 : fastMask4 (canonicalState n 5) = 15 := by simp [hf]
    have hss : strideSum 3 [5] = 5 := by
      rw [strideSum_cons, List.drop_nil, strideSum_nil]
    have hrc : rem3Cost .left 15 1 = 9 := by decide
    rw [pot3Cost_def, htorch, hf5, hs, normStride_def, hd, hcard, hceil, hss, hrc]
    rfl
  · have hIcc : Finset.Icc 5 4 = ∅ := rfl
    have hd : descList (Finset.Icc 5 6) = [6, 5] := by
      rw [descList_Icc_cons 5 6 (by omega) (by omega),
        descList_Icc_cons 5 5 (by omega) (by omega), hIcc]
      simp [descList_def]
    have hcard : (Finset.Icc 5 6).card = 2 := by simp
    have hceil : ceilDiv 2 3 = 1 := by simp [ceilDiv_def]
    have hf6 : fastMask4 (canonicalState n 6) = 15 := by simp [hf]
    have hss : strideSum 3 [6, 5] = 6 := by
      rw [strideSum_cons, List.drop_of_length_le (by simp), strideSum_nil]
    have hrc : rem3Cost .left 15 2 = 13 := by decide
    rw [pot3Cost_def, htorch, hf6, hs, normStride_def, hd, hcard, hceil, hss, hrc]
    rfl

private lemma strideSum_three_Icc (m : ℕ) (hm : 4 ≤ m) :
    6 * (strideSum 3 (descList (Finset.Icc 5 m)) : ℤ) =
      (m : ℤ) ^ 2 + 3 * (m : ℤ) +
        if m % 3 = 0 then -18 else if m % 3 = 1 then -28 else -10 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 8 with hlt8 | hge8
    · have hcases : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      have hIcc : Finset.Icc 5 4 = ∅ := rfl
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hIcc]
        simp [descList_def]
      · rw [descList_Icc_cons 5 5 (by omega) (by omega), hIcc]
        simp [descList_def]
      · rw [descList_Icc_cons 5 6 (by omega) (by omega),
          descList_Icc_cons 5 5 (by omega) (by omega), hIcc]
        simp [descList_def]
      · rw [descList_Icc_cons 5 7 (by omega) (by omega),
          descList_Icc_cons 5 6 (by omega) (by omega),
          descList_Icc_cons 5 5 (by omega) (by omega), hIcc]
        simp [descList_def]
    · rw [strideSum_Icc_add 3 4 m (by omega) (by omega)]
      have ih3 := ih (m - 3) (by omega) (by omega)
      have hmod : (m - 3) % 3 = m % 3 := by omega
      have hm_sub : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := Nat.cast_sub (by omega)
      rw [hmod, hm_sub] at ih3
      push_cast
      split_ifs at ih3 ⊢ <;> nlinarith

private lemma rem3Cost_left_15_base :
    ∀ r < 15, 3 ≤ r →
      6 * rem3Cost .left 15 r = 19 * r +
        (if r % 2 = 0 then 3 else 0) +
        (if r % 3 = 0 then 33 else if r % 3 = 1 then 35 else 31) := by
  decide

private lemma rem3Cost_left_15_eq (r : ℕ) (hr : 3 ≤ r) :
    6 * (rem3Cost .left 15 r : ℤ) = 19 * (r : ℤ) +
      (if r % 2 = 0 then 3 else 0) +
      (if r % 3 = 0 then 33 else if r % 3 = 1 then 35 else 31) := by
  by_cases hr15 : r < 15
  · have hb := rem3Cost_left_15_base r hr15 hr
    split_ifs at hb ⊢ <;> omega
  · set q := (r - 9) / 6
    set r0 := 9 + (r - 9) % 6
    have hr_eq : r = r0 + 6 * q := by omega
    have hr0_ge : 9 ≤ r0 := by omega
    have hr0_lt : r0 < 15 := by omega
    have hb := rem3Cost_left_15_base r0 hr0_lt (by omega)
    have hrem := rem3Cost_add_mul_six .left 15 r0 q hr0_ge
    rw [← hr_eq] at hrem
    have hmod2 : r % 2 = r0 % 2 := by omega
    have hmod3 : r % 3 = r0 % 3 := by omega
    rw [hrem, hmod2, hmod3]
    split_ifs at hb ⊢ <;> omega

/-- Exact closed-form integer identity `36 * pot3Cost (canonicalState n k)` for `7 ≤ k ≤ n`. -/
theorem pot3Cost_canonicalState_eq {n k : ℕ} (hk7 : 7 ≤ k) (hkn : k ≤ n) :
    36 * pot3Cost (canonicalState n k) = 6 * (k : ℤ) ^ 2 + 72 * (k : ℤ) - 181 +
      (if k % 2 = 0 then 9 else -9) + (if k % 3 = 0 then -8 else 4) := by
  have hfast : fastMask4 (canonicalState n k) = 15 := by
    rw [fastMask4_canonicalState hkn]
    simp [(by omega : 0 < k), (by omega : 1 < k), (by omega : 2 < k), (by omega : 3 < k)]
  have hs : slowSet 4 (canonicalState n k) = Finset.Icc 5 k := slowSet_canonicalState 4 n k hkn
  have hcard : (slowSet 4 (canonicalState n k)).card = k - 4 := by
    rw [hs, Nat.card_Icc]
    omega
  have hceil : 3 * (ceilDiv (k - 4) 3 : ℤ) = (k : ℤ) - 4 +
      if (k - 4) % 3 = 0 then 0 else if (k - 4) % 3 = 1 then 2 else 1 := by
    simp only [ceilDiv_def]
    split_ifs <;> omega
  have htorch : (canonicalState n k).torch = .left := by simp [canonicalState_def]
  have hsm := strideSum_three_Icc k (by omega)
  have hrem := rem3Cost_left_15_eq (k - 4) (by omega)
  have hm_sub : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := Nat.cast_sub (by omega)
  rw [hm_sub] at hrem
  have hm2 : (k - 4) % 2 = k % 2 := by omega
  rw [hm2] at hrem
  rw [pot3Cost_def, normStride_def, hfast, htorch, hcard, hs]
  have hk_mod3 :
      ((k % 3 = 0) → (k - 4) % 3 = 2) ∧
      ((k % 3 = 1) → (k - 4) % 3 = 0) ∧
      ((k % 3 = 2) → (k - 4) % 3 = 1) := by
    refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h3 | h3 | h3
  · have hr3 := hk_mod3.1 h3
    split_ifs at hsm hceil hrem ⊢ <;> omega
  · have hr3 := hk_mod3.2.1 h3
    split_ifs at hsm hceil hrem ⊢ <;> omega
  · have hr3 := hk_mod3.2.2 h3
    split_ifs at hsm hceil hrem ⊢ <;> omega

end Papers.arxiv_2608_05190

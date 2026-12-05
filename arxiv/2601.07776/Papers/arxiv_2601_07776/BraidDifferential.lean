module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "On wall-crossing coordinates
   in Cerf theory", arXiv:2601.07776v1, https://arxiv.org/abs/2601.07776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07776.Pinning

/-!
# Braid Matrices, Differential Transport, and Half-Twist Pinning

This module defines the braid product `B_β(z)`, the differential transport product `P_β(z)`, the
iterated Morse differentials `∂_k = P_{β≤k}(z) P_{w₀}(0)` along a normal-form Cerf diagram, and
verifies that evaluating `P_{w₀}(0)` on the Garside half-twist word equals `longestPinningP`.

## Main definitions

* `Papers.arxiv_2601_07776.takeCoords`: coordinate prefix restriction `Fin m → R`.
* `Papers.arxiv_2601_07776.braidMatrix`: `B_β(z) = B_{i₁}(z₁) ⋯ B_{iₗ}(zₗ)`.
* `Papers.arxiv_2601_07776.differentialMatrix`: `P_β(z) = P_{iₗ}(zₗ) ⋯ P_{i₁}(z₁)`.
* `Papers.arxiv_2601_07776.iteratedDifferential`, `iteratedDifferentialEx21`,
  `iteratedDifferentialUnsigned`: the Morse differential `∂_k` after `k` crossings using
  `P_{w₀}(0)`, `Example 2.1`, or unsigned `W₀`.
* `Papers.arxiv_2601_07776.halfTwistWord`: the Garside half-twist positive braid word for `w₀`.

## Main results

* `Papers.arxiv_2601_07776.differentialMatrix_mul_braidMatrix` and
  `braidMatrix_mul_differentialMatrix`: `P_β(z) B_β(z) = 1` and `B_β(z) P_β(z) = 1`.
* `Papers.arxiv_2601_07776.iteratedDifferential_succ`: inductive handleslide-crossing step
  `∂_{k+1} = P_{i_{k+1}}(z_{k+1}) ∂_k`.
* `Papers.arxiv_2601_07776.differentialMatrix_halfTwistWord_zero`:
  `P_{w₀}(0) = longestPinningP R n`.

## Source correspondence

* Section 2.2 (`1_Coordinates.tex`, eq. (2.3), `eq:B_is_inverseP`): `B_β(z)`, `P_β(z)`, and
  `P_β(z)⁻¹ = B_β(z)`.
* Section 2.3 (`1_Coordinates.tex`, eq. (2.7), `eq:differentials_crossing2`):
  `∂_k = P_{i_k}(z_k) ⋯ P_{i₁}(z₁) ∂₀` with `∂₀ = P_{w₀}(0)`.
-/

public section

namespace Papers.arxiv_2601_07776

open Matrix TauCeti

universe u

/-! ### Braid matrices `B_β(z)`, differential matrices `P_β(z)`, and iterated differentials -/

section BraidAndDifferentialProducts

/-- Extract the first `m` coordinates of `z : Fin l → R` when `m ≤ l`. -/
@[expose] def takeCoords (R : Type u) {l : ℕ} (z : Fin l → R) (m : ℕ) (hm : m ≤ l) : Fin m → R :=
  fun j ↦ z ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩

@[simp]
theorem takeCoords_apply {R : Type u} {l : ℕ} (z : Fin l → R) (m : ℕ) (hm : m ≤ l) (j : Fin m) :
    takeCoords R z m hm j = z ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
  rfl

variable (R : Type u) [CommRing R]

/-- The braid matrix `B_β(z₁, …, zₗ) = B_{i₁}(z₁) ⋯ B_{iₗ}(zₗ)` attached to a positive braid word
`β` of length `l` and variables `z : Fin l → R`, defined via the canonical `PaperLib` carrier
`BraidVariety.braidWordMatrix`. -/
def braidMatrix {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) :
    Matrix (Fin n) (Fin n) R :=
  _root_.BraidVariety.braidWordMatrix (R := R) β z

/-- Definitional bridge identifying `braidMatrix` with `BraidVariety.braidWordMatrix`. -/
theorem braidMatrix_eq_braidWordMatrix {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) :
    braidMatrix R β z = _root_.BraidVariety.braidWordMatrix (R := R) β z := by
  rw [braidMatrix]

/-- The differential transport matrix `P_β(z₁, …, zₗ) = P_{iₗ}(zₗ) ⋯ P_{i₁}(z₁)` attached to a
positive braid word `β` of length `l` and variables `z : Fin l → R`. -/
def differentialMatrix {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) :
    Matrix (Fin n) (Fin n) R :=
  match β with
  | [] => 1
  | i :: β' => differentialMatrix β' (fun j ↦ z j.succ) * pinningP R n i (z 0)

/-- The Morse differential `∂_k = P_{i_k}(z_k) ⋯ P_{i₁}(z₁) P_{w₀}(0)` right after the `k`-th
crossing (`0 ≤ k ≤ β.length`) in a normal-form Cerf diagram (`1_Coordinates.tex`, eq. (2.7)). -/
def iteratedDifferential {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) (k : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  differentialMatrix R (β.take k)
      (takeCoords R z (β.take k).length (List.length_take.le.trans (Nat.min_le_right k β.length))) *
    longestPinningP R n

/-- Variant of `iteratedDifferential` using the literal `Example 2.1` differential
`longestDiffEx21 R n`. -/
def iteratedDifferentialEx21 {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) (k : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  differentialMatrix R (β.take k)
      (takeCoords R z (β.take k).length (List.length_take.le.trans (Nat.min_le_right k β.length))) *
    longestDiffEx21 R n

/-- Variant of `iteratedDifferential` using the unsigned permutation matrix `W₀`
(`1_Coordinates.tex`, eq. (2.8)). -/
def iteratedDifferentialUnsigned {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  differentialMatrix R (β.take k)
      (takeCoords R z (β.take k).length (List.length_take.le.trans (Nat.min_le_right k β.length))) *
    longestUnsigned R n

variable {R}

@[simp]
theorem braidMatrix_nil (n : ℕ) (z : Fin 0 → R) :
    braidMatrix R ([] : PositiveBraidWord n) z = 1 := by
  rw [braidMatrix]
  exact _root_.BraidVariety.braidWordMatrix_nil z

@[simp]
theorem braidMatrix_cons {n : ℕ} (i : Fin (n - 1)) (β : PositiveBraidWord n)
    (z : Fin (i :: β).length → R) :
    braidMatrix R (i :: β) z = pinningB R n i (z 0) * braidMatrix R β (fun j ↦ z j.succ) := by
  rw [braidMatrix, braidMatrix, pinningB_eq_braidGeneratorMatrix]
  exact _root_.BraidVariety.braidWordMatrix_cons i β z

@[simp]
theorem differentialMatrix_nil (n : ℕ) (z : Fin 0 → R) :
    differentialMatrix R ([] : PositiveBraidWord n) z = 1 := by
  rw [differentialMatrix]

@[simp]
theorem differentialMatrix_cons {n : ℕ} (i : Fin (n - 1)) (β : PositiveBraidWord n)
    (z : Fin (i :: β).length → R) :
    differentialMatrix R (i :: β) z =
      differentialMatrix R β (fun j ↦ z j.succ) * pinningP R n i (z 0) := by
  rw [differentialMatrix]

theorem iteratedDifferential_def {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) :
    iteratedDifferential R β z k =
      differentialMatrix R (β.take k)
          (takeCoords R z (β.take k).length
            (List.length_take.le.trans (Nat.min_le_right k β.length))) *
        longestPinningP R n := by
  rw [iteratedDifferential]

theorem iteratedDifferentialEx21_def {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) :
    iteratedDifferentialEx21 R β z k =
      differentialMatrix R (β.take k)
          (takeCoords R z (β.take k).length
            (List.length_take.le.trans (Nat.min_le_right k β.length))) *
        longestDiffEx21 R n := by
  rw [iteratedDifferentialEx21]

theorem iteratedDifferentialUnsigned_def {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) :
    iteratedDifferentialUnsigned R β z k =
      differentialMatrix R (β.take k)
          (takeCoords R z (β.take k).length
            (List.length_take.le.trans (Nat.min_le_right k β.length))) *
        longestUnsigned R n := by
  rw [iteratedDifferentialUnsigned]

theorem iteratedDifferential_eq_smul_ex21 {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) :
    iteratedDifferential R β z k =
      (-1 : R) ^ (n - 1) • iteratedDifferentialEx21 R β z k := by
  rw [iteratedDifferential_def, iteratedDifferentialEx21_def,
    longestPinningP_eq_smul_longestDiffEx21, Matrix.mul_smul]

/-- `P_β(z) * B_β(z) = 1` over any commutative ring (eq. (2.3)). -/
@[simp]
theorem differentialMatrix_mul_braidMatrix {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → R) :
    differentialMatrix R β z * braidMatrix R β z = 1 := by
  induction β with
  | nil => simp
  | cons i β' ih =>
    rw [differentialMatrix_cons, braidMatrix_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pinningP R n i (z 0)), pinningP_mul_pinningB, Matrix.one_mul, ih]

/-- `B_β(z) * P_β(z) = 1` over any commutative ring (eq. (2.3)). -/
@[simp]
theorem braidMatrix_mul_differentialMatrix {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → R) :
    braidMatrix R β z * differentialMatrix R β z = 1 := by
  induction β with
  | nil => simp
  | cons i β' ih =>
    rw [braidMatrix_cons, differentialMatrix_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (braidMatrix R β' _), ih, Matrix.one_mul, pinningB_mul_pinningP]

@[simp]
theorem det_braidMatrix {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) :
    (braidMatrix R β z).det = 1 := by
  rw [braidMatrix]
  exact _root_.BraidVariety.det_braidWordMatrix β z

@[simp]
theorem det_differentialMatrix {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) :
    (differentialMatrix R β z).det = 1 := by
  induction β with
  | nil => simp
  | cons i β' ih => simp [ih]

@[simp]
theorem det_iteratedDifferential {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) (k : ℕ) :
    (iteratedDifferential R β z k).det = 1 := by
  simp [iteratedDifferential_def]

@[simp]
theorem det_iteratedDifferentialEx21 {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) : (iteratedDifferentialEx21 R β z k).det = 1 := by
  simp [iteratedDifferentialEx21_def]

@[simp]
theorem det_iteratedDifferentialUnsigned {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    (k : ℕ) : (iteratedDifferentialUnsigned R β z k).det = (-1 : R) ^ n.choose 2 := by
  simp [iteratedDifferentialUnsigned_def]

@[simp]
theorem iteratedDifferential_zero {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R) :
    iteratedDifferential R β z 0 = longestPinningP R n := by
  simp [iteratedDifferential_def]

/-- Step-by-step transport of the Morse differential across a handleslide-and-crossing pair
(eq. (2.6)–(2.7)): `∂_{k+1} = P_{i_{k+1}}(z_{k+1}) ∂_k = s_{i_{k+1}} x_{i_{k+1}}(-z_{k+1}) ∂_k`. -/
theorem iteratedDifferential_succ {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → R)
    {k : ℕ} (hk : k < β.length) :
    iteratedDifferential R β z (k + 1) =
      pinningP R n (β[k]) (z ⟨k, hk⟩) * iteratedDifferential R β z k := by
  suffices h :
      differentialMatrix R (β.take (k + 1))
          (takeCoords R z (β.take (k + 1)).length
            (List.length_take.le.trans (Nat.min_le_right (k + 1) β.length))) =
        pinningP R n (β[k]) (z ⟨k, hk⟩) *
          differentialMatrix R (β.take k)
            (takeCoords R z (β.take k).length
              (List.length_take.le.trans (Nat.min_le_right k β.length))) by
    rw [iteratedDifferential_def, h, Matrix.mul_assoc, iteratedDifferential_def]
  induction β generalizing k with
  | nil => simp at hk
  | cons i β' ih =>
    cases k with
    | zero =>
      simp only [List.take_succ_cons, List.take_zero, differentialMatrix_cons,
        differentialMatrix_nil, Matrix.one_mul, Matrix.mul_one, List.getElem_cons_zero]
      rfl
    | succ k' =>
      have hk' : k' < β'.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.take_succ_cons, differentialMatrix_cons, List.getElem_cons_succ]
      have h1 :
          (fun j : Fin (β'.take (k' + 1)).length ↦
            takeCoords R z (i :: β'.take (k' + 1)).length
              (List.length_take.le.trans (Nat.min_le_right (k' + 1 + 1) (i :: β').length))
              j.succ) =
          takeCoords R (fun m : Fin β'.length ↦ z m.succ) (β'.take (k' + 1)).length
            (List.length_take.le.trans (Nat.min_le_right (k' + 1) β'.length)) := rfl
      have h2 :
          (fun j : Fin (β'.take k').length ↦
            takeCoords R z (i :: β'.take k').length
              (List.length_take.le.trans (Nat.min_le_right (k' + 1) (i :: β').length))
              j.succ) =
          takeCoords R (fun m : Fin β'.length ↦ z m.succ) (β'.take k').length
            (List.length_take.le.trans (Nat.min_le_right k' β'.length)) := rfl
      rw [h1, h2, ih (fun m ↦ z m.succ) hk', Matrix.mul_assoc]
      rfl

/-- Mapping a ring homomorphism entrywise commutes with `pinningB`, `pinningP`, `longestPinningP`,
`longestDiffEx21`, `longestUnsigned`, `braidMatrix`, `differentialMatrix`, and
`iteratedDifferential`. -/
@[simp]
theorem map_pinningB {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningB R n i z).map f = pinningB S n i (f z) := by
  rw [pinningB_eq_braidGeneratorMatrix, pinningB_eq_braidGeneratorMatrix]
  exact _root_.BraidVariety.map_braidGeneratorMatrix f i z

@[simp]
theorem map_pinningP {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (i : Fin (n - 1)) (z : R) :
    (pinningP R n i z).map f = pinningP S n i (f z) := by
  ext r c
  simp only [Matrix.map_apply, pinningP_apply]
  split_ifs <;> simp [Matrix.one_apply]

@[simp]
theorem map_longestPinningP {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (longestPinningP R n).map f = longestPinningP S n := by
  ext r c
  simp only [Matrix.map_apply, longestPinningP_apply]
  split_ifs <;> simp

@[simp]
theorem map_longestDiffEx21 {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (longestDiffEx21 R n).map f = longestDiffEx21 S n := by
  ext r c
  simp only [Matrix.map_apply, longestDiffEx21_apply]
  split_ifs <;> simp

@[simp]
theorem map_longestUnsigned {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (longestUnsigned R n).map f = longestUnsigned S n := by
  ext r c
  simp only [Matrix.map_apply, longestUnsigned_apply]
  split_ifs <;> simp

@[simp]
theorem map_braidMatrix {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (β : PositiveBraidWord n) (z : Fin β.length → R) :
    (braidMatrix R β z).map f = braidMatrix S β (f ∘ z) := by
  ext r c
  rw [braidMatrix_eq_braidWordMatrix, braidMatrix_eq_braidWordMatrix,
    ← _root_.BraidVariety.coe_braidWordGL, Matrix.map_apply,
    ← Matrix.GeneralLinearGroup.map_apply, _root_.BraidVariety.map_braidWordGL,
    _root_.BraidVariety.coe_braidWordGL]

@[simp]
theorem map_differentialMatrix {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (β : PositiveBraidWord n) (z : Fin β.length → R) :
    (differentialMatrix R β z).map f = differentialMatrix S β (f ∘ z) := by
  induction β with
  | nil =>
    ext r c
    simp [Matrix.one_apply]
  | cons i β' ih =>
    rw [differentialMatrix_cons, Matrix.map_mul, ih, map_pinningP]
    rfl

@[simp]
theorem map_iteratedDifferential {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (β : PositiveBraidWord n) (z : Fin β.length → R) (k : ℕ) :
    (iteratedDifferential R β z k).map f = iteratedDifferential S β (f ∘ z) k := by
  rw [iteratedDifferential_def, Matrix.map_mul, map_differentialMatrix, map_longestPinningP,
    iteratedDifferential_def]
  rfl

@[simp]
theorem map_iteratedDifferentialEx21 {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (β : PositiveBraidWord n) (z : Fin β.length → R) (k : ℕ) :
    (iteratedDifferentialEx21 R β z k).map f = iteratedDifferentialEx21 S β (f ∘ z) k := by
  rw [iteratedDifferentialEx21_def, Matrix.map_mul, map_differentialMatrix, map_longestDiffEx21,
    iteratedDifferentialEx21_def]
  rfl

@[simp]
theorem map_iteratedDifferentialUnsigned {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (β : PositiveBraidWord n) (z : Fin β.length → R) (k : ℕ) :
    (iteratedDifferentialUnsigned R β z k).map f = iteratedDifferentialUnsigned S β (f ∘ z) k := by
  rw [iteratedDifferentialUnsigned_def, Matrix.map_mul, map_differentialMatrix, map_longestUnsigned,
    iteratedDifferentialUnsigned_def]
  rfl

end BraidAndDifferentialProducts

section HalfTwistWord

variable (R : Type u) [CommRing R]

private def liftGen {m : ℕ} (i : Fin (m + 1 - 1)) : Fin (m + 2 - 1) :=
  ⟨i.val, by have := i.isLt; omega⟩

/-- The Garside half-twist positive braid word `(σ₁ ⋯ σ_{n-1}) (σ₁ ⋯ σ_{n-2}) ⋯ (σ₁)` lifting
`w₀ ∈ Sₙ`. -/
def halfTwistWord : (n : ℕ) → PositiveBraidWord n
  | 0 => []
  | 1 => []
  | m + 2 =>
    (List.finRange (m + 2 - 1) : PositiveBraidWord (m + 2)) ++
      ((halfTwistWord (m + 1)).map liftGen)

private theorem differentialMatrix_append {n : ℕ} (β₁ β₂ : PositiveBraidWord n)
    (z : Fin (β₁ ++ β₂).length → R) :
    differentialMatrix R (β₁ ++ β₂) z =
      differentialMatrix R β₂ (fun j ↦ z ⟨β₁.length + j.val, by rw [List.length_append]; omega⟩) *
        differentialMatrix R β₁ (fun j ↦ z ⟨j.val, by rw [List.length_append]; omega⟩) := by
  induction β₁ with
  | nil => simp
  | cons i β₁' ih =>
    simp only [List.cons_append, differentialMatrix_cons]
    rw [ih (fun j ↦ z j.succ), Matrix.mul_assoc]
    congr 1
    congr 1
    ext j
    congr 1
    ext
    dsimp
    omega

private theorem differentialMatrix_finRange_zero (m : ℕ) :
    differentialMatrix R (List.finRange (m + 1) : PositiveBraidWord (m + 2)) (fun _ ↦ 0) =
      Matrix.of fun r c : Fin (m + 2) ↦
        if c.val = 0 then (if r.val = m + 1 then (-1 : R) ^ (m + 1) else 0)
        else if r.val + 1 = c.val then 1 else 0 := by
  have hgen : ∀ k : ℕ, k ≤ m + 1 →
      differentialMatrix R ((List.finRange (m + 1)).take k : PositiveBraidWord (m + 2))
          (fun _ ↦ 0) =
        Matrix.of fun r c : Fin (m + 2) ↦
          if c.val = 0 then (if r.val = k then (-1 : R) ^ k else 0)
          else if c.val ≤ k then (if r.val + 1 = c.val then 1 else 0)
          else if r = c then 1 else 0 := by
    intro k hk
    induction k with
    | zero =>
      ext r c
      simp only [List.take_zero, differentialMatrix_nil, Matrix.one_apply, Matrix.of_apply]
      by_cases hc : c.val = 0
      · have hc0 : c = 0 := Fin.ext hc
        subst hc0
        by_cases hr : r.val = 0 <;> simp [Fin.ext_iff, hr]
      · have hnot : ¬ c.val ≤ 0 := by omega
        simp only [hc, hnot, ↓reduceIte]
    | succ k' ih =>
      have hk' : k' < m + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk
      have htake : (List.finRange (m + 1)).take (k' + 1) =
          (List.finRange (m + 1)).take k' ++ [⟨k', hk'⟩] := by
        have hlen : k' < (List.finRange (m + 1)).length := by simpa using hk'
        rw [List.take_add_one, List.getElem?_eq_getElem hlen]
        simp
      rw [htake, differentialMatrix_append]
      have hsingle : differentialMatrix R [⟨k', hk'⟩] (fun _ ↦ (0 : R)) =
          pinningS R (m + 2) ⟨k', hk'⟩ := by
        simp [differentialMatrix, pinningS_def]
      rw [hsingle, ih (Nat.le_of_lt hk')]
      ext r c
      rw [pinningS_mul_apply]
      simp only [Matrix.of_apply, val_lowerStrand, val_upperStrand, Fin.ext_iff]
      by_cases hc0 : c.val = 0
      · split_ifs <;>
          first
          | (exfalso; omega)
          | simp_all [pow_succ]
      · by_cases hcle : c.val ≤ k'
        · have hle : c.val ≤ k' + 1 := by omega
          split_ifs <;>
            first
            | exact neg_zero
            | rfl
            | (exfalso; omega)
        · by_cases hceq : c.val = k' + 1
          · have hle : c.val ≤ k' + 1 := by omega
            split_ifs <;>
              first
              | exact neg_zero
              | rfl
              | (exfalso; omega)
          · have hnot : ¬ c.val ≤ k' + 1 := by omega
            split_ifs <;>
              first
              | exact neg_zero
              | rfl
              | (exfalso; omega)
  have hfull := hgen (m + 1) (le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  rw [hfull]
  ext r c
  have hcle : c.val ≤ m + 1 := Nat.lt_succ_iff.mp c.isLt
  simp [hcle]

private theorem pinningP_liftGen_lt {m : ℕ} (i : Fin (m + 1 - 1)) (a : R)
    {r c : Fin (m + 2)} (hr : r.val < m + 1) (hc : c.val < m + 1) :
    pinningP R (m + 2) (liftGen i) a r c = pinningP R (m + 1) i a ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
  simp only [pinningP_apply, liftGen, Fin.ext_iff, val_lowerStrand, val_upperStrand,
    Matrix.one_apply]

private theorem pinningP_liftGen_outer {m : ℕ} (i : Fin (m + 1 - 1)) (a : R)
    {r c : Fin (m + 2)} (hout : ¬ r.val < m + 1 ∨ ¬ c.val < m + 1) :
    pinningP R (m + 2) (liftGen i) a r c = if r = c then 1 else 0 := by
  have hi : i.val < m := by simpa only [Nat.add_sub_cancel] using i.isLt
  have hrlt := r.isLt
  have hclt := c.isLt
  simp only [pinningP_apply, liftGen, Fin.ext_iff, val_lowerStrand, val_upperStrand,
    Matrix.one_apply]
  rcases hout with hr | hc <;> split_ifs <;> first | rfl | (exfalso; omega)

private theorem differentialMatrix_map_liftGen_nat {m : ℕ} (β : PositiveBraidWord (m + 1))
    (f : ℕ → R) :
    differentialMatrix R (β.map liftGen) (fun j ↦ f j.val) =
      Matrix.of fun r c : Fin (m + 2) ↦
        if hr : r.val < m + 1 then
          if hc : c.val < m + 1 then
            differentialMatrix R β (fun j ↦ f j.val) ⟨r.val, hr⟩ ⟨c.val, hc⟩
          else 0
        else if r = c then 1 else 0 := by
  induction β generalizing f with
  | nil =>
    have hmap : (([] : PositiveBraidWord (m + 1)).map liftGen) = [] := rfl
    have hmat : differentialMatrix R (([] : PositiveBraidWord (m + 1)).map liftGen)
        (fun j ↦ f j.val) = 1 := by
      rw [hmap, differentialMatrix_nil]
    rw [hmat]
    ext r c
    have hr' := r.isLt
    have hc' := c.isLt
    simp only [Matrix.one_apply, Matrix.of_apply]
    by_cases hr : r.val < m + 1 <;> by_cases hc : c.val < m + 1
    · simp only [hr, hc, ↓reduceDIte, differentialMatrix_nil, Matrix.one_apply, Fin.ext_iff]
    · have hne : r ≠ c := fun h ↦ hc (h ▸ hr)
      simp only [hr, hc, ↓reduceDIte, hne, ↓reduceIte]
    · have hne : r ≠ c := fun h ↦ hr (h.symm ▸ hc)
      simp only [hr, ↓reduceDIte, hne, ↓reduceIte]
    · have hrc : r = c := Fin.ext (by omega)
      subst hrc
      simp only [hr, ↓reduceDIte, ↓reduceIte]
  | cons i β' ih =>
    have hmap : (i :: β').map liftGen = liftGen i :: β'.map liftGen := rfl
    have hlhs :
        differentialMatrix R ((i :: β').map liftGen) (fun j ↦ f j.val) =
          differentialMatrix R (β'.map liftGen) (fun j ↦ f (j.val + 1)) *
            pinningP R (m + 2) (liftGen i) (f 0) := by
      rw [hmap, differentialMatrix_cons]
      rfl
    have hrhs :
        differentialMatrix R (i :: β') (fun j ↦ f j.val) =
          differentialMatrix R β' (fun j ↦ f (j.val + 1)) * pinningP R (m + 1) i (f 0) := by
      rw [differentialMatrix_cons]
      rfl
    rw [hlhs, hrhs, ih (fun k ↦ f (k + 1))]
    ext r c
    rw [Matrix.mul_apply]
    by_cases hr : r.val < m + 1 <;> by_cases hc : c.val < m + 1
    · simp only [Matrix.of_apply, hr, hc, ↓reduceDIte, Matrix.mul_apply]
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (if hk : (Fin.last (m + 1)).val < m + 1 then
              differentialMatrix R β' (fun j ↦ f (j.val + 1)) ⟨r.val, hr⟩
                ⟨(Fin.last (m + 1)).val, hk⟩
            else 0) * pinningP R (m + 2) (liftGen i) (f 0) (Fin.last (m + 1)) c = 0 := by
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (k.castSucc : Fin (m + 2)).val < m + 1 := k.isLt
      rw [dite_eq_left_of_eq_true (eq_true hk), pinningP_liftGen_lt R i (f 0) hk hc]
      rfl
    · simp only [Matrix.of_apply, hr, hc, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val < m + 1
      · rw [dite_eq_left_of_eq_true (eq_true hk), pinningP_liftGen_outer R i (f 0) (Or.inr hc)]
        have hne : k ≠ c := fun h ↦ hc (h ▸ hk)
        simp [hne]
      · rw [dite_eq_right_of_eq_false (eq_false hk), zero_mul]
    · simp only [Matrix.of_apply, hr, dite_false]
      rw [Finset.sum_eq_single r _ (by simp)]
      · have hne : r ≠ c := fun h ↦ hr (h ▸ hc)
        rw [pinningP_liftGen_outer R i (f 0) (Or.inl hr)]
        simp [hne]
      · intro k _ hkr
        simp [hkr.symm]
    · simp only [Matrix.of_apply, hr, dite_false]
      rw [Finset.sum_eq_single r _ (by simp)]
      · have hr' := r.isLt
        have hc' := c.isLt
        have hrc : r = c := Fin.ext (by omega)
        subst hrc
        rw [pinningP_liftGen_outer R i (f 0) (Or.inl hr)]
        simp
      · intro k _ hkr
        simp [hkr.symm]

/-- Evaluating `P_β(0)` on the Garside half-twist word `halfTwistWord n` yields
`longestPinningP R n` (`1_Coordinates.tex`, eq. (2.7): `∂₀ = P_{w₀}(0)`). -/
theorem differentialMatrix_halfTwistWord_zero (n : ℕ) :
    differentialMatrix R (halfTwistWord n) (fun _ ↦ 0) = longestPinningP R n := by
  induction n with
  | zero => ext r; exact r.elim0
  | succ n' ih =>
    cases n' with
    | zero =>
      rw [show halfTwistWord (0 + 1) = [] from rfl, differentialMatrix_nil]
      ext r c
      fin_cases r; fin_cases c
      simp
    | succ m =>
      rw [halfTwistWord, differentialMatrix_append]
      have h1 := differentialMatrix_finRange_zero R m
      have h2 := differentialMatrix_map_liftGen_nat R (halfTwistWord (m + 1)) (fun _ ↦ 0)
      rw [ih] at h2
      change differentialMatrix R ((halfTwistWord (m + 1)).map liftGen) (fun _ ↦ 0) *
          differentialMatrix R (List.finRange (m + 1) : PositiveBraidWord (m + 2)) (fun _ ↦ 0) =
        longestPinningP R (m + 2)
      rw [h2, h1]
      ext r c
      rw [Matrix.mul_apply]
      by_cases hc : c.val = 0
      · have hc0 : c = 0 := Fin.ext hc
        subst hc0
        rw [Finset.sum_eq_single (Fin.last (m + 1)) _ (by simp)]
        · have hnot : ¬ (Fin.last (m + 1)).val < m + 1 := by simp
          simp only [Matrix.of_apply, hnot, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
            longestPinningP_apply]
          have hr_lt := r.isLt
          have hrev : r = Fin.rev (0 : Fin (m + 2)) ↔ r.val = m + 1 := by
            simp only [Fin.ext_iff, Fin.val_rev, Fin.val_zero]; omega
          by_cases hrm : r.val = m + 1
          · have hrc : r = Fin.rev (0 : Fin (m + 2)) := hrev.mpr hrm
            simp [hrc]
          · have hrlast : r ≠ Fin.last (m + 1) := fun h ↦ hrm (by simp [h])
            simp [hrlast]
        · intro k _ hk
          have hk' : k.val ≠ m + 1 := fun h ↦ hk (Fin.ext (by simp [h]))
          simp [Matrix.of_apply, hk']
      · have hck : c.val - 1 < m + 1 := by have := c.isLt; omega
        let k₀ : Fin (m + 2) := ⟨c.val - 1, by omega⟩
        rw [Finset.sum_eq_single k₀ _ (by simp)]
        · have hsucc : k₀.val + 1 = c.val := by dsimp [k₀]; omega
          simp only [Matrix.of_apply, hc, ↓reduceIte, hsucc, mul_one, longestPinningP_apply]
          have hr_lt := r.isLt
          have hrev : r = Fin.rev c ↔ r.val + c.val = m + 1 := by
            simp only [Fin.ext_iff, Fin.val_rev]; omega
          by_cases hrc : r = Fin.rev c
          · have hsum := hrev.mp hrc
            split_ifs <;>
              first
              | (congr 1; dsimp [k₀]; omega)
              | (exfalso; simp only [Fin.ext_iff, Fin.val_rev, k₀] at *; omega)
          · have hnsum : r.val + c.val ≠ m + 1 := fun h ↦ hrc (hrev.mpr h)
            split_ifs <;>
              first
              | rfl
              | (exfalso; simp only [Fin.ext_iff, Fin.val_rev, k₀] at *; omega)
        · intro k _ hk
          have hk' : k.val + 1 ≠ c.val := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
          have hright :
              (if c.val = 0 then (if k.val = m + 1 then (-1 : R) ^ (m + 1) else 0)
               else if k.val + 1 = c.val then 1 else 0) = 0 := by
            simp [hc, hk']
          simp only [Matrix.of_apply, hright, mul_zero]

end HalfTwistWord

end Papers.arxiv_2601_07776

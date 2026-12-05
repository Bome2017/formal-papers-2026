module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20495.Commutators

/-!
# Sharpness of Factor Rigidity at `n = 2` (`Q_8 ∗ Q_8 ≅ (1, -1)_Z ∗ (1, -1)_Z`)

This module formalizes the motivating `n = 2` non-uniqueness example from Section 2
(`jonas18583.tex`, §2, L49; `arXiv:2603.20495v3`) showing that Theorem 3.6 (`n ≥ 3`) is sharp:
for `Z = {±1} ≤ ℚˣ`, `Q_8 = (-1, -1)_Z` and `(1, -1)_Z` are non-isomorphic
(`isEmpty_quaternionLoop_mulEquiv_dihedral`), yet their central products are isomorphic
(`nonempty_quaternion_centralProduct_mulEquiv_dihedral`).
-/

public section

namespace Papers.arxiv_2603_20495

/-- Doubling parameters `(-1, -1)` over `Z = {±1} ≤ ℚˣ` defining the quaternion group
`Q_8 = (-1, -1)_Z` (`jonas18583.tex`, §2, L47, L49). -/
def q8Params : Fin 2 → signSubgroupRat :=
  fun _ ↦ ⟨-1, neg_one_mem_signSubgroupRat⟩

@[simp]
theorem q8Params_apply (k : Fin 2) :
    q8Params k = ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
  rfl

/-- Doubling parameters `(1, -1)` over `Z = {±1} ≤ ℚˣ` defining `(1, -1)_Z ≅ D_8`
(`jonas18583.tex`, §2, L49). -/
def d8Params : Fin 2 → signSubgroupRat :=
  ![⟨1, signSubgroupRat.one_mem⟩, ⟨-1, neg_one_mem_signSubgroupRat⟩]

@[simp]
theorem d8Params_zero : d8Params 0 = ⟨1, signSubgroupRat.one_mem⟩ := by
  rfl

@[simp]
theorem d8Params_one : d8Params 1 = ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
  rfl

private def signOfBool : Bool → signSubgroupRat
  | false => 1
  | true => ⟨-1, neg_one_mem_signSubgroupRat⟩

private def boolOfSign (z : signSubgroupRat) : Bool :=
  decide (z = ⟨-1, neg_one_mem_signSubgroupRat⟩)

private lemma mem_signSubgroupRat_eq (z : signSubgroupRat) :
    z = 1 ∨ z = ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
  have hne : (1 : signSubgroupRat) ≠ ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
    intro h
    have hq := congrArg (fun w : signSubgroupRat ↦ ((w : ℚˣ) : ℚ)) h
    norm_num at hq
  have hcard : ({(1 : signSubgroupRat), ⟨-1, neg_one_mem_signSubgroupRat⟩} :
      Finset signSubgroupRat).card = Fintype.card signSubgroupRat := by
    rw [Finset.card_pair hne, Fintype.card_congr signSubgroupRatEquivBool, Fintype.card_bool]
  have huniv := Finset.eq_univ_of_card _ hcard
  have hz : z ∈ ({(1 : signSubgroupRat), ⟨-1, neg_one_mem_signSubgroupRat⟩} :
      Finset signSubgroupRat) := by
    rw [huniv]
    exact Finset.mem_univ z
  simpa using hz

private lemma signOfBool_boolOfSign (z : signSubgroupRat) :
    signOfBool (boolOfSign z) = z := by
  rcases mem_signSubgroupRat_eq z with rfl | rfl
  · have hne : (1 : signSubgroupRat) ≠ ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
      intro heq
      have hq := congrArg (fun w : signSubgroupRat ↦ ((w : ℚˣ) : ℚ)) heq
      norm_num at hq
    simp [boolOfSign, hne, signOfBool]
  · simp [boolOfSign, signOfBool]

private lemma boolOfSign_signOfBool (b : Bool) :
    boolOfSign (signOfBool b) = b := by
  cases b
  · have hne : (1 : signSubgroupRat) ≠ ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
      intro heq
      have hq := congrArg (fun w : signSubgroupRat ↦ ((w : ℚˣ) : ℚ)) heq
      norm_num at hq
    simp [boolOfSign, signOfBool, hne]
  · simp [boolOfSign, signOfBool]

private lemma signOfBool_mul (a b : Bool) :
    signOfBool a * signOfBool b = signOfBool (xor a b) := by
  cases a <;> cases b <;> apply Subtype.ext <;> apply Units.ext <;> norm_num [signOfBool]

private def xor4 : Fin 4 → Fin 4 → Fin 4
  | 0, b => b
  | a, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | _, _ => 0

private lemma nat_testBit_lt4 {a : ℕ} (ha : a < 4) (k : ℕ) (hk : 2 ≤ k) :
    a.testBit k = false :=
  Nat.testBit_lt_two_pow
    (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hk))

private lemma xor4_val (a b : Fin 4) : (xor4 a b).val = a.val ^^^ b.val := by
  have h12 : (1 : ℕ) ^^^ 2 = 3 := Nat.eq_of_testBit_eq fun k ↦ by
    rw [Nat.testBit_xor]
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp [nat_testBit_lt4 (by decide : 1 < 4) (k + 2) (Nat.le_add_left 2 k),
        nat_testBit_lt4 (by decide : 2 < 4) (k + 2) (Nat.le_add_left 2 k),
        nat_testBit_lt4 (by decide : 3 < 4) (k + 2) (Nat.le_add_left 2 k)]
  have h13 : (1 : ℕ) ^^^ 3 = 2 := Nat.eq_of_testBit_eq fun k ↦ by
    rw [Nat.testBit_xor]
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp [nat_testBit_lt4 (by decide : 1 < 4) (k + 2) (Nat.le_add_left 2 k),
        nat_testBit_lt4 (by decide : 3 < 4) (k + 2) (Nat.le_add_left 2 k),
        nat_testBit_lt4 (by decide : 2 < 4) (k + 2) (Nat.le_add_left 2 k)]
  have h23 : (2 : ℕ) ^^^ 3 = 1 := Nat.eq_of_testBit_eq fun k ↦ by
    rw [Nat.testBit_xor]
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp [nat_testBit_lt4 (by decide : 2 < 4) (k + 2) (Nat.le_add_left 2 k),
        nat_testBit_lt4 (by decide : 3 < 4) (k + 2) (Nat.le_add_left 2 k),
        nat_testBit_lt4 (by decide : 1 < 4) (k + 2) (Nat.le_add_left 2 k)]
  have h21 : (2 : ℕ) ^^^ 1 = 3 := (Nat.xor_comm 1 2).symm.trans h12
  have h31 : (3 : ℕ) ^^^ 1 = 2 := (Nat.xor_comm 1 3).symm.trans h13
  have h32 : (3 : ℕ) ^^^ 2 = 1 := (Nat.xor_comm 2 3).symm.trans h23
  fin_cases a <;> fin_cases b <;>
    simp [xor4, Nat.zero_xor, Nat.xor_zero, Nat.xor_self, h12, h13, h23, h21, h31, h32]

private def q8MulBool : Fin 4 → Fin 4 → Bool
  | 0, _ => false
  | _, 0 => false
  | 1, 1 => true
  | 1, 2 => false
  | 1, 3 => true
  | 2, 1 => true
  | 2, 2 => true
  | 2, 3 => false
  | 3, 1 => false
  | 3, 2 => true
  | 3, 3 => true
  | _, _ => false

private def d8MulBool : Fin 4 → Fin 4 → Bool
  | 0, _ => false
  | _, 0 => false
  | 1, 1 => false
  | 1, 2 => false
  | 1, 3 => false
  | 2, 1 => true
  | 2, 2 => true
  | 2, 3 => false
  | 3, 1 => true
  | 3, 2 => true
  | 3, 3 => false
  | _, _ => false

private lemma neg1_mul_neg1 :
    (⟨-1, neg_one_mem_signSubgroupRat⟩ : signSubgroupRat) *
      ⟨-1, neg_one_mem_signSubgroupRat⟩ = 1 := by
  apply Subtype.ext
  apply Units.ext
  norm_num

private lemma loopMulCoeff_q8 (i j : Fin 4) :
    loopMulCoeff neg_one_mem_signSubgroupRat q8Params i.val j.val =
      signOfBool (q8MulBool i j) := by
  simp only [loopMulCoeff_succ, loopMulCoeff_zero_step, Fin.init]
  fin_cases i <;> fin_cases j <;>
    simp [signOfBool, q8MulBool, neg1_mul_neg1]

private lemma loopMulCoeff_d8 (i j : Fin 4) :
    loopMulCoeff neg_one_mem_signSubgroupRat d8Params i.val j.val =
      signOfBool (d8MulBool i j) := by
  simp only [loopMulCoeff_succ, loopMulCoeff_zero_step, Fin.init]
  fin_cases i <;> fin_cases j <;>
    simp [signOfBool, d8MulBool, neg1_mul_neg1]

/-- `Q_8 = (-1, -1)_Z` and `(1, -1)_Z` (with `Z = {±1} ≤ ℚˣ`) are not isomorphic: in `Q_8` only
`±1` satisfies `x * x = 1`, whereas `(1, -1)_Z` has at least three distinct elements (`1`, `-1`, and
`generator 0`) squaring to `1` (`jonas18583.tex`, §2, L49). -/
theorem isEmpty_quaternionLoop_mulEquiv_dihedral :
    IsEmpty
      (CayleyDicksonLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat q8Params ≃*
        CayleyDicksonLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat d8Params) := by
  refine ⟨fun φ ↦ ?_⟩
  let y₁ : CayleyDicksonLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat d8Params := 1
  let y₂ : CayleyDicksonLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat d8Params :=
    CayleyDicksonLoop.negOne
  let y₃ : CayleyDicksonLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat d8Params :=
    CayleyDicksonLoop.generator 0
  have hy₁ : y₁ * y₁ = 1 := mul_one 1
  have hy₂ : y₂ * y₂ = 1 := CayleyDicksonLoop.negOne_mul_negOne
  have hy₃ : y₃ * y₃ = 1 := by
    apply CayleyDicksonLoop.ext
    · rw [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.one_coeff,
        CayleyDicksonLoop.generator_coeff, CayleyDicksonLoop.generator_idx_val]
      change 1 * 1 * loopMulCoeff neg_one_mem_signSubgroupRat d8Params
          (1 : Fin 4).val (1 : Fin 4).val = 1
      rw [loopMulCoeff_d8 1 1]
      simp [d8MulBool, signOfBool]
    · apply Fin.ext
      simp [y₃, CayleyDicksonLoop.mul_idx_val, CayleyDicksonLoop.generator_idx_val,
        CayleyDicksonLoop.one_idx]
  have hy₁₂ : y₁ ≠ y₂ := (CayleyDicksonLoop.negOne_ne_one (by norm_num : (2 : ℚ) ≠ 0)).symm
  have hy₁₃ : y₁ ≠ y₃ := fun h ↦ by
    have hv := congrArg (fun x ↦ (CayleyDicksonLoop.idx x).val) h
    simp [y₁, y₃] at hv
  have hy₂₃ : y₂ ≠ y₃ := fun h ↦ by
    have hv := congrArg (fun x ↦ (CayleyDicksonLoop.idx x).val) h
    simp [y₂, y₃] at hv
  have hsq : ∀ x : CayleyDicksonLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat q8Params,
      x * x = 1 → x = 1 ∨ x = CayleyDicksonLoop.negOne := by
    rintro ⟨c, u⟩ hxx
    have hcoeff := congrArg CayleyDicksonLoop.coeff hxx
    rw [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.one_coeff] at hcoeff
    have hc := mem_signSubgroupRat_eq c
    have hc2 : c * c = 1 := by
      rcases hc with rfl | rfl
      · exact mul_one 1
      · exact neg1_mul_neg1
    change c * c * loopMulCoeff neg_one_mem_signSubgroupRat q8Params u.val u.val = 1 at hcoeff
    rw [hc2, one_mul, loopMulCoeff_q8 u u] at hcoeff
    by_cases hu : u = 0
    · subst hu
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (CayleyDicksonLoop.ext
          CayleyDicksonLoop.negOne_coeff.symm CayleyDicksonLoop.negOne_idx.symm)
    · exfalso
      have hq8 : ∀ i : Fin 4, i ≠ 0 →
          signOfBool (q8MulBool i i) = ⟨-1, neg_one_mem_signSubgroupRat⟩ := by
        intro i hi
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
        · rfl
      rw [hq8 u hu] at hcoeff
      have hq := congrArg (fun z : signSubgroupRat ↦ ((z : ℚˣ) : ℚ)) hcoeff
      norm_num at hq
  have hx₁ : φ.symm y₁ = 1 ∨ φ.symm y₁ = CayleyDicksonLoop.negOne :=
    hsq (φ.symm y₁) (by rw [← map_mul, hy₁, map_one])
  have hx₂ : φ.symm y₂ = 1 ∨ φ.symm y₂ = CayleyDicksonLoop.negOne :=
    hsq (φ.symm y₂) (by rw [← map_mul, hy₂, map_one])
  have hx₃ : φ.symm y₃ = 1 ∨ φ.symm y₃ = CayleyDicksonLoop.negOne :=
    hsq (φ.symm y₃) (by rw [← map_mul, hy₃, map_one])
  rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2 <;> rcases hx₃ with h3 | h3
  · exact hy₁₂ (φ.symm.injective (h1.trans h2.symm))
  · exact hy₁₂ (φ.symm.injective (h1.trans h2.symm))
  · exact hy₁₃ (φ.symm.injective (h1.trans h3.symm))
  · exact hy₂₃ (φ.symm.injective (h2.trans h3.symm))
  · exact hy₂₃ (φ.symm.injective (h2.trans h3.symm))
  · exact hy₁₃ (φ.symm.injective (h1.trans h3.symm))
  · exact hy₁₂ (φ.symm.injective (h1.trans h2.symm))
  · exact hy₁₂ (φ.symm.injective (h1.trans h2.symm))

private abbrev Q8Prod : Type :=
  CentralProduct ℚ 2 2 signSubgroupRat neg_one_mem_signSubgroupRat (fun _ ↦ q8Params)

private abbrev D8Prod : Type :=
  CentralProduct ℚ 2 2 signSubgroupRat neg_one_mem_signSubgroupRat (fun _ ↦ d8Params)

private abbrev LoopCode : Type :=
  Bool × Fin 4 × Fin 4

private def q8CodeMul (a b : LoopCode) : LoopCode :=
  (xor (xor a.1 b.1) (xor (q8MulBool a.2.1 b.2.1) (q8MulBool a.2.2 b.2.2)),
    xor4 a.2.1 b.2.1, xor4 a.2.2 b.2.2)

private def d8CodeMul (a b : LoopCode) : LoopCode :=
  (xor (xor a.1 b.1) (xor (d8MulBool a.2.1 b.2.1) (d8MulBool a.2.2 b.2.2)),
    xor4 a.2.1 b.2.1, xor4 a.2.2 b.2.2)

private def decodeQ8 (c : LoopCode) : Q8Prod :=
  ⟨signOfBool c.1, fun r ↦ if r = 0 then c.2.1 else c.2.2⟩

private def decodeD8 (c : LoopCode) : D8Prod :=
  ⟨signOfBool c.1, fun r ↦ if r = 0 then c.2.1 else c.2.2⟩

private lemma decodeQ8_encode (y : Q8Prod) :
    decodeQ8 (boolOfSign y.coeff, y.idx 0, y.idx 1) = y := by
  apply CentralProduct.ext
  · exact signOfBool_boolOfSign y.coeff
  · funext r
    fin_cases r <;> rfl

private lemma decodeD8_encode (x : D8Prod) :
    decodeD8 (boolOfSign x.coeff, x.idx 0, x.idx 1) = x := by
  apply CentralProduct.ext
  · exact signOfBool_boolOfSign x.coeff
  · funext r
    fin_cases r <;> rfl

private lemma decodeQ8_mul (a b : LoopCode) :
    decodeQ8 (q8CodeMul a b) = decodeQ8 a * decodeQ8 b := by
  apply CentralProduct.ext
  · rw [CentralProduct.mul_coeff, CentralProduct.prodMulCoeff_def, Fin.prod_univ_two]
    have h0a : (decodeQ8 a).idx 0 = a.2.1 := rfl
    have h1a : (decodeQ8 a).idx 1 = a.2.2 := rfl
    have h0b : (decodeQ8 b).idx 0 = b.2.1 := rfl
    have h1b : (decodeQ8 b).idx 1 = b.2.2 := rfl
    rw [h0a, h1a, h0b, h1b, loopMulCoeff_q8 a.2.1 b.2.1, loopMulCoeff_q8 a.2.2 b.2.2]
    dsimp only [decodeQ8, q8CodeMul]
    rw [signOfBool_mul, signOfBool_mul, signOfBool_mul]
  · funext r
    fin_cases r
    · apply Fin.ext
      simp only [decodeQ8, q8CodeMul, CentralProduct.mul_idx, CentralProduct.xorIdx_apply_val]
      exact xor4_val a.2.1 b.2.1
    · apply Fin.ext
      simp only [decodeQ8, q8CodeMul, CentralProduct.mul_idx, CentralProduct.xorIdx_apply_val]
      exact xor4_val a.2.2 b.2.2

private lemma decodeD8_mul (a b : LoopCode) :
    decodeD8 (d8CodeMul a b) = decodeD8 a * decodeD8 b := by
  apply CentralProduct.ext
  · rw [CentralProduct.mul_coeff, CentralProduct.prodMulCoeff_def, Fin.prod_univ_two]
    have h0a : (decodeD8 a).idx 0 = a.2.1 := rfl
    have h1a : (decodeD8 a).idx 1 = a.2.2 := rfl
    have h0b : (decodeD8 b).idx 0 = b.2.1 := rfl
    have h1b : (decodeD8 b).idx 1 = b.2.2 := rfl
    rw [h0a, h1a, h0b, h1b, loopMulCoeff_d8 a.2.1 b.2.1, loopMulCoeff_d8 a.2.2 b.2.2]
    dsimp only [decodeD8, d8CodeMul]
    rw [signOfBool_mul, signOfBool_mul, signOfBool_mul]
  · funext r
    fin_cases r
    · apply Fin.ext
      simp only [decodeD8, d8CodeMul, CentralProduct.mul_idx, CentralProduct.xorIdx_apply_val]
      exact xor4_val a.2.1 b.2.1
    · apply Fin.ext
      simp only [decodeD8, d8CodeMul, CentralProduct.mul_idx, CentralProduct.xorIdx_apply_val]
      exact xor4_val a.2.2 b.2.2

private def qElem₀Code : Fin 4 → LoopCode
  | 0 => (false, 0, 0)
  | 1 => (false, 1, 1)
  | 2 => (false, 2, 0)
  | 3 => (false, 3, 1)

private def qElem₁Code : Fin 4 → LoopCode
  | 0 => (false, 0, 0)
  | 1 => (false, 2, 3)
  | 2 => (false, 0, 1)
  | 3 => (false, 2, 2)

private def dElem₀Code : Fin 4 → LoopCode
  | 0 => (false, 0, 0)
  | 1 => (true, 1, 2)
  | 2 => (false, 2, 0)
  | 3 => (true, 3, 2)

private def dElem₁Code : Fin 4 → LoopCode
  | 0 => (false, 0, 0)
  | 1 => (false, 0, 2)
  | 2 => (true, 2, 3)
  | 3 => (true, 2, 1)

private def d8ToQ8Code (c : LoopCode) : LoopCode :=
  let r := q8CodeMul (qElem₀Code c.2.1) (qElem₁Code c.2.2)
  (xor c.1 r.1, r.2.1, r.2.2)

private def q8ToD8Code (c : LoopCode) : LoopCode :=
  let r := d8CodeMul (dElem₀Code c.2.1) (dElem₁Code c.2.2)
  (xor c.1 r.1, r.2.1, r.2.2)

private lemma q8ToD8Code_d8ToQ8Code (c : LoopCode) :
    q8ToD8Code (d8ToQ8Code c) = c := by
  rcases c with ⟨s, u₀, u₁⟩
  cases s <;> fin_cases u₀ <;> fin_cases u₁ <;> rfl

private lemma d8ToQ8Code_q8ToD8Code (c : LoopCode) :
    d8ToQ8Code (q8ToD8Code c) = c := by
  rcases c with ⟨s, v₀, v₁⟩
  cases s <;> fin_cases v₀ <;> fin_cases v₁ <;> rfl

private lemma xor_pair (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  rw [Bool.xor_assoc, Bool.xor_left_comm b c d, ← Bool.xor_assoc]

private lemma q8CodeMul_assoc (a b c : LoopCode) :
    q8CodeMul (q8CodeMul a b) c = q8CodeMul a (q8CodeMul b c) := by
  have h1 : ∀ x y z : Fin 4,
      xor (q8MulBool x y) (q8MulBool (xor4 x y) z) =
        xor (q8MulBool y z) (q8MulBool x (xor4 y z)) := by
    intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  have h2 : ∀ x y z : Fin 4, xor4 (xor4 x y) z = xor4 x (xor4 y z) := by
    intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  rcases a with ⟨sa, a₀, a₁⟩
  rcases b with ⟨sb, b₀, b₁⟩
  rcases c with ⟨sc, c₀, c₁⟩
  refine Prod.ext ?_ (Prod.ext (h2 a₀ b₀ c₀) (h2 a₁ b₁ c₁))
  dsimp only [q8CodeMul]
  have hb0 := h1 a₀ b₀ c₀
  have hb1 := h1 a₁ b₁ c₁
  rw [Bool.xor_right_comm (xor sa sb) _ sc, Bool.xor_assoc (xor (xor sa sb) sc),
    xor_pair (q8MulBool a₀ b₀) (q8MulBool a₁ b₁) _ _, hb0, hb1,
    xor_pair (q8MulBool b₀ c₀) (q8MulBool a₀ (xor4 b₀ c₀)) _ _, Bool.xor_assoc sa sb sc,
    ← Bool.xor_assoc (xor sa (xor sb sc)) _ _,
    ← Bool.xor_assoc sa (xor sb sc) _]

private lemma q8CodeMul_bool_left (s : Bool) (a b : LoopCode) :
    q8CodeMul (xor s a.1, a.2) b =
      (xor s (q8CodeMul a b).1, (q8CodeMul a b).2) := by
  rcases a with ⟨sa, a₀, a₁⟩
  cases s <;> cases sa <;> simp [q8CodeMul]

private lemma q8CodeMul_bool_right (s : Bool) (a b : LoopCode) :
    q8CodeMul a (xor s b.1, b.2) =
      (xor s (q8CodeMul a b).1, (q8CodeMul a b).2) := by
  rcases a with ⟨sa, a₀, a₁⟩
  rcases b with ⟨sb, b₀, b₁⟩
  cases s <;> cases sa <;> cases sb <;> simp [q8CodeMul]

private lemma qElem₀Code_mul_d8 (u v : Fin 4) :
    (xor (d8MulBool u v) (qElem₀Code (xor4 u v)).1, (qElem₀Code (xor4 u v)).2) =
      q8CodeMul (qElem₀Code u) (qElem₀Code v) := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma qElem₁Code_mul_d8 (u v : Fin 4) :
    (xor (d8MulBool u v) (qElem₁Code (xor4 u v)).1, (qElem₁Code (xor4 u v)).2) =
      q8CodeMul (qElem₁Code u) (qElem₁Code v) := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma qElem₀Code_comm (u v : Fin 4) :
    q8CodeMul (qElem₀Code u) (qElem₁Code v) =
      q8CodeMul (qElem₁Code v) (qElem₀Code u) := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma d8ToQ8Code_mul (a b : LoopCode) :
    d8ToQ8Code (d8CodeMul a b) = q8CodeMul (d8ToQ8Code a) (d8ToQ8Code b) := by
  rcases a with ⟨sa, u₀, u₁⟩
  rcases b with ⟨sb, v₀, v₁⟩
  have hmid :
      q8CodeMul (xor (d8MulBool u₀ v₀) (qElem₀Code (xor4 u₀ v₀)).1, (qElem₀Code (xor4 u₀ v₀)).2)
        (xor (d8MulBool u₁ v₁) (qElem₁Code (xor4 u₁ v₁)).1, (qElem₁Code (xor4 u₁ v₁)).2) =
      q8CodeMul (q8CodeMul (qElem₀Code u₀) (qElem₁Code u₁))
        (q8CodeMul (qElem₀Code v₀) (qElem₁Code v₁)) := by
    rw [qElem₀Code_mul_d8, qElem₁Code_mul_d8, q8CodeMul_assoc,
      ← q8CodeMul_assoc (qElem₀Code v₀), qElem₀Code_comm v₀ u₁,
      q8CodeMul_assoc (qElem₁Code u₁), ← q8CodeMul_assoc (qElem₀Code u₀)]
  have h0 :
      d8ToQ8Code (d8CodeMul (sa, u₀, u₁) (sb, v₀, v₁)) =
        (xor (xor sa sb)
          (q8CodeMul (q8CodeMul (qElem₀Code u₀) (qElem₁Code u₁))
            (q8CodeMul (qElem₀Code v₀) (qElem₁Code v₁))).1,
          (q8CodeMul (q8CodeMul (qElem₀Code u₀) (qElem₁Code u₁))
            (q8CodeMul (qElem₀Code v₀) (qElem₁Code v₁))).2) := by
    rw [← hmid]
    dsimp only [d8ToQ8Code, d8CodeMul]
    rw [q8CodeMul_bool_left, q8CodeMul_bool_right]
    refine Prod.ext ?_ rfl
    simp only [Bool.xor_assoc]
  rw [h0]
  dsimp only [d8ToQ8Code]
  rw [q8CodeMul_bool_left, q8CodeMul_bool_right]
  refine Prod.ext ?_ rfl
  exact Bool.xor_assoc sa sb _

private def d8ToQ8 (x : D8Prod) : Q8Prod :=
  decodeQ8 (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1))

private def q8ToD8 (y : Q8Prod) : D8Prod :=
  decodeD8 (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1))

/-- **Sharpness of Theorem 3.6 at `n = 2`** (`jonas18583.tex`, §2, L49):
for `Q_8 = (-1, -1)_Z` and `(1, -1)_Z` over `Z = {±1} ≤ ℚˣ`, the central products
`Q_8 ∗ Q_8` and `(1, -1)_Z ∗ (1, -1)_Z` are isomorphic even though `Q_8 ≇ (1, -1)_Z`. -/
theorem nonempty_quaternion_centralProduct_mulEquiv_dihedral :
    Nonempty
      (CentralProduct ℚ 2 2 signSubgroupRat neg_one_mem_signSubgroupRat (fun _ ↦ q8Params) ≃*
        CentralProduct ℚ 2 2 signSubgroupRat neg_one_mem_signSubgroupRat (fun _ ↦ d8Params)) := by
  refine ⟨(MulEquiv.symm {
    toFun := d8ToQ8
    invFun := q8ToD8
    left_inv := fun x ↦ by
      dsimp only [q8ToD8, d8ToQ8]
      have h0 : (decodeQ8 (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1))).idx 0 =
          (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1)).2.1 := rfl
      have h1 : (decodeQ8 (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1))).idx 1 =
          (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1)).2.2 := rfl
      have hc : (decodeQ8 (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1))).coeff =
          signOfBool (d8ToQ8Code (boolOfSign x.coeff, x.idx 0, x.idx 1)).1 := rfl
      rw [hc, h0, h1, boolOfSign_signOfBool, q8ToD8Code_d8ToQ8Code]
      exact decodeD8_encode x
    right_inv := fun y ↦ by
      dsimp only [d8ToQ8, q8ToD8]
      have h0 : (decodeD8 (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1))).idx 0 =
          (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1)).2.1 := rfl
      have h1 : (decodeD8 (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1))).idx 1 =
          (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1)).2.2 := rfl
      have hc : (decodeD8 (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1))).coeff =
          signOfBool (q8ToD8Code (boolOfSign y.coeff, y.idx 0, y.idx 1)).1 := rfl
      rw [hc, h0, h1, boolOfSign_signOfBool, d8ToQ8Code_q8ToD8Code]
      exact decodeQ8_encode y
    map_mul' := fun x y ↦ by
      let ax : LoopCode := (boolOfSign x.coeff, x.idx 0, x.idx 1)
      let by_ : LoopCode := (boolOfSign y.coeff, y.idx 0, y.idx 1)
      have hx : x = decodeD8 ax := (decodeD8_encode x).symm
      have hy : y = decodeD8 by_ := (decodeD8_encode y).symm
      have hxy : x * y = decodeD8 (d8CodeMul ax by_) := by
        rw [hx, hy, ← decodeD8_mul]
      have hdxy : d8ToQ8 (x * y) = decodeQ8 (d8ToQ8Code (d8CodeMul ax by_)) := by
        rw [hxy]
        dsimp only [d8ToQ8]
        have h0 : (decodeD8 (d8CodeMul ax by_)).idx 0 = (d8CodeMul ax by_).2.1 := rfl
        have h1 : (decodeD8 (d8CodeMul ax by_)).idx 1 = (d8CodeMul ax by_).2.2 := rfl
        have hc : (decodeD8 (d8CodeMul ax by_)).coeff =
            signOfBool (d8CodeMul ax by_).1 := rfl
        rw [hc, h0, h1, boolOfSign_signOfBool]
      rw [hdxy, d8ToQ8Code_mul, decodeQ8_mul]
      rfl })⟩

end Papers.arxiv_2603_20495

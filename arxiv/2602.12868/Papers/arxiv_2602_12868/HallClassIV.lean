module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance

/-!
# Hall Class IV $16 \times 16$ Hadamard Matrix and $\ell_1^{16}$--$\ell_\infty^{16}$ Bound
# (`arXiv:2602.12868v1`, Section 2)

Formalization of the order-$16$ Hall Class IV real Hadamard matrix construction and sharper
real Banach--Mazur upper bound from Section 2 (`\label{sechadamard}`, `line 229`) of Tomasz Kobos
and Marin Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem and the
Complex Banach--Mazur Distance* (`arXiv:2602.12868v1`,
`PaperArxiv.tex`), built over `Mathlib`, `TauCeti`, and
`PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance` in namespace
`Papers.arxiv_2602_12868`:

1. **Sylvester $8 \times 8$ and Hall Class IV $16 \times 16$ matrices
   (`sylvesterHadamardEight`, `hallClassIVPerm`, `hallClassIVMatrix`,
   `isHadamard_hallClassIVMatrix`)**: defines the $8 \times 8$ Sylvester Hadamard matrix $H_8$, the
   column permutation $P = (1, 6, 5, 0, 2, 4, 3, 7)$ on $\mathrm{Fin}\,8$, and the block matrix
   $\begin{pmatrix} H_8 & H_8 \\ H_8 P & -H_8 P \end{pmatrix}$, and proves that it is a real
   $16 \times 16$ Hadamard matrix.
2. **Real $\ell_1^{16}$--$\ell_\infty^{16}$ Banach--Mazur upper bound
   (`banachMazurDist_real_l1_linfty_sixteen_le`)**: classifies all sign-vector images of $H_8$
   into three $\ell_1$-norm regimes ($8$, $20$, and weight-$4$ type-3 masks of support size $4$
   with guaranteed overlap under $P$), deduces $\|H_{16}^T\|_{\infty \to 1} \le 56$, and concludes
   $d_{BM}(\ell_1^{16}(\mathbb{R}), \ell_\infty^{16}(\mathbb{R})) \le 7 / 2$.

## Main declarations

- `Papers.arxiv_2602_12868.sylvesterHadamardEight`,
  `Papers.arxiv_2602_12868.sylvesterHadamardEight_apply`.
- `Papers.arxiv_2602_12868.hallClassIVPerm`,
  `Papers.arxiv_2602_12868.hallClassIVPerm_def`.
- `Papers.arxiv_2602_12868.hallClassIVMatrix`,
  `Papers.arxiv_2602_12868.hallClassIVMatrix_apply`.
- `Papers.arxiv_2602_12868.isHadamard_hallClassIVMatrix`.
- `Papers.arxiv_2602_12868.banachMazurDist_real_l1_linfty_sixteen_le`.

## Source correspondence

Corresponds to `PaperArxiv.tex`, Section 2 (`\label{sechadamard}`,
`line 229`, Hall Class IV order-16 Hadamard matrix bound
$d_{BM}(\ell_1^{16}(\mathbb{R}), \ell_\infty^{16}(\mathbb{R})) \le 3.5$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12868

open scoped ENNReal Matrix

/-! ### Hall Class IV 16 × 16 Hadamard Matrix Construction -/

private def h8BitParity (i j : Fin 8) : Bool :=
  Bool.xor (Bool.xor (i.1.testBit 0 && j.1.testBit 0) (i.1.testBit 1 && j.1.testBit 1))
    (i.1.testBit 2 && j.1.testBit 2)

private def h8Int (i j : Fin 8) : ℤ :=
  if h8BitParity i j then -1 else 1

/-- The $8 \times 8$ Sylvester Hadamard matrix $H_8$ with $(i, j)$-entry
$(-1)^{\mathrm{popcount}(i \mathbin{\&} j)}$. -/
def sylvesterHadamardEight : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if Bool.xor (Bool.xor (i.1.testBit 0 && j.1.testBit 0) (i.1.testBit 1 && j.1.testBit 1))
        (i.1.testBit 2 && j.1.testBit 2) then -1 else 1

/-- Explicit entrywise formula for `Papers.arxiv_2602_12868.sylvesterHadamardEight`. -/
@[simp, grind =]
theorem sylvesterHadamardEight_apply (i j : Fin 8) :
    sylvesterHadamardEight i j =
      if Bool.xor (Bool.xor (i.1.testBit 0 && j.1.testBit 0) (i.1.testBit 1 && j.1.testBit 1))
          (i.1.testBit 2 && j.1.testBit 2) then -1 else 1 :=
  rfl

/-- Column permutation $P = (1, 6, 5, 0, 2, 4, 3, 7)$ on $\mathrm{Fin}\,8$ used in the block
construction of the Hall Class IV $16 \times 16$ Hadamard matrix. -/
def hallClassIVPerm : Fin 8 → Fin 8 :=
  ![1, 6, 5, 0, 2, 4, 3, 7]

/-- Definitional formula for `Papers.arxiv_2602_12868.hallClassIVPerm`. -/
theorem hallClassIVPerm_def : hallClassIVPerm = ![1, 6, 5, 0, 2, 4, 3, 7] :=
  rfl

/-- The $16 \times 16$ Hall Class IV real Hadamard matrix, constructed in $8 \times 8$ block form
$\begin{pmatrix} H_8 & H_8 \\ H_8 P & -H_8 P \end{pmatrix}$ from `sylvesterHadamardEight` and
`hallClassIVPerm`. -/
def hallClassIVMatrix : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then sylvesterHadamardEight ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else sylvesterHadamardEight ⟨i.1, hi⟩ ⟨j.1 - 8, by omega⟩
    else
      if hj : j.1 < 8 then
        sylvesterHadamardEight ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1, hj⟩)
      else
        -sylvesterHadamardEight ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1 - 8, by omega⟩)

/-- Explicit entrywise formula for `Papers.arxiv_2602_12868.hallClassIVMatrix`. -/
@[simp, grind =]
theorem hallClassIVMatrix_apply (i j : Fin 16) :
    hallClassIVMatrix i j =
      if hi : i.1 < 8 then
        if hj : j.1 < 8 then sylvesterHadamardEight ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else sylvesterHadamardEight ⟨i.1, hi⟩ ⟨j.1 - 8, by omega⟩
      else
        if hj : j.1 < 8 then
          sylvesterHadamardEight ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1, hj⟩)
        else
          -sylvesterHadamardEight ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1 - 8, by omega⟩) :=
  rfl

private def hallEntryInt (i j : Fin 16) : ℤ :=
  if hi : i.1 < 8 then
    if hj : j.1 < 8 then h8Int ⟨i.1, hi⟩ ⟨j.1, hj⟩
    else h8Int ⟨i.1, hi⟩ ⟨j.1 - 8, by omega⟩
  else
    if hj : j.1 < 8 then h8Int ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1, hj⟩)
    else -h8Int ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1 - 8, by omega⟩)

private lemma sylvesterHadamardEight_eq_int (i j : Fin 8) :
    sylvesterHadamardEight i j = (h8Int i j : ℝ) := by
  by_cases h : h8BitParity i j = true
  · have h1 : sylvesterHadamardEight i j = -1 := by
      change (if h8BitParity i j = true then (-1 : ℝ) else 1) = -1
      simp [h]
    have h2 : h8Int i j = -1 := by dsimp only [h8Int]; simp [h]
    rw [h1, h2]; norm_num
  · have h1 : sylvesterHadamardEight i j = 1 := by
      change (if h8BitParity i j = true then (-1 : ℝ) else 1) = 1
      simp [h]
    have h2 : h8Int i j = 1 := by dsimp only [h8Int]; simp [h]
    rw [h1, h2]; norm_num

private lemma hallClassIVMatrix_eq_int (i j : Fin 16) :
    hallClassIVMatrix i j = (hallEntryInt i j : ℝ) := by
  rw [hallClassIVMatrix_apply]
  dsimp only [hallEntryInt]
  split_ifs <;> simp only [sylvesterHadamardEight_eq_int, Int.cast_neg]

private lemma h8Int_eq_pm_one (i j : Fin 8) : h8Int i j = 1 ∨ h8Int i j = -1 := by
  dsimp only [h8Int]
  split_ifs <;> simp

private lemma hallClassIVPerm_bijective : Function.Bijective hallClassIVPerm := by
  decide

private lemma sum_fin8_eq {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ k : Fin 8, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 :=
  Fin.sum_univ_eight f

private lemma h8Int_mul_transpose_explicit (i₁ i₂ : Fin 8) :
    h8Int i₁ 0 * h8Int i₂ 0 + h8Int i₁ 1 * h8Int i₂ 1 + h8Int i₁ 2 * h8Int i₂ 2 +
      h8Int i₁ 3 * h8Int i₂ 3 + h8Int i₁ 4 * h8Int i₂ 4 + h8Int i₁ 5 * h8Int i₂ 5 +
      h8Int i₁ 6 * h8Int i₂ 6 + h8Int i₁ 7 * h8Int i₂ 7 = if i₁ = i₂ then 8 else 0 := by
  revert i₁ i₂
  decide

private lemma h8Int_mul_transpose (i₁ i₂ : Fin 8) :
    ∑ j : Fin 8, h8Int i₁ j * h8Int i₂ j = if i₁ = i₂ then 8 else 0 := by
  rw [sum_fin8_eq]
  exact h8Int_mul_transpose_explicit i₁ i₂

private lemma sum_fin16_split {α : Type*} [AddCommMonoid α] (f : Fin 16 → α) :
    ∑ k : Fin 16, f k =
      (∑ k : Fin 8, f ⟨k.1, by omega⟩) + (∑ k : Fin 8, f ⟨k.1 + 8, by omega⟩) := by
  let e : Fin 8 ⊕ Fin 8 ≃ Fin 16 :=
    { toFun := fun s ↦ match s with
        | .inl k => ⟨k.1, by omega⟩
        | .inr k => ⟨k.1 + 8, by omega⟩
      invFun := fun k ↦ if hk : k.1 < 8 then .inl ⟨k.1, hk⟩ else .inr ⟨k.1 - 8, by omega⟩
      left_inv := fun s ↦ by cases s with | inl k => simp | inr k => simp
      right_inv := fun k ↦ by
        by_cases hk : k.1 < 8
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f fun _ ↦ rfl, Fintype.sum_sum_type]
  rfl

/-- `Papers.arxiv_2602_12868.hallClassIVMatrix` is a real $16 \times 16$ Hadamard matrix. -/
theorem isHadamard_hallClassIVMatrix : hallClassIVMatrix.IsHadamard := by
  let hallPermEquiv : Fin 8 ≃ Fin 8 :=
    Equiv.ofBijective hallClassIVPerm hallClassIVPerm_bijective
  have hentry : ∀ i j : Fin 16, hallClassIVMatrix i j ∈ unitary ℝ := fun i j ↦ by
    rw [hallClassIVMatrix_eq_int]
    have hpm : hallEntryInt i j = 1 ∨ hallEntryInt i j = -1 := by
      dsimp only [hallEntryInt]
      split_ifs with hi hj hj
      · exact h8Int_eq_pm_one _ _
      · exact h8Int_eq_pm_one _ _
      · exact h8Int_eq_pm_one _ _
      · rcases h8Int_eq_pm_one ⟨i.1 - 8, by omega⟩ (hallClassIVPerm ⟨j.1 - 8, by omega⟩) with
          h | h <;> simp [h]
    rcases hpm with h | h <;> simp [h, Unitary.mem_iff]
  have hmul : hallClassIVMatrix * hallClassIVMatrixᴴ =
      (Fintype.card (Fin 16) : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    have hterm (j : Fin 16) :
        hallClassIVMatrix i₁ j * (hallClassIVMatrixᴴ) j i₂ =
          ((hallEntryInt i₁ j * hallEntryInt i₂ j : ℤ) : ℝ) := by
      rw [Matrix.conjTranspose_apply, hallClassIVMatrix_eq_int, hallClassIVMatrix_eq_int,
        star_trivial, Int.cast_mul]
    simp_rw [hterm, ← Int.cast_sum, sum_fin16_split]
    have hsplit :
        (∑ j : Fin 8, hallEntryInt i₁ ⟨j.1, by omega⟩ * hallEntryInt i₂ ⟨j.1, by omega⟩) +
          (∑ j : Fin 8,
            hallEntryInt i₁ ⟨j.1 + 8, by omega⟩ * hallEntryInt i₂ ⟨j.1 + 8, by omega⟩) =
          if i₁ = i₂ then (16 : ℤ) else 0 := by
      by_cases hi1 : i₁.1 < 8 <;> by_cases hi2 : i₂.1 < 8
      · have hsum1 :
            ∑ j : Fin 8, hallEntryInt i₁ ⟨j.1, by omega⟩ * hallEntryInt i₂ ⟨j.1, by omega⟩ =
              if (⟨i₁.1, hi1⟩ : Fin 8) = ⟨i₂.1, hi2⟩ then 8 else 0 := by
          simpa [hallEntryInt, hi1, hi2] using h8Int_mul_transpose ⟨i₁.1, hi1⟩ ⟨i₂.1, hi2⟩
        have hsum2 :
            ∑ j : Fin 8,
              hallEntryInt i₁ ⟨j.1 + 8, by omega⟩ * hallEntryInt i₂ ⟨j.1 + 8, by omega⟩ =
              if (⟨i₁.1, hi1⟩ : Fin 8) = ⟨i₂.1, hi2⟩ then 8 else 0 := by
          simpa [hallEntryInt, hi1, hi2] using h8Int_mul_transpose ⟨i₁.1, hi1⟩ ⟨i₂.1, hi2⟩
        rw [hsum1, hsum2]
        by_cases heq : i₁ = i₂
        · simp [heq]
        · have hne8 : (⟨i₁.1, hi1⟩ : Fin 8) ≠ ⟨i₂.1, hi2⟩ :=
            fun h ↦ heq (Fin.ext (by simpa using congrArg Fin.val h))
          simp [heq, hne8]
      · have hsum_neg :
            ∑ j : Fin 8,
              hallEntryInt i₁ ⟨j.1 + 8, by omega⟩ * hallEntryInt i₂ ⟨j.1 + 8, by omega⟩ =
              -(∑ j : Fin 8,
                hallEntryInt i₁ ⟨j.1, by omega⟩ * hallEntryInt i₂ ⟨j.1, by omega⟩) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hallEntryInt, hi1, hi2]
        have hne : i₁ ≠ i₂ := by intro h; subst h; exact hi2 hi1
        rw [hsum_neg, add_neg_cancel]
        simp [hne]
      · have hsum_neg :
            ∑ j : Fin 8,
              hallEntryInt i₁ ⟨j.1 + 8, by omega⟩ * hallEntryInt i₂ ⟨j.1 + 8, by omega⟩ =
              -(∑ j : Fin 8,
                hallEntryInt i₁ ⟨j.1, by omega⟩ * hallEntryInt i₂ ⟨j.1, by omega⟩) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hallEntryInt, hi1, hi2]
        have hne : i₁ ≠ i₂ := by intro h; subst h; exact hi1 hi2
        rw [hsum_neg, add_neg_cancel]
        simp [hne]
      · have hsum1 :
            ∑ j : Fin 8, hallEntryInt i₁ ⟨j.1, by omega⟩ * hallEntryInt i₂ ⟨j.1, by omega⟩ =
              if (⟨i₁.1 - 8, by omega⟩ : Fin 8) = ⟨i₂.1 - 8, by omega⟩ then 8 else 0 := by
          have heq_perm :
              ∑ j : Fin 8, hallEntryInt i₁ ⟨j.1, by omega⟩ * hallEntryInt i₂ ⟨j.1, by omega⟩ =
                ∑ k : Fin 8, h8Int ⟨i₁.1 - 8, by omega⟩ k * h8Int ⟨i₂.1 - 8, by omega⟩ k := by
            rw [← Fintype.sum_equiv hallPermEquiv
              (fun j ↦ h8Int ⟨i₁.1 - 8, by omega⟩ (hallPermEquiv j) *
                h8Int ⟨i₂.1 - 8, by omega⟩ (hallPermEquiv j))
              (fun k ↦ h8Int ⟨i₁.1 - 8, by omega⟩ k * h8Int ⟨i₂.1 - 8, by omega⟩ k)
              fun _ ↦ rfl]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hallEntryInt, hi1, hi2, hallPermEquiv]
          rw [heq_perm, h8Int_mul_transpose]
        have hsum2 :
            ∑ j : Fin 8,
              hallEntryInt i₁ ⟨j.1 + 8, by omega⟩ * hallEntryInt i₂ ⟨j.1 + 8, by omega⟩ =
              if (⟨i₁.1 - 8, by omega⟩ : Fin 8) = ⟨i₂.1 - 8, by omega⟩ then 8 else 0 := by
          have heq_perm :
              ∑ j : Fin 8,
                hallEntryInt i₁ ⟨j.1 + 8, by omega⟩ * hallEntryInt i₂ ⟨j.1 + 8, by omega⟩ =
                ∑ k : Fin 8, h8Int ⟨i₁.1 - 8, by omega⟩ k * h8Int ⟨i₂.1 - 8, by omega⟩ k := by
            rw [← Fintype.sum_equiv hallPermEquiv
              (fun j ↦ h8Int ⟨i₁.1 - 8, by omega⟩ (hallPermEquiv j) *
                h8Int ⟨i₂.1 - 8, by omega⟩ (hallPermEquiv j))
              (fun k ↦ h8Int ⟨i₁.1 - 8, by omega⟩ k * h8Int ⟨i₂.1 - 8, by omega⟩ k)
              fun _ ↦ rfl]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hallEntryInt, hi1, hi2, hallPermEquiv]
          rw [heq_perm, h8Int_mul_transpose]
        rw [hsum1, hsum2]
        by_cases heq : i₁ = i₂
        · simp [heq]
        · have hne8 : (⟨i₁.1 - 8, by omega⟩ : Fin 8) ≠ ⟨i₂.1 - 8, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            exact heq (Fin.ext (by omega))
          simp [heq, hne8]
    rw [hsplit]
    split_ifs <;> simp
  exact Matrix.IsHadamard.of_mul_conjTranspose hentry hmul
    (IsUnit.isRegular (isUnit_iff_ne_zero.mpr (by norm_num)))

/-! ### Combinatorial ℓ¹ Norm Bound on H₁₆ᵀ and Real ℓ₁¹⁶–ℓ_∞¹⁶ Distance Bound -/

private lemma abs_sum_update_le_max_pm_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) (k : Fin n) (hyk : |y k| ≤ 1) :
    ∑ j : Fin m, |∑ i : Fin n, M j i * y i| ≤
      max (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k 1 i|)
        (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k (-1) i|) := by
  let t : ℝ := y k
  have ht_lo : 0 ≤ (1 + t) / 2 := by linarith [(abs_le.mp hyk).1]
  have ht_hi : 0 ≤ (1 - t) / 2 := by linarith [(abs_le.mp hyk).2]
  have hsum_upd (s : ℝ) (j : Fin m) :
      ∑ i : Fin n, M j i * Function.update y k s i =
        (∑ i ∈ Finset.univ.erase k, M j i * y i) + s * M j k := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ M j i * Function.update y k s i)
      (Finset.mem_univ k), Function.update_self, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · ring
  have hpt (j : Fin m) :
      |∑ i : Fin n, M j i * y i| ≤
        (1 + t) / 2 * |∑ i : Fin n, M j i * Function.update y k 1 i| +
          (1 - t) / 2 * |∑ i : Fin n, M j i * Function.update y k (-1) i| := by
    have hy_eq : y = Function.update y k t := (Function.update_eq_self k y).symm
    have hdecomp : ∑ i : Fin n, M j i * y i =
        (1 + t) / 2 * (∑ i : Fin n, M j i * Function.update y k 1 i) +
          (1 - t) / 2 * (∑ i : Fin n, M j i * Function.update y k (-1) i) := by
      conv_lhs => rw [hy_eq, hsum_upd t j]
      rw [hsum_upd 1 j, hsum_upd (-1) j]
      ring
    rw [hdecomp]
    calc |(1 + t) / 2 * (∑ i : Fin n, M j i * Function.update y k 1 i) +
            (1 - t) / 2 * (∑ i : Fin n, M j i * Function.update y k (-1) i)|
        ≤ |(1 + t) / 2 * (∑ i : Fin n, M j i * Function.update y k 1 i)| +
            |(1 - t) / 2 * (∑ i : Fin n, M j i * Function.update y k (-1) i)| := abs_add_le _ _
      _ = (1 + t) / 2 * |∑ i : Fin n, M j i * Function.update y k 1 i| +
            (1 - t) / 2 * |∑ i : Fin n, M j i * Function.update y k (-1) i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht_lo, abs_of_nonneg ht_hi]
  calc ∑ j : Fin m, |∑ i : Fin n, M j i * y i|
      ≤ ∑ j : Fin m, ((1 + t) / 2 * |∑ i : Fin n, M j i * Function.update y k 1 i| +
          (1 - t) / 2 * |∑ i : Fin n, M j i * Function.update y k (-1) i|) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (1 + t) / 2 * (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k 1 i|) +
          (1 - t) / 2 * (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k (-1) i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 + t) / 2 * max (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k 1 i|)
            (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k (-1) i|) +
          (1 - t) / 2 * max (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k 1 i|)
            (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k (-1) i|) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k 1 i|)
          (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update y k (-1) i|) := by ring

private lemma exists_signVec_sum_abs_mulVec_ge {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    ∃ u : Fin n → ℝ, (∀ i, u i = 1 ∨ u i = -1) ∧
      ∑ j : Fin m, |∑ i : Fin n, M j i * y i| ≤ ∑ j : Fin m, |∑ i : Fin n, M j i * u i| := by
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ u : Fin n → ℝ, (∀ i : Fin n, i.1 < k → (u i = 1 ∨ u i = -1)) ∧
        (∀ i : Fin n, k ≤ i.1 → |u i| ≤ 1) ∧
        ∑ j : Fin m, |∑ i : Fin n, M j i * y i| ≤ ∑ j : Fin m, |∑ i : Fin n, M j i * u i| := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨y, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ hy i, le_rfl⟩
    | succ k ih =>
      intro hk1
      obtain ⟨u₀, hu₀_pm, hu₀_le, hsum₀⟩ := ih (Nat.le_of_succ_le hk1)
      let k₀ : Fin n := ⟨k, hk1⟩
      have hk₀_le : |u₀ k₀| ≤ 1 := hu₀_le k₀ le_rfl
      have hmax := abs_sum_update_le_max_pm_one M u₀ k₀ hk₀_le
      rcases le_total
          (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update u₀ k₀ 1 i|)
          (∑ j : Fin m, |∑ i : Fin n, M j i * Function.update u₀ k₀ (-1) i|) with hle | hle
      · rw [max_eq_right hle] at hmax
        refine ⟨Function.update u₀ k₀ (-1), fun i hi ↦ ?_, fun i hi ↦ ?_, hsum₀.trans hmax⟩
        · by_cases hik : i = k₀
          · subst hik; simp
          · rw [Function.update_of_ne hik]
            exact hu₀_pm i (by
              have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
              omega)
        · have hik : i ≠ k₀ := fun h ↦ by subst h; simp [k₀] at hi
          rw [Function.update_of_ne hik]
          exact hu₀_le i (by omega)
      · rw [max_eq_left hle] at hmax
        refine ⟨Function.update u₀ k₀ 1, fun i hi ↦ ?_, fun i hi ↦ ?_, hsum₀.trans hmax⟩
        · by_cases hik : i = k₀
          · subst hik; simp
          · rw [Function.update_of_ne hik]
            exact hu₀_pm i (by
              have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
              omega)
        · have hik : i ≠ k₀ := fun h ↦ by subst h; simp [k₀] at hi
          rw [Function.update_of_ne hik]
          exact hu₀_le i (by omega)
  obtain ⟨u, hu_pm, _, hsum⟩ := hind n le_rfl
  exact ⟨u, fun i ↦ hu_pm i i.isLt, hsum⟩

private def type3Mask (p : Fin 14) (j : Fin 8) : Bool :=
  Bool.xor (h8BitParity ⟨p.1 / 2 + 1, by omega⟩ j) (p.1 % 2 == 1)

private def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

private def h8AbsSumBools (b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) (j : Fin 8) : ℤ :=
  |(h8Int 0 j + h8Int 1 j * boolSign b₁ + h8Int 2 j * boolSign b₂ +
    h8Int 3 j * boolSign b₃ + h8Int 4 j * boolSign b₄ + h8Int 5 j * boolSign b₅ +
    h8Int 6 j * boolSign b₆ + h8Int 7 j * boolSign b₇)|

private def type3IndexOfAbs (c0 c1 c2 c4 : ℤ) : Fin 14 :=
  let m0 : ℕ := if c1 != c0 then 1 else 0
  let m1 : ℕ := if c2 != c0 then 2 else 0
  let m2 : ℕ := if c4 != c0 then 4 else 0
  let m : ℕ := if m0 + m1 + m2 = 0 then 1 else m0 + m1 + m2
  let odd : ℕ := if c0 == 4 then 1 else 0
  ⟨(2 * (m - 1) + odd) % 14, Nat.mod_lt _ (by decide)⟩

private def h8CheckBools (b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : Bool :=
  let c0 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 0
  let c1 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 1
  let c2 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 2
  let c3 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 3
  let c4 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 4
  let c5 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 5
  let c6 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 6
  let c7 := h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 7
  let p := type3IndexOfAbs c0 c1 c2 c4
  (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 == 8) ||
  (2 ≤ c0 && 2 ≤ c1 && 2 ≤ c2 && 2 ≤ c3 && 2 ≤ c4 && 2 ≤ c5 && 2 ≤ c6 && 2 ≤ c7 &&
    c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 == 20) ||
  (c0 == (if type3Mask p 0 then 4 else 0) && c1 == (if type3Mask p 1 then 4 else 0) &&
    c2 == (if type3Mask p 2 then 4 else 0) && c3 == (if type3Mask p 3 then 4 else 0) &&
    c4 == (if type3Mask p 4 then 4 else 0) && c5 == (if type3Mask p 5 then 4 else 0) &&
    c6 == (if type3Mask p 6 then 4 else 0) && c7 == (if type3Mask p 7 then 4 else 0))

private lemma h8CheckBools_true_left :
    ∀ b₂ b₃ b₄ b₅ b₆ b₇ : Bool, h8CheckBools true b₂ b₃ b₄ b₅ b₆ b₇ = true := by
  decide

private lemma h8CheckBools_true_right :
    ∀ b₂ b₃ b₄ b₅ b₆ b₇ : Bool, h8CheckBools false b₂ b₃ b₄ b₅ b₆ b₇ = true := by
  decide

private lemma h8AbsSumBools_dichotomy (b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    (∑ j : Fin 8, h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ j = 8) ∨
    ((∀ j : Fin 8, 2 ≤ h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ j) ∧
      ∑ j : Fin 8, h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ j = 20) ∨
    (∃ p : Fin 14, ∀ j : Fin 8,
      h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ j = if type3Mask p j then 4 else 0) := by
  have hchk : h8CheckBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ = true := by
    cases b₁
    · exact h8CheckBools_true_right b₂ b₃ b₄ b₅ b₆ b₇
    · exact h8CheckBools_true_left b₂ b₃ b₄ b₅ b₆ b₇
  dsimp only [h8CheckBools] at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with (h1 | h2) | h3
  · left; rw [sum_fin8_eq]; exact h1
  · right; left
    refine ⟨fun j ↦ ?_, by rw [sum_fin8_eq]; exact h2.2⟩
    fin_cases j <;> simp [h2]
  · right; right
    refine ⟨type3IndexOfAbs (h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 0)
      (h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 1) (h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 2)
      (h8AbsSumBools b₁ b₂ b₃ b₄ b₅ b₆ b₇ 4), fun j ↦ ?_⟩
    rcases h3 with ⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7

private lemma type3Mask_sum_two_explicit :
    ∀ p : Fin 14,
      (if type3Mask p 0 then (2 : ℤ) else 0) + (if type3Mask p 1 then 2 else 0) +
      (if type3Mask p 2 then 2 else 0) + (if type3Mask p 3 then 2 else 0) +
      (if type3Mask p 4 then 2 else 0) + (if type3Mask p 5 then 2 else 0) +
      (if type3Mask p 6 then 2 else 0) + (if type3Mask p 7 then 2 else 0) = 8 := by
  decide

private lemma type3Mask_sum_two (p : Fin 14) :
    ∑ j : Fin 8, (if type3Mask p j then (2 : ℤ) else 0) = 8 := by
  rw [sum_fin8_eq]
  exact type3Mask_sum_two_explicit p

private lemma type3Mask_sum_four (p : Fin 14) :
    ∑ j : Fin 8, (if type3Mask p j then (4 : ℤ) else 0) = 16 := by
  have h2 := type3Mask_sum_two p
  have hmul : ∑ j : Fin 8, (if type3Mask p j then (4 : ℤ) else 0) =
      2 * ∑ j : Fin 8, (if type3Mask p j then (2 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  omega

private lemma type3Mask_overlap_perm :
    ∀ p q : Fin 14, ∃ j : Fin 8, type3Mask p j && type3Mask q (hallClassIVPerm j) = true := by
  decide

private lemma abs_add_add_abs_sub_le_two_max (x y : ℝ) :
    |x + y| + |x - y| ≤ 2 * max |x| |y| := by
  rcases le_total 0 (x + y) with h1 | h1 <;> rcases le_total 0 (x - y) with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith [le_abs_self x, le_max_left |x| |y|]
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]
    linarith [le_abs_self y, le_max_right |x| |y|]
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]
    linarith [neg_le_abs y, le_max_right |x| |y|]
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]
    linarith [neg_le_abs x, le_max_left |x| |y|]

private lemma h8_signVec_classification (v : Fin 8 → ℤ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    (∑ j : Fin 8, |∑ i : Fin 8, h8Int i j * v i| = 8) ∨
    ((∀ j : Fin 8, 2 ≤ |∑ i : Fin 8, h8Int i j * v i|) ∧
      ∑ j : Fin 8, |∑ i : Fin 8, h8Int i j * v i| = 20) ∨
    (∃ p : Fin 14, ∀ j : Fin 8,
      |∑ i : Fin 8, h8Int i j * v i| = if type3Mask p j then 4 else 0) := by
  let s : ℤ := v 0
  have hs : s = 1 ∨ s = -1 := hv 0
  let v' : Fin 8 → ℤ := fun i ↦ s * v i
  have hv'0 : v' 0 = 1 := by
    rcases hv 0 with h0 | h0 <;> simp [v', s, h0]
  have hv'_pm : ∀ i, v' i = 1 ∨ v' i = -1 := fun i ↦ by
    rcases hv 0 with h0 | h0 <;> rcases hv i with hi | hi <;> simp [v', s, h0, hi]
  let b1 : Bool := decide (v' 1 = 1)
  let b2 : Bool := decide (v' 2 = 1)
  let b3 : Bool := decide (v' 3 = 1)
  let b4 : Bool := decide (v' 4 = 1)
  let b5 : Bool := decide (v' 5 = 1)
  let b6 : Bool := decide (v' 6 = 1)
  let b7 : Bool := decide (v' 7 = 1)
  have hbool (idx : Fin 8) (hidx : v' idx = 1 ∨ v' idx = -1) :
      boolSign (decide (v' idx = 1)) = v' idx := by
    dsimp only [boolSign]
    rcases hidx with h1 | h1 <;> simp [h1]
  have habs_eq (j : Fin 8) :
      h8AbsSumBools b1 b2 b3 b4 b5 b6 b7 j = |∑ i : Fin 8, h8Int i j * v i| := by
    have hsum_v' :
        ∑ i : Fin 8, h8Int i j * v' i = s * ∑ i : Fin 8, h8Int i j * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v']; ring
    have hsum_bools :
        h8Int 0 j + h8Int 1 j * boolSign b1 + h8Int 2 j * boolSign b2 +
          h8Int 3 j * boolSign b3 + h8Int 4 j * boolSign b4 + h8Int 5 j * boolSign b5 +
          h8Int 6 j * boolSign b6 + h8Int 7 j * boolSign b7 =
          ∑ i : Fin 8, h8Int i j * v' i := by
      rw [sum_fin8_eq, hv'0, mul_one]
      simp only [b1, b2, b3, b4, b5, b6, b7, hbool 1 (hv'_pm 1), hbool 2 (hv'_pm 2),
        hbool 3 (hv'_pm 3), hbool 4 (hv'_pm 4), hbool 5 (hv'_pm 5), hbool 6 (hv'_pm 6),
        hbool 7 (hv'_pm 7)]
    dsimp only [h8AbsSumBools]
    rw [hsum_bools, hsum_v', abs_mul]
    have hs_abs : |s| = 1 := by rcases hs with h0 | h0 <;> simp [h0]
    rw [hs_abs, one_mul]
  simpa only [habs_eq] using h8AbsSumBools_dichotomy b1 b2 b3 b4 b5 b6 b7

private lemma hallClassIV_signVec_int_l1_le (v w : Fin 8 → ℤ)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    (∑ j : Fin 8, |∑ i : Fin 8, h8Int i j * v i|) +
      (∑ j : Fin 8, |∑ i : Fin 8, h8Int i (hallClassIVPerm j) * w i|) -
      (∑ j : Fin 8,
        min |∑ i : Fin 8, h8Int i j * v i|
          |∑ i : Fin 8, h8Int i (hallClassIVPerm j) * w i|) ≤ 28 := by
  let a : Fin 8 → ℤ := fun j ↦ |∑ i : Fin 8, h8Int i j * v i|
  let b : Fin 8 → ℤ := fun j ↦ |∑ i : Fin 8, h8Int i (hallClassIVPerm j) * w i|
  let c : Fin 8 → ℤ := fun k ↦ |∑ i : Fin 8, h8Int i k * w i|
  have ha_nonneg (j : Fin 8) : 0 ≤ a j := abs_nonneg _
  have hb_nonneg (j : Fin 8) : 0 ≤ b j := abs_nonneg _
  let hallPermEquiv : Fin 8 ≃ Fin 8 :=
    Equiv.ofBijective hallClassIVPerm hallClassIVPerm_bijective
  have hb_sum : ∑ j : Fin 8, b j = ∑ k : Fin 8, c k :=
    Fintype.sum_equiv hallPermEquiv b c fun _ ↦ rfl
  have hmin_nonneg : 0 ≤ ∑ j : Fin 8, min (a j) (b j) :=
    Finset.sum_nonneg fun j _ ↦ le_min (ha_nonneg j) (hb_nonneg j)
  have ha_le20 : ∑ j : Fin 8, a j ≤ 20 := by
    rcases h8_signVec_classification v hv with ha1 | ⟨_, ha2⟩ | ⟨p, hp⟩
    · have : ∑ j : Fin 8, a j = 8 := ha1; omega
    · have : ∑ j : Fin 8, a j = 20 := ha2; omega
    · have ha3 : ∑ j : Fin 8, a j = ∑ j : Fin 8, if type3Mask p j then (4 : ℤ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hp j
      have hmask4 := type3Mask_sum_four p
      omega
  have hc_le20 : ∑ k : Fin 8, c k ≤ 20 := by
    rcases h8_signVec_classification w hw with hc1 | ⟨_, hc2⟩ | ⟨q, hq⟩
    · have : ∑ k : Fin 8, c k = 8 := hc1; omega
    · have : ∑ k : Fin 8, c k = 20 := hc2; omega
    · have hc3 : ∑ k : Fin 8, c k = ∑ k : Fin 8, if type3Mask q k then (4 : ℤ) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ hq k
      have hmask4 := type3Mask_sum_four q
      omega
  change (∑ j : Fin 8, a j) + (∑ j : Fin 8, b j) - (∑ j : Fin 8, min (a j) (b j)) ≤ 28
  rcases h8_signVec_classification v hv with ha1 | ⟨ha_ge2, ha2⟩ | ⟨p, hp⟩
  · have ha_sum : ∑ j : Fin 8, a j = 8 := ha1
    rw [hb_sum]; omega
  · have ha_sum : ∑ j : Fin 8, a j = 20 := ha2
    rcases h8_signVec_classification w hw with hc1 | ⟨hc_ge2, hc2⟩ | ⟨q, hq⟩
    · have hc_sum : ∑ k : Fin 8, c k = 8 := hc1
      rw [hb_sum]; omega
    · have hc_sum : ∑ k : Fin 8, c k = 20 := hc2
      have hmin_ge16 : 16 ≤ ∑ j : Fin 8, min (a j) (b j) := by
        have hterm (j : Fin 8) : (2 : ℤ) ≤ min (a j) (b j) :=
          le_min (ha_ge2 j) (hc_ge2 (hallClassIVPerm j))
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        simpa using hsum
      rw [hb_sum]; omega
    · have hmin_ge8 : 8 ≤ ∑ j : Fin 8, min (a j) (b j) := by
        have hterm (j : Fin 8) :
            (if type3Mask q (hallClassIVPerm j) then (2 : ℤ) else 0) ≤ min (a j) (b j) := by
          by_cases hmask : type3Mask q (hallClassIVPerm j) = true
          · simp only [hmask, ↓reduceIte]
            refine le_min (ha_ge2 j) ?_
            have hbj : b j = 4 := by
              change c (hallClassIVPerm j) = 4
              rw [show c (hallClassIVPerm j) = |∑ i : Fin 8, h8Int i (hallClassIVPerm j) * w i|
                from rfl, hq (hallClassIVPerm j), hmask]
              simp
            omega
          · simp only [Bool.not_eq_true] at hmask
            simp only [hmask, Bool.false_eq_true, ↓reduceIte]
            exact le_min (ha_nonneg j) (hb_nonneg j)
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        have hmask_sum :
            ∑ j : Fin 8, (if type3Mask q (hallClassIVPerm j) then (2 : ℤ) else 0) = 8 := by
          rw [Fintype.sum_equiv hallPermEquiv
            (fun j ↦ if type3Mask q (hallClassIVPerm j) then (2 : ℤ) else 0)
            (fun k ↦ if type3Mask q k then (2 : ℤ) else 0)
            fun _ ↦ rfl]
          exact type3Mask_sum_two q
        omega
      have hc_sum : ∑ k : Fin 8, c k = 16 := by
        have hc3 : ∑ k : Fin 8, c k = ∑ k : Fin 8, if type3Mask q k then (4 : ℤ) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ hq k
        have hmask4 := type3Mask_sum_four q
        omega
      rw [hb_sum]; omega
  · have ha_sum : ∑ j : Fin 8, a j = 16 := by
      have ha3 : ∑ j : Fin 8, a j = ∑ j : Fin 8, if type3Mask p j then (4 : ℤ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hp j
      have hmask4 := type3Mask_sum_four p
      omega
    rcases h8_signVec_classification w hw with hc1 | ⟨hc_ge2, hc2⟩ | ⟨q, hq⟩
    · have hc_sum : ∑ k : Fin 8, c k = 8 := hc1
      rw [hb_sum]; omega
    · have hc_sum : ∑ k : Fin 8, c k = 20 := hc2
      have hmin_ge8 : 8 ≤ ∑ j : Fin 8, min (a j) (b j) := by
        have hterm (j : Fin 8) : (if type3Mask p j then (2 : ℤ) else 0) ≤ min (a j) (b j) := by
          by_cases hmask : type3Mask p j = true
          · simp only [hmask, ↓reduceIte]
            refine le_min ?_ (hc_ge2 (hallClassIVPerm j))
            have haj : a j = 4 := by
              rw [show a j = |∑ i : Fin 8, h8Int i j * v i| from rfl, hp j, hmask]
              simp
            omega
          · simp only [Bool.not_eq_true] at hmask
            simp only [hmask, Bool.false_eq_true, ↓reduceIte]
            exact le_min (ha_nonneg j) (hb_nonneg j)
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        have hmask_sum := type3Mask_sum_two p
        omega
      rw [hb_sum]; omega
    · have hc_sum : ∑ k : Fin 8, c k = 16 := by
        have hc3 : ∑ k : Fin 8, c k = ∑ k : Fin 8, if type3Mask q k then (4 : ℤ) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ hq k
        have hmask4 := type3Mask_sum_four q
        omega
      obtain ⟨j₀, hj₀⟩ := type3Mask_overlap_perm p q
      have hp0 : type3Mask p j₀ = true := (Bool.and_eq_true_iff.mp hj₀).1
      have hq0 : type3Mask q (hallClassIVPerm j₀) = true := (Bool.and_eq_true_iff.mp hj₀).2
      have ha0 : a j₀ = 4 := by
        rw [show a j₀ = |∑ i : Fin 8, h8Int i j₀ * v i| from rfl, hp j₀, hp0]; simp
      have hb0 : b j₀ = 4 := by
        change c (hallClassIVPerm j₀) = 4
        rw [show c (hallClassIVPerm j₀) = |∑ i : Fin 8, h8Int i (hallClassIVPerm j₀) * w i|
          from rfl, hq _, hq0]; simp
      have hmin_ge4 : 4 ≤ ∑ j : Fin 8, min (a j) (b j) := by
        have hsingle : min (a j₀) (b j₀) ≤ ∑ j : Fin 8, min (a j) (b j) :=
          Finset.single_le_sum (fun j _ ↦ le_min (ha_nonneg j) (hb_nonneg j))
            (Finset.mem_univ j₀)
        rw [ha0, hb0, min_self] at hsingle
        linarith
      rw [hb_sum]
      linarith

private lemma hallClassIV_signVec_l1_le (u : Fin 16 → ℝ) (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∑ k : Fin 16, |∑ i : Fin 16, hallClassIVMatrix i k * u i| ≤ 56 := by
  let vInt : Fin 8 → ℤ := fun i ↦ if u ⟨i.1, by omega⟩ = 1 then 1 else -1
  let wInt : Fin 8 → ℤ := fun i ↦ if u ⟨i.1 + 8, by omega⟩ = 1 then 1 else -1
  have hv_pm : ∀ i, vInt i = 1 ∨ vInt i = -1 := fun i ↦ by dsimp only [vInt]; split_ifs <;> simp
  have hw_pm : ∀ i, wInt i = 1 ∨ wInt i = -1 := fun i ↦ by dsimp only [wInt]; split_ifs <;> simp
  have hv_cast (i : Fin 8) : (vInt i : ℝ) = u ⟨i.1, by omega⟩ := by
    dsimp only [vInt]
    rcases hu ⟨i.1, by omega⟩ with h | h
    · simp [h]
    · simp [h]; norm_num
  have hw_cast (i : Fin 8) : (wInt i : ℝ) = u ⟨i.1 + 8, by omega⟩ := by
    dsimp only [wInt]
    rcases hu ⟨i.1 + 8, by omega⟩ with h | h
    · simp [h]
    · simp [h]; norm_num
  let aInt : Fin 8 → ℤ := fun j ↦ ∑ i : Fin 8, h8Int i j * vInt i
  let bInt : Fin 8 → ℤ := fun j ↦ ∑ i : Fin 8, h8Int i (hallClassIVPerm j) * wInt i
  have hcol_lo (j : Fin 8) :
      ∑ i : Fin 16, hallClassIVMatrix i ⟨j.1, by omega⟩ * u i =
        ((aInt j + bInt j : ℤ) : ℝ) := by
    rw [sum_fin16_split]
    have h1 :
        ∑ i : Fin 8, hallClassIVMatrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ * u ⟨i.1, by omega⟩ =
          (aInt j : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hallClassIVMatrix_apply]
      have hi8 : i.1 < 8 := i.isLt
      have hj8 : j.1 < 8 := j.isLt
      simp only [hi8, hj8, ↓reduceDIte, sylvesterHadamardEight_eq_int, Int.cast_mul, hv_cast i]
    have h2 : ∑ i : Fin 8,
        hallClassIVMatrix ⟨i.1 + 8, by omega⟩ ⟨j.1, by omega⟩ * u ⟨i.1 + 8, by omega⟩ =
        (bInt j : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hallClassIVMatrix_apply]
      have hi8 : ¬ i.1 + 8 < 8 := by omega
      have hj8 : j.1 < 8 := j.isLt
      simp only [hi8, hj8, ↓reduceDIte, sylvesterHadamardEight_eq_int, Int.cast_mul, hw_cast i]
      have heq1 : (⟨i.1 + 8 - 8, by omega⟩ : Fin 8) = i := by ext; dsimp; omega
      have heq2 : (⟨j.1, hj8⟩ : Fin 8) = j := rfl
      rw [heq1, heq2]
    rw [h1, h2, Int.cast_add]
  have hcol_hi (j : Fin 8) :
      ∑ i : Fin 16, hallClassIVMatrix i ⟨j.1 + 8, by omega⟩ * u i =
        ((aInt j - bInt j : ℤ) : ℝ) := by
    rw [sum_fin16_split]
    have h1 : ∑ i : Fin 8,
        hallClassIVMatrix ⟨i.1, by omega⟩ ⟨j.1 + 8, by omega⟩ * u ⟨i.1, by omega⟩ =
        (aInt j : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hallClassIVMatrix_apply]
      have hi8 : i.1 < 8 := i.isLt
      have hj8 : ¬ j.1 + 8 < 8 := by omega
      simp only [hi8, hj8, ↓reduceDIte, sylvesterHadamardEight_eq_int, Int.cast_mul, hv_cast i]
      have heq2 : (⟨j.1 + 8 - 8, by omega⟩ : Fin 8) = j := by ext; dsimp; omega
      rw [heq2]
    have h2 : ∑ i : Fin 8,
        hallClassIVMatrix ⟨i.1 + 8, by omega⟩ ⟨j.1 + 8, by omega⟩ * u ⟨i.1 + 8, by omega⟩ =
        -(bInt j : ℝ) := by
      conv_rhs => rw [Int.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hallClassIVMatrix_apply]
      have hi8 : ¬ i.1 + 8 < 8 := by omega
      have hj8 : ¬ j.1 + 8 < 8 := by omega
      simp only [hi8, hj8, ↓reduceDIte, sylvesterHadamardEight_eq_int, neg_mul, Int.cast_mul,
        hw_cast i]
      have heq1 : (⟨i.1 + 8 - 8, by omega⟩ : Fin 8) = i := by ext; dsimp; omega
      have heq2 : (⟨j.1 + 8 - 8, by omega⟩ : Fin 8) = j := by ext; dsimp; omega
      rw [heq1, heq2]
    rw [h1, h2, Int.cast_sub, sub_eq_add_neg]
  rw [sum_fin16_split]
  simp_rw [hcol_lo, hcol_hi]
  rw [← Finset.sum_add_distrib]
  have hle_max :
      ∑ j : Fin 8, (|((aInt j + bInt j : ℤ) : ℝ)| + |((aInt j - bInt j : ℤ) : ℝ)|) ≤
        ∑ j : Fin 8, 2 * max |(aInt j : ℝ)| |(bInt j : ℝ)| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [Int.cast_add, Int.cast_sub] using
      abs_add_add_abs_sub_le_two_max (aInt j : ℝ) (bInt j : ℝ)
  have hint := hallClassIV_signVec_int_l1_le vInt wInt hv_pm hw_pm
  have hreal : (∑ j : Fin 8, |(aInt j : ℝ)|) + (∑ j : Fin 8, |(bInt j : ℝ)|) -
      (∑ j : Fin 8, min |(aInt j : ℝ)| |(bInt j : ℝ)|) ≤ 28 := by
    have hcast : (((∑ j : Fin 8, |aInt j|) + (∑ j : Fin 8, |bInt j|) -
        (∑ j : Fin 8, min |aInt j| |bInt j|) : ℤ) : ℝ) ≤ (28 : ℤ) :=
      Int.cast_le.mpr hint
    simpa [Int.cast_abs, Int.cast_min] using hcast
  have hmax_eq : ∑ j : Fin 8, (2 : ℝ) * max |(aInt j : ℝ)| |(bInt j : ℝ)| =
      2 * ((∑ j : Fin 8, |(aInt j : ℝ)|) + (∑ j : Fin 8, |(bInt j : ℝ)|) -
        (∑ j : Fin 8, min |(aInt j : ℝ)| |(bInt j : ℝ)|)) := by
    rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_total |(aInt j : ℝ)| |(bInt j : ℝ)| with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  linarith

/-- **Hall Class IV $16 \times 16$ Banach--Mazur upper bound**:
$d_{BM}(\ell_1^{16}(\mathbb{R}), \ell_\infty^{16}(\mathbb{R})) \le 7 / 2$. -/
theorem banachMazurDist_real_l1_linfty_sixteen_le :
    TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin 16 ↦ ℝ)) (PiLp ∞ (fun _ : Fin 16 ↦ ℝ)) ≤
      7 / 2 := by
  let H := hallClassIVMatrix
  have hH : H.IsHadamard := isHadamard_hallClassIVMatrix
  let B : Matrix (Fin 16) (Fin 16) ℝ := (16 : ℝ)⁻¹ • Hᵀ
  have hHt : Hᴴ = Hᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hHB : H * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, ← hHt, hH.mul_conjTranspose, Fintype.card_fin, smul_smul]
    norm_num
  have hBH : B * H = 1 := by
    dsimp only [B]
    rw [Matrix.smul_mul, ← hHt, hH.conjTranspose_mul, Fintype.card_fin, smul_smul]
    norm_num
  let T := Matrix.piLpCLE_of_mul_eq_one ℝ 1 ∞ H B hHB hBH
  have hT_le :
      ‖(T : PiLp 1 (fun _ : Fin 16 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 16 ↦ ℝ))‖ ≤ 1 := by
    rw [show (T : PiLp 1 (fun _ : Fin 16 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 16 ↦ ℝ)) =
      Matrix.piLpCLM ℝ 1 ∞ H from Matrix.coe_piLpCLE_of_mul_eq_one 1 ∞ H B hHB hBH]
    refine Matrix.opNorm_piLpCLM_one_top_le H zero_le_one fun i j ↦ ?_
    have hunit : H i j ∈ unitary ℝ := hH.apply_mem i j
    rw [Unitary.mem_iff] at hunit
    have hsq : H i j * H i j = 1 := by simpa using hunit.1
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]
  have hB_le : ‖(T.symm : PiLp ∞ (fun _ : Fin 16 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 16 ↦ ℝ))‖ ≤
      7 / 2 := by
    rw [Matrix.piLpCLE_of_mul_eq_one_symm, Matrix.coe_piLpCLE_of_mul_eq_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let y' : Fin 16 → ℝ := fun i ↦ ‖y‖⁻¹ * y i
      have hy' : ∀ i, |y' i| ≤ 1 := fun i ↦ by
        have hi : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
        rw [show y' i = ‖y‖⁻¹ * y i from rfl, abs_mul, abs_of_pos (inv_pos.mpr hyn_pos)]
        calc ‖y‖⁻¹ * |y i|
            ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hyn_pos.le)
          _ = 1 := inv_mul_cancel₀ hyn_pos.ne'
      obtain ⟨u, hu_pm, hu_ge⟩ := exists_signVec_sum_abs_mulVec_ge Hᵀ y' hy'
      have hu_56 := hallClassIV_signVec_l1_le u hu_pm
      have hsum_y' : ∑ j : Fin 16, |∑ i : Fin 16, H i j * y' i| ≤ 56 := by
        have heq : ∑ j : Fin 16, |∑ i : Fin 16, H i j * y' i| =
            ∑ j : Fin 16, |∑ i : Fin 16, Hᵀ j i * y' i| := rfl
        rw [heq]
        exact hu_ge.trans hu_56
      have hnorm_By : ‖Matrix.piLpCLM ℝ ∞ 1 B y‖ =
          (16 : ℝ)⁻¹ * ‖y‖ * ∑ j : Fin 16, |∑ i : Fin 16, H i j * y' i| := by
        rw [PiLp.norm_eq_of_L1]
        have hterm (j : Fin 16) :
            ‖Matrix.piLpCLM ℝ ∞ 1 B y j‖ =
              (16 : ℝ)⁻¹ * ‖y‖ * |∑ i : Fin 16, H i j * y' i| := by
          rw [Matrix.piLpCLM_apply]
          have hsum_eq : ∑ i : Fin 16, B j i * y i =
              (16 : ℝ)⁻¹ * ‖y‖ * ∑ i : Fin 16, H i j * y' i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [B, y']
            rw [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
            have hmul : ‖y‖ * ‖y‖⁻¹ = 1 := mul_inv_cancel₀ hyn_pos.ne'
            calc (16 : ℝ)⁻¹ * H i j * y i
                = (16 : ℝ)⁻¹ * H i j * ((‖y‖ * ‖y‖⁻¹) * y i) := by rw [hmul, one_mul]
              _ = (16 : ℝ)⁻¹ * ‖y‖ * (H i j * (‖y‖⁻¹ * y i)) := by ring
          rw [hsum_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        simp_rw [hterm, ← Finset.mul_sum]
      rw [hnorm_By]
      calc (16 : ℝ)⁻¹ * ‖y‖ * ∑ j : Fin 16, |∑ i : Fin 16, H i j * y' i|
          ≤ (16 : ℝ)⁻¹ * ‖y‖ * 56 := by gcongr
        _ = (7 / 2 : ℝ) * ‖y‖ := by ring
  calc TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin 16 ↦ ℝ)) (PiLp ∞ (fun _ : Fin 16 ↦ ℝ))
      ≤ ‖(T : PiLp 1 (fun _ : Fin 16 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 16 ↦ ℝ))‖ *
          ‖(T.symm : PiLp ∞ (fun _ : Fin 16 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 16 ↦ ℝ))‖ :=
        TauCeti.banachMazurDist_le T
    _ ≤ 1 * (7 / 2 : ℝ) := by gcongr
    _ = 7 / 2 := one_mul _

end Papers.arxiv_2602_12868

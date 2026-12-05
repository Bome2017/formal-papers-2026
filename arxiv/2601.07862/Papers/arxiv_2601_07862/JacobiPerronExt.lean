module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.JacobiPerron.Convergence

import Mathlib.Tactic.Positivity

/-!
# Jacobi–Perron Periodic Error-Sum Identities (`arXiv:2601.07862v2`, Section 5)

Formalizes the multidimensional Jacobi–Perron scalar error sequence and geometric progression
theorem from Section 5 of Kevin Calderon and Nikita Kalinin, *Weighted error-sum identities for
periodic continued fractions and their generalizations* (`arXiv:2601.07862v2`), together with
an authentic non-degenerate `d = 3` (`m₀ = 1`) cubic witness built on the actual Jacobi–Perron
floor algorithm `JacobiPerron.jpDigits`.

## Main declarations

- **Error-sum definitions and period-matrix action**:
  - `Papers.arxiv_2601_07862.jpBasisVec`, `Papers.arxiv_2601_07862.jpBasisVec_def`,
    `Papers.arxiv_2601_07862.jpBasisVec_apply`
  - `Papers.arxiv_2601_07862.jpLastCol`, `Papers.arxiv_2601_07862.jpLastCol_def`,
    `Papers.arxiv_2601_07862.jpLastCol_apply`, `Papers.arxiv_2601_07862.jpLastCol_add_mul`
  - `Papers.arxiv_2601_07862.jpScalarErr`, `Papers.arxiv_2601_07862.jpScalarErr_def`
- **Geometric progression and decay for periodic Jacobi–Perron expansions**:
  - `Papers.arxiv_2601_07862.jpScalarErr_periodic_mul_add`
  - `Papers.arxiv_2601_07862.jpScalarErr_tendsto_zero`
  - `Papers.arxiv_2601_07862.jpScalarErr_periodic_of_abs_lt_one`
  - `Papers.arxiv_2601_07862.jpScalarErr_jpDigits_periodic`
- **Non-degenerate `d = 3` (`m₀ = 1`) cubic witness (`![5, 5]`)**:
  - `Papers.arxiv_2601_07862.exists_cubicWitness_perronRoot`
  - `Papers.arxiv_2601_07862.exists_cubicWitness_leftEigenRoot`
  - `Papers.arxiv_2601_07862.cubicWitness_jpStep_eq`
  - `Papers.arxiv_2601_07862.cubicWitness_leftEigenvector`
  - `Papers.arxiv_2601_07862.exists_cubicWitness_jpScalarErr`

## Source correspondence

All references are to `FQtemplate25g.tex` (`arXiv:2601.07862v2`,
updated `2026-08-03`):
- Section 5 (`\label{general}`, lines 1388–1490): `Papers.arxiv_2601_07862.jpBasisVec`,
  `Papers.arxiv_2601_07862.jpLastCol`, `Papers.arxiv_2601_07862.jpLastCol_add_mul`,
  `Papers.arxiv_2601_07862.jpScalarErr`,
  `Papers.arxiv_2601_07862.jpScalarErr_periodic_mul_add`,
  `Papers.arxiv_2601_07862.jpScalarErr_tendsto_zero`,
  `Papers.arxiv_2601_07862.jpScalarErr_periodic_of_abs_lt_one`,
  `Papers.arxiv_2601_07862.jpScalarErr_jpDigits_periodic`, and the concrete `d = 3` cubic
  witness `Papers.arxiv_2601_07862.exists_cubicWitness_jpScalarErr`.
-/

public section

namespace Papers.arxiv_2601_07862

open scoped Matrix

/-! ### 1. Basis Vectors, Last Convergent Columns, and Scalar Errors -/

section Definitions

/-- The Jacobi–Perron power basis vector `(1, η, …, η ^ (d - 1))ᵀ` in `ℝ ^ d`. -/
noncomputable def jpBasisVec (d : ℕ) (η : ℝ) : Fin d → ℝ := fun i ↦ η ^ (i : ℕ)

/-- Defining formula for `Papers.arxiv_2601_07862.jpBasisVec`. -/
theorem jpBasisVec_def (d : ℕ) (η : ℝ) :
    jpBasisVec d η = fun i : Fin d ↦ η ^ (i : ℕ) := by rfl

@[simp, grind =] theorem jpBasisVec_apply (d : ℕ) (η : ℝ) (i : Fin d) :
    jpBasisVec d η i = η ^ (i : ℕ) := by rfl

/-- The last column `C_n` of the `n`-th Jacobi–Perron cumulative matrix `P_n(B)` viewed in `ℝ`. -/
noncomputable def jpLastCol {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (n : ℕ) : Fin (m + 2) → ℝ :=
  fun i ↦ ((JacobiPerron.cumulMatrix B n i (Fin.last (m + 1)) : ℤ) : ℝ)

/-- Defining formula for `Papers.arxiv_2601_07862.jpLastCol`. -/
theorem jpLastCol_def {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (n : ℕ) :
    jpLastCol B n =
      fun i ↦ ((JacobiPerron.cumulMatrix B n i (Fin.last (m + 1)) : ℤ) : ℝ) := by rfl

@[simp, grind =] theorem jpLastCol_apply {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (n : ℕ)
    (i : Fin (m + 2)) :
    jpLastCol B n i = ((JacobiPerron.cumulMatrix B n i (Fin.last (m + 1)) : ℤ) : ℝ) := by rfl

private lemma shift_periodic_eq {α : Type*} {N : ℕ} {B : ℕ → α}
    (hper : ∀ k : ℕ, B (k + N) = B k) (t j : ℕ) : B (t * N + j) = B j := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, Nat.add_right_comm, hper, ih]

private lemma cumulMatrix_mul_periodic {m₀ N : ℕ} {B : ℕ → Fin (m₀ + 1) → ℤ}
    (hper : ∀ k : ℕ, B (k + N) = B k) (m : ℕ) :
    JacobiPerron.cumulMatrix B (m * N) = JacobiPerron.cumulMatrix B N ^ m := by
  induction m with
  | zero => simp [JacobiPerron.cumulMatrix_zero]
  | succ m ih =>
    rw [Nat.succ_mul, JacobiPerron.cumulMatrix_add, ih,
      show (fun j ↦ B (m * N + j)) = B from funext (shift_periodic_eq hper m), pow_succ]

private lemma cumulMatrix_mul_add_periodic {m₀ N : ℕ} {B : ℕ → Fin (m₀ + 1) → ℤ}
    (hper : ∀ k : ℕ, B (k + N) = B k) (m r : ℕ) :
    JacobiPerron.cumulMatrix B (m * N + r) =
      JacobiPerron.cumulMatrix B N ^ m * JacobiPerron.cumulMatrix B r := by
  rw [JacobiPerron.cumulMatrix_add, cumulMatrix_mul_periodic hper m,
    show (fun j ↦ B (m * N + j)) = B from funext (shift_periodic_eq hper m)]

private lemma map_mul_intCast {d : ℕ} (A C : Matrix (Fin d) (Fin d) ℤ) :
    (A * C).map (Int.cast : ℤ → ℝ) = A.map Int.cast * C.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private lemma map_pow_intCast {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (m : ℕ) :
    (A ^ m).map (Int.cast : ℤ → ℝ) = (A.map (Int.cast : ℤ → ℝ)) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | succ m ih =>
    rw [pow_succ, pow_succ, map_mul_intCast, ih]

/-- For a purely `N`-periodic Jacobi–Perron digit sequence `B`, the last convergent column at step
`m * N + r` is the `m`-th power of the period matrix `P_N(B)` applied to the last column at step
`r`. -/
theorem jpLastCol_add_mul {m₀ N : ℕ} {B : ℕ → Fin (m₀ + 1) → ℤ}
    (hper : ∀ k : ℕ, B (k + N) = B k) (m r : ℕ) :
    jpLastCol B (m * N + r) =
      (((JacobiPerron.cumulMatrix B N).map (Int.cast : ℤ → ℝ)) ^ m).mulVec (jpLastCol B r) := by
  have hmat : (JacobiPerron.cumulMatrix B (m * N + r)).map (Int.cast : ℤ → ℝ) =
      ((JacobiPerron.cumulMatrix B N).map (Int.cast : ℤ → ℝ)) ^ m *
        (JacobiPerron.cumulMatrix B r).map (Int.cast : ℤ → ℝ) := by
    rw [cumulMatrix_mul_add_periodic hper m r, map_mul_intCast, map_pow_intCast]
  ext i
  have hentry := congrFun (congrFun hmat i) (Fin.last (m₀ + 1))
  simp only [Matrix.map_apply, Matrix.mul_apply] at hentry
  simpa [jpLastCol_apply, Matrix.mulVec, dotProduct] using hentry

/-- The Jacobi–Perron scalar error `ϑ_n = ⟪C_n, (1, η, …, η ^ (m + 1))ᵀ⟫` at step `n`. -/
noncomputable def jpScalarErr {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (η : ℝ) (n : ℕ) : ℝ :=
  dotProduct (jpLastCol B n) (jpBasisVec (m + 2) η)

/-- Defining formula for `Papers.arxiv_2601_07862.jpScalarErr`. -/
theorem jpScalarErr_def {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (η : ℝ) (n : ℕ) :
    jpScalarErr B η n = dotProduct (jpLastCol B n) (jpBasisVec (m + 2) η) := by rfl

end Definitions

/-! ### 2. Periodic Geometric Progression and Convergence to Zero -/

section GeneralTheorem

/-- For an `N`-periodic Jacobi–Perron digit sequence `B`, if `jpBasisVec (m₀ + 2) η` is a left
eigenvector of the period matrix `P_N(B)` with eigenvalue `μ`, then `ϑ_{m * N + r} = μ ^ m * ϑ_r`
for every `m` and `r`. -/
theorem jpScalarErr_periodic_mul_add {m₀ N : ℕ} {B : ℕ → Fin (m₀ + 1) → ℤ} {η μ : ℝ}
    (hper : ∀ k : ℕ, B (k + N) = B k)
    (heig : ((JacobiPerron.cumulMatrix B N).map (Int.cast : ℤ → ℝ))ᵀ.mulVec
        (jpBasisVec (m₀ + 2) η) = μ • jpBasisVec (m₀ + 2) η)
    (m r : ℕ) :
    jpScalarErr B η (m * N + r) = μ ^ m * jpScalarErr B η r := by
  let M : Matrix (Fin (m₀ + 2)) (Fin (m₀ + 2)) ℝ :=
    (JacobiPerron.cumulMatrix B N).map (Int.cast : ℤ → ℝ)
  have hpow_eig :
      (Mᵀ ^ m).mulVec (jpBasisVec (m₀ + 2) η) = (μ ^ m) • jpBasisVec (m₀ + 2) η := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
        ← pow_succ]
  rw [jpScalarErr_def, jpLastCol_add_mul hper m r, dotProduct_comm,
    ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_pow, hpow_eig, dotProduct_smul,
    smul_eq_mul, jpScalarErr_def]

/-- When `1 ≤ N` and `|μ| < 1` in the periodic left-eigenvector setting, the scalar error sequence
`jpScalarErr B η n` converges to `0` as `n → ∞`. -/
theorem jpScalarErr_tendsto_zero {m₀ N : ℕ} {B : ℕ → Fin (m₀ + 1) → ℤ} {η μ : ℝ}
    (hN : 1 ≤ N) (hper : ∀ k : ℕ, B (k + N) = B k) (hμ : |μ| < 1)
    (heig : ((JacobiPerron.cumulMatrix B N).map (Int.cast : ℤ → ℝ))ᵀ.mulVec
        (jpBasisVec (m₀ + 2) η) = μ • jpBasisVec (m₀ + 2) η) :
    Filter.Tendsto (fun n ↦ jpScalarErr B η n) Filter.atTop (nhds 0) := by
  let C : ℝ := ∑ r : Fin N, |jpScalarErr B η r.val|
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * N, fun _ hn ↦ (Nat.le_div_iff_mul_le hN).mpr hn⟩
  have hup : Filter.Tendsto (fun n : ℕ ↦ |μ| ^ (n / N) * C) Filter.atTop (nhds 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg μ) hμ).comp hdiv).mul_const C
    simpa using h0
  have hlo : Filter.Tendsto (fun n : ℕ ↦ -(|μ| ^ (n / N) * C)) Filter.atTop (nhds 0) := by
    simpa using hup.neg
  have hbd : ∀ n : ℕ, |jpScalarErr B η n| ≤ |μ| ^ (n / N) * C := fun n ↦ by
    have heq : jpScalarErr B η n = μ ^ (n / N) * jpScalarErr B η (n % N) := by
      conv_lhs => rw [← Nat.div_add_mod n N, mul_comm N (n / N)]
      exact jpScalarErr_periodic_mul_add hper heig (n / N) (n % N)
    rw [heq, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg μ) _)
    exact Finset.single_le_sum (f := fun r : Fin N ↦ |jpScalarErr B η r.val|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨n % N, Nat.mod_lt n hN⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
    (fun n ↦ (abs_le.mp (hbd n)).1) (fun n ↦ (abs_le.mp (hbd n)).2)

/-- Combined periodic error-sum theorem: for a purely `N`-periodic (`1 ≤ N`) digit sequence `B`
whose period matrix `P_N(B)` has left eigenvector `jpBasisVec (m₀ + 2) η` with eigenvalue `|μ| < 1`,
`ϑ_{m * N + r} = μ ^ m * ϑ_r` for all `m, r` and `ϑ_n → 0`. -/
theorem jpScalarErr_periodic_of_abs_lt_one {m₀ N : ℕ} {B : ℕ → Fin (m₀ + 1) → ℤ} {η μ : ℝ}
    (hN : 1 ≤ N) (hper : ∀ k : ℕ, B (k + N) = B k) (hμ : |μ| < 1)
    (heig : ((JacobiPerron.cumulMatrix B N).map (Int.cast : ℤ → ℝ))ᵀ.mulVec
        (jpBasisVec (m₀ + 2) η) = μ • jpBasisVec (m₀ + 2) η) :
    (∀ m r : ℕ, jpScalarErr B η (m * N + r) = μ ^ m * jpScalarErr B η r) ∧
      Filter.Tendsto (fun n ↦ jpScalarErr B η n) Filter.atTop (nhds 0) :=
  ⟨jpScalarErr_periodic_mul_add hper heig, jpScalarErr_tendsto_zero hN hper hμ heig⟩

/-- Specialization of the periodic error-sum theorem directly to the Jacobi–Perron floor
algorithm digits `JacobiPerron.jpDigits v`. -/
theorem jpScalarErr_jpDigits_periodic {m₀ N : ℕ} {v : Fin (m₀ + 1) → ℝ} {η μ : ℝ}
    (hN : 1 ≤ N)
    (hper : ∀ k : ℕ, JacobiPerron.jpDigits v (k + N) = JacobiPerron.jpDigits v k)
    (hμ : |μ| < 1)
    (heig : ((JacobiPerron.cumulMatrix (JacobiPerron.jpDigits v) N).map
        (Int.cast : ℤ → ℝ))ᵀ.mulVec (jpBasisVec (m₀ + 2) η) = μ • jpBasisVec (m₀ + 2) η) :
    (∀ m r : ℕ,
        jpScalarErr (JacobiPerron.jpDigits v) η (m * N + r) =
          μ ^ m * jpScalarErr (JacobiPerron.jpDigits v) η r) ∧
      Filter.Tendsto (fun n ↦ jpScalarErr (JacobiPerron.jpDigits v) η n)
        Filter.atTop (nhds 0) :=
  jpScalarErr_periodic_of_abs_lt_one hN hper hμ heig

end GeneralTheorem

/-! ### 3. Authentic `d = 3` (`m₀ = 1`) Cubic Witness (`B = const ![5, 5]`) -/

section CubicWitness

private lemma cubicWitnessPoly_continuous :
    Continuous (fun x : ℝ ↦ x ^ 3 - 5 * x ^ 2 - 5 * x - 1) := by fun_prop

/-- Existence of the Perron root `lam ∈ (5, 6)` of `x ^ 3 - 5 * x ^ 2 - 5 * x - 1 = 0`. -/
theorem exists_cubicWitness_perronRoot :
    ∃ lam ∈ Set.Ioo (5 : ℝ) 6, lam ^ 3 - 5 * lam ^ 2 - 5 * lam - 1 = 0 := by
  have h5 : (5 : ℝ) ^ 3 - 5 * 5 ^ 2 - 5 * 5 - 1 < 0 := by norm_num
  have h6 : 0 < (6 : ℝ) ^ 3 - 5 * 6 ^ 2 - 5 * 6 - 1 := by norm_num
  exact intermediate_value_Ioo (by norm_num : (5 : ℝ) ≤ 6)
    cubicWitnessPoly_continuous.continuousOn ⟨h5, h6⟩

/-- Existence of the contracting root `μ ∈ (-1, -1 / 2)` of
`x ^ 3 - 5 * x ^ 2 - 5 * x - 1 = 0`. -/
theorem exists_cubicWitness_leftEigenRoot :
    ∃ μ ∈ Set.Ioo (-1 : ℝ) (-1 / 2), μ ^ 3 - 5 * μ ^ 2 - 5 * μ - 1 = 0 := by
  have hm1 : (-1 : ℝ) ^ 3 - 5 * (-1) ^ 2 - 5 * (-1) - 1 < 0 := by norm_num
  have hmhalf : 0 < (-1 / 2 : ℝ) ^ 3 - 5 * (-1 / 2) ^ 2 - 5 * (-1 / 2) - 1 := by norm_num
  exact intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 2)
    cubicWitnessPoly_continuous.continuousOn ⟨hm1, hmhalf⟩

/-- For any root `lam ∈ (5, 6)` of `x ^ 3 - 5 * x ^ 2 - 5 * x - 1 = 0`, the vector
`θ = ![5 + lam⁻¹, lam]` is a fixed point of `JacobiPerron.jpStep`, has a non-terminating
floor orbit with constant digits `![5, 5]`, and is the Jacobi–Perron limit of `![5, 5]`. -/
theorem cubicWitness_jpStep_eq {lam : ℝ} (hlam_mem : lam ∈ Set.Ioo (5 : ℝ) 6)
    (hlam_eq : lam ^ 3 - 5 * lam ^ 2 - 5 * lam - 1 = 0) :
    let θ : Fin 2 → ℝ := ![5 + lam⁻¹, lam]
    JacobiPerron.IsStepActive θ ∧
      JacobiPerron.jpStep θ = θ ∧
      JacobiPerron.IsNonTerminating θ ∧
      JacobiPerron.jpDigits θ = (fun _ ↦ ![(5 : ℤ), 5]) ∧
      JacobiPerron.IsJacobiPerronConvergentTo (fun _ ↦ ![(5 : ℤ), 5]) θ := by
  intro θ
  have hlam5 : 5 < lam := hlam_mem.1
  have hlam6 : lam < 6 := hlam_mem.2
  have hlam_pos : 0 < lam := by linarith
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
  have hinv_lt : lam⁻¹ < 1 := by rw [inv_lt_one₀ hlam_pos]; linarith
  have hfl0 : ⌊5 + lam⁻¹⌋ = 5 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfr0 : Int.fract (5 + lam⁻¹) = lam⁻¹ := by rw [Int.fract, hfl0]; push_cast; ring
  have hfl1 : ⌊lam⌋ = 5 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfr1 : Int.fract lam = lam - 5 := by rw [Int.fract, hfl1]; push_cast; ring
  have hact : JacobiPerron.IsStepActive θ := by
    rw [JacobiPerron.isStepActive_iff]
    change Int.fract (5 + lam⁻¹) ≠ 0
    rw [hfr0]
    exact hinv_pos.ne'
  have hstep : JacobiPerron.jpStep θ = θ := by
    ext i
    fin_cases i
    · change JacobiPerron.jpStep θ (0 : Fin 1).castSucc = 5 + lam⁻¹
      rw [JacobiPerron.jpStep_castSucc hact 0]
      change Int.fract lam / Int.fract (5 + lam⁻¹) = 5 + lam⁻¹
      rw [hfr1, hfr0]
      field_simp [hlam_pos.ne']
      linear_combination hlam_eq
    · change JacobiPerron.jpStep θ (Fin.last 1) = lam
      rw [JacobiPerron.jpStep_last hact]
      change 1 / Int.fract (5 + lam⁻¹) = lam
      rw [hfr0, one_div, inv_inv]
  have hrem : ∀ k : ℕ, JacobiPerron.jpRem θ k = θ := fun k ↦ by
    induction k with
    | zero => rw [JacobiPerron.jpRem_zero]
    | succ k ih => rw [JacobiPerron.jpRem_succ, ih, hstep]
  have hnonterm : JacobiPerron.IsNonTerminating θ :=
    JacobiPerron.isNonTerminating_iff.mpr fun k ↦ by rw [hrem k]; exact hact
  have hdig : JacobiPerron.jpDigits θ = fun _ ↦ ![(5 : ℤ), 5] := by
    ext k i
    rw [JacobiPerron.jpDigits_apply, hrem k]
    fin_cases i
    · simp [θ, hfl0]
    · simp [θ, hfl1]
  have hθ_nn : ∀ i : Fin 2, 0 ≤ θ i := fun i ↦ by
    fin_cases i
    · change 0 ≤ 5 + lam⁻¹; positivity
    · change 0 ≤ lam; positivity
  have hconv : JacobiPerron.IsJacobiPerronConvergentTo (fun _ ↦ ![(5 : ℤ), 5]) θ := by
    have hconv' := JacobiPerron.isJacobiPerronConvergentTo_jpDigits_of_isNonTerminating
      hθ_nn hnonterm
    rwa [hdig] at hconv'
  exact ⟨hact, hstep, hnonterm, hdig, hconv⟩

private lemma partialMatrix_map_intCast {m : ℕ} (b : Fin (m + 1) → ℤ) :
    (JacobiPerron.partialMatrix b).map (Int.cast : ℤ → ℝ) =
      JacobiPerron.partialMatrix ((Int.cast : ℤ → ℝ) ∘ b) :=
  JacobiPerron.partialMatrix_map (Int.castRingHom ℝ) b

/-- Any root `μ` of `x ^ 3 - 5 * x ^ 2 - 5 * x - 1 = 0` gives an exact left eigenvector
`jpBasisVec 3 μ` of `cumulMatrix (jpDigits θ) 1` (`= partialMatrix ![5, 5]`) with eigenvalue `μ`.
-/
theorem cubicWitness_leftEigenvector {θ : Fin 2 → ℝ}
    (hdig : JacobiPerron.jpDigits θ = fun _ ↦ ![(5 : ℤ), 5]) {μ : ℝ}
    (hμ_eq : μ ^ 3 - 5 * μ ^ 2 - 5 * μ - 1 = 0) :
    ((JacobiPerron.cumulMatrix (JacobiPerron.jpDigits θ) 1).map
        (Int.cast : ℤ → ℝ))ᵀ.mulVec (jpBasisVec 3 μ) = μ • jpBasisVec 3 μ := by
  rw [hdig, JacobiPerron.cumulMatrix_succ, JacobiPerron.cumulMatrix_zero, Matrix.one_mul,
    partialMatrix_map_intCast]
  have hcol0 : ∀ r : Fin 3,
      JacobiPerron.partialMatrix ((Int.cast : ℤ → ℝ) ∘ ![(5 : ℤ), 5]) r 0 =
        if r = 1 then 1 else 0 := fun r ↦ by
    change JacobiPerron.partialMatrix _ r (0 : Fin 2).castSucc = _
    rw [JacobiPerron.partialMatrix_castSucc]
    fin_cases r <;> simp [Fin.ext_iff]
  have hcol1 : ∀ r : Fin 3,
      JacobiPerron.partialMatrix ((Int.cast : ℤ → ℝ) ∘ ![(5 : ℤ), 5]) r 1 =
        if r = 2 then 1 else 0 := fun r ↦ by
    change JacobiPerron.partialMatrix _ r (1 : Fin 2).castSucc = _
    rw [JacobiPerron.partialMatrix_castSucc]
    fin_cases r <;> simp [Fin.ext_iff]
  have hcol2 : ∀ r : Fin 3,
      JacobiPerron.partialMatrix ((Int.cast : ℤ → ℝ) ∘ ![(5 : ℤ), 5]) r 2 =
        if r = 0 then 1 else 5 := fun r ↦ by
    change JacobiPerron.partialMatrix _ r (Fin.last 2) = _
    rw [JacobiPerron.partialMatrix_last]
    refine Fin.cases (by simp) (fun r' ↦ by rw [Fin.cons_succ]; fin_cases r' <;> simp) r
  refine funext fun (i : Fin 3) ↦ ?_
  change (∑ r : Fin 3, JacobiPerron.partialMatrix ((Int.cast : ℤ → ℝ) ∘ ![(5 : ℤ), 5]) r i *
      μ ^ (r : ℕ)) = μ * μ ^ (i : ℕ)
  rw [Fin.sum_univ_three]
  fin_cases i
  · dsimp only
    change JacobiPerron.partialMatrix _ 0 0 * μ ^ 0 + JacobiPerron.partialMatrix _ 1 0 * μ ^ 1 +
        JacobiPerron.partialMatrix _ 2 0 * μ ^ 2 = μ * μ ^ 0
    rw [hcol0 0, hcol0 1, hcol0 2]
    norm_num
  · dsimp only
    change JacobiPerron.partialMatrix _ 0 1 * μ ^ 0 + JacobiPerron.partialMatrix _ 1 1 * μ ^ 1 +
        JacobiPerron.partialMatrix _ 2 1 * μ ^ 2 = μ * μ ^ 1
    rw [hcol1 0, hcol1 1, hcol1 2]
    norm_num
    ring
  · dsimp only
    change JacobiPerron.partialMatrix _ 0 2 * μ ^ 0 + JacobiPerron.partialMatrix _ 1 2 * μ ^ 1 +
        JacobiPerron.partialMatrix _ 2 2 * μ ^ 2 = μ * μ ^ 2
    rw [hcol2 0, hcol2 1, hcol2 2]
    norm_num
    linear_combination -hμ_eq

/-- Authentic non-degenerate `d = 3` (`m₀ = 1`) cubic witness for the periodic Jacobi–Perron
error-sum theorem: for `θ = ![5 + lam⁻¹, lam]` (`lam ∈ (5, 6)`) and `μ ∈ (-1, -1 / 2)` solving
`x ^ 3 - 5 * x ^ 2 - 5 * x - 1 = 0`, `θ` has purely `1`-periodic floor digits `![5, 5]`,
`jpBasisVec 3 μ` is a left eigenvector of `cumulMatrix (jpDigits θ) 1` with eigenvalue `|μ| < 1`,
`ϑ_{m + r} = μ ^ m * ϑ_r`, `ϑ_n → 0`, and `ϑ_0 = μ ^ 2 ≠ 0`. -/
theorem exists_cubicWitness_jpScalarErr :
    ∃ (lam μ : ℝ),
      lam ∈ Set.Ioo (5 : ℝ) 6 ∧
      lam ^ 3 - 5 * lam ^ 2 - 5 * lam - 1 = 0 ∧
      μ ∈ Set.Ioo (-1 : ℝ) (-1 / 2) ∧
      μ ^ 3 - 5 * μ ^ 2 - 5 * μ - 1 = 0 ∧
      |μ| < 1 ∧ μ < 0 ∧
      let θ : Fin 2 → ℝ := ![5 + lam⁻¹, lam]
      JacobiPerron.IsStepActive θ ∧
      JacobiPerron.jpStep θ = θ ∧
      JacobiPerron.IsNonTerminating θ ∧
      JacobiPerron.jpDigits θ = (fun _ ↦ ![(5 : ℤ), 5]) ∧
      JacobiPerron.IsJacobiPerronConvergentTo (fun _ ↦ ![(5 : ℤ), 5]) θ ∧
      ((JacobiPerron.cumulMatrix (JacobiPerron.jpDigits θ) 1).map
          (Int.cast : ℤ → ℝ))ᵀ.mulVec (jpBasisVec 3 μ) = μ • jpBasisVec 3 μ ∧
      (∀ m r : ℕ,
          jpScalarErr (JacobiPerron.jpDigits θ) μ (m + r) =
            μ ^ m * jpScalarErr (JacobiPerron.jpDigits θ) μ r) ∧
      Filter.Tendsto (fun n ↦ jpScalarErr (JacobiPerron.jpDigits θ) μ n)
        Filter.atTop (nhds 0) ∧
      jpScalarErr (JacobiPerron.jpDigits θ) μ 0 = μ ^ 2 ∧
      jpScalarErr (JacobiPerron.jpDigits θ) μ 0 ≠ 0 := by
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := exists_cubicWitness_perronRoot
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_cubicWitness_leftEigenRoot
  have hμ_lt0 : μ < 0 := by linarith [hμ_mem.2]
  have hμ_abs : |μ| < 1 := abs_lt.mpr ⟨hμ_mem.1, by linarith [hμ_mem.2]⟩
  let θ : Fin 2 → ℝ := ![5 + lam⁻¹, lam]
  obtain ⟨hact, hstep, hnonterm, hdig, hconv⟩ := cubicWitness_jpStep_eq hlam_mem hlam_eq
  have heig := cubicWitness_leftEigenvector hdig hμ_eq
  have hper : ∀ k : ℕ, JacobiPerron.jpDigits θ (k + 1) = JacobiPerron.jpDigits θ k := fun k ↦ by
    rw [hdig]
  obtain ⟨hgeom, htend⟩ := jpScalarErr_jpDigits_periodic le_rfl hper hμ_abs heig
  have hgeom' : ∀ m r : ℕ,
      jpScalarErr (JacobiPerron.jpDigits θ) μ (m + r) =
        μ ^ m * jpScalarErr (JacobiPerron.jpDigits θ) μ r := fun m r ↦ by
    simpa [mul_one] using hgeom m r
  have h0 : jpScalarErr (JacobiPerron.jpDigits θ) μ 0 = μ ^ 2 := by
    rw [jpScalarErr_def, dotProduct, Fin.sum_univ_three]
    simp [jpLastCol_apply, jpBasisVec_apply, JacobiPerron.cumulMatrix_zero]
  have h0_ne : jpScalarErr (JacobiPerron.jpDigits θ) μ 0 ≠ 0 := by
    rw [h0]
    exact pow_ne_zero 2 hμ_lt0.ne
  exact ⟨lam, μ, hlam_mem, hlam_eq, hμ_mem, hμ_eq, hμ_abs, hμ_lt0,
    hact, hstep, hnonterm, hdig, hconv, heig, hgeom', htend, h0, h0_ne⟩

end CubicWitness

end Papers.arxiv_2601_07862

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17627.Branching
public import Papers.arxiv_2602_17627.CriticalPoint
public import Papers.arxiv_2602_17627.LevelIntertwiner
public import Papers.arxiv_2602_17627.Proposition7

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Branch Matrices $B_{N-1, K}$, Norm-Squared Expansion, and Conjecture 8

Formalization of Sections 3.1, 4, and 4.1 (`B_{N-1, K}` components) of Lakey (`arXiv:2602.17627`):
1. Two-branch truncated Walsh–Hadamard matrices $B_{N-1, K}$ (`twoBranchMatrix`,
   `\label{def:standard_truncation}` (ii)) and their Kronecker block characterization
   `[W_{N-1}^{opt} ⊗ [1/√2, 1/√2]^T | W_K^{opt} ⊗ a(N - K) | T_{N-1, K}]`.
2. Branch embeddings (`twoBranchEmbedPrimary`, `twoBranchEmbedSecondary`, `twoBranchNodalUnitVec`),
   norm-squared expansion `‖B_{N-1, K}(α x + β y + γ z)‖² = F(α, β, x, y)`
   (`\label{eq:bnk_norm}`, Table 1), Conjecture 8 (`BnkOptConjecture`),
   unconditional boundary cases $K = N - 1$ and $(N, K) = (1, 0)$, and explicit verification of
   `B_{2, 0}` (`twoBranchExp_three_zero`).

## Main declarations

* `Papers.arxiv_2602_17627.alternatingColVec`, `Papers.arxiv_2602_17627.twoBranchTailMatrix`,
  `Papers.arxiv_2602_17627.twoBranchExp`, `Papers.arxiv_2602_17627.twoBranchMatrix`,
  `Papers.arxiv_2602_17627.twoBranchMatrix_block_eq`
* `Papers.arxiv_2602_17627.twoBranchEmbedPrimary`,
  `Papers.arxiv_2602_17627.twoBranchEmbedSecondary`,
  `Papers.arxiv_2602_17627.twoBranchNodalUnitVec`,
  `Papers.arxiv_2602_17627.norm_twoBranchEmbedDecomp_eq_one`,
  `Papers.arxiv_2602_17627.twoBranchMatrix_mulVec_decomp_norm_sq`,
  `Papers.arxiv_2602_17627.twoBranchMatrix_mulVec_decomp_norm_sq_l1`
* `Papers.arxiv_2602_17627.BnkOptConjecture`, `Papers.arxiv_2602_17627.bnkOptConjecture_def`,
  `Papers.arxiv_2602_17627.opNorm_twoBranchMatrix_top_eq`,
  `Papers.arxiv_2602_17627.opNorm_twoBranchMatrix_top_lt`,
  `Papers.arxiv_2602_17627.twoBranchMatrix_one_zero_eq_walshHadamard`,
  `Papers.arxiv_2602_17627.opNorm_twoBranchMatrix_one_zero`,
  `Papers.arxiv_2602_17627.opNorm_twoBranchMatrix_one_zero_lt`,
  `Papers.arxiv_2602_17627.twoBranchExp_three_zero`,
  `Papers.arxiv_2602_17627.oneNodeReduction_at_zero_twoBranchExp_three_zero`

## Source correspondence

* `\label{def:standard_truncation}` (ii), `\label{eq:two_branch}`: `alternatingColVec`,
  `twoBranchTailMatrix`, `twoBranchExp`, `twoBranchMatrix`, `twoBranchMatrix_block_eq`.
* `\label{eq:bnk_norm}`, Table 1: `twoBranchEmbedPrimary`,
  `twoBranchEmbedSecondary`, `twoBranchNodalUnitVec`, `norm_twoBranchEmbedDecomp_eq_one`,
  `twoBranchMatrix_mulVec_decomp_norm_sq`, `twoBranchMatrix_mulVec_decomp_norm_sq_l1`.
* `\label{claim:bnk_opt}`: `BnkOptConjecture`, `opNorm_twoBranchMatrix_top_eq`,
  `opNorm_twoBranchMatrix_top_lt`, `twoBranchMatrix_one_zero_eq_walshHadamard`,
  `opNorm_twoBranchMatrix_one_zero`, `opNorm_twoBranchMatrix_one_zero_lt`,
  `twoBranchExp_three_zero`, `oneNodeReduction_at_zero_twoBranchExp_three_zero`.
-/

public section

open MeasureTheory Topology WithLp
open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator
  RealInnerProductSpace

namespace Papers.arxiv_2602_17627

private theorem two_pow_eq_add_self {N : ℕ} (hN : 1 ≤ N) :
    2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
  conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
  omega

private theorem div_two_lt_pow_sub_one {N n : ℕ} (hN : 1 ≤ N) (hn : n < 2 ^ N) :
    n / 2 < 2 ^ (N - 1) := by
  have := two_pow_eq_add_self hN; omega

private theorem div_pow_sub_lt_pow {N K n : ℕ} (hK : K ≤ N) (hn : n < 2 ^ N) :
    n / 2 ^ (N - K) < 2 ^ K := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show K + (N - K) = N by omega]
  exact hn

private theorem sum_fin_dite_zero {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (f : ∀ j : Fin n, P j → ℝ) :
    (∑ j : Fin n, if h : P j then f j h else 0) = ∑ j : {j : Fin n // P j}, f j.1 j.2 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun j _ ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {j : Fin n // P j} → Fin n) h))
    (fun j _ ↦ ⟨⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private theorem sum_fin_eq_range (n : ℕ) (g : Fin n → ℝ) :
    ∑ i : Fin n, g i = ∑ k ∈ Finset.range n, if hk : k < n then g ⟨k, hk⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n then g ⟨k, hk⟩ else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private theorem real_mul_inv_sqrt_self {x : ℝ} (hx : 0 ≤ x) : x * (x.sqrt)⁻¹ = x.sqrt := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hs : 0 < x.sqrt := Real.sqrt_pos.mpr hpos
    apply mul_left_cancel₀ hs.ne'
    calc x.sqrt * (x * (x.sqrt)⁻¹) = x * (x.sqrt * (x.sqrt)⁻¹) := by ring
      _ = x.sqrt * x.sqrt := by rw [mul_inv_cancel₀ hs.ne', mul_one, Real.mul_self_sqrt hx]

private theorem sq_sqrt_two_inv : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

private theorem sum_fin_if_lt {M N : ℕ} (hMN : M ≤ N) (g : Fin M → ℝ) :
    (∑ j : Fin N, if hj : j.val < M then g ⟨j.val, hj⟩ else 0) = ∑ i : Fin M, g i := by
  rw [sum_fin_dite_zero]
  exact Finset.sum_bij (fun j _ ↦ ⟨j.1.val, j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val (n := M)) h)))
    (fun i _ ↦ ⟨⟨⟨i.val, lt_of_lt_of_le i.isLt hMN⟩, i.isLt⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem sum_fin_if_Ico {A B N : ℕ} (hABN : A + B ≤ N) (g : Fin B → ℝ) :
    (∑ j : Fin N, if h : A ≤ j.val ∧ j.val < A + B then g ⟨j.val - A, by omega⟩ else 0) =
      ∑ i : Fin B, g i := by
  rw [sum_fin_dite_zero]
  exact Finset.sum_bij (fun j _ ↦ ⟨j.1.val - A, by have := j.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ by
      have h1 := j₁.2.1; have h2 := j₂.2.1
      have hv : j₁.1.val - A = j₂.1.val - A := congrArg (Fin.val (n := B)) h
      exact Subtype.ext (Fin.ext (by omega)))
    (fun i _ ↦ ⟨⟨⟨A + i.val, by have := i.isLt; omega⟩,
        ⟨by dsimp only; omega, by dsimp only; have := i.isLt; omega⟩⟩,
      Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun _ _ ↦ rfl)

private theorem sum_fin_ite_const {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c : ℝ) :
    (∑ j : Fin n, if P j then c else 0) = ((Finset.univ.filter P).card : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private theorem toLp2_norm_sq_eq {n : ℕ} (v : Fin n → ℝ) :
    ‖toLp 2 v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private theorem opNorm_mulVec_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖toLp 2 (A *ᵥ v)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖toLp 2 v‖ ^ 2 := by
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (A.l2_opNorm_mulVec (toLp 2 v))

private theorem sum_fin_if_val_zero {N : ℕ} (f : Fin (2 ^ N) → ℝ) (C : ℝ) :
    (∑ n : Fin (2 ^ N), f n * (if n.val = 0 then C else 0)) =
      f ⟨0, Nat.two_pow_pos N⟩ * C := by
  rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos N⟩]
  · simp
  · intro n _ hn; simp [Fin.val_ne_of_ne hn]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

/-! ### Section 3: Two-Branch Truncated Walsh–Hadamard Matrices $B_{N-1, K}$ -/

/-- Alternating column vector `a(m) = [1, -1, 1, -1, …]^T / 2^{m/2} ∈ ℝ^{2^m × 1}`
(`\label{def:standard_truncation}` (ii)). -/
noncomputable def alternatingColVec (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ((2 : ℝ) ^ m)⁻¹.sqrt * (-1 : ℝ) ^ i.val

/-- Unfolding lemma for `alternatingColVec`. -/
theorem alternatingColVec_def (m : ℕ) :
    alternatingColVec m = Matrix.of fun i _ ↦ ((2 : ℝ) ^ m)⁻¹.sqrt * (-1 : ℝ) ^ i.val := by
  rw [alternatingColVec]

/-- Entrywise evaluation of `alternatingColVec`. -/
@[simp, grind =]
theorem alternatingColVec_apply (m : ℕ) (i : Fin (2 ^ m)) (j : Fin 1) :
    alternatingColVec m i j = ((2 : ℝ) ^ m)⁻¹.sqrt * (-1 : ℝ) ^ i.val := by
  rw [alternatingColVec, Matrix.of_apply]

/-- Tail matrix `T_{N-1, K} ∈ ℝ^{2^N × (2^{N-1} - 2^K)}` with top-row entries `2^{-N/2}` and `0`
elsewhere (`\label{def:standard_truncation}` (ii)). -/
noncomputable def twoBranchTailMatrix (N K : ℕ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ (N - 1) - 2 ^ K)) ℝ :=
  Matrix.of fun n _ ↦ if n.val = 0 then ((2 : ℝ) ^ N)⁻¹.sqrt else 0

/-- Unfolding lemma for `twoBranchTailMatrix`. -/
theorem twoBranchTailMatrix_def (N K : ℕ) :
    twoBranchTailMatrix N K =
      Matrix.of fun n _ ↦ if n.val = 0 then ((2 : ℝ) ^ N)⁻¹.sqrt else 0 := by
  rw [twoBranchTailMatrix]

/-- Entrywise evaluation of `twoBranchTailMatrix`. -/
@[simp, grind =]
theorem twoBranchTailMatrix_apply (N K : ℕ) (n : Fin (2 ^ N))
    (j : Fin (2 ^ (N - 1) - 2 ^ K)) :
    twoBranchTailMatrix N K n j = if n.val = 0 then ((2 : ℝ) ^ N)⁻¹.sqrt else 0 := by
  rw [twoBranchTailMatrix, Matrix.of_apply]

/-- Dyadic truncation exponent map of the two-branch matrix `B_{N-1, K}` for `1 ≤ N` and
`K ≤ N - 1`. -/
def twoBranchExp (N K : ℕ) (_hN : 1 ≤ N) (hK : K ≤ N - 1) (j : Fin (2 ^ N)) : Fin (N + 1) :=
  if hj1 : j.val < 2 ^ (N - 1) then
    ⟨(standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).val + 1, by
      have hlt := (standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).isLt; omega⟩
  else if hj2 : j.val < 2 ^ (N - 1) + 2 ^ K then
    ⟨(standardTruncatedExp K ⟨j.val - 2 ^ (N - 1), by omega⟩).val + (N - K), by
      have hlt := (standardTruncatedExp K ⟨j.val - 2 ^ (N - 1), by omega⟩).isLt; omega⟩
  else
    ⟨0, Nat.zero_lt_succ N⟩

/-- Unfolding lemma for `twoBranchExp`. -/
theorem twoBranchExp_def (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1) (j : Fin (2 ^ N)) :
    twoBranchExp N K hN hK j =
      if hj1 : j.val < 2 ^ (N - 1) then
        ⟨(standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).val + 1, by
          have hlt := (standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).isLt; omega⟩
      else if hj2 : j.val < 2 ^ (N - 1) + 2 ^ K then
        ⟨(standardTruncatedExp K ⟨j.val - 2 ^ (N - 1), by omega⟩).val + (N - K), by
          have hlt := (standardTruncatedExp K ⟨j.val - 2 ^ (N - 1), by omega⟩).isLt; omega⟩
      else
        ⟨0, Nat.zero_lt_succ N⟩ := by
  rw [twoBranchExp]

/-- Primary-branch exponent formula for `twoBranchExp`. -/
theorem twoBranchExp_of_lt {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1) {j : Fin (2 ^ N)}
    (hj1 : j.val < 2 ^ (N - 1)) :
    (twoBranchExp N K hN hK j).val = (standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).val + 1 := by
  rw [twoBranchExp_def]; simp only [hj1, ↓reduceDIte]

/-- Secondary-branch exponent formula for `twoBranchExp`. -/
theorem twoBranchExp_of_mem_secondary {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1) {j : Fin (2 ^ N)}
    (hj1 : 2 ^ (N - 1) ≤ j.val) (hj2 : j.val < 2 ^ (N - 1) + 2 ^ K) :
    (twoBranchExp N K hN hK j).val =
      (standardTruncatedExp K ⟨j.val - 2 ^ (N - 1), by omega⟩).val + (N - K) := by
  rw [twoBranchExp_def]; simp only [not_lt.mpr hj1, hj2, ↓reduceDIte]

/-- Nodal tail exponent formula for `twoBranchExp`. -/
theorem twoBranchExp_of_ge {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1) {j : Fin (2 ^ N)}
    (hj2 : 2 ^ (N - 1) + 2 ^ K ≤ j.val) :
    (twoBranchExp N K hN hK j).val = 0 := by
  have := Nat.two_pow_pos K
  rw [twoBranchExp_def, dite_eq_right (fun h ↦ False.elim (by omega)),
    dite_eq_right (fun h ↦ False.elim (by omega))]

/-- The standard two-branch truncated Walsh–Hadamard matrix `B_{N-1, K}` of size `2^N × 2^N`
(`\label{def:standard_truncation}` (ii)). -/
noncomputable def twoBranchMatrix (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  dyadicTruncatedWH N (twoBranchExp N K hN hK)

/-- Unfolding lemma for `twoBranchMatrix`. -/
theorem twoBranchMatrix_def (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1) :
    twoBranchMatrix N K hN hK = dyadicTruncatedWH N (twoBranchExp N K hN hK) := by
  rw [twoBranchMatrix]

/-- Entrywise evaluation of `twoBranchMatrix`. -/
@[simp, grind =]
theorem twoBranchMatrix_apply (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (n j : Fin (2 ^ N)) :
    twoBranchMatrix N K hN hK n j =
      if n.val < 2 ^ (twoBranchExp N K hN hK j).val then walshHadamard N n j else 0 := by
  rw [twoBranchMatrix, dyadicTruncatedWH_apply]

private theorem walshSign_secondary_block {N K q r j' : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (hr : r < 2 ^ (N - K)) (hj' : j' < 2 ^ K) :
    walshSign N (2 ^ (N - K) * q + r) (2 ^ (N - 1) + j') =
      walshSign K q j' * (-1 : ℝ) ^ r := by
  have hj'_le_N1 : j' < 2 ^ (N - 1) := lt_of_lt_of_le hj' (Nat.pow_le_pow_right (by omega) hK)
  rw [walshSign_def, walshSign_def]
  have hsplit_top : ∏ i ∈ Finset.range N,
      ((-1 : ℝ) ^ ((2 ^ (N - K) * q + r) / 2 ^ (N - 1 - i))) ^
        (((2 ^ (N - 1) + j') / 2 ^ i) % 2) =
      (∏ i ∈ Finset.range (N - 1),
        ((-1 : ℝ) ^ ((2 ^ (N - K) * q + r) / 2 ^ (N - 1 - i))) ^
          (((2 ^ (N - 1) + j') / 2 ^ i) % 2)) *
      ((-1 : ℝ) ^ ((2 ^ (N - K) * q + r) / 2 ^ (N - 1 - (N - 1)))) ^
        (((2 ^ (N - 1) + j') / 2 ^ (N - 1)) % 2) := by
    conv_lhs => arg 1; rw [show N = (N - 1) + 1 by omega]
    rw [Finset.prod_range_succ]
  have hlast_factor : ((-1 : ℝ) ^ ((2 ^ (N - K) * q + r) / 2 ^ (N - 1 - (N - 1)))) ^
      (((2 ^ (N - 1) + j') / 2 ^ (N - 1)) % 2) = (-1 : ℝ) ^ r := by
    have hdiv_top : (2 ^ (N - 1) + j') / 2 ^ (N - 1) = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos (N - 1)), Nat.div_eq_of_lt hj'_le_N1]
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : N - K ≠ 0)) q
    rw [Nat.sub_self, pow_zero, Nat.div_one, hdiv_top, show 1 % 2 = 1 by rfl, pow_one, ht,
      add_comm, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  rw [hsplit_top, hlast_factor]; congr 1
  rw [← Finset.prod_subset (Finset.range_mono (by omega : K ≤ N - 1))]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow_j : 2 ^ (N - 1) = 2 ^ i * 2 ^ (N - 1 - i) := by rw [← pow_add]; congr 1; omega
    obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : N - 1 - i ≠ 0)
    have hpow_n : 2 ^ (N - 1 - i) = 2 ^ (N - K) * 2 ^ (K - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [show ((2 ^ (N - 1) + j') / 2 ^ i) % 2 = (j' / 2 ^ i) % 2 by
        rw [hpow_j, Nat.mul_add_div (Nat.two_pow_pos i), hs]; omega,
      show (2 ^ (N - K) * q + r) / 2 ^ (N - 1 - i) = q / 2 ^ (K - 1 - i) by
        rw [hpow_n, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hr, add_zero]]
  · intro i hi hnotK
    rw [Finset.mem_range] at hi hnotK
    have hj'_lt_i : j' < 2 ^ i := lt_of_lt_of_le hj' (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow_j : 2 ^ (N - 1) = 2 ^ i * 2 ^ (N - 1 - i) := by rw [← pow_add]; congr 1; omega
    obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : N - 1 - i ≠ 0)
    rw [show ((2 ^ (N - 1) + j') / 2 ^ i) % 2 = 0 by
      rw [hpow_j, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hj'_lt_i, add_zero, hs]
      omega, pow_zero]

private theorem walshHadamard_primary_block {N : ℕ} (hN : 1 ≤ N) {n j : Fin (2 ^ N)}
    (hj1 : j.val < 2 ^ (N - 1)) :
    walshHadamard N n j =
      walshHadamard (N - 1) ⟨n.val / 2, div_two_lt_pow_sub_one hN n.isLt⟩ ⟨j.val, hj1⟩ *
        (Real.sqrt 2)⁻¹ := by
  have hN_eq : N = (N - 1) + 1 := by omega
  have hsymm : ∀ (k : ℕ) (a b : Fin (2 ^ k)), walshHadamard k a b = walshHadamard k b a :=
    fun k a b ↦ by
      simpa [Matrix.transpose_apply] using
        (congrFun (congrFun (transpose_walshHadamard k) a) b).symm
  have hsucc := walshHadamard_succ_top (N - 1) ⟨j.val, hj1⟩
    ⟨n.val / 2, div_two_lt_pow_sub_one hN n.isLt⟩ ⟨n.val % 2, Nat.mod_lt _ (by omega)⟩
  simp only [Matrix.kroneckerMap_apply, haarRowPlus_apply] at hsucc
  have hcast : ∀ (M : ℕ) (hM : N = M) (a b : Fin (2 ^ N)),
      walshHadamard N a b = walshHadamard M ⟨a.val, hM ▸ a.isLt⟩ ⟨b.val, hM ▸ b.isLt⟩ := by
    rintro M rfl a b; rfl
  have hn_eq : (⟨2 * (n.val / 2) + n.val % 2, by
      have := div_two_lt_pow_sub_one hN n.isLt; rw [pow_succ']; omega⟩ :
      Fin (2 ^ ((N - 1) + 1))) = ⟨n.val, hN_eq ▸ n.isLt⟩ := Fin.ext (Nat.div_add_mod n.val 2)
  rw [hn_eq] at hsucc; rw [hsymm N n j, hcast ((N - 1) + 1) hN_eq j n, hsucc, hsymm (N - 1)]

/-- Kronecker block characterization of the two-branch matrix `B_{N-1, K}`:
- columns `j < 2^{N-1}` form `W_{N-1}^{opt} ⊗ [1/√2, 1/√2]^T`;
- columns `2^{N-1} ≤ j < 2^{N-1} + 2^K` form `W_K^{opt} ⊗ a(N - K)`;
- columns `2^{N-1} + 2^K ≤ j` form `T_{N-1, K}`. -/
theorem twoBranchMatrix_block_eq {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (n j : Fin (2 ^ N)) :
    (∀ hj1 : j.val < 2 ^ (N - 1),
      twoBranchMatrix N K hN hK n j =
        (standardTruncatedWH (N - 1) ⊗ₖ (haarRowPlus)ᵀ)
          (⟨n.val / 2, by have := n.isLt; have := two_pow_eq_add_self hN; omega⟩,
           ⟨n.val % 2, Nat.mod_lt _ (by omega)⟩)
          (⟨j.val, hj1⟩, 0)) ∧
    (∀ (hj1 : 2 ^ (N - 1) ≤ j.val) (hj2 : j.val < 2 ^ (N - 1) + 2 ^ K),
      twoBranchMatrix N K hN hK n j =
        (standardTruncatedWH K ⊗ₖ alternatingColVec (N - K))
          (⟨n.val / 2 ^ (N - K), by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
              show K + (N - K) = N by omega]
            exact n.isLt⟩,
           ⟨n.val % 2 ^ (N - K), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
          (⟨j.val - 2 ^ (N - 1), by omega⟩, 0)) ∧
    (∀ hj2 : 2 ^ (N - 1) + 2 ^ K ≤ j.val,
      twoBranchMatrix N K hN hK n j =
        twoBranchTailMatrix N K n ⟨j.val - (2 ^ (N - 1) + 2 ^ K), by
          have := j.isLt; have := two_pow_eq_add_self hN; omega⟩) := by
  refine ⟨fun hj1 ↦ ?_, fun hj1 hj2 ↦ ?_, fun hj2 ↦ ?_⟩
  · rw [twoBranchMatrix_apply, twoBranchExp_of_lt hN hK hj1, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, haarRowPlus_apply, standardTruncatedWH_apply]
    have hlt_iff : n.val < 2 ^ ((standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).val + 1) ↔
        n.val / 2 < 2 ^ (standardTruncatedExp (N - 1) ⟨j.val, hj1⟩).val := by rw [pow_succ']; omega
    split_ifs with h1 h2 h3
    · exact walshHadamard_primary_block hN hj1
    · exact False.elim (h2 (hlt_iff.mp h1))
    · exact False.elim (h1 (hlt_iff.mpr h3))
    · ring
  · rw [twoBranchMatrix_apply, twoBranchExp_of_mem_secondary hN hK hj1 hj2,
      Matrix.kroneckerMap_apply, standardTruncatedWH_apply, alternatingColVec_apply]
    let q := n.val / 2 ^ (N - K); let r := n.val % 2 ^ (N - K); let j' := j.val - 2 ^ (N - 1)
    have hj'_lt : j' < 2 ^ K := by dsimp only [j']; omega
    have hlt_iff : n.val < 2 ^ ((standardTruncatedExp K ⟨j', hj'_lt⟩).val + (N - K)) ↔
        q < 2 ^ (standardTruncatedExp K ⟨j', hj'_lt⟩).val := by
      rw [pow_add, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (N - K))]
    split_ifs with h1 h2 h3
    · rw [walshHadamard_apply, walshHadamard_apply]
      have hsign : walshSign N n.val j.val = walshSign K q j' * (-1 : ℝ) ^ r := by
        rw [← Nat.div_add_mod n.val (2 ^ (N - K)), ← Nat.add_sub_of_le hj1]
        exact walshSign_secondary_block hN hK (Nat.mod_lt _ (Nat.two_pow_pos _)) hj'_lt
      have hscale : ((2 : ℝ) ^ N)⁻¹.sqrt = ((2 : ℝ) ^ K)⁻¹.sqrt * ((2 : ℝ) ^ (N - K))⁻¹.sqrt := by
        conv_lhs =>
          rw [show N = K + (N - K) by omega, pow_add, mul_inv, Real.sqrt_mul (by positivity)]
      rw [hsign, hscale]; ring
    · exact False.elim (h2 (hlt_iff.mp h1))
    · exact False.elim (h1 (hlt_iff.mpr h3))
    · ring
  · have hK_le : 2 ^ K ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by omega) hK
    have hN_eq := two_pow_eq_add_self hN; have := Nat.two_pow_pos K
    rw [twoBranchMatrix_apply, twoBranchExp_of_ge hN hK hj2, twoBranchTailMatrix_apply, pow_zero]
    split_ifs with h1 h2 h3
    · rw [show n = ⟨0, Nat.two_pow_pos N⟩ from Fin.ext h2, walshHadamard_apply, walshSign_def,
        Finset.prod_eq_one (fun _ _ ↦ by simp), mul_one]
    · omega
    · omega
    · rfl

/-! ### Section 4: Norm-Squared Expansion and Conjecture 8 -/

/-- Primary-branch embedding `ℝ^{2^{N-1}} → ℝ^{2^N}` placing `x` on the first `2^{N-1}`
coordinates. -/
def twoBranchEmbedPrimary (N : ℕ) (_hN : 1 ≤ N) (x : Fin (2 ^ (N - 1)) → ℝ) : Fin (2 ^ N) → ℝ :=
  fun j ↦ if hj : j.val < 2 ^ (N - 1) then x ⟨j.val, hj⟩ else 0

/-- Unfolding lemma for `twoBranchEmbedPrimary`. -/
theorem twoBranchEmbedPrimary_def (N : ℕ) (hN : 1 ≤ N) (x : Fin (2 ^ (N - 1)) → ℝ) :
    twoBranchEmbedPrimary N hN x =
      fun j ↦ if hj : j.val < 2 ^ (N - 1) then x ⟨j.val, hj⟩ else 0 := by
  funext j; rw [twoBranchEmbedPrimary]

/-- Coordinate evaluation of `twoBranchEmbedPrimary`. -/
@[simp, grind =]
theorem twoBranchEmbedPrimary_apply (N : ℕ) (hN : 1 ≤ N) (x : Fin (2 ^ (N - 1)) → ℝ)
    (j : Fin (2 ^ N)) :
    twoBranchEmbedPrimary N hN x j =
      if hj : j.val < 2 ^ (N - 1) then x ⟨j.val, hj⟩ else 0 := by
  rw [twoBranchEmbedPrimary]

/-- `twoBranchEmbedPrimary` is an `ℓ²` isometry. -/
theorem norm_twoBranchEmbedPrimary (N : ℕ) (hN : 1 ≤ N) (x : Fin (2 ^ (N - 1)) → ℝ) :
    ‖toLp 2 (twoBranchEmbedPrimary N hN x)‖ = ‖toLp 2 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq]
  have hterm : ∀ j : Fin (2 ^ N), (twoBranchEmbedPrimary N hN x j) ^ 2 =
      if hj : j.val < 2 ^ (N - 1) then x ⟨j.val, hj⟩ ^ 2 else 0 := fun j ↦ by
    simp only [twoBranchEmbedPrimary_apply]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  exact sum_fin_if_lt (Nat.pow_le_pow_right (by omega) (by omega)) (fun i ↦ x i ^ 2)

/-- Secondary-branch embedding `ℝ^{2^K} → ℝ^{2^N}` placing `y` on indices
`2^{N-1} ≤ j < 2^{N-1} + 2^K`. -/
def twoBranchEmbedSecondary (N K : ℕ) (_hN : 1 ≤ N) (_hK : K ≤ N - 1)
    (y : Fin (2 ^ K) → ℝ) : Fin (2 ^ N) → ℝ :=
  fun j ↦ if h : 2 ^ (N - 1) ≤ j.val ∧ j.val < 2 ^ (N - 1) + 2 ^ K then
    y ⟨j.val - 2 ^ (N - 1), by have := Nat.two_pow_pos K; omega⟩ else 0

/-- Unfolding lemma for `twoBranchEmbedSecondary`. -/
theorem twoBranchEmbedSecondary_def (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (y : Fin (2 ^ K) → ℝ) :
    twoBranchEmbedSecondary N K hN hK y =
      fun j ↦ if h : 2 ^ (N - 1) ≤ j.val ∧ j.val < 2 ^ (N - 1) + 2 ^ K then
        y ⟨j.val - 2 ^ (N - 1), by have := Nat.two_pow_pos K; omega⟩
      else 0 := by
  funext j; rw [twoBranchEmbedSecondary]

/-- Coordinate evaluation of `twoBranchEmbedSecondary`. -/
@[simp, grind =]
theorem twoBranchEmbedSecondary_apply (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (y : Fin (2 ^ K) → ℝ) (j : Fin (2 ^ N)) :
    twoBranchEmbedSecondary N K hN hK y j =
      if h : 2 ^ (N - 1) ≤ j.val ∧ j.val < 2 ^ (N - 1) + 2 ^ K then
        y ⟨j.val - 2 ^ (N - 1), by have := Nat.two_pow_pos K; omega⟩
      else 0 := by rw [twoBranchEmbedSecondary]

/-- `twoBranchEmbedSecondary` is an `ℓ²` isometry. -/
theorem norm_twoBranchEmbedSecondary (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (y : Fin (2 ^ K) → ℝ) :
    ‖toLp 2 (twoBranchEmbedSecondary N K hN hK y)‖ = ‖toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq]
  have hK_le : 2 ^ K ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by omega) hK
  have hN_eq := two_pow_eq_add_self hN; have := Nat.two_pow_pos K
  have hterm : ∀ j : Fin (2 ^ N), (twoBranchEmbedSecondary N K hN hK y j) ^ 2 =
      if h : 2 ^ (N - 1) ≤ j.val ∧ j.val < 2 ^ (N - 1) + 2 ^ K then
        y ⟨j.val - 2 ^ (N - 1), by omega⟩ ^ 2 else 0 := fun j ↦ by
    simp only [twoBranchEmbedSecondary_apply]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  exact sum_fin_if_Ico (by omega) (fun i ↦ y i ^ 2)

/-- Nodal unit vector `z ∈ ℝ^{2^N}` supported on the last `2^{N-1} - 2^K` coordinates with
constant entry `(2^{N-1} - 2^K)^{-1/2}` for `K < N - 1`. -/
noncomputable def twoBranchNodalUnitVec (N K : ℕ) (_hN : 1 ≤ N) (_hK : K < N - 1) :
    Fin (2 ^ N) → ℝ :=
  fun j ↦ if 2 ^ (N - 1) + 2 ^ K ≤ j.val then (((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ).sqrt)⁻¹ else 0

/-- Unfolding lemma for `twoBranchNodalUnitVec`. -/
theorem twoBranchNodalUnitVec_def (N K : ℕ) (hN : 1 ≤ N) (hK : K < N - 1) :
    twoBranchNodalUnitVec N K hN hK = fun j ↦ if 2 ^ (N - 1) + 2 ^ K ≤ j.val then
      (((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ).sqrt)⁻¹ else 0 := by
  funext j; rw [twoBranchNodalUnitVec]

/-- Coordinate evaluation of `twoBranchNodalUnitVec`. -/
@[simp, grind =]
theorem twoBranchNodalUnitVec_apply (N K : ℕ) (hN : 1 ≤ N) (hK : K < N - 1) (j : Fin (2 ^ N)) :
    twoBranchNodalUnitVec N K hN hK j = if 2 ^ (N - 1) + 2 ^ K ≤ j.val then
      (((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ).sqrt)⁻¹ else 0 := by rw [twoBranchNodalUnitVec]

private theorem card_nodal_tail (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1) :
    (Finset.univ.filter fun j : Fin (2 ^ N) ↦ 2 ^ (N - 1) + 2 ^ K ≤ j.val).card =
      2 ^ (N - 1) - 2 ^ K := by
  have hK_le : 2 ^ K ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by omega) hK
  have hN_eq := two_pow_eq_add_self hN
  have hbij : (Finset.univ.filter fun j : Fin (2 ^ N) ↦ 2 ^ (N - 1) + 2 ^ K ≤ j.val).card =
      (Finset.Ico (2 ^ (N - 1) + 2 ^ K) (2 ^ N)).card :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]; omega

/-- `twoBranchNodalUnitVec` has unit Euclidean norm. -/
theorem norm_twoBranchNodalUnitVec (N K : ℕ) (hN : 1 ≤ N) (hK : K < N - 1) :
    ‖toLp 2 (twoBranchNodalUnitVec N K hN hK)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [toLp2_norm_sq_eq]
  have hdiff_pos : 0 < 2 ^ (N - 1) - 2 ^ K := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) hK)
  have hterm : ∀ j : Fin (2 ^ N), (twoBranchNodalUnitVec N K hN hK j) ^ 2 =
      if 2 ^ (N - 1) + 2 ^ K ≤ j.val then ((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ)⁻¹ else 0 := fun j ↦ by
    simp only [twoBranchNodalUnitVec_apply]
    split_ifs <;> [rw [sq, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_fin_ite_const,
    card_nodal_tail N K hN (le_of_lt hK), one_pow]
  have hpos : (0 : ℝ) < ((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ) := by exact_mod_cast hdiff_pos
  exact mul_inv_cancel₀ hpos.ne'

/-- For unit `x`, `y` and `α² + β² + γ² = 1`, the combination `α e₁ + β e₂ + γ z` is a unit
vector in `ℝ^{2^N}`. -/
theorem norm_twoBranchEmbedDecomp_eq_one {N K : ℕ} (hN : 1 ≤ N) (hK : K < N - 1)
    {x : Fin (2 ^ (N - 1)) → ℝ} {y : Fin (2 ^ K) → ℝ} (hx : ‖toLp 2 x‖ = 1)
    (hy : ‖toLp 2 y‖ = 1) {α β γ : ℝ} (hsphere : α ^ 2 + β ^ 2 + γ ^ 2 = 1) :
    ‖toLp 2 (α • twoBranchEmbedPrimary N hN x +
      β • twoBranchEmbedSecondary N K hN (le_of_lt hK) y +
      γ • twoBranchNodalUnitVec N K hN hK)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [toLp2_norm_sq_eq]
  let e₁ := twoBranchEmbedPrimary N hN x
  let e₂ := twoBranchEmbedSecondary N K hN (le_of_lt hK) y
  let e₃ := twoBranchNodalUnitVec N K hN hK; have := Nat.two_pow_pos K
  have h1_sq : ∑ j : Fin (2 ^ N), e₁ j ^ 2 = 1 := by
    rw [← toLp2_norm_sq_eq, norm_twoBranchEmbedPrimary, hx, one_pow]
  have h2_sq : ∑ j : Fin (2 ^ N), e₂ j ^ 2 = 1 := by
    rw [← toLp2_norm_sq_eq, norm_twoBranchEmbedSecondary, hy, one_pow]
  have h3_sq : ∑ j : Fin (2 ^ N), e₃ j ^ 2 = 1 := by
    rw [← toLp2_norm_sq_eq, norm_twoBranchNodalUnitVec, one_pow]
  have h12 : ∀ j, e₁ j * e₂ j = 0 := fun j ↦ by
    simp only [e₁, e₂, twoBranchEmbedPrimary_apply, twoBranchEmbedSecondary_apply]
    split_ifs <;> first | omega | ring
  have h13 : ∀ j, e₁ j * e₃ j = 0 := fun j ↦ by
    simp only [e₁, e₃, twoBranchEmbedPrimary_apply, twoBranchNodalUnitVec_apply]
    split_ifs <;> first | omega | ring
  have h23 : ∀ j, e₂ j * e₃ j = 0 := fun j ↦ by
    simp only [e₂, e₃, twoBranchEmbedSecondary_apply, twoBranchNodalUnitVec_apply]
    split_ifs <;> first | omega | ring
  have hcoord : ∀ j : Fin (2 ^ N), (α * e₁ j + β * e₂ j + γ * e₃ j) ^ 2 =
      α ^ 2 * e₁ j ^ 2 + β ^ 2 * e₂ j ^ 2 + γ ^ 2 * e₃ j ^ 2 := fun j ↦ by
    linear_combination (2 * α * β) * h12 j + (2 * α * γ) * h13 j + (2 * β * γ) * h23 j
  change ∑ j : Fin (2 ^ N), (α * e₁ j + β * e₂ j + γ * e₃ j) ^ 2 = 1 ^ 2
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, h1_sq, h2_sq, h3_sq]; linarith

private theorem twoBranchMatrix_mulVec_primary_apply {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (x : Fin (2 ^ (N - 1)) → ℝ) (n : Fin (2 ^ N)) :
    (twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedPrimary N hN x) n =
      (Real.sqrt 2)⁻¹ * (standardTruncatedWH (N - 1) *ᵥ x)
        ⟨n.val / 2, div_two_lt_pow_sub_one hN n.isLt⟩ := by
  have hpow_le : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [Matrix.mulVec, dotProduct, twoBranchEmbedPrimary_apply]
  let g : Fin (2 ^ (N - 1)) → ℝ := fun i ↦
    (Real.sqrt 2)⁻¹ *
      (standardTruncatedWH (N - 1) ⟨n.val / 2, div_two_lt_pow_sub_one hN n.isLt⟩ i * x i)
  rw [Finset.sum_congr rfl fun j _ ↦ show twoBranchMatrix N K hN hK n j *
      (if hj : j.val < 2 ^ (N - 1) then x ⟨j.val, hj⟩ else 0) =
      if hj : j.val < 2 ^ (N - 1) then g ⟨j.val, hj⟩ else 0 by
    split_ifs with hj
    · rw [(twoBranchMatrix_block_eq hN hK n j).1 hj]
      simp only [g, Matrix.kroneckerMap_apply, Matrix.transpose_apply, haarRowPlus_apply]; ring
    · ring, sum_fin_if_lt hpow_le g, Finset.mul_sum]

private theorem twoBranchMatrix_mulVec_secondary_apply {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (y : Fin (2 ^ K) → ℝ) (n : Fin (2 ^ N)) :
    (twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedSecondary N K hN hK y) n =
      ((2 : ℝ) ^ (N - K))⁻¹.sqrt * (-1 : ℝ) ^ (n.val % 2 ^ (N - K)) *
        (standardTruncatedWH K *ᵥ y)
          ⟨n.val / 2 ^ (N - K), div_pow_sub_lt_pow (by omega) n.isLt⟩ := by
  have hK_le : 2 ^ K ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by omega) hK
  have hN_eq := two_pow_eq_add_self hN; have := Nat.two_pow_pos K
  simp only [Matrix.mulVec, dotProduct, twoBranchEmbedSecondary_apply]
  let g : Fin (2 ^ K) → ℝ := fun i ↦
    ((2 : ℝ) ^ (N - K))⁻¹.sqrt * (-1 : ℝ) ^ (n.val % 2 ^ (N - K)) *
      (standardTruncatedWH K ⟨n.val / 2 ^ (N - K), div_pow_sub_lt_pow (by omega) n.isLt⟩ i * y i)
  rw [Finset.sum_congr rfl fun j _ ↦ show twoBranchMatrix N K hN hK n j *
      (if h : 2 ^ (N - 1) ≤ j.val ∧ j.val < 2 ^ (N - 1) + 2 ^ K then
        y ⟨j.val - 2 ^ (N - 1), by omega⟩ else 0) =
      if h : 2 ^ (N - 1) ≤ j.val ∧ j.val < 2 ^ (N - 1) + 2 ^ K then
        g ⟨j.val - 2 ^ (N - 1), by omega⟩ else 0 by
    split_ifs with hj
    · rw [(twoBranchMatrix_block_eq hN hK n j).2.1 hj.1 hj.2]
      simp only [g, Matrix.kroneckerMap_apply, alternatingColVec_apply]; ring
    · ring, sum_fin_if_Ico (by omega : 2 ^ (N - 1) + 2 ^ K ≤ 2 ^ N) g, Finset.mul_sum]

private theorem twoBranchMatrix_mulVec_nodal_apply {N K : ℕ} (hN : 1 ≤ N) (hK : K < N - 1)
    (n : Fin (2 ^ N)) :
    (twoBranchMatrix N K hN (le_of_lt hK) *ᵥ twoBranchNodalUnitVec N K hN hK) n =
      if n.val = 0 then ((1 / 2 : ℝ) - (2 : ℝ) ^ ((K : ℤ) - (N : ℤ))).sqrt else 0 := by
  simp only [Matrix.mulVec, dotProduct, twoBranchNodalUnitVec_apply]
  have hterm : ∀ j : Fin (2 ^ N),
      twoBranchMatrix N K hN (le_of_lt hK) n j *
        (if 2 ^ (N - 1) + 2 ^ K ≤ j.val then (((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ).sqrt)⁻¹ else 0) =
      if 2 ^ (N - 1) + 2 ^ K ≤ j.val then
        (if n.val = 0 then ((2 : ℝ) ^ N)⁻¹.sqrt * (((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ).sqrt)⁻¹ else 0)
      else 0 := fun j ↦ by
    split_ifs with hj hn0
    · rw [(twoBranchMatrix_block_eq hN (le_of_lt hK) n j).2.2 hj, twoBranchTailMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn0))]
    · rw [(twoBranchMatrix_block_eq hN (le_of_lt hK) n j).2.2 hj, twoBranchTailMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0 h)), zero_mul]
    · ring
  simp_rw [hterm, sum_fin_ite_const, card_nodal_tail N K hN (le_of_lt hK)]
  split_ifs with hn0
  · rw [← mul_assoc, mul_comm ((2 ^ (N - 1) - 2 ^ K : ℕ) : ℝ), mul_assoc,
      real_mul_inv_sqrt_self (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (le_of_lt hK)), Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, mul_sub]
    congr 1
    · have hN_eq : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
      rw [hN_eq]; field_simp
    · rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
        mul_comm]
  · ring

private theorem standardTruncatedWH_mulVec_zero_row (m : ℕ) (v : Fin (2 ^ m) → ℝ) :
    (standardTruncatedWH m *ᵥ v) ⟨0, Nat.two_pow_pos m⟩ =
      ((2 : ℝ) ^ m)⁻¹.sqrt * ∑ i : Fin (2 ^ m), v i := by
  simp only [Matrix.mulVec, dotProduct, standardTruncatedWH_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.two_pow_pos _))), walshHadamard_apply,
    walshSign_def, Finset.prod_eq_one (fun _ _ ↦ by simp), mul_one]

private theorem norm_sq_twoBranchMatrix_mulVec_primary {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (x : Fin (2 ^ (N - 1)) → ℝ) :
    ‖toLp 2 (twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedPrimary N hN x)‖ ^ 2 =
      ‖toLp 2 (standardTruncatedWH (N - 1) *ᵥ x)‖ ^ 2 := by
  rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq]; simp only [twoBranchMatrix_mulVec_primary_apply]
  have hpow_N := two_pow_eq_add_self hN
  rw [sum_fin_eq_range (2 ^ N)]; conv_lhs => arg 1; rw [hpow_N, ← two_mul]
  rw [sum_range_two_mul, ← Fin.sum_univ_eq_sum_range _ (2 ^ (N - 1))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq := q.isLt; have hq0 : 2 * q.val < 2 ^ N := by omega
  have hq1 : 2 * q.val + 1 < 2 ^ N := by omega
  have hd0 : (⟨(2 * q.val) / 2, div_two_lt_pow_sub_one hN hq0⟩ : Fin (2 ^ (N - 1))) = q :=
    Fin.ext (by dsimp only; omega)
  have hd1 : (⟨(2 * q.val + 1) / 2, div_two_lt_pow_sub_one hN hq1⟩ : Fin (2 ^ (N - 1))) = q :=
    Fin.ext (by dsimp only; omega)
  simp only [hq0, hq1, ↓reduceDIte, hd0, hd1]
  calc ((Real.sqrt 2)⁻¹ * (standardTruncatedWH (N - 1) *ᵥ x) q) ^ 2 +
        ((Real.sqrt 2)⁻¹ * (standardTruncatedWH (N - 1) *ᵥ x) q) ^ 2
      = 2 * ((Real.sqrt 2)⁻¹) ^ 2 * ((standardTruncatedWH (N - 1) *ᵥ x) q) ^ 2 := by ring
    _ = ((standardTruncatedWH (N - 1) *ᵥ x) q) ^ 2 := by rw [sq_sqrt_two_inv]; ring

private theorem norm_sq_twoBranchMatrix_mulVec_secondary {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (y : Fin (2 ^ K) → ℝ) :
    ‖toLp 2 (twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedSecondary N K hN hK y)‖ ^ 2 =
      ‖toLp 2 (standardTruncatedWH K *ᵥ y)‖ ^ 2 := by
  rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq]; simp only [twoBranchMatrix_mulVec_secondary_apply]
  have hN_eq : N = (N - K) + K := by omega
  let e : Fin (2 ^ K) × Fin (2 ^ (N - K)) ≃ Fin (2 ^ N) :=
    { toFun := fun qr ↦ ⟨2 ^ (N - K) * qr.1.val + qr.2.val, by
        have hq := qr.1.isLt; have hr := qr.2.isLt
        have hmul : 2 ^ (N - K) * qr.1.val + qr.2.val < 2 ^ (N - K) * 2 ^ K := by
          nlinarith [Nat.two_pow_pos (N - K)]
        rwa [← pow_add, ← hN_eq] at hmul⟩
      invFun := fun n ↦
        (⟨n.val / 2 ^ (N - K), div_pow_sub_lt_pow (by omega) n.isLt⟩,
         ⟨n.val % 2 ^ (N - K), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      left_inv := fun qr ↦ by
        ext
        · dsimp only; rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt qr.2.isLt, add_zero]
        · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2.isLt]
      right_inv := fun n ↦ by ext; dsimp only; exact Nat.div_add_mod n.val (2 ^ (N - K)) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hterm : ∀ r : Fin (2 ^ (N - K)),
      (((2 : ℝ) ^ (N - K))⁻¹.sqrt * (-1 : ℝ) ^ ((e (q, r)).val % 2 ^ (N - K)) *
        (standardTruncatedWH K *ᵥ y)
          ⟨(e (q, r)).val / 2 ^ (N - K), div_pow_sub_lt_pow (by omega) (e (q, r)).isLt⟩) ^ 2 =
      ((2 : ℝ) ^ (N - K))⁻¹ * ((standardTruncatedWH K *ᵥ y) q) ^ 2 := fun r ↦ by
    have hq_eq : (⟨(e (q, r)).val / 2 ^ (N - K),
        div_pow_sub_lt_pow (by omega) (e (q, r)).isLt⟩ : Fin (2 ^ K)) = q := by
      ext; change (2 ^ (N - K) * q.val + r.val) / 2 ^ (N - K) = q.val
      rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt r.isLt, add_zero]
    rw [hq_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      mul_comm ((e (q, r)).val % 2 ^ (N - K)) 2, pow_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (N - K) ≠ 0), one_mul]

private theorem dotProduct_twoBranchMatrix_primary_secondary {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ N - 1)
    (x : Fin (2 ^ (N - 1)) → ℝ) (y : Fin (2 ^ K) → ℝ) :
    (twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedPrimary N hN x) ⬝ᵥ
      (twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedSecondary N K hN hK y) = 0 := by
  let u₁ := twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedPrimary N hN x
  let u₂ := twoBranchMatrix N K hN hK *ᵥ twoBranchEmbedSecondary N K hN hK y
  change ∑ n : Fin (2 ^ N), u₁ n * u₂ n = 0
  have hpow_N := two_pow_eq_add_self hN
  rw [sum_fin_eq_range (2 ^ N)]; conv_lhs => arg 1; rw [hpow_N, ← two_mul]
  rw [sum_range_two_mul]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [Finset.mem_range] at hq
  have hq0 : 2 * q < 2 ^ N := by omega
  have hq1 : 2 * q + 1 < 2 ^ N := by omega
  simp only [hq0, hq1, ↓reduceDIte]
  have hu₁_eq : u₁ ⟨2 * q + 1, hq1⟩ = u₁ ⟨2 * q, hq0⟩ := by
    dsimp only [u₁]; rw [twoBranchMatrix_mulVec_primary_apply, twoBranchMatrix_mulVec_primary_apply]
    congr 2; ext; dsimp only; omega
  have hpow_NK : 2 ^ (N - K) = 2 * 2 ^ (N - K - 1) := by
    conv_lhs => rw [show N - K = (N - K - 1) + 1 by omega, pow_succ']
  have hdiv_eq : (2 * q + 1) / 2 ^ (N - K) = (2 * q) / 2 ^ (N - K) := by
    rw [hpow_NK, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have hmod_eq : (2 * q + 1) % 2 ^ (N - K) = (2 * q) % 2 ^ (N - K) + 1 := by
    have hpos_NK1 := Nat.two_pow_pos (N - K - 1)
    have hmod_lt : (2 * q) % 2 ^ (N - K) < 2 * 2 ^ (N - K - 1) := by
      rw [← hpow_NK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hmod_even : (2 * q) % 2 ^ (N - K) = 2 * (q % 2 ^ (N - K - 1)) := by
      rw [hpow_NK, Nat.mul_mod_mul_left]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (N - K)),
      Nat.mod_eq_of_lt (by omega : (2 * q) % 2 ^ (N - K) + 1 < 2 ^ (N - K))]
  have hu₂_neg : u₂ ⟨2 * q + 1, hq1⟩ = -u₂ ⟨2 * q, hq0⟩ := by
    dsimp only [u₂]
    rw [twoBranchMatrix_mulVec_secondary_apply, twoBranchMatrix_mulVec_secondary_apply]
    have hq_fin : (⟨(2 * q + 1) / 2 ^ (N - K), div_pow_sub_lt_pow (by omega) hq1⟩ : Fin (2 ^ K)) =
      ⟨(2 * q) / 2 ^ (N - K), div_pow_sub_lt_pow (by omega) hq0⟩ := Fin.ext hdiv_eq
    rw [hq_fin, hmod_eq, pow_succ]; ring
  rw [hu₁_eq, hu₂_neg]; ring

/-- Exact norm-squared expansion `‖B_{N-1, K}(α e₁ + β e₂ + γ z)‖² = F(α, β, x, y)`
(`\label{eq:bnk_norm}`, Table 1). -/
theorem twoBranchMatrix_mulVec_decomp_norm_sq {N K : ℕ} (hN : 1 ≤ N) (hK : K < N - 1)
    (x : Fin (2 ^ (N - 1)) → ℝ) (y : Fin (2 ^ K) → ℝ) (α β γ : ℝ) :
    ‖toLp 2 (twoBranchMatrix N K hN (le_of_lt hK) *ᵥ
      (α • twoBranchEmbedPrimary N hN x +
        β • twoBranchEmbedSecondary N K hN (le_of_lt hK) y +
        γ • twoBranchNodalUnitVec N K hN hK))‖ ^ 2 =
      twoBranchSphereForm
        ‖toLp 2 (standardTruncatedWH (N - 1) *ᵥ x)‖
        ‖toLp 2 (standardTruncatedWH K *ᵥ y)‖
        ((1 / 2 : ℝ) - (2 : ℝ) ^ ((K : ℤ) - (N : ℤ))).sqrt
        ((∑ i, x i) / ((2 : ℝ) ^ N).sqrt)
        ((∑ i, y i) / ((2 : ℝ) ^ N).sqrt) α β γ := by
  let B := twoBranchMatrix N K hN (le_of_lt hK)
  let u₁ := B *ᵥ twoBranchEmbedPrimary N hN x
  let u₂ := B *ᵥ twoBranchEmbedSecondary N K hN (le_of_lt hK) y
  let u₃ := B *ᵥ twoBranchNodalUnitVec N K hN hK
  let C := ((1 / 2 : ℝ) - (2 : ℝ) ^ ((K : ℤ) - (N : ℤ))).sqrt
  have hlin : B *ᵥ (α • twoBranchEmbedPrimary N hN x +
      β • twoBranchEmbedSecondary N K hN (le_of_lt hK) y +
      γ • twoBranchNodalUnitVec N K hN hK) = α • u₁ + β • u₂ + γ • u₃ := by
    dsimp only [u₁, u₂, u₃]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin, toLp2_norm_sq_eq, twoBranchSphereForm_def]
  have hu₁_sq : ∑ n : Fin (2 ^ N), u₁ n ^ 2 = ‖toLp 2 (standardTruncatedWH (N - 1) *ᵥ x)‖ ^ 2 := by
    rw [← toLp2_norm_sq_eq]; exact norm_sq_twoBranchMatrix_mulVec_primary hN (le_of_lt hK) x
  have hu₂_sq : ∑ n : Fin (2 ^ N), u₂ n ^ 2 = ‖toLp 2 (standardTruncatedWH K *ᵥ y)‖ ^ 2 := by
    rw [← toLp2_norm_sq_eq]; exact norm_sq_twoBranchMatrix_mulVec_secondary hN (le_of_lt hK) y
  have hu₃_apply : ∀ n : Fin (2 ^ N), u₃ n = if n.val = 0 then C else 0 :=
    twoBranchMatrix_mulVec_nodal_apply hN hK
  have hu₃_sq : ∑ n : Fin (2 ^ N), u₃ n ^ 2 = C ^ 2 := by
    have hsq : ∀ n : Fin (2 ^ N), u₃ n ^ 2 = u₃ n * (if n.val = 0 then C else 0) :=
      fun n ↦ by rw [sq, hu₃_apply]
    simp_rw [hsq, sum_fin_if_val_zero, hu₃_apply]
    change (if (⟨0, Nat.two_pow_pos N⟩ : Fin (2 ^ N)).val = 0 then C else 0) * C = C ^ 2
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), sq]
  have hu₁₂ : ∑ n : Fin (2 ^ N), u₁ n * u₂ n = 0 :=
    dotProduct_twoBranchMatrix_primary_secondary hN (le_of_lt hK) x y
  have hu₁₃ : ∑ n : Fin (2 ^ N), u₁ n * u₃ n = C * ((∑ i, x i) / ((2 : ℝ) ^ N).sqrt) := by
    simp_rw [hu₃_apply, sum_fin_if_val_zero]
    have hu₁0 : u₁ ⟨0, Nat.two_pow_pos N⟩ = (∑ i, x i) / ((2 : ℝ) ^ N).sqrt := by
      dsimp only [u₁, B]; rw [twoBranchMatrix_mulVec_primary_apply]
      have h0 : (⟨(⟨0, Nat.two_pow_pos N⟩ : Fin (2 ^ N)).val / 2,
          div_two_lt_pow_sub_one hN (Nat.two_pow_pos N)⟩ : Fin (2 ^ (N - 1))) =
        ⟨0, Nat.two_pow_pos (N - 1)⟩ := Fin.ext (Nat.zero_div _)
      rw [h0, standardTruncatedWH_mulVec_zero_row, ← mul_assoc, div_eq_mul_inv,
        mul_comm (∑ i, x i), Real.sqrt_inv, ← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 2; conv_rhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    rw [hu₁0, mul_comm]
  have hu₂₃ : ∑ n : Fin (2 ^ N), u₂ n * u₃ n = C * ((∑ i, y i) / ((2 : ℝ) ^ N).sqrt) := by
    simp_rw [hu₃_apply, sum_fin_if_val_zero]
    have hu₂0 : u₂ ⟨0, Nat.two_pow_pos N⟩ = (∑ i, y i) / ((2 : ℝ) ^ N).sqrt := by
      dsimp only [u₂, B]; rw [twoBranchMatrix_mulVec_secondary_apply]
      have h0 : (⟨(⟨0, Nat.two_pow_pos N⟩ : Fin (2 ^ N)).val / 2 ^ (N - K),
          div_pow_sub_lt_pow (by omega) (Nat.two_pow_pos N)⟩ : Fin (2 ^ K)) =
        ⟨0, Nat.two_pow_pos K⟩ := Fin.ext (Nat.zero_div _)
      rw [h0, standardTruncatedWH_mulVec_zero_row,
        show (⟨0, Nat.two_pow_pos N⟩ : Fin (2 ^ N)).val % 2 ^ (N - K) = 0 from Nat.zero_mod _,
        pow_zero, mul_one, ← mul_assoc, div_eq_mul_inv, mul_comm (∑ i, y i),
        Real.sqrt_inv, Real.sqrt_inv, ← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 2; conv_rhs => rw [show N = (N - K) + K by omega, pow_add]
    rw [hu₂0, mul_comm]
  have hcoord : ∀ n : Fin (2 ^ N), (α * u₁ n + β * u₂ n + γ * u₃ n) ^ 2 =
      α ^ 2 * u₁ n ^ 2 + β ^ 2 * u₂ n ^ 2 + γ ^ 2 * u₃ n ^ 2 +
        (2 * α * β) * (u₁ n * u₂ n) + (2 * α * γ) * (u₁ n * u₃ n) +
        (2 * β * γ) * (u₂ n * u₃ n) := fun _ ↦ by ring
  change ∑ n : Fin (2 ^ N), (α * u₁ n + β * u₂ n + γ * u₃ n) ^ 2 = _
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu₁_sq, hu₂_sq, hu₃_sq, hu₁₂, hu₁₃, hu₂₃]; ring

/-- `ℓ¹`-norm form of `twoBranchMatrix_mulVec_decomp_norm_sq` (Table 1) for entrywise
nonnegative vectors `x` and `y`. -/
theorem twoBranchMatrix_mulVec_decomp_norm_sq_l1 {N K : ℕ} (hN : 1 ≤ N) (hK : K < N - 1)
    {x : Fin (2 ^ (N - 1)) → ℝ} {y : Fin (2 ^ K) → ℝ}
    (hx_nonneg : ∀ i, 0 ≤ x i) (hy_nonneg : ∀ i, 0 ≤ y i) (α β γ : ℝ) :
    ‖toLp 2 (twoBranchMatrix N K hN (le_of_lt hK) *ᵥ
      (α • twoBranchEmbedPrimary N hN x +
        β • twoBranchEmbedSecondary N K hN (le_of_lt hK) y +
        γ • twoBranchNodalUnitVec N K hN hK))‖ ^ 2 =
      twoBranchSphereForm ‖toLp 2 (standardTruncatedWH (N - 1) *ᵥ x)‖
        ‖toLp 2 (standardTruncatedWH K *ᵥ y)‖
        ((1 / 2 : ℝ) - (2 : ℝ) ^ ((K : ℤ) - (N : ℤ))).sqrt
        ((∑ i, |x i|) / ((2 : ℝ) ^ N).sqrt) ((∑ i, |y i|) / ((2 : ℝ) ^ N).sqrt) α β γ := by
  simp_rw [fun i ↦ abs_of_nonneg (hx_nonneg i), fun i ↦ abs_of_nonneg (hy_nonneg i)]
  exact twoBranchMatrix_mulVec_decomp_norm_sq hN hK x y α β γ

/-- **Two-Branch Norm Conjecture (Conjecture 8)**: for all `1 ≤ N` and
`0 ≤ K ≤ N - 1`, `‖B_{N-1, K}‖ < ‖W_N^{opt}‖`. -/
def BnkOptConjecture : Prop := ∀ (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1),
  ‖twoBranchMatrix N K hN hK‖ < ‖standardTruncatedWH N‖

/-- Unfolding lemma for `BnkOptConjecture`. -/
theorem bnkOptConjecture_def : BnkOptConjecture ↔
    ∀ (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ N - 1),
      ‖twoBranchMatrix N K hN hK‖ < ‖standardTruncatedWH N‖ := by rw [BnkOptConjecture]

/-- Top-branch identity `‖B_{N-1, N-1}‖ = ‖W_{N-1}^{opt}‖` for `1 ≤ N`. -/
theorem opNorm_twoBranchMatrix_top_eq {N : ℕ} (hN : 1 ≤ N) :
    ‖twoBranchMatrix N (N - 1) hN (le_refl _)‖ = ‖standardTruncatedWH (N - 1)‖ := by
  let B := twoBranchMatrix N (N - 1) hN (le_refl _); let W := standardTruncatedWH (N - 1)
  have hpow_N := two_pow_eq_add_self hN; refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun u ↦ ?_
    let x : Fin (2 ^ (N - 1)) → ℝ := fun j ↦ u.ofLp ⟨j.val, by omega⟩
    let y : Fin (2 ^ (N - 1)) → ℝ := fun j ↦ u.ofLp ⟨2 ^ (N - 1) + j.val, by omega⟩
    have hsplit_u : u.ofLp =
        twoBranchEmbedPrimary N hN x + twoBranchEmbedSecondary N (N - 1) hN (le_refl _) y := by
      funext j
      simp only [Pi.add_apply, twoBranchEmbedPrimary_apply, twoBranchEmbedSecondary_apply, x, y]
      split_ifs with h1 h2
      · omega
      · exact (add_zero _).symm
      · rw [zero_add]; exact congrArg u.ofLp (Fin.ext (by dsimp only; omega))
      · omega
    have hBu_row : ∀ (q : Fin (2 ^ (N - 1))) (b : Fin 2),
        (B *ᵥ u.ofLp) ⟨2 * q.val + b.val, by have := q.isLt; have := b.isLt; omega⟩ =
          if b.val = 0 then (Real.sqrt 2)⁻¹ * (W *ᵥ (x + y)) q
          else (Real.sqrt 2)⁻¹ * (W *ᵥ (x - y)) q := fun q b ↦ by
      have hpow1 : 2 ^ (N - (N - 1)) = 2 := by rw [show N - (N - 1) = 1 by omega, pow_one]
      have hscale1 : ((2 : ℝ) ^ (N - (N - 1)))⁻¹.sqrt = (Real.sqrt 2)⁻¹ := by
        rw [show N - (N - 1) = 1 by omega, pow_one, Real.sqrt_inv]
      rw [hsplit_u, Matrix.mulVec_add, Pi.add_apply, twoBranchMatrix_mulVec_primary_apply,
        twoBranchMatrix_mulVec_secondary_apply, hscale1]
      have hqb : 2 * q.val + b.val < 2 ^ N := by have := q.isLt; have := b.isLt; omega
      have hdiv2 : (⟨(2 * q.val + b.val) / 2, div_two_lt_pow_sub_one hN hqb⟩ :
          Fin (2 ^ (N - 1))) = q := Fin.ext (by dsimp only; have := b.isLt; omega)
      have hdiv_pow1 : (⟨(2 * q.val + b.val) / 2 ^ (N - (N - 1)),
          div_pow_sub_lt_pow (by omega) hqb⟩ : Fin (2 ^ (N - 1))) = q :=
        Fin.ext (by dsimp only; rw [hpow1]; have := b.isLt; omega)
      rw [hdiv2, hdiv_pow1, hpow1, Matrix.mulVec_add, Matrix.mulVec_sub]
      fin_cases b <;> simp <;> ring
    have hnorm_sq : ‖toLp 2 (B *ᵥ u.ofLp)‖ ^ 2 ≤ (‖W‖ * ‖u‖) ^ 2 := by
      rw [toLp2_norm_sq_eq, sum_fin_eq_range (2 ^ N)]; conv_lhs => arg 1; rw [hpow_N, ← two_mul]
      rw [sum_range_two_mul, ← Fin.sum_univ_eq_sum_range _ (2 ^ (N - 1))]
      have hpair : ∑ q : Fin (2 ^ (N - 1)),
          ((if h0 : 2 * q.val < 2 ^ N then (B *ᵥ u.ofLp) ⟨2 * q.val, h0⟩ ^ 2 else 0) +
           (if h1 : 2 * q.val + 1 < 2 ^ N then (B *ᵥ u.ofLp) ⟨2 * q.val + 1, h1⟩ ^ 2 else 0)) =
          (1 / 2) * (‖toLp 2 (W *ᵥ (x + y))‖ ^ 2 + ‖toLp 2 (W *ᵥ (x - y))‖ ^ 2) := by
        rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq := q.isLt; have hq0 : 2 * q.val < 2 ^ N := by omega
        have hq1 : 2 * q.val + 1 < 2 ^ N := by omega
        have h0 := hBu_row q 0; have h1 := hBu_row q 1
        simp only [hq0, hq1, ↓reduceDIte, Fin.val_zero, add_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero] at h0 h1 ⊢
        rw [h0, h1]
        calc ((Real.sqrt 2)⁻¹ * (W *ᵥ (x + y)) q) ^ 2 + ((Real.sqrt 2)⁻¹ * (W *ᵥ (x - y)) q) ^ 2
            = ((Real.sqrt 2)⁻¹) ^ 2 * ((W *ᵥ (x + y)) q ^ 2 + (W *ᵥ (x - y)) q ^ 2) := by ring
          _ = 1 / 2 * ((W *ᵥ (x + y)) q ^ 2 + (W *ᵥ (x - y)) q ^ 2) := by rw [sq_sqrt_two_inv]
      have hb1 := opNorm_mulVec_sq_le W (x + y); have hb2 := opNorm_mulVec_sq_le W (x - y)
      have hpar : ‖toLp 2 (x + y)‖ ^ 2 + ‖toLp 2 (x - y)‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
        let u' : Fin (2 ^ (N - 1) + 2 ^ (N - 1)) → ℝ := fun k ↦ u.ofLp ⟨k.val, by omega⟩
        have hu_norm_sq : ‖u‖ ^ 2 = ∑ k : Fin (2 ^ (N - 1) + 2 ^ (N - 1)), u' k ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
          exact Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [toLp2_norm_sq_eq, toLp2_norm_sq_eq, hu_norm_sq, Fin.sum_univ_add,
          ← Finset.sum_add_distrib]
        have hadd_sub : ∑ q : Fin (2 ^ (N - 1)), ((x + y) q ^ 2 + (x - y) q ^ 2) =
            2 * (∑ q : Fin (2 ^ (N - 1)), x q ^ 2 + ∑ q : Fin (2 ^ (N - 1)), y q ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [hadd_sub]; rfl
      rw [hpair]; nlinarith [sq_nonneg ‖W‖]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hnorm_sq
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    have hnorm_Bx : ‖toLp 2 (B *ᵥ twoBranchEmbedPrimary N hN x.ofLp)‖ = ‖toLp 2 (W *ᵥ x.ofLp)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (norm_sq_twoBranchMatrix_mulVec_primary hN (le_refl _) x.ofLp)
    change ‖toLp 2 (W *ᵥ x.ofLp)‖ ≤ ‖B‖ * ‖x‖
    rw [← hnorm_Bx, ← norm_twoBranchEmbedPrimary N hN x.ofLp]
    exact B.l2_opNorm_mulVec (toLp 2 (twoBranchEmbedPrimary N hN x.ofLp))

/-- Strict top-branch inequality `‖B_{N-1, N-1}‖ < ‖W_N^{opt}‖` for all `1 ≤ N`. -/
theorem opNorm_twoBranchMatrix_top_lt {N : ℕ} (hN : 1 ≤ N) :
    ‖twoBranchMatrix N (N - 1) hN (le_refl _)‖ < ‖standardTruncatedWH N‖ := by
  rw [opNorm_twoBranchMatrix_top_eq hN]; exact opNorm_standardTruncatedWH_strictMono (by omega)

/-- Exact identity `B_{0, 0} = WH_1` for `(N, K) = (1, 0)`. -/
theorem twoBranchMatrix_one_zero_eq_walshHadamard :
    twoBranchMatrix 1 0 (le_refl 1) (le_refl 0) = walshHadamard 1 := by
  ext n j; rw [twoBranchMatrix_apply, walshHadamard_one_apply]
  have he0 : twoBranchExp 1 0 (le_refl 1) (le_refl 0) 0 = 1 := by
    rw [Fin.ext_iff, twoBranchExp_of_lt (hj1 := by decide),
      show (⟨(0 : Fin (2 ^ 1)).val, by decide⟩ : Fin (2 ^ 0)) = 0 from rfl,
      standardTruncatedExp_zero]; rfl
  have he1 : twoBranchExp 1 0 (le_refl 1) (le_refl 0) 1 = 1 := by
    rw [Fin.ext_iff, twoBranchExp_of_mem_secondary (hj1 := by decide) (hj2 := by decide),
      show (⟨(1 : Fin (2 ^ 1)).val - 2 ^ (1 - 1), by omega⟩ : Fin (2 ^ 0)) =
        0 from rfl, standardTruncatedExp_zero]; rfl
  fin_cases n <;> fin_cases j <;> simp [he0, he1]

/-- Exact operator norm `‖B_{0, 0}‖ = 1` for `(N, K) = (1, 0)`. -/
theorem opNorm_twoBranchMatrix_one_zero : ‖twoBranchMatrix 1 0 (le_refl 1) (le_refl 0)‖ = 1 := by
  rw [twoBranchMatrix_one_zero_eq_walshHadamard, opNorm_walshHadamard]

/-- Strict inequality `‖B_{0, 0}‖ < ‖W_1^{opt}‖` for `(N, K) = (1, 0)`. -/
theorem opNorm_twoBranchMatrix_one_zero_lt :
    ‖twoBranchMatrix 1 0 (le_refl 1) (le_refl 0)‖ < ‖standardTruncatedWH 1‖ :=
  opNorm_twoBranchMatrix_top_lt (le_refl 1)

/-- Explicit exponent vector of the `(N, K) = (3, 0)` two-branch matrix `B_{2, 0}`:
`![3, 2, 1, 1, 3, 0, 0, 0]`. -/
theorem twoBranchExp_three_zero :
    twoBranchExp 3 0 (by omega) (by omega) = ![3, 2, 1, 1, 3, 0, 0, 0] := by
  funext j; apply Fin.ext
  have he2_0 : (standardTruncatedExp 2 ⟨0, by omega⟩).val = 2 := by
    rw [show (⟨0, by omega⟩ : Fin (2 ^ 2)) = 0 from rfl,
      standardTruncatedExp_zero]
  have he2_1 : (standardTruncatedExp 2 ⟨1, by omega⟩).val = 1 := by
    rw [show (⟨1, by omega⟩ : Fin (2 ^ 2)) = ⟨1, by omega⟩ from rfl,
      standardTruncatedExp_one (N := 2) (by omega)]
  have he2_2 : (standardTruncatedExp 2 ⟨2, by omega⟩).val = 0 :=
    standardTruncatedExp_of_pow_le (N := 2) (k := 1) (j := ⟨2, by omega⟩)
      (by norm_num) (by norm_num)
  have he2_3 : (standardTruncatedExp 2 ⟨3, by omega⟩).val = 0 :=
    standardTruncatedExp_of_pow_le (N := 2) (k := 1) (j := ⟨3, by omega⟩)
      (by norm_num) (by norm_num)
  have hfin1 : ∀ a : Fin (0 + 1), a.val = 0 := fun a ↦ Nat.lt_one_iff.mp a.isLt
  fin_cases j
  · rw [twoBranchExp_of_lt (hj1 := by decide), he2_0]; rfl
  · rw [twoBranchExp_of_lt (hj1 := by decide), he2_1]; rfl
  · rw [twoBranchExp_of_lt (hj1 := by decide), he2_2]; rfl
  · rw [twoBranchExp_of_lt (hj1 := by decide), he2_3]; rfl
  · rw [twoBranchExp_of_mem_secondary (hj1 := by decide) (hj2 := by decide), hfin1]; rfl
  · rw [twoBranchExp_of_ge (hj2 := by decide)]; rfl
  · rw [twoBranchExp_of_ge (hj2 := by decide)]; rfl
  · rw [twoBranchExp_of_ge (hj2 := by decide)]; rfl

/-- The `(N, K) = (3, 0)` two-branch matrix `B_{2, 0}` satisfies all hypotheses of
`oneNodeReduction_at_zero_of_oneNodeConjecture`: a unique nodal level at `0` and complete
branches above the node. -/
theorem oneNodeReduction_at_zero_twoBranchExp_three_zero :
    let r := twoBranchExp 3 0 (by omega) (by omega)
    HasNodeAtLevel 3 r 0 ∧
    (∀ L', HasNodeAtLevel 3 r L' → L' = 0) ∧
    IsCompleteAboveNodeOn 3 r Finset.univ 0 := by
  intro r
  have hr : r = ![3, 2, 1, 1, 3, 0, 0, 0] := twoBranchExp_three_zero
  rw [hr]
  exact oneNodeReduction_at_zero_nonvacuous

end Papers.arxiv_2602_17627

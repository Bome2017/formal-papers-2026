module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11009.TopologyCoarseEmbedding

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Weighted Backward-Shift Preimage Density in $\ell^1(\mathbb{N}, \mathbb{C})$

This module proves the key approximation lemma `dense_weighted_exp_preimage` used in
`arXiv:2602.11009v1` (Section 3, `thm:topology_sensitive`) to show that the weighted backward
shift semigroup `exp((2 * t) • lpOneBackwardShift) ∘ evenWeightCLM` hits every nonempty open
set in `Lp1C` from a dense set of initial data.

1. **Backward-shift exponential formulas**: computes the coordinate action of powers and
   exponentials of `Dynamics.lpOneBackwardShift` (`lpOneBackwardShift_pow_coord`,
   `exp_lpOneBackwardShift_apply`, `exp_lpOneBackwardShift_single_eq_sum`).
2. **Diagonally dominant inversion and scaling bounds**: establishes `exists_solve_diag_dom`
   via Neumann series and constructs rapidly growing indices `Km` and weights `rm` making the
   finite-dimensional target system diagonally dominant (`exists_scale_seq_diag_dom`).
3. **Dense preimage approximation**: proves `dense_weighted_exp_preimage` by combining finite
   truncations, diagonally dominant preimage solving, and tail decay estimates.

## Main declarations

- `Papers.arxiv_2602_11009.lpOneBackwardShift_pow_coord`,
  `Papers.arxiv_2602_11009.exp_lpOneBackwardShift_apply`,
  `Papers.arxiv_2602_11009.exp_lpOneBackwardShift_single_eq_sum`: coordinate and basis-vector
  formulas for `exp(z • lpOneBackwardShift)`.
- `Papers.arxiv_2602_11009.factorial_add_le`,
  `Papers.arxiv_2602_11009.exists_solve_diag_dom`,
  `Papers.arxiv_2602_11009.nat_factorial_le_two_pow_sq`,
  `Papers.arxiv_2602_11009.exp_single_head_coeff`,
  `Papers.arxiv_2602_11009.exp_single_tail_coeff`,
  `Papers.arxiv_2602_11009.norm_tail_single_sum_le`,
  `Papers.arxiv_2602_11009.exists_scale_seq_diag_dom`: Neumann-series solver and factorial/tail
  estimates.
- `Papers.arxiv_2602_11009.dense_weighted_exp_preimage`: density of `{c | ∃ t ≥ 0, ... ∈ V}`
  for any nonempty open set `V ⊆ Lp1C`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 3 (`sec:topology_dependence`, `thm:topology_sensitive`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_11009

/-- Coordinate action of the `j`-th power of `Dynamics.lpOneBackwardShift`. -/
theorem lpOneBackwardShift_pow_coord (j : ℕ) (u : Lp1C) (s : ℕ) :
    ((Dynamics.lpOneBackwardShift ^ j) u) s = u (s + j) := by
  induction j generalizing u with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (Dynamics.lpOneBackwardShift u),
      Dynamics.lpOneBackwardShift_apply, Nat.add_assoc]

/-- Coordinate series expansion for `NormedSpace.exp (z • Dynamics.lpOneBackwardShift) u`. -/
theorem exp_lpOneBackwardShift_apply (z : ℂ) (u : Lp1C) (s : ℕ) :
    (NormedSpace.exp (z • Dynamics.lpOneBackwardShift) u) s =
      ∑' j : ℕ, (z ^ j / (j.factorial : ℂ)) * u (s + j) := by
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (z • Dynamics.lpOneBackwardShift)).map
    (ContinuousLinearMap.apply ℂ Lp1C u)
    (ContinuousLinearMap.apply ℂ Lp1C u).continuous).map (lpEvalCLM s) (lpEvalCLM s).continuous
  have h1_eq := h1.tsum_eq
  simp only [ContinuousLinearMap.apply_apply, lpEvalCLM_apply] at h1_eq
  rw [← h1_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, lpEvalCLM_apply, smul_apply]
  rw [clm_smul_pow_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
    lpOneBackwardShift_pow_coord, smul_eq_mul, smul_eq_mul]
  ring

/-- Finite sum expansion of `NormedSpace.exp (z • Dynamics.lpOneBackwardShift)` evaluated on the
`K`-th standard basis vector `lp.single 1 K 1`. -/
theorem exp_lpOneBackwardShift_single_eq_sum (z : ℂ) (K : ℕ) :
    NormedSpace.exp (z • Dynamics.lpOneBackwardShift) (lp.single 1 K (1 : ℂ)) =
      ∑ s ∈ Finset.range (K + 1),
        (z ^ (K - s) / ((K - s).factorial : ℂ)) • lp.single 1 s (1 : ℂ) := by
  ext n
  rw [exp_lpOneBackwardShift_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n ≤ K
  · rw [tsum_eq_single (K - n)]
    · have hmem : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single n]
      · simp [show n + (K - n) = K by omega]
      · intro s _ hsn
        simp [lp.single_apply, hsn.symm]
      · intro hn'; exact absurd hmem hn'
    · intro j hj
      have hne : K ≠ n + j := by omega
      simp [lp.single_apply, hne]
  · have h0 : ∀ j : ℕ,
        (z ^ j / (j.factorial : ℂ)) * lp.single (E := fun _ : ℕ ↦ ℂ) 1 K (1 : ℂ) (n + j) = 0 :=
      fun j ↦ by
        have hne : n + j ≠ K := by omega
        rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 K (1 : ℂ) hne, mul_zero]
    simp_rw [h0, tsum_zero]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : n ≠ s := by have := Finset.mem_range.mp hs; omega
    rw [lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 s (1 : ℂ) hne, smul_zero]

/-- Elementary factorial upper bound `(a + d)! ≤ (a + d) ^ d * a!`. -/
theorem factorial_add_le (a d : ℕ) :
    (a + d).factorial ≤ (a + d) ^ d * a.factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Nat.factorial_succ]
    calc (a + d + 1) * (a + d).factorial
        ≤ (a + d + 1) * ((a + d) ^ d * a.factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + d + 1) * ((a + d + 1) ^ d * a.factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d))
      _ = (a + d + 1) ^ (d + 1) * a.factorial := by rw [pow_succ']; ring

/-- Neumann-series inversion of a diagonally dominant `n × n` complex matrix `P` with unit
diagonal and off-diagonal entries bounded by `1 / (2 * n)`. -/
theorem exists_solve_diag_dom {n : ℕ} (P : Fin n → Fin n → ℂ)
    (hdiag : ∀ i : Fin n, P i i = 1)
    (hoff : ∀ i j : Fin n, i ≠ j → ‖P i j‖ ≤ 1 / (2 * (n : ℝ)))
    (w : Fin n → ℂ) :
    ∃ z : Fin n → ℂ, (∀ i : Fin n, ∑ j : Fin n, P i j * z j = w i) ∧ ‖z‖ ≤ 2 * ‖w‖ := by
  let N : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun z i ↦ ∑ j : Fin n, (if i = j then (0 : ℂ) else -P i j) * z j
        map_add' := fun z₁ z₂ ↦ by
          ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
      (1 / 2) fun z ↦ by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rcases eq_or_ne n 0 with rfl | hn0
        · exact Fin.elim0 i
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          calc ‖∑ j : Fin n, (if i = j then (0 : ℂ) else -P i j) * z j‖
              ≤ ∑ j : Fin n, ‖(if i = j then (0 : ℂ) else -P i j) * z j‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin n, (1 / (2 * (n : ℝ))) * ‖z‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_mul]
                by_cases hij : i = j
                · simp only [hij, ↓reduceIte, norm_zero, zero_mul]; positivity
                · simp only [hij, ↓reduceIte, norm_neg]
                  exact mul_le_mul (hoff i j hij) (norm_le_pi_norm z j) (norm_nonneg _)
                    (by positivity)
            _ = 1 / 2 * ‖z‖ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hn_pos.ne']
  have hN_le : ‖N‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hterm : ∀ k : ℕ, ‖(N ^ k) w‖ ≤ ‖w‖ * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖N ((N ^ k) w)‖ ≤ ‖N‖ * ‖(N ^ k) w‖ := N.le_opNorm _
        _ ≤ (1 / 2 : ℝ) * (‖w‖ * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul hN_le ih (norm_nonneg _) (by positivity)
        _ = ‖w‖ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
  have hgeom : HasSum (fun k : ℕ ↦ ‖w‖ * (1 / 2 : ℝ) ^ k) (2 * ‖w‖) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_left ‖w‖ using 1
    norm_num; ring
  have hsum_norm : Summable fun k : ℕ ↦ ‖(N ^ k) w‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom.summable
  have hsum : Summable fun k : ℕ ↦ (N ^ k) w := Summable.of_norm hsum_norm
  let z : Fin n → ℂ := ∑' k : ℕ, (N ^ k) w
  have hz_norm : ‖z‖ ≤ 2 * ‖w‖ :=
    (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm hgeom.summable).trans_eq hgeom.tsum_eq)
  have hz_eq : z = w + N z := by
    have hNz : N z = ∑' k : ℕ, (N ^ (k + 1)) w := by
      dsimp only [z]
      rw [N.map_tsum hsum]
      exact tsum_congr fun k ↦ by rw [pow_succ', mul_apply_eq_comp]
    have hsplit := hsum.tsum_eq_zero_add
    simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hsplit
    change ∑' k : ℕ, (N ^ k) w = _
    rw [hsplit, hNz]
  refine ⟨z, fun i ↦ ?_, hz_norm⟩
  have hi : z i - (N z) i = w i := by
    have h := congrFun hz_eq i
    simp only [Pi.add_apply] at h
    exact sub_eq_of_eq_add h
  rw [← hi]
  change ∑ j : Fin n, P i j * z j =
    z i - ∑ j : Fin n, (if i = j then (0 : ℂ) else -P i j) * z j
  have hsplit_sum : ∑ j : Fin n, P i j * z j =
      P i i * z i + ∑ j : Fin n, (if i = j then (0 : ℂ) else P i j) * z j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hij]
  rw [hsplit_sum, hdiag i, one_mul]
  have hneg_sum : ∑ j : Fin n, (if i = j then (0 : ℂ) else -P i j) * z j =
      -∑ j : Fin n, (if i = j then (0 : ℂ) else P i j) * z j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hneg_sum, sub_neg_eq_add]

/-- Quadratic exponential upper bound `n! ≤ 2 ^ (n ^ 2)`. -/
theorem nat_factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    calc (m + 1) * m.factorial
        ≤ 2 ^ (m + 1) * 2 ^ (m ^ 2) := Nat.mul_le_mul Nat.lt_two_pow_self.le ih
      _ = 2 ^ (m + 1 + m ^ 2) := (pow_add 2 (m + 1) (m ^ 2)).symm
      _ ≤ 2 ^ ((m + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Algebraic rewrite for the head coordinates (`s ≤ M`) of the shifted basis exponential. -/
theorem exp_single_head_coeff {z : ℂ} (hz : z ≠ 0) {K m s : ℕ}
    (hm : m ≤ K) (hs : s ≤ K) :
    ((K - m).factorial : ℂ) / z ^ (K - m) * (z ^ (K - s) / ((K - s).factorial : ℂ)) =
      (((K - m).factorial : ℂ) / ((K - s).factorial : ℂ)) * z ^ m / z ^ s := by
  have hp1 : z ^ (K - m) * z ^ m = z ^ K := by rw [← pow_add, Nat.sub_add_cancel hm]
  have hp2 : z ^ (K - s) * z ^ s = z ^ K := by rw [← pow_add, Nat.sub_add_cancel hs]
  have h1 : z ^ (K - m) ≠ 0 := pow_ne_zero _ hz
  have h2 : z ^ s ≠ 0 := pow_ne_zero _ hz
  have h3 : ((K - s).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_div,
    div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h3 h2)]
  calc ((K - m).factorial : ℂ) * z ^ (K - s) * ((K - s).factorial * z ^ s)
      = ((K - m).factorial : ℂ) * (K - s).factorial * (z ^ (K - s) * z ^ s) := by ring
    _ = ((K - m).factorial : ℂ) * (K - s).factorial * (z ^ (K - m) * z ^ m) := by rw [hp2, hp1]
    _ = ((K - m).factorial : ℂ) * z ^ m * (z ^ (K - m) * (K - s).factorial) := by ring

/-- Algebraic rewrite for the tail coordinates (`M < s ≤ K`) of the shifted basis exponential. -/
theorem exp_single_tail_coeff {z : ℂ} (hz : z ≠ 0) {K m s : ℕ}
    (hms : m ≤ s) (hs : s ≤ K) :
    ((K - m).factorial : ℂ) / z ^ (K - m) * (z ^ (K - s) / ((K - s).factorial : ℂ)) =
      (((K - m).factorial : ℂ) / ((K - s).factorial : ℂ)) / z ^ (s - m) := by
  have hp : z ^ (K - s) * z ^ (s - m) = z ^ (K - m) := by
    rw [← pow_add, show K - s + (s - m) = K - m by omega]
  have h1 : z ^ (K - m) ≠ 0 := pow_ne_zero _ hz
  have h2 : z ^ (s - m) ≠ 0 := pow_ne_zero _ hz
  have h3 : ((K - s).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_div, div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h3 h2)]
  calc ((K - m).factorial : ℂ) * z ^ (K - s) * ((K - s).factorial * z ^ (s - m))
      = ((K - m).factorial : ℂ) * (K - s).factorial * (z ^ (K - s) * z ^ (s - m)) := by ring
    _ = ((K - m).factorial : ℂ) * (z ^ (K - m) * (K - s).factorial) := by rw [hp]; ring

/-- $\ell^1$-norm bound on the tail sum (`s ∈ [M + 1, K]`) of the shifted basis exponential. -/
theorem norm_tail_single_sum_le {t : ℝ} (h2t : 2 ≤ 2 * t) {M KM K m : ℕ}
    (hm : m ≤ M) (hKM : K ≤ KM) :
    ‖∑ s ∈ Finset.Ico (M + 1) (K + 1),
        ((((K - m).factorial : ℂ) / ((K - s).factorial : ℂ)) /
          ((2 * t : ℝ) : ℂ) ^ (s - m)) • (lp.single 1 s (1 : ℂ) : Lp1C)‖ ≤
      (KM : ℝ) * (((K - m).factorial : ℝ) / ((2 * t) ^ (M - m) * (2 * t))) := by
  have h2t_pos : 0 < 2 * t := by linarith
  calc ‖∑ s ∈ Finset.Ico (M + 1) (K + 1),
          ((((K - m).factorial : ℂ) / ((K - s).factorial : ℂ)) /
            ((2 * t : ℝ) : ℂ) ^ (s - m)) • (lp.single 1 s (1 : ℂ) : Lp1C)‖
      ≤ ∑ s ∈ Finset.Ico (M + 1) (K + 1),
          ‖((((K - m).factorial : ℂ) / ((K - s).factorial : ℂ)) /
            ((2 * t : ℝ) : ℂ) ^ (s - m)) • (lp.single 1 s (1 : ℂ) : Lp1C)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.Ico (M + 1) (K + 1),
          ((K - m).factorial : ℝ) / ((2 * t) ^ (M - m) * (2 * t)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_mem := Finset.mem_Ico.mp hs
        rw [norm_smul, lp.norm_single zero_lt_one, norm_one, mul_one, norm_div, norm_div,
          Complex.norm_natCast, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg h2t_pos.le]
        have hpow_ge : (2 * t) ^ (M - m) * (2 * t) ≤ (2 * t) ^ (s - m) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ (by linarith) (by omega)
        exact (div_le_div_of_nonneg_right
          (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _)))
          (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge)
    _ ≤ (KM : ℝ) * (((K - m).factorial : ℝ) / ((2 * t) ^ (M - m) * (2 * t))) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        gcongr
        omega

/-- Construction of rapidly separated indices `Km` and scale factors `rm` ensuring off-diagonal
dominance `‖P s m‖ ≤ 1 / (2 * (M + 1))` for all `s ≠ m`. -/
theorem exists_scale_seq_diag_dom (M K : ℕ) (hK : 6 * M + 6 ≤ K) :
    ∃ (Km : Fin (M + 1) → ℕ) (rm : Fin (M + 1) → ℝ) (KM : ℕ) (rM : ℝ),
      K ≤ KM ∧ rM ≤ (KM : ℝ) ∧
      (∀ m : Fin (M + 1), K ≤ Km m ∧ Km m ≤ KM ∧ 1 ≤ rm m ∧ rm m ≤ rM) ∧
      (∀ s m : Fin (M + 1), s ≠ m →
        ‖(((Km m - m.val).factorial : ℂ) / ((Km m - s.val).factorial : ℂ)) *
          ((rm m : ℂ) / (rm s : ℂ))‖ ≤ 1 / (2 * ((M + 1 : ℕ) : ℝ))) := by
  have hK1 : 1 ≤ K := by omega
  let b : ℕ := 2 * M + 4
  let Km : Fin (M + 1) → ℕ := fun m ↦ K ^ (b ^ m.val)
  let rm : Fin (M + 1) → ℝ := fun m ↦ ((K ^ (b ^ m.val / 2) : ℕ) : ℝ)
  let KM : ℕ := K ^ (b ^ M)
  let rM : ℝ := ((K ^ (b ^ M / 2) : ℕ) : ℝ)
  have hKm_ge : ∀ m : Fin (M + 1), K ≤ Km m := fun m ↦
    (pow_one K).symm.trans_le (Nat.pow_le_pow_right hK1 (Nat.one_le_pow m.val b (by omega)))
  have hKm_le : ∀ m : Fin (M + 1), Km m ≤ KM := fun m ↦
    Nat.pow_le_pow_right hK1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ m.isLt))
  have hrm_pos : ∀ m : Fin (M + 1), 1 ≤ rm m := fun m ↦ by
    dsimp only [rm]; exact_mod_cast Nat.one_le_pow (b ^ m.val / 2) K hK1
  have hrm_le : ∀ m : Fin (M + 1), rm m ≤ rM := fun m ↦ by
    dsimp only [rm, rM]
    exact_mod_cast Nat.pow_le_pow_right hK1
      (Nat.div_le_div_right (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ m.isLt)))
  have hrM_le_KM : rM ≤ (KM : ℝ) := by
    dsimp only [rM, KM]; exact_mod_cast Nat.pow_le_pow_right hK1 (Nat.div_le_self _ 2)
  refine ⟨Km, rm, KM, rM, hKm_ge ⟨M, Nat.lt_succ_self M⟩, hrM_le_KM,
    fun m ↦ ⟨hKm_ge m, hKm_le m, hrm_pos m, hrm_le m⟩, fun s m hsm ↦ ?_⟩
  have hKm_2M : 2 * M + 2 ≤ Km m := by have := hKm_ge m; omega
  rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (hrm_pos m)),
    Real.norm_of_nonneg (zero_le_one.trans (hrm_pos s))]
  have hle_two : (((Km m - m.val).factorial : ℝ) / ((Km m - s.val).factorial : ℝ)) *
      (rm m / rm s) ≤ 2 / (K : ℝ) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsm) with hlt | hgt
    · have hb_even : 2 * (b ^ m.val / 2) = b ^ m.val := by
        refine Nat.mul_div_cancel' ?_
        rw [show m.val = (m.val - 1) + 1 by omega, pow_succ',
          show b = 2 * (M + 2) by omega, mul_assoc]
        exact dvd_mul_right 2 _
      have hKm_sq : (Km m : ℝ) = rm m * rm m := by
        dsimp only [Km, rm]; norm_cast; rw [← pow_add, ← two_mul, hb_even]
      have hrm_ge_K : (K : ℝ) ≤ rm m := by
        have hexp1 : 1 ≤ b ^ m.val / 2 := by
          have : b ≤ b ^ m.val := le_self_pow₀ (by omega) (by omega)
          omega
        dsimp only [rm]
        exact_mod_cast (pow_one K).symm.trans_le (Nat.pow_le_pow_right hK1 hexp1)
      have hfac_le : ((Km m - m.val).factorial : ℝ) / ((Km m - s.val).factorial : ℝ) ≤
          2 / (Km m : ℝ) := by
        have hmono : (Km m - m.val + 1) * (Km m - m.val).factorial ≤
            (Km m - s.val).factorial := by
          rw [← Nat.factorial_succ]; exact Nat.factorial_le (by have := m.isLt; omega)
        have hmonoR : ((Km m - m.val + 1 : ℕ) : ℝ) * ((Km m - m.val).factorial : ℝ) ≤
            ((Km m - s.val).factorial : ℝ) := by exact_mod_cast hmono
        have h2K : (Km m : ℝ) ≤ 2 * ((Km m - m.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show Km m ≤ 2 * (Km m - m.val + 1) by have := m.isLt; omega)
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Km m - m.val).factorial]
      calc (((Km m - m.val).factorial : ℝ) / ((Km m - s.val).factorial : ℝ)) * (rm m / rm s)
          ≤ (2 / (Km m : ℝ)) * rm m :=
            mul_le_mul hfac_le (div_le_self (by linarith [hrm_pos m]) (hrm_pos s))
              (by positivity) (by positivity)
        _ = 2 / rm m := by
            rw [hKm_sq]; have hne : rm m ≠ 0 := by linarith [hrm_pos m]
            field_simp [hne]
        _ ≤ 2 / (K : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hrm_ge_K
    · have hd_le : s.val - m.val ≤ M := by have := s.isLt; omega
      have hfac_upR : ((Km m - m.val).factorial : ℝ) / ((Km m - s.val).factorial : ℝ) ≤
          (Km m : ℝ) ^ M := by
        have h1 := factorial_add_le (Km m - s.val) (s.val - m.val)
        rw [show Km m - s.val + (s.val - m.val) = Km m - m.val by have := s.isLt; omega] at h1
        have h2 := h1.trans (Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
            (Nat.pow_le_pow_right (by omega) hd_le)))
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        exact_mod_cast h2
      have hexp_dom : (Km m : ℝ) ^ M * rm m * (K : ℝ) ≤ rm s := by
        have hexp_nat : M * b ^ m.val + b ^ m.val / 2 + 1 ≤ b ^ s.val / 2 := by
          have hbm : 1 ≤ b ^ m.val := Nat.one_le_pow m.val b (by omega)
          have hbs : b ^ (m.val + 1) ≤ b ^ s.val := Nat.pow_le_pow_right (by omega) hgt
          have hdiv1 : M * b ^ m.val + 2 * b ^ m.val = b ^ (m.val + 1) / 2 := by
            calc M * b ^ m.val + 2 * b ^ m.val = (M + 2) * b ^ m.val := by ring
              _ = b ^ (m.val + 1) / 2 := by
                  rw [pow_succ', show b = 2 * (M + 2) by omega, mul_assoc,
                    Nat.mul_div_cancel_left _ (by norm_num)]
          have hdiv2 : b ^ (m.val + 1) / 2 ≤ b ^ s.val / 2 := Nat.div_le_div_right hbs
          omega
        have hpow_nat : (K ^ (b ^ m.val)) ^ M * K ^ (b ^ m.val / 2) * K ≤
            K ^ (b ^ s.val / 2) := by
          rw [← pow_mul, mul_comm (b ^ m.val) M, ← pow_add, ← pow_succ]
          exact Nat.pow_le_pow_right hK1 hexp_nat
        dsimp only [Km, rm]; exact_mod_cast hpow_nat
      calc (((Km m - m.val).factorial : ℝ) / ((Km m - s.val).factorial : ℝ)) * (rm m / rm s)
          ≤ (Km m : ℝ) ^ M * (rm m / rm s) :=
            mul_le_mul_of_nonneg_right hfac_upR (by positivity)
        _ ≤ 1 / (K : ℝ) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hrm_pos s]) (by positivity)]
            linarith
        _ ≤ 2 / (K : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine hle_two.trans ?_
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < K) (by positivity)]
  have h4R : (4 : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show 4 * (M + 1) ≤ K by omega)
  linarith

/-- For every nonempty open subset `V ⊆ Lp1C`, the set of initial sequences `c : Lp1C` whose
weighted forward trajectory under `exp((2 * t) • lpOneBackwardShift) ∘ evenWeightCLM` hits `V`
at some `t ≥ 0` is dense in `Lp1C`. -/
theorem dense_weighted_exp_preimage {V : Set Lp1C} (hV_open : IsOpen V)
    (hV_ne : V.Nonempty) :
    Dense {c : Lp1C | ∃ t : ℝ, 0 ≤ t ∧
      (NormedSpace.exp (((2 * t : ℝ) : ℂ) • Dynamics.lpOneBackwardShift))
        (evenWeightCLM c) ∈ V} := by
  let B := Dynamics.lpOneBackwardShift
  rw [Metric.dense_iff]
  intro c₀ ε hε
  obtain ⟨y₀, hy₀V⟩ := hV_ne
  obtain ⟨δ₀, hδ₀, hballV⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀V
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    ((lp.hasSum_single ENNReal.one_ne_top c₀).tendsto_sum_nat) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    ((lp.hasSum_single ENNReal.one_ne_top y₀).tendsto_sum_nat) δ hδ
  let M : ℕ := max 1 (max N₁ N₂)
  obtain ⟨c₁, hc₁_def⟩ : ∃ c₁ : Lp1C,
    c₁ = ∑ k ∈ Finset.range (M + 1), lp.single 1 k (c₀ k) := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y : Lp1C,
    y = ∑ k ∈ Finset.range (M + 1), lp.single 1 k (y₀ k) := ⟨_, rfl⟩
  have hc₁_dist : ‖c₁ - c₀‖ < ε / 2 := by
    rw [← dist_eq_norm, hc₁_def]
    exact hN₁ (M + 1) ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans (Nat.le_succ M)))
  have hy_dist : ‖y - y₀‖ < δ := by
    rw [← dist_eq_norm, hy_def]
    exact hN₂ (M + 1) ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans (Nat.le_succ M)))
  have hc₁_supp : ∀ n : ℕ, M < n → evenWeightCLM c₁ n = 0 := fun n hn ↦ by
    rw [hc₁_def, evenWeightCLM_apply, lp.coeFn_sum, Finset.sum_apply]
    have h0 : ∑ k ∈ Finset.range (M + 1), lp.single (E := fun _ : ℕ ↦ ℂ) 1 k (c₀ k) n = 0 :=
      Finset.sum_eq_zero fun k hk ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 k (c₀ k)
        (by have := Finset.mem_range.mp hk; omega)
    rw [h0, mul_zero]
  have hy_supp : ∀ n : ℕ, M < n → y n = 0 := fun n hn ↦ by
    rw [hy_def, lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 k (y₀ k)
      (by have := Finset.mem_range.mp hk; omega)
  let A₀ : ℝ := ‖y‖ + ((M + 1 : ℕ) : ℝ) * ‖evenWeightCLM c₁‖ + 1
  have hA₀_pos : 0 < A₀ := by positivity
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one
    (lt_min (div_pos hε (by positivity : 0 < 4 * ((M + 1 : ℕ) : ℝ) * A₀))
      (div_pos hδ (by positivity : 0 < 4 * ((M + 1 : ℕ) : ℝ) * A₀)))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let K : ℕ := max (6 * M + 6) K₀
  have hK_ge_six : 6 * M + 6 ≤ K := le_max_left _ _
  have hK_ge_K₀ : K₀ ≤ K := le_max_right _ _
  obtain ⟨Km, rm, KM, rM, hKM_ge_K, hrM_le_KM, hKm_rm, hP_off⟩ :=
    exists_scale_seq_diag_dom M K hK_ge_six
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ (4 * KM ^ 2) := ⟨_, rfl⟩
  have ht_ge_one : 1 ≤ t := ht_def ▸ one_le_pow₀ (by norm_num)
  have h2t_pos : 0 < 2 * t := by linarith
  have h2t_ne : ((2 * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2t_pos.ne'
  obtain ⟨Eop, hEop_def⟩ : ∃ Eop : Lp1C →L[ℂ] Lp1C,
    Eop = NormedSpace.exp (((2 * t : ℝ) : ℂ) • B) := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : Lp1C, v = y - Eop (evenWeightCLM c₁) := ⟨_, rfl⟩
  have hv_supp : ∀ n : ℕ, M < n → v n = 0 := fun n hn ↦ by
    rw [hv_def, lp.coeFn_sub, Pi.sub_apply, hy_supp n hn, zero_sub, neg_eq_zero,
      hEop_def, exp_lpOneBackwardShift_apply]
    have h0 : ∀ j : ℕ,
        (((2 * t : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * evenWeightCLM c₁ (n + j) = 0 :=
      fun j ↦ by rw [hc₁_supp (n + j) (by omega), mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hv_le : ∀ s : Fin (M + 1), ‖v s.val‖ ≤ A₀ * (2 * t) ^ (M - s.val) := fun s ↦ by
    have hexp_eq : (Eop (evenWeightCLM c₁)) s.val =
        ∑ j ∈ Finset.range (M - s.val + 1),
          (((2 * t : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * evenWeightCLM c₁ (s.val + j) := by
      rw [hEop_def, exp_lpOneBackwardShift_apply]
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [hc₁_supp (s.val + j) (by omega), mul_zero]
    have hexp_norm : ‖(Eop (evenWeightCLM c₁)) s.val‖ ≤
        ((M + 1 : ℕ) : ℝ) * ‖evenWeightCLM c₁‖ * (2 * t) ^ (M - s.val) := by
      rw [hexp_eq]
      calc ‖∑ j ∈ Finset.range (M - s.val + 1),
              (((2 * t : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * evenWeightCLM c₁ (s.val + j)‖
          ≤ ∑ j ∈ Finset.range (M - s.val + 1),
              ‖(((2 * t : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * evenWeightCLM c₁ (s.val + j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (M - s.val + 1),
              ‖evenWeightCLM c₁‖ * (2 * t) ^ (M - s.val) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ M - s.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h2t_pos.le,
              Complex.norm_natCast]
            have h1 : (2 * t) ^ j / (j.factorial : ℝ) ≤ (2 * t) ^ (M - s.val) :=
              (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos j))).trans
                (pow_le_pow_right₀ (by linarith) hj_le)
            exact (mul_le_mul h1
              (lp.norm_apply_le_norm (by norm_num) (evenWeightCLM c₁) (s.val + j))
              (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
        _ ≤ ((M + 1 : ℕ) : ℝ) * ‖evenWeightCLM c₁‖ * (2 * t) ^ (M - s.val) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
            gcongr; omega
    have hy_le : ‖y s.val‖ ≤ ‖y‖ * (2 * t) ^ (M - s.val) :=
      (lp.norm_apply_le_norm (by norm_num) y s.val).trans
        (le_mul_of_one_le_right (norm_nonneg y) (one_le_pow₀ (by linarith)))
    have hv_sub : v s.val = y s.val - (Eop (evenWeightCLM c₁)) s.val := by
      rw [hv_def, lp.coeFn_sub, Pi.sub_apply]
    have hA : ‖y‖ + ((M + 1 : ℕ) : ℝ) * ‖evenWeightCLM c₁‖ ≤ A₀ := by dsimp [A₀]; linarith
    calc ‖v s.val‖ ≤ ‖y s.val‖ + ‖(Eop (evenWeightCLM c₁)) s.val‖ := hv_sub ▸ norm_sub_le _ _
      _ ≤ (‖y‖ + ((M + 1 : ℕ) : ℝ) * ‖evenWeightCLM c₁‖) * (2 * t) ^ (M - s.val) := by
          linarith [add_le_add hy_le hexp_norm]
      _ ≤ A₀ * (2 * t) ^ (M - s.val) := mul_le_mul_of_nonneg_right hA (by positivity)
  let P : Fin (M + 1) → Fin (M + 1) → ℂ := fun s m ↦
    (((Km m - m.val).factorial : ℂ) / ((Km m - s.val).factorial : ℂ)) * ((rm m : ℂ) / (rm s : ℂ))
  have hP_diag : ∀ s : Fin (M + 1), P s s = 1 := fun s ↦ by
    have hfac : ((Km s - s.val).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrm_ne : (rm s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hKm_rm s).2.2.1).ne'
    simp [P, div_self hfac, div_self hrm_ne]
  let w : Fin (M + 1) → ℂ := fun s ↦ (((2 * t : ℝ) : ℂ) ^ s.val / (rm s : ℂ)) * v s.val
  have hw_norm : ‖w‖ ≤ A₀ * (2 * t) ^ M := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro s
    have hs_le : s.val ≤ M := Nat.le_of_lt_succ s.isLt
    simp only [w, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h2t_pos.le, Real.norm_of_nonneg (zero_le_one.trans (hKm_rm s).2.2.1)]
    calc (2 * t) ^ s.val / rm s * ‖v s.val‖
        ≤ (2 * t) ^ s.val * (A₀ * (2 * t) ^ (M - s.val)) :=
          mul_le_mul (div_le_self (by positivity) (hKm_rm s).2.2.1) (hv_le s)
            (norm_nonneg _) (by positivity)
      _ = A₀ * ((2 * t) ^ s.val * (2 * t) ^ (M - s.val)) := by ring
      _ = A₀ * (2 * t) ^ M := by rw [← pow_add, show s.val + (M - s.val) = M by omega]
  obtain ⟨z, hz_eq, hz_norm⟩ := exists_solve_diag_dom P hP_diag hP_off w
  let β : Fin (M + 1) → ℂ := fun m ↦ (rm m : ℂ) * z m / ((2 * t : ℝ) : ℂ) ^ m.val
  have hrM_pos : 1 ≤ rM := (hKm_rm ⟨M, Nat.lt_succ_self M⟩).2.2.1.trans
    (hKm_rm ⟨M, Nat.lt_succ_self M⟩).2.2.2
  have hβ_le : ∀ m : Fin (M + 1), ‖β m‖ ≤ 2 * A₀ * rM * (2 * t) ^ (M - m.val) := fun m ↦ by
    have hm_le : m.val ≤ M := Nat.le_of_lt_succ m.isLt
    have hzm : ‖z m‖ ≤ 2 * A₀ * (2 * t) ^ M :=
      (norm_le_pi_norm z m).trans (hz_norm.trans (by linarith))
    simp only [β, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h2t_pos.le, Real.norm_of_nonneg (zero_le_one.trans (hKm_rm m).2.2.1)]
    rw [div_le_iff₀ (by positivity)]
    calc rm m * ‖z m‖ ≤ rM * (2 * A₀ * (2 * t) ^ M) :=
          mul_le_mul (hKm_rm m).2.2.2 hzm (norm_nonneg _) (by linarith)
      _ = 2 * A₀ * rM * ((2 * t) ^ (M - m.val) * (2 * t) ^ m.val) := by
          rw [← pow_add, show M - m.val + m.val = M by omega]; ring
      _ = 2 * A₀ * rM * (2 * t) ^ (M - m.val) * (2 * t) ^ m.val := by ring
  let u : Fin (M + 1) → Lp1C := fun m ↦
    (((Km m - m.val).factorial : ℂ) / ((2 * t : ℝ) : ℂ) ^ (Km m - m.val)) •
      lp.single 1 (Km m) (1 : ℂ)
  let uPre : Fin (M + 1) → Lp1C := fun m ↦ ((2 : ℂ) ^ (Km m * (Km m + 1) / 2)) • u m
  obtain ⟨c₂, hc₂_def⟩ : ∃ c₂ : Lp1C, c₂ = ∑ m : Fin (M + 1), β m • uPre m := ⟨_, rfl⟩
  have hDw_c₂ : evenWeightCLM c₂ = ∑ m : Fin (M + 1), β m • u m := by
    rw [hc₂_def, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul]; congr 1; ext n
    simp only [uPre, u, evenWeightCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hn : n = Km m
    · subst hn
      linear_combination ((((Km m - m.val).factorial : ℂ) /
        ((2 * t : ℝ) : ℂ) ^ (Km m - m.val)) *
          lp.single (E := fun _ : ℕ ↦ ℂ) 1 (Km m) (1 : ℂ) (Km m)) * wEven_mul_two_pow (Km m)
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 (Km m) (1 : ℂ) hn]; simp
  have hKM_sq_ge : K₀ ≤ KM ^ 2 := by have : K ≤ KM ^ 2 := hKM_ge_K.trans (by nlinarith); omega
  have hKM_two : (KM : ℝ) ≤ (2 : ℝ) ^ (KM ^ 2) := by
    exact_mod_cast Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith : KM ≤ KM ^ 2))
  have hrM_two : rM ≤ (2 : ℝ) ^ (KM ^ 2) := hrM_le_KM.trans hKM_two
  have hfac_two : ∀ m : Fin (M + 1), ((Km m - m.val).factorial : ℝ) ≤ (2 : ℝ) ^ (KM ^ 2) :=
    fun m ↦ by
      exact_mod_cast (Nat.factorial_le (Nat.sub_le (Km m) m.val)).trans
        ((nat_factorial_le_two_pow_sq (Km m)).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (hKm_rm m).2.1 2)))
  have hdecay : ∀ (m : Fin (M + 1)) {W : ℝ}, 0 ≤ W → W ≤ (2 : ℝ) ^ (KM ^ 2) →
      ‖β m‖ * (W * (((Km m - m.val).factorial : ℝ) /
        ((2 * t) ^ (M - m.val) * (2 * t)))) ≤ A₀ * (1 / 2 : ℝ) ^ K₀ := fun m {W} hW0 hW ↦ by
    have hnum : rM * W * ((Km m - m.val).factorial : ℝ) ≤ (2 : ℝ) ^ (3 * KM ^ 2) := by
      calc rM * W * ((Km m - m.val).factorial : ℝ)
          ≤ (2 : ℝ) ^ (KM ^ 2) * (2 : ℝ) ^ (KM ^ 2) * (2 : ℝ) ^ (KM ^ 2) :=
            mul_le_mul (mul_le_mul hrM_two hW hW0 (by positivity))
              (hfac_two m) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (3 * KM ^ 2) := by
            rw [← pow_add, ← pow_add, show KM ^ 2 + KM ^ 2 + KM ^ 2 = 3 * KM ^ 2 by ring]
    calc ‖β m‖ * (W * (((Km m - m.val).factorial : ℝ) / ((2 * t) ^ (M - m.val) * (2 * t))))
        ≤ (2 * A₀ * rM * (2 * t) ^ (M - m.val)) *
            (W * (((Km m - m.val).factorial : ℝ) / ((2 * t) ^ (M - m.val) * (2 * t)))) :=
          mul_le_mul_of_nonneg_right (hβ_le m) (by positivity)
      _ = 2 * A₀ * (rM * W * ((Km m - m.val).factorial : ℝ)) / (2 * t) := by
          have hne_pow : (2 * t) ^ (M - m.val) ≠ 0 := by positivity
          field_simp [hne_pow, h2t_pos.ne']
      _ ≤ 2 * A₀ * (2 : ℝ) ^ (3 * KM ^ 2) / (2 * (2 : ℝ) ^ (4 * KM ^ 2)) := by
          rw [ht_def]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
      _ = A₀ * (1 / 2 : ℝ) ^ (KM ^ 2) := by
          rw [show 4 * KM ^ 2 = 3 * KM ^ 2 + KM ^ 2 by ring, pow_add, one_div_pow]
          have h1 : (2 : ℝ) ^ (3 * KM ^ 2) ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (KM ^ 2) ≠ 0 := by positivity
          field_simp [h1, h2]
      _ ≤ A₀ * (1 / 2 : ℝ) ^ K₀ :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hKM_sq_ge) hA₀_pos.le
  have hsum_lt : ∀ (F : Fin (M + 1) → Lp1C) {η : ℝ}, 0 < η →
      (1 / 2 : ℝ) ^ K₀ < η / (4 * ((M + 1 : ℕ) : ℝ) * A₀) →
      (∀ m, ‖F m‖ ≤ A₀ * (1 / 2 : ℝ) ^ K₀) → ‖∑ m : Fin (M + 1), F m‖ < η / 2 :=
    fun F {η} hη hpow hF ↦ by
      calc ‖∑ m : Fin (M + 1), F m‖
          ≤ ∑ m : Fin (M + 1), ‖F m‖ := norm_sum_le _ _
        _ ≤ ∑ _m : Fin (M + 1), A₀ * (1 / 2 : ℝ) ^ K₀ := Finset.sum_le_sum fun m _ ↦ hF m
        _ = ((M + 1 : ℕ) : ℝ) * A₀ * (1 / 2 : ℝ) ^ K₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ < ((M + 1 : ℕ) : ℝ) * A₀ * (η / (4 * ((M + 1 : ℕ) : ℝ) * A₀)) :=
            mul_lt_mul_of_pos_left hpow (by positivity)
        _ = η / 4 := by field_simp [hM1_pos.ne', hA₀_pos.ne']
        _ < η / 2 := by linarith
  have hc₂_norm : ‖c₂‖ < ε / 2 := by
    rw [hc₂_def]
    refine hsum_lt (fun m ↦ β m • uPre m) hε (hK₀.trans_le (min_le_left _ _)) fun m ↦ ?_
    have h2t_pow : (2 * t) ^ (M - m.val) * (2 * t) ≤ (2 * t) ^ (Km m - m.val) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by have := (hKm_rm m).1; have := m.isLt; omega)
    have htri_two : (2 : ℝ) ^ (Km m * (Km m + 1) / 2) ≤ (2 : ℝ) ^ (KM ^ 2) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hle := (hKm_rm m).2.1
      have : Km m * (Km m + 1) ≤ 2 * KM ^ 2 := by nlinarith
      omega
    rw [norm_smul]
    simp only [uPre, u, norm_smul, norm_pow, norm_div, Complex.norm_ofNat,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg h2t_pos.le,
      lp.norm_single zero_lt_one, norm_one, mul_one]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h2t_pow)
        (by positivity))
      (norm_nonneg _)).trans (hdecay m (by positivity) htri_two)
  have hexp_err : ‖Eop (evenWeightCLM (c₁ + c₂)) - y‖ < δ := by
    let head : Fin (M + 1) → Lp1C := fun m ↦
      ∑ s : Fin (M + 1),
        ((((Km m - m.val).factorial : ℂ) / ((Km m - s.val).factorial : ℂ)) *
          ((2 * t : ℝ) : ℂ) ^ m.val / ((2 * t : ℝ) : ℂ) ^ s.val) • lp.single 1 s.val (1 : ℂ)
    let tail : Fin (M + 1) → Lp1C := fun m ↦
      ∑ s ∈ Finset.Ico (M + 1) (Km m + 1),
        ((((Km m - m.val).factorial : ℂ) / ((Km m - s).factorial : ℂ)) /
          ((2 * t : ℝ) : ℂ) ^ (s - m.val)) • lp.single 1 s (1 : ℂ)
    have hsplit_u : ∀ m : Fin (M + 1), Eop (u m) = head m + tail m := fun m ↦ by
      have hM_le_Km : M + 1 ≤ Km m + 1 := by have := (hKm_rm m).1; omega
      rw [hEop_def]
      dsimp only [u, head, tail]
      rw [map_smul, exp_lpOneBackwardShift_single_eq_sum, Finset.smul_sum,
        ← Finset.sum_range_add_sum_Ico _ hM_le_Km]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [smul_smul, exp_single_head_coeff h2t_ne
          (by have := m.isLt; have := (hKm_rm m).1; omega)
          (by have := s.isLt; have := (hKm_rm m).1; omega)]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_mem := Finset.mem_Ico.mp hs
        rw [smul_smul, exp_single_tail_coeff h2t_ne (by have := m.isLt; omega) (by omega)]
    have hhead_eq_v : ∑ m : Fin (M + 1), β m • head m = v := by
      ext n
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hn : n ≤ M
      · let s₀ : Fin (M + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
        have hcoord : ∀ m : Fin (M + 1), (β m • head m) n =
            ((rm s₀ : ℂ) / ((2 * t : ℝ) : ℂ) ^ s₀.val) * (P s₀ m * z m) := fun m ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          dsimp only [head]
          rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single s₀]
          · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            simp only [s₀, lp.single_apply_self, mul_one, β, P]
            have hrm_ne : (rm ⟨n, Nat.lt_succ_of_le hn⟩ : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hKm_rm _).2.2.1).ne'
            have hpow_m : ((2 * t : ℝ) : ℂ) ^ m.val ≠ 0 := pow_ne_zero _ h2t_ne
            have hpow_s : ((2 * t : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ h2t_ne
            have hfac_s : ((Km m - n).factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hrm_ne, hpow_m, hpow_s, hfac_s]
          · intro s _ hs_ne
            have hval_ne : n ≠ s.val := fun h ↦ hs_ne (Fin.ext h.symm)
            rw [lp.coeFn_smul, Pi.smul_apply,
              lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 s.val (1 : ℂ) hval_ne, smul_zero]
          · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
        simp_rw [hcoord, ← Finset.mul_sum, hz_eq s₀]
        dsimp only [w, s₀]
        have hrm_ne : (rm ⟨n, Nat.lt_succ_of_le hn⟩ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hKm_rm _).2.2.1).ne'
        have hpow_s : ((2 * t : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ h2t_ne
        field_simp [hrm_ne, hpow_s]
      · rw [hv_supp n (by omega)]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero]; right
        dsimp only [head]
        rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : n ≠ s.val := by have := s.isLt; omega
        rw [lp.coeFn_smul, Pi.smul_apply,
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 s.val (1 : ℂ) hne, smul_zero]
    have hdiff_eq : Eop (evenWeightCLM (c₁ + c₂)) - y = ∑ m : Fin (M + 1), β m • tail m := by
      rw [map_add, map_add, hDw_c₂, map_sum]
      have hexp_sum : ∑ m : Fin (M + 1), Eop (β m • u m) =
          (∑ m : Fin (M + 1), β m • head m) + ∑ m : Fin (M + 1), β m • tail m := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, hsplit_u m, smul_add]
      rw [hexp_sum, hhead_eq_v, hv_def]; abel
    rw [hdiff_eq]
    refine (hsum_lt (fun m ↦ β m • tail m) hδ (hK₀.trans_le (min_le_right _ _)) fun m ↦ ?_).trans
      (half_lt_self hδ)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (norm_tail_single_sum_le (by linarith) (Nat.le_of_lt_succ m.isLt) (hKm_rm m).2.1)
      (norm_nonneg _)).trans (hdecay m (by positivity) hKM_two)
  refine ⟨c₁ + c₂, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖c₁ + c₂ - c₀‖ ≤ ‖c₁ - c₀‖ + ‖c₂‖ := by
      rw [show c₁ + c₂ - c₀ = (c₁ - c₀) + c₂ by abel]; exact norm_add_le _ _
    linarith [htri, hc₁_dist, hc₂_norm]
  · refine ⟨t, by linarith, hballV ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hEop_def]
    have htri := norm_sub_le_norm_sub_add_norm_sub (Eop (evenWeightCLM (c₁ + c₂))) y y₀
    dsimp only [δ] at hexp_err hy_dist
    linarith [htri, hexp_err, hy_dist]

end Papers.arxiv_2602_11009

end

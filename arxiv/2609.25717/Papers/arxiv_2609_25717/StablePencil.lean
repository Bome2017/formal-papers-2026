module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Lingen Ding, "A common
   interleaver for two antichain polynomials on $[k]$$\times$ $P_{n,s}$", arXiv:2609.25717,
   https://arxiv.org/abs/2609.25717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25717.Defs
public import PaperLib.Analysis.Interlacing.Wagner
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Jacobi Root Localization, Pick Functions, and Rank-One Pencil Real Stability

Formalizes the analytic core of Section 3 of Jian Ding and Lingen Ding, *"A common interleaver
for two antichain polynomials on `[k] × P_{n,s}`"* (`arXiv:2609.25717`): the adjacent-shape
`T`-operator identity, representation and negative simple zeros of `Q_{a,k}` via Jacobi
polynomials, differential relations connecting `H_{a,k}`, `T H_{a,k}`, `H_{a+1,k} - H_{a,k}`,
and `Q_{a,k}`, Pick function properties of the pencil ratios `N_\lambda / C_\lambda`, and real
stability of the rank-one bivariate pencil `A(u) C_\lambda(v) - \eta (T A)(u) N_\lambda(v)`.

## Main declarations

- `TOp_HPoly_adj_eq`: adjacent-row identity relating `T H_{s+1,k}`, `T H_{s,k}`, and
  `H_{s+1,k} - H_{s,k}`.
- `eval_QPoly_eq_jacobiPoly`, `QPoly_natDegree`, `QPoly_isPosLeadRealRooted`,
  `QPoly_roots_nodup`, `QPoly_root_neg`: representation of `Q_{a,k}` as a Möbius-transformed
  Jacobi polynomial `P_d^{(1, |a - k|)}` and strict negativity and simplicity of its `d` roots.
- `HPoly_eq_QPoly_add_X_mul_derivative`, `TOp_HPoly_eq_X_mul_derivative`,
  `HPoly_succ_sub_HPoly`: differential identities expressing `H_{a,k}`, `T H_{a,k}`, and
  `H_{a+1,k} - H_{a,k}` in terms of `Q_{a,k}` and `Q_{a,k}'`.
- `C_lam_isPosLeadRealRooted_and_roots`, `N_lam_div_C_lam_isPickFunction`,
  `N_zero_div_C_zero_eq_zero`: root simplicity and negativity of `C_\lambda` and the Pick
  property of `N_\lambda / C_\lambda` (vanishing identically at `(a, \lambda) = (0, 0)`).
- `isRealStableBivariate_rankOnePencil`: real stability of the rank-one perturbed bivariate
  polynomial `A(u) C_\lambda(v) - \eta (T A)(u) N_\lambda(v)`.

## Source correspondence

- In `arXiv:2609.25717`
  (`A-common-interleaver-for-two-antichain-polynomials-on-__k_____P__n,s_.tex`):
  - Section 3 (`\eqref{eq:adjacent}`): `TOp_HPoly_adj_eq`.
  - Section 3 (`\label{lem:jacobi}`, `\eqref{eq:jacobi}`): `eval_QPoly_eq_jacobiPoly`,
    `QPoly_natDegree`, `QPoly_isPosLeadRealRooted`, `QPoly_roots_nodup`, `QPoly_root_neg`.
  - Section 3 (`\label{lem:diff}`, `\eqref{eq:diff}`): `HPoly_eq_QPoly_add_X_mul_derivative`,
    `TOp_HPoly_eq_X_mul_derivative`, `HPoly_succ_sub_HPoly`.
  - Section 3 (`\label{lem:pick}`, `\eqref{eq:C-N}`): `C_lam_isPosLeadRealRooted_and_roots`,
    `N_lam_div_C_lam_isPickFunction`, `N_zero_div_C_zero_eq_zero`.
  - Section 3 (rank-one core of `\label{thm:stable-pencil}`, `\eqref{eq:Phi-factor}`):
    `isRealStableBivariate_rankOnePencil`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25717

open Polynomial

/-! ### Adjacent-Shape Identity -/

private lemma succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hk : k ≤ n
  · have hk1 : k + 1 ≤ n + 1 := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hk
    have h2 := Nat.choose_mul_factorial_mul_factorial hk1
    have hpos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [Nat.factorial_succ, Nat.succ_sub_succ_eq_sub] at h2
    calc ((n + 1) * n.choose k) * (Nat.factorial k * Nat.factorial (n - k))
        = (n + 1) * (n.choose k * Nat.factorial k * Nat.factorial (n - k)) := by ring
      _ = (n + 1) * Nat.factorial n := by rw [h1]
      _ = Nat.factorial (n + 1) := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (k + 1) * ((k + 1) * Nat.factorial k) * Nat.factorial (n - k) := h2.symm
      _ = ((n + 1).choose (k + 1) * (k + 1)) * (Nat.factorial k * Nat.factorial (n - k)) := by
        ring
  · have hlt : n < k := Nat.lt_of_not_ge hk
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma choose_succ_identity (s m : ℕ) :
    ((s : ℝ) - m) * (((s + 1).choose (m + 1) : ℕ) : ℝ) =
      ((s : ℝ) + 1) * ((s.choose (m + 1) : ℕ) : ℝ) := by
  by_cases hm : m ≤ s
  · have hnat : (s - m) * (s + 1).choose (m + 1) = (s + 1) * s.choose (m + 1) := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) ?_
      have h1 := succ_mul_choose_eq s m
      have h2 := Nat.choose_succ_right_eq s m
      calc (m + 1) * ((s - m) * (s + 1).choose (m + 1))
          = (s - m) * ((s + 1).choose (m + 1) * (m + 1)) := by ring
        _ = (s - m) * ((s + 1) * s.choose m) := by rw [← h1]
        _ = (s + 1) * (s.choose m * (s - m)) := by ring
        _ = (s + 1) * (s.choose (m + 1) * (m + 1)) := by rw [← h2]
        _ = (m + 1) * ((s + 1) * s.choose (m + 1)) := by ring
    have hcast : (((s - m : ℕ) : ℝ) * (((s + 1).choose (m + 1) : ℕ) : ℝ)) =
        ((s : ℝ) + 1) * ((s.choose (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hm] at hcast
  · have hs1 : s + 1 < m + 1 := by omega
    have hs2 : s < m + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hs1, Nat.choose_eq_zero_of_lt hs2]
    simp

/-- Adjacent-row identity relating `TOp (HPoly (s + 1) k)` and `TOp (HPoly s k)` to
`HPoly (s + 1) k - HPoly s k`. -/
theorem TOp_HPoly_adj_eq (s : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    C (((s : ℝ) + 2) / k) * TOp (HPoly (s + 1) k) -
        C (((s : ℝ) + 1) / k) * TOp (HPoly s k) =
      C (((s : ℝ) + 1) / k) * (HPoly (s + 1) k - HPoly s k) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext q
  simp only [coeff_sub, coeff_C_mul, coeff_TOp, coeff_HPoly]
  cases q with
  | zero => simp
  | succ m =>
    have hm_ne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hid := choose_succ_identity s m
    push_cast at hid ⊢
    field_simp [hk_ne, hm_ne]
    linear_combination -(((k.choose (m + 1) : ℕ) : ℝ) * hid)

/-! ### Jacobi Representation and Roots of `QPoly` -/

private lemma min_add_natAbs_sub (a k : ℕ) :
    min a k + Int.natAbs ((a : ℤ) - k) = max a k := by
  omega

private lemma min_choose_mul_max_choose (a k q : ℕ) :
    (min a k).choose q * (min a k + Int.natAbs ((a : ℤ) - k)).choose q =
      a.choose q * k.choose q := by
  rw [min_add_natAbs_sub]
  rcases le_total a k with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

private lemma QPoly_natDegree_eq (a k : ℕ) : (QPoly a k).natDegree = min a k := by
  have hle : (QPoly a k).natDegree ≤ min a k := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun q hq ↦ ?_
    rw [coeff_QPoly]
    rcases min_lt_iff.mp hq with ha | hk
    · simp [Nat.choose_eq_zero_of_lt ha]
    · simp [Nat.choose_eq_zero_of_lt hk]
  have hpos : 0 < (QPoly a k).coeff (min a k) := by
    rw [coeff_QPoly]
    refine div_pos ?_ (by positivity)
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (min_le_left a k))
      (Nat.choose_pos (min_le_right a k))
  exact le_antisymm hle (le_natDegree_of_ne_zero hpos.ne')

private lemma QPoly_leadingCoeff_pos (a k : ℕ) : 0 < (QPoly a k).leadingCoeff := by
  rw [leadingCoeff, QPoly_natDegree_eq, coeff_QPoly]
  refine div_pos ?_ (by positivity)
  exact_mod_cast Nat.mul_pos (Nat.choose_pos (min_le_left a k))
    (Nat.choose_pos (min_le_right a k))

/-- Expresses `(QPoly a k).eval x` in terms of the Jacobi polynomial `jacobiPoly ℝ 1 |a - k| d`
evaluated at `(1 + x) / (1 - x)`, where `d = min a k`, for all `x ≠ 1`. -/
theorem eval_QPoly_eq_jacobiPoly (a k : ℕ) {x : ℝ} (hx : x ≠ 1) :
    (QPoly a k).eval x =
      (1 - x) ^ min a k / (((min a k : ℕ) : ℝ) + 1) *
        (jacobiPoly ℝ 1 (Int.natAbs ((a : ℤ) - k) : ℝ) (min a k)).eval ((1 + x) / (1 - x)) := by
  set d := min a k
  set β := Int.natAbs ((a : ℤ) - k)
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [eval_eq_sum_range, QPoly_natDegree_eq, jacobiPoly_def, eval_finsetSum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect _ (d + 1)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have href : d + 1 - 1 - q = d - q := by omega
  have hsub : d - (d - q) = q := by omega
  rw [href, hsub]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, eval_add]
  have hL1 : (2 : ℝ)⁻¹ * ((1 + x) / (1 - x) - 1) = x / (1 - x) := by
    field_simp [hx1]
    ring
  have hL2 : (2 : ℝ)⁻¹ * ((1 + x) / (1 - x) + 1) = 1 / (1 - x) := by
    field_simp [hx1]
    ring
  have hpow : (1 - x) ^ d * ((2 : ℝ)⁻¹ * ((1 + x) / (1 - x) - 1)) ^ q *
      ((2 : ℝ)⁻¹ * ((1 + x) / (1 - x) + 1)) ^ (d - q) = x ^ q := by
    rw [hL1, hL2, div_pow, div_pow, one_pow]
    have hsplit : (1 - x) ^ d = (1 - x) ^ q * (1 - x) ^ (d - q) := by
      rw [← pow_add, Nat.add_sub_of_le hqd]
    rw [hsplit]
    field_simp [pow_ne_zero q hx1, pow_ne_zero (d - q) hx1]
  have hch1 : Ring.choose ((1 : ℝ) + (d : ℝ)) (d - q) / ((d : ℝ) + 1) =
      (d.choose q : ℝ) / ((q : ℝ) + 1) := by
    rw [show (1 : ℝ) + (d : ℝ) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast]
    have hsym : (d + 1).choose (d - q) = (d + 1).choose (q + 1) := by
      rw [← Nat.choose_symm (by omega : d - q ≤ d + 1)]
      congr 1
      omega
    have hmul : ((d + 1 : ℕ) : ℝ) * (d.choose q : ℝ) =
        ((d + 1).choose (q + 1) : ℝ) * ((q : ℝ) + 1) := by
      exact_mod_cast succ_mul_choose_eq d q
    rw [hsym]
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1, hq1]
    push_cast at hmul
    linarith
  have hch2 : Ring.choose ((β : ℝ) + (d : ℝ)) q = ((d + β).choose q : ℝ) := by
    rw [show (β : ℝ) + (d : ℝ) = ((d + β : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast]
  have hmul_ch : (d.choose q : ℝ) * ((d + β).choose q : ℝ) =
      ((a.choose q * k.choose q : ℕ) : ℝ) := by
    dsimp only [d, β]
    exact_mod_cast min_choose_mul_max_choose a k q
  rw [coeff_QPoly]
  calc ((a.choose q * k.choose q : ℕ) : ℝ) / ((q : ℝ) + 1) * x ^ q
      = ((d.choose q : ℝ) / ((q : ℝ) + 1) * ((d + β).choose q : ℝ)) * x ^ q := by
          rw [← hmul_ch]; ring
    _ = (Ring.choose ((1 : ℝ) + (d : ℝ)) (d - q) / ((d : ℝ) + 1) *
          Ring.choose ((β : ℝ) + (d : ℝ)) q) *
          ((1 - x) ^ d * ((2 : ℝ)⁻¹ * ((1 + x) / (1 - x) - 1)) ^ q *
            ((2 : ℝ)⁻¹ * ((1 + x) / (1 - x) + 1)) ^ (d - q)) := by
          rw [hch1, hch2, hpow]
    _ = (1 - x) ^ d / ((d : ℝ) + 1) *
          (Ring.choose ((1 : ℝ) + (d : ℝ)) (d - q) * Ring.choose ((β : ℝ) + (d : ℝ)) q *
            ((2 : ℝ)⁻¹ * ((1 + x) / (1 - x) - 1)) ^ q *
            ((2 : ℝ)⁻¹ * ((1 + x) / (1 - x) + 1)) ^ (d - q)) := by ring

private noncomputable def qRoot (a k : ℕ) (i : Fin (min a k)) : ℝ :=
  (jacobiZero 1 (Int.natAbs ((a : ℤ) - k) : ℝ) (min a k) i - 1) /
    (jacobiZero 1 (Int.natAbs ((a : ℤ) - k) : ℝ) (min a k) i + 1)

private lemma qRoot_def (a k : ℕ) (i : Fin (min a k)) :
    qRoot a k i =
      (jacobiZero 1 (Int.natAbs ((a : ℤ) - k) : ℝ) (min a k) i - 1) /
        (jacobiZero 1 (Int.natAbs ((a : ℤ) - k) : ℝ) (min a k) i + 1) := rfl

private lemma neg_one_lt_natCast (n : ℕ) : (-1 : ℝ) < (n : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma qRoot_neg (a k : ℕ) (i : Fin (min a k)) : qRoot a k i < 0 := by
  have hy := jacobiZero_mem_Ioo (by norm_num : (-1 : ℝ) < 1)
    (neg_one_lt_natCast (Int.natAbs ((a : ℤ) - k))) (min a k) i
  rw [qRoot_def]
  exact div_neg_of_neg_of_pos (by linarith [hy.2]) (by linarith [hy.1])

private lemma eval_qRoot (a k : ℕ) (i : Fin (min a k)) :
    (QPoly a k).eval (qRoot a k i) = 0 := by
  have hneg := qRoot_neg a k i
  have hne1 : qRoot a k i ≠ 1 := by linarith
  rw [eval_QPoly_eq_jacobiPoly a k hne1]
  set β := Int.natAbs ((a : ℤ) - k)
  set y := jacobiZero 1 (β : ℝ) (min a k) i
  have hy := jacobiZero_mem_Ioo (by norm_num : (-1 : ℝ) < 1) (neg_one_lt_natCast β) (min a k) i
  have hy1 : y + 1 ≠ 0 := by linarith [hy.1]
  have hden : 1 - qRoot a k i ≠ 0 := by linarith
  have hmob : (1 + qRoot a k i) / (1 - qRoot a k i) = y := by
    rw [div_eq_iff hden]
    have hq : qRoot a k i * (y + 1) = y - 1 := by
      rw [qRoot_def, div_mul_cancel₀ _ hy1]
    linarith [hq]
  rw [hmob, eval_jacobiZero (by norm_num : (-1 : ℝ) < 1) (neg_one_lt_natCast β) (min a k) i,
    mul_zero]

private lemma strictMono_qRoot (a k : ℕ) : StrictMono (qRoot a k) := by
  intro i j hij
  set β := Int.natAbs ((a : ℤ) - k)
  have hlt := strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 1)
    (neg_one_lt_natCast β) (min a k) hij
  have hyi := jacobiZero_mem_Ioo (by norm_num : (-1 : ℝ) < 1)
    (neg_one_lt_natCast β) (min a k) i
  have hyj := jacobiZero_mem_Ioo (by norm_num : (-1 : ℝ) < 1)
    (neg_one_lt_natCast β) (min a k) j
  rw [qRoot_def, qRoot_def, div_lt_div_iff₀ (by linarith [hyi.1]) (by linarith [hyj.1])]
  nlinarith

private lemma QPoly_roots_eq (a k : ℕ) :
    (QPoly a k).roots = (Finset.univ.image (qRoot a k)).val := by
  have hne : QPoly a k ≠ 0 := leadingCoeff_ne_zero.mp (QPoly_leadingCoeff_pos a k).ne'
  refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ hne
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    exact eval_qRoot a k i
  · rw [QPoly_natDegree_eq, Finset.card_image_of_injective _ (strictMono_qRoot a k).injective,
      Finset.card_univ, Fintype.card_fin]

/-- Exact natural degree of `QPoly a k` is `min a k`. -/
theorem QPoly_natDegree (a k : ℕ) :
    (QPoly a k).natDegree = min a k :=
  QPoly_natDegree_eq a k

/-- `QPoly a k` is positive-leading real-rooted for all `a, k`. -/
theorem QPoly_isPosLeadRealRooted (a k : ℕ) :
    (QPoly a k).IsPosLeadRealRooted := by
  refine (isPosLeadRealRooted_iff (QPoly a k)).mpr ⟨?_, QPoly_leadingCoeff_pos a k⟩
  rw [splits_iff_card_roots, QPoly_roots_eq a k, QPoly_natDegree a k]
  change (Finset.univ.image (qRoot a k)).card = min a k
  rw [Finset.card_image_of_injective _ (strictMono_qRoot a k).injective,
    Finset.card_univ, Fintype.card_fin]

/-- All real roots of `QPoly a k` are simple. -/
theorem QPoly_roots_nodup (a k : ℕ) : (QPoly a k).roots.Nodup := by
  rw [QPoly_roots_eq a k]
  exact (Finset.univ.image (qRoot a k)).nodup

/-- Every real root of `QPoly a k` is strictly negative. -/
theorem QPoly_root_neg (a k : ℕ) {r : ℝ}
    (hr : r ∈ (QPoly a k).roots) : r < 0 := by
  rw [QPoly_roots_eq a k] at hr
  change r ∈ Finset.univ.image (qRoot a k) at hr
  rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
  exact qRoot_neg a k i

/-! ### Differential Relations -/

/-- Differential identity `H_{a,k} = Q_{a,k} + X * Q_{a,k}'`. -/
theorem HPoly_eq_QPoly_add_X_mul_derivative (a k : ℕ) :
    HPoly a k = QPoly a k + X * (QPoly a k).derivative := by
  have h := derivative_X_mul_JOp (HPoly a k)
  rw [← QPoly_def, derivative_mul, derivative_X, one_mul] at h
  exact h.symm

/-- Differential identity `T H_{a,k} = X * Q_{a,k}'`. -/
theorem TOp_HPoly_eq_X_mul_derivative (a k : ℕ) :
    TOp (HPoly a k) = X * (QPoly a k).derivative := by
  rw [TOp_apply, ← QPoly_def, HPoly_eq_QPoly_add_X_mul_derivative]
  ring

/-- Differential identity `H_{a+1,k} - H_{a,k} = X * (k * Q_{a,k} - X * Q_{a,k}')`. -/
theorem HPoly_succ_sub_HPoly (a k : ℕ) :
    HPoly (a + 1) k - HPoly a k = X * (C (k : ℝ) * QPoly a k - X * (QPoly a k).derivative) := by
  ext q
  cases q with
  | zero =>
    rw [coeff_sub, coeff_HPoly, coeff_HPoly, coeff_X_mul_zero]
    simp
  | succ m =>
    rw [coeff_sub, coeff_HPoly, coeff_HPoly, coeff_X_mul, coeff_sub, coeff_C_mul, coeff_QPoly]
    have hXq : (X * (QPoly a k).derivative).coeff m = (m : ℝ) * (QPoly a k).coeff m := by
      cases m with
      | zero => simp
      | succ r =>
        simp only [coeff_X_mul, coeff_derivative, coeff_QPoly]
        push_cast
        ring
    rw [hXq, coeff_QPoly, Nat.choose_succ_succ a m]
    have hchoose : (((k : ℝ) - m) * (k.choose m : ℝ)) =
        (k.choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      by_cases hmk : m ≤ k
      · have hnat := Nat.choose_succ_right_eq k m
        have hcast : ((k.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
            ((k.choose m : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hmk] at hcast
        linarith
      · have hkm1 : k < m := by omega
        have hkm2 : k < m + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hkm1, Nat.choose_eq_zero_of_lt hkm2]
        simp
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hchoose ⊢
    field_simp [hm1]
    linear_combination -(((a.choose m : ℕ) : ℝ) * hchoose)

/-! ### Pick Functions and Real-Rootedness of `C_\lambda` -/

private lemma coeff_HPoly_succ_sub_nonneg (a k q : ℕ) :
    0 ≤ (HPoly (a + 1) k - HPoly a k).coeff q := by
  rw [coeff_sub, coeff_HPoly, coeff_HPoly]
  cases q with
  | zero => simp
  | succ m =>
    rw [Nat.choose_succ_succ a m]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (a.choose m),
      Nat.cast_nonneg (α := ℝ) (k.choose (m + 1))]

private lemma coeff_C_lam_nonneg (a k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (q : ℕ) :
    0 ≤ (HPoly a k + C lam * (HPoly (a + 1) k - HPoly a k)).coeff q := by
  rw [coeff_add, coeff_C_mul, coeff_HPoly]
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hlam (coeff_HPoly_succ_sub_nonneg a k q))

private lemma C_lam_eval_zero (a k : ℕ) (lam : ℝ) :
    (HPoly a k + C lam * (HPoly (a + 1) k - HPoly a k)).eval 0 = 1 := by
  simp [HPoly_eval_zero]

private lemma C_lam_deg_and_leadingCoeff {a k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    let C_lam := HPoly a k + C lam * (HPoly (a + 1) k - HPoly a k)
    0 < C_lam.leadingCoeff ∧
      (C_lam.natDegree = (QPoly a k).natDegree ∨ C_lam.natDegree = (QPoly a k).natDegree + 1) := by
  intro C_lam
  rw [QPoly_natDegree]
  have hle_deg : ∀ N, max (min a k) (min (a + 1) k) < N → C_lam.coeff N = 0 := fun N hN ↦ by
    have h1 : (HPoly a k).coeff N = 0 := by
      rw [coeff_HPoly]
      rcases min_lt_iff.mp (lt_of_le_of_lt (le_max_left _ _) hN) with h | h <;>
        simp [Nat.choose_eq_zero_of_lt h]
    have h2 : (HPoly (a + 1) k).coeff N = 0 := by
      rw [coeff_HPoly]
      rcases min_lt_iff.mp (lt_of_le_of_lt (le_max_right _ _) hN) with h | h <;>
        simp [Nat.choose_eq_zero_of_lt h]
    simp only [C_lam, coeff_add, coeff_C_mul, coeff_sub, h1, h2, sub_self, mul_zero, add_zero]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hC : C_lam = HPoly a k := by simp [C_lam]
    have hdeg_le : (HPoly a k).natDegree ≤ min a k := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
      rw [coeff_HPoly]
      rcases min_lt_iff.mp hN with h | h <;> simp [Nat.choose_eq_zero_of_lt h]
    have hcoeff_d : 0 < (HPoly a k).coeff (min a k) := by
      rw [coeff_HPoly]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (min_le_left a k))
        (Nat.choose_pos (min_le_right a k))
    have hdeg : (HPoly a k).natDegree = min a k :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_d.ne')
    refine ⟨?_, Or.inl (by rw [hC, hdeg])⟩
    rw [hC, leadingCoeff, hdeg]
    exact hcoeff_d
  · by_cases hka : k ≤ a
    · have hmin1 : min a k = k := min_eq_right hka
      have hmin2 : min (a + 1) k = k := min_eq_right (by omega)
      have hdeg_le : C_lam.natDegree ≤ k :=
        natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦
          hle_deg N (by rw [hmin1, hmin2, max_self]; exact hN)
      have hcoeff_k : 0 < C_lam.coeff k := by
        have h1 : 0 < (HPoly a k).coeff k := by
          rw [coeff_HPoly]
          exact_mod_cast Nat.mul_pos (Nat.choose_pos hka) (Nat.choose_pos le_rfl)
        have h2 := coeff_HPoly_succ_sub_nonneg a k k
        have h3 : C_lam.coeff k =
            (HPoly a k).coeff k + lam * (HPoly (a + 1) k - HPoly a k).coeff k := by
          simp [C_lam, coeff_C_mul]
        linarith [mul_nonneg hlam h2]
      have hdeg : C_lam.natDegree = k :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_k.ne')
      refine ⟨?_, Or.inl (by rw [hdeg, hmin1])⟩
      rwa [leadingCoeff, hdeg]
    · have hak : a < k := by omega
      have hmin1 : min a k = a := min_eq_left hak.le
      have hmin2 : min (a + 1) k = a + 1 := min_eq_left hak
      have hdeg_le : C_lam.natDegree ≤ a + 1 :=
        natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦
          hle_deg N (by rw [hmin1, hmin2]; exact max_lt (by omega) hN)
      have hcoeff_a1 : 0 < C_lam.coeff (a + 1) := by
        have h1 : (HPoly a k).coeff (a + 1) = 0 := by
          rw [coeff_HPoly, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
          simp
        have h2 : 0 < (HPoly (a + 1) k).coeff (a + 1) := by
          rw [coeff_HPoly]
          exact_mod_cast Nat.mul_pos (Nat.choose_pos le_rfl) (Nat.choose_pos hak)
        have h3 : C_lam.coeff (a + 1) =
            (HPoly a k).coeff (a + 1) +
              lam * ((HPoly (a + 1) k).coeff (a + 1) - (HPoly a k).coeff (a + 1)) := by
          simp [C_lam, coeff_C_mul]
        rw [h1, sub_zero, zero_add] at h3
        rw [h3]
        exact mul_pos hlam_pos h2
      have hdeg : C_lam.natDegree = a + 1 :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_a1.ne')
      refine ⟨?_, Or.inr (by rw [hdeg, hmin1])⟩
      rwa [leadingCoeff, hdeg]

private lemma isCoprime_multiset_prod_X_sub_C {f : ℝ[X]} (s : Multiset ℝ)
    (hs : ∀ r ∈ s, IsCoprime (X - C r) f) :
    IsCoprime (s.map fun r ↦ X - C r).prod f := by
  induction s using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hs r (Multiset.mem_cons_self r s)).mul_left
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma isCoprime_X_sub_C_of_eval_ne_zero {f : ℝ[X]} {r : ℝ} (hr : f.eval r ≠ 0) :
    IsCoprime (X - C r) f := by
  have hdvd : X - C r ∣ f - C (f.eval r) := dvd_iff_isRoot.mpr (by simp)
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-(C (f.eval r)⁻¹ * q), C (f.eval r)⁻¹, ?_⟩
  calc -(C (f.eval r)⁻¹ * q) * (X - C r) + C (f.eval r)⁻¹ * f
      = C (f.eval r)⁻¹ * (f - (X - C r) * q) := by ring
    _ = C (f.eval r)⁻¹ * (f - (f - C (f.eval r))) := by rw [← hq]
    _ = C (f.eval r)⁻¹ * C (f.eval r) := by rw [sub_sub_cancel]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hr, C_1]

private lemma isCoprime_and_brandenInterlaces_QPoly_C_lam (a k : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let Q := QPoly a k
    let C_lam := HPoly a k + C lam * (HPoly (a + 1) k - HPoly a k)
    C_lam.IsPosLeadRealRooted ∧ Q.BrandenInterlaces C_lam ∧ IsCoprime Q C_lam := by
  intro Q C_lam
  have hQ := QPoly_isPosLeadRealRooted a k
  have hQ_nd := QPoly_roots_nodup a k
  rcases C_lam_deg_and_leadingCoeff hlam with ⟨hlead, hdeg⟩
  have heval : ∀ r : ℝ, Q.eval r = 0 →
      C_lam.eval r = r * Q.derivative.eval r * (1 - lam * r) := fun r hr ↦ by
    have hC_eq : C_lam =
        Q + X * Q.derivative + C lam * (X * (C (k : ℝ) * Q - X * Q.derivative)) := by
      dsimp only [C_lam, Q]
      rw [HPoly_succ_sub_HPoly, HPoly_eq_QPoly_add_X_mul_derivative a k]
    rw [hC_eq]
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_sub, hr, mul_zero, zero_add, zero_sub]
    ring
  have hsign : ∀ (m : ℕ) (hm : m < Q.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (m + 1) * C_lam.eval Q.sortedRootsDesc[m] := fun m hm ↦ by
    set ρ := Q.sortedRootsDesc[m]
    have hρ_mem : ρ ∈ Q.roots := mem_sortedRootsDesc.mp (List.getElem_mem hm)
    have hρ_eval : Q.eval ρ = 0 := (mem_roots hQ.ne_zero).mp hρ_mem
    have hρ_neg : ρ < 0 := QPoly_root_neg a k hρ_mem
    have hder := eval_derivative_sortedRootsDesc_sign_pos hQ hQ_nd hm
    rw [heval ρ hρ_eval]
    have hfac : (-1 : ℝ) ^ (m + 1) * (ρ * Q.derivative.eval ρ * (1 - lam * ρ)) =
        (-ρ) * (1 - lam * ρ) * ((-1 : ℝ) ^ m * Q.derivative.eval ρ) := by
      rw [pow_succ]
      ring
    rw [hfac]
    refine mul_pos (mul_pos (by linarith) ?_) hder
    nlinarith
  rcases brandenInterlaces_right_of_eval_sortedRootsDesc_sign hQ hQ_nd hlead hdeg hsign with
    ⟨hC_pos, hbrand⟩
  have hcop : IsCoprime Q C_lam := by
    have hQ_prod : Q = C Q.leadingCoeff * (Q.roots.map fun r ↦ X - C r).prod :=
      hQ.splits.eq_prod_roots
    rw [hQ_prod]
    have hlc : IsCoprime (C Q.leadingCoeff) C_lam :=
      ⟨C Q.leadingCoeff⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hQ.leadingCoeff_pos.ne', C_1,
        zero_mul, add_zero]⟩
    refine hlc.mul_left (isCoprime_multiset_prod_X_sub_C Q.roots fun r hr ↦ ?_)
    refine isCoprime_X_sub_C_of_eval_ne_zero fun h0 ↦ ?_
    rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr) with ⟨m, hm, rfl⟩
    have hm_pos := hsign m hm
    rw [h0, mul_zero] at hm_pos
    exact lt_irrefl 0 hm_pos
  exact ⟨hC_pos, hbrand, hcop⟩

private lemma HPoly_zero_eq (k : ℕ) : HPoly 0 k = 1 := by
  rw [HPoly_def]
  simp

private lemma HPoly_one_eq {k : ℕ} (hk : 1 ≤ k) : HPoly 1 k = 1 + C (k : ℝ) * X := by
  rw [HPoly_def, show min 1 k = 1 by omega, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp

private lemma TOp_HPoly_zero_eq (k : ℕ) : TOp (HPoly 0 k) = 0 := by
  rw [HPoly_zero_eq]
  ext q
  rw [coeff_TOp, coeff_one]
  cases q <;> simp

/-- For `k ≥ 1` and `λ ≥ 0`, `C_\lambda = H_{a,k} + λ (H_{a+1,k} - H_{a,k})` is positive-leading
real-rooted with simple, strictly negative roots. -/
theorem C_lam_isPosLeadRealRooted_and_roots {a k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    let C_lam := HPoly a k + C lam * (HPoly (a + 1) k - HPoly a k)
    C_lam.IsPosLeadRealRooted ∧ C_lam.roots.Nodup ∧ ∀ r ∈ C_lam.roots, r < 0 := by
  intro C_lam
  cases a with
  | zero =>
    have hC_eq : C_lam = 1 + C (lam * (k : ℝ)) * X := by
      dsimp only [C_lam]
      rw [HPoly_zero_eq, HPoly_one_eq hk, add_sub_cancel_left, ← mul_assoc, ← C_mul]
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hC1 : C_lam = 1 := by simpa using hC_eq
      rw [hC1]
      exact ⟨isPosLeadRealRooted_one, by simp, by simp⟩
    · have hlk : 0 < lam * (k : ℝ) := mul_pos hlam_pos (by positivity)
      have hC_fac : C_lam = C (lam * (k : ℝ)) * (X + C ((lam * (k : ℝ))⁻¹)) := by
        rw [hC_eq, mul_add, ← C_mul, mul_inv_cancel₀ hlk.ne', C_1]
        ring
      have hpos : C_lam.IsPosLeadRealRooted := by
        rw [hC_fac]
        exact isPosLeadRealRooted_C_mul hlk (isPosLeadRealRooted_X_add_C _)
      have hroots : C_lam.roots = {-(lam * (k : ℝ))⁻¹} := by
        rw [hC_fac, roots_C_mul _ hlk.ne',
          show X + C ((lam * (k : ℝ))⁻¹) = X - C (-(lam * (k : ℝ))⁻¹) by simp [sub_eq_add_neg],
          roots_X_sub_C]
      refine ⟨hpos, ?_, ?_⟩
      · rw [hroots]
        simp
      · intro r hr
        rw [hroots, Multiset.mem_singleton] at hr
        subst hr
        exact neg_neg_of_pos (inv_pos.mpr hlk)
  | succ m =>
    have hQ := QPoly_isPosLeadRealRooted (m + 1) k
    rcases isCoprime_and_brandenInterlaces_QPoly_C_lam (m + 1) k hlam with
      ⟨hC_pos, hbrand, hcop⟩
    have hint := hbrand.hasInterlacingRoots hQ.ne_zero hC_pos.ne_zero
    have hnd := hint.nodup_right_of_isCoprime hQ.ne_zero hC_pos.ne_zero hcop
    have hnp : C_lam.IsNonposRealRooted :=
      hC_pos.isNonposRealRooted_of_coeff_nonneg (coeff_C_lam_nonneg (m + 1) k hlam)
    refine ⟨hC_pos, hnd, fun r hr ↦ ?_⟩
    have hle := hnp.root_le_zero hr
    have hne : r ≠ 0 := fun h0 ↦ by
      have hev := (mem_roots hC_pos.ne_zero).mp hr
      rw [h0, IsRoot.def, C_lam_eval_zero] at hev
      norm_num at hev
    exact lt_of_le_of_ne hle hne

private lemma differentiable_aeval_complex (p : ℝ[X]) :
    Differentiable ℂ (fun z : ℂ ↦ aeval z p) := by
  have heq : (fun z : ℂ ↦ aeval z p) = fun z ↦ (p.map (algebraMap ℝ ℂ)).eval z := by
    funext z
    rw [aeval_def, eval₂_eq_eval_map]
  rw [heq]
  exact (p.map (algebraMap ℝ ℂ)).differentiable

private lemma aeval_complex_ne_zero_of_isPosLead {p : ℝ[X]} (hp : p.IsPosLeadRealRooted)
    {z : ℂ} (hz : 0 < z.im) : aeval z p ≠ 0 :=
  (isRealHyperbolic_iff_splits.mpr hp.splits).aeval_ne_zero_of_im_pos hp.ne_zero hz

/-- For `k ≥ 1`, `λ ≥ 0`, and `(a, λ) ≠ (0, 0)`, the ratio `N_\lambda / C_\lambda` is a Pick
function mapping the open upper half-plane holomorphically into itself. -/
theorem N_lam_div_C_lam_isPickFunction {a k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hne : a ≠ 0 ∨ lam ≠ 0) :
    let C_lam := HPoly a k + C lam * (HPoly (a + 1) k - HPoly a k)
    let N_lam := TOp (HPoly a k) + C lam * (HPoly (a + 1) k - HPoly a k)
    IsPickFunction (fun z : ℂ ↦ aeval z N_lam / aeval z C_lam) := by
  intro C_lam N_lam
  have hC_pos : C_lam.IsPosLeadRealRooted :=
    (C_lam_isPosLeadRealRooted_and_roots hk hlam).1
  refine (isPickFunction_iff _).mpr ⟨?_, ?_⟩
  · exact (differentiable_aeval_complex N_lam).differentiableOn.div
      (differentiable_aeval_complex C_lam).differentiableOn
      fun z hz ↦ aeval_complex_ne_zero_of_isPosLead hC_pos hz
  · intro z hz
    have hC_ne : aeval z C_lam ≠ 0 := aeval_complex_ne_zero_of_isPosLead hC_pos hz
    cases a with
    | zero =>
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (hne.resolve_left (by simp)).symm
      have hC_eq : C_lam = 1 + C (lam * (k : ℝ)) * X := by
        dsimp only [C_lam]
        rw [HPoly_zero_eq, HPoly_one_eq hk, add_sub_cancel_left, ← mul_assoc, ← C_mul]
      have hN_eq : N_lam = C (lam * (k : ℝ)) * X := by
        dsimp only [N_lam]
        rw [TOp_HPoly_zero_eq, HPoly_zero_eq, HPoly_one_eq hk, add_sub_cancel_left, zero_add,
          ← mul_assoc, ← C_mul]
      have hlk_pos : 0 < lam * (k : ℝ) := mul_pos hlam_pos (by positivity)
      set w : ℂ := ((lam * (k : ℝ) : ℝ) : ℂ) * z
      have hw_im : 0 < w.im := by
        simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hlk_pos hz
      have hdiv : aeval z N_lam / aeval z C_lam = 1 - (1 + w)⁻¹ := by
        have h1w : 1 + w ≠ 0 := by
          intro h0
          have him := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him
          linarith
        have hC_eval : aeval z C_lam = 1 + w := by
          simp [hC_eq, w]
        have hN_eval : aeval z N_lam = w := by
          simp [hN_eq, w]
        rw [hC_eval, hN_eval]
        field_simp [h1w]
        ring
      rw [hdiv, Complex.sub_im, Complex.one_im, Complex.inv_im, Complex.add_im, Complex.one_im,
        zero_add, zero_sub, neg_div, neg_neg]
      exact div_pos hw_im (Complex.normSq_pos.mpr fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him
        linarith)
    | succ m =>
      have ha : 1 ≤ m + 1 := Nat.succ_pos m
      set Q := QPoly (m + 1) k
      have hQ := QPoly_isPosLeadRealRooted (m + 1) k
      rcases isCoprime_and_brandenInterlaces_QPoly_C_lam (m + 1) k hlam with
        ⟨_, hbrand, hcop⟩
      have hN_sub : N_lam = C_lam - Q := by
        dsimp only [N_lam, C_lam, Q]
        rw [TOp_HPoly_eq_X_mul_derivative (m + 1) k,
          HPoly_eq_QPoly_add_X_mul_derivative (m + 1) k]
        ring
      have hdiv : aeval z N_lam / aeval z C_lam = 1 - aeval z Q / aeval z C_lam := by
        rw [hN_sub, map_sub, sub_div, div_self hC_ne]
      rw [hdiv, Complex.sub_im, Complex.one_im, zero_sub, Left.neg_pos_iff]
      refine lt_of_le_of_ne (im_div_nonpos_of_brandenInterlaces hQ hC_pos hbrand hz) ?_
      intro him0
      set q : ℂ := aeval z Q / aeval z C_lam
      have hqre : (q.re : ℂ) = q := Complex.ext rfl (by simp [q, him0])
      set L : ℝ[X] := C (1 : ℝ) * Q + C (-q.re) * C_lam
      have hL_splits : L.Splits :=
        splits_linearCombination_of_brandenInterlaces hQ hC_pos hbrand 1 (-q.re)
      have hL_ne : L ≠ 0 := by
        intro h0
        have hQ_eq : Q = C q.re * C_lam := by
          have h1 : Q - C q.re * C_lam = 0 := by
            simpa [L, sub_eq_add_neg, map_neg] using h0
          exact sub_eq_zero.mp h1
        have hunit : IsUnit C_lam := by
          rcases hcop with ⟨u, v, huv⟩
          have huv' : u * Q + v * C_lam = 1 := huv
          exact isUnit_iff_exists_inv.mpr ⟨u * C q.re + v, by rw [← huv', hQ_eq]; ring⟩
        have hdeg0 : C_lam.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
        dsimp only [C_lam] at hdeg0
        have hdeg_le := (hbrand.natDegree_eq_or_succ hQ.ne_zero hC_pos.ne_zero)
        have hQ_deg : 1 ≤ (QPoly (m + 1) k).natDegree := by
          rw [QPoly_natDegree]
          exact le_min ha hk
        rcases hdeg_le with h | h <;> omega
      have hL_eval : aeval z L = 0 := by
        simp only [L, map_add, map_mul, aeval_C, Complex.coe_algebraMap, map_one, one_mul,
          Complex.ofReal_neg, hqre]
        have hq_mul : q * aeval z C_lam = aeval z Q := div_mul_cancel₀ _ hC_ne
        rw [neg_mul, ← hq_mul, add_neg_cancel]
      exact (isRealHyperbolic_iff_splits.mpr hL_splits).aeval_ne_zero_of_im_pos hL_ne hz hL_eval

/-- At `(a, λ) = (0, 0)`, the ratio `N_0 / C_0` vanishes identically on `ℂ`. -/
theorem N_zero_div_C_zero_eq_zero (k : ℕ) (z : ℂ) :
    let C_0 := HPoly 0 k + C 0 * (HPoly 1 k - HPoly 0 k)
    let N_0 := TOp (HPoly 0 k) + C 0 * (HPoly 1 k - HPoly 0 k)
    aeval z N_0 / aeval z C_0 = 0 := by
  intro C_0 N_0
  have hN0 : N_0 = 0 := by simp [N_0, TOp_HPoly_zero_eq]
  simp [hN0]

/-! ### Rank-One Bivariate Pencil Real Stability -/

private lemma mvPolynomial_aeval_polynomial_aeval_zero (p : ℝ[X]) (u v : ℂ) :
    MvPolynomial.aeval ![u, v]
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) p) =
      Polynomial.aeval u p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp

private lemma mvPolynomial_aeval_polynomial_aeval_one (p : ℝ[X]) (u v : ℂ) :
    MvPolynomial.aeval ![u, v]
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) p) =
      Polynomial.aeval v p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp

/-- Real stability of the rank-one bivariate pencil
`A(u) C_\lambda(v) - \eta (T A)(u) N_\lambda(v)` for `n ≥ 1`, `k ≥ 1`, `s ≤ n - 1`, and
`λ ≥ 0`. -/
theorem isRealStableBivariate_rankOnePencil {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : s ≤ n - 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    let A := HPoly n k
    let B := HPoly s k
    let Delta := HPoly (s + 1) k - HPoly s k
    let C_lam := B + C lam * Delta
    let N_lam := TOp B + C lam * Delta
    let eta : ℝ := ((k : ℝ) + 1) * ((s : ℝ) + 1) / ((n : ℝ) * k)
    IsRealStableBivariate
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) A *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) C_lam -
        MvPolynomial.C eta *
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp A) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) N_lam)) := by
  intro A B Delta C_lam N_lam eta
  rw [isRealStableBivariate_iff]
  intro u v hu hv hzero
  simp only [map_sub, map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap,
    mvPolynomial_aeval_polynomial_aeval_zero, mvPolynomial_aeval_polynomial_aeval_one] at hzero
  have hA_pos : A.IsPosLeadRealRooted := by
    simpa only [A, C_0, zero_mul, add_zero] using
      (C_lam_isPosLeadRealRooted_and_roots (a := n) hk le_rfl).1
  have hA_ne : aeval u A ≠ 0 := aeval_complex_ne_zero_of_isPosLead hA_pos hu
  have hC_pos : C_lam.IsPosLeadRealRooted :=
    (C_lam_isPosLeadRealRooted_and_roots hk hlam).1
  have hC_ne : aeval v C_lam ≠ 0 := aeval_complex_ne_zero_of_isPosLead hC_pos hv
  by_cases h00 : s = 0 ∧ lam = 0
  · rcases h00 with ⟨rfl, rfl⟩
    have hN0 : aeval v N_lam / aeval v C_lam = 0 := N_zero_div_C_zero_eq_zero k v
    have hNv : aeval v N_lam = 0 := (div_eq_zero_iff.mp hN0).resolve_right hC_ne
    rw [hNv, mul_zero, mul_zero, sub_zero] at hzero
    exact mul_ne_zero hA_ne hC_ne hzero
  · have hne : s ≠ 0 ∨ lam ≠ 0 := not_and_or.mp h00
    have hR1_pick : IsPickFunction (fun z : ℂ ↦ aeval z (TOp A) / aeval z A) := by
      simpa only [A, C_0, zero_mul, add_zero] using
        N_lam_div_C_lam_isPickFunction (a := n) hk le_rfl (Or.inl (by omega))
    have hR2_pick : IsPickFunction (fun z : ℂ ↦ aeval z N_lam / aeval z C_lam) :=
      N_lam_div_C_lam_isPickFunction hk hlam hne
    set r₁ : ℂ := aeval u (TOp A) / aeval u A
    set r₂ : ℂ := aeval v N_lam / aeval v C_lam
    have hr1_im : 0 < r₁.im := hR1_pick.im_pos hu
    have hr2_im : 0 < r₂.im := hR2_pick.im_pos hv
    have heta_pos : 0 < eta := by
      dsimp only [eta]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      positivity
    have hprod_eq : r₁ * r₂ = ((eta⁻¹ : ℝ) : ℂ) := by
      have hnorm : 1 - (eta : ℂ) * (r₁ * r₂) = 0 := by
        dsimp only [r₁, r₂]
        field_simp [hA_ne, hC_ne]
        linear_combination hzero
      have h1 : (eta : ℂ) * (r₁ * r₂) = 1 := (sub_eq_zero.mp hnorm).symm
      have heta_c : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta_pos.ne'
      calc r₁ * r₂ = ((eta : ℂ)⁻¹ * (eta : ℂ)) * (r₁ * r₂) := by
              rw [inv_mul_cancel₀ heta_c, one_mul]
        _ = (eta : ℂ)⁻¹ * ((eta : ℂ) * (r₁ * r₂)) := by ring
        _ = ((eta⁻¹ : ℝ) : ℂ) := by rw [h1, mul_one, Complex.ofReal_inv]
    have hre := congrArg Complex.re hprod_eq
    have him := congrArg Complex.im hprod_eq
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hid : r₂.im * (r₁.re * r₂.re - r₁.im * r₂.im) =
        r₂.re * (r₁.re * r₂.im + r₁.im * r₂.re) - r₁.im * (r₂.re ^ 2 + r₂.im ^ 2) := by ring
    rw [hre, him, mul_zero, zero_sub] at hid
    have hlhs : 0 < r₂.im * eta⁻¹ := mul_pos hr2_im (inv_pos.mpr heta_pos)
    have hrhs : 0 ≤ r₁.im * (r₂.re ^ 2 + r₂.im ^ 2) :=
      mul_nonneg hr1_im.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith

end Papers.arxiv_2609_25717

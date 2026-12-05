module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_18789.SimplexGeometry

/-!
# Explicit Quantitative Bounds for Regular Unit Simplices (`arXiv:2601.18789v1`)

This module establishes the explicit quantitative parameter bounds used in the regular simplex
clique-factor theorem, the $S_r$-averaging $H$-factor reduction, and the Cauchy–Schwarz deduction
of balanced $k$-edge-colorings from unit-sphere balance in Agnijo Banerjee and Lawrence Hollom,
*Uniformly balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`).
All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18789.simplex_eta_const_le`:
  bound $4 r m^2 (4 m r (8 d r)^d)^m \le (8 d r)^{3 d^2}$ for $1 \le m \le d$ and $2 \le r$.
* `Papers.arxiv_2601_18789.simplex_clique_const_le`:
  explicit clique-factor constant bound
  $8(r - 1)^2 ((8 d r)^{3 d^2})^{|X|} (8 d r)^d \le (8 d r)^{(8 d r)^{d + 1} - 1}$ for $d \ge 1$,
  $r \ge 2$, and $|X| \le (4 r)^{d + 1}$.
* `Papers.arxiv_2601_18789.simplex_hfactor_error_le`,
  `Papers.arxiv_2601_18789.simplex_hfactor_const_le`:
  explicit $S_r$-averaging error bound $2(d + 1)^{\binom{r}{2}} r! \binom{r}{2} \le
  2(d + 1)^{r^2} r^{r + 2}$ and combined $H$-factor constant bound
  $(8 d r)^{(8 d r)^{d + 1} - 1} + 2(d + 1)^{r^2} r^{r + 2} \le (8 d r)^{(8 d r)^{d + 1}}$.
* `Papers.arxiv_2601_18789.deduction_const_le`,
  `Papers.arxiv_2601_18789.deduction_cauchy_schwarz_bound`,
  `Papers.arxiv_2601_18789.deduction_l1_bound_of_regularUnitSimplex`:
  constant transition from $d = k - 1$ to $(8 k r)^{(8 k r)^k}$ and $\ell_1$ discrepancy bound
  from regular unit simplex norm bounds.

## Source correspondence

`main.tex` (`arXiv:2601.18789v1`):
* :
  `deduction_cauchy_schwarz_bound`, `deduction_l1_bound_of_regularUnitSimplex`,
  `deduction_const_le`.
* :
  `simplex_eta_const_le`, `simplex_clique_const_le`.
* :
  `simplex_hfactor_error_le`, `simplex_hfactor_const_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2601_18789

/-- Helper: `d + 3 ≤ 8 ^ (d + 1)` for all `d : ℕ`. -/
private theorem add_three_le_eight_pow_succ (d : ℕ) : d + 3 ≤ 8 ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 + 3 = (k + 3) + 1 := by omega
      _ ≤ 8 ^ (k + 1) + 1 := Nat.add_le_add_right ih 1
      _ ≤ 8 ^ (k + 1) * 8 := by omega
      _ = 8 ^ (k + 1 + 1) := (pow_succ _ _).symm

/-- Explicit upper bound on the hyperplane-jump amplification factor in the regular simplex case
(`1 ≤ m ≤ d`, `2 ≤ r`). -/
theorem simplex_eta_const_le {d m r : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) (hr : 2 ≤ r) :
    4 * (r : ℝ) * (m : ℝ) ^ 2 * (4 * (m : ℝ) * r * ((8 * (d : ℝ) * r) ^ d)) ^ m ≤
      (8 * (d : ℝ) * r) ^ (3 * d ^ 2) := by
  rcases eq_or_lt_of_le (hm.trans hmd) with hd1 | hd2
  · have hd_eq : d = 1 := hd1.symm
    have hm_eq : m = 1 := by omega
    subst hd_eq hm_eq
    have hr3 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc 4 * (r : ℝ) * ((1 : ℕ) : ℝ) ^ 2 *
          (4 * ((1 : ℕ) : ℝ) * r * ((8 * ((1 : ℕ) : ℝ) * r) ^ 1)) ^ 1
        = 128 * (r : ℝ) ^ 3 := by push_cast; ring
      _ ≤ 512 * (r : ℝ) ^ 3 := by linarith
      _ = (8 * ((1 : ℕ) : ℝ) * r) ^ (3 * 1 ^ 2) := by push_cast; ring
  · have hd_ge : 2 ≤ d := hd2
    let M : ℝ := 8 * (d : ℝ) * r
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge
    have hmR : (m : ℝ) ≤ d := by exact_mod_cast hmd
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hM_ge : (32 : ℝ) ≤ M := by dsimp [M]; nlinarith
    have hM_one : 1 ≤ M := by linarith
    have hfirst : 4 * (r : ℝ) * (m : ℝ) ^ 2 ≤ M ^ 2 := by
      have hm2 : (m : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hmR 2
      have hr2 : 4 * (r : ℝ) ≤ 64 * (r : ℝ) ^ 2 := by nlinarith
      calc 4 * (r : ℝ) * (m : ℝ) ^ 2
          ≤ (64 * (r : ℝ) ^ 2) * (d : ℝ) ^ 2 :=
            mul_le_mul hr2 hm2 (sq_nonneg _) (by positivity)
        _ = M ^ 2 := by dsimp [M]; ring
    have hbase : 4 * (m : ℝ) * r * M ^ d ≤ M ^ (d + 1) := by
      have h4mr : 4 * (m : ℝ) * r ≤ M := by dsimp [M]; nlinarith
      calc 4 * (m : ℝ) * r * M ^ d
          ≤ M * M ^ d := mul_le_mul_of_nonneg_right h4mr (by positivity)
        _ = M ^ (d + 1) := (pow_succ' M d).symm
    have hpow : (4 * (m : ℝ) * r * M ^ d) ^ m ≤ M ^ ((d + 1) * d) := by
      calc (4 * (m : ℝ) * r * M ^ d) ^ m
          ≤ (M ^ (d + 1)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ = M ^ ((d + 1) * m) := (pow_mul M (d + 1) m).symm
        _ ≤ M ^ ((d + 1) * d) := pow_le_pow_right₀ hM_one (Nat.mul_le_mul_left _ hmd)
    have hexp : 2 + (d + 1) * d ≤ 3 * d ^ 2 := by nlinarith
    calc 4 * (r : ℝ) * (m : ℝ) ^ 2 * (4 * (m : ℝ) * r * M ^ d) ^ m
        ≤ M ^ 2 * M ^ ((d + 1) * d) :=
          mul_le_mul hfirst hpow (by positivity) (by positivity)
      _ = M ^ (2 + (d + 1) * d) := (pow_add M 2 ((d + 1) * d)).symm
      _ ≤ M ^ (3 * d ^ 2) := pow_le_pow_right₀ hM_one hexp

/-- Explicit clique-factor constant bound for all `d ≥ 1`, `r ≥ 2`, and
`Xcard ≤ (4 * r) ^ (d + 1)`. -/
theorem simplex_clique_const_le {d r Xcard : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hX : Xcard ≤ (4 * r) ^ (d + 1)) :
    8 * (r - 1 : ℝ) ^ 2 * ((8 * d * r : ℝ) ^ (3 * d ^ 2)) ^ Xcard * (8 * d * r : ℝ) ^ d ≤
      (8 * d * r : ℝ) ^ ((8 * d * r) ^ (d + 1) - 1) := by
  let M : ℝ := (8 * d * r : ℝ)
  have hM_ge : (16 : ℝ) ≤ M := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [M]
    nlinarith
  have hM_one : 1 ≤ M := by linarith
  have hfirst : 8 * (r - 1 : ℝ) ^ 2 ≤ M ^ 2 := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hsq : (r - 1 : ℝ) ^ 2 ≤ (d * r : ℝ) ^ 2 := by
      have : r - 1 ≤ (d : ℝ) * r := by nlinarith
      nlinarith
    dsimp [M]
    calc 8 * (r - 1 : ℝ) ^ 2 ≤ 64 * (d * r : ℝ) ^ 2 := by nlinarith
      _ = (8 * d * r : ℝ) ^ 2 := by ring
  have hpowX : ((8 * d * r : ℝ) ^ (3 * d ^ 2)) ^ Xcard ≤ M ^ (3 * d ^ 2 * (4 * r) ^ (d + 1)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hM_one (Nat.mul_le_mul_left _ hX)
  have hexp : 2 + 3 * d ^ 2 * (4 * r) ^ (d + 1) + d ≤ (8 * d * r) ^ (d + 1) - 1 := by
    have h4d2 : 4 * d ^ 2 ≤ (2 * d) ^ (d + 1) := by
      have h2d : 1 ≤ 2 * d := by omega
      calc 4 * d ^ 2 = (2 * d) ^ 2 := by ring
        _ ≤ (2 * d) ^ (d + 1) := Nat.pow_le_pow_right h2d (by omega)
    have h4r : 8 ^ (d + 1) ≤ (4 * r) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    have hd3 : d + 3 ≤ d ^ 2 * (4 * r) ^ (d + 1) := by
      have h1 : d + 3 ≤ 8 ^ (d + 1) := add_three_le_eight_pow_succ d
      have h2 : 8 ^ (d + 1) ≤ d ^ 2 * (4 * r) ^ (d + 1) := by
        calc 8 ^ (d + 1) = 1 * 8 ^ (d + 1) := (one_mul _).symm
          _ ≤ d ^ 2 * (4 * r) ^ (d + 1) := Nat.mul_le_mul (Nat.one_le_pow 2 d hd) h4r
      omega
    have hsplit : (8 * d * r) ^ (d + 1) = (2 * d) ^ (d + 1) * (4 * r) ^ (d + 1) := by
      rw [← mul_pow]
      congr 1
      ring
    have hmul : 3 * d ^ 2 * (4 * r) ^ (d + 1) + d ^ 2 * (4 * r) ^ (d + 1) ≤
        (8 * d * r) ^ (d + 1) := by
      rw [← add_mul, hsplit]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  calc 8 * (r - 1 : ℝ) ^ 2 * ((8 * d * r : ℝ) ^ (3 * d ^ 2)) ^ Xcard * (8 * d * r : ℝ) ^ d
      ≤ M ^ 2 * M ^ (3 * d ^ 2 * (4 * r) ^ (d + 1)) * M ^ d := by
        gcongr
    _ = M ^ (2 + 3 * d ^ 2 * (4 * r) ^ (d + 1) + d) := by
        rw [← pow_add, ← pow_add]
    _ ≤ M ^ ((8 * d * r) ^ (d + 1) - 1) := pow_le_pow_right₀ hM_one hexp

/-- Upper bound on the $S_r$-averaging remainder term in the regular simplex case
(`1 ≤ d`, `2 ≤ r`). -/
theorem simplex_hfactor_error_le {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    2 * ((d + 1 : ℝ) ^ (r.choose 2)) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) ≤
      2 * (d + 1 : ℝ) ^ (r ^ 2) * (r : ℝ) ^ (r + 2) := by
  have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hchoose : r.choose 2 ≤ r ^ 2 := by
    rw [Nat.choose_two_right]
    calc r * (r - 1) / 2 ≤ r * (r - 1) := Nat.div_le_self _ _
      _ ≤ r * r := Nat.mul_le_mul_left r (by omega)
      _ = r ^ 2 := (sq r).symm
  have hpow_d : (d + 1 : ℝ) ^ (r.choose 2) ≤ (d + 1 : ℝ) ^ (r ^ 2) :=
    pow_le_pow_right₀ hd1 hchoose
  have hfact_nat : r.factorial * r.choose 2 ≤ r ^ (r + 2) := by
    calc r.factorial * r.choose 2
        ≤ r ^ r * r ^ 2 := Nat.mul_le_mul (Nat.factorial_le_pow r) hchoose
      _ = r ^ (r + 2) := (pow_add r r 2).symm
  have hfact : (Nat.factorial r : ℝ) * (r.choose 2 : ℝ) ≤ (r : ℝ) ^ (r + 2) := by
    exact_mod_cast hfact_nat
  calc 2 * ((d + 1 : ℝ) ^ (r.choose 2)) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ)
      = 2 * ((d + 1 : ℝ) ^ (r.choose 2)) * ((Nat.factorial r : ℝ) * (r.choose 2 : ℝ)) := by ring
    _ ≤ 2 * ((d + 1 : ℝ) ^ (r ^ 2)) * ((r : ℝ) ^ (r + 2)) := by gcongr
    _ = 2 * (d + 1 : ℝ) ^ (r ^ 2) * (r : ℝ) ^ (r + 2) := by ring

/-- Explicit `H`-factor constant bound for all `d ≥ 1` and `r ≥ 2`. -/
theorem simplex_hfactor_const_le {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    (8 * d * r : ℝ) ^ ((8 * d * r) ^ (d + 1) - 1) + 2 * (d + 1 : ℝ) ^ (r ^ 2) * (r : ℝ) ^ (r + 2) ≤
      (8 * d * r : ℝ) ^ ((8 * d * r) ^ (d + 1)) := by
  let M : ℝ := (8 * d * r : ℝ)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hM_ge : (16 : ℝ) ≤ M := by dsimp [M]; nlinarith
  have hM_one : 1 ≤ M := by linarith
  have h2M : (2 : ℝ) ≤ M := by linarith
  have hd1M : (d + 1 : ℝ) ≤ M := by dsimp [M]; nlinarith
  have hrM : (r : ℝ) ≤ M := by dsimp [M]; nlinarith
  have hA_pos : 1 ≤ (8 * d * r) ^ (d + 1) := Nat.one_le_pow _ _ (by nlinarith)
  let A : ℕ := (8 * d * r) ^ (d + 1) - 1
  have hA_succ : A + 1 = (8 * d * r) ^ (d + 1) := Nat.sub_add_cancel hA_pos
  have hexp : r ^ 2 + r + 3 ≤ A := by
    have hr2 : r + 3 ≤ 2 * r ^ 2 := by nlinarith
    have h64 : 64 * r ^ 2 ≤ (8 * d * r) ^ (d + 1) := by
      have h8r : 8 * r ≤ 8 * d * r := by nlinarith
      calc 64 * r ^ 2 = (8 * r) ^ 2 := by ring
        _ ≤ (8 * d * r) ^ 2 := Nat.pow_le_pow_left h8r 2
        _ ≤ (8 * d * r) ^ (d + 1) := Nat.pow_le_pow_right (by nlinarith) (by omega)
    have hr2_pos : 4 ≤ r ^ 2 := by nlinarith
    omega
  have hsecond : 2 * (d + 1 : ℝ) ^ (r ^ 2) * (r : ℝ) ^ (r + 2) ≤ M ^ A := by
    calc 2 * (d + 1 : ℝ) ^ (r ^ 2) * (r : ℝ) ^ (r + 2)
        ≤ M * M ^ (r ^ 2) * M ^ (r + 2) := by gcongr
      _ = M ^ (1 + r ^ 2 + (r + 2)) := by
          nth_rw 1 [← pow_one M]
          rw [← pow_add, ← pow_add]
      _ = M ^ (r ^ 2 + r + 3) := by ring_nf
      _ ≤ M ^ A := pow_le_pow_right₀ hM_one hexp
  calc M ^ A + 2 * (d + 1 : ℝ) ^ (r ^ 2) * (r : ℝ) ^ (r + 2)
      ≤ M ^ A + M ^ A := by gcongr
    _ = 2 * M ^ A := by ring
    _ ≤ M * M ^ A := mul_le_mul_of_nonneg_right h2M (by positivity)
    _ = M ^ (A + 1) := (pow_succ' M A).symm
    _ = M ^ ((8 * d * r) ^ (d + 1)) := by rw [hA_succ]

/-- Explicit constant transition from `d = k - 1` to the `k`-coloring theorem (`k ≥ 2`, `r ≥ 2`). -/
theorem deduction_const_le {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Real.sqrt (k - 1 : ℝ) * (8 * (k - 1 : ℝ) * r) ^ ((8 * (k - 1) * r) ^ k) ≤
      (8 * (k : ℝ) * r) ^ ((8 * k * r) ^ k) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let M : ℝ := 8 * (k : ℝ) * r
  have hM_ge : (32 : ℝ) ≤ M := by dsimp [M]; nlinarith
  have hsqrt : Real.sqrt (k - 1 : ℝ) ≤ M := by
    have h1 : Real.sqrt (k - 1 : ℝ) ≤ (k - 1 : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k - 1 := by linarith
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : (k - 1 : ℝ) ≤ M := by dsimp [M]; nlinarith
    exact h1.trans h2
  have hbase : 8 * (k - 1 : ℝ) * r ≤ M := by dsimp [M]; nlinarith
  have hbase_nn : 0 ≤ 8 * (k - 1 : ℝ) * r := by nlinarith
  have hexp : (8 * (k - 1) * r) ^ k + 1 ≤ (8 * k * r) ^ k := by
    have hlt : 8 * (k - 1) * r < 8 * k * r := by
      have hklt : k - 1 < k := by omega
      gcongr
    exact Nat.pow_lt_pow_left hlt (by omega)
  calc Real.sqrt (k - 1 : ℝ) * (8 * (k - 1 : ℝ) * r) ^ ((8 * (k - 1) * r) ^ k)
      ≤ M * M ^ ((8 * (k - 1) * r) ^ k) := by gcongr
    _ = M ^ ((8 * (k - 1) * r) ^ k + 1) := (pow_succ' M _).symm
    _ ≤ M ^ ((8 * k * r) ^ k) := pow_le_pow_right₀ (by linarith) hexp

/-- Cauchy–Schwarz step in the deduction of balanced `k`-colorings from unit-sphere balance
(`k ≥ 2`). -/
theorem deduction_cauchy_schwarz_bound {k : ℕ} (hk : 2 ≤ k) (b : Fin k → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsq : (1 + (k - 1 : ℝ)⁻¹) * ∑ i, b i ^ 2 ≤ C ^ 2) :
    ∑ i, |b i| ≤ Real.sqrt (k - 1 : ℝ) * C := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hcs : (∑ i : Fin k, |b i|) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, b i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |b i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hk_eq : (k : ℝ) = ((k : ℝ) - 1) * (1 + ((k : ℝ) - 1)⁻¹) := by
    field_simp
    ring
  have hprod : (∑ i : Fin k, |b i|) ^ 2 ≤ (Real.sqrt (k - 1 : ℝ) * C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk1_pos.le]
    calc (∑ i : Fin k, |b i|) ^ 2
        ≤ (k : ℝ) * ∑ i : Fin k, b i ^ 2 := hcs
      _ = ((k : ℝ) - 1) * ((1 + ((k : ℝ) - 1)⁻¹) * ∑ i : Fin k, b i ^ 2) := by
          nth_rw 1 [hk_eq]
          rw [mul_assoc]
      _ ≤ ((k : ℝ) - 1) * C ^ 2 := mul_le_mul_of_nonneg_left hsq hk1_pos.le
  have hrhs_nn : 0 ≤ Real.sqrt (k - 1 : ℝ) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (b i)]

/-- Full `ℓ¹` deviation bound from a zero-sum linear combination of regular unit simplex vertices
(`k ≥ 2`). -/
theorem deduction_l1_bound_of_regularUnitSimplex {k : ℕ} (hk : 2 ≤ k)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - 1))) (k - 1)}
    (hs : IsRegularUnitSimplex s) (b : Fin k → ℝ) (hb : ∑ i, b i = 0) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ‖∑ i : Fin k, b i • s.points (Fin.cast (by omega) i)‖ ≤ C) :
    ∑ i, |b i| ≤ Real.sqrt (k - 1 : ℝ) * C := by
  have : NeZero (k - 1) := ⟨by omega⟩
  let e : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
  let b' : Fin ((k - 1) + 1) → ℝ := b ∘ e.symm
  have hb' : ∑ i, b' i = 0 := by
    simpa [b'] using (Equiv.sum_comp e.symm b).trans hb
  have hsum_eq : ∑ i : Fin k, b i • s.points (Fin.cast (by omega) i) =
      ∑ i : Fin ((k - 1) + 1), b' i • s.points i := by
    rw [← Equiv.sum_comp e (fun i ↦ b' i • s.points i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b', e]
  have hsq_norm : (1 + ((k - 1 : ℕ) : ℝ)⁻¹) * ∑ i, b i ^ 2 ≤ C ^ 2 := by
    have h1 : ‖∑ i : Fin ((k - 1) + 1), b' i • s.points i‖ ^ 2 ≤ C ^ 2 := by
      rw [← hsum_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [← real_inner_self_eq_norm_sq, inner_sum_smul_regularUnitSimplex hs hb'] at h1
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_pred (by omega)
    have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoef : (((k - 1 : ℕ) : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) = 1 + ((k - 1 : ℕ) : ℝ)⁻¹ := by
      field_simp
    have hsum_sq : ∑ i : Fin ((k - 1) + 1), b' i * b' i = ∑ i : Fin k, b i ^ 2 := by
      rw [← Equiv.sum_comp e (fun i ↦ b' i * b' i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [b', sq]
    rw [hcoef, hsum_sq] at h1
    exact h1
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_pred (by omega)
  rw [hk_sub] at hsq_norm
  exact deduction_cauchy_schwarz_bound hk b hC hsq_norm

end Papers.arxiv_2601_18789

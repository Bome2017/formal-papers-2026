module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Vieta jumping and small
   norms in quadratic number fields", arXiv:2601.15229, https://arxiv.org/abs/2601.15229.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15229.SmallNorms

import Mathlib.Tactic

/-!
# Elements of Small Norm for $m = n^2 + 2$

Formalization under standard Lean axioms of Proposition `\label{th5}` in Section 4 of Franz
Lemmermeyer, *Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 846–892).

We establish the small-norm table for $n - 1 + \sqrt{m}$, $n + \sqrt{m}$, and $n + 1 + \sqrt{m}$,
a concrete Case 2 witness attaining $|N(\xi\delta)| = 4n - 2$ ($n = 6, m = 38, \nu = 11$), and the
classification theorem for $|x^2 - (n^2 + 2) y^2| = \nu$ with $\nu < 2n + 1$ and $n \ge 5$.

## Main declarations

- `Papers.arxiv_2601_15229.prop_th5_small_norm_table`: norms of $n - 1 + \sqrt{m}$,
  $n + \sqrt{m}$, and $n + 1 + \sqrt{m}$ for $m = n^2 + 2$.
- `Papers.arxiv_2601_15229.prop_th5_case2_witness`: explicit $n = 6, m = 38, \nu = 11$ witness
  in Case 2 of Proposition `\label{th5}` with $|N(\xi\delta)| = 22 = 4n - 2$.
- `Papers.arxiv_2601_15229.prop_th5`: small-norm classification for $m = n^2 + 2$ ($n \ge 5$) and
  $\nu < 2n + 1$, giving $\nu = 2n - 1$, `IsSquare ν`, or `IsSquare (2 * ν)`.

## Source correspondence

- Proposition `\label{th5}` & small-norm table (`vieta-buq.tex`, lines 846–892):
  `prop_th5_small_norm_table`, `prop_th5_case2_witness`, `prop_th5`.

## Formalization Notes

- Proposition `\label{th5}` (`vieta-buq.tex`, lines 847, 862, 875, 877, 888–889,
  `arXiv:2601.15229v1`): line 847 includes an unused variable $t$; line 862 prints
  $\delta = t + \sqrt{m}$ for $n + \sqrt{m}$; line 875 omits the factor $2$ in the denominator of
  the $|b|$ bound; line 877 writes "$b$ is a square" for "$\nu$ is a square"; and lines 888–889
  state "$a^2 - m b^2$ must be even (because $|N\xi\delta|$ is even), or $|N\xi\delta| \ge 2n - 1$",
  whereas $|N(\xi\delta)| = 2\nu$ is always even and at $\xi = 7 - \sqrt{38}$ ($n = 6, m = 38,
  \nu = 11$) one has $\xi\delta = 4 + \sqrt{38}$ with $|N(\xi\delta)| = 22 = 4n - 2 > 2n - 1$,
  yielding $\nu = 2n - 1$ (`prop_th5_case2_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### Proposition `\label{th5}`: small norms for `m = n^2 + 2` -/

/-- Small-norm table for $m = n^2 + 2$ in $\mathbb{Q}(\sqrt{m})$:
$N(n - 1 + \sqrt{m}) = -2n - 1$, $N(n + \sqrt{m}) = -2$, and $N(n + 1 + \sqrt{m}) = 2n - 1$. -/
theorem prop_th5_small_norm_table (n : ℤ) :
    let m : ℚ := (n : ℚ) ^ 2 + 2
    Algebra.norm ℚ (⟨(n : ℚ) - 1, 1⟩ : QuadraticAlgebra ℚ m 0) = -2 * n - 1 ∧
      Algebra.norm ℚ (⟨(n : ℚ), 1⟩ : QuadraticAlgebra ℚ m 0) = -2 ∧
      Algebra.norm ℚ (⟨(n : ℚ) + 1, 1⟩ : QuadraticAlgebra ℚ m 0) = 2 * n - 1 := by
  intro m
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [algebraNorm_quadraticAlgebra_eq]; dsimp [m]; ring

/-- Witness showing that Case 2 of Proposition `\label{th5}` can attain $|N(\xi\delta)| = 4n - 2$
(yielding $\nu = 2n - 1$): for $n = 6, m = 38, \nu = 11$, the element $\xi = 7 - \sqrt{38}$ lies in
the Case 2 interval and $\xi \delta = 4 + \sqrt{38}$ has $|N(\xi\delta)| = 22 = 4n - 2 > 2n - 1$. -/
theorem prop_th5_case2_witness :
    let m : ℚ := 38
    let hm : 0 ≤ m := by norm_num
    let ξ : QuadraticAlgebra ℚ m 0 := ⟨7, -1⟩
    let δ : QuadraticAlgebra ℚ m 0 := ⟨6, 1⟩
    let ε : QuadraticAlgebra ℚ m 0 := ⟨37, 6⟩
    let epsR : ℝ := realEmbedPos m hm ε
    let νR : ℝ := |(Algebra.norm ℚ ξ : ℝ)|
    |Algebra.norm ℚ ξ| = 11 ∧
      |Algebra.norm ℚ (ξ * δ)| = 22 ∧
      ξ * δ = ⟨4, 1⟩ ∧
      Real.sqrt (νR * Real.sqrt epsR) / epsR ≤ |realEmbedPos m hm ξ| ∧
      |realEmbedPos m hm ξ| < Real.sqrt (νR / Real.sqrt epsR) := by
  intro m hm ξ δ ε epsR νR
  have hnorm_ξ : Algebra.norm ℚ ξ = 11 := by
    rw [algebraNorm_quadraticAlgebra_eq]; dsimp [ξ, m]; norm_num
  have hnorm_ξδ : Algebra.norm ℚ (ξ * δ) = -22 := by
    rw [map_mul, hnorm_ξ, algebraNorm_quadraticAlgebra_eq]; dsimp [δ, m]; norm_num
  have hprod_ξδ : ξ * δ = ⟨4, 1⟩ := by
    ext
    · rw [QuadraticAlgebra.re_mul]; dsimp [ξ, δ, m]; norm_num
    · rw [QuadraticAlgebra.im_mul]; dsimp [ξ, δ, m]; norm_num
  have hsqrt38_lt : Real.sqrt 38 < 62 / 10 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt38_gt : (61 / 10 : ℝ) < Real.sqrt 38 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hξ_pos : 0 < realEmbedPos m hm ξ := by
    dsimp [ξ, m]; rw [realEmbedPos_apply]; dsimp; norm_num; linarith
  have hξ_val : realEmbedPos m hm ξ = 7 - Real.sqrt 38 := by
    dsimp [ξ, m]; rw [realEmbedPos_apply]; dsimp; norm_num; ring
  have hνR_val : νR = 11 := by dsimp [νR]; rw [hnorm_ξ]; norm_num
  refine ⟨by rw [hnorm_ξ]; norm_num, by rw [hnorm_ξδ]; norm_num, hprod_ξδ, ?_, ?_⟩
  · have heps_gt : (73 : ℝ) < epsR := by
      dsimp [epsR, ε, m]; rw [realEmbedPos_apply]; dsimp; norm_num; linarith
    have heps_pos : 0 < epsR := by linarith
    rw [abs_of_pos hξ_pos, hξ_val, hνR_val, div_le_iff₀ heps_pos]
    have hsqrt_eps_gt : (8 : ℝ) < Real.sqrt epsR :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hnum_lt : Real.sqrt (11 * Real.sqrt epsR) < 73 * (8 / 10) := by
      have h1 : Real.sqrt epsR < 9 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by
          dsimp [epsR, ε, m]; rw [realEmbedPos_apply]; dsimp; norm_num; linarith)
      exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    nlinarith
  · have heps_lt : epsR < 75 := by
      dsimp [epsR, ε, m]; rw [realEmbedPos_apply]; dsimp; norm_num; linarith
    have hsqrt_eps_lt : Real.sqrt epsR < 9 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hsqrt_eps_pos : 0 < Real.sqrt epsR :=
      Real.sqrt_pos.mpr (by
        dsimp [epsR, ε, m]; rw [realEmbedPos_apply]; dsimp; norm_num; positivity)
    rw [abs_of_pos hξ_pos, hξ_val, hνR_val]
    have hdiv_gt : (1 : ℝ) < Real.sqrt (11 / Real.sqrt epsR) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hsqrt_eps_pos).mpr (by linarith))
    linarith

private lemma prop_th5_r_bound {n : ℕ} (hn : 5 ≤ n) {epsR : ℝ} (hu_gt : 1 < epsR)
    (hsum_eps : epsR + 1 / epsR = 2 * ((n : ℝ) ^ 2 + 1)) :
    let q := Real.sqrt epsR
    let r := Real.sqrt q
    (r + 1 / r) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) + 3 := by
  intro q r
  have heps_pos : 0 < epsR := zero_lt_one.trans hu_gt
  have hq_pos : 0 < q := Real.sqrt_pos.mpr heps_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq_pos.le
  have hq_cancel : q * (1 / q) = 1 := mul_one_div_cancel hq_pos.ne'
  have hq_sum_sq : (q + 1 / q) ^ 2 = 2 * (n : ℝ) ^ 2 + 4 := by
    calc
      (q + 1 / q) ^ 2 = q ^ 2 + 2 * (q * (1 / q)) + 1 / (q ^ 2) := by ring
      _ = epsR + 2 + 1 / epsR := by rw [Real.sq_sqrt heps_pos.le, hq_cancel]; ring
      _ = 2 * (n : ℝ) ^ 2 + 4 := by linarith
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_sum_lt : q + 1 / q < (3 / 2 : ℝ) * (n : ℝ) + 1 := by
    have hpos_sum : 0 ≤ q + 1 / q := by positivity
    have hsq_lt : (q + 1 / q) ^ 2 < ((3 / 2 : ℝ) * (n : ℝ) + 1) ^ 2 := by
      rw [hq_sum_sq]; nlinarith
    nlinarith
  have hr_cancel : r * (1 / r) = 1 := mul_one_div_cancel hr_pos.ne'
  calc
    (r + 1 / r) ^ 2 = r ^ 2 + 2 * (r * (1 / r)) + 1 / (r ^ 2) := by ring
    _ = q + 2 + 1 / q := by rw [hr2, hr_cancel]; ring
    _ < (3 / 2 : ℝ) * (n : ℝ) + 3 := by linarith

private lemma prop_th5_case1 {n : ℕ} (hn : 5 ≤ n) {ν : ℤ}
    (hν_lt : ν < 2 * (n : ℤ) + 1) {r : ℝ} (hνR_pos : 0 < (ν : ℝ)) (hr_pos : 0 < r)
    (hR_bound : (r + 1 / r) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) + 3)
    (α₁ : QuadraticAlgebra ℤ ((n : ℤ) ^ 2 + 2) 0) (hα₁_norm : |α₁.norm| = ν)
    (hlo : Real.sqrt (ν : ℝ) / r ≤ |realEmbedPos (((n : ℤ) ^ 2 + 2 : ℤ) : ℚ)
      (by have : (0 : ℤ) < (n : ℤ) ^ 2 + 2 := by nlinarith
          exact_mod_cast this.le) (zsqrtdToRatAlg ((n : ℤ) ^ 2 + 2) α₁)|)
    (hhi : |realEmbedPos (((n : ℤ) ^ 2 + 2 : ℤ) : ℚ)
      (by have : (0 : ℤ) < (n : ℤ) ^ 2 + 2 := by nlinarith
          exact_mod_cast this.le) (zsqrtdToRatAlg ((n : ℤ) ^ 2 + 2) α₁)| ≤ Real.sqrt (ν : ℝ) * r) :
    IsSquare ν := by
  let m : ℤ := (n : ℤ) ^ 2 + 2
  let ι := zsqrtdToRatAlg m
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  have hprod₁ : |realEmbedPos (m : ℚ) hmQ.le (ι α₁)| * |realEmbedNeg (m : ℚ) hmQ.le (ι α₁)| =
      (ν : ℝ) := by
    rw [← abs_mul, realEmbedPos_mul_realEmbedNeg, zsqrtdToRatAlg_norm, Rat.cast_intCast,
      ← Int.cast_abs, hα₁_norm]
  obtain ⟨_, _, hsq⟩ := cassels_coord_bounds hmQ (ι α₁) hνR_pos hr_pos hlo hhi hprod₁
  rw [zsqrtdToRatAlg_im] at hsq
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hνR_le : (ν : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show ν ≤ 2 * (n : ℤ) by omega)
  have hm_val : ((m : ℚ) : ℝ) = (n : ℝ) ^ 2 + 2 := by dsimp [m]; push_cast; ring
  have hsq' : 4 * ((n : ℝ) ^ 2 + 2) * (α₁.im : ℝ) ^ 2 ≤ (ν : ℝ) * (r + 1 / r) ^ 2 := by
    simpa [hm_val] using hsq
  have h1 : (ν : ℝ) * (r + 1 / r) ^ 2 < 2 * (n : ℝ) * ((3 / 2 : ℝ) * (n : ℝ) + 3) := by
    have hpos_r : 0 < (r + 1 / r) ^ 2 := by positivity
    nlinarith
  have him_lt : 4 * ((n : ℝ) ^ 2 + 2) * (α₁.im : ℝ) ^ 2 < 4 * ((n : ℝ) ^ 2 + 2) := by
    nlinarith
  have himZ : α₁.im = 0 := by
    have hm_posR : (0 : ℝ) < (n : ℝ) ^ 2 + 2 := by positivity
    have hlt1 : (α₁.im : ℝ) ^ 2 < 1 := by nlinarith
    have hlt1Z : α₁.im ^ 2 < 1 := by exact_mod_cast hlt1
    nlinarith [sq_nonneg α₁.im]
  rw [QuadraticAlgebra.norm_def, himZ] at hα₁_norm
  have ha2 : α₁.re * α₁.re + 0 * α₁.re * 0 - m * 0 * 0 = α₁.re ^ 2 := by ring
  rw [ha2, abs_sq] at hα₁_norm
  exact ⟨|α₁.re|, by rw [← hα₁_norm, sq, abs_mul_abs_self]⟩

private lemma prop_th5_case2_re_bound {n : ℕ} (hn : 5 ≤ n) {ν a : ℤ}
    (hν_lt : ν < 2 * (n : ℤ) + 1) (hab_eq : |a ^ 2 - ((n : ℤ) ^ 2 + 2)| = 2 * ν) :
    ν = 2 * (n : ℤ) - 1 ∨ IsSquare ν := by
  have hnZ : (5 : ℤ) ≤ n := by exact_mod_cast hn
  let k : ℕ := a.natAbs
  have ha_sq : a ^ 2 = (k : ℤ) ^ 2 := (Int.natAbs_sq a).symm
  rcases lt_trichotomy k (n - 2) with hk_lt | hk_eq0 | hk_gt
  · exfalso
    have hk_le : (k : ℤ) ≤ (n : ℤ) - 3 := by omega
    have hsq_le : a ^ 2 ≤ ((n : ℤ) - 3) ^ 2 := by
      rw [ha_sq]; nlinarith [Nat.cast_nonneg (α := ℤ) k]
    have hdiff : 6 * (n : ℤ) - 7 ≤ ((n : ℤ) ^ 2 + 2) - a ^ 2 := by nlinarith
    have habs : ((n : ℤ) ^ 2 + 2) - a ^ 2 = 2 * ν := by
      rw [← hab_eq, abs_of_nonpos (by linarith)]; ring
    omega
  · left
    have hk_cast : (k : ℤ) = (n : ℤ) - 2 := by omega
    rw [ha_sq, hk_cast] at hab_eq
    have hneg : ((n : ℤ) - 2) ^ 2 - ((n : ℤ) ^ 2 + 2) < 0 := by nlinarith
    rw [abs_of_neg hneg] at hab_eq
    linarith
  · right
    rcases lt_trichotomy k n with hk_lt2 | hk_eq_n | hk_gt2
    · exfalso
      have hk_eq : k = n - 1 := by omega
      have hk_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [ha_sq, hk_eq, hk_cast] at hab_eq
      have hneg : ((n : ℤ) - 1) ^ 2 - ((n : ℤ) ^ 2 + 2) < 0 := by nlinarith
      rw [abs_of_neg hneg] at hab_eq
      have hpar : 2 * (n : ℤ) + 1 = 2 * ν := by linear_combination hab_eq
      omega
    · rw [ha_sq, hk_eq_n] at hab_eq
      have : (n : ℤ) ^ 2 - ((n : ℤ) ^ 2 + 2) = -2 := by ring
      rw [this, abs_of_neg (by norm_num)] at hab_eq
      exact ⟨1, by omega⟩
    · exfalso
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_gt2) with hk_eq2 | hk_gt3
      · have hk_n1 : k = n + 1 := by omega
        rw [ha_sq, hk_n1] at hab_eq
        have hpos : 0 ≤ (((n + 1 : ℕ) : ℤ) ^ 2 - ((n : ℤ) ^ 2 + 2)) := by
          push_cast; nlinarith
        rw [abs_of_nonneg hpos] at hab_eq
        push_cast at hab_eq
        have hpar : 2 * (n : ℤ) - 1 = 2 * ν := by linear_combination hab_eq
        omega
      · have hk_ge : (n : ℤ) + 2 ≤ (k : ℤ) := by omega
        have hsq_ge : ((n : ℤ) + 2) ^ 2 ≤ a ^ 2 := by
          rw [ha_sq]; nlinarith [Nat.cast_nonneg (α := ℤ) k]
        have hdiff : 4 * (n : ℤ) + 2 ≤ a ^ 2 - ((n : ℤ) ^ 2 + 2) := by nlinarith
        have habs : a ^ 2 - ((n : ℤ) ^ 2 + 2) = 2 * ν := by
          rw [← hab_eq, abs_of_nonneg (by linarith)]
        omega

private lemma prop_th5_case2 {n : ℕ} (hn : 5 ≤ n) {ν : ℤ}
    (hν_lt : ν < 2 * (n : ℤ) + 1) {epsR r : ℝ} (hνR_pos : 0 < (ν : ℝ))
    (hr_pos : 0 < r) (hr4 : r ^ 4 = epsR)
    (hR_bound : (r + 1 / r) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) + 3)
    (α₁ : QuadraticAlgebra ℤ ((n : ℤ) ^ 2 + 2) 0) (hα₁_norm : |α₁.norm| = ν)
    (hlo₁ : Real.sqrt (ν : ℝ) / r ^ 3 ≤ |realEmbedPos (((n : ℤ) ^ 2 + 2 : ℤ) : ℚ)
      (by have : (0 : ℤ) < (n : ℤ) ^ 2 + 2 := by nlinarith
          exact_mod_cast this.le) (zsqrtdToRatAlg ((n : ℤ) ^ 2 + 2) α₁)|)
    (hhi₁ : |realEmbedPos (((n : ℤ) ^ 2 + 2 : ℤ) : ℚ)
      (by have : (0 : ℤ) < (n : ℤ) ^ 2 + 2 := by nlinarith
          exact_mod_cast this.le) (zsqrtdToRatAlg ((n : ℤ) ^ 2 + 2) α₁)| < Real.sqrt (ν : ℝ) / r)
    (hδ_sq_eq : (realEmbedPos (((n : ℤ) ^ 2 + 2 : ℤ) : ℚ)
      (by have : (0 : ℤ) < (n : ℤ) ^ 2 + 2 := by nlinarith
          exact_mod_cast this.le) (zsqrtdToRatAlg ((n : ℤ) ^ 2 + 2) ⟨n, 1⟩)) ^ 2 = 2 * epsR) :
    ν = 2 * (n : ℤ) - 1 ∨ IsSquare ν ∨ IsSquare (2 * ν) := by
  let m : ℤ := (n : ℤ) ^ 2 + 2
  let ι := zsqrtdToRatAlg m
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  let δ : QuadraticAlgebra ℤ m 0 := ⟨n, 1⟩
  let α₂ : QuadraticAlgebra ℤ m 0 := α₁ * δ
  have hδ_norm : δ.norm = -2 := by rw [QuadraticAlgebra.norm_def]; dsimp [δ, m]; ring
  have hα₂_norm : |α₂.norm| = 2 * ν := by
    dsimp [α₂]; rw [map_mul, hδ_norm, abs_mul, hα₁_norm]; norm_num; ring
  have hδ_pos : 0 < realEmbedPos (m : ℚ) hmQ.le (ι δ) := by
    rw [realEmbedPos_apply, zsqrtdToRatAlg_re, zsqrtdToRatAlg_im]; dsimp [δ]; push_cast
    positivity
  have hδ_val : realEmbedPos (m : ℚ) hmQ.le (ι δ) = Real.sqrt 2 * r ^ 2 := by
    have hsq_eq : (realEmbedPos (m : ℚ) hmQ.le (ι δ)) ^ 2 = (Real.sqrt 2 * r ^ 2) ^ 2 := by
      rw [hδ_sq_eq, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, hr4]
    have hrhs_pos : 0 < Real.sqrt 2 * r ^ 2 := by positivity
    have hdiff : (realEmbedPos (m : ℚ) hmQ.le (ι δ) - Real.sqrt 2 * r ^ 2) *
        (realEmbedPos (m : ℚ) hmQ.le (ι δ) + Real.sqrt 2 * r ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
  have hpos_α₂ : |realEmbedPos (m : ℚ) hmQ.le (ι α₂)| =
      |realEmbedPos (m : ℚ) hmQ.le (ι α₁)| * (Real.sqrt 2 * r ^ 2) := by
    have hmul_alg : ι α₂ = ι α₁ * ι δ := by dsimp [α₂]; exact map_mul _ _ _
    have hmul_real : realEmbedPos (m : ℚ) hmQ.le (ι α₂) =
        realEmbedPos (m : ℚ) hmQ.le (ι α₁) * realEmbedPos (m : ℚ) hmQ.le (ι δ) := by
      rw [hmul_alg, map_mul]
    have hr2_pos : 0 < Real.sqrt 2 * r ^ 2 := by positivity
    rw [hmul_real, abs_mul, hδ_val, abs_of_pos hr2_pos]
  have hlo₂ : Real.sqrt (2 * (ν : ℝ)) / r ≤ |realEmbedPos (m : ℚ) hmQ.le (ι α₂)| := by
    rw [hpos_α₂]
    have hmul := mul_le_mul_of_nonneg_right hlo₁ (by positivity : 0 ≤ Real.sqrt 2 * r ^ 2)
    have heq_lo :
        Real.sqrt (ν : ℝ) / r ^ 3 * (Real.sqrt 2 * r ^ 2) = Real.sqrt (2 * (ν : ℝ)) / r := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      calc
        Real.sqrt (ν : ℝ) / r ^ 3 * (Real.sqrt 2 * r ^ 2)
          = (Real.sqrt 2 * Real.sqrt (ν : ℝ) / r) * (r ^ 2 / r ^ 2) := by ring
        _ = Real.sqrt 2 * Real.sqrt (ν : ℝ) / r := by rw [div_self hr2_ne, mul_one]
    linarith
  have hhi₂ : |realEmbedPos (m : ℚ) hmQ.le (ι α₂)| ≤ Real.sqrt (2 * (ν : ℝ)) * r := by
    have hmul := mul_lt_mul_of_pos_right hhi₁ (by positivity : 0 < Real.sqrt 2 * r ^ 2)
    have heq_hi : Real.sqrt (ν : ℝ) / r * (Real.sqrt 2 * r ^ 2) = Real.sqrt (2 * (ν : ℝ)) * r := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      calc
        Real.sqrt (ν : ℝ) / r * (Real.sqrt 2 * r ^ 2)
          = (Real.sqrt 2 * Real.sqrt (ν : ℝ) * r) * (r / r) := by ring
        _ = Real.sqrt 2 * Real.sqrt (ν : ℝ) * r := by rw [div_self hr_ne, mul_one]
    rw [hpos_α₂]; linarith
  have hprod₂ : |realEmbedPos (m : ℚ) hmQ.le (ι α₂)| * |realEmbedNeg (m : ℚ) hmQ.le (ι α₂)| =
      2 * (ν : ℝ) := by
    rw [← abs_mul, realEmbedPos_mul_realEmbedNeg, zsqrtdToRatAlg_norm, Rat.cast_intCast,
      ← Int.cast_abs, hα₂_norm]
    push_cast; ring
  obtain ⟨_, _, hsq⟩ := cassels_coord_bounds hmQ (ι α₂) (by positivity) hr_pos hlo₂ hhi₂ hprod₂
  rw [zsqrtdToRatAlg_im] at hsq
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hνR_le : (ν : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show ν ≤ 2 * (n : ℤ) by omega)
  have hm_val : ((m : ℚ) : ℝ) = (n : ℝ) ^ 2 + 2 := by dsimp [m]; push_cast; ring
  have hsq' : 4 * ((n : ℝ) ^ 2 + 2) * (α₂.im : ℝ) ^ 2 ≤ 2 * (ν : ℝ) * (r + 1 / r) ^ 2 := by
    simpa [hm_val] using hsq
  have h1 : 2 * (ν : ℝ) * (r + 1 / r) ^ 2 < 4 * (n : ℝ) * ((3 / 2 : ℝ) * (n : ℝ) + 3) := by
    have hpos_r : 0 < (r + 1 / r) ^ 2 := by positivity
    nlinarith
  have him_lt : 4 * ((n : ℝ) ^ 2 + 2) * (α₂.im : ℝ) ^ 2 < 16 * ((n : ℝ) ^ 2 + 2) := by nlinarith
  rcases eq_or_ne α₂.im 0 with him0 | him_ne
  · rw [QuadraticAlgebra.norm_def, him0] at hα₂_norm
    have ha2 : α₂.re * α₂.re + 0 * α₂.re * 0 - m * 0 * 0 = α₂.re ^ 2 := by ring
    rw [ha2, abs_sq] at hα₂_norm
    exact Or.inr (Or.inr ⟨|α₂.re|, by rw [← hα₂_norm, sq, abs_mul_abs_self]⟩)
  · have him_sq1 : α₂.im ^ 2 = 1 := by
      have hm_posR : (0 : ℝ) < (n : ℝ) ^ 2 + 2 := by positivity
      have hlt4 : (α₂.im : ℝ) ^ 2 < 4 := by nlinarith
      have hlt4Z : α₂.im ^ 2 < 4 := by exact_mod_cast hlt4
      have : |α₂.im| < 2 := by nlinarith [sq_abs α₂.im, abs_nonneg α₂.im]
      have hba := abs_lt.mp this
      have : α₂.im = 1 ∨ α₂.im = -1 := by omega
      rcases this with h | h <;> rw [h] <;> ring
    rw [QuadraticAlgebra.norm_def] at hα₂_norm
    have hab_eq : |α₂.re ^ 2 - ((n : ℤ) ^ 2 + 2)| = 2 * ν := by
      have hnorm_eq : α₂.re * α₂.re + 0 * α₂.re * α₂.im - m * α₂.im * α₂.im =
          α₂.re ^ 2 - ((n : ℤ) ^ 2 + 2) := by
        have h1 : m * α₂.im * α₂.im = m * (α₂.im ^ 2) := by ring
        rw [h1, him_sq1]; dsimp [m]; ring
      rwa [hnorm_eq] at hα₂_norm
    rcases prop_th5_case2_re_bound hn hν_lt hab_eq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Small-norm classification for $m = n^2 + 2$ with $n \ge 5$: if $|x^2 - (n^2 + 2) y^2| = \nu$
has a solution in $\mathbb{Z}$ with $\nu < 2n + 1$, then either $\nu = 2n - 1$, $\nu$ is a perfect
square, or $2\nu$ is a perfect square. -/
theorem prop_th5 {n : ℕ} (hn : 5 ≤ n) {x y ν : ℤ}
    (hν_lt : ν < 2 * (n : ℤ) + 1)
    (heq : |x ^ 2 - ((n : ℤ) ^ 2 + 2) * y ^ 2| = ν) :
    ν = 2 * (n : ℤ) - 1 ∨ IsSquare ν ∨ IsSquare (2 * ν) := by
  have hν_nonneg : 0 ≤ ν := by
    have : 0 ≤ |x ^ 2 - ((n : ℤ) ^ 2 + 2) * y ^ 2| := abs_nonneg _; omega
  rcases eq_or_lt_of_le hν_nonneg with rfl | hν_pos
  · exact Or.inr (Or.inl ⟨0, by norm_num⟩)
  let m : ℤ := (n : ℤ) ^ 2 + 2
  have hnZ : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  let u : (QuadraticAlgebra ℤ m 0)ˣ :=
    ⟨⟨(n : ℤ) ^ 2 + 1, n⟩, ⟨(n : ℤ) ^ 2 + 1, -n⟩,
      by ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp [m]; ring
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp [m]; ring,
      by ext
         · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; dsimp [m]; ring
         · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; dsimp [m]; ring⟩
  let δ : QuadraticAlgebra ℤ m 0 := ⟨n, 1⟩
  let ι := zsqrtdToRatAlg m
  let uQ : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ :=
    ⟨ι u.val, ι u.inv, by rw [← map_mul, u.val_inv, map_one], by rw [← map_mul, u.inv_val, map_one]⟩
  have hu_norm : u.val.norm = 1 := by
    rw [QuadraticAlgebra.norm_def]; dsimp [u, m]; ring
  have huQ_gt : 1 < realEmbedPos (m : ℚ) hmQ.le (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) := by
    change 1 < realEmbedPos (m : ℚ) hmQ.le (ι u.val)
    rw [realEmbedPos_apply, zsqrtdToRatAlg_re, zsqrtdToRatAlg_im]; dsimp [u]
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_nonneg : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    push_cast; nlinarith
  let ξ : QuadraticAlgebra ℤ m 0 := ⟨x, y⟩
  have hξ_norm : |ξ.norm| = ν := by
    rw [QuadraticAlgebra.norm_def]
    have hpow : ξ.re * ξ.re + 0 * ξ.re * ξ.im - m * ξ.im * ξ.im = x ^ 2 - m * y ^ 2 := by
      dsimp [ξ]; ring
    rw [hpow]; exact heq
  set epsR : ℝ := realEmbedPos (m : ℚ) hmQ.le (uQ : QuadraticAlgebra ℚ (m : ℚ) 0)
  set νR : ℝ := |(Algebra.norm ℚ (ι ξ) : ℝ)|
  have heps_pos : 0 < epsR := zero_lt_one.trans huQ_gt
  have hνR_eq : νR = (ν : ℝ) := by
    dsimp [νR]; rw [zsqrtdToRatAlg_norm, Rat.cast_intCast, ← Int.cast_abs, hξ_norm]
  have hνR_pos : 0 < νR := by rw [hνR_eq]; exact_mod_cast hν_pos
  have hξ_pos : 0 < |realEmbedPos (m : ℚ) hmQ.le (ι ξ)| := by
    rw [abs_pos]; intro h0
    have hprod := realEmbedPos_mul_realEmbedNeg (m : ℚ) hmQ.le (ι ξ)
    rw [h0, zero_mul] at hprod
    have hnorm0 : (Algebra.norm ℚ (ι ξ) : ℝ) = 0 := hprod.symm
    have hν0 : νR = 0 := by rw [show νR = |(Algebra.norm ℚ (ι ξ) : ℝ)| from rfl, hnorm0, abs_zero]
    exact hνR_pos.ne' hν0
  set q : ℝ := Real.sqrt epsR
  set r : ℝ := Real.sqrt q
  have hq_pos : 0 < q := Real.sqrt_pos.mpr heps_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq_pos.le
  have hr4 : r ^ 4 = epsR := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [hr2]
      _ = epsR := Real.sq_sqrt heps_pos.le
  set C : ℝ := Real.sqrt νR / r ^ 3
  obtain ⟨j, hcj_lo, hcj_hi⟩ :=
    exists_zpow_between huQ_gt hξ_pos (div_pos (Real.sqrt_pos.mpr hνR_pos) (pow_pos hr_pos 3))
  let α₁ : QuadraticAlgebra ℤ m 0 := ξ * (u ^ j : (QuadraticAlgebra ℤ m 0)ˣ).val
  obtain ⟨hpow_coe, hu_pow_norm⟩ := zsqrtd_to_rat_zpow u hu_norm j
  have hα₁_coe :
      ι α₁ = ι ξ * ((uQ ^ j : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) := by
    dsimp [α₁]; rw [map_mul, hpow_coe]
  have hα₁_norm : |α₁.norm| = ν := by
    dsimp [α₁]; rw [map_mul, hu_pow_norm, mul_one, hξ_norm]
  have hpos_α₁ : |realEmbedPos (m : ℚ) hmQ.le (ι α₁)| =
      |realEmbedPos (m : ℚ) hmQ.le (ι ξ)| * epsR ^ j := by
    rw [hα₁_coe, map_mul]
    have hcoe :
        realEmbedPos (m : ℚ) hmQ.le
            ((uQ ^ j : (QuadraticAlgebra ℚ (m : ℚ) 0)ˣ) : QuadraticAlgebra ℚ (m : ℚ) 0) =
          epsR ^ j :=
      algHom_units_zpow (realEmbedPos (m : ℚ) hmQ.le).toRingHom uQ j
    rw [hcoe, abs_mul, abs_of_pos (zpow_pos heps_pos j)]
  have hCeps_eq : C * epsR = Real.sqrt νR * r := by
    dsimp [C]; rw [← hr4]
    have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr_pos.ne'
    calc
      Real.sqrt νR / r ^ 3 * r ^ 4 = Real.sqrt νR * r * (r ^ 3 / r ^ 3) := by ring
      _ = Real.sqrt νR * r := by rw [div_self hr3_ne, mul_one]
  have hR_bound : (r + 1 / r) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) + 3 := by
    have hinv_r4 : 1 / epsR = realEmbedNeg (m : ℚ) hmQ.le (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) := by
      have hp := realEmbedPos_mul_realEmbedNeg (m : ℚ) hmQ.le
        (uQ : QuadraticAlgebra ℚ (m : ℚ) 0)
      have hun : Algebra.norm ℚ (uQ : QuadraticAlgebra ℚ (m : ℚ) 0) = 1 := by
        change Algebra.norm ℚ (ι u.val) = 1; rw [zsqrtdToRatAlg_norm, hu_norm]; norm_num
      rw [hun] at hp
      exact (eq_one_div_of_mul_eq_one_right (by simpa [epsR] using hp)).symm
    have hsum_eps : epsR + 1 / epsR = 2 * ((n : ℝ) ^ 2 + 1) := by
      rw [hinv_r4]
      change realEmbedPos (m : ℚ) hmQ.le (ι u.val) +
        realEmbedNeg (m : ℚ) hmQ.le (ι u.val) = 2 * ((n : ℝ) ^ 2 + 1)
      rw [realEmbedPos_apply, realEmbedNeg_apply, zsqrtdToRatAlg_re, zsqrtdToRatAlg_im]
      dsimp [u]; push_cast; ring
    exact prop_th5_r_bound hn huQ_gt hsum_eps
  have hlo₁ : Real.sqrt (ν : ℝ) / r ^ 3 ≤ |realEmbedPos (m : ℚ) hmQ.le (ι α₁)| := by
    rw [hpos_α₁, ← hνR_eq]; exact hcj_lo
  have hhi₁ : |realEmbedPos (m : ℚ) hmQ.le (ι α₁)| ≤ Real.sqrt (ν : ℝ) * r := by
    rw [hpos_α₁, ← hνR_eq, ← hCeps_eq]; exact hcj_hi.le
  rcases le_or_gt (Real.sqrt (ν : ℝ) / r) |realEmbedPos (m : ℚ) hmQ.le (ι α₁)| with hcase1 | hcase2
  · exact Or.inr (Or.inl (prop_th5_case1 hn hν_lt (by exact_mod_cast hν_pos) hr_pos hR_bound
      α₁ hα₁_norm hcase1 hhi₁))
  · have hδ_sq_eq : (realEmbedPos (m : ℚ) hmQ.le (ι δ)) ^ 2 = 2 * epsR := by
      have hδ2 : δ * δ = ⟨2 * ((n : ℤ) ^ 2 + 1), 2 * n⟩ := by
        ext
        · rw [QuadraticAlgebra.re_mul]; dsimp [δ, m]; ring
        · rw [QuadraticAlgebra.im_mul]; dsimp [δ, m]; ring
      have hι_δ2 : ι (δ * δ) = ((2 : ℚ) : QuadraticAlgebra ℚ (m : ℚ) 0) * ι u.val := by
        rw [hδ2]
        ext
        · rw [zsqrtdToRatAlg_re, QuadraticAlgebra.re_mul, zsqrtdToRatAlg_re,
            QuadraticAlgebra.re_ratCast, QuadraticAlgebra.im_ratCast, zsqrtdToRatAlg_im]
          dsimp [u]; push_cast; ring
        · rw [zsqrtdToRatAlg_im, QuadraticAlgebra.im_mul, zsqrtdToRatAlg_re,
            QuadraticAlgebra.re_ratCast, QuadraticAlgebra.im_ratCast, zsqrtdToRatAlg_im]
          dsimp [u]; push_cast; ring
      calc
        (realEmbedPos (m : ℚ) hmQ.le (ι δ)) ^ 2
          = realEmbedPos (m : ℚ) hmQ.le (ι (δ * δ)) := by rw [sq, map_mul, map_mul]
        _ = realEmbedPos (m : ℚ) hmQ.le (((2 : ℚ) : QuadraticAlgebra ℚ (m : ℚ) 0) * ι u.val) := by
            rw [hι_δ2]
        _ = (2 : ℝ) * epsR := by
            rw [map_mul, realEmbedPos_apply]
            simp [epsR, uQ]
    exact prop_th5_case2 hn hν_lt (by exact_mod_cast hν_pos) hr_pos hr4 hR_bound α₁
      hα₁_norm hlo₁ hcase2 hδ_sq_eq

end Papers.arxiv_2601_15229

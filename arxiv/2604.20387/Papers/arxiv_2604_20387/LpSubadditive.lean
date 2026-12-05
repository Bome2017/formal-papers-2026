module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "A sharp $p$-subadditive bound
   for the $l_p$ Hausdorff distance from convex hull", arXiv:2604.20387 (v2),
   https://arxiv.org/abs/2604.20387v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20387.TriangleLemma

import Papers.arxiv_2604_20387.SumsetCharacterization

/-!
# Sharp $p$-Subadditive Bound for the $\ell_p$ Hausdorff Distance from Convex Hull

Formalization of all Section 1 results and their Section 2 proofs under standard Lean axioms for
Mark Meyer, *A sharp $p$-subadditive bound for the $\ell_p$ Hausdorff distance from convex hull*
(`arXiv:2604.20387v2`):

- **Theorem 1.1 (`\label{theorem:p-subadditive_bound}`, `\eqref{eq:p-subadditive_bound_formula}`)**:
  sharp $p$-subadditive bound $(d^{(\ell_p)}(A + B))^p \le \max\{1, 2^{p-2}\}
  ((d^{(\ell_p)}(A))^p + (d^{(\ell_p)}(B))^p)$ and its $1/p$-power equivalent for
  $1 \le p < \infty$, together with sharpness of $\max\{1, 2^{p-2}\}$.
- **Proposition 1.1**: global sharpness on all
  $(\alpha, \beta) \in [0, \infty)^2$ for $1 \le p \le 2$ and diagonal sharpness on
  $(\alpha, \alpha)$ ($\alpha > 0$) for $p > 2$.
- **Convex-set remark**: $(d^{(\ell_p)}(A + B))^p \le \max\{(d^{(\ell_p)}(A))^p,
  (d^{(\ell_p)}(B))^p\}$ when at least one of $A, B$ is convex, strictly less than
  `\eqref{eq:p-subadditive_bound_formula}` whenever $p > 2$ and at least one set is nonconvex.
- **Corollary 1.1**: subadditivity $d^{(\ell_\infty)}(A + B) \le
  d^{(\ell_\infty)}(A) + d^{(\ell_\infty)}(B)$ and global sharpness via the linear isometry
  $T(x, y) = (x + y, x - y)$ between $(\mathbb{R}^2, \|\cdot\|_1)$ and
  $(\mathbb{R}^2, \|\cdot\|_\infty)$.

## Main declarations

- `Papers.arxiv_2604_20387.lpConvHausdorffDist_rpow_add_le`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_add_le`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_rpow_add_sharp_const`,
  `Papers.arxiv_2604_20387.theorem_p_subadditive_bound`
- `Papers.arxiv_2604_20387.lpConvHausdorffDist_rpow_add_sharp_of_le_two`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_rpow_add_sharp_of_two_lt`,
  `Papers.arxiv_2604_20387.proposition_sharpness_of_constant`
- `Papers.arxiv_2604_20387.lpConvHausdorffDist_rpow_add_le_max_of_convex`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_rpow_add_lt_of_convex_of_not_convex`
- `Papers.arxiv_2604_20387.l1ToLinftyEquiv`,
  `Papers.arxiv_2604_20387.lpNorm_top_l1ToLinftyEquiv`,
  `Papers.arxiv_2604_20387.l1ToLinftyEquiv_image_lpUnitBall_one`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_top_image_l1ToLinftyEquiv`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_top_add_le`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_top_add_sharp`,
  `Papers.arxiv_2604_20387.corollary_l_infty_bound`

## Source correspondence

Source file: `generalized_measure/v2_main.tex`.

- Theorem 1.1 (`\label{theorem:p-subadditive_bound}`, `\eqref{eq:p-subadditive_bound_formula}`,
  lines 48–54, proof lines 302–312): `lpConvHausdorffDist_rpow_add_le`,
  `lpConvHausdorffDist_add_le`, `lpConvHausdorffDist_rpow_add_sharp_const`,
  `theorem_p_subadditive_bound`.
- Proposition 1.1 (`\label{proposition:sharpness_of_constant}`, lines 66–84, proof lines 314–342):
  `lpConvHausdorffDist_rpow_add_sharp_of_le_two`, `lpConvHausdorffDist_rpow_add_sharp_of_two_lt`,
  `proposition_sharpness_of_constant`.
- Convex-set remark (lines 86–90): `lpConvHausdorffDist_rpow_add_le_max_of_convex`,
  `lpConvHausdorffDist_rpow_add_lt_of_convex_of_not_convex`.
- Corollary 1.1 (`\label{l_infty_bound}`, lines 92–100, proof lines 344–365): `l1ToLinftyEquiv`,
  `l1ToLinftyEquiv_apply_zero`, `l1ToLinftyEquiv_apply_one`, `lpNorm_top_l1ToLinftyEquiv`,
  `l1ToLinftyEquiv_image_lpUnitBall_one`, `lpConvHausdorffDist_top_image_l1ToLinftyEquiv`,
  `lpConvHausdorffDist_top_add_le`, `lpConvHausdorffDist_top_add_sharp`, `corollary_l_infty_bound`.

## Formalization notes

None.
-/

public section

open Metric Set Filter
open scoped Topology Pointwise ENNReal Real

namespace Papers.arxiv_2604_20387

private lemma rpow_factor_eq_one {p : ℝ} (hp2 : p ≤ 2) :
    max 1 ((2 : ℝ) ^ (p - 2)) = 1 :=
  max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr hp2))

private lemma rpow_factor_eq_rpow {p : ℝ} (hp : 2 ≤ p) :
    max 1 ((2 : ℝ) ^ (p - 2)) = (2 : ℝ) ^ (p - 2) :=
  max_eq_right (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp))

private lemma rpow_factor_rpow_inv {p : ℝ} (hp : 1 ≤ p) :
    (max 1 ((2 : ℝ) ^ (p - 2))) ^ (1 / p) = max 1 ((2 : ℝ) ^ ((p - 2) / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases le_or_gt p 2 with hp2 | hp2
  · rw [rpow_factor_eq_one hp2, Real.one_rpow,
      max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp2) hp_pos.le))]
  · rw [rpow_factor_eq_rpow hp2.le,
      max_eq_right (Real.one_le_rpow (by norm_num)
        (div_nonneg (sub_nonneg.mpr hp2.le) hp_pos.le)),
      ← Real.rpow_mul two_pos.le, mul_one_div]

private lemma lpNorm_two_coord_eq {p : ℝ} (hp : 0 < p) {x₀ x₁ : ℝ} :
    lpNorm (ENNReal.ofReal p) !₂[x₀, x₁] = (|x₀| ^ p + |x₁| ^ p) ^ (1 / p) := by
  rw [lpNorm_ofReal_eq_rpow_add_two hp]; simp

private lemma lpNorm_two_axis_fst {p : ℝ} (hp : 0 < p) (a : ℝ) :
    lpNorm (ENNReal.ofReal p) !₂[a, 0] = |a| := by
  rw [lpNorm_two_coord_eq hp, abs_zero, Real.zero_rpow hp.ne', add_zero, one_div]
  exact Real.rpow_rpow_inv (abs_nonneg a) hp.ne'

private lemma lpNorm_two_axis_snd {p : ℝ} (hp : 0 < p) (b : ℝ) :
    lpNorm (ENNReal.ofReal p) !₂[0, b] = |b| := by
  rw [lpNorm_two_coord_eq hp, abs_zero, Real.zero_rpow hp.ne', zero_add, one_div]
  exact Real.rpow_rpow_inv (abs_nonneg b) hp.ne'

private lemma lpConvHausdorffDist_nonneg_ofReal {p : ℝ} (hp : 1 ≤ p)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ lpConvHausdorffDist (ENNReal.ofReal p) A := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1]
  exact kConvHausdorffDist_nonneg _ A

private lemma lpConvHausdorffDist_zero_pair {p : ℝ} (hp : 1 ≤ p) (u v : ℝ) :
    lpConvHausdorffDist (ENNReal.ofReal p)
      ({!₂[(0 : ℝ), 0], !₂[u, v]} : Set (EuclideanSpace ℝ (Fin 2))) =
      (|u| ^ p + |v| ^ p) ^ (1 / p) / 2 := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hK := isSymmetricConvexBody_lpUnitBall (n := 2) hp1
  rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1, kConvHausdorffDist_pair hK,
    gauge_lpUnitBall_eq_lpNorm hp1,
    show !₂[(0 : ℝ), 0] - !₂[u, v] = !₂[-u, -v] by ext i; fin_cases i <;> simp,
    lpNorm_two_coord_eq hp_pos, abs_neg, abs_neg]

/-! ### 1. Main $p$-subadditive bound (Theorem 1.1 `\label{theorem:p-subadditive_bound}`) -/

section SubadditiveBound

private lemma kPointSetDist_rpow_le_of_triple_subset {p : ℝ} (hp : 1 ≤ p)
    {A B : Set (EuclideanSpace ℝ (Fin 2))} {x v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hsub : ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A + B)
    (hx : x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hv₁ : lpNorm (ENNReal.ofReal p) (v₁ - v₀) / 2 ≤ lpConvHausdorffDist (ENNReal.ofReal p) A)
    (hv₂ : lpNorm (ENNReal.ofReal p) (v₂ - v₀) / 2 ≤ lpConvHausdorffDist (ENNReal.ofReal p) B) :
    (kPointSetDist (lpUnitBall 2 (ENNReal.ofReal p)) x (A + B)) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
          (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let K := lpUnitBall 2 (ENNReal.ofReal p)
  have hK : IsSymmetricConvexBody K := isSymmetricConvexBody_lpUnitBall (n := 2) hp1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂}
  have hSc : IsCompact S := (isCompact_singleton.insert v₁).insert v₀
  have hdist_le : kPointSetDist K x (A + B) ≤ lpConvHausdorffDist (ENNReal.ofReal p) S := by
    calc kPointSetDist K x (A + B)
        ≤ kPointSetDist K x S := kPointSetDist_mono_set x ⟨v₀, by simp [S]⟩ hsub
      _ ≤ kConvHausdorffDist K S := kPointSetDist_le_kConvHausdorffDist hK hSc hx
      _ = lpConvHausdorffDist (ENNReal.ofReal p) S :=
          (lpConvHausdorffDist_eq_kConvHausdorffDist hp1 S).symm
  have hrpow_le : (kPointSetDist K x (A + B)) ^ p ≤
      (lpConvHausdorffDist (ENNReal.ofReal p) S) ^ p :=
    Real.rpow_le_rpow (kPointSetDist_nonneg K x (A + B)) hdist_le hp_pos.le
  have htri := lpConvHausdorffDist_triple_rpow_le hp v₀ v₁ v₂
  have hv₁_nn : 0 ≤ lpNorm (ENNReal.ofReal p) (v₁ - v₀) / 2 := by
    rw [← gauge_lpUnitBall_eq_lpNorm hp1]; exact div_nonneg (gauge_nonneg _) two_pos.le
  have hv₂_nn : 0 ≤ lpNorm (ENNReal.ofReal p) (v₂ - v₀) / 2 := by
    rw [← gauge_lpUnitBall_eq_lpNorm hp1]; exact div_nonneg (gauge_nonneg _) two_pos.le
  have hrhs_le : (lpNorm (ENNReal.ofReal p) (v₁ - v₀) / 2) ^ p +
        (lpNorm (ENNReal.ofReal p) (v₂ - v₀) / 2) ^ p ≤
      (lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
        (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p :=
    add_le_add (Real.rpow_le_rpow hv₁_nn hv₁ hp_pos.le)
      (Real.rpow_le_rpow hv₂_nn hv₂ hp_pos.le)
  exact hrpow_le.trans (htri.trans (mul_le_mul_of_nonneg_left hrhs_le
    (zero_le_one.trans (le_max_left _ _))))

/-- **Theorem 1.1 (`\label{theorem:p-subadditive_bound}`, `\eqref{eq:p-subadditive_bound_formula}`,
`arXiv:2604.20387v2`)**: for any $1 \le p < \infty$ and any nonempty compact sets
$A, B \subseteq \mathbb{R}^2$,
$(d^{(\ell_p)}(A + B))^p \le \max\{1, 2^{p - 2}\} \bigl((d^{(\ell_p)}(A))^p +
(d^{(\ell_p)}(B))^p\bigr)$. -/
theorem lpConvHausdorffDist_rpow_add_le {p : ℝ} (hp : 1 ≤ p)
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) :
    (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
          (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let K := lpUnitBall 2 (ENNReal.ofReal p)
  have hK : IsSymmetricConvexBody K := isSymmetricConvexBody_lpUnitBall (n := 2) hp1
  let dA := lpConvHausdorffDist (ENNReal.ofReal p) A
  let dB := lpConvHausdorffDist (ENNReal.ofReal p) B
  have hdA_nn : 0 ≤ dA := lpConvHausdorffDist_nonneg_ofReal hp A
  have hdB_nn : 0 ≤ dB := lpConvHausdorffDist_nonneg_ofReal hp B
  obtain ⟨x, hx_hull, hx_eq⟩ := exists_mem_convexHull_kPointSetDist_eq hK (hA.add hB) (hAc.add hBc)
  rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1, ← hx_eq]
  by_cases hx_add : x ∈ A + convexHull ℝ B ∨ x ∈ convexHull ℝ A + B
  · rcases hx_add with hxAB | hxAB
    · have hd := kPointSetDist_add_le_of_mem_add_convexHull hK hB hBc hxAB
      rw [← lpConvHausdorffDist_eq_kConvHausdorffDist hp1] at hd
      exact ((Real.rpow_le_rpow (kPointSetDist_nonneg K x (A + B)) hd hp_pos.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hdA_nn p))).trans
        (le_mul_of_one_le_left
          (add_nonneg (Real.rpow_nonneg hdA_nn p) (Real.rpow_nonneg hdB_nn p)) (le_max_left _ _))
    · have hd := kPointSetDist_add_le_of_mem_convexHull_add hK hA hAc hxAB
      rw [← lpConvHausdorffDist_eq_kConvHausdorffDist hp1] at hd
      exact ((Real.rpow_le_rpow (kPointSetDist_nonneg K x (A + B)) hd hp_pos.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hdB_nn p))).trans
        (le_mul_of_one_le_left
          (add_nonneg (Real.rpow_nonneg hdA_nn p) (Real.rpow_nonneg hdB_nn p)) (le_max_left _ _))
  have hx_sdiff : x ∈ convexHull ℝ (A + B) \ ((A + convexHull ℝ B) ∪ (convexHull ℝ A + B)) := by
    refine ⟨hx_hull, ?_⟩
    rintro (h | h)
    · exact hx_add (Or.inl h)
    · exact hx_add (Or.inr h)
  obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, _, hx_par, ha_len, hb_len⟩ :=
    exists_parallelogram_of_mem_convexHull_add_sdiff hK hA hAc hB hBc hx_sdiff
  let p₀ := a₁ + b₁
  let u := a₂ - a₁
  let v := b₂ - b₁
  have hu_le : lpNorm (ENNReal.ofReal p) u / 2 ≤ dA := by
    rw [← gauge_lpUnitBall_eq_lpNorm hp1]; change gauge K u / 2 ≤ dA
    rw [← lpConvHausdorffDist_eq_kConvHausdorffDist hp1] at ha_len; linarith
  have hv_le : lpNorm (ENNReal.ofReal p) v / 2 ≤ dB := by
    rw [← gauge_lpUnitBall_eq_lpNorm hp1]; change gauge K v / 2 ≤ dB
    rw [← lpConvHausdorffDist_eq_kConvHausdorffDist hp1] at hb_len; linarith
  rw [parallelogram_eq_union_triangles] at hx_par
  rcases hx_par with hx_tri₁ | hx_tri₂
  · refine kPointSetDist_rpow_le_of_triple_subset hp ?_ hx_tri₁
      (by simpa [p₀, u] using hu_le) (by simpa [p₀, v] using hv_le)
    rintro z (rfl | rfl | hz)
    · exact Set.add_mem_add ha₁ hb₁
    · exact show p₀ + u ∈ A + B from
        (show p₀ + u = a₂ + b₁ by dsimp [p₀, u]; abel) ▸ Set.add_mem_add ha₂ hb₁
    · rw [Set.mem_singleton_iff.mp hz]
      exact (show p₀ + v = a₁ + b₂ by dsimp [p₀, v]; abel) ▸ Set.add_mem_add ha₁ hb₂
  · rw [Set.pair_comm (p₀ + u) (p₀ + v)] at hx_tri₂
    refine kPointSetDist_rpow_le_of_triple_subset hp ?_ hx_tri₂
      (by rw [show (p₀ + v) - (p₀ + u + v) = -u by abel, lpNorm_neg hp1]; exact hu_le)
      (by rw [show (p₀ + u) - (p₀ + u + v) = -v by abel, lpNorm_neg hp1]; exact hv_le)
    rintro z (rfl | rfl | hz)
    · exact (show p₀ + u + v = a₂ + b₂ by dsimp [p₀, u, v]; abel) ▸ Set.add_mem_add ha₂ hb₂
    · exact (show p₀ + v = a₁ + b₂ by dsimp [p₀, v]; abel) ▸ Set.add_mem_add ha₁ hb₂
    · rw [Set.mem_singleton_iff.mp hz]
      exact (show p₀ + u = a₂ + b₁ by dsimp [p₀, u]; abel) ▸ Set.add_mem_add ha₂ hb₁

/-- Equivalent $1/p$-power form of **Theorem 1.1 (`\label{theorem:p-subadditive_bound}`,
`arXiv:2604.20387v2`)**: for $1 \le p < \infty$ and nonempty compact $A, B \subseteq \mathbb{R}^2$,
$d^{(\ell_p)}(A + B) \le \max\{1, 2^{(p - 2)/p}\} \bigl((d^{(\ell_p)}(A))^p +
(d^{(\ell_p)}(B))^p\bigr)^{1/p}$. -/
theorem lpConvHausdorffDist_add_le {p : ℝ} (hp : 1 ≤ p)
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) :
    lpConvHausdorffDist (ENNReal.ofReal p) (A + B) ≤
      max 1 ((2 : ℝ) ^ ((p - 2) / p)) *
        (((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
          (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hdAB_nn := lpConvHausdorffDist_nonneg_ofReal hp (A + B)
  have hdA_nn := lpConvHausdorffDist_nonneg_ofReal hp A
  have hdB_nn := lpConvHausdorffDist_nonneg_ofReal hp B
  have hsum_nn := add_nonneg (Real.rpow_nonneg hdA_nn p) (Real.rpow_nonneg hdB_nn p)
  calc lpConvHausdorffDist (ENNReal.ofReal p) (A + B)
      = ((lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p) ^ (1 / p) := by
          rw [one_div]; exact (Real.rpow_rpow_inv hdAB_nn hp_pos.ne').symm
    _ ≤ (max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p)) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hdAB_nn p)
            (lpConvHausdorffDist_rpow_add_le hp hA hAc hB hBc) (by positivity)
    _ = (max 1 ((2 : ℝ) ^ (p - 2))) ^ (1 / p) *
          ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) ^ (1 / p) :=
          Real.mul_rpow (zero_le_one.trans (le_max_left _ _)) hsum_nn
    _ = max 1 ((2 : ℝ) ^ ((p - 2) / p)) *
          (((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) ^ (1 / p)) := by
          rw [rpow_factor_rpow_inv hp]

end SubadditiveBound

/-! ### 2. Sharpness of the optimal constant (Proposition 1.1
`\label{proposition:sharpness_of_constant}` and Theorem 1.1 sharpness) -/

section SharpnessOfConstant

/-- **Proposition 1.1(1) (`\label{proposition:sharpness_of_constant}`, `arXiv:2604.20387v2`)**:
for $1 \le p \le 2$ and any $\alpha, \beta \ge 0$, there exist nonempty compact
$A, B \subseteq \mathbb{R}^2$ with $d^{(\ell_p)}(A) = \alpha$, $d^{(\ell_p)}(B) = \beta$, and
equality in `\eqref{eq:p-subadditive_bound_formula}`. -/
theorem lpConvHausdorffDist_rpow_add_sharp_of_le_two {p α β : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
      lpConvHausdorffDist (ENNReal.ofReal p) A = α ∧
      lpConvHausdorffDist (ENNReal.ofReal p) B = β ∧
      (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p =
        max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
  have hp1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hK := isSymmetricConvexBody_lpUnitBall (n := 2) hp1_e
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[2 * α, 0]}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[0, 2 * β]}
  have hA : A.Nonempty := ⟨!₂[(0 : ℝ), 0], by simp [A]⟩
  have hAc : IsCompact A := isCompact_singleton.insert _
  have hB : B.Nonempty := ⟨!₂[(0 : ℝ), 0], by simp [B]⟩
  have hBc : IsCompact B := isCompact_singleton.insert _
  have hdA : lpConvHausdorffDist (ENNReal.ofReal p) A = α := by
    rw [lpConvHausdorffDist_zero_pair hp1, abs_zero, Real.zero_rpow hp_pos.ne', add_zero, one_div,
      Real.rpow_rpow_inv (abs_nonneg _) hp_pos.ne', abs_of_nonneg (mul_nonneg two_pos.le hα)]
    ring
  have hdB : lpConvHausdorffDist (ENNReal.ofReal p) B = β := by
    rw [lpConvHausdorffDist_zero_pair hp1, abs_zero, Real.zero_rpow hp_pos.ne', zero_add, one_div,
      Real.rpow_rpow_inv (abs_nonneg _) hp_pos.ne', abs_of_nonneg (mul_nonneg two_pos.le hβ)]
    ring
  let m : EuclideanSpace ℝ (Fin 2) := !₂[α, β]
  have hm_mem : m ∈ convexHull ℝ (A + B) := by
    have h00 : !₂[(0 : ℝ), 0] ∈ A + B :=
      ⟨!₂[(0 : ℝ), 0], by simp [A], !₂[(0 : ℝ), 0], by simp [B], by simp⟩
    have h2ab : !₂[2 * α, 2 * β] ∈ A + B :=
      ⟨!₂[2 * α, 0], by simp [A], !₂[0, 2 * β], by simp [B], by ext i; fin_cases i <;> simp⟩
    have hm_mid : midpoint ℝ !₂[(0 : ℝ), 0] !₂[2 * α, 2 * β] = m := by
      ext i; fin_cases i <;> simp [m, midpoint_eq_smul_add]
    exact hm_mid ▸ segment_subset_convexHull h00 h2ab (midpoint_mem_segment _ _)
  have hm_dist : ∀ y ∈ A + B,
      gauge (lpUnitBall 2 (ENNReal.ofReal p)) (m - y) = (α ^ p + β ^ p) ^ (1 / p) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [gauge_lpUnitBall_eq_lpNorm hp1_e]
    have hpm : ∀ {x y : ℝ}, |x| = α → |y| = β →
        lpNorm (ENNReal.ofReal p) !₂[x, y] = (α ^ p + β ^ p) ^ (1 / p) := fun hx hy ↦ by
      rw [lpNorm_two_coord_eq hp_pos, hx, hy]
    simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [show m - (!₂[(0 : ℝ), 0] + !₂[(0 : ℝ), 0]) = !₂[α, β] by ext i; fin_cases i <;> simp [m]]
      exact hpm (abs_of_nonneg hα) (abs_of_nonneg hβ)
    · rw [show m - (!₂[(0 : ℝ), 0] + !₂[0, 2 * β]) = !₂[α, -β] by
        ext i; fin_cases i
        · simp [m]
        · simp [m]; ring]
      exact hpm (abs_of_nonneg hα) (by rw [abs_neg, abs_of_nonneg hβ])
    · rw [show m - (!₂[2 * α, 0] + !₂[(0 : ℝ), 0]) = !₂[-α, β] by
        ext i; fin_cases i
        · simp [m]; ring
        · simp [m]]
      exact hpm (by rw [abs_neg, abs_of_nonneg hα]) (abs_of_nonneg hβ)
    · rw [show m - (!₂[2 * α, 0] + !₂[0, 2 * β]) = !₂[-α, -β] by
        ext i; fin_cases i <;> simp [m] <;> ring]
      exact hpm (by rw [abs_neg, abs_of_nonneg hα]) (by rw [abs_neg, abs_of_nonneg hβ])
  have hlow : (α ^ p + β ^ p) ^ (1 / p) ≤ lpConvHausdorffDist (ENNReal.ofReal p) (A + B) := by
    rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1_e]
    refine le_trans ?_ (kPointSetDist_le_kConvHausdorffDist hK (hAc.add hBc) hm_mem)
    rw [le_kPointSetDist_iff (hA.add hB)]
    exact fun y hy ↦ (hm_dist y hy).ge
  have hlow_rpow : α ^ p + β ^ p ≤ (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p := by
    have hnn := add_nonneg (Real.rpow_nonneg hα p) (Real.rpow_nonneg hβ p)
    calc α ^ p + β ^ p = ((α ^ p + β ^ p) ^ (1 / p)) ^ p := by
          rw [one_div]; exact (Real.rpow_inv_rpow hnn hp_pos.ne').symm
      _ ≤ (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hlow hp_pos.le
  refine ⟨A, B, hA, hAc, hB, hBc, hdA, hdB,
    le_antisymm (lpConvHausdorffDist_rpow_add_le hp1 hA hAc hB hBc) ?_⟩
  rw [hdA, hdB, rpow_factor_eq_one hp2, one_mul]
  exact hlow_rpow

/-- **Proposition 1.1(2) (`\label{proposition:sharpness_of_constant}`, `arXiv:2604.20387v2`)**:
for $p > 2$ and any $\alpha > 0$, there exist nonempty compact $A, B \subseteq \mathbb{R}^2$ with
$d^{(\ell_p)}(A) = d^{(\ell_p)}(B) = \alpha$ and equality in
`\eqref{eq:p-subadditive_bound_formula}`. -/
theorem lpConvHausdorffDist_rpow_add_sharp_of_two_lt {p α : ℝ} (hp : 2 < p) (hα : 0 < α) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
      lpConvHausdorffDist (ENNReal.ofReal p) A = α ∧
      lpConvHausdorffDist (ENNReal.ofReal p) B = α ∧
      (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p =
        max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hK := isSymmetricConvexBody_lpUnitBall (n := 2) hp1_e
  let r2p : ℝ := (2 : ℝ) ^ (1 / p)
  have hr2p_pos : 0 < r2p := Real.rpow_pos_of_pos two_pos _
  let t : ℝ := α / r2p
  have ht_pos : 0 < t := div_pos hα hr2p_pos
  have ht_norm : (|2 * t| ^ p + |2 * t| ^ p) ^ (1 / p) = 2 * α := by
    rw [abs_of_pos (mul_pos two_pos ht_pos), ← two_mul,
      Real.mul_rpow two_pos.le (Real.rpow_nonneg (mul_pos two_pos ht_pos).le p),
      show ((2 * t) ^ p) ^ (1 / p) = 2 * t by
        rw [one_div]; exact Real.rpow_rpow_inv (mul_pos two_pos ht_pos).le hp_pos.ne']
    dsimp [t, r2p]; rw [mul_left_comm, mul_div_cancel₀ _ hr2p_pos.ne']
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[2 * t, 2 * t]}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[-(2 * t), 2 * t]}
  have hA : A.Nonempty := ⟨!₂[(0 : ℝ), 0], by simp [A]⟩
  have hAc : IsCompact A := isCompact_singleton.insert _
  have hB : B.Nonempty := ⟨!₂[(0 : ℝ), 0], by simp [B]⟩
  have hBc : IsCompact B := isCompact_singleton.insert _
  have hdA : lpConvHausdorffDist (ENNReal.ofReal p) A = α := by
    rw [lpConvHausdorffDist_zero_pair hp1, ht_norm]; ring
  have hdB : lpConvHausdorffDist (ENNReal.ofReal p) B = α := by
    rw [lpConvHausdorffDist_zero_pair hp1, abs_neg, ht_norm]; ring
  let m : EuclideanSpace ℝ (Fin 2) := !₂[0, 2 * t]
  have hm_mem : m ∈ convexHull ℝ (A + B) := by
    have h1 : !₂[2 * t, 2 * t] ∈ A + B :=
      ⟨!₂[2 * t, 2 * t], by simp [A], !₂[(0 : ℝ), 0], by simp [B], by simp⟩
    have h2 : !₂[-(2 * t), 2 * t] ∈ A + B :=
      ⟨!₂[(0 : ℝ), 0], by simp [A], !₂[-(2 * t), 2 * t], by simp [B], by simp⟩
    have hm_mid : midpoint ℝ !₂[2 * t, 2 * t] !₂[-(2 * t), 2 * t] = m := by
      ext i; fin_cases i
      · simp [m, midpoint_eq_smul_add]
      · simp [m, midpoint_eq_smul_add]; ring
    exact hm_mid ▸ segment_subset_convexHull h1 h2 (midpoint_mem_segment _ _)
  have hm_dist : ∀ y ∈ A + B, gauge (lpUnitBall 2 (ENNReal.ofReal p)) (m - y) = 2 * t := by
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [gauge_lpUnitBall_eq_lpNorm hp1_e]
    have h2t_abs : |2 * t| = 2 * t := abs_of_pos (mul_pos two_pos ht_pos)
    simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · rw [show m - (!₂[(0 : ℝ), 0] + !₂[(0 : ℝ), 0]) = !₂[0, 2 * t] by
          ext i; fin_cases i <;> simp [m], lpNorm_two_axis_snd hp_pos, h2t_abs]
    · rw [show m - (!₂[(0 : ℝ), 0] + !₂[-(2 * t), 2 * t]) = !₂[2 * t, 0] by
          ext i; fin_cases i <;> simp [m], lpNorm_two_axis_fst hp_pos, h2t_abs]
    · rw [show m - (!₂[2 * t, 2 * t] + !₂[(0 : ℝ), 0]) = !₂[-(2 * t), 0] by
          ext i; fin_cases i <;> simp [m], lpNorm_two_axis_fst hp_pos, abs_neg, h2t_abs]
    · rw [show m - (!₂[2 * t, 2 * t] + !₂[-(2 * t), 2 * t]) = !₂[0, -(2 * t)] by
          ext i; fin_cases i <;> simp [m], lpNorm_two_axis_snd hp_pos, abs_neg, h2t_abs]
  have hlow : 2 * t ≤ lpConvHausdorffDist (ENNReal.ofReal p) (A + B) := by
    rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1_e]
    refine le_trans ?_ (kPointSetDist_le_kConvHausdorffDist hK (hAc.add hBc) hm_mem)
    rw [le_kPointSetDist_iff (hA.add hB)]
    exact fun y hy ↦ (hm_dist y hy).ge
  have hr2p_p : r2p ^ p = 2 := by
    dsimp [r2p]; rw [one_div]; exact Real.rpow_inv_rpow two_pos.le hp_pos.ne'
  have hpow_mul : (2 : ℝ) ^ (p - 2) * 2 = (2 : ℝ) ^ (p - 1) := by
    rw [show (2 : ℝ) ^ (p - 2) * 2 = (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add two_pos]; ring_nf
  have hpow_div : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, ← sub_eq_add_neg]
  have h2t_rpow : (2 * t) ^ p = max 1 ((2 : ℝ) ^ (p - 2)) * (α ^ p + α ^ p) := by
    rw [rpow_factor_eq_rpow hp.le, ← two_mul, show t = α / r2p from rfl, mul_div_assoc',
      Real.div_rpow (mul_nonneg two_pos.le hα.le) hr2p_pos.le, hr2p_p,
      Real.mul_rpow two_pos.le hα.le, mul_div_right_comm, hpow_div,
      show (2 : ℝ) ^ (p - 2) * (2 * α ^ p) = ((2 : ℝ) ^ (p - 2) * 2) * α ^ p by ring, hpow_mul]
  have hlow_rpow : max 1 ((2 : ℝ) ^ (p - 2)) * (α ^ p + α ^ p) ≤
      (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p :=
    h2t_rpow ▸ Real.rpow_le_rpow (mul_nonneg two_pos.le ht_pos.le) hlow hp_pos.le
  refine ⟨A, B, hA, hAc, hB, hBc, hdA, hdB,
    le_antisymm (lpConvHausdorffDist_rpow_add_le hp1 hA hAc hB hBc) ?_⟩
  rwa [hdA, hdB]

/-- Packaged **Proposition 1.1 (`\label{proposition:sharpness_of_constant}`,
`arXiv:2604.20387v2`)**: sharpness of $\max\{1, 2^{p - 2}\}$ in both regimes ($1 \le p \le 2$ for
arbitrary $(\alpha, \beta) \in [0, \infty)^2$, and $p > 2$ along the diagonal $(\alpha, \alpha)$
with $\alpha > 0$). -/
theorem proposition_sharpness_of_constant :
    (∀ p α β : ℝ, 1 ≤ p → p ≤ 2 → 0 ≤ α → 0 ≤ β →
      ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
        A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
        lpConvHausdorffDist (ENNReal.ofReal p) A = α ∧
        lpConvHausdorffDist (ENNReal.ofReal p) B = β ∧
        (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p =
          max 1 ((2 : ℝ) ^ (p - 2)) *
            ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
              (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p)) ∧
    (∀ p α : ℝ, 2 < p → 0 < α →
      ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
        A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
        lpConvHausdorffDist (ENNReal.ofReal p) A = α ∧
        lpConvHausdorffDist (ENNReal.ofReal p) B = α ∧
        (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p =
          max 1 ((2 : ℝ) ^ (p - 2)) *
            ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
              (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p)) :=
  ⟨fun _ _ _ hp1 hp2 hα hβ ↦ lpConvHausdorffDist_rpow_add_sharp_of_le_two hp1 hp2 hα hβ,
   fun _ _ hp hα ↦ lpConvHausdorffDist_rpow_add_sharp_of_two_lt hp hα⟩

/-- Sharpness of the constant $\max\{1, 2^{p - 2}\}$ in **Theorem 1.1
(`\label{theorem:p-subadditive_bound}`, `arXiv:2604.20387v2`)**: no strictly smaller constant $C$
can hold uniformly over all nonempty compact planar pairs $A, B \subseteq \mathbb{R}^2$. -/
theorem lpConvHausdorffDist_rpow_add_sharp_const {p C : ℝ} (hp : 1 ≤ p)
    (hC : C < max 1 ((2 : ℝ) ^ (p - 2))) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
      C * ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
        (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) <
        (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p := by
  have hex : ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
      lpConvHausdorffDist (ENNReal.ofReal p) A = 1 ∧
      lpConvHausdorffDist (ENNReal.ofReal p) B = 1 ∧
      (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p =
        max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
    rcases le_or_gt p 2 with hp2 | hp2
    · exact lpConvHausdorffDist_rpow_add_sharp_of_le_two hp hp2 zero_le_one zero_le_one
    · exact lpConvHausdorffDist_rpow_add_sharp_of_two_lt hp2 one_pos
  obtain ⟨A, B, hA, hAc, hB, hBc, hdA, hdB, heq⟩ := hex
  refine ⟨A, B, hA, hAc, hB, hBc, ?_⟩
  rw [heq]
  have hsum_pos : 0 < (lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
      (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p := by
    rw [hdA, hdB, Real.one_rpow]; norm_num
  exact mul_lt_mul_of_pos_right hC hsum_pos

/-- Packaged **Theorem 1.1 (`\label{theorem:p-subadditive_bound}`,
`\eqref{eq:p-subadditive_bound_formula}`, `arXiv:2604.20387v2`)**: the sharp $p$-subadditive
bound on nonempty compact planar sets for all $1 \le p < \infty$, together with optimality of the
constant $\max\{1, 2^{p - 2}\}$. -/
theorem theorem_p_subadditive_bound {p : ℝ} (hp : 1 ≤ p) :
    (∀ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
        (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p ≤
          max 1 ((2 : ℝ) ^ (p - 2)) *
            ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
              (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p)) ∧
    (∀ C : ℝ, C < max 1 ((2 : ℝ) ^ (p - 2)) →
      ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
        A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
        C * ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
          (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) <
          (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p) :=
  ⟨fun _ _ hA hAc hB hBc ↦ lpConvHausdorffDist_rpow_add_le hp hA hAc hB hBc,
   fun _ hC ↦ lpConvHausdorffDist_rpow_add_sharp_const hp hC⟩

end SharpnessOfConstant

/-! ### 3. Convex-set remark (`v2_main.tex`, lines 86–90) -/

section ConvexSetRemark

private lemma lpConvHausdorffDist_add_le_of_convex_left {p : ℝ} (hp : 1 ≤ p)
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B)
    (hconvA : Convex ℝ A) :
    lpConvHausdorffDist (ENNReal.ofReal p) (A + B) ≤
      lpConvHausdorffDist (ENNReal.ofReal p) B := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hK := isSymmetricConvexBody_lpUnitBall (n := 2) hp1
  rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1, lpConvHausdorffDist_eq_kConvHausdorffDist hp1,
    kConvHausdorffDist_le_iff hK (hA.add hB) (hAc.add hBc)]
  intro x hx
  rw [convexHull_add_eq, hconvA.convexHull_eq] at hx
  exact kPointSetDist_add_le_of_mem_add_convexHull hK hB hBc hx

/-- **Convex-set remark (`v2_main.tex`, lines 86–90, `arXiv:2604.20387v2`)**: if $1 \le p < \infty$
and at least one of the nonempty compact sets $A, B \subseteq \mathbb{R}^2$ is convex, then
$(d^{(\ell_p)}(A + B))^p \le \max\{(d^{(\ell_p)}(A))^p, (d^{(\ell_p)}(B))^p\}$. -/
theorem lpConvHausdorffDist_rpow_add_le_max_of_convex {p : ℝ} (hp : 1 ≤ p)
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B)
    (hconv : Convex ℝ A ∨ Convex ℝ B) :
    (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p ≤
      max ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p)
        ((lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hAB_nn := lpConvHausdorffDist_nonneg_ofReal hp (A + B)
  rcases hconv with hconvA | hconvB
  · exact (Real.rpow_le_rpow hAB_nn
      (lpConvHausdorffDist_add_le_of_convex_left hp hA hAc hB hBc hconvA) hp_pos.le).trans
      (le_max_right _ _)
  · have hd := lpConvHausdorffDist_add_le_of_convex_left hp hB hBc hA hAc hconvB
    rw [add_comm B A] at hd
    exact (Real.rpow_le_rpow hAB_nn hd hp_pos.le).trans (le_max_left _ _)

/-- **Strict improvement for convex/nonconvex pairs (`v2_main.tex`, lines 88–90,
`arXiv:2604.20387v2`)**: when $p > 2$, one of $A, B$ is convex, and at least one of $A, B$ is
nonconvex, $(d^{(\ell_p)}(A + B))^p$ is strictly smaller than the general upper bound
`\eqref{eq:p-subadditive_bound_formula}`. -/
theorem lpConvHausdorffDist_rpow_add_lt_of_convex_of_not_convex {p : ℝ} (hp : 2 < p)
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B)
    (hconv : Convex ℝ A ∨ Convex ℝ B) (hnonconv : ¬ Convex ℝ A ∨ ¬ Convex ℝ B) :
    (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p <
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
          (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hK := isSymmetricConvexBody_lpUnitBall (n := 2) hp1_e
  have hdA_nn := lpConvHausdorffDist_nonneg_ofReal hp1 A
  have hdB_nn := lpConvHausdorffDist_nonneg_ofReal hp1 B
  have hrpow_pos : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))},
      S.Nonempty → IsCompact S → ¬ Convex ℝ S →
      0 < (lpConvHausdorffDist (ENNReal.ofReal p) S) ^ p := fun {S} hS hSc hnc ↦ by
    have hne : lpConvHausdorffDist (ENNReal.ofReal p) S ≠ 0 := by
      rwa [ne_eq, lpConvHausdorffDist_eq_kConvHausdorffDist hp1_e,
        kConvHausdorffDist_eq_zero_iff_convex hK hS hSc]
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne (lpConvHausdorffDist_nonneg_ofReal hp1 S) hne.symm) p
  have hsum_pos : 0 < (lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
      (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p := by
    rcases hnonconv with hncA | hncB
    · exact add_pos_of_pos_of_nonneg (hrpow_pos hA hAc hncA) (Real.rpow_nonneg hdB_nn p)
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hdA_nn p) (hrpow_pos hB hBc hncB)
  have hmax_le : max ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p)
        ((lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) ≤
      (lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
        (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p :=
    max_le (le_add_of_nonneg_right (Real.rpow_nonneg hdB_nn p))
      (le_add_of_nonneg_left (Real.rpow_nonneg hdA_nn p))
  have hfac_gt : (1 : ℝ) < max 1 ((2 : ℝ) ^ (p - 2)) :=
    lt_max_of_lt_right (Real.one_lt_rpow one_lt_two (sub_pos.mpr hp))
  calc (lpConvHausdorffDist (ENNReal.ofReal p) (A + B)) ^ p
      ≤ max ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p)
          ((lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) :=
        lpConvHausdorffDist_rpow_add_le_max_of_convex hp1 hA hAc hB hBc hconv
    _ ≤ 1 * ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
          (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) := by
        rw [one_mul]; exact hmax_le
    _ < max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpConvHausdorffDist (ENNReal.ofReal p) A) ^ p +
            (lpConvHausdorffDist (ENNReal.ofReal p) B) ^ p) :=
        mul_lt_mul_of_pos_right hfac_gt hsum_pos

end ConvexSetRemark

/-! ### 4. The $\ell_\infty$ case (Corollary 1.1 `\label{l_infty_bound}`) -/

section LInftyCase

/-- The invertible planar linear transformation $T(x, y) = (x + y, x - y)$ mapping
$(\mathbb{R}^2, \|\cdot\|_1)$ isometrically onto $(\mathbb{R}^2, \|\cdot\|_\infty)$
(proof of Corollary 1.1 `\label{l_infty_bound}`, `arXiv:2604.20387v2`). -/
noncomputable def l1ToLinftyEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ !₂[x 0 + x 1, x 0 - x 1]
      invFun := fun y ↦ !₂[(y 0 + y 1) / 2, (y 0 - y 1) / 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- First coordinate of `l1ToLinftyEquiv x`: $(T x)_0 = x_0 + x_1$. -/
@[simp]
theorem l1ToLinftyEquiv_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    l1ToLinftyEquiv x 0 = x 0 + x 1 := by simp [l1ToLinftyEquiv]

/-- Second coordinate of `l1ToLinftyEquiv x`: $(T x)_1 = x_0 - x_1$. -/
@[simp]
theorem l1ToLinftyEquiv_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    l1ToLinftyEquiv x 1 = x 0 - x 1 := by simp [l1ToLinftyEquiv]

/-- Coordinate application formula for `l1ToLinftyEquiv`. -/
theorem l1ToLinftyEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    l1ToLinftyEquiv x = !₂[x 0 + x 1, x 0 - x 1] := by
  ext i; fin_cases i <;> simp

/-- Isometric identity $\|T(x, y)\|_\infty = \|(x, y)\|_1$ for `l1ToLinftyEquiv`. -/
theorem lpNorm_top_l1ToLinftyEquiv (x : EuclideanSpace ℝ (Fin 2)) :
    lpNorm ⊤ (l1ToLinftyEquiv x) = lpNorm 1 x := by
  rw [lpNorm_top_eq_max_two, lpNorm_one_eq_add_two, l1ToLinftyEquiv_apply_zero,
    l1ToLinftyEquiv_apply_one]
  refine le_antisymm (max_le (abs_add_le (x 0) (x 1)) (abs_sub (x 0) (x 1))) ?_
  rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
  · rw [abs_of_nonneg hx0, abs_of_nonneg hx1]
    exact (le_abs_self _).trans (le_max_left _ _)
  · rw [abs_of_nonneg hx0, abs_of_nonpos hx1, ← sub_eq_add_neg]
    exact (le_abs_self _).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx0, abs_of_nonneg hx1, show -x 0 + x 1 = -(x 0 - x 1) by ring]
    exact (neg_le_abs _).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx0, abs_of_nonpos hx1, show -x 0 + -x 1 = -(x 0 + x 1) by ring]
    exact (neg_le_abs _).trans (le_max_left _ _)

/-- The linear equivalence `l1ToLinftyEquiv` maps the planar $\ell_1$ unit ball onto the planar
$\ell_\infty$ unit ball: $T(B_1^2) = B_\infty^2$. -/
theorem l1ToLinftyEquiv_image_lpUnitBall_one :
    l1ToLinftyEquiv '' lpUnitBall 2 1 = lpUnitBall 2 ⊤ := by
  ext y
  simp only [Set.mem_image, mem_lpUnitBall_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [lpNorm_top_l1ToLinftyEquiv]
  · intro hy
    refine ⟨l1ToLinftyEquiv.symm y, ?_, l1ToLinftyEquiv.apply_symm_apply y⟩
    rwa [← lpNorm_top_l1ToLinftyEquiv, l1ToLinftyEquiv.apply_symm_apply]

/-- Preservation of convex-hull Hausdorff distance under `l1ToLinftyEquiv`:
$d^{(\ell_\infty)}(T(S)) = d^{(\ell_1)}(S)$. -/
theorem lpConvHausdorffDist_top_image_l1ToLinftyEquiv (S : Set (EuclideanSpace ℝ (Fin 2))) :
    lpConvHausdorffDist ⊤ (l1ToLinftyEquiv '' S) = lpConvHausdorffDist 1 S := by
  rw [lpConvHausdorffDist_eq_kConvHausdorffDist (by norm_num : (1 : ℝ≥0∞) ≤ ⊤),
    lpConvHausdorffDist_eq_kConvHausdorffDist (le_rfl : (1 : ℝ≥0∞) ≤ 1),
    ← l1ToLinftyEquiv_image_lpUnitBall_one,
    kConvHausdorffDist_image_linearEquiv l1ToLinftyEquiv (lpUnitBall 2 1) S]

private lemma l1ToLinftyEquiv_image_add (A B : Set (EuclideanSpace ℝ (Fin 2))) :
    l1ToLinftyEquiv '' (A + B) = l1ToLinftyEquiv '' A + l1ToLinftyEquiv '' B := by
  ext z
  simp only [Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨l1ToLinftyEquiv a, ⟨a, ha, rfl⟩, l1ToLinftyEquiv b, ⟨b, hb, rfl⟩,
      (map_add l1ToLinftyEquiv a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add l1ToLinftyEquiv a b⟩

private lemma l1ToLinftyEquiv_image_symm_image (S : Set (EuclideanSpace ℝ (Fin 2))) :
    l1ToLinftyEquiv '' (l1ToLinftyEquiv.symm '' S) = S := by
  ext z; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs,
    fun hz ↦ ⟨l1ToLinftyEquiv.symm z, ⟨z, hz, rfl⟩, l1ToLinftyEquiv.apply_symm_apply z⟩⟩

/-- **Corollary 1.1 (`\label{l_infty_bound}`, `arXiv:2604.20387v2`)**: for any nonempty compact
sets $A, B \subseteq \mathbb{R}^2$,
$d^{(\ell_\infty)}(A + B) \le d^{(\ell_\infty)}(A) + d^{(\ell_\infty)}(B)$. -/
theorem lpConvHausdorffDist_top_add_le {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) :
    lpConvHausdorffDist ⊤ (A + B) ≤ lpConvHausdorffDist ⊤ A + lpConvHausdorffDist ⊤ B := by
  let A₀ : Set (EuclideanSpace ℝ (Fin 2)) := l1ToLinftyEquiv.symm '' A
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := l1ToLinftyEquiv.symm '' B
  have hA_eq : l1ToLinftyEquiv '' A₀ = A := l1ToLinftyEquiv_image_symm_image A
  have hB_eq : l1ToLinftyEquiv '' B₀ = B := l1ToLinftyEquiv_image_symm_image B
  have hAB_eq : l1ToLinftyEquiv '' (A₀ + B₀) = A + B := by
    rw [l1ToLinftyEquiv_image_add, hA_eq, hB_eq]
  have hp1_le := lpConvHausdorffDist_rpow_add_le (p := 1) le_rfl (hA.image _)
    (hAc.image l1ToLinftyEquiv.symm.continuous) (hB.image _)
    (hBc.image l1ToLinftyEquiv.symm.continuous)
  rw [ENNReal.ofReal_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    rpow_factor_eq_one (by norm_num : (1 : ℝ) ≤ 2), one_mul] at hp1_le
  calc lpConvHausdorffDist ⊤ (A + B)
      = lpConvHausdorffDist ⊤ (l1ToLinftyEquiv '' (A₀ + B₀)) := by rw [hAB_eq]
    _ = lpConvHausdorffDist 1 (A₀ + B₀) := lpConvHausdorffDist_top_image_l1ToLinftyEquiv _
    _ ≤ lpConvHausdorffDist 1 A₀ + lpConvHausdorffDist 1 B₀ := hp1_le
    _ = lpConvHausdorffDist ⊤ (l1ToLinftyEquiv '' A₀) +
          lpConvHausdorffDist ⊤ (l1ToLinftyEquiv '' B₀) := by
        rw [lpConvHausdorffDist_top_image_l1ToLinftyEquiv,
          lpConvHausdorffDist_top_image_l1ToLinftyEquiv]
    _ = lpConvHausdorffDist ⊤ A + lpConvHausdorffDist ⊤ B := by rw [hA_eq, hB_eq]

/-- Global sharpness of **Corollary 1.1 (`\label{l_infty_bound}`, `arXiv:2604.20387v2`)**: for any
nonnegative $\alpha, \beta \ge 0$, there exist nonempty compact $A, B \subseteq \mathbb{R}^2$ with
$d^{(\ell_\infty)}(A) = \alpha$, $d^{(\ell_\infty)}(B) = \beta$, and
$d^{(\ell_\infty)}(A + B) = d^{(\ell_\infty)}(A) + d^{(\ell_\infty)}(B)$. -/
theorem lpConvHausdorffDist_top_add_sharp {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
      lpConvHausdorffDist ⊤ A = α ∧
      lpConvHausdorffDist ⊤ B = β ∧
      lpConvHausdorffDist ⊤ (A + B) = lpConvHausdorffDist ⊤ A + lpConvHausdorffDist ⊤ B := by
  obtain ⟨A₀, B₀, hA₀, hA₀c, hB₀, hB₀c, hdA₀, hdB₀, heq⟩ :=
    lpConvHausdorffDist_rpow_add_sharp_of_le_two (p := 1) le_rfl (by norm_num) hα hβ
  rw [ENNReal.ofReal_one] at hdA₀ hdB₀
  rw [ENNReal.ofReal_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    rpow_factor_eq_one (by norm_num : (1 : ℝ) ≤ 2), one_mul] at heq
  refine ⟨l1ToLinftyEquiv '' A₀, l1ToLinftyEquiv '' B₀, hA₀.image _,
    hA₀c.image l1ToLinftyEquiv.continuous, hB₀.image _, hB₀c.image l1ToLinftyEquiv.continuous,
    ?_, ?_, ?_⟩
  · rwa [lpConvHausdorffDist_top_image_l1ToLinftyEquiv]
  · rwa [lpConvHausdorffDist_top_image_l1ToLinftyEquiv]
  · rw [← l1ToLinftyEquiv_image_add, lpConvHausdorffDist_top_image_l1ToLinftyEquiv,
      lpConvHausdorffDist_top_image_l1ToLinftyEquiv,
      lpConvHausdorffDist_top_image_l1ToLinftyEquiv, heq]

/-- Packaged **Corollary 1.1 (`\label{l_infty_bound}`, `arXiv:2604.20387v2`)**: subadditivity of
$d^{(\ell_\infty)}$ on nonempty compact planar sets together with global sharpness over all
$(\alpha, \beta) \in [0, \infty)^2$. -/
theorem corollary_l_infty_bound :
    (∀ A B : Set (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
        lpConvHausdorffDist ⊤ (A + B) ≤
          lpConvHausdorffDist ⊤ A + lpConvHausdorffDist ⊤ B) ∧
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
        A.Nonempty ∧ IsCompact A ∧ B.Nonempty ∧ IsCompact B ∧
        lpConvHausdorffDist ⊤ A = α ∧
        lpConvHausdorffDist ⊤ B = β ∧
        lpConvHausdorffDist ⊤ (A + B) =
          lpConvHausdorffDist ⊤ A + lpConvHausdorffDist ⊤ B) :=
  ⟨fun _ _ hA hAc hB hBc ↦ lpConvHausdorffDist_top_add_le hA hAc hB hBc,
   fun _ _ hα hβ ↦ lpConvHausdorffDist_top_add_sharp hα hβ⟩

end LInftyCase

end Papers.arxiv_2604_20387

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

public import Papers.arxiv_2604_20387.ClarksonInequality

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The Planar Triangle $\ell_p$ Hausdorff Bound

Formalization of Lemma 2.5 and its shortened v2 referee proof
under standard Lean axioms for Mark Meyer, *A sharp $p$-subadditive bound for the $l_p$ Hausdorff
distance from convex hull* (`arXiv:2604.20387v2`, lines 264–300 of `v2_main.tex`):

- `Papers.arxiv_2604_20387.lpConvHausdorffDist_triple_rpow_le`
- `Papers.arxiv_2604_20387.lpConvHausdorffDist_triangle_rpow_le`
- `Papers.arxiv_2604_20387.lpConvHausdorffDist_triangle_rpow_le_sides`
- `Papers.arxiv_2604_20387.lpConvHausdorffDist_isPlanarTriangle_rpow_le`
- `Papers.arxiv_2604_20387.lpConvHausdorffDist_triangle_le`
-/

public section

namespace Papers.arxiv_2604_20387

open Set
open scoped ENNReal Pointwise

private lemma lpNorm_nonneg {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lpNorm p x := by
  rw [← gauge_lpUnitBall_eq_lpNorm hp]; exact gauge_nonneg _

private lemma lpPointSetDist_le_of_mem {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x a : EuclideanSpace ℝ (Fin n)} {A : Set (EuclideanSpace ℝ (Fin n))} (ha : a ∈ A) :
    lpPointSetDist p x A ≤ lpNorm p (x - a) := by
  rw [lpPointSetDist_eq_kPointSetDist hp, ← gauge_lpUnitBall_eq_lpNorm hp]
  exact kPointSetDist_le_of_mem ha

private lemma min_le_half_add (X Y : ℝ) : min X Y ≤ (X + Y) / 2 := by
  linarith [min_le_left X Y, min_le_right X Y]

private lemma mem_convexHull_zero_pair {n : ℕ} {u v x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = s • u + t • v := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ z = s • u + t • v}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, a * t₁ + b * t₂, add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂),
      add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), ?_, by module⟩
    calc (a * s₁ + b * s₂) + (a * t₁ + b * t₂) = a * (s₁ + t₁) + b * (s₂ + t₂) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hst₁ ha)
          (mul_le_mul_of_nonneg_left hst₂ hb)
      _ = 1 := by linarith
  have hS_sub : ({0, u, v} : Set (EuclideanSpace ℝ (Fin n))) ⊆ S := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]; exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  exact convexHull_min hS_sub hS_conv hx

private lemma lpPointSetDist_zero_pair_le {p : ℝ} (hp : 1 ≤ p)
    (u v x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ convexHull ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 2)))) :
    lpPointSetDist (ENNReal.ofReal p) x {0, u, v} ≤
      (lpNorm (ENNReal.ofReal p) ((2 : ℝ)⁻¹ • (u + v)) +
        lpNorm (ENNReal.ofReal p) ((2 : ℝ)⁻¹ • (u - v))) / 2 := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let U : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (u + v)
  let V : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (u - v)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := mem_convexHull_zero_pair hx
  let α : ℝ := s + t
  let β : ℝ := s - t
  have hx_UV : s • u + t • v = α • U + β • V := by dsimp only [α, β, U, V]; module
  have hu_UV : u = U + V := by dsimp only [U, V]; module
  have hv_UV : v = U - V := by dsimp only [U, V]; module
  have hbound : ∀ (c₁ c₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      w ∈ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 2))) → s • u + t • v - w = c₁ • U + c₂ • V →
      lpPointSetDist (ENNReal.ofReal p) (s • u + t • v) {0, u, v} ≤
        |c₁| * lpNorm (ENNReal.ofReal p) U + |c₂| * lpNorm (ENNReal.ofReal p) V := by
    intro c₁ c₂ w hw hdiff
    calc lpPointSetDist (ENNReal.ofReal p) (s • u + t • v) {0, u, v}
        ≤ lpNorm (ENNReal.ofReal p) (s • u + t • v - w) := lpPointSetDist_le_of_mem hp1 hw
      _ = lpNorm (ENNReal.ofReal p) (c₁ • U + c₂ • V) := by rw [hdiff]
      _ ≤ lpNorm (ENNReal.ofReal p) (c₁ • U) + lpNorm (ENNReal.ofReal p) (c₂ • V) :=
            lpNorm_add_le hp1 _ _
      _ = |c₁| * lpNorm (ENNReal.ofReal p) U + |c₂| * lpNorm (ENNReal.ofReal p) V := by
            rw [lpNorm_smul hp1 c₁ U, lpNorm_smul hp1 c₂ V]
  have hd0 := hbound α β 0 (by simp) (by rw [sub_zero, hx_UV])
  rw [abs_of_nonneg (add_nonneg hs ht)] at hd0
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ] at hd0
    have hdu := hbound (α - 1) (β - 1) u (by simp) (by rw [hx_UV, hu_UV]; module)
    rw [abs_of_nonpos (sub_nonpos.mpr hst),
      abs_of_nonpos (sub_nonpos.mpr (by dsimp only [β]; linarith))] at hdu
    calc lpPointSetDist (ENNReal.ofReal p) (s • u + t • v) {0, u, v}
        ≤ min _ _ := le_min hd0 hdu
      _ ≤ (_ + _) / 2 := min_le_half_add _ _
      _ = (lpNorm (ENNReal.ofReal p) U + lpNorm (ENNReal.ofReal p) V) / 2 := by
          dsimp only [α, β]; ring
  · rw [abs_of_nonpos hβ] at hd0
    have hdv := hbound (α - 1) (β + 1) v (by simp) (by rw [hx_UV, hv_UV]; module)
    rw [abs_of_nonpos (sub_nonpos.mpr hst), abs_of_nonneg (by dsimp only [β]; linarith)] at hdv
    calc lpPointSetDist (ENNReal.ofReal p) (s • u + t • v) {0, u, v}
        ≤ min _ _ := le_min hd0 hdv
      _ ≤ (_ + _) / 2 := min_le_half_add _ _
      _ = (lpNorm (ENNReal.ofReal p) U + lpNorm (ENNReal.ofReal p) V) / 2 := by
          dsimp only [α, β]; ring

private lemma clarkson_factor_div_two (p : ℝ) :
    max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) / 2 = max 1 ((2 : ℝ) ^ (p - 2)) / (2 : ℝ) ^ p := by
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have h1 : (2 : ℝ) ^ (1 - p) / 2 = 1 / (2 : ℝ) ^ p := by
    rw [show (1 - p : ℝ) = 1 + -p by ring, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_neg two_pos.le, mul_div_cancel_left₀ _ two_ne_zero, one_div]
  have h2 : (2 : ℝ)⁻¹ / 2 = (2 : ℝ) ^ (p - 2) / (2 : ℝ) ^ p := by
    rw [show (p - 2 : ℝ) = p + (-2 : ℝ) by ring, Real.rpow_add two_pos,
      mul_div_cancel_left₀ _ h2p_pos.ne', Real.rpow_neg two_pos.le]; norm_num
  rcases le_total (1 : ℝ) ((2 : ℝ) ^ (p - 2)) with hle | hle
  · have hle' : (2 : ℝ) ^ (1 - p) ≤ (2 : ℝ)⁻¹ := by
      have hdiv := div_le_div_of_nonneg_right hle h2p_pos.le; rw [← h1, ← h2] at hdiv; linarith
    rw [max_eq_right hle, max_eq_right hle', h2]
  · have hle' : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (1 - p) := by
      have hdiv := div_le_div_of_nonneg_right hle h2p_pos.le; rw [← h1, ← h2] at hdiv; linarith
    rw [max_eq_left hle, max_eq_left hle', h1]

private lemma lpConvHausdorffDist_zero_pair_rpow_le {p : ℝ} (hp : 1 ≤ p)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    (lpConvHausdorffDist (ENNReal.ofReal p) {0, u, v}) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpNorm (ENNReal.ofReal p) u / 2) ^ p + (lpNorm (ENNReal.ofReal p) v / 2) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hK := isSymmetricConvexBody_lpUnitBall (n := 2) hp1
  have hne : ({0, u, v} : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, by simp⟩
  have hcomp : IsCompact ({0, u, v} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isCompact_singleton.insert u).insert 0
  let U : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (u + v)
  let V : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (u - v)
  have hd_le : lpConvHausdorffDist (ENNReal.ofReal p) {0, u, v} ≤
      (lpNorm (ENNReal.ofReal p) U + lpNorm (ENNReal.ofReal p) V) / 2 := by
    rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1, kConvHausdorffDist_le_iff hK hne hcomp]
    intro x hx; rw [← lpPointSetDist_eq_kPointSetDist hp1]
    exact lpPointSetDist_zero_pair_le hp u v x hx
  have hconv := (convexOn_rpow hp).2 (lpNorm_nonneg hp1 U) (lpNorm_nonneg hp1 V)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hd_nn : 0 ≤ lpConvHausdorffDist (ENNReal.ofReal p) {0, u, v} := by
    rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1]; exact kConvHausdorffDist_nonneg _ _
  have hd_rpow : (lpConvHausdorffDist (ENNReal.ofReal p) {0, u, v}) ^ p ≤
      ((lpNorm (ENNReal.ofReal p) U) ^ p + (lpNorm (ENNReal.ofReal p) V) ^ p) / 2 := by
    calc (lpConvHausdorffDist (ENNReal.ofReal p) {0, u, v}) ^ p
        ≤ ((lpNorm (ENNReal.ofReal p) U + lpNorm (ENNReal.ofReal p) V) / 2) ^ p :=
            Real.rpow_le_rpow hd_nn hd_le hp_pos.le
      _ ≤ 1 / 2 * (lpNorm (ENNReal.ofReal p) U) ^ p +
            1 / 2 * (lpNorm (ENNReal.ofReal p) V) ^ p := by
          rwa [show 1 / 2 * lpNorm (ENNReal.ofReal p) U + 1 / 2 * lpNorm (ENNReal.ofReal p) V =
            (lpNorm (ENNReal.ofReal p) U + lpNorm (ENNReal.ofReal p) V) / 2 by ring] at hconv
      _ = ((lpNorm (ENNReal.ofReal p) U) ^ p + (lpNorm (ENNReal.ofReal p) V) ^ p) / 2 := by ring
  have hclarkson :=
    div_le_div_of_nonneg_right (clarkson_inequality_lpNorm hp u v) (by norm_num : (0 : ℝ) ≤ 2)
  refine hd_rpow.trans (hclarkson.trans_eq ?_)
  calc max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) *
          ((lpNorm (ENNReal.ofReal p) u) ^ p + (lpNorm (ENNReal.ofReal p) v) ^ p) / 2
      = (max ((2 : ℝ) ^ (1 - p)) ((2 : ℝ)⁻¹) / 2) *
          ((lpNorm (ENNReal.ofReal p) u) ^ p + (lpNorm (ENNReal.ofReal p) v) ^ p) := by ring
    _ = (max 1 ((2 : ℝ) ^ (p - 2)) / (2 : ℝ) ^ p) *
          ((lpNorm (ENNReal.ofReal p) u) ^ p + (lpNorm (ENNReal.ofReal p) v) ^ p) := by
        rw [clarkson_factor_div_two p]
    _ = max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpNorm (ENNReal.ofReal p) u) ^ p / (2 : ℝ) ^ p +
            (lpNorm (ENNReal.ofReal p) v) ^ p / (2 : ℝ) ^ p) := by ring
    _ = max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpNorm (ENNReal.ofReal p) u / 2) ^ p + (lpNorm (ENNReal.ofReal p) v / 2) ^ p) := by
        rw [Real.div_rpow (lpNorm_nonneg hp1 u) two_pos.le,
          Real.div_rpow (lpNorm_nonneg hp1 v) two_pos.le]

/-- **Planar triple $\ell_p$ Hausdorff bound**: for $1 \le p < \infty$ and $v_0, v_1, v_2 \in
\mathbb{R}^2$, $(d^{(\ell_p)}(\{v_0, v_1, v_2\}))^p \le \max\{1, 2^{p - 2}\} \bigl((\|v_1 - v_0\|_p
/ 2)^p + (\|v_2 - v_0\|_p / 2)^p\bigr)$. -/
theorem lpConvHausdorffDist_triple_rpow_le {p : ℝ} (hp : 1 ≤ p)
    (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (lpConvHausdorffDist (ENNReal.ofReal p) {v₀, v₁, v₂}) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpNorm (ENNReal.ofReal p) (v₁ - v₀) / 2) ^ p +
          (lpNorm (ENNReal.ofReal p) (v₂ - v₀) / 2) ^ p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hvadd :
      v₀ +ᵥ ({0, v₁ - v₀, v₂ - v₀} : Set (EuclideanSpace ℝ (Fin 2))) = {v₀, v₁, v₂} := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add]
    refine ⟨fun ⟨z, hz, hy⟩ ↦ by rcases hz with rfl | rfl | rfl <;> simp [← hy], fun hy ↦ ?_⟩
    rcases hy with hy | hy | hy <;> rw [hy]
    · exact ⟨0, Or.inl rfl, add_zero v₀⟩
    · exact ⟨v₁ - v₀, Or.inr (Or.inl rfl), add_sub_cancel v₀ v₁⟩
    · exact ⟨v₂ - v₀, Or.inr (Or.inr rfl), add_sub_cancel v₀ v₂⟩
  rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1, ← hvadd, kConvHausdorffDist_vadd,
    ← lpConvHausdorffDist_eq_kConvHausdorffDist hp1]
  exact lpConvHausdorffDist_zero_pair_rpow_le hp (v₁ - v₀) (v₂ - v₀)

/-- **Planar triangle $\ell_p$ Hausdorff bound** on `IsPlanarTriangle` for $1 \le p < \infty$
and vertex set $\mathrm{vert}(T) = \{v_0, v_1, v_2\}$. -/
theorem lpConvHausdorffDist_isPlanarTriangle_rpow_le {p : ℝ} (hp : 1 ≤ p)
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsPlanarTriangle T)
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : extremePoints ℝ T = {v₀, v₁, v₂}) :
    (lpConvHausdorffDist (ENNReal.ofReal p) (extremePoints ℝ T)) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpNorm (ENNReal.ofReal p) (v₁ - v₀) / 2) ^ p +
          (lpNorm (ENNReal.ofReal p) (v₂ - v₀) / 2) ^ p) := by
  obtain ⟨w, hw, rfl⟩ := isPlanarTriangle_iff.mp hT
  rw [IsPlanarTriangle.extremePoints_eq_range hw] at hv ⊢
  rw [hv]
  exact lpConvHausdorffDist_triple_rpow_le hp v₀ v₁ v₂

/-- **Planar triangle $\ell_p$ Hausdorff bound with arbitrary side selection**: for
$1 \le p < \infty$, affinely independent $v : \mathrm{Fin}\ 3 \to \mathbb{R}^2$, and distinct
$i_0, i_1, i_2 \in \mathrm{Fin}\ 3$, $(d^{(\ell_p)}(\mathrm{range}(v)))^p \le \max\{1, 2^{p - 2}\}
\bigl((\|v_{i_0} - v_{i_1}\|_p / 2)^p + (\|v_{i_0} - v_{i_2}\|_p / 2)^p\bigr)$. -/
theorem lpConvHausdorffDist_triangle_rpow_le_sides {p : ℝ} (hp : 1 ≤ p)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : AffineIndependent ℝ v)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    (lpConvHausdorffDist (ENNReal.ofReal p) (Set.range v)) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpNorm (ENNReal.ofReal p) (v i₀ - v i₁) / 2) ^ p +
          (lpNorm (ENNReal.ofReal p) (v i₀ - v i₂) / 2) ^ p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hcov : ∀ i : Fin 3, i = i₀ ∨ i = i₁ ∨ i = i₂ := fun i ↦ by
    simp only [Fin.ext_iff] at h01 h02 h12 ⊢; omega
  have hrange : Set.range v = {v i₀, v i₁, v i₂} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hcov i with rfl | rfl | rfl <;>
        [exact Or.inl hi.symm; exact Or.inr (Or.inl hi.symm); exact Or.inr (Or.inr hi.symm)]
    · rcases hx with rfl | rfl | rfl <;> [exact ⟨i₀, rfl⟩; exact ⟨i₁, rfl⟩; exact ⟨i₂, rfl⟩]
  have hext : extremePoints ℝ (convexHull ℝ (Set.range v)) = {v i₀, v i₁, v i₂} :=
    (IsPlanarTriangle.extremePoints_eq_range hv).trans hrange
  rw [← IsPlanarTriangle.extremePoints_eq_range hv,
    show v i₀ - v i₁ = -(v i₁ - v i₀) by abel,
    show v i₀ - v i₂ = -(v i₂ - v i₀) by abel, lpNorm_neg hp1, lpNorm_neg hp1]
  exact lpConvHausdorffDist_isPlanarTriangle_rpow_le hp (isPlanarTriangle_iff.mpr ⟨v, hv, rfl⟩) hext

/-- **Planar triangle $\ell_p$ Hausdorff bound** in $p$-th power form for affinely independent
$v : \mathrm{Fin}\ 3 \to \mathbb{R}^2$ and $1 \le p < \infty$. -/
theorem lpConvHausdorffDist_triangle_rpow_le {p : ℝ} (hp : 1 ≤ p)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : AffineIndependent ℝ v) :
    (lpConvHausdorffDist (ENNReal.ofReal p) (Set.range v)) ^ p ≤
      max 1 ((2 : ℝ) ^ (p - 2)) *
        ((lpNorm (ENNReal.ofReal p) (v 0 - v 1) / 2) ^ p +
          (lpNorm (ENNReal.ofReal p) (v 0 - v 2) / 2) ^ p) :=
  lpConvHausdorffDist_triangle_rpow_le_sides hp hv (by decide) (by decide) (by decide)

/-- **Planar triangle $\ell_p$ Hausdorff bound** in $1/p$-th power form for affinely independent
$v : \mathrm{Fin}\ 3 \to \mathbb{R}^2$ and $1 \le p < \infty$. -/
theorem lpConvHausdorffDist_triangle_le {p : ℝ} (hp : 1 ≤ p)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : AffineIndependent ℝ v) :
    lpConvHausdorffDist (ENNReal.ofReal p) (Set.range v) ≤
      max 1 ((2 : ℝ) ^ ((p - 2) / p)) *
        ((lpNorm (ENNReal.ofReal p) (v 0 - v 1) / 2) ^ p +
          (lpNorm (ENNReal.ofReal p) (v 0 - v 2) / 2) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hd_nn : 0 ≤ lpConvHausdorffDist (ENNReal.ofReal p) (Set.range v) := by
    rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp1]; exact kConvHausdorffDist_nonneg _ _
  have hS_nn : 0 ≤ (lpNorm (ENNReal.ofReal p) (v 0 - v 1) / 2) ^ p +
      (lpNorm (ENNReal.ofReal p) (v 0 - v 2) / 2) ^ p :=
    add_nonneg (Real.rpow_nonneg (div_nonneg (lpNorm_nonneg hp1 _) two_pos.le) p)
      (Real.rpow_nonneg (div_nonneg (lpNorm_nonneg hp1 _) two_pos.le) p)
  have hc_rpow : (max 1 ((2 : ℝ) ^ (p - 2))) ^ (1 / p) = max 1 ((2 : ℝ) ^ ((p - 2) / p)) := by
    rcases le_or_gt p 2 with hp2 | hp2
    · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr hp2)),
        Real.one_rpow, max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp2) hp_pos.le))]
    · rw [max_eq_right (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp2.le)),
        max_eq_right (Real.one_le_rpow (by norm_num)
          (div_nonneg (sub_nonneg.mpr hp2.le) hp_pos.le)),
        ← Real.rpow_mul two_pos.le, mul_one_div]
  calc lpConvHausdorffDist (ENNReal.ofReal p) (Set.range v)
      = ((lpConvHausdorffDist (ENNReal.ofReal p) (Set.range v)) ^ p) ^ (1 / p) := by
          rw [one_div]; exact (Real.rpow_rpow_inv hd_nn hp_pos.ne').symm
    _ ≤ (max 1 ((2 : ℝ) ^ (p - 2)) *
          ((lpNorm (ENNReal.ofReal p) (v 0 - v 1) / 2) ^ p +
            (lpNorm (ENNReal.ofReal p) (v 0 - v 2) / 2) ^ p)) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hd_nn p)
            (lpConvHausdorffDist_triangle_rpow_le hp hv) (by positivity)
    _ = (max 1 ((2 : ℝ) ^ (p - 2))) ^ (1 / p) *
          ((lpNorm (ENNReal.ofReal p) (v 0 - v 1) / 2) ^ p +
            (lpNorm (ENNReal.ofReal p) (v 0 - v 2) / 2) ^ p) ^ (1 / p) :=
          Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) hS_nn
    _ = max 1 ((2 : ℝ) ^ ((p - 2) / p)) *
          ((lpNorm (ENNReal.ofReal p) (v 0 - v 1) / 2) ^ p +
            (lpNorm (ENNReal.ofReal p) (v 0 - v 2) / 2) ^ p) ^ (1 / p) := by rw [hc_rpow]

end Papers.arxiv_2604_20387

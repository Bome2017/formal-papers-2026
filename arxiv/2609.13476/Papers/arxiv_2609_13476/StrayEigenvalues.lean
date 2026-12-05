module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13476.QuotientPerturbation

/-!
# Scaled Eigenvector Equations and Stray-Eigenvalue Uniform Bounds

This module formalizes the block component decomposition for eigenvectors of $\widetilde{B}_t$,
the $O(1)$ uniform bound for the two stray eigenvalues near zero, and the vanishing of the
stray-mode positive $p$-energy contribution divided by $n^{p - 2}$ from Section 2 of Koyar
Afrasyab, *"Edge-addition monotonicity of positive $p$-energy fails for every $p \ge 1$"*
(`arXiv:2609.13476`).

## Main declarations

- `Papers.arxiv_2609_13476.mulVec_scaledQuotientMatrix_components`: endpoint and core equations
  for an eigenvector `(x, y, z)` of `scaledQuotientMatrix k n d t`.
- `Papers.arxiv_2609_13476.inner_eq_sum_of_sub_mulVec`: Fourier-sine coefficient identity for
  `(scaledCoreMatrix k n d - μ • 1) *ᵥ y = w`.
- `Papers.arxiv_2609_13476.eigenvalues₀_chainQuotientMatrix_eq`: rescaling relation between the
  sorted eigenvalues of `chainQuotientMatrix` and `scaledQuotientMatrix`.
- `Papers.arxiv_2609_13476.tendsto_stray_mode_energy_zero`: vanishing of the stray-eigenvalue
  contribution to `(matrixPosEnergy (isHermitian_chainQuotientMatrix ...) p) / n ^ (p - 2)` for
  `p > 2`.

## Source correspondence

Corresponds to `arXiv:2609.13476` (`main.tex`, Section 2, lines 153–168 and 211–239):
- Scaled endpoint and core equations `\eqref{eq:scaled-end1}`--`\eqref{eq:scaled-end2}`:
  `mulVec_scaledQuotientMatrix_components`.
- Stray-eigenvalue bound `\eqref{eq:small-core-bound}`--`\eqref{eq:stray-O1}` and negligible
  $O(1) = o(n^{p-2})$ positive-energy contribution: `tendsto_stray_mode_energy_zero`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_13476

section StrayModes

/-- Splits the squared coordinates of a vector in `Fin (k + 2) → ℝ` into endpoint `0`, the
interior `Fin k`, and endpoint `k + 1`. -/
theorem fin_k_add_two_split {k : ℕ} (v : Fin (k + 2) → ℝ) :
    ∑ p : Fin (k + 2), v p ^ 2 =
      v 0 ^ 2 + (∑ i : Fin k, v ⟨i.val + 1, by omega⟩ ^ 2) + v ⟨k + 1, by omega⟩ ^ 2 :=
  sum_fin_add_two (fun p ↦ v p ^ 2)

/-- Endpoint and core equations for an eigenvector `v` of `scaledQuotientMatrix k n d t` with
eigenvalue `μ` (`main.tex`, eqs. (7)--(9)). -/
theorem mulVec_scaledQuotientMatrix_components {k n d : ℕ} (hn : 1 ≤ n) (t μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (k + 2))) (hv : scaledQuotientMatrix k n d t *ᵥ ⇑v = μ • ⇑v) :
    let x := v 0
    let z := v ⟨k + 1, by omega⟩
    let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ v ⟨i.val + 1, by omega⟩
    μ * x = (if hk : 1 ≤ k then (Real.sqrt (n : ℝ))⁻¹ * y ⟨0, hk⟩ else 0) + (t / (n : ℝ)) * z ∧
      μ * z = (if hk : 1 ≤ k then (Real.sqrt (n : ℝ))⁻¹ * y ⟨k - 1, by omega⟩ else 0) +
        (t / (n : ℝ)) * x ∧
      (scaledCoreMatrix k n d - μ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ ⇑y =
        -(Real.sqrt (n : ℝ))⁻¹ •
          (fun i : Fin k ↦ (if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_div : (1 : ℝ) / (n : ℝ) * Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    calc (1 : ℝ) / (n : ℝ) * Real.sqrt (n : ℝ)
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) := by
          rw [one_div, Real.mul_self_sqrt hn_pos.le]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', mul_one]
  have hsqrt_inv : (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    simpa [one_div] using hsqrt_div
  refine ⟨?_, ?_, ?_⟩
  · have hrow := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, scaledQuotientMatrix_apply, Pi.smul_apply, smul_eq_mul]
      at hrow
    rw [sum_fin_add_two] at hrow
    simp only [chainQuotientMatrix_zero_zero, chainQuotientMatrix_zero_last,
      chainQuotientMatrix_zero_block, mul_zero, zero_mul, zero_add] at hrow
    have hsum : ∑ i : Fin k, ((1 : ℝ) / (n : ℝ) *
        (if i.val = 0 then Real.sqrt (n : ℝ) else 0)) * v ⟨i.val + 1, by omega⟩ =
        if _ : 1 ≤ k then (Real.sqrt (n : ℝ))⁻¹ * v ⟨1, by omega⟩ else 0 := by
      rcases k with _ | k'
      · simp
      · rw [dite_eq_left (by omega), Finset.sum_eq_single (0 : Fin (k' + 1))]
        · simp only [Fin.val_zero, ↓reduceIte, hsqrt_div]
        · intro i _ hi; simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsum] at hrow
    by_cases hk : 1 ≤ k
    · rw [dite_eq_left hk] at hrow ⊢
      change _ = (Real.sqrt (n : ℝ))⁻¹ * v ⟨1, by omega⟩ + t / (n : ℝ) * v ⟨k + 1, by omega⟩
      rw [← hrow]; ring
    · rw [dite_eq_right hk] at hrow ⊢; rw [← hrow]; ring
  · have hrow := congrFun hv ⟨k + 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, scaledQuotientMatrix_apply, Pi.smul_apply, smul_eq_mul]
      at hrow
    rw [sum_fin_add_two] at hrow
    simp only [chainQuotientMatrix_last_zero, chainQuotientMatrix_last_last,
      chainQuotientMatrix_last_block, mul_zero, zero_mul, add_zero] at hrow
    have hsum : ∑ i : Fin k, ((1 : ℝ) / (n : ℝ) *
        (if i.val = k - 1 then Real.sqrt (n : ℝ) else 0)) * v ⟨i.val + 1, by omega⟩ =
        if _ : 1 ≤ k then (Real.sqrt (n : ℝ))⁻¹ * v ⟨(k - 1) + 1, by omega⟩ else 0 := by
      rcases k with _ | k'
      · simp
      · rw [dite_eq_left (by omega), Finset.sum_eq_single (⟨k', by omega⟩ : Fin (k' + 1))]
        · simp only [Nat.add_sub_cancel, ↓reduceIte, hsqrt_div]
        · intro i _ hi; simp [show i.val ≠ k' from fun h ↦ hi (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsum] at hrow
    by_cases hk : 1 ≤ k
    · rw [dite_eq_left hk] at hrow ⊢
      change _ = (Real.sqrt (n : ℝ))⁻¹ * v ⟨k - 1 + 1, by omega⟩ + t / (n : ℝ) * v 0
      rw [← hrow]; ring
    · rw [dite_eq_right hk] at hrow ⊢; rw [← hrow]; ring
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext i
    have hrow := congrFun hv ⟨i.val + 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, scaledQuotientMatrix_apply, Pi.smul_apply, smul_eq_mul]
      at hrow
    rw [sum_fin_add_two] at hrow
    simp only [chainQuotientMatrix_block_zero, chainQuotientMatrix_block_last,
      chainQuotientMatrix_block_block] at hrow
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, scaledCoreMatrix_apply]
    have hQsum : ∑ j : Fin k, ((if i = j then 1 - (1 : ℝ) / (n : ℝ) else 0) +
          ((d : ℝ) / (n : ℝ)) * (SimpleGraph.pathGraph k).adjMatrix ℝ i j) *
          v ⟨j.val + 1, by omega⟩ =
        ∑ j : Fin k, ((1 : ℝ) / (n : ℝ) * (if i = j then (n : ℝ) - 1
          else if (SimpleGraph.pathGraph k).Adj i j then (d : ℝ) else 0)) *
          v ⟨j.val + 1, by omega⟩ := Finset.sum_congr rfl fun j _ ↦ by
      congr 1; by_cases hij : i = j
      · subst hij; simp [SimpleGraph.adjMatrix_apply]; field_simp
      · simp [hij, SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
    change (∑ j : Fin k, ((if i = j then 1 - (1 : ℝ) / (n : ℝ) else 0) +
        ((d : ℝ) / (n : ℝ)) * (SimpleGraph.pathGraph k).adjMatrix ℝ i j) *
        v ⟨j.val + 1, by omega⟩) - μ * v ⟨i.val + 1, by omega⟩ = _
    rw [hQsum]
    have hx0 : ((1 : ℝ) / (n : ℝ) * (if i.val = 0 then Real.sqrt (n : ℝ) else 0)) * v 0 =
        (Real.sqrt (n : ℝ))⁻¹ * (if i.val = 0 then v 0 else 0) := by
      by_cases h : i.val = 0 <;> simp [h, hsqrt_inv]
    have hzk : ((1 : ℝ) / (n : ℝ) * (if i.val = k - 1 then Real.sqrt (n : ℝ) else 0)) *
        v ⟨k + 1, by omega⟩ =
        (Real.sqrt (n : ℝ))⁻¹ * (if i.val = k - 1 then v ⟨k + 1, by omega⟩ else 0) := by
      by_cases h : i.val = k - 1 <;> simp [h, hsqrt_inv]
    linarith [hrow, hx0, hzk]

private lemma scaledCoreMatrix_mulVec_pathSineBasis {k n d : ℕ} (j : Fin k) :
    scaledCoreMatrix k n d *ᵥ ⇑(pathSineBasis k j) =
      ((1 - (1 : ℝ) / (n : ℝ)) + ((d : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j) •
        ⇑(pathSineBasis k j) := by
  have h1 := adjMatrix_pathGraph_mulVec_pathSineBasis (k := k) j
  rw [scaledCoreMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, h1, smul_smul, add_smul]

/-- Spectral projection identity for `(scaledCoreMatrix k n d - μ • 1) *ᵥ y = w` along the sine
eigenbasis `pathSineBasis k`. -/
theorem inner_eq_sum_of_sub_mulVec {k n d : ℕ} (μ : ℝ)
    (y w : EuclideanSpace ℝ (Fin k))
    (hw : (scaledCoreMatrix k n d - μ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ ⇑y = ⇑w)
    (j : Fin k) :
    ((1 - (1 : ℝ) / (n : ℝ) + ((d : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j) - μ) *
      ⟪pathSineBasis k j, y⟫_ℝ = ⟪pathSineBasis k j, w⟫_ℝ := by
  have hsymm : (scaledCoreMatrix k n d)ᵀ = scaledCoreMatrix k n d :=
    (isSymm_scaledCoreMatrix k n d).eq
  have hdot : ∀ u : EuclideanSpace ℝ (Fin k), ∀ z : Fin k → ℝ,
      dotProduct ⇑u z = ⟪u, WithLp.toLp 2 z⟫_ℝ := fun u z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hl : ⟪pathSineBasis k j, w⟫_ℝ =
      ⟪pathSineBasis k j, WithLp.toLp 2 ((scaledCoreMatrix k n d) *ᵥ ⇑y)⟫_ℝ -
        μ * ⟪pathSineBasis k j, y⟫_ℝ := by
    rw [← hdot _ ⇑w, ← hw, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hdot, hdot]
  have hmul : ⟪pathSineBasis k j, WithLp.toLp 2 ((scaledCoreMatrix k n d) *ᵥ ⇑y)⟫_ℝ =
      (1 - (1 : ℝ) / (n : ℝ) + ((d : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j) *
        ⟪pathSineBasis k j, y⟫_ℝ := by
    rw [← hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      scaledCoreMatrix_mulVec_pathSineBasis j, smul_dotProduct, smul_eq_mul, hdot]
  rw [hl, hmul]; ring

private lemma scaledCoreMatrix_inv_bound {k : ℕ} {d : ℕ → ℕ} {c δ : ℝ}
    (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hδ : 0 < δ) (hgap : ∀ j : Fin k, δ ≤ |limitQuotientEigenvalue k c j|) :
    ∀ᶠ n in atTop, ∀ (μ : ℝ) (_hμ : |μ| ≤ δ / 4) (y w : EuclideanSpace ℝ (Fin k)),
      (scaledCoreMatrix k n (d n) - μ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ ⇑y = ⇑w →
      ‖y‖ ≤ (2 / δ) * ‖w‖ := by
  have hlim_eig : ∀ j : Fin k,
      Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ) +
        ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j) - limitQuotientEigenvalue k c j)
        atTop (nhds 0) := fun j ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun n ↦ ((d n : ℝ) / (n : ℝ) - c) *
        SimpleGraph.pathAdjEigenvalue k j) atTop (nhds 0) := by
      simpa using (hd.sub (tendsto_const_nhds (x := c))).mul_const _
    have hrewrite : (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ) +
        ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j) -
        limitQuotientEigenvalue k c j) =
        fun n : ℕ ↦ -((1 : ℝ) / (n : ℝ)) +
          ((d n : ℝ) / (n : ℝ) - c) * SimpleGraph.pathAdjEigenvalue k j := by
      ext n; rw [limitQuotientEigenvalue_apply]; ring
    rw [hrewrite]; simpa using hinv.neg.add hdiff
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ j : Fin k,
      |(1 - (1 : ℝ) / (n : ℝ) + ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j) -
        limitQuotientEigenvalue k c j| < δ / 4 := by
    rw [eventually_all]
    intro j
    have hball : ∀ᶠ y : ℝ in nhds 0, |y| < δ / 4 := by
      have hmem : Metric.ball (0 : ℝ) (δ / 4) ∈ nhds (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      exact Filter.Eventually.mono hmem fun y hy ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact (hlim_eig j).eventually hball
  filter_upwards [hsmall] with n hsn μ hμ y w hyw
  have hsq : ‖y‖ ^ 2 ≤ ((2 / δ) * ‖w‖) ^ 2 := by
    rw [← (pathSineBasis k).sum_sq_norm_inner_right y, mul_pow,
      ← (pathSineBasis k).sum_sq_norm_inner_right w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hrel := inner_eq_sum_of_sub_mulVec μ y w hyw j
    set eig_n :=
      1 - (1 : ℝ) / (n : ℝ) + ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k j
    have heig_diff : δ / 2 ≤ |eig_n - μ| := by
      have h1 := hgap j
      have h2 := (hsn j).le
      have h3 : |limitQuotientEigenvalue k c j| ≤
          |limitQuotientEigenvalue k c j - eig_n| + |eig_n| := by
        simpa [sub_add_cancel] using abs_add_le (limitQuotientEigenvalue k c j - eig_n) eig_n
      have h4 : |eig_n| ≤ |eig_n - μ| + |μ| := by
        simpa [sub_add_cancel] using abs_add_le (eig_n - μ) μ
      rw [abs_sub_comm] at h3
      linarith
    have hin : (δ / 2) * |⟪pathSineBasis k j, y⟫_ℝ| ≤ |⟪pathSineBasis k j, w⟫_ℝ| := by
      calc (δ / 2) * |⟪pathSineBasis k j, y⟫_ℝ|
          ≤ |eig_n - μ| * |⟪pathSineBasis k j, y⟫_ℝ| :=
            mul_le_mul_of_nonneg_right heig_diff (abs_nonneg _)
        _ = |(eig_n - μ) * ⟪pathSineBasis k j, y⟫_ℝ| := (abs_mul _ _).symm
        _ = |⟪pathSineBasis k j, w⟫_ℝ| := by rw [hrel]
    have hnorm : ‖⟪pathSineBasis k j, y⟫_ℝ‖ ≤ (2 / δ) * ‖⟪pathSineBasis k j, w⟫_ℝ‖ := by
      simp only [Real.norm_eq_abs]
      calc |⟪pathSineBasis k j, y⟫_ℝ|
          = (2 / δ) * ((δ / 2) * |⟪pathSineBasis k j, y⟫_ℝ|) := by field_simp
        _ ≤ (2 / δ) * |⟪pathSineBasis k j, w⟫_ℝ| := mul_le_mul_of_nonneg_left hin (by positivity)
    calc ‖⟪pathSineBasis k j, y⟫_ℝ‖ ^ 2
        ≤ ((2 / δ) * ‖⟪pathSineBasis k j, w⟫_ℝ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (2 / δ) ^ 2 * ‖⟪pathSineBasis k j, w⟫_ℝ‖ ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma stray_eigenvalue_real_bound {n μ x z y₀ yₖ yn t δ : ℝ}
    (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ : 0 < δ)
    (hl : 4 / (δ * Real.sqrt n) ≤ 1 / 2) (hy_nonneg : 0 ≤ yn)
    (hunit : x ^ 2 + yn ^ 2 + z ^ 2 = 1)
    (hy_q : yn ≤ (2 / (δ * Real.sqrt n)) * Real.sqrt (x ^ 2 + z ^ 2))
    (hy0k_sq : y₀ ^ 2 + yₖ ^ 2 ≤ yn ^ 2)
    (hx : μ * x = (Real.sqrt n)⁻¹ * y₀ + (t / n) * z)
    (hz : μ * z = (Real.sqrt n)⁻¹ * yₖ + (t / n) * x) :
    |n * μ| ≤ 2 / δ + 1 := by
  have hn_pos : 0 < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  set q := Real.sqrt (x ^ 2 + z ^ 2)
  have hq_sq : q ^ 2 = x ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have h2_le_4 : 2 / (δ * Real.sqrt n) ≤ 4 / (δ * Real.sqrt n) := by gcongr; norm_num
  have hy_half : yn ≤ (1 / 2) * q :=
    hy_q.trans (mul_le_mul_of_nonneg_right (h2_le_4.trans hl) (Real.sqrt_nonneg _))
  have hq_pos : 0 < q := by
    by_contra hle; push Not at hle
    have hq0 : q = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    have hy0 : yn = 0 := le_antisymm (hy_half.trans (by rw [hq0, mul_zero])) hy_nonneg
    have hxz0 : x ^ 2 + z ^ 2 = 0 := by rw [← hq_sq, hq0]; norm_num
    nlinarith [hy0]
  have hA_sq : (Real.sqrt n * y₀) ^ 2 + (Real.sqrt n * yₖ) ^ 2 ≤ ((2 / δ) * q) ^ 2 := by
    have h3 : yn ^ 2 ≤ ((2 / (δ * Real.sqrt n)) * q) ^ 2 := pow_le_pow_left₀ hy_nonneg hy_q 2
    have hcalc : n * ((2 / (δ * Real.sqrt n)) * q) ^ 2 = ((2 / δ) * q) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, hsq_n]; field_simp
    calc (Real.sqrt n * y₀) ^ 2 + (Real.sqrt n * yₖ) ^ 2
        = n * (y₀ ^ 2 + yₖ ^ 2) := by rw [mul_pow, mul_pow, hsq_n]; ring
      _ ≤ n * yn ^ 2 := mul_le_mul_of_nonneg_left hy0k_sq hn_pos.le
      _ ≤ n * ((2 / (δ * Real.sqrt n)) * q) ^ 2 := mul_le_mul_of_nonneg_left h3 hn_pos.le
      _ = ((2 / δ) * q) ^ 2 := hcalc
  have hndiv : n * (Real.sqrt n)⁻¹ = Real.sqrt n := by
    calc n * (Real.sqrt n)⁻¹
        = (Real.sqrt n * Real.sqrt n) * (Real.sqrt n)⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  have h1 : n * μ * x = Real.sqrt n * y₀ + t * z := by
    calc n * μ * x = n * (μ * x) := by ring
      _ = n * ((Real.sqrt n)⁻¹ * y₀ + (t / n) * z) := by rw [hx]
      _ = (n * (Real.sqrt n)⁻¹) * y₀ + (n * (t / n)) * z := by ring
      _ = Real.sqrt n * y₀ + t * z := by rw [hndiv, mul_div_cancel₀ t hn_pos.ne']
  have h2 : n * μ * z = Real.sqrt n * yₖ + t * x := by
    calc n * μ * z = n * (μ * z) := by ring
      _ = n * ((Real.sqrt n)⁻¹ * yₖ + (t / n) * x) := by rw [hz]
      _ = (n * (Real.sqrt n)⁻¹) * yₖ + (n * (t / n)) * x := by ring
      _ = Real.sqrt n * yₖ + t * x := by rw [hndiv, mul_div_cancel₀ t hn_pos.ne']
  set a₀ := Real.sqrt n * y₀; set a₁ := Real.sqrt n * yₖ
  have hB_sq : (t * z) ^ 2 + (t * x) ^ 2 ≤ q ^ 2 := by
    have htsq : t ^ 2 ≤ 1 := by nlinarith
    calc (t * z) ^ 2 + (t * x) ^ 2 = t ^ 2 * (x ^ 2 + z ^ 2) := by ring
      _ ≤ 1 * (x ^ 2 + z ^ 2) := mul_le_mul_of_nonneg_right htsq (by positivity)
      _ = q ^ 2 := by rw [one_mul, hq_sq]
  have hcs : a₀ * (t * z) + a₁ * (t * x) ≤ ((2 / δ) * q) * q := by
    have h1cs : (a₀ * (t * z) + a₁ * (t * x)) ^ 2 ≤
        (a₀ ^ 2 + a₁ ^ 2) * ((t * z) ^ 2 + (t * x) ^ 2) := by
      nlinarith [sq_nonneg (a₀ * (t * x) - a₁ * (t * z))]
    have h2cs : (a₀ ^ 2 + a₁ ^ 2) * ((t * z) ^ 2 + (t * x) ^ 2) ≤ (((2 / δ) * q) * q) ^ 2 :=
      (mul_le_mul hA_sq hB_sq (by positivity) (by positivity)).trans_eq (by ring)
    exact (abs_le_of_sq_le_sq' (h1cs.trans h2cs) (by positivity)).2
  have hnorm : |n * μ * q| ≤ (2 / δ + 1) * q := by
    have hsq' : (n * μ * q) ^ 2 ≤ ((2 / δ + 1) * q) ^ 2 := by
      rw [mul_pow, show (n * μ) ^ 2 * q ^ 2 = (n * μ * x) ^ 2 + (n * μ * z) ^ 2 from by
        rw [hq_sq]; ring, h1, h2]
      calc (a₀ + t * z) ^ 2 + (a₁ + t * x) ^ 2
          = (a₀ ^ 2 + a₁ ^ 2) + 2 * (a₀ * (t * z) + a₁ * (t * x)) +
              ((t * z) ^ 2 + (t * x) ^ 2) := by ring
        _ ≤ ((2 / δ) * q) ^ 2 + 2 * (((2 / δ) * q) * q) + q ^ 2 := by linarith
        _ = ((2 / δ + 1) * q) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq' (by positivity))
  rw [abs_mul, abs_of_pos hq_pos] at hnorm
  exact le_of_mul_le_mul_right hnorm hq_pos

/-- Eventually in `n`, `c / √n ≤ b` for any `c : ℝ` and `0 < b`. -/
theorem tendsto_const_div_sqrt_le (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, c / Real.sqrt (n : ℝ) ≤ b := by
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0 ^ 2), fun n hn ↦ by
      have h1 : max B 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h2 : max B 0 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (le_max_right B 0)]; exact Real.sqrt_le_sqrt h1
      exact (le_max_left B 0).trans h2⟩
  exact ((tendsto_const_nhds.div_atTop hs).eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

private lemma exists_stray_eigenvalues_bounded {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ} {c : ℝ}
    (hc0 : 0 < c) (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ m : Fin (Fintype.card (Fin (k + 2))),
        limitPosCount k c ≤ m.val → m.val < limitPosCount k c + 2 →
        |(n : ℝ) * (isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m| ≤ C := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := (Finset.univ : Finset (Fin k)).inf' hne
    (fun j ↦ |limitQuotientEigenvalue k c j|)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ abs_pos.mpr (hQ j)
  have hgap : ∀ j : Fin k, δ ≤ |limitQuotientEigenvalue k c j| :=
    fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  refine ⟨2 / δ + 1, by positivity, ?_⟩
  have hweyl := tendsto_uniform_eigenvalues₀_scaledQuotientMatrix k hd
    (show 0 < δ / 4 by positivity)
  have hcore := scaledCoreMatrix_inv_bound hd hδ_pos hgap
  have hlarge : ∀ᶠ n : ℕ in atTop, (4 / (δ * Real.sqrt (n : ℝ))) ≤ 1 / 2 :=
    (tendsto_const_div_sqrt_le (4 / δ) (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun n h ↦ by
      simpa [div_div] using h
  filter_upwards [Filter.eventually_ge_atTop 1, hweyl, hcore, hlarge]
    with n hn hweyl_n hcore_n hl_n t ht m hm1 hm2
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let hB := isHermitian_scaledQuotientMatrix k n (d n) t
  let idx := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (k + 2)))) m
  let v : EuclideanSpace ℝ (Fin (k + 2)) := hB.eigenvectorBasis idx
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal idx idx]
    simp
  set μ := hB.eigenvalues₀ m
  have hv_eig : scaledQuotientMatrix k n (d n) t *ᵥ ⇑v = μ • ⇑v := by
    dsimp [v, μ]; rw [← hB.eigenvalues_apply_equivOfCardEq m]; exact hB.mulVec_eigenvectorBasis idx
  have hμ_small : |μ| ≤ δ / 4 := by
    have := hweyl_n t ht m
    rw [eigenvalues₀_limitPaddedMatrix_zero hc0 hQ hm1 hm2, sub_zero] at this; exact this.le
  obtain ⟨hx, hz, hy⟩ := mulVec_scaledQuotientMatrix_components hn t μ v hv_eig
  set x := v 0; set z := v ⟨k + 1, by omega⟩
  let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ v ⟨i.val + 1, by omega⟩
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦
    -(Real.sqrt (n : ℝ))⁻¹ * ((if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0))
  have hy_bound : ‖y‖ ≤ (2 / δ) * ‖w‖ := hcore_n μ hμ_small y w
    (hy.trans (by ext i; simp [w, Pi.smul_apply, smul_eq_mul]))
  have h0_ne_last : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hw_sq : ‖w‖ ^ 2 = (n : ℝ)⁻¹ * (x ^ 2 + z ^ 2) := by
    have hsum_w : ∑ i : Fin k,
        ((if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0)) ^ 2 = x ^ 2 + z ^ 2 := by
      have h0k : ∀ i : Fin k,
          ((if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0)) ^ 2 =
            (if i.val = 0 then x ^ 2 else 0) + (if i.val = k - 1 then z ^ 2 else 0) := fun i ↦ by
        split_ifs with h0 hk1 <;> first | omega | ring
      simp_rw [h0k, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k) (fun b _ hb ↦ by
          simp [show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)]) (by simp),
        Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k) (fun b _ hb ↦ by
          simp [show b.val ≠ k - 1 from fun h ↦ hb (Fin.ext h)]) (by simp)]
      simp
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ i : Fin k, ‖w i‖ ^ 2 =
      (n : ℝ)⁻¹ * ((if i.val = 0 then x else 0) + (if i.val = k - 1 then z else 0)) ^ 2 from
      fun i ↦ by simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, inv_pow,
        Real.sq_sqrt hn_pos.le], ← Finset.mul_sum, hsum_w]
  have hy_q : ‖y‖ ≤ (2 / (δ * Real.sqrt (n : ℝ))) * Real.sqrt (x ^ 2 + z ^ 2) := by
    have hw_b : ‖w‖ ≤ (1 / Real.sqrt (n : ℝ)) * Real.sqrt (x ^ 2 + z ^ 2) := by
      have hsq : ‖w‖ ^ 2 ≤ ((1 / Real.sqrt (n : ℝ)) * Real.sqrt (x ^ 2 + z ^ 2)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity),
          hw_sq, one_div]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    calc ‖y‖ ≤ (2 / δ) * ‖w‖ := hy_bound
      _ ≤ (2 / δ) * ((1 / Real.sqrt (n : ℝ)) * Real.sqrt (x ^ 2 + z ^ 2)) :=
          mul_le_mul_of_nonneg_left hw_b (by positivity)
      _ = (2 / (δ * Real.sqrt (n : ℝ))) * Real.sqrt (x ^ 2 + z ^ 2) := by ring
  have hv_sq : x ^ 2 + ‖y‖ ^ 2 + z ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [fin_k_add_two_split (fun p ↦ v p)] at h1
    have hy_sq : ‖y‖ ^ 2 = ∑ i : Fin k, v ⟨i.val + 1, by omega⟩ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [y, Real.norm_eq_abs, sq_abs]
    linarith
  have hy0k_sq : y ⟨0, by omega⟩ ^ 2 + y ⟨k - 1, by omega⟩ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    have hp := Finset.sum_le_univ_sum_of_nonneg
      (s := ({⟨0, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)))
      (f := fun i : Fin k ↦ y i ^ 2) (fun _ ↦ sq_nonneg _)
    rwa [Finset.sum_pair h0_ne_last] at hp
  rw [dite_eq_left (show 1 ≤ k by omega)] at hx hz
  exact stray_eigenvalue_real_bound (by exact_mod_cast hn) ht.1 ht.2 hδ_pos hl_n (norm_nonneg y)
    hv_sq hy_q hy0k_sq hx hz

private lemma eigenvalues₀_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 < a) (hsmul : (a • A).IsHermitian)
    (m : Fin (Fintype.card ι)) : hsmul.eigenvalues₀ m = a * hA.eigenvalues₀ m := by
  classical
  have hanti : Antitone (fun j ↦ a * hA.eigenvalues₀ j) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) ha.le
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := (a • A).toEuclideanLin
  have hconj : (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.conj (a • A).mulVecLin = f := by ext x; rfl
  have hmat : LinearMap.toMatrix hA.eigenvectorBasis.toBasis hA.eigenvectorBasis.toBasis f =
      Matrix.diagonal (fun j ↦ a * hA.eigenvalues j) := by
    ext x y; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hfx : f (hA.eigenvectorBasis.toBasis y) =
        (a * hA.eigenvalues y) • hA.eigenvectorBasis.toBasis y := by
      apply WithLp.ofLp_injective 2
      change (a • A) *ᵥ ⇑(hA.eigenvectorBasis y) =
        (a * hA.eigenvalues y) • ⇑(hA.eigenvectorBasis y)
      rw [Matrix.smul_mulVec, hA.mulVec_eigenvectorBasis, smul_smul]
    rw [hfx, map_smul, hA.eigenvectorBasis.toBasis.repr_self]
    by_cases hxy : x = y <;> simp [hxy]
  have hchar : (a • A).charpoly =
      ∏ j : ι, (Polynomial.X - Polynomial.C (a * hA.eigenvalues j)) := by
    have hcf : (a • A).charpoly = f.charpoly := by
      rw [← Matrix.charpoly_mulVecLin, ← hconj, LinearEquiv.charpoly_conj]
    rw [hcf, ← LinearMap.charpoly_toMatrix f hA.eigenvectorBasis.toBasis, hmat,
      Matrix.charpoly_diagonal]
  have hroots : (a • A).charpoly.roots =
      Multiset.map (fun x : ℝ ↦ a * x) (Multiset.map hA.eigenvalues Finset.univ.val) := by
    have hprod : (∏ j : ι, (Polynomial.X - Polynomial.C (a * hA.eigenvalues j))) =
        (Multiset.map (fun x ↦ Polynomial.X - Polynomial.C x)
          (Multiset.map (fun j ↦ a * hA.eigenvalues j) Finset.univ.val)).prod := by
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
    rw [hchar, hprod, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]; rfl
  have hmult : Multiset.ofList (List.ofFn hsmul.eigenvalues₀) =
      Multiset.ofList (List.ofFn fun j ↦ a * hA.eigenvalues₀ j) := by
    have hs1 := hsmul.sort_roots_charpoly_eq_eigenvalues₀
    have hs2 := hA.sort_roots_charpoly_eq_eigenvalues₀
    have h1 : Multiset.ofList (List.ofFn hsmul.eigenvalues₀) = (a • A).charpoly.roots := by
      simpa using (congrArg Multiset.ofList hs1).symm.trans
        (Multiset.sort_eq (Multiset.map RCLike.re (a • A).charpoly.roots) (· ≥ ·))
    have h2 : Multiset.ofList (List.ofFn hA.eigenvalues₀) = A.charpoly.roots := by
      simpa using (congrArg Multiset.ofList hs2).symm.trans
        (Multiset.sort_eq (Multiset.map RCLike.re A.charpoly.roots) (· ≥ ·))
    have hAroots : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
      simpa using hA.roots_charpoly_eq_eigenvalues
    have heq_f : Multiset.ofList (List.ofFn fun j ↦ a * hA.eigenvalues₀ j) =
        Multiset.map (fun x ↦ a * x) (Multiset.ofList (List.ofFn hA.eigenvalues₀)) := by
      have : List.ofFn (fun j ↦ a * hA.eigenvalues₀ j) =
          List.map (a * ·) (List.ofFn hA.eigenvalues₀) := by
        simp [List.map_ofFn, Function.comp_def]
      rw [this]; rfl
    rw [h1, hroots, ← hAroots, ← h2, ← heq_f]
  exact congrFun (List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp hmult).eq_of_sortedGE
    hsmul.eigenvalues₀_antitone.sortedGE_ofFn hanti.sortedGE_ofFn)) m

/-- Rescaling identity `(isHermitian_chainQuotientMatrix k n d t).eigenvalues₀ m =`
`n * (isHermitian_scaledQuotientMatrix k n d t).eigenvalues₀ m` for `1 ≤ n`. -/
theorem eigenvalues₀_chainQuotientMatrix_eq {k n d : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (m : Fin (Fintype.card (Fin (k + 2)))) :
    (isHermitian_chainQuotientMatrix k n d t).eigenvalues₀ m =
      (n : ℝ) * (isHermitian_scaledQuotientMatrix k n d t).eigenvalues₀ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have heq : (n : ℝ) • scaledQuotientMatrix k n d t = chainQuotientMatrix k n d t := by
    rw [scaledQuotientMatrix_def, smul_smul, one_div, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hsmul : ((n : ℝ) • scaledQuotientMatrix k n d t).IsHermitian := by
    rw [heq]; exact isHermitian_chainQuotientMatrix k n d t
  have h1 := eigenvalues₀_smul_pos (isHermitian_scaledQuotientMatrix k n d t) hn_pos hsmul m
  convert h1 using 2; simp [heq]

/-- Vanishing of the stray-eigenvalue positive $p$-energy contribution divided by `n ^ (p - 2)` for
`p > 2` and `t ∈ [0, 1]` (`main.tex`, eq. `\eqref{eq:stray-O1}`). -/
theorem tendsto_stray_mode_energy_zero {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ} {c p : ℝ}
    (hc0 : 0 < c) (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) (hp : 2 < p)
    (m : Fin (Fintype.card (Fin (k + 2)))) (hm1 : limitPosCount k c ≤ m.val)
    (hm2 : m.val < limitPosCount k c + 2) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (if 0 < (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m) ^ p else 0) /
          (n : ℝ) ^ (p - 2)) atTop (nhds 0) := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_stray_eigenvalues_bounded hk hc0 hd hQ
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (if 0 < (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m) ^ p else 0) /
          (n : ℝ) ^ (p - 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine div_nonneg ?_ (Real.rpow_nonneg hn_pos.le _)
    split_ifs with hpos <;> [exact Real.rpow_nonneg hpos.le _; exact le_rfl]
  have hupper : ∀ᶠ n : ℕ in atTop,
      (if 0 < (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m) ^ p else 0) /
          (n : ℝ) ^ (p - 2) ≤ C ^ p / (n : ℝ) ^ (p - 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbd] with n hn hbn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
    split_ifs with hpos
    · have hle : (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m ≤ C := by
        have h := hbn t ht m hm1 hm2
        rw [← eigenvalues₀_chainQuotientMatrix_eq hn t m] at h
        exact le_trans (le_abs_self _) h
      exact Real.rpow_le_rpow hpos.le hle (by linarith)
    · exact Real.rpow_nonneg hC_pos.le _
  have hlim : Tendsto (fun n : ℕ ↦ C ^ p / (n : ℝ) ^ (p - 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (show 0 < p - 2 by linarith)).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hupper

/-- Uniform convergence of the eigenvalues of `scaledCoreMatrix k n (d n)` to those of
`limitQuotient k c`. -/
theorem tendsto_scaledCoreEig_sub {k : ℕ} {d : ℕ → ℕ} {c : ℝ}
    (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ l : Fin k,
      |(1 - (1 : ℝ) / (n : ℝ) + ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k l) -
        limitQuotientEigenvalue k c l| < r := by
  rw [eventually_all]; intro l
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n ↦ ((d n : ℝ) / (n : ℝ) - c) *
      SimpleGraph.pathAdjEigenvalue k l) atTop (nhds 0) := by
    simpa using (hd.sub (tendsto_const_nhds (x := c))).mul_const _
  have hlim : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ) +
      ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k l) -
      limitQuotientEigenvalue k c l) atTop (nhds 0) := by
    have hrw : (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ) +
        ((d n : ℝ) / (n : ℝ)) * SimpleGraph.pathAdjEigenvalue k l) -
        limitQuotientEigenvalue k c l) =
        fun n : ℕ ↦ -((1 : ℝ) / (n : ℝ)) +
          ((d n : ℝ) / (n : ℝ) - c) * SimpleGraph.pathAdjEigenvalue k l := by
      ext n; rw [limitQuotientEigenvalue_apply]; ring
    rw [hrw]; simpa using hinv.neg.add hdiff
  exact hlim.eventually (Filter.Eventually.mono (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using hy)

/-- Coordinate split `v 0 ^ 2 + ‖y‖ ^ 2 + v (k + 1) ^ 2 = 1` for a unit vector `v` in
`EuclideanSpace ℝ (Fin (k + 2))`. -/
theorem unit_split_sq {k : ℕ} {v : EuclideanSpace ℝ (Fin (k + 2))} (hv : ‖v‖ = 1) :
    v 0 ^ 2 + ‖(WithLp.toLp 2 fun i : Fin k ↦ v ⟨i.val + 1, by omega⟩)‖ ^ 2 +
      v ⟨k + 1, by omega⟩ ^ 2 = 1 := by
  have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1; simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [fin_k_add_two_split (fun p ↦ v p)] at h1
  have hy_sq : ‖(WithLp.toLp 2 fun i : Fin k ↦ v ⟨i.val + 1, by omega⟩)‖ ^ 2 =
      ∑ i : Fin k, v ⟨i.val + 1, by omega⟩ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  linarith

/-- Every entry of a unit vector in `EuclideanSpace ℝ ι` has absolute value at most `1`. -/
theorem abs_apply_le_one_of_norm_eq_one {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) (p : ι) : |v p| ≤ 1 := by
  have hsq : v p ^ 2 ≤ 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    have hp := Finset.single_le_sum (f := fun q : ι ↦ ‖v q‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
    simpa [Real.norm_eq_abs, sq_abs] using hp.trans h1.le
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using hsq) (by norm_num))

end StrayModes

end Papers.arxiv_2609_13476

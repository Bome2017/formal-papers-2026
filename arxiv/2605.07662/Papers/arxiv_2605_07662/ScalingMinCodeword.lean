module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07662.DimTwoClassification

/-!
# Direction-Preserving Number Representations: Scaling to Find Minimum Codeword

Formalization of the 1D scale-sweep nearest-codeword reduction (Theorem `thm:scale-min-codeword`,
Appendix E of `arXiv:2605.07662v1`).

Given any finite scalar alphabet `A ⊂ ℝ` containing `0`, a positive scalar, and a negative scalar,
and any elementwise nearest-neighbor scalar quantizer `q : ℝ → ℝ` onto `A` (with arbitrary tie-break
rule), the minimum unoriented angle `\rho(u)` between a unit vector `u ∈ \mathbb{S}^{n-1}` and the
product direction set `\mathcal{P}_n(A)` is attained by `Q(s^\star u)` at the positive scale
`s^\star = \|x^\star\|^2 / \langle u, x^\star\rangle`, and therefore coincides with the infimum over
all `s > 0` with `Q(s u) \ne 0` of `\angle(u, Q(s u))` (equivalently `\angle(s u, Q(s u))`).

## Main declarations

* `Papers.arxiv_2605_07662.sphericalAngleDist_prodDirSet_eq_min_angle`: identification of
  `sphericalAngleDist (prodDirSet n A) u` with the minimum angle `\angle(u, x)` over
  `x ∈ A^n \setminus \{0\}`.
* `Papers.arxiv_2605_07662.exists_scale_min_codeword`: existence of `s > 0` with `Q(s u) \ne 0`
  achieving `\angle(u, Q(s u)) = \rho(u)`.
* `Papers.arxiv_2605_07662.scale_min_codeword`,
  `Papers.arxiv_2605_07662.scale_min_codeword_scaled`, and
  `Papers.arxiv_2605_07662.scale_min_codeword_nearestNeighbor`: exact 1D scale-sweep identities
  for arbitrary tie-breaking quantizers and for `nearestNeighborQuantizer A hA`.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Appendix E: `sphericalAngleDist_prodDirSet_eq_min_angle`,
    `exists_scale_min_codeword`, `scale_min_codeword`, `scale_min_codeword_scaled`,
    `scale_min_codeword_nearestNeighbor`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2605_07662

private lemma angle_unitSphere_eq_arccos_div_norm {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) x =
      Real.arccos (⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖) := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxnorm.le),
      inv_mul_cancel₀ hxnorm.ne']
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖x‖⁻¹ • x, hc_mem⟩
  have hang : InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) x =
      InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :=
    (InnerProductGeometry.angle_smul_right_of_pos (u : EuclideanSpace ℝ (Fin n)) x
      (inv_pos.2 hxnorm)).symm
  rw [hang]
  have hcos : ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      Real.cos (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n))
        (c : EuclideanSpace ℝ (Fin n))) :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere c)
  have hc_inner : ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖ := by
    simp [c, real_inner_smul_right, inv_mul_eq_div]
  symm
  rw [← hc_inner, hcos, Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _)]

/-- For `n ≥ 1` and an alphabet `A` containing a nonzero element, `sphericalAngleDist
(prodDirSet n A) u` is attained at some `x⋆ ∈ A^n \ {0}` and bounds `angle u x` for all
`x ∈ A^n \ {0}`. -/
theorem sphericalAngleDist_prodDirSet_eq_min_angle {n : ℕ} (hn : 1 ≤ n) {A : Finset ℝ}
    (hne : ∃ a ∈ A, a ≠ 0) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∃ x_star : EuclideanSpace ℝ (Fin n), (∀ i, x_star i ∈ A) ∧ x_star ≠ 0 ∧
      InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) x_star =
        InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, x i ∈ A) → x ≠ 0 →
        InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u ≤
          InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) x := by
  have hcode_ne : (prodDirCode n A).Nonempty := prodDirCode_nonempty hn hne
  obtain ⟨c_star, hc_mem, hc_min⟩ :=
    Finset.exists_mem_eq_inf' hcode_ne
      (fun c ↦ InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n))
        (c : EuclideanSpace ℝ (Fin n)))
  obtain ⟨x_star, hxA, hx0, hxc⟩ := (mem_prodDirCode n A c_star).1 hc_mem
  have hdist_eq : InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u =
      InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n))
        (c_star : EuclideanSpace ℝ (Fin n)) := by
    rw [prodDirSet_def,
      InnerProductGeometry.sphericalAngleDist_eq_finset_inf' (prodDirCode n A) hcode_ne u, hc_min]
  have hx_star_ang : InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) x_star =
      InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u := by
    have hnorm : 0 < ‖x_star‖ := norm_pos_iff.2 hx0
    rw [hdist_eq, ← hxc]
    exact (InnerProductGeometry.angle_smul_right_of_pos (u : EuclideanSpace ℝ (Fin n)) x_star
      (inv_pos.2 hnorm)).symm
  refine ⟨⟨x_star, hxA, hx0, hx_star_ang⟩, fun x hxA' hx0' ↦ ?_⟩
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0'
  have hc_in : (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxnorm.le),
        inv_mul_cancel₀ hxnorm.ne'])⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∈
      prodDirSet n A := (mem_prodDirSet n A _).2 ⟨x, hxA', hx0', rfl⟩
  have hle := InnerProductGeometry.sphericalAngleDist_le_of_mem hc_in (u := u)
  rwa [InnerProductGeometry.angle_smul_right_of_pos (u : EuclideanSpace ℝ (Fin n)) x
    (inv_pos.2 hxnorm)] at hle

/-- **Existence of optimal scale for nearest-neighbor codeword search**: under the hypotheses of
Theorem `thm:scale-min-codeword`, there exists `s > 0` such that `vecQuantize q (s • u) ≠ 0` and
`angle u (vecQuantize q (s • u)) = sphericalAngleDist (prodDirSet n A) u`. -/
theorem exists_scale_min_codeword {n : ℕ} (hn : 1 ≤ n) {A : Finset ℝ}
    (h0 : (0 : ℝ) ∈ A) (hpos : ∃ a ∈ A, 0 < a) (hneg : ∃ b ∈ A, b < 0)
    (q : ℝ → ℝ) (hq_mem : ∀ x : ℝ, q x ∈ A)
    (hq_min : ∀ x : ℝ, ∀ a ∈ A, |x - q x| ≤ |x - a|)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ s : ℝ, 0 < s ∧ vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n))) ≠ 0 ∧
      InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n))
          (vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n)))) =
        InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u := by
  obtain ⟨a_pos, ha_pos_mem, ha_pos⟩ := hpos
  obtain ⟨a_neg, ha_neg_mem, ha_neg⟩ := hneg
  obtain ⟨⟨x_star, hx_star_A, hx_star_ne, hrho_eq⟩, hrho_min⟩ :=
    sphericalAngleDist_prodDirSet_eq_min_angle hn ⟨a_pos, ha_pos_mem, ha_pos.ne'⟩ u
  let rho := InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u
  let c : ℝ := ⟪(u : EuclideanSpace ℝ (Fin n)), x_star⟫_ℝ / ‖x_star‖
  have hx_star_norm : 0 < ‖x_star‖ := norm_pos_iff.2 hx_star_ne
  have hangle_star : rho = Real.arccos c := by
    dsimp only [rho]
    rw [← hrho_eq, angle_unitSphere_eq_arccos_div_norm u hx_star_ne]
  have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hx_star_norm, div_le_one hx_star_norm]
    simpa [norm_eq_of_mem_sphere u] using
      abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n)) x_star
  have hcos_opt : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, x i ∈ A) → x ≠ 0 →
      ⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖ ≤ c := by
    intro x hxA hx0
    have hle : rho ≤ InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n)) x :=
      hrho_min x hxA hx0
    rw [hangle_star, angle_unitSphere_eq_arccos_div_norm u hx0] at hle
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hmem_x : ⟪(u : EuclideanSpace ℝ (Fin n)), x⟫_ℝ / ‖x‖ ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hxn, div_le_one hxn]
      simpa [norm_eq_of_mem_sphere u] using
        abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n)) x
    exact (Real.strictAntiOn_arccos.le_iff_ge hc_mem hmem_x).1 hle
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦
      if 0 < (u : EuclideanSpace ℝ (Fin n)) i then a_pos
      else if (u : EuclideanSpace ℝ (Fin n)) i < 0 then a_neg else 0)
  have hzA : ∀ i, z i ∈ A := by
    intro i
    change (if 0 < (u : EuclideanSpace ℝ (Fin n)) i then a_pos
      else if (u : EuclideanSpace ℝ (Fin n)) i < 0 then a_neg else 0) ∈ A
    split_ifs
    · exact ha_pos_mem
    · exact ha_neg_mem
    · exact h0
  have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h
    have hn1 := norm_eq_of_mem_sphere u
    rw [h, norm_zero] at hn1
    exact zero_ne_one hn1
  have hex_coord : ∃ i₀ : Fin n, (u : EuclideanSpace ℝ (Fin n)) i₀ ≠ 0 := by
    by_contra! h
    exact hu_ne (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hex_coord
  have hz0 : z ≠ 0 := by
    intro h
    have h0' := congrArg (· i₀) h
    change (if 0 < (u : EuclideanSpace ℝ (Fin n)) i₀ then a_pos
      else if (u : EuclideanSpace ℝ (Fin n)) i₀ < 0 then a_neg else 0) = 0 at h0'
    split_ifs at h0' with hp hn'
    · exact ha_pos.ne' h0'
    · exact ha_neg.ne h0'
    · exact hi₀ (le_antisymm (not_lt.1 hp) (not_lt.1 hn'))
  have hterm_nn : ∀ i : Fin n, 0 ≤ z i * (u : EuclideanSpace ℝ (Fin n)) i := by
    intro i
    change 0 ≤ (if 0 < (u : EuclideanSpace ℝ (Fin n)) i then a_pos
      else if (u : EuclideanSpace ℝ (Fin n)) i < 0 then a_neg else 0) *
      (u : EuclideanSpace ℝ (Fin n)) i
    split_ifs with hp hn'
    · exact mul_nonneg ha_pos.le hp.le
    · exact mul_nonneg_of_nonpos_of_nonpos ha_neg.le hn'.le
    · simp
  have hterm_i0 : 0 < z i₀ * (u : EuclideanSpace ℝ (Fin n)) i₀ := by
    change 0 < (if 0 < (u : EuclideanSpace ℝ (Fin n)) i₀ then a_pos
      else if (u : EuclideanSpace ℝ (Fin n)) i₀ < 0 then a_neg else 0) *
      (u : EuclideanSpace ℝ (Fin n)) i₀
    rcases lt_or_gt_of_ne hi₀ with hi₀_neg | hi₀_pos
    · have hnot : ¬ 0 < (u : EuclideanSpace ℝ (Fin n)) i₀ := not_lt.2 hi₀_neg.le
      have hcond : (if 0 < (u : EuclideanSpace ℝ (Fin n)) i₀ then a_pos
          else if (u : EuclideanSpace ℝ (Fin n)) i₀ < 0 then a_neg else 0) = a_neg := by
        simp only [hnot, ↓reduceIte, hi₀_neg]
      rw [hcond]
      exact mul_pos_of_neg_of_neg ha_neg hi₀_neg
    · have hcond : (if 0 < (u : EuclideanSpace ℝ (Fin n)) i₀ then a_pos
          else if (u : EuclideanSpace ℝ (Fin n)) i₀ < 0 then a_neg else 0) = a_pos := by
        simp only [hi₀_pos, ↓reduceIte]
      rw [hcond]
      exact mul_pos ha_pos hi₀_pos
  have hz_inner_pos : 0 < ⟪(u : EuclideanSpace ℝ (Fin n)), z⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    exact Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_i0⟩
  have hc_pos : 0 < c :=
    lt_of_lt_of_le (div_pos hz_inner_pos (norm_pos_iff.2 hz0)) (hcos_opt z hzA hz0)
  let s_star : ℝ := ‖x_star‖ / c
  have hs_star_pos : 0 < s_star := div_pos hx_star_norm hc_pos
  have hs_star_c : s_star * c = ‖x_star‖ := div_mul_cancel₀ ‖x_star‖ hc_pos.ne'
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    2 * s_star * ⟪(u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ - ‖y‖ ^ 2
  have hG_le : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ A) → G y ≤ ‖x_star‖ ^ 2 := by
    intro y hyA
    by_cases hy0 : y = 0
    · simp only [G, hy0, inner_zero_right, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_self]
      exact sq_nonneg _
    · have hy_cos := hcos_opt y hyA hy0
      have hy_inner : ⟪(u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ ≤ c * ‖y‖ :=
        (div_le_iff₀ (norm_pos_iff.2 hy0)).1 hy_cos
      dsimp only [G]
      have h1 : 2 * s_star * ⟪(u : EuclideanSpace ℝ (Fin n)), y⟫_ℝ - ‖y‖ ^ 2 ≤
          2 * s_star * (c * ‖y‖) - ‖y‖ ^ 2 := by
        have h2s : 0 ≤ 2 * s_star := by positivity
        nlinarith
      have h2 : 2 * s_star * (c * ‖y‖) - ‖y‖ ^ 2 = 2 * ‖x_star‖ * ‖y‖ - ‖y‖ ^ 2 := by
        rw [← hs_star_c]
        ring
      linarith [sq_nonneg (‖x_star‖ - ‖y‖)]
  have hG_star : G x_star = ‖x_star‖ ^ 2 := by
    dsimp only [G]
    have hinner_star : ⟪(u : EuclideanSpace ℝ (Fin n)), x_star⟫_ℝ = c * ‖x_star‖ := by
      dsimp only [c]
      rw [div_mul_cancel₀ _ hx_star_norm.ne']
    rw [hinner_star, ← mul_assoc, mul_assoc 2, hs_star_c]
    ring
  have hG_sum : ∀ y : EuclideanSpace ℝ (Fin n),
      G y = ∑ i : Fin n, ((s_star * (u : EuclideanSpace ℝ (Fin n)) i) ^ 2 -
        (s_star * (u : EuclideanSpace ℝ (Fin n)) i - y i) ^ 2) := by
    intro y
    dsimp only [G]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [star_trivial, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let q_star : EuclideanSpace ℝ (Fin n) := vecQuantize q (s_star • (u : EuclideanSpace ℝ (Fin n)))
  have hq_star_A : ∀ i, q_star i ∈ A := fun i ↦ hq_mem _
  have hG_star_le_q : G x_star ≤ G q_star := by
    rw [hG_sum x_star, hG_sum q_star]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_min := hq_min (s_star * (u : EuclideanSpace ℝ (Fin n)) i) (x_star i) (hx_star_A i)
    have hsq_le : (s_star * (u : EuclideanSpace ℝ (Fin n)) i - q_star i) ^ 2 ≤
        (s_star * (u : EuclideanSpace ℝ (Fin n)) i - x_star i) ^ 2 := by
      rw [← sq_abs (s_star * (u : EuclideanSpace ℝ (Fin n)) i - q_star i),
        ← sq_abs (s_star * (u : EuclideanSpace ℝ (Fin n)) i - x_star i)]
      exact sq_le_sq' (by
        linarith [abs_nonneg (s_star * (u : EuclideanSpace ℝ (Fin n)) i - q_star i),
          abs_nonneg (s_star * (u : EuclideanSpace ℝ (Fin n)) i - x_star i)]) hi_min
    linarith
  have hG_q_eq : G q_star = ‖x_star‖ ^ 2 :=
    le_antisymm (hG_le q_star hq_star_A) (hG_star ▸ hG_star_le_q)
  have hq_star_ne : q_star ≠ 0 := by
    intro h0'
    have hG0 : G q_star = 0 := by
      simp [G, h0']
    rw [hG0] at hG_q_eq
    nlinarith [hx_star_norm]
  have hq_star_norm_pos : 0 < ‖q_star‖ := norm_pos_iff.2 hq_star_ne
  have hdecomp : (‖x_star‖ - ‖q_star‖) ^ 2 +
      2 * s_star * (c * ‖q_star‖ - ⟪(u : EuclideanSpace ℝ (Fin n)), q_star⟫_ℝ) = 0 := by
    have h1 : 2 * s_star * ⟪(u : EuclideanSpace ℝ (Fin n)), q_star⟫_ℝ - ‖q_star‖ ^ 2 =
        ‖x_star‖ ^ 2 := hG_q_eq
    have h2 : 2 * s_star * (c * ‖q_star‖) = 2 * ‖x_star‖ * ‖q_star‖ := by
      rw [← hs_star_c]
      ring
    linarith
  have hterm1_nn : 0 ≤ (‖x_star‖ - ‖q_star‖) ^ 2 := sq_nonneg _
  have hterm2_nn :
      0 ≤ 2 * s_star * (c * ‖q_star‖ - ⟪(u : EuclideanSpace ℝ (Fin n)), q_star⟫_ℝ) := by
    have hle := (div_le_iff₀ hq_star_norm_pos).1 (hcos_opt q_star hq_star_A hq_star_ne)
    exact mul_nonneg (by positivity) (sub_nonneg.2 hle)
  have hterm2_zero :
      2 * s_star * (c * ‖q_star‖ - ⟪(u : EuclideanSpace ℝ (Fin n)), q_star⟫_ℝ) = 0 := by
    linarith
  have hdiff_zero : c * ‖q_star‖ - ⟪(u : EuclideanSpace ℝ (Fin n)), q_star⟫_ℝ = 0 :=
    (mul_eq_zero.1 hterm2_zero).resolve_left (by positivity)
  have hdiv_eq_c : ⟪(u : EuclideanSpace ℝ (Fin n)), q_star⟫_ℝ / ‖q_star‖ = c := by
    rw [div_eq_iff hq_star_norm_pos.ne']
    linarith
  refine ⟨s_star, hs_star_pos, hq_star_ne, ?_⟩
  rw [angle_unitSphere_eq_arccos_div_norm u hq_star_ne, hdiv_eq_c, ← hangle_star]

/-- **Scaling to find minimum codeword**: under the hypotheses of Theorem `thm:scale-min-codeword`,
for any elementwise nearest-neighbor scalar quantizer `q : ℝ → ℝ` onto `A`,
`sphericalAngleDist (prodDirSet n A) u` equals the infimum of `angle u (vecQuantize q (s • u))`
over all `s > 0` with `vecQuantize q (s • u) ≠ 0`. -/
theorem scale_min_codeword {n : ℕ} (hn : 1 ≤ n) {A : Finset ℝ}
    (h0 : (0 : ℝ) ∈ A) (hpos : ∃ a ∈ A, 0 < a) (hneg : ∃ b ∈ A, b < 0)
    (q : ℝ → ℝ) (hq_mem : ∀ x : ℝ, q x ∈ A)
    (hq_min : ∀ x : ℝ, ∀ a ∈ A, |x - q x| ≤ |x - a|)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u =
      sInf {θ : ℝ | ∃ s : ℝ, 0 < s ∧ vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n))) ≠ 0 ∧
        InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n))
          (vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n)))) = θ} := by
  obtain ⟨a_pos, ha_pos_mem, ha_pos⟩ := hpos
  obtain ⟨s_star, hs_star_pos, hq_star_ne, hq_star_eq⟩ :=
    exists_scale_min_codeword hn h0 ⟨a_pos, ha_pos_mem, ha_pos⟩ hneg q hq_mem hq_min u
  have hmin := (sphericalAngleDist_prodDirSet_eq_min_angle hn
    ⟨a_pos, ha_pos_mem, ha_pos.ne'⟩ u).2
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨s_star, hs_star_pos, hq_star_ne, rfl⟩⟩ ?_
    rintro θ ⟨s, _, hqs_ne, rfl⟩
    exact hmin (vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n)))) (fun _ ↦ hq_mem _) hqs_ne
  · refine csInf_le ⟨0, ?_⟩ ⟨s_star, hs_star_pos, hq_star_ne, hq_star_eq⟩
    rintro θ ⟨s, _, _, rfl⟩
    exact InnerProductGeometry.angle_nonneg _ _

/-- Equivalent scaled form of `scale_min_codeword`: `sphericalAngleDist (prodDirSet n A) u` equals
the infimum of `angle (s • u) (vecQuantize q (s • u))` over all `s > 0` with
`vecQuantize q (s • u) ≠ 0`. -/
theorem scale_min_codeword_scaled {n : ℕ} (hn : 1 ≤ n) {A : Finset ℝ}
    (h0 : (0 : ℝ) ∈ A) (hpos : ∃ a ∈ A, 0 < a) (hneg : ∃ b ∈ A, b < 0)
    (q : ℝ → ℝ) (hq_mem : ∀ x : ℝ, q x ∈ A)
    (hq_min : ∀ x : ℝ, ∀ a ∈ A, |x - q x| ≤ |x - a|)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u =
      sInf {θ : ℝ | ∃ s : ℝ, 0 < s ∧ vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n))) ≠ 0 ∧
        InnerProductGeometry.angle (s • (u : EuclideanSpace ℝ (Fin n)))
          (vecQuantize q (s • (u : EuclideanSpace ℝ (Fin n)))) = θ} := by
  rw [scale_min_codeword hn h0 hpos hneg q hq_mem hq_min u]
  congr 1
  ext θ
  constructor <;> rintro ⟨s, hs, hne, hθ⟩
  · refine ⟨s, hs, hne, ?_⟩
    rwa [InnerProductGeometry.angle_smul_left_of_pos _ _ hs]
  · refine ⟨s, hs, hne, ?_⟩
    rwa [← InnerProductGeometry.angle_smul_left_of_pos _ _ hs]

/-- Specialization of `scale_min_codeword` to `nearestNeighborQuantizer A hA`. -/
theorem scale_min_codeword_nearestNeighbor {n : ℕ} (hn : 1 ≤ n) {A : Finset ℝ}
    (hA : A.Nonempty) (h0 : (0 : ℝ) ∈ A) (hpos : ∃ a ∈ A, 0 < a) (hneg : ∃ b ∈ A, b < 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    InnerProductGeometry.sphericalAngleDist (prodDirSet n A) u =
      sInf {θ : ℝ | ∃ s : ℝ, 0 < s ∧
        vecQuantize (nearestNeighborQuantizer A hA) (s • (u : EuclideanSpace ℝ (Fin n))) ≠ 0 ∧
        InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin n))
          (vecQuantize (nearestNeighborQuantizer A hA) (s • (u : EuclideanSpace ℝ (Fin n)))) =
          θ} :=
  scale_min_codeword hn h0 hpos hneg (nearestNeighborQuantizer A hA)
    (nearestNeighborQuantizer_mem A hA) (nearestNeighborQuantizer_min A hA) u

end Papers.arxiv_2605_07662

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.CentralCovering

/-!
# Sharp Approximate Carathéodory Theorem and Extremal Configurations

Proof of Theorem 3 via coordinate rounding to `1 / k`
and Lemma 7, together with Remark 6 giving the
three-branch explicit formula for $R_{d, k}$, strict improvement over $1 / \sqrt{k}$, and exact
regular-simplex sharpness for all $d \ge 1, k \ge 1$ in `arXiv:2606.25854v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.steiner_covering_kfold_unitBall`,
  `Papers.arxiv_2606_25854.steiner_covering_kfold_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_kfold_steinerPoints_ball`:
  Theorem 3 sharp approximate Carathéodory bound `caratheodoryBound d k` in $B^d$, closed balls
  of radius $\delta \ge 0$, and `euclideanSteinerPoints (.edgewise k) v`.
- `Papers.arxiv_2606_25854.caratheodoryBound_of_le_half_succ`,
  `Papers.arxiv_2606_25854.caratheodoryBound_of_gt_half_odd`,
  `Papers.arxiv_2606_25854.caratheodoryBound_of_gt_half_even`,
  `Papers.arxiv_2606_25854.caratheodoryBound_lt_inv_sqrt`,
  `Papers.arxiv_2606_25854.sharpness_steiner_covering_kfold`:
  Remark 6 explicit formulas, strict improvement over $1 / \sqrt{k}$, and regular-simplex
  sharpness for every $d \ge 1, k \ge 1$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{thm:steiner_covering_kfold}`:
    `steiner_covering_kfold_unitBall`, `steiner_covering_kfold_ball`,
    `steiner_covering_kfold_steinerPoints_ball`.
  - `\label{rem:extremal_configuration_kfold}`: `caratheodoryBound_of_le_half_succ`,
    `caratheodoryBound_of_gt_half_odd`, `caratheodoryBound_of_gt_half_even`,
    `caratheodoryBound_lt_inv_sqrt`, `sharpness_steiner_covering_kfold`.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset
open scoped RealInnerProductSpace


/-! ### Private Convex-Hull, Coordinate-Rounding, and Tuple-Realization Helpers -/

theorem mem_convexHull_range_iff_approx {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} {v : Fin (m + 1) → E} {y : E} :
    y ∈ convexHull ℝ (Set.range v) ↔
      ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = y := by
  let S : Set E :=
    {z | ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = z}
  have hsub : Set.range v ⊆ S := by
    rintro _ ⟨i₀, rfl⟩
    refine ⟨Pi.single i₀ 1, fun _ ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
      by simp, by simp [Pi.single_apply]⟩
  have hconv : Convex ℝ S := by
    rintro z₁ ⟨lam₁, h0₁, h1₁, rfl⟩ z₂ ⟨lam₂, h0₂, h1₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * lam₁ i + b * lam₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (h0₁ i)) (mul_nonneg hb (h0₂ i)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine ⟨fun hy ↦ convexHull_min hsub hconv hy, ?_⟩
  rintro ⟨lam, h0, h1, rfl⟩
  exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ ↦ h0 i) h1
    fun i _ ↦ subset_convexHull ℝ _ (Set.mem_range_self i)

private theorem exists_tuple_of_nat_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m k : ℕ} (v : Fin (m + 1) → E) {n : Fin (m + 1) → ℕ} (hn : ∑ i, n i = k) :
    ∃ u : Fin k → Fin (m + 1),
      (∑ i : Fin (m + 1), ((n i : ℝ) / (k : ℝ)) • v i) = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ) := by
  have hcard : (Finset.univ.sigma fun i : Fin (m + 1) ↦ Finset.range (n i)).card = k := by
    rw [Finset.card_sigma]
    simpa [Finset.card_range] using hn
  let S := Finset.univ.sigma fun i : Fin (m + 1) ↦ Finset.range (n i)
  let eqv := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hcard)).symm
  let u : Fin k → Fin (m + 1) := fun ℓ ↦ (eqv ℓ).1.1
  refine ⟨u, ?_⟩
  have hsum_eq : ∑ ℓ : Fin k, v (u ℓ) = ∑ p ∈ S, v p.1 := by
    dsimp only [u]
    have h1 := Equiv.sum_comp eqv (fun p : S ↦ v p.1.1)
    have h2 : ∑ p : S, v p.1.1 = ∑ p ∈ S, v p.1 := Finset.sum_coe_sort S fun p ↦ v p.1
    exact h1.trans h2
  have hsum_sigma : ∑ p ∈ S, v p.1 = ∑ i : Fin (m + 1), n i • v i := by
    dsimp only [S]
    change ∑ p ∈ Finset.univ.sigma (fun i : Fin (m + 1) ↦ Finset.range (n i)),
      (fun (i : Fin (m + 1)) (_ : ℕ) ↦ v i) p.1 p.2 = _
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_range]
  rw [hsum_eq, hsum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv, mul_comm]

private theorem s_mul_sub_mono {d r s : ℕ} (hr : r ≤ s) (hs : s ≤ (d + 1) / 2) :
    r * (d + 1 - r) ≤ s * (d + 1 - s) := by
  have h1 : (r : ℤ) * ((d : ℤ) + 1 - r) ≤ (s : ℤ) * ((d : ℤ) + 1 - s) := by
    have hs_minus_r : (0 : ℤ) ≤ s - r := by omega
    have hrem : (0 : ℤ) ≤ (d : ℤ) + 1 - (r + s) := by omega
    nlinarith
  have hdr : r ≤ d + 1 := by omega
  have hds : s ≤ d + 1 := by omega
  exact_mod_cast (by
    simpa [Nat.cast_sub hdr, Nat.cast_sub hds] using h1 :
      ((r * (d + 1 - r) : ℕ) : ℤ) ≤ ((s * (d + 1 - s) : ℕ) : ℤ))

private theorem s_mul_sub_max {d r k : ℕ} (hrk : r ≤ k) (hrd : r ≤ d) :
    r * (d + 1 - r) ≤ min k ((d + 1) / 2) * (d + 1 - min k ((d + 1) / 2)) := by
  by_cases hr_le : r ≤ (d + 1) / 2
  · exact s_mul_sub_mono (Nat.le_min.mpr ⟨hrk, hr_le⟩) (Nat.min_le_right _ _)
  · let r' := d + 1 - r
    have hr'_symm : r * (d + 1 - r) = r' * (d + 1 - r') := by
      have hdr : r ≤ d + 1 := by omega
      dsimp only [r']
      rw [Nat.sub_sub_self hdr, mul_comm]
    have hr'_le_half : r' ≤ (d + 1) / 2 := by dsimp [r']; omega
    have hr'k : min r r' ≤ min k ((d + 1) / 2) := by
      rcases le_or_gt r k with _ | _
      · exact Nat.le_min.mpr ⟨(Nat.min_le_left r r').trans hrk, hr'_le_half.trans'
          (Nat.min_le_right r r')⟩
      · omega
    rcases le_total r r' with hrr' | hr'r
    · exact absurd (hrr'.trans hr'_le_half) hr_le
    · rw [hr'_symm]
      have hmin_eq : min r r' = r' := Nat.min_eq_right hr'r
      rw [hmin_eq] at hr'k
      rcases le_total r' k with hr'k2 | hkr'
      · exact s_mul_sub_mono (Nat.le_min.mpr ⟨hr'k2, hr'_le_half⟩) (Nat.min_le_right _ _)
      · exfalso; omega

/-! ### Section 4.1 & 4.3: Sharp Approximate Carathéodory Theorem (Theorem 3) -/

/-- **Theorem 3 (`\label{thm:steiner_covering_kfold}`, unit-ball form)**: for any dimension
$d \ge 1$, integer $k \ge 2$, vertices $v_0, \dots, v_d \in B^d \subset \mathbb{R}^d$, and point
$y \in \mathrm{conv}(v)$, there exists a $k$-tuple $u : \mathrm{Fin}\,k \to \mathrm{Fin}(d + 1)$
(repetitions allowed) whose barycenter $\frac{1}{k}\sum_{\ell=1}^k v_{u_\ell}$ lies within distance
$R_{d, k} = \mathrm{caratheodoryBound}\, d\, k$ of $y$. -/
theorem steiner_covering_kfold_unitBall {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ u : Fin k → Fin (d + 1),
      ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y‖ ≤ caratheodoryBound d k := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff_approx.mp hy
  let a : Fin (d + 1) → ℕ := fun i ↦ Nat.floor (k * lam i)
  let b : Fin (d + 1) → ℝ := fun i ↦ (k : ℝ) * lam i - (a i : ℝ)
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by
    dsimp only [b, a]
    exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg hk_pos.le (hlam0 i)))
  have hb1 : ∀ i, b i < 1 := fun i ↦ by
    dsimp only [b, a]
    linarith [Nat.lt_floor_add_one ((k : ℝ) * lam i)]
  have hsum_lam : ∑ i : Fin (d + 1), ((k : ℝ) * lam i) = (k : ℝ) := by
    rw [← Finset.mul_sum, hlam1, mul_one]
  let r : ℕ := k - ∑ i : Fin (d + 1), a i
  have ha_le_k : ∑ i : Fin (d + 1), a i ≤ k := by
    have hcast : ((∑ i : Fin (d + 1), a i : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ i : Fin (d + 1), (a i : ℝ) ≤ ∑ i : Fin (d + 1), (k : ℝ) * lam i :=
          Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg hk_pos.le (hlam0 i))
        _ = (k : ℝ) := hsum_lam
    exact_mod_cast hcast
  have hr_cast : (r : ℝ) = ∑ i : Fin (d + 1), b i := by
    dsimp only [r]
    rw [Nat.cast_sub ha_le_k, Nat.cast_sum]
    simp only [b, Finset.sum_sub_distrib, hsum_lam]
  have hr_le_k : r ≤ k := Nat.sub_le k _
  have hr_le_d : r ≤ d := by
    have hr_lt : (r : ℝ) < (d : ℝ) + 1 := by
      rw [hr_cast]
      calc
        ∑ i : Fin (d + 1), b i < ∑ _i : Fin (d + 1), (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hb1 i
        _ = (d : ℝ) + 1 := by simp [Finset.card_univ]
    have hr_lt_nat : r < d + 1 := by
      exact_mod_cast (by simpa using hr_lt : (r : ℝ) < ((d + 1 : ℕ) : ℝ))
    omega
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have ha_sum : ∑ i : Fin (d + 1), a i = k := by dsimp only [r] at hr0; omega
    obtain ⟨u, hu⟩ := exists_tuple_of_nat_weights v ha_sum
    have hb_zero : ∀ i, b i = 0 := fun i ↦ by
      have hsum0 : ∑ j : Fin (d + 1), b j = 0 := by
        rw [← hr_cast, hr0, Nat.cast_zero]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hb0 j).mp hsum0 i (Finset.mem_univ i)
    have hlam_eq : ∀ i, lam i = (a i : ℝ) / (k : ℝ) := fun i ↦ by
      have hbi := hb_zero i
      dsimp only [b] at hbi
      have : (k : ℝ) * lam i = (a i : ℝ) := sub_eq_zero.mp hbi
      exact (eq_div_iff hk_ne).mpr (by linarith)
    refine ⟨u, ?_⟩
    have hxy : (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ) = y := by
      rw [← hu, ← hcomb]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlam_eq i]
    rw [hxy, sub_self, norm_zero, caratheodoryBound_def]
    exact Real.sqrt_nonneg _
  · let μ : Fin (d + 1) → ℝ := fun i ↦ b i / (r : ℝ)
    have hr_pos_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    have hμ_simp : μ ∈ Geometry.stdSimplex d := by
      rw [Geometry.mem_stdSimplex_iff]
      refine ⟨fun i ↦ div_nonneg (hb0 i) hr_pos_real.le, ?_⟩
      simp only [μ, ← Finset.sum_div, ← hr_cast]
      exact div_self hr_pos_real.ne'
    have hμ_le : ∀ i, μ i ≤ 1 / (r : ℝ) := fun i ↦
      div_le_div_of_nonneg_right (hb1 i).le hr_pos_real.le
    obtain ⟨R, hR_card, hR_dist⟩ :=
      exists_finset_card_norm_barycenter_sub_le_centralBound hr_pos (by omega : r ≤ d + 1) v hv
        hμ_simp hμ_le
    let aTilde : Fin (d + 1) → ℕ := fun i ↦ if i ∈ R then a i + 1 else a i
    have haTilde_sum : ∑ i : Fin (d + 1), aTilde i = k := by
      have hsplit : ∑ i : Fin (d + 1), aTilde i =
          (∑ i : Fin (d + 1), a i) + ∑ i : Fin (d + 1), if i ∈ R then 1 else 0 := by
        dsimp only [aTilde]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
      have hcard_R : ∑ i : Fin (d + 1), (if i ∈ R then 1 else 0) = r := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        exact hR_card
      rw [hsplit, hcard_R]
      dsimp only [r]
      omega
    obtain ⟨u, hu⟩ := exists_tuple_of_nat_weights v haTilde_sum
    have hdiff_eq : (k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y =
        ((r : ℝ) / (k : ℝ)) • ((r : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v μ) := by
      have hbarR : ((r : ℝ) / (k : ℝ)) • ((r : ℝ)⁻¹ • ∑ i ∈ R, v i) =
          (k : ℝ)⁻¹ • ∑ i ∈ R, v i := by
        rw [smul_smul]
        congr 1
        field_simp
      have hbarμ : ((r : ℝ) / (k : ℝ)) • vertexComb v μ =
          ∑ i : Fin (d + 1), (b i / (k : ℝ)) • v i := by
        rw [vertexComb_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        dsimp only [μ]
        field_simp
      have hu_vec : (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ) =
          (∑ i : Fin (d + 1), ((a i : ℝ) / (k : ℝ)) • v i) + (k : ℝ)⁻¹ • ∑ i ∈ R, v i := by
        rw [← hu]
        have hterm : ∀ i : Fin (d + 1), ((aTilde i : ℝ) / (k : ℝ)) • v i =
            ((a i : ℝ) / (k : ℝ)) • v i +
              if i ∈ R then (k : ℝ)⁻¹ • v i else 0 := fun i ↦ by
          dsimp only [aTilde]
          by_cases hi : i ∈ R
          · simp [hi, add_div, add_smul, one_div]
          · simp [hi]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.smul_sum]
      have hy_vec : y = (∑ i : Fin (d + 1), ((a i : ℝ) / (k : ℝ)) • v i) +
          ∑ i : Fin (d + 1), (b i / (k : ℝ)) • v i := by
        rw [← hcomb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_smul]
        congr 1
        dsimp only [b]
        field_simp
        ring
      rw [hu_vec, hy_vec, smul_sub, hbarR, hbarμ]
      abel
    refine ⟨u, ?_⟩
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos_real hk_pos)]
    have hstep1 : ((r : ℝ) / (k : ℝ)) * ‖(r : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v μ‖ ≤
        ((r : ℝ) / (k : ℝ)) * centralBound d r :=
      mul_le_mul_of_nonneg_left hR_dist (div_nonneg hr_pos_real.le hk_pos.le)
    have hr_bound : ((r : ℝ) / (k : ℝ)) * centralBound d r =
        Real.sqrt (((r : ℝ) * ((d + 1 - r : ℕ) : ℝ)) / ((d : ℝ) * (k : ℝ) ^ 2)) := by
      rw [centralBound_def, ← Real.sqrt_sq (div_nonneg hr_pos_real.le hk_pos.le), ← Real.sqrt_mul
        (sq_nonneg _)]
      congr 1
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      field_simp
    have hmono : Real.sqrt (((r : ℝ) * ((d + 1 - r : ℕ) : ℝ)) / ((d : ℝ) * (k : ℝ) ^ 2)) ≤
        caratheodoryBound d k := by
      rw [caratheodoryBound_def]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast s_mul_sub_max hr_le_k hr_le_d
    exact hstep1.trans (hr_bound ▸ hmono)

/-- **Theorem 3 (`\label{thm:steiner_covering_kfold}`, closed-ball form)**: if $v_0, \dots, v_d$
lie in a closed ball $\bar{B}(c_0, \delta)$ ($\delta \ge 0$, $d \ge 1$, $k \ge 2$), then every
$y \in \mathrm{conv}(v)$ lies within distance $R_{d, k}\,\delta$ of a $k$-fold barycenter of $v$. -/
theorem steiner_covering_kfold_ball {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (v : Fin (d + 1) → EucSpace d) (c₀ : EucSpace d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i, ‖v i - c₀‖ ≤ δ) {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ u : Fin k → Fin (d + 1),
      ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y‖ ≤ caratheodoryBound d k * δ := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff_approx.mp hy
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hv_eq : ∀ i, v i = c₀ := fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hv i))
    have hy_eq : y = c₀ := by
      rw [← hcomb]; simp only [hv_eq, ← Finset.sum_smul, hlam1, one_smul]
    refine ⟨fun _ ↦ 0, ?_⟩
    have hbar : (k : ℝ)⁻¹ • ∑ _ℓ : Fin k, v 0 = c₀ := by
      rw [hv_eq 0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hk_pos.ne']
    rw [hbar, hy_eq, sub_self, norm_zero, mul_zero]
  · let v' : Fin (d + 1) → EucSpace d := fun i ↦ δ⁻¹ • (v i - c₀)
    let y' : EucSpace d := δ⁻¹ • (y - c₀)
    have hv' : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ by
      dsimp only [v']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
      exact (inv_mul_le_one₀ hδ_pos).mpr (hv i)
    have hy' : y' ∈ convexHull ℝ (Set.range v') := by
      rw [mem_convexHull_range_iff_approx]
      refine ⟨lam, hlam0, hlam1, ?_⟩
      dsimp only [v', y']
      simp_rw [smul_comm _ δ⁻¹, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, hcomb,
        ← Finset.sum_smul, hlam1, one_smul]
      rw [smul_sub]
    obtain ⟨u, hu⟩ := steiner_covering_kfold_unitBall hd hk v' hv' hy'
    refine ⟨u, ?_⟩
    have hscale : (k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y =
        δ • ((k : ℝ)⁻¹ • (∑ ℓ : Fin k, v' (u ℓ)) - y') := by
      have hbar' : (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v' (u ℓ) =
          δ⁻¹ • ((k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - c₀) := by
        dsimp only [v']
        simp_rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [smul_comm (k : ℝ)⁻¹ δ⁻¹, smul_sub, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
      rw [hbar']
      dsimp only [y']
      rw [← smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, sub_sub_sub_cancel_right]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hu hδ_pos.le

/-- Reformulation of `steiner_covering_kfold_ball` in terms of
`euclideanSteinerPoints (.edgewise k) v` and `coveringAlpha (.edgewise k) d`. -/
theorem steiner_covering_kfold_steinerPoints_ball {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (v : Fin (d + 1) → EucSpace d) (c₀ : EucSpace d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i, ‖v i - c₀‖ ≤ δ) {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints (.edgewise k) v,
      ‖x - y‖ ≤ coveringAlpha (.edgewise k) d * δ := by
  rw [coveringAlpha_edgewise]
  obtain ⟨u, hu⟩ := steiner_covering_kfold_ball hd hk v c₀ hδ hv hy
  let x : EucSpace d := (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ)
  refine ⟨x, ?_, hu⟩
  by_cases hx : x ∈ Set.range v
  · exact Or.inl hx
  · right
    rw [euclideanSteinerPoints_edgewise]
    exact ⟨⟨u, rfl⟩, hx⟩

/-! ### Remark 6: Explicit Formulas, Comparison with $1 / \sqrt{k}$, and Sharpness -/

/-- Branch 1 of Remark 6: when
$k \le \lfloor (d + 1) / 2 \rfloor$, $R_{d, k} = \sqrt{(d + 1 - k) / (d k)}$. -/
theorem caratheodoryBound_of_le_half_succ {d k : ℕ} (hk : k ≤ (d + 1) / 2) :
    caratheodoryBound d k = Real.sqrt (((d + 1 - k : ℕ) : ℝ) / ((d : ℝ) * (k : ℝ))) := by
  rw [caratheodoryBound_def, Nat.min_eq_left hk]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    dsimp only
    congr 1
    field_simp

/-- Branch 2 of Remark 6: when
$k > \lfloor (d + 1) / 2 \rfloor$ and $d$ is odd ($d \ge 1$),
$R_{d, k} = (d + 1) / (2 k \sqrt{d})$. -/
theorem caratheodoryBound_of_gt_half_odd {d k : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (hk : (d + 1) / 2 < k) :
    caratheodoryBound d k = ((d : ℝ) + 1) / (2 * (k : ℝ) * Real.sqrt d) := by
  rw [caratheodoryBound_def, Nat.min_eq_right hk.le]
  dsimp only
  rcases hodd with ⟨m, rfl⟩
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hsub : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  rw [hdiv, hsub]
  have hd_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hcalc : (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) /
      ((((2 * m + 1 : ℕ) : ℝ)) * (k : ℝ) ^ 2) =
      ((2 * (m : ℝ) + 1 + 1) / (2 * (k : ℝ) * Real.sqrt (2 * m + 1 : ℕ))) ^ 2 := by
    have hs : Real.sqrt (2 * m + 1 : ℕ) ^ 2 = (2 * m + 1 : ℕ) :=
      Real.sq_sqrt (by positivity)
    push_cast at hs ⊢
    rw [div_pow, mul_pow, mul_pow, hs]
    field_simp
    ring
  rw [hcalc, Real.sqrt_sq (by positivity)]
  push_cast
  rfl

/-- Branch 3 of Remark 6: when
$k > \lfloor (d + 1) / 2 \rfloor$ and $d$ is even ($d \ge 2$),
$R_{d, k} = \sqrt{d + 2} / (2 k)$. -/
theorem caratheodoryBound_of_gt_half_even {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hk : (d + 1) / 2 < k) :
    caratheodoryBound d k = Real.sqrt ((d : ℝ) + 2) / (2 * (k : ℝ)) := by
  rw [caratheodoryBound_def, Nat.min_eq_right hk.le]
  dsimp only
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m + 1) / 2 = m := by omega
  have hsub : m + m + 1 - m = m + 1 := by omega
  rw [hdiv, hsub]
  have hcalc : (((m : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) / ((((m + m : ℕ) : ℝ)) * (k : ℝ) ^ 2) =
      (Real.sqrt (((m + m : ℕ) : ℝ) + 2) / (2 * (k : ℝ))) ^ 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hs : Real.sqrt (((m + m : ℕ) : ℝ) + 2) ^ 2 = ((m + m : ℕ) : ℝ) + 2 :=
      Real.sq_sqrt (by positivity)
    rw [div_pow, mul_pow, hs]
    push_cast
    field_simp
    ring
  rw [hcalc, Real.sqrt_sq (by positivity)]

/-- Remark 6 comparison: for every $d \ge 1$ and $k \ge 2$, the sharp bound `caratheodoryBound d k`
is strictly smaller than the classical approximate Carathéodory bound $1 / \sqrt{k}$. -/
theorem caratheodoryBound_lt_inv_sqrt {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    caratheodoryBound d k < 1 / Real.sqrt k := by
  rw [caratheodoryBound_def]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [one_div, ← Real.sqrt_inv]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  let s : ℕ := min k ((d + 1) / 2)
  have hs_pos : 1 ≤ s := by dsimp only [s]; exact le_min (by omega) (by omega)
  have hs_le_d : s ≤ d := (Nat.min_le_right _ _).trans (by omega)
  have hs_le_k : s ≤ k := Nat.min_le_left _ _
  have hnum : (s : ℝ) * ((d + 1 - s : ℕ) : ℝ) < (d : ℝ) * (k : ℝ) := by
    by_cases hs1 : s = 1
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [hs1, Nat.cast_one, one_mul, Nat.add_sub_cancel]
      nlinarith
    · have hs2 : 2 ≤ s := by omega
      have hsub_le : ((d + 1 - s : ℕ) : ℝ) < (d : ℝ) := by
        have hs2' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have hs_cast : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs_le_k
      nlinarith
  calc
    ((s : ℝ) * ((d + 1 - s : ℕ) : ℝ)) / ((d : ℝ) * (k : ℝ) ^ 2)
        < ((d : ℝ) * (k : ℝ)) / ((d : ℝ) * (k : ℝ) ^ 2) :=
      div_lt_div_of_pos_right hnum (by positivity)
    _ = (k : ℝ)⁻¹ := by field_simp

private theorem regularSimplex_norm_sum_smul_sq {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ))
    (c : Fin (d + 1) → ℝ) :
    ‖∑ i : Fin (d + 1), c i • v i‖ ^ 2 =
      (((d : ℝ) + 1) / (d : ℝ)) * (∑ i : Fin (d + 1), c i ^ 2) -
        (1 / (d : ℝ)) * (∑ i : Fin (d + 1), c i) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hinner_all : ∀ i j : Fin (d + 1),
      ⟪v i, v j⟫ = (if i = j then (d + 1 : ℝ) / d else 0) - 1 / d := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hunit i, one_pow]
      field_simp [hd_pos.ne']
      ring
    · rw [ite_eq_right hij, hinner i j hij]
      ring
  have hsplit : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), c i * (c j * ⟪v i, v j⟫)) =
        ((d : ℝ) + 1) / d * c i ^ 2 - (1 / d) * (c i * ∑ j : Fin (d + 1), c j) := fun i ↦ by
    have hterm : ∀ j : Fin (d + 1),
        c i * (c j * ⟪v i, v j⟫) =
          (if i = j then ((d : ℝ) + 1) / d * (c i * c j) else 0) - (1 / d) * (c i * c j) := by
      intro j
      rw [hinner_all i j]
      by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdiag : (∑ j : Fin (d + 1), if i = j then ((d : ℝ) + 1) / d * (c i * c j) else 0) =
        ((d : ℝ) + 1) / d * c i ^ 2 := by
      simp [Finset.sum_ite_eq, sq]
    have hoff : (∑ j : Fin (d + 1), (1 / d) * (c i * c j)) =
        (1 / d) * (c i * ∑ j : Fin (d + 1), c j) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hdiag, hoff]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- **Sharpness of Theorem 3**: for any $d \ge 1$,
$k \ge 1$, and any regular spherical simplex $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$
($\lVert v_i \rVert = 1$, $\langle v_i, v_j \rangle = -1/d$ for $i \ne j$), letting
$s = \min\{k, \lfloor(d + 1)/2\rfloor\}$, there exists $y_0 \in \mathrm{conv}(v)$ (explicitly with
barycentric weights $\lambda_i = \frac{k - s}{k}\mathbf{1}_{i=0} + \frac{s}{k(d + 1)}$) such that
every $k$-fold barycenter of $v$ is at distance at least `caratheodoryBound d k` from $y_0$, with
equality attained by placing $k - s$ repetitions at $v_0$ and $1$ copy at each of $v_0, \dots,
v_{s-1}$. -/
theorem sharpness_steiner_covering_kfold {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    ∃ y₀ ∈ convexHull ℝ (Set.range v),
      (∃ u₀ : Fin k → Fin (d + 1),
        ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u₀ ℓ)) - y₀‖ = caratheodoryBound d k) ∧
      ∀ u : Fin k → Fin (d + 1),
        caratheodoryBound d k ≤ ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y₀‖ := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let s : ℕ := min k ((d + 1) / 2)
  have hs_le_k : s ≤ k := Nat.min_le_left _ _
  have hs_le_d1 : s ≤ d + 1 := (Nat.min_le_right _ _).trans (by omega)
  let b : Fin (d + 1) → ℝ := fun i ↦
    (if i = 0 then ((k - s : ℕ) : ℝ) else 0) + (s : ℝ) / ((d : ℝ) + 1)
  let lam : Fin (d + 1) → ℝ := fun i ↦ b i / (k : ℝ)
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by dsimp only [b]; split_ifs <;> positivity
  have hb_sum : ∑ i : Fin (d + 1), b i = (k : ℝ) := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_sub hs_le_k]
    field_simp
    ring
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ div_nonneg (hb0 i) hk_pos.le
  have hlam1 : ∑ i : Fin (d + 1), lam i = 1 := by
    simp only [lam, ← Finset.sum_div, hb_sum, div_self hk_pos.ne']
  let y₀ : EucSpace d := ∑ i : Fin (d + 1), lam i • v i
  have hy₀_mem : y₀ ∈ convexHull ℝ (Set.range v) :=
    mem_convexHull_range_iff_approx.mpr ⟨lam, hlam0, hlam1, rfl⟩
  have hnorm_u : ∀ (u : Fin k → Fin (d + 1)),
      ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y₀‖ ^ 2 =
        (((d : ℝ) + 1) / ((d : ℝ) * (k : ℝ) ^ 2)) *
          ∑ i : Fin (d + 1),
            ((((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
              (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) ^ 2 -
          ((s : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) := by
    intro u
    let n : Fin (d + 1) → ℕ := fun i ↦ (Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card
    have hn_sum : ∑ i : Fin (d + 1), n i = k := by
      have h1 : (Finset.univ : Finset (Fin k)).card = ∑ i : Fin (d + 1), n i :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_fin] at h1
      exact h1.symm
    let δ : Fin (d + 1) → ℤ := fun i ↦
      (n i : ℤ) - if i = 0 then ((k - s : ℕ) : ℤ) else 0
    have hδ_sum : ∑ i : Fin (d + 1), δ i = (s : ℤ) := by
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hnc : ∑ i : Fin (d + 1), (n i : ℤ) = (k : ℤ) := by exact_mod_cast hn_sum
      rw [hnc]
      omega
    let c : Fin (d + 1) → ℝ := fun i ↦ ((n i : ℝ) - b i) / (k : ℝ)
    have hvec : (k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y₀ = ∑ i : Fin (d + 1), c i • v i := by
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := u) (fun _ _ ↦ Finset.mem_univ _) (fun ℓ ↦ v (u ℓ))).symm
      have hbar : (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ) =
          ∑ i : Fin (d + 1), ((n i : ℝ) / (k : ℝ)) • v i := by
        rw [hfib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconst : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin k ↦ u ℓ = i), v (u ℓ) =
            (n i : ℝ) • v i := by
          trans ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin k ↦ u ℓ = i), v i
          · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
          · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hconst, smul_smul, div_eq_mul_inv, mul_comm]
      rw [hbar, show y₀ = ∑ i : Fin (d + 1), lam i • v i from rfl, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      dsimp only [c, lam]
      ring
    have hc_sum : ∑ i : Fin (d + 1), c i = 0 := by
      simp only [c, ← Finset.sum_div, Finset.sum_sub_distrib, hb_sum]
      have hnc : ∑ i : Fin (d + 1), (n i : ℝ) = (k : ℝ) := by exact_mod_cast hn_sum
      rw [hnc, sub_self, zero_div]
    have hnorm_sum := regularSimplex_norm_sum_smul_sq hd hunit hinner c
    rw [hc_sum, zero_pow two_ne_zero, mul_zero, sub_zero] at hnorm_sum
    have hdiff_c : ∀ i : Fin (d + 1), c i = ((δ i : ℝ) - (s : ℝ) / ((d : ℝ) + 1)) / (k : ℝ) := by
      intro i
      dsimp only [c, δ, b]
      push_cast
      split_ifs <;> ring
    have hc_sq : ∑ i : Fin (d + 1), c i ^ 2 =
        ((∑ i : Fin (d + 1), (δ i : ℝ) ^ 2) - (s : ℝ) ^ 2 / ((d : ℝ) + 1)) / (k : ℝ) ^ 2 := by
      have hterm : ∀ i : Fin (d + 1), c i ^ 2 =
          ((δ i : ℝ) ^ 2 - 2 * ((s : ℝ) / ((d : ℝ) + 1)) * (δ i : ℝ) +
            ((s : ℝ) / ((d : ℝ) + 1)) ^ 2) / (k : ℝ) ^ 2 := fun i ↦ by
        rw [hdiff_c i, div_pow]; congr 1; ring
      have hconst_sum : ∑ _i : Fin (d + 1), (((s : ℝ) / ((d : ℝ) + 1)) ^ 2) =
          ((d : ℝ) + 1) * ((s : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
      have hδ_cast : ∑ i : Fin (d + 1), (δ i : ℝ) = (s : ℝ) := by exact_mod_cast hδ_sum
      have hsq_eq : ∑ i : Fin (d + 1),
          ((δ i : ℝ) ^ 2 - 2 * ((s : ℝ) / ((d : ℝ) + 1)) * (δ i : ℝ) +
            ((s : ℝ) / ((d : ℝ) + 1)) ^ 2) =
          (∑ i : Fin (d + 1), (δ i : ℝ) ^ 2) -
            2 * ((s : ℝ) / ((d : ℝ) + 1)) * (∑ i : Fin (d + 1), (δ i : ℝ)) +
            ((d : ℝ) + 1) * ((s : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hconst_sum]
      simp_rw [hterm, ← Finset.sum_div]
      rw [hsq_eq, hδ_cast]
      have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
      congr 1
      field_simp
      ring
    rw [hvec, hnorm_sum, hc_sq]
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    change (((d : ℝ) + 1) / (d : ℝ)) *
        ((∑ i : Fin (d + 1), (δ i : ℝ) ^ 2 - (s : ℝ) ^ 2 / ((d : ℝ) + 1)) / (k : ℝ) ^ 2) =
      (((d : ℝ) + 1) / ((d : ℝ) * (k : ℝ) ^ 2)) * ∑ i : Fin (d + 1), (δ i : ℝ) ^ 2 -
        (s : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)
    field_simp
  have hcb_nonneg : 0 ≤ caratheodoryBound d k := by
    rw [caratheodoryBound_def]; exact Real.sqrt_nonneg _
  have hcb_sq : caratheodoryBound d k ^ 2 =
      ((s : ℝ) * ((d + 1 - s : ℕ) : ℝ)) / ((d : ℝ) * (k : ℝ) ^ 2) := by
    rw [caratheodoryBound_def]
    exact Real.sq_sqrt (by positivity)
  have htarget_eq : (((d : ℝ) + 1) / ((d : ℝ) * (k : ℝ) ^ 2)) * (s : ℝ) -
      ((s : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) = caratheodoryBound d k ^ 2 := by
    rw [hcb_sq, Nat.cast_sub hs_le_d1]
    push_cast
    ring
  refine ⟨y₀, hy₀_mem, ?_, ?_⟩
  · let u₀ : Fin k → Fin (d + 1) := fun ℓ ↦
      if hℓ : (ℓ : ℕ) < s then ⟨(ℓ : ℕ), lt_of_lt_of_le hℓ hs_le_d1⟩ else 0
    have hcount : ∀ i : Fin (d + 1),
        (Finset.univ.filter fun ℓ : Fin k ↦ u₀ ℓ = i).card =
          (if i = 0 then k - s else 0) + (if (i : ℕ) < s then 1 else 0) := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have hs_pos : 0 < s := by
          dsimp only [s]
          exact lt_min hk (Nat.div_pos (by omega) zero_lt_two)
        have hset : (Finset.univ.filter fun ℓ : Fin k ↦ u₀ ℓ = 0) =
            Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) = 0 ∨ s ≤ (ℓ : ℕ) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₀, Fin.ext_iff]
          by_cases hℓ : (ℓ : ℕ) < s
          · rw [dite_eq_left hℓ]; simp only [Fin.val_zero]; omega
          · rw [dite_eq_right hℓ]; simp only [Fin.val_zero]
            exact ⟨fun _ ↦ Or.inr (not_lt.mp hℓ), fun _ ↦ trivial⟩
        have hdisj : Disjoint (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) = 0)
            (Finset.univ.filter fun ℓ : Fin k ↦ s ≤ (ℓ : ℕ)) :=
          Finset.disjoint_filter.mpr fun ℓ _ h0 hge ↦ by omega
        have hunion : (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) = 0 ∨ s ≤ (ℓ : ℕ)) =
            (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) = 0) ∪
            (Finset.univ.filter fun ℓ : Fin k ↦ s ≤ (ℓ : ℕ)) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        rw [hset, hunion, Finset.card_union_of_disjoint hdisj]
        have hc1 : (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) = 0).card = 1 := by
          have hs0 : (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) = 0) =
              ({⟨0, hk⟩} : Finset (Fin k)) := by
            ext ℓ; simp [Fin.ext_iff]
          rw [hs0, Finset.card_singleton]
        have hc2 : (Finset.univ.filter fun ℓ : Fin k ↦ s ≤ (ℓ : ℕ)).card = k - s := by
          have hs_compl : (Finset.univ.filter fun ℓ : Fin k ↦ s ≤ (ℓ : ℕ)) =
              (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) < s)ᶜ := by
            ext ℓ; simp [not_lt]
          have hcard_lt : (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) < s).card = s := by
            let emb : Fin s ↪ Fin k :=
              ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hs_le_k⟩,
                fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
            have heq : (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℕ) < s) =
                Finset.univ.map emb := by
              ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
              exact ⟨fun h ↦ ⟨⟨ℓ.1, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.isLt⟩
            rw [heq, Finset.card_map, Finset.card_fin]
          rw [hs_compl, Finset.card_compl, Fintype.card_fin, hcard_lt]
        rw [hc1, hc2, ite_eq_left rfl, Fin.val_zero, ite_eq_left hs_pos]
        omega
      · by_cases his : (i : ℕ) < s
        · have hi_nz : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hset : (Finset.univ.filter fun ℓ : Fin k ↦ u₀ ℓ = i) =
              ({⟨i.1, lt_of_lt_of_le his hs_le_k⟩} : Finset (Fin k)) := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u₀,
              Fin.ext_iff]
            by_cases hℓ : (ℓ : ℕ) < s
            · rw [dite_eq_left hℓ]
            · rw [dite_eq_right hℓ]; simp only [Fin.val_zero]
              exact ⟨fun h ↦ absurd h.symm hi_nz, fun h ↦ absurd (h ▸ his) hℓ⟩
          rw [hset, Finset.card_singleton, ite_eq_right hi0, ite_eq_left his]
        · have hset : (Finset.univ.filter fun ℓ : Fin k ↦ u₀ ℓ = i) = ∅ := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, u₀, Fin.ext_iff]
            by_cases hℓ : (ℓ : ℕ) < s
            · rw [dite_eq_left hℓ]; exact fun h ↦ his (h ▸ hℓ)
            · rw [dite_eq_right hℓ]; simp only [Fin.val_zero]; exact fun h ↦ hi0 (Fin.ext h.symm)
          rw [hset, Finset.card_empty, ite_eq_right hi0, ite_eq_right his]
    have hsq_eq : ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u₀ ℓ)) - y₀‖ ^ 2 = caratheodoryBound d k ^ 2 := by
      rw [hnorm_u u₀]
      have hterm : ∀ i : Fin (d + 1),
          ((((Finset.univ.filter fun ℓ : Fin k ↦ u₀ ℓ = i).card : ℤ) -
            (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) ^ 2 =
            if (i : ℕ) < s then 1 else 0 := fun i ↦ by
        rw [hcount i]
        split_ifs <;> simp
      have hsum_s : ∑ i : Fin (d + 1), (if (i : ℕ) < s then (1 : ℝ) else 0) = (s : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        let emb : Fin s ↪ Fin (d + 1) :=
          ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hs_le_d1⟩,
            fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
        have heq : (Finset.univ.filter fun i : Fin (d + 1) ↦ (i : ℕ) < s) =
            Finset.univ.map emb := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.isLt⟩
        rw [heq, Finset.card_map, Finset.card_fin]
      simp_rw [hterm, hsum_s]
      exact htarget_eq
    exact ⟨u₀, (sq_eq_sq₀ (norm_nonneg _) hcb_nonneg).mp hsq_eq⟩
  · intro u
    have hsq_ge : caratheodoryBound d k ^ 2 ≤ ‖(k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y₀‖ ^ 2 := by
      rw [hnorm_u u, ← htarget_eq]
      have hsum_ge : (s : ℝ) ≤ ∑ i : Fin (d + 1),
          ((((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
            (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) ^ 2 := by
        have hsum_eq_s : ∑ i : Fin (d + 1),
            ((((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
              (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) = (s : ℝ) := by
          have hsub : ∀ i : Fin (d + 1),
              ((((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
                (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
                ((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℝ) -
                  (if i = 0 then ((k - s : ℕ) : ℝ) else 0) := fun i ↦ by
            push_cast
            split_ifs <;> rfl
          simp_rw [hsub, Finset.sum_sub_distrib]
          have hcard : ∑ i : Fin (d + 1),
              ((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℝ) = (k : ℝ) := by
            have hnat : ∑ i : Fin (d + 1),
                (Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card = k := by
              have h1 : (Finset.univ : Finset (Fin k)).card =
                  ∑ i : Fin (d + 1), (Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card :=
                Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
              rw [Finset.card_fin] at h1
              exact h1.symm
            exact_mod_cast hnat
          have hsum_ite : ∑ i : Fin (d + 1), (if i = 0 then ((k - s : ℕ) : ℝ) else 0) =
              ((k - s : ℕ) : ℝ) := by
            simp
          rw [hcard, hsum_ite, Nat.cast_sub hs_le_k]
          ring
        calc
          (s : ℝ) = ∑ i : Fin (d + 1),
              ((((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
                (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) := hsum_eq_s.symm
          _ ≤ ∑ i : Fin (d + 1),
              ((((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
                (if i = 0 then ((k - s : ℕ) : ℤ) else 0) : ℤ) : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              let zi : ℤ := ((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) -
                (if i = 0 then ((k - s : ℕ) : ℤ) else 0)
              have hle : zi ≤ zi ^ 2 := by
                rcases le_or_gt zi 0 with hz | hz
                · nlinarith
                · nlinarith
              have hle_real : (zi : ℝ) ≤ (zi : ℝ) ^ 2 := by exact_mod_cast hle
              exact hle_real
      linarith [mul_le_mul_of_nonneg_left hsum_ge
        (show 0 ≤ ((d : ℝ) + 1) / ((d : ℝ) * (k : ℝ) ^ 2) by positivity)]
    nlinarith [norm_nonneg ((k : ℝ)⁻¹ • (∑ ℓ : Fin k, v (u ℓ)) - y₀)]


end Papers.arxiv_2606_25854

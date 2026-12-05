module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Das, Nabadwip Sarkar, "Radii of
   Concavity for Subclasses of Univalent Functions Associated with the Exponential Mapping",
   arXiv:2609.26154, https://arxiv.org/abs/2609.26154. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26154.Basic

/-!
# Monotonicity and Certified Numerical Bounds for Exponential Concavity Radii

Comparative monotonicity and certified 8-decimal-place numerical approximations for the concavity
radii of the exponential Ma–Minda starlike and convex subclasses (`arXiv:2609.26154`):
(1) strict monotonicity of `Complex.expStarlikeConcavityRadius` and
`Complex.expConvexConcavityRadius` with respect to the opening parameter `A > 1`, including
`StrictMonoOn` on `(1, 2]` and `(1, ∞)`;
(2) the strict comparison
`Complex.expStarlikeConcavityRadius A < Complex.expConvexConcavityRadius A` for all `1 < A`;
(3) certified 8-decimal-place open-interval enclosures and `5e-9` error bounds at the six
opening parameters `A ∈ {6 / 5, 7 / 5, 3 / 2, 8 / 5, 9 / 5, 2}`, proved via degree-7 Taylor
polynomial bounds and remainder estimates for `Real.exp`.

## Main declarations

- `Complex.expStarlikeConcavityRadius_lt_of_lt`,
  `Complex.strictMonoOn_expStarlikeConcavityRadius`,
  `Complex.strictMonoOn_expStarlikeConcavityRadius_Ioi`,
  `Complex.expConvexConcavityRadius_lt_of_lt`,
  `Complex.strictMonoOn_expConvexConcavityRadius`,
  `Complex.strictMonoOn_expConvexConcavityRadius_Ioi`: strict monotonicity of both concavity
  radii in the opening parameter `A`.
- `Complex.expStarlikeConcavityRadius_lt_expConvexConcavityRadius`: strict inequality
  $R_{\mathcal{S}_e^*, \mathcal{C}_c(A)} < R_{\mathcal{C}_e, \mathcal{C}_c(A)}$ for all `1 < A`.
- `Complex.expStarlikeConcavityRadius_six_fifths_mem_Ioo`,
  `Complex.abs_expStarlikeConcavityRadius_six_fifths_sub_lt`,
  `Complex.expConvexConcavityRadius_six_fifths_mem_Ioo`,
  `Complex.abs_expConvexConcavityRadius_six_fifths_sub_lt`,
  `Complex.expStarlikeConcavityRadius_seven_fifths_mem_Ioo`,
  `Complex.abs_expStarlikeConcavityRadius_seven_fifths_sub_lt`,
  `Complex.expConvexConcavityRadius_seven_fifths_mem_Ioo`,
  `Complex.abs_expConvexConcavityRadius_seven_fifths_sub_lt`,
  `Complex.expStarlikeConcavityRadius_three_halves_mem_Ioo`,
  `Complex.abs_expStarlikeConcavityRadius_three_halves_sub_lt`,
  `Complex.expConvexConcavityRadius_three_halves_mem_Ioo`,
  `Complex.abs_expConvexConcavityRadius_three_halves_sub_lt`,
  `Complex.expStarlikeConcavityRadius_eight_fifths_mem_Ioo`,
  `Complex.abs_expStarlikeConcavityRadius_eight_fifths_sub_lt`,
  `Complex.expConvexConcavityRadius_eight_fifths_mem_Ioo`,
  `Complex.abs_expConvexConcavityRadius_eight_fifths_sub_lt`,
  `Complex.expStarlikeConcavityRadius_nine_fifths_mem_Ioo`,
  `Complex.abs_expStarlikeConcavityRadius_nine_fifths_sub_lt`,
  `Complex.expConvexConcavityRadius_nine_fifths_mem_Ioo`,
  `Complex.abs_expConvexConcavityRadius_nine_fifths_sub_lt`,
  `Complex.expStarlikeConcavityRadius_two_mem_Ioo`,
  `Complex.abs_expStarlikeConcavityRadius_two_sub_lt`,
  `Complex.expConvexConcavityRadius_two_mem_Ioo`,
  `Complex.abs_expConvexConcavityRadius_two_sub_lt`,
  `Complex.table1_bounds`: certified 8-decimal-place bounds for all six tabulated opening
  parameters.

## Source correspondence

In `final__1_.tex` (`arXiv:2609.26154`):
- `\label{rem:numerical_trends}` (strict monotonicity in `A`):
  `Complex.expStarlikeConcavityRadius_lt_of_lt`,
  `Complex.strictMonoOn_expStarlikeConcavityRadius`,
  `Complex.strictMonoOn_expStarlikeConcavityRadius_Ioi`,
  `Complex.expConvexConcavityRadius_lt_of_lt`,
  `Complex.strictMonoOn_expConvexConcavityRadius`,
  `Complex.strictMonoOn_expConvexConcavityRadius_Ioi`.
- `\label{rem:numerical_trends}` (strict comparison between classes):
  `Complex.expStarlikeConcavityRadius_lt_expConvexConcavityRadius`.
- `\label{tab1}`: all 24 individual interval/error bounds and `Complex.table1_bounds`.

## Formalization Notes

None.
-/

public section

namespace Complex

/-! ### Monotonicity in $A$ and comparison between $\mathcal{S}_e^*$ and $\mathcal{C}_e$ -/

section MonotonicityAndComparison

/-- Strict monotonicity of `Complex.expStarlikeConcavityRadius` in the opening parameter `A`
whenever `1 < A₁` and `A₁ < A₂`. -/
theorem expStarlikeConcavityRadius_lt_of_lt {A₁ A₂ : ℝ} (hA1 : 1 < A₁) (hlt : A₁ < A₂) :
    expStarlikeConcavityRadius A₁ < expStarlikeConcavityRadius A₂ := by
  have hA2 : 1 < A₂ := hA1.trans hlt
  have hmem1 := expStarlikeConcavityRadius_mem_Ioo hA1
  have hmem2 := expStarlikeConcavityRadius_mem_Ioo hA2
  set r₁ := expStarlikeConcavityRadius A₁
  set r₂ := expStarlikeConcavityRadius A₂
  have hdiff : expStarlikePhi A₂ r₁ - expStarlikePhi A₁ r₁ =
      ((A₂ - A₁) / 2) * ((1 - r₁) / (1 + r₁)) := by
    rw [expStarlikePhi_def, expStarlikePhi_def]
    ring
  have hphi_pos : 0 < expStarlikePhi A₂ r₁ := by
    have hmul : 0 < ((A₂ - A₁) / 2) * ((1 - r₁) / (1 + r₁)) :=
      mul_pos (div_pos (sub_pos.mpr hlt) two_pos)
        (div_pos (sub_pos.mpr hmem1.2) (by linarith [hmem1.1]))
    linarith [expStarlikeConcavityRadius_phi_eq_zero hA1]
  have hlt_phi : expStarlikePhi A₂ r₂ < expStarlikePhi A₂ r₁ := by
    rwa [expStarlikeConcavityRadius_phi_eq_zero hA2]
  exact ((strictAntiOn_expStarlikePhi hA2).lt_iff_gt hmem2.1.le hmem1.1.le).mp hlt_phi

/-- `Complex.expStarlikeConcavityRadius` is strictly increasing on `(1, 2]`. -/
theorem strictMonoOn_expStarlikeConcavityRadius :
    StrictMonoOn expStarlikeConcavityRadius (Set.Ioc (1 : ℝ) 2) :=
  fun _ h₁ _ _ hlt ↦ expStarlikeConcavityRadius_lt_of_lt h₁.1 hlt

/-- `Complex.expStarlikeConcavityRadius` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_expStarlikeConcavityRadius_Ioi :
    StrictMonoOn expStarlikeConcavityRadius (Set.Ioi (1 : ℝ)) :=
  fun _ h₁ _ _ hlt ↦ expStarlikeConcavityRadius_lt_of_lt h₁ hlt

/-- Strict monotonicity of `Complex.expConvexConcavityRadius` in the opening parameter `A`
whenever `1 < A₁` and `A₁ < A₂`. -/
theorem expConvexConcavityRadius_lt_of_lt {A₁ A₂ : ℝ} (hA1 : 1 < A₁) (hlt : A₁ < A₂) :
    expConvexConcavityRadius A₁ < expConvexConcavityRadius A₂ := by
  have hA2 : 1 < A₂ := hA1.trans hlt
  have hmem1 := expConvexConcavityRadius_mem_Ioo hA1
  have hmem2 := expConvexConcavityRadius_mem_Ioo hA2
  set r₁ := expConvexConcavityRadius A₁
  set r₂ := expConvexConcavityRadius A₂
  have hdiff : expConvexPhi A₂ r₁ - expConvexPhi A₁ r₁ =
      ((A₂ - A₁) / 2) * ((1 - r₁) / (1 + r₁)) := by
    rw [expConvexPhi_def, expConvexPhi_def]
    ring
  have hphi_pos : 0 < expConvexPhi A₂ r₁ := by
    have hmul : 0 < ((A₂ - A₁) / 2) * ((1 - r₁) / (1 + r₁)) :=
      mul_pos (div_pos (sub_pos.mpr hlt) two_pos)
        (div_pos (sub_pos.mpr hmem1.2) (by linarith [hmem1.1]))
    linarith [expConvexConcavityRadius_phi_eq_zero hA1]
  have hlt_phi : expConvexPhi A₂ r₂ < expConvexPhi A₂ r₁ := by
    rwa [expConvexConcavityRadius_phi_eq_zero hA2]
  exact ((strictAntiOn_expConvexPhi hA2).lt_iff_gt hmem2.1.le hmem1.1.le).mp hlt_phi

/-- `Complex.expConvexConcavityRadius` is strictly increasing on `(1, 2]`. -/
theorem strictMonoOn_expConvexConcavityRadius :
    StrictMonoOn expConvexConcavityRadius (Set.Ioc (1 : ℝ) 2) :=
  fun _ h₁ _ _ hlt ↦ expConvexConcavityRadius_lt_of_lt h₁.1 hlt

/-- `Complex.expConvexConcavityRadius` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_expConvexConcavityRadius_Ioi :
    StrictMonoOn expConvexConcavityRadius (Set.Ioi (1 : ℝ)) :=
  fun _ h₁ _ _ hlt ↦ expConvexConcavityRadius_lt_of_lt h₁ hlt

/-- For every `1 < A`, the starlike concavity radius is strictly smaller than the convex
concavity radius: `expStarlikeConcavityRadius A < expConvexConcavityRadius A`. -/
theorem expStarlikeConcavityRadius_lt_expConvexConcavityRadius {A : ℝ} (hA : 1 < A) :
    expStarlikeConcavityRadius A < expConvexConcavityRadius A := by
  have hmem1 := expStarlikeConcavityRadius_mem_Ioo hA
  have hmem2 := expConvexConcavityRadius_mem_Ioo hA
  set r₁ := expStarlikeConcavityRadius A
  set r₂ := expConvexConcavityRadius A
  have hrel : expConvexPhi A r₁ = expStarlikePhi A r₁ + r₁ := by
    rw [expConvexPhi_def, expStarlikePhi_def]
    ring
  have hpos : expConvexPhi A r₂ < expConvexPhi A r₁ := by
    rw [expConvexConcavityRadius_phi_eq_zero hA, hrel, expStarlikeConcavityRadius_phi_eq_zero hA,
      zero_add]
    exact hmem1.1
  exact ((strictAntiOn_expConvexPhi hA).lt_iff_gt hmem2.1.le hmem1.1.le).mp hpos

end MonotonicityAndComparison

/-! ### Certified 8-decimal-place numerical bounds -/

section CertifiedBounds

private lemma sum_range_eight_eq (x : ℝ) :
    (∑ i ∈ Finset.range 8, x ^ i / (i.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 := by
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.succ_eq_add_one, zero_add, mul_one, div_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.reduceMul]

private lemma exp_poly8_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 ≤
      Real.exp x := by
  rw [← sum_range_eight_eq x]
  exact Real.sum_le_exp_of_nonneg hx 8

private lemma exp_le_poly8_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 +
        x ^ 8 / 35840 := by
  have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
  have hrem : x ^ 8 * (8 + 1 : ℝ) / ((Nat.factorial 8 : ℝ) * 8) = x ^ 8 / 35840 := by
    rw [hfac]
    ring
  rw [← sum_range_eight_eq x, ← hrem]
  exact Real.exp_bound' hx0 hx1 (by decide : 0 < 8)

private lemma expStarlikePhi_pos_of_series {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpoly :
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 + r ^ 7 / 5040 +
          r ^ 8 / 35840 + r <
        ((A + 1) / 2) * ((1 - r) / (1 + r))) :
    0 < expStarlikePhi A r := by
  rw [expStarlikePhi_def]
  linarith [exp_le_poly8_add hr0 hr1]

private lemma expStarlikePhi_neg_of_series {A r : ℝ} (hr0 : 0 ≤ r)
    (hpoly :
      ((A + 1) / 2) * ((1 - r) / (1 + r)) <
        1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 + r ^ 7 / 5040 +
          r) :
    expStarlikePhi A r < 0 := by
  rw [expStarlikePhi_def]
  linarith [exp_poly8_le hr0]

private lemma expConvexPhi_pos_of_series {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpoly :
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 + r ^ 7 / 5040 +
          r ^ 8 / 35840 <
        ((A + 1) / 2) * ((1 - r) / (1 + r))) :
    0 < expConvexPhi A r := by
  rw [expConvexPhi_def]
  linarith [exp_le_poly8_add hr0 hr1]

private lemma expConvexPhi_neg_of_series {A r : ℝ} (hr0 : 0 ≤ r)
    (hpoly :
      ((A + 1) / 2) * ((1 - r) / (1 + r)) <
        1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 + r ^ 7 / 5040) :
    expConvexPhi A r < 0 := by
  rw [expConvexPhi_def]
  linarith [exp_poly8_le hr0]

private lemma expStarlikeConcavityRadius_mem_Ioo_of_bounds {A lo hi : ℝ} (hA : 1 < A)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi) (hlo : 0 < expStarlikePhi A lo)
    (hhi : expStarlikePhi A hi < 0) :
    expStarlikeConcavityRadius A ∈ Set.Ioo lo hi := by
  have hmem := expStarlikeConcavityRadius_mem_Ioo hA
  have hzero := expStarlikeConcavityRadius_phi_eq_zero hA
  have hlt1 : lo < expStarlikeConcavityRadius A :=
    ((strictAntiOn_expStarlikePhi hA).lt_iff_gt hmem.1.le hlo0).mp (hzero ▸ hlo)
  have hlt2 : expStarlikeConcavityRadius A < hi :=
    ((strictAntiOn_expStarlikePhi hA).lt_iff_gt hhi0 hmem.1.le).mp (hzero ▸ hhi)
  exact ⟨hlt1, hlt2⟩

private lemma expConvexConcavityRadius_mem_Ioo_of_bounds {A lo hi : ℝ} (hA : 1 < A)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi) (hlo : 0 < expConvexPhi A lo)
    (hhi : expConvexPhi A hi < 0) :
    expConvexConcavityRadius A ∈ Set.Ioo lo hi := by
  have hmem := expConvexConcavityRadius_mem_Ioo hA
  have hzero := expConvexConcavityRadius_phi_eq_zero hA
  have hlt1 : lo < expConvexConcavityRadius A :=
    ((strictAntiOn_expConvexPhi hA).lt_iff_gt hmem.1.le hlo0).mp (hzero ▸ hlo)
  have hlt2 : expConvexConcavityRadius A < hi :=
    ((strictAntiOn_expConvexPhi hA).lt_iff_gt hhi0 hmem.1.le).mp (hzero ▸ hhi)
  exact ⟨hlt1, hlt2⟩

private lemma expStarlikeConcavityRadius_mem_Ioo_of_series {A lo hi : ℝ} (hA : 1 < A)
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi)
    (hlo_poly :
      1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6 + lo ^ 4 / 24 + lo ^ 5 / 120 + lo ^ 6 / 720 +
          lo ^ 7 / 5040 + lo ^ 8 / 35840 + lo <
        ((A + 1) / 2) * ((1 - lo) / (1 + lo)))
    (hhi_poly :
      ((A + 1) / 2) * ((1 - hi) / (1 + hi)) <
        1 + hi + hi ^ 2 / 2 + hi ^ 3 / 6 + hi ^ 4 / 24 + hi ^ 5 / 120 + hi ^ 6 / 720 +
          hi ^ 7 / 5040 + hi) :
    expStarlikeConcavityRadius A ∈ Set.Ioo lo hi :=
  expStarlikeConcavityRadius_mem_Ioo_of_bounds hA hlo0 hhi0
    (expStarlikePhi_pos_of_series hlo0 hlo1 hlo_poly)
    (expStarlikePhi_neg_of_series hhi0 hhi_poly)

private lemma expConvexConcavityRadius_mem_Ioo_of_series {A lo hi : ℝ} (hA : 1 < A)
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi)
    (hlo_poly :
      1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6 + lo ^ 4 / 24 + lo ^ 5 / 120 + lo ^ 6 / 720 +
          lo ^ 7 / 5040 + lo ^ 8 / 35840 <
        ((A + 1) / 2) * ((1 - lo) / (1 + lo)))
    (hhi_poly :
      ((A + 1) / 2) * ((1 - hi) / (1 + hi)) <
        1 + hi + hi ^ 2 / 2 + hi ^ 3 / 6 + hi ^ 4 / 24 + hi ^ 5 / 120 + hi ^ 6 / 720 +
          hi ^ 7 / 5040) :
    expConvexConcavityRadius A ∈ Set.Ioo lo hi :=
  expConvexConcavityRadius_mem_Ioo_of_bounds hA hlo0 hhi0
    (expConvexPhi_pos_of_series hlo0 hlo1 hlo_poly)
    (expConvexPhi_neg_of_series hhi0 hhi_poly)

private lemma abs_sub_lt_of_mem_Ioo {R lo hi t ε : ℝ} (hmem : R ∈ Set.Ioo lo hi)
    (hlo : t - ε ≤ lo) (hhi : hi ≤ t + ε) : |R - t| < ε :=
  abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Open-interval enclosure for `Complex.expStarlikeConcavityRadius (6 / 5)`. -/
theorem expStarlikeConcavityRadius_six_fifths_mem_Ioo :
    expStarlikeConcavityRadius (6 / 5) ∈ Set.Ioo (0.024035695 : ℝ) 0.024035705 :=
  expStarlikeConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expStarlikeConcavityRadius (6 / 5)`. -/
theorem abs_expStarlikeConcavityRadius_six_fifths_sub_lt :
    |expStarlikeConcavityRadius (6 / 5) - 0.02403570| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expStarlikeConcavityRadius_six_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expConvexConcavityRadius (6 / 5)`. -/
theorem expConvexConcavityRadius_six_fifths_mem_Ioo :
    expConvexConcavityRadius (6 / 5) ∈ Set.Ioo (0.031762925 : ℝ) 0.031762935 :=
  expConvexConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expConvexConcavityRadius (6 / 5)`. -/
theorem abs_expConvexConcavityRadius_six_fifths_sub_lt :
    |expConvexConcavityRadius (6 / 5) - 0.03176293| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expConvexConcavityRadius_six_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expStarlikeConcavityRadius (7 / 5)`. -/
theorem expStarlikeConcavityRadius_seven_fifths_mem_Ioo :
    expStarlikeConcavityRadius (7 / 5) ∈ Set.Ioo (0.046325615 : ℝ) 0.046325625 :=
  expStarlikeConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expStarlikeConcavityRadius (7 / 5)`. -/
theorem abs_expStarlikeConcavityRadius_seven_fifths_sub_lt :
    |expStarlikeConcavityRadius (7 / 5) - 0.04632562| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expStarlikeConcavityRadius_seven_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expConvexConcavityRadius (7 / 5)`. -/
theorem expConvexConcavityRadius_seven_fifths_mem_Ioo :
    expConvexConcavityRadius (7 / 5) ∈ Set.Ioo (0.060723975 : ℝ) 0.060723985 :=
  expConvexConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expConvexConcavityRadius (7 / 5)`. -/
theorem abs_expConvexConcavityRadius_seven_fifths_sub_lt :
    |expConvexConcavityRadius (7 / 5) - 0.06072398| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expConvexConcavityRadius_seven_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expStarlikeConcavityRadius (3 / 2)`. -/
theorem expStarlikeConcavityRadius_three_halves_mem_Ioo :
    expStarlikeConcavityRadius (3 / 2) ∈ Set.Ioo (0.056890295 : ℝ) 0.056890305 :=
  expStarlikeConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expStarlikeConcavityRadius (3 / 2)`. -/
theorem abs_expStarlikeConcavityRadius_three_halves_sub_lt :
    |expStarlikeConcavityRadius (3 / 2) - 0.05689030| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expStarlikeConcavityRadius_three_halves_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expConvexConcavityRadius (3 / 2)`. -/
theorem expConvexConcavityRadius_three_halves_mem_Ioo :
    expConvexConcavityRadius (3 / 2) ∈ Set.Ioo (0.074289765 : ℝ) 0.074289775 :=
  expConvexConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expConvexConcavityRadius (3 / 2)`. -/
theorem abs_expConvexConcavityRadius_three_halves_sub_lt :
    |expConvexConcavityRadius (3 / 2) - 0.07428977| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expConvexConcavityRadius_three_halves_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expStarlikeConcavityRadius (8 / 5)`. -/
theorem expStarlikeConcavityRadius_eight_fifths_mem_Ioo :
    expStarlikeConcavityRadius (8 / 5) ∈ Set.Ioo (0.067101775 : ℝ) 0.067101785 :=
  expStarlikeConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expStarlikeConcavityRadius (8 / 5)`. -/
theorem abs_expStarlikeConcavityRadius_eight_fifths_sub_lt :
    |expStarlikeConcavityRadius (8 / 5) - 0.06710178| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expStarlikeConcavityRadius_eight_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expConvexConcavityRadius (8 / 5)`. -/
theorem expConvexConcavityRadius_eight_fifths_mem_Ioo :
    expConvexConcavityRadius (8 / 5) ∈ Set.Ioo (0.087306185 : ℝ) 0.087306195 :=
  expConvexConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expConvexConcavityRadius (8 / 5)`. -/
theorem abs_expConvexConcavityRadius_eight_fifths_sub_lt :
    |expConvexConcavityRadius (8 / 5) - 0.08730619| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expConvexConcavityRadius_eight_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expStarlikeConcavityRadius (9 / 5)`. -/
theorem expStarlikeConcavityRadius_nine_fifths_mem_Ioo :
    expStarlikeConcavityRadius (9 / 5) ∈ Set.Ioo (0.086551765 : ℝ) 0.086551775 :=
  expStarlikeConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expStarlikeConcavityRadius (9 / 5)`. -/
theorem abs_expStarlikeConcavityRadius_nine_fifths_sub_lt :
    |expStarlikeConcavityRadius (9 / 5) - 0.08655177| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expStarlikeConcavityRadius_nine_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expConvexConcavityRadius (9 / 5)`. -/
theorem expConvexConcavityRadius_nine_fifths_mem_Ioo :
    expConvexConcavityRadius (9 / 5) ∈ Set.Ioo (0.111844145 : ℝ) 0.111844155 :=
  expConvexConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expConvexConcavityRadius (9 / 5)`. -/
theorem abs_expConvexConcavityRadius_nine_fifths_sub_lt :
    |expConvexConcavityRadius (9 / 5) - 0.11184415| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expConvexConcavityRadius_nine_fifths_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expStarlikeConcavityRadius 2`. -/
theorem expStarlikeConcavityRadius_two_mem_Ioo :
    expStarlikeConcavityRadius 2 ∈ Set.Ioo (0.104829575 : ℝ) 0.104829585 :=
  expStarlikeConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expStarlikeConcavityRadius 2`. -/
theorem abs_expStarlikeConcavityRadius_two_sub_lt :
    |expStarlikeConcavityRadius 2 - 0.10482958| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expStarlikeConcavityRadius_two_mem_Ioo (by norm_num) (by norm_num)

/-- Open-interval enclosure for `Complex.expConvexConcavityRadius 2`. -/
theorem expConvexConcavityRadius_two_mem_Ioo :
    expConvexConcavityRadius 2 ∈ Set.Ioo (0.134607075 : ℝ) 0.134607085 :=
  expConvexConcavityRadius_mem_Ioo_of_series (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Certified 8-decimal-place bound for `Complex.expConvexConcavityRadius 2`. -/
theorem abs_expConvexConcavityRadius_two_sub_lt :
    |expConvexConcavityRadius 2 - 0.13460708| < 5e-9 :=
  abs_sub_lt_of_mem_Ioo expConvexConcavityRadius_two_mem_Ioo (by norm_num) (by norm_num)

/-- Bundled certification of the 8-decimal-place approximations for
`Complex.expStarlikeConcavityRadius` and `Complex.expConvexConcavityRadius` at the six opening
parameters `6 / 5`, `7 / 5`, `3 / 2`, `8 / 5`, `9 / 5`, and `2`. -/
theorem table1_bounds :
    |expStarlikeConcavityRadius (6 / 5) - 0.02403570| < 5e-9 ∧
      |expConvexConcavityRadius (6 / 5) - 0.03176293| < 5e-9 ∧
      |expStarlikeConcavityRadius (7 / 5) - 0.04632562| < 5e-9 ∧
      |expConvexConcavityRadius (7 / 5) - 0.06072398| < 5e-9 ∧
      |expStarlikeConcavityRadius (3 / 2) - 0.05689030| < 5e-9 ∧
      |expConvexConcavityRadius (3 / 2) - 0.07428977| < 5e-9 ∧
      |expStarlikeConcavityRadius (8 / 5) - 0.06710178| < 5e-9 ∧
      |expConvexConcavityRadius (8 / 5) - 0.08730619| < 5e-9 ∧
      |expStarlikeConcavityRadius (9 / 5) - 0.08655177| < 5e-9 ∧
      |expConvexConcavityRadius (9 / 5) - 0.11184415| < 5e-9 ∧
      |expStarlikeConcavityRadius 2 - 0.10482958| < 5e-9 ∧
      |expConvexConcavityRadius 2 - 0.13460708| < 5e-9 :=
  ⟨abs_expStarlikeConcavityRadius_six_fifths_sub_lt,
    abs_expConvexConcavityRadius_six_fifths_sub_lt,
    abs_expStarlikeConcavityRadius_seven_fifths_sub_lt,
    abs_expConvexConcavityRadius_seven_fifths_sub_lt,
    abs_expStarlikeConcavityRadius_three_halves_sub_lt,
    abs_expConvexConcavityRadius_three_halves_sub_lt,
    abs_expStarlikeConcavityRadius_eight_fifths_sub_lt,
    abs_expConvexConcavityRadius_eight_fifths_sub_lt,
    abs_expStarlikeConcavityRadius_nine_fifths_sub_lt,
    abs_expConvexConcavityRadius_nine_fifths_sub_lt,
    abs_expStarlikeConcavityRadius_two_sub_lt,
    abs_expConvexConcavityRadius_two_sub_lt⟩

end CertifiedBounds

end Complex

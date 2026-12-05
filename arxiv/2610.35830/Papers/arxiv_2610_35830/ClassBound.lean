module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Zubrilina,
   "Improved lattice-packing bounds in small dimensions", arXiv:2610.35830 (v1),
   https://arxiv.org/abs/2610.35830. Original paper copyright (c) 2026 Nina Zubrilina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.CohnElkies.WelchBound
public import Papers.arxiv_2610_35830.Defs

/-!
# Modulo-`2` Coset Short-Vector Counting and the Modified Cohn–Elkies Linear Program

Complete formalization of Section 2 of Nina Zubrilina,
*Improved lattice-packing bounds in small dimensions* (`arXiv:2610.35830v1`):

- **Admissible dimension bound & Martinet's $\sqrt{2}$ bound**: any admissible `G : StepWeight n`
  forces $2 \le n$. In a lattice of minimum nonzero norm $\ge 1$, coset vectors $v \ne \pm w$
  satisfy $\|v \pm w\| \ge 2$ and $|\langle v, w \rangle| \le (\|v\|^2 + \|w\|^2 - 4) / 2$, so each
  nonzero modulo-$2$ class $C \in \Lambda / 2\Lambda$ has $N_C(\sqrt{2}) \le 1$.
- **Cross-coherence monotonicity & opposite-pair counting**: monotonicity of
  $F(x, y) = (x^2 + y^2 - 4) / (2 x y)$ on $(0, 2]$ combined with projective and relative Welch
  coherence bounds establishes $N_C(s) \le B(s)$ and $N_C(s) - 1 \le A(a, s)$ when $N_C(a) = 1$.
- **Uniform class budget & modified linear-programming bound**: summation by parts yields
  $\frac{1}{2} \sum_{v \in C} G(\|v\|) \le \kappa(G)$ on every nonzero class $C$; summing over the
  $2^n - 1$ nonzero classes with real-part Poisson summation proves the main density bounds and
  their specialization to `zeroStepWeight`.

## Main declarations

- **Admissible step-weight dimension bound (`StepWeight.IsAdmissible`)**:
  `StepWeight.IsAdmissible.two_le_dim`.
- **Coset inner-product inequality and Martinet's $\sqrt{2}$ bound (`Papers.arxiv_2610_35830`)**:
  `two_le_norm_add_of_mem_modTwoCoset`, `two_le_norm_sub_of_mem_modTwoCoset`,
  `abs_inner_le_of_mem_modTwoCoset`,
  `four_le_norm_sq_add_norm_sq_of_mem_modTwoCoset`,
  `eq_or_eq_neg_of_mem_modTwoCoset_of_norm_lt_sqrt_two`,
  `cosetPairCount_sqrt_two_le_one`, `cosetPairCount_le_one_of_le_sqrt_two`.
- **Cross-coherence monotonicity and unit-vector coset coherence
  (`Papers.arxiv_2610_35830`)**:
  `shortCoherence_self`, `shortCoherence_symm`,
  `shortCoherence_mono_left`, `shortCoherence_mono_right`,
  `abs_inner_unit_le_shortCoherence_of_mem_modTwoCoset`,
  `abs_inner_unit_le_cosetCoherence_of_mem_cosetShortSet`.
- **Opposite-pair count bounds $N_C(s) \le B(s)$ and $N_C(s) - 1 \le A(a, s)$
  (`Papers.arxiv_2610_35830`)**:
  `cosetPairCount_le_uncondPairBound`,
  `cosetPairCount_sub_one_le_condPairBound`,
  `cosetPairCount_le_uncondPairBound_of_isUnitMinNorm`,
  `cosetPairCount_sub_one_le_condPairBound_of_isUnitMinNorm`.
- **Uniform class budget bound and modified linear-programming density theorem
  (`Papers.arxiv_2610_35830`)**:
  `hasFiniteSupport_modTwoCoset_eval`, `summable_modTwoCoset_eval`,
  `half_tsum_modTwoCoset_eval_le_budget`,
  `half_tsum_modTwoCoset_eval_le_budget_of_isUnitMinNorm`,
  `tsum_ne_zero_le_two_mul_two_pow_sub_one_mul_budget`,
  `pointDensity_le_of_stepWeight_norm_ge_one`,
  `pointDensity_le_of_stepWeight`,
  `pointDensity_le_of_stepWeight_complexOrder`,
  `optimalLatticePackingDensity_le_of_stepWeight`,
  `pointDensity_le_cohnElkies_of_zeroStepWeight`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.35830v1`), Section 2:
- Dimension restriction $n \ge 2$: `StepWeight.IsAdmissible.two_le_dim`.
- `\label{eq:coset-inner-product}` and Martinet's $\sqrt{2}$ observation:
  `two_le_norm_add_of_mem_modTwoCoset`, `two_le_norm_sub_of_mem_modTwoCoset`,
  `abs_inner_le_of_mem_modTwoCoset`,
  `four_le_norm_sq_add_norm_sq_of_mem_modTwoCoset`,
  `eq_or_eq_neg_of_mem_modTwoCoset_of_norm_lt_sqrt_two`,
  `cosetPairCount_sqrt_two_le_one`, `cosetPairCount_le_one_of_le_sqrt_two`.
- Monotonicity of $F(x, y) = (x^2 + y^2 - 4) / (2 x y)$ and unit-vector coset coherence:
  `shortCoherence_self`, `shortCoherence_symm`,
  `shortCoherence_mono_left`, `shortCoherence_mono_right`,
  `abs_inner_unit_le_shortCoherence_of_mem_modTwoCoset`,
  `abs_inner_unit_le_cosetCoherence_of_mem_cosetShortSet`.
- `\label{eq:class-count-B}`: `cosetPairCount_le_uncondPairBound`,
  `cosetPairCount_le_uncondPairBound_of_isUnitMinNorm`.
- `\label{eq:class-count-A}`: `cosetPairCount_sub_one_le_condPairBound`,
  `cosetPairCount_sub_one_le_condPairBound_of_isUnitMinNorm`.
- Uniform class $G$-budget bound $\frac{1}{2} \sum_{v \in C} G(|v|) \le \kappa(G)$ and nonzero
  lattice sum bound: `hasFiniteSupport_modTwoCoset_eval`,
  `summable_modTwoCoset_eval`, `half_tsum_modTwoCoset_eval_le_budget`,
  `half_tsum_modTwoCoset_eval_le_budget_of_isUnitMinNorm`,
  `tsum_ne_zero_le_two_mul_two_pow_sub_one_mul_budget`.
- `\label{thm:main}` and `\label{eq:main}`: `pointDensity_le_of_stepWeight_norm_ge_one`,
  `pointDensity_le_of_stepWeight`,
  `pointDensity_le_of_stepWeight_complexOrder`,
  `optimalLatticePackingDensity_le_of_stepWeight`,
  `pointDensity_le_cohnElkies_of_zeroStepWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35830

open EuclideanGeometry MeasureTheory Module ZLattice
open scoped FourierTransform InnerProductSpace SchwartzMap

/-! ### 1. Dimension lower bound from `StepWeight.IsAdmissible` -/

namespace StepWeight.IsAdmissible

/-- Any dimension `n` admitting an admissible step weight `G : StepWeight n` satisfies `2 ≤ n`. -/
theorem two_le_dim {n : ℕ} {G : StepWeight n} (hG : G.IsAdmissible) : 2 ≤ n := by
  have hlt : Real.sqrt 2 < cosetRadiusLimit n :=
    (hG.partPt_J.symm.trans_lt (hG.partPt_strictMono hG.J_lt_M (Nat.lt_succ_self G.M))).trans
      ((G.partPt_of_lt (Nat.lt_succ_self G.M)).trans_lt hG.e_last_lt)
  by_contra! hn
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · rw [cosetRadiusLimit_def, Nat.cast_zero, Real.zero_rpow (by norm_num), sub_zero,
      div_one] at hlt
    exact lt_irrefl (Real.sqrt 2) (hlt.trans_le (min_le_right 2 (Real.sqrt 2)))
  · rw [cosetRadiusLimit_def, Nat.cast_one, Real.one_rpow, sub_self, div_zero,
      Real.sqrt_zero] at hlt
    linarith [min_le_right (2 : ℝ) 0, Real.sqrt_pos.mpr zero_lt_two]

end StepWeight.IsAdmissible

/-! ### 2. Coset short-vector inner-product bound and Martinet's $\sqrt{2}$ bound -/

section CosetInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every nonzero vector of `Λ` has norm at least `1` and `v, w` lie in the same modulo-$2$
coset of `Λ` with `v ≠ -w`, then `2 ≤ ‖v + w‖`. -/
theorem two_le_norm_add_of_mem_modTwoCoset {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} {v w : E}
    (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C) (hvw_neg : v ≠ -w) :
    2 ≤ ‖v + w‖ := by
  obtain ⟨u, huΛ, hadd⟩ := exists_add_eq_two_smul_of_mem_modTwoCoset hv hw
  have hu0 : u ≠ 0 := fun h0 ↦ hvw_neg (eq_neg_of_add_eq_zero_left (by rw [hadd, h0, smul_zero]))
  rw [hadd, norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith [hΛ u huΛ hu0]

/-- If every nonzero vector of `Λ` has norm at least `1` and `v, w` lie in the same modulo-$2$
coset of `Λ` with `v ≠ w`, then `2 ≤ ‖v - w‖`. -/
theorem two_le_norm_sub_of_mem_modTwoCoset {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} {v w : E}
    (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C) (hvw : v ≠ w) :
    2 ≤ ‖v - w‖ :=
  sub_eq_add_neg v w ▸
    two_le_norm_add_of_mem_modTwoCoset hΛ hv (neg_mem_modTwoCoset hw) (by rwa [neg_neg])

/-- **Coset inner-product inequality**: if every nonzero vector of `Λ` has norm at least `1` and
`v, w` belong to the same modulo-$2$ coset of `Λ` with `v ≠ w` and `v ≠ -w`, then
`|⟪v, w⟫_ℝ| ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / 2`. -/
theorem abs_inner_le_of_mem_modTwoCoset {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} {v w : E}
    (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C)
    (hvw : v ≠ w) (hvw_neg : v ≠ -w) :
    |⟪v, w⟫_ℝ| ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / 2 := by
  have hadd : 4 ≤ ‖v + w‖ ^ 2 := by nlinarith [two_le_norm_add_of_mem_modTwoCoset hΛ hv hw hvw_neg]
  have hsub : 4 ≤ ‖v - w‖ ^ 2 := by nlinarith [two_le_norm_sub_of_mem_modTwoCoset hΛ hv hw hvw]
  rw [norm_add_sq_real] at hadd
  rw [norm_sub_sq_real] at hsub
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If every nonzero vector of `Λ` has norm at least `1` and `v, w` belong to the same modulo-$2$
coset of `Λ` with `v ≠ w` and `v ≠ -w`, then `4 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2`. -/
theorem four_le_norm_sq_add_norm_sq_of_mem_modTwoCoset {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} {v w : E}
    (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C)
    (hvw : v ≠ w) (hvw_neg : v ≠ -w) :
    4 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  linarith [abs_inner_le_of_mem_modTwoCoset hΛ hv hw hvw hvw_neg, abs_nonneg ⟪v, w⟫_ℝ]

/-- If every nonzero vector of `Λ` has norm at least `1`, any two vectors `v, w` in the same
modulo-$2$ coset of `Λ` satisfying `‖v‖ < √2` and `‖w‖ < √2` satisfy `v = w` or `v = -w`. -/
theorem eq_or_eq_neg_of_mem_modTwoCoset_of_norm_lt_sqrt_two {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} {v w : E}
    (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C)
    (hv_lt : ‖v‖ < Real.sqrt 2) (hw_lt : ‖w‖ < Real.sqrt 2) :
    v = w ∨ v = -w := by
  by_contra! h
  have hv2 := Real.sq_sqrt zero_le_two ▸
    (sq_lt_sq₀ (norm_nonneg v) (Real.sqrt_nonneg 2) |>.mpr hv_lt)
  have hw2 := Real.sq_sqrt zero_le_two ▸
    (sq_lt_sq₀ (norm_nonneg w) (Real.sqrt_nonneg 2) |>.mpr hw_lt)
  linarith [four_le_norm_sq_add_norm_sq_of_mem_modTwoCoset hΛ hv hw h.1 h.2]

private lemma cosetPairCount_le_one_of_subset_pair [FiniteDimensional ℝ E] {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] {C : ModTwoClass Λ} (hC : C ≠ 0) {t : ℝ} (v : E)
    (hsub : cosetShortSet Λ C t ⊆ ({v, -v} : Set E)) :
    cosetPairCount Λ C t ≤ 1 := by
  have hle : (cosetShortSet Λ C t).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le v {-v}).trans (by simp))
  have h2 := two_mul_cosetPairCount hC t
  omega

/-- **Martinet's modulo-$2$ short-pair bound**: if every nonzero vector of a discrete
$\mathbb{Z}$-submodule `Λ` has norm at least `1`, then every nonzero modulo-$2$ class `C` contains
at most one opposite pair of norm strictly less than $\sqrt{2}$ (`cosetPairCount Λ C √2 ≤ 1`). -/
theorem cosetPairCount_sqrt_two_le_one [FiniteDimensional ℝ E] {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0) :
    cosetPairCount Λ C (Real.sqrt 2) ≤ 1 := by
  rcases (cosetShortSet Λ C (Real.sqrt 2)).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
  · exact cosetPairCount_le_one_of_subset_pair hC 0 (hemp ▸ Set.empty_subset _)
  · refine cosetPairCount_le_one_of_subset_pair hC v fun w hw ↦ ?_
    rw [mem_cosetShortSet] at hv hw
    rcases eq_or_eq_neg_of_mem_modTwoCoset_of_norm_lt_sqrt_two hΛ hw.1 hv.1 hw.2 hv.2 with
      hwv | hwnv
    · rw [hwv]
      exact Set.mem_insert v {-v}
    · rw [hwnv]
      exact Set.mem_insert_of_mem v (Set.mem_singleton (-v))

/-- For any nonzero modulo-$2$ class `C` of a discrete $\mathbb{Z}$-submodule `Λ` with minimal
nonzero norm $\ge 1$, `cosetPairCount Λ C a ≤ 1` whenever `a ≤ √2`. -/
theorem cosetPairCount_le_one_of_le_sqrt_two [FiniteDimensional ℝ E] {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0)
    {a : ℝ} (ha : a ≤ Real.sqrt 2) :
    cosetPairCount Λ C a ≤ 1 :=
  (cosetPairCount_mono ha).trans (cosetPairCount_sqrt_two_le_one hΛ hC)

end CosetInnerProduct

/-! ### 3. Monotonicity of `shortCoherence` and unit-vector coset coherence -/

/-- On the diagonal $s \ne 0$, the cross-coherence $F(s, s) = (s^2 + s^2 - 4) / (2 s^2)$ coincides
with `cosetCoherence s = 1 - 2 / s^2`. -/
theorem shortCoherence_self {s : ℝ} (hs : s ≠ 0) :
    shortCoherence s s = cosetCoherence s := by
  rw [shortCoherence_def, cosetCoherence_def]
  field_simp
  ring

/-- Symmetry of $F(x, y) = (x^2 + y^2 - 4) / (2 x y)$ in its two arguments. -/
theorem shortCoherence_symm (x y : ℝ) :
    shortCoherence x y = shortCoherence y x := by
  rw [shortCoherence_def, shortCoherence_def]; ring

/-- Monotonicity of `shortCoherence x y` in `x > 0` when `0 < y ≤ 2`. -/
theorem shortCoherence_mono_left {x₁ x₂ y : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂)
    (hy₀ : 0 < y) (hy₂ : y ≤ 2) :
    shortCoherence x₁ y ≤ shortCoherence x₂ y := by
  have hx₂ : 0 < x₂ := hx₁.trans_le hx
  have hdiff : shortCoherence x₂ y - shortCoherence x₁ y =
      (x₂ - x₁) * (x₁ * x₂ + (4 - y ^ 2)) / (2 * x₁ * x₂ * y) := by
    rw [shortCoherence_def, shortCoherence_def]; field_simp; ring
  have hy_sq : y ^ 2 ≤ 4 := by nlinarith
  have hnum : 0 ≤ (x₂ - x₁) * (x₁ * x₂ + (4 - y ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (mul_pos hx₁ hx₂).le (by linarith))
  linarith [div_nonneg hnum (by positivity : (0 : ℝ) < 2 * x₁ * x₂ * y).le]

/-- Monotonicity of `shortCoherence x y` in `y > 0` when `0 < x ≤ 2`. -/
theorem shortCoherence_mono_right {x y₁ y₂ : ℝ} (hx₀ : 0 < x) (hx₂ : x ≤ 2)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    shortCoherence x y₁ ≤ shortCoherence x y₂ := by
  rw [shortCoherence_symm x y₁, shortCoherence_symm x y₂]
  exact shortCoherence_mono_left hy₁ hy hx₀ hx₂

section UnitCosetCoherence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For vectors `v, w` in a nonzero modulo-$2$ coset `C` of `Λ` with `v ≠ w` and `v ≠ -w`, the
normalized unit directions `‖v‖⁻¹ • v` and `‖w‖⁻¹ • w` have inner product bounded in absolute value
by `shortCoherence ‖v‖ ‖w‖`. -/
theorem abs_inner_unit_le_shortCoherence_of_mem_modTwoCoset {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0) {v w : E}
    (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C)
    (hvw : v ≠ w) (hvw_neg : v ≠ -w) :
    |⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫_ℝ| ≤ shortCoherence ‖v‖ ‖w‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (ne_zero_of_mem_modTwoCoset hC hv)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_mem_modTwoCoset hC hw)
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hv_pos), abs_of_pos (inv_pos.mpr hw_pos),
    shortCoherence_def]
  calc
    ‖v‖⁻¹ * (‖w‖⁻¹ * |⟪v, w⟫_ℝ|) = |⟪v, w⟫_ℝ| / (‖v‖ * ‖w‖) := by ring
    _ ≤ ((‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / 2) / (‖v‖ * ‖w‖) :=
        div_le_div_of_nonneg_right (abs_inner_le_of_mem_modTwoCoset hΛ hv hw hvw hvw_neg)
          (by positivity)
    _ = (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / (2 * ‖v‖ * ‖w‖) := by ring

/-- For vectors `v, w ∈ cosetShortSet Λ C s` in a nonzero modulo-$2$ coset `C` with `s ≤ 2`,
`v ≠ w`, and `v ≠ -w`, the normalized unit directions satisfy
`|⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫_ℝ| ≤ cosetCoherence s`. -/
theorem abs_inner_unit_le_cosetCoherence_of_mem_cosetShortSet {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0) {s : ℝ} (hs : s ≤ 2)
    {v w : E} (hv : v ∈ cosetShortSet Λ C s) (hw : w ∈ cosetShortSet Λ C s)
    (hvw : v ≠ w) (hvw_neg : v ≠ -w) :
    |⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫_ℝ| ≤ cosetCoherence s := by
  rw [mem_cosetShortSet] at hv hw
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (ne_zero_of_mem_modTwoCoset hC hv.1)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_mem_modTwoCoset hC hw.1)
  have hs_pos : 0 < s := hv_pos.trans hv.2
  exact (abs_inner_unit_le_shortCoherence_of_mem_modTwoCoset hΛ hC hv.1 hw.1 hvw hvw_neg).trans
    ((shortCoherence_mono_left hv_pos hv.2.le hw_pos (hw.2.le.trans hs)).trans
      ((shortCoherence_mono_right hs_pos hs hw_pos hw.2.le).trans_eq
        (shortCoherence_self hs_pos.ne')))

end UnitCosetCoherence

/-! ### 4. Opposite-pair count bounds $N_C(s) \le B(s)$ and $N_C(s) - 1 \le A(a, s)$ -/

section PairCountBounds

private lemma neg_mem_erase_pair {E : Type*} [AddCommGroup E] [DecidableEq E] {S : Finset E}
    (hneg : ∀ x ∈ S, -x ∈ S) (x : E) {z : E} (hz : z ∈ (S.erase x).erase (-x)) :
    -z ∈ (S.erase x).erase (-x) := by
  have hz_ne_nx : z ≠ -x := (Finset.mem_erase.mp hz).1
  have hz_er : z ∈ S.erase x := (Finset.mem_erase.mp hz).2
  have hz_ne_x : z ≠ x := (Finset.mem_erase.mp hz_er).1
  have hz_S : z ∈ S := (Finset.mem_erase.mp hz_er).2
  refine Finset.mem_erase.mpr ⟨fun hnz ↦ hz_ne_x (neg_inj.mp hnz),
    Finset.mem_erase.mpr ⟨fun hnz ↦ hz_ne_nx (by rw [← neg_neg z, hnz]), hneg z hz_S⟩⟩

private lemma exists_half_transversal {E : Type*} [AddCommGroup E] (S : Finset E)
    (hneg : ∀ x ∈ S, -x ∈ S) (hfix : ∀ x ∈ S, -x ≠ x) :
    ∃ R ⊆ S, (∀ x ∈ R, -x ∉ R) ∧ (∀ x ∈ S, x ∈ R ∨ -x ∈ R) ∧ S.card = 2 * R.card ∧
      ∀ φ : E → ℝ, (∀ x ∈ S, φ (-x) = φ x) → ∑ x ∈ S, φ x = 2 * ∑ x ∈ R, φ x := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
    · exact ⟨∅, Finset.Subset.refl _, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [← hn], fun _ _ ↦ by simp⟩
    · have hnxS : -x ∈ S := hneg x hxS
      have hnx_ne : -x ≠ x := hfix x hxS
      let S' : Finset E := (S.erase x).erase (-x)
      have hnx_er : -x ∈ S.erase x := Finset.mem_erase.mpr ⟨hnx_ne, hnxS⟩
      have hcard_er : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hxS
      have hcard_S' : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hnx_er
      have hsub_S' : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨R', hR'S', hnopp', hcov', hcard', hsum'⟩ :=
        ih S'.card (by omega) S' (fun _ hz ↦ neg_mem_erase_pair hneg x hz)
          (fun z hz ↦ hfix z (hsub_S' hz)) rfl
      have hx_notMem_R' : x ∉ R' := fun hxR' ↦
        (Finset.mem_erase.mp (Finset.erase_subset _ _ (hR'S' hxR'))).1 rfl
      have hnx_notMem_R' : -x ∉ R' := fun hnxR' ↦ Finset.notMem_erase (-x) _ (hR'S' hnxR')
      refine ⟨insert x R', Finset.insert_subset_iff.mpr ⟨hxS, hR'S'.trans hsub_S'⟩,
        ?_, ?_, ?_, ?_⟩
      · intro z hz hnz
        rcases Finset.mem_insert.mp hz with rfl | hzR'
        · rcases Finset.mem_insert.mp hnz with heq | hnxR'
          · exact hnx_ne heq
          · exact hnx_notMem_R' hnxR'
        · rcases Finset.mem_insert.mp hnz with heq | hnzR'
          · exact hnx_notMem_R' (by rwa [← heq, neg_neg])
          · exact hnopp' z hzR' hnzR'
      · intro z hzS
        by_cases hzx : z = x
        · rw [hzx]
          exact Or.inl (Finset.mem_insert_self x R')
        · by_cases hznx : z = -x
          · rw [hznx, neg_neg]
            exact Or.inr (Finset.mem_insert_self x R')
          · rcases hcov' z (Finset.mem_erase.mpr ⟨hznx, Finset.mem_erase.mpr ⟨hzx, hzS⟩⟩) with
              hzR' | hnzR'
            · exact Or.inl (Finset.mem_insert_of_mem hzR')
            · exact Or.inr (Finset.mem_insert_of_mem hnzR')
      · rw [Finset.card_insert_of_notMem hx_notMem_R']
        omega
      · intro φ hφ
        rw [← Finset.add_sum_erase S φ hxS, ← Finset.add_sum_erase (S.erase x) φ hnx_er,
          hφ x hxS, hsum' φ fun z hz ↦ hφ z (hsub_S' hz), Finset.sum_insert hx_notMem_R']
        ring

private lemma neg_ne_self_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : -v ≠ v := by
  intro heq
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rw 1 [← heq]
    exact neg_add_cancel v
  rcases smul_eq_zero.mp h2 with h20 | hv0
  · norm_num at h20
  · exact hv hv0

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unconditional modulo-$2$ coset pair bound** ($N_C(s) \le B(s)$): in a finite-dimensional real
inner product space `E` of dimension $d \ge 2$, for any discrete $\mathbb{Z}$-submodule `Λ` of
minimum nonzero norm $\ge 1$, nonzero class `C : ModTwoClass Λ`, and
$\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(d)$, one has
`(cosetPairCount Λ C s : ℤ) ≤ uncondPairBound (Module.finrank ℝ E) s`. -/
theorem cosetPairCount_le_uncondPairBound (hd : 2 ≤ Module.finrank ℝ E)
    {Λ : Submodule ℤ E} [DiscreteTopology Λ] (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖)
    {C : ModTwoClass Λ} (hC : C ≠ 0) {s : ℝ} (hs_lo : Real.sqrt 2 ≤ s)
    (hs_hi : s < cosetRadiusLimit (Module.finrank ℝ E)) :
    (cosetPairCount Λ C s : ℤ) ≤ uncondPairBound (Module.finrank ℝ E) s := by
  classical
  let hfin := finite_cosetShortSet Λ C s
  let S : Finset E := hfin.toFinset
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx ↦
    hfin.mem_toFinset.mpr (neg_mem_cosetShortSet (hfin.mem_toFinset.mp hx))
  have hfix : ∀ x ∈ S, -x ≠ x := fun x hx ↦
    neg_ne_self_of_ne_zero (ne_zero_of_mem_modTwoCoset hC (hfin.mem_toFinset.mp hx).1)
  obtain ⟨R, hRS, hnopp, -, hcard_S, -⟩ := exists_half_transversal S hneg hfix
  have h2N : 2 * cosetPairCount Λ C s = S.card := by
    rw [two_mul_cosetPairCount hC s, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hR_card : Fintype.card R = cosetPairCount Λ C s := by rw [Fintype.card_coe]; omega
  have hs_le_two : s ≤ 2 :=
    hs_hi.le.trans (cosetRadiusLimit_le_two (Module.finrank ℝ E))
  let u : R → E := fun v ↦ ‖(v : E)‖⁻¹ • (v : E)
  have hu : ∀ v : R, ‖u v‖ = 1 := fun v ↦
    norm_inv_smul_eq_one (ne_zero_of_mem_modTwoCoset hC (hfin.mem_toFinset.mp (hRS v.2)).1)
  have hpair : ∀ v₁ v₂ : R, v₁ ≠ v₂ →
      |⟪u v₁, u v₂⟫_ℝ| ≤ cosetCoherence s := fun v₁ v₂ hne ↦
    abs_inner_unit_le_cosetCoherence_of_mem_cosetShortSet hΛ hC hs_le_two
      (hfin.mem_toFinset.mp (hRS v₁.2)) (hfin.mem_toFinset.mp (hRS v₂.2))
      (Subtype.coe_ne_coe.mpr hne) (fun heq ↦ hnopp (v₂ : E) v₂.2 (heq ▸ v₁.2))
  have hwelch := InnerProductGeometry.card_le_floor_of_abs_inner_le u hu
    (cosetCoherence_nonneg hs_lo) hpair
    (mul_cosetCoherence_sq_lt_one hd hs_lo hs_hi)
  rwa [hR_card, ← uncondPairBound_def] at hwelch

/-- **Conditional modulo-$2$ coset pair bound** ($N_C(s) - 1 \le A(a, s)$): in a finite-dimensional
real inner product space `E` of dimension $d \ge 2$, if a nonzero class `C : ModTwoClass Λ` of a
discrete $\mathbb{Z}$-submodule `Λ` of minimum nonzero norm $\ge 1$ satisfies
`cosetPairCount Λ C a = 1` for some $1 \le a \le \sqrt{2}$, then for every
$\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(d)$ one has
`(cosetPairCount Λ C s : ℤ) - 1 ≤ condPairBound (Module.finrank ℝ E) a s`. -/
theorem cosetPairCount_sub_one_le_condPairBound (hd : 2 ≤ Module.finrank ℝ E)
    {Λ : Submodule ℤ E} [DiscreteTopology Λ] (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖)
    {C : ModTwoClass Λ} (hC : C ≠ 0) {a s : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hs1 : Real.sqrt 2 ≤ s)
    (hs2 : s < cosetRadiusLimit (Module.finrank ℝ E))
    (hNC : cosetPairCount Λ C a = 1) :
    (cosetPairCount Λ C s : ℤ) - 1 ≤ condPairBound (Module.finrank ℝ E) a s := by
  classical
  set d := Module.finrank ℝ E
  have huncond : (cosetPairCount Λ C s : ℤ) - 1 ≤ uncondPairBound d s - 1 :=
    sub_le_sub_right (cosetPairCount_le_uncondPairBound hd hΛ hC hs1 hs2) 1
  have hncard_a : (cosetShortSet Λ C a).ncard = 2 := by
    have h2 := two_mul_cosetPairCount hC a
    omega
  obtain ⟨v₀, hv₀_mem_a⟩ : (cosetShortSet Λ C a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨hv₀_coset, hv₀_lt⟩ := mem_cosetShortSet.mp hv₀_mem_a
  by_cases h4 : a ^ 2 + s ^ 2 ≤ 4
  · rw [condPairBound_of_le_four d h4]
    have hle1 : cosetPairCount Λ C s ≤ 1 := by
      refine cosetPairCount_le_one_of_subset_pair hC v₀ fun w hw ↦ ?_
      obtain ⟨hw_coset, hw_lt⟩ := mem_cosetShortSet.mp hw
      by_contra hw_not
      have hw_ne : w ≠ v₀ := fun h ↦ hw_not (Set.mem_insert_iff.mpr (Or.inl h))
      have hw_ne_neg : w ≠ -v₀ := fun h ↦
        hw_not (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
      have hsum4 := four_le_norm_sq_add_norm_sq_of_mem_modTwoCoset hΛ hw_coset hv₀_coset
        hw_ne hw_ne_neg
      have hv₀_sq : ‖v₀‖ ^ 2 < a ^ 2 :=
        sq_lt_sq₀ (norm_nonneg v₀) (by linarith) |>.mpr hv₀_lt
      have hw_sq : ‖w‖ ^ 2 < s ^ 2 :=
        sq_lt_sq₀ (norm_nonneg w) ((zero_le_one.trans ha1).trans (ha2.trans hs1)) |>.mpr hw_lt
      linarith
    omega
  · push Not at h4
    by_cases hproj : ((d - 1 : ℕ) : ℝ) * projCoherence a s ^ 2 < 1
    · rw [condPairBound_of_gt_four_of_lt_one d h4 hproj]
      refine le_min huncond ?_
      have ha_le_s : a ≤ s := ha2.trans hs1
      have hs_lt_two : s < 2 :=
        hs2.trans_le (cosetRadiusLimit_le_two d)
      let hfin := finite_cosetShortSet Λ C s
      let S : Finset E := hfin.toFinset
      have hneg_S : ∀ z ∈ S, -z ∈ S := fun z hz ↦
        hfin.mem_toFinset.mpr (neg_mem_cosetShortSet (hfin.mem_toFinset.mp hz))
      have hv₀_S : v₀ ∈ S := hfin.mem_toFinset.mpr (cosetShortSet_mono ha_le_s hv₀_mem_a)
      have hnv₀_S : -v₀ ∈ S := hneg_S v₀ hv₀_S
      have hv₀_ne0 : v₀ ≠ 0 := ne_zero_of_mem_modTwoCoset hC hv₀_coset
      have hnv₀_ne : -v₀ ≠ v₀ := neg_ne_self_of_ne_zero hv₀_ne0
      let S' : Finset E := (S.erase v₀).erase (-v₀)
      have hcard_er : (S.erase v₀).card + 1 = S.card := Finset.card_erase_add_one hv₀_S
      have hcard_S' : S'.card + 1 = (S.erase v₀).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hnv₀_ne, hnv₀_S⟩)
      have hsub_S' : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hfix_S' : ∀ z ∈ S', -z ≠ z := fun z hz ↦
        neg_ne_self_of_ne_zero
          (ne_zero_of_mem_modTwoCoset hC (mem_cosetShortSet.mp (hfin.mem_toFinset.mp
            (hsub_S' hz))).1)
      obtain ⟨R', hR'S', hnopp', -, hcard_R', -⟩ :=
        exists_half_transversal S' (fun _ hz ↦ neg_mem_erase_pair hneg_S v₀ hz) hfix_S'
      have h2N : 2 * cosetPairCount Λ C s = S.card := by
        rw [two_mul_cosetPairCount hC s, ← hfin.coe_toFinset, Set.ncard_coe_finset]
      have hR'_card : (Fintype.card R' : ℤ) = (cosetPairCount Λ C s : ℤ) - 1 := by
        rw [Fintype.card_coe]; omega
      let u : E := ‖v₀‖⁻¹ • v₀
      have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hv₀_ne0
      let v : R' → E := fun w ↦ ‖(w : E)‖⁻¹ • (w : E)
      have hv : ∀ w : R', ‖v w‖ = 1 := fun w ↦
        norm_inv_smul_eq_one (ne_zero_of_mem_modTwoCoset hC
          (mem_cosetShortSet.mp (hfin.mem_toFinset.mp (hsub_S' (hR'S' w.2)))).1)
      obtain ⟨hc₀_pos, hc₀_lt⟩ :=
        shortCoherence_pos_and_lt_one ha1 ha2 hs1 hs_lt_two h4
      have hpair : ∀ w₁ w₂ : R', w₁ ≠ w₂ →
          |⟪v w₁, v w₂⟫_ℝ| ≤ cosetCoherence s := fun w₁ w₂ hne ↦
        abs_inner_unit_le_cosetCoherence_of_mem_cosetShortSet hΛ hC hs_lt_two.le
          (hfin.mem_toFinset.mp (hsub_S' (hR'S' w₁.2)))
          (hfin.mem_toFinset.mp (hsub_S' (hR'S' w₂.2)))
          (Subtype.coe_ne_coe.mpr hne) (fun heq ↦ hnopp' (w₂ : E) w₂.2 (heq ▸ w₁.2))
      have hanchor : ∀ w : R', |⟪v w, u⟫_ℝ| ≤ shortCoherence a s := by
        intro w
        have hwS' : (w : E) ∈ S' := hR'S' w.2
        have hw_ne_nv₀ : (w : E) ≠ -v₀ := (Finset.mem_erase.mp hwS').1
        have hw_ne_v₀ : (w : E) ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwS').2).1
        obtain ⟨hw_coset, hw_lt⟩ := mem_cosetShortSet.mp (hfin.mem_toFinset.mp (hsub_S' hwS'))
        have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne0
        have hw_pos : 0 < ‖(w : E)‖ := norm_pos_iff.mpr (ne_zero_of_mem_modTwoCoset hC hw_coset)
        rw [real_inner_comm]
        exact (abs_inner_unit_le_shortCoherence_of_mem_modTwoCoset hΛ hC hv₀_coset hw_coset
          hw_ne_v₀.symm (fun heq ↦ hw_ne_nv₀ (neg_eq_iff_eq_neg.mp heq.symm))).trans
          ((shortCoherence_mono_left hv₀_pos hv₀_lt.le hw_pos
            (hw_lt.le.trans hs_lt_two.le)).trans
            (shortCoherence_mono_right (zero_lt_one.trans_le ha1)
              (ha_le_s.trans hs_lt_two.le) hw_pos hw_lt.le))
      have hproj_eq := (projCoherence_def a s).symm
      have hrel := InnerProductGeometry.card_le_floor_of_abs_inner_le_of_unit_anchor hd hu v hv
        (cosetCoherence_nonneg hs1) hc₀_pos.le hc₀_lt hpair hanchor
        (by rwa [hproj_eq])
      rwa [hR'_card, hproj_eq] at hrel
    · rw [condPairBound_of_gt_four_of_ge_one d h4 (not_lt.mp hproj)]
      exact huncond

end PairCountBounds

/-- Specialization of `cosetPairCount_le_uncondPairBound` ($N_C(s) \le B(s)$) to lattices
in `EuclideanSpace ℝ (Fin n)` satisfying `IsUnitMinNorm`. -/
theorem cosetPairCount_le_uncondPairBound_of_isUnitMinNorm {n : ℕ} (hn : 2 ≤ n)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ) {C : ModTwoClass Λ} (hC : C ≠ 0)
    {s : ℝ} (hs_lo : Real.sqrt 2 ≤ s) (hs_hi : s < cosetRadiusLimit n) :
    (cosetPairCount Λ C s : ℤ) ≤ uncondPairBound n s := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simpa only [hdim] using
    cosetPairCount_le_uncondPairBound (hdim.symm ▸ hn)
      (fun v hv hv0 ↦ hΛ.norm_ge_one hv hv0) hC hs_lo (hdim.symm ▸ hs_hi)

/-- Specialization of `cosetPairCount_sub_one_le_condPairBound`
($N_C(s) - 1 \le A(a, s)$) to lattices in `EuclideanSpace ℝ (Fin n)` satisfying
`IsUnitMinNorm`. -/
theorem cosetPairCount_sub_one_le_condPairBound_of_isUnitMinNorm {n : ℕ} (hn : 2 ≤ n)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ) {C : ModTwoClass Λ} (hC : C ≠ 0)
    {a s : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hs1 : Real.sqrt 2 ≤ s) (hs2 : s < cosetRadiusLimit n)
    (hNC : cosetPairCount Λ C a = 1) :
    (cosetPairCount Λ C s : ℤ) - 1 ≤ condPairBound n a s := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simpa only [hdim] using
    cosetPairCount_sub_one_le_condPairBound (hdim.symm ▸ hn)
      (fun v hv hv0 ↦ hΛ.norm_ge_one (v := v) hv hv0) hC ha1 ha2 hs1 (hdim.symm ▸ hs2) hNC

/-! ### 5. Uniform class $G$-budget bound and modified linear-programming density theorem -/

section ClassBudgetAndMainTheorem

private lemma sum_Ico_mul_sub_eq (J m : ℕ) (hm : J ≤ m) (g f : ℕ → ℝ) :
    ∑ b ∈ Finset.Ico J m, g b * (f (b + 1) - f b) =
      (∑ b ∈ Finset.Ico J m, (g b - g (b + 1)) * (f (b + 1) - f J)) +
        g m * (f m - f J) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma exists_jump_index_of_zero_one {J : ℕ} {N : ℕ → ℕ}
    (hmono : ∀ a b, a ≤ b → b ≤ J → N a ≤ N b) (h0 : N 0 = 0) (hJ : N J = 1) :
    ∃ j < J, N (j + 1) = 1 ∧
      ∀ g : ℕ → ℝ, ∑ b ∈ Finset.range J, g b * ((N (b + 1) : ℝ) - (N b : ℝ)) = g j := by
  induction J with
  | zero => omega
  | succ m ih =>
    have hm_le : N m ≤ 1 := hJ ▸ hmono m (m + 1) (Nat.le_succ m) le_rfl
    rcases (by omega : N m = 0 ∨ N m = 1) with hm0 | hm1
    · have hall0 : ∀ k ≤ m, N k = 0 := fun k hk ↦ by
        have := hmono k m hk (Nat.le_succ m); omega
      refine ⟨m, Nat.lt_succ_self m, hJ, fun g ↦ ?_⟩
      rw [Finset.sum_range_succ]
      have hpre : ∑ b ∈ Finset.range m, g b * ((N (b + 1) : ℝ) - (N b : ℝ)) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have hb_lt : b < m := Finset.mem_range.mp hb
          rw [hall0 (b + 1) hb_lt, hall0 b hb_lt.le, sub_self, mul_zero]
      rw [hpre, zero_add, hJ, hm0, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
    · obtain ⟨j, hj_lt, hj1, hsum⟩ :=
        ih (fun a b hab hb ↦ hmono a b hab (Nat.le_succ_of_le hb)) hm1
      refine ⟨j, Nat.lt_succ_of_lt hj_lt, hj1, fun g ↦ ?_⟩
      rw [Finset.sum_range_succ, hsum g, hJ, hm1, sub_self, mul_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any discrete $\mathbb{Z}$-submodule `Λ` of `E`, modulo-$2$ class `C`, and admissible step
weight `G : StepWeight d`, the coset evaluation `v ↦ G.eval ‖(v : E)‖` on
`modTwoCoset Λ C` has finite support. -/
theorem hasFiniteSupport_modTwoCoset_eval (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (C : ModTwoClass Λ) {d : ℕ} {G : StepWeight d} (hG : G.IsAdmissible) :
    Function.HasFiniteSupport (fun v : modTwoCoset Λ C ↦ G.eval ‖(v : E)‖) := by
  refine ((finite_cosetShortSet Λ C (G.e (Fin.last G.M))).preimage
    Subtype.val_injective.injOn).subset fun v hv ↦ ?_
  rw [Function.mem_support] at hv
  rw [Set.mem_preimage, mem_cosetShortSet]
  exact ⟨v.2, lt_of_not_ge fun hge ↦ hv (G.eval_of_ge_last_pt hG.strictMono_e hge)⟩

/-- Summability of `v ↦ G.eval ‖(v : E)‖` over any modulo-$2$ coset `modTwoCoset Λ C` of a discrete
$\mathbb{Z}$-submodule `Λ` when `G` is admissible. -/
theorem summable_modTwoCoset_eval (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (C : ModTwoClass Λ) {d : ℕ} {G : StepWeight d} (hG : G.IsAdmissible) :
    Summable (fun v : modTwoCoset Λ C ↦ G.eval ‖(v : E)‖) := by
  let hfin : (Function.support (fun v : modTwoCoset Λ C ↦ G.eval ‖(v : E)‖)).Finite :=
    hasFiniteSupport_modTwoCoset_eval Λ C hG
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun v hv ↦ ?_
  rw [hfin.mem_toFinset, Function.mem_support, not_not] at hv
  exact hv

private theorem half_tsum_modTwoCoset_eval_eq_sum_intervals {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] {C : ModTwoClass Λ} (hC : C ≠ 0) {d : ℕ}
    {G : StepWeight d} (hG : G.IsAdmissible) :
    (1 / 2 : ℝ) * (∑' v : modTwoCoset Λ C, G.eval ‖(v : E)‖) =
      ∑ b ∈ Finset.range G.M,
        G.heightExt b *
          ((cosetPairCount Λ C (G.partPt (b + 1)) : ℝ) -
            (cosetPairCount Λ C (G.partPt b) : ℝ)) := by
  classical
  let hfin : ∀ k : ℕ, (cosetShortSet Λ C (G.partPt k)).Finite :=
    fun k ↦ finite_cosetShortSet Λ C (G.partPt k)
  let F : ℕ → Finset E := fun k ↦ (hfin k).toFinset
  have hFM_eq : G.partPt G.M = G.e (Fin.last G.M) := G.partPt_of_lt (Nat.lt_succ_self G.M)
  let hfinsupp : (Function.support (fun v : modTwoCoset Λ C ↦ G.eval ‖(v : E)‖)).Finite :=
    hasFiniteSupport_modTwoCoset_eval Λ C hG
  have htsum_eq : (∑' v : modTwoCoset Λ C, G.eval ‖(v : E)‖) = ∑ x ∈ F G.M, G.eval ‖x‖ := by
    rw [tsum_eq_sum (s := hfinsupp.toFinset) fun v hv ↦ by
      rw [hfinsupp.mem_toFinset, Function.mem_support, not_not] at hv; exact hv]
    have hmap : ∑ b ∈ hfinsupp.toFinset, G.eval ‖(b : E)‖ =
        ∑ x ∈ hfinsupp.toFinset.map (Function.Embedding.subtype _), G.eval ‖x‖ := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hxF hx_not ↦ ?_)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      have hne : G.eval ‖(v : E)‖ ≠ 0 := Function.mem_support.mp (hfinsupp.mem_toFinset.mp hv)
      have hlt : ‖(v : E)‖ < G.e (Fin.last G.M) :=
        lt_of_not_ge fun hge ↦ hne (G.eval_of_ge_last_pt hG.strictMono_e hge)
      exact (hfin G.M).mem_toFinset.mpr (mem_cosetShortSet.mpr ⟨v.2, hFM_eq.symm ▸ hlt⟩)
    · by_contra hne
      have hxC : x ∈ modTwoCoset Λ C := (mem_cosetShortSet.mp ((hfin G.M).mem_toFinset.mp hxF)).1
      have hv_supp : (⟨x, hxC⟩ : modTwoCoset Λ C) ∈ hfinsupp.toFinset :=
        hfinsupp.mem_toFinset.mpr (Function.mem_support.mpr hne)
      exact hx_not (Finset.mem_map.mpr ⟨⟨x, hxC⟩, hv_supp, rfl⟩)
  have hsum_swap : ∑ x ∈ F G.M, G.eval ‖x‖ =
      ∑ b : Fin G.M, G.g b * (((F (b.1 + 1) \ F b.1).card : ℝ)) := by
    simp_rw [StepWeight.eval_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfilter : (F G.M).filter (fun x ↦ G.e b.castSucc ≤ ‖x‖ ∧ ‖x‖ < G.e b.succ) =
        F (b.1 + 1) \ F b.1 := by
      ext x
      have heb0 : G.e b.castSucc = G.partPt b.1 :=
        (G.partPt_of_lt (Nat.lt_succ_of_lt b.2)).symm
      have heb1 : G.e b.succ = G.partPt (b.1 + 1) :=
        (G.partPt_of_lt (Nat.succ_lt_succ b.2)).symm
      rw [Finset.mem_filter, Finset.mem_sdiff, (hfin G.M).mem_toFinset,
        (hfin (b.1 + 1)).mem_toFinset, (hfin b.1).mem_toFinset, mem_cosetShortSet,
        mem_cosetShortSet, mem_cosetShortSet, heb0, heb1]
      constructor
      · rintro ⟨⟨hxC, -⟩, hlo, hhi⟩
        exact ⟨⟨hxC, hhi⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hlo hlt⟩
      · rintro ⟨⟨hxC, hhi⟩, hnot⟩
        exact ⟨⟨hxC, hhi.trans_le (hG.partPt_mono (Nat.succ_le_of_lt b.2) (Nat.lt_succ_self G.M))⟩,
          le_of_not_gt fun hlt ↦ hnot ⟨hxC, hlt⟩, hhi⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [htsum_eq, hsum_swap, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub_F : F b.1 ⊆ F (b.1 + 1) := fun x hx ↦
    (hfin (b.1 + 1)).mem_toFinset.mpr (cosetShortSet_mono
      (hG.partPt_mono (Nat.le_succ b.1) (Nat.succ_lt_succ b.2)) ((hfin b.1).mem_toFinset.mp hx))
  have hcard_F : ∀ k : ℕ, (F k).card = 2 * cosetPairCount Λ C (G.partPt k) := fun k ↦ by
    rw [two_mul_cosetPairCount hC (G.partPt k), ← (hfin k).coe_toFinset, Set.ncard_coe_finset]
  rw [Finset.card_sdiff_of_subset hsub_F, Nat.cast_sub (Finset.card_le_card hsub_F),
    hcard_F (b.1 + 1), hcard_F b.1, G.heightExt_of_lt b.2]
  push_cast
  ring

private theorem half_tsum_modTwoCoset_eval_le_budget_of_finrank_eq {d : ℕ}
    (hd_eq : Module.finrank ℝ E = d) {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0)
    {G : StepWeight d} (hG : G.IsAdmissible) :
    (1 / 2 : ℝ) * (∑' v : modTwoCoset Λ C, G.eval ‖(v : E)‖) ≤ G.budget := by
  have hd2 : 2 ≤ Module.finrank ℝ E := hd_eq.symm ▸ hG.two_le_dim
  rw [half_tsum_modTwoCoset_eval_eq_sum_intervals hC hG]
  let N : ℕ → ℕ := fun k ↦ cosetPairCount Λ C (G.partPt k)
  have hsplit : ∑ b ∈ Finset.range G.M, G.heightExt b * ((N (b + 1) : ℝ) - (N b : ℝ)) =
      (∑ b ∈ Finset.range G.J, G.heightExt b * ((N (b + 1) : ℝ) - (N b : ℝ))) +
        ∑ b ∈ Finset.Ico G.J G.M, G.heightExt b * ((N (b + 1) : ℝ) - (N b : ℝ)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le G.J) hG.J_lt_M.le]
  have hsbp : ∑ b ∈ Finset.Ico G.J G.M, G.heightExt b * ((N (b + 1) : ℝ) - (N b : ℝ)) =
      ∑ b ∈ Finset.Ico G.J G.M,
        (G.heightExt b - G.heightExt (b + 1)) * ((N (b + 1) : ℝ) - (N G.J : ℝ)) := by
    rw [sum_Ico_mul_sub_eq G.J G.M hG.J_lt_M.le G.heightExt (fun k ↦ (N k : ℝ)),
      G.heightExt_of_ge le_rfl, zero_mul, add_zero]
  rw [hsplit, hsbp]
  have hNJ_le : N G.J ≤ 1 := by
    dsimp only [N]; rw [hG.partPt_J]; exact cosetPairCount_sqrt_two_le_one hΛ hC
  have hmono : ∀ a b, a ≤ b → b ≤ G.J → N a ≤ N b := fun a b hab hb ↦
    cosetPairCount_mono (hG.partPt_mono hab (Nat.lt_succ_of_lt (hb.trans_lt hG.J_lt_M)))
  rcases (by omega : N G.J = 0 ∨ N G.J = 1) with hNJ0 | hNJ1
  · have hpre0 : ∑ b ∈ Finset.range G.J, G.heightExt b * ((N (b + 1) : ℝ) - (N b : ℝ)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hbJ : b + 1 ≤ G.J := Finset.mem_range.mp hb
        have h1 := hmono (b + 1) G.J hbJ le_rfl
        have h0 := hmono b (b + 1) (Nat.le_succ b) hbJ
        have hb1_0 : N (b + 1) = 0 := by omega
        have hb0_0 : N b = 0 := by omega
        rw [hb1_0, hb0_0, sub_self, mul_zero]
    rw [hpre0, zero_add]
    refine (le_of_le_of_eq ?_ G.emptyBudget_def.symm).trans G.le_budget_emptyBudget
    refine Finset.sum_le_sum fun b hb ↦ ?_
    obtain ⟨hbJ, hbM⟩ := Finset.mem_Ico.mp hb
    have hs1 := hG.sqrt_two_le_partPt (Nat.le_succ_of_le hbJ) (Nat.succ_lt_succ hbM)
    have hs2 : G.partPt (b + 1) < cosetRadiusLimit (Module.finrank ℝ E) :=
      hd_eq.symm ▸ hG.partPt_lt_cosetRadiusLimit (Nat.succ_lt_succ hbM)
    have hB := hd_eq ▸ cosetPairCount_le_uncondPairBound hd2 hΛ hC hs1 hs2
    refine mul_le_mul_of_nonneg_left ?_ (hG.heightExt_sub_succ_nonneg hbJ hbM)
    rw [hNJ0, Nat.cast_zero, sub_zero]
    exact_mod_cast hB
  · have hN0 : N 0 = 0 := cosetPairCount_eq_zero_of_le_one hΛ hC
      (by rw [← Fin.val_zero (G.M + 1), G.partPt_coe, hG.e_zero])
    obtain ⟨j, hjJ, hj1, hpre⟩ := exists_jump_index_of_zero_one hmono hN0 hNJ1
    rw [hpre G.heightExt]
    refine (le_of_le_of_eq ?_ (G.shortBudget_def j).symm).trans (G.le_budget_shortBudget hjJ)
    refine add_le_add le_rfl (Finset.sum_le_sum fun b hb ↦ ?_)
    obtain ⟨hbJ, hbM⟩ := Finset.mem_Ico.mp hb
    have ha1 := hG.one_le_partPt (Nat.succ_lt_succ (hjJ.trans hG.J_lt_M))
    have ha2 := hG.partPt_le_sqrt_two (Nat.succ_le_of_lt hjJ)
    have hs1 := hG.sqrt_two_le_partPt (Nat.le_succ_of_le hbJ) (Nat.succ_lt_succ hbM)
    have hs2 : G.partPt (b + 1) < cosetRadiusLimit (Module.finrank ℝ E) :=
      hd_eq.symm ▸ hG.partPt_lt_cosetRadiusLimit (Nat.succ_lt_succ hbM)
    have hA := hd_eq ▸ cosetPairCount_sub_one_le_condPairBound hd2 hΛ hC ha1 ha2 hs1 hs2 hj1
    refine mul_le_mul_of_nonneg_left ?_ (hG.heightExt_sub_succ_nonneg hbJ hbM)
    rw [hNJ1, Nat.cast_one]
    exact_mod_cast hA

/-- **Uniform modulo-$2$ class $G$-budget bound**: for any discrete $\mathbb{Z}$-submodule `Λ` of
minimum nonzero norm $\ge 1$ in `E`, nonzero class `C : ModTwoClass Λ`, and admissible step weight
`G : StepWeight (Module.finrank ℝ E)`,
$\frac{1}{2} \sum_{v \in C} G(\|v\|) \le \kappa(G)$. -/
theorem half_tsum_modTwoCoset_eval_le_budget {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0)
    {G : StepWeight (Module.finrank ℝ E)} (hG : G.IsAdmissible) :
    (1 / 2 : ℝ) * (∑' v : modTwoCoset Λ C, G.eval ‖(v : E)‖) ≤ G.budget :=
  half_tsum_modTwoCoset_eval_le_budget_of_finrank_eq rfl hΛ hC hG

private theorem tsum_ne_zero_le_of_finrank_eq {d : ℕ} (hd_eq : Module.finrank ℝ E = d)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {G : StepWeight d} (hG : G.IsAdmissible)
    {h : 𝓢(E, ℝ)}
    (h_le_G : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ < G.e (Fin.last G.M) → h x ≤ G.eval ‖x‖)
    (h_nonpos : ∀ x : E, G.e (Fin.last G.M) ≤ ‖x‖ → h x ≤ 0) :
    (∑' ℓ : {x : Λ // x ≠ 0}, h ((ℓ : Λ) : E)) ≤
      2 * ((2 : ℝ) ^ d - 1) * G.budget := by
  classical
  let f : {x : Λ // x ≠ 0} → ℝ := fun ℓ ↦ h ((ℓ : Λ) : E)
  let q : {x : Λ // x ≠ 0} → ModTwoClass Λ := fun ℓ ↦ Submodule.Quotient.mk ℓ.1
  have hf_sum : Summable f := (summable_real_schwartz Λ h).comp_injective Subtype.val_injective
  have hfiber_sum : ∀ C : ModTwoClass Λ, Summable (fun b : q ⁻¹' {C} ↦ f b.1) := fun _ ↦
    hf_sum.comp_injective Subtype.val_injective
  have hfin_sum : (∑' C : ModTwoClass Λ, ∑' b : q ⁻¹' {C}, f b.1) =
      ∑ C : ModTwoClass Λ, ∑' b : q ⁻¹' {C}, f b.1 :=
    tsum_eq_sum fun C hC ↦ False.elim (hC (Finset.mem_univ C))
  have hpart : (∑' ℓ : {x : Λ // x ≠ 0}, f ℓ) =
      ∑ C : ModTwoClass Λ, ∑' b : q ⁻¹' {C}, f b.1 := by
    rw [← hfin_sum]
    symm
    exact HasSum.tsum_eq (((Equiv.sigmaFiberEquiv q).hasSum_iff.mpr hf_sum.hasSum).sigma
      fun C ↦ (hfiber_sum C).hasSum)
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ModTwoClass Λ))]
  have hzero_le : (∑' b : q ⁻¹' {(0 : ModTwoClass Λ)}, f b.1) ≤ 0 := by
    refine tsum_nonpos fun b ↦ ?_
    have hmem0 : ((b.1.1 : E)) ∈ modTwoCoset Λ 0 := mem_modTwoCoset.mpr ⟨b.1.1, rfl, b.2⟩
    rw [modTwoCoset_zero Λ, Set.mem_smul_set] at hmem0
    obtain ⟨u, huΛ, hu_eq⟩ := hmem0
    have hu0 : u ≠ 0 := fun hu0 ↦ b.1.2 (Subtype.ext (by rw [← hu_eq, hu0, smul_zero]; rfl))
    have hnorm2 : 2 ≤ ‖((b.1.1 : E))‖ := by
      rw [← hu_eq, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [hΛ u huΛ hu0]
    exact h_nonpos ((b.1.1 : E))
      ((hG.e_last_lt.trans_le (cosetRadiusLimit_le_two d)).le.trans hnorm2)
  have hclass_le : ∀ C ∈ (Finset.univ : Finset (ModTwoClass Λ)).erase 0,
      (∑' b : q ⁻¹' {C}, f b.1) ≤ 2 * G.budget := by
    intro C hC_mem
    have hC : C ≠ 0 := Finset.ne_of_mem_erase hC_mem
    let eqv : q ⁻¹' {C} ≃ modTwoCoset Λ C :=
      { toFun := fun b ↦ ⟨((b.1.1 : E)), mem_modTwoCoset.mpr ⟨b.1.1, rfl, b.2⟩⟩
        invFun := fun v ↦
          ⟨⟨⟨(v : E), modTwoCoset_subset Λ C v.2⟩, fun h0 ↦
              ne_zero_of_mem_modTwoCoset hC v.2 (congrArg Subtype.val h0)⟩, by
            obtain ⟨x, hx_val, hx_mk⟩ := mem_modTwoCoset.mp v.2
            exact (Subtype.ext hx_val.symm : (⟨(v : E), _⟩ : Λ) = x).symm ▸ hx_mk⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun _ ↦ Subtype.ext rfl }
    have htsum_eq : (∑' b : q ⁻¹' {C}, f b.1) = ∑' v : modTwoCoset Λ C, h (v : E) := by
      rw [← eqv.tsum_eq]; rfl
    have hcoset_sum : Summable (fun v : modTwoCoset Λ C ↦ h (v : E)) :=
      eqv.symm.summable_iff.mpr (hfiber_sum C)
    have hpt : ∀ v : modTwoCoset Λ C, h (v : E) ≤ G.eval ‖(v : E)‖ := fun v ↦ by
      by_cases hlt : ‖(v : E)‖ < G.e (Fin.last G.M)
      · exact h_le_G (v : E)
          (hΛ (v : E) (modTwoCoset_subset Λ C v.2) (ne_zero_of_mem_modTwoCoset hC v.2)) hlt
      · rw [G.eval_of_ge_last_pt hG.strictMono_e (not_lt.mp hlt)]
        exact h_nonpos (v : E) (not_lt.mp hlt)
    have hle_eval := hcoset_sum.tsum_le_tsum hpt (summable_modTwoCoset_eval Λ C hG)
    have hbud := half_tsum_modTwoCoset_eval_le_budget_of_finrank_eq hd_eq hΛ hC hG
    rw [htsum_eq]; linarith
  have hcard_cast : (((Finset.univ : Finset (ModTwoClass Λ)).erase 0).card : ℝ) =
      (2 : ℝ) ^ d - 1 := by
    rw [card_nonzero_modTwoClass Λ, hd_eq, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rfl
  have hsum_nonzero := Finset.sum_le_sum hclass_le
  rw [Finset.sum_const, nsmul_eq_mul, hcard_cast] at hsum_nonzero
  linarith

/-- **Nonzero lattice sum bound**: for a full discrete lattice `Λ` in `E` of minimum nonzero norm
$\ge 1$, an admissible step weight `G : StepWeight (Module.finrank ℝ E)`, and a
real Schwartz function `h` bounded by `G.eval ‖x‖` on `[1, e_M)` and nonpositive on `[e_M, ∞)`,
$\sum_{v \in \Lambda \setminus \{0\}} h(v) \le 2 (2^{\dim_{\mathbb{R}} E} - 1) \kappa(G)$. -/
theorem tsum_ne_zero_le_two_mul_two_pow_sub_one_mul_budget
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖)
    {G : StepWeight (Module.finrank ℝ E)} (hG : G.IsAdmissible)
    {h : 𝓢(E, ℝ)}
    (h_le_G : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ < G.e (Fin.last G.M) → h x ≤ G.eval ‖x‖)
    (h_nonpos : ∀ x : E, G.e (Fin.last G.M) ≤ ‖x‖ → h x ≤ 0) :
    (∑' ℓ : {x : Λ // x ≠ 0}, h ((ℓ : Λ) : E)) ≤
      2 * ((2 : ℝ) ^ Module.finrank ℝ E - 1) * G.budget :=
  tsum_ne_zero_le_of_finrank_eq rfl Λ hΛ hG h_le_G h_nonpos

/-- **Coordinate-free modified Cohn–Elkies point-density bound**: for a full discrete lattice `Λ`
of minimum nonzero norm $\ge 1$ in a finite-dimensional real inner product space `E`, an admissible
step weight `G : StepWeight (Module.finrank ℝ E)`, and a real Schwartz function
`h : 𝓢(E, ℝ)` with nonnegative real Fourier transform, strictly positive zero-frequency Fourier
mode, $h(x) \le G(\|x\|)$ on $[1, e_M)$, and $h(x) \le 0$ for $\|x\| \ge e_M$,
`pointDensity Λ ≤ (h 0 + 2 * (2 ^ finrank - 1) * G.budget) / (𝓕 h.ofRealSchwartz 0).re`. -/
theorem pointDensity_le_of_stepWeight_norm_ge_one [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖)
    {G : StepWeight (Module.finrank ℝ E)} (hG : G.IsAdmissible)
    {h : 𝓢(E, ℝ)}
    (h_hat_nonneg : ∀ y : E, 0 ≤ (𝓕 (h.ofRealSchwartz : E → ℂ) y).re)
    (h_hat_zero_pos : 0 < (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re)
    (h_le_G : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ < G.e (Fin.last G.M) → h x ≤ G.eval ‖x‖)
    (h_nonpos : ∀ x : E, G.e (Fin.last G.M) ≤ ‖x‖ → h x ≤ 0) :
    pointDensity Λ ≤
      (h 0 + 2 * ((2 : ℝ) ^ Module.finrank ℝ E - 1) * G.budget) /
        (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re := by
  rw [pointDensity_def, le_div_iff₀ h_hat_zero_pos]
  have hpoisson := covolume_inv_mul_fourier_zero_le_tsum Λ h_hat_nonneg
  rw [tsum_real_schwartz_eq_add_tsum_ne_zero Λ h] at hpoisson
  have htail := tsum_ne_zero_le_two_mul_two_pow_sub_one_mul_budget Λ hΛ hG h_le_G h_nonpos
  linarith

end ClassBudgetAndMainTheorem

/-- Specialization of `half_tsum_modTwoCoset_eval_le_budget`
($\frac{1}{2} \sum_{v \in C} G(\|v\|) \le \kappa(G)$) to unit-minimum-norm lattices in
`EuclideanSpace ℝ (Fin n)`. -/
theorem half_tsum_modTwoCoset_eval_le_budget_of_isUnitMinNorm {n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ) {C : ModTwoClass Λ} (hC : C ≠ 0)
    {G : StepWeight n} (hG : G.IsAdmissible) :
    (1 / 2 : ℝ) * (∑' v : modTwoCoset Λ C, G.eval ‖(v : EuclideanSpace ℝ (Fin n))‖) ≤
      G.budget :=
  half_tsum_modTwoCoset_eval_le_budget_of_finrank_eq finrank_euclideanSpace_fin
    (fun v hv hv0 ↦ hΛ.norm_ge_one (v := v) hv hv0) hC hG

/-- **Modified Cohn–Elkies linear-programming bound on lattice point density**: let
$\Lambda \subset \mathbb{R}^n$ be a full-rank discrete lattice of minimum nonzero norm $1$, let
`G : StepWeight n` satisfy `G.IsAdmissible`, and let `h : 𝓢(ℝ^n, ℝ)` be a real Schwartz function
such that `(𝓕 h.ofRealSchwartz y).re ≥ 0` for all `y`, `(𝓕 h.ofRealSchwartz 0).re > 0`,
`h x ≤ G.eval ‖x‖` for `1 ≤ ‖x‖ < e_M`, and `h x ≤ 0` for `‖x‖ ≥ e_M`. Then
$\rho(\Lambda) \le (h(0) + 2 (2^n - 1) \kappa(G)) / \widehat{h}(0)$. -/
theorem pointDensity_le_of_stepWeight {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ)
    {G : StepWeight n} (hG : G.IsAdmissible)
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (h_hat_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y).re)
    (h_hat_zero_pos : 0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    (h_le_G : ∀ x : EuclideanSpace ℝ (Fin n),
      1 ≤ ‖x‖ → ‖x‖ < G.e (Fin.last G.M) → h x ≤ G.eval ‖x‖)
    (h_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), G.e (Fin.last G.M) ≤ ‖x‖ → h x ≤ 0) :
    pointDensity Λ ≤
      (h 0 + 2 * ((2 : ℝ) ^ n - 1) * G.budget) /
        (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
  rw [pointDensity_def, le_div_iff₀ h_hat_zero_pos]
  have hpoisson := ZLattice.covolume_inv_mul_fourier_zero_le_tsum Λ h_hat_nonneg
  rw [ZLattice.tsum_real_schwartz_eq_add_tsum_ne_zero Λ h] at hpoisson
  have htail := tsum_ne_zero_le_of_finrank_eq finrank_euclideanSpace_fin Λ
    (fun v hv hv0 ↦ hΛ.norm_ge_one (v := v) hv hv0) hG h_le_G h_nonpos
  linarith

open scoped ComplexOrder in
/-- Complex-order variant of `pointDensity_le_of_stepWeight` assuming
`(0 : ℂ) ≤ 𝓕 h.ofRealSchwartz y` for every `y : EuclideanSpace ℝ (Fin n)`. -/
theorem pointDensity_le_of_stepWeight_complexOrder {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ)
    {G : StepWeight n} (hG : G.IsAdmissible)
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (h_hat_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      (0 : ℂ) ≤ 𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y)
    (h_hat_zero_pos : 0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    (h_le_G : ∀ x : EuclideanSpace ℝ (Fin n),
      1 ≤ ‖x‖ → ‖x‖ < G.e (Fin.last G.M) → h x ≤ G.eval ‖x‖)
    (h_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), G.e (Fin.last G.M) ≤ ‖x‖ → h x ≤ 0) :
    pointDensity Λ ≤
      (h 0 + 2 * ((2 : ℝ) ^ n - 1) * G.budget) /
        (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re :=
  pointDensity_le_of_stepWeight Λ hΛ hG
    (fun y ↦ by simpa only [Complex.zero_re] using (Complex.le_def.mp (h_hat_nonneg y)).1)
    h_hat_zero_pos h_le_G h_nonpos

/-- **Modified Cohn–Elkies bound on optimal lattice sphere-packing density**: any admissible step
weight `G : StepWeight n` and auxiliary Schwartz function `h : 𝓢(ℝ^n, ℝ)` satisfying the modified
linear-programming hypotheses bound the supremum sphere-packing density $\Delta_n^{\mathrm{lat}}$
by $\frac{v_n}{2^n} (h(0) + 2 (2^n - 1) \kappa(G)) / \widehat{h}(0)$. -/
theorem optimalLatticePackingDensity_le_of_stepWeight {n : ℕ}
    {G : StepWeight n} (hG : G.IsAdmissible)
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (h_hat_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y).re)
    (h_hat_zero_pos : 0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    (h_le_G : ∀ x : EuclideanSpace ℝ (Fin n),
      1 ≤ ‖x‖ → ‖x‖ < G.e (Fin.last G.M) → h x ≤ G.eval ‖x‖)
    (h_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), G.e (Fin.last G.M) ≤ ‖x‖ → h x ≤ 0) :
    optimalLatticePackingDensity n ≤
      unitBallVolume n / (2 : ℝ) ^ n *
        ((h 0 + 2 * ((2 : ℝ) ^ n - 1) * G.budget) /
          (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) := by
  have hn1 : 1 ≤ n := by have := hG.two_le_dim; omega
  exact optimalLatticePackingDensity_le_of_pointDensity_le hn1 fun Λ _ _ hΛ ↦
    pointDensity_le_of_stepWeight Λ hΛ hG h_hat_nonneg h_hat_zero_pos h_le_G h_nonpos

/-- Specializing `pointDensity_le_of_stepWeight` to `zeroStepWeight` in dimension $n \ge 2$
recovers the classical Cohn–Elkies lattice point-density bound $\rho(\Lambda) \le h(0) /
\widehat{h}(0)$, confirming that the modified linear program always performs at least as well as
the classical Cohn–Elkies program. -/
theorem pointDensity_le_cohnElkies_of_zeroStepWeight {n : ℕ} (hn : 2 ≤ n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ)
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (h_hat_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y).re)
    (h_hat_zero_pos : 0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    (h_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → h x ≤ 0) :
    pointDensity Λ ≤
      h 0 / (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
  have hG : (zeroStepWeight (n := n)).IsAdmissible := isAdmissible_zeroStepWeight hn
  have h1_le_eM : 1 ≤ (zeroStepWeight (n := n)).e (Fin.last (zeroStepWeight (n := n)).M) := by
    rw [← (zeroStepWeight (n := n)).partPt_coe (Fin.last _)]
    exact hG.one_le_partPt (Fin.is_lt _)
  have hmain := pointDensity_le_of_stepWeight Λ hΛ hG h_hat_nonneg h_hat_zero_pos
    (fun x hx1 _ ↦ (h_nonpos x hx1).trans ((zeroStepWeight (n := n)).eval_nonneg hG ‖x‖))
    (fun x hge ↦ h_nonpos x (h1_le_eM.trans hge))
  rwa [budget_zeroStepWeight n, mul_zero, add_zero] at hmain

end Papers.arxiv_2610_35830

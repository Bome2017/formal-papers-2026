module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.DimensionReduction
public import Papers.arxiv_2610_15369.ModePersistence

/-!
# Main Mode-Count Theorems and Dimension Reduction for Homoscedastic Three-Gaussian Mixtures

Complete proof of the main theorem and higher-dimensional corollary of Rintaro Okahara and Kei
Kobayashi, *Three Homoscedastic Gaussian
Components Have at Most Four Modes* (`arXiv:2610.15369`,
`Four_Modes_arXiv_HTMLfix.tex`):

* **Geometric perturbation and boundary limits (Appendix B)**:
  - Within the open set of planar acute and obtuse triangles, arbitrarily small vertex
    perturbations break equalities among positive vertex coefficients
    $a_i = \langle \mu_j - \mu_i, \mu_k - \mu_i \rangle$ while preserving triangle class
    (`exists_acute_distinct_vertexCoeff_near`, `exists_obtuse_distinct_pos_vertexCoeff_near`).
  - Every planar right triangle and every planar collinear triple (whether having three distinct
    points, two coinciding points, or all three coinciding) is approximated arbitrarily closely by
    planar obtuse triangles (`exists_obtuse_near_of_isRightTriangle`,
    `exists_obtuse_near_of_collinear`).
* **Unconditional planar bounds**: Combining mode persistence under small parameter perturbations
  (`exists_delta_modes_persistence`), Sard weight genericity (`exists_generic_weight_perturbation`),
  and generic branch bounds (`ncard_modes_le_three_of_obtuse_generic`,
  `ncard_modes_le_four_of_acute_generic`) yields `ncard ≤ 4` for every planar three-component
  homoscedastic Gaussian mixture and `ncard ≤ 3` whenever the whitened means form an obtuse
  triangle, a right triangle, or a collinear triple.
* **Main planar theorem (Theorem 1) and dimension reduction (Corollary 2)**:
  `main_planar_three_gaussian_modes` and `dimension_reduction_three_gaussian_modes` establish
  finiteness, the sharp upper bound $4$ in every dimension $d \ge 2$, the sharp upper bound $3$
  across all three non-acute classes (obtuse, right, and collinear whitened means), and exact
  realizability in each class for arbitrary positive-definite covariance $S$.

## Main declarations

* `Papers.arxiv_2610_15369.exists_acute_distinct_vertexCoeff_near`,
  `Papers.arxiv_2610_15369.exists_obtuse_distinct_pos_vertexCoeff_near`,
  `Papers.arxiv_2610_15369.exists_obtuse_near_of_isRightTriangle`,
  `Papers.arxiv_2610_15369.exists_obtuse_near_of_collinear`: planar geometry perturbations and
  obtuse-triangle approximations (Appendix B).
* `Papers.arxiv_2610_15369.ncard_modes_le_three_planar_of_isObtuseTriangle`,
  `Papers.arxiv_2610_15369.ncard_modes_le_three_planar_of_isRightTriangle`,
  `Papers.arxiv_2610_15369.ncard_modes_le_three_planar_of_collinear`,
  `Papers.arxiv_2610_15369.ncard_modes_le_four_planar_of_isAcuteTriangle`,
  `Papers.arxiv_2610_15369.ncard_modes_le_four_planar`: unconditional planar mode bounds across
  all Euclidean triangle classes.
* `Papers.arxiv_2610_15369.main_planar_three_gaussian_modes`: Theorem 1.
* `Papers.arxiv_2610_15369.dimension_reduction_three_gaussian_modes`: Corollary 2.

## Source correspondence

* `Four_Modes_arXiv_HTMLfix.tex`:
  - Appendix B (lines 1210–1230): `exists_acute_distinct_vertexCoeff_near`,
    `exists_obtuse_distinct_pos_vertexCoeff_near`, `exists_obtuse_near_of_isRightTriangle`,
    `exists_obtuse_near_of_collinear`.
  - Section 5 and Appendix B (lines 764–774, 1215–1230):
    `ncard_modes_le_three_planar_of_isObtuseTriangle`,
    `ncard_modes_le_three_planar_of_isRightTriangle`,
    `ncard_modes_le_three_planar_of_collinear`,
    `ncard_modes_le_four_planar_of_isAcuteTriangle`, `ncard_modes_le_four_planar`.
  - Section 1 Theorem 1 `\label{thm:main}` (lines 87–97) and Section 6 (lines 775–806):
    `main_planar_three_gaussian_modes`.
  - Section 1 Corollary 2 `\label{cor:dimension}` (lines 99–106) and Section 6 (lines 807–830):
    `dimension_reduction_three_gaussian_modes`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_15369

/-! ### 1. Planar Triangle Perturbations and Obtuse Limits (Appendix B) -/

section PlanarGeometryPerturbations

private lemma exists_unit_inner_ne_zero_of_ne {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 ∧ ⟪e, u⟫ ≠ 0 := by
  by_cases h0 : u 0 = 0
  · refine ⟨EuclideanSpace.single 1 1, by simp, ?_⟩
    rw [EuclideanSpace.inner_single_left]
    simp only [one_mul, RCLike.conj_to_real]
    intro h1
    apply hu
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [EuclideanSpace.inner_single_left]
    simp only [one_mul, RCLike.conj_to_real]
    exact h0

private lemma vertexCoeff_update_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Fin 3 → V) (v : V) :
    vertexCoeff (Function.update μ 0 (μ 0 + v)) 0 =
      vertexCoeff μ 0 - ⟪v, (μ 1 - μ 0) + (μ 2 - μ 0)⟫ + ‖v‖ ^ 2 ∧
    vertexCoeff (Function.update μ 0 (μ 0 + v)) 1 =
      vertexCoeff μ 1 + ⟪v, μ 2 - μ 1⟫ ∧
    vertexCoeff (Function.update μ 0 (μ 0 + v)) 2 =
      vertexCoeff μ 2 + ⟪v, μ 1 - μ 2⟫ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [vertexCoeff_eq_inner _ h01 h02 h12, vertexCoeff_eq_inner μ h01 h02 h12]
    simp only [Function.update_of_ne h01.symm, Function.update_of_ne h02.symm, Function.update_self]
    have hs1 : μ 1 - (μ 0 + v) = (μ 1 - μ 0) - v := by abel
    have hs2 : μ 2 - (μ 0 + v) = (μ 2 - μ 0) - v := by abel
    rw [hs1, hs2, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_add_right, real_inner_comm (μ 1 - μ 0) v, real_inner_self_eq_norm_sq]
    ring
  · rw [vertexCoeff_eq_inner _ h01.symm h12 h02, vertexCoeff_eq_inner μ h01.symm h12 h02]
    simp only [Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm]
    have hs : μ 0 + v - μ 1 = (μ 0 - μ 1) + v := by abel
    rw [hs, inner_add_left]
  · rw [vertexCoeff_eq_inner _ h02.symm h12.symm h01,
      vertexCoeff_eq_inner μ h02.symm h12.symm h01]
    simp only [Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm]
    have hs : μ 0 + v - μ 2 = (μ 0 - μ 2) + v := by abel
    rw [hs, inner_add_left]

private lemma card_filter_linear_eq_zero_le_one {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t)
    {a b : ℝ} (ha : a ≠ 0) :
    (Finset.univ.filter fun k : Fin n ↦ a * t k + b = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  rw [Finset.mem_filter] at hk₁ hk₂
  have hsub : a * (t k₁ - t k₂) = 0 := by linarith [hk₁.2, hk₂.2]
  rcases mul_eq_zero.mp hsub with h0 | hdiff
  · exact absurd h0 ha
  · exact ht (sub_eq_zero.mp hdiff)

private lemma card_filter_quadratic_eq_zero_le_two {n : ℕ} (t : Fin n → ℝ)
    (ht : Function.Injective t) (b c : ℝ) :
    (Finset.univ.filter fun k : Fin n ↦ t k ^ 2 + b * t k + c = 0).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 < (Finset.univ.filter fun k : Fin n ↦ t k ^ 2 + b * t k + c = 0).card := by omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne12⟩ := Finset.one_lt_card.mp h1
  let S' := (Finset.univ.filter fun k : Fin n ↦ t k ^ 2 + b * t k + c = 0).erase k₁ |>.erase k₂
  have hS'_pos : 0 < S'.card := by
    have hc1 := Finset.card_erase_of_mem hk₁
    have hk₂' : k₂ ∈ (Finset.univ.filter fun k : Fin n ↦ t k ^ 2 + b * t k + c = 0).erase k₁ :=
      Finset.mem_erase.mpr ⟨hne12.symm, hk₂⟩
    have hc2 := Finset.card_erase_of_mem hk₂'
    dsimp only [S']
    omega
  obtain ⟨k₃, hk₃⟩ := Finset.card_pos.mp hS'_pos
  have hne23 : k₃ ≠ k₂ := (Finset.mem_erase.mp hk₃).1
  have hk₃' := (Finset.mem_erase.mp hk₃).2
  have hne13 : k₃ ≠ k₁ := (Finset.mem_erase.mp hk₃').1
  have hk₃0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hk₃').2).2
  have hk₁0 := (Finset.mem_filter.mp hk₁).2
  have hk₂0 := (Finset.mem_filter.mp hk₂).2
  have hfac12 : (t k₁ - t k₂) * (t k₁ + t k₂ + b) = 0 := by
    linear_combination hk₁0 - hk₂0
  have hfac13 : (t k₁ - t k₃) * (t k₁ + t k₃ + b) = 0 := by
    linear_combination hk₁0 - hk₃0
  have hsum12 : t k₁ + t k₂ + b = 0 :=
    (mul_eq_zero.mp hfac12).resolve_left (sub_ne_zero.mpr (ht.ne hne12))
  have hsum13 : t k₁ + t k₃ + b = 0 :=
    (mul_eq_zero.mp hfac13).resolve_left (sub_ne_zero.mpr (ht.ne hne13.symm))
  exact hne23 (ht (by linarith))

private lemma ne_otherIndices (k : Fin 3) :
    k ≠ (otherIndices k).1 ∧ k ≠ (otherIndices k).2 ∧ (otherIndices k).1 ≠ (otherIndices k).2 := by
  fin_cases k <;> decide

private lemma eq_otherIndices_of_ne {k r : Fin 3} (hrk : r ≠ k) :
    r = (otherIndices k).1 ∨ r = (otherIndices k).2 := by
  fin_cases k <;> fin_cases r <;> first | exact absurd rfl hrk | decide

private lemma gramCyclicSum_perm {a : Fin 3 → ℝ} {k i j : Fin 3}
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    gramCyclicSum a = a k * a i + a i * a j + a j * a k := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [gramCyclicSum_def] <;> ring

/-- Within the open set of planar acute triangles, an arbitrarily small vertex perturbation makes
all three vertex coefficients $a_i$ pairwise distinct while remaining acute (Appendix B). -/
theorem exists_acute_distinct_vertexCoeff_near
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hacute : IsAcuteTriangle μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ' : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖μ' i - μ i‖ < δ) ∧ IsAcuteTriangle μ' ∧ Function.Injective (vertexCoeff μ') := by
  have ha : ∀ r, 0 < vertexCoeff μ r := isAcuteTriangle_iff_vertexCoeff.mp hacute
  have hne12 : μ 2 - μ 1 ≠ 0 :=
    sub_ne_zero.mpr (hacute.1.injective.ne (by decide : (2 : Fin 3) ≠ 1))
  obtain ⟨e, he_norm, he_inner⟩ := exists_unit_inner_ne_zero_of_ne hne12
  let c0 : ℝ := ⟪e, (μ 1 - μ 0) + (μ 2 - μ 0)⟫
  let c1 : ℝ := ⟪e, μ 2 - μ 1⟫
  let c2 : ℝ := ⟪e, μ 1 - μ 2⟫
  let M : ℝ := |c0| + |c1| + |c2| + 2
  let m : ℝ := min (vertexCoeff μ 0) (min (vertexCoeff μ 1) (vertexCoeff μ 2))
  have hm_pos : 0 < m := lt_min (ha 0) (lt_min (ha 1) (ha 2))
  let δ₀ : ℝ := min (min δ 1) (m / M)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ zero_lt_one) (div_pos hm_pos (by positivity))
  let t : Fin 6 → ℝ := fun k ↦ ((k : ℕ) + 1 : ℝ) * (δ₀ / 7)
  have ht_inj : Function.Injective t := by
    intro k₁ k₂ h
    have hmul := mul_right_cancel₀ (div_ne_zero hδ₀_pos.ne' (by norm_num)) h
    have hnat : (k₁ : ℕ) = (k₂ : ℕ) := by exact_mod_cast add_right_cancel hmul
    exact Fin.ext hnat
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht_lt : ∀ k, t k < δ₀ := fun k ↦ by
    have hk : ((k : ℕ) + 1 : ℝ) ≤ 6 := by exact_mod_cast Nat.succ_le_of_lt k.2
    have h1 : t k ≤ 6 * (δ₀ / 7) := mul_le_mul_of_nonneg_right hk (by positivity)
    linarith
  let B₁₂ := Finset.univ.filter fun k : Fin 6 ↦
    2 * c1 * t k + (vertexCoeff μ 1 - vertexCoeff μ 2) = 0
  let B₀₁ := Finset.univ.filter fun k : Fin 6 ↦
    t k ^ 2 + (-c0 - c1) * t k + (vertexCoeff μ 0 - vertexCoeff μ 1) = 0
  let B₀₂ := Finset.univ.filter fun k : Fin 6 ↦
    t k ^ 2 + (-c0 - c2) * t k + (vertexCoeff μ 0 - vertexCoeff μ 2) = 0
  have hB_card : (B₁₂ ∪ (B₀₁ ∪ B₀₂)).card ≤ 5 := by
    calc (B₁₂ ∪ (B₀₁ ∪ B₀₂)).card
        ≤ B₁₂.card + (B₀₁ ∪ B₀₂).card := Finset.card_union_le _ _
      _ ≤ B₁₂.card + (B₀₁.card + B₀₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 1 + (2 + 2) := Nat.add_le_add
          (card_filter_linear_eq_zero_le_one t ht_inj (mul_ne_zero two_ne_zero he_inner))
          (Nat.add_le_add
            (card_filter_quadratic_eq_zero_le_two t ht_inj (-c0 - c1)
              (vertexCoeff μ 0 - vertexCoeff μ 1))
            (card_filter_quadratic_eq_zero_le_two t ht_inj (-c0 - c2)
              (vertexCoeff μ 0 - vertexCoeff μ 2)))
  have hdiff_nonempty : (Finset.univ \ (B₁₂ ∪ (B₀₁ ∪ B₀₂))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub : B₁₂ ∪ (B₀₁ ∪ B₀₂) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_fin]
    omega
  obtain ⟨k, hk⟩ := hdiff_nonempty
  have hk_not : k ∉ B₁₂ ∪ (B₀₁ ∪ B₀₂) := (Finset.mem_sdiff.mp hk).2
  have hk₁₂ : 2 * c1 * t k + (vertexCoeff μ 1 - vertexCoeff μ 2) ≠ 0 := by
    intro h; exact hk_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hk₀₁ : t k ^ 2 + (-c0 - c1) * t k + (vertexCoeff μ 0 - vertexCoeff μ 1) ≠ 0 := by
    intro h; exact hk_not (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hk₀₂ : t k ^ 2 + (-c0 - c2) * t k + (vertexCoeff μ 0 - vertexCoeff μ 2) ≠ 0 := by
    intro h; exact hk_not (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  let μ' := Function.update μ 0 (μ 0 + t k • e)
  have hvc := vertexCoeff_update_zero μ (t k • e)
  have hv0 : vertexCoeff μ' 0 = vertexCoeff μ 0 - c0 * t k + t k ^ 2 := by
    rw [hvc.1, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k), he_norm]
    simp only [mul_one]; dsimp only [c0]; ring
  have hv1 : vertexCoeff μ' 1 = vertexCoeff μ 1 + c1 * t k := by
    rw [hvc.2.1, real_inner_smul_left]; dsimp only [c1]; ring
  have hv2 : vertexCoeff μ' 2 = vertexCoeff μ 2 + c2 * t k := by
    rw [hvc.2.2, real_inner_smul_left]; dsimp only [c2]; ring
  have htk_le_δ : t k < δ := (ht_lt k).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htk_le_one : t k ≤ 1 := ((ht_lt k).trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htk_lt_div : t k < m / M := (ht_lt k).trans_le (min_le_right _ _)
  have htk_M : t k * M < m := (lt_div_iff₀ (by positivity)).mp htk_lt_div
  refine ⟨μ', ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [μ', norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k), he_norm, htk_le_δ]
    · simp [μ', hδ]
    · simp [μ', hδ]
  · rw [isAcuteTriangle_iff_vertexCoeff]
    intro r
    fin_cases r
    · simp only [Fin.zero_eta]; rw [hv0]
      have h1 : |c0 * t k| = |c0| * t k := by rw [abs_mul, abs_of_pos (ht_pos k)]
      have h2 : -(|c0| * t k) ≤ -(c0 * t k) := neg_le_neg (h1 ▸ le_abs_self _)
      have h3 : m ≤ vertexCoeff μ 0 := min_le_left _ _
      have h4 : 0 ≤ t k ^ 2 := sq_nonneg _
      have h5 : |c0| * t k ≤ t k * M := by
        have : |c0| ≤ M := by dsimp only [M]; linarith [abs_nonneg c1, abs_nonneg c2]
        nlinarith [ht_pos k]
      linarith
    · simp only [Fin.mk_one]; rw [hv1]
      have h1 : |c1 * t k| = |c1| * t k := by rw [abs_mul, abs_of_pos (ht_pos k)]
      have h2 : -(|c1| * t k) ≤ c1 * t k := h1 ▸ neg_abs_le _
      have h3 : m ≤ vertexCoeff μ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h4 : |c1| * t k ≤ t k * M := by
        have : |c1| ≤ M := by dsimp only [M]; linarith [abs_nonneg c0, abs_nonneg c2]
        nlinarith [ht_pos k]
      linarith
    · simp only [Fin.reduceFinMk]; rw [hv2]
      have h1 : |c2 * t k| = |c2| * t k := by rw [abs_mul, abs_of_pos (ht_pos k)]
      have h2 : -(|c2| * t k) ≤ c2 * t k := h1 ▸ neg_abs_le _
      have h3 : m ≤ vertexCoeff μ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h4 : |c2| * t k ≤ t k * M := by
        have : |c2| ≤ M := by dsimp only [M]; linarith [abs_nonneg c0, abs_nonneg c1]
        nlinarith [ht_pos k]
      linarith
  · have hc12 : c1 + c2 = 0 := by
      dsimp only [c1, c2]; rw [← inner_add_right, sub_add_sub_cancel', sub_self, inner_zero_right]
    intro i j heq
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq <;> first | rfl | exfalso
    · apply hk₀₁; linear_combination heq - hv0 + hv1
    · apply hk₀₂; linear_combination heq - hv0 + hv2
    · apply hk₀₁; linear_combination -heq - hv0 + hv1
    · apply hk₁₂; dsimp only [t] at heq hv1 hv2
      linear_combination heq - hv1 + hv2 + ((k : ℝ) + 1) * (δ₀ / 7) * hc12
    · apply hk₀₂; linear_combination -heq - hv0 + hv2
    · apply hk₁₂; dsimp only [t] at heq hv1 hv2
      linear_combination -heq - hv1 + hv2 + ((k : ℝ) + 1) * (δ₀ / 7) * hc12

/-- Within the open set of planar obtuse triangles, an arbitrarily small vertex perturbation makes
the two positive vertex coefficients distinct while remaining obtuse (Appendix B). -/
theorem exists_obtuse_distinct_pos_vertexCoeff_near
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hobt : IsObtuseTriangle μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ' : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖μ' i - μ i‖ < δ) ∧ IsObtuseTriangle μ' ∧
      ∀ i j, i ≠ j → 0 < vertexCoeff μ' i → 0 < vertexCoeff μ' j →
        vertexCoeff μ' i ≠ vertexCoeff μ' j := by
  obtain ⟨hnc, k, hk_neg⟩ := isObtuseTriangle_iff_vertexCoeff.mp hobt
  have hind : AffineIndependent ℝ μ := affineIndependent_iff_not_collinear.mpr hnc
  have hpos_other : ∀ r ≠ k, 0 < vertexCoeff μ r :=
    fun r hrk ↦ vertexCoeff_pos_of_not_collinear_of_le_zero hnc hk_neg.le hrk
  let i₀ := (otherIndices k).1
  let j₀ := (otherIndices k).2
  obtain ⟨hki, hkj, hij⟩ := ne_otherIndices k
  have hdiff_ne : μ j₀ - μ i₀ ≠ 0 := sub_ne_zero.mpr (hind.injective.ne hij.symm)
  have hdiff_norm_pos : 0 < ‖μ j₀ - μ i₀‖ := norm_pos_iff.mpr hdiff_ne
  let e : EuclideanSpace ℝ (Fin 2) := ‖μ j₀ - μ i₀‖⁻¹ • (μ j₀ - μ i₀)
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ hdiff_norm_pos.ne']
  have he_inner : ⟪e, μ j₀ - μ i₀⟫ ≠ 0 := by
    have hpos : 0 < ⟪e, μ j₀ - μ i₀⟫ := by
      dsimp only [e]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
    exact hpos.ne'
  let c0 : ℝ := ⟪e, (μ i₀ - μ k) + (μ j₀ - μ k)⟫
  let ci : ℝ := ⟪e, μ j₀ - μ i₀⟫
  let cj : ℝ := ⟪e, μ i₀ - μ j₀⟫
  let M : ℝ := |c0| + |ci| + |cj| + 2
  let m : ℝ := min (-vertexCoeff μ k) (min (vertexCoeff μ i₀) (vertexCoeff μ j₀))
  have hm_pos : 0 < m :=
    lt_min (neg_pos.mpr hk_neg) (lt_min (hpos_other i₀ hki.symm) (hpos_other j₀ hkj.symm))
  let δ₀ : ℝ := min (min δ 1) (m / M)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ zero_lt_one) (div_pos hm_pos (by positivity))
  let t : ℝ := if vertexCoeff μ i₀ = vertexCoeff μ j₀ then δ₀ / 2 else 0
  have ht_nonneg : 0 ≤ t := by dsimp only [t]; split_ifs <;> positivity
  have ht_lt_δ₀ : t < δ₀ := by dsimp only [t]; split_ifs <;> linarith
  have ht_M : t * M < m := by
    have hlt : t < m / M := ht_lt_δ₀.trans_le (min_le_right _ _)
    exact (lt_div_iff₀ (by positivity)).mp hlt
  let μ' := Function.update μ k (μ k + t • e)
  have hvc_k : vertexCoeff μ' k = vertexCoeff μ k - c0 * t + t ^ 2 := by
    rw [vertexCoeff_eq_inner _ hki hkj hij, vertexCoeff_eq_inner μ hki hkj hij]
    simp only [μ', Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm,
      Function.update_self]
    have hs1 : μ i₀ - (μ k + t • e) = (μ i₀ - μ k) - t • e := by abel
    have hs2 : μ j₀ - (μ k + t • e) = (μ j₀ - μ k) - t • e := by abel
    have hc0 : c0 = ⟪e, μ i₀ - μ k⟫ + ⟪e, μ j₀ - μ k⟫ := inner_add_right _ _ _
    have hcomm : ⟪μ i₀ - μ k, e⟫ = ⟪e, μ i₀ - μ k⟫ := real_inner_comm _ _
    have hee : ⟪t • e, t • e⟫ = t ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg,
        he_norm, mul_one]
    dsimp only [i₀, j₀] at hs1 hs2 hc0 hcomm
    rw [hs1, hs2, inner_sub_left, inner_sub_right (μ (otherIndices k).1 - μ k),
      inner_sub_right (t • e), real_inner_smul_right, hcomm, hee, hc0,
      real_inner_smul_left, real_inner_smul_left]
    ring
  have hvc_i : vertexCoeff μ' i₀ = vertexCoeff μ i₀ + ci * t := by
    rw [vertexCoeff_eq_inner _ hki.symm hij hkj, vertexCoeff_eq_inner μ hki.symm hij hkj]
    simp only [μ', Function.update_self, Function.update_of_ne hki.symm,
      Function.update_of_ne hkj.symm]
    have hs : μ k + t • e - μ i₀ = (μ k - μ i₀) + t • e := by abel
    rw [hs, inner_add_left, real_inner_smul_left]
    dsimp only [ci]; ring
  have hvc_j : vertexCoeff μ' j₀ = vertexCoeff μ j₀ + cj * t := by
    rw [vertexCoeff_eq_inner _ hkj.symm hij.symm hki, vertexCoeff_eq_inner μ hkj.symm hij.symm hki]
    simp only [μ', Function.update_self, Function.update_of_ne hki.symm,
      Function.update_of_ne hkj.symm]
    have hs : μ k + t • e - μ j₀ = (μ k - μ j₀) + t • e := by abel
    rw [hs, inner_add_left, real_inner_smul_left]
    dsimp only [cj]; ring
  have hk'_neg : vertexCoeff μ' k < 0 := by
    rw [hvc_k]
    have h1 : -c0 * t ≤ |c0| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht_nonneg
    have h2 : m ≤ -vertexCoeff μ k := min_le_left _ _
    have h3 : t ^ 2 ≤ t := by
      have ht1 : t ≤ 1 := (ht_lt_δ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
      nlinarith
    have h4 : |c0| * t + t ≤ t * M := by
      have : |c0| + 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg ci, abs_nonneg cj]
      nlinarith
    linarith
  have hi'_pos : 0 < vertexCoeff μ' i₀ := by
    rw [hvc_i]
    have h1 : -(|ci| * t) ≤ ci * t := by
      have := neg_abs_le (ci * t); rwa [abs_mul, abs_of_nonneg ht_nonneg] at this
    have h2 : m ≤ vertexCoeff μ i₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : |ci| * t ≤ t * M := by
      have : |ci| ≤ M := by dsimp only [M]; linarith [abs_nonneg c0, abs_nonneg cj]
      nlinarith
    linarith
  have hj'_pos : 0 < vertexCoeff μ' j₀ := by
    rw [hvc_j]
    have h1 : -(|cj| * t) ≤ cj * t := by
      have := neg_abs_le (cj * t); rwa [abs_mul, abs_of_nonneg ht_nonneg] at this
    have h2 : m ≤ vertexCoeff μ j₀ := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : |cj| * t ≤ t * M := by
      have : |cj| ≤ M := by dsimp only [M]; linarith [abs_nonneg c0, abs_nonneg ci]
      nlinarith
    linarith
  have hij'_ne : vertexCoeff μ' i₀ ≠ vertexCoeff μ' j₀ := by
    rw [hvc_i, hvc_j]
    have hcij : ci - cj = 2 * ⟪e, μ j₀ - μ i₀⟫ := by
      dsimp only [ci, cj]; rw [← inner_sub_right, ← real_inner_smul_right]; congr 1; module
    dsimp only [t]
    split_ifs with heq
    · intro h
      have hmul : (ci - cj) * (δ₀ / 2) = 0 := by linear_combination h - heq
      rw [hcij] at hmul
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact (mul_ne_zero two_ne_zero he_inner) h1
      · linarith
    · simpa using heq
  have hnc' : ¬ Collinear ℝ (Set.range μ') := by
    intro hcol'
    apply hnc
    have hrange' : Set.range μ' = ({μ' k, μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        by_cases hrk : r = k
        · subst hrk; exact Or.inl rfl
        · rcases eq_otherIndices_of_ne hrk with rfl | rfl
          · exact Or.inr (Or.inl (by dsimp only [i₀]; simp [μ', hki.symm]))
          · exact Or.inr (Or.inr (by dsimp only [j₀]; simp [μ', hkj.symm]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨k, rfl⟩
        · exact ⟨i₀, by dsimp only [i₀]; simp [μ', hki.symm]⟩
        · exact ⟨j₀, by dsimp only [j₀]; simp [μ', hkj.symm]⟩
    have hrange : Set.range μ = ({μ k, μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        by_cases hrk : r = k
        · subst hrk; exact Or.inl rfl
        · rcases eq_otherIndices_of_ne hrk with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨k, rfl⟩
        · exact ⟨i₀, rfl⟩
        · exact ⟨j₀, rfl⟩
    rw [hrange'] at hcol'
    rw [hrange]
    have hne_ij : μ i₀ ≠ μ j₀ := hind.injective.ne hij
    have hmem_k' : μ' k ∈ affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hcol'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne_ij
    have he_dir : e ∈ (affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
      Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (right_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _))
    have hmem_k : μ k ∈ affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hsub : (-t) • e +ᵥ μ' k = μ k := by
        simp only [μ', Function.update_self, vadd_eq_add]; module
      rw [← hsub]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ (-t) he_dir) hmem_k'
    exact collinear_insert_of_mem_affineSpan_pair hmem_k
  refine ⟨μ', ?_, isObtuseTriangle_iff_vertexCoeff.mpr ⟨hnc', k, hk'_neg⟩, ?_⟩
  · intro r
    by_cases hrk : r = k
    · subst hrk
      simp only [μ', Function.update_self, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht_nonneg, he_norm, mul_one]
      exact ht_lt_δ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · simp [μ', hrk, hδ]
  · intro a b hab ha_pos hb_pos
    have hak : a ≠ k := fun h ↦ by subst h; linarith
    have hbk : b ≠ k := fun h ↦ by subst h; linarith
    have ha_cases := eq_otherIndices_of_ne hak
    have hb_cases := eq_otherIndices_of_ne hbk
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · exact absurd rfl hab
    · exact hij'_ne
    · exact hij'_ne.symm
    · exact absurd rfl hab

/-- Every planar right triangle is a limit of planar obtuse triangles (Appendix B). -/
theorem exists_obtuse_near_of_isRightTriangle
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hright : IsRightTriangle μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ' : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖μ' i - μ i‖ < δ) ∧ IsObtuseTriangle μ' := by
  obtain ⟨hnc, k, hk_zero⟩ := isRightTriangle_iff_vertexCoeff.mp hright
  have hind : AffineIndependent ℝ μ := affineIndependent_iff_not_collinear.mpr hnc
  let i₀ := (otherIndices k).1
  let j₀ := (otherIndices k).2
  obtain ⟨hki, hkj, hij⟩ := ne_otherIndices k
  have hu1 : μ i₀ - μ k ≠ 0 := sub_ne_zero.mpr (hind.injective.ne hki.symm)
  have hu2 : μ j₀ - μ k ≠ 0 := sub_ne_zero.mpr (hind.injective.ne hkj.symm)
  let v : EuclideanSpace ℝ (Fin 2) := (μ i₀ - μ k) + (μ j₀ - μ k)
  let N : ℝ := ‖v‖ + 1
  let t : ℝ := min (1 / 4 : ℝ) (δ / (2 * N))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_lt_one : t < 1 := ht_le_quarter.trans_lt (by norm_num)
  let μ' := Function.update μ k (μ k + t • v)
  have hinner0 : ⟪μ i₀ - μ k, μ j₀ - μ k⟫ = 0 := by
    rw [← vertexCoeff_eq_inner μ hki hkj hij]; exact hk_zero
  have hinner0' : ⟪μ j₀ - μ k, μ i₀ - μ k⟫ = 0 := by
    rw [real_inner_comm]; exact hinner0
  have hk'_neg : vertexCoeff μ' k < 0 := by
    rw [vertexCoeff_eq_inner _ hki hkj hij]
    simp only [μ', Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm,
      Function.update_self]
    have hs1 : μ i₀ - (μ k + t • v) = (1 - t) • (μ i₀ - μ k) - t • (μ j₀ - μ k) := by
      dsimp only [v]; module
    have hs2 : μ j₀ - (μ k + t • v) = (1 - t) • (μ j₀ - μ k) - t • (μ i₀ - μ k) := by
      dsimp only [v]; module
    rw [hs1, hs2, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      hinner0, hinner0',
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [mul_zero, sub_zero, zero_sub]
    have hsq1 : 0 < ‖μ i₀ - μ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
    have hsq2 : 0 < ‖μ j₀ - μ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu2)
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt_one
    nlinarith [mul_pos h1t (mul_pos ht_pos hsq1), mul_pos ht_pos (mul_pos h1t hsq2)]
  have hnc' : ¬ Collinear ℝ (Set.range μ') := by
    intro hcol'
    apply hnc
    have hrange' : Set.range μ' = ({μ' k, μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        by_cases hrk : r = k
        · subst hrk; exact Or.inl rfl
        · rcases eq_otherIndices_of_ne hrk with rfl | rfl
          · exact Or.inr (Or.inl (by dsimp only [i₀]; simp [μ', hki.symm]))
          · exact Or.inr (Or.inr (by dsimp only [j₀]; simp [μ', hkj.symm]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨k, rfl⟩
        · exact ⟨i₀, by dsimp only [i₀]; simp [μ', hki.symm]⟩
        · exact ⟨j₀, by dsimp only [j₀]; simp [μ', hkj.symm]⟩
    have hrange : Set.range μ = ({μ k, μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        by_cases hrk : r = k
        · subst hrk; exact Or.inl rfl
        · rcases eq_otherIndices_of_ne hrk with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨k, rfl⟩
        · exact ⟨i₀, rfl⟩
        · exact ⟨j₀, rfl⟩
    rw [hrange'] at hcol'
    rw [hrange]
    have hne_ij : μ i₀ ≠ μ j₀ := hind.injective.ne hij
    have hmem_k' : μ' k ∈ affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hcol'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne_ij
    have hmem_i : μ i₀ ∈ affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
      left_mem_affineSpan_pair ℝ _ _
    have hmem_j : μ j₀ ∈ affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
      right_mem_affineSpan_pair ℝ _ _
    have hdir_v : v ∈ (affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      have h1 : μ j₀ -ᵥ μ i₀ ∈
          (affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
        AffineSubspace.vsub_mem_direction hmem_j hmem_i
      have h2 : μ' k -ᵥ μ i₀ ∈
          (affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
        AffineSubspace.vsub_mem_direction hmem_k' hmem_i
      have hcomb : (1 - 2 * t) • v = (μ j₀ -ᵥ μ i₀) - (2 : ℝ) • (μ' k -ᵥ μ i₀) := by
        simp only [μ', Function.update_self, vsub_eq_sub]; dsimp only [v]; module
      have hne_12t : (1 - 2 * t : ℝ) ≠ 0 := by linarith
      have hsub_mem : (μ j₀ -ᵥ μ i₀) - (2 : ℝ) • (μ' k -ᵥ μ i₀) ∈
          (affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
        Submodule.sub_mem _ h1 (Submodule.smul_mem _ (2 : ℝ) h2)
      rw [← hcomb] at hsub_mem
      simpa [hne_12t] using Submodule.smul_mem _ (1 - 2 * t)⁻¹ hsub_mem
    have hmem_k : μ k ∈ affineSpan ℝ ({μ i₀, μ j₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hsub : (-t) • v +ᵥ μ' k = μ k := by
        simp only [μ', Function.update_self, vadd_eq_add]; module
      rw [← hsub]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ (-t) hdir_v) hmem_k'
    exact collinear_insert_of_mem_affineSpan_pair hmem_k
  refine ⟨μ', ?_, isObtuseTriangle_iff_vertexCoeff.mpr ⟨hnc', k, hk'_neg⟩⟩
  intro r
  by_cases hrk : r = k
  · subst hrk
    simp only [μ', Function.update_self, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    have ht_le : t ≤ δ / (2 * N) := min_le_right _ _
    have htN : t * N < δ := by
      have hlt : t * N ≤ δ / 2 := by
        have h1 : t * (2 * N) ≤ δ := (le_div_iff₀ (by positivity)).mp ht_le
        linarith
      linarith
    have hnv : ‖v‖ ≤ N := by dsimp only [N]; linarith
    nlinarith [norm_nonneg v]
  · simp [μ', hrk, hδ]

private lemma exists_unit_collinear_coords
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hcol : Collinear ℝ (Set.range μ)) :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (s : Fin 3 → ℝ),
      ‖u‖ = 1 ∧ ∀ r, μ r = μ 0 + s r • u := by
  have hrange : Set.range μ = ({μ 0, μ 1, μ 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩; fin_cases r <;> simp
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  rw [hrange] at hcol
  by_cases h10 : μ 1 = μ 0
  · by_cases h20 : μ 2 = μ 0
    · refine ⟨EuclideanSpace.single 0 1, fun _ ↦ 0, by simp, fun r ↦ ?_⟩
      fin_cases r <;> simp [h10, h20]
    · have hnorm : 0 < ‖μ 2 - μ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h20)
      let u := ‖μ 2 - μ 0‖⁻¹ • (μ 2 - μ 0)
      refine ⟨u, ![0, 0, ‖μ 2 - μ 0‖], ?_, ?_⟩
      · simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
      · intro r
        fin_cases r
        · simp
        · simp [h10]
        · simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
  · have hnorm : 0 < ‖μ 1 - μ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h10)
    let u := ‖μ 1 - μ 0‖⁻¹ • (μ 1 - μ 0)
    have hmem2 : μ 2 ∈ affineSpan ℝ ({μ 0, μ 1} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm h10)
    obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem2
    rw [AffineMap.lineMap_apply_module] at ht₂
    have hline : μ 2 = μ 0 + (t₂ * ‖μ 1 - μ 0‖) • u := by
      calc μ 2 = (1 - t₂) • μ 0 + t₂ • μ 1 := ht₂.symm
        _ = μ 0 + t₂ • (μ 1 - μ 0) := by module
        _ = μ 0 + (t₂ * ‖μ 1 - μ 0‖) • u := by
            simp [u, smul_smul, mul_assoc, mul_inv_cancel₀ hnorm.ne']
    refine ⟨u, ![0, ‖μ 1 - μ 0‖, t₂ * ‖μ 1 - μ 0‖], ?_, ?_⟩
    · simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    · intro r
      fin_cases r
      · simp
      · simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
      · exact hline

private lemma exists_middle_of_three_distinct (s : Fin 3 → ℝ)
    (h01 : s 0 ≠ s 1) (h02 : s 0 ≠ s 2) (h12 : s 1 ≠ s 2) :
    ∃ k i₀ j₀ : Fin 3, k ≠ i₀ ∧ k ≠ j₀ ∧ i₀ ≠ j₀ ∧ s i₀ < s k ∧ s k < s j₀ := by
  rcases lt_or_gt_of_ne h01 with hlt01 | hgt01
  · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
    · exact ⟨1, 0, 2, by decide, by decide, by decide, hlt01, hlt12⟩
    · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
      · exact ⟨2, 0, 1, by decide, by decide, by decide, hlt02, hgt12⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, hgt02, hlt01⟩
  · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
    · exact ⟨0, 1, 2, by decide, by decide, by decide, hgt01, hlt02⟩
    · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
      · exact ⟨2, 1, 0, by decide, by decide, by decide, hlt12, hgt02⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, hgt12, hgt01⟩

/-- Every planar collinear triple of means (whether having three distinct points, two coinciding
points, or all three coinciding) is a limit of planar obtuse triangles (Appendix B). -/
theorem exists_obtuse_near_of_collinear
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hcol : Collinear ℝ (Set.range μ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ' : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖μ' i - μ i‖ < δ) ∧ IsObtuseTriangle μ' := by
  obtain ⟨u, s, hu_norm, hμ_eq⟩ := exists_unit_collinear_coords μ hcol
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu_sq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have huv_inner : ⟪u, v⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
    ring
  have hvu_inner : ⟪v, u⟫ = 0 := by
    rw [real_inner_comm]; exact huv_inner
  let s₀ : ℝ := s 0
  let s₁ : ℝ := if s 1 = s₀ then s 1 + δ / 4 else s 1
  let s₂ : ℝ :=
    if s 2 = s₀ ∨ s 2 = s₁ then
      (if s 2 + δ / 8 = s₀ ∨ s 2 + δ / 8 = s₁ then s 2 + δ / 4 else s 2 + δ / 8)
    else s 2
  let s' : Fin 3 → ℝ := ![s₀, s₁, s₂]
  have hs'_0 : s' 0 = s₀ := rfl
  have hs'_1 : s' 1 = s₁ := rfl
  have hs'_2 : s' 2 = s₂ := rfl
  have hs'_01 : s' 0 ≠ s' 1 := by
    rw [hs'_0, hs'_1]; dsimp only [s₁]
    split_ifs with h
    · linarith
    · exact Ne.symm h
  have hs'_02 : s' 0 ≠ s' 2 := by
    rw [hs'_0, hs'_2]; dsimp only [s₂]
    split_ifs with h1 h2
    · intro heq; rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> linarith
    · intro heq; apply h2; left; exact heq.symm
    · intro heq; apply h1; left; exact heq.symm
  have hs'_12 : s' 1 ≠ s' 2 := by
    rw [hs'_1, hs'_2]; dsimp only [s₂]
    split_ifs with h1 h2
    · intro heq; rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> linarith
    · intro heq; apply h2; right; exact heq.symm
    · intro heq; apply h1; right; exact heq.symm
  have hs'_diff : ∀ r, |s' r - s r| ≤ δ / 4 := by
    intro r
    fin_cases r
    · change |s' 0 - s 0| ≤ δ / 4
      rw [hs'_0]; dsimp only [s₀]; rw [sub_self, abs_zero]; positivity
    · change |s' 1 - s 1| ≤ δ / 4
      rw [hs'_1]; dsimp only [s₁]
      split_ifs
      · ring_nf; rw [abs_of_pos (by positivity)]
      · rw [sub_self, abs_zero]; positivity
    · change |s' 2 - s 2| ≤ δ / 4
      rw [hs'_2]; dsimp only [s₂]
      split_ifs
      · ring_nf; rw [abs_of_pos (by positivity)]
      · ring_nf; rw [abs_of_pos (by positivity)]; linarith
      · rw [sub_self, abs_zero]; positivity
  obtain ⟨k, i₀, j₀, hki, hkj, hij, hlt_ik, hlt_kj⟩ :=
    exists_middle_of_three_distinct s' hs'_01 hs'_02 hs'_12
  let prod : ℝ := (s' i₀ - s' k) * (s' j₀ - s' k)
  have hprod_neg : prod < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt_ik) (sub_pos.mpr hlt_kj)
  let ε : ℝ := min (δ / 4) (√(-prod) / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hδ (by norm_num))
    (half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hprod_neg)))
  have hε_sq_lt : ε ^ 2 < -prod := by
    have h1 : ε ≤ √(-prod) / 2 := min_le_right _ _
    have h2 : ε ^ 2 ≤ (√(-prod) / 2) ^ 2 := sq_le_sq.mpr
      (by
        rw [abs_of_pos hε_pos,
          abs_of_pos (half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hprod_neg)))]
        exact h1)
    have h3 : (√(-prod) / 2) ^ 2 = -prod / 4 := by
      rw [div_pow, Real.sq_sqrt (neg_nonneg.mpr hprod_neg.le)]; norm_num
    linarith [neg_pos.mpr hprod_neg]
  let μ' : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ μ 0 + s' r • u + (if r = k then ε • v else 0)
  have hdiff_ik : μ' i₀ - μ' k = (s' i₀ - s' k) • u - ε • v := by
    simp only [μ', hki.symm, ↓reduceIte]; module
  have hdiff_jk : μ' j₀ - μ' k = (s' j₀ - s' k) • u - ε • v := by
    simp only [μ', hkj.symm, ↓reduceIte]; module
  have hinner_ijk : ⟪μ' i₀ - μ' k, μ' j₀ - μ' k⟫ = prod + ε ^ 2 := by
    rw [hdiff_ik, hdiff_jk, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hv_norm, huv_inner, hvu_inner]
    simp only [one_pow, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
    dsimp only [prod]; ring
  have hnorm_ik : ‖μ' i₀ - μ' k‖ ^ 2 = (s' i₀ - s' k) ^ 2 + ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hdiff_ik, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hv_norm, huv_inner, hvu_inner]
    simp only [one_pow, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
    ring
  have hnorm_jk : ‖μ' j₀ - μ' k‖ ^ 2 = (s' j₀ - s' k) ^ 2 + ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hdiff_jk, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hv_norm, huv_inner, hvu_inner]
    simp only [one_pow, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
    ring
  have hk'_neg : vertexCoeff μ' k < 0 := by
    rw [vertexCoeff_eq_inner _ hki hkj hij, hinner_ijk]; linarith
  have hk'_eq : vertexCoeff μ' k = prod + ε ^ 2 := by
    rw [vertexCoeff_eq_inner _ hki hkj hij, hinner_ijk]
  have hi'_eq : vertexCoeff μ' i₀ = (s' i₀ - s' k) ^ 2 - prod := by
    have h := vertexCoeff_add_vertexCoeff μ' hki.symm
    linarith [hnorm_ik, hk'_eq]
  have hj'_eq : vertexCoeff μ' j₀ = (s' j₀ - s' k) ^ 2 - prod := by
    have h := vertexCoeff_add_vertexCoeff μ' hkj.symm
    linarith [hnorm_jk, hk'_eq]
  have hnc' : ¬ Collinear ℝ (Set.range μ') := by
    rw [← gramCyclicSum_vertexCoeff_pos_iff, gramCyclicSum_perm hki hkj hij,
      hk'_eq, hi'_eq, hj'_eq]
    have hid : (prod + ε ^ 2) * ((s' i₀ - s' k) ^ 2 - prod) +
        ((s' i₀ - s' k) ^ 2 - prod) * ((s' j₀ - s' k) ^ 2 - prod) +
        ((s' j₀ - s' k) ^ 2 - prod) * (prod + ε ^ 2) =
        ε ^ 2 * (s' i₀ - s' j₀) ^ 2 := by
      dsimp only [prod]; ring
    rw [hid]
    have hdiff_ne : s' i₀ - s' j₀ ≠ 0 := by linarith
    positivity
  refine ⟨μ', ?_, isObtuseTriangle_iff_vertexCoeff.mpr ⟨hnc', k, hk'_neg⟩⟩
  intro r
  have hsub : μ' r - μ r = (s' r - s r) • u + (if r = k then ε • v else 0) := by
    rw [hμ_eq r]; dsimp only [μ']; module
  rw [hsub]
  calc ‖(s' r - s r) • u + (if r = k then ε • v else 0)‖
      ≤ ‖(s' r - s r) • u‖ + ‖if r = k then ε • v else 0‖ := norm_add_le _ _
    _ ≤ δ / 4 + δ / 4 := by
        refine add_le_add ?_ ?_
        · rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]; exact hs'_diff r
        · split_ifs
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hv_norm, mul_one]
            exact min_le_left _ _
          · rw [norm_zero]; positivity
    _ < δ := by linarith

end PlanarGeometryPerturbations

/-! ### 2. Unconditional Planar Mode Bounds Across All Triangle Classes -/

section PlanarBounds

/-- Every planar obtuse-triangle isotropic mixture has at most $3$ modes (without genericity
assumptions). -/
theorem ncard_modes_le_three_planar_of_isObtuseTriangle
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hobt : IsObtuseTriangle μ) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 3 := by
  obtain ⟨δ₁, hδ₁_pos, hpers⟩ := exists_delta_modes_persistence μ hw zero_lt_one
  obtain ⟨μ', hμ'_near, hobt', hdistinct_a⟩ :=
    exists_obtuse_distinct_pos_vertexCoeff_near μ hobt hδ₁_pos
  obtain ⟨w', hw'_pos, hw'_near, hnondeg, hdiag, hdistinct_η⟩ :=
    exists_generic_weight_perturbation (vertexCoeff μ') hw hδ₁_pos
  have hgen : ∀ i j, i ≠ j → 0 < vertexCoeff μ' i → 0 < vertexCoeff μ' j →
      vertexCoeff μ' i ≠ vertexCoeff μ' j ∧
        coordBarrier (vertexCoeff μ' i) (w' i) ≠ coordBarrier (vertexCoeff μ' j) (w' j) :=
    fun i j hij hai haj ↦ ⟨hdistinct_a i j hij hai haj, hdistinct_η i j hij hai haj⟩
  have hle_pert : (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤
      (modes (homoscedasticThreeMixture 1 μ' w')).ncard :=
    (hpers μ' w' hμ'_near hw'_near).2.2
  exact hle_pert.trans
    (ncard_modes_le_three_of_obtuse_generic μ' hw'_pos hobt' hnondeg hdiag hgen)

/-- Every planar acute-triangle isotropic mixture has at most $4$ modes (without genericity
assumptions). -/
theorem ncard_modes_le_four_planar_of_isAcuteTriangle
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hacute : IsAcuteTriangle μ) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 4 := by
  obtain ⟨δ₁, hδ₁_pos, hpers⟩ := exists_delta_modes_persistence μ hw zero_lt_one
  obtain ⟨μ', hμ'_near, hacute', hinj_a⟩ :=
    exists_acute_distinct_vertexCoeff_near μ hacute hδ₁_pos
  obtain ⟨w', hw'_pos, hw'_near, hnondeg, hdiag, hdistinct_η⟩ :=
    exists_generic_weight_perturbation (vertexCoeff μ') hw hδ₁_pos
  have ha' : ∀ r, 0 < vertexCoeff μ' r := isAcuteTriangle_iff_vertexCoeff.mp hacute'
  have hinj_η : Function.Injective (fun r ↦ coordBarrier (vertexCoeff μ' r) (w' r)) := by
    intro i j heq
    by_contra hij
    exact hdistinct_η i j hij (ha' i) (ha' j) heq
  have hle_pert : (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤
      (modes (homoscedasticThreeMixture 1 μ' w')).ncard :=
    (hpers μ' w' hμ'_near hw'_near).2.2
  exact hle_pert.trans
    (ncard_modes_le_four_of_acute_generic μ' hw'_pos hacute' hnondeg hdiag hinj_a hinj_η)

/-- Every planar right-triangle isotropic mixture has at most $3$ modes (by approximation by
obtuse triangles). -/
theorem ncard_modes_le_three_planar_of_isRightTriangle
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hright : IsRightTriangle μ) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 3 := by
  obtain ⟨δ₁, hδ₁_pos, hpers⟩ := exists_delta_modes_persistence μ hw zero_lt_one
  obtain ⟨μ', hμ'_near, hobt'⟩ := exists_obtuse_near_of_isRightTriangle μ hright hδ₁_pos
  have hle_pert : (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤
      (modes (homoscedasticThreeMixture 1 μ' w)).ncard :=
    (hpers μ' w hμ'_near (fun i ↦ by simp [hδ₁_pos])).2.2
  exact hle_pert.trans (ncard_modes_le_three_planar_of_isObtuseTriangle μ' hw hobt')

/-- Every planar collinear isotropic mixture has at most $3$ modes (by approximation by obtuse
triangles). -/
theorem ncard_modes_le_three_planar_of_collinear
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hcol : Collinear ℝ (Set.range μ)) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 3 := by
  obtain ⟨δ₁, hδ₁_pos, hpers⟩ := exists_delta_modes_persistence μ hw zero_lt_one
  obtain ⟨μ', hμ'_near, hobt'⟩ := exists_obtuse_near_of_collinear μ hcol hδ₁_pos
  have hle_pert : (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤
      (modes (homoscedasticThreeMixture 1 μ' w)).ncard :=
    (hpers μ' w hμ'_near (fun i ↦ by simp [hδ₁_pos])).2.2
  exact hle_pert.trans (ncard_modes_le_three_planar_of_isObtuseTriangle μ' hw hobt')

/-- Every planar isotropic three-component Gaussian mixture has at most $4$ modes. -/
theorem ncard_modes_le_four_planar
    (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 4 := by
  rcases collinear_or_right_or_obtuse_or_acute μ with hcol | hright | hobt | hacute
  · exact (ncard_modes_le_three_planar_of_collinear μ hw hcol).trans (by decide)
  · exact (ncard_modes_le_three_planar_of_isRightTriangle μ hw hright).trans (by decide)
  · exact (ncard_modes_le_three_planar_of_isObtuseTriangle μ hw hobt).trans (by decide)
  · exact ncard_modes_le_four_planar_of_isAcuteTriangle μ hw hacute

end PlanarBounds

/-! ### 3. Main Theorem (Theorem 1) and Dimension Reduction (Corollary 2) -/

section MainResults

/-- **Corollary 2 (Dimension reduction)**: for every $d \ge 2$ and every
symmetric positive-definite covariance $S \in \mathbb{R}^{d \times d}$:
1. every mixture $f(x) = \sum_{i=0}^2 w_i \varphi_S(x - \mu_i)$ with positive weights $w_i > 0$
   has finitely many modes and at most $4$ modes, and the bound $4$ is attained;
2. if the whitened means $S^{-1/2}\mu_i$ form an obtuse triangle, form a right triangle, or are
   collinear, then $f$ has at most $3$ modes, and the bound $3$ is attained in each of these three
   geometric classes. -/
theorem dimension_reduction_three_gaussian_modes {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (∀ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (modes (homoscedasticThreeMixture S μ w)).Finite ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard ≤ 4) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsAcuteTriangle (whitenedMeans S μ) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 4) ∧
    (∀ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (IsObtuseTriangle (whitenedMeans S μ) ∨
        IsRightTriangle (whitenedMeans S μ) ∨
        Collinear ℝ (Set.range (whitenedMeans S μ))) →
      (modes (homoscedasticThreeMixture S μ w)).ncard ≤ 3) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsObtuseTriangle (whitenedMeans S μ) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 3) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsRightTriangle (whitenedMeans S μ) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 3) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      Collinear ℝ (Set.range (whitenedMeans S μ)) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 3) := by
  have hall : ∀ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (modes (homoscedasticThreeMixture S μ w)).Finite ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard ≤ 4 := by
    intro μ w hw _
    refine ⟨finite_modes_homoscedasticThreeMixture hS μ hw, ?_⟩
    obtain ⟨ν₂, _, _, hncard, _, _, _, _⟩ := exists_planar_reduction_modes hd hS μ hw
    rw [hncard]
    exact ncard_modes_le_four_planar ν₂ hw
  have hthree : ∀ (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (IsObtuseTriangle (whitenedMeans S μ) ∨
        IsRightTriangle (whitenedMeans S μ) ∨
        Collinear ℝ (Set.range (whitenedMeans S μ))) →
      (modes (homoscedasticThreeMixture S μ w)).ncard ≤ 3 := by
    intro μ w hw _ hgeom
    obtain ⟨ν₂, _, _, hncard, hcol_iff, hright_iff, hobt_iff, _⟩ :=
      exists_planar_reduction_modes hd hS μ hw
    rw [hncard]
    rcases hgeom with hobt | hright | hcol
    · exact ncard_modes_le_three_planar_of_isObtuseTriangle ν₂ hw (hobt_iff.mpr hobt)
    · exact ncard_modes_le_three_planar_of_isRightTriangle ν₂ hw (hright_iff.mpr hright)
    · exact ncard_modes_le_three_planar_of_collinear ν₂ hw (hcol_iff.mpr hcol)
  refine ⟨hall, ?_, hthree, ?_, ?_, ?_⟩
  · let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (equilateralMeans i))
    obtain ⟨hacute, hge4⟩ := four_le_ncard_modes_equilateral_highDim hd hS
    obtain ⟨hfin, hle4⟩ :=
      hall μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights
    exact ⟨μ, uniformThreeWeights, uniformThreeWeights_pos, sum_uniformThreeWeights, hacute,
      le_antisymm hle4 (hge4 hfin)⟩
  · let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (obtuseSeparatedMeans i))
    obtain ⟨hobt, hge3⟩ := three_le_ncard_modes_obtuse_highDim hd hS
    have hfin := (hall μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights).1
    have hle3 := hthree μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights
      (Or.inl hobt)
    exact ⟨μ, uniformThreeWeights, uniformThreeWeights_pos, sum_uniformThreeWeights, hobt,
      le_antisymm hle3 (hge3 hfin)⟩
  · let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (rightSeparatedMeans i))
    obtain ⟨hright, hge3⟩ := three_le_ncard_modes_right_highDim hd hS
    have hfin := (hall μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights).1
    have hle3 := hthree μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights
      (Or.inr (Or.inl hright))
    exact ⟨μ, uniformThreeWeights, uniformThreeWeights_pos, sum_uniformThreeWeights, hright,
      le_antisymm hle3 (hge3 hfin)⟩
  · let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (collinearSeparatedMeans i))
    obtain ⟨hcol, hge3⟩ := three_le_ncard_modes_collinear_highDim hd hS
    have hfin := (hall μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights).1
    have hle3 := hthree μ uniformThreeWeights uniformThreeWeights_pos sum_uniformThreeWeights
      (Or.inr (Or.inr hcol))
    exact ⟨μ, uniformThreeWeights, uniformThreeWeights_pos, sum_uniformThreeWeights, hcol,
      le_antisymm hle3 (hge3 hfin)⟩

/-- **Theorem 1 (Main planar theorem)**: for every symmetric positive-definite
covariance $S \in \mathbb{R}^{2 \times 2}$:
1. every planar three-component Gaussian mixture $f(x) = \sum_{i=0}^2 w_i \varphi_S(x - \mu_i)$
   with positive weights $w_i > 0$ and $\sum_i w_i = 1$ has finitely many modes and at most $4$
   modes, and the bound $4$ is sharp;
2. if the whitened means $S^{-1/2}\mu_i$ form an obtuse triangle, form a right triangle, or are
   collinear, then $f$ has at most $3$ modes, and the bound $3$ is sharp in each of these three
   geometric classes. -/
theorem main_planar_three_gaussian_modes
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    (∀ (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (modes (homoscedasticThreeMixture S μ w)).Finite ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard ≤ 4) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsAcuteTriangle (whitenedMeans S μ) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 4) ∧
    (∀ (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (IsObtuseTriangle (whitenedMeans S μ) ∨
        IsRightTriangle (whitenedMeans S μ) ∨
        Collinear ℝ (Set.range (whitenedMeans S μ))) →
      (modes (homoscedasticThreeMixture S μ w)).ncard ≤ 3) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsObtuseTriangle (whitenedMeans S μ) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 3) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsRightTriangle (whitenedMeans S μ) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 3) ∧
    (∃ (μ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      Collinear ℝ (Set.range (whitenedMeans S μ)) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard = 3) :=
  dimension_reduction_three_gaussian_modes le_rfl hS

end MainResults

end Papers.arxiv_2610_15369

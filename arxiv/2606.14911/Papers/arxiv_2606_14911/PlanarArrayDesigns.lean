module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangpu Guo, Xiang-Gen Xia, "Moving Target
   SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part
   II: Two Subarray Designs", arXiv:2606.14911 (v1), https://arxiv.org/abs/2606.14911v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14911.CommonScaling
public import Papers.arxiv_2606_14911.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of Planar Array Designs Under Platform and Spacing Constraints

This module formalizes Section IV-B (`part2.tex:910–1211`) of Guo and Xia (`arXiv:2606.14911v1`),
comparing four representative planar array architectures on a common
$95 \times 95$ planar platform with minimum inter-element Euclidean spacing $5$:

1. **Example 3**: a non-separable common-scaling two-subarray
   design with generator matrices $\mathbf{M}_1 = \begin{pmatrix} 46 & -33 \\ 0 & 2 \end{pmatrix}$
   and $\mathbf{M}_2 = \begin{pmatrix} 51 & -10 \\ -1 & 2 \end{pmatrix}$, $161$ elements in
   $[0, 91]^2$, least common right multiple $\mathbf{R} = \begin{pmatrix} 4 & 0 \\ 20 & 92
   \end{pmatrix}$, unambiguous range determinant $(R\lambda)^2 / 23$, and noiseless error bound
   $R\lambda / 184$.
2. **Example 4**: a uniform square planar array
   $\mathbf{M} = 5\mathbf{I}$ with $\alpha = 19/5$, $361$ elements in $[0, 90]^2$, unambiguous
   range determinant $(R\lambda)^2 / 25$, and noiseless error bound $R\lambda / 190$.
3. **Example 5**: a separable common-scaling two-subarray design
   with diagonal generator matrices $\mathbf{M}_1 = \mathrm{diag}(5, 20)$ and
   $\mathbf{M}_2 = \mathrm{diag}(20, 5)$, $175$ elements in $[0, 95]^2$, unambiguous range
   determinant $(R\lambda)^2 / 25$, and noiseless error bound $R\lambda / 200$.
4. **Example 6**: a pair of orthogonal one-dimensional arrays along the
   $x$- and $z$-axes with $37$ elements in $[0, 90]^2$ and noiseless error bound $R\lambda / 190$.
5. **Comparison theorems (Sections IV-B1–IV-B3)**: strict unambiguous range volume advantage of
   the non-separable design over all diagonal designs with spacing $\ge 5$, noiseless error bound
   ordering, and antenna element count ordering.

## Main declarations

- `Papers.arxiv_2606_14911.ex3M₁`, `Papers.arxiv_2606_14911.ex3M₂`,
  `Papers.arxiv_2606_14911.ex3N₁`, `Papers.arxiv_2606_14911.ex3N₂`,
  `Papers.arxiv_2606_14911.ex3R`, `Papers.arxiv_2606_14911.ex3Array₁`,
  `Papers.arxiv_2606_14911.ex3Array₂`, `Papers.arxiv_2606_14911.ex3_isLcrm`,
  `Papers.arxiv_2606_14911.ex3_range_det`, `Papers.arxiv_2606_14911.ex3Array_min_spacing`:
  Example 3 non-separable planar array design.
- `Papers.arxiv_2606_14911.ex4M`, `Papers.arxiv_2606_14911.ex4N`,
  `Papers.arxiv_2606_14911.ex4Array`: Example 4 uniform planar array design.
- `Papers.arxiv_2606_14911.ex5M₁`, `Papers.arxiv_2606_14911.ex5M₂`,
  `Papers.arxiv_2606_14911.ex5N₁`, `Papers.arxiv_2606_14911.ex5N₂`,
  `Papers.arxiv_2606_14911.ex5R`, `Papers.arxiv_2606_14911.ex5Array₁`,
  `Papers.arxiv_2606_14911.ex5Array₂`, `Papers.arxiv_2606_14911.ex5_isLcrm`:
  Example 5 separable common-scaling planar array design.
- `Papers.arxiv_2606_14911.ex6ArrayX`, `Papers.arxiv_2606_14911.ex6ArrayZ`:
  Example 6 pair of one-dimensional arrays.
- `Papers.arxiv_2606_14911.ex3_range_det_gt_separable`,
  `Papers.arxiv_2606_14911.min_det_diagonal_spacing_five`,
  `Papers.arxiv_2606_14911.design_noiseless_error_ordering`,
  `Papers.arxiv_2606_14911.design_antenna_count_ordering`,
  `Papers.arxiv_2606_14911.ex5_boundary_wraparound_counterexample`,
  `Papers.arxiv_2606_14911.ex5_boundary_wraparound_decoder_failure`,
  `Papers.arxiv_2606_14911.ex5_noisy_recovery_instantiation`:
  Section IV-B1/B2/B3 comparisons, Theorem 2 boundary counterexample, and noisy recovery witness.

## Source correspondence

- `part2.tex`: Section IV-B (`part2.tex:910–1211`), including Examples 3–6
  (`part2.tex:958–1136`) and Eq. (60)–(71).

## Formalization Notes

- Theorem 2 (`part2.tex:616–625`) omits an interior non-wraparound condition on
  $\mathbf{f}^{\mathrm{int}}$ relative to $\mathcal{N}(\mathbf{R}_f)$;
  `ex5_boundary_wraparound_counterexample` and `ex5_boundary_wraparound_decoder_failure` exhibit
  a boundary counterexample on Example 5.
-/

public section

namespace Papers.arxiv_2606_14911

open Matrix

section SpacingHelpers

private theorem five_le_planarDist_of_sq_ge {p q : Fin 2 → ℤ}
    (h : 25 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  rw [planarDist_def]
  have hreal : (25 : ℝ) ≤ (intVecToReal p 0 - intVecToReal q 0) ^ 2 +
      (intVecToReal p 1 - intVecToReal q 1) ^ 2 := by
    simp only [intVecToReal_apply]
    exact_mod_cast h
  have hsq : (5 : ℝ) ^ 2 ≤ (intVecToReal p 0 - intVecToReal q 0) ^ 2 +
      (intVecToReal p 1 - intVecToReal q 1) ^ 2 := by
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private theorem five_le_planarDist_of_five_dvd {p q : Fin 2 → ℤ}
    (h0 : 5 ∣ p 0 - q 0) (h1 : 5 ∣ p 1 - q 1) (hpq : p ≠ q) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  apply five_le_planarDist_of_sq_ge
  rcases h0 with ⟨k₀, hk₀⟩
  rcases h1 with ⟨k₁, hk₁⟩
  have hne : k₀ ≠ 0 ∨ k₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    fin_cases i <;> simp <;> omega
  rw [hk₀, hk₁]
  have hsq : 1 ≤ k₀ ^ 2 + k₁ ^ 2 := by
    rcases hne with h0' | h1'
    · rcases (by omega : k₀ ≤ -1 ∨ 1 ≤ k₀) with hneg | hpos <;> nlinarith [sq_nonneg k₁]
    · rcases (by omega : k₁ ≤ -1 ∨ 1 ≤ k₁) with hneg | hpos <;> nlinarith [sq_nonneg k₀]
  nlinarith

private theorem linearPair_injective {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (fun u : ℤ × ℤ ↦ (![a * u.1, b * u.2] : Fin 2 → ℤ)) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext
  · exact mul_left_cancel₀ ha h0
  · exact mul_left_cancel₀ hb h1

end SpacingHelpers

section ExampleThreeNonSeparable

/-- First non-separable subarray generator matrix $\mathbf{M}_1 = \begin{pmatrix} 46 & -33 \\
0 & 2 \end{pmatrix}$ in Example 3. -/
@[nolint defsWithUnderscore]
def ex3M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![46, -33; 0, 2]

/-- Second non-separable subarray generator matrix $\mathbf{M}_2 = \begin{pmatrix} 51 & -10 \\
-1 & 2 \end{pmatrix}$ in Example 3. -/
@[nolint defsWithUnderscore]
def ex3M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![51, -10; -1, 2]

/-- First integer matrix modulus $\mathbf{N}_1 = \begin{pmatrix} 2 & 0 \\ 33 & 46 \end{pmatrix}$
in Example 3. -/
@[nolint defsWithUnderscore]
def ex3N₁ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 33, 46]

/-- Second integer matrix modulus $\mathbf{N}_2 = \begin{pmatrix} 2 & 1 \\ 10 & 51 \end{pmatrix}$
in Example 3. -/
@[nolint defsWithUnderscore]
def ex3N₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 10, 51]

/-- Least common right multiple $\mathbf{R} = 4 \begin{pmatrix} 1 & 0 \\ 5 & 23 \end{pmatrix} =
\begin{pmatrix} 4 & 0 \\ 20 & 92 \end{pmatrix}$ in Example 3. -/
@[nolint defsWithUnderscore]
def ex3R : Matrix (Fin 2) (Fin 2) ℤ := !![4, 0; 20, 92]

/-- First physical subarray in Example 3: $92$ elements in
$[0, 91]^2$ on the lattice $\mathcal{L}(\mathbf{M}_1)$. -/
@[nolint defsWithUnderscore]
def ex3Array₁ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 2 ×ˢ Finset.Ico (0 : ℤ) 46).image
    (fun u : ℤ × ℤ ↦ ![(46 * u.1 - 33 * u.2) % 92, 2 * u.2])

/-- Second physical subarray in Example 3: $92$ elements in
$[0, 91]^2$ on the lattice $\mathcal{L}(\mathbf{M}_2)$. -/
@[nolint defsWithUnderscore]
def ex3Array₂ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 2 ×ˢ Finset.Ico (0 : ℤ) 46).image
    (fun u : ℤ × ℤ ↦ ![(41 * u.1 - 10 * u.2) % 92, u.1 + 2 * u.2])

theorem ex3M₁_det : ex3M₁.det = 92 := by
  rw [ex3M₁, Matrix.det_fin_two]
  norm_num

theorem ex3M₂_det : ex3M₂.det = 92 := by
  rw [ex3M₂, Matrix.det_fin_two]
  norm_num

theorem ex3_subarrayModulus_one : subarrayModulus 1 ex3M₁ = ex3N₁.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex3M₁, ex3N₁]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem ex3_subarrayModulus_two : subarrayModulus 1 ex3M₂ = ex3N₂.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex3M₂, ex3N₂]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Common scaling factor $\beta_1 = \beta_2 = \frac{R\lambda}{92}$ in Example 3
(`part2.tex:976–978`, Eq. (60)). -/
theorem ex3_scalingFactor (R lam : ℝ) : scalingFactor 1 R lam ex3M₁ = R * lam / 92 := by
  rw [scalingFactor_def, ex3M₁_det]
  ring

theorem ex3_scalingFactor_two (R lam : ℝ) : scalingFactor 1 R lam ex3M₂ = R * lam / 92 := by
  rw [scalingFactor_def, ex3M₂_det]
  ring

theorem ex3_commonScalingCondition (R lam : ℝ) :
    CommonScalingCondition 1 1 R lam ex3M₁ ex3M₂ := by
  rw [commonScalingCondition_def, ex3_scalingFactor, ex3_scalingFactor_two]

theorem ex3R_det : ex3R.det = 368 := by
  rw [ex3R, Matrix.det_fin_two]
  norm_num

/-- Verification that $\mathbf{R} = \begin{pmatrix} 4 & 0 \\ 20 & 92 \end{pmatrix}$ is a least
common right multiple of $\mathbf{N}_1$ and $\mathbf{N}_2$. -/
theorem ex3_isLcrm : IsLcrm ex3N₁ ex3N₂ ex3R := by
  simp only [isLcrm_def, leftMatrixDvd_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex3R_det]
    decide
  · refine ⟨!![2, 0; -1, 2], ?_⟩
    ext i j
    rw [ex3R, ex3N₁]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨!![2, -1; 0, 2], ?_⟩
    ext i j
    rw [ex3R, ex3N₂]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro M ⟨Q₁, rfl⟩ ⟨Q₂, hQ₂⟩
    refine ⟨!![2 * (Q₁ 0 0 - Q₂ 0 0) - Q₁ 1 0, 2 * (Q₁ 0 1 - Q₂ 0 1) - Q₁ 1 1;
        Q₁ 0 0 - Q₂ 0 0, Q₁ 0 1 - Q₂ 0 1], ?_⟩
    have h00 := congrFun (congrFun hQ₂ 0) 0
    have h01 := congrFun (congrFun hQ₂ 0) 1
    have h10 := congrFun (congrFun hQ₂ 1) 0
    have h11 := congrFun (congrFun hQ₂ 1) 1
    simp only [ex3N₁, ex3N₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex3R, ex3N₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      omega

/-- Unambiguous range determinant $|\det(\beta \mathbf{R})| = \frac{(R\lambda)^2}{23}$ in
Example 3 (`part2.tex:1007–1018`, Eq. (62); `part2.tex:1163`). -/
theorem ex3_range_det (R lam : ℝ) :
    ((R * lam / 92) • ex3R.map Int.cast).det = (R * lam) ^ 2 / 23 := by
  have hdet : (ex3R.map Int.cast).det = (368 : ℝ) := by
    rw [ex3R, Matrix.det_fin_two]
    norm_num
  rw [Matrix.det_smul, Fintype.card_fin, hdet]
  ring

theorem ex3Array₁_card : ex3Array₁.card = 92 := by
  rw [ex3Array₁, Finset.card_image_of_injOn, Finset.card_product]
  · simp
  · intro a ha b hb h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at ha hb
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have ha2 : a.2 = b.2 := by omega
    rw [ha2] at h0
    ext <;> omega

theorem ex3Array₂_card : ex3Array₂.card = 92 := by
  rw [ex3Array₂, Finset.card_image_of_injOn, Finset.card_product]
  · simp
  · intro a ha b hb h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at ha hb
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext <;> omega

private theorem ex3Array_inter_eq :
    ex3Array₁ ∩ ex3Array₂ =
      (Finset.Ico (0 : ℤ) 23).image (fun k : ℤ ↦ ![(-20 * k) % 92, 4 * k]) := by
  ext p
  simp only [ex3Array₁, ex3Array₂, Finset.mem_inter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl⟩, ⟨b₁, b₂, ⟨hb₁, hb₂⟩, hp⟩⟩
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    refine ⟨a₂ / 2, ⟨by omega, by omega⟩, ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, ⟨hk₀, hk₂₃⟩, rfl⟩
    refine ⟨⟨k % 2, 2 * k, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩,
      ⟨0, 2 * k, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp <;> omega
    · ext i; fin_cases i <;> simp <;> omega

theorem ex3Array_inter_card : (ex3Array₁ ∩ ex3Array₂).card = 23 := by
  have hinj : Function.Injective (fun k : ℤ ↦ (![(-20 * k) % 92, 4 * k] : Fin 2 → ℤ)) := by
    intro a b h
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    omega
  rw [ex3Array_inter_eq, Finset.card_image_of_injective _ hinj]
  simp

/-- The non-separable planar array in Example 3 has $92 + 92 - 23 = 161$ elements. -/
theorem ex3Array_union_card : (ex3Array₁ ∪ ex3Array₂).card = 161 := by
  have h := Finset.card_union_add_card_inter ex3Array₁ ex3Array₂
  rw [ex3Array₁_card, ex3Array₂_card, ex3Array_inter_card] at h
  omega

/-- Every antenna element in `ex3Array₁ ∪ ex3Array₂` lies in the $91 \times 91$ occupied region
$[0, 91]^2 \subseteq [0, 95]^2$ (Example 3, line 960). -/
theorem ex3Array_mem_bounds {p : Fin 2 → ℤ} (hp : p ∈ ex3Array₁ ∪ ex3Array₂) :
    0 ≤ p 0 ∧ p 0 ≤ 91 ∧ 0 ≤ p 1 ∧ p 1 ≤ 91 := by
  simp only [Finset.mem_union, ex3Array₁, ex3Array₂, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl⟩ | ⟨b₁, b₂, ⟨hb₁, hb₂⟩, rfl⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    omega

theorem ex3Array₁_subset_lattice :
    ∀ p ∈ ex3Array₁, p ∈ intLatticeSet !![46, -33; 0, 2] := by
  intro p hp
  simp only [ex3Array₁, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨u₁, u₂, _, rfl⟩
  rw [mem_intLatticeSet_iff]
  refine ⟨![u₁ - 2 * ((46 * u₁ - 33 * u₂) / 92), u₂], ?_⟩
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one] <;>
    omega

theorem ex3Array₂_subset_lattice :
    ∀ p ∈ ex3Array₂, p ∈ intLatticeSet !![51, -10; -1, 2] := by
  intro p hp
  simp only [ex3Array₂, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨u₁, u₂, _, rfl⟩
  rw [mem_intLatticeSet_iff]
  refine ⟨![u₁ - 2 * ((41 * u₁ - 10 * u₂) / 92), u₁ + u₂ - ((41 * u₁ - 10 * u₂) / 92)], ?_⟩
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one] <;>
    omega

private theorem ex3_lattice_twentythree_dvd {v : Fin 2 → ℤ}
    (hv : v ∈ intLatticeSet !![46, -33; 0, 2] ∪ intLatticeSet !![51, -10; -1, 2]) :
    23 ∣ v 0 + 5 * v 1 := by
  rcases hv with hv₁ | hv₂
  · rw [mem_intLatticeSet_iff] at hv₁
    rcases hv₁ with ⟨m, rfl⟩
    refine ⟨2 * m 0 - m 1, ?_⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [mem_intLatticeSet_iff] at hv₂
    rcases hv₂ with ⟨m, rfl⟩
    refine ⟨2 * m 0, ?_⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Any two distinct points in $\mathcal{L}(\mathbf{M}_1) \cup \mathcal{L}(\mathbf{M}_2)$ have
Euclidean spacing at least $5$. -/
theorem ex3_lattice_min_spacing {p q : Fin 2 → ℤ}
    (hp : p ∈ intLatticeSet !![46, -33; 0, 2] ∪ intLatticeSet !![51, -10; -1, 2])
    (hq : q ∈ intLatticeSet !![46, -33; 0, 2] ∪ intLatticeSet !![51, -10; -1, 2])
    (hpq : p ≠ q) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  apply five_le_planarDist_of_sq_ge
  have hp23 := ex3_lattice_twentythree_dvd hp
  have hq23 := ex3_lattice_twentythree_dvd hq
  by_contra hlt
  push Not at hlt
  have h0b : -4 ≤ p 0 - q 0 ∧ p 0 - q 0 ≤ 4 := by
    have : (p 0 - q 0) ^ 2 ≤ 24 := by nlinarith [sq_nonneg (p 1 - q 1)]
    constructor <;> nlinarith
  have h1b : -4 ≤ p 1 - q 1 ∧ p 1 - q 1 ≤ 4 := by
    have : (p 1 - q 1) ^ 2 ≤ 24 := by nlinarith [sq_nonneg (p 0 - q 0)]
    constructor <;> nlinarith
  have hdvd : 23 ∣ (p 0 - q 0) + 5 * (p 1 - q 1) := by
    have hid : (p 0 - q 0) + 5 * (p 1 - q 1) = (p 0 + 5 * p 1) - (q 0 + 5 * q 1) := by ring
    rw [hid]
    exact dvd_sub hp23 hq23
  rcases hdvd with ⟨k, hk⟩
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have hcases : (p 0 - q 0 = 0 ∧ p 1 - q 1 = 0) ∨
      (p 0 - q 0 = 3 ∧ p 1 - q 1 = 4) ∨
      (p 0 - q 0 = -3 ∧ p 1 - q 1 = -4) := by
    rcases hk_cases with rfl | rfl | rfl <;> omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · apply hpq
    ext i
    fin_cases i <;> simp <;> omega
  · nlinarith
  · nlinarith

/-- Distinct antenna elements in Example 3 satisfy the minimum Euclidean spacing requirement
$5$ (Example 3, line 961). -/
theorem ex3Array_min_spacing {p q : Fin 2 → ℤ}
    (hp : p ∈ ex3Array₁ ∪ ex3Array₂) (hq : q ∈ ex3Array₁ ∪ ex3Array₂) (hpq : p ≠ q) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  refine ex3_lattice_min_spacing ?_ ?_ hpq
  · rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact Or.inl (ex3Array₁_subset_lattice p hp₁)
    · exact Or.inr (ex3Array₂_subset_lattice p hp₂)
  · rcases Finset.mem_union.mp hq with hq₁ | hq₂
    · exact Or.inl (ex3Array₁_subset_lattice q hq₁)
    · exact Or.inr (ex3Array₂_subset_lattice q hq₂)

/-- Noiseless reconstruction error bound $\frac{|\beta|}{2} = \frac{R\lambda}{184}$ in
Example 3 (`part2.tex:1021–1027`, Eq. (63)). -/
theorem ex3_noiseless_error_bound {R lam : ℝ} (hRlam : 0 < R * lam) :
    |scalingFactor 1 R lam ex3M₁| / 2 = R * lam / 184 := by
  rw [ex3_scalingFactor, abs_of_pos (by linarith)]
  ring

end ExampleThreeNonSeparable

section ExampleFourUniformPlanar

/-- Uniform planar array generator matrix $\mathbf{M} = 5\mathbf{I}$ in Example 4. -/
@[nolint defsWithUnderscore]
def ex4M : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 5]

/-- Uniform planar array integer modulus $\mathbf{N} = 19\mathbf{I}$ for $\alpha = 19/5$ in
Example 4. -/
@[nolint defsWithUnderscore]
def ex4N : Matrix (Fin 2) (Fin 2) ℤ := !![19, 0; 0, 19]

/-- Uniform planar array element set $\{0, 5, \dots, 90\}^2$ of $361$ antennas in Example 4. -/
@[nolint defsWithUnderscore]
def ex4Array : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 19 ×ˢ Finset.Ico (0 : ℤ) 19).image (fun p : ℤ × ℤ ↦ ![5 * p.1, 5 * p.2])

theorem ex4M_det : ex4M.det = 25 := by
  rw [ex4M, Matrix.det_fin_two]
  norm_num

theorem ex4_subarrayModulus : subarrayModulus (19 / 5) ex4M = ex4N.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex4M, ex4N]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem ex4_scalingFactor (R lam : ℝ) : scalingFactor (19 / 5) R lam ex4M = R * lam / 95 := by
  rw [scalingFactor_def, ex4M_det]
  ring

theorem ex4_range_matrix (R lam : ℝ) :
    (scalingFactor (19 / 5) R lam ex4M) • ex4N.map Int.cast =
      (R * lam / 5) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [ex4_scalingFactor]
  ext i j
  rw [ex4N]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem ex4_range_det (R lam : ℝ) :
    ((R * lam / 5) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (R * lam) ^ 2 / 25 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
  ring

theorem ex4Array_card : ex4Array.card = 361 := by
  rw [ex4Array, Finset.card_image_of_injective _ (linearPair_injective (by decide) (by decide)),
    Finset.card_product]
  simp

theorem ex4Array_mem_bounds {p : Fin 2 → ℤ} (hp : p ∈ ex4Array) :
    0 ≤ p 0 ∧ p 0 ≤ 90 ∧ 0 ≤ p 1 ∧ p 1 ≤ 90 := by
  simp only [ex4Array, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨a₀, a₁, ⟨ha₀, ha₁⟩, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

theorem ex4Array_min_spacing {p q : Fin 2 → ℤ}
    (hp : p ∈ ex4Array) (hq : q ∈ ex4Array) (hpq : p ≠ q) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  simp only [ex4Array, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists] at hp hq
  rcases hp with ⟨a₀, a₁, _, rfl⟩
  rcases hq with ⟨b₀, b₁, _, rfl⟩
  refine five_le_planarDist_of_five_dvd ⟨a₀ - b₀, ?_⟩ ⟨a₁ - b₁, ?_⟩ hpq
  · simp only [Matrix.cons_val_zero]; ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

theorem ex4_noiseless_error_bound {R lam : ℝ} (hRlam : 0 < R * lam) :
    |scalingFactor (19 / 5) R lam ex4M| / 2 = R * lam / 190 := by
  rw [ex4_scalingFactor, abs_of_pos (by linarith)]
  ring

end ExampleFourUniformPlanar

section ExampleFiveSeparablePlanar

/-- First diagonal generator matrix $\mathbf{M}_1 = \mathrm{diag}(5, 20)$ in Example 5. -/
@[nolint defsWithUnderscore]
def ex5M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 20]

/-- Second diagonal generator matrix $\mathbf{M}_2 = \mathrm{diag}(20, 5)$ in Example 5. -/
@[nolint defsWithUnderscore]
def ex5M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![20, 0; 0, 5]

/-- First diagonal modulus $\mathbf{N}_1 = \mathrm{diag}(20, 5)$ in Example 5. -/
@[nolint defsWithUnderscore]
def ex5N₁ : Matrix (Fin 2) (Fin 2) ℤ := !![20, 0; 0, 5]

/-- Second diagonal modulus $\mathbf{N}_2 = \mathrm{diag}(5, 20)$ in Example 5. -/
@[nolint defsWithUnderscore]
def ex5N₂ : Matrix (Fin 2) (Fin 2) ℤ := !![5, 0; 0, 20]

/-- Least common right multiple $\mathbf{R} = 20\mathbf{I}$ in Example 5. -/
@[nolint defsWithUnderscore]
def ex5R : Matrix (Fin 2) (Fin 2) ℤ := !![20, 0; 0, 20]

/-- First physical subarray in Example 5: $20 \times 5 = 100$
elements on $\{0, 5, \dots, 95\} \times \{0, 20, \dots, 80\}$. -/
@[nolint defsWithUnderscore]
def ex5Array₁ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 5).image (fun p : ℤ × ℤ ↦ ![5 * p.1, 20 * p.2])

/-- Second physical subarray in Example 5: $5 \times 20 = 100$
elements on $\{0, 20, \dots, 80\} \times \{0, 5, \dots, 95\}$. -/
@[nolint defsWithUnderscore]
def ex5Array₂ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 5 ×ˢ Finset.Ico (0 : ℤ) 20).image (fun p : ℤ × ℤ ↦ ![20 * p.1, 5 * p.2])

theorem ex5M₁_det : ex5M₁.det = 100 := by
  rw [ex5M₁, Matrix.det_fin_two]
  norm_num

theorem ex5M₂_det : ex5M₂.det = 100 := by
  rw [ex5M₂, Matrix.det_fin_two]
  norm_num

theorem ex5_subarrayModulus_one : subarrayModulus 1 ex5M₁ = ex5N₁.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex5M₁, ex5N₁]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem ex5_subarrayModulus_two : subarrayModulus 1 ex5M₂ = ex5N₂.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex5M₂, ex5N₂]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem ex5_scalingFactor (R lam : ℝ) : scalingFactor 1 R lam ex5M₁ = R * lam / 100 := by
  rw [scalingFactor_def, ex5M₁_det]
  ring

theorem ex5_scalingFactor_two (R lam : ℝ) : scalingFactor 1 R lam ex5M₂ = R * lam / 100 := by
  rw [scalingFactor_def, ex5M₂_det]
  ring

theorem ex5_commonScalingCondition (R lam : ℝ) :
    CommonScalingCondition 1 1 R lam ex5M₁ ex5M₂ := by
  rw [commonScalingCondition_def, ex5_scalingFactor, ex5_scalingFactor_two]

theorem ex5_isLcrm : IsLcrm ex5N₁ ex5N₂ ex5R := by
  simp only [isLcrm_def, leftMatrixDvd_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex5R, Matrix.det_fin_two]
    decide
  · refine ⟨!![1, 0; 0, 4], ?_⟩
    ext i j
    rw [ex5R, ex5N₁]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨!![4, 0; 0, 1], ?_⟩
    ext i j
    rw [ex5R, ex5N₂]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro M ⟨Q₁, rfl⟩ ⟨Q₂, hQ₂⟩
    refine ⟨!![Q₁ 0 0, Q₁ 0 1; Q₂ 1 0, Q₂ 1 1], ?_⟩
    have h10 := congrFun (congrFun hQ₂ 1) 0
    have h11 := congrFun (congrFun hQ₂ 1) 1
    simp only [ex5N₁, ex5N₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex5R, ex5N₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      omega

theorem ex5_range_matrix (R lam : ℝ) :
    (scalingFactor 1 R lam ex5M₁) • ex5R.map Int.cast =
      (R * lam / 5) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [ex5_scalingFactor]
  ext i j
  rw [ex5R]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem ex5_range_det (R lam : ℝ) :
    ((R * lam / 5) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (R * lam) ^ 2 / 25 :=
  ex4_range_det R lam

theorem ex5Array₁_card : ex5Array₁.card = 100 := by
  rw [ex5Array₁, Finset.card_image_of_injective _ (linearPair_injective (by decide) (by decide)),
    Finset.card_product]
  simp

theorem ex5Array₂_card : ex5Array₂.card = 100 := by
  rw [ex5Array₂, Finset.card_image_of_injective _ (linearPair_injective (by decide) (by decide)),
    Finset.card_product]
  simp

private theorem ex5Array_inter_eq :
    ex5Array₁ ∩ ex5Array₂ =
      (Finset.Ico (0 : ℤ) 5 ×ˢ Finset.Ico (0 : ℤ) 5).image
        (fun p : ℤ × ℤ ↦ ![20 * p.1, 20 * p.2]) := by
  ext p
  simp only [ex5Array₁, ex5Array₂, Finset.mem_inter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨⟨a₀, a₁, ⟨ha₀, ha₁⟩, rfl⟩, ⟨b₀, b₁, ⟨hb₀, hb₁⟩, hp⟩⟩
    have h0 := congrFun hp 0
    simp only [Matrix.cons_val_zero] at h0
    refine ⟨b₀, a₁, ⟨hb₀, ha₁⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0]
  · rintro ⟨u₀, u₁, ⟨hu₀, hu₁⟩, rfl⟩
    refine ⟨⟨4 * u₀, u₁, ⟨by omega, hu₁⟩, ?_⟩, ⟨u₀, 4 * u₁, ⟨hu₀, by omega⟩, ?_⟩⟩
    · ext i; fin_cases i <;> simp; ring
    · ext i; fin_cases i <;> simp; ring

theorem ex5Array_inter_card : (ex5Array₁ ∩ ex5Array₂).card = 25 := by
  rw [ex5Array_inter_eq,
    Finset.card_image_of_injective _ (linearPair_injective (by decide) (by decide)),
    Finset.card_product]
  simp

/-- The separable planar array in Example 5 has $100 + 100 - 25 = 175$ elements. -/
theorem ex5Array_union_card : (ex5Array₁ ∪ ex5Array₂).card = 175 := by
  have h := Finset.card_union_add_card_inter ex5Array₁ ex5Array₂
  rw [ex5Array₁_card, ex5Array₂_card, ex5Array_inter_card] at h
  omega

theorem ex5Array_mem_bounds {p : Fin 2 → ℤ} (hp : p ∈ ex5Array₁ ∪ ex5Array₂) :
    0 ≤ p 0 ∧ p 0 ≤ 95 ∧ 0 ≤ p 1 ∧ p 1 ≤ 95 := by
  simp only [Finset.mem_union, ex5Array₁, ex5Array₂, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨a₀, a₁, ⟨ha₀, ha₁⟩, rfl⟩ | ⟨b₀, b₁, ⟨hb₀, hb₁⟩, rfl⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    omega

private theorem ex5Array_five_dvd_coords {p : Fin 2 → ℤ} (hp : p ∈ ex5Array₁ ∪ ex5Array₂) :
    5 ∣ p 0 ∧ 5 ∣ p 1 := by
  simp only [Finset.mem_union, ex5Array₁, ex5Array₂, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨a₀, a₁, _, rfl⟩ | ⟨b₀, b₁, _, rfl⟩
  · refine ⟨⟨a₀, ?_⟩, ⟨4 * a₁, ?_⟩⟩
    · simp only [Matrix.cons_val_zero]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · refine ⟨⟨4 * b₀, ?_⟩, ⟨b₁, ?_⟩⟩
    · simp only [Matrix.cons_val_zero]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem ex5Array_min_spacing {p q : Fin 2 → ℤ}
    (hp : p ∈ ex5Array₁ ∪ ex5Array₂) (hq : q ∈ ex5Array₁ ∪ ex5Array₂) (hpq : p ≠ q) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  have hp5 := ex5Array_five_dvd_coords hp
  have hq5 := ex5Array_five_dvd_coords hq
  exact five_le_planarDist_of_five_dvd (dvd_sub hp5.1 hq5.1) (dvd_sub hp5.2 hq5.2) hpq

theorem ex5_noiseless_error_bound {R lam : ℝ} (hRlam : 0 < R * lam) :
    |scalingFactor 1 R lam ex5M₁| / 2 = R * lam / 200 := by
  rw [ex5_scalingFactor, abs_of_pos (by linarith)]
  ring

end ExampleFiveSeparablePlanar

section ExampleSixTwoOneDArrays

/-- Horizontal one-dimensional array $\{0, 5, \dots, 90\} \times \{0\}$ of $19$ elements in
Example 6. -/
@[nolint defsWithUnderscore]
def ex6ArrayX : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 19).image (fun i : ℤ ↦ ![5 * i, 0])

/-- Vertical one-dimensional array $\{0\} \times \{0, 5, \dots, 90\}$ of $19$ elements in
Example 6. -/
@[nolint defsWithUnderscore]
def ex6ArrayZ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 19).image (fun i : ℤ ↦ ![0, 5 * i])

theorem ex6ArrayX_card : ex6ArrayX.card = 19 := by
  have hinj : Function.Injective (fun i : ℤ ↦ (![5 * i, 0] : Fin 2 → ℤ)) := by
    intro a b h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    omega
  rw [ex6ArrayX, Finset.card_image_of_injective _ hinj]
  simp

theorem ex6ArrayZ_card : ex6ArrayZ.card = 19 := by
  have hinj : Function.Injective (fun i : ℤ ↦ (![0, 5 * i] : Fin 2 → ℤ)) := by
    intro a b h
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    omega
  rw [ex6ArrayZ, Finset.card_image_of_injective _ hinj]
  simp

private theorem ex6Array_inter_eq : ex6ArrayX ∩ ex6ArrayZ = {![0, 0]} := by
  ext p
  simp only [ex6ArrayX, ex6ArrayZ, Finset.mem_inter, Finset.mem_image, Finset.mem_Ico,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, _, rfl⟩, ⟨b, _, hp⟩⟩
    have h0 := congrFun hp 0
    simp only [Matrix.cons_val_zero] at h0
    ext i
    fin_cases i <;> simp; omega
  · rintro rfl
    exact ⟨⟨0, by omega, by simp⟩, ⟨0, by omega, by simp⟩⟩

theorem ex6Array_inter_card : (ex6ArrayX ∩ ex6ArrayZ).card = 1 := by
  rw [ex6Array_inter_eq, Finset.card_singleton]

/-- The pair of orthogonal one-dimensional arrays in Example 6 contains $19 + 19 - 1 = 37$
elements (`part2.tex:1116–1120`, Example 6). -/
theorem ex6Array_union_card : (ex6ArrayX ∪ ex6ArrayZ).card = 37 := by
  have h := Finset.card_union_add_card_inter ex6ArrayX ex6ArrayZ
  rw [ex6ArrayX_card, ex6ArrayZ_card, ex6Array_inter_card] at h
  omega

theorem ex6Array_mem_bounds {p : Fin 2 → ℤ} (hp : p ∈ ex6ArrayX ∪ ex6ArrayZ) :
    0 ≤ p 0 ∧ p 0 ≤ 90 ∧ 0 ≤ p 1 ∧ p 1 ≤ 90 := by
  simp only [Finset.mem_union, ex6ArrayX, ex6ArrayZ, Finset.mem_image, Finset.mem_Ico] at hp
  rcases hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    omega

private theorem ex6Array_five_dvd_coords {p : Fin 2 → ℤ} (hp : p ∈ ex6ArrayX ∪ ex6ArrayZ) :
    5 ∣ p 0 ∧ 5 ∣ p 1 := by
  simp only [Finset.mem_union, ex6ArrayX, ex6ArrayZ, Finset.mem_image, Finset.mem_Ico] at hp
  rcases hp with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · exact ⟨⟨a, by simp⟩, ⟨0, by simp⟩⟩
  · exact ⟨⟨0, by simp⟩, ⟨b, by simp⟩⟩

theorem ex6Array_min_spacing {p q : Fin 2 → ℤ}
    (hp : p ∈ ex6ArrayX ∪ ex6ArrayZ) (hq : q ∈ ex6ArrayX ∪ ex6ArrayZ) (hpq : p ≠ q) :
    5 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  have hp5 := ex6Array_five_dvd_coords hp
  have hq5 := ex6Array_five_dvd_coords hq
  exact five_le_planarDist_of_five_dvd (dvd_sub hp5.1 hq5.1) (dvd_sub hp5.2 hq5.2) hpq

theorem ex6_noiseless_error_bound {R lam : ℝ} (hRlam : 0 < R * lam) :
    |R * lam / 95| / 2 = R * lam / 190 := by
  rw [abs_of_pos (by linarith)]
  ring

end ExampleSixTwoOneDArrays

section PlanarDesignComparisons

/-- **Unambiguous range volume comparison** (Section IV-B1, line 1163): for $R\lambda > 0$,
the non-separable planar array design achieves a strictly larger unambiguous range determinant
$\frac{(R\lambda)^2}{23}$ than the $\frac{(R\lambda)^2}{25}$ shared by all three separable
designs. -/
theorem ex3_range_det_gt_separable {R lam : ℝ} (hRlam : 0 < R * lam) :
    (R * lam) ^ 2 / 25 < (R * lam) ^ 2 / 23 :=
  div_lt_div_of_pos_left (sq_pos_of_pos hRlam) (by norm_num) (by norm_num)

/-- **Minimum determinant of separable designs with spacing $5$** (Section IV-B1, line 1170):
any diagonal integer generator matrix $\mathrm{diag}(d_1, d_2)$ whose horizontal and vertical
spacings satisfy $|d_1| \ge 5$ and $|d_2| \ge 5$ has $|\det(\mathrm{diag}(d_1, d_2))| \ge 25$. -/
theorem min_det_diagonal_spacing_five {d₁ d₂ : ℤ} (hd₁ : 5 ≤ |d₁|) (hd₂ : 5 ≤ |d₂|) :
    25 ≤ |(!![d₁, 0; 0, d₂] : Matrix (Fin 2) (Fin 2) ℤ).det| := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, sub_zero, abs_mul]
  nlinarith [abs_nonneg d₁, abs_nonneg d₂]

/-- **Noiseless reconstruction error bound ordering** (Section IV-B2, lines 1176–1192): for
$R\lambda > 0$, the separable common-scaling design ($\frac{R\lambda}{200}$) achieves the
smallest bound, followed by the uniform planar and pair-of-1D designs ($\frac{R\lambda}{190}$),
followed by the non-separable common-scaling design ($\frac{R\lambda}{184}$). -/
theorem design_noiseless_error_ordering {R lam : ℝ} (hRlam : 0 < R * lam) :
    R * lam / 200 < R * lam / 190 ∧ R * lam / 190 < R * lam / 184 :=
  ⟨div_lt_div_of_pos_left hRlam (by norm_num) (by norm_num),
   div_lt_div_of_pos_left hRlam (by norm_num) (by norm_num)⟩

/-- **Antenna element count ordering** (Section IV-B3, lines 1200–1211): across the four
designs under the $95 \times 95$ platform and minimum spacing $5$ constraints, the element counts
satisfy $37 < 161 < 175 < 361$. -/
theorem design_antenna_count_ordering :
    (ex6ArrayX ∪ ex6ArrayZ).card < (ex3Array₁ ∪ ex3Array₂).card ∧
      (ex3Array₁ ∪ ex3Array₂).card < (ex5Array₁ ∪ ex5Array₂).card ∧
      (ex5Array₁ ∪ ex5Array₂).card < ex4Array.card := by
  rw [ex6Array_union_card, ex3Array_union_card, ex5Array_union_card, ex4Array_card]
  decide

/-- End-to-end instantiation of Theorem 1 on the
non-separable planar array design of Example 3. -/
theorem ex3_noiseless_recovery_instantiation {R lam : ℝ} (hRlam : 0 < R * lam)
    (g : Fin 2 → ℝ) {r₁ r₂ : Fin 2 → ℤ}
    (hfInt : vecRound (freqVec 1 R lam ex3M₁ g) ∈ fpdIntSet ex3R)
    (hcong₁ : MatrixCongruent ex3N₁ (vecRound (freqVec 1 R lam ex3M₁ g)) r₁)
    (hcong₂ : MatrixCongruent ex3N₂ (vecRound (freqVec 1 R lam ex3M₂ g)) r₂) :
    let fInt := vecRound (freqVec 1 R lam ex3M₁ g)
    exactMdcrtDecode ex3N₁ ex3N₂ ex3R r₁ r₂ = fInt ∧
      ‖(R * lam / 92) • intVecToReal fInt - g‖ ≤ R * lam / 184 := by
  dsimp only
  have h1M₁ : (1 : ℝ) * ex3M₁.det ≠ 0 := by rw [ex3M₁_det]; norm_num
  rcases common_scaling_noiseless_recovery (ex3_commonScalingCondition R lam) h1M₁ hRlam.ne'
    ex3_isLcrm g hfInt hcong₁ hcong₂ with ⟨hdec, _, herr⟩
  rw [ex3_noiseless_error_bound hRlam, ex3_scalingFactor] at herr
  exact ⟨hdec, herr⟩

/-- End-to-end instantiation of Theorem 1 on the
separable planar array design of Example 5. -/
theorem ex5_noiseless_recovery_instantiation {R lam : ℝ} (hRlam : 0 < R * lam)
    (g : Fin 2 → ℝ) {r₁ r₂ : Fin 2 → ℤ}
    (hfInt : vecRound (freqVec 1 R lam ex5M₁ g) ∈ fpdIntSet ex5R)
    (hcong₁ : MatrixCongruent ex5N₁ (vecRound (freqVec 1 R lam ex5M₁ g)) r₁)
    (hcong₂ : MatrixCongruent ex5N₂ (vecRound (freqVec 1 R lam ex5M₂ g)) r₂) :
    let fInt := vecRound (freqVec 1 R lam ex5M₁ g)
    exactMdcrtDecode ex5N₁ ex5N₂ ex5R r₁ r₂ = fInt ∧
      ‖(R * lam / 100) • intVecToReal fInt - g‖ ≤ R * lam / 200 := by
  dsimp only
  have h1M₁ : (1 : ℝ) * ex5M₁.det ≠ 0 := by rw [ex5M₁_det]; norm_num
  rcases common_scaling_noiseless_recovery (ex5_commonScalingCondition R lam) h1M₁ hRlam.ne'
    ex5_isLcrm g hfInt hcong₁ hcong₂ with ⟨hdec, _, herr⟩
  rw [ex5_noiseless_error_bound hRlam, ex5_scalingFactor] at herr
  exact ⟨hdec, herr⟩

/-- Greatest common left divisor $\mathbf{G}_f = 5\mathbf{I}$ of $\mathbf{N}_1 =
\mathrm{diag}(20, 5)$ and $\mathbf{N}_2 = \mathrm{diag}(5, 20)$ in Example 5. -/
@[nolint defsWithUnderscore]
def ex5G : Matrix (Fin 2) (Fin 2) ℤ := !![5, 0; 0, 5]

/-- Verification that $\mathbf{G}_f = 5\mathbf{I}$ is a $\mathrm{gcld}$ of `ex5N₁` and `ex5N₂`. -/
theorem ex5_isGcld : IsGcld ex5N₁ ex5N₂ ex5G := by
  rw [isGcld_def, leftMatrixDvd_def, leftMatrixDvd_def]
  refine ⟨?_, ⟨!![4, 0; 0, 1], ?_⟩, ⟨!![1, 0; 0, 4], ?_⟩, fun D hD₁ hD₂ ↦ ?_⟩
  · rw [ex5G, Matrix.det_fin_two]
    norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [leftMatrixDvd_def] at hD₁ hD₂ ⊢
    rcases hD₁ with ⟨Q₁, hQ₁⟩
    rcases hD₂ with ⟨Q₂, hQ₂⟩
    refine ⟨Q₁ * !![0, 0; 0, 1] + Q₂ * !![1, 0; 0, 0], ?_⟩
    have hbez : ex5G = ex5N₁ * !![0, 0; 0, 1] + ex5N₂ * !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hbez, hQ₁, hQ₂, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Minimum nonzero lattice $\ell_\infty$-distance $\lambda_{\mathcal{L}(5\mathbf{I})} = 5$. -/
theorem ex5_minLatticeLinfDist : minLatticeLinfDist ex5G = 5 := by
  rw [minLatticeLinfDist_def]
  have hmem5 : (5 : ℝ) ∈ {r : ℝ | ∃ v ∈ intLatticeSet ex5G, v ≠ 0 ∧ r = ‖intVecToReal v‖} := by
    refine ⟨ex5G *ᵥ ![1, 0], (mem_intLatticeSet_iff).mpr ⟨![1, 0], rfl⟩, ?_, ?_⟩
    · intro h0
      have h00 := congr_fun h0 0
      simp only [ex5G, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h00
      omega
    · have hvec : ex5G *ᵥ (![1, 0] : Fin 2 → ℤ) = ![5, 0] := by
        ext i; fin_cases i <;> decide
      rw [hvec]
      refine le_antisymm ?_
        ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr fun i ↦ ?_)
      · have h0 := norm_le_pi_norm (intVecToReal (![5, 0] : Fin 2 → ℤ)) 0
        simpa [intVecToReal_apply] using h0
      · fin_cases i <;> simp [intVecToReal_apply]
  refine le_antisymm (csInf_le ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩ hmem5) ?_
  refine le_csInf ⟨5, hmem5⟩ ?_
  rintro r ⟨v, hv, hv0, rfl⟩
  rcases (mem_intLatticeSet_iff).mp hv with ⟨m, rfl⟩
  have hm0 : m ≠ 0 := fun hm ↦ hv0 (by rw [hm, mulVec_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm0
  have h5 : (5 : ℝ) ≤ ‖intVecToReal (ex5G *ᵥ m) i‖ := by
    rw [intVecToReal_apply, Real.norm_eq_abs]
    have hvi : (ex5G *ᵥ m) i = 5 * m i := by
      fin_cases i <;>
        simp [ex5G, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    rw [hvi, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hmi1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hi
    nlinarith
  exact h5.trans (norm_le_pi_norm (intVecToReal (ex5G *ᵥ m)) i)

/-- **Boundary wrap-around counterexample for Theorem 2** (`part2.tex:616–625`):
on Example 5 (`ex5N₁`, `ex5N₂`, `ex5R`, `ex5G`), the boundary vector $\mathbf{f}^{\mathrm{int}} =
[0, 0]^\top \in \mathcal{N}(\mathbf{R}_f)$ and noise $\Delta\mathbf{r}_1 = [-1, 0]^\top$,
$\Delta\mathbf{r}_2 = [0, 0]^\top$ satisfy $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty = 1 <
\frac{5}{4} = \frac{\Lambda_f}{4}$, yet $\mathbf{f}^{\mathrm{int}} + \Delta\mathbf{r}_1 =
[-1, 0]^\top \notin \mathcal{N}(\mathbf{R}_f)$ wraps modulo $\mathbf{R}_f$ to $[19, 0]^\top \in
\mathcal{N}(\mathbf{R}_f)$, which produces the exact same noisy remainders modulo
$(\mathbf{N}_1, \mathbf{N}_2)$ as $([-1, 0]^\top, [0, 0]^\top)$ under perturbation
$([0, 0]^\top, [1, 0]^\top)$ of norm $1 < \frac{5}{4}$ while lying at $\ell_\infty$-distance
$19 > 1$ from $[0, 0]^\top$. -/
theorem ex5_boundary_wraparound_counterexample :
    let f₀ : Fin 2 → ℤ := ![0, 0]
    let fAlt : Fin 2 → ℤ := ![19, 0]
    let dr₁ : Fin 2 → ℤ := ![-1, 0]
    let dr₂ : Fin 2 → ℤ := ![0, 0]
    f₀ ∈ fpdIntSet ex5R ∧
      fAlt ∈ fpdIntSet ex5R ∧
      max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ = 1 ∧
      max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ < minLatticeLinfDist ex5G / 4 ∧
      f₀ + dr₁ ∉ fpdIntSet ex5R ∧
      MatrixCongruent ex5N₁ fAlt (f₀ + dr₁) ∧
      MatrixCongruent ex5N₂ fAlt (f₀ + dr₁) ∧
      ‖intVecToReal fAlt - intVecToReal f₀‖ = 19 := by
  dsimp only
  have hf₀_mem : (![0, 0] : Fin 2 → ℤ) ∈ fpdIntSet ex5R := by
    rw [mem_fpdIntSet_iff]
    refine ⟨![0, 0], fun i ↦ by fin_cases i <;> simp, ?_⟩
    ext i; fin_cases i <;> simp [ex5R, mulVec, dotProduct, Fin.sum_univ_two]
  have hfAlt_mem : (![19, 0] : Fin 2 → ℤ) ∈ fpdIntSet ex5R := by
    rw [mem_fpdIntSet_iff]
    refine ⟨![(19 : ℝ) / 20, 0], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    ext i; fin_cases i <;>
      simp [ex5R, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]; norm_num
  have hdr₁ : ‖intVecToReal (![-1, 0] : Fin 2 → ℤ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [intVecToReal_apply]
    · have h0 := norm_le_pi_norm (intVecToReal (![-1, 0] : Fin 2 → ℤ)) 0
      simpa [intVecToReal_apply] using h0
  have hdr₂ : ‖intVecToReal (![0, 0] : Fin 2 → ℤ)‖ = 0 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ ?_) (norm_nonneg _)
    fin_cases i <;> simp [intVecToReal_apply]
  have hmax :
      max ‖intVecToReal (![-1, 0] : Fin 2 → ℤ)‖ ‖intVecToReal (![0, 0] : Fin 2 → ℤ)‖ = 1 := by
    rw [hdr₁, hdr₂]
    norm_num
  have hnowrap : (![0, 0] : Fin 2 → ℤ) + ![-1, 0] ∉ fpdIntSet ex5R := by
    rw [mem_fpdIntSet_iff]
    rintro ⟨x, hx, hkx⟩
    have h0 := congr_fun hkx 0
    simp [intVecToReal_apply, ex5R, mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hx0 := (hx 0).1
    linarith
  have hc1 : MatrixCongruent ex5N₁ ![19, 0] ((![0, 0] : Fin 2 → ℤ) + ![-1, 0]) := by
    rw [matrixCongruent_def]
    refine ⟨![1, 0], ?_⟩
    ext i; fin_cases i <;> decide
  have hc2 : MatrixCongruent ex5N₂ ![19, 0] ((![0, 0] : Fin 2 → ℤ) + ![-1, 0]) := by
    rw [matrixCongruent_def]
    refine ⟨![4, 0], ?_⟩
    ext i; fin_cases i <;> decide
  have hdist : ‖intVecToReal (![19, 0] : Fin 2 → ℤ) - intVecToReal (![0, 0] : Fin 2 → ℤ)‖ = 19 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [intVecToReal_apply]
    · have h0 := norm_le_pi_norm
        (intVecToReal (![19, 0] : Fin 2 → ℤ) - intVecToReal (![0, 0] : Fin 2 → ℤ)) 0
      simpa [intVecToReal_apply] using h0
  refine ⟨hf₀_mem, hfAlt_mem, hmax, ?_, hnowrap, hc1, hc2, hdist⟩
  rw [hmax, ex5_minLatticeLinfDist]
  norm_num

/-- Explicit decoder failure and modular indistinguishability in the Theorem 2 boundary
counterexample on Example 5: `robustMdcrtDecode` outputs $[19, 0]^\top$ at distance $19 > 1$
from $[0, 0]^\top$, and $[19, 0]^\top$ matches $([-1, 0]^\top, [0, 0]^\top)$ modulo
$(\mathbf{N}_1, \mathbf{N}_2)$ under perturbation $([0, 0]^\top, [1, 0]^\top)$. -/
theorem ex5_boundary_wraparound_decoder_failure :
    let f₀ : Fin 2 → ℤ := ![0, 0]
    let fAlt : Fin 2 → ℤ := ![19, 0]
    let dr₁ : Fin 2 → ℤ := ![-1, 0]
    let dr₂ : Fin 2 → ℤ := ![0, 0]
    robustMdcrtDecode ex5N₁ ex5N₂ ex5R ex5G (0 + dr₁) (0 + dr₂) = fAlt ∧
      ‖intVecToReal (robustMdcrtDecode ex5N₁ ex5N₂ ex5R ex5G (0 + dr₁) (0 + dr₂)) -
          intVecToReal f₀‖ = 19 ∧
      MatrixCongruent ex5N₁ (fAlt + ![0, 0]) (0 + dr₁) ∧
      MatrixCongruent ex5N₂ (fAlt + ![1, 0]) (0 + dr₂) := by
  dsimp only
  rcases ex5_boundary_wraparound_counterexample with
    ⟨_, hfAlt, _, hnoise, _, _, _, hdist⟩
  have hdec :
      robustMdcrtDecode ex5N₁ ex5N₂ ex5R ex5G ((0 : Fin 2 → ℤ) + ![-1, 0])
        ((0 : Fin 2 → ℤ) + ![0, 0]) = ![19, 0] := by
    have h0 : ((0 : Fin 2 → ℤ) + ![0, 0]) - ((0 : Fin 2 → ℤ) + ![-1, 0]) = ![1, 0] := by
      ext i; fin_cases i <;> decide
    have hnorm1 : ‖intVecToReal (![1, 0] : Fin 2 → ℤ) - intVecToReal (0 : Fin 2 → ℤ)‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [intVecToReal_apply]
      · have hi := norm_le_pi_norm (intVecToReal (![1, 0] : Fin 2 → ℤ) - intVecToReal 0) 0
        simpa [intVecToReal_apply] using hi
    have hnear : ∃ u ∈ intLatticeSet ex5G,
        ‖intVecToReal (((0 : Fin 2 → ℤ) + ![0, 0]) - ((0 : Fin 2 → ℤ) + ![-1, 0])) -
          intVecToReal u‖ < minLatticeLinfDist ex5G / 2 := by
      refine ⟨0, zero_mem_intLatticeSet ex5G, ?_⟩
      rw [h0, hnorm1, ex5_minLatticeLinfDist]
      norm_num
    have hspec := Classical.choose_spec hnear
    have hu0 : Classical.choose hnear = 0 := by
      by_contra hne
      have hge := dist_ge_minLatticeLinfDist_of_ne hspec.1 (zero_mem_intLatticeSet ex5G) hne
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (intVecToReal (Classical.choose hnear))
        (intVecToReal (((0 : Fin 2 → ℤ) + ![0, 0]) - ((0 : Fin 2 → ℤ) + ![-1, 0])))
        (intVecToReal 0)
      rw [norm_sub_rev (intVecToReal (Classical.choose hnear))
        (intVecToReal (((0 : Fin 2 → ℤ) + ![0, 0]) - ((0 : Fin 2 → ℤ) + ![-1, 0])))] at htri
      have hsub : ‖intVecToReal (((0 : Fin 2 → ℤ) + ![0, 0]) - ((0 : Fin 2 → ℤ) + ![-1, 0])) -
          intVecToReal 0‖ = 1 := by rw [h0, hnorm1]
      linarith [hspec.2, ex5_minLatticeLinfDist]
    set c := Classical.choose ((mem_intLatticeSet_iff).mp hspec.1)
    have hcspec : Classical.choose hnear = ex5G *ᵥ c :=
      Classical.choose_spec ((mem_intLatticeSet_iff).mp hspec.1)
    have hc0 : c = 0 := by
      have h0c := congr_fun hcspec 0
      have h1c := congr_fun hcspec 1
      rw [hu0] at h0c h1c
      simp [ex5G, mulVec, dotProduct, Fin.sum_univ_two] at h0c h1c
      ext i
      fin_cases i
      · simpa using h0c
      · simpa using h1c
    rw [robustMdcrtDecode_def, dite_eq_left ex5_isGcld]
    rw [dite_eq_left hnear]
    change fpdRemainder ex5R
      (((0 : Fin 2 → ℤ) + ![-1, 0]) +
        ex5N₁ *ᵥ (Classical.choose (exists_bezout_of_isGcld ex5_isGcld) *ᵥ c)) = ![19, 0]
    rw [hc0, mulVec_zero, mulVec_zero, add_zero, zero_add]
    have hRdet : ex5R.det ≠ 0 := by rw [ex5R, Matrix.det_fin_two]; norm_num
    have hcong : MatrixCongruent ex5R ![-1, 0] ![19, 0] := by
      rw [matrixCongruent_def]
      refine ⟨![-1, 0], ?_⟩
      ext i; fin_cases i <;> decide
    exact (fpdRemainder_unique hRdet hfAlt hcong).symm
  refine ⟨hdec, ?_, ?_, ?_⟩
  · rw [hdec]; exact hdist
  · rw [matrixCongruent_def]; refine ⟨![1, 0], ?_⟩; ext i; fin_cases i <;> decide
  · rw [matrixCongruent_def]; refine ⟨![4, 0], ?_⟩; ext i; fin_cases i <;> decide

/-- End-to-end non-vacuity instantiation of Theorem 2 (`common_scaling_noisy_recovery`) on an
interior point of Example 5 with $R\lambda = 100$, $\mathbf{g} = [5, 5]^\top$
($\mathbf{f}^{\mathrm{int}} = [5, 5]^\top$), and remainder errors
$\Delta\mathbf{r}_1 = [1, 0]^\top$, $\Delta\mathbf{r}_2 = [0, -1]^\top$. -/
theorem ex5_noisy_recovery_instantiation :
    let g : Fin 2 → ℝ := ![5, 5]
    let r₁ : Fin 2 → ℤ := ![5, 0]
    let r₂ : Fin 2 → ℤ := ![0, 5]
    let dr₁ : Fin 2 → ℤ := ![1, 0]
    let dr₂ : Fin 2 → ℤ := ![0, -1]
    let fInt := vecRound (freqVec 1 10 10 ex5M₁ g)
    let fHatInt := robustMdcrtDecode ex5N₁ ex5N₂ ex5R ex5G (r₁ + dr₁) (r₂ + dr₂)
    fInt = ![5, 5] ∧
      ‖intVecToReal fHatInt - intVecToReal fInt‖ ≤ 1 ∧
      ‖(1 : ℝ) • intVecToReal fHatInt - g‖ ≤ 3 / 2 := by
  dsimp only
  have h1M₁ : (1 : ℝ) * ex5M₁.det ≠ 0 := by rw [ex5M₁_det]; norm_num
  have hRlam : (10 : ℝ) * 10 ≠ 0 := by norm_num
  have hfreq : freqVec 1 10 10 ex5M₁ ![5, 5] = ![5, 5] := by
    ext i
    rw [freqVec_def, ex5M₁_det]
    fin_cases i <;> simp <;> norm_num
  have hfInt_eq : vecRound (freqVec 1 10 10 ex5M₁ ![5, 5]) = ![5, 5] := by
    rw [hfreq]
    ext i
    fin_cases i <;> simp
  have hfInt_mem : vecRound (freqVec 1 10 10 ex5M₁ ![5, 5]) ∈ fpdIntSet ex5R := by
    rw [hfInt_eq, mem_fpdIntSet_iff]
    refine ⟨![(1 : ℝ) / 4, (1 : ℝ) / 4], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [ex5R, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hnowrap : vecRound (freqVec 1 10 10 ex5M₁ ![5, 5]) + ![1, 0] ∈ fpdIntSet ex5R := by
    rw [hfInt_eq, mem_fpdIntSet_iff]
    refine ⟨![(3 : ℝ) / 10, (1 : ℝ) / 4], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [ex5R, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hcong₁ : MatrixCongruent ex5N₁ (vecRound (freqVec 1 10 10 ex5M₁ ![5, 5])) ![5, 0] := by
    rw [hfInt_eq, matrixCongruent_def]; refine ⟨![0, 1], ?_⟩; ext i; fin_cases i <;> decide
  have hcong₂ : MatrixCongruent ex5N₂ (vecRound (freqVec 1 10 10 ex5M₂ ![5, 5])) ![0, 5] := by
    have hfreq₂ : freqVec 1 10 10 ex5M₂ ![5, 5] = ![5, 5] := by
      ext i
      rw [freqVec_def, ex5M₂_det]
      fin_cases i <;> simp <;> norm_num
    rw [hfreq₂]
    have hround₂ : vecRound (![5, 5] : Fin 2 → ℝ) = ![5, 5] := by
      ext i; fin_cases i <;> simp
    rw [hround₂, matrixCongruent_def]
    refine ⟨![1, 0], ?_⟩; ext i; fin_cases i <;> decide
  have hdr₁ : ‖intVecToReal (![1, 0] : Fin 2 → ℤ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [intVecToReal_apply]
    · have h0 := norm_le_pi_norm (intVecToReal (![1, 0] : Fin 2 → ℤ)) 0
      simpa [intVecToReal_apply] using h0
  have hdr₂ : ‖intVecToReal (![0, -1] : Fin 2 → ℤ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [intVecToReal_apply]
    · have h1 := norm_le_pi_norm (intVecToReal (![0, -1] : Fin 2 → ℤ)) 1
      simpa [intVecToReal_apply] using h1
  have hmax : max ‖intVecToReal (![1, 0] : Fin 2 → ℤ)‖
      ‖intVecToReal (![0, -1] : Fin 2 → ℤ)‖ = 1 := by
    rw [hdr₁, hdr₂, max_self]
  have hnoise : max ‖intVecToReal (![1, 0] : Fin 2 → ℤ)‖
      ‖intVecToReal (![0, -1] : Fin 2 → ℤ)‖ < minLatticeLinfDist ex5G / 4 := by
    rw [hmax, ex5_minLatticeLinfDist]; norm_num
  rcases common_scaling_noisy_recovery (ex5_commonScalingCondition 10 10) h1M₁ hRlam
    ex5_isLcrm ex5_isGcld ![5, 5] hfInt_mem hcong₁ hcong₂ hnoise hnowrap with ⟨h1, h2⟩
  have hbeta : scalingFactor 1 10 10 ex5M₁ = 1 := by
    rw [ex5_scalingFactor]; norm_num
  rw [hmax] at h1 h2
  rw [hbeta, abs_one] at h2
  refine ⟨hfInt_eq, h1, ?_⟩
  linarith

end PlanarDesignComparisons

end Papers.arxiv_2606_14911

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2605_29448.Defs

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Loewner's Theorem on Matrix Monotone Functions

Unconditional formalization of Loewner's characterization of matrix monotone functions on `(0, ∞)`
using the `2 × 2` Loewner cross-ratio inequality, elementary differentiability and `C¹` regularity
upgrades, and the Daleckii–Krein Fréchet derivative theorem
(`Matrix.hasFDerivAt_spectralFun_of_contDiffOn`).

## Main declarations

- `monotoneOn_of_isMatrixMonotoneOn`: matrix monotonicity implies scalar monotonicity.
- `loewner_cross_ratio_of_isMatrixMonotoneOn`: the `2 × 2` Loewner cross-ratio inequality on
  `(0, ∞)`.
- `contDiffOn_of_isMatrixMonotoneOn`: matrix monotonicity on `(0, ∞)` implies `C¹` regularity.
- `loewnerMatrix_posSemidef_of_isMatrixMonotoneOn`: matrix monotonicity on `(0, ∞)` implies
  positive semidefiniteness of all finite Loewner matrices.
- `loewners_theorem_forward`: forward direction of Loewner's theorem on `(0, ∞)`.
- `contDiffOn_of_differentiableOn_loewnerMatrix_posSemidef`: upgrade from differentiability and
  positive semidefiniteness of Loewner matrices on `(0, ∞)` to `ContDiffOn ℝ 1`.
- `loewners_theorem_converse_of_contDiffOn`, `loewners_theorem_converse`: converse directions of
  Loewner's theorem on `(0, ∞)`.
- `loewners_theorem_iff`, `loewners_theorem_iff_differentiableOn`: full equivalences for
  Loewner's theorem on `(0, ∞)`.

## Source correspondence

- Appendix F, `neurips_2026_flat.tex` L2385–2400
  (`arXiv:2605.29448v2`): `loewners_theorem_forward`, `loewners_theorem_converse`,
  `loewners_theorem_iff`, `loewners_theorem_iff_differentiableOn`.

## Formalization notes

None (in `arXiv:2605.29448v2`, the statement `\label{thm:loewnersmatrixtheorem}` leaves the
differentiability of `ψ` implicit when writing `ψ'(xᵢ)`; this is made explicit via
`DifferentiableOn ℝ ψ (Set.Ioi 0)` and upgraded unconditionally to `ContDiffOn ℝ 1 ψ (Set.Ioi 0)`).
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped MatrixOrder

namespace Papers.arxiv_2605_29448

/-! ### Elementary `2 × 2` Matrix, Diagonal CFC, and Calculus Helpers -/

section Helpers

private def twoVec (x y : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then x else y

@[simp] private lemma twoVec_zero (x y : ℝ) : twoVec x y 0 = x := rfl
@[simp] private lemma twoVec_one (x y : ℝ) : twoVec x y 1 = y := rfl

private def rot2 (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => u
    | 0, 1 => -v
    | 1, 0 => v
    | 1, 1 => u

@[simp] private lemma rot2_00 (u v : ℝ) : rot2 u v 0 0 = u := rfl
@[simp] private lemma rot2_01 (u v : ℝ) : rot2 u v 0 1 = -v := rfl
@[simp] private lemma rot2_10 (u v : ℝ) : rot2 u v 1 0 = v := rfl
@[simp] private lemma rot2_11 (u v : ℝ) : rot2 u v 1 1 = u := rfl

private lemma rot2_mul_transpose {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    rot2 u v * (rot2 u v)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

private lemma rot2_transpose_mul {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    (rot2 u v)ᵀ * rot2 u v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

private lemma posSemidef_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M.PosSemidef ↔ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ M 0 1 ^ 2 ≤ M 0 0 * M 1 1 := by
  have h10 : M 1 0 = M 0 1 := (hM.apply 1 0).symm
  constructor
  · intro h
    refine ⟨h.diag_nonneg, h.diag_nonneg, ?_⟩
    have hdot : ∀ a b : ℝ, 0 ≤ M 0 0 * a ^ 2 + 2 * M 0 1 * a * b + M 1 1 * b ^ 2 := by
      intro a b
      have hv := (posSemidef_iff_dotProduct_mulVec.mp h).2 (twoVec a b)
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, twoVec_zero, twoVec_one,
        h10] at hv
      linarith
    by_cases h00 : M 0 0 = 0
    · by_cases h01 : M 0 1 = 0
      · simp [h00, h01]
      · have hneg := hdot (-(M 1 1 + 1) / (2 * M 0 1)) 1
        rw [h00, zero_mul, zero_add, one_pow, mul_one] at hneg
        have hlin : 2 * M 0 1 * (-(M 1 1 + 1) / (2 * M 0 1)) * 1 = -(M 1 1 + 1) := by field_simp
        linarith
    · have hpos : 0 < M 0 0 := lt_of_le_of_ne h.diag_nonneg (Ne.symm h00)
      have hv := hdot (-M 0 1) (M 0 0)
      have hid : M 0 0 * (-M 0 1) ^ 2 + 2 * M 0 1 * (-M 0 1) * M 0 0 + M 1 1 * M 0 0 ^ 2 =
          M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by ring
      rw [hid] at hv
      linarith [nonneg_of_mul_nonneg_right hv hpos]
  · rintro ⟨h00, h11, hdet⟩
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hM, fun v ↦ ?_⟩
    have hquad : star v ⬝ᵥ (M *ᵥ v) =
        M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, h10]
      ring
    rw [hquad]
    by_cases h00_eq : M 0 0 = 0
    · have h01 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 1)]
      simp only [h00_eq, h01, zero_mul, mul_zero, zero_add]
      exact mul_nonneg h11 (sq_nonneg _)
    · have hpos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h00_eq)
      have hid : M 0 0 * (M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2) =
          (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * v 1 ^ 2 := by ring
      refine nonneg_of_mul_nonneg_right ?_ hpos
      rw [hid]
      nlinarith [sq_nonneg (M 0 0 * v 0 + M 0 1 * v 1), sq_nonneg (v 1)]

private lemma cfc_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : ℝ → ℝ) (d : n → ℝ) :
    cfc ψ (Matrix.diagonal d) = Matrix.diagonal (ψ ∘ d) := by
  have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  ext i j
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ d j)
  have hB : B.IsHermitian := Matrix.isHermitian_diagonal _
  let V : Matrix n (Fin 1) ℝ := Matrix.of fun a _ ↦ if a = j then 1 else 0
  have hmul : Matrix.diagonal d * V = V * B := by
    ext a b
    fin_cases b
    by_cases ha : a = j <;> simp [V, B, Matrix.mul_apply, Matrix.diagonal_apply, ha]
  have hc := hD.cfc_mul_eq_mul_cfc hB hmul ψ
  have hBal : B = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (d j) := by
    ext a b
    fin_cases a; fin_cases b
    simp [B, Algebra.algebraMap_eq_smul_one]
  have hcfcB : cfc ψ B = ψ (d j) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hBal, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hcol := congrFun (congrFun hc i) 0
  have hlhs : (cfc ψ (Matrix.diagonal d) * V) i 0 = cfc ψ (Matrix.diagonal d) i j := by
    simp [V, Matrix.mul_apply]
  have hrhs : (V * cfc ψ B) i 0 = if i = j then ψ (d j) else 0 := by
    rw [hcfcB]
    simp [V, Matrix.mul_apply]
  rw [hlhs, hrhs] at hcol
  by_cases hij : i = j
  · subst hij; simpa using hcol
  · simpa [hij] using hcol

private lemma spectrum_diagonal_subset {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} {s : Set ℝ} (hd : ∀ i, d i ∈ s) :
    spectrum ℝ (Matrix.diagonal d) ⊆ s := by
  rw [spectrum_diagonal]
  rintro x ⟨i, rfl⟩
  exact hd i

private lemma vecMulVec_self_posSemidef {n : Type*} [Finite n] (w : n → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  have := Fintype.ofFinite n
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsum : star v ⬝ᵥ (Matrix.vecMulVec w w *ᵥ v) = (∑ i, v i * w i) ^ 2 := by
      simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, star_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact sq_nonneg _

private lemma tendsto_sub_nhdsGT_zero (x₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ x₀ - h) (𝓝[>] 0) (𝓝[<] x₀) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : Continuous (fun h : ℝ ↦ x₀ - h) := by fun_prop
  refine ⟨by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact sub_lt_self x₀ hh

private lemma tendsto_add_nhdsGT_zero (x₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[>] 0) (𝓝[>] x₀) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : Continuous (fun h : ℝ ↦ x₀ + h) := by fun_prop
  refine ⟨by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact lt_add_of_pos_right x₀ hh

private lemma tendsto_slope_left_sub {ψ : ℝ → ℝ} {x₀ d : ℝ} (h : HasDerivAt ψ d x₀) :
    Tendsto (fun y ↦ (ψ x₀ - ψ y) / (x₀ - y)) (𝓝[<] x₀) (𝓝 d) := by
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp h).1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < x₀)
  simp only [slope_def_field]
  have h1 : y - x₀ ≠ 0 := hy.ne.symm |> fun h' ↦ sub_ne_zero.mpr h'.symm
  have h2 : x₀ - y ≠ 0 := sub_ne_zero.mpr hy.ne'
  field_simp; ring

private lemma tendsto_slope_right_sub {ψ : ℝ → ℝ} {x₀ d : ℝ} (h : HasDerivAt ψ d x₀) :
    Tendsto (fun y ↦ (ψ y - ψ x₀) / (y - x₀)) (𝓝[>] x₀) (𝓝 d) :=
  (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.congr (fun y ↦ by simp [slope_def_field])

private lemma hasDerivAt_quad_spectralFun_add_smul {m : ℕ} {ψ : ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0))
    (A P : selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) (t : ℝ)
    (ht : spectrum ℝ ((A + t • P : selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) :
      Matrix (Fin m) (Fin m) ℝ) ⊆ Set.Ioi 0) (v : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ ↦
        v ⬝ᵥ (cfc ψ ((A : Matrix (Fin m) (Fin m) ℝ) + s • (P : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v))
      (v ⬝ᵥ (daleckiiKreinCLM ψ (A + t • P) P *ᵥ v)) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.l2OpNormedAlgebraReal
  let quad : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec]
      cont := by unfold dotProduct Matrix.mulVec; fun_prop }
  have hF := hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi (0 : ℝ)) hc1 ht
  have hq := (quad.hasFDerivAt (x := spectralFun ψ (A + t • P))).comp (A + t • P) hF
  have hc := hq.comp_hasDerivAt t (((hasDerivAt_id t).smul_const P).const_add A)
  have hlim : Tendsto (fun k : ℝ ↦
      k⁻¹ • (v ⬝ᵥ (cfc ψ ((A : Matrix (Fin m) (Fin m) ℝ) +
          (t + k) • (P : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) -
        v ⬝ᵥ (cfc ψ ((A : Matrix (Fin m) (Fin m) ℝ) +
          t • (P : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v)))
      (𝓝[≠] 0) (𝓝 (v ⬝ᵥ (daleckiiKreinCLM ψ (A + t • P) P *ᵥ v))) := by
    simpa [quad, spectralFun_def, add_assoc, add_smul, one_smul] using hc.tendsto_slope_zero
  exact hasDerivAt_iff_tendsto_slope_zero.mpr hlim

end Helpers

/-! ### Shared `C¹` Regularity Upgrade from Two-Point Loewner Inequality -/

section ContDiffUpgrade

private lemma deriv_lower_nhds_of_two_point {ψ : ℝ → ℝ}
    (hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ψ x)
    (hderiv_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv ψ x)
    (hineq : ∀ {a b : ℝ}, 0 < a → a < b → ((ψ b - ψ a) / (b - a)) ^ 2 ≤ deriv ψ a * deriv ψ b)
    {z M : ℝ} (hz : 0 < z) (hMz : M < deriv ψ z) :
    ∀ᶠ y in 𝓝 z, M < deriv ψ y := by
  have hdz : 0 < deriv ψ z := hderiv_pos z hz
  have hsl : Tendsto (fun y ↦ (slope ψ z y) ^ 2 / deriv ψ z) (𝓝[≠] z) (𝓝 (deriv ψ z)) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp (hdiff z hz).hasDerivAt).pow 2
    have hlim := ht.div_const (deriv ψ z)
    rwa [sq, mul_div_cancel_right₀ _ hdz.ne'] at hlim
  have hev_ne : ∀ᶠ y in 𝓝[≠] z, M < deriv ψ y := by
    have hev1 := hsl.eventually (lt_mem_nhds hMz)
    have hev2 : ∀ᶠ y in 𝓝[≠] z, y ∈ Set.Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hz))
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with y hy1 (hy2 : 0 < y) (hy_ne : y ≠ z)
    have h2p : (slope ψ z y) ^ 2 ≤ deriv ψ z * deriv ψ y := by
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · have hs_eq : slope ψ z y = (ψ z - ψ y) / (z - y) := by
          rw [slope_def_field]
          have h1 : y - z ≠ 0 := sub_ne_zero.mpr hlt.ne
          have h2 : z - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp; ring
        rw [hs_eq]
        linarith [hineq hy2 hlt]
      · simpa [slope_def_field] using hineq hz hgt
    have hdiv : (slope ψ z y) ^ 2 / deriv ψ z ≤ deriv ψ y := (div_le_iff₀ hdz).mpr (by linarith)
    linarith
  rw [eventually_nhdsWithin_iff] at hev_ne
  filter_upwards [hev_ne] with y hy
  by_cases hyeq : y = z
  · subst hyeq; exact hMz
  · exact hy hyeq

private lemma deriv_upper_nhds_of_two_point {ψ : ℝ → ℝ}
    (hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ψ x)
    (hderiv_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv ψ x)
    (hderiv_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv ψ x)
    (hineq : ∀ {a b : ℝ}, 0 < a → a < b → ((ψ b - ψ a) / (b - a)) ^ 2 ≤ deriv ψ a * deriv ψ b)
    (hisOpen : ∀ M : ℝ, IsOpen {z ∈ Set.Ioi (0 : ℝ) | M < deriv ψ z})
    {x₀ ε : ℝ} (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x₀, deriv ψ y ≤ deriv ψ x₀ + ε / 2 := by
  let M : ℝ := deriv ψ x₀ + ε / 2
  have hM_pos : 0 < M := by dsimp [M]; linarith [hderiv_pos x₀ hx₀]
  by_contra hnot
  have hslope_nhds : ∀ᶠ y in 𝓝[≠] x₀, |slope ψ x₀ y - deriv ψ x₀| < ε / 6 :=
    Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp (hdiff x₀ hx₀).hasDerivAt)
      (ε / 6) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_nhds
  obtain ⟨δ₁, hδ₁, hslope_ball⟩ := hslope_nhds
  let δ : ℝ := min δ₁ (x₀ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁ (half_pos hx₀)
  obtain ⟨y, hy_not, hy_ball⟩ :=
    ((Filter.not_eventually.mp hnot).and_eventually
      (Metric.ball_mem_nhds x₀ (half_pos hδ_pos))).exists
  have hy_gt : M < deriv ψ y := lt_of_not_ge hy_not
  have hy_ne : y ≠ x₀ := fun h ↦ by subst h; linarith
  have hy_dist : |y - x₀| < δ := by rw [Real.dist_eq] at hy_ball; linarith
  have hy2_ne : 2 * y - x₀ ≠ x₀ := fun heq ↦ hy_ne (by linarith)
  have hy2_dist : |(2 * y - x₀) - x₀| < δ₁ := by
    rw [show (2 * y - x₀) - x₀ = 2 * (y - x₀) by ring, abs_mul, abs_of_pos two_pos]
    rw [Real.dist_eq] at hy_ball; linarith [min_le_left δ₁ (x₀ / 2)]
  have hy1_dist : |y - x₀| < δ₁ := lt_of_lt_of_le hy_dist (min_le_left _ _)
  have hs1 := (abs_lt.mp (hslope_ball hy1_dist hy_ne)).2
  have hs2 := (abs_lt.mp (hslope_ball hy2_dist hy2_ne)).2
  have hs1_low := (abs_lt.mp (hslope_ball hy1_dist hy_ne)).1
  have htwoside : (ψ (2 * y - x₀) - ψ y) / (y - x₀) < M := by
    have hid : (ψ (2 * y - x₀) - ψ y) / (y - x₀) =
        2 * slope ψ x₀ (2 * y - x₀) - slope ψ x₀ y := by
      simp only [slope_def_field]
      have h1 : y - x₀ ≠ 0 := sub_ne_zero.mpr hy_ne
      have h2 : 2 * y - x₀ - x₀ ≠ 0 := sub_ne_zero.mpr hy2_ne
      field_simp; ring
    rw [hid]; dsimp [M]; linarith
  have hslope_y_lt : slope ψ x₀ y < M := by dsimp [M]; linarith
  have hy_pos : 0 < y := by linarith [(abs_lt.mp hy_dist).1, min_le_right δ₁ (x₀ / 2)]
  have hy2_pos : 0 < 2 * y - x₀ := by linarith [(abs_lt.mp hy_dist).1, min_le_right δ₁ (x₀ / 2)]
  have hexists_ab : ∃ a b : ℝ, 0 < a ∧ a < y ∧ y < b ∧ deriv ψ a ≤ M ∧ deriv ψ b ≤ M := by
    rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt'
    · obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_slope ψ hy_lt
        (fun z hz ↦ (hdiff z (hy_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hy_pos.trans hz.1)).differentiableWithinAt)
      obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope ψ (by linarith : 2 * y - x₀ < y)
        (fun z hz ↦ (hdiff z (hy2_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hy2_pos.trans hz.1)).differentiableWithinAt)
      have hdb_eq : deriv ψ b = slope ψ x₀ y := by
        rw [hdb, slope_def_field]
        have h1 : x₀ - y ≠ 0 := by linarith
        have h2 : y - x₀ ≠ 0 := by linarith
        field_simp; ring
      have hda_eq : deriv ψ a = (ψ (2 * y - x₀) - ψ y) / (y - x₀) := by
        rw [hda]
        have h1 : y - (2 * y - x₀) ≠ 0 := by linarith
        have h2 : y - x₀ ≠ 0 := by linarith
        field_simp; ring
      exact ⟨a, b, hy2_pos.trans ha.1, ha.2, hb.1, hda_eq ▸ htwoside.le, hdb_eq ▸ hslope_y_lt.le⟩
    · obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope ψ hy_gt'
        (fun z hz ↦ (hdiff z (hx₀.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hx₀.trans hz.1)).differentiableWithinAt)
      obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_slope ψ (by linarith : y < 2 * y - x₀)
        (fun z hz ↦ (hdiff z (hy_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hy_pos.trans hz.1)).differentiableWithinAt)
      have hda_eq : deriv ψ a = slope ψ x₀ y := by rw [hda, slope_def_field]
      have hdb_eq : deriv ψ b = (ψ (2 * y - x₀) - ψ y) / (y - x₀) := by
        rw [hdb, show (2 * y - x₀) - y = y - x₀ by ring]
      exact ⟨a, b, hx₀.trans ha.1, ha.2, hb.1, hda_eq ▸ hslope_y_lt.le, hdb_eq ▸ htwoside.le⟩
  obtain ⟨a, b, ha_pos, hay, hyb, hda_le, hdb_le⟩ := hexists_ab
  let S_left : Set ℝ := {z ∈ Set.Icc a y | deriv ψ z ≤ M}
  let S_right : Set ℝ := {z ∈ Set.Icc y b | deriv ψ z ≤ M}
  have hSl_ne : S_left.Nonempty := ⟨a, ⟨le_rfl, hay.le⟩, hda_le⟩
  have hSl_bdd : BddAbove S_left := ⟨y, fun _ hz ↦ hz.1.2⟩
  have hSr_ne : S_right.Nonempty := ⟨b, ⟨hyb.le, le_rfl⟩, hdb_le⟩
  have hSr_bdd : BddBelow S_right := ⟨y, fun _ hz ↦ hz.1.1⟩
  let u : ℝ := sSup S_left
  let v : ℝ := sInf S_right
  have ha_le_u : a ≤ u := le_csSup hSl_bdd ⟨⟨le_rfl, hay.le⟩, hda_le⟩
  have hv_le_b : v ≤ b := csInf_le hSr_bdd ⟨⟨hyb.le, le_rfl⟩, hdb_le⟩
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp ((hisOpen M).mem_nhds ⟨hy_pos, hy_gt⟩)
  have hu_lt_y : u < y := by
    refine (csSup_le hSl_ne fun z hz ↦ ?_).trans_lt (by linarith : y - η / 2 < y)
    by_contra hz_gt
    have hb : z ∈ Metric.ball y η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hz.1.2]⟩
    exact (not_le_of_gt (hη_ball hb).2) hz.2
  have hy_lt_v : y < v := by
    refine (lt_add_of_pos_right y (half_pos hη_pos)).trans_le (le_csInf hSr_ne fun z hz ↦ ?_)
    by_contra hz_lt
    have hb : z ∈ Metric.ball y η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1.1], by linarith⟩
    exact (not_le_of_gt (hη_ball hb).2) hz.2
  have hdu_le : deriv ψ u ≤ M := by
    by_contra hdu_gt
    obtain ⟨η', hη'_pos, hη'_ball⟩ := Metric.mem_nhds_iff.mp
      ((hisOpen M).mem_nhds ⟨ha_pos.trans_le ha_le_u, lt_of_not_ge hdu_gt⟩)
    obtain ⟨z, hz_mem, hz_gt⟩ := exists_lt_of_lt_csSup hSl_ne (sub_lt_self u hη'_pos)
    have hz_le_u : z ≤ u := le_csSup hSl_bdd hz_mem
    have hb : z ∈ Metric.ball u η' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact (not_le_of_gt (hη'_ball hb).2) hz_mem.2
  have hdv_le : deriv ψ v ≤ M := by
    by_contra hdv_gt
    obtain ⟨η', hη'_pos, hη'_ball⟩ := Metric.mem_nhds_iff.mp
      ((hisOpen M).mem_nhds ⟨hy_pos.trans hy_lt_v, lt_of_not_ge hdv_gt⟩)
    obtain ⟨z, hz_mem, hz_lt⟩ := exists_lt_of_csInf_lt hSr_ne (lt_add_of_pos_right v hη'_pos)
    have hv_le_z : v ≤ z := csInf_le hSr_bdd hz_mem
    have hb : z ∈ Metric.ball v η' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact (not_le_of_gt (hη'_ball hb).2) hz_mem.2
  have huv_lt : u < v := hu_lt_y.trans hy_lt_v
  have hu_pos : 0 < u := ha_pos.trans_le ha_le_u
  obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_slope ψ huv_lt
    (fun z hz ↦ (hdiff z (hu_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hdiff z (hu_pos.trans hz.1)).differentiableWithinAt)
  have hξ_gt : M < deriv ψ ξ := by
    by_cases hξy : ξ ≤ y
    · by_contra hle
      exact (not_le_of_gt hξ.1) (le_csSup hSl_bdd ⟨⟨ha_le_u.trans hξ.1.le, hξy⟩, le_of_not_gt hle⟩)
    · push Not at hξy; by_contra hle
      exact (not_le_of_gt hξ.2)
        (csInf_le hSr_bdd ⟨⟨hξy.le, hξ.2.le.trans hv_le_b⟩, le_of_not_gt hle⟩)
  have hsq_lt : M ^ 2 < ((ψ v - ψ u) / (v - u)) ^ 2 := by
    rw [← hdξ]; exact pow_lt_pow_left₀ hξ_gt hM_pos.le two_ne_zero
  have hsq_le := hineq hu_pos huv_lt
  have hprod_le : deriv ψ u * deriv ψ v ≤ M ^ 2 := by
    rw [sq]; exact mul_le_mul hdu_le hdv_le (hderiv_nonneg v (hu_pos.trans huv_lt)) hM_pos.le
  linarith

private lemma contDiffOn_of_two_point_deriv_ineq {ψ : ℝ → ℝ}
    (hdiffOn : DifferentiableOn ℝ ψ (Set.Ioi 0))
    (hderiv_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv ψ x)
    (hineq : ∀ {a b : ℝ}, 0 < a → a < b → ((ψ b - ψ a) / (b - a)) ^ 2 ≤ deriv ψ a * deriv ψ b) :
    ContDiffOn ℝ 1 ψ (Set.Ioi 0) := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ψ x :=
    fun x hx ↦ hdiffOn.differentiableAt (isOpen_Ioi.mem_nhds hx)
  by_cases hzero : ∃ x₁ ∈ Set.Ioi (0 : ℝ), deriv ψ x₁ = 0
  · obtain ⟨x₁, hx₁, hdx₁⟩ := hzero
    have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), ψ y = ψ x₁ := by
      intro y hy
      rcases lt_trichotomy y x₁ with hlt | rfl | hgt
      · have h2p := hineq hy hlt
        rw [hdx₁, mul_zero] at h2p
        have hq0 : (ψ x₁ - ψ y) / (x₁ - y) = 0 := by nlinarith [sq_nonneg ((ψ x₁ - ψ y) / (x₁ - y))]
        linarith [(div_eq_zero_iff.mp hq0).resolve_right (sub_pos.mpr hlt).ne']
      · rfl
      · have h2p := hineq hx₁ hgt
        rw [hdx₁, zero_mul] at h2p
        have hq0 : (ψ y - ψ x₁) / (y - x₁) = 0 := by nlinarith [sq_nonneg ((ψ y - ψ x₁) / (y - x₁))]
        linarith [(div_eq_zero_iff.mp hq0).resolve_right (sub_pos.mpr hgt).ne']
    exact (contDiffOn_const (c := ψ x₁)).congr hconst
  · push Not at hzero
    have hderiv_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv ψ x :=
      fun x hx ↦ lt_of_le_of_ne (hderiv_nonneg x hx) (Ne.symm (hzero x hx))
    have hisOpen : ∀ M : ℝ, IsOpen {z ∈ Set.Ioi (0 : ℝ) | M < deriv ψ z} := by
      intro M
      rw [isOpen_iff_mem_nhds]
      intro z hz
      exact Filter.inter_mem (isOpen_Ioi.mem_nhds hz.1)
        (deriv_lower_nhds_of_two_point hdiff hderiv_pos hineq hz.1 hz.2)
    have hcont_deriv : ContinuousOn (deriv ψ) (Set.Ioi 0) := by
      intro x₀ hx₀
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hlow := deriv_lower_nhds_of_two_point hdiff hderiv_pos hineq hx₀
        (show deriv ψ x₀ - ε < deriv ψ x₀ by linarith)
      have hup := deriv_upper_nhds_of_two_point hdiff hderiv_nonneg hderiv_pos hineq hisOpen hx₀ hε
      filter_upwards [hlow, hup] with y hy1 hy2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨hdiffOn, by simp, contDiffOn_zero.mpr hcont_deriv⟩

end ContDiffUpgrade

/-! ### Forward Direction: Matrix Monotonicity Implies `C¹` and Loewner Matrix PSD -/

section ForwardDirection

/-- Matrix monotonicity on `s` implies scalar monotonicity on `s`. -/
theorem monotoneOn_of_isMatrixMonotoneOn {ψ : ℝ → ℝ} {s : Set ℝ}
    (hmono : IsMatrixMonotoneOn ψ s) : MonotoneOn ψ s := by
  rw [isMatrixMonotoneOn_def] at hmono
  intro a ha b hb hab
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ a)
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ b)
  have hA : A.IsSymm := Matrix.isHermitian_diagonal _
  have hB : B.IsSymm := Matrix.isHermitian_diagonal _
  have hsA : spectrum ℝ A ⊆ s := spectrum_diagonal_subset (fun _ ↦ ha)
  have hsB : spectrum ℝ B ⊆ s := spectrum_diagonal_subset (fun _ ↦ hb)
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hdiff : B - A = Matrix.diagonal (fun _ ↦ b - a) := by
      ext i j; by_cases hij : i = j <;> simp [A, B, hij]
    rw [hdiff, Matrix.posSemidef_diagonal_iff]
    intro _; exact sub_nonneg.mpr hab
  have hcfc := hmono 1 A B hA hB hsA hsB hAB
  rw [Matrix.le_iff] at hcfc
  have hdiag := hcfc.diag_nonneg (i := 0)
  simp only [Matrix.sub_apply, A, B, cfc_diagonal_real, Matrix.diagonal_apply_eq,
    Function.comp_apply] at hdiag
  exact sub_nonneg.mp hdiag

/-- The `2 × 2` Loewner cross-ratio inequality: if `ψ` is matrix monotone on `(0, ∞)` and
`0 < a < b < c < d`, then
`((ψ c - ψ b) / (c - b)) * ((ψ d - ψ a) / (d - a)) ≤
  ((ψ b - ψ a) / (b - a)) * ((ψ d - ψ c) / (d - c))`. -/
theorem loewner_cross_ratio_of_isMatrixMonotoneOn {ψ : ℝ → ℝ}
    (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0))
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ a) / (d - a)) ≤
      ((ψ b - ψ a) / (b - a)) * ((ψ d - ψ c) / (d - c)) := by
  rw [isMatrixMonotoneOn_def] at hmono
  have hac : 0 < c - a := by linarith
  have hdb : 0 < d - b := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hda : 0 < d - a := by linarith
  let den : ℝ := (c - a) * (d - b)
  have hden : 0 < den := mul_pos hac hdb
  let u : ℝ := Real.sqrt (((c - b) * (d - a)) / den)
  let v : ℝ := Real.sqrt (((b - a) * (d - c)) / den)
  have hu2 : u ^ 2 = ((c - b) * (d - a)) / den := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = ((b - a) * (d - c)) / den := Real.sq_sqrt (by positivity)
  have huv : u ^ 2 + v ^ 2 = 1 := by rw [hu2, hv2]; dsimp [den]; field_simp; ring
  let R : Matrix (Fin 2) (Fin 2) ℝ := rot2 u v
  have hRRt : R * Rᵀ = 1 := rot2_mul_transpose huv
  have hRtR : Rᵀ * R = 1 := rot2_transpose_mul huv
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (twoVec a c)
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (twoVec b d)
  let B : Matrix (Fin 2) (Fin 2) ℝ := R * D * Rᵀ
  have hA : A.IsSymm := Matrix.isHermitian_diagonal _
  have hD : D.IsSymm := Matrix.isHermitian_diagonal _
  have hDr : D.IsHermitian := hD
  have hB : B.IsSymm := by
    change B.IsHermitian
    simpa [B, conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose R hDr
  have hBh : B.IsHermitian := hB
  have hsA : spectrum ℝ A ⊆ Set.Ioi 0 := spectrum_diagonal_subset fun i ↦ by
    fin_cases i <;> dsimp [twoVec] <;> exact Set.mem_Ioi.mpr (by linarith)
  have hsD : spectrum ℝ D ⊆ Set.Ioi 0 := spectrum_diagonal_subset fun i ↦ by
    fin_cases i <;> dsimp [twoVec] <;> exact Set.mem_Ioi.mpr (by linarith)
  have hsB : spectrum ℝ B ⊆ Set.Ioi 0 := by
    let U : Matrix.unitaryGroup (Fin 2) ℝ := ⟨R, by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      exact hRRt⟩
    have hBeq : B = Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℝ) U D := by
      simp [B, U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial]
    rw [hBeq, AlgEquiv.spectrum_eq]; exact hsD
  have hB00 : B 0 0 = u ^ 2 * b + v ^ 2 * d := by simp [B, R, D, Matrix.mul_apply]; ring
  have hB11 : B 1 1 = v ^ 2 * b + u ^ 2 * d := by simp [B, R, D, Matrix.mul_apply]; ring
  have hB01 : B 0 1 = -u * v * (d - b) := by simp [B, R, D, Matrix.mul_apply]; ring
  have hBA00 : (B - A) 0 0 = ((b - a) * (d - a)) / (c - a) := by
    simp only [Matrix.sub_apply, hB00, A, Matrix.diagonal_apply_eq, twoVec_zero]
    rw [hu2, hv2]; dsimp [den]; field_simp; ring
  have hBA11 : (B - A) 1 1 = ((c - b) * (d - c)) / (c - a) := by
    simp only [Matrix.sub_apply, hB11, A, Matrix.diagonal_apply_eq, twoVec_one]
    rw [hu2, hv2]; dsimp [den]; field_simp; ring
  have hBA01 : (B - A) 0 1 = -u * v * (d - b) := by simp [Matrix.sub_apply, hB01, A]
  have hAB : A ≤ B := by
    rw [Matrix.le_iff, posSemidef_fin_two_iff (hB.sub hA)]
    refine ⟨by rw [hBA00]; positivity, by rw [hBA11]; positivity, le_of_eq ?_⟩
    rw [hBA00, hBA11, hBA01, show (-u * v * (d - b)) ^ 2 = u ^ 2 * v ^ 2 * (d - b) ^ 2 by ring,
      hu2, hv2]; dsimp [den]; field_simp
  have hcfc_le := hmono 2 A B hA hB hsA hsB hAB
  have hcfcB : cfc ψ B = R * Matrix.diagonal (twoVec (ψ b) (ψ d)) * Rᵀ := by
    have hBR : B * R = R * D := by simp [B, Matrix.mul_assoc, hRtR]
    calc
      cfc ψ B = (cfc ψ B * R) * Rᵀ := by rw [Matrix.mul_assoc, hRRt, Matrix.mul_one]
      _ = (R * cfc ψ D) * Rᵀ := by rw [hBh.cfc_mul_eq_mul_cfc hDr hBR ψ]
      _ = R * Matrix.diagonal (twoVec (ψ b) (ψ d)) * Rᵀ := by
        rw [cfc_diagonal_real, show ψ ∘ twoVec b d = twoVec (ψ b) (ψ d) by
          ext i; fin_cases i <;> rfl]
  have hcfcA : cfc ψ A = Matrix.diagonal (twoVec (ψ a) (ψ c)) := by
    rw [cfc_diagonal_real, show ψ ∘ twoVec a c = twoVec (ψ a) (ψ c) by
      ext i; fin_cases i <;> rfl]
  let M : Matrix (Fin 2) (Fin 2) ℝ := cfc ψ B - cfc ψ A
  have hM_symm : M.IsSymm :=
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate ψ B)).sub
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate ψ A))
  have hdet := ((posSemidef_fin_two_iff hM_symm).mp (Matrix.le_iff.mp hcfc_le)).2.2
  have hM00 : M 0 0 = u ^ 2 * (ψ b - ψ a) + v ^ 2 * (ψ d - ψ a) := by
    have hB00' : (cfc ψ B) 0 0 = u ^ 2 * ψ b + v ^ 2 * ψ d := by
      rw [hcfcB]; simp [R, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hA00' : (cfc ψ A) 0 0 = ψ a := by simp [hcfcA]
    have hid : u ^ 2 * ψ b + v ^ 2 * ψ d - ψ a =
        u ^ 2 * (ψ b - ψ a) + v ^ 2 * (ψ d - ψ a) + (u ^ 2 + v ^ 2 - 1) * ψ a := by ring
    dsimp [M]; rw [hB00', hA00', hid, huv, sub_self, zero_mul, add_zero]
  have hM11 : M 1 1 = u ^ 2 * (ψ d - ψ c) - v ^ 2 * (ψ c - ψ b) := by
    have hB11' : (cfc ψ B) 1 1 = v ^ 2 * ψ b + u ^ 2 * ψ d := by
      rw [hcfcB]; simp [R, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hA11' : (cfc ψ A) 1 1 = ψ c := by simp [hcfcA]
    have hid : v ^ 2 * ψ b + u ^ 2 * ψ d - ψ c =
        u ^ 2 * (ψ d - ψ c) - v ^ 2 * (ψ c - ψ b) + (u ^ 2 + v ^ 2 - 1) * ψ c := by ring
    dsimp [M]; rw [hB11', hA11', hid, huv, sub_self, zero_mul, add_zero]
  have hM01 : M 0 1 = -u * v * (ψ d - ψ b) := by
    have hB01' : (cfc ψ B) 0 1 = -u * v * (ψ d - ψ b) := by
      rw [hcfcB]; simp [R, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hA01' : (cfc ψ A) 0 1 = 0 := by simp [hcfcA]
    dsimp [M]; rw [hB01', hA01', sub_zero]
  have hid : M 0 0 * M 1 1 - M 0 1 ^ 2 =
      ((b - a) * (c - b) * (d - c) * (d - a) / den) *
        (((ψ b - ψ a) / (b - a)) * ((ψ d - ψ c) / (d - c)) -
          ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ a) / (d - a))) := by
    rw [hM00, hM11, hM01, show (-u * v * (ψ d - ψ b)) ^ 2 = u ^ 2 * v ^ 2 * (ψ d - ψ b) ^ 2
      by ring, hu2, hv2]
    dsimp [den]; field_simp; ring
  have hprod_nonneg : 0 ≤ ((b - a) * (c - b) * (d - c) * (d - a) / den) *
      (((ψ b - ψ a) / (b - a)) * ((ψ d - ψ c) / (d - c)) -
        ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ a) / (d - a))) := by
    rw [← hid]; exact sub_nonneg.mpr hdet
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod_nonneg (by positivity))

private lemma symmDiffQuo_nonneg {ψ : ℝ → ℝ} (hmon : MonotoneOn ψ (Set.Ioi 0))
    {x₀ r : ℝ} (hr : r ∈ Set.Ioo 0 x₀) : 0 ≤ (ψ (x₀ + r) - ψ (x₀ - r)) / (2 * r) :=
  div_nonneg (sub_nonneg.mpr (hmon (Set.mem_Ioi.mpr (sub_pos.mpr hr.2))
    (Set.mem_Ioi.mpr (by linarith [hr.1, hr.2])) (by linarith [hr.1]))) (by linarith [hr.1])

private lemma symm_diff_quo_mono_of_isMatrixMonotoneOn {ψ : ℝ → ℝ}
    (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0)) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    MonotoneOn (fun r ↦ (ψ (x₀ + r) - ψ (x₀ - r)) / (2 * r)) (Set.Ioo 0 x₀) := by
  have hmon := monotoneOn_of_isMatrixMonotoneOn hmono
  let S : ℝ → ℝ := fun r ↦ (ψ (x₀ + r) - ψ (x₀ - r)) / (2 * r)
  intro δ hδ h hh hδh
  rcases eq_or_lt_of_le hδh with rfl | hlt
  · exact le_rfl
  have hcross := loewner_cross_ratio_of_isMatrixMonotoneOn hmono (a := x₀ - h) (b := x₀ - δ)
    (c := x₀ + δ) (d := x₀ + h) (sub_pos.mpr hh.2) (by linarith) (by linarith [hδ.1]) (by linarith)
  rw [show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, show (x₀ + h) - (x₀ - h) = 2 * h by ring,
    show (x₀ - δ) - (x₀ - h) = h - δ by ring, show (x₀ + h) - (x₀ + δ) = h - δ by ring] at hcross
  let A : ℝ := (ψ (x₀ - δ) - ψ (x₀ - h)) / (h - δ)
  let B : ℝ := (ψ (x₀ + h) - ψ (x₀ + δ)) / (h - δ)
  have hAB_amgm : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have hδ0 : δ ≠ 0 := hδ.1.ne'
  have hh0 : h ≠ 0 := hh.1.ne'
  have hsub0 : h - δ ≠ 0 := (sub_pos.mpr hlt).ne'
  have hAB_sum : A + B = (2 * h * S h - 2 * δ * S δ) / (h - δ) := by
    dsimp [A, B, S]; field_simp; ring
  have hineq1 : 4 * (S δ * S h) ≤ ((2 * h * S h - 2 * δ * S δ) / (h - δ)) ^ 2 := by
    rw [← hAB_sum]; exact le_trans (mul_le_mul_of_nonneg_left hcross (by norm_num)) hAB_amgm
  have hineq2 : 4 * ((h - δ) ^ 2 * (S δ * S h)) ≤ 4 * (h * S h - δ * S δ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hineq1 (sq_nonneg (h - δ))
    have hlhs : 4 * (S δ * S h) * (h - δ) ^ 2 = 4 * ((h - δ) ^ 2 * (S δ * S h)) := by ring
    have hrhs : ((2 * h * S h - 2 * δ * S δ) / (h - δ)) ^ 2 * (h - δ) ^ 2 =
        4 * (h * S h - δ * S δ) ^ 2 := by field_simp; ring
    linarith
  have hineq3 : 0 ≤ (S h - S δ) * (h ^ 2 * S h - δ ^ 2 * S δ) := by
    have hid : (h * S h - δ * S δ) ^ 2 - (h - δ) ^ 2 * (S δ * S h) =
        (S h - S δ) * (h ^ 2 * S h - δ ^ 2 * S δ) := by ring
    linarith
  have hSδ_nonneg : 0 ≤ S δ := symmDiffQuo_nonneg hmon hδ
  have hSh_nonneg : 0 ≤ S h := symmDiffQuo_nonneg hmon hh
  have hprod_mono : δ * S δ ≤ h * S h := by
    have hle1 : ψ (x₀ - h) ≤ ψ (x₀ - δ) :=
      hmon (Set.mem_Ioi.mpr (sub_pos.mpr hh.2)) (Set.mem_Ioi.mpr (sub_pos.mpr hδ.2)) (by linarith)
    have hle2 : ψ (x₀ + δ) ≤ ψ (x₀ + h) :=
      hmon (Set.mem_Ioi.mpr (by linarith [hx₀, hδ.1])) (Set.mem_Ioi.mpr (by linarith [hx₀, hh.1]))
        (by linarith)
    have hidδ : δ * S δ = (ψ (x₀ + δ) - ψ (x₀ - δ)) / 2 := by dsimp [S]; field_simp
    have hidh : h * S h = (ψ (x₀ + h) - ψ (x₀ - h)) / 2 := by dsimp [S]; field_simp
    linarith
  rcases eq_or_lt_of_le hSh_nonneg with hSh0 | hSh_pos
  · have hδSδ_zero : δ * S δ = 0 := le_antisymm (hprod_mono.trans_eq (by simp [← hSh0]))
      (mul_nonneg hδ.1.le hSδ_nonneg)
    have hSδ0 : S δ = 0 := (mul_eq_zero.mp hδSδ_zero).resolve_left hδ0
    simp [S, ← hSh0, hSδ0]
  · have hden_pos : 0 < h ^ 2 * S h - δ ^ 2 * S δ := by
      have h1 : δ * (δ * S δ) ≤ δ * (h * S h) := mul_le_mul_of_nonneg_left hprod_mono hδ.1.le
      have h2 : δ * (h * S h) < h * (h * S h) := mul_lt_mul_of_pos_right hlt (mul_pos hh.1 hSh_pos)
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hineq3 hden_pos)

private lemma differentiableAt_of_isMatrixMonotoneOn {ψ : ℝ → ℝ}
    (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0)) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    DifferentiableAt ℝ ψ x₀ := by
  have hmon := monotoneOn_of_isMatrixMonotoneOn hmono
  let S : ℝ → ℝ := fun r ↦ (ψ (x₀ + r) - ψ (x₀ - r)) / (2 * r)
  have hS_mono : MonotoneOn S (Set.Ioo 0 x₀) :=
    symm_diff_quo_mono_of_isMatrixMonotoneOn hmono hx₀
  let D₀ : ℝ := sInf (S '' Set.Ioo 0 x₀)
  have hne : (S '' Set.Ioo 0 x₀).Nonempty :=
    ⟨S (x₀ / 2), x₀ / 2, ⟨half_pos hx₀, half_lt_self hx₀⟩, rfl⟩
  have hbdd : BddBelow (S '' Set.Ioo 0 x₀) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact symmDiffQuo_nonneg hmon hr⟩
  have hS_tendsto : Tendsto S (𝓝[>] 0) (𝓝 D₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right D₀ hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₀, hr₀.1, fun r hr hr_pos ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hr ⊢
    have hr_le : r ≤ r₀ := by linarith [hr.2]
    have hr_mem : r ∈ Set.Ioo 0 x₀ := ⟨hr_pos, hr_le.trans_lt hr₀.2⟩
    exact ⟨by linarith [csInf_le hbdd ⟨r, hr_mem, rfl⟩], by linarith [hS_mono hr_mem hr₀ hr_le]⟩
  have hcont : ContinuousAt ψ x₀ := by
    let r₁ : ℝ := x₀ / 2
    have hr₁ : r₁ ∈ Set.Ioo 0 x₀ := ⟨half_pos hx₀, half_lt_self hx₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := 2 * S r₁ + 1
    have hC_pos : 0 < C := by linarith [symmDiffQuo_nonneg hmon hr₁]
    refine ⟨min r₁ (ε / C), lt_min hr₁.1 (div_pos hε hC_pos), fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy1_b := abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))
    have hy2 : |y - x₀| < ε / C := lt_of_lt_of_le hy (min_le_right _ _)
    have hy_pos : 0 < y := by dsimp [r₁] at hy1_b; linarith
    have hxy_bound : |ψ y - ψ x₀| ≤ (2 * S r₁) * |y - x₀| := by
      rcases lt_trichotomy y x₀ with hlt | rfl | hgt
      · let r : ℝ := x₀ - y
        have hr : r ∈ Set.Ioo 0 x₀ := ⟨sub_pos.mpr hlt, by dsimp [r]; linarith⟩
        have hψ_le : ψ y ≤ ψ x₀ := hmon (Set.mem_Ioi.mpr hy_pos) (Set.mem_Ioi.mpr hx₀) hlt.le
        have hψ_ge : ψ x₀ ≤ ψ (x₀ + r) := hmon (Set.mem_Ioi.mpr hx₀)
          (Set.mem_Ioi.mpr (by linarith [hx₀, hr.1])) (by linarith [hr.1])
        have hSr := hS_mono hr hr₁ (by dsimp [r]; linarith [hy1_b.1])
        have hr0 : r ≠ 0 := hr.1.ne'
        have hdiff : ψ x₀ - ψ y ≤ 2 * r * S r := by
          have hmul : 2 * r * S r = ψ (x₀ + r) - ψ y := by
            dsimp [S]; rw [show x₀ - r = y by dsimp [r]; ring]; field_simp
          linarith
        have hmul' := mul_le_mul_of_nonneg_left hSr (by linarith [hr.1] : 0 ≤ 2 * r)
        rw [abs_of_nonpos (sub_nonpos.mpr hψ_le), abs_of_neg (sub_neg.mpr hlt)]
        dsimp [r] at hdiff hmul'; linarith
      · simp
      · let r : ℝ := y - x₀
        have hr : r ∈ Set.Ioo 0 x₀ := ⟨sub_pos.mpr hgt, by dsimp [r]; linarith [hy1_b.2, hr₁.2]⟩
        have hψ_ge : ψ x₀ ≤ ψ y := hmon (Set.mem_Ioi.mpr hx₀) (Set.mem_Ioi.mpr hy_pos) hgt.le
        have hψ_le : ψ (x₀ - r) ≤ ψ x₀ :=
          hmon (Set.mem_Ioi.mpr (sub_pos.mpr hr.2)) (Set.mem_Ioi.mpr hx₀) (by linarith [hr.1])
        have hSr := hS_mono hr hr₁ (by dsimp [r]; linarith [hy1_b.2])
        have hr0 : r ≠ 0 := hr.1.ne'
        have hdiff : ψ y - ψ x₀ ≤ 2 * r * S r := by
          have hmul : 2 * r * S r = ψ y - ψ (x₀ - r) := by
            dsimp [S]; rw [show x₀ + r = y by dsimp [r]; ring]; field_simp
          linarith
        have hmul' := mul_le_mul_of_nonneg_left hSr (by linarith [hr.1] : 0 ≤ 2 * r)
        rw [abs_of_nonneg (sub_nonneg.mpr hψ_ge), abs_of_pos (sub_pos.mpr hgt)]
        dsimp [r] at hdiff hmul'; linarith
    have hle1 : (2 * S r₁) * |y - x₀| ≤ C * |y - x₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hlt2 : C * |y - x₀| < C * (ε / C) := mul_lt_mul_of_pos_left hy2 hC_pos
    linarith [mul_div_cancel₀ ε hC_pos.ne']
  let L : ℝ → ℝ := fun h ↦ (ψ x₀ - ψ (x₀ - h)) / h
  let R : ℝ → ℝ := fun h ↦ (ψ (x₀ + h) - ψ x₀) / h
  have hLR_prod : ∀ h ∈ Set.Ioo 0 x₀, D₀ * S h ≤ L h * R h := by
    intro h hh
    have h_ten_L : Tendsto (fun δ ↦ (ψ (x₀ - δ) - ψ (x₀ - h)) / (h - δ)) (𝓝[>] 0) (𝓝 (L h)) :=
      Tendsto.div ((hcont.tendsto.comp
        ((tendsto_sub_nhdsGT_zero x₀).mono_right nhdsWithin_le_nhds)).sub tendsto_const_nhds)
        ((tendsto_sub_nhdsGT_zero h).mono_right nhdsWithin_le_nhds) hh.1.ne'
    have h_ten_R : Tendsto (fun δ ↦ (ψ (x₀ + h) - ψ (x₀ + δ)) / (h - δ)) (𝓝[>] 0) (𝓝 (R h)) :=
      Tendsto.div (tendsto_const_nhds.sub (hcont.tendsto.comp
        ((tendsto_add_nhdsGT_zero x₀).mono_right nhdsWithin_le_nhds)))
        ((tendsto_sub_nhdsGT_zero h).mono_right nhdsWithin_le_nhds) hh.1.ne'
    have hev : ∀ᶠ δ in 𝓝[>] 0, S δ * S h ≤
        ((ψ (x₀ - δ) - ψ (x₀ - h)) / (h - δ)) * ((ψ (x₀ + h) - ψ (x₀ + δ)) / (h - δ)) := by
      filter_upwards [Ioo_mem_nhdsGT hh.1] with δ hδ
      have hcr := loewner_cross_ratio_of_isMatrixMonotoneOn hmono (a := x₀ - h) (b := x₀ - δ)
        (c := x₀ + δ) (d := x₀ + h) (sub_pos.mpr hh.2) (by linarith [hδ.2])
        (by linarith [hδ.1]) (by linarith [hδ.2])
      rwa [show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, show (x₀ + h) - (x₀ - h) = 2 * h by ring,
        show (x₀ - δ) - (x₀ - h) = h - δ by ring, show (x₀ + h) - (x₀ + δ) = h - δ by ring] at hcr
    exact le_of_tendsto_of_tendsto (hS_tendsto.mul tendsto_const_nhds) (h_ten_L.mul h_ten_R) hev
  have hLR_sum : ∀ h ∈ Set.Ioo 0 x₀, L h + R h = 2 * S h := by
    intro h hh; have hh0 : h ≠ 0 := hh.1.ne'; dsimp [L, R, S]; field_simp; ring
  have hsq_tendsto : Tendsto (fun h ↦ (L h - R h) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun h ↦ 4 * S h * (S h - D₀)) (𝓝[>] 0) (𝓝 0) := by
      have ht := ((tendsto_const_nhds (x := (4 : ℝ))).mul hS_tendsto).mul
        (hS_tendsto.sub (tendsto_const_nhds (x := D₀)))
      simpa only [sub_self, mul_zero] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT hx₀] with h hh
    have hid : (L h - R h) ^ 2 = (L h + R h) ^ 2 - 4 * (L h * R h) := by ring
    rw [hid, hLR_sum h hh]
    nlinarith [hLR_prod h hh]
  have hdiff_tendsto : Tendsto (fun h ↦ L h - R h) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε)] with h hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hh
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hh hε.le)
  have hL_tendsto : Tendsto L (𝓝[>] 0) (𝓝 D₀) := by
    have hev : L =ᶠ[𝓝[>] 0] fun h ↦ S h + (L h - R h) / 2 := by
      filter_upwards [Ioo_mem_nhdsGT hx₀] with h hh; linarith [hLR_sum h hh]
    have ht : Tendsto (fun h ↦ S h + (L h - R h) / 2) (𝓝[>] 0) (𝓝 D₀) := by
      simpa using hS_tendsto.add (hdiff_tendsto.div_const 2)
    exact ht.congr' hev.symm
  have hR_tendsto : Tendsto R (𝓝[>] 0) (𝓝 D₀) := by
    have hev : R =ᶠ[𝓝[>] 0] fun h ↦ S h - (L h - R h) / 2 := by
      filter_upwards [Ioo_mem_nhdsGT hx₀] with h hh; linarith [hLR_sum h hh]
    have ht : Tendsto (fun h ↦ S h - (L h - R h) / 2) (𝓝[>] 0) (𝓝 D₀) := by
      simpa using hS_tendsto.sub (hdiff_tendsto.div_const 2)
    exact ht.congr' hev.symm
  have hleft : Tendsto (slope ψ x₀) (𝓝[<] x₀) (𝓝 D₀) := by
    have hmap : Tendsto (fun y ↦ x₀ - y) (𝓝[<] x₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : Continuous (fun y : ℝ ↦ x₀ - y) := by fun_prop
      refine ⟨by simpa using (hc.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy
    refine (hL_tendsto.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x₀)
    have h1 : y - x₀ ≠ 0 := sub_ne_zero.mpr hy.ne
    have h2 : x₀ - y ≠ 0 := sub_ne_zero.mpr hy.ne'
    simp only [Function.comp_apply, L, slope_def_field, sub_sub_cancel]
    field_simp; ring
  have hright : Tendsto (slope ψ x₀) (𝓝[>] x₀) (𝓝 D₀) := by
    have hmap : Tendsto (fun y ↦ y - x₀) (𝓝[>] x₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : Continuous (fun y : ℝ ↦ y - x₀) := by fun_prop
      refine ⟨by simpa using (hc.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy
    refine (hR_tendsto.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [Function.comp_apply, R, slope_def_field]
  exact (hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft, hright⟩).differentiableAt

private lemma two_point_deriv_ineq_of_isMatrixMonotoneOn {ψ : ℝ → ℝ}
    (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0))
    (hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ψ x)
    {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    ((ψ c - ψ b) / (c - b)) ^ 2 ≤ deriv ψ b * deriv ψ c := by
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hstep1 : ∀ d : ℝ, c < d →
      ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ b) / (d - b)) ≤ deriv ψ b * ((ψ d - ψ c) / (d - c)) := by
    intro d hcd
    have hten_a : Tendsto (fun a ↦ ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ a) / (d - a)))
        (𝓝[<] b) (𝓝 (((ψ c - ψ b) / (c - b)) * ((ψ d - ψ b) / (d - b)))) := by
      have hnum : Tendsto (fun a ↦ ψ d - ψ a) (𝓝[<] b) (𝓝 (ψ d - ψ b)) :=
        tendsto_const_nhds.sub (((hdiff b hb).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      have hden : Tendsto (fun a ↦ d - a) (𝓝[<] b) (𝓝 (d - b)) := by
        have hc : Continuous (fun a : ℝ ↦ d - a) := by fun_prop
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul (hnum.div hden (sub_pos.mpr (hbc.trans hcd)).ne')
    have hten_rhs : Tendsto (fun a ↦ ((ψ b - ψ a) / (b - a)) * ((ψ d - ψ c) / (d - c)))
        (𝓝[<] b) (𝓝 (deriv ψ b * ((ψ d - ψ c) / (d - c)))) :=
      (tendsto_slope_left_sub (hdiff b hb).hasDerivAt).mul tendsto_const_nhds
    have hev : ∀ᶠ a in 𝓝[<] b, ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ a) / (d - a)) ≤
        ((ψ b - ψ a) / (b - a)) * ((ψ d - ψ c) / (d - c)) := by
      filter_upwards [Ioo_mem_nhdsLT hb] with a ha
      exact loewner_cross_ratio_of_isMatrixMonotoneOn hmono ha.1 ha.2 hbc hcd
    exact le_of_tendsto_of_tendsto hten_a hten_rhs hev
  have hten_lhs : Tendsto (fun d ↦ ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ b) / (d - b)))
      (𝓝[>] c) (𝓝 (((ψ c - ψ b) / (c - b)) ^ 2)) := by
    rw [sq]
    have hnum : Tendsto (fun d ↦ ψ d - ψ b) (𝓝[>] c) (𝓝 (ψ c - ψ b)) :=
      (((hdiff c (hb.trans hbc)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).sub
        tendsto_const_nhds
    have hden : Tendsto (fun d ↦ d - b) (𝓝[>] c) (𝓝 (c - b)) := by
      have hc : Continuous (fun d : ℝ ↦ d - b) := by fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (hnum.div hden hcb_pos.ne')
  have hten_rhs : Tendsto (fun d ↦ deriv ψ b * ((ψ d - ψ c) / (d - c)))
      (𝓝[>] c) (𝓝 (deriv ψ b * deriv ψ c)) :=
    tendsto_const_nhds.mul (tendsto_slope_right_sub (hdiff c (hb.trans hbc)).hasDerivAt)
  have hev : ∀ᶠ d in 𝓝[>] c, ((ψ c - ψ b) / (c - b)) * ((ψ d - ψ b) / (d - b)) ≤
      deriv ψ b * ((ψ d - ψ c) / (d - c)) := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : c < d)
    exact hstep1 d hd
  exact le_of_tendsto_of_tendsto hten_lhs hten_rhs hev

/-- A matrix monotone function on `(0, ∞)` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_of_isMatrixMonotoneOn {ψ : ℝ → ℝ}
    (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0)) : ContDiffOn ℝ 1 ψ (Set.Ioi 0) := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ψ x :=
    fun _ hx ↦ differentiableAt_of_isMatrixMonotoneOn hmono hx
  have hdiffOn : DifferentiableOn ℝ ψ (Set.Ioi 0) :=
    fun x hx ↦ (hdiff x hx).differentiableWithinAt
  have hmon := monotoneOn_of_isMatrixMonotoneOn hmono
  have hderiv_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv ψ x := by
    intro x hx
    have hslope := tendsto_slope_right_sub (hdiff x hx).hasDerivAt
    have hev : ∀ᶠ y in 𝓝[>] x, (0 : ℝ) ≤ (ψ y - ψ x) / (y - x) := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      exact div_nonneg (sub_nonneg.mpr (hmon hx (hx.trans hy) hy.le)) (sub_pos.mpr hy).le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev
  exact contDiffOn_of_two_point_deriv_ineq hdiffOn hderiv_nonneg
    (fun ha hab ↦ two_point_deriv_ineq_of_isMatrixMonotoneOn hmono hdiff ha hab)

/-- Matrix monotonicity on `(0, ∞)` implies positive semidefiniteness of every finite Loewner
matrix `loewnerMatrix ψ x` at strictly increasing positive nodes `0 < x₁ < ⋯ < xₘ`. -/
theorem loewnerMatrix_posSemidef_of_isMatrixMonotoneOn {ψ : ℝ → ℝ}
    (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0)) :
    ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
      (loewnerMatrix ψ x).PosSemidef := by
  have hc1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0) := contDiffOn_of_isMatrixMonotoneOn hmono
  have hmono' := (isMatrixMonotoneOn_def ψ (Set.Ioi 0)).mp hmono
  intro m x hx hx_pos
  rcases eq_or_ne m 0 with rfl | hm
  · exact posSemidef_iff_dotProduct_mulVec.mpr ⟨isSymm_loewnerMatrix ψ x, fun v ↦ by simp⟩
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal x
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal x
  have hD_pos : D.PosDef := Matrix.PosDef.diagonal hx_pos
  have hsD : spectrum ℝ D ⊆ Set.Ioi 0 := spectrum_diagonal_subset hx_pos
  let H : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
  have hH_psd : H.PosSemidef := vecMulVec_self_posSemidef _
  have hH : H.IsHermitian := hH_psd.isHermitian
  let Dsa : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := ⟨D, hD.isSelfAdjoint⟩
  let Hsa : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := ⟨H, hH.isSelfAdjoint⟩
  let U : Matrix (Fin m) (Fin m) ℝ := hD.eigenvectorUnitary
  have hlimit_symm : (daleckiiKreinCLM ψ Dsa Hsa).IsSymm := by
    rw [daleckiiKreinCLM_apply]
    change (U * ((dividedDiffMatrix ψ D hD).map (algebraMap ℝ ℝ) ⊙ (Uᴴ * H * U)) * Uᴴ).IsHermitian
    have hmap : (dividedDiffMatrix ψ D hD).map (algebraMap ℝ ℝ) = dividedDiffMatrix ψ D hD := by
      ext; simp
    rw [hmap]
    exact Matrix.isHermitian_mul_mul_conjTranspose _
      ((isHermitian_dividedDiffMatrix ψ D hD).hadamard
        (Matrix.isHermitian_conjTranspose_mul_mul _ hH))
  have hlimit_psd : (daleckiiKreinCLM ψ Dsa Hsa).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hlimit_symm, fun v ↦ ?_⟩
    have hderiv := hasDerivAt_quad_spectralFun_add_smul hc1 Dsa Hsa 0 (by simpa [Dsa] using hsD) v
    have hslope : Tendsto (fun t : ℝ ↦
        t⁻¹ • (v ⬝ᵥ (cfc ψ (D + t • H) *ᵥ v) - v ⬝ᵥ (cfc ψ D *ᵥ v)))
        (𝓝[>] (0 : ℝ)) (𝓝 (v ⬝ᵥ (daleckiiKreinCLM ψ Dsa Hsa *ᵥ v))) := by
      simpa [Dsa, Hsa] using hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (0 : ℝ) ≤ t⁻¹ • (v ⬝ᵥ (cfc ψ (D + t • H) *ᵥ v) - v ⬝ᵥ (cfc ψ D *ᵥ v)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hDt_pos : (D + t • H).PosDef := hD_pos.add_posSemidef (hH_psd.smul ht.le)
      have hDt_herm : (D + t • H).IsHermitian := hDt_pos.isHermitian
      have hsDt : spectrum ℝ (D + t • H) ⊆ Set.Ioi 0 := by
        rw [hDt_herm.spectrum_real_eq_range_eigenvalues]
        rintro _ ⟨i, rfl⟩; exact hDt_pos.eigenvalues_pos i
      have hDDt : D ≤ D + t • H := by
        rw [Matrix.le_iff, add_sub_cancel_left]; exact hH_psd.smul ht.le
      have hcfc_le := Matrix.le_iff.mp (hmono' m D (D + t • H) hD hDt_herm hsD hsDt hDDt)
      have hdot := (posSemidef_iff_dotProduct_mulVec.mp hcfc_le).2 v
      have hsub : v ⬝ᵥ (cfc ψ (D + t • H) *ᵥ v) - v ⬝ᵥ (cfc ψ D *ᵥ v) =
          star v ⬝ᵥ ((cfc ψ (D + t • H) - cfc ψ D) *ᵥ v) := by
        simp [Matrix.sub_mulVec, dotProduct_sub, star_trivial]
      rw [hsub, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr ht.le) hdot
    simpa [star_trivial] using le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hconj_eq :
      Uᵀ * (daleckiiKreinCLM ψ Dsa Hsa) * U = dividedDiffMatrix ψ D hD ⊙ (Uᵀ * H * U) := by
    rw [daleckiiKreinCLM_apply]
    change Uᵀ * (U * ((dividedDiffMatrix ψ D hD).map (algebraMap ℝ ℝ) ⊙
      (Uᴴ * H * U)) * Uᴴ) * U = _
    have hmap : (dividedDiffMatrix ψ D hD).map (algebraMap ℝ ℝ) = dividedDiffMatrix ψ D hD := by
      ext; simp
    rw [hmap]; simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
    rw [hU_mul, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U, hU_mul, Matrix.one_mul]
  have hhad_psd : (dividedDiffMatrix ψ D hD ⊙ (Uᵀ * H * U)).PosSemidef := by
    rw [← hconj_eq]
    simpa [conjTranspose_eq_transpose_of_trivial] using hlimit_psd.conjTranspose_mul_mul_same U
  have hUcol_eq : ∀ i j : Fin m, (x i - hD.eigenvalues j) * U i j = 0 := fun i j ↦ by
    have heig := congrFun (hD.mulVec_eigenvectorBasis j) i
    have hlhs : (D *ᵥ ⇑(hD.eigenvectorBasis j)) i = x i * U i j := by
      simp [D, U, Matrix.mulVec_diagonal]
    have hrhs : (hD.eigenvalues j • ⇑(hD.eigenvectorBasis j)) i = hD.eigenvalues j * U i j := by
      simp [U]
    linarith
  have hUcol_unique : ∀ j : Fin m, ∃ πj : Fin m,
      x πj = hD.eigenvalues j ∧ (∀ i ≠ πj, U i j = 0) ∧ U πj j ^ 2 = 1 := by
    intro j
    have hnorm : ∑ i : Fin m, U i j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrFun (congrFun hU_mul j) j
    have hne_zero : ∃ πj : Fin m, U πj j ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : ∑ i : Fin m, U i j ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      linarith
    obtain ⟨πj, hπj⟩ := hne_zero
    have hxeig : x πj = hD.eigenvalues j :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hUcol_eq πj j)).resolve_right hπj)
    have hother : ∀ i ≠ πj, U i j = 0 := fun i hi ↦ (mul_eq_zero.mp (hUcol_eq i j)).resolve_left
      (by rw [← hxeig]; exact sub_ne_zero.mpr (hx.injective.ne hi))
    have hsq1 : U πj j ^ 2 = 1 := by
      have hsum : ∑ i : Fin m, U i j ^ 2 = U πj j ^ 2 :=
        Finset.sum_eq_single πj (fun i _ hi ↦ by simp [hother i hi])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      linarith
    exact ⟨πj, hxeig, hother, hsq1⟩
  choose π hπ_eig hπ_zero hπ_sq using hUcol_unique
  let w : Fin m → ℝ := fun j ↦ ∑ i : Fin m, U i j
  have hw_eq : ∀ j : Fin m, w j = U (π j) j := fun j ↦
    Finset.sum_eq_single (π j) (fun i _ hi ↦ hπ_zero j i hi) (fun h ↦ (h (Finset.mem_univ _)).elim)
  have hw_ne : ∀ j : Fin m, w j ≠ 0 := fun j h0 ↦ by
    have := hπ_sq j; rw [← hw_eq j, h0] at this; norm_num at this
  have hUHU : Uᵀ * H * U = Matrix.vecMulVec w w := by
    ext i j; simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, w]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hGamma_psd : (dividedDiffMatrix ψ D hD).PosSemidef := by
    let W : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j ↦ (w j)⁻¹)
    have hW_eq : dividedDiffMatrix ψ D hD =
        Wᵀ * (dividedDiffMatrix ψ D hD ⊙ (Uᵀ * H * U)) * W := by
      rw [hUHU]; ext i j
      simp only [W, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.hadamard_apply, Matrix.vecMulVec_apply]
      field_simp [hw_ne i, hw_ne j]
    rw [hW_eq]
    simpa [conjTranspose_eq_transpose_of_trivial] using hhad_psd.conjTranspose_mul_mul_same W
  have hπ_inj : Function.Injective π := by
    intro j₁ j₂ hjeq; by_contra hne
    have hdot0 : (Uᵀ * U) j₁ j₂ = 0 := by rw [hU_mul, Matrix.one_apply_ne hne]
    have hdot1 : (Uᵀ * U) j₁ j₂ = U (π j₁) j₁ * U (π j₂) j₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine (Finset.sum_eq_single (π j₁) (fun i _ hi ↦ by simp [hπ_zero j₁ i hi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      rw [hjeq]
    have hprod_ne : U (π j₁) j₁ * U (π j₂) j₂ ≠ 0 := mul_ne_zero
      (fun hz ↦ by have := hπ_sq j₁; rw [hz] at this; norm_num at this)
      (fun hz ↦ by have := hπ_sq j₂; rw [hz] at this; norm_num at this)
    exact hprod_ne (hdot1.symm.trans hdot0)
  let e : Fin m ≃ Fin m := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  have he_eig : ∀ i : Fin m, hD.eigenvalues (e.symm i) = x i := fun i ↦ by
    rw [← hπ_eig (e.symm i)]; exact congrArg x (e.apply_symm_apply i)
  have hsub_eq : loewnerMatrix ψ x = (dividedDiffMatrix ψ D hD).submatrix e.symm e.symm := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.submatrix_apply, he_eig]
    · have hne_eig : hD.eigenvalues (e.symm i) ≠ hD.eigenvalues (e.symm j) := by
        rw [he_eig i, he_eig j]; exact hx.injective.ne hij
      rw [loewnerMatrix_apply_of_ne ψ x hij, Matrix.submatrix_apply,
        dividedDiffMatrix_apply_of_ne ψ D hD hne_eig, he_eig i, he_eig j]
      have h1 : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.injective.ne hij)
      have h2 : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.injective.ne (Ne.symm hij))
      field_simp; ring
  rw [hsub_eq]; exact hGamma_psd.submatrix e.symm

/-- **Forward direction of Loewner's theorem on `(0, ∞)`**: if `ψ` is matrix monotone on
`Set.Ioi 0`, then `ψ` is `C¹` on `Set.Ioi 0` and every Loewner matrix `loewnerMatrix ψ x` at
strictly increasing positive points is positive semidefinite. -/
theorem loewners_theorem_forward {ψ : ℝ → ℝ} (hmono : IsMatrixMonotoneOn ψ (Set.Ioi 0)) :
    ContDiffOn ℝ 1 ψ (Set.Ioi 0) ∧
      ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
        (loewnerMatrix ψ x).PosSemidef :=
  ⟨contDiffOn_of_isMatrixMonotoneOn hmono, loewnerMatrix_posSemidef_of_isMatrixMonotoneOn hmono⟩

end ForwardDirection

/-! ### Converse Direction: `DifferentiableOn` + Loewner PSD Upgrades to `C¹` and Monotonicity -/

section ConverseDirection

private lemma deriv_nonneg_of_loewnerMatrix_posSemidef {ψ : ℝ → ℝ}
    (hpsd : ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
      (loewnerMatrix ψ x).PosSemidef) {x : ℝ} (hx : 0 < x) : 0 ≤ deriv ψ x := by
  have h1 := hpsd 1 (fun _ ↦ x) (fun _ _ h ↦ absurd h (by omega)) (fun _ ↦ hx)
  simpa using h1.diag_nonneg (i := 0)

private lemma slope_sq_le_deriv_mul_of_loewnerMatrix_posSemidef {ψ : ℝ → ℝ}
    (hpsd : ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
      (loewnerMatrix ψ x).PosSemidef) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((ψ b - ψ a) / (b - a)) ^ 2 ≤ deriv ψ a * deriv ψ b := by
  let x : Fin 2 → ℝ := twoVec a b
  have hx : StrictMono x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> simp [x, ha, ha.trans hab]
  have hdet := ((posSemidef_fin_two_iff (isSymm_loewnerMatrix ψ x)).mp (hpsd 2 x hx hx_pos)).2.2
  have h01 : loewnerMatrix ψ x 0 1 = (ψ b - ψ a) / (b - a) := by
    rw [loewnerMatrix_apply_of_ne ψ x zero_ne_one]
    simp only [x, twoVec_zero, twoVec_one]
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h2' : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp; ring
  simpa [h01, x] using hdet

/-- If `ψ` is differentiable on `(0, ∞)` and every finite Loewner matrix `loewnerMatrix ψ x` at
strictly increasing positive nodes is positive semidefinite, then `ψ` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_of_differentiableOn_loewnerMatrix_posSemidef {ψ : ℝ → ℝ}
    (hdiffOn : DifferentiableOn ℝ ψ (Set.Ioi 0))
    (hpsd : ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
      (loewnerMatrix ψ x).PosSemidef) : ContDiffOn ℝ 1 ψ (Set.Ioi 0) :=
  contDiffOn_of_two_point_deriv_ineq hdiffOn
    (fun _ hx ↦ deriv_nonneg_of_loewnerMatrix_posSemidef hpsd hx)
    (fun ha hab ↦ slope_sq_le_deriv_mul_of_loewnerMatrix_posSemidef hpsd ha hab)

/-- **Converse direction of Loewner's theorem (`C¹` form)**: if `ψ` is `C¹` on `(0, ∞)` and all
finite Loewner matrices at strictly increasing positive nodes are positive semidefinite, then `ψ`
is matrix monotone on `(0, ∞)`. -/
theorem loewners_theorem_converse_of_contDiffOn {ψ : ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0))
    (hpsd : ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
      (loewnerMatrix ψ x).PosSemidef) : IsMatrixMonotoneOn ψ (Set.Ioi 0) := by
  rw [isMatrixMonotoneOn_def]
  intro m A B hA _ hsA _ hAB
  have hP_psd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  let P : Matrix (Fin m) (Fin m) ℝ := B - A
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hAh : A.IsHermitian := hA
  have hA_pos : A.PosDef := by
    rw [hAh.posDef_iff_eigenvalues_pos]
    exact fun i ↦ hsA (hAh.eigenvalues_mem_spectrum_real i)
  let Asa : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := ⟨A, hAh.isSelfAdjoint⟩
  let Psa : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := ⟨P, hP_herm.isSelfAdjoint⟩
  have hγ_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      spectrum ℝ ((Asa + t • Psa : selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ) ⊆ Set.Ioi 0 := by
    intro t ht
    have ht_pos : (A + t • P).PosDef := hA_pos.add_posSemidef (hP_psd.smul ht.1)
    change spectrum ℝ (A + t • P) ⊆ Set.Ioi 0
    rw [ht_pos.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩; exact ht_pos.eigenvalues_pos i
  have hDK_psd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (daleckiiKreinCLM ψ (Asa + t • Psa) Psa).PosSemidef := by
    intro t ht
    let Mt : Matrix (Fin m) (Fin m) ℝ := Asa + t • Psa
    have hMt : Mt.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (Asa + t • Psa).2
    let S : Finset ℝ := Finset.univ.image hMt.eigenvalues
    let x : Fin S.card → ℝ := S.orderEmbOfFin rfl
    have hx_mono : StrictMono x := (S.orderEmbOfFin rfl).strictMono
    have hx_pos : ∀ j : Fin S.card, 0 < x j := fun j ↦ by
      rcases Finset.mem_image.mp (S.orderEmbOfFin_mem rfl j) with ⟨i, _, hi⟩
      change 0 < S.orderEmbOfFin rfl j
      rw [← hi]; exact hγ_spec t ht (hMt.eigenvalues_mem_spectrum_real i)
    have hσ_exists : ∀ i : Fin m, ∃ j : Fin S.card, x j = hMt.eigenvalues i := fun i ↦ by
      have hi_mem : hMt.eigenvalues i ∈ (S : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rwa [← Finset.range_orderEmbOfFin S rfl] at hi_mem
    choose σ hσ using hσ_exists
    have hGamma_eq : dividedDiffMatrix ψ Mt hMt = (loewnerMatrix ψ x).submatrix σ σ := by
      ext i₁ i₂; by_cases hij : hMt.eigenvalues i₁ = hMt.eigenvalues i₂
      · have hσeq : σ i₁ = σ i₂ := hx_mono.injective (by rw [hσ i₁, hσ i₂, hij])
        rw [dividedDiffMatrix_apply, hij, dslope_same, Matrix.submatrix_apply, hσeq,
          loewnerMatrix_apply_diag, hσ i₂]
      · have hσne : σ i₁ ≠ σ i₂ := fun heq ↦ hij (by rw [← hσ i₁, ← hσ i₂, heq])
        rw [dividedDiffMatrix_apply_of_ne ψ Mt hMt hij, Matrix.submatrix_apply,
          loewnerMatrix_apply_of_ne ψ x hσne, hσ i₁, hσ i₂]
        have h1 : hMt.eigenvalues i₂ - hMt.eigenvalues i₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
        have h2 : hMt.eigenvalues i₁ - hMt.eigenvalues i₂ ≠ 0 := sub_ne_zero.mpr hij
        field_simp; ring
    have hGamma_psd : (dividedDiffMatrix ψ Mt hMt).PosSemidef := by
      rw [hGamma_eq]; exact (hpsd S.card x hx_mono hx_pos).submatrix σ
    let U : Matrix (Fin m) (Fin m) ℝ := hMt.eigenvectorUnitary
    have hUPU : (Uᵀ * P * U).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hP_psd.conjTranspose_mul_mul_same U
    have hhad := hGamma_psd.hadamard hUPU
    rw [daleckiiKreinCLM_apply]
    change (U * ((dividedDiffMatrix ψ Mt hMt).map (algebraMap ℝ ℝ) ⊙ (Uᴴ * P * U)) * Uᴴ).PosSemidef
    have hmap : (dividedDiffMatrix ψ Mt hMt).map (algebraMap ℝ ℝ) = dividedDiffMatrix ψ Mt hMt := by
      ext; simp
    rw [hmap]
    simpa [conjTranspose_eq_transpose_of_trivial] using hhad.mul_mul_conjTranspose_same U
  have hcfc_symm : (cfc ψ B - cfc ψ A).IsSymm :=
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate ψ B)).sub
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate ψ A))
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]; refine ⟨hcfc_symm, fun v ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ v ⬝ᵥ (cfc ψ (A + t • P) *ᵥ v)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (v ⬝ᵥ (daleckiiKreinCLM ψ (Asa + t • Psa) Psa *ᵥ v)) t := fun t ht ↦
    hasDerivAt_quad_spectralFun_add_smul hc1 Asa Psa t (hγ_spec t ht) v
  have hg01 : g 0 ≤ g 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hg_deriv t ht).differentiableAt.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hg_deriv t (interior_subset ht)).deriv]
      simpa [star_trivial] using
        (posSemidef_iff_dotProduct_mulVec.mp (hDK_psd t (interior_subset ht))).2 v)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = v ⬝ᵥ (cfc ψ A *ᵥ v) := by simp [g]
  have hg1 : g 1 = v ⬝ᵥ (cfc ψ B *ᵥ v) := by simp [g, P]
  have hsub : star v ⬝ᵥ ((cfc ψ B - cfc ψ A) *ᵥ v) =
      v ⬝ᵥ (cfc ψ B *ᵥ v) - v ⬝ᵥ (cfc ψ A *ᵥ v) := by
    simp [Matrix.sub_mulVec, dotProduct_sub, star_trivial]
  linarith

/-- **Converse direction of Loewner's theorem (`DifferentiableOn` form)**: if `ψ` is
differentiable on `(0, ∞)` and all finite Loewner matrices at strictly increasing positive nodes
are positive semidefinite, then `ψ` is matrix monotone on `(0, ∞)`. -/
theorem loewners_theorem_converse {ψ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ψ (Set.Ioi 0))
    (hpsd : ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
      (loewnerMatrix ψ x).PosSemidef) : IsMatrixMonotoneOn ψ (Set.Ioi 0) :=
  loewners_theorem_converse_of_contDiffOn
    (contDiffOn_of_differentiableOn_loewnerMatrix_posSemidef hdiff hpsd) hpsd

end ConverseDirection

/-! ### Full Equivalences (`thm:loewnersmatrixtheorem`) -/

/-- **Loewner's theorem on matrix monotone functions (`C¹` equivalence on `(0, ∞)`)**:
`ψ` is matrix monotone on `Set.Ioi 0` if and only if `ψ` is `C¹` on `Set.Ioi 0` and every finite
Loewner matrix `loewnerMatrix ψ x` at strictly increasing positive points is positive
semidefinite. -/
theorem loewners_theorem_iff (ψ : ℝ → ℝ) :
    IsMatrixMonotoneOn ψ (Set.Ioi 0) ↔
      ContDiffOn ℝ 1 ψ (Set.Ioi 0) ∧
        ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
          (loewnerMatrix ψ x).PosSemidef :=
  ⟨loewners_theorem_forward, fun ⟨hc1, hpsd⟩ ↦ loewners_theorem_converse_of_contDiffOn hc1 hpsd⟩

/-- **Loewner's theorem on matrix monotone functions (`DifferentiableOn` equivalence on `(0, ∞)`)**:
`ψ` is matrix monotone on `Set.Ioi 0` if and only if `ψ` is differentiable on `Set.Ioi 0` and
every finite Loewner matrix `loewnerMatrix ψ x` at strictly increasing positive points is positive
semidefinite. -/
theorem loewners_theorem_iff_differentiableOn (ψ : ℝ → ℝ) :
    IsMatrixMonotoneOn ψ (Set.Ioi 0) ↔
      DifferentiableOn ℝ ψ (Set.Ioi 0) ∧
        ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → (∀ i, 0 < x i) →
          (loewnerMatrix ψ x).PosSemidef :=
  ⟨fun hmono ↦
      ⟨(contDiffOn_of_isMatrixMonotoneOn hmono).differentiableOn (by simp),
        loewnerMatrix_posSemidef_of_isMatrixMonotoneOn hmono⟩,
    fun ⟨hdiff, hpsd⟩ ↦ loewners_theorem_converse hdiff hpsd⟩

end Papers.arxiv_2605_29448

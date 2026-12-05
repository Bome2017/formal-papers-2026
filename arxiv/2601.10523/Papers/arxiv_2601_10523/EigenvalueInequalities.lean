module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Liu, "Some Eigenvalue Inequalities
   for the Schrödinger Operator on Integer Lattices", arXiv:2601.10523 (v1, 2026-01-15),
   https://arxiv.org/abs/2601.10523. Original paper copyright (c) 2026 Wentao Liu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10523.KeyEstimates
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Universal Eigenvalue Inequalities for the Lattice Schrödinger Operator

This module proves the main eigenvalue inequalities of Wentao Liu, *"Some Eigenvalue Inequalities
for the Schrödinger Operator on Integer Lattices"* (`arXiv:2601.10523v1`), together with their
constant-density specializations ($\rho \equiv 1$):

- `Papers.arxiv_2601_10523.yang_first_inequality`: Yang's first type inequality for
  $\widetilde{H} = \rho^{-1}(-\Delta + V)$ on any finite $\Omega \subset \mathbb{Z}^n$ with
  $1 \le k \le |\Omega| - 1$.
- `Papers.arxiv_2601_10523.yang_second_inequality`: Yang's second type inequality.
- `Papers.arxiv_2601_10523.hile_protter_inequality` and
  `Papers.arxiv_2601_10523.hile_protter_inequality_ennreal`: Hile–Protter type inequality in
  $\mathbb{R}$ (under $\lambda_{k-1} < \lambda_k$) and unconditionally in
  $\mathbb{R}_{\ge 0}^\infty$.
- `Papers.arxiv_2601_10523.payne_polya_weinberger_inequality`: Payne–Pólya–Weinberger (PPW) type
  inequality.
- Unit-density corollaries (`ρ = fun _ ↦ 1`).

## Main declarations

- `Papers.arxiv_2601_10523.pos_dim_of_one_le_card_sub_one`: positivity $0 < n$ whenever
  $\Omega \subset \mathbb{Z}^n$ satisfies $1 \le k \le |\Omega| - 1$.
- `Papers.arxiv_2601_10523.densityMin`, `Papers.arxiv_2601_10523.densityMax`: exact minimum
  and maximum of $\rho$ on nonempty finite domains $\Omega$.
- `Papers.arxiv_2601_10523.yang_first_inequality`,
  `Papers.arxiv_2601_10523.yang_second_inequality`,
  `Papers.arxiv_2601_10523.hile_protter_inequality`,
  `Papers.arxiv_2601_10523.hile_protter_inequality_ennreal`,
  `Papers.arxiv_2601_10523.payne_polya_weinberger_inequality`.
- `Papers.arxiv_2601_10523.yang_first_inequality_unit_density`,
  `Papers.arxiv_2601_10523.yang_second_inequality_unit_density`,
  `Papers.arxiv_2601_10523.hile_protter_inequality_unit_density`,
  `Papers.arxiv_2601_10523.hile_protter_inequality_ennreal_unit_density`,
  `Papers.arxiv_2601_10523.payne_polya_weinberger_inequality_unit_density`.

## Source correspondence

- `On_Schodinger_Equation.tex`:
  - Section 1 & Section 3, Theorem 1.1 (, eq. (1.1), `yang_first_inequality`)
  - Section 1 & Section 3, Theorem 1.2 (, eq. (1.2), `yang_second_inequality`)
  - Section 1 & Section 3, Theorem 1.3 (, eq. (1.3), `hile_protter_inequality`,
    `hile_protter_inequality_ennreal`)
  - Section 1 & Section 3, Theorem 1.4 (, eq. (1.4),
    `payne_polya_weinberger_inequality`)
  - Section 1, line 294 (`*_unit_density` corollaries for $\rho \equiv 1$)

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2601_10523

/-! ### Ambient Dimension and Density Extremal Helpers -/

section DensityAndDimension

/-- Any finite subset `Ω : Finset (Fin n → ℤ)` satisfying `1 ≤ k` and `k ≤ Ω.card - 1`
has `2 ≤ Ω.card` and positive ambient lattice dimension `0 < n`. -/
lemma pos_dim_of_one_le_card_sub_one {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have hle : Ω.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ ↦ funext fun i ↦ Fin.elim0 i
  omega

/-- Minimum value $\rho_{\min} = \min_{x \in \Omega} \rho(x)$ on a nonempty finite subset `Ω`. -/
noncomputable def densityMin {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) : ℝ :=
  Ω.inf' hΩ ρ

/-- Definitional unfolding of `densityMin`. -/
lemma densityMin_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) :
    densityMin Ω hΩ ρ = Ω.inf' hΩ ρ := rfl

/-- Maximum value $\rho_{\max} = \max_{x \in \Omega} \rho(x)$ on a nonempty finite subset `Ω`. -/
noncomputable def densityMax {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) : ℝ :=
  Ω.sup' hΩ ρ

/-- Definitional unfolding of `densityMax`. -/
lemma densityMax_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) :
    densityMax Ω hΩ ρ = Ω.sup' hΩ ρ := rfl

lemma densityMin_pos {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    0 < densityMin Ω hΩ ρ := by
  rw [densityMin_def]
  exact (Finset.lt_inf'_iff hΩ).mpr fun x hx ↦ hρ x hx

lemma densityMax_pos {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    0 < densityMax Ω hΩ ρ := by
  rw [densityMax_def]
  obtain ⟨x, hx⟩ := hΩ
  exact lt_of_lt_of_le (hρ x hx) (Finset.le_sup' ρ hx)

lemma densityMin_le {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) {x : Fin n → ℤ} (hx : x ∈ Ω) :
    densityMin Ω hΩ ρ ≤ ρ x := by
  rw [densityMin_def]
  exact Finset.inf'_le ρ hx

lemma le_densityMax {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (ρ : (Fin n → ℤ) → ℝ) {x : Fin n → ℤ} (hx : x ∈ Ω) :
    ρ x ≤ densityMax Ω hΩ ρ := by
  rw [densityMax_def]
  exact Finset.le_sup' ρ hx

@[simp]
lemma densityMin_unit {n : ℕ} (Ω : Finset (Fin n → ℤ)) (hΩ : Ω.Nonempty) :
    densityMin Ω hΩ (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [densityMin_def]
  have ⟨x, hx⟩ := hΩ
  exact le_antisymm (Finset.inf'_le (fun _ ↦ (1 : ℝ)) hx)
    (Finset.le_inf' hΩ (fun _ ↦ (1 : ℝ)) fun _ _ ↦ le_rfl)

@[simp]
lemma densityMax_unit {n : ℕ} (Ω : Finset (Fin n → ℤ)) (hΩ : Ω.Nonempty) :
    densityMax Ω hΩ (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [densityMax_def]
  have ⟨x, hx⟩ := hΩ
  exact le_antisymm (Finset.sup'_le hΩ (fun _ ↦ (1 : ℝ)) fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ ↦ (1 : ℝ)) hx)

end DensityAndDimension

/-! ### Coordinate Summation and Antisymmetry Helpers -/

section CoordinateAggregation

private lemma sum_symm_mul_sub_eq_zero {ι : Type*} [Fintype ι]
    (S : ι → ι → ℝ) (hS : ∀ i j, S i j = S j i) (f : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, S i j * (f i - f j) = 0 := by
  have hswap :
      (∑ i : ι, ∑ j : ι, S i j * (f i - f j)) =
        ∑ i : ι, ∑ j : ι, S i j * (f j - f i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS i j]
  have hadd :
      (∑ i : ι, ∑ j : ι, S i j * (f i - f j)) +
        (∑ i : ι, ∑ j : ι, S i j * (f j - f i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    ring
  linarith

private lemma sum_fourierCoeff_sq_antisymm {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) {k : ℕ} (hk : k ≤ Ω.card)
    (w : Fin k → Fin k → ℝ) (hw : ∀ i j, w i j = w j i) :
    ∑ i : Fin k, ∑ j : Fin k,
      w i j *
        (schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩ -
          schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
        fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 = 0 := by
  let S : Fin k → Fin k → ℝ := fun i j ↦
    w i j * fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2
  have hS : ∀ i j, S i j = S j i := by
    intro i j
    dsimp only [S]
    rw [hw i j, fourierCoeff_comm Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩]
  have h0 := sum_symm_mul_sub_eq_zero S hS
    (fun i : Fin k ↦ schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩)
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [S]
  ring

private lemma sum_coordFun_diag_ge {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n)
    (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    1 / (2 * densityMax Ω hΩ ρ) - schrodingerEigenvalue Ω V ρ hn hρ i / 2 ≤
      ∑ α : Fin n,
        ((1 / (2 * (n : ℝ))) *
            (∑ x ∈ Ω,
              latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i) x ^ 2 *
                (2 * (n : ℝ))) -
          gradCorrection Ω (coordFun α)
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i))) := by
  let ui := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)
  have hsplit :
      (∑ α : Fin n,
          ((1 / (2 * (n : ℝ))) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) -
            gradCorrection Ω (coordFun α) ui)) =
        (n : ℝ) * ((1 / (2 * (n : ℝ))) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ)))) -
          ∑ α : Fin n, gradCorrection Ω (coordFun α) ui := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcancel :
      (n : ℝ) * ((1 / (2 * (n : ℝ))) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ)))) =
        (1 / 2 : ℝ) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) := by
    field_simp [hn_ne]
  have hnorm_lb := sum_eigenfunction_sq_ge Ω V ρ hn hρ
    (densityMax_pos Ω hΩ ρ hρ) (fun x hx ↦ le_densityMax Ω hΩ ρ hx) i
  have hgrad_ub := sum_gradCorrection_coordFun_le hn hV hρ i
  rw [hsplit, hcancel]
  have h1 : 1 / (2 * densityMax Ω hΩ ρ) ≤
      (1 / 2 : ℝ) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) := by
    calc 1 / (2 * densityMax Ω hΩ ρ) = (1 / 2 : ℝ) * (1 / densityMax Ω hΩ ρ) := by ring
      _ ≤ (1 / 2 : ℝ) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hnorm_lb (by norm_num)
  linarith

private lemma sum_coordFun_grad_rhs_le {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n)
    (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    (∑ α : Fin n, 4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x ^ 2 *
        (2 * (n : ℝ))) ≤
      2 * schrodingerEigenvalue Ω V ρ hn hρ i / ((n : ℝ) * densityMin Ω hΩ ρ) := by
  let G := SimpleGraph.intLatticeGraph n
  let B := closedNeighborFinset G Ω
  let ui := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)
  have hmin_pos : 0 < densityMin Ω hΩ ρ := densityMin_pos Ω hΩ ρ hρ
  have hinv_le : ∀ x ∈ Ω, (ρ x)⁻¹ ≤ (densityMin Ω hΩ ρ)⁻¹ := fun x hx ↦
    inv_anti₀ hmin_pos (densityMin_le Ω hΩ ρ hx)
  have hstep1 :
      (∑ α : Fin n, ∑ x ∈ Ω, (ρ x)⁻¹ *
          carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ))) ≤
        (densityMin Ω hΩ ρ)⁻¹ *
          ∑ α : Fin n, ∑ x ∈ B,
            carreDuChampBilin G (coordFun α) ui x ^ 2 * (G.degree x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [Finset.mul_sum]
    have hΩ_le :
        (∑ x ∈ Ω, (ρ x)⁻¹ * carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ))) ≤
          ∑ x ∈ Ω, (densityMin Ω hΩ ρ)⁻¹ *
            (carreDuChampBilin G (coordFun α) ui x ^ 2 * (G.degree x : ℝ)) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [SimpleGraph.intLatticeGraph_degree]
      push_cast
      calc (ρ x)⁻¹ * carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ))
          = (ρ x)⁻¹ * (carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ))) := by ring
        _ ≤ (densityMin Ω hΩ ρ)⁻¹ *
              (carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (hinv_le x hx)
              (mul_nonneg (sq_nonneg _) (by positivity))
    have hB_le :
        (∑ x ∈ Ω, (densityMin Ω hΩ ρ)⁻¹ *
            (carreDuChampBilin G (coordFun α) ui x ^ 2 * (G.degree x : ℝ))) ≤
          ∑ x ∈ B, (densityMin Ω hΩ ρ)⁻¹ *
            (carreDuChampBilin G (coordFun α) ui x ^ 2 * (G.degree x : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_closedNeighborFinset G Ω) fun x _ _ ↦
        mul_nonneg (inv_nonneg.mpr hmin_pos.le)
          (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    exact hΩ_le.trans hB_le
  have hcoord :
      (∑ α : Fin n, ∑ x ∈ B, carreDuChampBilin G (coordFun α) ui x ^ 2 * (G.degree x : ℝ)) ≤
        (1 / (2 * (n : ℝ))) * schrodingerEigenvalue Ω V ρ hn hρ i := by
    have h1 := sum_carreDuChampBilin_coord_sq_le_finset Ω
      (fun x hx ↦ latticeZeroExt_notMem (schrodingerEigenfunction Ω V ρ hn hρ i) hx)
    have h2 := sum_carreDuChamp_eigenfunction_le hn hV hρ i
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmin_ne : densityMin Ω hΩ ρ ≠ 0 := hmin_pos.ne'
  calc (∑ α : Fin n, 4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
          carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ)))
      = 4 * ∑ α : Fin n, ∑ x ∈ Ω, (ρ x)⁻¹ *
          carreDuChampBilin G (coordFun α) ui x ^ 2 * (2 * (n : ℝ)) := by
          rw [Finset.mul_sum]
    _ ≤ 4 * ((densityMin Ω hΩ ρ)⁻¹ *
          ∑ α : Fin n, ∑ x ∈ B,
            carreDuChampBilin G (coordFun α) ui x ^ 2 * (G.degree x : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep1 (by norm_num)
    _ ≤ 4 * ((densityMin Ω hΩ ρ)⁻¹ *
          ((1 / (2 * (n : ℝ))) * schrodingerEigenvalue Ω V ρ hn hρ i)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hmin_pos.le)) (by norm_num)
    _ = 2 * schrodingerEigenvalue Ω V ρ hn hρ i / ((n : ℝ) * densityMin Ω hΩ ρ) := by
        field_simp [hn_ne, hmin_ne]
        ring

private lemma sum_coordFun_diag_mul_ge {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (hΩ : Ω.Nonempty) (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n)
    (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    {k : ℕ} (hk : k < Ω.card) (i : Fin k) :
    let lam := schrodingerEigenvalue Ω V ρ hn hρ
    let ρmax := densityMax Ω hΩ ρ
    (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2) ≤
      (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
        ∑ α : Fin n,
          ((1 / (2 * (n : ℝ))) *
              (∑ x ∈ Ω,
                latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                  (2 * (n : ℝ))) -
            gradCorrection Ω (coordFun α)
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) :=
  mul_le_mul_of_nonneg_left
    (sum_coordFun_diag_ge Ω hΩ V ρ hn hV hρ ⟨i.1, by omega⟩)
    (sub_nonneg.mpr (monotone_schrodingerEigenvalue Ω V ρ hn hρ
      (Fin.le_def.mpr (Nat.le_of_lt i.isLt))))

end CoordinateAggregation

/-! ### Main Universal Eigenvalue Inequalities (Theorems 1.1–1.4) -/

section MainInequalities

/-- Yang's first type inequality for the Dirichlet Schrödinger operator
$\widetilde{H} = \rho^{-1}(-\Delta + V)$ on any finite subset $\Omega \subset \mathbb{Z}^n$
and any $1 \le k \le |\Omega| - 1$. -/
theorem yang_first_inequality (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    let lam := schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ
    let ρmin := densityMin Ω (Finset.card_pos.mp (by omega)) ρ
    let ρmax := densityMax Ω (Finset.card_pos.mp (by omega)) ρ
    ∑ i : Fin k,
      (lam ⟨k, by omega⟩ - lam ⟨i.1, by omega⟩) *
        (lam ⟨k, by omega⟩ * (ρmin / ρmax - ρmin * lam ⟨i.1, by omega⟩) -
          lam ⟨i.1, by omega⟩ * (ρmin / ρmax - ρmin * lam ⟨i.1, by omega⟩ + 4 / (n : ℝ))) ≤ 0 := by
  intro lam ρmin ρmax
  obtain ⟨hn, hΩ, hk⟩ : 0 < n ∧ Ω.Nonempty ∧ k < Ω.card :=
    ⟨pos_dim_of_one_le_card_sub_one hk1 hk2, Finset.card_pos.mp (by omega), by omega⟩
  have hmode : ∀ i : Fin k,
      (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) ^ 2 *
          (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2) ≤
        (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
          (2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin)) -
        ∑ α : Fin n, ∑ j : Fin k,
          (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
          (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
          (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
    intro i
    have hgap_nonneg : 0 ≤ lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ :=
      sub_nonneg.mpr (monotone_schrodingerEigenvalue Ω V ρ hn hρ
        (Fin.le_def.mpr (Nat.le_of_lt i.isLt)))
    have hcoord_sum :
        (∑ α : Fin n,
            ((lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
              ((1 / (2 * (n : ℝ))) *
                  (∑ x ∈ Ω,
                    latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                      (2 * (n : ℝ))) -
                gradCorrection Ω (coordFun α)
                  (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) +
            ∑ j : Fin k,
              (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
              (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2)) ≤
          2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin) := by
      have hpoint : ∀ α : Fin n,
          (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
              ((1 / (2 * (n : ℝ))) *
                  (∑ x ∈ Ω,
                    latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                      (2 * (n : ℝ))) -
                gradCorrection Ω (coordFun α)
                  (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) +
            ∑ j : Fin k,
              (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
              (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 ≤
            4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
              carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
                (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
              (2 * (n : ℝ)) := fun α ↦
        yang_key_estimate_one Ω V ρ hn hρ (coordFun α)
          (graphLaplacian_coordFun n α) (graphLaplacian_coordFun_sq n α) hk i
      exact (Finset.sum_le_sum fun α _ ↦ hpoint α).trans
        (sum_coordFun_grad_rhs_le Ω hΩ V ρ hn hV hρ ⟨i.1, by omega⟩)
    have hmul := mul_le_mul_of_nonneg_left hcoord_sum hgap_nonneg
    have hdiag2 := mul_le_mul_of_nonneg_left
      (sum_coordFun_diag_mul_ge Ω hΩ V ρ hn hV hρ hk i) hgap_nonneg
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hmul
    have hsq_eq :
        (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
            ((lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
              (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2)) =
          (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) ^ 2 *
            (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2) := by ring
    have hf_eq :
        (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
            (∑ α : Fin n, ∑ j : Fin k,
              (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
              (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) =
          ∑ α : Fin n, ∑ j : Fin k,
            (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
            (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
            (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ hmode i
  have hantisymm :
      (∑ i : Fin k, ∑ α : Fin n, ∑ j : Fin k,
          (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
          (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
          (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    exact sum_fourierCoeff_sq_antisymm Ω V ρ hn hρ (coordFun α) hk.le
      (fun i j ↦ (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩))
      fun i j ↦ mul_comm _ _
  rw [Finset.sum_sub_distrib, hantisymm, sub_zero] at hsum
  have hρmin_pos : 0 < ρmin := densityMin_pos Ω hΩ ρ hρ
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * ρmin)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hρmin_ne : ρmin ≠ 0 := hρmin_pos.ne'
  have hlhs_eq :
      2 * ρmin *
          (∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) ^ 2 *
            (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2)) =
        ∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) ^ 2 *
          (ρmin / ρmax - ρmin * lam ⟨i.1, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs_eq :
      2 * ρmin *
          (∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
            (2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin))) =
        ∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
          ((4 / (n : ℝ)) * lam ⟨i.1, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hn_ne, hρmin_ne]
    ring
  rw [hlhs_eq, hrhs_eq, ← sub_nonpos, ← Finset.sum_sub_distrib] at hscaled
  refine le_trans (le_of_eq ?_) hscaled
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Yang's second type inequality for the Dirichlet Schrödinger operator
$\widetilde{H} = \rho^{-1}(-\Delta + V)$ on any finite subset $\Omega \subset \mathbb{Z}^n$
and any $1 \le k \le |\Omega| - 1$. -/
theorem yang_second_inequality (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    let lam := schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ
    let ρmin := densityMin Ω (Finset.card_pos.mp (by omega)) ρ
    let ρmax := densityMax Ω (Finset.card_pos.mp (by omega)) ρ
    lam ⟨k, by omega⟩ * (1 - (ρmax / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) ≤
      (1 / (k : ℝ)) * (1 + 4 * ρmax / ((n : ℝ) * ρmin)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ -
        (ρmax / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ ^ 2 := by
  intro lam ρmin ρmax
  obtain ⟨hn, hΩ, hk⟩ : 0 < n ∧ Ω.Nonempty ∧ k < Ω.card :=
    ⟨pos_dim_of_one_le_card_sub_one hk1 hk2, Finset.card_pos.mp (by omega), by omega⟩
  have hmode : ∀ i : Fin k,
      (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (1 / ρmax - lam ⟨i.1, by omega⟩) ≤
        4 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin) -
        ∑ α : Fin n, ∑ j : Fin k,
          (2 * lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
    intro i
    have hpoint : ∀ α : Fin n,
        2 * ((lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
            ((1 / (2 * (n : ℝ))) *
                (∑ x ∈ Ω,
                  latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                    (2 * (n : ℝ))) -
              gradCorrection Ω (coordFun α)
                (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)))) +
          ∑ j : Fin k,
            (2 * lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
            (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 ≤
          2 * (4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
            (2 * (n : ℝ))) := by
      intro α
      have h1 := yang_key_estimate_one Ω V ρ hn hρ (coordFun α)
        (graphLaplacian_coordFun n α) (graphLaplacian_coordFun_sq n α) hk i
      have h2 := yang_key_estimate_two Ω V ρ hn hρ (coordFun α)
        (graphLaplacian_coordFun n α) (graphLaplacian_coordFun_sq n α) hk i
      have hsum_j :
          (∑ j : Fin k,
              (lam ⟨k, hk⟩ - lam ⟨j.1, by omega⟩) *
              (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) +
            (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
              (∑ j : Fin k,
                (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
                fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) =
            ∑ j : Fin k,
              (2 * lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
              (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith
    have hsum_α := Finset.sum_le_sum fun α (_ : α ∈ (Finset.univ : Finset (Fin n))) ↦ hpoint α
    have hrhs_pull :
        (∑ α : Fin n, 2 * (4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
            (2 * (n : ℝ)))) =
          2 * ∑ α : Fin n, 4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
            (2 * (n : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrhs_pull] at hsum_α
    have hdiag := sum_coordFun_diag_mul_ge Ω hΩ V ρ hn hV hρ hk i
    have hrhs :
        (∑ α : Fin n, 4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
            (2 * (n : ℝ))) ≤
          2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin) :=
      sum_coordFun_grad_rhs_le Ω hΩ V ρ hn hV hρ ⟨i.1, by omega⟩
    have hdiag2 := mul_le_mul_of_nonneg_left hdiag (by norm_num : (0 : ℝ) ≤ 2)
    have hrhs2 := mul_le_mul_of_nonneg_left hrhs (by norm_num : (0 : ℝ) ≤ 2)
    have h2_eq :
        2 * ((lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
            (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2)) =
          (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (1 / ρmax - lam ⟨i.1, by omega⟩) := by ring
    have h4_eq :
        2 * (2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin)) =
          4 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin) := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ hmode i
  have hantisymm :
      (∑ i : Fin k, ∑ α : Fin n, ∑ j : Fin k,
          (2 * lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    exact sum_fourierCoeff_sq_antisymm Ω V ρ hn hρ (coordFun α) hk.le
      (fun i j ↦ 2 * lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩)
      fun i j ↦ by ring
  rw [Finset.sum_sub_distrib, hantisymm, sub_zero] at hsum
  have hρmax_pos : 0 < ρmax := densityMax_pos Ω hΩ ρ hρ
  have hρmin_pos : 0 < ρmin := densityMin_pos Ω hΩ ρ hρ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ρmax / (k : ℝ))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hρmin_ne : ρmin ≠ 0 := hρmin_pos.ne'
  have hρmax_ne : ρmax ≠ 0 := hρmax_pos.ne'
  have hlhs_eq :
      (ρmax / (k : ℝ)) *
          (∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (1 / ρmax - lam ⟨i.1, by omega⟩)) =
        lam ⟨k, hk⟩ * (1 - (ρmax / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) -
          (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ +
          (ρmax / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ ^ 2 := by
    have hsplit :
        (∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (1 / ρmax - lam ⟨i.1, by omega⟩)) =
          lam ⟨k, hk⟩ * ((k : ℝ) * (1 / ρmax) - ∑ i : Fin k, lam ⟨i.1, by omega⟩) -
            (1 / ρmax) * (∑ i : Fin k, lam ⟨i.1, by omega⟩) +
            ∑ i : Fin k, lam ⟨i.1, by omega⟩ ^ 2 := by
      have hterm :
          (∑ i : Fin k, (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) * (1 / ρmax - lam ⟨i.1, by omega⟩)) =
            ∑ i : Fin k,
              (lam ⟨k, hk⟩ * (1 / ρmax) - lam ⟨k, hk⟩ * lam ⟨i.1, by omega⟩ -
                (1 / ρmax) * lam ⟨i.1, by omega⟩ + lam ⟨i.1, by omega⟩ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hconst : (∑ _i : Fin k, lam ⟨k, hk⟩ * (1 / ρmax)) =
          lam ⟨k, hk⟩ * ((k : ℝ) * (1 / ρmax)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hconst, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hsplit]
    field_simp [hk_ne, hρmax_ne]
  have hrhs_eq :
      (ρmax / (k : ℝ)) * (∑ i : Fin k, 4 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin)) =
        (4 * ρmax / ((n : ℝ) * ρmin * (k : ℝ))) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlhs_eq, hrhs_eq] at hscaled
  have hgoal_rhs :
      (1 / (k : ℝ)) * (1 + 4 * ρmax / ((n : ℝ) * ρmin)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ -
          (ρmax / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ ^ 2 =
        (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ +
          (4 * ρmax / ((n : ℝ) * ρmin * (k : ℝ))) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ -
          (ρmax / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ ^ 2 := by
    ring
  linarith

/-- Hile–Protter type inequality for the Dirichlet Schrödinger operator
$\widetilde{H} = \rho^{-1}(-\Delta + V)$ on any finite subset $\Omega \subset \mathbb{Z}^n$
for $1 \le k \le |\Omega| - 1$ with $\lambda_{k-1} < \lambda_k$. -/
theorem hile_protter_inequality (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1)
    (hgap :
      schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ ⟨k - 1, by omega⟩ <
        schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ ⟨k, by omega⟩) :
    let lam := schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ
    let ρmin := densityMin Ω (Finset.card_pos.mp (by omega)) ρ
    let ρmax := densityMax Ω (Finset.card_pos.mp (by omega)) ρ
    ((n : ℝ) * (k : ℝ) / 4) * (ρmin / ρmax - (ρmin / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) ≤
      ∑ i : Fin k, lam ⟨i.1, by omega⟩ / (lam ⟨k, by omega⟩ - lam ⟨i.1, by omega⟩) := by
  intro lam ρmin ρmax
  obtain ⟨hn, hΩ, hk⟩ : 0 < n ∧ Ω.Nonempty ∧ k < Ω.card :=
    ⟨pos_dim_of_one_le_card_sub_one hk1 hk2, Finset.card_pos.mp (by omega), by omega⟩
  have hmode : ∀ i : Fin k,
      1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2 ≤
        (2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin)) / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) -
        ∑ α : Fin n, ∑ j : Fin k,
          (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
    intro i
    have hi_le : lam ⟨i.1, by omega⟩ ≤ lam ⟨k - 1, by omega⟩ :=
      monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
    have hgap_i : 0 < lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ := sub_pos.mpr (lt_of_le_of_lt hi_le hgap)
    have hpoint : ∀ α : Fin n,
        ((1 / (2 * (n : ℝ))) *
            (∑ x ∈ Ω,
              latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                (2 * (n : ℝ))) -
          gradCorrection Ω (coordFun α)
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) +
          ∑ j : Fin k,
            (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 ≤
          (4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α)
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
            (2 * (n : ℝ))) / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) := by
      intro α
      have h2 := yang_key_estimate_two Ω V ρ hn hρ (coordFun α)
        (graphLaplacian_coordFun n α) (graphLaplacian_coordFun_sq n α) hk i
      have hdiv := div_le_div_of_nonneg_right h2 hgap_i.le
      have hcancel :
          (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) *
              (((1 / (2 * (n : ℝ))) *
                  (∑ x ∈ Ω,
                    latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                      (2 * (n : ℝ))) -
                gradCorrection Ω (coordFun α)
                  (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) +
                ∑ j : Fin k,
                  (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
                  fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) /
              (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) =
            ((1 / (2 * (n : ℝ))) *
                (∑ x ∈ Ω,
                  latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
                    (2 * (n : ℝ))) -
              gradCorrection Ω (coordFun α)
                (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) +
              ∑ j : Fin k,
                (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
                fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
        field_simp [hgap_i.ne']
      rwa [hcancel] at hdiv
    have hsum_α := Finset.sum_le_sum fun α (_ : α ∈ (Finset.univ : Finset (Fin n))) ↦ hpoint α
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum_α
    have hdiag := sum_coordFun_diag_ge Ω hΩ V ρ hn hV hρ ⟨i.1, by omega⟩
    have hrhs := div_le_div_of_nonneg_right
      (sum_coordFun_grad_rhs_le Ω hΩ V ρ hn hV hρ ⟨i.1, by omega⟩) hgap_i.le
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ hmode i
  have hantisymm :
      (∑ i : Fin k, ∑ α : Fin n, ∑ j : Fin k,
          (lam ⟨i.1, by omega⟩ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ (coordFun α) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 := sum_fourierCoeff_sq_antisymm Ω V ρ hn hρ (coordFun α) hk.le
      (fun _ _ ↦ (1 : ℝ)) fun _ _ ↦ rfl
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  nth_rw 2 [Finset.sum_sub_distrib] at hsum
  rw [hantisymm, sub_zero] at hsum
  have hρmin_pos : 0 < ρmin := densityMin_pos Ω hΩ ρ hρ
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ) * ρmin / 2)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k).ne'
  have hρmin_ne : ρmin ≠ 0 := hρmin_pos.ne'
  have hlhs_eq :
      ((n : ℝ) * ρmin / 2) * (∑ i : Fin k, (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2)) =
        ((n : ℝ) * (k : ℝ) / 4) *
          (ρmin / ρmax - (ρmin / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) := by
    have hsplit :
        (∑ i : Fin k, (1 / (2 * ρmax) - lam ⟨i.1, by omega⟩ / 2)) =
          (k : ℝ) / (2 * ρmax) - (1 / 2 : ℝ) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div]
      ring
    rw [hsplit]
    field_simp [hk_ne]
    ring
  have hrhs_eq :
      ((n : ℝ) * ρmin / 2) *
          (∑ i : Fin k,
            (2 * lam ⟨i.1, by omega⟩ / ((n : ℝ) * ρmin)) / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩)) =
        ∑ i : Fin k, lam ⟨i.1, by omega⟩ / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hn_ne, hρmin_ne]
  rwa [hlhs_eq, hrhs_eq] at hscaled

/-- Unconditional extended-nonnegative Hile–Protter inequality in `ℝ≥0∞` (`ENNReal`) for all
$1 \le k \le |\Omega| - 1$, including degenerate spectra where $\lambda_{k-1} = \lambda_k$. -/
theorem hile_protter_inequality_ennreal (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    let lam := schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ
    let ρmin := densityMin Ω (Finset.card_pos.mp (by omega)) ρ
    let ρmax := densityMax Ω (Finset.card_pos.mp (by omega)) ρ
    ENNReal.ofReal
        (((n : ℝ) * (k : ℝ) / 4) *
          (ρmin / ρmax - (ρmin / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩)) ≤
      ∑ i : Fin k,
        ENNReal.ofReal (lam ⟨i.1, by omega⟩) /
          ENNReal.ofReal (lam ⟨k, by omega⟩ - lam ⟨i.1, by omega⟩) := by
  intro lam ρmin ρmax
  have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
  have hk : k < Ω.card := by omega
  by_cases hgap : lam ⟨k - 1, by omega⟩ < lam ⟨k, hk⟩
  · have hhp := hile_protter_inequality n Ω V ρ hV hρ k hk1 hk2 hgap
    have hofReal := ENNReal.ofReal_le_ofReal hhp
    have hsum_eq :
        ENNReal.ofReal (∑ i : Fin k, lam ⟨i.1, by omega⟩ / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩)) =
          ∑ i : Fin k,
            ENNReal.ofReal (lam ⟨i.1, by omega⟩) /
              ENNReal.ofReal (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ lam ⟨i.1, by omega⟩ / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) := by
        intro i _
        have hi_le : lam ⟨i.1, by omega⟩ ≤ lam ⟨k - 1, by omega⟩ :=
          monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
        have hgap_i : 0 < lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ :=
          sub_pos.mpr (lt_of_le_of_lt hi_le hgap)
        exact div_nonneg (schrodingerEigenvalue_pos hn hV hρ ⟨i.1, by omega⟩).le hgap_i.le
      rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_le : lam ⟨i.1, by omega⟩ ≤ lam ⟨k - 1, by omega⟩ :=
        monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
      have hgap_i : 0 < lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ :=
        sub_pos.mpr (lt_of_le_of_lt hi_le hgap)
      exact ENNReal.ofReal_div_of_pos hgap_i
    exact hofReal.trans_eq hsum_eq
  · have hle : lam ⟨k - 1, by omega⟩ ≤ lam ⟨k, hk⟩ :=
      monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.mk_le_mk.mpr (Nat.sub_le k 1))
    have heq : lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩ = 0 := by linarith
    let i₀ : Fin k := ⟨k - 1, by omega⟩
    have hpos_i₀ : 0 < lam ⟨i₀.1, by omega⟩ := schrodingerEigenvalue_pos hn hV hρ ⟨i₀.1, by omega⟩
    have htop_term :
        ENNReal.ofReal (lam ⟨i₀.1, by omega⟩) /
            ENNReal.ofReal (lam ⟨k, hk⟩ - lam ⟨i₀.1, by omega⟩) = ⊤ := by
      have hden : ENNReal.ofReal (lam ⟨k, hk⟩ - lam ⟨i₀.1, by omega⟩) = 0 := by
        simp [i₀, heq]
      rw [hden, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hpos_i₀).ne']
    have htop_sum :
        (⊤ : ENNReal) ≤
          ∑ i : Fin k,
            ENNReal.ofReal (lam ⟨i.1, by omega⟩) /
              ENNReal.ofReal (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩) := by
      rw [← htop_term]
      exact Finset.single_le_sum
        (f := fun i : Fin k ↦
          ENNReal.ofReal (lam ⟨i.1, by omega⟩) /
            ENNReal.ofReal (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
    exact le_top.trans htop_sum

/-- Payne–Pólya–Weinberger (PPW) type inequality for the Dirichlet Schrödinger operator
$\widetilde{H} = \rho^{-1}(-\Delta + V)$ on any finite subset $\Omega \subset \mathbb{Z}^n$
and any $1 \le k \le |\Omega| - 1$. -/
theorem payne_polya_weinberger_inequality (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    let lam := schrodingerEigenvalue Ω V ρ (pos_dim_of_one_le_card_sub_one hk1 hk2) hρ
    let ρmin := densityMin Ω (Finset.card_pos.mp (by omega)) ρ
    let ρmax := densityMax Ω (Finset.card_pos.mp (by omega)) ρ
    (lam ⟨k, by omega⟩ - lam ⟨k - 1, by omega⟩) *
        (ρmin / ρmax - (ρmin / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) ≤
      (4 / ((n : ℝ) * (k : ℝ))) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ := by
  intro lam ρmin ρmax
  have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
  have hk : k < Ω.card := by omega
  by_cases hgap : lam ⟨k - 1, by omega⟩ < lam ⟨k, hk⟩
  · have hhp := hile_protter_inequality n Ω V ρ hV hρ k hk1 hk2 hgap
    have hgap_k : 0 < lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩ := sub_pos.mpr hgap
    have hsum_le :
        (∑ i : Fin k, lam ⟨i.1, by omega⟩ / (lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩)) ≤
          (∑ i : Fin k, lam ⟨i.1, by omega⟩) / (lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : lam ⟨i.1, by omega⟩ ≤ lam ⟨k - 1, by omega⟩ :=
        monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
      have hden_le : lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩ ≤ lam ⟨k, hk⟩ - lam ⟨i.1, by omega⟩ := by
        linarith
      exact div_le_div_of_nonneg_left
        (schrodingerEigenvalue_pos hn hV hρ ⟨i.1, by omega⟩).le hgap_k hden_le
    have htrans := hhp.trans hsum_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hscaled := mul_le_mul_of_nonneg_left htrans
      (by positivity : 0 ≤ 4 * (lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩) / ((n : ℝ) * (k : ℝ)))
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hgap_ne : lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩ ≠ 0 := hgap_k.ne'
    have hlhs_eq :
        (4 * (lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩) / ((n : ℝ) * (k : ℝ))) *
            (((n : ℝ) * (k : ℝ) / 4) *
              (ρmin / ρmax - (ρmin / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩)) =
          (lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩) *
            (ρmin / ρmax - (ρmin / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) := by
      field_simp [hn_ne, hk_ne]
    have hrhs_eq :
        (4 * (lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩) / ((n : ℝ) * (k : ℝ))) *
            ((∑ i : Fin k, lam ⟨i.1, by omega⟩) / (lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩)) =
          (4 / ((n : ℝ) * (k : ℝ))) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ := by
      field_simp [hn_ne, hk_ne, hgap_ne]
    rwa [hlhs_eq, hrhs_eq] at hscaled
  · have hle : lam ⟨k - 1, by omega⟩ ≤ lam ⟨k, hk⟩ :=
      monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.mk_le_mk.mpr (Nat.sub_le k 1))
    have heq : lam ⟨k, hk⟩ - lam ⟨k - 1, by omega⟩ = 0 := by linarith
    rw [heq, zero_mul]
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun i _ ↦ (schrodingerEigenvalue_pos hn hV hρ ⟨i.1, by omega⟩).le

end MainInequalities

/-! ### Unit-Density Corollaries ($\rho \equiv 1$) -/

section UnitDensityCorollaries

/-- Yang's first type inequality for the Dirichlet Schrödinger operator $-\Delta + V$ with unit
density $\rho \equiv 1$ on any finite subset $\Omega \subset \mathbb{Z}^n$. -/
theorem yang_first_inequality_unit_density (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
    let lam := schrodingerEigenvalue Ω V (fun _ ↦ 1) hn (fun _ _ ↦ zero_lt_one)
    ∑ i : Fin k,
      (lam ⟨k, by omega⟩ - lam ⟨i.1, by omega⟩) *
        (lam ⟨k, by omega⟩ * (1 - lam ⟨i.1, by omega⟩) -
          lam ⟨i.1, by omega⟩ * (1 - lam ⟨i.1, by omega⟩ + 4 / (n : ℝ))) ≤ 0 := by
  intro hn lam
  have hΩ : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := yang_first_inequality n Ω V (fun _ ↦ 1) hV (fun _ _ ↦ zero_lt_one) k hk1 hk2
  simpa [densityMin_unit Ω hΩ, densityMax_unit Ω hΩ] using h1

/-- Yang's second type inequality for the Dirichlet Schrödinger operator $-\Delta + V$ with unit
density $\rho \equiv 1$ on any finite subset $\Omega \subset \mathbb{Z}^n$. -/
theorem yang_second_inequality_unit_density (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
    let lam := schrodingerEigenvalue Ω V (fun _ ↦ 1) hn (fun _ _ ↦ zero_lt_one)
    lam ⟨k, by omega⟩ * (1 - (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) ≤
      (1 / (k : ℝ)) * (1 + 4 / (n : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ -
        (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ ^ 2 := by
  intro hn lam
  have hΩ : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have h2 := yang_second_inequality n Ω V (fun _ ↦ 1) hV (fun _ _ ↦ zero_lt_one) k hk1 hk2
  simpa [densityMin_unit Ω hΩ, densityMax_unit Ω hΩ] using h2

/-- Hile–Protter type inequality in `ℝ` for $-\Delta + V$ with unit density $\rho \equiv 1$
when $\lambda_{k-1} < \lambda_k$. -/
theorem hile_protter_inequality_unit_density (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1)
    (hgap :
      schrodingerEigenvalue Ω V (fun _ ↦ 1)
          (pos_dim_of_one_le_card_sub_one hk1 hk2) (fun _ _ ↦ zero_lt_one) ⟨k - 1, by omega⟩ <
        schrodingerEigenvalue Ω V (fun _ ↦ 1)
          (pos_dim_of_one_le_card_sub_one hk1 hk2) (fun _ _ ↦ zero_lt_one) ⟨k, by omega⟩) :
    have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
    let lam := schrodingerEigenvalue Ω V (fun _ ↦ 1) hn (fun _ _ ↦ zero_lt_one)
    ((n : ℝ) * (k : ℝ) / 4) * (1 - (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) ≤
      ∑ i : Fin k, lam ⟨i.1, by omega⟩ / (lam ⟨k, by omega⟩ - lam ⟨i.1, by omega⟩) := by
  intro hn lam
  have hΩ : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have h3 := hile_protter_inequality n Ω V (fun _ ↦ 1) hV (fun _ _ ↦ zero_lt_one)
    k hk1 hk2 hgap
  simpa [densityMin_unit Ω hΩ, densityMax_unit Ω hΩ] using h3

/-- Unconditional Hile–Protter type inequality in `ℝ≥0∞` for $-\Delta + V$ with unit density
$\rho \equiv 1$. -/
theorem hile_protter_inequality_ennreal_unit_density (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
    let lam := schrodingerEigenvalue Ω V (fun _ ↦ 1) hn (fun _ _ ↦ zero_lt_one)
    ENNReal.ofReal
        (((n : ℝ) * (k : ℝ) / 4) * (1 - (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩)) ≤
      ∑ i : Fin k,
        ENNReal.ofReal (lam ⟨i.1, by omega⟩) /
          ENNReal.ofReal (lam ⟨k, by omega⟩ - lam ⟨i.1, by omega⟩) := by
  intro hn lam
  have hΩ : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have h3 := hile_protter_inequality_ennreal n Ω V (fun _ ↦ 1) hV (fun _ _ ↦ zero_lt_one)
    k hk1 hk2
  simpa [densityMin_unit Ω hΩ, densityMax_unit Ω hΩ] using h3

/-- Payne–Pólya–Weinberger type inequality for $-\Delta + V$ with unit density $\rho \equiv 1$ on
any finite subset $\Omega \subset \mathbb{Z}^n$. -/
theorem payne_polya_weinberger_inequality_unit_density (n : ℕ) (Ω : Finset (Fin n → ℤ))
    (V : (Fin n → ℤ) → ℝ) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Ω.card - 1) :
    have hn : 0 < n := pos_dim_of_one_le_card_sub_one hk1 hk2
    let lam := schrodingerEigenvalue Ω V (fun _ ↦ 1) hn (fun _ _ ↦ zero_lt_one)
    (lam ⟨k, by omega⟩ - lam ⟨k - 1, by omega⟩) *
        (1 - (1 / (k : ℝ)) * ∑ i : Fin k, lam ⟨i.1, by omega⟩) ≤
      (4 / ((n : ℝ) * (k : ℝ))) * ∑ i : Fin k, lam ⟨i.1, by omega⟩ := by
  intro hn lam
  have hΩ : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have h4 := payne_polya_weinberger_inequality n Ω V (fun _ ↦ 1) hV (fun _ _ ↦ zero_lt_one)
    k hk1 hk2
  simpa [densityMin_unit Ω hΩ, densityMax_unit Ω hΩ] using h4

end UnitDensityCorollaries

end Papers.arxiv_2601_10523

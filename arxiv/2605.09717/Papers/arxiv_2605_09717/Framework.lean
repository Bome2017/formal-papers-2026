module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.IntegralOperator
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# General Regularisation Scheme: Statistical Framework and Best Approximation

Formalization of Section 2.1 (general framework, discrepancies, Fréchet derivatives, and best
approximation `f_H`) of Gilles Germain, *The general regularisation scheme applied to conditional
density estimation* (`arXiv:2605.09717v1`, `paper_CDE.tex`), under
standard Lean axioms:

1. **Product-grid sample flattening (`\eqref{eq zi}`)**: under Setting `(S2)`, flattening two
   samples `xSample : Fin n → 𝒳` and `uSample : Fin nU → 𝒰` into `Fin (n * nU) → 𝒳 × 𝒰`,
   matching the 1-indexed ceiling/floor formula `z_i = (x_{⌈i / n_u⌉}, u_{i - n_u ⌊(i-1)/n_u⌋})`
   and identifying the empirical covariance operator with the double average over `Fin n × Fin nU`.
2. **Discrepancies, objectives, and right-hand sides**: population discrepancy `discrepancyZ`,
   kernel discrepancy `discrepancyK`, population objective `popObjective` (`\eqref{eq D}`),
   empirical objective `empObjective` (`\eqref{eq hD}`), population and empirical right-hand sides
   `popRHS` (`\eqref{eq b}`) and `empRHS` (`\eqref{eq hb}`), identification `popRHS = I_k† fStarL2`
   directly from `(A3)` and the pointwise kernel formula `T_2 k(z, v) = T[z' ↦ k(z, z')](v)`, and
   exact Fréchet derivatives.
3. **Best approximation `f_H` (`\eqref{eq fH}`)**: existence and uniqueness of the minimal-norm
   `L²(μZ)`-minimizer `f_H ∈ H` when the closure projection `P fStarL2` lies in `range I_k`,
   first-order optimality `L_H f_H = b`, and `‖I_k (f - f_H)‖ = ‖√L_H (f - f_H)‖`.

## Main declarations

* `Papers.arxiv_2605_09717.productGridRow`, `Papers.arxiv_2605_09717.productGridCol`,
  `Papers.arxiv_2605_09717.productGridSample`,
  `Papers.arxiv_2605_09717.productGridSample_ceil_floor`,
  `Papers.arxiv_2605_09717.sum_productGridSample`,
  `Papers.arxiv_2605_09717.empiricalCovOp_productGridSample`.
* `Papers.arxiv_2605_09717.discrepancyZ`, `Papers.arxiv_2605_09717.discrepancyK`,
  `Papers.arxiv_2605_09717.popObjective`, `Papers.arxiv_2605_09717.empRHS`,
  `Papers.arxiv_2605_09717.popRHS`, `Papers.arxiv_2605_09717.empObjective`.
* `Papers.arxiv_2605_09717.discrepancy_sq_eq`,
  `Papers.arxiv_2605_09717.empObjective_eq_inner`,
  `Papers.arxiv_2605_09717.popRHS_eq_adjoint_inclusionL2`,
  `Papers.arxiv_2605_09717.popRHS_apply_eq_integral`,
  `Papers.arxiv_2605_09717.hasFDerivAt_discrepancy_sq`,
  `Papers.arxiv_2605_09717.hasFDerivAt_empObjective`,
  `Papers.arxiv_2605_09717.existsUnique_minNorm_discrepancy_minimizer`,
  `Papers.arxiv_2605_09717.isMinOn_discrepancy_iff_adjoint_comp_eq`,
  `Papers.arxiv_2605_09717.integralOpH_eq_popRHS_of_isMinOn`,
  `Papers.arxiv_2605_09717.norm_inclusionL2_sub_eq_norm_cfcSqrt`.

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Section 2.1.

## Formalization Notes

* Line 286 writes `2(f - f_*)` for the `L²(Z)` Fréchet gradient of `𝔻(f, f_*)` (and `ℒ f - ℒ f_*`
  in `H`), which correspond to the squared discrepancy `𝔻(f, f_*) ^ 2` (up to the factor `2`).
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-! ### 1. Setting (S2) Product-Grid Sample Flattening (`\eqref{eq zi}`) -/

section ProductGrid

/-- Row index `⟨k / nU, _⟩ : Fin n` of a flattened grid index `k : Fin (n * nU)`. -/
def productGridRow {n nU : ℕ} (k : Fin (n * nU)) : Fin n :=
  ⟨k.1 / nU, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by
    have hk := k.2; simp [h] at hk)).mpr k.2⟩

/-- Column index `⟨k % nU, _⟩ : Fin nU` of a flattened grid index `k : Fin (n * nU)`. -/
def productGridCol {n nU : ℕ} (k : Fin (n * nU)) : Fin nU :=
  ⟨k.1 % nU, Nat.mod_lt k.1 (Nat.pos_of_ne_zero fun h ↦ by
    have hk := k.2; simp [h] at hk)⟩

/-- Value of `productGridRow`. -/
@[simp, grind =]
theorem coe_productGridRow {n nU : ℕ} (k : Fin (n * nU)) :
    (productGridRow k : ℕ) = k.1 / nU := by rfl

/-- Value of `productGridCol`. -/
@[simp, grind =]
theorem coe_productGridCol {n nU : ℕ} (k : Fin (n * nU)) :
    (productGridCol k : ℕ) = k.1 % nU := by rfl

/-- Flattened product-grid sample `z_i` under Setting `(S2)` (`\eqref{eq zi}`): maps
`k : Fin (n * nU)` to `(xSample (productGridRow k), uSample (productGridCol k))`. -/
def productGridSample {𝒳 𝒰 : Type*} {n nU : ℕ} (xSample : Fin n → 𝒳) (uSample : Fin nU → 𝒰)
    (k : Fin (n * nU)) : 𝒳 × 𝒰 :=
  (xSample (productGridRow k), uSample (productGridCol k))

/-- Unfolding formula for `productGridSample`. -/
theorem productGridSample_def {𝒳 𝒰 : Type*} {n nU : ℕ} (xSample : Fin n → 𝒳)
    (uSample : Fin nU → 𝒰) :
    productGridSample xSample uSample = fun k : Fin (n * nU) ↦
      (xSample (productGridRow k), uSample (productGridCol k)) := by rfl

/-- Evaluation of `productGridSample` at `k : Fin (n * nU)`. -/
@[simp, grind =]
theorem productGridSample_apply {𝒳 𝒰 : Type*} {n nU : ℕ} (xSample : Fin n → 𝒳)
    (uSample : Fin nU → 𝒰) (k : Fin (n * nU)) :
    productGridSample xSample uSample k =
      (xSample (productGridRow k), uSample (productGridCol k)) := by rfl

/-- Agreement of `productGridSample` with the 1-indexed ceiling/floor formula `\eqref{eq zi}`:
for `i = k + 1 ∈ {1, ..., n * n_u}`, `⌈i / n_u⌉ = k / n_u + 1` and
`i - n_u * ⌊(i - 1) / n_u⌋ = k % n_u + 1`. -/
theorem productGridSample_ceil_floor {n nU : ℕ} (k : Fin (n * nU)) :
    let i : ℕ := k.1 + 1
    Int.ceil ((i : ℝ) / (nU : ℝ)) = ((k.1 / nU : ℕ) : ℤ) + 1 ∧
      (i : ℤ) - (nU : ℤ) * Int.floor (((i : ℝ) - 1) / (nU : ℝ)) =
        ((k.1 % nU : ℕ) : ℤ) + 1 := by
  intro i
  have hnU_pos : 0 < nU := Nat.pos_of_ne_zero fun h ↦ by
    have hk := k.2; simp [h] at hk
  have hnU_r : (0 : ℝ) < (nU : ℝ) := Nat.cast_pos.mpr hnU_pos
  set q : ℕ := k.1 / nU
  set r : ℕ := k.1 % nU
  have hk_eq : k.1 = nU * q + r := (Nat.div_add_mod k.1 nU).symm
  have hr_lt : r < nU := Nat.mod_lt k.1 hnU_pos
  constructor
  · rw [Int.ceil_eq_iff]
    constructor
    · change (((q : ℤ) + 1 : ℤ) : ℝ) - 1 < (i : ℝ) / (nU : ℝ)
      have h1 : (((q : ℤ) + 1 : ℤ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
      rw [h1, lt_div_iff₀ hnU_r]
      have hi_r : (i : ℝ) = (nU : ℝ) * (q : ℝ) + (r : ℝ) + 1 := by
        dsimp [i]; rw [hk_eq]; push_cast; ring
      linarith [Nat.cast_nonneg (α := ℝ) r]
    · change (i : ℝ) / (nU : ℝ) ≤ (((q : ℤ) + 1 : ℤ) : ℝ)
      rw [div_le_iff₀ hnU_r]
      have hnat : i ≤ (q + 1) * nU := by
        dsimp [i]; rw [hk_eq]; nlinarith
      have hcast : (i : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (nU : ℝ) := by exact_mod_cast hnat
      calc (i : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (nU : ℝ) := hcast
        _ = (((q : ℤ) + 1 : ℤ) : ℝ) * (nU : ℝ) := by push_cast; ring
  · have hfl : Int.floor (((i : ℝ) - 1) / (nU : ℝ)) = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      have hi1 : (i : ℝ) - 1 = (k.1 : ℝ) := by dsimp [i]; push_cast; ring
      rw [hi1]
      constructor
      · rw [le_div_iff₀ hnU_r]
        have hk_r : (k.1 : ℝ) = (nU : ℝ) * (q : ℝ) + (r : ℝ) := by
          rw [hk_eq]; push_cast; ring
        have hq_r : ((q : ℤ) : ℝ) = (q : ℝ) := Int.cast_natCast q
        rw [hq_r, hk_r]
        linarith [Nat.cast_nonneg (α := ℝ) r]
      · rw [div_lt_iff₀ hnU_r]
        have hnat : k.1 < (q + 1) * nU := by rw [hk_eq]; nlinarith
        have hcast : (k.1 : ℝ) < ((q + 1 : ℕ) : ℝ) * (nU : ℝ) := by exact_mod_cast hnat
        calc (k.1 : ℝ) < ((q + 1 : ℕ) : ℝ) * (nU : ℝ) := hcast
          _ = (((q : ℤ) : ℝ) + 1) * (nU : ℝ) := by push_cast; ring
    rw [hfl]
    have hi_int : (i : ℤ) = (nU : ℤ) * (q : ℤ) + (r : ℤ) + 1 := by
      dsimp [i]
      exact_mod_cast congrArg (· + 1) hk_eq
    change (i : ℤ) - (nU : ℤ) * (q : ℤ) = (r : ℤ) + 1
    linarith

/-- Summing over the flattened product grid `Fin (n * nU)` equals the double sum over
`Fin n × Fin nU`. -/
theorem sum_productGridSample {𝒳 𝒰 M : Type*} [AddCommMonoid M] {n nU : ℕ}
    (xSample : Fin n → 𝒳) (uSample : Fin nU → 𝒰) (φ : 𝒳 × 𝒰 → M) :
    ∑ k : Fin (n * nU), φ (productGridSample xSample uSample k) =
      ∑ a : Fin n, ∑ b : Fin nU, φ (xSample a, uSample b) := by
  by_cases hnU : nU = 0
  · subst hnU
    simp
  · have hnU_pos : 0 < nU := Nat.pos_of_ne_zero hnU
    let e : Fin n × Fin nU ≃ Fin (n * nU) :=
      { toFun := fun p ↦ ⟨p.1.1 * nU + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
        invFun := fun k ↦ (productGridRow k, productGridCol k)
        left_inv := fun ⟨a, b⟩ ↦ by
          ext
          · simp [mul_comm a.1 nU, Nat.mul_add_div hnU_pos, Nat.div_eq_of_lt b.2]
          · simp [mul_comm a.1 nU, Nat.mod_eq_of_lt b.2]
        right_inv := fun k ↦ by
          ext
          dsimp
          rw [coe_productGridRow, coe_productGridCol, mul_comm (k.1 / nU) nU]
          exact Nat.div_add_mod k.1 nU }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have he1 : productGridRow (e p) = p.1 := by
      ext
      simp [e, mul_comm p.1.1 nU, Nat.mul_add_div hnU_pos, Nat.div_eq_of_lt p.2.2]
    have he2 : productGridCol (e p) = p.2 := by
      ext
      simp [e, mul_comm p.1.1 nU, Nat.mod_eq_of_lt p.2.2]
    rw [productGridSample_apply, he1, he2]

/-- Under Setting `(S2)`, the empirical covariance operator on `productGridSample xSample uSample`
coincides with the double sample average `((n * nU : ℝ)⁻¹) • ∑ i, ∑ j, rankOneKer H (x_i, u_j)`. -/
theorem empiricalCovOp_productGridSample {𝒳 𝒰 : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    {n nU : ℕ} (xSample : Fin n → 𝒳) (uSample : Fin nU → 𝒰) :
    RKHS.empiricalCovOp H (productGridSample xSample uSample) =
      ((n : ℝ) * (nU : ℝ))⁻¹ •
        ∑ i : Fin n, ∑ j : Fin nU, RKHS.rankOneKer H (xSample i, uSample j) := by
  rw [RKHS.empiricalCovOp_eq_average_rankOneKer,
    sum_productGridSample xSample uSample (fun z ↦ RKHS.rankOneKer H z), Nat.cast_mul]

end ProductGrid

/-! ### 2. Discrepancies, Right-Hand Sides, and Fréchet Gradients -/

section DiscrepancyDefs

variable {𝒱 𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Population `L²(Z)` discrepancy `𝔻(f, f_*) = ‖I_k f - fStarL2‖`. -/
def discrepancyZ [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    (I_k : H →L[ℝ] Lp ℝ 2 μZ) (fStarL2 : Lp ℝ 2 μZ) (f : H) : ℝ :=
  ‖I_k f - fStarL2‖

/-- Unfolding formula for `discrepancyZ`. -/
theorem discrepancyZ_def [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    (I_k : H →L[ℝ] Lp ℝ 2 μZ) (fStarL2 : Lp ℝ 2 μZ) :
    discrepancyZ I_k fStarL2 = fun f : H ↦ ‖I_k f - fStarL2‖ := by rfl

/-- Evaluation of `discrepancyZ`. -/
@[simp, grind =]
theorem discrepancyZ_apply [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    (I_k : H →L[ℝ] Lp ℝ 2 μZ) (fStarL2 : Lp ℝ 2 μZ) (f : H) :
    discrepancyZ I_k fStarL2 f = ‖I_k f - fStarL2‖ := by rfl

/-- Kernel discrepancy `𝔻_k(f, f_*) = ‖L_H f - b‖` on `H`. -/
def discrepancyK (L_H : H →L[ℝ] H) (b f : H) : ℝ :=
  ‖L_H f - b‖

/-- Unfolding formula for `discrepancyK`. -/
theorem discrepancyK_def (L_H : H →L[ℝ] H) (b : H) :
    discrepancyK L_H b = fun f : H ↦ ‖L_H f - b‖ := by rfl

/-- Evaluation of `discrepancyK`. -/
@[simp, grind =]
theorem discrepancyK_apply (L_H : H →L[ℝ] H) (b f : H) :
    discrepancyK L_H b f = ‖L_H f - b‖ := by rfl

/-- Population objective `D(f) = ‖I_k f‖ ^ 2 - 2 * ∫ v, Op (I_k f) v ∂μV` from `\eqref{eq D}`. -/
def popObjective [MeasurableSpace 𝒱] [MeasurableSpace 𝒵] {μZ : Measure 𝒵} {μV : Measure 𝒱}
    (I_k : H →L[ℝ] Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV) (f : H) : ℝ :=
  ‖I_k f‖ ^ 2 - 2 * ∫ v, Op (I_k f) v ∂μV

/-- Unfolding formula for `popObjective`. -/
theorem popObjective_def [MeasurableSpace 𝒱] [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    {μV : Measure 𝒱} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV) :
    popObjective I_k Op = fun f : H ↦ ‖I_k f‖ ^ 2 - 2 * ∫ v, Op (I_k f) v ∂μV := by rfl

/-- Evaluation of `popObjective`. -/
@[simp, grind =]
theorem popObjective_apply [MeasurableSpace 𝒱] [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    {μV : Measure 𝒱} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV) (f : H) :
    popObjective I_k Op f = ‖I_k f‖ ^ 2 - 2 * ∫ v, Op (I_k f) v ∂μV := by rfl

/-- Empirical right-hand side `b̂ = n⁻¹ • ∑ i, ℓ (vSample i)` from `\eqref{eq hb}`. -/
def empRHS (ℓ : 𝒱 → H) {n : ℕ} (vSample : Fin n → 𝒱) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, ℓ (vSample i)

/-- Unfolding formula for `empRHS`. -/
theorem empRHS_def (ℓ : 𝒱 → H) {n : ℕ} (vSample : Fin n → 𝒱) :
    empRHS ℓ vSample = (n : ℝ)⁻¹ • ∑ i : Fin n, ℓ (vSample i) := by rfl

/-- Population right-hand side `b = ∫ v, ℓ v ∂μV` from `\eqref{eq b}`. -/
def popRHS [MeasurableSpace 𝒱] (ℓ : 𝒱 → H) (μV : Measure 𝒱) : H :=
  ∫ v, ℓ v ∂μV

/-- Unfolding formula for `popRHS`. -/
theorem popRHS_def [MeasurableSpace 𝒱] (ℓ : 𝒱 → H) (μV : Measure 𝒱) :
    popRHS ℓ μV = ∫ v, ℓ v ∂μV := by rfl

variable (H) in
/-- Empirical objective `D̂(f) = n_z⁻¹ ∑ i, (f (z i)) ^ 2 - 2 n_v⁻¹ ∑ j, ⟪f, ℓ (v j)⟫` from
`\eqref{eq hD}`. -/
def empObjective [RKHS ℝ H 𝒵 ℝ] (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (f : H) : ℝ :=
  (nZ : ℝ)⁻¹ * ∑ i : Fin nZ, (f (zSample i)) ^ 2 -
    2 * ((nV : ℝ)⁻¹ * ∑ j : Fin nV, ⟪f, ℓ (vSample j)⟫_ℝ)

/-- Unfolding formula for `empObjective`. -/
theorem empObjective_def [RKHS ℝ H 𝒵 ℝ] (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) :
    empObjective H ℓ zSample vSample = fun f : H ↦
      (nZ : ℝ)⁻¹ * ∑ i : Fin nZ, (f (zSample i)) ^ 2 -
        2 * ((nV : ℝ)⁻¹ * ∑ j : Fin nV, ⟪f, ℓ (vSample j)⟫_ℝ) := by rfl

/-- Evaluation of `empObjective`. -/
@[simp, grind =]
theorem empObjective_apply [RKHS ℝ H 𝒵 ℝ] (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (f : H) :
    empObjective H ℓ zSample vSample f =
      (nZ : ℝ)⁻¹ * ∑ i : Fin nZ, (f (zSample i)) ^ 2 -
        2 * ((nV : ℝ)⁻¹ * ∑ j : Fin nV, ⟪f, ℓ (vSample j)⟫_ℝ) := by rfl

/-- Quadratic-form identity for `\eqref{eq hD}`:
`empObjective H ℓ zSample vSample f =`
`⟪empiricalCovOp H zSample f, f⟫_ℝ - 2 * ⟪f, empRHS ℓ vSample⟫_ℝ`. -/
theorem empObjective_eq_inner [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱) (f : H) :
    empObjective H ℓ zSample vSample f =
      ⟪RKHS.empiricalCovOp H zSample f, f⟫_ℝ - 2 * ⟪f, empRHS ℓ vSample⟫_ℝ := by
  have h1 : ⟪RKHS.empiricalCovOp H zSample f, f⟫_ℝ =
      (nZ : ℝ)⁻¹ * ∑ i : Fin nZ, (f (zSample i)) ^ 2 := by
    rw [RKHS.empiricalCovOp_apply, real_inner_smul_left, sum_inner]
    refine congrArg ((nZ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, sq]
  have h2 : ⟪f, empRHS ℓ vSample⟫_ℝ = (nV : ℝ)⁻¹ * ∑ j : Fin nV, ⟪f, ℓ (vSample j)⟫_ℝ := by
    rw [empRHS_def, real_inner_smul_right, inner_sum]
  rw [empObjective_apply, h1, h2]

/-- Fréchet derivative of the empirical objective `empObjective H ℓ zSample vSample`: equals
`innerSL ℝ (2 • (empiricalCovOp H zSample f - empRHS ℓ vSample))`. -/
theorem hasFDerivAt_empObjective [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱) (f : H) :
    HasFDerivAt (empObjective H ℓ zSample vSample)
      (innerSL ℝ ((2 : ℝ) • (RKHS.empiricalCovOp H zSample f - empRHS ℓ vSample))) f := by
  have hfun : empObjective H ℓ zSample vSample =
      fun g : H ↦ ⟪RKHS.empiricalCovOp H zSample g, g⟫_ℝ - 2 * ⟪g, empRHS ℓ vSample⟫_ℝ :=
    funext fun g ↦ empObjective_eq_inner ℓ zSample vSample g
  rw [hfun]
  set T := RKHS.empiricalCovOp H zSample
  set bHat := empRHS ℓ vSample
  have h1 : HasFDerivAt (fun g : H ↦ ⟪T g, g⟫_ℝ)
      ((fderivInnerCLM ℝ (T f, f)).comp (T.prod (ContinuousLinearMap.id ℝ H))) f :=
    T.hasFDerivAt.inner ℝ (ContinuousLinearMap.id ℝ H).hasFDerivAt
  have h2 : HasFDerivAt (fun g : H ↦ 2 * ⟪g, bHat⟫_ℝ) ((2 : ℝ) • innerSL ℝ bHat) f := by
    have hid : HasFDerivAt (fun g : H ↦ ⟪g, bHat⟫_ℝ) (innerSL ℝ bHat) f :=
      (innerSL ℝ bHat).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun g ↦ (real_inner_comm g bHat).symm)
    simpa [smul_eq_mul] using hid.const_mul (2 : ℝ)
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [sub_apply, comp_apply, ContinuousLinearMap.prod_apply, id_apply,
    fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left, inner_sub_left,
    smul_eq_mul]
  have hTsym : ⟪T h, f⟫_ℝ = ⟪T f, h⟫_ℝ :=
    ((RKHS.isSelfAdjoint_empiricalCovOp H zSample).isSymmetric h f).trans (real_inner_comm _ _)
  rw [hTsym]
  ring

end DiscrepancyDefs

section DiscrepancyAndRHS

variable {𝒱 𝒵 H : Type*} [MeasurableSpace 𝒱] [MeasurableSpace 𝒵]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]

omit [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] in
/-- Discrepancy decomposition `\eqref{eq D}`: under Assumption `(A3)`,
`discrepancyZ I_k fStarL2 f ^ 2 = popObjective I_k Op f + ‖fStarL2‖ ^ 2`. -/
theorem discrepancy_sq_eq {μZ : Measure 𝒵} {μV : Measure 𝒱}
    (I_k : H →L[ℝ] Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV) (fStarL2 : Lp ℝ 2 μZ)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV) (f : H) :
    discrepancyZ I_k fStarL2 f ^ 2 = popObjective I_k Op f + ‖fStarL2‖ ^ 2 := by
  rw [discrepancyZ_apply, norm_sub_sq_real, hA3 (I_k f), popObjective_apply]

/-- Identification `b = I_k† fStarL2` (`\eqref{eq b}`) under Assumptions `(A1)`–`(A4)`, proved
directly from the paper's pointwise kernel relation `ℓ v z =ᵐ[μV] Op(I_k(k_z))(v)`
(`T_2 k(z, v) := T[z' ↦ k(z, z')](v)`). -/
theorem popRHS_eq_adjoint_inclusionL2 {μZ : Measure 𝒵} {μV : Measure 𝒱}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μV]
    {κ C : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : AEStronglyMeasurable ℓ μV) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H μZ hκ hbound hmeas (RKHS.scalarKerVec H z))) :
    popRHS ℓ μV = (RKHS.inclusionL2 H μZ hκ hbound hmeas).adjoint fStarL2 := by
  have hℓ_int : Integrable ℓ μV :=
    Integrable.of_bound hℓ_meas C (Filter.Eventually.of_forall hℓ_bound)
  ext z
  rw [popRHS_def, ← RKHS.eval_apply (H := H) z (∫ v, ℓ v ∂μV),
    ← (RKHS.eval H z).integral_comp_comm hℓ_int]
  simp only [RKHS.eval_apply]
  rw [integral_congr_ae (hT2 z), ← hA3, ← adjoint_inner_right, RKHS.inner_scalarKerVec_left]

/-- Pointwise kernel integral formula for `b = popRHS ℓ μV` (`\eqref{eq b}`):
`(popRHS ℓ μV) z = ∫ z', scalarKernel H z z' * fStarL2 z' ∂μZ`. -/
theorem popRHS_apply_eq_integral {μZ : Measure 𝒵} {μV : Measure 𝒱}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μV]
    {κ C : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : AEStronglyMeasurable ℓ μV) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H μZ hκ hbound hmeas (RKHS.scalarKerVec H z))) (z : 𝒵) :
    popRHS ℓ μV z = ∫ z', RKHS.scalarKernel H z z' * fStarL2 z' ∂μZ := by
  rw [popRHS_eq_adjoint_inclusionL2 hκ hbound hmeas fStarL2 Op hA3 ℓ hℓ_meas hℓ_bound hT2,
    RKHS.inclusionL2_adjoint_apply]

omit [MeasurableSpace 𝒱] [RKHS ℝ H 𝒵 ℝ] in
/-- Fréchet derivative of `f ↦ discrepancyZ I_k fStarL2 f ^ 2` in `H`: equals
`innerSL ℝ (2 • (L_H f - b))` where `L_H = I_k† ∘ I_k` and `b = I_k† fStarL2`. -/
theorem hasFDerivAt_discrepancy_sq {μZ : Measure 𝒵}
    (I_k : H →L[ℝ] Lp ℝ 2 μZ) (fStarL2 : Lp ℝ 2 μZ) (f : H) :
    HasFDerivAt (fun g : H ↦ discrepancyZ I_k fStarL2 g ^ 2)
      (innerSL ℝ ((2 : ℝ) • (I_k.adjoint (I_k f) - I_k.adjoint fStarL2))) f := by
  have hlin : HasFDerivAt (fun g : H ↦ I_k g - fStarL2) I_k f :=
    I_k.hasFDerivAt.sub_const fStarL2
  have hinner : HasFDerivAt (fun g : H ↦ ⟪I_k g - fStarL2, I_k g - fStarL2⟫_ℝ)
      ((fderivInnerCLM ℝ (I_k f - fStarL2, I_k f - fStarL2)).comp (I_k.prod I_k)) f :=
    hlin.inner ℝ hlin
  have heq_fun : (fun g : H ↦ discrepancyZ I_k fStarL2 g ^ 2) =
      fun g : H ↦ ⟪I_k g - fStarL2, I_k g - fStarL2⟫_ℝ :=
    funext fun g ↦ by rw [discrepancyZ_apply, real_inner_self_eq_norm_sq]
  rw [heq_fun]
  refine hinner.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, real_inner_smul_left, inner_sub_left, adjoint_inner_left]
  rw [inner_sub_right, real_inner_comm (I_k h) fStarL2, real_inner_comm (I_k h) (I_k f)]
  ring

end DiscrepancyAndRHS

/-! ### 3. Best Approximation `f_H` and Optimality Conditions -/

section BestApproximation

variable {𝒵 H : Type*} [MeasurableSpace 𝒵]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]

omit [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] in
private lemma pythagorean_inclusionL2 {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ)
    (fStarL2 : Lp ℝ 2 μZ) (f : H) :
    let K : Submodule ℝ (Lp ℝ 2 μZ) :=
      (LinearMap.range (I_k : H →ₗ[ℝ] Lp ℝ 2 μZ)).topologicalClosure
    have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ‖I_k f - fStarL2‖ ^ 2 =
      ‖I_k f - (K.starProjection fStarL2 : Lp ℝ 2 μZ)‖ ^ 2 +
        ‖(K.starProjection fStarL2 : Lp ℝ 2 μZ) - fStarL2‖ ^ 2 := by
  dsimp only
  set K : Submodule ℝ (Lp ℝ 2 μZ) :=
    (LinearMap.range (I_k : H →ₗ[ℝ] Lp ℝ 2 μZ)).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set p : Lp ℝ 2 μZ := K.starProjection fStarL2
  have hfK : I_k f ∈ K := Submodule.le_topologicalClosure _ ⟨f, rfl⟩
  have hpK : p ∈ K := Submodule.coe_mem _
  have hsubK : I_k f - p ∈ K := K.sub_mem hfK hpK
  have horth : p - fStarL2 ∈ Kᗮ := by
    have h := K.sub_starProjection_mem_orthogonal fStarL2
    rw [← neg_mem_iff, neg_sub] at h
    exact h
  have h0 : ⟪I_k f - p, p - fStarL2⟫_ℝ = 0 := (Submodule.mem_orthogonal K _).mp horth _ hsubK
  have hsplit : I_k f - fStarL2 = (I_k f - p) + (p - fStarL2) := by abel
  rw [hsplit, norm_add_sq_real, h0, mul_zero, add_zero]

omit [RKHS ℝ H 𝒵 ℝ] in
/-- **Existence and uniqueness of the minimal-norm best approximation `f_H`** (`\eqref{eq fH}`):
if the orthogonal projection of `fStarL2` onto `closure(range I_k)` lies in `range I_k`, then
there exists a unique `f_H ∈ H` minimizing `f ↦ discrepancyZ I_k fStarL2 f` with minimal `H`-norm.
-/
theorem existsUnique_minNorm_discrepancy_minimizer {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ)
    (fStarL2 : Lp ℝ 2 μZ)
    (hp : let K : Submodule ℝ (Lp ℝ 2 μZ) :=
        (LinearMap.range (I_k : H →ₗ[ℝ] Lp ℝ 2 μZ)).topologicalClosure
      have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      (K.starProjection fStarL2 : Lp ℝ 2 μZ) ∈ Set.range I_k) :
    ∃! fH : H, (∀ f : H, discrepancyZ I_k fStarL2 fH ≤ discrepancyZ I_k fStarL2 f) ∧
      (∀ f : H, discrepancyZ I_k fStarL2 fH = discrepancyZ I_k fStarL2 f → ‖fH‖ ≤ ‖f‖) := by
  simp only [discrepancyZ_apply]
  let K : Submodule ℝ (Lp ℝ 2 μZ) :=
    (LinearMap.range (I_k : H →ₗ[ℝ] Lp ℝ 2 μZ)).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set p : Lp ℝ 2 μZ := K.starProjection fStarL2
  obtain ⟨f₀, hf₀⟩ := hp
  let kerI : Submodule ℝ H := LinearMap.ker (I_k : H →ₗ[ℝ] Lp ℝ 2 μZ)
  have : CompleteSpace kerI := I_k.isClosed_ker.completeSpace_coe
  have : CompleteSpace kerIᗮ := kerI.isClosed_orthogonal.completeSpace_coe
  let fH : H := kerIᗮ.starProjection f₀
  have hf₀_p : I_k f₀ = p := hf₀
  have hfH_eq : I_k fH = p := by
    have hsub : f₀ - fH ∈ kerI := by
      have h := kerIᗮ.sub_starProjection_mem_orthogonal f₀
      rwa [kerI.orthogonal_orthogonal] at h
    have hzero : I_k f₀ - I_k fH = 0 := by
      rw [← map_sub]
      exact hsub
    rw [← hf₀_p, ← sub_eq_zero.mp hzero]
  have hchar : ∀ f : H, (∀ g : H, ‖I_k f - fStarL2‖ ≤ ‖I_k g - fStarL2‖) ↔ I_k f = p := by
    intro f
    constructor
    · intro hmin
      have hle := hmin f₀
      have hsq : ‖I_k f - fStarL2‖ ^ 2 ≤ ‖I_k f₀ - fStarL2‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [pythagorean_inclusionL2 I_k fStarL2 f, pythagorean_inclusionL2 I_k fStarL2 f₀,
        hf₀_p, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      have h0 : ‖I_k f - p‖ ^ 2 ≤ 0 := by linarith
      have h1 : ‖I_k f - p‖ = 0 := by nlinarith [norm_nonneg (I_k f - p)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h1)
    · intro hfp g
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [pythagorean_inclusionL2 I_k fStarL2 f, pythagorean_inclusionL2 I_k fStarL2 g,
        hfp, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      linarith [sq_nonneg ‖I_k g - p‖]
  have hfH_min : ∀ g : H, ‖I_k fH - fStarL2‖ ≤ ‖I_k g - fStarL2‖ := (hchar fH).mpr hfH_eq
  have hfH_norm : ∀ g : H, ‖I_k fH - fStarL2‖ = ‖I_k g - fStarL2‖ → ‖fH‖ ≤ ‖g‖ := by
    intro g hge
    have hg_eq : I_k g = p := (hchar g).mp fun h ↦ hge ▸ hfH_min h
    have hdiff : g - f₀ ∈ kerI := by
      change I_k (g - f₀) = 0
      rw [map_sub, hg_eq, hf₀_p, sub_self]
    have hproj : kerIᗮ.starProjection g = kerIᗮ.starProjection f₀ := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.starProjection_apply_eq_zero_iff kerIᗮ).mpr
        (kerI.le_orthogonal_orthogonal hdiff)
    rw [show fH = kerIᗮ.starProjection g from hproj.symm]
    exact kerIᗮ.norm_starProjection_apply_le g
  refine ⟨fH, ⟨hfH_min, hfH_norm⟩, fun g ⟨hg_min, hg_norm⟩ ↦ ?_⟩
  have hg_eq : I_k g = p := (hchar g).mp hg_min
  have hdiff : g - f₀ ∈ kerI := by
    change I_k (g - f₀) = 0
    rw [map_sub, hg_eq, hf₀_p, sub_self]
  have hproj : kerIᗮ.starProjection g = fH := by
    rw [← sub_eq_zero]
    change kerIᗮ.starProjection g - kerIᗮ.starProjection f₀ = 0
    rw [← map_sub]
    exact (Submodule.starProjection_apply_eq_zero_iff kerIᗮ).mpr
      (kerI.le_orthogonal_orthogonal hdiff)
  have hnorm_eq : ‖g‖ = ‖fH‖ :=
    le_antisymm (hg_norm fH (le_antisymm (hg_min fH) (hfH_min g)))
      (hfH_norm g (le_antisymm (hfH_min g) (hg_min fH)))
  have hpyth : ‖g‖ ^ 2 = ‖fH‖ ^ 2 + ‖g - fH‖ ^ 2 := by
    have horth : ⟪fH, g - fH⟫_ℝ = 0 := by
      rw [← hproj]
      have hmem : kerIᗮ.starProjection g ∈ kerIᗮ := Submodule.coe_mem _
      have hsub : g - kerIᗮ.starProjection g ∈ kerIᗮᗮ :=
        kerIᗮ.sub_starProjection_mem_orthogonal g
      exact (Submodule.mem_orthogonal kerIᗮ _).mp hsub _ hmem
    have hsplit : g = fH + (g - fH) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hzero : ‖g - fH‖ ^ 2 = 0 := by
    have hsq : ‖g‖ ^ 2 = ‖fH‖ ^ 2 := congrArg (· ^ 2) hnorm_eq
    linarith [sq_nonneg ‖g - fH‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

omit [RKHS ℝ H 𝒵 ℝ] in
/-- First-order optimality condition: `fH : H` minimizes `f ↦ discrepancyZ I_k fStarL2 f` if and
only if `I_k† (I_k fH) = I_k† fStarL2` (`L_H fH = b`). -/
theorem isMinOn_discrepancy_iff_adjoint_comp_eq {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ)
    (fStarL2 : Lp ℝ 2 μZ) (fH : H) :
    (∀ f : H, discrepancyZ I_k fStarL2 fH ≤ discrepancyZ I_k fStarL2 f) ↔
      I_k.adjoint (I_k fH) = I_k.adjoint fStarL2 := by
  simp only [discrepancyZ_apply]
  constructor
  · intro hmin
    refine eq_of_sub_eq_zero (ext_inner_right ℝ fun v ↦ ?_)
    rw [inner_zero_left]
    set c : ℝ := ⟪I_k.adjoint (I_k fH) - I_k.adjoint fStarL2, v⟫_ℝ
    set A : ℝ := ‖I_k v‖ ^ 2
    have hquad (t : ℝ) : 0 ≤ 2 * t * c + t ^ 2 * A := by
      have hsq : ‖I_k fH - fStarL2‖ ^ 2 ≤ ‖I_k (fH + t • v) - fStarL2‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hmin (fH + t • v)) 2
      have hsplit : I_k (fH + t • v) - fStarL2 = (I_k fH - fStarL2) + t • I_k v := by
        rw [map_add, map_smul]; abel
      have hc : ⟪I_k fH - fStarL2, I_k v⟫_ℝ = c := by
        rw [← adjoint_inner_left, map_sub]
      rw [hsplit, norm_add_sq_real, real_inner_smul_right, hc, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hsq
      linarith
    have hA : 0 < A + 1 := by positivity
    have ht := hquad (-c / (A + 1))
    have hcalc : 2 * (-c / (A + 1)) * c + (-c / (A + 1)) ^ 2 * A =
        -(c ^ 2 * (A + 2)) / (A + 1) ^ 2 := by
      field_simp [hA.ne']
      ring
    rw [hcalc, le_div_iff₀ (sq_pos_of_pos hA), zero_mul] at ht
    have hpos : 0 < A + 2 := by positivity
    have hcsq : c ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hcsq (sq_nonneg c))
  · intro heq f
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsplit : I_k f - fStarL2 = (I_k fH - fStarL2) + I_k (f - fH) := by
      rw [map_sub]; abel
    have horth : ⟪I_k fH - fStarL2, I_k (f - fH)⟫_ℝ = 0 := by
      rw [← adjoint_inner_left, map_sub, heq, sub_self, inner_zero_left]
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖I_k (f - fH)‖]

/-- Under Assumptions `(A1)`–`(A4)`, any minimizer `fH : H` of `discrepancyZ` satisfies
`L_H fH = popRHS ℓ μV`. -/
theorem integralOpH_eq_popRHS_of_isMinOn {𝒱 : Type*} [MeasurableSpace 𝒱]
    {μZ : Measure 𝒵} {μV : Measure 𝒱}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μV]
    {κ C : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : AEStronglyMeasurable ℓ μV) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H μZ hκ hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H μZ hκ hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H μZ hκ hbound hmeas) fStarL2 f) :
    RKHS.integralOpH H μZ hκ hbound hmeas fH = popRHS ℓ μV := by
  rw [RKHS.integralOpH_def, comp_apply,
    popRHS_eq_adjoint_inclusionL2 hκ hbound hmeas fStarL2 Op hA3 ℓ hℓ_meas hℓ_bound hT2]
  exact (isMinOn_discrepancy_iff_adjoint_comp_eq
    (RKHS.inclusionL2 H μZ hκ hbound hmeas) fStarL2 fH).mp hmin

/-- `L²`-error reduction to `H`-space square-root norm:
`‖I_k f - I_k fH‖ = ‖CFC.sqrt L_H (f - fH)‖`. -/
theorem norm_inclusionL2_sub_eq_norm_cfcSqrt {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ) (f fH : H) :
    ‖RKHS.inclusionL2 H μZ hκ hbound hmeas f - RKHS.inclusionL2 H μZ hκ hbound hmeas fH‖ =
      ‖CFC.sqrt (RKHS.integralOpH H μZ hκ hbound hmeas) (f - fH)‖ := by
  rw [← map_sub, RKHS.norm_cfcSqrt_integralOpH_apply]

end BestApproximation

end Papers.arxiv_2605_09717

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.DiscreteGrid
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Separable Fokker--Planck Collision Operator and Affine Reduced Assembly

Separable factorization and offline--online block decomposition of the geometric-mean discrete
Fokker--Planck collision operator for the high-field Vlasov--Poisson--Fokker--Planck (VPFP)
Micro-ROM in Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the High-Field
Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Separable interface and field factors**: `alphaInterface`, `alphaInterface_def`,
  `alphaInterface_apply`, `alphaInterface_pos`, `alphaInterface_ne_zero`,
  `alphaInterface_succ_eq`, `betaFactor`, `betaFactor_def`,
  `betaFactor_apply`, `betaFactor_pos`, `betaFactor_ne_zero`,
  `sqrt_sampledMaxwellian_div_succ`, `sqrt_sampledMaxwellian_succ_div`,
  `sqrt_sampledMaxwellian_mul_succ_div_succ`, `sqrt_sampledMaxwellian_mul_succ_div`,
  `fpInterfaceFlux_sampledMaxwellian`.
- **Constant velocity-space matrices $V_1, V_2$**: `velMat1`, `velMat1_def`,
  `velMat1_apply`, `velMat2`, `velMat2_def`, `velMat2_apply`,
  `velMat1_mulVec_apply`, `velMat2_mulVec_apply`, `velMat1_mulVec_interior`,
  `velMat2_mulVec_interior`, `velMat1_mulVec_zero`,
  `velMat1_mulVec_zero_of_one_lt`, `velMat1_mulVec_last`,
  `velMat1_mulVec_last_of_one_le`, `velMat2_mulVec_zero`,
  `velMat2_mulVec_zero_of_one_lt`, `velMat2_mulVec_last`,
  `velMat2_mulVec_last_of_one_le`, `sum_velMat1_mulVec_eq_zero`,
  `sum_velMat2_mulVec_eq_zero`.
- **Kronecker and block-diagonal collision operator**: `betaDiag`, `betaDiag_def`,
  `betaDiag_apply`, `betaInvDiag`, `betaInvDiag_def`, `betaInvDiag_apply`,
  `betaDiag_mul_betaInvDiag`, `betaInvDiag_mul_betaDiag`, `betaInvDiag_eq_inv`,
  `isUnit_betaDiag`, `fpCollisionMatrix`, `fpCollisionMatrix_def`,
  `fpCollisionMatrix_apply`, `fpCollisionMatrix_offDiag_eq_zero`,
  `fpCollisionMatrix_diagBlock_apply`, `fpCollisionMatrix_eq_blockDiagonal`,
  `fpCollisionMatrix_mulVec_block`, `fpCollisionMatrix_mulVec_interior`,
  `fpCollisionMatrix_mulVec_eq_fpFluxDiff`,
  `fpCollisionMatrix_mulVec_sampledMaxwellian`,
  `velMoment_fpCollisionMatrix_mulVec_eq_zero`.
- **Cellwise precomputable blocks and affine reduced collision matrix**:
  `cellXVInner`, `cellXVInner_def`, `cellXVInner_apply`,
  `xvInner_eq_sum_cellXVInner`, `cellCollisionBlock1`, `cellCollisionBlock1_def`,
  `cellCollisionBlock1_apply`, `cellCollisionBlock2`, `cellCollisionBlock2_def`,
  `cellCollisionBlock2_apply`, `reducedCollisionMatrix`,
  `reducedCollisionMatrix_def`, `reducedCollisionMatrix_apply`,
  `reducedCollisionMatrix_eq_matrix_mul`, `reducedCollisionMatrix_eq_affine`.

## Source correspondence

- `main_final.tex`:
  -  and :
    `alphaInterface`, `alphaInterface_succ_eq`, `betaFactor`,
    `sqrt_sampledMaxwellian_div_succ`, `sqrt_sampledMaxwellian_succ_div`,
    `sqrt_sampledMaxwellian_mul_succ_div_succ`, `sqrt_sampledMaxwellian_mul_succ_div`,
    `fpInterfaceFlux_sampledMaxwellian`.
  -  and :
    `velMat1`, `velMat2`, `velMat1_mulVec_apply`, `velMat2_mulVec_apply`,
    `velMat1_mulVec_interior`, `velMat2_mulVec_interior`, `velMat1_mulVec_zero`,
    `velMat1_mulVec_last`, `velMat2_mulVec_zero`, `velMat2_mulVec_last`,
    `sum_velMat1_mulVec_eq_zero`, `sum_velMat2_mulVec_eq_zero`,
    `fpCollisionMatrix_mulVec_interior`.
  - , , and spatial
    block-diagonal decoupling:
    `betaDiag`, `betaInvDiag`, `betaDiag_mul_betaInvDiag`,
    `betaInvDiag_eq_inv`, `isUnit_betaDiag`, `fpCollisionMatrix`,
    `fpCollisionMatrix_offDiag_eq_zero`, `fpCollisionMatrix_diagBlock_apply`,
    `fpCollisionMatrix_eq_blockDiagonal`, `fpCollisionMatrix_mulVec_block`,
    `fpCollisionMatrix_mulVec_eq_fpFluxDiff`,
    `fpCollisionMatrix_mulVec_sampledMaxwellian`.
  - : `velMoment_fpCollisionMatrix_mulVec_eq_zero`.
  - : `cellXVInner`, `xvInner_eq_sum_cellXVInner`,
    `cellCollisionBlock1`, `cellCollisionBlock2`, `reducedCollisionMatrix`,
    `reducedCollisionMatrix_eq_matrix_mul`, `reducedCollisionMatrix_eq_affine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix Kronecker

/-! ### 1. Separable Interface and Field Factors -/

section SeparableFactors

/-- Field-independent velocity-interface factor
$\alpha_{i - 1/2} = \exp\bigl(\frac{\Delta v}{2}(v_{\min} + i\,\Delta v)\bigr)$ for 0-based
interface index `i : ℕ` (so `i = q.val + 1` indexes the upper interface $q + 1/2$ of cell
`q : Fin G.nv`). -/
noncomputable def alphaInterface (G : PhaseSpaceGrid) (i : ℕ) : ℝ :=
  Real.exp ((G.dv / 2) * (G.vmin + (i : ℝ) * G.dv))

/-- Function-level definitional formula for `alphaInterface`. -/
theorem alphaInterface_def (G : PhaseSpaceGrid) :
    alphaInterface G = fun i : ℕ ↦ Real.exp ((G.dv / 2) * (G.vmin + (i : ℝ) * G.dv)) := rfl

/-- Pointwise evaluation formula for `alphaInterface`. -/
@[simp, grind =]
theorem alphaInterface_apply (G : PhaseSpaceGrid) (i : ℕ) :
    alphaInterface G i = Real.exp ((G.dv / 2) * (G.vmin + (i : ℝ) * G.dv)) := rfl

/-- Strict positivity of `alphaInterface`. -/
theorem alphaInterface_pos (G : PhaseSpaceGrid) (i : ℕ) : 0 < alphaInterface G i :=
  Real.exp_pos _

/-- Nonvanishing of `alphaInterface`. -/
theorem alphaInterface_ne_zero (G : PhaseSpaceGrid) (i : ℕ) : alphaInterface G i ≠ 0 :=
  (alphaInterface_pos G i).ne'

/-- Midpoint form of `alphaInterface` at interface `q.val + 1` between adjacent velocity
cells `q` and `q + 1`: $\alpha_{q+1/2} = \exp\bigl(\frac{\Delta v}{4}(v_q + v_{q+1})\bigr)$. -/
theorem alphaInterface_succ_eq (G : PhaseSpaceGrid) (q : Fin G.nv) (hq1 : q.val + 1 < G.nv) :
    alphaInterface G (q.val + 1) =
      Real.exp ((G.dv / 4) * (G.vNode q + G.vNode ⟨q.val + 1, hq1⟩)) := by
  rw [alphaInterface_apply, PhaseSpaceGrid.vNode_apply, PhaseSpaceGrid.vNode_apply]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- Local electric-field factor $\beta(e) = \exp\bigl(-\frac{\Delta v}{2} e\bigr)$. -/
noncomputable def betaFactor (G : PhaseSpaceGrid) (e : ℝ) : ℝ :=
  Real.exp (-(G.dv / 2) * e)

/-- Function-level definitional formula for `betaFactor`. -/
theorem betaFactor_def (G : PhaseSpaceGrid) :
    betaFactor G = fun e : ℝ ↦ Real.exp (-(G.dv / 2) * e) := rfl

/-- Pointwise evaluation formula for `betaFactor`. -/
@[simp, grind =]
theorem betaFactor_apply (G : PhaseSpaceGrid) (e : ℝ) :
    betaFactor G e = Real.exp (-(G.dv / 2) * e) := rfl

/-- Strict positivity of `betaFactor`. -/
theorem betaFactor_pos (G : PhaseSpaceGrid) (e : ℝ) : 0 < betaFactor G e :=
  Real.exp_pos _

/-- Nonvanishing of `betaFactor`. -/
theorem betaFactor_ne_zero (G : PhaseSpaceGrid) (e : ℝ) : betaFactor G e ≠ 0 :=
  (betaFactor_pos G e).ne'

/-- Separable factorization of the downward neighboring Maxwellian ratio when `0 < ρ p`:
$\sqrt{M_{p,q} / M_{p,q+1}} = \alpha_{q+1/2}\,\beta(E_p)$. -/
theorem sqrt_sampledMaxwellian_div_succ (G : PhaseSpaceGrid) {ρ : Fin G.nx → ℝ}
    (E : Fin G.nx → ℝ) {p : Fin G.nx} (hρ : 0 < ρ p) {q : Fin G.nv}
    (hq1 : q.val + 1 < G.nv) :
    Real.sqrt (sampledMaxwellian G ρ E (p, q) /
        sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩)) =
      alphaInterface G (q.val + 1) * betaFactor G (E p) := by
  rw [sampledMaxwellian_apply, sampledMaxwellian_apply]
  have hpre_ne : ρ p / Real.sqrt (2 * Real.pi) ≠ 0 :=
    div_ne_zero hρ.ne' (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
  rw [mul_div_mul_left _ _ hpre_ne, ← Real.exp_sub]
  have hexp :
      -((G.vNode q - E p) ^ 2) / 2 - -((G.vNode ⟨q.val + 1, hq1⟩ - E p) ^ 2) / 2 =
        2 * ((G.dv / 2) * (G.vmin + ((q.val + 1 : ℕ) : ℝ) * G.dv) + -(G.dv / 2) * E p) := by
    rw [PhaseSpaceGrid.vNode_succ G hq1, PhaseSpaceGrid.vNode_apply]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [hexp, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_add,
    alphaInterface_apply, betaFactor_apply]

/-- Separable factorization of the upward neighboring Maxwellian ratio when `0 < ρ p`:
$\sqrt{M_{p,q+1} / M_{p,q}} = \alpha_{q+1/2}^{-1}\,\beta(E_p)^{-1}$. -/
theorem sqrt_sampledMaxwellian_succ_div (G : PhaseSpaceGrid) {ρ : Fin G.nx → ℝ}
    (E : Fin G.nx → ℝ) {p : Fin G.nx} (hρ : 0 < ρ p) {q : Fin G.nv}
    (hq1 : q.val + 1 < G.nv) :
    Real.sqrt (sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩) /
        sampledMaxwellian G ρ E (p, q)) =
      (alphaInterface G (q.val + 1))⁻¹ * (betaFactor G (E p))⁻¹ := by
  rw [← inv_div, Real.sqrt_inv, sqrt_sampledMaxwellian_div_succ G E hρ hq1, mul_inv, mul_comm]

private lemma sqrt_mul_div_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) / b = Real.sqrt (a / b) := by
  rw [div_eq_iff hb.ne']
  have hsq : a * b = (a / b) * b ^ 2 := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
  rw [hsq, Real.sqrt_mul (div_pos ha hb).le (b ^ 2), Real.sqrt_sq hb.le]

private lemma sqrt_mul_div_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) / a = Real.sqrt (b / a) := by
  rw [mul_comm a b, sqrt_mul_div_right hb ha]

/-- Interface weight simplification at the upper cell when `0 < ρ p`:
$\sqrt{M_{p,q} M_{p,q+1}} / M_{p,q+1} = \alpha_{q+1/2}\,\beta(E_p)$. -/
theorem sqrt_sampledMaxwellian_mul_succ_div_succ (G : PhaseSpaceGrid) {ρ : Fin G.nx → ℝ}
    (E : Fin G.nx → ℝ) {p : Fin G.nx} (hρ : 0 < ρ p) {q : Fin G.nv}
    (hq1 : q.val + 1 < G.nv) :
    Real.sqrt (sampledMaxwellian G ρ E (p, q) *
        sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩)) /
        sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩) =
      alphaInterface G (q.val + 1) * betaFactor G (E p) := by
  rw [sqrt_mul_div_right (sampledMaxwellian_pos G E hρ) (sampledMaxwellian_pos G E hρ),
    sqrt_sampledMaxwellian_div_succ G E hρ hq1]

/-- Interface weight simplification at the lower cell when `0 < ρ p`:
$\sqrt{M_{p,q} M_{p,q+1}} / M_{p,q} = \alpha_{q+1/2}^{-1}\,\beta(E_p)^{-1}$. -/
theorem sqrt_sampledMaxwellian_mul_succ_div (G : PhaseSpaceGrid) {ρ : Fin G.nx → ℝ}
    (E : Fin G.nx → ℝ) {p : Fin G.nx} (hρ : 0 < ρ p) {q : Fin G.nv}
    (hq1 : q.val + 1 < G.nv) :
    Real.sqrt (sampledMaxwellian G ρ E (p, q) *
        sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩)) /
        sampledMaxwellian G ρ E (p, q) =
      (alphaInterface G (q.val + 1))⁻¹ * (betaFactor G (E p))⁻¹ := by
  rw [sqrt_mul_div_left (sampledMaxwellian_pos G E hρ) (sampledMaxwellian_pos G E hρ),
    sqrt_sampledMaxwellian_succ_div G E hρ hq1]

/-- Separable evaluation of the interior Fokker--Planck interface flux `fpInterfaceFlux` on
`sampledMaxwellian` when `0 < ρ p`. -/
theorem fpInterfaceFlux_sampledMaxwellian (G : PhaseSpaceGrid) {ρ : Fin G.nx → ℝ}
    (E : Fin G.nx → ℝ) (z : Fin G.nx × Fin G.nv → ℝ) {p : Fin G.nx} (hρ : 0 < ρ p)
    {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < G.nv) :
    fpInterfaceFlux G (sampledMaxwellian G ρ E) z p i =
      alphaInterface G i * betaFactor G (E p) * z (p, ⟨i, hi1⟩) -
        (alphaInterface G i)⁻¹ * (betaFactor G (E p))⁻¹ * z (p, ⟨i - 1, by omega⟩) := by
  let q : Fin G.nv := ⟨i - 1, by omega⟩
  have hq1 : q.val + 1 < G.nv := by simp only [q]; omega
  have hi_eq : q.val + 1 = i := by simp only [q]; omega
  rw [fpInterfaceFlux_of_mem G (sampledMaxwellian G ρ E) z p hi0 hi1, mul_sub]
  have hright :
      Real.sqrt (sampledMaxwellian G ρ E (p, ⟨i - 1, by omega⟩) *
          sampledMaxwellian G ρ E (p, ⟨i, hi1⟩)) *
          (z (p, ⟨i, hi1⟩) / sampledMaxwellian G ρ E (p, ⟨i, hi1⟩)) =
        alphaInterface G i * betaFactor G (E p) * z (p, ⟨i, hi1⟩) := by
    rw [div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv]
    have hw := sqrt_sampledMaxwellian_mul_succ_div_succ G E hρ hq1
    simp only [hi_eq] at hw
    change Real.sqrt (sampledMaxwellian G ρ E (p, ⟨i - 1, by omega⟩) *
        sampledMaxwellian G ρ E (p, ⟨i, hi1⟩)) / sampledMaxwellian G ρ E (p, ⟨i, hi1⟩) =
      alphaInterface G i * betaFactor G (E p) at hw
    rw [hw, mul_comm]
  have hleft :
      Real.sqrt (sampledMaxwellian G ρ E (p, ⟨i - 1, by omega⟩) *
          sampledMaxwellian G ρ E (p, ⟨i, hi1⟩)) *
          (z (p, ⟨i - 1, by omega⟩) / sampledMaxwellian G ρ E (p, ⟨i - 1, by omega⟩)) =
        (alphaInterface G i)⁻¹ * (betaFactor G (E p))⁻¹ * z (p, ⟨i - 1, by omega⟩) := by
    rw [div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv]
    have hw := sqrt_sampledMaxwellian_mul_succ_div G E hρ hq1
    simp only [hi_eq] at hw
    change Real.sqrt (sampledMaxwellian G ρ E (p, ⟨i - 1, by omega⟩) *
        sampledMaxwellian G ρ E (p, ⟨i, hi1⟩)) / sampledMaxwellian G ρ E (p, ⟨i - 1, by omega⟩) =
      (alphaInterface G i)⁻¹ * (betaFactor G (E p))⁻¹ at hw
    rw [hw, mul_comm]
  rw [hright, hleft]

end SeparableFactors

/-! ### 2. Velocity-Space Matrices $V_1, V_2$ -/

section VelocityMatrices

/-- Field-independent upper-bidiagonal velocity matrix $V_1 \in \mathbb{R}^{N_v \times N_v}$
carrying the $\alpha_{q \pm 1/2}$ factors, dropping missing no-flux boundary terms at `q = 0` and
`q.val + 1 = G.nv`. -/
noncomputable def velMat1 (G : PhaseSpaceGrid) : Matrix (Fin G.nv) (Fin G.nv) ℝ :=
  Matrix.of fun q q' ↦
    (if q'.val = q.val + 1 then alphaInterface G (q.val + 1) / G.dv ^ 2 else 0) +
    (if q' = q then (if 1 ≤ q.val then -(alphaInterface G q.val / G.dv ^ 2) else 0) else 0)

/-- Definitional formula for `velMat1`. -/
theorem velMat1_def (G : PhaseSpaceGrid) :
    velMat1 G =
      Matrix.of fun q q' ↦
        (if q'.val = q.val + 1 then alphaInterface G (q.val + 1) / G.dv ^ 2 else 0) +
        (if q' = q then (if 1 ≤ q.val then -(alphaInterface G q.val / G.dv ^ 2) else 0)
          else 0) := rfl

/-- Entrywise evaluation formula for `velMat1`. -/
@[simp, grind =]
theorem velMat1_apply (G : PhaseSpaceGrid) (q q' : Fin G.nv) :
    velMat1 G q q' =
      (if q'.val = q.val + 1 then alphaInterface G (q.val + 1) / G.dv ^ 2 else 0) +
      (if q' = q then (if 1 ≤ q.val then -(alphaInterface G q.val / G.dv ^ 2) else 0)
        else 0) := rfl

/-- Field-independent lower-bidiagonal velocity matrix $V_2 \in \mathbb{R}^{N_v \times N_v}$
carrying the $\alpha_{q \pm 1/2}^{-1}$ factors, dropping missing no-flux boundary terms at `q = 0`
and `q.val + 1 = G.nv`. -/
noncomputable def velMat2 (G : PhaseSpaceGrid) : Matrix (Fin G.nv) (Fin G.nv) ℝ :=
  Matrix.of fun q q' ↦
    (if q'.val + 1 = q.val then (alphaInterface G q.val)⁻¹ / G.dv ^ 2 else 0) +
    (if q' = q then
      (if q.val + 1 < G.nv then -((alphaInterface G (q.val + 1))⁻¹ / G.dv ^ 2) else 0)
    else 0)

/-- Definitional formula for `velMat2`. -/
theorem velMat2_def (G : PhaseSpaceGrid) :
    velMat2 G =
      Matrix.of fun q q' ↦
        (if q'.val + 1 = q.val then (alphaInterface G q.val)⁻¹ / G.dv ^ 2 else 0) +
        (if q' = q then
          (if q.val + 1 < G.nv then -((alphaInterface G (q.val + 1))⁻¹ / G.dv ^ 2) else 0)
        else 0) := rfl

/-- Entrywise evaluation formula for `velMat2`. -/
@[simp, grind =]
theorem velMat2_apply (G : PhaseSpaceGrid) (q q' : Fin G.nv) :
    velMat2 G q q' =
      (if q'.val + 1 = q.val then (alphaInterface G q.val)⁻¹ / G.dv ^ 2 else 0) +
      (if q' = q then
        (if q.val + 1 < G.nv then -((alphaInterface G (q.val + 1))⁻¹ / G.dv ^ 2) else 0)
      else 0) := rfl

/-- General action formula for `velMat1` valid for all $N_v \ge 1$ and all velocity cells
`q : Fin G.nv`. -/
theorem velMat1_mulVec_apply (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) (q : Fin G.nv) :
    (velMat1 G *ᵥ w) q =
      ((if hq1 : q.val + 1 < G.nv then
          alphaInterface G (q.val + 1) * w ⟨q.val + 1, hq1⟩
        else 0) -
        (if 1 ≤ q.val then alphaInterface G q.val * w q else 0)) / G.dv ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, velMat1_apply, add_mul, Finset.sum_add_distrib]
  have hdiag :
      ∑ q' : Fin G.nv,
          (if q' = q then (if 1 ≤ q.val then -(alphaInterface G q.val / G.dv ^ 2) else 0)
            else 0) * w q' =
        (if 1 ≤ q.val then -(alphaInterface G q.val / G.dv ^ 2) else 0) * w q := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsup :
      ∑ q' : Fin G.nv,
          (if q'.val = q.val + 1 then alphaInterface G (q.val + 1) / G.dv ^ 2 else 0) * w q' =
        if hq1 : q.val + 1 < G.nv then
          (alphaInterface G (q.val + 1) / G.dv ^ 2) * w ⟨q.val + 1, hq1⟩
        else 0 := by
    split_ifs with hq1
    · have heq : ∀ q' : Fin G.nv, (q'.val = q.val + 1) ↔ (q' = ⟨q.val + 1, hq1⟩) :=
        fun q' ↦ by simp only [Fin.ext_iff]
      simp only [heq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · refine Finset.sum_eq_zero fun q' _ ↦ ?_
      have hne : q'.val ≠ q.val + 1 := by omega
      simp only [hne, ↓reduceIte, zero_mul]
  rw [hdiag, hsup]
  split_ifs <;> ring

/-- General action formula for `velMat2` valid for all $N_v \ge 1$ and all velocity cells
`q : Fin G.nv`. -/
theorem velMat2_mulVec_apply (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) (q : Fin G.nv) :
    (velMat2 G *ᵥ w) q =
      ((if hq0 : 1 ≤ q.val then
          (alphaInterface G q.val)⁻¹ * w ⟨q.val - 1, by omega⟩
        else 0) -
        (if q.val + 1 < G.nv then (alphaInterface G (q.val + 1))⁻¹ * w q else 0)) /
        G.dv ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, velMat2_apply, add_mul, Finset.sum_add_distrib]
  have hdiag :
      ∑ q' : Fin G.nv,
          (if q' = q then
            (if q.val + 1 < G.nv then -((alphaInterface G (q.val + 1))⁻¹ / G.dv ^ 2) else 0)
          else 0) * w q' =
        (if q.val + 1 < G.nv then -((alphaInterface G (q.val + 1))⁻¹ / G.dv ^ 2) else 0) *
          w q := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsub :
      ∑ q' : Fin G.nv,
          (if q'.val + 1 = q.val then (alphaInterface G q.val)⁻¹ / G.dv ^ 2 else 0) * w q' =
        if hq0 : 1 ≤ q.val then
          ((alphaInterface G q.val)⁻¹ / G.dv ^ 2) * w ⟨q.val - 1, by omega⟩
        else 0 := by
    split_ifs with hq0
    · have heq : ∀ q' : Fin G.nv, (q'.val + 1 = q.val) ↔ (q' = ⟨q.val - 1, by omega⟩) :=
        fun q' ↦ by simp only [Fin.ext_iff]; omega
      simp only [heq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · refine Finset.sum_eq_zero fun q' _ ↦ ?_
      have hne : q'.val + 1 ≠ q.val := by omega
      simp only [hne, ↓reduceIte, zero_mul]
  rw [hdiag, hsub]
  split_ifs <;> ring

/-- Interior action formula for `velMat1` when `1 ≤ q.val` and `q.val + 1 < G.nv`:
$(V_1 \mathbf{w})_q = (\alpha_{q+1/2} w_{q+1} - \alpha_{q-1/2} w_q) / \Delta v^2$. -/
theorem velMat1_mulVec_interior (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 < G.nv) :
    (velMat1 G *ᵥ w) q =
      (alphaInterface G (q.val + 1) * w ⟨q.val + 1, hq1⟩ - alphaInterface G q.val * w q) /
        G.dv ^ 2 := by
  rw [velMat1_mulVec_apply, dite_eq_left hq1, ite_eq_left hq0]

/-- Interior action formula for `velMat2` when `1 ≤ q.val` and `q.val + 1 < G.nv`:
$(V_2 \mathbf{w})_q = (\alpha_{q-1/2}^{-1} w_{q-1} - \alpha_{q+1/2}^{-1} w_q) / \Delta v^2$. -/
theorem velMat2_mulVec_interior (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 < G.nv) :
    (velMat2 G *ᵥ w) q =
      ((alphaInterface G q.val)⁻¹ * w ⟨q.val - 1, by omega⟩ -
        (alphaInterface G (q.val + 1))⁻¹ * w q) / G.dv ^ 2 := by
  rw [velMat2_mulVec_apply, dite_eq_left hq0, ite_eq_left hq1]

/-- Boundary action formula for `velMat1` at the first velocity cell `q.val = 0`. -/
theorem velMat1_mulVec_zero (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : q.val = 0) :
    (velMat1 G *ᵥ w) q =
      (if hq1 : 1 < G.nv then alphaInterface G 1 * w ⟨1, hq1⟩ else 0) / G.dv ^ 2 := by
  have hnot : ¬(1 ≤ q.val) := by omega
  rw [velMat1_mulVec_apply, ite_eq_right hnot, sub_zero]
  simp only [hq0, zero_add]

/-- Explicit boundary action formula for `velMat1` at `q.val = 0` when $N_v > 1$. -/
theorem velMat1_mulVec_zero_of_one_lt (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : q.val = 0) (hq1 : 1 < G.nv) :
    (velMat1 G *ᵥ w) q = (alphaInterface G 1 * w ⟨1, hq1⟩) / G.dv ^ 2 := by
  rw [velMat1_mulVec_zero G w hq0, dite_eq_left hq1]

/-- Boundary action formula for `velMat1` at the last velocity cell `q.val + 1 = G.nv`. -/
theorem velMat1_mulVec_last (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq1 : q.val + 1 = G.nv) :
    (velMat1 G *ᵥ w) q = -(if 1 ≤ q.val then alphaInterface G q.val * w q else 0) / G.dv ^ 2 := by
  rw [velMat1_mulVec_apply]
  have hnot : ¬(q.val + 1 < G.nv) := by omega
  simp only [hnot, ↓reduceDIte, zero_sub]

/-- Explicit boundary action formula for `velMat1` at `q.val + 1 = G.nv` when
`1 ≤ q.val`. -/
theorem velMat1_mulVec_last_of_one_le (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 = G.nv) :
    (velMat1 G *ᵥ w) q = -(alphaInterface G q.val * w q) / G.dv ^ 2 := by
  rw [velMat1_mulVec_last G w hq1, ite_eq_left hq0]

/-- Boundary action formula for `velMat2` at the first velocity cell `q.val = 0`. -/
theorem velMat2_mulVec_zero (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : q.val = 0) :
    (velMat2 G *ᵥ w) q =
      -(if 1 < G.nv then (alphaInterface G 1)⁻¹ * w q else 0) / G.dv ^ 2 := by
  have hnot : ¬(1 ≤ q.val) := by omega
  rw [velMat2_mulVec_apply, dite_eq_right hnot, zero_sub]
  simp only [hq0, zero_add]

/-- Explicit boundary action formula for `velMat2` at `q.val = 0` when $N_v > 1$. -/
theorem velMat2_mulVec_zero_of_one_lt (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : q.val = 0) (hq1 : 1 < G.nv) :
    (velMat2 G *ᵥ w) q = -((alphaInterface G 1)⁻¹ * w q) / G.dv ^ 2 := by
  rw [velMat2_mulVec_zero G w hq0, ite_eq_left hq1]

/-- Boundary action formula for `velMat2` at the last velocity cell `q.val + 1 = G.nv`. -/
theorem velMat2_mulVec_last (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq1 : q.val + 1 = G.nv) :
    (velMat2 G *ᵥ w) q =
      (if hq0 : 1 ≤ q.val then (alphaInterface G q.val)⁻¹ * w ⟨q.val - 1, by omega⟩ else 0) /
        G.dv ^ 2 := by
  rw [velMat2_mulVec_apply]
  have hnot : ¬(q.val + 1 < G.nv) := by omega
  simp only [hnot, ↓reduceIte, sub_zero]

/-- Explicit boundary action formula for `velMat2` at `q.val + 1 = G.nv` when
`1 ≤ q.val`. -/
theorem velMat2_mulVec_last_of_one_le (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) {q : Fin G.nv}
    (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 = G.nv) :
    (velMat2 G *ᵥ w) q = ((alphaInterface G q.val)⁻¹ * w ⟨q.val - 1, by omega⟩) / G.dv ^ 2 := by
  rw [velMat2_mulVec_last G w hq1, dite_eq_left hq0]

/-- Velocity-space mass conservation (zero column sums) for `velMat1`:
$\sum_{q} (V_1 \mathbf{w})_q = 0$. -/
theorem sum_velMat1_mulVec_eq_zero (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) :
    ∑ q : Fin G.nv, (velMat1 G *ᵥ w) q = 0 := by
  let F : ℕ → ℝ := fun i ↦ if h : 1 ≤ i ∧ i < G.nv then alphaInterface G i * w ⟨i, h.2⟩ else 0
  have hterm : ∀ q : Fin G.nv, (velMat1 G *ᵥ w) q = (F (q.val + 1) - F q.val) / G.dv ^ 2 := by
    intro q
    rw [velMat1_mulVec_apply]
    have hsucc :
        F (q.val + 1) =
          if hq1 : q.val + 1 < G.nv then
            alphaInterface G (q.val + 1) * w ⟨q.val + 1, hq1⟩
          else 0 := by
      dsimp only [F]
      split_ifs with h hq1 hq1 <;> first | omega | rfl
    have hcur : F q.val = if 1 ≤ q.val then alphaInterface G q.val * w q else 0 := by
      dsimp only [F]
      split_ifs with h hq0 hq0
      · rfl
      · exact absurd h.1 hq0
      · exact absurd ⟨hq0, q.isLt⟩ h
      · rfl
    rw [hsucc, hcur]
  simp_rw [hterm, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (i + 1) - F i) G.nv, Finset.sum_range_sub F G.nv]
  have hF0 : F 0 = 0 := by simp [F]
  have hFnv : F G.nv = 0 := by simp [F]
  rw [hFnv, hF0, sub_zero, zero_div]

/-- Velocity-space mass conservation (zero column sums) for `velMat2`:
$\sum_{q} (V_2 \mathbf{w})_q = 0$. -/
theorem sum_velMat2_mulVec_eq_zero (G : PhaseSpaceGrid) (w : Fin G.nv → ℝ) :
    ∑ q : Fin G.nv, (velMat2 G *ᵥ w) q = 0 := by
  let F : ℕ → ℝ := fun i ↦
    if h : 1 ≤ i ∧ i < G.nv then (alphaInterface G i)⁻¹ * w ⟨i - 1, by omega⟩ else 0
  have hterm : ∀ q : Fin G.nv, (velMat2 G *ᵥ w) q = -((F (q.val + 1) - F q.val) / G.dv ^ 2) := by
    intro q
    rw [velMat2_mulVec_apply]
    have hsucc :
        F (q.val + 1) =
          if q.val + 1 < G.nv then (alphaInterface G (q.val + 1))⁻¹ * w q else 0 := by
      dsimp only [F]
      split_ifs with h hq1 hq1
      · have hfin : (⟨q.val + 1 - 1, by omega⟩ : Fin G.nv) = q :=
          Fin.ext (Nat.add_sub_cancel q.val 1)
        rw [hfin]
      · omega
      · omega
      · rfl
    have hcur :
        F q.val =
          if hq0 : 1 ≤ q.val then (alphaInterface G q.val)⁻¹ * w ⟨q.val - 1, by omega⟩ else 0 := by
      dsimp only [F]
      split_ifs with h hq0 hq0
      · rfl
      · exact absurd h.1 hq0
      · exact absurd ⟨hq0, q.isLt⟩ h
      · rfl
    rw [hsucc, hcur]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (i + 1) - F i) G.nv, Finset.sum_range_sub F G.nv]
  have hF0 : F 0 = 0 := by simp [F]
  have hFnv : F G.nv = 0 := by simp [F]
  rw [hFnv, hF0, sub_zero, zero_div, neg_zero]

end VelocityMatrices

/-! ### 3. Kronecker and Block-Diagonal Collision Operator -/

section CollisionOperator

/-- Spatial diagonal field matrix $B[\mathbf{E}] = \mathrm{diag}(\beta(E_p))_{p}$. -/
noncomputable def betaDiag (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    Matrix (Fin G.nx) (Fin G.nx) ℝ :=
  Matrix.diagonal fun p ↦ betaFactor G (E p)

/-- Definitional formula for `betaDiag`. -/
theorem betaDiag_def (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    betaDiag G E = Matrix.diagonal fun p ↦ betaFactor G (E p) := rfl

/-- Entrywise evaluation formula for `betaDiag`. -/
@[simp, grind =]
theorem betaDiag_apply (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) (p₁ p₂ : Fin G.nx) :
    betaDiag G E p₁ p₂ = if p₁ = p₂ then betaFactor G (E p₁) else 0 :=
  Matrix.diagonal_apply _ p₁ p₂

/-- Spatial diagonal inverse-field matrix
$B[\mathbf{E}]^{-1} = \mathrm{diag}(\beta(E_p)^{-1})_{p}$. -/
noncomputable def betaInvDiag (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    Matrix (Fin G.nx) (Fin G.nx) ℝ :=
  Matrix.diagonal fun p ↦ (betaFactor G (E p))⁻¹

/-- Definitional formula for `betaInvDiag`. -/
theorem betaInvDiag_def (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    betaInvDiag G E = Matrix.diagonal fun p ↦ (betaFactor G (E p))⁻¹ := rfl

/-- Entrywise evaluation formula for `betaInvDiag`. -/
@[simp, grind =]
theorem betaInvDiag_apply (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) (p₁ p₂ : Fin G.nx) :
    betaInvDiag G E p₁ p₂ = if p₁ = p₂ then (betaFactor G (E p₁))⁻¹ else 0 :=
  Matrix.diagonal_apply _ p₁ p₂

/-- Right inverse identity $B[\mathbf{E}]\,B[\mathbf{E}]^{-1} = I_{N_x}$. -/
@[simp]
theorem betaDiag_mul_betaInvDiag (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    betaDiag G E * betaInvDiag G E = 1 := by
  rw [betaDiag_def, betaInvDiag_def, Matrix.diagonal_mul_diagonal]
  have hdiag :
      (fun p : Fin G.nx ↦ betaFactor G (E p) * (betaFactor G (E p))⁻¹) = fun _ ↦ 1 := by
    ext p
    exact mul_inv_cancel₀ (betaFactor_ne_zero G (E p))
  rw [hdiag, Matrix.diagonal_one]

/-- Left inverse identity $B[\mathbf{E}]^{-1}\,B[\mathbf{E}] = I_{N_x}$. -/
@[simp]
theorem betaInvDiag_mul_betaDiag (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    betaInvDiag G E * betaDiag G E = 1 := by
  rw [betaInvDiag_def, betaDiag_def, Matrix.diagonal_mul_diagonal]
  have hdiag :
      (fun p : Fin G.nx ↦ (betaFactor G (E p))⁻¹ * betaFactor G (E p)) = fun _ ↦ 1 := by
    ext p
    exact inv_mul_cancel₀ (betaFactor_ne_zero G (E p))
  rw [hdiag, Matrix.diagonal_one]

/-- Identification of `betaInvDiag` with the matrix inverse `(betaDiag G E)⁻¹`. -/
theorem betaInvDiag_eq_inv (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    betaInvDiag G E = (betaDiag G E)⁻¹ :=
  (Matrix.inv_eq_left_inv (betaInvDiag_mul_betaDiag G E)).symm

/-- Invertibility of `betaDiag G E` for every electric field `E`. -/
theorem isUnit_betaDiag (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) : IsUnit (betaDiag G E) :=
  ⟨⟨betaDiag G E, betaInvDiag G E, betaDiag_mul_betaInvDiag G E, betaInvDiag_mul_betaDiag G E⟩,
    rfl⟩

/-- Separable Kronecker decomposition of the discrete Fokker--Planck collision matrix:
$L[\mathbf{E}] = B[\mathbf{E}] \otimes V_1 + B[\mathbf{E}]^{-1} \otimes V_2$. -/
noncomputable def fpCollisionMatrix (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ :=
  betaDiag G E ⊗ₖ velMat1 G + betaInvDiag G E ⊗ₖ velMat2 G

/-- Definitional formula for `fpCollisionMatrix`. -/
theorem fpCollisionMatrix_def (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    fpCollisionMatrix G E = betaDiag G E ⊗ₖ velMat1 G + betaInvDiag G E ⊗ₖ velMat2 G := rfl

/-- Entrywise evaluation formula for `fpCollisionMatrix`. -/
@[simp, grind =]
theorem fpCollisionMatrix_apply (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (pq pq' : Fin G.nx × Fin G.nv) :
    fpCollisionMatrix G E pq pq' =
      betaDiag G E pq.1 pq'.1 * velMat1 G pq.2 pq'.2 +
        betaInvDiag G E pq.1 pq'.1 * velMat2 G pq.2 pq'.2 := rfl

/-- Off-diagonal spatial blocks of `fpCollisionMatrix` vanish identically. -/
theorem fpCollisionMatrix_offDiag_eq_zero (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    {p p' : Fin G.nx} (hp : p ≠ p') (q q' : Fin G.nv) :
    fpCollisionMatrix G E (p, q) (p', q') = 0 := by
  simp [hp]

/-- Diagonal spatial block entries of `fpCollisionMatrix`. -/
theorem fpCollisionMatrix_diagBlock_apply (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (p : Fin G.nx) (q q' : Fin G.nv) :
    fpCollisionMatrix G E (p, q) (p, q') =
      betaFactor G (E p) * velMat1 G q q' + (betaFactor G (E p))⁻¹ * velMat2 G q q' := by
  simp

/-- Block-diagonal representation of `fpCollisionMatrix` after commuting the `(x, v)` index
factors: $[L[\mathbf{E}]]_{pp} = \beta(E_p) V_1 + \beta(E_p)^{-1} V_2$. -/
theorem fpCollisionMatrix_eq_blockDiagonal (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ) :
    fpCollisionMatrix G E =
      Matrix.reindex (Equiv.prodComm (Fin G.nv) (Fin G.nx))
        (Equiv.prodComm (Fin G.nv) (Fin G.nx))
        (Matrix.blockDiagonal fun p : Fin G.nx ↦
          betaFactor G (E p) • velMat1 G + (betaFactor G (E p))⁻¹ • velMat2 G) := by
  rw [fpCollisionMatrix_def, betaDiag_def, betaInvDiag_def,
    Matrix.diagonal_kronecker, Matrix.diagonal_kronecker]
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Spatial cell decoupling of the action of `fpCollisionMatrix`: at cell `p`, `L[E]` acts
only on the velocity slice `q' ↦ z (p, q')` via $\beta(E_p) V_1 + \beta(E_p)^{-1} V_2$. -/
theorem fpCollisionMatrix_mulVec_block (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (z : Fin G.nx × Fin G.nv → ℝ) (p : Fin G.nx) (q : Fin G.nv) :
    (fpCollisionMatrix G E *ᵥ z) (p, q) =
      ((betaFactor G (E p) • velMat1 G + (betaFactor G (E p))⁻¹ • velMat2 G) *ᵥ
        (fun q' ↦ z (p, q'))) q := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow :
      ∑ p' : Fin G.nx, ∑ q' : Fin G.nv, fpCollisionMatrix G E (p, q) (p', q') * z (p', q') =
        ∑ q' : Fin G.nv,
          (betaFactor G (E p) * velMat1 G q q' +
            (betaFactor G (E p))⁻¹ * velMat2 G q q') * z (p, q') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    have hcell :
        ∀ p' : Fin G.nx,
          fpCollisionMatrix G E (p, q) (p', q') * z (p', q') =
            if p' = p then
              (betaFactor G (E p) * velMat1 G q q' +
                (betaFactor G (E p))⁻¹ * velMat2 G q q') * z (p', q')
            else 0 := by
      intro p'
      by_cases hp' : p' = p
      · subst hp'
        rw [fpCollisionMatrix_diagBlock_apply, ite_eq_left rfl]
      · rw [fpCollisionMatrix_offDiag_eq_zero G E (Ne.symm hp'), zero_mul, ite_eq_right hp']
    simp only [hcell, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrow]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Interior separable three-point stencil for `fpCollisionMatrix *ᵥ z` when `1 ≤ q.val` and
`q.val + 1 < G.nv`. -/
theorem fpCollisionMatrix_mulVec_interior (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (z : Fin G.nx × Fin G.nv → ℝ) (p : Fin G.nx) {q : Fin G.nv}
    (hq0 : 1 ≤ q.val) (hq1 : q.val + 1 < G.nv) :
    (fpCollisionMatrix G E *ᵥ z) (p, q) =
      (alphaInterface G (q.val + 1) * betaFactor G (E p) * z (p, ⟨q.val + 1, hq1⟩) +
        (alphaInterface G q.val)⁻¹ * (betaFactor G (E p))⁻¹ * z (p, ⟨q.val - 1, by omega⟩) -
        ((alphaInterface G (q.val + 1))⁻¹ * (betaFactor G (E p))⁻¹ +
          alphaInterface G q.val * betaFactor G (E p)) * z (p, q)) / G.dv ^ 2 := by
  rw [fpCollisionMatrix_mulVec_block, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    velMat1_mulVec_interior G _ hq0 hq1, velMat2_mulVec_interior G _ hq0 hq1]
  ring

/-- Equivalence of the Kronecker collision matrix `fpCollisionMatrix G E` with the
geometric-mean conservative flux-difference operator `fpFluxDiff` for every positive density
profile `ρ`. -/
theorem fpCollisionMatrix_mulVec_eq_fpFluxDiff (G : PhaseSpaceGrid)
    {ρ : Fin G.nx → ℝ} (E : Fin G.nx → ℝ) (hρ : ∀ p, 0 < ρ p)
    (z : Fin G.nx × Fin G.nv → ℝ) :
    fpCollisionMatrix G E *ᵥ z = fpFluxDiff G (sampledMaxwellian G ρ E) z := by
  ext ⟨p, q⟩
  rw [fpCollisionMatrix_mulVec_block, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    velMat1_mulVec_apply, velMat2_mulVec_apply, fpFluxDiff_apply]
  have hupper :
      fpInterfaceFlux G (sampledMaxwellian G ρ E) z p (q.val + 1) =
        if hq1 : q.val + 1 < G.nv then
          alphaInterface G (q.val + 1) * betaFactor G (E p) * z (p, ⟨q.val + 1, hq1⟩) -
            (alphaInterface G (q.val + 1))⁻¹ * (betaFactor G (E p))⁻¹ * z (p, q)
        else 0 := by
    split_ifs with hq1
    · rw [fpInterfaceFlux_sampledMaxwellian G E z (hρ p) (by omega) hq1]
      simp only [Nat.add_sub_cancel, Fin.eta]
    · exact fpInterfaceFlux_of_le G (sampledMaxwellian G ρ E) z p (by omega)
  have hlower :
      fpInterfaceFlux G (sampledMaxwellian G ρ E) z p q.val =
        if hq0 : 1 ≤ q.val then
          alphaInterface G q.val * betaFactor G (E p) * z (p, q) -
            (alphaInterface G q.val)⁻¹ * (betaFactor G (E p))⁻¹ * z (p, ⟨q.val - 1, by omega⟩)
        else 0 := by
    split_ifs with hq0
    · rw [fpInterfaceFlux_sampledMaxwellian G E z (hρ p) hq0 q.isLt]
    · have hq0_eq : q.val = 0 := by omega
      rw [hq0_eq, fpInterfaceFlux_zero]
  rw [hupper, hlower]
  split_ifs <;> ring

/-- Unconditional discrete equilibrium annihilation: `fpCollisionMatrix G E` annihilates
`sampledMaxwellian G ρ E` for all `ρ, E : Fin G.nx → ℝ`. -/
theorem fpCollisionMatrix_mulVec_sampledMaxwellian (G : PhaseSpaceGrid)
    (ρ E : Fin G.nx → ℝ) :
    fpCollisionMatrix G E *ᵥ sampledMaxwellian G ρ E = 0 := by
  ext ⟨p, q⟩
  rw [Pi.zero_apply, fpCollisionMatrix_mulVec_block, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    velMat1_mulVec_apply, velMat2_mulVec_apply]
  have hpair :
      ∀ {q₀ : Fin G.nv} (hq1 : q₀.val + 1 < G.nv),
        betaFactor G (E p) *
            (alphaInterface G (q₀.val + 1) * sampledMaxwellian G ρ E (p, ⟨q₀.val + 1, hq1⟩)) =
          (betaFactor G (E p))⁻¹ *
            ((alphaInterface G (q₀.val + 1))⁻¹ * sampledMaxwellian G ρ E (p, q₀)) := by
    intro q₀ hq1
    simp only [sampledMaxwellian_apply, alphaInterface_apply, betaFactor_apply]
    have hmul :
        Real.exp (-(G.dv / 2) * E p) *
            (Real.exp ((G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv)) *
              ((ρ p / Real.sqrt (2 * Real.pi)) *
                Real.exp (-((G.vNode ⟨q₀.val + 1, hq1⟩ - E p) ^ 2) / 2))) =
          (ρ p / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(G.dv / 2) * E p +
              (G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv) -
              ((G.vNode ⟨q₀.val + 1, hq1⟩ - E p) ^ 2) / 2) := by
      calc
        Real.exp (-(G.dv / 2) * E p) *
            (Real.exp ((G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv)) *
              ((ρ p / Real.sqrt (2 * Real.pi)) *
                Real.exp (-((G.vNode ⟨q₀.val + 1, hq1⟩ - E p) ^ 2) / 2)))
            = (ρ p / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-(G.dv / 2) * E p) *
                  Real.exp ((G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv)) *
                  Real.exp (-((G.vNode ⟨q₀.val + 1, hq1⟩ - E p) ^ 2) / 2)) := by ring
        _ = (ρ p / Real.sqrt (2 * Real.pi)) *
              Real.exp (-(G.dv / 2) * E p +
                (G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv) -
                ((G.vNode ⟨q₀.val + 1, hq1⟩ - E p) ^ 2) / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hmul' :
        (Real.exp (-(G.dv / 2) * E p))⁻¹ *
            ((Real.exp ((G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv)))⁻¹ *
              ((ρ p / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q₀ - E p) ^ 2) / 2))) =
          (ρ p / Real.sqrt (2 * Real.pi)) *
            Real.exp ((G.dv / 2) * E p -
              (G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv) -
              ((G.vNode q₀ - E p) ^ 2) / 2) := by
      rw [← Real.exp_neg, ← Real.exp_neg]
      calc
        Real.exp (-(-(G.dv / 2) * E p)) *
            (Real.exp (-((G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv))) *
              ((ρ p / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q₀ - E p) ^ 2) / 2)))
            = (ρ p / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-(-(G.dv / 2) * E p)) *
                  Real.exp (-((G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv))) *
                  Real.exp (-((G.vNode q₀ - E p) ^ 2) / 2)) := by ring
        _ = (ρ p / Real.sqrt (2 * Real.pi)) *
              Real.exp ((G.dv / 2) * E p -
                (G.dv / 2) * (G.vmin + ((q₀.val + 1 : ℕ) : ℝ) * G.dv) -
                ((G.vNode q₀ - E p) ^ 2) / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hmul, hmul']
    congr 2
    rw [PhaseSpaceGrid.vNode_succ G hq1, PhaseSpaceGrid.vNode_apply]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hzero_up :
      (if hq1 : q.val + 1 < G.nv then
          betaFactor G (E p) *
            (alphaInterface G (q.val + 1) * sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩))
        else 0) -
        (if q.val + 1 < G.nv then
          (betaFactor G (E p))⁻¹ *
            ((alphaInterface G (q.val + 1))⁻¹ * sampledMaxwellian G ρ E (p, q))
        else 0) = 0 := by
    split_ifs with hq1
    · rw [hpair hq1, sub_self]
    · ring
  have hzero_dn :
      (if hq0 : 1 ≤ q.val then
          (betaFactor G (E p))⁻¹ *
            ((alphaInterface G q.val)⁻¹ * sampledMaxwellian G ρ E (p, ⟨q.val - 1, by omega⟩))
        else 0) -
        (if 1 ≤ q.val then
          betaFactor G (E p) * (alphaInterface G q.val * sampledMaxwellian G ρ E (p, q))
        else 0) = 0 := by
    split_ifs with hq0
    · have hlt : (⟨q.val - 1, by omega⟩ : Fin G.nv).val + 1 < G.nv := by simp only; omega
      have hp' := hpair (q₀ := ⟨q.val - 1, by omega⟩) hlt
      have hsucc_eq : (q.val - 1) + 1 = q.val := Nat.sub_add_cancel hq0
      simp only [hsucc_eq] at hp'
      rw [hp', sub_self]
    · ring
  have hcomb :
      betaFactor G (E p) *
          (((if hq1 : q.val + 1 < G.nv then
              alphaInterface G (q.val + 1) * sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩)
            else 0) -
            (if 1 ≤ q.val then
              alphaInterface G q.val * sampledMaxwellian G ρ E (p, q)
            else 0)) / G.dv ^ 2) +
        (betaFactor G (E p))⁻¹ *
          (((if hq0 : 1 ≤ q.val then
              (alphaInterface G q.val)⁻¹ * sampledMaxwellian G ρ E (p, ⟨q.val - 1, by omega⟩)
            else 0) -
            (if q.val + 1 < G.nv then
              (alphaInterface G (q.val + 1))⁻¹ * sampledMaxwellian G ρ E (p, q)
            else 0)) / G.dv ^ 2) =
        (((if hq1 : q.val + 1 < G.nv then
            betaFactor G (E p) *
              (alphaInterface G (q.val + 1) * sampledMaxwellian G ρ E (p, ⟨q.val + 1, hq1⟩))
          else 0) -
          (if q.val + 1 < G.nv then
            (betaFactor G (E p))⁻¹ *
              ((alphaInterface G (q.val + 1))⁻¹ * sampledMaxwellian G ρ E (p, q))
          else 0)) +
          ((if hq0 : 1 ≤ q.val then
            (betaFactor G (E p))⁻¹ *
              ((alphaInterface G q.val)⁻¹ * sampledMaxwellian G ρ E (p, ⟨q.val - 1, by omega⟩))
          else 0) -
          (if 1 ≤ q.val then
            betaFactor G (E p) * (alphaInterface G q.val * sampledMaxwellian G ρ E (p, q))
          else 0))) / G.dv ^ 2 := by
    split_ifs <;> ring
  rw [hcomb, hzero_up, hzero_dn, add_zero, zero_div]

/-- Unconditional zero collision velocity moment:
$\langle L[\mathbf{E}] \mathbf{z} \rangle_{\Delta v} = \mathbf{0}$ for every
`z : Fin G.nx × Fin G.nv → ℝ`. -/
theorem velMoment_fpCollisionMatrix_mulVec_eq_zero (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (z : Fin G.nx × Fin G.nv → ℝ) (p : Fin G.nx) :
    velMoment G (fpCollisionMatrix G E *ᵥ z) p = 0 := by
  rw [velMoment_apply]
  have hsum :
      ∑ q : Fin G.nv, (fpCollisionMatrix G E *ᵥ z) (p, q) =
        betaFactor G (E p) * ∑ q : Fin G.nv, (velMat1 G *ᵥ fun q' ↦ z (p, q')) q +
          (betaFactor G (E p))⁻¹ * ∑ q : Fin G.nv, (velMat2 G *ᵥ fun q' ↦ z (p, q')) q := by
    simp_rw [fpCollisionMatrix_mulVec_block, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, sum_velMat1_mulVec_eq_zero, sum_velMat2_mulVec_eq_zero, mul_zero, mul_zero, add_zero,
    mul_zero]

end CollisionOperator

/-! ### 4. Cellwise Precomputable Blocks and Affine Reduced Matrix -/

section ReducedCollision

/-- Cellwise weighted velocity-slice inner product
$\langle \mathbf{u}, \mathbf{w} \rangle_p = \Delta x\,\Delta v \sum_{q} u_q w_q$ on
`u, w : Fin G.nv → ℝ` (uniform across spatial cells since $\Delta x$ is constant). -/
noncomputable def cellXVInner (G : PhaseSpaceGrid) (u w : Fin G.nv → ℝ) : ℝ :=
  (G.dx * G.dv) * ∑ q : Fin G.nv, u q * w q

/-- Function-level definitional formula for `cellXVInner`. -/
theorem cellXVInner_def (G : PhaseSpaceGrid) :
    cellXVInner G = fun u w : Fin G.nv → ℝ ↦ (G.dx * G.dv) * ∑ q : Fin G.nv, u q * w q := rfl

/-- Pointwise evaluation formula for `cellXVInner`. -/
@[simp, grind =]
theorem cellXVInner_apply (G : PhaseSpaceGrid) (u w : Fin G.nv → ℝ) :
    cellXVInner G u w = (G.dx * G.dv) * ∑ q : Fin G.nv, u q * w q := rfl

/-- Decomposition of the global weighted phase-space inner product `xvInner` into a sum over
spatial cells of `cellXVInner`. -/
theorem xvInner_eq_sum_cellXVInner (G : PhaseSpaceGrid) (z z' : Fin G.nx × Fin G.nv → ℝ) :
    xvInner G z z' =
      ∑ p : Fin G.nx, cellXVInner G (fun q ↦ z (p, q)) (fun q ↦ z' (p, q)) := by
  rw [xvInner_apply, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  rfl

/-- Precomputable cell-$p$ reduced collision block associated with `velMat1`, with $(i, j)$
entry $\langle \boldsymbol{\phi}_i, V_1 \boldsymbol{\phi}_j \rangle_p$. -/
noncomputable def cellCollisionBlock1 (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    cellXVInner G (fun q ↦ Φ (p, q) i) (velMat1 G *ᵥ fun q ↦ Φ (p, q) j)

/-- Function-level definitional formula for `cellCollisionBlock1`. -/
theorem cellCollisionBlock1_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) :
    cellCollisionBlock1 G Φ p =
      Matrix.of fun i j ↦
        cellXVInner G (fun q ↦ Φ (p, q) i) (velMat1 G *ᵥ fun q ↦ Φ (p, q) j) := rfl

/-- Entrywise evaluation formula for `cellCollisionBlock1`. -/
@[simp, grind =]
theorem cellCollisionBlock1_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) (i j : Fin r) :
    cellCollisionBlock1 G Φ p i j =
      cellXVInner G (fun q ↦ Φ (p, q) i) (velMat1 G *ᵥ fun q ↦ Φ (p, q) j) := rfl

/-- Precomputable cell-$p$ reduced collision block associated with `velMat2`, with $(i, j)$
entry $\langle \boldsymbol{\phi}_i, V_2 \boldsymbol{\phi}_j \rangle_p$. -/
noncomputable def cellCollisionBlock2 (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    cellXVInner G (fun q ↦ Φ (p, q) i) (velMat2 G *ᵥ fun q ↦ Φ (p, q) j)

/-- Function-level definitional formula for `cellCollisionBlock2`. -/
theorem cellCollisionBlock2_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) :
    cellCollisionBlock2 G Φ p =
      Matrix.of fun i j ↦
        cellXVInner G (fun q ↦ Φ (p, q) i) (velMat2 G *ᵥ fun q ↦ Φ (p, q) j) := rfl

/-- Entrywise evaluation formula for `cellCollisionBlock2`. -/
@[simp, grind =]
theorem cellCollisionBlock2_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (p : Fin G.nx) (i j : Fin r) :
    cellCollisionBlock2 G Φ p i j =
      cellXVInner G (fun q ↦ Φ (p, q) i) (velMat2 G *ᵥ fun q ↦ Φ (p, q) j) := rfl

/-- Reduced Galerkin collision matrix $L_r[\mathbf{E}] \in \mathbb{R}^{r \times r}$ with $(i, j)$
entry $\langle \boldsymbol{\phi}_i, L[\mathbf{E}] \boldsymbol{\phi}_j \rangle_{\Delta x\Delta v}$.
-/
noncomputable def reducedCollisionMatrix (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    xvInner G (fun pq ↦ Φ pq i) (fpCollisionMatrix G E *ᵥ fun pq ↦ Φ pq j)

/-- Definitional formula for `reducedCollisionMatrix`. -/
theorem reducedCollisionMatrix_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) :
    reducedCollisionMatrix G Φ E =
      Matrix.of fun i j ↦
        xvInner G (fun pq ↦ Φ pq i) (fpCollisionMatrix G E *ᵥ fun pq ↦ Φ pq j) := rfl

/-- Entrywise evaluation formula for `reducedCollisionMatrix`. -/
@[simp, grind =]
theorem reducedCollisionMatrix_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) (i j : Fin r) :
    reducedCollisionMatrix G Φ E i j =
      xvInner G (fun pq ↦ Φ pq i) (fpCollisionMatrix G E *ᵥ fun pq ↦ Φ pq j) := rfl

/-- Matrix-product form of the reduced collision matrix:
$L_r[\mathbf{E}] = \Phi^{\mathsf{T}} (\Delta x\,\Delta v\,I) L[\mathbf{E}] \Phi$. -/
theorem reducedCollisionMatrix_eq_matrix_mul (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) :
    reducedCollisionMatrix G Φ E = Φᵀ * xvWeightMatrix G * fpCollisionMatrix G E * Φ := by
  ext i j
  rw [reducedCollisionMatrix_apply, xvInner_apply, dotProduct, xvWeightMatrix_def]
  have hmat :
      Φᵀ * ((G.dx * G.dv) • (1 : Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ)) *
          fpCollisionMatrix G E * Φ =
        (G.dx * G.dv) • (Φᵀ * (fpCollisionMatrix G E * Φ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1

/-- Exact offline--online affine assembly of `reducedCollisionMatrix`:
$L_r[\mathbf{E}] = \sum_p \bigl(\beta(E_p)\,B_{1,p} + \beta(E_p)^{-1}\,B_{2,p}\bigr)$. -/
theorem reducedCollisionMatrix_eq_affine (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) :
    reducedCollisionMatrix G Φ E =
      ∑ p : Fin G.nx,
        (betaFactor G (E p) • cellCollisionBlock1 G Φ p +
          (betaFactor G (E p))⁻¹ • cellCollisionBlock2 G Φ p) := by
  ext i j
  rw [reducedCollisionMatrix_apply, xvInner_eq_sum_cellXVInner]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    cellCollisionBlock1_apply, cellCollisionBlock2_apply, cellXVInner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcell :
      ∑ q : Fin G.nv, Φ (p, q) i * (fpCollisionMatrix G E *ᵥ fun pq ↦ Φ pq j) (p, q) =
        betaFactor G (E p) *
            ∑ q : Fin G.nv, Φ (p, q) i * (velMat1 G *ᵥ fun q' ↦ Φ (p, q') j) q +
          (betaFactor G (E p))⁻¹ *
            ∑ q : Fin G.nv, Φ (p, q) i * (velMat2 G *ᵥ fun q' ↦ Φ (p, q') j) q := by
    simp only [fpCollisionMatrix_mulVec_block, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm (Φ (p, _) i) _, ← Finset.mul_sum]
  rw [hcell]
  ring

end ReducedCollision

end Papers.arxiv_2610_25569

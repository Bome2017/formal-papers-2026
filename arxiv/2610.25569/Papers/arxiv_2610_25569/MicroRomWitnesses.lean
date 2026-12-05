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

public import Papers.arxiv_2610_25569.MicroRomSolvability

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Online Micro-ROM Invertibility, Solvability, and Non-Vacuity Witnesses

Invertibility of the $1 \times 1$ implicit collision matrix on `dipoleMode`, unconditional
multi-step trajectory existence and uniqueness on `dipoleMode`, and concrete joint non-vacuity and
nontriviality witnesses on `paperTestGrid` ($N_x = N_v = 128$) for the online exact and
Chebyshev-surrogate Micro-ROM algorithms of Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model
for the High-Field Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`, Section 4.6
 and ).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Unconditional $1 \times 1$ invertibility and multi-step trajectory solvability on
  `dipoleMode`**: `isUnit_microRomImplicitMat_dipoleMode`,
  `existsUnique_discreteMicroRomTrajectory_dipoleMode`,
  `existsUnique_microRomChebyshevTrajectory_dipoleMode`.
- **Concrete one-step, multi-step trajectory, and $r = 2$ small-$\Delta t$ witnesses
  (`paperTestGrid`, $K = 22$)**:
  `paperTestGrid_dipoleMode_algorithm_witness`, `paperTestGrid_dipoleMode_trajectory_witness`,
  `paperTestGrid_twoMode_smallDt_witness`.

## Source correspondence

Concrete non-vacuity, invertibility, and trajectory-solvability companion to
`Papers.arxiv_2610_25569.MicroRomAlgorithm` and `Papers.arxiv_2610_25569.MicroRomSolvability`
covering Section 4.6.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix

/-! ### 1. Invertibility on `dipoleMode` and Concrete Witness -/

section Witnesses

private lemma sum_fin_two_terms {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ k : Fin n, k.val ≠ 0 → k.val ≠ 1 → f k = 0) :
    ∑ k : Fin n, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have h01 : k0 ≠ k1 := fun h ↦ by have hv := congrArg Fin.val h; simp [k0, k1] at hv
  have hk1_mem : k1 ∈ Finset.univ.erase k0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase (Finset.univ.erase k0) _ hk1_mem]
  have hz : ∑ k ∈ (Finset.univ.erase k0).erase k1, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact hf k (fun h ↦ hk.2 (Fin.ext h)) (fun h ↦ hk.1 (Fin.ext h))
  rw [hz, add_zero]

private lemma dipoleMode_mul_self (G : PhaseSpaceGrid) :
    (Real.sqrt (2 * G.dx * G.dv))⁻¹ * (Real.sqrt (2 * G.dx * G.dv))⁻¹ =
      (2 * G.dx * G.dv)⁻¹ := by
  rw [← sq, inv_pow, Real.sq_sqrt (by positivity [G.dx_pos, G.dv_pos])]

private lemma dipoleMode_mat_zero (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv) {p : Fin G.nx}
    (hp : p.val = 0) :
    Matrix.of (dipoleMode G) (p, ⟨0, by omega⟩) 0 = (Real.sqrt (2 * G.dx * G.dv))⁻¹ := by
  rw [Matrix.of_apply, dipoleMode_apply, ite_eq_left ⟨hp, rfl⟩]

private lemma dipoleMode_mat_one (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv) {p : Fin G.nx}
    (hp : p.val = 0) :
    Matrix.of (dipoleMode G) (p, ⟨1, by omega⟩) 0 = -(Real.sqrt (2 * G.dx * G.dv))⁻¹ := by
  rw [Matrix.of_apply, dipoleMode_apply, ite_eq_right (fun h ↦ by simp at h),
    ite_eq_left ⟨hp, rfl⟩]

private lemma dipoleMode_mat_eq_zero_of_p (G : PhaseSpaceGrid) {p : Fin G.nx} (hp : p.val ≠ 0)
    (q : Fin G.nv) : Matrix.of (dipoleMode G) (p, q) 0 = 0 := by
  rw [Matrix.of_apply, dipoleMode_apply, ite_eq_right (fun h ↦ hp h.1),
    ite_eq_right (fun h ↦ hp h.1)]

private lemma dipoleMode_mat_eq_zero_of_q (G : PhaseSpaceGrid) (p : Fin G.nx) {q : Fin G.nv}
    (hq0 : q.val ≠ 0) (hq1 : q.val ≠ 1) : Matrix.of (dipoleMode G) (p, q) 0 = 0 := by
  rw [Matrix.of_apply, dipoleMode_apply, ite_eq_right (fun h ↦ hq0 h.2),
    ite_eq_right (fun h ↦ hq1 h.2)]

private lemma cellCollisionBlock1_dipoleMode_apply (G : PhaseSpaceGrid) (hnv : 3 ≤ G.nv)
    (p : Fin G.nx) :
    cellCollisionBlock1 G (Matrix.of (dipoleMode G)) p 0 0 =
      if p.val = 0 then -(alphaInterface G 1 / G.dv ^ 2) else 0 := by
  rw [cellCollisionBlock1_apply, cellXVInner_apply]
  by_cases hp : p.val = 0
  · rw [ite_eq_left hp]
    let u : Fin G.nv → ℝ := fun q ↦ Matrix.of (dipoleMode G) (p, q) 0
    have hsum : ∑ q : Fin G.nv, u q * (velMat1 G *ᵥ u) q =
        u ⟨0, by omega⟩ * (velMat1 G *ᵥ u) ⟨0, by omega⟩ +
          u ⟨1, by omega⟩ * (velMat1 G *ᵥ u) ⟨1, by omega⟩ :=
      sum_fin_two_terms (by omega) _ fun q h0 h1 ↦ by
        rw [show u q = 0 from dipoleMode_mat_eq_zero_of_q G p h0 h1, zero_mul]
    have hu0 := dipoleMode_mat_zero G (by omega) hp
    have hu1 := dipoleMode_mat_one G (by omega) hp
    have hu2 := dipoleMode_mat_eq_zero_of_q G p (q := ⟨2, by omega⟩) (by simp) (by simp)
    have hv0 := velMat1_mulVec_zero_of_one_lt G u (q := ⟨0, by omega⟩) rfl (by omega)
    have hv1 := velMat1_mulVec_interior G u (q := ⟨1, by omega⟩) (by simp) (by simp; omega)
    dsimp only at hv1
    change (G.dx * G.dv) * ∑ q : Fin G.nv, u q * (velMat1 G *ᵥ u) q = _
    rw [hsum, hv0, hv1, show u ⟨0, by omega⟩ = _ from hu0, show u ⟨1, by omega⟩ = _ from hu1,
      show u ⟨2, by omega⟩ = 0 from hu2, show (G.dx * G.dv) * ((Real.sqrt (2 * G.dx * G.dv))⁻¹ *
        ((alphaInterface G 1 * -(Real.sqrt (2 * G.dx * G.dv))⁻¹) / G.dv ^ 2) +
        -(Real.sqrt (2 * G.dx * G.dv))⁻¹ * ((alphaInterface G 2 * 0 -
          alphaInterface G 1 * -(Real.sqrt (2 * G.dx * G.dv))⁻¹) / G.dv ^ 2)) =
      (G.dx * G.dv * ((Real.sqrt (2 * G.dx * G.dv))⁻¹ * (Real.sqrt (2 * G.dx * G.dv))⁻¹)) *
        (-(2 * alphaInterface G 1) / G.dv ^ 2) by ring, dipoleMode_mul_self]
    field_simp [G.dx_ne_zero, G.dv_ne_zero]
  · rw [ite_eq_right hp]
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [dipoleMode_mat_eq_zero_of_p G hp q, zero_mul],
      mul_zero]

private lemma cellCollisionBlock2_dipoleMode_apply (G : PhaseSpaceGrid) (hnv : 3 ≤ G.nv)
    (p : Fin G.nx) :
    cellCollisionBlock2 G (Matrix.of (dipoleMode G)) p 0 0 =
      if p.val = 0 then -((alphaInterface G 1)⁻¹ + (alphaInterface G 2)⁻¹ / 2) / G.dv ^ 2
      else 0 := by
  rw [cellCollisionBlock2_apply, cellXVInner_apply]
  by_cases hp : p.val = 0
  · rw [ite_eq_left hp]
    let u : Fin G.nv → ℝ := fun q ↦ Matrix.of (dipoleMode G) (p, q) 0
    have hsum : ∑ q : Fin G.nv, u q * (velMat2 G *ᵥ u) q =
        u ⟨0, by omega⟩ * (velMat2 G *ᵥ u) ⟨0, by omega⟩ +
          u ⟨1, by omega⟩ * (velMat2 G *ᵥ u) ⟨1, by omega⟩ :=
      sum_fin_two_terms (by omega) _ fun q h0 h1 ↦ by
        rw [show u q = 0 from dipoleMode_mat_eq_zero_of_q G p h0 h1, zero_mul]
    have hu0 := dipoleMode_mat_zero G (by omega) hp
    have hu1 := dipoleMode_mat_one G (by omega) hp
    have hv0 := velMat2_mulVec_zero_of_one_lt G u (q := ⟨0, by omega⟩) rfl (by omega)
    have hv1 := velMat2_mulVec_interior G u (q := ⟨1, by omega⟩) (by simp) (by simp; omega)
    dsimp only at hv1
    change (G.dx * G.dv) * ∑ q : Fin G.nv, u q * (velMat2 G *ᵥ u) q = _
    rw [hsum, hv0, hv1, show u ⟨0, by omega⟩ = _ from hu0, show u ⟨1, by omega⟩ = _ from hu1,
      show (G.dx * G.dv) * ((Real.sqrt (2 * G.dx * G.dv))⁻¹ * (-((alphaInterface G 1)⁻¹ *
          (Real.sqrt (2 * G.dx * G.dv))⁻¹) / G.dv ^ 2) + -(Real.sqrt (2 * G.dx * G.dv))⁻¹ *
        (((alphaInterface G 1)⁻¹ * (Real.sqrt (2 * G.dx * G.dv))⁻¹ -
          (alphaInterface G 2)⁻¹ * -(Real.sqrt (2 * G.dx * G.dv))⁻¹) / G.dv ^ 2)) =
      (G.dx * G.dv * ((Real.sqrt (2 * G.dx * G.dv))⁻¹ * (Real.sqrt (2 * G.dx * G.dv))⁻¹)) *
        (-((2 * (alphaInterface G 1)⁻¹ + (alphaInterface G 2)⁻¹) / G.dv ^ 2)) by ring,
      dipoleMode_mul_self]
    field_simp [G.dx_ne_zero, G.dv_ne_zero]
  · rw [ite_eq_right hp]
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [dipoleMode_mat_eq_zero_of_p G hp q, zero_mul],
      mul_zero]

/-- Unconditional invertibility of the reduced $1 \times 1$ implicit collision matrix
`microRomImplicitMat` for `dipoleMode` on every grid with `3 ≤ G.nv`, `0 ≤ dt`,
`0 < ε`, and every electric field `E : Fin G.nx → ℝ`. -/
theorem isUnit_microRomImplicitMat_dipoleMode (G : PhaseSpaceGrid) (hnv : 3 ≤ G.nv)
    {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε) (E : Fin G.nx → ℝ) :
    IsUnit (microRomImplicitMat G (Matrix.of (dipoleMode G)) dt ε E) := by
  let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
  have hL : reducedCollisionMatrix G Φ E 0 0 =
      betaFactor G (E p0) * (-(alphaInterface G 1 / G.dv ^ 2)) +
        (betaFactor G (E p0))⁻¹ *
          (-((alphaInterface G 1)⁻¹ + (alphaInterface G 2)⁻¹ / 2) / G.dv ^ 2) := by
    rw [reducedCollisionMatrix_eq_affine]
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (Finset.sum_eq_single p0 ?_ ?_).trans ?_
    · intro p _ hp
      have hp0 : p.val ≠ 0 := fun h ↦ hp (Fin.ext h)
      rw [cellCollisionBlock1_dipoleMode_apply G hnv p,
        cellCollisionBlock2_dipoleMode_apply G hnv p,
        ite_eq_right hp0, ite_eq_right hp0, mul_zero, mul_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ p0) hmem
    · rw [cellCollisionBlock1_dipoleMode_apply G hnv p0,
        cellCollisionBlock2_dipoleMode_apply G hnv p0, ite_eq_left rfl, ite_eq_left rfl]
  have h1 : 0 < alphaInterface G 1 / G.dv ^ 2 :=
    div_pos (alphaInterface_pos G 1) (sq_pos_of_pos G.dv_pos)
  have h2 : 0 < ((alphaInterface G 1)⁻¹ + (alphaInterface G 2)⁻¹ / 2) / G.dv ^ 2 :=
    div_pos (add_pos (inv_pos.mpr (alphaInterface_pos G 1))
      (half_pos (inv_pos.mpr (alphaInterface_pos G 2)))) (sq_pos_of_pos G.dv_pos)
  have hL_neg : reducedCollisionMatrix G Φ E 0 0 < 0 := by
    rw [hL, mul_neg, neg_div, mul_neg]
    linarith [mul_pos (betaFactor_pos G (E p0)) h1,
      mul_pos (inv_pos.mpr (betaFactor_pos G (E p0))) h2]
  have hmat_pos : 0 < microRomImplicitMat G Φ dt ε E 0 0 := by
    rw [microRomImplicitMat_apply, ite_eq_left rfl]
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdt hε.le) hL_neg.le]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [Matrix.det_fin_one]; exact hmat_pos.ne'

private lemma paperTestGrid_dx_val : paperTestGrid.dx = 1 / 128 := by
  rw [PhaseSpaceGrid.dx_def]
  change (1 - 0 : ℝ) / ((128 : ℕ) : ℝ) = 1 / 128; norm_num

private lemma paperTestGrid_dv_val : paperTestGrid.dv = 3 / 16 := by
  rw [PhaseSpaceGrid.dv_def]
  change (12 - (-12) : ℝ) / ((128 : ℕ) : ℝ) = 3 / 16; norm_num

private lemma paperTestGrid_vNode_abs_le (q : Fin paperTestGrid.nv) :
    |paperTestGrid.vNode q| ≤ 12 := by
  rw [PhaseSpaceGrid.vNode_apply, show paperTestGrid.vmin = -12 from rfl, paperTestGrid_dv_val]
  have hq : (q : ℝ) ≤ 127 := by exact_mod_cast Nat.le_pred_of_lt q.isLt
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

private lemma paperTestGrid_vPos_le (q : Fin paperTestGrid.nv) :
    vPos (paperTestGrid.vNode q) ≤ 12 := by
  rw [vPos_apply, max_le_iff]
  exact ⟨(le_abs_self _).trans (paperTestGrid_vNode_abs_le q), by norm_num⟩

private lemma paperTestGrid_vNeg_le (q : Fin paperTestGrid.nv) :
    vNeg (paperTestGrid.vNode q) ≤ 12 := by
  rw [vNeg_apply, max_le_iff]
  exact ⟨(neg_le_abs _).trans (paperTestGrid_vNode_abs_le q), by norm_num⟩

private lemma paperTestGrid_c_lt_20 :
    (Real.sqrt (2 * paperTestGrid.dx * paperTestGrid.dv))⁻¹ < 20 := by
  have hp : 2 * paperTestGrid.dx * paperTestGrid.dv = 3 / 1024 := by
    rw [paperTestGrid_dx_val, paperTestGrid_dv_val]; norm_num
  rw [hp, inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 1024), Real.sqrt_nonneg (3 / 1024 : ℝ)]

private lemma paperTestGrid_dv_div_le : paperTestGrid.dv / Real.sqrt (2 * Real.pi) ≤ 3 / 32 := by
  have h2 : 2 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.two_le_pi]
  rw [paperTestGrid_dv_val]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2).trans_eq (by norm_num)

private lemma fin_sum_const_128 {n : ℕ} (hn : n = 128) (x : ℝ) : ∑ _i : Fin n, x = 128 * x := by
  subst hn; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private lemma exp_nine_div_32_le_two : Real.exp (9 / 32 : ℝ) ≤ 2 := by
  have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, div_one, Nat.succ_eq_add_one] at hb
  norm_num at hb
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith [(abs_le.mp hb).2]
  exact (Real.exp_le_exp.mpr (by norm_num)).trans hhalf

private lemma paperTestGrid_H0Plus_lower {e : ℝ} (he : e ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 500 : ℝ) ≤ H0Plus paperTestGrid e := by
  let G := paperTestGrid; let q0 : Fin G.nv := ⟨69, by decide⟩
  have hv0 : G.vNode q0 = 33 / 32 := by
    rw [PhaseSpaceGrid.vNode_apply, show G.vmin = -12 from rfl, paperTestGrid_dv_val,
      show (q0 : ℕ) = 69 from rfl]; norm_num
  have hsq : -((G.vNode q0 - e) ^ 2) / 2 ≥ -3 := by
    rw [hv0]; obtain ⟨he1, he2⟩ := Set.mem_Icc.mp he; nlinarith [sq_nonneg (33 / 32 - e)]
  have hexp3 : (1 / 27 : ℝ) ≤ Real.exp (-3) := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 3) (by norm_num) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      one_pow, div_one, Nat.succ_eq_add_one] at hb
    norm_num at hb
    have h1 : Real.exp 1 ≤ 3 := by linarith [(abs_le.mp hb).2]
    have h3 : Real.exp 3 ≤ 27 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 3).trans_eq (by norm_num)
    rw [Real.exp_neg]; exact (inv_anti₀ (Real.exp_pos 3) h3).trans_eq' (by norm_num)
  have hsqrt3 : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hdv_div : (1 / 16 : ℝ) ≤ G.dv / Real.sqrt (2 * Real.pi) := by
    rw [paperTestGrid_dv_val]
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      hsqrt3).trans_eq' (by norm_num)
  have hvpos : vPos (G.vNode q0) = 33 / 32 := by rw [hv0, vPos_apply, max_eq_left (by norm_num)]
  have h1 : (33 / 32 : ℝ) * (1 / 27 : ℝ) ≤
      vPos (G.vNode q0) * Real.exp (-((G.vNode q0 - e) ^ 2) / 2) := by
    rw [hvpos]
    exact mul_le_mul_of_nonneg_left (hexp3.trans (Real.exp_le_exp.mpr hsq)) (by norm_num)
  have hterm : (1 / 500 : ℝ) ≤ (G.dv / Real.sqrt (2 * Real.pi)) *
      (vPos (G.vNode q0) * Real.exp (-((G.vNode q0 - e) ^ 2) / 2)) := by
    linarith [mul_le_mul hdv_div h1 (by norm_num) (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _))]
  rw [H0Plus_apply]
  refine hterm.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun q : Fin G.nv ↦ vPos (G.vNode q) * Real.exp (-((G.vNode q - e) ^ 2) / 2))
    (fun q _ ↦ mul_nonneg (vPos_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ q0))
    (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _)))

private lemma paperTestGrid_H0_le (vHalf : ℝ → ℝ) (hv_nn : ∀ v, 0 ≤ vHalf v)
    (hv_le : ∀ q : Fin paperTestGrid.nv, vHalf (paperTestGrid.vNode q) ≤ 12) (e : ℝ) :
    (paperTestGrid.dv / Real.sqrt (2 * Real.pi)) * ∑ q : Fin paperTestGrid.nv,
      vHalf (paperTestGrid.vNode q) * Real.exp (-((paperTestGrid.vNode q - e) ^ 2) / 2) ≤ 144 := by
  have hsum : ∑ q : Fin paperTestGrid.nv, vHalf (paperTestGrid.vNode q) *
      Real.exp (-((paperTestGrid.vNode q - e) ^ 2) / 2) ≤ 1536 :=
    (Finset.sum_le_sum fun q _ ↦ (mul_le_mul_of_nonneg_right (hv_le q)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (by norm_num)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (paperTestGrid.vNode q - e)])))).trans_eq
      ((fin_sum_const_128 rfl 12).trans (by norm_num))
  exact (mul_le_mul paperTestGrid_dv_div_le hsum
    (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hv_nn _) (Real.exp_pos _).le) (by norm_num)).trans_eq
    (by norm_num)

private lemma paperTestGrid_H0_approx_err_le (vHalf : ℝ → ℝ) (hv_nn : ∀ v, 0 ≤ vHalf v)
    (hv_le : ∀ q : Fin paperTestGrid.nv, vHalf (paperTestGrid.vNode q) ≤ 12) :
    4 * ((paperTestGrid.dv / Real.sqrt (2 * Real.pi)) *
        (∑ q : Fin paperTestGrid.nv, vHalf (paperTestGrid.vNode q)) *
        Real.exp (((1 - (-1 : ℝ)) * Complex.bernsteinSemiMinor 2) ^ 2 / 8)) *
        (2 : ℝ) ^ (-(22 : ℕ) : ℤ) / ((2 : ℝ) - 1) ≤ 3 / 10000 := by
  have hsemi : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
    rw [Complex.bernsteinSemiMinor_def]; norm_num
  have hsum : ∑ q : Fin paperTestGrid.nv, vHalf (paperTestGrid.vNode q) ≤ 1536 :=
    (Finset.sum_le_sum fun q _ ↦ hv_le q).trans_eq
      ((fin_sum_const_128 rfl 12).trans (by norm_num))
  have h1 : (paperTestGrid.dv / Real.sqrt (2 * Real.pi)) *
      (∑ q : Fin paperTestGrid.nv, vHalf (paperTestGrid.vNode q)) ≤ 144 :=
    (mul_le_mul paperTestGrid_dv_div_le hsum (Finset.sum_nonneg fun q _ ↦ hv_nn _)
      (by norm_num)).trans_eq (by norm_num)
  have hM := (mul_le_mul h1 exp_nine_div_32_le_two (Real.exp_pos _).le (by norm_num)).trans_eq
    (by norm_num : (144 : ℝ) * 2 = 288)
  have hpow : (2 : ℝ) ^ (-(22 : ℕ) : ℤ) = 1 / 4194304 := by norm_num
  rw [hsemi, show ((1 - (-1 : ℝ)) * (3 / 4 : ℝ)) ^ 2 / 8 = 9 / 32 by norm_num, hpow,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one]; linarith

private lemma paperTestGrid_reducedAdvection_dipoleMode :
    reducedAdvectionMatrix paperTestGrid (Matrix.of (dipoleMode paperTestGrid)) 0 0 = 1512 := by
  let G := paperTestGrid
  let col0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Matrix.of (dipoleMode G) pq 0
  have hv0 : G.vNode ⟨0, by decide⟩ = -381 / 32 := by
    rw [PhaseSpaceGrid.vNode_apply, show G.vmin = -12 from rfl, paperTestGrid_dv_val]; norm_num
  have hv1 : G.vNode ⟨1, by decide⟩ = -375 / 32 := by
    rw [PhaseSpaceGrid.vNode_apply, show G.vmin = -12 from rfl, paperTestGrid_dv_val]; norm_num
  have hc0 : col0 (0, ⟨0, by decide⟩) = (Real.sqrt (2 * G.dx * G.dv))⁻¹ :=
    dipoleMode_mat_zero G (p := 0) (by decide) rfl
  have hc1 : col0 (0, ⟨1, by decide⟩) = -(Real.sqrt (2 * G.dx * G.dv))⁻¹ :=
    dipoleMode_mat_one G (p := 0) (by decide) rfl
  have hcp0 : ∀ q : Fin G.nv, col0 (0 - 1, q) = 0 :=
    fun q ↦ dipoleMode_mat_eq_zero_of_p G (by decide) q
  have hcp1 : ∀ q : Fin G.nv, col0 (0 + 1, q) = 0 :=
    fun q ↦ dipoleMode_mat_eq_zero_of_p G (by decide) q
  rw [reducedAdvectionMatrix_apply, xvInner_apply, dotProduct, Fintype.sum_prod_type]
  have hsum_x : ∑ p : Fin G.nx, ∑ q : Fin G.nv,
      Matrix.of (dipoleMode G) (p, q) 0 * (upwindMatrix G *ᵥ col0) (p, q) =
      ∑ q : Fin G.nv, col0 (0, q) * (upwindMatrix G *ᵥ col0) (0, q) :=
    Finset.sum_eq_single 0 (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [dipoleMode_mat_eq_zero_of_p G (fun h ↦ hp (Fin.ext h)) q, zero_mul])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)
  have hsum_v : ∑ q : Fin G.nv, col0 (0, q) * (upwindMatrix G *ᵥ col0) (0, q) =
      col0 (0, ⟨0, by decide⟩) * (upwindMatrix G *ᵥ col0) (0, ⟨0, by decide⟩) +
        col0 (0, ⟨1, by decide⟩) * (upwindMatrix G *ᵥ col0) (0, ⟨1, by decide⟩) :=
    sum_fin_two_terms (by decide) _ fun q h0 h1 ↦ by
      rw [show col0 (0, q) = 0 from dipoleMode_mat_eq_zero_of_q G 0 h0 h1, zero_mul]
  have hu0 : (upwindMatrix G *ᵥ col0) (0, ⟨0, by decide⟩) =
      (381 / 32 : ℝ) * (Real.sqrt (2 * G.dx * G.dv))⁻¹ / G.dx := by
    rw [upwindMatrix_mulVec_apply, hcp0, hcp1, hc0, vPos_apply, vNeg_apply, hv0,
      max_eq_right (by norm_num), max_eq_left (by norm_num)]; ring
  have hu1 : (upwindMatrix G *ᵥ col0) (0, ⟨1, by decide⟩) =
      -(375 / 32 : ℝ) * (Real.sqrt (2 * G.dx * G.dv))⁻¹ / G.dx := by
    rw [upwindMatrix_mulVec_apply, hcp0, hcp1, hc1, vPos_apply, vNeg_apply, hv1,
      max_eq_right (by norm_num), max_eq_left (by norm_num)]; ring
  change (G.dx * G.dv) * ∑ p : Fin G.nx, ∑ q : Fin G.nv,
    Matrix.of (dipoleMode G) (p, q) 0 * (upwindMatrix G *ᵥ col0) (p, q) = 1512
  rw [hsum_x, hsum_v, hu0, hu1, hc0, hc1, show (G.dx * G.dv) * ((Real.sqrt (2 * G.dx * G.dv))⁻¹ *
      ((381 / 32 : ℝ) * (Real.sqrt (2 * G.dx * G.dv))⁻¹ / G.dx) + -(Real.sqrt (2 * G.dx * G.dv))⁻¹ *
      (-(375 / 32 : ℝ) * (Real.sqrt (2 * G.dx * G.dv))⁻¹ / G.dx)) =
    (G.dx * G.dv * ((Real.sqrt (2 * G.dx * G.dv))⁻¹ * (Real.sqrt (2 * G.dx * G.dv))⁻¹)) *
      ((756 / 32 : ℝ) / G.dx) by ring, dipoleMode_mul_self]
  field_simp [G.dx_ne_zero, G.dv_ne_zero]; rw [paperTestGrid_dx_val]; norm_num

private lemma paperTestGrid_velMomentMat_dipoleMode_one :
    velMomentMat paperTestGrid (upwindMatrix paperTestGrid * Matrix.of (dipoleMode paperTestGrid))
      ⟨1, by decide⟩ 0 = 0 := by
  let G := paperTestGrid; let p1 : Fin G.nx := ⟨1, by decide⟩
  let col0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Matrix.of (dipoleMode G) pq 0
  have hp1_pred : p1 - 1 = 0 := by decide
  rw [velMomentMat_upwindMatrix_apply, velMoment_apply]
  have hzero : ∀ q : Fin G.nv, (upwindMatrix G *ᵥ col0) (p1, q) = 0 := fun q ↦ by
    rw [upwindMatrix_mulVec_apply,
      show col0 (p1, q) = 0 from dipoleMode_mat_eq_zero_of_p G (by decide) q,
      show col0 (p1 + 1, q) = 0 from dipoleMode_mat_eq_zero_of_p G (by decide) q, hp1_pred]
    by_cases hq0 : q.val = 0
    · have hv : G.vNode q < 0 := by
        rw [PhaseSpaceGrid.vNode_apply, show G.vmin = -12 from rfl, paperTestGrid_dv_val, hq0]
        norm_num
      rw [vPos_apply, max_eq_right hv.le]; ring
    · by_cases hq1 : q.val = 1
      · have hv : G.vNode q < 0 := by
          rw [PhaseSpaceGrid.vNode_apply, show G.vmin = -12 from rfl, paperTestGrid_dv_val, hq1]
          norm_num
        rw [vPos_apply, max_eq_right hv.le]; ring
      · rw [show col0 (0, q) = 0 from dipoleMode_mat_eq_zero_of_q G 0 hq0 hq1]; ring
  change G.dv * ∑ q : Fin G.nv, (upwindMatrix G *ᵥ col0) (p1, q) = 0
  rw [Finset.sum_eq_zero fun q _ ↦ hzero q, mul_zero]

private lemma paperTestGrid_dipoleMode_col_sum_abs_le (p : Fin paperTestGrid.nx) :
    ∑ q : Fin paperTestGrid.nv, |Matrix.of (dipoleMode paperTestGrid) (p, q) 0| ≤ 40 := by
  by_cases hp : p.val = 0
  · rw [sum_fin_two_terms (by decide) _ fun q h0 h1 ↦ by
      rw [dipoleMode_mat_eq_zero_of_q paperTestGrid p h0 h1, abs_zero]]
    have hpos : 0 < (Real.sqrt (2 * paperTestGrid.dx * paperTestGrid.dv))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [paperTestGrid.dx_pos, paperTestGrid.dv_pos]))
    have ha : |Matrix.of (dipoleMode paperTestGrid) (p, ⟨0, by decide⟩) 0| < 20 := by
      rw [dipoleMode_mat_zero paperTestGrid (by decide) hp, abs_of_pos hpos]
      exact paperTestGrid_c_lt_20
    have hb : |Matrix.of (dipoleMode paperTestGrid) (p, ⟨1, by decide⟩) 0| < 20 := by
      rw [dipoleMode_mat_one paperTestGrid (by decide) hp, abs_neg, abs_of_pos hpos]
      exact paperTestGrid_c_lt_20
    linarith
  · exact (Finset.sum_eq_zero fun q _ ↦ by
      rw [dipoleMode_mat_eq_zero_of_p paperTestGrid hp q, abs_zero]).le.trans (by norm_num)

private lemma paperTestGrid_upwind_col_sum_abs_le (p : Fin paperTestGrid.nx) :
    ∑ q : Fin paperTestGrid.nv,
      |(upwindMatrix paperTestGrid *ᵥ fun pq ↦ Matrix.of (dipoleMode paperTestGrid) pq 0)
        (p, q)| ≤ 245760 := by
  let G := paperTestGrid
  let col0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Matrix.of (dipoleMode G) pq 0
  have hpt : ∀ q : Fin G.nv, |(upwindMatrix G *ᵥ col0) (p, q)| ≤
      (12 * (|col0 (p, q)| + |col0 (p - 1, q)| + |col0 (p + 1, q)| + |col0 (p, q)|)) / G.dx :=
    fun q ↦ by
      rw [upwindMatrix_mulVec_apply, abs_div, abs_of_pos G.dx_pos]
      refine div_le_div_of_nonneg_right ?_ G.dx_pos.le
      have h1 : |vPos (G.vNode q) * (col0 (p, q) - col0 (p - 1, q))| ≤
          12 * (|col0 (p, q)| + |col0 (p - 1, q)|) := by
        rw [abs_mul, abs_of_nonneg (vPos_nonneg _)]
        exact mul_le_mul (paperTestGrid_vPos_le q) (abs_sub _ _) (abs_nonneg _) (by norm_num)
      have h2 : |vNeg (G.vNode q) * (col0 (p + 1, q) - col0 (p, q))| ≤
          12 * (|col0 (p + 1, q)| + |col0 (p, q)|) := by
        rw [abs_mul, abs_of_nonneg (vNeg_nonneg _)]
        exact mul_le_mul (paperTestGrid_vNeg_le q) (abs_sub _ _) (abs_nonneg _) (by norm_num)
      exact (abs_sub _ _).trans (by linarith)
  calc ∑ q : Fin G.nv, |(upwindMatrix G *ᵥ col0) (p, q)|
      ≤ ∑ q : Fin G.nv, (12 * (|col0 (p, q)| + |col0 (p - 1, q)| +
          |col0 (p + 1, q)| + |col0 (p, q)|)) / G.dx := Finset.sum_le_sum fun q _ ↦ hpt q
    _ = 12 * (∑ q : Fin G.nv, |col0 (p, q)| + ∑ q : Fin G.nv, |col0 (p - 1, q)| +
          ∑ q : Fin G.nv, |col0 (p + 1, q)| + ∑ q : Fin G.nv, |col0 (p, q)|) / G.dx := by
        rw [← Finset.sum_div]; simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 12 * (40 + 40 + 40 + 40) / G.dx :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith [paperTestGrid_dipoleMode_col_sum_abs_le p,
            paperTestGrid_dipoleMode_col_sum_abs_le (p - 1),
            paperTestGrid_dipoleMode_col_sum_abs_le (p + 1)]) (by norm_num)) G.dx_pos.le
    _ = 245760 := by rw [paperTestGrid_dx_val]; norm_num

private lemma paperTestGrid_dipoleMode_H2_bounds (p : Fin paperTestGrid.nx) {e : ℝ}
    (he_mem : e ∈ Set.Icc (-1 : ℝ) 1) :
    let Φ := Matrix.of (dipoleMode paperTestGrid); let he : (-1 : ℝ) < 1 := by norm_num
    |H2Grid paperTestGrid Φ 0 p e| ≤ 4 ∧ |dEH2Grid paperTestGrid Φ 0 p e| ≤ 4 ∧
      |(H2GridApprox paperTestGrid Φ 0 p (-1) 1 he 22).eval e| ≤ 5 ∧
      |(dEH2GridApprox paperTestGrid Φ 0 p (-1) 1 he 22).eval e| ≤ 5 ∧
      (p.val ≠ 0 → H2Grid paperTestGrid Φ 0 p e = 0 ∧ dEH2Grid paperTestGrid Φ 0 p e = 0 ∧
        (H2GridApprox paperTestGrid Φ 0 p (-1) 1 he 22).eval e = 0 ∧
        (dEH2GridApprox paperTestGrid Φ 0 p (-1) 1 he 22).eval e = 0) := by
  let G := paperTestGrid; let Φ := Matrix.of (dipoleMode G); let he : (-1 : ℝ) < 1 := by norm_num
  have h0 : (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, |Φ (p, q) 0|) ≤ 4 :=
    (mul_le_mul paperTestGrid_dv_div_le (paperTestGrid_dipoleMode_col_sum_abs_le p)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hH2 := (abs_H2Grid_le G Φ 0 p e).trans h0
  have hdEH2 := (abs_dEH2Grid_le G Φ 0 p e).trans h0
  have hsemi : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
    rw [Complex.bernsteinSemiMinor_def]; norm_num
  have hpow : (2 : ℝ) ^ (-(22 : ℕ) : ℤ) = 1 / 4194304 := by norm_num
  have hH2A_err : |(H2GridApprox G Φ 0 p (-1) 1 he 22).eval e - H2Grid G Φ 0 p e| ≤ 1 := by
    have h := abs_eval_H2GridApprox_sub_le G Φ 0 p he (by norm_num : (1 : ℝ) < 2) 22 he_mem
    dsimp only at h
    rw [hsemi, show ((1 - (-1 : ℝ)) * (3 / 4 : ℝ)) ^ 2 / 8 = 9 / 32 by norm_num, hpow,
      show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
    linarith [(mul_le_mul h0 exp_nine_div_32_le_two (Real.exp_pos _).le (by norm_num)).trans_eq
      (by norm_num : (4 : ℝ) * 2 = 8)]
  have hdEH2A_err : |(dEH2GridApprox G Φ 0 p (-1) 1 he 22).eval e - dEH2Grid G Φ 0 p e| ≤ 1 := by
    have h := abs_eval_dEH2GridApprox_sub_le G Φ 0 p he (by norm_num : (1 : ℝ) < 2) 22 he_mem
    dsimp only at h
    rw [hsemi, show (1 : ℝ) + ((1 - (-1 : ℝ)) / 2) * (3 / 4) = 7 / 4 by norm_num,
      show (((1 - (-1 : ℝ)) / 2 * (3 / 4 : ℝ)) ^ 2 / 2) = 9 / 32 by norm_num, hpow,
      show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
    have hM : (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, |Φ (p, q) 0|) *
        (7 / 4) * Real.exp (9 / 32 : ℝ) ≤ 14 :=
      (mul_le_mul (by linarith : (G.dv / Real.sqrt (2 * Real.pi)) *
          (∑ q : Fin G.nv, |Φ (p, q) 0|) * (7 / 4) ≤ 7)
        exp_nine_div_32_le_two (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
    linarith
  have hH2A : |(H2GridApprox G Φ 0 p (-1) 1 he 22).eval e| ≤ 5 := by
    linarith [abs_sub_abs_le_abs_sub
      ((H2GridApprox G Φ 0 p (-1) 1 he 22).eval e) (H2Grid G Φ 0 p e)]
  have hdEH2A : |(dEH2GridApprox G Φ 0 p (-1) 1 he 22).eval e| ≤ 5 := by
    linarith [abs_sub_abs_le_abs_sub
      ((dEH2GridApprox G Φ 0 p (-1) 1 he 22).eval e) (dEH2Grid G Φ 0 p e)]
  refine ⟨hH2, hdEH2, hH2A, hdEH2A, fun hp ↦ ?_⟩
  have hz_sum : ∑ q : Fin G.nv, |Φ (p, q) 0| = 0 := Finset.sum_eq_zero fun q _ ↦ by
    change |Matrix.of (dipoleMode G) (p, q) 0| = 0
    rw [dipoleMode_mat_eq_zero_of_p G hp q, abs_zero]
  have hz_H2 : H2Grid G Φ 0 p e = 0 := abs_eq_zero.mp <| le_antisymm
    ((abs_H2Grid_le G Φ 0 p e).trans_eq (by rw [hz_sum, mul_zero])) (abs_nonneg _)
  have hz_dEH2 : dEH2Grid G Φ 0 p e = 0 := abs_eq_zero.mp <| le_antisymm
    ((abs_dEH2Grid_le G Φ 0 p e).trans_eq (by rw [hz_sum, mul_zero])) (abs_nonneg _)
  have h1 := abs_eval_H2GridApprox_sub_le G Φ 0 p he (by norm_num : (1 : ℝ) < 2) 22 he_mem
  have h2 := abs_eval_dEH2GridApprox_sub_le G Φ 0 p he (by norm_num : (1 : ℝ) < 2) 22 he_mem
  dsimp only at h1 h2
  rw [hz_sum, mul_zero, zero_mul, mul_zero, zero_mul, zero_div, hz_H2, sub_zero] at h1
  rw [hz_sum, mul_zero, zero_mul, zero_mul, mul_zero, zero_mul, zero_div, hz_dEH2, sub_zero] at h2
  exact ⟨hz_H2, hz_dEH2, abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))⟩

private lemma paperTestGrid_sum_p0_bound (u h2 dEh2 ρ : Fin paperTestGrid.nx → ℝ)
    {Cu Ch Cρ : ℝ} (hCu : 0 ≤ Cu) (hCρ : 0 ≤ Cρ)
    (hu : ∀ p : Fin paperTestGrid.nx, |u p| ≤ Cu)
    (hρ : ∀ p : Fin paperTestGrid.nx, |ρ p| ≤ Cρ)
    (hh2 : |h2 ⟨0, paperTestGrid.hnx_pos⟩| ≤ Ch)
    (hdEh2 : |dEh2 ⟨0, paperTestGrid.hnx_pos⟩| ≤ Ch)
    (hzero : ∀ p : Fin paperTestGrid.nx, p.val ≠ 0 → h2 p = 0 ∧ dEh2 p = 0) :
    |paperTestGrid.dx * ∑ p : Fin paperTestGrid.nx,
        (u p * h2 p + ρ p * discretePoisson paperTestGrid u p * dEh2 p)| ≤
      (Cu * Ch + Cρ * (32 * Cu) * Ch) / 128 := by
  let p0 : Fin paperTestGrid.nx := ⟨0, paperTestGrid.hnx_pos⟩
  have hsum_eq : ∑ p : Fin paperTestGrid.nx,
      (u p * h2 p + ρ p * discretePoisson paperTestGrid u p * dEh2 p) =
      u p0 * h2 p0 + ρ p0 * discretePoisson paperTestGrid u p0 * dEh2 p0 :=
    Finset.sum_eq_single p0 (fun p _ hp ↦ by
      obtain ⟨hz1, hz2⟩ := hzero p (fun h ↦ hp (Fin.ext h))
      rw [hz1, hz2, mul_zero, mul_zero, add_zero]) (fun hm ↦ absurd (Finset.mem_univ p0) hm)
  have hpi_inv : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi]
  have hs := (Finset.sum_le_sum fun p' _ ↦ hu p').trans_eq (fin_sum_const_128 rfl Cu)
  have h1 := (abs_discretePoisson_le paperTestGrid u p0).trans (mul_le_mul_of_nonneg_left hs
    (div_nonneg (sub_pos.mpr paperTestGrid.hxmin_lt).le (by positivity)))
  rw [show paperTestGrid.xmax = 1 from rfl, show paperTestGrid.xmin = 0 from rfl, sub_zero] at h1
  have hP_le : |discretePoisson paperTestGrid u p0| ≤ 32 * Cu := by
    have h2 := mul_le_mul_of_nonneg_right hpi_inv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hCu)
    linarith
  have ht1 : |u p0 * h2 p0| ≤ Cu * Ch := by
    rw [abs_mul]; exact mul_le_mul (hu p0) hh2 (abs_nonneg _) hCu
  have ht2 : |ρ p0 * discretePoisson paperTestGrid u p0 * dEh2 p0| ≤ Cρ * (32 * Cu) * Ch := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hρ p0) hP_le (abs_nonneg _) hCρ) hdEh2 (abs_nonneg _)
      (mul_nonneg hCρ (mul_nonneg (by norm_num) hCu))
  rw [hsum_eq, abs_mul, abs_of_pos paperTestGrid.dx_pos, paperTestGrid_dx_val]
  linarith [(abs_add_le _ _).trans (add_le_add ht1 ht2)]

/-- Concrete non-vacuity and nontriviality witness for the online Micro-ROM algorithms on
`paperTestGrid` ($N_x = N_v = 128$) and `dipoleMode` with $\Delta t = 10^{-6}$,
$\varepsilon = 10^{-2}$, and degree $K = 22$ Chebyshev field-map surrogates on $[-1, 1]$:
verifies discrete orthonormality, positive charge-neutral density with bounded field
$E_p^{\mathrm{curr}} \in [-1, 1]$, invertibility of `microRomImplicitMat`, existence of both
`IsMicroRomOnlineExactStep` (equivalently `IsDiscreteMicroRomStep`) and
`IsMicroRomChebyshevStep`, exact discrete mass conservation for both steps, nonzero
$\mathbf{a}^{\mathrm{next}}$, and nontrivial density updates $\boldsymbol{\rho}^{\mathrm{next}}
\neq \boldsymbol{\rho}^{\mathrm{curr}}$. -/
theorem paperTestGrid_dipoleMode_algorithm_witness :
    let G := paperTestGrid
    let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
    let dt : ℝ := (10 : ℝ)⁻¹ ^ 6; let ε : ℝ := (10 : ℝ)⁻¹ ^ 2
    let he : (-1 : ℝ) < 1 := by norm_num
    let K : ℕ := 22
    let ρCurr : Fin G.nx → ℝ :=
      fun p ↦ if p.val = 0 then 2 else if p.val = 1 then (10 : ℝ) ^ (-6 : ℤ) else 1
    let η : Fin G.nx → ℝ := fun _ ↦ 1 + (10 : ℝ) ^ (-6 : ℤ) / 128
    let ECurr : Fin G.nx → ℝ := discretePoisson G (ρCurr - η)
    ∃ (ρNextExact ENextExact ρNextCheb ENextCheb : Fin G.nx → ℝ)
      (aCurr aNextExact aNextCheb : Fin 1 → ℝ),
      IsDiscreteOrthonormal G Φ ∧ (∀ p : Fin G.nx, 0 < ρCurr p) ∧
      ∑ p : Fin G.nx, (ρCurr p - η p) = 0 ∧ (∀ p : Fin G.nx, ECurr p ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsUnit (microRomImplicitMat G Φ dt ε ECurr) ∧
      IsMicroRomOnlineExactStep G Φ dt ε η ρCurr ECurr ρNextExact ENextExact aCurr aNextExact ∧
      IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNextExact ENextExact aCurr aNextExact ∧
      IsMicroRomChebyshevStep G Φ (-1) 1 he K dt ε η
        ρCurr ECurr ρNextCheb ENextCheb aCurr aNextCheb ∧
      G.dx * ∑ p : Fin G.nx, ρNextExact p = G.dx * ∑ p : Fin G.nx, ρCurr p ∧
      G.dx * ∑ p : Fin G.nx, ρNextCheb p = G.dx * ∑ p : Fin G.nx, ρCurr p ∧
      aNextExact ≠ 0 ∧ aNextCheb ≠ 0 ∧ ρNextExact ≠ ρCurr ∧ ρNextCheb ≠ ρCurr := by
  intro G Φ dt ε he K ρCurr η ECurr
  let j1 := J1hGrid G Φ ρCurr ECurr 0; let j2 := J2hGrid G Φ ρCurr ECurr 0
  let j1A := J1hGridApprox G Φ (-1) 1 he K ρCurr ECurr 0
  let j2A := J2hGridApprox G Φ (-1) 1 he K ρCurr ECurr 0
  let A : ℝ := 1 + |j1| + |j2| + |j1A| + |j2A|
  let aCurr : Fin 1 → ℝ := fun _ ↦ A
  let M : Matrix (Fin 1) (Fin 1) ℝ := microRomImplicitMat G Φ dt ε ECurr
  let rhsEx := microRomRhs G Φ dt ε ρCurr ECurr aCurr
  let rhsCh := microRomChebyshevRhs G Φ (-1) 1 he K dt ε ρCurr ECurr aCurr
  let aNextExact := M⁻¹ *ᵥ rhsEx; let aNextCheb := M⁻¹ *ᵥ rhsCh
  let ρNextExact : Fin G.nx → ℝ := fun p ↦ ρCurr p - dt * (velMoment G
    (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
    ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNextExact) p)
  let ρNextCheb : Fin G.nx → ℝ := fun p ↦ ρCurr p - dt *
    (macroFluxDivApprox G (-1) 1 he K ρCurr ECurr p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNextCheb) p)
  let ENextExact := discretePoisson G (ρNextExact - η)
  let ENextCheb := discretePoisson G (ρNextCheb - η)
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hε_pos : 0 < ε := by norm_num [ε]
  have hρ_pos : ∀ p : Fin G.nx, 0 < ρCurr p := fun p ↦ by dsimp only [ρCurr]; split_ifs <;> norm_num
  have hρ_le : ∀ p : Fin G.nx, |ρCurr p| ≤ 2 := fun p ↦ by
    dsimp only [ρCurr]; split_ifs <;> norm_num
  have horth : IsDiscreteOrthonormal G Φ := by
    rw [isDiscreteOrthonormal_iff_xvInner]
    intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ite_eq_left rfl]
    have hn := dipoleMode_normSq G (by decide); rw [xvNormSq_def] at hn; exact hn
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩; let p1 : Fin G.nx := ⟨1, by decide⟩
  have hsplit : ∀ p : Fin G.nx, ρCurr p - η p = (ρCurr p - 1) - (10 : ℝ) ^ (-6 : ℤ) / 128 :=
    fun p ↦ by dsimp [η]; ring
  have hsum_eps : ∑ _p : Fin G.nx, ((10 : ℝ) ^ (-6 : ℤ) / 128) = (10 : ℝ) ^ (-6 : ℤ) :=
    (fin_sum_const_128 rfl ((10 : ℝ) ^ (-6 : ℤ) / 128)).trans (by norm_num)
  have hneut : ∑ p : Fin G.nx, (ρCurr p - η p) = 0 := by
    have hsum1 : ∑ p : Fin G.nx, (ρCurr p - 1) = (10 : ℝ) ^ (-6 : ℤ) := by
      rw [sum_fin_two_terms (by decide) _ fun p h0 h1 ↦ by
        dsimp only [ρCurr]; rw [ite_eq_right h0, ite_eq_right h1, sub_self]]
      have h0 : ρCurr p0 - 1 = 1 := by dsimp only [ρCurr]; rw [ite_eq_left rfl]; norm_num
      have h1 : ρCurr p1 - 1 = (10 : ℝ) ^ (-6 : ℤ) - 1 := by
        dsimp only [ρCurr]; rw [ite_eq_right (by decide), ite_eq_left rfl]
      change (ρCurr p0 - 1) + (ρCurr p1 - 1) = _; rw [h0, h1]; ring
    rw [funext hsplit, Finset.sum_sub_distrib, hsum1, hsum_eps, sub_self]
  have hE_mem : ∀ p : Fin G.nx, ECurr p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦ by
    have hsum1 : ∑ p' : Fin G.nx, |ρCurr p' - 1| ≤ 2 := by
      rw [sum_fin_two_terms (by decide) _ fun p' h0 h1 ↦ by
        dsimp only [ρCurr]; rw [ite_eq_right h0, ite_eq_right h1, sub_self, abs_zero]]
      have h0 : |ρCurr p0 - 1| = 1 := by dsimp only [ρCurr]; rw [ite_eq_left rfl]; norm_num
      have h1 : |ρCurr p1 - 1| ≤ 1 := by
        dsimp only [ρCurr]; rw [ite_eq_right (by decide), ite_eq_left rfl, abs_le]
        constructor <;> norm_num
      change |ρCurr p0 - 1| + |ρCurr p1 - 1| ≤ 2; linarith
    have hsum_bd : ∑ p' : Fin G.nx, |(ρCurr - η) p'| ≤ 4 := by
      have hpt : ∀ p' : Fin G.nx, |(ρCurr - η) p'| ≤ |ρCurr p' - 1| + (10 : ℝ) ^ (-6 : ℤ) / 128 :=
        fun p' ↦ by rw [Pi.sub_apply, hsplit]; exact (abs_sub _ _).trans_eq (by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ) / 128)])
      calc ∑ p' : Fin G.nx, |(ρCurr - η) p'|
          ≤ ∑ p' : Fin G.nx, (|ρCurr p' - 1| + (10 : ℝ) ^ (-6 : ℤ) / 128) :=
              Finset.sum_le_sum fun p' _ ↦ hpt p'
        _ = ∑ p' : Fin G.nx, |ρCurr p' - 1| + ∑ _p' : Fin G.nx, ((10 : ℝ) ^ (-6 : ℤ) / 128) :=
              Finset.sum_add_distrib
        _ ≤ 4 := by linarith
    have hle := (abs_discretePoisson_le G (ρCurr - η) p).trans (mul_le_mul_of_nonneg_left hsum_bd
      (div_nonneg (sub_pos.mpr G.hxmin_lt).le (by positivity)))
    rw [show G.xmax = 1 from rfl, show G.xmin = 0 from rfl] at hle
    have hbd : ((1 - 0) / (2 * Real.pi)) * 4 ≤ 1 := by
      rw [sub_zero, one_div, mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]
      linarith [Real.two_le_pi]
    exact Set.mem_Icc.mpr (abs_le.mp (hle.trans hbd))
  have hunit := isUnit_microRomImplicitMat_dipoleMode G (by decide) hdt_pos.le hε_pos ECurr
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hlin_exact : M *ᵥ aNextExact = rhsEx := by
    dsimp only [aNextExact]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hlin_cheb : M *ᵥ aNextCheb = rhsCh := by
    dsimp only [aNextCheb]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hstep_disc : IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNextExact ENextExact
      aCurr aNextExact := by
    rw [isDiscreteMicroRomStep_iff, isDiscreteMicroRomMicroEq_iff_linear_system G Φ hdt_pos.ne',
      isDiscreteMicroRomMacroEq_iff]
    exact ⟨hlin_exact, fun p ↦ by dsimp only [ρNextExact]; field_simp [hdt_pos.ne']; ring, rfl⟩
  have hstep_exact := (isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr
    ρNextExact ENextExact aCurr aNextExact).mpr hstep_disc
  have hstep_cheb : IsMicroRomChebyshevStep G Φ (-1) 1 he K dt ε η ρCurr ECurr ρNextCheb
      ENextCheb aCurr aNextCheb := by
    rw [isMicroRomChebyshevStep_iff,
      isMicroRomChebyshevMicroEq_iff_linear_system G Φ (-1) 1 he K hdt_pos.ne',
      isMicroRomChebyshevMacroEq_iff]
    exact ⟨hlin_cheb, fun p ↦ by dsimp only [ρNextCheb]; field_simp [hdt_pos.ne']; ring, rfl⟩
  have hcons_exact := microRomMacroEq_mass_conservation hstep_disc.2.1 hdt_pos.ne'
  have hcons_cheb := microRomChebyshevMacroEq_mass_conservation hstep_cheb.2.1 hdt_pos.ne'
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ aCurr
  have hvelMom_le : ∀ p : Fin G.nx, |velMomentMat G (upwindMatrix G * Φ) p 0| ≤ 46080 := fun p ↦ by
    rw [velMomentMat_upwindMatrix_apply, velMoment_apply, abs_mul, abs_of_pos G.dv_pos,
      paperTestGrid_dv_val]
    linarith [(Finset.abs_sum_le_sum_abs _ _).trans (paperTestGrid_upwind_col_sum_abs_le p)]
  have hdFluxG_le : ∀ p : Fin G.nx, |dFluxG p| ≤ 46080 * A := fun p ↦ by
    dsimp only [dFluxG]; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, abs_mul,
      show |aCurr 0| = A from abs_of_pos hA_pos]
    exact mul_le_mul_of_nonneg_right (hvelMom_le p) hA_pos.le
  obtain ⟨hH2, hdEH2, hH2A, hdEH2A, _⟩ := paperTestGrid_dipoleMode_H2_bounds p0 (hE_mem p0)
  have hJ3_le : |J3hGrid G Φ ρCurr ECurr aCurr 0| ≤ 100000 * A := by
    rw [J3hGrid_eq_sum_H2Grid]
    have hb := paperTestGrid_sum_p0_bound dFluxG (fun p ↦ H2Grid G Φ 0 p (ECurr p))
      (fun p ↦ dEH2Grid G Φ 0 p (ECurr p)) ρCurr (by positivity) (by norm_num) hdFluxG_le hρ_le
      hH2 hdEH2 fun p hp ↦ let ⟨hz1, hz2, _⟩ := (paperTestGrid_dipoleMode_H2_bounds p
        (hE_mem p)).2.2.2.2 hp; ⟨hz1, hz2⟩
    linarith
  have hJ3A_le : |J3hGridApprox G Φ (-1) 1 he K ρCurr ECurr aCurr 0| ≤ 120000 * A := by
    rw [J3hGridApprox_apply]
    have hb := paperTestGrid_sum_p0_bound dFluxG
      (fun p ↦ (H2GridApprox G Φ 0 p (-1) 1 he K).eval (ECurr p))
      (fun p ↦ (dEH2GridApprox G Φ 0 p (-1) 1 he K).eval (ECurr p)) ρCurr (by positivity)
      (by norm_num) hdFluxG_le hρ_le hH2A hdEH2A fun p hp ↦
        (paperTestGrid_dipoleMode_H2_bounds p (hE_mem p)).2.2.2.2 hp |>.2.2
    linarith
  have hAdv : (reducedAdvectionMatrix G Φ *ᵥ aCurr) 0 = 1512 * A := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, paperTestGrid_reducedAdvection_dipoleMode]
  have hdtv : dt = 1 / 1000000 := by norm_num [dt]
  have hdtev : dt / ε = 1 / 10000 := by norm_num [dt, ε]
  have hrhsEx_pos : 0 < rhsEx 0 := by
    dsimp only [rhsEx]; rw [microRomRhs_apply, hAdv, hdtev, hdtv]
    have hJ3b := abs_le.mp hJ3_le
    change 0 < A - 1 / 1000000 * (1512 * A) - 1 / 10000 * (j1 - j2) +
      1 / 1000000 * J3hGrid G Φ ρCurr ECurr aCurr 0
    linarith [show A = 1 + |j1| + |j2| + |j1A| + |j2A| from rfl, neg_abs_le j1, le_abs_self j1,
      neg_abs_le j2, le_abs_self j2, abs_nonneg j1A, abs_nonneg j2A]
  have hrhsCh_pos : 0 < rhsCh 0 := by
    dsimp only [rhsCh]; rw [microRomChebyshevRhs_apply, hAdv, hdtev, hdtv]
    have hJ3b := abs_le.mp hJ3A_le
    change 0 < A - 1 / 1000000 * (1512 * A) - 1 / 10000 * (j1A - j2A) +
      1 / 1000000 * J3hGridApprox G Φ (-1) 1 he K ρCurr ECurr aCurr 0
    linarith [show A = 1 + |j1| + |j2| + |j1A| + |j2A| from rfl, abs_nonneg j1, abs_nonneg j2,
      neg_abs_le j1A, le_abs_self j1A, neg_abs_le j2A, le_abs_self j2A]
  have haNextEx_ne : aNextExact ≠ 0 := fun h0 ↦ by
    have hrow := congrFun hlin_exact 0; rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hrow; linarith
  have haNextCh_ne : aNextCheb ≠ 0 := fun h0 ↦ by
    have hrow := congrFun hlin_cheb 0; rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hrow; linarith
  have hH0p_err : ∀ e ∈ Set.Icc (-1 : ℝ) 1,
      |(H0PlusApprox G (-1) 1 he K).eval e - H0Plus G e| ≤ 3 / 10000 := fun _ he_mem ↦
    (abs_eval_H0PlusApprox_sub_le G he (by norm_num : (1 : ℝ) < 2) K he_mem).trans
      (paperTestGrid_H0_approx_err_le vPos vPos_nonneg paperTestGrid_vPos_le)
  have hH0m_err : ∀ e ∈ Set.Icc (-1 : ℝ) 1,
      |(H0MinusApprox G (-1) 1 he K).eval e - H0Minus G e| ≤ 3 / 10000 := fun _ he_mem ↦
    (abs_eval_H0MinusApprox_sub_le G he (by norm_num : (1 : ℝ) < 2) K he_mem).trans
      (paperTestGrid_H0_approx_err_le vNeg vNeg_nonneg paperTestGrid_vNeg_le)
  have hH0p_le : ∀ e : ℝ, H0Plus G e ≤ 144 := fun e ↦ by
    rw [H0Plus_apply]; exact paperTestGrid_H0_le vPos vPos_nonneg paperTestGrid_vPos_le e
  have hH0m_le : ∀ e : ℝ, H0Minus G e ≤ 144 := fun e ↦ by
    rw [H0Minus_apply]; exact paperTestGrid_H0_le vNeg vNeg_nonneg paperTestGrid_vNeg_le e
  have hρ1 : ρCurr p1 = (10 : ℝ) ^ (-6 : ℤ) := by dsimp only [ρCurr]; simp [p1]
  have hρp0 : ρCurr p0 = 2 := by dsimp only [ρCurr]; simp [p0]
  have hρ2 : ρCurr ⟨2, by decide⟩ = 1 := by dsimp only [ρCurr]; simp
  have hρEx_ne : ρNextExact ≠ ρCurr := fun h0 ↦ by
    have h1 := congrFun h0 p1; dsimp only [ρNextExact] at h1
    have hmom0 : (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNextExact) p1 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, paperTestGrid_velMomentMat_dipoleMode_one,
        zero_mul]
    rw [hmom0, mul_zero, add_zero] at h1
    have hd_neg : velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p1 < 0 := by
      rw [velMoment_upwindMatrix_sampledMaxwellian_eq, show p1 - 1 = p0 from by decide,
        show p1 + 1 = ⟨2, by decide⟩ from by decide, hρ1, hρp0, hρ2, paperTestGrid_dx_val]
      linarith [paperTestGrid_H0Plus_lower (hE_mem p0), H0Minus_nonneg G (ECurr ⟨2, by decide⟩),
        hH0p_le (ECurr p1), hH0m_le (ECurr p1)]
    linarith [mul_neg_of_pos_of_neg hdt_pos hd_neg]
  have hρCh_ne : ρNextCheb ≠ ρCurr := fun h0 ↦ by
    have h1 := congrFun h0 p1; dsimp only [ρNextCheb] at h1
    have hmom0 : (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNextCheb) p1 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, paperTestGrid_velMomentMat_dipoleMode_one,
        zero_mul]
    rw [hmom0, mul_zero, add_zero] at h1
    have hd_neg : macroFluxDivApprox G (-1) 1 he K ρCurr ECurr p1 < 0 := by
      rw [macroFluxDivApprox_eq, show p1 - 1 = p0 from by decide,
        show p1 + 1 = ⟨2, by decide⟩ from by decide, hρ1, hρp0, hρ2, paperTestGrid_dx_val]
      have hp_lo : (17 / 10000 : ℝ) ≤ (H0PlusApprox G (-1) 1 he K).eval (ECurr p0) := by
        linarith [(abs_le.mp (hH0p_err (ECurr p0) (hE_mem p0))).1,
          paperTestGrid_H0Plus_lower (hE_mem p0)]
      have hm_lo : -(3 / 10000 : ℝ) ≤
          (H0MinusApprox G (-1) 1 he K).eval (ECurr ⟨2, by decide⟩) := by
        linarith [(abs_le.mp (hH0m_err (ECurr ⟨2, by decide⟩) (hE_mem ⟨2, by decide⟩))).1,
          H0Minus_nonneg G (ECurr ⟨2, by decide⟩)]
      have hp_hi : (H0PlusApprox G (-1) 1 he K).eval (ECurr p1) ≤ 145 := by
        linarith [abs_sub_abs_le_abs_sub ((H0PlusApprox G (-1) 1 he K).eval (ECurr p1))
          (H0Plus G (ECurr p1)), hH0p_err (ECurr p1) (hE_mem p1), abs_of_nonneg
          (H0Plus_nonneg G (ECurr p1)), hH0p_le (ECurr p1), le_abs_self
          ((H0PlusApprox G (-1) 1 he K).eval (ECurr p1))]
      have hm_hi : (H0MinusApprox G (-1) 1 he K).eval (ECurr p1) ≤ 145 := by
        linarith [abs_sub_abs_le_abs_sub ((H0MinusApprox G (-1) 1 he K).eval (ECurr p1))
          (H0Minus G (ECurr p1)), hH0m_err (ECurr p1) (hE_mem p1), abs_of_nonneg
          (H0Minus_nonneg G (ECurr p1)), hH0m_le (ECurr p1), le_abs_self
          ((H0MinusApprox G (-1) 1 he K).eval (ECurr p1))]
      linarith
    linarith [mul_neg_of_pos_of_neg hdt_pos hd_neg]
  exact ⟨ρNextExact, ENextExact, ρNextCheb, ENextCheb, aCurr, aNextExact, aNextCheb, horth,
    hρ_pos, hneut, hE_mem, hunit, hstep_exact, hstep_disc, hstep_cheb, hcons_exact, hcons_cheb,
    haNextEx_ne, haNextCh_ne, hρEx_ne, hρCh_ne⟩

/-- Unconditional multi-step trajectory existence and uniqueness for `IsDiscreteMicroRomTrajectory`
on `dipoleMode` for any grid `G` with `3 ≤ G.nv`, `0 < dt`, and `0 < ε`. -/
theorem existsUnique_discreteMicroRomTrajectory_dipoleMode (G : PhaseSpaceGrid) (hnv : 3 ≤ G.nv)
    {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin 1 → ℝ) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin 1 → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsDiscreteMicroRomTrajectory G (Matrix.of (dipoleMode G)) dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_discreteMicroRomTrajectory G (Matrix.of (dipoleMode G)) hdt.ne' ε η ρ0 a0
    (isUnit_microRomImplicitMat_dipoleMode G hnv hdt.le hε)

/-- Unconditional multi-step trajectory existence and uniqueness for
`IsMicroRomChebyshevTrajectory` on `dipoleMode` for any grid `G` with `3 ≤ G.nv`, `0 < dt`,
and `0 < ε`. -/
theorem existsUnique_microRomChebyshevTrajectory_dipoleMode (G : PhaseSpaceGrid) (hnv : 3 ≤ G.nv)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin 1 → ℝ) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin 1 → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsMicroRomChebyshevTrajectory G (Matrix.of (dipoleMode G)) eMin eMax he K dt ε η
          traj.1 traj.2.1 traj.2.2 :=
  existsUnique_microRomChebyshevTrajectory G (Matrix.of (dipoleMode G)) eMin eMax he K hdt.ne' ε
    η ρ0 a0 (isUnit_microRomImplicitMat_dipoleMode G hnv hdt.le hε)

/-- Concrete multi-step trajectory non-vacuity and nontriviality witness on `paperTestGrid`
($N_x = N_v = 128$) and `dipoleMode` with $\Delta t = 10^{-6}$, $\varepsilon = 10^{-2}$, and
degree $K = 22$ Chebyshev surrogates on $[-1, 1]$: constructs full trajectories
`IsDiscreteMicroRomTrajectory` and `IsMicroRomChebyshevTrajectory`, proves global discrete mass
conservation across all time steps $n \in \mathbb{N}$, and verifies non-trivial evolution and
subsequent step transitions from $n = 1$ to $n = 2$. -/
theorem paperTestGrid_dipoleMode_trajectory_witness :
    let G := paperTestGrid
    let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
    let dt : ℝ := (10 : ℝ)⁻¹ ^ 6; let ε : ℝ := (10 : ℝ)⁻¹ ^ 2
    let he : (-1 : ℝ) < 1 := by norm_num
    let K : ℕ := 22
    let ρ0 : Fin G.nx → ℝ :=
      fun p ↦ if p.val = 0 then 2 else if p.val = 1 then (10 : ℝ) ^ (-6 : ℤ) else 1
    let η : Fin G.nx → ℝ := fun _ ↦ 1 + (10 : ℝ) ^ (-6 : ℤ) / 128
    ∃ (ρEx EEx ρCh ECh : ℕ → Fin G.nx → ℝ) (aEx aCh : ℕ → Fin 1 → ℝ),
      IsDiscreteOrthonormal G Φ ∧
      ρEx 0 = ρ0 ∧ ρCh 0 = ρ0 ∧
      (∀ p : Fin G.nx, 0 < ρ0 p) ∧
      ∑ p : Fin G.nx, (ρ0 p - η p) = 0 ∧
      (∀ p : Fin G.nx, EEx 0 p ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsDiscreteMicroRomTrajectory G Φ dt ε η ρEx EEx aEx ∧
      IsMicroRomChebyshevTrajectory G Φ (-1) 1 he K dt ε η ρCh ECh aCh ∧
      (∀ n : ℕ, G.dx * ∑ p : Fin G.nx, ρEx n p = G.dx * ∑ p : Fin G.nx, ρEx 0 p) ∧
      (∀ n : ℕ, G.dx * ∑ p : Fin G.nx, ρCh n p = G.dx * ∑ p : Fin G.nx, ρCh 0 p) ∧
      aEx 1 ≠ 0 ∧ aCh 1 ≠ 0 ∧ ρEx 1 ≠ ρEx 0 ∧ ρCh 1 ≠ ρCh 0 ∧
      IsMicroRomOnlineExactStep G Φ dt ε η (ρEx 1) (EEx 1) (ρEx 2) (EEx 2) (aEx 1) (aEx 2) ∧
      IsMicroRomChebyshevStep G Φ (-1) 1 he K dt ε η (ρCh 1) (ECh 1) (ρCh 2) (ECh 2) (aCh 1) (aCh 2)
        := by
  intro G Φ dt ε he K ρ0 η
  obtain ⟨ρNextEx, ENextEx, ρNextCh, ENextCh, aCurr, aNextEx, aNextCh, horth, hρ_pos, hneut,
    hE_mem, hunit, _, hstep_disc, hstep_cheb, _, _, haEx_ne, haCh_ne, hρEx_ne, hρCh_ne⟩ :=
    paperTestGrid_dipoleMode_algorithm_witness
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hε_pos : 0 < ε := by norm_num [ε]
  obtain ⟨⟨ρEx, EEx, aEx⟩, ⟨hρEx0, haEx0, htrajEx⟩, _⟩ :=
    existsUnique_discreteMicroRomTrajectory_dipoleMode G (by decide) hdt_pos hε_pos η ρ0 aCurr
  obtain ⟨⟨ρCh, ECh, aCh⟩, ⟨hρCh0, haCh0, htrajCh⟩, _⟩ :=
    existsUnique_microRomChebyshevTrajectory_dipoleMode G (by decide) (-1) 1 he K hdt_pos hε_pos
      η ρ0 aCurr
  dsimp only at hρEx0 haEx0 htrajEx hρCh0 haCh0 htrajCh
  have hEEx0_mem : ∀ p : Fin G.nx, EEx 0 p ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [htrajEx.1, hρEx0]; exact hE_mem
  have h0_ex : IsDiscreteMicroRomStep G Φ dt ε η ρ0 (discretePoisson G (ρ0 - η))
      (ρEx 1) (EEx 1) aCurr (aEx 1) := by
    have hs0 := htrajEx.2 0
    rwa [hρEx0, htrajEx.1, hρEx0, haEx0] at hs0
  have heq1_ex : (ρEx 1, EEx 1, aEx 1) = (ρNextEx, ENextEx, aNextEx) :=
    (existsUnique_discreteMicroRomStep G Φ hdt_pos.ne' ε η ρ0 (discretePoisson G (ρ0 - η))
      aCurr hunit).unique h0_ex hstep_disc
  have hρEx1 : ρEx 1 = ρNextEx := congrArg Prod.fst heq1_ex
  have haEx1 : aEx 1 = aNextEx := congrArg (fun t ↦ t.2.2) heq1_ex
  have htrajCh' := (isMicroRomChebyshevTrajectory_iff G Φ (-1) 1 he K dt ε η ρCh ECh aCh).mp htrajCh
  have h0_ch : IsMicroRomChebyshevStep G Φ (-1) 1 he K dt ε η ρ0 (discretePoisson G (ρ0 - η))
      (ρCh 1) (ECh 1) aCurr (aCh 1) := by
    have hs0 := htrajCh'.2 0
    rwa [hρCh0, htrajCh'.1, hρCh0, haCh0] at hs0
  have heq1_ch : (ρCh 1, ECh 1, aCh 1) = (ρNextCh, ENextCh, aNextCh) :=
    (existsUnique_microRomChebyshevStep G Φ (-1) 1 he K hdt_pos.ne' ε η ρ0
      (discretePoisson G (ρ0 - η)) aCurr hunit).unique h0_ch hstep_cheb
  have hρCh1 : ρCh 1 = ρNextCh := congrArg Prod.fst heq1_ch
  have haCh1 : aCh 1 = aNextCh := congrArg (fun t ↦ t.2.2) heq1_ch
  exact ⟨ρEx, EEx, ρCh, ECh, aEx, aCh, horth, hρEx0, hρCh0, hρ_pos, hneut, hEEx0_mem,
    htrajEx, htrajCh,
    fun n ↦ microRomTrajectory_mass_conservation htrajEx hdt_pos.ne' n,
    fun n ↦ microRomChebyshevTrajectory_mass_conservation htrajCh hdt_pos.ne' n,
    by rwa [haEx1], by rwa [haCh1], by rw [hρEx1, hρEx0]; exact hρEx_ne,
    by rw [hρCh1, hρCh0]; exact hρCh_ne,
    (isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep G Φ dt ε η (ρEx 1) (EEx 1)
      (ρEx 2) (EEx 2) (aEx 1) (aEx 2)).mpr (htrajEx.2 1),
    htrajCh'.2 1⟩

private noncomputable def twoCellDipoleMode (G : PhaseSpaceGrid) (pq : Fin G.nx × Fin G.nv)
    (i : Fin 2) : ℝ :=
  let c := (Real.sqrt (2 * G.dx * G.dv))⁻¹
  if pq.1.val = i.val ∧ pq.2.val = 0 then c
  else if pq.1.val = i.val ∧ pq.2.val = 1 then -c else 0

private lemma twoCellDipoleMode_eq_zero_of_p (G : PhaseSpaceGrid) {p : Fin G.nx} {i : Fin 2}
    (hp : p.val ≠ i.val) (q : Fin G.nv) : twoCellDipoleMode G (p, q) i = 0 := by
  dsimp only [twoCellDipoleMode]
  rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (fun h ↦ hp h.1)]

private lemma sum_twoCellDipoleMode_row {G : PhaseSpaceGrid} (hnv : 2 ≤ G.nv) (p : Fin G.nx)
    (i : Fin 2) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ q : Fin G.nv, f (twoCellDipoleMode G (p, q) i) = if p.val = i.val then
      f (Real.sqrt (2 * G.dx * G.dv))⁻¹ + f (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) else 0 := by
  by_cases hp : p.val = i.val
  · rw [ite_eq_left hp, sum_fin_two_terms hnv _ fun q h0 h1 ↦ by
      dsimp only [twoCellDipoleMode]
      rw [ite_eq_right (fun h ↦ h0 h.2), ite_eq_right (fun h ↦ h1 h.2), hf0]]
    have hq0 : twoCellDipoleMode G (p, ⟨0, by omega⟩) i = (Real.sqrt (2 * G.dx * G.dv))⁻¹ := by
      dsimp only [twoCellDipoleMode]; rw [ite_eq_left ⟨hp, rfl⟩]
    have hq1 : twoCellDipoleMode G (p, ⟨1, by omega⟩) i = -(Real.sqrt (2 * G.dx * G.dv))⁻¹ := by
      dsimp only [twoCellDipoleMode]; rw [ite_eq_right (fun h ↦ by simp at h), ite_eq_left ⟨hp,
        rfl⟩]
    rw [hq0, hq1]
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [twoCellDipoleMode_eq_zero_of_p G hp q, hf0]

private lemma twoCellDipoleMode_isDiscreteOrthonormal (G : PhaseSpaceGrid) (hnx : 2 ≤ G.nx)
    (hnv : 2 ≤ G.nv) : IsDiscreteOrthonormal G (Matrix.of (twoCellDipoleMode G)) := by
  rw [isDiscreteOrthonormal_iff_xvInner]
  intro i j; rw [xvInner_apply, dotProduct, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hpos : 0 < 2 * G.dx * G.dv := by positivity [G.dx_pos, G.dv_pos]
    let pi : Fin G.nx := ⟨i.val, by omega⟩
    have hsum : ∑ p : Fin G.nx, ∑ q : Fin G.nv,
        Matrix.of (twoCellDipoleMode G) (p, q) i * Matrix.of (twoCellDipoleMode G) (p, q) i =
        (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 + (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 := by
      simp_rw [Matrix.of_apply, ← sq,
        sum_twoCellDipoleMode_row hnv _ i (fun x ↦ x ^ 2) (by norm_num)]
      refine (Finset.sum_eq_single pi ?_ ?_).trans (by rw [ite_eq_left rfl])
      · intro p _ hp; rw [ite_eq_right (fun h ↦ hp (Fin.ext h))]
      · intro hm; exact absurd (Finset.mem_univ pi) hm
    change (G.dx * G.dv) * ∑ p : Fin G.nx, ∑ q : Fin G.nv,
      Matrix.of (twoCellDipoleMode G) (p, q) i * Matrix.of (twoCellDipoleMode G) (p, q) i = 1
    rw [hsum, show (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 + (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 =
        2 / Real.sqrt (2 * G.dx * G.dv) ^ 2 by ring, Real.sq_sqrt hpos.le]
    field_simp [G.dx_ne_zero, G.dv_ne_zero]
  · rw [ite_eq_right hij]
    have hval_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hzero : ∑ p : Fin G.nx, ∑ q : Fin G.nv,
        Matrix.of (twoCellDipoleMode G) (p, q) i * Matrix.of (twoCellDipoleMode G) (p, q) j =
          0 := Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [Matrix.of_apply, Matrix.of_apply]
      by_cases hpi : p.val = i.val
      · rw [twoCellDipoleMode_eq_zero_of_p G (by omega : p.val ≠ j.val) q, mul_zero]
      · rw [twoCellDipoleMode_eq_zero_of_p G hpi q, zero_mul]
    change (G.dx * G.dv) * ∑ p : Fin G.nx, ∑ q : Fin G.nv,
      Matrix.of (twoCellDipoleMode G) (p, q) i * Matrix.of (twoCellDipoleMode G) (p, q) j = 0
    rw [hzero, mul_zero]

private lemma twoCellDipoleMode_velMoment (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv)
    (i : Fin 2) (p : Fin G.nx) :
    velMoment G (fun pq ↦ Matrix.of (twoCellDipoleMode G) pq i) p = 0 := by
  rw [velMoment_apply]
  change G.dv * ∑ q : Fin G.nv, id (twoCellDipoleMode G (p, q) i) = 0
  rw [sum_twoCellDipoleMode_row hnv p i id rfl]; split_ifs <;> simp

private lemma paperTestGrid_fpCollisionOpBound_one_lt :
    fpCollisionOpBound paperTestGrid 1 < 1100 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (n := 3) (by norm_num) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    one_pow, div_one, Nat.succ_eq_add_one] at hb
  norm_num at hb
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [(abs_le.mp hb).2]
  have hexp2 : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 2).trans_eq (by norm_num)
  rw [fpCollisionOpBound_def, paperTestGrid_dv_val, show paperTestGrid.vmin = -12 from rfl,
    show paperTestGrid.vmax = 12 from rfl]
  have hmax : max |(-12 : ℝ)| |(12 : ℝ)| = 12 := by norm_num
  rw [hmax]
  have hexp : Real.exp (((3 / 16 : ℝ) / 2) * (12 + 1)) ≤ 9 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hexp2
  nlinarith [show (4 : ℝ) / (3 / 16 : ℝ) ^ 2 = 1024 / 9 by norm_num]

private lemma paperTestGrid_twoMode_rhs_pos (ρCurr ECurr : Fin paperTestGrid.nx → ℝ)
    (hρ_le : ∀ p : Fin paperTestGrid.nx, |ρCurr p| ≤ 2)
    (hE_mem : ∀ p : Fin paperTestGrid.nx, ECurr p ∈ Set.Icc (-1 : ℝ) 1) (A : ℝ)
    (hA : A =
      1 + |J1hGrid paperTestGrid (Matrix.of (twoCellDipoleMode paperTestGrid)) ρCurr ECurr 0| +
        |J2hGrid paperTestGrid (Matrix.of (twoCellDipoleMode paperTestGrid)) ρCurr ECurr 0| +
        |J1hGridApprox paperTestGrid (Matrix.of (twoCellDipoleMode paperTestGrid)) (-1) 1
          (by norm_num) 22 ρCurr ECurr 0| +
        |J2hGridApprox paperTestGrid (Matrix.of (twoCellDipoleMode paperTestGrid)) (-1) 1
          (by norm_num) 22 ρCurr ECurr 0|) :
    let G := paperTestGrid
    let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 2) ℝ := Matrix.of (twoCellDipoleMode G)
    let dt : ℝ := (10 : ℝ)⁻¹ ^ 6; let ε : ℝ := (10 : ℝ)⁻¹ ^ 2
    let he : (-1 : ℝ) < 1 := by norm_num
    let aCurr : Fin 2 → ℝ := fun i ↦ if i = 0 then A else 0
    0 < microRomRhs G Φ dt ε ρCurr ECurr aCurr 0 ∧
      0 < microRomChebyshevRhs G Φ (-1) 1 he 22 dt ε ρCurr ECurr aCurr 0 := by
  intro G Φ dt ε he aCurr
  have hA_pos : 0 < A := by rw [hA]; positivity
  have ha0 : aCurr 0 = A := rfl
  have ha1 : aCurr 1 = 0 := by dsimp only [aCurr]; exact ite_eq_right (by decide)
  let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ aCurr
  have hdFluxG_le : ∀ p : Fin G.nx, |dFluxG p| ≤ 46080 * A := fun p ↦ by
    have heq : dFluxG p = A * velMomentMat G (upwindMatrix G * Matrix.of (dipoleMode G)) p 0 := by
      dsimp only [dFluxG]
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha0, ha1, mul_zero, add_zero,
        mul_comm A]; rfl
    have hvelMom_le : |velMomentMat G (upwindMatrix G * Matrix.of (dipoleMode G)) p 0| ≤ 46080 := by
      rw [velMomentMat_upwindMatrix_apply, velMoment_apply, abs_mul, abs_of_pos G.dv_pos,
        paperTestGrid_dv_val]
      linarith [(Finset.abs_sum_le_sum_abs _ _).trans (paperTestGrid_upwind_col_sum_abs_le p)]
    rw [heq, abs_mul, abs_of_pos hA_pos, mul_comm A]
    exact mul_le_mul_of_nonneg_right hvelMom_le hA_pos.le
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
  obtain ⟨hH2, hdEH2, hH2A, hdEH2A, _⟩ := paperTestGrid_dipoleMode_H2_bounds p0 (hE_mem p0)
  have hJ3_le : |J3hGrid G Φ ρCurr ECurr aCurr 0| ≤ 100000 * A := by
    rw [J3hGrid_eq_sum_H2Grid]
    have hb := paperTestGrid_sum_p0_bound dFluxG (fun p ↦ H2Grid G Φ 0 p (ECurr p))
      (fun p ↦ dEH2Grid G Φ 0 p (ECurr p)) ρCurr (by positivity) (by norm_num) hdFluxG_le hρ_le
      hH2 hdEH2 fun p hp ↦ let ⟨hz1, hz2, _⟩ := (paperTestGrid_dipoleMode_H2_bounds p
        (hE_mem p)).2.2.2.2 hp; ⟨hz1, hz2⟩
    linarith
  have hJ3A_le : |J3hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr aCurr 0| ≤ 120000 * A := by
    rw [J3hGridApprox_apply]
    have hb := paperTestGrid_sum_p0_bound dFluxG
      (fun p ↦ (H2GridApprox G Φ 0 p (-1) 1 he 22).eval (ECurr p))
      (fun p ↦ (dEH2GridApprox G Φ 0 p (-1) 1 he 22).eval (ECurr p)) ρCurr (by positivity)
      (by norm_num) hdFluxG_le hρ_le hH2A hdEH2A fun p hp ↦
        (paperTestGrid_dipoleMode_H2_bounds p (hE_mem p)).2.2.2.2 hp |>.2.2
    linarith
  have hAdv0 : (reducedAdvectionMatrix G Φ *ᵥ aCurr) 0 = 1512 * A := by
    have h00 : reducedAdvectionMatrix G Φ 0 0 = 1512 := paperTestGrid_reducedAdvection_dipoleMode
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha0, ha1, mul_zero, add_zero, h00]
  have hdtv : dt = 1 / 1000000 := by norm_num [dt]
  have hdtev_val : dt / ε = 1 / 10000 := by norm_num [dt, ε]
  refine ⟨?_, ?_⟩
  · rw [microRomRhs_apply, hAdv0, hdtev_val, hdtv, ha0]
    have hJ3b := abs_le.mp hJ3_le
    linarith [neg_abs_le (J1hGrid G Φ ρCurr ECurr 0), le_abs_self (J1hGrid G Φ ρCurr ECurr 0),
      neg_abs_le (J2hGrid G Φ ρCurr ECurr 0), le_abs_self (J2hGrid G Φ ρCurr ECurr 0),
      abs_nonneg (J1hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr 0),
      abs_nonneg (J2hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr 0)]
  · rw [microRomChebyshevRhs_apply, hAdv0, hdtev_val, hdtv, ha0]
    have hJ3b := abs_le.mp hJ3A_le
    linarith [abs_nonneg (J1hGrid G Φ ρCurr ECurr 0), abs_nonneg (J2hGrid G Φ ρCurr ECurr 0),
      neg_abs_le (J1hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr 0),
      le_abs_self (J1hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr 0),
      neg_abs_le (J2hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr 0),
      le_abs_self (J2hGridApprox G Φ (-1) 1 he 22 ρCurr ECurr 0)]

/-- Concrete multi-mode ($r = 2$) small-$\Delta t$ non-vacuity and nontriviality witness on
`paperTestGrid` ($N_x = N_v = 128$) with $\Delta t = 10^{-6}$, $\varepsilon = 10^{-2}$, and degree
$K = 22$ Chebyshev surrogates on $[-1, 1]$: instantiates
`isUnit_microRomImplicitMat_of_orthonormal_small_dt`,
`existsUnique_discreteMicroRomStep_of_orthonormal_small_dt`, and
`existsUnique_microRomChebyshevStep_of_orthonormal_small_dt` on an explicit 2-mode discretely
orthonormal zero-velocity-moment basis `Φ`. -/
theorem paperTestGrid_twoMode_smallDt_witness :
    let G := paperTestGrid
    let dt : ℝ := (10 : ℝ)⁻¹ ^ 6; let ε : ℝ := (10 : ℝ)⁻¹ ^ 2
    let he : (-1 : ℝ) < 1 := by norm_num
    let K : ℕ := 22
    let ρCurr : Fin G.nx → ℝ :=
      fun p ↦ if p.val = 0 then 2 else if p.val = 1 then (10 : ℝ) ^ (-6 : ℤ) else 1
    let η : Fin G.nx → ℝ := fun _ ↦ 1 + (10 : ℝ) ^ (-6 : ℤ) / 128
    let ECurr : Fin G.nx → ℝ := discretePoisson G (ρCurr - η)
    ∃ (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 2) ℝ)
      (ρNextExact ENextExact ρNextCheb ENextCheb : Fin G.nx → ℝ)
      (aCurr aNextExact aNextCheb : Fin 2 → ℝ),
      IsDiscreteOrthonormal G Φ ∧
      (∀ (i : Fin 2) (p : Fin G.nx), velMoment G (fun pq ↦ Φ pq i) p = 0) ∧
      |dt / ε| * fpCollisionOpBound G 1 < 1 ∧
      IsUnit (microRomImplicitMat G Φ dt ε ECurr) ∧
      IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNextExact ENextExact aCurr aNextExact ∧
      IsMicroRomChebyshevStep G Φ (-1) 1 he K dt ε η
        ρCurr ECurr ρNextCheb ENextCheb aCurr aNextCheb ∧
      G.dx * ∑ p : Fin G.nx, ρNextExact p = G.dx * ∑ p : Fin G.nx, ρCurr p ∧
      G.dx * ∑ p : Fin G.nx, ρNextCheb p = G.dx * ∑ p : Fin G.nx, ρCurr p ∧
      aNextExact ≠ 0 ∧ aNextCheb ≠ 0 := by
  intro G dt ε he K ρCurr η ECurr
  let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 2) ℝ := Matrix.of (twoCellDipoleMode G)
  let A : ℝ := 1 + |J1hGrid G Φ ρCurr ECurr 0| + |J2hGrid G Φ ρCurr ECurr 0| +
    |J1hGridApprox G Φ (-1) 1 he K ρCurr ECurr 0| + |J2hGridApprox G Φ (-1) 1 he K ρCurr ECurr 0|
  let aCurr : Fin 2 → ℝ := fun i ↦ if i = 0 then A else 0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hE_mem, _, _, _, _, _, _, _, _, _, _⟩ :=
    paperTestGrid_dipoleMode_algorithm_witness
  have hdt_pos : 0 < dt := by norm_num [dt]
  have horth : IsDiscreteOrthonormal G Φ :=
    twoCellDipoleMode_isDiscreteOrthonormal G (by decide) (by decide)
  have hmom : ∀ (i : Fin 2) (p : Fin G.nx), velMoment G (fun pq ↦ Φ pq i) p = 0 :=
    twoCellDipoleMode_velMoment G (by decide)
  have hE_abs : ∀ p : Fin G.nx, |ECurr p| ≤ 1 := fun p ↦ abs_le.mpr (Set.mem_Icc.mp (hE_mem p))
  have hsmall : |dt / ε| * fpCollisionOpBound G 1 < 1 := by
    rw [show |dt / ε| = 1 / 10000 by norm_num [dt, ε]]
    linarith [paperTestGrid_fpCollisionOpBound_one_lt]
  have hunit := isUnit_microRomImplicitMat_of_orthonormal_small_dt G horth hE_abs hsmall
  obtain ⟨⟨ρNextEx, ENextEx, aNextEx⟩, hstep_ex, _⟩ :=
    existsUnique_discreteMicroRomStep_of_orthonormal_small_dt G horth hdt_pos.ne' η ρCurr ECurr
      aCurr hE_abs hsmall
  obtain ⟨⟨ρNextCh, ENextCh, aNextCh⟩, hstep_ch, _⟩ :=
    existsUnique_microRomChebyshevStep_of_orthonormal_small_dt G horth (-1) 1 he K hdt_pos.ne' η
      ρCurr ECurr aCurr hE_abs hsmall
  dsimp only at hstep_ex hstep_ch
  obtain ⟨hrhsEx_pos, hrhsCh_pos⟩ :
      0 < microRomRhs G Φ dt ε ρCurr ECurr aCurr 0 ∧
        0 < microRomChebyshevRhs G Φ (-1) 1 he K dt ε ρCurr ECurr aCurr 0 :=
    paperTestGrid_twoMode_rhs_pos ρCurr ECurr
      (fun p ↦ by dsimp only [ρCurr]; split_ifs <;> norm_num) hE_mem A rfl
  have hlin_ex := (isDiscreteMicroRomMicroEq_iff_linear_system G Φ hdt_pos.ne' ε ρCurr ECurr
    aCurr aNextEx).mp hstep_ex.1
  have hlin_ch := (isMicroRomChebyshevMicroEq_iff_linear_system G Φ (-1) 1 he K hdt_pos.ne' ε
    ρCurr ECurr aCurr aNextCh).mp hstep_ch.1
  have haNextEx_ne : aNextEx ≠ 0 := fun h0 ↦ by
    have hrow := congrFun hlin_ex 0; rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hrow; linarith
  have haNextCh_ne : aNextCh ≠ 0 := fun h0 ↦ by
    have hrow := congrFun hlin_ch 0; rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hrow; linarith
  exact ⟨Φ, ρNextEx, ENextEx, ρNextCh, ENextCh, aCurr, aNextEx, aNextCh, horth, hmom, hsmall,
    hunit, hstep_ex, hstep_ch, microRomMacroEq_mass_conservation hstep_ex.2.1 hdt_pos.ne',
    microRomChebyshevMacroEq_mass_conservation hstep_ch.2.1 hdt_pos.ne', haNextEx_ne, haNextCh_ne⟩

end Witnesses

end Papers.arxiv_2610_25569

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, "Individual and Uniform
   Eventual Positivity of Self-Adjoint Semigroups", arXiv:2609.00425,
   https://arxiv.org/abs/2609.00425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00425.ReferenceSemigroup

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# Perturbation $B$, Perturbed Generator $A$, and Semigroup $(\mathrm{e}^{t A})_{t \ge 0}$

This module formalizes the compact perturbation $B = \sum_{n=1}^\infty \delta_n \, q_n \otimes q_n$
on the antisymmetric modes, the perturbed self-adjoint generator $A = A_0 + B$, and the
representation formula for the perturbed semigroup $(\mathrm{e}^{t A})_{t \ge 0}$ from Alexander
Dobrick's preprint *Individual and Uniform Eventual Positivity of Self-Adjoint Semigroups*
(`arXiv:2609.00425`).

## Main declarations

- Antisymmetric-mode perturbation $B$: `delta`, `bWeight`, `B_op`, `hasSum_B_op_opNorm`,
  `isCompactOperator_B_op`, `isSelfAdjoint_B_op`.
- Perturbed generator $A$: `A_op`, `isSelfAdjoint_A_op`, `hasCompactResolvent_A_op`,
  `isReducing_A_op_Heven`, `isReducing_A_op_Hodd`, `A_op_restrict_Heven_eq`, `A_op_q`,
  `proposition_properties_of_a`.
- Perturbed semigroup $(\mathrm{e}^{t A})_{t \ge 0}$ and representation formula: `S_A_contraction`,
  `S_A`, `S_A_generator`, `isSelfAdjointSemigroup_S_A`, `hFun`, `hasSum_S_A_sub_S_A0`,
  `S_A_realOperator_sub_S_A0_apply_zero`, `S_A_realOperator_sub_S_A0_apply_pos`,
  `S_A_realOperator_sub_S_A0_apply_neg`, `inner_S_A_e_pos_e_neg`,
  `proposition_semigroup_representation`.

## Source correspondence

- Section 2 (`final.tex`, lines 339–389):
  `delta`, `B_op`, `A_op`, `proposition_properties_of_a`, `S_A`, `hFun`,
  `proposition_semigroup_representation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TauCeti.Semigroups
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_00425

/-! ### 1. Perturbation $B$, Generator $A$, and Semigroup $(\mathrm{e}^{t A})_{t \ge 0}$ -/

section PerturbedSemigroup

/-- Spectral-shift weights $\delta_n = n \mathrm{e}^{-2 n^2}$ on the antisymmetric modes. -/
def delta (n : ℕ+) : ℝ := (n : ℝ) * Real.exp (-2 * (n : ℝ) ^ 2)

theorem delta_def (n : ℕ+) : delta n = (n : ℝ) * Real.exp (-2 * (n : ℝ) ^ 2) := rfl

theorem delta_pos (n : ℕ+) : 0 < delta n := mul_pos (by positivity) (Real.exp_pos _)

theorem delta_lt_coe (n : ℕ+) : delta n < (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hneg : -2 * (n : ℝ) ^ 2 < 0 := by nlinarith
  exact mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < (n : ℝ)) (Real.exp_lt_one_iff.mpr hneg)

theorem delta_le_one (n : ℕ+) : delta n ≤ 1 := by
  have h1 : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 + 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    nlinarith
  rw [delta, show (-2 : ℝ) * (n : ℝ) ^ 2 = -(2 * (n : ℝ) ^ 2) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h1.trans (Real.add_one_le_exp (2 * (n : ℝ) ^ 2))

theorem tendsto_delta_atTop_zero : Tendsto delta atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ+ ↦ (2 * (n : ℝ))⁻¹)
    (fun n ↦ (delta_pos n).le) (fun n ↦ ?_) ?_
  · have hden : 2 * (n : ℝ) ^ 2 ≤ Real.exp (2 * (n : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (2 * (n : ℝ) ^ 2)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [delta, show (-2 : ℝ) * (n : ℝ) ^ 2 = -(2 * (n : ℝ) ^ 2) by ring, Real.exp_neg,
      ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden).trans_eq
      (by field_simp [hn_pos.ne'])
  · exact ((tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).const_mul_atTop
      zero_lt_two).inv_tendsto_atTop

/-- Half-weights for the coordinate representation of $B$. -/
def bWeight (k : ℤ) : ℝ :=
  if hk : k = 0 then 0 else delta ⟨k.natAbs, Int.natAbs_pos.mpr hk⟩ / 2

theorem bWeight_zero : bWeight 0 = 0 := by simp [bWeight]

theorem bWeight_neg (k : ℤ) : bWeight (-k) = bWeight k := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp [bWeight, hk, Int.natAbs_neg]

theorem bWeight_nat_pos (n : ℕ+) : bWeight (n : ℤ) = delta n / 2 := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hpn : (⟨(n : ℤ).natAbs, Int.natAbs_pos.mpr hn0⟩ : ℕ+) = n := PNat.eq (by simp)
  rw [bWeight, dite_eq_right hn0, hpn]

theorem bWeight_nonneg (k : ℤ) : 0 ≤ bWeight k := by
  by_cases hk : k = 0
  · subst hk; simp [bWeight_zero]
  · rw [bWeight, dite_eq_right hk]
    exact div_nonneg (delta_pos _).le zero_le_two

theorem bWeight_le_half (k : ℤ) : bWeight k ≤ 1 / 2 := by
  by_cases hk : k = 0
  · subst hk; rw [bWeight_zero]; norm_num
  · rw [bWeight, dite_eq_right hk]
    linarith [delta_le_one ⟨k.natAbs, Int.natAbs_pos.mpr hk⟩]

/-- Coordinatewise `ℓ²` membership for the antisymmetric-mode perturbation `B`. -/
theorem memℓp_bWeight_mul (x : l2Z) :
    Memℓp (fun k : ℤ ↦ bWeight k * (x k - x (-k))) 2 := by
  have hs := (lp2_summable_sq (x - reflectL2Z x)).mul_left (1 / 4 : ℝ)
  have hsum : Summable fun k : ℤ ↦ (bWeight k * (x k - x (-k))) ^ 2 := by
    refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [mul_pow, lp.coeFn_sub, Pi.sub_apply, reflectL2Z_apply]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [bWeight_nonneg k, bWeight_le_half k]) (sq_nonneg _)
  have hnorm : Summable fun k : ℤ ↦ ‖bWeight k * (x k - x (-k))‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsum
  exact memℓp_gen hnorm

/-- The compact antisymmetric-mode perturbation
$B = \sum_{n=1}^\infty \delta_n \, q_n \otimes q_n$. -/
def B_op : l2Z →L[ℝ] l2Z :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ bWeight k * (x k - x (-k)), memℓp_bWeight_mul x⟩
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ by simp only [lp.coeFn_add, Pi.add_apply]; ring)
      map_smul' := fun c x ↦ lp.ext (funext fun k ↦ by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring) }
    1
    fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      let Bx : l2Z := ⟨fun k ↦ bWeight k * (x k - x (-k)), memℓp_bWeight_mul x⟩
      have hneg_sq : ∑' k : ℤ, (x (-k)) ^ 2 = ∑' k : ℤ, (x k) ^ 2 :=
        (Equiv.neg ℤ).tsum_eq (fun k ↦ (x k) ^ 2)
      have hs_neg : Summable fun k : ℤ ↦ (x (-k)) ^ 2 :=
        (Equiv.neg ℤ).summable_iff.mpr (lp2_summable_sq x)
      have hs_avg : Summable fun k : ℤ ↦ (1 / 2 : ℝ) * ((x k) ^ 2 + (x (-k)) ^ 2) :=
        ((lp2_summable_sq x).add hs_neg).mul_left _
      have htsum_avg :
          ∑' k : ℤ, (1 / 2 : ℝ) * ((x k) ^ 2 + (x (-k)) ^ 2) = ∑' k : ℤ, (x k) ^ 2 := by
        rw [tsum_mul_left, (lp2_summable_sq x).tsum_add hs_neg, hneg_sq]
        ring
      rw [← htsum_avg]
      refine (lp2_summable_sq Bx).tsum_le_tsum (fun k ↦ ?_) hs_avg
      change (bWeight k * (x k - x (-k))) ^ 2 ≤ (1 / 2 : ℝ) * ((x k) ^ 2 + (x (-k)) ^ 2)
      have hbw : (bWeight k) ^ 2 ≤ 1 / 4 := by nlinarith [bWeight_nonneg k, bWeight_le_half k]
      have hsq : (x k - x (-k)) ^ 2 ≤ 2 * ((x k) ^ 2 + (x (-k)) ^ 2) := by
        nlinarith [sq_nonneg (x k + x (-k))]
      rw [mul_pow]
      exact (mul_le_mul hbw hsq (sq_nonneg _) (by norm_num)).trans_eq (by ring)

theorem B_op_apply_coord (x : l2Z) (k : ℤ) : B_op x k = bWeight k * (x k - x (-k)) := rfl

@[simp]
theorem B_op_apply_zero (x : l2Z) : B_op x 0 = 0 := by
  rw [B_op_apply_coord, bWeight_zero, zero_mul]

@[simp]
theorem B_op_apply_pos (x : l2Z) (n : ℕ+) :
    B_op x (n : ℤ) = (delta n / 2) * (x (n : ℤ) - x (-(n : ℤ))) := by
  rw [B_op_apply_coord, bWeight_nat_pos]

@[simp]
theorem B_op_apply_neg (x : l2Z) (n : ℕ+) :
    B_op x (-(n : ℤ)) = -(delta n / 2) * (x (n : ℤ) - x (-(n : ℤ))) := by
  rw [B_op_apply_coord, bWeight_neg, bWeight_nat_pos, neg_neg]
  ring

theorem B_op_apply_mem_Hodd (x : l2Z) : B_op x ∈ Hodd := fun k ↦ by
  rw [B_op_apply_coord, B_op_apply_coord, bWeight_neg, neg_neg]
  ring

theorem B_op_eq_zero_of_mem_Heven {x : l2Z} (hx : x ∈ Heven) : B_op x = 0 := by
  ext k
  rw [B_op_apply_coord, (mem_Heven_iff x).mp hx k, sub_self, mul_zero]
  rfl

theorem B_op_q (n : ℕ+) : B_op (q n) = delta n • q n := by
  ext k
  rw [B_op_apply_coord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, q_apply, q_apply]
  by_cases hkn : k = (n : ℤ)
  · subst hkn
    have hneg_ne : -(n : ℤ) ≠ (n : ℤ) := by have := n.pos; omega
    rw [bWeight_nat_pos]
    simp only [↓reduceIte, hneg_ne]
    ring
  · by_cases hkneg : k = -(n : ℤ)
    · subst hkneg
      have hne : -(n : ℤ) ≠ (n : ℤ) := by have := n.pos; omega
      rw [bWeight_neg, bWeight_nat_pos, neg_neg]
      simp only [hne, ↓reduceIte]
      ring
    · have h1 : -k ≠ (n : ℤ) := fun h ↦ hkneg (by linarith)
      have h2 : -k ≠ -(n : ℤ) := fun h ↦ hkn (by linarith)
      simp [hkn, hkneg, h1, h2]

private theorem two_mul_inner_B_op (x y : l2Z) :
    2 * ⟪B_op x, y⟫_ℝ = ∑' k : ℤ, bWeight k * (x k - x (-k)) * (y k - y (-k)) := by
  rw [lp2_inner_eq_tsum]
  have hs1 : Summable fun k : ℤ ↦ bWeight k * (x k - x (-k)) * y k := lp2_summable_mul (B_op x) y
  have hs2 : Summable fun k : ℤ ↦ -bWeight k * (x k - x (-k)) * y (-k) :=
    ((Equiv.neg ℤ).summable_iff.mpr hs1).congr fun k ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, bWeight_neg, neg_neg]
      ring
  have h1 : (∑' k : ℤ, B_op x k * y k) = ∑' k : ℤ, bWeight k * (x k - x (-k)) * y k := rfl
  have h2 : (∑' k : ℤ, B_op x k * y k) = ∑' k : ℤ, -bWeight k * (x k - x (-k)) * y (-k) := by
    rw [h1, ← (Equiv.neg ℤ).tsum_eq (fun k ↦ bWeight k * (x k - x (-k)) * y k)]
    exact tsum_congr fun k ↦ by
      simp only [Equiv.neg_apply, bWeight_neg, neg_neg]
      ring
  calc 2 * ∑' k : ℤ, B_op x k * y k
      = (∑' k : ℤ, B_op x k * y k) + (∑' k : ℤ, B_op x k * y k) := two_mul _
    _ = (∑' k : ℤ, bWeight k * (x k - x (-k)) * y k) +
          ∑' k : ℤ, -bWeight k * (x k - x (-k)) * y (-k) := by rw [← h1, ← h2]
    _ = ∑' k : ℤ, bWeight k * (x k - x (-k)) * (y k - y (-k)) := by
        rw [← hs1.tsum_add hs2]
        exact tsum_congr fun k ↦ by ring

theorem isSelfAdjoint_B_op : IsSelfAdjoint B_op := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪B_op x, y⟫_ℝ = ⟪x, B_op y⟫_ℝ
  have hL := two_mul_inner_B_op x y
  have hR : 2 * ⟪x, B_op y⟫_ℝ = ∑' k : ℤ, bWeight k * (y k - y (-k)) * (x k - x (-k)) := by
    rw [real_inner_comm]
    exact two_mul_inner_B_op y x
  have heq : ∑' k : ℤ, bWeight k * (x k - x (-k)) * (y k - y (-k)) =
      ∑' k : ℤ, bWeight k * (y k - y (-k)) * (x k - x (-k)) := tsum_congr fun k ↦ by ring
  linarith

private theorem opNorm_sub_finset_sum_rankOne_q_le {f : ℕ+ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (T : l2Z →L[ℝ] l2Z) (hT_sa : IsSelfAdjoint T) (hTe : ∀ x ∈ Heven, T x = 0)
    (hTo : ∀ x ∈ Hodd, T x ∈ Hodd) (hTq : ∀ n : ℕ+, T (q n) = f n • q n)
    (s : Finset ℕ+) {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ n ∉ s, f n ≤ ε) :
    ‖T - ∑ n ∈ s, f n • rankOneOp (q n) (q n)‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
  let xe : l2Z := Heven.starProjection x
  let xo : l2Z := Hodd.starProjection x
  have hxe : xe ∈ Heven := Submodule.starProjection_apply_mem _ x
  have hxo : xo ∈ Hodd := Submodule.starProjection_apply_mem _ x
  have hdecomp : x = xe + xo := by
    have h := (Heven.starProjection_add_starProjection_orthogonal x).symm
    simpa [xe, xo, Heven_orthogonal_eq_Hodd] using h
  let Sdiff := T - ∑ n ∈ s, f n • rankOneOp (q n) (q n)
  have he_zero : Sdiff xe = 0 := by
    rw [sub_apply, hTe xe hxe, zero_sub, neg_eq_zero, sum_apply]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [smul_apply, rankOneOp_apply, real_inner_comm, orthogonal_Heven_Hodd hxe (q_mem_Hodd n),
      zero_smul, smul_zero]
  have hSdiff_xo : Sdiff xo ∈ Hodd := by
    rw [sub_apply, sum_apply]
    refine Hodd.sub_mem (hTo xo hxo) (Hodd.sum_mem fun n _ ↦ ?_)
    rw [smul_apply, rankOneOp_apply]
    exact Hodd.smul_mem _ (Hodd.smul_mem _ (q_mem_Hodd n))
  have hSdiff_sa : IsSelfAdjoint Sdiff := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, map_sum,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hT_sa]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, adjoint_rankOneOp]
  have hSdiff_q : ∀ m : ℕ+, Sdiff (q m) = (if m ∈ s then 0 else f m) • q m := fun m ↦ by
    simp only [Sdiff, sub_apply, sum_apply, smul_apply, hTq m]
    have hsum : ∑ n ∈ s, f n • rankOneOp (q n) (q n) (q m) =
        (if m ∈ s then f m else 0) • q m := by
      by_cases hm : m ∈ s
      · rw [Finset.sum_eq_single m (fun n _ hnm ↦ by
            rw [rankOneOp_apply, orthonormal_iff_ite.mp orthonormal_q n m, ite_eq_right hnm,
              zero_smul, smul_zero])
          (fun hm' ↦ absurd hm hm')]
        simp [hm, rankOneOp_apply, orthonormal_q.1 m]
      · simp only [hm, ↓reduceIte, zero_smul]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnm : n ≠ m := fun h ↦ hm (h ▸ hn)
        rw [rankOneOp_apply, orthonormal_iff_ite.mp orthonormal_q n m, ite_eq_right hnm,
          zero_smul, smul_zero]
    rw [hsum]
    split_ifs <;> simp
  have hnorm_xo_sq : HasSum (fun m : ℕ+ ↦ ⟪q m, xo⟫_ℝ ^ 2) (‖xo‖ ^ 2) := by
    simpa [pow_two, real_inner_comm, real_inner_self_eq_norm_sq, Submodule.coe_inner,
      coe_hilbertBasis_q] using hilbertBasis_q.hasSum_inner_mul_inner ⟨xo, hxo⟩ ⟨xo, hxo⟩
  have hnorm_Sdiff_sq : HasSum (fun m : ℕ+ ↦ ⟪q m, Sdiff xo⟫_ℝ ^ 2) (‖Sdiff xo‖ ^ 2) := by
    simpa [pow_two, real_inner_comm, real_inner_self_eq_norm_sq, Submodule.coe_inner,
      coe_hilbertBasis_q] using
      hilbertBasis_q.hasSum_inner_mul_inner ⟨Sdiff xo, hSdiff_xo⟩ ⟨Sdiff xo, hSdiff_xo⟩
  have hcoeff : ∀ m : ℕ+, ⟪q m, Sdiff xo⟫_ℝ = (if m ∈ s then 0 else f m) * ⟪q m, xo⟫_ℝ :=
    fun m ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hSdiff_sa, hSdiff_q m, real_inner_smul_left]
  rw [show Sdiff x = Sdiff xo by nth_rw 1 [hdecomp]; rw [map_add, he_zero, zero_add]]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).mp ?_
  have hle_xo : ‖Sdiff xo‖ ^ 2 ≤ ε ^ 2 * ‖xo‖ ^ 2 := by
    refine hasSum_le (fun m ↦ ?_) hnorm_Sdiff_sq (hnorm_xo_sq.mul_left (ε ^ 2))
    rw [hcoeff m, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with hm
    · simpa using sq_nonneg ε
    · exact pow_le_pow_left₀ (hf m) (hbound m hm) 2
  calc ‖Sdiff xo‖ ^ 2 ≤ ε ^ 2 * ‖xo‖ ^ 2 := hle_xo
    _ ≤ ε ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le Hodd x) 2)
        (sq_nonneg ε)
    _ = (ε * ‖x‖) ^ 2 := (mul_pow _ _ _).symm

private theorem hasSum_rankOne_q_of_tendsto_zero {f : ℕ+ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (htend : Tendsto f atTop (𝓝 0)) (T : l2Z →L[ℝ] l2Z) (hT_sa : IsSelfAdjoint T)
    (hTe : ∀ x ∈ Heven, T x = 0) (hTo : ∀ x ∈ Hodd, T x ∈ Hodd)
    (hTq : ∀ n : ℕ+, T (q n) = f n • q n) :
    HasSum (fun n : ℕ+ ↦ f n • rankOneOp (q n) (q n)) T := by
  change Tendsto (fun s : Finset ℕ+ ↦ ∑ n ∈ s, f n • rankOneOp (q n) (q n)) atTop (𝓝 T)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  let s₀ : Finset ℕ+ := (Finset.Ico 1 (N : ℕ)).attach.image
    fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).1⟩
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hbound : ∀ n ∉ s, f n ≤ ε / 2 := fun n hn ↦ by
    have hn_le : N ≤ n := by
      by_contra! hlt
      exact hn (hs (Finset.mem_image.mpr ⟨⟨(n : ℕ), Finset.mem_Ico.mpr ⟨n.pos, hlt⟩⟩,
        Finset.mem_attach _ _, PNat.eq rfl⟩))
    have hdist := hN n hn_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)] at hdist
    exact hdist.le
  exact (opNorm_sub_finset_sum_rankOne_q_le hf T hT_sa hTe hTo hTq s (half_pos hε).le
    hbound).trans_lt (half_lt_self hε)

theorem hasSum_B_op_opNorm : HasSum (fun n : ℕ+ ↦ delta n • rankOneOp (q n) (q n)) B_op :=
  hasSum_rankOne_q_of_tendsto_zero (fun n ↦ (delta_pos n).le) tendsto_delta_atTop_zero
    B_op isSelfAdjoint_B_op (fun _ hx ↦ B_op_eq_zero_of_mem_Heven hx)
    (fun x _ ↦ B_op_apply_mem_Hodd x) B_op_q

theorem isCompactOperator_B_op : IsCompactOperator B_op :=
  isCompactOperator_of_tendsto hasSum_B_op_opNorm (Eventually.of_forall fun s ↦
    isCompactOperator_finset_sum_rankOneOp s (fun n ↦ delta n • rankOneOp (q n) (q n)) fun n ↦ by
      change IsCompactOperator (delta n • ⇑(rankOneOp (q n) (q n)))
      exact (isCompactOperator_rankOneOp (q n) (q n)).smul _)

/-- The perturbed generator $A = A_0 + B$ with domain $\mathrm{dom}(A_0)$. -/
def A_op : l2Z →ₗ.[ℝ] l2Z := (B_op : l2Z →ₗ[ℝ] l2Z) +ᵥ A0

theorem A_op_domain : A_op.domain = D_op.domain := rfl

theorem A_op_apply (x : A_op.domain) : A_op x = B_op (x : l2Z) + A0 ⟨x, x.2⟩ :=
  LinearPMap.vadd_apply (B_op : l2Z →ₗ[ℝ] l2Z) A0 ⟨(x : l2Z), x.2⟩

theorem isSelfAdjoint_A_op : IsSelfAdjoint A_op :=
  LinearPMap.isSelfAdjoint_perturb_bounded isSelfAdjoint_A0 isSelfAdjoint_B_op

theorem hasCompactResolvent_A_op : A_op.HasCompactResolvent :=
  hasCompactResolvent_vadd_of_isMDissipative isMDissipative_A0 hasCompactResolvent_A0 B_op

theorem isReducing_A_op_Heven : A_op.IsReducing Heven where
  starProjection_mem_domain {x} hx := isReducing_A0_Heven.starProjection_mem_domain hx
  isInvariant := LinearPMap.isInvariant_iff.mpr fun x hx ↦ by
    rw [A_op_apply, B_op_eq_zero_of_mem_Heven hx, zero_add]
    exact LinearPMap.isInvariant_iff.mp isReducing_A0_Heven.isInvariant ⟨x, x.2⟩ hx
  isInvariant_orthogonal := LinearPMap.isInvariant_iff.mpr fun x hx ↦ by
    rw [Heven_orthogonal_eq_Hodd] at hx ⊢
    rw [A_op_apply]
    exact Hodd.add_mem (B_op_apply_mem_Hodd (x : l2Z))
      (LinearPMap.isInvariant_iff.mp isReducing_A0_Hodd.isInvariant ⟨x, x.2⟩ hx)

theorem isReducing_A_op_Hodd : A_op.IsReducing Hodd :=
  isReducing_Hodd_of_Heven isReducing_A_op_Heven

theorem A_op_apply_eq_A0_of_mem_Heven {x : A_op.domain} (hx : (x : l2Z) ∈ Heven) :
    A_op x = A0 ⟨x, x.2⟩ := by
  rw [A_op_apply, B_op_eq_zero_of_mem_Heven hx, zero_add]

/-- Restriction of $A$ to $H_{\mathrm{even}}$ coincides with the restriction of $A_0$. -/
theorem A_op_restrict_Heven_eq :
    A_op.restrict isReducing_A_op_Heven.isInvariant.apply_mem =
      A0.restrict isReducing_A0_Heven.isInvariant.apply_mem := by
  refine LinearPMap.ext ?_ fun x hxA hxA0 ↦ ?_
  · ext y
    simp [LinearPMap.restrict_domain, A_op_domain, A0_domain]
  · ext1
    rw [LinearPMap.coe_restrict_apply, LinearPMap.coe_restrict_apply]
    exact A_op_apply_eq_A0_of_mem_Heven x.2

theorem A_op_q (n : ℕ+) : A_op ⟨q n, q_mem_D_op_domain n⟩ = -((n : ℝ) - delta n) • q n := by
  rw [A_op_apply, B_op_q n, A0_q n, ← add_smul]
  congr 1
  ring

/-- Properties of the perturbed generator $A$. -/
theorem proposition_properties_of_a :
    IsSelfAdjoint A_op ∧ A_op.HasCompactResolvent ∧ A_op.IsReducing Heven ∧
      A_op.IsReducing Hodd ∧ (∀ x : A_op.domain, (x : l2Z) ∈ Heven → A_op x = A0 ⟨x, x.2⟩) ∧
      (∀ n : ℕ+, ∃ hn : q n ∈ A_op.domain, A_op ⟨q n, hn⟩ = -((n : ℝ) - delta n) • q n) :=
  ⟨isSelfAdjoint_A_op, hasCompactResolvent_A_op, isReducing_A_op_Heven, isReducing_A_op_Hodd,
    fun _ hx ↦ A_op_apply_eq_A0_of_mem_Heven hx, fun n ↦ ⟨q_mem_D_op_domain n, A_op_q n⟩⟩

theorem A_op_inner_nonpos (x : A_op.domain) : ⟪A_op x, (x : l2Z)⟫_ℝ ≤ 0 := by
  let xe : l2Z := Heven.starProjection (x : l2Z)
  let xo : l2Z := Hodd.starProjection (x : l2Z)
  have hxe : xe ∈ Heven := Submodule.starProjection_apply_mem _ (x : l2Z)
  have hxo : xo ∈ Hodd := Submodule.starProjection_apply_mem _ (x : l2Z)
  have hxe_dom : xe ∈ A_op.domain := isReducing_A_op_Heven.starProjection_mem_domain x.2
  have hxo_dom : xo ∈ A_op.domain := isReducing_A_op_Hodd.starProjection_mem_domain x.2
  have hdecomp : (x : l2Z) = xe + xo := by
    have h := (Heven.starProjection_add_starProjection_orthogonal (x : l2Z)).symm
    simpa [xe, xo, Heven_orthogonal_eq_Hodd] using h
  have hx_sub : x = ⟨xe, hxe_dom⟩ + ⟨xo, hxo_dom⟩ := Subtype.ext hdecomp
  have hAxe := LinearPMap.isInvariant_iff.mp isReducing_A_op_Heven.isInvariant ⟨xe, hxe_dom⟩ hxe
  have hAxo := LinearPMap.isInvariant_iff.mp isReducing_A_op_Hodd.isInvariant ⟨xo, hxo_dom⟩ hxo
  have horth_xo_xe : ⟪A_op ⟨xo, hxo_dom⟩, xe⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact orthogonal_Heven_Hodd hxe hAxo
  have hsplit :
      ⟪A_op x, (x : l2Z)⟫_ℝ = ⟪A_op ⟨xe, hxe_dom⟩, xe⟫_ℝ + ⟪A_op ⟨xo, hxo_dom⟩, xo⟫_ℝ := by
    nth_rw 1 [hx_sub, A_op.map_add, hdecomp]
    rw [inner_add_left, inner_add_right, inner_add_right, orthogonal_Heven_Hodd hAxe hxo,
      horth_xo_xe, add_zero, zero_add]
  have h1 : ⟪A_op ⟨xe, hxe_dom⟩, xe⟫_ℝ ≤ 0 := by
    rw [A_op_apply_eq_A0_of_mem_Heven hxe]
    exact A0_inner_nonpos ⟨xe, hxe_dom⟩
  have h2 : ⟪A_op ⟨xo, hxo_dom⟩, xo⟫_ℝ ≤ 0 := by
    rw [lp2_inner_eq_tsum]
    refine tsum_nonpos fun k ↦ ?_
    rw [A_op_apply, A0_apply_eq_neg_D_op_of_mem_Hodd hxo, lp.coeFn_add, lp.coeFn_neg,
      Pi.add_apply, Pi.neg_apply, D_op_apply_apply, B_op_apply_coord]
    have hodd_k : xo (-k) = -xo k := by linarith [(mem_Hodd_iff xo).mp hxo k]
    rw [hodd_k]
    by_cases hk0 : k = 0
    · subst hk0
      have hxo0 : xo 0 = 0 := by
        have h0 := (mem_Hodd_iff xo).mp hxo 0
        simp only [neg_zero] at h0
        linarith
      rw [hxo0]
      simp
    · let n : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk0⟩
      have hd_pos : 0 ≤ dWeight k - 2 * bWeight k := by
        have hbw : bWeight k = delta n / 2 := by simp [bWeight, hk0, n]
        have hdw : dWeight k = (n : ℝ) := by
          have habs : (k.natAbs : ℕ) = (n : ℕ) := rfl
          rw [dWeight_of_ne_zero hk0, ← Int.cast_abs, ← Int.natCast_natAbs, habs]
          norm_cast
        rw [hbw, hdw]
        linarith [delta_lt_coe n]
      rw [show (bWeight k * (xo k - -xo k) + -(dWeight k * xo k)) * xo k =
        -(dWeight k - 2 * bWeight k) * (xo k) ^ 2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_pos) (sq_nonneg _)
  rw [hsplit]
  exact add_nonpos h1 h2

theorem isMDissipative_A_op : IsMDissipative A_op :=
  ⟨(isDissipative_iff_real_inner_nonpos A_op).mpr A_op_inner_nonpos, 1, zero_lt_one,
    isSelfAdjoint_A_op.smul_sub_surjective_of_norm_le zero_lt_one
      (((isDissipative_iff_real_inner_nonpos A_op).mpr A_op_inner_nonpos) 1 zero_lt_one)⟩

/-- The contraction semigroup $(\mathrm{e}^{t A})_{t \ge 0}$ generated by $A$. -/
def S_A_contraction : ContractionSemigroup l2Z :=
  isMDissipative_A_op.yosidaLimitSemigroup isSelfAdjoint_A_op.dense_domain

/-- The perturbed strongly continuous semigroup $(\mathrm{e}^{t A})_{t \ge 0}$. -/
def S_A : StronglyContinuousSemigroup l2Z := S_A_contraction.toStronglyContinuousSemigroup

@[simp]
theorem S_A_generator : S_A.generator = A_op :=
  isMDissipative_A_op.yosidaLimitSemigroup_generator isSelfAdjoint_A_op.dense_domain

theorem S_A_hasGrowthBound : S_A.HasGrowthBound 0 1 := S_A_contraction.hasGrowthBound

theorem isSelfAdjointSemigroup_S_A : IsSelfAdjointSemigroup S_A :=
  isSelfAdjointSemigroup_of_isSelfAdjoint_generator S_A_contraction
    (by change IsSelfAdjoint S_A.generator; rw [S_A_generator]; exact isSelfAdjoint_A_op)

theorem S_A_realOperator_q {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    S_A.realOperator t (q n) = Real.exp (-((n : ℝ) - delta n) * t) • q n :=
  exists_realOperator_eq_exp_smul S_A S_A_generator (q_mem_D_op_domain n) (A_op_q n) ht

theorem S_A_q (t : ℝ≥0) (n : ℕ+) :
    S_A t (q n) = Real.exp (-((n : ℝ) - delta n) * (t : ℝ)) • q n := by
  simpa using S_A_realOperator_q t.coe_nonneg n

theorem S_A_realOperator_eq_S_A0_of_mem_Heven {t : ℝ} (ht : 0 ≤ t) {x : l2Z} (hx : x ∈ Heven) :
    S_A.realOperator t x = S_A0.realOperator t x := by
  have hdom_eq : ∀ y ∈ Heven, y ∈ A_op.domain →
      S_A.realOperator t y = S_A0.realOperator t y := fun y hy hy_dom ↦ by
    have hy0 : y ∈ S_A0.domain := by rw [← S_A0.generator_domain, S_A0_generator]; exact hy_dom
    have hcl0 := S_A0.isClassicalSolution_realOperator ⟨y, hy0⟩
    have hclA : IsClassicalSolution S_A.generator y (fun s ↦ S_A0.realOperator s y) := by
      rw [isClassicalSolution_iff]
      refine ⟨S_A0.realOperator_zero_apply y, fun s ↦ S_A0.realOperator s (A0 ⟨y, hy_dom⟩),
        S_A0.realOperator_continuousOn_Ici (A0 ⟨y, hy_dom⟩), fun s hs ↦ ?_⟩
      have hdom_s : S_A0.realOperator s y ∈ A_op.domain := by
        rw [A_op_domain, ← A0_domain, ← S_A0_generator, S_A0.generator_domain]
        exact S_A0.realOperator_mem_domain hy0
      have hdom_SA : S_A0.realOperator s y ∈ S_A.generator.domain := by
        rw [S_A_generator]; exact hdom_s
      have heq := S_A0.realOperator_generator_map (s := s) ⟨y, hy0⟩
      rw [linearPMap_congr_apply S_A0_generator _ hdom_s,
        linearPMap_congr_apply S_A0_generator _ hy_dom] at heq
      refine ⟨hdom_SA, ?_, ?_⟩
      · have hd := hcl0.hasDerivWithinAt hs
        dsimp only at hd
        rwa [linearPMap_congr_apply S_A0_generator _ hdom_s, heq] at hd
      · rw [linearPMap_congr_apply S_A_generator hdom_SA hdom_s,
          A_op_apply_eq_A0_of_mem_Heven (S_A0_realOperator_mapsTo_Heven s hy), heq]
    exact (hclA.eq_realOperator ht).symm
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp
    (by rw [isSelfAdjoint_A0.dense_domain.closure_eq]; exact Set.mem_univ x)
  let seqE : ℕ → l2Z := fun k ↦ Heven.starProjection (seq k)
  have hseqE_lim : Tendsto seqE atTop (𝓝 x) := by
    have hproj : Heven.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
    simpa [seqE, Function.comp_def, hproj] using
      (Heven.starProjection.continuous.tendsto x).comp hseq_lim
  have hseqE_eq : ∀ k : ℕ, S_A.realOperator t (seqE k) = S_A0.realOperator t (seqE k) := fun k ↦
    hdom_eq (seqE k) (Submodule.starProjection_apply_mem _ _)
      (isReducing_A0_Heven.starProjection_mem_domain (hseq_mem k))
  exact tendsto_nhds_unique (((S_A.realOperator t).continuous.tendsto x).comp hseqE_lim)
    ((((S_A0.realOperator t).continuous.tendsto x).comp hseqE_lim).congr
      fun k ↦ (hseqE_eq k).symm)

theorem S_A_mapsTo_Hodd (t : ℝ≥0) {x : l2Z} (hx : x ∈ Hodd) : S_A t x ∈ Hodd := by
  rw [← Heven_orthogonal_eq_Hodd] at hx ⊢
  intro y hy
  rw [← ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjointSemigroup_S_A t),
    ContinuousLinearMap.adjoint_inner_right]
  have hSA_y : S_A t y = S_A0 t y := by
    simpa using S_A_realOperator_eq_S_A0_of_mem_Heven t.coe_nonneg hy
  rw [hSA_y]
  exact (Submodule.mem_orthogonal _ x).mp hx _ (S_A0_mapsTo_Heven t hy)

/-- Perturbation excess $h_n(t) = \mathrm{e}^{-(n - \delta_n) t} - \mathrm{e}^{-n t}$. -/
def hFun (n : ℕ+) (t : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) - delta n) * t) - Real.exp (-(n : ℝ) * t)

theorem hFun_def (n : ℕ+) (t : ℝ) :
    hFun n t = Real.exp (-((n : ℝ) - delta n) * t) - Real.exp (-(n : ℝ) * t) := rfl

theorem hFun_nonneg (n : ℕ+) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hFun n t := by
  rw [hFun, sub_nonneg]
  exact Real.exp_le_exp.mpr (by nlinarith [(delta_pos n).le])

theorem hFun_le_mul_exp (n : ℕ+) (t : ℝ) :
    hFun n t ≤ delta n * t * Real.exp (-((n : ℝ) - delta n) * t) := by
  have hfact : hFun n t =
      Real.exp (-((n : ℝ) - delta n) * t) * (1 - Real.exp (-(delta n * t))) := by
    rw [hFun, mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have hexp : 1 - delta n * t ≤ Real.exp (-(delta n * t)) := by
    linarith [Real.add_one_le_exp (-(delta n * t))]
  rw [hfact]
  calc Real.exp (-((n : ℝ) - delta n) * t) * (1 - Real.exp (-(delta n * t)))
      ≤ Real.exp (-((n : ℝ) - delta n) * t) * (delta n * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = delta n * t * Real.exp (-((n : ℝ) - delta n) * t) := by ring

theorem tendsto_hFun_atTop_zero {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ+ ↦ hFun n t) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ+ ↦ delta n * t)
    (fun n ↦ hFun_nonneg n ht) (fun n ↦ ?_) (by simpa using tendsto_delta_atTop_zero.mul_const t)
  have hexp_le : Real.exp (-((n : ℝ) - delta n) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(delta_lt_coe n).le])
  calc hFun n t ≤ delta n * t * Real.exp (-((n : ℝ) - delta n) * t) := hFun_le_mul_exp n t
    _ ≤ delta n * t * 1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (delta_pos n).le ht)
    _ = delta n * t := mul_one _

theorem hasSum_S_A_sub_S_A0 (t : ℝ≥0) :
    HasSum (fun n : ℕ+ ↦ hFun n (t : ℝ) • rankOneOp (q n) (q n)) (S_A t - S_A0 t) := by
  refine hasSum_rankOne_q_of_tendsto_zero (fun n ↦ hFun_nonneg n t.coe_nonneg)
    (tendsto_hFun_atTop_zero t.coe_nonneg) (S_A t - S_A0 t) ?_ ?_ ?_ ?_
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjointSemigroup_S_A t),
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjointSemigroup_S_A0 t)]
  · intro x hx
    rw [sub_apply, sub_eq_zero]
    simpa using S_A_realOperator_eq_S_A0_of_mem_Heven t.coe_nonneg hx
  · intro x hx
    refine Hodd.sub_mem (S_A_mapsTo_Hodd t hx) ?_
    rw [← Heven_orthogonal_eq_Hodd] at hx ⊢
    intro y hy
    change ⟪y, (S_A0 t : l2Z →L[ℝ] l2Z) x⟫_ℝ = 0
    rw [← ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjointSemigroup_S_A0 t),
      ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ x).mp hx _ (S_A0_mapsTo_Heven t hy)
  · intro n
    rw [sub_apply, S_A_q t n, S_A0_q t n, ← sub_smul, hFun_def]
    congr 2
    ring_nf

private theorem eval_tsum_rankOne_q_coord {t : ℝ} (ht : 0 ≤ t) (x : l2Z) :
    (S_A.realOperator t x 0 = S_A0.realOperator t x 0) ∧
    (∀ n : ℕ+, S_A.realOperator t x (n : ℤ) =
      S_A0.realOperator t x (n : ℤ) + hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2)) ∧
    (∀ n : ℕ+, S_A.realOperator t x (-(n : ℤ)) =
      S_A0.realOperator t x (-(n : ℤ)) - hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2)) := by
  have hhas_x : HasSum (fun n : ℕ+ ↦ hFun n t • rankOneOp (q n) (q n) x)
      ((S_A.realOperator t - S_A0.realOperator t) x) := by
    have h1 := (ContinuousLinearMap.apply ℝ l2Z x).hasSum (hasSum_S_A_sub_S_A0 t.toNNReal)
    simpa [StronglyContinuousSemigroup.realOperator_def, Real.coe_toNNReal t ht] using h1
  have heval : ∀ k : ℤ, HasSum (fun n : ℕ+ ↦ (hFun n t • rankOneOp (q n) (q n) x) k)
      (S_A.realOperator t x k - S_A0.realOperator t x k) := fun k ↦
    (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 k).hasSum hhas_x
  have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hzero := (heval 0).unique (hasSum_zero.congr_fun fun m ↦ by
      have hm1 : (0 : ℤ) ≠ (m : ℤ) := by have := m.pos; omega
      have hm2 : (0 : ℤ) ≠ -(m : ℤ) := by have := m.pos; omega
      simp [rankOneOp_apply, q_apply, hm1, hm2])
    linarith
  · have hsingle := (heval (n : ℤ)).unique (hasSum_single n fun m hm ↦ by
      have h1 : (n : ℤ) ≠ (m : ℤ) := fun h ↦ hm (PNat.coe_injective (Int.ofNat.inj h)).symm
      have h2 : (n : ℤ) ≠ -(m : ℤ) := by have := n.pos; have := m.pos; omega
      simp [rankOneOp_apply, q_apply, h1, h2])
    have hterm : (hFun n t • rankOneOp (q n) (q n) x) (n : ℤ) =
        hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2) := by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rankOneOp_apply, inner_q_left, q_apply,
        ↓reduceIte]
      rw [mul_assoc, mul_comm (Real.sqrt 2)⁻¹, mul_assoc (x (n : ℤ) - x (-(n : ℤ))), hsqrt]
      ring
    linarith
  · have hsingle := (heval (-(n : ℤ))).unique (hasSum_single n fun m hm ↦ by
      have h1 : -(n : ℤ) ≠ (m : ℤ) := by have := n.pos; have := m.pos; omega
      have h2 : -(n : ℤ) ≠ -(m : ℤ) := fun h ↦
        hm (PNat.coe_injective (Int.ofNat.inj (neg_inj.mp h))).symm
      simp [rankOneOp_apply, q_apply, h1, h2])
    have hterm : (hFun n t • rankOneOp (q n) (q n) x) (-(n : ℤ)) =
        -(hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2)) := by
      have hne : -(n : ℤ) ≠ (n : ℤ) := by have := n.pos; omega
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rankOneOp_apply, inner_q_left, q_apply,
        hne, ↓reduceIte]
      rw [mul_neg, mul_neg, mul_assoc, mul_comm (Real.sqrt 2)⁻¹,
        mul_assoc (x (n : ℤ) - x (-(n : ℤ))), hsqrt]
      ring
    linarith

theorem S_A_realOperator_sub_S_A0_apply_zero {t : ℝ} (ht : 0 ≤ t) (x : l2Z) :
    S_A.realOperator t x 0 = S_A0.realOperator t x 0 :=
  (eval_tsum_rankOne_q_coord ht x).1

theorem S_A_realOperator_sub_S_A0_apply_pos {t : ℝ} (ht : 0 ≤ t) (x : l2Z) (n : ℕ+) :
    S_A.realOperator t x (n : ℤ) =
      S_A0.realOperator t x (n : ℤ) + hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2) :=
  (eval_tsum_rankOne_q_coord ht x).2.1 n

theorem S_A_realOperator_sub_S_A0_apply_neg {t : ℝ} (ht : 0 ≤ t) (x : l2Z) (n : ℕ+) :
    S_A.realOperator t x (-(n : ℤ)) =
      S_A0.realOperator t x (-(n : ℤ)) - hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2) :=
  (eval_tsum_rankOne_q_coord ht x).2.2 n

theorem inner_S_A_e_pos_e_neg {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    ⟪S_A.realOperator t (e (n : ℤ)), e (-(n : ℤ))⟫_ℝ =
      (1 / 2) * (⟪S_A0.realOperator t (p (n : ℕ)), p (n : ℕ)⟫_ℝ -
        Real.exp (-((n : ℝ) - delta n) * t)) := by
  rw [e_pos_eq_add_p_q n, e_neg_eq_sub_p_q n, map_smul, map_add, real_inner_smul_left,
    real_inner_smul_right, S_A_realOperator_eq_S_A0_of_mem_Heven ht (p_mem_Heven (n : ℕ)),
    S_A_realOperator_q ht n, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, orthonormal_q.1 n,
    one_pow, mul_one]
  have h1 : ⟪S_A0.realOperator t (p (n : ℕ)), q n⟫_ℝ = 0 :=
    orthogonal_Heven_Hodd (S_A0_realOperator_mapsTo_Heven t (p_mem_Heven (n : ℕ))) (q_mem_Hodd n)
  have h2 : ⟪q n, p (n : ℕ)⟫_ℝ = 0 := inner_q_p_eq_zero n (n : ℕ)
  have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [h1, h2, mul_zero, zero_sub, sub_zero, ← mul_assoc, hsqrt]
  ring

/-- Representation of the perturbed semigroup $(\mathrm{e}^{t A})_{t \ge 0}$. -/
theorem proposition_semigroup_representation :
    S_A.generator = A_op ∧ IsSelfAdjointSemigroup S_A ∧
      ∀ t : ℝ≥0, HasSum (fun n : ℕ+ ↦ hFun n (t : ℝ) • rankOneOp (q n) (q n)) (S_A t - S_A0 t) :=
  ⟨S_A_generator, isSelfAdjointSemigroup_S_A, hasSum_S_A_sub_S_A0⟩

end PerturbedSemigroup

end Papers.arxiv_2609_00425

end

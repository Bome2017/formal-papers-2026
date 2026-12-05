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

public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2609_00425.DiagonalOperator

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Reference Operator $A_0$ and Positive Semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$

This module formalizes the strictly positive unit vector $u \in \ell^2(\mathbb{Z})$, the even-mode
weights $\pi_j$, the rank-one perturbation $K = \langle D u, u \rangle^{-1} (D u \otimes D u)$,
the reference generator $A_0 = -D + K$, and its positive self-adjoint semigroup
$(\mathrm{e}^{t A_0})_{t \ge 0}$ from Alexander Dobrick's preprint *Individual and Uniform Eventual
Positivity of Self-Adjoint Semigroups* (`arXiv:2609.00425`).

## Main declarations

- Strictly positive unit vector $u$ and weights $\pi_j$: `tailSumExp3Sq`, `uSeq`, `u`,
  `isStrictlyPositive_u`, `norm_u`, `u_mem_Heven`, `u_mem_D_op_domain`, `Du`, `kappaU`, `piSeq`,
  `hasSum_piSeq`, `kappaU_eq_tsum_dSeq_mul_piSeq`, `inner_u_p`, `inner_Du_p`.
- Reference generator $A_0$: `K_op`, `A0`, `isSelfAdjoint_A0`, `A0_inner_nonpos`,
  `A0_apply_eq_zero_iff`, `zero_mem_spectrum_A0`, `spectralBound_A0`, `hasCompactResolvent_A0`,
  `isReducing_A0_Heven`, `isReducing_A0_Hodd`, `A0_restrict_Hodd_eq`,
  `proposition_properties_of_a0`.
- Reference semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$: `S_A0_contraction`, `S_A0`,
  `S_A0_generator`, `isSelfAdjointSemigroup_S_A0`, `isPositiveOp_S_A0`, `tendsto_S_A0_rankOneOp`,
  `proposition_reference_semigroup`.

## Source correspondence

- Section 2 (`final.tex`, lines 252–338):
  `u`, `A0`, `proposition_properties_of_a0`, `S_A0`, `proposition_reference_semigroup`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TauCeti.Semigroups
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_00425

/-! ### 1. The Strictly Positive Unit Vector $u$ and Weights $\pi_j$ -/

section VectorU

private theorem summable_nat_pow_mul_exp_neg_three_sq (m : ℕ) :
    Summable fun j : ℕ+ ↦ (j : ℝ) ^ m * Real.exp (-3 * (j : ℝ) ^ 2) := by
  have hr_nn : 0 ≤ Real.exp (-3) := (Real.exp_pos _).le
  have hnorm : ‖Real.exp (-3)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr_nn]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine ((summable_pow_mul_geometric_of_norm_lt_one m hnorm).subtype _).of_nonneg_of_le
    (fun _ ↦ by positivity) fun j ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
  have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hle3 : -3 * (j : ℝ) ^ 2 ≤ (j : ℕ) * (-3 : ℝ) := by
    have hcast : ((j : ℕ) : ℝ) = (j : ℝ) := rfl
    rw [hcast]
    linarith
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hle3

private theorem summable_exp_neg_three_sq :
    Summable fun j : ℕ+ ↦ Real.exp (-3 * (j : ℝ) ^ 2) := by
  simpa using summable_nat_pow_mul_exp_neg_three_sq 0

/-- Tail sum $\sum_{k=1}^\infty \mathrm{e}^{-3 k^2}$ appearing in the definition of $u_0$. -/
def tailSumExp3Sq : ℝ := ∑' j : ℕ+, Real.exp (-3 * (j : ℝ) ^ 2)

private theorem two_mul_tailSumExp3Sq_lt_one : 2 * tailSumExp3Sq < 1 := by
  have hr_nn : 0 ≤ Real.exp (-3) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable fun j : ℕ+ ↦ (Real.exp (-3)) ^ (j : ℕ) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).subtype _
  have hle : tailSumExp3Sq ≤ ∑' j : ℕ+, (Real.exp (-3)) ^ (j : ℕ) := by
    refine summable_exp_neg_three_sq.tsum_le_tsum (fun j ↦ ?_) hgeom
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
    have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have hle3 : -3 * (j : ℝ) ^ 2 ≤ (j : ℕ) * (-3 : ℝ) := by
      have hcast : ((j : ℕ) : ℝ) = (j : ℝ) := rfl
      rw [hcast]
      linarith
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hle3
  have hsum_eq : ∑' j : ℕ+, (Real.exp (-3)) ^ (j : ℕ) =
      Real.exp (-3) / (1 - Real.exp (-3)) := by
    rw [← pnatSuccEquiv.tsum_eq]
    have hpow : (fun n : ℕ ↦ (Real.exp (-3)) ^ ((pnatSuccEquiv n : ℕ+) : ℕ)) =
        fun n : ℕ ↦ Real.exp (-3) * (Real.exp (-3)) ^ n := funext fun n ↦ by
      change (Real.exp (-3)) ^ (n + 1) = _
      rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3 : ℝ)])
  have hdiv : Real.exp (-3) / (1 - Real.exp (-3)) ≤ (1 / 4) / (3 / 4) :=
    div_le_div₀ (by positivity) hexp_neg3 (by norm_num) (by linarith)
  linarith

/-- Sequence defining the strictly positive unit vector $u \in \ell^2(\mathbb{Z})$. -/
def uSeq (k : ℤ) : ℝ :=
  if k = 0 then Real.sqrt (1 - 2 * tailSumExp3Sq) else Real.exp (-3 * (k : ℝ) ^ 2 / 2)

theorem uSeq_def (k : ℤ) :
    uSeq k =
      if k = 0 then Real.sqrt (1 - 2 * tailSumExp3Sq) else Real.exp (-3 * (k : ℝ) ^ 2 / 2) := rfl

theorem uSeq_of_ne_zero {k : ℤ} (hk : k ≠ 0) : uSeq k = Real.exp (-3 * (k : ℝ) ^ 2 / 2) := by
  rw [uSeq, ite_eq_right hk]

theorem uSeq_pos (k : ℤ) : 0 < uSeq k := by
  by_cases hk : k = 0
  · subst hk
    rw [uSeq, ite_eq_left rfl]
    exact Real.sqrt_pos.mpr (sub_pos.mpr two_mul_tailSumExp3Sq_lt_one)
  · rw [uSeq_of_ne_zero hk]
    exact Real.exp_pos _

@[simp]
theorem uSeq_neg (k : ℤ) : uSeq (-k) = uSeq k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [uSeq, ite_eq_right (neg_ne_zero.mpr hk), uSeq, ite_eq_right hk]
    simp

private theorem uSeq_sq_eq {k : ℤ} (hk : k ≠ 0) :
    (uSeq k) ^ 2 = Real.exp (-3 * (k : ℝ) ^ 2) := by
  rw [uSeq, ite_eq_right hk, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem hasSum_uSeq_sq : HasSum (fun k : ℤ ↦ (uSeq k) ^ 2) 1 := by
  have hs_pos : Summable fun j : ℕ+ ↦ (uSeq (j : ℤ)) ^ 2 :=
    summable_exp_neg_three_sq.congr fun j ↦ (uSeq_sq_eq (by exact_mod_cast j.ne_zero)).symm
  have hs : Summable fun k : ℤ ↦ (uSeq k) ^ 2 :=
    summable_int_iff_pnat.mpr ⟨hs_pos, hs_pos.congr fun j ↦ by rw [uSeq_neg]⟩
  refine hs.hasSum_iff.mpr ?_
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by rw [uSeq_neg]) hs]
  have h0 : (uSeq 0) ^ 2 = 1 - 2 * tailSumExp3Sq := by
    rw [uSeq, ite_eq_left rfl, Real.sq_sqrt (sub_nonneg.mpr two_mul_tailSumExp3Sq_lt_one.le)]
  have hp : ∑' j : ℕ+, (uSeq (j : ℤ)) ^ 2 = tailSumExp3Sq := by
    rw [tailSumExp3Sq]
    exact tsum_congr fun j ↦ uSeq_sq_eq (by exact_mod_cast j.ne_zero)
  rw [h0, hp]
  ring

/-- The strictly positive unit vector $u \in \ell^2(\mathbb{Z})$. -/
def u : l2Z where
  val := uSeq
  property := memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hasSum_uSeq_sq.summable)

@[simp]
theorem u_apply (k : ℤ) : u k = uSeq k := rfl

theorem u_coord_pos (k : ℤ) : 0 < u k := uSeq_pos k

theorem u_nonneg : 0 ≤ u := lp.nonneg_iff.mpr fun k ↦ (u_coord_pos k).le

theorem u_pos : 0 < u := lt_of_le_of_ne u_nonneg (fun h ↦ (u_coord_pos 0).ne (by rw [← h]; rfl))

theorem isStrictlyPositive_u : IsStrictlyPositive u := by
  refine ⟨u_pos, fun x hx ↦ ?_⟩
  have hcoord : ∃ k₀ : ℤ, x k₀ ≠ 0 := by
    by_contra! hall
    exact hx.ne' (lp.ext (funext hall))
  obtain ⟨k₀, hk₀⟩ := hcoord
  rw [lp2_inner_eq_tsum]
  exact (lp2_summable_mul u x).tsum_pos
    (fun k ↦ mul_nonneg (u_coord_pos k).le (lp.nonneg_iff.mp hx.le k)) k₀
    (mul_pos (u_coord_pos k₀) (lt_of_le_of_ne (lp.nonneg_iff.mp hx.le k₀) hk₀.symm))

@[simp]
theorem norm_u : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [lp2_norm_sq_eq_tsum]
    exact hasSum_uSeq_sq.tsum_eq
  nlinarith [norm_nonneg u]

theorem u_mem_Heven : u ∈ Heven := fun k ↦ (uSeq_neg k).symm

theorem u_mem_D_op_domain : u ∈ D_op.domain := by
  rw [mem_D_op_domain_iff_summable]
  have hs_pos : Summable fun j : ℕ+ ↦ ((j : ℤ) : ℝ) ^ 2 * (u (j : ℤ)) ^ 2 := by
    refine (summable_nat_pow_mul_exp_neg_three_sq 2).congr fun j ↦ ?_
    rw [u_apply, uSeq_sq_eq (by exact_mod_cast j.ne_zero)]
    norm_cast
  exact summable_int_iff_pnat.mpr ⟨hs_pos, hs_pos.congr fun j ↦ by simp [uSeq_neg]⟩

/-- The image vector $D u \in \ell^2(\mathbb{Z})$. -/
def Du : l2Z := D_op ⟨u, u_mem_D_op_domain⟩

theorem Du_apply (k : ℤ) : Du k = dWeight k * u k := D_op_apply_apply ⟨u, u_mem_D_op_domain⟩ k

theorem Du_coord_pos (k : ℤ) : 0 < Du k := by
  rw [Du_apply]
  exact mul_pos (dWeight_pos k) (u_coord_pos k)

theorem Du_nonneg : 0 ≤ Du := lp.nonneg_iff.mpr fun k ↦ (Du_coord_pos k).le

theorem Du_mem_Heven : Du ∈ Heven :=
  LinearPMap.isInvariant_iff.mp isReducing_D_op_Heven.isInvariant ⟨u, u_mem_D_op_domain⟩
    u_mem_Heven

/-- The normalization constant $\kappa = \langle D u, u \rangle > 0$. -/
def kappaU : ℝ := ⟪Du, u⟫_ℝ

theorem one_le_kappaU : 1 ≤ kappaU := by
  have h := norm_sq_le_inner_D_op ⟨u, u_mem_D_op_domain⟩
  rwa [norm_u, one_pow] at h

theorem kappaU_pos : 0 < kappaU := lt_of_lt_of_le zero_lt_one one_le_kappaU

/-- Even-mode weights $\pi_0 = u_0^2$, $\pi_j = 2 u_j^2$ ($j \ge 1$). -/
def piSeq (j : ℕ) : ℝ := if j = 0 then (u 0) ^ 2 else 2 * (u (j : ℤ)) ^ 2

theorem piSeq_def (j : ℕ) : piSeq j = if j = 0 then (u 0) ^ 2 else 2 * (u (j : ℤ)) ^ 2 := rfl

@[simp]
theorem piSeq_zero : piSeq 0 = (u 0) ^ 2 := by simp [piSeq]

@[simp]
theorem piSeq_of_ne_zero {j : ℕ} (hj : j ≠ 0) : piSeq j = 2 * (u (j : ℤ)) ^ 2 := by
  simp [piSeq, hj]

theorem piSeq_pos (j : ℕ) : 0 < piSeq j := by
  by_cases hj : j = 0
  · subst hj; simpa using sq_pos_of_pos (u_coord_pos 0)
  · rw [piSeq_of_ne_zero hj]
    exact mul_pos zero_lt_two (sq_pos_of_pos (u_coord_pos _))

private theorem pnatSuccEquiv_dSeq_piSeq (m n : ℕ) :
    (dSeq (n + 1)) ^ m * piSeq (n + 1) =
      2 * (((pnatSuccEquiv n : ℕ+) : ℝ) ^ m *
        Real.exp (-3 * ((pnatSuccEquiv n : ℕ+) : ℝ) ^ 2)) := by
  have h1 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hcz : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
  rw [dSeq_of_ne_zero h1, piSeq_of_ne_zero h1, u_apply, uSeq_sq_eq hcz]
  have hr : ((n + 1 : ℕ) : ℝ) = ((pnatSuccEquiv n : ℕ+) : ℝ) := by simp
  have hz : (((n + 1 : ℕ) : ℤ) : ℝ) = ((pnatSuccEquiv n : ℕ+) : ℝ) := by simp
  rw [hr, hz]
  ring

theorem summable_dSeq_pow_mul_piSeq (m : ℕ) : Summable fun j : ℕ ↦ (dSeq j) ^ m * piSeq j := by
  rw [← summable_nat_add_iff 1]
  exact (pnatSuccEquiv.summable_iff.mpr
    ((summable_nat_pow_mul_exp_neg_three_sq m).mul_left 2)).congr
    fun n ↦ (pnatSuccEquiv_dSeq_piSeq m n).symm

theorem hasSum_piSeq : HasSum piSeq 1 := by
  have hsum : Summable piSeq := (summable_dSeq_pow_mul_piSeq 0).congr fun j ↦ by simp
  refine hsum.hasSum_iff.mpr ?_
  rw [hsum.tsum_eq_zero_add, piSeq_zero]
  have htail : ∑' n : ℕ, piSeq (n + 1) = 2 * tailSumExp3Sq := by
    have heq : (fun n : ℕ ↦ piSeq (n + 1)) =
        fun n : ℕ ↦ 2 * Real.exp (-3 * ((pnatSuccEquiv n : ℕ+) : ℝ) ^ 2) :=
      funext fun n ↦ by simpa using pnatSuccEquiv_dSeq_piSeq 0 n
    rw [heq, tsum_mul_left, pnatSuccEquiv.tsum_eq (fun j : ℕ+ ↦ Real.exp (-3 * (j : ℝ) ^ 2))]
    rfl
  have h0 : (u 0) ^ 2 = 1 - 2 * tailSumExp3Sq := by
    rw [u_apply, uSeq, ite_eq_left rfl,
      Real.sq_sqrt (sub_nonneg.mpr two_mul_tailSumExp3Sq_lt_one.le)]
  rw [htail, h0]
  ring

theorem summable_dSeq_mul_piSeq : Summable fun j : ℕ ↦ dSeq j * piSeq j := by
  simpa using summable_dSeq_pow_mul_piSeq 1

theorem summable_dSeq_sq_mul_piSeq : Summable fun j : ℕ ↦ (dSeq j) ^ 2 * piSeq j :=
  summable_dSeq_pow_mul_piSeq 2

theorem kappaU_eq_tsum_dSeq_mul_piSeq : kappaU = ∑' j : ℕ, dSeq j * piSeq j := by
  rw [kappaU, lp2_inner_eq_tsum]
  have hs := lp2_summable_mul Du u
  have heven : Function.Even (fun k : ℤ ↦ Du k * u k) := fun k ↦ by
    dsimp only
    rw [Du_apply, Du_apply, dWeight_neg, u_apply, u_apply, uSeq_neg]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs, summable_dSeq_mul_piSeq.tsum_eq_zero_add,
    Du_apply, dWeight_zero, one_mul, dSeq_zero, one_mul, piSeq_zero, ← sq, nsmul_eq_mul,
    Nat.cast_ofNat]
  congr 1
  rw [← tsum_mul_left, ← pnatSuccEquiv.tsum_eq (fun j : ℕ+ ↦ 2 * (Du (j : ℤ) * u (j : ℤ)))]
  refine tsum_congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [dSeq_of_ne_zero (Nat.succ_ne_zero n), piSeq_of_ne_zero (Nat.succ_ne_zero n), Du_apply,
    dWeight_nat_pos]
  have hr : ((n + 1 : ℕ) : ℝ) = ((pnatSuccEquiv n : ℕ+) : ℝ) := by simp
  have hz : ((n + 1 : ℕ) : ℤ) = ((pnatSuccEquiv n : ℕ+) : ℤ) := by simp
  rw [hr, hz]
  ring

theorem inner_u_p (j : ℕ) : ⟪u, p j⟫_ℝ = Real.sqrt (piSeq j) := by
  by_cases hj : j = 0
  · subst hj
    rw [inner_p_zero_right, piSeq_zero, Real.sqrt_sq (u_coord_pos 0).le]
  · rw [inner_p_right_of_ne_zero hj, piSeq_of_ne_zero hj,
      show u (-(j : ℤ)) = u (j : ℤ) from uSeq_neg (j : ℤ), ← two_mul]
    calc (Real.sqrt 2)⁻¹ * (2 * u (j : ℤ))
        = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) * u (j : ℤ) := by
          rw [Real.mul_self_sqrt (by norm_num)]; ring
      _ = Real.sqrt 2 * u (j : ℤ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
      _ = Real.sqrt (2 * (u (j : ℤ)) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (u_coord_pos (j : ℤ)).le]

theorem inner_Du_p (j : ℕ) : ⟪Du, p j⟫_ℝ = dSeq j * Real.sqrt (piSeq j) := by
  have h := D_op_isFormalAdjoint ⟨u, u_mem_D_op_domain⟩ ⟨p j, p_mem_D_op_domain j⟩
  change ⟪Du, p j⟫_ℝ = ⟪u, D_op ⟨p j, p_mem_D_op_domain j⟩⟫_ℝ at h
  rw [h, D_op_p j, real_inner_smul_right, inner_u_p j]

end VectorU

/-! ### 2. The Reference Generator $A_0$ and Reference Semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$ -/

section ReferenceOperator

/-- The rank-one perturbation $K = \frac{D u \otimes D u}{\langle D u, u \rangle}$. -/
def K_op : l2Z →L[ℝ] l2Z := kappaU⁻¹ • rankOneOp Du Du

theorem K_op_apply (x : l2Z) : K_op x = (kappaU⁻¹ * ⟪Du, x⟫_ℝ) • Du := by
  rw [K_op, smul_apply, rankOneOp_apply, smul_smul]

theorem isSelfAdjoint_K_op : IsSelfAdjoint K_op := by
  rw [K_op, ContinuousLinearMap.isSelfAdjoint_iff', map_smul, adjoint_rankOneOp]

theorem isPositiveOp_K_op : IsPositiveOp K_op :=
  (isPositiveOp_rankOneOp_self Du_nonneg).smul (inv_nonneg.mpr kappaU_pos.le)

theorem isCompactOperator_K_op : IsCompactOperator K_op := by
  rw [K_op]
  change IsCompactOperator (kappaU⁻¹ • ⇑(rankOneOp Du Du))
  exact (isCompactOperator_rankOneOp Du Du).smul _

theorem K_op_apply_mem_Heven (x : l2Z) : K_op x ∈ Heven := by
  rw [K_op_apply]
  exact Heven.smul_mem _ Du_mem_Heven

theorem K_op_apply_eq_zero_of_mem_Hodd {x : l2Z} (hx : x ∈ Hodd) : K_op x = 0 := by
  rw [K_op_apply, orthogonal_Heven_Hodd Du_mem_Heven hx, mul_zero, zero_smul]

/-- The reference generator $A_0 = -D + K$ with domain $\mathrm{dom}(D)$. -/
def A0 : l2Z →ₗ.[ℝ] l2Z := (K_op : l2Z →ₗ[ℝ] l2Z) +ᵥ (-D_op)

theorem A0_domain : A0.domain = D_op.domain := rfl

theorem A0_apply (x : A0.domain) : A0 x = K_op (x : l2Z) - D_op ⟨x, x.2⟩ := by
  change ((K_op : l2Z →ₗ[ℝ] l2Z) +ᵥ (-D_op)) ⟨(x : l2Z), x.2⟩ = _
  rw [LinearPMap.vadd_apply, LinearPMap.neg_apply, sub_eq_add_neg]
  rfl

theorem A0_u : A0 ⟨u, u_mem_D_op_domain⟩ = 0 := by
  rw [A0_apply, K_op_apply]
  change (kappaU⁻¹ * ⟪Du, u⟫_ℝ) • Du - Du = 0
  rw [← kappaU, inv_mul_cancel₀ kappaU_pos.ne', one_smul, sub_self]

theorem isSelfAdjoint_A0 : IsSelfAdjoint A0 :=
  LinearPMap.isSelfAdjoint_perturb_bounded isSelfAdjoint_neg_D_op isSelfAdjoint_K_op

private def sqrtD (y : D_op.domain) : l2Z where
  val k := Real.sqrt (dWeight k) * (y : l2Z) k
  property := by
    have hy : Summable fun k : ℤ ↦ (dWeight k * (y : l2Z) k) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
        ((mem_D_op_domain_iff (y : l2Z)).mp y.2).summable (by norm_num)
    have hs : Summable fun k : ℤ ↦ (Real.sqrt (dWeight k) * (y : l2Z) k) ^ 2 := by
      refine hy.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (dWeight_pos k).le]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_dWeight k) (by norm_num))
        (sq_nonneg _)
    have hnorm : Summable fun k : ℤ ↦
        ‖Real.sqrt (dWeight k) * (y : l2Z) k‖ ^ (2 : ℝ≥0∞).toReal := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
    exact memℓp_gen hnorm

private theorem sqrtD_inner (y z : D_op.domain) :
    ⟪sqrtD y, sqrtD z⟫_ℝ = ⟪D_op y, (z : l2Z)⟫_ℝ := by
  rw [lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [D_op_apply_apply]
  change Real.sqrt (dWeight k) * (y : l2Z) k * (Real.sqrt (dWeight k) * (z : l2Z) k) =
    dWeight k * (y : l2Z) k * (z : l2Z) k
  calc Real.sqrt (dWeight k) * (y : l2Z) k * (Real.sqrt (dWeight k) * (z : l2Z) k)
      = (Real.sqrt (dWeight k) * Real.sqrt (dWeight k)) * (y : l2Z) k * (z : l2Z) k := by ring
    _ = dWeight k * (y : l2Z) k * (z : l2Z) k := by rw [Real.mul_self_sqrt (dWeight_pos k).le]

private theorem sqrtD_norm_sq (y : D_op.domain) : ‖sqrtD y‖ ^ 2 = ⟪D_op y, (y : l2Z)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sqrtD_inner]

theorem A0_inner_nonpos (x : A0.domain) : ⟪A0 x, (x : l2Z)⟫_ℝ ≤ 0 := by
  let xD : D_op.domain := ⟨(x : l2Z), x.2⟩
  rw [A0_apply, inner_sub_left, K_op_apply, real_inner_smul_left]
  have hsq : ⟪sqrtD ⟨u, u_mem_D_op_domain⟩, sqrtD xD⟫_ℝ ^ 2 ≤
      ‖sqrtD ⟨u, u_mem_D_op_domain⟩‖ ^ 2 * ‖sqrtD xD‖ ^ 2 := by
    have habs := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (sqrtD ⟨u, u_mem_D_op_domain⟩) (sqrtD xD)) 2
    simpa only [sq_abs, mul_pow] using habs
  rw [sqrtD_inner, sqrtD_norm_sq, sqrtD_norm_sq] at hsq
  have hle : kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ ^ 2 ≤ ⟪D_op xD, (x : l2Z)⟫_ℝ :=
    (inv_mul_le_iff₀ kappaU_pos).mpr hsq
  linarith [show kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ * ⟪Du, (x : l2Z)⟫_ℝ =
    kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ ^ 2 by ring]

theorem A0_apply_eq_zero_iff (x : A0.domain) : A0 x = 0 ↔ ∃ c : ℝ, (x : l2Z) = c • u := by
  constructor
  · intro hx
    let xD : D_op.domain := ⟨(x : l2Z), x.2⟩
    have h0 : ⟪A0 x, (x : l2Z)⟫_ℝ = 0 := by rw [hx, inner_zero_left]
    rw [A0_apply, inner_sub_left, K_op_apply, real_inner_smul_left] at h0
    let a : l2Z := sqrtD ⟨u, u_mem_D_op_domain⟩
    let b : l2Z := sqrtD xD
    have ha_norm : ‖a‖ ^ 2 = kappaU := sqrtD_norm_sq ⟨u, u_mem_D_op_domain⟩
    have hb_norm : ‖b‖ ^ 2 = ⟪D_op xD, (x : l2Z)⟫_ℝ := sqrtD_norm_sq xD
    have hab : ⟪a, b⟫_ℝ = ⟪Du, (x : l2Z)⟫_ℝ := sqrtD_inner ⟨u, u_mem_D_op_domain⟩ xD
    have hab' : ⟪b, a⟫_ℝ = ⟪Du, (x : l2Z)⟫_ℝ := by rw [real_inner_comm]; exact hab
    have hmul : kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ ^ 2 = ⟪D_op xD, (x : l2Z)⟫_ℝ := by
      linarith [show kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ * ⟪Du, (x : l2Z)⟫_ℝ =
        kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ ^ 2 by ring]
    have heq : ⟪Du, (x : l2Z)⟫_ℝ ^ 2 = kappaU * ⟪D_op xD, (x : l2Z)⟫_ℝ := by
      rw [← hmul]
      field_simp [kappaU_pos.ne']
    have hdiff_sq : ‖‖a‖ ^ 2 • b - ⟪a, b⟫_ℝ • a‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right]
      simp only [mul_pow, sq_abs]
      rw [ha_norm, hb_norm, hab, hab']
      nlinarith
    have hvec : ‖a‖ ^ 2 • b - ⟪a, b⟫_ℝ • a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    refine ⟨kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ, ?_⟩
    ext k
    have hk := congrArg (fun z : l2Z ↦ z k) hvec
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, ha_norm, hab] at hk
    have hk' : Real.sqrt (dWeight k) * (kappaU * (x : l2Z) k - ⟪Du, (x : l2Z)⟫_ℝ * u k) = 0 := by
      change kappaU * (Real.sqrt (dWeight k) * (x : l2Z) k) -
        ⟪Du, (x : l2Z)⟫_ℝ * (Real.sqrt (dWeight k) * u k) = 0 at hk
      linarith
    have hlin := sub_eq_zero.mp
      ((mul_eq_zero.mp hk').resolve_left (Real.sqrt_pos.mpr (dWeight_pos k)).ne')
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    calc (x : l2Z) k = kappaU⁻¹ * (kappaU * (x : l2Z) k) := by
          rw [← mul_assoc, inv_mul_cancel₀ kappaU_pos.ne', one_mul]
      _ = kappaU⁻¹ * ⟪Du, (x : l2Z)⟫_ℝ * u k := by rw [hlin]; ring
  · rintro ⟨c, hc⟩
    rw [show x = c • ⟨u, u_mem_D_op_domain⟩ from Subtype.ext hc, A0.map_smul, A0_u, smul_zero]

theorem hasCompactResolvent_A0 : A0.HasCompactResolvent := by
  have hmdis : IsMDissipative (-D_op) := by
    rw [neg_D_op_eq_generator]
    exact S_negD_isMDissipative_generator
  exact hasCompactResolvent_vadd_of_isMDissipative hmdis
    (LinearPMap.hasCompactResolvent_neg_iff.mpr hasCompactResolvent_D_op) K_op

theorem isReducing_A0_Heven : A0.IsReducing Heven where
  starProjection_mem_domain {x} hx := isReducing_D_op_Heven.starProjection_mem_domain hx
  isInvariant := LinearPMap.isInvariant_iff.mpr fun x hx ↦ by
    rw [A0_apply]
    exact Heven.sub_mem (K_op_apply_mem_Heven (x : l2Z))
      (LinearPMap.isInvariant_iff.mp isReducing_D_op_Heven.isInvariant ⟨x, x.2⟩ hx)
  isInvariant_orthogonal := LinearPMap.isInvariant_iff.mpr fun x hx ↦ by
    rw [Heven_orthogonal_eq_Hodd] at hx ⊢
    rw [A0_apply, K_op_apply_eq_zero_of_mem_Hodd hx, zero_sub]
    exact Hodd.neg_mem (LinearPMap.isInvariant_iff.mp isReducing_D_op_Hodd.isInvariant ⟨x, x.2⟩ hx)

theorem isReducing_A0_Hodd : A0.IsReducing Hodd := isReducing_Hodd_of_Heven isReducing_A0_Heven

theorem A0_apply_eq_neg_D_op_of_mem_Hodd {x : A0.domain} (hx : (x : l2Z) ∈ Hodd) :
    A0 x = -D_op ⟨x, x.2⟩ := by
  rw [A0_apply, K_op_apply_eq_zero_of_mem_Hodd hx, zero_sub]

/-- Restriction of $A_0$ to $H_{\mathrm{odd}}$ coincides with the restriction of $-D$. -/
theorem A0_restrict_Hodd_eq :
    A0.restrict isReducing_A0_Hodd.isInvariant.apply_mem =
      (-D_op).restrict (fun x hx ↦ by
        rw [LinearPMap.neg_apply]
        exact Hodd.neg_mem (LinearPMap.isInvariant_iff.mp
          isReducing_D_op_Hodd.isInvariant ⟨(x : l2Z), x.2⟩ hx)) := by
  refine LinearPMap.ext ?_ fun x hxA hxD ↦ ?_
  · ext y
    simp [LinearPMap.restrict_domain, A0_domain]
  · ext1
    rw [LinearPMap.coe_restrict_apply, LinearPMap.coe_restrict_apply]
    exact A0_apply_eq_neg_D_op_of_mem_Hodd x.2

theorem A0_q (n : ℕ+) : A0 ⟨q n, q_mem_D_op_domain n⟩ = -(n : ℝ) • q n := by
  rw [A0_apply_eq_neg_D_op_of_mem_Hodd (q_mem_Hodd n), D_op_q n, neg_smul]

theorem isMDissipative_A0 : IsMDissipative A0 :=
  ⟨(isDissipative_iff_real_inner_nonpos A0).mpr A0_inner_nonpos, 1, zero_lt_one,
    isSelfAdjoint_A0.smul_sub_surjective_of_norm_le zero_lt_one
      (((isDissipative_iff_real_inner_nonpos A0).mpr A0_inner_nonpos) 1 zero_lt_one)⟩

/-- The contraction semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$ generated by $A_0$. -/
def S_A0_contraction : ContractionSemigroup l2Z :=
  isMDissipative_A0.yosidaLimitSemigroup isSelfAdjoint_A0.dense_domain

/-- The reference strongly continuous semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$. -/
def S_A0 : StronglyContinuousSemigroup l2Z := S_A0_contraction.toStronglyContinuousSemigroup

@[simp]
theorem S_A0_generator : S_A0.generator = A0 :=
  isMDissipative_A0.yosidaLimitSemigroup_generator isSelfAdjoint_A0.dense_domain

theorem S_A0_hasGrowthBound : S_A0.HasGrowthBound 0 1 := S_A0_contraction.hasGrowthBound

theorem isSelfAdjointSemigroup_S_A0 : IsSelfAdjointSemigroup S_A0 :=
  isSelfAdjointSemigroup_of_isSelfAdjoint_generator S_A0_contraction
    (by change IsSelfAdjoint S_A0.generator; rw [S_A0_generator]; exact isSelfAdjoint_A0)

theorem S_A0_generator_eq_vadd :
    S_A0.generator = (K_op : l2Z →ₗ[ℝ] l2Z) +ᵥ S_negD.toStronglyContinuousSemigroup.generator := by
  rw [S_A0_generator, A0, neg_D_op_eq_generator]

/-- `0` lies in the real spectrum of `A0` (with eigenvector `u`). -/
theorem zero_mem_spectrum_A0 : (0 : ℝ) ∈ A0.spectrum := by
  rw [LinearPMap.mem_spectrum_iff]
  intro h0
  have hu0 := LinearPMap.eq_zero_of_apply_eq_smul h0 ⟨u, u_mem_D_op_domain⟩
    (by simpa only [zero_smul] using A0_u)
  exact u_pos.ne' (congrArg Subtype.val hu0)

/-- The spectral bound $s(A_0)$ equals $0$. -/
theorem spectralBound_A0 : spectralBound A0 = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← S_A0_generator]
    exact S_A0.spectralBound_generator_le_growthBound.trans S_A0_contraction.growthBound_nonpos
  · simpa only [EReal.coe_zero] using le_spectralBound_of_mem_spectrum zero_mem_spectrum_A0

/-- Properties of the reference operator $A_0$. -/
theorem proposition_properties_of_a0 :
    IsSelfAdjoint A0 ∧ (∀ x : A0.domain, ⟪A0 x, (x : l2Z)⟫_ℝ ≤ 0) ∧
      spectralBound A0 = 0 ∧ (0 : ℝ) ∈ A0.spectrum ∧
      (∀ x : A0.domain, A0 x = 0 ↔ ∃ c : ℝ, (x : l2Z) = c • u) ∧ A0.HasCompactResolvent ∧
      A0.IsReducing Heven ∧ A0.IsReducing Hodd ∧
      (∀ x : A0.domain, (x : l2Z) ∈ Hodd → A0 x = -D_op ⟨x, x.2⟩) :=
  ⟨isSelfAdjoint_A0, A0_inner_nonpos, spectralBound_A0, zero_mem_spectrum_A0, A0_apply_eq_zero_iff,
    hasCompactResolvent_A0, isReducing_A0_Heven, isReducing_A0_Hodd,
    fun _ hx ↦ A0_apply_eq_neg_D_op_of_mem_Hodd hx⟩

private theorem A0_resolvent_pos_and_Heven {mu : ℝ} (hmu : ‖K_op‖ < mu) :
    (∀ x : l2Z, 0 ≤ x → 0 ≤ LinearPMap.resolvent A0 mu x) ∧
      (∀ x : l2Z, x ∈ Heven → LinearPMap.resolvent A0 mu x ∈ Heven) := by
  have hmu0 : 0 < mu := lt_of_le_of_lt (norm_nonneg K_op) hmu
  have hmem_D : mu ∈ (-D_op).resolventSet := by
    rw [neg_D_op_eq_generator]
    exact S_negD.toStronglyContinuousSemigroup.mem_resolventSet_generator
      S_negD_hasGrowthBound hmu0
  let R_D : l2Z →L[ℝ] l2Z := (-D_op).resolvent mu
  have hR_D_eq : R_D = S_negD.toStronglyContinuousSemigroup.generator.resolvent mu := by
    dsimp only [R_D]
    rw [neg_D_op_eq_generator]
  have hR_D_apply : ∀ (x : l2Z) (k : ℤ), R_D x k = (mu + dWeight k)⁻¹ * x k := fun x k ↦ by
    rw [hR_D_eq, S_negD.toStronglyContinuousSemigroup.generator_resolvent_eq
      S_negD_hasGrowthBound hmu0,
      ← ContractionSemigroup.resolvent_eq_stronglyContinuousSemigroup_resolvent]
    exact S_negD_resolvent_apply_apply hmu0 x k
  have hR_D_norm : ‖R_D‖ ≤ mu⁻¹ := by
    rw [hR_D_eq]
    exact S_negD_isMDissipative_generator.norm_resolvent_le hmu0
  let T : l2Z →L[ℝ] l2Z := K_op * R_D
  have hT_norm : ‖T‖ < 1 := by
    calc ‖T‖ ≤ ‖K_op‖ * ‖R_D‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖K_op‖ * mu⁻¹ := mul_le_mul_of_nonneg_left hR_D_norm (norm_nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv, div_lt_one hmu0]; exact hmu
  have hres := ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one K_op hmem_D
    hT_norm
  have hA0_res : LinearPMap.resolvent A0 mu = R_D * Ring.inverse (1 - T) := by
    rw [A0, LinearPMap.resolvent_eq_of_isResolventAt hres]
  have hhas : HasSum (fun n : ℕ ↦ R_D * T ^ n) (R_D * Ring.inverse (1 - T)) :=
    HasSum.mul_left R_D (hasSum_geom_series_inverse T hT_norm)
  have hR_D_pos : ∀ x : l2Z, 0 ≤ x → 0 ≤ R_D x := fun x hx k ↦ by
    change 0 ≤ R_D x k
    rw [hR_D_apply]
    exact mul_nonneg (inv_nonneg.mpr (by linarith [dWeight_pos k])) (lp.nonneg_iff.mp hx k)
  have hR_D_Heven : ∀ x : l2Z, x ∈ Heven → R_D x ∈ Heven := fun x hx k ↦ by
    rw [hR_D_apply, hR_D_apply, dWeight_neg, hx k]
  have hT_pow_pos : ∀ (n : ℕ) (x : l2Z), 0 ≤ x → 0 ≤ (T ^ n) x := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa [pow_zero] using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact ih (K_op (R_D x)) (isPositiveOp_K_op (hR_D_pos x hx))
  have hT_pow_Heven : ∀ (n : ℕ) (x : l2Z), x ∈ Heven → (T ^ n) x ∈ Heven := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa [pow_zero] using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact ih (K_op (R_D x)) (K_op_apply_mem_Heven _)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hA0_res]
    exact isClosed_nonneg_l2Z.mem_of_tendsto ((ContinuousLinearMap.apply ℝ l2Z x).hasSum hhas)
      (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun n _ ↦ hR_D_pos _ (hT_pow_pos n x hx))
  · rw [hA0_res]
    exact isClosed_Heven.mem_of_tendsto ((ContinuousLinearMap.apply ℝ l2Z x).hasSum hhas)
      (Eventually.of_forall fun s ↦ Heven.sum_mem fun n _ ↦ hR_D_Heven _ (hT_pow_Heven n x hx))

theorem isPositiveOp_S_A0 (t : ℝ≥0) : IsPositiveOp (S_A0 t) := by
  have hconv : Convex ℝ {x : l2Z | 0 ≤ x} := fun _ hx _ hy _ _ ha hb _ ↦ by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    exact add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  have hev : ∀ᶠ mu : ℝ in atTop,
      Set.MapsTo (mu • LinearPMap.resolvent S_A0.generator mu)
        {x : l2Z | 0 ≤ x} {x : l2Z | 0 ≤ x} := by
    filter_upwards [eventually_gt_atTop ‖K_op‖] with mu hmu x hx
    rw [S_A0_generator, smul_apply]
    exact smul_nonneg (lt_of_le_of_lt (norm_nonneg K_op) hmu).le
      ((A0_resolvent_pos_and_Heven hmu).1 x hx)
  exact S_A0.mapsTo_of_eventually_mapsTo_smul_resolvent isClosed_nonneg_l2Z hconv hev t

theorem isPositiveOp_S_A0_realOperator (t : ℝ) : IsPositiveOp (S_A0.realOperator t) := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  exact isPositiveOp_S_A0 t.toNNReal

theorem S_A0_mapsTo_Heven (t : ℝ≥0) {x : l2Z} (hx : x ∈ Heven) : S_A0 t x ∈ Heven := by
  have hev : ∀ᶠ mu : ℝ in atTop,
      Set.MapsTo (mu • LinearPMap.resolvent S_A0.generator mu)
        (Heven : Set l2Z) (Heven : Set l2Z) := by
    filter_upwards [eventually_gt_atTop ‖K_op‖] with mu hmu y hy
    rw [S_A0_generator, smul_apply]
    exact Heven.smul_mem mu ((A0_resolvent_pos_and_Heven hmu).2 y hy)
  exact S_A0.mapsTo_of_eventually_mapsTo_smul_resolvent isClosed_Heven Heven.convex hev t hx

theorem S_A0_realOperator_mapsTo_Heven (t : ℝ) {x : l2Z} (hx : x ∈ Heven) :
    S_A0.realOperator t x ∈ Heven := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  exact S_A0_mapsTo_Heven t.toNNReal hx

theorem S_A0_realOperator_apply_u {t : ℝ} (ht : 0 ≤ t) : S_A0.realOperator t u = u := by
  have hu0 : A0 ⟨u, u_mem_D_op_domain⟩ = (0 : ℝ) • u := by simpa only [zero_smul] using A0_u
  simpa using exists_realOperator_eq_exp_smul S_A0 S_A0_generator u_mem_D_op_domain hu0 ht

theorem S_A0_apply_u (t : ℝ≥0) : S_A0 t u = u := by
  simpa using S_A0_realOperator_apply_u t.coe_nonneg

theorem S_A0_realOperator_q {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    S_A0.realOperator t (q n) = Real.exp (-(n : ℝ) * t) • q n :=
  exists_realOperator_eq_exp_smul S_A0 S_A0_generator (q_mem_D_op_domain n) (A0_q n) ht

theorem S_A0_q (t : ℝ≥0) (n : ℕ+) :
    S_A0 t (q n) = Real.exp (-((n : ℝ) * (t : ℝ))) • q n := by
  simpa [mul_comm] using S_A0_realOperator_q t.coe_nonneg n

private theorem exists_pos_spectralGap_A0 :
    ∃ ω : ℝ, 0 < ω ∧
      ∀ x : A0.domain, (x : l2Z) ∈ (Submodule.span ℝ {u})ᗮ →
        ω * ‖(x : l2Z)‖ ^ 2 ≤ -⟪A0 x, (x : l2Z)⟫_ℝ := by
  let R : l2Z →L[ℝ] l2Z := LinearPMap.resolvent A0 1
  have h1 : (1 : ℝ) ∈ A0.resolventSet := isMDissipative_A0.mem_resolventSet zero_lt_one
  have hR_ker : LinearMap.ker (R : l2Z →ₗ[ℝ] l2Z) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    change R y = 0 at hy
    have hmem := LinearPMap.resolvent_mem_domain h1 y
    have hsmul : (1 : ℝ) • R y - A0 ⟨R y, hmem⟩ = y := LinearPMap.smul_sub_apply_resolvent h1 y
    have hsub0 : (⟨R y, hmem⟩ : A0.domain) = 0 := Subtype.ext hy
    rw [hsub0, hy, A0.map_zero, smul_zero, sub_zero] at hsmul
    exact hsmul.symm
  obtain ⟨s, b, nu, hb_coe, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (hasCompactResolvent_A0.isCompactOperator_resolvent h1)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_A0.isSelfAdjoint_resolvent h1 rfl))
      hR_ker
  let lam : s → ℝ := fun k ↦ 1 - (nu k)⁻¹
  have hA0_ev : ∀ k : s, ∃ hk : b k ∈ (-A0).domain, (-A0) ⟨b k, hk⟩ = (-lam k) • b k := fun k ↦ by
    have hRbk : R (b k) = nu k • b k := by
      have h := (hev k).1
      rw [Module.End.mem_eigenspace_iff] at h
      simpa [hb_coe] using h
    have hdom_bk : b k ∈ (-A0).domain := by
      rw [LinearPMap.neg_domain]
      have hsmul := A0.domain.smul_mem (nu k)⁻¹ (hRbk ▸ LinearPMap.resolvent_mem_domain h1 (b k))
      rwa [smul_smul, inv_mul_cancel₀ (hnu_ne k), one_smul] at hsmul
    refine ⟨hdom_bk, ?_⟩
    have hsmul := LinearPMap.smul_sub_apply_resolvent h1 (b k)
    have hsub : (⟨R (b k), LinearPMap.resolvent_mem_domain h1 (b k)⟩ : A0.domain) =
        nu k • ⟨b k, hdom_bk⟩ := Subtype.ext hRbk
    rw [hsub, A0.map_smul, hRbk, one_smul] at hsmul
    have hmul := congrArg ((nu k)⁻¹ • ·) hsmul
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (hnu_ne k), one_smul, one_smul] at hmul
    have hA0_eq : A0 ⟨b k, hdom_bk⟩ = lam k • b k := by
      have h1' : A0 ⟨b k, hdom_bk⟩ = b k - (nu k)⁻¹ • b k := by rw [← hmul]; abel
      simpa [lam, sub_smul] using h1'
    rw [LinearPMap.neg_apply, hA0_eq, neg_smul]
  have hform_neg : (-A0).IsFormalAdjoint (-A0) := fun x y ↦ by
    have hx : (x : l2Z) ∈ A0.domain := x.2
    have hy : (y : l2Z) ∈ A0.domain := y.2
    have hsym : ⟪A0 ⟨(x : l2Z), hx⟩, (y : l2Z)⟫_ℝ = ⟪(x : l2Z), A0 ⟨(y : l2Z), hy⟩⟫_ℝ :=
      isSelfAdjoint_A0.isFormalAdjoint ⟨x, hx⟩ ⟨y, hy⟩
    change ⟪-A0 ⟨(x : l2Z), hx⟩, (y : l2Z)⟫_ℝ = ⟪(x : l2Z), -A0 ⟨(y : l2Z), hy⟩⟫_ℝ
    rw [inner_neg_left, inner_neg_right, hsym]
  have hcomp_neg := LinearPMap.hasCompactResolvent_neg_iff.mpr hasCompactResolvent_A0
  obtain ⟨ω, hω, hgap⟩ := hcomp_neg.exists_pos_mul_norm_sq_le_re_inner b hform_neg hA0_ev
  refine ⟨ω, hω, fun x hx ↦ ?_⟩
  have hcond : ∀ k : s, -lam k ≤ 0 → ⟪b k, (x : l2Z)⟫_ℝ = 0 := fun k _ ↦ by
    obtain ⟨hk, hAk⟩ := hA0_ev k
    have hA0_bk : A0 ⟨b k, hk⟩ = lam k • b k := by
      simpa [LinearPMap.neg_apply] using congrArg Neg.neg hAk
    have h1 := A0_inner_nonpos ⟨b k, hk⟩
    rw [hA0_bk, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
      mul_one] at h1
    have hlam0 : lam k = 0 := by linarith
    rw [hlam0, zero_smul] at hA0_bk
    obtain ⟨c, hc⟩ := (A0_apply_eq_zero_iff ⟨b k, hk⟩).mp hA0_bk
    have hmem_span : b k ∈ Submodule.span ℝ {u} := by
      change (⟨b k, hk⟩ : A0.domain).1 ∈ Submodule.span ℝ {u}
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    exact (Submodule.mem_orthogonal _ (x : l2Z)).mp hx (b k) hmem_span
  simpa [LinearPMap.neg_apply, inner_neg_left] using hgap ⟨x, x.2⟩ hcond

/-- Spectral gap estimate: `‖S_A0 t - u ⊗ u‖ ≤ exp (-ω t)` for some `ω > 0`. -/
theorem exists_pos_norm_S_A0_sub_rankOneOp_le :
    ∃ ω : ℝ, 0 < ω ∧ ∀ t : ℝ≥0, ‖S_A0 t - rankOneOp u u‖ ≤ Real.exp (-(ω * (t : ℝ))) := by
  obtain ⟨ω, hω, hgap⟩ := exists_pos_spectralGap_A0
  let U : Submodule ℝ l2Z := (Submodule.span ℝ {u})ᗮ
  have : CompleteSpace U := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hU_inv : ∀ t : ℝ≥0, ∀ x ∈ U, S_A0 t x ∈ U := fun t x hx v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_comm,
      ← ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjointSemigroup_S_A0 t),
      ContinuousLinearMap.adjoint_inner_left, map_smul, S_A0_apply_u t, real_inner_comm]
    exact (Submodule.mem_orthogonal _ x).mp hx (c • u)
      (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  let S_U : StronglyContinuousSemigroup U := S_A0.restrict U hU_inv
  let T_U : StronglyContinuousSemigroup U := S_U.expShift (-ω)
  have hT_gen : T_U.generator = LinearPMap.subScalar S_U.generator (-ω) :=
    S_U.generator_expShift (-ω)
  have hT_dis : IsDissipative T_U.generator := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro w
    let wU : U := w.1
    have hwT : wU ∈ T_U.generator.domain := w.2
    have hwS : wU ∈ S_U.generator.domain := by rwa [hT_gen, LinearPMap.subScalar_domain] at hwT
    have hwsub : wU ∈ (LinearPMap.subScalar S_U.generator (-ω)).domain := by
      rw [LinearPMap.subScalar_domain]; exact hwS
    have hval : T_U.generator w = S_U.generator ⟨wU, hwS⟩ - (-ω) • wU := by
      rw [linearPMap_congr_apply hT_gen w.2 hwsub, LinearPMap.subScalar_apply]
    have hwR : wU ∈ (S_A0.restrict U hU_inv).domain := by rwa [← S_U.generator_domain]
    have hwA0 : (wU : l2Z) ∈ A0.domain := by
      rw [← S_A0_generator, S_A0.generator_domain]
      exact S_A0.coe_mem_domain_of_mem_restrict_domain U hU_inv hwR
    have hcoe : (S_U.generator ⟨wU, hwS⟩ : l2Z) = A0 ⟨(wU : l2Z), hwA0⟩ := by
      rw [S_A0.coe_restrict_generator_apply U hU_inv ⟨wU, hwS⟩]
      exact linearPMap_congr_apply S_A0_generator _ hwA0
    have hgap_w := hgap ⟨(wU : l2Z), hwA0⟩ wU.2
    have hinner_eq : ⟪S_U.generator ⟨wU, hwS⟩, wU⟫_ℝ = ⟪A0 ⟨(wU : l2Z), hwA0⟩, (wU : l2Z)⟫_ℝ := by
      change ⟪(S_U.generator ⟨wU, hwS⟩ : l2Z), (wU : l2Z)⟫_ℝ = _
      rw [hcoe]
    rw [hval, inner_sub_left, real_inner_smul_left, hinner_eq, real_inner_self_eq_norm_sq]
    change _ - (-ω) * ‖(wU : l2Z)‖ ^ 2 ≤ 0
    linarith
  have hT_mdis : IsMDissipative T_U.generator := by
    obtain ⟨ω₁, _, hb₁⟩ := T_U.existsGrowthBound
    exact ⟨hT_dis, max ω₁ 0 + 1, by positivity,
      T_U.smul_sub_generator_surjective hb₁ (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))⟩
  obtain ⟨C_U, hC_U⟩ := hT_mdis.exists_contractionSemigroup_generator_eq
    (by rw [T_U.generator_domain]; exact T_U.dense_domain)
  have hSU_norm : ∀ t : ℝ≥0, ‖S_U t‖ ≤ Real.exp (-(ω * (t : ℝ))) := fun t ↦ by
    have hle1 : ‖T_U t‖ ≤ 1 := by
      rw [StronglyContinuousSemigroup.eq_of_generator_eq hC_U.symm]
      exact C_U.contracting t
    have hTU_t : T_U t = Real.exp (ω * (t : ℝ)) • S_U t := by simp [T_U, S_U.expShift_apply]
    rw [hTU_t, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (-(ω * (t : ℝ)))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  refine ⟨ω, hω, fun t ↦ ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun z ↦ ?_⟩
  let w : l2Z := z - ⟪u, z⟫_ℝ • u
  have hw_mem : w ∈ U := fun v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_u, one_pow, mul_one, sub_self, mul_zero]
  have hw_norm : ‖w‖ ≤ ‖z‖ := by
    have horth : ⟪⟪u, z⟫_ℝ • u, w⟫_ℝ = 0 :=
      hw_mem (⟪u, z⟫_ℝ • u) (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hsq : ‖z‖ ^ 2 = ‖⟪u, z⟫_ℝ • u‖ ^ 2 + ‖w‖ ^ 2 := by
      have hz_eq : z = ⟪u, z⟫_ℝ • u + w := by dsimp only [w]; abel
      conv_lhs => rw [hz_eq, norm_add_sq_real, horth, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖⟪u, z⟫_ℝ • u‖, norm_nonneg w, norm_nonneg z]
  have hdiff : (S_A0 t - rankOneOp u u) z = (S_U t ⟨w, hw_mem⟩ : l2Z) := by
    have hz_eq : z = ⟪u, z⟫_ℝ • u + w := by dsimp only [w]; abel
    rw [sub_apply, rankOneOp_apply]
    nth_rw 1 [hz_eq]
    rw [map_add, map_smul, S_A0_apply_u t, add_sub_cancel_left]
    exact (S_A0.coe_restrict_apply U hU_inv t ⟨w, hw_mem⟩).symm
  rw [hdiff]
  calc ‖(S_U t ⟨w, hw_mem⟩ : l2Z)‖ ≤ ‖S_U t‖ * ‖(⟨w, hw_mem⟩ : U)‖ := (S_U t).le_opNorm _
    _ ≤ Real.exp (-(ω * (t : ℝ))) * ‖w‖ := mul_le_mul_of_nonneg_right (hSU_norm t) (norm_nonneg _)
    _ ≤ Real.exp (-(ω * (t : ℝ))) * ‖z‖ := mul_le_mul_of_nonneg_left hw_norm (Real.exp_pos _).le

theorem tendsto_S_A0_rankOneOp :
    Tendsto (fun t : ℝ ↦ S_A0.realOperator t - rankOneOp u u) atTop (𝓝 0) := by
  obtain ⟨ω, hω, hbound⟩ := exists_pos_norm_S_A0_sub_rankOneOp_le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ Real.exp (-(ω * t)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [StronglyContinuousSemigroup.realOperator_def]
    simpa [Real.coe_toNNReal t ht] using hbound t.toNNReal
  · exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hω)).congr
      fun t ↦ by simp [Function.comp_apply]

/-- Properties of the reference semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$. -/
theorem proposition_reference_semigroup :
    S_A0.generator = A0 ∧ IsSelfAdjointSemigroup S_A0 ∧ (∀ t : ℝ≥0, IsPositiveOp (S_A0 t)) ∧
      Tendsto (fun t : ℝ ↦ S_A0.realOperator t - rankOneOp u u) atTop (𝓝 0) :=
  ⟨S_A0_generator, isSelfAdjointSemigroup_S_A0, isPositiveOp_S_A0, tendsto_S_A0_rankOneOp⟩

end ReferenceOperator

end Papers.arxiv_2609_00425

end

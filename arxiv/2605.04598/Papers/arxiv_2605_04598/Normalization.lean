module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Berezowski, Artur Sowa, Jonas
   Fransson, "Two-site Bose-Hubbard hopping and Schrödinger cat states", arXiv:2605.04598 (v1),
   https://arxiv.org/abs/2605.04598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2605_04598.Eigenvectors

/-!
# Normalization, Unitary Immersion, and Recursive Eigenbasis Decomposition

This module formalizes Section IV ("Normalization and the eigenbasis", including Figure 2) of
Berezowski, Sowa, and Fransson,
*"Two-site Bose-Hubbard hopping and Schrödinger cat states"* (`arXiv:2605.04598v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04598.cScaledOp`, `Papers.arxiv_2605_04598.dScaledOp`: the scaled
  lowering operators $\hat{c}_k = (\hat{a}_2 + \hat{a}_3)/\sqrt{2k}$ and
  $\hat{d}_k = (\hat{a}_2 - \hat{a}_3)/\sqrt{2k}$, their proportionality to $\hat{c}, \hat{d}$,
  and their mapping property $\mathbb{H}^{\odot k} \to \mathbb{H}^{\odot (k-1)}$.
* `Papers.arxiv_2605_04598.revDimerBasisKet`,
  `Papers.arxiv_2605_04598.sqrt_two_k_smul_cScaledOp_apply`,
  `Papers.arxiv_2605_04598.sqrt_two_k_smul_dScaledOp_apply`: the reversed basis
  $|2^{k-\alpha} 3^\alpha\rangle$ and explicit coordinate actions of $\sqrt{2k}\,\hat{c}_k$ and
  $\sqrt{2k}\,\hat{d}_k$.
* `Papers.arxiv_2605_04598.norm_sq_cScaledOp_add_norm_sq_dScaledOp`: the normalized sum
  identity $\|\hat{c}_k |x\rangle\|^2 + \|\hat{d}_k |x\rangle\|^2 = \||x\rangle\|^2$ on
  $\mathbb{H}^{\odot k}$ for $k \ge 1$.
* `Papers.arxiv_2605_04598.cScaledMatrix`, `Papers.arxiv_2605_04598.dScaledMatrix`,
  `Papers.arxiv_2605_04598.stackedScaledMatrix`,
  `Papers.arxiv_2605_04598.stackedScaledMatrix_transpose_mul_self`,
  `Papers.arxiv_2605_04598.stackedScaledMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2605_04598.norm_sq_stackedScaledMatrix_mulVec`: the $k \times (k+1)$ matrices
  of $\hat{c}_k, \hat{d}_k$ and the $(2k) \times (k+1)$ unitary immersion block matrix.
* `Papers.arxiv_2605_04598.branchCount`, `Papers.arxiv_2605_04598.treeBranchOp`,
  `Papers.arxiv_2605_04598.treeBranchOp_eq_factorial_inv_smul`,
  `Papers.arxiv_2605_04598.inner_ket_one_treeBranchOp`,
  `Papers.arxiv_2605_04598.sum_norm_sq_treeBranchOp`: the recursive binary tree of Figure 2
  recovering orthonormal eigenbasis coefficients and conserving total squared norm.
-/

public section

namespace Papers.arxiv_2605_04598

open scoped Papers.arxiv_2605_04598 ENNReal BigOperators ComplexOrder InnerProductSpace
open Complex

/-! ## Scaled Lowering Operators $\hat{c}_k$ and $\hat{d}_k$ -/

/-- The scaled symmetric lowering operator
$\hat{c}_k = \frac{1}{\sqrt{2k}}(\hat{a}_2 + \hat{a}_3)$. -/
noncomputable def cScaledOp (k : ℕ) : Module.End ℂ FockCore :=
  ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ)⁻¹ • (annihilOp 2 + annihilOp 3)

lemma cScaledOp_def (k : ℕ) :
    cScaledOp k = ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ)⁻¹ • (annihilOp 2 + annihilOp 3) := by rfl

/-- The scaled antisymmetric lowering operator
$\hat{d}_k = \frac{1}{\sqrt{2k}}(\hat{a}_2 - \hat{a}_3)$. -/
noncomputable def dScaledOp (k : ℕ) : Module.End ℂ FockCore :=
  ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ)⁻¹ • (annihilOp 2 - annihilOp 3)

lemma dScaledOp_def (k : ℕ) :
    dScaledOp k = ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ)⁻¹ • (annihilOp 2 - annihilOp 3) := by rfl

private lemma inv_sqrt_two_mul_nat (k : ℕ) :
    ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_mul, mul_inv, mul_comm]

/-- Proportionality $\hat{c}_k = k^{-1/2} \hat{c}$. -/
theorem cScaledOp_eq_inv_sqrt_smul_cOp (k : ℕ) :
    cScaledOp k = ((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ • cOp := by
  rw [cScaledOp_def, cOp_def, smul_smul, inv_sqrt_two_mul_nat]

/-- Proportionality $\hat{d}_k = k^{-1/2} \hat{d}$. -/
theorem dScaledOp_eq_inv_sqrt_smul_dOp (k : ℕ) :
    dScaledOp k = ((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ • dOp := by
  rw [dScaledOp_def, dOp_def, smul_smul, inv_sqrt_two_mul_nat]

/-- For $k \ge 1$, $\hat{c}_k$ maps $\mathbb{H}^{\odot k}$ into $\mathbb{H}^{\odot (k-1)}$. -/
theorem cScaledOp_mapsTo_dimerSubspace {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) : cScaledOp k x ∈ dimerSubspace (k - 1) := by
  rw [cScaledOp_eq_inv_sqrt_smul_cOp, LinearMap.smul_apply]
  have hx' : x ∈ dimerSubspace ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
  exact Submodule.smul_mem _ _ (cOp_mapsTo_dimerSubspace (k - 1) hx')

/-- For $k \ge 1$, $\hat{d}_k$ maps $\mathbb{H}^{\odot k}$ into $\mathbb{H}^{\odot (k-1)}$. -/
theorem dScaledOp_mapsTo_dimerSubspace {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) : dScaledOp k x ∈ dimerSubspace (k - 1) := by
  rw [dScaledOp_eq_inv_sqrt_smul_dOp, LinearMap.smul_apply]
  have hx' : x ∈ dimerSubspace ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
  exact Submodule.smul_mem _ _ (dOp_mapsTo_dimerSubspace (k - 1) hx')

/-! ## Reversed Basis and Explicit Actions of $\hat{c}_k$ and $\hat{d}_k$ -/

/-- The reversed basis state $|2^{k-\alpha} 3^\alpha\rangle$ of $\mathbb{H}^{\odot k}$ for
$\alpha \in \{0, \dots, k\}$. -/
noncomputable def revDimerBasisKet (k : ℕ) (α : Fin (k + 1)) : FockCore :=
  dimerKet (k - α.1) α.1

lemma revDimerBasisKet_def (k : ℕ) (α : Fin (k + 1)) :
    revDimerBasisKet k α = dimerKet (k - α.1) α.1 := by rfl

/-- Relation between the reversed basis `revDimerBasisKet` and `dimerBasisKet`. -/
lemma revDimerBasisKet_eq_dimerBasisKet_rev (k : ℕ) (α : Fin (k + 1)) :
    revDimerBasisKet k α = dimerBasisKet k α.rev := by
  rw [revDimerBasisKet_def, dimerBasisKet_def]
  have h1 : α.rev.1 = k - α.1 := by simp [Fin.val_rev]
  have h2 : k - (k - α.1) = α.1 := by omega
  rw [h1, h2]

/-- Every reversed basis ket `revDimerBasisKet k α` belongs to $\mathbb{H}^{\odot k}$. -/
theorem revDimerBasisKet_mem_dimerSubspace (k : ℕ) (α : Fin (k + 1)) :
    revDimerBasisKet k α ∈ dimerSubspace k := by
  rw [revDimerBasisKet_eq_dimerBasisKet_rev]
  exact dimerBasisKet_mem_dimerSubspace k α.rev

/-- Orthonormality of the reversed basis $\{|2^{k-\alpha} 3^\alpha\rangle\}_{\alpha=0}^k$. -/
@[simp]
theorem inner_revDimerBasisKet (k : ℕ) (i j : Fin (k + 1)) :
    ⟪toHilbert (revDimerBasisKet k i), toHilbert (revDimerBasisKet k j)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [revDimerBasisKet_eq_dimerBasisKet_rev, revDimerBasisKet_eq_dimerBasisKet_rev,
    inner_dimerBasisKet]
  simp [Fin.rev_inj]

/-- Expansion of any $x \in \mathbb{H}^{\odot k}$ in the reversed orthonormal basis
$\{|2^{k-\alpha} 3^\alpha\rangle\}_{\alpha=0}^k$. -/
theorem mem_dimerSubspace_eq_sum_revDimerBasisKet (k : ℕ) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    x = ∑ α : Fin (k + 1),
      ⟪toHilbert (revDimerBasisKet k α), toHilbert x⟫_ℂ • revDimerBasisKet k α := by
  conv_lhs => rw [mem_dimerSubspace_eq_sum_dimerBasisKet k hx]
  symm
  refine Fintype.sum_equiv Fin.revPerm _ _ fun α => ?_
  simp [revDimerBasisKet_eq_dimerBasisKet_rev]

/-- Parseval identity in the reversed basis: for $x \in \mathbb{H}^{\odot k}$,
$\|x\|^2 = \sum_{\alpha=0}^k |\langle 2^{k-\alpha} 3^\alpha | x \rangle|^2$. -/
theorem norm_sq_eq_sum_revDimerBasisKet (k : ℕ) {x : FockCore} (hx : x ∈ dimerSubspace k) :
    ‖toHilbert x‖ ^ 2 =
      ∑ α : Fin (k + 1), ‖⟪toHilbert (revDimerBasisKet k α), toHilbert x⟫_ℂ‖ ^ 2 := by
  have hinner : (‖toHilbert x‖ ^ 2 : ℂ) = ⟪toHilbert x, toHilbert x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  have hrhs :
      ⟪toHilbert x, toHilbert x⟫_ℂ =
        ∑ α : Fin (k + 1),
          ((‖⟪toHilbert (revDimerBasisKet k α), toHilbert x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [mem_dimerSubspace_eq_sum_revDimerBasisKet k hx]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, inner_smul_left, inner_sum, Finset.sum_eq_single α]
    · rw [map_smul, inner_smul_right, inner_revDimerBasisKet]
      simp only [↓reduceIte, mul_one]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro β _ hβα
      rw [map_smul, inner_smul_right, inner_revDimerBasisKet]; simp [hβα.symm]
    · intro hα; exact False.elim (hα (Finset.mem_univ α))
  rw [hrhs] at hinner
  exact_mod_cast hinner

private lemma annihilOp_two_sum_revDimerBasisKet {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    annihilOp 2 x =
      ∑ α : Fin k,
        (⟪toHilbert (revDimerBasisKet k α.castSucc), toHilbert x⟫_ℂ *
            ((Real.sqrt ((k : ℝ) - (α.1 : ℝ)) : ℝ) : ℂ)) •
          revDimerBasisKet (k - 1) ⟨α.1, by omega⟩ := by
  conv_lhs => rw [mem_dimerSubspace_eq_sum_revDimerBasisKet k hx]
  rw [map_sum, Fin.sum_univ_castSucc]
  have hlast :
      annihilOp 2 (⟪toHilbert (revDimerBasisKet k (Fin.last k)), toHilbert x⟫_ℂ •
        revDimerBasisKet k (Fin.last k)) = 0 := by
    rw [map_smul, revDimerBasisKet_def, Fin.val_last, Nat.sub_self, annihilOp_two_dimerKet]; simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, revDimerBasisKet_def, annihilOp_two_dimerKet, smul_smul, revDimerBasisKet_def]
  have hsub1 : k - α.1 - 1 = k - 1 - α.1 := by omega
  have hcast : ((k - α.1 : ℕ) : ℝ) = (k : ℝ) - (α.1 : ℝ) := Nat.cast_sub (by omega)
  simp only [Fin.val_castSucc, hsub1, hcast]

private lemma annihilOp_three_sum_revDimerBasisKet {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    annihilOp 3 x =
      ∑ α : Fin k,
        (⟪toHilbert (revDimerBasisKet k α.succ), toHilbert x⟫_ℂ *
            ((Real.sqrt ((α.1 : ℝ) + 1) : ℝ) : ℂ)) •
          revDimerBasisKet (k - 1) ⟨α.1, by omega⟩ := by
  conv_lhs => rw [mem_dimerSubspace_eq_sum_revDimerBasisKet k hx]
  rw [map_sum, Fin.sum_univ_succ]
  have hzero :
      annihilOp 3 (⟪toHilbert (revDimerBasisKet k 0), toHilbert x⟫_ℂ •
        revDimerBasisKet k 0) = 0 := by
    rw [map_smul, revDimerBasisKet_def, Fin.val_zero, annihilOp_three_dimerKet]; simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, revDimerBasisKet_def, annihilOp_three_dimerKet, smul_smul, revDimerBasisKet_def]
  have hsub1 : k - (α.1 + 1) = k - 1 - α.1 := by omega
  simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hsub1]

private lemma sqrt_two_k_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) ≠ 0 := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact_mod_cast (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 2 * (k : ℝ))).ne'

/-- Explicit action of $\sqrt{2k}\,\hat{c}_k$ on $x \in \mathbb{H}^{\odot k}$ in the reversed
basis. -/
theorem sqrt_two_k_smul_cScaledOp_apply {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) • cScaledOp k x =
      ∑ α : Fin k,
        (⟪toHilbert (revDimerBasisKet k α.castSucc), toHilbert x⟫_ℂ *
            ((Real.sqrt ((k : ℝ) - (α.1 : ℝ)) : ℝ) : ℂ) +
          ⟪toHilbert (revDimerBasisKet k α.succ), toHilbert x⟫_ℂ *
            ((Real.sqrt ((α.1 : ℝ) + 1) : ℝ) : ℂ)) •
          revDimerBasisKet (k - 1) ⟨α.1, by omega⟩ := by
  rw [cScaledOp_def, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (sqrt_two_k_ne_zero hk),
    one_smul, LinearMap.add_apply, annihilOp_two_sum_revDimerBasisKet hk hx,
    annihilOp_three_sum_revDimerBasisKet hk hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => (add_smul _ _ _).symm

/-- Explicit action of $\sqrt{2k}\,\hat{d}_k$ on $x \in \mathbb{H}^{\odot k}$ in the reversed
basis. -/
theorem sqrt_two_k_smul_dScaledOp_apply {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) • dScaledOp k x =
      ∑ α : Fin k,
        (⟪toHilbert (revDimerBasisKet k α.castSucc), toHilbert x⟫_ℂ *
            ((Real.sqrt ((k : ℝ) - (α.1 : ℝ)) : ℝ) : ℂ) -
          ⟪toHilbert (revDimerBasisKet k α.succ), toHilbert x⟫_ℂ *
            ((Real.sqrt ((α.1 : ℝ) + 1) : ℝ) : ℂ)) •
          revDimerBasisKet (k - 1) ⟨α.1, by omega⟩ := by
  rw [dScaledOp_def, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (sqrt_two_k_ne_zero hk),
    one_smul, LinearMap.sub_apply, annihilOp_two_sum_revDimerBasisKet hk hx,
    annihilOp_three_sum_revDimerBasisKet hk hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ => (sub_smul _ _ _).symm

/-! ## Norm Preservation (Normalized Sum Identity) -/

private lemma norm_sq_sum_revDimerBasisKet_pred {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℂ) :
    ‖toHilbert (∑ α : Fin k, f α • revDimerBasisKet (k - 1) ⟨α.1, by omega⟩)‖ ^ 2 =
      ∑ α : Fin k, ‖f α‖ ^ 2 := by
  have hmem : (∑ α : Fin k, f α • revDimerBasisKet (k - 1) ⟨α.1, by omega⟩) ∈
      dimerSubspace (k - 1) :=
    Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (revDimerBasisKet_mem_dimerSubspace (k - 1) ⟨α.1, by omega⟩)
  rw [norm_sq_eq_sum_revDimerBasisKet (k - 1) hmem]
  have hcard : k - 1 + 1 = k := Nat.sub_add_cancel hk
  refine Fintype.sum_equiv (finCongr hcard) _ _ fun β => ?_
  congr 2
  rw [map_sum, inner_sum, Finset.sum_eq_single (finCongr hcard β)]
  · rw [map_smul, inner_smul_right, inner_revDimerBasisKet]
    have heq : β = ⟨(finCongr hcard β).1, by omega⟩ := Fin.ext (by simp)
    rw [← heq]; simp
  · intro α _ hα
    rw [map_smul, inner_smul_right, inner_revDimerBasisKet]
    have hne : β ≠ ⟨α.1, by omega⟩ := fun heq =>
      hα (Fin.ext (by simpa using congr_arg Fin.val heq.symm))
    simp [hne]
  · intro hβ; exact False.elim (hβ (Finset.mem_univ _))

private lemma norm_sq_add_add_norm_sq_sub_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := parallelogram_law_with_norm (𝕜 := ℝ) a b
  linarith

/-- Normalized sum identity on $\mathbb{H}^{\odot k}$ ($k \ge 1$):
$\|\hat{c}_k |x\rangle\|^2 + \|\hat{d}_k |x\rangle\|^2 = \||x\rangle\|^2$. -/
theorem norm_sq_cScaledOp_add_norm_sq_dScaledOp {k : ℕ} (hk : 1 ≤ k) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    ‖toHilbert (cScaledOp k x)‖ ^ 2 + ‖toHilbert (dScaledOp k x)‖ ^ 2 = ‖toHilbert x‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnorm_smul : ∀ y : FockCore,
      ‖toHilbert (((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) • y)‖ ^ 2 =
        (2 * (k : ℝ)) * ‖toHilbert y‖ ^ 2 := fun y => by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by linarith)]
  have hc := congr_arg (fun v : FockCore => ‖toHilbert v‖ ^ 2)
    (sqrt_two_k_smul_cScaledOp_apply hk hx)
  have hd := congr_arg (fun v : FockCore => ‖toHilbert v‖ ^ 2)
    (sqrt_two_k_smul_dScaledOp_apply hk hx)
  rw [hnorm_smul, norm_sq_sum_revDimerBasisKet_pred hk] at hc hd
  have hsum :
      (2 * (k : ℝ)) * (‖toHilbert (cScaledOp k x)‖ ^ 2 + ‖toHilbert (dScaledOp k x)‖ ^ 2) =
        2 * ∑ α : Fin k,
          (((k : ℝ) - (α.1 : ℝ)) *
              ‖⟪toHilbert (revDimerBasisKet k α.castSucc), toHilbert x⟫_ℂ‖ ^ 2 +
            ((α.1 : ℝ) + 1) *
              ‖⟪toHilbert (revDimerBasisKet k α.succ), toHilbert x⟫_ℂ‖ ^ 2) := by
    rw [mul_add, hc, hd, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [norm_sq_add_add_norm_sq_sub_complex]
    congr 1
    have h1 : 0 ≤ (k : ℝ) - (α.1 : ℝ) := by
      have hle : (α.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt α.2)
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt (by positivity)]
    ring
  have hreidx1 :
      ∑ α : Fin k, ((k : ℝ) - (α.1 : ℝ)) *
          ‖⟪toHilbert (revDimerBasisKet k α.castSucc), toHilbert x⟫_ℂ‖ ^ 2 =
        ∑ α : Fin (k + 1), ((k : ℝ) - (α.1 : ℝ)) *
          ‖⟪toHilbert (revDimerBasisKet k α), toHilbert x⟫_ℂ‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp
  have hreidx2 :
      ∑ α : Fin k, ((α.1 : ℝ) + 1) *
          ‖⟪toHilbert (revDimerBasisKet k α.succ), toHilbert x⟫_ℂ‖ ^ 2 =
        ∑ α : Fin (k + 1), (α.1 : ℝ) *
          ‖⟪toHilbert (revDimerBasisKet k α), toHilbert x⟫_ℂ‖ ^ 2 := by
    rw [Fin.sum_univ_succ]; simp
  have hcollapse :
      ∑ α : Fin k,
          (((k : ℝ) - (α.1 : ℝ)) *
              ‖⟪toHilbert (revDimerBasisKet k α.castSucc), toHilbert x⟫_ℂ‖ ^ 2 +
            ((α.1 : ℝ) + 1) *
              ‖⟪toHilbert (revDimerBasisKet k α.succ), toHilbert x⟫_ℂ‖ ^ 2) =
        (k : ℝ) * ‖toHilbert x‖ ^ 2 := by
    rw [Finset.sum_add_distrib, hreidx1, hreidx2, ← Finset.sum_add_distrib,
      norm_sq_eq_sum_revDimerBasisKet k hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hcollapse] at hsum
  nlinarith

/-! ## $k \times (k+1)$ Matrices and $(2k) \times (k+1)$ Unitary Immersion -/

/-- The $k \times (k+1)$ real matrix representing $\hat{c}_k : \mathbb{H}^{\odot k} \to
\mathbb{H}^{\odot (k-1)}$ in the reversed bases $\{|2^{k-\alpha} 3^\alpha\rangle\}$. -/
noncomputable def cScaledMatrix (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    (Real.sqrt (2 * (k : ℝ)))⁻¹ *
      if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
      else if j.1 = i.1 + 1 then Real.sqrt ((i.1 : ℝ) + 1)
      else 0

lemma cScaledMatrix_def (k : ℕ) :
    cScaledMatrix k =
      Matrix.of fun i j =>
        (Real.sqrt (2 * (k : ℝ)))⁻¹ *
          if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
          else if j.1 = i.1 + 1 then Real.sqrt ((i.1 : ℝ) + 1)
          else 0 := by rfl

lemma cScaledMatrix_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    cScaledMatrix k i j =
      (Real.sqrt (2 * (k : ℝ)))⁻¹ *
        if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
        else if j.1 = i.1 + 1 then Real.sqrt ((i.1 : ℝ) + 1)
        else 0 := by rfl

/-- The $k \times (k+1)$ real matrix representing $\hat{d}_k : \mathbb{H}^{\odot k} \to
\mathbb{H}^{\odot (k-1)}$ in the reversed bases $\{|2^{k-\alpha} 3^\alpha\rangle\}$. -/
noncomputable def dScaledMatrix (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    (Real.sqrt (2 * (k : ℝ)))⁻¹ *
      if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
      else if j.1 = i.1 + 1 then -Real.sqrt ((i.1 : ℝ) + 1)
      else 0

lemma dScaledMatrix_def (k : ℕ) :
    dScaledMatrix k =
      Matrix.of fun i j =>
        (Real.sqrt (2 * (k : ℝ)))⁻¹ *
          if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
          else if j.1 = i.1 + 1 then -Real.sqrt ((i.1 : ℝ) + 1)
          else 0 := by rfl

lemma dScaledMatrix_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    dScaledMatrix k i j =
      (Real.sqrt (2 * (k : ℝ)))⁻¹ *
        if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
        else if j.1 = i.1 + 1 then -Real.sqrt ((i.1 : ℝ) + 1)
        else 0 := by rfl

private lemma inner_revDimerBasisKet_scaled_aux {k : ℕ} (hk : 1 ≤ k) (i : Fin k)
    (j : Fin (k + 1)) (s : ℝ) :
    ⟪toHilbert (revDimerBasisKet (k - 1) ⟨i.1, by omega⟩),
        toHilbert (∑ α : Fin k,
          (⟪toHilbert (revDimerBasisKet k α.castSucc),
              toHilbert (revDimerBasisKet k j)⟫_ℂ *
              ((Real.sqrt ((k : ℝ) - (α.1 : ℝ)) : ℝ) : ℂ) +
            (s : ℂ) * (⟪toHilbert (revDimerBasisKet k α.succ),
              toHilbert (revDimerBasisKet k j)⟫_ℂ *
              ((Real.sqrt ((α.1 : ℝ) + 1) : ℝ) : ℂ))) •
          revDimerBasisKet (k - 1) ⟨α.1, by omega⟩)⟫_ℂ =
      ((if j.1 = i.1 then Real.sqrt ((k : ℝ) - (i.1 : ℝ))
        else if j.1 = i.1 + 1 then s * Real.sqrt ((i.1 : ℝ) + 1)
        else 0 : ℝ) : ℂ) := by
  rw [map_sum, inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, inner_revDimerBasisKet]
    simp only [↓reduceIte, mul_one, inner_revDimerBasisKet]
    by_cases h1 : j.1 = i.1
    · have h1' : i.castSucc = j := Fin.ext h1.symm
      have h2' : i.succ ≠ j := fun h => by have := congr_arg Fin.val h; simp at this; omega
      simp [h1, h1', h2']
    · have h1' : i.castSucc ≠ j := fun h => h1 (congr_arg Fin.val h.symm)
      by_cases h2 : j.1 = i.1 + 1
      · have h2' : i.succ = j := Fin.ext h2.symm
        simp [h1', h2, h2']
      · have h2' : i.succ ≠ j := fun h => h2 (congr_arg Fin.val h.symm)
        simp [h1, h1', h2, h2']
  · intro α _ hαi
    rw [map_smul, inner_smul_right, inner_revDimerBasisKet]
    have hne' : (⟨i.1, by omega⟩ : Fin (k - 1 + 1)) ≠ ⟨α.1, by omega⟩ := fun h =>
      hαi (Fin.ext (congr_arg Fin.val h).symm)
    simp [hne']
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Matrix elements of $\hat{c}_k$ in the reversed orthonormal bases. -/
theorem inner_revDimerBasisKet_cScaledOp {k : ℕ} (hk : 1 ≤ k) (i : Fin k) (j : Fin (k + 1)) :
    ⟪toHilbert (revDimerBasisKet (k - 1) ⟨i.1, by omega⟩),
      toHilbert (cScaledOp k (revDimerBasisKet k j))⟫_ℂ = (cScaledMatrix k i j : ℂ) := by
  have hne : ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) ≠ 0 := sqrt_two_k_ne_zero hk
  apply mul_left_cancel₀ hne
  rw [← inner_smul_right, ← map_smul,
    sqrt_two_k_smul_cScaledOp_apply hk (revDimerBasisKet_mem_dimerSubspace k j)]
  have h := inner_revDimerBasisKet_scaled_aux hk i j 1
  simp only [one_mul, ofReal_one] at h
  rw [h, cScaledMatrix_apply, ofReal_mul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Matrix elements of $\hat{d}_k$ in the reversed orthonormal bases. -/
theorem inner_revDimerBasisKet_dScaledOp {k : ℕ} (hk : 1 ≤ k) (i : Fin k) (j : Fin (k + 1)) :
    ⟪toHilbert (revDimerBasisKet (k - 1) ⟨i.1, by omega⟩),
      toHilbert (dScaledOp k (revDimerBasisKet k j))⟫_ℂ = (dScaledMatrix k i j : ℂ) := by
  have hne : ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) ≠ 0 := sqrt_two_k_ne_zero hk
  apply mul_left_cancel₀ hne
  rw [← inner_smul_right, ← map_smul,
    sqrt_two_k_smul_dScaledOp_apply hk (revDimerBasisKet_mem_dimerSubspace k j)]
  have h := inner_revDimerBasisKet_scaled_aux hk i j (-1)
  simp only [neg_one_mul, ofReal_neg, ofReal_one, ← sub_eq_add_neg] at h
  rw [h, dScaledMatrix_apply, ofReal_mul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The $(2k) \times (k+1)$ block matrix obtained by stacking $\hat{c}_k$ on top of $\hat{d}_k$. -/
noncomputable def stackedScaledMatrix (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => Sum.elim (cScaledMatrix k) (dScaledMatrix k) i j

lemma stackedScaledMatrix_def (k : ℕ) :
    stackedScaledMatrix k =
      Matrix.of fun i j => Sum.elim (cScaledMatrix k) (dScaledMatrix k) i j := by rfl

@[simp]
lemma stackedScaledMatrix_apply_inl (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    stackedScaledMatrix k (Sum.inl i) j = cScaledMatrix k i j := by rfl

@[simp]
lemma stackedScaledMatrix_apply_inr (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    stackedScaledMatrix k (Sum.inr i) j = dScaledMatrix k i j := by rfl

private lemma cScaledMatrix_mul_add_dScaledMatrix_mul {k : ℕ} (hk : 1 ≤ k) (i : Fin k)
    (j₁ j₂ : Fin (k + 1)) :
    cScaledMatrix k i j₁ * cScaledMatrix k i j₂ +
        dScaledMatrix k i j₁ * dScaledMatrix k i j₂ =
      if j₁ = j₂ then
        if j₁.1 = i.1 then ((k : ℝ) - (i.1 : ℝ)) / (k : ℝ)
        else if j₁.1 = i.1 + 1 then ((i.1 : ℝ) + 1) / (k : ℝ)
        else 0
      else 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_sq :
      (Real.sqrt (2 * (k : ℝ)))⁻¹ * (Real.sqrt (2 * (k : ℝ)))⁻¹ = (2 * (k : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
  have h1 : 0 ≤ (k : ℝ) - (i.1 : ℝ) := by
    have hle : (i.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt i.2)
    linarith
  have h2 : 0 ≤ (i.1 : ℝ) + 1 := by positivity
  simp only [cScaledMatrix_apply, dScaledMatrix_apply]
  split_ifs with ha hb hjj
  all_goals try (exfalso; omega)
  all_goals try (subst hjj; omega)
  all_goals try ring1
  · calc
      _ = 2 * (((Real.sqrt (2 * (k : ℝ)))⁻¹ * (Real.sqrt (2 * (k : ℝ)))⁻¹) *
            (Real.sqrt ((k : ℝ) - (i.1 : ℝ)) * Real.sqrt ((k : ℝ) - (i.1 : ℝ)))) := by ring
      _ = 2 * ((2 * (k : ℝ))⁻¹ * ((k : ℝ) - (i.1 : ℝ))) := by
          rw [hinv_sq, Real.mul_self_sqrt h1]
      _ = ((k : ℝ) - (i.1 : ℝ)) / (k : ℝ) := by field_simp
  · calc
      _ = 2 * (((Real.sqrt (2 * (k : ℝ)))⁻¹ * (Real.sqrt (2 * (k : ℝ)))⁻¹) *
            (Real.sqrt ((i.1 : ℝ) + 1) * Real.sqrt ((i.1 : ℝ) + 1))) := by ring
      _ = 2 * ((2 * (k : ℝ))⁻¹ * ((i.1 : ℝ) + 1)) := by
          rw [hinv_sq, Real.mul_self_sqrt h2]
      _ = ((i.1 : ℝ) + 1) / (k : ℝ) := by field_simp

/-- Orthonormality of the columns of the $(2k) \times (k+1)$ stacked block matrix
(real unitary immersion). -/
theorem stackedScaledMatrix_transpose_mul_self (k : ℕ) (hk : 1 ≤ k) :
    (stackedScaledMatrix k).transpose * stackedScaledMatrix k = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, stackedScaledMatrix_apply_inl, stackedScaledMatrix_apply_inr]
  rw [← Finset.sum_add_distrib]
  simp_rw [cScaledMatrix_mul_add_dScaledMatrix_mul hk]
  by_cases hjj : j₁ = j₂
  · subst hjj
    simp only [↓reduceIte]
    have hsplit :
        ∀ i : Fin k,
          (if j₁.1 = i.1 then ((k : ℝ) - (i.1 : ℝ)) / (k : ℝ)
            else if j₁.1 = i.1 + 1 then ((i.1 : ℝ) + 1) / (k : ℝ) else 0) =
          (if j₁.1 = i.1 then ((k : ℝ) - (i.1 : ℝ)) / (k : ℝ) else 0) +
            (if j₁.1 = i.1 + 1 then ((i.1 : ℝ) + 1) / (k : ℝ) else 0) := fun i => by
      by_cases h1 : j₁.1 = i.1 <;> simp [h1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hsum1 :
        (∑ i : Fin k, if j₁.1 = i.1 then ((k : ℝ) - (i.1 : ℝ)) / (k : ℝ) else 0) =
          ((k : ℝ) - (j₁.1 : ℝ)) / (k : ℝ) := by
      by_cases hlt : j₁.1 < k
      · rw [Finset.sum_eq_single ⟨j₁.1, hlt⟩]
        · simp
        · intro i _ hi; simp [show j₁.1 ≠ i.1 from fun h => hi (Fin.ext h.symm)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have heq : j₁.1 = k := by omega
        rw [heq, sub_self, zero_div]
        exact Finset.sum_eq_zero fun i _ => by simp [show k ≠ i.1 by omega]
    have hsum2 :
        (∑ i : Fin k, if j₁.1 = i.1 + 1 then ((i.1 : ℝ) + 1) / (k : ℝ) else 0) =
          (j₁.1 : ℝ) / (k : ℝ) := by
      by_cases hpos : 0 < j₁.1
      · rw [Finset.sum_eq_single ⟨j₁.1 - 1, by omega⟩]
        · have hsub : j₁.1 - 1 + 1 = j₁.1 := Nat.sub_add_cancel hpos
          have hcast : ((j₁.1 - 1 : ℕ) : ℝ) + 1 = (j₁.1 : ℝ) := by exact_mod_cast hsub
          simp [hsub, hcast]
        · intro i _ hi
          have hne : j₁.1 ≠ i.1 + 1 := fun h => hi (Fin.ext (show i.1 = j₁.1 - 1 by omega))
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have heq : j₁.1 = 0 := by omega
        rw [heq, Nat.cast_zero, zero_div]
        exact Finset.sum_eq_zero fun i _ => by simp
    rw [hsum1, hsum2, ← add_div, sub_add_cancel, div_self hk_ne]
  · simp [hjj]

/-- Complex unitary immersion identity $M^\dagger M = I_{k+1}$ for the $(2k) \times (k+1)$ stacked
block matrix. -/
theorem stackedScaledMatrix_conjTranspose_mul_self (k : ℕ) (hk : 1 ≤ k) :
    ((stackedScaledMatrix k).map Complex.ofReal).conjTranspose *
        (stackedScaledMatrix k).map Complex.ofReal = 1 := by
  ext i j
  have hreal := congr_fun (congr_fun (stackedScaledMatrix_transpose_mul_self k hk) i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_def,
    conj_ofReal, ← ofReal_mul, ← ofReal_sum, Matrix.one_apply]
  have hreal' :
      ∑ x : Fin k ⊕ Fin k, stackedScaledMatrix k x i * stackedScaledMatrix k x j =
        if i = j then (1 : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hreal
  rw [hreal']
  split_ifs <;> simp

/-- Norm-preserving isometry of the $(2k) \times (k+1)$ stacked block matrix on
$\mathbb{C}^{k+1}$ (unitary immersion). -/
theorem norm_sq_stackedScaledMatrix_mulVec (k : ℕ) (hk : 1 ≤ k) (v : Fin (k + 1) → ℂ) :
    ∑ i : Fin k ⊕ Fin k, ‖((stackedScaledMatrix k).map Complex.ofReal).mulVec v i‖ ^ 2 =
      ∑ j : Fin (k + 1), ‖v j‖ ^ 2 := by
  let M : Matrix (Fin k ⊕ Fin k) (Fin (k + 1)) ℂ := (stackedScaledMatrix k).map Complex.ofReal
  have hM : M.conjTranspose * M = 1 := stackedScaledMatrix_conjTranspose_mul_self k hk
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, ← Complex.mul_conj, star_def]
  have hdot :
      (∑ i : Fin k ⊕ Fin k, ((‖M.mulVec v i‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j : Fin (k + 1), ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm]
    calc
      ∑ i : Fin k ⊕ Fin k, star (M.mulVec v i) * M.mulVec v i
          = ∑ i : Fin k ⊕ Fin k,
              (∑ j₁ : Fin (k + 1), star (v j₁) * M.conjTranspose j₁ i) *
                ∑ j₂ : Fin (k + 1), M i j₂ * v j₂ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply,
              mul_comm]
      _ = ∑ j₁ : Fin (k + 1), ∑ j₂ : Fin (k + 1),
            star (v j₁) * ((M.conjTranspose * M) j₁ j₂) * v j₂ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j₁ : Fin (k + 1), star (v j₁) * v j₁ := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [hM, Finset.sum_eq_single j₁]
            · simp
            · intro j₂ _ hj; simp [hj.symm]
            · intro h; exact False.elim (h (Finset.mem_univ j₁))
  exact_mod_cast hdot

/-! ## Recursive Binary Tree Calculation of Eigenbasis Coefficients (Figure 2) -/

/-- Number of $\hat{c}$-branches (`true` entries) along a length-$k$ binary path. -/
def branchCount (k : ℕ) (path : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin k => path i = true).card

lemma branchCount_def (k : ℕ) (path : Fin k → Bool) :
    branchCount k path = (Finset.univ.filter fun i : Fin k => path i = true).card := by rfl

lemma branchCount_le (k : ℕ) (path : Fin k → Bool) : branchCount k path ≤ k := by
  rw [branchCount_def]
  calc
    (Finset.univ.filter fun i : Fin k => path i = true).card ≤
        (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

@[simp]
lemma branchCount_zero (path : Fin 0 → Bool) : branchCount 0 path = 0 := by
  simp [branchCount_def]

lemma branchCount_succ (k : ℕ) (path : Fin (k + 1) → Bool) :
    branchCount (k + 1) path =
      (if path 0 then 1 else 0) + branchCount k (fun i => path i.succ) := by
  simp only [branchCount_def, Finset.card_filter, Fin.sum_univ_succ]

/-- The composed descending chain operator along a binary path `path : Fin k → Bool`,
applying `cScaledOp j` (when `true`) or `dScaledOp j` (when `false`) sequentially from level $k$
down to level $1$. -/
noncomputable def treeBranchOp : (k : ℕ) → (Fin k → Bool) → Module.End ℂ FockCore
  | 0, _ => 1
  | k + 1, path =>
    treeBranchOp k (fun i => path i.succ) *
      (if path 0 then cScaledOp (k + 1) else dScaledOp (k + 1))

@[simp]
lemma treeBranchOp_zero (path : Fin 0 → Bool) : treeBranchOp 0 path = 1 := by rfl

@[simp]
lemma treeBranchOp_succ (k : ℕ) (path : Fin (k + 1) → Bool) :
    treeBranchOp (k + 1) path =
      treeBranchOp k (fun i => path i.succ) *
        (if path 0 then cScaledOp (k + 1) else dScaledOp (k + 1)) := by rfl

/-- Every length-$k$ tree branch maps $\mathbb{H}^{\odot k}$ into $\mathbb{H}^{\odot 0}$. -/
theorem treeBranchOp_mapsTo_dimerSubspace (k : ℕ) (path : Fin k → Bool) {x : FockCore}
    (hx : x ∈ dimerSubspace k) : treeBranchOp k path x ∈ dimerSubspace 0 := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [treeBranchOp_succ, mul_apply_eq_comp]
    apply ih
    split_ifs
    · simpa using cScaledOp_mapsTo_dimerSubspace (Nat.succ_pos k) hx
    · simpa using dScaledOp_mapsTo_dimerSubspace (Nat.succ_pos k) hx

/-- Closed form of the tree branch operator:
$\mathrm{treeBranchOp}\; k\; \mathrm{path} = \frac{1}{\sqrt{k!}} \hat{c}^m \hat{d}^{k-m}$,
where $m = \mathrm{branchCount}\; k\; \mathrm{path}$. -/
theorem treeBranchOp_eq_factorial_inv_smul (k : ℕ) (path : Fin k → Bool) :
    treeBranchOp k path =
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹ •
        (cOp ^ branchCount k path * dOp ^ (k - branchCount k path)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set tail : Fin k → Bool := fun i => path i.succ
    set m : ℕ := branchCount k tail
    have hm : m ≤ k := branchCount_le k tail
    have hfac :
        ((Real.sqrt ((k + 1).factorial : ℝ) : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ofReal_mul, mul_inv,
        mul_comm]
    rw [treeBranchOp_succ, ih tail, branchCount_succ]
    cases h0 : path 0 with
    | true =>
      simp only [↓reduceIte, cScaledOp_eq_inv_sqrt_smul_cOp, smul_mul_smul_comm, ← hfac]
      congr 1
      rw [add_comm 1 m, Nat.add_sub_add_right, mul_assoc,
        (Commute.pow_left cOp_dOp_mul_comm.symm (k - m)).eq, ← mul_assoc, ← pow_succ]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, dScaledOp_eq_inv_sqrt_smul_dOp,
        smul_mul_smul_comm, ← hfac]
      congr 1
      rw [mul_assoc, ← pow_succ, Nat.sub_add_comm hm]

private lemma inner_cOp_pow_right (m : ℕ) (u v : FockCore) :
    ⟪toHilbert u, toHilbert ((cOp ^ m) v)⟫_ℂ = ⟪toHilbert ((cDagOp ^ m) u), toHilbert v⟫_ℂ := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ← inner_cDagOp_left, ih, ← mul_apply_eq_comp, ← pow_succ]

private lemma inner_dOp_pow_right (r : ℕ) (u v : FockCore) :
    ⟪toHilbert u, toHilbert ((dOp ^ r) v)⟫_ℂ = ⟪toHilbert ((dDagOp ^ r) u), toHilbert v⟫_ℂ := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ← inner_dDagOp_left, ih, ← mul_apply_eq_comp, ← pow_succ]

/-- Recovery of the orthonormal eigenbasis coefficient along any binary descending branch:
$\langle 1 | \mathrm{treeBranchOp}\; k\; \mathrm{path}\; |x\rangle =
\frac{1}{\sqrt{\binom{k}{m}}} \langle e_{k,m} | x \rangle$, where $m$ is the number of
$\hat{c}$-steps in `path`. -/
theorem inner_ket_one_treeBranchOp (k : ℕ) (path : Fin k → Bool) (x : FockCore) :
    ⟪toHilbert (ket 1), toHilbert (treeBranchOp k path x)⟫_ℂ =
      ((Real.sqrt (Nat.choose k (branchCount k path) : ℝ) : ℝ) : ℂ)⁻¹ *
        ⟪toHilbert (normalizedEigenvec k (branchCount k path)), toHilbert x⟫_ℂ := by
  set m : ℕ := branchCount k path
  have hm : m ≤ k := branchCount_le k path
  rw [treeBranchOp_eq_factorial_inv_smul, LinearMap.smul_apply, map_smul, inner_smul_right,
    mul_apply_eq_comp, inner_cOp_pow_right, inner_dOp_pow_right, ← mul_apply_eq_comp,
    (Commute.pow_pow cDagOp_dDagOp_mul_comm.symm (k - m) m).eq, ← dimerKet_zero_zero,
    ← eigenvec_def]
  have hden_pos : (0 : ℝ) < (m.factorial * (k - m).factorial : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (k - m))
  have hsqrt_ne : ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hden_pos).ne'
  have heig :
      eigenvec k m =
        ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) •
          normalizedEigenvec k m := by
    rw [normalizedEigenvec_def, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
  rw [heig, map_smul, inner_smul_left, conj_ofReal, ← mul_assoc]
  congr 1
  have hchoose : (k.factorial : ℝ) =
      (Nat.choose k m : ℝ) * (m.factorial * (k - m).factorial : ℝ) := by
    have hcast : ((Nat.choose k m * m.factorial * (k - m).factorial : ℕ) : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    push_cast at hcast; linarith
  rw [hchoose, Real.sqrt_mul (by positivity), ofReal_mul, mul_inv, mul_assoc,
    inv_mul_cancel₀ hsqrt_ne, mul_one]

/-- Multiplying the leaf amplitude $\langle 1 | \mathrm{treeBranchOp}\; k\; \mathrm{path}\;
|x\rangle$ by $\sqrt{\binom{k}{m}}$ recovers the exact orthonormal eigenbasis coefficient
$\langle e_{k,m} | x \rangle$. -/
theorem sqrt_choose_mul_inner_ket_one_treeBranchOp (k : ℕ) (path : Fin k → Bool) (x : FockCore) :
    ((Real.sqrt (Nat.choose k (branchCount k path) : ℝ) : ℝ) : ℂ) *
        ⟪toHilbert (ket 1), toHilbert (treeBranchOp k path x)⟫_ℂ =
      ⟪toHilbert (normalizedEigenvec k (branchCount k path)), toHilbert x⟫_ℂ := by
  have hpos : (0 : ℝ) < (Nat.choose k (branchCount k path) : ℝ) := by
    exact_mod_cast Nat.choose_pos (branchCount_le k path)
  have hne : ((Real.sqrt (Nat.choose k (branchCount k path) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [inner_ket_one_treeBranchOp, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Explicit leaf state in $\mathbb{H}^{\odot 0} = \mathbb{C}|1\rangle$ produced by a length-$k$
binary descending branch on $x \in \mathbb{H}^{\odot k}$. -/
theorem treeBranchOp_apply_eq_smul_ket_one {k : ℕ} (path : Fin k → Bool) {x : FockCore}
    (hx : x ∈ dimerSubspace k) :
    treeBranchOp k path x =
      (((Real.sqrt (Nat.choose k (branchCount k path) : ℝ) : ℝ) : ℂ)⁻¹ *
        ⟪toHilbert (normalizedEigenvec k (branchCount k path)), toHilbert x⟫_ℂ) • ket 1 := by
  have h0 :=
    mem_dimerSubspace_eq_sum_dimerBasisKet 0 (treeBranchOp_mapsTo_dimerSubspace k path hx)
  rw [Fin.sum_univ_one] at h0
  have hb0 : dimerBasisKet 0 0 = ket 1 := by simp [dimerBasisKet_def]
  rw [hb0, inner_ket_one_treeBranchOp] at h0
  exact h0

private def finSuccFunEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun p := (p 0, fun i => p i.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv p := by ext i; refine Fin.cases (by simp) (fun j => by simp) i
  right_inv q := by rcases q with ⟨b, f⟩; ext <;> simp

/-- Exact Parseval conservation along the recursive binary tree: for
$x \in \mathbb{H}^{\odot k}$, summing $\|\mathrm{treeBranchOp}\; k\; \mathrm{path}\; |x\rangle\|^2$
over all $2^k$ paths equals $\||x\rangle\|^2$. -/
theorem sum_norm_sq_treeBranchOp (k : ℕ) {x : FockCore} (hx : x ∈ dimerSubspace k) :
    ∑ path : Fin k → Bool, ‖toHilbert (treeBranchOp k path x)‖ ^ 2 = ‖toHilbert x‖ ^ 2 := by
  induction k generalizing x with
  | zero => rw [Fintype.sum_unique]; simp
  | succ k ih =>
    have hsplit :
        ∑ path : Fin (k + 1) → Bool, ‖toHilbert (treeBranchOp (k + 1) path x)‖ ^ 2 =
          ∑ q : Bool × (Fin k → Bool),
            ‖toHilbert (treeBranchOp k q.2
              ((if q.1 then cScaledOp (k + 1) else dScaledOp (k + 1)) x))‖ ^ 2 := by
      refine Fintype.sum_equiv (finSuccFunEquiv k) _ _ fun path => ?_
      rw [treeBranchOp_succ, mul_apply_eq_comp]; rfl
    rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hc : cScaledOp (k + 1) x ∈ dimerSubspace k := by
      simpa using cScaledOp_mapsTo_dimerSubspace (Nat.succ_pos k) hx
    have hd : dScaledOp (k + 1) x ∈ dimerSubspace k := by
      simpa using dScaledOp_mapsTo_dimerSubspace (Nat.succ_pos k) hx
    rw [ih hc, ih hd]
    exact norm_sq_cScaledOp_add_norm_sq_dScaledOp (Nat.succ_pos k) hx

end Papers.arxiv_2605_04598

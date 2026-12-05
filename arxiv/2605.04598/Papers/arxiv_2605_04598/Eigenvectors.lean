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

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2605_04598.Dimer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Eigenvalues and Eigenvectors of the Two-Site Bose-Hubbard Hopping Hamiltonian

This module formalizes Section III ("Eigenvalues and eigenvectors") and the integer-spectrum
remark of Section V of Berezowski, Sowa, and Fransson,
*"Two-site Bose-Hubbard hopping and Schrödinger cat states"* (`arXiv:2605.04598v1`).

## Main declarations

* `Papers.arxiv_2605_04598.cOp`, `Papers.arxiv_2605_04598.dOp`,
  `Papers.arxiv_2605_04598.cDagOp`, `Papers.arxiv_2605_04598.dDagOp`: the rotated
  bosonic annihilation and creation operators and their canonical commutation relations.
* `Papers.arxiv_2605_04598.hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp`: the diagonal representation
  $\mathcal{H} = \hat{c}^\dagger \hat{c} - \hat{d}^\dagger \hat{d}$ (Remark 1).
* `Papers.arxiv_2605_04598.eigenvec`, `Papers.arxiv_2605_04598.hoppingH_eigenvec`:
  Theorem III.1 characterizing the eigenvectors $(\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m}
  |2^0 3^0\rangle$ and eigenvalues $-k + 2m$ of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$.
* `Papers.arxiv_2605_04598.inner_eigenvec`, `Papers.arxiv_2605_04598.norm_sq_eigenvec`,
  `Papers.arxiv_2605_04598.normalizedEigenvec`,
  `Papers.arxiv_2605_04598.mem_dimerSubspace_eq_sum_normalizedEigenvec`,
  `Papers.arxiv_2605_04598.eigenvec_characterization`: exact inner products, norms,
  orthonormal eigenbasis completeness, and eigenvector characterization on $\mathbb{H}^{\odot k}$.
* `Papers.arxiv_2605_04598.hoppingMatrix_mulVec_eigenvec`,
  `Papers.arxiv_2605_04598.spectrum_hoppingH_eq_int`,
  `Papers.arxiv_2605_04598.cascade_small_sectors`: matrix eigenvector corollary, integer
  spectrum of $\mathcal{H}$, and small-sector cascade verification for $k = 0, 1, 2, 3$.
-/

public section

namespace Papers.arxiv_2605_04598

open scoped Papers.arxiv_2605_04598 ENNReal BigOperators ComplexOrder InnerProductSpace
open Complex

/-! ## Section III: Rotated Bosonic Operators and Commutation Relations -/

private lemma mul_apply_eq_comp (A B : Module.End ℂ FockCore) (v : FockCore) :
    (A * B) v = A (B v) := rfl

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma conj_inv_sqrt_two :
    starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [map_inv₀, conj_ofReal]

/-- The symmetric rotated annihilation operator
$\hat{c} = (\hat{a}_2 + \hat{a}_3) / \sqrt{2}$. -/
noncomputable def cOp : Module.End ℂ FockCore :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (annihilOp 2 + annihilOp 3)

lemma cOp_def : cOp = ((Real.sqrt 2 : ℂ)⁻¹) • (annihilOp 2 + annihilOp 3) := by rfl

/-- The antisymmetric rotated annihilation operator
$\hat{d} = (\hat{a}_2 - \hat{a}_3) / \sqrt{2}$. -/
noncomputable def dOp : Module.End ℂ FockCore :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (annihilOp 2 - annihilOp 3)

lemma dOp_def : dOp = ((Real.sqrt 2 : ℂ)⁻¹) • (annihilOp 2 - annihilOp 3) := by rfl

/-- The symmetric rotated creation operator
$\hat{c}^\dagger = (\hat{a}_2^\dagger + \hat{a}_3^\dagger) / \sqrt{2}$. -/
noncomputable def cDagOp : Module.End ℂ FockCore :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (createOp 2 + createOp 3)

lemma cDagOp_def : cDagOp = ((Real.sqrt 2 : ℂ)⁻¹) • (createOp 2 + createOp 3) := by rfl

/-- The antisymmetric rotated creation operator
$\hat{d}^\dagger = (\hat{a}_2^\dagger - \hat{a}_3^\dagger) / \sqrt{2}$. -/
noncomputable def dDagOp : Module.End ℂ FockCore :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (createOp 2 - createOp 3)

lemma dDagOp_def : dDagOp = ((Real.sqrt 2 : ℂ)⁻¹) • (createOp 2 - createOp 3) := by rfl

/-- Formal adjoint relation between $\hat{c}^\dagger$ and $\hat{c}$ on `FockCore`. -/
theorem inner_cDagOp_left (u v : FockCore) :
    ⟪toHilbert (cDagOp u), toHilbert v⟫_ℂ = ⟪toHilbert u, toHilbert (cOp v)⟫_ℂ := by
  rw [cDagOp_def, cOp_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.add_apply, map_smul, map_smul, map_add, map_add, inner_smul_left, inner_smul_right,
    conj_inv_sqrt_two, inner_add_left, inner_add_right, inner_createOp_left, inner_createOp_left]

/-- Formal adjoint relation between $\hat{c}$ and $\hat{c}^\dagger$ on `FockCore`. -/
theorem inner_cOp_left (u v : FockCore) :
    ⟪toHilbert (cOp u), toHilbert v⟫_ℂ = ⟪toHilbert u, toHilbert (cDagOp v)⟫_ℂ := by
  rw [← inner_conj_symm (toHilbert (cOp u)) (toHilbert v), ← inner_cDagOp_left v u,
    inner_conj_symm]

/-- Formal adjoint relation between $\hat{d}^\dagger$ and $\hat{d}$ on `FockCore`. -/
theorem inner_dDagOp_left (u v : FockCore) :
    ⟪toHilbert (dDagOp u), toHilbert v⟫_ℂ = ⟪toHilbert u, toHilbert (dOp v)⟫_ℂ := by
  rw [dDagOp_def, dOp_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, map_smul, map_smul, map_sub, map_sub, inner_smul_left, inner_smul_right,
    conj_inv_sqrt_two, inner_sub_left, inner_sub_right, inner_createOp_left, inner_createOp_left]

/-- Formal adjoint relation between $\hat{d}$ and $\hat{d}^\dagger$ on `FockCore`. -/
theorem inner_dOp_left (u v : FockCore) :
    ⟪toHilbert (dOp u), toHilbert v⟫_ℂ = ⟪toHilbert u, toHilbert (dDagOp v)⟫_ℂ := by
  rw [← inner_conj_symm (toHilbert (dOp u)) (toHilbert v), ← inner_dDagOp_left v u,
    inner_conj_symm]

private lemma smul_lie_end (c : ℂ) (A B : Module.End ℂ FockCore) : ⁅c • A, B⁆ = c • ⁅A, B⁆ :=
  LinearMap.ext fun x => by
    change c • A (B x) - B (c • A x) = c • (A (B x) - B (A x)); rw [map_smul, smul_sub]

private lemma lie_smul_end (c : ℂ) (A B : Module.End ℂ FockCore) : ⁅A, c • B⁆ = c • ⁅A, B⁆ :=
  LinearMap.ext fun x => by
    change A (c • B x) - c • B (A x) = c • (A (B x) - B (A x)); rw [map_smul, smul_sub]

private lemma add_lie_end (A B C : Module.End ℂ FockCore) : ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ :=
  LinearMap.ext fun x => by
    change (A (C x) + B (C x)) - C (A x + B x) = (A (C x) - C (A x)) + (B (C x) - C (B x))
    rw [map_add]; abel

private lemma lie_add_end (A B C : Module.End ℂ FockCore) : ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ :=
  LinearMap.ext fun x => by
    change A (B x + C x) - (B (A x) + C (A x)) = (A (B x) - B (A x)) + (A (C x) - C (A x))
    rw [map_add]; abel

private lemma sub_lie_end (A B C : Module.End ℂ FockCore) : ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ :=
  LinearMap.ext fun x => by
    change (A (C x) - B (C x)) - C (A x - B x) = (A (C x) - C (A x)) - (B (C x) - C (B x))
    rw [map_sub]; abel

private lemma lie_sub_end (A B C : Module.End ℂ FockCore) : ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ :=
  LinearMap.ext fun x => by
    change A (B x - C x) - (B (A x) - C (A x)) = (A (B x) - B (A x)) - (A (C x) - C (A x))
    rw [map_sub]; abel

private lemma lie_self_end (A : Module.End ℂ FockCore) : ⁅A, A⁆ = 0 :=
  LinearMap.ext fun _ => sub_self _

private lemma lie_skew_end (A B : Module.End ℂ FockCore) : ⁅B, A⁆ = -⁅A, B⁆ :=
  LinearMap.ext fun x => by change B (A x) - A (B x) = -(A (B x) - B (A x)); abel

private lemma lie_mul_left_end (A B C : Module.End ℂ FockCore) :
    ⁅A * B, C⁆ = A * ⁅B, C⁆ + ⁅A, C⁆ * B :=
  LinearMap.ext fun x => by
    change A (B (C x)) - C (A (B x)) = A (B (C x) - C (B x)) + (A (C (B x)) - C (A (B x)))
    rw [map_sub]; abel

/-- Canonical commutation relation $[\hat{c}, \hat{d}] = 0$. -/
theorem cOp_dOp_commutator : ⁅cOp, dOp⁆ = 0 := by
  rw [cOp_def, dOp_def, smul_lie_end, lie_smul_end, add_lie_end, lie_sub_end, lie_sub_end,
    annihilOp_commutator, annihilOp_commutator, annihilOp_commutator, annihilOp_commutator]
  exact LinearMap.ext fun _ => by simp

theorem cOp_dOp_mul_comm : cOp * dOp = dOp * cOp := sub_eq_zero.mp cOp_dOp_commutator

/-- Canonical commutation relation $[\hat{c}, \hat{d}^\dagger] = 0$. -/
theorem cOp_dDagOp_commutator : ⁅cOp, dDagOp⁆ = 0 := by
  rw [cOp_def, dDagOp_def, smul_lie_end, lie_smul_end, add_lie_end, lie_sub_end, lie_sub_end,
    annihilOp_createOp_commutator 2 2, annihilOp_createOp_commutator 2 3,
    annihilOp_createOp_commutator 3 2, annihilOp_createOp_commutator 3 3]
  exact LinearMap.ext fun _ => by simp

theorem cOp_dDagOp_mul_comm : cOp * dDagOp = dDagOp * cOp := sub_eq_zero.mp cOp_dDagOp_commutator

/-- Canonical commutation relation $[\hat{d}, \hat{c}^\dagger] = 0$. -/
theorem dOp_cDagOp_commutator : ⁅dOp, cDagOp⁆ = 0 := by
  rw [dOp_def, cDagOp_def, smul_lie_end, lie_smul_end, sub_lie_end, lie_add_end, lie_add_end,
    annihilOp_createOp_commutator 2 2, annihilOp_createOp_commutator 2 3,
    annihilOp_createOp_commutator 3 2, annihilOp_createOp_commutator 3 3]
  exact LinearMap.ext fun _ => by simp

theorem dOp_cDagOp_mul_comm : dOp * cDagOp = cDagOp * dOp := sub_eq_zero.mp dOp_cDagOp_commutator

/-- Canonical commutation relation $[\hat{c}^\dagger, \hat{d}^\dagger] = 0$. -/
theorem cDagOp_dDagOp_commutator : ⁅cDagOp, dDagOp⁆ = 0 := by
  rw [cDagOp_def, dDagOp_def, smul_lie_end, lie_smul_end, add_lie_end, lie_sub_end, lie_sub_end,
    createOp_commutator, createOp_commutator, createOp_commutator, createOp_commutator]
  exact LinearMap.ext fun _ => by simp

theorem cDagOp_dDagOp_mul_comm : cDagOp * dDagOp = dDagOp * cDagOp :=
  sub_eq_zero.mp cDagOp_dDagOp_commutator

/-- Canonical commutation relation $[\hat{c}, \hat{c}^\dagger] = 1$. -/
theorem cOp_cDagOp_commutator : ⁅cOp, cDagOp⁆ = 1 := by
  rw [cOp_def, cDagOp_def, smul_lie_end, lie_smul_end, smul_smul, inv_sqrt_two_mul_self,
    add_lie_end, lie_add_end, lie_add_end,
    annihilOp_createOp_commutator 2 2, annihilOp_createOp_commutator 2 3,
    annihilOp_createOp_commutator 3 2, annihilOp_createOp_commutator 3 3]
  refine LinearMap.ext fun x => ?_
  simp only [↓reduceIte, show (2 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 2 by decide,
    LinearMap.smul_apply, LinearMap.add_apply, add_zero, zero_add]
  change (2 : ℂ)⁻¹ • (x + x) = x
  rw [← two_smul ℂ x, smul_smul]
  norm_num

/-- Canonical commutation relation $[\hat{d}, \hat{d}^\dagger] = 1$. -/
theorem dOp_dDagOp_commutator : ⁅dOp, dDagOp⁆ = 1 := by
  rw [dOp_def, dDagOp_def, smul_lie_end, lie_smul_end, smul_smul, inv_sqrt_two_mul_self,
    sub_lie_end, lie_sub_end, lie_sub_end,
    annihilOp_createOp_commutator 2 2, annihilOp_createOp_commutator 2 3,
    annihilOp_createOp_commutator 3 2, annihilOp_createOp_commutator 3 3]
  refine LinearMap.ext fun x => ?_
  simp only [↓reduceIte, show (2 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 2 by decide,
    LinearMap.smul_apply, sub_zero, zero_sub, sub_neg_eq_add]
  change (2 : ℂ)⁻¹ • (x + x) = x
  rw [← two_smul ℂ x, smul_smul]
  norm_num

/-! ## Diagonal Form of $\mathcal{H}$, Ladder Commutators, and Subspace Mapping -/

/-- Diagonal representation $\mathcal{H} = \hat{c}^\dagger \hat{c} - \hat{d}^\dagger \hat{d}$. -/
theorem hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp :
    hoppingH = cDagOp * cOp - dDagOp * dOp := by
  refine LinearMap.ext fun x => ?_
  simp only [hoppingH_def, cDagOp_def, cOp_def, dDagOp_def, dOp_def, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_smul, map_add, map_sub,
    smul_smul, inv_sqrt_two_mul_self, smul_add, smul_sub]
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  have h1 : (2 : ℂ)⁻¹ • createOp 2 (annihilOp 3 x) + (2 : ℂ)⁻¹ • createOp 2 (annihilOp 3 x) =
      createOp 2 (annihilOp 3 x) := by rw [← add_smul, hhalf, one_smul]
  have h2 : (2 : ℂ)⁻¹ • createOp 3 (annihilOp 2 x) + (2 : ℂ)⁻¹ • createOp 3 (annihilOp 2 x) =
      createOp 3 (annihilOp 2 x) := by rw [← add_smul, hhalf, one_smul]
  conv_lhs => rw [← h1, ← h2]
  abel

/-- Ladder commutator $[\mathcal{H}, \hat{d}^\dagger] = -\hat{d}^\dagger$. -/
theorem hoppingH_dDagOp_commutator : ⁅hoppingH, dDagOp⁆ = -dDagOp := by
  rw [hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp, sub_lie_end, lie_mul_left_end, lie_mul_left_end,
    cOp_dDagOp_commutator, cDagOp_dDagOp_commutator, dOp_dDagOp_commutator, lie_self_end]
  exact LinearMap.ext fun _ => by simp

/-- Ladder commutator $[\mathcal{H}, \hat{c}^\dagger] = \hat{c}^\dagger$. -/
theorem hoppingH_cDagOp_commutator : ⁅hoppingH, cDagOp⁆ = cDagOp := by
  rw [hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp, sub_lie_end, lie_mul_left_end, lie_mul_left_end,
    cOp_cDagOp_commutator, lie_self_end, dOp_cDagOp_commutator, lie_skew_end,
    cDagOp_dDagOp_commutator]
  exact LinearMap.ext fun _ => by simp

/-- Intertwining identity $\mathcal{H} \hat{d}^\dagger = \hat{d}^\dagger (\mathcal{H} - 1)$. -/
theorem hoppingH_mul_dDagOp : hoppingH * dDagOp = dDagOp * (hoppingH - 1) := by
  refine LinearMap.ext fun x => ?_
  have h := congr_arg (fun T : Module.End ℂ FockCore => T x) hoppingH_dDagOp_commutator
  change hoppingH (dDagOp x) - dDagOp (hoppingH x) = -dDagOp x at h
  change hoppingH (dDagOp x) = dDagOp (hoppingH x - x)
  rw [map_sub, sub_eq_iff_eq_add.mp h, add_comm, sub_eq_add_neg]

/-- Intertwining identity $\mathcal{H} \hat{c}^\dagger = \hat{c}^\dagger (\mathcal{H} + 1)$. -/
theorem hoppingH_mul_cDagOp : hoppingH * cDagOp = cDagOp * (hoppingH + 1) := by
  refine LinearMap.ext fun x => ?_
  have h := congr_arg (fun T : Module.End ℂ FockCore => T x) hoppingH_cDagOp_commutator
  change hoppingH (cDagOp x) - cDagOp (hoppingH x) = cDagOp x at h
  change hoppingH (cDagOp x) = cDagOp (hoppingH x + x)
  rw [map_add, sub_eq_iff_eq_add.mp h, add_comm]

private lemma createOp_two_three_mapsTo (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    createOp 2 v ∈ dimerSubspace (k + 1) ∧ createOp 3 v ∈ dimerSubspace (k + 1) := by
  rw [dimerSubspace_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨α, hα_lt⟩, rfl⟩
    have hα : α ≤ k := Nat.le_of_lt_succ hα_lt
    rw [dimerBasisKet_def, createOp_two_dimerKet, createOp_three_dimerKet]; dsimp only
    exact ⟨Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace_of_add (by omega)),
      Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace_of_add (by omega))⟩
  | zero => simp
  | add _ _ _ _ hx hy =>
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ hx.1 hy.1,
      by rw [map_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
  | smul c _ _ hx =>
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ c hx.1,
      by rw [map_smul]; exact Submodule.smul_mem _ c hx.2⟩

private lemma annihilOp_two_three_mapsTo (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace (k + 1)) :
    annihilOp 2 v ∈ dimerSubspace k ∧ annihilOp 3 v ∈ dimerSubspace k := by
  rw [dimerSubspace_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨α, hα_lt⟩, rfl⟩
    have hα : α ≤ k + 1 := Nat.le_of_lt_succ hα_lt
    rw [dimerBasisKet_def, annihilOp_two_dimerKet, annihilOp_three_dimerKet]; dsimp only
    refine ⟨?_, ?_⟩
    · by_cases h0 : 0 < α
      · exact Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace_of_add (by omega))
      · rw [show α = 0 by omega]; simp
    · by_cases hlt : α < k + 1
      · exact Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace_of_add (by omega))
      · rw [show α = k + 1 by omega]; simp
  | zero => simp
  | add _ _ _ _ hx hy =>
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ hx.1 hy.1,
      by rw [map_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
  | smul c _ _ hx =>
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ c hx.1,
      by rw [map_smul]; exact Submodule.smul_mem _ c hx.2⟩

/-- $\hat{c}^\dagger$ maps $\mathbb{H}^{\odot k}$ into $\mathbb{H}^{\odot (k+1)}$. -/
theorem cDagOp_mapsTo_dimerSubspace (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    cDagOp v ∈ dimerSubspace (k + 1) := by
  rw [cDagOp_def, LinearMap.smul_apply, LinearMap.add_apply]
  have h := createOp_two_three_mapsTo k hv
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h.1 h.2)

/-- $\hat{d}^\dagger$ maps $\mathbb{H}^{\odot k}$ into $\mathbb{H}^{\odot (k+1)}$. -/
theorem dDagOp_mapsTo_dimerSubspace (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    dDagOp v ∈ dimerSubspace (k + 1) := by
  rw [dDagOp_def, LinearMap.smul_apply, LinearMap.sub_apply]
  have h := createOp_two_three_mapsTo k hv
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h.1 h.2)

/-- $\hat{c}$ maps $\mathbb{H}^{\odot (k+1)}$ into $\mathbb{H}^{\odot k}$. -/
theorem cOp_mapsTo_dimerSubspace (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace (k + 1)) :
    cOp v ∈ dimerSubspace k := by
  rw [cOp_def, LinearMap.smul_apply, LinearMap.add_apply]
  have h := annihilOp_two_three_mapsTo k hv
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h.1 h.2)

/-- $\hat{d}$ maps $\mathbb{H}^{\odot (k+1)}$ into $\mathbb{H}^{\odot k}$. -/
theorem dOp_mapsTo_dimerSubspace (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace (k + 1)) :
    dOp v ∈ dimerSubspace k := by
  rw [dOp_def, LinearMap.smul_apply, LinearMap.sub_apply]
  have h := annihilOp_two_three_mapsTo k hv
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h.1 h.2)

@[simp]
theorem cOp_ket_one : cOp (ket 1) = 0 := by
  rw [← dimerKet_zero_zero, cOp_def, LinearMap.smul_apply, LinearMap.add_apply,
    annihilOp_two_dimerKet, annihilOp_three_dimerKet]; simp

@[simp]
theorem dOp_ket_one : dOp (ket 1) = 0 := by
  rw [← dimerKet_zero_zero, dOp_def, LinearMap.smul_apply, LinearMap.sub_apply,
    annihilOp_two_dimerKet, annihilOp_three_dimerKet]; simp

/-! ## Theorem III.1: Unnormalized Eigenvectors and Ladder Actions -/

/-- The unnormalized eigenvector $(\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m} |2^0 3^0\rangle$
of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$ for $0 \le m \le k$. -/
noncomputable def eigenvec (k m : ℕ) : FockCore :=
  (cDagOp ^ m * dDagOp ^ (k - m)) (dimerKet 0 0)

lemma eigenvec_def (k m : ℕ) :
    eigenvec k m = (cDagOp ^ m * dDagOp ^ (k - m)) (dimerKet 0 0) := by rfl

private lemma pow_mapsTo_dimerSubspace {T : Module.End ℂ FockCore}
    (hT : ∀ k {v}, v ∈ dimerSubspace k → T v ∈ dimerSubspace (k + 1)) (n k : ℕ)
    {v : FockCore} (hv : v ∈ dimerSubspace k) :
    (T ^ n) v ∈ dimerSubspace (k + n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ← add_assoc]; exact hT (k + n) ih

/-- Every eigenvector `eigenvec k m` ($m \le k$) lies in $\mathbb{H}^{\odot k}$. -/
theorem eigenvec_mem_dimerSubspace (k m : ℕ) (hm : m ≤ k) :
    eigenvec k m ∈ dimerSubspace k := by
  rw [eigenvec_def, mul_apply_eq_comp]
  have hd := pow_mapsTo_dimerSubspace dDagOp_mapsTo_dimerSubspace (k - m) 0
    (dimerKet_mem_dimerSubspace (k := 0) le_rfl)
  have hc := pow_mapsTo_dimerSubspace cDagOp_mapsTo_dimerSubspace m (0 + (k - m)) hd
  rwa [show 0 + (k - m) + m = k by omega] at hc

/-- Raising action of $\hat{c}^\dagger$ on `eigenvec k m`. -/
theorem cDagOp_eigenvec (k m : ℕ) :
    cDagOp (eigenvec k m) = eigenvec (k + 1) (m + 1) := by
  rw [eigenvec_def, eigenvec_def, Nat.add_sub_add_right, ← mul_apply_eq_comp, ← mul_assoc,
    ← pow_succ']

/-- Raising action of $\hat{d}^\dagger$ on `eigenvec k m` ($m \le k$). -/
theorem dDagOp_eigenvec (k m : ℕ) (hm : m ≤ k) :
    dDagOp (eigenvec k m) = eigenvec (k + 1) m := by
  rw [eigenvec_def, eigenvec_def, ← mul_apply_eq_comp, ← mul_assoc,
    (Commute.pow_right cDagOp_dDagOp_mul_comm.symm m).eq, mul_assoc, ← pow_succ',
    Nat.sub_add_comm hm]

/-- For every $k \in \mathbb{N}$ and $m \le k$,
$\mathcal{H} (\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m} |2^0 3^0\rangle =
(-k + 2m) (\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m} |2^0 3^0\rangle$,
proved by induction on $k$ via the $\hat{c}^\dagger$ and $\hat{d}^\dagger$ ladder relations. -/
theorem hoppingH_eigenvec (k m : ℕ) (hm : m ≤ k) :
    hoppingH (eigenvec k m) = (-(k : ℂ) + 2 * (m : ℂ)) • eigenvec k m := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    rw [eigenvec_def, Nat.sub_self, pow_zero, pow_zero, mul_one]
    change hoppingH (dimerKet 0 0) = _
    simpa using hoppingH_dimerKet 0 0 le_rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [← dDagOp_eigenvec k m hmk, ← mul_apply_eq_comp, hoppingH_mul_dDagOp,
        mul_apply_eq_comp, LinearMap.sub_apply]
      have h1 : (1 : Module.End ℂ FockCore) (eigenvec k m) = eigenvec k m := rfl
      rw [h1, ih m hmk, map_sub, map_smul,
        show (-(↑(k + 1) : ℂ) + 2 * (m : ℂ)) = (-(k : ℂ) + 2 * (m : ℂ)) - 1 by push_cast; ring,
        sub_smul (-(k : ℂ) + 2 * (m : ℂ)) 1, one_smul]
    · obtain rfl : m = k + 1 := by omega
      rw [← cDagOp_eigenvec k k, ← mul_apply_eq_comp, hoppingH_mul_cDagOp,
        mul_apply_eq_comp, LinearMap.add_apply]
      have h1 : (1 : Module.End ℂ FockCore) (eigenvec k k) = eigenvec k k := rfl
      rw [h1, ih k le_rfl, map_add, map_smul,
        show (-(↑(k + 1) : ℂ) + 2 * (↑(k + 1) : ℂ)) = (-(k : ℂ) + 2 * (k : ℂ)) + 1 by
          push_cast; ring,
        add_smul (-(k : ℂ) + 2 * (k : ℂ)) 1, one_smul]

private lemma mul_pow_of_commutator_eq_one {A B : Module.End ℂ FockCore} (h : ⁅A, B⁆ = 1)
    (m : ℕ) : A * B ^ m = B ^ m * A + (m : ℂ) • B ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hAB : A * B = B * A + 1 := sub_eq_iff_eq_add'.mp h
    calc
      A * B ^ (m + 1) = (A * B) * B ^ m := by rw [pow_succ', mul_assoc]
      _ = (B * A + 1) * B ^ m := by rw [hAB]
      _ = B * (A * B ^ m) + B ^ m := by rw [add_mul, one_mul, mul_assoc]
      _ = B * (B ^ m * A + (m : ℂ) • B ^ (m - 1)) + B ^ m := by rw [ih]
      _ = B ^ (m + 1) * A + (m : ℂ) • (B * B ^ (m - 1)) + B ^ m := by
        rw [mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ']
      _ = B ^ (m + 1) * A + ((m + 1 : ℕ) : ℂ) • B ^ m := by
        cases m with
        | zero => simp
        | succ n => simp only [Nat.add_sub_cancel, ← pow_succ']; push_cast; simp [add_smul]; abel

private lemma cOp_cDagOp_pow_dDagOp_pow (m r : ℕ) :
    cOp ((cDagOp ^ m * dDagOp ^ r) (ket 1)) =
      (m : ℂ) • (cDagOp ^ (m - 1) * dDagOp ^ r) (ket 1) := by
  rw [← mul_apply_eq_comp, ← mul_assoc, mul_pow_of_commutator_eq_one cOp_cDagOp_commutator,
    add_mul, mul_assoc, (Commute.pow_right cOp_dDagOp_mul_comm r).eq, ← mul_assoc,
    LinearMap.add_apply, mul_apply_eq_comp, cOp_ket_one, map_zero, zero_add, smul_mul_assoc,
    LinearMap.smul_apply]

private lemma dOp_cDagOp_pow_dDagOp_pow (m r : ℕ) :
    dOp ((cDagOp ^ m * dDagOp ^ r) (ket 1)) =
      (r : ℂ) • (cDagOp ^ m * dDagOp ^ (r - 1)) (ket 1) := by
  rw [← mul_apply_eq_comp, ← mul_assoc, (Commute.pow_right dOp_cDagOp_mul_comm m).eq,
    mul_assoc, mul_pow_of_commutator_eq_one dOp_dDagOp_commutator, mul_add, ← mul_assoc,
    LinearMap.add_apply, mul_apply_eq_comp, dOp_ket_one, map_zero, zero_add, mul_smul_comm,
    LinearMap.smul_apply]

/-- Lowering action of $\hat{c}$ on `eigenvec k m` ($m \le k$). -/
theorem cOp_eigenvec (k m : ℕ) (hm : m ≤ k) :
    cOp (eigenvec k m) = if m = 0 then 0 else (m : ℂ) • eigenvec (k - 1) (m - 1) := by
  rw [eigenvec_def, dimerKet_zero_zero, cOp_cDagOp_pow_dDagOp_pow]
  split_ifs with h0
  · subst h0; simp
  · rw [eigenvec_def, dimerKet_zero_zero, show k - 1 - (m - 1) = k - m by omega]

/-- Lowering action of $\hat{d}$ on `eigenvec k m` ($m \le k$). -/
theorem dOp_eigenvec (k m : ℕ) (hm : m ≤ k) :
    dOp (eigenvec k m) = if m = k then 0 else ((k - m : ℕ) : ℂ) • eigenvec (k - 1) m := by
  rw [eigenvec_def, dimerKet_zero_zero, dOp_cDagOp_pow_dDagOp_pow]
  split_ifs with hk
  · subst hk; simp
  · rw [eigenvec_def, dimerKet_zero_zero, show k - 1 - m = k - m - 1 by omega]

/-! ## Orthogonality, Exact Norms, and Orthonormal Eigenbasis -/

private lemma inner_cDagOp_pow_dDagOp_pow (m r m' r' : ℕ) :
    ⟪toHilbert ((cDagOp ^ m * dDagOp ^ r) (ket 1)),
      toHilbert ((cDagOp ^ m' * dDagOp ^ r') (ket 1))⟫_ℂ =
      if m = m' ∧ r = r' then ((m.factorial * r.factorial : ℕ) : ℂ) else 0 := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, true_and]
      induction r generalizing r' with
      | zero =>
        cases r' with
        | zero =>
          rw [pow_zero]
          change ⟪toHilbert (ket 1), toHilbert (ket 1)⟫_ℂ = _
          rw [toHilbert_ket, inner_ketHilbert]; simp
        | succ r' =>
          rw [pow_zero, pow_succ', mul_apply_eq_comp, ← inner_dOp_left]
          change ⟪toHilbert (dOp (ket 1)), _⟫_ℂ = _
          rw [dOp_ket_one, map_zero, inner_zero_left]; simp
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, inner_dDagOp_left]
        have hd : dOp ((dDagOp ^ r') (ket 1)) = (r' : ℂ) • (dDagOp ^ (r' - 1)) (ket 1) := by
          simpa using dOp_cDagOp_pow_dDagOp_pow 0 r'
        rw [hd, map_smul, inner_smul_right]
        cases r' with
        | zero => simp
        | succ r' =>
          simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
          rw [ih r']; split_ifs with h
          · subst h; rw [Nat.factorial_succ]; push_cast; ring
          · ring
    | succ m' =>
      have h1 : (cDagOp ^ 0 * dDagOp ^ r) (ket 1) = (dDagOp ^ r) (ket 1) := by simp
      rw [h1, pow_succ', mul_assoc, mul_apply_eq_comp, ← inner_cOp_left]
      have hc : cOp ((dDagOp ^ r) (ket 1)) = 0 := by simpa using cOp_cDagOp_pow_dDagOp_pow 0 r
      rw [hc, map_zero, inner_zero_left]; simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, mul_apply_eq_comp, inner_cDagOp_left, cOp_cDagOp_pow_dDagOp_pow,
      map_smul, inner_smul_right]
    cases m' with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
      rw [ih m']; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; rw [Nat.factorial_succ]; push_cast; ring
      · ring

/-- Exact inner products of the unnormalized eigenvectors `eigenvec k m`: they are mutually
orthogonal and have squared norm $m! (k - m)!$. -/
theorem inner_eigenvec (k m k' m' : ℕ) (hm : m ≤ k) (hm' : m' ≤ k') :
    ⟪toHilbert (eigenvec k m), toHilbert (eigenvec k' m')⟫_ℂ =
      if k = k' ∧ m = m' then ((m.factorial * (k - m).factorial : ℕ) : ℂ) else 0 := by
  rw [eigenvec_def, eigenvec_def, dimerKet_zero_zero, inner_cDagOp_pow_dDagOp_pow]
  have hiff : (m = m' ∧ k - m = k' - m') ↔ (k = k' ∧ m = m') := by omega
  simp [hiff]

/-- Exact squared norm $\|(\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m} |2^0 3^0\rangle\|^2 =
m! (k - m)!$. -/
theorem norm_sq_eigenvec (k m : ℕ) (hm : m ≤ k) :
    ‖toHilbert (eigenvec k m)‖ ^ 2 = (m.factorial * (k - m).factorial : ℝ) := by
  have h := inner_eigenvec k m k m hm hm
  simp only [and_self, ↓reduceIte] at h
  have hnorm : (‖toHilbert (eigenvec k m)‖ ^ 2 : ℂ) =
      ⟪toHilbert (eigenvec k m), toHilbert (eigenvec k m)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  rw [h] at hnorm; exact_mod_cast hnorm

/-- Every unnormalized eigenvector `eigenvec k m` ($m \le k$) is nonzero. -/
theorem eigenvec_ne_zero (k m : ℕ) (hm : m ≤ k) : eigenvec k m ≠ 0 := by
  intro h0
  have hsq := norm_sq_eigenvec k m hm
  rw [h0, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
  have hpos : (0 : ℝ) < (m.factorial * (k - m).factorial : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (k - m))
  linarith

/-- The normalized eigenvector
$\frac{1}{\sqrt{m!(k-m)!}} (\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m} |2^0 3^0\rangle$
of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$. -/
noncomputable def normalizedEigenvec (k m : ℕ) : FockCore :=
  ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ)⁻¹ • eigenvec k m

lemma normalizedEigenvec_def (k m : ℕ) :
    normalizedEigenvec k m =
      ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ)⁻¹ • eigenvec k m := by rfl

/-- Every normalized eigenvector `normalizedEigenvec k m` ($m \le k$) lies in
$\mathbb{H}^{\odot k}$. -/
theorem normalizedEigenvec_mem_dimerSubspace (k m : ℕ) (hm : m ≤ k) :
    normalizedEigenvec k m ∈ dimerSubspace k :=
  Submodule.smul_mem _ _ (eigenvec_mem_dimerSubspace k m hm)

/-- The family `{normalizedEigenvec k m}` ($m \le k$) is orthonormal across all sectors. -/
theorem inner_normalizedEigenvec (k m k' m' : ℕ) (hm : m ≤ k) (hm' : m' ≤ k') :
    ⟪toHilbert (normalizedEigenvec k m), toHilbert (normalizedEigenvec k' m')⟫_ℂ =
      if k = k' ∧ m = m' then 1 else 0 := by
  rw [normalizedEigenvec_def, normalizedEigenvec_def, map_smul, map_smul, inner_smul_left,
    inner_smul_right, inner_eigenvec k m k' m' hm hm']
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [map_inv₀, conj_ofReal]
    have hpos : (0 : ℝ) < (m.factorial * (k - m).factorial : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (k - m))
    have hsq : ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) =
        ((m.factorial * (k - m).factorial : ℕ) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
    rw [← mul_assoc, ← mul_inv, hsq]
    exact inv_mul_cancel₀ (by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (k - m))).ne')
  · simp

/-- Eigenvalue equation for the normalized eigenvector `normalizedEigenvec k m` ($m \le k$). -/
theorem hoppingH_normalizedEigenvec (k m : ℕ) (hm : m ≤ k) :
    hoppingH (normalizedEigenvec k m) =
      (-(k : ℂ) + 2 * (m : ℂ)) • normalizedEigenvec k m := by
  rw [normalizedEigenvec_def, map_smul, hoppingH_eigenvec k m hm, smul_comm]

private lemma inner_eq_sum_dimerBasisKet (k : ℕ) {u v : FockCore}
    (hu : u ∈ dimerSubspace k) (hv : v ∈ dimerSubspace k) :
    ⟪toHilbert u, toHilbert v⟫_ℂ =
      ∑ i : Fin (k + 1),
        starRingEnd ℂ ⟪toHilbert (dimerBasisKet k i), toHilbert u⟫_ℂ *
          ⟪toHilbert (dimerBasisKet k i), toHilbert v⟫_ℂ := by
  conv_lhs =>
    rw [mem_dimerSubspace_eq_sum_dimerBasisKet k hu, mem_dimerSubspace_eq_sum_dimerBasisKet k hv]
  rw [map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, inner_dimerBasisKet]; simp
  · intro j _ hji; rw [map_smul, inner_smul_right, inner_dimerBasisKet]; simp [hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Completeness of the orthonormal eigenbasis `{normalizedEigenvec k m}` on
$\mathbb{H}^{\odot k}$: every $v \in \mathbb{H}^{\odot k}$ expands in this eigenbasis via inner
products. -/
theorem mem_dimerSubspace_eq_sum_normalizedEigenvec (k : ℕ) {v : FockCore}
    (hv : v ∈ dimerSubspace k) :
    v = ∑ m : Fin (k + 1),
      ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ • normalizedEigenvec k m.1 := by
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun i m => ⟪toHilbert (dimerBasisKet k i), toHilbert (normalizedEigenvec k m.1)⟫_ℂ
  have hUhU : U.conjTranspose * U = 1 := by
    ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := inner_normalizedEigenvec k m.1 k n.1 (Nat.le_of_lt_succ m.2)
      (Nat.le_of_lt_succ n.2)
    rw [if_congr (show (k = k ∧ m.1 = n.1) ↔ m = n by simp [Fin.ext_iff]) rfl rfl] at hinner
    rw [← hinner, inner_eq_sum_dimerBasisKet k
      (normalizedEigenvec_mem_dimerSubspace k m.1 (Nat.le_of_lt_succ m.2))
      (normalizedEigenvec_mem_dimerSubspace k n.1 (Nat.le_of_lt_succ n.2))]
    simp [U, Matrix.conjTranspose_apply]
  have hUUh : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hUhU
  have hcoord : ∀ m : Fin (k + 1),
      ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ =
        ∑ j : Fin (k + 1),
          U.conjTranspose m j * ⟪toHilbert (dimerBasisKet k j), toHilbert v⟫_ℂ := fun m => by
    rw [inner_eq_sum_dimerBasisKet k
      (normalizedEigenvec_mem_dimerSubspace k m.1 (Nat.le_of_lt_succ m.2)) hv]
    simp [U, Matrix.conjTranspose_apply]
  calc
    v = ∑ i : Fin (k + 1), ⟪toHilbert (dimerBasisKet k i), toHilbert v⟫_ℂ • dimerBasisKet k i :=
      mem_dimerSubspace_eq_sum_dimerBasisKet k hv
    _ = ∑ i : Fin (k + 1),
          (∑ j : Fin (k + 1),
            (U * U.conjTranspose) i j * ⟪toHilbert (dimerBasisKet k j), toHilbert v⟫_ℂ) •
            dimerBasisKet k i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hUUh]; congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    _ = ∑ m : Fin (k + 1),
          ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ • normalizedEigenvec k m.1 := by
      conv_rhs =>
        arg 2; ext m
        rw [hcoord m, mem_dimerSubspace_eq_sum_dimerBasisKet k
          (normalizedEigenvec_mem_dimerSubspace k m.1 (Nat.le_of_lt_succ m.2)), Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; congr 1; simp only [U, Matrix.of_apply]; ring

/-- Characterization of eigenvectors of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$: every nonzero
eigenvector $v \in \mathbb{H}^{\odot k}$ has eigenvalue $-k + 2m$ for some
$m \in \{0, \dots, k\}$ and is a scalar multiple of `normalizedEigenvec k m`. -/
theorem eigenvec_characterization (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k)
    (hv0 : v ≠ 0) {μ : ℂ} (heig : hoppingH v = μ • v) :
    ∃ m : Fin (k + 1),
      μ = -(k : ℂ) + 2 * (m.1 : ℂ) ∧
        v = ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ • normalizedEigenvec k m.1 := by
  have hmul : ∀ m : Fin (k + 1),
      (μ - (-(k : ℂ) + 2 * (m.1 : ℂ))) *
        ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ = 0 := fun m => by
    have h1 : ⟪toHilbert (normalizedEigenvec k m.1), toHilbert (hoppingH v)⟫_ℂ =
        μ * ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ := by
      rw [heig, map_smul, inner_smul_right]
    have h2 : ⟪toHilbert (normalizedEigenvec k m.1), toHilbert (hoppingH v)⟫_ℂ =
        (-(k : ℂ) + 2 * (m.1 : ℂ)) * ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ := by
      rw [← inner_hoppingH_left, hoppingH_normalizedEigenvec k m.1 (Nat.le_of_lt_succ m.2),
        map_smul, inner_smul_left]
      congr 1; rw [map_add, map_neg, map_mul, map_natCast, map_natCast, map_ofNat]
    rw [sub_mul, ← h1, ← h2, sub_self]
  have hex : ∃ m : Fin (k + 1), ⟪toHilbert (normalizedEigenvec k m.1), toHilbert v⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall; apply hv0
    rw [mem_dimerSubspace_eq_sum_normalizedEigenvec k hv]
    exact Finset.sum_eq_zero fun m _ => by rw [hall m, zero_smul]
  rcases hex with ⟨m₀, hm₀⟩
  have hμ : μ = -(k : ℂ) + 2 * (m₀.1 : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hmul m₀)).resolve_right hm₀)
  refine ⟨m₀, hμ, ?_⟩
  conv_lhs => rw [mem_dimerSubspace_eq_sum_normalizedEigenvec k hv]
  rw [Finset.sum_eq_single m₀]
  · intro m _ hmm₀
    have hne : μ - (-(k : ℂ) + 2 * (m.1 : ℂ)) ≠ 0 := by
      rw [hμ]; intro heq
      have hsub : (m₀.1 : ℂ) - (m.1 : ℂ) = 0 :=
        (mul_eq_zero.mp (show (2 : ℂ) * ((m₀.1 : ℂ) - (m.1 : ℂ)) = 0 by
          linear_combination heq)).resolve_left (by norm_num)
      exact hmm₀ (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hsub)).symm)
    rw [(mul_eq_zero.mp (hmul m)).resolve_left hne, zero_smul]
  · intro hm₀_mem; exact False.elim (hm₀_mem (Finset.mem_univ m₀))

/-! ## Matrix Eigenvector Corollary, Integer Spectrum, and Small-Sector Cascade -/

/-- Matrix eigenvector corollary: the coordinate vector of `eigenvec k m` in the distinguished
basis $\{|2^\alpha 3^{k-\alpha}\rangle\}_{\alpha=0}^k$ is a nonzero eigenvector of
`(hoppingMatrix k).map Complex.ofReal` with eigenvalue $-k + 2m$. -/
theorem hoppingMatrix_mulVec_eigenvec (k m : ℕ) (hm : m ≤ k) :
    ((hoppingMatrix k).map Complex.ofReal).mulVec
        (fun i : Fin (k + 1) => ⟪toHilbert (dimerBasisKet k i), toHilbert (eigenvec k m)⟫_ℂ) =
      (-(k : ℂ) + 2 * (m : ℂ)) •
        (fun i : Fin (k + 1) => ⟪toHilbert (dimerBasisKet k i), toHilbert (eigenvec k m)⟫_ℂ) ∧
    (fun i : Fin (k + 1) =>
      ⟪toHilbert (dimerBasisKet k i), toHilbert (eigenvec k m)⟫_ℂ) ≠ 0 := by
  have hv : eigenvec k m ∈ dimerSubspace k := eigenvec_mem_dimerSubspace k m hm
  refine ⟨?_, ?_⟩
  · ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have h1 : ⟪toHilbert (dimerBasisKet k i), toHilbert (hoppingH (eigenvec k m))⟫_ℂ =
        (-(k : ℂ) + 2 * (m : ℂ)) *
          ⟪toHilbert (dimerBasisKet k i), toHilbert (eigenvec k m)⟫_ℂ := by
      rw [hoppingH_eigenvec k m hm, map_smul, inner_smul_right]
    rw [← h1]
    conv_rhs => rw [mem_dimerSubspace_eq_sum_dimerBasisKet k hv]
    rw [map_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, map_smul, map_smul, inner_smul_right, inner_dimerBasisKet_hoppingH,
      mul_comm]
  · intro hzero
    apply eigenvec_ne_zero k m hm
    rw [mem_dimerSubspace_eq_sum_dimerBasisKet k hv]
    exact Finset.sum_eq_zero fun i _ => by simp [congr_fun hzero i]

/-- Every integer $\alpha \in \mathbb{Z}$ occurs as an eigenvalue of $\mathcal{H}$ on some
$k$-particle sector $\mathbb{H}^{\odot k}$. -/
theorem spectrum_hoppingH_eq_int (α : ℤ) :
    ∃ k m : ℕ, m ≤ k ∧
      hoppingH (eigenvec k m) = (α : ℂ) • eigenvec k m ∧
      eigenvec k m ≠ 0 := by
  by_cases hα : 0 ≤ α
  · refine ⟨α.toNat, α.toNat, le_rfl, ?_, eigenvec_ne_zero α.toNat α.toNat le_rfl⟩
    rw [hoppingH_eigenvec α.toNat α.toNat le_rfl]; congr 1
    rw [show (α.toNat : ℂ) = (α : ℂ) by rw [← Int.cast_natCast, Int.toNat_of_nonneg hα]]; ring
  · refine ⟨(-α).toNat, 0, Nat.zero_le _, ?_, eigenvec_ne_zero (-α).toNat 0 (Nat.zero_le _)⟩
    rw [hoppingH_eigenvec (-α).toNat 0 (Nat.zero_le _)]; congr 1
    rw [show ((-α).toNat : ℂ) = -(α : ℂ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -α), Int.cast_neg]]; ring

/-- Iterative cascade verification for the small sectors $k = 0, 1, 2, 3$:
eigenvalues $\{0\}$, $\{-1, 1\}$, $\{-2, 0, 2\}$, $\{-3, -1, 1, 3\}$ together with the vertical
($\hat{d}^\dagger$) and right-edge ($\hat{c}^\dagger$) ladder recurrences. -/
theorem cascade_small_sectors :
    (hoppingH (eigenvec 0 0) = (0 : ℂ) • eigenvec 0 0) ∧
    (hoppingH (eigenvec 1 0) = (-1 : ℂ) • eigenvec 1 0 ∧
      hoppingH (eigenvec 1 1) = (1 : ℂ) • eigenvec 1 1) ∧
    (hoppingH (eigenvec 2 0) = (-2 : ℂ) • eigenvec 2 0 ∧
      hoppingH (eigenvec 2 1) = (0 : ℂ) • eigenvec 2 1 ∧
      hoppingH (eigenvec 2 2) = (2 : ℂ) • eigenvec 2 2) ∧
    (hoppingH (eigenvec 3 0) = (-3 : ℂ) • eigenvec 3 0 ∧
      hoppingH (eigenvec 3 1) = (-1 : ℂ) • eigenvec 3 1 ∧
      hoppingH (eigenvec 3 2) = (1 : ℂ) • eigenvec 3 2 ∧
      hoppingH (eigenvec 3 3) = (3 : ℂ) • eigenvec 3 3) ∧
    (∀ k m : ℕ, m ≤ k → eigenvec (k + 1) m = dDagOp (eigenvec k m)) ∧
    (∀ k : ℕ, eigenvec (k + 1) (k + 1) = cDagOp (eigenvec k k)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    fun k m hm => (dDagOp_eigenvec k m hm).symm, fun k => (cDagOp_eigenvec k k).symm⟩
  all_goals rw [hoppingH_eigenvec _ _ (by decide)]; congr 1; norm_num

end Papers.arxiv_2605_04598

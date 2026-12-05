module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.RegCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Extended Heisenberg Algebra and Equivariance of Dunkl Operators

Algebraic helper identities, permutation equivariance of Dunkl operators and the exchange
invariant `S`, and the core `S_N`-extended Heisenberg relations `[∇_i, x_j] = S_{ij}` and
`[∇_i, ∇_j] = 0` from Section 2.1 of `arXiv:2603.21325v2`.

## Main declarations

- `radPowOp_mul`, `invDiffOp_mul_coordDiff`, `permOp_swapOp`, `sum_filter_lt_eq_half`:
  Basic radial, inverse-difference, permutation, and symmetric-pair summation helpers.
- `permOp_dunklOp`, `permOp_dunklMomOp`, `permOp_exchangeSumOp`, `permOp_momSqOp`:
  Symmetric-group equivariance and centrality `[S, s_{ab}] = 0` (`\eqref{S}`).
- `commOp_dunklOp_coordOp`: `S_N`-extended Heisenberg relation `[∇_i, x_j] = S_{ij}`
  (`\eqref{Sij}`).
- `commOp_dunklOp_self_comm`, `commOp_dunklMomOp`: Commutativity `[∇_i, ∇_j] = 0` (`\eqref{Sij}`)
  and `[π_i, π_j] = 0`.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 2.1 (`\eqref{du}`, `\eqref{Sij}`) and
  `\eqref{S}`.

## Formalization notes

None in Section 2.1.
-/

namespace Papers.arxiv_2603_21325

public section

/-! ### Algebraic Helpers for Multiplication, Radial, and Permutation Operators -/

theorem mulRegOp_one (N : ℕ) : mulRegOp (1 : RegFun N) = 1 := by
  apply op_ext; intro f x hx
  rw [mulRegOp_apply, RegFun.extend_one_of_mem hx, one_mul, one_apply_eq_self]

theorem radPowOp_zero (N : ℕ) : radPowOp N 0 = 1 := by
  apply op_ext; intro f x hx
  rw [radPowOp_apply_of_mem 0 f hx, Real.rpow_zero, Complex.ofReal_one, one_mul,
    one_apply_eq_self]

theorem radPowOp_mul (N : ℕ) (α β : ℝ) :
    radPowOp N α * radPowOp N β = radPowOp N (α + β) := by
  apply op_ext; intro f x hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  rw [mul_apply_eq_comp, radPowOp_apply_of_mem α _ hx, radPowOp_apply_of_mem β _ hx,
    radPowOp_apply_of_mem (α + β) _ hx, ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_add hpos]

theorem radPowOp_comm (N : ℕ) (α β : ℝ) :
    commOp (radPowOp N α) (radPowOp N β) = 0 := by
  rw [commOp_eq_zero_iff, radPowOp_mul, radPowOp_mul, add_comm]

theorem commOp_radPowOp_coordOp {N : ℕ} (α : ℝ) (i : Fin N) :
    commOp (radPowOp N α) (coordOp i) = 0 := by
  apply op_ext; intro f x hx
  rw [commOp_apply, RegFun.extend_sub, radPowOp_apply_of_mem α _ hx, coordOp_apply, coordOp_apply,
    radPowOp_apply_of_mem α _ hx, LinearMap.zero_apply, RegFun.extend_zero]
  ring

theorem commOp_radOp_coordOp {N : ℕ} (i : Fin N) :
    commOp (radOp N) (coordOp i) = 0 := by
  rw [radOp_eq_radPowOp_one, commOp_radPowOp_coordOp]

theorem commOp_radInvOp_coordOp {N : ℕ} (i : Fin N) :
    commOp (radInvOp N) (coordOp i) = 0 := by
  rw [radInvOp_eq_radPowOp_neg_one, commOp_radPowOp_coordOp]

theorem commOp_radOp_radInvOp (N : ℕ) :
    commOp (radOp N) (radInvOp N) = 0 := by
  rw [commOp_def, radOp_mul_radInvOp, radInvOp_mul_radOp, sub_self]

theorem commOp_coordOp_invDiffOp {N : ℕ} (i j k : Fin N) :
    commOp (coordOp i) (invDiffOp j k) = 0 := by
  rw [commOp_eq_zero_iff]
  apply op_ext; intro f x hx
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, coordOp_apply, invDiffOp_apply_of_mem hjk _ hx,
      invDiffOp_apply_of_mem hjk _ hx, coordOp_apply]
    ring

theorem commOp_radPowOp_invDiffOp {N : ℕ} (α : ℝ) (j k : Fin N) :
    commOp (radPowOp N α) (invDiffOp j k) = 0 := by
  rw [commOp_eq_zero_iff]
  apply op_ext; intro f x hx
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, radPowOp_apply_of_mem α _ hx,
      invDiffOp_apply_of_mem hjk _ hx, invDiffOp_apply_of_mem hjk _ hx,
      radPowOp_apply_of_mem α _ hx]
    ring

theorem commOp_invDiffOp_self_comm {N : ℕ} (i j a b : Fin N) :
    commOp (invDiffOp (N := N) i j) (invDiffOp a b) = 0 := by
  rw [commOp_eq_zero_iff]
  apply op_ext; intro f x hx
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hab : a = b
    · subst hab; simp
    · rw [mul_apply_eq_comp, mul_apply_eq_comp, invDiffOp_apply_of_mem hij _ hx,
        invDiffOp_apply_of_mem hab _ hx, invDiffOp_apply_of_mem hab _ hx,
        invDiffOp_apply_of_mem hij _ hx]
      ring

theorem invDiffOp_mul_coordDiff {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    invDiffOp i j * (coordOp i - coordOp j) = 1 := by
  apply op_ext; intro f x hx
  have hne : ((x i : ℂ) - (x j : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]; exact Complex.ofReal_injective.ne ((mem_regDomain_iff.mp hx).2 i j hij)
  rw [mul_apply_eq_comp, invDiffOp_apply_of_mem hij _ hx, LinearMap.sub_apply, RegFun.extend_sub,
    coordOp_apply, coordOp_apply, one_apply_eq_self]
  push_cast
  calc ((x i : ℂ) - (x j : ℂ))⁻¹ * ((x i : ℂ) * f.extend x - (x j : ℂ) * f.extend x)
      = (((x i : ℂ) - (x j : ℂ))⁻¹ * ((x i : ℂ) - (x j : ℂ))) * f.extend x := by ring
    _ = 1 * f.extend x := by rw [inv_mul_cancel₀ hne]
    _ = f.extend x := one_mul _

theorem coordDiff_mul_invDiffOp {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (coordOp i - coordOp j) * invDiffOp i j = 1 := by
  have hcomm : commOp (coordOp i - coordOp j) (invDiffOp i j) = 0 := by
    rw [commOp_sub_left, commOp_coordOp_invDiffOp, commOp_coordOp_invDiffOp, sub_self]
  rw [commOp_eq_zero_iff.mp hcomm, invDiffOp_mul_coordDiff hij]

theorem permOp_swapOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permOp σ * swapOp i j = swapOp (σ i) (σ j) * permOp σ := by
  rw [swapOp_def, swapOp_def, ← permOp_mul, ← permOp_mul]
  congr 1
  ext k
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [σ.injective.eq_iff, hki]
    · simp [σ.injective.eq_iff, hki, hkj]

theorem permOp_inv {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permOp σ * permOp σ⁻¹ = 1 := by
  rw [← permOp_mul, mul_inv_cancel, permOp_one]

theorem inv_permOp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permOp σ⁻¹ * permOp σ = 1 := by
  rw [← permOp_mul, inv_mul_cancel, permOp_one]

/-- Twice the upper-triangular sum `∑_{i < j} F i j` equals the off-diagonal sum `∑_{i ≠ j} F i j`
for symmetric operator kernels `F i j = F j i`. -/
theorem sum_filter_lt_eq_half {N : ℕ} (F : Fin N → Fin N → Op N)
    (hF : ∀ i j : Fin N, F i j = F j i) :
    (2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), F i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
  have hsplit : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i, F i j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), F i j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), F i j) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ i < j))
        (Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact lt_asymm h1 h2
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin N ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin N ↦ j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact (ne_iff_lt_or_gt (a := j) (b := i)).trans (by simp [or_comm])
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), F i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), F i j := by
    have h1 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), F i j) =
        ∑ i : Fin N, ∑ j : Fin N, (if j < i then F i j else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    have h2 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), F i j) =
        ∑ j : Fin N, ∑ i : Fin N, (if j < i then F j i else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_filter]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hF i j]
  rw [hswap, ← two_smul ℂ]

theorem exchangeSumOp_eq_half_sum_erase (N : ℕ) (g : ℝ) :
    (2 : ℂ) • exchangeSumOp N g =
      (-g : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, swapOp i j := by
  rw [exchangeSumOp_def, smul_comm (2 : ℂ) (-g : ℂ),
    sum_filter_lt_eq_half (fun i j ↦ swapOp (N := N) i j) swapOp_comm]

theorem exchangeSumOp_eq_neg_half_g_sum_erase (N : ℕ) (g : ℝ) :
    exchangeSumOp N g =
      (-g / 2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, swapOp i j := by
  have h := exchangeSumOp_eq_half_sum_erase N g
  calc exchangeSumOp N g = ((1 / 2 : ℂ) * 2) • exchangeSumOp N g := by norm_num
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • exchangeSumOp N g) := (smul_smul _ _ _).symm
    _ = (1 / 2 : ℂ) • ((-g : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, swapOp i j) := by
          rw [h]
    _ = (-g / 2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, swapOp i j := by
          rw [smul_smul]; ring_nf

/-! ### Equivariance of Dunkl Operators and Permutation Invariant `S` -/

theorem permOp_dunklOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) (i : Fin N) :
    permOp σ * dunklOp g i = dunklOp g (σ i) * permOp σ := by
  rw [dunklOp_def, dunklOp_def, mul_sub, sub_mul, permOp_pderivOp, mul_smul_comm, smul_mul_assoc]
  congr 1; congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σ (by simp) fun j _ ↦ ?_
  rw [← mul_assoc, permOp_invDiffOp, mul_assoc, permOp_swapOp, ← mul_assoc]

theorem swapOp_dunklOp {N : ℕ} (a b : Fin N) (g : ℝ) (i : Fin N) :
    swapOp a b * dunklOp g i = dunklOp g (Equiv.swap a b i) * swapOp a b := by
  rw [swapOp_def, permOp_dunklOp]

theorem permOp_dunklMomOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) (i : Fin N) :
    permOp σ * dunklMomOp g i = dunklMomOp g (σ i) * permOp σ := by
  rw [dunklMomOp_def, dunklMomOp_def, mul_smul_comm, smul_mul_assoc, permOp_dunklOp]

theorem swapOp_dunklMomOp {N : ℕ} (a b : Fin N) (g : ℝ) (i : Fin N) :
    swapOp a b * dunklMomOp g i = dunklMomOp g (Equiv.swap a b i) * swapOp a b := by
  rw [swapOp_def, permOp_dunklMomOp]

theorem permOp_exchangeSumOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) :
    permOp σ * exchangeSumOp N g = exchangeSumOp N g * permOp σ := by
  rw [exchangeSumOp_eq_neg_half_g_sum_erase, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_equiv σ (by simp) fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σ (by simp) fun j _ ↦ ?_
  exact permOp_swapOp σ i j

/-- Permutation centrality `[S, s_{ab}] = 0` (`\eqref{S}`, `dynCoul-archiv-final.tex:275`). -/
theorem commOp_exchangeSumOp_swapOp {N : ℕ} (g : ℝ) (a b : Fin N) :
    commOp (exchangeSumOp N g) (swapOp a b) = 0 := by
  rw [commOp_eq_zero_iff, swapOp_def, ← permOp_exchangeSumOp]

theorem commOp_exchangeSumOp_permOp {N : ℕ} (g : ℝ) (σ : Equiv.Perm (Fin N)) :
    commOp (exchangeSumOp N g) (permOp σ) = 0 := by
  rw [commOp_eq_zero_iff, ← permOp_exchangeSumOp]

theorem commOp_exchangeSumOp_exchangeMatOp {N : ℕ} (g : ℝ) (a b : Fin N) :
    commOp (exchangeSumOp N g) (exchangeMatOp g a b) = 0 := by
  by_cases hab : a = b
  · subst hab
    rw [exchangeMatOp_def, ite_eq_left rfl, commOp_add_right, commOp_one_right, zero_add,
      commOp_smul_right, commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have h0 : ∀ k ∈ Finset.univ.erase a,
        exchangeSumOp N g * swapOp a k - swapOp a k * exchangeSumOp N g = 0 := fun k _ ↦ by
      rw [← commOp_def, commOp_exchangeSumOp_swapOp]
    rw [Finset.sum_eq_zero h0, smul_zero]
  · rw [exchangeMatOp_def, ite_eq_right hab, commOp_smul_right, commOp_exchangeSumOp_swapOp,
      smul_zero]

theorem permOp_radPowOp_comm {N : ℕ} (σ : Equiv.Perm (Fin N)) (α : ℝ) :
    commOp (permOp σ) (radPowOp N α) = 0 := by
  rw [commOp_eq_zero_iff, permOp_radPowOp]

theorem commOp_exchangeSumOp_radPowOp {N : ℕ} (g α : ℝ) :
    commOp (exchangeSumOp N g) (radPowOp N α) = 0 := by
  rw [exchangeSumOp_def, commOp_smul_left, commOp_def]
  have hsum : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), swapOp i j) *
      radPowOp N α =
      radPowOp N α * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        swapOp i j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [swapOp_def, permOp_radPowOp]
  rw [hsum, sub_self, smul_zero]

theorem commOp_exchangeSumOp_radOp (N : ℕ) (g : ℝ) :
    commOp (exchangeSumOp N g) (radOp N) = 0 := by
  rw [radOp_eq_radPowOp_one, commOp_exchangeSumOp_radPowOp]

theorem commOp_exchangeSumOp_radInvOp (N : ℕ) (g : ℝ) :
    commOp (exchangeSumOp N g) (radInvOp N) = 0 := by
  rw [radInvOp_eq_radPowOp_neg_one, commOp_exchangeSumOp_radPowOp]

theorem permOp_eulerOp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permOp σ * eulerOp N = eulerOp N * permOp σ := by
  rw [eulerOp_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σ (by simp) fun i _ ↦ ?_
  rw [← mul_assoc, permOp_coordOp, mul_assoc, permOp_pderivOp, ← mul_assoc]

theorem commOp_exchangeSumOp_eulerOp (N : ℕ) (g : ℝ) :
    commOp (exchangeSumOp N g) (eulerOp N) = 0 := by
  rw [commOp_eq_zero_iff, exchangeSumOp_def, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [swapOp_def, permOp_eulerOp]

theorem commOp_exchangeSumOp_radMomOp (N : ℕ) (g : ℝ) :
    commOp (exchangeSumOp N g) (radMomOp N) = 0 := by
  rw [radMomOp_def, commOp_smul_right, commOp_add_right, commOp_mul_right,
    commOp_exchangeSumOp_radInvOp, zero_mul, zero_add, commOp_exchangeSumOp_eulerOp,
    mul_zero, commOp_smul_right, commOp_exchangeSumOp_radInvOp, smul_zero, add_zero, smul_zero]

theorem permOp_momSqOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) :
    permOp σ * momSqOp N g = momSqOp N g * permOp σ := by
  rw [momSqOp_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σ (by simp) fun i _ ↦ ?_
  rw [← mul_assoc, permOp_dunklMomOp, mul_assoc, permOp_dunklMomOp, ← mul_assoc]

theorem commOp_exchangeSumOp_momSqOp (N : ℕ) (g : ℝ) :
    commOp (exchangeSumOp N g) (momSqOp N g) = 0 := by
  rw [commOp_eq_zero_iff, exchangeSumOp_def, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [swapOp_def, permOp_momSqOp]

theorem commOp_exchangeSumOp_coulombHam (N : ℕ) (g γ : ℝ) :
    commOp (exchangeSumOp N g) (coulombHam N g γ) = 0 := by
  rw [coulombHam_def, commOp_sub_right, commOp_smul_right, commOp_exchangeSumOp_momSqOp,
    smul_zero, commOp_smul_right, commOp_exchangeSumOp_radInvOp, smul_zero, sub_self]

/-! ### Section 2.1: `S_N`-Extended Heisenberg Algebra -/

private noncomputable def dunklTailOp {N : ℕ} (i : Fin N) : Op N :=
  ∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j

private theorem dunklOp_eq_sub_tail {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklOp g i = pderivOp i - (g : ℂ) • dunklTailOp i := by
  rw [dunklOp_def, dunklTailOp]

private theorem commOp_invDiff_swap_coord {N : ℕ} {i j : Fin N} (hij : i ≠ j) (k : Fin N) :
    commOp (invDiffOp i j * swapOp i j) (coordOp k) =
      if k = i then -swapOp i j
      else if k = j then swapOp i j
      else 0 := by
  rw [commOp_mul_left, commOp_antisymm (invDiffOp i j) (coordOp k), commOp_coordOp_invDiffOp,
    neg_zero, zero_mul, add_zero, commOp_def, swapOp_coordOp, ← sub_mul, ← mul_assoc]
  by_cases hki : k = i
  · subst hki
    rw [ite_eq_left rfl, Equiv.swap_apply_left]
    have hsub : invDiffOp k j * (coordOp j - coordOp k) = -1 := by
      rw [← neg_sub (coordOp k) (coordOp j), mul_neg, invDiffOp_mul_coordDiff hij]
    rw [hsub, neg_one_mul]
  · rw [ite_eq_right hki]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, Equiv.swap_apply_right, invDiffOp_mul_coordDiff hij, one_mul]
    · rw [ite_eq_right hkj, Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self, mul_zero, zero_mul]

/-- `S_N`-extended Heisenberg relation `[∇_i, x_j] = S_{ij}` (`\eqref{Sij}`,
`dynCoul-archiv-final.tex:190`). -/
theorem commOp_dunklOp_coordOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklOp g i) (coordOp j) = exchangeMatOp g i j := by
  rw [dunklOp_def, commOp_sub_left, pderivOp_coordOp, commOp_smul_left, commOp_def, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.univ.erase i,
      invDiffOp i k * swapOp i k * coordOp j - coordOp j * (invDiffOp i k * swapOp i k) =
        if j = i then -swapOp i k else if j = k then swapOp i k else 0 := fun k hk ↦ by
    rw [← commOp_def, commOp_invDiff_swap_coord (Finset.mem_erase.mp hk).1.symm j]
  rw [Finset.sum_congr rfl hterm, exchangeMatOp_def]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hdiag : (∑ k ∈ Finset.univ.erase i,
        if i = i then -swapOp i k else if i = k then swapOp i k else 0) =
        ∑ k ∈ Finset.univ.erase i, -swapOp i k :=
      Finset.sum_congr rfl fun k _ ↦ ite_eq_left rfl
    rw [hdiag, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add]
  · rw [ite_eq_right hij, ite_eq_right hij]
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hsum : (∑ k ∈ Finset.univ.erase i,
        (if j = i then -swapOp i k else if j = k then swapOp i k else 0)) = swapOp i j := by
      refine Finset.sum_eq_single_of_mem j hj ?_ |>.trans ?_
      · intro k _ hkj
        rw [ite_eq_right (Ne.symm hij), ite_eq_right hkj.symm]
      · rw [ite_eq_right (Ne.symm hij), ite_eq_left rfl]
    rw [hsum, zero_sub, ← neg_smul]

theorem commOp_dunklMomOp_coordOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklMomOp g i) (coordOp j) = (-Complex.I) • exchangeMatOp g i j := by
  rw [dunklMomOp_def, commOp_smul_left, commOp_dunklOp_coordOp]

private theorem commOp_pderivOp_tail_add {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    commOp (pderivOp i) (dunklTailOp j) + commOp (dunklTailOp i) (pderivOp j) = 0 := by
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h1 : commOp (pderivOp i) (dunklTailOp j) =
      commOp (pderivOp i) (invDiffOp j i * swapOp j i) := by
    rw [dunklTailOp, ← Finset.add_sum_erase _ _ hi_mem, commOp_add_right]
    have hrest : commOp (pderivOp i)
        (∑ k ∈ (Finset.univ.erase j).erase i, invDiffOp j k * swapOp j k) = 0 := by
      rw [commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [← commOp_def, commOp_mul_right, commOp_pderivOp_invDiffOp, ite_eq_right hkj.symm,
        ite_eq_right hij, ite_eq_right hki.symm, zero_mul, zero_add]
      have hswap : commOp (pderivOp i) (swapOp j k) = 0 := by
        rw [commOp_def, swapOp_pderivOp, Equiv.swap_apply_of_ne_of_ne hij hki.symm, sub_self]
      rw [hswap, mul_zero]
    rw [hrest, add_zero]
  have h2 : commOp (dunklTailOp i) (pderivOp j) =
      commOp (invDiffOp i j * swapOp i j) (pderivOp j) := by
    rw [dunklTailOp, ← Finset.add_sum_erase _ _ hj_mem, commOp_add_left]
    have hrest : commOp (∑ k ∈ (Finset.univ.erase i).erase j, invDiffOp i k * swapOp i k)
        (pderivOp j) = 0 := by
      rw [commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [← commOp_def, commOp_mul_left, commOp_antisymm (invDiffOp i k) (pderivOp j),
        commOp_pderivOp_invDiffOp, ite_eq_right hki.symm, ite_eq_right hij.symm,
        ite_eq_right hkj.symm, neg_zero, zero_mul, add_zero]
      have hswap : commOp (swapOp i k) (pderivOp j) = 0 := by
        rw [commOp_def, swapOp_pderivOp, Equiv.swap_apply_of_ne_of_ne hij.symm hkj.symm, sub_self]
      rw [hswap, mul_zero]
    rw [hrest, add_zero]
  rw [h1, h2, invDiffOp_swap_indices j i, swapOp_comm j i, neg_mul, commOp_neg_right,
    commOp_mul_right, commOp_mul_left, commOp_pderivOp_invDiffOp, ite_eq_right hij,
    ite_eq_left rfl, commOp_antisymm (invDiffOp i j) (pderivOp j), commOp_pderivOp_invDiffOp,
    ite_eq_right hij, ite_eq_right hij.symm, ite_eq_left rfl]
  have hsw1 : commOp (pderivOp i) (swapOp i j) = (pderivOp i - pderivOp j) * swapOp i j := by
    rw [commOp_def, swapOp_pderivOp, Equiv.swap_apply_left, sub_mul]
  have hsw2 : commOp (swapOp i j) (pderivOp j) = (pderivOp i - pderivOp j) * swapOp i j := by
    rw [commOp_def, swapOp_pderivOp, Equiv.swap_apply_right, sub_mul]
  rw [hsw1, hsw2]
  simp only [neg_add_rev, neg_neg, mul_assoc, sub_mul, neg_mul]
  abel

private theorem perm_cycle_eq₁ {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    Equiv.swap i j * Equiv.swap j k = Equiv.swap i k * Equiv.swap j i := by
  ext m
  by_cases hmi : m = i <;> by_cases hmj : m = j <;> by_cases hmk : m = k <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hmi, hmj, hmk, hij, hij.symm, hki, hki.symm,
      hkj, hkj.symm]

private theorem perm_cycle_eq₂ {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    Equiv.swap i j * Equiv.swap j k = Equiv.swap j k * Equiv.swap i k := by
  ext m
  by_cases hmi : m = i <;> by_cases hmj : m = j <;> by_cases hmk : m = k <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hmi, hmj, hmk, hij, hij.symm, hki, hki.symm,
      hkj, hkj.symm]

private theorem perm_cycle_rev_eq₁ {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    Equiv.swap j k * Equiv.swap i j = Equiv.swap j i * Equiv.swap i k := by
  ext m
  by_cases hmi : m = i <;> by_cases hmj : m = j <;> by_cases hmk : m = k <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hmi, hmj, hmk, hij, hij.symm, hki, hki.symm,
      hkj, hkj.symm]

private theorem perm_cycle_rev_eq₂ {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    Equiv.swap j k * Equiv.swap i j = Equiv.swap i k * Equiv.swap j k := by
  ext m
  by_cases hmi : m = i <;> by_cases hmj : m = j <;> by_cases hmk : m = k <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hmi, hmj, hmk, hij, hij.symm, hki, hki.symm,
      hkj, hkj.symm]

private theorem three_term_tail_comm {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    commOp (invDiffOp i j * swapOp i j) (invDiffOp j k * swapOp j k) +
      commOp (invDiffOp i k * swapOp i k) (invDiffOp j i * swapOp j i) +
      commOp (invDiffOp i k * swapOp i k) (invDiffOp j k * swapOp j k) = 0 := by
  have expand : ∀ a b c d : Fin N,
      (invDiffOp a b * swapOp a b) * (invDiffOp c d * swapOp c d) =
        invDiffOp a b * invDiffOp (Equiv.swap a b c) (Equiv.swap a b d) *
          permOp (Equiv.swap a b * Equiv.swap c d) := by
    intro a b c d
    rw [mul_assoc (invDiffOp a b) (swapOp a b), ← mul_assoc (swapOp a b) (invDiffOp c d),
      swapOp_invDiffOp, swapOp_def, swapOp_def, mul_assoc, permOp_mul, ← mul_assoc]
  rw [commOp_def, commOp_def, commOp_def]
  simp only [expand]
  rw [Equiv.swap_apply_right i j, Equiv.swap_apply_of_ne_of_ne hki hkj,
    Equiv.swap_apply_of_ne_of_ne hij hki.symm, Equiv.swap_apply_left j k,
    Equiv.swap_apply_of_ne_of_ne hij.symm hkj.symm, Equiv.swap_apply_left i k,
    Equiv.swap_apply_right j i, Equiv.swap_apply_of_ne_of_ne hkj hki,
    Equiv.swap_apply_right i k, Equiv.swap_apply_right j k]
  rw [← perm_cycle_eq₁ hij hki hkj, ← perm_cycle_eq₂ hij hki hkj,
    ← perm_cycle_rev_eq₁ hij hki hkj, ← perm_cycle_rev_eq₂ hij hki hkj]
  apply op_ext; intro f x hx
  have h1 : x i - x j ≠ 0 := sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 i j hij)
  have h2 : x i - x k ≠ 0 := sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 i k hki.symm)
  have h3 : x j - x k ≠ 0 := sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 j k hkj.symm)
  have c1 : ((x i : ℂ) - (x j : ℂ)) ≠ 0 := by exact_mod_cast h1
  have c2 : ((x i : ℂ) - (x k : ℂ)) ≠ 0 := by exact_mod_cast h2
  have c3 : ((x j : ℂ) - (x k : ℂ)) ≠ 0 := by exact_mod_cast h3
  have c4 : ((x j : ℂ) - (x i : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 j i hij.symm)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, RegFun.extend_add, RegFun.extend_sub,
    mul_apply_eq_comp, LinearMap.zero_apply, RegFun.extend_zero]
  simp only [invDiffOp_apply_of_mem hij _ hx, invDiffOp_apply_of_mem hki.symm _ hx,
    invDiffOp_apply_of_mem hkj.symm _ hx, invDiffOp_apply_of_mem hij.symm _ hx]
  push_cast
  field_simp
  ring

private theorem commOp_dunklTailOp {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    commOp (dunklTailOp i) (dunklTailOp j) = 0 := by
  let Sij : Finset (Fin N) := (Finset.univ.erase i).erase j
  let T : Fin N → Fin N → Op N := fun a b ↦ invDiffOp a b * swapOp a b
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hTi : dunklTailOp i = T i j + ∑ k ∈ Sij, T i k := by
    rw [dunklTailOp, ← Finset.add_sum_erase _ _ hj_mem]
  have hTj : dunklTailOp j = T j i + ∑ k ∈ Sij, T j k := by
    have her : (Finset.univ.erase j).erase i = Sij := by
      ext m; simp [Sij, Finset.mem_erase, and_comm]
    rw [dunklTailOp, ← Finset.add_sum_erase _ _ hi_mem, her]
  rw [hTi, hTj, commOp_add_left, commOp_add_right, commOp_add_right]
  have hdiag : commOp (T i j) (T j i) = 0 := by
    dsimp [T]
    rw [commOp_eq_zero_iff, invDiffOp_swap_indices j i, swapOp_comm j i, neg_mul, mul_neg,
      neg_mul]
  have hdisj : ∀ a b : Fin N, a ∈ Sij → b ∈ Sij → a ≠ b → commOp (T i a) (T j b) = 0 := by
    intro a b ha hb hab
    have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    dsimp [T]
    rw [commOp_eq_zero_iff]
    have hsw1 : swapOp i a * invDiffOp j b = invDiffOp j b * swapOp i a := by
      rw [swapOp_invDiffOp, Equiv.swap_apply_of_ne_of_ne hij.symm haj.symm,
        Equiv.swap_apply_of_ne_of_ne hbi hab.symm]
    have hsw2 : swapOp i a * swapOp j b = swapOp j b * swapOp i a := by
      rw [swapOp_def, permOp_swapOp, Equiv.swap_apply_of_ne_of_ne hij.symm haj.symm,
        Equiv.swap_apply_of_ne_of_ne hbi hab.symm, ← swapOp_def]
    have hsw3 : swapOp j b * invDiffOp i a = invDiffOp i a * swapOp j b := by
      rw [swapOp_invDiffOp, Equiv.swap_apply_of_ne_of_ne hij hbi.symm,
        Equiv.swap_apply_of_ne_of_ne haj hab]
    calc invDiffOp i a * swapOp i a * (invDiffOp j b * swapOp j b)
        = invDiffOp i a * (swapOp i a * invDiffOp j b) * swapOp j b := by simp only [mul_assoc]
      _ = (invDiffOp i a * invDiffOp j b) * (swapOp i a * swapOp j b) := by
          rw [hsw1]; simp only [mul_assoc]
      _ = (invDiffOp j b * invDiffOp i a) * (swapOp j b * swapOp i a) := by
          rw [commOp_eq_zero_iff.mp (commOp_invDiffOp_self_comm i a j b), hsw2]
      _ = invDiffOp j b * (invDiffOp i a * swapOp j b) * swapOp i a := by simp only [mul_assoc]
      _ = invDiffOp j b * (swapOp j b * invDiffOp i a) * swapOp i a := by rw [← hsw3]
      _ = invDiffOp j b * swapOp j b * (invDiffOp i a * swapOp i a) := by simp only [mul_assoc]
  have hsum_diag : commOp (∑ a ∈ Sij, T i a) (∑ b ∈ Sij, T j b) =
      ∑ k ∈ Sij, commOp (T i k) (T j k) := by
    rw [commOp_def, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single_of_mem a ha ?_).trans (commOp_def (T i a) (T j a)).symm
    intro b hb hba
    rw [← commOp_def, hdisj a b ha hb hba.symm]
  have hcross1 : commOp (T i j) (∑ k ∈ Sij, T j k) = ∑ k ∈ Sij, commOp (T i j) (T j k) := by
    rw [commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp_rw [← commOp_def]
  have hcross2 : commOp (∑ k ∈ Sij, T i k) (T j i) = ∑ k ∈ Sij, commOp (T i k) (T j i) := by
    rw [commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← commOp_def]
  rw [hdiag, zero_add, hcross1, hcross2, hsum_diag, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  simpa only [T, add_assoc] using three_term_tail_comm hij hki hkj

/-- Commutativity `[∇_i, ∇_j] = 0` of Dunkl derivatives (`\eqref{Sij}`,
`dynCoul-archiv-final.tex:188`). -/
theorem commOp_dunklOp_self_comm {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklOp g i) (dunklOp g j) = 0 := by
  by_cases hij : i = j
  · subst hij; exact commOp_self _
  · rw [dunklOp_eq_sub_tail, dunklOp_eq_sub_tail, commOp_sub_left, commOp_sub_right,
      commOp_sub_right, pderivOp_comm, zero_sub, commOp_smul_right, commOp_smul_left,
      commOp_smul_left, commOp_smul_right, smul_smul]
    have hlin : -((g : ℂ) • commOp (pderivOp i) (dunklTailOp j)) -
        (g : ℂ) • commOp (dunklTailOp i) (pderivOp j) = 0 := by
      rw [← neg_add', ← smul_add, commOp_pderivOp_tail_add hij, smul_zero, neg_zero]
    rw [show -((g : ℂ) • commOp (pderivOp i) (dunklTailOp j)) -
        ((g : ℂ) • commOp (dunklTailOp i) (pderivOp j) -
          ((g : ℂ) * (g : ℂ)) • commOp (dunklTailOp i) (dunklTailOp j)) =
        (-((g : ℂ) • commOp (pderivOp i) (dunklTailOp j)) -
          (g : ℂ) • commOp (dunklTailOp i) (pderivOp j)) +
          ((g : ℂ) * (g : ℂ)) • commOp (dunklTailOp i) (dunklTailOp j) by abel,
      hlin, zero_add, commOp_dunklTailOp hij, smul_zero]

/-- Commutativity `[π_i, π_j] = 0` of Dunkl momenta. -/
theorem commOp_dunklMomOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklMomOp g i) (dunklMomOp g j) = 0 := by
  rw [dunklMomOp_def, dunklMomOp_def, commOp_smul_left, commOp_smul_right,
    commOp_dunklOp_self_comm, smul_zero, smul_zero]

end

end Papers.arxiv_2603_21325

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Lower Bounds and Separations for Torus Polynomials", lipics-itcs-2026-88, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.88. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Papers.lipics_itcs_2026_88.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GeometryOfNumbers.Vaaler
import Papers.lipics_itcs_2026_88.Duality
import Papers.lipics_itcs_2026_88.SymmetricBasis

/-!
# Symmetric Torus Polynomial Lower Bounds for $\mathrm{AND}_n$, $\Delta_w$, and
$\mathrm{MAJORITY}_n$

Formalization of the symmetric lower bounds in Section 5 of Krishan and Vishwanathan (ITCS 2026):
- Claim 21 (`claim_21_explicit`, `claim_21`): existence of a short $\ell^\infty$-norm-$1$ vector in
  $\mathrm{nullspace}(\widehat{M}(n, d))$ with last coordinate $1$.
- Theorem 7 (`theorem_7`): $\Omega(\sqrt{n / \log n})$ symmetric torus degree lower bound for
  $\mathrm{AND}_n$ at error $1 / (20 n)$.
- Lemma 30 (`lemma_30_explicit`, `lemma_30`): symmetric torus degree lower bound
  $\Omega(\sqrt{n (\log n)^r})$ for some Hamming weight indicator $\Delta_w$ at error
  $2^{-c_1 (\log n)^{r+1}}$.
- Lemma 31 (`lemma_31_pointwise`, `lemma_31_half`, `lemma_31`): reduction from $\mathrm{MAJORITY}$
  to $\Delta_w$ via shifted polynomial differences.
- Theorem 4 (`theorem_4`, [4, Corollary 23]): $\Omega(\sqrt{n / \log n})$ symmetric torus degree
  lower bound for $\mathrm{MAJORITY}_n$ at error $1 / (20 n)$.
- Theorem 28 (`theorem_28`): error-degree trade-off $\Omega(\sqrt{n (\log n)^r})$ for symmetric
  torus polynomials approximating $\mathrm{MAJORITY}_n$.
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Section 0: Real Logarithm and Growth Helpers -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4))

private lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at h
  simpa using h

private lemma two_lt_three_mul_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have h := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow] at h
  simpa using h

private lemma two_mul_add_one_le_two_rpow_three_log {n : ℕ} (hn : 4 ≤ n) :
    2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((3 : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hquad : 2 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    have h : 2 * (n + 1) ≤ n * n := by nlinarith
    exact_mod_cast (by simpa [sq] using h : 2 * (n + 1) ≤ n ^ 2)
  calc 2 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := hquad
    _ = Real.exp ((2 : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_two, Real.rpow_def_of_pos hn_pos, mul_comm]
    _ ≤ Real.exp ((3 : ℝ) * Real.log (n : ℝ) * Real.log 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h := mul_le_mul_of_nonneg_right two_lt_three_mul_log_two.le hlog_nonneg
        linarith
    _ = (2 : ℝ) ^ ((3 : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]

private lemma log_rpow_le_self_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Real.log (n : ℝ)) ^ r ≤ (n : ℝ) := by
  let α : ℝ := 1 / (2 * (r + 1))
  have hα_pos : 0 < α := by positivity
  let C : ℝ := (2 * (r + 1)) ^ r
  refine ⟨max 3 (Nat.ceil (C ^ 2)), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_le : Real.log (n : ℝ) ≤ (2 * (r + 1)) * (n : ℝ) ^ α := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (n : ℝ)) hα_pos
    have hinv : (n : ℝ) ^ α / α = (2 * (r + 1)) * (n : ℝ) ^ α := by
      dsimp [α]
      have hr1 : r + 1 ≠ 0 := by linarith
      field_simp [hr1]
    rwa [hinv] at h
  have hrpow_le : (Real.log (n : ℝ)) ^ r ≤ C * (n : ℝ) ^ (r * α) := by
    calc (Real.log (n : ℝ)) ^ r
        ≤ ((2 * (r + 1)) * (n : ℝ) ^ α) ^ r := Real.rpow_le_rpow hlog_pos hlog_le hr
      _ = C * ((n : ℝ) ^ α) ^ r := Real.mul_rpow (by positivity) (by positivity)
      _ = C * (n : ℝ) ^ (r * α) := by
          rw [← Real.rpow_mul (by positivity), mul_comm α r]
  have hrα_le : r * α ≤ 1 / 2 := by
    dsimp [α]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hn_rα : (n : ℝ) ^ (r * α) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hrα_le
  have hC_le : C ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hceil : C ^ 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil (C ^ 2)) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have h1 := Real.rpow_le_rpow (sq_nonneg C) hceil (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hC_nonneg : 0 ≤ C := by positivity
    have hsq : (C ^ 2) ^ (1 / 2 : ℝ) = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC_nonneg]
      norm_num
    rwa [hsq] at h1
  calc (Real.log (n : ℝ)) ^ r ≤ C * (n : ℝ) ^ (r * α) := hrpow_le
    _ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hn_rα (by positivity)
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = (n : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
        norm_num

/-! ### Section 1: Claim 21 — Short $\ell^\infty$-Norm-1 Nullspace Vector -/

private lemma supNorm_neg {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    supNorm (-γ) = supNorm γ := by
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff (supNorm_nonneg γ)]
    intro i
    simpa using abs_le_supNorm γ i
  · rw [supNorm_le_iff (supNorm_nonneg (-γ))]
    intro i
    simpa using abs_le_supNorm (-γ) i

private lemma symBasisMatrixInt_mulVec_cast {n d : ℕ} (z : Fin (n - d) → ℤ) :
    (fun i ↦ ((symBasisMatrixInt n d *ᵥ z) i : ℝ)) =
      symBasisMatrix n d *ᵥ (fun j ↦ (z j : ℝ)) := by
  funext i
  simp [symBasisMatrix_eq_map_int, Matrix.mulVec, dotProduct]

private lemma andSym_eq (n : ℕ) (i : Fin (n + 1)) : andSym n i = decide (i.val = n) := rfl

private lemma majSym_eq (n : ℕ) (i : Fin (n + 1)) : majSym n i = decide (n ≤ 2 * i.val) := rfl

private lemma deltaSym_eq (n : ℕ) (w i : Fin (n + 1)) : deltaSym n w i = decide (i = w) := rfl

private lemma symBasisMatrixInt_mulVec_ne_zero {n d : ℕ} {z : Fin (n - d) → ℤ} (hz : z ≠ 0) :
    symBasisMatrixInt n d *ᵥ z ≠ 0 := by
  intro h0
  apply hz
  have hreal : symBasisMatrix n d *ᵥ (fun j ↦ (z j : ℝ)) = 0 := by
    rw [← symBasisMatrixInt_mulVec_cast, h0]
    funext i
    simp
  have hlin : ∑ j : Fin (n - d), (z j : ℝ) • (symBasisMatrix n d).col j = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using congrFun hreal i
  have hcz := Fintype.linearIndependent_iff.mp (linearIndependent_col_symBasisMatrix n d)
    (fun j ↦ (z j : ℝ)) hlin
  funext j
  exact Int.cast_eq_zero.mp (hcz j)

/-- **Claim 21 (Explicit Constant)**: for $n \ge 4$ and
$d \le \sqrt{n / (30 \log n)}$, there is an integer vector
$\bar{\psi} \in \mathrm{nullspace}(\widehat{M}(n, d))$ with $\|\bar{\psi}\|_\infty = 1$ and
$\bar{\psi}_n = 1$. -/
theorem claim_21_explicit (n d : ℕ) (hn : 4 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / (30 * Real.log (n : ℝ)))) :
    ∃ ψ : Fin (n + 1) → ℤ,
      binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
      supNorm (fun i ↦ (ψ i : ℝ)) = 1 ∧
      ψ ⟨n, Nat.lt_succ_self n⟩ = 1 := by
  by_cases hd0 : d = 0
  · subst hd0
    let ψ : Fin (n + 1) → ℤ := fun i ↦ if i.val = n then 1 else if i.val = 0 then -1 else 0
    refine ⟨ψ, ?_, ?_, ?_⟩
    · funext j
      rw [binomialMatrix_mulVec_apply, Pi.zero_apply]
      have hsum : ∑ i : Fin (n + 1), ((i : ℕ).choose (j : ℕ) : ℝ) * (ψ i : ℝ) =
          ∑ i : Fin (n + 1), (ψ i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.eq_zero j]
        simp
      rw [hsum]
      let iN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      have hi_ne : i0 ≠ iN := by simp [Fin.ext_iff, i0, iN]; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iN)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i0⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase iN).erase i0, (ψ i : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hneN : i ≠ iN := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        have hvN : i.val ≠ n := fun h ↦ hneN (Fin.ext h)
        dsimp [ψ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvN),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv0), Int.cast_zero]
      have hvalN : (ψ iN : ℝ) = 1 := by
        dsimp [ψ, iN]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Int.cast_one]
      have hval0 : (ψ i0 : ℝ) = -1 := by
        have h0n : i0.val ≠ n := by simp [i0]; omega
        have h00 : i0.val = 0 := rfl
        dsimp [ψ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0n),
          ite_eq_left_iff.mpr (fun h ↦ absurd h00 h)]
        norm_num
      rw [hrest, hvalN, hval0]
      ring
    · refine le_antisymm ?_ ?_
      · rw [supNorm_le_iff (by norm_num)]
        intro i
        dsimp [ψ]
        split_ifs <;> norm_num
      · have h1 : |(ψ ⟨n, Nat.lt_succ_self n⟩ : ℝ)| = 1 := by
          dsimp [ψ]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Int.cast_one, abs_one]
        simpa [h1] using abs_le_supNorm (fun i ↦ (ψ i : ℝ)) ⟨n, Nat.lt_succ_self n⟩
    · dsimp [ψ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hlog_gt : (1 : ℝ) < Real.log (n : ℝ) :=
      lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have : 0 < Real.log (n : ℝ) := by linarith
    have hdsq_le : (d : ℝ) ^ 2 ≤ (n : ℝ) / (30 * Real.log (n : ℝ)) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have h15_le : (15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 30 * Real.log (n : ℝ))).mp hdsq_le
      linarith
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith
    have h30d_le : 30 * d ≤ n := by
      have hr : (30 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast hr
    have hdn : d ≤ n := by omega
    have hm : 1 ≤ n - d := by omega
    have hn_le_2m : (n : ℝ) ≤ 2 * ((n - d : ℕ) : ℝ) := by
      have h : n ≤ 2 * (n - d) := by omega
      exact_mod_cast h
    have hB_col : LinearIndependent ℝ ((symBasisMatrixInt n d).map (Int.cast : ℤ → ℝ)).col := by
      rw [← symBasisMatrix_eq_map_int]
      exact linearIndependent_col_symBasisMatrix n d
    obtain ⟨z, hz, hsup_le⟩ := theorem_24 (n + 1) (n - d) hm (symBasisMatrixInt n d) hB_col
    rw [← symBasisMatrix_eq_map_int] at hsup_le
    let ψ₀ : Fin (n + 1) → ℤ := symBasisMatrixInt n d *ᵥ z
    have hψ₀_ne : ψ₀ ≠ 0 := symBasisMatrixInt_mulVec_ne_zero hz
    have hψ₀_null : binomialMatrix n d *ᵥ (fun i ↦ (ψ₀ i : ℝ)) = 0 :=
      (mem_nullspace_symBinomMatrix_int_iff n d hdn ψ₀).mpr ⟨z, rfl⟩
    have hsup_lt2 : supNorm (fun i ↦ (ψ₀ i : ℝ)) < 2 := by
      have hdet_le := det_symBasisMatrix_transpose_mul_le n d (by omega) hd1 hdn
      have hsqrt_le : Real.sqrt ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det ≤
          Real.sqrt ((2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ))) :=
        Real.sqrt_le_sqrt hdet_le
      have hexp_pos : (0 : ℝ) ≤ 1 / ((n - d : ℕ) : ℝ) := by positivity
      have hrpow_le : (Real.sqrt ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det) ^
            ((1 : ℝ) / ((n - d : ℕ) : ℝ)) ≤
          (Real.sqrt ((2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)))) ^
            ((1 : ℝ) / ((n - d : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hexp_pos
      have hrpow_eq : (Real.sqrt ((2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)))) ^
            ((1 : ℝ) / ((n - d : ℕ) : ℝ)) =
          (2 : ℝ) ^ (((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) / (2 * ((n - d : ℕ) : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      have hexp_le : ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) / (2 * ((n - d : ℕ) : ℝ)) ≤
          1 / 2 := by
        have hm_pos : (0 : ℝ) < 2 * ((n - d : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      have h2_le : (2 : ℝ) ^ (((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) /
            (2 * ((n - d : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      have h2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
        norm_num
      have hcast : (fun i ↦ (ψ₀ i : ℝ)) = symBasisMatrix n d *ᵥ (fun j ↦ (z j : ℝ)) :=
        symBasisMatrixInt_mulVec_cast z
      rw [hcast]
      exact lt_of_le_of_lt (le_trans hsup_le (le_trans hrpow_le (hrpow_eq ▸ h2_le))) h2_lt
    have habs_le1 : ∀ i : Fin (n + 1), |ψ₀ i| ≤ 1 := by
      intro i
      have hi : (|ψ₀ i| : ℝ) < (2 : ℝ) := by
        have h1 := lt_of_le_of_lt (abs_le_supNorm (fun k ↦ (ψ₀ k : ℝ)) i) hsup_lt2
        simpa using h1
      have hi_int : |ψ₀ i| < 2 := by exact_mod_cast hi
      omega
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ ψ₀ i ≠ 0
    have hS : S.Nonempty := by
      have hne : ∃ i, ψ₀ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hψ₀_ne (funext hall)
      rcases hne with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin (n + 1) := S.max' hS
    have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS
    have hi₀_ne : ψ₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hmax : ∀ i : Fin (n + 1), i₀ < i → ψ₀ i = 0 := by
      intro i hi
      by_contra hne
      have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact absurd (Finset.le_max' S i him) (not_le.mpr hi)
    have hsup_ψ₀ : supNorm (fun i ↦ (ψ₀ i : ℝ)) = 1 := by
      refine le_antisymm ?_ ?_
      · rw [supNorm_le_iff (by norm_num)]
        intro i
        exact_mod_cast habs_le1 i
      · have hi₀_abs : (1 : ℝ) ≤ |(ψ₀ i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀_ne
        exact le_trans hi₀_abs (abs_le_supNorm (fun i ↦ (ψ₀ i : ℝ)) i₀)
    let ψ₁ : Fin (n + 1) → ℤ := shiftVecInt i₀ ψ₀
    have hψ₁_null : binomialMatrix n d *ᵥ (fun i ↦ (ψ₁ i : ℝ)) = 0 := by
      have hcast : (fun i ↦ (ψ₁ i : ℝ)) = shiftVec i₀ (fun i ↦ (ψ₀ i : ℝ)) := by
        funext i
        exact (shiftVec_intCast i₀ ψ₀ i).symm
      rw [hcast]
      exact lemma_27 n d (fun i ↦ (ψ₀ i : ℝ)) i₀ hψ₀_null
        (fun i hi ↦ by simp [hmax i hi])
    have hψ₁_sup : supNorm (fun i ↦ (ψ₁ i : ℝ)) = 1 := by
      have hcast : (fun i ↦ (ψ₁ i : ℝ)) = shiftVec i₀ (fun i ↦ (ψ₀ i : ℝ)) := by
        funext i
        exact (shiftVec_intCast i₀ ψ₀ i).symm
      rw [hcast, supNorm_shiftVec_eq i₀ (fun i ↦ (ψ₀ i : ℝ)) (fun i hi ↦ by simp [hmax i hi])]
      exact hsup_ψ₀
    have hψ₁_last : ψ₁ ⟨n, Nat.lt_succ_self n⟩ = ψ₀ i₀ := by
      have h : (ψ₁ ⟨n, Nat.lt_succ_self n⟩ : ℝ) = (ψ₀ i₀ : ℝ) := by
        rw [← shiftVec_intCast, shiftVec_last_eq]
      exact Int.cast_injective h
    have hi₀_cases : ψ₀ i₀ = 1 ∨ ψ₀ i₀ = -1 := by
      rcases abs_le.mp (habs_le1 i₀) with ⟨hlo, hhi⟩
      omega
    rcases hi₀_cases with hpos | hneg
    · exact ⟨ψ₁, hψ₁_null, hψ₁_sup, hψ₁_last.trans hpos⟩
    · refine ⟨-ψ₁, ?_, ?_, ?_⟩
      · have hcast : (fun i ↦ ((-ψ₁) i : ℝ)) = -(fun i ↦ (ψ₁ i : ℝ)) := by
          funext i
          simp
        rw [hcast, Matrix.mulVec_neg, hψ₁_null, neg_zero]
      · have hcast : (fun i ↦ ((-ψ₁) i : ℝ)) = -(fun i ↦ (ψ₁ i : ℝ)) := by
          funext i
          simp
        rw [hcast, supNorm_neg, hψ₁_sup]
      · simp [hψ₁_last, hneg]

/-- **Claim 21**: there exist $c > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$ and
$d \le \sqrt{n / (c \log n)}$, there is an integer vector
$\bar{\psi} \in \mathrm{nullspace}(\widehat{M}(n, d))$ with $\|\bar{\psi}\|_\infty = 1$ and
$\bar{\psi}_n = 1$. -/
theorem claim_21 :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n d : ℕ), N ≤ n →
      (d : ℝ) ≤ Real.sqrt ((n : ℝ) / (c * Real.log (n : ℝ))) →
      ∃ ψ : Fin (n + 1) → ℤ,
        binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
        supNorm (fun i ↦ (ψ i : ℝ)) = 1 ∧
        ψ ⟨n, Nat.lt_succ_self n⟩ = 1 :=
  ⟨30, by norm_num, 4, claim_21_explicit⟩

/-! ### Section 2: Theorem 7 — Symmetric Torus Degree Lower Bound for $\mathrm{AND}_n$ -/

/-- **Theorem 7**: there exist $c > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$, every
symmetric torus polynomial $\frac{1}{20 n}$-approximating $\mathrm{AND}_n$ has total degree at
least $c \sqrt{n / \log n}$. -/
theorem theorem_7 :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ P : MvPolynomial (Fin n) ℝ,
        IsSymTorusApprox P (1 / (20 * (n : ℝ))) (andBool n) →
        c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (P.totalDegree : ℝ) := by
  refine ⟨1 / 6, by norm_num, 4, fun n hn P hP ↦ ?_⟩
  have hlog_gt : (1 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have : 0 < Real.log (n : ℝ) := by linarith
  let R : ℝ := Real.sqrt ((n : ℝ) / (30 * Real.log (n : ℝ)))
  let d : ℕ := Nat.floor R
  have hd_le : (d : ℝ) ≤ R := Nat.floor_le (Real.sqrt_nonneg _)
  have hR_lt : R < (d : ℝ) + 1 := Nat.lt_floor_add_one R
  obtain ⟨ψ, hψ_null, hψ_sup, hψ_last⟩ := claim_21_explicit n d hn hd_le
  have hl1_pos : 0 < l1Norm (fun i ↦ (ψ i : ℝ)) := by
    refine l1Norm_pos_of_ne_zero fun h0 ↦ ?_
    have h := congrFun h0 ⟨n, Nat.lt_succ_self n⟩
    simp [hψ_last] at h
  have hl1_le : l1Norm (fun i ↦ (ψ i : ℝ)) ≤ (n : ℝ) + 1 := by
    have h := l1Norm_le_card_mul_supNorm (fun i ↦ (ψ i : ℝ))
    rw [Fintype.card_fin, hψ_sup, mul_one] at h
    exact_mod_cast h
  have hε_lt : 1 / (20 * (n : ℝ)) < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) := by
    have h2n1 : 2 * ((n : ℝ) + 1) < 20 * (n : ℝ) := by
      have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2l1 : 2 * l1Norm (fun i ↦ (ψ i : ℝ)) < 20 * (n : ℝ) := by linarith
    exact one_div_lt_one_div_of_lt (by positivity) h2l1
  have hodd : Odd (∑ i : Fin (n + 1), ((andSym n i).toNat : ℤ) * ψ i) := by
    have hsum : ∑ i : Fin (n + 1), ((andSym n i).toNat : ℤ) * ψ i =
        ψ ⟨n, Nat.lt_succ_self n⟩ := by
      rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
      · simp [andSym_eq]
      · intro i _ hi
        have hne : i.val ≠ n := fun h ↦ hi (Fin.ext h)
        simp [andSym_eq, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, hψ_last]
    exact odd_one
  have hgood : ∀ Z : Fin (n + 1) → ℤ, IsGoodSym d (andSym n) (1 / (20 * (n : ℝ))) Z :=
    fun Z ↦ isGoodSym_of_lemma_20 hψ_null hodd Z hε_lt
  have hsym : ofWeightProfile (andSym n) = andBool n := funext (ofWeightProfile_andSym n)
  have hdeg_lt : d < P.totalDegree := by
    have h19 := (theorem_19 (by positivity : (0 : ℝ) ≤ 1 / (20 * (n : ℝ))) (andSym n)).mpr hgood
    exact h19 P (hsym ▸ hP)
  have hR_le_deg : R ≤ (P.totalDegree : ℝ) := by
    have hlt : (d : ℝ) + 1 ≤ (P.totalDegree : ℝ) := by exact_mod_cast hdeg_lt
    exact le_trans hR_lt.le hlt
  have hsqrt_le : (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ R := by
    have hR_eq : R = (1 / Real.sqrt 30) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      dsimp [R]
      rw [show (n : ℝ) / (30 * Real.log (n : ℝ)) = (1 / 30 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
        by ring, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hcoef : (1 / 6 : ℝ) ≤ 1 / Real.sqrt 30 := by
      have hs : Real.sqrt 30 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs.le
    rw [hR_eq]
    exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  exact le_trans hsqrt_le hR_le_deg

/-! ### Section 3: Lemma 30 — Symmetric Torus Lower Bound for $\Delta_w$ -/

private lemma exists_odd_nullspace_small_l1 (n d : ℕ) (hψ₀ : ∃ ψ : Fin (n + 1) → ℤ,
    ψ ≠ 0 ∧ binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0) :
    ∃ (ψ : Fin (n + 1) → ℤ) (w : Fin (n + 1)),
      binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
      Odd (ψ w) ∧
      ∀ φ : Fin (n + 1) → ℤ, φ ≠ 0 →
        binomialMatrix n d *ᵥ (fun i ↦ (φ i : ℝ)) = 0 →
        l1Norm (fun i ↦ (ψ i : ℝ)) ≤ l1Norm (fun i ↦ (φ i : ℝ)) := by
  classical
  let P : ℕ → Prop := fun L ↦ 0 < L ∧ ∃ ψ : Fin (n + 1) → ℤ,
    binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧ (∑ i : Fin (n + 1), (ψ i).natAbs) = L
  have hEx : ∃ L : ℕ, P L := by
    rcases hψ₀ with ⟨ψ₀, hψ₀_ne, hψ₀_null⟩
    refine ⟨∑ i : Fin (n + 1), (ψ₀ i).natAbs, ?_, ψ₀, hψ₀_null, rfl⟩
    have hne : ∃ i, ψ₀ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hψ₀_ne (funext hall)
    rcases hne with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i₀, Finset.mem_univ i₀, Int.natAbs_pos.mpr hi₀⟩
  let Lmin : ℕ := Nat.find hEx
  obtain ⟨hLmin_pos, ψ, hψ_null, hψ_sum⟩ := Nat.find_spec hEx
  have hmin : ∀ L < Lmin, ¬ P L := fun L hL ↦ Nat.find_min hEx hL
  have hodd : ∃ w : Fin (n + 1), Odd (ψ w) := by
    by_contra hall
    push Not at hall
    have heven := hall
    let ψ' : Fin (n + 1) → ℤ := fun i ↦ ψ i / 2
    have hψ_eq : ∀ i : Fin (n + 1), ψ i = 2 * ψ' i := fun i ↦ by
      rcases heven i with ⟨k, hk⟩
      dsimp [ψ']
      omega
    have hψ'_null : binomialMatrix n d *ᵥ (fun i ↦ (ψ' i : ℝ)) = 0 := by
      have hcast : (fun i ↦ (ψ i : ℝ)) = (2 : ℝ) • (fun i ↦ (ψ' i : ℝ)) := by
        funext i
        simp [hψ_eq i]
      rw [hcast, Matrix.mulVec_smul] at hψ_null
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hψ_null
    have hnatAbs : ∀ i : Fin (n + 1), (ψ i).natAbs = 2 * (ψ' i).natAbs := fun i ↦ by
      rw [hψ_eq i, Int.natAbs_mul]
      norm_num
    have hsum' : 2 * (∑ i : Fin (n + 1), (ψ' i).natAbs) = Lmin := by
      dsimp [Lmin]
      rw [Finset.mul_sum, ← hψ_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hnatAbs i).symm
    let L' : ℕ := ∑ i : Fin (n + 1), (ψ' i).natAbs
    have hL'_pos : 0 < L' := by omega
    have hL'_lt : L' < Lmin := by omega
    exact hmin L' hL'_lt ⟨hL'_pos, ψ', hψ'_null, rfl⟩
  rcases hodd with ⟨w, hw⟩
  refine ⟨ψ, w, hψ_null, hw, fun φ hφ_ne hφ_null ↦ ?_⟩
  have hφ_pos : 0 < ∑ i : Fin (n + 1), (φ i).natAbs := by
    have hne : ∃ i, φ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ_ne (funext hall)
    rcases hne with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i₀, Finset.mem_univ i₀, Int.natAbs_pos.mpr hi₀⟩
  have hle : Lmin ≤ ∑ i : Fin (n + 1), (φ i).natAbs :=
    Nat.find_le ⟨hφ_pos, φ, hφ_null, rfl⟩
  rw [← natCast_sum_natAbs_eq_l1Norm ψ, ← natCast_sum_natAbs_eq_l1Norm φ, hψ_sum]
  exact_mod_cast hle

/-- **Lemma 30 (Explicit Constant)**: for any $r \ge 0$, there exists $N$ such that for all
$n \ge N$, there is some weight $w \in \{0, \dots, n\}$ for which every symmetric torus polynomial
$\varepsilon$-approximating $\Delta_w$ with $\varepsilon \le 2^{-4 (\log n)^{r+1}}$ has degree
at least $\frac{1}{10} \sqrt{n (\log n)^r}$. -/
theorem lemma_30_explicit (r : ℝ) (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∃ w : Fin (n + 1),
      ∀ (ε : ℝ), 0 ≤ ε →
        ε ≤ (2 : ℝ) ^ (-((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1))) →
        ∀ P : MvPolynomial (Fin n) ℝ,
          IsSymTorusApprox P ε (deltaFunc n w.val) →
          (1 / 10 : ℝ) * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤ (P.totalDegree : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := log_rpow_le_self_eventually r hr
  refine ⟨max N₀ 100, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn
  have hn4 : 4 ≤ n := by omega
  have hlog_gt : (1 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) (by exact_mod_cast hn4))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_r_le : (Real.log (n : ℝ)) ^ r ≤ (n : ℝ) := hN₀ n hnN₀
  have hlog_r_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ r :=
    Real.one_le_rpow hlog_gt.le hr
  let R : ℝ := (1 / 10 : ℝ) * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r)
  let d : ℕ := Nat.floor R
  have hd_le : (d : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hR_lt : R < (d : ℝ) + 1 := Nat.lt_floor_add_one R
  have h1_le_R : (1 : ℝ) ≤ R := by
    have h100 : (100 : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ r := by
      have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      nlinarith
    have hsqrt : (10 : ℝ) ≤ Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) := by
      rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
        show (10 : ℝ) ^ 2 = 100 by norm_num]
      exact Real.sqrt_le_sqrt h100
    dsimp [R]
    linarith
  have hd1 : 1 ≤ d := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast h1_le_R)
  have hR_le_n10 : R ≤ (n : ℝ) / 10 := by
    have hmul : (n : ℝ) * (Real.log (n : ℝ)) ^ r ≤ (n : ℝ) ^ 2 := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
      calc (n : ℝ) * (Real.log (n : ℝ)) ^ r ≤ (n : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_r_le hn_nonneg
        _ = (n : ℝ) ^ 2 := by ring
    have hsqrt : Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤ (n : ℝ) := by
      calc Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt hmul
        _ = (n : ℝ) := Real.sqrt_sq (by positivity)
    dsimp [R]
    linarith
  have h10d_le : 10 * d ≤ n := by
    have hr' : (10 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hr'
  have hdn : d ≤ n := by omega
  have hm : 1 ≤ n - d := by omega
  have hn_le_2m : (n : ℝ) ≤ 2 * ((n - d : ℕ) : ℝ) := by
    have h : n ≤ 2 * (n - d) := by omega
    exact_mod_cast h
  obtain ⟨z, hz, hl1_z⟩ := lemma_29 (n + 1) (n - d) hm (symBasisMatrix n d)
    (linearIndependent_col_symBasisMatrix n d)
  let ψ₀ : Fin (n + 1) → ℤ := symBasisMatrixInt n d *ᵥ z
  have hψ₀_ne : ψ₀ ≠ 0 := symBasisMatrixInt_mulVec_ne_zero hz
  have hψ₀_null : binomialMatrix n d *ᵥ (fun i ↦ (ψ₀ i : ℝ)) = 0 :=
    (mem_nullspace_symBinomMatrix_int_iff n d hdn ψ₀).mpr ⟨z, rfl⟩
  obtain ⟨ψ, w, hψ_null, hψ_odd, hψ_min⟩ :=
    exists_odd_nullspace_small_l1 n d ⟨ψ₀, hψ₀_ne, hψ₀_null⟩
  have hl1_ψ_le : l1Norm (fun i ↦ (ψ i : ℝ)) ≤ l1Norm (fun i ↦ (ψ₀ i : ℝ)) :=
    hψ_min ψ₀ hψ₀_ne hψ₀_null
  have h2l1_lt : 2 * l1Norm (fun i ↦ (ψ i : ℝ)) <
      (2 : ℝ) ^ ((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by
    have hsqrt_mn : Real.sqrt (((n - d) * (n + 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have h : (n - d) * (n + 1) ≤ (n + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
      have hr' : (((n - d) * (n + 1) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h
      calc Real.sqrt (((n - d) * (n + 1) : ℕ) : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt hr'
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hdet_pos : 0 < ((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det :=
      Matrix.det_transpose_mul_pos (linearIndependent_col_symBasisMatrix n d)
    have hdet_le := det_symBasisMatrix_transpose_mul_le n d (by omega) hd1 hdn
    have hexp_pos : (0 : ℝ) ≤ 1 / (2 * ((n - d : ℕ) : ℝ)) := by positivity
    have hdet_rpow : (((symBasisMatrix n d)ᵀ * symBasisMatrix n d).det) ^
          ((1 : ℝ) / (2 * ((n - d : ℕ) : ℝ))) ≤
        ((2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ))) ^
          ((1 : ℝ) / (2 * ((n - d : ℕ) : ℝ))) :=
      Real.rpow_le_rpow hdet_pos.le hdet_le hexp_pos
    have hdet_eq : ((2 : ℝ) ^ ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ))) ^
          ((1 : ℝ) / (2 * ((n - d : ℕ) : ℝ))) =
        (2 : ℝ) ^ (((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) / (2 * ((n - d : ℕ) : ℝ))) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hlog_r1 : (Real.log (n : ℝ)) ^ r * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (r + 1) :=
      (Real.rpow_add_one hlog_pos.ne' r).symm
    have hdsq_le : (d : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ r) := by
      have hsq : (d : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2
      have hRsq : R ^ 2 = (1 / 100 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ r) := by
        dsimp [R]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rwa [hRsq] at hsq
    have hexp_bound : ((15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)) / (2 * ((n - d : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1) := by
      have hm_pos : (0 : ℝ) < 2 * ((n - d : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hm_pos]
      have hnum : (15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ) ≤
          (15 / 100 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by
        have h := mul_le_mul_of_nonneg_right hdsq_le hlog_pos.le
        calc (15 : ℝ) * (d : ℝ) ^ 2 * Real.log (n : ℝ)
            ≤ (15 : ℝ) * ((1 / 100 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ r) *
                Real.log (n : ℝ)) := by linarith
          _ = (15 / 100 : ℝ) * ((n : ℝ) * ((Real.log (n : ℝ)) ^ r * Real.log (n : ℝ))) := by ring
          _ = (15 / 100 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by rw [hlog_r1]
      have hden : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1) * (n : ℝ) ≤
          (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1) * (2 * ((n - d : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hn_le_2m (by positivity)
      have hn_r1 : (15 / 100 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) ≤
          (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1) * (n : ℝ) := by
        have h : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (r + 1) := by positivity
        linarith
      linarith
    have hlog_le_r1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (r + 1) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_gt.le (by linarith : 1 ≤
        r + 1)
    have h2n1_le : 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((3 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) :=
      le_trans (two_mul_add_one_le_two_rpow_three_log hn4)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hcast : (fun i ↦ (ψ₀ i : ℝ)) = symBasisMatrix n d *ᵥ (fun j ↦ (z j : ℝ)) :=
      symBasisMatrixInt_mulVec_cast z
    have hl1_ψ₀_bound : 2 * l1Norm (fun i ↦ (ψ₀ i : ℝ)) ≤
        (2 : ℝ) ^ ((7 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by
      rw [hcast]
      have hmul := mul_le_mul hsqrt_mn (le_trans hdet_rpow (hdet_eq ▸
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound))
        (by positivity) (by positivity)
      have h1 : 2 * l1Norm (symBasisMatrix n d *ᵥ fun j ↦ (z j : ℝ)) ≤
          2 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by
        linarith [hl1_z]
      calc 2 * l1Norm (symBasisMatrix n d *ᵥ fun j ↦ (z j : ℝ))
          ≤ 2 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := h1
        _ ≤ (2 : ℝ) ^ ((3 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_right h2n1_le (by positivity)
        _ = (2 : ℝ) ^ ((7 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1
            ring
    have : 0 < (Real.log (n : ℝ)) ^ (r + 1) := by positivity
    have h72_lt4 : (2 : ℝ) ^ ((7 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) <
        (2 : ℝ) ^ ((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    exact lt_of_le_of_lt (le_trans (by linarith) hl1_ψ₀_bound) h72_lt4
  refine ⟨w, fun ε hε hε_le P hP ↦ ?_⟩
  have hl1_ψ_pos : 0 < l1Norm (fun i ↦ (ψ i : ℝ)) := by
    refine l1Norm_pos_of_ne_zero fun h0 ↦ ?_
    have h := Int.cast_eq_zero.mp (congrFun h0 w)
    rw [h] at hψ_odd
    exact absurd hψ_odd (by decide)
  have hε_lt : ε < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) := by
    have : 0 < (2 : ℝ) ^ ((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by positivity
    have h1 : (2 : ℝ) ^ (-((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1))) =
        1 / (2 : ℝ) ^ ((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
    have h2 : 1 / (2 : ℝ) ^ ((4 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1)) <
        1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) :=
      one_div_lt_one_div_of_lt (by positivity) h2l1_lt
    exact lt_of_le_of_lt hε_le (h1 ▸ h2)
  have hodd_sum : Odd (∑ i : Fin (n + 1), ((deltaSym n w i).toNat : ℤ) * ψ i) := by
    have hsum : ∑ i : Fin (n + 1), ((deltaSym n w i).toNat : ℤ) * ψ i = ψ w := by
      rw [Finset.sum_eq_single w]
      · simp [deltaSym_eq]
      · intro i _ hi
        simp [deltaSym_eq, hi]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rwa [hsum]
  have hgood : ∀ Z : Fin (n + 1) → ℤ, IsGoodSym d (deltaSym n w) ε Z :=
    fun Z ↦ isGoodSym_of_lemma_20 hψ_null hodd_sum Z hε_lt
  have hsym : ofWeightProfile (deltaSym n w) = deltaFunc n w.val :=
    funext (ofWeightProfile_deltaSym n w)
  have hdeg_lt : d < P.totalDegree := by
    have h19 := (theorem_19 hε (deltaSym n w)).mpr hgood
    exact h19 P (hsym ▸ hP)
  have hlt : (d : ℝ) + 1 ≤ (P.totalDegree : ℝ) := by exact_mod_cast hdeg_lt
  exact le_trans hR_lt.le hlt

/-- **Lemma 30**: for any $r \ge 0$, there exist $c_1, c_2 > 0$ and $N \in \mathbb{N}$ such that
for all $n \ge N$, there is some $w \in \{0, \dots, n\}$ for which every symmetric torus polynomial
$\varepsilon$-approximating $\Delta_w$ with $\varepsilon \le 2^{-c_1 (\log n)^{r+1}}$ has degree at
least $c_2 \sqrt{n (\log n)^r}$. -/
theorem lemma_30 (r : ℝ) (hr : 0 ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∃ w : Fin (n + 1),
      ∀ (ε : ℝ), 0 ≤ ε →
        ε ≤ (2 : ℝ) ^ (-(c₁ * (Real.log (n : ℝ)) ^ (r + 1))) →
        ∀ P : MvPolynomial (Fin n) ℝ,
          IsSymTorusApprox P ε (deltaFunc n w.val) →
          c₂ * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤ (P.totalDegree : ℝ) := by
  obtain ⟨N, hN⟩ := lemma_30_explicit r hr
  exact ⟨4, 1 / 10, by norm_num, by norm_num, N, hN⟩

/-! ### Section 4: Lemma 31 — Reduction from $\mathrm{MAJORITY}$ to $\Delta_w$ -/

private lemma canonPt_weight (N s : ℕ) (hs : s ≤ N) :
    weight (setToBitString (Finset.univ.filter fun j : Fin N ↦ j.val < s)) = s := by
  rw [weight_setToBitString]
  let f : {j : ℕ // j ∈ Finset.range s} → Fin N :=
    fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hs⟩
  have heq : (Finset.univ.filter fun j : Fin N ↦ j.val < s) =
      (Finset.range s).attach.image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, f]
    constructor
    · intro hj
      exact ⟨j.val, Finset.mem_range.mpr hj, rfl⟩
    · rintro ⟨a, ha, hja⟩
      have hval : a = j.val := congrArg Fin.val hja
      rw [← hval]
      exact Finset.mem_range.mp ha
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private lemma delta_eq_decide_sub (w k : ℕ) :
    bitVal ℝ (decide (k = w)) = bitVal ℝ (decide (w ≤ k)) - bitVal ℝ (decide (w + 1 ≤ k)) := by
  by_cases hlt : k < w
  · have h1 : ¬ k = w := by omega
    have h2 : ¬ w ≤ k := by omega
    have h3 : ¬ w + 1 ≤ k := by omega
    simp [h1, h2, h3, bitVal_false]
  · by_cases heq : k = w
    · subst heq
      have h3 : ¬ k + 1 ≤ k := by omega
      simp [h3, bitVal_true, bitVal_false]
    · have h2 : w ≤ k := by omega
      have h3 : w + 1 ≤ k := by omega
      simp [heq, h2, h3, bitVal_true, bitVal_false]

private lemma symTorusApprox_shift_sub {N m d : ℕ}
    (hm_add : m + (N + 1) / 2 ≤ N) {ε : ℝ} (hε : 0 ≤ ε)
    (P : MvPolynomial (Fin N) ℝ) (hPdeg : P.totalDegree ≤ d)
    (hP : IsSymTorusApprox P ε (Cslib.majority N)) (w : Fin (m + 1)) :
    ∃ Q : MvPolynomial (Fin m) ℝ,
      Q.totalDegree ≤ d ∧ IsSymTorusApprox Q (2 * ε) (deltaFunc m w.val) := by
  rcases hP with ⟨hPsym, ⟨Z_full, hZ_full⟩⟩
  obtain ⟨p, hp_deg, hp_eval⟩ := exists_univarPoly_of_symMvPoly P hPsym hPdeg
  let t₀ : ℕ := (N + 1) / 2
  let canonPt : ℕ → BitString N :=
    fun s ↦ setToBitString (Finset.univ.filter fun j : Fin N ↦ j.val < s)
  let zCanon : ℕ → ℤ := fun s ↦ if s ≤ N then Z_full (canonPt s) else 0
  have hz_bound : ∀ s : ℕ, s ≤ N →
      |p.eval (s : ℝ) - bitVal ℝ (decide (t₀ ≤ s)) / 2 - (zCanon s : ℝ)| ≤ ε := by
    intro s hs
    have hwt : weight (canonPt s) = s := canonPt_weight N s hs
    have hev : p.eval (s : ℝ) = evalBool P (canonPt s) := by
      rw [hp_eval (canonPt s), hwt]
    have hmaj : Cslib.majority N (canonPt s) = decide (t₀ ≤ s) := by
      rw [← ofWeightProfile_majSym, ofWeightProfile_of_weight_eq (majSym N) ⟨s, by omega⟩ hwt,
        majSym_eq]
      simp only [decide_eq_decide]
      omega
    have hz : zCanon s = Z_full (canonPt s) := ite_eq_left_iff.mpr fun h ↦ absurd hs h
    rw [hev, ← hmaj, hz]
    exact hZ_full (canonPt s)
  let p₁ : Polynomial ℝ := p.comp (Polynomial.X + Polynomial.C ((t₀ - w.val : ℕ) : ℝ))
  let p₂ : Polynomial ℝ :=
    if w.val = m then 0 else p.comp (Polynomial.X + Polynomial.C ((t₀ - (w.val + 1) : ℕ) : ℝ))
  let q : Polynomial ℝ := p₁ - p₂
  have hp₁_deg : p₁.natDegree ≤ d := by
    have hcomp := Polynomial.natDegree_comp_le (p := p)
      (q := Polynomial.X + Polynomial.C ((t₀ - w.val : ℕ) : ℝ))
    have hlin : (Polynomial.X + Polynomial.C ((t₀ - w.val : ℕ) : ℝ)).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    calc p₁.natDegree ≤ p.natDegree *
          (Polynomial.X + Polynomial.C ((t₀ - w.val : ℕ) : ℝ)).natDegree := hcomp
      _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ hlin
      _ = p.natDegree := mul_one _
      _ ≤ d := hp_deg
  have hp₂_deg : p₂.natDegree ≤ d := by
    dsimp [p₂]
    split_ifs
    · simp
    · have hcomp := Polynomial.natDegree_comp_le (p := p)
        (q := Polynomial.X + Polynomial.C ((t₀ - (w.val + 1) : ℕ) : ℝ))
      have hlin : (Polynomial.X + Polynomial.C ((t₀ - (w.val + 1) : ℕ) : ℝ)).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      calc (p.comp (Polynomial.X + Polynomial.C ((t₀ - (w.val + 1) : ℕ) : ℝ))).natDegree
          ≤ p.natDegree *
            (Polynomial.X + Polynomial.C ((t₀ - (w.val + 1) : ℕ) : ℝ)).natDegree := hcomp
        _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ hlin
        _ = p.natDegree := mul_one _
        _ ≤ d := hp_deg
  have hq_deg : q.natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le p₁ p₂) (max_le hp₁_deg hp₂_deg)
  let Q : MvPolynomial (Fin m) ℝ := symPolyOfUnivariate m q
  have hQsym : Q.IsSymmetric := isSymmetric_symPolyOfUnivariate m q
  have hQdeg : Q.totalDegree ≤ q.natDegree := totalDegree_symPolyOfUnivariate_le m q
  refine ⟨Q, le_trans hQdeg hq_deg, hQsym, ?_⟩
  let ZQ : BitString m → ℤ := fun a ↦
    let k := weight a
    let z₁ := zCanon (k + (t₀ - w.val))
    let z₂ := if w.val = m then 0 else zCanon (k + (t₀ - (w.val + 1)))
    z₁ - z₂
  refine ⟨ZQ, fun a ↦ ?_⟩
  have hwm : w.val ≤ m := Nat.lt_succ_iff.mp w.isLt
  let k : ℕ := weight a
  have hkm : k ≤ m := weight_le_card a
  have hs₁_le : k + (t₀ - w.val) ≤ N := by omega
  have hdec₁ : decide (t₀ ≤ k + (t₀ - w.val)) = decide (w.val ≤ k) := by
    congr 1
    exact propext (by omega : t₀ ≤ k + (t₀ - w.val) ↔ w.val ≤ k)
  have hb₁ : |p₁.eval (k : ℝ) - bitVal ℝ (decide (w.val ≤ k)) / 2 -
      (zCanon (k + (t₀ - w.val)) : ℝ)| ≤ ε := by
    have hev : p₁.eval (k : ℝ) = p.eval ((k + (t₀ - w.val) : ℕ) : ℝ) := by
      simp [p₁, Polynomial.eval_comp, Nat.cast_add]
    rw [hev, ← hdec₁]
    exact hz_bound (k + (t₀ - w.val)) hs₁_le
  let z₂ : ℤ := if w.val = m then 0 else zCanon (k + (t₀ - (w.val + 1)))
  have hb₂ : |p₂.eval (k : ℝ) - bitVal ℝ (decide (w.val + 1 ≤ k)) / 2 - (z₂ : ℝ)| ≤ ε := by
    by_cases hwm_eq : w.val = m
    · have hnot : ¬ m + 1 ≤ k := by omega
      simp [p₂, z₂, hwm_eq, hnot, bitVal_false, hε]
    · have hs₂_le : k + (t₀ - (w.val + 1)) ≤ N := by omega
      have hdec₂ : decide (t₀ ≤ k + (t₀ - (w.val + 1))) = decide (w.val + 1 ≤ k) := by
        congr 1
        exact propext (by omega : t₀ ≤ k + (t₀ - (w.val + 1)) ↔ w.val + 1 ≤ k)
      have hev : p₂.eval (k : ℝ) = p.eval ((k + (t₀ - (w.val + 1)) : ℕ) : ℝ) := by
        simp [p₂, hwm_eq, Polynomial.eval_comp, Nat.cast_add]
      have hz₂_eq : z₂ = zCanon (k + (t₀ - (w.val + 1))) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hwm_eq
      rw [hev, ← hdec₂, hz₂_eq]
      exact hz_bound (k + (t₀ - (w.val + 1))) hs₂_le
  have hQ_eq : evalBool Q a = p₁.eval (k : ℝ) - p₂.eval (k : ℝ) := by
    rw [evalBool_symPolyOfUnivariate]
    simp [q, k]
  have hdelta_eq : bitVal ℝ (deltaFunc m w.val a) =
      bitVal ℝ (decide (w.val ≤ k)) - bitVal ℝ (decide (w.val + 1 ≤ k)) := by
    have hd : deltaFunc m w.val a = decide (k = w.val) := by
      rw [← ofWeightProfile_deltaSym, ofWeightProfile_of_weight_eq (deltaSym m w)
        ⟨k, Nat.lt_succ_of_le (weight_le_card a)⟩ rfl, deltaSym_eq]
      simp [Fin.ext_iff, k]
    rw [hd]
    exact delta_eq_decide_sub w.val k
  have hdiff : evalBool Q a - bitVal ℝ (deltaFunc m w.val a) / 2 - (ZQ a : ℝ) =
      (p₁.eval (k : ℝ) - bitVal ℝ (decide (w.val ≤ k)) / 2 -
        (zCanon (k + (t₀ - w.val)) : ℝ)) -
      (p₂.eval (k : ℝ) - bitVal ℝ (decide (w.val + 1 ≤ k)) / 2 - (z₂ : ℝ)) := by
    rw [hQ_eq, hdelta_eq]
    dsimp [ZQ, k, z₂]
    push_cast
    ring
  rw [hdiff]
  calc |(p₁.eval (k : ℝ) - bitVal ℝ (decide (w.val ≤ k)) / 2 -
          (zCanon (k + (t₀ - w.val)) : ℝ)) -
        (p₂.eval (k : ℝ) - bitVal ℝ (decide (w.val + 1 ≤ k)) / 2 - (z₂ : ℝ))|
      ≤ |p₁.eval (k : ℝ) - bitVal ℝ (decide (w.val ≤ k)) / 2 -
          (zCanon (k + (t₀ - w.val)) : ℝ)| +
        |p₂.eval (k : ℝ) - bitVal ℝ (decide (w.val + 1 ≤ k)) / 2 - (z₂ : ℝ)| := abs_sub _ _
    _ ≤ ε + ε := add_le_add hb₁ hb₂
    _ = 2 * ε := by ring

/-- **Lemma 31 (Pointwise Even Reduction)**: a degree-$\le d$ symmetric torus
$\varepsilon$-approximator for $\mathrm{MAJORITY}_{2n}$ yields a degree-$\le d$ symmetric torus
$(2\varepsilon)$-approximator for $\Delta_w$ on $n$ variables for every $w \in \{0, \dots, n\}$. -/
theorem lemma_31_pointwise {n d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (P : MvPolynomial (Fin (2 * n)) ℝ) (hPdeg : P.totalDegree ≤ d)
    (hP : IsSymTorusApprox P ε (Cslib.majority (2 * n))) (w : Fin (n + 1)) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      Q.totalDegree ≤ d ∧ IsSymTorusApprox Q (2 * ε) (deltaFunc n w.val) :=
  symTorusApprox_shift_sub (N := 2 * n) (m := n) (by omega) hε P hPdeg hP w

/-- **Lemma 31 (Pointwise Half Reduction)**: for $n \ge 2$, a degree-$\le d$ symmetric torus
$\varepsilon$-approximator for $\mathrm{MAJORITY}_n$ yields a degree-$\le d$ symmetric torus
$(2\varepsilon)$-approximator for $\Delta_w$ on $\lfloor n / 2 \rfloor$ variables for every
$w \in \{0, \dots, \lfloor n / 2 \rfloor\}$. -/
theorem lemma_31_half {n d : ℕ} (_hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ d)
    (hP : IsSymTorusApprox P ε (Cslib.majority n)) (w : Fin (n / 2 + 1)) :
    ∃ Q : MvPolynomial (Fin (n / 2)) ℝ,
      Q.totalDegree ≤ d ∧ IsSymTorusApprox Q (2 * ε) (deltaFunc (n / 2) w.val) :=
  symTorusApprox_shift_sub (N := n) (m := n / 2) (by omega) hε P hPdeg hP w

private lemma add_rpow_sub_ge {a b p : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ≤ (a + b) ^ p := by
  have ha_pos : 0 < a := by linarith
  have hab_nonneg : 0 ≤ a + b := by linarith
  have h1 : a ^ (p - 1) ≤ (a + b) ^ (p - 1) :=
    Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
  have h2 : a ^ (p - 1) * (a + b) ≤ (a + b) ^ (p - 1) * (a + b) :=
    mul_le_mul_of_nonneg_right h1 hab_nonneg
  have h3 : (a + b) ^ (p - 1) * (a + b) = (a + b) ^ p := by
    have hab_pos : 0 < a + b := by linarith
    rw [← Real.rpow_add_one hab_pos.ne' (p - 1), sub_add_cancel]
  have h4 : a ^ (p - 1) * (a + b) = a ^ p + b * a ^ (p - 1) := by
    rw [mul_add, ← Real.rpow_add_one ha_pos.ne' (p - 1), sub_add_cancel, mul_comm b (a ^ (p - 1))]
  have hap1 : 1 ≤ a ^ (p - 1) := Real.one_le_rpow ha (by linarith)
  have hble : b ≤ b * a ^ (p - 1) := le_mul_of_one_le_right hb hap1
  linarith

/-- **Lemma 31 (Asymptotic Reduction)**: if $\mathrm{MAJORITY}_n$ is
$2^{-c (\log n)^{r+1}}$-approximated ($c \ge 2$) by symmetric torus polynomials of degree
$d(n) = o(\sqrt{n (\log n)^r})$, then for some $d'(n) = o(\sqrt{n (\log n)^r})$, every $\Delta_w$
is $2^{-c (\log n)^{r+1}}$-approximated by symmetric torus polynomials of degree $\le d'(n)$. -/
theorem lemma_31 (r : ℝ) (hr : 0 ≤ r) (c : ℝ) (hc : 2 ≤ c) (d : ℕ → ℕ)
    (hd : Filter.Tendsto
      (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r))
      Filter.atTop (nhds 0))
    (hMaj : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ d n ∧
      IsSymTorusApprox P ((2 : ℝ) ^ (-(c * (Real.log (n : ℝ)) ^ (r + 1)))) (Cslib.majority n)) :
    ∃ (d' : ℕ → ℕ),
      Filter.Tendsto
        (fun n : ℕ ↦ (d' n : ℝ) / Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r))
        Filter.atTop (nhds 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin (n + 1), ∃ Q : MvPolynomial (Fin n) ℝ,
        Q.totalDegree ≤ d' n ∧
        IsSymTorusApprox Q ((2 : ℝ) ^ (-(c * (Real.log (n : ℝ)) ^ (r + 1))))
          (deltaFunc n w.val) := by
  let d' : ℕ → ℕ := fun n ↦ d (2 * n)
  refine ⟨d', ?_, ?_⟩
  · let C : ℝ := Real.sqrt (2 * (2 : ℝ) ^ r)
    have h2n_tend : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hcomp : Filter.Tendsto
        (fun n : ℕ ↦ C * ((d (2 * n) : ℝ) / Real.sqrt (((2 * n : ℕ) : ℝ) *
          (Real.log ((2 * n : ℕ) : ℝ)) ^ r)))
        Filter.atTop (nhds 0) := by
      simpa using Filter.Tendsto.const_mul C (hd.comp h2n_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ by positivity⟩
    · refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
        (lt_of_lt_of_le one_lt_log_three
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn))).le
      have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
      have hlog2n_eq : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log (n : ℝ) := by
        push_cast
        exact Real.log_mul (by norm_num) hn_pos.ne'
      have hlog2n_le : Real.log ((2 * n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [hlog2n_eq]
        linarith
      have hrpow_le : (Real.log ((2 * n : ℕ) : ℝ)) ^ r ≤ (2 : ℝ) ^ r * (Real.log (n : ℝ)) ^ r := by
        calc (Real.log ((2 * n : ℕ) : ℝ)) ^ r ≤ (2 * Real.log (n : ℝ)) ^ r :=
              Real.rpow_le_rpow (by rw [hlog2n_eq]; positivity) hlog2n_le hr
          _ = (2 : ℝ) ^ r * (Real.log (n : ℝ)) ^ r :=
              Real.mul_rpow (by norm_num) (by linarith)
      have hsqrt_le : Real.sqrt (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ r) ≤
          C * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) := by
        have hprod : ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ r ≤
            (2 * (2 : ℝ) ^ r) * ((n : ℝ) * (Real.log (n : ℝ)) ^ r) := by
          push_cast
          calc 2 * (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ r
              ≤ 2 * (n : ℝ) * ((2 : ℝ) ^ r * (Real.log (n : ℝ)) ^ r) := by
                have heq : (Real.log ((2 * n : ℕ) : ℝ)) ^ r =
                    (Real.log (2 * (n : ℝ))) ^ r := by push_cast; rfl
                rw [← heq]
                exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
            _ = (2 * (2 : ℝ) ^ r) * ((n : ℝ) * (Real.log (n : ℝ)) ^ r) := by ring
        calc Real.sqrt (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ r)
            ≤ Real.sqrt ((2 * (2 : ℝ) ^ r) * ((n : ℝ) * (Real.log (n : ℝ)) ^ r)) :=
              Real.sqrt_le_sqrt hprod
          _ = C * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) :=
              Real.sqrt_mul (by positivity) _
      have hden_pos : 0 < Real.sqrt (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ r) := by
        have hlog2n_pos : 0 < Real.log ((2 * n : ℕ) : ℝ) := by
          linarith [hlog2n_eq, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        exact Real.sqrt_pos.mpr (by positivity)
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (d (2 * n))) hden_pos hsqrt_le
      calc (d' n : ℝ) / Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r)
          = C * ((d (2 * n) : ℝ) / (C * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r))) := by
            have hC_ne : C ≠ 0 := by positivity
            dsimp [d']
            field_simp [hC_ne]
        _ ≤ C * ((d (2 * n) : ℝ) /
              Real.sqrt (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ r)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
  · rcases hMaj with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 3, fun n hn w ↦ ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₀' : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnN₀ : N₀ ≤ 2 * n := by omega
    obtain ⟨P, hPdeg, hP⟩ := hN₀ (2 * n) hnN₀
    let ε₂ : ℝ := (2 : ℝ) ^ (-(c * (Real.log ((2 * n : ℕ) : ℝ)) ^ (r + 1)))
    have hε₂_nonneg : 0 ≤ ε₂ := by positivity
    obtain ⟨Q, hQdeg, hQ⟩ := lemma_31_pointwise hε₂_nonneg P hPdeg hP w
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      (lt_of_lt_of_le one_lt_log_three
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))).le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2n_eq : Real.log ((2 * n : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log 2 := by
      push_cast
      rw [Real.log_mul (by norm_num) hn_pos.ne', add_comm]
    have hpow_ge : (Real.log (n : ℝ)) ^ (r + 1) + Real.log 2 ≤
        (Real.log ((2 * n : ℕ) : ℝ)) ^ (r + 1) := by
      rw [hlog2n_eq]
      exact add_rpow_sub_ge hlog_ge1 (Real.log_nonneg (by norm_num)) (by linarith)
    have h2ε₂_le : 2 * ε₂ ≤ (2 : ℝ) ^ (-(c * (Real.log (n : ℝ)) ^ (r + 1))) := by
      have hexp : 1 - c * (Real.log ((2 * n : ℕ) : ℝ)) ^ (r + 1) ≤
          -(c * (Real.log (n : ℝ)) ^ (r + 1)) := by
        have h1 : 1 < c * Real.log 2 := by nlinarith [one_lt_two_mul_log_two]
        have h2 : c * (Real.log (n : ℝ)) ^ (r + 1) + c * Real.log 2 ≤
            c * (Real.log ((2 * n : ℕ) : ℝ)) ^ (r + 1) := by
          nlinarith
        linarith
      calc 2 * ε₂ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(c * (Real.log ((2 * n : ℕ) : ℝ)) ^ (r +
        1))) := by
            simp [ε₂]
        _ = (2 : ℝ) ^ (1 - c * (Real.log ((2 * n : ℕ) : ℝ)) ^ (r + 1)) := by
            rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
        _ ≤ (2 : ℝ) ^ (-(c * (Real.log (n : ℝ)) ^ (r + 1))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact ⟨Q, hQdeg, hQ.1, hQ.2.mono h2ε₂_le⟩

/-! ### Section 5: Theorem 4 & Theorem 28 — Lower Bounds for $\mathrm{MAJORITY}_n$ -/

/-- **Theorem 4** ([4, Corollary 23]): any symmetric torus polynomial that
$\frac{1}{20n}$-approximates $\mathrm{MAJORITY}_n$ must have degree
$\Omega(\sqrt{n / \log n})$. -/
theorem theorem_4 :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ P : MvPolynomial (Fin n) ℝ,
        IsSymTorusApprox P (1 / (20 * (n : ℝ))) (Cslib.majority n) →
        c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (P.totalDegree : ℝ) := by
  obtain ⟨c₀, hc₀, N₀, h7⟩ := theorem_7
  refine ⟨c₀ / Real.sqrt 3, by positivity, max (2 * N₀ + 2) 8, fun n hn P hP ↦ ?_⟩
  have hmN₀ : N₀ ≤ n / 2 := by
    have h := le_trans (le_max_left _ _) hn
    omega
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  let m : ℕ := n / 2
  have hm4 : 4 ≤ m := by omega
  have hm_le_n : m ≤ n := Nat.div_le_self n 2
  have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogm_le_n : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hm_le_n)
  obtain ⟨Q, hQdeg, hQ⟩ := lemma_31_half (by omega : 2 ≤ n)
    (by positivity : (0 : ℝ) ≤ 1 / (20 * (n : ℝ))) P le_rfl hP ⟨m, Nat.lt_succ_self m⟩
  have hε_le : 2 * (1 / (20 * (n : ℝ))) ≤ 1 / (20 * (m : ℝ)) := by
    have h2m_le_n : (2 * (m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
    rw [show 2 * (1 / (20 * (n : ℝ))) = 1 / (10 * (n : ℝ)) by ring,
      show 1 / (20 * (m : ℝ)) = 1 / (10 * (2 * (m : ℝ))) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hQ_and : IsSymTorusApprox Q (1 / (20 * (m : ℝ))) (andBool m) := by
    rw [← deltaFunc_top_eq_andBool m]
    exact ⟨hQ.1, hQ.2.mono hε_le⟩
  have hQ_lb := h7 m hmN₀ Q hQ_and
  have hdeg_le : (Q.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) := by exact_mod_cast hQdeg
  have hratio : (n : ℝ) / Real.log (n : ℝ) ≤ 3 * ((m : ℝ) / Real.log (m : ℝ)) := by
    calc (n : ℝ) / Real.log (n : ℝ)
        ≤ (3 * (m : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hn_le_3m (le_trans hlogm_pos.le hlogm_le_n)
      _ ≤ (3 * (m : ℝ)) / Real.log (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogm_pos hlogm_le_n
      _ = 3 * ((m : ℝ) / Real.log (m : ℝ)) := by ring
  have hsqrt : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
      Real.sqrt 3 * Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) :=
    (Real.sqrt_le_sqrt hratio).trans (by rw [Real.sqrt_mul (by norm_num)])
  have hdiv : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) / Real.sqrt 3 ≤
      Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) :=
    (div_le_iff₀' (by positivity : 0 < Real.sqrt 3)).mpr hsqrt
  have hlb : (c₀ / Real.sqrt 3) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
      c₀ * Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hc₀.le
  exact le_trans hlb (le_trans hQ_lb hdeg_le)

/-- **Theorem 28**: for any $r \ge 0$, there exist $c_1, c_2 > 0$ and $N \in \mathbb{N}$ such that
for all $n \ge N$ and $0 \le \varepsilon \le 2^{-c_1 (\log n)^{r+1}}$, every symmetric torus
polynomial $\varepsilon$-approximating $\mathrm{MAJORITY}_n$ has total degree at least
$c_2 \sqrt{n (\log n)^r}$. -/
theorem theorem_28 (r : ℝ) (hr : 0 ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (ε : ℝ), 0 ≤ ε →
        ε ≤ (2 : ℝ) ^ (-(c₁ * (Real.log (n : ℝ)) ^ (r + 1))) →
        ∀ P : MvPolynomial (Fin n) ℝ,
          IsSymTorusApprox P ε (Cslib.majority n) →
          c₂ * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤ (P.totalDegree : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := lemma_30_explicit r hr
  let c₂ : ℝ := (1 / 10 : ℝ) / Real.sqrt (3 * (2 : ℝ) ^ r)
  refine ⟨5, c₂, by norm_num, by positivity, max (2 * N₀ + 2) 16, fun n hn ε hε hε_le P hP ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hmN₀ : N₀ ≤ n / 2 := by
    have h := le_trans (le_max_left _ _) hn
    omega
  let m : ℕ := n / 2
  have hm8 : 8 ≤ m := by omega
  have hm_le_n : m ≤ n := Nat.div_le_self n 2
  have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
    have h : n ≤ 3 * m := by omega
    exact_mod_cast h
  have hn_le_msq : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h : n ≤ m * m := by
      have hm2 : 2 * m + 1 ≥ n := by omega
      nlinarith
    exact_mod_cast (by simpa [sq] using h : n ≤ m ^ 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogm_gt1 : (1 : ℝ) < Real.log (m : ℝ) :=
    lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤
      m)))
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlogm_gt1 (Real.log_le_log hm_pos (by exact_mod_cast hm_le_n))
  have hlogm_le_n : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hm_le_n)
  have hlogn_le_2m : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have h1 := Real.log_le_log hn_pos hn_le_msq
    rw [Real.log_pow] at h1
    simpa using h1
  have h2ε_le : 2 * ε ≤ (2 : ℝ) ^ (-((4 : ℝ) * (Real.log (m : ℝ)) ^ (r + 1))) := by
    have hlogm_r1 : (Real.log (m : ℝ)) ^ (r + 1) ≤ (Real.log (n : ℝ)) ^ (r + 1) :=
      Real.rpow_le_rpow hlogm_pos.le hlogm_le_n (by linarith)
    have hlogn_r1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (r + 1) :=
      Real.one_le_rpow hlogn_gt1.le (by linarith)
    have hexp : 1 - 5 * (Real.log (n : ℝ)) ^ (r + 1) ≤
      -((4 : ℝ) * (Real.log (m : ℝ)) ^ (r + 1)) := by
      linarith
    calc 2 * ε ≤ 2 * (2 : ℝ) ^ (-((5 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1))) := by linarith
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((5 : ℝ) * (Real.log (n : ℝ)) ^ (r + 1))) := by simp
      _ = (2 : ℝ) ^ (1 - 5 * (Real.log (n : ℝ)) ^ (r + 1)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-((4 : ℝ) * (Real.log (m : ℝ)) ^ (r + 1))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  obtain ⟨w, hw⟩ := hN₀ m hmN₀
  obtain ⟨Q, hQdeg, hQ⟩ := lemma_31_half (by omega : 2 ≤ n) hε P le_rfl hP w
  have hQ_lb := hw (2 * ε) (by linarith) h2ε_le Q hQ
  have hdeg_le : (Q.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) := by exact_mod_cast hQdeg
  have hm_r_lb : (n : ℝ) * (Real.log (n : ℝ)) ^ r ≤
      (3 * (2 : ℝ) ^ r) * ((m : ℝ) * (Real.log (m : ℝ)) ^ r) := by
    have hlogn_r : (Real.log (n : ℝ)) ^ r ≤ (2 : ℝ) ^ r * (Real.log (m : ℝ)) ^ r := by
      calc (Real.log (n : ℝ)) ^ r ≤ (2 * Real.log (m : ℝ)) ^ r :=
            Real.rpow_le_rpow (by linarith) hlogn_le_2m hr
        _ = (2 : ℝ) ^ r * (Real.log (m : ℝ)) ^ r :=
            Real.mul_rpow (by norm_num) hlogm_pos.le
    calc (n : ℝ) * (Real.log (n : ℝ)) ^ r ≤
      (3 * (m : ℝ)) * ((2 : ℝ) ^ r * (Real.log (m : ℝ)) ^ r) :=
          mul_le_mul hn_le_3m hlogn_r (by positivity) (by positivity)
      _ = (3 * (2 : ℝ) ^ r) * ((m : ℝ) * (Real.log (m : ℝ)) ^ r) := by ring
  have hsqrt_lb : c₂ * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤
      (1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * (Real.log (m : ℝ)) ^ r) := by
    have h1 : Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) ≤
        Real.sqrt (3 * (2 : ℝ) ^ r) * Real.sqrt ((m : ℝ) * (Real.log (m : ℝ)) ^ r) := by
      calc Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r)
          ≤ Real.sqrt ((3 * (2 : ℝ) ^ r) * ((m : ℝ) * (Real.log (m : ℝ)) ^ r)) :=
            Real.sqrt_le_sqrt hm_r_lb
        _ = Real.sqrt (3 * (2 : ℝ) ^ r) * Real.sqrt ((m : ℝ) * (Real.log (m : ℝ)) ^ r) :=
            Real.sqrt_mul (by positivity) _
    have hs_pos : 0 < Real.sqrt (3 * (2 : ℝ) ^ r) := by positivity
    have h2 : Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) / Real.sqrt (3 * (2 : ℝ) ^ r) ≤
        Real.sqrt ((m : ℝ) * (Real.log (m : ℝ)) ^ r) :=
      (div_le_iff₀' hs_pos).mpr h1
    calc c₂ * Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r)
        = (1 / 10 : ℝ) * (Real.sqrt ((n : ℝ) * (Real.log (n : ℝ)) ^ r) /
            Real.sqrt (3 * (2 : ℝ) ^ r)) := by dsimp [c₂]; ring
      _ ≤ (1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * (Real.log (m : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
  exact le_trans hsqrt_lb (le_trans hQ_lb hdeg_le)

end Papers.lipics_itcs_2026_88

end

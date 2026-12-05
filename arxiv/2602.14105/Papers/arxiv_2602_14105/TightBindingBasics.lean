module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2602_14105.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tight-Binding Lattice Basics, Continuum Limit & Transfer Matrix (`arXiv:2602.14105`)

Formalization of the one-dimensional tight-binding lattice model, cosine-band dispersion,
Brillouin-zone periodicity, sublattice symmetry, finite-difference continuum limit, and
scattering transfer-matrix formulation (with `L889`/`L894`/`L935` errata witnesses and repairs)
from Hatano and Ordonez (`arXiv:2602.14105v1`).

## Main declarations

* `Papers.arxiv_2602_14105.freeTBHam`, `Papers.arxiv_2602_14105.tbDiffOp`,
  `Papers.arxiv_2602_14105.tbHamiltonian_apply`: discrete lattice Schrödinger difference
  operators (`eqC10`, `eqC50`, `eq440`) matching `tbHamiltonian tb` on `TotalLattice`.
* `Papers.arxiv_2602_14105.planeWave`, `Papers.arxiv_2602_14105.sublatticeFlip`,
  `Papers.arxiv_2602_14105.fdSecondDiff_tendsto`,
  `Papers.arxiv_2602_14105.tbDiscretizedSchrodinger_tendsto`,
  `Papers.arxiv_2602_14105.dispersion_shift_tendsto`: cosine-band plane waves (`eqC20`,
  `eqC30`), `2π / a` Brillouin-zone periodicity, sublattice symmetry (`eqC150`, `eqC160`), and
  finite-difference continuum limits (`eqC70`--`eqC90d`).
* `Papers.arxiv_2602_14105.scatteringAnsatz`, `Papers.arxiv_2602_14105.tbEvenFactor`,
  `Papers.arxiv_2602_14105.tbOddFactor`, `Papers.arxiv_2602_14105.tbPoly`,
  `Papers.arxiv_2602_14105.transferMatrix`, `Papers.arxiv_2602_14105.transferMatrix_00`,
  `Papers.arxiv_2602_14105.transmission_ratio`: scattering connection system (`eq470`, `eq480`),
  transfer matrix (`eq490`), uniform-chain check, and `L889`/`L894`/`L935` disproof.

## Source correspondence

* `RMP-Hatano-Ordonez.tex`, Sec. 2.4 (`subsec2-4`: `eq420`, `eq440`, `eq450`, `eq470`, `eq480b`,
  `eq490`, `eq523`, `eq537`, `fig10`).
* `RMP-Hatano-Ordonez.tex`, App. C (`appC`: `eqC10`--`eqC160`).

## Formalization Notes

* `L889`/`L894`/`L935`: With `(C λ, 0)ᵀ` on the right-hand side of `eq490`, the `(1, 1)` entry
  of `T = M_L⁻¹ N_L M_R⁻¹ N_R` is `-P(λ) / (w₁³ λ (λ² - 1))`, so `A / C = T₁₁ λ` and
  `t_amp = C / A = 1 / (T₁₁ λ)` rather than `1 / T₁₁`; disproved on `uniformChainBenchmark`
  (`erratum_L894_disproof`).
-/

public section

namespace Papers.arxiv_2602_14105

open scoped Matrix Topology

noncomputable section

/-! ### 1. Discrete Tight-Binding Operator, Plane Waves, Sublattice Symmetry & Continuum Limit -/

/-- Free uniform tight-binding difference operator `(H_TB ψ)_n = -W (ψ_{n-1} + ψ_{n+1})`
(`eqC10`, `eqC50`). -/
def freeTBHam (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(W : ℂ) * (ψ (n - 1) + ψ (n + 1))

theorem freeTBHam_def (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    freeTBHam W ψ n = -(W : ℂ) * (ψ (n - 1) + ψ (n + 1)) := by rfl

@[simp, grind =]
theorem freeTBHam_apply (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    freeTBHam W ψ n = -(W : ℂ) * (ψ (n - 1) + ψ (n + 1)) := by rfl

/-- Tight-binding impurity difference operator on `ℤ → ℂ` (`eq440a`--`eq440e`). -/
def tbDiffOp (tb : TightBindingImpurity) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n = -1 then -(tb.W : ℂ) * ψ (-2) - (tb.W₁ : ℂ) * ψ 0
  else if n = 0 then -(tb.W₁ : ℂ) * ψ (-1) - (tb.W₁ : ℂ) * ψ 1 + (tb.V₀ : ℂ) * ψ 0
  else if n = 1 then -(tb.W₁ : ℂ) * ψ 0 - (tb.W₁ : ℂ) * ψ 2 + (tb.V₀ : ℂ) * ψ 1
  else if n = 2 then -(tb.W₁ : ℂ) * ψ 1 - (tb.W : ℂ) * ψ 3
  else -(tb.W : ℂ) * (ψ (n - 1) + ψ (n + 1))

theorem tbDiffOp_def (tb : TightBindingImpurity) (ψ : ℤ → ℂ) (n : ℤ) :
    tbDiffOp tb ψ n =
      if n = -1 then -(tb.W : ℂ) * ψ (-2) - (tb.W₁ : ℂ) * ψ 0
      else if n = 0 then -(tb.W₁ : ℂ) * ψ (-1) - (tb.W₁ : ℂ) * ψ 1 + (tb.V₀ : ℂ) * ψ 0
      else if n = 1 then -(tb.W₁ : ℂ) * ψ 0 - (tb.W₁ : ℂ) * ψ 2 + (tb.V₀ : ℂ) * ψ 1
      else if n = 2 then -(tb.W₁ : ℂ) * ψ 1 - (tb.W : ℂ) * ψ 3
      else -(tb.W : ℂ) * (ψ (n - 1) + ψ (n + 1)) := by rfl

@[simp, grind =]
theorem tbDiffOp_neg_one (tb : TightBindingImpurity) (ψ : ℤ → ℂ) :
    tbDiffOp tb ψ (-1) = -(tb.W : ℂ) * ψ (-2) - (tb.W₁ : ℂ) * ψ 0 := by
  simp [tbDiffOp_def]

@[simp, grind =]
theorem tbDiffOp_zero (tb : TightBindingImpurity) (ψ : ℤ → ℂ) :
    tbDiffOp tb ψ 0 = -(tb.W₁ : ℂ) * ψ (-1) - (tb.W₁ : ℂ) * ψ 1 + (tb.V₀ : ℂ) * ψ 0 := by
  simp [tbDiffOp_def]

@[simp, grind =]
theorem tbDiffOp_one (tb : TightBindingImpurity) (ψ : ℤ → ℂ) :
    tbDiffOp tb ψ 1 = -(tb.W₁ : ℂ) * ψ 0 - (tb.W₁ : ℂ) * ψ 2 + (tb.V₀ : ℂ) * ψ 1 := by
  simp [tbDiffOp_def]

@[simp, grind =]
theorem tbDiffOp_two (tb : TightBindingImpurity) (ψ : ℤ → ℂ) :
    tbDiffOp tb ψ 2 = -(tb.W₁ : ℂ) * ψ 1 - (tb.W : ℂ) * ψ 3 := by
  simp [tbDiffOp_def]

theorem tbDiffOp_of_le_neg_two (tb : TightBindingImpurity) (ψ : ℤ → ℂ) {n : ℤ} (hn : n ≤ -2) :
    tbDiffOp tb ψ n = -(tb.W : ℂ) * (ψ (n - 1) + ψ (n + 1)) := by
  have h1 : n ≠ -1 := by omega
  have h2 : n ≠ 0 := by omega
  have h3 : n ≠ 1 := by omega
  have h4 : n ≠ 2 := by omega
  simp [tbDiffOp_def, h1, h2, h3, h4]

theorem tbDiffOp_of_three_le (tb : TightBindingImpurity) (ψ : ℤ → ℂ) {n : ℤ} (hn : 3 ≤ n) :
    tbDiffOp tb ψ n = -(tb.W : ℂ) * (ψ (n - 1) + ψ (n + 1)) := by
  have h1 : n ≠ -1 := by omega
  have h2 : n ≠ 0 := by omega
  have h3 : n ≠ 1 := by omega
  have h4 : n ≠ 2 := by omega
  simp [tbDiffOp_def, h1, h2, h3, h4]

/-- When `W₁ = W` and `V₀ = 0`, `tbDiffOp tb` reduces uniformly to `freeTBHam tb.W`. -/
theorem tbDiffOp_uniform (tb : TightBindingImpurity) (hW₁ : tb.W₁ = tb.W) (hV₀ : tb.V₀ = 0)
    (ψ : ℤ → ℂ) (n : ℤ) : tbDiffOp tb ψ n = freeTBHam tb.W ψ n := by
  rw [tbDiffOp_def, freeTBHam_def, hW₁, hV₀]
  rcases eq_or_ne n (-1) with rfl | h1
  · simp; ring
  rcases eq_or_ne n 0 with rfl | h2
  · simp; ring
  rcases eq_or_ne n 1 with rfl | h3
  · simp; ring
  rcases eq_or_ne n 2 with rfl | h4
  · simp; ring
  simp [h1, h2, h3, h4]

/-- On `TotalLattice = ℓ²(ℤ, ℂ)`, `tbHamiltonian tb` acts pointwise via `tbDiffOp tb`
(`eq420`, `eq440`). -/
theorem tbHamiltonian_apply (tb : TightBindingImpurity) (f : TotalLattice) (n : ℤ) :
    (tbHamiltonian tb f) n = tbDiffOp tb f n := by
  rw [tbHamiltonian_def]
  change (tbSplitEquiv.symm (tbBlockOp tb (tbSplitEquiv f))) n = tbDiffOp tb f n
  have hblk := tbBlockOp_def tb
  by_cases hn0 : n = 0
  · subst hn0
    rw [tbSplitEquiv_symm_zero, hblk, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst]
    simp; ring
  by_cases hn1 : n = 1
  · subst hn1
    rw [tbSplitEquiv_symm_one, hblk, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst]
    simp; ring
  by_cases hneg : n ≤ -1
  · by_cases hm1 : n = -1
    · subst hm1
      have hm1' : (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) := by omega
      conv_lhs => rw [hm1', tbSplitEquiv_symm_neg_sub]
      rw [hblk, ContinuousLinearMap.blockOp_apply, WithLp.toLp_snd]
      simp [lp.single_apply]; ring
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -1 - ((k + 1 : ℕ) : ℤ) := ⟨(-n - 2).toNat, by omega⟩
      conv_lhs => rw [hk, tbSplitEquiv_symm_neg_sub]
      rw [hblk, ContinuousLinearMap.blockOp_apply, WithLp.toLp_snd,
        tbDiffOp_of_le_neg_two tb f (by omega)]
      have hfst : ((tbQHP tb (tbSplitEquiv f).fst + tbQHQ tb (tbSplitEquiv f).snd).fst) (k + 1) =
          (tbQHP tb (tbSplitEquiv f).fst).fst (k + 1) +
            (tbQHQ tb (tbSplitEquiv f).snd).fst (k + 1) := rfl
      rw [hfst, tbQHP_apply_fst, tbQHQ_apply_fst, semiInfLeadOp_apply_succ, lp.single_apply,
        Pi.single_apply]
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk0, ↓reduceIte, zero_add, tbSplitEquiv_snd_fst]
      have hsub : -1 - ((k + 1 : ℕ) : ℤ) - 1 = -1 - ((k + 2 : ℕ) : ℤ) := by omega
      have hadd : -1 - ((k + 1 : ℕ) : ℤ) + 1 = -1 - (k : ℤ) := by omega
      rw [← hsub, ← hadd, ← hk]; ring
  · by_cases h2 : n = 2
    · subst h2
      have h2' : (2 : ℤ) = 2 + ((0 : ℕ) : ℤ) := by omega
      conv_lhs => rw [h2', tbSplitEquiv_symm_two_add]
      rw [hblk, ContinuousLinearMap.blockOp_apply, WithLp.toLp_snd]
      simp [lp.single_apply]; ring
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 + ((k + 1 : ℕ) : ℤ) := ⟨(n - 3).toNat, by omega⟩
      conv_lhs => rw [hk, tbSplitEquiv_symm_two_add]
      rw [hblk, ContinuousLinearMap.blockOp_apply, WithLp.toLp_snd,
        tbDiffOp_of_three_le tb f (by omega)]
      change ((tbQHP tb (tbSplitEquiv f).fst + tbQHQ tb (tbSplitEquiv f).snd).snd) (k + 1) = _
      have hsnd : ((tbQHP tb (tbSplitEquiv f).fst + tbQHQ tb (tbSplitEquiv f).snd).snd) (k + 1) =
          (tbQHP tb (tbSplitEquiv f).fst).snd (k + 1) +
            (tbQHQ tb (tbSplitEquiv f).snd).snd (k + 1) := rfl
      rw [hsnd, tbQHP_apply_snd, tbQHQ_apply_snd, semiInfLeadOp_apply_succ, lp.single_apply,
        Pi.single_apply]
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk0, ↓reduceIte, zero_add, tbSplitEquiv_snd_snd]
      have hsub : 2 + ((k + 1 : ℕ) : ℤ) - 1 = 2 + (k : ℤ) := by omega
      have hadd : 2 + ((k + 1 : ℕ) : ℤ) + 1 = 2 + ((k + 2 : ℕ) : ℤ) := by omega
      rw [← hsub, ← hadd, ← hk]

/-- Plane-wave lattice function `n ↦ A exp(i k n a)` (`eqC20`, `eq450`). -/
def planeWave (a : ℝ) (A k : ℂ) (n : ℤ) : ℂ :=
  A * Complex.exp (Complex.I * k * (n : ℂ) * (a : ℂ))

theorem planeWave_def (a : ℝ) (A k : ℂ) (n : ℤ) :
    planeWave a A k n = A * Complex.exp (Complex.I * k * (n : ℂ) * (a : ℂ)) := by rfl

@[simp, grind =]
theorem planeWave_apply (a : ℝ) (A k : ℂ) (n : ℤ) :
    planeWave a A k n = A * Complex.exp (Complex.I * k * (n : ℂ) * (a : ℂ)) := by rfl

/-- Plane waves satisfy the free tight-binding eigenvalue equation with dispersion
`E(k) = -2 W cos(k a)` (`eqC30`). -/
theorem freeTBHam_planeWave (tb : TightBindingImpurity) (A k : ℂ) (n : ℤ) :
    freeTBHam tb.W (planeWave tb.a A k) n = tb.dispersion k * planeWave tb.a A k n := by
  simp only [freeTBHam_apply, planeWave_apply, TightBindingImpurity.dispersion_apply, Complex.cos,
    Int.cast_sub, Int.cast_add, Int.cast_one]
  have h1 : Complex.I * k * ((n : ℂ) - 1) * (tb.a : ℂ) =
      Complex.I * k * (n : ℂ) * (tb.a : ℂ) + -(k * (tb.a : ℂ)) * Complex.I := by ring
  have h2 : Complex.I * k * ((n : ℂ) + 1) * (tb.a : ℂ) =
      Complex.I * k * (n : ℂ) * (tb.a : ℂ) + k * (tb.a : ℂ) * Complex.I := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  ring

/-- Outside the impurity region (`n ≤ -2`), plane waves satisfy `tbDiffOp` (`eq440a`). -/
theorem tbDiffOp_planeWave_le_neg_two (tb : TightBindingImpurity) (A k : ℂ) {n : ℤ}
    (hn : n ≤ -2) :
    tbDiffOp tb (planeWave tb.a A k) n = tb.dispersion k * planeWave tb.a A k n := by
  rw [tbDiffOp_of_le_neg_two tb _ hn]
  exact freeTBHam_planeWave tb A k n

/-- Outside the impurity region (`n ≥ 3`), plane waves satisfy `tbDiffOp` (`eq440a`). -/
theorem tbDiffOp_planeWave_three_le (tb : TightBindingImpurity) (A k : ℂ) {n : ℤ} (hn : 3 ≤ n) :
    tbDiffOp tb (planeWave tb.a A k) n = tb.dispersion k * planeWave tb.a A k n := by
  rw [tbDiffOp_of_three_le tb _ hn]
  exact freeTBHam_planeWave tb A k n

/-- Brillouin-zone `2π / a` periodicity of tight-binding plane waves (`eqC20`). -/
theorem planeWave_add_two_pi_div_a (tb : TightBindingImpurity) (A k : ℂ) (n : ℤ) :
    planeWave tb.a A (k + 2 * (Real.pi : ℂ) / (tb.a : ℂ)) n = planeWave tb.a A k n := by
  have ha : (tb.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.ha.ne'
  simp only [planeWave_apply]
  have hexp : Complex.I * (k + 2 * (Real.pi : ℂ) / (tb.a : ℂ)) * (n : ℂ) * (tb.a : ℂ) =
      Complex.I * k * (n : ℂ) * (tb.a : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [ha]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Brillouin-zone `2π / a` periodicity of the cosine dispersion `E(k)` (`eqC30`). -/
theorem dispersion_add_two_pi_div_a (tb : TightBindingImpurity) (k : ℂ) :
    tb.dispersion (k + 2 * (Real.pi : ℂ) / (tb.a : ℂ)) = tb.dispersion k := by
  have ha : (tb.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.ha.ne'
  simp only [TightBindingImpurity.dispersion_apply]
  have harg : (k + 2 * (Real.pi : ℂ) / (tb.a : ℂ)) * (tb.a : ℂ) =
      k * (tb.a : ℂ) + 2 * (Real.pi : ℂ) := by
    field_simp [ha]
  rw [harg, Complex.cos_add_two_pi]

/-- For real wave numbers `k`, the cosine-band dispersion is real and lies in `[-2W, 2W]`
(`eqC30`). -/
theorem dispersion_real_mem_band (tb : TightBindingImpurity) (k : ℝ) :
    (tb.dispersion (k : ℂ)).im = 0 ∧
      -2 * tb.W ≤ (tb.dispersion (k : ℂ)).re ∧ (tb.dispersion (k : ℂ)).re ≤ 2 * tb.W := by
  simp only [TightBindingImpurity.dispersion_apply]
  have hcos : Complex.cos ((k : ℂ) * (tb.a : ℂ)) = (Real.cos (k * tb.a) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_cos]
  rw [hcos]
  have hval : -2 * (tb.W : ℂ) * (Real.cos (k * tb.a) : ℂ) =
      ((-2 * tb.W * Real.cos (k * tb.a) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  have hbd := Real.abs_cos_le_one (k * tb.a)
  rw [abs_le] at hbd
  refine ⟨rfl, ?_, ?_⟩ <;> nlinarith [tb.hW.le]

/-- Sublattice sign flip `ψ'_n = (-1)^n ψ_n` (`eqC150`). -/
def sublatticeFlip (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * ψ n

theorem sublatticeFlip_def (ψ : ℤ → ℂ) (n : ℤ) :
    sublatticeFlip ψ n = (-1 : ℂ) ^ n * ψ n := by rfl

@[simp, grind =]
theorem sublatticeFlip_apply (ψ : ℤ → ℂ) (n : ℤ) :
    sublatticeFlip ψ n = (-1 : ℂ) ^ n * ψ n := by rfl

private lemma neg_one_zpow_sub_one (n : ℤ) : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
  have h : (-1 : ℂ) ≠ 0 := by norm_num
  rw [sub_eq_add_neg, zpow_add₀ h, zpow_neg_one]; ring

private lemma neg_one_zpow_add_one (n : ℤ) : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
  have h : (-1 : ℂ) ≠ 0 := by norm_num
  rw [zpow_add₀ h, zpow_one]; ring

/-- Sublattice symmetry flips the sign of `freeTBHam` (`eqC150`). -/
theorem freeTBHam_sublatticeFlip (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    freeTBHam W (sublatticeFlip ψ) n = -((-1 : ℂ) ^ n * freeTBHam W ψ n) := by
  simp only [freeTBHam_apply, sublatticeFlip_apply, neg_one_zpow_sub_one, neg_one_zpow_add_one]
  ring

/-- If `ψ` is an eigenfunction of `freeTBHam W` with energy `E`, then `sublatticeFlip ψ` is an
eigenfunction with energy `-E` (`eqC150`). -/
theorem freeTBHam_sublatticeFlip_eigen (W : ℝ) {ψ : ℤ → ℂ} {E : ℂ}
    (hψ : ∀ n : ℤ, freeTBHam W ψ n = E * ψ n) (n : ℤ) :
    freeTBHam W (sublatticeFlip ψ) n = (-E) * sublatticeFlip ψ n := by
  rw [freeTBHam_sublatticeFlip, hψ n, sublatticeFlip_apply]; ring

/-- Shifting `k ↦ k + π / a` implements the sublattice flip on plane waves (`eqC150`). -/
theorem sublatticeFlip_planeWave (tb : TightBindingImpurity) (A k : ℂ) (n : ℤ) :
    sublatticeFlip (planeWave tb.a A k) n =
      planeWave tb.a A (k + (Real.pi : ℂ) / (tb.a : ℂ)) n := by
  have ha : (tb.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.ha.ne'
  simp only [sublatticeFlip_apply, planeWave_apply]
  have hexp : Complex.I * (k + (Real.pi : ℂ) / (tb.a : ℂ)) * (n : ℂ) * (tb.a : ℂ) =
      Complex.I * k * (n : ℂ) * (tb.a : ℂ) + (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    field_simp [ha]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]; ring

/-- Shifting `k ↦ k + π / a` flips the dispersion sign `E(k + π/a) = -E(k)` (`eqC150`). -/
theorem dispersion_add_pi_div_a (tb : TightBindingImpurity) (k : ℂ) :
    tb.dispersion (k + (Real.pi : ℂ) / (tb.a : ℂ)) = -tb.dispersion k := by
  have ha : (tb.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.ha.ne'
  simp only [TightBindingImpurity.dispersion_apply]
  have harg : (k + (Real.pi : ℂ) / (tb.a : ℂ)) * (tb.a : ℂ) =
      k * (tb.a : ℂ) + (Real.pi : ℂ) := by
    field_simp [ha]
  rw [harg, Complex.cos_add_pi]; ring

/-- Single-site impurity tight-binding operator `-W (ψ_{n-1} + ψ_{n+1}) + V₀ δ_{n,0} ψ_0`
(`eqC160`). -/
def singleImpurityHam (W V₀ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  freeTBHam W ψ n + if n = 0 then (V₀ : ℂ) * ψ 0 else 0

theorem singleImpurityHam_def (W V₀ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    singleImpurityHam W V₀ ψ n = freeTBHam W ψ n + if n = 0 then (V₀ : ℂ) * ψ 0 else 0 := by
  rfl

@[simp, grind =]
theorem singleImpurityHam_apply (W V₀ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    singleImpurityHam W V₀ ψ n = freeTBHam W ψ n + if n = 0 then (V₀ : ℂ) * ψ 0 else 0 := by
  rfl

/-- Sublattice symmetry maps `(V₀, E) ↦ (-V₀, -E)` for the single-site impurity model (`eqC160`). -/
theorem singleImpurityHam_sublatticeFlip (W V₀ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    singleImpurityHam W (-V₀) (sublatticeFlip ψ) n =
      -((-1 : ℂ) ^ n * singleImpurityHam W V₀ ψ n) := by
  rw [singleImpurityHam_apply, singleImpurityHam_apply, freeTBHam_sublatticeFlip]
  split_ifs with hn
  · subst hn; simp; ring
  · simp

/-- Sublattice symmetry also maps `(V₀, E) ↦ (-V₀, -E)` for the two-site impurity `tbDiffOp`. -/
theorem tbDiffOp_sublatticeFlip (tb : TightBindingImpurity) (ψ : ℤ → ℂ) (n : ℤ) :
    tbDiffOp ⟨tb.W, tb.W₁, -tb.V₀, tb.a, tb.hW, tb.hW₁, tb.ha⟩ (sublatticeFlip ψ) n =
      -((-1 : ℂ) ^ n * tbDiffOp tb ψ n) := by
  rcases eq_or_ne n (-1) with rfl | h1
  · simp [show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num,
      show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]; ring
  rcases eq_or_ne n 0 with rfl | h2
  · simp [show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]; ring
  rcases eq_or_ne n 1 with rfl | h3
  · simp; ring
  rcases eq_or_ne n 2 with rfl | h4
  · simp [show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num]; ring
  simp only [tbDiffOp_def, h1, h2, h3, h4, ↓reduceIte, sublatticeFlip_apply,
    neg_one_zpow_sub_one, neg_one_zpow_add_one]
  ring

/-- Second-order centered finite difference converges to `f'' x` when `f` is twice differentiable
at `x` (`eqC70`). -/
theorem fdSecondDiff_tendsto {f f' : ℝ → ℂ} {x : ℝ} {f'' : ℂ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    Filter.Tendsto (fun a : ℝ ↦ (f (x - a) + f (x + a) - 2 * f x) / ((a : ℂ) ^ 2))
      (𝓝[≠] 0) (𝓝 f'') := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hbound : ∀ᶠ y in 𝓝 x, ‖f' y - f' x - ((y - x : ℝ) : ℂ) * f''‖ ≤ (ε / 4) * |y - x| := by
    have hlo := (hasDerivAt_iff_isLittleO.mp hf').bound hε4
    refine hlo.mono fun y hy ↦ ?_
    simpa [Real.norm_eq_abs, Complex.real_smul] using hy
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hf.and hbound)
  refine ⟨δ, hδpos, fun {a} ha0 ha_dist ↦ ?_⟩
  have ha_abs : |a| < δ := by simpa [Real.dist_eq, sub_zero] using ha_dist
  have ha_ne : a ≠ 0 := ha0
  let g : ℝ → ℂ := fun y ↦
    f y - f x - ((y - x : ℝ) : ℂ) * f' x - (((y - x : ℝ) ^ 2 / 2 : ℝ) : ℂ) * f''
  let g' : ℝ → ℂ := fun y ↦ f' y - f' x - ((y - x : ℝ) : ℂ) * f''
  have hg_diff : ∀ y ∈ Metric.ball x δ, HasDerivAt g (g' y) y := by
    intro y hy
    have hfy : HasDerivAt f (f' y) y := (hδ hy).1
    have hlin : HasDerivAt (fun t : ℝ ↦ ((t - x : ℝ) : ℂ) * f' x) ((1 : ℂ) * f' x) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - x) 1 y := (hasDerivAt_id' y).sub_const x
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h1).mul_const (f' x)
    have hquad : HasDerivAt (fun t : ℝ ↦ (((t - x : ℝ) ^ 2 / 2 : ℝ) : ℂ) * f'')
        (((y - x : ℝ) : ℂ) * f'') y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2 / 2) (y - x) y := by
        have hp := ((hasDerivAt_id' y).sub_const x).pow 2
        convert hp.div_const 2 using 1
        simp
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h1).mul_const f''
    convert ((hfy.sub_const (f x)).sub hlin).sub hquad using 1
    simp [g']
  have hg_est : ∀ b : ℝ, |b| ≤ |a| →
      ∀ s ∈ Set.uIcc x (x + b), HasDerivAt g (g' s) s ∧ ‖g' s‖ ≤ (ε / 4) * |a| := by
    intro b hb s hs
    have hs_dist : |s - x| ≤ |a| := by
      rw [Set.mem_uIcc] at hs
      have hsb : |s - x| ≤ |b| := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith [neg_abs_le b, le_abs_self b]
      exact hsb.trans hb
    have hs_ball : s ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hs_dist.trans_lt ha_abs
    exact ⟨hg_diff s hs_ball, (hδ hs_ball).2.trans (mul_le_mul_of_nonneg_left hs_dist hε4.le)⟩
  have hgx : g x = 0 := by simp [g]
  have hnorm_b : ∀ b : ℝ, |b| ≤ |a| → ‖g (x + b)‖ ≤ (ε / 4) * |a| * |b| := by
    intro b hb
    have hm := (convex_uIcc x (x + b)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg_est b hb s hs).1.hasDerivWithinAt) (fun s hs ↦ (hg_est b hb s hs).2)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hgx, sub_zero, add_sub_cancel_left, Real.norm_eq_abs] at hm
    exact hm
  have hnorm1 : ‖g (x + a)‖ ≤ (ε / 4) * a ^ 2 :=
    (hnorm_b a le_rfl).trans_eq (by rw [mul_assoc, ← sq_abs a, sq])
  have hnorm2 : ‖g (x - a)‖ ≤ (ε / 4) * a ^ 2 := by
    simpa [sub_eq_add_neg] using
      (hnorm_b (-a) (by rw [abs_neg])).trans_eq (by rw [abs_neg, mul_assoc, ← sq_abs a, sq])
  have hsum : f (x - a) + f (x + a) - 2 * f x =
      g (x - a) + g (x + a) + ((a : ℂ) ^ 2) * f'' := by
    simp only [g]; push_cast; ring
  have ha2_ne : ((a : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha_ne)
  have hdiv : (f (x - a) + f (x + a) - 2 * f x) / ((a : ℂ) ^ 2) - f'' =
      (g (x - a) + g (x + a)) / ((a : ℂ) ^ 2) := by
    rw [hsum, add_div, mul_div_cancel_left₀ _ ha2_ne, add_sub_cancel_right]
  rw [Complex.dist_eq, hdiv, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  have htri : ‖g (x - a) + g (x + a)‖ ≤ (ε / 2) * a ^ 2 := by
    calc ‖g (x - a) + g (x + a)‖ ≤ ‖g (x - a)‖ + ‖g (x + a)‖ := norm_add_le _ _
      _ ≤ (ε / 4) * a ^ 2 + (ε / 4) * a ^ 2 := add_le_add hnorm2 hnorm1
      _ = (ε / 2) * a ^ 2 := by ring
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
  rw [div_lt_iff₀ ha2_pos]
  nlinarith

/-- Algebraic equivalence of the discretized Schrödinger equation `eqC70`, `eqC80`, and `eqC90`. -/
theorem tbDiscretizedSchrodinger_eq_iff (m hbar a : ℝ) (hm : m ≠ 0) (ha : a ≠ 0)
    (ψ : ℝ → ℂ) (x : ℝ) (ESch : ℂ) :
    (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
        (((ψ (x + a) - ψ x) / (a : ℂ) - (ψ x - ψ (x - a)) / (a : ℂ)) / (a : ℂ)) =
        ESch * ψ x) ↔
      (-((hbar ^ 2 / (2 * m * a ^ 2) : ℝ) : ℂ) * (ψ (x - a) + ψ (x + a)) =
        (ESch - ((hbar ^ 2 / (m * a ^ 2) : ℝ) : ℂ)) * ψ x) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  push_cast
  constructor <;> intro h <;>
    (rw [← sub_eq_zero, ← sub_eq_zero.mpr h]; field_simp [haC, hmC]; ring)

/-- Finite-difference continuum limit `eqC70`--`eqC90d`: with `W(a) = ħ² / (2 m a²)`, the
discretized kinetic operator converges to `-(ħ² / (2 m)) f''(x)` as `a → 0`. -/
theorem tbDiscretizedSchrodinger_tendsto {f f' : ℝ → ℂ} {x : ℝ} {f'' : ℂ} (m hbar : ℝ)
    (hm : m ≠ 0) (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    Filter.Tendsto
      (fun a : ℝ ↦
        -((hbar ^ 2 / (2 * m * a ^ 2) : ℝ) : ℂ) * (f (x - a) + f (x + a) - 2 * f x))
      (𝓝[≠] 0) (𝓝 (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * f'')) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hfd := (fdSecondDiff_tendsto hf hf').const_mul (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ))
  refine hfd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  push_cast
  field_simp [haC, hmC]

/-- Continuum limit of the shifted cosine-band dispersion (`eqC90d`):
`-2 W(a) cos(k a) + 2 W(a) → (ħ² / (2 m)) k²` as `a → 0`. -/
theorem dispersion_shift_tendsto (m hbar : ℝ) (hm : m ≠ 0) (k : ℂ) :
    Filter.Tendsto
      (fun a : ℝ ↦
        -2 * ((hbar ^ 2 / (2 * m * a ^ 2) : ℝ) : ℂ) * Complex.cos (k * (a : ℂ)) +
          2 * ((hbar ^ 2 / (2 * m * a ^ 2) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * k ^ 2)) := by
  let f : ℝ → ℂ := fun t ↦ Complex.cos (k * (t : ℂ))
  let f' : ℝ → ℂ := fun t ↦ -k * Complex.sin (k * (t : ℂ))
  have hlin : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ k * (u : ℂ)) k t := fun t ↦ by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_mul k
  have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hcos := HasDerivAt.scomp (𝕜 := ℝ) t (Complex.hasDerivAt_cos (k * (t : ℂ))) (hlin t)
    refine hcos.congr_deriv ?_
    simp only [f']; ring
  have hf' : HasDerivAt f' (-k ^ 2) 0 := by
    have hsin :=
      (HasDerivAt.scomp (𝕜 := ℝ) 0 (Complex.hasDerivAt_sin (k * ((0 : ℝ) : ℂ))) (hlin 0)).const_mul
        (-k)
    have hfn : (fun t : ℝ ↦ -k * (Complex.sin ∘ fun u : ℝ ↦ k * (u : ℂ)) t) = f' := rfl
    rw [hfn] at hsin
    refine hsin.congr_deriv ?_
    simp [Complex.cos_zero]; ring
  have hlim := tbDiscretizedSchrodinger_tendsto m hbar hm (Filter.Eventually.of_forall hf) hf'
  have hval : -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (-k ^ 2) =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * k ^ 2 := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a _
  simp only [f, zero_sub, zero_add, Complex.ofReal_zero, mul_zero, Complex.cos_zero,
    Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  ring

/-! ### 2. Scattering Problem, Transfer Matrix & L889/L894/L935 Errata -/

/-- Scattering ansatz `ψ_n` parametrized by `λ = exp(i k a)` (`eq450`, `eq523`). -/
def scatteringAnsatz (A B ψ₀ ψ₁ C lam : ℂ) (n : ℤ) : ℂ :=
  if n ≤ -1 then A * lam ^ n + B * lam ^ (-n)
  else if n = 0 then ψ₀
  else if n = 1 then ψ₁
  else C * lam ^ n

theorem scatteringAnsatz_def (A B ψ₀ ψ₁ C lam : ℂ) (n : ℤ) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam n =
      if n ≤ -1 then A * lam ^ n + B * lam ^ (-n)
      else if n = 0 then ψ₀
      else if n = 1 then ψ₁
      else C * lam ^ n := by rfl

theorem scatteringAnsatz_of_le_neg_one (A B ψ₀ ψ₁ C lam : ℂ) {n : ℤ} (hn : n ≤ -1) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam n = A * lam ^ n + B * lam ^ (-n) := by
  simp [scatteringAnsatz_def, hn]

@[simp, grind =]
theorem scatteringAnsatz_neg_one (A B ψ₀ ψ₁ C lam : ℂ) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam (-1) = A * lam⁻¹ + B * lam := by
  simp [scatteringAnsatz_def]

@[simp, grind =]
theorem scatteringAnsatz_zero (A B ψ₀ ψ₁ C lam : ℂ) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam 0 = ψ₀ := by
  simp [scatteringAnsatz_def]

@[simp, grind =]
theorem scatteringAnsatz_one (A B ψ₀ ψ₁ C lam : ℂ) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam 1 = ψ₁ := by
  simp [scatteringAnsatz_def]

@[simp, grind =]
theorem scatteringAnsatz_two (A B ψ₀ ψ₁ C lam : ℂ) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam 2 = C * lam ^ 2 := by
  simp [scatteringAnsatz_def]

theorem scatteringAnsatz_of_two_le (A B ψ₀ ψ₁ C lam : ℂ) {n : ℤ} (hn : 2 ≤ n) :
    scatteringAnsatz A B ψ₀ ψ₁ C lam n = C * lam ^ n := by
  have h1 : ¬ n ≤ -1 := by omega
  have h2 : n ≠ 0 := by omega
  have h3 : n ≠ 1 := by omega
  simp [scatteringAnsatz_def, h1, h2, h3]

/-- Substitution `λ = exp(i k a)` equates `scatteringAnsatz` with `eq450`. -/
theorem scatteringAnsatz_eq_exp (a : ℝ) (A B ψ₀ ψ₁ C k : ℂ) (n : ℤ) :
    scatteringAnsatz A B ψ₀ ψ₁ C (Complex.exp (Complex.I * k * (a : ℂ))) n =
      if n ≤ -1 then
        A * Complex.exp (Complex.I * k * (n : ℂ) * (a : ℂ)) +
          B * Complex.exp (-Complex.I * k * (n : ℂ) * (a : ℂ))
      else if n = 0 then ψ₀
      else if n = 1 then ψ₁
      else C * Complex.exp (Complex.I * k * (n : ℂ) * (a : ℂ)) := by
  rw [scatteringAnsatz_def]
  have hpos : ∀ m : ℤ, (Complex.exp (Complex.I * k * (a : ℂ))) ^ m =
      Complex.exp (Complex.I * k * (m : ℂ) * (a : ℂ)) := by
    intro m
    rw [← Complex.exp_int_mul]
    congr 1; ring
  split_ifs with h1 h2 h3
  · rw [hpos n, hpos (-n)]
    simp only [Int.cast_neg, mul_neg, neg_mul]
  · rfl
  · rfl
  · rw [hpos n]

/-- Even-parity quadratic factor `θ λ² + (v₀ - w₁) λ + 1` (`eq620`). -/
def tbEvenFactor (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  (tb.theta : ℂ) * lam ^ 2 + ((tb.v₀ : ℂ) - (tb.w₁ : ℂ)) * lam + 1

/-- Odd-parity quadratic factor `θ λ² + (v₀ + w₁) λ + 1` (`eq630`). -/
def tbOddFactor (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  (tb.theta : ℂ) * lam ^ 2 + ((tb.v₀ : ℂ) + (tb.w₁ : ℂ)) * lam + 1

/-- Characteristic quartic polynomial `P(λ) = tbOddFactor tb λ * tbEvenFactor tb λ`
(`eq490`, `eq530`, `eq600`). -/
def tbPoly (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  tbOddFactor tb lam * tbEvenFactor tb lam

theorem tbEvenFactor_def (tb : TightBindingImpurity) (lam : ℂ) :
    tbEvenFactor tb lam = (tb.theta : ℂ) * lam ^ 2 + ((tb.v₀ : ℂ) - (tb.w₁ : ℂ)) * lam + 1 := by
  rfl

theorem tbOddFactor_def (tb : TightBindingImpurity) (lam : ℂ) :
    tbOddFactor tb lam = (tb.theta : ℂ) * lam ^ 2 + ((tb.v₀ : ℂ) + (tb.w₁ : ℂ)) * lam + 1 := by
  rfl

theorem tbPoly_def (tb : TightBindingImpurity) (lam : ℂ) :
    tbPoly tb lam = tbOddFactor tb lam * tbEvenFactor tb lam := by rfl

/-- The determinant of `(QuadraticPencil.ofTightBinding tb).eval lam` equals `tbPoly tb lam`. -/
theorem ofTightBinding_eval_det (tb : TightBindingImpurity) (lam : ℂ) :
    ((QuadraticPencil.ofTightBinding tb).eval lam).det = tbPoly tb lam := by
  rw [QuadraticPencil.eval_def, QuadraticPencil.ofTightBinding_thetaMat,
    QuadraticPencil.ofTightBinding_hSys, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num [tbPoly_def, tbOddFactor_def, tbEvenFactor_def]
  ring

/-- Outside the impurity region (`n ≤ -2`), `scatteringAnsatz` solves the bulk difference equation
with energy `tb.energyOfLambda lam` (`eq440a`). -/
theorem scatteringAnsatz_eq_lead_le_neg_two (tb : TightBindingImpurity)
    (A B ψ₀ ψ₁ C lam : ℂ) (hlam : lam ≠ 0) {n : ℤ} (hn : n ≤ -2) :
    tbDiffOp tb (scatteringAnsatz A B ψ₀ ψ₁ C lam) n =
      tb.energyOfLambda lam * scatteringAnsatz A B ψ₀ ψ₁ C lam n := by
  rw [tbDiffOp_of_le_neg_two tb _ hn,
    scatteringAnsatz_of_le_neg_one _ _ _ _ _ _ (show n - 1 ≤ -1 by omega),
    scatteringAnsatz_of_le_neg_one _ _ _ _ _ _ (show n + 1 ≤ -1 by omega),
    scatteringAnsatz_of_le_neg_one _ _ _ _ _ _ (show n ≤ -1 by omega),
    TightBindingImpurity.energyOfLambda_apply]
  have h1 : lam ^ (n - 1) = lam ^ n * lam⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hlam, zpow_neg_one]
  have h2 : lam ^ (n + 1) = lam ^ n * lam := by
    rw [zpow_add₀ hlam, zpow_one]
  have h3 : lam ^ (-(n - 1)) = lam ^ (-n) * lam := by
    rw [show -(n - 1) = -n + 1 by omega, zpow_add₀ hlam, zpow_one]
  have h4 : lam ^ (-(n + 1)) = lam ^ (-n) * lam⁻¹ := by
    rw [show -(n + 1) = -n + (-1) by omega, zpow_add₀ hlam, zpow_neg_one]
  rw [h1, h2, h3, h4]; ring

/-- Outside the impurity region (`n ≥ 3`), `scatteringAnsatz` solves the bulk difference equation
with energy `tb.energyOfLambda lam` (`eq440a`). -/
theorem scatteringAnsatz_eq_lead_three_le (tb : TightBindingImpurity)
    (A B ψ₀ ψ₁ C lam : ℂ) (hlam : lam ≠ 0) {n : ℤ} (hn : 3 ≤ n) :
    tbDiffOp tb (scatteringAnsatz A B ψ₀ ψ₁ C lam) n =
      tb.energyOfLambda lam * scatteringAnsatz A B ψ₀ ψ₁ C lam n := by
  rw [tbDiffOp_of_three_le tb _ hn,
    scatteringAnsatz_of_two_le _ _ _ _ _ _ (show 2 ≤ n - 1 by omega),
    scatteringAnsatz_of_two_le _ _ _ _ _ _ (show 2 ≤ n + 1 by omega),
    scatteringAnsatz_of_two_le _ _ _ _ _ _ (show 2 ≤ n by omega),
    TightBindingImpurity.energyOfLambda_apply]
  have h1 : lam ^ (n - 1) = lam ^ n * lam⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hlam, zpow_neg_one]
  have h2 : lam ^ (n + 1) = lam ^ n * lam := by
    rw [zpow_add₀ hlam, zpow_one]
  rw [h1, h2]; ring

/-- The four connection equations `eq440b`--`eq440e` on `scatteringAnsatz` are equivalent to
`eq470` for any `λ ≠ 0`. -/
theorem scatteringAnsatz_conn_iff (tb : TightBindingImpurity) (A B ψ₀ ψ₁ C lam : ℂ)
    (hlam : lam ≠ 0) :
    (tbDiffOp tb (scatteringAnsatz A B ψ₀ ψ₁ C lam) (-1) =
        tb.energyOfLambda lam * scatteringAnsatz A B ψ₀ ψ₁ C lam (-1) ∧
      tbDiffOp tb (scatteringAnsatz A B ψ₀ ψ₁ C lam) 0 =
        tb.energyOfLambda lam * scatteringAnsatz A B ψ₀ ψ₁ C lam 0 ∧
      tbDiffOp tb (scatteringAnsatz A B ψ₀ ψ₁ C lam) 1 =
        tb.energyOfLambda lam * scatteringAnsatz A B ψ₀ ψ₁ C lam 1 ∧
      tbDiffOp tb (scatteringAnsatz A B ψ₀ ψ₁ C lam) 2 =
        tb.energyOfLambda lam * scatteringAnsatz A B ψ₀ ψ₁ C lam 2) ↔
    (-(tb.W : ℂ) * (A + B) = -(tb.W₁ : ℂ) * ψ₀ ∧
      -(tb.W₁ : ℂ) * (A * lam⁻¹ + B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ =
        tb.energyOfLambda lam * ψ₀ ∧
      -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ = tb.energyOfLambda lam * ψ₁ ∧
      -(tb.W : ℂ) * C * lam = -(tb.W₁ : ℂ) * ψ₁) := by
  have hm2 : scatteringAnsatz A B ψ₀ ψ₁ C lam (-2) = A * lam⁻¹ ^ 2 + B * lam ^ 2 := by
    rw [scatteringAnsatz_of_le_neg_one _ _ _ _ _ _ (by omega)]
    norm_num [zpow_neg]
  have hp3 : scatteringAnsatz A B ψ₀ ψ₁ C lam 3 = C * lam ^ 3 := by
    rw [scatteringAnsatz_of_two_le _ _ _ _ _ _ (by omega)]
    norm_cast
  simp only [tbDiffOp_neg_one, tbDiffOp_zero, tbDiffOp_one, tbDiffOp_two,
    scatteringAnsatz_neg_one, scatteringAnsatz_zero, scatteringAnsatz_one, scatteringAnsatz_two,
    hm2, hp3, TightBindingImpurity.energyOfLambda_apply]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · have hid : -(tb.W : ℂ) * (A * lam⁻¹ ^ 2 + B * lam ^ 2) - (tb.W₁ : ℂ) * ψ₀ -
        (-(tb.W : ℂ) * (lam + lam⁻¹) * (A * lam⁻¹ + B * lam)) =
        -(tb.W₁ : ℂ) * ψ₀ - (-(tb.W : ℂ) * (A + B)) := by field_simp [hlam]; ring
    rw [← sub_eq_zero, hid, sub_eq_zero, eq_comm]
  · rw [show -(tb.W₁ : ℂ) * (A * lam⁻¹ + B * lam) - (tb.W₁ : ℂ) * ψ₁ + (tb.V₀ : ℂ) * ψ₀ =
      -(tb.W₁ : ℂ) * (A * lam⁻¹ + B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ by ring]
  · rw [show -(tb.W₁ : ℂ) * ψ₀ - (tb.W₁ : ℂ) * (C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ =
      -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ by ring]
  · have hid : -(tb.W₁ : ℂ) * ψ₁ - (tb.W : ℂ) * (C * lam ^ 3) -
        (-(tb.W : ℂ) * (lam + lam⁻¹) * (C * lam ^ 2)) =
        -(tb.W₁ : ℂ) * ψ₁ - (-(tb.W : ℂ) * C * lam) := by field_simp [hlam]; ring
    rw [← sub_eq_zero, hid, sub_eq_zero, eq_comm]

/-- Left-lead `2 × 2` connection matrix `M_L(λ)` in `eq480a`. -/
def scatterMatL (tb : TightBindingImpurity) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tb.W : ℂ), (tb.W : ℂ); (tb.W₁ : ℂ) * lam⁻¹, (tb.W₁ : ℂ) * lam]

/-- Left-system `2 × 2` connection matrix `N_L(E)` in `eq480a`. -/
def scatterMatC₁ (tb : TightBindingImpurity) (E : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tb.W₁ : ℂ), 0; (tb.V₀ : ℂ) - E, -(tb.W₁ : ℂ)]

/-- Right-system `2 × 2` connection matrix `M_R(E)` in `eq480b`. -/
def scatterMatC₂ (tb : TightBindingImpurity) (E : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(tb.W₁ : ℂ), (tb.V₀ : ℂ) - E; 0, (tb.W₁ : ℂ)]

/-- Right-lead `2 × 2` connection matrix `N_R(λ)` in `eq480b`. -/
def scatterMatR (tb : TightBindingImpurity) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tb.W₁ : ℂ) * lam, (tb.W₁ : ℂ) * lam⁻¹; (tb.W : ℂ), (tb.W : ℂ)]

/-- Full `2 × 2` transfer matrix `T = M_L⁻¹ N_L M_R⁻¹ N_R` for `eq490`. -/
def transferMatrix (tb : TightBindingImpurity) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (scatterMatL tb lam)⁻¹ * scatterMatC₁ tb (tb.energyOfLambda lam) *
    (scatterMatC₂ tb (tb.energyOfLambda lam))⁻¹ * scatterMatR tb lam

theorem scatterMatL_def (tb : TightBindingImpurity) (lam : ℂ) :
    scatterMatL tb lam = !![(tb.W : ℂ), (tb.W : ℂ); (tb.W₁ : ℂ) * lam⁻¹, (tb.W₁ : ℂ) * lam] := by
  rfl

theorem scatterMatC₁_def (tb : TightBindingImpurity) (E : ℂ) :
    scatterMatC₁ tb E = !![(tb.W₁ : ℂ), 0; (tb.V₀ : ℂ) - E, -(tb.W₁ : ℂ)] := by rfl

theorem scatterMatC₂_def (tb : TightBindingImpurity) (E : ℂ) :
    scatterMatC₂ tb E = !![-(tb.W₁ : ℂ), (tb.V₀ : ℂ) - E; 0, (tb.W₁ : ℂ)] := by rfl

theorem scatterMatR_def (tb : TightBindingImpurity) (lam : ℂ) :
    scatterMatR tb lam = !![(tb.W₁ : ℂ) * lam, (tb.W₁ : ℂ) * lam⁻¹; (tb.W : ℂ), (tb.W : ℂ)] := by
  rfl

theorem transferMatrix_def (tb : TightBindingImpurity) (lam : ℂ) :
    transferMatrix tb lam =
      (scatterMatL tb lam)⁻¹ * scatterMatC₁ tb (tb.energyOfLambda lam) *
        (scatterMatC₂ tb (tb.energyOfLambda lam))⁻¹ * scatterMatR tb lam := by rfl

/-- Equivalence of the scalar connection equations `eq470` and the `2 × 2` matrix system
`eq480`. -/
theorem eq470_iff_eq480 (tb : TightBindingImpurity) (A B ψ₀ ψ₁ C lam E : ℂ) :
    (-(tb.W : ℂ) * (A + B) = -(tb.W₁ : ℂ) * ψ₀ ∧
      -(tb.W₁ : ℂ) * (A * lam⁻¹ + B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ = E * ψ₀ ∧
      -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ = E * ψ₁ ∧
      -(tb.W : ℂ) * C * lam = -(tb.W₁ : ℂ) * ψ₁) ↔
    (scatterMatL tb lam *ᵥ ![A, B] = scatterMatC₁ tb E *ᵥ ![ψ₀, ψ₁] ∧
      scatterMatC₂ tb E *ᵥ ![ψ₀, ψ₁] = scatterMatR tb lam *ᵥ ![C * lam, 0]) := by
  rw [scatterMatL_def, scatterMatC₁_def, scatterMatC₂_def, scatterMatR_def]
  simp only [funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← sub_eq_zero, show (tb.W : ℂ) * A + (tb.W : ℂ) * B - ((tb.W₁ : ℂ) * ψ₀ + 0 * ψ₁) =
        -(-(tb.W : ℂ) * (A + B) - -(tb.W₁ : ℂ) * ψ₀) by ring, sub_eq_zero.mpr h1, neg_zero]
    · rw [← sub_eq_zero, show (tb.W₁ : ℂ) * lam⁻¹ * A + (tb.W₁ : ℂ) * lam * B -
        (((tb.V₀ : ℂ) - E) * ψ₀ + -(tb.W₁ : ℂ) * ψ₁) = -(-(tb.W₁ : ℂ) *
        (A * lam⁻¹ + B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ - E * ψ₀) by ring,
        sub_eq_zero.mpr h2, neg_zero]
    · rw [← sub_eq_zero, show -(tb.W₁ : ℂ) * ψ₀ + ((tb.V₀ : ℂ) - E) * ψ₁ -
        ((tb.W₁ : ℂ) * lam * (C * lam) + (tb.W₁ : ℂ) * lam⁻¹ * 0) =
        -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ - E * ψ₁ by ring,
        sub_eq_zero.mpr h3]
    · rw [← sub_eq_zero, show 0 * ψ₀ + (tb.W₁ : ℂ) * ψ₁ -
        ((tb.W : ℂ) * (C * lam) + (tb.W : ℂ) * 0) =
        (-(tb.W : ℂ) * C * lam - -(tb.W₁ : ℂ) * ψ₁) by ring, sub_eq_zero.mpr h4]
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← sub_eq_zero, show -(tb.W : ℂ) * (A + B) - -(tb.W₁ : ℂ) * ψ₀ =
        -((tb.W : ℂ) * A + (tb.W : ℂ) * B - ((tb.W₁ : ℂ) * ψ₀ + 0 * ψ₁)) by ring,
        sub_eq_zero.mpr h1, neg_zero]
    · rw [← sub_eq_zero, show -(tb.W₁ : ℂ) * (A * lam⁻¹ + B * lam + ψ₁) + (tb.V₀ : ℂ) * ψ₀ -
        E * ψ₀ = -((tb.W₁ : ℂ) * lam⁻¹ * A + (tb.W₁ : ℂ) * lam * B -
        (((tb.V₀ : ℂ) - E) * ψ₀ + -(tb.W₁ : ℂ) * ψ₁)) by ring, sub_eq_zero.mpr h2, neg_zero]
    · rw [← sub_eq_zero, show -(tb.W₁ : ℂ) * (ψ₀ + C * lam ^ 2) + (tb.V₀ : ℂ) * ψ₁ - E * ψ₁ =
        -(tb.W₁ : ℂ) * ψ₀ + ((tb.V₀ : ℂ) - E) * ψ₁ -
        ((tb.W₁ : ℂ) * lam * (C * lam) + (tb.W₁ : ℂ) * lam⁻¹ * 0) by ring, sub_eq_zero.mpr h3]
    · rw [← sub_eq_zero, show -(tb.W : ℂ) * C * lam - -(tb.W₁ : ℂ) * ψ₁ =
        0 * ψ₀ + (tb.W₁ : ℂ) * ψ₁ - ((tb.W : ℂ) * (C * lam) + (tb.W : ℂ) * 0) by ring,
        sub_eq_zero.mpr h4]

/-- Determinant of `scatterMatL tb lam` (`W W₁ (λ - λ⁻¹)`). -/
theorem scatterMatL_det (tb : TightBindingImpurity) (lam : ℂ) :
    (scatterMatL tb lam).det = (tb.W : ℂ) * (tb.W₁ : ℂ) * (lam - lam⁻¹) := by
  rw [scatterMatL_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Determinant of `scatterMatC₂ tb E` (`-W₁² ≠ 0`). -/
theorem scatterMatC₂_det (tb : TightBindingImpurity) (E : ℂ) :
    (scatterMatC₂ tb E).det = -((tb.W₁ : ℂ) ^ 2) := by
  rw [scatterMatC₂_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma scatterMatL_inv_eq (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0)
    (hlam2 : lam ^ 2 ≠ 1) :
    (scatterMatL tb lam)⁻¹ =
      (1 / ((tb.W : ℂ) * (tb.W₁ : ℂ) * (lam - lam⁻¹))) •
        !![(tb.W₁ : ℂ) * lam, -(tb.W : ℂ); -(tb.W₁ : ℂ) * lam⁻¹, (tb.W : ℂ)] := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hW₁ : (tb.W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW₁.ne'
  have hlam2_sub : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hlam2
  have hdiff_eq : lam - lam⁻¹ = (lam ^ 2 - 1) / lam := by field_simp [hlam]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.ext_iff, scatterMatL_def, Matrix.mul_smul, hdiff_eq]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · conv_rhs => rw [Matrix.one_apply]; simp
    field_simp [hW, hW₁, hlam, hlam2_sub]; ring
  · conv_rhs => rw [Matrix.one_apply]; simp
    ring
  · conv_rhs => rw [Matrix.one_apply]; simp
    field_simp [hW, hW₁, hlam, hlam2_sub]; ring
  · conv_rhs => rw [Matrix.one_apply]; simp
    field_simp [hW, hW₁, hlam, hlam2_sub]; ring

private lemma scatterMatC₂_inv_eq (tb : TightBindingImpurity) (E : ℂ) :
    (scatterMatC₂ tb E)⁻¹ =
      !![-((tb.W₁ : ℂ)⁻¹), ((tb.V₀ : ℂ) - E) / (tb.W₁ : ℂ) ^ 2; 0, (tb.W₁ : ℂ)⁻¹] := by
  have hW₁ : (tb.W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW₁.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.ext_iff, scatterMatC₂_def]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · conv_rhs => rw [Matrix.one_apply]; simp
    field_simp [hW₁]; ring
  · conv_rhs => rw [Matrix.one_apply]; simp
    field_simp [hW₁]; ring
  · conv_rhs => rw [Matrix.one_apply]; simp
    ring
  · conv_rhs => rw [Matrix.one_apply]; simp
    field_simp [hW₁]; ring

/-- Eliminating `(ψ₀, ψ₁)` from `eq480` yields the transfer-matrix equation `eq490`:
`![A, B] = T *ᵥ ![C * λ, 0]`. -/
theorem eq480_imp_eq490 (tb : TightBindingImpurity) (A B ψ₀ ψ₁ C lam : ℂ)
    (hlam : lam ≠ 0) (hlam2 : lam ^ 2 ≠ 1)
    (hL : scatterMatL tb lam *ᵥ ![A, B] =
      scatterMatC₁ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁])
    (hR : scatterMatC₂ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁] =
      scatterMatR tb lam *ᵥ ![C * lam, 0]) :
    ![A, B] = transferMatrix tb lam *ᵥ ![C * lam, 0] := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hW₁ : (tb.W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW₁.ne'
  have hdiff : lam - lam⁻¹ ≠ 0 := fun h ↦ hlam2 <| by
    have h' : lam = lam⁻¹ := sub_eq_zero.mp h
    calc lam ^ 2 = lam * lam := sq lam
      _ = lam * lam⁻¹ := congrArg (lam * ·) h'
      _ = 1 := mul_inv_cancel₀ hlam
  have hL_det : IsUnit (scatterMatL tb lam).det := by
    rw [scatterMatL_det]; exact Ne.isUnit (mul_ne_zero (mul_ne_zero hW hW₁) hdiff)
  have hC₂_det : IsUnit (scatterMatC₂ tb (tb.energyOfLambda lam)).det := by
    rw [scatterMatC₂_det]; exact Ne.isUnit (neg_ne_zero.mpr (pow_ne_zero 2 hW₁))
  have hψ : ![ψ₀, ψ₁] =
      (scatterMatC₂ tb (tb.energyOfLambda lam))⁻¹ *ᵥ (scatterMatR tb lam *ᵥ ![C * lam, 0]) := by
    rw [← hR, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC₂_det, Matrix.one_mulVec]
  have hAB : ![A, B] =
      (scatterMatL tb lam)⁻¹ *ᵥ (scatterMatC₁ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁]) := by
    rw [← hL, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mulVec]
  rw [hAB, hψ, transferMatrix_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact `(0, 0)` entry of `T = M_L⁻¹ N_L M_R⁻¹ N_R` (`eq490` corrected):
`T 0 0 = -P(λ) / (w₁³ λ (λ² - 1))`. -/
theorem transferMatrix_00 (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0)
    (hlam2 : lam ^ 2 ≠ 1) :
    transferMatrix tb lam 0 0 =
      -tbPoly tb lam / ((tb.w₁ : ℂ) ^ 3 * lam * (lam ^ 2 - 1)) := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hW₁ : (tb.W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW₁.ne'
  have hw₁ : (tb.w₁ : ℂ) ≠ 0 := by
    rw [TightBindingImpurity.w₁_def]; push_cast; exact div_ne_zero hW₁ hW
  have hlam2_sub : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hlam2
  have hdiff_eq : lam - lam⁻¹ = (lam ^ 2 - 1) / lam := by field_simp [hlam]
  rw [transferMatrix_def, scatterMatL_inv_eq tb hlam hlam2, hdiff_eq, scatterMatC₂_inv_eq,
    scatterMatC₁_def, scatterMatR_def]
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [tbPoly_def, tbOddFactor_def, tbEvenFactor_def, TightBindingImpurity.theta_def,
    TightBindingImpurity.w₁_def, TightBindingImpurity.v₀_def,
    TightBindingImpurity.energyOfLambda_apply]
  push_cast
  field_simp [hW, hW₁, hw₁, hlam, hlam2_sub]
  ring

/-- Hence `A / C = (T 0 0) * λ = -P(λ) / (w₁³ (λ² - 1))` (`eq490`, `L935` corrected). -/
theorem transmission_ratio (tb : TightBindingImpurity) (A B ψ₀ ψ₁ C lam : ℂ)
    (hlam : lam ≠ 0) (hlam2 : lam ^ 2 ≠ 1) (hC : C ≠ 0)
    (hL : scatterMatL tb lam *ᵥ ![A, B] =
      scatterMatC₁ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁])
    (hR : scatterMatC₂ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁] =
      scatterMatR tb lam *ᵥ ![C * lam, 0]) :
    A / C = -tbPoly tb lam / ((tb.w₁ : ℂ) ^ 3 * (lam ^ 2 - 1)) := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hW₁ : (tb.W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW₁.ne'
  have hw₁ : (tb.w₁ : ℂ) ≠ 0 := by
    rw [TightBindingImpurity.w₁_def]; push_cast; exact div_ne_zero hW₁ hW
  have hlam2_sub : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hlam2
  have h490 := congrFun (eq480_imp_eq490 tb A B ψ₀ ψ₁ C lam hlam hlam2 hL hR) 0
  simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h490
  rw [h490, transferMatrix_00 tb hlam hlam2]
  field_simp [hC, hw₁, hlam, hlam2_sub]

/-- On a uniform chain (`W₁ = W`, `V₀ = 0`), `T 0 0 = λ⁻¹` and `A = C` (`t_amp = 1`). -/
theorem uniform_chain_transmission (tb : TightBindingImpurity) (hW₁ : tb.W₁ = tb.W)
    (hV₀ : tb.V₀ = 0) (A B ψ₀ ψ₁ C lam : ℂ) (hlam : lam ≠ 0) (hlam2 : lam ^ 2 ≠ 1)
    (hL : scatterMatL tb lam *ᵥ ![A, B] =
      scatterMatC₁ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁])
    (hR : scatterMatC₂ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁] =
      scatterMatR tb lam *ᵥ ![C * lam, 0]) :
    transferMatrix tb lam 0 0 = lam⁻¹ ∧ A = C := by
  have hw₁ : tb.w₁ = 1 := by simp [TightBindingImpurity.w₁_def, hW₁, tb.hW.ne']
  have hv₀ : tb.v₀ = 0 := by simp [TightBindingImpurity.v₀_def, hV₀]
  have hθ : tb.theta = 0 := by simp [TightBindingImpurity.theta_def, hw₁]
  have hpoly : tbPoly tb lam = -(lam ^ 2 - 1) := by
    simp [tbPoly_def, tbOddFactor_def, tbEvenFactor_def, hθ, hv₀, hw₁]; ring
  have hT00 : transferMatrix tb lam 0 0 = lam⁻¹ := by
    rw [transferMatrix_00 tb hlam hlam2, hpoly, hw₁]
    have hlam2_sub : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hlam2
    push_cast
    field_simp [hlam, hlam2_sub]
  have h490 := congrFun (eq480_imp_eq490 tb A B ψ₀ ψ₁ C lam hlam hlam2 hL hR) 0
  simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h490
  rw [hT00] at h490
  refine ⟨hT00, ?_⟩
  calc A = lam⁻¹ * (C * lam) := h490
    _ = C := by field_simp [hlam]

/-- Literal expression written at `L894` for `T₁₁`, omitting the overall `-` sign and the
denominator factor `λ` required by `(C λ, 0)ᵀ` in `eq490` (`L889`). -/
def literalTransfer11 (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  tbPoly tb lam / ((tb.w₁ : ℂ) ^ 3 * (lam ^ 2 - 1))

/-- Uniform-chain witness `W = 1, W₁ = 1, V₀ = 0, a = 1` used to refute `L889`/`L894`/`L935`. -/
def uniformChainBenchmark : TightBindingImpurity where
  W := 1
  W₁ := 1
  V₀ := 0
  a := 1
  hW := zero_lt_one
  hW₁ := zero_lt_one
  ha := zero_lt_one

/-- **Erratum `L889`/`L894`/`L935`**: on `uniformChainBenchmark` at `λ = 2` with `C = 1`, the
actual transfer entry is `T 0 0 = 1 / 2` and `A = 1 = C` (`C / A = 1`), whereas literal `L894`
gives `literalTransfer11 = -1` (hence `literalTransfer11 * (C * 2) = -2 ≠ 1` in `eq490` and
`1 / literalTransfer11 = -1 ≠ 1` in `L935`). -/
theorem erratum_L894_disproof :
    let tb := uniformChainBenchmark
    let lam : ℂ := 2
    let A : ℂ := 1
    let B : ℂ := 0
    let ψ₀ : ℂ := 1
    let ψ₁ : ℂ := 2
    let C : ℂ := 1
    (scatterMatL tb lam *ᵥ ![A, B] =
        scatterMatC₁ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁] ∧
      scatterMatC₂ tb (tb.energyOfLambda lam) *ᵥ ![ψ₀, ψ₁] =
        scatterMatR tb lam *ᵥ ![C * lam, 0]) ∧
      transferMatrix tb lam 0 0 = 1 / 2 ∧
      literalTransfer11 tb lam = -1 ∧
      transferMatrix tb lam 0 0 ≠ literalTransfer11 tb lam ∧
      literalTransfer11 tb lam * (C * lam) ≠ A ∧
      (1 : ℂ) / literalTransfer11 tb lam ≠ C / A := by
  dsimp only
  have h1 : scatterMatL uniformChainBenchmark 2 *ᵥ ![(1 : ℂ), 0] =
      scatterMatC₁ uniformChainBenchmark (uniformChainBenchmark.energyOfLambda 2) *ᵥ ![1, 2] := by
    ext i
    fin_cases i <;>
      simp [scatterMatL_def, scatterMatC₁_def, uniformChainBenchmark,
        TightBindingImpurity.energyOfLambda_apply]
  have h2 : scatterMatC₂ uniformChainBenchmark (uniformChainBenchmark.energyOfLambda 2) *ᵥ
      ![(1 : ℂ), 2] = scatterMatR uniformChainBenchmark 2 *ᵥ ![1 * 2, 0] := by
    ext i
    fin_cases i <;>
      simp [scatterMatC₂_def, scatterMatR_def, uniformChainBenchmark,
        TightBindingImpurity.energyOfLambda_apply]
    norm_num
  have hT : transferMatrix uniformChainBenchmark 2 0 0 = 1 / 2 := by
    have hu := uniform_chain_transmission uniformChainBenchmark rfl rfl 1 0 1 2 1 2
      (by norm_num) (by norm_num) h1 h2
    simpa [one_div] using hu.1
  have hlit : literalTransfer11 uniformChainBenchmark 2 = -1 := by
    simp [literalTransfer11, tbPoly_def, tbOddFactor_def, tbEvenFactor_def,
      TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def, TightBindingImpurity.v₀_def,
      uniformChainBenchmark]
    norm_num
  refine ⟨⟨h1, h2⟩, hT, hlit, ?_, ?_, ?_⟩
  · rw [hT, hlit]; norm_num
  · rw [hlit]; norm_num
  · rw [hlit]; norm_num

end
end Papers.arxiv_2602_14105

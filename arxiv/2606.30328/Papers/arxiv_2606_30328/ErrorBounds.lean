module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Jon Cockayne, Chris. J. Oates,
   "Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in
   Machine Learning", arXiv:2606.30328 (v1), https://arxiv.org/abs/2606.30328. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30328.SpectralNugget
public import Papers.arxiv_2606_30328.PolynomialExtrapolation

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.TietzeExtension

/-!
# Extrapolation Error Bound (Theorem 1) and Numerical Error Bound (Theorem 2)

For `arXiv:2606.30328v1` (*Extrapolating from Regularised Solutions for Solving Ill-Conditioned
Linear Systems in Machine Learning* by Disha Hegde, Jon Cockayne, and Chris. J. Oates), this
module formalizes the exact-arithmetic convergence acceleration theorem (**Theorem 1**), the
total error decomposition `\eqref{eq: decompose}`, the
finite-precision numerical error stability theorem (**Theorem 2**), and
their combination with condition-number and a priori solution bounds
`\eqref{eq: er bd}`–`\eqref{eq: num er 2}`. All proofs are verified under standard Lean axioms.

## Main declarations

- **Taylor remainder for Tikhonov trajectory (`A2_proofs.tex` lines 90–115)**:
  `tikhonovTaylorPoly`, `abs_tikhonovSol_sub_taylor_le`.
- **Theorem 1 (`\label{cor: extrap error}`, `02_methodology.tex:73-84`)**:
  `extrapErrorBound_of_bound`, `extrapErrorBound`.
- **Error decomposition and Theorem 2 (`\label{thm: num er}`, `02_methodology.tex:113-128`)**:
  `total_error_decompose`, `numErrorBound_continuous`, `numErrorBound`.
- **Practical combined error bound (`02_methodology.tex:133-145`)**:
  `totalExtrapErrorBound_of_relError`.
-/

open Filter Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2606_30328

@[expose] public section

/-! ### 1. Taylor Remainder Bound for the Tikhonov Trajectory -/

section TaylorRemainder

/-- The `(n - 1)`-st degree Taylor polynomial of the `i`-th coordinate of
`σ ↦ (A + σ I)⁻¹ b` at `σ = 0`, with coefficients
`β_k = (-1)^k * [A^{-(k+1)} b]_i` (`A2_proofs.tex` line 92). -/
noncomputable def tikhonovTaylorPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (n : ℕ) (i : Fin d) : ℝ[X] :=
  ∑ k : Fin n,
    ((-1 : ℝ) ^ (k : ℕ) * (((A + (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^
      ((k : ℕ) + 1)) *ᵥ b) i) • Polynomial.X ^ (k : ℕ)

/-- Definitional formula for `tikhonovTaylorPoly`. -/
theorem tikhonovTaylorPoly_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    tikhonovTaylorPoly A b n i =
      ∑ k : Fin n,
        ((-1 : ℝ) ^ (k : ℕ) * (((A + (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^
          ((k : ℕ) + 1)) *ᵥ b) i) • Polynomial.X ^ (k : ℕ) :=
  rfl

/-- `tikhonovTaylorPoly A b n i` belongs to `polySubspace (monomialBasis n)`. -/
theorem tikhonovTaylorPoly_mem {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    tikhonovTaylorPoly A b n i ∈ polySubspace (monomialBasis n) :=
  (polySubspace (monomialBasis n)).sum_mem fun k _ ↦
    (polySubspace (monomialBasis n)).smul_mem _ (mem_polySubspace_self (monomialBasis n) k)

private lemma iteratedDerivWithin_Icc_eq_Ici {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) (i : Fin d)
    (k : ℕ) {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ Set.Icc 0 σ) :
    iteratedDerivWithin k (fun s ↦ tikhonovSol A b s i) (Set.Icc 0 σ) y =
      iteratedDerivWithin k (fun s ↦ tikhonovSol A b s i) (Set.Ici 0) y := by
  have hmem : y ∈ Set.Ioi (-hA.isHermitian.minEigenvalue) := by
    have hmin := hA.minEigenvalue_pos
    exact Set.mem_Ioi.mpr (by linarith [hy.1])
  have hcd : ContDiffAt ℝ k (fun s ↦ tikhonovSol A b s i) y :=
    (contDiffOn_tikhonovSol_apply_Ioi hA b i k).contDiffAt (isOpen_Ioi.mem_nhds hmem)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hσ) hcd hy,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd hy.1]

private lemma taylorWithinEval_tikhonovSol_eq {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) (i : Fin d)
    (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    taylorWithinEval (fun s ↦ tikhonovSol A b s i) m (Set.Icc 0 σ) 0 σ =
      (tikhonovTaylorPoly A b (m + 1) i).eval σ := by
  rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range, tikhonovTaylorPoly_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_zero, smul_eq_mul,
    iteratedDerivWithin_Icc_eq_Ici hA b i k hσ (Set.left_mem_Icc.mpr hσ.le),
    iteratedDerivWithin_tikhonovSol_apply hA b i k le_rfl]
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  have hfac_ne : ((k : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac_ne]

/-- **Lagrange Taylor remainder bound for `tikhonovSol`** (`A2_proofs.tex` lines 90–111):
for `n ≥ 1`, `A` positive definite, and `0 ≤ σ`,
`|[ (A + σ I)⁻¹ b ]_i - P_{n-1}(σ)| ≤ σ^n * λ_min(A)^{-(n+1)} * ‖b‖₂`. -/
theorem abs_tikhonovSol_sub_taylor_le {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) (i : Fin d)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    |tikhonovSol A b σ i - (tikhonovTaylorPoly A b n i).eval σ| ≤
      σ ^ n * hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have heval0 : (tikhonovTaylorPoly A b (m + 1) i).eval 0 = tikhonovSol A b 0 i := by
      rw [tikhonovTaylorPoly_def, Polynomial.eval_finsetSum, Fin.sum_univ_succ]
      simp [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, tikhonovSol_def]
    rw [heval0, sub_self, abs_zero]
    have hmin_nn : 0 ≤ hA.isHermitian.minEigenvalue⁻¹ := inv_nonneg.mpr hA.minEigenvalue_pos.le
    positivity
  · have huIcc : Set.uIcc (0 : ℝ) σ = Set.Icc 0 σ := Set.uIcc_of_le hσ_pos.le
    have hcont : ContDiffOn ℝ (m + 1) (fun s ↦ tikhonovSol A b s i) (Set.uIcc 0 σ) := by
      rw [huIcc]
      exact (contDiffOn_tikhonovSol_apply hA b i (m + 1)).mono Set.Icc_subset_Ici_self
    have hdiff : DifferentiableOn ℝ
        (iteratedDerivWithin m (fun s ↦ tikhonovSol A b s i) (Set.uIcc 0 σ))
        (Set.uIoo 0 σ) := by
      have hd := hcont.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast m.lt_succ_self) (uniqueDiffOn_uIcc hσ_pos.ne)
      exact hd.mono Set.Ioo_subset_Icc_self
    obtain ⟨y, hy, hrem⟩ :=
      taylor_mean_remainder_lagrange hσ_pos.ne hcont.of_succ hdiff
    have hy_Ioo : y ∈ Set.Ioo 0 σ := by
      simpa [Set.uIoo, hσ_pos.le] using hy
    rw [huIcc, taylorWithinEval_tikhonovSol_eq hA b i m hσ_pos] at hrem
    rw [hrem, sub_zero]
    rw [iteratedDerivWithin_Icc_eq_Ici hA b i (m + 1) hσ_pos (Set.Ioo_subset_Icc_self hy_Ioo),
      iteratedDerivWithin_tikhonovSol_apply hA b i (m + 1) hy_Ioo.1.le]
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_ne : ((m + 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
    have hsimp :
        ((-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) *
          (((A + y • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (m + 2)) *ᵥ b) i) *
            σ ^ (m + 1) / ((m + 1).factorial : ℝ) =
        (-1 : ℝ) ^ (m + 1) *
          (((A + y • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (m + 2)) *ᵥ b) i *
            σ ^ (m + 1) := by
      field_simp [hfac_ne]
    rw [hsimp, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hσ_pos.le _)]
    have hspec := abs_pow_inv_add_smul_one_mulVec_apply_le hA b (m + 1) hy_Ioo.1.le i
    calc
      |(((A + y • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (m + 2)) *ᵥ b) i| * σ ^ (m + 1)
          ≤ (hA.isHermitian.minEigenvalue⁻¹ ^ (m + 2) * ‖WithLp.toLp 2 b‖) * σ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hspec (pow_nonneg hσ_pos.le _)
      _ = σ ^ (m + 1) * hA.isHermitian.minEigenvalue⁻¹ ^ (m + 1 + 1) * ‖WithLp.toLp 2 b‖ := by
            ring

end TaylorRemainder

/-! ### 2. Theorem 1: Extrapolation Error Bound -/

section Theorem1

/-- **Theorem 1 (`\label{cor: extrap error}`, upper-bound parameter form)**:
for `f(σ) = (A + σ I)⁻¹ b` with `A` symmetric positive definite, `P = span{1, σ, ..., σ^{n-1}}`,
`P`-unisolvent reference nodes `σ_ref ⊂ [0, σ_max]`, and `h > 0`,
`‖f(0) - f_n^h(0)‖_∞ ≤ (1 + λ(0; Σ_ref)) * σ_max^n * λ_min(A)^{-(n+1)} * ‖b‖₂ * h^n`. -/
theorem extrapErrorBound_of_bound {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ)
    {σ_ref : Fin n → ℝ} {σ_max : ℝ} (hσ_max : 0 ≤ σ_max)
    (hσ : ∀ i : Fin n, σ_ref i ∈ Set.Icc 0 σ_max)
    (huni : IsUnisolvent (monomialBasis n) σ_ref)
    {h : ℝ} (hh : 0 < h) :
    ‖tikhonovSol A b 0 - extrapEstimator (monomialBasis n) (h • σ_ref) (tikhonovSol A b)‖ ≤
      (1 + lebesgueFn (monomialBasis n) σ_ref 0) * σ_max ^ n *
        hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ * h ^ n := by
  have hdil := isDilationInvariant_monomialBasis n
  have hσ_h : ∀ j : Fin n, (h • σ_ref) j ∈ Set.Icc 0 (h * σ_max) := fun j ↦
    ⟨mul_nonneg hh.le (hσ j).1, mul_le_mul_of_nonneg_left (hσ j).2 hh.le⟩
  have hL_nn : 0 ≤ 1 + lebesgueFn (monomialBasis n) σ_ref 0 := by
    linarith [lebesgueFn_nonneg (monomialBasis n) σ_ref 0]
  have hrhs_nn : 0 ≤ (1 + lebesgueFn (monomialBasis n) σ_ref 0) * σ_max ^ n *
      hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ * h ^ n := by
    have hmin_nn : 0 ≤ hA.isHermitian.minEigenvalue⁻¹ := inv_nonneg.mpr hA.minEigenvalue_pos.le
    positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro i
  have hcont_i : Continuous (fun t : Set.Icc 0 (h * σ_max) ↦ tikhonovSol A b t.1 i) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((contDiffOn_tikhonovSol_apply hA b i 0).continuousOn.mono Set.Icc_subset_Ici_self)
  let f_hi : C(Set.Icc 0 (h * σ_max), ℝ) := ⟨fun t ↦ tikhonovSol A b t.1 i, hcont_i⟩
  let β : Fin n → ℝ := fun k ↦
    (-1 : ℝ) ^ (k : ℕ) * (((A + (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^
      ((k : ℕ) + 1)) *ᵥ b) i
  have hpoly_eq : (∑ k : Fin n, β k • monomialBasis n k) = tikhonovTaylorPoly A b n i :=
    rfl
  have hprop2 := abs_sub_extrapProjScalar_smul_le hdil hσ_max hσ huni hh f_hi β
  have hproj_eq :
      extrapProjScalar (monomialBasis n) (h • σ_ref) hσ_h f_hi =
        extrapEstimator (monomialBasis n) (h • σ_ref) (tikhonovSol A b) i := by
    simp [extrapProjScalar_def, extrapEstimator_def, vecPolyInterp_def, f_hi]
  have hnorm_R :
      ‖f_hi - (∑ k : Fin n, β k • monomialBasis n k).toContinuousMapOn
          (Set.Icc 0 (h * σ_max))‖ ≤
        (h * σ_max) ^ n * hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ := by
    have hmin_nn : 0 ≤ hA.isHermitian.minEigenvalue⁻¹ := inv_nonneg.mpr hA.minEigenvalue_pos.le
    have hcoeff_nn : 0 ≤ hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ := by
      positivity
    rw [mul_assoc]
    refine (ContinuousMap.norm_le
      (f_hi - (∑ k : Fin n, β k • monomialBasis n k).toContinuousMapOn (Set.Icc 0 (h * σ_max)))
      (mul_nonneg (pow_nonneg (mul_nonneg hh.le hσ_max) n) hcoeff_nn)).mpr fun t ↦ ?_
    rw [hpoly_eq]
    have ht_taylor := abs_tikhonovSol_sub_taylor_le (n := n) hA b i t.2.1
    have ht_pow : t.1 ^ n ≤ (h * σ_max) ^ n := pow_le_pow_left₀ t.2.1 t.2.2 n
    calc
      |(f_hi - (tikhonovTaylorPoly A b n i).toContinuousMapOn (Set.Icc 0 (h * σ_max))) t|
          = |tikhonovSol A b t.1 i - (tikhonovTaylorPoly A b n i).eval t.1| := by
              simp [f_hi]
      _ ≤ t.1 ^ n * hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ := ht_taylor
      _ = t.1 ^ n * (hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖) := by ring
      _ ≤ (h * σ_max) ^ n *
            (hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖) :=
            mul_le_mul_of_nonneg_right ht_pow hcoeff_nn
  rw [Pi.sub_apply, Real.norm_eq_abs, ← hproj_eq]
  calc
    |f_hi ⟨0, Set.left_mem_Icc.mpr (mul_nonneg hh.le hσ_max)⟩ -
        extrapProjScalar (monomialBasis n) (h • σ_ref) hσ_h f_hi|
        ≤ (1 + lebesgueFn (monomialBasis n) σ_ref 0) *
            ‖f_hi - (∑ k : Fin n, β k • monomialBasis n k).toContinuousMapOn
              (Set.Icc 0 (h * σ_max))‖ := hprop2
    _ ≤ (1 + lebesgueFn (monomialBasis n) σ_ref 0) *
          ((h * σ_max) ^ n * hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖) :=
          mul_le_mul_of_nonneg_left hnorm_R hL_nn
    _ = (1 + lebesgueFn (monomialBasis n) σ_ref 0) * σ_max ^ n *
          hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ * h ^ n := by
          rw [mul_pow]
          ring

/-- **Theorem 1 (`\label{cor: extrap error}`, `02_methodology.tex:73-84`)**:
exact statement with `σ_max := max_i σ_ref i` (`Finset.univ.sup' Finset.univ_nonempty σ_ref`)
for nonnegative `P`-unisolvent reference nodes `σ_ref : Fin n → ℝ` and `h > 0`. -/
theorem extrapErrorBound {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ)
    {σ_ref : Fin n → ℝ} (hσ_nn : ∀ i : Fin n, 0 ≤ σ_ref i)
    (huni : IsUnisolvent (monomialBasis n) σ_ref)
    {h : ℝ} (hh0 : 0 < h) :
    let σ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty σ_ref
    ‖tikhonovSol A b 0 - extrapEstimator (monomialBasis n) (h • σ_ref) (tikhonovSol A b)‖ ≤
      (1 + lebesgueFn (monomialBasis n) σ_ref 0) * σ_max ^ n *
        hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ * h ^ n := by
  intro σ_max
  have hσ_max : 0 ≤ σ_max := by
    have i₀ : Fin n := ⟨0, NeZero.pos n⟩
    exact (hσ_nn i₀).trans (Finset.le_sup' σ_ref (Finset.mem_univ i₀))
  have hσ : ∀ i : Fin n, σ_ref i ∈ Set.Icc 0 σ_max := fun i ↦
    ⟨hσ_nn i, Finset.le_sup' σ_ref (Finset.mem_univ i)⟩
  exact extrapErrorBound_of_bound hA b hσ_max hσ huni hh0

end Theorem1

/-! ### 3. Error Decomposition (`\eqref{eq: decompose}`) and Theorem 2 -/

section Theorem2

/-- **Total error decomposition (`\eqref{eq: decompose}`, `02_methodology.tex:113-116`)**:
for any seminormed additive commutative group,
`‖f₀ - Π_Σ[f_hat]‖ ≤ ‖f₀ - Π_Σ[f]‖ + ‖Π_Σ[f] - Π_Σ[f_hat]‖`. -/
theorem total_error_decompose {V : Type*} [SeminormedAddCommGroup V]
    (f₀ extrap_exact extrap_approx : V) :
    ‖f₀ - extrap_approx‖ ≤ ‖f₀ - extrap_exact‖ + ‖extrap_exact - extrap_approx‖ :=
  norm_sub_le_norm_sub_add_norm_sub f₀ extrap_exact extrap_approx

/-- **Theorem 2 (`\label{thm: num er}`, continuous-extension form, `A2_proofs.tex` line 127)**:
for any `fc, fhat_c ∈ C([0, h * σ_max], ℝ^d)` and `P`-unisolvent `σ_ref ⊂ [0, σ_max]`,
`‖Π_{Σ_h}[fc] - Π_{Σ_h}[fhat_c]‖_∞ ≤ λ(0; Σ_ref) * ‖fc - fhat_c‖_∞`. -/
theorem numErrorBound_continuous {d n : ℕ}
    {σ_ref : Fin n → ℝ} {σ_max : ℝ} (hσ : ∀ i : Fin n, σ_ref i ∈ Set.Icc 0 σ_max)
    (huni : IsUnisolvent (monomialBasis n) σ_ref)
    {h : ℝ} (hh : 0 < h)
    (fc fhat_c : C(Set.Icc 0 (h * σ_max), Fin d → ℝ)) :
    let hσ_h : ∀ i : Fin n, (h • σ_ref) i ∈ Set.Icc 0 (h * σ_max) := fun i ↦
      ⟨mul_nonneg hh.le (hσ i).1, mul_le_mul_of_nonneg_left (hσ i).2 hh.le⟩
    ‖extrapProj (monomialBasis n) (h • σ_ref) hσ_h fc -
        extrapProj (monomialBasis n) (h • σ_ref) hσ_h fhat_c‖ ≤
      lebesgueFn (monomialBasis n) σ_ref 0 * ‖fc - fhat_c‖ := by
  intro hσ_h
  have hdil := isDilationInvariant_monomialBasis n
  have huni_h := huni.smul_of_dilationInvariant hdil hh
  have hleb_nn : 0 ≤ lebesgueFn (monomialBasis n) σ_ref 0 :=
    lebesgueFn_nonneg (monomialBasis n) σ_ref 0
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hleb_nn (norm_nonneg _))]
  intro k
  let proj := extrapProjScalar (monomialBasis n) (h • σ_ref) hσ_h
  let gk : C(Set.Icc 0 (h * σ_max), ℝ) :=
    ⟨fun t ↦ (fc - fhat_c) t k, by fun_prop⟩
  have heq :
      (extrapProj (monomialBasis n) (h • σ_ref) hσ_h fc -
        extrapProj (monomialBasis n) (h • σ_ref) hσ_h fhat_c) k = proj gk := by
    rw [← map_sub]
    rfl
  have hgk_norm : ‖gk‖ ≤ ‖fc - fhat_c‖ := by
    refine (ContinuousMap.norm_le gk (norm_nonneg _)).mpr fun t ↦ ?_
    have h1 : |gk t| ≤ ‖(fc - fhat_c) t‖ := by
      simpa [gk, Real.norm_eq_abs] using norm_le_pi_norm ((fc - fhat_c) t) k
    exact h1.trans (ContinuousMap.norm_coe_le_norm (fc - fhat_c) t)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  change |(extrapProj (monomialBasis n) (h • σ_ref) hσ_h fc -
    extrapProj (monomialBasis n) (h • σ_ref) hσ_h fhat_c) k| ≤ _
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖proj gk‖ ≤ ‖proj‖ * ‖gk‖ := proj.le_opNorm gk
    _ = lebesgueFn (monomialBasis n) σ_ref 0 * ‖gk‖ := by
          rw [norm_extrapProjScalar_eq hσ_h huni_h, lebesgueFn_smul_zero hdil huni hh]
    _ ≤ lebesgueFn (monomialBasis n) σ_ref 0 * ‖fc - fhat_c‖ :=
          mul_le_mul_of_nonneg_left hgk_norm hleb_nn

/-- **Theorem 2 (`\label{thm: num er}`, `02_methodology.tex:121-128` & `A2_proofs.tex:124-141`)**:
for any `f, f_hat : ℝ → Fin d → ℝ` (with `f_hat` arbitrary on `[0, ∞)`), `P`-unisolvent
`σ_ref ⊂ [0, σ_max]`, and `h > 0`,
`‖Π_{Σ_h}[f] - Π_{Σ_h}[f_hat]‖_∞ ≤ λ(0; Σ_ref) * ‖f - f_hat‖_{∞, Σ_h}`,
where `‖f - f_hat‖_{∞, Σ_h} = sup_{i : Fin n} ‖f(h σ_i) - f_hat(h σ_i)‖_∞`. -/
theorem numErrorBound {d n : ℕ} [NeZero n]
    {σ_ref : Fin n → ℝ} {σ_max : ℝ} (hσ : ∀ i : Fin n, σ_ref i ∈ Set.Icc 0 σ_max)
    (huni : IsUnisolvent (monomialBasis n) σ_ref)
    {h : ℝ} (hh : 0 < h) (f f_hat : ℝ → Fin d → ℝ) :
    let δ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin n ↦ ‖f ((h • σ_ref) i) - f_hat ((h • σ_ref) i)‖
    ‖extrapEstimator (monomialBasis n) (h • σ_ref) f -
        extrapEstimator (monomialBasis n) (h • σ_ref) f_hat‖ ≤
      lebesgueFn (monomialBasis n) σ_ref 0 * δ_max := by
  intro δ_max
  have hdil := isDilationInvariant_monomialBasis n
  have huni_h := huni.smul_of_dilationInvariant hdil hh
  have hσ_h : ∀ i : Fin n, (h • σ_ref) i ∈ Set.Icc 0 (h * σ_max) := fun i ↦
    ⟨mul_nonneg hh.le (hσ i).1, mul_le_mul_of_nonneg_left (hσ i).2 hh.le⟩
  have hδ_nn : 0 ≤ δ_max := by
    have i₀ : Fin n := ⟨0, NeZero.pos n⟩
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun i : Fin n ↦ ‖f ((h • σ_ref) i) - f_hat ((h • σ_ref) i)‖)
        (Finset.mem_univ i₀))
  have hleb_nn : 0 ≤ lebesgueFn (monomialBasis n) σ_ref 0 :=
    lebesgueFn_nonneg (monomialBasis n) σ_ref 0
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hleb_nn hδ_nn)]
  intro k
  let e : Fin n → Set.Icc 0 (h * σ_max) := fun i ↦ ⟨(h • σ_ref) i, hσ_h i⟩
  have he_inj : Function.Injective e := fun i j hij ↦
    huni_h.injective (congrArg Subtype.val hij)
  have he : Topology.IsClosedEmbedding e :=
    continuous_of_discreteTopology.isClosedEmbedding he_inj
  let f₀ : C(Fin n, ℝ) :=
    ⟨fun i ↦ f ((h • σ_ref) i) k - f_hat ((h • σ_ref) i) k, continuous_of_discreteTopology⟩
  have hf₀ : ∀ i : Fin n, f₀ i ∈ Set.Icc (-δ_max) δ_max := fun i ↦ by
    refine Set.mem_Icc.mpr (abs_le.mp ?_)
    have hcoord : |f ((h • σ_ref) i) k - f_hat ((h • σ_ref) i) k| ≤
        ‖f ((h • σ_ref) i) - f_hat ((h • σ_ref) i)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (f ((h • σ_ref) i) - f_hat ((h • σ_ref) i)) k
    exact hcoord.trans
      (Finset.le_sup' (fun j : Fin n ↦ ‖f ((h • σ_ref) j) - f_hat ((h • σ_ref) j)‖)
        (Finset.mem_univ i))
  obtain ⟨gk, hgk_mem, hgk_ext⟩ :=
    f₀.exists_extension_forall_mem_of_isClosedEmbedding hf₀
      ⟨0, Set.mem_Icc.mpr ⟨neg_nonpos.mpr hδ_nn, hδ_nn⟩⟩ he
  have hgk_norm : ‖gk‖ ≤ δ_max := by
    refine (ContinuousMap.norm_le gk hδ_nn).mpr fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact hgk_mem y
  let proj := extrapProjScalar (monomialBasis n) (h • σ_ref) hσ_h
  have heq :
      (extrapEstimator (monomialBasis n) (h • σ_ref) f -
        extrapEstimator (monomialBasis n) (h • σ_ref) f_hat) k = proj gk := by
    change (vecPolyInterp (monomialBasis n) (h • σ_ref) f k).eval 0 -
      (vecPolyInterp (monomialBasis n) (h • σ_ref) f_hat k).eval 0 = proj gk
    rw [extrapProjScalar_apply_eq_sum hσ_h huni_h gk,
      vecPolyInterp_def, vecPolyInterp_def,
      polyInterp_eq_sum_smul_lagrangeElem huni_h,
      polyInterp_eq_sum_smul_lagrangeElem huni_h,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : gk ⟨(h • σ_ref) i, hσ_h i⟩ = f₀ i := congr_fun hgk_ext i
    rw [hgi]
    simp only [f₀, ContinuousMap.coe_mk, Polynomial.eval_smul, smul_eq_mul]
    ring
  rw [Pi.sub_apply, Real.norm_eq_abs]
  change |(extrapEstimator (monomialBasis n) (h • σ_ref) f -
    extrapEstimator (monomialBasis n) (h • σ_ref) f_hat) k| ≤ _
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖proj gk‖ ≤ ‖proj‖ * ‖gk‖ := proj.le_opNorm gk
    _ = lebesgueFn (monomialBasis n) σ_ref 0 * ‖gk‖ := by
          rw [norm_extrapProjScalar_eq hσ_h huni_h, lebesgueFn_smul_zero hdil huni hh]
    _ ≤ lebesgueFn (monomialBasis n) σ_ref 0 * δ_max :=
          mul_le_mul_of_nonneg_left hgk_norm hleb_nn

end Theorem2

/-! ### 4. Combined Practical Error Bound (`\eqref{eq: er bd}`–`\eqref{eq: num er 2}`) -/

section CombinedBound

/-- **Practical total error bound (`02_methodology.tex:133-145`)**:
combining **Theorem 1**, **Theorem 2**,
`\eqref{eq: decompose}`, the dominant-error condition
`‖f - f_hat‖_{∞, Σ_h} ≤ ‖f(h σ_min) - f_hat(h σ_min)‖_∞`, the relative solver error bound
`‖f(h σ_min) - f_hat(h σ_min)‖_∞ ≤ ε_MP * κ(A + h σ_min I) * ‖f(h σ_min)‖_∞` (`\eqref{eq: er bd}`),
and the a priori solution bound `‖f(h σ_min)‖_∞ ≤ λ_min(A)⁻¹ * ‖b‖₂` (`\eqref{eq: num er 2}`). -/
theorem totalExtrapErrorBound_of_relError {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ)
    {σ_ref : Fin n → ℝ} {σ_min σ_max ε_MP : ℝ}
    (hσ_min : 0 ≤ σ_min) (hσ_max : 0 ≤ σ_max)
    (hσ : ∀ i : Fin n, σ_ref i ∈ Set.Icc 0 σ_max)
    (huni : IsUnisolvent (monomialBasis n) σ_ref)
    {h : ℝ} (hh : 0 < h) (hε : 0 ≤ ε_MP)
    (f_hat : ℝ → Fin d → ℝ)
    (hdom : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ‖tikhonovSol A b ((h • σ_ref) i) - f_hat ((h • σ_ref) i)‖) ≤
        ‖tikhonovSol A b (h * σ_min) - f_hat (h * σ_min)‖)
    (hrel : ‖tikhonovSol A b (h * σ_min) - f_hat (h * σ_min)‖ ≤
      ε_MP * (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
        ‖tikhonovSol A b (h * σ_min)‖) :
    ‖tikhonovSol A b 0 - extrapEstimator (monomialBasis n) (h • σ_ref) f_hat‖ ≤
      (1 + lebesgueFn (monomialBasis n) σ_ref 0) * σ_max ^ n *
        hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ * h ^ n +
      lebesgueFn (monomialBasis n) σ_ref 0 * ε_MP *
        (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
        hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ := by
  have hdecomp := total_error_decompose (tikhonovSol A b 0)
    (extrapEstimator (monomialBasis n) (h • σ_ref) (tikhonovSol A b))
    (extrapEstimator (monomialBasis n) (h • σ_ref) f_hat)
  have hthm1 := extrapErrorBound_of_bound hA b hσ_max hσ huni hh
  have hthm2 := numErrorBound hσ huni hh (tikhonovSol A b) f_hat
  have hleb_nn : 0 ≤ lebesgueFn (monomialBasis n) σ_ref 0 :=
    lebesgueFn_nonneg (monomialBasis n) σ_ref 0
  have hcond_nn :
      0 ≤ (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
    zero_le_one.trans (one_le_l2CondNumber_add_smul_one hA (mul_nonneg hh.le hσ_min))
  have hsol_bd :
      ‖tikhonovSol A b (h * σ_min)‖ ≤
        hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ :=
    norm_tikhonovSol_le_inv_minEigenvalue_mul_norm_two hA b (mul_nonneg hh.le hσ_min)
  have hnum_bd :
      ‖extrapEstimator (monomialBasis n) (h • σ_ref) (tikhonovSol A b) -
          extrapEstimator (monomialBasis n) (h • σ_ref) f_hat‖ ≤
        lebesgueFn (monomialBasis n) σ_ref 0 * ε_MP *
          (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ := by
    calc
      ‖extrapEstimator (monomialBasis n) (h • σ_ref) (tikhonovSol A b) -
          extrapEstimator (monomialBasis n) (h • σ_ref) f_hat‖
          ≤ lebesgueFn (monomialBasis n) σ_ref 0 *
              Finset.univ.sup' Finset.univ_nonempty
                (fun i : Fin n ↦ ‖tikhonovSol A b ((h • σ_ref) i) - f_hat ((h • σ_ref) i)‖) :=
            hthm2
      _ ≤ lebesgueFn (monomialBasis n) σ_ref 0 *
            ‖tikhonovSol A b (h * σ_min) - f_hat (h * σ_min)‖ :=
            mul_le_mul_of_nonneg_left hdom hleb_nn
      _ ≤ lebesgueFn (monomialBasis n) σ_ref 0 *
            (ε_MP * (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
              ‖tikhonovSol A b (h * σ_min)‖) :=
            mul_le_mul_of_nonneg_left hrel hleb_nn
      _ ≤ lebesgueFn (monomialBasis n) σ_ref 0 *
            (ε_MP * (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
              (hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖)) := by
            gcongr
      _ = lebesgueFn (monomialBasis n) σ_ref 0 * ε_MP *
            (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
            hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ := by
            ring
  exact hdecomp.trans (add_le_add hthm1 hnum_bd)

end CombinedBound

end

end Papers.arxiv_2606_30328

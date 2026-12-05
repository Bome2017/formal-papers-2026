module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v1),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_02106.SchwingerKeldysh
public import Papers.arxiv_2602_02106.TightBinding
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Short-Time Source Splitting, Lattice Weyl Symbol, and Keldysh Action

Formalization of Section 4 (`main.tex:332-425`) and Appendix B.1 (`main.tex:1190-1211`) of Murugan
and van Zyl (`arXiv:2602.02106v1`), proved under standard Lean axioms:
* **Short-Time Source Splitting**: `exp_sub_source_splitting`, `exp_sub_source_splitting_right`,
  and `exp_sub_krylovPosMatrix_splitting_entry`.
* **Lattice Fourier Kernel & Weyl Symbol Gradient Expansion**: `fourier_int_eq_ite`,
  `latticeWeylSymbol`, `latticeWeylSymbol_eq_trig`,
  `tightBindingMatrix_eq_fourier_latticeWeylSymbol`, `tightBindingMatrix_eq_fourier_symmetricCos`,
  `latticeWeylSymbolStep`, `latticeWeylSymbolStep_asymptotics`, and
  `latticeWeylSymbol_gradient_bound`.
* **Path-Integral Keldysh Action & Saddle Equations**: `singleBranchAction`, `keldyshAction`,
  `singleBranchAction_sub_eq_keldyshAction`, and `hasDerivAt_keldyshAction`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_02106

private lemma isBigO_sq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf0 : f 0 = 0) (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf'0 : f' 0 = 0) (hf'_diff : DifferentiableAt ℝ f' 0) :
    f =O[nhds (0 : ℝ)] (fun Δt : ℝ ↦ Δt ^ 2) := by
  have hL : HasDerivAt f' (deriv f' 0) 0 := hf'_diff.hasDerivAt
  have hbound := (hasDerivAt_iff_isLittleO_nhds_zero.mp hL).bound zero_lt_one
  have hnorm : ∀ᶠ x : ℝ in nhds 0, ‖f' x‖ ≤ (1 + ‖deriv f' 0‖) * |x| := by
    filter_upwards [hbound] with x hx
    simp only [zero_add, hf'0, sub_zero, Real.norm_eq_abs, one_mul] at hx
    calc ‖f' x‖ = ‖(f' x - x • deriv f' 0) + x • deriv f' 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f' x - x • deriv f' 0‖ + ‖x • deriv f' 0‖ := norm_add_le _ _
      _ ≤ |x| + |x| * ‖deriv f' 0‖ := by gcongr; rw [norm_smul, Real.norm_eq_abs]
      _ = (1 + ‖deriv f' 0‖) * |x| := by ring
  obtain ⟨δ, hδ, hbal⟩ := Metric.nhds_basis_ball.eventually_iff.mp hnorm
  refine Asymptotics.isBigO_iff.mpr ⟨1 + ‖deriv f' 0‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with Δt hΔt
  have hΔt_abs : |Δt| < δ := by simpa [Real.dist_eq] using hΔt
  have hmvt := (convex_uIcc (0 : ℝ) Δt).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (fun s _ ↦ (hf s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hs_le : |s| ≤ |Δt| := by
        rcases le_total 0 Δt with h | h
        · rw [Set.uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
        · rw [Set.uIcc_of_ge h] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hs_le.trans_lt hΔt_abs
      exact (hbal hs_ball).trans (mul_le_mul_of_nonneg_left hs_le (by positivity)))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmvt
  exact hmvt.trans_eq (by rw [Real.norm_eq_abs, abs_sq])

private lemma isBigO_cube_of_hasDerivAt {f f' f'' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf'0 : f' 0 = 0)
    (hf' : ∀ s : ℝ, HasDerivAt f' (f'' s) s) (hf''0 : f'' 0 = 0)
    (hf''_diff : DifferentiableAt ℝ f'' 0) :
    f =O[nhds (0 : ℝ)] (fun h : ℝ ↦ h ^ 3) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (isBigO_sq_of_hasDerivAt hf'0 hf' hf''0 hf''_diff)
  obtain ⟨δ, hδ, hbal⟩ := Metric.nhds_basis_ball.eventually_iff.mp hC
  let C' := max C 0
  refine Asymptotics.isBigO_iff.mpr ⟨C', ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh
  have hmvt := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := C' * |h| ^ 2) (fun s _ ↦ (hf s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hs_le : |s| ≤ |h| := by
        rcases le_total 0 h with hl | hl
        · rw [Set.uIcc_of_le hl] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hl]; exact hs.2
        · rw [Set.uIcc_of_ge hl] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos hl]; linarith [hs.1]
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hs_le.trans_lt hh_abs
      have hsb := hbal hs_ball
      rw [Real.norm_eq_abs]
      simp only [Real.norm_eq_abs, abs_sq] at hsb
      have hsq : s ^ 2 ≤ |h| ^ 2 := sq_abs s ▸ pow_le_pow_left₀ (abs_nonneg s) hs_le 2
      calc |f' s| ≤ C * s ^ 2 := hsb
        _ ≤ C' * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg s)
        _ ≤ C' * |h| ^ 2 := mul_le_mul_of_nonneg_left hsq (le_max_right C 0))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_succ] at hmvt
  simpa only [Real.norm_eq_abs, abs_pow] using hmvt

section ShortTimeSplitting
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma exp_diagonal_linfty {d : ℕ} (v : Fin d → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun n ↦ Complex.exp (v n)) := by
  have h0 : NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (NormedSpace.exp v) := by
    convert Matrix.exp_diagonal v; exact rfl
  rw [h0]; congr 1; ext n; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

private lemma hasDerivAt_exp_c_smul' {d : ℕ} (c : ℂ) (H : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * u) • H))
      ((c • H) * NormedSpace.exp ((c * t) • H)) t := by
  rw [show (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H)) =
    fun u : ℝ ↦ NormedSpace.exp (u • (c • H)) from funext fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm (u : ℂ) c]]
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • H) t
  rwa [← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) c] at h

private lemma hasDerivAt_exp_prod_c {d : ℕ} (c : ℂ) (J : ℝ)
    (N : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * ((u * J : ℝ) : ℂ)) • N))
      (((c * (J : ℂ)) • N) * NormedSpace.exp ((c * ((s * J : ℝ) : ℂ)) • N)) s := by
  have heq : (fun u : ℝ ↦ NormedSpace.exp ((c * ((u * J : ℝ) : ℂ)) • N)) =
      fun u : ℝ ↦ NormedSpace.exp (((c * (J : ℂ)) * (u : ℂ)) • N) :=
    funext fun u ↦ by
      have hm : c * ((u * J : ℝ) : ℂ) = (c * (J : ℂ)) * (u : ℂ) := by push_cast; ring
      rw [hm]
  rw [heq]
  refine (hasDerivAt_exp_c_smul' (c * (J : ℂ)) N s).congr_deriv ?_
  have hm : c * ((s * J : ℝ) : ℂ) = (c * (J : ℂ)) * (s : ℂ) := by push_cast; ring
  rw [hm]

/-- Short-time Trotter--Suzuki source splitting (`main.tex:332-339`, left ordering):
`exp(-i Δt (H - J N)) - exp(i Δt J N) exp(-i Δt H) = O(Δt²)` as `Δt → 0`. -/
theorem exp_sub_source_splitting {d : ℕ} (H N : Matrix (Fin d) (Fin d) ℂ) (J : ℝ) :
    (fun Δt : ℝ ↦ NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (H - (J : ℂ) • N)) -
      NormedSpace.exp ((Complex.I * ((Δt * J : ℝ) : ℂ)) • N) *
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)) =O[nhds (0 : ℝ)]
      (fun Δt : ℝ ↦ Δt ^ 2) := by
  let E₁ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun u ↦ NormedSpace.exp ((-Complex.I * (u : ℂ)) • (H - (J : ℂ) • N))
  let E₂ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun u ↦ NormedSpace.exp ((Complex.I * ((u * J : ℝ) : ℂ)) • N)
  let E₃ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun u ↦ NormedSpace.exp ((-Complex.I * (u : ℂ)) • H)
  let f' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦
    ((-Complex.I) • (H - (J : ℂ) • N)) * E₁ s -
      (((Complex.I * (J : ℂ)) • N) * E₂ s * E₃ s + E₂ s * (((-Complex.I) • H) * E₃ s))
  have hd₁ (s : ℝ) : HasDerivAt E₁ (((-Complex.I) • (H - (J : ℂ) • N)) * E₁ s) s :=
    hasDerivAt_exp_c_smul' (-Complex.I) (H - (J : ℂ) • N) s
  have hd₂ (s : ℝ) : HasDerivAt E₂ (((Complex.I * (J : ℂ)) • N) * E₂ s) s :=
    hasDerivAt_exp_prod_c Complex.I J N s
  have hd₃ (s : ℝ) : HasDerivAt E₃ (((-Complex.I) • H) * E₃ s) s :=
    hasDerivAt_exp_c_smul' (-Complex.I) H s
  refine isBigO_sq_of_hasDerivAt (f' := f') ?_ (fun s ↦ (hd₁ s).sub ((hd₂ s).mul (hd₃ s))) ?_ ?_
  · dsimp [E₁, E₂, E₃]; simp
  · dsimp [f', E₁, E₂, E₃]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_smul, NormedSpace.exp_zero,
      Matrix.mul_one, Matrix.one_mul, smul_sub, neg_smul]
    ext i j; simp; ring
  · have h1 := (hd₁ 0).differentiableAt.const_mul ((-Complex.I) • (H - (J : ℂ) • N))
    have h2 := (((hd₂ 0).differentiableAt.const_mul
      ((Complex.I * (J : ℂ)) • N)).mul (hd₃ 0).differentiableAt).add
      ((hd₂ 0).differentiableAt.mul ((hd₃ 0).differentiableAt.const_mul ((-Complex.I) • H)))
    exact h1.sub h2

/-- Short-time Trotter--Suzuki source splitting (right ordering, matching `main.tex:336`):
`exp(-i Δt (H - J N)) - exp(-i Δt H) exp(i Δt J N) = O(Δt²)` as `Δt → 0`. -/
theorem exp_sub_source_splitting_right {d : ℕ} (H N : Matrix (Fin d) (Fin d) ℂ) (J : ℝ) :
    (fun Δt : ℝ ↦ NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (H - (J : ℂ) • N)) -
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * ((Δt * J : ℝ) : ℂ)) • N)) =O[nhds (0 : ℝ)]
      (fun Δt : ℝ ↦ Δt ^ 2) := by
  let E₁ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun u ↦ NormedSpace.exp ((-Complex.I * (u : ℂ)) • (H - (J : ℂ) • N))
  let E₂ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun u ↦ NormedSpace.exp ((Complex.I * ((u * J : ℝ) : ℂ)) • N)
  let E₃ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun u ↦ NormedSpace.exp ((-Complex.I * (u : ℂ)) • H)
  let f' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦
    ((-Complex.I) • (H - (J : ℂ) • N)) * E₁ s -
      ((((-Complex.I) • H) * E₃ s) * E₂ s + E₃ s * (((Complex.I * (J : ℂ)) • N) * E₂ s))
  have hd₁ (s : ℝ) : HasDerivAt E₁ (((-Complex.I) • (H - (J : ℂ) • N)) * E₁ s) s :=
    hasDerivAt_exp_c_smul' (-Complex.I) (H - (J : ℂ) • N) s
  have hd₂ (s : ℝ) : HasDerivAt E₂ (((Complex.I * (J : ℂ)) • N) * E₂ s) s :=
    hasDerivAt_exp_prod_c Complex.I J N s
  have hd₃ (s : ℝ) : HasDerivAt E₃ (((-Complex.I) • H) * E₃ s) s :=
    hasDerivAt_exp_c_smul' (-Complex.I) H s
  refine isBigO_sq_of_hasDerivAt (f' := f') ?_ (fun s ↦ (hd₁ s).sub ((hd₃ s).mul (hd₂ s))) ?_ ?_
  · dsimp [E₁, E₂, E₃]; simp
  · dsimp [f', E₁, E₂, E₃]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_smul, NormedSpace.exp_zero,
      Matrix.mul_one, Matrix.one_mul, smul_sub, neg_smul]
    ext i j; simp; ring
  · have h1 := (hd₁ 0).differentiableAt.const_mul ((-Complex.I) • (H - (J : ℂ) • N))
    have h2 := (((hd₃ 0).differentiableAt.const_mul ((-Complex.I) • H)).mul
      (hd₂ 0).differentiableAt).add ((hd₃ 0).differentiableAt.mul
      ((hd₂ 0).differentiableAt.const_mul ((Complex.I * (J : ℂ)) • N)))
    exact h1.sub h2

/-- Matrix-element corollary of `exp_sub_source_splitting_right` for diagonal `N = krylovPosMatrix`
(eq. (336), `main.tex:332-339`):
`⟨m | e^{-i Δt (H - J n̂)} | k⟩ - e^{i Δt J k} ⟨m | e^{-i Δt H} | k⟩ = O(Δt²)`. -/
theorem exp_sub_krylovPosMatrix_splitting_entry {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (J : ℝ)
    (m k : Fin d) :
    (fun Δt : ℝ ↦
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (H - (J : ℂ) • krylovPosMatrix d)) m k -
        Complex.exp (Complex.I * ((Δt * J : ℝ) : ℂ) * (k : ℂ)) *
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) m k) =O[nhds (0 : ℝ)]
      (fun Δt : ℝ ↦ Δt ^ 2) := by
  have hmat := exp_sub_source_splitting_right H (krylovPosMatrix d) J
  refine Asymptotics.isBigO_iff.mpr ?_
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hmat
  refine ⟨C, hC.mono fun Δt hΔt ↦ ?_⟩
  have hdiag : (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) *
      NormedSpace.exp ((Complex.I * ((Δt * J : ℝ) : ℂ)) • krylovPosMatrix d)) m k =
      Complex.exp (Complex.I * ((Δt * J : ℝ) : ℂ) * (k : ℂ)) *
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) m k := by
    have hsm : ((Complex.I * ((Δt * J : ℝ) : ℂ)) • krylovPosMatrix d) =
        Matrix.diagonal (fun n : Fin d ↦ Complex.I * ((Δt * J : ℝ) : ℂ) * (n : ℂ)) := by
      ext i j; rw [krylovPosMatrix_def]; by_cases hij : i = j <;> simp [hij]
    have hexp_diag : NormedSpace.exp
        (Matrix.diagonal fun n : Fin d ↦ Complex.I * ((Δt * J : ℝ) : ℂ) * (n : ℂ)) =
        Matrix.diagonal fun n : Fin d ↦
          Complex.exp (Complex.I * ((Δt * J : ℝ) : ℂ) * (n : ℂ)) :=
      exp_diagonal_linfty _
    rw [hsm, hexp_diag, Matrix.mul_diagonal, mul_comm]
  rw [← hdiag]
  exact (Matrix.norm_apply_le_linfty_opNorm _ m k).trans hΔt

end ShortTimeSplitting

/-- Lattice Fourier orthogonality kernel (`main.tex:344-354`):
`(2π)⁻¹ ∫_{-π}^π exp(i p (m - k)) dp = δ_{m, k}` for `m k : ℤ`. -/
theorem fourier_int_eq_ite (m k : ℤ) :
    (∫ p in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (p : ℂ) * ((m - k : ℤ) : ℂ)) / (2 * Real.pi : ℂ)) =
      if m = k then 1 else 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    norm_cast; exact mul_ne_zero two_ne_zero Real.pi_ne_zero
  split_ifs with hmk
  · subst hmk
    simp only [sub_self, Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add]
    rw [Complex.real_smul, ← two_mul]; push_cast; field_simp
  · let c : ℂ := Complex.I * ((m - k : ℤ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk))
    let F : ℝ → ℂ := fun p ↦ Complex.exp (c * (p : ℂ)) / (c * (2 * Real.pi : ℂ))
    have hd : ∀ p ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (p : ℂ) * ((m - k : ℤ) : ℂ)) /
          (2 * Real.pi : ℂ)) p := fun p _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c p := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := p)).const_mul c
      refine (hlin.cexp.div_const (c * (2 * Real.pi : ℂ))).congr_deriv ?_
      rw [show Complex.I * (p : ℂ) * ((m - k : ℤ) : ℂ) = c * (p : ℂ) by dsimp [c]; ring]
      field_simp [hc, hpi]
    have hcont : Continuous (fun p : ℝ ↦
        Complex.exp (Complex.I * (p : ℂ) * ((m - k : ℤ) : ℂ)) / (2 * Real.pi : ℂ)) :=
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have hexp_eq : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * (-Real.pi : ℂ)) := by
      have h1 : c * (Real.pi : ℂ) = (((((m - k : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      have h2 : c * (-Real.pi : ℂ) = ((((-((m - k : ℤ) : ℝ) * Real.pi : ℝ) : ℂ)) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, neg_mul, Real.cos_neg,
        Real.sin_neg, Real.sin_int_mul_pi]
      simp
    simp only [F, Complex.ofReal_neg, hexp_eq, sub_self]

/-- Lattice Weyl symbol `H_eff(n, p) = b(n + 1/2) e^{ip} + b(n - 1/2) e^{-ip}` (`main.tex:357`). -/
noncomputable def latticeWeylSymbol (b : ℝ → ℝ) (n p : ℝ) : ℂ :=
  (b (n + 1 / 2) : ℂ) * Complex.exp (Complex.I * (p : ℂ)) +
    (b (n - 1 / 2) : ℂ) * Complex.exp (-Complex.I * (p : ℂ))

theorem latticeWeylSymbol_def :
    latticeWeylSymbol = fun (b : ℝ → ℝ) (n p : ℝ) ↦
      (b (n + 1 / 2) : ℂ) * Complex.exp (Complex.I * (p : ℂ)) +
        (b (n - 1 / 2) : ℂ) * Complex.exp (-Complex.I * (p : ℂ)) := by
  funext b n p; rw [latticeWeylSymbol]

@[simp] theorem latticeWeylSymbol_apply (b : ℝ → ℝ) (n p : ℝ) :
    latticeWeylSymbol b n p =
      (b (n + 1 / 2) : ℂ) * Complex.exp (Complex.I * (p : ℂ)) +
        (b (n - 1 / 2) : ℂ) * Complex.exp (-Complex.I * (p : ℂ)) := by
  rw [latticeWeylSymbol]

/-- Exact trigonometric decomposition:
`H_eff(n, p) = (b(n + 1/2) + b(n - 1/2)) cos p + i (b(n + 1/2) - b(n - 1/2)) sin p`. -/
theorem latticeWeylSymbol_eq_trig (b : ℝ → ℝ) (n p : ℝ) :
    latticeWeylSymbol b n p =
      ((b (n + 1 / 2) + b (n - 1 / 2) : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((b (n + 1 / 2) - b (n - 1 / 2) : ℝ) : ℂ) * (Real.sin p : ℂ) := by
  rw [latticeWeylSymbol_apply,
    show Complex.I * (p : ℂ) = ((p : ℝ) : ℂ) * Complex.I by ring,
    show -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Exact Fourier matrix-element recovery of `tightBindingMatrix b m k` from `latticeWeylSymbol`
evaluated at `m + 1/2` (see `README.md#formalization-notes` for why midpoint `(m + k) / 2` fails at
`(1, 0)`). -/
theorem tightBindingMatrix_eq_fourier_latticeWeylSymbol {d : ℕ} (b : ℕ → ℝ) (B : ℝ → ℝ)
    (hB : ∀ n : ℕ, B n = b n) (m k : Fin d) :
    tightBindingMatrix b m k =
      ∫ p in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          latticeWeylSymbol B ((m : ℝ) + 1 / 2) p / (2 * Real.pi : ℂ) := by
  have heq : ∀ p : ℝ,
      Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          latticeWeylSymbol B ((m : ℝ) + 1 / 2) p / (2 * Real.pi : ℂ) =
        (B ((m : ℕ) + 1 : ℕ) : ℂ) *
            (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) + 1 - (k : ℤ)) : ℂ)) /
              (2 * Real.pi : ℂ)) +
          (B (m : ℕ) : ℂ) *
            (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - 1 - (k : ℤ)) : ℂ)) /
              (2 * Real.pi : ℂ)) := fun p ↦ by
    rw [latticeWeylSymbol_apply,
      show (m : ℝ) + 1 / 2 + 1 / 2 = ((m : ℕ) + 1 : ℕ) by push_cast; ring,
      show (m : ℝ) + 1 / 2 - 1 / 2 = ((m : ℕ) : ℝ) by ring,
      mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ (B _ : ℂ), mul_comm _ (B _ : ℂ),
      mul_assoc (B _ : ℂ), mul_assoc (B _ : ℂ), ← Complex.exp_add, ← Complex.exp_add, add_div]
    have ha1 : Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ) + Complex.I * (p : ℂ) =
        Complex.I * (p : ℂ) * (((m : ℤ) + 1 - (k : ℤ)) : ℂ) := by push_cast; ring
    have ha2 : Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ) + -Complex.I * (p : ℂ) =
        Complex.I * (p : ℂ) * (((m : ℤ) - 1 - (k : ℤ)) : ℂ) := by push_cast; ring
    rw [ha1, ha2, mul_div_assoc, mul_div_assoc]
  have hc1 : Continuous (fun p : ℝ ↦ (B ((m : ℕ) + 1 : ℕ) : ℂ) *
      (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) + 1 - (k : ℤ)) : ℂ)) /
        (2 * Real.pi : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
  have hc2 : Continuous (fun p : ℝ ↦ (B (m : ℕ) : ℂ) *
      (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - 1 - (k : ℤ)) : ℂ)) /
        (2 * Real.pi : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
  simp_rw [heq]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hf1 := fourier_int_eq_ite ((m : ℤ) + 1) (k : ℤ)
  have hf2 := fourier_int_eq_ite ((m : ℤ) - 1) (k : ℤ)
  have h1 : (((m : ℤ) + 1 - (k : ℤ)) : ℂ) = (((((m : ℤ) + 1) - (k : ℤ) : ℤ)) : ℂ) := by
    push_cast; ring
  have h2 : (((m : ℤ) - 1 - (k : ℤ)) : ℂ) = (((((m : ℤ) - 1) - (k : ℤ) : ℤ)) : ℂ) := by
    push_cast; ring
  rw [h1, hf1, h2, hf2, hB ((m : ℕ) + 1), hB m, tightBindingMatrix_apply]
  split_ifs with ha hb hc hd <;> simp_all <;> omega

/-- Symmetric cosine Fourier recovery of `tightBindingMatrix b m k` using midpoint
`(m + k) / 2 + 1 / 2` and `2 b cos p`. -/
theorem tightBindingMatrix_eq_fourier_symmetricCos {d : ℕ} (b : ℕ → ℝ) (B : ℝ → ℝ)
    (hB : ∀ n : ℕ, B n = b n) (m k : Fin d) :
    tightBindingMatrix b m k =
      ∫ p in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          (2 * (B (((m : ℝ) + (k : ℝ)) / 2 + 1 / 2) : ℂ) * (Real.cos p : ℂ)) /
            (2 * Real.pi : ℂ) := by
  have hcos : ∀ p : ℝ, 2 * (Real.cos p : ℂ) =
      Complex.exp (Complex.I * (p : ℂ)) + Complex.exp (-Complex.I * (p : ℂ)) := fun p ↦ by
    rw [show Complex.I * (p : ℂ) = ((p : ℝ) : ℂ) * Complex.I by ring,
      show -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  let c : ℂ := (B (((m : ℝ) + (k : ℝ)) / 2 + 1 / 2) : ℂ)
  have heq : ∀ p : ℝ,
      Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          (2 * c * (Real.cos p : ℂ)) / (2 * Real.pi : ℂ) =
        c * (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) + 1 - (k : ℤ)) : ℂ)) /
            (2 * Real.pi : ℂ)) +
          c * (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - 1 - (k : ℤ)) : ℂ)) /
            (2 * Real.pi : ℂ)) := fun p ↦ by
    rw [show 2 * c * (Real.cos p : ℂ) = c * (2 * (Real.cos p : ℂ)) by ring, hcos p, mul_add,
      mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ c, mul_assoc c, mul_assoc c,
      ← Complex.exp_add, ← Complex.exp_add, add_div]
    have ha1 : Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ) + Complex.I * (p : ℂ) =
        Complex.I * (p : ℂ) * (((m : ℤ) + 1 - (k : ℤ)) : ℂ) := by push_cast; ring
    have ha2 : Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ) + -Complex.I * (p : ℂ) =
        Complex.I * (p : ℂ) * (((m : ℤ) - 1 - (k : ℤ)) : ℂ) := by push_cast; ring
    rw [ha1, ha2, mul_div_assoc, mul_div_assoc]
  have hc1 : Continuous (fun p : ℝ ↦ c *
      (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) + 1 - (k : ℤ)) : ℂ)) /
        (2 * Real.pi : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
  have hc2 : Continuous (fun p : ℝ ↦ c *
      (Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - 1 - (k : ℤ)) : ℂ)) /
        (2 * Real.pi : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
  change _ = ∫ p in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
        (2 * c * (Real.cos p : ℂ)) / (2 * Real.pi : ℂ)
  simp_rw [heq]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hf1 := fourier_int_eq_ite ((m : ℤ) + 1) (k : ℤ)
  have hf2 := fourier_int_eq_ite ((m : ℤ) - 1) (k : ℤ)
  have h1 : (((m : ℤ) + 1 - (k : ℤ)) : ℂ) = (((((m : ℤ) + 1) - (k : ℤ) : ℤ)) : ℂ) := by
    push_cast; ring
  have h2 : (((m : ℤ) - 1 - (k : ℤ)) : ℂ) = (((((m : ℤ) - 1) - (k : ℤ) : ℤ)) : ℂ) := by
    push_cast; ring
  have hite1 : (if (m : ℤ) + 1 = (k : ℤ) then (1 : ℂ) else 0) =
      if (m : ℕ) + 1 = (k : ℕ) then 1 else 0 := by
    split_ifs <;> first | rfl | omega
  have hite2 : (if (m : ℤ) - 1 = (k : ℤ) then (1 : ℂ) else 0) =
      if (k : ℕ) + 1 = (m : ℕ) then 1 else 0 := by
    split_ifs <;> first | rfl | omega
  rw [h1, hf1, h2, hf2, hite1, hite2, tightBindingMatrix_apply]
  by_cases ha : (m : ℕ) + 1 = (k : ℕ)
  · have hne : ¬((k : ℕ) + 1 = (m : ℕ)) := by omega
    have hmid : ((m : ℝ) + (k : ℝ)) / 2 + 1 / 2 = ((k : ℕ) : ℝ) := by
      have : (k : ℝ) = (m : ℝ) + 1 := by exact_mod_cast ha.symm
      linarith
    simp only [ha, hne, ↓reduceIte, mul_one, mul_zero, add_zero]
    dsimp [c]; rw [hmid, hB k]
  · by_cases hb : (k : ℕ) + 1 = (m : ℕ)
    · have hmid : ((m : ℝ) + (k : ℝ)) / 2 + 1 / 2 = ((m : ℕ) : ℝ) := by
        have : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hb.symm
        linarith
      simp only [ha, hb, ↓reduceIte, mul_zero, mul_one, zero_add]
      dsimp [c]; rw [hmid, hB m]
    · simp [ha, hb]

/-- Step-parameterized lattice Weyl symbol `b(n + h) e^{ip} + b(n - h) e^{-ip}` (`h = 1/2` gives
`latticeWeylSymbol`). -/
noncomputable def latticeWeylSymbolStep (b : ℝ → ℝ) (h n p : ℝ) : ℂ :=
  (b (n + h) : ℂ) * Complex.exp (Complex.I * (p : ℂ)) +
    (b (n - h) : ℂ) * Complex.exp (-Complex.I * (p : ℂ))

theorem latticeWeylSymbolStep_def :
    latticeWeylSymbolStep = fun (b : ℝ → ℝ) (h n p : ℝ) ↦
      (b (n + h) : ℂ) * Complex.exp (Complex.I * (p : ℂ)) +
        (b (n - h) : ℂ) * Complex.exp (-Complex.I * (p : ℂ)) := by
  funext b h n p; rw [latticeWeylSymbolStep]

@[simp] theorem latticeWeylSymbolStep_apply (b : ℝ → ℝ) (h n p : ℝ) :
    latticeWeylSymbolStep b h n p =
      (b (n + h) : ℂ) * Complex.exp (Complex.I * (p : ℂ)) +
        (b (n - h) : ℂ) * Complex.exp (-Complex.I * (p : ℂ)) := by
  rw [latticeWeylSymbolStep]

theorem latticeWeylSymbolStep_half (b : ℝ → ℝ) (n p : ℝ) :
    latticeWeylSymbolStep b (1 / 2) n p = latticeWeylSymbol b n p := by
  rw [latticeWeylSymbolStep_apply, latticeWeylSymbol_apply]

theorem latticeWeylSymbolStep_eq_trig (b : ℝ → ℝ) (h n p : ℝ) :
    latticeWeylSymbolStep b h n p =
      ((b (n + h) + b (n - h) : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((b (n + h) - b (n - h) : ℝ) : ℂ) * (Real.sin p : ℂ) := by
  rw [latticeWeylSymbolStep_apply,
    show Complex.I * (p : ℂ) = ((p : ℝ) : ℂ) * Complex.I by ring,
    show -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma deriv_add_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (n s : ℝ) :
    HasDerivAt (fun u ↦ f (n + u)) (deriv f (n + s)) s :=
  (((hf.differentiable one_ne_zero (n + s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_add n)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma deriv_sub_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (n s : ℝ) :
    HasDerivAt (fun u ↦ f (n - u)) (-deriv f (n - s)) s :=
  (((hf.differentiable one_ne_zero (n - s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_sub n)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Exact `O(h³)` gradient expansion of the lattice Weyl symbol as `h → 0` (`main.tex:365-372`,
evaluated at `h = 1/2` as `2 b(n) cos p + i b'(n) sin p + (1/4) b''(n) cos p`). -/
theorem latticeWeylSymbolStep_asymptotics {b : ℝ → ℝ} (hb : ContDiff ℝ 3 b) (n p : ℝ) :
    (fun h : ℝ ↦ latticeWeylSymbolStep b h n p -
      (((2 * b n : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((2 * h * deriv b n : ℝ) : ℂ) * (Real.sin p : ℂ) +
        ((h ^ 2 * iteratedDeriv 2 b n : ℝ) : ℂ) * (Real.cos p : ℂ))) =O[nhds (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 3) := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hdb : ContDiff ℝ 2 (deriv b) := (contDiff_succ_iff_deriv.mp hb).2.2
  have hdb1 : ContDiff ℝ 1 (deriv b) := hdb.of_le (by norm_num)
  have h2eq : iteratedDeriv 2 b = deriv (deriv b) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hddb : ContDiff ℝ 1 (iteratedDeriv 2 b) := by
    have h : ContDiff ℝ 1 (deriv (deriv b)) := (contDiff_succ_iff_deriv.mp hdb).2.2
    rwa [h2eq]
  let cPlus : ℝ → ℝ := fun h ↦ b (n + h) + b (n - h) - (2 * b n + h ^ 2 * iteratedDeriv 2 b n)
  let cPlus' : ℝ → ℝ := fun s ↦
    deriv b (n + s) - deriv b (n - s) - 2 * s * iteratedDeriv 2 b n
  let cPlus'' : ℝ → ℝ := fun s ↦
    iteratedDeriv 2 b (n + s) + iteratedDeriv 2 b (n - s) - 2 * iteratedDeriv 2 b n
  let cMinus : ℝ → ℝ := fun h ↦ b (n + h) - b (n - h) - 2 * h * deriv b n
  let cMinus' : ℝ → ℝ := fun s ↦ deriv b (n + s) + deriv b (n - s) - 2 * deriv b n
  let cMinus'' : ℝ → ℝ := fun s ↦ iteratedDeriv 2 b (n + s) - iteratedDeriv 2 b (n - s)
  have hcP : cPlus =O[nhds (0 : ℝ)] (fun h : ℝ ↦ h ^ 3) := by
    refine isBigO_cube_of_hasDerivAt (f := cPlus) (f' := cPlus') (f'' := cPlus'')
      ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp [cPlus]; simp; ring
    · intro s
      have h1 := (deriv_add_shift hb1 n s).add (deriv_sub_shift hb1 n s)
      have h2 := ((hasDerivAt_pow 2 s).mul_const (iteratedDeriv 2 b n)).const_add (2 * b n)
      exact (h1.sub h2).congr_deriv (by simp [cPlus']; ring)
    · dsimp [cPlus']; simp
    · intro s
      have h1 := (deriv_add_shift hdb1 n s).sub (deriv_sub_shift hdb1 n s)
      have h2 := ((hasDerivAt_id s).const_mul 2).mul_const (iteratedDeriv 2 b n)
      refine (h1.sub h2).congr_deriv ?_
      dsimp [cPlus'']; rw [h2eq]; ring
    · dsimp [cPlus'']; simp; ring
    · exact (((hddb.differentiable one_ne_zero (n + 0)).comp 0
        ((hasDerivAt_id 0).const_add n).differentiableAt).add
        ((hddb.differentiable one_ne_zero (n - 0)).comp 0
          ((hasDerivAt_id 0).const_sub n).differentiableAt)).sub_const _
  have hcM : cMinus =O[nhds (0 : ℝ)] (fun h : ℝ ↦ h ^ 3) := by
    refine isBigO_cube_of_hasDerivAt (f := cMinus) (f' := cMinus') (f'' := cMinus'')
      ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp [cMinus]; simp
    · intro s
      have h1 := (deriv_add_shift hb1 n s).sub (deriv_sub_shift hb1 n s)
      have h2 := ((hasDerivAt_id s).const_mul 2).mul_const (deriv b n)
      exact (h1.sub h2).congr_deriv (by simp [cMinus'])
    · dsimp [cMinus']; simp only [add_zero, sub_zero]; ring
    · intro s
      have h1 := (deriv_add_shift hdb1 n s).add (deriv_sub_shift hdb1 n s)
      refine (h1.sub_const _).congr_deriv ?_
      dsimp [cMinus'']; rw [h2eq]; ring
    · dsimp [cMinus'']; simp
    · exact ((hddb.differentiable one_ne_zero (n + 0)).comp 0
        ((hasDerivAt_id 0).const_add n).differentiableAt).sub
        ((hddb.differentiable one_ne_zero (n - 0)).comp 0
          ((hasDerivAt_id 0).const_sub n).differentiableAt)
  have heq : (fun h : ℝ ↦ latticeWeylSymbolStep b h n p -
      (((2 * b n : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((2 * h * deriv b n : ℝ) : ℂ) * (Real.sin p : ℂ) +
        ((h ^ 2 * iteratedDeriv 2 b n : ℝ) : ℂ) * (Real.cos p : ℂ))) =
      fun h : ℝ ↦ ((cPlus h : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((cMinus h : ℝ) : ℂ) * (Real.sin p : ℂ) := by
    ext h; rw [latticeWeylSymbolStep_eq_trig]; dsimp [cPlus, cMinus]; push_cast; ring
  rw [heq]
  have h1 : (fun h : ℝ ↦ ((cPlus h : ℝ) : ℂ) * (Real.cos p : ℂ)) =O[nhds (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 3) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hcP
    refine Asymptotics.isBigO_iff.mpr ⟨max C 0 * |Real.cos p|, hC.mono fun h hh ↦ ?_⟩
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (le_refl _) (norm_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _))).trans_eq
      (by simp [Real.norm_eq_abs]; ring)
  have h2 : (fun h : ℝ ↦ Complex.I * ((cMinus h : ℝ) : ℂ) * (Real.sin p : ℂ)) =O[nhds (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 3) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hcM
    refine Asymptotics.isBigO_iff.mpr ⟨max C 0 * |Real.sin p|, hC.mono fun h hh ↦ ?_⟩
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    exact (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (le_refl _) (norm_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _))).trans_eq
      (by simp [Real.norm_eq_abs]; ring)
  exact h1.add h2

/-- Quantitative `h = 1/2` gradient-expansion remainder bound (`main.tex:365-372`): when
`‖iteratedDeriv 3 b x‖ ≤ M` on `[n - 1/2, n + 1/2]`, the remainder after
`2 b(n) cos p + i b'(n) sin p + (1/4) b''(n) cos p` has norm at most `M / 2`. -/
theorem latticeWeylSymbol_gradient_bound {b : ℝ → ℝ} (hb : ContDiff ℝ 3 b) {n M : ℝ}
    (hM : 0 ≤ M) (hb3 : ∀ x ∈ Set.Icc (n - 1 / 2) (n + 1 / 2), ‖iteratedDeriv 3 b x‖ ≤ M)
    (p : ℝ) :
    ‖latticeWeylSymbol b n p -
      (((2 * b n : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((deriv b n : ℝ) : ℂ) * (Real.sin p : ℂ) +
        (((1 / 4 : ℝ) * iteratedDeriv 2 b n : ℝ) : ℂ) * (Real.cos p : ℂ))‖ ≤ M / 2 := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hdb : ContDiff ℝ 2 (deriv b) := (contDiff_succ_iff_deriv.mp hb).2.2
  have hdb1 : ContDiff ℝ 1 (deriv b) := hdb.of_le (by norm_num)
  have h2eq : iteratedDeriv 2 b = deriv (deriv b) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hddb : ContDiff ℝ 1 (iteratedDeriv 2 b) := by
    have h : ContDiff ℝ 1 (deriv (deriv b)) := (contDiff_succ_iff_deriv.mp hdb).2.2
    rwa [h2eq]
  have hddb_eq (x : ℝ) : deriv (iteratedDeriv 2 b) x = iteratedDeriv 3 b x := by
    rw [← iteratedDeriv_succ (f := b) (n := 2)]
  let cPlus : ℝ → ℝ := fun h ↦ b (n + h) + b (n - h) - (2 * b n + h ^ 2 * iteratedDeriv 2 b n)
  let cPlus' : ℝ → ℝ := fun s ↦
    deriv b (n + s) - deriv b (n - s) - 2 * s * iteratedDeriv 2 b n
  let cPlus'' : ℝ → ℝ := fun s ↦
    iteratedDeriv 2 b (n + s) + iteratedDeriv 2 b (n - s) - 2 * iteratedDeriv 2 b n
  let cMinus : ℝ → ℝ := fun h ↦ b (n + h) - b (n - h) - 2 * h * deriv b n
  let cMinus' : ℝ → ℝ := fun s ↦ deriv b (n + s) + deriv b (n - s) - 2 * deriv b n
  let cMinus'' : ℝ → ℝ := fun s ↦ iteratedDeriv 2 b (n + s) - iteratedDeriv 2 b (n - s)
  have hcP'' : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ‖cPlus'' s‖ ≤ M := fun s hs ↦ by
    have hm := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cPlus'') (f' := fun u ↦ iteratedDeriv 3 b (n + u) - iteratedDeriv 3 b (n - u))
      (C := 2 * M)
      (fun u _ ↦ (((deriv_add_shift hddb n u).add (deriv_sub_shift hddb n u)).sub_const _
        ).hasDerivWithinAt.congr_deriv (by simp [hddb_eq]; ring))
      (fun u hu ↦ by
        have hu1 : n + u ∈ Set.Icc (n - 1 / 2) (n + 1 / 2) :=
          ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
        have hu2 : n - u ∈ Set.Icc (n - 1 / 2) (n + 1 / 2) :=
          ⟨by linarith [hu.2, hs.2], by linarith [hu.1]⟩
        exact (norm_sub_le _ _).trans (by linarith [hb3 _ hu1, hb3 _ hu2]))
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    rw [show cPlus'' 0 = 0 by simp [cPlus'']; ring] at hm
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hm
    rw [Real.norm_eq_abs]
    exact hm.trans (by nlinarith [hs.2, hM])
  have hcP' : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ‖cPlus' s‖ ≤ M / 2 := fun s hs ↦ by
    have hm := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cPlus') (f' := cPlus'') (C := M)
      (fun u _ ↦ (((deriv_add_shift hdb1 n u).sub (deriv_sub_shift hdb1 n u)).sub
        (((hasDerivAt_id u).const_mul 2).mul_const (iteratedDeriv 2 b n))
        ).hasDerivWithinAt.congr_deriv (by dsimp [cPlus'']; rw [h2eq]; ring))
      (fun u (hu : u ∈ Set.Icc (0 : ℝ) s) ↦ hcP'' u ⟨hu.1, hu.2.trans hs.2⟩)
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    rw [show cPlus' 0 = 0 by simp [cPlus']] at hm
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hm
    rw [Real.norm_eq_abs]
    exact hm.trans (by nlinarith [hs.2, hM])
  have hcP_half : |cPlus (1 / 2)| ≤ M / 4 := by
    have hm := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cPlus) (f' := cPlus') (C := M / 2)
      (fun u _ ↦ (((deriv_add_shift hb1 n u).add (deriv_sub_shift hb1 n u)).sub
        (((hasDerivAt_pow 2 u).mul_const (iteratedDeriv 2 b n)).const_add (2 * b n))
        ).hasDerivWithinAt.congr_deriv (by simp [cPlus']; ring))
      hcP' (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    rw [show cPlus 0 = 0 by simp [cPlus]; ring] at hm
    simp only [Real.norm_eq_abs, sub_zero] at hm
    norm_num at hm; linarith
  have hcM'' : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ‖cMinus'' s‖ ≤ M := fun s hs ↦ by
    have hm := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cMinus'') (f' := fun u ↦ iteratedDeriv 3 b (n + u) + iteratedDeriv 3 b (n - u))
      (C := 2 * M)
      (fun u _ ↦ ((deriv_add_shift hddb n u).sub (deriv_sub_shift hddb n u)
        ).hasDerivWithinAt.congr_deriv (by simp [hddb_eq]))
      (fun u hu ↦ by
        have hu1 : n + u ∈ Set.Icc (n - 1 / 2) (n + 1 / 2) :=
          ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
        have hu2 : n - u ∈ Set.Icc (n - 1 / 2) (n + 1 / 2) :=
          ⟨by linarith [hu.2, hs.2], by linarith [hu.1]⟩
        exact (norm_add_le _ _).trans (by linarith [hb3 _ hu1, hb3 _ hu2]))
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    rw [show cMinus'' 0 = 0 by simp [cMinus'']] at hm
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hm
    rw [Real.norm_eq_abs]
    exact hm.trans (by nlinarith [hs.2, hM])
  have hcM' : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ‖cMinus' s‖ ≤ M / 2 := fun s hs ↦ by
    have hm := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cMinus') (f' := cMinus'') (C := M)
      (fun u _ ↦ (((deriv_add_shift hdb1 n u).add (deriv_sub_shift hdb1 n u)).sub_const _
        ).hasDerivWithinAt.congr_deriv (by dsimp [cMinus'']; rw [h2eq]; ring))
      (fun u (hu : u ∈ Set.Icc (0 : ℝ) s) ↦ hcM'' u ⟨hu.1, hu.2.trans hs.2⟩)
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    rw [show cMinus' 0 = 0 by simp [cMinus']; ring] at hm
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hm
    rw [Real.norm_eq_abs]
    exact hm.trans (by nlinarith [hs.2, hM])
  have hcM_half : |cMinus (1 / 2)| ≤ M / 4 := by
    have hm := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cMinus) (f' := cMinus') (C := M / 2)
      (fun u _ ↦ (((deriv_add_shift hb1 n u).sub (deriv_sub_shift hb1 n u)).sub
        (((hasDerivAt_id u).const_mul 2).mul_const (deriv b n))).hasDerivWithinAt.congr_deriv
          (by simp [cMinus']))
      hcM' (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    rw [show cMinus 0 = 0 by simp [cMinus]] at hm
    simp only [Real.norm_eq_abs, sub_zero] at hm
    norm_num at hm; linarith
  have heq : latticeWeylSymbol b n p -
      (((2 * b n : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((deriv b n : ℝ) : ℂ) * (Real.sin p : ℂ) +
        (((1 / 4 : ℝ) * iteratedDeriv 2 b n : ℝ) : ℂ) * (Real.cos p : ℂ)) =
      ((cPlus (1 / 2) : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((cMinus (1 / 2) : ℝ) : ℂ) * (Real.sin p : ℂ) := by
    rw [latticeWeylSymbol_eq_trig]; dsimp [cPlus, cMinus]; push_cast; ring
  rw [heq]
  calc ‖((cPlus (1 / 2) : ℝ) : ℂ) * (Real.cos p : ℂ) +
        Complex.I * ((cMinus (1 / 2) : ℝ) : ℂ) * (Real.sin p : ℂ)‖
      ≤ ‖((cPlus (1 / 2) : ℝ) : ℂ) * (Real.cos p : ℂ)‖ +
          ‖Complex.I * ((cMinus (1 / 2) : ℝ) : ℂ) * (Real.sin p : ℂ)‖ := norm_add_le _ _
    _ = |cPlus (1 / 2)| * |Real.cos p| + |cMinus (1 / 2)| * |Real.sin p| := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (M / 4) * 1 + (M / 4) * 1 :=
        add_le_add (mul_le_mul hcP_half (Real.abs_cos_le_one p) (abs_nonneg _) (by positivity))
          (mul_le_mul hcM_half (Real.abs_sin_le_one p) (abs_nonneg _) (by positivity))
    _ = M / 2 := by ring

/-- Single-branch closed-time path-integral action `S[n, p] = ∫₀ᵀ (p n' - H(n, p)) dt`
(`main.tex:388-398`). -/
noncomputable def singleBranchAction (H : ℝ → ℝ → ℝ) (n p : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (p t * deriv n t - H (n t) (p t))

theorem singleBranchAction_def :
    singleBranchAction = fun H n p T ↦ ∫ t in (0 : ℝ)..T, (p t * deriv n t - H (n t) (p t)) := by
  funext H n p T; rw [singleBranchAction]

@[simp] theorem singleBranchAction_apply (H : ℝ → ℝ → ℝ) (n p : ℝ → ℝ) (T : ℝ) :
    singleBranchAction H n p T = ∫ t in (0 : ℝ)..T, (p t * deriv n t - H (n t) (p t)) := by
  rw [singleBranchAction]

/-- Keldysh action `S_K[n_c, n_q, p_c, p_q]` obtained by expanding `S[n_+, p_+] - S[n_-, p_-]`
into classical `(n_c, p_c)` and quantum `(n_q, p_q)` coordinates (`main.tex:399-413`,
`1190-1204`). -/
noncomputable def keldyshAction (H : ℝ → ℝ → ℝ) (n_c n_q p_c p_q : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (p_q t * deriv n_c t + p_c t * deriv n_q t -
      H (n_c t + n_q t / 2) (p_c t + p_q t / 2) +
      H (n_c t - n_q t / 2) (p_c t - p_q t / 2))

theorem keldyshAction_def :
    keldyshAction = fun H n_c n_q p_c p_q T ↦
      ∫ t in (0 : ℝ)..T,
        (p_q t * deriv n_c t + p_c t * deriv n_q t -
          H (n_c t + n_q t / 2) (p_c t + p_q t / 2) +
          H (n_c t - n_q t / 2) (p_c t - p_q t / 2)) := by
  funext H n_c n_q p_c p_q T; rw [keldyshAction]

@[simp] theorem keldyshAction_apply (H : ℝ → ℝ → ℝ) (n_c n_q p_c p_q : ℝ → ℝ) (T : ℝ) :
    keldyshAction H n_c n_q p_c p_q T =
      ∫ t in (0 : ℝ)..T,
        (p_q t * deriv n_c t + p_c t * deriv n_q t -
          H (n_c t + n_q t / 2) (p_c t + p_q t / 2) +
          H (n_c t - n_q t / 2) (p_c t - p_q t / 2)) := by
  rw [keldyshAction]

/-- Exact equality `S[n_+, p_+] - S[n_-, p_-] = S_K[n_c, n_q, p_c, p_q]` under Keldysh rotation.
-/
theorem singleBranchAction_sub_eq_keldyshAction {H : ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) {nPlus nMinus pPlus pMinus : ℝ → ℝ}
    (hnPlus : ContDiff ℝ 1 nPlus) (hnMinus : ContDiff ℝ 1 nMinus)
    (hpPlus : Continuous pPlus) (hpMinus : Continuous pMinus) (T : ℝ) :
    singleBranchAction H nPlus pPlus T - singleBranchAction H nMinus pMinus T =
      keldyshAction H (keldyshClassical nPlus nMinus) (keldyshQuantum nPlus nMinus)
        (keldyshClassical pPlus pMinus) (keldyshQuantum pPlus pMinus) T := by
  have hintPlus : IntervalIntegrable (fun t ↦ pPlus t * deriv nPlus t - H (nPlus t) (pPlus t))
      MeasureTheory.volume 0 T :=
    ((hpPlus.mul (hnPlus.continuous_deriv le_rfl)).sub
      (hH.comp (hnPlus.continuous.prodMk hpPlus))).intervalIntegrable 0 T
  have hintMinus : IntervalIntegrable (fun t ↦ pMinus t * deriv nMinus t - H (nMinus t) (pMinus t))
      MeasureTheory.volume 0 T :=
    ((hpMinus.mul (hnMinus.continuous_deriv le_rfl)).sub
      (hH.comp (hnMinus.continuous.prodMk hpMinus))).intervalIntegrable 0 T
  have hc_eq : keldyshClassical nPlus nMinus = fun t ↦ (nPlus t + nMinus t) / 2 := by
    ext t; simp [keldyshClassical_apply]
  have hq_eq : keldyshQuantum nPlus nMinus = fun t ↦ nPlus t - nMinus t := by
    ext t; simp [keldyshQuantum_apply]
  have hdc : ∀ t, deriv (keldyshClassical nPlus nMinus) t =
      (deriv nPlus t + deriv nMinus t) / 2 := fun t ↦ by
    rw [hc_eq]
    exact (((hnPlus.differentiable one_ne_zero t).hasDerivAt.add
      (hnMinus.differentiable one_ne_zero t).hasDerivAt).div_const 2).deriv
  have hdq : ∀ t, deriv (keldyshQuantum nPlus nMinus) t = deriv nPlus t - deriv nMinus t :=
    fun t ↦ by
      rw [hq_eq]
      exact ((hnPlus.differentiable one_ne_zero t).hasDerivAt.sub
        (hnMinus.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [singleBranchAction_apply, singleBranchAction_apply,
    ← intervalIntegral.integral_sub hintPlus hintMinus, keldyshAction_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hn1 : keldyshClassical nPlus nMinus t + keldyshQuantum nPlus nMinus t / 2 = nPlus t := by
    simp only [keldyshClassical_apply, keldyshQuantum_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.ofNat_apply]; ring
  have hp1 : keldyshClassical pPlus pMinus t + keldyshQuantum pPlus pMinus t / 2 = pPlus t := by
    simp only [keldyshClassical_apply, keldyshQuantum_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.ofNat_apply]; ring
  have hn2 : keldyshClassical nPlus nMinus t - keldyshQuantum nPlus nMinus t / 2 = nMinus t := by
    simp only [keldyshClassical_apply, keldyshQuantum_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.ofNat_apply]; ring
  have hp2 : keldyshClassical pPlus pMinus t - keldyshQuantum pPlus pMinus t / 2 = pMinus t := by
    simp only [keldyshClassical_apply, keldyshQuantum_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.ofNat_apply]; ring
  rw [hdc t, hdq t, hn1, hp1, hn2, hp2]
  simp only [keldyshClassical_apply, keldyshQuantum_apply, Pi.sub_apply, Pi.div_apply,
    Pi.add_apply, Pi.ofNat_apply]
  ring

/-- First variation of `keldyshAction` with respect to quantum fields `(n_q, p_q)` with boundary
conditions `n_q 0 = 0`, `n_q T = 0`, yielding the Hamiltonian Euler--Lagrange equations
`∫₀ᵀ [p_q (n_c' - ∂_p H) + n_q (-p_c' - ∂_n H)] dt` (`main.tex:422`, `1197-1211`). -/
theorem hasDerivAt_keldyshAction {H : ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 1 (Function.uncurry H)) {n_c p_c n_q p_q : ℝ → ℝ}
    (hnc : ContDiff ℝ 1 n_c) (hpc : ContDiff ℝ 1 p_c)
    (hnq : ContDiff ℝ 1 n_q) (hpq : ContDiff ℝ 1 p_q)
    {T : ℝ} (h0 : n_q 0 = 0) (hT : n_q T = 0) :
    HasDerivAt (fun ε : ℝ ↦
        keldyshAction H n_c (fun t ↦ ε * n_q t) p_c (fun t ↦ ε * p_q t) T)
      (∫ t in (0 : ℝ)..T,
        (p_q t * (deriv n_c t - deriv (fun p ↦ H (n_c t) p) (p_c t)) +
          n_q t * (-deriv p_c t - deriv (fun n ↦ H n (p_c t)) (n_c t)))) 0 := by
  let K : ℝ := ∫ t in (0 : ℝ)..T, (p_q t * deriv n_c t + p_c t * deriv n_q t)
  let Φ : ℝ → ℝ → ℝ := fun ε t ↦
    H (n_c t - ε * n_q t / 2) (p_c t - ε * p_q t / 2) -
      H (n_c t + ε * n_q t / 2) (p_c t + ε * p_q t / 2)
  have hint_kin : IntervalIntegrable (fun t ↦ p_q t * deriv n_c t + p_c t * deriv n_q t)
      MeasureTheory.volume 0 T :=
    ((hpq.continuous.mul (hnc.continuous_deriv le_rfl)).add
      (hpc.continuous.mul (hnq.continuous_deriv le_rfl))).intervalIntegrable 0 T
  have hΦ_contDiff : ContDiff ℝ 1 (Function.uncurry Φ) := by
    have hp1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
        (n_c q.2 - q.1 * n_q q.2 / 2, p_c q.2 - q.1 * p_q q.2 / 2)) :=
      ((hnc.comp contDiff_snd).sub
        ((contDiff_fst.mul (hnq.comp contDiff_snd)).div_const 2)).prodMk
        ((hpc.comp contDiff_snd).sub
          ((contDiff_fst.mul (hpq.comp contDiff_snd)).div_const 2))
    have hp2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
        (n_c q.2 + q.1 * n_q q.2 / 2, p_c q.2 + q.1 * p_q q.2 / 2)) :=
      ((hnc.comp contDiff_snd).add
        ((contDiff_fst.mul (hnq.comp contDiff_snd)).div_const 2)).prodMk
        ((hpc.comp contDiff_snd).add
          ((contDiff_fst.mul (hpq.comp contDiff_snd)).div_const 2))
    exact (hH.comp hp1).sub (hH.comp hp2)
  have hsplit : (fun ε : ℝ ↦
      keldyshAction H n_c (fun t ↦ ε * n_q t) p_c (fun t ↦ ε * p_q t) T) =
      fun ε : ℝ ↦ ε * K + ∫ t in (0 : ℝ)..T, Φ ε t := by
    ext ε
    have hintΦ : IntervalIntegrable (fun t ↦ Φ ε t) MeasureTheory.volume 0 T :=
      ((hΦ_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
        ).intervalIntegrable 0 T)
    have hderiv_mul : ∀ t : ℝ, deriv (fun s ↦ ε * n_q s) t = ε * deriv n_q t := fun t ↦
      ((hnq.differentiable one_ne_zero t).hasDerivAt.const_mul ε).deriv
    rw [keldyshAction_apply, show (fun t : ℝ ↦
        (ε * p_q t) * deriv n_c t + p_c t * deriv (fun s ↦ ε * n_q s) t -
          H (n_c t + ε * n_q t / 2) (p_c t + ε * p_q t / 2) +
          H (n_c t - ε * n_q t / 2) (p_c t - ε * p_q t / 2)) =
        fun t ↦ ε * (p_q t * deriv n_c t + p_c t * deriv n_q t) + Φ ε t by
      ext t; rw [hderiv_mul t]; dsimp [Φ]; ring]
    rw [intervalIntegral.integral_add (hint_kin.const_mul ε) hintΦ,
      intervalIntegral.integral_const_mul]
  have hkin_deriv : HasDerivAt (fun ε : ℝ ↦ ε * K) K 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const K
  have hK_ibp : K = ∫ t in (0 : ℝ)..T, (p_q t * deriv n_c t - n_q t * deriv p_c t) := by
    have h1 : IntervalIntegrable (fun t ↦ p_q t * deriv n_c t) MeasureTheory.volume 0 T :=
      (hpq.continuous.mul (hnc.continuous_deriv le_rfl)).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun t ↦ p_c t * deriv n_q t) MeasureTheory.volume 0 T :=
      (hpc.continuous.mul (hnq.continuous_deriv le_rfl)).intervalIntegrable 0 T
    have h3' : IntervalIntegrable (fun t ↦ deriv p_c t * n_q t) MeasureTheory.volume 0 T :=
      ((hpc.continuous_deriv le_rfl).mul hnq.continuous).intervalIntegrable 0 T
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := p_c) (u' := deriv p_c) (v := n_q) (v' := deriv n_q)
      (fun t _ ↦ (hpc.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ ↦ (hnq.differentiable one_ne_zero t).hasDerivAt)
      ((hpc.continuous_deriv le_rfl).intervalIntegrable 0 T)
      ((hnq.continuous_deriv le_rfl).intervalIntegrable 0 T)
    rw [h0, hT, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
    dsimp [K]
    rw [intervalIntegral.integral_add h1 h2, hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub h1 h3']
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hΦ_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := Φ) (x₀ := (0 : ℝ)) (a := 0) (b := T) Filter.univ_mem hΦ_contDiff.contDiffOn
  have hΦ_deriv := hΦ_fderiv.hasDerivAt
  have hΦ_pt (t : ℝ) : HasDerivAt (fun ε : ℝ ↦ Φ ε t)
      (-(p_q t * deriv (fun p ↦ H (n_c t) p) (p_c t) +
        n_q t * deriv (fun n ↦ H n (p_c t)) (n_c t))) 0 := by
    let L := fderiv ℝ (Function.uncurry H) (n_c t, p_c t)
    have hL : HasFDerivAt (Function.uncurry H) L (n_c t, p_c t) :=
      (hH.differentiable one_ne_zero (n_c t, p_c t)).hasFDerivAt
    have hγm1 : HasDerivAt (fun ε : ℝ ↦ n_c t - ε * n_q t / 2) (-n_q t / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (n_q t)).div_const 2 |>.const_sub (n_c t)).congr_deriv
        (by ring)
    have hγm2 : HasDerivAt (fun ε : ℝ ↦ p_c t - ε * p_q t / 2) (-p_q t / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (p_q t)).div_const 2 |>.const_sub (p_c t)).congr_deriv
        (by ring)
    have hγm : HasDerivAt (fun ε : ℝ ↦ (n_c t - ε * n_q t / 2, p_c t - ε * p_q t / 2))
        (-n_q t / 2, -p_q t / 2) 0 := by
      simpa using (hγm1.hasFDerivAt.prodMk hγm2.hasFDerivAt).hasDerivAt
    have hγp1 : HasDerivAt (fun ε : ℝ ↦ n_c t + ε * n_q t / 2) (n_q t / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (n_q t)).div_const 2 |>.const_add (n_c t)).congr_deriv
        (by ring)
    have hγp2 : HasDerivAt (fun ε : ℝ ↦ p_c t + ε * p_q t / 2) (p_q t / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (p_q t)).div_const 2 |>.const_add (p_c t)).congr_deriv
        (by ring)
    have hγp : HasDerivAt (fun ε : ℝ ↦ (n_c t + ε * n_q t / 2, p_c t + ε * p_q t / 2))
        (n_q t / 2, p_q t / 2) 0 := by
      simpa using (hγp1.hasFDerivAt.prodMk hγp2.hasFDerivAt).hasDerivAt
    have hLm : HasFDerivAt (Function.uncurry H) L
        (n_c t - 0 * n_q t / 2, p_c t - 0 * p_q t / 2) :=
      (by simp : (n_c t - 0 * n_q t / 2, p_c t - 0 * p_q t / 2) = (n_c t, p_c t)) ▸ hL
    have hLp : HasFDerivAt (Function.uncurry H) L
        (n_c t + 0 * n_q t / 2, p_c t + 0 * p_q t / 2) :=
      (by simp : (n_c t + 0 * n_q t / 2, p_c t + 0 * p_q t / 2) = (n_c t, p_c t)) ▸ hL
    have hm : HasDerivAt (fun ε : ℝ ↦ H (n_c t - ε * n_q t / 2) (p_c t - ε * p_q t / 2))
        (L (-n_q t / 2, -p_q t / 2)) 0 := by
      convert hLm.comp_hasDerivAt 0 hγm; rfl
    have hp : HasDerivAt (fun ε : ℝ ↦ H (n_c t + ε * n_q t / 2) (p_c t + ε * p_q t / 2))
        (L (n_q t / 2, p_q t / 2)) 0 := by
      convert hLp.comp_hasDerivAt 0 hγp; rfl
    have hn_par : L (1, 0) = deriv (fun n ↦ H n (p_c t)) (n_c t) := by
      have harg : HasDerivAt (fun n ↦ (n, p_c t)) (1, 0) (n_c t) := by
        simpa using ((hasDerivAt_id (n_c t)).hasFDerivAt.prodMk
          (hasDerivAt_const (n_c t) (p_c t)).hasFDerivAt).hasDerivAt
      have hg : HasDerivAt (fun n ↦ H n (p_c t)) (L (1, 0)) (n_c t) := by
        convert hL.comp_hasDerivAt (n_c t) harg; rfl
      exact hg.deriv.symm
    have hp_par : L (0, 1) = deriv (fun p ↦ H (n_c t) p) (p_c t) := by
      have harg : HasDerivAt (fun p ↦ (n_c t, p)) (0, 1) (p_c t) := by
        simpa using ((hasDerivAt_const (p_c t) (n_c t)).hasFDerivAt.prodMk
          (hasDerivAt_id (p_c t)).hasFDerivAt).hasDerivAt
      have hg : HasDerivAt (fun p ↦ H (n_c t) p) (L (0, 1)) (p_c t) := by
        convert hL.comp_hasDerivAt (p_c t) harg; rfl
      exact hg.deriv.symm
    refine (hm.sub hp).congr_deriv ?_
    have h1 : (-n_q t / 2, -p_q t / 2) = (-n_q t / 2) • ((1 : ℝ), (0 : ℝ)) +
        (-p_q t / 2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have h2 : (n_q t / 2, p_q t / 2) = (n_q t / 2) • ((1 : ℝ), (0 : ℝ)) +
        (p_q t / 2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [h1, h2, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hn_par, hp_par]
    simp only [smul_eq_mul]; ring
  have hΦ_fderiv_pt (t : ℝ) : fderiv ℝ (fun ε : ℝ ↦ Φ ε t) 0 =
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (-(p_q t * deriv (fun p ↦ H (n_c t) p) (p_c t) +
          n_q t * deriv (fun n ↦ H n (p_c t)) (n_c t))) :=
    (hΦ_pt t).hasFDerivAt.fderiv
  have hpar_cont : Continuous (fun t ↦ -(p_q t * deriv (fun p ↦ H (n_c t) p) (p_c t) +
      n_q t * deriv (fun n ↦ H n (p_c t)) (n_c t))) := by
    have hLcont : Continuous (fun t ↦ fderiv ℝ (Function.uncurry H) (n_c t, p_c t)) :=
      (hH.continuous_fderiv one_ne_zero).comp (hnc.continuous.prodMk hpc.continuous)
    have hn_eq : ∀ t, deriv (fun n ↦ H n (p_c t)) (n_c t) =
        fderiv ℝ (Function.uncurry H) (n_c t, p_c t) (1, 0) := fun t ↦ by
      have harg : HasDerivAt (fun n ↦ (n, p_c t)) (1, 0) (n_c t) := by
        simpa using ((hasDerivAt_id (n_c t)).hasFDerivAt.prodMk
          (hasDerivAt_const (n_c t) (p_c t)).hasFDerivAt).hasDerivAt
      have hg : HasDerivAt (fun n ↦ H n (p_c t))
          (fderiv ℝ (Function.uncurry H) (n_c t, p_c t) (1, 0)) (n_c t) := by
        convert (hH.differentiable one_ne_zero (n_c t, p_c t)).hasFDerivAt.comp_hasDerivAt
          (n_c t) harg; rfl
      exact hg.deriv
    have hp_eq : ∀ t, deriv (fun p ↦ H (n_c t) p) (p_c t) =
        fderiv ℝ (Function.uncurry H) (n_c t, p_c t) (0, 1) := fun t ↦ by
      have harg : HasDerivAt (fun p ↦ (n_c t, p)) (0, 1) (p_c t) := by
        simpa using ((hasDerivAt_const (p_c t) (n_c t)).hasFDerivAt.prodMk
          (hasDerivAt_id (p_c t)).hasFDerivAt).hasDerivAt
      have hg : HasDerivAt (fun p ↦ H (n_c t) p)
          (fderiv ℝ (Function.uncurry H) (n_c t, p_c t) (0, 1)) (p_c t) := by
        convert (hH.differentiable one_ne_zero (n_c t, p_c t)).hasFDerivAt.comp_hasDerivAt
          (p_c t) harg; rfl
      exact hg.deriv
    simp_rw [hn_eq, hp_eq]
    exact ((hpq.continuous.mul (hLcont.clm_apply continuous_const)).add
      (hnq.continuous.mul (hLcont.clm_apply continuous_const))).neg
  have hΦ_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun ε : ℝ ↦ Φ ε t) 0)
      MeasureTheory.volume 0 T := by
    simp_rw [hΦ_fderiv_pt]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      hpar_cont).intervalIntegrable 0 T
  have hΦ_eval : (∫ t in (0 : ℝ)..T, fderiv ℝ (fun ε : ℝ ↦ Φ ε t) 0) 1 =
      ∫ t in (0 : ℝ)..T, -(p_q t * deriv (fun p ↦ H (n_c t) p) (p_c t) +
        n_q t * deriv (fun n ↦ H n (p_c t)) (n_c t)) := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ t in (0 : ℝ)..T, fderiv ℝ (fun ε : ℝ ↦ Φ ε t) 0) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hΦ_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [hΦ_fderiv_pt t]
  have hΦ_int' : IntervalIntegrable (fun t ↦ -(p_q t * deriv (fun p ↦ H (n_c t) p) (p_c t) +
      n_q t * deriv (fun n ↦ H n (p_c t)) (n_c t))) MeasureTheory.volume 0 T :=
    hpar_cont.intervalIntegrable 0 T
  have hkin_int' : IntervalIntegrable (fun t ↦ p_q t * deriv n_c t - n_q t * deriv p_c t)
      MeasureTheory.volume 0 T :=
    ((hpq.continuous.mul (hnc.continuous_deriv le_rfl)).sub
      (hnq.continuous.mul (hpc.continuous_deriv le_rfl))).intervalIntegrable 0 T
  rw [hsplit]
  refine (hkin_deriv.add hΦ_deriv).congr_deriv ?_
  rw [hK_ibp, hΦ_eval, ← intervalIntegral.integral_add hkin_int' hΦ_int']
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

end Papers.arxiv_2602_02106
end
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30276.VariationalDynamics
public import Papers.arxiv_2606_30276.InterferingPropagator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear Spin Hamiltonians, Exact SCS-TDVP, and IMF Propagator

Formalizes the linear-Hamiltonian exactness results in Sections 2.2 and 3 (lines 177, 196,
204, 208–209, 214, and 258) of *Action on the Sphere: An Interfering Mean-Field Propagator for
the Bose-Hubbard Dimer* (`arXiv:2606.30276v2`, `RESUMBIT.tex`):

* Linear spin Hamiltonian `linearSpinHam N a b c = a J_x + b J_y + c J_z`, Hermiticity,
  vanishing-interaction Bose–Hubbard correspondence
  (`boseHubbardHam_kappa_zero_eq_linearSpinHam`, line 196 noting the v2 fix $\phi$ and $z$
  in place of $\phi$ and $\zeta$), Jordan–Schwinger Fock correspondence
  (`fockSpinEquiv_conj_linearSpinHam`), and $j$-independence of the mean-field Hamiltonian
  (`sphereCoherentExp_linearSpinHam_div_eq`, lines 196, 214).
* Single-particle unitary flow `singleParticleFlow` on $\mathbb{C}^2$, exact condensed-state
  Schrödinger evolution (`exp_linearSpinHam_fockSpinEquiv_condensedState`), and exact
  coherent-state evolution in stereographic (`exp_linearSpinHam_coherentState`) and global
  pole-safe spherical coordinates (`exp_linearSpinHam_sphereCoherentState`).
* Exactness of the SCS-TDVP / Dirac–Frenkel equations (`linearSpin_solves_diracFrenkel`,
  `linearSpin_solves_tdvp`, `linearSpin_solves_sphere_tdvp`, line 177) and exactness of the
  interfering mean-field propagator for any linear spin Hamiltonian
  (`unitary_propagator_coherent_integral`, lines 208–209 `\label{U_CS_int}`;
  `imfPropagator_linearSpinHam_eq`, lines 204, 258, alongside collapse and revival).

All results hold under standard Lean axioms.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2606_30276

/-! ### 1. Linear Spin Hamiltonian and Mean-Field Correspondence -/

/-- General linear spin Hamiltonian $\hat{H} = a \hat{J}_x + b \hat{J}_y + c \hat{J}_z$ on
`SpinSpace N`. -/
def linearSpinHam (N : ℕ) (a b c : ℝ) : SpinSpace N →L[ℂ] SpinSpace N :=
  (a : ℂ) • Jx N + (b : ℂ) • Jy N + (c : ℂ) • Jz N

theorem linearSpinHam_def (N : ℕ) (a b c : ℝ) :
    linearSpinHam N a b c = (a : ℂ) • Jx N + (b : ℂ) • Jy N + (c : ℂ) • Jz N := by
  unfold linearSpinHam; rfl

@[simp] theorem linearSpinHam_apply (N : ℕ) (a b c : ℝ) (ψ : SpinSpace N) :
    linearSpinHam N a b c ψ = (a : ℂ) • Jx N ψ + (b : ℂ) • Jy N ψ + (c : ℂ) • Jz N ψ := by
  rw [linearSpinHam_def]; simp

@[simp] theorem linearSpinHam_adjoint (N : ℕ) (a b c : ℝ) :
    (linearSpinHam N a b c).adjoint = linearSpinHam N a b c := by
  rw [linearSpinHam_def, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_add,
    star_smul, star_smul, star_smul]
  simp only [ContinuousLinearMap.star_eq_adjoint, Jx_adjoint, Jy_adjoint, Jz_adjoint,
    Complex.star_def, Complex.conj_ofReal]

/-- The non-interacting ($\kappa = 0$) Bose–Hubbard dimer Hamiltonian equals the linear spin
Hamiltonian `linearSpinHam N (2 * ν) 0 (2 * ε)` (`RESUMBIT.tex`, Section 2.2, line 196, where
v2 corrects $\phi$ and $z$ in place of $\phi$ and $\zeta$). -/
theorem boseHubbardHam_kappa_zero_eq_linearSpinHam (N : ℕ) (ε ν : ℝ) :
    boseHubbardHam N ε ν 0 = linearSpinHam N (2 * ν) 0 (2 * ε) := by
  rw [boseHubbardHam_def, linearSpinHam_def]
  simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  abel

/-- Jordan–Schwinger Fock-space conjugation of the linear spin Hamiltonian. -/
theorem fockSpinEquiv_conj_linearSpinHam (N : ℕ) (a b c : ℝ) :
    (fockSpinEquiv N).toLinearIsometry.toContinuousLinearMap ∘L
      ((a : ℂ) • ((1 / 2 : ℂ) • (hopOp₁₂ N + hopOp₂₁ N)) +
        (b : ℂ) • ((1 / (2 * Complex.I)) • (hopOp₁₂ N - hopOp₂₁ N)) +
        (c : ℂ) • ((1 / 2 : ℂ) • (modeNumOp₁ N - modeNumOp₂ N))) ∘L
      (fockSpinEquiv N).symm.toLinearIsometry.toContinuousLinearMap =
      linearSpinHam N a b c := by
  rw [linearSpinHam_def, ← fockSpinEquiv_conj_Jx N, ← fockSpinEquiv_conj_Jy N,
    ← fockSpinEquiv_conj_Jz N]
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul]

/-- Independence of $j$: for any $N \ge 1$ and $z \in [-1, 1]$, the coherent-state expectation
$\langle z, \phi | \hat{H} | z, \phi \rangle / j$ equals the classical/mean-field Hamiltonian
(`RESUMBIT.tex`, lines 196, 214). -/
theorem sphereCoherentExp_linearSpinHam_div_eq {N : ℕ} (hN : 1 ≤ N) (a b c : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (linearSpinHam N a b c) z φ / (spinVal N : ℂ) =
      ((a * Real.sqrt (1 - z ^ 2) * Real.cos φ +
        b * Real.sqrt (1 - z ^ 2) * Real.sin φ + c * z : ℝ) : ℂ) := by
  have hj : (spinVal N : ℂ) ≠ 0 := by
    rw [spinVal_apply]; push_cast
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  rw [linearSpinHam_def, sphereCoherentExp_add, sphereCoherentExp_add, sphereCoherentExp_smul,
    sphereCoherentExp_smul, sphereCoherentExp_smul, sphereCoherentExp_Jx N hz φ,
    sphereCoherentExp_Jy N hz φ, sphereCoherentExp_Jz N hz φ]
  push_cast; field_simp [hj]

/-! ### 2. Exact Condensed-State and Coherent-State Evolution -/

/-- Single-particle ($N = 1$, $j = 1/2$) unitary time evolution $e^{-\mathrm{i} t \hat{H}_1} v_0$
generated by `linearSpinHam 1 a b c` on $\mathbb{C}^2$. -/
def singleParticleFlow (a b c : ℝ) (t : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam 1 a b c)) v₀

theorem singleParticleFlow_def (a b c t : ℝ) :
    singleParticleFlow a b c t =
      fun v₀ ↦ NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam 1 a b c)) v₀ := by
  unfold singleParticleFlow; rfl

@[simp] theorem singleParticleFlow_apply (a b c t : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) :
    singleParticleFlow a b c t v₀ =
      NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam 1 a b c)) v₀ := by
  rw [singleParticleFlow_def]

theorem singleParticleFlow_zero (a b c : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) :
    singleParticleFlow a b c 0 v₀ = v₀ := by
  simp [one_apply_eq_self]

/-- Time derivative of `singleParticleFlow a b c · v₀`. -/
theorem hasDerivAt_singleParticleFlow (a b c : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ singleParticleFlow a b c s v₀)
      (((-Complex.I) • linearSpinHam 1 a b c) (singleParticleFlow a b c t v₀)) t := by
  let B : SpinSpace 1 →L[ℂ] SpinSpace 1 := (-Complex.I) • linearSpinHam 1 a b c
  have hsmul : ∀ s : ℝ, -((Complex.I * (s : ℂ)) • linearSpinHam 1 a b c) = (s : ℂ) • B :=
    fun s ↦ by simp only [B, smul_smul, ← neg_smul]; congr 1; ring
  have hfun : (fun s : ℝ ↦ singleParticleFlow a b c s v₀) =
      fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B) v₀ :=
    funext fun s ↦ by rw [singleParticleFlow_apply, hsmul]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B))
      (B * NormedSpace.exp ((t : ℂ) • B)) t := by
    have h1 := ((hasDerivAt_exp_smul_const' B
      (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using h1
  have happ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B) v₀)
      ((B * NormedSpace.exp ((t : ℂ) • B)) v₀) t :=
    ((ContinuousLinearMap.apply ℂ (SpinSpace 1) v₀).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t hexp
  rw [hfun]
  refine happ.congr_deriv ?_
  rw [mul_apply_eq_comp, singleParticleFlow_apply, hsmul]

/-- Unitarity of the single-particle flow: `‖singleParticleFlow a b c t v₀‖ = ‖v₀‖`. -/
theorem norm_singleParticleFlow (a b c t : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) :
    ‖singleParticleFlow a b c t v₀‖ = ‖v₀‖ := by
  let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ singleParticleFlow a b c s v₀
  have hsq : ∀ s : ℝ, HasDerivAt (fun u ↦ ‖v u‖ ^ 2) 0 s := fun s ↦ by
    have hv := hasDerivAt_singleParticleFlow a b c v₀ s
    have hℂ : ⟪v s, ((-Complex.I) • linearSpinHam 1 a b c) (v s)⟫_ℂ +
        ⟪((-Complex.I) • linearSpinHam 1 a b c) (v s), v s⟫_ℂ = 0 := by
      simp only [smul_apply, inner_smul_right, inner_smul_left]
      rw [← ContinuousLinearMap.adjoint_inner_right, linearSpinHam_adjoint]
      simp only [map_neg, Complex.conj_I, neg_neg]
      ring
    have hre : ⟪v s, ((-Complex.I) • linearSpinHam 1 a b c) (v s)⟫_ℝ = 0 := by
      have hre_C : (⟪v s, ((-Complex.I) • linearSpinHam 1 a b c) (v s)⟫_ℂ).re = 0 := by
        have hsum := congrArg Complex.re hℂ
        rw [Complex.add_re, Complex.zero_re, ← inner_conj_symm _ (v s), Complex.conj_re] at hsum
        linarith
      simp only [PiLp.inner_apply, Complex.inner, Complex.re_sum] at hre_C ⊢
      exact hre_C
    have hns := hv.norm_sq
    rw [hre, mul_zero] at hns
    exact hns
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hsq s).differentiableAt)
    (fun s ↦ (hsq s).deriv) t 0
  rw [show v 0 = v₀ from singleParticleFlow_zero a b c v₀] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

private lemma hasDerivAt_singleParticleFlow_coords (a b c : ℝ)
    (v₀ : EuclideanSpace ℂ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ singleParticleFlow a b c s v₀ 0)
        ((((-Complex.I) • linearSpinHam 1 a b c) (singleParticleFlow a b c t v₀)) 0) t ∧
      HasDerivAt (fun s ↦ singleParticleFlow a b c s v₀ 1)
        ((((-Complex.I) • linearSpinHam 1 a b c) (singleParticleFlow a b c t v₀)) 1) t := by
  have hv := hasDerivAt_singleParticleFlow a b c v₀ t
  refine ⟨?_, ?_⟩
  · have h : HasDerivAt (fun s ↦ ⟪modeOne, singleParticleFlow a b c s v₀⟫_ℂ)
        ⟪modeOne, ((-Complex.I) • linearSpinHam 1 a b c)
          (singleParticleFlow a b c t v₀)⟫_ℂ t :=
      ((innerSL ℂ modeOne).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hv
    simpa only [inner_modeOne_left] using h
  · have h : HasDerivAt (fun s ↦ ⟪modeTwo, singleParticleFlow a b c s v₀⟫_ℂ)
        ⟪modeTwo, ((-Complex.I) • linearSpinHam 1 a b c)
          (singleParticleFlow a b c t v₀)⟫_ℂ t :=
      ((innerSL ℂ modeTwo).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hv
    simpa only [inner_modeTwo_left] using h

private lemma singleParticleFlow_norm_sq {a b c : ℝ} {v₀ : EuclideanSpace ℂ (Fin 2)}
    (hv₀ : ‖v₀‖ = 1) (t : ℝ) :
    ‖singleParticleFlow a b c t v₀ 0‖ ^ 2 + ‖singleParticleFlow a b c t v₀ 1‖ ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_singleParticleFlow a b c t v₀)
  rw [hv₀, one_pow, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h
  exact h

private lemma Jz_apply_coord (N : ℕ) (w : SpinSpace N) (k : Fin (N + 1)) :
    Jz N w k = (spinM N k : ℂ) * w k := by
  rw [← inner_spinBasis_left, ← ContinuousLinearMap.adjoint_inner_left, Jz_adjoint,
    Jz_spinBasis, inner_smul_left, inner_spinBasis_left, Complex.conj_ofReal]

private lemma Jplus_apply_coord (N : ℕ) (w : SpinSpace N) (k : Fin (N + 1)) :
    Jplus N w k =
      if h : k.val < N then
        ((Real.sqrt (((k.val + 1) * (N - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * w ⟨k.val + 1, by omega⟩
      else 0 := by
  rw [← inner_spinBasis_left, ← ContinuousLinearMap.adjoint_inner_left, Jplus_adjoint,
    Jminus_spinBasis]
  split_ifs with hk
  · rw [inner_smul_left, inner_spinBasis_left, Complex.conj_ofReal]
  · rw [inner_zero_left]

private lemma Jminus_apply_coord (N : ℕ) (w : SpinSpace N) (k : Fin (N + 1)) :
    Jminus N w k =
      if h : 0 < k.val then
        ((Real.sqrt ((k.val * (N + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * w ⟨k.val - 1, by omega⟩
      else 0 := by
  rw [← inner_spinBasis_left, ← ContinuousLinearMap.adjoint_inner_left, Jminus_adjoint,
    Jplus_spinBasis]
  split_ifs with hk
  · rw [inner_smul_left, inner_spinBasis_left, Complex.conj_ofReal]
  · rw [inner_zero_left]

private lemma linearSpinHam_one_apply (a b c : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    linearSpinHam 1 a b c u 0 =
        ((c : ℂ) / 2) * u 0 + (((a : ℂ) - Complex.I * (b : ℂ)) / 2) * u 1 ∧
      linearSpinHam 1 a b c u 1 =
        (((a : ℂ) + Complex.I * (b : ℂ)) / 2) * u 0 - ((c : ℂ) / 2) * u 1 := by
  have hJp0 : Jplus 1 u 0 = u 1 := by simp [Jplus_apply_coord]
  have hJp1 : Jplus 1 u 1 = 0 := by simp [Jplus_apply_coord]
  have hJm0 : Jminus 1 u 0 = 0 := by simp [Jminus_apply_coord]
  have hJm1 : Jminus 1 u 1 = u 0 := by simp [Jminus_apply_coord]
  have hJz0 : Jz 1 u 0 = (1 / 2 : ℂ) * u 0 := by rw [Jz_apply_coord]; simp [spinM_apply]
  have hJz1 : Jz 1 u 1 = (-1 / 2 : ℂ) * u 1 := by
    rw [Jz_apply_coord]; simp [spinM_apply]; norm_num
  simp only [linearSpinHam_apply, Jx_eq, Jy_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_apply, add_apply, sub_apply, smul_eq_mul, hJp0, hJp1, hJm0, hJm1, hJz0, hJz1]
  constructor <;> (field_simp [Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma sqrt_succ_sub_choose (N m : ℕ) (hm : m < N) :
    Real.sqrt (((m + 1) * (N - m) : ℕ) : ℝ) * Real.sqrt (N.choose (m + 1) : ℝ) =
      ((N - m : ℕ) : ℝ) * Real.sqrt (N.choose m : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hm)
  have h2 := Nat.choose_mul_factorial_mul_factorial (hm : m + 1 ≤ N)
  have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac2 : (N - m).factorial = (N - m) * (N - (m + 1)).factorial := by
    rw [show N - m = (N - (m + 1)) + 1 by omega, Nat.factorial_succ]
  have hpos : 0 < m.factorial * (N - (m + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hnat : ((m + 1) * (N - m)) * N.choose (m + 1) = (N - m) ^ 2 * N.choose m := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ((m + 1) * (N - m)) * N.choose (m + 1) * (m.factorial * (N - (m + 1)).factorial)
        = (N - m) * (N.choose (m + 1) * (m + 1).factorial * (N - (m + 1)).factorial) := by
          rw [hfac1]; ring
      _ = (N - m) * (N.choose m * m.factorial * (N - m).factorial) := by rw [h2, ← h1]
      _ = (N - m) ^ 2 * N.choose m * (m.factorial * (N - (m + 1)).factorial) := by
          rw [hfac2]; ring
  have hcast : (((m + 1) * (N - m) : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) =
      ((N - m : ℕ) : ℝ) ^ 2 * (N.choose m : ℝ) := by exact_mod_cast hnat
  rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma sqrt_pred_choose (N m : ℕ) (hm0 : 0 < m) (hmN : m ≤ N) :
    Real.sqrt ((m * (N + 1 - m) : ℕ) : ℝ) * Real.sqrt (N.choose (m - 1) : ℝ) =
      (m : ℝ) * Real.sqrt (N.choose m : ℝ) := by
  have hm' : m - 1 < N := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hmN
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hm')
  have hfac1 : m.factorial = m * (m - 1).factorial := by
    rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ, show m - 1 + 1 = m by omega]
  have hfac2 : (N - (m - 1)).factorial = (N + 1 - m) * (N - m).factorial := by
    rw [show N - (m - 1) = (N - m) + 1 by omega, show N + 1 - m = (N - m) + 1 by omega,
      Nat.factorial_succ]
  have hpos : 0 < (m - 1).factorial * (N - m).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hnat : (m * (N + 1 - m)) * N.choose (m - 1) = m ^ 2 * N.choose m := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (m * (N + 1 - m)) * N.choose (m - 1) * ((m - 1).factorial * (N - m).factorial)
        = m * (N.choose (m - 1) * (m - 1).factorial * (N - (m - 1)).factorial) := by
          rw [hfac2]; ring
      _ = m * (N.choose m * m.factorial * (N - m).factorial) := by rw [h2, ← h1]
      _ = m ^ 2 * N.choose m * ((m - 1).factorial * (N - m).factorial) := by
          rw [hfac1]; ring
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have hcast : ((m * (N + 1 - m) : ℕ) : ℝ) * (N.choose (m - 1) : ℝ) =
      (m : ℝ) ^ 2 * (N.choose m : ℝ) := by exact_mod_cast hnat
  rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Exact Schrödinger ODE along `singleParticleFlow`: `ψ(t) = fockSpinEquiv N |v₀(t), v₁(t)⟩`
solves `i ∂_t ψ = H ψ` for `H = linearSpinHam N a b c`. -/
theorem hasDerivAt_fockSpinEquiv_condensedState_singleParticleFlow
    (N : ℕ) (a b c : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ fockSpinEquiv N (condensedState N
        (singleParticleFlow a b c s v₀ 0) (singleParticleFlow a b c s v₀ 1)))
      (((-Complex.I) • linearSpinHam N a b c)
        (fockSpinEquiv N (condensedState N
          (singleParticleFlow a b c t v₀ 0) (singleParticleFlow a b c t v₀ 1)))) t := by
  let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ singleParticleFlow a b c s v₀
  obtain ⟨hv0, hv1⟩ := hasDerivAt_singleParticleFlow_coords a b c v₀ t
  have hcoord : ∀ k : Fin (N + 1),
      HasDerivAt (fun s ↦ fockSpinEquiv N (condensedState N (v s 0) (v s 1)) k)
        ((((-Complex.I) • linearSpinHam N a b c)
          (fockSpinEquiv N (condensedState N (v t 0) (v t 1)))) k) t := by
    intro k
    have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    have hd_pow := ((hv0.pow (N - k.val)).mul (hv1.pow k.val)).const_mul
      ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ)
    rw [show (fun s ↦ fockSpinEquiv N (condensedState N (v s 0) (v s 1)) k) =
        fun s ↦ ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          (v s 0 ^ (N - k.val) * v s 1 ^ k.val) from
      funext fun s ↦ by rw [fockSpinEquiv_condensedState, mul_assoc]]
    refine hd_pow.congr_deriv ?_
    obtain ⟨hL0, hL1⟩ := linearSpinHam_one_apply a b c (v t)
    set w := fockSpinEquiv N (condensedState N (v t 0) (v t 1))
    have hJz : Jz N w k = (((N - k.val : ℕ) : ℂ) / 2 - (k.val : ℂ) / 2) * w k := by
      rw [Jz_apply_coord, spinM_apply, Nat.cast_sub hk_le]; push_cast; ring_nf
    have hJp : Jplus N w k = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
        (((N - k.val : ℕ) : ℂ) * v t 0 ^ (N - k.val - 1) * v t 1 * v t 1 ^ k.val) := by
      rw [Jplus_apply_coord]
      by_cases hkN : k.val < N
      · simp only [hkN, ↓reduceDIte, w, fockSpinEquiv_condensedState]
        have hsqrt : ((Real.sqrt (((k.val + 1) * (N - k.val) : ℕ) : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N.choose (k.val + 1) : ℝ) : ℝ) : ℂ) =
            ((N - k.val : ℕ) : ℂ) * ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) := by
          exact_mod_cast sqrt_succ_sub_choose N k.val hkN
        rw [show N - (k.val + 1) = N - k.val - 1 by omega, pow_succ (v t 1) k.val]
        linear_combination (v t 0 ^ (N - k.val - 1) * v t 1 ^ k.val * v t 1) * hsqrt
      · simp [show k.val = N by omega]
    have hJm : Jminus N w k = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
        (v t 0 ^ (N - k.val) * ((k.val : ℂ) * v t 1 ^ (k.val - 1) * v t 0)) := by
      rw [Jminus_apply_coord]
      by_cases hk0 : 0 < k.val
      · simp only [hk0, ↓reduceDIte, w, fockSpinEquiv_condensedState]
        have hsqrt : ((Real.sqrt ((k.val * (N + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N.choose (k.val - 1) : ℝ) : ℝ) : ℂ) =
            (k.val : ℂ) * ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) := by
          exact_mod_cast sqrt_pred_choose N k.val hk0 hk_le
        rw [show N - (k.val - 1) = (N - k.val) + 1 by omega, pow_succ (v t 0) (N - k.val)]
        linear_combination (v t 0 ^ (N - k.val) * v t 0 * v t 1 ^ (k.val - 1)) * hsqrt
      · simp [show k.val = 0 by omega]
    have hpow0 : ((N - k.val : ℕ) : ℂ) * v t 0 ^ (N - k.val) =
        ((N - k.val : ℕ) : ℂ) * v t 0 ^ (N - k.val - 1) * v t 0 := by
      by_cases hkN : k.val < N
      · conv_lhs => rhs; rw [show N - k.val = (N - k.val - 1) + 1 by omega, pow_succ]
        ring
      · simp [show k.val = N by omega]
    have hpow1 : (k.val : ℂ) * v t 1 ^ k.val = (k.val : ℂ) * v t 1 ^ (k.val - 1) * v t 1 := by
      by_cases hk0 : 0 < k.val
      · conv_lhs => rhs; rw [show k.val = (k.val - 1) + 1 by omega, pow_succ]
        ring
      · simp [show k.val = 0 by omega]
    conv_rhs =>
      rw [smul_apply, PiLp.smul_apply, smul_eq_mul, linearSpinHam_apply, PiLp.add_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, Jx_eq, Jy_eq, smul_apply, smul_apply, add_apply, sub_apply,
        PiLp.smul_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
        smul_eq_mul, hJp, hJm, hJz]
    simp only [w, fockSpinEquiv_condensedState, smul_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ = -Complex.I * ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          ((((N - k.val : ℕ) : ℂ) * v t 0 ^ (N - k.val - 1) * v t 0) * ((c : ℂ) / 2) *
              v t 1 ^ k.val +
            ((N - k.val : ℕ) : ℂ) * v t 0 ^ (N - k.val - 1) * v t 1 * v t 1 ^ k.val *
              (((a : ℂ) - Complex.I * (b : ℂ)) / 2) +
            v t 0 ^ (N - k.val) * ((k.val : ℂ) * v t 1 ^ (k.val - 1) * v t 0) *
              (((a : ℂ) + Complex.I * (b : ℂ)) / 2) -
            v t 0 ^ (N - k.val) * (((k.val : ℂ) * v t 1 ^ (k.val - 1) * v t 1) *
              ((c : ℂ) / 2))) := by
          dsimp only [v, Pi.pow_apply]; rw [hL0, hL1]; ring
      _ = _ := by
          rw [← hpow0, ← hpow1]; field_simp [Complex.I_ne_zero]
          ring_nf; simp only [Complex.I_sq]; ring
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin (N + 1),
        fockSpinEquiv N (condensedState N (v s 0) (v s 1)) k • spinBasis N k)
      (∑ k : Fin (N + 1),
        (((-Complex.I) • linearSpinHam N a b c)
          (fockSpinEquiv N (condensedState N (v t 0) (v t 1)))) k • spinBasis N k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hcoord k).smul_const (spinBasis N k)
  have hrepr : ∀ x : SpinSpace N, ∑ k : Fin (N + 1), x k • spinBasis N k = x := fun x ↦ by
    simpa only [spinBasis_repr] using (spinBasis N).sum_repr x
  simpa only [hrepr] using hsum

/-- Exact condensed-state time evolution under a linear spin Hamiltonian:
$e^{-\mathrm{i} t \hat{H}} |v_0\rangle^{\otimes N} = |v(t)\rangle^{\otimes N}$. -/
theorem exp_linearSpinHam_fockSpinEquiv_condensedState
    (N : ℕ) (a b c t : ℝ) (v₀ : EuclideanSpace ℂ (Fin 2)) :
    NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam N a b c))
        (fockSpinEquiv N (condensedState N (v₀ 0) (v₀ 1))) =
      fockSpinEquiv N (condensedState N
        (singleParticleFlow a b c t v₀ 0) (singleParticleFlow a b c t v₀ 1)) := by
  let H : SpinSpace N →L[ℂ] SpinSpace N := linearSpinHam N a b c
  let ψ : ℝ → SpinSpace N := fun s ↦ fockSpinEquiv N (condensedState N
    (singleParticleFlow a b c s v₀ 0) (singleParticleFlow a b c s v₀ 1))
  let A : ℝ → (SpinSpace N →L[ℂ] SpinSpace N) := fun s ↦
    NormedSpace.exp (((s : ℂ) - (t : ℂ)) • (Complex.I • H))
  let F : ℝ → SpinSpace N := fun s ↦ A s (ψ s)
  have hA : ∀ s : ℝ, HasDerivAt A (A s * (Complex.I • H)) s := fun s ↦ by
    have h1 := ((hasDerivAt_exp_smul_const (Complex.I • H)
      ((s : ℂ) - (t : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.sub_const (t : ℂ))
    simpa [A, Function.comp_def, Complex.ofRealCLM_apply] using h1
  have hF : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have hA' : HasDerivAt (fun x ↦ (A x).restrictScalars ℝ)
        ((A s * (Complex.I • H)).restrictScalars ℝ) s :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ (SpinSpace N) (SpinSpace N)
        ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hA s)
    refine (hA'.clm_apply
      (hasDerivAt_fockSpinEquiv_condensedState_singleParticleFlow N a b c v₀ s)).congr_deriv ?_
    change (A s * (Complex.I • H)) (ψ s) + A s (((-Complex.I) • H) (ψ s)) = 0
    rw [mul_apply_eq_comp, ← map_add, smul_apply, smul_apply, neg_smul,
      add_neg_cancel, map_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hF s).differentiableAt)
    (fun s ↦ (hF s).deriv) t 0
  have hFt : F t = ψ t := by simp [F, A]
  have hF0 : F 0 = NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))
      (fockSpinEquiv N (condensedState N (v₀ 0) (v₀ 1))) := by
    simp only [F, A, ψ, singleParticleFlow_zero, Complex.ofReal_zero, zero_sub, smul_smul]
    congr 2; rw [← neg_smul]; congr 1; ring
  rw [hFt, hF0] at hconst
  exact hconst.symm

private lemma fockSpinEquiv_condensedState_eq_coherentState (N : ℕ) {ψ₁ ψ₂ : ℂ} (hψ₁ : ψ₁ ≠ 0) :
    fockSpinEquiv N (condensedState N ψ₁ ψ₂) =
      ((ψ₁ / (‖ψ₁‖ : ℂ)) ^ N *
        (((‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) ^ ((N : ℝ) / 2) : ℝ) : ℂ)) •
        coherentState N (ψ₂ / ψ₁) := by
  have hrepr : ∀ v : SpinSpace N, v = ∑ k : Fin (N + 1), v k • spinBasis N k := fun v ↦ by
    simpa only [spinBasis_repr] using ((spinBasis N).sum_repr v).symm
  have hnorm1 : 0 < ‖ψ₁‖ := norm_pos_iff.mpr hψ₁
  have hnorm1C : (‖ψ₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm1.ne'
  have h1pz : 1 + ‖ψ₂ / ψ₁‖ ^ 2 = (‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) / ‖ψ₁‖ ^ 2 := by
    rw [norm_div, div_pow]; field_simp [hnorm1.ne']
  have hrpow : (1 + ‖ψ₂ / ψ₁‖ ^ 2) ^ (-(N : ℝ) / 2) =
      (‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) ^ (-(N : ℝ) / 2) * ‖ψ₁‖ ^ N := by
    rw [h1pz, Real.div_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast ‖ψ₁‖ 2,
      ← Real.rpow_mul hnorm1.le,
      show ((2 : ℕ) : ℝ) * (-(N : ℝ) / 2) = -(N : ℝ) by push_cast; ring,
      Real.rpow_neg hnorm1.le, Real.rpow_natCast ‖ψ₁‖ N, div_inv_eq_mul]
  have hcancel : (‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) ^ ((N : ℝ) / 2) *
      (‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) ^ (-(N : ℝ) / 2) = 1 := by
    have hpos : 0 < ‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2 := by positivity
    rw [← Real.rpow_add hpos, show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [hrepr (fockSpinEquiv N _), coherentState_eq_sum, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fockSpinEquiv_condensedState, smul_smul]; congr 1
  have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hpowN : ψ₁ ^ N = ψ₁ ^ (N - k.val) * ψ₁ ^ k.val := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  have hcC : (((‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) ^ ((N : ℝ) / 2) *
      (‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) = 1 := by rw [hcancel]; simp
  rw [hrpow, div_pow ψ₂ ψ₁ k.val, div_pow ψ₁ (‖ψ₁‖ : ℂ) N]
  calc ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ψ₁ ^ (N - k.val) * ψ₂ ^ k.val
      = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * (ψ₁ ^ N * (ψ₂ ^ k.val / ψ₁ ^ k.val)) *
          1 := by rw [mul_one, hpowN]; field_simp [hψ₁]
    _ = _ := by rw [← hcC]; push_cast; field_simp [hnorm1C]

/-- Exact stereographic coherent-state evolution under `linearSpinHam N a b c`:
whenever `(v t) 0 ≠ 0`, $e^{-\mathrm{i} t \hat{H}} |\zeta_0\rangle =
(v_0(t) / |v_0(t)|)^N |v_1(t) / v_0(t)\rangle$. -/
theorem exp_linearSpinHam_coherentState (N : ℕ) (a b c t : ℝ) (ζ₀ : ℂ) :
    let v₀ : EuclideanSpace ℂ (Fin 2) :=
      (((1 + ‖ζ₀‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • (modeOne + ζ₀ • modeTwo)
    let v := singleParticleFlow a b c t v₀
    v 0 ≠ 0 →
      NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam N a b c))
          (coherentState N ζ₀) =
        ((v 0 / (‖v 0‖ : ℂ)) ^ N) • coherentState N (v 1 / v 0) := by
  intro v₀ v hv0
  have hr : 0 < 1 + ‖ζ₀‖ ^ 2 := by positivity
  have h0 : v₀ 0 = (((1 + ‖ζ₀‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    simp [v₀, modeOne_def, modeTwo_def, EuclideanSpace.basisFun_apply]
  have h1 : v₀ 1 = (((1 + ‖ζ₀‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ζ₀ := by
    simp [v₀, modeOne_def, modeTwo_def, EuclideanSpace.basisFun_apply]
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow,
      show ((1 + ‖ζ₀‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 + ((1 + ‖ζ₀‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 *
        ‖ζ₀‖ ^ 2 = ((1 + ‖ζ₀‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (1 + ‖ζ₀‖ ^ 2) by ring,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le,
      show -(1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      inv_mul_cancel₀ hr.ne', Real.sqrt_one]
  have hv₀_0 : v₀ 0 ≠ 0 := by
    rw [h0]; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  have hv₀_coh : fockSpinEquiv N (condensedState N (v₀ 0) (v₀ 1)) = coherentState N ζ₀ := by
    have hsq : ‖v₀ 0‖ ^ 2 + ‖v₀ 1‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hv₀_norm
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), one_pow] at h
      exact h
    rw [fockSpinEquiv_condensedState_eq_coherentState N hv₀_0, hsq, Real.one_rpow,
      Complex.ofReal_one, mul_one, h0, h1, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_self (h0 ▸ hv₀_0), one_pow, one_smul, mul_div_cancel_left₀ _ (h0 ▸ hv₀_0)]
  rw [← hv₀_coh, exp_linearSpinHam_fockSpinEquiv_condensedState,
    fockSpinEquiv_condensedState_eq_coherentState N hv0, singleParticleFlow_norm_sq hv₀_norm t,
    Real.one_rpow, Complex.ofReal_one, mul_one]

/-- Normalized initial $\mathbb{C}^2$ spinor corresponding to spherical coherent state
$|z_0, \phi_0\rangle$. -/
def linearSphereInit (z₀ φ₀ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt ((1 + z₀) / 2) : ℝ) : ℂ) • modeOne +
    (((Real.sqrt ((1 - z₀) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) • modeTwo

theorem linearSphereInit_def (z₀ φ₀ : ℝ) :
    linearSphereInit z₀ φ₀ = ((Real.sqrt ((1 + z₀) / 2) : ℝ) : ℂ) • modeOne +
      (((Real.sqrt ((1 - z₀) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) • modeTwo := by
  unfold linearSphereInit; rfl

@[simp] theorem linearSphereInit_apply (z₀ φ₀ : ℝ) :
    linearSphereInit z₀ φ₀ = ((Real.sqrt ((1 + z₀) / 2) : ℝ) : ℂ) • modeOne +
      (((Real.sqrt ((1 - z₀) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) • modeTwo :=
  linearSphereInit_def z₀ φ₀

private lemma linearSphereInit_coords (z₀ φ₀ : ℝ) :
    linearSphereInit z₀ φ₀ 0 = ((Real.sqrt ((1 + z₀) / 2) : ℝ) : ℂ) ∧
      linearSphereInit z₀ φ₀ 1 =
        ((Real.sqrt ((1 - z₀) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
  simp [modeOne_def, modeTwo_def, EuclideanSpace.basisFun_apply]

private lemma norm_linearSphereInit {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) (φ₀ : ℝ) :
    ‖linearSphereInit z₀ φ₀‖ = 1 := by
  obtain ⟨h0, h1⟩ := linearSphereInit_coords z₀ φ₀
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.sq_sqrt (by linarith [hz₀.1]), Real.sq_sqrt (by linarith [hz₀.2]),
    show (1 + z₀) / 2 + (1 - z₀) / 2 = 1 by ring, Real.sqrt_one]

/-- Exact polar trajectory $z(t; z_0, \phi_0)$ of a sphere coherent state under
`linearSpinHam 1 a b c`, globally defined for all $t, z_0, \phi_0 \in \mathbb{R}$. -/
def linearZ (a b c t z₀ φ₀ : ℝ) : ℝ :=
  ‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0‖ ^ 2 -
    ‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1‖ ^ 2

theorem linearZ_def (a b c : ℝ) :
    linearZ a b c = fun t z₀ φ₀ ↦
      ‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0‖ ^ 2 -
        ‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1‖ ^ 2 := by
  unfold linearZ; rfl

@[simp] theorem linearZ_apply (a b c t z₀ φ₀ : ℝ) :
    linearZ a b c t z₀ φ₀ =
      ‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0‖ ^ 2 -
        ‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1‖ ^ 2 := by
  rw [linearZ_def]

theorem linearZ_zero (a b c : ℝ) {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) (φ₀ : ℝ) :
    linearZ a b c 0 z₀ φ₀ = z₀ := by
  obtain ⟨h0, h1⟩ := linearSphereInit_coords z₀ φ₀
  rw [linearZ_apply, singleParticleFlow_zero, h0, h1, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.sq_sqrt (by linarith [hz₀.1]), Real.sq_sqrt (by linarith [hz₀.2])]
  ring

theorem linearZ_mem_Icc (a b c t : ℝ) {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) (φ₀ : ℝ) :
    linearZ a b c t z₀ φ₀ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm := singleParticleFlow_norm_sq (a := a) (b := b) (c := c)
    (norm_linearSphereInit hz₀ φ₀) t
  rw [linearZ_apply]
  constructor <;> nlinarith [sq_nonneg (‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0‖),
    sq_nonneg (‖singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1‖)]

/-- Exact azimuthal trajectory $\phi(t; z_0, \phi_0)$ of a sphere coherent state under
`linearSpinHam 1 a b c`. -/
def linearPhi (a b c t z₀ φ₀ : ℝ) : ℝ :=
  Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1) -
    Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0)

theorem linearPhi_def (a b c : ℝ) :
    linearPhi a b c = fun t z₀ φ₀ ↦
      Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1) -
        Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0) := by
  unfold linearPhi; rfl

@[simp] theorem linearPhi_apply (a b c t z₀ φ₀ : ℝ) :
    linearPhi a b c t z₀ φ₀ =
      Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 1) -
        Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0) := by
  rw [linearPhi_def]

/-- Exact phase-amplitude factor $c(t; z_0, \phi_0) = e^{\mathrm{i} N \arg(v_0(t))}$ of a sphere
coherent state under `linearSpinHam N a b c`. -/
def linearAmp (N : ℕ) (a b c t z₀ φ₀ : ℝ) : ℂ :=
  (Complex.exp (Complex.I *
    (Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0) : ℂ))) ^ N

theorem linearAmp_def (N : ℕ) (a b c : ℝ) :
    linearAmp N a b c = fun t z₀ φ₀ ↦
      (Complex.exp (Complex.I *
        (Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0) : ℂ))) ^ N := by
  unfold linearAmp; rfl

@[simp] theorem linearAmp_apply (N : ℕ) (a b c t z₀ φ₀ : ℝ) :
    linearAmp N a b c t z₀ φ₀ =
      (Complex.exp (Complex.I *
        (Complex.arg (singleParticleFlow a b c t (linearSphereInit z₀ φ₀) 0) : ℂ))) ^ N := by
  rw [linearAmp_def]

theorem linearAmp_zero (N : ℕ) (a b c z₀ φ₀ : ℝ) :
    linearAmp N a b c 0 z₀ φ₀ = 1 := by
  rw [linearAmp_apply, singleParticleFlow_zero, (linearSphereInit_coords z₀ φ₀).1,
    Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_pow]

/-- Global, pole-safe exact evolution of any sphere coherent state under `linearSpinHam N a b c`,
valid for all $t \in \mathbb{R}$, $z_0 \in [-1, 1]$, and $\phi_0 \in \mathbb{R}$ (including
$z_0 = \pm 1$ and pole crossings). -/
theorem exp_linearSpinHam_sphereCoherentState (N : ℕ) (a b c t : ℝ)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) (φ₀ : ℝ) :
    NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam N a b c))
        (sphereCoherentState N z₀ φ₀) =
      linearAmp N a b c t z₀ φ₀ •
        sphereCoherentState N (linearZ a b c t z₀ φ₀) (linearPhi a b c t z₀ φ₀) := by
  let v := singleParticleFlow a b c t (linearSphereInit z₀ φ₀)
  have hsum_sq := singleParticleFlow_norm_sq (a := a) (b := b) (c := c)
    (norm_linearSphereInit hz₀ φ₀) t
  have hz_mem := linearZ_mem_Icc a b c t hz₀ φ₀
  have hinit : fockSpinEquiv N
      (condensedState N (linearSphereInit z₀ φ₀ 0) (linearSphereInit z₀ φ₀ 1)) =
      sphereCoherentState N z₀ φ₀ := by
    rw [(linearSphereInit_coords z₀ φ₀).1, (linearSphereInit_coords z₀ φ₀).2]
    exact fockSpinEquiv_condensedState_eq_sphereCoherentState N hz₀ φ₀
  have hsqrt0 : Real.sqrt ((1 + linearZ a b c t z₀ φ₀) / 2) = ‖v 0‖ := by
    rw [linearZ_apply, show (1 + (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2)) / 2 = ‖v 0‖ ^ 2 by linarith [hsum_sq],
      Real.sqrt_sq (norm_nonneg _)]
  have hsqrt1 : Real.sqrt ((1 - linearZ a b c t z₀ φ₀) / 2) = ‖v 1‖ := by
    rw [linearZ_apply, show (1 - (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2)) / 2 = ‖v 1‖ ^ 2 by linarith [hsum_sq],
      Real.sqrt_sq (norm_nonneg _)]
  have hrepr : ∀ x : SpinSpace N, x = ∑ k : Fin (N + 1), x k • spinBasis N k := fun x ↦ by
    simpa only [spinBasis_repr] using ((spinBasis N).sum_repr x).symm
  have hfin : linearAmp N a b c t z₀ φ₀ •
      sphereCoherentState N (linearZ a b c t z₀ φ₀) (linearPhi a b c t z₀ φ₀) =
      fockSpinEquiv N (condensedState N (v 0) (v 1)) := by
    rw [← fockSpinEquiv_condensedState_eq_sphereCoherentState N hz_mem (linearPhi a b c t z₀ φ₀),
      hsqrt0, hsqrt1, hrepr (fockSpinEquiv N (condensedState N _ _)),
      hrepr (fockSpinEquiv N (condensedState N (v 0) (v 1))), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, fockSpinEquiv_condensedState, fockSpinEquiv_condensedState]; congr 1
    let e₀ : ℂ := Complex.exp (Complex.I * (Complex.arg (v 0) : ℂ))
    let e₁ : ℂ := Complex.exp (Complex.I * (Complex.arg (v 1) : ℂ))
    have he0 : (‖v 0‖ : ℂ) * e₀ = v 0 := by
      simpa only [e₀, mul_comm Complex.I _] using Complex.norm_mul_exp_arg_mul_I (v 0)
    have he1 : (‖v 1‖ : ℂ) * e₁ = v 1 := by
      simpa only [e₁, mul_comm Complex.I _] using Complex.norm_mul_exp_arg_mul_I (v 1)
    have hexp_sub : e₀ * Complex.exp (Complex.I * (linearPhi a b c t z₀ φ₀ : ℂ)) = e₁ := by
      simp only [e₀, e₁, linearPhi_apply, ← Complex.exp_add]; congr 1; push_cast; ring
    have he₀_pow : e₀ ^ N = e₀ ^ (N - k.val) * e₀ ^ k.val := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]
    calc linearAmp N a b c t z₀ φ₀ *
          (((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * (‖v 0‖ : ℂ) ^ (N - k.val) *
            ((‖v 1‖ : ℂ) * Complex.exp (Complex.I * (linearPhi a b c t z₀ φ₀ : ℂ))) ^ k.val)
        = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ((‖v 0‖ : ℂ) * e₀) ^ (N - k.val) *
            ((‖v 1‖ : ℂ) * (e₀ * Complex.exp (Complex.I * (linearPhi a b c t z₀ φ₀ : ℂ)))) ^
              k.val := by
          change e₀ ^ N * _ = _; rw [he₀_pow, mul_pow, mul_pow, mul_pow]; ring
      _ = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * v 0 ^ (N - k.val) * v 1 ^ k.val := by
          rw [he0, hexp_sub, he1]
  rw [← hinit, exp_linearSpinHam_fockSpinEquiv_condensedState, hfin]

theorem sphereCoherentState_linear_zero (N : ℕ) (a b c : ℝ)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) (φ₀ : ℝ) :
    sphereCoherentState N (linearZ a b c 0 z₀ φ₀) (linearPhi a b c 0 z₀ φ₀) =
      sphereCoherentState N z₀ φ₀ := by
  have h := exp_linearSpinHam_sphereCoherentState N a b c 0 hz₀ φ₀
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, neg_zero, NormedSpace.exp_zero,
    one_apply_eq_self, linearAmp_zero, one_smul] at h
  exact h.symm

/-! ### 3. SCS-TDVP and IMF Propagator Exactness -/

private lemma hasDerivAt_norm_of_ne_zero {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hg0 : g t ≠ 0) :
    HasDerivAt (fun s ↦ ‖g s‖) (⟪g t, g'⟫_ℝ / ‖g t‖) t := by
  have hsq : HasDerivAt (fun s ↦ Real.sqrt (‖g s‖ ^ 2))
      ((2 * ⟪g t, g'⟫_ℝ) / (2 * Real.sqrt (‖g t‖ ^ 2))) t :=
    hg.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0))
  rw [show (fun s ↦ Real.sqrt (‖g s‖ ^ 2)) = fun s ↦ ‖g s‖ from
      funext fun s ↦ Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsq
  exact hsq.congr_deriv (by field_simp [norm_ne_zero_iff.mpr hg0])

private lemma hasDerivAt_arg_of_mem_slitPlane {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hg_slit : g t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ Complex.arg (g s)) (g' / g t).im t := by
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg.clog_real hg_slit)

/-- Exact Dirac–Frenkel variational principle for `linearSpinHam N a b c` (`RESUMBIT.tex`,
line 177): for any normalized initial spinor `‖v₀‖ = 1` and time `t` with `(v t) 0 ≠ 0`, the
exact stereographic trajectory satisfies `IsDiracFrenkelAt N (linearSpinHam N a b c) c ζ t`. -/
theorem linearSpin_solves_diracFrenkel (N : ℕ) (a b c : ℝ)
    {v₀ : EuclideanSpace ℂ (Fin 2)} (hv₀ : ‖v₀‖ = 1) {t : ℝ}
    (hv0 : singleParticleFlow a b c t v₀ 0 ≠ 0) :
    let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ singleParticleFlow a b c s v₀
    let c_traj : ℝ → ℂ := fun s ↦ (v s 0 / (‖v s 0‖ : ℂ)) ^ N
    let ζ_traj : ℝ → ℂ := fun s ↦ v s 1 / v s 0
    IsDiracFrenkelAt N (linearSpinHam N a b c) c_traj ζ_traj t := by
  intro v c_traj ζ_traj
  let ψ : ℝ → SpinSpace N := fun s ↦ fockSpinEquiv N (condensedState N (v s 0) (v s 1))
  have hcont0 : Continuous (fun s ↦ v s 0) := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_singleParticleFlow_coords a b c v₀ s).1.continuousAt
  have hev_eq : (fun s ↦ c_traj s • coherentState N (ζ_traj s)) =ᶠ[𝓝 t] ψ :=
    (hcont0.continuousAt.eventually_ne hv0).mono fun s hs ↦ by
      dsimp only [c_traj, ζ_traj, ψ]
      rw [fockSpinEquiv_condensedState_eq_coherentState N hs, singleParticleFlow_norm_sq hv₀ s,
        Real.one_rpow, Complex.ofReal_one, mul_one]
  have hψ := hasDerivAt_fockSpinEquiv_condensedState_singleParticleFlow N a b c v₀ t
  have hderiv : deriv (fun s ↦ c_traj s • coherentState N (ζ_traj s)) t =
      ((-Complex.I) • linearSpinHam N a b c) (c_traj t • coherentState N (ζ_traj t)) := by
    rw [hev_eq.deriv_eq, hψ.deriv]
    exact congrArg ((-Complex.I) • linearSpinHam N a b c) hev_eq.eq_of_nhds.symm
  rw [isDiracFrenkelAt_iff]
  intro δψ _
  rw [hderiv, smul_apply, inner_smul_right, ← mul_assoc,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul]

private lemma differentiableAt_linearSpin_stereo_traj (N : ℕ) (a b c : ℝ)
    (v₀ : EuclideanSpace ℂ (Fin 2)) {t : ℝ} (hv0 : singleParticleFlow a b c t v₀ 0 ≠ 0) :
    let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ singleParticleFlow a b c s v₀
    let c_traj : ℝ → ℂ := fun s ↦ (v s 0 / (‖v s 0‖ : ℂ)) ^ N
    let ζ_traj : ℝ → ℂ := fun s ↦ v s 1 / v s 0
    DifferentiableAt ℝ c_traj t ∧ DifferentiableAt ℝ ζ_traj t ∧ c_traj t ≠ 0 := by
  intro v c_traj ζ_traj
  obtain ⟨hd0, hd1⟩ := hasDerivAt_singleParticleFlow_coords a b c v₀ t
  have hn0 : HasDerivAt (fun s ↦ (‖v s 0‖ : ℂ)) _ t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_norm_of_ne_zero hd0 hv0)
  have hc_ne : (‖v t 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
  exact ⟨((hd0.div hn0 hc_ne).pow N).differentiableAt, (hd1.div hd0 hv0).differentiableAt,
    pow_ne_zero N (div_ne_zero hv0 hc_ne)⟩

/-- Exact stereographic SCS-TDVP equations of motion for `linearSpinHam N a b c`
(`RESUMBIT.tex`, line 177). -/
theorem linearSpin_solves_tdvp {N : ℕ} (hN : 1 ≤ N) (a b c : ℝ)
    {v₀ : EuclideanSpace ℂ (Fin 2)} (hv₀ : ‖v₀‖ = 1) {t : ℝ}
    (hv0 : singleParticleFlow a b c t v₀ 0 ≠ 0) :
    let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ singleParticleFlow a b c s v₀
    let c_traj : ℝ → ℂ := fun s ↦ (v s 0 / (‖v s 0‖ : ℂ)) ^ N
    let ζ_traj : ℝ → ℂ := fun s ↦ v s 1 / v s 0
    (Complex.I * deriv ζ_traj t =
        ((1 + (‖ζ_traj t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N (linearSpinHam N a b c)) (ζ_traj t) 1) ∧
      (Complex.I * deriv c_traj t =
        c_traj t * coherentExp N (linearSpinHam N a b c) (ζ_traj t) +
          Complex.I * c_traj t * ((N : ℂ) / 2) / (1 + (‖ζ_traj t‖ : ℂ) ^ 2) *
            (ζ_traj t * star (deriv ζ_traj t) - star (ζ_traj t) * deriv ζ_traj t)) := by
  intro v c_traj ζ_traj
  obtain ⟨hdc, hdζ, hc0⟩ := differentiableAt_linearSpin_stereo_traj N a b c v₀ hv0
  exact (isDiracFrenkelAt_iff_tdvp hN (linearSpinHam N a b c) hc0 hdc hdζ).mp
    (linearSpin_solves_diracFrenkel N a b c hv₀ hv0)

/-- Exact spherical $(z, \phi, c)$ SCS-TDVP equations of motion (`RESUMBIT.tex`, lines 164–166
`\label{phiEOM}`–`\label{cEOM}`, line 177) for `linearSpinHam N a b c` whenever `‖v₀‖ = 1`,
`(v t) 0 ≠ 0`, and `(v t) 1 ≠ 0` (so $z(t) \in (-1, 1)$), using a smooth local phase lift `φ`
agreeing with `arg (v s 1 / v s 0)`. -/
theorem linearSpin_solves_sphere_tdvp {N : ℕ} (hN : 1 ≤ N) (a b c : ℝ)
    {v₀ : EuclideanSpace ℂ (Fin 2)} (hv₀ : ‖v₀‖ = 1) {t : ℝ}
    (hv0 : singleParticleFlow a b c t v₀ 0 ≠ 0)
    (hv1 : singleParticleFlow a b c t v₀ 1 ≠ 0) :
    let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ singleParticleFlow a b c s v₀
    let z_traj : ℝ → ℝ := fun s ↦ ‖v s 0‖ ^ 2 - ‖v s 1‖ ^ 2
    let q : ℝ → ℂ := fun s ↦ v s 1 / v s 0
    let φ_loc : ℝ → ℝ := fun s ↦ Complex.arg (q t) + Complex.arg ((q t)⁻¹ * q s)
    let c_traj : ℝ → ℂ := fun s ↦ (v s 0 / (‖v s 0‖ : ℂ)) ^ N
    z_traj t ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (deriv φ_loc t = (1 / spinVal N) *
        deriv (fun w ↦ (sphereCoherentExp N (linearSpinHam N a b c) w (φ_loc t)).re)
          (z_traj t)) ∧
      (deriv z_traj t = -(1 / spinVal N) *
        deriv (fun ψ ↦ (sphereCoherentExp N (linearSpinHam N a b c) (z_traj t) ψ).re)
          (φ_loc t)) ∧
      (Complex.I * deriv c_traj t =
        c_traj t * (sphereCoherentExp N (linearSpinHam N a b c) (z_traj t) (φ_loc t) +
          (((1 - z_traj t) *
            deriv (fun w ↦ (sphereCoherentExp N (linearSpinHam N a b c) w (φ_loc t)).re)
              (z_traj t) : ℝ) : ℂ))) := by
  intro v z_traj q φ_loc c_traj
  obtain ⟨hd0, hd1⟩ := hasDerivAt_singleParticleFlow_coords a b c v₀ t
  have hdz : HasDerivAt z_traj _ t := hd0.norm_sq.sub hd1.norm_sq
  have hqt0 : q t ≠ 0 := div_ne_zero hv1 hv0
  have hmem1 : (q t)⁻¹ * q t ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hqt0]; exact Complex.one_mem_slitPlane
  have hdφ : HasDerivAt φ_loc _ t :=
    (hasDerivAt_arg_of_mem_slitPlane ((hd1.div hd0 hv0).const_mul (q t)⁻¹) hmem1).const_add _
  obtain ⟨hdc, _, hc0⟩ := differentiableAt_linearSpin_stereo_traj N a b c v₀ hv0
  have hz_mem : z_traj t ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hsq := singleParticleFlow_norm_sq (a := a) (b := b) (c := c) hv₀ t
    have hp0 : 0 < ‖v t 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hp1 : 0 < ‖v t 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
    exact ⟨by dsimp only [z_traj]; linarith, by dsimp only [z_traj]; linarith⟩
  let ζ_sph : ℝ → ℂ := fun s ↦
    ((Real.sqrt ((1 - z_traj s) / (1 + z_traj s)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ_loc s : ℂ))
  have hev_eq : ζ_sph =ᶠ[𝓝 t] q :=
    ((hd0.continuousAt.eventually_ne hv0).and (hd1.continuousAt.eventually_ne hv1)).mono
      fun s ⟨hs0, hs1⟩ ↦ by
    have hqs0 : q s ≠ 0 := div_ne_zero hs1 hs0
    have hsq := singleParticleFlow_norm_sq (a := a) (b := b) (c := c) hv₀ s
    have hr : Real.sqrt ((1 - z_traj s) / (1 + z_traj s)) = ‖q s‖ := by
      have h1 : 1 - z_traj s = 2 * ‖v s 1‖ ^ 2 := by dsimp only [z_traj]; linarith [hsq]
      have h2 : 1 + z_traj s = 2 * ‖v s 0‖ ^ 2 := by dsimp only [z_traj]; linarith [hsq]
      rw [h1, h2, mul_div_mul_left _ _ two_ne_zero, ← div_pow, ← norm_div, Real.sqrt_sq
        (norm_nonneg _)]
    have hexp_eq : ∀ w : ℂ, w ≠ 0 →
        Complex.exp (Complex.I * (Complex.arg w : ℂ)) = w / (‖w‖ : ℂ) := fun w hw ↦
      eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)) (by
        simpa only [mul_comm Complex.I _, mul_comm _ (‖w‖ : ℂ)] using
          Complex.norm_mul_exp_arg_mul_I w)
    have hnt : (‖q t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqt0)
    have hns : (‖q s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqs0)
    have hexp : Complex.exp (Complex.I * (φ_loc s : ℂ)) = q s / (‖q s‖ : ℂ) := by
      dsimp only [φ_loc]
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_eq (q t) hqt0,
        hexp_eq ((q t)⁻¹ * q s) (mul_ne_zero (inv_ne_zero hqt0) hqs0), norm_mul, norm_inv]
      push_cast; field_simp [hqt0, hnt, hns]
    dsimp only [ζ_sph]
    rw [hr, hexp, mul_div_cancel₀ _ hns]
  have hdf_q := linearSpin_solves_diracFrenkel N a b c hv₀ hv0
  have hev_state : (fun s ↦ c_traj s • coherentState N (ζ_sph s)) =ᶠ[𝓝 t]
      (fun s ↦ c_traj s • coherentState N (q s)) :=
    hev_eq.mono fun s hs ↦ by dsimp only; rw [hs]
  have hdf_sph : IsDiracFrenkelAt N (linearSpinHam N a b c) c_traj ζ_sph t := by
    rw [isDiracFrenkelAt_iff] at hdf_q ⊢
    intro δψ hmem
    simpa only [hev_state.deriv_eq, hev_eq.eq_of_nhds] using
      hdf_q δψ (by simpa only [hev_eq.eq_of_nhds] using hmem)
  have htdvp := (sphere_tdvp_iff_zeta_tdvp hN (linearSpinHam_adjoint N a b c) hdz hdφ
    hdc.hasDerivAt hz_mem hc0).mp hdf_sph
  rw [← hdz.deriv, ← hdφ.deriv] at htdvp
  exact ⟨hz_mem, htdvp⟩

private lemma continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rankOne_sum_smul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (a b : ι → ℂ) (e : ι → E) :
    InnerProductSpace.rankOne ℂ (∑ k ∈ s, a k • e k) (∑ l ∈ s, b l • e l) =
      ∑ k ∈ s, ∑ l ∈ s, (a k * star (b l)) • InnerProductSpace.rankOne ℂ (e k) (e l) := by
  ext u
  simp only [InnerProductSpace.rankOne_apply, sum_apply, smul_apply, sum_inner, inner_smul_left,
    Finset.smul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul, Complex.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ring

private lemma rankOne_eq_sum_spinBasis (N : ℕ) (u w : SpinSpace N) :
    InnerProductSpace.rankOne ℂ u w = ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
      (u k * star (w l)) • InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N l) := by
  have hrepr : ∀ x : SpinSpace N, x = ∑ k : Fin (N + 1), x k • spinBasis N k := fun x ↦ by
    simpa only [spinBasis_repr] using ((spinBasis N).sum_repr x).symm
  conv_lhs => rw [hrepr u, hrepr w, rankOne_sum_smul]

private lemma intervalIntegrable_rankOne_sphere (N : ℕ) (U : SpinSpace N →L[ℂ] SpinSpace N) :
    (∀ φ₀ : ℝ, IntervalIntegrable (fun z₀ ↦ InnerProductSpace.rankOne ℂ
        (U (sphereCoherentState N z₀ φ₀)) (sphereCoherentState N z₀ φ₀))
      volume (-1) 1) ∧
    Continuous (fun φ₀ : ℝ ↦ ∫ z₀ in (-1 : ℝ)..1, InnerProductSpace.rankOne ℂ
      (U (sphereCoherentState N z₀ φ₀)) (sphereCoherentState N z₀ φ₀)) ∧
    IntervalIntegrable (fun φ₀ : ℝ ↦ ∫ z₀ in (-1 : ℝ)..1, InnerProductSpace.rankOne ℂ
      (U (sphereCoherentState N z₀ φ₀)) (sphereCoherentState N z₀ φ₀))
      volume 0 (2 * Real.pi) := by
  have hc_st : Continuous (fun p : ℝ × ℝ ↦ sphereCoherentState N p.1 p.2) := by
    simp_rw [sphereCoherentState_def]
    refine Continuous.const_smul (M := ℂ) (α := SpinSpace N) (β := ℝ × ℝ) ?_ _
    refine continuous_finset_sum' (Finset.univ : Finset (Fin (N + 1))) fun k _ ↦ ?_
    have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    have hp1 : 0 ≤ ((N : ℝ) - (k.val : ℝ)) / 2 := by
      have : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le; linarith
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        max 0 (1 + p.1) ^ (((N : ℝ) - (k.val : ℝ)) / 2)) :=
      (continuous_const.max (continuous_const.add continuous_fst)).rpow_const fun _ ↦ Or.inr hp1
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ max 0 (1 - p.1) ^ ((k.val : ℝ) / 2)) :=
      (continuous_const.max (continuous_const.sub continuous_fst)).rpow_const
        fun _ ↦ Or.inr (by positivity : 0 ≤ (k.val : ℝ) / 2)
    have hcexp : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.2 : ℂ) * (k.val : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          continuous_const)
    exact ((Complex.continuous_ofReal.comp ((continuous_const.mul hc1).mul hc2)).mul
      hcexp).smul continuous_const
  have hc_U : Continuous (fun p : ℝ × ℝ ↦ U (sphereCoherentState N p.1 p.2)) :=
    U.continuous.comp hc_st
  have hc : Continuous (fun p : ℝ × ℝ ↦ InnerProductSpace.rankOne ℂ
      (U (sphereCoherentState N p.1 p.2)) (sphereCoherentState N p.1 p.2)) := by
    rw [show (fun p : ℝ × ℝ ↦ InnerProductSpace.rankOne ℂ
          (U (sphereCoherentState N p.1 p.2)) (sphereCoherentState N p.1 p.2)) =
        fun p ↦ ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
          (U (sphereCoherentState N p.1 p.2) k *
              star (sphereCoherentState N p.1 p.2 l)) •
            InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N l) from
      funext fun p ↦ rankOne_eq_sum_spinBasis N _ _]
    refine continuous_finset_sum' (Finset.univ : Finset (Fin (N + 1))) fun k _ ↦
      continuous_finset_sum' (Finset.univ : Finset (Fin (N + 1))) fun l _ ↦ ?_
    exact (((PiLp.continuous_apply 2 _ k).comp hc_U).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ l).comp hc_st))).smul continuous_const
  have hφ_cont : Continuous (fun φ₀ : ℝ ↦ ∫ z₀ in (-1 : ℝ)..1, InnerProductSpace.rankOne ℂ
      (U (sphereCoherentState N z₀ φ₀)) (sphereCoherentState N z₀ φ₀)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun φ₀ z₀ ↦ InnerProductSpace.rankOne ℂ
        (U (sphereCoherentState N z₀ φ₀)) (sphereCoherentState N z₀ φ₀))
      (by
        simpa only [Function.uncurry_def, Function.comp_def] using
          hc.comp (continuous_snd.prodMk continuous_fst))
      (-1) 1
  exact ⟨fun φ₀ ↦ (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1,
    hφ_cont, hφ_cont.intervalIntegrable 0 (2 * Real.pi)⟩

/-- Exact coherent-state integral representation of any unitary propagator
$\hat{U}(t) |\psi_0\rangle = \frac{2j+1}{4\pi} \int_0^{2\pi} \int_{-1}^1
\langle z_0, \phi_0 | \psi_0 \rangle \hat{U}(t) |z_0, \phi_0\rangle \,\mathrm{d}z_0
\,\mathrm{d}\phi_0$ (`RESUMBIT.tex`, lines 208–209). -/
theorem unitary_propagator_coherent_integral (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (t : ℝ) (ψ₀ : SpinSpace N) :
    NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) ψ₀ =
      ((N + 1 : ℂ) / (4 * Real.pi)) •
        ∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
          ∫ z₀ in (-1 : ℝ)..1,
            ⟪sphereCoherentState N z₀ φ₀, ψ₀⟫_ℂ •
              NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) (sphereCoherentState N z₀ φ₀) := by
  let U : SpinSpace N →L[ℂ] SpinSpace N := NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))
  obtain ⟨hz_int, hφ_cont, hφ_int⟩ :=
    intervalIntegrable_rankOne_sphere N (ContinuousLinearMap.id ℂ (SpinSpace N))
  simp only [ContinuousLinearMap.id_apply] at hz_int hφ_cont hφ_int
  have hres := congrArg (fun T : SpinSpace N →L[ℂ] SpinSpace N ↦ U (T ψ₀))
    (resolution_of_identity_sphere N)
  simp only [ContinuousLinearMap.id_apply] at hres
  have hcomp : IntervalIntegrable
      (fun φ₀ : ℝ ↦
        (∫ z₀ in (-1 : ℝ)..1, InnerProductSpace.rankOne ℂ
          (sphereCoherentState N z₀ φ₀) (sphereCoherentState N z₀ φ₀)) ψ₀)
      volume 0 (2 * Real.pi) :=
    ((ContinuousLinearMap.apply ℂ (SpinSpace N) ψ₀).continuous.comp hφ_cont).intervalIntegrable
      0 (2 * Real.pi)
  rw [smul_apply, map_smul, ContinuousLinearMap.intervalIntegral_apply hφ_int ψ₀,
    ← U.intervalIntegral_comp_comm hcomp] at hres
  have hcongr :
      (∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
        U ((∫ z₀ in (-1 : ℝ)..1, InnerProductSpace.rankOne ℂ
          (sphereCoherentState N z₀ φ₀) (sphereCoherentState N z₀ φ₀)) ψ₀)) =
      ∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
        ∫ z₀ in (-1 : ℝ)..1,
          ⟪sphereCoherentState N z₀ φ₀, ψ₀⟫_ℂ • U (sphereCoherentState N z₀ φ₀) := by
    refine intervalIntegral.integral_congr fun φ₀ _ ↦ ?_
    have hcomp_z : IntervalIntegrable
        (fun z₀ : ℝ ↦ InnerProductSpace.rankOne ℂ
          (sphereCoherentState N z₀ φ₀) (sphereCoherentState N z₀ φ₀) ψ₀)
        volume (-1) 1 :=
      ⟨(ContinuousLinearMap.apply ℂ (SpinSpace N) ψ₀).integrable_comp (hz_int φ₀).1,
        (ContinuousLinearMap.apply ℂ (SpinSpace N) ψ₀).integrable_comp (hz_int φ₀).2⟩
    rw [ContinuousLinearMap.intervalIntegral_apply (hz_int φ₀) ψ₀,
      ← U.intervalIntegral_comp_comm hcomp_z]
    exact intervalIntegral.integral_congr fun z₀ _ ↦ by
      simp only [InnerProductSpace.rankOne_apply, map_smul]
  rw [hcongr] at hres
  exact hres.symm

/-- Exactness of the interfering mean-field (IMF) propagator for any linear spin Hamiltonian:
`imfPropagator N (linearZ a b c) (linearPhi a b c) (linearAmp N a b c) t` equals the exact
quantum unitary propagator $e^{-\mathrm{i} t \hat{H}}$ (`RESUMBIT.tex`, lines 204, 258;
alongside nonlinear collapse and revival). -/
theorem imfPropagator_linearSpinHam_eq (N : ℕ) (a b c t : ℝ) :
    imfPropagator N (linearZ a b c) (linearPhi a b c) (linearAmp N a b c) t =
      NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam N a b c)) := by
  let U : SpinSpace N →L[ℂ] SpinSpace N :=
    NormedSpace.exp (-((Complex.I * (t : ℂ)) • linearSpinHam N a b c))
  obtain ⟨hz_int, _, hφ_int⟩ := intervalIntegrable_rankOne_sphere N U
  have hint_eq :
      (∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
        ∫ z₀ in (-1 : ℝ)..1,
          linearAmp N a b c t z₀ φ₀ •
            InnerProductSpace.rankOne ℂ
              (sphereCoherentState N (linearZ a b c t z₀ φ₀) (linearPhi a b c t z₀ φ₀))
              (sphereCoherentState N z₀ φ₀)) =
      ∫ φ₀ in (0 : ℝ)..(2 * Real.pi),
        ∫ z₀ in (-1 : ℝ)..1, InnerProductSpace.rankOne ℂ
          (U (sphereCoherentState N z₀ φ₀)) (sphereCoherentState N z₀ φ₀) := by
    refine intervalIntegral.integral_congr fun φ₀ _ ↦
      intervalIntegral.integral_congr fun z₀ hz₀ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hz₀
    rw [← smul_apply, ← (InnerProductSpace.rankOne ℂ).map_smul,
      ← exp_linearSpinHam_sphereCoherentState N a b c t hz₀ φ₀]
  refine ContinuousLinearMap.ext fun ψ₀ ↦ ?_
  rw [imfPropagator_apply, hint_eq, ContinuousLinearMap.intervalIntegral_apply hφ_int ψ₀,
    intervalIntegral.integral_congr fun φ₀ _ ↦
      ContinuousLinearMap.intervalIntegral_apply (hz_int φ₀) ψ₀]
  simpa only [InnerProductSpace.rankOne_apply] using
    (unitary_propagator_coherent_integral N (linearSpinHam N a b c) t ψ₀).symm

end Papers.arxiv_2606_30276

end

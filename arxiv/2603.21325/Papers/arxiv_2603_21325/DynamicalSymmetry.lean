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

public import Papers.arxiv_2603_21325.SymmetryAlgebra
public import Papers.arxiv_2603_21325.ConformalAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Dynamical Symmetry Algebra `\mathcal{H}_g so(N+1,2)` (Vectors and Brackets)

Section 3.1 conformal/angular bridges, Section 4.1 dynamical symmetry vectors `A_{1i}`, `A_{2i}`,
`\Gamma_i`, and Appendix A commutators from `dynCoul-archiv-final.tex`
(`arXiv:2603.21325v2`).
Unified `(N+3)`-dimensional generators, Appendix B Casimir, and Section 4.2 rotated algebra live
in `Papers/arxiv_2603_21325/RotatedSymmetry.lean`.

## Main declarations

- `commOp_dunklAngMomOp_confGen`, `confCasimir_eq_angHamOp_add`, `angMomSqOp_eq_confCasimir_sub`,
  `radDerivOp`, `radMomOp_eq_radPowOp_conj`, `momSqOp_eq_radialDeriv_add_angHamOp`,
  `radFunOp`, `commOp_momSqOp_radFunOp`: Section 3.1 and radial-function bridges.
- `dynVec1`, `dynVec2`, `dynGamma`, `dynVec`, `bOp`, `dynVec1_eq`, `dynVec2_eq`:
  Dynamical symmetry vectors and `b_\sigma`.
- `commOp_confGen_dynVec`, `commOp_dunklAngMomOp_dynVec`, `commOp_dynVec1_dynVec1`,
  `commOp_dynVec2_dynVec2`, `commOp_dynVec1_dynVec2`, `commOp_dynGamma_dynGamma`,
  `commOp_dynVec1_dynGamma`, `commOp_dynVec2_dynGamma`: `\mathcal{H}_g so(N+1,2)` brackets.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 3.1 (`\eqref{comLK}`, `\eqref{pr}`,
  `\eqref{pisq}`, `\eqref{Ccnf-osN}`, `\eqref{LKsq}`), Section 4.1 (`\eqref{AsigK}`--
  `\eqref{comLAs}`), and Appendix A (`1394--1536`).

## Formalization notes

- `\eqref{Asig}` (`dynCoul-archiv-final.tex:626`): `(-1)^{\bar\sigma}` repaired to `(-1)^\sigma`.
- `\eqref{comLAs}` (`dynCoul-archiv-final.tex:698`): `+\imath(...)` repaired to `-\imath(...)`.
- Appendix A (`dynCoul-archiv-final.tex:1496,1527`): `x_i b_{\bar\sigma} + K_3 \pi_i` repaired
  to `x_i b_{\bar\sigma} - K_3 \pi_i`, matching `\eqref{AsigK}` and `\eqref{comAA'}`.
-/

namespace Papers.arxiv_2603_21325

public section

open scoped ContDiff RealInnerProductSpace Topology

/-! ### Private Helpers and Section 3.1 Conformal--Angular Bridges -/

private theorem fin2_eq (σ : Fin 2) : σ = 0 ∨ σ = 1 := by omega
private theorem fin3_eq (α : Fin 3) : α = 0 ∨ α = 1 ∨ α = 2 := by omega
private theorem mul_swap {N : ℕ} (A B : Op N) : B * A = A * B - commOp A B := by
  rw [commOp_def]; abel

private theorem commOp_exchangeMatOp_of_permOp {N : ℕ} (g : ℝ) (X : Op N)
    (hp : ∀ σ : Equiv.Perm (Fin N), permOp σ * X = X * permOp σ) (i j : Fin N) :
    commOp X (exchangeMatOp g i j) = 0 := by
  have hs (a b : Fin N) : commOp X (swapOp a b) = 0 := by
    rw [commOp_eq_zero_iff, swapOp_def, (hp (Equiv.swap a b)).symm]
  rw [exchangeMatOp_def]; split_ifs
  · rw [commOp_add_right, commOp_one_right, zero_add, commOp_smul_right, commOp_def,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero fun a _ ↦ by rw [← commOp_def, hs], smul_zero]
  · rw [commOp_smul_right, hs, smul_zero]

private theorem sub_smul_one_mul {N : ℕ} (S : Op N) (a b : ℂ) :
    (S - a • 1) * (S - b • 1) = S * (S - (a + b) • 1) + (a * b) • 1 := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_sub,
    smul_smul]; rw [add_smul]; module

private theorem commOp_eulerOp_L {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (eulerOp N) (dunklAngMomOp g i j) = 0 := by
  simp only [dunklAngMomOp_def, commOp_sub_right, commOp_mul_right, commOp_eulerOp_coordOp,
    commOp_eulerOp_dunklMomOp]; noncomm_ring

private theorem commOp_K3_eq {N : ℕ} (X : Op N) :
    commOp (confGen3 N) X = (-Complex.I) • commOp (eulerOp N) X := by
  rw [confGen3_def, commOp_smul_left, commOp_add_left, commOp_smul_left, commOp_one_left,
    smul_zero, add_zero]
private theorem commOp_K3_radOp (N : ℕ) : commOp (confGen3 N) (radOp N) = (-Complex.I) • radOp N :=
  by rw [commOp_K3_eq, commOp_eulerOp_radOp]
private theorem commOp_K3_radInvOp (N : ℕ) :
    commOp (confGen3 N) (radInvOp N) = Complex.I • radInvOp N := by
  rw [commOp_K3_eq, commOp_eulerOp_radInvOp, smul_neg, neg_smul, neg_neg]
private theorem commOp_K3_coordOp {N : ℕ} (i : Fin N) :
    commOp (confGen3 N) (coordOp i) = (-Complex.I) • coordOp i := by
  rw [commOp_K3_eq, commOp_eulerOp_coordOp]
private theorem commOp_K3_dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen3 N) (dunklMomOp g i) = Complex.I • dunklMomOp g i := by
  rw [commOp_K3_eq, commOp_eulerOp_dunklMomOp, smul_neg, neg_smul, neg_neg]
private theorem commOp_K3_momSqOp (N : ℕ) (g : ℝ) :
    commOp (confGen3 N) (momSqOp N g) = (2 * Complex.I) • momSqOp N g := by
  rw [commOp_K3_eq, commOp_eulerOp_momSqOp, smul_smul]; congr 1; ring

/-- `[L_{ij}, K_\alpha] = 0` for all `α : Fin 3` (`\eqref{comLK}`,
`dynCoul-archiv-final.tex:444`). -/
theorem commOp_dunklAngMomOp_confGen {N : ℕ} (g : ℝ) (i j : Fin N) (α : Fin 3) :
    commOp (dunklAngMomOp g i j) (confGen N g α) = 0 := by
  rcases fin3_eq α with rfl | rfl | rfl
  · simp [confGen1_def, commOp_smul_right, commOp_mul_right, commOp_dunklAngMomOp_radOp,
      commOp_add_right, commOp_dunklAngMomOp_momSqOp]
  · simp [confGen2_def, commOp_smul_right, commOp_mul_right, commOp_dunklAngMomOp_radOp,
      commOp_sub_right, commOp_dunklAngMomOp_momSqOp]
  · rw [confGen_two, commOp_antisymm, commOp_K3_eq, commOp_eulerOp_L, smul_zero, neg_zero]

/-- `K^2 = H_\Omega + (N-1)(N-3)/4` (`\eqref{Ccnf-osN}`, `dynCoul-archiv-final.tex:501`). -/
theorem confCasimir_eq_angHamOp_add (N : ℕ) (g : ℝ) :
    confCasimir N g = angHamOp N g + (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) • 1 := by
  rw [confCasimir_eq_radSq_momSq_add_euler_shift, angHamOp_eq_radSq_momSq_add_euler]

/-- `L^2 = K^2 - (S - (N-1)/2)(S - (N-3)/2)` (`\eqref{LKsq}`, `dynCoul-archiv-final.tex:507`). -/
theorem angMomSqOp_eq_confCasimir_sub (N : ℕ) (g : ℝ) :
    angMomSqOp N g = confCasimir N g - (exchangeSumOp N g - (((N : ℂ) - 1) / 2) • 1) *
      (exchangeSumOp N g - (((N : ℂ) - 3) / 2) • 1) := by
  rw [confCasimir_eq_angHamOp_add, angHamOp_def, sub_smul_one_mul,
    show (((N : ℂ) - 1) / 2 + ((N : ℂ) - 3) / 2) = (N : ℂ) - 2 by ring,
    show (((N : ℂ) - 1) / 2 * (((N : ℂ) - 3) / 2)) = ((N : ℂ) - 1) * ((N : ℂ) - 3) / 4 by ring]
  abel

/-- Radial derivative operator `\partial_r = r^{-1} (r \partial_r)`. -/
noncomputable def radDerivOp (N : ℕ) : Op N := radInvOp N * eulerOp N
theorem radDerivOp_def (N : ℕ) : radDerivOp N = radInvOp N * eulerOp N := by rw [radDerivOp]

/-- Similarity form `p_r = r^{-(N-1)/2} (-i \partial_r) r^{(N-1)/2}` (`\eqref{pr}`,
`dynCoul-archiv-final.tex:460`). -/
theorem radMomOp_eq_radPowOp_conj (N : ℕ) :
    radMomOp N = radPowOp N (-((N - 1 : ℝ) / 2)) * ((-Complex.I) • radDerivOp N) *
      radPowOp N ((N - 1 : ℝ) / 2) := by
  let α : ℝ := (N - 1 : ℝ) / 2
  have heul : eulerOp N * radPowOp N α = radPowOp N α * eulerOp N + (α : ℂ) • radPowOp N α := by
    rw [mul_swap (radPowOp N α), commOp_antisymm, commOp_eulerOp_radPowOp, sub_neg_eq_add]
  have hri : radPowOp N (-α) * radInvOp N = radInvOp N * radPowOp N (-α) := by
    rw [radInvOp_eq_radPowOp_neg_one, radPowOp_mul, radPowOp_mul, add_comm]
  rw [radDerivOp_def, mul_smul_comm, smul_mul_assoc, radMomOp_def]; congr 1
  rw [← mul_assoc (radPowOp N (-α)), hri, mul_assoc (radInvOp N), mul_assoc (radInvOp N),
    mul_assoc (radPowOp N (-α)), heul, mul_add, ← mul_assoc (radPowOp N (-α)), radPowOp_mul,
    neg_add_cancel, radPowOp_zero, one_mul, mul_smul_comm, radPowOp_mul, neg_add_cancel,
    radPowOp_zero, mul_add, mul_smul_comm, mul_one]
  congr 2; dsimp [α]; push_cast; rfl

/-- `π^2 = -r^{-2}(r∂_r)(r∂_r + N - 2) + r^{-2} H_Ω` (`\eqref{pisq}`,
`dynCoul-archiv-final.tex:496`). -/
theorem momSqOp_eq_radInvSq_euler_add_angHamOp (N : ℕ) (g : ℝ) :
    momSqOp N g = -(radInvOp N * radInvOp N) * (eulerOp N * (eulerOp N + ((N : ℂ) - 2) • 1)) +
      radInvOp N * radInvOp N * angHamOp N g := by
  have h := congrArg (radInvOp N * radInvOp N * ·) (angHamOp_eq_radSq_momSq_add_euler N g)
  have hinv : radInvOp N * radInvOp N * (radOp N * radOp N) = 1 := by
    rw [mul_assoc (radInvOp N), ← mul_assoc (radInvOp N) (radOp N), radInvOp_mul_radOp,
      one_mul, radInvOp_mul_radOp]
  rw [mul_add, ← mul_assoc _ (radOp N * radOp N), hinv, one_mul, add_comm] at h
  rw [neg_mul]; exact eq_neg_add_of_add_eq h.symm

/-- Radial Laplacian form `π^2 = -∂_r^2 - ((N-1)/r) ∂_r + r^{-2} H_Ω` (`\eqref{pisq}`,
`dynCoul-archiv-final.tex:496`). -/
theorem momSqOp_eq_radialDeriv_add_angHamOp (N : ℕ) (g : ℝ) :
    momSqOp N g = -(radDerivOp N * radDerivOp N) - ((N : ℂ) - 1) • (radInvOp N * radDerivOp N) +
      radInvOp N * radInvOp N * angHamOp N g := by
  have heul_inv : eulerOp N * radInvOp N = radInvOp N * eulerOp N - radInvOp N := by
    rw [mul_swap (radInvOp N), commOp_antisymm, commOp_eulerOp_radInvOp]; module
  have hdr2 : radDerivOp N * radDerivOp N =
      radInvOp N * radInvOp N * (eulerOp N * (eulerOp N - 1)) := by
    rw [radDerivOp_def, mul_assoc (radInvOp N), ← mul_assoc (eulerOp N), heul_inv, sub_mul]
    simp only [mul_sub, mul_one, mul_assoc]
  rw [momSqOp_eq_radInvSq_euler_add_angHamOp, hdr2, radDerivOp_def,
    ← mul_assoc (radInvOp N) (radInvOp N) (eulerOp N), ← mul_smul_comm]
  congr 1; simp only [mul_add, mul_sub, mul_smul_comm, mul_one, neg_mul]; module

private theorem radFun_contDiffOn {N : ℕ} (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ f ‖x‖) (regDomain N) :=
  fun x hx ↦ ((hf.contDiffAt (isOpen_Ioi.mem_nhds
    (Set.mem_Ioi.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1)))).comp x
      (contDiffAt_norm ℝ (mem_regDomain_iff.mp hx).1)).contDiffWithinAt

/-- Multiplication operator `f(r)` for a smooth function `f : ℝ → ℂ` on `(0, ∞)`. -/
noncomputable def radFunOp (N : ℕ) (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : Op N :=
  mulRegOp (mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦ f ‖x‖) (radFun_contDiffOn f hf))
theorem radFunOp_def (N : ℕ) (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    radFunOp N f hf = mulRegOp (mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦ f ‖x‖) (by
      intro x hx; exact ((hf.contDiffAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr
        (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1)))).comp x
          (contDiffAt_norm ℝ (mem_regDomain_iff.mp hx).1)).contDiffWithinAt)) := by
  rw [radFunOp]

/-- Pointwise evaluation of `radFunOp N f hf` on `regDomain N`. -/
theorem radFunOp_apply_of_mem {N : ℕ} (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (ψ : RegFun N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (radFunOp N f hf ψ).extend x = f ‖x‖ * ψ.extend x := by
  rw [radFunOp_def, mulRegOp_apply, mkRegFun_apply_of_mem _ _ hx]

private theorem permOp_radFunOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    permOp σ * radFunOp N f hf = radFunOp N f hf * permOp σ := by
  apply op_ext; intro ψ x hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply,
    radFunOp_apply_of_mem f hf _ (mem_regDomain_permVec hx σ⁻¹), radFunOp_apply_of_mem f hf _ hx,
    permOp_apply, norm_permVec]

private theorem commOp_coordOp_radFunOp {N : ℕ} (i : Fin N) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : commOp (coordOp i) (radFunOp N f hf) = 0 := by
  apply op_ext; intro ψ x hx
  rw [commOp_apply, RegFun.extend_sub, coordOp_apply, radFunOp_apply_of_mem _ _ _ hx,
    radFunOp_apply_of_mem _ _ _ hx, coordOp_apply, LinearMap.zero_apply, RegFun.extend_zero]
  ring

private theorem commOp_radInvOp_radFunOp {N : ℕ} (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : commOp (radInvOp N) (radFunOp N f hf) = 0 := by
  apply op_ext; intro ψ x hx
  rw [commOp_apply, RegFun.extend_sub, radInvOp_apply_of_mem _ hx, radFunOp_apply_of_mem _ _ _ hx,
    radFunOp_apply_of_mem _ _ _ hx, radInvOp_apply_of_mem _ hx, LinearMap.zero_apply,
    RegFun.extend_zero]
  ring

private theorem commOp_pderivOp_radFunOp {N : ℕ} (i : Fin N) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : commOp (pderivOp i) (radFunOp N f hf) =
      coordOp i * radInvOp N *
        radFunOp N (deriv f) (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)) := by
  apply op_ext; intro ψ x hx; have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
      ((1 / (2 * ‖x‖)) • ((2 : ℝ) • (innerSL ℝ) x)) x := by
    simpa only [two_smul, ← add_apply, Real.sqrt_sq hpos.le] using ((hasStrictFDerivAt_norm_sq x
      ).hasFDerivAt.sqrt (pow_ne_zero 2 hpos.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  have hcomp := (((hf.contDiffAt (isOpen_Ioi.mem_nhds hpos)).differentiableAt
    (by simp)).hasDerivAt).hasFDerivAt.comp x hnorm_fd
  rw [commOp_apply, RegFun.extend_sub, pderivOp_eq_of_eqOn i hx
      (fun y hy ↦ radFunOp_apply_of_mem f hf ψ hy) (hcomp.mul (ψ.hasFDerivAt hx)),
    radFunOp_apply_of_mem f hf (pderivOp i ψ) hx, pderivOp_apply_of_mem i ψ hx,
    mul_apply_eq_comp, mul_apply_eq_comp, coordOp_apply, radInvOp_apply_of_mem _ hx,
    radFunOp_apply_of_mem (deriv f) (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)) ψ hx]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_basisVec_right, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul]
  change f ‖x‖ * _ + ψ.extend x * (((1 / (2 * ‖x‖)) * (2 * x i) : ℝ) * deriv f ‖x‖) -
    f ‖x‖ * _ = _
  push_cast; field_simp [hpos.ne']; ring

private theorem commOp_confCasimir_radFunOp {N : ℕ} (g : ℝ) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : commOp (confCasimir N g) (radFunOp N f hf) = 0 := by
  have hd (i : Fin N) : commOp (dunklMomOp g i) (radFunOp N f hf) = (-Complex.I) • (coordOp i *
      radInvOp N * radFunOp N (deriv f) (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp))) := by
    have ht : commOp (∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j)
        (radFunOp N f hf) = 0 := by
      rw [commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : commOp (invDiffOp i j) (radFunOp N f hf) = 0 := by
        by_cases h : i = j
        · subst h; simp [commOp_def]
        · apply op_ext; intro ψ x hx
          rw [commOp_apply, RegFun.extend_sub, invDiffOp_apply_of_mem h _ hx,
            radFunOp_apply_of_mem _ _ _ hx, radFunOp_apply_of_mem _ _ _ hx,
            invDiffOp_apply_of_mem h _ hx, LinearMap.zero_apply, RegFun.extend_zero]
          ring
      rw [← commOp_def, commOp_mul_left, hij, zero_mul, add_zero, commOp_def, swapOp_def,
        permOp_radFunOp, sub_self, mul_zero]
    rw [dunklMomOp_def, dunklOp_def, commOp_smul_left, commOp_sub_left, commOp_smul_left, ht,
      smul_zero, sub_zero, commOp_pderivOp_radFunOp]
  have hL (i j : Fin N) : commOp (dunklAngMomOp g i j) (radFunOp N f hf) = 0 := by
    simp only [dunklAngMomOp_def, commOp_sub_left, commOp_mul_left, hd, commOp_coordOp_radFunOp,
      mul_smul_comm, ← mul_assoc]; simp [commOp_eq_zero_iff.mp (coordOp_comm i j)]
  have hS : commOp (exchangeSumOp N g) (radFunOp N f hf) = 0 := by
    rw [exchangeSumOp_def, commOp_smul_left, commOp_def, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun i _ ↦ ?_, smul_zero]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [swapOp_def, permOp_radFunOp, sub_self]
  have hL2 : commOp (angMomSqOp N g) (radFunOp N f hf) = 0 := by
    rw [angMomSqOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← commOp_def, commOp_mul_left, hL]; simp
  rw [confCasimir_eq_angHamOp_add, commOp_add_left, angHamOp_def, commOp_add_left, hL2, zero_add,
    commOp_mul_left, commOp_sub_left, hS]; simp [commOp_smul_left, commOp_one_left]

/-- `[p_r, f(r)] = -i f'(r)` for smooth `f` on `(0, ∞)`. -/
theorem commOp_radMomOp_radFunOp (N : ℕ) (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    commOp (radMomOp N) (radFunOp N f hf) =
      (-Complex.I) • radFunOp N (deriv f) (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)) := by
  have heul : commOp (eulerOp N) (radFunOp N f hf) =
      radOp N * radFunOp N (deriv f) (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)) := by
    rw [eulerOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← commOp_def, commOp_mul_left, commOp_coordOp_radFunOp, zero_mul, add_zero,
      commOp_pderivOp_radFunOp, ← mul_assoc, ← Finset.sum_mul, ← radOp_sq_eq_sum_coordOp_sq,
      mul_assoc (radOp N), ← mul_assoc (radOp N) (radInvOp N), radOp_mul_radInvOp, one_mul]
  rw [radMomOp_def, commOp_smul_left, commOp_add_left, commOp_smul_left, commOp_radInvOp_radFunOp,
    smul_zero, add_zero, commOp_mul_left, commOp_radInvOp_radFunOp, zero_mul, add_zero, heul,
    ← mul_assoc, radInvOp_mul_radOp, one_mul]

/-- `[π^2, f(r)] = [p_r^2, f(r)]` for smooth `f` on `(0, ∞)` (`dynCoul-archiv-final.tex:1401`). -/
theorem commOp_momSqOp_radFunOp_eq_radMomSq (N : ℕ) (g : ℝ) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : commOp (momSqOp N g) (radFunOp N f hf) =
      commOp (radMomOp N * radMomOp N) (radFunOp N f hf) := by
  have h2 : commOp (radInvOp N * radInvOp N * confCasimir N g) (radFunOp N f hf) = 0 := by
    rw [commOp_mul_left, commOp_confCasimir_radFunOp, mul_zero, zero_add, commOp_mul_left,
      commOp_radInvOp_radFunOp, zero_mul, mul_zero, add_zero, zero_mul]
  rw [momSqOp_eq_radMomSq_add_radInvSq_confCasimir, commOp_add_left, h2, add_zero]

/-- `[π^2, f(r)] = -f''(r) - 2i f'(r) p_r` (`dynCoul-archiv-final.tex:1401`). -/
theorem commOp_momSqOp_radFunOp (N : ℕ) (g : ℝ) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) : commOp (momSqOp N g) (radFunOp N f hf) =
      -radFunOp N (deriv (deriv f))
        ((hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).deriv_of_isOpen
          (m := ∞) isOpen_Ioi (by simp)) -
      (2 * Complex.I) • (radFunOp N (deriv f)
        (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)) * radMomOp N) := by
  let f' := radFunOp N (deriv f) (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp))
  rw [commOp_momSqOp_radFunOp_eq_radMomSq, commOp_mul_left, commOp_radMomOp_radFunOp]
  change radMomOp N * ((-Complex.I) • f') + ((-Complex.I) • f') * radMomOp N = _
  rw [mul_smul_comm, smul_mul_assoc, mul_swap f' (radMomOp N), commOp_antisymm,
    commOp_radMomOp_radFunOp]
  simp only [smul_sub, smul_neg, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  dsimp [f']; module

/-! ### Section 4.1: Dynamical Symmetry Vectors and `b_\sigma` -/

/-- First dynamical vector `A_{1i} = (x_i / r) K_2 - K_3 π_i` (`\eqref{AsigK}`). -/
noncomputable def dynVec1 {N : ℕ} (g : ℝ) (i : Fin N) : Op N :=
  coordOp i * radInvOp N * confGen2 N g - confGen3 N * dunklMomOp g i
theorem dynVec1_def {N : ℕ} (g : ℝ) (i : Fin N) : dynVec1 g i =
    coordOp i * radInvOp N * confGen2 N g - confGen3 N * dunklMomOp g i := by rw [dynVec1]

/-- Second dynamical vector `A_{2i} = (x_i / r) K_1 - K_3 π_i` (`\eqref{AsigK}`). -/
noncomputable def dynVec2 {N : ℕ} (g : ℝ) (i : Fin N) : Op N :=
  coordOp i * radInvOp N * confGen1 N g - confGen3 N * dunklMomOp g i
theorem dynVec2_def {N : ℕ} (g : ℝ) (i : Fin N) : dynVec2 g i =
    coordOp i * radInvOp N * confGen1 N g - confGen3 N * dunklMomOp g i := by rw [dynVec2]

/-- Third dynamical vector `\Gamma_i = r π_i` (`\eqref{Gi}`, `dynCoul-archiv-final.tex:617`). -/
noncomputable def dynGamma {N : ℕ} (g : ℝ) (i : Fin N) : Op N := radOp N * dunklMomOp g i
theorem dynGamma_def {N : ℕ} (g : ℝ) (i : Fin N) :
    dynGamma g i = radOp N * dunklMomOp g i := by rw [dynGamma]

/-- Three-component dynamical vector `A_\alpha` (`A_1, A_2, A_3 = -\Gamma`, `\eqref{comKA}`). -/
noncomputable def dynVec {N : ℕ} (g : ℝ) (α : Fin 3) (i : Fin N) : Op N :=
  ![dynVec1 g i, dynVec2 g i, -dynGamma g i] α
theorem dynVec_def {N : ℕ} (g : ℝ) (α : Fin 3) (i : Fin N) :
    dynVec g α i = ![dynVec1 g i, dynVec2 g i, -dynGamma g i] α := by rw [dynVec]
/-- First component `dynVec g 0 i = dynVec1 g i`. -/
@[simp] theorem dynVec_zero {N : ℕ} (g : ℝ) (i : Fin N) : dynVec g 0 i = dynVec1 g i := by
  rw [dynVec_def]; rfl
/-- Second component `dynVec g 1 i = dynVec2 g i`. -/
@[simp] theorem dynVec_one {N : ℕ} (g : ℝ) (i : Fin N) : dynVec g 1 i = dynVec2 g i := by
  rw [dynVec_def]; rfl
/-- Third component `dynVec g 2 i = -dynGamma g i`. -/
@[simp] theorem dynVec_two {N : ℕ} (g : ℝ) (i : Fin N) : dynVec g 2 i = -dynGamma g i := by
  rw [dynVec_def]; rfl

/-- Auxiliary radial-quotient operator `b_\sigma = r^{-1} K_\sigma`
(`dynCoul-archiv-final.tex:1500`). -/
noncomputable def bOp (N : ℕ) (g : ℝ) (σ : Fin 2) : Op N :=
  radInvOp N * ![confGen1 N g, confGen2 N g] σ
theorem bOp_def (N : ℕ) (g : ℝ) (σ : Fin 2) :
    bOp N g σ = radInvOp N * ![confGen1 N g, confGen2 N g] σ := by rw [bOp]
/-- `b_1 = r^{-1} K_1`. -/
@[simp] theorem bOp_zero (N : ℕ) (g : ℝ) : bOp N g 0 = radInvOp N * confGen1 N g := by
  rw [bOp_def]; rfl
/-- `b_2 = r^{-1} K_2`. -/
@[simp] theorem bOp_one (N : ℕ) (g : ℝ) : bOp N g 1 = radInvOp N * confGen2 N g := by
  rw [bOp_def]; rfl
/-- `b_1 = (1/2)(π^2 + 1)` (`dynCoul-archiv-final.tex:1500`). -/
theorem bOp_zero_eq (N : ℕ) (g : ℝ) : bOp N g 0 = (1 / 2 : ℂ) • (momSqOp N g + 1) := by
  rw [bOp_zero, confGen1_def, mul_smul_comm, ← mul_assoc, radInvOp_mul_radOp, one_mul]
/-- `b_2 = (1/2)(π^2 - 1)` (`dynCoul-archiv-final.tex:1500`). -/
theorem bOp_one_eq (N : ℕ) (g : ℝ) : bOp N g 1 = (1 / 2 : ℂ) • (momSqOp N g - 1) := by
  rw [bOp_one, confGen2_def, mul_smul_comm, ← mul_assoc, radInvOp_mul_radOp, one_mul]

/-- `A_{1i} = x_i b_2 - K_3 π_i` (repaired Appendix A sign). -/
theorem dynVec1_eq_bOp {N : ℕ} (g : ℝ) (i : Fin N) :
    dynVec1 g i = coordOp i * bOp N g 1 - confGen3 N * dunklMomOp g i := by
  rw [dynVec1_def, bOp_one, mul_assoc]
/-- `A_{2i} = x_i b_1 - K_3 π_i` (repaired Appendix A sign). -/
theorem dynVec2_eq_bOp {N : ℕ} (g : ℝ) (i : Fin N) :
    dynVec2 g i = coordOp i * bOp N g 0 - confGen3 N * dunklMomOp g i := by
  rw [dynVec2_def, bOp_zero, mul_assoc]

/-- `A_{1i} = (1/2) x_i (π^2 - 1) - (r p_r) π_i` (`\eqref{Asig}`, repaired `(-1)^1 = -1`). -/
theorem dynVec1_eq {N : ℕ} (g : ℝ) (i : Fin N) : dynVec1 g i =
    (1 / 2 : ℂ) • (coordOp i * (momSqOp N g - 1)) - (radOp N * radMomOp N) * dunklMomOp g i := by
  rw [dynVec1_eq_bOp, bOp_one_eq, mul_smul_comm, confGen3_eq_radOp_mul_radMomOp]
/-- `A_{2i} = (1/2) x_i (π^2 + 1) - (r p_r) π_i` (`\eqref{Asig}`, repaired `(-1)^2 = +1`). -/
theorem dynVec2_eq {N : ℕ} (g : ℝ) (i : Fin N) : dynVec2 g i =
    (1 / 2 : ℂ) • (coordOp i * (momSqOp N g + 1)) - (radOp N * radMomOp N) * dunklMomOp g i := by
  rw [dynVec2_eq_bOp, bOp_zero_eq, mul_smul_comm, confGen3_eq_radOp_mul_radMomOp]

/-! ### Appendix A: Commutation Relations of `K_\alpha`, `A_{\sigma i}`, `\Gamma_i`, `L_{ij}` -/

private theorem commOp_bOp_coordOp {N : ℕ} (g : ℝ) (σ : Fin 2) (i : Fin N) :
    commOp (bOp N g σ) (coordOp i) = (-Complex.I) • dunklMomOp g i := by
  rcases fin2_eq σ with rfl | rfl <;> [rw [bOp_zero_eq, commOp_smul_left, commOp_add_left];
    rw [bOp_one_eq, commOp_smul_left, commOp_sub_left]] <;>
    (simp only [commOp_momSqOp_coordOp, commOp_one_left, add_zero, sub_zero, smul_smul]; congr 1
     ring)

private theorem commOp_bOp_dunklMomOp {N : ℕ} (g : ℝ) (σ : Fin 2) (i : Fin N) :
    commOp (bOp N g σ) (dunklMomOp g i) = 0 := by
  have hm : commOp (momSqOp N g) (dunklMomOp g i) = 0 := by
    rw [momSqOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← commOp_def, commOp_mul_left, commOp_dunklMomOp, mul_zero, zero_mul, add_zero]
  rcases fin2_eq σ with rfl | rfl <;> [rw [bOp_zero_eq, commOp_smul_left, commOp_add_left];
    rw [bOp_one_eq, commOp_smul_left, commOp_sub_left]] <;> simp [hm, commOp_one_left]

private theorem commOp_K3_bOp {N : ℕ} (g : ℝ) (σ : Fin 2) :
    commOp (confGen3 N) (bOp N g σ) = Complex.I • momSqOp N g := by
  rcases fin2_eq σ with rfl | rfl <;> [rw [bOp_zero_eq, commOp_smul_right, commOp_add_right];
    rw [bOp_one_eq, commOp_smul_right, commOp_sub_right]] <;>
    (simp only [commOp_K3_momSqOp, commOp_one_right, add_zero, sub_zero, smul_smul]; congr 1; ring)

private theorem commOp_confGen_exchangeMatOp {N : ℕ} (g : ℝ) (α : Fin 3) (i j : Fin N) :
    commOp (confGen N g α) (exchangeMatOp g i j) = 0 := by
  rcases fin3_eq α with rfl | rfl | rfl <;> refine commOp_exchangeMatOp_of_permOp g _ ?_ i j <;>
    intro σ
  · rw [confGen_zero, confGen1_def, mul_smul_comm, smul_mul_assoc, ← mul_assoc, permOp_radOp,
      mul_assoc (radOp N)]; simp only [mul_add, add_mul, mul_one, permOp_momSqOp, mul_assoc]
  · rw [confGen_one, confGen2_def, mul_smul_comm, smul_mul_assoc, ← mul_assoc, permOp_radOp,
      mul_assoc (radOp N)]; simp only [mul_sub, sub_mul, mul_one, permOp_momSqOp, mul_assoc]
  · rw [confGen_two, confGen3_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul, permOp_eulerOp]

private theorem commOp_bOp_exchangeMatOp {N : ℕ} (g : ℝ) (σ : Fin 2) (i j : Fin N) :
    commOp (bOp N g σ) (exchangeMatOp g i j) = 0 := by
  have hri : commOp (radInvOp N) (exchangeMatOp g i j) = 0 :=
    commOp_exchangeMatOp_of_permOp g _ (fun _ ↦ by
      rw [radInvOp_eq_radPowOp_neg_one, permOp_radPowOp]) i j
  rcases fin2_eq σ with rfl | rfl <;>
    [rw [bOp_zero, commOp_mul_left, hri, zero_mul, add_zero, ← confGen_zero N g];
      rw [bOp_one, commOp_mul_left, hri, zero_mul, add_zero, ← confGen_one N g]] <;>
    rw [commOp_confGen_exchangeMatOp, mul_zero]

/-- `[K_1, x_i] = -i \Gamma_i` (`dynCoul-archiv-final.tex:1414`). -/
theorem commOp_confGen1_coordOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen1 N g) (coordOp i) = (-Complex.I) • dynGamma g i := by
  rw [confGen1_def, commOp_smul_left, commOp_mul_left, commOp_radOp_coordOp, zero_mul, add_zero,
    commOp_add_left, commOp_momSqOp_coordOp, commOp_one_left, add_zero, mul_smul_comm, smul_smul,
    show (1 / 2 : ℂ) * (-2 * Complex.I) = -Complex.I by ring, dynGamma_def]
/-- `[K_2, x_i] = -i \Gamma_i` (`dynCoul-archiv-final.tex:1414`). -/
theorem commOp_confGen2_coordOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen2 N g) (coordOp i) = (-Complex.I) • dynGamma g i := by
  rw [confGen2_def, commOp_smul_left, commOp_mul_left, commOp_radOp_coordOp, zero_mul, add_zero,
    commOp_sub_left, commOp_momSqOp_coordOp, commOp_one_left, sub_zero, mul_smul_comm, smul_smul,
    show (1 / 2 : ℂ) * (-2 * Complex.I) = -Complex.I by ring, dynGamma_def]

private theorem commOp_confGen_coordDivRad_aux {N : ℕ} (K : Op N) (g : ℝ) (i : Fin N)
    (hKr : commOp K (radOp N) = (-Complex.I) • confGen3 N)
    (hKx : commOp K (coordOp i) = (-Complex.I) • (radOp N * dunklMomOp g i)) :
    commOp K (coordOp i * radInvOp N) = (-Complex.I) • dunklMomOp g i +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N) := by
  have hK3ri : confGen3 N * radInvOp N = radInvOp N * confGen3 N + Complex.I • radInvOp N := by
    rw [mul_swap (radInvOp N), commOp_antisymm, commOp_K3_radInvOp]; module
  have h0 : commOp K (radOp N * radInvOp N) = 0 := by rw [radOp_mul_radInvOp, commOp_one_right]
  rw [commOp_mul_right, hKr, smul_mul_assoc] at h0
  have hKri : commOp K (radInvOp N) = Complex.I • (radInvOp N * radInvOp N * confGen3 N) -
      radInvOp N * radInvOp N := by
    have h1 := congrArg (radInvOp N * ·) (eq_neg_of_add_eq_zero_right h0)
    rw [← mul_assoc, radInvOp_mul_radOp, one_mul, mul_neg, mul_smul_comm, neg_smul, neg_neg, hK3ri,
      mul_add, mul_smul_comm, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
      ← sub_eq_add_neg] at h1
    simpa only [mul_assoc] using h1
  have hpi_ri : dunklMomOp g i * radInvOp N =
      radInvOp N * dunklMomOp g i + Complex.I • (coordOp i * radPowOp N (-3)) := by
    rw [mul_swap (radInvOp N), commOp_antisymm, commOp_dunklMomOp_radInvOp, sub_neg_eq_add]
  have hr_ri3 : radOp N * (coordOp i * radPowOp N (-3)) = coordOp i * radInvOp N * radInvOp N := by
    rw [← mul_assoc, commOp_eq_zero_iff.mp (commOp_radOp_coordOp i), mul_assoc,
      radOp_eq_radPowOp_one, radInvOp_eq_radPowOp_neg_one, mul_assoc (coordOp i), radPowOp_mul,
      radPowOp_mul]; congr 2; norm_num
  rw [commOp_mul_right, hKx, hKri, smul_mul_assoc, mul_assoc (radOp N), hpi_ri, mul_add,
    mul_smul_comm, ← mul_assoc (radOp N), radOp_mul_radInvOp, one_mul, hr_ri3, smul_add,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, mul_sub, mul_smul_comm,
    ← mul_assoc (coordOp i), ← mul_assoc (coordOp i)]; module

/-- `[K_1, x_i / r] = -i π_i + i (x_i / r^2) K_3` (`\eqref{comKsxr}`,
`dynCoul-archiv-final.tex:1421`). -/
theorem commOp_confGen1_coordDivRad {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen1 N g) (coordOp i * radInvOp N) = (-Complex.I) • dunklMomOp g i +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N) :=
  commOp_confGen_coordDivRad_aux _ g i (commOp_confGen1_radOp N g)
    (by rw [commOp_confGen1_coordOp, dynGamma_def])
/-- `[K_2, x_i / r] = -i π_i + i (x_i / r^2) K_3` (`\eqref{comKsxr}`,
`dynCoul-archiv-final.tex:1421`). -/
theorem commOp_confGen2_coordDivRad {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen2 N g) (coordOp i * radInvOp N) = (-Complex.I) • dunklMomOp g i +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N) :=
  commOp_confGen_coordDivRad_aux _ g i (commOp_confGen2_radOp N g)
    (by rw [commOp_confGen2_coordOp, dynGamma_def])

private theorem commOp_confGen_dunklMomOp_aux {N : ℕ} (K : Op N) (g : ℝ) (σ : Fin 2) (i : Fin N)
    (hK : K = radOp N * bOp N g σ) :
    commOp K (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * K) := by
  rw [hK, commOp_mul_left, commOp_bOp_dunklMomOp, mul_zero, zero_add,
    commOp_antisymm (radOp N), commOp_dunklMomOp_radOp, neg_smul, neg_neg, smul_mul_assoc]
  congr 1; simp only [mul_assoc]; rw [← mul_assoc (radInvOp N) (radOp N), radInvOp_mul_radOp,
    one_mul]

/-- `[K_1, π_i] = i (x_i / r^2) K_1` (`\eqref{comKsxr}`, `dynCoul-archiv-final.tex:1423`). -/
theorem commOp_confGen1_dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) : commOp (confGen1 N g)
    (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen1 N g) :=
  commOp_confGen_dunklMomOp_aux _ g 0 i (by rw [bOp_zero, ← mul_assoc, radOp_mul_radInvOp, one_mul])
/-- `[K_2, π_i] = i (x_i / r^2) K_2` (`\eqref{comKsxr}`, `dynCoul-archiv-final.tex:1423`). -/
theorem commOp_confGen2_dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) : commOp (confGen2 N g)
    (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen2 N g) :=
  commOp_confGen_dunklMomOp_aux _ g 1 i (by rw [bOp_one, ← mul_assoc, radOp_mul_radInvOp, one_mul])

/-- `[K_1, \Gamma_i] = i A_{2i}` (`\eqref{comKsAG}`, `dynCoul-archiv-final.tex:649`). -/
theorem commOp_confGen1_dynGamma {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen1 N g) (dynGamma g i) = Complex.I • dynVec2 g i := by
  rw [dynGamma_def, commOp_mul_right, commOp_confGen1_radOp, commOp_confGen1_dunklMomOp,
    smul_mul_assoc, mul_smul_comm, ← mul_assoc (radOp N), ← mul_assoc (radOp N),
    ← mul_assoc (radOp N), commOp_eq_zero_iff.mp (commOp_radOp_coordOp i), mul_assoc (coordOp i),
    radOp_mul_radInvOp, mul_one, dynVec2_def]; module
/-- `[K_2, \Gamma_i] = i A_{1i}` (`\eqref{comKsAG}`, `dynCoul-archiv-final.tex:649`). -/
theorem commOp_confGen2_dynGamma {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen2 N g) (dynGamma g i) = Complex.I • dynVec1 g i := by
  rw [dynGamma_def, commOp_mul_right, commOp_confGen2_radOp, commOp_confGen2_dunklMomOp,
    smul_mul_assoc, mul_smul_comm, ← mul_assoc (radOp N), ← mul_assoc (radOp N),
    ← mul_assoc (radOp N), commOp_eq_zero_iff.mp (commOp_radOp_coordOp i), mul_assoc (coordOp i),
    radOp_mul_radInvOp, mul_one, dynVec1_def]; module

/-- `[K_3, A_{1i}] = i A_{2i}` (`\eqref{comK3AG}`, `dynCoul-archiv-final.tex:652`). -/
theorem commOp_confGen3_dynVec1 {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen3 N) (dynVec1 g i) = Complex.I • dynVec2 g i := by
  rw [dynVec1_eq_bOp, dynVec2_eq_bOp, commOp_sub_right, commOp_mul_right, commOp_K3_coordOp,
    commOp_K3_bOp, commOp_mul_right, commOp_self, zero_mul, zero_add, commOp_K3_dunklMomOp,
    bOp_zero_eq, bOp_one_eq]; simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_add, mul_one]
  module
/-- `[K_3, A_{2i}] = i A_{1i}` (`\eqref{comK3AG}`, `dynCoul-archiv-final.tex:652`). -/
theorem commOp_confGen3_dynVec2 {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen3 N) (dynVec2 g i) = Complex.I • dynVec1 g i := by
  rw [dynVec2_eq_bOp, dynVec1_eq_bOp, commOp_sub_right, commOp_mul_right, commOp_K3_coordOp,
    commOp_K3_bOp, commOp_mul_right, commOp_self, zero_mul, zero_add, commOp_K3_dunklMomOp,
    bOp_zero_eq, bOp_one_eq]; simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_add, mul_one]
  module
/-- `[K_3, \Gamma_i] = 0` (`\eqref{comK3AG}`, `dynCoul-archiv-final.tex:654`). -/
theorem commOp_confGen3_dynGamma {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen3 N) (dynGamma g i) = 0 := by
  rw [dynGamma_def, commOp_mul_right, commOp_K3_radOp, commOp_K3_dunklMomOp, smul_mul_assoc,
    mul_smul_comm]; module

private theorem commOp_confGen_dynVec_aux {N : ℕ} (g : ℝ) (i : Fin N) (K₁ K₂ K' : Op N)
    (hK₁K₃ : commOp K₁ (confGen3 N) = (-Complex.I) • K₂)
    (hK₁xr : commOp K₁ (coordOp i * radInvOp N) = (-Complex.I) • dunklMomOp g i +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N))
    (hK₁p : commOp K₁ (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * K₁))
    (hK'p : commOp K' (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * K')) :
    commOp K₁ (coordOp i * radInvOp N * K' - confGen3 N * dunklMomOp g i) =
      coordOp i * radInvOp N * commOp K₁ K' + Complex.I • ((K₂ - K') * dunklMomOp g i) +
      coordOp i * radInvOp N * radInvOp N * (K₁ - K') +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N * (K' - K₁)) := by
  let X : Op N := coordOp i * radInvOp N * radInvOp N
  have hK3X : confGen3 N * X = X * confGen3 N + Complex.I • X := by
    rw [mul_swap X, commOp_antisymm]; dsimp [X]; simp only [commOp_mul_right, commOp_K3_coordOp,
      commOp_K3_radInvOp, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]; module
  have hK3XK₁ : confGen3 N * (X * K₁) = X * (confGen3 N * K₁) + Complex.I • (X * K₁) := by
    rw [← mul_assoc, hK3X, add_mul, smul_mul_assoc, mul_assoc]
  have hpi : dunklMomOp g i * K' = K' * dunklMomOp g i - Complex.I • (X * K') := by
    rw [mul_swap K', hK'p]
  rw [commOp_sub_right, commOp_mul_right _ (coordOp i * radInvOp N), hK₁xr,
    commOp_mul_right _ (confGen3 N), hK₁K₃, hK₁p, add_mul, smul_mul_assoc, hpi, mul_smul_comm,
    hK3XK₁]
  change _ = coordOp i * radInvOp N * commOp K₁ K' + Complex.I • ((K₂ - K') * dunklMomOp g i) +
    X * (K₁ - K') + Complex.I • (X * confGen3 N * (K' - K₁))
  simp only [mul_sub, sub_mul, smul_mul_assoc, smul_add, smul_sub, smul_smul, neg_smul, neg_mul,
    mul_assoc, Complex.I_mul_I]; module

private theorem commOp_confGen_dynVec_diag {N : ℕ} (g : ℝ) (i : Fin N) (K₁ K₂ : Op N) (c : ℂ)
    (hsub : K₁ - K₂ = c • radOp N) (hcomm : commOp K₁ K₂ = (c * Complex.I) • confGen3 N)
    (h13 : commOp K₁ (confGen3 N) = (-Complex.I) • K₂)
    (h1xr : commOp K₁ (coordOp i * radInvOp N) = (-Complex.I) • dunklMomOp g i +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N))
    (h1p : commOp K₁ (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * K₁))
    (h2p : commOp K₂ (dunklMomOp g i) = Complex.I • (coordOp i * radInvOp N * radInvOp N * K₂)) :
    commOp K₁ (coordOp i * radInvOp N * K₂ - confGen3 N * dunklMomOp g i) = 0 := by
  have hK3r : confGen3 N * radOp N = radOp N * confGen3 N - Complex.I • radOp N := by
    rw [mul_swap (radOp N), commOp_antisymm, commOp_K3_radOp]; module
  have hsub2 : K₂ - K₁ = (-c) • radOp N := by rw [← neg_sub, hsub, neg_smul]
  have hXr : (coordOp i * radInvOp N * radInvOp N) * radOp N = coordOp i * radInvOp N := by
    rw [mul_assoc (coordOp i * radInvOp N), radInvOp_mul_radOp, mul_one]
  have hXK3r : (coordOp i * radInvOp N * radInvOp N) * confGen3 N * radOp N =
      coordOp i * radInvOp N * confGen3 N - Complex.I • (coordOp i * radInvOp N) := by
    rw [mul_assoc _ (confGen3 N), hK3r, mul_sub, mul_smul_comm, ← mul_assoc _ (radOp N), hXr]
  have hIc : Complex.I * (-c * Complex.I) = c := by
    rw [mul_comm (-c), ← mul_assoc, Complex.I_mul_I]; ring
  rw [commOp_confGen_dynVec_aux g i K₁ K₂ K₂ h13 h1xr h1p h2p, hcomm, sub_self, zero_mul, smul_zero,
    add_zero, hsub, hsub2]; simp only [mul_smul_comm]; rw [hXr, hXK3r]
  simp only [smul_sub, smul_smul, hIc]; module

/-- `[K_1, A_{1i}] = 0` (`\eqref{comKsAG}`, `dynCoul-archiv-final.tex:647`). -/
theorem commOp_confGen1_dynVec1 {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen1 N g) (dynVec1 g i) = 0 := by
  rw [dynVec1_def]; exact commOp_confGen_dynVec_diag g i _ _ 1
    (by rw [confGen1_sub_confGen2, one_smul]) (by rw [commOp_confGen1_confGen2, one_mul])
    (by rw [commOp_antisymm, commOp_confGen3_confGen1, neg_smul]) (commOp_confGen1_coordDivRad g i)
    (commOp_confGen1_dunklMomOp g i) (commOp_confGen2_dunklMomOp g i)
/-- `[K_2, A_{2i}] = 0` (`\eqref{comKsAG}`, `dynCoul-archiv-final.tex:647`). -/
theorem commOp_confGen2_dynVec2 {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen2 N g) (dynVec2 g i) = 0 := by
  rw [dynVec2_def]; exact commOp_confGen_dynVec_diag g i _ _ (-1)
    (by rw [← neg_sub, confGen1_sub_confGen2, neg_one_smul])
    (by rw [commOp_antisymm, commOp_confGen1_confGen2, neg_one_mul, ← neg_smul])
    (commOp_confGen2_confGen3 N g) (commOp_confGen2_coordDivRad g i)
    (commOp_confGen2_dunklMomOp g i) (commOp_confGen1_dunklMomOp g i)
/-- `[K_1, A_{2i}] = -i \Gamma_i` (`\eqref{comKsAG}`, `dynCoul-archiv-final.tex:647`). -/
theorem commOp_confGen1_dynVec2 {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen1 N g) (dynVec2 g i) = (-Complex.I) • dynGamma g i := by
  rw [dynVec2_def, commOp_confGen_dynVec_aux g i (confGen1 N g) (confGen2 N g) (confGen1 N g)
    (by rw [commOp_antisymm, commOp_confGen3_confGen1, neg_smul]) (commOp_confGen1_coordDivRad g i)
    (commOp_confGen1_dunklMomOp g i) (commOp_confGen1_dunklMomOp g i), commOp_self]
  simp only [sub_self, mul_zero, smul_zero, add_zero, zero_add]
  rw [show confGen2 N g - confGen1 N g = -radOp N by rw [← neg_sub, confGen1_sub_confGen2],
    neg_mul, smul_neg, dynGamma_def, neg_smul]
/-- `[K_2, A_{1i}] = i \Gamma_i` (`\eqref{comKsAG}`, `dynCoul-archiv-final.tex:647`). -/
theorem commOp_confGen2_dynVec1 {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (confGen2 N g) (dynVec1 g i) = Complex.I • dynGamma g i := by
  rw [dynVec1_def, commOp_confGen_dynVec_aux g i (confGen2 N g) (confGen1 N g) (confGen2 N g)
    (commOp_confGen2_confGen3 N g) (commOp_confGen2_coordDivRad g i)
    (commOp_confGen2_dunklMomOp g i) (commOp_confGen2_dunklMomOp g i), commOp_self]
  simp only [sub_self, mul_zero, smul_zero, add_zero, zero_add]
  rw [confGen1_sub_confGen2, dynGamma_def]

/-- Unified conformal-dynamical bracket `[K_\alpha, A_{\beta i}] = -i \sum_\gamma
\epsilon_{\alpha\beta\gamma} \eta_{\gamma\gamma} A_{\gamma i}` (`\eqref{comKA}`). -/
theorem commOp_confGen_dynVec {N : ℕ} (g : ℝ) (α β : Fin 3) (i : Fin N) :
    commOp (confGen N g α) (dynVec g β i) =
      (-Complex.I) • ∑ γ : Fin 3, (leviCivita3 α β γ * minkowskiEta γ) • dynVec g γ i := by
  rcases fin3_eq α with rfl | rfl | rfl <;> rcases fin3_eq β with rfl | rfl | rfl <;>
    simp [leviCivita3_def, commOp_neg_right, commOp_confGen1_dynVec1, commOp_confGen1_dynVec2,
      commOp_confGen1_dynGamma, commOp_confGen2_dynVec1, commOp_confGen2_dynVec2,
      commOp_confGen2_dynGamma, commOp_confGen3_dynVec1, commOp_confGen3_dynVec2,
      commOp_confGen3_dynGamma]

private theorem commOp_dynVec_sigma {N : ℕ} (g : ℝ) (σ₁ σ₂ : Fin 2) (i j : Fin N) :
    commOp (coordOp i * bOp N g σ₁ - confGen3 N * dunklMomOp g i)
        (coordOp j * bOp N g σ₂ - confGen3 N * dunklMomOp g j) =
      Complex.I • ((coordOp i * dunklMomOp g j - coordOp j * dunklMomOp g i) *
        (bOp N g (1 - σ₁) - bOp N g σ₂) -
        confGen3 N * (bOp N g σ₁ - bOp N g σ₂) * exchangeMatOp g i j) := by
  have hK3p (k : Fin N) : dunklMomOp g k * confGen3 N =
      confGen3 N * dunklMomOp g k - Complex.I • dunklMomOp g k := by
    rw [mul_swap (confGen3 N), commOp_K3_dunklMomOp]
  have h33 : commOp (confGen3 N * dunklMomOp g i) (confGen3 N * dunklMomOp g j) = 0 := by
    rw [commOp_def, mul_assoc (confGen3 N), ← mul_assoc (dunklMomOp g i), hK3p,
      mul_assoc (confGen3 N), ← mul_assoc (dunklMomOp g j), hK3p]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc,
      commOp_eq_zero_iff.mp (commOp_dunklMomOp g i j)]; module
  have h01 : commOp (bOp N g 0) (bOp N g 1) = 0 := by
    rw [bOp_zero_eq, bOp_one_eq, commOp_smul_left, commOp_smul_right, commOp_add_left,
      commOp_sub_right, commOp_self, commOp_one_left, commOp_one_right]; simp
  have hb0 : commOp (bOp N g σ₁) (bOp N g σ₂) = 0 := by
    rcases fin2_eq σ₁ with rfl | rfl <;> rcases fin2_eq σ₂ with rfl | rfl <;>
      first | exact commOp_self _ | exact h01 | rw [commOp_antisymm, h01, neg_zero]
  have h11 : commOp (coordOp i * bOp N g σ₁) (coordOp j * bOp N g σ₂) = (-Complex.I) •
      (coordOp i * dunklMomOp g j * bOp N g σ₂ - coordOp j * dunklMomOp g i * bOp N g σ₁) := by
    rw [commOp_mul_left, commOp_mul_right, commOp_mul_right, coordOp_comm, hb0, mul_zero,
      zero_mul, add_zero, zero_add, commOp_antisymm (coordOp i) (bOp N g σ₂), commOp_bOp_coordOp,
      commOp_bOp_coordOp]; simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  have h31 (σ : Fin 2) (a b : Fin N) :
      commOp (confGen3 N * dunklMomOp g b) (coordOp a * bOp N g σ) =
        Complex.I • (coordOp a * dunklMomOp g b * bOp N g (1 - σ)) -
          Complex.I • (confGen3 N * bOp N g σ * exchangeMatOp g a b) := by
    have hK3x : commOp (confGen3 N) (coordOp a * bOp N g σ) =
        Complex.I • (coordOp a * bOp N g (1 - σ)) := by
      rw [commOp_mul_right, commOp_K3_coordOp, commOp_K3_bOp, smul_mul_assoc, mul_smul_comm]
      rcases fin2_eq σ with rfl | rfl <;>
        [rw [show (1 - 0 : Fin 2) = 1 by decide, bOp_zero_eq, bOp_one_eq];
          rw [show (1 - 1 : Fin 2) = 0 by decide, bOp_zero_eq, bOp_one_eq]] <;>
        (simp only [mul_add, mul_sub, mul_one, mul_smul_comm, smul_add, smul_sub, smul_smul]
         module)
    rw [commOp_mul_left, commOp_mul_right, commOp_dunklMomOp_coordOp, exchangeMatOp_symm g b a,
      commOp_antisymm (dunklMomOp g b), commOp_bOp_dunklMomOp, neg_zero, mul_zero, add_zero, hK3x,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_assoc (coordOp a),
      commOp_eq_zero_iff.mp (commOp_bOp_dunklMomOp g _ b), ← mul_assoc (coordOp a),
      mul_assoc (confGen3 N), commOp_eq_zero_iff.mp (commOp_bOp_exchangeMatOp g σ a b),
      ← mul_assoc (confGen3 N)]; module
  have hsub : bOp N g (1 - σ₂) - bOp N g σ₁ = bOp N g (1 - σ₁) - bOp N g σ₂ := by
    rcases fin2_eq σ₁ with rfl | rfl <;> rcases fin2_eq σ₂ with rfl | rfl <;>
      first | rfl | (rw [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide,
        bOp_zero_eq, bOp_one_eq]; module)
  rw [commOp_sub_left, commOp_sub_right, commOp_sub_right,
    commOp_antisymm (coordOp i * bOp N g σ₁) (confGen3 N * dunklMomOp g j),
    h11, h31 σ₂ j i, h31 σ₁ i j, h33, exchangeMatOp_symm g j i]
  have h2 : coordOp j * dunklMomOp g i * bOp N g σ₁ - coordOp j * dunklMomOp g i * bOp N g (1 - σ₂)
      = coordOp j * dunklMomOp g i * bOp N g σ₂ - coordOp j * dunklMomOp g i * bOp N g (1 - σ₁) :=
    by rw [← mul_sub, ← neg_sub (bOp N g (1 - σ₂)), hsub, neg_sub, mul_sub]
  rw [neg_smul, ← smul_neg, sub_zero]; simp only [mul_sub, sub_mul, ← smul_neg, ← smul_sub]
  congr 1; rw [show ∀ a b c d e f : Op N, -(a - b) - -(c - d) - (e - f) =
    (c - a) + (b - e) - (d - f) by intros; abel, h2]; abel

/-- `[A_{1i}, A_{1j}] = i L_{ij}` (`\eqref{comAsAs}`, `dynCoul-archiv-final.tex:678`). -/
theorem commOp_dynVec1_dynVec1 {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dynVec1 g i) (dynVec1 g j) = Complex.I • dunklAngMomOp g i j := by
  rw [dynVec1_eq_bOp, dynVec1_eq_bOp, commOp_dynVec_sigma]
  rw [show bOp N g (1 - 1) - bOp N g 1 = 1 by
    rw [show (1 - 1 : Fin 2) = 0 by decide, bOp_zero_eq, bOp_one_eq]; module,
    sub_self, mul_zero, zero_mul, sub_zero, mul_one, dunklAngMomOp_def]
/-- `[A_{2i}, A_{2j}] = -i L_{ij}` (`\eqref{comAsAs}`, `dynCoul-archiv-final.tex:678`). -/
theorem commOp_dynVec2_dynVec2 {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dynVec2 g i) (dynVec2 g j) = (-Complex.I) • dunklAngMomOp g i j := by
  rw [dynVec2_eq_bOp, dynVec2_eq_bOp, commOp_dynVec_sigma]
  rw [show bOp N g (1 - 0) - bOp N g 0 = -1 by
    rw [show (1 - 0 : Fin 2) = 1 by decide, bOp_zero_eq, bOp_one_eq]; module,
    sub_self, mul_zero, zero_mul, sub_zero, mul_neg, mul_one, dunklAngMomOp_def, smul_neg,
    neg_smul]
/-- `[A_{1i}, A_{2j}] = i K_3 S_{ij}` (`\eqref{comAsAs}`, `dynCoul-archiv-final.tex:678`). -/
theorem commOp_dynVec1_dynVec2 {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dynVec1 g i) (dynVec2 g j) = Complex.I • (confGen3 N * exchangeMatOp g i j) := by
  rw [dynVec1_eq_bOp, dynVec2_eq_bOp, commOp_dynVec_sigma,
    show bOp N g (1 - 1) - bOp N g 0 = 0 by rw [show (1 - 1 : Fin 2) = 0 by decide, sub_self],
    show bOp N g 1 - bOp N g 0 = -1 by rw [bOp_one_eq, bOp_zero_eq]; module,
    mul_zero, zero_sub, mul_neg, mul_one, neg_mul, smul_neg, smul_neg, neg_neg]

/-- `[\Gamma_i, \Gamma_j] = -i L_{ij}` (`\eqref{comGG}`, `dynCoul-archiv-final.tex:681`). -/
theorem commOp_dynGamma_dynGamma {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dynGamma g i) (dynGamma g j) = (-Complex.I) • dunklAngMomOp g i j := by
  have hrr : commOp (radOp N) (radOp N) = 0 := commOp_self _
  rw [dynGamma_def, dynGamma_def]
  simp only [commOp_mul_left, commOp_mul_right, hrr, commOp_antisymm (radOp N) (dunklMomOp g j),
    commOp_dunklMomOp_radOp, commOp_dunklMomOp, zero_mul, mul_zero, add_zero, zero_add,
    neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, neg_smul, neg_neg]
  rw [← mul_assoc (radOp N) (coordOp i), commOp_eq_zero_iff.mp (commOp_radOp_coordOp i),
    mul_assoc (coordOp i), radOp_mul_radInvOp, mul_one, ← mul_assoc (radOp N),
    ← mul_assoc (radOp N) (coordOp j), commOp_eq_zero_iff.mp (commOp_radOp_coordOp j),
    mul_assoc (coordOp j), radOp_mul_radInvOp, mul_one, dunklAngMomOp_def]; module

private theorem commOp_dynVec_dynGamma_aux {N : ℕ} (g : ℝ) (i j : Fin N) (K : Op N)
    (hKK : commOp K (dynGamma g j) = Complex.I • (coordOp j * radInvOp N * K -
      confGen3 N * dunklMomOp g j))
    (hKc : K * exchangeMatOp g i j = exchangeMatOp g i j * K) :
    commOp (coordOp i * radInvOp N * K - confGen3 N * dunklMomOp g i) (dynGamma g j) =
      Complex.I • (K * exchangeMatOp g i j) := by
  have hpx : commOp (coordOp i) (dunklMomOp g j) = Complex.I • exchangeMatOp g i j := by
    rw [commOp_antisymm, commOp_dunklMomOp_coordOp, exchangeMatOp_symm, neg_smul, neg_neg]
  have hr_ri3 : radOp N * (coordOp j * radPowOp N (-3)) = coordOp j * radInvOp N * radInvOp N := by
    rw [← mul_assoc, commOp_eq_zero_iff.mp (commOp_radOp_coordOp j), mul_assoc,
      radOp_eq_radPowOp_one, radInvOp_eq_radPowOp_neg_one, mul_assoc (coordOp j), radPowOp_mul,
      radPowOp_mul]; congr 2; norm_num
  have hSr : radOp N * exchangeMatOp g i j = exchangeMatOp g i j * radOp N :=
    commOp_eq_zero_iff.mp (commOp_exchangeMatOp_of_permOp g _ (fun _ ↦ by rw [permOp_radOp]) i j)
  have h1 : commOp (coordOp i * radInvOp N) (dynGamma g j) =
      Complex.I • (exchangeMatOp g i j - coordOp i * coordOp j * radInvOp N * radInvOp N) := by
    rw [dynGamma_def, commOp_mul_right, commOp_mul_left, commOp_antisymm (radInvOp N) (radOp N),
      commOp_radOp_radInvOp, commOp_antisymm (coordOp i) (radOp N), commOp_radOp_coordOp]
    simp only [neg_zero, mul_zero, zero_mul, add_zero, zero_add]
    rw [commOp_mul_left, hpx, commOp_antisymm (radInvOp N), commOp_dunklMomOp_radInvOp,
      smul_mul_assoc, mul_neg, mul_smul_comm, mul_add, mul_neg, mul_smul_comm, mul_smul_comm,
      ← mul_assoc (radOp N) (exchangeMatOp g i j), hSr, mul_assoc (exchangeMatOp g i j),
      radOp_mul_radInvOp, mul_one, ← mul_assoc (radOp N) (coordOp i),
      commOp_eq_zero_iff.mp (commOp_radOp_coordOp i), mul_assoc (coordOp i),
      mul_assoc (coordOp i), hr_ri3]; simp only [← mul_assoc (coordOp i)]; module
  have h2 : commOp (confGen3 N * dunklMomOp g i) (dynGamma g j) =
      (-Complex.I) • (confGen3 N * (coordOp i * radInvOp N * dunklMomOp g j)) := by
    rw [commOp_mul_left, commOp_confGen3_dynGamma, zero_mul, add_zero, dynGamma_def,
      commOp_mul_right, commOp_dunklMomOp_radOp, commOp_dunklMomOp, mul_zero, add_zero,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hK3xr : confGen3 N * (coordOp i * radInvOp N) = coordOp i * radInvOp N * confGen3 N :=
    commOp_eq_zero_iff.mp (by rw [commOp_mul_right, commOp_K3_coordOp, commOp_K3_radInvOp,
      smul_mul_assoc, mul_smul_comm]; module)
  have hxx : coordOp i * radInvOp N * (coordOp j * radInvOp N * K) =
      coordOp i * coordOp j * radInvOp N * radInvOp N * K := by
    rw [mul_assoc (coordOp i) (radInvOp N), mul_assoc (coordOp j),
      ← mul_assoc (radInvOp N) (coordOp j), commOp_eq_zero_iff.mp (commOp_radInvOp_coordOp j)]
    simp only [mul_assoc]
  rw [commOp_sub_left, commOp_mul_left, h1, hKK, h2]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
  rw [← mul_assoc (confGen3 N) (coordOp i * radInvOp N), hK3xr, ← hKc, hxx, mul_assoc]; module

/-- `[A_{1i}, \Gamma_j] = i K_2 S_{ij}` (`\eqref{comAsG}`, `dynCoul-archiv-final.tex:684`). -/
theorem commOp_dynVec1_dynGamma {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dynVec1 g i) (dynGamma g j) = Complex.I • (confGen2 N g * exchangeMatOp g i j) := by
  rw [dynVec1_def]; exact commOp_dynVec_dynGamma_aux g i j (confGen2 N g)
    (by rw [commOp_confGen2_dynGamma, dynVec1_def])
    (commOp_eq_zero_iff.mp (by simpa using commOp_confGen_exchangeMatOp g 1 i j))
/-- `[A_{2i}, \Gamma_j] = i K_1 S_{ij}` (`\eqref{comAsG}`, `dynCoul-archiv-final.tex:684`). -/
theorem commOp_dynVec2_dynGamma {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dynVec2 g i) (dynGamma g j) = Complex.I • (confGen1 N g * exchangeMatOp g i j) := by
  rw [dynVec2_def]; exact commOp_dynVec_dynGamma_aux g i j (confGen1 N g)
    (by rw [commOp_confGen1_dynGamma, dynVec2_def])
    (commOp_eq_zero_iff.mp (by simpa using commOp_confGen_exchangeMatOp g 0 i j))

private theorem commOp_dunklAngMomOp_dynVec_aux {N : ℕ} (g : ℝ) (i j k : Fin N) (K : Op N)
    (hLK : commOp (dunklAngMomOp g i j) K = 0)
    (hKS : ∀ a b : Fin N, exchangeMatOp g a b * K = K * exchangeMatOp g a b) :
    commOp (dunklAngMomOp g i j) (coordOp k * radInvOp N * K - confGen3 N * dunklMomOp g k) =
      (-Complex.I) • ((coordOp i * radInvOp N * K - confGen3 N * dunklMomOp g i) *
        exchangeMatOp g j k - (coordOp j * radInvOp N * K - confGen3 N * dunklMomOp g j) *
        exchangeMatOp g i k) := by
  have hS_ri (a b : Fin N) : exchangeMatOp g a b * radInvOp N = radInvOp N * exchangeMatOp g a b :=
    (commOp_eq_zero_iff.mp (commOp_exchangeMatOp_of_permOp g _ (fun _ ↦ by
      rw [radInvOp_eq_radPowOp_neg_one, permOp_radPowOp]) a b)).symm
  have hL3 : commOp (dunklAngMomOp g i j) (confGen3 N) = 0 := by
    simpa only [confGen_two] using commOp_dunklAngMomOp_confGen g i j 2
  rw [commOp_sub_right, commOp_mul_right, hLK, mul_zero, add_zero, commOp_mul_right,
    commOp_dunklAngMomOp_coordOp, commOp_dunklAngMomOp_radInvOp, mul_zero, add_zero,
    commOp_mul_right, hL3, zero_mul, zero_add, commOp_dunklAngMomOp_dunklMomOp]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, hS_ri, hKS]; module

/-- `[L_{ij}, A_{1k}] = -i(A_{1i} S_{jk} - A_{1j} S_{ik})` (`\eqref{comLAs}`, repaired sign). -/
theorem commOp_dunklAngMomOp_dynVec1 {N : ℕ} (g : ℝ) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (dynVec1 g k) =
      (-Complex.I) • (dynVec1 g i * exchangeMatOp g j k - dynVec1 g j * exchangeMatOp g i k) := by
  simpa only [dynVec1_def] using commOp_dunklAngMomOp_dynVec_aux g i j k (confGen2 N g)
    (by simpa using commOp_dunklAngMomOp_confGen g i j 1)
    fun a b ↦ (commOp_eq_zero_iff.mp (by simpa using commOp_confGen_exchangeMatOp g 1 a b)).symm
/-- `[L_{ij}, A_{2k}] = -i(A_{2i} S_{jk} - A_{2j} S_{ik})` (`\eqref{comLAs}`, repaired sign). -/
theorem commOp_dunklAngMomOp_dynVec2 {N : ℕ} (g : ℝ) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (dynVec2 g k) =
      (-Complex.I) • (dynVec2 g i * exchangeMatOp g j k - dynVec2 g j * exchangeMatOp g i k) := by
  simpa only [dynVec2_def] using commOp_dunklAngMomOp_dynVec_aux g i j k (confGen1 N g)
    (by simpa using commOp_dunklAngMomOp_confGen g i j 0)
    fun a b ↦ (commOp_eq_zero_iff.mp (by simpa using commOp_confGen_exchangeMatOp g 0 a b)).symm
/-- `[L_{ij}, \Gamma_k] = -i(\Gamma_i S_{jk} - \Gamma_j S_{ik})` (`\eqref{comLAs}`, repaired). -/
theorem commOp_dunklAngMomOp_dynGamma {N : ℕ} (g : ℝ) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (dynGamma g k) = (-Complex.I) •
      (dynGamma g i * exchangeMatOp g j k - dynGamma g j * exchangeMatOp g i k) := by
  rw [dynGamma_def, commOp_mul_right, commOp_dunklAngMomOp_radOp, zero_mul, zero_add,
    commOp_dunklAngMomOp_dunklMomOp, mul_smul_comm, mul_sub]
  simp only [← mul_assoc (radOp N), ← dynGamma_def]
/-- Unified `[L_{ij}, A_{\alpha k}]` (`\eqref{comLAs}`, repaired sign). -/
theorem commOp_dunklAngMomOp_dynVec {N : ℕ} (g : ℝ) (α : Fin 3) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (dynVec g α k) = (-Complex.I) •
      (dynVec g α i * exchangeMatOp g j k - dynVec g α j * exchangeMatOp g i k) := by
  rcases fin3_eq α with rfl | rfl | rfl
  · exact commOp_dunklAngMomOp_dynVec1 g i j k
  · exact commOp_dunklAngMomOp_dynVec2 g i j k
  · rw [dynVec_two, dynVec_two, dynVec_two, commOp_neg_right, commOp_dunklAngMomOp_dynGamma,
      ← smul_neg]; congr 1; simp only [neg_mul]; abel

end

end Papers.arxiv_2603_21325

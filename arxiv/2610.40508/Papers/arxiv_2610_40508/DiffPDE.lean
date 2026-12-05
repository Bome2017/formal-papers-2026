module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2610_40508.DiffSmooth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Solving the Smooth Operator PDE System on $\mathbb{H}^n$

Formalizes Subsection 4.2 (`\label{lemB}` and `\label{cor:Keps}`) of Section 4 of
R. Lakshmi Lavanya, *Differentiation and Shift Property Characterisations of the Group Fourier
Transform on the Heisenberg Group* (`arXiv:2610.40508`): recovering the central $t$-dependence
from the bracket $[X_j, Y_j] = -\partial_t$, differentiating the right-inverse product
$\rho(z)\pi_\lambda(z)^{-1}$, solving the smooth PDE system, and specializing to $K_\varepsilon$.

## Main declarations

- `schrodingerSchwartz`, `schrodingerSchwartz_apply`, `schwartzToL2_schrodingerSchwartz`: action of
  $\pi_\lambda(g)$ on $\mathcal{S}(\mathbb{R}^n)$ compatible with `schwartzToL2`.
- `eq_comp_schrodingerRep_of_smooth_pde`: solution of the smooth operator PDE system
  (`\label{lemB}`).
- `smoothKernelOp_eq_comp_schrodingerRep_of_weak`, `smoothKernelOp_eq_comp_schrodingerRep`:
  factorization $K_\varepsilon(g) = K_\varepsilon(1)\pi_\lambda(g)$ (`\label{cor:Keps}`).

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 4, Subsection 4.2
  (lines 609--725).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_40508

/-! ### Solving the Smooth PDE System (`\label{lemB}`) and Corollary `\label{cor:Keps}` -/

section SmoothPDE

variable {n : ℕ}

private lemma l2Pairing_ext_local {A B : L2Rn n →L[ℂ] L2Rn n}
    (h : ∀ φ ψ : L2Rn n, l2Pairing (A φ) ψ = l2Pairing (B φ) ψ) : A = B := by
  ext1 φ; refine ext_inner_left ℂ fun ψ ↦ ?_; rw [← l2Pairing_def, ← l2Pairing_def, h φ ψ]

private lemma l2Pairing_ext_schwartz_local {A B : L2Rn n →L[ℂ] L2Rn n}
    (h : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      l2Pairing (A (schwartzToL2 n φ)) ψ = l2Pairing (B (schwartzToL2 n φ)) ψ) : A = B :=
  l2Pairing_ext_local fun φ ψ ↦ (denseRange_schwartzToL2 n).induction_on φ
    (isClosed_eq ((continuous_const.inner (A.continuous)).comp continuous_id)
      ((continuous_const.inner (B.continuous)).comp continuous_id)) fun u ↦ h u ψ

private lemma hasTemperateGrowth_schrodingerPhase (lam : ℝ) (g : HeisenbergHn n) :
    (schrodingerPhase n lam g).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := lam • innerSL ℝ (horizReVec n g.horiz)
  have heq : schrodingerPhase n lam g = (fun x : ℝ ↦ Complex.exp (x * Complex.I)) ∘
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ L ξ + lam * (g.vert +
        (1 / 2 : ℝ) * ⟪horizReVec n g.horiz, horizImVec n g.horiz⟫_ℝ)) := funext fun ξ ↦ by
    rw [schrodingerPhase_def]
    simp only [Function.comp_apply, L, smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; push_cast; ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (L.hasTemperateGrowth.add (by fun_prop))

/-- Action of $\pi_\lambda(g)$ on Schwartz space $\mathcal{S}(\mathbb{R}^n)$. -/
def schrodingerSchwartz (n : ℕ) (lam : ℝ) (g : HeisenbergHn n) (φ : SchwartzRn n) :
    SchwartzRn n :=
  SchwartzMap.smulLeftCLM ℂ (schrodingerPhase n lam g)
    (SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1)
      (by fun_prop : Function.HasTemperateGrowth (fun ξ ↦ ξ + horizImVec n g.horiz))
      (Isometry.antilipschitzWith (isometry_add_right (horizImVec n g.horiz))) φ)

@[simp] theorem schrodingerSchwartz_apply (lam : ℝ) (g : HeisenbergHn n) (φ : SchwartzRn n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerSchwartz n lam g φ ξ = schrodingerFun n lam g φ ξ := by
  rw [schrodingerSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_schrodingerPhase lam g), SchwartzMap.compCLMOfAntilipschitz_apply]
  rfl

theorem schwartzToL2_schrodingerSchwartz (lam : ℝ) (g : HeisenbergHn n) (φ : SchwartzRn n) :
    schwartzToL2 n (schrodingerSchwartz n lam g φ) =
      schrodingerRep n lam g (schwartzToL2 n φ) := by
  apply Lp.ext
  filter_upwards [coeFn_schwartzToL2 (schrodingerSchwartz n lam g φ),
    coeFn_schrodingerRep_schwartzToL2 lam g φ] with ξ h1 h2
  rw [h1, h2, schrodingerSchwartz_apply]

private lemma opQ_schrodingerSchwartz_inv (lam : ℝ) (z : EuclideanSpace ℂ (Fin n))
    (j : Fin n) (φ : SchwartzRn n) :
    opQ j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ) =
      schrodingerSchwartz n lam ⟨-z, 0⟩ (opQ j φ) +
        ((z j).im : ℂ) • schrodingerSchwartz n lam ⟨-z, 0⟩ φ := by
  ext ξ
  simp only [opQ_apply, add_apply, smul_apply, smul_eq_mul,
    schrodingerSchwartz_apply, schrodingerFun_def]
  have him : horizImVec n (-z) j = -(z j).im := by simp
  change (ξ j : ℂ) * (schrodingerPhase n lam ⟨-z, 0⟩ ξ * φ (ξ + horizImVec n (-z))) =
    schrodingerPhase n lam ⟨-z, 0⟩ ξ *
      (((ξ + horizImVec n (-z)) j : ℂ) * φ (ξ + horizImVec n (-z))) +
    ((z j).im : ℂ) * (schrodingerPhase n lam ⟨-z, 0⟩ ξ * φ (ξ + horizImVec n (-z)))
  simp only [PiLp.add_apply, him, Complex.ofReal_add, Complex.ofReal_neg]
  ring

private lemma opP_schrodingerSchwartz_inv (lam : ℝ) (z : EuclideanSpace ℂ (Fin n))
    (j : Fin n) (φ : SchwartzRn n) :
    opP j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ) =
      schrodingerSchwartz n lam ⟨-z, 0⟩ (opP j φ) -
        (Complex.I * lam * ((z j).re : ℂ)) • schrodingerSchwartz n lam ⟨-z, 0⟩ φ := by
  ext ξ
  simp only [opP_apply, sub_apply, smul_apply, smul_eq_mul,
    schrodingerSchwartz_apply, schrodingerFun_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  let p : EuclideanSpace ℝ (Fin n) → ℂ := schrodingerPhase n lam ⟨-z, 0⟩
  let q : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦ φ (η + horizImVec n (-z))
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (lam : ℝ) • innerSL ℝ (horizReVec n (-z))
  let g_fn : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦ Complex.I * ((L η : ℂ) +
    lam * (0 + (1 / 2 : ℝ) * ⟪horizReVec n (-z), horizImVec n (-z)⟫_ℝ))
  have hg : HasFDerivAt g_fn (Complex.I • Complex.ofRealCLM.comp L) ξ := by
    have hL : HasFDerivAt (fun η ↦ (L η : ℂ)) (Complex.ofRealCLM.comp L) ξ :=
      Complex.ofRealCLM.hasFDerivAt.comp ξ L.hasFDerivAt
    simpa [g_fn] using (hL.add_const _).const_mul Complex.I
  have hp_g : p = Complex.exp ∘ g_fn := funext fun η ↦ by
    simp only [Function.comp_apply, g_fn, p, L, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [schrodingerPhase_def]
    congr 1; push_cast; ring
  have hp_deriv : HasFDerivAt p ((Complex.I * p ξ) • Complex.ofRealCLM.comp L) ξ := by
    rw [hp_g]
    convert (Complex.hasDerivAt_exp (g_fn ξ)).comp_hasFDerivAt ξ hg using 1
    ext v; simp [g_fn]; ring
  have hq_deriv : HasFDerivAt q (fderiv ℝ (⇑φ) (ξ + horizImVec n (-z))) ξ := by
    have hφ := (φ.hasFDerivAt (ξ + horizImVec n (-z))).comp ξ
      ((hasFDerivAt_id ξ).add_const (horizImVec n (-z)))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hφ
  have hmul : HasFDerivAt (fun η ↦ schrodingerSchwartz n lam ⟨-z, 0⟩ φ η)
      (p ξ • fderiv ℝ (⇑φ) (ξ + horizImVec n (-z)) +
        q ξ • ((Complex.I * p ξ) • Complex.ofRealCLM.comp L)) ξ := by
    have heq : (fun η ↦ schrodingerSchwartz n lam ⟨-z, 0⟩ φ η) = fun η ↦ p η * q η :=
      funext fun η ↦ by simp [p, q, schrodingerSchwartz_apply, schrodingerFun_def]
    rw [heq]
    exact hp_deriv.mul hq_deriv
  rw [hmul.fderiv]
  have hLe : L e = -(lam * (z j).re) := by
    simp only [L, e, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [horizReVec_apply]
  change p ξ * fderiv ℝ (⇑φ) (ξ + horizImVec n (-z)) e +
      q ξ * (Complex.I * p ξ * (L e : ℂ)) =
    p ξ * fderiv ℝ (⇑φ) (ξ + horizImVec n (-z)) e -
      Complex.I * (lam : ℂ) * ((z j).re : ℂ) * (p ξ * q ξ)
  rw [hLe]; push_cast; ring

private lemma pde_vert_factor {n : ℕ} [NeZero n] (lam : ℝ)
    {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (hR_X : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecX j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n (opQ j φ))) ψ)
    (hR_Y : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecY j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        l2Pairing (R g (schwartzToL2 n (opP j φ))) ψ) :
    (∀ (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecT (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n φ)) ψ) ∧
    (∀ (z : EuclideanSpace ℂ (Fin n)) (t : ℝ),
      R ⟨z, t⟩ = Complex.exp (Complex.I * lam * t) • R ⟨z, 0⟩) := by
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hrawT : ∀ (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecT (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n φ)) ψ := fun φ ψ g ↦ by
    let F : HeisenbergHn n → ℂ := fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ
    have hF_C2 : ContDiff ℝ 2 (F ∘ (HeisenbergHn.toProd n).symm) :=
      (hR_smooth φ ψ).of_le (by norm_num)
    have hcomm := rawVecX_rawVecY_comm j₀ j₀ hF_C2 g
    simp only [↓reduceIte] at hcomm
    have hY_fn : rawVecY j₀ F = fun h ↦ l2Pairing (R h (schwartzToL2 n (opP j₀ φ))) ψ :=
      funext (hR_Y j₀ φ ψ)
    have hX_fn : rawVecX j₀ F = fun h ↦
        (Complex.I * lam) * l2Pairing (R h (schwartzToL2 n (opQ j₀ φ))) ψ :=
      funext (hR_X j₀ φ ψ)
    have hXY : rawVecX j₀ (rawVecY j₀ F) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n (opQ j₀ (opP j₀ φ)))) ψ := by
      rw [hY_fn]; exact hR_X j₀ (opP j₀ φ) ψ g
    have hYX : rawVecY j₀ (rawVecX j₀ F) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n (opP j₀ (opQ j₀ φ)))) ψ := by
      rw [hX_fn, rawVecY_def]
      have hd : DifferentiableAt ℝ (fun r : ℝ ↦
          l2Pairing (R (g * HeisenbergHn.horizIm j₀ r) (schwartzToL2 n (opQ j₀ φ))) ψ) 0 := by
        let G : EuclideanSpace ℂ (Fin n) × ℝ → ℂ := fun zt ↦
          l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n (opQ j₀ φ))) ψ
        have hcomp : DifferentiableAt ℝ G
            (HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j₀ 0)) :=
          ((hR_smooth (opQ j₀ φ) ψ).differentiable (by norm_num)).differentiableAt
        have hd_arg : DifferentiableAt ℝ
            (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j₀ r)) 0 := by
          rw [show (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j₀ r)) = fun r ↦
              (g.horiz + r • EuclideanSpace.single j₀ Complex.I,
                g.vert - (1 / 2 : ℝ) * r * (g.horiz j₀).re) from funext fun r ↦ by
            ext <;> simp [HeisenbergHn.mul_horizIm, sub_eq_add_neg]]
          fun_prop
        have hcomp' : DifferentiableAt ℝ (fun r : ℝ ↦
            G (HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j₀ r))) 0 :=
          DifferentiableAt.comp (g := G) (0 : ℝ) hcomp hd_arg
        exact hcomp'.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      change deriv (fun r : ℝ ↦ (Complex.I * (lam : ℂ)) *
        l2Pairing (R (g * HeisenbergHn.horizIm j₀ r) (schwartzToL2 n (opQ j₀ φ))) ψ) 0 = _
      rw [deriv_const_mul _ hd]
      change (Complex.I * (lam : ℂ)) * rawVecY j₀
        (fun h ↦ l2Pairing (R h (schwartzToL2 n (opQ j₀ φ))) ψ) g = _
      rw [hR_Y j₀ (opQ j₀ φ) ψ g]
    rw [hXY, hYX, ← mul_sub] at hcomm
    have hsub : l2Pairing (R g (schwartzToL2 n (opQ j₀ (opP j₀ φ)))) ψ -
        l2Pairing (R g (schwartzToL2 n (opP j₀ (opQ j₀ φ)))) ψ =
        -l2Pairing (R g (schwartzToL2 n φ)) ψ := by
      rw [← l2Pairing_sub_left, ← map_sub, ← map_sub, opQ_opP_comm_self, map_neg, map_neg,
        l2Pairing_def, inner_neg_right, l2Pairing_def]
    rw [hsub] at hcomm
    calc rawVecT F g = -(-rawVecT F g) := by ring
      _ = -((Complex.I * lam) * -l2Pairing (R g (schwartzToL2 n φ)) ψ) := by rw [← hcomm]
      _ = (Complex.I * lam) * F g := by ring
  refine ⟨hrawT, fun z t ↦ l2Pairing_ext_schwartz_local fun φ ψ ↦ ?_⟩
  rw [show ((Complex.exp (Complex.I * lam * t) • R ⟨z, 0⟩) (schwartzToL2 n φ)) =
    Complex.exp (Complex.I * lam * t) • (R ⟨z, 0⟩ (schwartzToL2 n φ)) from rfl,
    l2Pairing_smul_left]
  let γ : ℝ → ℂ := fun s ↦ l2Pairing (R ⟨z, s⟩ (schwartzToL2 n φ)) ψ
  have hγ_diff : Differentiable ℝ γ :=
    ((hR_smooth φ ψ).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hγ_deriv : ∀ s : ℝ, deriv γ s = (Complex.I * lam) * γ s := fun s ↦ by
    have h1 := hrawT φ ψ ⟨z, s⟩
    have heq : (fun r : ℝ ↦ l2Pairing (R (⟨z, s⟩ * HeisenbergHn.vertCurve r)
        (schwartzToL2 n φ)) ψ) = fun r ↦ γ (s + r) := funext fun r ↦ by
      simp [γ, HeisenbergHn.mul_vertCurve]
    rw [rawVecT_def, heq] at h1
    have hcomp : HasDerivAt (fun r : ℝ ↦ γ (s + r)) (deriv γ s) 0 := by
      have hsub := ((hγ_diff (s + 0)).hasDerivAt).comp_const_add s 0
      simpa only [add_zero] using hsub
    rwa [hcomp.deriv] at h1
  let ψ_s : ℝ → ℂ := fun s ↦ Complex.exp (-(Complex.I * (lam : ℂ) * s)) * γ s
  have hψ_deriv : ∀ s : ℝ, deriv ψ_s s = 0 := fun s ↦ by
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(Complex.I * (lam : ℂ) * r)))
        (-(Complex.I * lam) * Complex.exp (-(Complex.I * (lam : ℂ) * s))) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ ((r : ℝ) : ℂ)) (1 : ℂ) s :=
        Complex.ofRealCLM.hasDerivAt (x := s)
      have hlin : HasDerivAt (fun r : ℝ ↦ -(Complex.I * (lam : ℂ) * r))
          (-(Complex.I * lam)) s := by
        have h' := (h1.const_mul (Complex.I * (lam : ℂ))).neg
        exact h'.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      refine (hlin.cexp).congr_deriv ?_; ring
    have hprod : HasDerivAt ψ_s
        (-(Complex.I * lam) * Complex.exp (-(Complex.I * (lam : ℂ) * s)) * γ s +
          Complex.exp (-(Complex.I * (lam : ℂ) * s)) * deriv γ s) s :=
      hd_exp.mul (hγ_diff s).hasDerivAt
    rw [hprod.deriv, hγ_deriv s]; ring
  have hconst := is_const_of_deriv_eq_zero (by fun_prop) hψ_deriv t 0
  simp only [ψ_s, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hconst
  have hmul := congrArg (Complex.exp (Complex.I * (lam : ℂ) * t) * ·) hconst
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hmul
  exact hmul

private lemma pde_rho_deriv_Re (lam : ℝ) {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (hR_X : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecX j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n (opQ j φ))) ψ)
    (hrawT : ∀ (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecT (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n φ)) ψ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) :
    HasDerivAt (fun r : ℝ ↦
        l2Pairing (R ⟨z + r • EuclideanSpace.single j (1 : ℂ), 0⟩ (schwartzToL2 n φ)) ψ)
      (Complex.I * lam * (l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n (opQ j φ))) ψ -
        (1 / 2 : ℂ) * ((z j).im : ℂ) * l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ)) 0 := by
  let F : HeisenbergHn n → ℂ := fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ
  let G : EuclideanSpace ℂ (Fin n) × ℝ → ℂ := F ∘ (HeisenbergHn.toProd n).symm
  have hG_diff : DifferentiableAt ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) :=
    ((hR_smooth φ ψ).differentiable (by norm_num)).differentiableAt
  have hX := hR_X j φ ψ ⟨z, 0⟩
  rw [rawVecX_eq_fderiv j hG_diff] at hX
  have hT : fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) (dirT n) =
      (Complex.I * lam) * l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ := by
    rw [← rawVecT_eq_fderiv hG_diff]; exact hrawT φ ψ ⟨z, 0⟩
  have hd_dirX : HasDerivAt (fun r : ℝ ↦
        l2Pairing (R ⟨z + r • EuclideanSpace.single j (1 : ℂ), 0⟩ (schwartzToL2 n φ)) ψ)
      (fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) (dirX j)) 0 := by
    let line : ℝ → EuclideanSpace ℂ (Fin n) × ℝ := fun r ↦ (z, (0 : ℝ)) + r • dirX j
    have hline : HasDerivAt line (dirX j) 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (dirX j)).const_add (z, (0 : ℝ))
    have hG_fd : HasFDerivAt G (fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩)) (line 0) := by
      have h0 : line 0 = HeisenbergHn.toProd n ⟨z, 0⟩ := by
        simp [line, HeisenbergHn.toProd_apply]
      rw [h0]; exact hG_diff.hasFDerivAt
    have hcomp := hG_fd.comp_hasDerivAt (0 : ℝ) hline
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv (by simp)
    dsimp only [Function.comp_def, line, G]
    have hpt : (HeisenbergHn.toProd n).symm ((z, (0 : ℝ)) + r • dirX j) =
        ⟨z + r • EuclideanSpace.single j (1 : ℂ), 0⟩ := by
      ext <;> simp [dirX_def]
    rw [hpt]
  rw [hT] at hX
  have hfd : fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) (dirX j) =
      Complex.I * lam * (l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n (opQ j φ))) ψ -
        (1 / 2 : ℂ) * ((z j).im : ℂ) * l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ) := by
    change _ + (1 / 2 : ℂ) * ((z j).im : ℂ) * ((Complex.I * lam) *
      l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ) = (Complex.I * lam) *
        l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n (opQ j φ))) ψ at hX
    exact (eq_sub_of_add_eq hX).trans (by ring)
  rwa [← hfd]

private lemma pde_rho_deriv_Im (lam : ℝ) {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (hR_Y : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecY j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        l2Pairing (R g (schwartzToL2 n (opP j φ))) ψ)
    (hrawT : ∀ (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecT (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n φ)) ψ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) :
    HasDerivAt (fun r : ℝ ↦
        l2Pairing (R ⟨z + r • EuclideanSpace.single j Complex.I, 0⟩ (schwartzToL2 n φ)) ψ)
      (l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n (opP j φ))) ψ +
        (1 / 2 : ℂ) * ((z j).re : ℂ) * (Complex.I * lam) *
          l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ) 0 := by
  let F : HeisenbergHn n → ℂ := fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ
  let G : EuclideanSpace ℂ (Fin n) × ℝ → ℂ := F ∘ (HeisenbergHn.toProd n).symm
  have hG_diff : DifferentiableAt ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) :=
    ((hR_smooth φ ψ).differentiable (by norm_num)).differentiableAt
  have hY := hR_Y j φ ψ ⟨z, 0⟩
  rw [rawVecY_eq_fderiv j hG_diff] at hY
  have hT : fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) (dirT n) =
      (Complex.I * lam) * l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ := by
    rw [← rawVecT_eq_fderiv hG_diff]; exact hrawT φ ψ ⟨z, 0⟩
  have hd_dirY : HasDerivAt (fun r : ℝ ↦
        l2Pairing (R ⟨z + r • EuclideanSpace.single j Complex.I, 0⟩ (schwartzToL2 n φ)) ψ)
      (fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) (dirY j)) 0 := by
    let line : ℝ → EuclideanSpace ℂ (Fin n) × ℝ := fun r ↦ (z, (0 : ℝ)) + r • dirY j
    have hline : HasDerivAt line (dirY j) 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (dirY j)).const_add (z, (0 : ℝ))
    have hG_fd : HasFDerivAt G (fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩)) (line 0) := by
      have h0 : line 0 = HeisenbergHn.toProd n ⟨z, 0⟩ := by
        simp [line, HeisenbergHn.toProd_apply]
      rw [h0]; exact hG_diff.hasFDerivAt
    have hcomp := hG_fd.comp_hasDerivAt (0 : ℝ) hline
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv (by simp)
    dsimp only [Function.comp_def, line, G]
    have hpt : (HeisenbergHn.toProd n).symm ((z, (0 : ℝ)) + r • dirY j) =
        ⟨z + r • EuclideanSpace.single j Complex.I, 0⟩ := by
      ext <;> simp [dirY_def]
    rw [hpt]
  rw [hT] at hY
  have hfd : fderiv ℝ G (HeisenbergHn.toProd n ⟨z, 0⟩) (dirY j) =
      l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n (opP j φ))) ψ +
        (1 / 2 : ℂ) * ((z j).re : ℂ) * (Complex.I * lam) *
          l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ := by
    change _ - (1 / 2 : ℂ) * ((z j).re : ℂ) * ((Complex.I * lam) *
      l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n φ)) ψ) =
        l2Pairing (R ⟨z, 0⟩ (schwartzToL2 n (opP j φ))) ψ at hY
    rw [← mul_assoc] at hY
    exact eq_add_of_sub_eq hY
  rwa [← hfd]

private lemma eta_deriv_Re_alg (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (u w : L2Rn n) :
    (-(Complex.I * (lam : ℂ)) • u + (Complex.I * (lam : ℂ) * ((z j).im : ℂ)) • w) +
      (Complex.I * (lam : ℂ) * (((-(1 / 2 : ℝ) * (z j).im : ℝ) : ℂ))) • w =
    -(Complex.I * (lam : ℂ)) • u +
      (Complex.I * (lam : ℂ) * (1 / 2 : ℂ) * ((z j).im : ℂ)) • w := by
  have hid : Complex.I * (lam : ℂ) * ((z j).im : ℂ) +
      Complex.I * (lam : ℂ) * ((-(1 / 2 : ℝ) * (z j).im : ℝ) : ℂ) =
      Complex.I * (lam : ℂ) * (1 / 2 : ℂ) * ((z j).im : ℂ) := by
    push_cast; ring
  rw [add_assoc, ← add_smul, hid]

private lemma pde_phase_deriv (lam c : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * lam * (c * r : ℝ)))
      (Complex.I * lam * (c : ℂ)) 0 := by
  have hcr : HasDerivAt (fun r : ℝ ↦ c * r) c 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h1 : HasDerivAt (fun r : ℝ ↦ ((c * r : ℝ) : ℂ)) (c : ℂ) 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply]
      using (Complex.ofRealCLM.hasFDerivAt (x := c * (0 : ℝ))).comp_hasDerivAt (0 : ℝ) hcr
  simpa only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    using (h1.const_mul (Complex.I * lam)).cexp

private lemma horizRe_neg_shift_eq (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (r : ℝ) :
    (⟨-(z + r • EuclideanSpace.single j (1 : ℂ)), 0⟩ : HeisenbergHn n) =
      HeisenbergHn.vertCurve ((-(1 / 2 : ℝ) * (z j).im) * r) *
        (⟨-z, 0⟩ * HeisenbergHn.horizRe j (-r)) := by
  ext k
  · simp only [HeisenbergHn.mul_horizRe, HeisenbergHn.mul_horiz, HeisenbergHn.vertCurve_horiz,
      zero_add, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, neg_add, neg_smul]
  · simp only [HeisenbergHn.mul_horizRe, HeisenbergHn.mul_vert, HeisenbergHn.vertCurve_vert,
      HeisenbergHn.vertCurve_horiz, inner_zero_right, Complex.zero_im, PiLp.neg_apply,
      Complex.neg_im]
    ring

private lemma horizIm_neg_shift_eq (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (r : ℝ) :
    (⟨-(z + r • EuclideanSpace.single j Complex.I), 0⟩ : HeisenbergHn n) =
      HeisenbergHn.vertCurve (((1 / 2 : ℝ) * (z j).re) * r) *
        (⟨-z, 0⟩ * HeisenbergHn.horizIm j (-r)) := by
  ext k
  · simp only [HeisenbergHn.mul_horizIm, HeisenbergHn.mul_horiz, HeisenbergHn.vertCurve_horiz,
      zero_add, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, neg_add, neg_smul]
  · simp only [HeisenbergHn.mul_horizIm, HeisenbergHn.mul_vert, HeisenbergHn.vertCurve_vert,
      HeisenbergHn.vertCurve_horiz, inner_zero_right, Complex.zero_im, PiLp.neg_apply,
      Complex.neg_re]
    ring

private lemma pde_horizRe_neg_deriv (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (φ : SchwartzRn n) :
    HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam (⟨-z, 0⟩ *
      HeisenbergHn.horizRe j (-r)) (schwartzToL2 n φ))
      (-(Complex.I * lam) • schwartzToL2 n (opQ j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) +
        (Complex.I * lam * ((z j).im : ℂ)) •
          schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) 0 := by
  let F_Re : ℝ → L2Rn n := fun r ↦
    schrodingerRep n lam (⟨-z, 0⟩ * HeisenbergHn.horizRe j r) (schwartzToL2 n φ)
  have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).neg.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hbase : HasDerivAt F_Re
      ((Complex.I * lam) • schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opQ j φ))) (-0) := by
    simpa only [neg_zero] using hasDerivAt_schrodingerRep_horizRe lam j ⟨-z, 0⟩ φ
  have h0 : HasDerivAt (fun r : ℝ ↦ F_Re (-r))
      ((-1 : ℝ) • ((Complex.I * lam) •
        schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opQ j φ)))) (0 : ℝ) :=
    hbase.scomp (0 : ℝ) hneg
  have hopQ : schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opQ j φ)) =
      schwartzToL2 n (opQ j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) -
        ((z j).im : ℂ) • schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ) := by
    rw [← schwartzToL2_schrodingerSchwartz]
    apply eq_sub_of_add_eq
    rw [← map_smul, ← map_add, opQ_schrodingerSchwartz_inv]
  refine h0.congr_deriv ?_
  set u : L2Rn n := schwartzToL2 n (opQ j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ))
  set w : L2Rn n := schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)
  rw [neg_one_smul, hopQ, smul_sub, neg_sub, sub_eq_add_neg, add_comm, smul_smul, ← neg_smul,
    mul_assoc]

private lemma pde_eta_deriv_Re (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (φ : SchwartzRn n) :
    HasDerivAt (fun r : ℝ ↦
        schrodingerRep n lam ⟨-(z + r • EuclideanSpace.single j (1 : ℂ)), 0⟩ (schwartzToL2 n φ))
      (-(Complex.I * lam) • schwartzToL2 n (opQ j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) +
        (Complex.I * lam * (1 / 2 : ℂ) * ((z j).im : ℂ)) •
          schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) 0 := by
  let c : ℝ := -(1 / 2 : ℝ) * (z j).im
  have heq : (fun r : ℝ ↦ schrodingerRep n lam
        ⟨-(z + r • EuclideanSpace.single j (1 : ℂ)), 0⟩ (schwartzToL2 n φ)) =
      fun r ↦ Complex.exp (Complex.I * lam * (c * r : ℝ)) •
        schrodingerRep n lam (⟨-z, 0⟩ * HeisenbergHn.horizRe j (-r)) (schwartzToL2 n φ) :=
    funext fun r ↦ by
      rw [horizRe_neg_shift_eq z j r, map_mul]
      change ((schrodingerRep n lam (HeisenbergHn.vertCurve (c * r))).comp _) _ = _
      rw [ContinuousLinearMap.comp_apply, schrodingerRep_vertCurve]
  rw [heq]
  refine ((pde_phase_deriv lam c).smul (pde_horizRe_neg_deriv lam z j φ)).congr_deriv ?_
  have hz0 : Complex.exp (Complex.I * (lam : ℂ) * ((c * (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero]
  have hhr0 : schrodingerRep n lam (⟨-z, 0⟩ * HeisenbergHn.horizRe j (-(0 : ℝ)))
      (schwartzToL2 n φ) = schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ) := by
    rw [neg_zero, HeisenbergHn.horizRe_zero, mul_one]
    exact (schwartzToL2_schrodingerSchwartz lam ⟨-z, 0⟩ φ).symm
  rw [hz0, one_smul, hhr0]
  exact eta_deriv_Re_alg lam z j _ _

private lemma eta_deriv_Im_alg (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (u w : L2Rn n) :
    -(u + (Complex.I * (lam : ℂ) * ((z j).re : ℂ)) • w) +
      (Complex.I * (lam : ℂ) * (((1 / 2 : ℝ) * (z j).re : ℝ) : ℂ)) • w =
    -u - (Complex.I * (lam : ℂ) * (1 / 2 : ℂ) * ((z j).re : ℂ)) • w := by
  have hid : -((Complex.I * (lam : ℂ) * ((z j).re : ℂ)) : ℂ) +
      Complex.I * (lam : ℂ) * (((1 / 2 : ℝ) * (z j).re : ℝ) : ℂ) =
      -(Complex.I * (lam : ℂ) * (1 / 2 : ℂ) * ((z j).re : ℂ)) := by
    push_cast; ring
  rw [neg_add, add_assoc, ← neg_smul, ← add_smul, hid, neg_smul, ← sub_eq_add_neg]

private lemma pde_horizIm_neg_deriv (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (φ : SchwartzRn n) :
    HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam (⟨-z, 0⟩ *
      HeisenbergHn.horizIm j (-r)) (schwartzToL2 n φ))
      (-schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opP j φ))) 0 := by
  let F_Im : ℝ → L2Rn n := fun r ↦
    schrodingerRep n lam (⟨-z, 0⟩ * HeisenbergHn.horizIm j r) (schwartzToL2 n φ)
  have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).neg.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hbase : HasDerivAt F_Im
      (schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opP j φ))) (-0) := by
    simpa only [neg_zero] using hasDerivAt_schrodingerRep_horizIm lam j ⟨-z, 0⟩ φ
  have h0 : HasDerivAt (fun r : ℝ ↦ F_Im (-r))
      ((-1 : ℝ) • schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opP j φ))) (0 : ℝ) :=
    hbase.scomp (0 : ℝ) hneg
  simpa only [neg_one_smul] using h0

private lemma pde_eta_deriv_Im (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (φ : SchwartzRn n) :
    HasDerivAt (fun r : ℝ ↦
        schrodingerRep n lam ⟨-(z + r • EuclideanSpace.single j Complex.I), 0⟩ (schwartzToL2 n φ))
      (-schwartzToL2 n (opP j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) -
        (Complex.I * lam * (1 / 2 : ℂ) * ((z j).re : ℂ)) •
          schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) 0 := by
  let c : ℝ := (1 / 2 : ℝ) * (z j).re
  have heq : (fun r : ℝ ↦ schrodingerRep n lam
        ⟨-(z + r • EuclideanSpace.single j Complex.I), 0⟩ (schwartzToL2 n φ)) =
      fun r ↦ Complex.exp (Complex.I * lam * (c * r : ℝ)) •
        schrodingerRep n lam (⟨-z, 0⟩ * HeisenbergHn.horizIm j (-r)) (schwartzToL2 n φ) :=
    funext fun r ↦ by
      rw [horizIm_neg_shift_eq z j r, map_mul]
      change ((schrodingerRep n lam (HeisenbergHn.vertCurve (c * r))).comp _) _ = _
      rw [ContinuousLinearMap.comp_apply, schrodingerRep_vertCurve]
  rw [heq]
  refine ((pde_phase_deriv lam c).smul (pde_horizIm_neg_deriv lam z j φ)).congr_deriv ?_
  have hz0 : Complex.exp (Complex.I * (lam : ℂ) * ((c * (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero]
  have hhi0 : schrodingerRep n lam (⟨-z, 0⟩ * HeisenbergHn.horizIm j (-(0 : ℝ)))
      (schwartzToL2 n φ) = schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ) := by
    rw [neg_zero, HeisenbergHn.horizIm_zero, mul_one]
    exact (schwartzToL2_schrodingerSchwartz lam ⟨-z, 0⟩ φ).symm
  have hopP : schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n (opP j φ)) =
      schwartzToL2 n (opP j (schrodingerSchwartz n lam ⟨-z, 0⟩ φ)) +
        (Complex.I * lam * ((z j).re : ℂ)) •
          schwartzToL2 n (schrodingerSchwartz n lam ⟨-z, 0⟩ φ) := by
    rw [← schwartzToL2_schrodingerSchwartz]
    apply eq_add_of_sub_eq
    rw [← map_smul, ← map_sub, opP_schrodingerSchwartz_inv]
  rw [hz0, one_smul, hhi0, hopP]
  exact eta_deriv_Im_alg lam z j _ _

private lemma pde_prod_deriv (lam : ℝ) {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    {C : ℝ} (hC_bd : ∀ g, ‖R g‖ ≤ C)
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (z₀ v : EuclideanSpace ℂ (Fin n)) (φ : SchwartzRn n) (φ₀ η' : SchwartzRn n) (ψ : L2Rn n)
    {D₁ : ℂ}
    (h1 : HasDerivAt (fun r : ℝ ↦ l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n φ₀)) ψ) D₁ 0)
    (h2 : HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam ⟨-(z₀ + r • v), 0⟩ (schwartzToL2 n φ))
      (schwartzToL2 n η') 0)
    (hφ₀ : schwartzToL2 n φ₀ = schrodingerRep n lam ⟨-z₀, 0⟩ (schwartzToL2 n φ)) :
    HasDerivAt (fun r : ℝ ↦ l2Pairing (R ⟨z₀ + r • v, 0⟩
        (schrodingerRep n lam ⟨-(z₀ + r • v), 0⟩ (schwartzToL2 n φ))) ψ)
      (D₁ + l2Pairing (R ⟨z₀, 0⟩ (schwartzToL2 n η')) ψ) 0 := by
  let u : ℝ → ℂ := fun r ↦ l2Pairing (R ⟨z₀ + r • v, 0⟩
    (schrodingerRep n lam ⟨-(z₀ + r • v), 0⟩ (schwartzToL2 n φ))) ψ
  let η : ℝ → L2Rn n := fun r ↦ schrodingerRep n lam ⟨-(z₀ + r • v), 0⟩ (schwartzToL2 n φ)
  rw [hasDerivAt_iff_tendsto_slope]
  have hdiff_eq : ∀ r : ℝ, r ≠ 0 →
      slope u (0 : ℝ) r - (D₁ + l2Pairing (R ⟨z₀, 0⟩ (schwartzToL2 n η')) ψ) =
        (slope (fun s : ℝ ↦ l2Pairing (R ⟨z₀ + s • v, 0⟩ (schwartzToL2 n φ₀)) ψ) (0 : ℝ) r -
          D₁) +
        l2Pairing (R ⟨z₀ + r • v, 0⟩ (slope η (0 : ℝ) r - schwartzToL2 n η')) ψ +
        (l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n η')) ψ -
          l2Pairing (R ⟨z₀, 0⟩ (schwartzToL2 n η')) ψ) := fun r _ ↦ by
    have hη₀ : η (0 : ℝ) = schwartzToL2 n φ₀ := by
      dsimp only [η]
      rw [zero_smul, add_zero, hφ₀]
    dsimp only [u]
    simp only [slope_def_module, sub_zero, zero_smul, add_zero, hη₀]
    have hR_lin : l2Pairing (R ⟨z₀ + r • v, 0⟩ (r⁻¹ • (η r - schwartzToL2 n φ₀))) ψ =
        (r : ℂ)⁻¹ * l2Pairing (R ⟨z₀ + r • v, 0⟩ (η r - schwartzToL2 n φ₀)) ψ := by
      rw [(R ⟨z₀ + r • v, 0⟩).map_smul_of_tower, l2Pairing_def,
        ← IsScalarTower.algebraMap_smul ℂ r⁻¹, inner_smul_right, l2Pairing_def,
        map_inv₀, Complex.coe_algebraMap]
    have hsub1 : l2Pairing (R ⟨z₀ + r • v, 0⟩
        (r⁻¹ • (η r - schwartzToL2 n φ₀) - schwartzToL2 n η')) ψ =
        l2Pairing (R ⟨z₀ + r • v, 0⟩ (r⁻¹ • (η r - schwartzToL2 n φ₀))) ψ -
          l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n η')) ψ := by
      rw [(R ⟨z₀ + r • v, 0⟩).map_sub, l2Pairing_sub_left]
    have hsub2 : l2Pairing (R ⟨z₀ + r • v, 0⟩ (η r - schwartzToL2 n φ₀)) ψ =
        l2Pairing (R ⟨z₀ + r • v, 0⟩ (η r)) ψ -
          l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n φ₀)) ψ := by
      rw [(R ⟨z₀ + r • v, 0⟩).map_sub, l2Pairing_sub_left]
    rw [hsub1, hR_lin, hsub2, ← hφ₀]
    simp only [Algebra.smul_def, map_inv₀, Complex.coe_algebraMap]
    ring
  have ht1 : Tendsto (fun r : ℝ ↦ slope (fun s : ℝ ↦
      l2Pairing (R ⟨z₀ + s • v, 0⟩ (schwartzToL2 n φ₀)) ψ) (0 : ℝ) r - D₁) (𝓝[≠] (0 : ℝ))
      (𝓝 0) := by
    simpa only [sub_self] using (hasDerivAt_iff_tendsto_slope.mp h1).sub_const D₁
  have ht2 : Tendsto (fun r : ℝ ↦
      l2Pairing (R ⟨z₀ + r • v, 0⟩ (slope η (0 : ℝ) r - schwartzToL2 n η')) ψ)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun r : ℝ ↦ ‖ψ‖ * (|C| * ‖slope η (0 : ℝ) r - schwartzToL2 n η'‖))
      (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) ?_)
    · rw [l2Pairing_def]
      calc ‖⟪ψ, R ⟨z₀ + r • v, 0⟩ (slope η (0 : ℝ) r - schwartzToL2 n η')⟫_ℂ‖
          ≤ ‖ψ‖ * ‖R ⟨z₀ + r • v, 0⟩ (slope η (0 : ℝ) r - schwartzToL2 n η')‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖R ⟨z₀ + r • v, 0⟩‖ * ‖slope η (0 : ℝ) r - schwartzToL2 n η'‖) :=
            mul_le_mul_of_nonneg_left ((R _).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖ψ‖ * (|C| * ‖slope η (0 : ℝ) r - schwartzToL2 n η'‖) := by
            gcongr; exact (hC_bd _).trans (le_abs_self C)
    · simpa only [η, Function.comp_apply, mul_zero] using
        ((tendsto_norm_zero.comp (tendsto_sub_nhds_zero_iff.mpr
          (hasDerivAt_iff_tendsto_slope.mp h2))).const_mul |C|).const_mul ‖ψ‖
  have ht3 : Tendsto (fun r : ℝ ↦ l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n η')) ψ -
      l2Pairing (R ⟨z₀, 0⟩ (schwartzToL2 n η')) ψ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n η')) ψ :=
      ((hR_smooth η' ψ).continuous).comp ((continuous_const.add
        (continuous_id.smul continuous_const)).prodMk continuous_const)
    have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    have hsub := ht.sub_const (l2Pairing (R ⟨z₀, 0⟩ (schwartzToL2 n η')) ψ)
    simpa only [zero_smul, add_zero, sub_self] using hsub
  refine tendsto_sub_nhds_zero_iff.mp ?_
  have hsum : Tendsto (fun r : ℝ ↦
      (slope (fun s : ℝ ↦ l2Pairing (R ⟨z₀ + s • v, 0⟩ (schwartzToL2 n φ₀)) ψ) (0 : ℝ) r - D₁) +
      l2Pairing (R ⟨z₀ + r • v, 0⟩ (slope η (0 : ℝ) r - schwartzToL2 n η')) ψ +
      (l2Pairing (R ⟨z₀ + r • v, 0⟩ (schwartzToL2 n η')) ψ -
        l2Pairing (R ⟨z₀, 0⟩ (schwartzToL2 n η')) ψ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using (ht1.add ht2).add ht3
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hdiff_eq r hr).symm)

private lemma pde_hu_const_Re (lam : ℝ) {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    {C : ℝ} (hC_bd : ∀ g, ‖R g‖ ≤ C)
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (hR_X : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecX j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n (opQ j φ))) ψ)
    (hrawT : ∀ (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecT (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n φ)) ψ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (r : ℝ) :
    l2Pairing (R ⟨z + r • EuclideanSpace.single j (1 : ℂ), 0⟩
      (schrodingerRep n lam ⟨-(z + r • EuclideanSpace.single j (1 : ℂ)), 0⟩
        (schwartzToL2 n φ))) ψ =
      l2Pairing (R ⟨z, 0⟩ (schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n φ))) ψ := by
  let eRe : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j (1 : ℂ)
  have hd_all : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ l2Pairing (R ⟨z + t • eRe, 0⟩
      (schrodingerRep n lam ⟨-(z + t • eRe), 0⟩ (schwartzToL2 n φ))) ψ) 0 s := fun s ↦ by
    have hs := pde_prod_deriv lam hC_bd hR_smooth (z + s • eRe) eRe φ
      (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ)
      (-(Complex.I * lam) • opQ j (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ) +
        (Complex.I * lam * (1 / 2 : ℂ) * (((z + s • eRe) j).im : ℂ)) •
          schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ)
      ψ (pde_rho_deriv_Re lam hR_smooth hR_X hrawT (z + s • eRe) j _ ψ)
      (by
        refine (pde_eta_deriv_Re lam (z + s • eRe) j φ).congr_deriv ?_
        set u : L2Rn n :=
          schwartzToL2 n (opQ j (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ))
        set w : L2Rn n := schwartzToL2 n (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ)
        rw [map_add, map_smul, map_smul])
      (schwartzToL2_schrodingerSchwartz lam ⟨-(z + s • eRe), 0⟩ φ)
    have h0 : Complex.I * lam * (l2Pairing (R ⟨z + s • eRe, 0⟩ (schwartzToL2 n
        (opQ j (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ)))) ψ -
        (1 / 2 : ℂ) * (((z + s • eRe) j).im : ℂ) * l2Pairing (R ⟨z + s • eRe, 0⟩
          (schwartzToL2 n (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ))) ψ) +
        l2Pairing (R ⟨z + s • eRe, 0⟩ (schwartzToL2 n (-(Complex.I * lam) •
          opQ j (schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ) +
          (Complex.I * lam * (1 / 2 : ℂ) * (((z + s • eRe) j).im : ℂ)) •
            schrodingerSchwartz n lam ⟨-(z + s • eRe), 0⟩ φ))) ψ = 0 := by
      simp only [map_add, map_smul, l2Pairing_add_left, l2Pairing_smul_left]; ring
    rw [h0] at hs
    let φt : ℝ → ℂ := fun t ↦ l2Pairing (R ⟨z + (s + t) • eRe, 0⟩
      (schrodingerRep n lam ⟨-(z + (s + t) • eRe), 0⟩ (schwartzToL2 n φ))) ψ
    have hs0 : HasDerivAt φt 0 0 := by
      refine hs.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      dsimp only [φt]; simp only [add_smul, add_assoc]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - s) (1 : ℝ) s := by
      simpa only [id_eq, sub_zero] using (hasDerivAt_id s).sub_const s
    have hs0' : HasDerivAt φt (0 : ℂ) ((fun t : ℝ ↦ t - s) s) := by
      dsimp only; rwa [sub_self]
    have hcomp : HasDerivAt (φt ∘ fun t : ℝ ↦ t - s) (0 : ℂ) s := by
      simpa only [smul_zero] using HasDerivAt.scomp (h := fun t : ℝ ↦ t - s) s hs0' hsub
    refine hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def, φt]; simp only [add_sub_cancel]
  simpa only [zero_smul, add_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd_all s).differentiableAt)
      (fun s ↦ (hd_all s).deriv) r 0

private lemma pde_hu_const_Im (lam : ℝ) {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    {C : ℝ} (hC_bd : ∀ g, ‖R g‖ ≤ C)
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (hR_Y : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecY j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        l2Pairing (R g (schwartzToL2 n (opP j φ))) ψ)
    (hrawT : ∀ (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecT (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n φ)) ψ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (r : ℝ) :
    l2Pairing (R ⟨z + r • EuclideanSpace.single j Complex.I, 0⟩
      (schrodingerRep n lam ⟨-(z + r • EuclideanSpace.single j Complex.I), 0⟩
        (schwartzToL2 n φ))) ψ =
      l2Pairing (R ⟨z, 0⟩ (schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n φ))) ψ := by
  let eIm : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j Complex.I
  have hd_all : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ l2Pairing (R ⟨z + t • eIm, 0⟩
      (schrodingerRep n lam ⟨-(z + t • eIm), 0⟩ (schwartzToL2 n φ))) ψ) 0 s := fun s ↦ by
    have hs := pde_prod_deriv lam hC_bd hR_smooth (z + s • eIm) eIm φ
      (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ)
      (-opP j (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ) -
        (Complex.I * lam * (1 / 2 : ℂ) * (((z + s • eIm) j).re : ℂ)) •
          schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ)
      ψ (pde_rho_deriv_Im lam hR_smooth hR_Y hrawT (z + s • eIm) j _ ψ)
      (by
        refine (pde_eta_deriv_Im lam (z + s • eIm) j φ).congr_deriv ?_
        set u : L2Rn n :=
          schwartzToL2 n (opP j (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ))
        set w : L2Rn n := schwartzToL2 n (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ)
        rw [map_sub, map_neg, map_smul])
      (schwartzToL2_schrodingerSchwartz lam ⟨-(z + s • eIm), 0⟩ φ)
    have h0 : l2Pairing (R ⟨z + s • eIm, 0⟩ (schwartzToL2 n
        (opP j (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ)))) ψ +
        (1 / 2 : ℂ) * (((z + s • eIm) j).re : ℂ) * (Complex.I * lam) *
          l2Pairing (R ⟨z + s • eIm, 0⟩
            (schwartzToL2 n (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ))) ψ +
        l2Pairing (R ⟨z + s • eIm, 0⟩ (schwartzToL2 n (-opP j
          (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ) -
          (Complex.I * lam * (1 / 2 : ℂ) * (((z + s • eIm) j).re : ℂ)) •
            schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ))) ψ = 0 := by
      simp only [map_sub, map_neg, map_smul, l2Pairing_sub_left, l2Pairing_smul_left]
      rw [show l2Pairing (-(R ⟨z + s • eIm, 0⟩) (schwartzToL2 n (opP j
          (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ)))) ψ =
        -l2Pairing ((R ⟨z + s • eIm, 0⟩) (schwartzToL2 n (opP j
          (schrodingerSchwartz n lam ⟨-(z + s • eIm), 0⟩ φ)))) ψ from by
        rw [l2Pairing_def, inner_neg_right, l2Pairing_def]]
      ring
    rw [h0] at hs
    let φt : ℝ → ℂ := fun t ↦ l2Pairing (R ⟨z + (s + t) • eIm, 0⟩
      (schrodingerRep n lam ⟨-(z + (s + t) • eIm), 0⟩ (schwartzToL2 n φ))) ψ
    have hs0 : HasDerivAt φt 0 0 := by
      refine hs.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      dsimp only [φt]; simp only [add_smul, add_assoc]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - s) (1 : ℝ) s := by
      simpa only [id_eq, sub_zero] using (hasDerivAt_id s).sub_const s
    have hs0' : HasDerivAt φt (0 : ℂ) ((fun t : ℝ ↦ t - s) s) := by
      dsimp only; rwa [sub_self]
    have hcomp : HasDerivAt (φt ∘ fun t : ℝ ↦ t - s) (0 : ℂ) s := by
      simpa only [smul_zero] using HasDerivAt.scomp (h := fun t : ℝ ↦ t - s) s hs0' hsub
    refine hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def, φt]; simp only [add_sub_cancel]
  simpa only [zero_smul, add_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd_all s).differentiableAt)
      (fun s ↦ (hd_all s).deriv) r 0

/-- Solution of the smooth operator PDE system: any bounded operator-valued map $R$ on
$\mathbb{H}^n$ whose matrix entries are smooth and solve
$X_j(R\varphi, \psi) = i\lambda(R Q_j\varphi, \psi)$ and
$Y_j(R\varphi, \psi) = (R P_j\varphi, \psi)$ factors as $R(g) = R(1)\pi_\lambda(g)$. -/
theorem eq_comp_schrodingerRep_of_smooth_pde {n : ℕ} [NeZero n] (lam : ℝ)
    {R : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    (hR_bd : ∃ C : ℝ, ∀ g, ‖R g‖ ≤ C)
    (hR_smooth : ∀ (φ : SchwartzRn n) (ψ : L2Rn n),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun zt ↦ l2Pairing (R ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)) ψ))
    (hR_X : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecX j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        (Complex.I * lam) * l2Pairing (R g (schwartzToL2 n (opQ j φ))) ψ)
    (hR_Y : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) (g : HeisenbergHn n),
      rawVecY j (fun h ↦ l2Pairing (R h (schwartzToL2 n φ)) ψ) g =
        l2Pairing (R g (schwartzToL2 n (opP j φ))) ψ) :
    ∀ g : HeisenbergHn n, R g = R 1 ∘L schrodingerRep n lam g := by
  obtain ⟨C, hC_bd⟩ := hR_bd
  obtain ⟨hrawT, hR_vert⟩ := pde_vert_factor lam hR_smooth hR_X hR_Y
  let eRe : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
  let eIm : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ EuclideanSpace.single j Complex.I
  have hu_all : ∀ (z : EuclideanSpace ℂ (Fin n)) (φ : SchwartzRn n) (ψ : L2Rn n),
      l2Pairing (R ⟨z, 0⟩ (schrodingerRep n lam ⟨-z, 0⟩ (schwartzToL2 n φ))) ψ =
        l2Pairing (R 1 (schwartzToL2 n φ)) ψ := fun z φ ψ ↦ by
    have hsum : ∀ (m : ℕ) (hm : m ≤ n),
        l2Pairing (R ⟨∑ j : Fin n, if (j : ℕ) < m then
          ((z j).re • eRe j + (z j).im • eIm j) else 0, 0⟩
          (schrodingerRep n lam ⟨-(∑ j : Fin n, if (j : ℕ) < m then
            ((z j).re • eRe j + (z j).im • eIm j) else 0), 0⟩ (schwartzToL2 n φ))) ψ =
          l2Pairing (R 1 (schwartzToL2 n φ)) ψ := fun m hm ↦ by
      induction m with
      | zero =>
        have hsum0 : (∑ j : Fin n, if (j : ℕ) < 0 then
            ((z j).re • eRe j + (z j).im • eIm j) else 0) = 0 := by simp
        have h1 : (⟨(0 : EuclideanSpace ℂ (Fin n)), (0 : ℝ)⟩ : HeisenbergHn n) = 1 := rfl
        rw [hsum0, neg_zero, h1]
        change l2Pairing (R 1 (schrodingerRep n lam 1 (schwartzToL2 n φ))) ψ = _
        rw [map_one, one_apply_eq_self]
      | succ k ih =>
        let j : Fin n := ⟨k, hm⟩
        have hj_val : (j : ℕ) = k := rfl
        have hterm : (z j).re • eRe j + (z j).im • eIm j =
            ∑ i : Fin n, if i = j then ((z i).re • eRe i + (z i).im • eIm i) else 0 := by
          simp [Finset.sum_ite_eq']
        have hsplit : (∑ i : Fin n, if (i : ℕ) < k + 1 then
            ((z i).re • eRe i + (z i).im • eIm i) else 0) =
            ((∑ i : Fin n, if (i : ℕ) < k then ((z i).re • eRe i + (z i).im • eIm i) else 0) +
              (z j).re • eRe j) + (z j).im • eIm j := by
          rw [add_assoc, hterm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hik : (i : ℕ) < k
          · have hij : i ≠ j := Fin.ne_of_val_ne (by rw [hj_val]; omega)
            simp [hik, Nat.lt_succ_of_lt hik, hij]
          · by_cases hik' : (i : ℕ) = k
            · have hij : i = j := Fin.ext (hik'.trans hj_val.symm)
              subst hij; simp [hj_val]
            · have hij : i ≠ j := Fin.ne_of_val_ne (by rw [hj_val]; omega)
              simp [show ¬((i : ℕ) < k + 1) by omega, hik, hij]
        have hcongr := congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦
          l2Pairing (R ⟨w, 0⟩ (schrodingerRep n lam ⟨-w, 0⟩ (schwartzToL2 n φ))) ψ) hsplit
        exact hcongr.trans
          ((pde_hu_const_Im lam hC_bd hR_smooth hR_Y hrawT _ j φ ψ (z j).im).trans
            ((pde_hu_const_Re lam hC_bd hR_smooth hR_X hrawT _ j φ ψ (z j).re).trans
              (ih (Nat.le_of_lt hm))))
    have hz : z = ∑ j : Fin n, if (j : ℕ) < n then
        ((z j).re • eRe j + (z j).im • eIm j) else 0 := by
      ext j
      change z j = (EuclideanSpace.proj j) (∑ i : Fin n, if (i : ℕ) < n then
        ((z i).re • eRe i + (z i).im • eIm i) else 0)
      rw [map_sum]
      change z j = ∑ i : Fin n, ((if (i : ℕ) < n then
        ((z i).re • eRe i + (z i).im • eIm i) else 0) : EuclideanSpace ℂ (Fin n)) j
      simp only [Fin.is_lt, ↓reduceIte, eRe, eIm]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    exact hsum n le_rfl
  have hρ_eq : ∀ z : EuclideanSpace ℂ (Fin n),
      R ⟨z, 0⟩ = R 1 ∘L schrodingerRep n lam ⟨z, 0⟩ := fun z ↦ by
    have hcomp : R ⟨z, 0⟩ ∘L schrodingerRep n lam ⟨-z, 0⟩ = R 1 :=
      l2Pairing_ext_schwartz_local fun φ ψ ↦ hu_all z φ ψ
    have hright := congrArg (· ∘L schrodingerRep n lam ⟨z, 0⟩) hcomp
    have hinv : (⟨-z, 0⟩ : HeisenbergHn n) * ⟨z, 0⟩ = 1 := by
      ext; · simp
      · simp only [HeisenbergHn.mul_vert, HeisenbergHn.one_vert, zero_add, inner_neg_right,
          Complex.neg_im]
        rw [show (inner ℂ z z).im = 0 from inner_self_im (𝕜 := ℂ) z]
        ring
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def (schrodingerRep n lam ⟨-z, 0⟩),
      ← map_mul, hinv, map_one] at hright
    exact (ContinuousLinearMap.comp_id (R ⟨z, 0⟩)).symm.trans hright
  intro g
  have h1 := hR_vert g.horiz g.vert
  have h2 := hρ_eq g.horiz
  change R ⟨g.horiz, g.vert⟩ = _ at h1
  rw [h1, h2]
  have hg : g = HeisenbergHn.vertCurve g.vert * ⟨g.horiz, 0⟩ := by ext <;> simp
  conv_rhs => rw [hg, map_mul]
  ext1 φ
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_def, schrodingerRep_vertCurve, map_smul]

/-- Specialization of the smooth PDE factorization to the smoothed kernel operator $K_\varepsilon$,
assuming the weak distributional differential identities. -/
theorem smoothKernelOp_eq_comp_schrodingerRep_of_weak {n : ℕ} [NeZero n] (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) {C : ℝ} (hC : 0 ≤ C)
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (hweakX : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n),
      IsWeakVecX (fun g ↦ l2Pairing (k g (schwartzToL2 n φ)) ψ) j
        (fun g ↦ (Complex.I * lam) * l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ))
    (hweakY : ∀ (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n),
      IsWeakVecY (fun g ↦ l2Pairing (k g (schwartzToL2 n φ)) ψ) j
        (fun g ↦ l2Pairing (k g (schwartzToL2 n (opP j φ))) ψ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ g : HeisenbergHn n,
      smoothKernelOp n k hC hk_bd hk_meas ε hε g =
        smoothKernelOp n k hC hk_bd hk_meas ε hε 1 ∘L schrodingerRep n lam g :=
  eq_comp_schrodingerRep_of_smooth_pde lam
    ⟨C, norm_smoothKernelOp_le n k hC hk_bd hk_meas ε hε⟩
    (fun φ ψ ↦ contDiff_smoothKernelOp n k hC hk_bd hk_meas ε hε (schwartzToL2 n φ) ψ)
    (fun j φ ψ g ↦ rawVecX_smoothKernelOp n lam k hC hk_bd hk_meas j φ ψ (hweakX j φ ψ) ε hε g)
    (fun j φ ψ g ↦ rawVecY_smoothKernelOp n k hC hk_bd hk_meas j φ ψ (hweakY j φ ψ) ε hε g)

/-- For every $\varepsilon > 0$ and every $g \in \mathbb{H}^n$,
$K_\varepsilon(g) = K_\varepsilon(1)\,\pi_\lambda(g)$. -/
theorem smoothKernelOp_eq_comp_schrodingerRep {n : ℕ} [NeZero n]
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) {C : ℝ} (hC : 0 ≤ C)
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n), l2Pairing (B_lam f φ) ψ =
      ∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n))
    (hdiff : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ g : HeisenbergHn n,
      smoothKernelOp n k hC hk_bd hk_meas ε hε g =
        smoothKernelOp n k hC hk_bd hk_meas ε hε 1 ∘L schrodingerRep n lam g :=
  smoothKernelOp_eq_comp_schrodingerRep_of_weak lam k hC hk_bd hk_meas
    (isWeakVecX_of_diffProp B_lam lam k hk_rep hdiff)
    (isWeakVecY_of_diffProp B_lam lam k hk_rep hdiff) ε hε

end SmoothPDE

end Papers.arxiv_2610_40508

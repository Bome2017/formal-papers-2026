module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_26846.KortewegMultipliers

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korteweg Fluids: Stress Structure, Gibbs Relation, and Energy Comparison

Formalizes Sections 4.7, 4.8, and 4.9 of *Constitutive Modelling of Korteweg Fluids Using Liu's
Method* (`arXiv:2604.26846v1`), together with a joint intended-domain non-vacuity realization for
a capillary ideal gas with temperature-dependent capillarity and Case 1 dissipative fluxes.

## Main declarations

- `Papers.arxiv_2604_26846.kortewegEqStress`,
  `Papers.arxiv_2604_26846.kortewegEqStressField`,
  `Papers.arxiv_2604_26846.tensor_divergence_equivalent`,
  `Papers.arxiv_2604_26846.dunnSerrinSuperpotential`,
  `Papers.arxiv_2604_26846.korteweg_stress_divergence_equivalent`,
  `Papers.arxiv_2604_26846.kortewegHolographicPotential`,
  `korteweg_classical_holographic_property`: Section 4.7 equilibrium stress structure,
  Dunn–Serrin / Szűcs–Ván
  divergence-equivalence, and classical holographic property.
- `Papers.arxiv_2604_26846.korteweg_partial_s_gradRho`,
  `korteweg_gibbs_differential`: Section 4.8 entropy derivative `\eqref{partial s rho_,k}` and
  generalized
  Gibbs relation `\eqref{Gibsova relacija Kortevegovi fluidi}`.
- `Papers.arxiv_2604_26846.heidaMalekStressEq`,
  `Papers.arxiv_2604_26846.heidaMalekQuadEnergy`,
  `Papers.arxiv_2604_26846.heidaMalekQuadStressEq`,
  `Papers.arxiv_2604_26846.heidaMalek_quad_pressure_eq`,
  `Papers.arxiv_2604_26846.heidaMalek_quad_stress_eq`,
  `korteweg_heidaMalek_stress_equivalence`: Section 4.9 comparison with Heida–Málek decomposed
  internal energy
  (`\eqref{specificna energija_Heida-Malek}`–`\eqref{tenzor napona 2_Heida-Malek}`).
- `Papers.arxiv_2604_26846.kortewegCapillaryIdealGas`,
  `Papers.arxiv_2604_26846.kortewegCapillaryIdealGas_nonvacuous`: joint intended-domain
  non-vacuity theorem verifying thermodynamic relations, Liu multiplier equations, vorticity
  orthogonality, and strict entropy production positivity on a non-constant state.

## Source correspondence

Corresponds to Sections 4.7, 4.8, and 4.9 (lines 1517–1631) of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2604_26846

/-! ### Private spatial calculus helpers -/

private theorem dx_comp_real (i : Fin 3) {g : ℝ → ℝ} {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ g (f t x)) (hf : DifferentiableAt ℝ (f t) x) :
    dx i (fun τ y ↦ g (f τ y)) t x = deriv g (f t x) * dx i f t x := by
  simp only [dx_def]
  have hcomp : HasFDerivAt (fun y ↦ g (f t y))
      ((fderiv ℝ g (f t x)).comp (fderiv ℝ (f t) x)) x := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp x hf.hasFDerivAt
  have hlin : (fderiv ℝ g (f t x)) ((fderiv ℝ (f t) x) (vecBasis i)) =
      (fderiv ℝ g (f t x) 1) * (fderiv ℝ (f t) x) (vecBasis i) := by
    have h1 : (fderiv ℝ g (f t x)) (((fderiv ℝ (f t) x) (vecBasis i)) • (1 : ℝ)) =
        ((fderiv ℝ (f t) x) (vecBasis i)) • (fderiv ℝ g (f t x) 1) :=
      map_smul (fderiv ℝ g (f t x)) ((fderiv ℝ (f t) x) (vecBasis i)) (1 : ℝ)
    rw [mul_comm]
    simpa only [smul_eq_mul, mul_one] using h1
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hlin, ← hg.hasFDerivAt.hasDerivAt.deriv]

private theorem dx_sq (i : Fin 3) {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (f t) x) :
    dx i (fun τ y ↦ f τ y ^ 2) t x = 2 * f t x * dx i f t x := by
  have heq : (fun y ↦ f t y ^ 2) = fun y ↦ f t y * f t y := funext fun y ↦ sq (f t y)
  simp only [dx_def]
  rw [heq]
  have h := dx_mul i hf hf
  simp only [dx_def] at h
  linarith

private theorem contDiffAt_dx_spatial (i : Fin 3) {f : Vec3 → ℝ} {x : Vec3} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) :
    ContDiffAt ℝ m (fun y ↦ dx i (fun _ z ↦ f z) 0 y) x := by
  have hfd : ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right (m := m) (by norm_cast)
  simpa only [dx_def, Function.comp_def, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ (vecBasis i)).contDiff.comp_contDiffAt x hfd

/-! ### Section 4.7: Equilibrium stress structure, divergence-equivalence, and holography -/

/-- Equilibrium stress tensor $t_{ij}^{eq}$ for Korteweg fluids
(`\eqref{tenzor napona equilibrium Kortevegovi fluidi}`):
$t_{ij}^{eq} = -\left[p + \rho \frac{\partial\alpha}{\partial\rho} |\nabla\rho|^2 +
\rho \alpha\,\Delta\rho\right]\delta_{ij} + \alpha\,\rho_{,i}\,\rho_{,j}$. -/
def kortewegEqStress (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ) : Mat3 :=
  fun i j ↦
    -(p + st.rho * pDeriv1 alpha st.rho st.theta * (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
      st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
    alpha st.rho st.theta * st.gradRho i * st.gradRho j

/-- Entrywise evaluation of `kortewegEqStress`. -/
@[simp, grind =]
theorem kortewegEqStress_apply (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ)
    (i j : Fin 3) :
    kortewegEqStress alpha st p i j =
      -(p + st.rho * pDeriv1 alpha st.rho st.theta * (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
        st.rho * alpha st.rho st.theta * matTrace st.hessRho) * kronecker i j +
      alpha st.rho st.theta * st.gradRho i * st.gradRho j := rfl

/-- Symmetry of the Korteweg equilibrium stress tensor `kortewegEqStress`. -/
theorem kortewegEqStress_isSymmetric (alpha : ℝ → ℝ → ℝ) (st : KortewegState) (p : ℝ) :
    IsSymmetricMat (kortewegEqStress alpha st p) := by
  intro i j
  simp only [kortewegEqStress_apply, kronecker_symm i j]
  ring

/-- Spacetime evaluation of `kortewegEqStress` along hydrodynamic fields `F` and pressure field
`pField`. -/
def kortewegEqStressField (alpha : ℝ → ℝ → ℝ) (F : ThermoFluidFields)
    (pField : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) : Mat3 :=
  kortewegEqStress alpha (kState F t x) (pField t x)

/-- Definitional unfolding of `kortewegEqStressField`. -/
@[simp, grind =]
theorem kortewegEqStressField_def (alpha : ℝ → ℝ → ℝ) (F : ThermoFluidFields)
    (pField : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    kortewegEqStressField alpha F pField t x =
      kortewegEqStress alpha (kState F t x) (pField t x) := rfl

/-- General divergence-equivalence for tensor fields (Section 4.7, ): if two
spatially differentiable tensor fields $t^{(1)}_{ij}$ and $t^{(2)}_{ij}$ differ on a spatial
neighborhood of $x$ by $\sum_{k=1}^3 \partial_{x_k} Q_{kij}$, where $Q_{kij}$ is spatially $C^2$
at $x$ and skew-symmetric in $(k, j)$ ($Q_{kij} = -Q_{jik}$), then their spatial divergences
coincide: $\sum_{j=1}^3 \partial_{x_j} t^{(1)}_{ij}(t, x) =
\sum_{j=1}^3 \partial_{x_j} t^{(2)}_{ij}(t, x)$. -/
theorem tensor_divergence_equivalent
    {t1 t2 : ℝ → Vec3 → Mat3} {Q : ℝ → Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {t : ℝ} {x : Vec3}
    (ht1 : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ t1 t y i j) x)
    (ht2 : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ t2 t y i j) x)
    (hQ_c2 : ∀ k i j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ Q t y k i j) x)
    (hQ_skew : ∀ y : Vec3, ∀ k i j : Fin 3, Q t y k i j = -Q t y j i k)
    (hdiff : ∀ᶠ y in nhds x, ∀ i j : Fin 3,
      t1 t y i j - t2 t y i j = ∑ k : Fin 3, dx k (fun τ z ↦ Q τ z k i j) t y) :
    ∀ i : Fin 3,
      ∑ j : Fin 3, dx j (fun τ y ↦ t1 τ y i j) t x =
        ∑ j : Fin 3, dx j (fun τ y ↦ t2 τ y i j) t x := by
  intro i
  have hterm : ∀ j : Fin 3,
      dx j (fun τ y ↦ t1 τ y i j) t x - dx j (fun τ y ↦ t2 τ y i j) t x =
        ∑ k : Fin 3, dx k (dx j (fun τ z ↦ Q τ z k i j)) t x := by
    intro j
    rw [← dx_sub j (ht1 i j) (ht2 i j)]
    have hev : (fun y ↦ t1 t y i j - t2 t y i j) =ᶠ[nhds x]
        fun y ↦ ∑ k : Fin 3, dx k (fun τ z ↦ Q τ z k i j) t y :=
      hdiff.mono fun y hy ↦ hy i j
    have hfd_eq : dx j (fun τ y ↦ t1 τ y i j - t2 τ y i j) t x =
        dx j (fun τ y ↦ ∑ k : Fin 3, dx k (fun σ z ↦ Q σ z k i j) τ y) t x := by
      simp only [dx_def]
      exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (vecBasis j)) hev.fderiv_eq
    rw [hfd_eq, dx_sum Finset.univ j fun k _ ↦
      differentiableAt_dx (f := fun σ z ↦ Q σ z k i j) k (hQ_c2 k i j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact dx_comm j k (hQ_c2 k i j)
  have hskew_sum :
      ∑ j : Fin 3, ∑ k : Fin 3, dx k (dx j (fun τ z ↦ Q τ z k i j)) t x = 0 := by
    have hanti : ∀ k j : Fin 3,
        dx k (dx j (fun τ z ↦ Q τ z k i j)) t x =
          -dx j (dx k (fun τ z ↦ Q τ z j i k)) t x := by
      intro k j
      have hinner : ∀ y : Vec3, dx j (fun τ z ↦ Q τ z k i j) t y =
          -dx j (fun τ z ↦ Q τ z j i k) t y := by
        intro y
        have hfn : (fun z ↦ Q t z k i j) = -(fun z ↦ Q t z j i k) :=
          funext fun z ↦ hQ_skew z k i j
        simp only [dx_def]
        rw [hfn, fderiv_neg]
        rfl
      have houter : dx k (dx j (fun τ z ↦ Q τ z k i j)) t x =
          -dx k (dx j (fun τ z ↦ Q τ z j i k)) t x := by
        have hfn : dx j (fun τ z ↦ Q τ z k i j) t =
            -(fun y ↦ dx j (fun τ z ↦ Q τ z j i k) t y) := funext hinner
        change (fderiv ℝ (dx j (fun τ z ↦ Q τ z k i j) t) x) (vecBasis k) = _
        rw [hfn, fderiv_neg]
        rfl
      rw [houter, dx_comm k j (hQ_c2 j i k)]
    simp only [Fin.sum_univ_three]
    have hdiag : ∀ m : Fin 3, dx m (dx m (fun τ z ↦ Q τ z m i m)) t x = 0 :=
      fun m ↦ by linarith [hanti m m]
    have h00 := hdiag 0
    have h11 := hdiag 1
    have h22 := hdiag 2
    have h01 := hanti 0 1
    have h02 := hanti 0 2
    have h12 := hanti 1 2
    linarith
  have hsub_sum :
      (∑ j : Fin 3, dx j (fun τ y ↦ t1 τ y i j) t x) -
        (∑ j : Fin 3, dx j (fun τ y ↦ t2 τ y i j) t x) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [hterm]
    exact hskew_sum
  exact sub_eq_zero.mp hsub_sum

/-- Dunn–Serrin / Szűcs–Ván superpotential $Q_{kij} = \beta\,(\delta_{ij}\rho_{,k} -
\delta_{ik}\rho_{,j})$ generating the $\nabla\otimes\nabla\rho$ stress tensor equivalence
class (Section 4.7, ). -/
def dunnSerrinSuperpotential (beta : ℝ) (rho : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3)
    (k i j : Fin 3) : ℝ :=
  beta * (kronecker i j * dx k rho t x - kronecker i k * dx j rho t x)

/-- Skew-symmetry $Q_{kij} = -Q_{jik}$ of `dunnSerrinSuperpotential` in $(k, j)$. -/
theorem dunnSerrinSuperpotential_skew (beta : ℝ) (rho : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3)
    (k i j : Fin 3) :
    dunnSerrinSuperpotential beta rho t x k i j =
      -dunnSerrinSuperpotential beta rho t x j i k := by
  simp only [dunnSerrinSuperpotential]
  ring

/-- Divergence of `dunnSerrinSuperpotential` with respect to $x_k$:
$\sum_{k=1}^3 \partial_{x_k} Q_{kij} = \beta\,(\Delta\rho\,\delta_{ij} - \rho_{,ij})$. -/
theorem dunnSerrinSuperpotential_div_eq (beta : ℝ) {rho : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hrho : ContDiffAt ℝ 2 (rho t) x) (i j : Fin 3) :
    ∑ k : Fin 3, dx k (fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) t x =
      beta * (spatialLaplacian rho t x * kronecker i j - spatialHess rho t x i j) := by
  have hterm : ∀ k : Fin 3,
      dx k (fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) t x =
        beta * (kronecker i j * dx k (dx k rho) t x -
          kronecker i k * dx k (dx j rho) t x) := by
    intro k
    have hd_k : DifferentiableAt ℝ (dx k rho t) x := differentiableAt_dx k hrho
    have hd_j : DifferentiableAt ℝ (dx j rho t) x := differentiableAt_dx j hrho
    have h1 := dx_const_mul k beta
      (f := fun τ z ↦ kronecker i j * dx k rho τ z - kronecker i k * dx j rho τ z)
      ((differentiableAt_const _).fun_mul hd_k |>.fun_sub
        ((differentiableAt_const _).fun_mul hd_j))
    have h2 := dx_sub k
      (f := fun τ z ↦ kronecker i j * dx k rho τ z)
      (g := fun τ z ↦ kronecker i k * dx j rho τ z)
      ((differentiableAt_const _).fun_mul hd_k)
      ((differentiableAt_const _).fun_mul hd_j)
    have h3 := dx_const_mul k (kronecker i j) hd_k
    have h4 := dx_const_mul k (kronecker i k) hd_j
    have heq : (fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) =
        fun τ z ↦ beta * (kronecker i j * dx k rho τ z - kronecker i k * dx j rho τ z) := rfl
    rw [heq, h1, h2, h3, h4]
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  simp only [hterm, spatialLaplacian_def, spatialHess_apply, Fin.sum_univ_three,
    kronecker_def]
  fin_cases i <;> fin_cases j <;>
    simp +decide only [Fin.isValue, Fin.zero_eta, Fin.mk_one, h2, ↓reduceIte, mul_one, mul_zero,
      zero_sub]
  all_goals
    try rw [dx_comm 0 1 hrho]
    try rw [dx_comm 0 2 hrho]
    try rw [dx_comm 1 2 hrho]
    ring

/-- Dunn–Serrin / Szűcs–Ván stress tensor equivalence (Section 4.7, ):
adding the Hessian-gradient term $\beta\,(\Delta\rho\,\delta_{ij} - \rho_{,ij})$ to a
$C^1$ stress tensor field $t^{(1)}_{ij}$ (such as `kortewegEqStressField`) leaves its spatial
divergence $\sum_{j=1}^3 \partial_{x_j} t_{ij}$ invariant whenever $\rho$ is spatially $C^3$. -/
theorem korteweg_stress_divergence_equivalent (beta : ℝ)
    {t1 : ℝ → Vec3 → Mat3} {rho : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (ht1 : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ t1 t y i j) x)
    (hrho : ContDiffAt ℝ 3 (rho t) x) :
    let t2 : ℝ → Vec3 → Mat3 := fun τ y i j ↦
      t1 τ y i j - beta * (spatialLaplacian rho τ y * kronecker i j - spatialHess rho τ y i j)
    ∀ i : Fin 3,
      ∑ j : Fin 3, dx j (fun τ y ↦ t2 τ y i j) t x =
        ∑ j : Fin 3, dx j (fun τ y ↦ t1 τ y i j) t x := by
  intro t2
  have hrho2_ev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (rho t) y :=
    (hrho.eventually (by simp)).mono fun _ hy ↦ hy.of_le (by norm_num)
  have hQ_c2 : ∀ k i j : Fin 3,
      ContDiffAt ℝ 2 (fun y ↦ dunnSerrinSuperpotential beta rho t y k i j) x := by
    intro k i j
    have hk : ContDiffAt ℝ 2 (dx k rho t) x :=
      contDiffAt_dx_spatial (f := rho t) (m := 2) k hrho
    have hj : ContDiffAt ℝ 2 (dx j rho t) x :=
      contDiffAt_dx_spatial (f := rho t) (m := 2) j hrho
    exact contDiffAt_const.mul ((contDiffAt_const.mul hk).sub (contDiffAt_const.mul hj))
  have ht2_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ t2 t y i j) x := by
    intro i j
    have hdiff_ev : (fun y ↦ t1 t y i j - t2 t y i j) =ᶠ[nhds x]
        fun y ↦ ∑ k : Fin 3, dx k (fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) t y := by
      filter_upwards [hrho2_ev] with y hy
      simp only [t2, sub_sub_cancel]
      exact (dunnSerrinSuperpotential_div_eq beta hy i j).symm
    have hsum_diff : DifferentiableAt ℝ
        (fun y ↦ ∑ k : Fin 3, dx k (fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) t y)
        x :=
      DifferentiableAt.fun_sum fun k _ ↦
        differentiableAt_dx (f := fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) k
          (hQ_c2 k i j)
    have hsub_diff : DifferentiableAt ℝ (fun y ↦ t1 t y i j - t2 t y i j) x :=
      hsum_diff.congr_of_eventuallyEq hdiff_ev
    have heq : (fun y ↦ t2 t y i j) =
        fun y ↦ t1 t y i j - (t1 t y i j - t2 t y i j) := by
      ext y; ring
    rw [heq]
    exact (ht1 i j).fun_sub hsub_diff
  have hdiff_ev : ∀ᶠ y in nhds x, ∀ i j : Fin 3,
      t1 t y i j - t2 t y i j =
        ∑ k : Fin 3, dx k (fun τ z ↦ dunnSerrinSuperpotential beta rho τ z k i j) t y := by
    filter_upwards [hrho2_ev] with y hy i j
    simp only [t2, sub_sub_cancel]
    exact (dunnSerrinSuperpotential_div_eq beta hy i j).symm
  intro i
  exact (tensor_divergence_equivalent ht1 ht2_diff hQ_c2
    (fun y k a b ↦ dunnSerrinSuperpotential_skew beta rho t y k a b) hdiff_ev i).symm

private theorem differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (deriv f) r := by
  have h1 : DifferentiableAt ℝ (fun u ↦ fderiv ℝ f u 1) r :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp r
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have heq : (fun u ↦ fderiv ℝ f u 1) = deriv f := by
    ext u
    by_cases hu : DifferentiableAt ℝ f u
    · exact hu.hasFDerivAt.hasDerivAt.deriv.symm
    · rw [fderiv_zero_of_not_differentiableAt hu, deriv_zero_of_not_differentiableAt hu, zero_apply]
  rwa [heq] at h1

/-- Exact spatial divergence of `kortewegEqStressField` in the non-dissipative barotropic limit
where $p(\rho) = \rho^2 \psi_0'(\rho)$ and $\alpha(\rho, \theta) = \alpha_0(\rho)$ depends only
on $\rho$. -/
theorem korteweg_eqStress_div_barotropic (psi0 alpha0 : ℝ → ℝ)
    {F : ThermoFluidFields} {t : ℝ} {x : Vec3}
    (hrho : ContDiffAt ℝ 3 (F.rho t) x)
    (hpsi : ContDiffAt ℝ 2 psi0 (F.rho t x))
    (halpha : ContDiffAt ℝ 2 alpha0 (F.rho t x)) :
    let alpha : ℝ → ℝ → ℝ := fun r _ ↦ alpha0 r
    let pField : ℝ → Vec3 → ℝ := fun τ y ↦ F.rho τ y ^ 2 * deriv psi0 (F.rho τ y)
    ∀ i : Fin 3,
      ∑ j : Fin 3, dx j (fun τ y ↦ kortewegEqStressField alpha F pField τ y i j) t x =
        -F.rho t x *
          dx i (fun τ y ↦ psi0 (F.rho τ y) + F.rho τ y * deriv psi0 (F.rho τ y) +
            alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) t x -
        F.rho t x * deriv (deriv alpha0) (F.rho t x) * dx i F.rho t x *
          (∑ k : Fin 3, dx k F.rho t x * dx k F.rho t x) +
        (alpha0 (F.rho t x) - 2 * F.rho t x * deriv alpha0 (F.rho t x)) *
          (∑ k : Fin 3, dx k F.rho t x * dx i (dx k F.rho) t x) := by
  intro alpha pField i
  have hrho2 : ContDiffAt ℝ 2 (F.rho t) x := hrho.of_le (by norm_num)
  have hrho1 : DifferentiableAt ℝ (F.rho t) x := hrho2.differentiableAt (by norm_num)
  have hd_psi1 : DifferentiableAt ℝ (deriv psi0) (F.rho t x) :=
    differentiableAt_deriv_of_contDiffAt2 hpsi
  have hd_al0 : DifferentiableAt ℝ alpha0 (F.rho t x) := halpha.differentiableAt (by norm_num)
  have hd_al1 : DifferentiableAt ℝ (deriv alpha0) (F.rho t x) :=
    differentiableAt_deriv_of_contDiffAt2 halpha
  have hp1_alpha : ∀ r th : ℝ, pDeriv1 alpha r th = deriv alpha0 r := by
    intro r th
    rw [pDeriv1_def]
    by_cases hdiff : DifferentiableAt ℝ alpha0 r
    · have hfd' : fderiv ℝ (fun q : ℝ × ℝ ↦ alpha q.1 q.2) (r, th) =
          (fderiv ℝ alpha0 r).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
        (hdiff.hasFDerivAt.comp (r, th) hasFDerivAt_fst).fderiv
      rw [hfd', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
      exact hdiff.hasFDerivAt.hasDerivAt.deriv.symm
    · have hnd : ¬DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ alpha q.1 q.2) (r, th) := fun hd ↦ by
        have hg : DifferentiableAt ℝ (fun u : ℝ ↦ (u, th)) r :=
          differentiableAt_id.prodMk (differentiableAt_const th)
        have hfg :
            DifferentiableAt ℝ ((fun q : ℝ × ℝ ↦ alpha q.1 q.2) ∘ fun u : ℝ ↦ (u, th)) r :=
          hd.comp r hg
        exact hdiff hfg
      rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff,
        zero_apply]
  have hd_grad : ∀ k : Fin 3, DifferentiableAt ℝ (dx k F.rho t) x :=
    fun k ↦ differentiableAt_dx k hrho2
  have hd_hess : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y ↦ spatialHess F.rho t y k l) x := by
    intro k l
    exact differentiableAt_dx l (contDiffAt_dx_spatial (f := F.rho t) (m := 2) k hrho)
  have hd_lap : DifferentiableAt ℝ (spatialLaplacian F.rho t) x :=
    DifferentiableAt.fun_sum fun k _ ↦ hd_hess k k
  have hd_grad_sq : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3, dx k F.rho t y * dx k F.rho t y) x :=
    DifferentiableAt.fun_sum fun k _ ↦ (hd_grad k).fun_mul (hd_grad k)
  have hd_p : DifferentiableAt ℝ (pField t) x :=
    (hrho1.pow 2).fun_mul (hd_psi1.comp x hrho1)
  have hd_al_rho : DifferentiableAt ℝ (fun y ↦ alpha0 (F.rho t y)) x := hd_al0.comp x hrho1
  have hd_dal_rho : DifferentiableAt ℝ (fun y ↦ deriv alpha0 (F.rho t y)) x :=
    hd_al1.comp x hrho1
  have hd_S : DifferentiableAt ℝ (fun y ↦
      pField t y + F.rho t y * deriv alpha0 (F.rho t y) *
        (∑ k : Fin 3, dx k F.rho t y * dx k F.rho t y) +
      F.rho t y * alpha0 (F.rho t y) * spatialLaplacian F.rho t y) x :=
    (hd_p.fun_add ((hrho1.fun_mul hd_dal_rho).fun_mul hd_grad_sq)).fun_add
      ((hrho1.fun_mul hd_al_rho).fun_mul hd_lap)
  have hterm : ∀ j : Fin 3,
      dx j (fun τ y ↦ kortewegEqStressField alpha F pField τ y i j) t x =
        -kronecker i j * dx j (fun τ y ↦
          pField τ y + F.rho τ y * deriv alpha0 (F.rho τ y) *
            (∑ k : Fin 3, dx k F.rho τ y * dx k F.rho τ y) +
          F.rho τ y * alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) t x +
        dx j (fun τ y ↦ alpha0 (F.rho τ y) * dx i F.rho τ y * dx j F.rho τ y) t x := by
    intro j
    have heq : (fun τ y ↦ kortewegEqStressField alpha F pField τ y i j) =
        fun τ y ↦
          (-kronecker i j) * (pField τ y + F.rho τ y * deriv alpha0 (F.rho τ y) *
            (∑ k : Fin 3, dx k F.rho τ y * dx k F.rho τ y) +
            F.rho τ y * alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) +
          alpha0 (F.rho τ y) * dx i F.rho τ y * dx j F.rho τ y := by
      ext τ y
      simp only [kortewegEqStressField_def, kortewegEqStress_apply, kState_rho, kState_gradRho,
        kState_hessRho, spatialGrad_apply, hp1_alpha, alpha, spatialLaplacian_def, matTrace_def]
      ring
    rw [heq, dx_add j ((differentiableAt_const _).fun_mul hd_S)
      ((hd_al_rho.fun_mul (hd_grad i)).fun_mul (hd_grad j)),
      dx_const_mul j (-kronecker i j) hd_S]
  have hsum_S :
      ∑ j : Fin 3, -kronecker i j * dx j (fun τ y ↦
        pField τ y + F.rho τ y * deriv alpha0 (F.rho τ y) *
          (∑ k : Fin 3, dx k F.rho τ y * dx k F.rho τ y) +
        F.rho τ y * alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) t x =
      -dx i (fun τ y ↦
        pField τ y + F.rho τ y * deriv alpha0 (F.rho τ y) *
          (∑ k : Fin 3, dx k F.rho τ y * dx k F.rho τ y) +
        F.rho τ y * alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) t x := by
    simp only [Fin.sum_univ_three, kronecker_def]
    fin_cases i <;> simp
  have hdx_S :
      dx i (fun τ y ↦
        pField τ y + F.rho τ y * deriv alpha0 (F.rho τ y) *
          (∑ k : Fin 3, dx k F.rho τ y * dx k F.rho τ y) +
        F.rho τ y * alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) t x =
      (2 * F.rho t x * dx i F.rho t x * deriv psi0 (F.rho t x) +
        F.rho t x ^ 2 * (deriv (deriv psi0) (F.rho t x) * dx i F.rho t x)) +
      ((dx i F.rho t x * deriv alpha0 (F.rho t x) +
        F.rho t x * (deriv (deriv alpha0) (F.rho t x) * dx i F.rho t x)) *
          (∑ k : Fin 3, dx k F.rho t x * dx k F.rho t x) +
        F.rho t x * deriv alpha0 (F.rho t x) *
          (∑ k : Fin 3, 2 * dx k F.rho t x * dx i (dx k F.rho) t x)) +
      ((dx i F.rho t x * alpha0 (F.rho t x) +
        F.rho t x * (deriv alpha0 (F.rho t x) * dx i F.rho t x)) *
          spatialLaplacian F.rho t x +
        F.rho t x * alpha0 (F.rho t x) * dx i (spatialLaplacian F.rho) t x) := by
    rw [dx_add i (hd_p.fun_add ((hrho1.fun_mul hd_dal_rho).fun_mul hd_grad_sq))
      ((hrho1.fun_mul hd_al_rho).fun_mul hd_lap),
      dx_add i hd_p ((hrho1.fun_mul hd_dal_rho).fun_mul hd_grad_sq),
      dx_mul i (hrho1.pow 2) (hd_psi1.comp x hrho1),
      dx_sq i hrho1, dx_comp_real i hd_psi1 hrho1,
      dx_mul i (hrho1.fun_mul hd_dal_rho) hd_grad_sq,
      dx_mul i hrho1 hd_dal_rho, dx_comp_real i hd_al1 hrho1,
      dx_sum Finset.univ i fun k _ ↦ (hd_grad k).fun_mul (hd_grad k),
      dx_mul i (hrho1.fun_mul hd_al_rho) hd_lap,
      dx_mul i hrho1 hd_al_rho, dx_comp_real i hd_al0 hrho1]
    have hgrad_k : ∀ k : Fin 3,
        dx i (fun τ y ↦ dx k F.rho τ y * dx k F.rho τ y) t x =
          2 * dx k F.rho t x * dx i (dx k F.rho) t x := by
      intro k
      rw [dx_mul i (hd_grad k) (hd_grad k)]
      ring
    simp only [hgrad_k]
  have hdx_dyad : ∀ j : Fin 3,
      dx j (fun τ y ↦ alpha0 (F.rho τ y) * dx i F.rho τ y * dx j F.rho τ y) t x =
        deriv alpha0 (F.rho t x) * dx j F.rho t x * dx i F.rho t x * dx j F.rho t x +
        alpha0 (F.rho t x) * dx i (dx j F.rho) t x * dx j F.rho t x +
        alpha0 (F.rho t x) * dx i F.rho t x * dx j (dx j F.rho) t x := by
    intro j
    rw [dx_mul j (hd_al_rho.fun_mul (hd_grad i)) (hd_grad j),
      dx_mul j hd_al_rho (hd_grad i), dx_comp_real j hd_al0 hrho1,
      dx_comm j i hrho2]
    ring
  have hdx_pot :
      dx i (fun τ y ↦ psi0 (F.rho τ y) + F.rho τ y * deriv psi0 (F.rho τ y) +
        alpha0 (F.rho τ y) * spatialLaplacian F.rho τ y) t x =
      deriv psi0 (F.rho t x) * dx i F.rho t x +
      (dx i F.rho t x * deriv psi0 (F.rho t x) +
        F.rho t x * (deriv (deriv psi0) (F.rho t x) * dx i F.rho t x)) +
      (deriv alpha0 (F.rho t x) * dx i F.rho t x * spatialLaplacian F.rho t x +
        alpha0 (F.rho t x) * dx i (spatialLaplacian F.rho) t x) := by
    rw [dx_add i ((hpsi.differentiableAt (by norm_num)).comp x hrho1 |>.fun_add
        (hrho1.fun_mul (hd_psi1.comp x hrho1))) (hd_al_rho.fun_mul hd_lap),
      dx_add i ((hpsi.differentiableAt (by norm_num)).comp x hrho1)
        (hrho1.fun_mul (hd_psi1.comp x hrho1)),
      dx_comp_real i (hpsi.differentiableAt (by norm_num)) hrho1,
      dx_mul i hrho1 (hd_psi1.comp x hrho1), dx_comp_real i hd_psi1 hrho1,
      dx_mul i hd_al_rho hd_lap, dx_comp_real i hd_al0 hrho1]
  simp_rw [hterm, Finset.sum_add_distrib, hsum_S, hdx_S, hdx_dyad, hdx_pot]
  simp only [spatialLaplacian_def, spatialHess_apply, Fin.sum_univ_three]
  ring

/-- Holographic scalar potential $\Phi$ in the classical non-dissipative barotropic Korteweg
regime $\alpha(\rho) = c\,\rho$ (with $c = -A_0$ in Heida–Málek's capillary energy
$e = e_0(\rho) + \frac{1}{2}A_0|\nabla\rho|^2$):
$\Phi = \psi_0(\rho) + \rho\,\psi_0'(\rho) + \frac{1}{2}c\,|\nabla\rho|^2 + c\,\rho\,\Delta\rho$. -/
def kortewegHolographicPotential (psi0 : ℝ → ℝ) (c : ℝ) (rho : ℝ → Vec3 → ℝ)
    (t : ℝ) (x : Vec3) : ℝ :=
  psi0 (rho t x) + rho t x * deriv psi0 (rho t x) +
    (1 / 2 : ℝ) * c * (∑ k : Fin 3, dx k rho t x * dx k rho t x) +
    c * rho t x * spatialLaplacian rho t x

/-- Classical holographic property (Section 4.7, , line 1523): in the
non-dissipative barotropic limit where $p(\rho) = \rho^2 \psi_0'(\rho)$ and
$\alpha(\rho) = c\,\rho$ (constant-capillarity regime $c = -A_0$), the divergence of the
equilibrium stress tensor takes the holographic mass-point form
$\sum_{j=1}^3 \partial_{x_j} t_{ij}^{eq} = -\rho\,\partial_{x_i}\Phi =
\rho\,\partial_{x_i}(-\Phi)$. -/
theorem korteweg_classical_holographic_property (psi0 : ℝ → ℝ) (c : ℝ)
    {F : ThermoFluidFields} {t : ℝ} {x : Vec3}
    (hrho : ContDiffAt ℝ 3 (F.rho t) x)
    (hpsi : ContDiffAt ℝ 2 psi0 (F.rho t x)) :
    let alpha : ℝ → ℝ → ℝ := fun r _ ↦ c * r
    let pField : ℝ → Vec3 → ℝ := fun τ y ↦ F.rho τ y ^ 2 * deriv psi0 (F.rho τ y)
    let Phi : ℝ → Vec3 → ℝ := kortewegHolographicPotential psi0 c F.rho
    ∀ i : Fin 3,
      (∑ j : Fin 3, dx j (fun τ y ↦ kortewegEqStressField alpha F pField τ y i j) t x =
          -F.rho t x * dx i Phi t x) ∧
        (∑ j : Fin 3, dx j (fun τ y ↦ kortewegEqStressField alpha F pField τ y i j) t x =
          F.rho t x * dx i (fun τ y ↦ -Phi τ y) t x) := by
  intro alpha pField Phi i
  have hbaro := korteweg_eqStress_div_barotropic psi0 (fun r ↦ c * r) hrho hpsi
    ((contDiffAt_const (c := c)).mul contDiffAt_id) i
  have hrho2 : ContDiffAt ℝ 2 (F.rho t) x := hrho.of_le (by norm_num)
  have hrho1 : DifferentiableAt ℝ (F.rho t) x := hrho2.differentiableAt (by norm_num)
  have hd_grad : ∀ k : Fin 3, DifferentiableAt ℝ (dx k F.rho t) x :=
    fun k ↦ differentiableAt_dx k hrho2
  have hd_hess : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y ↦ spatialHess F.rho t y k l) x := by
    intro k l
    exact differentiableAt_dx l (contDiffAt_dx_spatial (f := F.rho t) (m := 2) k hrho)
  have hd_lap : DifferentiableAt ℝ (spatialLaplacian F.rho t) x :=
    DifferentiableAt.fun_sum fun k _ ↦ hd_hess k k
  have hd_grad_sq : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3, dx k F.rho t y * dx k F.rho t y) x :=
    DifferentiableAt.fun_sum fun k _ ↦ (hd_grad k).fun_mul (hd_grad k)
  have hd_psi0 : DifferentiableAt ℝ (fun y ↦ psi0 (F.rho t y)) x :=
    (hpsi.differentiableAt (by norm_num)).comp x hrho1
  have hd_psi1 : DifferentiableAt ℝ (deriv psi0) (F.rho t x) :=
    differentiableAt_deriv_of_contDiffAt2 hpsi
  have hd_part1 : DifferentiableAt ℝ
      (fun y ↦ psi0 (F.rho t y) + F.rho t y * deriv psi0 (F.rho t y) +
        (c * F.rho t y) * spatialLaplacian F.rho t y) x :=
    (hd_psi0.fun_add (hrho1.fun_mul (hd_psi1.comp x hrho1))).fun_add
      (((differentiableAt_const c).fun_mul hrho1).fun_mul hd_lap)
  have hd_part2 : DifferentiableAt ℝ
      (fun y ↦ (1 / 2 : ℝ) * c * (∑ k : Fin 3, dx k F.rho t y * dx k F.rho t y)) x :=
    (differentiableAt_const ((1 / 2 : ℝ) * c)).fun_mul hd_grad_sq
  have hPhi_eq : Phi = fun τ y ↦
      (psi0 (F.rho τ y) + F.rho τ y * deriv psi0 (F.rho τ y) +
        (c * F.rho τ y) * spatialLaplacian F.rho τ y) +
      (1 / 2 : ℝ) * c * (∑ k : Fin 3, dx k F.rho τ y * dx k F.rho τ y) := by
    ext τ y
    simp only [Phi, kortewegHolographicPotential]
    ring
  have hdx_Phi : dx i Phi t x =
      dx i (fun τ y ↦ psi0 (F.rho τ y) + F.rho τ y * deriv psi0 (F.rho τ y) +
        (c * F.rho τ y) * spatialLaplacian F.rho τ y) t x +
      (1 / 2 : ℝ) * c * (∑ k : Fin 3, 2 * dx k F.rho t x * dx i (dx k F.rho) t x) := by
    rw [hPhi_eq, dx_add i hd_part1 hd_part2, dx_const_mul i ((1 / 2 : ℝ) * c) hd_grad_sq,
      dx_sum Finset.univ i fun k _ ↦ (hd_grad k).fun_mul (hd_grad k)]
    have hgrad_k : ∀ k : Fin 3,
        dx i (fun τ y ↦ dx k F.rho τ y * dx k F.rho τ y) t x =
          2 * dx k F.rho t x * dx i (dx k F.rho) t x := by
      intro k
      rw [dx_mul i (hd_grad k) (hd_grad k)]
      ring
    simp only [hgrad_k]
  have hderiv_cr : ∀ r : ℝ, deriv (fun u : ℝ ↦ c * u) r = c := fun _ ↦ by simp
  have hderiv2_cr : deriv (deriv (fun u : ℝ ↦ c * u)) (F.rho t x) = 0 := by
    have heq : deriv (fun u : ℝ ↦ c * u) = fun _ ↦ c := funext hderiv_cr
    rw [heq, deriv_const]
  have hmain :
      ∑ j : Fin 3, dx j (fun τ y ↦ kortewegEqStressField alpha F pField τ y i j) t x =
        -F.rho t x * dx i Phi t x := by
    have h2 : (∑ k : Fin 3, 2 * dx k F.rho t x * dx i (dx k F.rho) t x) =
        2 * (∑ k : Fin 3, dx k F.rho t x * dx i (dx k F.rho) t x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hbaro, hdx_Phi, hderiv_cr, hderiv2_cr, h2]
    ring
  refine ⟨hmain, ?_⟩
  have hneg : dx i (fun τ y ↦ -Phi τ y) t x = -dx i Phi t x := by
    change (fderiv ℝ (-(fun y ↦ Phi t y)) x) (vecBasis i) = _
    rw [fderiv_neg]
    rfl
  rw [hmain, hneg]
  ring

/-! ### Section 4.8: Generalized Gibbs relation for Korteweg fluids -/

/-- Partial entropy derivative with respect to $\rho_{,k}$ (`\eqref{partial s rho_,k}`):
$\frac{\partial s}{\partial \rho_{,k}} = \frac{1}{\theta} \frac{\alpha(\rho,\theta)}{\rho}
\frac{\partial \rho}{\partial x_k}$. -/
theorem korteweg_partial_s_gradRho {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (alpha : ℝ → ℝ → ℝ) {k : Fin 3}
    (hrho : st.rho ≠ 0) (htheta : st.theta ≠ 0)
    (hthermo : KortewegThermoRelations C st)
    (hTrho_k : kCoeffDtGradRho st C L k = 0)
    (hlamE : L.lamE = 1 / st.theta)
    (hlamGrad : L.lamGradRho k = (1 / st.theta) * alpha st.rho st.theta * st.gradRho k) :
    subDGradRho k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) =
      (1 / st.theta) * (alpha st.rho st.theta / st.rho) * st.gradRho k := by
  rw [kCoeffDtGradRho_def, kortewegTotalGradRho_def] at hTrho_k
  rw [kortewegThermoRelations_iff] at hthermo
  rw [hthermo.1, hlamE, hlamGrad] at hTrho_k
  have hmul : st.rho * subDGradRho k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) =
      (1 / st.theta) * alpha st.rho st.theta * st.gradRho k := by
    linarith
  have hdiv := congrArg (· / st.rho) hmul
  dsimp only at hdiv
  rw [mul_div_cancel_left₀ _ hrho] at hdiv
  rw [hdiv]
  field_simp [hrho, htheta]

/-- Generalized Gibbs differential relation for Korteweg fluids
(`\eqref{Gibsova relacija Kortevegovi fluidi}`): along any differentiable curve
$\gamma : \mathbb{R} \to \mathcal{C}$ at $\tau$ where `C` is state-space differentiable,
`KortewegThermoRelations C (γ τ)` holds, $s_{\mathrm{base}}$ is independent of $\rho_{,kl}$,
$\theta_{,k}$, and $D_{kl}$, and $\partial s/\partial\rho_{,k}$ satisfies
`\eqref{partial s rho_,k}`,
$$\theta\,\frac{\mathrm{d}s}{\mathrm{d}\tau} = \frac{\mathrm{d}e}{\mathrm{d}\tau} -
\frac{p}{\rho^2}\,\frac{\mathrm{d}\rho}{\mathrm{d}\tau} +
\frac{\alpha(\rho,\theta)}{\rho}
\sum_{k=1}^3 \rho_{,k}\,\frac{\mathrm{d}\rho_{,k}}{\mathrm{d}\tau}.$$ -/
theorem korteweg_gibbs_differential {C : KortewegConstitutive}
    (alpha : ℝ → ℝ → ℝ) {γ : ℝ → KortewegState} {τ : ℝ}
    (hγ : DifferentiableAt ℝ γ τ)
    (htheta : (γ τ).theta ≠ 0)
    (he : DifferentiableAt ℝ C.eFn (γ τ))
    (hs : DifferentiableAt ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2)
      (C.eFn (γ τ), kortewegSubStateOf (γ τ)))
    (hthermo : KortewegThermoRelations C (γ τ))
    (hs_hess : ∀ k l : Fin 3,
      subDHessRho k l C.sBaseFn (C.eFn (γ τ)) (kortewegSubStateOf (γ τ)) = 0)
    (hs_gradTh : ∀ k : Fin 3,
      subDGradTheta k C.sBaseFn (C.eFn (γ τ)) (kortewegSubStateOf (γ τ)) = 0)
    (hs_strain : ∀ k l : Fin 3,
      subDStrain k l C.sBaseFn (C.eFn (γ τ)) (kortewegSubStateOf (γ τ)) = 0)
    (hs_gradRho : ∀ k : Fin 3,
      subDGradRho k C.sBaseFn (C.eFn (γ τ)) (kortewegSubStateOf (γ τ)) =
        (1 / (γ τ).theta) * (alpha (γ τ).rho (γ τ).theta / (γ τ).rho) * (γ τ).gradRho k) :
    (γ τ).theta * deriv (fun t ↦ C.sTotalFn (γ t)) τ =
      deriv (fun t ↦ C.eFn (γ t)) τ -
        (C.pFn (γ τ) / (γ τ).rho ^ 2) * deriv (fun t ↦ (γ t).rho) τ +
        (alpha (γ τ).rho (γ τ).theta / (γ τ).rho) *
          ∑ k : Fin 3, (γ τ).gradRho k * deriv (fun t ↦ (γ t).gradRho k) τ := by
  let v : KortewegState := deriv γ τ
  have hv_rho : deriv (fun t ↦ (γ t).rho) τ = v.rho :=
    (ksProjRhoCLM.hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt).deriv
  have hv_gradRho : ∀ k : Fin 3, deriv (fun t ↦ (γ t).gradRho k) τ = v.gradRho k := by
    intro k
    have h := (((vecCoordCLM k).comp ksProjGradRhoCLM).hasFDerivAt.comp_hasDerivAt
      τ hγ.hasDerivAt).deriv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ksProjGradRhoCLM_apply,
      vecCoordCLM_apply] using h
  have hv_e : deriv (fun t ↦ C.eFn (γ t)) τ = ksDirDeriv C.eFn (γ τ) v :=
    (he.hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt).deriv
  have hv_s : deriv (fun t ↦ C.sTotalFn (γ t)) τ = ksDirDeriv C.sTotalFn (γ τ) v :=
    ((k_sTotalFn_diffAt he hs).hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt).deriv
  have hexp_s : ksDirDeriv C.sTotalFn (γ τ) v =
      v.rho * C.totalRho (γ τ) +
        (∑ k : Fin 3, v.gradRho k * C.totalGradRho k (γ τ)) +
        (∑ k : Fin 3, ∑ l : Fin 3, v.hessRho k l * C.totalHessRho k l (γ τ)) +
        v.theta * C.totalTheta (γ τ) +
        (∑ k : Fin 3, v.gradTheta k * C.totalGradTheta k (γ τ)) +
        (∑ k : Fin 3, ∑ l : Fin 3, v.strain k l * C.totalStrain k l (γ τ)) := by
    rw [ksDirDeriv_def, clm_kState_apply]
    simp only [← ksDirDeriv_def, ← ksDRho_def, ← ksDGradRho_def, ← ksDHessRho_def,
      ← ksDTheta_def, ← ksDGradTheta_def, ← ksDStrain_def,
      ksDRho_sTotalFn C he hs, ksDGradRho_sTotalFn C _ he hs, ksDHessRho_sTotalFn C _ _ he hs,
      ksDTheta_sTotalFn C he hs, ksDGradTheta_sTotalFn C _ he hs, ksDStrain_sTotalFn C _ _ he hs,
      smul_eq_mul]
  have hexp_e : ksDirDeriv C.eFn (γ τ) v =
      v.rho * ksDRho C.eFn (γ τ) +
        (∑ k : Fin 3, v.gradRho k * ksDGradRho k C.eFn (γ τ)) +
        (∑ k : Fin 3, ∑ l : Fin 3, v.hessRho k l * ksDHessRho k l C.eFn (γ τ)) +
        v.theta * ksDTheta C.eFn (γ τ) +
        (∑ k : Fin 3, v.gradTheta k * ksDGradTheta k C.eFn (γ τ)) +
        (∑ k : Fin 3, ∑ l : Fin 3, v.strain k l * ksDStrain k l C.eFn (γ τ)) := by
    rw [ksDirDeriv_def, clm_kState_apply]
    simp only [← ksDirDeriv_def, ← ksDRho_def, ← ksDGradRho_def, ← ksDHessRho_def,
      ← ksDTheta_def, ← ksDGradTheta_def, ← ksDStrain_def, smul_eq_mul]
  rw [hv_s, hv_e, hv_rho, hexp_s, hexp_e]
  simp only [hv_gradRho, kortewegTotalRho_def, kortewegTotalGradRho_def,
    kortewegTotalHessRho_def, kortewegTotalTheta_def, kortewegTotalGradTheta_def,
    kortewegTotalStrain_def, hs_hess, hs_gradTh, hs_strain, hs_gradRho, add_zero]
  rw [kortewegThermoRelations_iff] at hthermo
  rw [hthermo.1, hthermo.2]
  simp only [Fin.sum_univ_three]
  field_simp [htheta]
  ring

/-! ### Section 4.9: Comparison with Heida–Málek decomposed internal energy -/

/-- Partial derivative $\partial \hat{e}/\partial\rho$ of a Heida–Málek gradient energy
$\hat{e}(\rho, \nabla\rho)$. -/
def hmDRho (eHat : ℝ → Vec3 → ℝ) (rho : ℝ) (g : Vec3) : ℝ :=
  fderiv ℝ (fun p : ℝ × Vec3 ↦ eHat p.1 p.2) (rho, g) (1, 0)

/-- Partial derivative $\partial \hat{e}/\partial\rho_{,k}$ of a Heida–Málek gradient energy
$\hat{e}(\rho, \nabla\rho)$. -/
def hmDGradRho (k : Fin 3) (eHat : ℝ → Vec3 → ℝ) (rho : ℝ) (g : Vec3) : ℝ :=
  fderiv ℝ (fun p : ℝ × Vec3 ↦ eHat p.1 p.2) (rho, g) (0, vecBasis k)

/-- Equilibrium stress tensor in the Heida–Málek energy-decomposed formulation
(`\eqref{tenzor napona_Heida-Malek}`):
$t_{ij}^{eq} = \left[-p_0 - \rho^2 \frac{\partial\hat{e}}{\partial\rho} +
\rho \frac{\partial}{\partial x_k}\left(\rho \frac{\partial\hat{e}}{\partial\rho_{,k}}\right)
\right]\delta_{ij} -
\rho \frac{\partial\hat{e}}{\partial\rho_{,i}}\frac{\partial\rho}{\partial x_j}$. -/
def heidaMalekStressEq (H : HeidaMalekEnergy) (F : ThermoFluidFields)
    (t : ℝ) (x : Vec3) : Mat3 :=
  fun i j ↦
    (-H.p0Fn (F.rho t x) (F.theta t x) -
      F.rho t x ^ 2 * hmDRho H.eHatFn (F.rho t x) (spatialGrad F.rho t x) +
      F.rho t x * ∑ k : Fin 3, dx k (fun τ y ↦
        F.rho τ y * hmDGradRho k H.eHatFn (F.rho τ y) (spatialGrad F.rho τ y)) t x) *
      kronecker i j -
    F.rho t x * hmDGradRho i H.eHatFn (F.rho t x) (spatialGrad F.rho t x) * dx j F.rho t x

/-- Quadratic Heida–Málek capillary internal energy
(`\eqref{specificna energija kvadratna_Heida-Malek}`):
$e(\rho, \theta, \nabla\rho) = e_0(\rho, \theta) + \frac{1}{2} A(\rho) |\nabla\rho|^2$. -/
def heidaMalekQuadEnergy (e0 : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : HeidaMalekEnergy where
  e0Fn := e0
  eHatFn rho g := (1 / 2 : ℝ) * A rho * ∑ k : Fin 3, g k * g k

/-- Equilibrium stress tensor for the quadratic Heida–Málek internal energy
(`\eqref{tenzor napona 2_Heida-Malek}`):
$t_{ij}^{eq} = \left[-p_0 + \frac{\partial}{\partial\rho}\left(\frac{1}{2}\rho^2 A(\rho)\right)
|\nabla\rho|^2 + \rho^2 A(\rho)\,\Delta\rho\right]\delta_{ij} -
\rho A(\rho)\,\rho_{,i}\,\rho_{,j}$. -/
def heidaMalekQuadStressEq (e0 : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (st : KortewegState) : Mat3 :=
  fun i j ↦
    (-st.rho ^ 2 * pDeriv1 e0 st.rho st.theta +
      deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * A r) st.rho *
        (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
      st.rho ^ 2 * A st.rho * matTrace st.hessRho) * kronecker i j -
    st.rho * A st.rho * st.gradRho i * st.gradRho j

/-- Entrywise evaluation of `heidaMalekQuadStressEq`. -/
@[simp, grind =]
theorem heidaMalekQuadStressEq_apply (e0 : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (st : KortewegState)
    (i j : Fin 3) :
    heidaMalekQuadStressEq e0 A st i j =
      (-st.rho ^ 2 * pDeriv1 e0 st.rho st.theta +
        deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * A r) st.rho *
          (∑ k : Fin 3, st.gradRho k * st.gradRho k) +
        st.rho ^ 2 * A st.rho * matTrace st.hessRho) * kronecker i j -
      st.rho * A st.rho * st.gradRho i * st.gradRho j := rfl

/-- Total pressure identity in the quadratic Heida–Málek energy model (Section 4.9, lines
1614–1617): for $e = e_0(\rho, \theta) + \frac{1}{2}A(\rho)|\nabla\rho|^2$, the total
thermodynamic pressure $p = \rho^2 \frac{\partial e}{\partial\rho}$ decomposes into the
classical pressure $p_0 = \rho^2 \frac{\partial e_0}{\partial\rho}$ plus the Korteweg
pressure $\frac{1}{2}\rho^2 A'(\rho)|\nabla\rho|^2$. -/
theorem heidaMalek_quad_pressure_eq (e0 : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (st : KortewegState)
    (he0 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ e0 p.1 p.2) (st.rho, st.theta))
    (hA : DifferentiableAt ℝ A st.rho) :
    let H := heidaMalekQuadEnergy e0 A
    ksDRho H.totalEnergy st =
      pDeriv1 e0 st.rho st.theta +
        (1 / 2 : ℝ) * deriv A st.rho * (∑ k : Fin 3, st.gradRho k * st.gradRho k) ∧
      st.rho ^ 2 * ksDRho H.totalEnergy st =
        H.p0Fn st.rho st.theta +
          (1 / 2 : ℝ) * st.rho ^ 2 * deriv A st.rho *
            (∑ k : Fin 3, st.gradRho k * st.gradRho k) := by
  intro H
  have he0_comp : HasFDerivAt (fun s : KortewegState ↦ e0 s.rho s.theta)
      ((fderiv ℝ (fun p : ℝ × ℝ ↦ e0 p.1 p.2) (st.rho, st.theta)).comp
        (ksProjRhoCLM.prod ksProjThetaCLM)) st := by
    simpa only [Function.comp_def, ksProjRhoCLM_apply, ksProjThetaCLM_apply] using
      he0.hasFDerivAt.comp st (ksProjRhoCLM.hasFDerivAt.prodMk ksProjThetaCLM.hasFDerivAt)
  have hde0 : ksDRho (fun s : KortewegState ↦ e0 s.rho s.theta) st =
      pDeriv1 e0 st.rho st.theta := by
    rw [ksDRho_def, ksDirDeriv_def, he0_comp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ksProjRhoCLM_apply, ksProjThetaCLM_apply, pDeriv1_def]
    rfl
  have hA_comp : HasFDerivAt (fun s : KortewegState ↦ A s.rho)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv A st.rho)).comp ksProjRhoCLM) st := by
    simpa only [Function.comp_def, ksProjRhoCLM_apply] using
      hA.hasDerivAt.hasFDerivAt.comp st ksProjRhoCLM.hasFDerivAt
  have hdA : ksDRho (fun s : KortewegState ↦ A s.rho) st = deriv A st.rho := by
    rw [ksDRho_def, ksDirDeriv_def, hA_comp.fderiv, ContinuousLinearMap.comp_apply,
      ksProjRhoCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact one_mul _
  have hgk_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun s : KortewegState ↦ s.gradRho k) st := by
    intro k
    have heq : (fun s : KortewegState ↦ s.gradRho k) = ((vecCoordCLM k).comp ksProjGradRhoCLM) := by
      ext s; simp only [ContinuousLinearMap.comp_apply, ksProjGradRhoCLM_apply, vecCoordCLM_apply]
    rw [heq]; exact ((vecCoordCLM k).comp ksProjGradRhoCLM).differentiableAt
  have hks_rho : ksBasisRho = ⟨1, 0, 0, 0, 0, 0⟩ := by
    have h := kState_eq_sum_basis ⟨1, 0, 0, 0, 0, 0⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, one_smul, Finset.sum_const_zero,
      add_zero] at h
    exact h.symm
  have hgk_d : ∀ k : Fin 3, ksDRho (fun s : KortewegState ↦ s.gradRho k) st = 0 := by
    intro k
    have hfn : (fun s : KortewegState ↦ s.gradRho k) = ((vecCoordCLM k).comp ksProjGradRhoCLM) := by
      ext s; simp only [ContinuousLinearMap.comp_apply, ksProjGradRhoCLM_apply, vecCoordCLM_apply]
    rw [ksDRho_def, hfn, ksDirDeriv_clm]
    simp only [ContinuousLinearMap.comp_apply, ksProjGradRhoCLM_apply, vecCoordCLM_apply,
      hks_rho, PiLp.zero_apply]
  have hsum_diff : DifferentiableAt ℝ
      (fun s : KortewegState ↦ ∑ k : Fin 3, s.gradRho k * s.gradRho k) st :=
    DifferentiableAt.fun_sum fun k _ ↦ (hgk_diff k).fun_mul (hgk_diff k)
  have hsum_d : ksDRho (fun s : KortewegState ↦ ∑ k : Fin 3, s.gradRho k * s.gradRho k) st = 0 := by
    rw [ksDRho_def, ksDirDeriv_sum Finset.univ ksBasisRho fun k _ ↦
      (hgk_diff k).fun_mul (hgk_diff k)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ksDirDeriv_mul ksBasisRho (hgk_diff k) (hgk_diff k)]
    simp only [← ksDRho_def, hgk_d k, zero_mul, mul_zero, add_zero]
  have hd_total : ksDRho H.totalEnergy st =
      pDeriv1 e0 st.rho st.theta +
        (1 / 2 : ℝ) * deriv A st.rho * (∑ k : Fin 3, st.gradRho k * st.gradRho k) := by
    have heq : H.totalEnergy = fun s : KortewegState ↦
        e0 s.rho s.theta + (1 / 2 : ℝ) * A s.rho * (∑ k : Fin 3, s.gradRho k * s.gradRho k) := rfl
    have hhalfA : DifferentiableAt ℝ (fun s : KortewegState ↦ (1 / 2 : ℝ) * A s.rho) st :=
      (differentiableAt_const (1 / 2 : ℝ)).fun_mul hA_comp.differentiableAt
    rw [heq, ksDRho_def, ksDirDeriv_add ksBasisRho he0_comp.differentiableAt
      (hhalfA.fun_mul hsum_diff),
      ksDirDeriv_mul ksBasisRho hhalfA hsum_diff,
      ksDirDeriv_const_mul (1 / 2 : ℝ) ksBasisRho hA_comp.differentiableAt]
    simp only [← ksDRho_def, hde0, hdA, hsum_d, mul_zero, add_zero]
  refine ⟨hd_total, ?_⟩
  rw [hd_total, heidaMalek_p0Fn_def]
  dsimp only [H, heidaMalekQuadEnergy]
  ring

private theorem hmQuad_derivs (A : ℝ → ℝ) {r : ℝ} (hA : DifferentiableAt ℝ A r) (g : Vec3) :
    hmDRho (heidaMalekQuadEnergy (fun _ _ ↦ 0) A).eHatFn r g =
      (1 / 2 : ℝ) * deriv A r * (∑ m : Fin 3, g m * g m) ∧
    ∀ k : Fin 3, hmDGradRho k (heidaMalekQuadEnergy (fun _ _ ↦ 0) A).eHatFn r g = A r * g k := by
  have hA1 : HasFDerivAt (fun p : ℝ × Vec3 ↦ (1 / 2 : ℝ) * A p.1)
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv A r)).comp
        (ContinuousLinearMap.fst ℝ ℝ Vec3))) (r, g) := by
    simpa only [Function.comp_def] using
      ((hA.hasDerivAt.hasFDerivAt.comp (r, g) hasFDerivAt_fst).const_mul (1 / 2 : ℝ))
  have hg_m : ∀ m : Fin 3, HasFDerivAt (fun p : ℝ × Vec3 ↦ p.2 m * p.2 m)
      ((g m) • ((vecCoordCLM m).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) +
        (g m) • ((vecCoordCLM m).comp (ContinuousLinearMap.snd ℝ ℝ Vec3))) (r, g) := by
    intro m
    have hm : HasFDerivAt (fun p : ℝ × Vec3 ↦ p.2 m)
        ((vecCoordCLM m).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) (r, g) := by
      simpa only [Function.comp_def, vecCoordCLM_apply] using
        (vecCoordCLM m).hasFDerivAt.comp (r, g) hasFDerivAt_snd
    simpa only [add_comm] using hm.fun_mul hm
  have hsum : HasFDerivAt (fun p : ℝ × Vec3 ↦ ∑ m : Fin 3, p.2 m * p.2 m)
      (∑ m : Fin 3, ((g m) • ((vecCoordCLM m).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) +
        (g m) • ((vecCoordCLM m).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)))) (r, g) :=
    HasFDerivAt.fun_sum fun m _ ↦ hg_m m
  have hprod := hA1.fun_mul hsum
  have heq : (fun p : ℝ × Vec3 ↦ (heidaMalekQuadEnergy (fun _ _ ↦ 0) A).eHatFn p.1 p.2) =
      fun p : ℝ × Vec3 ↦ ((1 / 2 : ℝ) * A p.1) * (∑ m : Fin 3, p.2 m * p.2 m) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmDRho, heq, hprod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, vecCoordCLM_apply, smul_eq_mul,
      PiLp.zero_apply, Fin.sum_univ_three]
    ring
  · intro k
    rw [hmDGradRho, heq, hprod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, vecCoordCLM_apply, vecBasis_apply,
      smul_eq_mul, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring

/-- Evaluation of the Heida–Málek equilibrium stress tensor `heidaMalekStressEq` on the quadratic
energy `heidaMalekQuadEnergy e0 A`, yielding `\eqref{tenzor napona 2_Heida-Malek}`. -/
theorem heidaMalek_quad_stress_eq (e0 : ℝ → ℝ → ℝ) (A : ℝ → ℝ)
    {F : ThermoFluidFields} {t : ℝ} {x : Vec3}
    (hrho : ContDiffAt ℝ 3 (F.rho t) x)
    (hA : ∀ᶠ r in nhds (F.rho t x), DifferentiableAt ℝ A r) :
    heidaMalekStressEq (heidaMalekQuadEnergy e0 A) F t x =
      heidaMalekQuadStressEq e0 A (kState F t x) := by
  ext i j
  have hrho2 : ContDiffAt ℝ 2 (F.rho t) x := hrho.of_le (by norm_num)
  have hrho1 : DifferentiableAt ℝ (F.rho t) x := hrho2.differentiableAt (by norm_num)
  have hAx : DifferentiableAt ℝ A (F.rho t x) := hA.self_of_nhds
  obtain ⟨hd_rho, hd_grad⟩ := hmQuad_derivs A hAx (spatialGrad F.rho t x)
  have hd_A_comp : DifferentiableAt ℝ (fun y ↦ A (F.rho t y)) x := hAx.comp x hrho1
  have hderiv_quad :
      deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * A r) (F.rho t x) =
        F.rho t x * A (F.rho t x) + (1 / 2 : ℝ) * F.rho t x ^ 2 * deriv A (F.rho t x) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ((1 / 2 : ℝ) * (2 * F.rho t x ^ 1))
        (F.rho t x) := (hasDerivAt_pow 2 (F.rho t x)).const_mul (1 / 2 : ℝ)
    have hmul : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * A r)
        ((1 / 2 : ℝ) * (2 * F.rho t x ^ 1) * A (F.rho t x) +
          (1 / 2 : ℝ) * F.rho t x ^ 2 * deriv A (F.rho t x)) (F.rho t x) :=
      h1.mul hAx.hasDerivAt
    rw [hmul.deriv]
    ring
  have hdx_k : ∀ k : Fin 3,
      dx k (fun τ y ↦ F.rho τ y *
        hmDGradRho k (heidaMalekQuadEnergy e0 A).eHatFn (F.rho τ y) (spatialGrad F.rho τ y)) t x =
      (dx k F.rho t x * A (F.rho t x) + F.rho t x * (deriv A (F.rho t x) * dx k F.rho t x)) *
          dx k F.rho t x +
        F.rho t x * A (F.rho t x) * dx k (dx k F.rho) t x := by
    intro k
    have h_ev : (fun y ↦ F.rho t y *
        hmDGradRho k (heidaMalekQuadEnergy e0 A).eHatFn
          (F.rho t y) (spatialGrad F.rho t y)) =ᶠ[nhds x]
        fun y ↦ (F.rho t y * A (F.rho t y)) * dx k F.rho t y := by
      filter_upwards [hrho1.continuousAt.eventually hA] with y hAy
      have hgk := (hmQuad_derivs A hAy (spatialGrad F.rho t y)).2 k
      change F.rho t y *
          hmDGradRho k (heidaMalekQuadEnergy (fun _ _ ↦ 0) A).eHatFn (F.rho t y)
            (spatialGrad F.rho t y) = _
      rw [hgk, spatialGrad_apply]
      ring
    have hfd_eq :
        dx k (fun τ y ↦ F.rho τ y *
          hmDGradRho k (heidaMalekQuadEnergy e0 A).eHatFn (F.rho τ y)
            (spatialGrad F.rho τ y)) t x =
        dx k (fun τ y ↦ (F.rho τ y * A (F.rho τ y)) * dx k F.rho τ y) t x := by
      simp only [dx_def]
      exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (vecBasis k)) h_ev.fderiv_eq
    rw [hfd_eq, dx_mul k (hrho1.fun_mul hd_A_comp) (differentiableAt_dx k hrho2),
      dx_mul k hrho1 hd_A_comp, dx_comp_real k hAx hrho1]
  have hd_rho_val :
      hmDRho (heidaMalekQuadEnergy e0 A).eHatFn (F.rho t x) (spatialGrad F.rho t x) =
        (1 / 2 : ℝ) * deriv A (F.rho t x) * (∑ m : Fin 3, dx m F.rho t x * dx m F.rho t x) :=
    hd_rho
  have hd_grad_i :
      hmDGradRho i (heidaMalekQuadEnergy e0 A).eHatFn (F.rho t x) (spatialGrad F.rho t x) =
        A (F.rho t x) * dx i F.rho t x :=
    hd_grad i
  simp only [heidaMalekStressEq, heidaMalekQuadStressEq_apply, kState_rho, kState_theta,
    kState_gradRho, kState_hessRho]
  rw [hd_rho_val, hd_grad_i]
  simp_rw [hdx_k]
  simp only [heidaMalekQuadEnergy, heidaMalek_p0Fn_def, spatialGrad_apply, spatialHess_apply,
    matTrace_def, hderiv_quad, Fin.sum_univ_three]
  ring

/-- Equivalence between Korteweg equilibrium stress `\eqref{tenzor napona equilibrium
Kortevegovi fluidi}` and Heida–Málek quadratic equilibrium stress
`\eqref{tenzor napona 2_Heida-Malek}` (Section 4.9, lines 1618–1630): when
$e = e_0(\rho, \theta) + \frac{1}{2}A(\rho)|\nabla\rho|^2$, $p = \rho^2 \partial e/\partial\rho$,
and $\alpha(\rho, \theta) = -\rho A(\rho)$, the two equilibrium stress tensors coincide. -/
theorem korteweg_heidaMalek_stress_equivalence (e0 : ℝ → ℝ → ℝ) (A : ℝ → ℝ)
    (st : KortewegState)
    (he0 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ e0 p.1 p.2) (st.rho, st.theta))
    (hA : DifferentiableAt ℝ A st.rho) :
    let H := heidaMalekQuadEnergy e0 A
    let alpha : ℝ → ℝ → ℝ := fun r _ ↦ -r * A r
    let p : ℝ := st.rho ^ 2 * ksDRho H.totalEnergy st
    kortewegEqStress alpha st p = heidaMalekQuadStressEq e0 A st := by
  intro H alpha p
  have hp_eq := (heidaMalek_quad_pressure_eq e0 A st he0 hA).2
  have hp1_alpha : pDeriv1 alpha st.rho st.theta = -A st.rho - st.rho * deriv A st.rho := by
    rw [pDeriv1_def]
    have h1 : HasDerivAt (fun r : ℝ ↦ -r * A r) ((-1 : ℝ) * A st.rho + (-st.rho) * deriv A st.rho)
        st.rho := (hasDerivAt_id st.rho).neg.mul hA.hasDerivAt
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ alpha q.1 q.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ
          ((-1 : ℝ) * A st.rho + (-st.rho) * deriv A st.rho)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (st.rho, st.theta) := by
      simpa only [Function.comp_def, alpha] using
        h1.hasFDerivAt.comp (st.rho, st.theta) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hderiv_quad :
      deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * A r) st.rho =
        st.rho * A st.rho + (1 / 2 : ℝ) * st.rho ^ 2 * deriv A st.rho := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ((1 / 2 : ℝ) * (2 * st.rho ^ 1))
        st.rho := (hasDerivAt_pow 2 st.rho).const_mul (1 / 2 : ℝ)
    have hmul : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * A r)
        ((1 / 2 : ℝ) * (2 * st.rho ^ 1) * A st.rho + (1 / 2 : ℝ) * st.rho ^ 2 * deriv A st.rho)
        st.rho :=
      h1.mul hA.hasDerivAt
    rw [hmul.deriv]
    ring
  ext i j
  dsimp only [p]
  rw [hp_eq]
  simp only [kortewegEqStress_apply, heidaMalekQuadStressEq_apply, heidaMalekQuadEnergy,
    heidaMalek_p0Fn_def, hp1_alpha, hderiv_quad, alpha]
  ring

/-! ### Joint intended-domain non-vacuity: Capillary ideal gas Korteweg fluid -/

/-- Temperature-dependent linear capillary coefficient $\alpha(\rho, \theta) = \alpha_0 +
\alpha_1 \theta$ (Section 4.5, Remark on `\eqref{Konstitutivne relacije Kortevegovi fluidi-1}`). -/
def capillaryAlphaLinear (alpha0 alpha1 : ℝ) (_ theta : ℝ) : ℝ :=
  alpha0 + alpha1 * theta

/-- Case 1 non-equilibrium viscous stress tensor $t_{ij}^* = \nu (\mathrm{tr}\,D)\delta_{ij} +
2\mu D_{ij}^D$ (`\eqref{Konstitutivne relacije Kortevegovi fluidi-1}`). -/
def case1StressFlux (nu mu : ℝ) (st : KortewegState) : Mat3 :=
  fun i j ↦ nu * matTrace st.strain * kronecker i j + 2 * mu * deviatoric st.strain i j

/-- Case 1 non-equilibrium heat flux
$q_k^* = -\kappa\theta_{,k} - \rho(\alpha - \theta\,\partial_\theta\alpha)(\mathrm{tr}\,D)\rho_{,k}$
(`\eqref{Konstitutivne relacije Kortevegovi fluidi-1}`). -/
def case1HeatFlux (alpha : ℝ → ℝ → ℝ) (kappa : ℝ) (st : KortewegState) : Vec3 :=
  WithLp.toLp 2 (fun k ↦
    -kappa * st.gradTheta k -
      st.rho * (alpha st.rho st.theta - st.theta * pDeriv2 alpha st.rho st.theta) *
        matTrace st.strain * st.gradRho k)

/-- Explicit capillary ideal-gas Korteweg constitutive model with specific heat $c_v$, gas constant
$R$, temperature-dependent capillarity $\alpha(\rho, \theta) = \alpha_0 + \alpha_1 \theta$, and
Case 1 dissipative fluxes with transport coefficients $(\nu, \mu, \kappa)$. -/
def kortewegCapillaryIdealGas (cV R alpha0 alpha1 nu mu kappa : ℝ) : KortewegConstitutive where
  eFn st := cV * st.theta - (alpha0 / (2 * st.rho)) * (∑ k : Fin 3, st.gradRho k * st.gradRho k)
  pFn st := R * st.rho * st.theta +
    (1 / 2 : ℝ) * (alpha0 + alpha1 * st.theta) * (∑ k : Fin 3, st.gradRho k * st.gradRho k)
  tFn st := fun i j ↦
    kortewegEqStress (capillaryAlphaLinear alpha0 alpha1) st
      (R * st.rho * st.theta +
        (1 / 2 : ℝ) * (alpha0 + alpha1 * st.theta) *
          (∑ k : Fin 3, st.gradRho k * st.gradRho k)) i j +
    case1StressFlux nu mu st i j
  qFn st := case1HeatFlux (capillaryAlphaLinear alpha0 alpha1) kappa st
  sBaseFn eVal sub :=
    cV * Real.log ((eVal + (alpha0 / (2 * sub.rho)) *
        (∑ k : Fin 3, sub.gradRho k * sub.gradRho k)) / cV) -
      R * Real.log sub.rho +
      (alpha1 / (2 * sub.rho)) * (∑ k : Fin 3, sub.gradRho k * sub.gradRho k)
  phiFn st := WithLp.toLp 2 (fun j ↦
    (1 / st.theta) * (case1HeatFlux (capillaryAlphaLinear alpha0 alpha1) kappa st j +
      st.rho * capillaryAlphaLinear alpha0 alpha1 st.rho st.theta * st.gradRho j *
        matTrace st.strain))

private theorem capIdealGas_alpha_derivs (r th : ℝ) :
    pDeriv1 (capillaryAlphaLinear 0 1) r th = 0 ∧
      pDeriv2 (capillaryAlphaLinear 0 1) r th = 1 := by
  have hfd : HasFDerivAt (fun q : ℝ × ℝ ↦ capillaryAlphaLinear 0 1 q.1 q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, th) := by
    have heq : (fun q : ℝ × ℝ ↦ capillaryAlphaLinear 0 1 q.1 q.2) = Prod.snd := by
      ext q; simp [capillaryAlphaLinear]
    rw [heq]
    exact hasFDerivAt_snd
  rw [pDeriv1_def, pDeriv2_def, hfd.fderiv]
  exact ⟨rfl, rfl⟩

/-- Joint intended-domain non-vacuity realization theorem: on the temperature-dependent capillary
ideal gas `kortewegCapillaryIdealGas 1 1 0 1 1 1 1` (where $\alpha(\rho,\theta) = \theta$,
$\partial\alpha/\partial\theta = 1 \neq 0$, and $\nu = \mu = \kappa = 1 > 0$) evaluated at a
genuinely inhomogeneous, non-static, shearing, thermally stratified state
`st` ($\rho = 2 > 0$, $\theta = 3 > 0$, $\nabla\rho \neq 0$, $\nabla\theta \neq 0$, $D \neq 0$,
$\mathbf{v} \neq 0$), the thermodynamic relations `KortewegThermoRelations C st`, non-degeneracy
$\partial e/\partial\theta \neq 0$, all ten Liu multiplier equations, vorticity orthogonality for
every skew-symmetric tensor $W$, and strict positivity of the entropy production
$\Sigma = \text{kBasicResidualForm st v C L} > 0$ hold simultaneously. -/
theorem kortewegCapillaryIdealGas_nonvacuous :
    let C := kortewegCapillaryIdealGas 1 1 0 1 1 1 1
    let st : KortewegState := ⟨2, vecBasis 0, matBasis 0 0, 3, vecBasis 1, matBasis 0 0⟩
    let v : Vec3 := vecBasis 2
    let L : KortewegMultipliers :=
      { lamRho := -(1 / st.theta) * (C.eFn st - st.theta * C.sTotalFn st +
          C.pFn st / st.rho - (1 / 2 : ℝ) * ‖v‖ ^ 2)
        lamV := -(1 / st.theta) • v
        lamE := 1 / st.theta
        lamGradRho := WithLp.toLp 2 (fun k ↦
          (1 / st.theta) * capillaryAlphaLinear 0 1 st.rho st.theta * st.gradRho k) }
    0 < st.rho ∧ 0 < st.theta ∧ st.gradRho ≠ 0 ∧ st.gradTheta ≠ 0 ∧
      st.strain ≠ 0 ∧ v ≠ 0 ∧
      ksDTheta C.eFn st ≠ 0 ∧
      KortewegThermoRelations C st ∧
      kCoeffDtRho st v C L = 0 ∧
      (∀ k : Fin 3, kCoeffDtGradRho st C L k = 0) ∧
      (∀ k l : Fin 3, kCoeffDtHessRho st C L k l = 0) ∧
      (∀ i : Fin 3, kCoeffDtV st v L i = 0) ∧
      kCoeffDtTheta st C L = 0 ∧
      (∀ k : Fin 3, kCoeffDtGradTheta st C L k = 0) ∧
      (∀ k l : Fin 3, kCoeffDtStrain st C L k l = 0) ∧
      (∀ j k l : Fin 3, kCoeffDxHessRho st v C L j k l = 0) ∧
      (∀ j k : Fin 3, kCoeffDxGradTheta st v C L j k = 0) ∧
      (∀ j k l : Fin 3, kCoeffDxStrain st v C L j k l = 0) ∧
      (∀ W : Mat3, IsSkewMat W →
        ∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j = 0) ∧
      0 < kBasicResidualForm st v C L := by
  intro C st v L
  have hrho_pos : 0 < st.rho := by norm_num [st]
  have htheta_pos : 0 < st.theta := by norm_num [st]
  have hrho_ne : st.rho ≠ 0 := hrho_pos.ne'
  have htheta_ne : st.theta ≠ 0 := htheta_pos.ne'
  have hgr_ne : st.gradRho ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : Vec3 ↦ w 0) h; simp [st] at h0
  have hgt_ne : st.gradTheta ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun w : Vec3 ↦ w 1) h; simp [st] at h1
  have hst_ne : st.strain ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [st] at h00
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun w : Vec3 ↦ w 2) h; simp [v] at h2
  -- Derivatives of `C.eFn` on `KortewegState`
  have he_fd : HasFDerivAt C.eFn ksProjThetaCLM st := by
    have heq : C.eFn = fun s : KortewegState ↦ ksProjThetaCLM s := by
      ext s; simp [C, kortewegCapillaryIdealGas]
    rw [heq]; exact ksProjThetaCLM.hasFDerivAt
  have he_dir : ∀ dir : KortewegState, ksDirDeriv C.eFn st dir = dir.theta := fun dir ↦ by
    rw [ksDirDeriv_def, he_fd.fderiv]; rfl
  have he_theta : ksDTheta C.eFn st ≠ 0 := by
    rw [ksDTheta_def, he_dir]; exact one_ne_zero
  -- Directional derivatives of `C.sBaseFn` on `ℝ × KortewegSubState`
  let sub0 : KortewegSubState := kortewegSubStateOf st
  have he_val : C.eFn st = 3 := by simp [C, kortewegCapillaryIdealGas, st]
  let subProjRho : KortewegSubState →L[ℝ] ℝ :=
    { toFun := KortewegSubState.rho
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_fst.comp (continuous_induced_dom (f := KortewegSubState.toProd)) }
  let subProjGradRho : KortewegSubState →L[ℝ] Vec3 :=
    { toFun := KortewegSubState.gradRho
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_fst.comp (continuous_snd.comp
        (continuous_induced_dom (f := KortewegSubState.toProd))) }
  have hsub_dir : ∀ d : ℝ × KortewegSubState,
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2) (C.eFn st, sub0) d =
        (1 / 3 : ℝ) * d.1 - (5 / 8 : ℝ) * d.2.rho +
          (1 / 4 : ℝ) * (∑ k : Fin 3, 2 * sub0.gradRho k * d.2.gradRho k) := by
    intro d
    have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := KortewegSubState) (p := (C.eFn st, sub0))
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := KortewegSubState) (p := (C.eFn st, sub0))
    have hρ : HasFDerivAt (fun p : ℝ × KortewegSubState ↦ p.2.rho)
        (subProjRho.comp (ContinuousLinearMap.snd ℝ ℝ KortewegSubState)) (C.eFn st, sub0) :=
      subProjRho.hasFDerivAt.comp (C.eFn st, sub0) hsnd
    have hgk : ∀ k : Fin 3, HasFDerivAt (fun p : ℝ × KortewegSubState ↦ p.2.gradRho k)
        (((vecCoordCLM k).comp subProjGradRho).comp
          (ContinuousLinearMap.snd ℝ ℝ KortewegSubState)) (C.eFn st, sub0) := by
      intro k
      have heq_gk : (fun p : ℝ × KortewegSubState ↦ p.2.gradRho k) =
          (((vecCoordCLM k).comp subProjGradRho).comp
            (ContinuousLinearMap.snd ℝ ℝ KortewegSubState)) := by
        ext p; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          vecCoordCLM_apply]; rfl
      rw [heq_gk]; exact (((vecCoordCLM k).comp subProjGradRho).comp
        (ContinuousLinearMap.snd ℝ ℝ KortewegSubState)).hasFDerivAt
    have hsub0_rho : sub0.rho = 2 := rfl
    have hlogE := (Real.hasDerivAt_log (x := (C.eFn st, sub0).1)
      (by rw [he_val]; norm_num)).comp_hasFDerivAt (C.eFn st, sub0) hfst
    have hlogR := (Real.hasDerivAt_log (x := (C.eFn st, sub0).2.rho)
      (by change sub0.rho ≠ 0; rw [hsub0_rho]; norm_num)).comp_hasFDerivAt (C.eFn st, sub0) hρ
    have hinvR := (hasFDerivAt_inv (x := 2 * (C.eFn st, sub0).2.rho)
      (by change 2 * sub0.rho ≠ 0; rw [hsub0_rho]; norm_num)).comp (C.eFn st, sub0)
        (hρ.const_mul (2 : ℝ))
    have hns : HasFDerivAt
        (fun p : ℝ × KortewegSubState ↦ ∑ k : Fin 3, p.2.gradRho k * p.2.gradRho k)
        (∑ k : Fin 3, _) (C.eFn st, sub0) :=
      HasFDerivAt.fun_sum fun k _ ↦ (hgk k).fun_mul (hgk k)
    have hall := (hlogE.fun_sub hlogR).fun_add (hinvR.fun_mul hns)
    have heq : (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2) =
        fun p : ℝ × KortewegSubState ↦
          (Real.log ∘ Prod.fst) p - (Real.log ∘ fun q : ℝ × KortewegSubState ↦ q.2.rho) p +
            ((fun x ↦ x⁻¹) ∘ fun q : ℝ × KortewegSubState ↦ 2 * q.2.rho) p *
              ∑ k : Fin 3, p.2.gradRho k * p.2.gradRho k := by
      ext p; simp [C, kortewegCapillaryIdealGas, one_div]
    rw [heq, hall.fderiv]
    simp only [Function.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, vecCoordCLM_apply,
      smul_eq_mul, he_val, sub0, kortewegSubStateOf_apply, st, vecBasis_apply, Fin.sum_univ_three]
    rw [show subProjRho d.2 = d.2.rho from rfl, show subProjGradRho d.2 = d.2.gradRho from rfl]
    norm_num
    ring
  -- Verify `KortewegThermoRelations C st`
  have hp_val : C.pFn st = 15 / 2 := by
    simp [C, kortewegCapillaryIdealGas, st, Fin.sum_univ_three]; norm_num
  have hthermo : KortewegThermoRelations C st := by
    rw [kortewegThermoRelations_iff, ksDE_def, subDRho_def]
    change fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2) (C.eFn st, sub0) (1, 0) =
        1 / st.theta ∧
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2) (C.eFn st, sub0)
        (0, subBasisRho) = -(C.pFn st) / (st.rho ^ 2 * st.theta)
    rw [hsub_dir, hsub_dir, hp_val]
    change (1 / 3 : ℝ) * 1 - (5 / 8 : ℝ) * 0 +
        (1 / 4 : ℝ) * (∑ k : Fin 3, 2 * sub0.gradRho k * (0 : Vec3) k) = 1 / st.theta ∧
      (1 / 3 : ℝ) * 0 - (5 / 8 : ℝ) * 1 +
        (1 / 4 : ℝ) * (∑ k : Fin 3, 2 * sub0.gradRho k * (0 : Vec3) k) =
          -(15 / 2) / (st.rho ^ 2 * st.theta)
    simp only [st, Fin.sum_univ_three]
    constructor <;> norm_num
  -- Verify `subD*` values on `C.sBaseFn`
  have hs_gradRho : ∀ k : Fin 3,
      subDGradRho k C.sBaseFn (C.eFn st) sub0 =
        (1 / st.theta) * (capillaryAlphaLinear 0 1 st.rho st.theta / st.rho) * st.gradRho k := by
    intro k
    rw [subDGradRho_def, hsub_dir]
    change (1 / 3 : ℝ) * 0 - (5 / 8 : ℝ) * 0 +
        (1 / 4 : ℝ) * (∑ m : Fin 3, 2 * st.gradRho m * vecBasis k m) =
      (1 / st.theta) * (capillaryAlphaLinear 0 1 st.rho st.theta / st.rho) * st.gradRho k
    simp only [vecBasis_apply, capillaryAlphaLinear, st, Fin.sum_univ_three]
    fin_cases k <;> norm_num
  have hs_zero : ∀ sub : KortewegSubState, sub.rho = 0 → sub.gradRho = 0 →
      fderiv ℝ (fun p : ℝ × KortewegSubState ↦ C.sBaseFn p.1 p.2) (C.eFn st, sub0) (0, sub) = 0 :=
    fun sub h1 h2 ↦ by rw [hsub_dir]; simp [h1, h2]
  have hs_hess : ∀ k l : Fin 3, subDHessRho k l C.sBaseFn (C.eFn st) sub0 = 0 := fun k l ↦ by
    rw [subDHessRho_def]; exact hs_zero _ rfl rfl
  have hs_gradTh : ∀ k : Fin 3, subDGradTheta k C.sBaseFn (C.eFn st) sub0 = 0 := fun k ↦ by
    rw [subDGradTheta_def]; exact hs_zero _ rfl rfl
  have hs_strain : ∀ k l : Fin 3, subDStrain k l C.sBaseFn (C.eFn st) sub0 = 0 := fun k l ↦ by
    rw [subDStrain_def]; exact hs_zero _ rfl rfl
  -- Multiplier values and `kCoeffDt*` equations
  obtain ⟨hth1, hth2⟩ := (kortewegThermoRelations_iff C st).mp hthermo
  have hlamE : L.lamE = 1 / st.theta := rfl
  have hlamV : ∀ i : Fin 3, L.lamV i = -L.lamE * v i := fun i ↦ by
    change (-(1 / st.theta) • v) i = -(1 / st.theta) * v i; rw [PiLp.smul_apply, smul_eq_mul]
  have hlamGrad : ∀ k : Fin 3,
      L.lamGradRho k = (1 / st.theta) * capillaryAlphaLinear 0 1 st.rho st.theta * st.gradRho k :=
    fun _ ↦ rfl
  have hDtRho : kCoeffDtRho st v C L = 0 := by
    rw [kCoeffDtRho_def, kortewegTotalRho_def, vec3_norm_sq_eq_sum]
    have hlamRho0 : L.lamRho = -(1 / st.theta) * (C.eFn st - st.theta * C.sTotalFn st +
        C.pFn st / st.rho - (1 / 2 : ℝ) * (∑ i : Fin 3, v i ^ 2)) := by
      change -(1 / st.theta) * (C.eFn st - st.theta * C.sTotalFn st +
        C.pFn st / st.rho - (1 / 2 : ℝ) * ‖v‖ ^ 2) = _; rw [vec3_norm_sq_eq_sum]
    rw [hth1, hth2, hlamRho0, hlamE]; simp only [hlamV, hlamE, Fin.sum_univ_three]
    field_simp [hrho_ne, htheta_ne]; ring
  have hDtGradRho : ∀ k : Fin 3, kCoeffDtGradRho st C L k = 0 := fun k ↦ by
    rw [kCoeffDtGradRho_def, kortewegTotalGradRho_def]
    change st.rho * (ksDE C.sBaseFn (C.eFn st) sub0 * ksDGradRho k C.eFn st +
        subDGradRho k C.sBaseFn (C.eFn st) sub0) - L.lamE * st.rho * ksDGradRho k C.eFn st -
      L.lamGradRho k = 0
    rw [hth1, hlamE, hs_gradRho k, hlamGrad k]; field_simp [hrho_ne, htheta_ne]; ring
  have hDtHessRho : ∀ k l : Fin 3, kCoeffDtHessRho st C L k l = 0 := fun k l ↦ by
    rw [kCoeffDtHessRho_def, kortewegTotalHessRho_def]
    change st.rho * (ksDE C.sBaseFn (C.eFn st) sub0 * ksDHessRho k l C.eFn st +
        subDHessRho k l C.sBaseFn (C.eFn st) sub0) - L.lamE * st.rho * ksDHessRho k l C.eFn st = 0
    rw [hth1, hlamE, hs_hess k l]; ring
  have hDtV : ∀ i : Fin 3, kCoeffDtV st v L i = 0 := fun i ↦ by rw [kCoeffDtV_def, hlamV i]; ring
  have hDtTheta : kCoeffDtTheta st C L = 0 := by
    rw [kCoeffDtTheta_def, kortewegTotalTheta_def, hth1, hlamE]; ring
  have hDtGradTheta : ∀ k : Fin 3, kCoeffDtGradTheta st C L k = 0 := fun k ↦ by
    rw [kCoeffDtGradTheta_def, kortewegTotalGradTheta_def]
    change st.rho * (ksDE C.sBaseFn (C.eFn st) sub0 * ksDGradTheta k C.eFn st +
        subDGradTheta k C.sBaseFn (C.eFn st) sub0) - L.lamE * st.rho * ksDGradTheta k C.eFn st = 0
    rw [hth1, hlamE, hs_gradTh k]; ring
  have hDtStrain : ∀ k l : Fin 3, kCoeffDtStrain st C L k l = 0 := fun k l ↦ by
    rw [kCoeffDtStrain_def, kortewegTotalStrain_def]
    change st.rho * (ksDE C.sBaseFn (C.eFn st) sub0 * ksDStrain k l C.eFn st +
        subDStrain k l C.sBaseFn (C.eFn st) sub0) - L.lamE * st.rho * ksDStrain k l C.eFn st = 0
    rw [hth1, hlamE, hs_strain k l]; ring
  -- Basis coordinates via `kState_eq_sum_basis`
  have hks_rho : ksBasisRho = ⟨1, 0, 0, 0, 0, 0⟩ := by
    have h := kState_eq_sum_basis ⟨1, 0, 0, 0, 0, 0⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, one_smul, Finset.sum_const_zero,
      add_zero] at h; exact h.symm
  have hks_gradRho : ∀ k : Fin 3, ksBasisGradRho k = ⟨0, vecBasis k, 0, 0, 0, 0⟩ := fun k ↦ by
    have h := kState_eq_sum_basis ⟨0, vecBasis k, 0, 0, 0, 0⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add,
      vecBasis_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h.symm
  have hks_hessRho : ∀ k l : Fin 3, ksBasisHessRho k l = ⟨0, 0, matBasis k l, 0, 0, 0⟩ := by
    intro k l
    have h := kState_eq_sum_basis ⟨0, 0, matBasis k l, 0, 0, 0⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add,
      matBasis_apply, ite_and, ite_smul, one_smul] at h
    rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp [ha]) (fun hk ↦ absurd (Finset.mem_univ k) hk),
      Finset.sum_eq_single l (fun b _ hb ↦ by simp [hb])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)] at h
    simpa using h.symm
  have hks_theta : ksBasisTheta = ⟨0, 0, 0, 1, 0, 0⟩ := by
    have h := kState_eq_sum_basis ⟨0, 0, 0, 1, 0, 0⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, one_smul, Finset.sum_const_zero,
      add_zero, zero_add] at h; exact h.symm
  have hks_gradTheta : ∀ k : Fin 3, ksBasisGradTheta k = ⟨0, 0, 0, 0, vecBasis k, 0⟩ := fun k ↦ by
    have h := kState_eq_sum_basis ⟨0, 0, 0, 0, vecBasis k, 0⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add,
      vecBasis_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h.symm
  have hks_strain : ∀ k l : Fin 3, ksBasisStrain k l = ⟨0, 0, 0, 0, 0, matBasis k l⟩ := fun k l ↦ by
    have h := kState_eq_sum_basis ⟨0, 0, 0, 0, 0, matBasis k l⟩
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add,
      matBasis_apply, ite_and, ite_smul, one_smul] at h
    rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp [ha]) (fun hk ↦ absurd (Finset.mem_univ k) hk),
      Finset.sum_eq_single l (fun b _ hb ↦ by simp [hb])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)] at h
    simpa using h.symm
  -- Directional derivatives of `C.qFn` and `C.phiFn` on `KortewegState`
  have hq_simp : ∀ s : KortewegState, ∀ j : Fin 3,
      C.qFn s j = -s.gradTheta j := by
    intro s j
    have ha := capIdealGas_alpha_derivs s.rho s.theta
    simp [C, kortewegCapillaryIdealGas, case1HeatFlux, capillaryAlphaLinear, ha.2]
  have hphi_simp : ∀ s : KortewegState, ∀ j : Fin 3,
      C.phiFn s j =
        (s.theta)⁻¹ * (-s.gradTheta j + s.rho * s.theta * s.gradRho j * matTrace s.strain) := by
    intro s j
    simp [C, kortewegCapillaryIdealGas, case1HeatFlux, capillaryAlphaLinear,
      capIdealGas_alpha_derivs, one_div]
  have hq_dir : ∀ j : Fin 3, ∀ dir : KortewegState,
      ksDirDeriv (fun s ↦ C.qFn s j) st dir = -dir.gradTheta j := by
    intro j dir
    let Lq : KortewegState →L[ℝ] ℝ := -((vecCoordCLM j).comp ksProjGradThetaCLM)
    have hfn : (fun s : KortewegState ↦ C.qFn s j) = fun s ↦ Lq s := by
      ext s
      simp only [hq_simp, Lq, neg_apply, ContinuousLinearMap.comp_apply, ksProjGradThetaCLM_apply,
        vecCoordCLM_apply]
    rw [hfn, ksDirDeriv_def, Lq.hasFDerivAt.fderiv]
    simp only [Lq, neg_apply, ContinuousLinearMap.comp_apply, ksProjGradThetaCLM_apply,
      vecCoordCLM_apply]
  have hphi_dir : ∀ j : Fin 3, ∀ dir : KortewegState,
      ksDirDeriv (fun s ↦ C.phiFn s j) st dir =
        (1 / 3 : ℝ) * (-dir.gradTheta j +
          3 * (st.gradRho j * matTrace st.strain) * dir.rho +
          3 * (st.rho * matTrace st.strain) * dir.gradRho j +
          3 * (st.rho * st.gradRho j) * matTrace dir.strain) +
        (1 / 9 : ℝ) * st.gradTheta j * dir.theta := by
    intro j dir
    have hinv_th := (hasFDerivAt_inv (x := st.theta) htheta_ne).comp st ksProjThetaCLM.hasFDerivAt
    let dTr : KortewegState →L[ℝ] ℝ :=
      ∑ m : Fin 3, ((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.proj m)).comp
        ksProjStrainCLM
    have hdTr : HasFDerivAt (fun s : KortewegState ↦ matTrace s.strain) dTr st := by
      have heq : (fun s : KortewegState ↦ matTrace s.strain) = fun s ↦ dTr s := by
        ext s; simp [dTr, matTrace_def]
      rw [heq]
      exact dTr.hasFDerivAt
    let Lgr : KortewegState →L[ℝ] ℝ := (vecCoordCLM j).comp ksProjGradRhoCLM
    let Lgt0 : KortewegState →L[ℝ] ℝ := (vecCoordCLM j).comp ksProjGradThetaCLM
    have hgtj := (-Lgt0).hasFDerivAt (x := st)
    have hterm4 :=
      ((ksProjRhoCLM.hasFDerivAt.fun_mul ksProjThetaCLM.hasFDerivAt).fun_mul
        Lgr.hasFDerivAt).fun_mul hdTr
    have hall := hinv_th.fun_mul (hgtj.fun_add hterm4)
    have heq : (fun s : KortewegState ↦ C.phiFn s j) =
        fun s : KortewegState ↦
          ((fun x ↦ x⁻¹) ∘ KortewegState.theta) s *
            ((-Lgt0) s + ksProjRhoCLM s * ksProjThetaCLM s * Lgr s * matTrace s.strain) := by
      ext s
      simp only [hphi_simp, Function.comp_apply, neg_apply, Lgt0, Lgr,
        ContinuousLinearMap.comp_apply, ksProjRhoCLM_apply, ksProjThetaCLM_apply,
        ksProjGradRhoCLM_apply, ksProjGradThetaCLM_apply, vecCoordCLM_apply]
    rw [ksDirDeriv_def, heq, hall.fderiv]
    simp only [Function.comp_apply, dTr, Lgr, Lgt0, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.toSpanSingleton_apply,
      ksProjRhoCLM_apply, ksProjThetaCLM_apply, ksProjGradRhoCLM_apply,
      ksProjGradThetaCLM_apply, ksProjStrainCLM_apply, vecCoordCLM_apply,
      smul_eq_mul, matTrace_def, st, Fin.sum_univ_three]
    fin_cases j <;> simp <;> norm_num <;> ring
  -- Verify `kCoeffDxHessRho`, `kCoeffDxGradTheta`, `kCoeffDxStrain`
  have hDxHessRho : ∀ j k l : Fin 3, kCoeffDxHessRho st v C L j k l = 0 := by
    intro j k l
    have h0 := hDtHessRho k l
    rw [kCoeffDtHessRho_def] at h0
    have h4 : ∀ j : Fin 3, kCoeffDxHessRho st v C L j k l =
        ksDHessRho k l (fun s ↦ C.phiFn s j) st -
          (1 / st.theta) * ksDHessRho k l (fun s ↦ C.qFn s j) st := by
      intro j
      rw [kCoeffDxHessRho_def]
      simp only [hlamV, hlamE, Fin.sum_univ_three] at h0 ⊢
      linear_combination v j * h0
    rw [h4 j]
    simp_rw [ksDHessRho_def, hphi_dir, hq_dir, hks_hessRho]
    simp only [matTrace_def, PiLp.zero_apply, Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> norm_num
  have hDxGradTheta : ∀ j k : Fin 3, kCoeffDxGradTheta st v C L j k = 0 := by
    intro j k
    have h0 := hDtGradTheta k
    rw [kCoeffDtGradTheta_def] at h0
    have h4 : ∀ j : Fin 3, kCoeffDxGradTheta st v C L j k =
        ksDGradTheta k (fun s ↦ C.phiFn s j) st -
          (1 / st.theta) * ksDGradTheta k (fun s ↦ C.qFn s j) st := by
      intro j
      rw [kCoeffDxGradTheta_def]
      simp only [hlamV, hlamE, Fin.sum_univ_three] at h0 ⊢
      linear_combination v j * h0
    rw [h4 j]
    simp_rw [ksDGradTheta_def, hphi_dir, hq_dir, hks_gradTheta]
    simp only [matTrace_def, PiLp.zero_apply, Pi.zero_apply, st, Fin.sum_univ_three]
    norm_num
  have hDxStrain : ∀ j k l : Fin 3, kCoeffDxStrain st v C L j k l = 0 := by
    intro j k l
    have h0 := hDtStrain k l
    rw [kCoeffDtStrain_def] at h0
    have h4 : ∀ j : Fin 3, kCoeffDxStrain st v C L j k l =
        ksDStrain k l (fun s ↦ C.phiFn s j) st -
          (1 / st.theta) * ksDStrain k l (fun s ↦ C.qFn s j) st -
          L.lamGradRho j * st.rho * kronecker k l := by
      intro j
      rw [kCoeffDxStrain_def]
      simp only [hlamV, hlamE, Fin.sum_univ_three] at h0 ⊢
      linear_combination v j * h0
    rw [h4 j]
    simp_rw [ksDStrain_def, hphi_dir, hq_dir, hks_strain]
    simp only [matTrace_def, hlamGrad, capillaryAlphaLinear, matBasis_apply,
      kronecker_def, PiLp.zero_apply, st, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num
  -- Verify vorticity orthogonality
  have hT_sym : IsSymmetricMat (C.tFn st) := by
    intro i j
    simp only [C, kortewegCapillaryIdealGas, kortewegEqStress_apply, case1StressFlux,
      deviatoric_def, kronecker_symm i j, st, matBasis_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hVort : ∀ W : Mat3, IsSkewMat W →
      ∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j = 0 :=
    (korteweg_lamGradRho_capillary_satisfies (capillaryAlphaLinear 0 1)
      hT_sym hlamV rfl).2
  -- Verify strict positivity of `kBasicResidualForm st v C L`
  have hSigma_pos : 0 < kBasicResidualForm st v C L := by
    rw [kBasicResidualForm_def]
    have hsum1 : ∑ j : Fin 3, st.gradRho j * kCoeffDxRho st v C L j = 1 := by
      have h1 : ∀ j : Fin 3, kCoeffDxRho st v C L j =
          ksDRho (fun s ↦ C.phiFn s j) st - (1 / st.theta) * ksDRho (fun s ↦ C.qFn s j) st := by
        intro j
        have h0 := hDtRho
        rw [kCoeffDtRho_def] at h0
        rw [kCoeffDxRho_def]
        simp only [hlamV, hlamE, Fin.sum_univ_three] at h0 ⊢
        linear_combination v j * h0
      simp_rw [h1, ksDRho_def, hphi_dir, hq_dir, hks_rho]
      simp only [matTrace_def, vecBasis_apply, matBasis_apply, PiLp.zero_apply, Pi.zero_apply,
        st, Fin.sum_univ_three]
      norm_num
    have hsum2 : ∑ j : Fin 3, ∑ k : Fin 3, st.hessRho k j * kCoeffDxGradRho st v C L j k = 2 := by
      have h2 : ∀ j k : Fin 3, kCoeffDxGradRho st v C L j k =
          ksDGradRho k (fun s ↦ C.phiFn s j) st -
            (1 / st.theta) * ksDGradRho k (fun s ↦ C.qFn s j) st := by
        intro j k
        have h0 := hDtGradRho k
        rw [kCoeffDtGradRho_def] at h0
        rw [kCoeffDxGradRho_def]
        simp only [hlamV, hlamE, Fin.sum_univ_three] at h0 ⊢
        linear_combination v j * h0
      simp_rw [h2, ksDGradRho_def, hphi_dir, hq_dir, hks_gradRho]
      simp only [matTrace_def, vecBasis_apply, matBasis_apply, PiLp.zero_apply, Pi.zero_apply,
        st, Fin.sum_univ_three]
      norm_num
    have hsum3 : ∑ j : Fin 3, st.gradTheta j * kCoeffDxTheta st v C L j = 1 / 9 := by
      have h3 : ∀ j : Fin 3, kCoeffDxTheta st v C L j =
          ksDTheta (fun s ↦ C.phiFn s j) st -
            (1 / st.theta) * ksDTheta (fun s ↦ C.qFn s j) st := by
        intro j
        have h0 := hDtTheta
        rw [kCoeffDtTheta_def] at h0
        rw [kCoeffDxTheta_def]
        simp only [hlamV, hlamE, Fin.sum_univ_three] at h0 ⊢
        linear_combination v j * h0
      simp_rw [h3, ksDTheta_def, hphi_dir, hq_dir, hks_theta]
      simp only [matTrace_def, vecBasis_apply, matBasis_apply, PiLp.zero_apply, Pi.zero_apply,
        st, Fin.sum_univ_three]
      norm_num
    have hsum4 : ∑ i : Fin 3, ∑ j : Fin 3, st.strain i j * kCoeffStrain st v C L i j = -20 / 9 := by
      have h00 : kCoeffStrain st v C L 0 0 = -20 / 9 := by
        have hlamRho : L.lamRho = -(1 / st.theta) * (C.eFn st - st.theta * C.sTotalFn st +
            C.pFn st / st.rho - (1 / 2 : ℝ) * ‖v‖ ^ 2) := rfl
        have hv_sq : ‖v‖ ^ 2 = 1 := by
          rw [vec3_norm_sq_eq_sum]
          simp [v]
        have ht00 : C.tFn st 0 0 = -49 / 6 := by
          simp [C, kortewegCapillaryIdealGas, kortewegEqStress_apply, case1StressFlux,
            deviatoric_def, capillaryAlphaLinear, capIdealGas_alpha_derivs, matTrace_def,
            kronecker_def, vecBasis_apply, matBasis_apply, st, Fin.sum_univ_three]
          norm_num
        rw [kCoeffStrain_def, hlamRho, hv_sq]
        simp only [hlamV, hlamE, hlamGrad, Fin.sum_univ_three]
        rw [he_val, hp_val, ht00]
        simp only [capillaryAlphaLinear, kronecker_def, vecBasis_apply, st, v]
        norm_num
        ring
      simp only [Fin.sum_univ_three, st, matBasis_apply]; rw [h00]; norm_num
    linarith
  exact ⟨hrho_pos, htheta_pos, hgr_ne, hgt_ne, hst_ne, hv_ne, he_theta, hthermo,
    hDtRho, hDtGradRho, hDtHessRho, hDtV, hDtTheta, hDtGradTheta, hDtStrain,
    hDxHessRho, hDxGradTheta, hDxStrain, hVort, hSigma_pos⟩

end Papers.arxiv_2604_26846

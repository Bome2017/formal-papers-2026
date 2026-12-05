module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.ContinuousSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Galerkin Micro-ROM Reduction and Continuous Field Maps

Formalization of Section 3 (, ,
and ) of Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the
High-Field Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Parametric micro manifold (Section 3 intro)**: `microManifold`,
  `microManifold_def`, `mem_microManifold_iff`.
- **Galerkin reduction (Section 3.1)**: `xvInnerCont`, `IsContinuousOrthonormalBasis`,
  `galerkinAnsatz`, `velMomentCont_galerkinAnsatz`,
  `velMomentCont_mul_galerkinAnsatz`, `dxDeriv_velMomentCont_mul_galerkinAnsatz`,
  `dxDeriv_galerkinAnsatz`, `deriv_galerkinAnsatz`, `genFpCollision_galerkinAnsatz`,
  `J0Flux`, `J1Term`, `J2Term`, `J3Term`,
  `IsContinuousMicroRomMacroEq`, `IsContinuousMicroRomMicroOde`,
  `isContinuousMicroRomMacroEq_of_isContinuousMacroUpdate`,
  `isContinuousMicroRomMicroOde_of_isContinuousMicroEq`.
- **Continuous field maps (Section 3.2)**: `h1Kernel`, `h2Kernel`, `dEH2Kernel`,
  `hasDerivAt_h2Kernel`, `deriv_h2Kernel_eq_dEH2Kernel`, `J1Term_eq_neg_xvInnerCont`,
  `J1Term_eq_integral_rho_mul_h1Kernel`, `J2Term_eq_integral_h2Kernel`,
  `J3Term_eq_sum_integral_h2Kernel`.
- **Concrete witnesses**: `hermiteTwoModeBasis`,
  `isContinuousOrthonormalBasis_hermiteTwoModeBasis`,
  `hasDerivAt_h2Kernel_hermiteTwoModeBasis`, `periodicCosDensity`,
  `nonconstant_continuousFieldMap_witness`.

## Source correspondence

Coverage of `main_final.tex`:
- Section 3 (, lines 145–155):  via
  `microManifold`.
- Section 3.1 (, lines 156–182): ,
  ,  via `xvInnerCont`,
  `IsContinuousOrthonormalBasis`, `galerkinAnsatz`, `J0Flux`, `J1Term`,
  `J2Term`, `J3Term`, `IsContinuousMicroRomMacroEq`,
  `IsContinuousMicroRomMicroOde`,
  `isContinuousMicroRomMacroEq_of_isContinuousMacroUpdate`,
  and `isContinuousMicroRomMicroOde_of_isContinuousMicroEq`.
- Section 3.2 (, lines 183–236): ,
  , , ,
  ,  via `h1Kernel`,
  `h2Kernel`, `dEH2Kernel`, `hasDerivAt_h2Kernel`, `J1Term_eq_neg_xvInnerCont`,
  `J1Term_eq_integral_rho_mul_h1Kernel`, `J2Term_eq_integral_h2Kernel`, and
  `J3Term_eq_sum_integral_h2Kernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

section Helpers

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      (integrable_zero α ℝ μ).congr (g := fun _ : α ↦ (0 : ℝ)) (ae_of_all μ fun _ ↦ rfl)
  | cons a s ha ih =>
    simpa only [Finset.sum_cons] using Integrable.fun_add
      (hf a (Finset.mem_cons_self a s)) (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma velMomentCont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    velMomentCont (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, velMomentCont (f i) := by
  simp only [velMomentCont_def]; exact integral_finset_sum' s hf

private lemma dxDeriv_finset_sum {L : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle L → ℝ) (x : AddCircle L)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun r : ℝ ↦ f i (x + (r : AddCircle L))) 0) :
    dxDeriv L (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, dxDeriv L (f i) x := by
  simp only [dxDeriv_def]; exact deriv_fun_sum hf

private lemma integrable_contMap_mul_left {L : ℝ} [Fact (0 < L)]
    (q : C(AddCircle L, ℝ)) {f : AddCircle L → ℝ} (hf : Integrable f volume) :
    Integrable (fun x : AddCircle L ↦ q x * f x) volume :=
  hf.bdd_mul q.continuous.aestronglyMeasurable (ae_of_all volume fun x ↦ q.norm_coe_le_norm x)

private lemma integral_const_ac' {L : ℝ} [hL : Fact (0 < L)] (c : ℝ) :
    ∫ _ : AddCircle L, c = L * c := by
  rw [integral_const, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le,
    smul_eq_mul]

private lemma ac_differentiableAt_shift {L : ℝ} {u : AddCircle L → ℝ}
    (hu : ∀ s : ℝ, DifferentiableAt ℝ (fun r : ℝ ↦ u (r : AddCircle L)) s) (x : AddCircle L) :
    DifferentiableAt ℝ (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    have hfun : (fun s : ℝ ↦ u ((t : AddCircle L) + (s : AddCircle L))) =
        fun s : ℝ ↦ u ((t + s : ℝ) : AddCircle L) := funext fun _ ↦ by rw [AddCircle.coe_add]
    rw [hfun]; exact ((hu (t + 0)).hasDerivAt.comp_const_add t 0).differentiableAt

end Helpers

/-! ### 1. Parametric Manifold, Continuous Inner Product, and Galerkin Reduction (Section 3.1) -/

section GalerkinReduction

/-- Parametric solution manifold
$\mathcal{G} := \{ g_\mu(t, \cdot, \cdot) : \mu \in \Theta,\; 0 \le t \le T \}$
approximated in the reduced subspace (`eq:micro_manifold`). -/
def microManifold {P : Type*} (L : ℝ) (Θ : Set P) (T : ℝ) (g : P → ℝ → AddCircle L → ℝ → ℝ) :
    Set (AddCircle L → ℝ → ℝ) :=
  {u | ∃ μ ∈ Θ, ∃ t ∈ Set.Icc (0 : ℝ) T, u = g μ t}

/-- Unfolded definition of `microManifold`. -/
theorem microManifold_def {P : Type*} (L : ℝ) (Θ : Set P) (T : ℝ)
    (g : P → ℝ → AddCircle L → ℝ → ℝ) :
    microManifold L Θ T g = {u | ∃ μ ∈ Θ, ∃ t ∈ Set.Icc (0 : ℝ) T, u = g μ t} := rfl

/-- Membership characterization for `microManifold`. -/
@[simp, grind =]
theorem mem_microManifold_iff {P : Type*} {L : ℝ} {Θ : Set P} {T : ℝ}
    {g : P → ℝ → AddCircle L → ℝ → ℝ} {u : AddCircle L → ℝ → ℝ} :
    u ∈ microManifold L Θ T g ↔ ∃ μ ∈ Θ, ∃ t ∈ Set.Icc (0 : ℝ) T, u = g μ t := Iff.rfl

/-- Continuous phase-space inner product
$\langle u, w \rangle_{xv} := \int_{\Omega_x} \int_{\mathbb{R}}
u(x, v) w(x, v)\,\mathrm{d}v\,\mathrm{d}x$. -/
noncomputable def xvInnerCont (L : ℝ) [Fact (0 < L)] (u w : AddCircle L → ℝ → ℝ) : ℝ :=
  ∫ x : AddCircle L, velMomentCont (fun v ↦ u x v * w x v)

/-- Unfolded definition of `xvInnerCont`. -/
theorem xvInnerCont_def (L : ℝ) [Fact (0 < L)] (u w : AddCircle L → ℝ → ℝ) :
    xvInnerCont L u w = ∫ x : AddCircle L, velMomentCont (fun v ↦ u x v * w x v) := rfl

/-- Symmetry of `xvInnerCont`. -/
theorem xvInnerCont_comm (L : ℝ) [Fact (0 < L)] (u w : AddCircle L → ℝ → ℝ) :
    xvInnerCont L u w = xvInnerCont L w u := by
  rw [xvInnerCont_def, xvInnerCont_def]
  exact integral_congr_ae (ae_of_all volume fun _ ↦
    velMomentCont_congr_ae (ae_of_all volume fun _ ↦ mul_comm _ _))

@[simp, grind =]
theorem xvInnerCont_zero_left (L : ℝ) [Fact (0 < L)] (w : AddCircle L → ℝ → ℝ) :
    xvInnerCont L (fun _ _ ↦ 0) w = 0 := by simp [xvInnerCont_def]

@[simp, grind =]
theorem xvInnerCont_zero_right (L : ℝ) [Fact (0 < L)] (u : AddCircle L → ℝ → ℝ) :
    xvInnerCont L u (fun _ _ ↦ 0) = 0 := by simp [xvInnerCont_def]

/-- Congruence of `xvInnerCont` in its right argument. -/
theorem xvInnerCont_congr_right {L : ℝ} [Fact (0 < L)] {u w₁ w₂ : AddCircle L → ℝ → ℝ}
    (h : ∀ x v, w₁ x v = w₂ x v) : xvInnerCont L u w₁ = xvInnerCont L u w₂ := by
  rw [xvInnerCont_def, xvInnerCont_def]
  exact integral_congr_ae (ae_of_all volume fun x ↦ by
    dsimp only; exact velMomentCont_congr_ae (ae_of_all volume fun v ↦ by dsimp only; rw [h x v]))

/-- Homogeneity of `xvInnerCont` in its left argument. -/
theorem xvInnerCont_smul_left (L : ℝ) [Fact (0 < L)] (c : ℝ) (u w : AddCircle L → ℝ → ℝ) :
    xvInnerCont L (fun x v ↦ c * u x v) w = c * xvInnerCont L u w := by
  rw [xvInnerCont_def, xvInnerCont_def]
  have heq : (fun x : AddCircle L ↦ velMomentCont (fun v ↦ (c * u x v) * w x v)) =
      fun x : AddCircle L ↦ c * velMomentCont (fun v ↦ u x v * w x v) := funext fun x ↦ by
    have hm : (fun v : ℝ ↦ (c * u x v) * w x v) = fun v ↦ c * (u x v * w x v) :=
      funext fun _ ↦ mul_assoc c _ _
    rw [hm, velMomentCont_smul]
  rw [heq, integral_const_mul]

/-- Homogeneity of `xvInnerCont` in its right argument. -/
theorem xvInnerCont_smul_right (L : ℝ) [Fact (0 < L)] (c : ℝ) (u w : AddCircle L → ℝ → ℝ) :
    xvInnerCont L u (fun x v ↦ c * w x v) = c * xvInnerCont L u w := by
  rw [xvInnerCont_comm, xvInnerCont_smul_left, xvInnerCont_comm]

/-- Left additivity of `xvInnerCont` under velocity and spatial integrability. -/
theorem xvInnerCont_add_left {L : ℝ} [Fact (0 < L)] {u₁ u₂ w : AddCircle L → ℝ → ℝ}
    (hv₁ : ∀ x, Integrable (fun v ↦ u₁ x v * w x v) volume)
    (hv₂ : ∀ x, Integrable (fun v ↦ u₂ x v * w x v) volume)
    (hx₁ : Integrable (fun x ↦ velMomentCont (fun v ↦ u₁ x v * w x v)) volume)
    (hx₂ : Integrable (fun x ↦ velMomentCont (fun v ↦ u₂ x v * w x v)) volume) :
    xvInnerCont L (fun x v ↦ u₁ x v + u₂ x v) w = xvInnerCont L u₁ w + xvInnerCont L u₂ w := by
  rw [xvInnerCont_def, xvInnerCont_def, xvInnerCont_def]
  have heq : (fun x : AddCircle L ↦ velMomentCont (fun v ↦ (u₁ x v + u₂ x v) * w x v)) =
      fun x ↦ velMomentCont (fun v ↦ u₁ x v * w x v) + velMomentCont (fun v ↦ u₂ x v * w x v) :=
    funext fun x ↦ by
      have hs : (fun v : ℝ ↦ (u₁ x v + u₂ x v) * w x v) =
          fun v ↦ u₁ x v * w x v + u₂ x v * w x v := funext fun _ ↦ add_mul _ _ _
      rw [hs, velMomentCont_add (hv₁ x) (hv₂ x)]
  rw [heq, integral_add hx₁ hx₂]

/-- Right additivity of `xvInnerCont` under velocity and spatial integrability. -/
theorem xvInnerCont_add_right {L : ℝ} [Fact (0 < L)] {u w₁ w₂ : AddCircle L → ℝ → ℝ}
    (hv₁ : ∀ x, Integrable (fun v ↦ u x v * w₁ x v) volume)
    (hv₂ : ∀ x, Integrable (fun v ↦ u x v * w₂ x v) volume)
    (hx₁ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₁ x v)) volume)
    (hx₂ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₂ x v)) volume) :
    xvInnerCont L u (fun x v ↦ w₁ x v + w₂ x v) = xvInnerCont L u w₁ + xvInnerCont L u w₂ := by
  rw [xvInnerCont_comm, xvInnerCont_comm L u w₁, xvInnerCont_comm L u w₂]
  exact xvInnerCont_add_left
    (fun x ↦ (hv₁ x).congr (ae_of_all volume fun _ ↦ mul_comm _ _))
    (fun x ↦ (hv₂ x).congr (ae_of_all volume fun _ ↦ mul_comm _ _))
    (hx₁.congr (ae_of_all volume fun _ ↦
      velMomentCont_congr_ae (ae_of_all volume fun _ ↦ mul_comm _ _)))
    (hx₂.congr (ae_of_all volume fun _ ↦
      velMomentCont_congr_ae (ae_of_all volume fun _ ↦ mul_comm _ _)))

/-- Right linearity over subtraction for `xvInnerCont`. -/
theorem xvInnerCont_sub_right {L : ℝ} [Fact (0 < L)] {u w₁ w₂ : AddCircle L → ℝ → ℝ}
    (hv₁ : ∀ x, Integrable (fun v ↦ u x v * w₁ x v) volume)
    (hv₂ : ∀ x, Integrable (fun v ↦ u x v * w₂ x v) volume)
    (hx₁ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₁ x v)) volume)
    (hx₂ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₂ x v)) volume) :
    xvInnerCont L u (fun x v ↦ w₁ x v - w₂ x v) = xvInnerCont L u w₁ - xvInnerCont L u w₂ := by
  have heq : (fun x v ↦ w₁ x v - w₂ x v) = fun x v ↦ w₁ x v + (-1) * w₂ x v :=
    funext fun _ ↦ funext fun _ ↦ by ring
  have hfun : (fun x : AddCircle L ↦ velMomentCont (fun v ↦ u x v * ((-1) * w₂ x v))) =
      fun x ↦ (-1) * velMomentCont (fun v ↦ u x v * w₂ x v) := funext fun x ↦ by
    have hm : (fun v : ℝ ↦ u x v * ((-1) * w₂ x v)) = fun v ↦ (-1) * (u x v * w₂ x v) :=
      funext fun _ ↦ by ring
    rw [hm, velMomentCont_smul]
  rw [heq, xvInnerCont_add_right hv₁ (fun x ↦ ((hv₂ x).const_mul (-1)).congr
      (ae_of_all volume fun _ ↦ by ring)) hx₁ (hfun ▸ hx₂.const_mul (-1)), xvInnerCont_smul_right]
  ring

/-- Right linearity over finite sums for `xvInnerCont`. -/
theorem xvInnerCont_sum_right {L : ℝ} [Fact (0 < L)] {ι : Type*} (s : Finset ι)
    (u : AddCircle L → ℝ → ℝ) (w : ι → AddCircle L → ℝ → ℝ)
    (hv : ∀ j ∈ s, ∀ x, Integrable (fun v ↦ u x v * w j x v) volume)
    (hx : ∀ j ∈ s, Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w j x v)) volume) :
    xvInnerCont L u (fun x v ↦ ∑ j ∈ s, w j x v) = ∑ j ∈ s, xvInnerCont L u (w j) := by
  rw [xvInnerCont_def]
  have heq : (fun x : AddCircle L ↦ velMomentCont (fun v ↦ u x v * ∑ j ∈ s, w j x v)) =
      fun x ↦ ∑ j ∈ s, velMomentCont (fun v ↦ u x v * w j x v) := funext fun x ↦ by
    have hmul : (fun v : ℝ ↦ u x v * ∑ j ∈ s, w j x v) =
        fun v ↦ ∑ j ∈ s, u x v * w j x v := funext fun _ ↦ Finset.mul_sum _ _ _
    rw [hmul, velMomentCont_finset_sum s _ fun j hj ↦ hv j hj x]
  rw [heq, integral_finset_sum' s hx]; rfl

/-- Continuous $L^2_{x,v}$ orthonormality $\langle \phi_i, \phi_j \rangle_{xv} = \delta_{ij}$. -/
def IsContinuousOrthonormalBasis (L : ℝ) [Fact (0 < L)] (r : ℕ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) : Prop :=
  ∀ i j : Fin r, xvInnerCont L (φ i) (φ j) = if i = j then 1 else 0

/-- Equivalence characterizing `IsContinuousOrthonormalBasis`. -/
theorem isContinuousOrthonormalBasis_def (L : ℝ) [Fact (0 < L)] (r : ℕ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) :
    IsContinuousOrthonormalBasis L r φ ↔
      ∀ i j : Fin r, xvInnerCont L (φ i) (φ j) = if i = j then 1 else 0 := Iff.rfl

/-- Galerkin reduced expansion $\Phi(x, v)\,\mathbf{a} := \sum_{j=1}^r a_j\,\phi_j(x, v)$
(`eq:reduced_ansatz`). -/
def galerkinAnsatz {L : ℝ} {r : ℕ} (φ : Fin r → AddCircle L → ℝ → ℝ)
    (a : Fin r → ℝ) (x : AddCircle L) (v : ℝ) : ℝ := ∑ j : Fin r, a j * φ j x v

/-- Unfolded definition of `galerkinAnsatz`. -/
theorem galerkinAnsatz_def {L : ℝ} {r : ℕ} (φ : Fin r → AddCircle L → ℝ → ℝ) (a : Fin r → ℝ) :
    galerkinAnsatz φ a = fun x v ↦ ∑ j : Fin r, a j * φ j x v := rfl

/-- Pointwise evaluation of `galerkinAnsatz`. -/
@[simp, grind =]
theorem galerkinAnsatz_apply {L : ℝ} {r : ℕ} (φ : Fin r → AddCircle L → ℝ → ℝ)
    (a : Fin r → ℝ) (x : AddCircle L) (v : ℝ) :
    galerkinAnsatz φ a x v = ∑ j : Fin r, a j * φ j x v := rfl

/-- Zeroth velocity moment commutes with `galerkinAnsatz`. -/
theorem velMomentCont_galerkinAnsatz {L : ℝ} {r : ℕ}
    (φ : Fin r → AddCircle L → ℝ → ℝ) (a : Fin r → ℝ) (x : AddCircle L)
    (hint : ∀ j : Fin r, Integrable (φ j x) volume) :
    velMomentCont (galerkinAnsatz φ a x) = ∑ j : Fin r, a j * velMomentCont (φ j x) := by
  have hfun : galerkinAnsatz φ a x = fun v ↦ ∑ j : Fin r, a j * φ j x v :=
    funext (galerkinAnsatz_apply φ a x)
  rw [hfun, velMomentCont_finset_sum Finset.univ _ fun j _ ↦ (hint j).const_mul (a j)]
  exact Finset.sum_congr rfl fun j _ ↦ velMomentCont_smul (a j) (φ j x)

/-- First velocity moment commutes with `galerkinAnsatz`:
$\langle v\,\Phi(x, v)\,\mathbf{a}\rangle_v =
\sum_{j=1}^r a_j\,\langle v\,\phi_j(x, \cdot)\rangle_v$. -/
theorem velMomentCont_mul_galerkinAnsatz {L : ℝ} {r : ℕ}
    (φ : Fin r → AddCircle L → ℝ → ℝ) (a : Fin r → ℝ) (x : AddCircle L)
    (hint : ∀ j : Fin r, Integrable (fun v : ℝ ↦ v * φ j x v) volume) :
    velMomentCont (fun v : ℝ ↦ v * galerkinAnsatz φ a x v) =
      ∑ j : Fin r, a j * velMomentCont (fun v : ℝ ↦ v * φ j x v) := by
  have hfun : (fun v : ℝ ↦ v * galerkinAnsatz φ a x v) =
      fun v ↦ ∑ j : Fin r, a j * (v * φ j x v) := funext fun v ↦ by
    rw [galerkinAnsatz_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, velMomentCont_finset_sum Finset.univ _ fun j _ ↦ (hint j).const_mul (a j)]
  exact Finset.sum_congr rfl fun j _ ↦ velMomentCont_smul (a j) (fun v ↦ v * φ j x v)

/-- Spatial differentiation commutes with the first velocity moment of `galerkinAnsatz`:
$\partial_x \langle v\,\Phi\,\mathbf{a}\rangle_v =
\sum_{j=1}^r a_j\,\partial_x \langle v\,\phi_j\rangle_v$. -/
theorem dxDeriv_velMomentCont_mul_galerkinAnsatz {L : ℝ} {r : ℕ}
    (φ : Fin r → AddCircle L → ℝ → ℝ) (a : Fin r → ℝ) (x : AddCircle L)
    (hint : ∀ (j : Fin r) (y : AddCircle L), Integrable (fun v : ℝ ↦ v * φ j y v) volume)
    (hdiff : ∀ j : Fin r, DifferentiableAt ℝ
      (fun s : ℝ ↦ velMomentCont (fun v : ℝ ↦ v * φ j (x + (s : AddCircle L)) v)) 0) :
    dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * galerkinAnsatz φ a y v)) x =
      ∑ j : Fin r, a j * dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) x := by
  have hfun : (fun y : AddCircle L ↦ velMomentCont (fun v ↦ v * galerkinAnsatz φ a y v)) =
      fun y ↦ ∑ j : Fin r, a j * velMomentCont (fun v ↦ v * φ j y v) :=
    funext fun y ↦ velMomentCont_mul_galerkinAnsatz φ a y (fun j ↦ hint j y)
  rw [hfun, dxDeriv_finset_sum Finset.univ _ x fun j _ ↦ (hdiff j).const_mul (a j)]
  exact Finset.sum_congr rfl fun j _ ↦ dxDeriv_smul L (a j) _ x

/-- Spatial differentiation commutes with `galerkinAnsatz`. -/
theorem dxDeriv_galerkinAnsatz {L : ℝ} {r : ℕ}
    (φ : Fin r → AddCircle L → ℝ → ℝ) (a : Fin r → ℝ) (x : AddCircle L) (v : ℝ)
    (hdiff : ∀ j : Fin r, DifferentiableAt ℝ (fun s : ℝ ↦ φ j (x + (s : AddCircle L)) v) 0) :
    dxDeriv L (fun y ↦ galerkinAnsatz φ a y v) x =
      ∑ j : Fin r, a j * dxDeriv L (fun y ↦ φ j y v) x := by
  have hfun : (fun y : AddCircle L ↦ galerkinAnsatz φ a y v) =
      fun y ↦ ∑ j : Fin r, a j * φ j y v := funext fun y ↦ galerkinAnsatz_apply φ a y v
  rw [hfun, dxDeriv_finset_sum Finset.univ _ x fun j _ ↦ (hdiff j).const_mul (a j)]
  exact Finset.sum_congr rfl fun j _ ↦ dxDeriv_smul L (a j) (fun y ↦ φ j y v) x

/-- Time differentiation commutes with `galerkinAnsatz` when coefficients vary in time. -/
theorem deriv_galerkinAnsatz {L : ℝ} {r : ℕ}
    (φ : Fin r → AddCircle L → ℝ → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ) (x : AddCircle L) (v : ℝ)
    (hdiff : ∀ j : Fin r, DifferentiableAt ℝ (fun s : ℝ ↦ a s j) t) :
    deriv (fun s : ℝ ↦ galerkinAnsatz φ (a s) x v) t =
      ∑ j : Fin r, deriv (fun s : ℝ ↦ a s j) t * φ j x v := by
  have hfun : (fun s : ℝ ↦ galerkinAnsatz φ (a s) x v) =
      fun s ↦ ∑ j : Fin r, a s j * φ j x v := funext fun s ↦ galerkinAnsatz_apply φ (a s) x v
  rw [hfun, deriv_fun_sum fun j _ ↦ (hdiff j).mul_const (φ j x v)]
  exact Finset.sum_congr rfl fun j _ ↦ ((hdiff j).hasDerivAt.mul_const (φ j x v)).deriv

/-- Linearity of `genFpCollision` on `galerkinAnsatz`. -/
theorem genFpCollision_galerkinAnsatz {L : ℝ} {r : ℕ}
    (E : ℝ) (φ : Fin r → AddCircle L → ℝ → ℝ) (a : Fin r → ℝ) (x : AddCircle L) (v : ℝ)
    (hdiff₁ : ∀ (j : Fin r) (w : ℝ), DifferentiableAt ℝ (φ j x) w)
    (hdiff₂ : ∀ j : Fin r, DifferentiableAt ℝ (deriv (φ j x)) v) :
    genFpCollision E (galerkinAnsatz φ a x) v = ∑ j : Fin r, a j * genFpCollision E (φ j x) v := by
  have hMdiff : ∀ w, DifferentiableAt ℝ (unitMaxwellian E) w :=
    fun w ↦ (hasDerivAt_unitMaxwellian_v E w).differentiableAt
  have hMne : ∀ w, unitMaxwellian E w ≠ 0 := fun w ↦ (unitMaxwellian_pos E w).ne'
  have hquot : (fun u ↦ galerkinAnsatz φ a x u / unitMaxwellian E u) =
      fun u ↦ ∑ j : Fin r, a j * (φ j x u / unitMaxwellian E u) := funext fun u ↦ by
    rw [galerkinAnsatz_apply, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiv_diff : ∀ j w, DifferentiableAt ℝ (fun u ↦ φ j x u / unitMaxwellian E u) w :=
    fun j w ↦ (hdiff₁ j w).div (hMdiff w) (hMne w)
  have hinner : (fun w ↦
      unitMaxwellian E w * deriv (fun u ↦ galerkinAnsatz φ a x u / unitMaxwellian E u) w) =
      fun w ↦ ∑ j : Fin r, a j *
        (unitMaxwellian E w * deriv (fun u ↦ φ j x u / unitMaxwellian E u) w) :=
    funext fun w ↦ by
      rw [hquot, deriv_fun_sum fun j _ ↦ (hdiv_diff j w).const_mul (a j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_const_mul_field]; ring
  have hflux_diff : ∀ j : Fin r, DifferentiableAt ℝ
      (fun w ↦ unitMaxwellian E w * deriv (fun u ↦ φ j x u / unitMaxwellian E u) w) v := by
    intro j
    have heq_flux : (fun w ↦
        unitMaxwellian E w * deriv (fun u ↦ φ j x u / unitMaxwellian E u) w) =
        fun w ↦ deriv (φ j x) w + (w - E) * φ j x w := funext fun w ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ φ j x u / unitMaxwellian E u)
          ((deriv (φ j x) w * unitMaxwellian E w -
            φ j x w * (-(w - E) * unitMaxwellian E w)) / unitMaxwellian E w ^ 2) w :=
        (hdiff₁ j w).hasDerivAt.fun_div (hasDerivAt_unitMaxwellian_v E w) (hMne w)
      rw [hd.deriv]; field_simp [hMne w]; ring
    rw [heq_flux]; exact (hdiff₂ j).add ((differentiableAt_id.sub_const E).mul (hdiff₁ j v))
  rw [genFpCollision_def, hinner, deriv_fun_sum fun j _ ↦ (hflux_diff j).const_mul (a j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_const_mul_field, genFpCollision_def]

/-- Macroscopic convective flux $\mathcal{J}_0(\rho, E)(x) := \rho(x)\,E(x)$
(`eq:micro_rom_macro`). -/
def J0Flux {L : ℝ} (ρ E : C(AddCircle L, ℝ)) (x : AddCircle L) : ℝ := ρ x * E x

/-- Unfolded definition of `J0Flux`. -/
theorem J0Flux_def {L : ℝ} (ρ E : C(AddCircle L, ℝ)) : J0Flux ρ E = fun x ↦ ρ x * E x := rfl

/-- Pointwise evaluation of `J0Flux`. -/
@[simp, grind =]
theorem J0Flux_apply {L : ℝ} (ρ E : C(AddCircle L, ℝ)) (x : AddCircle L) :
    J0Flux ρ E x = ρ x * E x := rfl

/-- Projected Maxwellian transport term
$\mathcal{J}_{1,i} := \langle \phi_i, v\,\partial_x M \rangle_{xv}$ (`eq:micro_rom_micro_ode`). -/
noncomputable def J1Term (L : ℝ) [Fact (0 < L)] (φi : AddCircle L → ℝ → ℝ)
    (ρ E : C(AddCircle L, ℝ)) : ℝ :=
  xvInnerCont L φi (fun y v ↦ v * dxDeriv L (fun z ↦ shiftedMaxwellian (ρ z) (E z) v) y)

/-- Unfolded definition of `J1Term`. -/
theorem J1Term_def (L : ℝ) [Fact (0 < L)] (φi : AddCircle L → ℝ → ℝ)
    (ρ E : C(AddCircle L, ℝ)) : J1Term L φi ρ E =
      xvInnerCont L φi (fun y v ↦ v * dxDeriv L (fun z ↦ shiftedMaxwellian (ρ z) (E z) v) y) := rfl

/-- Projected equilibrium-flux tangent term
$\mathcal{J}_{2,i} := \langle \phi_i, \partial_\rho M\,\partial_x \mathcal{J}_0 +
\partial_E M\,\mathcal{P}(\partial_x \mathcal{J}_0) \rangle_{xv}$ (`eq:micro_rom_micro_ode`). -/
noncomputable def J2Term (L : ℝ) [Fact (0 < L)] (φi : AddCircle L → ℝ → ℝ)
    (ρ E dFluxM : C(AddCircle L, ℝ)) : ℝ :=
  xvInnerCont L φi (fun y v ↦
    dRhoMaxwellian (E y) v * dFluxM y +
      dEMaxwellian (ρ y) (E y) v * periodicPoisson L dFluxM y)

/-- Unfolded definition of `J2Term`. -/
theorem J2Term_def (L : ℝ) [Fact (0 < L)] (φi : AddCircle L → ℝ → ℝ)
    (ρ E dFluxM : C(AddCircle L, ℝ)) : J2Term L φi ρ E dFluxM = xvInnerCont L φi (fun y v ↦
      dRhoMaxwellian (E y) v * dFluxM y +
        dEMaxwellian (ρ y) (E y) v * periodicPoisson L dFluxM y) := rfl

/-- Projected fluctuation-flux tangent term
$\mathcal{J}_{3,i} := \langle \phi_i, \partial_\rho M\,\partial_x(\langle v\,\Phi\rangle_v\,
\mathbf{a}) + \partial_E M\,\mathcal{P}(\partial_x(\langle v\,\Phi\rangle_v\,\mathbf{a}))
\rangle_{xv}$ (`eq:micro_rom_micro_ode`). -/
noncomputable def J3Term (L : ℝ) [Fact (0 < L)] (φi : AddCircle L → ℝ → ℝ)
    (ρ E dFluxG : C(AddCircle L, ℝ)) : ℝ :=
  xvInnerCont L φi (fun y v ↦
    dRhoMaxwellian (E y) v * dFluxG y +
      dEMaxwellian (ρ y) (E y) v * periodicPoisson L dFluxG y)

/-- Unfolded definition of `J3Term`. -/
theorem J3Term_def (L : ℝ) [Fact (0 < L)] (φi : AddCircle L → ℝ → ℝ)
    (ρ E dFluxG : C(AddCircle L, ℝ)) : J3Term L φi ρ E dFluxG = xvInnerCont L φi (fun y v ↦
      dRhoMaxwellian (E y) v * dFluxG y +
        dEMaxwellian (ρ y) (E y) v * periodicPoisson L dFluxG y) := rfl

/-- Continuous Micro-ROM macroscopic equation (`eq:micro_rom_macro`). -/
def IsContinuousMicroRomMacroEq (L : ℝ) {r : ℕ} (ε : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) (a : ℝ → Fin r → ℝ) : Prop :=
  ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t + dxDeriv L (J0Flux (ρ t) (E t)) x +
    ε * dxDeriv L (fun y ↦ ∑ j : Fin r, a t j * velMomentCont (fun v ↦ v * φ j y v)) x = 0

/-- Equivalence characterizing `IsContinuousMicroRomMacroEq`. -/
theorem isContinuousMicroRomMacroEq_def (L : ℝ) {r : ℕ} (ε : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) (a : ℝ → Fin r → ℝ) :
    IsContinuousMicroRomMacroEq L ε φ ρ E a ↔
      ∀ t x, deriv (fun s : ℝ ↦ ρ s x) t + dxDeriv L (J0Flux (ρ t) (E t)) x +
        ε * dxDeriv L
          (fun y ↦ ∑ j : Fin r, a t j * velMomentCont (fun v ↦ v * φ j y v)) x = 0 := Iff.rfl

/-- Continuous Micro-ROM microscopic ODE system (`eq:micro_rom_micro_ode`). -/
def IsContinuousMicroRomMicroOde (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) (a : ℝ → Fin r → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dFluxM dFluxG : C(AddCircle L, ℝ),
    (∀ x, dFluxM x = dxDeriv L (J0Flux (ρ t) (E t)) x) ∧
    (∀ x, dFluxG x = dxDeriv L
      (fun y ↦ ∑ j : Fin r, a t j * velMomentCont (fun v ↦ v * φ j y v)) x) ∧
    ∀ i : Fin r,
      deriv (fun s : ℝ ↦ a s i) t +
        ∑ j : Fin r, a t j * xvInnerCont L (φ i) (fun y v ↦ v * dxDeriv L (fun z ↦ φ j z v) y) +
        ε⁻¹ * J1Term L (φ i) (ρ t) (E t) -
        ε⁻¹ * J2Term L (φ i) (ρ t) (E t) dFluxM -
        J3Term L (φ i) (ρ t) (E t) dFluxG =
      ε⁻¹ * ∑ j : Fin r, a t j * xvInnerCont L (φ i) (fun y v ↦ genFpCollision (E t y) (φ j y) v)

/-- Equivalence characterizing `IsContinuousMicroRomMicroOde`. -/
theorem isContinuousMicroRomMicroOde_def (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρ E : ℝ → C(AddCircle L, ℝ)) (a : ℝ → Fin r → ℝ) :
    IsContinuousMicroRomMicroOde L ε φ ρ E a ↔
      ∀ t : ℝ, ∃ dFluxM dFluxG : C(AddCircle L, ℝ),
        (∀ x, dFluxM x = dxDeriv L (J0Flux (ρ t) (E t)) x) ∧
        (∀ x, dFluxG x = dxDeriv L
          (fun y ↦ ∑ j : Fin r, a t j * velMomentCont (fun v ↦ v * φ j y v)) x) ∧
        ∀ i : Fin r,
          deriv (fun s : ℝ ↦ a s i) t +
            ∑ j : Fin r, a t j *
              xvInnerCont L (φ i) (fun y v ↦ v * dxDeriv L (fun z ↦ φ j z v) y) +
            ε⁻¹ * J1Term L (φ i) (ρ t) (E t) -
            ε⁻¹ * J2Term L (φ i) (ρ t) (E t) dFluxM -
            J3Term L (φ i) (ρ t) (E t) dFluxG =
          ε⁻¹ * ∑ j : Fin r, a t j *
            xvInnerCont L (φ i) (fun y v ↦ genFpCollision (E t y) (φ j y) v) := Iff.rfl

/-- Substituting the Galerkin ansatz into `IsContinuousMacroUpdate` yields
`IsContinuousMicroRomMacroEq` (`eq:micro_rom_macro`). -/
theorem isContinuousMicroRomMacroEq_of_isContinuousMacroUpdate {L : ℝ} {r : ℕ} {ε : ℝ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {ρ E : ℝ → C(AddCircle L, ℝ)} {a : ℝ → Fin r → ℝ}
    (hmacro : IsContinuousMacroUpdate L ε ρ E (fun t ↦ galerkinAnsatz φ (a t)))
    (hInt : ∀ (j : Fin r) (y : AddCircle L), Integrable (fun v : ℝ ↦ v * φ j y v) volume) :
    IsContinuousMicroRomMacroEq L ε φ ρ E a := by
  rw [isContinuousMicroRomMacroEq_def]; intro t x
  have hupd := (isContinuousMacroUpdate_def L ε ρ E (fun t ↦ galerkinAnsatz φ (a t))).mp hmacro t x
  have hmom : (fun y : AddCircle L ↦ velMomentCont (fun v ↦ v * galerkinAnsatz φ (a t) y v)) =
      fun y ↦ ∑ j : Fin r, a t j * velMomentCont (fun v ↦ v * φ j y v) :=
    funext fun y ↦ velMomentCont_mul_galerkinAnsatz φ (a t) y (fun j ↦ hInt j y)
  simpa only [J0Flux_def, hmom] using hupd

private lemma xvInnerCont_dFlux_pair {L : ℝ} [Fact (0 < L)]
    (φi : AddCircle L → ℝ → ℝ) (ρ E dFlux : C(AddCircle L, ℝ))
    (hv_rho : ∀ x, Integrable (fun v ↦ φi x v * dRhoMaxwellian (E x) v) volume)
    (hv_E : ∀ x, Integrable (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v) volume)
    (hx_rho : Integrable (fun x ↦ velMomentCont (fun v ↦ φi x v * dRhoMaxwellian (E x) v)) volume)
    (hx_E : Integrable
      (fun x ↦ velMomentCont (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v)) volume) :
    (∀ x, Integrable (fun v ↦ φi x v * (dRhoMaxwellian (E x) v * dFlux x +
      dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFlux x)) volume) ∧
    Integrable (fun x ↦ velMomentCont (fun v ↦ φi x v * (dRhoMaxwellian (E x) v * dFlux x +
      dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFlux x))) volume := by
  have hv₁ := fun x ↦ (hv_rho x).const_mul (dFlux x)
  have hv₂ := fun x ↦ (hv_E x).const_mul (periodicPoisson L dFlux x)
  refine ⟨fun x ↦ (Integrable.fun_add (hv₁ x) (hv₂ x)).congr
    (ae_of_all volume fun _ ↦ by ring), ?_⟩
  have heq : (fun x ↦ velMomentCont (fun v ↦ φi x v * (dRhoMaxwellian (E x) v * dFlux x +
      dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFlux x))) = fun x ↦
      dFlux x * velMomentCont (fun v ↦ φi x v * dRhoMaxwellian (E x) v) +
        periodicPoisson L dFlux x * velMomentCont (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v) :=
    funext fun x ↦ by
      have hs : (fun v ↦ φi x v * (dRhoMaxwellian (E x) v * dFlux x +
          dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFlux x)) = fun v ↦
          dFlux x * (φi x v * dRhoMaxwellian (E x) v) +
            periodicPoisson L dFlux x * (φi x v * dEMaxwellian (ρ x) (E x) v) :=
        funext fun _ ↦ by ring
      rw [hs, velMomentCont_add (hv₁ x) (hv₂ x), velMomentCont_smul, velMomentCont_smul]
  rw [heq]
  exact Integrable.fun_add (integrable_contMap_mul_left dFlux hx_rho)
    (integrable_contMap_mul_left (periodicPoisson L dFlux) hx_E)

private lemma xvInnerCont_galerkin_sum_pack {L : ℝ} [Fact (0 < L)] {r : ℕ}
    (u : AddCircle L → ℝ → ℝ) (c : Fin r → ℝ) (f : Fin r → AddCircle L → ℝ → ℝ)
    (hv : ∀ (j : Fin r) (x : AddCircle L), Integrable (fun v ↦ u x v * f j x v) volume)
    (hx : ∀ j : Fin r, Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * f j x v)) volume) :
    (∀ x, Integrable (fun v ↦ u x v * ∑ j : Fin r, c j * f j x v) volume) ∧
    Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * ∑ j : Fin r, c j * f j x v)) volume ∧
    xvInnerCont L u (fun x v ↦ ∑ j : Fin r, c j * f j x v) =
      ∑ j : Fin r, c j * xvInnerCont L u (f j) := by
  have hv_m : ∀ j x, Integrable (fun v ↦ u x v * (c j * f j x v)) volume :=
    fun j x ↦ ((hv j x).const_mul (c j)).congr (ae_of_all volume fun _ ↦ by dsimp only; ring)
  have hx_m : ∀ j, Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * (c j * f j x v))) volume :=
    fun j ↦ ((hx j).const_mul (c j)).congr (ae_of_all volume fun x ↦ by
      dsimp only
      have hm : (fun v ↦ u x v * (c j * f j x v)) = fun v ↦ c j * (u x v * f j x v) :=
        funext fun _ ↦ by ring
      rw [hm, velMomentCont_smul])
  have hv' : ∀ x, Integrable (fun v ↦ u x v * ∑ j : Fin r, c j * f j x v) volume := fun x ↦
    (integrable_finset_sum' Finset.univ fun j _ ↦ hv_m j x).congr
      (ae_of_all volume fun _ ↦ by dsimp only; rw [Finset.mul_sum])
  have hx' : Integrable
      (fun x ↦ velMomentCont (fun v ↦ u x v * ∑ j : Fin r, c j * f j x v)) volume := by
    have heq : (fun x ↦ velMomentCont (fun v ↦ u x v * ∑ j : Fin r, c j * f j x v)) =
        fun x ↦ ∑ j : Fin r, c j * velMomentCont (fun v ↦ u x v * f j x v) := funext fun x ↦ by
      have hm : (fun v ↦ u x v * ∑ j : Fin r, c j * f j x v) =
          fun v ↦ ∑ j : Fin r, c j * (u x v * f j x v) :=
        funext fun _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hm, velMomentCont_finset_sum Finset.univ _ fun j _ ↦ (hv j x).const_mul (c j)]
      exact Finset.sum_congr rfl fun j _ ↦ velMomentCont_smul _ _
    rw [heq]; exact integrable_finset_sum' Finset.univ fun j _ ↦ (hx j).const_mul (c j)
  refine ⟨hv', hx', ?_⟩
  rw [xvInnerCont_sum_right Finset.univ u (fun j x v ↦ c j * f j x v)
    (fun j _ x ↦ hv_m j x) (fun j _ ↦ hx_m j)]
  exact Finset.sum_congr rfl fun j _ ↦ xvInnerCont_smul_right L (c j) u (f j)

private lemma xvInnerCont_const_mul_pack {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (u w : AddCircle L → ℝ → ℝ)
    (hv : ∀ x, Integrable (fun v ↦ u x v * w x v) volume)
    (hx : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w x v)) volume) :
    (∀ x, Integrable (fun v ↦ u x v * (c * w x v)) volume) ∧
    Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * (c * w x v))) volume := by
  refine ⟨fun x ↦ ((hv x).const_mul c).congr (ae_of_all volume fun _ ↦ by ring), ?_⟩
  have heq : (fun x ↦ velMomentCont (fun v ↦ u x v * (c * w x v))) =
      fun x ↦ c * velMomentCont (fun v ↦ u x v * w x v) := funext fun x ↦ by
    have hm : (fun v ↦ u x v * (c * w x v)) = fun v ↦ c * (u x v * w x v) :=
      funext fun _ ↦ by ring
    rw [hm, velMomentCont_smul]
  rw [heq]; exact hx.const_mul c

private lemma xvInnerCont_lin_right_pack {L : ℝ} [Fact (0 < L)] (c : ℝ)
    {u w₁ w₂ : AddCircle L → ℝ → ℝ}
    (hv₁ : ∀ x, Integrable (fun v ↦ u x v * w₁ x v) volume)
    (hv₂ : ∀ x, Integrable (fun v ↦ u x v * w₂ x v) volume)
    (hx₁ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₁ x v)) volume)
    (hx₂ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₂ x v)) volume) :
    (∀ x, Integrable (fun v ↦ u x v * (w₁ x v + c * w₂ x v)) volume) ∧
    Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * (w₁ x v + c * w₂ x v))) volume ∧
    xvInnerCont L u (fun x v ↦ w₁ x v + c * w₂ x v) =
      xvInnerCont L u w₁ + c * xvInnerCont L u w₂ := by
  obtain ⟨hvc, hxc⟩ := xvInnerCont_const_mul_pack c u w₂ hv₂ hx₂
  refine ⟨fun x ↦ (Integrable.fun_add (hv₁ x) (hvc x)).congr
    (ae_of_all volume fun _ ↦ by ring), ?_, ?_⟩
  · have heq : (fun x ↦ velMomentCont (fun v ↦ u x v * (w₁ x v + c * w₂ x v))) = fun x ↦
        velMomentCont (fun v ↦ u x v * w₁ x v) + velMomentCont (fun v ↦ u x v * (c * w₂ x v)) :=
      funext fun x ↦ by
        have hm : (fun v ↦ u x v * (w₁ x v + c * w₂ x v)) =
            fun v ↦ u x v * w₁ x v + u x v * (c * w₂ x v) := funext fun _ ↦ mul_add _ _ _
        rw [hm, velMomentCont_add (hv₁ x) (hvc x)]
    rw [heq]; exact Integrable.fun_add hx₁ hxc
  · rw [xvInnerCont_add_right hv₁ hvc hx₁ hxc, xvInnerCont_smul_right]

private lemma xvInnerCont_add_right_pack {L : ℝ} [Fact (0 < L)] {u w₁ w₂ : AddCircle L → ℝ → ℝ}
    (hv₁ : ∀ x, Integrable (fun v ↦ u x v * w₁ x v) volume)
    (hv₂ : ∀ x, Integrable (fun v ↦ u x v * w₂ x v) volume)
    (hx₁ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₁ x v)) volume)
    (hx₂ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₂ x v)) volume) :
    (∀ x, Integrable (fun v ↦ u x v * (w₁ x v + w₂ x v)) volume) ∧
    Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * (w₁ x v + w₂ x v))) volume ∧
    xvInnerCont L u (fun x v ↦ w₁ x v + w₂ x v) = xvInnerCont L u w₁ + xvInnerCont L u w₂ := by
  simpa only [one_mul] using xvInnerCont_lin_right_pack 1 hv₁ hv₂ hx₁ hx₂

private lemma xvInnerCont_sub_right_pack {L : ℝ} [Fact (0 < L)] {u w₁ w₂ : AddCircle L → ℝ → ℝ}
    (hv₁ : ∀ x, Integrable (fun v ↦ u x v * w₁ x v) volume)
    (hv₂ : ∀ x, Integrable (fun v ↦ u x v * w₂ x v) volume)
    (hx₁ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₁ x v)) volume)
    (hx₂ : Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * w₂ x v)) volume) :
    (∀ x, Integrable (fun v ↦ u x v * (w₁ x v - w₂ x v)) volume) ∧
    Integrable (fun x ↦ velMomentCont (fun v ↦ u x v * (w₁ x v - w₂ x v))) volume ∧
    xvInnerCont L u (fun x v ↦ w₁ x v - w₂ x v) = xvInnerCont L u w₁ - xvInnerCont L u w₂ := by
  simpa only [sub_eq_add_neg, neg_one_mul] using xvInnerCont_lin_right_pack (-1) hv₁ hv₂ hx₁ hx₂

/-- Galerkin projection of `IsContinuousMicroEq` against an orthonormal basis `φ` yields
`IsContinuousMicroRomMicroOde` (`eq:micro_rom_micro_ode`). -/
theorem isContinuousMicroRomMicroOde_of_isContinuousMicroEq {L : ℝ} [Fact (0 < L)] {r : ℕ} {ε : ℝ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {ρ E : ℝ → C(AddCircle L, ℝ)} {a : ℝ → Fin r → ℝ}
    (hBasis : IsContinuousOrthonormalBasis L r φ)
    (hmicro : IsContinuousMicroEq L ε ρ E (fun t ↦ galerkinAnsatz φ (a t)))
    (ha_diff : ∀ (t : ℝ) (j : Fin r), DifferentiableAt ℝ (fun s : ℝ ↦ a s j) t)
    (hφ_xdiff : ∀ (j : Fin r) (x : AddCircle L) (v : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ φ j (x + (s : AddCircle L)) v) 0)
    (hφ_vdiff : ∀ (j : Fin r) (x : AddCircle L) (w : ℝ), DifferentiableAt ℝ (φ j x) w)
    (hφ_vdiff2 : ∀ (j : Fin r) (x : AddCircle L) (v : ℝ), DifferentiableAt ℝ (deriv (φ j x)) v)
    (hφ_vel_int : ∀ (j : Fin r) (y : AddCircle L), Integrable (fun v : ℝ ↦ v * φ j y v) volume)
    (hInt_basis_v : ∀ (i j : Fin r) (x : AddCircle L),
      Integrable (fun v : ℝ ↦ φ i x v * φ j x v) volume)
    (hInt_basis_x : ∀ (i j : Fin r),
      Integrable (fun x : AddCircle L ↦ velMomentCont (fun v ↦ φ i x v * φ j x v)) volume)
    (hInt_adv_v : ∀ (i j : Fin r) (x : AddCircle L),
      Integrable (fun v : ℝ ↦ φ i x v * (v * dxDeriv L (fun z ↦ φ j z v) x)) volume)
    (hInt_adv_x : ∀ (i j : Fin r),
      Integrable (fun x : AddCircle L ↦
        velMomentCont (fun v ↦ φ i x v * (v * dxDeriv L (fun z ↦ φ j z v) x))) volume)
    (hInt_rho_v : ∀ (t : ℝ) (i : Fin r) (x : AddCircle L),
      Integrable (fun v : ℝ ↦ φ i x v * dRhoMaxwellian (E t x) v) volume)
    (hInt_rho_x : ∀ (t : ℝ) (i : Fin r),
      Integrable (fun x : AddCircle L ↦
        velMomentCont (fun v ↦ φ i x v * dRhoMaxwellian (E t x) v)) volume)
    (hInt_E_v : ∀ (t : ℝ) (i : Fin r) (x : AddCircle L),
      Integrable (fun v : ℝ ↦ φ i x v * dEMaxwellian (ρ t x) (E t x) v) volume)
    (hInt_E_x : ∀ (t : ℝ) (i : Fin r),
      Integrable (fun x : AddCircle L ↦
        velMomentCont (fun v ↦ φ i x v * dEMaxwellian (ρ t x) (E t x) v)) volume)
    (hInt_j1_v : ∀ (t : ℝ) (i : Fin r) (x : AddCircle L), Integrable (fun v : ℝ ↦
      φ i x v * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ t y) (E t y) v) x)) volume)
    (hInt_j1_x : ∀ (t : ℝ) (i : Fin r), Integrable (fun x : AddCircle L ↦ velMomentCont
      (fun v ↦ φ i x v * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ t y) (E t y) v) x))) volume)
    (hInt_col_v : ∀ (t : ℝ) (i j : Fin r) (x : AddCircle L),
      Integrable (fun v : ℝ ↦ φ i x v * genFpCollision (E t x) (φ j x) v) volume)
    (hInt_col_x : ∀ (t : ℝ) (i j : Fin r), Integrable (fun x : AddCircle L ↦
      velMomentCont (fun v ↦ φ i x v * genFpCollision (E t x) (φ j x) v)) volume) :
    IsContinuousMicroRomMicroOde L ε φ ρ E a := by
  classical
  rw [isContinuousMicroRomMicroOde_def]; intro t
  obtain ⟨dFluxM, dFluxG, hdM, hdG, hpde⟩ :=
    (isContinuousMicroEq_def L ε ρ E (fun t ↦ galerkinAnsatz φ (a t))).mp hmicro t
  refine ⟨dFluxM, dFluxG, hdM, fun x ↦ ?_, fun i ↦ ?_⟩
  · have hmom : (fun y ↦ velMomentCont (fun v ↦ v * galerkinAnsatz φ (a t) y v)) =
        fun y ↦ ∑ j : Fin r, a t j * velMomentCont (fun v ↦ v * φ j y v) :=
      funext fun y ↦ velMomentCont_mul_galerkinAnsatz φ (a t) y (fun j ↦ hφ_vel_int j y)
    simpa only [hmom] using hdG x
  · let w₁ : AddCircle L → ℝ → ℝ := fun x v ↦ ∑ j : Fin r, deriv (fun s : ℝ ↦ a s j) t * φ j x v
    let w₂ : AddCircle L → ℝ → ℝ :=
      fun x v ↦ ∑ j : Fin r, a t j * (v * dxDeriv L (fun z ↦ φ j z v) x)
    let w₃ : AddCircle L → ℝ → ℝ := fun x v ↦ dRhoMaxwellian (E t x) v * dFluxG x +
      dEMaxwellian (ρ t x) (E t x) v * periodicPoisson L dFluxG x
    let w₄ : AddCircle L → ℝ → ℝ :=
      fun x v ↦ ε⁻¹ * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ t y) (E t y) v) x)
    let w₅ : AddCircle L → ℝ → ℝ := fun x v ↦ ε⁻¹ * (dRhoMaxwellian (E t x) v * dFluxM x +
      dEMaxwellian (ρ t x) (E t x) v * periodicPoisson L dFluxM x)
    let wRhs : AddCircle L → ℝ → ℝ :=
      fun x v ↦ ε⁻¹ * ∑ j : Fin r, a t j * genFpCollision (E t x) (φ j x) v
    have hw_eq : ∀ x v, (((w₁ x v + w₂ x v) - w₃ x v) + w₄ x v) - w₅ x v = wRhs x v := by
      intro x v
      have hx_g : v * dxDeriv L (fun y ↦ galerkinAnsatz φ (a t) y v) x = w₂ x v := by
        rw [dxDeriv_galerkinAnsatz φ (a t) x v (fun j ↦ hφ_xdiff j x v), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h_xy := hpde x v
      rw [deriv_galerkinAnsatz φ a t x v (ha_diff t), genFpCollision_galerkinAnsatz (E t x) φ
        (a t) x v (fun j w ↦ hφ_vdiff j x w) (fun j ↦ hφ_vdiff2 j x v)] at h_xy
      dsimp only [w₁, w₂, w₃, w₄, w₅, wRhs] at h_xy hx_g ⊢; linarith
    have hproj := xvInnerCont_congr_right (u := φ i) hw_eq
    obtain ⟨hv_w₁, hx_w₁, hw₁_sum⟩ := xvInnerCont_galerkin_sum_pack (φ i)
      (fun j ↦ deriv (fun s : ℝ ↦ a s j) t) φ (hInt_basis_v i) (hInt_basis_x i)
    obtain ⟨hv_w₂, hx_w₂, hw₂_sum⟩ := xvInnerCont_galerkin_sum_pack (φ i) (a t)
      (fun j y v ↦ v * dxDeriv L (fun z ↦ φ j z v) y) (hInt_adv_v i) (hInt_adv_x i)
    obtain ⟨hv_w₃, hx_w₃⟩ := xvInnerCont_dFlux_pair (φ i) (ρ t) (E t) dFluxG
      (hInt_rho_v t i) (hInt_E_v t i) (hInt_rho_x t i) (hInt_E_x t i)
    obtain ⟨hv_w₅_raw, hx_w₅_raw⟩ := xvInnerCont_dFlux_pair (φ i) (ρ t) (E t) dFluxM
      (hInt_rho_v t i) (hInt_E_v t i) (hInt_rho_x t i) (hInt_E_x t i)
    obtain ⟨hv_w₄, hx_w₄⟩ := xvInnerCont_const_mul_pack ε⁻¹ (φ i)
      (fun y v ↦ v * dxDeriv L (fun z ↦ shiftedMaxwellian (ρ t z) (E t z) v) y)
      (hInt_j1_v t i) (hInt_j1_x t i)
    obtain ⟨hv_w₅, hx_w₅⟩ := xvInnerCont_const_mul_pack ε⁻¹ (φ i)
      (fun y v ↦ dRhoMaxwellian (E t y) v * dFluxM y +
        dEMaxwellian (ρ t y) (E t y) v * periodicPoisson L dFluxM y) hv_w₅_raw hx_w₅_raw
    obtain ⟨hv_12, hx_12, heq_12⟩ := xvInnerCont_add_right_pack hv_w₁ hv_w₂ hx_w₁ hx_w₂
    obtain ⟨hv_123, hx_123, heq_123⟩ := xvInnerCont_sub_right_pack hv_12 hv_w₃ hx_12 hx_w₃
    obtain ⟨hv_1234, hx_1234, heq_1234⟩ := xvInnerCont_add_right_pack hv_123 hv_w₄ hx_123 hx_w₄
    rw [xvInnerCont_sub_right hv_1234 hv_w₅ hx_1234 hx_w₅, heq_1234, heq_123, heq_12] at hproj
    have hw₁_id : xvInnerCont L (φ i) w₁ = deriv (fun s : ℝ ↦ a s i) t := by
      dsimp only [w₁]; rw [hw₁_sum]
      have horth : ∀ j : Fin r, deriv (fun s : ℝ ↦ a s j) t * xvInnerCont L (φ i) (φ j) =
          if i = j then deriv (fun s : ℝ ↦ a s j) t else 0 := fun j ↦ by
        rw [(isContinuousOrthonormalBasis_def L r φ).mp hBasis i j]; split_ifs <;> ring
      simp only [horth, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hw₃_id : xvInnerCont L (φ i) w₃ = J3Term L (φ i) (ρ t) (E t) dFluxG := rfl
    have hw₄_id : xvInnerCont L (φ i) w₄ = ε⁻¹ * J1Term L (φ i) (ρ t) (E t) := by
      dsimp only [w₄]; rw [xvInnerCont_smul_right, J1Term_def]
    have hw₅_id : xvInnerCont L (φ i) w₅ = ε⁻¹ * J2Term L (φ i) (ρ t) (E t) dFluxM := by
      dsimp only [w₅]; rw [xvInnerCont_smul_right, J2Term_def]
    have hwRhs_id : xvInnerCont L (φ i) wRhs = ε⁻¹ * ∑ j : Fin r, a t j *
        xvInnerCont L (φ i) (fun y v ↦ genFpCollision (E t y) (φ j y) v) := by
      dsimp only [wRhs]
      rw [xvInnerCont_smul_right, (xvInnerCont_galerkin_sum_pack (φ i) (a t)
        (fun j y v ↦ genFpCollision (E t y) (φ j y) v) (hInt_col_v t i) (hInt_col_x t i)).2.2]
    rw [hw₁_id, hw₂_sum, hw₃_id, hw₄_id, hw₅_id, hwRhs_id] at hproj
    linarith

end GalerkinReduction

/-! ### 2. Continuous Field Maps and Integral Identities (Section 3.2) -/

section FieldMaps

/-- First continuous field-map kernel
$h_1(x, E) := -\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} \partial_x \phi(x, v)\,v\,
e^{-(v - E)^2 / 2}\,\mathrm{d}v$ (`eq:h1_kernel_def`). -/
noncomputable def h1Kernel (L : ℝ) (φ : AddCircle L → ℝ → ℝ) (x : AddCircle L) (E : ℝ) : ℝ :=
  -(1 / Real.sqrt (2 * Real.pi)) *
    ∫ v : ℝ, dxDeriv L (fun y ↦ φ y v) x * v * Real.exp (-((v - E) ^ 2) / 2)

/-- Unfolded definition of `h1Kernel`. -/
theorem h1Kernel_def (L : ℝ) (φ : AddCircle L → ℝ → ℝ) (x : AddCircle L) (E : ℝ) :
    h1Kernel L φ x E = -(1 / Real.sqrt (2 * Real.pi)) *
      ∫ v : ℝ, dxDeriv L (fun y ↦ φ y v) x * v * Real.exp (-((v - E) ^ 2) / 2) := rfl

/-- Second continuous field-map kernel
$h_2(x, E) := \frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} \phi(x, v)\,
e^{-(v - E)^2 / 2}\,\mathrm{d}v$ (`eq:h2_kernel_def`). -/
noncomputable def h2Kernel {L : ℝ} (φ : AddCircle L → ℝ → ℝ) (x : AddCircle L) (E : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ v : ℝ, φ x v * Real.exp (-((v - E) ^ 2) / 2)

/-- Unfolded definition of `h2Kernel`. -/
theorem h2Kernel_def {L : ℝ} (φ : AddCircle L → ℝ → ℝ) (x : AddCircle L) (E : ℝ) :
    h2Kernel φ x E = (1 / Real.sqrt (2 * Real.pi)) *
      ∫ v : ℝ, φ x v * Real.exp (-((v - E) ^ 2) / 2) := rfl

/-- Field derivative kernel
$\partial_E h_2(x, E) := \frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} \phi(x, v)\,(v - E)\,
e^{-(v - E)^2 / 2}\,\mathrm{d}v$ (`eq:h2x_kernel_def`). -/
noncomputable def dEH2Kernel {L : ℝ} (φ : AddCircle L → ℝ → ℝ) (x : AddCircle L) (E : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ v : ℝ, φ x v * (v - E) * Real.exp (-((v - E) ^ 2) / 2)

/-- Unfolded definition of `dEH2Kernel`. -/
theorem dEH2Kernel_def {L : ℝ} (φ : AddCircle L → ℝ → ℝ) (x : AddCircle L) (E : ℝ) :
    dEH2Kernel φ x E = (1 / Real.sqrt (2 * Real.pi)) *
      ∫ v : ℝ, φ x v * (v - E) * Real.exp (-((v - E) ^ 2) / 2) := rfl

private lemma neg_sq_sub_div_two_le {v E E₀ : ℝ} (hE : E ∈ Metric.ball E₀ 1) :
    -((v - E) ^ 2) / 2 ≤ 1 / 2 - (v - E₀) ^ 2 / 4 := by
  have hdist : |E - E₀| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hE
  nlinarith [abs_nonneg (E - E₀), sq_abs (E - E₀), sq_nonneg ((v - E₀) - 2 * (E - E₀))]

/-- Differentiation under the velocity integral for `h2Kernel` on bounded measurable
modes (`eq:h2x_kernel_def`). -/
theorem hasDerivAt_h2Kernel {L : ℝ} {φ : AddCircle L → ℝ → ℝ} {x : AddCircle L}
    {E₀ B : ℝ} (hmeas : AEStronglyMeasurable (φ x) volume) (hbound : ∀ v : ℝ, |φ x v| ≤ B) :
    HasDerivAt (h2Kernel φ x) (dEH2Kernel φ x E₀) E₀ := by
  let F : ℝ → ℝ → ℝ := fun E v ↦ φ x v * Real.exp (-((v - E) ^ 2) / 2)
  let F' : ℝ → ℝ → ℝ := fun E v ↦ φ x v * (v - E) * Real.exp (-((v - E) ^ 2) / 2)
  let env : ℝ → ℝ := fun v ↦
    B * Real.exp (1 / 2) * ((|v - E₀| + 1) * Real.exp (-(1 / 4 : ℝ) * (v - E₀) ^ 2))
  have hB_nonneg : 0 ≤ B := (abs_nonneg (φ x 0)).trans (hbound 0)
  have hexp_cont : ∀ E : ℝ, Continuous (fun v : ℝ ↦ Real.exp (-((v - E) ^ 2) / 2)) := fun E ↦
    Real.continuous_exp.comp ((((continuous_id.sub continuous_const).pow 2).neg).div_const 2)
  have hF_meas : ∀ E : ℝ, AEStronglyMeasurable (F E) volume :=
    fun E ↦ hmeas.mul (hexp_cont E).aestronglyMeasurable
  have hF_int : Integrable (F E₀) volume := by
    refine (((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ))
      (by norm_num)).comp_sub_right E₀).const_mul B).mono (hF_meas E₀) (ae_of_all volume fun v ↦ ?_)
    have hnorm : ‖F E₀ v‖ = |φ x v| * Real.exp (-(1 / 2 : ℝ) * (v - E₀) ^ 2) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; congr 2; ring
    rw [hnorm, Real.norm_of_nonneg (mul_nonneg hB_nonneg (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hbound v) (Real.exp_pos _).le
  have hF'_meas : AEStronglyMeasurable (F' E₀) volume :=
    (hmeas.mul (continuous_id.sub continuous_const).aestronglyMeasurable).mul
      (hexp_cont E₀).aestronglyMeasurable
  have henv_int : Integrable env volume := by
    have h0 : Integrable (fun v ↦ Real.exp (-(1 / 4 : ℝ) * (v - E₀) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).comp_sub_right E₀
    have habs : Integrable (fun w ↦ |w * Real.exp (-(1 / 4 : ℝ) * w ^ 2)|) volume :=
      (integrable_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).abs
    have heq : (fun w ↦ |w * Real.exp (-(1 / 4 : ℝ) * w ^ 2)|) =
        fun w ↦ |w| * Real.exp (-(1 / 4 : ℝ) * w ^ 2) :=
      funext fun w ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [heq] at habs
    refine (((habs.comp_sub_right E₀).add h0).const_mul (B * Real.exp (1 / 2))).congr
      (ae_of_all volume fun _ ↦ ?_)
    dsimp only [env, Pi.add_apply]; ring
  have h_bound : ∀ v : ℝ, ∀ E ∈ Metric.ball E₀ 1, ‖F' E v‖ ≤ env v := by
    intro v E hE
    have hdist : |E - E₀| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hE
    have hve : |v - E| ≤ |v - E₀| + 1 := by
      have hsub : |v - E| = |(v - E₀) - (E - E₀)| := by ring_nf
      linarith [abs_sub (v - E₀) (E - E₀)]
    have hexp : Real.exp (-((v - E) ^ 2) / 2) ≤
        Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (v - E₀) ^ 2) := by
      have hle : Real.exp (-((v - E) ^ 2) / 2) ≤ Real.exp (1 / 2 - (v - E₀) ^ 2 / 4) :=
        Real.exp_le_exp.mpr (neg_sq_sub_div_two_le hE)
      rwa [show 1 / 2 - (v - E₀) ^ 2 / 4 = 1 / 2 + -(1 / 4 : ℝ) * (v - E₀) ^ 2 by ring,
        Real.exp_add] at hle
    have hnorm : ‖F' E v‖ = |φ x v| * |v - E| * Real.exp (-((v - E) ^ 2) / 2) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    have h1 : |φ x v| * |v - E| * Real.exp (-((v - E) ^ 2) / 2) ≤
        B * (|v - E₀| + 1) * Real.exp (-((v - E) ^ 2) / 2) := mul_le_mul_of_nonneg_right
      (mul_le_mul (hbound v) hve (abs_nonneg _) hB_nonneg) (Real.exp_pos _).le
    have h2 : B * (|v - E₀| + 1) * Real.exp (-((v - E) ^ 2) / 2) ≤ env v := by
      rw [show env v = B * (|v - E₀| + 1) *
          (Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (v - E₀) ^ 2)) by dsimp only [env]; ring]
      exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hB_nonneg (by positivity))
    exact h1.trans h2
  have h_diff : ∀ v : ℝ, ∀ E ∈ Metric.ball E₀ 1, HasDerivAt (fun e : ℝ ↦ F e v) (F' E v) E :=
    fun v E _ ↦ by
      have hsq : HasDerivAt (fun e : ℝ ↦ -((v - e) ^ 2) / 2) (v - E) E := by
        convert ((((hasDerivAt_id' E).const_sub v).pow 2).neg).div_const 2 using 1; ring
      convert (hsq.exp).const_mul (φ x v) using 1; dsimp only [F']; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds E₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    (ae_of_all volume h_bound) henv_int (ae_of_all volume h_diff)).2
  have h2_eq : h2Kernel φ x = fun E ↦ (1 / Real.sqrt (2 * Real.pi)) * ∫ v : ℝ, F E v := rfl
  rw [h2_eq, dEH2Kernel_def]; exact hres.const_mul (1 / Real.sqrt (2 * Real.pi))

/-- `deriv` form of `hasDerivAt_h2Kernel`. -/
theorem deriv_h2Kernel_eq_dEH2Kernel {L : ℝ} {φ : AddCircle L → ℝ → ℝ} {x : AddCircle L}
    {E₀ B : ℝ} (hmeas : AEStronglyMeasurable (φ x) volume) (hbound : ∀ v : ℝ, |φ x v| ≤ B) :
    deriv (h2Kernel φ x) E₀ = dEH2Kernel φ x E₀ := (hasDerivAt_h2Kernel hmeas hbound).deriv

/-- Integration-by-parts form of $\mathcal{J}_{1,i}$ (`eq:transport_ibp`):
$\mathcal{J}_{1,i} = -\langle v\,\partial_x \phi_i, M \rangle_{xv}$. -/
theorem J1Term_eq_neg_xvInnerCont {L : ℝ} [Fact (0 < L)]
    {φi : AddCircle L → ℝ → ℝ} {ρ E : C(AddCircle L, ℝ)}
    (hφ_diff : ∀ (v t : ℝ), DifferentiableAt ℝ (fun s : ℝ ↦ φi (s : AddCircle L) v) t)
    (hφ_dx_int : ∀ v : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ dxDeriv L (fun y ↦ φi y v) (t : AddCircle L)) volume 0 L)
    (hρ_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ρ (s : AddCircle L)) t)
    (hE_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ E (s : AddCircle L)) t)
    (hρ_dx_int : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L ρ (t : AddCircle L)) volume 0 L)
    (hE_dx_int : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L E (t : AddCircle L)) volume 0 L)
    (hInt₁ : Integrable (Function.uncurry fun (x : AddCircle L) (v : ℝ) ↦
      φi x v * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x))
      (volume.prod volume))
    (hInt₂ : Integrable (Function.uncurry fun (x : AddCircle L) (v : ℝ) ↦
      dxDeriv L (fun y ↦ φi y v) x * (v * shiftedMaxwellian (ρ x) (E x) v))
      (volume.prod volume)) :
    J1Term L φi ρ E = -xvInnerCont L (fun y v ↦ v * dxDeriv L (fun z ↦ φi z v) y)
      (fun y v ↦ shiftedMaxwellian (ρ y) (E y) v) := by
  rw [J1Term_def, xvInnerCont_def, xvInnerCont_def]
  simp_rw [velMomentCont_def]
  rw [MeasureTheory.integral_integral_swap hInt₁]
  have hibp_v : ∀ v : ℝ,
      (∫ x : AddCircle L, φi x v * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x)) =
        -∫ x : AddCircle L,
          dxDeriv L (fun y ↦ φi y v) x * (v * shiftedMaxwellian (ρ x) (E x) v) := by
    intro v
    have hM_diff : ∀ t : ℝ, DifferentiableAt ℝ
        (fun s : ℝ ↦ shiftedMaxwellian (ρ (s : AddCircle L)) (E (s : AddCircle L)) v) t :=
      fun t ↦ (hasDerivAt_shiftedMaxwellian_comp (hρ_diff t).hasDerivAt
        (hE_diff t).hasDerivAt).differentiableAt
    have hM_dx_int : IntervalIntegrable (fun t : ℝ ↦
        dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) (t : AddCircle L)) volume 0 L := by
      have heq : (fun t : ℝ ↦
          dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) (t : AddCircle L)) = fun t : ℝ ↦
          dRhoMaxwellian (E (t : AddCircle L)) v * dxDeriv L ρ (t : AddCircle L) +
            dEMaxwellian (ρ (t : AddCircle L)) (E (t : AddCircle L)) v *
              dxDeriv L E (t : AddCircle L) := funext fun t ↦
        dxDeriv_shiftedMaxwellian_comp (ac_differentiableAt_shift hρ_diff (t : AddCircle L))
          (ac_differentiableAt_shift hE_diff (t : AddCircle L))
      have hexpE : Continuous (fun t : ℝ ↦ Real.exp (-((v - E (t : AddCircle L)) ^ 2) / 2)) :=
        Real.continuous_exp.comp ((((continuous_const.sub
          (E.continuous.comp (AddCircle.continuous_mk' L))).pow 2).neg).div_const 2)
      have hc₁ : Continuous (fun t : ℝ ↦ dRhoMaxwellian (E (t : AddCircle L)) v) := by
        simp_rw [dRhoMaxwellian_def]; exact continuous_const.mul hexpE
      have hc₂ : Continuous
          (fun t : ℝ ↦ dEMaxwellian (ρ (t : AddCircle L)) (E (t : AddCircle L)) v) := by
        simp_rw [dEMaxwellian_def, shiftedMaxwellian_def]
        exact (continuous_const.sub (E.continuous.comp (AddCircle.continuous_mk' L))).mul
          (((ρ.continuous.comp (AddCircle.continuous_mk' L)).div_const _).mul hexpE)
      rw [heq]; exact (hρ_dx_int.continuousOn_mul hc₁.continuousOn).add
        (hE_dx_int.continuousOn_mul hc₂.continuousOn)
    have hibp := integral_mul_dxDeriv_eq_neg (hφ_diff v) hM_diff (hφ_dx_int v) hM_dx_int
    have hm1 : (fun x ↦ φi x v * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x)) =
        fun x ↦ v * (φi x v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x) :=
      funext fun _ ↦ by ring
    have hm2 : (fun x ↦ dxDeriv L (fun y ↦ φi y v) x * (v * shiftedMaxwellian (ρ x) (E x) v)) =
        fun x ↦ v * (dxDeriv L (fun y ↦ φi y v) x * shiftedMaxwellian (ρ x) (E x) v) :=
      funext fun _ ↦ by ring
    rw [hm1, hm2, integral_const_mul, integral_const_mul, hibp]; ring
  simp_rw [hibp_v]
  rw [integral_neg, (MeasureTheory.integral_integral_swap hInt₂).symm]
  congr 1
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  refine integral_congr_ae (ae_of_all volume fun v ↦ ?_)
  dsimp only; ring

/-- Reduction of $\mathcal{J}_{1,i}$ via periodic integration by parts in $x$ and Fubini's theorem
(`eq:transport_ibp`):
$\mathcal{J}_{1,i} = \int_{\Omega_x} \rho(x)\,h_{1,i}(x, E(x))\,\mathrm{d}x$. -/
theorem J1Term_eq_integral_rho_mul_h1Kernel {L : ℝ} [Fact (0 < L)]
    {φi : AddCircle L → ℝ → ℝ} {ρ E : C(AddCircle L, ℝ)}
    (hφ_diff : ∀ (v t : ℝ), DifferentiableAt ℝ (fun s : ℝ ↦ φi (s : AddCircle L) v) t)
    (hφ_dx_int : ∀ v : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ dxDeriv L (fun y ↦ φi y v) (t : AddCircle L)) volume 0 L)
    (hρ_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ρ (s : AddCircle L)) t)
    (hE_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ E (s : AddCircle L)) t)
    (hρ_dx_int : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L ρ (t : AddCircle L)) volume 0 L)
    (hE_dx_int : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L E (t : AddCircle L)) volume 0 L)
    (hInt₁ : Integrable (Function.uncurry fun (x : AddCircle L) (v : ℝ) ↦
      φi x v * (v * dxDeriv L (fun y ↦ shiftedMaxwellian (ρ y) (E y) v) x))
      (volume.prod volume))
    (hInt₂ : Integrable (Function.uncurry fun (x : AddCircle L) (v : ℝ) ↦
      dxDeriv L (fun y ↦ φi y v) x * (v * shiftedMaxwellian (ρ x) (E x) v))
      (volume.prod volume)) :
    J1Term L φi ρ E = ∫ x : AddCircle L, ρ x * h1Kernel L φi x (E x) := by
  rw [J1Term_eq_neg_xvInnerCont hφ_diff hφ_dx_int hρ_diff hE_diff hρ_dx_int hE_dx_int
      hInt₁ hInt₂, xvInnerCont_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only
  have hinner : (fun v ↦ v * dxDeriv L (fun z ↦ φi z v) x * shiftedMaxwellian (ρ x) (E x) v) =
      fun v ↦ (ρ x * (1 / Real.sqrt (2 * Real.pi))) *
        (dxDeriv L (fun y ↦ φi y v) x * v * Real.exp (-((v - E x) ^ 2) / 2)) :=
    funext fun v ↦ by rw [shiftedMaxwellian_def]; ring
  rw [velMomentCont_def, hinner, integral_const_mul, h1Kernel_def]; ring

/-- Reduction of $\mathcal{J}_{2,i}$ in terms of $h_{2,i}$ and $\partial_E h_{2,i}$
(`eq:tangent_expand`). -/
theorem J2Term_eq_integral_h2Kernel {L : ℝ} [Fact (0 < L)]
    {φi : AddCircle L → ℝ → ℝ} {ρ E dFluxM : C(AddCircle L, ℝ)}
    (hInt_rho : ∀ x, Integrable (fun v ↦ φi x v * dRhoMaxwellian (E x) v) volume)
    (hInt_E : ∀ x, Integrable (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v) volume) :
    J2Term L φi ρ E dFluxM = ∫ x : AddCircle L,
      (dFluxM x * h2Kernel φi x (E x) +
        ρ x * periodicPoisson L dFluxM x * dEH2Kernel φi x (E x)) := by
  rw [J2Term_def, xvInnerCont_def]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_); dsimp only
  have hsplit : (fun v ↦ φi x v * (dRhoMaxwellian (E x) v * dFluxM x +
      dEMaxwellian (ρ x) (E x) v * periodicPoisson L dFluxM x)) = fun v ↦
      dFluxM x * (φi x v * dRhoMaxwellian (E x) v) +
        periodicPoisson L dFluxM x * (φi x v * dEMaxwellian (ρ x) (E x) v) :=
    funext fun _ ↦ by ring
  rw [hsplit, velMomentCont_add ((hInt_rho x).const_mul (dFluxM x))
      ((hInt_E x).const_mul (periodicPoisson L dFluxM x)), velMomentCont_smul, velMomentCont_smul]
  have h2_eq : velMomentCont (fun v ↦ φi x v * dRhoMaxwellian (E x) v) = h2Kernel φi x (E x) := by
    have heq : (fun v ↦ φi x v * dRhoMaxwellian (E x) v) = fun v ↦
        (1 / Real.sqrt (2 * Real.pi)) * (φi x v * Real.exp (-((v - E x) ^ 2) / 2)) :=
      funext fun v ↦ by rw [dRhoMaxwellian_def]; ring
    rw [velMomentCont_def, h2Kernel_def, heq, integral_const_mul]
  have dh2_eq : velMomentCont (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v) =
      ρ x * dEH2Kernel φi x (E x) := by
    have heq : (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v) = fun v ↦
        (ρ x * (1 / Real.sqrt (2 * Real.pi))) *
          (φi x v * (v - E x) * Real.exp (-((v - E x) ^ 2) / 2)) :=
      funext fun v ↦ by rw [dEMaxwellian_def, shiftedMaxwellian_def]; ring
    rw [velMomentCont_def, dEH2Kernel_def, heq, integral_const_mul]; ring
  rw [h2_eq, dh2_eq]; ring

/-- Reduction of $\mathcal{J}_{3,i}$ using linearity (`map_sum`, `map_smul`) of
`periodicPoisson` (`eq:micro_tangent_reduced`). -/
theorem J3Term_eq_sum_integral_h2Kernel {L : ℝ} [Fact (0 < L)] {r : ℕ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {φi : AddCircle L → ℝ → ℝ} {a : Fin r → ℝ}
    {ρ E dFluxG : C(AddCircle L, ℝ)} {dFluxPhi : Fin r → C(AddCircle L, ℝ)}
    (hdG : ∀ x, dFluxG x =
      dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * galerkinAnsatz φ a y v)) x)
    (hdPhi : ∀ j x, dFluxPhi j x = dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) x)
    (hInt_vel : ∀ j y, Integrable (fun v : ℝ ↦ v * φ j y v) volume)
    (hDiff_vel : ∀ j x, DifferentiableAt ℝ
      (fun s : ℝ ↦ velMomentCont (fun v : ℝ ↦ v * φ j (x + (s : AddCircle L)) v)) 0)
    (hInt_rho : ∀ x, Integrable (fun v ↦ φi x v * dRhoMaxwellian (E x) v) volume)
    (hInt_E : ∀ x, Integrable (fun v ↦ φi x v * dEMaxwellian (ρ x) (E x) v) volume)
    (hInt_x : ∀ j : Fin r, Integrable (fun x : AddCircle L ↦
      dFluxPhi j x * h2Kernel φi x (E x) +
        ρ x * periodicPoisson L (dFluxPhi j) x * dEH2Kernel φi x (E x)) volume) :
    J3Term L φi ρ E dFluxG = ∑ j : Fin r, a j * ∫ x : AddCircle L,
      (dFluxPhi j x * h2Kernel φi x (E x) +
        ρ x * periodicPoisson L (dFluxPhi j) x * dEH2Kernel φi x (E x)) := by
  have hdG_sum : dFluxG = ∑ j : Fin r, a j • dFluxPhi j := by
    ext x
    rw [hdG x, dxDeriv_velMomentCont_mul_galerkinAnsatz φ a x hInt_vel (fun j ↦ hDiff_vel j x)]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      hdPhi]
  have hP_sum : periodicPoisson L dFluxG = ∑ j : Fin r, a j • periodicPoisson L (dFluxPhi j) := by
    rw [hdG_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul (periodicPoisson L) (a j) (dFluxPhi j)
  rw [J3Term_def, ← J2Term_def, J2Term_eq_integral_h2Kernel (dFluxM := dFluxG) hInt_rho hInt_E]
  have hpt : (fun x ↦ dFluxG x * h2Kernel φi x (E x) +
        ρ x * periodicPoisson L dFluxG x * dEH2Kernel φi x (E x)) =
      fun x ↦ ∑ j : Fin r, a j * (dFluxPhi j x * h2Kernel φi x (E x) +
        ρ x * periodicPoisson L (dFluxPhi j) x * dEH2Kernel φi x (E x)) := funext fun x ↦ by
    rw [hP_sum, hdG_sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finset_sum' Finset.univ fun j _ ↦ (hInt_x j).const_mul (a j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (a j) _

end FieldMaps

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section ContinuousWitnesses

/-- Concrete 2-mode Hermite--Gaussian basis on `AddCircle L × ℝ` for verifying non-vacuity of
`IsContinuousOrthonormalBasis` and `hasDerivAt_h2Kernel`. -/
noncomputable def hermiteTwoModeBasis (L : ℝ) : Fin 2 → AddCircle L → ℝ → ℝ
  | ⟨0, _⟩ => fun _ v ↦
      (1 / Real.sqrt L) * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * Real.exp (-(v ^ 2) / 4)
  | ⟨1, _⟩ => fun _ v ↦
      (1 / Real.sqrt L) * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * v * Real.exp (-(v ^ 2) / 4)

private lemma hermiteTwoMode_inner_eq_const {L : ℝ} [hL : Fact (0 < L)]
    (i j : Fin 2) (target : ℝ)
    (hmom : ∀ x : AddCircle L, velMomentCont
      (fun v ↦ hermiteTwoModeBasis L i x v * hermiteTwoModeBasis L j x v) = target) :
    xvInnerCont L (hermiteTwoModeBasis L i) (hermiteTwoModeBasis L j) = L * target := by
  rw [xvInnerCont_def]; simp_rw [hmom]; exact integral_const_ac' target

/-- Non-vacuity witness: `hermiteTwoModeBasis L` is a continuous orthonormal basis on
`AddCircle L × ℝ` for every $L > 0$. -/
theorem isContinuousOrthonormalBasis_hermiteTwoModeBasis (L : ℝ) [hL : Fact (0 < L)] :
    IsContinuousOrthonormalBasis L 2 (hermiteTwoModeBasis L) := by
  have hL_pos : 0 < L := hL.out
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_c : (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi)))) ^ 2 =
      L⁻¹ * (1 / Real.sqrt (2 * Real.pi)) := by
    rw [mul_pow, div_pow, one_pow, div_pow, one_pow, Real.sq_sqrt hL_pos.le,
      Real.sq_sqrt hpi_pos.le, one_div]
  have hexp_sq : ∀ v : ℝ, Real.exp (-(v ^ 2) / 4) * Real.exp (-(v ^ 2) / 4) =
      Real.exp (-(v ^ 2) / 2) := fun v ↦ by rw [← Real.exp_add]; congr 1; ring
  have h00 : xvInnerCont L (hermiteTwoModeBasis L 0) (hermiteTwoModeBasis L 0) = 1 := by
    rw [hermiteTwoMode_inner_eq_const 0 0 L⁻¹ fun x ↦ ?_, mul_inv_cancel₀ hL_pos.ne']
    have heq : (fun v ↦ hermiteTwoModeBasis L 0 x v * hermiteTwoModeBasis L 0 x v) =
        fun v ↦ L⁻¹ * unitMaxwellian 0 v := funext fun v ↦ by
      dsimp only [hermiteTwoModeBasis]; rw [unitMaxwellian_def, sub_zero]
      have hc : (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) *
            Real.exp (-(v ^ 2) / 4)) * (1 / Real.sqrt L *
            (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * Real.exp (-(v ^ 2) / 4)) =
          (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi)))) ^ 2 *
            (Real.exp (-(v ^ 2) / 4) * Real.exp (-(v ^ 2) / 4)) := by ring
      rw [hc, hnorm_c, hexp_sq v]; ring
    rw [heq, velMomentCont_smul, velMomentCont_unitMaxwellian, mul_one]
  have h01 : xvInnerCont L (hermiteTwoModeBasis L 0) (hermiteTwoModeBasis L 1) = 0 := by
    rw [hermiteTwoMode_inner_eq_const 0 1 0 fun x ↦ ?_, mul_zero]
    have heq : (fun v ↦ hermiteTwoModeBasis L 0 x v * hermiteTwoModeBasis L 1 x v) =
        fun v ↦ L⁻¹ * (v * unitMaxwellian 0 v) := funext fun v ↦ by
      dsimp only [hermiteTwoModeBasis]; rw [unitMaxwellian_def, sub_zero]
      have hc : (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) *
            Real.exp (-(v ^ 2) / 4)) * (1 / Real.sqrt L *
            (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * v * Real.exp (-(v ^ 2) / 4)) =
          (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi)))) ^ 2 *
            (v * (Real.exp (-(v ^ 2) / 4) * Real.exp (-(v ^ 2) / 4))) := by ring
      rw [hc, hnorm_c, hexp_sq v]; ring
    rw [heq, velMomentCont_smul, velMomentCont_mul_unitMaxwellian, mul_zero]
  have h11 : xvInnerCont L (hermiteTwoModeBasis L 1) (hermiteTwoModeBasis L 1) = 1 := by
    rw [hermiteTwoMode_inner_eq_const 1 1 L⁻¹ fun x ↦ ?_, mul_inv_cancel₀ hL_pos.ne']
    have heq : (fun v ↦ hermiteTwoModeBasis L 1 x v * hermiteTwoModeBasis L 1 x v) =
        fun v ↦ L⁻¹ * (v * dEMaxwellian 1 0 v) := funext fun v ↦ by
      dsimp only [hermiteTwoModeBasis]; rw [dEMaxwellian_def, shiftedMaxwellian_def, sub_zero]
      have hc : (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * v *
            Real.exp (-(v ^ 2) / 4)) * (1 / Real.sqrt L *
            (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * v * Real.exp (-(v ^ 2) / 4)) =
          (1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi)))) ^ 2 *
            (v * v * (Real.exp (-(v ^ 2) / 4) * Real.exp (-(v ^ 2) / 4))) := by ring
      rw [hc, hnorm_c, hexp_sq v]; ring
    rw [heq, velMomentCont_smul, velMomentCont_mul_dEMaxwellian, mul_one]
  rw [isContinuousOrthonormalBasis_def]; intro i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · rw [xvInnerCont_comm]; exact h01
  · exact h11

/-- Non-vacuity check for `hasDerivAt_h2Kernel`: both modes of `hermiteTwoModeBasis`
satisfy exact parametric differentiation under the velocity integral. -/
theorem hasDerivAt_h2Kernel_hermiteTwoModeBasis (L : ℝ) (i : Fin 2)
    (x : AddCircle L) (E₀ : ℝ) :
    HasDerivAt (h2Kernel (hermiteTwoModeBasis L i) x)
      (dEH2Kernel (hermiteTwoModeBasis L i) x E₀) E₀ := by
  let c : ℝ := 1 / Real.sqrt L * (1 / Real.sqrt (Real.sqrt (2 * Real.pi)))
  have hc_nonneg : 0 ≤ c := by positivity
  have hexp_cont : Continuous (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 4)) :=
    Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 4)
  have hexp_le_one : ∀ v : ℝ, Real.exp (-(v ^ 2) / 4) ≤ 1 :=
    fun v ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
  have hvexp_le_one : ∀ v : ℝ, |v| * Real.exp (-(v ^ 2) / 4) ≤ 1 := fun v ↦ by
    have h1 : |v| ≤ 1 + v ^ 2 / 4 := by nlinarith [sq_nonneg (1 - |v| / 2), sq_abs v]
    have h3 : Real.exp (-(v ^ 2) / 4) = (Real.exp (v ^ 2 / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1.trans (by linarith [Real.add_one_le_exp (v ^ 2 / 4)])
  fin_cases i
  · refine hasDerivAt_h2Kernel (B := c) (continuous_const.mul hexp_cont).aestronglyMeasurable
      fun v ↦ ?_
    dsimp only [hermiteTwoModeBasis]
    rw [abs_mul, abs_of_nonneg hc_nonneg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hc_nonneg (hexp_le_one v)
  · refine hasDerivAt_h2Kernel (B := c)
      ((continuous_const.mul continuous_id).mul hexp_cont).aestronglyMeasurable fun v ↦ ?_
    dsimp only [hermiteTwoModeBasis]
    rw [abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_of_le_one_right hc_nonneg (hvexp_le_one v)

/-- Periodicity of the non-constant density $2 + \cos(2\pi x)$ with period $1$. -/
theorem periodicCos_periodic :
    Function.Periodic (fun s : ℝ ↦ 2 + Real.cos (2 * Real.pi * s)) (1 : ℝ) := fun s ↦ by
  dsimp only
  rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Continuous $1$-periodic strictly positive density
$\rho_0(x) = 2 + \cos(2\pi x)$ on `AddCircle (1 : ℝ)`. -/
noncomputable def periodicCosDensity : C(AddCircle (1 : ℝ), ℝ) where
  toFun := periodicCos_periodic.lift
  continuous_toFun :=
    Continuous.quotient_liftOn' (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) _

/-- Unfolded definition of `periodicCosDensity`. -/
theorem periodicCosDensity_def :
    (periodicCosDensity : AddCircle (1 : ℝ) → ℝ) = periodicCos_periodic.lift := rfl

/-- Pointwise evaluation of `periodicCosDensity` at a real coordinate `t : ℝ`. -/
@[simp, grind =]
theorem periodicCosDensity_coe (t : ℝ) :
    periodicCosDensity (t : AddCircle (1 : ℝ)) = 2 + Real.cos (2 * Real.pi * t) := rfl

private lemma hasDerivAt_sin_two_pi_div (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sin (2 * Real.pi * r) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * s)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h1).div_const (2 * Real.pi)
  have hne : 2 * Real.pi ≠ 0 := by positivity
  have hd : Real.cos (2 * Real.pi * s) * (2 * Real.pi) / (2 * Real.pi) =
      Real.cos (2 * Real.pi * s) := mul_div_cancel_right₀ _ hne
  simpa only [Function.comp_def, hd] using hsin

/-- Non-constant continuous field-map and parametric manifold witness:
on `AddCircle (1 : ℝ)`, the spatially varying density `periodicCosDensity` and self-consistent
field `E = periodicPoisson 1 (periodicCosDensity - 2)` satisfy non-constancy (`ρ(0) ≠ ρ(1/2)` and
`E(0) ≠ E(1/4)`), exact `J2Term` field-map reduction (`eq:tangent_expand`) against
`hermiteTwoModeBasis`, and membership in `microManifold`. -/
theorem nonconstant_continuousFieldMap_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
    let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
    let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
    let dFluxM : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 1
    let gFam : ℝ × ℝ → ℝ → AddCircle (1 : ℝ) → ℝ → ℝ :=
      fun μ t x v ↦ μ.1 * Real.exp (-t) * hermiteTwoModeBasis (1 : ℝ) 1 x v
    ρ (0 : AddCircle (1 : ℝ)) ≠ ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      E (0 : AddCircle (1 : ℝ)) ≠ E ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∧
      J2Term (1 : ℝ) (hermiteTwoModeBasis (1 : ℝ) 0) ρ E dFluxM = ∫ x : AddCircle (1 : ℝ),
        (dFluxM x * h2Kernel (hermiteTwoModeBasis (1 : ℝ) 0) x (E x) +
          ρ x * periodicPoisson (1 : ℝ) dFluxM x *
            dEH2Kernel (hermiteTwoModeBasis (1 : ℝ) 0) x (E x)) ∧
      (fun x v ↦ hermiteTwoModeBasis (1 : ℝ) 1 x v) ∈
        microManifold (1 : ℝ) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) 1 gFam := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  dsimp only
  let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
  let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
  let dFluxM : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 1
  have hρ_ne : ρ (0 : AddCircle (1 : ℝ)) ≠ ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    have h0 : ρ ((0 : ℝ) : AddCircle (1 : ℝ)) = 3 := by
      rw [show ρ ((0 : ℝ) : AddCircle (1 : ℝ)) = 2 + Real.cos (2 * Real.pi * 0) from
        periodicCosDensity_coe 0, mul_zero, Real.cos_zero]
      norm_num
    have hhalf : ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      rw [show ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 2 + Real.cos (2 * Real.pi * (1 / 2)) from
        periodicCosDensity_coe (1 / 2),
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      norm_num
    rw [← AddCircle.coe_zero (1 : ℝ)]
    linarith [h0, hhalf]
  have hE_ne : E (0 : AddCircle (1 : ℝ)) ≠ E ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
    intro hEq
    have hcos_int : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ ↦ Real.cos (2 * Real.pi * r))
        volume a b := fun a b ↦
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hd_all : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ E (s : AddCircle (1 : ℝ)))
        (Real.cos (2 * Real.pi * t)) t := fun t ↦ by
      have hint_zero : ∫ z : AddCircle (1 : ℝ), (ρ - η) z = 0 := by
        rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add]
        have heq : (fun s : ℝ ↦ (ρ - η) (s : AddCircle (1 : ℝ))) =
            fun s ↦ Real.cos (2 * Real.pi * s) := funext fun s ↦ by
          simp only [ρ, η, ContinuousMap.sub_apply, periodicCosDensity_coe,
            ContinuousMap.const_apply]
          ring
        rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_sin_two_pi_div s) (hcos_int 0 1)]
        simp only [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero, zero_div, sub_self]
      have hd := hasDerivAt_periodicPoisson_coe (1 : ℝ) (ρ - η) t
      rw [hint_zero, mul_zero, sub_zero] at hd
      simpa only [E, ρ, η, ContinuousMap.sub_apply, periodicCosDensity_coe,
        ContinuousMap.const_apply, add_sub_cancel_left] using hd
    have h0' : E ((0 : ℝ) : AddCircle (1 : ℝ)) = E ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      simpa only [AddCircle.coe_zero] using hEq
    have hint_diff : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * t) =
        E ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) - E ((0 : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_all t) (hcos_int 0 (1 / 4))
    have hint_val : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * t) =
        1 / (2 * Real.pi) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_sin_two_pi_div s) (hcos_int 0 (1 / 4))]
      rw [mul_zero, Real.sin_zero, zero_div, sub_zero,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hzero : E ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) - E ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      sub_eq_zero.mpr h0'.symm
    linarith
  have hj2 : J2Term (1 : ℝ) (hermiteTwoModeBasis (1 : ℝ) 0) ρ E dFluxM =
      ∫ x : AddCircle (1 : ℝ),
        (dFluxM x * h2Kernel (hermiteTwoModeBasis (1 : ℝ) 0) x (E x) +
          ρ x * periodicPoisson (1 : ℝ) dFluxM x *
            dEH2Kernel (hermiteTwoModeBasis (1 : ℝ) 0) x (E x)) := by
    refine J2Term_eq_integral_h2Kernel (fun x ↦ ?_) (fun x ↦ ?_)
    · let c1 : ℝ := 1 / Real.sqrt 1 * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) *
        (1 / Real.sqrt (2 * Real.pi))
      have hexp4 : Continuous (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 4)) :=
        Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 4)
      have hexpE : Continuous (fun v : ℝ ↦ Real.exp (-((v - E x) ^ 2) / 2)) :=
        Real.continuous_exp.comp ((((continuous_id.sub continuous_const).pow 2).neg).div_const 2)
      have hmeas : AEStronglyMeasurable
          (fun v : ℝ ↦ hermiteTwoModeBasis (1 : ℝ) 0 x v * dRhoMaxwellian (E x) v) volume := by
        have hcont : Continuous (fun v : ℝ ↦
            (1 / Real.sqrt 1 * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) *
              Real.exp (-(v ^ 2) / 4)) *
            ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E x) ^ 2) / 2))) :=
          (continuous_const.mul hexp4).mul (continuous_const.mul hexpE)
        simpa only [hermiteTwoModeBasis, dRhoMaxwellian_def] using hcont.aestronglyMeasurable
      refine ((integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).const_mul |c1|).mono
        hmeas (ae_of_all volume fun v ↦ ?_)
      have hexp_le : Real.exp (-((v - E x) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v - E x)])
      have hfac : hermiteTwoModeBasis (1 : ℝ) 0 x v * dRhoMaxwellian (E x) v =
          c1 * Real.exp (-((v - E x) ^ 2) / 2) * Real.exp (-(v ^ 2) / 4) := by
        dsimp only [hermiteTwoModeBasis, c1]; rw [dRhoMaxwellian_def]; ring
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos (-((v - E x) ^ 2) / 2)), abs_of_pos (Real.exp_pos _),
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      calc |c1| * Real.exp (-((v - E x) ^ 2) / 2) * Real.exp (-(v ^ 2) / 4)
          ≤ |c1| * 1 * Real.exp (-(v ^ 2) / 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) (Real.exp_pos _).le
        _ = |c1| * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by rw [mul_one]; congr 2; ring
    · let c2 : ℝ := 1 / Real.sqrt 1 * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) *
        (ρ x / Real.sqrt (2 * Real.pi))
      have hexp4 : Continuous (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 4)) :=
        Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 4)
      have hexpE : Continuous (fun v : ℝ ↦ Real.exp (-((v - E x) ^ 2) / 2)) :=
        Real.continuous_exp.comp ((((continuous_id.sub continuous_const).pow 2).neg).div_const 2)
      have hmeas : AEStronglyMeasurable
          (fun v : ℝ ↦ hermiteTwoModeBasis (1 : ℝ) 0 x v * dEMaxwellian (ρ x) (E x) v) volume := by
        have hcont : Continuous (fun v : ℝ ↦
            (1 / Real.sqrt 1 * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) *
              Real.exp (-(v ^ 2) / 4)) *
            ((v - E x) * ((ρ x / Real.sqrt (2 * Real.pi)) *
              Real.exp (-((v - E x) ^ 2) / 2)))) :=
          (continuous_const.mul hexp4).mul
            ((continuous_id.sub continuous_const).mul (continuous_const.mul hexpE))
        simpa only [hermiteTwoModeBasis, dEMaxwellian_def, shiftedMaxwellian_def] using
          hcont.aestronglyMeasurable
      refine ((integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).const_mul |c2|).mono
        hmeas (ae_of_all volume fun v ↦ ?_)
      have hu : |v - E x| * Real.exp (-((v - E x) ^ 2) / 2) ≤ 1 := by
        have h1 : |v - E x| ≤ 1 + (v - E x) ^ 2 / 2 := by
          nlinarith [sq_nonneg (1 - |v - E x|), sq_abs (v - E x)]
        have h3 : Real.exp (-((v - E x) ^ 2) / 2) = (Real.exp ((v - E x) ^ 2 / 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [h3, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        exact h1.trans (by linarith [Real.add_one_le_exp ((v - E x) ^ 2 / 2)])
      have hfac : hermiteTwoModeBasis (1 : ℝ) 0 x v * dEMaxwellian (ρ x) (E x) v =
          c2 * ((v - E x) * Real.exp (-((v - E x) ^ 2) / 2)) * Real.exp (-(v ^ 2) / 4) := by
        dsimp only [hermiteTwoModeBasis, c2]; rw [dEMaxwellian_def, shiftedMaxwellian_def]; ring
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos (-(v ^ 2) / 4)),
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      have habs_u : |(v - E x) * Real.exp (-((v - E x) ^ 2) / 2)| =
          |v - E x| * Real.exp (-((v - E x) ^ 2) / 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [habs_u]
      calc |c2| * (|v - E x| * Real.exp (-((v - E x) ^ 2) / 2)) * Real.exp (-(v ^ 2) / 4)
          ≤ |c2| * 1 * Real.exp (-(v ^ 2) / 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) (Real.exp_pos _).le
        _ = |c2| * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by rw [mul_one]; congr 2; ring
  exact ⟨hρ_ne, hE_ne, hj2, ⟨(1, 1), ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩,
    funext fun x ↦ funext fun v ↦ by simp⟩⟩

end ContinuousWitnesses

end Papers.arxiv_2610_25569

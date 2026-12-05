module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Rego-Monteiro, E. M. F. Curado, "A
   Nonlinear $q$-Deformed Schrödinger Equation", arXiv:2602.11312 (v1),
   https://arxiv.org/abs/2602.11312, DOI: https://doi.org/10.1016/j.physleta.2025.131100. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_11312/README.md.
-/

public import Papers.arxiv_2602_11312.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Deformed Hamiltonian, Energy Conservation, and Momentum Balance

Formalizes Section 4 (Subsections 4.1 and 4.2, eqs. 27–47) of Rego-Monteiro and Curado
(`arXiv:2602.11312v1`):

- Discretized coordinates $r_i = v \Psi_i^q$, discretized Lagrangian $L_{\mathrm{disc}}$,
  conjugate momentum $p_j = \frac{\partial L_{\mathrm{disc}}}{\partial \dot{r}_j}$, Legendre
  transform $H_{\mathrm{disc}} = \sum_j p_j \dot{r}_j - L_{\mathrm{disc}} = \sum_j v V_j$, and
  the $q = 1$ continuum energy density (`\label{sechamiltonian}`, eqs. 27–31).
- Energy conservation (`\label{conservationen}`, eqs. 35–40): intermediate time-derivative
  identity, Laplacian–gradient divergence commutator,
  potential divergence identity, and energy continuity
  $\partial_t \mathcal{H} + \vec{\nabla} \cdot \vec{j}_E = 0$.
- Momentum balance (`\label{conservationmom}`, eqs. 43–47): three step identities
  (`\label{tderivativedensitymom1}`–`\label{tderivativedensitymom3}`), repaired balance law
  $\partial_t \mathcal{P}_j + \vec{\nabla} \cdot \vec{j}_{\mathrm{mom}, j} -
  \frac{1 - q}{q} \partial_{x_j} K = 0$, and exact momentum conservation at $q = 1$.

## Main declarations

- `Papers.arxiv_2602_11312.discreteCoord`, `discreteLagrangian`, `discreteConjMomentum`,
  `discreteHamiltonian`, `discreteLagrangian_hasDerivAt_vel`,
  `discreteHamiltonian_eq_sum_potential`, `qEnergyDensity_one`.
- `Papers.arxiv_2602_11312.timeDeriv_qEnergyDensity_intermediate`,
  `laplacian_grad_commutator_eq_div`, `potential_grad_terms_eq_div`,
  `qEnergy_continuity_equation`.
- `Papers.arxiv_2602_11312.timeDeriv_qMomentumDensity_step1`,
  `timeDeriv_qMomentumDensity_step2`, `timeDeriv_qMomentumDensity_step3`,
  `qMomentum_balance_equation`, `qMomentum_conservation_one`.

## Source correspondence

- `RegoMonteiro_Curado-PLA.tex` (`arXiv:2602.11312v1`), Section 4.
-/

public section

namespace Papers.arxiv_2602_11312

open Complex Filter Topology

/-! ### Discretized Legendre Transformation (Section 4) -/

/-- Generalized coordinate $r_i = v \Psi_i^q$ associated to the discretized field value $\Psi_i$
in a spatial cell of volume $v$ (`\label{qcorrespondence}`, eq. 27). -/
noncomputable def discreteCoord (v q : ℝ) (ψ : ℂ) : ℂ := (v : ℂ) * ψ ^ (q : ℂ)

/-- Definitional unfolding of `discreteCoord`. -/
theorem discreteCoord_def (v q : ℝ) (ψ : ℂ) :
    discreteCoord v q ψ = (v : ℂ) * ψ ^ (q : ℂ) := by unfold discreteCoord; rfl

/-- Discretized time-derivative Lagrangian
$L_{\mathrm{disc}} = \frac{i\hbar}{q} \sum_{j=1}^N \Psi_j^{*q} \dot{r}_j -
\sum_{j=1}^N v V_j$ over $N$ spatial cells of volume $v$ (`\label{discretization}`, eq. 28). -/
noncomputable def discreteLagrangian {N : ℕ} (hbar q v : ℝ) (ψ : Fin N → ℂ)
    (rdot : Fin N → ℂ) (Vcell : Fin N → ℂ) : ℂ :=
  (Complex.I * (hbar : ℂ) / (q : ℂ)) * ∑ j : Fin N, (star (ψ j) ^ (q : ℂ)) * rdot j -
    ∑ j : Fin N, (v : ℂ) * Vcell j

/-- Definitional unfolding of `discreteLagrangian`. -/
theorem discreteLagrangian_def {N : ℕ} (hbar q v : ℝ) (ψ : Fin N → ℂ)
    (rdot : Fin N → ℂ) (Vcell : Fin N → ℂ) :
    discreteLagrangian hbar q v ψ rdot Vcell =
      (Complex.I * (hbar : ℂ) / (q : ℂ)) * ∑ j : Fin N, (star (ψ j) ^ (q : ℂ)) * rdot j -
        ∑ j : Fin N, (v : ℂ) * Vcell j := by unfold discreteLagrangian; rfl

/-- Canonically conjugate momentum
$p_j = \frac{\partial L}{\partial \dot{r}_j} = \frac{i\hbar}{q} \Psi_j^{*q}$ associated to the
generalized coordinate $r_j$ (`\label{conjmomentum}`, eq. 29). -/
noncomputable def discreteConjMomentum (hbar q : ℝ) (ψ : ℂ) : ℂ :=
  (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star ψ ^ (q : ℂ))

/-- Definitional unfolding of `discreteConjMomentum`. -/
theorem discreteConjMomentum_def (hbar q : ℝ) (ψ : ℂ) :
    discreteConjMomentum hbar q ψ = (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star ψ ^ (q : ℂ)) := by
  unfold discreteConjMomentum; rfl

/-- Discretized Hamiltonian obtained via Legendre transformation
$H_{\mathrm{disc}} = \sum_{j=1}^N p_j \dot{r}_j - L_{\mathrm{disc}}$
(`\label{discretizedhamiltonian}`, eq. 30). -/
noncomputable def discreteHamiltonian {N : ℕ} (hbar q v : ℝ) (ψ : Fin N → ℂ)
    (rdot : Fin N → ℂ) (Vcell : Fin N → ℂ) : ℂ :=
  (∑ j : Fin N, discreteConjMomentum hbar q (ψ j) * rdot j) -
    discreteLagrangian hbar q v ψ rdot Vcell

/-- Definitional unfolding of `discreteHamiltonian`. -/
theorem discreteHamiltonian_def {N : ℕ} (hbar q v : ℝ) (ψ : Fin N → ℂ)
    (rdot : Fin N → ℂ) (Vcell : Fin N → ℂ) :
    discreteHamiltonian hbar q v ψ rdot Vcell =
      (∑ j : Fin N, discreteConjMomentum hbar q (ψ j) * rdot j) -
        discreteLagrangian hbar q v ψ rdot Vcell := by unfold discreteHamiltonian; rfl

/-- The partial derivative of the discretized Lagrangian with respect to $\dot{r}_j$ equals
the conjugate momentum $p_j = \frac{i\hbar}{q} \Psi_j^{*q}$ (`\label{conjmomentum}`, eq. 29). -/
theorem discreteLagrangian_hasDerivAt_vel {N : ℕ} (hbar q v : ℝ) (ψ : Fin N → ℂ)
    (rdot : Fin N → ℂ) (Vcell : Fin N → ℂ) (j : Fin N) :
    HasDerivAt (fun w : ℂ ↦ discreteLagrangian hbar q v ψ (Function.update rdot j w) Vcell)
      (discreteConjMomentum hbar q (ψ j)) (rdot j) := by
  let rest : ℂ := (Complex.I * (hbar : ℂ) / (q : ℂ)) *
      ∑ k ∈ Finset.univ.erase j, (star (ψ k) ^ (q : ℂ)) * rdot k -
        ∑ k : Fin N, (v : ℂ) * Vcell k
  have hfn : (fun w : ℂ ↦ discreteLagrangian hbar q v ψ (Function.update rdot j w) Vcell) =
      fun w : ℂ ↦ discreteConjMomentum hbar q (ψ j) * w + rest := by
    ext w
    rw [discreteLagrangian_def, discreteConjMomentum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self, rest]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    ring
  rw [hfn]
  simpa using ((hasDerivAt_id (rdot j)).const_mul (discreteConjMomentum hbar q (ψ j))).add_const
    rest

/-- Performing the Legendre transformation cancels the kinetic time-derivative sum, yielding
$H_{\mathrm{disc}} = \sum_{j=1}^N v V_j$ (`\label{discretizedhamiltonian}`, eq. 30). -/
theorem discreteHamiltonian_eq_sum_potential {N : ℕ} (hbar q v : ℝ) (ψ : Fin N → ℂ)
    (rdot : Fin N → ℂ) (Vcell : Fin N → ℂ) :
    discreteHamiltonian hbar q v ψ rdot Vcell = ∑ j : Fin N, (v : ℂ) * Vcell j := by
  rw [discreteHamiltonian_def, discreteLagrangian_def]
  simp only [discreteConjMomentum_def, Finset.mul_sum]; ring

/-- At $q = 1$, the continuum energy density `qEnergyDensity` coincides with the standard
Schrödinger Hamiltonian density $\frac{\hbar^2}{2m} \vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi +
V(\vec{x}) \Psi^* \Psi$ (`\label{hamiltonian}`, eq. 31). -/
theorem qEnergyDensity_one {d : ℕ} (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qEnergyDensity hbar m V Ψ x t =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) +
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) :=
  qEnergyDensity_def hbar m V Ψ x t

/-! ### Shared Calculus Helpers -/

private lemma spacePartial_of_hasFDerivAt {d : ℕ} (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f f' x) : spacePartial i f x = f' (spaceBasis d i) := by
  rw [spacePartial_def, hf.fderiv]

private lemma hasFDerivAt_prodLeft {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, t))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)

private lemma hasDerivAt_prodRight {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id t)

private lemma spacePartial_mul {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spacePartial i (fun y ↦ f y * g y) x =
      spacePartial i f x * g x + f x * spacePartial i g x := by
  rw [spacePartial_def, fderiv_fun_mul hf hg, spacePartial_def, spacePartial_def]
  simp [smul_eq_mul]; ring

private lemma spacePartial_const_mul {d : ℕ} (i : Fin d) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    spacePartial i (fun y ↦ c * f y) x = c * spacePartial i f x := by
  rw [spacePartial_def, fderiv_const_mul hf c, spacePartial_def]
  simp [smul_apply, smul_eq_mul]

private lemma spacePartial_sub {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spacePartial i (fun y ↦ f y - g y) x = spacePartial i f x - spacePartial i g x := by
  rw [spacePartial_def, fderiv_fun_sub hf hg, spacePartial_def, spacePartial_def]; simp

private lemma spacePartial_add {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spacePartial i (fun y ↦ f y + g y) x = spacePartial i f x + spacePartial i g x := by
  rw [spacePartial_def, fderiv_fun_add hf hg, spacePartial_def, spacePartial_def]; simp

private lemma spacePartial_comm {d : ℕ} (i j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    spacePartial i (fun y ↦ spacePartial j f y) x =
      spacePartial j (fun y ↦ spacePartial i f y) x := by
  have hfd := ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hf (by norm_num)) (by decide)
  have hclm : ∀ a b : Fin d, spacePartial a (fun y ↦ spacePartial b f y) x =
      fderiv ℝ (fderiv ℝ f) x (spaceBasis d a) (spaceBasis d b) := fun a b ↦ by
    have hd : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℂ (spaceBasis d b)) ∘ fderiv ℝ f)
        ((ContinuousLinearMap.apply ℝ ℂ (spaceBasis d b)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ (spaceBasis d b)).hasFDerivAt.comp x (hfd x).hasFDerivAt
    rw [show (fun y ↦ spacePartial b f y) =
        ((ContinuousLinearMap.apply ℝ ℂ (spaceBasis d b)) ∘ fderiv ℝ f) from
      funext fun y ↦ spacePartial_def b f y, spacePartial_of_hasFDerivAt a hd]; simp
  rw [hclm i j, hclm j i]
  exact (ContDiff.contDiffAt hf (x := x)).isSymmSndFDerivAt (by norm_num)
    (spaceBasis d i) (spaceBasis d j)

private lemma spacePartial_timeDeriv_comm {d : ℕ} (i : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s ↦ spacePartial i (fun y ↦ Ψ y s) x) t =
      spacePartial i (fun y ↦ timeDeriv Ψ y t) x := by
  set U := Function.uncurry Ψ
  have hU1 := ContDiff.differentiable hΨ (by decide)
  have hU2 := ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hΨ (by norm_num)) (by decide)
  let v : EuclideanSpace ℝ (Fin d) × ℝ := (spaceBasis d i, 0)
  let w : EuclideanSpace ℝ (Fin d) × ℝ := (0, 1)
  have hev1 : (fun s ↦ spacePartial i (fun y ↦ Ψ y s) x) = fun s ↦ fderiv ℝ U (x, s) v :=
    funext fun s ↦ by
      have hd : HasFDerivAt (U ∘ fun y ↦ (y, s))
          ((fderiv ℝ U (x, s)).comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0))
          x := (hU1 (x, s)).hasFDerivAt.comp x (hasFDerivAt_prodLeft x s)
      rw [show (fun y ↦ Ψ y s) = (U ∘ fun y ↦ (y, s)) from rfl, spacePartial_of_hasFDerivAt i hd]
      simp [v]
  have hev2 : (fun y ↦ timeDeriv Ψ y t) = fun y ↦ fderiv ℝ U (y, t) w := funext fun y ↦ by
    have hd : HasDerivAt (fun s ↦ Ψ y s) (fderiv ℝ U (y, t) w) t :=
      (hU1 (y, t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodRight y t)
    rw [timeDeriv_def, hd.deriv]
  have h1 : deriv (fun s ↦ fderiv ℝ U (x, s) v) t = fderiv ℝ (fderiv ℝ U) (x, t) w v := by
    simpa [Function.comp_def] using (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (x, t)
      (hU2 (x, t)).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_prodRight x t)).deriv
  have h2 : spacePartial i (fun y ↦ fderiv ℝ U (y, t) w) x =
      fderiv ℝ (fderiv ℝ U) (x, t) v w := by
    have hd : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℂ w) ∘ fderiv ℝ U ∘ fun y ↦ (y, t))
        (((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ U) (x, t))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0)) x :=
      ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp (x, t)
        (hU2 (x, t)).hasFDerivAt).comp x (hasFDerivAt_prodLeft x t)
    rw [show (fun y ↦ fderiv ℝ U (y, t) w) =
        ((ContinuousLinearMap.apply ℝ ℂ w) ∘ fderiv ℝ U ∘ fun y ↦ (y, t)) from rfl,
      spacePartial_of_hasFDerivAt i hd]; simp [v]
  rw [hev1, hev2, h1, h2]
  exact (ContDiff.contDiffAt hΨ (x := (x, t))).isSymmSndFDerivAt (by norm_num) w v

private lemma contDiff_spaceSlice {d : ℕ} {n : WithTop ℕ∞}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} (hΨ : ContDiff ℝ n (Function.uncurry Ψ)) (t : ℝ) :
    ContDiff ℝ n (fun y ↦ Ψ y t) := hΨ.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_spacePartial {d : ℕ} (k : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (fun z ↦ spacePartial k f z) := by
  rw [show (fun z ↦ spacePartial k f z) = fun z ↦ fderiv ℝ f z (spaceBasis d k) from
    funext fun z ↦ spacePartial_def k f z]
  exact (ContinuousLinearMap.apply ℝ ℂ (spaceBasis d k)).contDiff.comp
    (ContDiff.fderiv_right (m := 2) hf (by norm_num))

private lemma contDiff_spaceLaplacian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 (fun y ↦ spaceLaplacian f y) := by
  have heq : (fun y ↦ spaceLaplacian f y) =
      fun y ↦ ∑ i : Fin d, fderiv ℝ (fun z ↦ spacePartial i f z) y (spaceBasis d i) :=
    funext fun y ↦ by
      rw [spaceLaplacian_eq_sum_spacePartial
        (ContDiff.differentiable (ContDiff.fderiv_right (m := 2) hf (by norm_num)) (by decide) y)]
      simp only [spacePartial_def]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (ContinuousLinearMap.apply ℝ ℂ (spaceBasis d i)).contDiff.comp
    (ContDiff.fderiv_right (m := 1) (contDiff_spacePartial i hf) (by norm_num))

private lemma star_spaceLaplacian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    star (spaceLaplacian f x) = spaceLaplacian (fun y ↦ star (f y)) x := by
  have hf_c : ContDiff ℝ 2 (fun y ↦ star (f y)) := Complex.conjCLE.contDiff.comp hf
  rw [spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hf (by norm_num)) (by decide) x),
    spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hf_c (by norm_num)) (by decide) x)]
  simp only [star_sum, spacePartial_conj]

private lemma differentiableAt_spacePartial {d : ℕ} (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ spacePartial i f y) x := by
  rw [show (fun y ↦ spacePartial i f y) = fun y ↦ fderiv ℝ f y (spaceBasis d i) from
    funext fun y ↦ spacePartial_def _ _ _]
  exact (ContinuousLinearMap.apply ℝ ℂ (spaceBasis d i)).differentiableAt.comp x
    (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hf (by norm_num)) (by decide) x)

private lemma differentiableAt_qModulusFactor_of_c2 {d : ℕ} (q : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {t : ℝ} (hΨ : ContDiff ℝ 2 (fun y ↦ Ψ y t))
    {x : EuclideanSpace ℝ (Fin d)} (hΨne : Ψ x t ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ (qModulusFactor q Ψ y t : ℂ)) x := by
  have hd := ContDiff.differentiable hΨ (by decide) x
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖Ψ y t‖ ^ 2) x := by
    rw [show (fun y ↦ ‖Ψ y t‖ ^ 2) = fun y ↦ (Ψ y t).re ^ 2 + (Ψ y t).im ^ 2 from
      funext fun y ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact ((Complex.reCLM.differentiableAt.comp x hd).pow 2).add
      ((Complex.imCLM.differentiableAt.comp x hd).pow 2)
  have hpos : 0 < ‖Ψ x t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΨne)
  have hrpow : DifferentiableAt ℝ ((fun r : ℝ ↦ r ^ (1 - q)) ∘ fun y ↦ ‖Ψ y t‖ ^ 2) x :=
    (Real.differentiableAt_rpow_const_of_ne (1 - q) hpos.ne').comp x hnorm_diff
  rw [show (fun y ↦ (qModulusFactor q Ψ y t : ℂ)) =
      Complex.ofRealCLM ∘ ((fun r : ℝ ↦ r ^ (1 - q)) ∘ fun y ↦ ‖Ψ y t‖ ^ 2) from
    funext fun y ↦ congrArg Complex.ofReal (qModulusFactor_def q Ψ y t)]
  exact Complex.ofRealCLM.differentiableAt.comp x hrpow

private lemma differentiableAt_timeDeriv_space {d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ timeDeriv Ψ y t) x := by
  have h1 : ContDiff ℝ 2 (fun y ↦ fderiv ℝ (Function.uncurry Ψ) (y, t) (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).contDiff.comp
      ((ContDiff.fderiv_right (m := 2) hΨ (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
  rw [show (fun y ↦ timeDeriv Ψ y t) = fun y ↦ fderiv ℝ (Function.uncurry Ψ) (y, t) (0, 1) from
    funext fun y ↦ by
      have hd : HasDerivAt (fun s ↦ Ψ y s) (fderiv ℝ (Function.uncurry Ψ) (y, t) (0, 1)) t :=
        (ContDiff.differentiable hΨ (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_prodRight y t)
      rw [timeDeriv_def, hd.deriv]]
  exact ContDiff.differentiable h1 (by decide) x

private lemma differentiableAt_spacePartial_time {d : ℕ} (i : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ spacePartial i (fun y ↦ Ψ y s) x) t := by
  have h1 : ContDiff ℝ 2 (fun s ↦ fderiv ℝ (Function.uncurry Ψ) (x, s) (spaceBasis d i, 0)) :=
    (ContinuousLinearMap.apply ℝ ℂ (spaceBasis d i, (0 : ℝ))).contDiff.comp
      ((ContDiff.fderiv_right (m := 2) hΨ (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
  rw [show (fun s ↦ spacePartial i (fun y ↦ Ψ y s) x) =
      fun s ↦ fderiv ℝ (Function.uncurry Ψ) (x, s) (spaceBasis d i, 0) from funext fun s ↦ by
    have hd : HasFDerivAt ((Function.uncurry Ψ) ∘ fun y ↦ (y, s))
        ((fderiv ℝ (Function.uncurry Ψ) (x, s)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0)) x :=
      (ContDiff.differentiable hΨ (by decide) (x, s)).hasFDerivAt.comp x
        (hasFDerivAt_prodLeft x s)
    rw [show (fun y ↦ Ψ y s) = ((Function.uncurry Ψ) ∘ fun y ↦ (y, s)) from rfl,
      spacePartial_of_hasFDerivAt i hd]; simp]
  exact ContDiff.differentiable h1 (by decide) t

/-! ### Conservation of Energy (Section 4.1, eqs. 35–40) -/

/-- Intermediate time-derivative identity for the energy density (`\label{intermediate1}`, eq. 35):
for every $C^3$ solution $\Psi$ of `IsQSchrodingerProperSolution hbar m q V Ψ` non-vanishing at
$(x, t)$ with $V$ differentiable at $x$, $i q \hbar \partial_t \mathcal{H}$ decomposes into the
three gradient-Laplacian and potential brackets of eq. (35). -/
theorem timeDeriv_qEnergyDensity_intermediate {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hV : DifferentiableAt ℝ V x)
    (hΨne : Ψ x t ≠ 0) (hsol : IsQSchrodingerProperSolution hbar m q V Ψ) :
    Complex.I * (q : ℂ) * (hbar : ℂ) * deriv (fun s ↦ qEnergyDensity hbar m V Ψ x s) t =
      (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) ^ 2) *
          (vecDot
              (spaceGrad
                (fun y ↦ (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) y) x)
              (spaceGrad (fun y ↦ Ψ y t) x) -
            vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x)
              (spaceGrad
                (fun y ↦ (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ Ψ z t) y) x)) +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (-vecDot
              (spaceGrad (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t)) x)
              (spaceGrad (fun y ↦ Ψ y t) x) +
            vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x)
              (spaceGrad (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t) x)) +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
          (spaceLaplacian (fun y ↦ star (Ψ y t)) x * Ψ x t -
            star (Ψ x t) * spaceLaplacian (fun y ↦ Ψ y t) x) := by
  have hs := contDiff_spaceSlice hΨ t
  have hΨ_c2 : ContDiff ℝ 2 (Function.uncurry Ψ) := hΨ.of_le (by norm_num)
  have hs_c2 : ContDiff ℝ 2 (fun y ↦ Ψ y t) := hs.of_le (by norm_num)
  have hs_conj_c3 : ContDiff ℝ 3 (fun y ↦ star (Ψ y t)) := Complex.conjCLE.contDiff.comp hs
  have htime_diff : DifferentiableAt ℝ (fun s ↦ Ψ x s) t :=
    ContDiff.differentiable (hΨ.comp (contDiff_const.prodMk contDiff_id)) (by decide) t
  have hpart_diff := fun i ↦ differentiableAt_spacePartial_time i hΨ x t
  have hd_sum : HasDerivAt
      (fun s ↦ ∑ i : Fin d, star (spacePartial i (fun y ↦ Ψ y s) x) *
        spacePartial i (fun y ↦ Ψ y s) x)
      (∑ i : Fin d, (star (deriv (fun s ↦ spacePartial i (fun y ↦ Ψ y s) x) t) *
          spacePartial i (fun y ↦ Ψ y t) x +
        star (spacePartial i (fun y ↦ Ψ y t) x) *
          deriv (fun s ↦ spacePartial i (fun y ↦ Ψ y s) x) t)) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hpart_diff i).hasDerivAt).fun_mul
        (hpart_diff i).hasDerivAt
  have hd_pot : HasDerivAt (fun s ↦ star (Ψ x s) * Ψ x s)
      (star (timeDeriv Ψ x t) * Ψ x t + star (Ψ x t) * timeDeriv Ψ x t) t := by
    rw [timeDeriv_def]
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t htime_diff.hasDerivAt).fun_mul
      htime_diff.hasDerivAt
  rw [show (fun s ↦ qEnergyDensity hbar m V Ψ x s) = fun s ↦
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ∑ i : Fin d, star (spacePartial i (fun y ↦ Ψ y s) x) *
        spacePartial i (fun y ↦ Ψ y s) x + (V x : ℂ) * (star (Ψ x s) * Ψ x s) from funext fun s ↦ by
      rw [qEnergyDensity_def, vecDot_def]; simp only [spaceGrad_apply, spacePartial_conj],
    ((hd_sum.const_mul ((hbar ^ 2 / (2 * m) : ℝ) : ℂ)).fun_add (hd_pot.const_mul (V x : ℂ))).deriv]
  rw [isQSchrodingerProperSolution_def] at hsol
  have hpde_fn : ∀ y, Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ y t =
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
        spaceLaplacian (fun z ↦ Ψ z t) y +
      (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t := fun y ↦ by linear_combination hsol y t
  have hpde_star : ∀ y, Complex.I * (q : ℂ) * (hbar : ℂ) * star (timeDeriv Ψ y t) =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
        spaceLaplacian (fun z ↦ star (Ψ z t)) y -
      (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t) := fun y ↦ by
    have hconj := congrArg star (hpde_fn y)
    simp only [star_mul, star_add, star_neg, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal] at hconj
    simp only [← Complex.star_def, star_spaceLaplacian hs_c2 y] at hconj
    linear_combination -hconj
  have htdiff := differentiableAt_timeDeriv_space hΨ x t
  have hf_diff := differentiableAt_qModulusFactor_of_c2 q hs_c2 hΨne
  have hlap_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs) (by decide) x
  have hlap_conj_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ star (Ψ z t)) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs_conj_c3) (by decide) x
  have hΨx_diff := ContDiff.differentiable hs (by decide) x
  have hΨx_conj_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    Complex.conjCLE.differentiableAt.comp x hΨx_diff
  have hVc_diff : DifferentiableAt ℝ (fun y ↦ (V y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hV
  have hpart_td : ∀ i : Fin d,
      Complex.I * (q : ℂ) * (hbar : ℂ) * spacePartial i (fun y ↦ timeDeriv Ψ y t) x =
        -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ Ψ z t) y) x +
          spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t) x := fun i ↦ by
    have hfun : (fun y ↦ Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ y t) = fun y ↦
        -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ((qModulusFactor q Ψ y t : ℂ) *
          spaceLaplacian (fun z ↦ Ψ z t) y) +
          (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t := funext fun y ↦ by rw [hpde_fn y]; ring
    rw [← spacePartial_const_mul i (Complex.I * (q : ℂ) * (hbar : ℂ)) htdiff, hfun,
      spacePartial_add i ((hf_diff.fun_mul hlap_diff).const_mul _)
        ((hVc_diff.fun_mul hf_diff).fun_mul hΨx_diff),
      spacePartial_const_mul i (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ)) (hf_diff.fun_mul hlap_diff)]
  have hpart_td_star : ∀ i : Fin d,
      Complex.I * (q : ℂ) * (hbar : ℂ) * spacePartial i (fun y ↦ star (timeDeriv Ψ y t)) x =
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ star (Ψ z t)) y) x -
          spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t)) x :=
      fun i ↦ by
    have hfun : (fun y ↦ Complex.I * (q : ℂ) * (hbar : ℂ) * star (timeDeriv Ψ y t)) = fun y ↦
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ((qModulusFactor q Ψ y t : ℂ) *
          spaceLaplacian (fun z ↦ star (Ψ z t)) y) -
          (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t) := funext fun y ↦ by
      rw [hpde_star y]; ring
    have htd_conj : DifferentiableAt ℝ (fun y ↦ star (timeDeriv Ψ y t)) x :=
      Complex.conjCLE.differentiableAt.comp x htdiff
    rw [← spacePartial_const_mul i (Complex.I * (q : ℂ) * (hbar : ℂ)) htd_conj, hfun,
      spacePartial_sub i ((hf_diff.fun_mul hlap_conj_diff).const_mul _)
        ((hVc_diff.fun_mul hf_diff).fun_mul hΨx_conj_diff),
      spacePartial_const_mul i ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) (hf_diff.fun_mul hlap_conj_diff)]
  simp only [fun i ↦ spacePartial_timeDeriv_comm i hΨ_c2 x t, ← spacePartial_conj]
  rw [vecDot_def, vecDot_def, vecDot_def, vecDot_def]; simp only [spaceGrad_apply]
  have hmatch : Complex.I * (q : ℂ) * (hbar : ℂ) *
      (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ∑ i : Fin d,
          (spacePartial i (fun y ↦ star (timeDeriv Ψ y t)) x * spacePartial i (fun y ↦ Ψ y t) x +
            spacePartial i (fun y ↦ star (Ψ y t)) x * spacePartial i (fun y ↦ timeDeriv Ψ y t) x) +
        (V x : ℂ) * (star (timeDeriv Ψ x t) * Ψ x t + star (Ψ x t) * timeDeriv Ψ x t)) =
      ∑ i : Fin d, (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (Complex.I * (q : ℂ) * (hbar : ℂ) *
          spacePartial i (fun y ↦ star (timeDeriv Ψ y t)) x) * spacePartial i (fun y ↦ Ψ y t) x +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spacePartial i (fun y ↦ star (Ψ y t)) x *
          (Complex.I * (q : ℂ) * (hbar : ℂ) * spacePartial i (fun y ↦ timeDeriv Ψ y t) x)) +
      (V x : ℂ) * ((Complex.I * (q : ℂ) * (hbar : ℂ) * star (timeDeriv Ψ x t)) * Ψ x t +
        star (Ψ x t) * (Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ x t)) := by
    simp only [Finset.mul_sum]; rw [mul_add]; congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  rw [hmatch]
  simp only [hpart_td, hpart_td_star, hpde_fn x, hpde_star x]
  have hsplit :
      ∑ i : Fin d, (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
            spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
              spaceLaplacian (fun z ↦ star (Ψ z t)) y) x -
            spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t)) x) *
          spacePartial i (fun y ↦ Ψ y t) x +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spacePartial i (fun y ↦ star (Ψ y t)) x *
          (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
              spaceLaplacian (fun z ↦ Ψ z t) y) x +
            spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t) x)) =
      ∑ i : Fin d, ((((hbar ^ 2 / (2 * m) : ℝ) : ℂ) ^ 2 *
          (spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ star (Ψ z t)) y) x * spacePartial i (fun y ↦ Ψ y t) x) -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) ^ 2 *
          (spacePartial i (fun y ↦ star (Ψ y t)) x * spacePartial i (fun y ↦
            (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ Ψ z t) y) x)) +
        (-(((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t)) x *
            spacePartial i (fun y ↦ Ψ y t) x)) +
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (spacePartial i (fun y ↦ star (Ψ y t)) x * spacePartial i (fun y ↦ (V y : ℂ) *
            (qModulusFactor q Ψ y t : ℂ) * Ψ y t) x))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-- Laplacian–gradient divergence commutator (`\label{intermediate2}`, eq. 38):
$\vec{\nabla}(f \nabla^2 \Psi^*) \cdot \vec{\nabla} \Psi -
\vec{\nabla} \Psi^* \cdot \vec{\nabla}(f \nabla^2 \Psi) =
\vec{\nabla} \cdot [f (\nabla^2 \Psi^*) \vec{\nabla} \Psi -
(\vec{\nabla} \Psi^*) f \nabla^2 \Psi]$. -/
theorem laplacian_grad_commutator_eq_div {d : ℕ} (q : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hΨ : ContDiff ℝ 3 (fun y ↦ Ψ y t)) (hΨne : Ψ x t ≠ 0) :
    vecDot
        (spaceGrad
          (fun y ↦ (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) y) x)
        (spaceGrad (fun y ↦ Ψ y t) x) -
      vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x)
        (spaceGrad
          (fun y ↦ (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ Ψ z t) y) x) =
      spaceDiv (fun y i ↦
        (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) y *
            spacePartial i (fun z ↦ Ψ z t) y -
          spacePartial i (fun z ↦ star (Ψ z t)) y * (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ Ψ z t) y) x := by
  have hΨ_c2 : ContDiff ℝ 2 (fun y ↦ Ψ y t) := hΨ.of_le (by norm_num)
  have hΨ_conj_c3 : ContDiff ℝ 3 (fun y ↦ star (Ψ y t)) := Complex.conjCLE.contDiff.comp hΨ
  have hΨ_conj_c2 : ContDiff ℝ 2 (fun y ↦ star (Ψ y t)) := hΨ_conj_c3.of_le (by norm_num)
  have hf_diff := differentiableAt_qModulusFactor_of_c2 q hΨ_c2 hΨne
  have hlap_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hΨ) (by decide) x
  have hlap_conj_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ star (Ψ z t)) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hΨ_conj_c3) (by decide) x
  rw [vecDot_def, vecDot_def, spaceDiv_def]; simp only [spaceGrad_apply]
  have hterm : ∀ i : Fin d,
      spacePartial i (fun y ↦
        (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) y *
            spacePartial i (fun z ↦ Ψ z t) y -
          spacePartial i (fun z ↦ star (Ψ z t)) y * (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ Ψ z t) y) x =
      spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
          spaceLaplacian (fun z ↦ star (Ψ z t)) y) x * spacePartial i (fun z ↦ Ψ z t) x -
        spacePartial i (fun y ↦ star (Ψ y t)) x *
          spacePartial i (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ Ψ z t) y) x +
        ((qModulusFactor q Ψ x t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) x *
            spacePartial i (fun y ↦ spacePartial i (fun z ↦ Ψ z t) y) x -
          spacePartial i (fun y ↦ spacePartial i (fun z ↦ star (Ψ z t)) y) x *
            (qModulusFactor q Ψ x t : ℂ) * spaceLaplacian (fun z ↦ Ψ z t) x) := fun i ↦ by
    have hp := differentiableAt_spacePartial i hΨ_c2 x
    have hpc := differentiableAt_spacePartial i hΨ_conj_c2 x
    rw [spacePartial_sub i ((hf_diff.fun_mul hlap_conj_diff).fun_mul hp)
        ((hpc.fun_mul hf_diff).fun_mul hlap_diff),
      spacePartial_mul i (hf_diff.fun_mul hlap_conj_diff) hp,
      spacePartial_mul i (hpc.fun_mul hf_diff) hlap_diff,
      spacePartial_mul i hpc hf_diff,
      spacePartial_mul i hf_diff hlap_diff]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [← spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hΨ_c2 (by norm_num)) (by decide) x),
    ← spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hΨ_conj_c2 (by norm_num))
        (by decide) x)]
  ring

/-- Potential gradient–Laplacian divergence identity (`\label{positive}`, eq. 39): combines the
potential gradient terms and Laplacian commutator in eq. (35) into the single divergence
$-\vec{\nabla} \cdot (V f [\Psi^* \vec{\nabla}\Psi - (\vec{\nabla}\Psi^*)\Psi])$. -/
theorem potential_grad_terms_eq_div {d : ℕ} (q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hΨ : ContDiff ℝ 2 (fun y ↦ Ψ y t)) (hV : DifferentiableAt ℝ V x) (hΨne : Ψ x t ≠ 0) :
    -vecDot (spaceGrad (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t)) x)
          (spaceGrad (fun y ↦ Ψ y t) x) +
        vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x)
          (spaceGrad (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t) x) +
        (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
          (spaceLaplacian (fun y ↦ star (Ψ y t)) x * Ψ x t -
            star (Ψ x t) * spaceLaplacian (fun y ↦ Ψ y t) x) =
      -spaceDiv (fun y i ↦
        (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
          (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
            spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) x := by
  have hΨ_conj : ContDiff ℝ 2 (fun y ↦ star (Ψ y t)) := Complex.conjCLE.contDiff.comp hΨ
  have hΨx_diff := ContDiff.differentiable hΨ (by decide) x
  have hΨx_conj_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    Complex.conjCLE.differentiableAt.comp x hΨx_diff
  have hVf_diff : DifferentiableAt ℝ (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ)) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hV).fun_mul
      (differentiableAt_qModulusFactor_of_c2 q hΨ hΨne)
  rw [vecDot_def, vecDot_def, spaceDiv_def]; simp only [spaceGrad_apply]
  have hterm : ∀ i : Fin d,
      spacePartial i (fun y ↦
        (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
          (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
            spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) x =
      spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * star (Ψ y t)) x *
          spacePartial i (fun y ↦ Ψ y t) x -
        spacePartial i (fun y ↦ star (Ψ y t)) x *
          spacePartial i (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) * Ψ y t) x +
        (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
          (star (Ψ x t) * spacePartial i (fun y ↦ spacePartial i (fun z ↦ Ψ z t) y) x -
            spacePartial i (fun y ↦ spacePartial i (fun z ↦ star (Ψ z t)) y) x *
              Ψ x t) := fun i ↦ by
    have hp := differentiableAt_spacePartial i hΨ x
    have hpc := differentiableAt_spacePartial i hΨ_conj x
    rw [spacePartial_mul i hVf_diff ((hΨx_conj_diff.fun_mul hp).fun_sub (hpc.fun_mul hΨx_diff)),
      spacePartial_sub i (hΨx_conj_diff.fun_mul hp) (hpc.fun_mul hΨx_diff),
      spacePartial_mul i hΨx_conj_diff hp, spacePartial_mul i hpc hΨx_diff,
      spacePartial_mul i hVf_diff hΨx_conj_diff, spacePartial_mul i hVf_diff hΨx_diff]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [← spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hΨ (by norm_num)) (by decide) x),
    ← spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hΨ_conj (by norm_num))
        (by decide) x)]
  ring

/-- Conservation of energy (`\label{current2}`, eq. 40): every $C^3$ non-vanishing solution $\Psi$
of `IsQSchrodingerProperSolution hbar m q V Ψ` with $q \ne 0$, $\hbar \ne 0$, $m \ne 0$, and
differentiable potential $V$ satisfies the energy continuity equation
$\partial_t \mathcal{H} + \vec{\nabla} \cdot \vec{j}_E = 0$. -/
theorem qEnergy_continuity_equation {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hq : q ≠ 0) (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hV : DifferentiableAt ℝ V x)
    (hΨne : Ψ x t ≠ 0) (hsol : IsQSchrodingerProperSolution hbar m q V Ψ) :
    deriv (fun s ↦ qEnergyDensity hbar m V Ψ x s) t +
      spaceDiv (fun y ↦ qEnergyCurrent hbar m q V Ψ y t) x = 0 := by
  have hs := contDiff_spaceSlice hΨ t
  have hs_c2 : ContDiff ℝ 2 (fun y ↦ Ψ y t) := hs.of_le (by norm_num)
  have hs_conj_c3 : ContDiff ℝ 3 (fun y ↦ star (Ψ y t)) := Complex.conjCLE.contDiff.comp hs
  have h1 := timeDeriv_qEnergyDensity_intermediate hbar m q V Ψ x t hΨ hV hΨne hsol
  rw [laplacian_grad_commutator_eq_div q Ψ x t hs hΨne] at h1
  have hp := potential_grad_terms_eq_div q V Ψ x t hs_c2 hV hΨne
  have h1' : Complex.I * (q : ℂ) * (hbar : ℂ) * deriv (fun s ↦ qEnergyDensity hbar m V Ψ x s) t =
      (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) ^ 2) *
          spaceDiv (fun y i ↦ (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ star (Ψ z t)) y * spacePartial i (fun z ↦ Ψ z t) y -
            spacePartial i (fun z ↦ star (Ψ z t)) y * (qModulusFactor q Ψ y t : ℂ) *
            spaceLaplacian (fun z ↦ Ψ z t) y) x -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          spaceDiv (fun y i ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
            (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
              spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) x := by
    linear_combination h1 + ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * hp
  have hf_diff := differentiableAt_qModulusFactor_of_c2 q hs_c2 hΨne
  have hlap_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs) (by decide) x
  have hlap_conj_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ star (Ψ z t)) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs_conj_c3) (by decide) x
  have hΨx_diff := ContDiff.differentiable hs (by decide) x
  have hΨx_conj_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    Complex.conjCLE.differentiableAt.comp x hΨx_diff
  have hVc_diff : DifferentiableAt ℝ (fun y ↦ (V y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hV
  have hcurr_expand :
      spaceDiv (fun y ↦ qEnergyCurrent hbar m q V Ψ y t) x =
        -(((hbar ^ 3 : ℝ) : ℂ) / (4 * Complex.I * (q : ℂ) * ((m ^ 2 : ℝ) : ℂ))) *
            spaceDiv (fun y i ↦
              (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) y *
                  spacePartial i (fun z ↦ Ψ z t) y -
                spacePartial i (fun z ↦ star (Ψ z t)) y * (qModulusFactor q Ψ y t : ℂ) *
                  spaceLaplacian (fun z ↦ Ψ z t) y) x +
          ((hbar : ℂ) / (2 * Complex.I * (q : ℂ) * (m : ℂ))) *
            spaceDiv (fun y i ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
              (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
                spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) x := by
    rw [spaceDiv_def, spaceDiv_def, spaceDiv_def]
    simp only [qEnergyCurrent_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp := differentiableAt_spacePartial i hs_c2 x
    have hpc := differentiableAt_spacePartial i (hs_conj_c3.of_le (by norm_num)) x
    have hA : DifferentiableAt ℝ (fun y ↦ (qModulusFactor q Ψ y t : ℂ) *
        spaceLaplacian (fun z ↦ star (Ψ z t)) y * spacePartial i (fun z ↦ Ψ z t) y -
        spacePartial i (fun z ↦ star (Ψ z t)) y * (qModulusFactor q Ψ y t : ℂ) *
          spaceLaplacian (fun z ↦ Ψ z t) y) x :=
      ((hf_diff.fun_mul hlap_conj_diff).fun_mul hp).fun_sub
        ((hpc.fun_mul hf_diff).fun_mul hlap_diff)
    have hB : DifferentiableAt ℝ (fun y ↦ (V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
        (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
          spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) x :=
      (hVc_diff.fun_mul hf_diff).fun_mul ((hΨx_conj_diff.fun_mul hp).fun_sub (hpc.fun_mul hΨx_diff))
    let cA : ℂ := -(((hbar ^ 3 : ℝ) : ℂ) / (4 * Complex.I * (q : ℂ) * ((m ^ 2 : ℝ) : ℂ)))
    let cB : ℂ := (hbar : ℂ) / (2 * Complex.I * (q : ℂ) * (m : ℂ))
    have heq_fn : (fun y ↦
        ((hbar ^ 3 : ℝ) : ℂ) / (4 * Complex.I * (q : ℂ) * ((m ^ 2 : ℝ) : ℂ)) *
          (qModulusFactor q Ψ y t : ℂ) *
          (spacePartial i (fun z ↦ star (Ψ z t)) y * spaceLaplacian (fun z ↦ Ψ z t) y -
            spaceLaplacian (fun z ↦ star (Ψ z t)) y * spacePartial i (fun z ↦ Ψ z t) y) +
        (hbar : ℂ) / (2 * Complex.I * (q : ℂ) * (m : ℂ)) * (V y : ℂ) *
          (qModulusFactor q Ψ y t : ℂ) *
          (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
            spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) =
        fun y ↦ cA * ((qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ star (Ψ z t)) y *
              spacePartial i (fun z ↦ Ψ z t) y - spacePartial i (fun z ↦ star (Ψ z t)) y *
              (qModulusFactor q Ψ y t : ℂ) * spaceLaplacian (fun z ↦ Ψ z t) y) +
          cB * ((V y : ℂ) * (qModulusFactor q Ψ y t : ℂ) *
            (star (Ψ y t) * spacePartial i (fun z ↦ Ψ z t) y -
              spacePartial i (fun z ↦ star (Ψ z t)) y * Ψ y t)) :=
      funext fun y ↦ by dsimp [cA, cB]; ring
    rw [heq_fn, spacePartial_add i (hA.const_mul cA) (hB.const_mul cB),
      spacePartial_const_mul i cA hA, spacePartial_const_mul i cB hB]
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have h2C : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hqC) hhC)
  rw [mul_zero, mul_add, h1', hcurr_expand]
  push_cast
  field_simp [hqC, hhC, hmC, h2C, Complex.I_ne_zero]
  ring

/-! ### Conservation and Balance of Momentum (Section 4.2, eqs. 43–47) -/

private lemma star_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    star z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_ne_zero]; exact hz

private lemma cpow_spacePartial {d : ℕ} (j : Fin d) (a : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ∈ Complex.slitPlane) :
    spacePartial j (fun y ↦ (f y) ^ (a : ℂ)) x =
      (a : ℂ) * ((f x) ^ ((a : ℂ) - 1)) * spacePartial j f x := by
  have hd : HasFDerivAt ((fun w : ℂ ↦ w ^ (a : ℂ)) ∘ f)
      (((a : ℂ) * ((f x) ^ ((a : ℂ) - 1)) * 1) • fderiv ℝ f x) x :=
    (HasDerivAt.cpow_const (hasDerivAt_id (f x)) hfx).comp_hasFDerivAt x hf.hasFDerivAt
  rw [show (fun y ↦ (f y) ^ (a : ℂ)) = ((fun w : ℂ ↦ w ^ (a : ℂ)) ∘ f) from rfl,
    spacePartial_of_hasFDerivAt j hd, spacePartial_def]
  simp [smul_apply, smul_eq_mul]

private lemma differentiableAt_cpow_ofReal {d : ℕ} (a : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hfx : f x ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (fun y ↦ (f y) ^ (a : ℂ)) x :=
  ((HasDerivAt.cpow_const (hasDerivAt_id (f x)) hfx).differentiableAt.restrictScalars ℝ).comp x hf

/-- First momentum-balance step (`\label{tderivativedensitymom1}`, eq. 43): for a free $C^3$
solution $\Psi$ of `IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ` with $q \ne 0$, $\hbar \ne 0$,
and $\Psi(x, t) \in \mathrm{slitPlane}$,
$\partial_t \mathcal{P}_j = \frac{\hbar^2}{2 q m} [(\nabla^2 \Psi^*) \Psi^{1-q}
\partial_{x_j}(\Psi^q) - \Psi^{*q} \partial_{x_j}(\Psi^{*(1-q)} \nabla^2 \Psi)]$. -/
theorem timeDeriv_qMomentumDensity_step1 {d : ℕ} (hbar m q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hq : q ≠ 0) (hhbar : hbar ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hslit : Ψ x t ∈ Complex.slitPlane)
    (hsol : IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ) :
    deriv (fun s ↦ qMomentumDensity hbar q j Ψ x s) t =
      ((hbar ^ 2 / (2 * q * m) : ℝ) : ℂ) *
        (spaceLaplacian (fun y ↦ star (Ψ y t)) x * (Ψ x t ^ ((1 - q : ℝ) : ℂ)) *
            spacePartial j (fun y ↦ (Ψ y t) ^ (q : ℂ)) x -
          (star (Ψ x t) ^ (q : ℂ)) *
            spacePartial j (fun y ↦ (star (Ψ y t) ^ ((1 - q : ℝ) : ℂ)) *
              spaceLaplacian (fun z ↦ Ψ z t) y) x) := by
  have hs := contDiff_spaceSlice hΨ t
  have hcpow_cd : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (Function.uncurry Ψ p) ^ (q : ℂ)) (x, t) := by
    have hhol : AnalyticAt ℂ (fun w : ℂ ↦ w ^ (q : ℂ)) (Ψ x t) :=
      DifferentiableOn.analyticAt
        (fun w hw ↦
          (HasDerivAt.cpow_const (hasDerivAt_id w) hw).differentiableAt.differentiableWithinAt)
        (Complex.isOpen_slitPlane.mem_nhds hslit)
    exact ((AnalyticAt.contDiffAt (n := (3 : ℕ)) hhol).restrict_scalars ℝ).comp (x, t)
      (ContDiff.contDiffAt hΨ (x := (x, t)))
  obtain ⟨u, hu_nhds, hu_cd⟩ :=
    ContDiffAt.contDiffOn (m := 3) (n := 3) hcpow_cd le_rfl (by simp)
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have h2C : (2 : ℂ) ≠ 0 := by norm_num
  rw [isQSchrodingerSolution_def] at hsol
  have hdt_eq : ∀ y s, deriv (fun r ↦ (Ψ y r) ^ (q : ℂ)) s =
      (Complex.I * (hbar : ℂ) / (2 * (m : ℂ))) * (star (Ψ y s) ^ ((1 - q : ℝ) : ℂ)) *
        spaceLaplacian (fun z ↦ Ψ z s) y := fun y s ↦ by
    have hp := hsol y s
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hp
    have hstep : Complex.I * (hbar : ℂ) * deriv (fun r ↦ (Ψ y r) ^ (q : ℂ)) s =
        -(((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (Ψ y s) ^ ((1 - q : ℝ) : ℂ)) *
          spaceLaplacian (fun z ↦ Ψ z s) y) := by linear_combination hp
    have hmul2 := congrArg (fun z : ℂ ↦ (-Complex.I / (hbar : ℂ)) * z) hstep
    have hsimp : (-Complex.I / (hbar : ℂ)) * (Complex.I * (hbar : ℂ) *
        deriv (fun r ↦ (Ψ y r) ^ (q : ℂ)) s) = deriv (fun r ↦ (Ψ y r) ^ (q : ℂ)) s := by
      have hi : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I]; ring
      calc (-Complex.I / (hbar : ℂ)) * (Complex.I * (hbar : ℂ) *
            deriv (fun r ↦ (Ψ y r) ^ (q : ℂ)) s) =
          (-Complex.I * Complex.I) * ((hbar : ℂ) / (hbar : ℂ)) *
            deriv (fun r ↦ (Ψ y r) ^ (q : ℂ)) s := by ring
        _ = _ := by rw [hi, div_self hhC]; ring
    rw [← hsimp, hmul2]; push_cast; field_simp [hhC, h2C]
  have hd_pow_t : DifferentiableAt ℝ (fun s ↦ (Ψ x s) ^ (q : ℂ)) t :=
    (hcpow_cd.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  have hd_star_pow : HasDerivAt (fun s ↦ star (Ψ x s) ^ (q : ℂ))
      (star (deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t)) t := by
    have ht_nhds : ∀ᶠ s in 𝓝 t, Ψ x s ∈ Complex.slitPlane :=
      (Complex.isOpen_slitPlane.preimage
        (ContDiff.continuous (hΨ.comp (contDiff_const.prodMk contDiff_id)))).mem_nhds hslit
    refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd_pow_t.hasDerivAt).congr_of_eventuallyEq
      ?_
    filter_upwards [ht_nhds] with s hss
    have harg : (Ψ x s).arg ≠ Real.pi := by
      rcases Complex.mem_slitPlane_iff.mp hss with hre | him
      · exact (Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)).ne
      · exact (Complex.arg_lt_pi_iff.mpr (Or.inr him)).ne
    have hc := Complex.conj_cpow (Ψ x s) (q : ℂ) harg
    simp only [Complex.conj_ofReal, Complex.star_def] at hc ⊢; exact hc
  let G : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p ↦ (Function.uncurry Ψ p) ^ (q : ℂ)
  let v : EuclideanSpace ℝ (Fin d) × ℝ := (spaceBasis d j, 0)
  let w : EuclideanSpace ℝ (Fin d) × ℝ := (0, 1)
  have hev1 : (fun s ↦ spacePartial j (fun y ↦ (Ψ y s) ^ (q : ℂ)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ G (x, s) v := by
    have h_pre : (fun s : ℝ ↦ (x, s)) ⁻¹' interior u ∈ 𝓝 t :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := t)).preimage_mem_nhds
        (interior_mem_nhds.mpr hu_nhds)
    filter_upwards [h_pre] with s hs_int
    have hd : HasFDerivAt (G ∘ fun y ↦ (y, s))
        ((fderiv ℝ G (x, s)).comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0))
        x :=
      ((hu_cd.contDiffAt (mem_interior_iff_mem_nhds.mp hs_int)).differentiableAt
        (by decide)).hasFDerivAt.comp x (hasFDerivAt_prodLeft x s)
    rw [show (fun y ↦ (Ψ y s) ^ (q : ℂ)) = (G ∘ fun y ↦ (y, s)) from rfl,
      spacePartial_of_hasFDerivAt j hd]; simp [v]
  have hd_space_part : DifferentiableAt ℝ
      (fun s ↦ spacePartial j (fun y ↦ (Ψ y s) ^ (q : ℂ)) x) t := by
    have hG2 : ContDiffAt ℝ 2 (fun s ↦ fderiv ℝ G (x, s)) t :=
      (hcpow_cd.fderiv_right (m := 2) (by norm_num)).comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact (((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp t hG2).differentiableAt
      (by decide)).congr_of_eventuallyEq hev1
  rw [show (fun s ↦ qMomentumDensity hbar q j Ψ x s) = fun s ↦
      (Complex.I * (hbar : ℂ) / (q : ℂ)) * ((star (Ψ x s) ^ (q : ℂ)) *
        spacePartial j (fun y ↦ (Ψ y s) ^ (q : ℂ)) x) from funext fun s ↦ by
      rw [qMomentumDensity_def]; ring,
    ((hd_star_pow.fun_mul hd_space_part.hasDerivAt).const_mul
      (Complex.I * (hbar : ℂ) / (q : ℂ))).deriv]
  have hcomm_cpow : deriv (fun s ↦ spacePartial j (fun y ↦ (Ψ y s) ^ (q : ℂ)) x) t =
      spacePartial j (fun y ↦ deriv (fun s ↦ (Ψ y s) ^ (q : ℂ)) t) x := by
    have hG2_at := hcpow_cd.fderiv_right (m := 2) (by norm_num)
    have hev2 : (fun y ↦ deriv (fun s ↦ (Ψ y s) ^ (q : ℂ)) t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ G (y, t) w := by
      filter_upwards
        [((continuous_id.prodMk continuous_const).continuousAt (x := x)).preimage_mem_nhds
          (interior_mem_nhds.mpr hu_nhds)] with y hyt
      exact (((hu_cd.contDiffAt (mem_interior_iff_mem_nhds.mp hyt)).differentiableAt
        (by decide)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodRight y t)).deriv
    have h1 : deriv (fun s ↦ fderiv ℝ G (x, s) v) t = fderiv ℝ (fderiv ℝ G) (x, t) w v := by
      simpa [Function.comp_def] using (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (x, t)
        (hG2_at.differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt t
          (hasDerivAt_prodRight x t)).deriv
    have h2 : fderiv ℝ (fun y ↦ fderiv ℝ G (y, t) w) x (spaceBasis d j) =
        fderiv ℝ (fderiv ℝ G) (x, t) v w := by
      have hd : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℂ w) ∘ fderiv ℝ G ∘ fun y ↦ (y, t))
          (((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ G) (x, t))).comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0)) x :=
        ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp (x, t)
          (hG2_at.differentiableAt (by decide)).hasFDerivAt).comp x (hasFDerivAt_prodLeft x t)
      rw [← spacePartial_def,
        show (fun y ↦ fderiv ℝ G (y, t) w) =
          ((ContinuousLinearMap.apply ℝ ℂ w) ∘ fderiv ℝ G ∘ fun y ↦ (y, t)) from rfl,
        spacePartial_of_hasFDerivAt j hd]; simp [v]
    rw [hev1.deriv_eq, spacePartial_def, hev2.fderiv_eq, h1, h2]
    exact hcpow_cd.isSymmSndFDerivAt (by norm_num) w v
  have hstar_dt : star (deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t) =
      -(Complex.I * (hbar : ℂ) / (2 * (m : ℂ))) * (Ψ x t ^ ((1 - q : ℝ) : ℂ)) *
        spaceLaplacian (fun y ↦ star (Ψ y t)) x := by
    rw [hdt_eq x t]
    have harg : (Ψ x t).arg ≠ Real.pi := by
      rcases Complex.mem_slitPlane_iff.mp hslit with hre | him
      · exact (Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)).ne
      · exact (Complex.arg_lt_pi_iff.mpr (Or.inr him)).ne
    have hc := Complex.conj_cpow (Ψ x t) ((1 - q : ℝ) : ℂ) harg
    simp only [star_mul, star_div₀, star_spaceLaplacian (hs.of_le (by norm_num)) x]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat] at hc ⊢
    simp only [← Complex.star_def] at hc ⊢
    rw [hc, star_star]; ring
  have hspace_dt : spacePartial j (fun y ↦ deriv (fun s ↦ (Ψ y s) ^ (q : ℂ)) t) x =
      (Complex.I * (hbar : ℂ) / (2 * (m : ℂ))) *
        spacePartial j (fun y ↦ (star (Ψ y t) ^ ((1 - q : ℝ) : ℂ)) *
          spaceLaplacian (fun z ↦ Ψ z t) y) x := by
    have hfun : (fun y ↦ deriv (fun s ↦ (Ψ y s) ^ (q : ℂ)) t) = fun y ↦
        (Complex.I * (hbar : ℂ) / (2 * (m : ℂ))) * ((star (Ψ y t) ^ ((1 - q : ℝ) : ℂ)) *
          spaceLaplacian (fun z ↦ Ψ z t) y) := funext fun y ↦ by rw [hdt_eq y t]; ring
    have hcp_diff := differentiableAt_cpow_ofReal (1 - q)
      (Complex.conjCLE.differentiableAt.comp x (ContDiff.differentiable hs (by decide) x))
      (star_mem_slitPlane hslit)
    rw [hfun]
    exact spacePartial_const_mul j (Complex.I * (hbar : ℂ) / (2 * (m : ℂ)))
      (hcp_diff.fun_mul (ContDiff.differentiable (contDiff_spaceLaplacian hs) (by decide) x))
  rw [hcomm_cpow, hstar_dt, hspace_dt]
  push_cast
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.I * (hbar : ℂ) / (q : ℂ) *
        (-(Complex.I * (hbar : ℂ) / (2 * (m : ℂ))) * Ψ x t ^ (1 - (q : ℂ)) *
            spaceLaplacian (fun y ↦ star (Ψ y t)) x * spacePartial j (fun y ↦ Ψ y t ^ (q : ℂ)) x +
          star (Ψ x t) ^ (q : ℂ) * (Complex.I * (hbar : ℂ) / (2 * (m : ℂ)) *
            spacePartial j (fun y ↦ star (Ψ y t) ^ (1 - (q : ℂ)) *
              spaceLaplacian (fun z ↦ Ψ z t) y) x)) =
      -(Complex.I * Complex.I) * ((hbar : ℂ) ^ 2 / (2 * (q : ℂ) * (m : ℂ))) *
        (spaceLaplacian (fun y ↦ star (Ψ y t)) x * Ψ x t ^ (1 - (q : ℂ)) *
            spacePartial j (fun y ↦ Ψ y t ^ (q : ℂ)) x -
          star (Ψ x t) ^ (q : ℂ) * spacePartial j (fun y ↦ star (Ψ y t) ^ (1 - (q : ℂ)) *
            spaceLaplacian (fun z ↦ Ψ z t) y) x) := by ring
    _ = _ := by rw [hi]; ring

/-- Second momentum-balance step (`\label{tderivativedensitymom2}`, eq. 44): expanding the
power derivatives $\Psi^{1-q}\partial_{x_j}(\Psi^q) = q \partial_{x_j}\Psi$ and
$\Psi^{*q}\partial_{x_j}(\Psi^{*(1-q)}\nabla^2\Psi)$ yields eq. (44). -/
theorem timeDeriv_qMomentumDensity_step2 {d : ℕ} (hbar m q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hq : q ≠ 0) (hhbar : hbar ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hslit : Ψ x t ∈ Complex.slitPlane)
    (hsol : IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ) :
    deriv (fun s ↦ qMomentumDensity hbar q j Ψ x s) t =
      ((hbar ^ 2 / (2 * q * m) : ℝ) : ℂ) *
        ((q : ℂ) * spaceLaplacian (fun y ↦ star (Ψ y t)) x *
            spacePartial j (fun y ↦ Ψ y t) x -
          star (Ψ x t) * spacePartial j (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x -
          ((1 - q : ℝ) : ℂ) * spacePartial j (fun y ↦ star (Ψ y t)) x *
            spaceLaplacian (fun y ↦ Ψ y t) x) := by
  rw [timeDeriv_qMomentumDensity_step1 hbar m q j Ψ x t hq hhbar hΨ hslit hsol]
  have hs := contDiff_spaceSlice hΨ t
  have hΨ_ne := Complex.slitPlane_ne_zero hslit
  have hstar_slit := star_mem_slitPlane hslit
  have hstar_ne := Complex.slitPlane_ne_zero hstar_slit
  have hΨx_diff := ContDiff.differentiable hs (by decide) x
  have hΨx_conj_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    Complex.conjCLE.differentiableAt.comp x hΨx_diff
  have hlap_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs) (by decide) x
  have hcp_star_diff := differentiableAt_cpow_ofReal (1 - q) hΨx_conj_diff hstar_slit
  rw [cpow_spacePartial j q hΨx_diff hslit, spacePartial_mul j hcp_star_diff hlap_diff,
    cpow_spacePartial j (1 - q) hΨx_conj_diff hstar_slit]
  have hp1 : (Ψ x t ^ ((1 - q : ℝ) : ℂ)) * (Ψ x t ^ ((q : ℂ) - 1)) = 1 := by
    rw [← Complex.cpow_add _ _ hΨ_ne, show ((1 - q : ℝ) : ℂ) + ((q : ℂ) - 1) = 0 by push_cast; ring,
      Complex.cpow_zero]
  have hp2 : (star (Ψ x t) ^ (q : ℂ)) * (star (Ψ x t) ^ (((1 - q : ℝ) : ℂ) - 1)) = 1 := by
    rw [← Complex.cpow_add _ _ hstar_ne,
      show (q : ℂ) + (((1 - q : ℝ) : ℂ) - 1) = 0 by push_cast; ring, Complex.cpow_zero]
  have hp3 : (star (Ψ x t) ^ (q : ℂ)) * (star (Ψ x t) ^ ((1 - q : ℝ) : ℂ)) = star (Ψ x t) := by
    rw [← Complex.cpow_add _ _ hstar_ne,
      show (q : ℂ) + ((1 - q : ℝ) : ℂ) = 1 by push_cast; ring, Complex.cpow_one]
  congr 1
  linear_combination (q : ℂ) * spaceLaplacian (fun y ↦ star (Ψ y t)) x *
      spacePartial j (fun y ↦ Ψ y t) x * hp1 -
    ((1 - q : ℝ) : ℂ) * spacePartial j (fun y ↦ star (Ψ y t)) x *
      spaceLaplacian (fun y ↦ Ψ y t) x * hp2 -
    spacePartial j (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x * hp3

/-- Third momentum-balance step (`\label{tderivativedensitymom3}`, eq. 45): adding and
subtracting $q \Psi^* \partial_{x_j}(\nabla^2 \Psi)$ isolates the kinetic-energy gradient
$-(1 - q) \partial_{x_j}(\Psi^* \nabla^2 \Psi)$. -/
theorem timeDeriv_qMomentumDensity_step3 {d : ℕ} (hbar m q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hq : q ≠ 0) (hhbar : hbar ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hslit : Ψ x t ∈ Complex.slitPlane)
    (hsol : IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ) :
    deriv (fun s ↦ qMomentumDensity hbar q j Ψ x s) t =
      ((hbar ^ 2 / (2 * q * m) : ℝ) : ℂ) *
        ((q : ℂ) *
            (spaceLaplacian (fun y ↦ star (Ψ y t)) x * spacePartial j (fun y ↦ Ψ y t) x -
              star (Ψ x t) * spacePartial j (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x) -
          ((1 - q : ℝ) : ℂ) *
            spacePartial j (fun y ↦ star (Ψ y t) * spaceLaplacian (fun z ↦ Ψ z t) y) x) := by
  rw [timeDeriv_qMomentumDensity_step2 hbar m q j Ψ x t hq hhbar hΨ hslit hsol]
  have hs := contDiff_spaceSlice hΨ t
  have hconj_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    Complex.conjCLE.differentiableAt.comp x (ContDiff.differentiable hs (by decide) x)
  have hlap_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs) (by decide) x
  rw [spacePartial_mul j hconj_diff hlap_diff]; push_cast; ring

/-- Repaired momentum balance equation (eqs. 46–47): for every free $C^3$ solution $\Psi$ of
`IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ` with $q \ne 0$, $\hbar \ne 0$, $m \ne 0$, and
$\Psi(x, t) \in \mathrm{slitPlane}$,
$\partial_t \mathcal{P}_j + \vec{\nabla} \cdot \vec{j}_{\mathrm{mom}, j} -
\frac{1 - q}{q} \partial_{x_j} K = 0$. -/
theorem qMomentum_balance_equation {d : ℕ} (hbar m q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hq : q ≠ 0) (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hslit : Ψ x t ∈ Complex.slitPlane)
    (hsol : IsQSchrodingerSolution hbar m q (fun _ ↦ 0) Ψ) :
    deriv (fun s ↦ qMomentumDensity hbar q j Ψ x s) t +
      spaceDiv (fun y ↦ qMomentumCurrent hbar m j Ψ y t) x -
      (((1 - q) / q : ℝ) : ℂ) *
        spacePartial j (fun y ↦ kineticEnergyDensity hbar m Ψ y t) x = 0 := by
  rw [timeDeriv_qMomentumDensity_step3 hbar m q j Ψ x t hq hhbar hΨ hslit hsol]
  have hs := contDiff_spaceSlice hΨ t
  have hs_c2 : ContDiff ℝ 2 (fun y ↦ Ψ y t) := hs.of_le (by norm_num)
  have hs_conj_c2 : ContDiff ℝ 2 (fun y ↦ star (Ψ y t)) := Complex.conjCLE.contDiff.comp hs_c2
  have hΨx_conj_diff : DifferentiableAt ℝ (fun y ↦ star (Ψ y t)) x :=
    Complex.conjCLE.differentiableAt.comp x (ContDiff.differentiable hs (by decide) x)
  have hlap_diff : DifferentiableAt ℝ (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x :=
    ContDiff.differentiable (contDiff_spaceLaplacian hs) (by decide) x
  have hdiv_mom :
      spaceDiv (fun y ↦ qMomentumCurrent hbar m j Ψ y t) x =
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (star (Ψ x t) * spacePartial j (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x -
            spaceLaplacian (fun y ↦ star (Ψ y t)) x * spacePartial j (fun y ↦ Ψ y t) x) := by
    rw [spaceDiv_def]; simp only [qMomentumCurrent_def]
    have hsum_step : ∀ i : Fin d,
        spacePartial i (fun y ↦ ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (star (Ψ y t) * spacePartial i (fun z ↦ spacePartial j (fun w ↦ Ψ w t) z) y -
            spacePartial j (fun z ↦ Ψ z t) y * spacePartial i (fun z ↦ star (Ψ z t)) y)) x =
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          (star (Ψ x t) *
              spacePartial j
                (fun y ↦ spacePartial i (fun z ↦ spacePartial i (fun w ↦ Ψ w t) z) y) x -
            spacePartial i (fun y ↦ spacePartial i (fun z ↦ star (Ψ z t)) y) x *
              spacePartial j (fun y ↦ Ψ y t) x) := fun i ↦ by
      have hp_j := differentiableAt_spacePartial j hs_c2 x
      have hpc_i := differentiableAt_spacePartial i hs_conj_c2 x
      have hp_ij := differentiableAt_spacePartial i (contDiff_spacePartial j hs) x
      rw [spacePartial_const_mul i ((hbar ^ 2 / (2 * m) : ℝ) : ℂ)
          ((hΨx_conj_diff.fun_mul hp_ij).fun_sub (hp_j.fun_mul hpc_i)),
        spacePartial_sub i (hΨx_conj_diff.fun_mul hp_ij) (hp_j.fun_mul hpc_i),
        spacePartial_mul i hΨx_conj_diff hp_ij, spacePartial_mul i hp_j hpc_i,
        spacePartial_comm i j hs_c2 x,
        show spacePartial i
              (fun y ↦ spacePartial i (fun z ↦ spacePartial j (fun w ↦ Ψ w t) z) y) x =
            spacePartial j
              (fun y ↦ spacePartial i (fun z ↦ spacePartial i (fun w ↦ Ψ w t) z) y) x by
          rw [show (fun y ↦ spacePartial i (fun z ↦ spacePartial j (fun w ↦ Ψ w t) z) y) =
              fun y ↦ spacePartial j (fun z ↦ spacePartial i (fun w ↦ Ψ w t) z) y from
            funext fun y ↦ spacePartial_comm i j hs_c2 y]
          exact spacePartial_comm i j (contDiff_spacePartial i hs) x]
      ring
    simp only [hsum_step, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlap_eq : (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) =
        fun y ↦ ∑ i : Fin d, spacePartial i (fun z ↦ spacePartial i (fun w ↦ Ψ w t) z) y :=
      funext fun y ↦ spaceLaplacian_eq_sum_spacePartial
        (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hs_c2 (by norm_num))
          (by decide) y)
    have hpart_sum : spacePartial j (fun y ↦ spaceLaplacian (fun z ↦ Ψ z t) y) x =
        ∑ i : Fin d, spacePartial j (fun y ↦
          spacePartial i (fun z ↦ spacePartial i (fun w ↦ Ψ w t) z) y) x := by
      rw [hlap_eq, spacePartial_def,
        fderiv_fun_sum fun i _ ↦ differentiableAt_spacePartial i (contDiff_spacePartial i hs) x]
      simp [spacePartial_def]
    rw [hpart_sum, ← spaceLaplacian_eq_sum_spacePartial
      (ContDiff.differentiable (ContDiff.fderiv_right (m := 1) hs_conj_c2 (by norm_num))
        (by decide) x)]
  have hkin_part :
      spacePartial j (fun y ↦ kineticEnergyDensity hbar m Ψ y t) x =
        -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          spacePartial j (fun y ↦ star (Ψ y t) * spaceLaplacian (fun z ↦ Ψ z t) y) x := by
    rw [show (fun y ↦ kineticEnergyDensity hbar m Ψ y t) = fun y ↦
        -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (Ψ y t) * spaceLaplacian (fun z ↦ Ψ z t) y) from
      funext fun y ↦ by rw [kineticEnergyDensity_def]; ring]
    exact spacePartial_const_mul j (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ))
      (hΨx_conj_diff.fun_mul hlap_diff)
  rw [hdiv_mom, hkin_part]
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have h2C : (2 : ℂ) ≠ 0 := by norm_num
  push_cast; field_simp [hqC, hmC, h2C]; ring

/-- Exact conservation of momentum at $q = 1$: when $q = 1$, the kinetic-energy source term
vanishes and $\partial_t \mathcal{P}_j + \vec{\nabla} \cdot \vec{j}_{\mathrm{mom}, j} = 0$. -/
theorem qMomentum_conservation_one {d : ℕ} (hbar m : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (hΨ : ContDiff ℝ 3 (Function.uncurry Ψ)) (hslit : Ψ x t ∈ Complex.slitPlane)
    (hsol : IsQSchrodingerSolution hbar m 1 (fun _ ↦ 0) Ψ) :
    deriv (fun s ↦ qMomentumDensity hbar 1 j Ψ x s) t +
      spaceDiv (fun y ↦ qMomentumCurrent hbar m j Ψ y t) x = 0 := by
  simpa using qMomentum_balance_equation hbar m 1 j Ψ x t one_ne_zero hhbar hm hΨ hslit hsol

end Papers.arxiv_2602_11312

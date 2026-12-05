module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Victor Alberto
   Cruz-Barriguete, Guillermo López-Alvarez, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "A Lie-Jordan Geometric Formulation of Lindblad Dynamics",
   arXiv:2607.04052 (v1), https://arxiv.org/abs/2607.04052. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04052.LieJordanAlgebra
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Von Neumann and GKLS Dynamics in the Lie–Jordan Frame

This module formalizes Sections 4 and 5 of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), including the component vectorization of the von Neumann equation, trace
preservation ($C_{\mu\nu}{}^0 = 0$), the intermediate Lie–Jordan linear model, the universal
trilinear dissipative map $\mathcal{D}(X, Y) Z = XZY - \frac{1}{2}\{YX, Z\}$, its component tensor
$\mathcal{D}_{\mu\nu\sigma}{}^\delta$ in terms of the structure constants $B$ and $C$, the
physical GKLS dissipator contraction $\gamma^{\alpha\beta}\mathfrak{D}_{\alpha\beta}$, and the
universal trace constraint $\mathrm{Tr}[\mathcal{D}(X, Y) Z] = 0$.

## Main declarations

- `Papers.«arxiv-2607.04052».vonNeumannGen`: the von Neumann unitary superoperator
  $\mathcal{L}_{\mathrm{vN}}(\rho) = -\frac{\mathrm{i}}{\hbar}[H, \rho]$ with
  $\hbar \in \mathbb{R}$.
- `Papers.«arxiv-2607.04052».coframe_vonNeumannGen`,
  `Papers.«arxiv-2607.04052».hasDerivAt_coframe_vonNeumann`: component vectorization
  $\theta^\lambda(\mathcal{L}_{\mathrm{vN}}(\rho)) =
  -\frac{\mathrm{i}}{\hbar} H^\mu C_{\mu\nu}{}^\lambda \rho^\nu$ and differential component ODE.
- `Papers.«arxiv-2607.04052».lieStructConst_zero_top`: vanishing of the identity structure
  constants $C_{\mu\nu}{}^0 = 0$ in an adapted basis.
- `Papers.«arxiv-2607.04052».universalDissipator`: the basis-independent $\mathbb{C}$-trilinear
  universal dissipative map $\mathcal{D}(X, Y) Z = XZY - \frac{1}{2}\{YX, Z\}$.
- `Papers.«arxiv-2607.04052».elementaryDissipator`,
  `Papers.«arxiv-2607.04052».universalDissipatorTensor`: basis elementary maps
  $\mathcal{D}_{\mu\nu}$ and universal tensor components $\mathcal{D}_{\mu\nu\sigma}{}^\delta$.
- `Papers.«arxiv-2607.04052».physicalDissipatorBlock`,
  `Papers.«arxiv-2607.04052».physicalDissipatorKernel`,
  `Papers.«arxiv-2607.04052».gklsDissipator`, `Papers.«arxiv-2607.04052».gklsFullGen`,
  `Papers.«arxiv-2607.04052».hasDerivAt_coframe_gkls`: physical dissipative blocks
  $\mathfrak{D}_{\alpha\beta}$, kernel components $\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta$,
  full dissipator, GKLS generator, and differential GKLS component equation.
- `Papers.«arxiv-2607.04052».universalDissipatorTensor_eq`: explicit formula for
  $\mathcal{D}_{\mu\nu\sigma}{}^\delta$ in terms of $B_{\mu\nu}{}^\lambda$ and
  $C_{\mu\nu}{}^\lambda$.
- `Papers.«arxiv-2607.04052».trace_universalDissipator_eq_zero`,
  `Papers.«arxiv-2607.04052».range_universalDissipator_le_tracelessSubmodule`,
  `Papers.«arxiv-2607.04052».universalDissipatorTensor_zero_top`: universal trace annihilation
  $\mathrm{Tr}[\mathcal{D}(X, Y) Z] = 0$, traceless range containment, and
  $\mathcal{D}_{\mu\nu\sigma}{}^0 = 0$.

## Source correspondence

- `paper-arxiv.tex`
  (`\label{Sec:von Neumann equation}`, `\label{Sec:The GKLS equation in the LieJordan frame}`):
  - Equation `\eqref{eq:von-neumann-components}` and trace preservation: `vonNeumannGen`,
    `coframe_vonNeumannGen`, `lieStructConst_zero_top`, `coframe_zero_vonNeumannGen`,
    `hasDerivAt_coframe_vonNeumann`.
  - Remark Lie–Jordan linear model: `lieJordanLinearGen`, `coframe_lieJordanLinearGen`,
    `exists_not_trace_zero_lieJordanLinearGen`.
  - Equations `\eqref{eq:GKLS}`, `\eqref{eq:D-alpha-beta}`, `\eqref{eq:LrhoL-BC-direct-expanded}`,
    `\eqref{eq:anticommutator-short}`: `physicalDissipatorBlock`, `gklsDissipator`, `gklsFullGen`,
    `gklsFullGen_one_id_eq_gklsGenerator`, `basis_mul_basis_mul_basis_eq`,
    `sandwich_eq_sum_BC`, `half_opAnticomm_adj_mul_eq`.
  - Equations `\eqref{eq:universal-D-map}`–`\eqref{eq:full-GKLS-components}`: `universalDissipator`,
    `elementaryDissipator`, `universalDissipatorTensor`, `universalDissipatorTensor_eq`,
    `physicalDissipatorBlock_eq_sum`, `physicalDissipatorKernel_eq_sum`, `coframe_gklsFullGen`,
    `hasDerivAt_coframe_gkls`.
  - Proposition Universal trace constraint (`\eqref{eq:universal-trace-constraint}`) and Remark:
    `trace_universalDissipator_eq_zero`, `range_universalDissipator_le_tracelessSubmodule`,
    `universalDissipatorTensor_zero_top`, `physicalDissipatorKernel_zero_top`,
    `trace_gklsFullGen_eq_zero`, `exists_not_isHermitian_physicalDissipatorBlock`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate

section VonNeumann

variable {ι κ : Type*} [Fintype ι]

/-- The von Neumann unitary Liouvillian superoperator
$\mathcal{L}_{\mathrm{vN}}(\rho) := -\frac{\mathrm{i}}{\hbar}[H, \rho]$ with real Planck constant
$\hbar \in \mathbb{R}$. -/
noncomputable def vonNeumannGen (hbar : ℝ) (H : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := (-Complex.I / (hbar : ℂ)) • opComm H ρ
  map_add' ρ₁ ρ₂ := by rw [opComm_add_right, smul_add]
  map_smul' c ρ := by rw [opComm_smul_right, RingHom.id_apply, smul_comm]

/-- Evaluation lemma for `vonNeumannGen`. -/
@[simp, grind =]
lemma vonNeumannGen_apply (hbar : ℝ) (H ρ : Matrix ι ι ℂ) :
    vonNeumannGen hbar H ρ = (-Complex.I / (hbar : ℂ)) • opComm H ρ := by
  rfl

/-- Component vectorization of the von Neumann generator in an orthonormal basis:
$\theta^\lambda\!\left(-\frac{\mathrm{i}}{\hbar}[H, \rho]\right) =
-\frac{\mathrm{i}}{\hbar} \sum_{\mu,\nu} H^\mu C_{\mu\nu}{}^\lambda \rho^\nu$. -/
theorem coframe_vonNeumannGen [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (hbar : ℝ) (H ρ : Matrix ι ι ℂ) (l : κ) :
    coframe h l (vonNeumannGen hbar H ρ) =
      (-Complex.I / (hbar : ℂ)) * ∑ μ : κ, ∑ ν : κ,
        coframe h μ H * lieStructConst h μ ν l * coframe h ν ρ := by
  rw [vonNeumannGen_apply, map_smul, smul_eq_mul]
  congr 1
  have hH : opComm H ρ = ∑ μ : κ, coframe h μ H • opComm (h μ) ρ := by
    conv_lhs => rw [eq_sum_coframe_smul hh H]
    simp only [opComm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => (smul_sub (coframe h μ H) (h μ * ρ) (ρ * h μ)).symm
  rw [hH, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  have hρ : opComm (h μ) ρ = ∑ ν : κ, coframe h ν ρ • opComm (h μ) (h ν) := by
    conv_lhs => rw [eq_sum_coframe_smul hh ρ]
    simp only [opComm_def, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ν _ => (smul_sub (coframe h ν ρ) (h μ * h ν) (h ν * h μ)).symm
  rw [hρ, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul, ← lieStructConst_def]
  ring

/-- In an adapted Hermitian Hilbert–Schmidt basis ($h_0 = \mathbb{I}/\sqrt{d}$), the identity
component of the Lie structure tensor vanishes identically: $C_{\mu\nu}{}^0 = 0$. -/
theorem lieStructConst_zero_top [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Zero κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsAdaptedHermitianHSBasis h) (μ ν : κ) :
    lieStructConst h μ ν 0 = 0 := by
  rw [lieStructConst_def, coframe_apply,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitianHSBasis.isHermitian 0),
    hh.zero_eq, Matrix.smul_mul, one_mul, Matrix.trace_smul, opComm_def, Matrix.trace_sub,
    Matrix.trace_mul_comm (h μ) (h ν), sub_self, smul_zero]

/-- Trace preservation of the von Neumann equation in component form:
$\theta^0\!\left(-\frac{\mathrm{i}}{\hbar}[H, \rho]\right) = 0$. -/
theorem coframe_zero_vonNeumannGen [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Zero κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsAdaptedHermitianHSBasis h) (hbar : ℝ)
    (H ρ : Matrix ι ι ℂ) :
    coframe h 0 (vonNeumannGen hbar H ρ) = 0 := by
  rw [coframe_vonNeumannGen hh.isHSOrthonormalBasis]
  simp [lieStructConst_zero_top hh]

private lemma hasDerivAt_coframe (h : κ → Matrix ι ι ℂ) (l : κ)
    {ρ : ℝ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ} {t : ℝ} (hρ : HasDerivAt ρ V t) :
    HasDerivAt (fun s => coframe h l (ρ s)) (coframe h l V) t := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap'] using
    ((coframe h l).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hρ

/-- Differential component form of the von Neumann equation along a differentiable curve
$\rho : \mathbb{R} \to M_d(\mathbb{C})$ for $\hbar \neq 0$: if
$\dot{\rho}(t) = -\frac{\mathrm{i}}{\hbar}[H, \rho(t)]$, then
$\dot{\rho}^\lambda(t) = -\frac{\mathrm{i}}{\hbar} \sum_{\mu,\nu} H^\mu C_{\mu\nu}{}^\lambda
\rho^\nu(t)$. -/
theorem hasDerivAt_coframe_vonNeumann [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) {hbar : ℝ} (hhbar : hbar ≠ 0)
    (H : Matrix ι ι ℂ) {ρ : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ (vonNeumannGen hbar H (ρ t)) t) (l : κ) :
    HasDerivAt (fun s => coframe h l (ρ s))
      ((-Complex.I / (hbar : ℂ)) * ∑ μ : κ, ∑ ν : κ,
        coframe h μ H * lieStructConst h μ ν l * coframe h ν (ρ t)) t := by
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hlin := hasDerivAt_coframe h l hρ
  have hscaled : HasDerivAt (fun s => (hbar : ℂ) * coframe h l (ρ s))
      ((-Complex.I) * ∑ μ : κ, ∑ ν : κ,
        coframe h μ H * lieStructConst h μ ν l * coframe h ν (ρ t)) t := by
    simpa only [coframe_vonNeumannGen hh hbar H (ρ t) l,
      ← mul_assoc, mul_div_cancel₀ (-Complex.I) hhbarC] using hlin.const_mul (hbar : ℂ)
  have hdiv := hscaled.const_mul (hbar : ℂ)⁻¹
  have hcoef : (hbar : ℂ)⁻¹ * (-Complex.I) = -Complex.I / (hbar : ℂ) := by
    rw [mul_comm, ← div_eq_mul_inv]
  simpa only [← mul_assoc, inv_mul_cancel₀ hhbarC, one_mul, hcoef] using hdiv

/-- Intermediate Lie–Jordan linear generator
$\mathcal{L}_{\mathrm{LJ}}(\rho) := -\frac{\mathrm{i}}{\hbar}[H, \rho] +
\frac{1}{\hbar}\{G, \rho\}$ with $\hbar \in \mathbb{R}$. -/
noncomputable def lieJordanLinearGen (hbar : ℝ) (H G : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := (-Complex.I / (hbar : ℂ)) • opComm H ρ + (1 / (hbar : ℂ)) • opAnticomm G ρ
  map_add' ρ₁ ρ₂ := by
    rw [opComm_add_right, opAnticomm_add_right, smul_add, smul_add]
    abel
  map_smul' c ρ := by
    rw [opComm_smul_right, opAnticomm_smul_right, RingHom.id_apply, smul_add,
      smul_comm (-Complex.I / (hbar : ℂ)) c, smul_comm (1 / (hbar : ℂ)) c]

/-- Evaluation lemma for `lieJordanLinearGen`. -/
@[simp, grind =]
lemma lieJordanLinearGen_apply (hbar : ℝ) (H G ρ : Matrix ι ι ℂ) :
    lieJordanLinearGen hbar H G ρ =
      (-Complex.I / (hbar : ℂ)) • opComm H ρ + (1 / (hbar : ℂ)) • opAnticomm G ρ := by
  rfl

/-- Component expansion of the intermediate Lie–Jordan linear generator:
$\theta^\lambda(\mathcal{L}_{\mathrm{LJ}}(\rho)) =
-\frac{\mathrm{i}}{\hbar}\sum_{\mu,\nu} H^\mu C_{\mu\nu}{}^\lambda \rho^\nu +
\frac{1}{\hbar}\sum_{\mu,\nu} G^\mu B_{\mu\nu}{}^\lambda \rho^\nu$. -/
theorem coframe_lieJordanLinearGen [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (hbar : ℝ) (H G ρ : Matrix ι ι ℂ) (l : κ) :
    coframe h l (lieJordanLinearGen hbar H G ρ) =
      (-Complex.I / (hbar : ℂ)) * (∑ μ : κ, ∑ ν : κ,
        coframe h μ H * lieStructConst h μ ν l * coframe h ν ρ) +
      (1 / (hbar : ℂ)) * (∑ μ : κ, ∑ ν : κ,
        coframe h μ G * jordanStructConst h μ ν l * coframe h ν ρ) := by
  rw [lieJordanLinearGen_apply, map_add]
  congr 1
  · exact coframe_vonNeumannGen hh hbar H ρ l
  · rw [map_smul, smul_eq_mul]
    congr 1
    have hG : opAnticomm G ρ = ∑ μ : κ, coframe h μ G • opAnticomm (h μ) ρ := by
      conv_lhs => rw [eq_sum_coframe_smul hh G]
      simp only [opAnticomm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => (smul_add (coframe h μ G) (h μ * ρ) (ρ * h μ)).symm
    rw [hG, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    have hρ : opAnticomm (h μ) ρ = ∑ ν : κ, coframe h ν ρ • opAnticomm (h μ) (h ν) := by
      conv_lhs => rw [eq_sum_coframe_smul hh ρ]
      simp only [opAnticomm_def, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ => (smul_add (coframe h ν ρ) (h μ * h ν) (h ν * h μ)).symm
    rw [hρ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul, ← jordanStructConst_def]
    ring

/-- The general Lie–Jordan linear generator need not preserve trace when $G \neq 0$: on
$M_2(\mathbb{C})$ with $H = 0$, $G = \mathbb{I}$, $\hbar = 1$, and $\rho = \mathbb{I}$,
$\mathrm{Tr}(\mathcal{L}_{\mathrm{LJ}}(\mathbb{I})) = 4 \neq 0$. -/
theorem exists_not_trace_zero_lieJordanLinearGen :
    ∃ (H G ρ : Matrix (Fin 2) (Fin 2) ℂ),
      (lieJordanLinearGen 1 H G ρ).trace ≠ 0 := by
  refine ⟨0, 1, 1, ?_⟩
  simp [lieJordanLinearGen_apply, opComm_def, opAnticomm_def, Matrix.trace_one]

end VonNeumann

section UniversalDissipator

variable {ι κ α : Type*} [Fintype ι]

private lemma opAnticomm_sum_left {β : Type*} (s : Finset β) (f : β → Matrix ι ι ℂ)
    (Y : Matrix ι ι ℂ) :
    opAnticomm (∑ i ∈ s, f i) Y = ∑ i ∈ s, opAnticomm (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opAnticomm_def]
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, opAnticomm_add_left, Finset.sum_insert hx, ih]

/-- The basis-independent $\mathbb{C}$-trilinear universal dissipative map
$\mathcal{D}(X, Y) Z := XZY - \frac{1}{2}\{YX, Z\}$. -/
noncomputable def universalDissipator :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X :=
    { toFun := fun Y =>
        { toFun := fun Z => X * Z * Y - (1 / 2 : ℂ) • opAnticomm (Y * X) Z
          map_add' := fun Z₁ Z₂ => by
            simp only [mul_add, add_mul, opAnticomm_add_right, smul_add]
            abel
          map_smul' := fun c Z => by
            simp only [Matrix.mul_smul, Matrix.smul_mul, opAnticomm_smul_right,
              RingHom.id_apply, smul_sub, smul_comm (1 / 2 : ℂ) c] }
      map_add' := fun Y₁ Y₂ => by
        refine LinearMap.ext fun Z => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mul_add, add_mul,
          opAnticomm_add_left, smul_add]
        abel
      map_smul' := fun c Y => by
        refine LinearMap.ext fun Z => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Matrix.mul_smul, Matrix.smul_mul, opAnticomm_smul_left, smul_sub,
          smul_comm (1 / 2 : ℂ) c] }
  map_add' X₁ X₂ := by
    refine LinearMap.ext fun Y => LinearMap.ext fun Z => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, mul_add,
      opAnticomm_add_left, smul_add]
    abel
  map_smul' c X := by
    refine LinearMap.ext fun Y => LinearMap.ext fun Z => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Matrix.smul_mul, Matrix.mul_smul, opAnticomm_smul_left, smul_sub, smul_comm (1 / 2 : ℂ) c]

/-- Evaluation lemma for `universalDissipator`. -/
@[simp, grind =]
lemma universalDissipator_apply (X Y Z : Matrix ι ι ℂ) :
    universalDissipator X Y Z = X * Z * Y - (1 / 2 : ℂ) • opAnticomm (Y * X) Z := by
  rfl

/-- The universal elementary dissipative superoperator
$\mathcal{D}_{\mu\nu}(Z) := \mathcal{D}(h_\mu, h_\nu) Z =
h_\mu Z h_\nu - \frac{1}{2}\{h_\nu h_\mu, Z\}$. -/
noncomputable def elementaryDissipator (h : κ → Matrix ι ι ℂ) (μ ν : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  universalDissipator (h μ) (h ν)

/-- Definitional unfolding of `elementaryDissipator`. -/
lemma elementaryDissipator_def (h : κ → Matrix ι ι ℂ) (μ ν : κ) :
    elementaryDissipator h μ ν = universalDissipator (h μ) (h ν) := by
  rfl

/-- Evaluation lemma for `elementaryDissipator`. -/
@[simp, grind =]
lemma elementaryDissipator_apply (h : κ → Matrix ι ι ℂ) (μ ν : κ) (Z : Matrix ι ι ℂ) :
    elementaryDissipator h μ ν Z = h μ * Z * h ν - (1 / 2 : ℂ) • opAnticomm (h ν * h μ) Z := by
  rfl

/-- The universal dissipative component tensor
$\mathcal{D}_{\mu\nu\sigma}{}^\delta := \theta^\delta(\mathcal{D}_{\mu\nu}(h_\sigma))$. -/
noncomputable def universalDissipatorTensor (h : κ → Matrix ι ι ℂ) (μ ν σ δ : κ) : ℂ :=
  coframe h δ (elementaryDissipator h μ ν (h σ))

/-- Definitional unfolding of `universalDissipatorTensor`. -/
lemma universalDissipatorTensor_def (h : κ → Matrix ι ι ℂ) (μ ν σ δ : κ) :
    universalDissipatorTensor h μ ν σ δ = coframe h δ (elementaryDissipator h μ ν (h σ)) := by
  rfl

/-- Basis expansion of the universal elementary dissipative maps:
$\mathcal{D}_{\mu\nu}(h_\sigma) = \sum_\delta \mathcal{D}_{\mu\nu\sigma}{}^\delta h_\delta$. -/
theorem elementaryDissipator_basis_eq_sum [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν σ : κ) :
    elementaryDissipator h μ ν (h σ) =
      ∑ δ : κ, universalDissipatorTensor h μ ν σ δ • h δ := by
  exact eq_sum_coframe_smul hh (elementaryDissipator h μ ν (h σ))

/-- The physical elementary dissipative block associated to Lindblad operators $L_\alpha, L_\beta$:
$\mathfrak{D}_{\alpha\beta}(Z) := \mathcal{D}(L_\alpha, L_\beta^\dagger) Z =
L_\alpha Z L_\beta^\dagger - \frac{1}{2}\{L_\beta^\dagger L_\alpha, Z\}$. -/
noncomputable def physicalDissipatorBlock (L : α → Matrix ι ι ℂ) (a b : α) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  universalDissipator (L a) (L b)ᴴ

/-- Definitional unfolding of `physicalDissipatorBlock`. -/
lemma physicalDissipatorBlock_def (L : α → Matrix ι ι ℂ) (a b : α) :
    physicalDissipatorBlock L a b = universalDissipator (L a) (L b)ᴴ := by
  rfl

/-- Evaluation lemma for `physicalDissipatorBlock`. -/
@[simp, grind =]
lemma physicalDissipatorBlock_apply (L : α → Matrix ι ι ℂ) (a b : α) (Z : Matrix ι ι ℂ) :
    physicalDissipatorBlock L a b Z =
      L a * Z * (L b)ᴴ - (1 / 2 : ℂ) • opAnticomm ((L b)ᴴ * L a) Z := by
  rfl

/-- The Lindblad-resolved dissipative kernel
$\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta :=
\theta^\delta(\mathfrak{D}_{\alpha\beta}(h_\sigma))$. -/
noncomputable def physicalDissipatorKernel (h : κ → Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ)
    (a b : α) (σ δ : κ) : ℂ :=
  coframe h δ (physicalDissipatorBlock L a b (h σ))

/-- Definitional unfolding of `physicalDissipatorKernel`. -/
lemma physicalDissipatorKernel_def (h : κ → Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ)
    (a b : α) (σ δ : κ) :
    physicalDissipatorKernel h L a b σ δ = coframe h δ (physicalDissipatorBlock L a b (h σ)) := by
  rfl

/-- The full GKLS dissipator contracted with the Kossakowski matrix $\gamma^{\alpha\beta}$:
$\mathcal{L}_{\mathrm{diss}}(Z) := \sum_{\alpha,\beta} \gamma^{\alpha\beta}
\mathfrak{D}_{\alpha\beta}(Z)$. -/
noncomputable def gklsDissipator [Fintype α] (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ a : α, ∑ b : α, γ a b • physicalDissipatorBlock L a b

/-- Definitional unfolding of `gklsDissipator`. -/
lemma gklsDissipator_def [Fintype α] (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) :
    gklsDissipator γ L = ∑ a : α, ∑ b : α, γ a b • physicalDissipatorBlock L a b := by
  rfl

/-- Evaluation lemma for `gklsDissipator`. -/
@[simp, grind =]
lemma gklsDissipator_apply [Fintype α] (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ)
    (Z : Matrix ι ι ℂ) :
    gklsDissipator γ L Z = ∑ a : α, ∑ b : α, γ a b • physicalDissipatorBlock L a b Z := by
  simp [gklsDissipator]

/-- The complete finite-dimensional GKLS Liouvillian generator
$\mathcal{L}_{\mathrm{GKLS}}(\rho) := -\frac{\mathrm{i}}{\hbar}[H, \rho] +
\sum_{\alpha,\beta} \gamma^{\alpha\beta}\mathfrak{D}_{\alpha\beta}(\rho)$ with
$\hbar \in \mathbb{R}$. -/
noncomputable def gklsFullGen [Fintype α] (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  vonNeumannGen hbar H + gklsDissipator γ L

/-- Definitional unfolding of `gklsFullGen`. -/
lemma gklsFullGen_def [Fintype α] (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) :
    gklsFullGen hbar H γ L = vonNeumannGen hbar H + gklsDissipator γ L := by
  rfl

/-- Evaluation lemma for `gklsFullGen`. -/
@[simp, grind =]
lemma gklsFullGen_apply [Fintype α] (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    gklsFullGen hbar H γ L Z = vonNeumannGen hbar H Z + gklsDissipator γ L Z := by
  rfl

/-- Equivalence with the canonical diagonal-Kossakowski GKLS generator `Matrix.gklsGenerator`:
when $\hbar = 1$ and $\gamma = \mathbb{I}$, `gklsFullGen 1 H 1 L = Matrix.gklsGenerator H L`. -/
theorem gklsFullGen_one_id_eq_gklsGenerator [Fintype α] [DecidableEq α]
    (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    gklsFullGen 1 H (1 : Matrix α α ℂ) L = Matrix.gklsGenerator H L := by
  refine LinearMap.ext fun ρ => ?_
  simp only [gklsFullGen_apply, vonNeumannGen_apply, gklsDissipator_apply,
    physicalDissipatorBlock_apply, Matrix.gklsGenerator_apply, opComm_def, opAnticomm_def,
    Complex.ofReal_one, div_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_assoc]

/-- Triple basis product expansion:
$h_\mu h_\sigma h_\nu = \frac{1}{4}\sum_{\delta} \left(\sum_p (B_{\mu\sigma}{}^p +
C_{\mu\sigma}{}^p)(B_{\nu p}{}^\delta - C_{\nu p}{}^\delta)\right) h_\delta$. -/
theorem basis_mul_basis_mul_basis_eq [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν σ : κ) :
    h μ * h σ * h ν =
      (1 / 4 : ℂ) • ∑ δ : κ,
        (∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
          (jordanStructConst h ν p δ - lieStructConst h ν p δ)) • h δ := by
  rw [basis_mul_eq_half_sum_BC hh μ σ, Matrix.smul_mul, Finset.sum_mul]
  have hterm : (∑ p : κ,
      ((jordanStructConst h μ σ p + lieStructConst h μ σ p) • h p) * h ν) =
      (1 / 2 : ℂ) • ∑ δ : κ,
        (∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
          (jordanStructConst h ν p δ - lieStructConst h ν p δ)) • h δ := by
    have h1 : (∑ p : κ, ((jordanStructConst h μ σ p + lieStructConst h μ σ p) • h p) * h ν) =
        (1 / 2 : ℂ) • ∑ p : κ, ∑ δ : κ,
          ((jordanStructConst h μ σ p + lieStructConst h μ σ p) *
            (jordanStructConst h ν p δ - lieStructConst h ν p δ)) • h δ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.smul_mul, basis_mul_swap_eq_half_sub_BC hh ν p, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun δ _ => by rw [smul_smul]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_smul]
  rw [hterm, smul_smul]
  norm_num

/-- Component expansion of the first dissipative term $L_\alpha \rho L_\beta^\dagger$ in a
Hermitian Hilbert–Schmidt orthonormal basis:
$L_\alpha \rho L_\beta^\dagger = \frac{1}{4}\sum_{\mu,\nu,\sigma,\delta}
\ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \rho^\sigma \left(\sum_p
(B_{\mu\sigma}{}^p + C_{\mu\sigma}{}^p)(B_{\nu p}{}^\delta - C_{\nu p}{}^\delta)\right)
h_\delta$. -/
theorem sandwich_eq_sum_BC [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    L a * ρ * (L b)ᴴ =
      (1 / 4 : ℂ) • ∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) * coframe h σ ρ *
          ∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
            (jordanStructConst h ν p δ - lieStructConst h ν p δ)) • h δ := by
  have hstep1 : L a * ρ * (L b)ᴴ =
      ∑ μ : κ, coframe h μ (L a) • (h μ * ρ * (L b)ᴴ) := by
    conv_lhs =>
      arg 1
      arg 1
      rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis (L a)]
    simp only [Finset.sum_mul, Matrix.smul_mul]
  have hstep2 (μ : κ) : h μ * ρ * (L b)ᴴ =
      ∑ ν : κ, starRingEnd ℂ (coframe h ν (L b)) • (h μ * ρ * h ν) := by
    rw [conjTranspose_eq_sum_coframe hh (L b)]
    simp only [Finset.mul_sum, Matrix.mul_smul]
  have hstep3 (μ ν : κ) : h μ * ρ * h ν =
      ∑ σ : κ, coframe h σ ρ • (h μ * h σ * h ν) := by
    conv_lhs =>
      arg 1
      arg 2
      rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis ρ]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hstep1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hstep2, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hstep3, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [basis_mul_basis_mul_basis_eq hh.isHSOrthonormalBasis μ ν σ, smul_comm (coframe h σ ρ),
    smul_comm (starRingEnd ℂ (coframe h ν (L b))), smul_comm (coframe h μ (L a)),
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  congr 1
  ext δ
  simp only [smul_smul]
  ring_nf

/-- Component expansion of the anticommutator dissipative term
$\frac{1}{2}\{L_\beta^\dagger L_\alpha, \rho\}$ in a Hermitian Hilbert–Schmidt orthonormal basis:
$\frac{1}{2}\{L_\beta^\dagger L_\alpha, \rho\} = \frac{1}{4}\sum_{\mu,\nu,\sigma,\delta}
\ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \rho^\sigma \left(\sum_m
(B_{\mu\nu}{}^m - C_{\mu\nu}{}^m) B_{m\sigma}{}^\delta\right) h_\delta$. -/
theorem half_opAnticomm_adj_mul_eq [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    (1 / 2 : ℂ) • opAnticomm ((L b)ᴴ * L a) ρ =
      (1 / 4 : ℂ) • ∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) * coframe h σ ρ *
          ∑ m : κ, (jordanStructConst h μ ν m - lieStructConst h μ ν m) *
            jordanStructConst h m σ δ) • h δ := by
  have hstep1 : opAnticomm ((L b)ᴴ * L a) ρ =
      ∑ μ : κ, coframe h μ (L a) • opAnticomm ((L b)ᴴ * h μ) ρ := by
    conv_lhs =>
      arg 1
      arg 2
      rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis (L a)]
    rw [Finset.mul_sum, opAnticomm_sum_left]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mul_smul, opAnticomm_smul_left]
  have hstep2 (μ : κ) : opAnticomm ((L b)ᴴ * h μ) ρ =
      ∑ ν : κ, starRingEnd ℂ (coframe h ν (L b)) • opAnticomm (h ν * h μ) ρ := by
    rw [conjTranspose_eq_sum_coframe hh (L b), Finset.sum_mul, opAnticomm_sum_left]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.smul_mul, opAnticomm_smul_left]
  have hstep3 (μ ν : κ) : opAnticomm (h ν * h μ) ρ =
      ∑ σ : κ, coframe h σ ρ • opAnticomm (h ν * h μ) (h σ) := by
    conv_lhs =>
      arg 2
      rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis ρ]
    simp only [opAnticomm_def, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ =>
      (smul_add (coframe h σ ρ) (h ν * h μ * h σ) (h σ * (h ν * h μ))).symm
  rw [hstep1, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hstep2, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hstep3, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [basis_mul_swap_eq_half_sub_BC hh.isHSOrthonormalBasis μ ν,
    opAnticomm_smul_left, opAnticomm_sum_left]
  simp only [opAnticomm_smul_left]
  have hinner : (∑ m : κ,
      (jordanStructConst h μ ν m - lieStructConst h μ ν m) • opAnticomm (h m) (h σ)) =
      ∑ δ : κ, (∑ m : κ, (jordanStructConst h μ ν m - lieStructConst h μ ν m) *
        jordanStructConst h m σ δ) • h δ := by
    have h1 : (∑ m : κ,
        (jordanStructConst h μ ν m - lieStructConst h μ ν m) • opAnticomm (h m) (h σ)) =
        ∑ m : κ, ∑ δ : κ, ((jordanStructConst h μ ν m - lieStructConst h μ ν m) *
          jordanStructConst h m σ δ) • h δ := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [opAnticomm_basis_eq_sum hh.isHSOrthonormalBasis m σ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun δ _ => by rw [smul_smul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_smul]
  rw [hinner, smul_comm (coframe h σ ρ), smul_comm (starRingEnd ℂ (coframe h ν (L b))),
    smul_comm (coframe h μ (L a)), smul_comm (1 / 2 : ℂ),
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.smul_sum]
  congr 1
  ext δ
  simp only [smul_smul]
  ring_nf

/-- Explicit structure-constant formula for the universal dissipative tensor:
$\mathcal{D}_{\mu\nu\sigma}{}^\delta = \frac{1}{4}\left[\sum_p (B_{\mu\sigma}{}^p +
C_{\mu\sigma}{}^p)(B_{\nu p}{}^\delta - C_{\nu p}{}^\delta) - \sum_m (B_{\mu\nu}{}^m -
C_{\mu\nu}{}^m) B_{m\sigma}{}^\delta\right]$. -/
theorem universalDissipatorTensor_eq [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν σ δ : κ) :
    universalDissipatorTensor h μ ν σ δ =
      (1 / 4 : ℂ) *
        ((∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
          (jordanStructConst h ν p δ - lieStructConst h ν p δ)) -
         (∑ m : κ, (jordanStructConst h μ ν m - lieStructConst h μ ν m) *
          jordanStructConst h m σ δ)) := by
  rw [universalDissipatorTensor_def, elementaryDissipator_apply, map_sub,
    basis_mul_basis_mul_basis_eq hh μ ν σ, map_smul, map_sum, smul_eq_mul]
  have h1 : (∑ x : κ, coframe h δ ((∑ p : κ,
      (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
      (jordanStructConst h ν p x - lieStructConst h ν p x)) • h x)) =
      ∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
        (jordanStructConst h ν p δ - lieStructConst h ν p δ) := by
    simp only [map_smul, coframe_apply_basis hh, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : coframe h δ ((1 / 2 : ℂ) • opAnticomm (h ν * h μ) (h σ)) =
      (1 / 4 : ℂ) * ∑ m : κ, (jordanStructConst h μ ν m - lieStructConst h μ ν m) *
        jordanStructConst h m σ δ := by
    rw [basis_mul_swap_eq_half_sub_BC hh μ ν, opAnticomm_smul_left, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    have hsum : coframe h δ (opAnticomm (∑ m : κ,
        (jordanStructConst h μ ν m - lieStructConst h μ ν m) • h m) (h σ)) =
        ∑ m : κ, (jordanStructConst h μ ν m - lieStructConst h μ ν m) *
          jordanStructConst h m σ δ := by
      rw [opAnticomm_sum_left, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [opAnticomm_smul_left, map_smul, smul_eq_mul, ← jordanStructConst_def]
    rw [hsum]
    ring
  rw [h1, h2]
  ring

/-- Expansion of the physical dissipative block $\mathfrak{D}_{\alpha\beta}$ in terms of the
universal elementary maps $\mathcal{D}_{\mu\nu}$ in a Hermitian Hilbert–Schmidt basis:
$\mathfrak{D}_{\alpha\beta}(Z) = \sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu}
\mathcal{D}_{\mu\nu}(Z)$. -/
theorem physicalDissipatorBlock_eq_sum [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (L : α → Matrix ι ι ℂ) (a b : α) (Z : Matrix ι ι ℂ) :
    physicalDissipatorBlock L a b Z =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          elementaryDissipator h μ ν Z := by
  rw [physicalDissipatorBlock_def]
  conv_lhs =>
    arg 1
    arg 1
    rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis (L a)]
  conv_lhs =>
    arg 1
    arg 2
    rw [conjTranspose_eq_sum_coframe hh (L b)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, elementaryDissipator_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_comm, smul_smul]

/-- Contraction formula for the physical dissipative kernel:
$\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta = \sum_{\mu,\nu}
\ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \mathcal{D}_{\mu\nu\sigma}{}^\delta$. -/
theorem physicalDissipatorKernel_eq_sum [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (L : α → Matrix ι ι ℂ) (a b : α) (σ δ : κ) :
    physicalDissipatorKernel h L a b σ δ =
      ∑ μ : κ, ∑ ν : κ,
        coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) *
          universalDissipatorTensor h μ ν σ δ := by
  rw [physicalDissipatorKernel_def, physicalDissipatorBlock_eq_sum hh L a b (h σ), map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul, universalDissipatorTensor_def]

/-- Complete component representation of the GKLS equation in a Hermitian Hilbert–Schmidt basis:
$\theta^\delta(\mathcal{L}_{\mathrm{GKLS}}(\rho)) =
-\frac{\mathrm{i}}{\hbar} \sum_{\mu,\sigma} H^\mu C_{\mu\sigma}{}^\delta \rho^\sigma +
\sum_{\alpha,\beta,\sigma} \gamma^{\alpha\beta} \mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta
\rho^\sigma$. -/
theorem coframe_gklsFullGen [Fintype κ] [DecidableEq κ] [Fintype α] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (δ : κ) :
    coframe h δ (gklsFullGen hbar H γ L ρ) =
      (-Complex.I / (hbar : ℂ)) * (∑ μ : κ, ∑ σ : κ,
        coframe h μ H * lieStructConst h μ σ δ * coframe h σ ρ) +
      ∑ a : α, ∑ b : α, ∑ σ : κ,
        γ a b * physicalDissipatorKernel h L a b σ δ * coframe h σ ρ := by
  rw [gklsFullGen_apply, map_add, coframe_vonNeumannGen hh hbar H ρ δ]
  congr 1
  rw [gklsDissipator_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  conv_lhs =>
    arg 2
    arg 2
    rw [eq_sum_coframe_smul hh ρ]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, physicalDissipatorKernel_def]
  ring

/-- Differential component form of the full GKLS equation along a differentiable curve
$\rho : \mathbb{R} \to M_d(\mathbb{C})$ for $\hbar \neq 0$: if
$\dot{\rho}(t) = \mathcal{L}_{\mathrm{GKLS}}(\rho(t))$, then
$\dot{\rho}^\delta(t) = -\frac{\mathrm{i}}{\hbar}\sum_{\mu,\sigma} H^\mu C_{\mu\sigma}{}^\delta
\rho^\sigma(t) + \sum_{\alpha,\beta,\sigma} \gamma^{\alpha\beta}
\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta \rho^\sigma(t)$. -/
theorem hasDerivAt_coframe_gkls [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) {hbar : ℝ} (hhbar : hbar ≠ 0)
    (H : Matrix ι ι ℂ) (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ)
    {ρ : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ (gklsFullGen hbar H γ L (ρ t)) t) (δ : κ) :
    HasDerivAt (fun s => coframe h δ (ρ s))
      ((-Complex.I / (hbar : ℂ)) * (∑ μ : κ, ∑ σ : κ,
        coframe h μ H * lieStructConst h μ σ δ * coframe h σ (ρ t)) +
      ∑ a : α, ∑ b : α, ∑ σ : κ,
        γ a b * physicalDissipatorKernel h L a b σ δ * coframe h σ (ρ t)) t := by
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hlin := hasDerivAt_coframe h δ hρ
  have hscaled : HasDerivAt (fun s => (hbar : ℂ) * coframe h δ (ρ s))
      ((-Complex.I) * (∑ μ : κ, ∑ σ : κ,
        coframe h μ H * lieStructConst h μ σ δ * coframe h σ (ρ t)) +
      (hbar : ℂ) * ∑ a : α, ∑ b : α, ∑ σ : κ,
        γ a b * physicalDissipatorKernel h L a b σ δ * coframe h σ (ρ t)) t := by
    simpa only [coframe_gklsFullGen hh hbar H γ L (ρ t) δ,
      mul_add, ← mul_assoc, mul_div_cancel₀ (-Complex.I) hhbarC] using hlin.const_mul (hbar : ℂ)
  have hdiv := hscaled.const_mul (hbar : ℂ)⁻¹
  have hcoef : (hbar : ℂ)⁻¹ * (-Complex.I) = -Complex.I / (hbar : ℂ) := by
    rw [mul_comm, ← div_eq_mul_inv]
  simpa only [mul_add, ← mul_assoc, inv_mul_cancel₀ hhbarC, one_mul, hcoef] using hdiv

/-- Universal trace constraint of the dissipative map: for all operators
$X, Y, Z \in M_d(\mathbb{C})$, $\mathrm{Tr}[\mathcal{D}(X, Y) Z] = 0$. -/
theorem trace_universalDissipator_eq_zero (X Y Z : Matrix ι ι ℂ) :
    (universalDissipator X Y Z).trace = 0 := by
  rw [universalDissipator_apply, Matrix.trace_sub, Matrix.trace_smul, opAnticomm_def,
    Matrix.trace_add, smul_eq_mul]
  have h1 : (X * Z * Y).trace = (Y * X * Z).trace := by
    rw [Matrix.trace_mul_cycle X Z Y, Matrix.mul_assoc]
  have h2 : (Z * (Y * X)).trace = (Y * X * Z).trace :=
    Matrix.trace_mul_comm Z (Y * X)
  rw [h1, h2]
  ring

/-- For every fixed pair of operators $X, Y \in M_d(\mathbb{C})$, the image of the universal
dissipative map $\mathcal{D}(X, Y)$ is contained in the traceless operator subspace. -/
theorem range_universalDissipator_le_tracelessSubmodule (X Y : Matrix ι ι ℂ) :
    LinearMap.range (universalDissipator X Y) ≤ Matrix.tracelessSubmodule ι := by
  rintro _ ⟨Z, rfl⟩
  rw [Matrix.mem_tracelessSubmodule]
  exact trace_universalDissipator_eq_zero X Y Z

/-- In an adapted Hermitian Hilbert–Schmidt basis, the $0$-th (identity) output component of the
universal dissipative tensor vanishes identically: $\mathcal{D}_{\mu\nu\sigma}{}^0 = 0$. -/
theorem universalDissipatorTensor_zero_top [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Zero κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsAdaptedHermitianHSBasis h) (μ ν σ : κ) :
    universalDissipatorTensor h μ ν σ 0 = 0 := by
  rw [universalDissipatorTensor_def, coframe_apply,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitianHSBasis.isHermitian 0),
    hh.zero_eq, Matrix.smul_mul, one_mul, Matrix.trace_smul, elementaryDissipator_def,
    trace_universalDissipator_eq_zero, smul_zero]

/-- In an adapted Hermitian Hilbert–Schmidt basis, the $0$-th output component of every physical
dissipative kernel vanishes: $\mathfrak{D}_{\alpha\beta\,\sigma}{}^0 = 0$. -/
theorem physicalDissipatorKernel_zero_top [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Zero κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsAdaptedHermitianHSBasis h) (L : α → Matrix ι ι ℂ)
    (a b : α) (σ : κ) :
    physicalDissipatorKernel h L a b σ 0 = 0 := by
  rw [physicalDissipatorKernel_def, coframe_apply,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitianHSBasis.isHermitian 0),
    hh.zero_eq, Matrix.smul_mul, one_mul, Matrix.trace_smul, physicalDissipatorBlock_def,
    trace_universalDissipator_eq_zero, smul_zero]

/-- Every physical dissipative block is traceless:
$\mathrm{Tr}[\mathfrak{D}_{\alpha\beta}(Z)] = 0$. -/
theorem trace_physicalDissipatorBlock_eq_zero (L : α → Matrix ι ι ℂ) (a b : α)
    (Z : Matrix ι ι ℂ) :
    (physicalDissipatorBlock L a b Z).trace = 0 := by
  rw [physicalDissipatorBlock_def]
  exact trace_universalDissipator_eq_zero (L a) (L b)ᴴ Z

/-- The full GKLS generator is traceless for every operator $Z \in M_d(\mathbb{C})$:
$\mathrm{Tr}[\mathcal{L}_{\mathrm{GKLS}}(Z)] = 0$. -/
theorem trace_gklsFullGen_eq_zero [Fintype α] (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    (gklsFullGen hbar H γ L Z).trace = 0 := by
  rw [gklsFullGen_apply, Matrix.trace_add, vonNeumannGen_apply, Matrix.trace_smul, opComm_def,
    Matrix.trace_sub, Matrix.trace_mul_comm H Z, sub_self, smul_zero, zero_add,
    gklsDissipator_apply, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.trace_smul, trace_physicalDissipatorBlock_eq_zero, smul_zero]

/-- An individual off-diagonal physical dissipative block $\mathfrak{D}_{\alpha\beta}$
($\alpha \neq \beta$) need not preserve Hermiticity: on $M_2(\mathbb{C})$ with $L_0 = E_{01}$ and
$L_1 = E_{00}$, $\mathfrak{D}_{01}(\mathbb{I}_2)$ has $(0, 1)$-entry $-1/2$ and
$(1, 0)$-entry $0$. -/
theorem exists_not_isHermitian_physicalDissipatorBlock :
    ∃ (L : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ¬ (physicalDissipatorBlock L 0 1 (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  refine ⟨![Matrix.single 0 1 1, Matrix.single 0 0 1], ?_⟩
  intro hherm
  have h01 := congrFun₂ hherm 0 1
  simp [physicalDissipatorBlock_apply, opAnticomm_def, Matrix.single, Matrix.mul_apply] at h01
  norm_num at h01

end UniversalDissipator

end Papers.arxiv_2607_04052

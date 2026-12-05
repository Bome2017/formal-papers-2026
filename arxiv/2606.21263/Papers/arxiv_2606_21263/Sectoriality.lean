module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.Operators

/-!
# $m$-Sectoriality, Compact Resolvent, and Discrete Spectrum of $\mathcal{H}(\alpha)$

This module formalizes Section 3 and proves Theorem 1 of Dmitry M. Polyakov,
*"Spectral asymptotics for two-term even-order differential operators with homogeneous delay"*
(`arXiv:2606.21263v1`):

* Sesquilinear form estimates for $\mathrm{Re}\,\mathfrak{h}^\alpha(u, u)$ and
  $\mathrm{Im}\,\mathfrak{h}^\alpha(u, u)$ (Equation `(3.1)`), coercivity of the
  shifted form norm against `formSobolevNormSq`, and inclusion of the numerical range in the sector
  `numericalRangeSector c₀` with vertex $-2c_0$ and semi-angle $\pi / 4$ (Equation `(3.2)`).
* Domain inclusion $\mathfrak{D}(\mathcal{A}) \subseteq \mathfrak{D}(\mathfrak{h}^\alpha)$,
  spectral integration by parts
  $\mathfrak{h}^\alpha(u, v) = (\mathcal{H}(\alpha) u, v)_{L^2(0, 1)}$,
  and the First Representation / 1D elliptic smoothness-improvement characterization
  $\widetilde{\mathcal{H}}(\alpha) = \mathcal{H}(\alpha)$ (`formRepresentedOp_eq_nonlocalDelayOp`,
  Equation `(3.3)`).
* Diagonal resolvent construction, norm bound
  $\|(\lambda I - \mathcal{A})^{-1}\| \le 1 / (-\mathrm{Re}\,\lambda)$
  for $\mathrm{Re}\,\lambda < 0$, and compactness of $(\lambda I - \mathcal{A})^{-1}$ for $k \ge 1$
  as the operator-norm limit of finite-rank spectral Riesz projections.
* Theorem 1: uniform resolvent half-plane $\mathrm{Re}\,\lambda \le \Lambda < -c_0$,
  Neumann-series resolvent representation and bound
  $\|(\lambda I - \mathcal{H}(\alpha))^{-1}\| \le 1 / (-\mathrm{Re}\,\lambda - c_0)$,
  $m$-sectoriality of $\mathcal{H}(\alpha)$, compact resolvent, and countable point spectrum
  accumulating only at infinity.
* Concrete $k = 1$ Dirichlet counterexample (`boundary_integration_by_parts_counterexample`)
  showing why essential boundary conditions of order $< k$ are required on the form domain
  $\mathfrak{D}(\mathfrak{h}^\alpha)$ for the integration-by-parts identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

/-! ### Section 1: Sesquilinear Form Estimates and Numerical Range Sector -/

/-- For $u \in \mathfrak{D}(\mathfrak{h}^\alpha)$, the real part of the quadratic form is
$\mathrm{Re}\,\mathfrak{h}^\alpha(u, u) = \|u^{(k)}\|_{L^2(0, 1)}^2 -
\mathrm{Re}\,\langle u, \mathcal{B}(\alpha) u \rangle$. -/
theorem delaySesquilinearForm_diag_re_eq (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ)
    (u : formDomain bc k) :
    (delaySesquilinearForm bc k V α u u).re =
      ‖formDerivMap bc k u‖ ^ 2 -
        (⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ).re := by
  rw [delaySesquilinearForm_def, Complex.sub_re]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (formDerivMap bc k u)

/-- For $u \in \mathfrak{D}(\mathfrak{h}^\alpha)$, the imaginary part of the quadratic form is
$\mathrm{Im}\,\mathfrak{h}^\alpha(u, u) =
-\mathrm{Im}\,\langle u, \mathcal{B}(\alpha) u \rangle$. -/
theorem delaySesquilinearForm_diag_im_eq (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ)
    (u : formDomain bc k) :
    (delaySesquilinearForm bc k V α u u).im =
      -(⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ).im := by
  rw [delaySesquilinearForm_def, Complex.sub_im]
  have h : (⟪formDerivMap bc k u, formDerivMap bc k u⟫_ℂ).im = 0 :=
    inner_self_im (𝕜 := ℂ) (formDerivMap bc k u)
  rw [h, zero_sub]

/-- Under the potential bound $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$, the perturbation
pairing satisfies $|\langle v, \mathcal{B}(\alpha) u \rangle| \le c_0 \|u\|_{L^2} \|v\|_{L^2}$
(Section 3, lines 365–371). -/
theorem norm_inner_perturbationOp_le {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u v : L2UnitInterval) :
    ‖⟪v, perturbationOp V α u⟫_ℂ‖ ≤ c₀ * ‖u‖ * ‖v‖ := by
  calc ‖⟪v, perturbationOp V α u⟫_ℂ‖
      ≤ ‖v‖ * ‖perturbationOp V α u‖ := norm_inner_le_norm v (perturbationOp V α u)
    _ ≤ ‖v‖ * (c₀ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_perturbationOp_apply_le hα hV u) (norm_nonneg v)
    _ = c₀ * ‖u‖ * ‖v‖ := by ring

/-- Equation `(3.1)` (part 1): lower bound on
$\mathrm{Re}\,\mathfrak{h}^\alpha(u, u)$ in terms of $\|u^{(k)}\|_{L^2(0, 1)}^2$ and
$\|u\|_{L^2(0, 1)}^2$. -/
theorem delaySesquilinearForm_re_ge (bc : BoundaryType) (k : ℕ) {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u : formDomain bc k) :
    ‖formDerivMap bc k u‖ ^ 2 - c₀ * ‖(u : L2UnitInterval)‖ ^ 2 ≤
      (delaySesquilinearForm bc k V α u u).re := by
  rw [delaySesquilinearForm_diag_re_eq]
  have hcs := norm_inner_perturbationOp_le hα hV (u : L2UnitInterval) (u : L2UnitInterval)
  have hre : (⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ).re ≤
      c₀ * ‖(u : L2UnitInterval)‖ ^ 2 := by
    calc (⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ).re
        ≤ |(⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ).re| :=
          le_abs_self _
      _ ≤ ‖⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ c₀ * ‖(u : L2UnitInterval)‖ * ‖(u : L2UnitInterval)‖ := hcs
      _ = c₀ * ‖(u : L2UnitInterval)‖ ^ 2 := by ring
  linarith

/-- Lower bound $\mathrm{Re}\,\mathfrak{h}^\alpha(u, u) \ge -c_0 \|u\|_{L^2(0, 1)}^2$ for all
$u \in \mathfrak{D}(\mathfrak{h}^\alpha)$. -/
theorem delaySesquilinearForm_re_ge_neg (bc : BoundaryType) (k : ℕ) {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u : formDomain bc k) :
    -c₀ * ‖(u : L2UnitInterval)‖ ^ 2 ≤ (delaySesquilinearForm bc k V α u u).re := by
  have h1 := delaySesquilinearForm_re_ge bc k hα hV u
  have h2 : 0 ≤ ‖formDerivMap bc k u‖ ^ 2 := sq_nonneg _
  linarith

/-- Equation `(3.1)` (part 2): upper bound
$|\mathrm{Im}\,\mathfrak{h}^\alpha(u, u)| \le c_0 \|u\|_{L^2(0, 1)}^2$. -/
theorem delaySesquilinearForm_im_abs_le (bc : BoundaryType) (k : ℕ) {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u : formDomain bc k) :
    |(delaySesquilinearForm bc k V α u u).im| ≤ c₀ * ‖(u : L2UnitInterval)‖ ^ 2 := by
  rw [delaySesquilinearForm_diag_im_eq, abs_neg]
  have hcs := norm_inner_perturbationOp_le hα hV (u : L2UnitInterval) (u : L2UnitInterval)
  calc |(⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ).im|
      ≤ ‖⟪(u : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ‖ :=
        Complex.abs_im_le_norm _
    _ ≤ c₀ * ‖(u : L2UnitInterval)‖ * ‖(u : L2UnitInterval)‖ := hcs
    _ = c₀ * ‖(u : L2UnitInterval)‖ ^ 2 := by ring

/-- Coercivity of the shifted sesquilinear form norm against `formSobolevNormSq`
(Equation `(3.1)`, lines 374–378 with $c_1 = c_0 + 1$). -/
theorem delaySesquilinearForm_re_add_ge_formSobolevNormSq (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u : formDomain bc k) :
    formSobolevNormSq bc k u ≤
      (delaySesquilinearForm bc k V α u u).re + (c₀ + 1) * ‖(u : L2UnitInterval)‖ ^ 2 := by
  rw [formSobolevNormSq_def]
  have h := delaySesquilinearForm_re_ge bc k hα hV u
  linarith

/-- Equation `(3.1)` (line 375) with the $1/2$ factor on $\|u\|_{W_2^k(0, 1)}^2$
and $c_1 = c_0 + 1$. -/
theorem delaySesquilinearForm_re_add_ge_half_formSobolevNormSq (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u : formDomain bc k) :
    (1 / 2 : ℝ) * formSobolevNormSq bc k u ≤
      (delaySesquilinearForm bc k V α u u).re + (c₀ + 1) * ‖(u : L2UnitInterval)‖ ^ 2 := by
  have h1 := delaySesquilinearForm_re_add_ge_formSobolevNormSq bc k hα hV u
  have h2 : 0 ≤ formSobolevNormSq bc k u := by
    rw [formSobolevNormSq_def]
    positivity
  linarith

/-- The sector $\{z \in \mathbb{C} : |\mathrm{Im}\,z| \le \mathrm{Re}\,z + 2c_0\}$ with vertex
$\gamma = -2c_0$ and semi-angle $\theta = \pi / 4$ containing the numerical range of
$\mathfrak{h}^\alpha$ (Equation `(3.2)`, line 388). -/
def numericalRangeSector (c₀ : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| ≤ z.re + 2 * c₀}

theorem numericalRangeSector_def (c₀ : ℝ) :
    numericalRangeSector c₀ = {z : ℂ | |z.im| ≤ z.re + 2 * c₀} := by rfl

@[simp] theorem mem_numericalRangeSector_iff (c₀ : ℝ) (z : ℂ) :
    z ∈ numericalRangeSector c₀ ↔ |z.im| ≤ z.re + 2 * c₀ := by rfl

/-- Equation `(3.2)` (lines 387–391): for every unit vector
$u \in \mathfrak{D}(\mathfrak{h}^\alpha)$ with $\|u\|_{L^2(0, 1)} = 1$, the form value
$\mathfrak{h}^\alpha(u, u)$ lies in `numericalRangeSector c₀`. -/
theorem delaySesquilinearForm_mem_numericalRangeSector (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    (u : formDomain bc k) (hu : ‖(u : L2UnitInterval)‖ = 1) :
    delaySesquilinearForm bc k V α u u ∈ numericalRangeSector c₀ := by
  rw [mem_numericalRangeSector_iff]
  have him := delaySesquilinearForm_im_abs_le bc k hα hV u
  have hre := delaySesquilinearForm_re_ge_neg bc k hα hV u
  rw [hu, one_pow, mul_one] at him hre
  linarith

/-- Closedness of the form domain $\mathfrak{D}(\mathfrak{h}^\alpha)$ with respect to the graph
norm of `formDerivMap` (hence closedness of the sectorial form $\mathfrak{h}^\alpha$): if
$u_n \to u$ and $u_n^{(k)} \to w$ in $L^2(0, 1)$, then $u \in \mathfrak{D}(\mathfrak{h}^\alpha)$
and $u^{(k)} = w$. -/
theorem isClosed_formDomain (bc : BoundaryType) (k : ℕ) {u_seq : ℕ → formDomain bc k}
    {u w : L2UnitInterval}
    (hu : Filter.Tendsto (fun n ↦ (u_seq n : L2UnitInterval)) Filter.atTop (𝓝 u))
    (hw : Filter.Tendsto (fun n ↦ formDerivMap bc k (u_seq n)) Filter.atTop (𝓝 w)) :
    ∃ hu_mem : u ∈ formDomain bc k, formDerivMap bc k ⟨u, hu_mem⟩ = w := by
  have h_inner : ∀ m : ℕ,
      ⟪modeEigenLp bc m, w⟫_ℂ =
        ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := fun m ↦ by
    have hw_m : Filter.Tendsto (fun n ↦ ⟪modeEigenLp bc m, formDerivMap bc k (u_seq n)⟫_ℂ)
        Filter.atTop (𝓝 ⟪modeEigenLp bc m, w⟫_ℂ) :=
      ((innerSL ℂ (modeEigenLp bc m)).continuous.tendsto w).comp hw
    have hu_m : Filter.Tendsto
        (fun n ↦ ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) *
          ⟪modeEigenLp bc m, (u_seq n : L2UnitInterval)⟫_ℂ)
        Filter.atTop
        (𝓝 (((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ)) :=
      (((innerSL ℂ (modeEigenLp bc m)).continuous.tendsto u).comp hu).const_mul _
    have hseq : (fun n ↦ ⟪modeEigenLp bc m, formDerivMap bc k (u_seq n)⟫_ℂ) =
        (fun n ↦ ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) *
          ⟪modeEigenLp bc m, (u_seq n : L2UnitInterval)⟫_ℂ) :=
      funext fun n ↦ inner_modeEigenLp_formDerivMap bc k (u_seq n) m
    rw [hseq] at hw_m
    exact tendsto_nhds_unique hw_m hu_m
  have hu_mem : u ∈ formDomain bc k := (mem_formDomain_iff bc k u).mpr ⟨w, h_inner⟩
  refine ⟨hu_mem, (eigenHilbertBasis bc).repr.injective ?_⟩
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_formDerivMap, h_inner m]

/-! ### Section 2: First Representation Theorem and Smoothness Improvement -/

/-- The unperturbed eigenvalue $\mu_n = (\pi n)^{2k}$ equals $((\pi n)^k)^2$. -/
theorem unperturbedEigenvalue_eq_sq_pow (k n : ℕ) :
    unperturbedEigenvalue k n = ((Real.pi * (n : ℝ)) ^ k) ^ 2 := by
  rw [unperturbedEigenvalue_def, mul_comm 2 k, pow_mul]

/-- The $m$-th mode eigenvalue equals $((\pi \cdot \mathrm{idx}(m))^k)^2$. -/
theorem modeEigenvalue_eq_sq_pow (bc : BoundaryType) (k m : ℕ) :
    modeEigenvalue bc k m = ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k) ^ 2 := by
  rw [modeEigenvalue_def]
  exact unperturbedEigenvalue_eq_sq_pow k (modeNatIndex bc m)

theorem mem_unperturbedOp_domain_iff (bc : BoundaryType) (k : ℕ) (u : L2UnitInterval) :
    u ∈ (unperturbedOp bc k).domain ↔ u ∈ unperturbedOpDomain bc k := by
  rw [unperturbedOp_domain]

theorem mem_nonlocalDelayOp_domain_iff (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ)
    (u : L2UnitInterval) :
    u ∈ (nonlocalDelayOp bc k V α).domain ↔ u ∈ unperturbedOpDomain bc k := by
  rw [nonlocalDelayOp_domain]

private lemma coe_pi_mul_modeNatIndex_pow (bc : BoundaryType) (k m : ℕ) :
    ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) =
      (((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℝ) : ℂ) := by
  push_cast
  rfl

/-- The operator domain $\mathfrak{D}(\mathcal{A})$ is contained in the form domain
$\mathfrak{D}(\mathfrak{h}^\alpha)$ (Section 3, line 404). -/
theorem unperturbedOpDomain_le_formDomain (bc : BoundaryType) (k : ℕ) :
    unperturbedOpDomain bc k ≤ formDomain bc k := by
  intro u hu
  rw [mem_unperturbedOpDomain_iff] at hu
  rcases hu with ⟨w, hw⟩
  rw [mem_formDomain_iff]
  let b := eigenHilbertBasis bc
  let c : ℕ → ℂ := fun m ↦
    ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ
  have hmem : Memℓp c 2 := by
    refine Memℓp.mono' (lp.memℓp (b.repr (u + w))) fun m ↦ ?_
    let r : ℝ := (Real.pi * (modeNatIndex bc m : ℝ)) ^ k
    have hr_nonneg : 0 ≤ r := by
      have : 0 ≤ Real.pi * (modeNatIndex bc m : ℝ) := by positivity
      exact pow_nonneg this k
    have hr_le : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    have hrepr : b.repr (u + w) m = ((1 + r ^ 2 : ℝ) : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := by
      rw [eigenHilbertBasis_repr_apply, inner_add_right, hw m, modeEigenvalue_eq_sq_pow]
      dsimp only [r]
      push_cast
      ring
    have hc_eq : c m = (r : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := by
      dsimp only [c, r]
      rw [coe_pi_mul_modeNatIndex_pow]
    have hc_norm : ‖c m‖ = r * ‖⟪modeEigenLp bc m, u⟫_ℂ‖ := by
      rw [hc_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    have hrepr_norm : ‖b.repr (u + w) m‖ = (1 + r ^ 2) * ‖⟪modeEigenLp bc m, u⟫_ℂ‖ := by
      rw [hrepr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 + r ^ 2)]
    rw [hc_norm, hrepr_norm]
    exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
  refine ⟨b.repr.symm ⟨c, hmem⟩, fun m ↦ ?_⟩
  rw [← eigenHilbertBasis_repr_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Fourier coefficients of `formDerivMap` on an element of `unperturbedOpDomain`. -/
theorem inner_modeEigenLp_formDerivMap_of_mem_unperturbedOpDomain (bc : BoundaryType) (k : ℕ)
    {u : L2UnitInterval} (hu : u ∈ unperturbedOpDomain bc k) (m : ℕ) :
    ⟪modeEigenLp bc m, formDerivMap bc k ⟨u, unperturbedOpDomain_le_formDomain bc k hu⟩⟫_ℂ =
      ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ :=
  inner_modeEigenLp_formDerivMap bc k ⟨u, unperturbedOpDomain_le_formDomain bc k hu⟩ m

/-- Spectral integration-by-parts identity $(u^{(k)}, v^{(k)})_{L^2(0, 1)} =
(\mathcal{A} u, v)_{L^2(0, 1)}$ for $u \in \mathfrak{D}(\mathcal{A})$ and
$v \in \mathfrak{D}(\mathfrak{h}^\alpha)$. -/
theorem inner_formDerivMap_eq_inner_unperturbedOp (bc : BoundaryType) (k : ℕ)
    {u : L2UnitInterval} (hu : u ∈ unperturbedOpDomain bc k) (v : formDomain bc k) :
    ⟪formDerivMap bc k v,
      formDerivMap bc k ⟨u, unperturbedOpDomain_le_formDomain bc k hu⟩⟫_ℂ =
      ⟪(v : L2UnitInterval),
        unperturbedOp bc k ⟨u, (mem_unperturbedOp_domain_iff bc k u).mpr hu⟩⟫_ℂ := by
  let b := eigenHilbertBasis bc
  have h1 := LinearIsometryEquiv.inner_map_map b.repr (formDerivMap bc k v)
    (formDerivMap bc k ⟨u, unperturbedOpDomain_le_formDomain bc k hu⟩)
  have h2 := LinearIsometryEquiv.inner_map_map b.repr (v : L2UnitInterval)
    (unperturbedOp bc k ⟨u, (mem_unperturbedOp_domain_iff bc k u).mpr hu⟩)
  rw [← h1, ← h2, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply,
    eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_formDerivMap, inner_modeEigenLp_formDerivMap,
    inner_modeEigenLp_unperturbedOp, modeEigenvalue_eq_sq_pow,
    coe_pi_mul_modeNatIndex_pow, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- Identity $(\mathcal{H}(\alpha) u, v)_{L^2(0, 1)} = \mathfrak{h}^\alpha(u, v)$ for
$u \in \mathfrak{D}(\mathcal{H}(\alpha))$ and $v \in \mathfrak{D}(\mathfrak{h}^\alpha)$
(Section 3, lines 399–403). -/
theorem delaySesquilinearForm_eq_inner_nonlocalDelayOp (bc : BoundaryType) (k : ℕ)
    (V : ℝ → ℂ) (α : ℝ) {u : L2UnitInterval} (hu : u ∈ unperturbedOpDomain bc k)
    (v : formDomain bc k) :
    delaySesquilinearForm bc k V α ⟨u, unperturbedOpDomain_le_formDomain bc k hu⟩ v =
      ⟪(v : L2UnitInterval),
        nonlocalDelayOp bc k V α ⟨u, (mem_nonlocalDelayOp_domain_iff bc k V α u).mpr hu⟩⟫_ℂ := by
  rw [delaySesquilinearForm_def, nonlocalDelayOp_apply, inner_sub_right,
    inner_formDerivMap_eq_inner_unperturbedOp bc k hu v]

/-- Each basis eigenfunction $e_m$ belongs to $\mathfrak{D}(\mathfrak{h}^\alpha)$. -/
theorem modeEigenLp_mem_formDomain (bc : BoundaryType) (k m : ℕ) :
    modeEigenLp bc m ∈ formDomain bc k :=
  unperturbedOpDomain_le_formDomain bc k (modeEigenLp_mem_unperturbedOpDomain bc k m)

/-- The spectral $k$-th derivative map `formDerivMap` acts on $e_m$ by multiplication by
$(\pi \cdot \mathrm{idx}(m))^k$. -/
theorem formDerivMap_modeEigenLp (bc : BoundaryType) (k m : ℕ) :
    formDerivMap bc k ⟨modeEigenLp bc m, modeEigenLp_mem_formDomain bc k m⟩ =
      ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) • modeEigenLp bc m := by
  refine (eigenHilbertBasis bc).repr.injective ?_
  ext n
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_formDerivMap, inner_smul_right]
  by_cases hnm : n = m
  · subst hnm; rfl
  · rw [inner_modeEigenLp_of_ne bc hnm, mul_zero, mul_zero]

/-- Kato's First Representation Theorem and 1D elliptic smoothness improvement
$\widetilde{\mathcal{H}}(\alpha) = \mathcal{H}(\alpha)$ (Equation `(3.3)`,
lines 409–446): for $u \in \mathfrak{D}(\mathfrak{h}^\alpha)$ and $f \in L^2(0, 1)$,
$\mathfrak{h}^\alpha(u, v) = (f, v)_{L^2(0, 1)}$ holds for all
$v \in \mathfrak{D}(\mathfrak{h}^\alpha)$ if and only if
$u \in \mathfrak{D}(\mathcal{H}(\alpha))$ and $\mathcal{H}(\alpha) u = f$. -/
theorem formRepresentedOp_eq_nonlocalDelayOp (bc : BoundaryType) (k : ℕ)
    (V : ℝ → ℂ) (α : ℝ) (u : formDomain bc k) (f : L2UnitInterval) :
    (∀ v : formDomain bc k,
      delaySesquilinearForm bc k V α u v = ⟪(v : L2UnitInterval), f⟫_ℂ) ↔
      ∃ hu : (u : L2UnitInterval) ∈ (nonlocalDelayOp bc k V α).domain,
        nonlocalDelayOp bc k V α ⟨(u : L2UnitInterval), hu⟩ = f := by
  constructor
  · intro hform
    have hu_eq : ∀ m : ℕ,
        ⟪modeEigenLp bc m, f + perturbationOp V α (u : L2UnitInterval)⟫_ℂ =
          (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, (u : L2UnitInterval)⟫_ℂ := fun m ↦ by
      have hm := hform ⟨modeEigenLp bc m, modeEigenLp_mem_formDomain bc k m⟩
      rw [delaySesquilinearForm_def, formDerivMap_modeEigenLp, inner_smul_left,
        coe_pi_mul_modeNatIndex_pow, Complex.conj_ofReal, inner_modeEigenLp_formDerivMap,
        coe_pi_mul_modeNatIndex_pow, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
        ← modeEigenvalue_eq_sq_pow] at hm
      rw [inner_add_right, ← hm]
      ring
    have hu_dom : (u : L2UnitInterval) ∈ unperturbedOpDomain bc k :=
      (mem_unperturbedOpDomain_iff bc k _).mpr
        ⟨f + perturbationOp V α (u : L2UnitInterval), hu_eq⟩
    have hu_H : (u : L2UnitInterval) ∈ (nonlocalDelayOp bc k V α).domain :=
      (mem_nonlocalDelayOp_domain_iff bc k V α _).mpr hu_dom
    refine ⟨hu_H, ?_⟩
    rw [nonlocalDelayOp_apply]
    have hA : unperturbedOp bc k ⟨(u : L2UnitInterval),
        (mem_unperturbedOp_domain_iff bc k _).mpr hu_dom⟩ =
        f + perturbationOp V α (u : L2UnitInterval) :=
      (unperturbedOp_eq_iff bc k _ _).mpr hu_eq
    rw [hA, add_sub_cancel_right]
  · rintro ⟨hu, rfl⟩ v
    have hu_dom : (u : L2UnitInterval) ∈ unperturbedOpDomain bc k :=
      (mem_nonlocalDelayOp_domain_iff bc k V α _).mp hu
    convert delaySesquilinearForm_eq_inner_nonlocalDelayOp bc k V α hu_dom v

/-! ### Section 3: Diagonal Multipliers, Unperturbed Resolvent, and Compactness -/

/-- Each rank-one spectral Riesz projection $\mathcal{P}_m$ is a compact operator on
$L^2(0, 1)$. -/
theorem isCompactOperator_rieszProj (bc : BoundaryType) (m : ℕ) :
    IsCompactOperator (rieszProj bc m) := by
  have h1 : IsCompactOperator
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (modeEigenLp bc m)) :=
    isCompactOperator_of_locallyCompactSpace_rng _
  have h2 := h1.comp_clm (innerSL ℂ (modeEigenLp bc m))
  have heq : ⇑(rieszProj bc m) =
      ⇑(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (modeEigenLp bc m)) ∘
        ⇑(innerSL ℂ (modeEigenLp bc m)) := by
    ext x
    simp
  rwa [heq]

/-- Every finite linear combination of rank-one Riesz projections is a compact operator. -/
theorem isCompactOperator_sum_smul_rieszProj (bc : BoundaryType) (c : ℕ → ℂ) (N : ℕ) :
    IsCompactOperator
      ((∑ m ∈ Finset.range N, c m • rieszProj bc m : L2UnitInterval →L[ℂ] L2UnitInterval)) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact isCompactOperator_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((isCompactOperator_rieszProj bc N).smul (c N))

/-- Each finite-rank truncated spectral projection $\mathcal{P}_{(l)} = \sum_{m < l} \mathcal{P}_m$
is a compact operator. -/
theorem isCompactOperator_truncatedRieszProj (bc : BoundaryType) (l : ℕ) :
    IsCompactOperator (truncatedRieszProj bc l) := by
  have h : truncatedRieszProj bc l = ∑ m ∈ Finset.range l, (1 : ℂ) • rieszProj bc m := by
    rw [truncatedRieszProj_def]
    simp
  rw [h]
  exact isCompactOperator_sum_smul_rieszProj bc (fun _ ↦ 1) l

private lemma memℓp_mul_of_norm_le (bc : BoundaryType) {c : ℕ → ℂ} {B : ℝ}
    (hc : ∀ m : ℕ, ‖c m‖ ≤ B) (y : L2UnitInterval) :
    Memℓp (fun m : ℕ ↦ c m * (eigenHilbertBasis bc).repr y m) 2 := by
  let b := eigenHilbertBasis bc
  refine Memℓp.mono' (lp.memℓp ((B : ℂ) • b.repr y)) fun m ↦ ?_
  have hB : 0 ≤ B := (norm_nonneg (c 0)).trans (hc 0)
  change ‖c m * b.repr y m‖ ≤ ‖(B : ℂ) * b.repr y m‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hc m) (norm_nonneg _)

private def diagMultiplierLinear (bc : BoundaryType) (c : ℕ → ℂ) (B : ℝ)
    (hc : ∀ m : ℕ, ‖c m‖ ≤ B) : L2UnitInterval →ₗ[ℂ] L2UnitInterval where
  toFun y := (eigenHilbertBasis bc).repr.symm
    ⟨fun m ↦ c m * (eigenHilbertBasis bc).repr y m, memℓp_mul_of_norm_le bc hc y⟩
  map_add' y₁ y₂ := by
    refine (eigenHilbertBasis bc).repr.injective ?_
    ext m
    simp only [map_add, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' a y := by
    refine (eigenHilbertBasis bc).repr.injective ?_
    ext m
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma norm_diagMultiplierLinear_le (bc : BoundaryType) (c : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ m : ℕ, ‖c m‖ ≤ B) (y : L2UnitInterval) :
    ‖diagMultiplierLinear bc c B hc y‖ ≤ B * ‖y‖ := by
  let b := eigenHilbertBasis bc
  change ‖b.repr.symm ⟨fun m ↦ c m * b.repr y m, memℓp_mul_of_norm_le bc hc y⟩‖ ≤ B * ‖y‖
  rw [LinearIsometryEquiv.norm_map]
  have hle : ‖(⟨fun m ↦ c m * b.repr y m, memℓp_mul_of_norm_le bc hc y⟩ :
      lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖(B : ℂ) • b.repr y‖ := by
    refine lp.norm_mono (by norm_num) fun m ↦ ?_
    change ‖c m * b.repr y m‖ ≤ ‖(B : ℂ) * b.repr y m‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hc m) (norm_nonneg _)
  calc ‖(⟨fun m ↦ c m * b.repr y m, memℓp_mul_of_norm_le bc hc y⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖
      ≤ ‖(B : ℂ) • b.repr y‖ := hle
    _ = ‖(B : ℂ)‖ * ‖b.repr y‖ := norm_smul (B : ℂ) (b.repr y)
    _ = B * ‖y‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB,
          LinearIsometryEquiv.norm_map]

/-- Bounded diagonal multiplier operator on $L^2(0, 1)$ multiplying the $m$-th mode $e_m$ by
$c_m$ when $\|c_m\| \le B$ for all $m \in \mathbb{N}$. -/
def diagMultiplierCLM (bc : BoundaryType) (c : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ m : ℕ, ‖c m‖ ≤ B) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  LinearMap.mkContinuous (diagMultiplierLinear bc c B hc) B
    (norm_diagMultiplierLinear_le bc c B hB hc)

theorem inner_modeEigenLp_diagMultiplierCLM (bc : BoundaryType) (c : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ m : ℕ, ‖c m‖ ≤ B) (y : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, diagMultiplierCLM bc c B hB hc y⟫_ℂ =
      c m * ⟪modeEigenLp bc m, y⟫_ℂ := by
  rw [← eigenHilbertBasis_repr_apply, ← eigenHilbertBasis_repr_apply]
  change (eigenHilbertBasis bc).repr (diagMultiplierLinear bc c B hc y) m = _
  dsimp [diagMultiplierLinear]
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem norm_diagMultiplierCLM_le (bc : BoundaryType) (c : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ m : ℕ, ‖c m‖ ≤ B) :
    ‖diagMultiplierCLM bc c B hB hc‖ ≤ B :=
  LinearMap.mkContinuous_norm_le (diagMultiplierLinear bc c B hc) hB
    (norm_diagMultiplierLinear_le bc c B hB hc)

private lemma inner_modeEigenLp_sum_smul_rieszProj (bc : BoundaryType) (c : ℕ → ℂ)
    (N : ℕ) (y : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, (∑ n ∈ Finset.range N, c n • rieszProj bc n) y⟫_ℂ =
      (if m < N then c m else 0) * ⟪modeEigenLp bc m, y⟫_ℂ := by
  rw [sum_apply, inner_sum]
  have hterm : ∀ n ∈ Finset.range N,
      ⟪modeEigenLp bc m, (c n • rieszProj bc n) y⟫_ℂ =
        if m = n then c m * ⟪modeEigenLp bc m, y⟫_ℂ else 0 := by
    intro n _
    rw [smul_apply, rieszProj_apply, inner_smul_right, inner_smul_right]
    by_cases hmn : m = n
    · subst hmn
      rw [inner_modeEigenLp_self, mul_one]
      simp
    · rw [inner_modeEigenLp_of_ne bc hmn, mul_zero, mul_zero]
      simp [hmn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hm : m < N <;> simp [hm]

private lemma norm_diagMultiplierCLM_sub_sum_le (bc : BoundaryType) (c : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ m : ℕ, ‖c m‖ ≤ B) (N : ℕ) {B_N : ℝ} (hBN : 0 ≤ B_N)
    (hcN : ∀ m : ℕ, N ≤ m → ‖c m‖ ≤ B_N) :
    ‖diagMultiplierCLM bc c B hB hc - ∑ n ∈ Finset.range N, c n • rieszProj bc n‖ ≤ B_N := by
  refine ContinuousLinearMap.opNorm_le_bound _ hBN fun y ↦ ?_
  let b := eigenHilbertBasis bc
  let T := diagMultiplierCLM bc c B hB hc - ∑ n ∈ Finset.range N, c n • rieszProj bc n
  rw [← LinearIsometryEquiv.norm_map b.repr (T y)]
  have hle : ‖b.repr (T y)‖ ≤ ‖(B_N : ℂ) • b.repr y‖ := by
    refine lp.norm_mono (by norm_num) fun m ↦ ?_
    have hcoeff : b.repr (T y) m =
        (if m < N then 0 else c m) * b.repr y m := by
      rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
        sub_apply, inner_sub_right,
        inner_modeEigenLp_diagMultiplierCLM, inner_modeEigenLp_sum_smul_rieszProj]
      by_cases hm : m < N <;> simp [hm]
    rw [hcoeff]
    change ‖(if m < N then 0 else c m) * b.repr y m‖ ≤ ‖(B_N : ℂ) * b.repr y m‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBN]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hm : m < N
    · simp [hm, hBN]
    · simp [hm, hcN m (not_lt.mp hm)]
  calc ‖b.repr (T y)‖
      ≤ ‖(B_N : ℂ) • b.repr y‖ := hle
    _ = ‖(B_N : ℂ)‖ * ‖b.repr y‖ := norm_smul (B_N : ℂ) (b.repr y)
    _ = B_N * ‖y‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBN,
          LinearIsometryEquiv.norm_map]

private lemma sub_modeEigenvalue_ne_zero_of_re_lt_zero (bc : BoundaryType) (k m : ℕ)
    {z : ℂ} (hz : z.re < 0) :
    z - (modeEigenvalue bc k m : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hpos := modeEigenvalue_nonneg bc k m
  linarith

theorem norm_inv_sub_modeEigenvalue_le (bc : BoundaryType) (k m : ℕ)
    {z : ℂ} (hz : z.re < 0) :
    ‖(z - (modeEigenvalue bc k m : ℂ))⁻¹‖ ≤ 1 / (-z.re) := by
  rw [norm_inv, one_div]
  refine inv_anti₀ (neg_pos.mpr hz) ?_
  have hpos := modeEigenvalue_nonneg bc k m
  calc -z.re
      ≤ modeEigenvalue bc k m - z.re := by linarith
    _ = -(z - (modeEigenvalue bc k m : ℂ)).re := by
        simp only [Complex.sub_re, Complex.ofReal_re]
        ring
    _ ≤ |(z - (modeEigenvalue bc k m : ℂ)).re| := neg_le_abs _
    _ ≤ ‖z - (modeEigenvalue bc k m : ℂ)‖ := Complex.abs_re_le_norm _

/-- Every $\lambda \in \mathbb{C}$ in the open left half-plane $\mathrm{Re}\,\lambda < 0$ has an
explicit diagonal resolvent for the unperturbed operator $\mathcal{A}$. -/
theorem isResolventAt_unperturbedOp_of_re_lt_zero (bc : BoundaryType) (k : ℕ)
    {z : ℂ} (hz : z.re < 0) :
    LinearPMap.IsResolventAt (unperturbedOp bc k) z
      (diagMultiplierCLM bc (fun m ↦ (z - (modeEigenvalue bc k m : ℂ))⁻¹)
        (1 / (-z.re)) (one_div_nonneg.mpr (neg_nonneg.mpr hz.le))
        (fun m ↦ norm_inv_sub_modeEigenvalue_le bc k m hz)) := by
  have hz_nonneg : 0 ≤ 1 / (-z.re) := one_div_nonneg.mpr (neg_nonneg.mpr hz.le)
  let R := diagMultiplierCLM bc (fun m ↦ (z - (modeEigenvalue bc k m : ℂ))⁻¹)
    (1 / (-z.re)) hz_nonneg (fun m ↦ norm_inv_sub_modeEigenvalue_le bc k m hz)
  have hR_inner : ∀ (y : L2UnitInterval) (m : ℕ),
      ⟪modeEigenLp bc m, R y⟫_ℂ =
        (z - (modeEigenvalue bc k m : ℂ))⁻¹ * ⟪modeEigenLp bc m, y⟫_ℂ :=
    fun y m ↦ inner_modeEigenLp_diagMultiplierCLM bc _ _ _ _ y m
  have hR_eq : ∀ (y : L2UnitInterval) (m : ℕ),
      ⟪modeEigenLp bc m, z • R y - y⟫_ℂ =
        (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, R y⟫_ℂ := fun y m ↦ by
    rw [inner_sub_right, inner_smul_right, hR_inner y m]
    have hne := sub_modeEigenvalue_ne_zero_of_re_lt_zero bc k m hz
    calc z * ((z - (modeEigenvalue bc k m : ℂ))⁻¹ * ⟪modeEigenLp bc m, y⟫_ℂ) -
          ⟪modeEigenLp bc m, y⟫_ℂ
        = z * ((z - (modeEigenvalue bc k m : ℂ))⁻¹ * ⟪modeEigenLp bc m, y⟫_ℂ) -
            ((z - (modeEigenvalue bc k m : ℂ)) * (z - (modeEigenvalue bc k m : ℂ))⁻¹) *
              ⟪modeEigenLp bc m, y⟫_ℂ := by
          rw [mul_inv_cancel₀ hne, one_mul]
      _ = (modeEigenvalue bc k m : ℂ) *
            ((z - (modeEigenvalue bc k m : ℂ))⁻¹ * ⟪modeEigenLp bc m, y⟫_ℂ) := by ring
  have hmem : ∀ y : L2UnitInterval, R y ∈ (unperturbedOp bc k).domain := fun y ↦ by
    rw [unperturbedOp_domain, mem_unperturbedOpDomain_iff]
    exact ⟨z • R y - y, hR_eq y⟩
  refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hA : unperturbedOp bc k ⟨R y, hmem y⟩ = z • R y - y :=
      (unperturbedOp_eq_iff bc k ⟨R y, hmem y⟩ (z • R y - y)).mpr (hR_eq y)
    rw [hA, sub_sub_cancel]
  · refine (eigenHilbertBasis bc).repr.injective ?_
    ext m
    rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply, hR_inner,
      inner_sub_right, inner_smul_right, inner_modeEigenLp_unperturbedOp]
    have hne := sub_modeEigenvalue_ne_zero_of_re_lt_zero bc k m hz
    calc (z - (modeEigenvalue bc k m : ℂ))⁻¹ *
          (z * ⟪modeEigenLp bc m, (x : L2UnitInterval)⟫_ℂ -
            (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, (x : L2UnitInterval)⟫_ℂ)
        = ((z - (modeEigenvalue bc k m : ℂ))⁻¹ * (z - (modeEigenvalue bc k m : ℂ))) *
            ⟪modeEigenLp bc m, (x : L2UnitInterval)⟫_ℂ := by ring
      _ = ⟪modeEigenLp bc m, (x : L2UnitInterval)⟫_ℂ := by
          rw [inv_mul_cancel₀ hne, one_mul]

/-- The open left half-plane $\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda < 0\}$ is contained in
the resolvent set of $\mathcal{A}$. -/
theorem mem_resolventSet_unperturbedOp_of_re_lt_zero (bc : BoundaryType) (k : ℕ)
    {z : ℂ} (hz : z.re < 0) :
    z ∈ (unperturbedOp bc k).resolventSet :=
  (isResolventAt_unperturbedOp_of_re_lt_zero bc k hz).mem_resolventSet

/-- Diagonal action of $(\lambda I - \mathcal{A})^{-1}$ on the eigenbasis $\{e_m\}$ for
$\mathrm{Re}\,\lambda < 0$. -/
theorem inner_modeEigenLp_resolvent_unperturbedOp (bc : BoundaryType) (k : ℕ)
    {z : ℂ} (hz : z.re < 0) (y : L2UnitInterval) (m : ℕ) :
    ⟪modeEigenLp bc m, (unperturbedOp bc k).resolvent z y⟫_ℂ =
      (z - (modeEigenvalue bc k m : ℂ))⁻¹ * ⟪modeEigenLp bc m, y⟫_ℂ := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_unperturbedOp_of_re_lt_zero bc k hz)]
  exact inner_modeEigenLp_diagMultiplierCLM bc _ _ _ _ y m

/-- Resolvent norm bound $\|(\lambda I - \mathcal{A})^{-1}\| \le 1 / (-\mathrm{Re}\,\lambda)$ for
$\mathrm{Re}\,\lambda < 0$. -/
theorem norm_resolvent_unperturbedOp_le (bc : BoundaryType) (k : ℕ)
    {z : ℂ} (hz : z.re < 0) :
    ‖(unperturbedOp bc k).resolvent z‖ ≤ 1 / (-z.re) := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_unperturbedOp_of_re_lt_zero bc k hz)]
  exact norm_diagMultiplierCLM_le bc _ _ _ _

/-- For $k \ge 1$ and $\mathrm{Re}\,\lambda < 0$, the resolvent $(\lambda I - \mathcal{A})^{-1}$ is
a compact operator on $L^2(0, 1)$, obtained as the operator-norm limit of finite-rank Riesz
projections. -/
theorem isCompactOperator_resolvent_unperturbedOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {z : ℂ} (hz : z.re < 0) :
    IsCompactOperator ((unperturbedOp bc k).resolvent z) := by
  have hz_nonneg : 0 ≤ 1 / (-z.re) := one_div_nonneg.mpr (neg_nonneg.mpr hz.le)
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_unperturbedOp_of_re_lt_zero bc k hz)]
  let c : ℕ → ℂ := fun m ↦ (z - (modeEigenvalue bc k m : ℂ))⁻¹
  let R := diagMultiplierCLM bc c (1 / (-z.re)) hz_nonneg
    (fun m ↦ norm_inv_sub_modeEigenvalue_le bc k m hz)
  have h_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n • rieszProj bc n)
      atTop (𝓝 R) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ N : ℕ,
        ‖(∑ n ∈ Finset.range N, c n • rieszProj bc n) - R‖ ≤
          1 / ((Real.pi * (N : ℝ)) ^ (2 * k) - z.re) := fun N ↦ by
      rw [norm_sub_rev]
      have hBN_pos : 0 < (Real.pi * (N : ℝ)) ^ (2 * k) - z.re := by
        have : 0 ≤ (Real.pi * (N : ℝ)) ^ (2 * k) := by positivity
        linarith
      refine norm_diagMultiplierCLM_sub_sum_le bc c (1 / (-z.re)) hz_nonneg
        (fun m ↦ norm_inv_sub_modeEigenvalue_le bc k m hz) N (one_div_nonneg.mpr hBN_pos.le)
        fun m hm ↦ ?_
      change ‖(z - (modeEigenvalue bc k m : ℂ))⁻¹‖ ≤
        1 / ((Real.pi * (N : ℝ)) ^ (2 * k) - z.re)
      rw [norm_inv, one_div]
      refine inv_anti₀ hBN_pos ?_
      have hidx : N ≤ modeNatIndex bc m := by
        cases bc <;> simp <;> omega
      have hpow : (Real.pi * (N : ℝ)) ^ (2 * k) ≤ modeEigenvalue bc k m := by
        rw [modeEigenvalue_def, unperturbedEigenvalue_def]
        refine pow_le_pow_left₀ (by positivity) ?_ (2 * k)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hidx) Real.pi_pos.le
      calc (Real.pi * (N : ℝ)) ^ (2 * k) - z.re
          ≤ modeEigenvalue bc k m - z.re := by linarith
        _ = -(z - (modeEigenvalue bc k m : ℂ)).re := by
            simp only [Complex.sub_re, Complex.ofReal_re]
            ring
        _ ≤ |(z - (modeEigenvalue bc k m : ℂ)).re| := neg_le_abs _
        _ ≤ ‖z - (modeEigenvalue bc k m : ℂ)‖ := Complex.abs_re_le_norm _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have h2k : 2 * k ≠ 0 := by omega
    have h_atTop : Tendsto (fun N : ℕ ↦ (Real.pi * (N : ℝ)) ^ (2 * k) - z.re) atTop atTop := by
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact (tendsto_pow_atTop h2k).comp
        (Tendsto.const_mul_atTop Real.pi_pos tendsto_natCast_atTop_atTop)
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_atTop
  exact isCompactOperator_of_tendsto h_tendsto
    (Eventually.of_forall fun N ↦ isCompactOperator_sum_smul_rieszProj bc c N)

/-- For $k \ge 1$, the unperturbed operator $\mathcal{A}$ has a compact resolvent. -/
theorem hasCompactResolvent_unperturbedOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    (unperturbedOp bc k).HasCompactResolvent :=
  LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (mem_resolventSet_unperturbedOp_of_re_lt_zero bc k (z := -1) (by simp))
    (isCompactOperator_resolvent_unperturbedOp bc hk (z := -1) (by simp))

/-! ### Section 4: Theorem 1 (`\label{th0}`) for $\mathcal{H}(\alpha)$ -/

/-- The nonlocal delay operator $\mathcal{H}(\alpha)$ equals the additive perturbation
$(-\mathcal{B}(\alpha)) +_{\mathrm{v}} \mathcal{A}$. -/
theorem nonlocalDelayOp_eq_vadd (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) :
    nonlocalDelayOp bc k V α =
      ((-perturbationOp V α : L2UnitInterval →L[ℂ] L2UnitInterval) :
        L2UnitInterval →ₗ[ℂ] L2UnitInterval) +ᵥ unperturbedOp bc k := by
  refine LinearPMap.ext ?_ fun x hx1 hx2 ↦ ?_
  · rw [nonlocalDelayOp_domain]
    exact (unperturbedOp_domain bc k).symm
  · rw [nonlocalDelayOp_apply]
    change _ = -perturbationOp V α x + unperturbedOp bc k ⟨x, hx2⟩
    abel

/-- Under the potential bound $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$, for every
$\lambda \in \mathbb{C}$ with $\mathrm{Re}\,\lambda < 0$,
$\|(-\mathcal{B}(\alpha)) (\lambda I - \mathcal{A})^{-1}\| \le c_0 / (-\mathrm{Re}\,\lambda)$. -/
theorem norm_perturbationOp_mul_resolvent_unperturbedOp_le (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
    {z : ℂ} (hz : z.re < 0) :
    ‖(-perturbationOp V α) * (unperturbedOp bc k).resolvent z‖ ≤ c₀ / (-z.re) := by
  calc ‖(-perturbationOp V α) * (unperturbedOp bc k).resolvent z‖
      ≤ ‖-perturbationOp V α‖ * ‖(unperturbedOp bc k).resolvent z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖perturbationOp V α‖ * ‖(unperturbedOp bc k).resolvent z‖ := by rw [norm_neg]
    _ ≤ c₀ * (1 / (-z.re)) :=
        mul_le_mul (norm_perturbationOp_le hα hV) (norm_resolvent_unperturbedOp_le bc k hz)
          (norm_nonneg _) ((norm_nonneg _).trans (norm_perturbationOp_le hα hV))
    _ = c₀ / (-z.re) := mul_one_div c₀ (-z.re)

/-- For $c_0 \ge 0$ and $\mathrm{Re}\,\lambda < -c_0$,
$\|(-\mathcal{B}(\alpha)) (\lambda I - \mathcal{A})^{-1}\| < 1$. -/
theorem norm_perturbationOp_mul_resolvent_unperturbedOp_lt_one (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {z : ℂ} (hz : z.re < -c₀) :
    ‖(-perturbationOp V α) * (unperturbedOp bc k).resolvent z‖ < 1 := by
  have hz0 : z.re < 0 := by linarith
  refine (norm_perturbationOp_mul_resolvent_unperturbedOp_le bc k hα hV hz0).trans_lt ?_
  rw [div_lt_one (neg_pos.mpr hz0)]
  linarith

/-- Neumann-series resolvent construction for
$\mathcal{H}(\alpha) = \mathcal{A} - \mathcal{B}(\alpha)$ on the half-plane
$\mathrm{Re}\,\lambda < -c_0$. -/
theorem isResolventAt_nonlocalDelayOp_of_re_lt_neg (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {z : ℂ} (hz : z.re < -c₀) :
    LinearPMap.IsResolventAt (nonlocalDelayOp bc k V α) z
      ((unperturbedOp bc k).resolvent z *
        Ring.inverse (1 - (-perturbationOp V α) * (unperturbedOp bc k).resolvent z)) := by
  have hz0 : z.re < 0 := by linarith
  have hlt := norm_perturbationOp_mul_resolvent_unperturbedOp_lt_one bc k hα hV hc₀ hz
  rw [nonlocalDelayOp_eq_vadd]
  exact ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent
    (-perturbationOp V α) (mem_resolventSet_unperturbedOp_of_re_lt_zero bc k hz0)
    (isUnit_one_sub_of_norm_lt_one hlt)

/-- Every $\lambda \in \mathbb{C}$ with $\mathrm{Re}\,\lambda < -c_0$ belongs to the resolvent set
of $\mathcal{H}(\alpha)$. -/
theorem mem_resolventSet_nonlocalDelayOp_of_re_lt_neg (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {z : ℂ} (hz : z.re < -c₀) :
    z ∈ (nonlocalDelayOp bc k V α).resolventSet :=
  (isResolventAt_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ hz).mem_resolventSet

/-- Theorem 1 (`\label{th0}`, lines 186–188 & 447–451): for any threshold $\Lambda < -c_0$
independent of $\alpha \in (0, 1)$, the closed left half-plane
$\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda \le \Lambda\}$ is contained in the resolvent set
of $\mathcal{H}(\alpha)$ for every $\alpha \in (0, 1)$. -/
theorem mem_resolventSet_nonlocalDelayOp_of_re_le (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ Λ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    (hΛ : Λ < -c₀) {z : ℂ} (hz : z.re ≤ Λ) :
    z ∈ (nonlocalDelayOp bc k V α).resolventSet :=
  mem_resolventSet_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ (hz.trans_lt hΛ)

/-- Second resolvent / factorization identity for $(\lambda I - \mathcal{H}(\alpha))^{-1}$ on
$\mathrm{Re}\,\lambda < -c_0$. -/
theorem resolvent_nonlocalDelayOp_eq (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {z : ℂ} (hz : z.re < -c₀) :
    (nonlocalDelayOp bc k V α).resolvent z =
      (unperturbedOp bc k).resolvent z *
        Ring.inverse (1 - (-perturbationOp V α) * (unperturbedOp bc k).resolvent z) :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ hz)

/-- Uniform resolvent norm bound
$\|(\lambda I - \mathcal{H}(\alpha))^{-1}\| \le 1 / (-\mathrm{Re}\,\lambda - c_0)$ for
$\mathrm{Re}\,\lambda < -c_0$. -/
theorem norm_resolvent_nonlocalDelayOp_le (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {z : ℂ} (hz : z.re < -c₀) :
    ‖(nonlocalDelayOp bc k V α).resolvent z‖ ≤ 1 / (-z.re - c₀) := by
  have hz0 : z.re < 0 := by linarith
  rw [resolvent_nonlocalDelayOp_eq bc k hα hV hc₀ hz]
  let T := (-perturbationOp V α) * (unperturbedOp bc k).resolvent z
  have hT_le : ‖T‖ ≤ c₀ / (-z.re) :=
    norm_perturbationOp_mul_resolvent_unperturbedOp_le bc k hα hV hz0
  have hT_lt : ‖T‖ < 1 :=
    norm_perturbationOp_mul_resolvent_unperturbedOp_lt_one bc k hα hV hc₀ hz
  have h1 : ‖(1 : L2UnitInterval →L[ℂ] L2UnitInterval)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsub : 0 < 1 - c₀ / (-z.re) :=
    sub_pos.mpr ((div_lt_one (neg_pos.mpr hz0)).mpr (by linarith))
  have hinv_le : ‖Ring.inverse (1 - T)‖ ≤ (1 - c₀ / (-z.re))⁻¹ := by
    rw [← geom_series_eq_inverse T hT_lt]
    have hgeom := tsum_geometric_le_of_norm_lt_one T hT_lt
    have hmono : (1 - ‖T‖)⁻¹ ≤ (1 - c₀ / (-z.re))⁻¹ :=
      inv_anti₀ hsub (sub_le_sub_left hT_le 1)
    linarith
  have hz_inv_nonneg : 0 ≤ 1 / (-z.re) := one_div_nonneg.mpr (neg_nonneg.mpr hz0.le)
  calc ‖(unperturbedOp bc k).resolvent z * Ring.inverse (1 - T)‖
      ≤ ‖(unperturbedOp bc k).resolvent z‖ * ‖Ring.inverse (1 - T)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 / (-z.re)) * (1 - c₀ / (-z.re))⁻¹ :=
        mul_le_mul (norm_resolvent_unperturbedOp_le bc k hz0) hinv_le
          (norm_nonneg _) hz_inv_nonneg
    _ = 1 / (-z.re - c₀) := by
        have hzne : -z.re ≠ 0 := (neg_pos.mpr hz0).ne'
        have h1sub : 1 - c₀ / (-z.re) = (-z.re - c₀) / (-z.re) := by
          rw [sub_div, div_self hzne]
        rw [h1sub, inv_div, one_div, mul_div_assoc', inv_mul_cancel₀ hzne]

/-- The vertex-shifted operator $\mathcal{H}(\alpha) + 2c_0 I$ corresponding to the sector
`numericalRangeSector c₀` with vertex $-2c_0$ (Equation `(3.3)`, `\label{subset}`). -/
def shiftedNonlocalDelayOp (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α c₀ : ℝ) :
    L2UnitInterval →ₗ.[ℂ] L2UnitInterval :=
  (((2 * c₀ : ℝ) : ℂ) • (1 : L2UnitInterval →ₗ[ℂ] L2UnitInterval)) +ᵥ
    nonlocalDelayOp bc k V α

theorem shiftedNonlocalDelayOp_def (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α c₀ : ℝ) :
    shiftedNonlocalDelayOp bc k V α c₀ =
      (((2 * c₀ : ℝ) : ℂ) • (1 : L2UnitInterval →ₗ[ℂ] L2UnitInterval)) +ᵥ
        nonlocalDelayOp bc k V α := by rfl

/-- The vertex-shifted operator $\mathcal{H}(\alpha) + 2c_0 I$ is sectorial with semi-angle
$\pi / 4$ (`LinearPMap.IsSectorialWithAngle`). -/
theorem isSectorialWithAngle_shiftedNonlocalDelayOp (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) :
    (shiftedNonlocalDelayOp bc k V α c₀).IsSectorialWithAngle (Real.pi / 4) := by
  refine (LinearPMap.isSectorialWithAngle_iff_abs_im_le_tan_mul_re
    (shiftedNonlocalDelayOp bc k V α c₀) (Real.pi / 4)).mpr ?_
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, fun x ↦ ?_⟩
  rw [Real.tan_pi_div_four, one_mul]
  have hx_dom : (x : L2UnitInterval) ∈ unperturbedOpDomain bc k :=
    (mem_nonlocalDelayOp_domain_iff bc k V α _).mp x.2
  have hx_nonlocal : (x : L2UnitInterval) ∈ (nonlocalDelayOp bc k V α).domain :=
    (mem_nonlocalDelayOp_domain_iff bc k V α _).mpr hx_dom
  let u : formDomain bc k :=
    ⟨(x : L2UnitInterval), unperturbedOpDomain_le_formDomain bc k hx_dom⟩
  have happly : shiftedNonlocalDelayOp bc k V α c₀ x =
      ((2 * c₀ : ℝ) : ℂ) • (x : L2UnitInterval) +
        nonlocalDelayOp bc k V α ⟨(x : L2UnitInterval), hx_nonlocal⟩ := rfl
  have hform : delaySesquilinearForm bc k V α u u =
      ⟪(x : L2UnitInterval),
        nonlocalDelayOp bc k V α ⟨(x : L2UnitInterval), hx_nonlocal⟩⟫_ℂ :=
    delaySesquilinearForm_eq_inner_nonlocalDelayOp bc k V α hx_dom u
  have hinner : ⟪(x : L2UnitInterval), shiftedNonlocalDelayOp bc k V α c₀ x⟫_ℂ =
      ((2 * c₀ : ℝ) : ℂ) * ⟪(x : L2UnitInterval), (x : L2UnitInterval)⟫_ℂ +
        delaySesquilinearForm bc k V α u u := by
    rw [happly, inner_add_right, inner_smul_right, ← hform]
  have hxx_re : (⟪(x : L2UnitInterval), (x : L2UnitInterval)⟫_ℂ).re =
      ‖(x : L2UnitInterval)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hxx_im : (⟪(x : L2UnitInterval), (x : L2UnitInterval)⟫_ℂ).im = 0 :=
    inner_self_im (𝕜 := ℂ) _
  have hre : (⟪(x : L2UnitInterval), shiftedNonlocalDelayOp bc k V α c₀ x⟫_ℂ).re =
      2 * c₀ * ‖(x : L2UnitInterval)‖ ^ 2 + (delaySesquilinearForm bc k V α u u).re := by
    rw [hinner, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hxx_re, hxx_im]
    ring
  have him : (⟪(x : L2UnitInterval), shiftedNonlocalDelayOp bc k V α c₀ x⟫_ℂ).im =
      (delaySesquilinearForm bc k V α u u).im := by
    rw [hinner, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hxx_re, hxx_im]
    ring
  change |(⟪(x : L2UnitInterval), shiftedNonlocalDelayOp bc k V α c₀ x⟫_ℂ).im| ≤
    (⟪(x : L2UnitInterval), shiftedNonlocalDelayOp bc k V α c₀ x⟫_ℂ).re
  rw [him, hre]
  have h1 := delaySesquilinearForm_im_abs_le bc k hα hV u
  have h2 := delaySesquilinearForm_re_ge_neg bc k hα hV u
  change |(delaySesquilinearForm bc k V α u u).im| ≤
    c₀ * ‖(x : L2UnitInterval)‖ ^ 2 at h1
  change -c₀ * ‖(x : L2UnitInterval)‖ ^ 2 ≤
    (delaySesquilinearForm bc k V α u u).re at h2
  linarith

/-- The vertex-shifted operator $\mathcal{H}(\alpha) + 2c_0 I$ is sectorial. -/
theorem isSectorial_shiftedNonlocalDelayOp (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) :
    (shiftedNonlocalDelayOp bc k V α c₀).IsSectorial :=
  (LinearPMap.isSectorial_iff _).mpr
    ⟨Real.pi / 4, isSectorialWithAngle_shiftedNonlocalDelayOp bc k hα hV⟩

/-- The vertex-shifted operator $\mathcal{H}(\alpha) + 2c_0 I$ is accretive. -/
theorem isAccretive_shiftedNonlocalDelayOp (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) :
    (shiftedNonlocalDelayOp bc k V α c₀).IsAccretive :=
  (isSectorialWithAngle_shiftedNonlocalDelayOp bc k hα hV).isAccretive

/-- Maximal-accretivity range condition for the $m$-sectorial vertex-shifted operator
$\mathcal{H}(\alpha) + 2c_0 I$: for every $\zeta \in \mathbb{C}$ with $\mathrm{Re}\,\zeta > 0$,
$\mathrm{ran}(\mathcal{H}(\alpha) + (2c_0 + \zeta) I) = L^2(0, 1)$. -/
theorem surjective_shiftedNonlocalDelayOp_add_smul (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {ζ : ℂ} (hζ : 0 < ζ.re) (y : L2UnitInterval) :
    ∃ x : (shiftedNonlocalDelayOp bc k V α c₀).domain,
      shiftedNonlocalDelayOp bc k V α c₀ x + ζ • (x : L2UnitInterval) = y := by
  let z : ℂ := -(((2 * c₀ : ℝ) : ℂ) + ζ)
  have hz : z.re < -c₀ := by
    change -(2 * c₀ + ζ.re) < -c₀
    linarith
  have hz_res : z ∈ (nonlocalDelayOp bc k V α).resolventSet :=
    mem_resolventSet_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ hz
  let R := (nonlocalDelayOp bc k V α).resolvent z
  have hx_dom : R (-y) ∈ (nonlocalDelayOp bc k V α).domain :=
    LinearPMap.resolvent_mem_domain hz_res (-y)
  refine ⟨⟨R (-y), hx_dom⟩, ?_⟩
  have happ := LinearPMap.apply_resolvent hz_res (-y)
  change nonlocalDelayOp bc k V α ⟨R (-y), hx_dom⟩ = z • R (-y) - (-y) at happ
  have hshift : shiftedNonlocalDelayOp bc k V α c₀ ⟨R (-y), hx_dom⟩ =
      ((2 * c₀ : ℝ) : ℂ) • R (-y) + nonlocalDelayOp bc k V α ⟨R (-y), hx_dom⟩ := rfl
  rw [hshift, happ]
  dsimp only [z]
  module

/-- For $k \ge 1$ and $\mathrm{Re}\,\lambda < -c_0$, the resolvent
$(\lambda I - \mathcal{H}(\alpha))^{-1}$ is a compact operator on $L^2(0, 1)$. -/
theorem isCompactOperator_resolvent_nonlocalDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {z : ℂ} (hz : z.re < -c₀) :
    IsCompactOperator ((nonlocalDelayOp bc k V α).resolvent z) := by
  have hz0 : z.re < 0 := by linarith
  rw [resolvent_nonlocalDelayOp_eq bc k hα hV hc₀ hz]
  exact (isCompactOperator_resolvent_unperturbedOp bc hk hz0).mul_right _

/-- Theorem 1 (`\label{th0}`, line 189 & lines 452–456): for $k \ge 1$, the nonlocal delay
operator $\mathcal{H}(\alpha)$ has a compact resolvent. -/
theorem hasCompactResolvent_nonlocalDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀) :
    (nonlocalDelayOp bc k V α).HasCompactResolvent := by
  have hz : ((-(c₀ + 1) : ℝ) : ℂ).re < -c₀ := by simp
  exact LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (mem_resolventSet_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ hz)
    (isCompactOperator_resolvent_nonlocalDelayOp bc hk hα hV hc₀ hz)

/-- Every spectral value $\mu \in \sigma(\mathcal{H}(\alpha))$ lies in the closed right half-plane
$\mathrm{Re}\,\mu \ge -c_0$ (Section 2, lines 193–194). -/
theorem re_ge_neg_of_mem_spectrum_nonlocalDelayOp (bc : BoundaryType) (k : ℕ)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {μ : ℂ} (hμ : μ ∈ (nonlocalDelayOp bc k V α).spectrum) :
    -c₀ ≤ μ.re := by
  rw [LinearPMap.mem_spectrum_iff] at hμ
  by_contra hlt
  exact hμ (mem_resolventSet_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ (not_le.mp hlt))

private lemma mem_spectrum_resolvent_of_mem_spectrum {A : L2UnitInterval →ₗ.[ℂ] L2UnitInterval}
    {z w : ℂ} (hz : z ∈ A.resolventSet) (hw : w ∈ A.spectrum) :
    w ≠ z ∧ (z - w)⁻¹ ∈ _root_.spectrum ℂ (A.resolvent z) := by
  rw [LinearPMap.mem_spectrum_iff] at hw
  have hwz : w ≠ z := by
    rintro rfl
    exact hw hz
  have hsub : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwz)
  have hinv : (z - w)⁻¹ ≠ 0 := inv_ne_zero hsub
  refine ⟨hwz, ?_⟩
  by_contra hnot
  have hmem := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hinv).mp hnot
  rw [inv_inv, sub_sub_cancel] at hmem
  exact hw hmem

private lemma exists_neg_resolvent_isCompactOperator_nonlocalDelayOp (bc : BoundaryType)
    {k : ℕ} (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀) :
    ∃ z ∈ (nonlocalDelayOp bc k V α).resolventSet,
      IsCompactOperator ((nonlocalDelayOp bc k V α).resolvent z) := by
  have hz_lt : ((-(c₀ + 1) : ℝ) : ℂ).re < -c₀ := by simp
  exact ⟨(-(c₀ + 1) : ℝ),
    mem_resolventSet_nonlocalDelayOp_of_re_lt_neg bc k hα hV hc₀ hz_lt,
    isCompactOperator_resolvent_nonlocalDelayOp bc hk hα hV hc₀ hz_lt⟩

/-- Theorem 1 (`\label{th0}`, lines 189–191 & 457–460): for $k \ge 1$, the spectrum of
$\mathcal{H}(\alpha)$ is pure point spectrum (every $\mu \in \sigma(\mathcal{H}(\alpha))$ is an
eigenvalue with a nonzero eigenvector $u \in \mathfrak{D}(\mathcal{H}(\alpha))$). -/
theorem mem_spectrum_nonlocalDelayOp_iff_exists_eigenvector (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    (w : ℂ) :
    w ∈ (nonlocalDelayOp bc k V α).spectrum ↔
      ∃ u : (nonlocalDelayOp bc k V α).domain,
        u ≠ 0 ∧ nonlocalDelayOp bc k V α u = w • (u : L2UnitInterval) := by
  let H := nonlocalDelayOp bc k V α
  constructor
  · intro hw
    obtain ⟨z, hz, hcomp⟩ :=
      exists_neg_resolvent_isCompactOperator_nonlocalDelayOp bc hk hα hV hc₀
    obtain ⟨hwz, hspec⟩ := mem_spectrum_resolvent_of_mem_spectrum hz hw
    have hinv_ne : (z - w)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hwz))
    have heig : Module.End.HasEigenvalue
        (H.resolvent z : Module.End ℂ L2UnitInterval) (z - w)⁻¹ :=
      (hcomp.hasEigenvalue_iff_mem_spectrum hinv_ne).mpr hspec
    obtain ⟨y, hy⟩ := heig.exists_hasEigenvector
    have hy_eq : H.resolvent z y = (z - w)⁻¹ • y := hy.apply_eq_smul
    have hy_ne : y ≠ 0 := hy.right
    let u : H.domain := ⟨H.resolvent z y, LinearPMap.resolvent_mem_domain hz y⟩
    have hu_coe : (u : L2UnitInterval) = (z - w)⁻¹ • y := hy_eq
    have hu_ne : u ≠ 0 := by
      intro hu0
      have : (u : L2UnitInterval) = 0 := congrArg Subtype.val hu0
      rw [hu_coe, smul_eq_zero] at this
      exact hy_ne (this.resolve_left hinv_ne)
    refine ⟨u, hu_ne, ?_⟩
    have happly := LinearPMap.apply_resolvent hz y
    change H u = z • (u : L2UnitInterval) - y at happly
    have hy_from_u : y = (z - w) • (u : L2UnitInterval) := by
      rw [hu_coe, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hwz)), one_smul]
    rw [happly, hy_from_u, ← sub_smul, sub_sub_cancel]
  · rintro ⟨u, hu_ne, hu_eq⟩
    rw [LinearPMap.mem_spectrum_iff]
    intro hw_res
    exact hu_ne (LinearPMap.eq_zero_of_apply_eq_smul hw_res u hu_eq)

/-- Theorem 1 (`\label{th0}`, line 190 & lines 457–460): for $k \ge 1$, the spectrum
$\sigma(\mathcal{H}(\alpha))$ is countable. -/
theorem countable_spectrum_nonlocalDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀) :
    (nonlocalDelayOp bc k V α).spectrum.Countable := by
  obtain ⟨z, hz, hcomp⟩ :=
    exists_neg_resolvent_isCompactOperator_nonlocalDelayOp bc hk hα hV hc₀
  have hsub : (nonlocalDelayOp bc k V α).spectrum ⊆
      (fun μ : ℂ ↦ z - μ⁻¹) '' _root_.spectrum ℂ ((nonlocalDelayOp bc k V α).resolvent z) := by
    intro w hw
    obtain ⟨_, hspec⟩ := mem_spectrum_resolvent_of_mem_spectrum hz hw
    exact ⟨(z - w)⁻¹, hspec, by dsimp only; rw [inv_inv, sub_sub_cancel]⟩
  exact (hcomp.countable_spectrum.image _).mono hsub

/-- Theorem 1 (`\label{th0}`, line 190 & lines 457–460): for $k \ge 1$ and every radius $R > 0$,
$\sigma(\mathcal{H}(\alpha)) \cap \overline{B(0, R)}$ is finite, so the eigenvalues of
$\mathcal{H}(\alpha)$ can accumulate only at infinity. -/
theorem finite_spectrum_nonlocalDelayOp_inter_closedBall (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 ≤ c₀)
    {R : ℝ} (hR : 0 < R) :
    ((nonlocalDelayOp bc k V α).spectrum ∩ Metric.closedBall 0 R).Finite := by
  obtain ⟨z, hz, hcomp⟩ :=
    exists_neg_resolvent_isCompactOperator_nonlocalDelayOp bc hk hα hV hc₀
  have hε : 0 < (‖z‖ + R)⁻¹ := inv_pos.mpr (by positivity)
  have hfin := hcomp.finite_spectrum_norm_ge hε
  refine (hfin.image (fun μ : ℂ ↦ z - μ⁻¹)).subset ?_
  rintro w ⟨hw, hwR⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hwR
  obtain ⟨hwz, hspec⟩ := mem_spectrum_resolvent_of_mem_spectrum hz hw
  refine ⟨(z - w)⁻¹, ⟨hspec, ?_⟩, by dsimp only; rw [inv_inv, sub_sub_cancel]⟩
  rw [norm_inv]
  have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwz))
  refine inv_anti₀ hzw_pos ?_
  have hle := norm_sub_le z w
  linarith

/-- Combined statement of Theorem 1 (`\label{th0}`): under the potential bound
$\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$ with $\alpha \in (0, 1)$ and $c_0 > 0$,
$\mathcal{H}(\alpha)$ is represented by the closed sectorial form $\mathfrak{h}^\alpha$, its shift
$\mathcal{H}(\alpha) + 2c_0 I$ is $m$-sectorial with semi-angle $\pi / 4$, the half-plane
$\mathrm{Re}\,\lambda \le -c_0 - 1$ (independent of $\alpha$) lies in its resolvent set,
$\mathcal{H}(\alpha)$ has compact resolvent, and its spectrum consists of countably many
eigenvalues with no finite accumulation point. -/
theorem theorem_1_mSectorial_and_compactResolvent (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (hc₀ : 0 < c₀) :
    (shiftedNonlocalDelayOp bc k V α c₀).IsSectorialWithAngle (Real.pi / 4) ∧
      (∀ ζ : ℂ, 0 < ζ.re → ∀ y : L2UnitInterval,
        ∃ x : (shiftedNonlocalDelayOp bc k V α c₀).domain,
          shiftedNonlocalDelayOp bc k V α c₀ x + ζ • (x : L2UnitInterval) = y) ∧
      (∀ u : formDomain bc k, ∀ f : L2UnitInterval,
        (∀ v : formDomain bc k,
          delaySesquilinearForm bc k V α u v = ⟪(v : L2UnitInterval), f⟫_ℂ) ↔
          ∃ hu : (u : L2UnitInterval) ∈ (nonlocalDelayOp bc k V α).domain,
            nonlocalDelayOp bc k V α ⟨(u : L2UnitInterval), hu⟩ = f) ∧
      (∀ z : ℂ, z.re ≤ -c₀ - 1 → z ∈ (nonlocalDelayOp bc k V α).resolventSet) ∧
      (nonlocalDelayOp bc k V α).HasCompactResolvent ∧
      (nonlocalDelayOp bc k V α).spectrum.Countable ∧
      (∀ w ∈ (nonlocalDelayOp bc k V α).spectrum,
        ∃ u : (nonlocalDelayOp bc k V α).domain,
          u ≠ 0 ∧ nonlocalDelayOp bc k V α u = w • (u : L2UnitInterval)) ∧
      (∀ R : ℝ, 0 < R →
        ((nonlocalDelayOp bc k V α).spectrum ∩ Metric.closedBall 0 R).Finite) ∧
      (∀ (u_seq : ℕ → formDomain bc k) (u w : L2UnitInterval),
        Filter.Tendsto (fun n ↦ (u_seq n : L2UnitInterval)) Filter.atTop (𝓝 u) →
        Filter.Tendsto (fun n ↦ formDerivMap bc k (u_seq n)) Filter.atTop (𝓝 w) →
        ∃ hu_mem : u ∈ formDomain bc k, formDerivMap bc k ⟨u, hu_mem⟩ = w) :=
  ⟨isSectorialWithAngle_shiftedNonlocalDelayOp bc k hα hV,
    fun _ hζ y ↦ surjective_shiftedNonlocalDelayOp_add_smul bc k hα hV hc₀.le hζ y,
    formRepresentedOp_eq_nonlocalDelayOp bc k V α,
    fun _ hz ↦ mem_resolventSet_nonlocalDelayOp_of_re_le bc k hα hV hc₀.le (by linarith) hz,
    hasCompactResolvent_nonlocalDelayOp bc hk hα hV hc₀.le,
    countable_spectrum_nonlocalDelayOp bc hk hα hV hc₀.le,
    fun w hw ↦ (mem_spectrum_nonlocalDelayOp_iff_exists_eigenvector bc hk hα hV hc₀.le w).mp hw,
    fun _ hR ↦ finite_spectrum_nonlocalDelayOp_inter_closedBall bc hk hα hV hc₀.le hR,
    fun _ _ _ hu hw ↦ isClosed_formDomain bc k hu hw⟩

/-! ### Section 5: Boundary-Condition Counterexample for Unconstrained $W_2^k(0, 1)$ Form Domain -/

/-- Counterexample showing why essential Dirichlet boundary conditions of order $< k$ are required
on the form domain $\mathfrak{D}(\mathfrak{h}^\alpha)$ for the integration-by-parts identity
$(\mathcal{A} u, v)_{L^2(0, 1)} = (u^{(k)}, v^{(k)})_{L^2(0, 1)}$: for $k = 1$ with Dirichlet
boundary conditions, $u(x) = \sin(\pi x)$ satisfies $u(0) = u(1) = 0$, whereas the constant test
function $v(x) = 1$ belongs to unconstrained $W_2^1(0, 1)$ without Dirichlet boundary conditions
$v(0) = v(1) = 0$. The boundary term is $u'(1) v(1) - u'(0) v(0) = -2\pi \ne 0$, the classical
form pairing $\int_0^1 u'(x) v'(x)\,dx = 0$ differs from $\int_0^1 (-u''(x)) v(x)\,dx = 2\pi$,
and directly on $L^2(0, 1)$ the eigenmode $u_{L^2} = \sqrt{2}\sin(\pi x)$ lies in
$\mathfrak{D}(\mathcal{A})$ while the constant function $v_{L^2} = 1$ has a $W_2^1$ weak-derivative
chain with $v_{L^2}' = 0$ yet $\langle v_{L^2}, \mathcal{A} u_{L^2} \rangle_{L^2(0, 1)} \ne 0$. -/
theorem boundary_integration_by_parts_counterexample :
    let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    let u' : ℝ → ℝ := fun x ↦ Real.pi * Real.cos (Real.pi * x)
    let neg_u'' : ℝ → ℝ := fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)
    let v : ℝ → ℝ := fun _ ↦ 1
    let v' : ℝ → ℝ := fun _ ↦ 0
    let u_Lp : L2UnitInterval := modeEigenLp .dirichlet 0
    let v_Lp : L2UnitInterval := modeEigenLp .neumann 0
    (u 0 = 0 ∧ u 1 = 0) ∧
      (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
      (∀ x : ℝ, HasDerivAt v (v' x) x) ∧
      u' 1 * v 1 - u' 0 * v 0 = -2 * Real.pi ∧
      u' 1 * v 1 - u' 0 * v 0 ≠ 0 ∧
      (∫ x in (0 : ℝ)..1, u' x * v' x) = 0 ∧
      (∫ x in (0 : ℝ)..1, neg_u'' x * v x) = 2 * Real.pi ∧
      (∫ x in (0 : ℝ)..1, u' x * v' x) ≠ (∫ x in (0 : ℝ)..1, neg_u'' x * v x) ∧
      u_Lp ∈ (unperturbedOp .dirichlet 1).domain ∧
      HasWeakDerivChain 1 v_Lp (fun r ↦ if r = 0 then v_Lp else 0)
        (fun r _ ↦ if r = 0 then 1 else 0) ∧
      ⟪v_Lp, unperturbedOp .dirichlet 1
        ⟨u_Lp, (mem_unperturbedOp_domain_iff .dirichlet 1 _).mpr
          (modeEigenLp_mem_unperturbedOpDomain .dirichlet 1 0)⟩⟫_ℂ ≠ 0 := by
  dsimp only
  have hu01 : Real.sin (Real.pi * 0) = 0 ∧ Real.sin (Real.pi * 1) = 0 := by
    simp [Real.sin_pi]
  have hdu : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_sin (Real.pi * x)).comp x h1
    simpa only [mul_comm (Real.cos _)] using h2
  have hdv : ∀ x : ℝ, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x :=
    fun x ↦ hasDerivAt_const x 1
  have hbdry : Real.pi * Real.cos (Real.pi * 1) * 1 - Real.pi * Real.cos (Real.pi * 0) * 1 =
      -2 * Real.pi := by
    simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
    ring
  have hbdry_ne : Real.pi * Real.cos (Real.pi * 1) * 1 - Real.pi * Real.cos (Real.pi * 0) * 1 ≠
      0 := by
    rw [hbdry]
    linarith [Real.pi_pos]
  have hint1 : (∫ x in (0 : ℝ)..1, Real.pi * Real.cos (Real.pi * x) * 0) = 0 := by
    simp
  have hint2 : (∫ x in (0 : ℝ)..1, Real.pi ^ 2 * Real.sin (Real.pi * x) * 1) = 2 * Real.pi := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.pi * Real.cos (Real.pi * t))
          (Real.pi ^ 2 * Real.sin (Real.pi * x) * 1) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
          (-Real.sin (Real.pi * x) * Real.pi) x :=
        (Real.hasDerivAt_cos (Real.pi * x)).comp x h1
      have h3 : HasDerivAt (fun t : ℝ ↦ -Real.pi * Real.cos (Real.pi * t))
          (-Real.pi * (-Real.sin (Real.pi * x) * Real.pi)) x :=
        h2.const_mul (-Real.pi)
      have heq : -Real.pi * (-Real.sin (Real.pi * x) * Real.pi) =
          Real.pi ^ 2 * Real.sin (Real.pi * x) * 1 := by ring
      rwa [heq] at h3
    have hint_cont : IntervalIntegrable
        (fun x : ℝ ↦ Real.pi ^ 2 * Real.sin (Real.pi * x) * 1) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.pi ^ 2 * Real.sin (Real.pi * x) * 1).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
    simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
    ring
  have hne : (∫ x in (0 : ℝ)..1, Real.pi * Real.cos (Real.pi * x) * 0) ≠
      (∫ x in (0 : ℝ)..1, Real.pi ^ 2 * Real.sin (Real.pi * x) * 1) := by
    rw [hint1, hint2]
    linarith [Real.pi_pos]
  have hu_Lp_dom : modeEigenLp .dirichlet 0 ∈ (unperturbedOp .dirichlet 1).domain :=
    (mem_unperturbedOp_domain_iff .dirichlet 1 _).mpr
      (modeEigenLp_mem_unperturbedOpDomain .dirichlet 1 0)
  have hv_Lp_chain :
      HasWeakDerivChain 1 (modeEigenLp .neumann 0)
        (fun r ↦ if r = 0 then modeEigenLp .neumann 0 else 0)
        (fun r _ ↦ if r = 0 then 1 else 0) := by
    rw [hasWeakDerivChain_def]
    refine ⟨by simp, fun r hr ↦ ?_⟩
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr
    subst hr0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    refine ⟨continuousOn_const, ?_, ?_⟩
    · filter_upwards [coeFn_modeEigenLp .neumann 0] with x hx
      simpa only [modeEigenfun_neumann, neumannEigenfun_zero] using hx
    · have hconst : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (fun _ : ℝ ↦ (1 : ℂ)) (0 : ℝ → ℂ) 1 := TauCeti.hasWeakLineDerivOn_const (1 : ℂ)
      have hzero : (0 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          ((0 : L2UnitInterval) : ℝ → ℂ) := by
        simpa only [unitIntervalMeasure_def] using (Lp.coeFn_zero ℂ 2 unitIntervalMeasure).symm
      exact hconst.congr_ae_deriv hzero
  have hpair_ne :
      ⟪modeEigenLp .neumann 0, unperturbedOp .dirichlet 1
        ⟨modeEigenLp .dirichlet 0, hu_Lp_dom⟩⟫_ℂ ≠ 0 := by
    rw [unperturbedOp_modeEigenLp .dirichlet 1 0, inner_smul_right]
    refine mul_ne_zero ?_ ?_
    · rw [modeEigenvalue_def, unperturbedEigenvalue_def, modeNatIndex_dirichlet]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    · have hinner : ⟪modeEigenLp .neumann 0, modeEigenLp .dirichlet 0⟫_ℂ =
          ((2 * Real.sqrt 2 / Real.pi : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hcoe_n : (modeEigenLp .neumann 0 : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
            modeEigenfun .neumann 0 := coeFn_modeEigenLp .neumann 0
        have hcoe_d : (modeEigenLp .dirichlet 0 : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
            modeEigenfun .dirichlet 0 := coeFn_modeEigenLp .dirichlet 0
        have hcongr : ∫ x, ⟪(modeEigenLp .neumann 0 : ℝ → ℂ) x,
              (modeEigenLp .dirichlet 0 : ℝ → ℂ) x⟫_ℂ ∂unitIntervalMeasure =
            ∫ x, ((Real.sqrt 2 * Real.sin (Real.pi * x) : ℝ) : ℂ) ∂unitIntervalMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe_n, hcoe_d] with x hxn hxd
          rw [hxn, hxd, modeEigenfun_neumann, neumannEigenfun_zero, modeEigenfun_dirichlet,
            dirichletEigenfun_apply, RCLike.inner_apply, map_one, mul_one]
          norm_num
        rw [hcongr, unitIntervalMeasure_def, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
        congr 1
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ -(Real.sqrt 2 / Real.pi) * Real.cos (Real.pi * t))
              (Real.sqrt 2 * Real.sin (Real.pi * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
            simpa using (hasDerivAt_id x).const_mul Real.pi
          have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
              (-Real.sin (Real.pi * x) * Real.pi) x :=
            (Real.hasDerivAt_cos (Real.pi * x)).comp x h1
          have h3 : HasDerivAt (fun t : ℝ ↦ -(Real.sqrt 2 / Real.pi) * Real.cos (Real.pi * t))
              (-(Real.sqrt 2 / Real.pi) * (-Real.sin (Real.pi * x) * Real.pi)) x :=
            h2.const_mul (-(Real.sqrt 2 / Real.pi))
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have heq : -(Real.sqrt 2 / Real.pi) * (-Real.sin (Real.pi * x) * Real.pi) =
              Real.sqrt 2 * Real.sin (Real.pi * x) := by field_simp [hpi]
          rwa [heq] at h3
        have hint_cont : IntervalIntegrable
            (fun x : ℝ ↦ Real.sqrt 2 * Real.sin (Real.pi * x)) volume 0 1 :=
          (by fun_prop : Continuous fun x : ℝ ↦
            Real.sqrt 2 * Real.sin (Real.pi * x)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
        simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
        ring
      rw [hinner]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact ⟨hu01, hdu, hdv, hbdry, hbdry_ne, hint1, hint2, hne, hu_Lp_dom, hv_Lp_chain, hpair_ne⟩

end Papers.arxiv_2606_21263

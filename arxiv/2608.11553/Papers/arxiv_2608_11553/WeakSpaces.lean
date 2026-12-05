module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.Domain
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Leray--Hopf Function Spaces on the Unit Circular Cylinder

Hilbert spaces $L^2(D; \mathbb{R}^3)$, $H^1(D; \mathbb{R}^3)$, the smooth divergence-free test
space $\mathscr{V}$ with no-slip on $\Gamma_V$ and zero normal component on $\Gamma_H$, and their
closures $H \subset L^2(D; \mathbb{R}^3)$ and $V \subset H^1(D; \mathbb{R}^3)$.

## Main declarations

* `CylL2`, `CylH1Ambient`, `velGradOfField`, `velGradNorm`.
* `scriptV`, `toCylL2ₗ`, `toCylH1OfContDiff`, `toCylH1ₗ`.
* `HSubmodule`, `VSubmodule`, `CylH`, `CylV`.
* `weakGrad`, `cylH1GradInner`, `cylH1GradSq`, `cylH1Value`, `h1ToL2`.

## Source correspondence (`main.tex`)

* Section 2: $\mathscr{V}$, $H$, and $V$ (`scriptV`, `HSubmodule`,
  `VSubmodule`, `CylH`, `CylV`, `h1ToL2`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Spaces `V` (smooth), `H`, and `V` (`H¹`) on the cylinder `D` -/

/-- Ambient space $L^2(D; \mathbb{R}^3)$ on the unit circular cylinder. -/
abbrev CylL2 : Type :=
  Lp Vec3 2 cylDomainMeas

/-- Ambient vector-valued Sobolev space $H^1(D; \mathbb{R}^3) = (W^{1,2}(D))^3$. -/
abbrev CylH1Ambient : Type :=
  WithLp 2 (Fin 3 → TauCeti.W1p volume cylinderDomain 2)

/-- Classical spatial Jacobian $(\partial_{x_j} v_i(x))_{i,j}$ of a vector field $v : \mathbb{R}^3
\to \mathbb{R}^3$. -/
def velGradOfField (v : Vec3 → Vec3) (x : Vec3) : VelGrad3 :=
  fun i j ↦ ∇ (fun y ↦ v y i) x j

theorem velGradOfField_def (v : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    velGradOfField v x i j = ∇ (fun y ↦ v y i) x j := rfl

/-- Hilbert--Schmidt (Frobenius) norm $\|G\|_{\mathrm{HS}} = \sqrt{\sum_{i,j} G_{i,j}^2}$ of a
$3 \times 3$ gradient array. -/
def velGradNorm (G : VelGrad3) : ℝ :=
  Real.sqrt (velGradNormSq G)

theorem velGradNorm_def (G : VelGrad3) : velGradNorm G = Real.sqrt (velGradNormSq G) := rfl

theorem velGradNorm_nonneg (G : VelGrad3) : 0 ≤ velGradNorm G :=
  Real.sqrt_nonneg _

theorem velGradNorm_sq (G : VelGrad3) : velGradNorm G ^ 2 = velGradNormSq G :=
  Real.sq_sqrt (velGradNormSq_nonneg G)

lemma integrable_sum_fin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i : Fin 3, f i x) ∂μ = ∑ i : Fin 3, ∫ x, f i x ∂μ := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x :=
    funext fun x ↦ Fin.sum_univ_three _
  rw [heq, integral_add (f := fun x ↦ f 0 x + f 1 x) (g := fun x ↦ f 2 x)
      ((hf 0).add (hf 1)) (hf 2),
    integral_add (f := f 0) (g := f 1) (hf 0) (hf 1), Fin.sum_univ_three]

lemma continuousOn_sum_fin3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) s := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ f 0 x + f 1 x + f 2 x :=
    funext fun x ↦ Fin.sum_univ_three _
  rw [heq]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma integrableOn_cyl_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {g : Vec3 → F} {U : Set Vec3} (hc : cylinderClosure ⊆ U) (hg : ContinuousOn g U) :
    IntegrableOn g cylinderSet volume :=
  ((hg.mono hc).integrableOn_compact isCompact_cylinderClosure).mono_set
    cylinderSet_subset_cylinderClosure

lemma memLp_of_contDiffOn_open_cylinderClosure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : Vec3 → F} {U : Set Vec3} (hU : IsOpen U) (hc : cylinderClosure ⊆ U)
    (hcd : ContDiffOn ℝ 0 ψ U) :
    MemLp ψ 2 cylDomainMeas := by
  have hcont : ContinuousOn ψ U := hcd.continuousOn
  have haes : AEStronglyMeasurable ψ cylDomainMeas :=
    (hcont.aestronglyMeasurable hU.measurableSet).mono_measure
      (Measure.restrict_mono (cylinderSet_subset_cylinderClosure.trans hc) le_rfl)
  obtain ⟨C, hC⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn (hcont.mono hc)
  refine MemLp.of_bound haes C ?_
  filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
  exact hC x (cylinderSet_subset_cylinderClosure hx)

lemma velGradOfField_contDiffOn_zero {U : Set Vec3} (hU : IsOpen U) {v : Vec3 → Vec3}
    (hv : ContDiffOn ℝ 1 v U) :
    ContDiffOn ℝ 0 (fun x i j ↦ velGradOfField v x i j) U := by
  rw [contDiffOn_pi]; intro i
  rw [contDiffOn_pi]; intro j
  have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv).fderiv_of_isOpen
    hU (m := 0) (by norm_num)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    (toDual ℝ Vec3).symm.contDiff).comp_contDiffOn hfd

lemma continuousOn_velGradNorm_of_contDiffOn {U : Set Vec3} (hU : IsOpen U)
    {v : Vec3 → Vec3} (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (fun x ↦ velGradNorm (velGradOfField v x)) U := by
  have hcd := (velGradOfField_contDiffOn_zero hU hv).continuousOn
  exact ContinuousOn.sqrt (continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun j ↦
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hcd)).pow 2)

/-- Space $\mathscr{V}$ of smooth divergence-free vector fields on $\overline{D}$ satisfying
$\psi = 0$ on $\Gamma_V$ and $\psi \cdot n = 0$ on $\Gamma_H$. -/
def scriptV : Submodule ℝ (Vec3 → Vec3) where
  carrier :=
    {ψ : Vec3 → Vec3 |
      (∃ U : Set Vec3, IsOpen U ∧ cylinderClosure ⊆ U ∧ ContDiffOn ℝ ∞ ψ U) ∧
      (∀ x ∈ cylinderSet, TauCeti.PDE.pointwiseDiv ψ x = 0) ∧
      (∀ x ∈ verticalBoundary, ψ x = 0) ∧
      (∀ x ∈ horizontalBoundary, ⟪ψ x, horizontalNormal x⟫_ℝ = 0)}
  zero_mem' := by
    refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, ?_, ?_, ?_⟩
    · intro x _; exact TauCeti.PDE.pointwiseDiv_zero x
    · intro x _; rfl
    · intro x _; exact inner_zero_left _
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨⟨U₁, hU₁, hc₁, hcd₁⟩, hdiv₁, hV₁, hH₁⟩ ⟨⟨U₂, hU₂, hc₂, hcd₂⟩, hdiv₂, hV₂, hH₂⟩
    refine ⟨⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hc₁ hc₂,
      (hcd₁.mono inter_subset_left).add (hcd₂.mono inter_subset_right)⟩, ?_, ?_, ?_⟩
    · intro x hx
      have h1 : DifferentiableAt ℝ ψ₁ x :=
        (hcd₁.differentiableOn (by simp)).differentiableAt
          (hU₁.mem_nhds (hc₁ (cylinderSet_subset_cylinderClosure hx)))
      have h2 : DifferentiableAt ℝ ψ₂ x :=
        (hcd₂.differentiableOn (by simp)).differentiableAt
          (hU₂.mem_nhds (hc₂ (cylinderSet_subset_cylinderClosure hx)))
      change TauCeti.PDE.pointwiseDiv (fun y ↦ ψ₁ y + ψ₂ y) x = 0
      rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_add h1 h2]
      have hadd : ((fderiv ℝ ψ₁ x + fderiv ℝ ψ₂ x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
          (fderiv ℝ ψ₁ x : Vec3 →ₗ[ℝ] Vec3) + (fderiv ℝ ψ₂ x : Vec3 →ₗ[ℝ] Vec3) := rfl
      rw [hadd, map_add, ← TauCeti.PDE.pointwiseDiv_apply, ← TauCeti.PDE.pointwiseDiv_apply,
        hdiv₁ x hx, hdiv₂ x hx, add_zero]
    · intro x hx; simp [Pi.add_apply, hV₁ x hx, hV₂ x hx]
    · intro x hx; simp [Pi.add_apply, inner_add_left, hH₁ x hx, hH₂ x hx]
  smul_mem' := by
    rintro c ψ ⟨⟨U, hU, hc, hcd⟩, hdiv, hV, hH⟩
    refine ⟨⟨U, hU, hc, contDiffOn_const.smul hcd⟩, ?_, ?_, ?_⟩
    · intro x hx
      have h1 : DifferentiableAt ℝ ψ x :=
        (hcd.differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds (hc (cylinderSet_subset_cylinderClosure hx)))
      change TauCeti.PDE.pointwiseDiv (c • ψ) x = 0
      rw [TauCeti.PDE.pointwiseDiv_apply, (h1.hasFDerivAt.const_smul c).fderiv]
      have hsm : ((c • fderiv ℝ ψ x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
          c • (fderiv ℝ ψ x : Vec3 →ₗ[ℝ] Vec3) := rfl
      rw [hsm, map_smul, ← TauCeti.PDE.pointwiseDiv_apply, hdiv x hx, smul_zero]
    · intro x hx; simp [Pi.smul_apply, hV x hx]
    · intro x hx; simp [Pi.smul_apply, inner_smul_left, hH x hx]

theorem mem_scriptV_iff {ψ : Vec3 → Vec3} :
    ψ ∈ scriptV ↔
      (∃ U : Set Vec3, IsOpen U ∧ cylinderClosure ⊆ U ∧ ContDiffOn ℝ ∞ ψ U) ∧
      (∀ x ∈ cylinderSet, TauCeti.PDE.pointwiseDiv ψ x = 0) ∧
      (∀ x ∈ verticalBoundary, ψ x = 0) ∧
      (∀ x ∈ horizontalBoundary, ⟪ψ x, horizontalNormal x⟫_ℝ = 0) := Iff.rfl

lemma scriptV_memLp (ψ : scriptV) : MemLp (ψ : Vec3 → Vec3) 2 cylDomainMeas := by
  obtain ⟨⟨U, hU, hc, hcd⟩, -, -, -⟩ := ψ.2
  exact memLp_of_contDiffOn_open_cylinderClosure hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top))

/-- Canonical linear embedding of $\mathscr{V}$ into $L^2(D; \mathbb{R}^3)$. -/
def toCylL2ₗ : scriptV →ₗ[ℝ] CylL2 where
  toFun ψ := (scriptV_memLp ψ).toLp (ψ : Vec3 → Vec3)
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [(scriptV_memLp (ψ₁ + ψ₂)).coeFn_toLp,
      (scriptV_memLp ψ₁).coeFn_toLp, (scriptV_memLp ψ₂).coeFn_toLp,
      Lp.coeFn_add ((scriptV_memLp ψ₁).toLp _) ((scriptV_memLp ψ₂).toLp _)] with x h12 h1 h2 ha
    rw [h12, ha, Pi.add_apply, h1, h2]; rfl
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [(scriptV_memLp (c • ψ)).coeFn_toLp, (scriptV_memLp ψ).coeFn_toLp,
      Lp.coeFn_smul c ((scriptV_memLp ψ).toLp _)] with x hc1 hc2 hs
    rw [hc1, RingHom.id_apply, hs, Pi.smul_apply, hc2]; rfl

theorem toCylL2ₗ_coeFn_ae (ψ : scriptV) :
    (toCylL2ₗ ψ : Vec3 → Vec3) =ᵐ[cylDomainMeas] (ψ : Vec3 → Vec3) :=
  (scriptV_memLp ψ).coeFn_toLp

/-- Canonical $W^{1,2}(D; \mathbb{R}^3)$ lift of any field $v \in C^1(U)$ ($U \supseteq
\overline{D}$ open). -/
def toCylH1OfContDiff {v : Vec3 → Vec3} {U : Set Vec3} (hU : IsOpen U) (hc : cylinderClosure ⊆ U)
    (hv : ContDiffOn ℝ 1 v U) : CylH1Ambient :=
  WithLp.toLp 2 fun i ↦
    Classical.choose
      (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := cylinderDomain) (p := 2) hU
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv)
        isCompact_cylinderClosure cylinderSet_subset_cylinderClosure hc)

theorem toCylH1OfContDiff_value_ae {v : Vec3 → Vec3} {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) (hv : ContDiffOn ℝ 1 v U) (i : Fin 3) :
    TauCeti.W1p.value (toCylH1OfContDiff hU hc hv i) =ᵐ[cylDomainMeas] fun x ↦ v x i :=
  (Classical.choose_spec
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := cylinderDomain) (p := 2) hU
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv)
      isCompact_cylinderClosure cylinderSet_subset_cylinderClosure hc)).1

theorem toCylH1OfContDiff_gradient_ae {v : Vec3 → Vec3} {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) (hv : ContDiffOn ℝ 1 v U) (i : Fin 3) :
    TauCeti.W1p.gradient (toCylH1OfContDiff hU hc hv i) =ᵐ[cylDomainMeas]
      ∇ (fun x ↦ v x i) :=
  (Classical.choose_spec
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := cylinderDomain) (p := 2) hU
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv)
      isCompact_cylinderClosure cylinderSet_subset_cylinderClosure hc)).2

theorem toCylH1OfContDiff_congr_on_cyl {v₁ v₂ : Vec3 → Vec3} {U₁ U₂ : Set Vec3}
    (hU₁ : IsOpen U₁) (hc₁ : cylinderClosure ⊆ U₁) (hv₁ : ContDiffOn ℝ 1 v₁ U₁)
    (hU₂ : IsOpen U₂) (hc₂ : cylinderClosure ⊆ U₂) (hv₂ : ContDiffOn ℝ 1 v₂ U₂)
    (heq : ∀ x ∈ cylinderSet, v₁ x = v₂ x) :
    toCylH1OfContDiff hU₁ hc₁ hv₁ = toCylH1OfContDiff hU₂ hc₂ hv₂ := by
  refine PiLp.ext fun i ↦ ?_
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  filter_upwards [toCylH1OfContDiff_value_ae hU₁ hc₁ hv₁ i,
    toCylH1OfContDiff_value_ae hU₂ hc₂ hv₂ i,
    ae_restrict_mem measurableSet_cylinderSet] with x h1 h2 hx
  exact h1.trans ((congrArg (fun u : Vec3 ↦ u i) (heq x hx)).trans h2.symm)

/-- Canonical $H^1(D; \mathbb{R}^3)$ embedding of a smooth test field $\psi \in \mathscr{V}$. -/
def scriptVToH1 (ψ : scriptV) : CylH1Ambient := by
  classical
  have h : ∃ U : Set Vec3, IsOpen U ∧ cylinderClosure ⊆ U ∧ ContDiffOn ℝ ∞ (ψ : Vec3 → Vec3) U :=
    ψ.2.1
  exact toCylH1OfContDiff h.choose_spec.1 h.choose_spec.2.1
    (h.choose_spec.2.2.of_le (WithTop.coe_le_coe.mpr le_top))

theorem scriptVToH1_eq {ψ : scriptV} {U : Set Vec3} (hU : IsOpen U) (hc : cylinderClosure ⊆ U)
    (hcd : ContDiffOn ℝ 1 (ψ : Vec3 → Vec3) U) :
    scriptVToH1 ψ = toCylH1OfContDiff hU hc hcd := by
  classical
  have h : ∃ U' : Set Vec3, IsOpen U' ∧ cylinderClosure ⊆ U' ∧
      ContDiffOn ℝ ∞ (ψ : Vec3 → Vec3) U' := ψ.2.1
  change toCylH1OfContDiff h.choose_spec.1 h.choose_spec.2.1
    (h.choose_spec.2.2.of_le (WithTop.coe_le_coe.mpr le_top)) = toCylH1OfContDiff hU hc hcd
  exact toCylH1OfContDiff_congr_on_cyl _ _ _ hU hc hcd fun _ _ ↦ rfl

theorem scriptVToH1_value_ae (ψ : scriptV) (i : Fin 3) :
    TauCeti.W1p.value (scriptVToH1 ψ i) =ᵐ[cylDomainMeas] fun x ↦ (ψ : Vec3 → Vec3) x i := by
  obtain ⟨⟨U, hU, hc, hcd⟩, -, -, -⟩ := ψ.2
  have h1 : ContDiffOn ℝ 1 (ψ : Vec3 → Vec3) U := hcd.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [scriptVToH1_eq hU hc h1]
  exact toCylH1OfContDiff_value_ae hU hc h1 i

/-- Canonical linear embedding of $\mathscr{V}$ into $H^1(D; \mathbb{R}^3)$. -/
def toCylH1ₗ : scriptV →ₗ[ℝ] CylH1Ambient :=
  { toFun := scriptVToH1
    map_add' := fun ψ₁ ψ₂ ↦ by
      refine PiLp.ext fun i ↦ ?_
      apply TauCeti.W1p.ext_value
      apply Lp.ext
      rw [PiLp.add_apply]
      filter_upwards [scriptVToH1_value_ae (ψ₁ + ψ₂) i,
        TauCeti.W1p.value_add_ae (scriptVToH1 ψ₁ i) (scriptVToH1 ψ₂ i),
        scriptVToH1_value_ae ψ₁ i, scriptVToH1_value_ae ψ₂ i] with x ha hb hc hd
      exact ha.trans ((show ((ψ₁ + ψ₂ : scriptV) : Vec3 → Vec3) x i =
        (ψ₁ : Vec3 → Vec3) x i + (ψ₂ : Vec3 → Vec3) x i from rfl).trans
          (by rw [← hc, ← hd, hb]; simp [Pi.add_apply]))
    map_smul' := fun c ψ ↦ by
      refine PiLp.ext fun i ↦ ?_
      apply TauCeti.W1p.ext_value
      apply Lp.ext
      rw [RingHom.id_apply, PiLp.smul_apply]
      filter_upwards [scriptVToH1_value_ae (c • ψ) i,
        TauCeti.W1p.value_smul_ae c (scriptVToH1 ψ i),
        scriptVToH1_value_ae ψ i] with x ha hb hc
      exact ha.trans ((show ((c • ψ : scriptV) : Vec3 → Vec3) x i =
        c * (ψ : Vec3 → Vec3) x i from rfl).trans
          (by rw [← hc, hb]; simp [Pi.smul_apply, smul_eq_mul])) }

theorem toCylH1ₗ_eq_toCylH1OfContDiff (ψ : scriptV) {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) (hcd : ContDiffOn ℝ 1 (ψ : Vec3 → Vec3) U) :
    toCylH1ₗ ψ = toCylH1OfContDiff hU hc hcd :=
  scriptVToH1_eq hU hc hcd

theorem toCylH1ₗ_value_ae (ψ : scriptV) (i : Fin 3) :
    TauCeti.W1p.value (toCylH1ₗ ψ i) =ᵐ[cylDomainMeas] fun x ↦ (ψ : Vec3 → Vec3) x i := by
  obtain ⟨⟨U, hU, hc, hcd⟩, -, -, -⟩ := ψ.2
  rw [toCylH1ₗ_eq_toCylH1OfContDiff ψ hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top))]
  exact toCylH1OfContDiff_value_ae hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top)) i

theorem toCylH1ₗ_gradient_ae (ψ : scriptV) (i : Fin 3) :
    TauCeti.W1p.gradient (toCylH1ₗ ψ i) =ᵐ[cylDomainMeas] ∇ (fun x ↦ (ψ : Vec3 → Vec3) x i) := by
  obtain ⟨⟨U, hU, hc, hcd⟩, -, -, -⟩ := ψ.2
  rw [toCylH1ₗ_eq_toCylH1OfContDiff ψ hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top))]
  exact toCylH1OfContDiff_gradient_ae hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top)) i

/-- Closed subspace $H \subset L^2(D; \mathbb{R}^3)$, the $L^2$-closure of $\mathscr{V}$. -/
def HSubmodule : ClosedSubmodule ℝ CylL2 :=
  (LinearMap.range toCylL2ₗ).closure

/-- Closed subspace $V \subset H^1(D; \mathbb{R}^3)$, the $H^1$-closure of $\mathscr{V}$. -/
def VSubmodule : ClosedSubmodule ℝ CylH1Ambient :=
  (LinearMap.range toCylH1ₗ).closure

/-- The Hilbert space $H$. -/
abbrev CylH : Type :=
  HSubmodule.toSubmodule

/-- The Hilbert space $V$. -/
abbrev CylV : Type :=
  VSubmodule.toSubmodule

instance : CompleteSpace CylH := HSubmodule.isClosed.completeSpace_coe
instance : CompleteSpace CylV := VSubmodule.isClosed.completeSpace_coe

/-- Pointwise weak spatial gradient array $G(w)(x)_{i,j} = (\nabla w_i(x))_j$ of an element
$w \in H^1(D; \mathbb{R}^3)$. -/
def weakGrad (w : CylH1Ambient) (x : Vec3) : VelGrad3 :=
  fun i j ↦ TauCeti.W1p.gradient (w i) x j

theorem weakGrad_def (w : CylH1Ambient) (x : Vec3) (i j : Fin 3) :
    weakGrad w x i j = TauCeti.W1p.gradient (w i) x j := rfl

theorem weakGrad_toCylH1OfContDiff_ae {v : Vec3 → Vec3} {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) (hv : ContDiffOn ℝ 1 v U) :
    weakGrad (toCylH1OfContDiff hU hc hv) =ᵐ[cylDomainMeas] velGradOfField v := by
  have hall : ∀ᵐ x ∂cylDomainMeas, ∀ i : Fin 3,
      TauCeti.W1p.gradient (toCylH1OfContDiff hU hc hv i) x = ∇ (fun y ↦ v y i) x :=
    ae_all_iff.mpr fun i ↦ toCylH1OfContDiff_gradient_ae hU hc hv i
  filter_upwards [hall] with x hx
  ext i j
  rw [weakGrad_def, velGradOfField_def, hx i]

theorem weakGrad_toCylH1ₗ_ae (ψ : scriptV) :
    weakGrad (toCylH1ₗ ψ) =ᵐ[cylDomainMeas] velGradOfField (ψ : Vec3 → Vec3) := by
  obtain ⟨⟨U, hU, hc, hcd⟩, -, -, -⟩ := ψ.2
  rw [toCylH1ₗ_eq_toCylH1OfContDiff ψ hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top))]
  exact weakGrad_toCylH1OfContDiff_ae hU hc (hcd.of_le (WithTop.coe_le_coe.mpr le_top))

/-- Continuous bilinear gradient pairing $\int_D \nabla w_1 : \nabla w_2\,dx$ on $H^1(D;
\mathbb{R}^3)$. -/
def cylH1GradInner (w₁ w₂ : CylH1Ambient) : ℝ :=
  ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (w₂ i)⟫_ℝ

theorem cylH1GradInner_def (w₁ w₂ : CylH1Ambient) :
    cylH1GradInner w₁ w₂ =
      ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (w₂ i)⟫_ℝ := rfl

/-- Squared Dirichlet gradient seminorm $\int_D |\nabla w|^2\,dx$ on $H^1(D; \mathbb{R}^3)$. -/
def cylH1GradSq (w : CylH1Ambient) : ℝ :=
  ∑ i : Fin 3, ‖TauCeti.W1p.gradient (w i)‖ ^ 2

theorem cylH1GradSq_def (w : CylH1Ambient) :
    cylH1GradSq w = ∑ i : Fin 3, ‖TauCeti.W1p.gradient (w i)‖ ^ 2 := rfl

theorem cylH1GradInner_self (w : CylH1Ambient) : cylH1GradInner w w = cylH1GradSq w := by
  simp only [cylH1GradInner, cylH1GradSq, real_inner_self_eq_norm_sq]

theorem cylH1GradSq_nonneg (w : CylH1Ambient) : 0 ≤ cylH1GradSq w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem cylH1GradInner_eq_integral (w₁ w₂ : CylH1Ambient) :
    cylH1GradInner w₁ w₂ =
      ∫ x in cylinderSet, velGradPairing (weakGrad w₁ x) (weakGrad w₂ x) := by
  have hint (i : Fin 3) :
      Integrable (fun x ↦ ⟪TauCeti.W1p.gradient (w₁ i) x, TauCeti.W1p.gradient (w₂ i) x⟫_ℝ)
        cylDomainMeas :=
    L2.integrable_inner (TauCeti.W1p.gradient (w₁ i)) (TauCeti.W1p.gradient (w₂ i))
  have hrow (i : Fin 3) (x : Vec3) :
      ⟪TauCeti.W1p.gradient (w₁ i) x, TauCeti.W1p.gradient (w₂ i) x⟫_ℝ =
        ∑ j : Fin 3, weakGrad w₁ x i j * weakGrad w₂ x i j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, weakGrad_def, mul_comm]
  have hinner : ∀ i : Fin 3,
      ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (w₂ i)⟫_ℝ =
        ∫ x, ∑ j : Fin 3, weakGrad w₁ x i j * weakGrad w₂ x i j ∂cylDomainMeas := fun i ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hrow i x)
  have hint_sum (i : Fin 3) :
      Integrable (fun x ↦ ∑ j : Fin 3, weakGrad w₁ x i j * weakGrad w₂ x i j) cylDomainMeas :=
    (hint i).congr (Filter.Eventually.of_forall fun x ↦ hrow i x)
  simp_rw [cylH1GradInner, hinner]
  rw [← integrable_sum_fin3 hint_sum]
  rfl

theorem cylH1GradSq_eq_integral (w : CylH1Ambient) :
    cylH1GradSq w = ∫ x in cylinderSet, velGradNormSq (weakGrad w x) := by
  rw [← cylH1GradInner_self, cylH1GradInner_eq_integral]
  refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
  simp only [velGradPairing_apply, velGradNormSq_apply, sq]

theorem abs_cylH1GradInner_le (w₁ w₂ : CylH1Ambient) :
    |cylH1GradInner w₁ w₂| ≤ ‖w₁‖ * ‖w₂‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i ↦ ‖w₁.ofLp i‖) (fun i ↦ ‖w₂.ofLp i‖)
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, ‖w₁.ofLp i‖ * ‖w₂.ofLp i‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq_le : (∑ i : Fin 3, ‖w₁.ofLp i‖ * ‖w₂.ofLp i‖) ^ 2 ≤ (‖w₁‖ * ‖w₂‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact hcs
  have hle : ∑ i : Fin 3, ‖w₁.ofLp i‖ * ‖w₂.ofLp i‖ ≤ ‖w₁‖ * ‖w₂‖ :=
    (sq_le_sq₀ hsum_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq_le
  calc |∑ i : Fin 3, ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (w₂ i)⟫_ℝ|
      ≤ ∑ i : Fin 3, |⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (w₂ i)⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ‖TauCeti.W1p.gradient (w₁ i)‖ * ‖TauCeti.W1p.gradient (w₂ i)‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
    _ ≤ ∑ i : Fin 3, ‖w₁.ofLp i‖ * ‖w₂.ofLp i‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (TauCeti.W1p.norm_gradient_le _)
          (TauCeti.W1p.norm_gradient_le _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖w₁‖ * ‖w₂‖ := hle

theorem continuous_cylH1GradInner_right (w₁ : CylH1Ambient) :
    Continuous (fun w₂ : CylH1Ambient ↦ cylH1GradInner w₁ w₂) := by
  let L : CylH1Ambient →ₗ[ℝ] ℝ :=
    { toFun := fun w₂ ↦ cylH1GradInner w₁ w₂
      map_add' := fun u v ↦ by
        simp only [cylH1GradInner]
        have h (i : Fin 3) :
            ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient ((u + v).ofLp i)⟫_ℝ =
              ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (u.ofLp i)⟫_ℝ +
                ⟪TauCeti.W1p.gradient (w₁ i), TauCeti.W1p.gradient (v.ofLp i)⟫_ℝ := by
          rw [PiLp.add_apply, TauCeti.W1p.gradient_add, inner_add_right]
        simp_rw [h, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [cylH1GradInner, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hgrad : TauCeti.W1p.gradient ((c • u).ofLp i) =
            c • TauCeti.W1p.gradient (u.ofLp i) := by
          rw [PiLp.smul_apply, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
        rw [hgrad, inner_smul_right] }
  exact (L.mkContinuous ‖w₁‖ fun w₂ ↦ abs_cylH1GradInner_le w₁ w₂).continuous

theorem memLp_cylH1Value (w : CylH1Ambient) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ TauCeti.W1p.value (w i) x) 2 cylDomainMeas := by
  refine (memLp_piLp_iff (p := 2) (f := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
    TauCeti.W1p.value (w i) x)).mpr fun i ↦ ?_
  exact Lp.memLp (TauCeti.W1p.value (w i))

private lemma cylL2_norm_sq_eq_integral (u : CylL2) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂cylDomainMeas := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Continuous linear value embedding $H^1(D; \mathbb{R}^3) \to L^2(D; \mathbb{R}^3)$. -/
def cylH1Value : CylH1Ambient →L[ℝ] CylL2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_cylH1Value w).toLp _
      map_add' := fun w₁ w₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cylH1Value (w₁ + w₂)).coeFn_toLp,
          (memLp_cylH1Value w₁).coeFn_toLp, (memLp_cylH1Value w₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_cylH1Value w₁).toLp _) ((memLp_cylH1Value w₂).toLp _),
          ae_all_iff.mpr fun i ↦ TauCeti.W1p.value_add_ae (w₁ i) (w₂ i)]
          with x ha hb hc hd he
        rw [ha, hd, Pi.add_apply, hb, hc]
        ext i
        simp only [PiLp.add_apply, Pi.add_apply] at he ⊢
        exact he i
      map_smul' := fun c w ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cylH1Value (c • w)).coeFn_toLp,
          (memLp_cylH1Value w).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cylH1Value w).toLp _),
          ae_all_iff.mpr fun i ↦ TauCeti.W1p.value_smul_ae c (w i)]
          with x ha hb hc hd
        rw [ha, RingHom.id_apply, hc, Pi.smul_apply, hb]
        ext i
        simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
        exact hd i }
    1
    (fun w ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), cylL2_norm_sq_eq_integral]
      have hcomp (i : Fin 3) :
          ‖TauCeti.W1p.value (w i)‖ ^ 2 =
            ∫ x, (TauCeti.W1p.value (w i) x) ^ 2 ∂cylDomainMeas := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp [sq])
      have hint_comp (i : Fin 3) :
          Integrable (fun x ↦ (TauCeti.W1p.value (w i) x) ^ 2) cylDomainMeas := by
        refine ((Lp.memLp (TauCeti.W1p.value (w i))).integrable_norm_pow two_ne_zero).congr ?_
        filter_upwards with x
        simp [Real.norm_eq_abs, sq_abs]
      have hint_eq :
          ∫ x, ‖((memLp_cylH1Value w).toLp _ : Vec3 → Vec3) x‖ ^ 2 ∂cylDomainMeas =
            ∑ i : Fin 3, ‖TauCeti.W1p.value (w i)‖ ^ 2 := by
        simp_rw [hcomp]
        rw [← integrable_sum_fin3 hint_comp]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_cylH1Value w).coeFn_toLp] with x hx
        rw [hx, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      change ∫ x, ‖((memLp_cylH1Value w).toLp _ : Vec3 → Vec3) x‖ ^ 2 ∂cylDomainMeas ≤ ‖w‖ ^ 2
      rw [hint_eq, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le _) 2)

theorem cylH1Value_coeFn_ae (w : CylH1Ambient) :
    (cylH1Value w : Vec3 → Vec3) =ᵐ[cylDomainMeas]
      fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ TauCeti.W1p.value (w i) x :=
  (memLp_cylH1Value w).coeFn_toLp

theorem cylH1Value_toCylH1OfContDiff {v : Vec3 → Vec3} {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) (hv : ContDiffOn ℝ 1 v U) :
    (cylH1Value (toCylH1OfContDiff hU hc hv) : Vec3 → Vec3) =ᵐ[cylDomainMeas] v := by
  have hall : ∀ᵐ x ∂cylDomainMeas, ∀ i : Fin 3,
      TauCeti.W1p.value (toCylH1OfContDiff hU hc hv i) x = v x i :=
    ae_all_iff.mpr fun i ↦ toCylH1OfContDiff_value_ae hU hc hv i
  filter_upwards [cylH1Value_coeFn_ae (toCylH1OfContDiff hU hc hv), hall] with x hx1 hx2
  rw [hx1]
  ext i
  exact hx2 i

theorem cylH1Value_toCylH1ₗ (ψ : scriptV) :
    cylH1Value (toCylH1ₗ ψ) = toCylL2ₗ ψ := by
  apply Lp.ext
  have hall : ∀ᵐ x ∂cylDomainMeas, ∀ i : Fin 3,
      TauCeti.W1p.value (toCylH1ₗ ψ i) x = (ψ : Vec3 → Vec3) x i :=
    ae_all_iff.mpr fun i ↦ toCylH1ₗ_value_ae ψ i
  filter_upwards [cylH1Value_coeFn_ae (toCylH1ₗ ψ), hall, toCylL2ₗ_coeFn_ae ψ]
      with x hx1 hx2 hx3
  rw [hx1, hx3]
  ext i
  exact hx2 i

theorem norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq (w : CylH1Ambient) :
    ‖w‖ ^ 2 = ‖cylH1Value w‖ ^ 2 + cylH1GradSq w := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm (i : Fin 3) :
      ‖w.ofLp i‖ ^ 2 = ‖TauCeti.W1p.value (w i)‖ ^ 2 + ‖TauCeti.W1p.gradient (w i)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w i)
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [cylL2_norm_sq_eq_integral (cylH1Value w)]
  have hcomp (i : Fin 3) :
      ‖TauCeti.W1p.value (w i)‖ ^ 2 =
        ∫ x, (TauCeti.W1p.value (w i) x) ^ 2 ∂cylDomainMeas := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have hint_comp (i : Fin 3) :
      Integrable (fun x ↦ (TauCeti.W1p.value (w i) x) ^ 2) cylDomainMeas := by
    refine ((Lp.memLp (TauCeti.W1p.value (w i))).integrable_norm_pow two_ne_zero).congr ?_
    filter_upwards with x
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hcomp]
  rw [← integrable_sum_fin3 hint_comp]
  refine (integral_congr_ae ?_).symm
  filter_upwards [cylH1Value_coeFn_ae w] with x hx
  rw [hx, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem cylH1Value_injective : Function.Injective cylH1Value := by
  intro w₁ w₂ h
  refine PiLp.ext fun i ↦ ?_
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have h_ae : (cylH1Value w₁ : Vec3 → Vec3) =ᵐ[cylDomainMeas] (cylH1Value w₂ : Vec3 → Vec3) :=
    Lp.ext_iff.mp h
  filter_upwards [cylH1Value_coeFn_ae w₁, cylH1Value_coeFn_ae w₂, h_ae] with x hx1 hx2 hxeq
  have h1 : (cylH1Value w₁ : Vec3 → Vec3) x i = TauCeti.W1p.value (w₁.ofLp i) x := by
    simpa using congrArg (fun v : Vec3 ↦ v i) hx1
  have h2 : (cylH1Value w₂ : Vec3 → Vec3) x i = TauCeti.W1p.value (w₂.ofLp i) x := by
    simpa using congrArg (fun v : Vec3 ↦ v i) hx2
  exact h1.symm.trans ((congrArg (fun v : Vec3 ↦ v i) hxeq).trans h2)

theorem norm_cylH1Value_le (w : CylH1Ambient) : ‖cylH1Value w‖ ≤ ‖w‖ := by
  have hsq : ‖cylH1Value w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq w]
    linarith [cylH1GradSq_nonneg w]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuous injective linear embedding $V \hookrightarrow H$. -/
def h1ToL2 : CylV →L[ℝ] CylH :=
  let T : CylV →ₗ[ℝ] CylH :=
    { toFun := fun w ↦ ⟨cylH1Value w.1, by
        have hmem : (w.1 : CylH1Ambient) ∈ (VSubmodule : Set CylH1Ambient) := w.2
        have hcl' : (w.1 : CylH1Ambient) ∈ closure (Set.range toCylH1ₗ) := by
          change (w.1 : CylH1Ambient) ∈
            ((LinearMap.range toCylH1ₗ).topologicalClosure : Set CylH1Ambient) at hmem
          rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at hmem
        have himg : cylH1Value (w.1 : CylH1Ambient) ∈ closure (cylH1Value '' Set.range toCylH1ₗ) :=
          image_closure_subset_closure_image cylH1Value.continuous ⟨w.1, hcl', rfl⟩
        have hsub : cylH1Value '' Set.range toCylH1ₗ ⊆ (HSubmodule : Set CylL2) := by
          rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
          rw [cylH1Value_toCylH1ₗ]
          exact Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩)
        exact HSubmodule.isClosed.closure_subset_iff.mpr hsub himg⟩
      map_add' := fun u v ↦ Subtype.ext (cylH1Value.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (cylH1Value.map_smul c u.1) }
  T.mkContinuous 1 fun w ↦ by
    change ‖cylH1Value w.1‖ ≤ 1 * ‖w.1‖
    rw [one_mul]
    exact norm_cylH1Value_le w.1

theorem h1ToL2_injective : Function.Injective h1ToL2 := by
  intro u v h
  exact Subtype.ext (cylH1Value_injective (congrArg (fun x : CylH ↦ (x : CylL2)) h))

end Papers.arxiv_2608_11553

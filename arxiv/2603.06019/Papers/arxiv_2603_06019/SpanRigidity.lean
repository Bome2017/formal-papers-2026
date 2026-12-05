module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import PaperLib.Analysis.ODE.MeasureDifferential.NodalStructure
public import Papers.arxiv_2603_06019.BallVariational
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 2D Eigenpair Span Rigidity and Uniqueness on `S_1[r]`

Extracts the 2D eigenpair span rigidity and maximizer uniqueness proof for `arXiv:2603.06019`
(`Section 3`, Proof of Theorem 1.1, lines 960–973): if two `L^1([0, 1])` potentials share the
2-dimensional span of their first two Dirichlet eigenfunctions, they differ almost everywhere by a
constant; combined with Ky Fan's 2-sum variational characterization and ball-sphere
equality, the maximizer `\check{q}_r \in S_1[r]` is unique.

## Main declarations

* `Papers.arxiv_2603_06019.H10Main`: homogeneous Sobolev space `H_0^1(0, 1)`.
* `Papers.arxiv_2603_06019.exists_orthoEigenpair_mde`: existence of an orthonormal first two
  eigenfunctions pair for any Radon signed measure on `[0, 1]`.
* `Papers.arxiv_2603_06019.mdeIntegral_radonMeasureOfLp_Icc`: integral formula for
  `radonMeasureOfLp q` against a continuous function on `[0, 1]`.
* `Papers.arxiv_2603_06019.sturmForm_radonMeasureOfLp_convex_half`: midpoint affinity of the
  Sturm-Liouville quadratic form in the `L^1([0, 1])` potential.
* `Papers.arxiv_2603_06019.ae_eq_sub_const_of_span_eigenpair_eq`: 2D eigenpair span rigidity.
* `Papers.arxiv_2603_06019.eq_of_span_eigenpair_eq_of_potEigSum_eq`: equality from shared
  2-dimensional eigenfunction span and equal 2-sum.
* `Papers.arxiv_2603_06019.eq_of_maximizer_eigSumL1`: uniqueness of the maximizer on `S_1[r]`.

## Source correspondence

* `sum-max-v1.tex`: Theorem 1.1 (`\label{M21}`,
  lines 331–336) and Proof of Theorem 1.1 (`\label{lam}`, lines 960–973).

## Formalization notes

None.
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsProbabilityMeasureIccSpan :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Homogeneous Sobolev space `H_0^1(0, 1)` on the unit interval `(0, 1)`. -/
abbrev H10Main := TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

/-! ### 1. 2D Eigenpair Span Rigidity and Uniqueness on `S_1[r]` -/

/-- Existence of an `L^2`-orthonormal pair `(u, v)` in `H_0^1(0, 1)` of first two eigenfunctions
for any Radon signed measure `μ` on `[0, 1]`. -/
theorem exists_orthoEigenpair_mde (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) :
    ∃ u v : H10Main,
      ‖TauCeti.W1p0.valueL u‖ = 1 ∧
      ‖TauCeti.W1p0.valueL v‖ = 1 ∧
      ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ = 0 ∧
      (∀ w : H10Main, ODE.sturmForm zero_lt_one μ u w =
        ODE.mdeEigenvalue zero_lt_one μ 0 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL w⟫_ℝ) ∧
      (∀ w : H10Main, ODE.sturmForm zero_lt_one μ v w =
        ODE.mdeEigenvalue zero_lt_one μ 1 * ⟪TauCeti.W1p0.valueL v, TauCeti.W1p0.valueL w⟫_ℝ) := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ
  refine ⟨eigvec 0, eigvec 1, ?_, ?_, ?_, heig 0, heig 1⟩
  · rw [hval 0]; exact basis.orthonormal.1 0
  · rw [hval 1]; exact basis.orthonormal.1 1
  · rw [hval 0, hval 1]; exact basis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)

private lemma inner_valueL_eq_setIntegral_Icc (u w : H10Main) :
    ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL w⟫_ℝ =
      ∫ t in Icc (0 : ℝ) 1,
        ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
          ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t) := by
  rw [ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- Integration against the Radon signed measure induced by `q ∈ L^1([0, 1])` equals the
Lebesgue integral against `q` for any function continuous on `[0, 1]`. -/
theorem mdeIntegral_radonMeasureOfLp_Icc
    (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ODE.mdeIntegral (radonMeasureOfLp q) f (Icc (0 : ℝ) 1) =
      ∫ t in Icc (0 : ℝ) 1, (q : ℝ → ℝ) t * f t := by
  rw [radonMeasureOfLp_def,
    ODE.mdeIntegral_radonSignedMeasureOfIntegrable (integrableOn_of_lp q) hf measurableSet_Icc,
    inter_self]

private lemma ae_eq_zero_Icc_of_forall_h10_integral_eq_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume)
    (horth : ∀ w : H10Main, ∫ t in Icc (0 : ℝ) 1,
      g t * ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t) = 0) :
    g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hg_loc : LocallyIntegrableOn g (Ioo (0 : ℝ) 1) volume :=
    (hg.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  have hae_ioo := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc
    fun ψ hψ hψc hψs ↦ by
      let φ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ) := ⟨ψ, hψ, hψc, hψs⟩
      let w : H10Main :=
        ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have hw_rep : ∀ t ∈ Icc (0 : ℝ) 1,
          ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t) = ψ t := by
        let ψC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ ψ x.1, hψ.continuous.comp continuous_subtype_val⟩
        have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w.1 = ψC := by
          rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one w.1 ψC]
          filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
            (Omega := (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ)) (p := 2) φ,
            ae_restrict_mem measurableSet_Ioo] with t ht hm
          rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]
          exact ht
        intro t ht
        rw [Set.projIcc_of_mem zero_le_one ht, ODE.h10RepL_apply, hrep]; rfl
      have hcompl : ∀ t ∉ Icc (0 : ℝ) 1, ψ t • g t = 0 := fun t ht ↦ by
        have hψ0 : ψ t = 0 := by
          by_contra hne
          exact ht (Ioo_subset_Icc_self (hψs (subset_tsupport ψ hne)))
        simp [hψ0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      refine (setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_).trans (horth w)
      rw [smul_eq_mul, ← hw_rep t ht, mul_comm]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have hbd_null : volume ({0, 1} : Set ℝ) = 0 :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume
  filter_upwards [hae_ioo, compl_mem_ae_iff.mpr hbd_null] with t ht hnot htIcc
  exact ht ⟨lt_of_le_of_ne htIcc.1 (fun h ↦ hnot (by simp [h.symm])),
    lt_of_le_of_ne htIcc.2 (fun h ↦ hnot (by simp [h]))⟩

private lemma eqOn_zero_Icc_of_continuousOn_ae_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hae : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf t₀ ht₀)
    (|f t₀| / 2) (half_pos (abs_pos.mpr hne))
  let a : ℝ := max 0 (t₀ - δ / 2)
  let b : ℝ := min 1 (t₀ + δ / 2)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have hIoo_sub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(le_max_left 0 _).trans hs.1.le, hs.2.le.trans (min_le_left 1 _)⟩
  have hpos_vol : volume.restrict (Icc (0 : ℝ) 1) (Ioo a b) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hmem_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), f s = 0 := hae
  obtain ⟨S, hS_ae, hS_zero⟩ := Filter.eventually_iff_exists_mem.mp hmem_ae
  have hne_inter : (Ioo a b ∩ S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_c : Ioo a b ⊆ Sᶜ := fun x hx hxS ↦
      Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hxS⟩
    exact hpos_vol (measure_mono_null hsub_c (mem_ae_iff.mp hS_ae))
  obtain ⟨s, hs_ioo, hsS⟩ := hne_inter
  have hfs0 : f s = 0 := hS_zero s hsS
  have hb := hδ_ball (hIoo_sub hs_ioo) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right 0 (t₀ - δ / 2)).trans hs_ioo.1.le,
      hs_ioo.2.le.trans (min_le_right 1 (t₀ + δ / 2))])
  rw [Real.dist_eq, hfs0, zero_sub, abs_neg] at hb
  linarith [abs_pos.mpr hne]

private lemma smul_comb_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c₁ c₂ a₁ b₁ a₂ b₂ : ℝ) (x y : V) :
    c₁ • (a₁ • x + b₁ • y) + c₂ • (a₂ • x + b₂ • y) =
      (c₁ * a₁ + c₂ * a₂) • x + (c₁ * b₁ + c₂ * b₂) • y := by
  module

private lemma inv_comb_of_ortho_matrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u₁ v₁ u₂ v₂ : V} {α β γ δ : ℝ}
    (hu₁ : α • u₂ + β • v₂ = u₁) (hv₁ : γ • u₂ + δ • v₂ = v₁)
    (hαγ : α ^ 2 + γ ^ 2 = 1) (hβδ : β ^ 2 + δ ^ 2 = 1)
    (hαβ_γδ : α * β + γ * δ = 0) (lam₂₀ lam₂₁ : ℝ) :
    ((α * lam₂₀) • u₂ + (β * lam₂₁) • v₂ =
      (α ^ 2 * lam₂₀ + β ^ 2 * lam₂₁) • u₁ + (α * γ * lam₂₀ + β * δ * lam₂₁) • v₁) ∧
    ((γ * lam₂₀) • u₂ + (δ * lam₂₁) • v₂ =
      (γ ^ 2 * lam₂₀ + δ ^ 2 * lam₂₁) • v₁ + (α * γ * lam₂₀ + β * δ * lam₂₁) • u₁) := by
  have hu₂ : u₂ = α • u₁ + γ • v₁ := by
    symm
    rw [← hu₁, ← hv₁, smul_comb_pair, show α * α + γ * γ = 1 by linarith [hαγ],
      hαβ_γδ, one_smul, zero_smul, add_zero]
  have hv₂ : v₂ = β • u₁ + δ • v₁ := by
    symm
    rw [← hu₁, ← hv₁, smul_comb_pair, show β * α + δ * γ = 0 by linarith [hαβ_γδ],
      show β * β + δ * δ = 1 by linarith [hβδ], zero_smul, one_smul, zero_add]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hu₂, hv₂]
    module
  · conv_lhs => rw [hu₂, hv₂]
    module

private lemma abstract_span_pair_form_diff {V M : Type*}
    [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A₁ A₂ : V → V → ℝ) (J : V → M)
    (hA₂_comb : ∀ (a b : ℝ) (x y w : V), A₂ (a • x + b • y) w = a * A₂ x w + b * A₂ y w)
    (hJ_zero : J 0 = 0)
    (hJ_comb : ∀ (a b : ℝ) (x y : V), J (a • x + b • y) = a • J x + b • J y)
    {u₁ v₁ u₂ v₂ : V} {lam₁₀ lam₁₁ lam₂₀ lam₂₁ : ℝ}
    (hu₁ : ‖J u₁‖ = 1) (hv₁ : ‖J v₁‖ = 1) (horth₁ : ⟪J u₁, J v₁⟫_ℝ = 0)
    (hu₁_eig : ∀ w, A₁ u₁ w = lam₁₀ * ⟪J u₁, J w⟫_ℝ)
    (hv₁_eig : ∀ w, A₁ v₁ w = lam₁₁ * ⟪J v₁, J w⟫_ℝ)
    (hu₂ : ‖J u₂‖ = 1) (hv₂ : ‖J v₂‖ = 1) (horth₂ : ⟪J u₂, J v₂⟫_ℝ = 0)
    (hu₂_eig : ∀ w, A₂ u₂ w = lam₂₀ * ⟪J u₂, J w⟫_ℝ)
    (hv₂_eig : ∀ w, A₂ v₂ w = lam₂₁ * ⟪J v₂, J w⟫_ℝ)
    (hu₁_comb : ∃ α β : ℝ, α • u₂ + β • v₂ = u₁)
    (hv₁_comb : ∃ γ δ : ℝ, γ • u₂ + δ • v₂ = v₁) :
    (u₁ ≠ 0 ∧ v₁ ≠ 0) ∧
      ∃ C₁ C₂ K : ℝ,
        (∀ w : V, A₁ u₁ w - A₂ u₁ w = C₁ * ⟪J u₁, J w⟫_ℝ - K * ⟪J v₁, J w⟫_ℝ) ∧
        (∀ w : V, A₁ v₁ w - A₂ v₁ w = C₂ * ⟪J v₁, J w⟫_ℝ - K * ⟪J u₁, J w⟫_ℝ) := by
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by rw [h0, hJ_zero, norm_zero] at hu₁; norm_num at hu₁
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by rw [h0, hJ_zero, norm_zero] at hv₁; norm_num at hv₁
  obtain ⟨α, β, hu₁_eq⟩ := hu₁_comb
  obtain ⟨γ, δ, hv₁_eq⟩ := hv₁_comb
  have horth₂' : ⟪J v₂, J u₂⟫_ℝ = 0 := by rw [real_inner_comm, horth₂]
  have hJ_inner (a b c d : ℝ) :
      ⟪J (a • u₂ + b • v₂), J (c • u₂ + d • v₂)⟫_ℝ = a * c + b * d := by
    rw [hJ_comb, hJ_comb, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₂, hv₂, horth₂, horth₂']
    ring
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h := hJ_inner α β α β; rw [hu₁_eq, real_inner_self_eq_norm_sq, hu₁] at h; linarith
  have hγδ : γ ^ 2 + δ ^ 2 = 1 := by
    have h := hJ_inner γ δ γ δ; rw [hv₁_eq, real_inner_self_eq_norm_sq, hv₁] at h; linarith
  have horth_c : α * γ + β * δ = 0 := by
    have h := hJ_inner α β γ δ; rw [hu₁_eq, hv₁_eq, horth₁] at h; linarith
  let det : ℝ := α * δ - β * γ
  have hdet_sq : det ^ 2 = 1 := by
    dsimp [det]; linear_combination (γ ^ 2 + δ ^ 2) * hαβ + hγδ - (α * γ + β * δ) * horth_c
  have hδ_eq : δ = α * det := by dsimp [det]; linear_combination -δ * hαβ + β * horth_c
  have hγ_eq : γ = -β * det := by dsimp [det]; linear_combination -γ * hαβ + α * horth_c
  have hαγ : α ^ 2 + γ ^ 2 = 1 := by rw [hγ_eq]; linear_combination hαβ + β ^ 2 * hdet_sq
  have hβδ : β ^ 2 + δ ^ 2 = 1 := by rw [hδ_eq]; linear_combination hαβ + α ^ 2 * hdet_sq
  have hαβ_γδ : α * β + γ * δ = 0 := by
    rw [hγ_eq, hδ_eq]; linear_combination -α * β * hdet_sq
  obtain ⟨h_inv₁, h_inv₂⟩ := inv_comb_of_ortho_matrix hu₁_eq hv₁_eq hαγ hβδ hαβ_γδ lam₂₀ lam₂₁
  refine ⟨⟨hu₁_ne, hv₁_ne⟩, lam₁₀ - (α ^ 2 * lam₂₀ + β ^ 2 * lam₂₁),
    lam₁₁ - (γ ^ 2 * lam₂₀ + δ ^ 2 * lam₂₁), α * γ * lam₂₀ + β * δ * lam₂₁,
    fun w ↦ ?_, fun w ↦ ?_⟩
  · have hA : A₂ u₁ w = α * A₂ u₂ w + β * A₂ v₂ w := by rw [← hu₁_eq, hA₂_comb]
    have hJ := congrArg (fun z ↦ ⟪J z, J w⟫_ℝ) h_inv₁
    rw [hJ_comb, hJ_comb, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at hJ
    linear_combination hu₁_eig w - hA - α * hu₂_eig w - β * hv₂_eig w - hJ
  · have hA : A₂ v₁ w = γ * A₂ u₂ w + δ * A₂ v₂ w := by rw [← hv₁_eq, hA₂_comb]
    have hJ := congrArg (fun z ↦ ⟪J z, J w⟫_ℝ) h_inv₂
    rw [hJ_comb, hJ_comb, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at hJ
    linear_combination hv₁_eig w - hA - γ * hu₂_eig w - δ * hv₂_eig w - hJ

private lemma valueL_zero_main : TauCeti.W1p0.valueL (0 : H10Main) = 0 := by
  have h0 : ((0 : H10Main) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) = 0 := rfl
  rw [TauCeti.W1p0.valueL_apply, h0, ← TauCeti.W1p.valueL_apply, map_zero]

private lemma valueL_comb_main (a b : ℝ) (x y : H10Main) :
    TauCeti.W1p0.valueL (a • x + b • y) =
      a • TauCeti.W1p0.valueL x + b • TauCeti.W1p0.valueL y := by
  have h : ((a • x + b • y : H10Main) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
      a • x.1 + b • y.1 := rfl
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, h,
    ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    map_add, map_smul, map_smul]

private lemma h10RepL_comb_main (a b : ℝ) (x y : H10Main) (s : Icc (0 : ℝ) 1) :
    ODE.h10RepL zero_lt_one (a • x + b • y) s =
      a * ODE.h10RepL zero_lt_one x s + b * ODE.h10RepL zero_lt_one y s := by
  have hcoe : ((a • x + b • y : H10Main) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
      a • x.1 + b • y.1 := rfl
  rw [ODE.h10RepL_def zero_lt_one, ODE.h10RepL_def zero_lt_one, ODE.h10RepL_def zero_lt_one,
    hcoe, map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma gradient_inner_comb_main (a b : ℝ) (x y w : H10Main) :
    ⟪TauCeti.W1p.gradient ((a • x + b • y : H10Main) :
        TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2), TauCeti.W1p.gradient w.1⟫_ℝ =
      a * ⟪TauCeti.W1p.gradient x.1, TauCeti.W1p.gradient w.1⟫_ℝ +
        b * ⟪TauCeti.W1p.gradient y.1, TauCeti.W1p.gradient w.1⟫_ℝ := by
  have h : TauCeti.W1p.gradient ((a • x + b • y : H10Main) :
      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
      a • TauCeti.W1p.gradient x.1 + b • TauCeti.W1p.gradient y.1 := by
    have hcoe : ((a • x + b • y : H10Main) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
        a • x.1 + b • y.1 := rfl
    rw [hcoe, ← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left]

private lemma sturmForm_comb_main (μ : RadonSignedMeasure (Icc (0 : ℝ) 1))
    (a b : ℝ) (x y w : H10Main) :
    ODE.sturmForm zero_lt_one μ (a • x + b • y) w =
      a * ODE.sturmForm zero_lt_one μ x w + b * ODE.sturmForm zero_lt_one μ y w := by
  have hc (z : H10Main) : ContinuousOn
      (fun t ↦ ODE.h10RepL zero_lt_one z (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)) (Icc (0 : ℝ) 1) :=
    (((ODE.h10RepL zero_lt_one z).continuous.comp continuous_projIcc).mul
      ((ODE.h10RepL zero_lt_one w).continuous.comp continuous_projIcc)).continuousOn
  have hmde : ODE.mdeIntegral μ
      (fun t ↦ ODE.h10RepL zero_lt_one (a • x + b • y) (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)) (Icc 0 1) =
      a * ODE.mdeIntegral μ (fun t ↦ ODE.h10RepL zero_lt_one x (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)) (Icc 0 1) +
      b * ODE.mdeIntegral μ (fun t ↦ ODE.h10RepL zero_lt_one y (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)) (Icc 0 1) := by
    refine (ODE.mdeIntegral_congr_Icc μ (fun t _ ↦ ?_) (Icc 0 1)).trans
      ((ODE.mdeIntegral_add_fun μ ((hc x).const_smul a) ((hc y).const_smul b) (Icc 0 1)).trans
        (by rw [ODE.mdeIntegral_smul_fun, ODE.mdeIntegral_smul_fun]))
    rw [h10RepL_comb_main, add_mul, mul_assoc, mul_assoc]; rfl
  have halg {s s₁ s₂ g g₁ g₂ m m₁ m₂ : ℝ}
      (hs : s = g - m) (hs₁ : s₁ = g₁ - m₁) (hs₂ : s₂ = g₂ - m₂)
      (hg : g = a * g₁ + b * g₂) (hm : m = a * m₁ + b * m₂) :
      s = a * s₁ + b * s₂ := by linear_combination hs - a * hs₁ - b * hs₂ + hg - hm
  exact halg (ODE.sturmForm_def zero_lt_one μ (a • x + b • y) w)
    (ODE.sturmForm_def zero_lt_one μ x w) (ODE.sturmForm_def zero_lt_one μ y w)
    (gradient_inner_comb_main a b x y w) hmde

private lemma mode_diff_ae_eq_zero_of_form_diff
    (q₁ q₂ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) {u v : H10Main} {C k : ℝ}
    (hdiff : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) u w -
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) u w =
      C * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL w⟫_ℝ -
        k * ⟪TauCeti.W1p0.valueL v, TauCeti.W1p0.valueL w⟫_ℝ) :
    (fun t ↦
      ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t + C) *
        ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) -
      k * ODE.h10RepL zero_lt_one v (Set.projIcc 0 1 zero_le_one t)) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  let uRep : ℝ → ℝ := fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t)
  let vRep : ℝ → ℝ := fun t ↦ ODE.h10RepL zero_lt_one v (Set.projIcc 0 1 zero_le_one t)
  have huRep_c : Continuous uRep := (ODE.h10RepL zero_lt_one u).continuous.comp continuous_projIcc
  have hvRep_c : Continuous vRep := (ODE.h10RepL zero_lt_one v).continuous.comp continuous_projIcc
  let g : ℝ → ℝ := fun t ↦ ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t + C) * uRep t - k * vRep t
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun t ↦ ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t + C) * uRep t)
        (Icc (0 : ℝ) 1) volume :=
      (((integrableOn_of_lp q₁).sub (integrableOn_of_lp q₂)).add
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := C))).mul_continuousOn
          huRep_c.continuousOn isCompact_Icc
    exact h1.sub ((hvRep_c.const_mul k).continuousOn.integrableOn_Icc (μ := volume))
  refine ae_eq_zero_Icc_of_forall_h10_integral_eq_zero hg_int fun w ↦ ?_
  let wRep : ℝ → ℝ := fun t ↦ ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)
  have hwRep_c : Continuous wRep := (ODE.h10RepL zero_lt_one w).continuous.comp continuous_projIcc
  have hform_diff : ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) u w -
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) u w =
      -(∫ t in Icc (0 : ℝ) 1, ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t) * (uRep t * wRep t)) := by
    have hprod_c : ContinuousOn (fun t ↦ uRep t * wRep t) (Icc (0 : ℝ) 1) :=
      (huRep_c.mul hwRep_c).continuousOn
    rw [ODE.sturmForm_def, ODE.sturmForm_def,
      mdeIntegral_radonMeasureOfLp_Icc q₁ hprod_c, mdeIntegral_radonMeasureOfLp_Icc q₂ hprod_c]
    have hi1 : IntegrableOn (fun t ↦ (q₁ : ℝ → ℝ) t * (uRep t * wRep t)) (Icc 0 1) volume :=
      (integrableOn_of_lp q₁).mul_continuousOn hprod_c isCompact_Icc
    have hi2 : IntegrableOn (fun t ↦ (q₂ : ℝ → ℝ) t * (uRep t * wRep t)) (Icc 0 1) volume :=
      (integrableOn_of_lp q₂).mul_continuousOn hprod_c isCompact_Icc
    have hsub_int : (∫ t in Icc (0 : ℝ) 1, (q₁ : ℝ → ℝ) t * (uRep t * wRep t)) -
        (∫ t in Icc (0 : ℝ) 1, (q₂ : ℝ → ℝ) t * (uRep t * wRep t)) =
        ∫ t in Icc (0 : ℝ) 1, ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t) * (uRep t * wRep t) := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring
    linarith
  have heq_inner : C * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL w⟫_ℝ -
      k * ⟪TauCeti.W1p0.valueL v, TauCeti.W1p0.valueL w⟫_ℝ =
      -(∫ t in Icc (0 : ℝ) 1, ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t) * (uRep t * wRep t)) :=
    (hdiff w).symm.trans hform_diff
  rw [inner_valueL_eq_setIntegral_Icc u w, inner_valueL_eq_setIntegral_Icc v w] at heq_inner
  have hi_q : IntegrableOn (fun t ↦ ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t) * (uRep t * wRep t))
      (Icc 0 1) volume :=
    ((integrableOn_of_lp q₁).sub (integrableOn_of_lp q₂)).mul_continuousOn
      (huRep_c.mul hwRep_c).continuousOn isCompact_Icc
  have hi_u : IntegrableOn (fun t ↦ C * (uRep t * wRep t)) (Icc 0 1) volume :=
    ((huRep_c.mul hwRep_c).const_mul C).continuousOn.integrableOn_Icc (μ := volume)
  have hi_v : IntegrableOn (fun t ↦ k * (vRep t * wRep t)) (Icc 0 1) volume :=
    ((hvRep_c.mul hwRep_c).const_mul k).continuousOn.integrableOn_Icc (μ := volume)
  have hsplit : ∫ t in Icc (0 : ℝ) 1, g t * wRep t =
      (∫ t in Icc (0 : ℝ) 1, ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t) * (uRep t * wRep t)) +
        C * (∫ t in Icc (0 : ℝ) 1, uRep t * wRep t) -
        k * (∫ t in Icc (0 : ℝ) 1, vRep t * wRep t) := by
    have hcongr : ∫ t in Icc (0 : ℝ) 1, g t * wRep t =
        ∫ t in Icc (0 : ℝ) 1,
          (((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t) * (uRep t * wRep t) +
            C * (uRep t * wRep t) - k * (vRep t * wRep t)) :=
      setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by dsimp [g, uRep, vRep, wRep]; ring
    have hadd1 := MeasureTheory.integral_add hi_q hi_u
    have hsub1 := MeasureTheory.integral_sub (hi_q.add hi_u) hi_v
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1
    rw [hcongr, hsub1, hadd1, integral_const_mul, integral_const_mul]
  dsimp [uRep, vRep, wRep] at hsplit heq_inner
  linarith

/-- **2D Eigenpair Span Rigidity** (`sum-max-v1.tex`, lines 965–972): if two `L^1([0, 1])`
potentials `q₁, q₂` have `L^2`-orthonormal first two eigenpairs `(u₁, v₁)` and `(u₂, v₂)` spanning
the same 2-dimensional subspace of `H_0^1(0, 1)`, then `q₁ - q₂ = -C` a.e. on `[0, 1]` and
`potEigSum q₁ = potEigSum q₂ + 2 C`. -/
theorem ae_eq_sub_const_of_span_eigenpair_eq
    (q₁ q₂ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {u₁ v₁ u₂ v₂ : H10Main}
    (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1) (hv₁_norm : ‖TauCeti.W1p0.valueL v₁‖ = 1)
    (horth₁ : ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v₁⟫_ℝ = 0)
    (hu₁_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) u₁ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 0 *
        ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL w⟫_ℝ)
    (hv₁_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) v₁ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 1 *
        ⟪TauCeti.W1p0.valueL v₁, TauCeti.W1p0.valueL w⟫_ℝ)
    (hu₂_norm : ‖TauCeti.W1p0.valueL u₂‖ = 1) (hv₂_norm : ‖TauCeti.W1p0.valueL v₂‖ = 1)
    (horth₂ : ⟪TauCeti.W1p0.valueL u₂, TauCeti.W1p0.valueL v₂⟫_ℝ = 0)
    (hu₂_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) u₂ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 0 *
        ⟪TauCeti.W1p0.valueL u₂, TauCeti.W1p0.valueL w⟫_ℝ)
    (hv₂_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) v₂ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 1 *
        ⟪TauCeti.W1p0.valueL v₂, TauCeti.W1p0.valueL w⟫_ℝ)
    (hspan : Submodule.span ℝ ({u₁, v₁} : Set H10Main) =
      Submodule.span ℝ ({u₂, v₂} : Set H10Main)) :
    ∃ C : ℝ, ((q₁ : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ (q₂ : ℝ → ℝ) t - C) ∧
      potEigSum q₁ = potEigSum q₂ + 2 * C := by
  have hu₁_comb := Submodule.mem_span_pair.mp
    ((Submodule.ext_iff.mp hspan u₁).mp (Submodule.subset_span (Or.inl rfl)))
  have hv₁_comb := Submodule.mem_span_pair.mp
    ((Submodule.ext_iff.mp hspan v₁).mp (Submodule.subset_span (Or.inr (Set.mem_singleton v₁))))
  obtain ⟨⟨hu₁_ne, hv₁_ne⟩, C₁, C₂, K, hdiff₁, hdiff₂⟩ :=
    abstract_span_pair_form_diff
      (V := H10Main)
      (M := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁))
      (ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂))
      (fun z ↦ TauCeti.W1p0.valueL z)
      (sturmForm_comb_main (radonMeasureOfLp q₂))
      valueL_zero_main valueL_comb_main
      hu₁_norm hv₁_norm horth₁ hu₁_eig hv₁_eig
      hu₂_norm hv₂_norm horth₂ hu₂_eig hv₂_eig
      hu₁_comb hv₁_comb
  have hae₁ := mode_diff_ae_eq_zero_of_form_diff q₁ q₂ hdiff₁
  have hae₂ := mode_diff_ae_eq_zero_of_form_diff q₁ q₂ hdiff₂
  let uRep : ℝ → ℝ := fun t ↦ ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)
  let vRep : ℝ → ℝ := fun t ↦ ODE.h10RepL zero_lt_one v₁ (Set.projIcc 0 1 zero_le_one t)
  have hcomb_ae : (fun t ↦ (C₁ - C₂) * uRep t * vRep t - K * (vRep t ^ 2 - uRep t ^ 2)) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    filter_upwards [hae₁, hae₂] with t ht1 ht2
    dsimp only [Pi.zero_apply, uRep, vRep] at ht1 ht2 ⊢
    linear_combination vRep t * ht1 - uRep t * ht2
  have hcomb_c : ContinuousOn
      (fun t ↦ (C₁ - C₂) * uRep t * vRep t - K * (vRep t ^ 2 - uRep t ^ 2)) (Icc (0 : ℝ) 1) := by
    have huc : Continuous uRep := (ODE.h10RepL zero_lt_one u₁).continuous.comp continuous_projIcc
    have hvc : Continuous vRep := (ODE.h10RepL zero_lt_one v₁).continuous.comp continuous_projIcc
    exact (((continuous_const.mul huc).mul hvc).sub
      (continuous_const.mul ((hvc.pow 2).sub (huc.pow 2)))).continuousOn
  have hcomb_all := eqOn_zero_Icc_of_continuousOn_ae_eq_zero hcomb_c hcomb_ae
  have hu₁_sign := ODE.mde_groundState_pos_or_neg_on_Ioo zero_lt_one (radonMeasureOfLp q₁)
    hu₁_ne hu₁_eig
  have hu₁_nz : ∀ t ∈ Ioo (0 : ℝ) 1, uRep t ≠ 0 := fun t ht ↦ by
    dsimp [uRep]; rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    rcases hu₁_sign with hpos | hneg
    · exact (hpos t ht).ne'
    · exact (hneg t ht).ne
  obtain ⟨τ₁, hτ₁, hv₁_τ⟩ :=
    (ODE.mde_second_eigenfunction_unique_zero zero_lt_one (radonMeasureOfLp q₁) hv₁_ne hv₁_eig).1
  have hvRep_τ : vRep τ₁ = 0 := by
    dsimp [vRep]; rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hτ₁), hv₁_τ]
  have hK_zero : K = 0 := by
    have hτ_eq := hcomb_all τ₁ (Ioo_subset_Icc_self hτ₁)
    rw [hvRep_τ] at hτ_eq
    have hsq_pos : uRep τ₁ ^ 2 ≠ 0 := pow_ne_zero 2 (hu₁_nz τ₁ hτ₁)
    exact (mul_eq_zero.mp (by linear_combination hτ_eq : K * uRep τ₁ ^ 2 = 0)).resolve_right
      hsq_pos
  have hq_ae : (q₁ : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ (q₂ : ℝ → ℝ) t - C₁ := by
    have hbd_null : volume.restrict (Icc (0 : ℝ) 1) ({0, 1} : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (((Set.finite_singleton (1 : ℝ)).insert 0).measurableSet)]
      exact measure_mono_null inter_subset_left
        (((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume)
    filter_upwards [hae₁, ae_restrict_mem measurableSet_Icc,
      compl_mem_ae_iff.mpr hbd_null] with t ht1 htIcc ht_not_bd
    change ((q₁ : ℝ → ℝ) t - (q₂ : ℝ → ℝ) t + C₁) * uRep t - K * vRep t = 0 at ht1
    rw [hK_zero, zero_mul, sub_zero] at ht1
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne htIcc.1 (fun h ↦ ht_not_bd (by simp [h.symm])),
        lt_of_le_of_ne htIcc.2 (fun h ↦ ht_not_bd (by simp [h]))⟩
    have h0 := (mul_eq_zero.mp ht1).resolve_right (hu₁_nz t ht_ioo)
    linarith
  refine ⟨C₁, hq_ae, ?_⟩
  have hshift_form : ∀ w : H10Main, ‖TauCeti.W1p0.valueL w‖ = 1 →
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) w w =
        ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) w w + C₁ := fun w hw_norm ↦ by
    let wSq : ℝ → ℝ := fun t ↦
      ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)
    have hwSq_c : ContinuousOn wSq (Icc (0 : ℝ) 1) :=
      (((ODE.h10RepL zero_lt_one w).continuous.comp continuous_projIcc).mul
        ((ODE.h10RepL zero_lt_one w).continuous.comp continuous_projIcc)).continuousOn
    have hw_int_one : ∫ t in Icc (0 : ℝ) 1, wSq t = 1 := by
      have h := inner_valueL_eq_setIntegral_Icc w w
      rw [real_inner_self_eq_norm_sq, hw_norm, one_pow] at h
      exact h.symm
    rw [ODE.sturmForm_def, ODE.sturmForm_def,
      mdeIntegral_radonMeasureOfLp_Icc q₁ hwSq_c, mdeIntegral_radonMeasureOfLp_Icc q₂ hwSq_c]
    have hcongr : ∫ t in Icc (0 : ℝ) 1, (q₁ : ℝ → ℝ) t * wSq t =
        ∫ t in Icc (0 : ℝ) 1, ((q₂ : ℝ → ℝ) t * wSq t - C₁ * wSq t) := by
      refine integral_congr_ae ?_
      filter_upwards [hq_ae] with t ht
      rw [ht]; ring
    have hi2 : IntegrableOn (fun t ↦ (q₂ : ℝ → ℝ) t * wSq t) (Icc 0 1) volume :=
      (integrableOn_of_lp q₂).mul_continuousOn hwSq_c isCompact_Icc
    have hic : IntegrableOn (fun t ↦ C₁ * wSq t) (Icc 0 1) volume :=
      (hwSq_c.const_mul C₁).integrableOn_Icc (μ := volume)
    rw [hcongr, integral_sub hi2 hic, integral_const_mul, hw_int_one, mul_one]
    ring
  have hky₁ := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q₁)
    hu₂_norm hv₂_norm horth₂
  have hky₂ := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q₂)
    hu₁_norm hv₁_norm horth₁
  have hb₁₀ := hu₁_eig u₁; rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one] at hb₁₀
  have hb₁₁ := hv₁_eig v₁; rw [real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one] at hb₁₁
  have hb₂₀ := hu₂_eig u₂; rw [real_inner_self_eq_norm_sq, hu₂_norm, one_pow, mul_one] at hb₂₀
  have hb₂₁ := hv₂_eig v₂; rw [real_inner_self_eq_norm_sq, hv₂_norm, one_pow, mul_one] at hb₂₁
  rw [hshift_form u₂ hu₂_norm, hshift_form v₂ hv₂_norm, hb₂₀, hb₂₁] at hky₁
  have hs₁ := hshift_form u₁ hu₁_norm
  have hs₂ := hshift_form v₁ hv₁_norm
  rw [potEigSum_of_one_le, potEigSum_of_one_le, mdeEigSum_def, mdeEigSum_def]
  linarith

/-- If two `L^1([0, 1])` potentials share the 2-dimensional span of their first two eigenfunctions
and have equal `potEigSum`, then they are equal in `L^1([0, 1])`. -/
theorem eq_of_span_eigenpair_eq_of_potEigSum_eq
    {q₁ q₂ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    {u₁ v₁ u₂ v₂ : H10Main}
    (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1) (hv₁_norm : ‖TauCeti.W1p0.valueL v₁‖ = 1)
    (horth₁ : ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v₁⟫_ℝ = 0)
    (hu₁_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) u₁ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 0 *
        ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL w⟫_ℝ)
    (hv₁_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) v₁ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 1 *
        ⟪TauCeti.W1p0.valueL v₁, TauCeti.W1p0.valueL w⟫_ℝ)
    (hu₂_norm : ‖TauCeti.W1p0.valueL u₂‖ = 1) (hv₂_norm : ‖TauCeti.W1p0.valueL v₂‖ = 1)
    (horth₂ : ⟪TauCeti.W1p0.valueL u₂, TauCeti.W1p0.valueL v₂⟫_ℝ = 0)
    (hu₂_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) u₂ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 0 *
        ⟪TauCeti.W1p0.valueL u₂, TauCeti.W1p0.valueL w⟫_ℝ)
    (hv₂_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) v₂ w =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 1 *
        ⟪TauCeti.W1p0.valueL v₂, TauCeti.W1p0.valueL w⟫_ℝ)
    (hspan : Submodule.span ℝ ({u₁, v₁} : Set H10Main) =
      Submodule.span ℝ ({u₂, v₂} : Set H10Main))
    (hsum : potEigSum q₁ = potEigSum q₂) :
    q₁ = q₂ := by
  obtain ⟨C, hq_ae, hC_sum⟩ := ae_eq_sub_const_of_span_eigenpair_eq q₁ q₂
    hu₁_norm hv₁_norm horth₁ hu₁_eig hv₁_eig hu₂_norm hv₂_norm horth₂ hu₂_eig hv₂_eig hspan
  have hC0 : C = 0 := by linarith
  refine Lp.ext ?_
  filter_upwards [hq_ae] with t ht
  rw [ht, hC0, sub_zero]

/-- Midpoint affinity of the Sturm-Liouville quadratic form with respect to `L^1([0, 1])`
potentials. -/
theorem sturmForm_radonMeasureOfLp_convex_half
    (q₁ q₂ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) (w : H10Main) :
    ODE.sturmForm zero_lt_one (radonMeasureOfLp ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂)) w w =
      (1 / 2 : ℝ) * ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) w w +
        (1 / 2 : ℝ) * ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) w w := by
  let wSq : ℝ → ℝ := fun t ↦
    ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t) *
      ODE.h10RepL zero_lt_one w (Set.projIcc 0 1 zero_le_one t)
  have hwSq_c : ContinuousOn wSq (Icc (0 : ℝ) 1) :=
    (((ODE.h10RepL zero_lt_one w).continuous.comp continuous_projIcc).mul
      ((ODE.h10RepL zero_lt_one w).continuous.comp continuous_projIcc)).continuousOn
  rw [ODE.sturmForm_def, ODE.sturmForm_def, ODE.sturmForm_def,
    mdeIntegral_radonMeasureOfLp_Icc _ hwSq_c,
    mdeIntegral_radonMeasureOfLp_Icc q₁ hwSq_c,
    mdeIntegral_radonMeasureOfLp_Icc q₂ hwSq_c]
  have hi1 : IntegrableOn (fun t ↦ (q₁ : ℝ → ℝ) t * wSq t) (Icc 0 1) volume :=
    (integrableOn_of_lp q₁).mul_continuousOn hwSq_c isCompact_Icc
  have hi2 : IntegrableOn (fun t ↦ (q₂ : ℝ → ℝ) t * wSq t) (Icc 0 1) volume :=
    (integrableOn_of_lp q₂).mul_continuousOn hwSq_c isCompact_Icc
  have hcongr : ∫ t in Icc (0 : ℝ) 1,
      (((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ : Lp ℝ 1 _) : ℝ → ℝ) t * wSq t =
      ∫ t in Icc (0 : ℝ) 1,
        ((1 / 2 : ℝ) * ((q₁ : ℝ → ℝ) t * wSq t) + (1 / 2 : ℝ) * ((q₂ : ℝ → ℝ) t * wSq t)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • q₁) ((1 / 2 : ℝ) • q₂),
      Lp.coeFn_smul (1 / 2 : ℝ) q₁, Lp.coeFn_smul (1 / 2 : ℝ) q₂] with t hadd hs1 hs2
    rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hcongr, integral_add (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- **Uniqueness of the `L^1([0, 1])` maximizer on `S_1[r]`** (`Theorem 1.1`, `sum-max-v1.tex`,
lines 332–336, 960–973): any two potentials `q₁, q₂ ∈ S_1[r]` (`r > 0`) attaining `maxEigSumL1 r`
coincide in `L^1([0, 1])`. -/
theorem eq_of_maximizer_eigSumL1 {r : ℝ} (hr : 0 < r)
    {q₁ q₂ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hq₁_sph : q₁ ∈ lpSphere 1 r) (hq₁_max : potEigSum q₁ = maxEigSumL1 r)
    (hq₂_sph : q₂ ∈ lpSphere 1 r) (hq₂_max : potEigSum q₂ = maxEigSumL1 r) :
    q₁ = q₂ := by
  let q₃ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂
  have hq₃_ball : q₃ ∈ lpBall 1 r := by
    rw [mem_lpBall_iff]
    calc ‖(1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂‖
        ≤ ‖(1 / 2 : ℝ) • q₁‖ + ‖(1 / 2 : ℝ) • q₂‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖q₁‖ + (1 / 2 : ℝ) * ‖q₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = r := by rw [mem_lpSphere_iff.mp hq₁_sph, mem_lpSphere_iff.mp hq₂_sph]; ring
  have hq₃_le : potEigSum q₃ ≤ maxEigSumL1 r := by
    rw [← maxEigSumBallL1_eq_maxEigSumL1 hr, maxEigSumBallL1_def]
    exact le_csSup (bddAbove_potEigSum_lpBall (p := 1) r) ⟨q₃, hq₃_ball, rfl⟩
  obtain ⟨u₁, v₁, hu₁_norm, hv₁_norm, horth₁, hu₁_eig, hv₁_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp q₁)
  obtain ⟨u₂, v₂, hu₂_norm, hv₂_norm, horth₂, hu₂_eig, hv₂_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp q₂)
  obtain ⟨u₃, v₃, hu₃_norm, hv₃_norm, horth₃, hu₃_eig, hv₃_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp q₃)
  have hb₃₀ := hu₃_eig u₃
  rw [real_inner_self_eq_norm_sq, hu₃_norm, one_pow, mul_one] at hb₃₀
  have hb₃₁ := hv₃_eig v₃
  rw [real_inner_self_eq_norm_sq, hv₃_norm, one_pow, mul_one] at hb₃₁
  have hsum_q₃ : potEigSum q₃ =
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₃) u₃ u₃ +
        ODE.sturmForm zero_lt_one (radonMeasureOfLp q₃) v₃ v₃ := by
    rw [potEigSum_of_one_le, mdeEigSum_def, hb₃₀, hb₃₁]
  have hconv_u := sturmForm_radonMeasureOfLp_convex_half q₁ q₂ u₃
  have hconv_v := sturmForm_radonMeasureOfLp_convex_half q₁ q₂ v₃
  have hky₁ := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q₁)
    hu₃_norm hv₃_norm horth₃
  have hky₂ := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q₂)
    hu₃_norm hv₃_norm horth₃
  have hpot₁ : ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 0 +
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 1 = maxEigSumL1 r := by
    rwa [potEigSum_of_one_le, mdeEigSum_def] at hq₁_max
  have hpot₂ : ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 0 +
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 1 = maxEigSumL1 r := by
    rwa [potEigSum_of_one_le, mdeEigSum_def] at hq₂_max
  have heq₁ : ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) u₃ u₃ +
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) v₃ v₃ =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 0 +
        ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 1 := by
    linarith [hq₃_le, hsum_q₃, hconv_u, hconv_v, hky₁, hky₂, hpot₁, hpot₂]
  have heq₂ : ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) u₃ u₃ +
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₂) v₃ v₃ =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 0 +
        ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₂) 1 := by
    linarith [hq₃_le, hsum_q₃, hconv_u, hconv_v, hky₁, hky₂, hpot₁, hpot₂]
  have hspan₁ := (ODE.mdeEigenvalue_zero_add_one_eq_iff_span_eq zero_lt_one (radonMeasureOfLp q₁)
    hu₁_norm hv₁_norm hu₁_eig hv₁_eig hu₃_norm hv₃_norm horth₃).mp heq₁
  have hspan₂ := (ODE.mdeEigenvalue_zero_add_one_eq_iff_span_eq zero_lt_one (radonMeasureOfLp q₂)
    hu₂_norm hv₂_norm hu₂_eig hv₂_eig hu₃_norm hv₃_norm horth₃).mp heq₂
  exact eq_of_span_eigenpair_eq_of_potEigSum_eq
    hu₁_norm hv₁_norm horth₁ hu₁_eig hv₁_eig
    hu₂_norm hv₂_norm horth₂ hu₂_eig hv₂_eig
    (hspan₁.symm.trans hspan₂) (hq₁_max.trans hq₂_max.symm)

end

end

end Papers.arxiv_2603_06019

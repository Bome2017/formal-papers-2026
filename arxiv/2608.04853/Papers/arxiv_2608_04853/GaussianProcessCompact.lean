module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Papers.arxiv_2608_04853.ConcreteSubgroupDualities
public import Papers.arxiv_2608_04853.MinimalNormExtension

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-!
# Stationary Gaussian Processes on Compact Abelian Groups (`prelim.tex` §2.3)

This module formalizes Section 2.3 (`prelim.tex` lines 143–179) of Daniel Winkle,
*"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and
Gaussian Conditioning"* (`arXiv:2608.04853v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Separable Banach-space Gaussian preliminaries**: characteristic-function characterization of
   one-dimensional Gaussian laws (`hasGaussianLaw_real_iff_charFun`), Fernique `L^p` integrability
   (`hasGaussianLaw_memLp_of_lt_top`), Borel measurability on `C(A, ℝ)` via evaluation maps
   (`measurable_continuousMap_iff_eval`), and `SecondCountableTopology (Lp ℝ 2 (addHaarProb A))`.
2. **Stationary Gaussian processes with continuous realizations
   (`StationaryGaussianCompactProcess`)**: packages a centered Gaussian `L²(G)`-valued random
   variable `X`, a measurable continuous realization `Xtilde : Ω → C(G, ℝ)` representing `X`
   `P`-a.s., its stationary pointwise covariance kernel `k_X(x, y) = 𝔼[Xtilde(x) Xtilde(y)]` with
   spectral density `kHatX`, and the subgroup observation `Y(ω) := Xtilde(ω)|_H ∈ L²(H)`.
   Using Urysohn approximate-identity convolutions on `G`, derives `HasGaussianLaw Xtilde P`,
   `HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P`, `HasGaussianLaw Y P`, `𝔼[Xtilde] = 0`, and `𝔼[Y] = 0`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace Papers.arxiv_2608_04853

/-! ### 1. Separable Banach-Space Gaussian Preliminaries (`prelim.tex` §2.3) -/

section GaussianPreliminaries

/-- Characteristic-function characterization of one-dimensional Gaussian random variables
(`prelim.tex` lines 147–151): `Z : Ω → ℝ` has a Gaussian law under a probability measure `P` iff
`Z` is a.e. measurable and `𝔼[e^{i t Z}] = e^{i t μ_Z - σ_Z² t² / 2}` for some `μ_Z, σ_Z : ℝ`. -/
theorem hasGaussianLaw_real_iff_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} :
    HasGaussianLaw Z P ↔
      AEMeasurable Z P ∧
        ∃ μZ σZ : ℝ, ∀ t : ℝ,
          ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (Z ω : ℂ)) ∂P =
            Complex.exp (Complex.I * (t : ℂ) * (μZ : ℂ) -
              (1 / 2 : ℂ) * (σZ : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
  constructor
  · intro hZ
    refine ⟨hZ.aemeasurable, P[Z], Real.sqrt Var[Z; P], fun t ↦ ?_⟩
    have hmap := hZ.map_eq_gaussianReal
    have hcf := congrArg (fun ν ↦ charFun ν t) hmap
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop),
      charFun_gaussianReal] at hcf
    have hvar : ((Var[Z; P].toNNReal : ℝ) : ℂ) = ((Real.sqrt Var[Z; P] : ℝ) : ℂ) ^ 2 := by
      rw [Real.coe_toNNReal _ (variance_nonneg Z P), ← Complex.ofReal_pow,
        Real.sq_sqrt (variance_nonneg Z P)]
    rw [hvar] at hcf
    refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (hcf.trans ?_)
    · congr 1; ring
    · congr 1; ring
  · rintro ⟨hZm, μZ, σZ, hcf⟩
    let v : ℝ≥0 := ⟨σZ ^ 2, sq_nonneg σZ⟩
    have hmap : P.map Z = gaussianReal μZ v := by
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      rw [charFun_apply_real, integral_map hZm (by fun_prop), charFun_gaussianReal]
      have h1 := hcf t
      have hv : ((v : ℝ) : ℂ) = (σZ : ℂ) ^ 2 := by
        dsimp only [v]
        exact Complex.ofReal_pow σZ 2
      rw [hv]
      refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (h1.trans ?_)
      · congr 1; ring
      · congr 1; ring
    exact ⟨hZm, by rw [hmap]; infer_instance⟩

/-- Fernique's `L^p` integrability consequence for Gaussian random variables in separable Banach
spaces (`prelim.tex` line 155): `X ∈ L^p(P; E)` for all `1 ≤ p < ∞`. -/
theorem hasGaussianLaw_memLp_of_lt_top {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E} (hX : HasGaussianLaw X P)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp X p P :=
  hX.memLp hp

/-- Second-countability of `Lp ℝ 2 (addHaarProb A)` on any second-countable compact Hausdorff
additive topological group `A`. -/
theorem secondCountableTopology_lp_addHaarProb (A : Type*) [AddGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] :
    SecondCountableTopology (Lp ℝ 2 (addHaarProb A)) := by
  have _ : TopologicalSpace.SeparableSpace (Lp ℝ 2 (addHaarProb A)) :=
    (ContinuousMap.toLp_denseRange (p := 2) ℝ (addHaarProb A) ℝ (by norm_num)).separableSpace
      (ContinuousMap.toLp 2 (addHaarProb A) ℝ).continuous
  exact UniformSpace.secondCountable_of_separable (Lp ℝ 2 (addHaarProb A))

/-- Continuous linear restriction map `C(G, ℝ) →L[ℝ] C(H, ℝ)` along a subgroup `H ≤ G`. -/
def restrictContinuousMapCLM {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [CompactSpace G] (H : AddSubgroup G) [CompactSpace H] :
    C(G, ℝ) →L[ℝ] C(H, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨Subtype.val, continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ f.norm_coe_le_norm (x : G))

@[simp]
theorem restrictContinuousMapCLM_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [CompactSpace G] (H : AddSubgroup G) [CompactSpace H] (f : C(G, ℝ)) (x : H) :
    restrictContinuousMapCLM H f x = f (x : G) := by
  delta restrictContinuousMapCLM
  rfl

/-- Measurability of `X̃ : Ω → C(G, ℝ)` is equivalent to measurability of every point evaluation
`ω ↦ X̃(ω)(x)` (`prelim.tex` §2.3). -/
theorem measurable_continuousMap_iff_eval {G Ω : Type*} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace Ω]
    {Xtilde₀ : Ω → C(G, ℝ)} :
    Measurable Xtilde₀ ↔ ∀ x : G, Measurable (fun ω ↦ Xtilde₀ ω x) :=
  ContinuousMap.measurable_iff_eval

end GaussianPreliminaries

/-! ### 2. Approximate-Identity Lifting of Gaussian Laws from `L²(G)` to `C(G, ℝ)` -/

section ApproximateIdentityGaussian

private def convKernelCLM {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (ρ : C(G, ℝ)) :
    Lp ℝ 2 (addHaarProb G) →L[ℝ] C(G, ℝ) :=
  let T : C(G, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb G) := ContinuousMap.toLp 2 (addHaarProb G) ℝ
  let Φ : C(G, C(G, ℝ)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ ρ (p.2 - p.1),
      ρ.continuous.comp (continuous_snd.sub continuous_fst)⟩
  have hΦ_norm : ∀ x : G, ‖Φ x‖ ≤ ‖ρ‖ := fun x ↦
    (ContinuousMap.norm_le _ (norm_nonneg ρ)).mpr fun y ↦ ρ.norm_coe_le_norm (y - x)
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun x ↦ ⟪T (Φ x), u⟫_ℝ,
          (continuous_inner (𝕜 := ℝ) (E := Lp ℝ 2 (addHaarProb G))).comp
            ((T.continuous.comp Φ.continuous).prodMk continuous_const)⟩
      map_add' := fun u₁ u₂ ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        exact inner_add_right (𝕜 := ℝ) (T (Φ x)) u₁ u₂
      map_smul' := fun c u ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        exact real_inner_smul_right _ _ _ }
    (‖T‖ * ‖ρ‖)
    (fun u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      calc ‖⟪T (Φ x), u⟫_ℝ‖
          ≤ ‖T (Φ x)‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖Φ x‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (T.le_opNorm (Φ x)) (norm_nonneg u)
        _ ≤ (‖T‖ * ‖ρ‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hΦ_norm x) (norm_nonneg T)) (norm_nonneg u))

private lemma convKernelCLM_toLp_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (ρ f : C(G, ℝ)) (x : G) :
    convKernelCLM ρ (ContinuousMap.toLp 2 (addHaarProb G) ℝ f) x =
      ∫ y, ρ (y - x) * f y ∂addHaarProb G := by
  let T : C(G, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb G) := ContinuousMap.toLp 2 (addHaarProb G) ℝ
  let Φx : C(G, ℝ) := ⟨fun y ↦ ρ (y - x), ρ.continuous.comp (continuous_id.sub continuous_const)⟩
  change ⟪T Φx, T f⟫_ℝ = ∫ y, ρ (y - x) * f y ∂addHaarProb G
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := addHaarProb G) (𝕜 := ℝ) Φx,
    ContinuousMap.coeFn_toLp (p := 2) (μ := addHaarProb G) (𝕜 := ℝ) f] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

private lemma exists_urysohn_approx_identity {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {U : Set G} (hU : IsOpen U) (h0 : (0 : G) ∈ U) :
    ∃ ρ : C(G, ℝ), (∀ y, 0 ≤ ρ y) ∧ (∀ y, y ∉ U → ρ y = 0) ∧
      ∫ y, ρ y ∂addHaarProb G = 1 := by
  obtain ⟨ψ, hψ_compl, hψ0, hψ_range⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton
      (Set.disjoint_compl_left_iff_subset.mpr (Set.singleton_subset_iff.mpr h0))
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ (hψ_range y).1
  have hψ_int : Integrable ψ (addHaarProb G) :=
    (ContinuousMap.memLp (p := 1) (addHaarProb G) ℝ ψ).integrable le_rfl
  have hψ_pos : 0 < ∫ y, ψ y ∂addHaarProb G := by
    rw [integral_pos_iff_support_of_nonneg hψ_nn hψ_int]
    have hopen : IsOpen (Function.support ψ) :=
      isOpen_ne_fun ψ.continuous continuous_const
    have h0_mem : (0 : G) ∈ Function.support ψ := by
      rw [Function.mem_support, hψ0 (Set.mem_singleton 0)]
      exact one_ne_zero
    exact hopen.measure_pos (addHaarProb G) ⟨0, h0_mem⟩
  let c : ℝ := (∫ y, ψ y ∂addHaarProb G)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hψ_pos
  refine ⟨c • ψ, fun y ↦ mul_nonneg hc_pos.le (hψ_nn y), fun y hy ↦ ?_, ?_⟩
  · simp [ContinuousMap.smul_apply, hψ_compl hy]
  · change ∫ y, c * ψ y ∂addHaarProb G = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hψ_pos.ne'

private lemma exists_convApprox_seq {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ A : ℕ → (Lp ℝ 2 (addHaarProb G) →L[ℝ] C(G, ℝ)),
      ∀ f : C(G, ℝ),
        Tendsto (fun n ↦ A n (ContinuousMap.toLp 2 (addHaarProb G) ℝ f)) atTop (𝓝 f) := by
  obtain ⟨u, hu_basis⟩ := (𝓝 (0 : G)).exists_antitone_basis
  let V : ℕ → Set G := fun n ↦ interior (u n)
  have hV_open (n : ℕ) : IsOpen (V n) := isOpen_interior
  have hV0 (n : ℕ) : (0 : G) ∈ V n := mem_interior_iff_mem_nhds.mpr (hu_basis.mem n)
  choose ρ hρ_nn hρ_supp hρ_int using fun n ↦ exists_urysohn_approx_identity (hV_open n) (hV0 n)
  refine ⟨fun n ↦ convKernelCLM (ρ n), fun f ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  let K : Set (G × G) := {p : G × G | ε / 2 ≤ |f (p.1 + p.2) - f p.1|}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const
      ((f.continuous.comp (continuous_fst.add continuous_snd)).sub
        (f.continuous.comp continuous_fst)).abs
  have hD_closed : IsClosed (Prod.snd '' K) :=
    (hK_closed.isCompact.image continuous_snd).isClosed
  have h0_notMem : (0 : G) ∉ Prod.snd '' K := by
    rintro ⟨⟨x, d⟩, hmem, hd0⟩
    dsimp only at hd0
    subst hd0
    have hlt : ¬ ε / 2 ≤ |f (x + 0) - f x| := by
      rw [add_zero, sub_self, abs_zero]
      linarith
    exact hlt hmem
  have hW_nhds : (Prod.snd '' K)ᶜ ∈ 𝓝 (0 : G) :=
    hD_closed.isOpen_compl.mem_nhds h0_notMem
  obtain ⟨N, hN_sub⟩ := hu_basis.mem_iff.mp hW_nhds
  refine ⟨N, fun n hn ↦ ?_⟩
  have hVn_sub : V n ⊆ (Prod.snd '' K)ᶜ :=
    interior_subset.trans ((hu_basis.antitone hn).trans hN_sub)
  have hnorm_le : ‖convKernelCLM (ρ n) (ContinuousMap.toLp 2 (addHaarProb G) ℝ f) - f‖ ≤
      ε / 2 := by
    refine (ContinuousMap.norm_le _ hε2.le).mpr fun x ↦ ?_
    rw [ContinuousMap.sub_apply, convKernelCLM_toLp_apply]
    have hshift : ∫ y, ρ n (y - x) ∂addHaarProb G = 1 := by
      have h1 : (fun y : G ↦ ρ n (y - x)) = fun y : G ↦ ρ n (-x + y) := by
        ext y; rw [sub_eq_add_neg, add_comm]
      rw [h1, integral_add_left_eq_self (fun y ↦ ρ n y) (-x)]
      exact hρ_int n
    have hfx : f x = ∫ y, ρ n (y - x) * f x ∂addHaarProb G := by
      rw [integral_mul_const, hshift, one_mul]
    have hint1 : Integrable (fun y ↦ ρ n (y - x) * f y) (addHaarProb G) :=
      (ContinuousMap.memLp (p := 1) (addHaarProb G) ℝ
        ⟨fun y ↦ ρ n (y - x) * f y,
          ((ρ n).continuous.comp (continuous_id.sub continuous_const)).mul
            f.continuous⟩).integrable le_rfl
    have hint2 : Integrable (fun y ↦ ρ n (y - x) * f x) (addHaarProb G) :=
      (ContinuousMap.memLp (p := 1) (addHaarProb G) ℝ
        ⟨fun y ↦ ρ n (y - x) * f x,
          ((ρ n).continuous.comp (continuous_id.sub continuous_const)).mul
            continuous_const⟩).integrable le_rfl
    have hint_bound : Integrable (fun y ↦ ρ n (y - x) * (ε / 2)) (addHaarProb G) :=
      (ContinuousMap.memLp (p := 1) (addHaarProb G) ℝ
        ⟨fun y ↦ ρ n (y - x) * (ε / 2),
          ((ρ n).continuous.comp (continuous_id.sub continuous_const)).mul
            continuous_const⟩).integrable le_rfl
    have hnorm_int : Integrable (fun y ↦ ‖ρ n (y - x) * (f y - f x)‖) (addHaarProb G) :=
      ((hint1.sub hint2).congr (.of_forall fun y ↦ by rw [Pi.sub_apply, ← mul_sub])).norm
    calc ‖(∫ y, ρ n (y - x) * f y ∂addHaarProb G) - f x‖
        = ‖∫ y, ρ n (y - x) * (f y - f x) ∂addHaarProb G‖ := by
          conv_lhs => rw [hfx]
          rw [← integral_sub hint1 hint2]
          exact congrArg norm (integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring))
      _ ≤ ∫ y, ‖ρ n (y - x) * (f y - f x)‖ ∂addHaarProb G :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, ρ n (y - x) * (ε / 2) ∂addHaarProb G := by
          refine integral_mono hnorm_int hint_bound fun y ↦ ?_
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg (hρ_nn n (y - x)), Real.norm_eq_abs]
          by_cases hmem : y - x ∈ V n
          · have hnot : y - x ∉ Prod.snd '' K := hVn_sub hmem
            have hlt : |f y - f x| < ε / 2 := by
              by_contra hge
              push Not at hge
              apply hnot
              refine ⟨(x, y - x), ?_, rfl⟩
              change ε / 2 ≤ |f (x + (y - x)) - f x|
              rwa [add_sub_cancel]
            exact mul_le_mul_of_nonneg_left hlt.le (hρ_nn n (y - x))
          · rw [hρ_supp n (y - x) hmem, zero_mul, zero_mul]
      _ = ε / 2 := by
          rw [integral_mul_const, hshift, one_mul]
  rw [dist_eq_norm]
  linarith

private lemma exists_gaussianReal_of_centered_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    {Zn : ℕ → Ω → ℝ} (hZn_gauss : ∀ n, HasGaussianLaw (Zn n) P)
    (hZn_mean : ∀ n, ∫ ω, Zn n ω ∂P = 0)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Zn n ω) atTop (𝓝 (Z ω))) :
    ∃ v : ℝ≥0, P.map Z = gaussianReal 0 v := by
  have hc0 : ContinuousAt (charFun (P.map Z)) (0 : ℝ) :=
    (continuous_charFun (μ := P.map Z)).continuousAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hc0 (1 / 2) (by norm_num)
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have hcf0 : charFun (P.map Z) 0 = 1 := by simp
  have hdist0 : dist (t₀ : ℝ) 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg ht₀_pos.le]
    dsimp only [t₀]
    linarith
  have hclose : ‖charFun (P.map Z) t₀ - 1‖ < 1 / 2 := by
    simpa [dist_eq_norm, hcf0] using hδ_ball hdist0
  have hr₀_pos : 0 < ‖charFun (P.map Z) t₀‖ := by
    have htri : 1 - ‖charFun (P.map Z) t₀ - 1‖ ≤ ‖charFun (P.map Z) t₀‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - charFun (P.map Z) t₀)
      rw [sub_sub_cancel, norm_sub_rev, CStarRing.norm_one] at this
      exact this
    linarith
  let vn : ℕ → ℝ≥0 := fun n ↦ Var[Zn n; P].toNNReal
  have hcf_n : ∀ n (t : ℝ),
      charFun (P.map (Zn n)) t = ((Real.exp (-(vn n : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) := fun n t ↦ by
    rw [(hZn_gauss n).map_eq_gaussianReal, hZn_mean n, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    dsimp only [vn]
    push_cast; ring
  have hcf_tend : ∀ t : ℝ,
      Tendsto (fun n ↦ charFun (P.map (Zn n)) t) atTop (𝓝 (charFun (P.map Z) t)) := fun t ↦ by
    have heq_n (n : ℕ) : charFun (P.map (Zn n)) t =
        ∫ ω, Complex.exp ((t : ℂ) * (Zn n ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hZn_gauss n).aemeasurable (by fun_prop)]
    have heq_Z : charFun (P.map Z) t =
        ∫ ω, Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]
    simp_rw [heq_n, heq_Z]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ by
        have hm := (hZn_gauss n).aemeasurable
        fun_prop)
      (integrable_const 1)
      (fun n ↦ .of_forall fun ω ↦ by
        have hexp : (t : ℂ) * (Zn n ω : ℂ) * Complex.I =
            (((t * Zn n ω : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hexp, Complex.norm_exp_ofReal_mul_I])
      (htend.mono fun ω hω ↦ by
        have hcont_exp : Continuous (fun r : ℝ ↦ Complex.exp ((t : ℂ) * (r : ℂ) * Complex.I)) := by
          fun_prop
        exact (hcont_exp.tendsto (Z ω)).comp hω)
  have hnorm_tend : Tendsto (fun n ↦ Real.exp (-(vn n : ℝ) * t₀ ^ 2 / 2)) atTop
      (𝓝 ‖charFun (P.map Z) t₀‖) := by
    have h1 := (continuous_norm.tendsto _).comp (hcf_tend t₀)
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [hcf_n n t₀, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlog_tend : Tendsto (fun n ↦ -(vn n : ℝ) * t₀ ^ 2 / 2) atTop
      (𝓝 (Real.log ‖charFun (P.map Z) t₀‖)) := by
    have h1 := (Real.continuousAt_log hr₀_pos.ne').tendsto.comp hnorm_tend
    exact h1.congr fun n ↦ Real.log_exp _
  let vlim : ℝ := (-2 / t₀ ^ 2) * Real.log ‖charFun (P.map Z) t₀‖
  have hvn_tend : Tendsto (fun n ↦ (vn n : ℝ)) atTop (𝓝 vlim) := by
    have h1 := hlog_tend.const_mul (-2 / t₀ ^ 2)
    refine h1.congr fun n ↦ ?_
    field_simp [ht₀_pos.ne']
  have hvlim_nn : 0 ≤ vlim := by
    have hle1 : ‖charFun (P.map Z) t₀‖ ≤ 1 := norm_charFun_le_one t₀
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      (Real.log_nonpos (norm_nonneg _) hle1)
  let v : ℝ≥0 := ⟨vlim, hvlim_nn⟩
  have hv_coe : (v : ℝ) = vlim := rfl
  refine ⟨v, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have ht2 : Tendsto (fun n ↦ charFun (P.map (Zn n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have harg : Tendsto (fun n ↦ -(vn n : ℝ) * t ^ 2 / 2) atTop (𝓝 (-vlim * t ^ 2 / 2)) :=
      (hvn_tend.neg.mul_const (t ^ 2)).div_const 2
    have hexp := ((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _).comp harg
    have hlim : (Complex.exp ∘ Complex.ofReal) (-vlim * t ^ 2 / 2) =
        Complex.exp (-(↑(v : ℝ) * (t : ℂ) ^ 2 / 2)) := by
      simp only [Function.comp_apply, hv_coe]
      congr 1; push_cast; ring
    rw [hlim] at hexp
    refine hexp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [hcf_n n t, Complex.ofReal_exp]
  exact tendsto_nhds_unique (hcf_tend t) ht2

end ApproximateIdentityGaussian

/-! ### 3. Stationary Gaussian Processes on Compact Abelian Groups (`prelim.tex` §2.3) -/

section StationaryGaussianProcess

/-- A centered stationary Gaussian random variable `X : Ω → L²(G)` on a second-countable compact
Hausdorff additive abelian group `G` admitting a measurable continuous realization
`Xtilde : Ω → C(G, ℝ)` (`prelim.tex` lines 159–174, `results.tex` lines 61–63). -/
structure StationaryGaussianCompactProcess (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : AddSubgroup G) (hH : IsClosed (H : Set G))
    [CompactSpace H]
    [MeasurableSpace (Lp ℝ 2 (addHaarProb G))] [BorelSpace (Lp ℝ 2 (addHaarProb G))]
    [MeasurableSpace (Lp ℝ 2 (addHaarProb H))] [BorelSpace (Lp ℝ 2 (addHaarProb H))]
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] where
  /-- The `L²(G)`-valued random variable `X`. -/
  X : Ω → Lp ℝ 2 (addHaarProb G)
  /-- Measurability of `X`. -/
  measurable_X : Measurable X
  /-- `X` has a Gaussian distribution on `L²(G)`. -/
  hasGaussianLaw_X : HasGaussianLaw X P
  /-- `X` is centered (`𝔼[X] = 0`). -/
  centered_X : ∫ ω, X ω ∂P = 0
  /-- Continuous sample-path version `X̃ : Ω → C(G, ℝ)`. -/
  Xtilde : Ω → C(G, ℝ)
  /-- Measurability of `X̃` (equivalent to pointwise measurability of `ω ↦ X̃(ω)(x)`). -/
  measurable_Xtilde : Measurable Xtilde
  /-- Almost-sure agreement `X̃(ω) = X(ω)` in `L²(G)`. -/
  ae_toLp_Xtilde : ∀ᵐ ω ∂P, ContinuousMap.toLp 2 (addHaarProb G) ℝ (Xtilde ω) = X ω
  /-- Spectral density `k̂_X : Ĝ → ℝ` of the covariance kernel of `X`. -/
  kHatX : PontryaginDual (Multiplicative G) → ℝ
  /-- Stationarity of the pointwise covariance kernel `k_X(x, y) = 𝔼[X̃(x) X̃(y)]`. -/
  stationary_covKernel :
    IsStationaryKernel (compactSubgroupFourierDuality hH).systemG
      (fun x y : G ↦ ∫ ω, Xtilde ω x * Xtilde ω y ∂P) kHatX

namespace StationaryGaussianCompactProcess

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : AddSubgroup G} {hH : IsClosed (H : Set G)} [CompactSpace H]
  [MeasurableSpace (Lp ℝ 2 (addHaarProb G))] [BorelSpace (Lp ℝ 2 (addHaarProb G))]
  [MeasurableSpace (Lp ℝ 2 (addHaarProb H))] [BorelSpace (Lp ℝ 2 (addHaarProb H))]
  [MeasurableSpace (PontryaginDual (Multiplicative H))]
  [BorelSpace (PontryaginDual (Multiplicative H))]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : StationaryGaussianCompactProcess G H hH Ω P)

/-- Pointwise covariance kernel `k_X(x, y) := ⟨δ_x(X̃), δ_y(X̃)⟩_{L²(Ω)}`
(`prelim.tex` line 166). -/
@[expose]
def covKernel (x y : G) : ℝ :=
  ∫ ω, proc.Xtilde ω x * proc.Xtilde ω y ∂P

theorem covKernel_apply (x y : G) :
    proc.covKernel x y = ∫ ω, proc.Xtilde ω x * proc.Xtilde ω y ∂P :=
  rfl

/-- Subgroup observation `Y(ω) := X̃(ω)|_H` as an element of `L²(H)` (`prelim.tex` line 162). -/
@[expose]
def Y (ω : Ω) : Lp ℝ 2 (addHaarProb H) :=
  ContinuousMap.toLp 2 (addHaarProb H) ℝ (restrictContinuousMapCLM H (proc.Xtilde ω))

theorem Y_apply (ω : Ω) :
    proc.Y ω =
      ContinuousMap.toLp 2 (addHaarProb H) ℝ (restrictContinuousMapCLM H (proc.Xtilde ω)) :=
  rfl

/-- Measurability of the restricted process `Y : Ω → L²(H)`. -/
theorem measurable_Y : Measurable proc.Y :=
  ((ContinuousMap.toLp 2 (addHaarProb H) ℝ).comp
    (restrictContinuousMapCLM H)).continuous.measurable.comp proc.measurable_Xtilde

/-- Derived `C(G, ℝ)`-valued Gaussian law of `X̃` from `HasGaussianLaw X P` and `X̃ = X` a.s. via
approximate-identity convolutions on `G`. -/
theorem hasGaussianLaw_Xtilde : HasGaussianLaw proc.Xtilde P := by
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb G)) :=
    secondCountableTopology_lp_addHaarProb G
  obtain ⟨A, hA_tend⟩ := exists_convApprox_seq (G := G)
  have hX_int : Integrable proc.X P := proc.hasGaussianLaw_X.integrable
  refine ⟨proc.measurable_Xtilde.aemeasurable,
    isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let Z : Ω → ℝ := fun ω ↦ L (proc.Xtilde ω)
  let Zn : ℕ → Ω → ℝ := fun n ω ↦ L (A n (proc.X ω))
  have hmap_comp : (P.map proc.Xtilde).map L = P.map Z :=
    Measure.map_map L.continuous.measurable proc.measurable_Xtilde
  have hZ_meas : Measurable Z := L.continuous.measurable.comp proc.measurable_Xtilde
  have hZn_gauss (n : ℕ) : HasGaussianLaw (Zn n) P :=
    proc.hasGaussianLaw_X.map_fun (L.comp (A n))
  have hZn_mean (n : ℕ) : ∫ ω, Zn n ω ∂P = 0 := by
    have hcomm := (L.comp (A n)).integral_comp_comm hX_int
    change ∫ ω, (L.comp (A n)) (proc.X ω) ∂P = 0
    rw [hcomm, proc.centered_X, map_zero]
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Zn n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [proc.ae_toLp_Xtilde] with ω hω
    have h1 := (L.continuous.tendsto (proc.Xtilde ω)).comp (hA_tend (proc.Xtilde ω))
    exact h1.congr fun n ↦ by dsimp only [Function.comp_def, Zn]; rw [hω]
  obtain ⟨v, hv⟩ := exists_gaussianReal_of_centered_ae_tendsto hZ_meas hZn_gauss hZn_mean htend
  exact ⟨0, v, hmap_comp.trans hv⟩

/-- `X̃` is centered in `C(G, ℝ)`: `∫ ω, X̃ ω ∂P = 0`. -/
theorem centered_Xtilde : ∫ ω, proc.Xtilde ω ∂P = 0 := by
  let T : C(G, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb G) := ContinuousMap.toLp 2 (addHaarProb G) ℝ
  have hT_int := T.integral_comp_comm proc.hasGaussianLaw_Xtilde.integrable
  have heq : ∫ ω, T (proc.Xtilde ω) ∂P = 0 :=
    (integral_congr_ae proc.ae_toLp_Xtilde).trans proc.centered_X
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (addHaarProb G)
  rw [← hT_int, heq, map_zero]

/-- Pointwise centeredness `∫ ω, X̃ ω x ∂P = 0` for every `x ∈ G`. -/
theorem centered_Xtilde_eval (x : G) : ∫ ω, proc.Xtilde ω x ∂P = 0 := by
  let ev : C(G, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hcomm := ev.integral_comp_comm proc.hasGaussianLaw_Xtilde.integrable
  change ∫ ω, ev (proc.Xtilde ω) ∂P = 0
  rw [hcomm, proc.centered_Xtilde, map_zero]

/-- Joint Gaussian law of `(X, Y)` in `L²(G) × L²(H)`. -/
theorem hasGaussianLaw_XY : HasGaussianLaw (fun ω ↦ (proc.X ω, proc.Y ω)) P := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb G)) :=
    secondCountableTopology_lp_addHaarProb G
  have _ : SecondCountableTopology (Lp ℝ 2 (addHaarProb H)) :=
    secondCountableTopology_lp_addHaarProb H
  let TG : C(G, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb G) := ContinuousMap.toLp 2 (addHaarProb G) ℝ
  let TH : C(G, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb H) :=
    (ContinuousMap.toLp 2 (addHaarProb H) ℝ).comp (restrictContinuousMapCLM H)
  have hpair : HasGaussianLaw (fun ω ↦ (TG (proc.Xtilde ω), proc.Y ω)) P :=
    proc.hasGaussianLaw_Xtilde.map_fun (TG.prod TH)
  exact hpair.congr (proc.ae_toLp_Xtilde.mono fun ω hω ↦ Prod.ext hω rfl)

/-- The subgroup restriction `Y : Ω → L²(H)` is a Gaussian random variable
(`prelim.tex` line 164). -/
theorem hasGaussianLaw_Y : HasGaussianLaw proc.Y P :=
  proc.hasGaussianLaw_XY.snd

/-- The subgroup restriction `Y : Ω → L²(H)` is centered (`𝔼[Y] = 0`). -/
theorem centered_Y : ∫ ω, proc.Y ω ∂P = 0 := by
  let TH : C(G, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb H) :=
    (ContinuousMap.toLp 2 (addHaarProb H) ℝ).comp (restrictContinuousMapCLM H)
  have hcomm := TH.integral_comp_comm proc.hasGaussianLaw_Xtilde.integrable
  change ∫ ω, TH (proc.Xtilde ω) ∂P = 0
  rw [hcomm, proc.centered_Xtilde, map_zero]

/-- Pointwise covariance kernel of `Y = X̃|_H` coincides with `restrictedKernel H proc.covKernel`
(`prelim.tex` line 171). -/
theorem covKernel_Y_eq_restrictedKernel (x y : H) :
    (∫ ω, restrictContinuousMapCLM H (proc.Xtilde ω) x *
        restrictContinuousMapCLM H (proc.Xtilde ω) y ∂P : ℝ) =
      restrictedKernel H proc.covKernel x y := by
  simp only [restrictContinuousMapCLM_apply, restrictedKernel_apply, covKernel_apply]

end StationaryGaussianCompactProcess

/-- Non-trivial closed two-element subgroup `{0, 1/2} ≤ ℝ / ℤ` witnessing non-vacuity of
`StationaryGaussianCompactProcess`. -/
def witnessSubgroup : AddSubgroup UnitAddCircle :=
  AddSubgroup.zmultiples ((1 / 2 : ℝ) : UnitAddCircle)

/-- `witnessSubgroup` is closed in `UnitAddCircle` (as a two-element subset `{0, 1/2}`). -/
theorem witnessSubgroup_isClosed : IsClosed (witnessSubgroup : Set UnitAddCircle) := by
  let h₀ : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have h2 : (2 : ℤ) • h₀ = 0 := by
    dsimp only [h₀]
    rw [show (2 : ℤ) • ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) +
      ((1 / 2 : ℝ) : UnitAddCircle) by rw [← one_add_one_eq_two, add_zsmul, one_zsmul]]
    rw [← QuotientAddGroup.mk_add]
    norm_num
  have hsub : (witnessSubgroup : Set UnitAddCircle) ⊆ ({0, h₀} : Set UnitAddCircle) := by
    rintro x ⟨n, rfl⟩
    have hdiv : n = (n / 2) * 2 + n % 2 := by omega
    dsimp only
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · left
      rw [hdiv, h0, add_zero, mul_zsmul, h2, zsmul_zero]
    · right
      rw [hdiv, h1, add_zsmul, one_zsmul, mul_zsmul, h2, zsmul_zero, zero_add]
      exact Set.mem_singleton h₀
  exact ((Set.finite_singleton h₀).insert 0).subset hsub |>.isClosed

/-- `witnessSubgroup` is nontrivial (`witnessSubgroup ≠ ⊥`). -/
theorem witnessSubgroup_ne_bot : witnessSubgroup ≠ ⊥ := by
  intro hbot
  have hmem : ((1 / 2 : ℝ) : UnitAddCircle) ∈ (⊥ : AddSubgroup UnitAddCircle) := by
    rw [← hbot]
    exact AddSubgroup.mem_zmultiples _
  rw [AddSubgroup.mem_bot, AddCircle.coe_eq_zero_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  rw [zsmul_eq_mul, mul_one] at hk
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith

private def witnessCos : C(UnitAddCircle, ℝ) :=
  ⟨fun x ↦ (fourier (1 : ℤ) x : ℂ).re,
    Complex.continuous_re.comp (fourier (1 : ℤ)).continuous⟩

private def witnessSin : C(UnitAddCircle, ℝ) :=
  ⟨fun x ↦ (fourier (1 : ℤ) x : ℂ).im,
    Complex.continuous_im.comp (fourier (1 : ℤ)).continuous⟩

private def witnessXtilde (ω : ℝ × ℝ) : C(UnitAddCircle, ℝ) :=
  ω.1 • witnessCos + ω.2 • witnessSin

private def witnessX (ω : ℝ × ℝ) : Lp ℝ 2 (addHaarProb UnitAddCircle) :=
  ContinuousMap.toLp 2 (addHaarProb UnitAddCircle) ℝ (witnessXtilde ω)

private def witnessChi1 : PontryaginDual (Multiplicative UnitAddCircle) :=
  TauCeti.fourierPontryaginDual (1 : ℤ)

private def witnessKHatX (χ : PontryaginDual (Multiplicative UnitAddCircle)) : ℝ :=
  let _ := Classical.propDecidable
  if χ = witnessChi1 ∨ χ = witnessChi1⁻¹ then (1 / 2 : ℝ) else 0

private lemma witnessChi1_ne_inv : witnessChi1 ≠ witnessChi1⁻¹ := by
  intro heq
  have heval :=
    congrArg (fun χ ↦ (χ (Multiplicative.ofAdd ((1 / 4 : ℝ) : UnitAddCircle)) : ℂ)) heq
  have h1 :
      (witnessChi1 (Multiplicative.ofAdd ((1 / 4 : ℝ) : UnitAddCircle)) : ℂ) = Complex.I := by
    dsimp only [witnessChi1]
    rw [TauCeti.coe_fourierPontryaginDual]
    simp only [toAdd_ofAdd]
    rw [fourier_coe_apply]
    simp only [Int.cast_one]
    rw [show (2 : ℂ) * Real.pi * Complex.I * 1 * ((1 / 4 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        ((Real.pi : ℂ) / 2) * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have h2 :
      (witnessChi1⁻¹ (Multiplicative.ofAdd ((1 / 4 : ℝ) : UnitAddCircle)) : ℂ) = -Complex.I := by
    rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, h1, Complex.conj_I]
  rw [h1, h2] at heval
  have him := congrArg Complex.im heval
  norm_num at him

private lemma witness_hasGaussianLaw_X :
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
    HasGaussianLaw witnessX ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
  let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let T : C(UnitAddCircle, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb UnitAddCircle) :=
    ContinuousMap.toLp 2 (addHaarProb UnitAddCircle) ℝ
  have hcont : Continuous witnessX := by
    have hxt : Continuous witnessXtilde :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    exact T.continuous.comp hxt
  refine ⟨hcont.measurable.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let a : ℝ := L (T witnessCos)
  let b : ℝ := L (T witnessSin)
  let v : ℝ≥0 := ⟨a ^ 2 + b ^ 2, by positivity⟩
  refine ⟨0, v, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [Measure.map_map L.continuous.measurable hcont.measurable, charFun_apply_real,
    integral_map (L.continuous.comp hcont).measurable.aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have hL (ω : ℝ × ℝ) : L (witnessX ω) = ω.1 * a + ω.2 * b := by
    change L (T (ω.1 • witnessCos + ω.2 • witnessSin)) = _
    simp only [map_add, map_smul, smul_eq_mul]
    rfl
  have hint_prod :
      Integrable (fun ω : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * (L (witnessX ω) : ℂ) * Complex.I)) P₀ :=
    Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (L.continuous.comp hcont))).mul continuous_const)).aestronglyMeasurable)
      1 (.of_forall fun ω ↦ by
        rw [show (t : ℂ) * (L (witnessX ω) : ℂ) * Complex.I =
            (((t * L (witnessX ω) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have heq :
      ∫ ω : ℝ × ℝ, Complex.exp ((t : ℂ) * (L (witnessX ω) : ℂ) * Complex.I) ∂P₀ =
        ∫ x : ℝ, ∫ y : ℝ,
          Complex.exp ((t : ℂ) * ((x * a : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * ((y * b : ℝ) : ℂ) * Complex.I)
          ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
    dsimp only
    rw [hL (x, y), ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfact :
      (∫ x : ℝ, ∫ y : ℝ,
          Complex.exp ((t : ℂ) * ((x * a : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * ((y * b : ℝ) : ℂ) * Complex.I)
          ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
        charFun (gaussianReal 0 1) (t * a) * charFun (gaussianReal 0 1) (t * b) := by
    have hinner (x : ℝ) :
        (∫ y : ℝ,
            Complex.exp ((t : ℂ) * ((x * a : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * ((y * b : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1) =
          Complex.exp ((t : ℂ) * ((x * a : ℝ) : ℂ) * Complex.I) *
            charFun (gaussianReal 0 1) (t * b) := by
      rw [integral_const_mul, charFun_apply_real]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ congrArg Complex.exp ?_)
      simp only [Complex.ofReal_mul]
      ring
    simp_rw [hinner, integral_mul_const, charFun_apply_real]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ congrArg Complex.exp ?_)
    simp only [Complex.ofReal_mul]
    ring
  simp only [Function.comp_apply]
  rw [heq, hfact, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one,
    one_mul]
  have hvR : (v : ℝ) = a ^ 2 + b ^ 2 := rfl
  have hv : ((v : ℝ) : ℂ) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    rw [hvR, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [hv]
  push_cast
  ring

private lemma witness_hasGaussianLaw_id :
    HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
  ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩

private lemma witness_integral_id_gaussianReal :
    ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 :=
  integral_id_gaussianReal

private lemma witness_integral_sq_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar : Var[id; gaussianReal (0 : ℝ) (1 : ℝ≥0)] = 1 := variance_id_gaussianReal
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    witness_hasGaussianLaw_id.memLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rw [variance_eq_sub hmem] at hvar
  simpa [witness_integral_id_gaussianReal] using hvar

private lemma witness_centered_X :
    ∫ ω : ℝ × ℝ, witnessX ω ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let T : C(UnitAddCircle, ℝ) →L[ℝ] Lp ℝ 2 (addHaarProb UnitAddCircle) :=
    ContinuousMap.toLp 2 (addHaarProb UnitAddCircle) ℝ
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    witness_hasGaussianLaw_id.integrable
  have h1 : Integrable (fun ω : ℝ × ℝ ↦ ω.1 • T witnessCos) P₀ :=
    (hid.comp_fst (ν := gaussianReal 0 1)).smul_const (T witnessCos)
  have h2 : Integrable (fun ω : ℝ × ℝ ↦ ω.2 • T witnessSin) P₀ :=
    (hid.comp_snd (μ := gaussianReal 0 1)).smul_const (T witnessSin)
  have hsplit : (fun ω : ℝ × ℝ ↦ witnessX ω) =
      fun ω ↦ ω.1 • T witnessCos + ω.2 • T witnessSin := by
    funext ω
    change T (ω.1 • witnessCos + ω.2 • witnessSin) = _
    rw [map_add, map_smul, map_smul]
  rw [hsplit, integral_add h1 h2, integral_smul_const, integral_smul_const]
  have hf : ∫ ω : ℝ × ℝ, ω.1 ∂P₀ = 0 := by
    rw [integral_prod _ (hid.comp_fst (ν := gaussianReal 0 1))]
    simp [integral_const]
  have hs : ∫ ω : ℝ × ℝ, ω.2 ∂P₀ = 0 := by
    rw [integral_prod _ (hid.comp_snd (μ := gaussianReal 0 1))]
    simp
  rw [hf, hs, zero_smul, zero_smul, add_zero]

private lemma witness_covKernel_eval (x y : UnitAddCircle) :
    (∫ ω : ℝ × ℝ, witnessXtilde ω x * witnessXtilde ω y
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      witnessCos x * witnessCos y + witnessSin x * witnessSin y := by
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hid : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) :=
    witness_hasGaussianLaw_id.integrable
  have hsq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (witness_hasGaussianLaw_id.memLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).integrable_sq
  have hprod_int : Integrable (fun ω : ℝ × ℝ ↦ ω.1 * ω.2) P₀ :=
    hid.mul_prod hid
  have h1_int : Integrable (fun ω : ℝ × ℝ ↦ ω.1 ^ 2 * (witnessCos x * witnessCos y)) P₀ :=
    (hsq.comp_fst (ν := gaussianReal 0 1)).mul_const _
  have h2_int :
      Integrable (fun ω : ℝ × ℝ ↦
        (ω.1 * ω.2) * (witnessCos x * witnessSin y + witnessSin x * witnessCos y)) P₀ :=
    hprod_int.mul_const _
  have h3_int : Integrable (fun ω : ℝ × ℝ ↦ ω.2 ^ 2 * (witnessSin x * witnessSin y)) P₀ :=
    (hsq.comp_snd (μ := gaussianReal 0 1)).mul_const _
  have hexp :
      (fun ω : ℝ × ℝ ↦ witnessXtilde ω x * witnessXtilde ω y) =
        fun ω ↦
          (ω.1 ^ 2 * (witnessCos x * witnessCos y) +
            (ω.1 * ω.2) * (witnessCos x * witnessSin y + witnessSin x * witnessCos y)) +
            ω.2 ^ 2 * (witnessSin x * witnessSin y) := by
    ext ω
    dsimp only [witnessXtilde]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hexp,
    integral_add (f := fun ω : ℝ × ℝ ↦
      ω.1 ^ 2 * (witnessCos x * witnessCos y) +
        (ω.1 * ω.2) * (witnessCos x * witnessSin y + witnessSin x * witnessCos y))
      (g := fun ω : ℝ × ℝ ↦ ω.2 ^ 2 * (witnessSin x * witnessSin y))
      (h1_int.add h2_int) h3_int,
    integral_add (f := fun ω : ℝ × ℝ ↦ ω.1 ^ 2 * (witnessCos x * witnessCos y))
      (g := fun ω : ℝ × ℝ ↦
        (ω.1 * ω.2) * (witnessCos x * witnessSin y + witnessSin x * witnessCos y))
      h1_int h2_int,
    integral_mul_const, integral_mul_const, integral_mul_const]
  have hf1 : ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂P₀ = 1 := by
    rw [integral_prod _ (hsq.comp_fst (ν := gaussianReal 0 1))]
    simp [integral_const, witness_integral_sq_gaussianReal]
  have hf2 : ∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂P₀ = 1 := by
    rw [integral_prod _ (hsq.comp_snd (μ := gaussianReal 0 1))]
    simp [witness_integral_sq_gaussianReal]
  have hcross : ∫ ω : ℝ × ℝ, ω.1 * ω.2 ∂P₀ = 0 := by
    change ∫ ω : ℝ × ℝ, id ω.1 * id ω.2 ∂P₀ = 0
    rw [integral_prod_mul (f := id) (g := id)]
    simp
  rw [hf1, hf2, hcross, one_mul, zero_mul, one_mul, add_zero]

private lemma witness_stationary_covKernel :
    let _ : CompactSpace witnessSubgroup :=
      isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
    let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
    let _ : BorelSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
    IsStationaryKernel (compactSubgroupFourierDuality witnessSubgroup_isClosed).systemG
      (fun x y : UnitAddCircle ↦
        ∫ ω : ℝ × ℝ, witnessXtilde ω x * witnessXtilde ω y
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      witnessKHatX := by
  classical
  let _ : CompactSpace witnessSubgroup :=
    isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
  let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
  let _ : MeasurableSpace
      (PontryaginDual (Multiplicative UnitAddCircle) ⧸
        PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
  let _ : BorelSpace
      (PontryaginDual (Multiplicative UnitAddCircle) ⧸
        PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
  let _ : DiscreteTopology (PontryaginDual (Multiplicative UnitAddCircle)) := inferInstance
  let _ : SigmaCompactSpace (PontryaginDual (Multiplicative UnitAddCircle)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable UnitAddCircle
  let _ : Countable (PontryaginDual (Multiplicative UnitAddCircle)) :=
    countable_of_discrete_sigmaCompact _
  let sys := (compactSubgroupFourierDuality witnessSubgroup_isClosed).systemG
  have hμ : sys.μDual = Measure.count := rfl
  have hk_nn : ∀ χ, 0 ≤ witnessKHatX χ := fun χ ↦ by
    dsimp only [witnessKHatX]
    split_ifs <;> norm_num
  have hk_le : ∀ χ, witnessKHatX χ ≤ 1 / 2 := fun χ ↦ by
    dsimp only [witnessKHatX]
    split_ifs <;> norm_num
  have hk_supp : Function.support witnessKHatX ⊆ ({witnessChi1, witnessChi1⁻¹} : Set _) := by
    intro χ hχ
    simp only [Function.mem_support, witnessKHatX] at hχ
    split_ifs at hχ with h
    · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h
    · exact absurd rfl hχ
  have hfin : (Function.support witnessKHatX).Finite :=
    ((Set.finite_singleton witnessChi1⁻¹).insert witnessChi1).subset hk_supp
  have hk1 : MemLp witnessKHatX 1 sys.μDual := by
    rw [hμ, memLp_one_iff_integrable, integrable_count_iff]
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun χ hχ ↦ ?_
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hχ
    simp [hχ]
  have hktop : MemLp witnessKHatX ⊤ sys.μDual := by
    rw [hμ]
    refine memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable (1 / 2)
      (.of_forall fun χ ↦ ?_)
    rw [Real.norm_of_nonneg (hk_nn χ)]
    exact hk_le χ
  refine IsStationaryKernel.ofSpectralIntegral hk1 hktop (.of_forall hk_nn) fun x y ↦ ?_
  rw [witness_covKernel_eval x y]
  change ((witnessCos x * witnessCos y + witnessSin x * witnessSin y : ℝ) : ℂ) =
    ∫ χ, (witnessKHatX χ : ℂ) * (χ (Multiplicative.ofAdd (x - y)) : ℂ) ∂Measure.count
  let f : PontryaginDual (Multiplicative UnitAddCircle) → ℂ :=
    fun χ ↦ (witnessKHatX χ : ℂ) * (χ (Multiplicative.ofAdd (x - y)) : ℂ)
  have hf_supp : ∀ χ ∉ ({witnessChi1, witnessChi1⁻¹} : Finset _), f χ = 0 := by
    intro χ hχ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hχ
    dsimp only [f, witnessKHatX]
    split_ifs with h
    · exact absurd h (not_or.mpr hχ)
    · simp
  have hf_int : Integrable f Measure.count := by
    rw [integrable_count_iff]
    exact summable_of_ne_finset_zero (s := ({witnessChi1, witnessChi1⁻¹} : Finset _))
      fun χ hχ ↦ by simp [hf_supp χ hχ]
  rw [integral_countable hf_int]
  have htsum : (∑' χ, (Measure.count : Measure _).real {χ} • f χ) =
      ∑ χ ∈ ({witnessChi1, witnessChi1⁻¹} : Finset _), f χ := by
    rw [tsum_eq_sum]
    · refine Finset.sum_congr rfl fun χ _ ↦ ?_
      simp [measureReal_def]
    · intro χ hχ
      simp [hf_supp χ hχ]
  rw [htsum, Finset.sum_pair witnessChi1_ne_inv]
  have h1 : f witnessChi1 = (1 / 2 : ℂ) * (fourier (1 : ℤ) (x - y) : ℂ) := by
    dsimp only [f, witnessKHatX]
    split_ifs with h
    · dsimp only [witnessChi1]
      rw [TauCeti.coe_fourierPontryaginDual]
      push_cast; rfl
    · exact absurd (Or.inl rfl) h
  have h2 : f witnessChi1⁻¹ = (1 / 2 : ℂ) * star (fourier (1 : ℤ) (x - y) : ℂ) := by
    dsimp only [f, witnessKHatX]
    split_ifs with h
    · rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]
      dsimp only [witnessChi1]
      rw [TauCeti.coe_fourierPontryaginDual]
      push_cast; rfl
    · exact absurd (Or.inr rfl) h
  rw [h1, h2, ← mul_add, RCLike.star_def, Complex.add_conj]
  have hre : (fourier (1 : ℤ) (x - y) : ℂ).re =
      witnessCos x * witnessCos y + witnessSin x * witnessSin y := by
    have hmul : (fourier (1 : ℤ) (x - y) : ℂ) =
        (fourier (1 : ℤ) x : ℂ) * star (fourier (1 : ℤ) y : ℂ) := by
      have hf (z : UnitAddCircle) :
          (fourier (1 : ℤ) z : ℂ) =
            (TauCeti.fourierPontryaginDual 1 (Multiplicative.ofAdd z) : ℂ) := by
        rw [TauCeti.coe_fourierPontryaginDual]
        rfl
      rw [hf (x - y), hf x, hf y, sub_eq_add_neg, ofAdd_add, map_mul,
        ofAdd_neg, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, ← RCLike.star_def]
    rw [hmul, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    dsimp only [witnessCos, witnessSin, ContinuousMap.coe_mk]
    ring
  rw [hre]
  push_cast; ring

/-- Unconditional, non-degenerate inhabitant of `StationaryGaussianCompactProcess` on
`G = ℝ / ℤ` with two-element subgroup `H = {0, 1/2}` and bivariate standard normal measure on
`ℝ × ℝ`. -/
def nonvacuousStationaryGaussianCompactProcess :
    let _ : CompactSpace witnessSubgroup :=
      isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
    let _ : BorelSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
    StationaryGaussianCompactProcess UnitAddCircle witnessSubgroup witnessSubgroup_isClosed
      (ℝ × ℝ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let _ : CompactSpace witnessSubgroup :=
    isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
  let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
  let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
  let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := borel _
  let _ : BorelSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
  let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
  let _ : MeasurableSpace
      (PontryaginDual (Multiplicative UnitAddCircle) ⧸
        PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
  let _ : BorelSpace
      (PontryaginDual (Multiplicative UnitAddCircle) ⧸
        PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
  exact
    { X := witnessX
      measurable_X :=
        ((ContinuousMap.toLp 2 (addHaarProb UnitAddCircle) ℝ).continuous.comp
          ((continuous_fst.smul continuous_const).add
            (continuous_snd.smul continuous_const))).measurable
      hasGaussianLaw_X := witness_hasGaussianLaw_X
      centered_X := witness_centered_X
      Xtilde := witnessXtilde
      measurable_Xtilde :=
        ((continuous_fst.smul continuous_const).add
          (continuous_snd.smul continuous_const)).measurable
      ae_toLp_Xtilde := .of_forall fun _ ↦ rfl
      kHatX := witnessKHatX
      stationary_covKernel := witness_stationary_covKernel }

/-- Non-degeneracy of `nonvacuousStationaryGaussianCompactProcess`: its pointwise variance at `0`
equals `1`. -/
theorem nonvacuousStationaryGaussianCompactProcess_covKernel_zero_zero :
    let _ : CompactSpace witnessSubgroup :=
      isCompact_iff_compactSpace.mp witnessSubgroup_isClosed.isCompact
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := borel _
    let _ : BorelSpace (Lp ℝ 2 (addHaarProb witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative witnessSubgroup)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative witnessSubgroup)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
    let _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
    let _ : MeasurableSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := borel _
    let _ : BorelSpace
        (PontryaginDual (Multiplicative UnitAddCircle) ⧸
          PontryaginDual.dualAnnihilator witnessSubgroup.toSubgroup) := ⟨rfl⟩
    nonvacuousStationaryGaussianCompactProcess.covKernel 0 0 = 1 := by
  dsimp only
  change (∫ ω : ℝ × ℝ, witnessXtilde ω 0 * witnessXtilde ω 0
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = 1
  rw [witness_covKernel_eval 0 0]
  have h0 : (fourier (1 : ℤ) (0 : UnitAddCircle) : ℂ) = 1 := by
    have hf : (fourier (1 : ℤ) (0 : UnitAddCircle) : ℂ) =
        (TauCeti.fourierPontryaginDual 1 (Multiplicative.ofAdd (0 : UnitAddCircle)) : ℂ) := by
      rw [TauCeti.coe_fourierPontryaginDual]
      rfl
    rw [hf, ofAdd_zero, map_one, Circle.coe_one]
  dsimp only [witnessCos, witnessSin, ContinuousMap.coe_mk]
  rw [h0]
  norm_num

end StationaryGaussianProcess

end Papers.arxiv_2608_04853

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Boundary Calculus, Real-Locus Identity Principle, and Unit-Disc Hopf Lemma

Analytic and differential-geometric boundary calculus tools underlying Yun Gao, *A High-Rank Gap
Theorem for Type-I Bounded Symmetric Domains* (`arXiv:2609.06348`):

1. **Submersion form of the real implicit function theorem**: a `C^k` map (`1 ≤ k`) between
   finite-dimensional real normed spaces whose differential at `p` is surjective admits a local
   `C^k` product chart straightening the map to affine projection onto the second factor, yielding
   the codimension formula and the curve characterization of the kernel of `fderiv ℝ Φ p`.
2. **Multi-variable holomorphic identity principle from the real locus**: a Banach-space-valued
   holomorphic map on a finite-dimensional complex polydisc or open neighborhood of `0` in `ι → ℂ`
   that vanishes at all points with real coordinates vanishes identically.
3. **Scalar unit-disc Hopf boundary lemma and holomorphic norm-deficit constant lemma**: a
   nonnegative superharmonic function on the open complex unit disc `Δ` that is `C¹` near `1` and
   vanishes at `1` either vanishes identically on `Δ` or has a strictly positive radial boundary
   difference-quotient limit at `1`; consequently, a holomorphic `EuclideanSpace ℂ ι`-valued map
   past the closed unit disc bounded in squared norm by `C = ‖h 1‖ ^ 2` with vanishing radial
   norm-deficit slope at `1` is constant on the closed unit disc.

## Main declarations

* `Papers.arxiv_2609_06348.exists_submersion_chart`: submersion straightening chart for a `C^k`
  map with surjective differential between finite-dimensional real vector spaces.
* `Papers.arxiv_2609_06348.submersion_ker_finrank_add`: rank-nullity codimension identity
  `finrank ℝ (ker (fderiv ℝ Φ p)) + finrank ℝ F = finrank ℝ E` for a surjective differential.
* `Papers.arxiv_2609_06348.mem_ker_fderiv_iff_exists_level_curve`: tangent-vector characterization
  of `ker (fderiv ℝ Φ p)` as velocities at `0` of local `C^k` curves in `Φ ⁻¹' {Φ p}`.
* `Papers.arxiv_2609_06348.eq_zero_on_ball_of_real_locus`: vanishing on
  `Metric.ball (0 : ι → ℂ) r` of a holomorphic map vanishing on `{x | ∀ i, (x i).im = 0}`.
* `Papers.arxiv_2609_06348.eventually_eq_zero_of_real_locus`: local germ version at `0 ∈ W` for
  an open set `W ⊆ ι → ℂ`.
* `Papers.arxiv_2609_06348.eq_zero_or_tendsto_pos_div_one_sub_of_laplacian_nonpos`: scalar Hopf
  boundary dichotomy on the unit disc at boundary point `1`.
* `Papers.arxiv_2609_06348.eq_zero_of_tendsto_zero_div_one_sub_of_laplacian_nonpos`: vanishing on
  the unit disc when the radial boundary difference quotient at `1` tends to `0`.
* `Papers.arxiv_2609_06348.eq_on_closedBall_of_tendsto_norm_sq_deficit_zero`: constancy on the
  closed unit disc of a holomorphic `EuclideanSpace ℂ ι`-valued map whose squared-norm deficit has
  zero radial slope at `1`.

## Source correspondence

* Section 2, Real Implicit Function Theorem (`\begin{realift}`):
  `exists_submersion_chart`, `submersion_ker_finrank_add`,
  `mem_ker_fderiv_iff_exists_level_curve`.
* Section 2, proof of Proposition, holomorphic identity
  theorem from real parameters: `eq_zero_on_ball_of_real_locus`,
  `eventually_eq_zero_of_real_locus`.
* Section 5, unit-disc Hopf boundary lemma before Lemma and norm-deficit
  constancy step in the proof of Proposition:
  `eq_zero_or_tendsto_pos_div_one_sub_of_laplacian_nonpos`,
  `eq_zero_of_tendsto_zero_div_one_sub_of_laplacian_nonpos`,
  `eq_on_closedBall_of_tendsto_norm_sq_deficit_zero`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Real Complex
open scoped ContDiff Topology

namespace Papers.arxiv_2609_06348

section Submersion

private theorem exists_submersion_chart_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} (hO : IsOpen O) {Φ : E → F} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ O) {p : E} (hp : p ∈ O)
    (hsurj : Surjective (fderiv ℝ Φ p)) :
    ∃ (O₀ : Set E) (U₀ : Set (LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F))) (V₀ : Set F)
      (Ψ : OpenPartialHomeomorph E (LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F) × F)),
      IsOpen O₀ ∧ p ∈ O₀ ∧ O₀ ⊆ O ∧
      IsOpen U₀ ∧ (0 : LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F)) ∈ U₀ ∧
      IsOpen V₀ ∧ (0 : F) ∈ V₀ ∧
      Ψ.source = O₀ ∧ Ψ.target = U₀ ×ˢ V₀ ∧
      ContDiffOn ℝ k Ψ O₀ ∧ ContDiffOn ℝ k Ψ.symm (U₀ ×ˢ V₀) ∧
      Ψ p = (0, 0) ∧
      (∀ u ∈ U₀, ∀ v ∈ V₀, Φ (Ψ.symm (u, v)) = Φ p + v) ∧
      (∀ u : LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F),
        fderiv ℝ Ψ.symm (0, 0) (u, 0) = (u : E)) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk (by simp)
  set L : E →L[ℝ] F := fderiv ℝ Φ p
  set K : Submodule ℝ E := LinearMap.ker (L : E →ₗ[ℝ] F)
  obtain ⟨Q, hKQ⟩ := Submodule.exists_isCompl K
  let πK : E →L[ℝ] K := (K.projectionOnto Q hKQ).toContinuousLinearMap
  have hπK_mem : ∀ u : K, πK (u : E) = u := fun u ↦ Submodule.projectionOnto_apply_left hKQ u
  let A : E →ₗ[ℝ] K × F := (πK : E →ₗ[ℝ] K).prod (L : E →ₗ[ℝ] F)
  have hA_bij : Bijective A := by
    refine ⟨fun w₁ w₂ hw ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
    · have hw0 : A (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero.mpr hw]
      have hw1 : πK (w₁ - w₂) = 0 := congrArg Prod.fst hw0
      have hw2 : w₁ - w₂ ∈ K := LinearMap.mem_ker.mpr (congrArg Prod.snd hw0)
      have hu0 : (⟨w₁ - w₂, hw2⟩ : K) = 0 := by
        rw [← hπK_mem ⟨w₁ - w₂, hw2⟩]
        exact hw1
      exact sub_eq_zero.mp (congrArg Subtype.val hu0)
    · obtain ⟨w₀, hw₀⟩ := hsurj v
      refine ⟨(u : E) + (w₀ - (πK w₀ : E)), Prod.ext ?_ ?_⟩
      · change πK ((u : E) + (w₀ - (πK w₀ : E))) = u
        rw [map_add, map_sub, hπK_mem u, hπK_mem (πK w₀), sub_self, add_zero]
      · change L ((u : E) + (w₀ - (πK w₀ : E))) = v
        have huK : L (u : E) = 0 := LinearMap.mem_ker.mp u.2
        have hπK : L (πK w₀ : E) = 0 := LinearMap.mem_ker.mp (πK w₀).2
        rw [map_add, map_sub, huK, hπK, sub_zero, zero_add, hw₀]
  let e : E ≃L[ℝ] K × F := (LinearEquiv.ofBijective A hA_bij).toContinuousLinearEquiv
  let g : E → K × F := fun x ↦ (πK (x - p), Φ x - Φ p)
  have hg_cd : ContDiffOn ℝ k g O := by
    refine ContDiffOn.prodMk ?_ (hΦ.sub contDiffOn_const)
    exact (πK.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.of_le le_top
  have hΦ_fderiv : HasFDerivAt Φ L p :=
    ((hΦ.contDiffAt (hO.mem_nhds hp)).differentiableAt hk0).hasFDerivAt
  have hg_fderiv : HasFDerivAt g (e : E →L[ℝ] K × F) p := by
    have h1 : HasFDerivAt (fun x ↦ πK (x - p)) πK p :=
      (πK.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).congr_fderiv
        (ContinuousLinearMap.comp_id πK)
    have h2 : HasFDerivAt (fun x ↦ Φ x - Φ p) L p := hΦ_fderiv.sub_const (Φ p)
    exact (h1.prodMk h2).congr_fderiv (by ext w <;> rfl)
  obtain ⟨Θ, hΘ_eq, hpΘ, hΘ_sub, hΘ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_cd hO hp hk hg_fderiv.fderiv.symm
  have hgp : g p = (0, 0) := by simp [g]
  have h0Θ : ((0 : K), (0 : F)) ∈ Θ.target := by
    rw [← hgp, ← hΘ_eq]
    exact Θ.map_source hpΘ
  obtain ⟨U₀, V₀, hU₀, hV₀, h0U₀, h0V₀, hUV_sub⟩ :=
    isOpen_prod_iff.mp Θ.open_target 0 0 h0Θ
  let Ψ : OpenPartialHomeomorph E (K × F) :=
    (Θ.symm.restrOpen (U₀ ×ˢ V₀) (hU₀.prod hV₀)).symm
  have hΨ_coe : (Ψ : E → K × F) = g := hΘ_eq
  have hΨ_symm_coe : (Ψ.symm : K × F → E) = Θ.symm := rfl
  have hΨ_target : Ψ.target = U₀ ×ˢ V₀ := by
    change Θ.target ∩ (U₀ ×ˢ V₀) = U₀ ×ˢ V₀
    exact inter_eq_right.mpr hUV_sub
  let O₀ : Set E := Ψ.source
  have hO₀_open : IsOpen O₀ := Ψ.open_source
  have hpO₀ : p ∈ O₀ := by
    change p ∈ Θ.source ∧ Θ p ∈ U₀ ×ˢ V₀
    refine ⟨hpΘ, ?_⟩
    rw [hΘ_eq, hgp]
    exact ⟨h0U₀, h0V₀⟩
  have hO₀_sub : O₀ ⊆ O := fun x hx ↦ hΘ_sub hx.1
  have hΨ_cd : ContDiffOn ℝ k Ψ O₀ := by
    rw [hΨ_coe]
    exact hg_cd.mono hO₀_sub
  have hΨ_symm_cd : ContDiffOn ℝ k Ψ.symm (U₀ ×ˢ V₀) := by
    rw [hΨ_symm_coe]
    exact hΘ_symm_cd.mono hUV_sub
  have hΨp : Ψ p = (0, 0) := by rw [hΨ_coe, hgp]
  refine ⟨O₀, U₀, V₀, Ψ, hO₀_open, hpO₀, hO₀_sub, hU₀, h0U₀, hV₀, h0V₀,
    rfl, hΨ_target, hΨ_cd, hΨ_symm_cd, hΨp, ?_, ?_⟩
  · intro u hu v hv
    have huv : (u, v) ∈ Ψ.target := by
      rw [hΨ_target]
      exact ⟨hu, hv⟩
    have hrinv := Ψ.right_inv huv
    rw [hΨ_coe] at hrinv
    have hsnd : Φ (Ψ.symm (u, v)) - Φ p = v := congrArg Prod.snd hrinv
    exact sub_eq_iff_eq_add'.mp hsnd
  · intro u
    have h0_mem : ((0 : K), (0 : F)) ∈ U₀ ×ˢ V₀ := ⟨h0U₀, h0V₀⟩
    have hsymm_diff : DifferentiableAt ℝ Ψ.symm (0, 0) :=
      (hΨ_symm_cd.contDiffAt ((hU₀.prod hV₀).mem_nhds h0_mem)).differentiableAt hk0
    have hcomp_deriv : HasFDerivAt (Ψ.symm ∘ g)
        ((fderiv ℝ Ψ.symm (0, 0)).comp (e : E →L[ℝ] K × F)) p := by
      refine HasFDerivAt.comp p ?_ hg_fderiv
      rw [hgp]
      exact hsymm_diff.hasFDerivAt
    have hev_id : Ψ.symm ∘ g =ᶠ[𝓝 p] id := by
      filter_upwards [hO₀_open.mem_nhds hpO₀] with x hx
      simpa [Function.comp_apply, hΨ_coe] using Ψ.left_inv hx
    have hid_eq := (hcomp_deriv.congr_of_eventuallyEq hev_id.symm).unique (hasFDerivAt_id p)
    have happ := congrArg (fun M : E →L[ℝ] E ↦ M (u : E)) hid_eq
    have heu : e (u : E) = (u, 0) := by
      apply Prod.ext
      · exact hπK_mem u
      · exact LinearMap.mem_ker.mp u.2
    simpa [ContinuousLinearMap.comp_apply, heu] using happ

/-- **Submersion form of the real implicit function theorem.** Let `E` be a finite-dimensional real
normed space, `F` a real normed space, `O ⊆ E` an open set, and `Φ : E → F` a `C^k` map on `O`
(`1 ≤ k`) whose Fréchet derivative at `p ∈ O` is surjective. Putting
`K = LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F)`, there exist open neighborhoods `O₀ ⊆ O` of `p`,
`U₀ ⊆ K` of `0`, and `V₀ ⊆ F` of `0`, together with an `OpenPartialHomeomorph` `Ψ : E → K × F` from
`O₀` onto `U₀ ×ˢ V₀` that is `C^k` with `C^k` inverse, sends `p` to `(0, 0)`, and satisfies
`Φ (Ψ.symm (u, v)) = Φ p + v` for all `u ∈ U₀` and `v ∈ V₀`. -/
theorem exists_submersion_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} (hO : IsOpen O) {Φ : E → F} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ O) {p : E} (hp : p ∈ O)
    (hsurj : Surjective (fderiv ℝ Φ p)) :
    ∃ (O₀ : Set E) (U₀ : Set (LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F))) (V₀ : Set F)
      (Ψ : OpenPartialHomeomorph E (LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F) × F)),
      IsOpen O₀ ∧ p ∈ O₀ ∧ O₀ ⊆ O ∧
      IsOpen U₀ ∧ (0 : LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F)) ∈ U₀ ∧
      IsOpen V₀ ∧ (0 : F) ∈ V₀ ∧
      Ψ.source = O₀ ∧ Ψ.target = U₀ ×ˢ V₀ ∧
      ContDiffOn ℝ k Ψ O₀ ∧ ContDiffOn ℝ k Ψ.symm (U₀ ×ˢ V₀) ∧
      Ψ p = (0, 0) ∧
      (∀ u ∈ U₀, ∀ v ∈ V₀, Φ (Ψ.symm (u, v)) = Φ p + v) := by
  obtain ⟨O₀, U₀, V₀, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩ :=
    exists_submersion_chart_aux hO hk hΦ hp hsurj
  exact ⟨O₀, U₀, V₀, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **Rank-nullity codimension formula for a submersion.** If `fderiv ℝ Φ p : E →L[ℝ] F` is
surjective on a finite-dimensional real normed space `E`, then the dimension of its kernel plus the
dimension of `F` equals the dimension of `E`. -/
theorem submersion_ker_finrank_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} {p : E}
    (hsurj : Surjective (fderiv ℝ Φ p)) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F)) + Module.finrank ℝ F =
      Module.finrank ℝ E := by
  have hrange : LinearMap.range (fderiv ℝ Φ p : E →ₗ[ℝ] F) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ Φ p : E →ₗ[ℝ] F)
  rw [hrange, finrank_top, add_comm] at hrn
  exact hrn

/-- **Tangent-space characterization of a submersion level set.** For a `C^k` map `Φ : E → F`
(`1 ≤ k`) on an open subset `O` of a finite-dimensional real normed space `E` into a real normed
space `F` with surjective differential at `p ∈ O`, a vector `v : E` lies in
`LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F)` if and only if `v` is the velocity at `0` of a `C^k`
curve `γ : ℝ → E` through `p` remaining in `Φ ⁻¹' {Φ p} ∩ O` near `0`. -/
theorem mem_ker_fderiv_iff_exists_level_curve
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} (hO : IsOpen O) {Φ : E → F} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ O) {p : E} (hp : p ∈ O)
    (hsurj : Surjective (fderiv ℝ Φ p)) {v : E} :
    v ∈ LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F) ↔
      ∃ γ : ℝ → E, ContDiffAt ℝ k γ 0 ∧ γ 0 = p ∧
        (∀ᶠ t in 𝓝 0, γ t ∈ Φ ⁻¹' {Φ p} ∩ O) ∧ deriv γ 0 = v := by
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk (by simp)
  constructor
  · intro hv
    obtain ⟨O₀, U₀, V₀, Ψ, _, hpO₀, hO₀_sub, hU₀, h0U₀, hV₀, h0V₀,
      hΨ_src, hΨ_tgt, _, hΨ_symm_cd, hΨp, hΦ_eq, hfderiv_u⟩ :=
      exists_submersion_chart_aux hO hk hΦ hp hsurj
    let u : LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F) := ⟨v, hv⟩
    let c : ℝ → LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F) × F := fun t ↦ (t • u, 0)
    let γ : ℝ → E := fun t ↦ Ψ.symm (c t)
    have hc0 : c 0 = (0, 0) := by simp [c]
    have hc_cd : ContDiff ℝ ⊤ c :=
      (contDiff_id.smul contDiff_const).prodMk contDiff_const
    have hsymm_cd0 : ContDiffAt ℝ k Ψ.symm (0, 0) :=
      hΨ_symm_cd.contDiffAt ((hU₀.prod hV₀).mem_nhds ⟨h0U₀, h0V₀⟩)
    have hγ_cd : ContDiffAt ℝ k γ 0 := by
      change ContDiffAt ℝ k (Ψ.symm ∘ c) 0
      refine ContDiffAt.comp 0 ?_ (hc_cd.contDiffAt.of_le le_top)
      rw [hc0]
      exact hsymm_cd0
    have hγ0 : γ 0 = p := by
      change Ψ.symm (c 0) = p
      rw [hc0, ← hΨp]
      exact Ψ.left_inv (hΨ_src.symm ▸ hpO₀)
    have hγ_mem : ∀ᶠ t in 𝓝 0, γ t ∈ Φ ⁻¹' {Φ p} ∩ O := by
      have htu : ∀ᶠ t in 𝓝 (0 : ℝ), t • u ∈ U₀ := by
        have hcont : Continuous (fun t : ℝ ↦ t • u) := continuous_id.smul continuous_const
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU₀.mem_nhds h0U₀)
      filter_upwards [htu] with t ht
      refine ⟨?_, ?_⟩
      · change Φ (Ψ.symm (t • u, 0)) = Φ p
        rw [hΦ_eq (t • u) ht 0 h0V₀, add_zero]
      · have hct : (t • u, (0 : F)) ∈ Ψ.target := by
          rw [hΨ_tgt]
          exact ⟨ht, h0V₀⟩
        exact hO₀_sub (hΨ_src ▸ Ψ.map_target hct)
    have hγ_deriv : deriv γ 0 = v := by
      let Lc : ℝ →L[ℝ] LinearMap.ker (fderiv ℝ Φ p : E →ₗ[ℝ] F) × F :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight u).prod 0
      have hsymm_diff : DifferentiableAt ℝ Ψ.symm (0, 0) := hsymm_cd0.differentiableAt hk0
      have h1 : HasFDerivAt Ψ.symm (fderiv ℝ Ψ.symm (0, 0)) (Lc 0) := by
        simpa [Lc] using hsymm_diff.hasFDerivAt
      have hcomp : HasDerivAt γ (fderiv ℝ Ψ.symm (0, 0) (u, 0)) 0 := by
        simpa [Lc, γ, c, Function.comp_def] using (h1.comp 0 Lc.hasFDerivAt).hasDerivAt
      rw [hfderiv_u u] at hcomp
      exact hcomp.deriv
    exact ⟨γ, hγ_cd, hγ0, hγ_mem, hγ_deriv⟩
  · rintro ⟨γ, hγ_cd, hγ0, hγ_mem, rfl⟩
    rw [LinearMap.mem_ker]
    have hγ_diff : HasDerivAt γ (deriv γ 0) 0 := (hγ_cd.differentiableAt hk0).hasDerivAt
    have hΦ_diff : HasFDerivAt Φ (fderiv ℝ Φ p) (γ 0) := by
      rw [hγ0]
      exact ((hΦ.contDiffAt (hO.mem_nhds hp)).differentiableAt hk0).hasFDerivAt
    have hcomp : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ p (deriv γ 0)) 0 :=
      hΦ_diff.comp_hasDerivAt 0 hγ_diff
    have hev : (Φ ∘ γ) =ᶠ[𝓝 0] fun _ ↦ Φ p :=
      hγ_mem.mono fun t ht ↦ ht.1
    exact hcomp.unique ((hasDerivAt_const 0 (Φ p)).congr_of_eventuallyEq hev)

end Submersion

section IdentityPrinciple

/-- **Multi-variable holomorphic identity principle from the real locus (polydisc form).** Let `f`
be a holomorphic map from the open sup-norm ball `Metric.ball (0 : ι → ℂ) r` (`0 < r`, `ι` finite)
into a complex Banach space `E`. If `f` vanishes at every point of `Metric.ball 0 r` whose
coordinates all have zero imaginary part, then `f` vanishes identically on `Metric.ball 0 r`. -/
theorem eq_zero_on_ball_of_real_locus
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hreal : ∀ x ∈ Metric.ball (0 : ι → ℂ) r, (∀ i, (x i).im = 0) → f x = 0) :
    ∀ z ∈ Metric.ball (0 : ι → ℂ) r, f z = 0 := by
  classical
  have haux : ∀ (n : ℕ) (z : ι → ℂ), z ∈ Metric.ball (0 : ι → ℂ) r →
      (Finset.univ.filter fun i ↦ (z i).im ≠ 0).card = n → f z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz hcard
      refine hreal z hz fun i ↦ ?_
      by_contra him
      have hi : i ∈ Finset.univ.filter fun j ↦ (z j).im ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩
      exact absurd hcard (Finset.card_ne_zero_of_mem hi)
    | succ n ih =>
      intro z hz hcard
      have hne : (Finset.univ.filter fun i ↦ (z i).im ≠ 0).Nonempty :=
        Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
      obtain ⟨i₀, hi₀⟩ := hne
      have hz_norm : ∀ i, ‖z i‖ < r :=
        (pi_norm_lt_iff hr).mp (by simpa [mem_ball, dist_zero_right] using hz)
      let upd : ℂ → (ι → ℂ) := fun w ↦ Function.update z i₀ w
      have hupd_diff : Differentiable ℂ upd := by
        rw [differentiable_pi]
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp [upd]
        · simp [upd, hi]
      have hupd_maps : MapsTo upd (Metric.ball (0 : ℂ) r) (Metric.ball (0 : ι → ℂ) r) := by
        intro w hw
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
        intro i
        by_cases hi : i = i₀
        · subst hi
          simpa [upd, mem_ball, dist_zero_right] using hw
        · simpa [upd, hi] using hz_norm i
      let g : ℂ → E := f ∘ upd
      have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r) :=
        hf.comp hupd_diff.differentiableOn hupd_maps
      have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r) :=
        hg_diff.analyticOnNhd isOpen_ball
      have hg_real : ∀ t : ℝ, |t| < r → g (t : ℂ) = 0 := by
        intro t ht
        have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
        refine ih (upd (t : ℂ)) (hupd_maps ht_ball) ?_
        have hfilter_eq : (Finset.univ.filter fun i ↦ (upd (t : ℂ) i).im ≠ 0) =
            (Finset.univ.filter fun i ↦ (z i).im ≠ 0).erase i₀ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hi : i = i₀
          · subst hi
            simp [upd]
          · simp [upd, hi]
        rw [hfilter_eq, Finset.card_erase_of_mem hi₀, hcard]
        rfl
      have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        rw [mem_nhdsWithin] at hU
        obtain ⟨V, hVopen, h0V, hVU⟩ := hU
        obtain ⟨δ, hδ, hball_V⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
        set t : ℝ := min (r / 2) (δ / 2)
        have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ)
        have ht_lt_r : |t| < r := by
          rw [abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ)
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        exact ⟨(t : ℂ), hVU ⟨hball_V ht_ball, ht_ne⟩, hg_real t ht_lt_r⟩
      have hg_zero : EqOn g 0 (Metric.ball (0 : ℂ) r) :=
        hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hfreq
      have hzi₀ : z i₀ ∈ Metric.ball (0 : ℂ) r := by
        simpa [mem_ball, dist_zero_right] using hz_norm i₀
      have hval := hg_zero hzi₀
      simpa [g, upd, Function.update_eq_self] using hval
  intro z hz
  exact haux _ z hz rfl

/-- **Local multi-variable holomorphic identity principle from the real locus.** Let `W ⊆ ι → ℂ` be
an open neighborhood of `0` (`ι` finite) and `f : (ι → ℂ) → E` a holomorphic map on `W` into a
complex Banach space `E`. If `f` vanishes at every point of `W` whose coordinates all have zero
imaginary part, then `f` vanishes on a neighborhood of `0`. -/
theorem eventually_eq_zero_of_real_locus
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {W : Set (ι → ℂ)} (hW : IsOpen W) (h0 : 0 ∈ W) {f : (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f W)
    (hreal : ∀ x ∈ W, (∀ i, (x i).im = 0) → f x = 0) :
    ∀ᶠ z in 𝓝 (0 : ι → ℂ), f z = 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
  exact eq_zero_on_ball_of_real_locus hr (hf.mono hball) (fun x hx ↦ hreal x (hball hx)) z hz

end IdentityPrinciple

section HopfUnitDisc

/-- **Scalar Hopf boundary lemma on the unit disc at `1`.** Let `u : ℂ → ℝ` be `C²` on the open unit
disc `Metric.ball (0 : ℂ) 1` and `C¹` on a neighborhood of `1`, with `0 ≤ u` and `Δ u ≤ 0` on
`Metric.ball (0 : ℂ) 1` and `u 1 = 0`. Then either `u` vanishes identically on
`Metric.ball (0 : ℂ) 1`, or the radial difference quotient `u t / (1 - t)` converges as `t → 1⁻` to
a strictly positive limit. -/
theorem eq_zero_or_tendsto_pos_div_one_sub_of_laplacian_nonpos
    {u : ℂ → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    (hu_c1 : ∃ V ∈ 𝓝 (1 : ℂ), ContDiffOn ℝ 1 u V)
    (hu_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u z)
    (hu_lap : ∀ z ∈ Metric.ball (0 : ℂ) 1, Laplacian.laplacian u z ≤ 0)
    (hu_one : u 1 = 0) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, u z = 0) ∨
      ∃ c > 0, Filter.Tendsto (fun t : ℝ ↦ u t / (1 - t)) (𝓝[<] 1) (𝓝 c) := by
  by_cases hall : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = 0
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨z₀, hz₀, huz₀⟩ := hall
    have hpos : ∀ a ∈ Metric.ball (0 : ℂ) 1, 0 < u a := by
      intro a ha
      by_contra hle
      have hua : u a = 0 := le_antisymm (not_lt.mp hle) (hu_nonneg a ha)
      have hmin : IsMinOn u (Metric.ball (0 : ℂ) 1) a := fun z hz ↦ by
        change u a ≤ u z
        rw [hua]
        exact hu_nonneg z hz
      have hconst := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn isOpen_ball ha
        (convex_ball (0 : ℂ) 1).isPreconnected
        (fun z hz ↦ hu_c2.contDiffAt (isOpen_ball.mem_nhds hz)) hu_lap hmin
      exact huz₀ ((hconst hz₀).trans hua)
    obtain ⟨V, hV, huV⟩ := hu_c1
    have hu_cd1 : ContDiffAt ℝ 1 u 1 :=
      (huV.mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV))
    have hdiff1 : DifferentiableAt ℝ u 1 := hu_cd1.differentiableAt one_ne_zero
    have hcont1 : ContinuousAt u 1 := hu_cd1.continuousAt
    let r₀ : ℝ := 1 / 4
    let y : ℂ := ((3 / 4 : ℝ) : ℂ)
    have hr₀ : 0 < r₀ := by positivity
    have hyr : y + r₀ • (1 : ℂ) = 1 := by
      apply Complex.ext <;> norm_num [y, r₀]
    have hsub_ball : ∀ x ∈ closedBall y r₀, x ≠ 1 → x ∈ Metric.ball (0 : ℂ) 1 := by
      intro x hx hne
      rw [mem_closedBall, dist_eq_norm] at hx
      have hsq : Complex.normSq (x - y) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← Complex.sq_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      have hre_im : (x.re - 3 / 4) * (x.re - 3 / 4) + x.im * x.im ≤ 1 / 16 := by
        have h16 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
        rw [h16] at hsq
        simpa [Complex.normSq_apply, y] using hsq
      have hre_abs : |x.re - 3 / 4| ≤ 1 / 4 := by
        simpa [y, r₀] using (Complex.abs_re_le_norm (x - y)).trans hx
      have hre_le : x.re ≤ 1 := by linarith [(abs_le.mp hre_abs).2]
      have hre_lt : x.re < 1 := by
        refine lt_of_le_of_ne hre_le fun hre1 ↦ hne ?_
        have him0 : x.im = 0 := by nlinarith
        exact Complex.ext (by simpa using hre1) (by simpa using him0)
      have hnorm_sq_lt : ‖x‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      rw [mem_ball, dist_zero_right]
      nlinarith [norm_nonneg x]
    have hball_sub : Metric.ball y r₀ ⊆ Metric.ball (0 : ℂ) 1 := by
      intro x hx
      refine hsub_ball x (ball_subset_closedBall hx) ?_
      rintro rfl
      rw [← hyr, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg hr₀.le] at hx
      exact lt_irrefl _ hx
    have hucont : ContinuousOn u (closedBall y r₀) := by
      intro x hx
      by_cases hx1 : x = 1
      · subst hx1
        exact hcont1.continuousWithinAt
      · exact (hu_c2.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (hsub_ball x hx hx1))).continuousWithinAt
    have hfderiv_neg : fderiv ℝ u 1 1 < 0 := by
      have h := TauCeti.fderiv_neg_of_laplacian_nonpos_of_gt_ball_of_ge_sphere hr₀
        (norm_one (α := ℂ)) hucont
        (fun x hx ↦ hu_c2.contDiffAt (isOpen_ball.mem_nhds (hball_sub hx)))
        (hyr.symm ▸ hdiff1)
        (fun x hx ↦ hu_lap x (hball_sub hx))
        (fun x hx ↦ by rw [hyr, hu_one]; exact hpos x (hball_sub hx))
        (fun x hx ↦ by
          rw [hyr, hu_one]
          by_cases hx1 : x = 1
          · rw [hx1, hu_one]
          · exact hu_nonneg x (hsub_ball x (sphere_subset_closedBall hx) hx1))
      rwa [hyr] at h
    refine ⟨-fderiv ℝ u 1 1, neg_pos.mpr hfderiv_neg, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_ofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have h_fderiv := (hasFDerivAt_iff_tendsto.mp hdiff1.hasFDerivAt).comp h_ofReal
    refine h_fderiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    have hsub_pos : 0 < 1 - t := sub_pos.mpr ht
    have hsub_eq : (t : ℂ) - 1 = -((1 - t) • (1 : ℂ)) := by
      apply Complex.ext <;> simp
    have hnorm_sub : ‖(t : ℂ) - 1‖ = 1 - t := by
      have hcast : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by simp
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hsub_pos]
    rw [Function.comp_apply, hnorm_sub, hu_one, sub_zero, hsub_eq]
    simp only [map_neg, map_smul, smul_eq_mul, sub_neg_eq_add, Real.norm_eq_abs]
    rw [← abs_of_pos (inv_pos.mpr hsub_pos), ← abs_mul]
    congr 1
    field_simp [hsub_pos.ne']

/-- **Vanishing criterion from the scalar unit-disc Hopf boundary lemma.** If `u : ℂ → ℝ` is `C²` on
`Metric.ball (0 : ℂ) 1` and `C¹` near `1`, satisfies `0 ≤ u` and `Δ u ≤ 0` on
`Metric.ball (0 : ℂ) 1` with `u 1 = 0`, and its radial difference quotient `u t / (1 - t)` tends to
`0` as `t → 1⁻`, then `u` vanishes identically on `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_tendsto_zero_div_one_sub_of_laplacian_nonpos
    {u : ℂ → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    (hu_c1 : ∃ V ∈ 𝓝 (1 : ℂ), ContDiffOn ℝ 1 u V)
    (hu_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u z)
    (hu_lap : ∀ z ∈ Metric.ball (0 : ℂ) 1, Laplacian.laplacian u z ≤ 0)
    (hu_one : u 1 = 0)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ u t / (1 - t)) (𝓝[<] 1) (𝓝 0)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = 0 := by
  rcases eq_zero_or_tendsto_pos_div_one_sub_of_laplacian_nonpos hu_c2 hu_c1 hu_nonneg hu_lap hu_one
    with hall | ⟨c, hc_pos, hc_lim⟩
  · exact hall
  · exact absurd (tendsto_nhds_unique hc_lim hlim) hc_pos.ne'

section NormSqDeficit

attribute [local instance] InnerProductSpace.complexToReal

private theorem contDiffAt_and_laplacian_norm_sq_deficit
    {ι : Type*} [Fintype ι] {W : Set ℂ} (hW_open : IsOpen W)
    {h : ℂ → EuclideanSpace ℂ ι} (hh : DifferentiableOn ℂ h W) (C : ℝ) :
    (∀ ζ ∈ W, ContDiffAt ℝ 2 (fun w ↦ C - ‖h w‖ ^ 2) ζ) ∧
      (∀ ζ ∈ W, Laplacian.laplacian (fun w ↦ C - ‖h w‖ ^ 2) ζ ≤ 0) := by
  have hh_an : AnalyticOnNhd ℂ h W := hh.analyticOnNhd hW_open
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · exact contDiffAt_const.sub (((hh_an ζ hζ).harmonicAt.1).norm_sq ℝ)
  · have hharm : InnerProductSpace.HarmonicAt h ζ := (hh_an ζ hζ).harmonicAt
    have hc2_norm : ContDiffAt ℝ 2 (fun w ↦ ‖h w‖ ^ 2) ζ := hharm.1.norm_sq ℝ
    have hlap_sub : Laplacian.laplacian (fun w ↦ C - ‖h w‖ ^ 2) ζ =
        Laplacian.laplacian (fun _ : ℂ ↦ C) ζ -
          Laplacian.laplacian (fun w ↦ ‖h w‖ ^ 2) ζ :=
      contDiffAt_const.laplacian_sub hc2_norm
    rw [hlap_sub, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_sub, neg_nonpos,
      hharm.1.laplacian_norm_sq Complex.orthonormalBasisOneI, hharm.2.eq_of_nhds, Pi.zero_apply,
      inner_zero_right, mul_zero, add_zero]
    positivity

end NormSqDeficit

/-- **Holomorphic norm-deficit constancy lemma on the closed unit disc.** Let `W ⊆ ℂ` be an open
set containing `Metric.closedBall (0 : ℂ) 1` and `h : ℂ → EuclideanSpace ℂ ι` (`ι` finite) a
holomorphic map on `W`. If `‖h ζ‖ ^ 2 ≤ C` on `Metric.ball (0 : ℂ) 1`, `‖h 1‖ ^ 2 = C`, and the
radial norm-deficit quotient `(C - ‖h t‖ ^ 2) / (1 - t)` tends to `0` as `t → 1⁻`, then
`‖h ζ‖ ^ 2 = C` and `h ζ = h 1` for every `ζ ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem eq_on_closedBall_of_tendsto_norm_sq_deficit_zero
    {ι : Type*} [Fintype ι] {W : Set ℂ} (hW_open : IsOpen W)
    (hW_sub : Metric.closedBall (0 : ℂ) 1 ⊆ W) {h : ℂ → EuclideanSpace ℂ ι}
    (hh : DifferentiableOn ℂ h W) {C : ℝ}
    (hle : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖h ζ‖ ^ 2 ≤ C)
    (hone : ‖h 1‖ ^ 2 = C)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (C - ‖h t‖ ^ 2) / (1 - t)) (𝓝[<] 1) (𝓝 0)) :
    (∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ‖h ζ‖ ^ 2 = C) ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, h ζ = h 1) := by
  obtain ⟨hc2_W, hlap_W⟩ := contDiffAt_and_laplacian_norm_sq_deficit hW_open hh C
  let u : ℂ → ℝ := fun ζ ↦ C - ‖h ζ‖ ^ 2
  have hu_W : ContDiffOn ℝ 2 u W := fun ζ hζ ↦ (hc2_W ζ hζ).contDiffWithinAt
  have hball_sub_W : Metric.ball (0 : ℂ) 1 ⊆ W := ball_subset_closedBall.trans hW_sub
  have h1_mem_W : (1 : ℂ) ∈ W := hW_sub (by simp)
  have hu_zero_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, u ζ = 0 :=
    eq_zero_of_tendsto_zero_div_one_sub_of_laplacian_nonpos
      (hu_W.mono hball_sub_W)
      ⟨W, hW_open.mem_nhds h1_mem_W, hu_W.of_le one_le_two⟩
      (fun ζ hζ ↦ sub_nonneg.mpr (hle ζ hζ))
      (fun ζ hζ ↦ hlap_W ζ (hball_sub_W hζ))
      (sub_eq_zero.mpr hone.symm)
      hlim
  have hnorm_sq_ball : EqOn (fun ζ ↦ ‖h ζ‖ ^ 2) (const ℂ C) (Metric.ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ (sub_eq_zero.mp (hu_zero_ball ζ hζ)).symm
  have hcont_cl : ContinuousOn h (Metric.closedBall (0 : ℂ) 1) :=
    hh.continuousOn.mono hW_sub
  have hnorm_sq_cl : EqOn (fun ζ ↦ ‖h ζ‖ ^ 2) (const ℂ C) (Metric.closedBall (0 : ℂ) 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact hnorm_sq_ball.of_subset_closure
      ((hcont_cl.norm.pow 2).mono (closure_ball (0 : ℂ) one_ne_zero).le)
      continuousOn_const subset_closure Subset.rfl
  refine ⟨fun ζ hζ ↦ hnorm_sq_cl hζ, ?_⟩
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hmax0 : IsMaxOn (norm ∘ h) (Metric.ball (0 : ℂ) 1) 0 := by
    intro ζ hζ
    change ‖h ζ‖ ≤ ‖h 0‖
    have hsq_eq : ‖h ζ‖ ^ 2 = ‖h 0‖ ^ 2 := (hnorm_sq_ball hζ).trans (hnorm_sq_ball h0_ball).symm
    nlinarith [norm_nonneg (h ζ), norm_nonneg (h 0)]
  have hd_cl : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) 1) :=
    ⟨hh.mono hball_sub_W, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have heq0 : EqOn h (const ℂ (h 0)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.eqOn_closedBall_of_isMaxOn_norm hd_cl hmax0
  have h10 : h 1 = h 0 := heq0 (by simp)
  intro ζ hζ
  exact (heq0 hζ).trans h10.symm

end HopfUnitDisc

end Papers.arxiv_2609_06348

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Cristofaro-Gardiner, "The symplectic
   Hadamard question", arXiv:2607.12940, https://arxiv.org/abs/2607.12940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12940.WeinsteinLiouville
public import TauCeti.Geometry.Symplectic.Manifold.Darboux

import Papers.arxiv_2607_12940.WeinsteinGlobal
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Proposition 2.2.1 (`prop:weinstein`): global symplectomorphism `(M, Ω) ≃ (ℝ²ⁿ, ω_std)`

This module formalizes Proposition 2.2.1 (`prop:weinstein`, L585–605 of `hadamard_arxiv.tex`) from
Dan Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940`, single staged
version): on a simply connected complete almost Kähler manifold `(M, σ, J, g)` of nonpositive
sectional curvature and real dimension `2n`, the exact Levi two-form `Ω = -d(dr² ∘ J)` is globally
symplectomorphic to `(ℝ²ⁿ, ω_std)`.

## Proof outline

The Liouville vector field `Z` of `θ = -(dr² ∘ J)` constructed in `WeinsteinLiouville` satisfies
`ι_Z Ω = θ`, `4 ‖Z‖² ≤ dr²(Z)`, and `‖Z‖ ≤ r / 2`, so `Z` is complete and `r²` has a unique
critical point `p` (its global minimum). To realize the Weinstein-manifold globalization cited at
L603 (`[Cor. 11.21, Cor. 11.27]{CieliebakEliashberg2012}`) under standard Lean axioms:

1. **Zero-dimensional edge case (`n = 0`):** Handled by
   `exists_symplectomorphism_of_finrank_eq_zero` (`WeinsteinLocal`).
2. **Darboux chart & Poincaré primitive (`n ≥ 1`):** Choose a centered standard Euclidean Darboux
   chart `chart` around `p` (`chart p = 0`) pulling `ω₀ = stdSymplecticForm` back to `Ω`, with
   local inverse `ψ = chart.symm`. On a convex Euclidean ball `B_R = {N₂ < R²} ⊆ chart.target`,
   `λ₀ - ψ^* θ` (`λ₀ = ω₀.radialPrimitive`) is smooth, closed (`d(λ₀ - ψ^* θ) = ω₀ - ψ^* Ω = 0`),
   and vanishes at `0`, so `exists_poincare_primitive_with_quad_bound` yields a smooth primitive
   `h` on `B_R` with `h 0 = 0`, `fderiv ℝ h z v = (λ₀ - ψ^* θ)_z(v)`, and `|h z| ≤ C_h N₂(z)`.
3. **Uniform radial coercivity via Cartan–Hadamard:** Writing `F(z) = distSq p (ψ z) = ‖G z‖²` for
   `G = (cartanHadamardDiffeomorph hK p).symm ∘ ψ`, invertibility of `fderiv ℝ G 0` and compact
   norm bounds on `mvfderiv I chart` yield `0 < b ≤ R / 2` and `c₂ > 0` such that on `{N₂ ≤ b²}`
   both `Z₀(z) = (1/2) • z` and the Darboux-chart expression `Z_V` of `Z` satisfy
   `dF_z(Z₀ z) ≥ c₂ N₂(z)` and `dF_z(Z_V z) ≥ c₂ N₂(z)`.
4. **Logarithmic radial cutoff & global modified Liouville field `Z̃`:** Interpolating `h` to `0`
   across `{a² ≤ N₂ ≤ b²}` via `exists_smooth_log_radial_cutoff` with `a = b * exp(-K)` (`K`
   sufficiently large) produces a global smooth function `g : M → ℝ` supported in
   `ψ '' {N₂ ≤ b²}` such that the Liouville field `Z̃` of `θ̃ = θ + dg` agrees with `Z` outside
   `ψ '' {N₂ ≤ b²}` (hence is complete by linear growth), is `ψ`-related to `Z₀` on `B_a`, and
   satisfies `dr²_x(Z̃ x) > 0` for every `x ≠ p`.
5. **Global symplectomorphism:** Applying `exists_symplectomorphism_of_modified_liouville`
   (`WeinsteinGlobal`) completes the proof.

## Main declarations

* `Papers.arxiv_2607_12940.exists_symplectomorphism_distSqLeviTwoForm_std`: Proposition 2.2.1
  (`prop:weinstein`).

## Source correspondence

* Section 2.2.1 (L585–605 of `hadamard_arxiv.tex`), Proposition `prop:weinstein`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Metric Real RiemannianGeometry Set TauCeti
  TauCeti.Manifold Topology
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2607_12940

/-- Given a smooth perturbation function `g : M → ℝ` on a manifold equipped with a nondegenerate
exact two-form `Ω = dθ`, the modified primitive `θ̃ = θ + dg` defines a `C^∞` Liouville vector field
`Z̃` (`L_{Z̃} Ω = Ω`) satisfying `Ω_x(Z̃ x, w) = θ_x(w) + d g_x(w)`. -/
private theorem exists_modified_liouville_of_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {θ : SmoothForm I M ℝ 1} {Ω : SmoothTwoForm I M}
    (hΩ_nondeg : Ω.IsNondegenerate)
    (hdθ : IsManifold I 2 M → mextDerivₗ I 1 θ = Ω)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ∃ Ztilde : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Ztilde x⟩ : TangentBundle I M)) ∧
      IsLiouvilleVectorField Ω.1 Ztilde ∧
      ∀ (x : M) (w : TangentSpace I x),
        Ω.eval₂ x (Ztilde x) w = θ.1 x ![w] + mvfderiv I g x w := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let inst2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let g_form : SmoothForm I M ℝ 0 := SmoothForm.ofFunction ⟨g, hg⟩
  let dg : SmoothForm I M ℝ 1 := mextDerivₗ I 0 g_form
  let θtilde : SmoothForm I M ℝ 1 := θ + dg
  let ZtildeSec : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := hΩ_nondeg.interiorEquiv.symm θtilde
  refine ⟨fun x ↦ ZtildeSec x, ZtildeSec.contMDiff, ?_, ?_⟩
  · have hZ_int : RoughForm.interior (fun x ↦ ZtildeSec x) Ω.1 = θtilde.1 := by
      have h : (Ω.interiorₗ ZtildeSec).1 = θtilde.1 :=
        congrArg Subtype.val (hΩ_nondeg.interiorₗ_interiorEquiv_symm θtilde)
      rwa [SmoothTwoForm.coe_interiorₗ] at h
    have hd_dg : mextDerivₗ I 1 dg = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero dg).mp (SmoothForm.isClosed_mextDerivₗ g_form)
    have hd_θtilde : mextDeriv θtilde.1 = Ω.1 := by
      have h1 : mextDerivₗ I 1 θtilde = Ω := by
        dsimp only [θtilde]
        rw [map_add, hdθ inst2, hd_dg, add_zero]
      rw [← h1, mextDerivₗ_apply]
    rw [← hd_θtilde]
    exact isLiouvilleVectorField_mextDeriv_of_interior_eq
      (θtilde.isSmoothForm.of_le (by simp))
      (ZtildeSec.contMDiff.mdifferentiable (by simp))
      (by rw [hd_θtilde]; exact hZ_int)
  · intro x w
    rw [SmoothBundleForm.eval₂_apply]
    have hZ_int : RoughForm.interior (fun y ↦ ZtildeSec y) Ω.1 = θtilde.1 := by
      have h : (Ω.interiorₗ ZtildeSec).1 = θtilde.1 :=
        congrArg Subtype.val (hΩ_nondeg.interiorₗ_interiorEquiv_symm θtilde)
      rwa [SmoothTwoForm.coe_interiorₗ] at h
    have h := congrArg (fun α : RoughForm I M ℝ 1 ↦ α x ![w]) hZ_int
    rw [RoughForm.interior_apply] at h
    rw [h]
    have hadd : θtilde.1 = θ.1 + dg.1 := SmoothForm.add_toRoughForm θ dg
    rw [hadd, Pi.add_apply, ContinuousAlternatingMap.add_apply]
    congr 1
    dsimp only [dg]
    rw [mextDerivₗ_zero_apply]
    have hgf : (fun y ↦ g_form.1 y 0) = g := SmoothForm.ofFunction_apply_zero ⟨g, hg⟩
    rw [hgf]

/-- If a `C^∞` vector field `Ztilde` on a complete Riemannian manifold agrees outside a compact set
`K` with a vector field `Z` satisfying `‖Z x‖ ≤ A * dist p x`, then `Ztilde` has global linear
growth and is therefore complete. -/
private theorem isCompleteVectorField_of_eq_on_compl_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {Ztilde Z : (x : M) → TangentSpace I x}
    (hZtilde : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Ztilde x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K)
    (heq : ∀ x, x ∉ K → Ztilde x = Z x)
    {p : M} {A : ℝ} (hA : 0 ≤ A) (hZ_le : ∀ x : M, ‖Z x‖ ≤ A * dist p x) :
    IsCompleteVectorField Ztilde := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hnorm_cont : Continuous (fun x : M ↦ ‖Ztilde x‖) :=
    Continuous.norm_bundle hZtilde.continuous
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hnorm_cont.continuousOn
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  refine isCompleteVectorField_of_norm_le_linear (hZtilde.of_le (by simp))
    (p := p) (A := A) (B := B) hA hB_nn fun x ↦ ?_
  by_cases hx : x ∈ K
  · have hle : ‖Ztilde x‖ ≤ B :=
      (Real.norm_of_nonneg (norm_nonneg (Ztilde x)) ▸ hB₀ x hx).trans (le_max_left B₀ 0)
    have hAdist_nn : 0 ≤ A * dist p x := mul_nonneg hA dist_nonneg
    linarith
  · rw [heq x hx]
    linarith [hZ_le x]

/-- Local Darboux-chart analysis for the modified Liouville vector field `Ztilde`: on `B_a`,
`Ztilde` is `chart.symm`-related to the radial field `(2⁻¹ : ℝ) • z` (and vanishes at `p`), while
everywhere away from `p` it satisfies `0 < mvfderiv I (distSq p) x (Ztilde x)`. -/
private theorem radial_and_pos_of_modified_liouville
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {p : M} {n : ℕ}
    {θ : SmoothForm I M ℝ 1} {Ω : SmoothTwoForm I M}
    {Z Ztilde : (x : M) → TangentSpace I x}
    (hZ_apply : ∀ (x : M) (w : TangentSpace I x), Ω.eval₂ x (Z x) w = θ.1 x ![w])
    (hZ_pos : ∀ x : M, x ≠ p → 0 < mvfderiv I (distSq p) x (Z x))
    (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞)
    (hψ0 : chart.symm 0 = p)
    (hchart_symp : ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
      Ω.eval₂ x v w = stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w))
    {R a b c₀ c₁ C_F C_h M_ρ K_exp : ℝ}
    (ha_pos : 0 < a) (hab : a < b) (hb_le : b ≤ R / 2)
    (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁) (hC_F_pos : 0 < C_F)
    (hC_h_nn : 0 ≤ C_h) (hM_ρ_nn : 0 ≤ M_ρ) (hK_exp_pos : 0 < K_exp)
    (hK_ge : 2 * C_F * C_h * M_ρ / min c₀ c₁ + 1 ≤ K_exp)
    (hBR_sub_tgt : {z | euclNormSq z < R ^ 2} ⊆ chart.target)
    (hKb_sub_BR : {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | euclNormSq z ≤ b ^ 2} ⊆
      {z | euclNormSq z < R ^ 2})
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → TangentSpace I p}
    (hF_eq : (fun z ↦ distSq p (chart.symm z)) = fun z ↦ ‖G z‖ ^ 2)
    (hfderiv_F_apply : ∀ z ∈ {w | euclNormSq w < R ^ 2}, ∀ w,
      fderiv ℝ (fun y ↦ distSq p (chart.symm y)) z w =
        mvfderiv I (distSq p) (chart.symm z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I chart.symm z w))
    (hF_Z0 : ∀ z, euclNormSq z ≤ b ^ 2 →
      c₀ * euclNormSq z ≤ fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z ((1 / 2 : ℝ) • z))
    (hF_bound : ∀ z, euclNormSq z ≤ b ^ 2 → ∀ w,
      |fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z w| ≤ C_F * √(euclNormSq z) * √(euclNormSq w))
    (hZ_coercive : ∀ z, euclNormSq z ≤ b ^ 2 →
      c₁ * euclNormSq z ≤ mvfderiv I (distSq p) (chart.symm z) (Z (chart.symm z)))
    {h χ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_smooth : ContDiffOn ℝ ∞ h {z | euclNormSq z < R ^ 2})
    (hfderiv_h : ∀ z ∈ {w | euclNormSq w < R ^ 2}, ∀ v,
      fderiv ℝ h z v =
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).radialPrimitive.1 z ![v] -
          mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I
            chart.symm {w | euclNormSq w < R ^ 2} θ.1 z ![v])
    (hh_quad : ∀ z, euclNormSq z ≤ (R / 2) ^ 2 → |h z| ≤ C_h * euclNormSq z)
    (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z, euclNormSq z ≤ a ^ 2 → χ z = 1)
    (hχ_deriv_K : ∀ z w, z ≠ 0 →
      |fderiv ℝ χ z w| ≤ (M_ρ / K_exp) * √(euclNormSq w) / √(euclNormSq z))
    {g : M → ℝ} (hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g)
    (hg_comp_ψ : ∀ z ∈ {w | euclNormSq w < R ^ 2}, g (chart.symm z) = χ z * h z)
    (hZtilde_eval : ∀ (x : M) (w : TangentSpace I x),
      Ω.eval₂ x (Ztilde x) w = θ.1 x ![w] + mvfderiv I g x w)
    (hZtilde_eq_Z_off : ∀ x, x ∉ chart.symm '' {z | euclNormSq z ≤ b ^ 2} → Ztilde x = Z x) :
    Ztilde p = 0 ∧
    (∀ z, euclNormSq z < a ^ 2 →
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I chart.symm z
        ((2⁻¹ : ℝ) • z) = Ztilde (chart.symm z)) ∧
    (∀ x : M, x ≠ p → 0 < mvfderiv I (distSq p) x (Ztilde x)) := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let ω₀ : SymplecticForm V := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let θ₀ := ω₀.radialPrimitive
  let ψ := chart.symm
  let B_R : Set V := {z | euclNormSq z < R ^ 2}
  let K_b : Set V := {z | euclNormSq z ≤ b ^ 2}
  let M_b : Set M := ψ '' K_b
  let F : V → ℝ := fun z ↦ distSq p (ψ z)
  let ψ_θ : RoughForm 𝓘(ℝ, V) V ℝ 1 := mpullbackWithin 𝓘(ℝ, V) I ψ B_R θ.1
  let c₂ : ℝ := min c₀ c₁
  have hc₂_pos : 0 < c₂ := lt_min hc₀_pos hc₁_pos
  have hBR_open : IsOpen B_R := isOpen_euclBall R
  have hψ_θ_eval : ∀ z ∈ B_R, ∀ u : TangentSpace 𝓘(ℝ, V) z,
      ψ_θ z ![u] = θ.1 (ψ z) ![mfderiv 𝓘(ℝ, V) I ψ z u] := by
    intro z hz u
    dsimp only [ψ_θ]
    rw [mpullbackWithin_apply]
    have hmf : mfderivWithin 𝓘(ℝ, V) I ψ B_R z = mfderiv 𝓘(ℝ, V) I ψ z :=
      mfderivWithin_of_isOpen hBR_open hz
    have hvec : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, V) I ψ B_R z (![u] i)) =
        ![mfderiv 𝓘(ℝ, V) I ψ z u] := by
      funext i
      rw [Subsingleton.elim i 0, hmf]
      rfl
    exact congrArg (θ.1 (ψ z)) hvec
  have hmvf_g_ψ : ∀ z ∈ B_R, ∀ v : V,
      mvfderiv I g (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z v) = fderiv ℝ (fun y ↦ χ y * h y) z v := by
    intro z hz v
    have hev : (g ∘ ψ) =ᶠ[𝓝 z] fun y ↦ χ y * h y := by
      filter_upwards [hBR_open.mem_nhds hz] with y hy
      exact hg_comp_ψ y hy
    have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (g ∘ ψ) z = fderiv ℝ (g ∘ ψ) z := mfderiv_eq_fderiv
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := I) (I'' := 𝓘(ℝ)) z
      (hg_smooth.mdifferentiable (by simp) (ψ z))
      (chart.symm.mdifferentiableAt (by simp) (hBR_sub_tgt hz))
    have happ := congrArg (fun T : V →L[ℝ] ℝ ↦ T v)
      (hev.fderiv_eq.symm.trans (hmf_eq.symm.trans hcomp))
    exact (mvfderiv_apply_eq_mfderiv_apply (f := g) (x := ψ z) _).trans happ.symm
  have hω₀_Ztilde : ∀ z ∈ B_R, ∀ u : TangentSpace 𝓘(ℝ, V) z,
      ω₀ (mvfderiv I chart (ψ z) (Ztilde (ψ z))) u =
        ψ_θ z ![u] + fderiv ℝ (fun y ↦ χ y * h y) z u := by
    intro z hz u
    have hsrc : ψ z ∈ chart.source := chart.map_target (hBR_sub_tgt hz)
    have hv_canc : mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z u) = u := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact chart.mfderiv_apply_mfderiv_symm_apply (by simp) (hBR_sub_tgt hz) u
    calc ω₀ (mvfderiv I chart (ψ z) (Ztilde (ψ z))) u
        = ω₀ (mvfderiv I chart (ψ z) (Ztilde (ψ z)))
            (mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z u)) := by rw [hv_canc]
      _ = Ω.eval₂ (ψ z) (Ztilde (ψ z)) (mfderiv 𝓘(ℝ, V) I ψ z u) :=
            (hchart_symp (ψ z) hsrc _ _).symm
      _ = θ.1 (ψ z) ![mfderiv 𝓘(ℝ, V) I ψ z u] +
            mvfderiv I g (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z u) := hZtilde_eval (ψ z) _
      _ = ψ_θ z ![u] + fderiv ℝ (fun y ↦ χ y * h y) z u := by
            rw [hψ_θ_eval z hz u, hmvf_g_ψ z hz u]
  have hfderiv_χh : ∀ z ∈ B_R, ∀ u : TangentSpace 𝓘(ℝ, V) z,
      fderiv ℝ (fun y ↦ χ y * h y) z u =
        χ z * (θ₀.1 z ![u] - ψ_θ z ![u]) + h z * fderiv ℝ χ z u := by
    intro z hz u
    have hdχ : DifferentiableAt ℝ χ z := hχ_smooth.differentiable (by simp) z
    have hdh : DifferentiableAt ℝ h z :=
      (hh_smooth.differentiableOn (by simp) z hz).differentiableAt (hBR_open.mem_nhds hz)
    have hprod : fderiv ℝ (fun y ↦ χ y * h y) z = χ z • fderiv ℝ h z + h z • fderiv ℝ χ z :=
      (hdχ.hasFDerivAt.mul hdh.hasFDerivAt).fderiv
    have heval : fderiv ℝ (fun y ↦ χ y * h y) z u =
        χ z * fderiv ℝ h z u + h z * fderiv ℝ χ z u := by
      let v : V := u
      change fderiv ℝ (fun y ↦ χ y * h y) z v = χ z * fderiv ℝ h z v + h z * fderiv ℝ χ z v
      rw [hprod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [heval, hfderiv_h z hz u]
  have hBa_sub_Kb : {z : V | euclNormSq z < a ^ 2} ⊆ K_b := fun z hz ↦ by
    change euclNormSq z ≤ b ^ 2
    have hz' : euclNormSq z < a ^ 2 := hz
    have hab2 : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
    linarith
  have hZtilde_radial : ∀ z, euclNormSq z < a ^ 2 →
      mfderiv 𝓘(ℝ, V) I ψ z ((2⁻¹ : ℝ) • z) = Ztilde (ψ z) := by
    intro z hz
    have hz_BR : z ∈ B_R := hKb_sub_BR (hBa_sub_Kb hz)
    have hz_tgt : z ∈ chart.target := hBR_sub_tgt hz_BR
    have hχ1 : χ z = 1 := hχ_one z hz.le
    have hfderiv_χ0 : fderiv ℝ χ z = 0 := by
      have hev : χ =ᶠ[𝓝 z] Function.const V (1 : ℝ) := by
        filter_upwards [(isOpen_euclBall a).mem_nhds hz] with y hy
        exact hχ_one y (hy : euclNormSq y < a ^ 2).le
      exact hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
    have hchart_Ztilde : mvfderiv I chart (ψ z) (Ztilde (ψ z)) = (2⁻¹ : ℝ) • z := by
      refine sub_eq_zero.mp (ω₀.nondegenerate.1 _ fun v ↦ ?_)
      let u : TangentSpace 𝓘(ℝ, V) z := v
      change ω₀.toBilinForm (mvfderiv I chart (ψ z) (Ztilde (ψ z)) - (2⁻¹ : ℝ) • z) v = 0
      rw [LinearMap.map_sub₂ ω₀.toBilinForm]
      have h1 := hω₀_Ztilde z hz_BR u
      have h2 := hfderiv_χh z hz_BR u
      have h3 : θ₀.1 z ![u] = 2⁻¹ * ω₀ z v := ω₀.radialPrimitive_apply z u
      have h4 : ω₀.toBilinForm ((2⁻¹ : ℝ) • z) v = 2⁻¹ * ω₀ z v := by
        rw [LinearMap.map_smul₂ ω₀.toBilinForm, smul_eq_mul]
      change ω₀ (mvfderiv I chart (ψ z) (Ztilde (ψ z))) u -
        ω₀.toBilinForm ((2⁻¹ : ℝ) • z) v = 0
      rw [h1, h2, hχ1, hfderiv_χ0, zero_apply, mul_zero, add_zero, one_mul, h3, h4]
      ring
    calc mfderiv 𝓘(ℝ, V) I ψ z ((2⁻¹ : ℝ) • z)
        = mfderiv 𝓘(ℝ, V) I ψ z (mfderiv I 𝓘(ℝ, V) chart (ψ z) (Ztilde (ψ z))) := by
            rw [← mvfderiv_apply_eq_mfderiv_apply, hchart_Ztilde]
      _ = Ztilde (ψ z) := by
            have hsrc : ψ z ∈ chart.source := chart.map_target hz_tgt
            have hinv := chart.mfderiv_symm_apply_mfderiv_apply (by simp) hsrc (Ztilde (ψ z))
            have hr : chart (ψ z) = z := chart.right_inv hz_tgt
            change mfderiv 𝓘(ℝ, V) I chart.symm z _ = _
            rwa [hr] at hinv
  have hZtilde_p : Ztilde p = 0 := by
    have h0_Ba : euclNormSq (0 : V) < a ^ 2 := by simpa using sq_pos_of_pos ha_pos
    have hrad0 := hZtilde_radial 0 h0_Ba
    have hzero_lhs : mfderiv 𝓘(ℝ, V) I ψ 0 ((2⁻¹ : ℝ) • (0 : V)) = 0 := by
      rw [smul_zero]
      exact ContinuousLinearMap.map_zero (mfderiv 𝓘(ℝ, V) I ψ 0)
    rw [hzero_lhs, hψ0] at hrad0
    exact hrad0.symm
  refine ⟨hZtilde_p, hZtilde_radial, fun x hx_ne ↦ ?_⟩
  by_cases hx_Mb : x ∈ M_b
  · obtain ⟨z, hz_Kb, rfl⟩ := hx_Mb
    have hz_ne : z ≠ 0 := fun h0 ↦ hx_ne (h0 ▸ hψ0)
    have hz_pos : 0 < euclNormSq z := euclNormSq_pos_iff.mpr hz_ne
    have hz_BR : z ∈ B_R := hKb_sub_BR hz_Kb
    have hz_tgt : z ∈ chart.target := hBR_sub_tgt hz_BR
    have hsrc : ψ z ∈ chart.source := chart.map_target hz_tgt
    let utilde : V := mvfderiv I chart (ψ z) (Ztilde (ψ z))
    let uZ : V := mvfderiv I chart (ψ z) (Z (ψ z))
    let u0 : V := (1 / 2 : ℝ) • z
    let w_err : V := utilde - ((1 - χ z) • uZ + χ z • u0)
    have hω₀_uZ : ∀ u : TangentSpace 𝓘(ℝ, V) z, ω₀ uZ u = ψ_θ z ![u] := by
      intro u
      have hv_canc : mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z u) = u := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact chart.mfderiv_apply_mfderiv_symm_apply (by simp) hz_tgt u
      calc ω₀ uZ u
          = ω₀ (mvfderiv I chart (ψ z) (Z (ψ z)))
              (mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z u)) := by rw [hv_canc]
        _ = Ω.eval₂ (ψ z) (Z (ψ z)) (mfderiv 𝓘(ℝ, V) I ψ z u) :=
              (hchart_symp (ψ z) hsrc _ _).symm
        _ = θ.1 (ψ z) ![mfderiv 𝓘(ℝ, V) I ψ z u] := hZ_apply (ψ z) _
        _ = ψ_θ z ![u] := (hψ_θ_eval z hz_BR u).symm
    have hω₀_u0 : ∀ u : TangentSpace 𝓘(ℝ, V) z, ω₀ u0 u = θ₀.1 z ![u] := by
      intro u
      let v : V := u
      have hrad : θ₀.1 z ![u] = 2⁻¹ * ω₀ z v := ω₀.radialPrimitive_apply z u
      rw [hrad]
      change ω₀.toBilinForm ((1 / 2 : ℝ) • z) v = 2⁻¹ * ω₀.toBilinForm z v
      rw [LinearMap.map_smul₂ ω₀.toBilinForm, smul_eq_mul]
      ring
    have hω₀_w_err : ∀ v : V, ω₀ w_err v = h z * fderiv ℝ χ z v := by
      intro v
      let u : TangentSpace 𝓘(ℝ, V) z := v
      have hlin : ω₀ w_err v =
          ω₀ utilde v - ((1 - χ z) * ω₀ uZ v + χ z * ω₀ u0 v) := by
        change ω₀.toBilinForm (utilde - ((1 - χ z) • uZ + χ z • u0)) v = _
        rw [LinearMap.map_sub₂ ω₀.toBilinForm, LinearMap.map_add₂ ω₀.toBilinForm,
          LinearMap.map_smul₂ ω₀.toBilinForm, LinearMap.map_smul₂ ω₀.toBilinForm,
          smul_eq_mul, smul_eq_mul]
      rw [hlin]
      change ω₀ utilde u - ((1 - χ z) * ω₀ uZ u + χ z * ω₀ u0 u) = h z * fderiv ℝ χ z u
      rw [hω₀_Ztilde z hz_BR u, hfderiv_χh z hz_BR u, hω₀_uZ u, hω₀_u0 u]
      ring
    have hw_err_norm : √(euclNormSq w_err) ≤ (C_h * M_ρ / K_exp) * √(euclNormSq z) := by
      have hM_nn : 0 ≤ (C_h * M_ρ / K_exp) * √(euclNormSq z) :=
        mul_nonneg (div_nonneg (mul_nonneg hC_h_nn hM_ρ_nn) hK_exp_pos.le) (Real.sqrt_nonneg _)
      refine sqrt_euclNormSq_le_of_stdSymplecticForm_eq hM_nn fun v ↦ ?_
      rw [hω₀_w_err v, abs_mul]
      have hh_le : |h z| ≤ C_h * euclNormSq z :=
        hh_quad z (hz_Kb.trans (sq_le_sq' (by linarith) hb_le))
      have hχ_le := hχ_deriv_K z v hz_ne
      have hpos_sqrt : 0 < √(euclNormSq z) := Real.sqrt_pos.mpr hz_pos
      have hChz_nn : 0 ≤ C_h * euclNormSq z := mul_nonneg hC_h_nn hz_pos.le
      calc |h z| * |fderiv ℝ χ z v|
          ≤ (C_h * euclNormSq z) * ((M_ρ / K_exp) * √(euclNormSq v) / √(euclNormSq z)) :=
            mul_le_mul hh_le hχ_le (abs_nonneg _) hChz_nn
        _ = (C_h * M_ρ / K_exp) * √(euclNormSq z) * √(euclNormSq v) := by
            set s := √(euclNormSq z)
            have hs_sq : euclNormSq z = s * s := (Real.mul_self_sqrt hz_pos.le).symm
            have hs_ne : s ≠ 0 := hpos_sqrt.ne'
            have hK_ne' : K_exp ≠ 0 := hK_exp_pos.ne'
            rw [hs_sq]
            field_simp
    have hψ_utilde : mfderiv 𝓘(ℝ, V) I ψ z utilde = Ztilde (ψ z) := by
      dsimp only [utilde]
      rw [mvfderiv_apply_eq_mfderiv_apply]
      have hinv := chart.mfderiv_symm_apply_mfderiv_apply (by simp) hsrc (Ztilde (ψ z))
      have hr : chart (ψ z) = z := chart.right_inv hz_tgt
      change mfderiv 𝓘(ℝ, V) I chart.symm z _ = _
      rwa [hr] at hinv
    have hψ_uZ : mfderiv 𝓘(ℝ, V) I ψ z uZ = Z (ψ z) := by
      dsimp only [uZ]
      rw [mvfderiv_apply_eq_mfderiv_apply]
      have hinv := chart.mfderiv_symm_apply_mfderiv_apply (by simp) hsrc (Z (ψ z))
      have hr : chart (ψ z) = z := chart.right_inv hz_tgt
      change mfderiv 𝓘(ℝ, V) I chart.symm z _ = _
      rwa [hr] at hinv
    have hmvf_eq_F : mvfderiv I (distSq p) (ψ z) (Ztilde (ψ z)) = fderiv ℝ F z utilde := by
      rw [hfderiv_F_apply z hz_BR utilde, hψ_utilde]
    have hF_uZ : c₂ * euclNormSq z ≤ fderiv ℝ F z uZ := by
      rw [hfderiv_F_apply z hz_BR uZ, hψ_uZ]
      calc c₂ * euclNormSq z ≤ c₁ * euclNormSq z :=
            mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) hz_pos.le
        _ ≤ mvfderiv I (distSq p) (ψ z) (Z (ψ z)) := hZ_coercive z hz_Kb
    have hF_u0 : c₂ * euclNormSq z ≤ fderiv ℝ F z u0 := by
      dsimp only [F]
      rw [hF_eq]
      calc c₂ * euclNormSq z ≤ c₀ * euclNormSq z :=
            mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) hz_pos.le
        _ ≤ fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z u0 := hF_Z0 z hz_Kb
    have hF_err : |fderiv ℝ F z w_err| ≤ (c₂ / 2) * euclNormSq z := by
      have hbd1 : |fderiv ℝ F z w_err| ≤ C_F * √(euclNormSq z) * √(euclNormSq w_err) := by
        dsimp only [F]
        rw [hF_eq]
        exact hF_bound z hz_Kb w_err
      have hbd2 : C_F * √(euclNormSq z) * √(euclNormSq w_err) ≤
          (C_F * C_h * M_ρ / K_exp) * euclNormSq z := by
        calc C_F * √(euclNormSq z) * √(euclNormSq w_err)
            ≤ C_F * √(euclNormSq z) * ((C_h * M_ρ / K_exp) * √(euclNormSq z)) :=
              mul_le_mul_of_nonneg_left hw_err_norm
                (mul_nonneg hC_F_pos.le (Real.sqrt_nonneg _))
          _ = (C_F * C_h * M_ρ / K_exp) * (√(euclNormSq z) * √(euclNormSq z)) := by ring
          _ = (C_F * C_h * M_ρ / K_exp) * euclNormSq z := by
              rw [Real.mul_self_sqrt hz_pos.le]
      have hcoef : C_F * C_h * M_ρ / K_exp ≤ c₂ / 2 := by
        rw [div_le_div_iff₀ hK_exp_pos (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hK_ge hc₂_pos.le
        rw [add_mul, div_mul_cancel₀ _ hc₂_pos.ne', one_mul] at hmul
        linarith
      exact (hbd1.trans hbd2).trans (mul_le_mul_of_nonneg_right hcoef hz_pos.le)
    have hdecomp : utilde = (1 - χ z) • uZ + χ z • u0 + w_err := by
      dsimp only [w_err]; abel
    rw [hmvf_eq_F, hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hχ0 : 0 ≤ χ z := (hχ_bounds z).1
    have hχ1 : 0 ≤ 1 - χ z := sub_nonneg.mpr (hχ_bounds z).2
    have hconv_sum : c₂ * euclNormSq z ≤
        (1 - χ z) * fderiv ℝ F z uZ + χ z * fderiv ℝ F z u0 := by
      have h1 := mul_le_mul_of_nonneg_left hF_uZ hχ1
      have h2 := mul_le_mul_of_nonneg_left hF_u0 hχ0
      linarith
    have herr_neg := neg_abs_le (fderiv ℝ F z w_err)
    have hhalf : (c₂ / 2) * euclNormSq z ≤
        (1 - χ z) * fderiv ℝ F z uZ + χ z * fderiv ℝ F z u0 + fderiv ℝ F z w_err := by
      linarith
    have hpos_half : 0 < (c₂ / 2) * euclNormSq z := mul_pos (half_pos hc₂_pos) hz_pos
    exact hpos_half.trans_le hhalf
  · rw [hZtilde_eq_Z_off x hx_Mb]
    exact hZ_pos x hx_ne

/-- **Symplectomorphism of the Weinstein manifold `(M, Ω)` with `(ℝ²ⁿ, ω_std)`.** Let
`(M, σ, J, g)` be a simply connected complete almost Kähler manifold of nonpositive sectional
curvature and real dimension `2n`, and fix a basepoint `p ∈ M`. Then `(M, Ω)` is globally
symplectomorphic to `(ℝ²ⁿ, ω_std)`, where `Ω = -d(dr² ∘ J)` is the exact Levi two-form of the
squared distance function from `p`. -/
theorem exists_symplectomorphism_distSqLeviTwoForm_std
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    ∃ Φ : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      SmoothForm.mpullback Φ Φ.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
        distSqLeviTwoForm J hK p := by
  rcases eq_or_ne n 0 with rfl | hn_ne
  · exact exists_symplectomorphism_of_finrank_eq_zero (distSqLeviTwoForm J hK p) p
      (by simpa using hn)
  · let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
    let ω₀ : SymplecticForm V := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
    let θ := distSqPrimitive J hK p
    let Ω := distSqLeviTwoForm J hK p
    let Z := liouvilleVectorField hσ hcompat hK p
    have hΩ_symp : Ω.IsSymplectic := isSymplectic_distSqLeviTwoForm hσ hcompat hK p
    have hΩ_nondeg : Ω.IsNondegenerate := isNondegenerate_distSqLeviTwoForm hσ hcompat hK p
    -- Step 1: Standard Euclidean Darboux chart centered at `p` and radius `R > 0`.
    obtain ⟨chart, hp_src, hchart_p, hchart_symp⟩ :=
      hΩ_symp.exists_standardDarbouxChart_of_finrank_eq hn p
    let ψ := chart.symm
    have h0_tgt : (0 : V) ∈ chart.target := by
      rw [← hchart_p]
      exact chart.map_source hp_src
    have hψ0 : ψ 0 = p := by
      rw [← hchart_p]
      exact chart.left_inv hp_src
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp chart.open_target 0 h0_tgt
    let R : ℝ := r₀ / 2
    have hR_pos : 0 < R := half_pos hr₀_pos
    let B_R : Set V := {z | euclNormSq z < R ^ 2}
    have hBR_open : IsOpen B_R := isOpen_euclBall R
    have hKR_sub_tgt : {z : V | euclNormSq z ≤ R ^ 2} ⊆ chart.target := by
      intro z hz
      refine hr₀_ball ?_
      rw [mem_ball_zero_iff]
      calc ‖z‖ ≤ √(euclNormSq z) := norm_le_sqrt_euclNormSq z
        _ ≤ √(R ^ 2) := Real.sqrt_le_sqrt hz
        _ = R := Real.sqrt_sq hR_pos.le
        _ < r₀ := half_lt_self hr₀_pos
    have hBR_sub_tgt : B_R ⊆ chart.target :=
      fun _ hz ↦ hKR_sub_tgt (Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hz)))
    have hψ_smooth_BR : ContMDiffOn 𝓘(ℝ, V) I ∞ ψ B_R :=
      chart.contMDiffOn_invFun.mono hBR_sub_tgt
    -- Step 2: Closedness of `η = θ₀ - ψ^* θ` on `B_R` and Poincaré primitive `h`.
    let θ₀ := ω₀.radialPrimitive
    let ψ_θ : RoughForm 𝓘(ℝ, V) V ℝ 1 := mpullbackWithin 𝓘(ℝ, V) I ψ B_R θ.1
    let η : RoughForm 𝓘(ℝ, V) V ℝ 1 := fun z ↦ θ₀.1 z - ψ_θ z
    have hψ_θ_smooth : ContDiffOn ℝ (E := V) (F := V [⋀^Fin 1]→L[ℝ] ℝ) ∞ ψ_θ B_R := by
      have hsec := θ.contMDiff.contMDiffOn.mpullbackWithin_form hψ_smooth_BR (m := ∞) (by simp)
        (mapsTo_univ _ _) hBR_open.uniqueMDiffOn
      exact fun z hz ↦ RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (hsec z hz)
    have hθ₀_smooth : ContDiff ℝ (E := V) (F := V [⋀^Fin 1]→L[ℝ] ℝ) ∞ θ₀.1 :=
      isSmoothForm_modelSpace_iff.mp θ₀.isSmoothForm
    have hη_smooth : ContDiffOn ℝ (E := V) (F := V [⋀^Fin 1]→L[ℝ] ℝ) ∞ η B_R :=
      hθ₀_smooth.contDiffOn.sub hψ_θ_smooth
    have hψ_symp : ∀ z ∈ chart.target, ∀ v w : V,
        Ω.eval₂ (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z v) (mfderiv 𝓘(ℝ, V) I ψ z w) = ω₀ v w := by
      intro z hz v w
      have hsrc : ψ z ∈ chart.source := chart.map_target hz
      rw [hchart_symp (ψ z) hsrc]
      have h1 : mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z v) = v := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact chart.mfderiv_apply_mfderiv_symm_apply (by simp) hz v
      have h2 : mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z w) = w := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact chart.mfderiv_apply_mfderiv_symm_apply (by simp) hz w
      rw [h1, h2]
    have hη_closed : ∀ z ∈ B_R, extDeriv η z = 0 := by
      intro z hz
      let θ₀_fn : V → V [⋀^Fin 1]→L[ℝ] ℝ := θ₀.1
      let ψθ_fn : V → V [⋀^Fin 1]→L[ℝ] ℝ := ψ_θ
      have hθ₀_diff : DifferentiableAt ℝ θ₀_fn z := hθ₀_smooth.differentiable (by simp) z
      have hψθ_diff : DifferentiableAt ℝ ψθ_fn z :=
        (hψ_θ_smooth.differentiableOn (by simp) z hz).differentiableAt (hBR_open.mem_nhds hz)
      have hsub : (η : V → V [⋀^Fin 1]→L[ℝ] ℝ) = θ₀_fn + (-1 : ℝ) • ψθ_fn := by
        funext y
        rw [Pi.add_apply, Pi.smul_apply, neg_one_smul]
        exact sub_eq_add_neg (θ₀.1 y) (ψ_θ y)
      change extDeriv (η : V → V [⋀^Fin 1]→L[ℝ] ℝ) z = 0
      rw [hsub, ← extDerivWithin_univ, extDerivWithin_add uniqueDiffWithinAt_univ
        hθ₀_diff.differentiableWithinAt (hψθ_diff.const_smul (-1 : ℝ)).differentiableWithinAt,
        extDerivWithin_smul (-1 : ℝ) ψθ_fn uniqueDiffWithinAt_univ, extDerivWithin_univ,
        extDerivWithin_univ]
      have hd_θ₀ : extDeriv θ₀_fn z = ω₀.constSmooth.1 z := by
        change extDeriv θ₀.1 z = ω₀.constSmooth.1 z
        rw [← mextDeriv_eq_extDeriv, ω₀.mextDeriv_radialPrimitive]
      have hd_ψθ : extDeriv ψθ_fn z = mpullbackWithin 𝓘(ℝ, V) I ψ B_R (mextDeriv θ.1) z := by
        rw [← hψθ_diff.extDerivWithin (hBR_open.uniqueDiffOn z hz)]
        refine extDerivWithin_mpullbackWithin (hψ_smooth_BR.of_le (by simp) z hz)
          hBR_open.uniqueDiffOn ?_ hz (θ.contMDiff.mdifferentiable (by simp) (ψ z))
        rw [hBR_open.interior_eq]
        exact subset_closure hz
      have hdθ : mextDeriv θ.1 = Ω.1 := by
        rw [show Ω = mextDerivₗ I 1 θ from distSqLeviTwoForm_def J hK p, mextDerivₗ_apply]
      rw [hd_θ₀, hd_ψθ, hdθ]
      ext v
      have hv_eq : v = ![v 0, v 1] := by
        funext i; fin_cases i <;> rfl
      rw [hv_eq]
      let u₀ : TangentSpace 𝓘(ℝ, V) z := v 0
      let u₁ : TangentSpace 𝓘(ℝ, V) z := v 1
      change ω₀.constSmooth.1 z ![u₀, u₁] +
        (-1 : ℝ) * mpullbackWithin 𝓘(ℝ, V) I ψ B_R Ω.1 z ![u₀, u₁] = 0
      have hval1 : ω₀.constSmooth.1 z ![u₀, u₁] = ω₀ (v 0) (v 1) := by
        rw [← SmoothBundleForm.eval₂_apply]
        exact ω₀.constSmooth_apply z u₀ u₁
      have hval2 : mpullbackWithin 𝓘(ℝ, V) I ψ B_R Ω.1 z ![u₀, u₁] = ω₀ (v 0) (v 1) := by
        rw [mpullbackWithin_apply]
        have hmf : mfderivWithin 𝓘(ℝ, V) I ψ B_R z = mfderiv 𝓘(ℝ, V) I ψ z :=
          mfderivWithin_of_isOpen hBR_open hz
        have hvec : (fun i ↦ mfderivWithin 𝓘(ℝ, V) I ψ B_R z (![u₀, u₁] i)) =
            ![mfderiv 𝓘(ℝ, V) I ψ z (v 0), mfderiv 𝓘(ℝ, V) I ψ z (v 1)] := by
          funext i; fin_cases i <;> simp [hmf, u₀, u₁]
        exact (congrArg (Ω.1 (ψ z)) hvec).trans
          ((SmoothBundleForm.eval₂_apply Ω (ψ z) _ _).symm.trans (hψ_symp z (hBR_sub_tgt hz) _ _))
      linarith
    have hη_zero : η 0 = 0 := by
      ext v
      have hv_eq : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [hv_eq]
      change θ₀.1 0 ![v 0] - ψ_θ 0 ![v 0] = 0
      rw [ω₀.radialPrimitive_apply]
      let v₀ : V := v 0
      have hrad0 : 2⁻¹ * ω₀ 0 v₀ = 0 := by
        change 2⁻¹ * ω₀.toBilinForm 0 v₀ = 0
        rw [LinearMap.map_zero₂, mul_zero]
      rw [show 2⁻¹ * ω₀ 0 (v 0) = 2⁻¹ * ω₀ 0 v₀ from rfl, hrad0, zero_sub, neg_eq_zero]
      dsimp only [ψ_θ]
      rw [mpullbackWithin_apply]
      have hvec : (fun i ↦ mfderivWithin 𝓘(ℝ, V) I ψ B_R 0 (![v 0] i)) =
          ![mfderivWithin 𝓘(ℝ, V) I ψ B_R 0 (v 0)] := by
        funext i; fin_cases i; rfl
      rw [hvec, hψ0, distSqPrimitive_apply]
      have hcrit : mvfderiv I (distSq p) p = 0 := (mvfderiv_distSq_eq_zero_iff hK p p).mpr rfl
      rw [hcrit, zero_apply, neg_zero]
    obtain ⟨h, C_h, hC_h_nn, hh_smooth, hh0, hfderiv_h, hh_quad⟩ :=
      exists_poincare_primitive_with_quad_bound hR_pos η hη_smooth hη_closed hη_zero
    -- Step 3: Radial coercivity via Cartan–Hadamard diffeomorphism `G = exp_p⁻¹ ∘ ψ`.
    let ch := cartanHadamardDiffeomorph hK p
    let G : V → TangentSpace I p := fun z ↦ ch.symm (ψ z)
    have hG_smooth : ContDiffOn ℝ ∞ G B_R := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact ch.symm.contMDiff.comp_contMDiffOn hψ_smooth_BR
    have hG0 : G 0 = 0 := by
      change (cartanHadamardDiffeomorph hK p).symm (ψ 0) = 0
      rw [hψ0]
      exact cartanHadamardDiffeomorph_symm_self hK p
    have hloc_ψ0 : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ ψ 0 :=
      isLocalDiffeomorphAt_of_eqOn (Φ := chart.symm) h0_tgt (fun _ _ ↦ rfl)
    let e_ψ0 : TangentSpace 𝓘(ℝ, V) (0 : V) ≃L[ℝ] TangentSpace I (ψ 0) :=
      hloc_ψ0.mfderivToContinuousLinearEquiv (by simp)
    let e_ch : TangentSpace I (ψ 0) ≃L[ℝ] TangentSpace 𝓘(ℝ, TangentSpace I p) (ch.symm (ψ 0)) :=
      ch.symm.mfderivToContinuousLinearEquiv (n := ∞) (by simp) (ψ 0)
    let L : V ≃L[ℝ] TangentSpace I p := e_ψ0.trans e_ch
    have hL : fderiv ℝ G 0 = L.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, TangentSpace I p) G (0 : V) = fderiv ℝ G 0 :=
        mfderiv_eq_fderiv
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := I) (I'' := 𝓘(ℝ, TangentSpace I p)) (0 : V)
        (ch.symm.contMDiff.mdifferentiable (by simp) (ψ 0))
        (chart.symm.mdifferentiableAt (by simp) h0_tgt)
      have he_ψ0 : e_ψ0.toContinuousLinearMap = mfderiv 𝓘(ℝ, V) I ψ 0 :=
        hloc_ψ0.mfderivToContinuousLinearEquiv_coe (by simp)
      have he_ch : e_ch.toContinuousLinearMap = mfderiv I 𝓘(ℝ, TangentSpace I p) ch.symm (ψ 0) :=
        ch.symm.mfderivToContinuousLinearEquiv_coe (n := ∞) (by simp)
      have hLHS : fderiv ℝ G 0 u =
          mfderiv I 𝓘(ℝ, TangentSpace I p) ch.symm (ψ 0) (mfderiv 𝓘(ℝ, V) I ψ 0 u) :=
        congrArg (fun T : V →L[ℝ] TangentSpace I p ↦ T u) (hmf_eq.symm.trans hcomp)
      have hRHS : L.toContinuousLinearMap u =
          mfderiv I 𝓘(ℝ, TangentSpace I p) ch.symm (ψ 0) (mfderiv 𝓘(ℝ, V) I ψ 0 u) := by
        change e_ch.toContinuousLinearMap (e_ψ0.toContinuousLinearMap u) = _
        rw [he_ch, he_ψ0]
      exact hLHS.trans hRHS.symm
    obtain ⟨b, c₀, C_F, hb_pos, hb_le, hc₀_pos, hC_F_pos, hG_low, hF_Z0, hF_bound⟩ :=
      exists_radial_coercivity_for_norm_sq_comp hR_pos hG_smooth hG0 L hL
    have hb_lt_R : b < R := by linarith
    have hKb_sub_BR : {z : V | euclNormSq z ≤ b ^ 2} ⊆ B_R := fun z hz ↦ by
      change euclNormSq z < R ^ 2
      have hz' : euclNormSq z ≤ b ^ 2 := hz
      have hb2 : b ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hb_lt_R
      linarith
    let F : V → ℝ := fun z ↦ distSq p (ψ z)
    have hF_eq : F = fun z ↦ ‖G z‖ ^ 2 := by
      funext z
      dsimp only [F, G, ch]
      rw [distSq_apply, dist_eq_norm_cartanHadamardDiffeomorph_symm hK p (ψ z)]
    have hfderiv_F_apply : ∀ z ∈ B_R, ∀ w : V,
        fderiv ℝ F z w = mvfderiv I (distSq p) (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z w) := by
      intro z hz w
      have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ) F z = fderiv ℝ F z := mfderiv_eq_fderiv
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := I) (I'' := 𝓘(ℝ)) z
        ((contMDiff_distSq hK p).mdifferentiable (by simp) (ψ z))
        (chart.symm.mdifferentiableAt (by simp) (hBR_sub_tgt hz))
      have happ := congrArg (fun T : V →L[ℝ] ℝ ↦ T w) (hmf_eq.symm.trans hcomp)
      exact happ.trans (mvfderiv_apply_eq_mfderiv_apply (f := distSq p) (x := ψ z) _).symm
    -- Step 4: Lower bound on `d(r²)(Z)` on `ψ '' {N₂ ≤ b²}` via operator norm of `d chart`.
    let K_b : Set V := {z | euclNormSq z ≤ b ^ 2}
    let M_b : Set M := ψ '' K_b
    have hMb_compact : IsCompact M_b :=
      (isCompact_euclClosedBall b).image_of_continuousOn
        (chart.contMDiffOn_invFun.continuousOn.mono (hKb_sub_BR.trans hBR_sub_tgt))
    have hMb_sub_src : M_b ⊆ chart.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact chart.map_target (hBR_sub_tgt (hKb_sub_BR hz))
    -- Compactness of `{v ∈ TM | v.proj ∈ M_b ∧ ‖v.2‖ ≤ 1}` bounds `√(euclNormSq (d chart v))`.
    let S_unit : Set (TangentBundle I M) := {q | q.proj ∈ M_b ∧ ‖q.2‖ ≤ 1}
    have hS_compact : IsCompact S_unit := hMb_compact.norm_le_bundle 1
    let chart_tm : TangentBundle I M → ℝ :=
      fun q ↦ √(euclNormSq (mfderiv I 𝓘(ℝ, V) chart q.proj q.2))
    have hchart_tm_cont : ContinuousOn chart_tm S_unit := by
      have hsub_tm : S_unit ⊆ TotalSpace.proj ⁻¹' chart.source := fun q hq ↦ hMb_sub_src hq.1
      have htm_cont : ContinuousOn (tangentMap I 𝓘(ℝ, V) chart)
          (TotalSpace.proj ⁻¹' chart.source) :=
        (chart.contMDiffOn_toFun.continuousOn_tangentMapWithin (by simp)
          chart.open_source.uniqueMDiffOn).congr fun q hq ↦
            (tangentMapWithin_eq_tangentMap (chart.open_source.uniqueMDiffOn q.1 hq)
              (chart.mdifferentiableAt (by simp) hq)).symm
      have hsnd_cont : Continuous (fun p : TangentBundle 𝓘(ℝ, V) V ↦ √(euclNormSq p.2)) :=
        Real.continuous_sqrt.comp (continuous_euclNormSq.comp
          (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous))
      exact hsnd_cont.comp_continuousOn (htm_cont.mono hsub_tm)
    obtain ⟨M_ch₀, hM_ch₀⟩ := hS_compact.exists_bound_of_continuousOn hchart_tm_cont
    let M_ch : ℝ := max M_ch₀ 1
    have hM_ch_pos : 0 < M_ch := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_ch4_pos : 0 < M_ch ^ 4 := pow_pos hM_ch_pos 4
    have hchart_norm_le : ∀ x ∈ M_b, ∀ v : TangentSpace I x,
        √(euclNormSq (mvfderiv I chart x v)) ≤ M_ch * ‖v‖ := by
      intro x hx v
      by_cases hv0 : v = 0
      · subst hv0
        rw [map_zero, euclNormSq_zero, Real.sqrt_zero, norm_zero, mul_zero]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : TangentSpace I x := ‖v‖⁻¹ • v
        have hu_mem : (⟨x, u⟩ : TangentBundle I M) ∈ S_unit := by
          refine ⟨hx, ?_⟩
          simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
        have hbd0 : chart_tm ⟨x, u⟩ ≤ M_ch :=
          (Real.norm_of_nonneg (Real.sqrt_nonneg _) ▸ hM_ch₀ ⟨x, u⟩ hu_mem).trans
            (le_max_left M_ch₀ 1)
        have hval_u : chart_tm ⟨x, u⟩ = ‖v‖⁻¹ * √(euclNormSq (mvfderiv I chart x v)) := by
          change √(euclNormSq (mfderiv I 𝓘(ℝ, V) chart x u)) = _
          rw [← mvfderiv_apply_eq_mfderiv_apply]
          dsimp only [u]
          rw [map_smul, euclNormSq_smul, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (inv_nonneg.mpr hv_pos.le)]
        rw [hval_u] at hbd0
        have hbd1 := (inv_mul_le_iff₀ hv_pos).mp hbd0
        rwa [mul_comm] at hbd1
    -- Deduce `c₁ * euclNormSq z ≤ mvfderiv I (distSq p) (ψ z) (Z (ψ z))` on `K_b`!
    let c₁ : ℝ := 16 * c₀ / M_ch ^ 4
    have hc₁_pos : 0 < c₁ := div_pos (mul_pos (by norm_num) hc₀_pos) hM_ch4_pos
    have hZ_coercive : ∀ z ∈ K_b,
        c₁ * euclNormSq z ≤ mvfderiv I (distSq p) (ψ z) (Z (ψ z)) := by
      intro z hz
      have hx_Mb : ψ z ∈ M_b := ⟨z, hz, rfl⟩
      have hx_src : ψ z ∈ chart.source := hMb_sub_src hx_Mb
      -- Pairing `4 * dist p (ψ z) ^ 2 = d(r²)(∇r²) = Ω(Z, J(∇r²))`.
      set x := ψ z
      set grad := mgradient I (distSq p) x
      have hgrad_norm : ‖grad‖ = 2 * dist p x := norm_mgradient_distSq hK p x
      have hpair : 4 * dist p x ^ 2 = Ω.eval₂ x (Z x) (J x grad) := by
        rw [distSqLeviTwoForm_liouvilleVectorField_J hσ hcompat hK p x grad, ← inner_mgradient,
          real_inner_self_eq_norm_sq, hgrad_norm]
        ring
      have hΩ_le : Ω.eval₂ x (Z x) (J x grad) ≤
          2 * M_ch ^ 2 * dist p x * ‖Z x‖ := by
        rw [hchart_symp x hx_src]
        let u₁ : V := mvfderiv I chart x (Z x)
        let u₂ : V := mvfderiv I chart x (J x grad)
        have hstd_le : |ω₀ u₁ u₂| ≤ √(euclNormSq u₁) * √(euclNormSq u₂) :=
          abs_stdSymplecticForm_le_sqrt_euclNormSq u₁ u₂
        have hu₁_le : √(euclNormSq u₁) ≤ M_ch * ‖Z x‖ := hchart_norm_le x hx_Mb (Z x)
        have hu₂_le : √(euclNormSq u₂) ≤ M_ch * (2 * dist p x) := by
          calc √(euclNormSq u₂) ≤ M_ch * ‖J x grad‖ := hchart_norm_le x hx_Mb (J x grad)
            _ = M_ch * ‖grad‖ := by rw [norm_J hcompat x grad]
            _ = M_ch * (2 * dist p x) := by rw [hgrad_norm]
        have hM_mul_nn : 0 ≤ M_ch * ‖Z x‖ := mul_nonneg hM_ch_pos.le (norm_nonneg _)
        calc ω₀ u₁ u₂ ≤ |ω₀ u₁ u₂| := le_abs_self _
          _ ≤ √(euclNormSq u₁) * √(euclNormSq u₂) := hstd_le
          _ ≤ (M_ch * ‖Z x‖) * (M_ch * (2 * dist p x)) :=
            mul_le_mul hu₁_le hu₂_le (Real.sqrt_nonneg _) hM_mul_nn
          _ = 2 * M_ch ^ 2 * dist p x * ‖Z x‖ := by ring
      have hdist_sq_low : c₀ * euclNormSq z ≤ dist p x ^ 2 := by
        have h1 := hG_low z hz
        dsimp only [G, ch, x] at h1 ⊢
        rwa [dist_eq_norm_cartanHadamardDiffeomorph_symm hK p (ψ z)]
      have hZ_norm_sq : (4 * c₀ / M_ch ^ 4) * euclNormSq z ≤ ‖Z x‖ ^ 2 := by
        by_cases hdist0 : dist p x = 0
        · have hz0 : euclNormSq z = 0 := by
            have hle0 : c₀ * euclNormSq z ≤ 0 := by simpa [hdist0] using hdist_sq_low
            nlinarith [euclNormSq_nonneg z]
          simp [hz0]
        · have hdist_pos : 0 < dist p x := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
          have h2dist_pos : 0 < 2 * dist p x := mul_pos (by norm_num) hdist_pos
          have hcomb : 2 * dist p x * (2 * dist p x) ≤
              2 * dist p x * (M_ch ^ 2 * ‖Z x‖) := by linarith
          have h2r : 2 * dist p x ≤ M_ch ^ 2 * ‖Z x‖ :=
            le_of_mul_le_mul_left hcomb h2dist_pos
          have hsq : 4 * dist p x ^ 2 ≤ M_ch ^ 4 * ‖Z x‖ ^ 2 := by
            have hsq' : (2 * dist p x) ^ 2 ≤ (M_ch ^ 2 * ‖Z x‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (Z x), sq_nonneg M_ch]) h2r
            linarith
          calc (4 * c₀ / M_ch ^ 4) * euclNormSq z
              ≤ (4 * dist p x ^ 2) / M_ch ^ 4 := by
                rw [div_mul_eq_mul_div]
                refine div_le_div_of_nonneg_right ?_ hM_ch4_pos.le
                linarith
            _ ≤ (M_ch ^ 4 * ‖Z x‖ ^ 2) / M_ch ^ 4 :=
                div_le_div_of_nonneg_right hsq hM_ch4_pos.le
            _ = ‖Z x‖ ^ 2 := mul_div_cancel_left₀ _ hM_ch4_pos.ne'
      have hc₁_eq : c₁ * euclNormSq z = 4 * ((4 * c₀ / M_ch ^ 4) * euclNormSq z) := by
        change (16 * c₀ / M_ch ^ 4) * euclNormSq z = 4 * ((4 * c₀ / M_ch ^ 4) * euclNormSq z)
        ring
      have h4Z_le : 4 * ((4 * c₀ / M_ch ^ 4) * euclNormSq z) ≤ 4 * ‖Z x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hZ_norm_sq (by norm_num)
      exact (hc₁_eq.trans_le h4Z_le).trans
        (four_mul_norm_sq_liouvilleVectorField_le hσ hcompat hK p x)
    -- Combine lower bounds: `c₂ := min c₀ c₁ > 0`.
    let c₂ : ℝ := min c₀ c₁
    have hc₂_pos : 0 < c₂ := lt_min hc₀_pos hc₁_pos
    -- Step 5: Choose `a = b * exp(-K)` and build smooth logarithmic cutoff `χ` and global `g`.
    obtain ⟨M_ρ, hM_ρ_nn, hderiv_ρ⟩ := exists_deriv_bound_one_sub_smoothTransition
    let K_exp : ℝ := max 1 (2 * C_F * C_h * M_ρ / c₂ + 1)
    have hK_exp_pos : 0 < K_exp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let a : ℝ := b * Real.exp (-K_exp)
    have ha_pos : 0 < a := mul_pos hb_pos (Real.exp_pos _)
    have hab : a < b := by
      have hexp_lt : Real.exp (-K_exp) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      calc a = b * Real.exp (-K_exp) := rfl
        _ < b * 1 := mul_lt_mul_of_pos_left hexp_lt hb_pos
        _ = b := mul_one b
    have hlog_ba : Real.log (b / a) = K_exp := by
      have hdiv : b / a = Real.exp K_exp := by
        change b / (b * Real.exp (-K_exp)) = Real.exp K_exp
        rw [div_mul_eq_div_div, div_self hb_pos.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hdiv, Real.log_exp]
    obtain ⟨χ, hχ_smooth, hχ_bounds, hχ_one, hχ_zero, hχ_supp, hχ_deriv⟩ :=
      exists_smooth_log_radial_cutoff (n := n) ha_pos hab hM_ρ_nn hderiv_ρ
    have hχ_deriv_K : ∀ z w, z ≠ 0 →
        |fderiv ℝ χ z w| ≤ (M_ρ / K_exp) * √(euclNormSq w) / √(euclNormSq z) := by
      intro z w hz
      simpa only [hlog_ba] using hχ_deriv z w hz
    -- Define `g_V : V → ℝ` equal to `χ z * h z` on `B_R` and `0` outside, smooth everywhere on `V`.
    let g_V : V → ℝ := B_R.indicator (fun z ↦ χ z * h z)
    have hg_V_eq_on_BR : ∀ z ∈ B_R, g_V z = χ z * h z :=
      fun _ hz ↦ Set.indicator_of_mem hz _
    have hg_V_zero_off : ∀ z, b ^ 2 ≤ euclNormSq z → g_V z = 0 := by
      intro z hz
      dsimp only [g_V]
      by_cases hzB : z ∈ B_R
      · rw [Set.indicator_of_mem hzB, hχ_zero z hz, zero_mul]
      · exact Set.indicator_of_notMem hzB _
    have hg_V_smooth : ContDiff ℝ ∞ g_V := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hz₀ : z₀ ∈ B_R
      · refine (hχ_smooth.contDiffAt.mul
          (hh_smooth.contDiffAt (hBR_open.mem_nhds hz₀))).congr_of_eventuallyEq ?_
        filter_upwards [hBR_open.mem_nhds hz₀] with z hz
        exact hg_V_eq_on_BR z hz
      · have hz₀_not_Kb : z₀ ∉ K_b := fun hk ↦ hz₀ (hKb_sub_BR hk)
        have hopen_compl : IsOpen K_bᶜ :=
          (isClosed_le continuous_euclNormSq continuous_const).isOpen_compl
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hopen_compl.mem_nhds hz₀_not_Kb] with z hz
        have hgt : b ^ 2 < euclNormSq z := not_le.mp hz
        exact hg_V_zero_off z hgt.le
    -- Push `g_V` forward to a global smooth function `g : M → ℝ`.
    let g : M → ℝ := chart.source.indicator (fun x ↦ g_V (chart x))
    have hg_on_src : ∀ x ∈ chart.source, g x = g_V (chart x) :=
      fun _ hx ↦ Set.indicator_of_mem hx _
    have hg_zero_off_Mb : ∀ x, x ∉ M_b → g x = 0 := by
      intro x hx
      by_cases hsrc : x ∈ chart.source
      · rw [hg_on_src x hsrc]
        have hnot_Kb : chart x ∉ K_b := fun hk ↦ hx ⟨chart x, hk, chart.left_inv hsrc⟩
        exact hg_V_zero_off (chart x) (le_of_not_ge hnot_Kb)
      · exact Set.indicator_of_notMem hsrc _
    have hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g := by
      intro x₀
      by_cases hx₀ : x₀ ∈ chart.source
      · have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ g_V (chart x)) x₀ :=
          (contMDiff_iff_contDiff.mpr hg_V_smooth).contMDiffAt.comp x₀
            (chart.contMDiffOn_toFun.contMDiffAt (chart.open_source.mem_nhds hx₀))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [chart.open_source.mem_nhds hx₀] with x hx
        exact hg_on_src x hx
      · have hx₀_not_Mb : x₀ ∉ M_b := fun hm ↦ hx₀ (hMb_sub_src hm)
        refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hMb_compact.isClosed.isOpen_compl.mem_nhds hx₀_not_Mb] with x hx
        exact hg_zero_off_Mb x hx
    -- Step 6: Define modified primitive `θ̃ = θ + dg` and modified Liouville field `Z̃`.
    obtain ⟨Ztilde, hZtilde_smooth, hZtilde_liouville, hZtilde_eval⟩ :=
      exists_modified_liouville_of_perturbation hΩ_nondeg
        (fun _ ↦ (distSqLeviTwoForm_def J hK p).symm) hg_smooth
    -- Step 7: Outside `M_b`, `g` vanishes on a neighborhood, so `Z̃ = Z` and `Z̃` is complete!
    have hZtilde_eq_Z_off : ∀ x, x ∉ M_b → Ztilde x = Z x := by
      intro x hx
      have hev_zero : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hMb_compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hg_zero_off_Mb y hy
      have hdg_zero : mvfderiv I g x = 0 := by
        ext w
        rw [mvfderiv_apply_eq_mfderiv_apply]
        have hmf : mfderiv I 𝓘(ℝ) g x =
            (tangentSpaceCast 𝓘(ℝ) (0 : ℝ) (g x)).toContinuousLinearMap.comp
              (mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) x) :=
          hev_zero.mfderiv_eq (I := I) (I' := 𝓘(ℝ))
        rw [hmf, mfderiv_const, ContinuousLinearMap.comp_zero]
        rfl
      refine (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hΩ_nondeg x
        (Ztilde x - Z x) fun w ↦ ?_) |> sub_eq_zero.mp
      rw [← SmoothTwoForm.flat_apply, map_sub, sub_apply, SmoothTwoForm.flat_apply,
        SmoothTwoForm.flat_apply, hZtilde_eval, distSqLeviTwoForm_liouvilleVectorField_apply,
        hdg_zero, zero_apply, add_zero, sub_self]
    -- Bound `‖Z̃ x‖ ≤ (1/2) * dist p x + B` globally on `M`!
    have hZtilde_complete : IsCompleteVectorField Ztilde :=
      isCompleteVectorField_of_eq_on_compl_compact hZtilde_smooth hMb_compact hZtilde_eq_Z_off
        (div_nonneg zero_le_one zero_le_two) (norm_liouvilleVectorField_le hσ hcompat hK p)
    -- Steps 8–10: Local Darboux-chart analysis for `Z̃` (`Z̃` radial on `B_a`, `Z̃ p = 0`, and
    -- `0 < d(r²)(Z̃)` away from `p`).
    have hg_comp_ψ : ∀ z ∈ B_R, g (ψ z) = χ z * h z := by
      intro z hz
      rw [hg_on_src (ψ z) (chart.map_target (hBR_sub_tgt hz))]
      have hinv : chart (ψ z) = z := chart.right_inv (hBR_sub_tgt hz)
      rw [hinv, hg_V_eq_on_BR z hz]
    have hBa_sub_Kb : {z : V | euclNormSq z < a ^ 2} ⊆ K_b := fun z hz ↦ by
      change euclNormSq z ≤ b ^ 2
      have hz' : euclNormSq z < a ^ 2 := hz
      have hab2 : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
      linarith
    have hBa_sub_tgt : {z : V | euclNormSq z < a ^ 2} ⊆ chart.target :=
      (hBa_sub_Kb.trans hKb_sub_BR).trans hBR_sub_tgt
    obtain ⟨hZtilde_p, hZtilde_radial, hZtilde_pos⟩ :=
      radial_and_pos_of_modified_liouville
        (distSqLeviTwoForm_liouvilleVectorField_apply hσ hcompat hK p)
        (fun _ hx ↦ mvfderiv_distSq_liouvilleVectorField_pos hσ hcompat hK p hx)
        chart hψ0 hchart_symp ha_pos hab hb_le hc₀_pos hc₁_pos hC_F_pos hC_h_nn hM_ρ_nn
        hK_exp_pos (le_max_right 1 _) hBR_sub_tgt hKb_sub_BR hF_eq hfderiv_F_apply hF_Z0 hF_bound
        hZ_coercive hh_smooth hfderiv_h hh_quad hχ_smooth hχ_bounds hχ_one hχ_deriv_K hg_smooth
        hg_comp_ψ hZtilde_eval hZtilde_eq_Z_off
    -- Step 11: Compactness of closed distance balls `closedBall p r` via Cartan–Hadamard.
    have hcompact_ball : ∀ r : ℝ, IsCompact (Metric.closedBall p r) := by
      intro r
      have heq : Metric.closedBall p r = ch '' Metric.closedBall (0 : TangentSpace I p) r := by
        ext x
        constructor
        · intro hx
          refine ⟨ch.symm x, ?_, ch.apply_symm_apply x⟩
          rw [mem_closedBall_zero_iff, ← dist_eq_norm_cartanHadamardDiffeomorph_symm hK p x,
            dist_comm]
          exact Metric.mem_closedBall.mp hx
        · rintro ⟨v, hv, rfl⟩
          rw [Metric.mem_closedBall, dist_comm,
            dist_eq_norm_cartanHadamardDiffeomorph_symm hK p (ch v), ch.symm_apply_apply]
          exact mem_closedBall_zero_iff.mp hv
      rw [heq]
      exact (isCompact_closedBall (0 : TangentSpace I p) r).image ch.continuous
    -- Step 12: Invoke `exists_symplectomorphism_of_modified_liouville`.
    exact exists_symplectomorphism_of_modified_liouville Ω p (contMDiff_distSq hK p)
      hcompact_ball chart hp_src hchart_p hchart_symp ha_pos hBa_sub_tgt Ztilde hZtilde_smooth
      hZtilde_liouville hZtilde_complete hZtilde_p hZtilde_radial hZtilde_pos

end Papers.arxiv_2607_12940

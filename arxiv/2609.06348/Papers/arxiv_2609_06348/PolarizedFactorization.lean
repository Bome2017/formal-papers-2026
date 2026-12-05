module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2609_06348.BoundaryCalculus
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Polarized Boundary Multiplier Factorization

Local holomorphic polarization and boundary multiplier factorization underlying Section 2 of Yun
Gao, *A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains* (`arXiv:2609.06348`):

Near any Shilov boundary point `Z₀ ∈ Matrix.shilovBoundary r s`, if a holomorphic matrix map
`F : U → Matrix (Fin r') (Fin s') ℂ` maps `Matrix.shilovBoundary r s ∩ U` into
`Matrix.shilovBoundary r' s'`, there exist a connected open neighborhood `U₀ ⊆ U` of `Z₀` and a
holomorphic family of complex-linear maps
`ℳ_{Z, W̄} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ` (`Z, W ∈ U₀`) satisfying
`ℳ_{Z, W̄}(1 - Z * Wᴴ) = 1 - F Z * (F W)ᴴ` for all `Z, W ∈ U₀`, with continuous diagonal trace
`Z ↦ ℳ_{Z, Z̄}`.

## Main declarations

* `Papers.arxiv_2609_06348.exists_polarized_factorization`: local polarized multiplier family
  `ℳ_{Z, W̄}` on a connected open neighborhood `U₀`, holomorphic in `(Z, W̄)` and satisfying
  `ℳ_{Z, W̄}(1 - Z * Wᴴ) = 1 - F Z * (F W)ᴴ`.

## Source correspondence

* Section 2, Proposition, `\eqref{eq:polarized-factor}`,
  `\eqref{eq:explicit-M}`, and `\eqref{eq:defining-factor}`: `exists_polarized_factorization`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix intervalIntegral
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_06348

section PolarizedFactorization

private noncomputable def conjTransposeCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun c M ↦ by
        change (((c : ℂ) • M)ᴴ) = c • Mᴴ
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        rfl }

private noncomputable def evalEntryCLM (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private lemma isBoundedBilinearMap_complexMul (m n k : ℕ) :
    IsBoundedBilinearMap ℂ
      (fun p : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ ↦ p.1 * p.2) where
  add_left A₁ A₂ B := Matrix.add_mul A₁ A₂ B
  smul_left c A B := Matrix.smul_mul c A B
  add_right A B₁ B₂ := Matrix.mul_add A B₁ B₂
  smul_right c A B := Matrix.mul_smul A c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by rw [one_mul]; exact frobenius_norm_mul A B⟩

private lemma contDiffAt_matrix_of_entries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m n : ℕ} {G : X → Matrix (Fin m) (Fin n) ℂ} {x₀ : X}
    (hG : ∀ i j, ContDiffAt ℂ ⊤ (fun x ↦ G x i j) x₀) :
    ContDiffAt ℂ ⊤ G x₀ := by
  classical
  have hsum : G = fun x ↦ ∑ idx : Fin m × Fin n,
      (G x idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ) := by
    ext x i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i, j)]
    · simp [Matrix.single]
    · rintro ⟨a, b⟩ _ hab
      have hne : ¬(a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
      simp [Matrix.single, hne]
    · simp
  rw [hsum]
  exact ContDiffAt.sum fun idx _ ↦ (hG idx.1 idx.2).smul contDiffAt_const

private lemma differentiableOn_matrix_of_entries {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {m n : ℕ} {s : Set X} {G : X → Matrix (Fin m) (Fin n) ℂ}
    (hG : ∀ i j, DifferentiableOn ℂ (fun x ↦ G x i j) s) :
    DifferentiableOn ℂ G s := by
  classical
  have hsum : G = ∑ idx : Fin m × Fin n,
      fun x ↦ (G x idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ) := by
    ext x i j
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i, j)]
    · simp [Matrix.single]
    · rintro ⟨a, b⟩ _ hab
      have hne : ¬(a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
      simp [Matrix.single, hne]
    · simp
  rw [hsum]
  exact DifferentiableOn.sum fun (idx : Fin m × Fin n) _ ↦
    (hG idx.1 idx.2).smul_const (Matrix.single idx.1 idx.2 (1 : ℂ))

private lemma differentiableAt_star_comp_conjTranspose {r s : ℕ}
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU : IsOpen U)
    {g : Matrix (Fin r) (Fin s) ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    {Y : Matrix (Fin s) (Fin r) ℂ} (hY : Yᴴ ∈ U) :
    DifferentiableAt ℂ (fun W : Matrix (Fin s) (Fin r) ℂ ↦ star (g Wᴴ)) Y := by
  let φ : (Fin r × Fin s → ℂ) →L[ℂ] Matrix (Fin r) (Fin s) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v i j ↦ v (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let ψ : Matrix (Fin s) (Fin r) ℂ →L[ℂ] (Fin r × Fin s → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W idx ↦ W idx.2 idx.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hconj : ∀ W : Matrix (Fin s) (Fin r) ℂ, φ (star (ψ W)) = Wᴴ := fun W ↦ by
    ext i j; rfl
  have hdiff_v : DifferentiableOn ℂ (g ∘ φ) (φ ⁻¹' U) :=
    hg.comp φ.differentiableOn (mapsTo_preimage _ _)
  have han_v : AnalyticAt ℂ (g ∘ φ) (star (ψ Y)) :=
    (hdiff_v.analyticOnNhd_of_finiteDimensional (hU.preimage φ.continuous)) (star (ψ Y))
      (by change φ (star (ψ Y)) ∈ U; rw [hconj]; exact hY)
  have hstar_an : AnalyticAt ℂ (star ∘ (g ∘ φ) ∘ star) (ψ Y) := by
    simpa only [star_star] using han_v.star_star
  have heq : (fun W : Matrix (Fin s) (Fin r) ℂ ↦ star (g Wᴴ)) =
      (star ∘ (g ∘ φ) ∘ star) ∘ ψ := funext fun W ↦ by
    change star (g Wᴴ) = star (g (φ (star (ψ W))))
    rw [hconj]
  rw [heq]
  exact hstar_an.differentiableAt.comp Y ψ.differentiableAt

private lemma contDiffOn_conjTranspose_comp_conjTranspose
    {r s r' s' : ℕ} {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU : IsOpen U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U) :
    ContDiffOn ℂ ⊤
      (fun Y : Matrix (Fin s) (Fin r) ℂ ↦ (F Yᴴ)ᴴ)
      {Y : Matrix (Fin s) (Fin r) ℂ | Yᴴ ∈ U} := by
  have hU' : IsOpen {Y : Matrix (Fin s) (Fin r) ℂ | Yᴴ ∈ U} :=
    hU.preimage (conjTransposeCLM s r).continuous
  intro Y₀ hY₀
  refine (contDiffAt_matrix_of_entries fun j i ↦ ?_).contDiffWithinAt
  have hon : DifferentiableOn ℂ (fun W : Matrix (Fin s) (Fin r) ℂ ↦ star (F Wᴴ i j))
      {Y : Matrix (Fin s) (Fin r) ℂ | Yᴴ ∈ U} := fun Y hY ↦
    (differentiableAt_star_comp_conjTranspose hU
      ((evalEntryCLM r' s' i j).differentiable.comp_differentiableOn hF) hY).differentiableWithinAt
  exact (hon.analyticOnNhd_of_finiteDimensional hU' Y₀ hY₀).contDiffAt

private noncomputable def doubleSpaceInvolution (r s : ℕ) :
    (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) →L[ℝ]
      (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (p.2ᴴ, p.1ᴴ)
      map_add' := fun p q ↦ Prod.ext (conjTranspose_add p.2 q.2) (conjTranspose_add p.1 q.1)
      map_smul' := fun c p ↦ by
        apply Prod.ext
        · change (((c : ℂ) • p.2)ᴴ) = c • p.2ᴴ
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]; rfl
        · change (((c : ℂ) • p.1)ᴴ) = c • p.1ᴴ
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]; rfl }

private lemma doubleSpaceInvolution_involutive (r s : ℕ)
    (p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :
    doubleSpaceInvolution r s (doubleSpaceInvolution r s p) = p := by
  ext <;> simp [doubleSpaceInvolution]

private def doubleDefiningFn (r s : ℕ)
    (p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  1 - p.1 * p.2

private lemma contDiff_doubleDefiningFn (r s : ℕ) :
    ContDiff ℂ ⊤ (doubleDefiningFn r s) :=
  contDiff_const.sub (isBoundedBilinearMap_complexMul r s r).contDiff

private lemma hasFDerivAt_doubleDefiningFn (r s : ℕ)
    (p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :
    HasFDerivAt (doubleDefiningFn r s)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ -(v.1 * p.2 + p.1 * v.2)
           map_add' := fun v₁ v₂ ↦ by
             simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add]
             abel
           map_smul' := fun c v ↦ by
             simp [Matrix.smul_mul, Matrix.mul_smul, smul_add] } :
          (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) →ₗ[ℂ]
            Matrix (Fin r) (Fin r) ℂ)) p := by
  have hb := (isBoundedBilinearMap_complexMul r s r).hasFDerivAt p
  refine ((hasFDerivAt_const (1 : Matrix (Fin r) (Fin r) ℂ) p).sub hb).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  change 0 - (p.1 * v.2 + v.1 * p.2) = -(v.1 * p.2 + p.1 * v.2)
  rw [zero_sub, add_comm]

private noncomputable def doubleSectionCLM {r s : ℕ} (Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin r) (Fin r) ℂ →L[ℂ] (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K ↦ (-(1 / 2 : ℂ) • (K * Z₀), -(1 / 2 : ℂ) • (Z₀ᴴ * K))
      map_add' := fun K₁ K₂ ↦ by
        simp only [Matrix.add_mul, Matrix.mul_add, smul_add]
        rfl
      map_smul' := fun c K ↦ by
        simp only [Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, Prod.smul_mk]
        apply Prod.ext <;> ext i j <;> simp <;> ring }

private lemma fderiv_doubleDefiningFn_comp_doubleSectionCLM {r s : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s)
    (K : Matrix (Fin r) (Fin r) ℂ) :
    fderiv ℂ (doubleDefiningFn r s) (Z₀, Z₀ᴴ) (doubleSectionCLM Z₀ K) = K := by
  have hZ₀_eq : Z₀ * Z₀ᴴ = 1 := mem_shilovBoundary_iff.mp hZ₀
  have h1 : (-(1 / 2 : ℂ) • (K * Z₀)) * Z₀ᴴ = -(1 / 2 : ℂ) • K := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hZ₀_eq, Matrix.mul_one]
  have h2 : Z₀ * (-(1 / 2 : ℂ) • (Z₀ᴴ * K)) = -(1 / 2 : ℂ) • K := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hZ₀_eq, Matrix.one_mul]
  rw [(hasFDerivAt_doubleDefiningFn r s (Z₀, Z₀ᴴ)).fderiv]
  change -((-(1 / 2 : ℂ) • (K * Z₀)) * Z₀ᴴ + Z₀ * (-(1 / 2 : ℂ) • (Z₀ᴴ * K))) = K
  rw [h1, h2, ← smul_add]
  ext i j
  simp
  ring

private lemma doubleSectionCLM_comm_involution {r s : ℕ} (Z₀ : Matrix (Fin r) (Fin s) ℂ)
    (K : Matrix (Fin r) (Fin r) ℂ) :
    doubleSpaceInvolution r s (doubleSectionCLM Z₀ K) = doubleSectionCLM Z₀ Kᴴ := by
  apply Prod.ext
  · change (-(1 / 2 : ℂ) • (Z₀ᴴ * K))ᴴ = -(1 / 2 : ℂ) • (Kᴴ * Z₀)
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_neg,
      star_div₀, star_one, star_ofNat]
  · change (-(1 / 2 : ℂ) • (K * Z₀))ᴴ = -(1 / 2 : ℂ) • (Z₀ᴴ * Kᴴ)
    rw [conjTranspose_smul, conjTranspose_mul, star_neg, star_div₀, star_one, star_ofNat]

private noncomputable def doubleDρ₀ (r s : ℕ) (Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  fderiv ℂ (doubleDefiningFn r s) (Z₀, Z₀ᴴ)

private noncomputable def doubleKernel (r s : ℕ) (Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    Submodule ℂ (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :=
  LinearMap.ker (doubleDρ₀ r s Z₀ :
    (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)

private noncomputable def doubleKernelProj {r s : ℕ} {Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) →L[ℂ] doubleKernel r s Z₀ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ⟨v - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ v), by
        dsimp only [doubleKernel, doubleDρ₀]
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
          fderiv_doubleDefiningFn_comp_doubleSectionCLM hZ₀, sub_self]⟩
      map_add' := fun v₁ v₂ ↦ by
        apply Subtype.ext
        change (v₁ + v₂) - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ (v₁ + v₂)) =
          (v₁ - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ v₁)) +
            (v₂ - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ v₂))
        rw [map_add, map_add]; abel
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        change (c • v) - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ (c • v)) =
          c • (v - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ v))
        rw [map_smul, map_smul, smul_sub] }

private noncomputable def doubleCoordMap {r s : ℕ} {Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ₀ : Z₀ ∈ shilovBoundary r s)
    (p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ :=
  (doubleDefiningFn r s p, doubleKernelProj hZ₀ (p - (Z₀, Z₀ᴴ)))

private lemma doubleDρ₀_involution {r s : ℕ} (Z₀ : Matrix (Fin r) (Fin s) ℂ)
    (v : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :
    doubleDρ₀ r s Z₀ (doubleSpaceInvolution r s v) = (doubleDρ₀ r s Z₀ v)ᴴ := by
  dsimp only [doubleDρ₀]
  rw [(hasFDerivAt_doubleDefiningFn r s (Z₀, Z₀ᴴ)).fderiv]
  change -(v.2ᴴ * Z₀ᴴ + Z₀ * v.1ᴴ) = (-(v.1 * Z₀ᴴ + Z₀ * v.2))ᴴ
  simp only [conjTranspose_neg, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, add_comm]

private noncomputable def doubleKernelInvolution {r s : ℕ} (Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    doubleKernel r s Z₀ →ₗ[ℝ] doubleKernel r s Z₀ where
  toFun θ := ⟨doubleSpaceInvolution r s (θ : _), by
    have h0 : doubleDρ₀ r s Z₀ (θ : _) = 0 := LinearMap.mem_ker.mp θ.2
    dsimp only [doubleKernel]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, doubleDρ₀_involution, h0,
      conjTranspose_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (doubleSpaceInvolution r s) _ _)
  map_smul' c _ := Subtype.ext (map_smul (doubleSpaceInvolution r s) c _)

private lemma doubleKernelInvolution_involutive {r s : ℕ} (Z₀ : Matrix (Fin r) (Fin s) ℂ)
    (θ : doubleKernel r s Z₀) :
    doubleKernelInvolution Z₀ (doubleKernelInvolution Z₀ θ) = θ :=
  Subtype.ext (doubleSpaceInvolution_involutive r s (θ : _))

private lemma doubleKernelProj_comm_involution {r s : ℕ} {Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ₀ : Z₀ ∈ shilovBoundary r s)
    (v : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) :
    doubleKernelProj hZ₀ (doubleSpaceInvolution r s v) =
      doubleKernelInvolution Z₀ (doubleKernelProj hZ₀ v) := by
  apply Subtype.ext
  change doubleSpaceInvolution r s v -
      doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ (doubleSpaceInvolution r s v)) =
    doubleSpaceInvolution r s (v - doubleSectionCLM Z₀ (doubleDρ₀ r s Z₀ v))
  rw [doubleDρ₀_involution, ← doubleSectionCLM_comm_involution, map_sub]

private lemma exists_doubleCoord_biholo {r s : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s)
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hZ₀U : Z₀ ∈ U) :
    ∃ (Θ : OpenPartialHomeomorph (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ)
        (Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀)) (δH δK : ℝ),
      0 < δH ∧ 0 < δK ∧
      (Θ : _ → _) = doubleCoordMap hZ₀ ∧
      (Z₀, Z₀ᴴ) ∈ Θ.source ∧
      (∀ p ∈ Θ.source, p.1 ∈ U ∧ p.2ᴴ ∈ U) ∧
      ContDiffOn ℂ ⊤ Θ.symm Θ.target ∧
      Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ Metric.ball (0 : doubleKernel r s Z₀) δK ⊆
        Θ.target ∩ Θ.symm ⁻¹' (Θ.source ∩ doubleSpaceInvolution r s ⁻¹' Θ.source) := by
  let E := Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ
  let p₀ : E := (Z₀, Z₀ᴴ)
  let Dρ₀ := doubleDρ₀ r s Z₀
  let σ := doubleSectionCLM Z₀
  let πK := doubleKernelProj hZ₀
  let A : E →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ :=
    (Dρ₀ : E →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ).prod (πK : E →ₗ[ℂ] doubleKernel r s Z₀)
  have hA_bij : Bijective A := by
    refine ⟨fun v₁ v₂ hw ↦ ?_, fun ⟨H, θ⟩ ↦ ?_⟩
    · have hw0 : A (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero.mpr hw]
      have h1 : Dρ₀ (v₁ - v₂) = 0 := congrArg Prod.fst hw0
      have h2 : (v₁ - v₂) - σ (Dρ₀ (v₁ - v₂)) = 0 := congrArg Subtype.val (congrArg Prod.snd hw0)
      rw [h1, map_zero, sub_zero] at h2
      exact sub_eq_zero.mp h2
    · refine ⟨σ H + (θ : E), Prod.ext ?_ ?_⟩
      · change Dρ₀ (σ H + (θ : E)) = H
        have hθ0 : Dρ₀ (θ : E) = 0 := LinearMap.mem_ker.mp θ.2
        dsimp only [Dρ₀, doubleDρ₀, σ]
        rw [map_add, fderiv_doubleDefiningFn_comp_doubleSectionCLM hZ₀]
        change H + Dρ₀ (θ : E) = H
        rw [hθ0, add_zero]
      · apply Subtype.ext
        change (σ H + (θ : E)) - σ (Dρ₀ (σ H + (θ : E))) = (θ : E)
        have hθ0 : Dρ₀ (θ : E) = 0 := LinearMap.mem_ker.mp θ.2
        have hDH : Dρ₀ (σ H) = H := fderiv_doubleDefiningFn_comp_doubleSectionCLM hZ₀ H
        rw [map_add, hDH, hθ0, add_zero]
        abel
  let e : E ≃L[ℂ] Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ :=
    (LinearEquiv.ofBijective A hA_bij).toContinuousLinearEquiv
  have hΦ_cd : ContDiff ℂ ⊤ (doubleCoordMap hZ₀) :=
    (contDiff_doubleDefiningFn r s).prodMk (πK.contDiff.comp (contDiff_id.sub contDiff_const))
  have hΦ_fderiv : HasFDerivAt (doubleCoordMap hZ₀)
      (e : E →L[ℂ] Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀) p₀ := by
    have h1 : HasFDerivAt (doubleDefiningFn r s) Dρ₀ p₀ :=
      ((contDiff_doubleDefiningFn r s).differentiable
        (by simp : (⊤ : WithTop ℕ∞) ≠ 0) p₀).hasFDerivAt
    have h2 : HasFDerivAt (fun p : E ↦ πK (p - p₀)) πK p₀ :=
      (πK.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).sub_const p₀)).congr_fderiv
        (ContinuousLinearMap.comp_id πK)
    exact (h1.prodMk h2).congr_fderiv (by ext w <;> rfl)
  let S_dom : Set E := {p : E | p.1 ∈ U ∧ p.2ᴴ ∈ U}
  have hS_open : IsOpen S_dom :=
    (hU_open.preimage continuous_fst).inter
      (hU_open.preimage ((conjTransposeCLM s r).continuous.comp continuous_snd))
  have hp₀_S : p₀ ∈ S_dom := ⟨hZ₀U, by simpa [p₀] using hZ₀U⟩
  obtain ⟨Θ, hΘ_eq, hp₀_Θ, hΘ_sub, hΘ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cd.contDiffOn hS_open hp₀_S
      (le_top : (1 : WithTop ℕ∞) ≤ ⊤) hΦ_fderiv.fderiv.symm
  have hΦp₀ : doubleCoordMap hZ₀ p₀ = (0, 0) := by
    apply Prod.ext
    · change 1 - Z₀ * Z₀ᴴ = 0
      rw [mem_shilovBoundary_iff.mp hZ₀, sub_self]
    · simp [doubleCoordMap, p₀]
  have h0_tgt : ((0 : Matrix (Fin r) (Fin r) ℂ), (0 : doubleKernel r s Z₀)) ∈ Θ.target := by
    rw [← hΦp₀, ← hΘ_eq]
    exact Θ.map_source hp₀_Θ
  let S_sym : Set E := Θ.source ∩ (doubleSpaceInvolution r s) ⁻¹' Θ.source
  have hS_sym_open : IsOpen S_sym :=
    Θ.open_source.inter (Θ.open_source.preimage (doubleSpaceInvolution r s).continuous)
  have hp₀_fix : doubleSpaceInvolution r s p₀ = p₀ := by ext <;> simp [doubleSpaceInvolution, p₀]
  have hsymm_0 : Θ.symm (0, 0) = p₀ := by
    rw [← hΦp₀, ← hΘ_eq]
    exact Θ.left_inv hp₀_Θ
  have hpre_open : IsOpen (Θ.target ∩ Θ.symm ⁻¹' S_sym) :=
    hΘ_symm_cd.continuousOn.isOpen_inter_preimage Θ.open_target hS_sym_open
  have h0_pre : ((0 : Matrix (Fin r) (Fin r) ℂ), (0 : doubleKernel r s Z₀)) ∈
      Θ.target ∩ Θ.symm ⁻¹' S_sym :=
    ⟨h0_tgt, by change Θ.symm (0, 0) ∈ S_sym; rw [hsymm_0]; exact ⟨hp₀_Θ, by simpa [hp₀_fix]⟩⟩
  obtain ⟨B_H, B_K, hBH_open, hBK_open, h0BH, h0BK, hBK_sub⟩ :=
    isOpen_prod_iff.mp hpre_open 0 0 h0_pre
  obtain ⟨δH, hδH_pos, hballH⟩ := Metric.isOpen_iff.mp hBH_open 0 h0BH
  obtain ⟨δK, hδK_pos, hballK⟩ := Metric.isOpen_iff.mp hBK_open 0 h0BK
  exact ⟨Θ, δH, δK, hδH_pos, hδK_pos, hΘ_eq, hp₀_Θ, hΘ_sub, hΘ_symm_cd,
    (Set.prod_mono hballH hballK).trans hBK_sub⟩

private lemma exists_vanish_on_kernel_ball {r s r' : ℕ}
    (Z₀ : Matrix (Fin r) (Fin s) ℂ) {δH δK : ℝ} (hδH_pos : 0 < δH) (hδK_pos : 0 < δK)
    {G_hat : Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ → Matrix (Fin r') (Fin r') ℂ}
    (hGhat_cd : ContDiffOn ℂ ⊤ G_hat
      (Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
        Metric.ball (0 : doubleKernel r s Z₀) δK))
    (hreal_vanish : ∀ θ ∈ Metric.ball (0 : doubleKernel r s Z₀) δK,
      doubleKernelInvolution Z₀ θ = θ → G_hat (0, θ) = 0) :
    ∃ δK' > 0, ∀ θ ∈ Metric.ball (0 : doubleKernel r s Z₀) δK', G_hat (0, θ) = 0 := by
  classical
  let E := Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ
  let τ_K := doubleKernelInvolution Z₀
  let K_real : Submodule ℝ (doubleKernel r s Z₀) :=
    { carrier := {θ : doubleKernel r s Z₀ | τ_K θ = θ}
      zero_mem' := map_zero τ_K
      add_mem' := fun ha hb ↦ by change τ_K (_ + _) = _; rw [map_add, ha, hb]
      smul_mem' := fun c _ hθ ↦ by change τ_K (c • _) = _; rw [map_smul, hθ] }
  let b := Module.Free.chooseBasis ℝ K_real
  let ψ : (Module.Free.ChooseBasisIndex ℝ K_real → ℂ) →ₗ[ℂ] doubleKernel r s Z₀ :=
    { toFun := fun c ↦ ∑ i, (c i) • ((b i : K_real) : doubleKernel r s Z₀)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
  have hreal_coe : ∀ (r0 : ℝ) (x : K_real),
      ((r0 • x : K_real) : doubleKernel r s Z₀) =
        (r0 : ℂ) • ((x : K_real) : doubleKernel r s Z₀) := fun r0 x ↦
    Subtype.ext
      (Prod.ext (by ext; simp [Complex.real_smul]) (by ext; simp [Complex.real_smul]))
  have hsum_cast : ∀ (f : Module.Free.ChooseBasisIndex ℝ K_real → ℝ),
      ((∑ i, f i • b i : K_real) : doubleKernel r s Z₀) =
        ∑ i, (f i : ℂ) • ((b i : K_real) : doubleKernel r s Z₀) := by
    intro f
    induction (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℝ K_real))
      using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih, hreal_coe]
  have hψ_surj : Surjective ψ := by
    intro θ
    let u : K_real := ⟨(1 / 2 : ℝ) • (θ + τ_K θ), by
      change τ_K ((1 / 2 : ℝ) • (θ + τ_K θ)) = (1 / 2 : ℝ) • (θ + τ_K θ)
      rw [map_smul, map_add, doubleKernelInvolution_involutive, add_comm]⟩
    let v : K_real := ⟨(1 / 2 : ℝ) • ((-Complex.I) • (θ - τ_K θ)), by
      apply Subtype.ext
      have hI_conj : ∀ w : E, doubleSpaceInvolution r s (Complex.I • w) =
          (-Complex.I) • doubleSpaceInvolution r s w := fun w ↦ by
        apply Prod.ext
        · change ((Complex.I • w.2)ᴴ) = (-Complex.I) • w.2ᴴ
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_I]
        · change ((Complex.I • w.1)ᴴ) = (-Complex.I) • w.1ᴴ
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_I]
      have hsub_conj : doubleSpaceInvolution r s ((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E)) =
          -(((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E))) := by
        rw [map_sub]
        change ((τ_K θ : doubleKernel r s Z₀) : E) -
            ((τ_K (τ_K θ) : doubleKernel r s Z₀) : E) =
          -(((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E)))
        rw [doubleKernelInvolution_involutive]; abel
      have h1 : (((1 / 2 : ℝ) • ((-Complex.I) • (θ - τ_K θ)) : doubleKernel r s Z₀) : E) =
          (1 / 2 : ℝ) • ((-Complex.I) • ((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E))) := rfl
      change doubleSpaceInvolution r s
          (((1 / 2 : ℝ) • ((-Complex.I) • (θ - τ_K θ)) : doubleKernel r s Z₀) : E) =
        (((1 / 2 : ℝ) • ((-Complex.I) • (θ - τ_K θ)) : doubleKernel r s Z₀) : E)
      rw [h1, map_smul, neg_smul, map_neg, hI_conj, hsub_conj]
      simp only [neg_smul, smul_neg, neg_neg]⟩
    have hθ_eq : θ = (u : doubleKernel r s Z₀) + Complex.I • (v : doubleKernel r s Z₀) := by
      apply Subtype.ext
      change (θ : E) = (1 / 2 : ℝ) • ((θ : E) + ((τ_K θ : doubleKernel r s Z₀) : E)) +
        Complex.I • ((1 / 2 : ℝ) • ((-Complex.I) • ((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E))))
      have hsmul : Complex.I • ((1 / 2 : ℝ) • ((-Complex.I) •
            ((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E)))) =
          (1 / 2 : ℝ) • ((θ : E) - ((τ_K θ : doubleKernel r s Z₀) : E)) := by
        rw [← smul_comm, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      rw [hsmul, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (θ : E), smul_smul]
      norm_num
    refine ⟨fun i ↦ ((b.repr u i : ℝ) : ℂ) + Complex.I * ((b.repr v i : ℝ) : ℂ), ?_⟩
    have hu_sum : (u : doubleKernel r s Z₀) =
        ∑ i, ((b.repr u i : ℝ) : ℂ) • ((b i : K_real) : doubleKernel r s Z₀) := by
      rw [← hsum_cast (fun i ↦ b.repr u i), b.sum_repr u]
    have hv_sum : (v : doubleKernel r s Z₀) =
        ∑ i, ((b.repr v i : ℝ) : ℂ) • ((b i : K_real) : doubleKernel r s Z₀) := by
      rw [← hsum_cast (fun i ↦ b.repr v i), b.sum_repr v]
    rw [hθ_eq, hu_sum, hv_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, mul_smul]
  let ψCLM := ψ.toContinuousLinearMap
  obtain ⟨r_ball, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball (x := (0 : doubleKernel r s Z₀)) (ε := δK)).preimage ψCLM.continuous) 0
    (by simp [ψCLM, hδK_pos])
  have hψ_ball_vanish : ∀ c ∈ Metric.ball (0 : Module.Free.ChooseBasisIndex ℝ K_real → ℂ) r_ball,
      G_hat (0, ψCLM c) = 0 := by
    refine eq_zero_on_ball_of_real_locus hr_pos ?_ ?_
    · have hSlice : DifferentiableOn ℂ (fun θ : doubleKernel r s Z₀ ↦ G_hat (0, θ))
          (Metric.ball (0 : doubleKernel r s Z₀) δK) :=
        (hGhat_cd.differentiableOn (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).comp
          ((differentiable_const (0 : Matrix (Fin r) (Fin r) ℂ)).prodMk
            differentiable_id).differentiableOn
          (fun _ hθ ↦ ⟨Metric.mem_ball_self hδH_pos, hθ⟩)
      exact hSlice.comp ψCLM.differentiableOn (fun _ hc ↦ hr_sub hc)
    · intro c hc hreal
      refine hreal_vanish (ψCLM c) (hr_sub hc) ?_
      have heq : ψCLM c = ((∑ i, (c i).re • b i : K_real) : doubleKernel r s Z₀) := by
        change ∑ i, (c i) • ((b i : K_real) : doubleKernel r s Z₀) = _
        rw [hsum_cast (fun i ↦ (c i).re)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hci : c i = ((c i).re : ℂ) := Complex.ext rfl (by simp [hreal i])
        conv_lhs => rw [hci]
      rw [heq]
      exact (∑ i, (c i).re • b i).2
  have hψ_open : IsOpenMap ψCLM := ψCLM.isOpenMap hψ_surj
  obtain ⟨δK', hδK'_pos, hballK'⟩ := Metric.isOpen_iff.mp
    (hψ_open _ Metric.isOpen_ball) 0 ⟨0, Metric.mem_ball_self hr_pos, map_zero ψCLM⟩
  refine ⟨δK', hδK'_pos, fun θ hθ ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := hballK' hθ
  exact hψ_ball_vanish c hc

private lemma integral_fderiv_D1_eq {r s r' : ℕ}
    (Z₀ : Matrix (Fin r) (Fin s) ℂ) {δH δK : ℝ} (δK' : ℝ)
    (hball_sub : Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
        Metric.ball (0 : doubleKernel r s Z₀) (min δK δK') ⊆
      Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
        Metric.ball (0 : doubleKernel r s Z₀) δK)
    {G_hat : Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ → Matrix (Fin r') (Fin r') ℂ}
    (hGhat_cd : ContDiffOn ℂ ⊤ G_hat
      (Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
        Metric.ball (0 : doubleKernel r s Z₀) δK))
    (hzero_slice : ∀ θ ∈ Metric.ball (0 : doubleKernel r s Z₀) δK', G_hat (0, θ) = 0)
    {H : Matrix (Fin r) (Fin r) ℂ} {θ : doubleKernel r s Z₀}
    (hmem : (H, θ) ∈ Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
        Metric.ball (0 : doubleKernel r s Z₀) (min δK δK'))
    (i j : Fin r') :
    (∫ t in (0 : ℝ)..1,
      ((fderiv ℂ G_hat ((t : ℂ) • H, θ)).comp
        (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))) H i j) =
      G_hat (H, θ) i j := by
  let ball_prod := Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
    Metric.ball (0 : doubleKernel r s Z₀) δK
  have hball_prod_open : IsOpen ball_prod := Metric.isOpen_ball.prod Metric.isOpen_ball
  let D₁G : Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ →
      (Matrix (Fin r) (Fin r) ℂ →L[ℂ] Matrix (Fin r') (Fin r') ℂ) :=
    fun y ↦ (fderiv ℂ G_hat y).comp
      (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))
  have hfd_cont : ContinuousOn (fderiv ℂ G_hat) ball_prod :=
    (hGhat_cd.fderiv_of_isOpen (m := 0) hball_prod_open (by simp)).continuousOn
  have hcurve_maps : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((t : ℂ) • H, θ) ∈ ball_prod := fun t ht ↦ by
    refine hball_sub ⟨?_, hmem.2⟩
    rw [mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖H‖ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δH := by simpa [mem_ball, dist_zero_right] using hmem.1
  have hcurve_cont : Continuous (fun t : ℝ ↦ ((t : ℂ) • H, θ)) :=
    (Complex.continuous_ofReal.smul continuous_const).prodMk continuous_const
  have hint : IntervalIntegrable (fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) H i j)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) H i j) (Set.Icc (0 : ℝ) 1) :=
      (evalEntryCLM r' r' i j).continuous.comp_continuousOn
        ((hfd_cont.comp hcurve_cont.continuousOn hcurve_maps).clm_apply continuousOn_const)
    exact (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont).intervalIntegrable
  let γ : ℝ → ℂ := fun t ↦ G_hat ((t : ℂ) • H, θ) i j
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (D₁G ((t : ℂ) • H, θ) H i j) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_ball : ((t : ℂ) • H, θ) ∈ ball_prod := hcurve_maps t ht
    have hG_diff : HasFDerivAt G_hat (fderiv ℂ G_hat ((t : ℂ) • H, θ)) ((t : ℂ) • H, θ) :=
      ((hGhat_cd.differentiableOn (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).differentiableAt
        (hball_prod_open.mem_nhds ht_ball)).hasFDerivAt
    have hinl : HasFDerivAt (fun M : Matrix (Fin r) (Fin r) ℂ ↦ (M, θ))
        (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))
        ((t : ℂ) • H) := by
      refine ((hasFDerivAt_id ((t : ℂ) • H)).prodMk
        (hasFDerivAt_const θ ((t : ℂ) • H))).congr_fderiv ?_
      ext x <;> rfl
    have hH_slice : HasFDerivAt (fun M : Matrix (Fin r) (Fin r) ℂ ↦ G_hat (M, θ) i j)
        ((evalEntryCLM r' r' i j).comp (D₁G ((t : ℂ) • H, θ))) ((t : ℂ) • H) :=
      (evalEntryCLM r' r' i j).hasFDerivAt.comp ((t : ℂ) • H) (hG_diff.comp ((t : ℂ) • H) hinl)
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • H) ((1 : ℂ) • H) t :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).smul_const H
    rw [one_smul] at hline
    exact (hH_slice.restrictScalars ℝ).comp_hasDerivAt t hline
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hθ_ball : θ ∈ Metric.ball (0 : doubleKernel r s Z₀) δK' :=
    Metric.ball_subset_ball (min_le_right _ _) hmem.2
  have hγ0 : γ 0 = 0 := by
    change G_hat ((0 : ℂ) • H, θ) i j = 0
    rw [zero_smul, hzero_slice θ hθ_ball, Matrix.zero_apply]
  have hγ1 : γ 1 = G_hat (H, θ) i j := by
    change G_hat ((1 : ℂ) • H, θ) i j = G_hat (H, θ) i j
    rw [one_smul]
  rw [hftc, hγ1, hγ0, sub_zero]

private lemma differentiableOn_parametric_D1_integral_eucl
    {ι_src ι_H ι_K : Type} [Fintype ι_src] [Fintype ι_H] [Fintype ι_K]
    {U_HK : Set (EuclideanSpace ℂ ι_H × EuclideanSpace ℂ ι_K)} (hU_open : IsOpen U_HK)
    {g : EuclideanSpace ℂ ι_H × EuclideanSpace ℂ ι_K → ℂ} (hg_cd : ContDiffOn ℂ ⊤ g U_HK)
    {D_src : Set (EuclideanSpace ℂ ι_src)} (hD_open : IsOpen D_src)
    {ρ : EuclideanSpace ℂ ι_src → EuclideanSpace ℂ ι_H} (hρ_cd : ContDiff ℂ ⊤ ρ)
    {π : EuclideanSpace ℂ ι_src → EuclideanSpace ℂ ι_K} (hπ_cd : ContDiff ℂ ⊤ π)
    (hψ_maps : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ D_src, ((t : ℂ) • ρ x, π x) ∈ U_HK)
    (x_K : EuclideanSpace ℂ ι_H) :
    DifferentiableOn ℂ
      (fun x : EuclideanSpace ℂ ι_src ↦
        ∫ t in (0 : ℝ)..1, (fderiv ℂ g ((t : ℂ) • ρ x, π x)) (x_K, 0))
      D_src := by
  let E_src := EuclideanSpace ℂ ι_src
  let E_H := EuclideanSpace ℂ ι_H
  let E_K := EuclideanSpace ℂ ι_K
  let evalK : (E_H × E_K →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (x_K, 0)
  let g_fun : E_H × E_K → ℂ := fun y ↦ fderiv ℂ g y (x_K, 0)
  have hfd_cd : ContDiffOn ℂ ⊤ (fderiv ℂ g) U_HK :=
    hg_cd.fderiv_of_isOpen (m := ⊤) hU_open (by simp)
  have hg_cd' : ContDiffOn ℂ ⊤ g_fun U_HK :=
    evalK.contDiff.comp_contDiffOn hfd_cd
  have hg_diff : DifferentiableOn ℂ g_fun U_HK :=
    hg_cd'.differentiableOn (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
  have hg_fd_cont : ContinuousOn (fderiv ℂ g_fun) U_HK :=
    (hg_cd'.fderiv_of_isOpen (m := 0) hU_open (by simp)).continuousOn
  let ψ_coord : ℝ → E_src → E_H × E_K := fun t x ↦ ((t : ℂ) • ρ x, π x)
  have hψ_cont : Continuous (fun p : E_src × ℝ ↦ ψ_coord p.2 p.1) :=
    ((Complex.continuous_ofReal.comp continuous_snd).smul
      (hρ_cd.continuous.comp continuous_fst)).prodMk (hπ_cd.continuous.comp continuous_fst)
  let dψ : ℝ → E_src → (E_src →L[ℂ] E_H × E_K) := fun t x ↦
    (ContinuousLinearMap.inl ℂ E_H E_K).comp ((t : ℂ) • fderiv ℂ ρ x) +
    (ContinuousLinearMap.inr ℂ E_H E_K).comp (fderiv ℂ π x)
  have hψ_hasFDeriv : ∀ (t : ℝ) (x : E_src), HasFDerivAt (fun y : E_src ↦ ψ_coord t y) (dψ t x) x :=
    fun t x ↦ by
      have hρ_at : HasFDerivAt ρ (fderiv ℂ ρ x) x :=
        (hρ_cd.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x).hasFDerivAt
      have hπ_at : HasFDerivAt π (fderiv ℂ π x) x :=
        (hπ_cd.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x).hasFDerivAt
      refine ((hρ_at.const_smul (t : ℂ)).prodMk hπ_at).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      apply Prod.ext <;> simp [dψ]
  have hdψ_cont : Continuous (fun p : E_src × ℝ ↦ dψ p.2 p.1) := by
    have hρ_fd_cont : Continuous (fderiv ℂ ρ) :=
      hρ_cd.continuous_fderiv (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    have hπ_fd_cont : Continuous (fderiv ℂ π) :=
      hπ_cd.continuous_fderiv (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    have hcompInl : Continuous (fun L : E_src →L[ℂ] E_H ↦
        (ContinuousLinearMap.inl ℂ E_H E_K).comp L) :=
      ((ContinuousLinearMap.compL ℂ E_src E_H (E_H × E_K))
        (ContinuousLinearMap.inl ℂ E_H E_K)).continuous
    have hcompInr : Continuous (fun L : E_src →L[ℂ] E_K ↦
        (ContinuousLinearMap.inr ℂ E_H E_K).comp L) :=
      ((ContinuousLinearMap.compL ℂ E_src E_K (E_H × E_K))
        (ContinuousLinearMap.inr ℂ E_H E_K)).continuous
    have h1 : Continuous (fun p : E_src × ℝ ↦
        (ContinuousLinearMap.inl ℂ E_H E_K).comp ((p.2 : ℂ) • fderiv ℂ ρ p.1)) :=
      hcompInl.comp ((Complex.continuous_ofReal.comp continuous_snd).smul
        (hρ_fd_cont.comp continuous_fst))
    have h2 : Continuous (fun p : E_src × ℝ ↦
        (ContinuousLinearMap.inr ℂ E_H E_K).comp (fderiv ℂ π p.1)) :=
      hcompInr.comp (hπ_fd_cont.comp continuous_fst)
    exact h1.add h2
  let f_int : E_src → ℝ → ℂ := fun x t ↦ g_fun (ψ_coord t x)
  intro x₀ hx₀
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hm : Set.MapsTo (fun p : E_src × ℝ ↦ ψ_coord p.2 p.1)
      (D_src ×ˢ Set.uIcc (0 : ℝ) 1) U_HK :=
    fun p hp ↦ hψ_maps p.2 (huIcc ▸ hp.2) p.1 hp.1
  have hf_unc_cont : ContinuousOn f_int.uncurry (D_src ×ˢ Set.uIcc (0 : ℝ) 1) :=
    hg_diff.continuousOn.comp hψ_cont.continuousOn hm
  have hf_at : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ x ∈ D_src,
      HasFDerivAt (fun y : E_src ↦ f_int y t) ((fderiv ℂ g_fun (ψ_coord t x)).comp (dψ t x)) x :=
    fun t ht x hx ↦ by
      have hpt : ψ_coord t x ∈ U_HK := hψ_maps t (huIcc ▸ ht) x hx
      have hg_at : HasFDerivAt g_fun (fderiv ℂ g_fun (ψ_coord t x)) (ψ_coord t x) :=
        (hg_diff.differentiableAt (hU_open.mem_nhds hpt)).hasFDerivAt
      exact hg_at.comp x (hψ_hasFDeriv t x)
  have hf_diff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℂ (fun x ↦ f_int x t) D_src :=
    fun t ht x hx ↦ (hf_at t ht x hx).differentiableAt.differentiableWithinAt
  have hf_fd_cont : ContinuousOn (fun p : E_src × ℝ ↦ fderiv ℂ (fun y ↦ f_int y p.2) p.1)
      (D_src ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hcongr : EqOn (fun p : E_src × ℝ ↦ fderiv ℂ (fun y ↦ f_int y p.2) p.1)
        (fun p : E_src × ℝ ↦ (fderiv ℂ g_fun (ψ_coord p.2 p.1)).comp (dψ p.2 p.1))
        (D_src ×ˢ Set.uIcc (0 : ℝ) 1) :=
      fun p hp ↦ (hf_at p.2 hp.2 p.1 hp.1).fderiv
    refine ContinuousOn.congr ?_ hcongr
    have h1 : ContinuousOn (fun p : E_src × ℝ ↦ fderiv ℂ g_fun (ψ_coord p.2 p.1))
        (D_src ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hg_fd_cont.comp hψ_cont.continuousOn hm
    exact h1.clm_comp hdψ_cont.continuousOn
  have hdiff_at := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume) (hD_open.mem_nhds hx₀) hf_unc_cont hf_diff hf_fd_cont
  exact hdiff_at.differentiableAt.differentiableWithinAt

private noncomputable def euclFinCLE (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃L[ℂ] V :=
  (((EuclideanSpace.equiv (Fin (Module.finrank ℂ V)) ℂ).toLinearEquiv).trans
    (Module.finBasis ℂ V).equivFun.symm).toContinuousLinearEquiv

private lemma differentiableOn_parametric_D1_integral {r s r' : ℕ}
    (Z₀ : Matrix (Fin r) (Fin s) ℂ) {δH δK : ℝ}
    {G_hat : Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ → Matrix (Fin r') (Fin r') ℂ}
    (hGhat_cd : ContDiffOn ℂ ⊤ G_hat
      (Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
        Metric.ball (0 : doubleKernel r s Z₀) δK))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {D_pair : Set H} (hD_open : IsOpen D_pair)
    (pairToDouble : H →L[ℂ] (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ))
    (πK : (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ) →L[ℂ] doubleKernel r s Z₀)
    (hψ_maps : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ D_pair,
      ((t : ℂ) • doubleDefiningFn r s (pairToDouble p),
        πK (pairToDouble p - (Z₀, Z₀ᴴ))) ∈
        Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
          Metric.ball (0 : doubleKernel r s Z₀) δK)
    (K : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r') :
    DifferentiableOn ℂ
      (fun p : H ↦ ∫ t in (0 : ℝ)..1,
        ((fderiv ℂ G_hat ((t : ℂ) • doubleDefiningFn r s (pairToDouble p),
          πK (pairToDouble p - (Z₀, Z₀ᴴ)))).comp
          (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))) K i j)
      D_pair := by
  let ball_prod := Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
    Metric.ball (0 : doubleKernel r s Z₀) δK
  have hball_prod_open : IsOpen ball_prod := Metric.isOpen_ball.prod Metric.isOpen_ball
  let e_src := euclFinCLE H
  let e_H := euclFinCLE (Matrix (Fin r) (Fin r) ℂ)
  let e_K := euclFinCLE (doubleKernel r s Z₀)
  let e_HK := e_H.prodCongr e_K
  let U_HK := e_HK ⁻¹' ball_prod
  have hU_open : IsOpen U_HK := hball_prod_open.preimage e_HK.continuous
  let g : _ → ℂ := fun y ↦ (evalEntryCLM r' r' i j) (G_hat (e_HK y))
  have hg_cd : ContDiffOn ℂ ⊤ g U_HK :=
    (evalEntryCLM r' r' i j).contDiff.comp_contDiffOn
      (hGhat_cd.comp e_HK.contDiff.contDiffOn (mapsTo_preimage _ _))
  let D_src := e_src ⁻¹' D_pair
  have hD_src_open : IsOpen D_src := hD_open.preimage e_src.continuous
  let ρ : _ → _ := fun x ↦ e_H.symm (doubleDefiningFn r s (pairToDouble (e_src x)))
  have hρ_cd : ContDiff ℂ ⊤ ρ :=
    e_H.symm.contDiff.comp
      ((contDiff_doubleDefiningFn r s).comp
        (pairToDouble.contDiff.comp e_src.contDiff))
  let π : _ → _ := fun x ↦ e_K.symm (πK (pairToDouble (e_src x) - (Z₀, Z₀ᴴ)))
  have hπ_cd : ContDiff ℂ ⊤ π :=
    e_K.symm.contDiff.comp
      (πK.contDiff.comp ((pairToDouble.contDiff.comp e_src.contDiff).sub contDiff_const))
  have hψ_eucl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ D_src, ((t : ℂ) • ρ x, π x) ∈ U_HK := by
    intro t ht x hx
    have hmem := hψ_maps t ht (e_src x) hx
    change e_HK ((t : ℂ) • ρ x, π x) ∈ ball_prod
    have heq : e_HK ((t : ℂ) • ρ x, π x) =
        ((t : ℂ) • doubleDefiningFn r s (pairToDouble (e_src x)),
          πK (pairToDouble (e_src x) - (Z₀, Z₀ᴴ))) := by
      apply Prod.ext
      · change e_H ((t : ℂ) • e_H.symm (doubleDefiningFn r s (pairToDouble (e_src x)))) = _
        rw [map_smul, e_H.apply_symm_apply]
      · change e_K (e_K.symm (πK (pairToDouble (e_src x) - (Z₀, Z₀ᴴ)))) = _
        exact e_K.apply_symm_apply _
    rwa [heq]
  have heucl_diff := differentiableOn_parametric_D1_integral_eucl hU_open hg_cd hD_src_open
    hρ_cd hπ_cd hψ_eucl (e_H.symm K)
  have heq_on : EqOn
      (fun p : H ↦ ∫ t in (0 : ℝ)..1,
        ((fderiv ℂ G_hat ((t : ℂ) • doubleDefiningFn r s (pairToDouble p),
          πK (pairToDouble p - (Z₀, Z₀ᴴ)))).comp
          (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))) K i j)
      (fun p : H ↦ ∫ t in (0 : ℝ)..1,
        (fderiv ℂ g ((t : ℂ) • ρ (e_src.symm p), π (e_src.symm p))) (e_H.symm K, 0))
      D_pair := by
    intro p hp
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ ht
    let u := ((t : ℂ) • ρ (e_src.symm p), π (e_src.symm p))
    have hu_mem : u ∈ U_HK := hψ_eucl t ht' (e_src.symm p) (by simpa [D_src] using hp)
    have heHK_u : e_HK u =
        ((t : ℂ) • doubleDefiningFn r s (pairToDouble p), πK (pairToDouble p - (Z₀, Z₀ᴴ))) := by
      apply Prod.ext
      · change e_H ((t : ℂ) • e_H.symm
          (doubleDefiningFn r s (pairToDouble (e_src (e_src.symm p))))) = _
        rw [e_src.apply_symm_apply, map_smul, e_H.apply_symm_apply]
      · change e_K (e_K.symm (πK (pairToDouble (e_src (e_src.symm p)) - (Z₀, Z₀ᴴ)))) = _
        rw [e_src.apply_symm_apply, e_K.apply_symm_apply]
    have hG_at : HasFDerivAt G_hat (fderiv ℂ G_hat (e_HK u)) (e_HK u) :=
      ((hGhat_cd.differentiableOn (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).differentiableAt
        (hball_prod_open.mem_nhds hu_mem)).hasFDerivAt
    have hg_at : HasFDerivAt g
        ((evalEntryCLM r' r' i j).comp
          ((fderiv ℂ G_hat (e_HK u)).comp e_HK.toContinuousLinearMap)) u :=
      (evalEntryCLM r' r' i j).hasFDerivAt.comp u (hG_at.comp u e_HK.hasFDerivAt)
    have hfd_val := congrArg (fun L : _ →L[ℂ] ℂ ↦ L (e_H.symm K, 0)) hg_at.fderiv
    have heHK_K : e_HK (e_H.symm K, 0) = (K, (0 : doubleKernel r s Z₀)) :=
      Prod.ext (e_H.apply_symm_apply K) (map_zero e_K)
    change ((fderiv ℂ G_hat ((t : ℂ) • doubleDefiningFn r s (pairToDouble p),
        πK (pairToDouble p - (Z₀, Z₀ᴴ)))).comp
        (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))) K i j =
      (fderiv ℂ g u) (e_H.symm K, 0)
    rw [← heHK_u, hfd_val]
    change (evalEntryCLM r' r' i j) ((fderiv ℂ G_hat (e_HK u)) (K, 0)) =
      (evalEntryCLM r' r' i j) ((fderiv ℂ G_hat (e_HK u)) (e_HK (e_H.symm K, 0)))
    rw [heHK_K]
  refine DifferentiableOn.congr ?_ heq_on
  exact heucl_diff.comp e_src.symm.differentiableOn
    (fun p hp ↦ by simpa [D_src] using hp)

/-- **Polarized boundary multiplier factorization.** Near any Shilov boundary
point `Z₀ ∈ Matrix.shilovBoundary r s`, if `F` is complex differentiable on an open set `U`
containing `Z₀` and maps `Matrix.shilovBoundary r s ∩ U` into `Matrix.shilovBoundary r' s'`,
there exist a connected open neighborhood `U₀ ⊆ U` of `Z₀` and a family of complex-linear maps
`ℳ Z W : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ` (`Z, W ∈ U₀`) such that:
1. `ℳ Z W (1 - Z * Wᴴ) = 1 - F Z * (F W)ᴴ` for all `Z, W ∈ U₀`;
2. for every `K`, `(Z, W̄) ↦ ℳ Z W K` is complex differentiable on
   `U₀ ×ˢ ((fun M ↦ M.map star) ⁻¹' U₀)`;
3. `Z ↦ ℳ Z Z K` is continuous on `U₀` for every `K`. -/
theorem exists_polarized_factorization {r s r' s' : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s)
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hZ₀U : Z₀ ∈ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : ∀ Z ∈ shilovBoundary r s, Z ∈ U → F Z ∈ shilovBoundary r' s') :
    ∃ (U₀ : Set (Matrix (Fin r) (Fin s) ℂ))
      (ℳ : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r) (Fin s) ℂ →
        (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)),
      IsOpen U₀ ∧ IsConnected U₀ ∧ Z₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ Z ∈ U₀, ∀ W ∈ U₀, ℳ Z W (1 - Z * Wᴴ) = 1 - F Z * (F W)ᴴ) ∧
      (∀ K : Matrix (Fin r) (Fin r) ℂ,
        DifferentiableOn ℂ (fun p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ ↦
          ℳ p.1 (p.2.map star) K)
          (U₀ ×ˢ ((fun M : Matrix (Fin r) (Fin s) ℂ ↦ M.map star) ⁻¹' U₀))) ∧
      (∀ K : Matrix (Fin r) (Fin r) ℂ, ContinuousOn (fun Z ↦ ℳ Z Z K) U₀) := by
  classical
  let E := Matrix (Fin r) (Fin s) ℂ × Matrix (Fin s) (Fin r) ℂ
  let p₀ : E := (Z₀, Z₀ᴴ)
  obtain ⟨Θ, δH, δK, hδH_pos, hδK_pos, hΘ_eq, hp₀_Θ, hΘ_sub, hΘ_symm_cd, hball_prod_sub⟩ :=
    exists_doubleCoord_biholo hZ₀ hU_open hZ₀U
  let ball_prod := Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
    Metric.ball (0 : doubleKernel r s Z₀) δK
  let G_pol : E → Matrix (Fin r') (Fin r') ℂ := fun p ↦ 1 - F p.1 * (F p.2ᴴ)ᴴ
  have hG_cd : ContDiffOn ℂ ⊤ G_pol {p : E | p.1 ∈ U ∧ p.2ᴴ ∈ U} := by
    intro p hp
    have hF1 : ContDiffAt ℂ ⊤ (fun q : E ↦ F q.1) p :=
      ((hF.analyticOnNhd_of_finiteDimensional hU_open p.1 hp.1).contDiffAt).comp p contDiffAt_fst
    have hF2 : ContDiffAt ℂ ⊤ (fun q : E ↦ (F q.2ᴴ)ᴴ) p :=
      ((contDiffOn_conjTranspose_comp_conjTranspose hU_open hF).contDiffAt
        ((hU_open.preimage (conjTransposeCLM s r).continuous).mem_nhds hp.2)).comp p contDiffAt_snd
    exact (contDiffAt_const.sub
      ((isBoundedBilinearMap_complexMul r' s' r').contDiff.contDiffAt.comp p
        (hF1.prodMk hF2))).contDiffWithinAt
  let G_hat : Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ → Matrix (Fin r') (Fin r') ℂ :=
    fun y ↦ G_pol (Θ.symm y)
  have hGhat_cd : ContDiffOn ℂ ⊤ G_hat ball_prod :=
    hG_cd.comp (hΘ_symm_cd.mono (hball_prod_sub.trans inter_subset_left))
      (fun _ hy ↦ hΘ_sub _ (Θ.map_target (hball_prod_sub hy).1))
  have hreal_vanish : ∀ θ ∈ Metric.ball (0 : doubleKernel r s Z₀) δK,
      doubleKernelInvolution Z₀ θ = θ → G_hat (0, θ) = 0 := by
    intro θ hθ hτθ
    have hmem : (0, θ) ∈ ball_prod := ⟨Metric.mem_ball_self hδH_pos, hθ⟩
    have hmem_pre := hball_prod_sub hmem
    let q : E := Θ.symm (0, θ)
    have hq_src : q ∈ Θ.source := hmem_pre.2.1
    have hτq_src : doubleSpaceInvolution r s q ∈ Θ.source := hmem_pre.2.2
    have hΦq : doubleCoordMap hZ₀ q = (0, θ) := by
      have hr := Θ.right_inv hmem_pre.1
      rwa [hΘ_eq] at hr
    have hΦτq : doubleCoordMap hZ₀ (doubleSpaceInvolution r s q) = (0, θ) := by
      apply Prod.ext
      · change 1 - q.2ᴴ * q.1ᴴ = 0
        have h1 : 1 - q.1 * q.2 = 0 := congrArg Prod.fst hΦq
        calc 1 - q.2ᴴ * q.1ᴴ = (1 - q.1 * q.2)ᴴ := by
              simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul]
          _ = 0 := by rw [h1, conjTranspose_zero]
      · change doubleKernelProj hZ₀ (doubleSpaceInvolution r s q - p₀) = θ
        have h2 : doubleKernelProj hZ₀ (q - p₀) = θ := congrArg Prod.snd hΦq
        have hp₀_fix : doubleSpaceInvolution r s p₀ = p₀ := by
          ext <;> simp [doubleSpaceInvolution, p₀]
        calc doubleKernelProj hZ₀ (doubleSpaceInvolution r s q - p₀)
            = doubleKernelProj hZ₀
                (doubleSpaceInvolution r s q - doubleSpaceInvolution r s p₀) := by rw [hp₀_fix]
          _ = doubleKernelProj hZ₀ (doubleSpaceInvolution r s (q - p₀)) := by
                rw [← map_sub (doubleSpaceInvolution r s)]
          _ = doubleKernelInvolution Z₀ (doubleKernelProj hZ₀ (q - p₀)) :=
                doubleKernelProj_comm_involution hZ₀ (q - p₀)
          _ = θ := by rw [h2, hτθ]
    have hΘτq : Θ (doubleSpaceInvolution r s q) = Θ q := by
      have hΘf := congrFun hΘ_eq
      exact (hΘf _).trans (hΦτq.trans (hΦq.symm.trans (hΘf q).symm))
    have hτq_eq : doubleSpaceInvolution r s q = q := Θ.injOn hτq_src hq_src hΘτq
    have hq2 : q.2 = q.1ᴴ := (congrArg Prod.snd hτq_eq).symm
    have hq1_shilov : q.1 ∈ shilovBoundary r s := by
      rw [mem_shilovBoundary_iff]
      have h1 : 1 - q.1 * q.2 = 0 := congrArg Prod.fst hΦq
      rw [hq2, sub_eq_zero] at h1
      exact h1.symm
    have hFq1 : F q.1 ∈ shilovBoundary r' s' := hS q.1 hq1_shilov (hΘ_sub q hq_src).1
    change 1 - F q.1 * (F q.2ᴴ)ᴴ = 0
    rw [hq2, conjTranspose_conjTranspose, mem_shilovBoundary_iff.mp hFq1, sub_self]
  obtain ⟨δK', hδK'_pos, hzero_slice⟩ :=
    exists_vanish_on_kernel_ball Z₀ hδH_pos hδK_pos hGhat_cd hreal_vanish
  let δK_final := min δK δK'
  have hδK_final_pos : 0 < δK_final := lt_min hδK_pos hδK'_pos
  let ball_final := Metric.ball (0 : Matrix (Fin r) (Fin r) ℂ) δH ×ˢ
    Metric.ball (0 : doubleKernel r s Z₀) δK_final
  have hball_final_sub : ball_final ⊆ ball_prod :=
    Set.prod_mono Subset.rfl (Metric.ball_subset_ball (min_le_left _ _))
  have hball_prod_open : IsOpen ball_prod := Metric.isOpen_ball.prod Metric.isOpen_ball
  let D₁G : Matrix (Fin r) (Fin r) ℂ × doubleKernel r s Z₀ →
      (Matrix (Fin r) (Fin r) ℂ →L[ℂ] Matrix (Fin r') (Fin r') ℂ) :=
    fun y ↦ (fderiv ℂ G_hat y).comp
      (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀))
  have hfd_cont : ContinuousOn (fderiv ℂ G_hat) ball_prod :=
    (hGhat_cd.fderiv_of_isOpen (m := 0) hball_prod_open (by simp)).continuousOn
  have hcurve_maps : ∀ {H : Matrix (Fin r) (Fin r) ℂ} {θ : doubleKernel r s Z₀},
      (H, θ) ∈ ball_final → ∀ t ∈ Set.Icc (0 : ℝ) 1, ((t : ℂ) • H, θ) ∈ ball_prod := by
    intro H θ hmem t ht
    refine hball_final_sub ⟨?_, hmem.2⟩
    rw [mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖H‖ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δH := by simpa [mem_ball, dist_zero_right] using hmem.1
  have hint_D₁G : ∀ {H : Matrix (Fin r) (Fin r) ℂ} {θ : doubleKernel r s Z₀},
      (H, θ) ∈ ball_final → ∀ M : Matrix (Fin r) (Fin r) ℂ, ∀ i j,
        IntervalIntegrable (fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) M i j) MeasureTheory.volume 0 1 := by
    intro H θ hmem M i j
    have hcont : ContinuousOn (fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) M i j) (Set.Icc (0 : ℝ) 1) :=
      (evalEntryCLM r' r' i j).continuous.comp_continuousOn
        ((hfd_cont.comp ((Complex.continuous_ofReal.smul continuous_const).prodMk
          continuous_const).continuousOn (hcurve_maps hmem)).clm_apply continuousOn_const)
    exact (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont).intervalIntegrable
  let ℳ_coord : Matrix (Fin r) (Fin r) ℂ → doubleKernel r s Z₀ →
      (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :=
    fun H θ ↦
      if hmem : (H, θ) ∈ ball_final then
        { toFun := fun K i j ↦ ∫ t in (0 : ℝ)..1, D₁G ((t : ℂ) • H, θ) K i j
          map_add' := fun K₁ K₂ ↦ by
            ext i j
            have hcongr : (fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) (K₁ + K₂) i j) =
                fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) K₁ i j + D₁G ((t : ℂ) • H, θ) K₂ i j :=
              funext fun t ↦ by rw [map_add, Matrix.add_apply]
            change (∫ t in (0 : ℝ)..1, D₁G ((t : ℂ) • H, θ) (K₁ + K₂) i j) =
              (∫ t in (0 : ℝ)..1, D₁G ((t : ℂ) • H, θ) K₁ i j) +
              (∫ t in (0 : ℝ)..1, D₁G ((t : ℂ) • H, θ) K₂ i j)
            rw [hcongr, intervalIntegral.integral_add (hint_D₁G hmem K₁ i j)
              (hint_D₁G hmem K₂ i j)]
          map_smul' := fun c K ↦ by
            ext i j
            have hcongr : (fun t : ℝ ↦ D₁G ((t : ℂ) • H, θ) (c • K) i j) =
                fun t : ℝ ↦ c • D₁G ((t : ℂ) • H, θ) K i j :=
              funext fun t ↦ by rw [map_smul, Matrix.smul_apply]
            change (∫ t in (0 : ℝ)..1, D₁G ((t : ℂ) • H, θ) (c • K) i j) =
              c • (∫ t in (0 : ℝ)..1, D₁G ((t : ℂ) • H, θ) K i j)
            rw [hcongr, intervalIntegral.integral_smul] }
      else 0
  have hℳ_ftc : ∀ {H : Matrix (Fin r) (Fin r) ℂ} {θ : doubleKernel r s Z₀},
      (H, θ) ∈ ball_final → ℳ_coord H θ H = G_hat (H, θ) := by
    intro H θ hmem
    ext i j
    dsimp only [ℳ_coord]
    rw [dite_eq_left_of_eq_true (eq_true hmem)]
    exact integral_fderiv_D1_eq Z₀ δK' hball_final_sub hGhat_cd hzero_slice hmem i j
  let W_pair : Set (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ) :=
    {q | q.1 ∈ U ∧ (q.1, q.2ᴴ) ∈ Θ.source ∧ doubleCoordMap hZ₀ (q.1, q.2ᴴ) ∈ ball_final}
  have hpair_cont : Continuous (fun q : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ ↦
      (q.1, q.2ᴴ)) :=
    continuous_fst.prodMk ((conjTransposeCLM r s).continuous.comp continuous_snd)
  have hΦ_cd : ContDiff ℂ ⊤ (doubleCoordMap hZ₀) :=
    (contDiff_doubleDefiningFn r s).prodMk
      ((doubleKernelProj hZ₀).contDiff.comp (contDiff_id.sub contDiff_const))
  have hW_pair_open : IsOpen W_pair :=
    (hU_open.preimage continuous_fst).inter
      ((Θ.open_source.preimage hpair_cont).inter
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage (hΦ_cd.continuous.comp hpair_cont)))
  have hΦp₀ : doubleCoordMap hZ₀ p₀ = (0, 0) := by
    apply Prod.ext
    · change 1 - Z₀ * Z₀ᴴ = 0
      rw [mem_shilovBoundary_iff.mp hZ₀, sub_self]
    · simp [doubleCoordMap, p₀]
  have hZ₀_pair : (Z₀, Z₀) ∈ W_pair := ⟨hZ₀U, hp₀_Θ, by
    change doubleCoordMap hZ₀ p₀ ∈ ball_final
    rw [hΦp₀]
    exact ⟨Metric.mem_ball_self hδH_pos, Metric.mem_ball_self hδK_final_pos⟩⟩
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hZ₀V₁, hZ₀V₂, hV_sub⟩ :=
    isOpen_prod_iff.mp hW_pair_open Z₀ Z₀ hZ₀_pair
  obtain ⟨δ_U₀, hδ_U₀_pos, hball_U₀⟩ := Metric.isOpen_iff.mp (hV₁_open.inter hV₂_open) Z₀
    ⟨hZ₀V₁, hZ₀V₂⟩
  let U₀ : Set (Matrix (Fin r) (Fin s) ℂ) := Metric.ball Z₀ δ_U₀
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have hU₀_conn : IsConnected U₀ :=
    (convex_ball Z₀ δ_U₀).isConnected (Metric.nonempty_ball.mpr hδ_U₀_pos)
  have hZ₀U₀ : Z₀ ∈ U₀ := Metric.mem_ball_self hδ_U₀_pos
  have hU₀_sub : U₀ ⊆ U := fun _ hZ ↦
    (hV_sub (Set.mk_mem_prod (hball_U₀ hZ).1 (hball_U₀ hZ).2)).1
  let ℳ : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r) (Fin s) ℂ →
      (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :=
    fun Z W ↦ ℳ_coord (doubleDefiningFn r s (Z, Wᴴ)) (doubleKernelProj hZ₀ ((Z, Wᴴ) - p₀))
  let D_pair : Set (Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ) :=
    U₀ ×ˢ ((fun M : Matrix (Fin r) (Fin s) ℂ ↦ M.map star) ⁻¹' U₀)
  have hℳ_diff : ∀ K : Matrix (Fin r) (Fin r) ℂ,
      DifferentiableOn ℂ (fun p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ ↦
        ℳ p.1 (p.2.map star) K) D_pair := by
    intro K
    let H := Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ
    let conjMap : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r) (Fin s) ℂ := fun M ↦ M.map star
    have hconj_cont : Continuous conjMap :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_star.comp ((continuous_apply j).comp (continuous_apply i))
    have hD_open : IsOpen D_pair := hU₀_open.prod (hU₀_open.preimage hconj_cont)
    let pairToDouble : H →L[ℂ] E :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ (p.1, p.2ᵀ)
          map_add' := fun p q ↦ Prod.ext rfl (Matrix.transpose_add p.2 q.2)
          map_smul' := fun c p ↦ Prod.ext rfl (Matrix.transpose_smul c p.2) }
    have hpair_eq : ∀ p : H, (p.1, (p.2.map star)ᴴ) = pairToDouble p := fun p ↦ by
      apply Prod.ext
      · rfl
      · ext i j
        simp [pairToDouble, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hD_mem : ∀ p ∈ D_pair, doubleCoordMap hZ₀ (pairToDouble p) ∈ ball_final := fun p hp ↦ by
      rw [← hpair_eq p]
      exact (hV_sub (Set.mk_mem_prod (hball_U₀ hp.1).1 (hball_U₀ hp.2).2)).2.2
    refine differentiableOn_matrix_of_entries fun i j ↦ ?_
    have heq_on : EqOn (fun p : H ↦ ℳ p.1 (p.2.map star) K i j)
        (fun p : H ↦ ∫ t in (0 : ℝ)..1,
          ((fderiv ℂ G_hat ((t : ℂ) • doubleDefiningFn r s (pairToDouble p),
            doubleKernelProj hZ₀ (pairToDouble p - p₀))).comp
            (ContinuousLinearMap.inl ℂ (Matrix (Fin r) (Fin r) ℂ) (doubleKernel r s Z₀)))
            K i j) D_pair := fun p hp ↦ by
      dsimp only [ℳ, ℳ_coord]
      have hmem_p : (doubleDefiningFn r s (pairToDouble p),
          doubleKernelProj hZ₀ (pairToDouble p - p₀)) ∈ ball_final := hD_mem p hp
      rw [hpair_eq p, dite_eq_left_of_eq_true (eq_true hmem_p)]
      rfl
    refine DifferentiableOn.congr ?_ heq_on
    exact differentiableOn_parametric_D1_integral Z₀ hGhat_cd hD_open pairToDouble
      (doubleKernelProj hZ₀) (fun t ht p hp ↦ hcurve_maps (hD_mem p hp) t ht) K i j
  refine ⟨U₀, ℳ, hU₀_open, hU₀_conn, hZ₀U₀, hU₀_sub, ?_, hℳ_diff, ?_⟩
  · intro Z hZ W hW
    have hZW_pair : (Z, W) ∈ W_pair := hV_sub (Set.mk_mem_prod (hball_U₀ hZ).1 (hball_U₀ hW).2)
    have hZW_src : (Z, Wᴴ) ∈ Θ.source := hZW_pair.2.1
    have hΦ_mem : doubleCoordMap hZ₀ (Z, Wᴴ) ∈ ball_final := hZW_pair.2.2
    have hleft : Θ.symm (doubleCoordMap hZ₀ (Z, Wᴴ)) = (Z, Wᴴ) := by
      rw [← hΘ_eq]
      exact Θ.left_inv hZW_src
    calc ℳ Z W (1 - Z * Wᴴ)
        = ℳ_coord (doubleDefiningFn r s (Z, Wᴴ)) (doubleKernelProj hZ₀ ((Z, Wᴴ) - p₀))
            (doubleDefiningFn r s (Z, Wᴴ)) := rfl
      _ = G_hat (doubleCoordMap hZ₀ (Z, Wᴴ)) := hℳ_ftc hΦ_mem
      _ = G_pol (Θ.symm (doubleCoordMap hZ₀ (Z, Wᴴ))) := rfl
      _ = G_pol (Z, Wᴴ) := by rw [hleft]
      _ = 1 - F Z * (F W)ᴴ := by
            change 1 - F Z * (F Wᴴᴴ)ᴴ = 1 - F Z * (F W)ᴴ
            rw [conjTranspose_conjTranspose]
  · intro K
    let diagMap : Matrix (Fin r) (Fin s) ℂ →
        Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ := fun Z ↦ (Z, Z.map star)
    have hdiag_cont : Continuous diagMap :=
      continuous_id.prodMk (continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_star.comp ((continuous_apply j).comp (continuous_apply i)))
    have hdiag_maps : Set.MapsTo diagMap U₀ D_pair := fun Z hZ ↦ by
      refine ⟨hZ, ?_⟩
      change (Z.map star).map star ∈ U₀
      have hss : (Z.map star).map star = Z := by ext i j; simp
      rwa [hss]
    have heq_diag : EqOn (fun Z ↦ ℳ Z Z K)
        (fun Z ↦ (fun p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ ↦
          ℳ p.1 (p.2.map star) K) (diagMap Z)) U₀ := fun Z _ ↦ by
      have hss : (Z.map star).map star = Z := by ext i j; simp
      simp only [diagMap, hss]
    exact ((hℳ_diff K).continuousOn.comp hdiag_cont.continuousOn hdiag_maps).congr heq_diag

end PolarizedFactorization

end Papers.arxiv_2609_06348

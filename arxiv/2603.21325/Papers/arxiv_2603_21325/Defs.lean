module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# Calogero--Coulomb Model and Exchange (Dunkl) Operators

Core configuration domain, `SmoothMap`-backed smooth function carrier `RegFun`, and Dunkl and
Calogero--Coulomb operators from Section 2.1 of `arXiv:2603.21325v2`.
-/

namespace Papers.arxiv_2603_21325
public section
open scoped ContDiff RealInnerProductSpace Topology

/-- Punctured regular configuration space removing `0` and all hyperplanes `x_i = x_j` (`i ≠ j`). -/
def regDomain (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x ≠ 0 ∧ ∀ i j : Fin N, i ≠ j → x i ≠ x j}
theorem regDomain_def (N : ℕ) :
    regDomain N = {x : EuclideanSpace ℝ (Fin N) | x ≠ 0 ∧ ∀ i j : Fin N, i ≠ j → x i ≠ x j} := by
  rw [regDomain]
@[simp] theorem mem_regDomain_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ regDomain N ↔ x ≠ 0 ∧ ∀ i j : Fin N, i ≠ j → x i ≠ x j := by rw [regDomain_def]; rfl

theorem isOpen_regDomain (N : ℕ) : IsOpen (regDomain N) := by
  rw [regDomain_def]
  have heq : {x : EuclideanSpace ℝ (Fin N) | ∀ i j : Fin N, i ≠ j → x i ≠ x j} =
      ⋂ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        (EuclideanSpace.proj p.1 - EuclideanSpace.proj p.2 :
          EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ⁻¹' {y : ℝ | y ≠ 0} := by ext x; simp [sub_ne_zero]
  exact isOpen_ne.inter <| heq ▸
    isOpen_biInter_finset fun _ _ ↦ isOpen_ne.preimage (ContinuousLinearMap.continuous _)

/-- Punctured regular configuration space packaged as an open subset. -/
@[expose] def regDomainOpens (N : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨regDomain N, isOpen_regDomain N⟩
@[simp] theorem mem_regDomainOpens_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ regDomainOpens N ↔ x ∈ regDomain N := Iff.rfl

/-- Coordinate permutation linear isometry on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def permVec {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
theorem permVec_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permVec σ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ := by rw [permVec]
@[simp] theorem permVec_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (k : Fin N) : permVec σ x k = x (σ.symm k) := by
  rw [permVec, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
theorem mem_regDomain_permVec {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N)
    (σ : Equiv.Perm (Fin N)) : permVec σ x ∈ regDomain N := by
  rw [mem_regDomain_iff] at hx ⊢
  refine ⟨fun h0 ↦ hx.1 ((permVec σ).injective (by simp [h0])), fun a b hab ↦ ?_⟩
  simpa only [permVec_apply] using hx.2 _ _ (σ.symm.injective.ne hab)

/-- Coordinate transposition `s_{ij}` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def swapVec {N : ℕ} (i j : Fin N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := permVec (Equiv.swap i j)
theorem swapVec_def {N : ℕ} (i j : Fin N) :
    swapVec (N := N) i j = permVec (Equiv.swap i j) := by rw [swapVec]

/-- Smooth `ℂ`-valued functions on `regDomainOpens N`. -/
abbrev RegFun (N : ℕ) := SmoothMap (regDomainOpens N) ℂ
/-- Constructor restricting any `C^∞` function on `regDomain N` to `RegFun N`. -/
noncomputable abbrev mkRegFun {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : ContDiffOn ℝ ∞ F (regDomain N)) : RegFun N := SmoothMap.ofContDiffOn F hF
/-- `ℂ`-linear operators on smooth functions on `regDomainOpens N`. -/
abbrev Op (N : ℕ) := Module.End ℂ (RegFun N)

/-- Commutator `[A, B] = A * B - B * A` of operators in `Op N`. -/
noncomputable def commOp {N : ℕ} (A B : Op N) : Op N := A * B - B * A
theorem commOp_def {N : ℕ} (A B : Op N) : commOp A B = A * B - B * A := by rw [commOp]

/-- Anticommutator `{A, B} = A * B + B * A` of operators in `Op N`. -/
noncomputable def anticommOp {N : ℕ} (A B : Op N) : Op N := A * B + B * A
theorem anticommOp_def {N : ℕ} (A B : Op N) : anticommOp A B = A * B + B * A := by rw [anticommOp]

/-- Multiplication operator by a fixed `g : RegFun N`. -/
noncomputable def mulRegOp {N : ℕ} (g : RegFun N) : Op N :=
  (SmoothMap.mulLeftCLM (F := ℂ) g).toLinearMap
theorem mulRegOp_def {N : ℕ} (g : RegFun N) :
    mulRegOp g = (SmoothMap.mulLeftCLM (F := ℂ) g).toLinearMap := by rw [mulRegOp]

/-- Coordinate multiplication operator `x_i`. -/
noncomputable def coordOp {N : ℕ} (i : Fin N) : Op N :=
  mulRegOp (mkRegFun (fun x ↦ (x i : ℂ))
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.contDiffOn)
theorem coordOp_def {N : ℕ} (i : Fin N) :
    coordOp i = mulRegOp (mkRegFun (fun x ↦ (x i : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.contDiffOn) := by rw [coordOp]

/-- Radial coordinate `r = ‖x‖` as a smooth function on `regDomainOpens N`. -/
noncomputable def radFun (N : ℕ) : RegFun N :=
  mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦ (‖x‖ : ℂ))
    (Complex.ofRealCLM.contDiff.contDiffOn.comp (contDiffOn_id.norm ℝ fun _ hx ↦ hx.1)
      (Set.mapsTo_univ _ _))
theorem radFun_def (N : ℕ) (x : regDomainOpens N) : radFun N x = (‖x.1‖ : ℂ) := by
  rw [radFun]; exact SmoothMap.ofContDiffOn_apply _ _ x

/-- Real power `r ^ α = ‖x‖ ^ α` as a smooth function on `regDomainOpens N`. -/
noncomputable def radPowFun (N : ℕ) (α : ℝ) : RegFun N :=
  mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦ ((‖x‖ ^ α : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.contDiffOn.comp
      (fun x hx ↦ ((Real.contDiffAt_rpow_const_of_ne (norm_pos_iff.mpr hx.1).ne').comp x
        (contDiffAt_norm ℝ hx.1)).contDiffWithinAt) (Set.mapsTo_univ _ _))
theorem radPowFun_def (N : ℕ) (α : ℝ) (x : regDomainOpens N) :
    radPowFun N α x = ((‖x.1‖ ^ α : ℝ) : ℂ) := by
  rw [radPowFun]; exact SmoothMap.ofContDiffOn_apply _ _ x

/-- Multiplication by the radial coordinate `r = ‖x‖`. -/
noncomputable def radOp (N : ℕ) : Op N := mulRegOp (radFun N)
theorem radOp_def (N : ℕ) : radOp N = mulRegOp (radFun N) := by rw [radOp]
/-- Multiplication by the inverse radial coordinate `r⁻¹`. -/
noncomputable def radInvOp (N : ℕ) : Op N := mulRegOp (radPowFun N (-1))
theorem radInvOp_def (N : ℕ) : radInvOp N = mulRegOp (radPowFun N (-1)) := by rw [radInvOp]
/-- Multiplication by the radial power `r ^ α`. -/
noncomputable def radPowOp (N : ℕ) (α : ℝ) : Op N := mulRegOp (radPowFun N α)
theorem radPowOp_def (N : ℕ) (α : ℝ) : radPowOp N α = mulRegOp (radPowFun N α) := by rw [radPowOp]

/-- Inverse coordinate difference `(x_i - x_j)⁻¹` on `regDomainOpens N` (zero if `i = j`). -/
noncomputable def invDiffFun (N : ℕ) (i j : Fin N) : RegFun N :=
  if hij : i = j then 0
  else
    mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦ ((x i - x j : ℝ) : ℂ)⁻¹)
      (((Complex.ofRealCLM.comp (EuclideanSpace.proj i - EuclideanSpace.proj j :
        EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)).contDiff.contDiffOn (s := regDomain N)).inv
          fun _ hx ↦ Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hx.2 i j hij)))
theorem invDiffFun_def (N : ℕ) (i j : Fin N) (x : regDomainOpens N) :
    invDiffFun N i j x = if i = j then 0 else ((x.1 i - x.1 j : ℝ) : ℂ)⁻¹ := by
  rw [invDiffFun]; split_ifs; exacts [rfl, SmoothMap.ofContDiffOn_apply _ _ x]

/-- Multiplication operator by `(x_i - x_j)⁻¹`. -/
noncomputable def invDiffOp {N : ℕ} (i j : Fin N) : Op N := mulRegOp (invDiffFun N i j)
theorem invDiffOp_def {N : ℕ} (i j : Fin N) :
    invDiffOp (N := N) i j = mulRegOp (invDiffFun N i j) := by rw [invDiffOp]

/-- Permutation operator `σ` acting on `RegFun N` by `(σ f)(x) = f(σ⁻¹ x)`. -/
noncomputable def permOp {N : ℕ} (σ : Equiv.Perm (Fin N)) : Op N :=
  (SmoothMap.compCLM ℂ (permVec σ⁻¹)
    (permVec σ⁻¹).toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn
    (fun _ hx ↦ mem_regDomain_permVec hx σ⁻¹)).toLinearMap
theorem permOp_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permOp σ = (SmoothMap.compCLM ℂ (permVec σ⁻¹)
      (permVec σ⁻¹).toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn
      (fun _ hx ↦ mem_regDomain_permVec hx σ⁻¹)).toLinearMap := by rw [permOp]

/-- Particle-exchange transposition operator `s_{ij}` acting on `RegFun N`. -/
noncomputable def swapOp {N : ℕ} (i j : Fin N) : Op N := permOp (Equiv.swap i j)
theorem swapOp_def {N : ℕ} (i j : Fin N) : swapOp (N := N) i j = permOp (Equiv.swap i j) := by
  rw [swapOp]

/-- Partial derivative operator `∂_i` on `RegFun N`. -/
noncomputable def pderivOp {N : ℕ} (i : Fin N) : Op N :=
  (SmoothMap.partialDerivCLM (Ω := regDomainOpens N) (F := ℂ) ℂ i).toLinearMap
theorem pderivOp_def {N : ℕ} (i : Fin N) :
    pderivOp (N := N) i =
      (SmoothMap.partialDerivCLM (Ω := regDomainOpens N) (F := ℂ) ℂ i).toLinearMap := by
  rw [pderivOp]

/-- Exchange (Dunkl) covariant derivative `∇_i`. -/
noncomputable def dunklOp {N : ℕ} (g : ℝ) (i : Fin N) : Op N :=
  pderivOp i - (g : ℂ) • ∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j
theorem dunklOp_def {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklOp g i = pderivOp i - (g : ℂ) • ∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j :=
  by rw [dunklOp]

/-- Exchange (Dunkl) momentum operator `π_i = -i ∇_i`. -/
noncomputable def dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) : Op N := (-Complex.I) • dunklOp g i
theorem dunklMomOp_def {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklMomOp g i = (-Complex.I) • dunklOp g i := by rw [dunklMomOp]

/-- Squared Dunkl momentum `π^2 = ∑_i π_i^2 = -∑_i ∇_i^2`. -/
noncomputable def momSqOp (N : ℕ) (g : ℝ) : Op N := ∑ i : Fin N, dunklMomOp g i * dunklMomOp g i
theorem momSqOp_def (N : ℕ) (g : ℝ) :
    momSqOp N g = ∑ i : Fin N, dunklMomOp g i * dunklMomOp g i := by rw [momSqOp]

/-- Standard Euclidean Laplacian `Δ = ∑_i ∂_i^2`. -/
noncomputable def laplacianOp (N : ℕ) : Op N := ∑ i : Fin N, pderivOp i * pderivOp i
theorem laplacianOp_def (N : ℕ) : laplacianOp N = ∑ i : Fin N, pderivOp i * pderivOp i := by
  rw [laplacianOp]

/-- Squared canonical momentum `p^2 = -Δ = ∑_i (-i ∂_i)^2`. -/
noncomputable def stdMomSqOp (N : ℕ) : Op N :=
  ∑ i : Fin N, ((-Complex.I) • pderivOp i) * ((-Complex.I) • pderivOp i)
theorem stdMomSqOp_def (N : ℕ) :
    stdMomSqOp N = ∑ i : Fin N, ((-Complex.I) • pderivOp i) * ((-Complex.I) • pderivOp i) := by
  rw [stdMomSqOp]

/-- Symmetric-group exchange matrix `S_{ij}`. -/
noncomputable def exchangeMatOp {N : ℕ} (g : ℝ) (i j : Fin N) : Op N :=
  if i = j then 1 + (g : ℂ) • ∑ k ∈ Finset.univ.erase i, swapOp i k else (-g : ℂ) • swapOp i j
theorem exchangeMatOp_def {N : ℕ} (g : ℝ) (i j : Fin N) :
    exchangeMatOp g i j =
      if i = j then 1 + (g : ℂ) • ∑ k ∈ Finset.univ.erase i, swapOp i k
      else (-g : ℂ) • swapOp i j := by rw [exchangeMatOp]

/-- Rescaled permutation-group invariant `S = -g ∑_{i<j} s_{ij}`. -/
noncomputable def exchangeSumOp (N : ℕ) (g : ℝ) : Op N :=
  (-g : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), swapOp i j
theorem exchangeSumOp_def (N : ℕ) (g : ℝ) :
    exchangeSumOp N g =
      (-g : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), swapOp i j := by
  rw [exchangeSumOp]

/-- Euler radial operator `r ∂_r = ∑_i x_i ∂_i`. -/
noncomputable def eulerOp (N : ℕ) : Op N := ∑ i : Fin N, coordOp i * pderivOp i
theorem eulerOp_def (N : ℕ) : eulerOp N = ∑ i : Fin N, coordOp i * pderivOp i := by rw [eulerOp]

/-- Radial momentum operator `p_r = -i (r⁻¹ (r ∂_r) + ((N-1)/2) r⁻¹)`. -/
noncomputable def radMomOp (N : ℕ) : Op N :=
  (-Complex.I) • (radInvOp N * eulerOp N + (((N : ℂ) - 1) / 2) • radInvOp N)
theorem radMomOp_def (N : ℕ) :
    radMomOp N = (-Complex.I) • (radInvOp N * eulerOp N + (((N : ℂ) - 1) / 2) • radInvOp N) := by
  rw [radMomOp]

/-- Exchange Calogero--Coulomb Hamiltonian `H_γ = π^2 / 2 - γ / r`. -/
noncomputable def coulombHam (N : ℕ) (g γ : ℝ) : Op N :=
  (1 / 2 : ℂ) • momSqOp N g - (γ : ℂ) • radInvOp N
theorem coulombHam_def (N : ℕ) (g γ : ℝ) :
    coulombHam N g γ = (1 / 2 : ℂ) • momSqOp N g - (γ : ℂ) • radInvOp N := by rw [coulombHam]

/-- Standard Calogero--Coulomb Hamiltonian `\tilde H_γ` for bosons/fermions (`σSign = ±1`). -/
noncomputable def stdCoulombHam (N : ℕ) (g γ : ℝ) (σSign : ℂ) : Op N :=
  (1 / 2 : ℂ) • stdMomSqOp N +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      ((g : ℂ) * ((g : ℂ) - σSign)) • (invDiffOp i j * invDiffOp i j) - (γ : ℂ) • radInvOp N
theorem stdCoulombHam_def (N : ℕ) (g γ : ℝ) (σSign : ℂ) :
    stdCoulombHam N g γ σSign = (1 / 2 : ℂ) • stdMomSqOp N +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        ((g : ℂ) * ((g : ℂ) - σSign)) • (invDiffOp i j * invDiffOp i j) -
      (γ : ℂ) • radInvOp N := by rw [stdCoulombHam]

end
end Papers.arxiv_2603_21325

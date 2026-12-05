module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges
   to mathlib4, and Chain-Level d^2=0", arXiv:2605.01028 (v1), https://arxiv.org/abs/2605.01028v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Basic
public import Papers.arxiv_2605_01028.BoxForms
public import Papers.arxiv_2605_01028.Bridge

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Smooth Singular Cubes, True Pullback, and Singular Stokes' Theorem

Formalizes globally $C^\infty$ singular cubes $\sigma : \mathbb{R}^n \to \mathbb{R}^m$, their
bridge to `TauCeti.SingularCube`, face inclusions and singular faces with the cubical face-of-face
identities, true differential-form pullback via the Fréchet derivative, form integration over
singular cubes, naturality under the exterior derivative (`pullback_extDeriv`), the face matching
identity (`face_matching`), and Stokes' theorem for smooth singular cubes (`singularStokes`).

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **Smooth singular cubes and `TauCeti` bridge**:
  `Papers.arxiv_2605_01028.SmoothSingularCube`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.ext`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.continuous`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.differentiable`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.differentiableAt`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.comp`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.toTauCetiSingularCube`,
  `Papers.arxiv_2605_01028.SmoothSingularCube.toTauCetiSingularCube_face`.
- **Face inclusions and singular faces**:
  `Papers.arxiv_2605_01028.faceInclusion`,
  `Papers.arxiv_2605_01028.faceInclusion_def`,
  `Papers.arxiv_2605_01028.faceInclusion_apply`,
  `Papers.arxiv_2605_01028.faceInclusion_apply_same`,
  `Papers.arxiv_2605_01028.faceInclusion_apply_lt`,
  `Papers.arxiv_2605_01028.faceInclusion_apply_gt`,
  `Papers.arxiv_2605_01028.faceInclusion_contDiff`,
  `Papers.arxiv_2605_01028.faceInclusion_differentiableAt`,
  `Papers.arxiv_2605_01028.fderiv_faceInclusion_single`,
  `Papers.arxiv_2605_01028.singularFace`,
  `Papers.arxiv_2605_01028.singularFace_def`,
  `Papers.arxiv_2605_01028.singularFace_apply`,
  `Papers.arxiv_2605_01028.singularFace_singularFace`,
  `Papers.arxiv_2605_01028.singularFace_comp`.
- **True pullback and integration**:
  `Papers.arxiv_2605_01028.pullbackForm`,
  `Papers.arxiv_2605_01028.pullbackForm_def`,
  `Papers.arxiv_2605_01028.pullbackForm_apply`,
  `Papers.arxiv_2605_01028.pullbackForm_continuous`,
  `Papers.arxiv_2605_01028.pullbackForm_contDiff`,
  `Papers.arxiv_2605_01028.pullbackForm_differentiableAt`,
  `Papers.arxiv_2605_01028.pullbackForm_add`,
  `Papers.arxiv_2605_01028.pullbackForm_smul`,
  `Papers.arxiv_2605_01028.pullbackForm_neg`,
  `Papers.arxiv_2605_01028.pullbackForm_zero`,
  `Papers.arxiv_2605_01028.pullbackForm_comp`,
  `Papers.arxiv_2605_01028.integrateForm`,
  `Papers.arxiv_2605_01028.integrateForm_def`,
  `Papers.arxiv_2605_01028.integrateForm_add`,
  `Papers.arxiv_2605_01028.integrateForm_smul`,
  `Papers.arxiv_2605_01028.integrateForm_neg`,
  `Papers.arxiv_2605_01028.integrateForm_zero`.
- **Naturality, face matching, and singular Stokes' theorem**:
  `Papers.arxiv_2605_01028.pullback_extDeriv`,
  `Papers.arxiv_2605_01028.toCoordNForm_pullback_isSmooth`,
  `Papers.arxiv_2605_01028.face_matching`,
  `Papers.arxiv_2605_01028.singularStokes`.

## Source correspondence

Covers Sections 2.1–2.4 and the face-of-face identity
`singularFace_comp` in Section 10.2 of `main.tex`
(`arXiv:2605.01028v1`):
- Section 2.1: `SmoothSingularCube`, `faceInclusion`, `singularFace`.
- Section 2.2: `pullbackForm`, `integrateForm`.
- Section 2.3: `pullback_extDeriv`, `toCoordNForm_pullback_isSmooth`, `face_matching`.
- Section 2.4: `singularStokes`.
- Section 10.2: `singularFace_comp` (together with `singularFace_singularFace`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01028

open scoped ContDiff

/-! ### 1. Smooth Singular Cubes and `TauCeti` Bridge (Section 2.1) -/

/-- A globally $C^\infty$ singular $n$-cube $\sigma : \mathbb{R}^n \to \mathbb{R}^m$, integrated
over the unit cube $[0, 1]^n$. -/
@[ext]
structure SmoothSingularCube (n m : ℕ) where
  /-- Underlying globally smooth map $\mathbb{R}^n \to \mathbb{R}^m$. -/
  toFun : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Global $C^\infty$ smoothness of `toFun`. -/
  smooth : ContDiff ℝ ∞ toFun

/-- Every smooth singular cube is continuous. -/
theorem SmoothSingularCube.continuous {n m : ℕ} (sigma : SmoothSingularCube n m) :
    Continuous sigma.toFun :=
  sigma.smooth.continuous

/-- Every smooth singular cube is differentiable everywhere. -/
theorem SmoothSingularCube.differentiable {n m : ℕ} (sigma : SmoothSingularCube n m) :
    Differentiable ℝ sigma.toFun :=
  sigma.smooth.differentiable (by simp)

/-- Every smooth singular cube is differentiable at every point. -/
theorem SmoothSingularCube.differentiableAt {n m : ℕ} (sigma : SmoothSingularCube n m)
    (x : Fin n → ℝ) :
    DifferentiableAt ℝ sigma.toFun x :=
  sigma.differentiable x

/-- Composition of two smooth singular cubes. -/
def SmoothSingularCube.comp {d p m : ℕ} (sigma : SmoothSingularCube p m)
    (tau : SmoothSingularCube d p) : SmoothSingularCube d m where
  toFun := sigma.toFun ∘ tau.toFun
  smooth := sigma.smooth.comp tau.smooth

/-- Definitional unfolding of `SmoothSingularCube.comp`. -/
theorem SmoothSingularCube.comp_def {d p m : ℕ} (sigma : SmoothSingularCube p m)
    (tau : SmoothSingularCube d p) :
    sigma.comp tau = ⟨sigma.toFun ∘ tau.toFun, sigma.smooth.comp tau.smooth⟩ := by
  rfl

/-- Evaluation of a composition of smooth singular cubes. -/
@[simp]
theorem SmoothSingularCube.comp_apply {d p m : ℕ} (sigma : SmoothSingularCube p m)
    (tau : SmoothSingularCube d p) (x : Fin d → ℝ) :
    (sigma.comp tau).toFun x = sigma.toFun (tau.toFun x) := by
  rfl

/-- Restrict a smooth singular cube $\mathbb{R}^n \to \mathbb{R}^m$ to $[0, 1]^n$, producing a
canonical `TauCeti.SingularCube (Fin m → ℝ) n`. -/
def SmoothSingularCube.toTauCetiSingularCube {n m : ℕ} (sigma : SmoothSingularCube n m) :
    TauCeti.SingularCube (Fin m → ℝ) n :=
  ⟨fun t ↦ sigma.toFun (fun i ↦ (t i : ℝ)),
    sigma.continuous.comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩

/-- Definitional unfolding of `SmoothSingularCube.toTauCetiSingularCube`. -/
theorem SmoothSingularCube.toTauCetiSingularCube_def {n m : ℕ} (sigma : SmoothSingularCube n m) :
    sigma.toTauCetiSingularCube =
      ⟨fun t ↦ sigma.toFun (fun i ↦ (t i : ℝ)),
        sigma.continuous.comp
          (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩ := by
  rfl

/-- Evaluation of the `TauCeti.SingularCube` associated to a smooth singular cube. -/
@[simp]
theorem SmoothSingularCube.toTauCetiSingularCube_apply {n m : ℕ} (sigma : SmoothSingularCube n m)
    (t : Fin n → unitInterval) :
    sigma.toTauCetiSingularCube t = sigma.toFun (fun i ↦ (t i : ℝ)) := by
  rfl

/-! ### 2. Face Inclusions and Singular Faces (Sections 2.1 and 10.2) -/

/-- The face inclusion $\iota_{i, \varepsilon} : \mathbb{R}^n \to \mathbb{R}^{n+1}$ inserting the
constant $\varepsilon$ at coordinate $i$. -/
def faceInclusion {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth i eps t

/-- Definitional unfolding of `faceInclusion`. -/
theorem faceInclusion_def {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ) :
    faceInclusion i eps t = Fin.insertNth i eps t := by
  rfl

/-- Evaluation of `faceInclusion`. -/
@[simp]
theorem faceInclusion_apply {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ) :
    faceInclusion i eps t = Fin.insertNth i eps t := by
  rfl

/-- At coordinate $i$, `faceInclusion i eps t` equals `eps`. -/
theorem faceInclusion_apply_same {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ) :
    faceInclusion i eps t i = eps := by
  rw [faceInclusion_apply]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i eps t

/-- For coordinates $j < i$, `faceInclusion i eps t j` equals `t j` (with `j` cast to `Fin n`). -/
theorem faceInclusion_apply_lt {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ)
    {j : Fin (n + 1)} (hj : j < i) :
    faceInclusion i eps t j = t (j.castPred (Fin.ne_last_of_lt hj)) := by
  rw [faceInclusion_apply, Fin.insertNth_apply_below (α := fun _ ↦ ℝ) hj eps t]
  simp

/-- For coordinates $j > i$, `faceInclusion i eps t j` equals `t (j - 1)`. -/
theorem faceInclusion_apply_gt {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ)
    {j : Fin (n + 1)} (hj : i < j) :
    faceInclusion i eps t j = t (j.pred (Fin.ne_zero_of_lt hj)) := by
  rw [faceInclusion_apply, Fin.insertNth_apply_above (α := fun _ ↦ ℝ) hj eps t]
  simp

/-- Linear part $v \mapsto \mathrm{insertNth}\; i\; 0\; v$ of `faceInclusion i eps`, bundled as a
continuous linear map. -/
private noncomputable def insertZeroCLM {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Fin.insertNth (α := fun _ ↦ ℝ) i 0
      map_add' := fun u v ↦ by
        ext j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp
      map_smul' := fun c u ↦ by
        ext j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp }

private theorem faceInclusion_eq_affine {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) :
    faceInclusion i eps =
      fun t ↦ insertZeroCLM i t + Fin.insertNth (α := fun _ ↦ ℝ) i eps 0 := by
  ext t j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp [insertZeroCLM]
  · simp [insertZeroCLM]

/-- Every face inclusion is globally $C^\infty$. -/
theorem faceInclusion_contDiff {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) :
    ContDiff ℝ ∞ (faceInclusion i eps) := by
  rw [faceInclusion_eq_affine]
  exact (insertZeroCLM i).contDiff.add contDiff_const

/-- Every face inclusion is differentiable at every point. -/
theorem faceInclusion_differentiableAt {n : ℕ} (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ) :
    DifferentiableAt ℝ (faceInclusion i eps) t :=
  (faceInclusion_contDiff i eps).differentiable (by simp) t

/-- The Fréchet derivative of `faceInclusion i eps` sends the $k$-th standard basis vector
$e_k \in \mathbb{R}^n$ to $e_{\mathrm{succAbove}(i, k)} \in \mathbb{R}^{n+1}$. -/
theorem fderiv_faceInclusion_single {n : ℕ} (i : Fin (n + 1)) (eps : ℝ)
    (t : Fin n → ℝ) (k : Fin n) :
    fderiv ℝ (faceInclusion i eps) t (Pi.single k 1) = Pi.single (i.succAbove k) 1 := by
  have hd : HasFDerivAt (faceInclusion i eps) (insertZeroCLM i) t := by
    rw [faceInclusion_eq_affine]
    exact (insertZeroCLM i).hasFDerivAt.add_const (Fin.insertNth (α := fun _ ↦ ℝ) i eps 0)
  rw [hd.fderiv]
  change Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) (Pi.single k 1) = Pi.single (i.succAbove k) 1
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩
  · simp [(Fin.succAbove_ne j k).symm]
  · simp [Pi.single_apply, (Fin.succAbove_right_injective (p := i)).eq_iff]

/-- The $i$-th singular face $\sigma \circ \iota_{i, \varepsilon}$ of a smooth singular
$(n+1)$-cube $\sigma$ at parameter $\varepsilon$. -/
def singularFace {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (i : Fin (n + 1)) (eps : ℝ) : SmoothSingularCube n m where
  toFun := sigma.toFun ∘ faceInclusion i eps
  smooth := sigma.smooth.comp (faceInclusion_contDiff i eps)

/-- Definitional unfolding of `singularFace`. -/
theorem singularFace_def {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (i : Fin (n + 1)) (eps : ℝ) :
    singularFace sigma i eps =
      ⟨sigma.toFun ∘ faceInclusion i eps, sigma.smooth.comp (faceInclusion_contDiff i eps)⟩ := by
  rfl

/-- Evaluation of `singularFace`. -/
@[simp]
theorem singularFace_apply {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (i : Fin (n + 1)) (eps : ℝ) (t : Fin n → ℝ) :
    (singularFace sigma i eps).toFun t = sigma.toFun (faceInclusion i eps t) := by
  rfl

/-- The `TauCeti.SingularCube` bridge commutes with taking faces at parameters in $[0, 1]$. -/
theorem SmoothSingularCube.toTauCetiSingularCube_face {n m : ℕ}
    (sigma : SmoothSingularCube (n + 1) m) (i : Fin (n + 1)) (eps : unitInterval) :
    (singularFace sigma i (eps : ℝ)).toTauCetiSingularCube =
      TauCeti.SingularCube.face i eps sigma.toTauCetiSingularCube := by
  ext t
  simp only [toTauCetiSingularCube_apply, singularFace_apply, TauCeti.SingularCube.face_apply]
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp

/-- General cubical face-of-face identity for smooth singular cubes via `Fin.succAbove` and
`Fin.predAbove`. -/
theorem singularFace_singularFace {n m : ℕ} (sigma : SmoothSingularCube (n + 2) m)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (eps delta : ℝ) :
    singularFace (singularFace sigma i eps) j delta =
      singularFace (singularFace sigma (i.succAbove j) delta) (j.predAbove i) eps := by
  ext t
  simp only [singularFace_apply, faceInclusion_apply]
  rw [Fin.insertNth_insertNth]

/-- Face-of-face identity for smooth singular cubes when $i \le j$:
$\mathrm{face}_j(\delta, \mathrm{face}_i(\varepsilon, \sigma)) =
\mathrm{face}_i(\varepsilon, \mathrm{face}_{j+1}(\delta, \sigma))$. -/
theorem singularFace_comp {n m : ℕ} (sigma : SmoothSingularCube (n + 2) m)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : (i : ℕ) ≤ (j : ℕ)) (eps delta : ℝ) :
    singularFace (singularFace sigma i eps) j delta =
      singularFace (singularFace sigma j.succ delta)
        ⟨i.val, lt_of_le_of_lt hij j.isLt⟩ eps := by
  rw [singularFace_singularFace]
  have h1 : i.succAbove j = j.succ := by
    ext
    simp [Fin.succAbove, Fin.lt_def, Nat.not_lt.mpr hij]
  have h2 : j.predAbove i = ⟨i.val, lt_of_le_of_lt hij j.isLt⟩ := by
    ext
    rw [Fin.predAbove_of_le_castSucc j i (Fin.le_def.mpr hij)]
    simp
  rw [h1, h2]

/-! ### 3. True Pullback via Fréchet Derivative and Integration (Section 2.2) -/

/-- True differential-form pullback $\sigma^* \omega$ of a $k$-form $\omega$ on $\mathbb{R}^m$
along a smooth singular $d$-cube $\sigma : \mathbb{R}^d \to \mathbb{R}^m$, defined via the Fréchet
derivative $D\sigma(x)$. -/
noncomputable def pullbackForm {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  fun x ↦ (omega (sigma.toFun x)).compContinuousLinearMap (fderiv ℝ sigma.toFun x)

/-- Definitional unfolding of `pullbackForm`. -/
theorem pullbackForm_def {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    pullbackForm sigma omega =
      fun x ↦ (omega (sigma.toFun x)).compContinuousLinearMap (fderiv ℝ sigma.toFun x) := by
  rfl

/-- Pointwise evaluation of `pullbackForm`. -/
@[simp]
theorem pullbackForm_apply {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (x : Fin d → ℝ) :
    pullbackForm sigma omega x =
      (omega (sigma.toFun x)).compContinuousLinearMap (fderiv ℝ sigma.toFun x) := by
  rfl

/-- Pulling back a continuous $k$-form along a smooth singular cube yields a continuous
$k$-form. -/
theorem pullbackForm_continuous {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (homega : Continuous omega) :
    Continuous (pullbackForm sigma omega) := by
  have h1 :
      Continuous (fun x ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM
        (ι := Fin k) (F := ℝ) (fderiv ℝ sigma.toFun x)) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      (sigma.smooth.continuous_fderiv (by simp))
  have hfn :
      pullbackForm sigma omega = fun x ↦
        ContinuousAlternatingMap.compContinuousLinearMapCLM
          (ι := Fin k) (F := ℝ) (fderiv ℝ sigma.toFun x) (omega (sigma.toFun x)) := by
    rfl
  rw [hfn]
  exact h1.clm_apply (homega.comp sigma.continuous)

/-- Pulling back a globally $C^\infty$ $k$-form along a smooth singular cube yields a globally
$C^\infty$ $k$-form. -/
theorem pullbackForm_contDiff {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega) :
    ContDiff ℝ ∞ (pullbackForm sigma omega) := by
  have h1 :
      ContDiff ℝ ∞ (fun x ↦
        (ContinuousAlternatingMap.compContinuousLinearMapCLM
          (E := Fin d → ℝ) (E' := Fin m → ℝ) (F := ℝ) (ι := Fin k)
          (fderiv ℝ sigma.toFun x))) :=
    (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (E := Fin d → ℝ) (F := Fin m → ℝ) (G := ℝ) (ι := Fin k) ∞).comp
      (sigma.smooth.fderiv_right (m := ∞) (by simp))
  have hfn :
      pullbackForm sigma omega = fun x ↦
        ContinuousAlternatingMap.compContinuousLinearMapCLM
          (E := Fin d → ℝ) (E' := Fin m → ℝ) (F := ℝ) (ι := Fin k)
          (fderiv ℝ sigma.toFun x) (omega (sigma.toFun x)) := by
    rfl
  rw [hfn]
  exact h1.clm_apply (homega.comp sigma.smooth)

/-- Pointwise differentiability of `pullbackForm sigma omega` when `omega` is differentiable at
`sigma.toFun x`. -/
theorem pullbackForm_differentiableAt {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (x : Fin d → ℝ)
    (homega : DifferentiableAt ℝ omega (sigma.toFun x)) :
    DifferentiableAt ℝ (pullbackForm sigma omega) x := by
  have hfn :
      pullbackForm sigma omega =
        fun y ↦ (omega (sigma.toFun y)).compContinuousLinearMap (fderiv ℝ sigma.toFun y) := by
    rfl
  rw [hfn]
  exact (homega.comp x (sigma.differentiableAt x)).continuousAlternatingMapCompContinuousLinearMap
    ((sigma.smooth.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) x)

/-- Additivity of `pullbackForm` in the differential form argument. -/
theorem pullbackForm_add {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega eta : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    pullbackForm sigma (omega + eta) = pullbackForm sigma omega + pullbackForm sigma eta := by
  ext x v
  simp

/-- Scalar homogeneity of `pullbackForm` in the differential form argument. -/
theorem pullbackForm_smul {d m k : ℕ} (c : ℝ) (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    pullbackForm sigma (c • omega) = c • pullbackForm sigma omega := by
  ext x v
  simp

/-- Negation compatibility of `pullbackForm`. -/
theorem pullbackForm_neg {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    pullbackForm sigma (-omega) = -pullbackForm sigma omega := by
  ext x v
  simp

/-- Vanishing of `pullbackForm` on the zero differential form. -/
theorem pullbackForm_zero {d m k : ℕ} (sigma : SmoothSingularCube d m) :
    pullbackForm sigma (0 : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  ext x v
  simp

/-- Contravariant functoriality of `pullbackForm` under composition of smooth singular cubes. -/
theorem pullbackForm_comp {d p m k : ℕ} (sigma : SmoothSingularCube p m)
    (tau : SmoothSingularCube d p)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    pullbackForm (sigma.comp tau) omega = pullbackForm tau (pullbackForm sigma omega) := by
  ext x v
  have hfn : (sigma.comp tau).toFun = sigma.toFun ∘ tau.toFun := funext (sigma.comp_apply tau)
  have hcomp :
      fderiv ℝ (sigma.toFun ∘ tau.toFun) x =
        (fderiv ℝ sigma.toFun (tau.toFun x)).comp (fderiv ℝ tau.toFun x) :=
    fderiv_comp x (sigma.differentiableAt (tau.toFun x)) (tau.differentiableAt x)
  simp [hfn, hcomp]

/-- Integration of a $d$-form $\omega$ on $\mathbb{R}^m$ over a smooth singular $d$-cube
$\sigma : \mathbb{R}^d \to \mathbb{R}^m$, defined as the integral of $(\sigma^*\omega)(x)$
evaluated on the standard basis over $[0, 1]^d$. -/
noncomputable def integrateForm {d m : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) : ℝ :=
  ∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
    pullbackForm sigma omega x (fun j ↦ Pi.single j 1)

/-- Definitional unfolding of `integrateForm`. -/
theorem integrateForm_def {d m : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateForm sigma omega =
      ∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
        pullbackForm sigma omega x (fun j ↦ Pi.single j 1) := by
  rfl

private theorem pullbackForm_integrableOn {d m : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) (homega : Continuous omega)
    (a b : Fin d → ℝ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ pullbackForm sigma omega x (fun j ↦ Pi.single j 1)) (Set.Icc a b) := by
  have heval :
      Continuous (fun x ↦ pullbackForm sigma omega x (fun j ↦ Pi.single j 1)) :=
    (ContinuousAlternatingMap.apply ℝ (Fin d → ℝ) ℝ
      (fun j ↦ Pi.single j 1)).continuous.comp (pullbackForm_continuous sigma omega homega)
  exact heval.continuousOn.integrableOn_Icc

/-- Additivity of `integrateForm` for continuous $d$-forms. -/
theorem integrateForm_add {d m : ℕ} (sigma : SmoothSingularCube d m)
    (omega eta : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ)
    (homega : Continuous omega) (heta : Continuous eta) :
    integrateForm sigma (omega + eta) = integrateForm sigma omega + integrateForm sigma eta := by
  rw [integrateForm_def, integrateForm_def, integrateForm_def, pullbackForm_add]
  have hcongr :
      (∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
          (pullbackForm sigma omega + pullbackForm sigma eta) x (fun j ↦ Pi.single j 1)) =
        ∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
          (pullbackForm sigma omega x (fun j ↦ Pi.single j 1) +
            pullbackForm sigma eta x (fun j ↦ Pi.single j 1)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  rw [hcongr]
  exact MeasureTheory.integral_add
    (pullbackForm_integrableOn sigma omega homega _ _)
    (pullbackForm_integrableOn sigma eta heta _ _)

/-- Scalar homogeneity of `integrateForm`. -/
theorem integrateForm_smul {d m : ℕ} (c : ℝ) (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateForm sigma (c • omega) = c * integrateForm sigma omega := by
  rw [integrateForm_def, integrateForm_def, pullbackForm_smul]
  have hcongr :
      (∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
          (c • pullbackForm sigma omega) x (fun j ↦ Pi.single j 1)) =
        ∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
          c * pullbackForm sigma omega x (fun j ↦ Pi.single j 1) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul]
  rw [hcongr, MeasureTheory.integral_const_mul]

/-- Negation compatibility of `integrateForm`. -/
theorem integrateForm_neg {d m : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateForm sigma (-omega) = -integrateForm sigma omega := by
  rw [integrateForm_def, integrateForm_def, pullbackForm_neg]
  have hcongr :
      (∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
          (-pullbackForm sigma omega) x (fun j ↦ Pi.single j 1)) =
        ∫ x in Set.Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
          -pullbackForm sigma omega x (fun j ↦ Pi.single j 1) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  rw [hcongr, MeasureTheory.integral_neg]

/-- Vanishing of `integrateForm` on the zero $d$-form. -/
theorem integrateForm_zero {d m : ℕ} (sigma : SmoothSingularCube d m) :
    integrateForm sigma (0 : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) = 0 := by
  rw [integrateForm_def, pullbackForm_zero]
  simp

/-! ### 4. Naturality, Face Matching, and Singular Stokes' Theorem (Sections 2.3–2.4) -/

/-- Naturality of pullback with respect to the exterior derivative:
$\mathrm{d}(\sigma^* \omega)(x) = (\sigma^*(\mathrm{d}\omega))(x)$. -/
theorem pullback_extDeriv {d m k : ℕ} (sigma : SmoothSingularCube d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega)
    (x : Fin d → ℝ) :
    extDeriv (pullbackForm sigma omega) x =
      (extDeriv omega (sigma.toFun x)).compContinuousLinearMap (fderiv ℝ sigma.toFun x) := by
  rw [pullbackForm_def]
  exact extDeriv_pullback (homega.differentiable (by simp) (sigma.toFun x))
    (sigma.smooth.contDiffAt.of_le (by simp)) (r := 2) (by simp)

/-- Smoothness of the coordinate coefficients of `pullbackForm sigma omega` when `omega` is
globally $C^\infty$. -/
theorem toCoordNForm_pullback_isSmooth {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega) :
    IsSmooth (toCoordNForm (pullbackForm sigma omega)) :=
  toCoordNForm_isSmooth (pullbackForm sigma omega) (pullbackForm_contDiff sigma omega homega)

/-- Face matching identity connecting box-boundary evaluation of `pullbackForm sigma omega` with
the pullback along the singular face `singularFace sigma i eps`. -/
theorem face_matching {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n + 1)) (eps : ℝ) (x : Fin n → ℝ) :
    pullbackForm sigma omega (faceInclusion i eps x)
        (fun k ↦ Pi.single (i.succAbove k) 1) =
      pullbackForm (singularFace sigma i eps) omega x (fun k ↦ Pi.single k 1) := by
  simp only [pullbackForm_apply, singularFace_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hcomp :
      fderiv ℝ (singularFace sigma i eps).toFun x =
        (fderiv ℝ sigma.toFun (faceInclusion i eps x)).comp
          (fderiv ℝ (faceInclusion i eps) x) := by
    have hfn : (singularFace sigma i eps).toFun = sigma.toFun ∘ faceInclusion i eps :=
      funext (singularFace_apply sigma i eps)
    rw [hfn]
    exact fderiv_comp x (sigma.differentiableAt (faceInclusion i eps x))
      (faceInclusion_differentiableAt i eps x)
  rw [hcomp]
  congr 1
  funext k
  simp [ContinuousLinearMap.comp_apply, fderiv_faceInclusion_single]

/-- Stokes' theorem for smooth singular cubes: for any smooth singular $(n+1)$-cube
$\sigma : \mathbb{R}^{n+1} \to \mathbb{R}^m$ and globally $C^\infty$ $n$-form $\omega$ on
$\mathbb{R}^m$, integrating $\sigma^*(\mathrm{d}\omega)$ over $[0, 1]^{n+1}$ equals the
alternating sum of pullback integrals of $\omega$ over the $2(n + 1)$ singular faces. -/
theorem singularStokes {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega) :
    integrateForm sigma (fun y ↦ extDeriv omega y) =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
        (integrateForm (singularFace sigma i 1) omega -
          integrateForm (singularFace sigma i 0) omega) := by
  let a : Fin (n + 1) → ℝ := fun _ ↦ 0
  let b : Fin (n + 1) → ℝ := fun _ ↦ 1
  have hle : a ≤ b := fun _ ↦ zero_le_one
  have hnat :
      integrateForm sigma (fun y ↦ extDeriv omega y) =
        ∫ x in Set.Icc a b, extDeriv (pullbackForm sigma omega) x (fun j ↦ Pi.single j 1) := by
    rw [integrateForm_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [pullbackForm_apply, ← pullback_extDeriv sigma omega homega x]
  have hstokes :=
    stokes_extDeriv_smooth (pullbackForm sigma omega) a b hle
      (pullbackForm_contDiff sigma omega homega)
  rw [hnat, hstokes, bdryIntegral_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hface (eps : ℝ) :
      (∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          signedCoeff (toCoordNForm (pullbackForm sigma omega)) i (Fin.insertNth i eps x)) =
        (-1 : ℝ) ^ (i : ℕ) * integrateForm (singularFace sigma i eps) omega := by
    rw [integrateForm_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [signedCoeff_apply, toCoordNForm_apply, ← faceInclusion_apply,
      face_matching sigma omega i eps x]
  rw [show b i = 1 from rfl, show a i = 0 from rfl, hface 1, hface 0, mul_sub]

end Papers.arxiv_2605_01028

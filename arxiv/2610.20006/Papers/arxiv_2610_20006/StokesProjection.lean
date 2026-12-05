module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.WeberStokes
public import Papers.arxiv_2610_20006.EventSequences
public import Papers.arxiv_2610_20006.WordWeights
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Tactic.Ring

/-!
# Three-Stage Spectral Projection and Multi-Pair Stokes Covariance

Formalizes Sections 7.3--7.4 (`subsec:projection`--`subsec:stokesCovariance`) of Behtash and
Kamata (`arXiv:2610.20006v1`):

* Observable algebra $\mathcal{O}_{\mathrm{spec}} = \mathbb{Q}[B_e, z_v]$ and DDP
  automorphism $\mathcal{S}_{\mathrm{DDP}}^{\mathrm{obs}}$ fixing $B_e$ and $z_v(1 - z_v)$
  and swapping $u_v^+ \leftrightarrow 1 - u_v^+$.
* Three-stage `DirectSum` factorization $O_{K,\pm} = \Pi_{K,\pm} \circ n^{(K)} \circ
  \mathsf{G}^{(K)}$ and nested kernel filtration $\mathcal{V}_{\mathrm{grp}}^{(K)} \subseteq
  \mathcal{V}_{\mathrm{coeff}}^{(K)} \subseteq \mathcal{V}_{\mathrm{spec}}^{(K,\pm)}$, plus
  strictness criteria for $\mathcal{V}_{\mathrm{coeff}}^{(K)} \subsetneq
  \mathcal{V}_{\mathrm{spec}}^{(K,\pm)}$ (`eq:gradeWiseGroupingPhysics`--
  `eq:physicalKernelFiltrationPhysics`).
* Multi-pair Picard--Lefschetz continuation `multiPLMap` on `AttTensor m`, orientation-sign
  cancellation $(-1)^{R(w)} = 1$, period intertwining, stage-3 intertwining
  $\Pi_{K,-} \circ \mathcal{S}_{\mathrm{phys}}^{(K)} = \mathcal{S}_{\mathrm{DDP}}^{\mathrm{obs}}
  \circ \Pi_{K,+}$, kernel preservation, full three-stage intertwining, and concrete non-vacuous
  realization on `AttTensor` (`eq:historyLocalPL`--`eq:fullStandardIntertwiningPhysics`,
  `fig:threeStages`).

## Source correspondence

`arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`: Sections 7.3--7.4 (`subsec:projection`--
`subsec:stokesCovariance`, Eqs. `eq:gradeWiseQZIModulesPhysics`--
`eq:fullStandardIntertwiningPhysics`, `fig:threeStages`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20006

open Finset
open scoped DirectSum TensorProduct

/-! ### Part 1: Three-Stage QZI Spectral Projection and Kernel Filtration -/

section ProjectionAndFiltration

variable {N : ℕ}

/-- Observable algebra $\mathcal{O}_{\mathrm{spec}} := \mathbb{Q}[B_e, z_v]$ where
$z_v$ represents $u_v^+$ and $1 - z_v$ represents $u_v^-$ (`eq:intertwining`). -/
abbrev ObsSpace (N : ℕ) : Type := MvPolynomial (Fin (N - 1) ⊕ Fin N) ℚ

private noncomputable def ddpObsVar (N : ℕ) : Fin (N - 1) ⊕ Fin N → ObsSpace N
  | Sum.inl e => MvPolynomial.X (Sum.inl e)
  | Sum.inr v => 1 - MvPolynomial.X (Sum.inr v)

/-- DDP observable ring automorphism $\mathcal{S}_{\mathrm{DDP}}^{\mathrm{obs}}$ on
$\mathbb{Q}[B_e, z_v]$ fixing $B_e$ and $z_v(1 - z_v)$ and swapping
$u_v^+ \leftrightarrow 1 - u_v^+$ (`eq:intertwining`, `eq:fullStandardIntertwiningPhysics`). -/
noncomputable def ddpObsAlgEquiv (N : ℕ) : ObsSpace N ≃ₐ[ℚ] ObsSpace N :=
  let φ := MvPolynomial.aeval (ddpObsVar N)
  AlgEquiv.ofAlgHom φ φ (MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [φ, ddpObsVar])
    (MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [φ, ddpObsVar])

@[simp]
theorem ddpObsAlgEquiv_barrier (N : ℕ) (e : Fin (N - 1)) :
    ddpObsAlgEquiv N (MvPolynomial.X (Sum.inl e)) = MvPolynomial.X (Sum.inl e) := by
  simp [ddpObsAlgEquiv, ddpObsVar]

@[simp]
theorem ddpObsAlgEquiv_u (N : ℕ) (v : Fin N) :
    ddpObsAlgEquiv N (MvPolynomial.X (Sum.inr v)) = 1 - MvPolynomial.X (Sum.inr v) := by
  simp [ddpObsAlgEquiv, ddpObsVar]

@[simp]
theorem ddpObsAlgEquiv_rSq (N : ℕ) (v : Fin N) :
    ddpObsAlgEquiv N (MvPolynomial.X (Sum.inr v) * (1 - MvPolynomial.X (Sum.inr v))) =
      MvPolynomial.X (Sum.inr v) * (1 - MvPolynomial.X (Sum.inr v)) := by
  simp only [map_mul, map_sub, map_one, ddpObsAlgEquiv_u]; ring

theorem ddpObsAlgEquiv_involutive (N : ℕ) (p : ObsSpace N) :
    ddpObsAlgEquiv N (ddpObsAlgEquiv N p) = p := by
  have h : (ddpObsAlgEquiv N).toAlgHom.comp (ddpObsAlgEquiv N).toAlgHom =
      AlgHom.id ℚ (ObsSpace N) := by
    apply MvPolynomial.algHom_ext; rintro (e | v) <;> simp
  exact AlgHom.congr_fun h p

/-- Direct-sum physical cycle lattice
$\mathcal{H}_{\mathrm{phys}}^{(K)} = \bigoplus_{w \in \mathcal{W}_{\le K}} \mathbb{Z}\,
\Gamma_w^{\mathrm{phys}}$ (`eq:physicalCoefficientMapPhysics`). -/
abbrev HPhys (N K : ℕ) : Type := ⨁ _w : ClosedEventSeqLe N K, ℤ

/-- Grouping map $\mathsf{G}^{(K)} = \bigoplus_w \mathsf{G}_w$
(`eq:gradeWiseGroupingPhysics`). -/
def groupMapK {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w) :
    (⨁ w : ClosedEventSeqLe N K, HOccMod w) →ₗ[ℤ] (⨁ w : ClosedEventSeqLe N K, HGrpMod w) :=
  DirectSum.lmap G

/-- Physical-cycle coefficient map $n^{(K)} = \bigoplus_w n_w^{\mathsf{T}}$
(`eq:physicalCoefficientMapPhysics`). -/
def coeffSelMapK {N K : ℕ}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ) :
    (⨁ w : ClosedEventSeqLe N K, HGrpMod w) →ₗ[ℤ] HPhys N K :=
  DirectSum.lmap n

/-- Normalized connected scalar evaluation $\Pi_{K,\pm} : \mathcal{H}_{\mathrm{phys}}^{(K)}
\to \mathcal{O}_{\mathrm{spec}}$ (`eq:PiPhysics`, `eq:intertwining`). -/
noncomputable def piObsMap (N K : ℕ) (σ : Lateral) : HPhys N K →ₗ[ℤ] ObsSpace N :=
  DirectSum.toModule ℤ (ClosedEventSeqLe N K) (ObsSpace N) fun w ↦
    match σ with
    | .plus => LinearMap.toSpanSingleton ℤ (ObsSpace N) (piWeightPoly w.1)
    | .minus => LinearMap.toSpanSingleton ℤ (ObsSpace N) (ddpObsAlgEquiv N (piWeightPoly w.1))

@[simp]
theorem piObsMap_lof_plus (N K : ℕ) (w : ClosedEventSeqLe N K) (c : ℤ) :
    piObsMap N K .plus (DirectSum.lof ℤ _ _ w c) = c • piWeightPoly w.1 := by
  simp [piObsMap]

@[simp]
theorem piObsMap_lof_minus (N K : ℕ) (w : ClosedEventSeqLe N K) (c : ℤ) :
    piObsMap N K .minus (DirectSum.lof ℤ _ _ w c) = c • ddpObsAlgEquiv N (piWeightPoly w.1) := by
  simp [piObsMap]

/-- Three-stage composite spectral projection $O_{K,\pm} := \Pi_{K,\pm} \circ n^{(K)} \circ
\mathsf{G}^{(K)}$ (`eq:standardPhysicalObservationPhysics`). -/
noncomputable def spectralProjK {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w)
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ)
    (σ : Lateral) :
    (⨁ w : ClosedEventSeqLe N K, HOccMod w) →ₗ[ℤ] ObsSpace N :=
  (piObsMap N K σ).comp ((coeffSelMapK n).comp (groupMapK G))

/-- Kernel $\mathcal{V}_{\mathrm{grp}}^{(K)} := \ker \mathsf{G}^{(K)}$
(`eq:threePhysicalKernelsPhysics`). -/
def vGrpK {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w) :
    Submodule ℤ (⨁ w : ClosedEventSeqLe N K, HOccMod w) :=
  LinearMap.ker (groupMapK G)

/-- Kernel $\mathcal{V}_{\mathrm{coeff}}^{(K)} := \ker(n^{(K)} \circ \mathsf{G}^{(K)})$
(`eq:threePhysicalKernelsPhysics`). -/
def vCoeffK {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w)
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ) :
    Submodule ℤ (⨁ w : ClosedEventSeqLe N K, HOccMod w) :=
  LinearMap.ker ((coeffSelMapK n).comp (groupMapK G))

/-- Kernel $\mathcal{V}_{\mathrm{spec}}^{(K,\pm)} := \ker O_{K,\pm}$
(`eq:threePhysicalKernelsPhysics`). -/
noncomputable def vSpecK {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w)
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ)
    (σ : Lateral) :
    Submodule ℤ (⨁ w : ClosedEventSeqLe N K, HOccMod w) :=
  LinearMap.ker (spectralProjK G n σ)

/-- **Three-stage kernel filtration** (`eq:physicalKernelFiltrationPhysics`):
$\mathcal{V}_{\mathrm{grp}}^{(K)} \subseteq \mathcal{V}_{\mathrm{coeff}}^{(K)}
\subseteq \mathcal{V}_{\mathrm{spec}}^{(K,\pm)}$. -/
theorem kernel_filtration {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w)
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ)
    (σ : Lateral) :
    vGrpK G ≤ vCoeffK G n ∧ vCoeffK G n ≤ vSpecK G n σ :=
  ⟨LinearMap.ker_le_ker_comp (groupMapK G) (coeffSelMapK n),
    LinearMap.ker_le_ker_comp ((coeffSelMapK n).comp (groupMapK G)) (piObsMap N K σ)⟩

/-- Strictness of the third stage (`eq:physicalKernelFiltrationPhysics`, `eq:invisibleCombination`):
whenever two distinct sequences share a count signature and admit nontrivial lifts into the
rank-one physical channels, $\mathcal{V}_{\mathrm{coeff}}^{(K)} \subsetneq
\mathcal{V}_{\mathrm{spec}}^{(K,\pm)}$. -/
theorem vCoeffK_lt_vSpecK_of_pair {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w)
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ)
    (σ : Lateral)
    {w₁ w₂ : ClosedEventSeqLe N K} (hne : w₁ ≠ w₂)
    (hsig : w₁.1.countSignature = w₂.1.countSignature)
    (x₁ : HOccMod w₁) (x₂ : HOccMod w₂) {m : ℤ} (hm : m ≠ 0)
    (hx1 : n w₁ (G w₁ x₁) = m) (hx2 : n w₂ (G w₂ x₂) = m) :
    vCoeffK G n < vSpecK G n σ := by
  refine lt_of_le_of_ne (kernel_filtration G n σ).2 fun heq ↦ ?_
  let z : ⨁ w : ClosedEventSeqLe N K, HOccMod w :=
    DirectSum.lof ℤ _ _ w₁ x₁ + (-1 : ℤ) • DirectSum.lof ℤ _ _ w₂ x₂
  have hz_spec : z ∈ vSpecK G n σ := by
    rw [vSpecK, LinearMap.mem_ker, spectralProjK, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [z, groupMapK, coeffSelMapK, map_add, map_smul, DirectSum.lmap_lof]
    rw [hx1, hx2]
    have hpi : piWeightPoly w₁.1 = piWeightPoly w₂.1 := piWeightPoly_eq_of_countSignature_eq hsig
    cases σ <;> simp [hpi]
  have hz_coeff : z ∉ vCoeffK G n := by
    rw [vCoeffK, LinearMap.mem_ker, LinearMap.comp_apply]
    simp only [z, groupMapK, coeffSelMapK, map_add, map_smul, DirectSum.lmap_lof]
    rw [hx1, hx2]
    intro h0
    have hcomp := congrArg (fun f : HPhys N K ↦ f w₁) h0
    simp only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
      DirectSum.of_apply, DirectSum.zero_apply] at hcomp
    rw [dite_eq_left True.intro, dite_eq_right hne.symm, smul_zero, add_zero] at hcomp
    exact hm hcomp
  exact hz_coeff (heq ▸ hz_spec)

end ProjectionAndFiltration

/-! ### Part 2: Multi-Pair Picard--Lefschetz Realization and Stokes Covariance -/

section StokesCovariance

/-- Orientation-sign cancellation $(-1)^{R(w)} = 1$ for every closed event sequence
(`eq:lowerOrientationCancellation`). -/
theorem lowerOrientationCancellation {N : ℕ} (w : ClosedEventSeq N) :
    (-1 : ℤ) ^ w.totalReflCount = 1 :=
  w.even_totalReflCount.neg_one_pow

/-- Inverse Picard--Lefschetz matrix $S_{\mathcal{I}\bar{\mathcal{I}}}^{-1} =
\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
@[expose]
def plMatrixInv : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then 1 else 0

theorem plMatrix_mul_inv : plMatrix * plMatrixInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [plMatrix_def, plMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem plMatrixInv_mul : plMatrixInv * plMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [plMatrix_def, plMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- `plMap` promoted to an invertible $\mathbb{Z}$-linear automorphism of `AttCycleLattice`. -/
@[expose]
def plMapEquiv : AttCycleLattice ≃ₗ[ℤ] AttCycleLattice where
  toLinearMap := plMap
  invFun v := Matrix.vecMul v plMatrixInv
  left_inv v := by
    change Matrix.vecMul (plMap v) plMatrixInv = v
    rw [plMap_def, Matrix.vecMul_vecMul, plMatrix_mul_inv, Matrix.vecMul_one]
  right_inv v := by
    change plMap (Matrix.vecMul v plMatrixInv) = v
    rw [plMap_def, Matrix.vecMul_vecMul, plMatrixInv_mul, Matrix.vecMul_one]

@[simp]
theorem coe_plMapEquiv : (plMapEquiv : AttCycleLattice →ₗ[ℤ] AttCycleLattice) = plMap := rfl

/-- Auxiliary dependent carrier bundling the $m$-fold tensor product of `AttCycleLattice`
with its `AddCommGroup` structure. -/
@[expose]
def attTensorAux : ℕ → Σ T : Type, AddCommGroup T
  | 0 => ⟨ℤ, inferInstance⟩
  | m + 1 =>
    let p := attTensorAux m
    let _ := p.2
    ⟨AttCycleLattice ⊗[ℤ] p.1, inferInstance⟩

/-- $m$-fold tensor power of `AttCycleLattice` over $\mathbb{Z}$, modeling the attractive-pair
cycle space of a sequence with $R(w) = m$ (`eq:historyLocalPL`,
`eq:lowerOrientationCancellation`). -/
abbrev AttTensor (m : ℕ) : Type := (attTensorAux m).1

instance instAddCommGroupAttTensor (m : ℕ) : AddCommGroup (attTensorAux m).1 :=
  (attTensorAux m).2

/-- Multi-pair Picard--Lefschetz continuation automorphism $\bigotimes_{r=1}^m
S_{\mathcal{I}\bar{\mathcal{I}},r}$ on `AttTensor m` (`eq:historyLocalPL`). -/
noncomputable def multiPLMap : ∀ m : ℕ, AttTensor m ≃ₗ[ℤ] AttTensor m
  | 0 => LinearEquiv.refl ℤ ℤ
  | m + 1 => TensorProduct.congr plMapEquiv (multiPLMap m)

/-- Product of upper attractive rays $\mathsf{c}_+^{\otimes m}$ (`eq:intervalCycles`). -/
noncomputable def upperTensor : ∀ m : ℕ, AttTensor m
  | 0 => (1 : ℤ)
  | m + 1 => upperRayCycle ⊗ₜ[ℤ] upperTensor m

/-- Product of inward-running lower attractive rays $\mathsf{c}_-^{\otimes m}$
(`eq:intervalCycles`). -/
noncomputable def lowerTensor : ∀ m : ℕ, AttTensor m
  | 0 => (1 : ℤ)
  | m + 1 => lowerRayCycle ⊗ₜ[ℤ] lowerTensor m

/-- Product of reversed-orientation lower rays $\widetilde{\mathsf{c}}_-^{\otimes m}$
(`eq:lowerOrientationCancellation`). -/
noncomputable def orientedLowerTensor : ∀ m : ℕ, AttTensor m
  | 0 => (1 : ℤ)
  | m + 1 => orientedLowerRayCycle ⊗ₜ[ℤ] orientedLowerTensor m

private theorem multiPLMap_succ (m : ℕ) (x : AttCycleLattice) (y : AttTensor m) :
    multiPLMap (m + 1) (x ⊗ₜ[ℤ] y) = plMap x ⊗ₜ[ℤ] multiPLMap m y :=
  TensorProduct.congr_tmul plMapEquiv (multiPLMap m) x y

private theorem attTensor_smul_tmul_smul (m : ℕ) (a b : ℤ)
    (x : AttCycleLattice) (y : AttTensor m) :
    ((a • x) ⊗ₜ[ℤ] (b • y) : AttTensor (m + 1)) = (b * a) • (x ⊗ₜ[ℤ] y) := by
  calc
    ((a • x) ⊗ₜ[ℤ] (b • y) : AttCycleLattice ⊗[ℤ] AttTensor m)
      = a • (x ⊗ₜ[ℤ] (b • y)) := TensorProduct.smul_tmul' a x (b • y)
    _ = a • (b • (x ⊗ₜ[ℤ] y)) := by rw [TensorProduct.tmul_smul]
    _ = (a * b) • (x ⊗ₜ[ℤ] y) := smul_smul a b (x ⊗ₜ[ℤ] y)
    _ = (b * a) • (x ⊗ₜ[ℤ] y) := by rw [mul_comm]

theorem multiPLMap_upperTensor : ∀ m : ℕ, multiPLMap m (upperTensor m) = orientedLowerTensor m
  | 0 => rfl
  | m + 1 => by
    change multiPLMap (m + 1) (upperRayCycle ⊗ₜ[ℤ] upperTensor m) =
      orientedLowerRayCycle ⊗ₜ[ℤ] orientedLowerTensor m
    rw [multiPLMap_succ, plMap_upper_eq_orientedLower, multiPLMap_upperTensor m]

theorem orientedLowerTensor_eq_zpow_smul :
    ∀ m : ℕ, orientedLowerTensor m = (-1 : ℤ) ^ m • lowerTensor m
  | 0 => by
    change (1 : ℤ) = (-1 : ℤ) ^ 0 • (1 : ℤ)
    norm_num
  | m + 1 => by
    change orientedLowerRayCycle ⊗ₜ[ℤ] orientedLowerTensor m =
      (-1 : ℤ) ^ (m + 1) • (lowerRayCycle ⊗ₜ[ℤ] lowerTensor m)
    rw [orientedLowerRayCycle_def, orientedLowerTensor_eq_zpow_smul m,
      show -lowerRayCycle = (-1 : ℤ) • lowerRayCycle by simp,
      attTensor_smul_tmul_smul, pow_succ]

theorem multiPLMap_upper_eq_lower_of_even {m : ℕ} (hm : Even m) :
    multiPLMap m (upperTensor m) = lowerTensor m := by
  rw [multiPLMap_upperTensor, orientedLowerTensor_eq_zpow_smul, hm.neg_one_pow, one_smul]

/-- **Multi-pair Picard--Lefschetz continuation on a closed event sequence**
(`eq:lowerOrientationCancellation`): since $R(w)$ is even,
$\bigotimes S_{\mathcal{I}\bar{\mathcal{I}}}$ carries $\mathsf{c}_+^{\otimes R(w)}$ directly to
$\mathsf{c}_-^{\otimes R(w)}$ with sign $+1$. -/
theorem multiPLMap_upper_eq_lower_seq {N : ℕ} (w : ClosedEventSeq N) :
    multiPLMap w.totalReflCount (upperTensor w.totalReflCount) = lowerTensor w.totalReflCount :=
  multiPLMap_upper_eq_lower_of_even w.even_totalReflCount

/-- Multi-pair Weber period pairing on `AttTensor m` evaluating each attractive copy via
`attPeriodMap` (`WeberStokes.lean`). -/
noncomputable def multiAttPeriodMap : ∀ m : ℕ, (Fin m → ℂ) → AttTensor m →ₗ[ℤ] ℂ
  | 0, _ => LinearMap.toSpanSingleton ℤ ℂ (1 : ℂ)
  | m + 1, n =>
    TensorProduct.lift (LinearMap.mk₂ ℤ
      (fun x y ↦ attPeriodMap (n 0) x * multiAttPeriodMap m (fun i ↦ n i.succ) y)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))

private theorem multiAttPeriodMap_succ (m : ℕ) (n : Fin (m + 1) → ℂ)
    (x : AttCycleLattice) (y : AttTensor m) :
    multiAttPeriodMap (m + 1) n (x ⊗ₜ[ℤ] y) =
      attPeriodMap (n 0) x * multiAttPeriodMap m (fun i ↦ n i.succ) y :=
  TensorProduct.lift.tmul x y

theorem multiAttPeriodMap_upperTensor :
    ∀ (m : ℕ) (n : Fin m → ℂ),
      multiAttPeriodMap m n (upperTensor m) = ∏ i : Fin m, weberU .plus (n i)
  | 0, _ => by
    change (LinearMap.toSpanSingleton ℤ ℂ (1 : ℂ)) (1 : ℤ) = _
    rw [LinearMap.toSpanSingleton_apply, one_smul, Fin.prod_univ_zero]
  | m + 1, n => by
    change multiAttPeriodMap (m + 1) n (upperRayCycle ⊗ₜ[ℤ] upperTensor m) = _
    rw [multiAttPeriodMap_succ, attPeriodMap_upper, multiAttPeriodMap_upperTensor m _,
      Fin.prod_univ_succ]

theorem multiAttPeriodMap_lowerTensor :
    ∀ (m : ℕ) (n : Fin m → ℂ), (∀ i, Complex.cos (Real.pi * n i) ≠ 0) →
      multiAttPeriodMap m n (lowerTensor m) = ∏ i : Fin m, weberU .minus (n i)
  | 0, _, _ => by
    change (LinearMap.toSpanSingleton ℤ ℂ (1 : ℂ)) (1 : ℤ) = _
    rw [LinearMap.toSpanSingleton_apply, one_smul, Fin.prod_univ_zero]
  | m + 1, n, hcos => by
    change multiAttPeriodMap (m + 1) n (lowerRayCycle ⊗ₜ[ℤ] lowerTensor m) = _
    rw [multiAttPeriodMap_succ, attPeriodMap_lower (hcos 0),
      multiAttPeriodMap_lowerTensor m _ (fun i ↦ hcos i.succ), Fin.prod_univ_succ]

/-- **Period intertwining of the multi-pair Picard--Lefschetz continuation**
(`eq:historyLocalPL`, `eq:lowerOrientationCancellation`, `eq:intertwining`): for any closed event
sequence $w$, taking multi-pair periods after $\bigotimes S_{\mathcal{I}\bar{\mathcal{I}}}$ yields
the product of lower Weber oscillations $\prod_j u_{v_j}^- = \prod_j (1 - u_{v_j}^+)$. -/
theorem multiAttPeriodMap_multiPLMap_upper_seq {N : ℕ} (w : ClosedEventSeq N)
    {n : Fin w.totalReflCount → ℂ} (hcos : ∀ i, Complex.cos (Real.pi * n i) ≠ 0) :
    multiAttPeriodMap w.totalReflCount n
        (multiPLMap w.totalReflCount (upperTensor w.totalReflCount)) =
      ∏ i : Fin w.totalReflCount, (1 - weberU .plus (n i)) := by
  rw [multiPLMap_upper_eq_lower_seq, multiAttPeriodMap_lowerTensor _ _ hcos]
  exact Finset.prod_congr rfl fun i _ ↦ weberU_minus_eq_one_sub_plus (hcos i)

/-- Continuation automorphism $\mathcal{S}_{\mathrm{phys}}^{(K)}$ on
$\mathcal{H}_{\mathrm{phys}}^{(K)}$, carrying each $\Gamma_{w,+}^{\mathrm{phys}}$ to
$\Gamma_{w,-}^{\mathrm{phys}}$ with orientation sign $(-1)^{R(w)} = +1$
(`eq:lowerOrientationCancellation`, `eq:kernelPreservation`). -/
def sPhysK (N K : ℕ) : HPhys N K ≃ₗ[ℤ] HPhys N K :=
  LinearEquiv.ofLinearMap
    (DirectSum.lmap fun w : ClosedEventSeqLe N K ↦
      ((-1 : ℤ) ^ w.1.totalReflCount) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    (DirectSum.lmap fun w : ClosedEventSeqLe N K ↦
      ((-1 : ℤ) ^ w.1.totalReflCount) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    (by
      apply DirectSum.linearMap_ext; intro w; refine LinearMap.ext fun c ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof,
        LinearMap.id_apply, lowerOrientationCancellation w.1, one_smul])
    (by
      apply DirectSum.linearMap_ext; intro w; refine LinearMap.ext fun c ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof,
        LinearMap.id_apply, lowerOrientationCancellation w.1, one_smul])

@[simp]
theorem sPhysK_eq_id (N K : ℕ) (x : HPhys N K) : sPhysK N K x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w c =>
    rw [← DirectSum.lof_eq_of ℤ (ClosedEventSeqLe N K) (fun _ ↦ ℤ) w c]
    change DirectSum.lmap _ (DirectSum.lof ℤ (ClosedEventSeqLe N K) (fun _ ↦ ℤ) w c) = _
    rw [DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply,
      lowerOrientationCancellation w.1, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

/-- **Stage-3 Stokes intertwining** (`eq:intertwining`):
$\Pi_{K,-} \circ \mathcal{S}_{\mathrm{phys}}^{(K)} = \mathcal{S}_{\mathrm{DDP}}^{\mathrm{obs}}
\circ \Pi_{K,+}$. -/
theorem piObsMap_minus_comp_sPhys (N K : ℕ) :
    (piObsMap N K .minus).comp (sPhysK N K).toLinearMap =
      ((ddpObsAlgEquiv N).toLinearMap.restrictScalars ℤ).comp (piObsMap N K .plus) := by
  apply DirectSum.linearMap_ext; intro w
  ext c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sPhysK_eq_id, piObsMap_lof_minus,
    piObsMap_lof_plus, LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply, map_zsmul]

/-- **Stage-3 kernel preservation** (`eq:kernelPreservation`):
$\mathcal{S}_{\mathrm{phys}}^{(K)}(\ker \Pi_{K,+}) = \ker \Pi_{K,-}$. -/
theorem sPhysK_ker_piObsMap (N K : ℕ) :
    Submodule.map (sPhysK N K).toLinearMap (LinearMap.ker (piObsMap N K .plus)) =
      LinearMap.ker (piObsMap N K .minus) := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, sPhysK_eq_id,
    exists_eq_right]
  have h := LinearMap.congr_fun (piObsMap_minus_comp_sPhys N K) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sPhysK_eq_id,
    LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply] at h
  rw [h]
  exact ⟨fun hx ↦ by rw [hx, map_zero],
    fun hx ↦ (ddpObsAlgEquiv N).injective (hx.trans (map_zero _).symm)⟩

/-- **Full three-stage Stokes compatibility** (`eq:fullStandardIntertwiningPhysics`): under
equivariant grouping $\mathsf{G}^{(K)} \circ \mathcal{S}_{\mathrm{PI}}^{(K)} =
\mathcal{S}_{\mathrm{grp}}^{(K)} \circ \mathsf{G}^{(K)}$ and continuation-compatible cycle selection
$n^{(K)} \circ \mathcal{S}_{\mathrm{grp}}^{(K)} = \mathcal{S}_{\mathrm{phys}}^{(K)} \circ
n^{(K)}$, the spectral projection satisfies
$O_{K,-} \circ \mathcal{S}_{\mathrm{PI}}^{(K)} = \mathcal{S}_{\mathrm{DDP}}^{\mathrm{obs}} \circ
O_{K,+}$ and $\mathcal{S}_{\mathrm{PI}}^{(K)}(\mathcal{V}_{\mathrm{spec}}^{(K,+)}) =
\mathcal{V}_{\mathrm{spec}}^{(K,-)}$. -/
theorem fullStandardIntertwining {N K : ℕ}
    {HOccMod : ClosedEventSeqLe N K → Type*}
    {HGrpMod : ClosedEventSeqLe N K → Type*}
    [∀ w, AddCommMonoid (HOccMod w)] [∀ w, Module ℤ (HOccMod w)]
    [∀ w, AddCommMonoid (HGrpMod w)] [∀ w, Module ℤ (HGrpMod w)]
    (G : ∀ w : ClosedEventSeqLe N K, HOccMod w →ₗ[ℤ] HGrpMod w)
    (n : ∀ w : ClosedEventSeqLe N K, HGrpMod w →ₗ[ℤ] ℤ)
    (sPI : (⨁ w : ClosedEventSeqLe N K, HOccMod w) ≃ₗ[ℤ]
      (⨁ w : ClosedEventSeqLe N K, HOccMod w))
    (sGrp : (⨁ w : ClosedEventSeqLe N K, HGrpMod w) ≃ₗ[ℤ]
      (⨁ w : ClosedEventSeqLe N K, HGrpMod w))
    (hG : (groupMapK G).comp sPI.toLinearMap = sGrp.toLinearMap.comp (groupMapK G))
    (hn : (coeffSelMapK n).comp sGrp.toLinearMap =
      (sPhysK N K).toLinearMap.comp (coeffSelMapK n)) :
    ((spectralProjK G n .minus).comp sPI.toLinearMap =
        ((ddpObsAlgEquiv N).toLinearMap.restrictScalars ℤ).comp (spectralProjK G n .plus)) ∧
      Submodule.map sPI.toLinearMap (vSpecK G n .plus) = vSpecK G n .minus := by
  have hinter : (spectralProjK G n .minus).comp sPI.toLinearMap =
      ((ddpObsAlgEquiv N).toLinearMap.restrictScalars ℤ).comp (spectralProjK G n .plus) := by
    calc
      (spectralProjK G n .minus).comp sPI.toLinearMap
        = (piObsMap N K .minus).comp
            ((coeffSelMapK n).comp ((groupMapK G).comp sPI.toLinearMap)) := rfl
      _ = (piObsMap N K .minus).comp
            ((coeffSelMapK n).comp (sGrp.toLinearMap.comp (groupMapK G))) := by rw [hG]
      _ = (piObsMap N K .minus).comp
            (((coeffSelMapK n).comp sGrp.toLinearMap).comp (groupMapK G)) := rfl
      _ = (piObsMap N K .minus).comp
            (((sPhysK N K).toLinearMap.comp (coeffSelMapK n)).comp (groupMapK G)) := by rw [hn]
      _ = ((piObsMap N K .minus).comp (sPhysK N K).toLinearMap).comp
            ((coeffSelMapK n).comp (groupMapK G)) := rfl
      _ = (((ddpObsAlgEquiv N).toLinearMap.restrictScalars ℤ).comp (piObsMap N K .plus)).comp
            ((coeffSelMapK n).comp (groupMapK G)) := by rw [piObsMap_minus_comp_sPhys]
      _ = ((ddpObsAlgEquiv N).toLinearMap.restrictScalars ℤ).comp (spectralProjK G n .plus) := rfl
  refine ⟨hinter, ?_⟩
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [vSpecK, LinearMap.mem_ker] at hx ⊢
    have h := LinearMap.congr_fun hinter x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply] at h ⊢
    rw [h, hx, map_zero]
  · intro hy
    refine ⟨sPI.symm y, ?_, sPI.apply_symm_apply y⟩
    rw [vSpecK, LinearMap.mem_ker] at hy ⊢
    have h := LinearMap.congr_fun hinter (sPI.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply] at h
    rw [hy] at h
    exact (ddpObsAlgEquiv N).injective (h.symm.trans (map_zero _).symm)

/-! #### Concrete Non-Vacuous Realization on `AttTensor` -/

/-- Primitive $\mathbb{Z}$-linear coordinate extracting the $\mathsf{c}_+$ coefficient of
`AttCycleLattice`: invariant under `plMap` ($S_{\mathcal{I}\bar{\mathcal{I}}}$). -/
@[expose]
def attPlusCoord : AttCycleLattice →ₗ[ℤ] ℤ where
  toFun v := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem attPlusCoord_comp_plMap : attPlusCoord.comp plMap = attPlusCoord := by
  ext i; fin_cases i <;>
    simp [attPlusCoord, plMap_def, plMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

@[simp]
theorem attPlusCoord_upper : attPlusCoord upperRayCycle = 1 := rfl

@[simp]
theorem attPlusCoord_hankel : attPlusCoord hankelCycle = 0 := rfl

/-- Primitive $\mathbb{Z}$-linear tensor covector on `AttTensor m` invariant under
`multiPLMap m`. -/
noncomputable def attTensorCovector : ∀ m : ℕ, AttTensor m →ₗ[ℤ] ℤ
  | 0 => LinearMap.id
  | m + 1 =>
    TensorProduct.lift (LinearMap.mk₂ ℤ
      (fun x y ↦ attPlusCoord x * attTensorCovector m y)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))

private theorem attTensorCovector_succ (m : ℕ) (x : AttCycleLattice) (y : AttTensor m) :
    attTensorCovector (m + 1) (x ⊗ₜ[ℤ] y) = attPlusCoord x * attTensorCovector m y :=
  TensorProduct.lift.tmul x y

theorem attTensorCovector_upper : ∀ m : ℕ, attTensorCovector m (upperTensor m) = 1
  | 0 => rfl
  | m + 1 => by
    change attTensorCovector (m + 1) (upperRayCycle ⊗ₜ[ℤ] upperTensor m) = 1
    rw [attTensorCovector_succ, attPlusCoord_upper, attTensorCovector_upper m, mul_one]

private theorem attTensor_ext' {m : ℕ} {g h : AttTensor (m + 1) →ₗ[ℤ] ℤ}
    (H : ∀ (x : AttCycleLattice) (y : AttTensor m), g (x ⊗ₜ[ℤ] y) = h (x ⊗ₜ[ℤ] y)) :
    g = h :=
  TensorProduct.ext' H

theorem attTensorCovector_comp_multiPLMap :
    ∀ m : ℕ, (attTensorCovector m).comp (multiPLMap m : AttTensor m →ₗ[ℤ] AttTensor m) =
      attTensorCovector m
  | 0 => rfl
  | m + 1 => by
    refine attTensor_ext' fun x y ↦ ?_
    change attTensorCovector (m + 1) (multiPLMap (m + 1) (x ⊗ₜ[ℤ] y)) =
      attTensorCovector (m + 1) (x ⊗ₜ[ℤ] y)
    rw [multiPLMap_succ, attTensorCovector_succ, attTensorCovector_succ]
    have h1 := LinearMap.congr_fun attPlusCoord_comp_plMap x
    have h2 := LinearMap.congr_fun (attTensorCovector_comp_multiPLMap m) y
    rw [LinearMap.comp_apply] at h1
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [h1, h2]

/-- Direct-sum promotion of fiberwise $\mathbb{Z}$-linear equivalences. -/
def directSumCongr {ι : Type*} [DecidableEq ι]
    {M P : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℤ (M i)]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module ℤ (P i)]
    (e : ∀ i, M i ≃ₗ[ℤ] P i) : (⨁ i, M i) ≃ₗ[ℤ] (⨁ i, P i) :=
  LinearEquiv.ofLinearMap
    (DirectSum.lmap fun i ↦ (e i).toLinearMap)
    (DirectSum.lmap fun i ↦ (e i).symm.toLinearMap)
    (by apply DirectSum.linearMap_ext; intro i; ext x; simp)
    (by apply DirectSum.linearMap_ext; intro i; ext x; simp)

@[simp]
theorem directSumCongr_lof {ι : Type*} [DecidableEq ι]
    {M P : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℤ (M i)]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module ℤ (P i)]
    (e : ∀ i, M i ≃ₗ[ℤ] P i) (i : ι) (x : M i) :
    directSumCongr e (DirectSum.lof ℤ ι M i x) = DirectSum.lof ℤ ι P i (e i x) := by
  simp [directSumCongr]

/-- Canonical concrete occurrence lattice `AttTensor R(w) × ℤ` (retaining one sheet/occurrence
index in `ℤ`), grouped lattice `AttTensor R(w)`, and Stokes-equivariant three-stage realization
for every $(N, K)$ (`fig:threeStages`, `eq:fullStandardIntertwiningPhysics`). -/
theorem localAttTensor_threeStage_realization (N K : ℕ) :
    let HOccMod (w : ClosedEventSeqLe N K) := AttTensor w.1.totalReflCount × ℤ
    let HGrpMod (w : ClosedEventSeqLe N K) := AttTensor w.1.totalReflCount
    let G (w : ClosedEventSeqLe N K) : HOccMod w →ₗ[ℤ] HGrpMod w := LinearMap.fst ℤ _ _
    let n (w : ClosedEventSeqLe N K) : HGrpMod w →ₗ[ℤ] ℤ := attTensorCovector w.1.totalReflCount
    let sPI := directSumCongr fun w : ClosedEventSeqLe N K ↦
      (multiPLMap w.1.totalReflCount).prodCongr (LinearEquiv.refl ℤ ℤ)
    ((spectralProjK G n .minus).comp sPI.toLinearMap =
        ((ddpObsAlgEquiv N).toLinearMap.restrictScalars ℤ).comp (spectralProjK G n .plus)) ∧
      Submodule.map sPI.toLinearMap (vSpecK G n .plus) = vSpecK G n .minus ∧
      (∀ w : ClosedEventSeqLe N K,
        n w (G w (upperTensor w.1.totalReflCount, (0 : ℤ))) = 1) ∧
      (∀ w : ClosedEventSeqLe N K,
        DirectSum.lof ℤ _ _ w ((0 : AttTensor w.1.totalReflCount), (1 : ℤ)) ∈ vGrpK G) := by
  intro HOccMod HGrpMod G n sPI
  let sGrp := directSumCongr fun w : ClosedEventSeqLe N K ↦ multiPLMap w.1.totalReflCount
  have hG : (groupMapK G).comp sPI.toLinearMap = sGrp.toLinearMap.comp (groupMapK G) := by
    apply DirectSum.linearMap_ext; intro w; refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sPI, sGrp, HOccMod, HGrpMod,
      directSumCongr_lof, groupMapK, DirectSum.lmap_lof]
    rfl
  have hn : (coeffSelMapK n).comp sGrp.toLinearMap =
      (sPhysK N K).toLinearMap.comp (coeffSelMapK n) := by
    apply DirectSum.linearMap_ext; intro w; refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sGrp, HGrpMod,
      directSumCongr_lof, coeffSelMapK, DirectSum.lmap_lof, sPhysK_eq_id]
    have hcov := LinearMap.congr_fun (attTensorCovector_comp_multiPLMap w.1.totalReflCount) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcov
    change DirectSum.lof ℤ (ClosedEventSeqLe N K) (fun _ ↦ ℤ) w (n w (multiPLMap _ x)) =
      DirectSum.lof ℤ (ClosedEventSeqLe N K) (fun _ ↦ ℤ) w (n w x)
    dsimp only [n]
    rw [hcov]
  obtain ⟨hi1, hi2⟩ := fullStandardIntertwining G n sPI sGrp hG hn
  refine ⟨hi1, hi2, fun w ↦ attTensorCovector_upper w.1.totalReflCount, fun w ↦ ?_⟩
  rw [vGrpK, LinearMap.mem_ker, groupMapK, DirectSum.lmap_lof]
  change DirectSum.lof ℤ (ClosedEventSeqLe N K) HGrpMod w (0 : HGrpMod w) = 0
  exact map_zero _

end StokesCovariance

end Papers.arxiv_2610_20006

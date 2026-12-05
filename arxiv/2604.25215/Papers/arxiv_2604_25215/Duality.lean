module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Sheng, "A density-functional
   perspective on force fields", arXiv:2604.25215 (v3), https://arxiv.org/abs/2604.25215.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.Subdifferential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Data.EReal.Operations

/-!
# Density-Functional Formulation and Legendre–Fenchel Duality

Formalizes Section 4 of `arXiv:2604.25215v3`:
* The spatial pairing
  $\langle v, \rho \rangle = \int v(\mathbf{r}) \rho(\mathbf{r})\,\mathrm{d}\mathbf{r}$
  on the Lieb density space $X_\rho = L^1(\Omega) \cap L^3(\Omega)$ and dual potential space
  $X_v = L^\infty(\Omega) + L^{3/2}(\Omega)$, together with Hölder integrability of the pairing
  and its induced bilinear form on equivalence classes of almost-everywhere equal functions.
* The constrained-search (Levy–Lieb) universal functional
  $F[\rho] := \inf_{\Gamma \mapsto \rho} \mathrm{Tr}(\Gamma(\hat{T} + \hat{W}))$ and the
  variational identity
  $\inf_\Gamma \{\mathrm{Tr}(\Gamma(\hat{T} + \hat{W})) + \langle v, \rho_\Gamma \rangle\}
  = \inf_\rho \{F[\rho] + \langle v, \rho \rangle\}$.
* The source-side energy functional $E[v] = \inf_\rho \{F[\rho] + \langle v, \rho \rangle\}$ and
  Legendre–Fenchel duality $F[\rho] = \sup_v \{E[v] - \langle v, \rho \rangle\}$ via
  `TauCeti.fenchelConjugate` and `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq`.
* Concave superdifferential / convex subdifferential reciprocity
  $\rho \in \partial^+ E[v] \iff -v \in \partial F[\rho]$ via `TauCeti.subdifferential`.
* The regular differentiable regime $\delta E[v] / \delta v = \rho_v$ and
  $\delta F[\rho] / \delta \rho = -v$.

## Main declarations

* `spatialPairing`, `MemLiebDensitySpace`, `MemLiebPotentialSpace`,
  `integrable_mul_of_memLiebSpaces`, `liebDensitySubmodule`, `liebPotentialSubmodule`,
  `liebPairingLinear`: spatial pairing and Lieb Banach-space duality.
* `constrainedSearchFunctional`, `constrainedSearchFunctional_le_of_mapsTo`,
  `iInf_add_pairing_eq_iInf_constrainedSearchFunctional`: constrained-search universal functional.
* `sourceEnergy`, `sourceEnergy_eq_neg_fenchelConjugate`, `dualUniversalFunctional`,
  `dualUniversalFunctional_sourceEnergy_eq_biconjugate`,
  `dualUniversalFunctional_sourceEnergy_eq`:
  source-side energy functional and Fenchel–Moreau biconjugacy.
* `superdifferential`, `mem_superdifferential_sourceEnergy_iff_neg_mem_subdifferential`:
  superdifferential–subdifferential reciprocity.
* `hasFDerivAt_eq_pairing_of_mem_superdifferential`,
  `hasFDerivAt_eq_neg_pairing_of_neg_mem_subdifferential`:
  smooth functional-derivative identities.

## Source correspondence

Corresponds to `main.tex` (v3), Section 4:
* Spatial pairing and Lieb function spaces: Eqs. `(7)` (`eq:pairing`) and `(8)` (`eq:spaces`).
* Constrained-search universal functional: Eq. `(9)` (`eq:Lieb`).
* Source-side energy functional and Legendre–Fenchel dual pair: Eq. `(10)` (`eq:duality_pair`).
* Superdifferential–subdifferential equivalence: Eq. `(11)` (`eq:subgradient_pair`).
* Regular differentiable variational derivatives: Eq. `(12)` (`eq:duality_differential_pair`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25215

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Spatial Pairing and Lieb Function Spaces -/

section LiebSpaces

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Canonical spatial pairing
$\langle v, \rho \rangle = \int v(\mathbf{r})\rho(\mathbf{r})\,\mathrm{d}\mathbf{r}$
between an external potential $v$ and a density $\rho$. -/
def spatialPairing (v ρ : Ω → ℝ) : ℝ :=
  ∫ r, v r * ρ r ∂μ

/-- Unapplied defining formula for `spatialPairing`. -/
theorem spatialPairing_def :
    spatialPairing μ = fun v ρ ↦ ∫ r, v r * ρ r ∂μ := by
  rfl

/-- Evaluation formula for `spatialPairing`. -/
@[simp]
theorem spatialPairing_apply (v ρ : Ω → ℝ) :
    spatialPairing μ v ρ = ∫ r, v r * ρ r ∂μ := by
  rfl

/-- Almost-everywhere equal potentials and densities yield the same spatial pairing. -/
theorem spatialPairing_congr_ae {v₁ v₂ ρ₁ ρ₂ : Ω → ℝ}
    (hv : v₁ =ᵐ[μ] v₂) (hρ : ρ₁ =ᵐ[μ] ρ₂) :
    spatialPairing μ v₁ ρ₁ = spatialPairing μ v₂ ρ₂ := by
  simp only [spatialPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [hv, hρ] with r hvr hρr
  rw [hvr, hρr]

/-- Left additivity of `spatialPairing` for integrable products. -/
theorem spatialPairing_add_left {v₁ v₂ ρ : Ω → ℝ}
    (h₁ : Integrable (fun r ↦ v₁ r * ρ r) μ) (h₂ : Integrable (fun r ↦ v₂ r * ρ r) μ) :
    spatialPairing μ (v₁ + v₂) ρ = spatialPairing μ v₁ ρ + spatialPairing μ v₂ ρ := by
  simp only [spatialPairing_apply, Pi.add_apply, add_mul]
  exact integral_add h₁ h₂

/-- Right additivity of `spatialPairing` for integrable products. -/
theorem spatialPairing_add_right {v ρ₁ ρ₂ : Ω → ℝ}
    (h₁ : Integrable (fun r ↦ v r * ρ₁ r) μ) (h₂ : Integrable (fun r ↦ v r * ρ₂ r) μ) :
    spatialPairing μ v (ρ₁ + ρ₂) = spatialPairing μ v ρ₁ + spatialPairing μ v ρ₂ := by
  simp only [spatialPairing_apply, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Left scalar homogeneity of `spatialPairing`. -/
theorem spatialPairing_smul_left (c : ℝ) (v ρ : Ω → ℝ) :
    spatialPairing μ (c • v) ρ = c * spatialPairing μ v ρ := by
  simp only [spatialPairing_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c (fun r ↦ v r * ρ r)

/-- Right scalar homogeneity of `spatialPairing`. -/
theorem spatialPairing_smul_right (c : ℝ) (v ρ : Ω → ℝ) :
    spatialPairing μ v (c • ρ) = c * spatialPairing μ v ρ := by
  simp only [spatialPairing_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact integral_const_mul c (fun r ↦ v r * ρ r)

/-- Membership in Lieb's density space $X_\rho = L^1(\Omega) \cap L^3(\Omega)$. -/
def MemLiebDensitySpace (ρ : Ω → ℝ) : Prop :=
  MemLp ρ 1 μ ∧ MemLp ρ 3 μ

/-- Unfolding characterization of `MemLiebDensitySpace`. -/
@[simp]
theorem memLiebDensitySpace_iff (ρ : Ω → ℝ) :
    MemLiebDensitySpace μ ρ ↔ MemLp ρ 1 μ ∧ MemLp ρ 3 μ :=
  Iff.rfl

/-- `MemLiebDensitySpace` is invariant under almost-everywhere equality. -/
theorem MemLiebDensitySpace.congr_ae {μ : Measure Ω} {ρ₁ ρ₂ : Ω → ℝ}
    (h : MemLiebDensitySpace μ ρ₁) (heq : ρ₁ =ᵐ[μ] ρ₂) :
    MemLiebDensitySpace μ ρ₂ :=
  ⟨h.1.ae_eq heq, h.2.ae_eq heq⟩

/-- Every function in `MemLiebDensitySpace` is strongly measurable almost everywhere. -/
theorem MemLiebDensitySpace.aestronglyMeasurable {μ : Measure Ω} {ρ : Ω → ℝ}
    (h : MemLiebDensitySpace μ ρ) : AEStronglyMeasurable ρ μ :=
  h.1.aestronglyMeasurable

/-- The zero function belongs to `MemLiebDensitySpace`. -/
theorem memLiebDensitySpace_zero : MemLiebDensitySpace μ 0 :=
  ⟨MemLp.zero, MemLp.zero⟩

/-- `MemLiebDensitySpace` is closed under addition. -/
theorem MemLiebDensitySpace.add {μ : Measure Ω} {ρ₁ ρ₂ : Ω → ℝ}
    (h₁ : MemLiebDensitySpace μ ρ₁) (h₂ : MemLiebDensitySpace μ ρ₂) :
    MemLiebDensitySpace μ (ρ₁ + ρ₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- `MemLiebDensitySpace` is closed under real scalar multiplication. -/
theorem MemLiebDensitySpace.smul {μ : Measure Ω} (c : ℝ) {ρ : Ω → ℝ}
    (h : MemLiebDensitySpace μ ρ) :
    MemLiebDensitySpace μ (c • ρ) :=
  ⟨h.1.const_smul c, h.2.const_smul c⟩

/-- Membership in Lieb's dual potential space $X_v = L^\infty(\Omega) + L^{3/2}(\Omega)$. -/
def MemLiebPotentialSpace (v : Ω → ℝ) : Prop :=
  ∃ v₁ v₂ : Ω → ℝ, MemLp v₁ ⊤ μ ∧ MemLp v₂ (3 / 2 : ℝ≥0∞) μ ∧ v =ᵐ[μ] v₁ + v₂

/-- Unfolding characterization of `MemLiebPotentialSpace`. -/
@[simp]
theorem memLiebPotentialSpace_iff (v : Ω → ℝ) :
    MemLiebPotentialSpace μ v ↔
      ∃ v₁ v₂ : Ω → ℝ, MemLp v₁ ⊤ μ ∧ MemLp v₂ (3 / 2 : ℝ≥0∞) μ ∧ v =ᵐ[μ] v₁ + v₂ :=
  Iff.rfl

/-- Every $L^\infty$ potential belongs to `MemLiebPotentialSpace`. -/
theorem MemLiebPotentialSpace.of_memLp_top {v : Ω → ℝ} (hv : MemLp v ⊤ μ) :
    MemLiebPotentialSpace μ v :=
  ⟨v, 0, hv, MemLp.zero, EventuallyEq.of_eq (add_zero v).symm⟩

/-- Every $L^{3/2}$ potential belongs to `MemLiebPotentialSpace`. -/
theorem MemLiebPotentialSpace.of_memLp_three_halves {v : Ω → ℝ}
    (hv : MemLp v (3 / 2 : ℝ≥0∞) μ) :
    MemLiebPotentialSpace μ v :=
  ⟨0, v, MemLp.zero, hv, EventuallyEq.of_eq (zero_add v).symm⟩

/-- `MemLiebPotentialSpace` is invariant under almost-everywhere equality. -/
theorem MemLiebPotentialSpace.congr_ae {μ : Measure Ω} {v₁ v₂ : Ω → ℝ}
    (h : MemLiebPotentialSpace μ v₁) (heq : v₁ =ᵐ[μ] v₂) :
    MemLiebPotentialSpace μ v₂ := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hdecomp⟩ := h
  exact ⟨u₁, u₂, hu₁, hu₂, heq.symm.trans hdecomp⟩

/-- Every function in `MemLiebPotentialSpace` is strongly measurable almost everywhere. -/
theorem MemLiebPotentialSpace.aestronglyMeasurable {μ : Measure Ω} {v : Ω → ℝ}
    (h : MemLiebPotentialSpace μ v) : AEStronglyMeasurable v μ := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hdecomp⟩ := h
  exact (hv₁.aestronglyMeasurable.add hv₂.aestronglyMeasurable).congr hdecomp.symm

/-- The zero potential belongs to `MemLiebPotentialSpace`. -/
theorem memLiebPotentialSpace_zero : MemLiebPotentialSpace μ 0 :=
  MemLiebPotentialSpace.of_memLp_top μ MemLp.zero

/-- `MemLiebPotentialSpace` is closed under addition. -/
theorem MemLiebPotentialSpace.add {μ : Measure Ω} {v w : Ω → ℝ}
    (hv : MemLiebPotentialSpace μ v) (hw : MemLiebPotentialSpace μ w) :
    MemLiebPotentialSpace μ (v + w) := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hveq⟩ := hv
  obtain ⟨w₁, w₂, hw₁, hw₂, hweq⟩ := hw
  refine ⟨v₁ + w₁, v₂ + w₂, hv₁.add hw₁, hv₂.add hw₂, ?_⟩
  filter_upwards [hveq, hweq] with r hvr hwr
  simp only [Pi.add_apply, hvr, hwr]
  ring

/-- `MemLiebPotentialSpace` is closed under real scalar multiplication. -/
theorem MemLiebPotentialSpace.smul {μ : Measure Ω} (c : ℝ) {v : Ω → ℝ}
    (hv : MemLiebPotentialSpace μ v) :
    MemLiebPotentialSpace μ (c • v) := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hveq⟩ := hv
  refine ⟨c • v₁, c • v₂, hv₁.const_smul c, hv₂.const_smul c, ?_⟩
  filter_upwards [hveq] with r hvr
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hvr]
  ring

private theorem holderTriple_three_halves_three :
    ENNReal.HolderTriple (3 / 2 : ℝ≥0∞) 3 1 := by
  have hreal : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hnn : NNReal.HolderConjugate (3 / 2 : ℝ≥0) 3 := by
    rw [← NNReal.holderConjugate_coe_iff]
    push_cast
    exact hreal
  have henn : ENNReal.HolderConjugate ((3 / 2 : ℝ≥0) : ℝ≥0∞) ((3 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.holderConjugate_coe_iff.2 hnn
  have hcast1 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = (3 / 2 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have hcast2 : ((3 : ℝ≥0) : ℝ≥0∞) = (3 : ℝ≥0∞) := by simp
  rwa [hcast1, hcast2] at henn

/-- **Hölder integrability of the Lieb pairing**: for any
$v \in L^\infty(\Omega) + L^{3/2}(\Omega)$ and $\rho \in L^1(\Omega) \cap L^3(\Omega)$,
the product $v \cdot \rho$ is $\mu$-integrable. -/
theorem integrable_mul_of_memLiebSpaces {v ρ : Ω → ℝ}
    (hv : MemLiebPotentialSpace μ v) (hρ : MemLiebDensitySpace μ ρ) :
    Integrable (fun r ↦ v r * ρ r) μ := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hveq⟩ := hv
  have h₁ : Integrable (fun r ↦ v₁ r * ρ r) μ := hv₁.integrable_mul hρ.1
  have h₂ : Integrable (fun r ↦ v₂ r * ρ r) μ := by
    have : ENNReal.HolderTriple (3 / 2 : ℝ≥0∞) 3 1 := holderTriple_three_halves_three
    exact hv₂.integrable_mul hρ.2
  refine (h₁.add h₂).congr ?_
  filter_upwards [hveq] with r hvr
  simp only [Pi.add_apply, hvr, add_mul]

/-- The Lieb density space $X_\rho = L^1(\Omega) \cap L^3(\Omega)$ as an $\mathbb{R}$-submodule
of almost-everywhere equal measurable functions `Ω →ₘ[μ] ℝ`. -/
def liebDensitySubmodule : Submodule ℝ (Ω →ₘ[μ] ℝ) where
  carrier := {ρ | MemLiebDensitySpace μ ρ}
  zero_mem' := (memLiebDensitySpace_zero μ).congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {ρ₁ ρ₂} h₁ h₂ := (h₁.add h₂).congr_ae (AEEqFun.coeFn_add ρ₁ ρ₂).symm
  smul_mem' c {ρ} h := (h.smul c).congr_ae (AEEqFun.coeFn_smul c ρ).symm

/-- Membership characterization for `liebDensitySubmodule`. -/
@[simp]
theorem mem_liebDensitySubmodule_iff (ρ : Ω →ₘ[μ] ℝ) :
    ρ ∈ liebDensitySubmodule μ ↔ MemLiebDensitySpace μ ρ :=
  Iff.rfl

/-- The Lieb potential space $X_v = L^\infty(\Omega) + L^{3/2}(\Omega)$ as an
$\mathbb{R}$-submodule of almost-everywhere equal measurable functions `Ω →ₘ[μ] ℝ`. -/
def liebPotentialSubmodule : Submodule ℝ (Ω →ₘ[μ] ℝ) where
  carrier := {v | MemLiebPotentialSpace μ v}
  zero_mem' := (memLiebPotentialSpace_zero μ).congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {v₁ v₂} h₁ h₂ := (h₁.add h₂).congr_ae (AEEqFun.coeFn_add v₁ v₂).symm
  smul_mem' c {v} h := (h.smul c).congr_ae (AEEqFun.coeFn_smul c v).symm

/-- Membership characterization for `liebPotentialSubmodule`. -/
@[simp]
theorem mem_liebPotentialSubmodule_iff (v : Ω →ₘ[μ] ℝ) :
    v ∈ liebPotentialSubmodule μ ↔ MemLiebPotentialSpace μ v :=
  Iff.rfl

/-- Canonical bilinear pairing
$\langle v, \rho \rangle = \int v(\mathbf{r})\rho(\mathbf{r})\,\mathrm{d}\mathbf{r}$
between `liebPotentialSubmodule μ` and `liebDensitySubmodule μ`. -/
def liebPairingLinear :
    liebPotentialSubmodule μ →ₗ[ℝ] liebDensitySubmodule μ →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun ρ ↦ spatialPairing μ v.1 ρ.1
      map_add' := fun ρ₁ ρ₂ ↦ by
        have h12 : (((ρ₁ + ρ₂ : liebDensitySubmodule μ).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
            (ρ₁.1 : Ω → ℝ) + (ρ₂.1 : Ω → ℝ) :=
          AEEqFun.coeFn_add ρ₁.1 ρ₂.1
        calc
          spatialPairing μ v.1 ((ρ₁ + ρ₂ : liebDensitySubmodule μ).1)
              = spatialPairing μ v.1 ((ρ₁.1 : Ω → ℝ) + (ρ₂.1 : Ω → ℝ)) :=
                spatialPairing_congr_ae μ EventuallyEq.rfl h12
          _ = spatialPairing μ v.1 ρ₁.1 + spatialPairing μ v.1 ρ₂.1 :=
              spatialPairing_add_right μ
                (integrable_mul_of_memLiebSpaces μ v.2 ρ₁.2)
                (integrable_mul_of_memLiebSpaces μ v.2 ρ₂.2)
      map_smul' := fun c ρ ↦ by
        have hc : (((c • ρ : liebDensitySubmodule μ).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
            c • (ρ.1 : Ω → ℝ) :=
          AEEqFun.coeFn_smul c ρ.1
        simp only [RingHom.id_apply, smul_eq_mul]
        calc
          spatialPairing μ v.1 ((c • ρ : liebDensitySubmodule μ).1)
              = spatialPairing μ v.1 (c • (ρ.1 : Ω → ℝ)) :=
                spatialPairing_congr_ae μ EventuallyEq.rfl hc
          _ = c * spatialPairing μ v.1 ρ.1 :=
              spatialPairing_smul_right μ c _ _ }
  map_add' v₁ v₂ := by
    ext ρ
    have h12 : (((v₁ + v₂ : liebPotentialSubmodule μ).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
        (v₁.1 : Ω → ℝ) + (v₂.1 : Ω → ℝ) :=
      AEEqFun.coeFn_add v₁.1 v₂.1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    calc
      spatialPairing μ ((v₁ + v₂ : liebPotentialSubmodule μ).1) ρ.1
          = spatialPairing μ ((v₁.1 : Ω → ℝ) + (v₂.1 : Ω → ℝ)) ρ.1 :=
            spatialPairing_congr_ae μ h12 EventuallyEq.rfl
      _ = spatialPairing μ v₁.1 ρ.1 + spatialPairing μ v₂.1 ρ.1 :=
          spatialPairing_add_left μ
            (integrable_mul_of_memLiebSpaces μ v₁.2 ρ.2)
            (integrable_mul_of_memLiebSpaces μ v₂.2 ρ.2)
  map_smul' c v := by
    ext ρ
    have hc : (((c • v : liebPotentialSubmodule μ).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
        c • (v.1 : Ω → ℝ) :=
      AEEqFun.coeFn_smul c v.1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul]
    calc
      spatialPairing μ ((c • v : liebPotentialSubmodule μ).1) ρ.1
          = spatialPairing μ (c • (v.1 : Ω → ℝ)) ρ.1 :=
            spatialPairing_congr_ae μ hc EventuallyEq.rfl
      _ = c * spatialPairing μ v.1 ρ.1 :=
          spatialPairing_smul_left μ c _ _

/-- Evaluation formula for `liebPairingLinear`. -/
@[simp]
theorem liebPairingLinear_apply
    (v : liebPotentialSubmodule μ) (ρ : liebDensitySubmodule μ) :
    liebPairingLinear μ v ρ = spatialPairing μ v.1 ρ.1 := by
  rfl

end LiebSpaces

/-! ### 2. Constrained-Search Universal Functional -/

section ConstrainedSearch

variable {State Xv Xρ : Type*}

/-- The constrained-search (Levy–Lieb) universal functional
$F[\rho] := \inf_{\Gamma \mapsto \rho} \mathrm{Tr}\!\bigl(\Gamma(\hat{T} + \hat{W})\bigr)$,
defined as the extended-real infimum of `internalEnergy Γ` over all states `Γ` with
`densityOf Γ = ρ`. -/
def constrainedSearchFunctional
    (densityOf : State → Xρ) (internalEnergy : State → EReal) (ρ : Xρ) : EReal :=
  ⨅ (Γ : State) (_ : densityOf Γ = ρ), internalEnergy Γ

/-- Unapplied defining formula for `constrainedSearchFunctional`. -/
theorem constrainedSearchFunctional_def
    (densityOf : State → Xρ) (internalEnergy : State → EReal) :
    constrainedSearchFunctional densityOf internalEnergy =
      fun ρ ↦ ⨅ (Γ : State) (_ : densityOf Γ = ρ), internalEnergy Γ := by
  rfl

/-- Evaluation formula for `constrainedSearchFunctional`. -/
@[simp]
theorem constrainedSearchFunctional_apply
    (densityOf : State → Xρ) (internalEnergy : State → EReal) (ρ : Xρ) :
    constrainedSearchFunctional densityOf internalEnergy ρ =
      ⨅ (Γ : State) (_ : densityOf Γ = ρ), internalEnergy Γ := by
  rfl

/-- Variational upper bound: any state `Γ` realizing density `ρ` bounds
`constrainedSearchFunctional densityOf internalEnergy ρ` from above. -/
theorem constrainedSearchFunctional_le_of_mapsTo
    (densityOf : State → Xρ) (internalEnergy : State → EReal)
    {Γ : State} {ρ : Xρ} (hΓ : densityOf Γ = ρ) :
    constrainedSearchFunctional densityOf internalEnergy ρ ≤ internalEnergy Γ :=
  iInf₂_le Γ hΓ

/-- Lower bound characterization for `constrainedSearchFunctional`. -/
theorem le_constrainedSearchFunctional_iff
    (densityOf : State → Xρ) (internalEnergy : State → EReal)
    {ρ : Xρ} {a : EReal} :
    a ≤ constrainedSearchFunctional densityOf internalEnergy ρ ↔
      ∀ Γ : State, densityOf Γ = ρ → a ≤ internalEnergy Γ :=
  le_iInf₂_iff

/-- Two-step variational principle: minimizing
$\mathrm{Tr}(\Gamma(\hat{T}+\hat{W})) + \langle v, \rho_\Gamma \rangle$
over states $\Gamma$ coincides with minimizing $F[\rho] + \langle v, \rho \rangle$ over
densities $\rho$. -/
theorem iInf_add_pairing_eq_iInf_constrainedSearchFunctional
    [AddCommMonoid Xv] [Module ℝ Xv] [AddCommMonoid Xρ] [Module ℝ Xρ]
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ)
    (densityOf : State → Xρ) (internalEnergy : State → EReal) (v : Xv) :
    (⨅ Γ : State, (internalEnergy Γ + (B v (densityOf Γ) : EReal))) =
      ⨅ ρ : Xρ, (constrainedSearchFunctional densityOf internalEnergy ρ + (B v ρ : EReal)) := by
  have hterm : ∀ ρ : Xρ,
      constrainedSearchFunctional densityOf internalEnergy ρ + (B v ρ : EReal) =
        ⨅ (Γ : State) (_ : densityOf Γ = ρ), (internalEnergy Γ + (B v ρ : EReal)) := by
    intro ρ
    have hsub := EReal.iInf_sub_coe
      (fun Γ : {Γ : State // densityOf Γ = ρ} ↦ internalEnergy Γ.1) (-B v ρ)
    simpa only [constrainedSearchFunctional, iInf_subtype', sub_eq_add_neg, EReal.coe_neg,
      neg_neg] using hsub.symm
  simp_rw [hterm]
  rw [iInf_comm]
  refine iInf_congr fun Γ ↦ ?_
  exact (@iInf_iInf_eq_right EReal Xρ _ (densityOf Γ)
    (fun ρ (_ : densityOf Γ = ρ) ↦ internalEnergy Γ + (B v ρ : EReal))).symm

end ConstrainedSearch

/-! ### 3. Source-Side Energy Functional and Legendre–Fenchel Duality -/

section Duality

variable {Xv Xρ : Type*} [AddCommGroup Xv] [Module ℝ Xv] [AddCommGroup Xρ] [Module ℝ Xρ]

/-- Source-side ground-state energy functional
$E[v] = \inf_\rho \{F[\rho] + \langle v, \rho \rangle\}$ associated with a universal functional
$F : X_\rho \to \overline{\mathbb{R}}$ and bilinear pairing
$B(v, \rho) = \langle v, \rho \rangle$. -/
def sourceEnergy (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (v : Xv) : EReal :=
  ⨅ ρ : Xρ, (F ρ + (B v ρ : EReal))

/-- Unapplied defining formula for `sourceEnergy`. -/
theorem sourceEnergy_def (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) :
    sourceEnergy B F = fun v ↦ ⨅ ρ : Xρ, (F ρ + (B v ρ : EReal)) := by
  rfl

/-- Evaluation formula for `sourceEnergy`. -/
@[simp]
theorem sourceEnergy_apply (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (v : Xv) :
    sourceEnergy B F v = ⨅ ρ : Xρ, (F ρ + (B v ρ : EReal)) := by
  rfl

/-- Dual reconstruction of the universal functional from the energy functional:
$F^*[v \mapsto E[v]](\rho) = \sup_v \{E[v] - \langle v, \rho \rangle\}$. -/
def dualUniversalFunctional
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (E : Xv → EReal) (ρ : Xρ) : EReal :=
  ⨆ v : Xv, (E v - (B v ρ : EReal))

/-- Unapplied defining formula for `dualUniversalFunctional`. -/
theorem dualUniversalFunctional_def (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (E : Xv → EReal) :
    dualUniversalFunctional B E = fun ρ ↦ ⨆ v : Xv, (E v - (B v ρ : EReal)) := by
  rfl

/-- Evaluation formula for `dualUniversalFunctional`. -/
@[simp]
theorem dualUniversalFunctional_apply
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (E : Xv → EReal) (ρ : Xρ) :
    dualUniversalFunctional B E ρ = ⨆ v : Xv, (E v - (B v ρ : EReal)) := by
  rfl

private theorem coe_neg_sub_ereal_eq_neg_add_coe (r : ℝ) (a : EReal) :
    ((-r : ℝ) : EReal) - a = -(a + (r : EReal)) := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg]
    congr 1
    ring

private theorem neg_sub_coe_eq_coe_neg_sub (b : EReal) (r : ℝ) :
    (-b) - (r : EReal) = ((-r : ℝ) : EReal) - b := by
  induction b using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1
    ring

private theorem neg_le_neg_add_coe_neg_iff (a b : EReal) (r : ℝ) :
    -a ≤ -b + ((-r : ℝ) : EReal) ↔ b + (r : EReal) ≤ a := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => simp
    | top => simp
    | coe y => simp [← EReal.coe_neg, ← EReal.coe_add]
  | top => simp
  | coe x =>
    induction b using EReal.rec with
    | bot => simp
    | top => simp
    | coe y =>
      simp only [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- **Exact Legendre–Fenchel representation of `sourceEnergy`**:
$E[v] = -F^*(-v)$ unconditionally for every $F : X_\rho \to \overline{\mathbb{R}}$. -/
theorem sourceEnergy_eq_neg_fenchelConjugate
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (v : Xv) :
    sourceEnergy B F v = -TauCeti.fenchelConjugate B.flip F (-v) := by
  rw [TauCeti.fenchelConjugate_apply, sourceEnergy_apply]
  have hneg : ∀ ρ : Xρ, (B.flip ρ (-v) : EReal) - F ρ = -(F ρ + (B v ρ : EReal)) := by
    intro ρ
    rw [LinearMap.flip_apply, map_neg, LinearMap.neg_apply]
    exact coe_neg_sub_ereal_eq_neg_add_coe (B v ρ) (F ρ)
  simp_rw [hneg]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    refine iSup_le fun ρ ↦ ?_
    rw [EReal.neg_le, neg_neg]
    exact iInf_le (fun ρ' ↦ F ρ' + (B v ρ' : EReal)) ρ
  · refine le_iInf fun ρ ↦ ?_
    rw [EReal.neg_le]
    exact le_iSup (fun ρ' ↦ -(F ρ' + (B v ρ' : EReal))) ρ

/-- **Biconjugate representation of `dualUniversalFunctional`**:
$\sup_v \{E[v] - \langle v, \rho \rangle\} = F^{**}(\rho)$ unconditionally. -/
theorem dualUniversalFunctional_sourceEnergy_eq_biconjugate
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (ρ : Xρ) :
    dualUniversalFunctional B (sourceEnergy B F) ρ =
      TauCeti.fenchelConjugate B (TauCeti.fenchelConjugate B.flip F) ρ := by
  rw [dualUniversalFunctional_apply, TauCeti.fenchelConjugate_apply]
  refine ((Equiv.neg Xv).iSup_congr fun v ↦ ?_).symm
  rw [Equiv.neg_apply, sourceEnergy_eq_neg_fenchelConjugate, neg_neg, map_neg,
    LinearMap.neg_apply]
  have h := neg_sub_coe_eq_coe_neg_sub (TauCeti.fenchelConjugate B.flip F v) (-B v ρ)
  rwa [neg_neg] at h

/-- Variational upper bound for the source energy:
$E[v] \le F[\rho] + \langle v, \rho \rangle$. -/
theorem sourceEnergy_le_add
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (v : Xv) (ρ : Xρ) :
    sourceEnergy B F v ≤ F ρ + (B v ρ : EReal) :=
  iInf_le (fun ρ' ↦ F ρ' + (B v ρ' : EReal)) ρ

/-- Weak duality bound: $\sup_v \{E[v] - \langle v, \rho \rangle\} \le F[\rho]$. -/
theorem dualUniversalFunctional_sourceEnergy_le
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (ρ : Xρ) :
    dualUniversalFunctional B (sourceEnergy B F) ρ ≤ F ρ := by
  rw [dualUniversalFunctional_sourceEnergy_eq_biconjugate]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_le B.flip F ρ

/-- **Concavity of `sourceEnergy`**: the negative energy $-E[v]$ has convex real epigraph. -/
theorem convex_epigraph_neg_sourceEnergy
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) :
    Convex ℝ {p : Xv × ℝ | -sourceEnergy B F p.1 ≤ (p.2 : EReal)} := by
  have hconv := TauCeti.convex_epigraph_fenchelConjugate B.flip F
  have hmap : {p : Xv × ℝ | -sourceEnergy B F p.1 ≤ (p.2 : EReal)} =
      (fun p : Xv × ℝ ↦ (-p.1, p.2)) ⁻¹'
        {q : Xv × ℝ | TauCeti.fenchelConjugate B.flip F q.1 ≤ (q.2 : EReal)} := by
    ext ⟨v, r⟩
    change -sourceEnergy B F v ≤ (r : EReal) ↔
      TauCeti.fenchelConjugate B.flip F (-v) ≤ (r : EReal)
    rw [sourceEnergy_eq_neg_fenchelConjugate, neg_neg]
  rw [hmap]
  exact hconv.linear_preimage
    ((-LinearMap.id : Xv →ₗ[ℝ] Xv).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

/-- **Legendre–Fenchel biconjugacy** (Eq. `eq:duality_pair`, second identity):
when $F$ has convex real epigraph, is lower semicontinuous, never takes the value $\bot$, and the
pairing $B$ represents every continuous linear functional on $X_\rho$,
$$F[\rho] = \sup_v \{E[v] - \langle v, \rho \rangle\}.$$ -/
theorem dualUniversalFunctional_sourceEnergy_eq
    [TopologicalSpace Xρ] [IsTopologicalAddGroup Xρ] [ContinuousSMul ℝ Xρ]
    [LocallyConvexSpace ℝ Xρ]
    {B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : Xρ →L[ℝ] ℝ, ∃ v : Xv, ∀ ρ : Xρ, B v ρ = ℓ ρ)
    {F : Xρ → EReal}
    (hF_conv : Convex ℝ {p : Xρ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hF_bot : ∀ ρ : Xρ, F ρ ≠ ⊥) :
    dualUniversalFunctional B (sourceEnergy B F) = F := by
  ext ρ
  rw [dualUniversalFunctional_sourceEnergy_eq_biconjugate]
  have hB' : ∀ ℓ : Xρ →L[ℝ] ℝ, ∃ v : Xv, ∀ r : Xρ, B.flip r v = ℓ r := hB
  exact congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB' hF_conv hF_lsc hF_bot) ρ

/-! ### 4. Superdifferential–Subdifferential Reciprocity -/

/-- Concave superdifferential $\partial^+ E[v]$ of $E : X_v \to \overline{\mathbb{R}}$ at $v$:
$\rho \in \partial^+ E[v]$ iff $E[v]$ is finite and
$E[v'] \le E[v] + \langle v' - v, \rho \rangle$ for all $v' \in X_v$. -/
def superdifferential
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (E : Xv → EReal) (v : Xv) : Set Xρ :=
  {ρ | E v ≠ ⊥ ∧ E v ≠ ⊤ ∧ ∀ v', E v' ≤ E v + (B (v' - v) ρ : EReal)}

/-- Defining characterization of `superdifferential`. -/
@[simp]
theorem mem_superdifferential_iff
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (E : Xv → EReal) (v : Xv) (ρ : Xρ) :
    ρ ∈ superdifferential B E v ↔
      E v ≠ ⊥ ∧ E v ≠ ⊤ ∧ ∀ v', E v' ≤ E v + (B (v' - v) ρ : EReal) :=
  Iff.rfl

/-- Supergradients of `sourceEnergy B F` at `v` coincide with subgradients of the conjugate
`TauCeti.fenchelConjugate B.flip F` at `-v`. -/
theorem mem_superdifferential_sourceEnergy_iff_mem_subdifferential_conjugate
    (B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ) (F : Xρ → EReal) (v : Xv) (ρ : Xρ) :
    ρ ∈ superdifferential B (sourceEnergy B F) v ↔
      ρ ∈ TauCeti.subdifferential B (TauCeti.fenchelConjugate B.flip F) (-v) := by
  rw [mem_superdifferential_iff, TauCeti.mem_subdifferential_iff]
  simp only [sourceEnergy_eq_neg_fenchelConjugate, ne_eq, EReal.neg_eq_bot_iff,
    EReal.neg_eq_top_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun w' ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun v' ↦ ?_⟩⟩
  · have h := h3 (-w')
    rw [neg_neg] at h
    have hlin : B (-w' - v) ρ = -B (w' - -v) ρ := by
      have heq : -w' - v = -(w' - -v) := by abel
      rw [heq, map_neg, LinearMap.neg_apply]
    rw [hlin] at h
    exact (neg_le_neg_add_coe_neg_iff _ _ _).1 h
  · have h := h3 (-v')
    have hlin : B (-v' - -v) ρ = -B (v' - v) ρ := by
      have heq : -v' - -v = -(v' - v) := by abel
      rw [heq, map_neg, LinearMap.neg_apply]
    rw [hlin] at h
    have h' := (neg_le_neg_add_coe_neg_iff _ _ _).2 h
    simpa only [neg_neg] using h'

/-- **Superdifferential–subdifferential duality** (Eq. `eq:subgradient_pair`):
at any density $\rho$ where $F$ agrees with its biconjugate (in particular, everywhere under the
Fenchel–Moreau hypotheses),
$$\rho \in \partial^+ E[v] \iff -v \in \partial F[\rho].$$ -/
theorem mem_superdifferential_sourceEnergy_iff_neg_mem_subdifferential
    {B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ} {F : Xρ → EReal} {v : Xv} {ρ : Xρ}
    (hbiconj : dualUniversalFunctional B (sourceEnergy B F) ρ = F ρ) :
    ρ ∈ superdifferential B (sourceEnergy B F) v ↔
      -v ∈ TauCeti.subdifferential B.flip F ρ := by
  rw [dualUniversalFunctional_sourceEnergy_eq_biconjugate] at hbiconj
  rw [mem_superdifferential_sourceEnergy_iff_mem_subdifferential_conjugate]
  exact TauCeti.mem_subdifferential_fenchelConjugate_iff B.flip hbiconj

/-- **Variational ground-state optimality**: when $\rho \in \partial^+ E[v]$ and $F$ equals its
biconjugate at $\rho$, the infimum in
$E[v] = \inf_{\rho'} \{F[\rho'] + \langle v, \rho' \rangle\}$
is attained at $\rho$: $F[\rho] + \langle v, \rho \rangle = E[v]$. -/
theorem add_pairing_eq_sourceEnergy_of_mem_superdifferential
    {B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ} {F : Xρ → EReal} {v : Xv} {ρ : Xρ}
    (hbiconj : dualUniversalFunctional B (sourceEnergy B F) ρ = F ρ)
    (hsup : ρ ∈ superdifferential B (sourceEnergy B F) v) :
    F ρ + (B v ρ : EReal) = sourceEnergy B F v := by
  have hsub : -v ∈ TauCeti.subdifferential B.flip F ρ :=
    (mem_superdifferential_sourceEnergy_iff_neg_mem_subdifferential hbiconj).1 hsup
  have hF_bot : F ρ ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential B.flip hsub
  have hF_top : F ρ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential B.flip hsub
  have hEv_bot : sourceEnergy B F v ≠ ⊥ := (mem_superdifferential_iff B _ v ρ).1 hsup |>.1
  have hEv_top : sourceEnergy B F v ≠ ⊤ := (mem_superdifferential_iff B _ v ρ).1 hsup |>.2.1
  have hfy := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq B.flip).1 hsub
  rw [LinearMap.flip_apply, map_neg, LinearMap.neg_apply] at hfy
  have hconj : TauCeti.fenchelConjugate B.flip F (-v) = -sourceEnergy B F v := by
    rw [sourceEnergy_eq_neg_fenchelConjugate, neg_neg]
  rw [hconj] at hfy
  set s : ℝ := (F ρ).toReal
  set r : ℝ := (sourceEnergy B F v).toReal
  have hs : F ρ = (s : EReal) := (EReal.coe_toReal hF_top hF_bot).symm
  have hr : sourceEnergy B F v = (r : EReal) := (EReal.coe_toReal hEv_top hEv_bot).symm
  rw [hs, hr] at hfy ⊢
  rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith

end Duality

/-! ### 5. Regular Differentiable Regime -/

section SmoothDuality

private theorem hasDerivAt_eq_of_sub_le_mul
    {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (hle : ∀ t : ℝ, g t - g 0 ≤ t * c) :
    d = c := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ ne_of_gt ht
  have hpos : d ≤ c := by
    have htend : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_field, sub_zero, div_le_iff₀ ht]
    linarith [hle t]
  have hneg : c ≤ d := by
    have hg_neg : HasDerivAt (fun t : ℝ ↦ g (-t)) (-d) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa only [neg_zero] using hg) h0
      simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
    have htend : Tendsto (slope (fun t ↦ g (-t)) 0) (𝓝[>] 0) (𝓝 (-d)) :=
      (hasDerivAt_iff_tendsto_slope.1 hg_neg).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    have hle_neg : -d ≤ -c := by
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, neg_zero, sub_zero, div_le_iff₀ ht]
      linarith [hle (-t)]
    linarith
  exact le_antisymm hpos hneg

/-- **First smooth variational-derivative identity** (Eq. `eq:duality_differential_pair`, line 1):
in the regular Fréchet-differentiable regime, any supergradient $\rho \in \partial^+ E[v]$
represents the functional derivative $\delta E[v] / \delta v = \rho$:
$\mathrm{D}E[v](w) = \langle w, \rho \rangle$ for all $w \in X_v$. -/
theorem hasFDerivAt_eq_pairing_of_mem_superdifferential
    {Xv Xρ : Type*} [NormedAddCommGroup Xv] [NormedSpace ℝ Xv]
    [AddCommGroup Xρ] [Module ℝ Xρ]
    {B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ}
    {E_real : Xv → ℝ} {dE : Xv →L[ℝ] ℝ} {v : Xv} {ρ : Xρ}
    (hE : HasFDerivAt E_real dE v)
    (hsup : ρ ∈ superdifferential B (fun u ↦ (E_real u : EReal)) v)
    (w : Xv) :
    dE w = B w ρ := by
  have hline : HasDerivAt (fun t : ℝ ↦ E_real (v + t • w)) (dE w) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
      simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w).const_add v
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa only [zero_smul, add_zero] using hE) hcurve
    simpa only [Function.comp_def, ContinuousLinearMap.map_smul, one_smul] using hcomp
  refine hasDerivAt_eq_of_sub_le_mul hline fun t ↦ ?_
  have hbound := ((mem_superdifferential_iff B _ v ρ).1 hsup).2.2 (v + t • w)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at hbound
  simp only [zero_smul, add_zero]
  linarith

/-- **Second smooth variational-derivative identity**
(Eq. `eq:duality_differential_pair`, line 2):
in the regular Fréchet-differentiable regime, any negative potential $-v \in \partial F[\rho]$
represents the functional derivative $\delta F[\rho] / \delta \rho = -v$:
$\mathrm{D}F[\rho](\eta) = -\langle v, \eta \rangle$ for all $\eta \in X_\rho$. -/
theorem hasFDerivAt_eq_neg_pairing_of_neg_mem_subdifferential
    {Xv Xρ : Type*} [AddCommGroup Xv] [Module ℝ Xv]
    [NormedAddCommGroup Xρ] [NormedSpace ℝ Xρ]
    {B : Xv →ₗ[ℝ] Xρ →ₗ[ℝ] ℝ}
    {F_real : Xρ → ℝ} {dF : Xρ →L[ℝ] ℝ} {ρ : Xρ} {v : Xv}
    (hF : HasFDerivAt F_real dF ρ)
    (hsub : -v ∈ TauCeti.subdifferential B.flip (fun η ↦ (F_real η : EReal)) ρ)
    (η : Xρ) :
    dF η = -B v η := by
  have hline : HasDerivAt (fun t : ℝ ↦ F_real (ρ + t • η)) (dF η) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ ρ + t • η) η 0 := by
      simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) η).const_add ρ
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa only [zero_smul, add_zero] using hF) hcurve
    simpa only [Function.comp_def, ContinuousLinearMap.map_smul, one_smul] using hcomp
  have hneg : -dF η = B v η := by
    refine hasDerivAt_eq_of_sub_le_mul hline.neg fun t ↦ ?_
    have hbound := TauCeti.add_le_of_mem_subdifferential B.flip hsub (ρ + t • η)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, LinearMap.flip_apply,
      map_neg, LinearMap.neg_apply, map_smul, smul_eq_mul] at hbound
    simp only [Pi.neg_apply, zero_smul, add_zero]
    linarith
  linarith

end SmoothDuality

end Papers.arxiv_2604_25215

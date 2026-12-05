module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Clean Finite-Window Defect Spaces, Quotient Geometry, and Computational Detectors

This module formalizes clean finite-window defect spaces, quotient geometry, and the observation,
adjacent-scale reproduction, and positively homogeneous tax detectors from Runlong Yu,
*Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects*
(`arXiv:2606.15456v1`), proved under standard Lean axioms.

Given a finite dyadic window $\Lambda = \{k_0, \ldots, k_0 + L\} \subset \mathbb{Z}$, a
finite-dimensional clean defect space $\mathcal{D}_\Lambda^{\mathrm{cl}} \simeq
\prod_{k \in \Lambda} \mathcal{D}_k^{\mathrm{cl}}$, a linear constraint subspace
$\mathcal{K}_\Lambda^{\mathrm{cl}} \subset \mathcal{D}_\Lambda^{\mathrm{cl}}$, and a clean gauge
subspace $\Gamma_\Lambda^{\mathrm{cl}} \subset \mathcal{K}_\Lambda^{\mathrm{cl}}$, we construct the
quotient distance $\mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}})$, prove compactness
of the quotient unit sphere $S_\Lambda^{\mathrm{cl}}$, assemble the observation, adjacent-scale
reproduction, and tax channels into the computational detector
$\mathcal{M}_\Lambda^{\mathrm{comp}}$, establish affine gauge-coset invariance and quotient descent,
and define the computational anti-phantom constant $\mu_\Lambda^{\mathrm{comp}}$.

## Main declarations

- `Papers.«arxiv-2606.15456».dyadicWindow`, `Papers.«arxiv-2606.15456».adjacentWindow`: finite
  dyadic windows $\Lambda = \{k_0, \ldots, k_0 + L\}$ and adjacent-scale subsets
  $\Lambda_{\mathrm{adj}}$.
- `Papers.«arxiv-2606.15456».ScaleDefectSix`: six-component scale defect carrier
  $(U_k, P_k, R_k, \Pi_k, \Phi_k, \tau_k)$.
- `Papers.«arxiv-2606.15456».cleanGaugeAmbient`, `Papers.«arxiv-2606.15456».cleanGaugeSubspace`:
  clean gauge subspace $\Gamma_\Lambda^{\mathrm{cl}} = \mathcal{K}_\Lambda^{\mathrm{cl}} \cap
  \mathrm{Im}\, G_\Lambda^{\mathrm{cl}}$.
- `Papers.«arxiv-2606.15456».CleanQuotient`, `Papers.«arxiv-2606.15456».cleanQuotientDist`,
  `Papers.«arxiv-2606.15456».cleanQuotientDist_eq_quotient_norm`,
  `Papers.«arxiv-2606.15456».nontrivial_cleanQuotient_iff`: clean quotient space and quotient
  distance.
- `Papers.«arxiv-2606.15456».cleanQuotientSphere`,
  `Papers.«arxiv-2606.15456».finiteDimensional_cleanQuotient`,
  `Papers.«arxiv-2606.15456».isCompact_cleanQuotientSphere`,
  `Papers.«arxiv-2606.15456».cleanQuotientDist_inv_smul_eq_one`: quotient unit sphere compactness
  and distance normalization.
- `Papers.«arxiv-2606.15456».obsP`, `Papers.«arxiv-2606.15456».obsF`,
  `Papers.«arxiv-2606.15456».obsE`, `Papers.«arxiv-2606.15456».obsT`,
  `Papers.«arxiv-2606.15456».cleanRepResidual`, `Papers.«arxiv-2606.15456».CleanTaxFunctional`,
  `Papers.«arxiv-2606.15456».compDetectorSize`: observation channels, adjacent-scale reproduction
  residual, clean tax functional, and computational detector.
- `Papers.«arxiv-2606.15456».IsGaugeCompatibleDetector`,
  `Papers.«arxiv-2606.15456».isGaugeCompatibleDetector_iff_compDetectorSize_add_gauge`,
  `Papers.«arxiv-2606.15456».quotientCompDetector`, `Papers.«arxiv-2606.15456».antiphantomConst`,
  `Papers.«arxiv-2606.15456».antiphantomConst_eq_sInf_unitDist`: gauge compatibility, quotient
  detector descent, and computational anti-phantom constant $\mu_\Lambda^{\mathrm{comp}}$.

## Source correspondence

- `\label{sec:clean-spaces}`: `dyadicWindow`, `adjacentWindow`
- `\label{def:clean-defect-space}`: `ScaleDefectSix`
- `\label{def:clean-constraint-space}`: constrained subspaces `Kcl : Submodule ℝ Dcl`
- `\label{def:clean-gauge-space}`: `cleanGaugeAmbient`, `cleanGaugeSubspace`
- `\label{def:clean-quotient-distance}`: `CleanQuotient`, `cleanQuotientDist`,
  `cleanQuotientDist_eq_quotient_norm`
- `\label{conv:nontrivial-quotient}`: `nontrivial_cleanQuotient_iff`
- `\label{sec:quotient-geometry}`, `\label{lem:quotient-compactness}`: `cleanQuotientSphere`,
  `finiteDimensional_cleanQuotient`, `isCompact_cleanQuotientSphere`,
  `cleanQuotientSphere_nonempty`
- `\label{lem:distance-normalization}`: `cleanQuotientDist_inv_smul_eq_one`
- `\label{sec:detectors}`, `\label{def:clean-observation-detector}`: `obsP`, `obsF`, `obsE`, `obsT`
- `\label{def:clean-reproduction-residual}`: `cleanRepResidual`
- `\label{def:clean-tax-functional}`: `CleanTaxFunctional`
- `\label{def:computational-detector-size}`: `compDetectorSize`
- `\label{ass:clean-detector-gauge-compatibility}`: `IsGaugeCompatibleDetector`,
  `isGaugeCompatibleDetector_iff_compDetectorSize_add_gauge`
- `\label{lem:detector-continuity-homogeneity}`: `continuous_compDetectorSize`,
  `compDetectorSize_smul`, `quotientCompDetector`, `continuous_quotientCompDetector`,
  `quotientCompDetector_smul`
- `\label{def:computational-antiphantom-constant}`: `antiphantomConst`,
  `antiphantomConst_eq_sInf_unitDist`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

/-! ### Finite dyadic windows and clean defect spaces -/

section Windows

/-- The finite dyadic integer window $\{k_0, k_0 + 1, \ldots, k_0 + L\}$ of length
$L \in \mathbb{N}$ starting at scale $k_0 \in \mathbb{Z}$. -/
def dyadicWindow (k₀ : ℤ) (L : ℕ) : Finset ℤ := Finset.Icc k₀ (k₀ + (L : ℤ))

/-- Unfolding identity for `dyadicWindow`. -/
theorem dyadicWindow_def (k₀ : ℤ) (L : ℕ) :
    dyadicWindow k₀ L = Finset.Icc k₀ (k₀ + (L : ℤ)) := by rfl

@[simp, grind =]
theorem mem_dyadicWindow_iff {k₀ k : ℤ} {L : ℕ} :
    k ∈ dyadicWindow k₀ L ↔ k₀ ≤ k ∧ k ≤ k₀ + (L : ℤ) := Finset.mem_Icc

/-- Every finite dyadic window `dyadicWindow k₀ L` is nonempty, containing its base scale `k₀`. -/
theorem dyadicWindow_nonempty (k₀ : ℤ) (L : ℕ) : (dyadicWindow k₀ L).Nonempty :=
  ⟨k₀, mem_dyadicWindow_iff.mpr ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg L)⟩⟩

@[simp]
theorem card_dyadicWindow (k₀ : ℤ) (L : ℕ) : (dyadicWindow k₀ L).card = L + 1 := by
  rw [dyadicWindow_def, Int.card_Icc]; omega

/-- The subset $\Lambda_{\mathrm{adj}} = \{k \in \Lambda : k + 1 \in \Lambda\}$ of scales in a
finite window $\Lambda$ whose successor scale also lies in $\Lambda$. -/
def adjacentWindow (Λ : Finset ℤ) : Finset ℤ := Λ.filter fun k ↦ k + 1 ∈ Λ

/-- Unfolding identity for `adjacentWindow`. -/
theorem adjacentWindow_def (Λ : Finset ℤ) :
    adjacentWindow Λ = Λ.filter fun k ↦ k + 1 ∈ Λ := by rfl

@[simp, grind =]
theorem mem_adjacentWindow_iff {Λ : Finset ℤ} {k : ℤ} :
    k ∈ adjacentWindow Λ ↔ k ∈ Λ ∧ k + 1 ∈ Λ := Finset.mem_filter

/-- The adjacent-scale subset `adjacentWindow Λ` is contained in `Λ`. -/
theorem adjacentWindow_subset (Λ : Finset ℤ) : adjacentWindow Λ ⊆ Λ := Finset.filter_subset _ Λ

end Windows

section CleanSpaces

/-- Six-component schematic scale defect carrier
$d_k = (U_k, P_k, R_k, \Pi_k, \Phi_k, \tau_k)$ representing velocity, pressure, Reynolds stress,
interscale flux, energy/trace, and tax or ledger-slack coordinates at a single dyadic scale. -/
abbrev ScaleDefectSix (VU VP VR VF VE VT : Type*) : Type _ :=
  VU × VP × VR × VF × VE × VT

section GaugeAlgebra

variable {Dcl Ccl : Type*} [AddCommGroup Dcl] [Module ℝ Dcl] [AddCommGroup Ccl] [Module ℝ Ccl]

/-- The clean gauge subspace $\mathcal{K}_\Lambda^{\mathrm{cl}} \cap
\mathrm{Im}\, G_\Lambda^{\mathrm{cl}}$ viewed as an $\mathbb{R}$-linear submodule of `Dcl`. -/
def cleanGaugeAmbient (Kcl : Submodule ℝ Dcl) (Gcl : Ccl →ₗ[ℝ] Dcl) : Submodule ℝ Dcl :=
  Kcl ⊓ LinearMap.range Gcl

/-- Unfolding identity for `cleanGaugeAmbient`. -/
theorem cleanGaugeAmbient_def (Kcl : Submodule ℝ Dcl) (Gcl : Ccl →ₗ[ℝ] Dcl) :
    cleanGaugeAmbient Kcl Gcl = Kcl ⊓ LinearMap.range Gcl := by rfl

@[simp, grind =]
theorem mem_cleanGaugeAmbient_iff {Kcl : Submodule ℝ Dcl} {Gcl : Ccl →ₗ[ℝ] Dcl} {x : Dcl} :
    x ∈ cleanGaugeAmbient Kcl Gcl ↔ x ∈ Kcl ∧ x ∈ LinearMap.range Gcl := by rfl

/-- The clean gauge subspace $\Gamma_\Lambda^{\mathrm{cl}} =
\mathcal{K}_\Lambda^{\mathrm{cl}} \cap \mathrm{Im}\, G_\Lambda^{\mathrm{cl}}$ viewed as an
$\mathbb{R}$-linear submodule of the constrained clean space `↥Kcl`. -/
def cleanGaugeSubspace (Kcl : Submodule ℝ Dcl) (Gcl : Ccl →ₗ[ℝ] Dcl) : Submodule ℝ ↥Kcl :=
  (cleanGaugeAmbient Kcl Gcl).comap Kcl.subtype

/-- Unfolding identity for `cleanGaugeSubspace`. -/
theorem cleanGaugeSubspace_def (Kcl : Submodule ℝ Dcl) (Gcl : Ccl →ₗ[ℝ] Dcl) :
    cleanGaugeSubspace Kcl Gcl = (cleanGaugeAmbient Kcl Gcl).comap Kcl.subtype := by rfl

@[simp, grind =]
theorem mem_cleanGaugeSubspace_iff {Kcl : Submodule ℝ Dcl} {Gcl : Ccl →ₗ[ℝ] Dcl} {d : ↥Kcl} :
    d ∈ cleanGaugeSubspace Kcl Gcl ↔ (d : Dcl) ∈ LinearMap.range Gcl := by
  simp [cleanGaugeSubspace, cleanGaugeAmbient]

/-- Pushing `cleanGaugeSubspace Kcl Gcl` forward into `Dcl` recovers `cleanGaugeAmbient Kcl Gcl`. -/
theorem map_subtype_cleanGaugeSubspace (Kcl : Submodule ℝ Dcl) (Gcl : Ccl →ₗ[ℝ] Dcl) :
    (cleanGaugeSubspace Kcl Gcl).map Kcl.subtype = cleanGaugeAmbient Kcl Gcl := by
  rw [cleanGaugeSubspace_def]
  exact Submodule.map_comap_eq_self (by simp [cleanGaugeAmbient_def])

end GaugeAlgebra

/-- The clean quotient space $\mathcal{Q}_\Lambda^{\mathrm{cl}} =
\mathcal{K}_\Lambda^{\mathrm{cl}} / \Gamma_\Lambda^{\mathrm{cl}}$ of constrained clean defects
modulo clean gauge directions. -/
abbrev CleanQuotient {Dcl : Type*} [AddCommGroup Dcl] [Module ℝ Dcl]
    (Kcl : Submodule ℝ Dcl) (Γcl : Submodule ℝ ↥Kcl) : Type _ :=
  ↥Kcl ⧸ Γcl

/-- The clean quotient $\mathcal{Q}_\Lambda^{\mathrm{cl}}$ is nontrivial if and only if the gauge
subspace $\Gamma_\Lambda^{\mathrm{cl}}$ is a proper subspace of
$\mathcal{K}_\Lambda^{\mathrm{cl}}$. -/
theorem nontrivial_cleanQuotient_iff {Dcl : Type*} [AddCommGroup Dcl] [Module ℝ Dcl]
    {Kcl : Submodule ℝ Dcl} {Γcl : Submodule ℝ ↥Kcl} :
    Nontrivial (↥Kcl ⧸ Γcl) ↔ Γcl ≠ ⊤ :=
  Submodule.Quotient.nontrivial_iff

section QuotientDist

variable {Dcl : Type*} [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]

/-- The clean quotient distance
$\mathrm{dist}_{\mathrm{cl}}(d, \Gamma_\Lambda^{\mathrm{cl}}) =
\inf_{\gamma \in \Gamma_\Lambda^{\mathrm{cl}}} \|d - \gamma\|_{\mathrm{cl}}$ from `d : ↥Kcl` to
`Γcl`. -/
def cleanQuotientDist {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl) : ℝ :=
  sInf (Set.range fun γ : ↥Γcl ↦ ‖(d : Dcl) - ((γ : ↥Kcl) : Dcl)‖)

/-- Unfolding identity for `cleanQuotientDist`. -/
theorem cleanQuotientDist_def {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl) :
    cleanQuotientDist Γcl d =
      sInf (Set.range fun γ : ↥Γcl ↦ ‖(d : Dcl) - ((γ : ↥Kcl) : Dcl)‖) := by rfl

/-- The clean quotient distance coincides with the quotient norm of `[d]` in `↥Kcl ⧸ Γcl`. -/
theorem cleanQuotientDist_eq_quotient_norm {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl)
    (d : ↥Kcl) : cleanQuotientDist Γcl d = ‖(Submodule.Quotient.mk d : ↥Kcl ⧸ Γcl)‖ := by
  have hq : ‖(Submodule.Quotient.mk d : ↥Kcl ⧸ Γcl)‖ = sInf ((‖d + ·‖) '' (Γcl : Set ↥Kcl)) :=
    quotient_norm_mk_eq Γcl.toAddSubgroup d
  rw [cleanQuotientDist_def, hq]
  congr 1; ext r; constructor
  · rintro ⟨γ, rfl⟩; exact ⟨-(γ : ↥Kcl), neg_mem γ.2, by simp [sub_eq_add_neg]⟩
  · rintro ⟨γ, hγ, rfl⟩; exact ⟨⟨-γ, neg_mem hγ⟩, by simp [sub_eq_add_neg]⟩

/-- The clean quotient distance is nonnegative. -/
theorem cleanQuotientDist_nonneg {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl) :
    0 ≤ cleanQuotientDist Γcl d := by
  rw [cleanQuotientDist_eq_quotient_norm]; exact norm_nonneg _

@[simp, grind =]
theorem cleanQuotientDist_zero {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl) :
    cleanQuotientDist Γcl 0 = 0 := by
  rw [cleanQuotientDist_eq_quotient_norm]; simp

/-- Positive homogeneity of the clean quotient distance. -/
theorem cleanQuotientDist_smul {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl) (c : ℝ)
    (d : ↥Kcl) : cleanQuotientDist Γcl (c • d) = |c| * cleanQuotientDist Γcl d := by
  rw [cleanQuotientDist_eq_quotient_norm, cleanQuotientDist_eq_quotient_norm,
    Submodule.Quotient.mk_smul, norm_smul, Real.norm_eq_abs]

/-- Invariance of the clean quotient distance under translation by clean gauge elements. -/
theorem cleanQuotientDist_add_gauge {Kcl : Submodule ℝ Dcl} (Γcl : Submodule ℝ ↥Kcl) (d : ↥Kcl)
    {γ : ↥Kcl} (hγ : γ ∈ Γcl) : cleanQuotientDist Γcl (d + γ) = cleanQuotientDist Γcl d := by
  rw [cleanQuotientDist_eq_quotient_norm, cleanQuotientDist_eq_quotient_norm,
    Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero Γcl).mpr hγ, add_zero]

/-- For every `γ ∈ Γcl`, `cleanQuotientDist Γcl d ≤ ‖(d : Dcl) - (γ : Dcl)‖`. -/
theorem cleanQuotientDist_le_of_mem {Kcl : Submodule ℝ Dcl} {Γcl : Submodule ℝ ↥Kcl} (d : ↥Kcl)
    {γ : ↥Kcl} (hγ : γ ∈ Γcl) : cleanQuotientDist Γcl d ≤ ‖(d : Dcl) - (γ : Dcl)‖ := by
  rw [cleanQuotientDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨γ, hγ⟩, rfl⟩
  rintro _ ⟨_, rfl⟩; exact norm_nonneg _

/-- Distance normalization: rescaling a defect `d : ↥Kcl` with positive clean quotient distance by
`(cleanQuotientDist Γcl d)⁻¹` produces a representative at unit quotient distance. -/
theorem cleanQuotientDist_inv_smul_eq_one {Kcl : Submodule ℝ Dcl} {Γcl : Submodule ℝ ↥Kcl}
    {d : ↥Kcl} (hd : 0 < cleanQuotientDist Γcl d) :
    cleanQuotientDist Γcl ((cleanQuotientDist Γcl d)⁻¹ • d) = 1 := by
  rw [cleanQuotientDist_smul, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']

/-- In a finite-dimensional clean defect space, `cleanQuotientDist Γcl d = 0 ↔ d ∈ Γcl`. -/
theorem cleanQuotientDist_eq_zero_iff [FiniteDimensional ℝ Dcl] {Kcl : Submodule ℝ Dcl}
    {Γcl : Submodule ℝ ↥Kcl} {d : ↥Kcl} : cleanQuotientDist Γcl d = 0 ↔ d ∈ Γcl := by
  have : IsClosed (Γcl : Set ↥Kcl) := Submodule.isClosed_of_finiteDimensional Γcl
  rw [cleanQuotientDist_eq_quotient_norm, norm_eq_zero, Submodule.Quotient.mk_eq_zero]

/-- In a finite-dimensional clean defect space, `0 < cleanQuotientDist Γcl d ↔ d ∉ Γcl`. -/
theorem cleanQuotientDist_pos_iff [FiniteDimensional ℝ Dcl] {Kcl : Submodule ℝ Dcl}
    {Γcl : Submodule ℝ ↥Kcl} {d : ↥Kcl} : 0 < cleanQuotientDist Γcl d ↔ d ∉ Γcl := by
  rw [← cleanQuotientDist_eq_zero_iff]
  exact ⟨fun h h0 ↦ h.ne' h0,
    fun h ↦ lt_of_le_of_ne (cleanQuotientDist_nonneg Γcl d) (Ne.symm h)⟩

end QuotientDist

end CleanSpaces

/-! ### Quotient geometry and sphere compactness -/

section QuotientGeometry

variable {Dcl : Type*} [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]

/-- The unit sphere $S_\Lambda^{\mathrm{cl}} = \{q \in \mathcal{Q}_\Lambda^{\mathrm{cl}} :
\|q\| = 1\}$ of the clean quotient space `↥Kcl ⧸ Γcl`. -/
def cleanQuotientSphere (Kcl : Submodule ℝ Dcl) (Γcl : Submodule ℝ ↥Kcl) :
    Set (↥Kcl ⧸ Γcl) := {q | ‖q‖ = 1}

/-- Unfolding identity for `cleanQuotientSphere`. -/
theorem cleanQuotientSphere_def (Kcl : Submodule ℝ Dcl) (Γcl : Submodule ℝ ↥Kcl) :
    cleanQuotientSphere Kcl Γcl = {q | ‖q‖ = 1} := by rfl

@[simp, grind =]
theorem mem_cleanQuotientSphere_iff {Kcl : Submodule ℝ Dcl} {Γcl : Submodule ℝ ↥Kcl}
    {q : ↥Kcl ⧸ Γcl} : q ∈ cleanQuotientSphere Kcl Γcl ↔ ‖q‖ = 1 := by rfl

/-- The clean quotient unit sphere equals the metric sphere of radius `1` centered at `0`. -/
theorem cleanQuotientSphere_eq_sphere (Kcl : Submodule ℝ Dcl) (Γcl : Submodule ℝ ↥Kcl) :
    cleanQuotientSphere Kcl Γcl = Metric.sphere 0 1 := by
  ext q; simp [cleanQuotientSphere]

/-- Finite-dimensionality of the clean quotient space $\mathcal{Q}_\Lambda^{\mathrm{cl}}$. -/
theorem finiteDimensional_cleanQuotient [FiniteDimensional ℝ Dcl] (Kcl : Submodule ℝ Dcl)
    (Γcl : Submodule ℝ ↥Kcl) : FiniteDimensional ℝ (CleanQuotient Kcl Γcl) :=
  inferInstance

/-- Compactness of the clean quotient unit sphere $S_\Lambda^{\mathrm{cl}}$ in a finite-dimensional
clean defect space. -/
theorem isCompact_cleanQuotientSphere [FiniteDimensional ℝ Dcl] (Kcl : Submodule ℝ Dcl)
    (Γcl : Submodule ℝ ↥Kcl) : IsCompact (cleanQuotientSphere Kcl Γcl) := by
  have : IsClosed (Γcl : Set ↥Kcl) := Submodule.isClosed_of_finiteDimensional Γcl
  have : ProperSpace (↥Kcl ⧸ Γcl) := FiniteDimensional.proper_real (↥Kcl ⧸ Γcl)
  rw [cleanQuotientSphere_eq_sphere]; exact isCompact_sphere 0 1

/-- In the nontrivial quotient regime, the clean quotient unit sphere is nonempty. -/
theorem cleanQuotientSphere_nonempty [FiniteDimensional ℝ Dcl] {Kcl : Submodule ℝ Dcl}
    {Γcl : Submodule ℝ ↥Kcl} [Nontrivial (↥Kcl ⧸ Γcl)] :
    (cleanQuotientSphere Kcl Γcl).Nonempty := by
  have : IsClosed (Γcl : Set ↥Kcl) := Submodule.isClosed_of_finiteDimensional Γcl
  obtain ⟨q, hq⟩ := exists_ne (0 : ↥Kcl ⧸ Γcl)
  have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  refine ⟨‖q‖⁻¹ • q, ?_⟩
  rw [mem_cleanQuotientSphere_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']

end QuotientGeometry

/-! ### Observation, reproduction, and tax detectors -/

section ObservationChannels

variable {Dcl YP YF YE YT Yobs : Type*}
  [AddCommGroup Dcl] [Module ℝ Dcl]
  [AddCommGroup YP] [Module ℝ YP] [AddCommGroup YF] [Module ℝ YF]
  [AddCommGroup YE] [Module ℝ YE] [AddCommGroup YT] [Module ℝ YT]
  [AddCommGroup Yobs] [Module ℝ Yobs] {Kcl : Submodule ℝ Dcl}

/-- Pressure observation channel $O_\Lambda^P : \mathcal{K}_\Lambda^{\mathrm{cl}} \to
\mathcal{Y}_\Lambda^P$ extracted from `Ocl` via `obsEquiv`. -/
def obsP (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) : ↥Kcl →ₗ[ℝ] YP :=
  (LinearMap.fst ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl)

/-- Unfolding identity for `obsP`. -/
theorem obsP_def (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) :
    obsP obsEquiv Ocl =
      (LinearMap.fst ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl) := by rfl

@[simp, grind =]
theorem obsP_apply (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (d : ↥Kcl) : obsP obsEquiv Ocl d = (obsEquiv (Ocl d)).1 := by rfl

/-- Interscale flux observation channel $O_\Lambda^F : \mathcal{K}_\Lambda^{\mathrm{cl}} \to
\mathcal{Y}_\Lambda^F$ extracted from `Ocl` via `obsEquiv`. -/
def obsF (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) : ↥Kcl →ₗ[ℝ] YF :=
  (LinearMap.fst ℝ YF (YE × YT)).comp
    ((LinearMap.snd ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl))

/-- Unfolding identity for `obsF`. -/
theorem obsF_def (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) :
    obsF obsEquiv Ocl =
      (LinearMap.fst ℝ YF (YE × YT)).comp
        ((LinearMap.snd ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl)) := by rfl

@[simp, grind =]
theorem obsF_apply (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (d : ↥Kcl) : obsF obsEquiv Ocl d = (obsEquiv (Ocl d)).2.1 := by rfl

/-- Energy or dissipation observation channel $O_\Lambda^E : \mathcal{K}_\Lambda^{\mathrm{cl}} \to
\mathcal{Y}_\Lambda^E$ extracted from `Ocl` via `obsEquiv`. -/
def obsE (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) : ↥Kcl →ₗ[ℝ] YE :=
  (LinearMap.fst ℝ YE YT).comp
    ((LinearMap.snd ℝ YF (YE × YT)).comp
      ((LinearMap.snd ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl)))

/-- Unfolding identity for `obsE`. -/
theorem obsE_def (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) :
    obsE obsEquiv Ocl =
      (LinearMap.fst ℝ YE YT).comp
        ((LinearMap.snd ℝ YF (YE × YT)).comp
          ((LinearMap.snd ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl))) := by rfl

@[simp, grind =]
theorem obsE_apply (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (d : ↥Kcl) : obsE obsEquiv Ocl d = (obsEquiv (Ocl d)).2.2.1 := by rfl

/-- Trace or adjoint-trace observation channel $O_\Lambda^T : \mathcal{K}_\Lambda^{\mathrm{cl}} \to
\mathcal{Y}_\Lambda^T$ extracted from `Ocl` via `obsEquiv`. -/
def obsT (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) : ↥Kcl →ₗ[ℝ] YT :=
  (LinearMap.snd ℝ YE YT).comp
    ((LinearMap.snd ℝ YF (YE × YT)).comp
      ((LinearMap.snd ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl)))

/-- Unfolding identity for `obsT`. -/
theorem obsT_def (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs) :
    obsT obsEquiv Ocl =
      (LinearMap.snd ℝ YE YT).comp
        ((LinearMap.snd ℝ YF (YE × YT)).comp
          ((LinearMap.snd ℝ YP (YF × YE × YT)).comp (obsEquiv.toLinearMap.comp Ocl))) := by rfl

@[simp, grind =]
theorem obsT_apply (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (d : ↥Kcl) : obsT obsEquiv Ocl d = (obsEquiv (Ocl d)).2.2.2 := by rfl

/-- Coordinate decomposition of `obsEquiv (Ocl d)` into its four observation channels. -/
theorem obsEquiv_apply_eq (obsEquiv : Yobs ≃ₗ[ℝ] YP × YF × YE × YT) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (d : ↥Kcl) :
    obsEquiv (Ocl d) =
      (obsP obsEquiv Ocl d, obsF obsEquiv Ocl d, obsE obsEquiv Ocl d, obsT obsEquiv Ocl d) := by rfl

end ObservationChannels

section ReproductionAndTax

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl : Type*} [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl] {Kcl : Submodule ℝ Dcl}

/-- Clean adjacent-scale reproduction residual
$\mathrm{Rep}_\Lambda^{\mathrm{cl}}(d) =
\left(\sum_{k \in \Lambda_{\mathrm{adj}}} \|d_{k+1} - R_k^{\mathrm{cl}} d_k\|^2\right)^{1/2}$. -/
def cleanRepResidual (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (d : ↥Kcl) : ℝ :=
  Real.sqrt (∑ k ∈ (adjacentWindow Λ).attach,
    ‖coordEquiv (d : Dcl) ⟨k.1 + 1, (mem_adjacentWindow_iff.mp k.2).2⟩ -
      Rcl k.1 (coordEquiv (d : Dcl) ⟨k.1, (mem_adjacentWindow_iff.mp k.2).1⟩)‖ ^ 2)

/-- Unfolding identity for `cleanRepResidual`. -/
theorem cleanRepResidual_def (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (d : ↥Kcl) :
    cleanRepResidual coordEquiv Rcl d =
      Real.sqrt (∑ k ∈ (adjacentWindow Λ).attach,
        ‖coordEquiv (d : Dcl) ⟨k.1 + 1, (mem_adjacentWindow_iff.mp k.2).2⟩ -
          Rcl k.1 (coordEquiv (d : Dcl) ⟨k.1, (mem_adjacentWindow_iff.mp k.2).1⟩)‖ ^ 2) := by rfl

/-- Nonnegativity of `cleanRepResidual`. -/
theorem cleanRepResidual_nonneg (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (d : ↥Kcl) :
    0 ≤ cleanRepResidual coordEquiv Rcl d := Real.sqrt_nonneg _

@[simp, grind =]
theorem cleanRepResidual_zero (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) : cleanRepResidual coordEquiv Rcl (0 : ↥Kcl) = 0 := by
  simp [cleanRepResidual]

/-- Positive homogeneity of the clean reproduction residual:
$\mathrm{Rep}_\Lambda^{\mathrm{cl}}(c \cdot d) = |c| \, \mathrm{Rep}_\Lambda^{\mathrm{cl}}(d)$. -/
theorem cleanRepResidual_smul (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (c : ℝ) (d : ↥Kcl) :
    cleanRepResidual coordEquiv Rcl (c • d) = |c| * cleanRepResidual coordEquiv Rcl d := by
  rw [cleanRepResidual_def, cleanRepResidual_def]
  have hsum :
      (∑ k ∈ (adjacentWindow Λ).attach,
        ‖coordEquiv ((c • d : ↥Kcl) : Dcl) ⟨k.1 + 1, (mem_adjacentWindow_iff.mp k.2).2⟩ -
          Rcl k.1 (coordEquiv ((c • d : ↥Kcl) : Dcl)
            ⟨k.1, (mem_adjacentWindow_iff.mp k.2).1⟩)‖ ^ 2) =
      c ^ 2 * ∑ k ∈ (adjacentWindow Λ).attach,
        ‖coordEquiv (d : Dcl) ⟨k.1 + 1, (mem_adjacentWindow_iff.mp k.2).2⟩ -
          Rcl k.1 (coordEquiv (d : Dcl) ⟨k.1, (mem_adjacentWindow_iff.mp k.2).1⟩)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, Pi.smul_apply, Pi.smul_apply, map_smul, ← smul_sub,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `cleanRepResidual` on a finite-dimensional clean defect space. -/
theorem continuous_cleanRepResidual [FiniteDimensional ℝ Dcl]
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) :
    Continuous (cleanRepResidual coordEquiv Rcl : ↥Kcl → ℝ) := by
  unfold cleanRepResidual
  refine Continuous.sqrt (continuous_sum_finset _ _ fun k _ ↦ ?_)
  let linDiff : ↥Kcl →ₗ[ℝ] D (k.1 + 1) :=
    ((LinearMap.proj ⟨k.1 + 1, (mem_adjacentWindow_iff.mp k.2).2⟩).comp
        (coordEquiv.toLinearMap.comp Kcl.subtype)) -
      (Rcl k.1).comp
        ((LinearMap.proj ⟨k.1, (mem_adjacentWindow_iff.mp k.2).1⟩).comp
          (coordEquiv.toLinearMap.comp Kcl.subtype))
  exact linDiff.continuous_of_finiteDimensional.norm.pow 2

/-- The clean reproduction residual vanishes if and only if $d_{k+1} = R_k^{\mathrm{cl}} d_k$ holds
for every adjacent scale $k \in \Lambda_{\mathrm{adj}}$. -/
theorem cleanRepResidual_eq_zero_iff (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) {d : ↥Kcl} :
    cleanRepResidual coordEquiv Rcl d = 0 ↔
      ∀ k (hk : k ∈ adjacentWindow Λ),
        coordEquiv (d : Dcl) ⟨k + 1, (mem_adjacentWindow_iff.mp hk).2⟩ =
          Rcl k (coordEquiv (d : Dcl) ⟨k, (mem_adjacentWindow_iff.mp hk).1⟩) := by
  rw [cleanRepResidual_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h k hk
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h ⟨k, hk⟩ (Finset.mem_attach _ _))))
  · rintro h ⟨k, hk⟩ _
    rw [sub_eq_zero.mpr (h k hk), norm_zero, zero_pow two_ne_zero]

end ReproductionAndTax

/-- A clean tax functional $\mathrm{Tax}_\Lambda^{\mathrm{cl}} : E \to [0, \infty)$ on a real
normed space `E` is a nonnegative continuous functional that is positively homogeneous of degree
`1` under real scalar multiplication. -/
@[ext]
structure CleanTaxFunctional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying real-valued tax map. -/
  toFun : E → ℝ
  /-- Pointwise nonnegativity of the tax functional. -/
  nonneg' : ∀ d, 0 ≤ toFun d
  /-- Continuity of the tax functional. -/
  continuous' : Continuous toFun
  /-- Positive homogeneity $\mathrm{Tax}(c \cdot d) = |c| \, \mathrm{Tax}(d)$. -/
  map_smul_abs' : ∀ (c : ℝ) (d : E), toFun (c • d) = |c| * toFun d

namespace CleanTaxFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coercion of a `CleanTaxFunctional` to a function `E → ℝ`. -/
instance instFunLike : FunLike (CleanTaxFunctional E) E ℝ where
  coe := CleanTaxFunctional.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : E → ℝ) (h₁ : ∀ d, 0 ≤ f d) (h₂ : Continuous f)
    (h₃ : ∀ (c : ℝ) (d : E), f (c • d) = |c| * f d) :
    ⇑(⟨f, h₁, h₂, h₃⟩ : CleanTaxFunctional E) = f := by rfl

/-- Every clean tax functional takes nonnegative values. -/
theorem apply_nonneg (tax : CleanTaxFunctional E) (d : E) : 0 ≤ tax d := tax.nonneg' d

/-- Continuity of a clean tax functional. -/
@[continuity, fun_prop]
theorem continuous (tax : CleanTaxFunctional E) : Continuous tax := tax.continuous'

/-- Positive homogeneity $\mathrm{Tax}(c \cdot d) = |c| \, \mathrm{Tax}(d)$. -/
theorem map_smul_abs (tax : CleanTaxFunctional E) (c : ℝ) (d : E) :
    tax (c • d) = |c| * tax d := tax.map_smul_abs' c d

@[simp, grind =]
theorem apply_zero (tax : CleanTaxFunctional E) : tax 0 = 0 := by simpa using tax.map_smul_abs 0 0

@[simp, grind =]
theorem map_neg (tax : CleanTaxFunctional E) (d : E) : tax (-d) = tax d := by
  simpa using tax.map_smul_abs (-1) d

/-- The identically zero clean tax functional. -/
instance instZero : Zero (CleanTaxFunctional E) where
  zero := ⟨0, fun _ ↦ le_rfl, continuous_const, fun _ _ ↦ by simp⟩

@[simp, grind =]
theorem zero_apply (d : E) : (0 : CleanTaxFunctional E) d = 0 := by rfl

/-- Canonical clean tax functional $d \mapsto \|L d\|$ induced by a continuous $\mathbb{R}$-linear
cost or ledger-slack map $L : E \toL[\mathbb{R}] F$. -/
def ofContinuousLinearNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : CleanTaxFunctional E where
  toFun d := ‖L d‖
  nonneg' d := norm_nonneg (L d)
  continuous' := L.continuous.norm
  map_smul_abs' c d := by rw [map_smul, norm_smul, Real.norm_eq_abs]

@[simp, grind =]
theorem ofContinuousLinearNorm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (d : E) : ofContinuousLinearNorm L d = ‖L d‖ := by rfl

end CleanTaxFunctional

section ComputationalDetector

variable {Λ : Finset ℤ} {D : ℤ → Type*}
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℝ (D k)]
  {Dcl Yobs : Type*} [NormedAddCommGroup Dcl] [NormedSpace ℝ Dcl]
  [NormedAddCommGroup Yobs] [NormedSpace ℝ Yobs] {Kcl : Submodule ℝ Dcl}

/-- Computational detector size
$\mathcal{M}_\Lambda^{\mathrm{comp}}(d) = \|O_\Lambda^{\mathrm{cl}} d\| +
C_R \, \mathrm{Rep}_\Lambda^{\mathrm{cl}}(d) + C_T \, \mathrm{Tax}_\Lambda^{\mathrm{cl}}(d)$. -/
def compDetectorSize (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) : ℝ :=
  ‖Ocl d‖ + CR * cleanRepResidual coordEquiv Rcl d + CT * tax d

/-- Unfolding identity for `compDetectorSize`. -/
theorem compDetectorSize_def (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (d : ↥Kcl) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT d =
      ‖Ocl d‖ + CR * cleanRepResidual coordEquiv Rcl d + CT * tax d := by rfl

@[simp, grind =]
theorem compDetectorSize_zero (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT 0 = 0 := by simp [compDetectorSize]

/-- Nonnegativity of `compDetectorSize` when $C_R \ge 0$ and $C_T \ge 0$. -/
theorem compDetectorSize_nonneg (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) {CR CT : ℝ}
    (hCR : 0 ≤ CR) (hCT : 0 ≤ CT) (d : ↥Kcl) :
    0 ≤ compDetectorSize coordEquiv Ocl Rcl tax CR CT d :=
  add_nonneg
    (add_nonneg (norm_nonneg _) (mul_nonneg hCR (cleanRepResidual_nonneg coordEquiv Rcl d)))
    (mul_nonneg hCT (tax.apply_nonneg d))

/-- Positive homogeneity of `compDetectorSize`. -/
theorem compDetectorSize_smul (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) (c : ℝ)
    (d : ↥Kcl) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT (c • d) =
      |c| * compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by
  rw [compDetectorSize_def, compDetectorSize_def, map_smul, norm_smul, Real.norm_eq_abs,
    cleanRepResidual_smul, tax.map_smul_abs]
  ring

/-- Continuity of `compDetectorSize` on a finite-dimensional clean defect space. -/
theorem continuous_compDetectorSize [FiniteDimensional ℝ Dcl]
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ) :
    Continuous (compDetectorSize coordEquiv Ocl Rcl tax CR CT) := by
  unfold compDetectorSize
  exact (Ocl.continuous_of_finiteDimensional.norm.add
    (continuous_const.mul (continuous_cleanRepResidual coordEquiv Rcl))).add
    (continuous_const.mul tax.continuous)

/-- For $C_R > 0$ and $C_T > 0$, `compDetectorSize` vanishes if and only if observation,
reproduction residual, and tax vanish simultaneously. -/
theorem compDetectorSize_eq_zero_iff {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k}
    {Ocl : ↥Kcl →ₗ[ℝ] Yobs} {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl}
    {CR CT : ℝ} (hCR : 0 < CR) (hCT : 0 < CT) {d : ↥Kcl} :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT d = 0 ↔
      Ocl d = 0 ∧ cleanRepResidual coordEquiv Rcl d = 0 ∧ tax d = 0 := by
  rw [compDetectorSize_def]
  refine ⟨fun h ↦ ?_, fun ⟨hO, hR, hT⟩ ↦ by simp [hO, hR, hT]⟩
  have h1 := norm_nonneg (Ocl d)
  have h2 := mul_nonneg hCR.le (cleanRepResidual_nonneg coordEquiv Rcl d)
  have h3 := mul_nonneg hCT.le (tax.apply_nonneg d)
  exact ⟨norm_eq_zero.mp (by linarith), (mul_eq_zero.mp (by linarith)).resolve_left hCR.ne',
    (mul_eq_zero.mp (by linarith)).resolve_left hCT.ne'⟩

/-- Gauge compatibility of the clean observation, reproduction, and tax detectors with respect to a
clean gauge subspace $\Gamma_\Lambda^{\mathrm{cl}} \subset \mathcal{K}_\Lambda^{\mathrm{cl}}$. -/
structure IsGaugeCompatibleDetector (Γcl : Submodule ℝ ↥Kcl)
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) : Prop where
  /-- Observation invariance along clean gauge directions. -/
  obs_add_gauge : ∀ (d : ↥Kcl) {γ : ↥Kcl}, γ ∈ Γcl → Ocl (d + γ) = Ocl d
  /-- Reproduction residual invariance along clean gauge directions. -/
  rep_add_gauge : ∀ (d : ↥Kcl) {γ : ↥Kcl}, γ ∈ Γcl →
    cleanRepResidual coordEquiv Rcl (d + γ) = cleanRepResidual coordEquiv Rcl d
  /-- Tax functional invariance along clean gauge directions. -/
  tax_add_gauge : ∀ (d : ↥Kcl) {γ : ↥Kcl}, γ ∈ Γcl → tax (d + γ) = tax d

/-- Under `IsGaugeCompatibleDetector`, `compDetectorSize` is invariant under adding `γ ∈ Γcl`. -/
theorem compDetectorSize_add_gauge {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (d : ↥Kcl) {γ : ↥Kcl}
    (hγ : γ ∈ Γcl) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT (d + γ) =
      compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by
  rw [compDetectorSize_def, compDetectorSize_def, hcompat.obs_add_gauge d hγ,
    hcompat.rep_add_gauge d hγ, hcompat.tax_add_gauge d hγ]

/-- For positive weights $C_R > 0$ and $C_T > 0$, componentwise gauge compatibility of the clean
observation, reproduction, and tax detectors is equivalent to affine gauge-coset invariance of the
computational detector $\mathcal{M}_\Lambda^{\mathrm{comp}}$. -/
theorem isGaugeCompatibleDetector_iff_compDetectorSize_add_gauge {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 < CR) (hCT : 0 < CT) :
    IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax ↔
      ∀ (d : ↥Kcl) {γ : ↥Kcl}, γ ∈ Γcl →
        compDetectorSize coordEquiv Ocl Rcl tax CR CT (d + γ) =
          compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by
  refine ⟨compDetectorSize_add_gauge CR CT, fun hcoset ↦ ?_⟩
  have hzero : ∀ {γ : ↥Kcl}, γ ∈ Γcl →
      Ocl γ = 0 ∧ cleanRepResidual coordEquiv Rcl γ = 0 ∧ tax γ = 0 := fun {γ} hγ ↦
    (compDetectorSize_eq_zero_iff hCR hCT).mp (by simpa using hcoset 0 hγ)
  have hobs : ∀ (d : ↥Kcl) {γ : ↥Kcl}, γ ∈ Γcl → Ocl (d + γ) = Ocl d := fun d _ hγ ↦ by
    rw [map_add, (hzero hγ).1, add_zero]
  have hrep : ∀ (d : ↥Kcl) {γ : ↥Kcl}, γ ∈ Γcl →
      cleanRepResidual coordEquiv Rcl (d + γ) = cleanRepResidual coordEquiv Rcl d :=
    fun d {γ} hγ ↦ by
      have hRγ := (cleanRepResidual_eq_zero_iff coordEquiv Rcl).mp (hzero hγ).2.1
      simp only [cleanRepResidual_def, Submodule.coe_add, map_add, Pi.add_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hRγ k.1 k.2, add_sub_add_right_eq_sub]
  refine ⟨hobs, hrep, fun d {γ} hγ ↦ ?_⟩
  have hd := hcoset d hγ
  simp only [compDetectorSize_def, hobs d hγ, hrep d hγ] at hd
  exact mul_left_cancel₀ hCT.ne' (by linarith)

/-- Under `IsGaugeCompatibleDetector`, `compDetectorSize` is invariant under subtracting
`γ ∈ Γcl`. -/
theorem compDetectorSize_sub_gauge {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (d : ↥Kcl) {γ : ↥Kcl}
    (hγ : γ ∈ Γcl) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT (d - γ) =
      compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by
  rw [sub_eq_add_neg]; exact compDetectorSize_add_gauge CR CT hcompat d (neg_mem hγ)

/-- Under `IsGaugeCompatibleDetector`, two defects whose difference lies in `Γcl` have equal
computational detector size. -/
theorem compDetectorSize_eq_of_sub_mem {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) {d₁ d₂ : ↥Kcl}
    (h : d₁ - d₂ ∈ Γcl) :
    compDetectorSize coordEquiv Ocl Rcl tax CR CT d₁ =
      compDetectorSize coordEquiv Ocl Rcl tax CR CT d₂ := by
  rw [← add_sub_cancel d₂ d₁]; exact compDetectorSize_add_gauge CR CT hcompat d₂ h

/-- Quotient computational detector $\overline{\mathcal{M}}_\Lambda^{\mathrm{comp}} :
\mathcal{Q}_\Lambda^{\mathrm{cl}} \to \mathbb{R}$ descended from `compDetectorSize`. -/
def quotientCompDetector {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    (CR CT : ℝ) (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    (q : ↥Kcl ⧸ Γcl) : ℝ :=
  Quotient.liftOn' q (compDetectorSize coordEquiv Ocl Rcl tax CR CT) fun _ _ h ↦
    compDetectorSize_eq_of_sub_mem CR CT hcompat ((Submodule.quotientRel_def Γcl).mp h)

@[simp, grind =]
theorem quotientCompDetector_mk {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    (CR CT : ℝ) (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (d : ↥Kcl) :
    quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat (Submodule.Quotient.mk d) =
      compDetectorSize coordEquiv Ocl Rcl tax CR CT d := by rfl

/-- Nonnegativity of `quotientCompDetector` when $C_R \ge 0$ and $C_T \ge 0$. -/
theorem quotientCompDetector_nonneg {Γcl : Submodule ℝ ↥Kcl}
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) {CR CT : ℝ}
    (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (q : ↥Kcl ⧸ Γcl) :
    0 ≤ quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat q := by
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective Γcl q
  exact compDetectorSize_nonneg coordEquiv Ocl Rcl tax hCR hCT d

/-- Continuity of the descended quotient detector `quotientCompDetector`. -/
theorem continuous_quotientCompDetector [FiniteDimensional ℝ Dcl] {Γcl : Submodule ℝ ↥Kcl}
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    Continuous (quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat) :=
  (continuous_compDetectorSize coordEquiv Ocl Rcl tax CR CT).quotient_liftOn' _

/-- Positive homogeneity of the descended quotient detector. -/
theorem quotientCompDetector_smul {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    (CR CT : ℝ) (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) (c : ℝ)
    (q : ↥Kcl ⧸ Γcl) :
    quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat (c • q) =
      |c| * quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat q := by
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective Γcl q
  rw [← Submodule.Quotient.mk_smul, quotientCompDetector_mk, quotientCompDetector_mk,
    compDetectorSize_smul]

/-- Clean finite-window computational anti-phantom constant
$\mu_\Lambda^{\mathrm{comp}} = \inf_{q \in S_\Lambda^{\mathrm{cl}}}
\overline{\mathcal{M}}_\Lambda^{\mathrm{comp}}(q)$. -/
def antiphantomConst {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    (CR CT : ℝ) (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) : ℝ :=
  sInf (quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat '' cleanQuotientSphere Kcl Γcl)

/-- Unfolding identity for `antiphantomConst`. -/
theorem antiphantomConst_def {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    (CR CT : ℝ) (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat =
      sInf (quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat ''
        cleanQuotientSphere Kcl Γcl) := by rfl

/-- Equivalent representative-level characterization of the computational anti-phantom constant as
the infimum of $\mathcal{M}_\Lambda^{\mathrm{comp}}(d)$ over unit-distance representatives. -/
theorem antiphantomConst_eq_sInf_unitDist {Γcl : Submodule ℝ ↥Kcl}
    (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k) (Ocl : ↥Kcl →ₗ[ℝ] Yobs)
    (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl) (CR CT : ℝ)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat =
      sInf (compDetectorSize coordEquiv Ocl Rcl tax CR CT ''
        {d : ↥Kcl | cleanQuotientDist Γcl d = 1}) := by
  rw [antiphantomConst_def]; congr 1; ext y; constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective Γcl q
    exact ⟨d, by rw [Set.mem_ofPred_eq, cleanQuotientDist_eq_quotient_norm]; exact hq, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨Submodule.Quotient.mk d,
      by rw [mem_cleanQuotientSphere_iff, ← cleanQuotientDist_eq_quotient_norm]; exact hd, rfl⟩

/-- Nonnegativity of `antiphantomConst` when $C_R \ge 0$ and $C_T \ge 0$. -/
theorem antiphantomConst_nonneg {Γcl : Submodule ℝ ↥Kcl} (coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k)
    (Ocl : ↥Kcl →ₗ[ℝ] Yobs) (Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)) (tax : CleanTaxFunctional ↥Kcl)
    {CR CT : ℝ} (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax) :
    0 ≤ antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat := by
  rw [antiphantomConst_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨q, -, rfl⟩; exact quotientCompDetector_nonneg coordEquiv Ocl Rcl tax hCR hCT hcompat q

/-- Every unit-sphere quotient class `q ∈ cleanQuotientSphere Kcl Γcl` bounds `antiphantomConst`
above by `quotientCompDetector ... q` when $C_R \ge 0$ and $C_T \ge 0$. -/
theorem antiphantomConst_le_of_mem_sphere {Γcl : Submodule ℝ ↥Kcl}
    {coordEquiv : Dcl ≃ₗ[ℝ] ∀ k : ↥Λ, D k} {Ocl : ↥Kcl →ₗ[ℝ] Yobs}
    {Rcl : ∀ k, D k →ₗ[ℝ] D (k + 1)} {tax : CleanTaxFunctional ↥Kcl} {CR CT : ℝ}
    (hCR : 0 ≤ CR) (hCT : 0 ≤ CT)
    (hcompat : IsGaugeCompatibleDetector Γcl coordEquiv Ocl Rcl tax)
    {q : ↥Kcl ⧸ Γcl} (hq : q ∈ cleanQuotientSphere Kcl Γcl) :
    antiphantomConst coordEquiv Ocl Rcl tax CR CT hcompat ≤
      quotientCompDetector coordEquiv Ocl Rcl tax CR CT hcompat q := by
  rw [antiphantomConst_def]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨q', -, rfl⟩
  exact quotientCompDetector_nonneg coordEquiv Ocl Rcl tax hCR hCT hcompat q'

end ComputationalDetector

end Papers.arxiv_2606_15456

end

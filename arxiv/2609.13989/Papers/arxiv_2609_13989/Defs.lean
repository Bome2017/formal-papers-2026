module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions, State Space, Weak Solutions, and Viscous Cauchy Problems (`arxiv-2609.13989`)

This module defines the standing state space, homogeneous velocity assumptions, coordinate maps,
Euler homogeneity identity, state reconstruction, space-time domains, weak solutions, and
classical viscous Cauchy problems for:
Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class of $n\times n$ hyperbolic systems
and shock stability for the viscous approximation"*, `arXiv:2609.13989`.

## Main declarations

- `Papers.arxiv_2609_13989.firstCoord`, `Papers.arxiv_2609_13989.ratioVec`,
  `Papers.arxiv_2609_13989.conePoint`: coordinate maps between $\mathbf{U} \in \mathbb{R}^n$
  and $(u_1, \boldsymbol{\theta}) \in \mathbb{R} \times \mathbb{R}^{n-1}$.
- `Papers.arxiv_2609_13989.coneC`, `Papers.arxiv_2609_13989.stateSpaceU`,
  `Papers.arxiv_2609_13989.radialProfileV`, `Papers.arxiv_2609_13989.IsAdmissibleVelocity`:
  open convex cone $\mathcal{C}$, uniformly positive state space $\mathcal{U}$, reduced profile
  $g(\boldsymbol{\theta})$, and Assumption 1.1 (`assumption_state_space`).
- `Papers.arxiv_2609_13989.reconstructState`, `Papers.arxiv_2609_13989.euler_homogeneity`:
  state reconstruction formula `(1.3)` and Euler's homogeneity identity `(1.4)`.
- `Papers.arxiv_2609_13989.exists_admissibleVelocity_witness`: non-vacuity witness jointly
  inhabiting Assumption 1.1 on a nondegenerate $2$-component state space.
- `Papers.arxiv_2609_13989.omegaT`, `Papers.arxiv_2609_13989.MemBVLoc`,
  `Papers.arxiv_2609_13989.IsWeakSolution`: space-time slab $\Omega_T$, local bounded variation
  via `TauCeti.MemBV`, and Definition 1.2 (`weak_soln`).
- `Papers.arxiv_2609_13989.IsViscousCauchySol`, `Papers.arxiv_2609_13989.IsScalarVelocitySol`,
  `Papers.arxiv_2609_13989.IsRatioTransportSol`: classical viscous system `(3.1)-(3.2)`,
  scalar velocity PDE `(3.4)`, and ratio transport PDE `(3.5)`.

## Source correspondence

- `main.tex`:
  - `assumption_state_space` (lines 516-537): `coneC`, `stateSpaceU`, `radialProfileV`,
    `IsAdmissibleVelocity`, `exists_pos_le_on_stateSpaceU`.
  - Equations `(1.3)-(1.4)` (lines 539-550): `reconstructState`, `euler_homogeneity`.
  - `weak_soln` (lines 680-690): `omegaT`, `MemBVLoc`, `IsWeakSolution`.
  - Section 3 (`(3.1)-(3.5)`, lines 944-998): `IsViscousCauchySol`, `IsScalarVelocitySol`,
    `IsRatioTransportSol`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level findings.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace ENNReal

/-! ### 1. State Space Coordinates, Cone, and Homogeneous Velocity (Assumption 1.1) -/

section StateSpace

/-- First component `u₁` of a state vector `U : EuclideanSpace ℝ (Fin n)` when `0 < n`. -/
def firstCoord {n : ℕ} (hn : 0 < n) (U : EuclideanSpace ℝ (Fin n)) : ℝ :=
  U ⟨0, hn⟩

/-- Evaluation formula for `firstCoord`. -/
@[simp]
theorem firstCoord_apply {n : ℕ} (hn : 0 < n) (U : EuclideanSpace ℝ (Fin n)) :
    firstCoord hn U = U ⟨0, hn⟩ := by
  simp [firstCoord]

/-- Ratio vector `θ = (u₂/u₁, ..., uₙ/u₁) ∈ ℝ^{n-1}` associated with `U ∈ ℝ^n`. -/
def ratioVec {n : ℕ} (hn : 0 < n) (U : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  (WithLp.equiv 2 (Fin (n - 1) → ℝ)).symm fun j ↦
    U ⟨j.1 + 1, by omega⟩ / U ⟨0, hn⟩

/-- Coordinatewise formula for `ratioVec`. -/
@[simp]
theorem ratioVec_apply {n : ℕ} (hn : 0 < n) (U : EuclideanSpace ℝ (Fin n)) (j : Fin (n - 1)) :
    ratioVec hn U j = U ⟨j.1 + 1, by omega⟩ / U ⟨0, hn⟩ := by
  simp [ratioVec]

/-- Reconstruction `u₁ (1, θ)ᵀ` from `u₁ : ℝ` and `θ : ℝ^{n-1}`. -/
def conePoint {n : ℕ} (hn : 0 < n) (u₁ : ℝ) (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    if h : i.1 = 0 then u₁ else u₁ * θ ⟨i.1 - 1, by omega⟩

/-- Zeroth coordinate of `conePoint`. -/
@[simp]
theorem conePoint_apply_zero {n : ℕ} (hn : 0 < n) (u₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    conePoint hn u₁ θ ⟨0, hn⟩ = u₁ := by
  simp [conePoint]

/-- Higher coordinates of `conePoint`. -/
@[simp]
theorem conePoint_apply_succ {n : ℕ} (hn : 0 < n) (u₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) (j : Fin (n - 1)) :
    conePoint hn u₁ θ ⟨j.1 + 1, by omega⟩ = u₁ * θ j := by
  simp [conePoint]

/-- `firstCoord` of `conePoint`. -/
theorem firstCoord_conePoint {n : ℕ} (hn : 0 < n) (u₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    firstCoord hn (conePoint hn u₁ θ) = u₁ := by
  simp [firstCoord]

/-- `ratioVec` cancels `conePoint` whenever `u₁ ≠ 0`. -/
@[simp]
theorem ratioVec_conePoint {n : ℕ} (hn : 0 < n) {u₁ : ℝ} (hu₁ : u₁ ≠ 0)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    ratioVec hn (conePoint hn u₁ θ) = θ := by
  ext j
  simp [ratioVec, hu₁]

/-- `conePoint` recovers `U` from `(firstCoord hn U, ratioVec hn U)` when `u₁ ≠ 0`. -/
theorem conePoint_firstCoord_ratioVec {n : ℕ} (hn : 0 < n) {U : EuclideanSpace ℝ (Fin n)}
    (hU : firstCoord hn U ≠ 0) :
    conePoint hn (firstCoord hn U) (ratioVec hn U) = U := by
  ext i
  by_cases hi : i.1 = 0
  · have hi' : i = ⟨0, hn⟩ := Fin.ext hi
    subst hi'; simp [firstCoord]
  · have hsub : (⟨(i.1 - 1) + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simpa [conePoint, hi, firstCoord, ratioVec, hsub] using
      mul_div_cancel₀ (U i) hU

/-- Scalar multiplication law for `conePoint`. -/
@[simp]
theorem smul_conePoint {n : ℕ} (hn : 0 < n) (lam u₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    lam • conePoint hn u₁ θ = conePoint hn (lam * u₁) θ := by
  ext i
  by_cases hi : i.1 = 0
  · simp [conePoint, hi]
  · simp [conePoint, hi, mul_assoc]

/-- Smoothness of `firstCoord` on `ℝ^n`. -/
theorem contDiff_firstCoord {n : ℕ} (hn : 0 < n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (firstCoord hn) := by
  have h : firstCoord hn =
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    ext U; simp [firstCoord]
  rw [h]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).contDiff

/-- Smoothness of `ratioVec` away from the hyperplane `u₁ = 0`. -/
theorem contDiffOn_ratioVec {n : ℕ} (hn : 0 < n) {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (ratioVec hn) {U | firstCoord hn U ≠ 0} := by
  have hfun : ratioVec hn = (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm ∘
      fun U j ↦ U ⟨j.1 + 1, by omega⟩ / U ⟨0, hn⟩ := by
    funext U; ext j; simp [ratioVec]
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]
  intro j
  exact ContDiffOn.div
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1 + 1, by omega⟩ : Fin n)).contDiff.contDiffOn
    (contDiff_firstCoord hn).contDiffOn (fun U hU ↦ hU)

/-- Smoothness of `θ ↦ conePoint hn u₁ θ`. -/
theorem contDiff_conePoint_right {n : ℕ} (hn : 0 < n) (u₁ : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (conePoint hn u₁) := by
  have hfun : conePoint hn u₁ = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun θ i ↦ if h : i.1 = 0 then u₁ else u₁ * θ ⟨i.1 - 1, by omega⟩ := by
    funext θ; ext i; simp [conePoint]
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  by_cases hi : i.1 = 0
  · simp [hi, contDiff_const]
  · simp only [dite_false, hi]
    exact contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 - 1, by omega⟩ : Fin (n - 1))).contDiff

/-- The open convex cone `𝒞 = { U = u₁ (1, θ)ᵀ : u₁ > 0, θ ∈ 𝒢 } ⊂ ℝ^n`. -/
def coneC {n : ℕ} (hn : 0 < n) (G : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { U | 0 < firstCoord hn U ∧ ratioVec hn U ∈ G }

/-- Characterization of membership in `coneC`. -/
@[simp]
theorem mem_coneC_iff {n : ℕ} (hn : 0 < n)
    (G : Set (EuclideanSpace ℝ (Fin (n - 1)))) (U : EuclideanSpace ℝ (Fin n)) :
    U ∈ coneC hn G ↔ 0 < firstCoord hn U ∧ ratioVec hn U ∈ G := Iff.rfl

/-- Parametric characterization `U ∈ coneC ↔ ∃ u₁ > 0, ∃ θ ∈ G, U = conePoint u₁ θ`. -/
theorem mem_coneC_iff_exists {n : ℕ} (hn : 0 < n)
    (G : Set (EuclideanSpace ℝ (Fin (n - 1)))) (U : EuclideanSpace ℝ (Fin n)) :
    U ∈ coneC hn G ↔ ∃ u₁ > 0, ∃ θ ∈ G, U = conePoint hn u₁ θ := by
  constructor
  · rintro ⟨hu₁, hθ⟩
    exact ⟨firstCoord hn U, hu₁, ratioVec hn U, hθ,
      (conePoint_firstCoord_ratioVec hn hu₁.ne').symm⟩
  · rintro ⟨u₁, hu₁, θ, hθ, rfl⟩
    simp [hu₁, hθ, hu₁.ne']

/-- Scaling invariance of the cone `coneC` under positive dilations. -/
theorem smul_mem_coneC {n : ℕ} (hn : 0 < n)
    {G : Set (EuclideanSpace ℝ (Fin (n - 1)))} {lam : ℝ} (hlam : 0 < lam)
    {U : EuclideanSpace ℝ (Fin n)} (hU : U ∈ coneC hn G) :
    lam • U ∈ coneC hn G := by
  obtain ⟨u₁, hu₁, θ, hθ, rfl⟩ := (mem_coneC_iff_exists hn G U).mp hU
  rw [smul_conePoint]
  exact (mem_coneC_iff_exists hn G _).mpr ⟨lam * u₁, mul_pos hlam hu₁, θ, hθ, rfl⟩

/-- `coneC` is open whenever `G` is open. -/
theorem isOpen_coneC {n : ℕ} (hn : 0 < n)
    {G : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hG : IsOpen G) :
    IsOpen (coneC hn G) := by
  have h1 : IsOpen { U : EuclideanSpace ℝ (Fin n) | 0 < firstCoord hn U } :=
    isOpen_lt continuous_const (contDiff_firstCoord hn (m := 0)).continuous
  have hcont : ContinuousOn (ratioVec hn) { U | firstCoord hn U ≠ 0 } :=
    (contDiffOn_ratioVec hn (m := 0)).continuousOn
  have hsub : { U : EuclideanSpace ℝ (Fin n) | 0 < firstCoord hn U } ⊆
      { U | firstCoord hn U ≠ 0 } := fun _ h ↦ ne_of_gt h
  exact (hcont.mono hsub).isOpen_inter_preimage h1 hG

/-- `coneC` is convex whenever `G` is convex. -/
theorem convex_coneC {n : ℕ} (hn : 0 < n)
    {G : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hG : Convex ℝ G) :
    Convex ℝ (coneC hn G) := by
  intro U hU V hV a b ha hb hab
  obtain ⟨u₁, hu₁, θU, hθU, rfl⟩ := (mem_coneC_iff_exists hn G U).mp hU
  obtain ⟨v₁, hv₁, θV, hθV, rfl⟩ := (mem_coneC_iff_exists hn G V).mp hV
  have hpos : 0 < a * u₁ + b * v₁ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hv₁
    · nlinarith [mul_pos ha' hu₁, mul_nonneg hb hv₁.le]
  let t := (a * u₁) / (a * u₁ + b * v₁)
  have hsub : 1 - t = (b * v₁) / (a * u₁ + b * v₁) := by
    dsimp only [t]
    field_simp [hpos.ne']; ring
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg ha hu₁.le) hpos.le
  have ht1 : 0 ≤ 1 - t := by
    rw [hsub]; exact div_nonneg (mul_nonneg hb hv₁.le) hpos.le
  have hθmem : t • θU + (1 - t) • θV ∈ G := hG hθU hθV ht0 ht1 (by ring)
  refine (mem_coneC_iff_exists hn G _).mpr ⟨a * u₁ + b * v₁, hpos, t • θU + (1 - t) • θV, hθmem, ?_⟩
  ext i
  by_cases hi : i.1 = 0
  · simp [conePoint, hi]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conePoint, WithLp.equiv_symm_apply]
    split_ifs
    rw [hsub]
    dsimp only [t]
    field_simp [hpos.ne']

/-- The uniformly positive state space `𝒰 = { U = u₁ (1, θ)ᵀ ∈ 𝒞 : u₁ ≥ c, θ ∈ 𝒦 }`. -/
def stateSpaceU {n : ℕ} (hn : 0 < n) (c : ℝ) (K : Set (EuclideanSpace ℝ (Fin (n - 1)))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { U | c ≤ firstCoord hn U ∧ ratioVec hn U ∈ K }

/-- Membership characterization for `stateSpaceU`. -/
@[simp]
theorem mem_stateSpaceU_iff {n : ℕ} (hn : 0 < n) (c : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (n - 1)))) (U : EuclideanSpace ℝ (Fin n)) :
    U ∈ stateSpaceU hn c K ↔ c ≤ firstCoord hn U ∧ ratioVec hn U ∈ K := Iff.rfl

/-- Inclusion `𝒰 ⊆ 𝒞` when `c > 0` and `𝒦 ⊆ 𝒢`. -/
theorem stateSpaceU_subset_coneC {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {K G : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hKG : K ⊆ G) :
    stateSpaceU hn c K ⊆ coneC hn G := by
  intro U ⟨hu₁, hK⟩
  exact ⟨lt_of_lt_of_le hc hu₁, hKG hK⟩

/-- Reduced velocity `g(θ) := V(1, θ)` for `θ ∈ ℝ^{n-1}`. -/
def radialProfileV {n : ℕ} (hn : 0 < n) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  V (conePoint hn 1 θ)

/-- Pointwise evaluation formula for `radialProfileV`. -/
@[simp]
theorem radialProfileV_apply {n : ℕ} (hn : 0 < n) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    radialProfileV hn V θ = V (conePoint hn 1 θ) := by
  simp [radialProfileV]

/-- Assumption 1.1 (`assumption_state_space`): admissible state space `(𝒢, 𝒦, c)` and
positively homogeneous velocity `V ∈ C^∞(𝒞; (0, ∞))` of degree `k > 0`. -/
def IsAdmissibleVelocity {n : ℕ} (hn : 0 < n) (k c : ℝ)
    (G K : Set (EuclideanSpace ℝ (Fin (n - 1)))) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < k ∧ 0 < c ∧ G.Nonempty ∧ IsOpen G ∧ Convex ℝ G ∧
    IsCompact K ∧ K ⊆ G ∧
    ContDiffOn ℝ ∞ V (coneC hn G) ∧
    (∀ U ∈ coneC hn G, 0 < V U) ∧
    (∀ lam : ℝ, 0 < lam → ∀ U ∈ coneC hn G, V (lam • U) = lam ^ k * V U)

/-- Unfolding characterization of `IsAdmissibleVelocity`. -/
theorem isAdmissibleVelocity_iff {n : ℕ} (hn : 0 < n) (k c : ℝ)
    (G K : Set (EuclideanSpace ℝ (Fin (n - 1)))) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAdmissibleVelocity hn k c G K V ↔
      (0 < k ∧ 0 < c ∧ G.Nonempty ∧ IsOpen G ∧ Convex ℝ G ∧
        IsCompact K ∧ K ⊆ G ∧
        ContDiffOn ℝ ∞ V (coneC hn G) ∧
        (∀ U ∈ coneC hn G, 0 < V U) ∧
        (∀ lam : ℝ, 0 < lam → ∀ U ∈ coneC hn G, V (lam • U) = lam ^ k * V U)) := Iff.rfl

/-- `radialProfileV` is smooth and strictly positive on `G`. -/
theorem contDiffOn_radialProfileV {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) :
    ContDiffOn ℝ ∞ (radialProfileV hn V) G := by
  have hmaps : MapsTo (conePoint hn 1) G (coneC hn G) := fun θ hθ ↦ by
    simp [mem_coneC_iff, hθ]
  exact hV.2.2.2.2.2.2.2.1.comp (contDiff_conePoint_right hn 1).contDiffOn hmaps

/-- Strict positivity of `radialProfileV` on `G`. -/
theorem radialProfileV_pos {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {θ : EuclideanSpace ℝ (Fin (n - 1))}
    (hθ : θ ∈ G) : 0 < radialProfileV hn V θ := by
  apply hV.2.2.2.2.2.2.2.2.1
  simp [mem_coneC_iff, hθ]

/-- Factorization `V(U) = u₁^k g(θ)` for `U ∈ coneC hn G`. -/
theorem V_eq_rpow_mul_radialProfileV {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    V U = firstCoord hn U ^ k * radialProfileV hn V (ratioVec hn U) := by
  obtain ⟨u₁, hu₁, θ, hθ, rfl⟩ := (mem_coneC_iff_exists hn G U).mp hU
  have h1 : conePoint hn 1 θ ∈ coneC hn G := by simp [mem_coneC_iff, hθ]
  have hscaled : V (u₁ • conePoint hn 1 θ) = u₁ ^ k * V (conePoint hn 1 θ) :=
    hV.2.2.2.2.2.2.2.2.2 u₁ hu₁ _ h1
  simpa [smul_conePoint, hu₁.ne', radialProfileV] using hscaled

/-- Uniform positive lower bound `∃ V₀ > 0, ∀ U ∈ 𝒰, V₀ ≤ V U`. -/
theorem exists_pos_le_on_stateSpaceU {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) :
    ∃ V₀ > 0, ∀ U ∈ stateSpaceU hn c K, V₀ ≤ V U := by
  by_cases hK : K.Nonempty
  · have hg_cont : ContinuousOn (radialProfileV hn V) K :=
      (contDiffOn_radialProfileV hV).continuousOn.mono hV.2.2.2.2.2.2.1
    obtain ⟨θ₀, hθ₀, hmin⟩ := hV.2.2.2.2.2.1.exists_isMinOn hK hg_cont
    have hg0 : 0 < radialProfileV hn V θ₀ :=
      radialProfileV_pos hV (hV.2.2.2.2.2.2.1 hθ₀)
    have hcpos : 0 < c := hV.2.1
    refine ⟨c ^ k * radialProfileV hn V θ₀, mul_pos (Real.rpow_pos_of_pos hcpos k) hg0, ?_⟩
    intro U hU
    have hUc : U ∈ coneC hn G :=
      stateSpaceU_subset_coneC hn hcpos hV.2.2.2.2.2.2.1 hU
    rw [V_eq_rpow_mul_radialProfileV hV hUc]
    have hpow : c ^ k ≤ firstCoord hn U ^ k :=
      Real.rpow_le_rpow hcpos.le hU.1 hV.1.le
    exact mul_le_mul hpow (hmin hU.2) hg0.le (Real.rpow_nonneg (hcpos.le.trans hU.1) k)
  · refine ⟨1, one_pos, fun U hU ↦ absurd ⟨_, hU.2⟩ hK⟩

/-- Reconstruction map `(v, θ) ↦ (v / g(θ))^(1/k) (1, θ)ᵀ` from `(1.3)`. -/
def reconstructState {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : ℝ) (θ : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  conePoint hn ((v / radialProfileV hn V θ) ^ (1 / k)) θ

/-- Evaluation formula for `reconstructState`. -/
theorem reconstructState_def {n : ℕ} (hn : 0 < n) (k : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : ℝ) (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    reconstructState hn k V v θ =
      conePoint hn ((v / radialProfileV hn V θ) ^ (1 / k)) θ := by
  simp [reconstructState]

/-- `firstCoord` of `reconstructState`. -/
theorem firstCoord_reconstructState {n : ℕ} (hn : 0 < n) (k : ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (v : ℝ) (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    firstCoord hn (reconstructState hn k V v θ) = (v / radialProfileV hn V θ) ^ (1 / k) := by
  simp [reconstructState]

/-- `reconstructState` is a left inverse to `U ↦ (V U, ratioVec hn U)` on `coneC hn G`. -/
theorem reconstructState_self {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    reconstructState hn k V (V U) (ratioVec hn U) = U := by
  have hk : k ≠ 0 := hV.1.ne'
  have hu₁ : 0 < firstCoord hn U := hU.1
  have hg : 0 < radialProfileV hn V (ratioVec hn U) := radialProfileV_pos hV hU.2
  rw [reconstructState_def, V_eq_rpow_mul_radialProfileV hV hU]
  have hdiv : (firstCoord hn U ^ k * radialProfileV hn V (ratioVec hn U)) /
      radialProfileV hn V (ratioVec hn U) = firstCoord hn U ^ k := by
    field_simp [hg.ne']
  rw [hdiv, ← Real.rpow_mul hu₁.le, mul_one_div_cancel hk, Real.rpow_one]
  exact conePoint_firstCoord_ratioVec hn hu₁.ne'

/-- Applying `V` to `reconstructState` recovers `v` when `v > 0` and `θ ∈ G`. -/
theorem V_reconstructState {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {v : ℝ} (hv : 0 < v)
    {θ : EuclideanSpace ℝ (Fin (n - 1))} (hθ : θ ∈ G) :
    V (reconstructState hn k V v θ) = v := by
  have hk : k ≠ 0 := hV.1.ne'
  have hg : 0 < radialProfileV hn V θ := radialProfileV_pos hV hθ
  have hpos : 0 < (v / radialProfileV hn V θ) ^ (1 / k) :=
    Real.rpow_pos_of_pos (div_pos hv hg) _
  have hmem : reconstructState hn k V v θ ∈ coneC hn G := by
    rw [reconstructState_def]
    exact (mem_coneC_iff_exists hn G _).mpr ⟨_, hpos, θ, hθ, rfl⟩
  rw [V_eq_rpow_mul_radialProfileV hV hmem, firstCoord_reconstructState]
  have hratio : ratioVec hn (reconstructState hn k V v θ) = θ := by
    rw [reconstructState_def, ratioVec_conePoint hn hpos.ne']
  rw [hratio, ← Real.rpow_mul (div_pos hv hg).le, one_div_mul_cancel hk, Real.rpow_one]
  exact div_mul_cancel₀ v hg.ne'

/-- Euler's homogeneity identity `(1.4)`: `⟪∇ V U, U⟫ = k * V U` for all `U ∈ 𝒞`. -/
theorem euler_homogeneity {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {U : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ coneC hn G) :
    ⟪gradient V U, U⟫_ℝ = k * V U := by
  have hopen : IsOpen (coneC hn G) := isOpen_coneC hn hV.2.2.2.1
  have hV_at : ContDiffAt ℝ ∞ V U :=
    hV.2.2.2.2.2.2.2.1.contDiffAt (hopen.mem_nhds hU)
  have hV_diff : DifferentiableAt ℝ V U := hV_at.differentiableAt (by simp)
  have hcurve_diff : HasDerivAt (fun lam : ℝ ↦ lam • U) U 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const U
  have hV1 : HasFDerivAt V (fderiv ℝ V U) ((1 : ℝ) • U) := by
    simpa [one_smul] using hV_diff.hasFDerivAt
  have hlhs : HasDerivAt (fun lam : ℝ ↦ V (lam • U)) (fderiv ℝ V U U) 1 := by
    convert hV1.comp_hasDerivAt (1 : ℝ) hcurve_diff; rfl
  have hrhs : HasDerivAt (fun lam : ℝ ↦ lam ^ k * V U) (k * V U) 1 := by
    have hp := (Real.hasDerivAt_rpow_const (p := k) (x := (1 : ℝ)) (Or.inl one_ne_zero)).mul_const
      (V U)
    simpa using hp
  have hev : (fun lam : ℝ ↦ V (lam • U)) =ᶠ[𝓝 (1 : ℝ)] fun lam ↦ lam ^ k * V U := by
    filter_upwards [eventually_gt_nhds (zero_lt_one)] with lam hlam
    exact hV.2.2.2.2.2.2.2.2.2 lam hlam U hU
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have hgrad := hV_diff.hasGradientAt.hasFDerivAt.fderiv
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), ← hgrad]
  exact heq

/-- Concrete non-vacuity witness jointly inhabiting Assumption 1.1 (`IsAdmissibleVelocity`) on a
nondegenerate $2$-component cone with non-empty interior and compact slice `[1/2, 2]`. -/
theorem exists_admissibleVelocity_witness :
    ∃ (G K : Set (EuclideanSpace ℝ (Fin 1))) (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAdmissibleVelocity (n := 2) (by norm_num) 1 1 G K V ∧
        (∀ U : EuclideanSpace ℝ (Fin 2), U 0 ∈ Icc (1 : ℝ) 2 → U 1 ∈ Icc (1 : ℝ) 2 →
          U ∈ stateSpaceU (n := 2) (by norm_num) 1 K) := by
  let G : Set (EuclideanSpace ℝ (Fin 1)) := { θ | θ 0 ∈ Ioo (0 : ℝ) 3 }
  let K : Set (EuclideanSpace ℝ (Fin 1)) := { θ | θ 0 ∈ Icc (1 / 2 : ℝ) 2 }
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun U ↦ U 0 + U 1
  refine ⟨G, K, V, ?_, ?_⟩
  · have he : G = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Ioo 0 3 := rfl
    have hKeq : K = (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
        Set.pi univ (fun _ : Fin 1 ↦ Icc (1 / 2 : ℝ) 2) := by
      ext θ
      simp only [K, mem_ofPred_eq, mem_image, mem_univ_pi]
      constructor
      · intro hθ
        refine ⟨fun _ ↦ θ 0, fun _ ↦ hθ, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨y, hy, rfl⟩
        exact hy 0
    refine ⟨one_pos, one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨EuclideanSpace.single 0 1, ?_⟩
      simp [G]
    · rw [he]
      exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    · rw [he]
      exact (convex_Ioo 0 3).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
    · rw [hKeq]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
    · intro θ hθ
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffOn
    · intro U hU
      obtain ⟨u₁, hu₁, θ, hθ, rfl⟩ := (mem_coneC_iff_exists (by norm_num) G U).mp hU
      have hθ0 : 0 < θ 0 := hθ.1
      have h0 : conePoint (by norm_num) u₁ θ 0 = u₁ :=
        conePoint_apply_zero (by norm_num) u₁ θ
      have h1 : conePoint (by norm_num) u₁ θ 1 = u₁ * θ 0 :=
        conePoint_apply_succ (by norm_num) u₁ θ 0
      dsimp only [V]
      rw [h0, h1]
      nlinarith
    · intro lam _ U _
      simp only [V, PiLp.smul_apply, smul_eq_mul, Real.rpow_one]
      ring
  · intro U hU0 hU1
    refine ⟨hU0.1, ?_⟩
    change ratioVec (by norm_num) U 0 ∈ Icc (1 / 2 : ℝ) 2
    have h0eq : U ⟨0, by norm_num⟩ = U 0 := rfl
    have h1eq : U ⟨1, by norm_num⟩ = U 1 := rfl
    simp only [ratioVec_apply, Fin.val_zero, h0eq, h1eq]
    have hpos : 0 < U 0 := lt_of_lt_of_le one_pos hU0.1
    rw [mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
    exact ⟨by linarith [hU0.2, hU1.1], by linarith [hU0.1, hU1.2]⟩

end StateSpace

/-! ### 2. Space-Time Slab, `BV_loc`, Weak Solutions, and Classical Viscous Problems -/

section SpacetimeAndPDE

/-- Pack spatial coordinate `x : ℝ^d` and time `t : ℝ` into `ℝ^{d+1}` with time at `Fin.last d`. -/
def spacetimePack {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc x t)

/-- Extract spatial component `x : ℝ^d` from a space-time point in `ℝ^{d+1}`. -/
def spacetimeSpace {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ z j.castSucc)

/-- Extract time coordinate `t : ℝ` from a space-time point in `ℝ^{d+1}`. -/
def spacetimeTime {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  z (Fin.last d)

@[simp]
theorem spacetimeSpace_pack {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spacetimeSpace (spacetimePack x t) = x := by
  ext j
  simp [spacetimeSpace, spacetimePack, Fin.snoc_castSucc]

@[simp]
theorem spacetimeTime_pack {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spacetimeTime (spacetimePack x t) = t := by
  simp [spacetimeTime, spacetimePack]

@[simp]
theorem spacetimePack_space_time {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    spacetimePack (spacetimeSpace z) (spacetimeTime z) = z := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [spacetimePack, spacetimeTime]
  · simp [spacetimePack, spacetimeSpace, Fin.snoc_castSucc]

/-- Continuous linear equivalence between `ℝ^d × ℝ` and `ℝ^{d+1}`. -/
def spacetimeCLE (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := spacetimePack p.1 p.2
  invFun z := (spacetimeSpace z, spacetimeTime z)
  left_inv p := by ext <;> simp
  right_inv z := spacetimePack_space_time z
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [spacetimePack]
    · simp [spacetimePack, Fin.snoc_castSucc]
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [spacetimePack]
    · simp [spacetimePack, Fin.snoc_castSucc]
  continuous_toFun := by
    refine Continuous.comp (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous ?_
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases (motive := fun i : Fin (d + 1) ↦
      Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ)
        p.1 p.2 i) ?_ ?_ i
    · convert continuous_snd using 1
      ext p; simp
    · intro j
      convert (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst using 1
      ext p; simp [Fin.snoc_castSucc]
  continuous_invFun := by
    refine Continuous.prodMk ?_ ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous)
    refine Continuous.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous ?_
    exact continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.castSucc).continuous

/-- Measurable equivalence `(ℝ^d × ℝ) ≃ᵐ ℝ^{d+1}` preserving Lebesgue volume. -/
def spacetimeMeasEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  (spacetimeCLE d).toHomeomorph.toMeasurableEquiv

/-- `spacetimeMeasEquiv d` preserves `volume`. -/
theorem measurePreserving_spacetimeMeasEquiv (d : ℕ) :
    MeasurePreserving (spacetimeMeasEquiv d) (volume.prod volume) volume := by
  have hm1 : MeasurePreserving
      (Prod.map (@WithLp.ofLp 2 (Fin d → ℝ)) (id : ℝ → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin d)).prod (MeasurePreserving.id volume)
  have hm2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
      (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  have hm3 : MeasurePreserving (@WithLp.toLp 2 (Fin (d + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (d + 1))
  have hcomp : ⇑(spacetimeMeasEquiv d) =
      (@WithLp.toLp 2 (Fin (d + 1) → ℝ)) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm ∘
        Prod.swap ∘
        Prod.map (@WithLp.ofLp 2 (Fin d → ℝ)) (id : ℝ → ℝ) := by
    ext p i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [spacetimeMeasEquiv, spacetimeCLE, spacetimePack, MeasurableEquiv.piFinSuccAbove]
    · simp [spacetimeMeasEquiv, spacetimeCLE, spacetimePack, MeasurableEquiv.piFinSuccAbove,
        Fin.snoc_castSucc]
  rw [hcomp]
  exact hm3.comp (hm2.comp (Measure.measurePreserving_swap.comp hm1))

/-- Space-time open slab `Ω_T = ℝ^d × (0, T)` inside `ℝ^{d+1}`. -/
def omegaT (d : ℕ) (T : ℝ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := { z | spacetimeTime z ∈ Ioo 0 T }
  is_open' := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous

/-- Membership characterization for the space-time slab `omegaT d T`. -/
@[simp]
theorem mem_omegaT_iff {d : ℕ} {T : ℝ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    z ∈ omegaT d T ↔ 0 < spacetimeTime z ∧ spacetimeTime z < T := Iff.rfl

/-- Locally bounded variation on an open set `Ω`: `TauCeti.MemBV μ U f` on every relatively
compact open subset `U` with `closure U ⊆ Ω`. -/
def MemBVLoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (f : E → ℝ) : Prop :=
  ∀ U : Opens E, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Ω →
    TauCeti.MemBV μ U f

/-- Componentwise locally bounded variation for `ℝ^n`-valued maps. -/
def MemBVLocVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {n : ℕ} (μ : Measure E) (Ω : Opens E)
    (U : E → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, MemBVLoc μ Ω (fun z ↦ U z i)

/-- Essential boundedness on a set `s`. -/
def MemLInftyOn {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] (μ : Measure E)
    (s : Set E) (f : E → F) : Prop :=
  AEStronglyMeasurable f (μ.restrict s) ∧ ∃ C : ℝ, ∀ᵐ z ∂μ.restrict s, ‖f z‖ ≤ C

/-- Admissible `C_c¹` test function `φ` supported in `ℝ^d × (-∞, T)` (vanishing for `t ≥ T`). -/
def IsAdmissibleTestFun (d n : ℕ) (T : ℝ)
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ z, T ≤ spacetimeTime z → φ z = 0

/-- Weak solution of the Cauchy problem `(1.1)-(1.2)` on `Ω_T` (Definition 1.2, `weak_soln`). -/
def IsWeakSolution (d n : ℕ) (T : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLInftyOn volume (omegaT d T : Set _) U ∧
    (∀ᵐ z ∂volume.restrict (omegaT d T), U z ∈ S) ∧
    MemBVLocVec volume (omegaT d T) U ∧
    ∀ φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin n),
      IsAdmissibleTestFun d n T φ →
        (∫ z in (omegaT d T : Set _),
          (⟪U z, fderiv ℝ φ z (EuclideanSpace.single (Fin.last d) 1)⟫_ℝ +
            ∑ j : Fin d,
              ⟪V (U z) • U z, fderiv ℝ φ z (EuclideanSpace.single j.castSucc 1)⟫_ℝ)) +
        ∫ x : EuclideanSpace ℝ (Fin d), ⟪U₀ x, φ (spacetimePack x 0)⟫_ℝ = 0

/-- Coordinate partial derivative `∂_{e_j} f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def coordPartial {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

@[simp]
theorem coordPartial_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  simp [coordPartial]

/-- Classical `C^{2,1}` solution of the viscous Cauchy problem `(3.1)-(3.2)` with values in `S`. -/
def IsViscousCauchySol {d n : ℕ} (ε T : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x, U x 0 = U₀ x) ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun y ↦ U y t)) ∧
    (∀ x, ContinuousOn (fun t ↦ U x t) (Icc 0 T)) ∧
    (∀ x, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun s ↦ U x s) t) ∧
    (∀ x, ∀ t ∈ Icc 0 T, U x t ∈ S) ∧
    (∀ x, ∀ t ∈ Icc 0 T,
      deriv (fun s ↦ U x s) t +
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t) • U y t) x =
      ε • ∑ j : Fin d,
        coordPartial j (fun y ↦ coordPartial j (fun z ↦ V (U z t)) y • U y t) x)

/-- Classical `C^{2,1}` positive solution of the decoupled scalar velocity PDE `(3.4)-(3.12)`. -/
def IsScalarVelocitySol {d : ℕ} (ε k T : ℝ)
    (V₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x, Vsol x 0 = V₀ x) ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun y ↦ Vsol y t)) ∧
    (∀ x, ContinuousOn (fun t ↦ Vsol x t) (Icc 0 T)) ∧
    (∀ x, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun s ↦ Vsol x s) t) ∧
    (∀ x, ∀ t ∈ Icc 0 T, 0 < Vsol x t) ∧
    (∀ x, ∀ t ∈ Icc 0 T,
      deriv (fun s ↦ Vsol x s) t +
        (k + 1) * Vsol x t * ∑ j : Fin d, coordPartial j (fun y ↦ Vsol y t) x =
      ε * (k * Vsol x t * Laplacian.laplacian (fun y ↦ Vsol y t) x +
        ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2))

/-- Classical `C^{1,1}` solution of the decoupled ratio transport equation `(3.5)`. -/
def IsRatioTransportSol {d : ℕ} (ε T : ℝ)
    (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x, θ x 0 = θ₀ x) ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun y ↦ θ y t)) ∧
    (∀ x, ContinuousOn (fun t ↦ θ x t) (Icc 0 T)) ∧
    (∀ x, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun s ↦ θ x s) t) ∧
    (∀ x, ∀ t ∈ Icc 0 T,
      deriv (fun s ↦ θ x s) t +
        ∑ j : Fin d,
          (Vsol x t - ε * coordPartial j (fun y ↦ Vsol y t) x) *
            coordPartial j (fun y ↦ θ y t) x = 0)

end SpacetimeAndPDE

end Papers.arxiv_2609_13989

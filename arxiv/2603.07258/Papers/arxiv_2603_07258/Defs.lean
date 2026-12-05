/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.HardyMultidisk
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.MvPolynomial.TorusGelfond.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Core Definitions for Polydisk Blaschke Products and Unwinding

This module establishes the core domain, polynomial, Hardy-space, and `L²(𝕋^d)` bridge
definitions for Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in higher
dimensions* (`arXiv:2603.07258`).

## Main declarations

* `Papers.arxiv_2603_07258.polydiskSet`, `Papers.arxiv_2603_07258.closedPolydiskSet`,
  `Papers.arxiv_2603_07258.distinguishedBoundary`, `Papers.arxiv_2603_07258.toTorusPoint`,
  `Papers.arxiv_2603_07258.toMultidiskAmbient`: polydisk domains and torus parametrizations.
* `Papers.arxiv_2603_07258.HardyPolydisk`, `Papers.arxiv_2603_07258.finsuppToInt`,
  `Papers.arxiv_2603_07258.hardyTorusSubmodule`, `Papers.arxiv_2603_07258.toTorusL2`,
  `Papers.arxiv_2603_07258.hardyTorusEquiv`, `Papers.arxiv_2603_07258.evalPolydisk`,
  `Papers.arxiv_2603_07258.norm_evalPolydisk_le`: isometric identification between
  `HardyMultidisk.HardySpace (Fin d) ℂ` and the `L²(𝕋^d)` Hardy subspace, plus evaluation on `𝔻^d`.
* `Papers.arxiv_2603_07258.conjPoly`, `Papers.arxiv_2603_07258.polyMultiDeg`,
  `Papers.arxiv_2603_07258.recipPoly`, `Papers.arxiv_2603_07258.AdmissiblePoly`: reciprocal
  polynomials `P*` and the admissible class `𝒫_d`.
* `Papers.arxiv_2603_07258.blaschkeFun`, `Papers.arxiv_2603_07258.alpha`,
  `Papers.arxiv_2603_07258.beta`, `Papers.arxiv_2603_07258.norm_alpha_lt_one`: rational inner
  functions `P*/P` and normalization constants `α(P)`, `β(P)`.

## Source correspondence

Corresponds to Section 2 ("Notation") and the opening of Section 3 of `Blaschke-nD.tex`
(`arXiv:2603.07258`, lines 77–139).

## Formalization Notes

None in the definitions; see `README.md#formalization-notes` for discrepancies in later
sections.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

/-! ### Section 1: Polydisk domains and torus parametrization -/

/-- The open unit polydisk `𝔻^d = {z ∈ ℂ^d | ∀ i, ‖z i‖ < 1}`. -/
def polydiskSet (d : ℕ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i‖ < 1}

/-- The closed unit polydisk `𝔻̄^d = {z ∈ ℂ^d | ∀ i, ‖z i‖ ≤ 1}`. -/
def closedPolydiskSet (d : ℕ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i‖ ≤ 1}

/-- The distinguished boundary (unit torus) `∂*𝔻^d = {z ∈ ℂ^d | ∀ i, ‖z i‖ = 1}`. -/
def distinguishedBoundary (d : ℕ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i‖ = 1}

/-- Standard parametrization `θ ↦ (e^{2πi θ_1}, ..., e^{2πi θ_d})` from `UnitAddTorus (Fin d)`
to the distinguished boundary `∂*𝔻^d ⊂ ℂ^d`. -/
noncomputable def toTorusPoint {d : ℕ} (θ : UnitAddTorus (Fin d)) : Fin d → ℂ :=
  fun i ↦ fourier (T := (1 : ℝ)) (1 : ℤ) (θ i)

/-- Canonical identification of `Fin d → ℂ` with `HardyMultidisk.MultidiskAmbient (Fin d)`. -/
noncomputable def toMultidiskAmbient {d : ℕ} (z : Fin d → ℂ) :
    HardyMultidisk.MultidiskAmbient (Fin d) :=
  ⟨z, Memℓp.all z⟩

@[simp]
theorem mem_polydiskSet_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ polydiskSet d ↔ ∀ i, ‖z i‖ < 1 :=
  Iff.rfl

@[simp]
theorem mem_closedPolydiskSet_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ closedPolydiskSet d ↔ ∀ i, ‖z i‖ ≤ 1 :=
  Iff.rfl

@[simp]
theorem mem_distinguishedBoundary_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ distinguishedBoundary d ↔ ∀ i, ‖z i‖ = 1 :=
  Iff.rfl

theorem polydiskSet_subset_closedPolydiskSet (d : ℕ) :
    polydiskSet d ⊆ closedPolydiskSet d := fun _ hz i ↦ (hz i).le

theorem distinguishedBoundary_subset_closedPolydiskSet (d : ℕ) :
    distinguishedBoundary d ⊆ closedPolydiskSet d := fun _ hz i ↦ (hz i).le

theorem zero_mem_polydiskSet (d : ℕ) : (0 : Fin d → ℂ) ∈ polydiskSet d := fun _ ↦ by simp

theorem isOpen_polydiskSet (d : ℕ) : IsOpen (polydiskSet d) := by
  have h : polydiskSet d = ⋂ i : Fin d, {z : Fin d → ℂ | ‖z i‖ < 1} := by
    ext z; simp [polydiskSet]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt ((continuous_apply i).norm) continuous_const

theorem isCompact_closedPolydiskSet (d : ℕ) : IsCompact (closedPolydiskSet d) := by
  have h : closedPolydiskSet d = Set.pi Set.univ fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1 := by
    ext z; simp [closedPolydiskSet]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1

@[simp]
theorem toTorusPoint_apply {d : ℕ} (θ : UnitAddTorus (Fin d)) (i : Fin d) :
    toTorusPoint θ i = fourier (T := (1 : ℝ)) (1 : ℤ) (θ i) := by
  rw [toTorusPoint]

theorem toTorusPoint_eq_fun (d : ℕ) (θ : UnitAddTorus (Fin d)) :
    toTorusPoint θ = fun i ↦ fourier (T := (1 : ℝ)) (1 : ℤ) (θ i) :=
  funext fun i ↦ toTorusPoint_apply θ i

theorem norm_toTorusPoint_apply {d : ℕ} (θ : UnitAddTorus (Fin d)) (i : Fin d) :
    ‖toTorusPoint θ i‖ = 1 := by
  rw [toTorusPoint_apply, fourier_one, Circle.norm_coe]

theorem toTorusPoint_mem_distinguishedBoundary {d : ℕ} (θ : UnitAddTorus (Fin d)) :
    toTorusPoint θ ∈ distinguishedBoundary d :=
  norm_toTorusPoint_apply θ

theorem continuous_toTorusPoint (d : ℕ) : Continuous (toTorusPoint (d := d)) :=
  continuous_pi fun i ↦ (fourier (T := (1 : ℝ)) (1 : ℤ)).continuous.comp (continuous_apply i)

theorem surjective_toTorusPoint (d : ℕ) :
    Set.SurjOn (toTorusPoint (d := d)) Set.univ (distinguishedBoundary d) := fun z hz ↦ by
  have hcoord : ∀ i : Fin d, ∃ t : UnitAddCircle, fourier (T := (1 : ℝ)) (1 : ℤ) t = z i := by
    intro i
    let c : Circle := ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
    let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let t : UnitAddCircle := e.symm c
    refine ⟨t, ?_⟩
    have ht : e t = c := e.apply_symm_apply c
    rw [fourier_one, ← AddCircle.homeomorphCircle_apply one_ne_zero t]
    change ((e t : Circle) : ℂ) = z i
    rw [ht]
  choose θ hθ using hcoord
  exact ⟨θ, Set.mem_univ _, funext hθ⟩

@[simp]
theorem toMultidiskAmbient_apply {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    toMultidiskAmbient z i = z i := by
  rw [toMultidiskAmbient]

theorem toMultidiskAmbient_mem_multidisk_iff {d : ℕ} {z : Fin d → ℂ} :
    toMultidiskAmbient z ∈ HardyMultidisk.multidisk (Fin d) ↔ z ∈ polydiskSet d := by
  simp [HardyMultidisk.mem_multidisk_iff, mem_polydiskSet_iff, toMultidiskAmbient_apply]

theorem toMultidiskAmbient_zero (d : ℕ) :
    toMultidiskAmbient (0 : Fin d → ℂ) = 0 := by
  ext i; exact toMultidiskAmbient_apply 0 i

/-! ### Section 2: Hardy space `H²_d` and isometric `L²(𝕋^d)` bridge -/

/-- The canonical Hardy space `H²_d = HardyMultidisk.HardySpace (Fin d) ℂ`. -/
noncomputable abbrev HardyPolydisk (d : ℕ) :=
  HardyMultidisk.HardySpace (Fin d) ℂ

/-- Multi-index coercion `α : Fin d →₀ ℕ` to integer Fourier frequencies `Fin d → ℤ`. -/
def finsuppToInt {d : ℕ} (α : Fin d →₀ ℕ) : Fin d → ℤ :=
  fun i ↦ (α i : ℤ)

@[simp]
theorem finsuppToInt_apply {d : ℕ} (α : Fin d →₀ ℕ) (i : Fin d) :
    finsuppToInt α i = (α i : ℤ) := by
  rw [finsuppToInt]

theorem finsuppToInt_eq_fun {d : ℕ} (α : Fin d →₀ ℕ) :
    finsuppToInt α = fun i ↦ (α i : ℤ) :=
  funext fun i ↦ finsuppToInt_apply α i

theorem finsuppToInt_injective (d : ℕ) : Function.Injective (finsuppToInt (d := d)) := by
  intro α β h
  ext i
  exact Int.ofNat.inj (congrFun h i)

theorem finsuppToInt_add {d : ℕ} (α β : Fin d →₀ ℕ) :
    finsuppToInt (α + β) = finsuppToInt α + finsuppToInt β := by
  ext i; simp [finsuppToInt]

theorem finsuppToInt_zero (d : ℕ) : finsuppToInt (0 : Fin d →₀ ℕ) = 0 := by
  ext i; simp [finsuppToInt]

private noncomputable def lpCastMeasure {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)}
    (h : μ₁ = μ₂) : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f : UnitAddTorus (Fin d) → ℂ) n =
      UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) n := by
  subst h; rfl

private theorem coeFn_lpCastMeasure_symm {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) (g : Lp ℂ 2 μ₂) :
    (((lpCastMeasure h).symm g : Lp ℂ 2 μ₁) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ₁]
      (g : UnitAddTorus (Fin d) → ℂ) := by
  subst h; rfl

/-- Canonical measure-equality cast from `L²(𝕋^d, volume)` to Mathlib's `mFourierBasis`
measure `Measure.pi (fun _ ↦ AddCircle.haarAddCircle)`. -/
private noncomputable def lpCastToHaar (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))

private theorem lpCastToHaar_mFourierCoeff {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastToHaar d f : UnitAddTorus (Fin d) → ℂ) n =
      UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) n :=
  mFourierCoeff_lpCastMeasure _ f n

private theorem isProb_volume (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

/-- Fourier monomial `mFourier n` as an element of `L²(𝕋^d, volume)`. -/
noncomputable def mFourierLpVol {d : ℕ} (n : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
    (UnitAddTorus.mFourier (d := Fin d) n)

theorem coeFn_mFourierLpVol {d : ℕ} (n : Fin d → ℤ) :
    (mFourierLpVol n : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      UnitAddTorus.mFourier (d := Fin d) n := by
  have := isProb_volume d
  exact ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (UnitAddTorus.mFourier (d := Fin d) n)

private theorem lpCastToHaar_mFourierLpVol {d : ℕ} (n : Fin d → ℤ) :
    lpCastToHaar d (mFourierLpVol n) = UnitAddTorus.mFourierLp (d := Fin d) 2 n := by
  have hae1 :
      (((lpCastToHaar d).symm (UnitAddTorus.mFourierLp (d := Fin d) 2 n) :
          Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        UnitAddTorus.mFourier (d := Fin d) n := by
    refine (coeFn_lpCastMeasure_symm
      (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))
      (UnitAddTorus.mFourierLp (d := Fin d) 2 n)).trans ?_
    have hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)
    have hae := UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 n
    exact hae.filter_mono (le_of_eq (congrArg MeasureTheory.ae hvol))
  have hm : mFourierLpVol (d := d) n =
      (lpCastToHaar d).symm (UnitAddTorus.mFourierLp (d := Fin d) 2 n) := by
    apply MeasureTheory.Lp.ext
    exact (coeFn_mFourierLpVol n).trans hae1.symm
  rw [hm]
  exact (lpCastToHaar d).apply_symm_apply _

/-- The closed Hardy subspace of `L²(𝕋^d)` consisting of functions whose Fourier coefficients
vanish outside `ℕ^d`. -/
noncomputable def hardyTorusSubmodule (d : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  (Submodule.span ℂ
    (Set.range fun α : Fin d →₀ ℕ ↦ mFourierLpVol (d := d) (finsuppToInt α))).topologicalClosure

theorem hardyTorusSubmodule_eq_topologicalClosure (d : ℕ) :
    hardyTorusSubmodule d =
      (Submodule.span ℂ
        (Set.range fun α : Fin d →₀ ℕ ↦
          mFourierLpVol (d := d) (finsuppToInt α))).topologicalClosure := by
  rw [hardyTorusSubmodule]

theorem isClosed_hardyTorusSubmodule (d : ℕ) :
    IsClosed (hardyTorusSubmodule d : Set (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) :=
  Submodule.isClosed_topologicalClosure _

/-- A function `f ∈ L²(𝕋^d)` lies in `hardyTorusSubmodule d` iff all Fourier coefficients with
at least one negative coordinate vanish. -/
theorem mem_hardyTorusSubmodule_iff {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    f ∈ hardyTorusSubmodule d ↔
      ∀ n : Fin d → ℤ, (∃ i, n i < 0) →
        UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) n = 0 := by
  let S : Set (Fin d → ℤ) := Set.range (finsuppToInt (d := d))
  have hmemS : ∀ n : Fin d → ℤ, n ∈ S ↔ ∀ i, 0 ≤ n i := fun n ↦ by
    constructor
    · rintro ⟨α, rfl⟩ i; exact Int.natCast_nonneg (α i)
    · intro hn
      refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (n i).toNat), ?_⟩
      ext i
      simp [finsuppToInt, Int.toNat_of_nonneg (hn i)]
  have hinner_mFourier : ∀ α : Fin d →₀ ℕ, ∀ n : Fin d → ℤ, finsuppToInt α ≠ n →
      ⟪mFourierLpVol (d := d) (finsuppToInt α), mFourierLpVol (d := d) n⟫_ℂ = 0 := by
    intro α n hne
    rw [← (lpCastToHaar d).inner_map_map, lpCastToHaar_mFourierLpVol, lpCastToHaar_mFourierLpVol]
    exact (UnitAddTorus.orthonormal_mFourier (d := Fin d)).2 hne
  have hrepr_vol : ∀ (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (n : Fin d → ℤ),
      UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) n =
        ⟪mFourierLpVol (d := d) n, g⟫_ℂ := fun g n ↦ by
    rw [← lpCastToHaar_mFourierCoeff g n, ← UnitAddTorus.mFourierBasis_repr (lpCastToHaar d g) n,
      HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis,
      ← lpCastToHaar_mFourierLpVol n, (lpCastToHaar d).inner_map_map]
  constructor
  · intro hf n ⟨i, hi⟩
    have hnotS : n ∉ S := fun h ↦ not_le_of_gt hi ((hmemS n).mp h i)
    let spanSub : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
      Submodule.span ℂ
        (Set.range fun α : Fin d →₀ ℕ ↦ mFourierLpVol (d := d) (finsuppToInt α))
    have hmem_orth : mFourierLpVol (d := d) n ∈ spanSubᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨α, rfl⟩
        exact hinner_mFourier α n (fun h ↦ hnotS ⟨α, h⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    have hf_orth : f ∈ spanSubᗮᗮ :=
      Submodule.topologicalClosure_minimal spanSub (Submodule.le_orthogonal_orthogonal spanSub)
        (Submodule.isClosed_orthogonal spanSubᗮ) hf
    have h0 : ⟪mFourierLpVol (d := d) n, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ f).mp hf_orth _ hmem_orth
    exact (hrepr_vol f n).trans h0
  · intro hzero
    have hhas : HasSum (fun α : Fin d →₀ ℕ ↦
        UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) (finsuppToInt α) •
          mFourierLpVol (d := d) (finsuppToInt α)) f := by
      have hall0 := UnitAddTorus.hasSum_mFourier_series_L2 (lpCastToHaar d f)
      have hall : HasSum (fun n : Fin d → ℤ ↦
          UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) n •
            mFourierLpVol (d := d) n) f := by
        have hmapped := (lpCastToHaar d).symm.continuous.continuousAt.tendsto.comp hall0
        have hcomp : ((lpCastToHaar d).symm ∘ fun s : Finset (Fin d → ℤ) ↦
            ∑ n ∈ s, UnitAddTorus.mFourierCoeff (lpCastToHaar d f : UnitAddTorus (Fin d) → ℂ) n •
              UnitAddTorus.mFourierLp (d := Fin d) 2 n) =
            fun s : Finset (Fin d → ℤ) ↦
              ∑ n ∈ s, UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) n •
                mFourierLpVol (d := d) n := by
          funext s
          simp only [Function.comp_apply, map_sum, map_smul, lpCastToHaar_mFourierCoeff,
            ← lpCastToHaar_mFourierLpVol, LinearIsometryEquiv.symm_apply_apply]
        change Filter.Tendsto _ Filter.atTop (𝓝 f)
        have hsym : (lpCastToHaar d).symm (lpCastToHaar d f) = f :=
          (lpCastToHaar d).symm_apply_apply f
        rw [hsym] at hmapped
        simpa [HasSum, hcomp] using hmapped
      let gfn : (Fin d → ℤ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := fun n ↦
        UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) n • mFourierLpVol (d := d) n
      have hind : HasSum (Set.indicator S gfn) f := by
        refine hall.congr_fun fun n ↦ ?_
        by_cases hn : n ∈ S
        · simp [gfn, Set.indicator_of_mem hn]
        · have hneg : ∃ i, n i < 0 := by
            by_contra hnn; push Not at hnn; exact hn ((hmemS n).mpr hnn)
          simp [gfn, Set.indicator_of_notMem hn, hzero n hneg]
      have hsub : HasSum (fun x : S ↦ gfn x.1) f :=
        (hasSum_subtype_iff_indicator (s := S) (f := gfn)).mpr hind
      exact (Equiv.hasSum_iff (Equiv.ofInjective _ (finsuppToInt_injective d))).mpr hsub
    exact (isClosed_hardyTorusSubmodule d).mem_of_tendsto hhas
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ <|
          Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨α, rfl⟩)

private noncomputable def embedHardyToIntL2 (d : ℕ) :
    HardyPolydisk d →ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun f :=
    ⟨Function.extend (finsuppToInt (d := d)) (fun α ↦ f α) (fun _ ↦ 0), by
      have hsf : Summable (fun α : Fin d →₀ ℕ ↦ ‖f α‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp f).summable (by norm_num)
      have hext : Summable (fun n : Fin d → ℤ ↦
          ‖Function.extend (finsuppToInt (d := d)) (fun α ↦ f α) (fun _ ↦ 0) n‖ ^ (2 : ℝ)) := by
        refine (Function.Injective.summable_iff (finsuppToInt_injective d) (fun n hn ↦ by
          rw [Function.extend_apply' _ _ _ hn]; simp)).mp ?_
        refine hsf.congr fun α ↦ ?_
        change ‖f α‖ ^ (2 : ℝ) =
          ‖Function.extend (finsuppToInt (d := d)) (fun β ↦ f β) (fun _ ↦ 0)
            (finsuppToInt α)‖ ^ (2 : ℝ)
        rw [Function.Injective.extend_apply (finsuppToInt_injective d)]
      exact memℓp_gen (by simpa using hext)⟩
  map_add' f g := by
    ext n
    change Function.extend finsuppToInt (fun α ↦ (f + g) α) (fun _ ↦ 0) n =
      Function.extend finsuppToInt (fun α ↦ f α) (fun _ ↦ 0) n +
        Function.extend finsuppToInt (fun α ↦ g α) (fun _ ↦ 0) n
    by_cases h : ∃ α, finsuppToInt α = n
    · rcases h with ⟨α, rfl⟩
      simp [Function.Injective.extend_apply (finsuppToInt_injective d)]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c f := by
    ext n
    change Function.extend finsuppToInt (fun α ↦ (c • f) α) (fun _ ↦ 0) n =
      c * Function.extend finsuppToInt (fun α ↦ f α) (fun _ ↦ 0) n
    by_cases h : ∃ α, finsuppToInt α = n
    · rcases h with ⟨α, rfl⟩
      simp [Function.Injective.extend_apply (finsuppToInt_injective d)]
    · simp [Function.extend_apply' _ _ _ h]
  norm_map' f := by
    have hsf : Summable (fun α : Fin d →₀ ℕ ↦ ‖f α‖ ^ (2 : ℝ)) := by
      simpa using (lp.memℓp f).summable (by norm_num)
    have hext : Memℓp (Function.extend (finsuppToInt (d := d)) (fun α ↦ f α) (fun _ ↦ 0)) 2 := by
      refine memℓp_gen ?_
      have hs : Summable (fun n : Fin d → ℤ ↦
          ‖Function.extend (finsuppToInt (d := d)) (fun α ↦ f α) (fun _ ↦ 0) n‖ ^ (2 : ℝ)) := by
        refine (Function.Injective.summable_iff (finsuppToInt_injective d) (fun n hn ↦ by
          rw [Function.extend_apply' _ _ _ hn]; simp)).mp ?_
        refine hsf.congr fun α ↦ ?_
        change ‖f α‖ ^ (2 : ℝ) =
          ‖Function.extend (finsuppToInt (d := d)) (fun β ↦ f β) (fun _ ↦ 0)
            (finsuppToInt α)‖ ^ (2 : ℝ)
        rw [Function.Injective.extend_apply (finsuppToInt_injective d)]
      simpa using hs
    let u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ⟨_, hext⟩
    change ‖u‖ = ‖f‖
    have hf := (lp.hasSum_norm (p := 2) (by norm_num) f).tsum_eq
    have hu := (lp.hasSum_norm (p := 2) (by norm_num) u).tsum_eq
    have hsq : ‖u‖ ^ 2 = ‖f‖ ^ 2 := by
      have hf2 : ∑' α : Fin d →₀ ℕ, ‖f α‖ ^ 2 = ‖f‖ ^ 2 := by simpa using hf
      have hu2 : ∑' n : Fin d → ℤ, ‖u n‖ ^ 2 = ‖u‖ ^ 2 := by simpa using hu
      rw [← hu2, ← hf2]
      have hfn : (fun n : Fin d → ℤ ↦ ‖u n‖ ^ 2) =
          Function.extend (finsuppToInt (d := d)) (fun α ↦ ‖f α‖ ^ 2)
            (fun _ : Fin d → ℤ ↦ (0 : ℝ)) := by
        ext n
        by_cases h : ∃ α, finsuppToInt α = n
        · rcases h with ⟨α, rfl⟩
          change ‖Function.extend finsuppToInt (fun β ↦ f β) (fun _ ↦ 0)
            (finsuppToInt α)‖ ^ 2 = _
          rw [Function.Injective.extend_apply (finsuppToInt_injective d),
            Function.Injective.extend_apply (finsuppToInt_injective d)]
        · have hu0 : u n = 0 := by
            change Function.extend finsuppToInt (fun α ↦ f α) (fun _ ↦ 0) n = 0
            exact Function.extend_apply' _ _ _ h
          rw [Function.extend_apply' _ _ _ h]
          simp [hu0]
      rw [hfn]
      exact tsum_extend_zero (finsuppToInt_injective d) (fun α ↦ ‖f α‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg f)).mp hsq

/-- Canonical isometric embedding `H²_d →ₗᵢ[ℂ] L²(𝕋^d)` identifying Taylor coefficients with
nonnegative-frequency Fourier coefficients on `UnitAddTorus (Fin d)`. -/
noncomputable def toTorusL2 (d : ℕ) :
    HardyPolydisk d →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).symm
      |>.toLinearIsometry.comp
    ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm.toLinearIsometry.comp
      (embedHardyToIntL2 d))

@[simp]
theorem mFourierCoeff_toTorusL2_nat {d : ℕ} (f : HardyPolydisk d) (α : Fin d →₀ ℕ) :
    UnitAddTorus.mFourierCoeff ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ)
      (finsuppToInt α) = f α := by
  have heq : lpCastToHaar d (toTorusL2 d f) =
      (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm (embedHardyToIntL2 d f) := by
    rw [toTorusL2, lpCastToHaar]
    exact (lpCastMeasure _).apply_symm_apply _
  rw [← lpCastToHaar_mFourierCoeff, heq, ← UnitAddTorus.mFourierBasis_repr,
    LinearIsometryEquiv.apply_symm_apply]
  change Function.extend finsuppToInt (fun β ↦ f β) (fun _ ↦ 0) (finsuppToInt α) = f α
  exact Function.Injective.extend_apply (finsuppToInt_injective d) _ _ α

theorem mFourierCoeff_toTorusL2_neg {d : ℕ} (f : HardyPolydisk d) {n : Fin d → ℤ}
    (hn : ∃ i, n i < 0) :
    UnitAddTorus.mFourierCoeff
      ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) n = 0 := by
  have heq : lpCastToHaar d (toTorusL2 d f) =
      (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm (embedHardyToIntL2 d f) := by
    rw [toTorusL2, lpCastToHaar]
    exact (lpCastMeasure _).apply_symm_apply _
  rw [← lpCastToHaar_mFourierCoeff, heq, ← UnitAddTorus.mFourierBasis_repr,
    LinearIsometryEquiv.apply_symm_apply]
  change Function.extend finsuppToInt (fun β ↦ f β) (fun _ ↦ 0) n = 0
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨β, rfl⟩
  rcases hn with ⟨i, hi⟩
  exact not_lt_of_ge (Int.natCast_nonneg (β i)) hi

theorem toTorusL2_mem_hardyTorusSubmodule {d : ℕ} (f : HardyPolydisk d) :
    toTorusL2 d f ∈ hardyTorusSubmodule d :=
  (mem_hardyTorusSubmodule_iff _).mpr fun _ hn ↦ mFourierCoeff_toTorusL2_neg f hn

theorem toTorusL2_monomialVec {d : ℕ} (α : Fin d →₀ ℕ) (c : ℂ) :
    toTorusL2 d (HardyMultidisk.monomialVec (Fin d) α c) =
      c • mFourierLpVol (d := d) (finsuppToInt α) := by
  classical
  apply (lpCastToHaar d).injective
  apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
  ext n
  have h1 : (UnitAddTorus.mFourierBasis (d := Fin d)).repr
      (lpCastToHaar d (toTorusL2 d (HardyMultidisk.monomialVec (Fin d) α c))) n =
      UnitAddTorus.mFourierCoeff
        ((toTorusL2 d (HardyMultidisk.monomialVec (Fin d) α c) : Lp ℂ 2 volume) :
          UnitAddTorus (Fin d) → ℂ) n := by
    rw [UnitAddTorus.mFourierBasis_repr, lpCastToHaar_mFourierCoeff]
  have h2 : (UnitAddTorus.mFourierBasis (d := Fin d)).repr
      (lpCastToHaar d (c • mFourierLpVol (d := d) (finsuppToInt α))) n =
      if finsuppToInt α = n then c else 0 := by
    rw [map_smul, map_smul, lpCastToHaar_mFourierLpVol, ← UnitAddTorus.coe_mFourierBasis,
      HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    by_cases h : finsuppToInt α = n <;> simp [h]
  rw [h1, h2]
  by_cases h : ∃ β, finsuppToInt β = n
  · rcases h with ⟨β, rfl⟩
    rw [mFourierCoeff_toTorusL2_nat, HardyMultidisk.monomialVec_apply]
    by_cases hba : β = α
    · subst hba; simp
    · have hne : finsuppToInt α ≠ finsuppToInt β :=
        fun heq ↦ hba (finsuppToInt_injective d heq.symm)
      simp [hba, hne]
  · have hneg : ∃ i, n i < 0 := by
      by_contra hnn; push Not at hnn
      refine h ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (n i).toNat), ?_⟩
      ext i; simp [finsuppToInt, Int.toNat_of_nonneg (hnn i)]
    have hne : finsuppToInt α ≠ n := fun heq ↦ h ⟨α, heq⟩
    rw [mFourierCoeff_toTorusL2_neg _ hneg]
    simp [hne]

private noncomputable def toTorusSubmoduleIsometry (d : ℕ) :
    HardyPolydisk d →ₗᵢ[ℂ] hardyTorusSubmodule d where
  toFun f := ⟨toTorusL2 d f, toTorusL2_mem_hardyTorusSubmodule f⟩
  map_add' f g := Subtype.ext (map_add _ f g)
  map_smul' c f := Subtype.ext (map_smul _ c f)
  norm_map' f := (toTorusL2 d).norm_map f

private theorem toTorusSubmoduleIsometry_surjective (d : ℕ) :
    Function.Surjective (toTorusSubmoduleIsometry d) := by
  rintro ⟨g, hg⟩
  have hmemℓp : Memℓp (fun α : Fin d →₀ ℕ ↦
      UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) (finsuppToInt α)) 2 := by
    have hrep : Summable fun n : Fin d → ℤ ↦
        ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr (lpCastToHaar d g) n‖ ^ (2 : ℝ) :=
      (lp.memℓp ((UnitAddTorus.mFourierBasis (d := Fin d)).repr (lpCastToHaar d g))).summable
        (by norm_num)
    refine memℓp_gen ?_
    have hcomp : Summable fun α : Fin d →₀ ℕ ↦
        ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr (lpCastToHaar d g)
          (finsuppToInt α)‖ ^ (2 : ℝ) :=
      hrep.comp_injective (finsuppToInt_injective d)
    simpa [UnitAddTorus.mFourierBasis_repr, lpCastToHaar_mFourierCoeff] using hcomp
  refine ⟨⟨fun α ↦ UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) (finsuppToInt α),
    hmemℓp⟩, Subtype.ext ?_⟩
  apply (lpCastToHaar d).injective
  apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
  ext n
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr,
    lpCastToHaar_mFourierCoeff, lpCastToHaar_mFourierCoeff]
  change UnitAddTorus.mFourierCoeff
    ((toTorusL2 d ⟨fun α ↦ UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ)
        (finsuppToInt α), hmemℓp⟩ : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) n =
    UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) n
  by_cases h : ∃ α, finsuppToInt α = n
  · rcases h with ⟨α, rfl⟩
    exact mFourierCoeff_toTorusL2_nat _ α
  · have hneg : ∃ i, n i < 0 := by
      by_contra hnn; push Not at hnn
      refine h ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (n i).toNat), ?_⟩
      ext i; simp [finsuppToInt, Int.toNat_of_nonneg (hnn i)]
    rw [mFourierCoeff_toTorusL2_neg _ hneg, (mem_hardyTorusSubmodule_iff g).mp hg n hneg]

/-- Isometric equivalence `H²_d ≃ₗᵢ[ℂ] hardyTorusSubmodule d` between the Taylor-series Hardy
space `HardyMultidisk.HardySpace (Fin d) ℂ` and the `L²(𝕋^d)` Hardy subspace. -/
noncomputable def hardyTorusEquiv (d : ℕ) :
    HardyPolydisk d ≃ₗᵢ[ℂ] hardyTorusSubmodule d :=
  LinearIsometryEquiv.ofSurjective (toTorusSubmoduleIsometry d)
    (toTorusSubmoduleIsometry_surjective d)

@[simp]
theorem coe_hardyTorusEquiv_apply {d : ℕ} (f : HardyPolydisk d) :
    ((hardyTorusEquiv d f : hardyTorusSubmodule d) :
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) = toTorusL2 d f := by
  rw [hardyTorusEquiv, LinearIsometryEquiv.coe_ofSurjective]
  rfl

@[simp]
theorem hardyTorusEquiv_symm_apply_coeff {d : ℕ} (g : hardyTorusSubmodule d) (α : Fin d →₀ ℕ) :
    (hardyTorusEquiv d).symm g α =
      UnitAddTorus.mFourierCoeff ((g : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ)
        (finsuppToInt α) := by
  have h := mFourierCoeff_toTorusL2_nat ((hardyTorusEquiv d).symm g) α
  rw [← coe_hardyTorusEquiv_apply, LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- Inner product in `HardyPolydisk d` coincides with the `L²(𝕋^d)` inner product of boundary
functions: `⟪f, g⟫ = ∫_{𝕋^d} conj(f(e^{iθ})) * g(e^{iθ}) dθ`. -/
theorem inner_toTorusL2 {d : ℕ} (f g : HardyPolydisk d) :
    ⟪toTorusL2 d f, toTorusL2 d g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (toTorusL2 d).inner_map_map f g

/-- Evaluation of `f ∈ H²_d` at `z ∈ 𝔻^d`, returning `0` outside `polydiskSet d`. -/
noncomputable def evalPolydisk {d : ℕ} (f : HardyPolydisk d) (z : Fin d → ℂ) : ℂ :=
  let _ := Classical.propDecidable (z ∈ polydiskSet d)
  if hz : z ∈ polydiskSet d then
    HardyMultidisk.evalAt (toMultidiskAmbient z)
      (toMultidiskAmbient_mem_multidisk_iff.mpr hz) f
  else 0

theorem evalPolydisk_of_mem {d : ℕ} (f : HardyPolydisk d) {z : Fin d → ℂ}
    (hz : z ∈ polydiskSet d) :
    evalPolydisk f z =
      HardyMultidisk.evalAt (toMultidiskAmbient z)
        (toMultidiskAmbient_mem_multidisk_iff.mpr hz) f := by
  classical
  simp only [evalPolydisk]
  exact dite_eq_left hz

theorem evalPolydisk_eq_tsum {d : ℕ} (f : HardyPolydisk d) {z : Fin d → ℂ}
    (hz : z ∈ polydiskSet d) :
    evalPolydisk f z = ∑' α : Fin d →₀ ℕ, (∏ i : Fin d, z i ^ α i) * f α := by
  rw [evalPolydisk_of_mem f hz, HardyMultidisk.evalAt_def]
  refine tsum_congr fun α ↦ ?_
  rw [HardyMultidisk.monomialEval_def, smul_eq_mul]
  congr 1
  have hprod : ∏ i ∈ α.support, (toMultidiskAmbient z) i ^ α i = ∏ i : Fin d, z i ^ α i :=
    (Finset.prod_subset (f := fun i : Fin d ↦ (toMultidiskAmbient z) i ^ α i)
      (Finset.subset_univ α.support) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).trans
      (Finset.prod_congr rfl fun i _ ↦ by rw [toMultidiskAmbient_apply])
  exact hprod

@[simp]
theorem evalPolydisk_zero_point {d : ℕ} (f : HardyPolydisk d) :
    evalPolydisk f 0 = f 0 := by
  rw [evalPolydisk_eq_tsum f (zero_mem_polydiskSet d), tsum_eq_single (0 : Fin d →₀ ℕ)]
  · simp
  · intro α hα
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
    have hprod : (∏ j : Fin d, (0 : ℂ) ^ α j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (Finsupp.mem_support_iff.mp hi))
    simp [hprod]

theorem evalPolydisk_add {d : ℕ} (f g : HardyPolydisk d) (z : Fin d → ℂ) :
    evalPolydisk (f + g) z = evalPolydisk f z + evalPolydisk g z := by
  classical
  by_cases hz : z ∈ polydiskSet d
  · simp [evalPolydisk_of_mem _ hz]
  · simp [evalPolydisk, hz]

theorem evalPolydisk_sub {d : ℕ} (f g : HardyPolydisk d) (z : Fin d → ℂ) :
    evalPolydisk (f - g) z = evalPolydisk f z - evalPolydisk g z := by
  classical
  by_cases hz : z ∈ polydiskSet d
  · simp [evalPolydisk_of_mem _ hz]
  · simp [evalPolydisk, hz]

theorem evalPolydisk_smul {d : ℕ} (c : ℂ) (f : HardyPolydisk d) (z : Fin d → ℂ) :
    evalPolydisk (c • f) z = c * evalPolydisk f z := by
  classical
  by_cases hz : z ∈ polydiskSet d
  · simp [evalPolydisk_of_mem _ hz]
  · simp [evalPolydisk, hz]

theorem eq_zero_of_forall_evalPolydisk_eq_zero {d : ℕ} {f : HardyPolydisk d}
    (hf : ∀ z ∈ polydiskSet d, evalPolydisk f z = 0) : f = 0 :=
  HardyMultidisk.eq_zero_of_forall_evalAt_eq_zero fun z hz ↦ by
    have hz' : (fun i ↦ z i) ∈ polydiskSet d := hz
    have h := hf (fun i ↦ z i) hz'
    rw [evalPolydisk_of_mem f hz'] at h
    have hza : toMultidiskAmbient (fun i ↦ z i) = z := by
      ext i; exact toMultidiskAmbient_apply _ i
    simpa [hza] using h

private theorem hasSum_fin_prod_pow {d : ℕ} (a : Fin d → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) :
    HasSum (fun α : Fin d → ℕ ↦ ∏ i : Fin d, (a i) ^ (α i))
      (∏ i : Fin d, (1 - a i)⁻¹) := by
  induction d with
  | zero =>
    change HasSum (fun _ : Fin 0 → ℕ ↦ (1 : ℝ)) 1
    simp
  | succ d ih =>
    have h0 : HasSum (fun k : ℕ ↦ (a 0) ^ k) (1 - a 0)⁻¹ :=
      hasSum_geometric_of_lt_one (ha0 0) (ha1 0)
    have htail : HasSum (fun β : Fin d → ℕ ↦ ∏ i : Fin d, (a i.succ) ^ (β i))
        (∏ i : Fin d, (1 - a i.succ)⁻¹) :=
      ih (fun i ↦ a i.succ) (fun i ↦ ha0 i.succ) (fun i ↦ ha1 i.succ)
    have hsum_prod : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        (a 0) ^ p.1 * ∏ i : Fin d, (a i.succ) ^ (p.2 i)) := by
      refine summable_of_sum_le
        (c := (1 - a 0)⁻¹ * (∏ i : Fin d, (1 - a i.succ)⁻¹))
        (fun p ↦ mul_nonneg (pow_nonneg (ha0 0) _)
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha0 i.succ) _)) fun s ↦ ?_
      let s1 : Finset ℕ := s.image Prod.fst
      let s2 : Finset (Fin d → ℕ) := s.image Prod.snd
      calc ∑ p ∈ s, (a 0) ^ p.1 * ∏ i : Fin d, (a i.succ) ^ (p.2 i)
          ≤ ∑ p ∈ s1 ×ˢ s2, (a 0) ^ p.1 * ∏ i : Fin d, (a i.succ) ^ (p.2 i) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
                Finset.mem_image_of_mem _ hp⟩)
              (fun _ _ _ ↦ mul_nonneg (pow_nonneg (ha0 0) _)
                (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha0 i.succ) _))
        _ = (∑ k ∈ s1, (a 0) ^ k) * (∑ β ∈ s2, ∏ i : Fin d, (a i.succ) ^ (β i)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact (Finset.mul_sum s2 (fun β ↦ ∏ i : Fin d, a i.succ ^ β i) (a 0 ^ k)).symm
        _ ≤ (1 - a 0)⁻¹ * (∏ i : Fin d, (1 - a i.succ)⁻¹) :=
            mul_le_mul
              (h0.summable.sum_le_tsum s1 (fun _ _ ↦ pow_nonneg (ha0 0) _) |>.trans_eq h0.tsum_eq)
              (htail.summable.sum_le_tsum s2
                (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha0 i.succ) _) |>.trans_eq
                htail.tsum_eq)
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha0 i.succ) _)
              (inv_nonneg.mpr (sub_pos.mpr (ha1 0)).le)
    have hmul := h0.mul htail hsum_prod
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun α ↦ (α 0, fun i ↦ α i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun α ↦ by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j; rfl
        right_inv := fun ⟨k, β⟩ ↦ by ext <;> rfl }
    rw [Fin.prod_univ_succ]
    refine ((Equiv.hasSum_iff e).mpr hmul).congr_fun fun α ↦ ?_
    simp [e, Fin.prod_univ_succ]

/-- Norm bound on point evaluation `|f(z)| ≤ ‖f‖ * √(∏ (1 - |z_i|²)⁻¹)` for `z ∈ 𝔻^d`. -/
theorem norm_evalPolydisk_le {d : ℕ} (f : HardyPolydisk d) {z : Fin d → ℂ}
    (hz : z ∈ polydiskSet d) :
    ‖evalPolydisk f z‖ ≤
      ‖f‖ * Real.sqrt (∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹) := by
  have hz' := toMultidiskAmbient_mem_multidisk_iff.mpr hz
  rw [evalPolydisk_of_mem f hz]
  have hle := (HardyMultidisk.evalAt (E := ℂ) (toMultidiskAmbient z) hz').le_opNorm f
  have hnorm := HardyMultidisk.norm_evalAt_le (E := ℂ) (toMultidiskAmbient z) hz'
  have hsum : ∑' α : Fin d →₀ ℕ, ‖HardyMultidisk.monomialEval (toMultidiskAmbient z) α‖ ^ 2 =
      ∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹ := by
    have hpi := hasSum_fin_prod_pow (fun i : Fin d ↦ ‖z i‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (fun i ↦ by nlinarith [hz i, norm_nonneg (z i)])
    have hfin := (Equiv.hasSum_iff (Finsupp.equivFunOnFinite (α := Fin d) (M := ℕ))).mpr hpi
    rw [← hfin.tsum_eq]
    refine tsum_congr fun α ↦ ?_
    rw [HardyMultidisk.norm_monomialEval, ← Finset.prod_pow]
    symm
    have hsub1 : ((fun α : Fin d → ℕ ↦ ∏ i : Fin d, (‖z i‖ ^ 2) ^ α i) ∘
        Finsupp.equivFunOnFinite) α = ∏ i : Fin d, (‖z i‖ ^ 2) ^ (α i) := by
      simp [Finsupp.equivFunOnFinite]
    rw [hsub1]
    have hprod : ∏ i ∈ α.support, (‖toMultidiskAmbient z i‖ ^ α i) ^ 2 =
        ∏ i : Fin d, (‖z i‖ ^ 2) ^ α i := by
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
        (Finset.prod_subset (f := fun i : Fin d ↦ (‖z i‖ ^ 2) ^ α i)
          (Finset.subset_univ α.support) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
      rw [toMultidiskAmbient_apply, ← pow_mul, ← pow_mul, mul_comm]
    exact hprod.symm
  rw [hsum] at hnorm
  calc ‖HardyMultidisk.evalAt (toMultidiskAmbient z) hz' f‖
      ≤ ‖HardyMultidisk.evalAt (E := ℂ) (toMultidiskAmbient z) hz'‖ * ‖f‖ := hle
    _ ≤ Real.sqrt (∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹) * ‖f‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)
    _ = ‖f‖ * Real.sqrt (∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹) := mul_comm _ _

/-! ### Section 3: Reciprocal polynomials `P*` and the admissible class `𝒫_d` -/

/-- The polynomial `P̄` obtained by complex-conjugating every coefficient of `P`. -/
noncomputable def conjPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.map (starRingEnd ℂ) P

/-- The multidegree `d° P = (d°_1 P, ..., d°_d P)` as a finitely supported function `Fin d →₀ ℕ`. -/
noncomputable def polyMultiDeg {d : ℕ} (P : MvPolynomial (Fin d) ℂ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ P.degreeOf i

/-- The reciprocal polynomial `P*(z) = z^{d° P} P̄(z_1⁻¹, ..., z_d⁻¹)` defined explicitly via
its coefficient reflection `∑_{m ∈ supp P} conj(c_m) z^{d° P - m}`. -/
noncomputable def recipPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  ∑ m ∈ P.support, MvPolynomial.monomial (polyMultiDeg P - m) (conj (P.coeff m))

@[simp]
theorem conjPoly_coeff {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (m : Fin d →₀ ℕ) :
    (conjPoly P).coeff m = conj (P.coeff m) :=
  MvPolynomial.coeff_map (starRingEnd ℂ) P m

@[simp]
theorem polyMultiDeg_apply {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (i : Fin d) :
    polyMultiDeg P i = P.degreeOf i := by
  rw [polyMultiDeg]; rfl

theorem le_polyMultiDeg_of_mem_support {d : ℕ} {P : MvPolynomial (Fin d) ℂ} {m : Fin d →₀ ℕ}
    (hm : m ∈ P.support) : m ≤ polyMultiDeg P :=
  fun i ↦ MvPolynomial.le_degreeOf_of_mem_support i hm

theorem recipPoly_coeff_of_le {d : ℕ} (P : MvPolynomial (Fin d) ℂ) {n : Fin d →₀ ℕ}
    (hn : n ≤ polyMultiDeg P) :
    (recipPoly P).coeff n = conj (P.coeff (polyMultiDeg P - n)) := by
  rw [recipPoly, MvPolynomial.coeff_sum]
  by_cases hmem : polyMultiDeg P - n ∈ P.support
  · rw [Finset.sum_eq_single (polyMultiDeg P - n)]
    · have hsub : polyMultiDeg P - (polyMultiDeg P - n) = n := by
        ext i; simp only [Finsupp.tsub_apply]; exact Nat.sub_sub_self (hn i)
      rw [hsub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro m hm hne
      rw [MvPolynomial.coeff_monomial]
      refine ite_eq_right fun heq ↦ hne ?_
      have hle := le_polyMultiDeg_of_mem_support hm
      ext i
      have h1 : polyMultiDeg P i - m i = n i := by
        simpa [Finsupp.tsub_apply] using congrFun (congrArg DFunLike.coe heq) i
      have h2 := hle i
      have h3 := hn i
      simp only [Finsupp.tsub_apply]; omega
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff (polyMultiDeg P - n) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
    · intro m hm
      rw [MvPolynomial.coeff_monomial]
      refine ite_eq_right fun heq ↦ hmem ?_
      have hle := le_polyMultiDeg_of_mem_support hm
      have hmeq : m = polyMultiDeg P - n := by
        ext i
        have h1 : polyMultiDeg P i - m i = n i := by
          simpa [Finsupp.tsub_apply] using congrFun (congrArg DFunLike.coe heq) i
        have h2 := hle i
        have h3 := hn i
        simp only [Finsupp.tsub_apply]; omega
      exact hmeq ▸ hm

theorem recipPoly_eval_zero {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.eval 0 (recipPoly P) = conj (P.coeff (polyMultiDeg P)) := by
  have h0 : (0 : Fin d →₀ ℕ) ≤ polyMultiDeg P := fun _ ↦ Nat.zero_le _
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    recipPoly_coeff_of_le P h0, tsub_zero]

/-- Explicit evaluation formula `P*(z) = (∏_i z_i^{d°_i P}) * P̄(z_1⁻¹, ..., z_d⁻¹)` when
all coordinates `z_i` are nonzero. -/
theorem recipPoly_eval_of_ne_zero {d : ℕ} (P : MvPolynomial (Fin d) ℂ) {z : Fin d → ℂ}
    (hz : ∀ i, z i ≠ 0) :
    MvPolynomial.eval z (recipPoly P) =
      (∏ i : Fin d, z i ^ polyMultiDeg P i) *
        MvPolynomial.eval (fun i ↦ (z i)⁻¹) (conjPoly P) := by
  rw [recipPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  have hsupp : (conjPoly P).support = P.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, conjPoly_coeff, map_ne_zero]
  rw [hsupp]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.eval_monomial, conjPoly_coeff]
  have hle := le_polyMultiDeg_of_mem_support hm
  have h2 : ∏ i ∈ (polyMultiDeg P - m).support, z i ^ (polyMultiDeg P - m) i =
      ∏ i : Fin d, z i ^ (polyMultiDeg P - m) i :=
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hprod : (∏ i : Fin d, z i ^ polyMultiDeg P i) * ∏ i : Fin d, (z i)⁻¹ ^ m i =
      ∏ i ∈ (polyMultiDeg P - m).support, z i ^ (polyMultiDeg P - m) i := by
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmi : m i ≤ polyMultiDeg P i := hle i
    rw [Finsupp.tsub_apply, inv_pow]
    have hsplit : z i ^ polyMultiDeg P i = z i ^ (polyMultiDeg P i - m i) * z i ^ m i := by
      rw [← pow_add, Nat.sub_add_cancel hmi]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hz i)), mul_one]
  calc conj (P.coeff m) * ∏ i ∈ (polyMultiDeg P - m).support, z i ^ (polyMultiDeg P - m) i
      = conj (P.coeff m) *
          ((∏ i : Fin d, z i ^ polyMultiDeg P i) * ∏ i : Fin d, (z i)⁻¹ ^ m i) := by
          rw [hprod]
    _ = (∏ i : Fin d, z i ^ polyMultiDeg P i) *
          (conj (P.coeff m) * ∏ i : Fin d, (z i)⁻¹ ^ m i) := by ring

/-- Boundary identity: on `∂*𝔻^d`, `P*(z) = z^{d° P} * conj(P(z))`. -/
theorem recipPoly_eval_on_distinguishedBoundary {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {z : Fin d → ℂ} (hz : z ∈ distinguishedBoundary d) :
    MvPolynomial.eval z (recipPoly P) =
      (∏ i : Fin d, z i ^ polyMultiDeg P i) * conj (MvPolynomial.eval z P) := by
  have hne : ∀ i, z i ≠ 0 := fun i h0 ↦ by have := hz i; simp [h0] at this
  rw [recipPoly_eval_of_ne_zero P hne]
  congr 1
  have hinv : (fun i ↦ (z i)⁻¹) = fun i ↦ conj (z i) := funext fun i ↦ by
    have hmul : z i * conj (z i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; norm_num
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv, conjPoly, MvPolynomial.eval_map]
  simpa using (MvPolynomial.hom_eval₂ P (RingHom.id ℂ) (starRingEnd ℂ) z).symm

/-- On `∂*𝔻^d`, `|P*(z)| = |P(z)|`. -/
theorem norm_recipPoly_eval_on_distinguishedBoundary {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {z : Fin d → ℂ} (hz : z ∈ distinguishedBoundary d) :
    ‖MvPolynomial.eval z (recipPoly P)‖ = ‖MvPolynomial.eval z P‖ := by
  rw [recipPoly_eval_on_distinguishedBoundary P hz, norm_mul, norm_prod, Complex.norm_conj]
  have h1 : (∏ i : Fin d, ‖z i ^ polyMultiDeg P i‖) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, hz i, one_pow]
  rw [h1, one_mul]

/-- The class `𝒫_d` of admissible polynomials in `ℂ[z_1, ..., z_d]`: nonconstant, with no zeros
on `𝔻^d ∪ ∂*𝔻^d`, and relatively prime to `P*`. -/
structure AdmissiblePoly (d : ℕ) where
  /-- The underlying multivariate polynomial `P ∈ ℂ[z_1, ..., z_d]`. -/
  poly : MvPolynomial (Fin d) ℂ
  /-- `P` is nonconstant (at least one coordinate degree is positive). -/
  nonconst : polyMultiDeg poly ≠ 0
  /-- `P` has no zeros on the open polydisk `𝔻^d`. -/
  no_zero_polydisk : ∀ z ∈ polydiskSet d, MvPolynomial.eval z poly ≠ 0
  /-- `P` has no zeros on the distinguished boundary `∂*𝔻^d`. -/
  no_zero_boundary : ∀ z ∈ distinguishedBoundary d, MvPolynomial.eval z poly ≠ 0
  /-- `P` and `P*` have no non-unit common polynomial factors. -/
  relPrime_recip : IsRelPrime poly (recipPoly poly)

@[ext]
theorem AdmissiblePoly.ext {d : ℕ} {P Q : AdmissiblePoly d} (h : P.poly = Q.poly) : P = Q := by
  cases P; cases Q; simp_all

/-- Every admissible polynomial `P ∈ 𝒫_d` has no zeros on the entire closed polydisk `𝔻̄^d`.
Proved by 1-variable Hurwitz induction on the number of coordinates with `‖z i‖ < 1`. -/
theorem AdmissiblePoly.no_zero_closedPolydisk {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz : z ∈ closedPolydiskSet d) :
    MvPolynomial.eval z P.poly ≠ 0 := by
  classical
  suffices h : ∀ k : ℕ, ∀ w ∈ closedPolydiskSet d,
      (Finset.univ.filter fun i : Fin d ↦ ‖w i‖ < 1).card = k →
      MvPolynomial.eval w P.poly ≠ 0 by
    exact h _ z hz rfl
  intro k
  induction k with
  | zero =>
    intro w hw hcard
    apply P.no_zero_boundary w
    intro i
    have hnot : i ∉ Finset.univ.filter (fun j : Fin d ↦ ‖w j‖ < 1) := by
      rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm (hw i) hnot
  | succ k ih =>
    intro w hw hcard hzero
    have hne : (Finset.univ.filter fun i : Fin d ↦ ‖w i‖ < 1).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hjlt : ‖w j‖ < 1 := (Finset.mem_filter.mp hj).2
    let r : ℕ → ℝ := fun n ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)
    have hr_mem : ∀ n, 0 < r n ∧ r n < 1 := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      constructor
      · rw [sub_pos, div_lt_one hpos]; linarith
      · exact sub_lt_self 1 (by positivity)
    have hr_tend : Tendsto r atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        have hcomp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        push_cast; ring_nf
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
      simpa [r] using hsub
    let F : ℕ → ℂ → ℂ := fun n ζ ↦
      MvPolynomial.eval
        (Function.update (fun i ↦ if ‖w i‖ < 1 then w i else (r n : ℂ) * w i) j ζ) P.poly
    let g : ℂ → ℂ := fun ζ ↦ MvPolynomial.eval (Function.update w j ζ) P.poly
    have hF_diff : ∀ n, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) 1) := fun n ↦ by
      let p1 : Polynomial ℂ := MvPolynomial.aeval
        (Function.update (fun i ↦ Polynomial.C (if ‖w i‖ < 1 then w i else (r n : ℂ) * w i))
          j Polynomial.X) P.poly
      have heq : F n = fun ζ ↦ p1.eval ζ := by
        ext ζ
        have hhom : (Polynomial.evalRingHom ζ).comp
            (MvPolynomial.aeval
              (Function.update
                (fun i ↦ Polynomial.C (if ‖w i‖ < 1 then w i else (r n : ℂ) * w i))
                j Polynomial.X)).toRingHom =
            MvPolynomial.eval
              (Function.update (fun i ↦ if ‖w i‖ < 1 then w i else (r n : ℂ) * w i) j ζ) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
        exact (congrArg (fun φ ↦ φ P.poly) hhom).symm
      rw [heq]
      exact p1.differentiable.differentiableOn
    have hF_ne : ∀ n, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, F n ζ ≠ 0 := fun n ζ hζ ↦ by
      apply P.no_zero_polydisk
      intro i
      by_cases hij : i = j
      · subst hij; simpa [Metric.mem_ball] using hζ
      · simp only [Function.update_of_ne hij]
        by_cases hi : ‖w i‖ < 1
        · simp [hi]
        · simp only [hi, ↓reduceIte, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hr_mem n).1.le]
          calc r n * ‖w i‖ ≤ r n * 1 := mul_le_mul_of_nonneg_left (hw i) (hr_mem n).1.le
            _ < 1 := by linarith [(hr_mem n).2]
    have hconv : TendstoLocallyUniformlyOn F g atTop (Metric.ball (0 : ℂ) 1) := by
      have hcont_eval : Continuous (fun p : Fin d → ℂ ↦ MvPolynomial.eval p P.poly) :=
        MvPolynomial.continuous_eval P.poly
      let Φ : ℝ × ℂ → Fin d → ℂ := fun p ↦
        Function.update (fun i ↦ if ‖w i‖ < 1 then w i else (p.1 : ℂ) * w i) j p.2
      have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Φ, Function.update_self]; exact continuous_snd
        · simp only [Φ, Function.update_of_ne hij]
          by_cases hi : ‖w i‖ < 1
          · simp only [hi, ↓reduceIte]; exact continuous_const
          · simp only [hi, ↓reduceIte]
            exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
      have hcomp_cont : Continuous (fun p : ℝ × ℂ ↦ MvPolynomial.eval (Φ p) P.poly) :=
        hcont_eval.comp hΦ_cont
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
      intro K _ hK_comp
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let K' : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ K
      have hK'_comp : IsCompact K' := isCompact_Icc.prod hK_comp
      have hunif := hK'_comp.uniformContinuousOn_of_continuous hcomp_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ, hδ, hδ_prop⟩ := hunif ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) δ hδ
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ζ hζ ↦ ?_⟩
      have hdist : dist ((1 : ℝ), ζ) ((r n), ζ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
        exact hN n hn
      have hp1 : ((1 : ℝ), ζ) ∈ K' := ⟨⟨zero_le_one, le_rfl⟩, hζ⟩
      have hp2 : (r n, ζ) ∈ K' := ⟨⟨(hr_mem n).1.le, (hr_mem n).2.le⟩, hζ⟩
      have hres := hδ_prop _ hp1 _ hp2 hdist
      have h1eq : Φ (1, ζ) = Function.update w j ζ := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [Φ]
        · dsimp only [Φ]
          rw [Function.update_of_ne hij, Function.update_of_ne hij]
          by_cases hi : ‖w i‖ < 1
          · simp [hi]
          · simp [hi]
      have hgeq : MvPolynomial.eval (Φ (1, ζ)) P.poly = g ζ := by rw [h1eq]
      simpa [hgeq, F, Φ] using hres
    have hhurw := TauCeti.hurwitz Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall hF_diff) hconv (Eventually.of_forall hF_ne).frequently
    have hg_zero : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ = 0 := by
      rcases hhurw with hne_g | hzero_g
      · exfalso
        have hmem : w j ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hjlt
        exact hne_g (w j) hmem (by simpa [g] using hzero)
      · exact hzero_g
    have hg_cont : Continuous g :=
      (MvPolynomial.continuous_eval P.poly).comp (continuous_pi fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hij]; exact continuous_const)
    have hg_one : g 1 = 0 := by
      have hmem_cl : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero]; simp
      have htend : Tendsto g (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (g 1)) :=
        hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero_t : Tendsto g (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ζ hζ ↦ (hg_zero ζ hζ).symm)
      have : (𝓝[Metric.ball (0 : ℂ) 1] (1 : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
      exact tendsto_nhds_unique htend hzero_t
    let w' : Fin d → ℂ := Function.update w j 1
    have hw' : w' ∈ closedPolydiskSet d := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [w']
      · simp [w', hij, hw i]
    have hcard' : (Finset.univ.filter fun i : Fin d ↦ ‖w' i‖ < 1).card = k := by
      have hset : (Finset.univ.filter fun i : Fin d ↦ ‖w' i‖ < 1) =
          (Finset.univ.filter fun i : Fin d ↦ ‖w i‖ < 1).erase j := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [w']
        · simp [w', hij]
      rw [hset, Finset.card_erase_of_mem hj, hcard, Nat.add_sub_cancel]
    exact ih w' hw' hcard' hg_one

/-- For `P ∈ 𝒫_d`, `P(0) ≠ 0`. -/
theorem AdmissiblePoly.eval_zero_ne_zero {d : ℕ} (P : AdmissiblePoly d) :
    MvPolynomial.eval 0 P.poly ≠ 0 :=
  P.no_zero_polydisk 0 (zero_mem_polydiskSet d)

/-- The rational inner function (d-Blaschke product) `B_P(z) = P*(z) / P(z)`. -/
noncomputable def blaschkeFun {d : ℕ} (P : AdmissiblePoly d) (z : Fin d → ℂ) : ℂ :=
  MvPolynomial.eval z (recipPoly P.poly) / MvPolynomial.eval z P.poly

/-- The value at `0` of `P*/P`: `α(P) = P*(0) / P(0)`. -/
noncomputable def alpha {d : ℕ} (P : AdmissiblePoly d) : ℂ :=
  MvPolynomial.eval 0 (recipPoly P.poly) / MvPolynomial.eval 0 P.poly

/-- The unimodular normalization constant `β(P)`: `conj(α(P)) / |α(P)|` if `α(P) ≠ 0`, else `1`. -/
noncomputable def beta {d : ℕ} (P : AdmissiblePoly d) : ℂ :=
  if alpha P ≠ 0 then conj (alpha P) / (‖alpha P‖ : ℂ) else 1

theorem blaschkeFun_def {d : ℕ} (P : AdmissiblePoly d) (z : Fin d → ℂ) :
    blaschkeFun P z = MvPolynomial.eval z (recipPoly P.poly) / MvPolynomial.eval z P.poly := by
  rw [blaschkeFun]

theorem alpha_def {d : ℕ} (P : AdmissiblePoly d) :
    alpha P = MvPolynomial.eval 0 (recipPoly P.poly) / MvPolynomial.eval 0 P.poly := by
  rw [alpha]

theorem beta_def {d : ℕ} (P : AdmissiblePoly d) :
    beta P = if alpha P ≠ 0 then conj (alpha P) / (‖alpha P‖ : ℂ) else 1 := by
  rw [beta]

@[simp]
theorem blaschkeFun_zero {d : ℕ} (P : AdmissiblePoly d) : blaschkeFun P 0 = alpha P := by
  rw [blaschkeFun, alpha]

theorem beta_mul_alpha {d : ℕ} (P : AdmissiblePoly d) :
    beta P * alpha P = (‖alpha P‖ : ℂ) := by
  by_cases h : alpha P = 0
  · simp [beta, h]
  · rw [beta, ite_eq_left h, div_mul_eq_mul_div, Complex.conj_mul']
    have hn : (‖alpha P‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [sq, mul_div_cancel_right₀ _ hn]

@[simp]
theorem norm_beta {d : ℕ} (P : AdmissiblePoly d) : ‖beta P‖ = 1 := by
  by_cases h : alpha P = 0
  · simp [beta, h]
  · rw [beta, ite_eq_left h, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]

theorem norm_blaschkeFun_on_distinguishedBoundary {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz : z ∈ distinguishedBoundary d) :
    ‖blaschkeFun P z‖ = 1 := by
  rw [blaschkeFun, norm_div, norm_recipPoly_eval_on_distinguishedBoundary P.poly hz,
    div_self (norm_ne_zero_iff.mpr (P.no_zero_boundary z hz))]

private theorem poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem one_le_multiset_prod_of_one_le {s : Multiset ℝ} (hs : ∀ x ∈ s, (1 : ℝ) ≤ x) :
    (1 : ℝ) ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha : (1 : ℝ) ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : (1 : ℝ) ≤ t.prod := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    nlinarith

/-- For every `P ∈ 𝒫_d`, `‖α(P)‖ < 1` (Section 3, opening remark). -/
theorem norm_alpha_lt_one {d : ℕ} (P : AdmissiblePoly d) : ‖alpha P‖ < 1 := by
  have hP0 : MvPolynomial.eval 0 P.poly ≠ 0 := P.eval_zero_ne_zero
  rw [alpha, norm_div, recipPoly_eval_zero, Complex.norm_conj]
  by_cases htop : P.poly.coeff (polyMultiDeg P.poly) = 0
  · simp [htop]
  · let Q : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin d ↦ Polynomial.X) P.poly
    have hQ_eval : ∀ w : ℂ, Q.eval w = MvPolynomial.eval (fun _ ↦ w) P.poly := fun w ↦ by
      have hhom : (Polynomial.evalRingHom w).comp
          (MvPolynomial.aeval (fun _ : Fin d ↦ (Polynomial.X : Polynomial ℂ))).toRingHom =
          MvPolynomial.eval (fun _ ↦ w) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      exact congrArg (fun φ ↦ φ P.poly) hhom
    have hQ_coeff : ∀ k : ℕ, Q.coeff k =
        ∑ m ∈ P.poly.support with (∑ i : Fin d, m i) = k, P.poly.coeff m := fun k ↦ by
      have hQ_eq : Q = ∑ m ∈ P.poly.support,
          Polynomial.C (P.poly.coeff m) * Polynomial.X ^ (∑ i : Fin d, m i) := by
        conv_lhs => rw [show Q = MvPolynomial.aeval (fun _ : Fin d ↦ Polynomial.X) P.poly from rfl,
          P.poly.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
          mul_one, Finsupp.prod]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi
      rw [hQ_eq, poly_finset_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.filter_congr fun _ _ ↦ eq_comm) fun _ _ ↦ rfl
    let N : ℕ := ∑ i : Fin d, polyMultiDeg P.poly i
    have hN_pos : 0 < N := by
      have hne : ∃ i : Fin d, polyMultiDeg P.poly i ≠ 0 := by
        by_contra hall; push Not at hall
        exact P.nonconst (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hne
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hQ_coeff_N : Q.coeff N = P.poly.coeff (polyMultiDeg P.poly) := by
      rw [hQ_coeff N, Finset.sum_eq_single (polyMultiDeg P.poly)]
      · intro m hm hne
        exfalso
        rcases Finset.mem_filter.mp hm with ⟨hsupp, hsum⟩
        have hle := le_polyMultiDeg_of_mem_support hsupp
        have hlt : ∃ i : Fin d, m i < polyMultiDeg P.poly i := by
          by_contra hall; push Not at hall
          exact hne (Finsupp.ext fun i ↦ le_antisymm (hle i) (hall i))
        obtain ⟨i, hi⟩ := hlt
        have hstrict : ∑ j : Fin d, m j < ∑ j : Fin d, polyMultiDeg P.poly j :=
          Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩
        exact (ne_of_lt hstrict) hsum
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr htop, rfl⟩)
    have hQ_coeff_gt : ∀ k > N, Q.coeff k = 0 := fun k hk ↦ by
      rw [hQ_coeff k]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      exfalso
      rcases Finset.mem_filter.mp hm with ⟨hsupp, hsum⟩
      have hle : ∑ i : Fin d, m i ≤ N :=
        Finset.sum_le_sum fun i _ ↦ le_polyMultiDeg_of_mem_support hsupp i
      omega
    have hQ_natDeg : Q.natDegree = N := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hQ_coeff_gt k hk
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff_N]; exact htop)
    have hQ_lead : Q.leadingCoeff = P.poly.coeff (polyMultiDeg P.poly) := by
      rw [Polynomial.leadingCoeff, hQ_natDeg, hQ_coeff_N]
    have hQ_const : Q.eval 0 = MvPolynomial.eval 0 P.poly := by
      simpa using hQ_eval 0
    have hsplits : Q.Splits := IsAlgClosed.splits Q
    have hcard : Q.roots.card = N := by
      rw [← hsplits.natDegree_eq_card_roots, hQ_natDeg]
    have hprod_roots : Q.leadingCoeff * (Q.roots.map (fun r ↦ -r)).prod = Q.eval 0 := by
      have hfac := hsplits.eq_prod_roots
      have h0 := congrArg (Polynomial.eval 0) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
        zero_sub] at h0
      exact h0.symm
    have hnorm_prod : ‖Q.leadingCoeff‖ * (Q.roots.map (fun r ↦ ‖r‖)).prod = ‖Q.eval 0‖ := by
      have h := congrArg norm hprod_roots
      rw [norm_mul, Multiset.norm_prod, Multiset.map_map] at h
      simpa [Function.comp_def] using h
    have hroot_gt : ∀ r ∈ Q.roots, 1 < ‖r‖ := fun r hr ↦ by
      have h0 : Q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      rw [hQ_eval r] at h0
      by_contra hle; push Not at hle
      exact P.no_zero_closedPolydisk (fun _ ↦ hle) h0
    have hprod_gt : (1 : ℝ) < (Q.roots.map (fun r ↦ ‖r‖)).prod := by
      have hne_roots : Q.roots ≠ 0 := by
        intro h0; rw [h0, Multiset.card_zero] at hcard; omega
      obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hne_roots
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr₀
      rw [hs, Multiset.map_cons, Multiset.prod_cons]
      have hs_ge : (1 : ℝ) ≤ (s.map (fun r ↦ ‖r‖)).prod :=
        one_le_multiset_prod_of_one_le fun x hx ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
          exact (hroot_gt r (hs ▸ Multiset.mem_cons_of_mem hr)).le
      have hr₀_gt : 1 < ‖r₀‖ := hroot_gt r₀ hr₀
      nlinarith
    have hlead_pos : 0 < ‖Q.leadingCoeff‖ := by
      rw [hQ_lead]; exact norm_pos_iff.mpr htop
    rw [div_lt_one (norm_pos_iff.mpr hP0), ← hQ_lead, ← hQ_const, ← hnorm_prod]
    nlinarith

end Papers.arxiv_2603_07258

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elia Saini, "On the Euler-Poincaré
   characteristic of parallel toric arrangements", arXiv:2606.24299 (v5),
   https://arxiv.org/abs/2606.24299. Original paper copyright (c) 2026 Elia Saini, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import PaperLib.Geometry.IndexTheory.BoxPoincare
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.HomologySequenceBiprod
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DeRham.Punctured
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Exact

/-!
# De Rham Euler–Poincaré Characteristic and Mayer–Vietoris Additivity

This module formalizes under standard Lean axioms the general de Rham cohomology and
Euler–Poincaré characteristic machinery underlying Elia Saini, *"On the Euler-Poincaré
characteristic of parallel toric arrangements"*, `arXiv:2606.24299v5`:

1. Comparison of `TauCeti.deRhamEulerChar` with Mathlib's `HomologicalComplex.homologyEulerChar`,
   smooth homotopy invariance of de Rham Betti numbers and Euler characteristic, and vanishing on
   empty manifolds.
2. Bidirectional `FiniteDimensional` transfer and Mayer–Vietoris additivity of the de Rham Euler
   characteristic for open pairs `U, V : Opens M` (both for general `U ⊔ V` and for open covers
   `U ⊔ V = ⊤`).

## Main declarations

- `Papers.«arxiv-2606.24299».deRhamEulerChar_eq_homologyEulerChar`
- `Papers.«arxiv-2606.24299».deRhamBetti_eq_of_homotopy`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_eq_of_homotopy`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_of_isEmpty`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_eq_zero_of_isEmpty`
- `Papers.«arxiv-2606.24299».finiteDimensional_sup_of_mayerVietoris`,
  `Papers.«arxiv-2606.24299».finiteDimensional_inf_of_mayerVietoris`,
  `Papers.«arxiv-2606.24299».finiteDimensional_inf_of_sup_eq_top`
- `Papers.«arxiv-2606.24299».deRhamEulerChar_sup_add_inf`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_sup_add_inf'`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_top_add_inf_of_sup_eq_top`

## Source correspondence

- `Parallel_Toric_Arrangements.tex`:
  Section 1.2 (`\label{EPC}`) and topological arguments in Section 2 (`\label{Section2}`,
  `\label{main}`).
-/

public section
noncomputable section

open CategoryTheory Limits Set TopologicalSpace Metric Module
open scoped ContDiff Manifold

namespace Papers.arxiv_2606_24299

/-! ### 1. De Rham Euler–Poincaré Characteristic, Homotopy Invariance, and Empty Spaces -/

section DeRhamEulerBasics

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- On any `C²` manifold modelled on a finite-dimensional real normed space `E`,
`TauCeti.deRhamEulerChar` agrees with Mathlib's `HomologicalComplex.homologyEulerChar` of the
de Rham complex. -/
theorem deRhamEulerChar_eq_homologyEulerChar [FiniteDimensional ℝ E] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] :
    TauCeti.deRhamEulerChar I M = (TauCeti.deRhamComplex I M).homologyEulerChar := by
  rw [TauCeti.deRhamEulerChar_def,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      (TauCeti.deRhamComplex I M) (Finset.range (finrank ℝ E + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.deRhamBetti_def]
    simp [ComplexShape.eulerCharSignsUpNat_χ]
  · rw [GradedObject.finrankSupport_subset_iff]
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hk
    let _ : Subsingleton (TauCeti.deRhamCohomology I M k) :=
      TauCeti.subsingleton_deRhamCohomology_of_finrank_lt I M (by omega)
    exact finrank_zero_of_subsingleton

private theorem deRhamEulerChar_eq_sum_of_le [FiniteDimensional ℝ E] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {N : ℕ}
    (hN : finrank ℝ E ≤ N) :
    TauCeti.deRhamEulerChar I M =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (TauCeti.deRhamBetti I M k : ℤ) := by
  rw [TauCeti.deRhamEulerChar_def]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [TauCeti.deRhamBetti_eq_zero_of_lt I M (k := k) (by omega)]
  simp

private theorem subsingleton_deRhamCohomology_of_isEmpty (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] [IsEmpty M] (k : ℕ) :
    Subsingleton (TauCeti.deRhamCohomology I M k) :=
  ⟨fun x y ↦ by
    obtain ⟨α, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective (I := I) k x
    obtain ⟨β, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective (I := I) k y
    exact congrArg _ (Subtype.ext (Subtype.ext (funext fun p ↦ isEmptyElim p)))⟩

/-- Every de Rham cohomology group of an empty `C²` manifold is trivial, hence
finite-dimensional. -/
theorem finiteDimensional_deRhamCohomology_of_isEmpty (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] [IsEmpty M] (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k) := by
  let _ := subsingleton_deRhamCohomology_of_isEmpty I M k
  exact inferInstance

/-- The de Rham Euler characteristic of an empty `C²` manifold vanishes. -/
theorem deRhamEulerChar_eq_zero_of_isEmpty (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] [IsEmpty M] :
    TauCeti.deRhamEulerChar I M = 0 := by
  rw [TauCeti.deRhamEulerChar_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let _ := subsingleton_deRhamCohomology_of_isEmpty I M k
  simp [TauCeti.deRhamBetti_def, finrank_zero_of_subsingleton]

end DeRhamEulerBasics

section HomotopyInvariance

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- Smoothly homotopy-equivalent manifolds have equal de Rham Betti numbers in every degree. -/
theorem deRhamBetti_eq_of_homotopy {f : M → M'} {g : M' → M}
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : M' × Icc (0 : ℝ) 1 → M'} (hG : ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ) :
    TauCeti.deRhamBetti I M k = TauCeti.deRhamBetti I' M' k := by
  rw [TauCeti.deRhamBetti_def, TauCeti.deRhamBetti_def,
    (TauCeti.deRhamCohomology.equivOfHomotopy hf hg hF hF₀ hF₁ hG hG₀ hG₁ k).symm.finrank_eq]

/-- Smoothly homotopy-equivalent finite-dimensional manifolds have equal de Rham Euler
characteristics. -/
theorem deRhamEulerChar_eq_of_homotopy [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : M' → M}
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : M' × Icc (0 : ℝ) 1 → M'} (hG : ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) :
    TauCeti.deRhamEulerChar I M = TauCeti.deRhamEulerChar I' M' := by
  rw [deRhamEulerChar_eq_sum_of_le I M (le_max_left _ (finrank ℝ E')),
    deRhamEulerChar_eq_sum_of_le I' M' (le_max_right (finrank ℝ E) _)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [deRhamBetti_eq_of_homotopy hf hg hF hF₀ hF₁ hG hG₀ hG₁ k]

end HomotopyInvariance

/-! ### 2. Mayer–Vietoris Finiteness Transfer and Euler Characteristic Additivity -/

section ExactAlternatingSum

private theorem sum_range_neg_one_pow_finrank_cohomology_of_exact
    {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module ℝ (A n)] [∀ n, FiniteDimensional ℝ (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module ℝ (B n)] [∀ n, FiniteDimensional ℝ (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module ℝ (C n)] [∀ n, FiniteDimensional ℝ (C n)]
    {f : ∀ n, A n →ₗ[ℝ] B n} {g : ∀ n, B n →ₗ[ℝ] C n} {δ : ∀ n, C n →ₗ[ℝ] A (n + 1)}
    (hf0 : Function.Injective (f 0))
    (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g n) (δ n))
    (hδf : ∀ n, Function.Exact (δ n) (f (n + 1))) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * ((finrank ℝ (A i) : ℤ) - finrank ℝ (B i) + finrank ℝ (C i)) =
      (-1 : ℤ) ^ n * finrank ℝ (LinearMap.range (δ n)) := by
  have hA0 : finrank ℝ (A 0) = finrank ℝ (LinearMap.range (f 0)) :=
    (LinearMap.finrank_range_of_inj hf0).symm
  have hA (i : ℕ) : finrank ℝ (A (i + 1)) =
      finrank ℝ (LinearMap.range (δ i)) + finrank ℝ (LinearMap.range (f (i + 1))) := by
    rw [← (f (i + 1)).finrank_range_add_finrank_ker, (hδf i).linearMap_ker_eq, add_comm]
  have hB (i : ℕ) : finrank ℝ (B i) =
      finrank ℝ (LinearMap.range (f i)) + finrank ℝ (LinearMap.range (g i)) := by
    rw [← (g i).finrank_range_add_finrank_ker, (hfg i).linearMap_ker_eq, add_comm]
  have hC (i : ℕ) : finrank ℝ (C i) =
      finrank ℝ (LinearMap.range (g i)) + finrank ℝ (LinearMap.range (δ i)) := by
    rw [← (δ i).finrank_range_add_finrank_ker, (hgδ i).linearMap_ker_eq, add_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, hA0, hB, hC]
    push_cast
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hA, hB, hC]
    push_cast
    ring

end ExactAlternatingSum

section MayerVietorisEuler

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private def mvResPair (U V : Opens M) (k : ℕ) :
    TauCeti.deRhamCohomology I (U ⊔ V : Opens M) k →ₗ[ℝ]
      TauCeti.deRhamCohomology I U k × TauCeti.deRhamCohomology I V k :=
  (TauCeti.deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
      (contMDiff_inclusion _) k).prod
    (TauCeti.deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
      (contMDiff_inclusion _) k)

private def mvDiff (U V : Opens M) (k : ℕ) :
    TauCeti.deRhamCohomology I U k × TauCeti.deRhamCohomology I V k →ₗ[ℝ]
      TauCeti.deRhamCohomology I (U ⊓ V : Opens M) k :=
  (TauCeti.deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _) k).coprod
    (-TauCeti.deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _) k)

private theorem exact_mayerVietoris_linear (U V : Opens M) :
    Function.Injective (mvResPair (I := I) U V 0) ∧
      (∀ k, Function.Exact (mvResPair (I := I) U V k) (mvDiff (I := I) U V k)) ∧
      (∀ k, Function.Exact (mvDiff (I := I) U V k)
        (TauCeti.deRhamCohomology.mayerVietorisδ I U V k)) ∧
      (∀ k, Function.Exact (TauCeti.deRhamCohomology.mayerVietorisδ I U V k)
        (mvResPair (I := I) U V (k + 1))) :=
  ⟨(TauCeti.exact_mayerVietoris_cohomology (I := I) U V 0).2.2.2,
    fun k ↦ (TauCeti.exact_mayerVietoris_cohomology (I := I) U V k).2.1,
    fun k ↦ (TauCeti.exact_mayerVietoris_cohomology (I := I) U V k).2.2.1,
    fun k ↦ (TauCeti.exact_mayerVietoris_cohomology (I := I) U V k).1⟩

/-- **Mayer–Vietoris finiteness transfer to the union**: if `U`, `V`, and `U ⊓ V` have
finite-dimensional de Rham cohomology in every degree, then so does `U ⊔ V`. -/
theorem finiteDimensional_sup_of_mayerVietoris (U V : Opens M)
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k))
    (hUV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊓ V : Opens M) k)) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) k) := by
  obtain ⟨hf0, _, _, hδf⟩ := exact_mayerVietoris_linear (I := I) U V
  cases k with
  | zero =>
    let _ := hU 0; let _ := hV 0
    exact FiniteDimensional.of_injective (mvResPair (I := I) U V 0) hf0
  | succ k =>
    let _ := hUV k; let _ := hU (k + 1); let _ := hV (k + 1)
    exact TauCeti.finiteDimensional_of_exact (hδf k)

/-- **Mayer–Vietoris finiteness transfer to the intersection**: if `U ⊔ V`, `U`, and `V` have
finite-dimensional de Rham cohomology in every degree, then so does `U ⊓ V`. -/
theorem finiteDimensional_inf_of_mayerVietoris (U V : Opens M)
    (hsup : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) k))
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k)) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊓ V : Opens M) k) := by
  obtain ⟨_, _, hgδ, _⟩ := exact_mayerVietoris_linear (I := I) U V
  let _ := hU k; let _ := hV k; let _ := hsup (k + 1)
  exact TauCeti.finiteDimensional_of_exact (hgδ k)

/-- If `U ⊔ V = ⊤` and `M`, `U`, and `V` have finite-dimensional de Rham cohomology in every
degree, then `U ⊓ V` has finite-dimensional de Rham cohomology in every degree. -/
theorem finiteDimensional_inf_of_sup_eq_top {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k))
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k)) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊓ V : Opens M) k) := by
  refine finiteDimensional_inf_of_mayerVietoris (I := I) U V (fun j ↦ ?_) hU hV k
  let _ := hM j
  exact Module.Finite.equiv
    (TauCeti.deRhamCohomology.equivOfDiffeomorph (Diffeomorph.ofTop (I := I) (U ⊔ V) hUV) j)

private theorem deRhamEulerChar_sup_add_inf_aux (U V : Opens M)
    (hsup : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) k))
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k))
    (hUV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊓ V : Opens M) k)) :
    TauCeti.deRhamEulerChar I (U ⊔ V : Opens M) + TauCeti.deRhamEulerChar I (U ⊓ V : Opens M) =
      TauCeti.deRhamEulerChar I U + TauCeti.deRhamEulerChar I V := by
  let _ := hsup; let _ := hU; let _ := hV; let _ := hUV
  obtain ⟨hf0, hfg, hgδ, hδf⟩ := exact_mayerVietoris_linear (I := I) U V
  have hsum := sum_range_neg_one_pow_finrank_cohomology_of_exact hf0 hfg hgδ hδf (finrank ℝ E)
  have hsub_top :
      Subsingleton (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) (finrank ℝ E + 1)) :=
    TauCeti.subsingleton_deRhamCohomology_of_finrank_lt I (U ⊔ V : Opens M) (by omega)
  have hδ0 : finrank ℝ
      (LinearMap.range (TauCeti.deRhamCohomology.mayerVietorisδ I U V (finrank ℝ E))) = 0 := by
    let _ := hsub_top
    exact finrank_zero_of_subsingleton
  rw [hδ0, Nat.cast_zero, mul_zero] at hsum
  simp only [Module.finrank_prod, Nat.cast_add] at hsum
  have hexpand :
      ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i *
        ((finrank ℝ (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) i) : ℤ) -
          ((finrank ℝ (TauCeti.deRhamCohomology I U i) : ℤ) +
            finrank ℝ (TauCeti.deRhamCohomology I V i)) +
          finrank ℝ (TauCeti.deRhamCohomology I (U ⊓ V : Opens M) i)) =
      TauCeti.deRhamEulerChar I (U ⊔ V : Opens M) - TauCeti.deRhamEulerChar I U -
        TauCeti.deRhamEulerChar I V + TauCeti.deRhamEulerChar I (U ⊓ V : Opens M) := by
    simp only [TauCeti.deRhamEulerChar_def, TauCeti.deRhamBetti_def]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Mayer–Vietoris additivity of the de Rham Euler characteristic** (from finiteness on `U`,
`V`, and `U ⊓ V`). -/
theorem deRhamEulerChar_sup_add_inf (U V : Opens M)
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k))
    (hUV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊓ V : Opens M) k)) :
    TauCeti.deRhamEulerChar I (U ⊔ V : Opens M) + TauCeti.deRhamEulerChar I (U ⊓ V : Opens M) =
      TauCeti.deRhamEulerChar I U + TauCeti.deRhamEulerChar I V :=
  deRhamEulerChar_sup_add_inf_aux (I := I) U V
    (finiteDimensional_sup_of_mayerVietoris (I := I) U V hU hV hUV) hU hV hUV

/-- **Mayer–Vietoris additivity of the de Rham Euler characteristic** (from finiteness on
`U ⊔ V`, `U`, and `V`). -/
theorem deRhamEulerChar_sup_add_inf' (U V : Opens M)
    (hsup : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) k))
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k)) :
    TauCeti.deRhamEulerChar I (U ⊔ V : Opens M) + TauCeti.deRhamEulerChar I (U ⊓ V : Opens M) =
      TauCeti.deRhamEulerChar I U + TauCeti.deRhamEulerChar I V :=
  deRhamEulerChar_sup_add_inf_aux (I := I) U V hsup hU hV
    (finiteDimensional_inf_of_mayerVietoris (I := I) U V hsup hU hV)

/-- **Mayer–Vietoris Euler characteristic identity for an open cover `U ⊔ V = ⊤`**:
`χ(M) + χ(U ⊓ V) = χ(U) + χ(V)`. -/
theorem deRhamEulerChar_top_add_inf_of_sup_eq_top {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k))
    (hU : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I V k)) :
    TauCeti.deRhamEulerChar I M + TauCeti.deRhamEulerChar I (U ⊓ V : Opens M) =
      TauCeti.deRhamEulerChar I U + TauCeti.deRhamEulerChar I V := by
  have hsup :
      ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I (U ⊔ V : Opens M) k) := fun k ↦ by
    let _ := hM k
    exact Module.Finite.equiv
      (TauCeti.deRhamCohomology.equivOfDiffeomorph (Diffeomorph.ofTop (I := I) (U ⊔ V) hUV) k)
  have heq : TauCeti.deRhamEulerChar I (U ⊔ V : Opens M) = TauCeti.deRhamEulerChar I M :=
    TauCeti.deRhamEulerChar_eq_of_diffeomorph I (U ⊔ V : Opens M)
      (Diffeomorph.ofTop (I := I) (U ⊔ V) hUV)
  rw [← heq]
  exact deRhamEulerChar_sup_add_inf' (I := I) U V hsup hU hV

end MayerVietorisEuler

end Papers.arxiv_2606_24299

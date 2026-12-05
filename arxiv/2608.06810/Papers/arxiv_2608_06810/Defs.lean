module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xucheng Bu, Lihua Feng, Lu Lu, Rongrong Lu,
   "A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families", arXiv:2608.06810,
   https://arxiv.org/abs/2608.06810. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06810/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.SetFamily.TTransversal
public import PaperLib.Combinatorics.SetFamily.Wilson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Spectral Hilton--Milner--Frankl Theorem (`arXiv:2608.06810`)

Defines the normalized `ℓ_m`-spectral objective `lpRadius`, the extremal Hilton--Milner and Frankl
`t`-intersecting families (`hiltonMilnerT`, `franklT`), full `t`-stars (`tStar`), cover kernels
(`kernelOf`), lifts (`liftOf`), pure product layers (`pureProductLayer`), finite kernel templates
(`rStar`, `completePlusOne`), comparison constants, and the asymptotic phase function `phiFun`,
built directly on `TauCeti.UniformHypergraph`, `Hypergraph.spectralRadius`, `Finset.akFirstFamily`,
`Finset.trivialIntersectingStar`, and `Finset.IsNontriviallyTIntersecting`.

## Main declarations

- `lpRadius`, `lpRadius_eq_nikiforovSpectralRadius`, `lpRadius_eq_mul_spectralRadius`,
  `isGreatest_lpRadius`, `exists_isMaxOn_lpRadius`, `lpRadius_mapEquiv`, `iso_lpRadius_eq`,
  `iso_spectralRadius_eq`.
- `tStar`, `franklFamily`, `franklT`, `hiltonMilnerFamilyT`, `hiltonMilnerT`,
  `franklT_isNontriviallyTIntersecting`, `hiltonMilnerT_isNontriviallyTIntersecting`.
- `kernelOf`, `liftOf`, `pureProductLayer`, `rStar`, `completePlusOne`.
- `thetaVal`, `betaCoeff`, `luBound`, `constP`, `constH0`, `constA0`, `lossS`, `lossT`, `constZ`,
  `constB0`, `constBR`, `constBS`, `pureMH`, `pureMA`, `phiFun`.

## Source correspondence

`SpectraHMFtheoremFinal.tex` (`arXiv:2608.06810`):
- , , :
  `hiltonMilnerFamilyT`, `hiltonMilnerT`, `franklFamily`, `franklT`, `tStar`.
- , , :
  `objVal`, `lpRadius`, `lpRadius_eq_nikiforovSpectralRadius`, `lpRadius_eq_mul_spectralRadius`.
-  & :
  `kernelOf`, `liftOf`, `pureProductLayer`, `rStar`, `completePlusOne`, `betaCoeff`, `luBound`,
  `constP`, `constH0`, `constA0`, `lossS`, `lossT`, `constZ`, `constB0`, `constBR`, `constBS`.
- , : `phiFun`, `pureMH`, `pureMA`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06810

open Finset TauCeti

/-! ### 1. Variational `ℓ_m`-spectral objective and hypergraph isomorphism invariance -/

section SpectralObjective

/-- Unnormalized multilinear objective `∑ e ∈ H.edges, ∏ v ∈ e, x v` of a uniform hypergraph. -/
noncomputable def objVal {k : ℕ} {V : Type*} (H : UniformHypergraph k V) (x : V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, ∏ v ∈ e, x v

theorem objVal_def {k : ℕ} {V : Type*} (H : UniformHypergraph k V) (x : V → ℝ) :
    objVal H x = ∑ e ∈ H.edges, ∏ v ∈ e, x v := rfl

@[simp] theorem objVal_empty {k : ℕ} {V : Type*} (x : V → ℝ) :
    objVal (UniformHypergraph.empty k V) x = 0 := by
  simp [objVal_def]

theorem objVal_nonneg {k : ℕ} {V : Type*} (H : UniformHypergraph k V) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.nonnegOrthant V) : 0 ≤ objVal H x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v

theorem objVal_mono {k : ℕ} {V : Type*} {G H : UniformHypergraph k V} (hsub : G.edges ⊆ H.edges)
    {x : V → ℝ} (hx : x ∈ Hypermatrix.nonnegOrthant V) : objVal G x ≤ objVal H x :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v

theorem objVal_union_le {k : ℕ} {V : Type*} [DecidableEq V] (G H : UniformHypergraph k V)
    {x : V → ℝ} (hx : x ∈ Hypermatrix.nonnegOrthant V) :
    ∑ e ∈ (G.edges ∪ H.edges), ∏ v ∈ e, x v ≤ objVal G x + objVal H x := by
  rw [objVal_def, objVal_def, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v)

@[fun_prop] theorem continuous_objVal {k : ℕ} {V : Type*} (H : UniformHypergraph k V) :
    Continuous (objVal H) := by
  unfold objVal; fun_prop

theorem objVal_mapEquiv {k : ℕ} {U V : Type*} (φ : U ≃ V) (H : UniformHypergraph k U)
    (x : V → ℝ) : objVal (H.mapEquiv φ) x = objVal H (x ∘ φ) := by
  rw [objVal_def, objVal_def, UniformHypergraph.edges_mapEquiv, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.prod_map]
  rfl

/-- Normalized `ℓ_m`-spectral radius `λ_m^{(k)}(H) = k! * sup { objVal H x | x ∈ S_m^+ }`. -/
noncomputable def lpRadius {k : ℕ} {V : Type*} [Fintype V] (m : ℕ)
    (H : UniformHypergraph k V) : ℝ :=
  (k.factorial : ℝ) * sSup (objVal H '' Hypermatrix.unitSphereNonneg m V)

theorem lpRadius_def {k : ℕ} {V : Type*} [Fintype V] (m : ℕ) (H : UniformHypergraph k V) :
    lpRadius m H = (k.factorial : ℝ) * sSup (objVal H '' Hypermatrix.unitSphereNonneg m V) := rfl

theorem bddAbove_objVal_image {k m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m)
    (H : UniformHypergraph k V) :
    BddAbove (objVal H '' Hypermatrix.unitSphereNonneg m V) :=
  ((Hypermatrix.isCompact_unitSphereNonneg hm V).image (continuous_objVal H)).bddAbove

theorem exists_isMaxOn_lpRadius {k m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 1 ≤ m)
    (H : UniformHypergraph k V) :
    ∃ x ∈ Hypermatrix.unitSphereNonneg m V,
      IsMaxOn (objVal H) (Hypermatrix.unitSphereNonneg m V) x :=
  (Hypermatrix.isCompact_unitSphereNonneg hm V).exists_isMaxOn
    (Hypermatrix.nonempty_unitSphereNonneg hm V) (continuous_objVal H).continuousOn

theorem isGreatest_lpRadius {k m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 1 ≤ m)
    (H : UniformHypergraph k V) :
    IsGreatest (objVal H '' Hypermatrix.unitSphereNonneg m V)
      (lpRadius m H / (k.factorial : ℝ)) := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_lpRadius hm H
  have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsup : sSup (objVal H '' Hypermatrix.unitSphereNonneg m V) = objVal H x :=
    IsGreatest.csSup_eq ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  rw [lpRadius_def, mul_div_cancel_left₀ _ hfact, hsup]
  exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩

theorem lpRadius_nonneg {k m : ℕ} {V : Type*} [Fintype V] (H : UniformHypergraph k V) :
    0 ≤ lpRadius m H := by
  rw [lpRadius_def]
  refine mul_nonneg (Nat.cast_nonneg _) (Real.sSup_nonneg ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact objVal_nonneg H hx.1

@[simp] theorem lpRadius_empty {k m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m) :
    lpRadius m (UniformHypergraph.empty k V) = 0 := by
  rcases isEmpty_or_nonempty V with _ | _
  · have hemp : (Hypermatrix.unitSphereNonneg m V) = ∅ := by
      ext x; simp only [Hypermatrix.mem_unitSphereNonneg, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ hsum; simp at hsum
    simp [lpRadius_def, hemp]
  · have hsup : sSup (objVal (UniformHypergraph.empty k V) '' Hypermatrix.unitSphereNonneg m V) =
        0 := by
      apply le_antisymm
      · refine Real.sSup_le ?_ le_rfl
        rintro _ ⟨y, _, rfl⟩; simp
      · obtain ⟨x₀, hx₀⟩ := Hypermatrix.nonempty_unitSphereNonneg hm V
        exact (by simp : (0 : ℝ) ≤ objVal (UniformHypergraph.empty k V) x₀).trans
          (le_csSup (bddAbove_objVal_image hm _) ⟨x₀, hx₀, rfl⟩)
    rw [lpRadius_def, hsup, mul_zero]

theorem objVal_mul_factorial_le_lpRadius {k m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m)
    (H : UniformHypergraph k V) {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg m V) :
    (k.factorial : ℝ) * objVal H x ≤ lpRadius m H := by
  rw [lpRadius_def]
  exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_objVal_image hm H) ⟨x, hx, rfl⟩)
    (Nat.cast_nonneg _)

theorem lpRadius_le_of_forall {k m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 1 ≤ m)
    (H : UniformHypergraph k V) {B : ℝ}
    (hB : ∀ x ∈ Hypermatrix.unitSphereNonneg m V, (k.factorial : ℝ) * objVal H x ≤ B) :
    lpRadius m H ≤ B := by
  obtain ⟨⟨y, hy, hy_eq⟩, _⟩ := isGreatest_lpRadius hm H
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hle : (k.factorial : ℝ) * objVal H y ≤ B := hB y hy
  have heq : (k.factorial : ℝ) * objVal H y = lpRadius m H := by
    rw [hy_eq, mul_div_cancel₀ _ hfact_pos.ne']
  exact heq ▸ hle

theorem exists_isMaxOn_lpRadius_eq {k m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 1 ≤ m)
    (H : UniformHypergraph k V) :
    ∃ x ∈ Hypermatrix.unitSphereNonneg m V,
      IsMaxOn (objVal H) (Hypermatrix.unitSphereNonneg m V) x ∧
      (k.factorial : ℝ) * objVal H x = lpRadius m H := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_lpRadius hm H
  refine ⟨x, hx, hmax, le_antisymm (objVal_mul_factorial_le_lpRadius hm H hx) ?_⟩
  exact lpRadius_le_of_forall hm H fun y hy ↦
    mul_le_mul_of_nonneg_left (hmax hy) (Nat.cast_nonneg _)

/-- Exact bridge between `objVal` and `Hypergraph.eval_adjTensor` (`1 ≤ k`). -/
theorem eval_adjTensor_eq_mul_objVal {k : ℕ} {V : Type*} [Fintype V] (hk : 1 ≤ k)
    (H : UniformHypergraph k V) (x : V → ℝ) :
    Hypermatrix.eval (H.toHypergraph.adjTensor k) x = (k : ℝ) * objVal H x := by
  classical
  rw [Hypergraph.eval_adjTensor hk H.isUniform_toHypergraph x, objVal_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [Hypergraph.mem_edgeFinset, UniformHypergraph.coe_mem_toHypergraph_edgeSet]

/-- Exact equality `lpRadius k H = H.toHypergraph.nikiforovSpectralRadius k` (`2 ≤ k`). -/
theorem lpRadius_eq_nikiforovSpectralRadius {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    (H : UniformHypergraph k V) :
    lpRadius k H = H.toHypergraph.nikiforovSpectralRadius k := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hemp : (Hypermatrix.unitSphereNonneg k V) = ∅ := by
      ext x; simp only [Hypermatrix.mem_unitSphereNonneg, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ hsum; simp at hsum
    have hspec : H.toHypergraph.spectralRadius k = 0 := by
      rw [Hypergraph.spectralRadius_def, Hypermatrix.spectralRadius_def]
      have hset : { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ)
          (Hypermatrix.toComplex (H.toHypergraph.adjTensor k)) μ ∧ t = ‖μ‖ } = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨μ, ⟨z, hz, _⟩, rfl⟩
        exact hz (funext fun v ↦ (IsEmpty.false v).elim)
      rw [hset, Real.sSup_empty]
    rw [lpRadius_def, hemp, Set.image_empty, Real.sSup_empty, mul_zero,
      Hypergraph.nikiforovSpectralRadius_def, hspec, mul_zero]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have hfact : ((k' + 1).factorial : ℝ) = ((k'.factorial : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hspec := Hypermatrix.spectralRadius_eq_sSup_eval_unitSphereNonneg hk
      (H.toHypergraph.isSymmetric_adjTensor (k' + 1))
      (H.toHypergraph.isNonneg_adjTensor (k' + 1))
    obtain ⟨x, hx, hmax, hlp⟩ := exists_isMaxOn_lpRadius_eq (by omega : 1 ≤ k' + 1) H
    have hgreatest : IsGreatest (Hypermatrix.eval (H.toHypergraph.adjTensor (k' + 1)) ''
        Hypermatrix.unitSphereNonneg (k' + 1) V) (((k' + 1 : ℕ) : ℝ) * objVal H x) := by
      refine ⟨⟨x, hx, eval_adjTensor_eq_mul_objVal (by omega) H x⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [eval_adjTensor_eq_mul_objVal (by omega) H y]
      exact mul_le_mul_of_nonneg_left (hmax hy) (Nat.cast_nonneg _)
    rw [Hypergraph.nikiforovSpectralRadius_def, Hypergraph.spectralRadius_def, hspec,
      hgreatest.csSup_eq, Nat.add_sub_cancel, ← hlp, hfact]
    ring

/-- Relation `lpRadius k H = (k - 1)! * ρ(H)` written via `spectralRadius` (`2 ≤ k`). -/
theorem lpRadius_eq_mul_spectralRadius {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    (H : UniformHypergraph k V) :
    lpRadius k H = ((k - 1).factorial : ℝ) * H.toHypergraph.spectralRadius k := by
  rw [lpRadius_eq_nikiforovSpectralRadius hk H, Hypergraph.nikiforovSpectralRadius_def]

theorem spectralRadius_le_iff_lpRadius_le {k : ℕ} {V U : Type*} [Fintype V] [Fintype U]
    (hk : 2 ≤ k) (G : UniformHypergraph k V) (H : UniformHypergraph k U) :
    G.toHypergraph.spectralRadius k ≤ H.toHypergraph.spectralRadius k ↔
      lpRadius k G ≤ lpRadius k H := by
  rw [lpRadius_eq_mul_spectralRadius hk, lpRadius_eq_mul_spectralRadius hk]
  have hpos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (mul_le_mul_iff_right₀ hpos).symm

theorem spectralRadius_lt_iff_lpRadius_lt {k : ℕ} {V U : Type*} [Fintype V] [Fintype U]
    (hk : 2 ≤ k) (G : UniformHypergraph k V) (H : UniformHypergraph k U) :
    G.toHypergraph.spectralRadius k < H.toHypergraph.spectralRadius k ↔
      lpRadius k G < lpRadius k H := by
  rw [lpRadius_eq_mul_spectralRadius hk, lpRadius_eq_mul_spectralRadius hk]
  have hpos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (mul_lt_mul_iff_right₀ hpos).symm

theorem lpRadius_mapEquiv {k m : ℕ} {U V : Type*} [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph k U) : lpRadius m (H.mapEquiv φ) = lpRadius m H := by
  rw [lpRadius_def, lpRadius_def]
  congr 1
  have himg : objVal (H.mapEquiv φ) '' Hypermatrix.unitSphereNonneg m V =
      objVal H '' Hypermatrix.unitSphereNonneg m U := by
    ext t; simp only [Set.mem_image, Hypermatrix.mem_unitSphereNonneg]
    constructor
    · rintro ⟨x, ⟨hx_nn, hx_sum⟩, rfl⟩
      refine ⟨x ∘ φ, ⟨fun u ↦ hx_nn (φ u), ?_⟩, (objVal_mapEquiv φ H x).symm⟩
      simpa [Function.comp_apply] using (Equiv.sum_comp φ fun v ↦ x v ^ m).trans hx_sum
    · rintro ⟨y, ⟨hy_nn, hy_sum⟩, rfl⟩
      refine ⟨y ∘ φ.symm, ⟨fun v ↦ hy_nn (φ.symm v), ?_⟩, ?_⟩
      · simpa [Function.comp_apply] using (Equiv.sum_comp φ.symm fun u ↦ y u ^ m).trans hy_sum
      · rw [objVal_mapEquiv]; congr 1; ext u; simp
  rw [himg]

theorem iso_lpRadius_eq {k m : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {G : UniformHypergraph k U} {H : UniformHypergraph k V} (hiso : G.IsIso H) :
    lpRadius m G = lpRadius m H := by
  obtain ⟨φ⟩ := UniformHypergraph.isIso_iff.mp hiso
  rw [← φ.mapEquiv_eq, lpRadius_mapEquiv]

theorem iso_spectralRadius_eq {k : ℕ} {U V : Type*} [Fintype U] [Fintype V] (hk : 2 ≤ k)
    {G : UniformHypergraph k U} {H : UniformHypergraph k V} (hiso : G.IsIso H) :
    G.toHypergraph.spectralRadius k = H.toHypergraph.spectralRadius k :=
  le_antisymm
    ((spectralRadius_le_iff_lpRadius_le hk G H).mpr (iso_lpRadius_eq hiso).le)
    ((spectralRadius_le_iff_lpRadius_le hk H G).mpr (iso_lpRadius_eq hiso).ge)

end SpectralObjective

/-! ### 2. Full stars, Frankl family, Hilton--Milner family, and kernels -/

section HypergraphFamilies

/-- The full `k`-uniform `t`-star `S^k_{n,t}(T)` on `V` with center `T`, backed by
`Finset.trivialIntersectingStar T k`. -/
def tStar {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (k : ℕ) :
    UniformHypergraph k V where
  edges := Finset.trivialIntersectingStar T k
  edge_card _ he := (Finset.mem_trivialIntersectingStar.mp he).1

theorem tStar_def {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (k : ℕ) :
    (tStar T k).edges = Finset.trivialIntersectingStar T k := rfl

@[simp] theorem mem_edges_tStar {V : Type*} [Fintype V] [DecidableEq V] {T e : Finset V}
    {k : ℕ} : e ∈ (tStar T k).edges ↔ #e = k ∧ T ⊆ e := by
  simp [tStar_def]

theorem tStar_isTIntersecting {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (k : ℕ) :
    (tStar T k).IsTIntersecting #T :=
  Finset.isTIntersecting_trivialIntersectingStar T k

theorem tStar_isTriviallyTIntersecting {V : Type*} [Fintype V] [DecidableEq V] {T : Finset V}
    {t : ℕ} (hT : #T = t) (k : ℕ) :
    ((tStar T k).edges : Set (Finset V)).IsTriviallyTIntersecting t :=
  Finset.isTriviallyTIntersecting_trivialIntersectingStar hT k

/-- The Frankl `k`-uniform family `A(Z, t, k)` with `#(A ∩ Z) ≥ t + 1`, backed by
`Finset.akFirstFamily Z t k`. -/
def franklFamily {V : Type*} [Fintype V] [DecidableEq V] (Z : Finset V) (t k : ℕ) :
    UniformHypergraph k V where
  edges := Finset.akFirstFamily Z t k
  edge_card _ he := (Finset.mem_akFirstFamily.mp he).1

theorem franklFamily_def {V : Type*} [Fintype V] [DecidableEq V] (Z : Finset V) (t k : ℕ) :
    (franklFamily Z t k).edges = Finset.akFirstFamily Z t k := rfl

@[simp] theorem mem_edges_franklFamily {V : Type*} [Fintype V] [DecidableEq V]
    {Z A : Finset V} {t k : ℕ} :
    A ∈ (franklFamily Z t k).edges ↔ #A = k ∧ t + 1 ≤ #(A ∩ Z) := by
  simp [franklFamily_def]

theorem franklFamily_isTIntersecting {V : Type*} [Fintype V] [DecidableEq V] {Z : Finset V}
    {t : ℕ} (hZ : #Z ≤ t + 2) (k : ℕ) : (franklFamily Z t k).IsTIntersecting t :=
  Finset.isTIntersecting_akFirstFamily hZ k

/-- Canonical initial segment `[m] = {0, ..., m - 1}` inside `Fin n`. -/
def initFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < m

@[simp] theorem mem_initFinset {n m : ℕ} {i : Fin n} :
    i ∈ initFinset n m ↔ i.val < m := by
  simp [initFinset]

theorem card_initFinset {n m : ℕ} (hm : m ≤ n) : #(initFinset n m) = m := by
  rw [initFinset]
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
      (Finset.range m).attach.map ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hm⟩,
        fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨j, hj, hij⟩ ↦ hij ▸ hj⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Canonical Frankl extremal family `A_{n,k,t}` on `Fin n` with core `{0, ..., t + 1}`. -/
def franklT (n k t : ℕ) : UniformHypergraph k (Fin n) :=
  franklFamily (initFinset n (t + 2)) t k

theorem franklT_def (n k t : ℕ) :
    franklT n k t = franklFamily (initFinset n (t + 2)) t k := rfl

@[simp] theorem mem_edges_franklT {n k t : ℕ} {A : Finset (Fin n)} :
    A ∈ (franklT n k t).edges ↔ #A = k ∧ t + 1 ≤ #(A ∩ initFinset n (t + 2)) :=
  mem_edges_franklFamily

theorem franklT_isTIntersecting (n k t : ℕ) : (franklT n k t).IsTIntersecting t := by
  refine franklFamily_isTIntersecting ?_ k
  by_cases h : t + 2 ≤ n
  · exact (card_initFinset h).le
  · refine (Finset.card_le_univ _).trans ?_
    simp only [Fintype.card_fin]; omega

theorem franklT_isNontriviallyTIntersecting {n k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkn : k < n) :
    (franklT n k t).edges.IsNontriviallyTIntersecting t :=
  Finset.isNontriviallyTIntersecting_akFirstFamily ht htk (by simpa using hkn)
    (card_initFinset (by omega))

/-- Generalized Hilton--Milner family `H(X, Y, k)` consisting of `k`-sets containing `X` and
meeting `Y`, together with the exceptional `k`-sets `(X ∪ Y).erase j` (`j ∈ X`). -/
def hiltonMilnerFamilyT {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (k : ℕ) : UniformHypergraph k V where
  edges :=
    (((Finset.univ : Finset V).powersetCard k).filter fun H ↦ X ⊆ H ∧ (H ∩ Y).Nonempty) ∪
      ((X.image fun j ↦ (X ∪ Y).erase j).filter fun H ↦ #H = k)
  edge_card e he := by
    rcases Finset.mem_union.mp he with he₁ | he₂
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he₁).1).2
    · exact (Finset.mem_filter.mp he₂).2

theorem hiltonMilnerFamilyT_def {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (k : ℕ) :
    (hiltonMilnerFamilyT X Y k).edges =
      (((Finset.univ : Finset V).powersetCard k).filter fun H ↦ X ⊆ H ∧ (H ∩ Y).Nonempty) ∪
        ((X.image fun j ↦ (X ∪ Y).erase j).filter fun H ↦ #H = k) := rfl

theorem mem_edges_hiltonMilnerFamilyT {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} {t k : ℕ} (hX : #X = t) (hY : #Y = k - t + 1) (hXY : Disjoint X Y)
    (htk : t ≤ k) {H : Finset V} :
    H ∈ (hiltonMilnerFamilyT X Y k).edges ↔
      (#H = k ∧ X ⊆ H ∧ (H ∩ Y).Nonempty) ∨ ∃ j ∈ X, H = (X ∪ Y).erase j := by
  rw [hiltonMilnerFamilyT_def, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨⟨_, hHk⟩, hXH, hHY⟩ | ⟨⟨j, hj, hjH⟩, _⟩)
    · exact Or.inl ⟨hHk, hXH, hHY⟩
    · exact Or.inr ⟨j, hj, hjH.symm⟩
  · rintro (⟨hHk, hXH, hHY⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨⟨Finset.subset_univ _, hHk⟩, hXH, hHY⟩
    · refine Or.inr ⟨⟨j, hj, rfl⟩, ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_union_left Y hj), Finset.card_union_of_disjoint hXY,
        hX, hY]
      omega

theorem hiltonMilnerFamilyT_isTIntersecting {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} {t k : ℕ} (hX : #X = t) (hY : #Y = k - t + 1) (hXY : Disjoint X Y)
    (htk : t < k) : (hiltonMilnerFamilyT X Y k).IsTIntersecting t := by
  rw [UniformHypergraph.isTIntersecting_iff]
  intro A hA B hB
  rcases (mem_edges_hiltonMilnerFamilyT hX hY hXY (by omega)).mp hA with
      ⟨_, hXA, hAY⟩ | ⟨j₁, hj₁, rfl⟩ <;>
    rcases (mem_edges_hiltonMilnerFamilyT hX hY hXY (by omega)).mp hB with
      ⟨_, hXB, hBY⟩ | ⟨j₂, hj₂, rfl⟩
  · exact hX ▸ Finset.card_le_card (Finset.subset_inter hXA hXB)
  · have hsub : (X.erase j₂ ∪ (A ∩ Y)) ⊆ A ∩ ((X ∪ Y).erase j₂) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxX | hxY
      · have hxne : x ≠ j₂ := (Finset.mem_erase.mp hxX).1
        have hxX' : x ∈ X := (Finset.mem_erase.mp hxX).2
        exact Finset.mem_inter.mpr ⟨hXA hxX', Finset.mem_erase.mpr
          ⟨hxne, Finset.mem_union_left Y hxX'⟩⟩
      · have hxA : x ∈ A := (Finset.mem_inter.mp hxY).1
        have hxY' : x ∈ Y := (Finset.mem_inter.mp hxY).2
        have hxne : x ≠ j₂ := fun h ↦ Finset.disjoint_left.mp hXY hj₂ (h ▸ hxY')
        exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_erase.mpr
          ⟨hxne, Finset.mem_union_right X hxY'⟩⟩
    have hdisj : Disjoint (X.erase j₂) (A ∩ Y) :=
      hXY.mono (Finset.erase_subset _ _) Finset.inter_subset_right
    have hcard : #((X.erase j₂) ∪ (A ∩ Y)) = #(X.erase j₂) + #(A ∩ Y) :=
      Finset.card_union_of_disjoint hdisj
    have hcard_e : #(X.erase j₂) = t - 1 := by rw [Finset.card_erase_of_mem hj₂, hX]
    have hcard_ay : 1 ≤ #(A ∩ Y) := Finset.card_pos.mpr hAY
    have hle : t ≤ #((X.erase j₂) ∪ (A ∩ Y)) := by
      have ht1 : 1 ≤ t := hX ▸ Finset.card_pos.mpr ⟨j₂, hj₂⟩
      omega
    exact hle.trans (Finset.card_le_card hsub)
  · have hsub : (X.erase j₁ ∪ (B ∩ Y)) ⊆ ((X ∪ Y).erase j₁) ∩ B := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxX | hxY
      · have hxne : x ≠ j₁ := (Finset.mem_erase.mp hxX).1
        have hxX' : x ∈ X := (Finset.mem_erase.mp hxX).2
        exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
          ⟨hxne, Finset.mem_union_left Y hxX'⟩, hXB hxX'⟩
      · have hxB : x ∈ B := (Finset.mem_inter.mp hxY).1
        have hxY' : x ∈ Y := (Finset.mem_inter.mp hxY).2
        have hxne : x ≠ j₁ := fun h ↦ Finset.disjoint_left.mp hXY hj₁ (h ▸ hxY')
        exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
          ⟨hxne, Finset.mem_union_right X hxY'⟩, hxB⟩
    have hdisj : Disjoint (X.erase j₁) (B ∩ Y) :=
      hXY.mono (Finset.erase_subset _ _) Finset.inter_subset_right
    have hcard : #((X.erase j₁) ∪ (B ∩ Y)) = #(X.erase j₁) + #(B ∩ Y) :=
      Finset.card_union_of_disjoint hdisj
    have hcard_e : #(X.erase j₁) = t - 1 := by rw [Finset.card_erase_of_mem hj₁, hX]
    have hcard_by : 1 ≤ #(B ∩ Y) := Finset.card_pos.mpr hBY
    have hle : t ≤ #((X.erase j₁) ∪ (B ∩ Y)) := by
      have ht1 : 1 ≤ t := hX ▸ Finset.card_pos.mpr ⟨j₁, hj₁⟩
      omega
    exact hle.trans (Finset.card_le_card hsub)
  · by_cases heq : j₁ = j₂
    · subst heq; rw [Finset.inter_self, Finset.card_erase_of_mem (Finset.mem_union_left Y hj₁),
        Finset.card_union_of_disjoint hXY, hX, hY]; omega
    · have hsub : (X.erase j₁).erase j₂ ∪ Y ⊆ ((X ∪ Y).erase j₁) ∩ ((X ∪ Y).erase j₂) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxX | hxY
        · have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hxX).2).1
          have h2 := (Finset.mem_erase.mp hxX).1
          have hxX' := (Finset.mem_erase.mp (Finset.mem_erase.mp hxX).2).2
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_union_left Y hxX'⟩,
            Finset.mem_erase.mpr ⟨h2, Finset.mem_union_left Y hxX'⟩⟩
        · have h1 : x ≠ j₁ := fun h ↦ Finset.disjoint_left.mp hXY hj₁ (h ▸ hxY)
          have h2 : x ≠ j₂ := fun h ↦ Finset.disjoint_left.mp hXY hj₂ (h ▸ hxY)
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_union_right X hxY⟩,
            Finset.mem_erase.mpr ⟨h2, Finset.mem_union_right X hxY⟩⟩
      have hdisj : Disjoint ((X.erase j₁).erase j₂) Y :=
        hXY.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) Subset.rfl
      have hcard := Finset.card_union_of_disjoint hdisj
      have hj₂' : j₂ ∈ X.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm heq, hj₂⟩
      have ht2 : 2 ≤ t := hX ▸ Finset.one_lt_card.mpr ⟨j₁, hj₁, j₂, hj₂, heq⟩
      have hce : #((X.erase j₁).erase j₂) = t - 2 := by
        rw [Finset.card_erase_of_mem hj₂', Finset.card_erase_of_mem hj₁, hX]; omega
      have hle : t ≤ #(((X.erase j₁).erase j₂) ∪ Y) := by
        rw [hcard, hce, hY]; omega
      exact hle.trans (Finset.card_le_card hsub)

/-- Standard interval segment `[t, k]` inside `Fin n` (corresponding to `[t + 1, k + 1]`). -/
def hiltonMilnerCoreY (n k t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val ≤ k

theorem mem_hiltonMilnerCoreY {n k t : ℕ} {i : Fin n} :
    i ∈ hiltonMilnerCoreY n k t ↔ t ≤ i.val ∧ i.val ≤ k := by
  simp [hiltonMilnerCoreY]

theorem disjoint_initFinset_hiltonMilnerCoreY (n k t : ℕ) :
    Disjoint (initFinset n t) (hiltonMilnerCoreY n k t) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_initFinset] at hi1; rw [mem_hiltonMilnerCoreY] at hi2; omega

theorem card_hiltonMilnerCoreY {n k t : ℕ} (htk : t ≤ k) (hkn : k + 1 ≤ n) :
    #(hiltonMilnerCoreY n k t) = k - t + 1 := by
  have heq : hiltonMilnerCoreY n k t =
      (Finset.Icc t k).attach.map ⟨fun j ↦ ⟨j.1, by
        have := (Finset.mem_Icc.mp j.2).2; omega⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [mem_hiltonMilnerCoreY, Finset.mem_map, Finset.mem_attach, Subtype.exists,
      Finset.mem_Icc, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i.val, ⟨h1, h2⟩, Fin.ext rfl⟩,
      fun ⟨j, ⟨h1, h2⟩, hij⟩ ↦ by cases hij; exact ⟨h1, h2⟩⟩
  rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  omega

/-- Canonical Hilton--Milner extremal family `H_{n,k,t}` on `Fin n`. -/
def hiltonMilnerT (n k t : ℕ) : UniformHypergraph k (Fin n) :=
  hiltonMilnerFamilyT (initFinset n t) (hiltonMilnerCoreY n k t) k

theorem hiltonMilnerT_def (n k t : ℕ) :
    hiltonMilnerT n k t = hiltonMilnerFamilyT (initFinset n t) (hiltonMilnerCoreY n k t) k := rfl

theorem mem_edges_hiltonMilnerT {n k t : ℕ} (htk : t ≤ k) (hkn : k + 1 ≤ n) {H : Finset (Fin n)} :
    H ∈ (hiltonMilnerT n k t).edges ↔
      (#H = k ∧ initFinset n t ⊆ H ∧ (H ∩ hiltonMilnerCoreY n k t).Nonempty) ∨
        ∃ j ∈ initFinset n t, H = (initFinset n (k + 1)).erase j := by
  have hun : initFinset n t ∪ hiltonMilnerCoreY n k t = initFinset n (k + 1) := by
    ext i; simp only [Finset.mem_union, mem_initFinset, mem_hiltonMilnerCoreY]; omega
  rw [hiltonMilnerT_def, mem_edges_hiltonMilnerFamilyT (card_initFinset (by omega))
    (card_hiltonMilnerCoreY htk hkn) (disjoint_initFinset_hiltonMilnerCoreY n k t) htk, hun]

theorem hiltonMilnerT_isTIntersecting {n k t : ℕ} (htk : t < k) (hkn : k + 1 ≤ n) :
    (hiltonMilnerT n k t).IsTIntersecting t :=
  hiltonMilnerFamilyT_isTIntersecting (card_initFinset (by omega))
    (card_hiltonMilnerCoreY (by omega) hkn) (disjoint_initFinset_hiltonMilnerCoreY n k t) htk

theorem hiltonMilnerT_isNontriviallyTIntersecting {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) : (hiltonMilnerT n k t).edges.IsNontriviallyTIntersecting t := by
  rw [Finset.isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting]
  refine ⟨hiltonMilnerT_isTIntersecting (by omega) hkn, ?_⟩
  rw [Set.isTriviallyTIntersecting_iff]
  rintro ⟨T, hT, hsub⟩
  have hX : #(initFinset n t) = t := card_initFinset (by omega)
  have hY : #(hiltonMilnerCoreY n k t) = k - t + 1 := card_hiltonMilnerCoreY (by omega) hkn
  have hdisj : Disjoint (initFinset n t) (hiltonMilnerCoreY n k t) :=
    disjoint_initFinset_hiltonMilnerCoreY n k t
  have hXY_sub : T ⊆ initFinset n t ∪ hiltonMilnerCoreY n k t := by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hX]; omega : 0 < #(initFinset n t))
    have hmem : ((initFinset n t ∪ hiltonMilnerCoreY n k t).erase j₀) ∈
        (hiltonMilnerT n k t).edges := by
      rw [hiltonMilnerT_def]
      exact (mem_edges_hiltonMilnerFamilyT hX hY hdisj (by omega)).mpr
        (Or.inr ⟨j₀, hj₀, rfl⟩)
    exact (hsub hmem).trans (Finset.erase_subset _ _)
  have hnotX : ∀ j ∈ initFinset n t, j ∉ T := fun j hj hjT ↦ by
    have hmem : ((initFinset n t ∪ hiltonMilnerCoreY n k t).erase j) ∈
        (hiltonMilnerT n k t).edges := by
      rw [hiltonMilnerT_def]
      exact (mem_edges_hiltonMilnerFamilyT hX hY hdisj (by omega)).mpr (Or.inr ⟨j, hj, rfl⟩)
    exact (Finset.mem_erase.mp (hsub hmem hjT)).1 rfl
  have hmake : ∀ y ∈ hiltonMilnerCoreY n k t,
      ∃ H ∈ (hiltonMilnerT n k t).edges, H ∩ hiltonMilnerCoreY n k t =
        (hiltonMilnerCoreY n k t).erase y := fun y hy ↦ by
    let H := initFinset n t ∪ (hiltonMilnerCoreY n k t).erase y
    have hcardH : #H = k := by
      rw [Finset.card_union_of_disjoint (hdisj.mono_right (Finset.erase_subset _ _)), hX,
        Finset.card_erase_of_mem hy, hY]
      omega
    have hHY : (H ∩ hiltonMilnerCoreY n k t).Nonempty := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hy, hY]; omega : 0 < #((hiltonMilnerCoreY n k t).erase y))
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hz, (Finset.mem_erase.mp hz).2⟩⟩
    have hmem : H ∈ (hiltonMilnerT n k t).edges := by
      rw [hiltonMilnerT_def]
      exact (mem_edges_hiltonMilnerFamilyT hX hY hdisj (by omega)).mpr
        (Or.inl ⟨hcardH, Finset.subset_union_left, hHY⟩)
    refine ⟨H, hmem, ?_⟩
    ext w
    simp only [H, Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hwX | ⟨hwne, hwY⟩, hwY'⟩
      · exact (Finset.disjoint_left.mp hdisj hwX hwY').elim
      · exact ⟨hwne, hwY⟩
    · rintro ⟨hwne, hwY⟩
      exact ⟨Or.inr ⟨hwne, hwY⟩, hwY⟩
  have hnotY : ∀ y ∈ hiltonMilnerCoreY n k t, y ∉ T := fun y hy hyT ↦ by
    obtain ⟨Hy, hHy, hHy_inter⟩ := hmake y hy
    have hmem : y ∈ (hiltonMilnerCoreY n k t).erase y :=
      hHy_inter ▸ Finset.mem_inter.mpr ⟨hsub hHy hyT, hy⟩
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hT_empty : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hxT ↦ by
    rcases Finset.mem_union.mp (hXY_sub hxT) with hxX | hxY
    · exact hnotX x hxX hxT
    · exact hnotY x hxY hxT
  rw [hT_empty, Finset.card_empty] at hT
  omega

/-- The `r`-uniform cover kernel `K` of a `k`-uniform hypergraph `G`:
`K = { T ∈ powersetCard r univ | G.IsTTransversal t T }`. -/
noncomputable def kernelOf {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph k V) (r t : ℕ) : UniformHypergraph r V where
  edges := by
    classical exact ((Finset.univ : Finset V).powersetCard r).filter (G.IsTTransversal t)
  edge_card _ he := by
    classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem kernelOf_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph k V) (r t : ℕ) :
    (kernelOf G r t).edges = by
      classical exact ((Finset.univ : Finset V).powersetCard r).filter (G.IsTTransversal t) :=
  rfl

@[simp] theorem mem_edges_kernelOf {k r t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph k V} {T : Finset V} :
    T ∈ (kernelOf G r t).edges ↔ #T = r ∧ G.IsTTransversal t T := by
  classical simp [kernelOf_def]

/-- The `k`-uniform lift `L_n(K)` of an `r`-graph `K`: all `k`-sets containing some `T ∈ K`. -/
def liftOf {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : UniformHypergraph r V) (k : ℕ) : UniformHypergraph k V where
  edges := ((Finset.univ : Finset V).powersetCard k).filter fun F ↦ ∃ T ∈ K.edges, T ⊆ F
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem liftOf_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : UniformHypergraph r V) (k : ℕ) :
    (liftOf K k).edges =
      ((Finset.univ : Finset V).powersetCard k).filter fun F ↦ ∃ T ∈ K.edges, T ⊆ F := rfl

@[simp] theorem mem_edges_liftOf {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph r V} {F : Finset V} :
    F ∈ (liftOf K k).edges ↔ #F = k ∧ ∃ T ∈ K.edges, T ⊆ F := by
  simp [liftOf_def]

/-- The pure product layer `M_{n,k}(K)` over vertex partition `(U, univ \ U)`:
`{ T ∪ D | T ∈ K, D ∈ (univ \ U).powersetCard (k - r) }`. -/
def pureProductLayer {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : UniformHypergraph r V) (U : Finset V) (k : ℕ) : UniformHypergraph k V where
  edges := ((Finset.univ : Finset V).powersetCard k).filter fun F ↦
    F ∩ U ∈ K.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

theorem pureProductLayer_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : UniformHypergraph r V) (U : Finset V) (k : ℕ) :
    (pureProductLayer K U k).edges =
      ((Finset.univ : Finset V).powersetCard k).filter fun F ↦ F ∩ U ∈ K.edges := rfl

@[simp] theorem mem_edges_pureProductLayer {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph r V} {U F : Finset V} :
    F ∈ (pureProductLayer K U k).edges ↔ #F = k ∧ F ∩ U ∈ K.edges := by
  simp [pureProductLayer_def]

theorem mem_edges_pureProductLayer_iff_union {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph r V} {U : Finset V} (hKU : ∀ T ∈ K.edges, T ⊆ U) (hrk : r ≤ k)
    {F : Finset V} :
    F ∈ (pureProductLayer K U k).edges ↔
      ∃ T ∈ K.edges, ∃ D ∈ (Finset.univ \ U).powersetCard (k - r), F = T ∪ D := by
  rw [mem_edges_pureProductLayer]
  constructor
  · rintro ⟨hFcard, hFU⟩
    refine ⟨F ∩ U, hFU, F \ U, Finset.mem_powersetCard.mpr ⟨fun v hv ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢; exact hv.2, ?_⟩, ?_⟩
    · have := Finset.card_sdiff_add_card_inter F U
      rw [hFcard, K.edge_card _ hFU] at this; omega
    · ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · rintro ⟨T, hT, D, hD, rfl⟩
    obtain ⟨hDU, hDc⟩ := Finset.mem_powersetCard.mp hD
    have hdisj : Disjoint T D := by
      rw [Finset.disjoint_left]
      intro v hvT hvD
      exact (Finset.mem_sdiff.mp (hDU hvD)).2 (hKU T hT hvT)
    have hunion_inter : (T ∪ D) ∩ U = T := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hvT | hvD, hvU⟩
        · exact hvT
        · exact ((Finset.mem_sdiff.mp (hDU hvD)).2 hvU).elim
      · intro hvT
        exact ⟨Or.inl hvT, hKU T hT hvT⟩
    refine ⟨?_, by rw [hunion_inter]; exact hT⟩
    rw [Finset.card_union_of_disjoint hdisj, K.edge_card _ hT, hDc]; omega

theorem pureProductLayer_edges_subset_liftOf {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : UniformHypergraph r V) (U : Finset V) :
    (pureProductLayer K U k).edges ⊆ (liftOf K k).edges := fun F hF ↦ by
  obtain ⟨hFk, hFU⟩ := mem_edges_pureProductLayer.mp hF
  exact mem_edges_liftOf.mpr ⟨hFk, F ∩ U, hFU, Finset.inter_subset_left⟩

/-- `r`-uniform `t`-star `S_s^{(r)}` with center `X` (`#X = t`) and leaf set `Y` (`#Y = s`). -/
def rStar {V : Type*} [DecidableEq V] (X Y : Finset V) (r : ℕ) : UniformHypergraph r V where
  edges := (Y.image fun y ↦ insert y X).filter fun E ↦ #E = r
  edge_card _ he := (Finset.mem_filter.mp he).2

theorem rStar_def {V : Type*} [DecidableEq V] (X Y : Finset V) (r : ℕ) :
    (rStar X Y r).edges = (Y.image fun y ↦ insert y X).filter fun E ↦ #E = r := rfl

@[simp] theorem mem_edges_rStar {V : Type*} [DecidableEq V] {X Y E : Finset V} {t r : ℕ}
    (hX : #X = t) (hXY : Disjoint X Y) (hr : r = t + 1) :
    E ∈ (rStar X Y r).edges ↔ ∃ y ∈ Y, E = insert y X := by
  rw [rStar_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, _⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hXY hy), hX, hr]

/-- Complete `r`-graph `T^{(r)} = powersetCard r Z` on a vertex subset `Z`. -/
def completePlusOne {V : Type*} (Z : Finset V) (r : ℕ) : UniformHypergraph r V :=
  UniformHypergraph.completeOn Z r

theorem completePlusOne_def {V : Type*} (Z : Finset V) (r : ℕ) :
    completePlusOne Z r = UniformHypergraph.completeOn Z r := rfl

@[simp] theorem mem_edges_completePlusOne {V : Type*} {Z E : Finset V} {r : ℕ} :
    E ∈ (completePlusOne Z r).edges ↔ E ⊆ Z ∧ #E = r := by
  simp [completePlusOne_def]

end HypergraphFamilies

/-! ### 3. Scalar constants and the asymptotic phase function -/

section Constants

/-- Exponent `θ = (k - 1) / k`. -/
noncomputable def thetaVal (k : ℕ) : ℝ := ((k : ℝ) - 1) / (k : ℝ)

theorem thetaVal_def (k : ℕ) : thetaVal k = ((k : ℝ) - 1) / (k : ℝ) := rfl

theorem thetaVal_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ thetaVal k := by
  rw [thetaVal_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  exact div_nonneg (by linarith) hk0.le

theorem thetaVal_le_one (k : ℕ) : thetaVal k ≤ 1 := by
  rw [thetaVal_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    exact (div_le_one hk_pos).mpr (by linarith)

/-- Coefficient `β_d(N) = d! * choose N d * N^(-d / k)`. -/
noncomputable def betaCoeff (d k N : ℕ) : ℝ :=
  (d.factorial : ℝ) * (N.choose d : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ)))

theorem betaCoeff_def (d k N : ℕ) :
    betaCoeff d k N = (d.factorial : ℝ) * (N.choose d : ℝ) * (N : ℝ) ^ (-((d : ℝ) / (k : ℝ))) :=
  rfl

theorem betaCoeff_nonneg (d k N : ℕ) : 0 ≤ betaCoeff d k N := by
  rw [betaCoeff_def]; positivity

/-- Linear loss coefficient `L(u) = 2 d θ u + d (d - 1)`. -/
noncomputable def luBound (d k u : ℕ) : ℝ :=
  2 * (d : ℝ) * thetaVal k * (u : ℝ) + (d : ℝ) * ((d : ℝ) - 1)

theorem luBound_def (d k u : ℕ) :
    luBound d k u = 2 * (d : ℝ) * thetaVal k * (u : ℝ) + (d : ℝ) * ((d : ℝ) - 1) := rfl

/-- Normalized product constant `P = (k! / d!) * k^(-1) * d^(d / k)`. -/
noncomputable def constP (d k : ℕ) : ℝ :=
  (k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ * (d : ℝ) ^ ((d : ℝ) / (k : ℝ))

theorem constP_def (d k : ℕ) :
    constP d k =
      (k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ * (d : ℝ) ^ ((d : ℝ) / (k : ℝ)) := rfl

theorem constP_pos {d k : ℕ} (hk : 1 ≤ k) : 0 < constP d k := by
  rw [constP_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdfact : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [Nat.factorial_zero, Nat.cast_one, div_one, CharP.cast_eq_zero, zero_div,
      Real.rpow_zero, mul_one]
    positivity
  · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hrpow : (0 : ℝ) < (d : ℝ) ^ ((d : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hd0 _
    positivity

/-- Leading Hilton--Milner product coefficient `H_0 = P * q^θ`. -/
noncomputable def constH0 (k t : ℕ) : ℝ :=
  constP (k - t - 1) k * ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k

theorem constH0_def (k t : ℕ) :
    constH0 k t = constP (k - t - 1) k * ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k := rfl

theorem constH0_pos {k t : ℕ} (hk : 1 ≤ k) : 0 < constH0 k t := by
  rw [constH0_def]
  have hP := constP_pos (d := k - t - 1) hk
  have hq : (0 : ℝ) < ((k - t + 1 : ℕ) : ℝ) := by positivity
  exact mul_pos hP (Real.rpow_pos_of_pos hq _)

/-- Leading Frankl product coefficient `A_0 = P * r^(r / k) * (r + 1)^(1 - r / k)`. -/
noncomputable def constA0 (k t : ℕ) : ℝ :=
  constP (k - t - 1) k *
    ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
    ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ))

theorem constA0_def (k t : ℕ) :
    constA0 k t =
      constP (k - t - 1) k *
        ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
        ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) := rfl

theorem constA0_pos {k t : ℕ} (hk : 1 ≤ k) : 0 < constA0 k t := by
  rw [constA0_def]
  have hP := constP_pos (d := k - t - 1) hk
  have hr1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hr2 : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
  exact mul_pos (mul_pos hP (Real.rpow_pos_of_pos hr1 _)) (Real.rpow_pos_of_pos hr2 _)

/-- One-edge deletion loss `Δ_S = P * (q^θ - (q - 1)^θ)`. -/
noncomputable def lossS (k t : ℕ) : ℝ :=
  constP (k - t - 1) k *
    (((k - t + 1 : ℕ) : ℝ) ^ thetaVal k - ((k - t : ℕ) : ℝ) ^ thetaVal k)

theorem lossS_def (k t : ℕ) :
    lossS k t =
      constP (k - t - 1) k *
        (((k - t + 1 : ℕ) : ℝ) ^ thetaVal k - ((k - t : ℕ) : ℝ) ^ thetaVal k) := rfl

/-- One-edge deletion loss
`Δ_T = P * (r^(r / k) * (r + 1)^(1 - r / k) - r^(1 - (r - 1) / k) * (r - 1)^((r - 1) / k))`. -/
noncomputable def lossT (k t : ℕ) : ℝ :=
  constP (k - t - 1) k *
    (((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
      ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) -
      ((t + 1 : ℕ) : ℝ) ^ (1 - (t : ℝ) / (k : ℝ)) * (t : ℝ) ^ ((t : ℝ) / (k : ℝ)))

theorem lossT_def (k t : ℕ) :
    lossT k t =
      constP (k - t - 1) k *
        (((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
          ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) -
          ((t + 1 : ℕ) : ℝ) ^ (1 - (t : ℝ) / (k : ℝ)) * (t : ℝ) ^ ((t : ℝ) / (k : ℝ))) := rfl

/-- Complete `(t + 2)`-star upper bound coefficient
`Z = (k! / (d - 1)!) * k^(-1) * (d - 1)^((d - 1) / k)`. -/
noncomputable def constZ (d k : ℕ) : ℝ :=
  (k.factorial : ℝ) / ((d - 1).factorial : ℝ) * (k : ℝ)⁻¹ *
    ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ))

theorem constZ_def (d k : ℕ) :
    constZ d k =
      (k.factorial : ℝ) / ((d - 1).factorial : ℝ) * (k : ℝ)⁻¹ *
        ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ)) := rfl

theorem constZ_pos {d k : ℕ} (hk : 1 ≤ k) : 0 < constZ d k := by
  rw [constZ_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdfact : (0 : ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rcases le_or_gt d 1 with hd | hd
  · have hd0 : d - 1 = 0 := by omega
    rw [hd0]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, CharP.cast_eq_zero, zero_div,
      Real.rpow_zero, mul_one]
    positivity
  · have hd0 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow := Real.rpow_pos_of_pos hd0 (((d - 1 : ℕ) : ℝ) / (k : ℝ))
    positivity

/-- Covering constant `B_0 = choose k t * k^2`. -/
def constB0 (k t : ℕ) : ℕ := k.choose t * k ^ 2

theorem constB0_def (k t : ℕ) : constB0 k t = k.choose t * k ^ 2 := rfl

/-- Residual covering constant `B_R = (t + 1) * k^2`. -/
def constBR (k t : ℕ) : ℕ := (t + 1) * k ^ 2

theorem constBR_def (k t : ℕ) : constBR k t = (t + 1) * k ^ 2 := rfl

/-- Star residual covering constant `B_S = choose (k - t + 1) 2`. -/
def constBS (k t : ℕ) : ℕ := (k - t + 1).choose 2

theorem constBS_def (k t : ℕ) : constBS k t = (k - t + 1).choose 2 := rfl

/-- Pure product-layer spectral lower bound `M_H = H_0 * β_d(n - k - 1)`. -/
noncomputable def pureMH (n k t : ℕ) : ℝ :=
  constH0 k t * betaCoeff (k - t - 1) k (n - k - 1)

theorem pureMH_def (n k t : ℕ) :
    pureMH n k t = constH0 k t * betaCoeff (k - t - 1) k (n - k - 1) := rfl

/-- Pure product-layer spectral lower bound `M_A = A_0 * β_d(n - t - 2)`. -/
noncomputable def pureMA (n k t : ℕ) : ℝ :=
  constA0 k t * betaCoeff (k - t - 1) k (n - t - 2)

theorem pureMA_def (n k t : ℕ) :
    pureMA n k t = constA0 k t * betaCoeff (k - t - 1) k (n - t - 2) := rfl

/-- Asymptotic log-ratio function
`Φ_t(x) = (x - t - 1) log(t + 2) + (t + 1) log(t + 1) - (x - 1) log(x - t + 1)`. -/
noncomputable def phiFun (t : ℕ) (x : ℝ) : ℝ :=
  (x - (t : ℝ) - 1) * Real.log ((t : ℝ) + 2) +
    ((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) -
    (x - 1) * Real.log (x - (t : ℝ) + 1)

theorem phiFun_def (t : ℕ) (x : ℝ) :
    phiFun t x =
      (x - (t : ℝ) - 1) * Real.log ((t : ℝ) + 2) +
        ((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) -
        (x - 1) * Real.log (x - (t : ℝ) + 1) := rfl

end Constants

end Papers.arxiv_2608_06810

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Prod
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Convex Spaces, Extended-Real Convex Functions, and Topological Convex Spaces

This module formalizes the foundational definitions and lemmas on convex spaces from Section 3
and Section 4 of Eigil Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`),
building directly on Mathlib's monadic formalization `Convexity.StdSimplex` and
`Convexity.ConvexSpace`.

## Main declarations

* `Papers.«arxiv-2603.09429».IsVectorAffine`,
  `Papers.«arxiv-2603.09429».isVectorAffine_iff_isAffineMap`, and
  `Papers.«arxiv-2603.09429».isVectorAffine_iff_exists_affineMap`: Characterization of affine maps
  between real vector spaces as $\Delta$-homomorphisms (`Convexity.IsAffineMap ℝ`) and as
  Mathlib affine maps `V →ᵃ[ℝ] W`.
* `Papers.«arxiv-2603.09429».IsConvexFn`, `Papers.«arxiv-2603.09429».IsConcaveFn`,
  `Papers.«arxiv-2603.09429».IsEConvexFn`, `Papers.«arxiv-2603.09429».IsEConcaveFn`,
  `Papers.«arxiv-2603.09429».isEConvexFn_iff_convex_dom`, and
  `Papers.«arxiv-2603.09429».isEConvexFn_iff_convex_epigraph`: Real and extended-real
  ($\overline{\mathbb{R}} = \text{EReal}$) convex and concave functions on a convex space,
  including effective-domain and epigraph characterizations.
* `Papers.«arxiv-2603.09429».TopConvexSpace`,
  `Papers.«arxiv-2603.09429».isAffineMap_homeomorphI`, and
  `Papers.«arxiv-2603.09429».isAffineMap_homeomorphI_symm`: Topological convex spaces and the
  affine homeomorphism $\Delta^1 \cong [0, 1]$.
* `Papers.«arxiv-2603.09429».isEConvexFn_iInf_fiber`: Infimum of a convex function over fibers
  of a convex subset $A \subseteq X \times Y$ is convex.

## Source correspondence

* Definition `efr-0020` (`convex.tex`, line 78): `Convexity.ConvexSpace ℝ X` and
  `Convexity.ConvexSpace.AffineMap ℝ X Y`.
* Definition `efr-002N` (`convex.tex`, line 82): `IsVectorAffine`,
  `isVectorAffine_iff_exists_affineMap`.
* Definition `efr-002M` & Remark `efr-002Q` (`convex.tex`, lines 84–90): `IsConvexFn`,
  `IsConcaveFn`, `IsEConvexFn`, `IsEConcaveFn`, `isEConvexFn_iff_convex_dom`,
  `isEConvexFn_iff_convex_epigraph`.
* Proposition `efr-002O` (`convex.tex`, line 90): `isVectorAffine_iff_isAffineMap`.
* Definition `efr-002S` (`convex.tex`, line 100): `StdSimplex ℝ (Fin (n + 1))`,
  `Convexity.StdSimplex.homeomorphI`, `isAffineMap_homeomorphI`,
  `isAffineMap_homeomorphI_symm`.
* Definition `efr-002U` (`convex.tex`, line 102): `TopConvexSpace`.
* Lemma `efr-002A` (`convex.tex`, line 124): `isEConvexFn_iInf_fiber`.

## Formalization notes

None in this module; see `Papers/arxiv-2603.09429/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Convexity

namespace Papers.arxiv_2603_09429

section VectorAffine

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A function between real vector spaces is *affine* if it preserves finite linear
combinations whose coefficients sum to `1`. -/
def IsVectorAffine (f : V → W) : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → V),
    ∑ i, w i = 1 → f (∑ i, w i • x i) = ∑ i, w i • f (x i)

lemma isVectorAffine_iff (f : V → W) :
    IsVectorAffine f ↔
      ∀ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → V),
        ∑ i, w i = 1 → f (∑ i, w i • x i) = ∑ i, w i • f (x i) :=
  Iff.rfl

lemma IsVectorAffine.map_sum {f : V → W} (hf : IsVectorAffine f) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (x : ι → V) (hw : ∑ i ∈ s, w i = 1) :
    f (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i • f (x i) := by
  let e := s.equivFin
  have hw' : ∑ k : Fin s.card, w (e.symm k).1 = 1 := by
    rw [Equiv.sum_comp e.symm (fun u : s ↦ w u.1), Finset.sum_coe_sort]
    exact hw
  have h := hf s.card (fun k ↦ w (e.symm k).1) (fun k ↦ x (e.symm k).1) hw'
  rw [Equiv.sum_comp e.symm (fun u : s ↦ w u.1 • x u.1),
    Finset.sum_coe_sort s (fun u ↦ w u • x u)] at h
  rw [Equiv.sum_comp e.symm (fun u : s ↦ w u.1 • f (x u.1)),
    Finset.sum_coe_sort s (fun u ↦ w u • f (x u))] at h
  exact h

private def linearPartOfBinary {f : V → W}
    (hbin : ∀ (θ : ℝ) (x x' : V), f (θ • x + (1 - θ) • x') = θ • f x + (1 - θ) • f x') :
    V →ₗ[ℝ] W where
  toFun v := f v - f 0
  map_smul' t v := by
    have h := hbin t v 0
    have hz : t • v + (1 - t) • (0 : V) = t • v := by module
    rw [hz] at h
    simp only [RingHom.id_apply]
    rw [h]
    module
  map_add' u v := by
    have h1 := hbin (2 : ℝ) ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) 0
    have h2 := hbin (2⁻¹ : ℝ) u v
    have hhalf : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    rw [hhalf] at h2
    have hcomb : (2 : ℝ) • ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) + (1 - (2 : ℝ)) • (0 : V) = u + v := by
      module
    rw [hcomb] at h1
    rw [h1, h2]
    module

private lemma isVectorAffine_of_binary {f : V → W}
    (hbin : ∀ (θ : ℝ) (x x' : V), f (θ • x + (1 - θ) • x') = θ • f x + (1 - θ) • f x') :
    IsVectorAffine f := by
  intro n w x hw
  let g := linearPartOfBinary hbin
  have hfg : ∀ v, f v = g v + f 0 := fun v ↦ by simp [g, linearPartOfBinary]
  calc
    f (∑ i, w i • x i) = g (∑ i, w i • x i) + f 0 := hfg _
    _ = (∑ i, w i • g (x i)) + (∑ i, w i) • f 0 := by rw [map_sum, hw]; simp [map_smul]
    _ = ∑ i, (w i • g (x i) + w i • f 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_smul]
    _ = ∑ i, w i • f (x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hfg (x i), smul_add]

/-- A function between real vector spaces is affine (`IsVectorAffine`) if and only if it is
a $\Delta$-homomorphism (`Convexity.IsAffineMap ℝ`). -/
theorem isVectorAffine_iff_isAffineMap [ConvexSpace ℝ V] [IsModuleConvexSpace ℝ V]
    [ConvexSpace ℝ W] [IsModuleConvexSpace ℝ W] (f : V → W) :
    IsVectorAffine f ↔ IsAffineMap ℝ f := by
  constructor
  · intro hf
    refine ⟨fun w ↦ ?_⟩
    rw [sConvexComb_eq_sum, sConvexComb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (by simp) (fun _ a b ↦ add_smul a b _)]
    have hw : ∑ v ∈ w.weights.support, w.weights v = 1 := w.total
    have h := hf.map_sum w.weights.support (fun v ↦ w.weights v) (fun v ↦ v) hw
    simpa [Finsupp.sum] using h
  · intro hf
    refine isVectorAffine_of_binary fun θ x x' ↦ ?_
    by_cases h0 : 0 ≤ θ
    · by_cases h1 : θ ≤ 1
      · have h := hf.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x'
        simpa [convexCombPair_eq_sum] using h
      · push Not at h1
        have hpos : 0 < θ := zero_lt_one.trans h1
        have ha : 0 ≤ θ⁻¹ := inv_nonneg.mpr hpos.le
        have hb : 0 ≤ 1 - θ⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)
        have hab : θ⁻¹ + (1 - θ⁻¹) = 1 := add_sub_cancel _ _
        let y := θ • x + (1 - θ) • x'
        have hx : θ⁻¹ • y + (1 - θ⁻¹) • x' = x := by
          dsimp [y]
          have hinv : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hpos.ne'
          have hcoef : θ⁻¹ * (1 - θ) + (1 - θ⁻¹) = 0 := by
            field_simp [hpos.ne']
            ring
          calc
            θ⁻¹ • (θ • x + (1 - θ) • x') + (1 - θ⁻¹) • x'
                = (θ⁻¹ * θ) • x + (θ⁻¹ * (1 - θ) + (1 - θ⁻¹)) • x' := by module
            _ = x := by rw [hinv, hcoef]; module
        have hmap := hf.map_convexCombPair ha hb hab y x'
        rw [convexCombPair_eq_sum, convexCombPair_eq_sum, hx] at hmap
        have hmul := congr_arg (fun z ↦ θ • z) hmap
        have hinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have hcoef : θ * (1 - θ⁻¹) = θ - 1 := by
          field_simp [hpos.ne']
        have hstep : θ • (θ⁻¹ • f y + (1 - θ⁻¹) • f x') =
            f y + (θ - 1) • f x' := by
          calc
            θ • (θ⁻¹ • f y + (1 - θ⁻¹) • f x')
                = (θ * θ⁻¹) • f y + (θ * (1 - θ⁻¹)) • f x' := by module
            _ = f y + (θ - 1) • f x' := by rw [hinv, hcoef, one_smul]
        rw [hstep] at hmul
        calc
          f y = (f y + (θ - 1) • f x') - (θ - 1) • f x' := by module
          _ = θ • f x - (θ - 1) • f x' := by rw [← hmul]
          _ = θ • f x + (1 - θ) • f x' := by module
    · push Not at h0
      have hpos : 0 < 1 - θ := by linarith
      have ha : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr hpos.le
      have hb : 0 ≤ 1 - (1 - θ)⁻¹ := by
        have hge : 1 ≤ 1 - θ := by linarith
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hge)
      have hab : (1 - θ)⁻¹ + (1 - (1 - θ)⁻¹) = 1 := add_sub_cancel _ _
      let y := θ • x + (1 - θ) • x'
      have hx' : (1 - θ)⁻¹ • y + (1 - (1 - θ)⁻¹) • x = x' := by
        dsimp [y]
        have hinv : (1 - θ)⁻¹ * (1 - θ) = 1 := inv_mul_cancel₀ hpos.ne'
        have hcoef : (1 - θ)⁻¹ * θ + (1 - (1 - θ)⁻¹) = 0 := by
          field_simp [hpos.ne']
          ring
        calc
          (1 - θ)⁻¹ • (θ • x + (1 - θ) • x') + (1 - (1 - θ)⁻¹) • x
              = ((1 - θ)⁻¹ * θ + (1 - (1 - θ)⁻¹)) • x + ((1 - θ)⁻¹ * (1 - θ)) • x' := by module
          _ = x' := by rw [hinv, hcoef]; module
      have hmap := hf.map_convexCombPair ha hb hab y x
      rw [convexCombPair_eq_sum, convexCombPair_eq_sum, hx'] at hmap
      have hmul := congr_arg (fun z ↦ (1 - θ) • z) hmap
      have hinv : (1 - θ) * (1 - θ)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      have hcoef : (1 - θ) * (1 - (1 - θ)⁻¹) = -θ := by
        field_simp [hpos.ne']
        ring
      have hstep : (1 - θ) • ((1 - θ)⁻¹ • f y + (1 - (1 - θ)⁻¹) • f x) =
          f y + (-θ) • f x := by
        calc
          (1 - θ) • ((1 - θ)⁻¹ • f y + (1 - (1 - θ)⁻¹) • f x)
              = ((1 - θ) * (1 - θ)⁻¹) • f y + ((1 - θ) * (1 - (1 - θ)⁻¹)) • f x := by module
          _ = f y + (-θ) • f x := by rw [hinv, hcoef, one_smul]
      rw [hstep] at hmul
      calc
        f y = (f y + (-θ) • f x) - (-θ) • f x := by module
        _ = (1 - θ) • f x' - (-θ) • f x := by rw [← hmul]
        _ = θ • f x + (1 - θ) • f x' := by module

/-- A function between real vector spaces is affine (`IsVectorAffine`) if and only if it is
the underlying function of a Mathlib affine map `V →ᵃ[ℝ] W` (Definition `efr-002N`). -/
theorem isVectorAffine_iff_exists_affineMap (f : V → W) :
    IsVectorAffine f ↔ ∃ g : V →ᵃ[ℝ] W, (g : V → W) = f := by
  constructor
  · intro hf
    have hbin : ∀ (θ : ℝ) (x x' : V), f (θ • x + (1 - θ) • x') = θ • f x + (1 - θ) • f x' := by
      intro θ x x'
      have hw : ∑ i : Fin 2, ![θ, 1 - θ] i = 1 := by
        rw [Fin.sum_univ_two]
        simp
      have h := hf 2 ![θ, 1 - θ] ![x, x'] hw
      simpa [Fin.sum_univ_two] using h
    refine ⟨⟨f, linearPartOfBinary hbin, fun p v ↦ ?_⟩, rfl⟩
    have hadd := (linearPartOfBinary hbin).map_add v p
    dsimp only [linearPartOfBinary, LinearMap.coe_mk, AddHom.coe_mk] at hadd
    rw [vadd_eq_add, vadd_eq_add]
    have hsub : f (v + p) - f 0 = f v - f 0 + (f p - f 0) := hadd
    calc
      f (v + p) = (f (v + p) - f 0) + f 0 := (sub_add_cancel _ _).symm
      _ = (f v - f 0 + (f p - f 0)) + f 0 := by rw [hsub]
      _ = (f v - f 0) + f p := by module
  · rintro ⟨g, rfl⟩
    refine isVectorAffine_of_binary fun θ x x' ↦ ?_
    have h1 : θ • x + (1 - θ) • x' = θ • (x - x') +ᵥ x' := by
      rw [vadd_eq_add]
      module
    have h2 : g x = g.linear (x - x') +ᵥ g x' := by
      rw [← g.map_vadd, vadd_eq_add, sub_add_cancel]
    rw [h1, g.map_vadd, g.linear.map_smul, h2, vadd_eq_add, vadd_eq_add]
    module

end VectorAffine

section ConvexFunctions

variable {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]

/-- A real-valued function `f : X → ℝ` on a convex space is *convex* if it satisfies
Jensen's inequality for binary convex combinations. -/
def IsConvexFn (f : X → ℝ) : Prop :=
  ∀ (x x' : X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
    f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
      θ * f x + (1 - θ) * f x'

lemma isConvexFn_iff (f : X → ℝ) :
    IsConvexFn f ↔
      ∀ (x x' : X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
        f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
          θ * f x + (1 - θ) * f x' :=
  Iff.rfl

/-- A real-valued function `f : X → ℝ` on a convex space is *concave* if `-f` is convex. -/
def IsConcaveFn (f : X → ℝ) : Prop :=
  IsConvexFn (-f)

lemma isConcaveFn_iff (f : X → ℝ) :
    IsConcaveFn f ↔ ∀ (x x' : X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      θ * f x + (1 - θ) * f x' ≤
        f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') := by
  unfold IsConcaveFn IsConvexFn
  refine forall₅_congr fun x x' θ h0 h1 ↦ ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

lemma IsConvexFn.neg {f : X → ℝ} (hf : IsConvexFn f) : IsConcaveFn (-f) := by
  unfold IsConcaveFn
  simpa using hf

lemma IsConcaveFn.neg {f : X → ℝ} (hf : IsConcaveFn f) : IsConvexFn (-f) := hf

lemma IsConvexFn.comp_affine {f : Y → ℝ} (hf : IsConvexFn f) {g : X → Y}
    (hg : IsAffineMap ℝ g) : IsConvexFn (f ∘ g) := by
  intro x x' θ h0 h1
  dsimp only [Function.comp_apply]
  rw [hg.map_convexCombPair]
  exact hf (g x) (g x') θ h0 h1

lemma IsConcaveFn.comp_affine {f : Y → ℝ} (hf : IsConcaveFn f) {g : X → Y}
    (hg : IsAffineMap ℝ g) : IsConcaveFn (f ∘ g) :=
  IsConvexFn.comp_affine hf hg

lemma IsConvexFn.add {f g : X → ℝ} (hf : IsConvexFn f) (hg : IsConvexFn g) :
    IsConvexFn (f + g) := by
  intro x x' θ h0 h1
  dsimp only [Pi.add_apply]
  linarith [hf x x' θ h0 h1, hg x x' θ h0 h1]

lemma IsConcaveFn.add {f g : X → ℝ} (hf : IsConcaveFn f) (hg : IsConcaveFn g) :
    IsConcaveFn (f + g) := by
  rw [isConcaveFn_iff] at hf hg ⊢
  intro x x' θ h0 h1
  dsimp only [Pi.add_apply]
  linarith [hf x x' θ h0 h1, hg x x' θ h0 h1]

lemma IsConvexFn.const_smul {f : X → ℝ} (hf : IsConvexFn f) {c : ℝ} (hc : 0 ≤ c) :
    IsConvexFn (fun x ↦ c * f x) := by
  intro x x' θ h0 h1
  calc
    c * f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x')
        ≤ c * (θ * f x + (1 - θ) * f x') := mul_le_mul_of_nonneg_left (hf x x' θ h0 h1) hc
    _ = θ * (c * f x) + (1 - θ) * (c * f x') := by ring

lemma IsConvexFn.const (c : ℝ) : IsConvexFn (fun _ : X ↦ c) := by
  intro x x' θ _ _
  linarith

lemma IsConcaveFn.const (c : ℝ) : IsConcaveFn (fun _ : X ↦ c) := by
  rw [isConcaveFn_iff]
  intro x x' θ _ _
  linarith

lemma IsConvexFn.of_isAffineMap {f : X → ℝ} (hf : IsAffineMap ℝ f) : IsConvexFn f := by
  intro x x' θ h0 h1
  rw [hf.map_convexCombPair, convexCombPair_eq_sum]
  simp

lemma IsConcaveFn.of_isAffineMap {f : X → ℝ} (hf : IsAffineMap ℝ f) : IsConcaveFn f := by
  rw [isConcaveFn_iff]
  intro x x' θ h0 h1
  rw [hf.map_convexCombPair, convexCombPair_eq_sum]
  simp

/-- Equivalence between `IsConvexFn` on a real module and Mathlib's `ConvexOn ℝ Set.univ`. -/
lemma isConvexFn_iff_convexOn_univ {V : Type*} [AddCommGroup V] [Module ℝ V]
    [ConvexSpace ℝ V] [IsModuleConvexSpace ℝ V] (f : V → ℝ) :
    IsConvexFn f ↔ ConvexOn ℝ Set.univ f := by
  refine ⟨fun hf ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun hf x x' θ h0 h1 ↦ ?_⟩
  · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have ha1 : a ≤ 1 := by linarith
    have h := hf x y a ha ha1
    rw [convexCombPair_eq_sum, ← hb_eq] at h
    simpa [smul_eq_mul] using h
  · have h := hf.2 (Set.mem_univ x) (Set.mem_univ x') h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
    rw [convexCombPair_eq_sum]
    simpa [smul_eq_mul] using h

/-- Jensen's inequality for finite simplex convex combinations of a real-valued convex function. -/
lemma IsConvexFn.map_iConvexComb_le {f : X → ℝ} (hf : IsConvexFn f) {ι : Type*}
    (w : StdSimplex ℝ ι) (g : ι → X) :
    f (w.iConvexComb g) ≤ w.weights.sum (fun i r ↦ r * f (g i)) := by
  classical
  have hgen : ∀ (s : Finset ι) (w : StdSimplex ℝ ι), w.weights.support ⊆ s →
      f (w.iConvexComb g) ≤ w.weights.sum (fun i r ↦ r * f (g i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hsub
      exfalso
      obtain ⟨i, hi⟩ := w.support_weights_nonempty
      exact Finset.notMem_empty i (hsub hi)
    | @insert i s hi ih =>
      intro w hsub
      by_cases hwi : w.weights i = 0
      · refine ih w fun j hj ↦ ?_
        rcases Finset.mem_insert.mp (hsub hj) with rfl | hjs
        · exact absurd hwi (Finsupp.mem_support_iff.mp hj)
        · exact hjs
      · by_cases hwi1 : w.weights i = 1
        · have hsupp : w.weights.support = {i} := by
            ext j
            simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_singleton]
            refine ⟨fun hj ↦ ?_, fun hji ↦ hji ▸ hwi⟩
            by_contra hji
            have hle : w.weights i + w.weights j ≤ 1 := by
              rw [← w.total]
              have hsub2 : ({i, j} : Finset ι) ⊆ w.weights.support := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finsupp.mem_support_iff.mpr hwi
                · rw [Finset.mem_singleton] at hx'
                  subst hx'
                  exact Finsupp.mem_support_iff.mpr hj
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x _ _ ↦ w.nonneg x)
              simpa [Finsupp.sum, Finset.sum_pair (Ne.symm hji)] using hsum
            have hjpos : 0 < w.weights j := (w.nonneg j).lt_of_ne' hj
            linarith
          have hw : w = StdSimplex.single i := StdSimplex.support_weights_eq_singleton.mp hsupp
          subst hw
          simp
        · have hwipos : 0 < w.weights i := (w.nonneg i).lt_of_ne' hwi
          have hwilt1 : w.weights i < 1 := (w.weights_apply_le_one i).lt_of_ne hwi1
          let θ := w.weights i
          have h1θ : 0 < 1 - θ := sub_pos.mpr hwilt1
          have hisupp : i ∈ w.weights.support := Finsupp.mem_support_iff.mpr hwi
          have herase_sum : (w.weights.erase i).sum (fun _ r ↦ r) = 1 - θ := by
            have h1 := Finsupp.add_sum_erase w.weights i (fun _ r ↦ r) hisupp
            rw [w.total] at h1
            dsimp [θ]
            linarith
          let w' : StdSimplex ℝ ι :=
            { weights := (1 - θ)⁻¹ • w.weights.erase i
              nonneg := fun j ↦ by
                dsimp
                rw [Finsupp.erase_apply]
                split_ifs
                · simp
                · exact mul_nonneg (inv_nonneg.mpr h1θ.le) (w.nonneg j)
              total := by
                rw [Finsupp.sum_smul_index (by simp), ← Finsupp.mul_sum, herase_sum,
                  inv_mul_cancel₀ h1θ.ne'] }
          have hw'_sub : w'.weights.support ⊆ s := by
            intro j hj
            have hne0 : ((1 - θ)⁻¹ • w.weights.erase i) j ≠ 0 := Finsupp.mem_support_iff.mp hj
            rw [Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff, Finsupp.erase_apply] at hne0
            have hjne : j ≠ i := fun hji ↦ hne0.2 (by simp [hji])
            have hwj : w.weights j ≠ 0 := by simpa [hjne] using hne0.2
            rcases Finset.mem_insert.mp (hsub (Finsupp.mem_support_iff.mpr hwj)) with rfl | hjs
            · exact absurd rfl hjne
            · exact hjs
          have hw_decomp : w = convexCombPair θ (1 - θ) hwipos.le (sub_nonneg.mpr hwilt1.le)
              (add_sub_cancel θ 1) (StdSimplex.single i) w' := by
            ext j
            rw [StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply,
              Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, StdSimplex.weights_single]
            dsimp [w']
            rw [Finsupp.erase_apply]
            by_cases hji : j = i
            · subst hji
              simp [θ]
            · simp [hji, mul_inv_cancel_left₀ h1θ.ne']
          have hcomb : w.iConvexComb g =
              convexCombPair θ (1 - θ) hwipos.le (sub_nonneg.mpr hwilt1.le)
                (add_sub_cancel θ 1) (g i) (w'.iConvexComb g) := by
            conv_lhs => rw [hw_decomp]
            unfold iConvexComb
            rw [(StdSimplex.isAffineMap_map ℝ g).map_convexCombPair, StdSimplex.map_single,
              sConvexComb_convexCombPair, sConvexComb_single]
          rw [hcomb]
          have hj := hf (g i) (w'.iConvexComb g) θ hwipos.le hwilt1.le
          have ih2 := ih w' hw'_sub
          refine hj.trans ?_
          have hsum_split :
              w.weights.sum (fun j r ↦ r * f (g j)) =
                θ * f (g i) + (1 - θ) * w'.weights.sum (fun j r ↦ r * f (g j)) := by
            have h1 := Finsupp.add_sum_erase' w.weights i
              (fun j r ↦ r * f (g j)) (fun _ ↦ zero_mul _)
            rw [← h1]
            congr 1
            dsimp [w']
            rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1θ.ne', one_mul]
          rw [hsum_split]
          gcongr
  exact hgen w.weights.support w (Finset.Subset.refl _)

/-- An extended-real function `f : X → EReal` on a convex space is *convex* if it satisfies
Jensen's inequality whenever `{f x, f x'} ≠ {⊥, ⊤}` (Remark `efr-002Q`). -/
def IsEConvexFn (f : X → EReal) : Prop :=
  ∀ (x x' : X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
    ¬ (f x = ⊥ ∧ f x' = ⊤) → ¬ (f x = ⊤ ∧ f x' = ⊥) →
      f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
        (θ : EReal) * f x + ((1 - θ : ℝ) : EReal) * f x'

lemma isEConvexFn_iff (f : X → EReal) :
    IsEConvexFn f ↔
      ∀ (x x' : X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
        ¬ (f x = ⊥ ∧ f x' = ⊤) → ¬ (f x = ⊤ ∧ f x' = ⊥) →
          f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
            (θ : EReal) * f x + ((1 - θ : ℝ) : EReal) * f x' :=
  Iff.rfl

/-- An extended-real function `f : X → EReal` on a convex space is *concave* if `-f` is
convex. -/
def IsEConcaveFn (f : X → EReal) : Prop :=
  IsEConvexFn (-f)

lemma isEConcaveFn_iff (f : X → EReal) :
    IsEConcaveFn f ↔
      ∀ (x x' : X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
        ¬ (f x = ⊥ ∧ f x' = ⊤) → ¬ (f x = ⊤ ∧ f x' = ⊥) →
          (θ : EReal) * f x + ((1 - θ : ℝ) : EReal) * f x' ≤
            f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') := by
  unfold IsEConcaveFn IsEConvexFn
  refine forall₅_congr fun x x' θ h0 h1 ↦ ?_
  simp only [Pi.neg_apply, EReal.neg_eq_bot_iff, EReal.neg_eq_top_iff]
  have hswap : (¬ (f x = ⊤ ∧ f x' = ⊥) → ¬ (f x = ⊥ ∧ f x' = ⊤) →
        -f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
          (θ : EReal) * (-f x) + ((1 - θ : ℝ) : EReal) * (-f x')) ↔
      (¬ (f x = ⊥ ∧ f x' = ⊤) → ¬ (f x = ⊤ ∧ f x' = ⊥) →
        -f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
          (θ : EReal) * (-f x) + ((1 - θ : ℝ) : EReal) * (-f x')) :=
    ⟨fun h a b ↦ h b a, fun h a b ↦ h b a⟩
  rw [hswap]
  refine imp_congr_right fun hbt ↦ imp_congr_right fun htb ↦ ?_
  have hcoe_bot : ∀ {c : ℝ} {y : EReal}, 0 ≤ c → (c : EReal) * y = ⊥ → y = ⊥ := by
    intro c y hc hy
    have hc' : (0 : EReal) ≤ (c : EReal) := by exact_mod_cast hc
    rcases (EReal.mul_eq_bot _ _).mp hy with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact absurd h' (EReal.coe_ne_bot _)
    · exact h'
    · exact absurd h' (EReal.coe_ne_top _)
    · exact absurd h' (not_lt_of_ge hc')
  have hcoe_top : ∀ {c : ℝ} {y : EReal}, 0 ≤ c → (c : EReal) * y = ⊤ → y = ⊤ := by
    intro c y hc hy
    have hc' : (0 : EReal) ≤ (c : EReal) := by exact_mod_cast hc
    rcases (EReal.mul_eq_top _ _).mp hy with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩
    · exact absurd h' (EReal.coe_ne_bot _)
    · exact absurd h' (not_lt_of_ge hc')
    · exact absurd h' (EReal.coe_ne_top _)
    · exact h'
  have h1' : (θ : EReal) * f x ≠ ⊥ ∨ ((1 - θ : ℝ) : EReal) * f x' ≠ ⊤ := by
    by_cases hx : (θ : EReal) * f x = ⊥
    · right
      intro hx'
      exact hbt ⟨hcoe_bot h0 hx, hcoe_top (sub_nonneg.mpr h1) hx'⟩
    · exact Or.inl hx
  have h2' : (θ : EReal) * f x ≠ ⊤ ∨ ((1 - θ : ℝ) : EReal) * f x' ≠ ⊥ := by
    by_cases hx : (θ : EReal) * f x = ⊤
    · right
      intro hx'
      exact htb ⟨hcoe_top h0 hx, hcoe_bot (sub_nonneg.mpr h1) hx'⟩
    · exact Or.inl hx
  have hmul_neg : ∀ (c : ℝ) (y : EReal), -((c : EReal) * y) = (c : EReal) * (-y) := fun c y ↦ by
    rw [EReal.mul_comm, ← EReal.neg_mul, EReal.mul_comm]
  have hneg_sum :
      -((θ : EReal) * f x + ((1 - θ : ℝ) : EReal) * f x') =
        (θ : EReal) * (-f x) + ((1 - θ : ℝ) : EReal) * (-f x') := by
    rw [EReal.neg_add h1' h2', sub_eq_add_neg, hmul_neg, hmul_neg]
  rw [← hneg_sum]
  exact EReal.neg_le_neg_iff

lemma IsConvexFn.toEConvexFn {f : X → ℝ} (hf : IsConvexFn f) :
    IsEConvexFn (fun x ↦ (f x : EReal)) := by
  intro x x' θ h0 h1 _ _
  have h := hf x x' θ h0 h1
  dsimp only
  norm_cast

lemma IsConcaveFn.toEConcaveFn {f : X → ℝ} (hf : IsConcaveFn f) :
    IsEConcaveFn (fun x ↦ (f x : EReal)) := by
  unfold IsEConcaveFn
  have h : (-fun x ↦ (f x : EReal)) = fun x ↦ ((-f x : ℝ) : EReal) := by
    ext x
    simp
  rw [h]
  exact hf.toEConvexFn

lemma IsEConvexFn.neg {f : X → EReal} (hf : IsEConvexFn f) : IsEConcaveFn (-f) := by
  unfold IsEConcaveFn
  simpa using hf

lemma IsEConcaveFn.neg {f : X → EReal} (hf : IsEConcaveFn f) : IsEConvexFn (-f) := hf

lemma IsEConvexFn.comp_affine {f : Y → EReal} (hf : IsEConvexFn f) {g : X → Y}
    (hg : IsAffineMap ℝ g) : IsEConvexFn (f ∘ g) := by
  intro x x' θ h0 h1 hne1 hne2
  dsimp only [Function.comp_apply]
  rw [hg.map_convexCombPair]
  exact hf (g x) (g x') θ h0 h1 hne1 hne2

lemma IsEConcaveFn.comp_affine {f : Y → EReal} (hf : IsEConcaveFn f) {g : X → Y}
    (hg : IsAffineMap ℝ g) : IsEConcaveFn (f ∘ g) :=
  IsEConvexFn.comp_affine hf hg

private lemma ereal_coe_mul_le_mul {c : ℝ} (hc : 0 ≤ c) {a b : EReal} (hab : a ≤ b) :
    (c : EReal) * a ≤ (c : EReal) * b := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  rcases eq_or_ne a ⊥ with rfl | hna
  · rw [EReal.coe_mul_bot_of_pos hcpos]
    exact bot_le
  rcases eq_or_ne b ⊤ with rfl | hnb
  · rw [EReal.coe_mul_top_of_pos hcpos]
    exact le_top
  have hna' : a ≠ ⊤ := fun h ↦ hnb (top_le_iff.mp (h ▸ hab))
  have hnb' : b ≠ ⊥ := fun h ↦ hna (le_bot_iff.mp (h ▸ hab))
  lift a to ℝ using ⟨hna', hna⟩
  lift b to ℝ using ⟨hnb, hnb'⟩
  have hab' : a ≤ b := by exact_mod_cast hab
  exact_mod_cast mul_le_mul_of_nonneg_left hab' hc

/-- Pointwise supremum of extended-real convex functions taking values in `(-∞, +∞]` is
convex. -/
lemma isEConvexFn_iSup {ι : Sort*} {f : ι → X → EReal} (hf : ∀ i, IsEConvexFn (f i))
    (hnbot : ∀ i x, f i x ≠ ⊥) :
    IsEConvexFn (fun x ↦ ⨆ i, f i x) := by
  intro x x' θ h0 h1 _ _
  refine iSup_le fun i ↦ ?_
  have hfi := hf i x x' θ h0 h1 (by simp [hnbot]) (by simp [hnbot])
  refine hfi.trans (add_le_add ?_ ?_)
  · exact ereal_coe_mul_le_mul h0 (le_iSup (fun j ↦ f j x) i)
  · exact ereal_coe_mul_le_mul (sub_nonneg.mpr h1) (le_iSup (fun j ↦ f j x') i)

/-- Pointwise infimum of extended-real concave functions taking values in `[-∞, +∞)` is
concave. -/
lemma isEConcaveFn_iInf {ι : Sort*} {f : ι → X → EReal} (hf : ∀ i, IsEConcaveFn (f i))
    (hntop : ∀ i x, f i x ≠ ⊤) :
    IsEConcaveFn (fun x ↦ ⨅ i, f i x) := by
  unfold IsEConcaveFn
  have hneg : (-fun x ↦ ⨅ i, f i x) = fun x ↦ ⨆ i, (-f i) x := by
    ext x
    dsimp only [Pi.neg_apply]
    refine le_antisymm ?_ ?_
    · refine EReal.neg_le_neg_iff.mp ?_
      rw [neg_neg]
      refine le_iInf fun i ↦ ?_
      refine EReal.neg_le_neg_iff.mp ?_
      rw [neg_neg]
      exact le_iSup (fun j ↦ -f j x) i
    · refine iSup_le fun i ↦ ?_
      exact EReal.neg_le_neg_iff.mpr (iInf_le (fun j ↦ f j x) i)
  rw [hneg]
  refine isEConvexFn_iSup hf fun i x ↦ ?_
  simp [hntop i x]

private lemma ereal_coe_mul_add_coe_mul (θ a b : ℝ) :
    (θ : EReal) * (a : EReal) + ((1 - θ : ℝ) : EReal) * (b : EReal) =
      ((θ * a + (1 - θ) * b : ℝ) : EReal) := by
  norm_cast

private lemma ereal_le_mul_add_mul_of_forall_lt {a b c : EReal} {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) (hna : a ≠ ⊤) (hnb : b ≠ ⊤)
    (h : ∀ (ra rb : ℝ), a < (ra : EReal) → b < (rb : EReal) →
      c ≤ ((θ * ra + (1 - θ) * rb : ℝ) : EReal)) :
    c ≤ (θ : EReal) * a + ((1 - θ : ℝ) : EReal) * b := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr h1
  by_cases hba : a = ⊥
  · have hmul : (θ : EReal) * a = ⊥ := by
      rw [hba]
      exact EReal.coe_mul_bot_of_pos h0
    rw [hmul, EReal.bot_add]
    refine EReal.le_of_forall_lt_iff_le.mp fun r _ ↦ ?_
    by_cases hbb : b = ⊥
    · have h2' := h ((r - 1) / (2 * θ)) ((r - 1) / (2 * (1 - θ)))
        (by rw [hba]; exact EReal.bot_lt_coe _) (by rw [hbb]; exact EReal.bot_lt_coe _)
      have hcalc2 : θ * ((r - 1) / (2 * θ)) + (1 - θ) * ((r - 1) / (2 * (1 - θ))) ≤ r := by
        have : θ * ((r - 1) / (2 * θ)) + (1 - θ) * ((r - 1) / (2 * (1 - θ))) = r - 1 := by
          field_simp [h0.ne', h1θ.ne']
          ring
        linarith
      exact h2'.trans (by exact_mod_cast hcalc2)
    · lift b to ℝ using ⟨hnb, hbb⟩
      have h'' := h ((r - (1 - θ) * (b + 1)) / θ) (b + 1)
        (by rw [hba]; exact EReal.bot_lt_coe _) (by exact_mod_cast lt_add_one b)
      have hcalc'' : θ * ((r - (1 - θ) * (b + 1)) / θ) + (1 - θ) * (b + 1) ≤ r := by
        have : θ * ((r - (1 - θ) * (b + 1)) / θ) = r - (1 - θ) * (b + 1) :=
          mul_div_cancel₀ _ h0.ne'
        linarith
      exact h''.trans (by exact_mod_cast hcalc'')
  · lift a to ℝ using ⟨hna, hba⟩
    by_cases hbb : b = ⊥
    · have hmul : ((1 - θ : ℝ) : EReal) * b = ⊥ := by
        rw [hbb]
        exact EReal.coe_mul_bot_of_pos h1θ
      have hne_top : (θ : EReal) * (a : EReal) ≠ ⊤ := by
        have : (θ : EReal) * (a : EReal) = ((θ * a : ℝ) : EReal) := by norm_cast
        rw [this]
        exact EReal.coe_ne_top _
      rw [hmul, EReal.add_bot]
      refine EReal.le_of_forall_lt_iff_le.mp fun r _ ↦ ?_
      have h'' := h (a + 1) ((r - θ * (a + 1)) / (1 - θ))
        (by exact_mod_cast lt_add_one a) (by rw [hbb]; exact EReal.bot_lt_coe _)
      have hcalc'' : θ * (a + 1) + (1 - θ) * ((r - θ * (a + 1)) / (1 - θ)) ≤ r := by
        have : (1 - θ) * ((r - θ * (a + 1)) / (1 - θ)) = r - θ * (a + 1) :=
          mul_div_cancel₀ _ h1θ.ne'
        linarith
      exact h''.trans (by exact_mod_cast hcalc'')
    · lift b to ℝ using ⟨hnb, hbb⟩
      rw [ereal_coe_mul_add_coe_mul]
      refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
      have hr' : θ * a + (1 - θ) * b < r := by exact_mod_cast hr
      let ε := (r - (θ * a + (1 - θ) * b)) / 2
      have hε : 0 < ε := half_pos (by linarith)
      have h' := h (a + ε) (b + ε) (by exact_mod_cast lt_add_of_pos_right a hε)
        (by exact_mod_cast lt_add_of_pos_right b hε)
      have hcalc : θ * (a + ε) + (1 - θ) * (b + ε) ≤ r := by
        dsimp [ε]
        linarith
      exact h'.trans (by exact_mod_cast hcalc)

/-- Infimum of a real-valued convex function over fibers of a convex subset `A ⊆ X × Y`
is extended-real convex (Lemma `efr-002A`). -/
theorem isEConvexFn_iInf_fiber {A : Set (X × Y)} (hA : IsConvexSet ℝ A)
    {f : A → ℝ} (hf : @IsConvexFn A (ConvexSpace.subtype A hA) f) :
    IsEConvexFn (fun x ↦ ⨅ (p : {y : Y // (x, y) ∈ A}), (f ⟨(x, p.1), p.2⟩ : EReal)) := by
  intro x x' θ h0 h1 hne1 hne2
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hduple : StdSimplex.duple x x' (le_refl (0 : ℝ)) zero_le_one (zero_add 1) =
        StdSimplex.single x' := by
      ext y
      simp
    have hx0 : convexCombPair (0 : ℝ) 1 (le_refl 0) zero_le_one (zero_add 1) x x' = x' := by
      rw [convexCombPair, hduple, sConvexComb_single]
    simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add]
    refine le_iInf fun p ↦ iInf_le_of_le ⟨p.1, by simp [sub_zero, hx0, p.2]⟩ ?_
    simp [hx0]
  by_cases hθ1 : θ = 1
  · subst hθ1
    have hduple : StdSimplex.duple x x' zero_le_one (le_refl (0 : ℝ)) (add_zero 1) =
        StdSimplex.single x := by
      ext y
      simp
    have hx1 : convexCombPair (1 : ℝ) 0 zero_le_one (le_refl 0) (add_zero 1) x x' = x := by
      rw [convexCombPair, hduple, sConvexComb_single]
    simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero]
    refine le_iInf fun p ↦ iInf_le_of_le ⟨p.1, by simp [sub_self, hx1, p.2]⟩ ?_
    simp [hx1]
  have hθ_pos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
  have hθ_lt1 : θ < 1 := lt_of_le_of_ne h1 hθ1
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  let gx := ⨅ (p : {y : Y // (x, y) ∈ A}), (f ⟨(x, p.1), p.2⟩ : EReal)
  let gx' := ⨅ (p : {y : Y // (x', y) ∈ A}), (f ⟨(x', p.1), p.2⟩ : EReal)
  change _ ≤ (θ : EReal) * gx + ((1 - θ : ℝ) : EReal) * gx'
  by_cases htop : gx = ⊤ ∨ gx' = ⊤
  · rcases htop with htx | htx'
    · have hnb : gx' ≠ ⊥ := fun hbx' ↦ hne2 ⟨htx, hbx'⟩
      have hmul2 : ((1 - θ : ℝ) : EReal) * gx' ≠ ⊥ := by
        intro hbot
        rcases (EReal.mul_eq_bot _ _).mp hbot with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨h1', _⟩
        · exact absurd h1' (EReal.coe_ne_bot _)
        · exact absurd h2' hnb
        · exact absurd h1' (EReal.coe_ne_top _)
        · exact (EReal.coe_pos.mpr h1θ_pos).asymm h1'
      have hmul1 : (θ : EReal) * gx = ⊤ := by
        rw [htx]
        exact EReal.coe_mul_top_of_pos hθ_pos
      rw [hmul1, EReal.top_add_of_ne_bot hmul2]
      exact le_top
    · have hnb : gx ≠ ⊥ := fun hbx ↦ hne1 ⟨hbx, htx'⟩
      have hmul1 : (θ : EReal) * gx ≠ ⊥ := by
        intro hbot
        rcases (EReal.mul_eq_bot _ _).mp hbot with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨h1', _⟩
        · exact absurd h1' (EReal.coe_ne_bot _)
        · exact absurd h2' hnb
        · exact absurd h1' (EReal.coe_ne_top _)
        · exact (EReal.coe_pos.mpr hθ_pos).asymm h1'
      have hmul2 : ((1 - θ : ℝ) : EReal) * gx' = ⊤ := by
        rw [htx']
        exact EReal.coe_mul_top_of_pos h1θ_pos
      rw [hmul2, EReal.add_top_of_ne_bot hmul1]
      exact le_top
  · push Not at htop
    refine ereal_le_mul_add_mul_of_forall_lt hθ_pos hθ_lt1 htop.1 htop.2 fun ra rb hra hrb ↦ ?_
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp hra
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp hrb
    have hp_real : f ⟨(x, p.1), p.2⟩ < ra := by exact_mod_cast hp
    have hq_real : f ⟨(x', q.1), q.2⟩ < rb := by exact_mod_cast hq
    have hmem : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x',
        convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p.1 q.1) ∈ A := by
      have hpair := hA.convexCombPair_mem p.2 q.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
      have heq : convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          (x, p.1) (x', q.1) =
          (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x',
            convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p.1 q.1) := by
        ext <;> simp
      rwa [heq] at hpair
    let r : {y : Y // (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
        (add_sub_cancel θ 1) x x', y) ∈ A} := ⟨_, hmem⟩
    refine (iInf_le _ r).trans ?_
    let instA : ConvexSpace ℝ A := ConvexSpace.subtype A hA
    have hcomb_eq : (⟨(convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
          (add_sub_cancel θ 1) x x', r.1), r.2⟩ : A) =
        @convexCombPair ℝ A _ _ _ instA θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
          (⟨(x, p.1), p.2⟩ : A) (⟨(x', q.1), q.2⟩ : A) := by
      apply Subtype.ext
      apply Prod.ext <;> simp [r]
    rw [hcomb_eq]
    have hconv := hf ⟨(x, p.1), p.2⟩ ⟨(x', q.1), q.2⟩ θ h0 h1
    have hlin : θ * f ⟨(x, p.1), p.2⟩ + (1 - θ) * f ⟨(x', q.1), q.2⟩ ≤
        θ * ra + (1 - θ) * rb := by nlinarith
    exact_mod_cast hconv.trans hlin

private lemma ereal_coe_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {a : EReal} (ha : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊥ := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  intro hbot
  rcases (EReal.mul_eq_bot _ _).mp hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd h1 (EReal.coe_ne_bot _)
  · exact absurd h2 ha
  · exact absurd h1 (EReal.coe_ne_top _)
  · exact (EReal.coe_pos.mpr hcpos).asymm h1

/-- An extended-real function `f : X → EReal` taking values in `(-∞, +∞]` is convex if and
only if its effective domain `{x : X | f x ≠ ⊤}` is convex and `f` satisfies real Jensen's
inequality on its effective domain (Remark `efr-002Q`). -/
theorem isEConvexFn_iff_convex_dom (f : X → EReal) (hbot : ∀ x, f x ≠ ⊥) :
    IsEConvexFn f ↔
      IsConvexSet ℝ {x : X | f x ≠ ⊤} ∧
        ∀ (x x' : X), f x ≠ ⊤ → f x' ≠ ⊤ → ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
          f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
            ((θ * (f x).toReal + (1 - θ) * (f x').toReal : ℝ) : EReal) := by
  constructor
  · intro hf
    have hineq : ∀ (x x' : X), f x ≠ ⊤ → f x' ≠ ⊤ →
        ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
        f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
          ((θ * (f x).toReal + (1 - θ) * (f x').toReal : ℝ) : EReal) := by
      intro x x' hx hx' θ h0 h1
      have h := hf x x' θ h0 h1 (by simp [hbot]) (by simp [hbot])
      rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hx' (hbot x'),
        ereal_coe_mul_add_coe_mul] at h
      exact h
    refine ⟨IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx x' hx' ↦ ?_, hineq⟩
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (hineq x x' hx hx' a ha ha1)
  · rintro ⟨_, hineq⟩ x x' θ h0 h1 _ _
    by_cases hx : f x = ⊤
    · by_cases hθ0 : θ = 0
      · subst hθ0
        have hx0 : convexCombPair (0 : ℝ) (1 - 0) h0 (sub_nonneg.mpr h1)
            (add_sub_cancel 0 1) x x' = x' := by
          simp
        rw [hx0]
        simp
      · have hθ_pos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
        have hmul1 : (θ : EReal) * f x = ⊤ := by
          rw [hx]
          exact EReal.coe_mul_top_of_pos hθ_pos
        have hmul2 : ((1 - θ : ℝ) : EReal) * f x' ≠ ⊥ :=
          ereal_coe_mul_ne_bot (sub_nonneg.mpr h1) (hbot x')
        rw [hmul1, EReal.top_add_of_ne_bot hmul2]
        exact le_top
    · by_cases hx' : f x' = ⊤
      · by_cases hθ1 : θ = 1
        · subst hθ1
          have hx1 : convexCombPair (1 : ℝ) (1 - 1) h0 (sub_nonneg.mpr h1)
              (add_sub_cancel 1 1) x x' = x := by
            simp
          rw [hx1]
          simp
        · have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne h1 hθ1)
          have hmul2 : ((1 - θ : ℝ) : EReal) * f x' = ⊤ := by
            rw [hx']
            exact EReal.coe_mul_top_of_pos h1θ_pos
          have hmul1 : (θ : EReal) * f x ≠ ⊥ := ereal_coe_mul_ne_bot h0 (hbot x)
          rw [hmul2, EReal.add_top_of_ne_bot hmul1]
          exact le_top
      · have h := hineq x x' hx hx' θ h0 h1
        rwa [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hx' (hbot x'),
          ereal_coe_mul_add_coe_mul]

/-- An extended-real function `f : X → EReal` taking values in `(-∞, +∞]` is convex if and
only if its effective domain `D = {x : X | f x ≠ ⊤}` is a convex subset of `X` and its
restriction to `D` is a real-valued convex function (`IsConvexFn`) (Remark `efr-002Q`). -/
theorem isEConvexFn_iff_isConvexFn_subtype (f : X → EReal) (hbot : ∀ x, f x ≠ ⊥) :
    IsEConvexFn f ↔
      ∃ hdom : IsConvexSet ℝ {x : X | f x ≠ ⊤},
        @IsConvexFn {x : X // f x ≠ ⊤} (ConvexSpace.subtype {x : X | f x ≠ ⊤} hdom)
          (fun x ↦ (f x.1).toReal) := by
  rw [isEConvexFn_iff_convex_dom f hbot]
  constructor
  · rintro ⟨hdom, hineq⟩
    refine ⟨hdom, ?_⟩
    let _ : ConvexSpace ℝ {x : X // f x ≠ ⊤} := ConvexSpace.subtype {x : X | f x ≠ ⊤} hdom
    intro x x' θ h0 h1
    have hval := isAffineMap_subtypeVal {x : X | f x ≠ ⊤} hdom
    have hcomb :
        (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x').1 =
          convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x.1 x'.1 :=
      hval.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x'
    have hle := hineq x.1 x'.1 x.2 x'.2 θ h0 h1
    rw [← hcomb] at hle
    have hmem : f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
        (add_sub_cancel θ 1) x x').1 ≠ ⊤ :=
      (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x').2
    rw [← EReal.coe_toReal hmem (hbot _)] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · rintro ⟨hdom, hconv⟩
    refine ⟨hdom, fun x x' hx hx' θ h0 h1 ↦ ?_⟩
    let _ : ConvexSpace ℝ {x : X // f x ≠ ⊤} := ConvexSpace.subtype {x : X | f x ≠ ⊤} hdom
    have hval := isAffineMap_subtypeVal {x : X | f x ≠ ⊤} hdom
    let z : {x : X // f x ≠ ⊤} :=
      convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) ⟨x, hx⟩ ⟨x', hx'⟩
    have hz : z.1 =
        convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x' :=
      hval.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) ⟨x, hx⟩ ⟨x', hx'⟩
    have hle := hconv ⟨x, hx⟩ ⟨x', hx'⟩ θ h0 h1
    change (f z.1).toReal ≤ θ * (f x).toReal + (1 - θ) * (f x').toReal at hle
    have hmem : f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1)
        (add_sub_cancel θ 1) x x') ≠ ⊤ := hz ▸ z.2
    rw [hz] at hle
    rw [← EReal.coe_toReal hmem (hbot _)]
    exact EReal.coe_le_coe_iff.mpr hle

/-- An extended-real function `f : V → EReal` taking values in `(-∞, +∞]` is convex if and
only if its epigraph `{(x, μ) : V × ℝ | f x ≤ μ}` is a convex subset of `V × ℝ`
(Remark `efr-002Q`). -/
theorem isEConvexFn_iff_convex_epigraph {V : Type*} [AddCommGroup V] [Module ℝ V]
    [ConvexSpace ℝ V] [IsModuleConvexSpace ℝ V] (f : V → EReal) (hbot : ∀ x, f x ≠ ⊥) :
    IsEConvexFn f ↔ Convex ℝ {p : V × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [isEConvexFn_iff_convex_dom f hbot]
  constructor
  · rintro ⟨_, hineq⟩ p hp q hq a b ha hb hab
    have hp' : f p.1 ≤ (p.2 : EReal) := hp
    have hq' : f q.1 ≤ (q.2 : EReal) := hq
    have hp_top : f p.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp'
    have hq_top : f q.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq'
    have hp_real : (f p.1).toReal ≤ p.2 := by
      rw [← EReal.coe_toReal hp_top (hbot p.1)] at hp'
      exact EReal.coe_le_coe_iff.mp hp'
    have hq_real : (f q.1).toReal ≤ q.2 := by
      rw [← EReal.coe_toReal hq_top (hbot q.1)] at hq'
      exact EReal.coe_le_coe_iff.mp hq'
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    have hle := hineq p.1 q.1 hp_top hq_top a ha ha1
    rw [convexCombPair_eq_sum] at hle
    have hcomb_fst : (a • p + (1 - a) • q).1 = a • p.1 + (1 - a) • q.1 := rfl
    have hcomb_snd : (a • p + (1 - a) • q).2 = a * p.2 + (1 - a) * q.2 := rfl
    change f (a • p + (1 - a) • q).1 ≤ ((a • p + (1 - a) • q).2 : EReal)
    rw [hcomb_fst, hcomb_snd]
    refine hle.trans ?_
    exact_mod_cast add_le_add (mul_le_mul_of_nonneg_left hp_real ha)
      (mul_le_mul_of_nonneg_left hq_real (sub_nonneg.mpr ha1))
  · intro hepi
    have hineq : ∀ (x x' : V), f x ≠ ⊤ → f x' ≠ ⊤ →
        ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
        f (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) x x') ≤
          ((θ * (f x).toReal + (1 - θ) * (f x').toReal : ℝ) : EReal) := by
      intro x x' hx hx' θ h0 h1
      have hp : (x, (f x).toReal) ∈ {p : V × ℝ | f p.1 ≤ (p.2 : EReal)} :=
        (EReal.coe_toReal hx (hbot x)).ge
      have hq : (x', (f x').toReal) ∈ {p : V × ℝ | f p.1 ≤ (p.2 : EReal)} :=
        (EReal.coe_toReal hx' (hbot x')).ge
      have hmem := hepi hp hq h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
      rw [convexCombPair_eq_sum]
      exact hmem
    refine ⟨IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx x' hx' ↦ ?_, hineq⟩
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (hineq x x' hx hx' a ha ha1)

end ConvexFunctions

section TopologicalConvexSpace

/-- A *topological convex space* is a convex space `X` equipped with a topology such that
every affine map `Δⁿ → X` (for all `n : ℕ`) is continuous (Definition `efr-002U`). -/
class TopConvexSpace (X : Type*) [TopologicalSpace X] [ConvexSpace ℝ X] : Prop where
  continuous_affine_simplex :
    ∀ (n : ℕ) (f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) X), Continuous f

/-- Every standard simplex `StdSimplex ℝ ι` is a topological convex space. -/
instance instTopConvexSpaceStdSimplex (ι : Type*) : TopConvexSpace (StdSimplex ℝ ι) where
  continuous_affine_simplex n f := by
    obtain ⟨g, rfl⟩ := StdSimplex.affineMapMk_surjective f
    classical
    let s : Finset ι := Finset.univ.biUnion (fun k ↦ (g k).weights.support)
    let g' : Fin (n + 1) → StdSimplex ℝ s := fun k ↦
      { weights := (g k).weights.subtypeDomain (· ∈ s)
        nonneg := fun x ↦ (g k).nonneg x.1
        total := by
          have hsub : (g k).weights.support ⊆ s :=
            Finset.subset_biUnion_of_mem (fun j ↦ (g j).weights.support) (Finset.mem_univ k)
          have hsum := Finsupp.sum_subtypeDomain_index (p := (· ∈ s))
            (v := (g k).weights) (h := fun _ r ↦ r) (fun x hx ↦ hsub hx)
          rw [hsum, (g k).total] }
    have hfac_map : StdSimplex.affineMapMk (R := ℝ) g =
        (StdSimplex.affineMap (R := ℝ) (Subtype.val : s → ι)).comp
          (StdSimplex.affineMapMk (R := ℝ) g') := by
      refine StdSimplex.affineMap_ext fun k ↦ ?_
      simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
        StdSimplex.affineMapMk_single, StdSimplex.coe_affineMap]
      ext i
      by_cases hi : i ∈ s
      · let i' : s := ⟨i, hi⟩
        change (g k).weights i'.1 = (Finsupp.mapDomain Subtype.val (g' k).weights) i'.1
        rw [Finsupp.mapDomain_apply,
          Finsupp.sum_eq_single i' (fun a _ ha ↦ by simp [Subtype.coe_ne_coe.mpr ha]) (by simp)]
        simp [g', i']
      · have hnot : i ∉ Set.range (Subtype.val : s → ι) := by simpa using hi
        rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range _ _ hnot]
        by_contra hne
        exact hi (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finsupp.mem_support_iff.mpr hne⟩)
    have hfac : (StdSimplex.affineMapMk (R := ℝ) g :
        StdSimplex ℝ (Fin (n + 1)) → StdSimplex ℝ ι) =
        StdSimplex.map Subtype.val ∘ StdSimplex.affineMapMk (R := ℝ) g' :=
      congr_arg DFunLike.coe hfac_map
    rw [hfac]
    refine (StdSimplex.continuous_map ℝ (Subtype.val : s → ι)).comp ?_
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ s).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hcoord : (fun (w : StdSimplex ℝ (Fin (n + 1))) ↦
        (StdSimplex.affineMapMk (R := ℝ) g' w).weights i) =
        fun w ↦ ∑ k : Fin (n + 1), w.weights k * (g' k).weights i := by
      ext w
      rw [StdSimplex.affineMapMk_apply, iConvexComb, StdSimplex.weights_sConvexComb]
      simp [Finsupp.sum_mapDomain_index, add_smul, Finsupp.sum_fintype]
    change Continuous fun w : StdSimplex ℝ (Fin (n + 1)) ↦
      (StdSimplex.affineMapMk (R := ℝ) g' w).weights i
    rw [hcoord]
    fun_prop

section
universe u

/-- A singleton `PUnit.{u + 1}` carries a canonical convex space and topological convex space
structure. -/
scoped instance instConvexSpacePUnit : ConvexSpace ℝ PUnit.{u + 1} where
  sConvexComb _ := PUnit.unit
  sConvexComb_single _ := rfl
  assoc _ := rfl

scoped instance instTopConvexSpacePUnit : TopConvexSpace PUnit.{u + 1} where
  continuous_affine_simplex _ _ := continuous_of_const fun _ _ ↦ rfl

end

/-- Every convex subset of a real topological vector space is a convex space and topological
convex space. -/
@[instance_reducible]
noncomputable def convexSpaceOfConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexSpace ℝ s :=
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  ConvexSpace.subtype s (IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx y hy ↦ by
    rw [convexCombPair_eq_sum]
    exact hs hx hy ha hb hab)

lemma topConvexSpaceOfConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {s : Set E} (hs : Convex ℝ s) :
    @TopConvexSpace s _ (convexSpaceOfConvex hs) := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  let _ : ConvexSpace ℝ s := convexSpaceOfConvex hs
  refine ⟨fun n f ↦ ?_⟩
  have hval : IsAffineMap ℝ ((↑) : s → E) := isAffineMap_subtypeVal s
    (IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx y hy ↦ by
      rw [convexCombPair_eq_sum]
      exact hs hx hy ha hb hab)
  have hcomp : Continuous (((↑) : s → E) ∘ f) :=
    StdSimplex.continuous_of_isAffineMap _ (hval.comp f.isAffineMap)
  exact hcomp.subtype_mk _

lemma topConvexSpaceOfModule (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    @TopConvexSpace E _ ConvexSpace.ofModule := by
  let _ : ConvexSpace ℝ E := ConvexSpace.ofModule
  exact ⟨fun _ f ↦ StdSimplex.continuous_of_affineMap f⟩

/-- Scoped real convex space structure on the unit interval `I = [0, 1]`. -/
noncomputable scoped instance instConvexSpaceUnitInterval : ConvexSpace ℝ unitInterval :=
  convexSpaceOfConvex (convex_Icc (0 : ℝ) 1)

scoped instance instTopConvexSpaceUnitInterval : TopConvexSpace unitInterval :=
  topConvexSpaceOfConvex (convex_Icc (0 : ℝ) 1)

/-- The Cartesian product of two topological convex spaces is a topological convex space. -/
instance instTopConvexSpaceProd {X Y : Type*} [TopologicalSpace X] [ConvexSpace ℝ X]
    [TopConvexSpace X] [TopologicalSpace Y] [ConvexSpace ℝ Y] [TopConvexSpace Y] :
    TopConvexSpace (X × Y) where
  continuous_affine_simplex n f := by
    have h1 : Continuous (Prod.fst ∘ f) :=
      TopConvexSpace.continuous_affine_simplex n ⟨Prod.fst ∘ f, f.isAffineMap.fst⟩
    have h2 : Continuous (Prod.snd ∘ f) :=
      TopConvexSpace.continuous_affine_simplex n ⟨Prod.snd ∘ f, f.isAffineMap.snd⟩
    exact h1.prodMk h2

/-- Mathlib's homeomorphism `StdSimplex.homeomorphI : Δ¹ ≃ₜ [0, 1]` is an affine map
(Definition `efr-002S`). -/
theorem isAffineMap_homeomorphI :
    IsAffineMap ℝ (StdSimplex.homeomorphI : StdSimplex ℝ (Fin 2) → unitInterval) := by
  refine ⟨fun w ↦ ?_⟩
  apply Subtype.ext
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have hL : (StdSimplex.homeomorphI w.sConvexComb : ℝ) =
      w.weights.sum fun d r ↦ r * d.weights 1 := by
    rw [StdSimplex.homeomorphI_apply_coe, StdSimplex.weights_sConvexComb]
    simp [Finsupp.sum_apply, smul_eq_mul]
  have hIcc : IsConvexSet ℝ (Set.Icc (0 : ℝ) 1) :=
    IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx y hy ↦ by
      rw [convexCombPair_eq_sum]
      exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hR : ((w.map StdSimplex.homeomorphI).sConvexComb : ℝ) =
      w.weights.sum fun d r ↦ r * d.weights 1 := by
    rw [subtypeVal_sConvexComb (Set.Icc (0 : ℝ) 1) hIcc (w.map StdSimplex.homeomorphI),
      iConvexComb_map, iConvexComb_eq_sum]
    simp [smul_eq_mul, StdSimplex.homeomorphI_apply_coe]
  exact hL.trans hR.symm

/-- The inverse homeomorphism `StdSimplex.homeomorphI.symm : [0, 1] ≃ₜ Δ¹` is an affine map
(Definition `efr-002S`). -/
theorem isAffineMap_homeomorphI_symm :
    IsAffineMap ℝ (StdSimplex.homeomorphI.symm : unitInterval → StdSimplex ℝ (Fin 2)) := by
  refine ⟨fun s ↦ ?_⟩
  apply StdSimplex.homeomorphI.injective
  rw [StdSimplex.homeomorphI.apply_symm_apply, isAffineMap_homeomorphI.map_sConvexComb,
    ← StdSimplex.map_comp, Homeomorph.self_comp_symm, StdSimplex.map_id]

/-- Non-degenerate witness showing that `ℝ` equipped with `ConvexSpace.ofModule` is a
topological convex space supporting strictly non-constant real and extended-real convex functions
such as `x ↦ x ^ 2`. -/
theorem convexSpaces_nondegenerate_witness :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    TopConvexSpace ℝ ∧
      IsConvexFn (fun x : ℝ ↦ x ^ 2) ∧
      IsEConvexFn (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) ∧
      (0 : ℝ) ^ 2 < (1 : ℝ) ^ 2 := by
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have hconv : IsConvexFn (fun x : ℝ ↦ x ^ 2) := by
    intro x x' θ h0 h1
    rw [convexCombPair_eq_sum]
    have hsq : 0 ≤ θ * (1 - θ) * (x - x') ^ 2 := by positivity
    simp only [smul_eq_mul]
    linarith
  exact ⟨topConvexSpaceOfModule ℝ, hconv, hconv.toEConvexFn, by norm_num⟩

end TopologicalConvexSpace

end Papers.arxiv_2603_09429

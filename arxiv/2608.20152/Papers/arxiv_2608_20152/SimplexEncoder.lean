module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.QBinomialInversion
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProductMeasure

/-!
# The Generalized Random Access Problem: Simplex Encoders in Arbitrary Dimension

Formalizes under standard Lean axioms Section 6 of Gruica, Petrillo, and Zullo,
"The Generalized Random Access Problem for Linear Codes" (`arXiv:2608.20152v1`).

## Main declarations

- **Projective system and generator matrix** (Section 6):
  `simplexProjSystem`, `simplexGeneratorMatrix`, `card_projectivization_fin_fun`,
  `rank_simplexGeneratorMatrix`, `betaSimplex`, `betaSimplex_eq_sum`, `coordSubspace`,
  `finrank_coordSubspace`.
- **Subset counts and triple-sum expectation formula** (Section 6):
  `alphaCount_simplexGeneratorMatrix`, `simplexExpectedValue`,
  `expectedRecoveryTime_simplexGeneratorMatrix`, `maxExpectedRecoveryTime_simplexGeneratorMatrix`,
  `avgExpectedRecoveryTime_simplexGeneratorMatrix`.
- **State recursion, extremal cases, and small-parameter evaluations** (Section 6):
  `simplexRemainingTimeENat`, `simplexRemainingExpectedTimeAt`, `simplexStateExpectation`,
  `simplexStateExpectation_eq_zero_of_le`, `simplexStateExpectation_rec`,
  `expectedRecoveryTime_simplexGeneratorMatrix_eq_stateExpectation`,
  `expectedRecoveryTime_simplexGeneratorMatrix_singleton`, `simplexExpectedValue_one`,
  `expectedRecoveryTime_simplexGeneratorMatrix_univ_eq_sum_qBinom`,
  `expectedRecoveryTime_simplexGeneratorMatrix_univ`,
  `simplexExpectedValue_three_two_eq`, `simplexExpectedValue_three_three_eq`,
  `simplexExpectedValue_two_three_one`, `simplexExpectedValue_two_three_two`,
  `simplexExpectedValue_two_three_three`, `simplexExpectedValue_three_three_one`,
  `simplexExpectedValue_three_three_two`, and `simplexExpectedValue_three_three_three`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 6: `simplexProjSystem`, `simplexGeneratorMatrix`,
    `betaSimplex`, `betaSimplex_eq_sum`,
    `alphaCount_simplexGeneratorMatrix`,
    `simplexExpectedValue`, `expectedRecoveryTime_simplexGeneratorMatrix`,
    `simplexStateExpectation_rec`, extreme-case formulas,
    and small-parameter evaluations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Projectivization

/-! ### Section 6: Simplex Encoders in Arbitrary Dimension -/

section SimplexGeneral

/-- The projective system of the `q`-ary simplex encoder in dimension `k`, enumerating all
points of `Projectivization F (Fin k → F)`. -/
noncomputable def simplexProjSystem (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Fin (Fintype.card (Projectivization F (Fin k → F))) → Projectivization F (Fin k → F) :=
  (Fintype.equivFin (Projectivization F (Fin k → F))).symm

/-- Definitional unfolding of `simplexProjSystem`. -/
theorem simplexProjSystem_def (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    simplexProjSystem F k = (Fintype.equivFin (Projectivization F (Fin k → F))).symm := rfl

/-- `simplexProjSystem F k` is bijective. -/
theorem simplexProjSystem_bijective (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Function.Bijective (simplexProjSystem F k) := by
  rw [simplexProjSystem_def]
  exact (Fintype.equivFin (Projectivization F (Fin k → F))).symm.bijective

/-- The range of `simplexProjSystem F k` is `Set.univ`. -/
theorem range_simplexProjSystem (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Set.range (simplexProjSystem F k) = Set.univ :=
  (simplexProjSystem_bijective F k).surjective.range_eq

/-- A generator matrix of the `q`-ary simplex encoder of dimension `k`. -/
noncomputable def simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Matrix (Fin k) (Fin (Fintype.card (Projectivization F (Fin k → F)))) F :=
  generatorMatrixOfProjSystem (simplexProjSystem F k)

/-- Definitional unfolding of `simplexGeneratorMatrix`. -/
theorem simplexGeneratorMatrix_def (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    simplexGeneratorMatrix F k = generatorMatrixOfProjSystem (simplexProjSystem F k) := rfl

/-- Cardinality of `Projectivization F (Fin k → F)` equals `qBinom (Fintype.card F) k 1`. -/
theorem card_projectivization_fin_fun (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Fintype.card (Projectivization F (Fin k → F)) = qBinom (Fintype.card F) k 1 := by
  rw [Projectivization.card_projectivization_eq_qBinom, Module.finrank_fin_fun]

/-- The simplex generator matrix `simplexGeneratorMatrix F k` has rank `k`. -/
theorem rank_simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (simplexGeneratorMatrix F k).rank = k := by
  rw [simplexGeneratorMatrix_def]
  apply rank_generatorMatrixOfProjSystem_of_span_eq_top
  rw [range_simplexProjSystem, Projectivization.Subspace.span_univ]

/-- The number `β_q(r, s)` of `s`-subsets of `ℙ F (Fin r → F)` spanning the whole space. -/
noncomputable def betaSimplex (F : Type*) [Field F] [Fintype F] (r s : ℕ) : ℕ :=
  Projectivization.spanningSubsetCount F (Fin r → F) s

/-- Definitional unfolding of `betaSimplex`. -/
theorem betaSimplex_def (F : Type*) [Field F] [Fintype F] (r s : ℕ) :
    betaSimplex F r s = Projectivization.spanningSubsetCount F (Fin r → F) s := rfl

/-- Alternating `q`-binomial formula for `betaSimplex F r s`. -/
theorem betaSimplex_eq_sum (F : Type*) [Field F] [Fintype F] (r s : ℕ) :
    ((betaSimplex F r s : ℕ) : ℤ) =
      ∑ t ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - t) * (Fintype.card F : ℤ) ^ ((r - t).choose 2) *
          (qBinom (Fintype.card F) r t : ℤ) * ((qBinom (Fintype.card F) t 1).choose s : ℤ) := by
  rw [betaSimplex_def, Projectivization.spanningSubsetCount_eq_sum, Module.finrank_fin_fun]

/-- The coordinate subspace `U_I = span {e_i : i ∈ I}` of `Fin k → F`. -/
def coordSubspace (F : Type*) [Field F] {k : ℕ} (I : Finset (Fin k)) :
    Submodule F (Fin k → F) :=
  Submodule.span F ((fun i : Fin k ↦ Pi.single i (1 : F)) '' (I : Set (Fin k)))

/-- Definitional unfolding of `coordSubspace`. -/
theorem coordSubspace_def (F : Type*) [Field F] {k : ℕ} (I : Finset (Fin k)) :
    coordSubspace F I =
      Submodule.span F ((fun i : Fin k ↦ Pi.single i (1 : F)) '' (I : Set (Fin k))) := rfl

/-- The dimension of `coordSubspace F I` equals `I.card`. -/
theorem finrank_coordSubspace (F : Type*) [Field F] {k : ℕ} (I : Finset (Fin k)) :
    Module.finrank F (coordSubspace F I) = I.card := by
  rw [coordSubspace_def]
  have hrng : Set.range (fun x : I ↦ (Pi.single x.1 (1 : F) : Fin k → F)) =
      (fun i : Fin k ↦ Pi.single i (1 : F)) '' (I : Set (Fin k)) := by
    ext v; simp
  have hli : LinearIndependent F (fun x : I ↦ (Pi.single x.1 (1 : F) : Fin k → F)) :=
    (Pi.linearIndependent_single_one (Fin k) F).comp Subtype.val Subtype.val_injective
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  change Fintype.card ↥I = Module.finrank F ↥(Submodule.span F
    (Set.range fun x : I ↦ (Pi.single x.1 (1 : F) : Fin k → F))) at hcard
  rw [← hrng, ← hcard, Fintype.card_coe]

private lemma submodule_map_projectivization_map {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (g : V →ₗ[F] W) (hg : Function.Injective g)
    (p : Projectivization F V) :
    (Projectivization.map g hg p).submodule = p.submodule.map g := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
    Submodule.map_span, Set.image_singleton]

private lemma card_finset_span_submodule_eq (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (W : Submodule F (Fin k → F)) (s : ℕ)
    [DecidablePred fun T : Finset (Projectivization F (Fin k → F)) ↦
      T.card = s ∧ (Projectivization.Subspace.span (T : Set _)).submodule = W] :
    (Finset.univ.filter (fun T : Finset (Projectivization F (Fin k → F)) ↦
      T.card = s ∧ (Projectivization.Subspace.span (T : Set _)).submodule = W)).card =
      betaSimplex F (Module.finrank F W) s := by
  classical
  rw [Finset.filter_congr_decidable, betaSimplex_def, Projectivization.spanningSubsetCount_def]
  set r : ℕ := Module.finrank F W
  let φ : W ≃ₗ[F] (Fin r → F) :=
    LinearEquiv.ofFinrankEq W (Fin r → F) (Module.finrank_fin_fun F).symm
  let g : (Fin r → F) →ₗ[F] (Fin k → F) := W.subtype.comp φ.symm.toLinearMap
  have hg : Function.Injective g := W.injective_subtype.comp φ.symm.injective
  let f : Projectivization F (Fin r → F) → Projectivization F (Fin k → F) :=
    Projectivization.map g hg
  have hf : Function.Injective f := Projectivization.map_injective g hg
  have hspan_map : ∀ S' : Finset (Projectivization F (Fin r → F)),
      (Projectivization.Subspace.span ((S'.image f : Finset _) : Set _)).submodule =
        (Projectivization.Subspace.span (S' : Set _)).submodule.map g := by
    intro S'
    rw [Finset.coe_image, Projectivization.Subspace.submodule_span,
      Projectivization.Subspace.submodule_span, iSup_image]
    dsimp [f]
    simp_rw [submodule_map_projectivization_map g hg]
    simp_rw [← Submodule.map_iSup]
  have htop_map : (⊤ : Submodule F (Fin r → F)).map g = W := by
    dsimp [g]
    rw [Submodule.map_comp, Submodule.map_top, LinearEquiv.range, Submodule.map_subtype_top]
  have hiff_top : ∀ S' : Finset (Projectivization F (Fin r → F)),
      (Projectivization.Subspace.span ((S'.image f : Finset _) : Set _)).submodule = W ↔
        Projectivization.Subspace.span (S' : Set _) =
          (⊤ : Projectivization.Subspace F (Fin r → F)) := by
    intro S'
    rw [hspan_map, ← htop_map, (Submodule.map_injective_of_injective hg).eq_iff,
      ← (Projectivization.Subspace.submodule.map_top :
        (⊤ : Projectivization.Subspace F (Fin r → F)).submodule = ⊤),
      Projectivization.Subspace.submodule.injective.eq_iff]
  refine (Finset.card_bij (fun (S' : Finset (Projectivization F (Fin r → F))) _ ↦ S'.image f)
    ?_ ?_ ?_).symm
  · intro S' hS'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
    exact ⟨(Finset.card_image_of_injective S' hf).trans hS'.1, (hiff_top S').mpr hS'.2⟩
  · intro S₁ _ S₂ _ h
    exact Finset.image_injective hf h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hmemW : ∀ q ∈ T, ∃ p : Projectivization F (Fin r → F), f p = q := by
      intro q hq
      have hqsub : q.submodule ≤ W := by
        rw [← hT.2, Projectivization.Subspace.submodule_span]
        exact le_iSup₂ (f := fun x (_ : x ∈ (T : Set _)) ↦ x.submodule) q hq
      induction q using Projectivization.ind with | h v hv =>
      have hvW : v ∈ W := hqsub (by
        rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v)
      let u : Fin r → F := φ ⟨v, hvW⟩
      have hgu : g u = v := by simp [g, u]
      have hu : u ≠ 0 := by intro hu0; rw [hu0, map_zero] at hgu; exact hv hgu.symm
      exact ⟨Projectivization.mk F u hu, by dsimp [f]; rw [Projectivization.map_mk]; simp_rw [hgu]⟩
    choose p hp using hmemW
    let S' : Finset (Projectivization F (Fin r → F)) := T.attach.image (fun q ↦ p q.1 q.2)
    have hS'img : S'.image f = T := by
      ext q
      simp only [S', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩; rw [hp q' hq']; exact hq'
      · intro hq; exact ⟨p q hq, ⟨q, hq, rfl⟩, hp q hq⟩
    refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hS'img⟩
    · rw [← Finset.card_image_of_injective S' hf, hS'img]; exact hT.1
    · rw [← hiff_top S', hS'img]; exact hT.2

/-- Combinatorial formula for `alphaCount (simplexGeneratorMatrix F k) I s`. -/
theorem alphaCount_simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    (k : ℕ) (I : Finset (Fin k)) {m : ℕ} (hI : I.card = m) (s : ℕ) :
    alphaCount (simplexGeneratorMatrix F k) I s =
      ∑ r ∈ Finset.Icc m k, qBinom (Fintype.card F) (k - m) (r - m) * betaSimplex F r s := by
  classical
  rw [simplexGeneratorMatrix_def, ← projAlphaCount_eq_alphaCount, projAlphaCount_def]
  let e := Fintype.equivFin (Projectivization F (Fin k → F))
  let Tfam : Finset (Finset (Projectivization F (Fin k → F))) :=
    (Finset.univ : Finset (Projectivization F (Fin k → F))).powersetCard s |>.filter
      fun T ↦ coordSubspace F I ≤ (Projectivization.Subspace.span (T : Set _)).submodule
  have hrec_iff : ∀ T : Finset (Projectivization F (Fin k → F)),
      (∀ i ∈ I, fundamentalPoint (F := F) i ∈ Projectivization.Subspace.span (T : Set _)) ↔
        coordSubspace F I ≤ (Projectivization.Subspace.span (T : Set _)).submodule := by
    intro T
    rw [coordSubspace_def, Submodule.span_le, Set.image_subset_iff]
    refine forall₂_congr fun i _ ↦ ?_
    rw [fundamentalPoint_def, ← Projectivization.Subspace.mem_submodule_iff]; rfl
  have hbij :
      (((Finset.univ : Finset (Fin (Fintype.card (Projectivization F (Fin k → F))))).powersetCard
        s).filter fun S ↦ IsProjRecoveringSet (simplexProjSystem F k) I S).card =
        Tfam.card := by
    refine Finset.card_bij (fun S _ ↦ S.image e.symm) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard, isProjRecoveringSet_iff_mem_span] at hS
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, (Finset.card_image_of_injective S e.symm.injective).trans
        hS.1.2⟩, (hrec_iff _).mp ?_⟩
      intro i hi
      rw [Finset.coe_image]
      exact hS.2 i hi
    · intro S₁ _ S₂ _ h
      exact Finset.image_injective e.symm.injective h
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.image e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_image_of_injective T e.injective).trans hT.1.2⟩, ?_⟩,
        ?_⟩
      · rw [isProjRecoveringSet_iff_mem_span]
        have himg : (simplexProjSystem F k) '' ((T.image e : Finset _) : Set _) =
            (T : Set _) := by
          ext p; simp [e, simplexProjSystem_def]
        rw [himg]
        exact (hrec_iff T).mpr hT.2
      · rw [Finset.image_image]
        simp
  rw [hbij]
  let Wfam : Finset (Submodule F (Fin k → F)) :=
    Finset.univ.filter (fun W : Submodule F (Fin k → F) ↦ coordSubspace F I ≤ W)
  have hfib1 : Tfam.card = ∑ W ∈ Wfam,
      (Finset.univ.filter (fun T : Finset (Projectivization F (Fin k → F)) ↦
        T.card = s ∧ (Projectivization.Subspace.span (T : Set _)).submodule = W)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun T : Finset (Projectivization F (Fin k → F)) ↦
        (Projectivization.Subspace.span (T : Set _)).submodule)
      (t := Wfam) (fun T hT ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩))]
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hUW : coordSubspace F I ≤ W := (Finset.mem_filter.mp hW).2
    congr 1; ext T
    dsimp only [Tfam]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hmem, _⟩, hspan⟩ ↦ ⟨(Finset.mem_powersetCard.mp hmem).2, hspan⟩,
      fun ⟨hcard, hspan⟩ ↦ ⟨⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        hspan ▸ hUW⟩, hspan⟩⟩
  rw [hfib1]
  simp_rw [card_finset_span_submodule_eq F _ s]
  have hfib2 := Finset.sum_fiberwise_of_maps_to
    (s := Wfam) (t := Finset.Icc m k)
    (g := fun W : Submodule F (Fin k → F) ↦ Module.finrank F ↥W)
    (f := fun W : Submodule F (Fin k → F) ↦ betaSimplex F (Module.finrank F ↥W) s)
    (fun W hW ↦ by
      have hUW : coordSubspace F I ≤ W := (Finset.mem_filter.mp (Finset.mem_coe.mp hW)).2
      have h1 : m ≤ Module.finrank F ↥W := by
        rw [← hI, ← finrank_coordSubspace F I]; exact Submodule.finrank_mono hUW
      have h2 : Module.finrank F ↥W ≤ k :=
        (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun F)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩))
  rw [← hfib2]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hcongr : ∑ W ∈ Wfam.filter (fun W : Submodule F (Fin k → F) ↦ Module.finrank F ↥W = r),
      betaSimplex F (Module.finrank F ↥W) s =
      ∑ _W ∈ Wfam.filter (fun W : Submodule F (Fin k → F) ↦ Module.finrank F ↥W = r),
        betaSimplex F r s :=
    Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  refine congrArg (· * betaSimplex F r s) ?_
  have hfilt : Wfam.filter (fun W : Submodule F (Fin k → F) ↦ Module.finrank F ↥W = r) =
      Finset.univ.filter (fun W : Submodule F (Fin k → F) ↦
        coordSubspace F I ≤ W ∧ W ≤ ⊤ ∧
          Module.finrank F W = Module.finrank F (coordSubspace F I) + (r - m)) := by
    ext W
    simp only [Wfam, Finset.mem_filter, Finset.mem_univ, true_and, le_top,
      finrank_coordSubspace, hI, Nat.add_sub_cancel' hr.1]
  rw [hfilt, Submodule.card_le_and_le_and_finrank_eq (le_top : coordSubspace F I ≤ ⊤) (r - m),
    finrank_top, Module.finrank_fin_fun, finrank_coordSubspace, hI]

/-- Closed triple-sum formula `E_m^{Simp}(q, k)` for the `q`-ary simplex encoder. -/
noncomputable def simplexExpectedValue (q k m : ℕ) : ℝ :=
  let n := qBinom q k 1
  (n : ℝ) * (harmonic n : ℝ) -
    ∑ s ∈ Finset.Ico 1 n, (1 / ((n - 1).choose s : ℝ)) *
      ∑ r ∈ Finset.Icc m k, (qBinom q (k - m) (r - m) : ℝ) *
        ∑ t ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - t) * (q : ℝ) ^ ((r - t).choose 2) *
          (qBinom q r t : ℝ) * ((qBinom q t 1).choose s : ℝ)

/-- Definitional unfolding of `simplexExpectedValue`. -/
theorem simplexExpectedValue_def (q k m : ℕ) :
    simplexExpectedValue q k m =
      let n := qBinom q k 1
      (n : ℝ) * (harmonic n : ℝ) -
        ∑ s ∈ Finset.Ico 1 n, (1 / ((n - 1).choose s : ℝ)) *
          ∑ r ∈ Finset.Icc m k, (qBinom q (k - m) (r - m) : ℝ) *
            ∑ t ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - t) * (q : ℝ) ^ ((r - t).choose 2) *
              (qBinom q r t : ℝ) * ((qBinom q t 1).choose s : ℝ) := rfl

/-- Expected recovery time `𝔼[τ_I(G_Simp)]` for any nonempty `m`-subset `I` (`1 ≤ m`). -/
theorem expectedRecoveryTime_simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    {k m : ℕ} (hm1 : 1 ≤ m) (I : Finset (Fin k)) (hI : I.card = m) :
    expectedRecoveryTime (simplexGeneratorMatrix F k) I =
      simplexExpectedValue (Fintype.card F) k m := by
  have hInon : I.Nonempty := Finset.card_pos.mp (by omega)
  rw [expectedRecoveryTime_eq (simplexGeneratorMatrix F k)
    (rank_simplexGeneratorMatrix F k) I hInon]
  simp_rw [alphaCount_simplexGeneratorMatrix F k I hI]
  rw [card_projectivization_fin_fun, simplexExpectedValue_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  congr 1
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hq1 : ((qBinom (Fintype.card F) (k - m) (r - m) : ℕ) : ℝ) =
      qBinom (Fintype.card F : ℝ) (k - m) (r - m) :=
    (Nat.castRingHom ℝ).map_qBinom _ _ _
  have hq2 : ∀ a b : ℕ, ((qBinom (Fintype.card F : ℤ) a b : ℤ) : ℝ) =
      qBinom (Fintype.card F : ℝ) a b :=
    fun a b ↦ (Int.castRingHom ℝ).map_qBinom _ a b
  rw [Nat.cast_mul, hq1]
  congr 1
  have hbeta : ((betaSimplex F r s : ℕ) : ℝ) = (((betaSimplex F r s : ℕ) : ℤ) : ℝ) := by
    norm_cast
  rw [hbeta, betaSimplex_eq_sum]
  push_cast
  simp_rw [hq2]

/-- Worst-case expected recovery time `T_max^{(m)}(G_Simp)` equals `E_m^{Simp}(q, k)`. -/
theorem maxExpectedRecoveryTime_simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    maxExpectedRecoveryTime (simplexGeneratorMatrix F k) m =
      simplexExpectedValue (Fintype.card F) k m := by
  rw [maxExpectedRecoveryTime_def]
  have hpos : 0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hmk
  obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp hpos
  have himg : ((fun I ↦ expectedRecoveryTime (simplexGeneratorMatrix F k) I) ''
      ((Finset.univ : Finset (Fin k)).powersetCard m : Set (Finset (Fin k)))) =
      {simplexExpectedValue (Fintype.card F) k m} := by
    ext t
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact expectedRecoveryTime_simplexGeneratorMatrix F hm1 I hI
    · rintro rfl
      exact ⟨I₀, (Finset.mem_powersetCard.mp hI₀).2,
        expectedRecoveryTime_simplexGeneratorMatrix F hm1 I₀
          (Finset.mem_powersetCard.mp hI₀).2⟩
  rw [himg, csSup_singleton]

/-- Average expected recovery time `T_avg^{(m)}(G_Simp)` equals `E_m^{Simp}(q, k)`. -/
theorem avgExpectedRecoveryTime_simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    avgExpectedRecoveryTime (simplexGeneratorMatrix F k) m =
      simplexExpectedValue (Fintype.card F) k m := by
  rw [avgExpectedRecoveryTime_def]
  have hcongr : ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
      expectedRecoveryTime (simplexGeneratorMatrix F k) I =
      ∑ _I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
        simplexExpectedValue (Fintype.card F) k m :=
    Finset.sum_congr rfl fun I hI ↦
      expectedRecoveryTime_simplexGeneratorMatrix F hm1 I (Finset.mem_powersetCard.mp hI).2
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hne : (k.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmk).ne'
  exact mul_div_cancel_left₀ _ hne

/-- Remaining number of queries `τ_{I, L}(G)` needed to cover `coordSubspace F I` starting from
subspace `L : Submodule F (Fin k → F)`. -/
noncomputable def simplexRemainingTimeENat {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (L : Submodule F (Fin k → F))
    (ω : ℕ → Fin n) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : coordSubspace F I ≤
    L ⊔ Submodule.span F (G.col '' (observedSet ω r : Set (Fin n)))), (r : ℕ∞)

/-- Definitional unfolding of `simplexRemainingTimeENat`. -/
theorem simplexRemainingTimeENat_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (L : Submodule F (Fin k → F))
    (ω : ℕ → Fin n) :
    simplexRemainingTimeENat G I L ω =
      ⨅ (r : ℕ) (_ : coordSubspace F I ≤
        L ⊔ Submodule.span F (G.col '' (observedSet ω r : Set (Fin n)))), (r : ℕ∞) := rfl

/-- Expected remaining number of queries starting from subspace `L`. -/
noncomputable def simplexRemainingExpectedTimeAt {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (L : Submodule F (Fin k → F)) : ℝ :=
  (∫⁻ ω, (simplexRemainingTimeENat G I L ω).toENNReal ∂samplingMeasure n).toReal

/-- Definitional unfolding of `simplexRemainingExpectedTimeAt`. -/
theorem simplexRemainingExpectedTimeAt_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (L : Submodule F (Fin k → F)) :
    simplexRemainingExpectedTimeAt G I L =
      (∫⁻ ω, (simplexRemainingTimeENat G I L ω).toENNReal ∂samplingMeasure n).toReal := rfl

/-- State expectation `R_{a, b}` for the simplex recursion. -/
noncomputable def simplexStateExpectation (F : Type*) [Field F] [Fintype F] {k : ℕ}
    (I : Finset (Fin k)) (a b : ℕ) : ℝ :=
  sSup { t : ℝ | ∃ L : Submodule F (Fin k → F), Module.finrank F L = b ∧
    Module.finrank F ↥(L ⊓ coordSubspace F I) = a ∧
    t = simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L }

/-- Definitional unfolding of `simplexStateExpectation`. -/
theorem simplexStateExpectation_def (F : Type*) [Field F] [Fintype F] {k : ℕ}
    (I : Finset (Fin k)) (a b : ℕ) :
    simplexStateExpectation F I a b =
      sSup { t : ℝ | ∃ L : Submodule F (Fin k → F), Module.finrank F L = b ∧
        Module.finrank F ↥(L ⊓ coordSubspace F I) = a ∧
        t = simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L } := rfl

private lemma measurable_observedSet_local (n r : ℕ) :
    Measurable (fun ω : ℕ → Fin n ↦ observedSet ω r) := by
  induction r with
  | zero => simp only [observedSet_zero]; exact measurable_const
  | succ r ih =>
    simp_rw [observedSet_succ]
    exact (measurable_of_finite (fun p : Fin n × Finset (Fin n) ↦ insert p.1 p.2)).comp
      ((measurable_pi_apply r).prodMk ih)

private lemma measurable_simplexRemainingTimeENat {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (L : Submodule F (Fin k → F)) :
    Measurable (simplexRemainingTimeENat G I L) := by
  classical
  let P : Finset (Fin n) → Prop := fun S ↦
    coordSubspace F I ≤ L ⊔ Submodule.span F (G.col '' (S : Set (Fin n)))
  have hP_mono : ∀ {S T : Finset (Fin n)}, S ⊆ T → P S → P T := fun hST hS ↦
    hS.trans (sup_le_sup_left (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))) L)
  have hle_iff : ∀ (ω : ℕ → Fin n) (m : ℕ),
      simplexRemainingTimeENat G I L ω ≤ (m : ℕ∞) ↔ P (observedSet ω m) := by
    intro ω m
    constructor
    · intro hle
      by_contra hnot
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ simplexRemainingTimeENat G I L ω := by
        rw [simplexRemainingTimeENat_def]
        refine le_iInf fun r ↦ le_iInf fun hr ↦ Nat.cast_le.mpr ?_
        by_contra hlt
        exact hnot (hP_mono (observedSet_mono ω (Nat.le_of_not_lt hlt)) hr)
      have hnat := Nat.cast_le.mp (hge.trans hle)
      omega
    · intro hm
      rw [simplexRemainingTimeENat_def]
      exact iInf_le_of_le m (iInf_le_of_le hm le_rfl)
  have hmeas_le : ∀ m : ℕ,
      MeasurableSet {ω : ℕ → Fin n | simplexRemainingTimeENat G I L ω ≤ (m : ℕ∞)} := by
    intro m
    have heq : {ω : ℕ → Fin n | simplexRemainingTimeENat G I L ω ≤ (m : ℕ∞)} =
        (fun ω ↦ observedSet ω m) ⁻¹' {S : Finset (Fin n) | P S} := by
      ext ω; exact hle_iff ω m
    rw [heq]
    exact ({S : Finset (Fin n) | P S}.toFinite.measurableSet).preimage
      (measurable_observedSet_local n m)
  rw [ENat.measurable_iff]
  intro m
  cases m with
  | zero =>
    have heq : simplexRemainingTimeENat G I L ⁻¹' {((0 : ℕ) : ℕ∞)} =
        {ω : ℕ → Fin n | simplexRemainingTimeENat G I L ω ≤ ((0 : ℕ) : ℕ∞)} := by
      ext ω; simp
    rw [heq]
    exact hmeas_le 0
  | succ m =>
    have heq : simplexRemainingTimeENat G I L ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
        {ω : ℕ → Fin n | simplexRemainingTimeENat G I L ω ≤ ((m + 1 : ℕ) : ℕ∞)} \
          {ω : ℕ → Fin n | simplexRemainingTimeENat G I L ω ≤ (m : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · intro h; rw [h]; exact ⟨le_rfl, fun hle ↦ absurd (Nat.cast_le.mp hle) (by omega)⟩
      · rintro ⟨h1, h2⟩
        have hgt : ((m : ℕ) : ℕ∞) < simplexRemainingTimeENat G I L ω := lt_of_not_ge h2
        cases hτ : simplexRemainingTimeENat G I L ω with
        | top => rw [hτ] at h1; exact absurd h1 (by simp)
        | coe t =>
          rw [hτ] at h1 hgt
          have ht1 := Nat.cast_le.mp h1
          have ht2 := Nat.cast_lt.mp hgt
          have hteq : t = m + 1 := by omega
          rw [hteq]
    rw [heq]
    exact (hmeas_le (m + 1)).diff (hmeas_le m)

private lemma observedSet_succ_shift {n : ℕ} (ω : ℕ → Fin n) (s : ℕ) :
    observedSet ω (s + 1) = insert (ω 0) (observedSet (fun t ↦ ω (t + 1)) s) := by
  ext j
  simp only [observedSet_def, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases t with
    | zero => left; rfl
    | succ t => right; exact ⟨t, Nat.lt_of_succ_lt_succ ht, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, Nat.zero_lt_succ s, rfl⟩
    · exact ⟨t + 1, Nat.succ_lt_succ ht, rfl⟩

private lemma simplexRemainingTimeENat_succ_step {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    {L : Submodule F (Fin k → F)} (hUL : ¬ coordSubspace F I ≤ L) (ω : ℕ → Fin n) :
    simplexRemainingTimeENat G I L ω =
      1 + simplexRemainingTimeENat G I (L ⊔ F ∙ G.col (ω 0)) (fun t ↦ ω (t + 1)) := by
  let P : ℕ → Prop := fun r ↦
    coordSubspace F I ≤ L ⊔ Submodule.span F (G.col '' (observedSet ω r : Set (Fin n)))
  let Q : ℕ → Prop := fun s ↦
    coordSubspace F I ≤ (L ⊔ F ∙ G.col (ω 0)) ⊔
      Submodule.span F (G.col '' (observedSet (fun t ↦ ω (t + 1)) s : Set (Fin n)))
  have hP0 : ¬ P 0 := by
    dsimp [P]
    rw [observedSet_zero, Finset.coe_empty, Set.image_empty, Submodule.span_empty, sup_bot_eq]
    exact hUL
  have hPQ : ∀ s : ℕ, P (s + 1) ↔ Q s := by
    intro s
    dsimp [P, Q]
    rw [observedSet_succ_shift, Finset.coe_insert, Set.image_insert_eq,
      Submodule.span_insert, sup_assoc]
  rw [simplexRemainingTimeENat_def, simplexRemainingTimeENat_def]
  refine le_antisymm ?_ ?_
  · cases htop : (⨅ s : ℕ, ⨅ (_ : Q s), (s : ℕ∞)) with
    | top => simp
    | coe m =>
      have hex : ∃ s : ℕ, ∃ _ : Q s, (s : ℕ∞) ≤ (m : ℕ∞) := by
        by_contra hno
        push Not at hno
        have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ s : ℕ, ⨅ (_ : Q s), (s : ℕ∞) := by
          apply le_iInf; intro s; apply le_iInf; intro hQs
          exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp (hno s hQs); omega)
        rw [htop] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
      obtain ⟨s, hQs, hsm⟩ := hex
      calc (⨅ r : ℕ, ⨅ (_ : P r), (r : ℕ∞))
          ≤ ((s + 1 : ℕ) : ℕ∞) :=
            iInf_le_of_le (s + 1) (iInf_le_of_le ((hPQ s).mpr hQs) le_rfl)
        _ = 1 + (s : ℕ∞) := by rw [Nat.cast_succ, add_comm]
        _ ≤ 1 + (m : ℕ∞) := by gcongr
  · apply le_iInf; intro r; apply le_iInf; intro hPr
    cases r with
    | zero => exact absurd hPr hP0
    | succ s =>
      rw [Nat.cast_succ, add_comm (s : ℕ∞) 1]
      gcongr
      exact iInf_le_of_le s (iInf_le_of_le ((hPQ s).mp hPr) le_rfl)

private def optionNatEquivNat : Option ℕ ≃ ℕ where
  toFun
    | none => 0
    | some t => t + 1
  invFun
    | 0 => none
    | t + 1 => some t
  left_inv x := by cases x <;> rfl
  right_inv n := by cases n <;> rfl

private lemma samplingMeasure_map_head_tail {n : ℕ} (hn : 0 < n) :
    (samplingMeasure n).map (fun ω : ℕ → Fin n ↦ (ω 0, fun t ↦ ω (t + 1))) =
      (uniformFinMeasure n).prod (samplingMeasure n) := by
  have _ : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  let μopt : Option ℕ → Measure (Fin n) := fun _ ↦ uniformFinMeasure n
  let Popt : Measure (Option ℕ → Fin n) := Measure.infinitePi μopt
  let Ψ : (Option ℕ → Fin n) → (ℕ → Fin n) := fun x m ↦ x (optionNatEquivNat.symm m)
  let Φ : (ℕ → Fin n) → Fin n × (ℕ → Fin n) := fun ω ↦ (ω 0, fun t ↦ ω (t + 1))
  have hΨ : Measurable Ψ := Measurable.of_eval fun m ↦ measurable_pi_apply _
  have hΦ : Measurable Φ :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1))
  have hmap1 : Popt.map Ψ = samplingMeasure n := by
    rw [samplingMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj optionNatEquivNat.symm.injective
  have hmap2 : Popt.map (fun x ↦ (x none, fun t ↦ x (some t))) =
      (uniformFinMeasure n).prod (samplingMeasure n) := by
    rw [samplingMeasure_def]
    exact TauCeti.MeasureTheory.Measure.infinitePi_map_none_some μopt
  have hcomp : Φ ∘ Ψ = fun x : Option ℕ → Fin n ↦ (x none, fun t ↦ x (some t)) := by
    ext x <;> rfl
  conv_lhs => rw [← hmap1]
  rw [Measure.map_map hΦ hΨ, hcomp, hmap2]

private lemma lintegral_simplexRemainingTimeENat_ne_top {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (L : Submodule F (Fin k → F)) :
    ∫⁻ ω, (simplexRemainingTimeENat G I L ω).toENNReal ∂samplingMeasure n ≠ ⊤ := by
  by_cases hUL : coordSubspace F I ≤ L
  · have hω0 : ∀ ω, simplexRemainingTimeENat G I L ω = 0 := by
      intro ω
      rw [simplexRemainingTimeENat_def]
      exact le_antisymm (iInf_le_of_le 0 (iInf_le_of_le (hUL.trans le_sup_left) le_rfl))
        zero_le
    have h0 : (fun ω ↦ (simplexRemainingTimeENat G I L ω).toENNReal) = fun _ ↦ 0 := by
      ext ω; simp [hω0 ω]
    rw [h0, lintegral_zero]
    exact ENNReal.zero_ne_top
  · have hInon : I.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hUL
      rw [hemp, coordSubspace_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      exact bot_le
    have hle : ∀ ω, simplexRemainingTimeENat G I L ω ≤ recoveryTimeENat G I ω := fun ω ↦ by
      rw [simplexRemainingTimeENat_def, recoveryTimeENat_def]
      exact le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun hrec ↦
        iInf_le_of_le r (iInf_le_of_le ((isRecoveringSet_iff_span_le G I _).mp hrec |>.trans
          le_sup_right) le_rfl)
    have hlt : ∫⁻ ω, (simplexRemainingTimeENat G I L ω).toENNReal ∂samplingMeasure n < ⊤ :=
      (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hle ω)).trans_lt
        (lt_top_iff_ne_top.mpr (lintegral_recoveryTimeENat_ne_top G hG I hInon))
    exact hlt.ne

private lemma simplexRemainingExpectedTimeAt_step_eq {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) (hn : 0 < n)
    (I : Finset (Fin k)) {L : Submodule F (Fin k → F)} (hUL : ¬ coordSubspace F I ≤ L) :
    simplexRemainingExpectedTimeAt G I L =
      1 + (n : ℝ)⁻¹ * ∑ j : Fin n, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) := by
  have _ : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  have _ : IsProbabilityMeasure (samplingMeasure n) := isProbabilityMeasure_samplingMeasure hn
  let J : Submodule F (Fin k → F) → ℝ≥0∞ := fun M ↦
    ∫⁻ ω, (simplexRemainingTimeENat G I M ω).toENNReal ∂samplingMeasure n
  let g : Fin n × (ℕ → Fin n) → ℝ≥0∞ := fun p ↦
    (simplexRemainingTimeENat G I (L ⊔ F ∙ G.col p.1) p.2).toENNReal
  have hg_meas : Measurable g := by
    intro s hs
    have hpre : g ⁻¹' s = ⋃ j : Fin n, ({j} : Set (Fin n)) ×ˢ
        ((fun ω ↦ (simplexRemainingTimeENat G I (L ⊔ F ∙ G.col j) ω).toENNReal) ⁻¹' s) := by
      ext ⟨j, ω⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, g]
      exact ⟨fun h ↦ ⟨j, rfl, h⟩, fun ⟨j', hj', h⟩ ↦ hj' ▸ h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun j ↦ (measurableSet_singleton j).prod ?_
    exact ((measurable_of_countable (fun x : ℕ∞ ↦ (x : ℝ≥0∞))).comp
      (measurable_simplexRemainingTimeENat G I _)) hs
  let Φ : (ℕ → Fin n) → Fin n × (ℕ → Fin n) := fun ω ↦ (ω 0, fun t ↦ ω (t + 1))
  have hΦ : Measurable Φ :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1))
  have hJ_enn : J L = 1 + (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, J (L ⊔ F ∙ G.col j) := by
    have hpoint : (fun ω ↦ (simplexRemainingTimeENat G I L ω).toENNReal) =
        fun ω ↦ 1 + g (Φ ω) := by
      ext ω
      rw [simplexRemainingTimeENat_succ_step G I hUL ω, ENat.toENNReal_add]
      simp [g, Φ]
    calc J L
        = ∫⁻ ω, (1 + g (Φ ω)) ∂samplingMeasure n := by dsimp [J]; rw [hpoint]
      _ = (∫⁻ _ω, (1 : ℝ≥0∞) ∂samplingMeasure n) + ∫⁻ ω, g (Φ ω) ∂samplingMeasure n :=
          lintegral_add_left (measurable_const : Measurable (fun _ : ℕ → Fin n ↦ (1 : ℝ≥0∞)))
            (fun ω ↦ g (Φ ω))
      _ = 1 + ∫⁻ p, g p ∂((samplingMeasure n).map Φ) := by
          rw [lintegral_const, measure_univ, mul_one, ← lintegral_map hg_meas hΦ]
      _ = 1 + ∫⁻ p, g p ∂((uniformFinMeasure n).prod (samplingMeasure n)) := by
          rw [samplingMeasure_map_head_tail hn]
      _ = 1 + ∫⁻ j : Fin n, (∫⁻ ω', g (j, ω') ∂samplingMeasure n) ∂(uniformFinMeasure n) := by
          rw [lintegral_prod g hg_meas.aemeasurable]
      _ = 1 + (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, J (L ⊔ F ∙ G.col j) := by
          rw [uniformFinMeasure_def, lintegral_smul_measure, lintegral_count, smul_eq_mul,
            tsum_fintype]
  have hJ_ne_top : ∀ M : Submodule F (Fin k → F), J M ≠ ⊤ :=
    fun M ↦ lintegral_simplexRemainingTimeENat_ne_top G hG I M
  have hsum_ne_top : (∑ j : Fin n, J (L ⊔ F ∙ G.col j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ hJ_ne_top _
  have hn_inv_ne_top : ((n : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hprod_ne_top : ((n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, J (L ⊔ F ∙ G.col j)) ≠ ⊤ :=
    ENNReal.mul_ne_top hn_inv_ne_top hsum_ne_top
  rw [simplexRemainingExpectedTimeAt_def]
  change (J L).toReal = 1 + (n : ℝ)⁻¹ * ∑ j : Fin n, (J (L ⊔ F ∙ G.col j)).toReal
  rw [hJ_enn, ENNReal.toReal_add ENNReal.one_ne_top hprod_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ ↦ hJ_ne_top _)]

private lemma finrank_sup_span_singleton_inf_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {L U : Submodule F V} {v : V}
    (hvL : v ∉ L) (hvLU : v ∈ L ⊔ U) :
    Module.finrank F ↥((L ⊔ F ∙ v) ⊓ U) = Module.finrank F ↥(L ⊓ U) + 1 := by
  obtain ⟨y, hyL, z, hzU, rfl⟩ := Submodule.mem_sup.mp hvLU
  have hzL : z ∉ L := fun h ↦ hvL (L.add_mem hyL h)
  have hsup_eq : L ⊔ F ∙ (y + z) = L ⊔ F ∙ z := by
    refine le_antisymm
      (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.add_mem _ (Submodule.mem_sup_left hyL)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))))))
      (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    have h1 : y + z ∈ L ⊔ F ∙ (y + z) :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self (y + z))
    have h2 : y ∈ L ⊔ F ∙ (y + z) := Submodule.mem_sup_left hyL
    simpa using Submodule.sub_mem (L ⊔ F ∙ (y + z)) h1 h2
  have hzLU : z ∉ L ⊓ U := fun h ↦ hzL h.1
  rw [hsup_eq, sup_comm L (F ∙ z),
    sup_inf_assoc_of_le L (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzU)),
    sup_comm (F ∙ z), Submodule.finrank_sup_span_singleton hzLU]

private lemma card_col_mem_simplexGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (M : Submodule F (Fin k → F))
    [DecidablePred fun j : Fin (Fintype.card (Projectivization F (Fin k → F))) ↦
      (simplexGeneratorMatrix F k).col j ∈ M] :
    (Finset.univ.filter (fun j : Fin (Fintype.card (Projectivization F (Fin k → F))) ↦
      (simplexGeneratorMatrix F k).col j ∈ M)).card =
      qBinom (Fintype.card F) (Module.finrank F M) 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  let e := Fintype.equivFin (Projectivization F (Fin k → F))
  have hcol_iff : ∀ j, (simplexGeneratorMatrix F k).col j ∈ M ↔
      e.symm j ∈ M.projectivization := by
    intro j
    rw [simplexGeneratorMatrix_def, col_generatorMatrixOfProjSystem, simplexProjSystem_def]
    change (e.symm j).rep ∈ M ↔ e.symm j ∈ M.projectivization
    have hmk : Projectivization.mk F (e.symm j).rep (e.symm j).rep_ne_zero = e.symm j :=
      (e.symm j).mk_rep
    conv_rhs => rw [← hmk]
    exact (Submodule.mk_mem_projectivization_iff M (e.symm j).rep_ne_zero).symm
  have hbij1 :
      (Finset.univ.filter (fun j : Fin (Fintype.card (Projectivization F (Fin k → F))) ↦
        (simplexGeneratorMatrix F k).col j ∈ M)).card =
      (Finset.univ.filter (fun p : Projectivization F (Fin k → F) ↦
        p ∈ M.projectivization)).card := by
    refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hcol_iff j).mp hj
    · intro j₁ _ j₂ _ h
      exact e.symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
      rw [hcol_iff, e.symm_apply_apply]
      exact hp
  rw [hbij1]
  let f : Projectivization F M → Projectivization F (Fin k → F) :=
    Projectivization.map M.subtype M.injective_subtype
  have hf : Function.Injective f := Projectivization.map_injective M.subtype M.injective_subtype
  have himg : (Finset.univ : Finset (Projectivization F M)).image f =
      Finset.univ.filter (fun p : Projectivization F (Fin k → F) ↦ p ∈ M.projectivization) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    induction p using Projectivization.ind with | h v hv =>
    rw [Submodule.mk_mem_projectivization_iff]
    constructor
    · rintro ⟨q, hq⟩
      induction q using Projectivization.ind with | h u hu =>
      dsimp [f] at hq
      rw [Projectivization.map_mk] at hq
      have hmk : Projectivization.mk F (M.subtype u)
          (map_zero M.subtype ▸ M.injective_subtype.ne hu) ∈ M.projectivization :=
        (Submodule.mk_mem_projectivization_iff M _).mpr u.2
      rw [hq] at hmk
      exact (Submodule.mk_mem_projectivization_iff M hv).mp hmk
    · intro hvM
      have hv' : (⟨v, hvM⟩ : M) ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
      exact ⟨Projectivization.mk F ⟨v, hvM⟩ hv', rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Projectivization.card_projectivization_eq_qBinom]

private lemma qBinom_one_right_strictMono {q : ℕ} (hq : 1 < q) {a b : ℕ} (hab : a < b) :
    qBinom q a 1 < qBinom q b 1 := by
  rw [qBinom_one_right, qBinom_one_right]
  have hsplit := Finset.sum_sdiff (Finset.range_mono hab.le) (f := fun i ↦ q ^ i)
  have ha_mem : a ∈ Finset.range b \ Finset.range a :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hab, Finset.notMem_range_self⟩
  have hpos : 0 < ∑ x ∈ Finset.range b \ Finset.range a, q ^ x :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨a, ha_mem, pow_pos (by omega) a⟩
  omega

private lemma simplexRemainingExpectedTimeAt_simplex_rec (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (I : Finset (Fin k)) {b a : ℕ} (hbk : b < k) (ham : a < I.card)
    (R : ℕ → ℕ → ℝ)
    (hR : ∀ M : Submodule F (Fin k → F), Module.finrank F M = b + 1 →
      simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I M =
        R (Module.finrank F ↥(M ⊓ coordSubspace F I)) (b + 1))
    (L : Submodule F (Fin k → F)) (hb : Module.finrank F L = b)
    (ha : Module.finrank F ↥(L ⊓ coordSubspace F I) = a) :
    simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L =
      ((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ) +
      ((((qBinom (Fintype.card F) (b + I.card - a) 1 : ℕ) -
          (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ)) *
        R (a + 1) (b + 1) +
      ((((qBinom (Fintype.card F) k 1 : ℕ) -
          (qBinom (Fintype.card F) (b + I.card - a) 1 : ℕ) : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ)) *
        R a (b + 1) := by
  classical
  set U : Submodule F (Fin k → F) := coordSubspace F I
  set m : ℕ := I.card
  have hmU : Module.finrank F U = m := finrank_coordSubspace F I
  have hUL : ¬ U ≤ L := by
    intro hle
    have heq : L ⊓ U = U := inf_eq_right.mpr hle
    rw [heq, hmU] at ha
    omega
  have hk1 : 1 ≤ k := by omega
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hn_pos : 0 < Fintype.card (Projectivization F (Fin k → F)) := by
    rw [card_projectivization_fin_fun, qBinom_one_right]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨0, Finset.mem_range.mpr hk1, pow_pos (by omega) 0⟩
  have hstep := simplexRemainingExpectedTimeAt_step_eq
    (simplexGeneratorMatrix F k) (rank_simplexGeneratorMatrix F k) hn_pos I hUL
  let G := simplexGeneratorMatrix F k
  let S₀ := Finset.univ.filter (fun j ↦ G.col j ∈ L)
  let S₁ := Finset.univ.filter (fun j ↦ G.col j ∉ L ∧ G.col j ∈ L ⊔ U)
  let S₂ := Finset.univ.filter (fun j ↦ G.col j ∉ L ⊔ U)
  have hab : a ≤ b := by rw [← ha, ← hb]; exact Submodule.finrank_mono inf_le_left
  have hgrass : Module.finrank F ↥(L ⊔ U) = b + m - a := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq L U
    rw [hb, ha, hmU] at hgr
    omega
  have hcard0 : S₀.card = qBinom (Fintype.card F) b 1 := by
    rw [card_col_mem_simplexGeneratorMatrix F L, hb]
  have hcard1 : S₁.card = qBinom (Fintype.card F) (b + m - a) 1 -
      qBinom (Fintype.card F) b 1 := by
    have hsdiff : S₁ = (Finset.univ.filter (fun j ↦ G.col j ∈ L ⊔ U)) \ S₀ := by
      ext j; simp only [S₁, S₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hsub : S₀ ⊆ Finset.univ.filter (fun j ↦ G.col j ∈ L ⊔ U) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.mem_sup_left (Finset.mem_filter.mp hj).2⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, card_col_mem_simplexGeneratorMatrix F (L ⊔ U),
      hgrass, hcard0]
  have hcard2 : S₂.card = qBinom (Fintype.card F) k 1 -
      qBinom (Fintype.card F) (b + m - a) 1 := by
    have hsdiff : S₂ = Finset.univ \ Finset.univ.filter (fun j ↦ G.col j ∈ L ⊔ U) := by
      ext j; simp [S₂]
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, card_col_mem_simplexGeneratorMatrix F (L ⊔ U),
      hgrass, card_projectivization_fin_fun]
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro j hj0 hj1
    exact (Finset.mem_filter.mp hj1).2.1 (Finset.mem_filter.mp hj0).2
  have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]; intro j hj01 hj2
    have hjLU : G.col j ∈ L ⊔ U := by
      rcases Finset.mem_union.mp hj01 with hj0 | hj1
      · exact Submodule.mem_sup_left (Finset.mem_filter.mp hj0).2
      · exact (Finset.mem_filter.mp hj1).2.2
    exact (Finset.mem_filter.mp hj2).2 hjLU
  have huniv : (Finset.univ : Finset _) = S₀ ∪ S₁ ∪ S₂ := by
    ext j
    simp only [S₀, S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_cases h1 : G.col j ∈ L
    · left; left; exact h1
    · by_cases h2 : G.col j ∈ L ⊔ U
      · left; right; exact ⟨h1, h2⟩
      · right; exact h2
  have hsum0 : ∑ j ∈ S₀, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) =
      ((qBinom (Fintype.card F) b 1 : ℕ) : ℝ) * simplexRemainingExpectedTimeAt G I L := by
    have hc : ∑ j ∈ S₀, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) =
        ∑ _j ∈ S₀, simplexRemainingExpectedTimeAt G I L := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Finset.mem_filter.mp hj).2))]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard0]
  have hsum1 : ∑ j ∈ S₁, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) =
      (((qBinom (Fintype.card F) (b + m - a) 1 : ℕ) -
          (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ) * R (a + 1) (b + 1) := by
    have hc : ∑ j ∈ S₁, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) =
        ∑ _j ∈ S₁, R (a + 1) (b + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      rw [hR (L ⊔ F ∙ G.col j) (by rw [Submodule.finrank_sup_span_singleton hj'.1, hb]),
        finrank_sup_span_singleton_inf_eq hj'.1 hj'.2, ha]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard1]
  have hsum2 : ∑ j ∈ S₂, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) =
      (((qBinom (Fintype.card F) k 1 : ℕ) -
          (qBinom (Fintype.card F) (b + m - a) 1 : ℕ) : ℕ) : ℝ) * R a (b + 1) := by
    have hc : ∑ j ∈ S₂, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j) =
        ∑ _j ∈ S₂, R a (b + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : G.col j ∉ L ⊔ U := (Finset.mem_filter.mp hj).2
      have hjL : G.col j ∉ L := fun h ↦ hj' (Submodule.mem_sup_left h)
      rw [hR (L ⊔ F ∙ G.col j) (by rw [Submodule.finrank_sup_span_singleton hjL, hb]),
        Submodule.sup_span_singleton_inf_eq_of_notMem_sup hj', ha]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard2]
  change simplexRemainingExpectedTimeAt G I L = _
  set Nk : ℕ := qBinom (Fintype.card F) k 1
  set Nb : ℕ := qBinom (Fintype.card F) b 1
  have hn_eq : (Fintype.card (Projectivization F (Fin k → F)) : ℝ) = (Nk : ℝ) := by
    rw [card_projectivization_fin_fun]
  have hstep' : simplexRemainingExpectedTimeAt G I L =
      1 + (Nk : ℝ)⁻¹ * ((Nb : ℝ) * simplexRemainingExpectedTimeAt G I L +
        (((qBinom (Fintype.card F) (b + m - a) 1 : ℕ) - Nb : ℕ) : ℝ) * R (a + 1) (b + 1) +
        ((Nk - (qBinom (Fintype.card F) (b + m - a) 1 : ℕ) : ℕ) : ℝ) * R a (b + 1)) := by
    dsimp [G]
    conv_lhs => rw [hstep, huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    change 1 + (Fintype.card (Projectivization F (Fin k → F)) : ℝ)⁻¹ *
        ((∑ j ∈ S₀, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j)) +
         (∑ j ∈ S₁, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j)) +
         (∑ j ∈ S₂, simplexRemainingExpectedTimeAt G I (L ⊔ F ∙ G.col j))) = _
    rw [hsum0, hsum1, hsum2, hn_eq]
  have hNb_lt : Nb < Nk := qBinom_one_right_strictMono hq1 hbk
  have hNk_ne : (Nk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff_cast : ((Nk - Nb : ℕ) : ℝ) = (Nk : ℝ) - (Nb : ℝ) := Nat.cast_sub hNb_lt.le
  have hdiff_ne : (Nk : ℝ) - (Nb : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hNb_lt))
  set R0 : ℝ := simplexRemainingExpectedTimeAt G I L
  set S1 : ℝ := (((qBinom (Fintype.card F) (b + m - a) 1 : ℕ) - Nb : ℕ) : ℝ) * R (a + 1) (b + 1)
  set S2 : ℝ := ((Nk - (qBinom (Fintype.card F) (b + m - a) 1 : ℕ) : ℕ) : ℝ) * R a (b + 1)
  have hmul : (Nk : ℝ) * R0 = (Nk : ℝ) + ((Nb : ℝ) * R0 + S1 + S2) := by
    have h := congrArg ((Nk : ℝ) * ·) hstep'
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hNk_ne, one_mul] at h
    exact h
  rw [hdiff_cast]
  field_simp
  linarith

private lemma simplexRemainingExpectedTimeAt_eq_of_finrank_eq (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (I : Finset (Fin k)) :
    ∀ (d b : ℕ) (_hb : b ≤ k) (_hdb : k - b = d) (a : ℕ)
      (L₁ L₂ : Submodule F (Fin k → F)),
      Module.finrank F L₁ = b → Module.finrank F ↥(L₁ ⊓ coordSubspace F I) = a →
      Module.finrank F L₂ = b → Module.finrank F ↥(L₂ ⊓ coordSubspace F I) = a →
      simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L₁ =
        simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L₂ := by
  intro d
  induction d with
  | zero =>
    intro b _hb hdb a L₁ L₂ hb₁ _ hb₂ _
    have hbk : b = k := by omega
    rw [hbk] at hb₁ hb₂
    have hL₁ : L₁ = ⊤ := Submodule.eq_top_of_finrank_eq (hb₁.trans (Module.finrank_fin_fun F).symm)
    have hL₂ : L₂ = ⊤ := Submodule.eq_top_of_finrank_eq (hb₂.trans (Module.finrank_fin_fun F).symm)
    rw [hL₁, hL₂]
  | succ d ih =>
    intro b hb hdb a L₁ L₂ hb₁ ha₁ hb₂ ha₂
    have hbk : b < k := by omega
    set U : Submodule F (Fin k → F) := coordSubspace F I
    set m : ℕ := I.card
    have hmU : Module.finrank F U = m := finrank_coordSubspace F I
    have ham_le : a ≤ m := by
      rw [← ha₁, ← hmU]; exact Submodule.finrank_mono inf_le_right
    rcases eq_or_lt_of_le ham_le with rfl | ham
    · have hzero : ∀ L : Submodule F (Fin k → F),
          Module.finrank F ↥(L ⊓ U) = m →
          simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L = 0 := by
        intro L hLa
        have hinf : L ⊓ U = U := Submodule.eq_of_le_of_finrank_eq inf_le_right (hLa.trans hmU.symm)
        have hUL : U ≤ L := hinf ▸ inf_le_left
        have hω0 : ∀ ω, simplexRemainingTimeENat (simplexGeneratorMatrix F k) I L ω = 0 := by
          intro ω
          rw [simplexRemainingTimeENat_def]
          exact le_antisymm (iInf_le_of_le 0 (iInf_le_of_le (hUL.trans le_sup_left) le_rfl))
            zero_le
        have h0 :
            (fun ω ↦ (simplexRemainingTimeENat (simplexGeneratorMatrix F k) I L ω).toENNReal) =
              fun _ ↦ 0 := by
          ext ω; simp [hω0 ω]
        rw [simplexRemainingExpectedTimeAt_def, h0, lintegral_zero, ENNReal.toReal_zero]
      exact (hzero L₁ ha₁).trans (hzero L₂ ha₂).symm
    · have hR : ∀ M : Submodule F (Fin k → F), Module.finrank F M = b + 1 →
          simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I M =
            simplexStateExpectation F I (Module.finrank F ↥(M ⊓ U)) (b + 1) := by
        intro M hMb
        rw [simplexStateExpectation_def]
        have hset : { t : ℝ | ∃ L' : Submodule F (Fin k → F), Module.finrank F L' = b + 1 ∧
            Module.finrank F ↥(L' ⊓ U) = Module.finrank F ↥(M ⊓ U) ∧
            t = simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L' } =
            {simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I M} := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨L', hL'b, hL'a, rfl⟩
            exact ih (b + 1) hbk (by omega) _ L' M hL'b hL'a hMb rfl
          · rintro rfl; exact ⟨M, hMb, rfl, rfl⟩
        rw [hset, csSup_singleton]
      have h1 := simplexRemainingExpectedTimeAt_simplex_rec F I hbk ham
        (simplexStateExpectation F I) hR L₁ hb₁ ha₁
      have h2 := simplexRemainingExpectedTimeAt_simplex_rec F I hbk ham
        (simplexStateExpectation F I) hR L₂ hb₂ ha₂
      exact h1.trans h2.symm

/-- For any subspace `L` of dimension `b` meeting `coordSubspace F I` in dimension `a`, the
expected remaining query count equals `simplexStateExpectation F I a b`. -/
theorem simplexRemainingExpectedTimeAt_eq_stateExpectation (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (I : Finset (Fin k)) (a b : ℕ) (L : Submodule F (Fin k → F))
    (hb : Module.finrank F L = b) (ha : Module.finrank F ↥(L ⊓ coordSubspace F I) = a) :
    simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L =
      simplexStateExpectation F I a b := by
  rw [simplexStateExpectation_def]
  have hbk : b ≤ k := (hb ▸ Submodule.finrank_le L).trans_eq (Module.finrank_fin_fun F)
  have hset : { t : ℝ | ∃ L' : Submodule F (Fin k → F), Module.finrank F L' = b ∧
      Module.finrank F ↥(L' ⊓ coordSubspace F I) = a ∧
      t = simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L' } =
      {simplexRemainingExpectedTimeAt (simplexGeneratorMatrix F k) I L} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L', hb', ha', rfl⟩
      exact simplexRemainingExpectedTimeAt_eq_of_finrank_eq F I (k - b) b hbk rfl a
        L' L hb' ha' hb ha
    · rintro rfl
      exact ⟨L, hb, ha, rfl⟩
  rw [hset, csSup_singleton]

/-- Base case of the simplex recursion: `R_{m, b} = 0` for `m ≤ b ≤ k`. -/
theorem simplexStateExpectation_eq_zero_of_le (F : Type*) [Field F] [Fintype F]
    {k m b : ℕ} (I : Finset (Fin k)) (hI : I.card = m) (hmb : m ≤ b) (hbk : b ≤ k) :
    simplexStateExpectation F I m b = 0 := by
  have hmU : Module.finrank F (coordSubspace F I) = m := (finrank_coordSubspace F I).trans hI
  have hkV : Module.finrank F (Fin k → F) = k := Module.finrank_fin_fun F
  obtain ⟨L, hb, ha⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq (coordSubspace F I)
    (hmU ▸ le_rfl) hmb (by omega)
  rw [← simplexRemainingExpectedTimeAt_eq_stateExpectation F I m b L hb ha]
  have hinf : L ⊓ coordSubspace F I = coordSubspace F I :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (ha.trans hmU.symm)
  have hUL : coordSubspace F I ≤ L := hinf ▸ inf_le_left
  have hω0 : ∀ ω, simplexRemainingTimeENat (simplexGeneratorMatrix F k) I L ω = 0 := by
    intro ω
    rw [simplexRemainingTimeENat_def]
    exact le_antisymm (iInf_le_of_le 0 (iInf_le_of_le (hUL.trans le_sup_left) le_rfl))
      zero_le
  have h0 : (fun ω ↦ (simplexRemainingTimeENat (simplexGeneratorMatrix F k) I L ω).toENNReal) =
      fun _ ↦ 0 := by
    ext ω; simp [hω0 ω]
  rw [simplexRemainingExpectedTimeAt_def, h0, lintegral_zero, ENNReal.toReal_zero]

/-- Recursive step for the simplex state expectation `R_{a, b}` when `a < m` and `b < k`. -/
theorem simplexStateExpectation_rec (F : Type*) [Field F] [Fintype F]
    {k m a b : ℕ} (I : Finset (Fin k)) (hI : I.card = m) (ham : a < m) (hbk : b < k)
    (hab : a ≤ b) (hbma : b + m - a ≤ k) :
    simplexStateExpectation F I a b =
      (((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ)) +
      ((((qBinom (Fintype.card F) (b + m - a) 1 : ℕ) -
          (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ)) *
        simplexStateExpectation F I (a + 1) (b + 1) +
      ((((qBinom (Fintype.card F) k 1 : ℕ) -
          (qBinom (Fintype.card F) (b + m - a) 1 : ℕ) : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ)) *
        simplexStateExpectation F I a (b + 1) := by
  rcases hI with rfl
  have hmU : Module.finrank F (coordSubspace F I) = I.card := finrank_coordSubspace F I
  have hkV : Module.finrank F (Fin k → F) = k := Module.finrank_fin_fun F
  obtain ⟨L, hb, ha⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq (coordSubspace F I)
    (by omega) hab (by omega)
  rw [← simplexRemainingExpectedTimeAt_eq_stateExpectation F I a b L hb ha]
  exact simplexRemainingExpectedTimeAt_simplex_rec F I hbk ham (simplexStateExpectation F I)
    (fun M hMb ↦ simplexRemainingExpectedTimeAt_eq_stateExpectation F I _ (b + 1) M hMb rfl)
    L hb ha

/-- Starting from `⊥` recovers `expectedRecoveryTime (simplexGeneratorMatrix F k) I = R_{0, 0}`. -/
theorem expectedRecoveryTime_simplexGeneratorMatrix_eq_stateExpectation
    (F : Type*) [Field F] [Fintype F] {k : ℕ} (I : Finset (Fin k)) (hI : I.Nonempty) :
    expectedRecoveryTime (simplexGeneratorMatrix F k) I = simplexStateExpectation F I 0 0 := by
  have hb : Module.finrank F (⊥ : Submodule F (Fin k → F)) = 0 := finrank_bot F _
  have ha : Module.finrank F ↥((⊥ : Submodule F (Fin k → F)) ⊓ coordSubspace F I) = 0 := by
    rw [bot_inf_eq]; exact finrank_bot F _
  rw [← simplexRemainingExpectedTimeAt_eq_stateExpectation F I 0 0 ⊥ hb ha]
  rw [expectedRecoveryTime_def, simplexRemainingExpectedTimeAt_def]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  congr 1
  rw [recoveryTimeENat_def, simplexRemainingTimeENat_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [observedSet_zero, Finset.coe_empty, Set.image_empty, Submodule.span_empty, bot_sup_eq]
        at hr
      exfalso
      obtain ⟨i, hi⟩ := hI
      have hmem : (Pi.single i (1 : F) : Fin k → F) ∈ (⊥ : Submodule F (Fin k → F)) :=
        hr (by rw [coordSubspace_def]; exact Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [Submodule.mem_bot] at hmem
      have h1 : (Pi.single i (1 : F) : Fin k → F) i = 0 := by rw [hmem, Pi.zero_apply]
      simp at h1
    · rw [bot_sup_eq, coordSubspace_def, ← isRecoveringSet_iff_span_le] at hr
      exact iInf_le_of_le r (iInf_le_of_le hrpos (iInf_le_of_le hr le_rfl))
  · refine le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun hrec ↦ ?_
    rw [isRecoveringSet_iff_span_le, ← coordSubspace_def,
      ← bot_sup_eq (a := Submodule.span F _)] at hrec
    exact iInf_le_of_le r (iInf_le_of_le hrec le_rfl)

private lemma simplexStateExpectation_zero_b_eq (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (i : Fin k) :
    ∀ (d b : ℕ) (_hb : b < k) (_hdb : k - 1 - b = d),
      simplexStateExpectation F {i} 0 b =
        ((k - b : ℕ) : ℝ) * (((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) /
          (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) b 1 : ℕ) : ℕ) : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro b _hb hdb
    have hbk : b = k - 1 := by omega
    rw [hbk]
    have hrec := simplexStateExpectation_rec F (k := k) (m := 1) (a := 0) (b := k - 1) {i}
      (Finset.card_singleton i) (by decide) (by omega) (Nat.zero_le _) (by omega)
    have hsub1 : k - 1 + 1 - 0 = k := by omega
    have hsub2 : k - 1 + 1 = k := by omega
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hsub1, hsub2, simplexStateExpectation_eq_zero_of_le F {i} (Finset.card_singleton i)
      (by omega) le_rfl, Nat.sub_self, Nat.cast_zero, zero_div, mul_zero, zero_mul,
      add_zero, add_zero] at hrec
    rw [hrec, hk1, Nat.cast_one, one_mul]
  | succ d ih =>
    intro b hb _hdb
    have hb1 : b + 1 < k := by omega
    have hrec := simplexStateExpectation_rec F (k := k) (m := 1) (a := 0) (b := b) {i}
      (Finset.card_singleton i) (by decide) hb (Nat.zero_le _) (by omega)
    have h1m : simplexStateExpectation F {i} 1 (b + 1) = 0 :=
      simplexStateExpectation_eq_zero_of_le F {i} (Finset.card_singleton i) (by omega) (by omega)
    have h0m := ih (b + 1) hb1 (by omega)
    have hsub_eq : b + 1 - 0 = b + 1 := by omega
    rw [h1m, mul_zero, add_zero, h0m, hsub_eq] at hrec
    set Nk : ℕ := qBinom (Fintype.card F) k 1
    set Nb : ℕ := qBinom (Fintype.card F) b 1
    set Nb1 : ℕ := qBinom (Fintype.card F) (b + 1) 1
    have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hNb_lt : Nb < Nk := qBinom_one_right_strictMono hq1 hb
    have hNb1_lt : Nb1 < Nk := qBinom_one_right_strictMono hq1 hb1
    have hdiff_ne : ((Nk - Nb : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hNb_lt).ne'
    have hdiff1_ne : ((Nk - Nb1 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hNb1_lt).ne'
    have hkb : ((k - b : ℕ) : ℝ) = 1 + ((k - (b + 1) : ℕ) : ℝ) := by
      have hnat : k - b = 1 + (k - (b + 1)) := by omega
      exact_mod_cast hnat
    rw [hrec, hkb]
    field_simp

/-- Singleton extreme case: `𝔼[τ_{i}(G_Simp)] = k` for `1 ≤ k`. -/
theorem expectedRecoveryTime_simplexGeneratorMatrix_singleton (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    expectedRecoveryTime (simplexGeneratorMatrix F k) {i} = (k : ℝ) := by
  rw [expectedRecoveryTime_simplexGeneratorMatrix_eq_stateExpectation F {i}
    (Finset.singleton_nonempty i)]
  rw [simplexStateExpectation_zero_b_eq F i (k - 1) 0 hk (by omega)]
  have hN0 : qBinom (Fintype.card F) 0 1 = 0 := qBinom_zero_left_succ _ 0
  have hNk_pos : 0 < qBinom (Fintype.card F) k 1 := by
    rw [qBinom_one_right]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨0, Finset.mem_range.mpr hk, pow_pos Fintype.card_pos 0⟩
  have hNk_ne : ((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNk_pos.ne'
  rw [hN0, Nat.sub_zero, Nat.sub_zero, div_self hNk_ne, mul_one]

/-- Closed singleton evaluation `E_1^{Simp}(q, k) = k` when `q = Fintype.card F` and `1 ≤ k`. -/
theorem simplexExpectedValue_one (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    simplexExpectedValue (Fintype.card F) k 1 = (k : ℝ) := by
  let i₀ : Fin k := ⟨0, hk⟩
  rw [← expectedRecoveryTime_simplexGeneratorMatrix F le_rfl {i₀} (Finset.card_singleton i₀)]
  exact expectedRecoveryTime_simplexGeneratorMatrix_singleton F hk i₀

private lemma simplexStateExpectation_diag_eq (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ∀ (d b : ℕ) (_hb : b ≤ k) (_hdb : k - b = d),
      simplexStateExpectation F (Finset.univ : Finset (Fin k)) b b =
        ∑ i ∈ Finset.Ico b k, (((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) /
          (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) i 1 : ℕ) : ℕ) : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro b _hb hdb
    have hbk : b = k := by omega
    rw [hbk, Finset.Ico_self, Finset.sum_empty]
    exact simplexStateExpectation_eq_zero_of_le F Finset.univ (Finset.card_fin k) le_rfl le_rfl
  | succ d ih =>
    intro b hb _hdb
    have hbk : b < k := by omega
    have hrec := simplexStateExpectation_rec F (k := k) (m := k) (a := b) (b := b) Finset.univ
      (Finset.card_fin k) hbk hbk le_rfl (by omega)
    have hsub1 : b + k - b = k := by omega
    rw [hsub1, Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero] at hrec
    set Nk : ℕ := qBinom (Fintype.card F) k 1
    set Nb : ℕ := qBinom (Fintype.card F) b 1
    have hNb_lt : Nb < Nk := qBinom_one_right_strictMono Fintype.one_lt_card hbk
    have hdiff_ne : ((Nk - Nb : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hNb_lt).ne'
    have hdiv1 : ((Nk - Nb : ℕ) : ℝ) / ((Nk - Nb : ℕ) : ℝ) = 1 := div_self hdiff_ne
    rw [hrec, hdiv1, one_mul, ih (b + 1) hbk (by omega)]
    have hico : Finset.Ico b k = insert b (Finset.Ico (b + 1) k) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]

/-- Full-recovery coverage-depth formula in terms of `N_r = qBinom q r 1`. -/
theorem expectedRecoveryTime_simplexGeneratorMatrix_univ_eq_sum_qBinom
    (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    expectedRecoveryTime (simplexGeneratorMatrix F k) Finset.univ =
      ∑ i ∈ Finset.range k, (((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) k 1 : ℕ) - (qBinom (Fintype.card F) i 1 : ℕ) : ℕ) : ℝ)) := by
  have huniv_non : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [expectedRecoveryTime_simplexGeneratorMatrix_eq_stateExpectation F Finset.univ huniv_non,
    simplexStateExpectation_diag_eq F k k 0 (Nat.zero_le k) (Nat.sub_zero k), Nat.Ico_zero_eq_range]

/-- Full-recovery coverage-depth formula `E_k^{Simp}(q, k)` for `1 ≤ k`. -/
theorem expectedRecoveryTime_simplexGeneratorMatrix_univ
    (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    expectedRecoveryTime (simplexGeneratorMatrix F k) Finset.univ =
      (k : ℝ) + ∑ i ∈ Finset.Icc 1 k,
        (((Fintype.card F) ^ (i - 1) - 1 : ℕ) : ℝ) /
          (((Fintype.card F) ^ k - (Fintype.card F) ^ (i - 1) : ℕ) : ℝ) := by
  rw [expectedRecoveryTime_simplexGeneratorMatrix_univ_eq_sum_qBinom F hk]
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hbij : ∑ i ∈ Finset.Icc 1 k,
      (((q ^ (i - 1) - 1 : ℕ) : ℝ) / ((q ^ k - q ^ (i - 1) : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range k, (((q ^ j - 1 : ℕ) : ℝ) / ((q ^ k - q ^ j : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
    · intro _ _; rfl
  rw [hbij]
  have hk_sum : (k : ℝ) = ∑ _j ∈ Finset.range k, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hk_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hq_sub_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_j : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
  have hpow_jk : q ^ j < q ^ k := Nat.pow_lt_pow_right hq1 hj
  have hNk : ((qBinom q k 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) = ((q ^ k - 1 : ℕ) : ℝ) := by
    exact_mod_cast qBinom_one_right_mul_sub_one q k
  have hNj : ((qBinom q j 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) = ((q ^ j - 1 : ℕ) : ℝ) := by
    exact_mod_cast qBinom_one_right_mul_sub_one q j
  have hNj_lt : qBinom q j 1 < qBinom q k 1 := qBinom_one_right_strictMono hq1 hj
  have hden_ne : ((qBinom q k 1 - qBinom q j 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hNj_lt).ne'
  have hden2_ne : ((q ^ k - q ^ j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hpow_jk).ne'
  have hden_rel : ((qBinom q k 1 - qBinom q j 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) =
      ((q ^ k - q ^ j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hNj_lt.le, sub_mul, hNk, hNj, Nat.cast_sub (by omega),
      Nat.cast_sub hpow_j, Nat.cast_sub hpow_jk.le]
    ring
  have hnum_rel : ((q ^ k - q ^ j : ℕ) : ℝ) + ((q ^ j - 1 : ℕ) : ℝ) =
      ((q ^ k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpow_jk.le, Nat.cast_sub hpow_j, Nat.cast_sub (by omega)]
    ring
  have hrhs_div : (1 : ℝ) + ((q ^ j - 1 : ℕ) : ℝ) / ((q ^ k - q ^ j : ℕ) : ℝ) =
      (((q ^ k - q ^ j : ℕ) : ℝ) + ((q ^ j - 1 : ℕ) : ℝ)) / ((q ^ k - q ^ j : ℕ) : ℝ) := by
    field_simp
  rw [hrhs_div, div_eq_div_iff hden_ne hden2_ne]
  calc ((qBinom q k 1 : ℕ) : ℝ) * ((q ^ k - q ^ j : ℕ) : ℝ)
      = ((qBinom q k 1 : ℕ) : ℝ) *
          (((qBinom q k 1 - qBinom q j 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) := by rw [hden_rel]
    _ = (((qBinom q k 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) *
          ((qBinom q k 1 - qBinom q j 1 : ℕ) : ℝ) := by ring
    _ = ((q ^ k - 1 : ℕ) : ℝ) * ((qBinom q k 1 - qBinom q j 1 : ℕ) : ℝ) := by rw [hNk]
    _ = (((q ^ k - q ^ j : ℕ) : ℝ) + ((q ^ j - 1 : ℕ) : ℝ)) *
          ((qBinom q k 1 - qBinom q j 1 : ℕ) : ℝ) := by rw [hnum_rel]

/-- Closed `q`-binomial expression for `E_2^{Simp}(q, 3)` over any finite field `F`. -/
theorem simplexExpectedValue_three_two_eq (F : Type*) [Field F] [Fintype F] :
    simplexExpectedValue (Fintype.card F) 3 2 =
      let q := Fintype.card F
      let N1 := qBinom q 1 1
      let N2 := qBinom q 2 1
      let N3 := qBinom q 3 1
      let R12 : ℝ := (N3 : ℝ) / ((N3 - N2 : ℕ) : ℝ)
      let R11 : ℝ := (N3 : ℝ) / ((N3 - N1 : ℕ) : ℝ) +
        (((N3 - N2 : ℕ) : ℝ) / ((N3 - N1 : ℕ) : ℝ)) * R12
      let R01 : ℝ := (N3 : ℝ) / ((N3 - N1 : ℕ) : ℝ) +
        (((N3 - N1 : ℕ) : ℝ) / ((N3 - N1 : ℕ) : ℝ)) * R12
      1 + ((N2 : ℝ) / (N3 : ℝ)) * R11 + (((N3 - N2 : ℕ) : ℝ) / (N3 : ℝ)) * R01 := by
  let I : Finset (Fin 3) := {0, 1}
  have hI : I.card = 2 := by decide
  rw [← expectedRecoveryTime_simplexGeneratorMatrix F (by decide) I hI,
    expectedRecoveryTime_simplexGeneratorMatrix_eq_stateExpectation F I ⟨0, by decide⟩]
  have h22 : simplexStateExpectation F I 2 2 = 0 :=
    simplexStateExpectation_eq_zero_of_le F I hI le_rfl (by decide)
  have h23 : simplexStateExpectation F I 2 3 = 0 :=
    simplexStateExpectation_eq_zero_of_le F I hI (by decide) le_rfl
  have h12 := simplexStateExpectation_rec F (k := 3) (m := 2) (a := 1) (b := 2) I hI
    (by decide) (by decide) (by decide) (by decide)
  have h11 := simplexStateExpectation_rec F (k := 3) (m := 2) (a := 1) (b := 1) I hI
    (by decide) (by decide) (by decide) (by decide)
  have h01 := simplexStateExpectation_rec F (k := 3) (m := 2) (a := 0) (b := 1) I hI
    (by decide) (by decide) (by decide) (by decide)
  have h00 := simplexStateExpectation_rec F (k := 3) (m := 2) (a := 0) (b := 0) I hI
    (by decide) (by decide) (by decide) (by decide)
  have hN0 : qBinom (Fintype.card F) 0 1 = 0 := qBinom_zero_left_succ _ 0
  have hN3_pos : 0 < qBinom (Fintype.card F) 3 1 := by
    rw [qBinom_one_right]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨0, Finset.mem_range.mpr (by decide), pow_pos Fintype.card_pos 0⟩
  have hN3_ne : ((qBinom (Fintype.card F) 3 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN3_pos.ne'
  rw [h23] at h12
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, mul_zero, add_zero] at h12
  rw [h22, h12] at h11
  simp only [mul_zero, add_zero] at h11
  rw [h12] at h01
  simp only [Nat.sub_self, Nat.cast_zero, zero_div] at h01
  have heq12 : 1 + 2 - 1 = 2 := rfl
  rw [heq12] at h11
  rw [h11, h01, hN0] at h00
  simp only [Nat.sub_zero, div_self hN3_ne] at h00
  have heq02 : 0 + 2 = 2 := rfl
  have heq13 : 1 + 2 = 3 := rfl
  rw [heq02, heq13] at h00
  dsimp only
  rw [h00]
  ring

/-- Closed `q`-binomial expression for `E_3^{Simp}(q, 3)` over any finite field `F`. -/
theorem simplexExpectedValue_three_three_eq (F : Type*) [Field F] [Fintype F] :
    simplexExpectedValue (Fintype.card F) 3 3 =
      1 + (((qBinom (Fintype.card F) 3 1 : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) 3 1 : ℕ) - (qBinom (Fintype.card F) 1 1 : ℕ) : ℕ) : ℝ)) +
      (((qBinom (Fintype.card F) 3 1 : ℕ) : ℝ) /
        (((qBinom (Fintype.card F) 3 1 : ℕ) - (qBinom (Fintype.card F) 2 1 : ℕ) : ℕ) : ℝ)) := by
  rw [← expectedRecoveryTime_simplexGeneratorMatrix F (by decide)
    (Finset.univ : Finset (Fin 3)) (Finset.card_fin 3),
    expectedRecoveryTime_simplexGeneratorMatrix_univ_eq_sum_qBinom F (by decide)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hN0 : qBinom (Fintype.card F) 0 1 = 0 := qBinom_zero_left_succ _ 0
  have hN3_pos : 0 < qBinom (Fintype.card F) 3 1 := by
    rw [qBinom_one_right]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨0, Finset.mem_range.mpr (by decide), pow_pos Fintype.card_pos 0⟩
  have hN3_ne : ((qBinom (Fintype.card F) 3 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNk_ne_aux
  rw [hN0, Nat.sub_zero, div_self hN3_ne]
where
  hNk_ne_aux : qBinom (Fintype.card F) 3 1 ≠ 0 := by
    rw [qBinom_one_right]
    exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨0, Finset.mem_range.mpr (by decide), pow_pos Fintype.card_pos 0⟩).ne'

/-- Small-parameter binary simplex expectation `E_1^{Simp}(2, 3) = 3`. -/
theorem simplexExpectedValue_two_three_one : simplexExpectedValue 2 3 1 = 3 := by
  have h := simplexExpectedValue_one (ZMod 2) (by decide : 1 ≤ 3)
  simpa using h

/-- Small-parameter binary simplex expectation `E_2^{Simp}(2, 3) = 11 / 3`. -/
theorem simplexExpectedValue_two_three_two : simplexExpectedValue 2 3 2 = 11 / 3 := by
  have h := simplexExpectedValue_three_two_eq (ZMod 2)
  rw [ZMod.card] at h
  dsimp only at h
  have h1 : qBinom 2 1 1 = 1 := by decide
  have h2 : qBinom 2 2 1 = 3 := by decide
  have h3 : qBinom 2 3 1 = 7 := by decide
  rw [h1, h2, h3] at h
  norm_num at h
  exact h

/-- Small-parameter binary simplex expectation `E_3^{Simp}(2, 3) = 47 / 12`. -/
theorem simplexExpectedValue_two_three_three : simplexExpectedValue 2 3 3 = 47 / 12 := by
  have h := simplexExpectedValue_three_three_eq (ZMod 2)
  rw [ZMod.card] at h
  have h1 : qBinom 2 1 1 = 1 := by decide
  have h2 : qBinom 2 2 1 = 3 := by decide
  have h3 : qBinom 2 3 1 = 7 := by decide
  rw [h1, h2, h3] at h
  norm_num at h
  exact h

/-- Small-parameter ternary simplex expectation `E_1^{Simp}(3, 3) = 3`. -/
theorem simplexExpectedValue_three_three_one : simplexExpectedValue 3 3 1 = 3 := by
  have h := simplexExpectedValue_one (ZMod 3) (by decide : 1 ≤ 3)
  simpa using h

/-- Small-parameter ternary simplex expectation `E_2^{Simp}(3, 3) = 41 / 12`. -/
theorem simplexExpectedValue_three_three_two : simplexExpectedValue 3 3 2 = 41 / 12 := by
  have h := simplexExpectedValue_three_two_eq (ZMod 3)
  rw [ZMod.card] at h
  dsimp only at h
  have h1 : qBinom 3 1 1 = 1 := by decide
  have h2 : qBinom 3 2 1 = 4 := by decide
  have h3 : qBinom 3 3 1 = 13 := by decide
  rw [h1, h2, h3] at h
  norm_num at h
  exact h

/-- Small-parameter ternary simplex expectation `E_3^{Simp}(3, 3) = 127 / 36`. -/
theorem simplexExpectedValue_three_three_three : simplexExpectedValue 3 3 3 = 127 / 36 := by
  have h := simplexExpectedValue_three_three_eq (ZMod 3)
  rw [ZMod.card] at h
  have h1 : qBinom 3 1 1 = 1 := by decide
  have h2 : qBinom 3 2 1 = 4 := by decide
  have h3 : qBinom 3 3 1 = 13 := by decide
  rw [h1, h2, h3] at h
  norm_num at h
  exact h

end SimplexGeneral

end Papers.arxiv_2608_20152

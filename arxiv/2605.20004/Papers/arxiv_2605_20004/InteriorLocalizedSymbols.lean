module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import Papers.arxiv_2605_20004.InteriorSmoothingAndUniqueness
public import Papers.arxiv_2605_20004.InteriorSymbolCalculus
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.CompactOperator
import TauCeti.Analysis.Pseudodifferential.OutputSupport
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition
import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Localized Interior Classical Pseudodifferential Symbols

Right-localized classical symbol representations `HasInteriorRightSymbol` for bounded real
$L^2(\Omega)$ operators, cutoff absorption and composition-symbol localization helpers, canonical
interior homogeneous symbol coefficients `interiorSymbolCoeff`, independence of cutoff and
representative, spatial smoothness, closure under linear operations, order inclusion, smooth
$L^\infty(\Omega)$ multiplication, and operator composition (`homogeneousSharpTerms`) in Lean with
standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `HasInteriorRightSymbol`, `hasInteriorRightSymbol_iff`.
* `smulLeftCLM_comp_quantizeSobolev_eq_self`,
  `hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC`,
  `hasCompactSpatialSupport_sharp_testToSchwartzC`, `coefficient_sharp_eq_zero_of_notMem`,
  `quantizeSobolev_sharp_ofSpatialSchwartz_eq_term`.
* `interiorSymbolCoeff`, `interiorSymbolCoeff_eq_term`, `interiorSymbolCoeff_congr`,
  `interiorSymbolCoeff_eq_zero_of_notMem_or_zero`, `contDiffOn_interiorSymbolCoeff`.
* `HasInteriorRightSymbol.zero`, `.add`, `.neg`, `.sub`, `.smul`, `.of_order_le`, `.mulL2`,
  `.comp`, together with the corresponding `interiorSymbolCoeff_*` coefficient formulas.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: localized interior classical
  symbol expansions modulo right-smoothing operators and their algebraic calculus.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Right-Localized Classical Symbols and Cutoff Absorption Helpers -/

section LocalizedSymbols

/-- A bounded operator `T : L²(Ω; ℝ) →L[ℝ] L²(Ω; ℝ)` has a right-localized classical symbol of
order `m ≤ 0` on `Ω` if for every interior cutoff `ψ ∈ 𝓓(Ω, ℝ)`, `extendComplexOp Ω T ∘ M_ψ`
agrees modulo `IsRightSmoothingH0Op` with `Op_0(b)` for some classical symbol `b` of order `m`
supported inside a compact subset `K ⊆ Ω`. -/
def HasInteriorRightSymbol {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (m : ℝ) (hm : m ≤ 0) : Prop :=
  ∀ ψ : 𝓓(Ω, ℝ), ∃ (K : Set (CoordinateSpace n)) (b : ClassicalSymbol n ℂ ℂ m)
    (hb : b.toSymbol.HasCompactSpatialSupport),
    IsCompact K ∧ K ⊆ (Ω : Set (CoordinateSpace n)) ∧
    (∀ x ∉ K, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0) ∧
    IsRightSmoothingH0Op
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0)

/-- Characterization of `HasInteriorRightSymbol`. -/
theorem hasInteriorRightSymbol_iff {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (m : ℝ) (hm : m ≤ 0) :
    HasInteriorRightSymbol Ω T m hm ↔
      ∀ ψ : 𝓓(Ω, ℝ), ∃ (K : Set (CoordinateSpace n)) (b : ClassicalSymbol n ℂ ℂ m)
        (hb : b.toSymbol.HasCompactSpatialSupport),
        IsCompact K ∧ K ⊆ (Ω : Set (CoordinateSpace n)) ∧
        (∀ x ∉ K, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0) ∧
        IsRightSmoothingH0Op
          (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
            BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
              b.toSymbol.quantizeSobolev hb 0) :=
  Iff.rfl

private lemma smulLeftCLM_comp_inclusion {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {r s : ℝ} (h : r ≤ s) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM (F := V) r φ ∘L BesselPotentialSpace.inclusion h =
      BesselPotentialSpace.inclusion h ∘L BesselPotentialSpace.smulLeftCLM (F := V) s φ := by
  ext1 u
  apply BesselPotentialSpace.ext
  simp [BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion]

/-- Left multiplication by a cutoff `η ∈ 𝓓(Ω, ℝ)` equal to `1` on `K` is absorbed by the `H⁰`
quantization of any compactly spatially supported symbol vanishing outside `K`. -/
theorem smulLeftCLM_comp_quantizeSobolev_eq_self {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {m : ℝ} (hm' : (0 : ℝ) ≤ 0 - m)
    {b : Symbol n V W m} (hb : b.HasCompactSpatialSupport)
    {K : Set (CoordinateSpace n)} (hK : ∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0)
    {η : 𝓓(Ω, ℝ)} (hη : ∀ x ∈ K, η x = 1) :
    BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) ∘L
        (BesselPotentialSpace.inclusion hm' ∘L b.quantizeSobolev hb 0) =
      BesselPotentialSpace.inclusion hm' ∘L b.quantizeSobolev hb 0 := by
  have hEq : EqOn (testToSchwartzC η) 1 K := fun x hx ↦ by simp [hη x hx]
  rw [← ContinuousLinearMap.comp_assoc, smulLeftCLM_comp_inclusion hm',
    ContinuousLinearMap.comp_assoc, Symbol.smulLeftCLM_comp_quantizeSobolev hb 0 hK hEq]

/-- The spatial Schwartz symbol of `testToSchwartzC η` has compact spatial support. -/
theorem hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η : 𝓓(Ω, ℝ)) :
    (ClassicalSymbol.ofSpatialSchwartz ℂ
      (testToSchwartzC η)).toSymbol.HasCompactSpatialSupport := by
  rw [ClassicalSymbol.toSymbol_ofSpatialSchwartz]
  exact Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η)

/-- Composing a compactly spatially supported classical symbol on the right with a spatial cutoff
`testToSchwartzC η` preserves compact spatial support. -/
theorem hasCompactSpatialSupport_sharp_testToSchwartzC {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {m : ℝ} (b : ClassicalSymbol n ℂ ℂ m) (hb : b.toSymbol.HasCompactSpatialSupport)
    (η : 𝓓(Ω, ℝ)) :
    (b.sharp (ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η))
      (hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC
        η)).toSymbol.HasCompactSpatialSupport := by
  rw [ClassicalSymbol.toSymbol_sharp]
  exact hb.sharp _

/-- If the left factor `a` of `a # b` vanishes spatially outside `K`, then `a # b` also vanishes
spatially outside `K`. -/
theorem coefficient_sharp_eq_zero_of_notMem {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {m' m : ℝ}
    {a : Symbol n W U m'} {b : Symbol n V W m} (hb : b.HasCompactSpatialSupport)
    {K : Set (CoordinateSpace n)} (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0)
    {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (a.sharp b hb).coefficient (x, ξ) = 0 := by
  rw [Symbol.coefficient_sharp]
  simp [haK x hx]

private lemma quantizeSobolev_eq_of_symbol_eq {n : ℕ} {m : ℝ} {a b : Symbol n ℂ ℂ m}
    (h : a = b) (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by
  subst h
  rfl

private lemma coefficient_sharpTerm_castDegree_left {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {d₁ d₂ d₃ : ℝ} (hd : d₁ = d₂) (k : ℕ)
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U d₁)
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W d₃) :
    (HomogeneousSymbol.sharpTerm k (p.castDegree hd) q).coefficient =
      (HomogeneousSymbol.sharpTerm k p q).coefficient := by
  subst hd
  rw [HomogeneousSymbol.castDegree_rfl]

private lemma coefficient_sharpTerm_term {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] :
    ∀ (k : ℕ) {m m' : ℝ} (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)
      (r : ℕ) (z : CoordinateSpace n × CoordinateSpace n),
      ((a.sharpTerm b k).term r).coefficient z =
        ∑ i ∈ Finset.range (r + 1),
          (HomogeneousSymbol.sharpTerm k (a.term i) (b.term (r - i))).coefficient z
  | 0, _, _, a, b, r, z => by
    rw [ClassicalSymbol.sharpTerm_zero, ClassicalSymbol.term_inclusion_zero _ _ r,
      HomogeneousSymbol.coefficient_castDegree, ClassicalSymbol.term_comp,
      ClassicalSymbol.coefficient_compTerms]
    simp
  | k + 1, _, _, a, b, r, z => by
    rw [ClassicalSymbol.sharpTerm_succ, ClassicalSymbol.term_inclusion_zero _ _ r,
      HomogeneousSymbol.coefficient_castDegree, ClassicalSymbol.term_smul,
      HomogeneousSymbol.coefficient_smul, Pi.smul_apply, ClassicalSymbol.term_sum,
      HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
    simp only [coefficient_sharpTerm_term k, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [HomogeneousSymbol.sharpTerm_succ, HomogeneousSymbol.coefficient_smul, Pi.smul_apply,
      HomogeneousSymbol.coefficient_sum, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [HomogeneousSymbol.coefficient_castDegree, ClassicalSymbol.term_frequencyDeriv,
      ClassicalSymbol.term_spatialDeriv, coefficient_sharpTerm_castDegree_left]

private lemma coordinateDeriv_eventuallyEq_const {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {f : CoordinateSpace n → A} {c : A}
    {x₀ : CoordinateSpace n} (hf : ∀ᶠ y in 𝓝 x₀, f y = c) {α : List (Fin n)} (hα : α ≠ []) :
    coordinateDeriv α f x₀ = 0 := by
  rw [(Filter.EventuallyEq.coordinateDeriv hf α).eq_of_nhds, coordinateDeriv_const c hα,
    Pi.zero_apply]

/-- Composing a classical symbol `b` on the right with `ofSpatialSchwartz ℂ (testToSchwartzC η)`
preserves every homogeneous term at `(x₀, ξ)` (`ξ ≠ 0`) whenever `η = 1` near `x₀`. -/
theorem quantizeSobolev_sharp_ofSpatialSchwartz_eq_term {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {m : ℝ} (b : ClassicalSymbol n ℂ ℂ m) (η : 𝓓(Ω, ℝ))
    (hbη : (ClassicalSymbol.ofSpatialSchwartz ℂ
      (testToSchwartzC η)).toSymbol.HasCompactSpatialSupport)
    {x₀ ξ : CoordinateSpace n} (hξ : ξ ≠ 0) (hη : ∀ᶠ y in 𝓝 x₀, η y = 1) (j : ℕ) :
    ((b.sharp (ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η)) hbη).term
        j).coefficient (x₀, ξ) =
      (b.term j).coefficient (x₀, ξ) := by
  let Mη := ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η)
  rw [ClassicalSymbol.term_sharp, ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm]
  have hterm : ∀ k ∈ Finset.range (j + 1),
      ((b.sharpTerm Mη k).term (j - k)).coefficient (x₀, ξ) =
        if k = 0 then (b.term j).coefficient (x₀, ξ) else 0 := fun k hk ↦ by
    rw [coefficient_sharpTerm_term]
    have hinner : ∀ i ∈ Finset.range (j - k + 1),
        (HomogeneousSymbol.sharpTerm k (b.term i) (Mη.term (j - k - i))).coefficient (x₀, ξ) =
          if i = j - k ∧ k = 0 then (b.term j).coefficient (x₀, ξ) else 0 := fun i hi ↦ by
      have hi_le : i ≤ j - k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rcases lt_or_eq_of_le hi_le with hilt | rfl
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hilt
        have hsub : j - k - i = r + 1 := by omega
        have hM0 : Mη.term (j - k - i) = 0 := by
          rw [hsub]; exact ClassicalSymbol.term_ofSpatialSchwartz_succ (testToSchwartzC η) r
        rw [hM0, HomogeneousSymbol.coefficient_sharpTerm _ _ k hξ]
        have hif : ¬(i = j - k ∧ k = 0) := fun h ↦ hilt.ne h.1
        simp only [hif, ↓reduceIte]
        have hcd0 : ∀ w : Fin k → Fin n,
            coordinateDeriv (List.ofFn w)
              (fun y : CoordinateSpace n ↦
                (0 : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ
                  (0 - ↑(j - k - i))).coefficient (y, ξ)) x₀ = 0 := by
          intro w
          have hfn : (fun y : CoordinateSpace n ↦
              (0 : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ
                (0 - ↑(j - k - i))).coefficient (y, ξ)) = 0 := by
            ext y; simp
          rw [hfn, coordinateDeriv_zero, Pi.zero_apply]
        refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
        rw [hcd0 w, ContinuousLinearMap.comp_zero]
      · rw [Nat.sub_self]
        cases k with
        | zero =>
          simp only [and_self, ↓reduceIte, HomogeneousSymbol.coefficient_sharpTerm_zero,
            Nat.sub_zero]
          have hM0 : (Mη.term 0).coefficient (x₀, ξ) = ContinuousLinearMap.id ℂ ℂ := by
            rw [← ClassicalSymbol.coefficient_principal,
              ClassicalSymbol.coefficient_principal_ofSpatialSchwartz_of_ne_zero _ _ hξ,
              testToSchwartzC_apply, hη.self_of_nhds, Complex.ofReal_one, one_smul]
          rw [hM0, ContinuousLinearMap.comp_id]
        | succ k' =>
          simp only [Nat.add_one_ne_zero, and_false, ↓reduceIte,
            HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
          have hconst : ∀ᶠ y in 𝓝 x₀,
              (Mη.term 0).coefficient (y, ξ) = ContinuousLinearMap.id ℂ ℂ := by
            filter_upwards [hη] with y hy
            rw [← ClassicalSymbol.coefficient_principal,
              ClassicalSymbol.coefficient_principal_ofSpatialSchwartz_of_ne_zero _ _ hξ,
              testToSchwartzC_apply, hy, Complex.ofReal_one, one_smul]
          have hcd : ∀ w : Fin (k' + 1) → Fin n,
              coordinateDeriv (List.ofFn w) (fun y ↦ (Mη.term 0).coefficient (y, ξ)) x₀ = 0 :=
            fun w ↦ coordinateDeriv_eventuallyEq_const hconst (by simp)
          refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
          rw [hcd w, ContinuousLinearMap.comp_zero]
    rw [Finset.sum_congr rfl hinner]
    cases k with
    | zero =>
      simp only [Nat.sub_zero, and_true, ↓reduceIte, Finset.sum_ite_eq',
        Finset.mem_range, lt_add_one]
    | succ k' =>
      simp
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma smulLeftCLM_comp_smulLeftCLM_eq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (ψ η : 𝓓(Ω, ℝ)) (h : ∀ y, ψ y * η y = η y) :
    BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 (testToSchwartzC ψ) ∘L
        BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 (testToSchwartzC η) =
      BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 (testToSchwartzC η) := by
  ext1 u
  apply BesselPotentialSpace.ext
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (testToSchwartzC η).hasTemperateGrowth (testToSchwartzC ψ).hasTemperateGrowth]
  have hmul : ((testToSchwartzC η : CoordinateSpace n → ℂ) *
      (testToSchwartzC ψ : CoordinateSpace n → ℂ)) =
      (testToSchwartzC η : CoordinateSpace n → ℂ) := by
    ext x
    simp [mul_comm, ← Complex.ofReal_mul, h x]
  rw [hmul]

private lemma quantizeSobolev_comp_smulLeftCLM_testToSchwartzC {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {m : ℝ} (hm : m ≤ 0)
    (b : ClassicalSymbol n ℂ ℂ m) (hb : b.toSymbol.HasCompactSpatialSupport) (η : 𝓓(Ω, ℝ)) :
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        b.toSymbol.quantizeSobolev hb 0) ∘L
      BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) =
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m + 0)) ∘L
      (b.sharp (ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η))
        (hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC η)).toSymbol.quantizeSobolev
        (hasCompactSpatialSupport_sharp_testToSchwartzC b hb η) 0 := by
  let Mη := ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η)
  let hbη := hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC η
  have hMη : BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) ∘L
        Mη.toSymbol.quantizeSobolev hbη 0 := by
    rw [← Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM
      (V := ℂ) (hasCompactSupport_testToSchwartzC η) 0]
    congr 1
    exact quantizeSobolev_eq_of_symbol_eq
      (ClassicalSymbol.toSymbol_ofSpatialSchwartz (V := ℂ) (testToSchwartzC η)).symm _ _ 0
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [hMη, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (b.toSymbol.quantizeSobolev hb 0)
      (BesselPotentialSpace.inclusion _),
    ← Symbol.inclusion_comp_quantizeSobolev hb (by linarith : (0 : ℝ) ≤ 0 - 0),
    ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_inclusion,
    ← ContinuousLinearMap.comp_apply (b.toSymbol.quantizeSobolev hb (0 - 0)),
    Symbol.quantizeSobolev_sharp_algebra hb hbη 0, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.inclusion_inclusion]
  congr 1
  exact DFunLike.congr_fun (quantizeSobolev_eq_of_symbol_eq
    (ClassicalSymbol.toSymbol_sharp b Mη hbη).symm (hb.sharp hbη)
    (hasCompactSpatialSupport_sharp_testToSchwartzC b hb η) 0) u

private lemma term_eq_of_two_cutoffs {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} (hm : m ≤ 0)
    {x₀ ξ : CoordinateSpace n} (hx₀ : x₀ ∈ Ω) (hξ : ξ ≠ 0)
    {ψ₁ ψ₂ : 𝓓(Ω, ℝ)} (hψ₁ : ∀ᶠ y in 𝓝 x₀, ψ₁ y = 1) (hψ₂ : ∀ᶠ y in 𝓝 x₀, ψ₂ y = 1)
    {b₁ b₂ : ClassicalSymbol n ℂ ℂ m}
    (hb₁ : b₁.toSymbol.HasCompactSpatialSupport) (hb₂ : b₂.toSymbol.HasCompactSpatialSupport)
    (hSm₁ : IsRightSmoothingH0Op
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b₁.toSymbol.quantizeSobolev hb₁ 0))
    (hSm₂ : IsRightSmoothingH0Op
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₂) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b₂.toSymbol.quantizeSobolev hb₂ 0))
    (j : ℕ) :
    (b₁.term j).coefficient (x₀, ξ) = (b₂.term j).coefficient (x₀, ξ) := by
  have hnhds : {y | ψ₁ y = 1 ∧ ψ₂ y = 1} ∩ (Ω : Set (CoordinateSpace n)) ∈ 𝓝 x₀ :=
    Filter.inter_mem (hψ₁.and hψ₂) (Ω.isOpen.mem_nhds hx₀)
  rcases _root_.mem_nhds_iff.1 hnhds with ⟨U, hU_sub, hU_open, hx₀U⟩
  obtain ⟨η₀, hη_sm, -, hη_one, hη_supp, hη_tsupp⟩ :=
    isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hU_open
      (Set.singleton_subset_iff.mpr hx₀U)
  let η : 𝓓(Ω, ℝ) := ⟨η₀, hη_sm, hη_supp, hη_tsupp.trans (hU_sub.trans Set.inter_subset_right)⟩
  have hη_x₀ : ∀ᶠ y in 𝓝 x₀, η y = 1 := hη_one x₀ rfl
  have hψ₁η : ∀ y, ψ₁ y * η y = η y := fun y ↦ by
    by_cases hy : y ∈ tsupport (η : CoordinateSpace n → ℝ)
    · rw [(hU_sub (hη_tsupp hy)).1.1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hψ₂η : ∀ y, ψ₂ y * η y = η y := fun y ↦ by
    by_cases hy : y ∈ tsupport (η : CoordinateSpace n → ℝ)
    · rw [(hU_sub (hη_tsupp hy)).1.2, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  let Mη := ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η)
  let hbη := hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC η
  have hMη_op : BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) ∘L
        Mη.toSymbol.quantizeSobolev hbη 0 := by
    rw [← Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM
      (V := ℂ) (hasCompactSupport_testToSchwartzC η) 0]
    congr 1
    exact quantizeSobolev_eq_of_symbol_eq
      (ClassicalSymbol.toSymbol_ofSpatialSchwartz (V := ℂ) (testToSchwartzC η)).symm _ _ 0
  have hSm₁' := hSm₁.comp_quantizeSobolev (by norm_num : (0 : ℝ) ≤ 0) Mη.toSymbol hbη
  have hSm₂' := hSm₂.comp_quantizeSobolev (by norm_num : (0 : ℝ) ≤ 0) Mη.toSymbol hbη
  rw [← hMη_op, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    smulLeftCLM_comp_smulLeftCLM_eq ψ₁ η hψ₁η,
    quantizeSobolev_comp_smulLeftCLM_testToSchwartzC hm b₁ hb₁ η] at hSm₁'
  rw [← hMη_op, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    smulLeftCLM_comp_smulLeftCLM_eq ψ₂ η hψ₂η,
    quantizeSobolev_comp_smulLeftCLM_testToSchwartzC hm b₂ hb₂ η] at hSm₂'
  have hSm_diff := hSm₂'.sub hSm₁'
  have hcancel :
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m + 0)) ∘L
          (b₂.sharp Mη hbη).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_sharp_testToSchwartzC b₂ hb₂ η) 0) -
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m + 0)) ∘L
          (b₁.sharp Mη hbη).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_sharp_testToSchwartzC b₁ hb₁ η) 0) =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m + 0)) ∘L
          (b₁.sharp Mη hbη).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_sharp_testToSchwartzC b₁ hb₁ η) 0 -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m + 0)) ∘L
          (b₂.sharp Mη hbη).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_sharp_testToSchwartzC b₂ hb₂ η) 0 := by
    abel
  rw [hcancel] at hSm_diff
  have hterm_eq := term_eq_of_sub_isRightSmoothingH0Op (by linarith : m + 0 ≤ 0)
    (b₁.sharp Mη hbη) (b₂.sharp Mη hbη)
    (hasCompactSpatialSupport_sharp_testToSchwartzC b₁ hb₁ η)
    (hasCompactSpatialSupport_sharp_testToSchwartzC b₂ hb₂ η) hSm_diff j
  rw [← quantizeSobolev_sharp_ofSpatialSchwartz_eq_term b₁ η hbη hξ hη_x₀ j,
    ← quantizeSobolev_sharp_ofSpatialSchwartz_eq_term b₂ η hbη hξ hη_x₀ j, hterm_eq]

end LocalizedSymbols

/-! ### 2. Canonical Interior Symbol Coefficients and Smoothness -/

section CanonicalCoeff

/-- Canonical `j`-th homogeneous symbol coefficient `a_{m-j}(x, ξ)` of an operator `T` with
`HasInteriorRightSymbol Ω T m hm`, equal to `0` when `x ∉ Ω` or `ξ = 0`. -/
def interiorSymbolCoeff {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : HasInteriorRightSymbol Ω T m hm) (j : ℕ) (x ξ : CoordinateSpace n) : ℂ := by
  classical
  exact if hx : x ∈ Ω ∧ ξ ≠ 0 then
    let ψ := (exists_interior_cutoff_of_compact isCompact_singleton
      (Set.singleton_subset_iff.mpr hx.1)).choose
    let b := (hT ψ).choose_spec.choose
    (b.term j).coefficient (x, ξ) 1
  else 0

/-- For any interior cutoff `ψ` equal to `1` near `x ∈ Ω` and any local classical symbol
representative `b` for `T ∘ M_ψ`, `interiorSymbolCoeff hT j x ξ` equals `(b.term j).coefficient
(x, ξ) 1` at every nonzero frequency `ξ ≠ 0`. -/
theorem interiorSymbolCoeff_eq_term {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : HasInteriorRightSymbol Ω T m hm) (j : ℕ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0)
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ᶠ y in 𝓝 x, ψ y = 1)
    {b : ClassicalSymbol n ℂ ℂ m} (hb : b.toSymbol.HasCompactSpatialSupport)
    (hSm : IsRightSmoothingH0Op
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0)) :
    interiorSymbolCoeff hT j x ξ = (b.term j).coefficient (x, ξ) 1 := by
  unfold interiorSymbolCoeff
  split_ifs with hcond
  · let ψ₀ := (exists_interior_cutoff_of_compact isCompact_singleton
      (Set.singleton_subset_iff.mpr hcond.1)).choose
    have hψ₀ : ∀ᶠ y in 𝓝 x, ψ₀ y = 1 :=
      (exists_interior_cutoff_of_compact isCompact_singleton
        (Set.singleton_subset_iff.mpr hcond.1)).choose_spec.1 x rfl
    let b₀ := (hT ψ₀).choose_spec.choose
    have hb₀ : b₀.toSymbol.HasCompactSpatialSupport := (hT ψ₀).choose_spec.choose_spec.choose
    have hSm₀ : IsRightSmoothingH0Op
        (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₀) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            b₀.toSymbol.quantizeSobolev hb₀ 0) :=
      (hT ψ₀).choose_spec.choose_spec.choose_spec.2.2.2
    exact congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f 1)
      (term_eq_of_two_cutoffs hm hx hξ hψ₀ hψ hb₀ hb hSm₀ hSm j)
  · exact absurd ⟨hx, hξ⟩ hcond

/-- `interiorSymbolCoeff` does not depend on the proof of `HasInteriorRightSymbol` or `m ≤ 0`. -/
theorem interiorSymbolCoeff_congr {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm₁ hm₂ : m ≤ 0}
    (hT₁ : HasInteriorRightSymbol Ω T m hm₁) (hT₂ : HasInteriorRightSymbol Ω T m hm₂)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff hT₁ j x ξ = interiorSymbolCoeff hT₂ j x ξ := by
  have h : hm₁ = hm₂ := Subsingleton.elim hm₁ hm₂
  subst h
  rfl

/-- `interiorSymbolCoeff` vanishes outside `Ω` and at zero frequency `ξ = 0`. -/
theorem interiorSymbolCoeff_eq_zero_of_notMem_or_zero {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {T : L2Space Ω →L[ℝ] L2Space Ω}
    {m : ℝ} {hm : m ≤ 0} (hT : HasInteriorRightSymbol Ω T m hm)
    (j : ℕ) {x ξ : CoordinateSpace n} (h : x ∉ Ω ∨ ξ = 0) :
    interiorSymbolCoeff hT j x ξ = 0 := by
  classical
  rcases h with hx | rfl
  · simp [interiorSymbolCoeff, hx]
  · simp [interiorSymbolCoeff]

/-- For every nonzero frequency `ξ ≠ 0`, `x ↦ interiorSymbolCoeff hT j x ξ` is `C^∞` on `Ω`. -/
theorem contDiffOn_interiorSymbolCoeff {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : HasInteriorRightSymbol Ω T m hm) (j : ℕ)
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ interiorSymbolCoeff hT j x ξ) (Ω : Set (CoordinateSpace n)) := by
  intro x₀ hx₀
  obtain ⟨ψ, hψ_one, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx₀)
  obtain ⟨-, b, hb, -, -, -, hSm⟩ := hT ψ
  have hev : (fun y ↦ interiorSymbolCoeff hT j y ξ) =ᶠ[𝓝 x₀]
      fun y ↦ (b.term j).coefficient (y, ξ) 1 := by
    filter_upwards [Ω.isOpen.mem_nhds hx₀, (hψ_one x₀ rfl).eventually_nhds] with y hyΩ hyψ
    exact interiorSymbolCoeff_eq_term hT j hyΩ hξ hyψ hb hSm
  have hcoeff : ContDiffAt ℝ ∞ (b.term j).coefficient (x₀, ξ) :=
    (b.term j).contDiffOn_coefficient.contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hξ)
  have hslice : ContDiffAt ℝ ∞ (fun y ↦ (b.term j).coefficient (y, ξ) 1) x₀ :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).contDiff.contDiffAt.comp x₀
      (hcoeff.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
  exact (hslice.congr_of_eventuallyEq hev).contDiffWithinAt

end CanonicalCoeff

/-! ### 3. Algebraic Closure, Multiplication Operators, and Symbol Composition -/

section AlgebraAndComposition

/-- The zero operator has a localized interior classical symbol of every nonpositive order
`m ≤ 0`. -/
theorem HasInteriorRightSymbol.zero {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (m : ℝ) (hm : m ≤ 0) : HasInteriorRightSymbol Ω 0 m hm := fun ψ ↦
  ⟨∅, 0, by rw [ClassicalSymbol.toSymbol_zero]; exact Symbol.hasCompactSpatialSupport_zero,
    isCompact_empty, Set.empty_subset _, fun _ _ _ ↦ by simp, by
      rw [map_zero, ContinuousLinearMap.zero_comp, zero_sub,
        quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_zero) _
          Symbol.hasCompactSpatialSupport_zero 0,
        Symbol.quantizeSobolev_zero, ContinuousLinearMap.comp_zero, neg_zero]
      exact IsRightSmoothingH0Op.zero⟩

/-- All canonical interior symbol coefficients of the zero operator vanish. -/
@[simp]
theorem interiorSymbolCoeff_zero {n : ℕ} (Ω : Opens (CoordinateSpace n)) (m : ℝ) (hm : m ≤ 0)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (HasInteriorRightSymbol.zero Ω m hm) j x ξ = 0 := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨ψ, hψ, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    have h0 : (0 : ClassicalSymbol n ℂ ℂ m).toSymbol.HasCompactSpatialSupport := by
      rw [ClassicalSymbol.toSymbol_zero]; exact Symbol.hasCompactSpatialSupport_zero
    have hSm : IsRightSmoothingH0Op
        (extendComplexOp Ω 0 ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            (0 : ClassicalSymbol n ℂ ℂ m).toSymbol.quantizeSobolev h0 0) := by
      rw [map_zero, ContinuousLinearMap.zero_comp, zero_sub,
        quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_zero) _
          Symbol.hasCompactSpatialSupport_zero 0,
        Symbol.quantizeSobolev_zero, ContinuousLinearMap.comp_zero, neg_zero]
      exact IsRightSmoothingH0Op.zero
    rw [interiorSymbolCoeff_eq_term _ j h.1 h.2 (hψ x rfl) h0 hSm, ClassicalSymbol.term_zero,
      HomogeneousSymbol.coefficient_zero, Pi.zero_apply, zero_apply]
  · exact interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ j
      ((not_and_or.mp h).imp_right not_ne_iff.mp)

/-- Sum of operators with localized interior classical symbols of order `m ≤ 0`. -/
theorem HasInteriorRightSymbol.add {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm) (h₂ : HasInteriorRightSymbol Ω T₂ m hm) :
    HasInteriorRightSymbol Ω (T₁ + T₂) m hm := fun ψ ↦ by
  obtain ⟨K₁, b₁, hb₁, hK₁, hK₁Ω, hK₁z, hSm₁⟩ := h₁ ψ
  obtain ⟨K₂, b₂, hb₂, hK₂, hK₂Ω, hK₂z, hSm₂⟩ := h₂ ψ
  have hb : (b₁ + b₂).toSymbol.HasCompactSpatialSupport := by
    rw [ClassicalSymbol.toSymbol_add]; exact hb₁.add hb₂
  refine ⟨K₁ ∪ K₂, b₁ + b₂, hb, hK₁.union hK₂, Set.union_subset hK₁Ω hK₂Ω,
    fun x hx ξ ↦ by
      rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add, Pi.add_apply,
        hK₁z x (fun h ↦ hx (Or.inl h)), hK₂z x (fun h ↦ hx (Or.inr h)), add_zero], ?_⟩
  have hsub : extendComplexOp Ω (T₁ + T₂) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        (b₁ + b₂).toSymbol.quantizeSobolev hb 0 =
      (extendComplexOp Ω T₁ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b₁.toSymbol.quantizeSobolev hb₁ 0) +
      (extendComplexOp Ω T₂ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b₂.toSymbol.quantizeSobolev hb₂ 0) := by
    rw [map_add, ContinuousLinearMap.add_comp,
      quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_add b₁ b₂) hb (hb₁.add hb₂) 0,
      Symbol.quantizeSobolev_add hb₁ hb₂ (hb₁.add hb₂) 0, ContinuousLinearMap.comp_add]
    abel
  rw [hsub]
  exact hSm₁.add hSm₂

/-- Canonical interior symbol coefficients are additive. -/
theorem interiorSymbolCoeff_add {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm) (h₂ : HasInteriorRightSymbol Ω T₂ m hm)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (h₁.add h₂) j x ξ =
      interiorSymbolCoeff h₁ j x ξ + interiorSymbolCoeff h₂ j x ξ := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨ψ, hψ, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    obtain ⟨-, b₁, hb₁, -, -, -, hSm₁⟩ := h₁ ψ
    obtain ⟨-, b₂, hb₂, -, -, -, hSm₂⟩ := h₂ ψ
    have hb : (b₁ + b₂).toSymbol.HasCompactSpatialSupport := by
      rw [ClassicalSymbol.toSymbol_add]; exact hb₁.add hb₂
    have hSm : IsRightSmoothingH0Op
        (extendComplexOp Ω (T₁ + T₂) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            (b₁ + b₂).toSymbol.quantizeSobolev hb 0) := by
      rw [map_add, ContinuousLinearMap.add_comp,
        quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_add b₁ b₂) hb (hb₁.add hb₂) 0,
        Symbol.quantizeSobolev_add hb₁ hb₂ (hb₁.add hb₂) 0, ContinuousLinearMap.comp_add]
      convert hSm₁.add hSm₂ using 1
      abel
    rw [interiorSymbolCoeff_eq_term (h₁.add h₂) j h.1 h.2 (hψ x rfl) hb hSm,
      interiorSymbolCoeff_eq_term h₁ j h.1 h.2 (hψ x rfl) hb₁ hSm₁,
      interiorSymbolCoeff_eq_term h₂ j h.1 h.2 (hψ x rfl) hb₂ hSm₂,
      ClassicalSymbol.term_add, HomogeneousSymbol.coefficient_add, Pi.add_apply, add_apply]
  · simp [interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ j
      ((not_and_or.mp h).imp_right not_ne_iff.mp)]

/-- Real scalar multiple of an operator with a localized interior classical symbol. -/
theorem HasInteriorRightSymbol.smul {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0} (c : ℝ)
    (hT : HasInteriorRightSymbol Ω T m hm) :
    HasInteriorRightSymbol Ω (c • T) m hm := fun ψ ↦ by
  obtain ⟨K, b, hb, hK, hKΩ, hKz, hSm⟩ := hT ψ
  have hcb : ((c : ℂ) • b).toSymbol.HasCompactSpatialSupport := by
    rw [ClassicalSymbol.toSymbol_smul]; exact hb.smul (c : ℂ)
  refine ⟨K, (c : ℂ) • b, hcb, hK, hKΩ, fun x hx ξ ↦ by
    rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul, Pi.smul_apply, hKz x hx,
      smul_zero], ?_⟩
  have hsub : extendComplexOp Ω (c • T) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        ((c : ℂ) • b).toSymbol.quantizeSobolev hcb 0 =
      (c : ℂ) • (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0) := by
    rw [map_smul, ContinuousLinearMap.smul_comp, ← algebraMap_smul ℂ c, Complex.coe_algebraMap,
      quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_smul (c := (c : ℂ)) (a := b))
        hcb (hb.smul (c : ℂ)) 0,
      Symbol.quantizeSobolev_smul hb (c : ℂ) (hb.smul (c : ℂ)) 0,
      ContinuousLinearMap.comp_smul, ← smul_sub]
  rw [hsub]
  exact hSm.smul (c : ℂ)

/-- Canonical interior symbol coefficients are real-linear in the operator. -/
theorem interiorSymbolCoeff_smul {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0} (c : ℝ)
    (hT : HasInteriorRightSymbol Ω T m hm) (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hT.smul c) j x ξ = (c : ℂ) * interiorSymbolCoeff hT j x ξ := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨ψ, hψ, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    obtain ⟨-, b, hb, -, -, -, hSm⟩ := hT ψ
    have hcb : ((c : ℂ) • b).toSymbol.HasCompactSpatialSupport := by
      rw [ClassicalSymbol.toSymbol_smul]; exact hb.smul (c : ℂ)
    have hSmc : IsRightSmoothingH0Op
        (extendComplexOp Ω (c • T) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            ((c : ℂ) • b).toSymbol.quantizeSobolev hcb 0) := by
      rw [map_smul, ContinuousLinearMap.smul_comp, ← algebraMap_smul ℂ c, Complex.coe_algebraMap,
        quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_smul (c := (c : ℂ)) (a := b))
          hcb (hb.smul (c : ℂ)) 0,
        Symbol.quantizeSobolev_smul hb (c : ℂ) (hb.smul (c : ℂ)) 0,
        ContinuousLinearMap.comp_smul, ← smul_sub]
      exact hSm.smul (c : ℂ)
    rw [interiorSymbolCoeff_eq_term (hT.smul c) j h.1 h.2 (hψ x rfl) hcb hSmc,
      interiorSymbolCoeff_eq_term hT j h.1 h.2 (hψ x rfl) hb hSm,
      ClassicalSymbol.term_smul, HomogeneousSymbol.coefficient_smul, Pi.smul_apply,
      smul_apply, smul_eq_mul]
  · simp [interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ j
      ((not_and_or.mp h).imp_right not_ne_iff.mp)]

private lemma interiorSymbolCoeff_cast {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0} (hT : T₁ = T₂)
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm) (h₂ : HasInteriorRightSymbol Ω T₂ m hm)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff h₁ j x ξ = interiorSymbolCoeff h₂ j x ξ := by
  subst hT
  exact interiorSymbolCoeff_congr h₁ h₂ j x ξ

/-- Negation of an operator with a localized interior classical symbol. -/
theorem HasInteriorRightSymbol.neg {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : HasInteriorRightSymbol Ω T m hm) :
    HasInteriorRightSymbol Ω (-T) m hm := by
  rw [← neg_one_smul ℝ T]
  exact hT.smul (-1)

/-- Canonical interior symbol coefficients respect operator negation. -/
theorem interiorSymbolCoeff_neg {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : HasInteriorRightSymbol Ω T m hm) (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff hT.neg j x ξ = -interiorSymbolCoeff hT j x ξ := by
  rw [interiorSymbolCoeff_cast (neg_one_smul ℝ T).symm hT.neg (hT.smul (-1)),
    interiorSymbolCoeff_smul (-1) hT]
  simp

/-- Difference of operators with localized interior classical symbols of order `m ≤ 0`. -/
theorem HasInteriorRightSymbol.sub {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm) (h₂ : HasInteriorRightSymbol Ω T₂ m hm) :
    HasInteriorRightSymbol Ω (T₁ - T₂) m hm := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Canonical interior symbol coefficients respect operator subtraction. -/
theorem interiorSymbolCoeff_sub {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm) (h₂ : HasInteriorRightSymbol Ω T₂ m hm)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (h₁.sub h₂) j x ξ =
      interiorSymbolCoeff h₁ j x ξ - interiorSymbolCoeff h₂ j x ξ := by
  rw [interiorSymbolCoeff_cast (sub_eq_add_neg T₁ T₂) (h₁.sub h₂) (h₁.add h₂.neg),
    interiorSymbolCoeff_add h₁ h₂.neg, interiorSymbolCoeff_neg h₂, ← sub_eq_add_neg]

/-- Order inclusion for localized interior classical symbols by integer order shifts
`m' = m - k`. -/
theorem HasInteriorRightSymbol.of_order_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m' m : ℝ} {hm' : m' ≤ 0} (hm : m ≤ 0)
    (k : ℕ) (hk : m' = m - k) (hT : HasInteriorRightSymbol Ω T m' hm') :
    HasInteriorRightSymbol Ω T m hm := fun ψ ↦ by
  obtain ⟨K, b, hb, hK, hKΩ, hKz, hSm⟩ := hT ψ
  let b' := ClassicalSymbol.inclusion k hk b
  have hb' : b'.toSymbol.HasCompactSpatialSupport := by
    rw [ClassicalSymbol.toSymbol_inclusion]; exact hb.inclusion _
  refine ⟨K, b', hb', hK, hKΩ, fun x hx ξ ↦ by
    rw [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion, hKz x hx], ?_⟩
  have hop : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        b'.toSymbol.quantizeSobolev hb' 0 =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m') ∘L
        b.toSymbol.quantizeSobolev hb 0 := by
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply]
    rw [quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_inclusion k hk b) hb'
        (hb.inclusion _) 0,
      Symbol.quantizeSobolev_inclusion_algebra _ hb 0, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_inclusion]
  rwa [hop]

/-- Under order inclusion `m' = m - k`, the canonical interior symbol coefficients shift by `k`. -/
theorem interiorSymbolCoeff_of_order_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m' m : ℝ} {hm' : m' ≤ 0} (hm : m ≤ 0)
    (k : ℕ) (hk : m' = m - k) (hT : HasInteriorRightSymbol Ω T m' hm')
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hT.of_order_le hm k hk) j x ξ =
      if k ≤ j then interiorSymbolCoeff hT (j - k) x ξ else 0 := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨ψ, hψ, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    obtain ⟨-, b, hb, -, -, -, hSm⟩ := hT ψ
    let b' := ClassicalSymbol.inclusion k hk b
    have hb' : b'.toSymbol.HasCompactSpatialSupport := by
      rw [ClassicalSymbol.toSymbol_inclusion]; exact hb.inclusion _
    have hop : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b'.toSymbol.quantizeSobolev hb' 0 =
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m') ∘L
          b.toSymbol.quantizeSobolev hb 0 := by
      ext u : 1
      simp only [ContinuousLinearMap.comp_apply]
      rw [quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_inclusion k hk b) hb'
          (hb.inclusion _) 0,
        Symbol.quantizeSobolev_inclusion_algebra _ hb 0, ContinuousLinearMap.comp_apply,
        BesselPotentialSpace.inclusion_inclusion]
    rw [interiorSymbolCoeff_eq_term (hT.of_order_le hm k hk) j h.1 h.2 (hψ x rfl) hb'
        (hop ▸ hSm)]
    split_ifs with hkj
    · rw [interiorSymbolCoeff_eq_term hT (j - k) h.1 h.2 (hψ x rfl) hb hSm]
      dsimp only [b']
      rw [ClassicalSymbol.term_inclusion]
      split_ifs
      rw [HomogeneousSymbol.coefficient_castDegree]
    · dsimp only [b']
      rw [ClassicalSymbol.term_inclusion]
      split_ifs
      simp
  · simp [interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ _
      ((not_and_or.mp h).imp_right not_ne_iff.mp)]

private lemma hasCompactSpatialSupport_ofSpatialSchwartz_mulSmoothSchwartz {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (k : SmoothOnClosure Ω) (ψ : 𝓓(Ω, ℝ)) :
    (ClassicalSymbol.ofSpatialSchwartz ℂ
      (mulSmoothSchwartz k ψ)).toSymbol.HasCompactSpatialSupport := by
  rw [ClassicalSymbol.toSymbol_ofSpatialSchwartz]
  exact Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ
    (hasCompactSupport_mulSmoothSchwartz k ψ)

private lemma isRightSmoothingH0Op_mulL2_sub {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n)))) (ψ : 𝓓(Ω, ℝ)) :
    IsRightSmoothingH0Op
      (extendComplexOp Ω (mulL2 hk) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) ∘L
          (ClassicalSymbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k ψ)).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_ofSpatialSchwartz_mulSmoothSchwartz k ψ) 0) := by
  rw [extendComplexOp_mulL2_eq_smulLeftCLM k hk ψ,
    ← Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM
      (V := ℂ) (hasCompactSupport_mulSmoothSchwartz k ψ) 0]
  have hquant :
      (ClassicalSymbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k ψ)).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_ofSpatialSchwartz_mulSmoothSchwartz k ψ) 0 =
        (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k ψ)).quantizeSobolev
          (Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ
            (hasCompactSupport_mulSmoothSchwartz k ψ)) 0 :=
    quantizeSobolev_eq_of_symbol_eq
      (ClassicalSymbol.toSymbol_ofSpatialSchwartz (V := ℂ) (mulSmoothSchwartz k ψ)) _ _ 0
  rw [hquant, sub_self]
  exact IsRightSmoothingH0Op.zero

/-- Smooth `L^∞(Ω)` multiplication by `k : SmoothOnClosure Ω` has localized interior classical
symbol of order `0`. -/
theorem HasInteriorRightSymbol.mulL2 {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n)))) :
    HasInteriorRightSymbol Ω (mulL2 hk) 0 le_rfl := fun ψ ↦
  ⟨tsupport (ψ : CoordinateSpace n → ℝ),
    ClassicalSymbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k ψ),
    hasCompactSpatialSupport_ofSpatialSchwartz_mulSmoothSchwartz k ψ,
    ψ.hasCompactSupport.isCompact, ψ.tsupport_subset,
    fun x hx ξ ↦ by
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [ClassicalSymbol.toSymbol_ofSpatialSchwartz, hψ0],
    isRightSmoothingH0Op_mulL2_sub k hk ψ⟩

/-- The principal interior symbol (`j = 0`) of `mulL2 hk` at `x ∈ Ω`, `ξ ≠ 0` is `k.eval x`. -/
theorem interiorSymbolCoeff_mulL2_zero {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n))))
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (HasInteriorRightSymbol.mulL2 k hk) 0 x ξ = (k.eval x : ℂ) := by
  obtain ⟨ψ, hψ, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  rw [interiorSymbolCoeff_eq_term _ 0 hx hξ (hψ x rfl)
      (hasCompactSpatialSupport_ofSpatialSchwartz_mulSmoothSchwartz k ψ)
      (isRightSmoothingH0Op_mulL2_sub k hk ψ),
    ← ClassicalSymbol.coefficient_principal,
    ClassicalSymbol.coefficient_principal_ofSpatialSchwartz_of_ne_zero _ _ hξ]
  simp [(hψ x rfl).self_of_nhds]

/-- All subleading homogeneous terms (`j + 1`) of `mulL2 hk` vanish identically. -/
@[simp]
theorem interiorSymbolCoeff_mulL2_succ {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (k : SmoothOnClosure Ω)
    (hk : MemLp k.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n))))
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (HasInteriorRightSymbol.mulL2 k hk) (j + 1) x ξ = 0 := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨ψ, hψ, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    rw [interiorSymbolCoeff_eq_term _ (j + 1) h.1 h.2 (hψ x rfl)
        (hasCompactSpatialSupport_ofSpatialSchwartz_mulSmoothSchwartz k ψ)
        (isRightSmoothingH0Op_mulL2_sub k hk ψ),
      ClassicalSymbol.term_ofSpatialSchwartz_succ, HomogeneousSymbol.coefficient_zero,
      Pi.zero_apply, zero_apply]
  · exact interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ (j + 1)
      ((not_and_or.mp h).imp_right not_ne_iff.mp)

private lemma quantizeSobolev_comp_quantizeSobolev {n : ℕ} {m₁ m₂ : ℝ}
    (hm₁ : m₁ ≤ 0) (hm₂ : m₂ ≤ 0)
    (b₁ : ClassicalSymbol n ℂ ℂ m₁) (hb₁ : b₁.toSymbol.HasCompactSpatialSupport)
    (b₂ : ClassicalSymbol n ℂ ℂ m₂) (hb₂ : b₂.toSymbol.HasCompactSpatialSupport)
    (hb : (b₁.sharp b₂ hb₂).toSymbol.HasCompactSpatialSupport) :
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₁) ∘L
        b₁.toSymbol.quantizeSobolev hb₁ 0) ∘L
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₂) ∘L
        b₂.toSymbol.quantizeSobolev hb₂ 0) =
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m₁ + m₂)) ∘L
      (b₁.sharp b₂ hb₂).toSymbol.quantizeSobolev hb 0 := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (b₁.toSymbol.quantizeSobolev hb₁ 0)
      (BesselPotentialSpace.inclusion _),
    ← Symbol.inclusion_comp_quantizeSobolev hb₁ (by linarith : (0 : ℝ) ≤ 0 - m₂),
    ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_inclusion,
    ← ContinuousLinearMap.comp_apply (b₁.toSymbol.quantizeSobolev hb₁ (0 - m₂)),
    Symbol.quantizeSobolev_sharp_algebra hb₁ hb₂ 0, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.inclusion_inclusion]
  congr 1
  exact DFunLike.congr_fun (quantizeSobolev_eq_of_symbol_eq
    (ClassicalSymbol.toSymbol_sharp b₁ b₂ hb₂).symm (hb₁.sharp hb₂) hb 0) u

/-- Composition of operators with localized interior classical symbols of orders `m₁, m₂ ≤ 0` has
a localized interior classical symbol of order `m₁ + m₂`. -/
theorem HasInteriorRightSymbol.comp {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m₁ m₂ : ℝ} {hm₁ : m₁ ≤ 0} {hm₂ : m₂ ≤ 0}
    (hT₁ : HasInteriorRightSymbol Ω T₁ m₁ hm₁) (hT₂ : HasInteriorRightSymbol Ω T₂ m₂ hm₂) :
    HasInteriorRightSymbol Ω (T₁ ∘L T₂) (m₁ + m₂) (add_nonpos hm₁ hm₂) := fun ψ ↦ by
  obtain ⟨K₂, b₂, hb₂, hK₂, hK₂Ω, hK₂z, hSm₂⟩ := hT₂ ψ
  obtain ⟨η, hη_one, -⟩ := exists_interior_cutoff_of_compact hK₂ hK₂Ω
  obtain ⟨K₁, b₁, hb₁, hK₁, hK₁Ω, hK₁z, hSm₁⟩ := hT₁ η
  have hb : (b₁.sharp b₂ hb₂).toSymbol.HasCompactSpatialSupport := by
    rw [ClassicalSymbol.toSymbol_sharp]; exact hb₁.sharp hb₂
  refine ⟨K₁, b₁.sharp b₂ hb₂, hb, hK₁, hK₁Ω, fun x hx ξ ↦ ?_, ?_⟩
  · rw [ClassicalSymbol.toSymbol_sharp]
    exact coefficient_sharp_eq_zero_of_notMem hb₂ hK₁z hx ξ
  · have hη_eq : ∀ x ∈ K₂, η x = 1 := fun x hx ↦ (hη_one x hx).self_of_nhds
    have hMη := smulLeftCLM_comp_quantizeSobolev_eq_self (by linarith : (0 : ℝ) ≤ 0 - m₂)
      hb₂ hK₂z hη_eq
    have hcomp := quantizeSobolev_comp_quantizeSobolev hm₁ hm₂ b₁ hb₁ b₂ hb₂ hb
    have hsum :
        extendComplexOp Ω (T₁ ∘L T₂) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m₁ + m₂)) ∘L
            (b₁.sharp b₂ hb₂).toSymbol.quantizeSobolev hb 0 =
        extendComplexOp Ω T₁ ∘L
            (extendComplexOp Ω T₂ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
              BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₂) ∘L
                b₂.toSymbol.quantizeSobolev hb₂ 0) +
          (extendComplexOp Ω T₁ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) -
            BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₁) ∘L
              b₁.toSymbol.quantizeSobolev hb₁ 0) ∘L
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₂) ∘L
              b₂.toSymbol.quantizeSobolev hb₂ 0) := by
      rw [extendComplexOp_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc (extendComplexOp Ω T₁),
        ContinuousLinearMap.comp_assoc (extendComplexOp Ω T₁), hMη, hcomp]
      abel
    rw [hsum]
    exact (hSm₂.comp_left (extendComplexOp Ω T₁)).add
      (hSm₁.comp_quantizeSobolev hm₂ b₂.toSymbol hb₂)

private lemma clm_ℂ_ext_one {f g : ℂ →L[ℂ] ℂ} (h : f 1 = g 1) : f = g :=
  ContinuousLinearMap.ext fun z ↦ by
    rw [← mul_one z, ← smul_eq_mul z 1, map_smul, map_smul, h]

/-- At any `x ∈ Ω` and `ξ ≠ 0`, the `k`-th canonical interior symbol coefficient of `T₁ ∘L T₂`
equals `(sharpTerms b₁.term b₂.term k).coefficient (x, ξ) 1` for any local classical symbol
representatives `b₁, b₂` of `T₁, T₂` on cutoffs `ψ₁, ψ₂` equal to `1` near `x`. -/
theorem interiorSymbolCoeff_comp {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m₁ m₂ : ℝ} {hm₁ : m₁ ≤ 0} {hm₂ : m₂ ≤ 0}
    (hT₁ : HasInteriorRightSymbol Ω T₁ m₁ hm₁) (hT₂ : HasInteriorRightSymbol Ω T₂ m₂ hm₂)
    (k : ℕ) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0)
    {ψ₁ ψ₂ : 𝓓(Ω, ℝ)} (hψ₁ : ∀ᶠ y in 𝓝 x, ψ₁ y = 1) (hψ₂ : ∀ᶠ y in 𝓝 x, ψ₂ y = 1)
    {b₁ : ClassicalSymbol n ℂ ℂ m₁} (hb₁ : b₁.toSymbol.HasCompactSpatialSupport)
    (hSm₁ : IsRightSmoothingH0Op
      (extendComplexOp Ω T₁ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₁) ∘L
          b₁.toSymbol.quantizeSobolev hb₁ 0))
    {b₂ : ClassicalSymbol n ℂ ℂ m₂} (hb₂ : b₂.toSymbol.HasCompactSpatialSupport)
    (hSm₂ : IsRightSmoothingH0Op
      (extendComplexOp Ω T₂ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₂) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₂) ∘L
          b₂.toSymbol.quantizeSobolev hb₂ 0)) :
    interiorSymbolCoeff (hT₁.comp hT₂) k x ξ =
      (ClassicalSymbol.sharpTerms b₁.term b₂.term k).coefficient (x, ξ) 1 := by
  obtain ⟨ψ₀, hψ₀, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨K₂, b₂₀, hb₂₀, hK₂, hK₂Ω, hK₂z, hSm₂₀⟩ := hT₂ ψ₀
  obtain ⟨η₀, hη₀_one, -⟩ := exists_interior_cutoff_of_compact
    (hK₂.union isCompact_singleton) (Set.union_subset hK₂Ω (Set.singleton_subset_iff.mpr hx))
  obtain ⟨-, b₁₀, hb₁₀, -, -, -, hSm₁₀⟩ := hT₁ η₀
  have hb₀ : (b₁₀.sharp b₂₀ hb₂₀).toSymbol.HasCompactSpatialSupport := by
    rw [ClassicalSymbol.toSymbol_sharp]; exact hb₁₀.sharp hb₂₀
  have hSm₀ : IsRightSmoothingH0Op
      (extendComplexOp Ω (T₁ ∘L T₂) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₀) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m₁ + m₂)) ∘L
          (b₁₀.sharp b₂₀ hb₂₀).toSymbol.quantizeSobolev hb₀ 0) := by
    have hη_eq : ∀ y ∈ K₂, η₀ y = 1 := fun y hy ↦ (hη₀_one y (Or.inl hy)).self_of_nhds
    have hMη := smulLeftCLM_comp_quantizeSobolev_eq_self (by linarith : (0 : ℝ) ≤ 0 - m₂)
      hb₂₀ hK₂z hη_eq
    have hcomp := quantizeSobolev_comp_quantizeSobolev hm₁ hm₂ b₁₀ hb₁₀ b₂₀ hb₂₀ hb₀
    have hsum :
        extendComplexOp Ω (T₁ ∘L T₂) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₀) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m₁ + m₂)) ∘L
            (b₁₀.sharp b₂₀ hb₂₀).toSymbol.quantizeSobolev hb₀ 0 =
        extendComplexOp Ω T₁ ∘L
            (extendComplexOp Ω T₂ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₀) -
              BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₂) ∘L
                b₂₀.toSymbol.quantizeSobolev hb₂₀ 0) +
          (extendComplexOp Ω T₁ ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η₀) -
            BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₁) ∘L
              b₁₀.toSymbol.quantizeSobolev hb₁₀ 0) ∘L
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m₂) ∘L
              b₂₀.toSymbol.quantizeSobolev hb₂₀ 0) := by
      rw [extendComplexOp_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc (extendComplexOp Ω T₁),
        ContinuousLinearMap.comp_assoc (extendComplexOp Ω T₁), hMη, hcomp]
      abel
    rw [hsum]
    exact (hSm₂₀.comp_left (extendComplexOp Ω T₁)).add
      (hSm₁₀.comp_quantizeSobolev hm₂ b₂₀.toSymbol hb₂₀)
  rw [interiorSymbolCoeff_eq_term (hT₁.comp hT₂) k hx hξ (hψ₀ x rfl) hb₀ hSm₀,
    ClassicalSymbol.term_sharp, ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm,
    ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm]
  have h1 : ∀ i, ∀ ζ ≠ 0, (b₁₀.term i).coefficient (x, ζ) = (b₁.term i).coefficient (x, ζ) :=
    fun i ζ hζ ↦ clm_ℂ_ext_one <| by
      rw [← interiorSymbolCoeff_eq_term hT₁ i hx hζ (hη₀_one x (Or.inr rfl)) hb₁₀ hSm₁₀,
        interiorSymbolCoeff_eq_term hT₁ i hx hζ hψ₁ hb₁ hSm₁]
  have h2 : ∀ j, ∀ᶠ y in 𝓝 x,
      (b₂₀.term j).coefficient (y, ξ) = (b₂.term j).coefficient (y, ξ) := fun j ↦ by
    filter_upwards [Ω.isOpen.mem_nhds hx, (hψ₀ x rfl).eventually_nhds,
      hψ₂.eventually_nhds] with y hyΩ hy₀ hy₂
    exact clm_ℂ_ext_one <| by
      rw [← interiorSymbolCoeff_eq_term hT₂ j hyΩ hξ hy₀ hb₂₀ hSm₂₀,
        interiorSymbolCoeff_eq_term hT₂ j hyΩ hξ hy₂ hb₂ hSm₂]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coefficient_sharpTerm_term, coefficient_sharpTerm_term]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HomogeneousSymbol.coefficient_sharpTerm _ _ r hξ,
    HomogeneousSymbol.coefficient_sharpTerm _ _ r hξ]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hleft : coordinateDeriv (List.ofFn w) (fun ζ ↦ (b₁₀.term i).coefficient (x, ζ)) ξ =
      coordinateDeriv (List.ofFn w) (fun ζ ↦ (b₁.term i).coefficient (x, ζ)) ξ :=
    (Filter.EventuallyEq.coordinateDeriv (by
      filter_upwards [isOpen_ne.mem_nhds hξ] with ζ hζ; exact h1 i ζ hζ) _).eq_of_nhds
  have hright : coordinateDeriv (List.ofFn w)
      (fun y ↦ (b₂₀.term (k - r - i)).coefficient (y, ξ)) x =
      coordinateDeriv (List.ofFn w) (fun y ↦ (b₂.term (k - r - i)).coefficient (y, ξ)) x :=
    (Filter.EventuallyEq.coordinateDeriv (h2 (k - r - i)) _).eq_of_nhds
  rw [hleft, hright]

/-- The principal interior symbol (`k = 0`) of the composition `T₁ ∘L T₂` is the pointwise product
of the principal interior symbols of `T₁` and `T₂`. -/
theorem interiorSymbolCoeff_comp_zero {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m₁ m₂ : ℝ} {hm₁ : m₁ ≤ 0} {hm₂ : m₂ ≤ 0}
    (hT₁ : HasInteriorRightSymbol Ω T₁ m₁ hm₁) (hT₂ : HasInteriorRightSymbol Ω T₂ m₂ hm₂)
    (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hT₁.comp hT₂) 0 x ξ =
      interiorSymbolCoeff hT₁ 0 x ξ * interiorSymbolCoeff hT₂ 0 x ξ := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨ψ, hψ, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    obtain ⟨-, b₁, hb₁, -, -, -, hSm₁⟩ := hT₁ ψ
    obtain ⟨-, b₂, hb₂, -, -, -, hSm₂⟩ := hT₂ ψ
    rw [interiorSymbolCoeff_comp hT₁ hT₂ 0 h.1 h.2 (hψ x rfl) (hψ x rfl) hb₁ hSm₁ hb₂ hSm₂,
      ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, coefficient_sharpTerm_term, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, HomogeneousSymbol.sharpTerm_zero,
      HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
      ContinuousLinearMap.comp_apply,
      interiorSymbolCoeff_eq_term hT₁ 0 h.1 h.2 (hψ x rfl) hb₁ hSm₁,
      interiorSymbolCoeff_eq_term hT₂ 0 h.1 h.2 (hψ x rfl) hb₂ hSm₂]
    set z := (b₂.term 0).coefficient (x, ξ) 1
    rw [← mul_one z, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm, smul_eq_mul, mul_one]
  · simp [interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ 0
      ((not_and_or.mp h).imp_right not_ne_iff.mp)]

end AlgebraAndComposition

end Papers.arxiv_2605_20004

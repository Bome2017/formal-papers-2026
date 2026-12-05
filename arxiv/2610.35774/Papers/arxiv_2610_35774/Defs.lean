module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.CombesWeight
public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.VonNeumannAlgebra.ExtendedPositiveCone
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Definitions for Commutative Detection of Lower Semicontinuous and Normal Weights

This module defines the predicates used throughout our formalization of Blecher and Choi's paper
(*A solution to Haagerup's problem: Normality of weights is commutatively determined*,
`arXiv:2610.35774`):

* `Papers.«arxiv-2610.35774».PreservesNormSums` and
  `Papers.«arxiv-2610.35774».PreservesCommutativeNormSums`: preservation of arbitrary norm
  convergent positive sums globally and on commutative $C^*$-subalgebras.
* `Papers.«arxiv-2610.35774».IsSupOfPositiveLinearMaps`: pointwise supremum representation of a
  $C^*$-algebra weight by dominated positive linear functionals.
* `Papers.«arxiv-2610.35774».PreservesUltraweakSums`,
  `Papers.«arxiv-2610.35774».PreservesCommutativeUltraweakSums`, and
  `Papers.«arxiv-2610.35774».IsSupOfNormalPositiveFunctionals`: $\sigma$-weak (ultraweak) sum
  preservation globally and on commutative von Neumann subalgebras, and pointwise supremum
  representation by dominated normal positive linear functionals.
* `Papers.«arxiv-2610.35774».HasSpectralFiniteRecovery` and
  `Papers.«arxiv-2610.35774».IsCompletelyAdditiveOnProjections`: the spectral finite-spectrum
  recovery property `(FS_c)` and complete additivity on pairwise orthogonal families of projections.
* `Papers.«arxiv-2610.35774».IsExtendedPositiveWeight`,
  `Papers.«arxiv-2610.35774».scalarizeWeight`,
  `Papers.«arxiv-2610.35774».IsOperatorValuedWeight`,
  `Papers.«arxiv-2610.35774».PreservesDirectedSupremaExt`,
  `Papers.«arxiv-2610.35774».PreservesCommutativeDirectedSupremaExt`, and
  `Papers.«arxiv-2610.35774».PreservesMASADirectedSupremaExt`: extended-positive-valued and
  Haagerup operator-valued weights, scalarization, and normality globally, on commutative von
  Neumann subalgebras, and on MASAs.

## Source correspondence

* `cnw.tex` (`arXiv:2610.35774`):
  * Section 1 (`Theorem: C*`, `Theorem: W*`): commutative and global positive-sum preservation and
    pointwise-supremum characterizations.
  * Section 2 (`cor:spectral-recovery-lsc`, Theorem (i)–(iii)): `(FS_c)` spectral recovery and
    complete additivity on projections.
  * Section 3: extended-positive-valued weights, scalarization, operator-valued weights, and
    commutative / MASA normality.
-/

public section

universe u

open Filter Set Topology VonNeumannAlgebra
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProduct InnerProductSpace
  NNReal

namespace Papers.arxiv_2610_35774

/-! ### C*-Algebra Sum Preservation and Supremum Representations -/

section CStarPredicates

/-- A function `φ : A → ℝ≥0∞` on a possibly non-unital $C^*$-algebra `A : Type u` **preserves
norm convergent positive sums** if for every family `(f i)` in `A₊` (`i : ι` with `ι : Type u`)
with unconditional norm sum `s ∈ A₊`, we have `φ s = ∑' i, φ (f i)`. -/
@[expose] def PreservesNormSums (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) : Prop :=
  ∀ {ι : Type u} (f : ι → A) (s : A),
    (∀ i, 0 ≤ f i) → 0 ≤ s → HasSum f s → φ s = ∑' i, φ (f i)

/-- Definitional unfolding of `PreservesNormSums`. -/
theorem preservesNormSums_def (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) :
    PreservesNormSums A φ =
      (∀ {ι : Type u} (f : ι → A) (s : A),
        (∀ i, 0 ≤ f i) → 0 ≤ s → HasSum f s → φ s = ∑' i, φ (f i)) := rfl

/-- Characterization of `PreservesNormSums`. -/
theorem preservesNormSums_iff {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {φ : A → ℝ≥0∞} :
    PreservesNormSums A φ ↔
      ∀ {ι : Type u} (f : ι → A) (s : A),
        (∀ i, 0 ≤ f i) → 0 ≤ s → HasSum f s → φ s = ∑' i, φ (f i) := Iff.rfl

/-- Norm positive-sum preservation extends to arbitrary index universes `ι : Type*` whenever
`φ 0 = 0`, because unconditional convergence in a normed space forces countable support. -/
theorem PreservesNormSums.map_hasSum {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {φ : A → ℝ≥0∞} (hφ : PreservesNormSums A φ) (h0 : φ 0 = 0) {ι : Type*}
    {f : ι → A} {s : A} (hf : ∀ i, 0 ≤ f i) (hs : 0 ≤ s) (hsum : HasSum f s) :
    φ s = ∑' i, φ (f i) := by
  classical
  have hcount : (Function.support f).Countable := hsum.summable.countable_support
  have : Countable ↥(Function.support f) := hcount.to_subtype
  obtain ⟨e0, he0⟩ := Countable.exists_injective_nat ↥(Function.support f)
  let e : ↥(Function.support f) → ULift.{u} ℕ := fun x ↦ ⟨e0 x⟩
  have he : Function.Injective e := fun x y hxy ↦ he0 (congrArg ULift.down hxy)
  let g : ULift.{u} ℕ → A := fun n ↦
    if hn : ∃ x : ↥(Function.support f), e x = n then f hn.choose.1 else 0
  have hg_nonneg (n : ULift.{u} ℕ) : 0 ≤ g n := by
    dsimp [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hg_eq (x : ↥(Function.support f)) : g (e x) = f x.1 := by
    dsimp [g]
    split_ifs with hex
    · rw [he hex.choose_spec]
    · exact absurd ⟨x, rfl⟩ hex
  have hg_supp : Function.support g ⊆ Set.range e := by
    intro n hn
    by_contra hnr
    have hg0 : g n = 0 := by
      dsimp [g]
      split_ifs with hex
      · exact absurd hex hnr
      · rfl
    exact hn hg0
  let eEquiv : ↥(Function.support f) ≃ ↥(Set.range e) := Equiv.ofInjective e he
  have hsum_supp : HasSum (fun x : ↥(Function.support f) ↦ f x.1) s :=
    (hasSum_subtype_iff_of_support_subset (f := f) (s := Function.support f) le_rfl).mpr hsum
  have hsum_range : HasSum (fun y : ↥(Set.range e) ↦ g y.1) s := by
    refine (eEquiv.hasSum_iff).mp ?_
    refine hsum_supp.congr_fun fun x ↦ ?_
    change g (eEquiv x).1 = f x.1
    rw [Equiv.ofInjective_apply, hg_eq x]
  have hsum_g : HasSum g s :=
    (hasSum_subtype_iff_of_support_subset (f := g) (s := Set.range e) hg_supp).mp hsum_range
  have hφ_eq := hφ g s hg_nonneg hs hsum_g
  have hφ_supp_f : Function.support (fun i ↦ φ (f i)) ⊆ Function.support f := fun i hi hfi ↦
    hi (by simp [hfi, h0])
  have hφ_supp_g : Function.support (fun n ↦ φ (g n)) ⊆ Set.range e := fun n hn ↦
    hg_supp (fun hgn ↦ hn (by simp [hgn, h0]))
  have htsum_eq : ∑' n : ULift.{u} ℕ, φ (g n) = ∑' i : ι, φ (f i) := by
    rw [← tsum_subtype_eq_of_support_subset hφ_supp_g,
      ← tsum_subtype_eq_of_support_subset hφ_supp_f, ← eEquiv.tsum_eq (fun y ↦ φ (g y.1))]
    refine tsum_congr fun x ↦ ?_
    rw [Equiv.ofInjective_apply, hg_eq x]
  exact hφ_eq.trans htsum_eq

/-- A function `φ : A → ℝ≥0∞` on `A` **preserves norm convergent positive sums on commutative
$C^*$-subalgebras** if its restriction to every closed commutative non-unital $*$-subalgebra
`C ≤ A` preserves norm convergent positive sums. -/
@[expose] def PreservesCommutativeNormSums (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) : Prop :=
  ∀ (C : NonUnitalStarSubalgebra ℂ A) [IsClosed (C : Set A)] [IsMulCommutative C],
    PreservesNormSums C (fun c : C ↦ φ c)

/-- Definitional unfolding of `PreservesCommutativeNormSums`. -/
theorem preservesCommutativeNormSums_def (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) :
    PreservesCommutativeNormSums A φ =
      (∀ (C : NonUnitalStarSubalgebra ℂ A) [IsClosed (C : Set A)] [IsMulCommutative C],
        PreservesNormSums C (fun c : C ↦ φ c)) := rfl

/-- Characterization of `PreservesCommutativeNormSums`. -/
theorem preservesCommutativeNormSums_iff {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {φ : A → ℝ≥0∞} :
    PreservesCommutativeNormSums A φ ↔
      ∀ (C : NonUnitalStarSubalgebra ℂ A) [IsClosed (C : Set A)] [IsMulCommutative C],
        PreservesNormSums C (fun c : C ↦ φ c) := Iff.rfl

/-- Global norm positive-sum preservation implies commutative norm positive-sum preservation. -/
theorem PreservesNormSums.preservesCommutativeNormSums {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] {φ : A → ℝ≥0∞} (hφ : PreservesNormSums A φ) :
    PreservesCommutativeNormSums A φ := by
  intro C _ _ ι f s hf hs hsum
  have hsumA : HasSum (fun i ↦ (f i : A)) (s : A) :=
    hsum.map (C.toAddSubgroup.subtype) continuous_subtype_val
  exact hφ (fun i ↦ (f i : A)) (s : A) (fun i ↦ Subtype.coe_le_coe.mpr (hf i))
    (Subtype.coe_le_coe.mpr hs) hsumA

/-- A function `φ : A → ℝ≥0∞` is a **pointwise supremum of positive linear functionals** on `A₊`
if for every `a ≥ 0`, `φ a` equals the supremum of `ENNReal.ofReal (ω a).re` over all positive
linear functionals `ω : A →ₚ[ℂ] ℂ` dominated by `φ` on `A₊`. -/
@[expose] def IsSupOfPositiveLinearMaps (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) : Prop :=
  ∀ a : A, 0 ≤ a →
    φ a =
      ⨆ (ω : {ω : A →ₚ[ℂ] ℂ // ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}),
        ENNReal.ofReal (ω.1 a).re

/-- Definitional unfolding of `IsSupOfPositiveLinearMaps`. -/
theorem isSupOfPositiveLinearMaps_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) :
    IsSupOfPositiveLinearMaps A φ =
      (∀ a : A, 0 ≤ a →
        φ a =
          ⨆ (ω : {ω : A →ₚ[ℂ] ℂ // ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}),
            ENNReal.ofReal (ω.1 a).re) := rfl

/-- Characterization of `IsSupOfPositiveLinearMaps`. -/
theorem isSupOfPositiveLinearMaps_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {φ : A → ℝ≥0∞} :
    IsSupOfPositiveLinearMaps A φ ↔
      ∀ a : A, 0 ≤ a →
        φ a =
          ⨆ (ω : {ω : A →ₚ[ℂ] ℂ // ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}),
            ENNReal.ofReal (ω.1 a).re := Iff.rfl

/-- `IsSupOfPositiveLinearMaps A φ` is equivalent to `φ` being the pointwise supremum on `A₊`
of some set of positive linear functionals `S : Set (A →ₚ[ℂ] ℂ)`. -/
theorem isSupOfPositiveLinearMaps_iff_exists_set {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] {φ : A → ℝ≥0∞} :
    IsSupOfPositiveLinearMaps A φ ↔
      ∃ S : Set (A →ₚ[ℂ] ℂ), ∀ a : A, 0 ≤ a → φ a = ⨆ ω : ↥S, ENNReal.ofReal (ω.1 a).re := by
  constructor
  · intro hφ
    refine ⟨{ω : A →ₚ[ℂ] ℂ | ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}, hφ⟩
  · rintro ⟨S, hS⟩ a ha
    refine le_antisymm ?_ (iSup_le fun ω ↦ ω.2 a ha)
    rw [hS a ha]
    refine iSup_le fun ω ↦ ?_
    have hω_le : ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω.1 x).re ≤ φ x := fun x hx ↦ by
      rw [hS x hx]
      exact le_iSup (fun ψ : ↥S ↦ ENNReal.ofReal (ψ.1 x).re) ω
    exact le_iSup
      (fun ψ : {ψ : A →ₚ[ℂ] ℂ // ∀ x : A, 0 ≤ x → ENNReal.ofReal (ψ x).re ≤ φ x} ↦
        ENNReal.ofReal (ψ.1 a).re) ⟨ω.1, hω_le⟩

end CStarPredicates

/-! ### Ultraweak Bridges and Von Neumann Sum / Spectral Predicates -/

section UltraweakBridges

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The identity map from a concrete von Neumann algebra `M` with its operator norm topology to
`Ultraweak M` is continuous. -/
theorem continuous_ultraweak_ofElem (M : VonNeumannAlgebra H) :
    Continuous (fun x : M ↦ Ultraweak.ofElem x) := by
  rw [Ultraweak.isInducing_toUltraweakCLM.continuous_iff]
  change Continuous (fun x : M ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : H →L[ℂ] H))
  exact TauCeti.ContinuousLinearMapUltraweak.continuous_ofCLM.comp continuous_subtype_val

/-- For a subalgebra `C ≤ M`, the canonical map `Ultraweak C → Ultraweak M` is a topological
embedding. -/
theorem isEmbedding_ultraweak_inclusion {C M : VonNeumannAlgebra H} (hCM : C ≤ M) :
    IsEmbedding (fun x : Ultraweak C ↦
      Ultraweak.ofElem (VonNeumannAlgebra.inclusion hCM x.toElem)) := by
  refine ⟨⟨?_⟩, fun x y h ↦
    Ultraweak.ext (Subtype.ext (congrArg (fun z : Ultraweak M ↦ (z.toElem : H →L[ℂ] H)) h))⟩
  rw [Ultraweak.isInducing_toUltraweakCLM.eq_induced,
    Ultraweak.isInducing_toUltraweakCLM.eq_induced, induced_compose]
  rfl

/-- Unconditional convergence in `Ultraweak C` is equivalent to unconditional convergence of the
included family in `Ultraweak M`. -/
theorem hasSum_ultraweak_inclusion_iff {C M : VonNeumannAlgebra H} (hCM : C ≤ M)
    {ι : Type*} (f : ι → C) (s : C) :
    HasSum (fun i ↦ Ultraweak.ofElem (f i)) (Ultraweak.ofElem s) ↔
      HasSum (fun i ↦ Ultraweak.ofElem (VonNeumannAlgebra.inclusion hCM (f i)))
        (Ultraweak.ofElem (VonNeumannAlgebra.inclusion hCM s)) := by
  let g : Ultraweak C →+ Ultraweak M :=
    { toFun := fun x ↦ Ultraweak.ofElem (VonNeumannAlgebra.inclusion hCM x.toElem)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous g := (isEmbedding_ultraweak_inclusion hCM).continuous
  have hind : IsInducing g := (isEmbedding_ultraweak_inclusion hCM).isInducing
  constructor
  · intro h
    exact (h.map g hcont).congr_fun fun _ ↦ rfl
  · intro h
    change Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, Ultraweak.ofElem (f i)) atTop
      (𝓝 (Ultraweak.ofElem s))
    rw [hind.tendsto_nhds_iff]
    exact h.congr fun F ↦ by change _ = g _; rw [map_sum]; rfl

/-- The positive cone `{x : M | 0 ≤ x}` is ultraweakly closed in `M`. -/
theorem isClosed_ultraweak_nonneg (M : VonNeumannAlgebra H) :
    M.IsUltraweakClosed {x : M | 0 ≤ x} := by
  rw [isUltraweakClosed_iff]
  have hset : (Ultraweak.toElem ⁻¹' {x : M | 0 ≤ x} : Set (Ultraweak M)) =
      {x : Ultraweak M | star x = x} ∩
        ⋂ ξ : H, {x : Ultraweak M | 0 ≤ (⟪ξ, (x.toElem : H →L[ℂ] H) ξ⟫_ℂ).re} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro hx
      have hx' : (0 : H →L[ℂ] H) ≤ (x.toElem : H →L[ℂ] H) := Subtype.coe_le_coe.mpr hx
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hx'
      refine ⟨Ultraweak.ext (Subtype.ext hpos.isSelfAdjoint.star_eq), fun ξ ↦ ?_⟩
      have hre := hpos.re_inner_nonneg_right ξ
      rw [RCLike.re_to_complex] at hre
      exact hre
    · rintro ⟨hsa, hpos⟩
      refine Subtype.coe_le_coe.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr ?_)
      rw [ContinuousLinearMap.isPositive_def']
      refine ⟨congrArg (fun u : Ultraweak M ↦ (u.toElem : H →L[ℂ] H)) hsa, fun ξ ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
        inner_conj_symm]
      exact hpos ξ
  rw [hset]
  refine (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun ξ ↦ ?_)
  have hcont : Continuous (fun x : Ultraweak M ↦
      ((NormalPositiveFunctional.vectorFunctional M ξ) x.toElem).re) :=
    Complex.continuous_re.comp (NormalPositiveFunctional.vectorFunctional M ξ).isUltraweakContinuous
  have heq : (fun x : Ultraweak M ↦
      ((NormalPositiveFunctional.vectorFunctional M ξ) x.toElem).re) ⁻¹' Ici 0 =
      {x : Ultraweak M | 0 ≤ (⟪ξ, (x.toElem : H →L[ℂ] H) ξ⟫_ℂ).re} := by
    ext x
    simp [NormalPositiveFunctional.vectorFunctional_apply]
  rw [← heq]
  exact isClosed_Ici.preimage hcont

/-- If a positive family `(f i)` sums ultraweakly to `s`, then every finite partial sum satisfies
`∑ i ∈ F, f i ≤ s`. -/
theorem finset_sum_le_of_hasSum_ultraweak {M : VonNeumannAlgebra H} {ι : Type*}
    {f : ι → M} {s : M} (hf : ∀ i, 0 ≤ f i)
    (hsum : HasSum (fun i ↦ Ultraweak.ofElem (f i)) (Ultraweak.ofElem s)) (F : Finset ι) :
    ∑ i ∈ F, f i ≤ s := by
  classical
  let g : Finset ι → Ultraweak M := fun G ↦ Ultraweak.ofElem (∑ i ∈ G, f i - ∑ i ∈ F, f i)
  have hofElem_sum (G : Finset ι) :
      ∑ i ∈ G, Ultraweak.ofElem (f i) = Ultraweak.ofElem (∑ i ∈ G, f i) := by
    induction G using Finset.induction_on with
    | empty => rfl
    | @insert i G hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
      rfl
  have hg_tend : Tendsto g atTop (𝓝 (Ultraweak.ofElem (s - ∑ i ∈ F, f i))) := by
    have hsum_t : Tendsto (fun G : Finset ι ↦ ∑ i ∈ G, Ultraweak.ofElem (f i)) atTop
        (𝓝 (Ultraweak.ofElem s)) := hsum
    have hsub := hsum_t.sub (tendsto_const_nhds (x := Ultraweak.ofElem (∑ i ∈ F, f i)))
    refine hsub.congr fun G ↦ ?_
    rw [hofElem_sum G]
    rfl
  have hev : ∀ᶠ G : Finset ι in atTop,
      g G ∈ (Ultraweak.toElem ⁻¹' {x : M | 0 ≤ x} : Set (Ultraweak M)) := by
    rw [eventually_atTop]
    refine ⟨F, fun G hFG ↦ ?_⟩
    rw [mem_preimage, mem_ofPred_eq]
    change 0 ≤ ∑ i ∈ G, f i - ∑ i ∈ F, f i
    rw [sub_nonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hFG fun i _ _ ↦ hf i
  have hmem : Ultraweak.ofElem (s - ∑ i ∈ F, f i) ∈
      (Ultraweak.toElem ⁻¹' {x : M | 0 ≤ x} : Set (Ultraweak M)) :=
    (isClosed_ultraweak_nonneg M).mem_of_tendsto hg_tend hev
  exact sub_nonneg.mp hmem

/-- If `a : M` satisfies `0 ≤ a` and `a ≠ 0`, there is a vector `ξ : H` with
`0 < (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re`. -/
theorem exists_re_inner_pos_of_nonneg_ne_zero {M : VonNeumannAlgebra H} {a : M}
    (ha : 0 ≤ a) (ha0 : a ≠ 0) :
    ∃ ξ : H, 0 < (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re := by
  by_contra! hnonpos
  have ha_clm : (0 : H →L[ℂ] H) ≤ (a : H →L[ℂ] H) := Subtype.coe_le_coe.mpr ha
  have hzero_inner (ξ : H) : (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re = 0 :=
    le_antisymm (hnonpos ξ) <| by
      have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha_clm).re_inner_nonneg_right ξ
      rw [RCLike.re_to_complex] at hre
      exact hre
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (a : H →L[ℂ] H)) := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hsqrt_sq : CFC.sqrt (a : H →L[ℂ] H) * CFC.sqrt (a : H →L[ℂ] H) = (a : H →L[ℂ] H) :=
    CFC.sqrt_mul_sqrt_self (a : H →L[ℂ] H) ha_clm
  have hsqrt_zero : CFC.sqrt (a : H →L[ℂ] H) = 0 := by
    ext ξ
    have hnorm : ‖CFC.sqrt (a : H →L[ℂ] H) ξ‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hsqrt_sa.star_eq,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hsqrt_sq,
        RCLike.re_to_complex, hzero_inner ξ]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply ha0
  exact Subtype.ext (by rw [← hsqrt_sq, hsqrt_zero, mul_zero]; rfl)

end UltraweakBridges

section VonNeumannPredicates

/-- A function `φ : M → ℝ≥0∞` on a concrete von Neumann algebra `M : VonNeumannAlgebra H`
(`H : Type u`) **preserves $\sigma$-weakly convergent positive sums** if for every family
`(f i)` in `M₊` (`i : ι` with `ι : Type u`) converging unconditionally in the ultraweak topology
to `s ∈ M₊`, we have `φ s = ∑' i, φ (f i)`. -/
@[expose] def PreservesUltraweakSums {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) : Prop :=
  ∀ {ι : Type u} (f : ι → M) (s : M),
    (∀ i, 0 ≤ f i) → 0 ≤ s →
    HasSum (fun i ↦ Ultraweak.ofElem (f i)) (Ultraweak.ofElem s) →
    φ s = ∑' i, φ (f i)

/-- Definitional unfolding of `PreservesUltraweakSums`. -/
theorem preservesUltraweakSums_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    PreservesUltraweakSums M φ =
      (∀ {ι : Type u} (f : ι → M) (s : M),
        (∀ i, 0 ≤ f i) → 0 ≤ s →
        HasSum (fun i ↦ Ultraweak.ofElem (f i)) (Ultraweak.ofElem s) →
        φ s = ∑' i, φ (f i)) := rfl

/-- Characterization of `PreservesUltraweakSums`. -/
theorem preservesUltraweakSums_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    PreservesUltraweakSums M φ ↔
      ∀ {ι : Type u} (f : ι → M) (s : M),
        (∀ i, 0 ≤ f i) → 0 ≤ s →
        HasSum (fun i ↦ Ultraweak.ofElem (f i)) (Ultraweak.ofElem s) →
        φ s = ∑' i, φ (f i) := Iff.rfl

/-- Ultraweak positive-sum preservation extends to arbitrary index universes `ι : Type*` whenever
`φ 0 = 0`, because each nonzero operator value can occur only finitely many times in a convergent
positive ultraweak sum. -/
theorem PreservesUltraweakSums.map_hasSum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : PreservesUltraweakSums M φ) (h0 : φ 0 = 0) {ι : Type*} {f : ι → M} {s : M}
    (hf : ∀ i, 0 ≤ f i) (hs : 0 ≤ s)
    (hsum : HasSum (fun i ↦ Ultraweak.ofElem (f i)) (Ultraweak.ofElem s)) :
    φ s = ∑' i, φ (f i) := by
  classical
  have hfin (a : M) (ha : a ≠ 0) : Finite {i : ι // f i = a} := by
    by_cases hne : Nonempty {i : ι // f i = a}
    · obtain ⟨i₀, hi₀⟩ := hne
      have ha_nn : 0 ≤ a := hi₀ ▸ hf i₀
      obtain ⟨ξ, hξ⟩ := exists_re_inner_pos_of_nonneg_ne_zero ha_nn ha
      let ω := NormalPositiveFunctional.vectorFunctional M ξ
      have hre_pos : 0 < (ω a).re := by simpa [ω] using hξ
      have hω_le (F : Finset {i : ι // f i = a}) : (F.card : ℝ) * (ω a).re ≤ (ω s).re := by
        let embF : {i : ι // f i = a} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hF_le := finset_sum_le_of_hasSum_ultraweak hf hsum (F.map embF)
        have hsum_le := (Complex.nonneg_iff.mp (ω.apply_nonneg (sub_nonneg.mpr hF_le))).1
        rw [map_sub, map_sum, Complex.sub_re, Complex.re_sum, sub_nonneg] at hsum_le
        have hconst : ∑ i ∈ F.map embF, (ω (f i)).re = (F.card : ℝ) * (ω a).re := by
          rw [Finset.sum_map]
          have hcon : ∑ x ∈ F, (ω (f (embF x))).re = ∑ _x ∈ F, (ω a).re :=
            Finset.sum_congr rfl fun x _ ↦ congrArg (fun t ↦ (ω t).re) x.2
          rw [hcon, Finset.sum_const, nsmul_eq_mul]
        exact hconst ▸ hsum_le
      obtain ⟨N, hN⟩ := exists_nat_gt ((ω s).re / (ω a).re)
      have hcard_lt (F : Finset {i : ι // f i = a}) : F.card < N := by
        by_contra! hFN
        have hmul : (N : ℝ) * (ω a).re ≤ (F.card : ℝ) * (ω a).re :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFN) hre_pos.le
        have hlt : (ω s).re < (N : ℝ) * (ω a).re := (div_lt_iff₀ hre_pos).mp hN
        linarith [hω_le F]
      by_contra hinf
      obtain ⟨F, hF⟩ :=
        @Infinite.exists_subset_card_eq {i : ι // f i = a} (not_finite_iff_infinite.mp hinf) N
      exact (hcard_lt F).ne hF
    · exact @Finite.of_subsingleton _ ⟨fun x ↦ False.elim (hne ⟨x⟩)⟩
  let embVal (a : M) (ha : a ≠ 0) (x : {k : ι // f k = a}) : ℕ :=
    (@Finite.equivFin {k : ι // f k = a} (hfin a ha) x).1
  have hemb_inj {a₁ a₂ : M} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (heq : a₁ = a₂)
      (x₁ : {k : ι // f k = a₁}) (x₂ : {k : ι // f k = a₂})
      (h : embVal a₁ ha₁ x₁ = embVal a₂ ha₂ x₂) : x₁.1 = x₂.1 := by
    subst heq
    exact congrArg Subtype.val
      ((@Finite.equivFin {k : ι // f k = a₁} (hfin a₁ ha₁)).injective (Fin.ext h))
  let κ := M × ℕ
  let e : ↥(Function.support f) → κ := fun i ↦ (f i.1, embVal (f i.1) i.2 ⟨i.1, rfl⟩)
  have he : Function.Injective e := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hfij : f i = f j := congrArg Prod.fst hij
    have hsnd : embVal (f i) hi ⟨i, rfl⟩ = embVal (f j) hj ⟨j, rfl⟩ := congrArg Prod.snd hij
    exact Subtype.ext (hemb_inj hi hj hfij ⟨i, rfl⟩ ⟨j, rfl⟩ hsnd)
  let g : κ → M := fun p ↦
    if hp : ∃ i : ↥(Function.support f), e i = p then f hp.choose.1 else 0
  have hg_nonneg (p : κ) : 0 ≤ g p := by
    dsimp [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hg_eq (i : ↥(Function.support f)) : g (e i) = f i.1 := by
    dsimp [g]
    split_ifs with hex
    · rw [he hex.choose_spec]
    · exact absurd ⟨i, rfl⟩ hex
  have hg_supp : Function.support g ⊆ Set.range e := by
    intro p hp
    by_contra hnr
    have hg0 : g p = 0 := by
      dsimp [g]
      split_ifs with hex
      · exact absurd hex hnr
      · rfl
    exact hp hg0
  let eEquiv : ↥(Function.support f) ≃ ↥(Set.range e) := Equiv.ofInjective e he
  have hsum_supp :
      HasSum (fun i : ↥(Function.support f) ↦ Ultraweak.ofElem (f i.1)) (Ultraweak.ofElem s) :=
    (hasSum_subtype_iff_of_support_subset (f := fun i ↦ Ultraweak.ofElem (f i))
      (s := Function.support f) fun i hi hf0 ↦ hi (congrArg Ultraweak.ofElem hf0)).mpr hsum
  have hsum_range :
      HasSum (fun p : ↥(Set.range e) ↦ Ultraweak.ofElem (g p.1)) (Ultraweak.ofElem s) := by
    refine (eEquiv.hasSum_iff).mp ?_
    refine hsum_supp.congr_fun fun i ↦ ?_
    change Ultraweak.ofElem (g (eEquiv i).1) = Ultraweak.ofElem (f i.1)
    rw [Equiv.ofInjective_apply, hg_eq i]
  have hsum_g : HasSum (fun p : κ ↦ Ultraweak.ofElem (g p)) (Ultraweak.ofElem s) :=
    (hasSum_subtype_iff_of_support_subset (f := fun p ↦ Ultraweak.ofElem (g p))
      (s := Set.range e) fun p hp ↦ hg_supp fun hgp0 ↦
        hp (congrArg Ultraweak.ofElem hgp0)).mp hsum_range
  have hφ_eq := hφ g s hg_nonneg hs hsum_g
  have hφ_supp_f : Function.support (fun i ↦ φ (f i)) ⊆ Function.support f := fun i hi hfi ↦
    hi (by simp [hfi, h0])
  have hφ_supp_g : Function.support (fun p ↦ φ (g p)) ⊆ Set.range e := fun p hp ↦
    hg_supp (fun hgn ↦ hp (by simp [hgn, h0]))
  have htsum_eq : ∑' p : κ, φ (g p) = ∑' i : ι, φ (f i) := by
    rw [← tsum_subtype_eq_of_support_subset hφ_supp_g,
      ← tsum_subtype_eq_of_support_subset hφ_supp_f, ← eEquiv.tsum_eq (fun p ↦ φ (g p.1))]
    refine tsum_congr fun i ↦ ?_
    rw [Equiv.ofInjective_apply, hg_eq i]
  exact hφ_eq.trans htsum_eq

/-- A function `φ : M → ℝ≥0∞` on `M : VonNeumannAlgebra H` **preserves $\sigma$-weakly
convergent positive sums on commutative von Neumann subalgebras** if its restriction to every
abelian von Neumann subalgebra `C ≤ M` preserves $\sigma$-weakly convergent positive sums. -/
@[expose] def PreservesCommutativeUltraweakSums {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (φ : M → ℝ≥0∞) : Prop :=
  ∀ (C : VonNeumannAlgebra H) (hCM : C ≤ M), C.IsAbelian →
    PreservesUltraweakSums C (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c))

/-- Definitional unfolding of `PreservesCommutativeUltraweakSums`. -/
theorem preservesCommutativeUltraweakSums_def {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    PreservesCommutativeUltraweakSums M φ =
      (∀ (C : VonNeumannAlgebra H) (hCM : C ≤ M), C.IsAbelian →
        PreservesUltraweakSums C (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c))) := rfl

/-- Characterization of `PreservesCommutativeUltraweakSums`. -/
theorem preservesCommutativeUltraweakSums_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    PreservesCommutativeUltraweakSums M φ ↔
      ∀ (C : VonNeumannAlgebra H) (hCM : C ≤ M), C.IsAbelian →
        PreservesUltraweakSums C (fun c : C ↦ φ (VonNeumannAlgebra.inclusion hCM c)) := Iff.rfl

/-- Global ultraweak positive-sum preservation implies commutative ultraweak positive-sum
preservation. -/
theorem PreservesUltraweakSums.preservesCommutativeUltraweakSums {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} (hφ : PreservesUltraweakSums M φ) :
    PreservesCommutativeUltraweakSums M φ := by
  intro C hCM _ ι f s hf hs hsum
  have hsumM := (hasSum_ultraweak_inclusion_iff hCM f s).mp hsum
  exact hφ (fun i ↦ VonNeumannAlgebra.inclusion hCM (f i)) (VonNeumannAlgebra.inclusion hCM s)
    (fun i ↦ Subtype.coe_le_coe.mpr (hf i)) (Subtype.coe_le_coe.mpr hs) hsumM

/-- A function `φ : M → ℝ≥0∞` on `M : VonNeumannAlgebra H` is a **pointwise supremum of normal
positive linear functionals** if for every `x ∈ M₊`, `φ x` equals the supremum of
`ENNReal.ofReal (ω x).re` over all normal positive functionals `ω : NormalPositiveFunctional M`
dominated by `φ` on `M₊`. -/
@[expose] def IsSupOfNormalPositiveFunctionals {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (φ : M → ℝ≥0∞) : Prop :=
  ∀ x : M, 0 ≤ x →
    φ x =
      ⨆ (ω : {ω : NormalPositiveFunctional M //
        ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}),
        ENNReal.ofReal (ω.1 x).re

/-- Definitional unfolding of `IsSupOfNormalPositiveFunctionals`. -/
theorem isSupOfNormalPositiveFunctionals_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    IsSupOfNormalPositiveFunctionals M φ =
      (∀ x : M, 0 ≤ x →
        φ x =
          ⨆ (ω : {ω : NormalPositiveFunctional M //
            ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}),
            ENNReal.ofReal (ω.1 x).re) := rfl

/-- Characterization of `IsSupOfNormalPositiveFunctionals`. -/
theorem isSupOfNormalPositiveFunctionals_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    IsSupOfNormalPositiveFunctionals M φ ↔
      ∀ x : M, 0 ≤ x →
        φ x =
          ⨆ (ω : {ω : NormalPositiveFunctional M //
            ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y}),
            ENNReal.ofReal (ω.1 x).re := Iff.rfl

/-- `IsSupOfNormalPositiveFunctionals M φ` is equivalent to `φ` being the pointwise supremum on
`M₊` of some set of normal positive linear functionals. -/
theorem isSupOfNormalPositiveFunctionals_iff_exists_set {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    IsSupOfNormalPositiveFunctionals M φ ↔
      ∃ S : Set (NormalPositiveFunctional M),
        ∀ x : M, 0 ≤ x → φ x = ⨆ ω : ↥S, ENNReal.ofReal (ω.1 x).re := by
  constructor
  · intro hφ
    refine ⟨{ω : NormalPositiveFunctional M |
      ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ φ y}, hφ⟩
  · rintro ⟨S, hS⟩ x hx
    refine le_antisymm ?_ (iSup_le fun ω ↦ ω.2 x hx)
    rw [hS x hx]
    refine iSup_le fun ω ↦ ?_
    have hω_le : ∀ y : M, 0 ≤ y → ENNReal.ofReal (ω.1 y).re ≤ φ y := fun y hy ↦ by
      rw [hS y hy]
      exact le_iSup (fun ψ : ↥S ↦ ENNReal.ofReal (ψ.1 y).re) ω
    exact le_iSup
      (fun ψ : {ψ : NormalPositiveFunctional M //
          ∀ y : M, 0 ≤ y → ENNReal.ofReal (ψ.1 y).re ≤ φ y} ↦
        ENNReal.ofReal (ψ.1 x).re) ⟨ω.1, hω_le⟩

/-- The **spectral finite-spectrum recovery property `(FS_c)`** for `φ : M → ℝ≥0∞`: every `a ∈ M₊`
satisfies `φ a = ⨆ s, φ s` taken over finite-spectrum elements `0 ≤ s ≤ a` in `W*(1, a)`. -/
@[expose] def HasSpectralFiniteRecovery {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) : Prop :=
  ∀ a : M, 0 ≤ a →
    φ a =
      ⨆ s : {s : M // 0 ≤ s ∧ s ≤ a ∧
        (s : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), (a : H →L[ℂ] H)} ∧
        (spectrum ℝ (s : H →L[ℂ] H)).Finite},
        φ s.1

/-- Definitional unfolding of `HasSpectralFiniteRecovery`. -/
theorem hasSpectralFiniteRecovery_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    HasSpectralFiniteRecovery M φ =
      (∀ a : M, 0 ≤ a →
        φ a =
          ⨆ s : {s : M // 0 ≤ s ∧ s ≤ a ∧
            (s : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), (a : H →L[ℂ] H)} ∧
            (spectrum ℝ (s : H →L[ℂ] H)).Finite},
            φ s.1) := rfl

/-- Characterization of `HasSpectralFiniteRecovery`. -/
theorem hasSpectralFiniteRecovery_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    HasSpectralFiniteRecovery M φ ↔
      ∀ a : M, 0 ≤ a →
        φ a =
          ⨆ s : {s : M // 0 ≤ s ∧ s ≤ a ∧
            (s : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), (a : H →L[ℂ] H)} ∧
            (spectrum ℝ (s : H →L[ℂ] H)).Finite},
            φ s.1 := Iff.rfl

/-- `W*(1, a)` coincides with `W*(a)` since `1` belongs to every von Neumann algebra. -/
theorem adjoin_one_insert_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : H →L[ℂ] H) :
    VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), a} = VonNeumannAlgebra.adjoin {a} := by
  refine le_antisymm ?_ (adjoin_mono (by simp))
  rw [adjoin_le_iff]
  rintro x (rfl | hx)
  · exact (adjoin {a}).one_mem
  · exact subset_adjoin {a} hx

/-- A function `φ : M → ℝ≥0∞` on `M : VonNeumannAlgebra H` (`H : Type u`) is **completely
additive on projections** if for every pairwise orthogonal family of $*$-projections `(p i)` in `M`
(`i : ι` with `ι : Type u`), we have `φ (projSupFamily p) = ∑' i, φ (p i)`. -/
@[expose] def IsCompletelyAdditiveOnProjections {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (φ : M → ℝ≥0∞) : Prop :=
  ∀ {ι : Type u} (p : ι → M), (∀ i, IsStarProjection (p i)) →
    (∀ i j, i ≠ j → p i * p j = 0) → φ (projSupFamily p) = ∑' i, φ (p i)

/-- Definitional unfolding of `IsCompletelyAdditiveOnProjections`. -/
theorem isCompletelyAdditiveOnProjections_def {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    IsCompletelyAdditiveOnProjections M φ =
      (∀ {ι : Type u} (p : ι → M), (∀ i, IsStarProjection (p i)) →
        (∀ i j, i ≠ j → p i * p j = 0) → φ (projSupFamily p) = ∑' i, φ (p i)) := rfl

/-- Characterization of `IsCompletelyAdditiveOnProjections`. -/
theorem isCompletelyAdditiveOnProjections_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    IsCompletelyAdditiveOnProjections M φ ↔
      ∀ {ι : Type u} (p : ι → M), (∀ i, IsStarProjection (p i)) →
        (∀ i j, i ≠ j → p i * p j = 0) → φ (projSupFamily p) = ∑' i, φ (p i) := Iff.rfl

/-- Complete additivity on projections extends to index types `ι : Type*` in arbitrary universes
whenever `φ 0 = 0`. -/
theorem IsCompletelyAdditiveOnProjections.map_projSupFamily {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} (hφ : IsCompletelyAdditiveOnProjections M φ) (h0 : φ 0 = 0)
    {ι : Type*} (p : ι → M) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    φ (projSupFamily p) = ∑' i, φ (p i) := by
  classical
  let S : Set M := {e : M | e ≠ 0 ∧ ∃ i : ι, p i = e}
  have hq_proj (s : ↥S) : IsStarProjection s.1 := let ⟨_, i, hi⟩ := s.2; hi ▸ hp i
  have hq_orth (s₁ s₂ : ↥S) (hne : s₁ ≠ s₂) : s₁.1 * s₂.1 = 0 := by
    rcases s₁.2 with ⟨_, i₁, hi₁⟩; rcases s₂.2 with ⟨_, i₂, hi₂⟩
    exact hi₁ ▸ hi₂ ▸ horth i₁ i₂ fun h ↦ hne (Subtype.ext (hi₁.symm.trans (h ▸ hi₂)))
  have hS_eq := hφ (Subtype.val : ↥S → M) hq_proj hq_orth
  have hsup_eq : projSupFamily (Subtype.val : ↥S → M) = projSupFamily p :=
    StarProjection.ProjLe.antisymm (isStarProjection_projSupFamily _)
      (isStarProjection_projSupFamily _)
      (projSupFamily_projLe hq_proj (isStarProjection_projSupFamily p) fun s ↦
        let ⟨_, i, hi⟩ := s.2; hi ▸ projLe_projSupFamily p hp i)
      (projSupFamily_projLe hp (isStarProjection_projSupFamily _) fun i ↦
        if hi0 : p i = 0 then hi0 ▸ StarProjection.projLe_zero_left _
        else projLe_projSupFamily (Subtype.val : ↥S → M) hq_proj ⟨p i, hi0, i, rfl⟩)
  rw [hsup_eq] at hS_eq
  have hinj {i₁ i₂ : ι} (h1 : p i₁ ≠ 0) (h12 : p i₁ = p i₂) : i₁ = i₂ := by_contra fun hne ↦ h1
    ((hp i₁).isIdempotentElem.eq.symm.trans ((congrArg (p i₁ * ·) h12).trans (horth i₁ i₂ hne)))
  let e : {i : ι // p i ≠ 0} ≃ ↥S :=
    { toFun := fun i ↦ ⟨p i.1, i.2, i.1, rfl⟩
      invFun := fun s ↦ ⟨Classical.choose s.2.2,
        fun h0' ↦ s.2.1 (by rw [← Classical.choose_spec s.2.2, h0'])⟩
      left_inv := fun i ↦
        Subtype.ext (hinj i.2 (Classical.choose_spec (⟨p i.1, i.2, i.1, rfl⟩ : ↥S).2.2).symm).symm
      right_inv := fun s ↦ Subtype.ext (Classical.choose_spec s.2.2) }
  have hsupp : Function.support (fun i ↦ φ (p i)) ⊆ {i : ι | p i ≠ 0} := fun i hi hp0 ↦
    hi (by simp [hp0, h0])
  rw [hS_eq, ← e.tsum_eq (fun s ↦ φ s.1), ← tsum_subtype_eq_of_support_subset hsupp]
  exact tsum_congr fun _ ↦ rfl

end VonNeumannPredicates

/-! ### Extended-Positive-Valued and Operator-Valued Weights -/

section ExtendedPositiveWeights

/-- An **extended-positive-valued weight** from a $C^*$-algebra `A` to a concrete von Neumann
algebra `N` is a map `T : A → ExtendedPositive N` that vanishes at `0` and is additive and
$\mathbb{R}_{\ge 0}$-positively homogeneous on `A₊`. -/
@[expose] def IsExtendedPositiveWeight (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (T : A → ExtendedPositive N) : Prop :=
  T 0 = 0 ∧
    (∀ {x y : A}, 0 ≤ x → 0 ≤ y → T (x + y) = T x + T y) ∧
    (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → T ((r : ℂ) • x) = r • T x)

/-- Definitional unfolding of `IsExtendedPositiveWeight`. -/
theorem isExtendedPositiveWeight_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (T : A → ExtendedPositive N) :
    IsExtendedPositiveWeight A N T =
      (T 0 = 0 ∧
        (∀ {x y : A}, 0 ≤ x → 0 ≤ y → T (x + y) = T x + T y) ∧
        (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → T ((r : ℂ) • x) = r • T x)) := rfl

/-- Characterization of `IsExtendedPositiveWeight`. -/
theorem isExtendedPositiveWeight_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {T : A → ExtendedPositive N} :
    IsExtendedPositiveWeight A N T ↔
      T 0 = 0 ∧
        (∀ {x y : A}, 0 ≤ x → 0 ≤ y → T (x + y) = T x + T y) ∧
        (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → T ((r : ℂ) • x) = r • T x) := Iff.rfl

/-- An extended-positive-valued weight vanishes at `0`. -/
theorem IsExtendedPositiveWeight.map_zero {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {T : A → ExtendedPositive N}
    (hT : IsExtendedPositiveWeight A N T) : T 0 = 0 := hT.1

/-- An extended-positive-valued weight is additive on `A₊`. -/
theorem IsExtendedPositiveWeight.map_add {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {T : A → ExtendedPositive N}
    (hT : IsExtendedPositiveWeight A N T) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T (x + y) = T x + T y := hT.2.1 hx hy

/-- An extended-positive-valued weight is $\mathbb{R}_{\ge 0}$-positively homogeneous on `A₊`. -/
theorem IsExtendedPositiveWeight.map_smul {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {T : A → ExtendedPositive N}
    (hT : IsExtendedPositiveWeight A N T) (r : ℝ≥0) {x : A} (hx : 0 ≤ x) :
    T ((r : ℂ) • x) = r • T x := hT.2.2 r hx

/-- An extended-positive-valued weight is monotone on `A₊`. -/
theorem IsExtendedPositiveWeight.mono {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : VonNeumannAlgebra H} {T : A → ExtendedPositive N}
    (hT : IsExtendedPositiveWeight A N T) {x y : A} (hx : 0 ≤ x) (hxy : x ≤ y) :
    T x ≤ T y := by
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hsum : x + (y - x) = y := add_sub_cancel x y
  rw [← hsum, hT.map_add hx hyx]
  intro ω
  rw [ExtendedPositive.add_apply]
  exact le_self_add

/-- Scalarization `φ_ω(a) = ω(T(a))` of an extended-positive-valued map
`T : A → ExtendedPositive N` at a normal positive functional `ω : NormalPositiveFunctional N`. -/
@[expose] def scalarizeWeight {A : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : VonNeumannAlgebra H}
    (T : A → ExtendedPositive N) (ω : NormalPositiveFunctional N) (a : A) : ℝ≥0∞ :=
  T a ω

/-- Definitional unfolding of `scalarizeWeight`. -/
theorem scalarizeWeight_def {A : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : VonNeumannAlgebra H}
    (T : A → ExtendedPositive N) (ω : NormalPositiveFunctional N) (a : A) :
    scalarizeWeight T ω a = T a ω := rfl

/-- Evaluation of `scalarizeWeight T ω a` equals `T a ω`. -/
@[simp, grind =]
theorem scalarizeWeight_apply {A : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : VonNeumannAlgebra H}
    (T : A → ExtendedPositive N) (ω : NormalPositiveFunctional N) (a : A) :
    scalarizeWeight T ω a = T a ω := rfl

/-- Scalarizing an extended-positive-valued weight yields a scalar weight on `A`. -/
theorem IsExtendedPositiveWeight.isWeight_scalarize {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : VonNeumannAlgebra H} {T : A → ExtendedPositive N}
    (hT : IsExtendedPositiveWeight A N T) (ω : NormalPositiveFunctional N) :
    CStarAlgebra.IsWeight A (scalarizeWeight T ω) := by
  rw [CStarAlgebra.isWeight_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [hT.map_zero, ExtendedPositive.zero_apply]
  · intro x y hx hy
    simp [hT.map_add hx hy, ExtendedPositive.add_apply]
  · intro r x hx
    change T ((r : ℂ) • x) ω = (r : ℝ≥0∞) * T x ω
    rw [hT.map_smul r hx, ExtendedPositive.smul_apply]

/-- For a unital inclusion `N ≤ M` of von Neumann algebras, a map `T : M → ExtendedPositive N` is
an **operator-valued weight** in Haagerup's sense if it is an extended-positive-valued weight
satisfying `T (b^* x b) = b^* T(x) b` for all `b ∈ N` and `x ∈ M₊`. -/
@[expose] def IsOperatorValuedWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M N : VonNeumannAlgebra H} (hNM : N ≤ M)
    (T : M → ExtendedPositive N) : Prop :=
  IsExtendedPositiveWeight M N T ∧
    ∀ (b : N) {x : M}, 0 ≤ x →
      T (star (VonNeumannAlgebra.inclusion hNM b) * x * VonNeumannAlgebra.inclusion hNM b) =
        (T x).conj b

/-- Definitional unfolding of `IsOperatorValuedWeight`. -/
theorem isOperatorValuedWeight_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M N : VonNeumannAlgebra H} (hNM : N ≤ M)
    (T : M → ExtendedPositive N) :
    IsOperatorValuedWeight hNM T =
      (IsExtendedPositiveWeight M N T ∧
        ∀ (b : N) {x : M}, 0 ≤ x →
          T (star (VonNeumannAlgebra.inclusion hNM b) * x * VonNeumannAlgebra.inclusion hNM b) =
            (T x).conj b) := rfl

/-- Characterization of `IsOperatorValuedWeight`. -/
theorem isOperatorValuedWeight_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M N : VonNeumannAlgebra H} {hNM : N ≤ M}
    {T : M → ExtendedPositive N} :
    IsOperatorValuedWeight hNM T ↔
      IsExtendedPositiveWeight M N T ∧
        ∀ (b : N) {x : M}, 0 ≤ x →
          T (star (VonNeumannAlgebra.inclusion hNM b) * x * VonNeumannAlgebra.inclusion hNM b) =
            (T x).conj b := Iff.rfl

/-- An operator-valued weight is an extended-positive-valued weight. -/
theorem IsOperatorValuedWeight.isExtendedPositiveWeight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M N : VonNeumannAlgebra H} {hNM : N ≤ M}
    {T : M → ExtendedPositive N} (hT : IsOperatorValuedWeight hNM T) :
    IsExtendedPositiveWeight M N T := hT.1

/-- An operator-valued weight satisfies `T (b^* x b) = b^* T(x) b` for `b ∈ N` and `x ∈ M₊`. -/
theorem IsOperatorValuedWeight.map_conj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M N : VonNeumannAlgebra H} {hNM : N ≤ M}
    {T : M → ExtendedPositive N} (hT : IsOperatorValuedWeight hNM T) (b : N) {x : M}
    (hx : 0 ≤ x) :
    T (star (VonNeumannAlgebra.inclusion hNM b) * x * VonNeumannAlgebra.inclusion hNM b) =
      (T x).conj b := hT.2 b hx

/-- An extended-positive-valued map `T : M → ExtendedPositive N` is **normal**
(`PreservesDirectedSupremaExt`) if for every nonempty directed set `S ⊆ M₊` with least upper
bound `x`, `T x` is the least upper bound of `T '' S` in `ExtendedPositive N`. -/
@[expose] def PreservesDirectedSupremaExt {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (M : VonNeumannAlgebra H₁)
    (N : VonNeumannAlgebra H₂) (T : M → ExtendedPositive N) : Prop :=
  ∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) →
    DirectedOn (· ≤ ·) S → IsLUB S x → IsLUB (T '' S) (T x)

/-- Definitional unfolding of `PreservesDirectedSupremaExt`. -/
theorem preservesDirectedSupremaExt_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (M : VonNeumannAlgebra H₁)
    (N : VonNeumannAlgebra H₂) (T : M → ExtendedPositive N) :
    PreservesDirectedSupremaExt M N T =
      (∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) →
        DirectedOn (· ≤ ·) S → IsLUB S x → IsLUB (T '' S) (T x)) := rfl

/-- Characterization of `PreservesDirectedSupremaExt`. -/
theorem preservesDirectedSupremaExt_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {T : M → ExtendedPositive N} :
    PreservesDirectedSupremaExt M N T ↔
      ∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) →
        DirectedOn (· ≤ ·) S → IsLUB S x → IsLUB (T '' S) (T x) := Iff.rfl

/-- An extended-positive-valued map `T : M → ExtendedPositive N` is normal on every unital
commutative von Neumann subalgebra of `M`. -/
@[expose] def PreservesCommutativeDirectedSupremaExt {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (M : VonNeumannAlgebra H₁)
    (N : VonNeumannAlgebra H₂) (T : M → ExtendedPositive N) : Prop :=
  ∀ (C : VonNeumannAlgebra H₁) (hCM : C ≤ M), C.IsAbelian →
    PreservesDirectedSupremaExt C N (fun c : C ↦ T (VonNeumannAlgebra.inclusion hCM c))

/-- Definitional unfolding of `PreservesCommutativeDirectedSupremaExt`. -/
theorem preservesCommutativeDirectedSupremaExt_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (M : VonNeumannAlgebra H₁)
    (N : VonNeumannAlgebra H₂) (T : M → ExtendedPositive N) :
    PreservesCommutativeDirectedSupremaExt M N T =
      (∀ (C : VonNeumannAlgebra H₁) (hCM : C ≤ M), C.IsAbelian →
        PreservesDirectedSupremaExt C N (fun c : C ↦ T (VonNeumannAlgebra.inclusion hCM c))) := rfl

/-- Characterization of `PreservesCommutativeDirectedSupremaExt`. -/
theorem preservesCommutativeDirectedSupremaExt_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {T : M → ExtendedPositive N} :
    PreservesCommutativeDirectedSupremaExt M N T ↔
      ∀ (C : VonNeumannAlgebra H₁) (hCM : C ≤ M), C.IsAbelian →
        PreservesDirectedSupremaExt C N (fun c : C ↦ T (VonNeumannAlgebra.inclusion hCM c)) :=
  Iff.rfl

/-- An extended-positive-valued map `T : M → ExtendedPositive N` is normal on every maximal
abelian von Neumann subalgebra (MASA) of `M`. -/
@[expose] def PreservesMASADirectedSupremaExt {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (M : VonNeumannAlgebra H₁)
    (N : VonNeumannAlgebra H₂) (T : M → ExtendedPositive N) : Prop :=
  ∀ (D : VonNeumannAlgebra H₁) (hDM : IsMaximalAbelianSubalgebra M D),
    PreservesDirectedSupremaExt D N (fun d : D ↦ T (VonNeumannAlgebra.inclusion hDM.le d))

/-- Definitional unfolding of `PreservesMASADirectedSupremaExt`. -/
theorem preservesMASADirectedSupremaExt_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (M : VonNeumannAlgebra H₁)
    (N : VonNeumannAlgebra H₂) (T : M → ExtendedPositive N) :
    PreservesMASADirectedSupremaExt M N T =
      (∀ (D : VonNeumannAlgebra H₁) (hDM : IsMaximalAbelianSubalgebra M D),
        PreservesDirectedSupremaExt D N (fun d : D ↦ T (VonNeumannAlgebra.inclusion hDM.le d))) :=
  rfl

/-- Characterization of `PreservesMASADirectedSupremaExt`. -/
theorem preservesMASADirectedSupremaExt_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {M : VonNeumannAlgebra H₁}
    {N : VonNeumannAlgebra H₂} {T : M → ExtendedPositive N} :
    PreservesMASADirectedSupremaExt M N T ↔
      ∀ (D : VonNeumannAlgebra H₁) (hDM : IsMaximalAbelianSubalgebra M D),
        PreservesDirectedSupremaExt D N (fun d : D ↦ T (VonNeumannAlgebra.inclusion hDM.le d)) :=
  Iff.rfl

/-- Preservation of directed suprema by `T` on all commutative von Neumann subalgebras implies
preservation on MASAs. -/
theorem PreservesCommutativeDirectedSupremaExt.preservesMASADirectedSupremaExt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} {T : M → ExtendedPositive N}
    (hT : PreservesCommutativeDirectedSupremaExt M N T) :
    PreservesMASADirectedSupremaExt M N T :=
  fun D hDM ↦ hT D hDM.le hDM.isAbelian

end ExtendedPositiveWeights

end Papers.arxiv_2610_35774

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kuznetsov, "The Algebra of
   compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact Hausdorff
   space $T$", arXiv:2608.08251v1, https://arxiv.org/abs/2608.08251v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2608_08251.BasicallyDisconnected

import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Papers.arxiv_2608_08251.BetaNatCounterexample

/-!
# The Full Negative Resolution and the Spectrum of $\mathbb{Z}$

This module formalizes Sections 6 and 7 of Evgeny Kuznetsov,
*The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact
Hausdorff space $T$* (`arXiv:2608.08251v1`), inside `namespace Papers.arxiv_2608_08251`:

1. **Grid existence and unconditional Stone-spectrum obstruction**: combining the countable grid
   existence theorem for infinite $\sigma$-complete Boolean algebras
   (`BooleanAlgebra.exists_countableGrid`, with sharpness on `BooleanAlgebra.FiniteCofiniteNat`
   packaged in `BooleanAlgebra.finiteCofiniteNat_infinite_atoms_not_sigmaComplete_no_grid`) with
   the cell-based diagonal obstruction yields unconditionally that for every infinite
   $\sigma$-complete Boolean algebra $\mathcal{B}$,
   `CompactOpens (PrimeSpectrum C(StoneSpectrum B, ℝ))` is not a Heyting lattice
   (`StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum`) and its Priestley dual is not
   an Esakia space (`StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum`).
2. **Clopen algebras of infinite basically disconnected spaces**: $\sigma$-completeness of
   `TopologicalSpace.Clopens T` (`TopologicalSpace.IsBasicallyDisconnected.isSigmaComplete_clopens`)
   and infinitude of `TopologicalSpace.Clopens T` for infinite zero-dimensional spaces
   (`TopologicalSpace.Clopens.infinite_of_zeroDimensionalSpace`) and infinite Tychonoff basically
   disconnected spaces (`TopologicalSpace.Clopens.infinite_of_isBasicallyDisconnected`).
3. **Full negative resolution of the Bezhanishvili--Tressl open problem**: for every infinite
   compact Hausdorff space $T$, `CompactOpens (PrimeSpectrum C(T, ℝ))` is not a Heyting lattice
   (`PrimeSpectrum.not_isHeytingLattice_compactOpens_continuousMap`) and
   `PriestleyDual (PrimeSpectrum C(T, ℝ))` is not an Esakia space
   (`PrimeSpectrum.not_esakiaSpace_priestleyDual_continuousMap`). Together with the finite converse
   (`PrimeSpectrum.isHeytingLattice_compactOpens_continuousMap_of_finite`,
   `PrimeSpectrum.esakiaSpace_priestleyDual_continuousMap_of_finite`), this yields the exact
   characterization `IsHeytingLattice (CompactOpens (PrimeSpectrum C(T, ℝ))) ↔ Finite T`
   (`PrimeSpectrum.isHeytingLattice_compactOpens_continuousMap_iff_finite`) and
   `EsakiaSpace (PriestleyDual (PrimeSpectrum C(T, ℝ))) ↔ Finite T`
   (`PrimeSpectrum.esakiaSpace_priestleyDual_continuousMap_iff_finite`) for every compact Hausdorff
   space $T$, verified on concrete intended-domain spaces in
   `PrimeSpectrum.infinite_compact_t2_not_isHeytingLattice_witnesses`.
4. **Non-Hausdorff B\'ezout example $R = \mathbb{Z}$**: principal ideal domain and B\'ezout ring
   properties of $\mathbb{Z}$ (`Int.isPrincipalIdealRing_and_isBezout`), the square-free part
   `Int.squarefreePart` satisfying $\sqrt{(g)} = (\mathrm{rad}(g))$ for all $g \in \mathbb{Z}$
   (`Int.radical_span_singleton_eq_span_squarefreePart`, `Int.radical_span_singleton_of_ne_zero`),
   principality of the colon ideal $(\sqrt{(g)} : f)$
   (`Int.isPrincipal_radical_colon_span_singleton`, `Int.exists_radical_colon_span_singleton_eq`),
   deduction via the B\'ezout Heyting criterion that `CompactOpens (PrimeSpectrum ℤ)` is a Heyting
   lattice (`PrimeSpectrum.isHeytingLattice_compactOpens_int`), and proof that the generic point
   `(0)` (`PrimeSpectrum.zeroIdealInt`) belongs to every nonempty open subset
   (`PrimeSpectrum.zeroIdealInt_mem_of_isOpen_nonempty`,
   `PrimeSpectrum.dense_singleton_zeroIdealInt`), so `PrimeSpectrum ℤ` is not Hausdorff
   (`PrimeSpectrum.not_t2Space_int`, `PrimeSpectrum.int_spectrum_heyting_esakia_not_t2`).

## Main declarations

- `BooleanAlgebra.finiteCofiniteNat_infinite_atoms_not_sigmaComplete_no_grid`: sharpness summary on
  the finite-cofinite Boolean algebra of $\mathbb{N}$.
- `StoneSpectrum.infinite_of_infinite`,
  `StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum`,
  `StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum`: infinitude of the Stone spectrum and
  unconditional failure of the Heyting and Esakia properties for infinite $\sigma$-complete Boolean
  algebras.
- `TopologicalSpace.Clopens.infinite_of_isBasicallyDisconnected`: infinitude of clopen subsets on
  infinite Tychonoff basically disconnected spaces.
- `ContinuousMap.ringEquivCongrLeft`, `ContinuousMap.ringEquivCongrLeft_apply`,
  `ContinuousMap.ringEquivCongrLeft_symm_apply`, `ContinuousMap.ringEquivPiOfDiscrete`,
  `ContinuousMap.ringEquivPiOfDiscrete_apply`, `ContinuousMap.ringEquivPiOfDiscrete_symm_apply`:
  ring isomorphisms on continuous function rings induced by homeomorphisms and discrete domains.
- `PrimeSpectrum.not_isHeytingLattice_compactOpens_continuousMap`,
  `PrimeSpectrum.not_esakiaSpace_priestleyDual_continuousMap`,
  `PrimeSpectrum.isHeytingLattice_compactOpens_continuousMap_of_finite`,
  `PrimeSpectrum.esakiaSpace_priestleyDual_continuousMap_of_finite`,
  `PrimeSpectrum.isHeytingLattice_compactOpens_continuousMap_iff_finite`,
  `PrimeSpectrum.esakiaSpace_priestleyDual_continuousMap_iff_finite`,
  `PrimeSpectrum.infinite_compact_t2_not_isHeytingLattice_witnesses`: full negative resolution for
  infinite compact Hausdorff spaces, finite converse, exact finiteness characterization, and
  concrete intended-domain non-vacuity checks.
- `Int.isPrincipalIdealRing_and_isBezout`, `Int.squarefreePart`, `Int.squarefreePart_def`,
  `Int.squarefreePart_zero`, `Int.squarefreePart_of_ne_zero`, `Int.squarefree_squarefreePart`,
  `Int.squarefreePart_dvd_self`, `Int.radical_span_singleton_of_ne_zero`,
  `Int.radical_span_singleton_eq_span_squarefreePart`,
  `Int.isPrincipal_radical_colon_span_singleton`, `Int.exists_radical_colon_span_singleton_eq`:
  square-free radical and colon-ideal calculus on $\mathbb{Z}$.
- `PrimeSpectrum.isHeytingLattice_compactOpens_int`, `PrimeSpectrum.zeroIdealInt`,
  `PrimeSpectrum.zeroIdealInt_def`, `PrimeSpectrum.zeroIdealInt_asIdeal`,
  `PrimeSpectrum.zeroIdealInt_mem_of_isOpen_nonempty`,
  `PrimeSpectrum.dense_singleton_zeroIdealInt`, `PrimeSpectrum.not_t2Space_int`,
  `PrimeSpectrum.int_spectrum_heyting_esakia_not_t2`: Heyting compact-open lattice, generic point,
  and non-Hausdorffness of $\mathrm{Spec}(\mathbb{Z})$.

## Source correspondence

- Evgeny Kuznetsov, `arXiv:2608.08251v1`, Sections 6–7:
  - Theorem 30 (`thm:grid-existence`): `BooleanAlgebra.exists_countableGrid` (from
    `PaperLib.Order.BooleanAlgebra.SigmaComplete`), together with the unconditional Stone
    spectrum corollaries `StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum` and
    `StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum`.
  - Section 6.1 remark on the finite-cofinite Boolean algebra of $\mathbb{N}$:
    `BooleanAlgebra.FiniteCofiniteNat`, `BooleanAlgebra.FiniteCofiniteNat.infinite_atom`,
    `BooleanAlgebra.not_isSigmaComplete_finiteCofiniteNat`,
    `BooleanAlgebra.isEmpty_countableGrid_finiteCofiniteNat` (from
    `PaperLib.Order.BooleanAlgebra.SigmaComplete`), packaged in
    `BooleanAlgebra.finiteCofiniteNat_infinite_atoms_not_sigmaComplete_no_grid`.
  - Lemma 32 (`lem:clopen-sigma-complete`):
    `TopologicalSpace.IsBasicallyDisconnected.isSigmaComplete_clopens` (from
    `PaperLib.Topology.Separation.BasicallyDisconnected`).
  - Lemma 33 (`lem:clopen-infinite`): `TopologicalSpace.Clopens.infinite_of_zeroDimensionalSpace`
    (from `PaperLib.Topology.Separation.BasicallyDisconnected`) and
    `TopologicalSpace.Clopens.infinite_of_isBasicallyDisconnected`.
  - Theorem 34 (`thm:full-negative`):
    `PrimeSpectrum.not_isHeytingLattice_compactOpens_continuousMap`,
    `PrimeSpectrum.not_esakiaSpace_priestleyDual_continuousMap`, and the sharp finiteness
    equivalences `PrimeSpectrum.isHeytingLattice_compactOpens_continuousMap_iff_finite` and
    `PrimeSpectrum.esakiaSpace_priestleyDual_continuousMap_iff_finite`.
  - Section 7 example ($R = \mathbb{Z}$): `Int.isPrincipalIdealRing_and_isBezout`,
    `Int.squarefreePart`, `Int.radical_span_singleton_of_ne_zero`,
    `Int.radical_span_singleton_eq_span_squarefreePart`,
    `Int.isPrincipal_radical_colon_span_singleton`,
    `Int.exists_radical_colon_span_singleton_eq`,
    `PrimeSpectrum.isHeytingLattice_compactOpens_int`, `PrimeSpectrum.zeroIdealInt`,
    `PrimeSpectrum.zeroIdealInt_mem_of_isOpen_nonempty`,
    `PrimeSpectrum.dense_singleton_zeroIdealInt`, `PrimeSpectrum.not_t2Space_int`,
    `PrimeSpectrum.int_spectrum_heyting_esakia_not_t2` (see also
    `PrimeSpectrum.esakiaSpace_priestleyDual_int` in `PaperLib.Topology.Spectral.Esakia`).
-/

@[expose] public section

namespace Papers.arxiv_2608_08251

/-! ### 1. Grid existence sharpness and unconditional Stone-spectrum obstruction -/

namespace BooleanAlgebra

open _root_.BooleanAlgebra

/-- Sharpness summary for countable grid existence: the finite-cofinite Boolean algebra
`FiniteCofiniteNat` of $\mathbb{N}$ is infinite and has infinitely many singleton atoms, yet is not
$\sigma$-complete and admits no countable grid. -/
theorem finiteCofiniteNat_infinite_atoms_not_sigmaComplete_no_grid :
    Infinite FiniteCofiniteNat ∧
      Infinite {p : FiniteCofiniteNat // IsAtom p} ∧
      ¬ IsSigmaComplete FiniteCofiniteNat ∧
      IsEmpty (CountableGrid FiniteCofiniteNat) :=
  ⟨inferInstance, FiniteCofiniteNat.infinite_atom, not_isSigmaComplete_finiteCofiniteNat,
    isEmpty_countableGrid_finiteCofiniteNat⟩

end BooleanAlgebra

namespace StoneSpectrum

open _root_.StoneSpectrum

/-- The Stone spectrum of every infinite Boolean algebra is infinite. -/
theorem infinite_of_infinite {B : Type*} [BooleanAlgebra B] [Infinite B] :
    Infinite (StoneSpectrum B) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hclop_fin : Finite (TopologicalSpace.Clopens (StoneSpectrum B)) :=
    Finite.of_injective (SetLike.coe : TopologicalSpace.Clopens (StoneSpectrum B) → _)
      SetLike.coe_injective
  have hB_fin : Finite B := Finite.of_equiv _ (clopensOrderIso B).symm.toEquiv
  exact not_finite B

/-- For every infinite $\sigma$-complete Boolean algebra `B`, the lattice of compact open subsets
of `PrimeSpectrum C(StoneSpectrum B, ℝ)` is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_primeSpectrum {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] [Infinite B] :
    ¬ IsHeytingLattice
        (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneSpectrum B, ℝ))) := by
  obtain ⟨G⟩ := BooleanAlgebra.exists_countableGrid B
  exact not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid G

/-- For every infinite $\sigma$-complete Boolean algebra `B`, the Priestley dual of
`PrimeSpectrum C(StoneSpectrum B, ℝ)` is not an Esakia space. -/
theorem not_esakiaSpace_priestleyDual_primeSpectrum {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] [Infinite B] :
    ¬ EsakiaSpace (TopologicalSpace.PriestleyDual
        (PrimeSpectrum C(StoneSpectrum B, ℝ))) := by
  rw [SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens]
  exact not_isHeytingLattice_compactOpens_primeSpectrum

end StoneSpectrum

/-! ### 2. Clopen algebras and continuous-map ring equivalences -/

namespace TopologicalSpace.Clopens

open _root_.TopologicalSpace _root_.TopologicalSpace.Clopens

/-- Every infinite Tychonoff ($T_{3\frac{1}{2}}$) basically disconnected space has infinitely many
clopen subsets. -/
theorem infinite_of_isBasicallyDisconnected {T : Type*} [TopologicalSpace T] [T35Space T]
    [IsBasicallyDisconnected T] [Infinite T] : Infinite (Clopens T) := by
  have : ZeroDimensionalSpace T := IsBasicallyDisconnected.zeroDimensionalSpace
  exact infinite_of_zeroDimensionalSpace

end TopologicalSpace.Clopens

namespace ContinuousMap

section RingEquivs

/-- Ring isomorphism `C(X, R) ≃+* C(Y, R)` induced by precomposition along a homeomorphism
`e : X ≃ₜ Y`. -/
def ringEquivCongrLeft (R : Type*) [TopologicalSpace R] [Semiring R] [IsTopologicalSemiring R]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    C(X, R) ≃+* C(Y, R) where
  toFun f := f.comp ⟨e.symm, e.symm.continuous⟩
  invFun g := g.comp ⟨e, e.continuous⟩
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f g := by ext y; simp
  map_add' f g := by ext y; simp

/-- Pointwise evaluation of `ContinuousMap.ringEquivCongrLeft`. -/
@[simp]
theorem ringEquivCongrLeft_apply (R : Type*) [TopologicalSpace R] [Semiring R]
    [IsTopologicalSemiring R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : C(X, R)) (y : Y) :
    ringEquivCongrLeft R e f y = f (e.symm y) := rfl

/-- Pointwise evaluation of `(ContinuousMap.ringEquivCongrLeft R e).symm`. -/
@[simp]
theorem ringEquivCongrLeft_symm_apply (R : Type*) [TopologicalSpace R] [Semiring R]
    [IsTopologicalSemiring R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (g : C(Y, R)) (x : X) :
    (ringEquivCongrLeft R e).symm g x = g (e x) := rfl

/-- Canonical ring isomorphism `C(X, R) ≃+* (X → R)` when `X` carries the discrete topology. -/
def ringEquivPiOfDiscrete (X R : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace R] [Semiring R] [IsTopologicalSemiring R] :
    C(X, R) ≃+* (X → R) where
  toFun f := f
  invFun g := ⟨g, continuous_of_discreteTopology⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Pointwise evaluation of `ContinuousMap.ringEquivPiOfDiscrete`. -/
@[simp]
theorem ringEquivPiOfDiscrete_apply (X R : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace R] [Semiring R] [IsTopologicalSemiring R] (f : C(X, R)) (x : X) :
    ringEquivPiOfDiscrete X R f x = f x := rfl

/-- Pointwise evaluation of `(ContinuousMap.ringEquivPiOfDiscrete X R).symm`. -/
@[simp]
theorem ringEquivPiOfDiscrete_symm_apply (X R : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace R] [Semiring R] [IsTopologicalSemiring R] (g : X → R) (x : X) :
    (ringEquivPiOfDiscrete X R).symm g x = g x := rfl

end RingEquivs

end ContinuousMap

/-! ### 3. Full negative resolution for infinite compact Hausdorff spaces -/

namespace PrimeSpectrum

open _root_.PrimeSpectrum

section FullNegativeResolution

/-- **Full negative resolution**: for every infinite compact Hausdorff space `T`, the lattice of
compact open subsets of `PrimeSpectrum C(T, ℝ)` is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_continuousMap (T : Type*) [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [Infinite T] :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(T, ℝ))) := by
  by_cases hbd : TopologicalSpace.IsBasicallyDisconnected T
  · have : TopologicalSpace.IsBasicallyDisconnected T := hbd
    have : BooleanAlgebra.IsSigmaComplete (TopologicalSpace.Clopens T) :=
      TopologicalSpace.IsBasicallyDisconnected.isSigmaComplete_clopens
    have : Infinite (TopologicalSpace.Clopens T) :=
      TopologicalSpace.Clopens.infinite_of_isBasicallyDisconnected
    have : TotallySeparatedSpace T :=
      TopologicalSpace.IsBasicallyDisconnected.totallySeparatedSpace
    let eT : T ≃ₜ StoneSpectrum (TopologicalSpace.Clopens T) := StoneSpectrum.evalHomeomorph T
    let eR : C(T, ℝ) ≃+* C(StoneSpectrum (TopologicalSpace.Clopens T), ℝ) :=
      ContinuousMap.ringEquivCongrLeft ℝ eT
    intro hHeyt
    exact StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum
      ((isHeytingLattice_compactOpens_iff_of_ringEquiv eR).mp hHeyt)
  · intro hHeyt
    have : IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(T, ℝ))) := hHeyt
    exact hbd
      (TopologicalSpace.isBasicallyDisconnected_of_isPseudocomplemented_compactOpens_primeSpectrum
        inferInstance)

/-- **Full negative resolution (Esakia form)**: for every infinite compact Hausdorff space `T`, the
Priestley dual of `PrimeSpectrum C(T, ℝ)` is not an Esakia space. -/
theorem not_esakiaSpace_priestleyDual_continuousMap (T : Type*) [TopologicalSpace T]
    [CompactSpace T] [T2Space T] [Infinite T] :
    ¬ EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum C(T, ℝ))) := by
  rw [SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens]
  exact not_isHeytingLattice_compactOpens_continuousMap T

/-- Finite $T_1$ converse: for every finite $T_1$ topological space `T`, the lattice of compact
open subsets of `PrimeSpectrum C(T, ℝ)` is a Heyting lattice. -/
theorem isHeytingLattice_compactOpens_continuousMap_of_finite (T : Type*) [TopologicalSpace T]
    [T1Space T] [Finite T] :
    IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(T, ℝ))) := by
  have : DiscreteTopology T := Finite.instDiscreteTopology
  have hfin_spec : Finite (PrimeSpectrum (T → ℝ)) :=
    Finite.of_surjective _ (sigmaToPi_bijective (fun _ : T ↦ ℝ)).surjective
  have : EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum (T → ℝ))) :=
    @SpectralSpace.esakiaSpace_priestleyDual_of_finite _ _ _ hfin_spec
  have hHeyt_pi : IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum (T → ℝ))) :=
    SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mp this
  exact (isHeytingLattice_compactOpens_iff_of_ringEquiv
    (ContinuousMap.ringEquivPiOfDiscrete T ℝ)).mpr hHeyt_pi

/-- Finite $T_1$ Esakia converse: for every finite $T_1$ topological space `T`, the Priestley dual
of `PrimeSpectrum C(T, ℝ)` is an Esakia space. -/
theorem esakiaSpace_priestleyDual_continuousMap_of_finite (T : Type*) [TopologicalSpace T]
    [T1Space T] [Finite T] :
    EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum C(T, ℝ))) :=
  SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mpr
    (isHeytingLattice_compactOpens_continuousMap_of_finite T)

/-- Complete characterization for compact Hausdorff spaces: `CompactOpens (PrimeSpectrum C(T, ℝ))`
is a Heyting lattice if and only if `T` is finite. -/
theorem isHeytingLattice_compactOpens_continuousMap_iff_finite (T : Type*) [TopologicalSpace T]
    [CompactSpace T] [T2Space T] :
    IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(T, ℝ))) ↔ Finite T := by
  refine ⟨fun hHeyt ↦ ?_, fun _ ↦ isHeytingLattice_compactOpens_continuousMap_of_finite T⟩
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  exact not_isHeytingLattice_compactOpens_continuousMap T hHeyt

/-- Complete Esakia characterization for compact Hausdorff spaces:
`PriestleyDual (PrimeSpectrum C(T, ℝ))` is an Esakia space if and only if `T` is finite. -/
theorem esakiaSpace_priestleyDual_continuousMap_iff_finite (T : Type*) [TopologicalSpace T]
    [CompactSpace T] [T2Space T] :
    EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum C(T, ℝ))) ↔ Finite T := by
  rw [SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens]
  exact isHeytingLattice_compactOpens_continuousMap_iff_finite T

private lemma infinite_stoneCech_nat : Infinite (StoneCech ℕ) :=
  Infinite.of_injective stoneCechUnit (injective_stoneCechUnit_of_t35Space (X := ℕ))

private lemma infinite_icc_zero_one : Infinite (Set.Icc (0 : ℝ) 1) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 2), ?_, ?_⟩ : Set.Icc (0 : ℝ) 1)) fun m n hmn ↦ ?_
  · positivity
  · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  · have hval : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ := by
      simpa only [one_div] using congrArg Subtype.val hmn
    have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_inj.mp hval
    exact Nat.cast_inj (R := ℝ) |>.mp (by linarith)

private lemma infinite_lebesgue_measureAlgebra_icc :
    Infinite (MeasureTheory.MeasureAlgebra
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
  Infinite.of_injective MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc.row
    MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc.row_injective

/-- Concrete intended-domain non-vacuity check across the three regimes of the paper:
`StoneCech ℕ` (extremally disconnected Stone--\v{C}ech compactification), `Set.Icc (0 : ℝ) 1`
(connected non-basically-disconnected compact Hausdorff space), and the hyperstonean Stone space of
the Lebesgue measure algebra on `[0, 1]` all simultaneously satisfy `CompactSpace`, `T2Space`, and
`Infinite`, so `not_isHeytingLattice_compactOpens_continuousMap` applies directly to each. -/
theorem infinite_compact_t2_not_isHeytingLattice_witnesses :
    (CompactSpace (StoneCech ℕ) ∧ T2Space (StoneCech ℕ) ∧ Infinite (StoneCech ℕ) ∧
      ¬ IsHeytingLattice
        (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneCech ℕ, ℝ)))) ∧
    (CompactSpace (Set.Icc (0 : ℝ) 1) ∧ T2Space (Set.Icc (0 : ℝ) 1) ∧
      Infinite (Set.Icc (0 : ℝ) 1) ∧
      ¬ IsHeytingLattice
        (TopologicalSpace.CompactOpens (PrimeSpectrum C(Set.Icc (0 : ℝ) 1, ℝ)))) ∧
    (CompactSpace (StoneSpectrum (MeasureTheory.MeasureAlgebra
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      T2Space (StoneSpectrum (MeasureTheory.MeasureAlgebra
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      Infinite (StoneSpectrum (MeasureTheory.MeasureAlgebra
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneSpectrum
        (MeasureTheory.MeasureAlgebra
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))),
        ℝ)))) := by
  have _ : Infinite (StoneCech ℕ) := infinite_stoneCech_nat
  have _ : Infinite (Set.Icc (0 : ℝ) 1) := infinite_icc_zero_one
  have _ : Infinite (MeasureTheory.MeasureAlgebra
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
    infinite_lebesgue_measureAlgebra_icc
  have _ : Infinite (StoneSpectrum (MeasureTheory.MeasureAlgebra
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) :=
    StoneSpectrum.infinite_of_infinite
  exact ⟨⟨inferInstance, inferInstance, inferInstance,
      not_isHeytingLattice_compactOpens_continuousMap (StoneCech ℕ)⟩,
    ⟨inferInstance, inferInstance, inferInstance,
      not_isHeytingLattice_compactOpens_continuousMap (Set.Icc (0 : ℝ) 1)⟩,
    ⟨inferInstance, inferInstance, inferInstance,
      not_isHeytingLattice_compactOpens_continuousMap _⟩⟩

end FullNegativeResolution

end PrimeSpectrum

/-! ### 4. Example: $R = \mathbb{Z}$, square-free radicals, and non-Hausdorffness -/

namespace Int

/-- $\mathbb{Z}$ is a principal ideal domain (`IsDomain ℤ` and `IsPrincipalIdealRing ℤ`), and
hence a B\'ezout ring (`IsBezout ℤ`). -/
theorem isPrincipalIdealRing_and_isBezout :
    IsDomain ℤ ∧ IsPrincipalIdealRing ℤ ∧ IsBezout ℤ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The square-free part $\mathrm{rad}(g)$ of an integer $g \in \mathbb{Z}$, equal to $0$ when
$g = 0$ and to the product of distinct positive prime divisors `UniqueFactorizationMonoid.radical g`
when $g \neq 0$. -/
noncomputable def squarefreePart (g : ℤ) : ℤ :=
  if g = 0 then 0 else UniqueFactorizationMonoid.radical g

/-- Definitional unfolding of `Int.squarefreePart`. -/
theorem squarefreePart_def (g : ℤ) :
    squarefreePart g = if g = 0 then 0 else UniqueFactorizationMonoid.radical g := rfl

/-- The square-free part of `0 : ℤ` is `0`. -/
@[simp]
theorem squarefreePart_zero : squarefreePart 0 = 0 := rfl

/-- For every nonzero integer $g$, `Int.squarefreePart g` agrees with
`UniqueFactorizationMonoid.radical g`. -/
theorem squarefreePart_of_ne_zero {g : ℤ} (hg : g ≠ 0) :
    squarefreePart g = UniqueFactorizationMonoid.radical g :=
  ite_eq_right hg

/-- For every nonzero integer $g$, `Int.squarefreePart g` is square-free. -/
theorem squarefree_squarefreePart {g : ℤ} (hg : g ≠ 0) : Squarefree (squarefreePart g) := by
  rw [squarefreePart_of_ne_zero hg]
  exact UniqueFactorizationMonoid.squarefree_radical

/-- For every integer $g$, `Int.squarefreePart g` divides $g$. -/
theorem squarefreePart_dvd_self (g : ℤ) : squarefreePart g ∣ g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [squarefreePart_of_ne_zero hg]
    exact UniqueFactorizationMonoid.radical_dvd_self

/-- For every nonzero integer $g$, the radical of the principal ideal `(g)` in $\mathbb{Z}$ is
generated by `UniqueFactorizationMonoid.radical g`. -/
theorem radical_span_singleton_of_ne_zero {g : ℤ} (hg : g ≠ 0) :
    (Ideal.span {g}).radical = Ideal.span {UniqueFactorizationMonoid.radical g} := by
  ext x
  rw [Ideal.mem_radical_iff, Ideal.mem_span_singleton]
  simp_rw [Ideal.mem_span_singleton]
  exact UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd hg

/-- For every integer $g \in \mathbb{Z}$, $\sqrt{(g)} = (\mathrm{rad}(g))$, where $\mathrm{rad}(g)$
is `Int.squarefreePart g`. -/
theorem radical_span_singleton_eq_span_squarefreePart (g : ℤ) :
    (Ideal.span {g}).radical = Ideal.span {squarefreePart g} := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [squarefreePart_zero]
    simp
  · rw [squarefreePart_of_ne_zero hg]
    exact radical_span_singleton_of_ne_zero hg

/-- For all $f, g \in \mathbb{Z}$, the colon ideal $(\sqrt{(g)} : f)$ is principal. -/
theorem isPrincipal_radical_colon_span_singleton (f g : ℤ) :
    ((Ideal.span {g}).radical.colon (Ideal.span {f})).IsPrincipal :=
  IsPrincipalIdealRing.principal _

/-- For all $f, g \in \mathbb{Z}$, the colon ideal $(\sqrt{(g)} : f)$ has principal radical. -/
theorem exists_radical_colon_span_singleton_eq (f g : ℤ) :
    ∃ k : ℤ,
      ((Ideal.span {g}).radical.colon (Ideal.span {f})).radical = (Ideal.span {k}).radical := by
  obtain ⟨k, hk⟩ := (isPrincipal_radical_colon_span_singleton f g).principal
  exact ⟨k, congrArg Ideal.radical hk⟩

end Int

namespace PrimeSpectrum

open _root_.PrimeSpectrum

section IntExample

/-- By the B\'ezout Heyting criterion, the lattice of compact open subsets of `PrimeSpectrum ℤ` is
a Heyting lattice. -/
theorem isHeytingLattice_compactOpens_int :
    IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum ℤ)) :=
  isHeytingLattice_compactOpens_iff_exists_radical_colon_eq.mpr
    Int.exists_radical_colon_span_singleton_eq

/-- The generic point `(0) ∈ Spec(ℤ)` corresponding to the bottom prime ideal `⊥ : Ideal ℤ`. -/
def zeroIdealInt : PrimeSpectrum ℤ :=
  ⟨⊥, Ideal.isPrime_bot⟩

/-- Definitional unfolding of `PrimeSpectrum.zeroIdealInt`. -/
theorem zeroIdealInt_def : zeroIdealInt = ⟨⊥, Ideal.isPrime_bot⟩ := rfl

/-- Underlying ideal of `PrimeSpectrum.zeroIdealInt` is `⊥`. -/
@[simp]
theorem zeroIdealInt_asIdeal : zeroIdealInt.asIdeal = ⊥ := rfl

/-- The generic point `(0) ∈ Spec(ℤ)` belongs to every nonempty open subset of
`PrimeSpectrum ℤ`. -/
theorem zeroIdealInt_mem_of_isOpen_nonempty {U : Set (PrimeSpectrum ℤ)} (hUo : IsOpen U)
    (hUne : U.Nonempty) : zeroIdealInt ∈ U := by
  obtain ⟨p, hpU⟩ := hUne
  obtain ⟨S, ⟨r, rfl⟩, hpS, hSU⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU hUo
  have hr0 : r ≠ 0 := fun h0 ↦ hpS (h0 ▸ p.asIdeal.zero_mem)
  have hzS : zeroIdealInt ∈ basicOpen r := by
    rw [mem_basicOpen, zeroIdealInt_asIdeal, Ideal.mem_bot]
    exact hr0
  exact hSU hzS

/-- The singleton `{(0)}` is dense in `PrimeSpectrum ℤ`, witnessing that `(0)` is a generic
point. -/
theorem dense_singleton_zeroIdealInt : Dense ({zeroIdealInt} : Set (PrimeSpectrum ℤ)) := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  exact ⟨zeroIdealInt, zeroIdealInt_mem_of_isOpen_nonempty hUo hUne, Set.mem_singleton _⟩

/-- `PrimeSpectrum ℤ` is not a Hausdorff (`T2Space`) topological space, because `(0)` belongs to
every nonempty open subset while `(0) ≠ (2)`. -/
theorem not_t2Space_int : ¬ T2Space (PrimeSpectrum ℤ) := by
  intro hT2
  have h2_prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  let p₂ : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, h2_prime⟩
  have hne : zeroIdealInt ≠ p₂ := fun heq ↦ by
    have hmem : (2 : ℤ) ∈ zeroIdealInt.asIdeal := by
      rw [heq]
      exact Ideal.subset_span rfl
    rw [zeroIdealInt_asIdeal, Ideal.mem_bot] at hmem
    exact (by decide : (2 : ℤ) ≠ 0) hmem
  obtain ⟨U, V, hUo, hVo, hzU, hpV, hUV⟩ := t2_separation hne
  have hzV : zeroIdealInt ∈ V := zeroIdealInt_mem_of_isOpen_nonempty hVo ⟨p₂, hpV⟩
  exact Set.disjoint_left.mp hUV hzU hzV

/-- Combined summary of the $\mathbb{Z}$ example: $\mathbb{Z}$ is a B\'ezout ring whose prime
spectrum has Heyting compact-open lattice and Esakia Priestley dual, yet is not Hausdorff. -/
theorem int_spectrum_heyting_esakia_not_t2 :
    IsBezout ℤ ∧
      IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum ℤ)) ∧
      EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum ℤ)) ∧
      ¬ T2Space (PrimeSpectrum ℤ) :=
  ⟨inferInstance, isHeytingLattice_compactOpens_int,
    SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mpr
      isHeytingLattice_compactOpens_int,
    not_t2Space_int⟩

end IntExample

end PrimeSpectrum

end Papers.arxiv_2608_08251

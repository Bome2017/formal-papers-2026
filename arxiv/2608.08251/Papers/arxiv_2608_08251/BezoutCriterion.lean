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

public import PaperLib.Order.Heyting.Brouwerian
public import PaperLib.Topology.Separation.PSpace
public import PaperLib.Topology.Spectral.Esakia
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.Bezout

/-!
# Algebraic Model, Compact Opens, and the B\'ezout Heyting Criterion

This module formalizes Sections 2 and 3 of Evgeny Kuznetsov,
*The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact
Hausdorff space $T$* (`arXiv:2608.08251v1`), inside `namespace Papers.arxiv_2608_08251`:

1. **Prime spectra and ideal open sets**: basic-open intersection
   (`PrimeSpectrum.basicOpen_inter_eq_mul`), basic-open inclusion
   (`PrimeSpectrum.basicOpen_subset_iff_mem_radical_span`), open sets
   `PrimeSpectrum.specOpenOfIdeal` associated to ideals, and radical-equality characterization
   (`PrimeSpectrum.specOpenOfIdeal_eq_iff_radical_eq`).
2. **The sequence ring $\ell^\infty(D, \mathbb{R})$ and Stone--\v{C}ech restriction**: the ring and
   lattice `BoundedContinuousFunction.LinftyReal` of bounded real-valued functions on a type $D$,
   its ring isomorphism `BoundedContinuousFunction.equivLinftyReal` with $D \to_b \mathbb{R}$ when
   $D$ is discrete, the Stone--\v{C}ech restriction isomorphisms
   `ContinuousMap.betaNatRestrictionRingEquiv` and `ContinuousMap.betaDiscreteRestrictionRingEquiv`,
   the explicit finite-tuple ideal identity $(a_1, \dots, a_n) = (|a_1| + \dots + |a_n|)$
   (`BoundedContinuousFunction.LinftyReal.span_range_eq_span_sum_abs`,
   `BoundedContinuousFunction.span_range_eq_span_sum_abs`), B\'ezout instances (`IsBezout`) for
   `LinftyReal D`, $D \to_b \mathbb{R}$, $C(\beta D, \mathbb{R})$, and
   $C(\beta\mathbb{N}, \mathbb{R})$, and principality of compact opens
   (`PrimeSpectrum.exists_basicOpen_eq_of_isBezout`,
   `PrimeSpectrum.exists_basicOpen_eq_compactOpens_betaNat`,
   `PrimeSpectrum.exists_basicOpen_eq_compactOpens_linftyNat`).
3. **Implication and the general B\'ezout criterion**: agreement of Heyting implication in
   `TopologicalSpace.CompactOpens` and `TopologicalSpace.Opens` on spectral spaces
   (`TopologicalSpace.CompactOpens.heytingImp_eq_opens_himp`), computation of the frame
   implication $D(f) \Rightarrow D(g) = D((\sqrt{(g)} : f))$
   (`PrimeSpectrum.basicOpen_himp_opens_eq_specOpenOfIdeal_colon`), and the characterization of
   when `CompactOpens (PrimeSpectrum R)` is a Heyting lattice for a commutative B\'ezout ring $R$
   (`PrimeSpectrum.isHeytingLattice_compactOpens_iff_exists_radical_colon_eq`).

## Main declarations

- `PrimeSpectrum.basicOpen_inter_eq_mul`,
  `PrimeSpectrum.basicOpen_subset_iff_mem_radical_span`,
  `PrimeSpectrum.specOpenOfIdeal`, `PrimeSpectrum.specOpenOfIdeal_def`,
  `PrimeSpectrum.mem_specOpenOfIdeal_iff`, `PrimeSpectrum.specOpenOfIdeal_eq_compl_zeroLocus`,
  `PrimeSpectrum.isOpen_specOpenOfIdeal`, `PrimeSpectrum.specOpenOfIdeal_span_singleton`,
  `PrimeSpectrum.basicOpen_subset_specOpenOfIdeal_iff`,
  `PrimeSpectrum.specOpenOfIdeal_eq_iff_radical_eq`, `PrimeSpectrum.compactBasicOpen`,
  `PrimeSpectrum.coe_compactBasicOpen`, `PrimeSpectrum.compactBasicOpen_toOpens`: basic-open
  and ideal-open calculus on `PrimeSpectrum R`.
- `BoundedContinuousFunction.LinftyReal`, `BoundedContinuousFunction.LinftyReal.linftyReal_def`,
  `BoundedContinuousFunction.LinftyReal.mk`, `BoundedContinuousFunction.LinftyReal.ext`,
  `BoundedContinuousFunction.LinftyReal.bddAbove_range_abs`,
  `BoundedContinuousFunction.LinftyReal.exists_abs_le`,
  `BoundedContinuousFunction.LinftyReal.ofBound`,
  `BoundedContinuousFunction.LinftyReal.const`,
  `BoundedContinuousFunction.LinftyReal.instCommRing`,
  `BoundedContinuousFunction.LinftyReal.instDistribLattice`,
  `BoundedContinuousFunction.equivLinftyReal`: the bounded function ring
  $\ell^\infty(D, \mathbb{R})$ and its isomorphism with `D →ᵇ ℝ` on discrete spaces.
- `ContinuousMap.betaNatRestrictionRingEquiv`,
  `ContinuousMap.betaDiscreteRestrictionRingEquiv`: Stone--\v{C}ech restriction isomorphisms
  $C(\beta\mathbb{N}, \mathbb{R}) \simeq+* \ell^\infty(\mathbb{N}, \mathbb{R})$ and
  $C(\beta D, \mathbb{R}) \simeq+* \ell^\infty(D, \mathbb{R})$.
- `BoundedContinuousFunction.LinftyReal.span_image_finset_eq_span_sum_abs`,
  `BoundedContinuousFunction.LinftyReal.span_range_eq_span_sum_abs`,
  `BoundedContinuousFunction.span_image_finset_eq_span_sum_abs`,
  `BoundedContinuousFunction.span_range_eq_span_sum_abs`,
  `BoundedContinuousFunction.instIsBezoutLinftyReal`,
  `BoundedContinuousFunction.isBezout_of_discrete`,
  `ContinuousMap.isBezout_stoneCech_of_discrete`, `ContinuousMap.isBezout_stoneCech_nat`:
  finite-tuple ideal principality and B\'ezout ring properties.
- `PrimeSpectrum.exists_basicOpen_eq_of_isBezout`,
  `PrimeSpectrum.exists_basicOpen_eq_compactOpens_betaNat`,
  `PrimeSpectrum.exists_basicOpen_eq_compactOpens_linftyNat`: every compact open of the spectrum of
  a B\'ezout ring (in particular $C(\beta\mathbb{N}, \mathbb{R})$ and
  $\ell^\infty(\mathbb{N}, \mathbb{R})$) is a basic open $D(f)$.
- `TopologicalSpace.CompactOpens.heytingImp_eq_opens_himp`,
  `TopologicalSpace.CompactOpens.isCompact_coe_opens_himp`: coincidence of Heyting implications in
  `CompactOpens Y` and `Opens Y` for spectral spaces.
- `PrimeSpectrum.mem_radical_span_singleton_colon_iff`,
  `PrimeSpectrum.basicOpen_himp_opens_eq_specOpenOfIdeal_colon`,
  `PrimeSpectrum.isHeytingLattice_compactOpens_iff_exists_radical_colon_eq`: the frame implication
  formula and B\'ezout Heyting criterion.

## Source correspondence

- Evgeny Kuznetsov, `arXiv:2608.08251v1`, Sections 2–3:
  - Lemma 1 (`lem:D-intersection`): `PrimeSpectrum.basicOpen_inter_eq_mul`.
  - Lemma 2 (`lem:D-inclusion`): `PrimeSpectrum.basicOpen_subset_iff_mem_radical_span`.
  - Lemma 3 (`lem:D-equality`): `PrimeSpectrum.specOpenOfIdeal`,
    `PrimeSpectrum.specOpenOfIdeal_def`, `PrimeSpectrum.mem_specOpenOfIdeal_iff`,
    `PrimeSpectrum.specOpenOfIdeal_eq_compl_zeroLocus`,
    `PrimeSpectrum.specOpenOfIdeal_eq_iff_radical_eq`.
  - Section 2 definition of $\ell^\infty(D, \mathbb{R})$: `BoundedContinuousFunction.LinftyReal`,
    `BoundedContinuousFunction.equivLinftyReal`.
  - Lemma 5 (`lem:beta-nat-iso`) and discrete-space extension used in Corollary 20 (`cor:beta-D`):
    `ContinuousMap.betaNatRestrictionRingEquiv`,
    `ContinuousMap.betaDiscreteRestrictionRingEquiv`.
  - Lemma 6 (`lem:bezout-linfty`):
    `BoundedContinuousFunction.LinftyReal.span_image_finset_eq_span_sum_abs`,
    `BoundedContinuousFunction.LinftyReal.span_range_eq_span_sum_abs`,
    `BoundedContinuousFunction.span_image_finset_eq_span_sum_abs`,
    `BoundedContinuousFunction.span_range_eq_span_sum_abs`,
    `BoundedContinuousFunction.instIsBezoutLinftyReal`,
    `BoundedContinuousFunction.isBezout_of_discrete`,
    `ContinuousMap.isBezout_stoneCech_of_discrete`, `ContinuousMap.isBezout_stoneCech_nat`.
  - Lemma 7 (`lem:compact-opens-principal`): `PrimeSpectrum.exists_basicOpen_eq_of_isBezout`,
    `PrimeSpectrum.exists_basicOpen_eq_compactOpens_betaNat`,
    `PrimeSpectrum.exists_basicOpen_eq_compactOpens_linftyNat`.
  - Lemma 8 (`lem:implications-coincide`):
    `TopologicalSpace.CompactOpens.heytingImp_eq_opens_himp`,
    `TopologicalSpace.CompactOpens.isCompact_coe_opens_himp`.
  - Proposition 9 (`prop:frame-implication`): `PrimeSpectrum.mem_radical_span_singleton_colon_iff`,
    `PrimeSpectrum.basicOpen_himp_opens_eq_specOpenOfIdeal_colon`.
  - Definition 10 (`def:bezout-ring`): Mathlib's `IsBezout` ("every finitely generated ideal is
    principal").
  - Theorem 11 (`thm:bezout-criterion`):
    `PrimeSpectrum.isHeytingLattice_compactOpens_iff_exists_radical_colon_eq` (the remark after
    the theorem notes that "has principal radical" means $\sqrt{I} = \sqrt{(k)}$ for some $k$, not
    that $\sqrt{I}$ itself is principal).
-/

@[expose] public section

namespace Papers.arxiv_2608_08251

namespace PrimeSpectrum

open _root_.PrimeSpectrum

section BasicAndIdealOpens

variable {R : Type*} [CommSemiring R]

/-- Intersection of two basic opens: $D(a) \cap D(f) = D(a f)$. -/
theorem basicOpen_inter_eq_mul (a f : R) :
    (basicOpen a : Set (PrimeSpectrum R)) ∩ (basicOpen f : Set (PrimeSpectrum R)) =
      (basicOpen (a * f) : Set (PrimeSpectrum R)) := by
  rw [← TopologicalSpace.Opens.coe_inf, ← basicOpen_mul]

/-- Basic-open inclusion $D(x) \subseteq D(y)$ holds if and only if $x \in \sqrt{(y)}$. -/
theorem basicOpen_subset_iff_mem_radical_span (x y : R) :
    (basicOpen x : Set (PrimeSpectrum R)) ⊆ (basicOpen y : Set (PrimeSpectrum R)) ↔
      x ∈ (Ideal.span {y}).radical := by
  rw [SetLike.coe_subset_coe, basicOpen_le_basicOpen_iff]

/-- The open subset $D(I) = \bigcup_{a \in I} D(a)$ of `PrimeSpectrum R` attached to an ideal
$I \subseteq R$. -/
def specOpenOfIdeal (I : Ideal R) : Set (PrimeSpectrum R) :=
  ⋃ a ∈ I, (basicOpen a : Set (PrimeSpectrum R))

/-- Definitional unfolding of `PrimeSpectrum.specOpenOfIdeal`. -/
theorem specOpenOfIdeal_def (I : Ideal R) :
    specOpenOfIdeal I = ⋃ a ∈ I, (basicOpen a : Set (PrimeSpectrum R)) := rfl

/-- Membership characterization for `PrimeSpectrum.specOpenOfIdeal`: $\mathfrak{p} \in D(I)$ if
and only if there exists $a \in I$ with $a \notin \mathfrak{p}$. -/
@[simp, grind =]
theorem mem_specOpenOfIdeal_iff {I : Ideal R} {p : PrimeSpectrum R} :
    p ∈ specOpenOfIdeal I ↔ ∃ a ∈ I, a ∉ p.asIdeal := by
  simp only [specOpenOfIdeal, Set.mem_iUnion, SetLike.mem_coe, mem_basicOpen, exists_prop]

/-- `PrimeSpectrum.specOpenOfIdeal I` is the complement of `PrimeSpectrum.zeroLocus I`. -/
theorem specOpenOfIdeal_eq_compl_zeroLocus (I : Ideal R) :
    specOpenOfIdeal I = (zeroLocus (I : Set R))ᶜ := by
  ext p
  simp only [mem_specOpenOfIdeal_iff, Set.mem_compl_iff, mem_zeroLocus,
    Set.subset_def, SetLike.mem_coe, not_forall, exists_prop]

/-- `PrimeSpectrum.specOpenOfIdeal I` is open in the Zariski topology. -/
theorem isOpen_specOpenOfIdeal (I : Ideal R) : IsOpen (specOpenOfIdeal I) := by
  rw [specOpenOfIdeal_eq_compl_zeroLocus]
  exact (isClosed_zeroLocus _).isOpen_compl

/-- For a principal ideal `(a)`, `PrimeSpectrum.specOpenOfIdeal (Ideal.span {a})` coincides with
`PrimeSpectrum.basicOpen a`. -/
@[simp]
theorem specOpenOfIdeal_span_singleton (a : R) :
    specOpenOfIdeal (Ideal.span {a}) = (basicOpen a : Set (PrimeSpectrum R)) := by
  rw [specOpenOfIdeal_eq_compl_zeroLocus, zeroLocus_span, basicOpen_eq_zeroLocus_compl]

/-- A basic open $D(a)$ is contained in $D(J)$ if and only if $a \in \sqrt{J}$. -/
theorem basicOpen_subset_specOpenOfIdeal_iff (a : R) (J : Ideal R) :
    (basicOpen a : Set (PrimeSpectrum R)) ⊆ specOpenOfIdeal J ↔ a ∈ J.radical := by
  rw [← specOpenOfIdeal_span_singleton, specOpenOfIdeal_eq_compl_zeroLocus,
    specOpenOfIdeal_eq_compl_zeroLocus, Set.compl_subset_compl, zeroLocus_subset_zeroLocus_iff,
    Ideal.span_singleton_le_iff_mem]

/-- Two ideals define the same open set $D(I) = D(J)$ if and only if they have the same radical
$\sqrt{I} = \sqrt{J}$. -/
theorem specOpenOfIdeal_eq_iff_radical_eq (I J : Ideal R) :
    specOpenOfIdeal I = specOpenOfIdeal J ↔ I.radical = J.radical := by
  rw [specOpenOfIdeal_eq_compl_zeroLocus, specOpenOfIdeal_eq_compl_zeroLocus, compl_inj_iff,
    zeroLocus_eq_iff]

/-- View `PrimeSpectrum.basicOpen r` as a bundled compact open subset of `PrimeSpectrum R`. -/
def compactBasicOpen (r : R) : TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
  ⟨⟨(basicOpen r : Set (PrimeSpectrum R)), isCompact_basicOpen r⟩, (basicOpen r).isOpen⟩

/-- Coercing `compactBasicOpen r` to `Set (PrimeSpectrum R)` yields `basicOpen r`. -/
@[simp]
theorem coe_compactBasicOpen (r : R) :
    (compactBasicOpen r : Set (PrimeSpectrum R)) = (basicOpen r : Set (PrimeSpectrum R)) := rfl

/-- Viewing `compactBasicOpen r` as an open set recovers `basicOpen r`. -/
@[simp]
theorem compactBasicOpen_toOpens (r : R) : (compactBasicOpen r).toOpens = basicOpen r := rfl

end BasicAndIdealOpens

end PrimeSpectrum

namespace BoundedContinuousFunction

/-! ### The ring $\ell^\infty(D, \mathbb{R})$ of bounded real-valued functions -/

/-- The ring $\ell^\infty(D, \mathbb{R})$ of bounded real-valued functions on a type $D$, i.e.,
functions $f : D \to \mathbb{R}$ for which $\{|f(d)| \mid d \in D\}$ is bounded above. -/
def LinftyReal (D : Type*) : Type _ :=
  {f : D → ℝ // BddAbove (Set.range fun d ↦ |f d|)}

namespace LinftyReal

/-- Definitional unfolding of `BoundedContinuousFunction.LinftyReal`. -/
theorem linftyReal_def (D : Type*) :
    LinftyReal D = {f : D → ℝ // BddAbove (Set.range fun d ↦ |f d|)} := rfl

section Instances

variable {D : Type*}

/-- `FunLike` instance viewing an element of `LinftyReal D` as a function `D → ℝ`. -/
instance instFunLike : FunLike (LinftyReal D) D ℝ where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

/-- Construct an element of `LinftyReal D` from a function and a proof that the range of its
absolute values is bounded above. -/
def mk (f : D → ℝ) (hf : BddAbove (Set.range fun d ↦ |f d|)) : LinftyReal D :=
  ⟨f, hf⟩

/-- Two elements of `LinftyReal D` are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {f g : LinftyReal D} (h : ∀ d : D, f d = g d) : f = g :=
  DFunLike.ext f g h

/-- Coercing `LinftyReal.mk f hf` to a function `D → ℝ` returns `f`. -/
@[simp]
theorem coe_mk (f : D → ℝ) (hf : BddAbove (Set.range fun d ↦ |f d|)) :
    ((mk f hf : LinftyReal D) : D → ℝ) = f := rfl

/-- The set of pointwise absolute values of an element of `LinftyReal D` is bounded above. -/
theorem bddAbove_range_abs (f : LinftyReal D) : BddAbove (Set.range fun d ↦ |f d|) :=
  f.2

/-- Every element of `LinftyReal D` admits a nonnegative uniform upper bound on $|f(d)|$. -/
theorem exists_abs_le (f : LinftyReal D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : D, |f d| ≤ C := by
  obtain ⟨C, hC⟩ := f.2
  refine ⟨max C 0, le_max_right C 0, fun d ↦ ?_⟩
  exact (hC ⟨d, rfl⟩).trans (le_max_left C 0)

/-- Construct an element of `LinftyReal D` from a function and an explicit uniform bound on
$|f(d)|$. -/
def ofBound (f : D → ℝ) (C : ℝ) (hC : ∀ d : D, |f d| ≤ C) : LinftyReal D :=
  mk f ⟨C, Set.forall_mem_range.mpr hC⟩

/-- Evaluating `LinftyReal.ofBound f C hC` at `d` gives `f d`. -/
@[simp]
theorem ofBound_apply (f : D → ℝ) (C : ℝ) (hC : ∀ d : D, |f d| ≤ C) (d : D) :
    ofBound f C hC d = f d := rfl

/-- Zero element of `LinftyReal D`. -/
instance instZero : Zero (LinftyReal D) :=
  ⟨ofBound 0 0 fun _ ↦ by simp⟩

/-- Pointwise evaluation compatibility for `0 : LinftyReal D`. -/
instance instIsZeroApply : IsZeroApply (LinftyReal D) where

/-- Multiplicative unit of `LinftyReal D`. -/
instance instOne : One (LinftyReal D) :=
  ⟨ofBound 1 1 fun _ ↦ by simp⟩

/-- Pointwise evaluation compatibility for `1 : LinftyReal D`. -/
instance instIsOneApply : IsOneApply (LinftyReal D) where

/-- Pointwise addition on `LinftyReal D`. -/
instance instAdd : Add (LinftyReal D) where
  add f g :=
    mk (fun d ↦ f d + g d) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      obtain ⟨Cg, _, hCg⟩ := g.exists_abs_le
      exact ⟨Cf + Cg, Set.forall_mem_range.mpr fun d ↦
        (abs_add_le (f d) (g d)).trans (add_le_add (hCf d) (hCg d))⟩)

/-- Pointwise evaluation compatibility for addition on `LinftyReal D`. -/
instance instIsAddApply : IsAddApply (LinftyReal D) where

/-- Pointwise negation on `LinftyReal D`. -/
instance instNeg : Neg (LinftyReal D) where
  neg f :=
    mk (fun d ↦ -f d) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      exact ⟨Cf, Set.forall_mem_range.mpr fun d ↦ by
        simpa only [abs_neg] using hCf d⟩)

/-- Pointwise evaluation compatibility for negation on `LinftyReal D`. -/
instance instIsNegApply : IsNegApply (LinftyReal D) where

/-- Pointwise subtraction on `LinftyReal D`. -/
instance instSub : Sub (LinftyReal D) where
  sub f g :=
    mk (fun d ↦ f d - g d) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      obtain ⟨Cg, _, hCg⟩ := g.exists_abs_le
      exact ⟨Cf + Cg, Set.forall_mem_range.mpr fun d ↦
        (abs_sub_le (f d) 0 (g d)).trans (by
          simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (hCf d) (hCg d))⟩)

/-- Pointwise evaluation compatibility for subtraction on `LinftyReal D`. -/
instance instIsSubApply : IsSubApply (LinftyReal D) where

/-- Pointwise multiplication on `LinftyReal D`. -/
instance instMul : Mul (LinftyReal D) where
  mul f g :=
    mk (fun d ↦ f d * g d) (by
      obtain ⟨Cf, hCf0, hCf⟩ := f.exists_abs_le
      obtain ⟨Cg, _, hCg⟩ := g.exists_abs_le
      refine ⟨Cf * Cg, Set.forall_mem_range.mpr fun d ↦ ?_⟩
      rw [abs_mul]
      exact mul_le_mul (hCf d) (hCg d) (abs_nonneg _) hCf0)

/-- Pointwise evaluation compatibility for multiplication on `LinftyReal D`. -/
instance instIsMulApply : IsMulApply (LinftyReal D) where

/-- Pointwise `ℕ`-scalar multiplication on `LinftyReal D`. -/
instance instSMulNat : SMul ℕ (LinftyReal D) where
  smul n f :=
    mk (fun d ↦ n • f d) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      refine ⟨(n : ℝ) * Cf, Set.forall_mem_range.mpr fun d ↦ ?_⟩
      rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hCf d) (Nat.cast_nonneg n))

/-- Pointwise evaluation compatibility for `ℕ`-scalar multiplication on `LinftyReal D`. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (LinftyReal D) where

/-- Pointwise `ℤ`-scalar multiplication on `LinftyReal D`. -/
instance instSMulInt : SMul ℤ (LinftyReal D) where
  smul k f :=
    mk (fun d ↦ k • f d) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      refine ⟨|(k : ℝ)| * Cf, Set.forall_mem_range.mpr fun d ↦ ?_⟩
      rw [zsmul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCf d) (abs_nonneg _))

/-- Pointwise evaluation compatibility for `ℤ`-scalar multiplication on `LinftyReal D`. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (LinftyReal D) where

/-- Pointwise natural-number powers on `LinftyReal D`. -/
instance instPowNat : Pow (LinftyReal D) ℕ where
  pow f n :=
    mk (fun d ↦ f d ^ n) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      refine ⟨Cf ^ n, Set.forall_mem_range.mpr fun d ↦ ?_⟩
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCf d) n)

/-- Pointwise evaluation compatibility for `ℕ`-powers on `LinftyReal D`. -/
instance instIsPowApplyNat : IsPowApply ℕ (LinftyReal D) where

/-- Natural-number cast into `LinftyReal D`. -/
instance instNatCast : NatCast (LinftyReal D) where
  natCast n := ofBound (fun _ ↦ n) (n : ℝ) fun _ ↦ by rw [Nat.abs_cast]

/-- Pointwise evaluation compatibility for `NatCast` on `LinftyReal D`. -/
instance instIsNatCastApply : IsNatCastApply (LinftyReal D) where

/-- Integer cast into `LinftyReal D`. -/
instance instIntCast : IntCast (LinftyReal D) where
  intCast k := ofBound (fun _ ↦ k) |(k : ℝ)| fun _ ↦ le_rfl

/-- Pointwise evaluation compatibility for `IntCast` on `LinftyReal D`. -/
instance instIsIntCastApply : IsIntCastApply (LinftyReal D) where

/-- `LinftyReal D` is a commutative ring under pointwise operations. -/
instance instCommRing : CommRing (LinftyReal D) :=
  fast_instance% FunLike.commRing

/-- Pointwise partial order on `LinftyReal D`. -/
instance instPartialOrder : PartialOrder (LinftyReal D) :=
  PartialOrder.lift (fun f : LinftyReal D ↦ (f : D → ℝ)) DFunLike.coe_injective

/-- Pointwise order characterization for `LinftyReal D`. -/
theorem le_def {f g : LinftyReal D} : f ≤ g ↔ ∀ d : D, f d ≤ g d := Iff.rfl

/-- Pointwise supremum on `LinftyReal D`. -/
instance instSup : Max (LinftyReal D) where
  max f g :=
    mk (⇑f ⊔ ⇑g) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      obtain ⟨Cg, _, hCg⟩ := g.exists_abs_le
      refine ⟨max Cf Cg, Set.forall_mem_range.mpr fun d ↦ ?_⟩
      dsimp only [Pi.sup_apply]
      rcases le_total (f d) (g d) with h | h
      · rw [sup_of_le_right h]
        exact (hCg d).trans (le_max_right Cf Cg)
      · rw [sup_of_le_left h]
        exact (hCf d).trans (le_max_left Cf Cg))

/-- Pointwise infimum on `LinftyReal D`. -/
instance instInf : Min (LinftyReal D) where
  min f g :=
    mk (⇑f ⊓ ⇑g) (by
      obtain ⟨Cf, _, hCf⟩ := f.exists_abs_le
      obtain ⟨Cg, _, hCg⟩ := g.exists_abs_le
      refine ⟨max Cf Cg, Set.forall_mem_range.mpr fun d ↦ ?_⟩
      dsimp only [Pi.inf_apply]
      rcases le_total (f d) (g d) with h | h
      · rw [inf_of_le_left h]
        exact (hCf d).trans (le_max_left Cf Cg)
      · rw [inf_of_le_right h]
        exact (hCg d).trans (le_max_right Cf Cg))

/-- Coercing `f ⊔ g` in `LinftyReal D` to a function gives `⇑f ⊔ ⇑g`. -/
@[simp, norm_cast]
theorem coe_sup (f g : LinftyReal D) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl

/-- Coercing `f ⊓ g` in `LinftyReal D` to a function gives `⇑f ⊓ ⇑g`. -/
@[simp, norm_cast]
theorem coe_inf (f g : LinftyReal D) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

/-- `LinftyReal D` forms a distributive lattice (and hence a lattice) under pointwise `max` and
`min`. -/
instance instDistribLattice : DistribLattice (LinftyReal D) :=
  fast_instance% DFunLike.coe_injective.distribLattice _ .rfl .rfl coe_sup coe_inf

/-- Coercing `|f|` in `LinftyReal D` to a function gives `|⇑f|`. -/
@[simp, norm_cast]
theorem coe_abs (f : LinftyReal D) : ⇑|f| = |⇑f| :=
  funext fun _ ↦ rfl

/-- Pointwise evaluation of the absolute value `|f|` in `LinftyReal D`. -/
theorem abs_apply (f : LinftyReal D) (d : D) : |f| d = |f d| := rfl

/-- The constant function in `LinftyReal D`. -/
def const (c : ℝ) : LinftyReal D :=
  ofBound (fun _ ↦ c) |c| fun _ ↦ le_rfl

/-- Evaluating `LinftyReal.const c` at any point returns `c`. -/
@[simp]
theorem const_apply (c : ℝ) (d : D) : (const (D := D) c) d = c := rfl

end Instances

end LinftyReal

section EquivLinfty

open scoped _root_.BoundedContinuousFunction

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]

/-- Canonical ring isomorphism between bounded continuous functions `D →ᵇ ℝ` on a discrete space
$D$ and `LinftyReal D`. -/
def equivLinftyReal : (D →ᵇ ℝ) ≃+* LinftyReal D where
  toFun f := LinftyReal.mk f <| by
    simpa only [Function.comp_def, Real.norm_eq_abs] using f.bddAbove_range_norm_comp
  invFun g :=
    { toFun := g
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := by
        obtain ⟨C, _, hC⟩ := g.exists_abs_le
        refine ⟨2 * C, fun x y ↦ ?_⟩
        rw [Real.dist_eq]
        exact (abs_sub (g x) (g y)).trans (by linarith [hC x, hC y]) }
  left_inv f := by ext d; rfl
  right_inv g := by ext d; rfl
  map_mul' f g := by ext d; rfl
  map_add' f g := by ext d; rfl

/-- Pointwise evaluation of `BoundedContinuousFunction.equivLinftyReal`. -/
@[simp]
theorem equivLinftyReal_apply (f : D →ᵇ ℝ) (d : D) : equivLinftyReal f d = f d := rfl

/-- Pointwise evaluation of `(BoundedContinuousFunction.equivLinftyReal).symm`. -/
@[simp]
theorem equivLinftyReal_symm_apply (g : LinftyReal D) (d : D) :
    (equivLinftyReal (D := D)).symm g d = g d := rfl

/-- `BoundedContinuousFunction.equivLinftyReal` commutes with `abs`. -/
@[simp]
theorem equivLinftyReal_abs (f : D →ᵇ ℝ) : equivLinftyReal |f| = |equivLinftyReal f| := by
  ext d; rfl

end EquivLinfty

end BoundedContinuousFunction

namespace ContinuousMap

open _root_.BoundedContinuousFunction BoundedContinuousFunction

/-- Restriction along `stoneCechUnit` gives a ring isomorphism
$C(\beta D, \mathbb{R}) \simeq+* \ell^\infty(D, \mathbb{R})$ for any discrete topological space
$D$. -/
noncomputable def betaDiscreteRestrictionRingEquiv (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] : C(StoneCech D, ℝ) ≃+* LinftyReal D :=
  (_root_.BoundedContinuousFunction.stoneCechContinuousMapRingEquiv D).symm.trans
    (BoundedContinuousFunction.equivLinftyReal (D := D))

/-- Pointwise evaluation of `ContinuousMap.betaDiscreteRestrictionRingEquiv`: restriction to $D$
via `stoneCechUnit`. -/
@[simp]
theorem betaDiscreteRestrictionRingEquiv_apply {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (f : C(StoneCech D, ℝ)) (d : D) :
    betaDiscreteRestrictionRingEquiv D f d = f (stoneCechUnit d) := rfl

/-- Evaluating `(betaDiscreteRestrictionRingEquiv D).symm g` at `stoneCechUnit d` recovers
`g d`. -/
@[simp]
theorem betaDiscreteRestrictionRingEquiv_symm_apply_stoneCechUnit {D : Type*}
    [TopologicalSpace D] [DiscreteTopology D] (g : LinftyReal D) (d : D) :
    (betaDiscreteRestrictionRingEquiv D).symm g (stoneCechUnit d) = g d := by
  change ((stoneCechContinuousMapRingEquiv D)
    ((equivLinftyReal (D := D)).symm g)) (stoneCechUnit d) = g d
  rw [stoneCechContinuousMapRingEquiv_apply_stoneCechUnit, equivLinftyReal_symm_apply]

/-- Restriction along `stoneCechUnit` gives a ring isomorphism
$C(\beta\mathbb{N}, \mathbb{R}) \simeq+* \ell^\infty(\mathbb{N}, \mathbb{R})$. -/
noncomputable def betaNatRestrictionRingEquiv :
    C(StoneCech ℕ, ℝ) ≃+* LinftyReal ℕ :=
  betaDiscreteRestrictionRingEquiv ℕ

/-- Pointwise evaluation of `ContinuousMap.betaNatRestrictionRingEquiv`. -/
@[simp]
theorem betaNatRestrictionRingEquiv_apply (f : C(StoneCech ℕ, ℝ)) (n : ℕ) :
    betaNatRestrictionRingEquiv f n = f (stoneCechUnit n) := rfl

/-- Evaluating `betaNatRestrictionRingEquiv.symm g` at `stoneCechUnit n` recovers `g n`. -/
@[simp]
theorem betaNatRestrictionRingEquiv_symm_apply_stoneCechUnit (g : LinftyReal ℕ) (n : ℕ) :
    betaNatRestrictionRingEquiv.symm g (stoneCechUnit n) = g n :=
  betaDiscreteRestrictionRingEquiv_symm_apply_stoneCechUnit g n

end ContinuousMap

namespace BoundedContinuousFunction

namespace LinftyReal

/-- In `LinftyReal D`, the ideal generated by $\{a_i : i \in s\}$ equals the principal ideal
generated by $\sum_{i \in s} |a_i|$. -/
theorem span_image_finset_eq_span_sum_abs {D ι : Type*} (s : Finset ι) (a : ι → LinftyReal D) :
    Ideal.span (a '' s) = Ideal.span {∑ i ∈ s, |a i|} := by
  classical
  let k : LinftyReal D := ∑ i ∈ s, |a i|
  have hk_nonneg : ∀ d : D, 0 ≤ k d := fun d ↦ by
    change 0 ≤ (∑ i ∈ s, |a i|) d
    simp_rw [sum_apply, abs_apply]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (a i d)
  have habs_le_k : ∀ i ∈ s, ∀ d : D, |a i d| ≤ k d := fun i hi d ↦ by
    change |a i d| ≤ (∑ j ∈ s, |a j|) d
    simp_rw [sum_apply, abs_apply]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j d)) hi
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    let u : LinftyReal D :=
      ofBound (fun d ↦ if k d = 0 then 0 else a i d / k d) 1 fun d ↦ by
        split_ifs with hkd
        · norm_num
        · rw [abs_div, abs_of_nonneg (hk_nonneg d)]
          exact div_le_one_of_le₀ (habs_le_k i hi d) (hk_nonneg d)
    have hua : u * k = a i := by
      ext d
      rw [mul_apply, ofBound_apply]
      split_ifs with hkd
      · have hle : |a i d| ≤ 0 := hkd ▸ habs_le_k i hi d
        have hzero : a i d = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
        rw [zero_mul, hzero]
      · exact div_mul_cancel₀ _ hkd
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, ← hua]
    exact dvd_mul_left k u
  · rw [Ideal.span_singleton_le_iff_mem]
    change k ∈ Ideal.span (a '' s)
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    let sgn : LinftyReal D :=
      ofBound (fun d ↦ if a i d = 0 then 0 else |a i d| / a i d) 1 fun d ↦ by
        split_ifs with haid
        · norm_num
        · rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr haid)]
    have hsgn : sgn * a i = |a i| := by
      ext d
      rw [mul_apply, ofBound_apply, abs_apply]
      split_ifs with haid
      · rw [haid, abs_zero, zero_mul]
      · exact div_mul_cancel₀ _ haid
    rw [← hsgn]
    exact Ideal.mul_mem_left _ sgn (Ideal.subset_span ⟨i, hi, rfl⟩)

/-- For `a : Fin n → LinftyReal D`, the ideal generated by the range of `a` equals the principal
ideal generated by `∑ i, |a i|`. -/
theorem span_range_eq_span_sum_abs {D : Type*} {n : ℕ} (a : Fin n → LinftyReal D) :
    Ideal.span (Set.range a) = Ideal.span {∑ i : Fin n, |a i|} := by
  simpa only [Finset.coe_univ, Set.image_univ] using
    span_image_finset_eq_span_sum_abs Finset.univ a

end LinftyReal

/-- `LinftyReal D` is a B\'ezout ring for every type $D$. -/
instance instIsBezoutLinftyReal (D : Type*) : IsBezout (LinftyReal D) where
  isPrincipal_of_FG I hI := by
    obtain ⟨s, rfl⟩ := hI
    have hs : Ideal.span (s : Set (LinftyReal D)) = Ideal.span {∑ a ∈ s, |a|} := by
      rw [← Set.image_id (s : Set (LinftyReal D))]
      exact LinftyReal.span_image_finset_eq_span_sum_abs s id
    rw [hs]
    infer_instance

open scoped _root_.BoundedContinuousFunction

/-- When $D$ has the discrete topology, the ideal generated by $\{a_i : i \in s\}$ in `D →ᵇ ℝ`
equals the principal ideal generated by $\sum_{i \in s} |a_i|$. -/
theorem span_image_finset_eq_span_sum_abs {D ι : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (s : Finset ι) (a : ι → D →ᵇ ℝ) :
    Ideal.span (a '' s) = Ideal.span {∑ i ∈ s, |a i|} := by
  let e : (D →ᵇ ℝ) ≃+* LinftyReal D := equivLinftyReal
  have hmap : Ideal.map e.toRingHom (Ideal.span (a '' s)) =
      Ideal.map e.toRingHom (Ideal.span {∑ i ∈ s, |a i|}) := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_singleton, map_sum]
    have heq : (fun x ↦ e.toRingHom (a x)) '' (s : Set ι) = (e ∘ a) '' s := rfl
    have hsum : ∑ i ∈ s, e.toRingHom |a i| = ∑ i ∈ s, |e (a i)| :=
      Finset.sum_congr rfl fun i _ ↦ equivLinftyReal_abs (a i)
    rw [heq, hsum]
    exact LinftyReal.span_image_finset_eq_span_sum_abs s (e ∘ a)
  have h := congrArg (Ideal.map e.symm.toRingHom) hmap
  rwa [Ideal.map_map, Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom,
    Ideal.map_id, Ideal.map_id] at h

/-- For `a : Fin n → (D →ᵇ ℝ)` on a discrete space $D$,
`Ideal.span (Set.range a) = Ideal.span {∑ i, |a i|}`. -/
theorem span_range_eq_span_sum_abs {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {n : ℕ} (a : Fin n → D →ᵇ ℝ) :
    Ideal.span (Set.range a) = Ideal.span {∑ i : Fin n, |a i|} := by
  simpa only [Finset.coe_univ, Set.image_univ] using
    span_image_finset_eq_span_sum_abs Finset.univ a

/-- For any discrete space $D$, the ring `D →ᵇ ℝ` of bounded functions on $D$ is B\'ezout. -/
theorem isBezout_of_discrete (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    IsBezout (D →ᵇ ℝ) :=
  Function.Surjective.isBezout (equivLinftyReal (D := D)).symm.toRingHom
    (equivLinftyReal (D := D)).symm.surjective

end BoundedContinuousFunction

namespace ContinuousMap

/-- For any discrete space $D$, $C(\mathrm{StoneCech}\ D, \mathbb{R})$ is a B\'ezout ring. -/
theorem isBezout_stoneCech_of_discrete (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    IsBezout C(StoneCech D, ℝ) :=
  Function.Surjective.isBezout (betaDiscreteRestrictionRingEquiv D).symm.toRingHom
    (betaDiscreteRestrictionRingEquiv D).symm.surjective

/-- $C(\mathrm{StoneCech}\ \mathbb{N}, \mathbb{R})$ is a B\'ezout ring. -/
theorem isBezout_stoneCech_nat : IsBezout C(StoneCech ℕ, ℝ) :=
  isBezout_stoneCech_of_discrete ℕ

end ContinuousMap

namespace PrimeSpectrum

open _root_.PrimeSpectrum

/-- Every compact open subset of the prime spectrum of a commutative B\'ezout ring is a basic open
$D(f)$. -/
theorem exists_basicOpen_eq_of_isBezout {R : Type*} [CommRing R] [IsBezout R]
    (U : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    ∃ f : R, (U : Set (PrimeSpectrum R)) = basicOpen f := by
  obtain ⟨I, hIfg, hI⟩ := isCompact_isOpen_iff_ideal.mp ⟨U.isCompact, U.isOpen⟩
  have hprinc : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hIfg
  obtain ⟨f, rfl⟩ := hprinc.principal
  refine ⟨f, ?_⟩
  rw [← hI, zeroLocus_span, basicOpen_eq_zeroLocus_compl]

/-- Every compact open subset of `PrimeSpectrum C(StoneCech ℕ, ℝ)` has the form $D(f)$. -/
theorem exists_basicOpen_eq_compactOpens_betaNat
    (U : TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneCech ℕ, ℝ))) :
    ∃ f : C(StoneCech ℕ, ℝ),
      (U : Set (PrimeSpectrum C(StoneCech ℕ, ℝ))) = basicOpen f :=
  @exists_basicOpen_eq_of_isBezout _ _ ContinuousMap.isBezout_stoneCech_nat U

/-- Every compact open subset of `PrimeSpectrum (BoundedContinuousFunction.LinftyReal ℕ)` has the
form $D(f)$. -/
theorem exists_basicOpen_eq_compactOpens_linftyNat
    (U : TopologicalSpace.CompactOpens
      (PrimeSpectrum (BoundedContinuousFunction.LinftyReal ℕ))) :
    ∃ f : BoundedContinuousFunction.LinftyReal ℕ,
      (U : Set (PrimeSpectrum (BoundedContinuousFunction.LinftyReal ℕ))) = basicOpen f :=
  exists_basicOpen_eq_of_isBezout U

end PrimeSpectrum

namespace TopologicalSpace.CompactOpens

open _root_.TopologicalSpace _root_.TopologicalSpace.CompactOpens

/-- If $Y$ is a spectral space and `CompactOpens Y` is a Heyting lattice, then Heyting
implication in `CompactOpens Y` coincides with Heyting implication in `Opens Y`. -/
theorem heytingImp_eq_opens_himp {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    [IsHeytingLattice (CompactOpens Y)] (U V : CompactOpens Y) :
    ((heytingImp U V : CompactOpens Y) : Set Y) = ((U.toOpens ⇨ V.toOpens : Opens Y) : Set Y) := by
  refine le_antisymm ?_ ?_
  · have hle : (heytingImp U V).toOpens ≤ U.toOpens ⇨ V.toOpens := by
      rw [le_himp_iff]
      change ((heytingImp U V ⊓ U : CompactOpens Y) : Set Y) ⊆ (V : Set Y)
      exact SetLike.coe_subset_coe.mpr heytingImp_inf_le
    exact hle
  · intro y hy
    obtain ⟨S, ⟨hSo, hSc⟩, hyS, hSH⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hy
        (U.toOpens ⇨ V.toOpens).isOpen
    let C : CompactOpens Y := ⟨⟨S, hSc⟩, hSo⟩
    have hCU_le : C ⊓ U ≤ V := by
      have hC_le : C.toOpens ≤ U.toOpens ⇨ V.toOpens := hSH
      rw [le_himp_iff] at hC_le
      exact hC_le
    have hCW : C ≤ heytingImp U V := le_heytingImp_iff.mpr hCU_le
    exact hCW hyS

/-- In a spectral space whose compact opens form a Heyting lattice, every implication
`U.toOpens ⇨ V.toOpens` in `Opens Y` is compact. -/
theorem isCompact_coe_opens_himp {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    [IsHeytingLattice (CompactOpens Y)] (U V : CompactOpens Y) :
    IsCompact ((U.toOpens ⇨ V.toOpens : Opens Y) : Set Y) := by
  rw [← heytingImp_eq_opens_himp U V]
  exact (heytingImp U V).isCompact

end TopologicalSpace.CompactOpens

namespace PrimeSpectrum

open _root_.PrimeSpectrum

/-- Membership characterization for the colon ideal $(\sqrt{(g)} : f)$: $a \in (\sqrt{(g)} : f)$
if and only if $a f \in \sqrt{(g)}$. -/
theorem mem_radical_span_singleton_colon_iff {R : Type*} [CommRing R] {a f g : R} :
    a ∈ (Ideal.span {g}).radical.colon (Ideal.span {f}) ↔ a * f ∈ (Ideal.span {g}).radical :=
  Ideal.mem_colon_span_singleton

/-- In the frame `Opens (PrimeSpectrum R)`, the Heyting implication $D(f) \Rightarrow D(g)$
equals $D((\sqrt{(g)} : f))$. -/
theorem basicOpen_himp_opens_eq_specOpenOfIdeal_colon {R : Type*} [CommRing R] (f g : R) :
    ((basicOpen f ⇨ basicOpen g : TopologicalSpace.Opens (PrimeSpectrum R)) :
      Set (PrimeSpectrum R)) =
      specOpenOfIdeal ((Ideal.span {g}).radical.colon (Ideal.span {f})) := by
  ext p
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_himp, mem_specOpenOfIdeal_iff,
    mem_radical_span_singleton_colon_iff]
  constructor
  · rintro ⟨W, hWU, hpW⟩
    obtain ⟨S, ⟨a, rfl⟩, hpS, hSW⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpW W.isOpen
    refine ⟨a, ?_, hpS⟩
    rw [← basicOpen_subset_iff_mem_radical_span, ← basicOpen_inter_eq_mul]
    intro q ⟨hqa, hqf⟩
    exact hWU ⟨hSW hqa, hqf⟩
  · rintro ⟨a, haf, hpa⟩
    refine ⟨basicOpen a, ?_, hpa⟩
    change (basicOpen a : Set (PrimeSpectrum R)) ∩ (basicOpen f : Set (PrimeSpectrum R)) ⊆
      (basicOpen g : Set (PrimeSpectrum R))
    rw [basicOpen_inter_eq_mul, basicOpen_subset_iff_mem_radical_span]
    exact haf

/-- For a commutative B\'ezout ring $R$, the lattice of compact open subsets of `PrimeSpectrum R`
is a Heyting lattice if and only if for every $f, g \in R$, the colon ideal $(\sqrt{(g)} : f)$ has
principal radical, i.e. $\sqrt{(\sqrt{(g)} : f)} = \sqrt{(k)}$ for some $k \in R$. -/
theorem isHeytingLattice_compactOpens_iff_exists_radical_colon_eq {R : Type*} [CommRing R]
    [IsBezout R] :
    IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum R)) ↔
      ∀ f g : R, ∃ k : R,
        ((Ideal.span {g}).radical.colon (Ideal.span {f})).radical = (Ideal.span {k}).radical := by
  constructor
  · intro hHeyt f g
    have hcomp : IsCompact
        (specOpenOfIdeal ((Ideal.span {g}).radical.colon (Ideal.span {f}))) := by
      rw [← basicOpen_himp_opens_eq_specOpenOfIdeal_colon f g]
      exact TopologicalSpace.CompactOpens.isCompact_coe_opens_himp
        (compactBasicOpen f) (compactBasicOpen g)
    let W : TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
      ⟨⟨specOpenOfIdeal ((Ideal.span {g}).radical.colon (Ideal.span {f})), hcomp⟩,
        isOpen_specOpenOfIdeal _⟩
    obtain ⟨k, hk⟩ := exists_basicOpen_eq_of_isBezout W
    refine ⟨k, ?_⟩
    rw [← specOpenOfIdeal_eq_iff_radical_eq, specOpenOfIdeal_span_singleton]
    exact hk
  · intro hcolon
    rw [isHeytingLattice_iff]
    intro U V
    obtain ⟨f, hf⟩ := exists_basicOpen_eq_of_isBezout U
    obtain ⟨g, hg⟩ := exists_basicOpen_eq_of_isBezout V
    obtain ⟨k, hk⟩ := hcolon f g
    have hKeq : (basicOpen k : Set (PrimeSpectrum R)) =
        ((U.toOpens ⇨ V.toOpens : TopologicalSpace.Opens (PrimeSpectrum R)) :
          Set (PrimeSpectrum R)) := by
      have hU : U.toOpens = basicOpen f := TopologicalSpace.Opens.ext hf
      have hV : V.toOpens = basicOpen g := TopologicalSpace.Opens.ext hg
      rw [hU, hV, basicOpen_himp_opens_eq_specOpenOfIdeal_colon f g,
        ← specOpenOfIdeal_span_singleton k, specOpenOfIdeal_eq_iff_radical_eq]
      exact hk.symm
    refine ⟨compactBasicOpen k, fun W ↦ ?_⟩
    have hW1 : W ≤ compactBasicOpen k ↔ W.toOpens ≤ U.toOpens ⇨ V.toOpens := by
      change (W : Set (PrimeSpectrum R)) ⊆ (compactBasicOpen k : Set (PrimeSpectrum R)) ↔
        (W : Set (PrimeSpectrum R)) ⊆
          ((U.toOpens ⇨ V.toOpens : TopologicalSpace.Opens (PrimeSpectrum R)) :
            Set (PrimeSpectrum R))
      rw [coe_compactBasicOpen, hKeq]
    rw [hW1, le_himp_iff]
    rfl

end PrimeSpectrum

end Papers.arxiv_2608_08251

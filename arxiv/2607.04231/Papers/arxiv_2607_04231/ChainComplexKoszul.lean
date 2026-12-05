module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.Set.PowersetCard
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.RingTheory.KoszulComplex.Basic

import PaperLib.RingTheory.GradedResolution.KoszulResolution
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.RingTheory.KoszulComplex.Basis
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Koszul Strand Homology and Minimal-Resolution Graded Betti Numbers

This module establishes chain-complex homology dimension helpers, finite multidegree enumeration,
the homogeneous degree-`j` Koszul strand complex `(K_•(M))_j` of a graded
`MvPolynomial V k`-module `M`, and the syzygy identity
`polyBetti M i j = Module.finrank k ((koszulStrand M j).homology i)`, proved in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_04231.chainHomologyZeroEquiv`,
  `Papers.arxiv_2607_04231.chainHomologySuccEquiv`,
  `Papers.arxiv_2607_04231.chainOutRank`,
  `Papers.arxiv_2607_04231.chainOutRank_zero`,
  `Papers.arxiv_2607_04231.chainOutRank_succ`,
  `Papers.arxiv_2607_04231.finrank_chainHomology_eq_dual`.
* `Papers.arxiv_2607_04231.multidegFinset`,
  `Papers.arxiv_2607_04231.mem_multidegFinset_iff`,
  `Papers.arxiv_2607_04231.mvPolynomialGradeEquivFinsupp`.
* `Papers.arxiv_2607_04231.koszulMatrix`,
  `Papers.arxiv_2607_04231.koszulMatrix_eq`,
  `Papers.arxiv_2607_04231.KoszulStrandSpace`,
  `Papers.arxiv_2607_04231.koszulStrandD`,
  `Papers.arxiv_2607_04231.koszulStrandD_coe_apply`,
  `Papers.arxiv_2607_04231.koszulStrand`,
  `Papers.arxiv_2607_04231.koszulStrand_X`,
  `Papers.arxiv_2607_04231.koszulStrand_d`,
  `Papers.arxiv_2607_04231.koszulStrandMap`,
  `Papers.arxiv_2607_04231.polyBetti_eq_finrank_koszulStrand_homology`.

## Source correspondence

Foundational commutative-algebra infrastructure supporting Hang–Tam–Vu (`arXiv:2607.04231v1`,
Section 2.1): identifying graded Betti numbers `β_{i,j}(M)` with the `k`-dimensions of Koszul
homology strands.

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory CategoryTheory.Abelian TauCeti

/-! ### 1. Chain-complex homology helpers -/

section HomologyHelpers

universe u

variable {k : Type u} [Field k]

private theorem moduleCatToCycles_range_eq (S' : ShortComplex (ModuleCat.{u} k)) :
    LinearMap.range S'.moduleCatToCycles =
      (LinearMap.range S'.f.hom).comap (LinearMap.ker S'.g.hom).subtype := by
  ext ⟨b, hb⟩
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

private theorem finrank_comap_subtype_of_le {B : Type u} [AddCommGroup B] [Module k B]
    {L K : Submodule k B} (h : L ≤ K) :
    Module.finrank k (L.comap K.subtype) = Module.finrank k L := by
  have he : (L.comap K.subtype) ≃ₗ[k] L :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, h y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact he.finrank_eq

private noncomputable def piQuotientLinearEquiv {I : Type u} (M : I → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (S : ∀ i, Submodule k (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ S) ≃ₗ[k] (∀ i, M i ⧸ S i) := by
  classical
  let f : (∀ i, M i) →ₗ[k] (∀ i, M i ⧸ S i) :=
    { toFun := fun x i ↦ (S i).mkQ (x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hker : LinearMap.ker f = Submodule.pi Set.univ S := by
    ext x
    simp [f, LinearMap.mem_ker, funext_iff, Submodule.mem_pi, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective f := fun y ↦
    ⟨fun i ↦ Quotient.out (y i), funext fun i ↦ Quotient.out_eq (y i)⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

/-- Canonical `k`-linear equivalence identifying `C.homology 0` with `C.X 0 ⧸ range (C.d 1 0)`
for an `ℕ`-indexed chain complex `C` of `k`-modules. -/
noncomputable def chainHomologyZeroEquiv
    (C : ChainComplex (ModuleCat.{u} k) ℕ) :
    C.homology 0 ≃ₗ[k] (C.X 0 ⧸ LinearMap.range (C.d 1 0).hom) := by
  let S' := C.sc' 1 0 ((ComplexShape.down ℕ).next 0)
  have heq : S'.g = 0 := by
    change C.d 0 ((ComplexShape.down ℕ).next 0) = 0
    exact C.shape 0 _ (by simp)
  have hker : LinearMap.ker S'.g.hom = ⊤ := by rw [heq]; simp
  let e0 : C.homology 0 ≃ₗ[k] S'.moduleCatLeftHomologyData.H :=
    ((ShortComplex.homologyMapIso (C.isoSc' 1 0 ((ComplexShape.down ℕ).next 0) (by simp) rfl)).trans
      S'.moduleCatHomologyIso).toLinearEquiv
  have hrange : LinearMap.range S'.moduleCatToCycles =
      (LinearMap.range (C.d 1 0).hom).comap (LinearMap.ker S'.g.hom).subtype := by
    rw [moduleCatToCycles_range_eq]; rfl
  refine e0.trans (Submodule.Quotient.equiv (R := k) (R₂ := k)
    (LinearMap.range S'.moduleCatToCycles) (LinearMap.range (C.d 1 0).hom)
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv) ?_)
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨x, _⟩, hx, rfl⟩
    have hx' : ⟨x, ‹_›⟩ ∈ LinearMap.range S'.moduleCatToCycles := ⟨hx.choose, hx.choose_spec⟩
    rw [hrange] at hx'; exact hx'
  · rintro hy
    have hy' : ⟨y, hker ▸ Submodule.mem_top⟩ ∈ LinearMap.range S'.moduleCatToCycles := by
      rw [hrange]; exact hy
    obtain ⟨w, hw⟩ := hy'
    exact ⟨⟨y, hker ▸ Submodule.mem_top⟩, ⟨w, hw⟩, rfl⟩

/-- Canonical `k`-linear equivalence identifying `C.homology (n + 1)` with
`ker (C.d (n + 1) n) ⧸ range (C.d (n + 2) (n + 1))`. -/
noncomputable def chainHomologySuccEquiv
    (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    C.homology (n + 1) ≃ₗ[k]
      LinearMap.ker (C.d (n + 1) n).hom ⧸
        (LinearMap.range (C.d (n + 2) (n + 1)).hom).comap
          (LinearMap.ker (C.d (n + 1) n).hom).subtype := by
  let S' := C.sc' (n + 2) (n + 1) n
  let e0 : C.homology (n + 1) ≃ₗ[k] S'.moduleCatLeftHomologyData.H :=
    ((ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n (by simp) (by simp))).trans
      S'.moduleCatHomologyIso).toLinearEquiv
  have hrange : LinearMap.range S'.moduleCatToCycles =
      (LinearMap.range (C.d (n + 2) (n + 1)).hom).comap
        (LinearMap.ker (C.d (n + 1) n).hom).subtype := by
    rw [moduleCatToCycles_range_eq]; rfl
  exact e0.trans (Submodule.quotEquivOfEq _ _ hrange)

/-- Rank of the outgoing differential out of degree `n` (`0` when `n = 0`). -/
@[expose] noncomputable def chainOutRank (C : ChainComplex (ModuleCat.{u} k) ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => Module.finrank k (LinearMap.range (C.d (p + 1) p).hom)

@[simp]
theorem chainOutRank_zero (C : ChainComplex (ModuleCat.{u} k) ℕ) :
    chainOutRank C 0 = 0 := rfl

@[simp]
theorem chainOutRank_succ (C : ChainComplex (ModuleCat.{u} k) ℕ) (p : ℕ) :
    chainOutRank C (p + 1) = Module.finrank k (LinearMap.range (C.d (p + 1) p).hom) := rfl

private theorem chain_finrank_homology_identity
    (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ)
    [∀ p, Module.Finite k (C.X p)] :
    Module.finrank k (C.homology n) + chainOutRank C n +
        Module.finrank k (LinearMap.range (C.d (n + 1) n).hom) =
      Module.finrank k (C.X n) := by
  cases n with
  | zero =>
      rw [(chainHomologyZeroEquiv C).finrank_eq, chainOutRank, add_zero]
      exact (LinearMap.range (C.d 1 0).hom).finrank_quotient_add_finrank
  | succ p =>
      rw [(chainHomologySuccEquiv C p).finrank_eq, chainOutRank]
      have hsub : LinearMap.range (C.d (p + 2) (p + 1)).hom ≤
          LinearMap.ker (C.d (p + 1) p).hom := by
        rw [LinearMap.range_le_ker_iff]
        have hdd := congrArg ModuleCat.Hom.hom (C.d_comp_d (p + 2) (p + 1) p)
        rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at hdd
        exact hdd
      have hcomap : Module.finrank k ((LinearMap.range (C.d (p + 2) (p + 1)).hom).comap
          (LinearMap.ker (C.d (p + 1) p).hom).subtype) =
          Module.finrank k (LinearMap.range (C.d (p + 2) (p + 1)).hom) :=
        finrank_comap_subtype_of_le hsub
      have hq := ((LinearMap.range (C.d (p + 2) (p + 1)).hom).comap
        (LinearMap.ker (C.d (p + 1) p).hom).subtype).finrank_quotient_add_finrank
      rw [hcomap] at hq
      have hrk := (C.d (p + 1) p).hom.finrank_range_add_finrank_ker
      change _ + Module.finrank k (LinearMap.range (C.d (p + 2) (p + 1)).hom) = _ at hq
      change _ + Module.finrank k (LinearMap.range (C.d (p + 2) (p + 1)).hom) = _
      omega

/-- Rank-nullity comparison for dual finite-dimensional chain complexes: matching chain ranks and
outgoing/incoming differential ranks forces equal homology dimensions. -/
theorem finrank_chainHomology_eq_dual
    (C D : ChainComplex (ModuleCat.{u} k) ℕ) (n r : ℕ)
    [∀ p, Module.Finite k (C.X p)] [∀ p, Module.Finite k (D.X p)]
    (hX : Module.finrank k (C.X n) = Module.finrank k (D.X r))
    (hout : chainOutRank C n = Module.finrank k (LinearMap.range (D.d (r + 1) r).hom))
    (hin : Module.finrank k (LinearMap.range (C.d (n + 1) n).hom) = chainOutRank D r) :
    Module.finrank k (C.homology n) = Module.finrank k (D.homology r) := by
  have hC := chain_finrank_homology_identity C n
  have hD := chain_finrank_homology_identity D r
  omega

end HomologyHelpers

/-! ### 2. Finite multidegree enumeration and finite-dimensionality of graded pieces -/

section MultidegreeBasis

universe u

variable (V : Type u) (k : Type u) [Field k] [Finite V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Finite set of exponent vectors `b : V →₀ ℕ` whose total degree equals `j : ℤ`. -/
noncomputable def multidegFinset (j : ℤ) : Finset (V →₀ ℕ) := by
  classical
  let _ := Fintype.ofFinite V
  exact if 0 ≤ j then
    let n := j.toNat
    ((Fintype.piFinset fun _ : V ↦ Finset.range (n + 1)).image
      (fun f : V → ℕ ↦ Finsupp.equivFunOnFinite.symm f)).filter
        (fun b : V →₀ ℕ ↦ b.degree = n)
  else ∅

/-- `b ∈ multidegFinset V j` if and only if `(b.degree : ℤ) = j`. -/
@[simp, grind =]
theorem mem_multidegFinset_iff {j : ℤ} {b : V →₀ ℕ} :
    b ∈ multidegFinset V j ↔ (b.degree : ℤ) = j := by
  classical
  let _ := Fintype.ofFinite V
  rw [multidegFinset]
  split_ifs with hj
  · rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hdeg⟩; omega
    · intro hdeg
      refine ⟨⟨fun v ↦ b v, ?_, Finsupp.equivFunOnFinite.left_inv b⟩, by omega⟩
      rw [Fintype.mem_piFinset]
      intro v
      rw [Finset.mem_range]
      have hle : b v ≤ b.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le (b x)) (Finset.mem_univ v)
      omega
  · simp only [Finset.notMem_empty, false_iff]
    intro hdeg; omega

/-- Canonical `k`-linear equivalence between the degree-`p` piece of `MvPolynomial V k` and
functions on `multidegFinset V p`. -/
noncomputable def mvPolynomialGradeEquivFinsupp (p : ℤ) :
    mvPolynomialGrade V k p ≃ₗ[k] (multidegFinset V p → k) := by
  classical
  have hmem : ∀ f : MvPolynomial V k, f ∈ mvPolynomialGrade V k p ↔
      ∀ b ∈ f.support, b ∈ multidegFinset V p := fun f ↦ by
    simp only [mem_multidegFinset_iff]
    by_cases hp : 0 ≤ p
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule,
        MvPolynomial.IsHomogeneous]
      have hwt : ∀ b : V →₀ ℕ, Finsupp.weight (1 : V → ℕ) b = b.degree := fun b ↦ by
        simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]; rfl
      refine ⟨fun h b hb ↦ by
          have := h (MvPolynomial.mem_support_iff.mp hb)
          rw [hwt] at this; omega,
        fun h b hb ↦ by
          by_cases hbf : b ∈ f.support
          · rw [hwt]; exact Nat.cast_injective (h b hbf)
          · exact False.elim (hb (MvPolynomial.notMem_support_iff.mp hbf))⟩
    · rw [mvPolynomialGrade_of_neg V k (not_le.mp hp), Submodule.mem_bot]
      refine ⟨fun h b hb ↦ by subst h; simp at hb, fun h ↦ MvPolynomial.ext _ _ fun b ↦ ?_⟩
      by_contra hne
      have := h b (MvPolynomial.mem_support_iff.mpr (by simpa using hne))
      omega
  refine
    { toFun := fun f b ↦ f.1.coeff b.1
      invFun := fun c ↦ ⟨∑ b ∈ multidegFinset V p,
        if hb : b ∈ multidegFinset V p then MvPolynomial.monomial b (c ⟨b, hb⟩) else 0, by
        rw [hmem]
        intro b hb
        obtain ⟨b', hb', hsupp⟩ := Finset.mem_biUnion.mp
          (MvPolynomial.support_sum (s := multidegFinset V p) hb)
        simp only [hb', dite_true] at hsupp
        exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsupp)) ▸ hb'⟩
      left_inv := fun f ↦ Subtype.ext (MvPolynomial.ext _ _ fun b ↦ by
        dsimp only
        rw [MvPolynomial.coeff_sum]
        by_cases hb : b ∈ multidegFinset V p
        · rw [Finset.sum_eq_single b (fun b' hb' hne ↦ by
            simp only [hb', dite_true, MvPolynomial.coeff_monomial, ite_eq_right_iff]
            exact fun h ↦ absurd h hne) (fun h ↦ absurd hb h)]
          simp only [hb, dite_true, MvPolynomial.coeff_monomial, ↓reduceIte]
        · rw [Finset.sum_eq_zero fun b' hb' ↦ by
            simp only [hb', dite_true, MvPolynomial.coeff_monomial, ite_eq_right_iff]
            exact fun h ↦ absurd (h ▸ hb') hb]
          symm
          exact by_contra fun hne ↦ hb ((hmem f.1).mp f.2 b (MvPolynomial.mem_support_iff.mpr hne)))
      right_inv := fun c ↦ funext fun ⟨b, hb⟩ ↦ by
        dsimp only
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b (fun b' hb' hne ↦ by
          simp only [hb', dite_true, MvPolynomial.coeff_monomial, ite_eq_right_iff]
          exact fun h ↦ absurd h hne) (fun h ↦ absurd hb h)]
        simp only [hb, dite_true, MvPolynomial.coeff_monomial, ↓reduceIte]
      map_add' := fun a b ↦ funext fun m ↦ Finsupp.ext_iff.mp (AddMonoidAlgebra.coeff_add a.1 b.1) m
      map_smul' := fun _ _ ↦ funext fun _ ↦ MvPolynomial.coeff_smul _ _ _ }

/-- Every degree-`p` piece `mvPolynomialGrade V k p` is finite-dimensional over `k` when `V` is
finite. -/
scoped instance instModuleFiniteMvPolynomialGrade (p : ℤ) :
    Module.Finite k (mvPolynomialGrade V k p) :=
  Module.Finite.equiv (mvPolynomialGradeEquivFinsupp V k p).symm

/-- Every degree-`p` piece of `GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)` is
finite-dimensional over `k`. -/
scoped instance instModuleFinitePieceRegular (p : ℤ) :
    Module.Finite k ((GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece p) := by
  have he : ((GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece p) ≃ₗ[k]
      mvPolynomialGrade V k p :=
    LinearEquiv.ofEq _ _ (congrFun (InternalGrading.ofDecomposition_piece _) p)
  exact Module.Finite.equiv he.symm

end MultidegreeBasis

/-! ### 3. Homogeneous Koszul strand complex and minimal-resolution Betti identity -/

section KoszulStrand

universe u

attribute [local instance] mvPolynomialGradedAlgebra

private theorem mem_regular_piece_iff {V k : Type*} [CommRing k] (q : ℤ)
    (x : MvPolynomial V k) :
    x ∈ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece q ↔
      x ∈ mvPolynomialGrade V k q := by
  rw [show (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).grading.piece q =
    mvPolynomialGrade V k q from congrFun (InternalGrading.ofDecomposition_piece _) q]

private noncomputable def koszulPhi (V k : Type u) [CommRing k] [Finite V] :
    Module.Dual (MvPolynomial V k) (V → MvPolynomial V k) :=
  let _ := Fintype.ofFinite V
  Fintype.linearCombination (MvPolynomial V k) (MvPolynomial.X : V → MvPolynomial V k)

variable {V k : Type u} [Field k] [Finite V] [LinearOrder V]

/-- Matrix entry `(s, t)` of the degree-`q` Koszul differential on coordinate variables `X v`
in the exterior basis of `V → MvPolynomial V k`. -/
noncomputable def koszulMatrix (q : ℕ) (s : Set.powersetCard V (q + 1))
    (t : Set.powersetCard V q) : MvPolynomial V k :=
  let _ := Fintype.ofFinite V
  ((Pi.basisFun (MvPolynomial V k) V).exteriorPower q).repr
    (TauCeti.koszulDifferential (koszulPhi V k) q
      ((Pi.basisFun (MvPolynomial V k) V).exteriorPower (q + 1) s)) t

/-- Explicit deletion-sign expansion of `koszulMatrix q s t`. -/
theorem koszulMatrix_eq (q : ℕ) (s : Set.powersetCard V (q + 1))
    (t : Set.powersetCard V q) :
    koszulMatrix (k := k) q s t =
      ∑ v ∈ s.val, if t.val = s.val.erase v then
        (ExteriorAlgebra.basisEraseSign v s.val : ℤ) • (MvPolynomial.X v : MvPolynomial V k)
      else 0 := by
  classical
  let _ := Fintype.ofFinite V
  let b := Pi.basisFun (MvPolynomial V k) V
  have hsum : TauCeti.koszulDifferential (koszulPhi V k) q (b.exteriorPower (q + 1) s) =
      ∑ v : V, if hv : v ∈ s.val then
        (MvPolynomial.X v : MvPolynomial V k) • (ExteriorAlgebra.basisEraseSign v s.val •
          b.exteriorPower q (Set.powersetCard.ofCard (s := s.val.erase v)
            (by simp [Finset.card_erase_of_mem hv, Set.powersetCard.card_eq])))
      else 0 := by
    rw [b.koszulDifferential_eq_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hφ : koszulPhi V k (b v) = MvPolynomial.X v := by simp [koszulPhi, b]
    rw [hφ]
    split_ifs with hv
    · rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem hv]
    · rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem hv, smul_zero]
  rw [koszulMatrix, hsum, ← LinearEquiv.coe_toLinearMap, map_sum,
    Finsupp.finsetSum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ s.val) (fun v _ hv ↦ by simp [hv])]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  simp only [hv, dite_true, LinearEquiv.coe_toLinearMap, map_smul, map_zsmul_unit,
    Finsupp.smul_apply]
  split_ifs with hteq
  · have hsub : Set.powersetCard.ofCard (s := s.val.erase v)
        (by simp [Finset.card_erase_of_mem hv, Set.powersetCard.card_eq]) = t :=
      Subtype.ext hteq.symm
    rw [hsub, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp [← Int.cast_smul_eq_zsmul (MvPolynomial V k), Units.smul_def, smul_eq_mul, mul_comm]
  · have hsub : Set.powersetCard.ofCard (s := s.val.erase v)
        (by simp [Finset.card_erase_of_mem hv, Set.powersetCard.card_eq]) ≠ t :=
      fun h ↦ hteq (congrArg Subtype.val h).symm
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hsub.symm]
    simp

private theorem koszulMatrix_mem_grade_one (q : ℕ) (s : Set.powersetCard V (q + 1))
    (t : Set.powersetCard V q) :
    koszulMatrix (k := k) q s t ∈ mvPolynomialGrade V k 1 := by
  rw [koszulMatrix_eq]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  split_ifs
  · exact zsmul_mem (X_mem_mvPolynomialGrade_one V k v) _
  · exact Submodule.zero_mem _

/-- Homogeneous degree-`j` space in degree `q` of the Koszul complex of a graded module `N`
with respect to the coordinate variables `MvPolynomial.X v`. -/
abbrev KoszulStrandSpace (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (q : ℕ) : Type u :=
  Set.powersetCard V q → ↥(N.grading.piece (j - q))

/-- The degree-`q` Koszul differential on the degree-`j` strand of `N`. -/
@[expose] noncomputable def koszulStrandD (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (q : ℕ) :
    KoszulStrandSpace N j (q + 1) →ₗ[k] KoszulStrandSpace N j q where
  toFun z t :=
    let _ := Fintype.ofFinite V
    ⟨∑ s : Set.powersetCard V (q + 1), koszulMatrix (k := k) q s t • (z s : N),
      Submodule.sum_mem _ fun s _ ↦ by
        have hm : (koszulMatrix (k := k) q s t) • (z s : N) ∈
            N.grading.piece (1 + (j - ((q + 1 : ℕ) : ℤ))) :=
          SetLike.GradedSMul.smul_mem (koszulMatrix_mem_grade_one q s t) (z s).2
        simpa only [show (1 : ℤ) + (j - ((q + 1 : ℕ) : ℤ)) = j - q by push_cast; omega] using hm⟩
  map_add' z w := by
    let _ := Fintype.ofFinite V
    ext t; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    let _ := Fintype.ofFinite V
    ext t
    simp only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul, smul_comm _ c, ← Finset.smul_sum]

end KoszulStrand

section KoszulStrandFintype

universe u

variable {V k : Type u} [Field k] [Fintype V] [LinearOrder V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Consecutive Koszul differential matrices multiply to zero. -/
theorem koszulMatrix_comp_eq_zero (q : ℕ) (s : Set.powersetCard V (q + 2))
    (u : Set.powersetCard V q) :
    ∑ t : Set.powersetCard V (q + 1),
      koszulMatrix (k := k) q t u * koszulMatrix (k := k) (q + 1) s t = 0 := by
  classical
  have := Classical.decEq V
  let b := Pi.basisFun (MvPolynomial V k) V
  have hdd := TauCeti.koszulDifferential_koszulDifferential (koszulPhi (V := V) (k := k)) q
    (b.exteriorPower (q + 2) s)
  have hexp : TauCeti.koszulDifferential (koszulPhi V k) (q + 1) (b.exteriorPower (q + 2) s) =
      ∑ t : Set.powersetCard V (q + 1),
        koszulMatrix (k := k) (q + 1) s t • b.exteriorPower (q + 1) t :=
    ((b.exteriorPower (q + 1)).sum_repr
      (TauCeti.koszulDifferential (koszulPhi V k) (q + 1) (b.exteriorPower (q + 2) s))).symm
  rw [hexp, map_sum] at hdd
  have hu := congrArg (fun x ↦ ((b.exteriorPower q).repr.toLinearMap x) u) hdd
  rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at hu
  rw [← hu]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul]
  change koszulMatrix (k := k) q t u * koszulMatrix (k := k) (q + 1) s t =
    ((b.exteriorPower q).repr.toLinearMap
      (koszulMatrix (k := k) (q + 1) s t •
        TauCeti.koszulDifferential (koszulPhi V k) q (b.exteriorPower (q + 1) t))) u
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Pointwise evaluation of `koszulStrandD N j q` in the ambient graded module `N`. -/
@[simp]
theorem koszulStrandD_coe_apply
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (q : ℕ) (z : KoszulStrandSpace N j (q + 1)) (t : Set.powersetCard V q) :
    ((koszulStrandD N j q z t : ↥(N.grading.piece (j - q))) : N) =
      ∑ s : Set.powersetCard V (q + 1), koszulMatrix (k := k) q s t • (z s : N) := by
  dsimp only [koszulStrandD, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp

end KoszulStrandFintype

section KoszulStrand

universe u

variable {V k : Type u} [Field k] [Finite V] [LinearOrder V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Successive differentials of `koszulStrandD` compose to zero. -/
theorem koszulStrandD_comp (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (q : ℕ) :
    (koszulStrandD N j q).comp (koszulStrandD N j (q + 1)) = 0 := by
  classical
  have := Classical.decEq V
  let _ := Fintype.ofFinite V
  apply LinearMap.ext; intro z; funext u; apply Subtype.ext
  change ∑ t : Set.powersetCard V (q + 1), koszulMatrix (k := k) q t u •
      (∑ s : Set.powersetCard V (q + 2), koszulMatrix (k := k) (q + 1) s t • (z s : N)) = 0
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Finset.sum_smul]
  have hcomp := koszulMatrix_comp_eq_zero (k := k) q s u
  change (∑ t : Set.powersetCard V (q + 1),
    koszulMatrix (k := k) q t u * koszulMatrix (k := k) (q + 1) s t) = 0 at hcomp
  rw [hcomp, zero_smul]

/-- The degree-`j` homogeneous Koszul strand complex `(K_•(N))_j` of a graded
`MvPolynomial V k`-module `N`. -/
@[expose] noncomputable def koszulStrand (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of k (KoszulStrandSpace N j q))
    (fun q ↦ ModuleCat.ofHom (koszulStrandD N j q))
    fun q ↦ ModuleCat.hom_ext (koszulStrandD_comp N j q)

/-- Degree-`q` object of `koszulStrand N j`. -/
@[simp]
theorem koszulStrand_X (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (q : ℕ) :
    (koszulStrand N j).X q = ModuleCat.of k (KoszulStrandSpace N j q) := rfl

/-- Differential of `koszulStrand N j` from degree `q + 1` to `q`. -/
@[simp]
theorem koszulStrand_d (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (q : ℕ) :
    (koszulStrand N j).d (q + 1) q = ModuleCat.ofHom (koszulStrandD N j q) := by
  simp [koszulStrand]

/-- Chain map on degree-`j` Koszul strand complexes induced by a graded module morphism. -/
noncomputable def koszulStrandMap {N N' : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : N ⟶ N') (j : ℤ) : koszulStrand N j ⟶ koszulStrand N' j where
  f q := ModuleCat.ofHom
    { toFun := fun z s ↦ ⟨f.hom (z s), GradedModuleCat.map_mem f (z s).2⟩
      map_add' := fun _ _ ↦ by ext s; simp
      map_smul' := fun _ _ ↦ by ext s; simp }
  comm' := by
    let _ := Fintype.ofFinite V
    rintro _ q rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro z; funext t; apply Subtype.ext
    simp only [koszulStrand_d]
    change ∑ s : Set.powersetCard V (q + 1), koszulMatrix (k := k) q s t • f.hom (z s : N) =
      f.hom (∑ s : Set.powersetCard V (q + 1), koszulMatrix (k := k) q s t • (z s : N))
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (map_smul f.hom _ _).symm

private theorem koszulStrandMap_shortExact
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))} (hS : S.ShortExact) (j : ℤ) :
    (ShortComplex.mk (koszulStrandMap S.f j) (koszulStrandMap S.g j)
      (HomologicalComplex.hom_ext _ _ fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
        funext fun s ↦ Subtype.ext (by
          change S.g.hom (S.f.hom (z s)) = 0
          rw [← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, S.zero]; rfl)))).ShortExact := by
  have hmono : Function.Injective S.f.hom :=
    (GradedModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hepi : Function.Surjective S.g.hom :=
    (GradedModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  have hex : Function.Exact S.f.hom S.g.hom :=
    GradedModuleCat.exact_iff.mp hS.exact
  let SK := ShortComplex.mk (koszulStrandMap S.f j) (koszulStrandMap S.g j)
    (HomologicalComplex.hom_ext _ _ fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
      funext fun s ↦ Subtype.ext (by
        change S.g.hom (S.f.hom (z s)) = 0
        rw [← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, S.zero]; rfl)))
  have hdeg : ∀ q, (SK.map
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℕ) q)).ShortExact := fun q ↦ by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      have hpre : ∀ s, ∃ x : S.X₁.grading.piece (j - q), S.f.hom x = (z s : S.X₂) := fun s ↦ by
        have hz' : S.g.hom (z s) = 0 :=
          congrArg (fun w : KoszulStrandSpace S.X₃ j q ↦ (w s : S.X₃)) hz
        obtain ⟨x', hx'⟩ := (hex _).mp hz'
        let x : S.X₁.grading.piece (j - q) :=
          DirectSum.decompose S.X₁.grading.piece x' (j - q)
        refine ⟨x, ?_⟩
        have hcomp := S.f.isHomogeneous.map_decompose (j - q) x'
        rw [hx', add_zero, DirectSum.decompose_of_mem_same S.X₂.grading.piece (z s).2] at hcomp
        exact hcomp
      choose x hx using hpre
      exact ⟨x, funext fun s ↦ Subtype.ext (hx s)⟩
    · rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      funext s
      exact Subtype.ext (hmono (congrArg (fun w : KoszulStrandSpace S.X₂ j q ↦ (w s : S.X₂)) hxy))
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      have hpre : ∀ s, ∃ x : S.X₂.grading.piece (j - q), S.g.hom x = (y s : S.X₃) := fun s ↦ by
        obtain ⟨x', hx'⟩ := hepi (y s)
        let x : S.X₂.grading.piece (j - q) :=
          DirectSum.decompose S.X₂.grading.piece x' (j - q)
        refine ⟨x, ?_⟩
        have hcomp := S.g.isHomogeneous.map_decompose (j - q) x'
        rw [hx', add_zero, DirectSum.decompose_of_mem_same S.X₃.grading.piece (y s).2] at hcomp
        exact hcomp
      choose x hx using hpre
      exact ⟨x, funext fun s ↦ Subtype.ext (hx s)⟩
  exact
    { exact := HomologicalComplex.exact_of_degreewise_exact _ fun q ↦ (hdeg q).exact
      mono_f := ⟨fun {Z} g h eq ↦ HomologicalComplex.hom_ext _ _ fun q ↦
        have : Mono (SK.f.f q) := (hdeg q).mono_f
        (cancel_mono (SK.f.f q)).mp congr(($eq).f q)⟩
      epi_g := ⟨fun {Z} g h eq ↦ HomologicalComplex.hom_ext _ _ fun q ↦
        have : Epi (SK.g.f q) := (hdeg q).epi_g
        (cancel_epi (SK.g.f q)).mp congr(($eq).f q)⟩ }

omit [Finite V] in
private theorem decompose_smul_grade_one (r : MvPolynomial V k)
    (hr : r ∈ mvPolynomialGrade V k 1) (a : MvPolynomial V k) (p : ℤ) :
    (DirectSum.decompose (mvPolynomialGrade V k) (r • a) (p + 1) : MvPolynomial V k) =
      r • (DirectSum.decompose (mvPolynomialGrade V k) a p : MvPolynomial V k) := by
  classical
  let dec := DirectSum.decomposeLinearEquiv (mvPolynomialGrade V k)
  have ha : a = ∑ q ∈ (dec a).support, (dec a q : MvPolynomial V k) :=
    (DirectSum.sum_support_decompose (mvPolynomialGrade V k) a).symm
  conv_lhs => rw [ha, Finset.smul_sum, ← DirectSum.decomposeLinearEquiv_apply, map_sum]
  rw [DirectSum.sum_apply, Submodule.coe_sum]
  have hterm : ∀ q, q ≠ p →
      ((dec (r • (dec a q : MvPolynomial V k))) (p + 1) : MvPolynomial V k) = 0 := fun q hne ↦ by
    have hm : r • (dec a q : MvPolynomial V k) ∈ mvPolynomialGrade V k (1 + q) :=
      SetLike.GradedSMul.smul_mem hr (dec a q).2
    rw [DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem_ne (mvPolynomialGrade V k) hm (by omega)]
  by_cases hp : p ∈ (dec a).support
  · rw [Finset.sum_eq_single p (fun q _ hne ↦ hterm q hne) (fun h ↦ absurd hp h)]
    have hm : r • (dec a p : MvPolynomial V k) ∈ mvPolynomialGrade V k (p + 1) := by
      rw [add_comm]
      exact SetLike.GradedSMul.smul_mem hr (dec a p).2
    rw [DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem_same (mvPolynomialGrade V k) hm]
    rfl
  · have hp0 : dec a p = 0 := DFinsupp.notMem_support_iff.mp hp
    have hzero : (dec a p : MvPolynomial V k) = 0 := congrArg Subtype.val hp0
    rw [← DirectSum.decomposeLinearEquiv_apply, hzero, smul_zero]
    exact Finset.sum_eq_zero fun q hq ↦ hterm q (fun h ↦ hp (h ▸ hq))

private theorem koszulStrand_regular_exactAt (j : ℤ) (q : ℕ) :
    (koszulStrand (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) j).ExactAt (q + 1) := by
  classical
  let _ := Fintype.ofFinite V
  let R := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)
  let S := MvPolynomial V k
  have hS_reg : RingTheory.Sequence.IsWeaklyRegular S
      (List.ofFn ((MvPolynomial.X (R := k) : V → S) ∘ (Fintype.equivFin V).symm)) := by
    rw [List.ofFn_eq_map, ← List.map_map]
    exact MvPolynomial.isWeaklyRegular_map_X _
      ((List.nodup_finRange _).map (Fintype.equivFin V).symm.injective)
  let φFin := Fintype.linearCombination S
    ((MvPolynomial.X (R := k) : V → S) ∘ (Fintype.equivFin V).symm)
  have hexFin : Function.Exact (koszulDifferential φFin (q + 1)) (koszulDifferential φFin q) :=
    (koszulComplex.exactAt_succ_iff φFin q).mp
      (koszulComplex.exactAt_of_isWeaklyRegular _ hS_reg q)
  let g : (V → S) →ₗ[S] (Fin (Fintype.card V) → S) :=
    (LinearEquiv.piCongrLeft S (fun _ ↦ S) (Fintype.equivFin V)).toLinearMap
  let h : (Fin (Fintype.card V) → S) →ₗ[S] (V → S) :=
    (LinearEquiv.piCongrLeft S (fun _ ↦ S) (Fintype.equivFin V)).symm.toLinearMap
  have hhg : h.comp g = LinearMap.id :=
    LinearMap.ext fun x ↦ (LinearEquiv.piCongrLeft S (fun _ ↦ S) (Fintype.equivFin V)).left_inv x
  have hψ : (koszulPhi V k).comp h = φFin := by
    ext i
    dsimp [koszulPhi, φFin, h]
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    simp only [Pi.single_apply, Function.comp_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single ((Fintype.equivFin V).symm i)
      (fun v _ hv ↦ by
        have hne : (Fintype.equivFin V) v ≠ i := fun h ↦
          hv ((Fintype.equivFin V).eq_symm_apply.mpr h)
        simp [LinearEquiv.piCongrLeft, hne])
      (fun hv ↦ absurd (Finset.mem_univ _) hv)]
    simp [LinearEquiv.piCongrLeft]
  have hexV : Function.Exact
      (koszulDifferential (koszulPhi V k) (q + 1)) (koszulDifferential (koszulPhi V k) q) :=
    exact_koszulDifferential_of_retract g h hhg hψ q hexFin
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  let b := Pi.basisFun S V
  let fz : Set.powersetCard V (q + 1) →₀ S :=
    (Finsupp.linearEquivFunOnFinite S S _).symm fun s ↦ (z s : S)
  let x : ⋀[S]^(q + 1) (V → S) := ((b.exteriorPower (q + 1)).repr.symm).toLinearMap fz
  have hx0 : koszulDifferential (koszulPhi V k) q x = 0 := by
    apply (b.exteriorPower q).repr.injective
    ext t
    have hcoeff : ((b.exteriorPower q).repr (koszulDifferential (koszulPhi V k) q x)) t =
        ((koszulStrandD R j q z) t : S) := by
      have hxsum : x = ∑ s : Set.powersetCard V (q + 1),
          (z s : S) • b.exteriorPower (q + 1) s := by
        simp only [x, LinearEquiv.coe_toLinearMap, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_apply]
        rw [Finsupp.sum_of_support_subset fz (Finset.subset_univ _)
          (fun s a ↦ a • b.exteriorPower (q + 1) s) (fun _ _ ↦ zero_smul _ _)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [fz]
      rw [hxsum, map_sum, ← LinearEquiv.coe_toLinearMap, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearEquiv.coe_toLinearMap, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]
      rfl
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hz
    simp only [koszulStrand_d] at hz
    have hz' : koszulStrandD R j q z = 0 := hz
    rw [hcoeff, hz']
    simp
  obtain ⟨w, hw⟩ := (hexV x).mp hx0
  let y : KoszulStrandSpace R j (q + 2) := fun s ↦
    ⟨(DirectSum.decompose (mvPolynomialGrade V k) ((b.exteriorPower (q + 2)).repr w s)
      (j - ((q + 2 : ℕ) : ℤ)) : S),
      (mem_regular_piece_iff _ _).mpr (DirectSum.decompose (mvPolynomialGrade V k) _ _).2⟩
  refine ⟨y, funext fun t ↦ Subtype.ext ?_⟩
  have hwt := congrArg (fun a ↦ ((b.exteriorPower (q + 1)).repr a) t) hw
  have hw_exp : w = ∑ s : Set.powersetCard V (q + 2),
      ((b.exteriorPower (q + 2)).repr w s) • b.exteriorPower (q + 2) s :=
    ((b.exteriorPower (q + 2)).sum_repr w).symm
  have hLHS : ((b.exteriorPower (q + 1)).repr
      (koszulDifferential (koszulPhi V k) (q + 1) w)) t =
      ∑ s : Set.powersetCard V (q + 2),
        koszulMatrix (k := k) (q + 1) s t • ((b.exteriorPower (q + 2)).repr w s) := by
    conv_lhs => rw [hw_exp, map_sum]
    rw [← LinearEquiv.coe_toLinearMap, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hRHS : ((b.exteriorPower (q + 1)).repr x) t = (z t : S) := by
    simp only [x, fz, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Finsupp.linearEquivFunOnFinite_symm_apply]
  rw [hLHS, hRHS] at hwt
  have hzt_mem : (z t : S) ∈ mvPolynomialGrade V k (j - ((q + 1 : ℕ) : ℤ)) :=
    (mem_regular_piece_iff _ _).mp (z t).2
  have hdec := congrArg (fun a : S ↦
    ((DirectSum.decomposeLinearEquiv (mvPolynomialGrade V k) a) (j - ((q + 1 : ℕ) : ℤ)) : S)) hwt
  change ((DirectSum.decomposeLinearEquiv (mvPolynomialGrade V k)
      (∑ s : Set.powersetCard V (q + 2),
        koszulMatrix (k := k) (q + 1) s t • ((b.exteriorPower (q + 2)).repr w s)))
      (j - ((q + 1 : ℕ) : ℤ)) : S) =
    (DirectSum.decompose (mvPolynomialGrade V k) (z t : S) (j - ((q + 1 : ℕ) : ℤ)) : S) at hdec
  rw [DirectSum.decompose_of_mem_same (mvPolynomialGrade V k) hzt_mem] at hdec
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
  simp only [koszulStrand_d]
  change (∑ s : Set.powersetCard V (q + 2),
      koszulMatrix (k := k) (q + 1) s t • (y s : S)) = (z t : S)
  rw [← hdec, map_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [DirectSum.decomposeLinearEquiv_apply]
  have hdec_s := decompose_smul_grade_one (koszulMatrix (k := k) (q + 1) s t)
    (koszulMatrix_mem_grade_one (q + 1) s t) ((b.exteriorPower (q + 2)).repr w s)
    (j - ((q + 2 : ℕ) : ℤ))
  have hsub : (j - ((q + 2 : ℕ) : ℤ)) + 1 = j - ((q + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [← hsub]
  exact hdec_s.symm

private theorem koszulStrand_regular_homology_zero (j : ℤ) :
    Module.finrank k
      ((koszulStrand (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) j).homology 0) =
      if j = 0 then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite V
  let R := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)
  rw [(chainHomologyZeroEquiv (koszulStrand R j)).finrank_eq]
  let emptySub : Set.powersetCard V 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ s : Set.powersetCard V 0, s = emptySub := fun s ↦
    Subtype.ext (Finset.card_eq_zero.mp s.2)
  let eqP : R.grading.piece (j - (0 : ℕ)) ≃ₗ[k] R.grading.piece j :=
    LinearEquiv.ofEq _ _ (by rw [Int.ofNat_zero, sub_zero])
  let e0 : (koszulStrand R j).X 0 ≃ₗ[k] R.grading.piece j :=
    { toFun := fun z ↦ eqP (z emptySub)
      invFun := fun y _ ↦ eqP.symm y
      left_inv := fun z ↦ funext fun s ↦ by rw [huniq s]; exact eqP.symm_apply_apply (z emptySub)
      right_inv := fun y ↦ eqP.apply_symm_apply y
      map_add' := fun _ _ ↦ map_add eqP _ _
      map_smul' := fun _ _ ↦ map_smul eqP _ _ }
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    have hrange0 : LinearMap.range ((koszulStrand R 0).d 1 0).hom = ⊥ := by
      rw [LinearMap.range_eq_bot]
      apply LinearMap.ext; intro z; funext t; apply Subtype.ext
      have hzs : ∀ s, (z s : MvPolynomial V k) = 0 := fun s ↦ by
        have hmem := (mem_regular_piece_iff _ _).mp (z s).2
        rw [mvPolynomialGrade_of_neg V k (by omega), Submodule.mem_bot] at hmem
        exact hmem
      rw [koszulStrand_d R 0 0]
      change ∑ s, koszulMatrix (k := k) 0 s t • (z s : MvPolynomial V k) = 0
      simp [hzs]
    rw [hrange0, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, e0.finrank_eq]
    let eqG : R.grading.piece 0 ≃ₗ[k] mvPolynomialGrade V k 0 :=
      LinearEquiv.ofEq _ _ (congrFun (InternalGrading.ofDecomposition_piece _) 0)
    have eR0 : mvPolynomialGrade V k 0 ≃ₗ[k] k :=
      { toFun := fun x ↦ mvPolynomialGradeZeroRingEquiv V k x
        invFun := fun c ↦ (mvPolynomialGradeZeroRingEquiv V k).symm c
        left_inv := (mvPolynomialGradeZeroRingEquiv V k).left_inv
        right_inv := (mvPolynomialGradeZeroRingEquiv V k).right_inv
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun c x ↦ by
          change MvPolynomial.constantCoeff (c • x.1) = c * MvPolynomial.constantCoeff x.1
          simp [Algebra.smul_def] }
    rw [(eqG.trans eR0).finrank_eq, Module.finrank_self]
  · simp only [hj, ↓reduceIte]
    have hsurj : LinearMap.range ((koszulStrand R j).d 1 0).hom = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      have hy_mem : (y emptySub : MvPolynomial V k) ∈ mvPolynomialGrade V k j := by
        simpa using (mem_regular_piece_iff _ _).mp (y emptySub).2
      have hcc : MvPolynomial.constantCoeff (y emptySub : MvPolynomial V k) = 0 := by
        by_cases hneg : j < 0
        · rw [mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hy_mem; simp [hy_mem]
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
          have hm0 : m ≠ 0 := fun h ↦ hj (by subst h; rfl)
          rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hy_mem
          rw [MvPolynomial.constantCoeff_eq]
          exact hy_mem.coeff_eq_zero (by simp [hm0.symm])
      have hideal : (y emptySub : MvPolynomial V k) ∈
          Ideal.span (Set.range (MvPolynomial.X : V → MvPolynomial V k)) := by
        change (y emptySub : MvPolynomial V k) ∈ MvPolynomial.idealOfVars V k
        rw [← MvPolynomial.ker_constantCoeff]; exact hcc
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hideal
      let z : KoszulStrandSpace R j 1 := fun s ↦
        let v := (Finset.card_eq_one.mp s.2).choose
        ⟨(DirectSum.decompose (mvPolynomialGrade V k) (c v) (j - 1) : MvPolynomial V k),
          (mem_regular_piece_iff _ _).mpr (DirectSum.decompose (mvPolynomialGrade V k) _ _).2⟩
      refine ⟨z, funext fun t ↦ Subtype.ext ?_⟩
      rw [huniq t, koszulStrand_d]
      change ∑ s : Set.powersetCard V 1,
          koszulMatrix (k := k) 0 s emptySub * (z s : MvPolynomial V k) =
        (y emptySub : MvPolynomial V k)
      let ev : V ≃ Set.powersetCard V 1 :=
        { toFun := fun v ↦ ⟨{v}, Finset.card_singleton v⟩
          invFun := fun s ↦ (Finset.card_eq_one.mp s.2).choose
          left_inv := fun v ↦ Finset.singleton_injective
            (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
          right_inv := fun s ↦ Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec.symm }
      rw [← Fintype.sum_equiv ev (fun v ↦
          koszulMatrix (k := k) 0 (ev v) emptySub * (z (ev v) : MvPolynomial V k)) _
        (fun _ ↦ rfl)]
      have hterm : ∀ v : V, koszulMatrix (k := k) 0 (ev v) emptySub = MvPolynomial.X v := fun v ↦ by
        rw [koszulMatrix_eq]
        simp [ev, emptySub, Finset.filter_singleton]
      have hz_ev : ∀ v : V, (z (ev v) : MvPolynomial V k) =
          DirectSum.decompose (mvPolynomialGrade V k) (c v) (j - 1) := fun v ↦ by
        simp [z, ev]
      simp_rw [hterm, hz_ev]
      have hc' : (y emptySub : MvPolynomial V k) = ∑ v : V, MvPolynomial.X v * c v := by
        rw [← hc, Finsupp.sum_of_support_subset c (Finset.subset_univ _)
          (fun v a ↦ a • MvPolynomial.X v) (fun _ _ ↦ zero_smul _ _)]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [smul_eq_mul, mul_comm]
      have hdec := congrArg (fun a : MvPolynomial V k ↦
        (DirectSum.decompose (mvPolynomialGrade V k) a j : MvPolynomial V k)) hc'
      have hdec_y : (DirectSum.decompose (mvPolynomialGrade V k)
          (y emptySub : MvPolynomial V k) j : MvPolynomial V k) = y emptySub := by
        rw [DirectSum.decompose_of_mem_same (mvPolynomialGrade V k) hy_mem]
      rw [hdec_y, ← DirectSum.decomposeLinearEquiv_apply, map_sum, DirectSum.sum_apply,
        Submodule.coe_sum] at hdec
      rw [hdec]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [DirectSum.decomposeLinearEquiv_apply, ← smul_eq_mul]
      have hsub : j - 1 + 1 = j := sub_add_cancel j 1
      conv_rhs => rw [← hsub]
      exact (decompose_smul_grade_one (MvPolynomial.X v)
        (X_mem_mvPolynomialGrade_one V k v) (c v) (j - 1)).symm
    have : Subsingleton ((koszulStrand R j).X 0 ⧸
        LinearMap.range ((koszulStrand R j).d 1 0).hom) :=
      Submodule.Quotient.subsingleton_iff.mpr hsurj
    exact Module.finrank_zero_of_subsingleton

private theorem koszulStrand_free_exactAt {I : Type u} [Finite I] (d : I → ℤ) (j : ℤ) (q : ℕ) :
    (koszulStrand (GradedModuleCat.free (mvPolynomialGrade V k) d) j).ExactAt (q + 1) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite I
  let F := GradedModuleCat.free (mvPolynomialGrade V k) d
  let R := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  have hcomp : ∀ i : I, ∃ yi : KoszulStrandSpace R (j - d i) (q + 2),
      koszulStrandD R (j - d i) (q + 1) yi =
        fun t ↦ ⟨(z t : F) i, by
          have hzt := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d _ _).mp
            (z t).2 i
          refine (mem_regular_piece_iff _ _).mpr ?_
          rwa [show j - d i - ↑(q + 1) = j - ↑(q + 1) - d i by omega]⟩ := fun i ↦ by
    have hex := koszulStrand_regular_exactAt (V := V) (k := k) (j - d i) q
    rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hex
    simp only [koszulStrand_d] at hex
    refine hex (fun t ↦ ⟨(z t : F) i, by
      have hzt := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d _ _).mp
        (z t).2 i
      refine (mem_regular_piece_iff _ _).mpr ?_
      rwa [show j - d i - ↑(q + 1) = j - ↑(q + 1) - d i by omega]⟩) (funext fun t ↦ Subtype.ext ?_)
    have hzt := congrArg (fun w : KoszulStrandSpace F j q ↦ ((w t : F) i)) hz
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hzt
    simp only [koszulStrand_d] at hzt
    change ((koszulStrandD F j q z) t : F) i = 0 at hzt
    change ((koszulStrandD R (j - d i) q (fun t ↦ ⟨(z t : F) i, _⟩)) t : MvPolynomial V k) = 0
    simp only [koszulStrandD, LinearMap.coe_mk, AddHom.coe_mk] at hzt ⊢
    rw [DirectSum.sum_apply (β := fun _ : I ↦ MvPolynomial V k)] at hzt
    exact hzt
  choose yi hyi using hcomp
  let y : KoszulStrandSpace F j (q + 2) := fun s ↦
    ⟨∑ i : I, DirectSum.of (fun _ : I ↦ MvPolynomial V k) i (yi i s : MvPolynomial V k), by
      rw [GradedModuleCat.mem_free_piece_iff]
      intro i
      rw [DirectSum.sum_apply, Finset.sum_eq_single i (fun i' _ hne ↦ by
          rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i' i _ hne.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]
      have hmem := (mem_regular_piece_iff _ _).mp (yi i s).2
      rwa [show j - ↑(q + 2) - d i = j - d i - ↑(q + 2) by omega]⟩
  refine ⟨y, funext fun t ↦ Subtype.ext (DFunLike.ext' (funext fun i ↦ ?_))⟩
  have hi := congrArg (fun w : KoszulStrandSpace R (j - d i) (q + 1) ↦ (w t : MvPolynomial V k))
    (hyi i)
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
  simp only [koszulStrand_d]
  change ((koszulStrandD F j (q + 1) y) t : F) i = (z t : F) i
  simp only [koszulStrandD, LinearMap.coe_mk, AddHom.coe_mk] at hi ⊢
  rw [← hi, DirectSum.sum_apply (β := fun _ : I ↦ MvPolynomial V k)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [DirectSum.smul_apply, DirectSum.sum_apply (β := fun _ : I ↦ MvPolynomial V k),
    Finset.sum_eq_single i (fun i' _ hne ↦ by
      rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i' i _ hne.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]

private noncomputable def freeKoszulStrandSpaceEquiv {I : Type u} [Fintype I] [DecidableEq I]
    (d : I → ℤ) (j : ℤ) (q : ℕ) :
    KoszulStrandSpace (GradedModuleCat.free (mvPolynomialGrade V k) d) j q ≃ₗ[k]
      (i : I) → KoszulStrandSpace (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k))
        (j - d i) q where
  toFun z i s :=
    ⟨(z s : GradedModuleCat.free (mvPolynomialGrade V k) d) i, by
      have hzs := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d _ _).mp
        (z s).2 i
      refine (mem_regular_piece_iff _ _).mpr ?_
      rwa [show j - d i - (q : ℤ) = j - (q : ℤ) - d i by omega]⟩
  invFun w s :=
    ⟨∑ i : I, DirectSum.of (fun _ : I ↦ MvPolynomial V k) i (w i s : MvPolynomial V k), by
      rw [GradedModuleCat.mem_free_piece_iff]
      intro i
      rw [DirectSum.sum_apply, Finset.sum_eq_single i (fun i' _ hne ↦ by
          rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i' i _ hne.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]
      have hmem := (mem_regular_piece_iff _ _).mp (w i s).2
      rwa [show j - (q : ℤ) - d i = j - d i - (q : ℤ) by omega]⟩
  left_inv z := funext fun s ↦ Subtype.ext <| DFinsupp.ext fun i ↦ by
    dsimp only
    rw [DirectSum.sum_apply, Finset.sum_eq_single i (fun i' _ hne ↦ by
        rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i' i _ hne.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]
  right_inv w := funext fun i ↦ funext fun s ↦ Subtype.ext <| by
    dsimp only
    rw [DirectSum.sum_apply, Finset.sum_eq_single i (fun i' _ hne ↦ by
        rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i' i _ hne.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem koszulStrand_free_homology_zero {I : Type u} [Finite I] (d : I → ℤ) (j : ℤ) :
    Module.finrank k
      ((koszulStrand (GradedModuleCat.free (mvPolynomialGrade V k) d) j).homology 0) =
      let _ := Fintype.ofFinite I
      (Finset.univ.filter fun i : I ↦ d i = j).card := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite I
  let F := GradedModuleCat.free (mvPolynomialGrade V k) d
  let R := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)
  let eX := fun q : ℕ ↦ freeKoszulStrandSpaceEquiv (V := V) (k := k) d j q
  have hrange : (LinearMap.range (koszulStrandD F j 0)).map (eX 0).toLinearMap =
      Submodule.pi Set.univ fun i : I ↦ LinearMap.range (koszulStrandD R (j - d i) 0) := by
    ext w
    rw [Submodule.mem_map, Submodule.mem_pi]
    simp only [LinearMap.mem_range, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩ i
      refine ⟨eX 1 z i, funext fun t ↦ Subtype.ext ?_⟩
      change ∑ s, koszulMatrix (k := k) 0 s t • (z s : F) i =
        (∑ s, koszulMatrix (k := k) 0 s t • (z s : F)) i
      rw [DirectSum.sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ (DirectSum.smul_apply _ _ _).symm
    · intro hi
      choose zi hzi using hi
      refine ⟨koszulStrandD F j 0 ((eX 1).symm zi), ⟨(eX 1).symm zi, rfl⟩, ?_⟩
      refine funext fun i ↦ funext fun t ↦ Subtype.ext ?_
      have := congrArg (fun u : KoszulStrandSpace R (j - d i) 0 ↦ (u t : MvPolynomial V k)) (hzi i)
      dsimp only [koszulStrandD, LinearMap.coe_mk, AddHom.coe_mk] at this
      change (∑ s, koszulMatrix (k := k) 0 s t •
        (∑ i', DirectSum.of (fun _ : I ↦ MvPolynomial V k) i' (zi i' s : MvPolynomial V k))) i =
        (w i t : MvPolynomial V k)
      rw [← this, DirectSum.sum_apply (β := fun _ : I ↦ MvPolynomial V k)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [DirectSum.smul_apply, DirectSum.sum_apply (β := fun _ : I ↦ MvPolynomial V k),
        Finset.sum_eq_single i (fun i' _ hne ↦ by
          rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i' i _ hne.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]
  let eQuot : (KoszulStrandSpace F j 0 ⧸ LinearMap.range (koszulStrandD F j 0)) ≃ₗ[k]
      ∀ i : I, KoszulStrandSpace R (j - d i) 0 ⧸ LinearMap.range (koszulStrandD R (j - d i) 0) :=
    (Submodule.Quotient.equiv (R := k) (R₂ := k) (LinearMap.range (koszulStrandD F j 0))
      (Submodule.pi Set.univ fun i : I ↦ LinearMap.range (koszulStrandD R (j - d i) 0))
      (eX 0) hrange).trans (piQuotientLinearEquiv _ _)
  rw [(chainHomologyZeroEquiv (koszulStrand F j)).finrank_eq]
  change Module.finrank k (KoszulStrandSpace F j 0 ⧸ LinearMap.range (koszulStrandD F j 0)) = _
  rw [eQuot.finrank_eq, Module.finrank_pi_fintype (R := k)]
  have hterm : ∀ i : I, Module.finrank k
      (KoszulStrandSpace R (j - d i) 0 ⧸ LinearMap.range (koszulStrandD R (j - d i) 0)) =
      if d i = j then 1 else 0 := fun i ↦ by
    have hreg := koszulStrand_regular_homology_zero (V := V) (k := k) (j - d i)
    rw [(chainHomologyZeroEquiv (koszulStrand R (j - d i))).finrank_eq,
      koszulStrand_d R (j - d i) 0] at hreg
    change Module.finrank k
      (KoszulStrandSpace R (j - d i) 0 ⧸ LinearMap.range (koszulStrandD R (j - d i) 0)) = _ at hreg
    rw [hreg]
    congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]

private noncomputable def shiftMinimalResolution
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading)
    {I₀ : Type u} (d₀ : I₀ → ℤ) (e₀ : r.termObj 0 ≅ GradedModuleCat.free (mvPolynomialGrade V k) d₀)
    (π : GradedModuleCat.free (mvPolynomialGrade V k) d₀ ⟶ M)
    (hπ : π = e₀.inv ≫ r.augmentation) :
    GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k)
      (GradedModuleCat.kernelObj π).grading where
  X n := r.X (n + 1)
  grading n := r.grading (n + 1)
  projective n := r.projective (n + 1)
  d n := r.d (n + 1)
  π :=
    { toFun := fun x ↦ ⟨(r.differential 0 ≫ e₀.hom).hom x, by
        change π.hom (e₀.hom.hom ((r.differential 0).hom x)) = 0
        rw [hπ]
        change ((r.differential 0 ≫ e₀.hom) ≫ (e₀.inv ≫ r.augmentation)).hom x = 0
        rw [Category.assoc, ← Category.assoc e₀.hom e₀.inv r.augmentation, e₀.hom_inv_id,
          Category.id_comp, r.differential_zero_comp_augmentation]; rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (r.differential 0 ≫ e₀.hom).hom x y)
      map_smul' := fun a x ↦ Subtype.ext (map_smul (r.differential 0 ≫ e₀.hom).hom a x) }
  isHomogeneous_d n := r.isHomogeneous_d (n + 1)
  isHomogeneous_π := LinearMap.isHomogeneous_def.mpr fun p x hx ↦
    (InternalGrading.mem_ker_piece _ _).mpr
      (by simpa using GradedModuleCat.map_mem (r.differential 0 ≫ e₀.hom) hx)
  surjective_π := by
    rintro ⟨y, hy⟩
    have hy0 : r.augmentation.hom (e₀.inv.hom y) = 0 := by
      change (e₀.inv ≫ r.augmentation).hom y = 0; rw [← hπ]; exact hy
    obtain ⟨x, hx⟩ := (r.exact_d_π (e₀.inv.hom y)).mp hy0
    refine ⟨x, Subtype.ext ?_⟩
    change e₀.hom.hom ((r.differential 0).hom x) = y
    rw [show (r.differential 0).hom x = e₀.inv.hom y from hx,
      ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, e₀.inv_hom_id]; rfl
  exact_d_π := fun x ↦ by
    constructor
    · intro hx
      have hx' : (r.differential 0).hom x = 0 := by
        have h0 := congrArg (fun z : GradedModuleCat.kernelObj π ↦ e₀.inv.hom z.1) hx
        rw [ZeroMemClass.coe_zero, map_zero] at h0
        change (e₀.hom ≫ e₀.inv).hom ((r.differential 0).hom x) = 0 at h0
        rw [e₀.hom_inv_id, GradedModuleCat.hom_id, LinearMap.id_apply] at h0
        exact h0
      exact (r.exact_d_d 0 x).mp hx'
    · rintro ⟨w, rfl⟩
      apply Subtype.ext
      change (r.differential 1 ≫ r.differential 0 ≫ e₀.hom).hom w = 0
      rw [← Category.assoc, r.differential_comp_differential, Limits.zero_comp]; rfl
  exact_d_d n := r.exact_d_d (n + 1)

omit [LinearOrder V] in
private theorem exists_minimal_step
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (j : ℤ) :
    ∃ (I₀ : Type u) (_ : Fintype I₀) (d₀ : I₀ → ℤ)
      (π : GradedModuleCat.free (mvPolynomialGrade V k) d₀ ⟶ M),
      Function.Surjective π.hom ∧
      (∀ x, π.hom x = 0 →
        x ∈ (⨆ (p : ℤ) (_ : 0 < p), mvPolynomialGrade V k p) •
          (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d₀))) ∧
      polyBetti M 0 j = (Finset.univ.filter fun u : I₀ ↦ d₀ u = j).card ∧
      (∀ i, polyBetti (GradedModuleCat.kernelObj π) i j = polyBetti M (i + 1) j) := by
  obtain ⟨I, hI, d, r, hr, hiso⟩ := exists_minimal_free_resolution M
  let e₀ := (hiso 0).some
  let π : GradedModuleCat.free (mvPolynomialGrade V k) (d 0) ⟶ M := e₀.inv ≫ r.augmentation
  have hsurj : Function.Surjective π.hom :=
    r.surjective_π.comp ((GradedModuleCat.epi_iff_surjective e₀.inv).mp inferInstance)
  have hmin : ∀ x, π.hom x = 0 →
      x ∈ (⨆ (p : ℤ) (_ : 0 < p), mvPolynomialGrade V k p) •
        (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) (d 0))) := fun x hx ↦ by
    obtain ⟨w, hw⟩ := (r.exact_d_π (e₀.inv.hom x)).mp hx
    have hw_min : (r.differential 0).hom w ∈
        (⨆ (p : ℤ) (_ : 0 < p), mvPolynomialGrade V k p) • (⊤ : Submodule k (r.termObj 0)) :=
      GradedProjectiveResolution.isMinimal_iff.mp hr 0 w
    have hx_eq : x = e₀.hom.hom ((r.differential 0).hom w) := by
      rw [hw, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, e₀.inv_hom_id]; rfl
    rw [hx_eq]
    refine Submodule.smul_induction_on hw_min (fun a ha b _ ↦ ?_) (fun u v hu hv ↦ by
      rw [map_add]; exact Submodule.add_mem _ hu hv)
    rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top
  refine ⟨I 0, hI 0, d 0, π, hsurj, hmin, polyBetti_eq_card_of_minimal_free hr e₀ j, fun i ↦ ?_⟩
  let rZ := shiftMinimalResolution r (d 0) e₀ π rfl
  have hrZ : rZ.IsMinimal := GradedProjectiveResolution.isMinimal_iff.mpr fun n w ↦
    GradedProjectiveResolution.isMinimal_iff.mp hr (n + 1) w
  let ei := (hiso (i + 1)).some
  have eiZ : rZ.termObj i ≅ GradedModuleCat.free (mvPolynomialGrade V k) (d (i + 1)) := ei
  exact (polyBetti_eq_card_of_minimal_free hrZ eiZ j).trans
    (polyBetti_eq_card_of_minimal_free hr ei j).symm

omit [Finite V] [LinearOrder V] in
private theorem decompose_smul_X_piece
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) (v : V) (y : N) (p : ℤ) :
    (DirectSum.decompose N.grading.piece ((MvPolynomial.X v : MvPolynomial V k) • y) (p + 1) : N) =
      (MvPolynomial.X v : MvPolynomial V k) •
        (DirectSum.decompose N.grading.piece y p : N) := by
  classical
  let dec := DirectSum.decomposeLinearEquiv N.grading.piece
  have hy : y = ∑ q ∈ (dec y).support, (dec y q : N) :=
    (DirectSum.sum_support_decompose N.grading.piece y).symm
  conv_lhs => rw [hy, Finset.smul_sum, ← DirectSum.decomposeLinearEquiv_apply, map_sum]
  rw [DirectSum.sum_apply, Submodule.coe_sum]
  have hterm : ∀ q, q ≠ p →
      ((dec ((MvPolynomial.X v : MvPolynomial V k) • (dec y q : N))) (p + 1) : N) = 0 :=
    fun q hne ↦ by
      have hm : (MvPolynomial.X v : MvPolynomial V k) • (dec y q : N) ∈
          N.grading.piece (1 + q) :=
        SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialGrade_one V k v) (dec y q).2
      rw [DirectSum.decomposeLinearEquiv_apply,
        DirectSum.decompose_of_mem_ne N.grading.piece hm (by omega)]
  by_cases hp : p ∈ (dec y).support
  · rw [Finset.sum_eq_single p (fun q _ hne ↦ hterm q hne) (fun h ↦ absurd hp h)]
    have hm : (MvPolynomial.X v : MvPolynomial V k) • (dec y p : N) ∈
        N.grading.piece (p + 1) := by
      rw [add_comm]
      exact SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialGrade_one V k v) (dec y p).2
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem_same N.grading.piece hm]
    rfl
  · have hp0 : dec y p = 0 := DFinsupp.notMem_support_iff.mp hp
    have hzero : (dec y p : N) = 0 := congrArg Subtype.val hp0
    rw [← DirectSum.decomposeLinearEquiv_apply, hzero, smul_zero]
    exact Finset.sum_eq_zero fun q hq ↦ hterm q (fun h ↦ hp (h ▸ hq))

private theorem homologyMap_koszulStrand_kernelι_zero
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} {I₀ : Type u} (d₀ : I₀ → ℤ)
    (π : GradedModuleCat.free (mvPolynomialGrade V k) d₀ ⟶ M)
    (hmin : ∀ x, π.hom x = 0 →
      x ∈ (⨆ (p : ℤ) (_ : 0 < p), mvPolynomialGrade V k p) •
        (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d₀)))
    (j : ℤ) :
    HomologicalComplex.homologyMap (koszulStrandMap (GradedModuleCat.kernelι π) j) 0 = 0 := by
  classical
  let _ := Fintype.ofFinite V
  let F := GradedModuleCat.free (mvPolynomialGrade V k) d₀
  let e0 : Set.powersetCard V 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ t : Set.powersetCard V 0, t = e0 := fun t ↦
    Subtype.ext (Finset.card_eq_zero.mp t.2)
  have hzero : ∀ z : KoszulStrandSpace (GradedModuleCat.kernelObj π) j 0,
      ∃ w : KoszulStrandSpace F j 1,
        koszulStrandD F j 0 w = ((koszulStrandMap (GradedModuleCat.kernelι π) j).f 0).hom z := by
    intro z
    have hmem := hmin _ (z e0).1.2
    have hspan : (⨆ (p : ℤ) (_ : 0 < p), mvPolynomialGrade V k p) ≤
        (Ideal.span (Set.range (MvPolynomial.X : V → MvPolynomial V k))).restrictScalars k := by
      refine iSup₂_le fun p hp a ha ↦ ?_
      rw [Submodule.restrictScalars_mem]
      change a ∈ MvPolynomial.idealOfVars V k
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
      rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
      rw [MvPolynomial.constantCoeff_eq]
      exact ha.coeff_eq_zero (by simp; omega)
    have hideal : (z e0 : F) ∈
        (Ideal.span (Set.range (MvPolynomial.X : V → MvPolynomial V k))) •
          (⊤ : Submodule (MvPolynomial V k) F) :=
      Submodule.smul_induction_on hmem (fun a ha _ _ ↦
        Submodule.smul_mem_smul (hspan ha) Submodule.mem_top)
        (fun _ _ ↦ Submodule.add_mem _)
    have hdecomp : ∃ yv : V → F,
        (z e0 : F) = ∑ v : V, (MvPolynomial.X v : MvPolynomial V k) • yv v := by
      refine Submodule.smul_induction_on hideal (fun a ha x _ ↦ ?_) (fun u w hu hw ↦ ?_)
      · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
        refine ⟨fun v ↦ c v • x, ?_⟩
        rw [← hc, Finsupp.sum_of_support_subset c (Finset.subset_univ _)
          (fun v a ↦ a • MvPolynomial.X v) (fun _ _ ↦ zero_smul _ _), Finset.sum_smul]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [smul_eq_mul, mul_comm, mul_smul]
      · obtain ⟨y₁, hy₁⟩ := hu
        obtain ⟨y₂, hy₂⟩ := hw
        refine ⟨fun v ↦ y₁ v + y₂ v, ?_⟩
        simp_rw [smul_add, Finset.sum_add_distrib, ← hy₁, ← hy₂]
    obtain ⟨yv, hyv⟩ := hdecomp
    let w : KoszulStrandSpace F j 1 := fun s ↦
      let v := (Finset.card_eq_one.mp s.2).choose
      DirectSum.decompose F.grading.piece (yv v) (j - 1)
    refine ⟨w, funext fun t ↦ Subtype.ext ?_⟩
    rw [huniq t]
    change ∑ s : Set.powersetCard V 1,
        koszulMatrix (k := k) 0 s e0 • (w s : F) = (z e0 : F)
    let ev : V ≃ Set.powersetCard V 1 :=
      { toFun := fun v ↦ ⟨{v}, Finset.card_singleton v⟩
        invFun := fun s ↦ (Finset.card_eq_one.mp s.2).choose
        left_inv := fun v ↦ Finset.singleton_injective
          (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
        right_inv := fun s ↦ Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec.symm }
    rw [← Fintype.sum_equiv ev (fun v ↦
        koszulMatrix (k := k) 0 (ev v) e0 • (w (ev v) : F)) _ (fun _ ↦ rfl)]
    have hterm : ∀ v : V, koszulMatrix (k := k) 0 (ev v) e0 = MvPolynomial.X v := fun v ↦ by
      rw [koszulMatrix_eq]
      simp [ev, e0, Finset.filter_singleton]
    have hw_ev : ∀ v : V, (w (ev v) : F) = DirectSum.decompose F.grading.piece (yv v) (j - 1) :=
      fun v ↦ congrArg (fun u ↦ (DirectSum.decompose F.grading.piece (yv u) (j - 1) : F))
        (ev.left_inv v)
    simp_rw [hterm, hw_ev]
    have hdec := congrArg (fun a : F ↦
      (DirectSum.decompose F.grading.piece a j : F)) hyv
    have hze0 : (z e0 : F) ∈ F.grading.piece j := by
      have hp : (z e0 : F) ∈ F.grading.piece (j - (0 : ℕ)) :=
        (InternalGrading.mem_ker_piece _ _).mp (z e0).2
      simpa only [Int.ofNat_zero, sub_zero] using hp
    have hdec_z : (DirectSum.decompose F.grading.piece (z e0 : F) j : F) = z e0 := by
      rw [DirectSum.decompose_of_mem_same F.grading.piece hze0]
    rw [hdec_z, ← DirectSum.decomposeLinearEquiv_apply, map_sum, DirectSum.sum_apply,
      Submodule.coe_sum] at hdec
    rw [hdec]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [DirectSum.decomposeLinearEquiv_apply]
    have hsub : j - 1 + 1 = j := sub_add_cancel j 1
    conv_rhs => rw [← hsub]
    exact (decompose_smul_X_piece F v (yv v) (j - 1)).symm
  rw [← cancel_epi ((koszulStrand (GradedModuleCat.kernelObj π) j).homologyπ 0),
    Limits.comp_zero, HomologicalComplex.homologyπ_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro c
  let z : KoszulStrandSpace (GradedModuleCat.kernelObj π) j 0 :=
    ((koszulStrand (GradedModuleCat.kernelObj π) j).iCycles 0).hom c
  obtain ⟨w, hw⟩ := hzero z
  let w' : (koszulStrand F j).X 1 := w
  have hcyc : ((koszulStrand (GradedModuleCat.kernelObj π) j).cyclesMap
      (koszulStrandMap (GradedModuleCat.kernelι π) j) 0).hom c =
      ((koszulStrand F j).toCycles 1 0).hom w' := by
    apply (ModuleCat.mono_iff_injective ((koszulStrand F j).iCycles 0)).mp inferInstance
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.cyclesMap_i,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    change ((koszulStrandMap (GradedModuleCat.kernelι π) j).f 0).hom z =
      ((koszulStrand F j).toCycles 1 0 ≫ (koszulStrand F j).iCycles 0).hom w'
    rw [HomologicalComplex.toCycles_i, koszulStrand_d]
    exact hw.symm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [hcyc, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.toCycles_comp_homologyπ]
  rfl

/-- **Koszul strand Betti theorem**: for any finite `V`, field `k`, and finitely generated
internally `ℤ`-graded `MvPolynomial V k`-module `M`, `polyBetti M i j` equals the `k`-dimension of
the `i`-th homology of `(K_•(M))_j`. -/
theorem polyBetti_eq_finrank_koszulStrand_homology
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (i : ℕ) (j : ℤ) :
    polyBetti M i j = Module.finrank k ((koszulStrand M j).homology i) := by
  let _ := Fintype.ofFinite V
  induction i generalizing M with
  | zero =>
      obtain ⟨I₀, hI₀, d₀, π, hsurj, hmin, hb0, _⟩ := exists_minimal_step M j
      let F := GradedModuleCat.free (mvPolynomialGrade V k) d₀
      let S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
        ShortComplex.mk (GradedModuleCat.kernelι π) π (GradedModuleCat.kernelι_comp π)
      have hS : S.ShortExact :=
        { exact := GradedModuleCat.exact_iff.mpr fun x ↦
            ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ ↦ h ▸ hy⟩
          mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
          epi_g := (GradedModuleCat.epi_iff_surjective _).mpr hsurj }
      let SK := ShortComplex.mk (koszulStrandMap S.f j) (koszulStrandMap S.g j)
        (HomologicalComplex.hom_ext _ _ fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
          funext fun s ↦ Subtype.ext (by
            change S.g.hom (S.f.hom (z s)) = 0
            rw [← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, S.zero]; rfl)))
      have hSK : SK.ShortExact := koszulStrandMap_shortExact hS j
      have hf0 : HomologicalComplex.homologyMap SK.f 0 = 0 :=
        homologyMap_koszulStrand_kernelι_zero d₀ π hmin j
      have hex0 := hSK.homology_exact₂ 0
      have hmono : Mono (HomologicalComplex.homologyMap SK.g 0) := by
        rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex0 x (LinearMap.mem_ker.mp hx)
        have hy' : (HomologicalComplex.homologyMap SK.f 0).hom y = x := hy
        rw [hf0, ModuleCat.hom_zero, LinearMap.zero_apply] at hy'
        exact hy'.symm
      have hepi : Epi (HomologicalComplex.homologyMap SK.g 0) :=
        have := hSK.epi_g
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel SK.g 0 (fun _ ↦ by simp)
      have hiso : IsIso (HomologicalComplex.homologyMap SK.g 0) := isIso_of_mono_of_epi _
      have hb0' : polyBetti M 0 j =
          (let _ := Fintype.ofFinite I₀; (Finset.univ.filter fun u : I₀ ↦ d₀ u = j).card) := by
        rw [Subsingleton.elim (Fintype.ofFinite I₀) hI₀]
        exact hb0
      rw [hb0', ← koszulStrand_free_homology_zero (V := V) (k := k) d₀ j]
      exact (asIso (HomologicalComplex.homologyMap SK.g 0)).toLinearEquiv.finrank_eq
  | succ m ih =>
      obtain ⟨I₀, hI₀, d₀, π, hsurj, hmin, _, hshift⟩ := exists_minimal_step M j
      let F := GradedModuleCat.free (mvPolynomialGrade V k) d₀
      let S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
        ShortComplex.mk (GradedModuleCat.kernelι π) π (GradedModuleCat.kernelι_comp π)
      have hS : S.ShortExact :=
        { exact := GradedModuleCat.exact_iff.mpr fun x ↦
            ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ ↦ h ▸ hy⟩
          mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
          epi_g := (GradedModuleCat.epi_iff_surjective _).mpr hsurj }
      let SK := ShortComplex.mk (koszulStrandMap S.f j) (koszulStrandMap S.g j)
        (HomologicalComplex.hom_ext _ _ fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
          funext fun s ↦ Subtype.ext (by
            change S.g.hom (S.f.hom (z s)) = 0
            rw [← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, S.zero]; rfl)))
      have hSK : SK.ShortExact := koszulStrandMap_shortExact hS j
      have hrel : (ComplexShape.down ℕ).Rel (m + 1) m := by simp
      have hmono : Mono (hSK.δ (m + 1) m hrel) :=
        hSK.mono_δ (m + 1) m hrel (koszulStrand_free_exactAt d₀ j m).isZero_homology
      have hepi : Epi (hSK.δ (m + 1) m hrel) := by
        cases m with
        | zero =>
            rw [ModuleCat.epi_iff_surjective]
            intro x
            have hf0 : HomologicalComplex.homologyMap SK.f 0 = 0 :=
              homologyMap_koszulStrand_kernelι_zero d₀ π hmin j
            have hex1 := hSK.homology_exact₁ 1 0 (by simp)
            obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex1 x (by
              change (HomologicalComplex.homologyMap SK.f 0).hom x = 0
              rw [hf0]; rfl)
            exact ⟨y, hy⟩
        | succ m' =>
            exact hSK.epi_δ (m' + 2) (m' + 1) (by simp)
              (koszulStrand_free_exactAt d₀ j m').isZero_homology
      have hiso : IsIso (hSK.δ (m + 1) m hrel) := isIso_of_mono_of_epi _
      have : IsNoetherianRing (MvPolynomial V k) := inferInstance
      have : Module.Finite (MvPolynomial V k) (GradedModuleCat.kernelObj π) :=
        Module.Finite.iff_fg.mpr
          (IsNoetherian.noetherian ((LinearMap.ker π.hom).restrictScalars (MvPolynomial V k)))
      rw [← hshift m, ih (GradedModuleCat.kernelObj π)]
      exact (asIso (hSK.δ (m + 1) m hrel)).toLinearEquiv.finrank_eq.symm

end KoszulStrand

end Papers.arxiv_2607_04231

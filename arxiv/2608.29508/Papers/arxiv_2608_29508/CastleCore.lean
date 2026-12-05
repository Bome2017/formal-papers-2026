module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.FullSupport
public import Papers.arxiv_2608_29508.RankPropagation
public import PaperLib.FieldTheory.FunctionField.ArtinSchreier
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Castle Curves, Cartesian Coordinate Towers, Gonality Bounds, and the Hermitian Witness

Formalization of Sections 7.1–7.3 of `arXiv:2608.29508v1` and a concrete non-vacuity witness on
the Hermitian function field `y ^ 2 - y = x ^ 3` over `GaloisField 2 2`:

* `IsCastleCurve`, `IsCastleTriple`, `CastleEvalIndex`, `IsCastleCurve.isCastleTriple_subtype`,
  `IsCastleCurve.finEvalPlace`, `IsCastleCurve.isCastleTriple_finEvalPlace`: Castle curves, Castle
  triples, canonical evaluation-set constructors, and `|ι| = |k| λ_1`;
* `IsCastleFunction`, `castleFiber`, `IsCastleTriple.isAJGorenstein`,
  `castle_nongapCode_strictMono`, `universal_fiber_packing`: Castle functions, rational fibers
  `div(x - a) = D_{F_a} - λ_1 Q`, AJ-Gorenstein property, strict Castle flag, and full packing;
* `cartesian_tower`, `castle_cartesian_grade_one`,
  `castle_zeroRowEntry_diag_eq_one_of_separatesPoints`: Cartesian towers `M_{j, s} = |ι| / |k|^s`,
  grade at least `1`, and point-separation propagation `M_{j, j} = 1`;
* `castle_gonality`, `castle_gonality_eq_of_le`: two-sided Castle gonality bounds and exactness;
* `HermitianGF4`, `hermitianInftyGF4`, `hermitianEvalPlaceGF4`, `isCastleCurve_hermitianGF4`,
  `isCastleTriple_hermitianGF4`, `hermitianGF4_castle_witness`: Hermitian witness over `GF(4)`.

## Source correspondence
`gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Sections 7.1–7.3):
`\label{def:castle-curve}`,
`\label{prop:castle-gonality}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory
open scoped Polynomial

/-! ### 1. Castle curves and Castle triples -/

section CastleDefs

/-- A pointed function field `(F / k, Q)` over a finite field `k` is a **Castle curve** if `g ≥ 1`,
`Q` is a rational place with symmetric Weierstrass semigroup `H(Q)`, and `F / k` has `|k| λ_1 + 1`
rational places. -/
def IsCastleCurve (k F : Type*) [Field k] [Fintype k] [Field F] [Algebra k F]
    (Q : Place k F) : Prop :=
  IsFunctionField k F ∧ 1 ≤ genus k F ∧ Q.degree = 1 ∧
    Q.weierstrassSemigroup.IsSymmetricNumerical ∧
    Nat.card {R : Place k F // R.degree = 1} = Fintype.card k * Q.weierstrassNongap 1 + 1

/-- Definitional formula for `IsCastleCurve`. -/
theorem isCastleCurve_def (k F : Type*) [Field k] [Fintype k] [Field F] [Algebra k F]
    (Q : Place k F) : IsCastleCurve k F Q = (IsFunctionField k F ∧ 1 ≤ genus k F ∧ Q.degree = 1 ∧
      Q.weierstrassSemigroup.IsSymmetricNumerical ∧
      Nat.card {R : Place k F // R.degree = 1} = Fintype.card k * Q.weierstrassNongap 1 + 1) := rfl

/-- A **Castle triple** `(F / k, Q, P)` is a Castle curve `(F / k, Q)` equipped with an injective
enumeration `P : ι → Place k F` of all rational places of `F / k` distinct from `Q`. -/
def IsCastleTriple (k F : Type*) [Field k] [Fintype k] [Field F] [Algebra k F]
    {ι : Type*} (Q : Place k F) (P : ι → Place k F) : Prop :=
  IsCastleCurve k F Q ∧ Function.Injective P ∧ (∀ i : ι, (P i).degree = 1) ∧
    (∀ i : ι, P i ≠ Q) ∧ Set.range P = {R : Place k F | R.degree = 1 ∧ R ≠ Q}

/-- Definitional formula for `IsCastleTriple`. -/
theorem isCastleTriple_def (k F : Type*) [Field k] [Fintype k] [Field F] [Algebra k F]
    {ι : Type*} (Q : Place k F) (P : ι → Place k F) :
    IsCastleTriple k F Q P = (IsCastleCurve k F Q ∧ Function.Injective P ∧
      (∀ i : ι, (P i).degree = 1) ∧ (∀ i : ι, P i ≠ Q) ∧
      Set.range P = {R : Place k F | R.degree = 1 ∧ R ≠ Q}) := rfl

section Accessors

variable {k F ι : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
variable {Q : Place k F} {P : ι → Place k F}

/-- Extract the function-field witness from `IsCastleCurve`. -/
theorem IsCastleCurve.isFunctionField (hC : IsCastleCurve k F Q) : IsFunctionField k F := hC.1
/-- Positive-genus hypothesis `1 ≤ genus k F` of a Castle curve. -/
theorem IsCastleCurve.one_le_genus (hC : IsCastleCurve k F Q) : 1 ≤ genus k F := hC.2.1
/-- Rationality `Q.degree = 1` of the base place `Q` of a Castle curve. -/
theorem IsCastleCurve.degree_point (hC : IsCastleCurve k F Q) : Q.degree = 1 := hC.2.2.1
/-- Symmetry of the Weierstrass semigroup `H(Q)` of a Castle curve. -/
theorem IsCastleCurve.isSymmetricNumerical (hC : IsCastleCurve k F Q) :
    Q.weierstrassSemigroup.IsSymmetricNumerical := hC.2.2.2.1
/-- Rational-place count `Nat.card {R // R.degree = 1} = |k| λ_1 + 1` of a Castle curve. -/
theorem IsCastleCurve.natCard_degree_eq_one (hC : IsCastleCurve k F Q) :
    Nat.card {R : Place k F // R.degree = 1} = Fintype.card k * Q.weierstrassNongap 1 + 1 :=
  hC.2.2.2.2
/-- Exactness of the constant field `k` in `F` for any Castle curve. -/
theorem IsCastleCurve.isIntegrallyClosedIn (hC : IsCastleCurve k F Q) :
    IsIntegrallyClosedIn k F := Q.isIntegrallyClosedIn_of_degree_eq_one hC.degree_point

/-- Positivity `1 ≤ λ_1` of the first nonzero Weierstrass nongap on a Castle curve. -/
theorem IsCastleCurve.one_le_weierstrassNongap_one (hC : IsCastleCurve k F Q) :
    1 ≤ Q.weierstrassNongap 1 := by
  have hlt := (Q.weierstrassNongap_lt_weierstrassNongap_iff hC.isFunctionField).mpr Nat.zero_lt_one
  rw [Q.weierstrassNongap_zero] at hlt; omega

/-- Underlying `IsCastleCurve` of a Castle triple. -/
theorem IsCastleTriple.isCastleCurve (hC : IsCastleTriple k F Q P) : IsCastleCurve k F Q := hC.1
/-- Function-field witness of a Castle triple. -/
theorem IsCastleTriple.isFunctionField (hC : IsCastleTriple k F Q P) : IsFunctionField k F :=
  hC.isCastleCurve.isFunctionField
/-- Positive-genus hypothesis `1 ≤ genus k F` of a Castle triple. -/
theorem IsCastleTriple.one_le_genus (hC : IsCastleTriple k F Q P) : 1 ≤ genus k F :=
  hC.isCastleCurve.one_le_genus
/-- Rationality `Q.degree = 1` of the base place in a Castle triple. -/
theorem IsCastleTriple.degree_point (hC : IsCastleTriple k F Q P) : Q.degree = 1 :=
  hC.isCastleCurve.degree_point
/-- Symmetry of `H(Q)` in a Castle triple. -/
theorem IsCastleTriple.isSymmetricNumerical (hC : IsCastleTriple k F Q P) :
    Q.weierstrassSemigroup.IsSymmetricNumerical := hC.isCastleCurve.isSymmetricNumerical
/-- Exactness of the constant field `k` in `F` for a Castle triple. -/
theorem IsCastleTriple.isIntegrallyClosedIn (hC : IsCastleTriple k F Q P) :
    IsIntegrallyClosedIn k F := hC.isCastleCurve.isIntegrallyClosedIn
/-- Injectivity of the evaluation place map `P : ι → Place k F` in a Castle triple. -/
theorem IsCastleTriple.injective_eval (hC : IsCastleTriple k F Q P) : Function.Injective P := hC.2.1
/-- Rationality `(P i).degree = 1` of every evaluation place in a Castle triple. -/
theorem IsCastleTriple.degree_eval (hC : IsCastleTriple k F Q P) (i : ι) : (P i).degree = 1 :=
  hC.2.2.1 i
/-- Disjointness `P i ≠ Q` of every evaluation place from `Q` in a Castle triple. -/
theorem IsCastleTriple.ne_point (hC : IsCastleTriple k F Q P) (i : ι) : P i ≠ Q := hC.2.2.2.1 i
/-- Range characterization `range P = {R | R.degree = 1 ∧ R ≠ Q}` of a Castle triple. -/
theorem IsCastleTriple.range_eq (hC : IsCastleTriple k F Q P) :
    Set.range P = {R : Place k F | R.degree = 1 ∧ R ≠ Q} := hC.2.2.2.2

/-- In any Castle triple, the evaluation length `|ι|` equals `|k| * λ_1`. -/
theorem IsCastleTriple.card_eq [Fintype ι] (hC : IsCastleTriple k F Q P) :
    Fintype.card ι = Fintype.card k * Q.weierstrassNongap 1 := by
  have hset : {R : Place k F | R.degree = 1} = insert Q (Set.range P) := by
    rw [hC.range_eq]; ext R; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun hR ↦ (eq_or_ne R Q).imp id fun hne ↦ ⟨hR, hne⟩,
      by rintro (rfl | ⟨hR, _⟩); exacts [hC.degree_point, hR]⟩
  have hnot : Q ∉ Set.range P := by rintro ⟨i, hi⟩; exact hC.ne_point i hi
  have hncard : {R : Place k F | R.degree = 1}.ncard = Fintype.card ι + 1 := by
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.finite_range P),
      Set.ncard_range_of_injective hC.injective_eval, Nat.card_eq_fintype_card]
  have hrat : Nat.card ({R : Place k F | R.degree = 1} : Set (Place k F)) =
      Fintype.card k * Q.weierstrassNongap 1 + 1 := hC.isCastleCurve.natCard_degree_eq_one
  rw [Nat.card_coe_set_eq, hncard] at hrat; omega

/-- On a Castle triple, `λ_1 < |ι|` since `|k| ≥ 2` and `λ_1 ≥ 1`. -/
theorem IsCastleTriple.weierstrassNongap_one_lt_card [Fintype ι] (hC : IsCastleTriple k F Q P) :
    Q.weierstrassNongap 1 < Fintype.card ι := by
  have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have hl1 := hC.isCastleCurve.one_le_weierstrassNongap_one
  rw [hC.card_eq]
  exact lt_of_lt_of_le (by omega : Q.weierstrassNongap 1 < 2 * Q.weierstrassNongap 1)
    (Nat.mul_le_mul_right _ hq)

end Accessors

/-- Canonical evaluation index subtype `{R : Place k F // R.degree = 1 ∧ R ≠ Q}` away from `Q`. -/
abbrev CastleEvalIndex (k F : Type*) [Field k] [Field F] [Algebra k F] (Q : Place k F) : Type _ :=
  {R : Place k F // R.degree = 1 ∧ R ≠ Q}

/-- Definitional formula for `CastleEvalIndex`. -/
theorem castleEvalIndex_def (k F : Type*) [Field k] [Field F] [Algebra k F] (Q : Place k F) :
    CastleEvalIndex k F Q = {R : Place k F // R.degree = 1 ∧ R ≠ Q} := rfl

section CanonicalTriple

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F] {Q : Place k F}

/-- Canonical `Fintype` structure on `CastleEvalIndex k F Q` for a Castle curve. -/
@[instance_reducible]
noncomputable def IsCastleCurve.fintypeEvalSubtype (hC : IsCastleCurve k F Q) :
    Fintype {R : Place k F // R.degree = 1 ∧ R ≠ Q} :=
  have hsub : {R : Place k F | R.degree = 1 ∧ R ≠ Q} ⊆ {R : Place k F | R.degree = 1} :=
    fun _ h ↦ h.1
  ((finite_setOf_place_degree_eq_one hC.isFunctionField).subset hsub).fintype

/-- Canonical `Fintype` structure on the index type `ι` of any Castle triple. -/
@[instance_reducible]
noncomputable def IsCastleTriple.fintypeIndex {ι : Type*} {P : ι → Place k F}
    (hC : IsCastleTriple k F Q P) : Fintype ι :=
  let _ := hC.isCastleCurve.fintypeEvalSubtype
  Fintype.ofInjective (fun i ↦ (⟨P i, hC.degree_eval i, hC.ne_point i⟩ : CastleEvalIndex k F Q))
    fun _ _ h ↦ hC.injective_eval (congrArg Subtype.val h)

/-- Any Castle curve `(F / k, Q)` canonically yields a Castle triple on `CastleEvalIndex k F Q`. -/
theorem IsCastleCurve.isCastleTriple_subtype (hC : IsCastleCurve k F Q) :
    IsCastleTriple k F Q (Subtype.val : CastleEvalIndex k F Q → Place k F) :=
  ⟨hC, Subtype.val_injective, fun R ↦ R.2.1, fun R ↦ R.2.2, by ext R; simp⟩

/-- Canonical `Fin (|k| * λ_1)`-indexed evaluation family attached to a Castle curve. -/
noncomputable def IsCastleCurve.finEvalPlace (hC : IsCastleCurve k F Q) :
    Fin (Fintype.card k * Q.weierstrassNongap 1) → Place k F :=
  let _ := hC.fintypeEvalSubtype
  fun i ↦ ((Fintype.equivFinOfCardEq hC.isCastleTriple_subtype.card_eq).symm i).1

/-- Definitional unfolding of `IsCastleCurve.finEvalPlace`. -/
theorem IsCastleCurve.finEvalPlace_def (hC : IsCastleCurve k F Q) :
    hC.finEvalPlace = let _ := hC.fintypeEvalSubtype
      fun i ↦ ((Fintype.equivFinOfCardEq hC.isCastleTriple_subtype.card_eq).symm i).1 := rfl

/-- `IsCastleCurve.finEvalPlace` forms a Castle triple on `Fin (|k| * λ_1)`. -/
theorem IsCastleCurve.isCastleTriple_finEvalPlace (hC : IsCastleCurve k F Q) :
    IsCastleTriple k F Q hC.finEvalPlace := by
  let _ := hC.fintypeEvalSubtype
  set e := (Fintype.equivFinOfCardEq hC.isCastleTriple_subtype.card_eq).symm
  refine ⟨hC, Subtype.val_injective.comp e.injective, fun i ↦ (e i).2.1, fun i ↦ (e i).2.2, ?_⟩
  ext R; simp only [finEvalPlace_def, Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hR ↦ ⟨e.symm ⟨R, hR⟩, by simp [e]⟩⟩

end CanonicalTriple
end CastleDefs

/-! ### 2. Castle functions, rational fibers, AJ-Gorenstein property, and universal packing -/

section CastleFibers

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- A function `x : F` is a **Castle function** at `Q` if `x ≠ 0`, `ord_Q(x) = -λ_1`, and `x` is
regular at every place `R ≠ Q`. -/
def IsCastleFunction (Q : Place k F) (x : F) : Prop :=
  x ≠ 0 ∧ Q.ord x = -(Q.weierstrassNongap 1 : ℤ) ∧ ∀ R : Place k F, R ≠ Q → 0 ≤ R.ord x

/-- Definitional formula for `IsCastleFunction`. -/
theorem isCastleFunction_def (Q : Place k F) (x : F) : IsCastleFunction Q x =
    (x ≠ 0 ∧ Q.ord x = -(Q.weierstrassNongap 1 : ℤ) ∧ ∀ R : Place k F, R ≠ Q → 0 ≤ R.ord x) := rfl

/-- Every Castle function belongs to `L(λ_1 Q)`. -/
theorem IsCastleFunction.mem_riemannRochSpace {Q : Place k F} {x : F} (hx : IsCastleFunction Q x) :
    x ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap 1)) := by
  rw [onePointDivisor_def, mem_riemannRochSpace_zsmul_ofPoint_iff hx.1, hx.2.1]
  exact ⟨le_rfl, hx.2.2⟩

/-- Every Castle function at `Q` is regular at any place `R ≠ Q`. -/
theorem IsCastleFunction.mem_integers_of_ne {Q : Place k F} {x : F} (hx : IsCastleFunction Q x)
    {R : Place k F} (hRQ : R ≠ Q) : x ∈ R.integers :=
  R.mem_integers_iff_ord_nonneg.mpr (hx.2.2 R hRQ)

/-- Riemann–Roch characterization: `IsCastleFunction Q x ↔ x ∈ L(λ_1 Q) \ L((λ_1 - 1) Q)`. -/
theorem isCastleFunction_iff_mem_riemannRochSpace (hF : IsFunctionField k F) (Q : Place k F)
    (x : F) : IsCastleFunction Q x ↔
      x ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap 1)) ∧
        x ∉ riemannRochSpace (onePointDivisor Q ((Q.weierstrassNongap 1 - 1 : ℕ) : ℤ)) := by
  have hl1 : 1 ≤ Q.weierstrassNongap 1 := by
    have hlt := (Q.weierstrassNongap_lt_weierstrassNongap_iff hF).mpr Nat.zero_lt_one
    rw [Q.weierstrassNongap_zero] at hlt; omega
  refine ⟨fun hx ↦ ⟨hx.mem_riemannRochSpace, fun hmem ↦ ?_⟩, fun ⟨hmem, hnot⟩ ↦ ?_⟩
  · have hord := ((mem_riemannRochSpace_zsmul_ofPoint_iff hx.1).mp hmem).1
    rw [hx.2.1] at hord; omega
  · have hx0 : x ≠ 0 := fun h0 ↦ hnot (h0 ▸ zero_mem _)
    obtain ⟨hordQ, hother⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mp hmem
    refine ⟨hx0, ?_, hother⟩; by_contra hne
    exact hnot ((mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mpr ⟨by omega, hother⟩)

/-- Every Castle curve `(F / k, Q)` admits a Castle function `x` at `Q`. -/
theorem IsCastleCurve.exists_isCastleFunction [Fintype k] {Q : Place k F}
    (hC : IsCastleCurve k F Q) : ∃ x : F, IsCastleFunction Q x :=
  Q.exists_ord_eq_neg_weierstrassNongap hC.isFunctionField 1

/-- The `a`-fiber `F_a = {i ∈ univ | x(P_i) = a}` of a function `x : F` regular at all `P i`. -/
noncomputable def castleFiber [Fintype ι] (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (x : F) (hx_int : ∀ i : ι, x ∈ (P i).integers) (a : k) :
    Finset ι :=
  @Finset.filter ι (fun i ↦ (P i).evalAtRational (hP i) ⟨x, hx_int i⟩ = a)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional formula for `castleFiber`. -/
theorem castleFiber_def [Fintype ι] (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (x : F) (hx_int : ∀ i : ι, x ∈ (P i).integers) (a : k) :
    castleFiber P hP x hx_int a =
      @Finset.filter ι (fun i ↦ (P i).evalAtRational (hP i) ⟨x, hx_int i⟩ = a)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- Membership characterization for `castleFiber`. -/
@[simp, grind =]
theorem mem_castleFiber_iff [Fintype ι] {P : ι → Place k F}
    {hP : ∀ i : ι, (P i).degree = 1} {x : F} {hx_int : ∀ i : ι, x ∈ (P i).integers}
    {a : k} {i : ι} :
    i ∈ castleFiber P hP x hx_int a ↔ (P i).evalAtRational (hP i) ⟨x, hx_int i⟩ = a := by
  simp [castleFiber_def]

/-- Distinct field elements `a ≠ b` give disjoint fibers `castleFiber P hP x hx_int`. -/
theorem castleFiber_pairwiseDisjoint [Fintype ι] (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (x : F) (hx_int : ∀ i : ι, x ∈ (P i).integers) :
    Pairwise fun a b : k ↦ Disjoint (castleFiber P hP x hx_int a)
      (castleFiber P hP x hx_int b) := fun a b hab ↦
  Finset.disjoint_left.mpr fun _ hia hib ↦
    hab (((mem_castleFiber_iff (a := a)).mp hia).symm.trans ((mem_castleFiber_iff (a := b)).mp hib))

/-- Over a finite field `k`, the fibers `castleFiber P hP x hx_int a` partition `Finset.univ`. -/
theorem biUnion_univ_castleFiber [Fintype k] [Fintype ι]
    (P : ι → Place k F) (hP : ∀ i : ι, (P i).degree = 1) (x : F)
    (hx_int : ∀ i : ι, x ∈ (P i).integers) :
    (@Finset.biUnion k ι (Classical.decEq ι) Finset.univ (castleFiber P hP x hx_int)) =
      Finset.univ := by
  classical
  ext i; simp

private lemma castleFunction_sub_algebraMap_ne_and_ord (hF : IsFunctionField k F)
    {Q : Place k F} {x : F} (hx : IsCastleFunction Q x) (a : k) :
    x - algebraMap k F a ≠ 0 ∧ Q.ord (x - algebraMap k F a) = -(Q.weierstrassNongap 1 : ℤ) ∧
      ∀ R : Place k F, R ≠ Q → 0 ≤ R.ord (x - algebraMap k F a) := by
  have hl1 : 1 ≤ Q.weierstrassNongap 1 := by
    have hlt := (Q.weierstrassNongap_lt_weierstrassNongap_iff hF).mpr Nat.zero_lt_one
    rw [Q.weierstrassNongap_zero] at hlt; omega
  have hordQ : Q.ord (x - algebraMap k F a) = -(Q.weierstrassNongap 1 : ℤ) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hx.2.1
    · have hna0 : algebraMap k F (-a) ≠ 0 :=
        (map_ne_zero (algebraMap k F)).mpr (neg_ne_zero.mpr ha0)
      rw [show x - algebraMap k F a = x + algebraMap k F (-a) by rw [map_neg, sub_eq_add_neg],
        Q.ord_add_eq_min_of_ord_ne hx.1 hna0 (by rw [hx.2.1, Q.ord_algebraMap]; omega),
        hx.2.1, Q.ord_algebraMap]; omega
  refine ⟨fun h0 ↦ by rw [h0, Place.ord_zero] at hordQ; omega, hordQ, fun R hRQ ↦ ?_⟩
  exact R.mem_integers_iff_ord_nonneg.mp
    (sub_mem (hx.mem_integers_of_ne hRQ) (R.algebraMap_mem_integers a))

private lemma prod_sub_algebraMap_eq_pow_card_sub {L E : Type*} [Field L] [Fintype L]
    [CommRing E] [Algebra L E] (x : E) :
    (∏ a : L, (x - algebraMap L E a)) = x ^ Fintype.card L - x := by
  have hpoly : (∏ a : L, (Polynomial.X - Polynomial.C a : L[X])) =
      Polynomial.X ^ Fintype.card L - Polynomial.X := by
    have hmonic : (Polynomial.X ^ Fintype.card L - Polynomial.X : L[X]).Monic :=
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast Fintype.one_lt_card)
    have hroots := FiniteField.roots_X_pow_card_sub_X L
    have hcard : (Polynomial.X ^ Fintype.card L - Polynomial.X : L[X]).roots.card =
        (Polynomial.X ^ Fintype.card L - Polynomial.X : L[X]).natDegree := by
      rw [hroots, ← Finset.card_def, Finset.card_univ,
        Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    simpa [hroots] using Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  simpa [map_prod, map_sub, map_pow] using congrArg (Polynomial.aeval x) hpoly

section TripleFibers

variable [Fintype k] [Fintype ι] {Q : Place k F} {P : ι → Place k F}

private lemma castleFiber_card_and_isFullExtremizer (hC : IsCastleTriple k F Q P)
    {x : F} (hx : IsCastleFunction Q x) (hx_int : ∀ i : ι, x ∈ (P i).integers) :
    ∀ a : k, (castleFiber P hC.degree_eval x hx_int a).card = Q.weierstrassNongap 1 ∧
      IsFullExtremizer hC.isFunctionField Q P (castleFiber P hC.degree_eval x hx_int a)
        (x - algebraMap k F a) := by
  classical
  have hF := hC.isFunctionField
  let F_fib := castleFiber P hC.degree_eval x hx_int
  let E : k → Divisor k F := fun a ↦ Divisor.principal hF
      (Units.mk0 (x - algebraMap k F a) (castleFunction_sub_algebraMap_ne_and_ord hF hx a).1) +
      (Q.weierstrassNongap 1 : ℤ) • WeilDivisor.ofPoint Q - evalSubdivisor P (F_fib a)
  have hE_nonneg : ∀ a : k, 0 ≤ E a := fun a ↦ by
    obtain ⟨hne, hordQ, hother⟩ := castleFunction_sub_algebraMap_ne_and_ord hF hx a
    refine WeilDivisor.le_iff.mpr fun R ↦ ?_
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
      Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne R Q with rfl | hRQ
    · rw [hordQ, WeilDivisor.coeff_ofPoint_self,
        coeff_evalSubdivisor_of_notMem fun i _ ↦ (hC.ne_point i).symm]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hRQ, mul_zero, add_zero]
      by_cases hR : ∃ i ∈ F_fib a, P i = R
      · obtain ⟨i, hi, rfl⟩ := hR
        rw [coeff_evalSubdivisor_of_mem hC.injective_eval hi]
        have heval := mem_castleFiber_iff.mp hi
        have hpos : 1 ≤ (P i).ord (x - algebraMap k F a) := by
          simpa only [heval] using (P i).one_le_ord_sub_evalAtRational (hC.degree_eval i)
            (z := ⟨x, hx_int i⟩) (by simpa only [heval] using hne)
        omega
      · push Not at hR
        rw [coeff_evalSubdivisor_of_notMem fun i hi ↦ (hR i hi).symm, sub_zero]
        exact hother R hRQ
  have hE_deg : ∀ a : k,
      Divisor.degree (E a) = (Q.weierstrassNongap 1 : ℤ) - ((F_fib a).card : ℤ) := fun a ↦ by
    simp only [E, Divisor.degree_sub, Divisor.degree_add, Divisor.degree_principal hF, zero_add,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, hC.degree_point, Nat.cast_one, mul_one,
      degree_evalSubdivisor hC.degree_eval]
  have hcard_le : ∀ a : k, (F_fib a).card ≤ Q.weierstrassNongap 1 := fun a ↦ by
    have h0 := Divisor.degree_nonneg (hE_nonneg a); rw [hE_deg a] at h0; omega
  have hsum_eq : ∑ a : k, (F_fib a).card = ∑ _a : k, Q.weierstrassNongap 1 := by
    have huniv : Fintype.card ι = ∑ a : k, (F_fib a).card := by
      rw [← Finset.card_univ, ← biUnion_univ_castleFiber P hC.degree_eval x hx_int,
        Finset.card_biUnion fun a _ b _ hab ↦
          castleFiber_pairwiseDisjoint P hC.degree_eval x hx_int hab]
    rw [← huniv, hC.card_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_eq : ∀ a : k, (F_fib a).card = Q.weierstrassNongap 1 := fun a ↦
    (Finset.sum_eq_sum_iff_of_le fun b _ ↦ hcard_le b).mp hsum_eq a (Finset.mem_univ a)
  intro a; refine ⟨hcard_eq a, (castleFunction_sub_algebraMap_ne_and_ord hF hx a).1, ?_⟩
  have hE0 : E a = 0 := (Divisor.degree_eq_zero_iff hF (hE_nonneg a)).mp
    (by rw [hE_deg a, hcard_eq a, sub_self])
  dsimp only [E] at hE0; rw [hcard_eq a]; exact eq_sub_of_add_eq (sub_eq_zero.mp hE0)

/-- For any Castle triple `(F / k, Q, P)` and Castle function `x` at `Q`, `x ^ |k| - x` is nonzero
and has principal divisor `div(x ^ |k| - x) = D_P - |ι| Q`. -/
theorem IsCastleTriple.principal_pow_card_sub_self (hC : IsCastleTriple k F Q P) {x : F}
    (hx : IsCastleFunction Q x) :
    ∃ hne : x ^ Fintype.card k - x ≠ 0,
      Divisor.principal hC.isFunctionField (Units.mk0 (x ^ Fintype.card k - x) hne) =
        Divisor.goppaEvalDivisor P - (Fintype.card ι : ℤ) • WeilDivisor.ofPoint Q := by
  classical
  have hF := hC.isFunctionField
  let hx_int : ∀ i : ι, x ∈ (P i).integers := fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)
  have hfib := castleFiber_card_and_isFullExtremizer hC hx hx_int
  let u : k → Fˣ := fun a ↦ Units.mk0 (x - algebraMap k F a) (hfib a).2.1
  have hu_prod_val : ((∏ a : k, u a : Fˣ) : F) = x ^ Fintype.card k - x := by
    change Units.coeHom F (∏ a : k, u a) = _; rw [map_prod]
    simpa only [u, Units.coeHom_apply, Units.val_mk0] using
      prod_sub_algebraMap_eq_pow_card_sub (L := k) x
  have hne : x ^ Fintype.card k - x ≠ 0 := hu_prod_val ▸ Units.ne_zero (∏ a : k, u a)
  refine ⟨hne, ?_⟩
  have hdiv_prod : ∀ s : Finset k,
      Divisor.principal hF (∏ a ∈ s, u a) = ∑ a ∈ s, Divisor.principal hF (u a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Divisor.principal_mul, Finset.sum_insert ha, ih]
  rw [show Units.mk0 (x ^ Fintype.card k - x) hne = ∏ a : k, u a from Units.ext hu_prod_val.symm,
    hdiv_prod Finset.univ]
  have hterm : ∀ a : k, Divisor.principal hF (u a) =
      evalSubdivisor P (castleFiber P hC.degree_eval x hx_int a) -
        (Q.weierstrassNongap 1 : ℤ) • WeilDivisor.ofPoint Q := fun a ↦ by
    obtain ⟨hcard_a, hne_a, hdiv_a⟩ := hfib a
    rw [show u a = Units.mk0 (x - algebraMap k F a) hne_a from Units.ext rfl, hdiv_a, hcard_a]
  simp_rw [hterm]; rw [Finset.sum_sub_distrib]
  have hsum_eval : ∑ a : k, evalSubdivisor P (castleFiber P hC.degree_eval x hx_int a) =
      Divisor.goppaEvalDivisor P := by
    simp_rw [evalSubdivisor_def]
    rw [← Finset.sum_biUnion fun a _ b _ hab ↦
      castleFiber_pairwiseDisjoint P hC.degree_eval x hx_int hab,
      biUnion_univ_castleFiber P hC.degree_eval x hx_int, ← evalSubdivisor_def, evalSubdivisor_univ]
  have hsum_Q : ∑ _a : k, (Q.weierstrassNongap 1 : ℤ) • WeilDivisor.ofPoint Q =
      (Fintype.card ι : ℤ) • WeilDivisor.ofPoint Q := by
    rw [Finset.sum_const, Finset.card_univ, natCast_zsmul, smul_smul, hC.card_eq]; push_cast; rfl
  rw [hsum_eval, hsum_Q]

/-- Every Castle triple `(F / k, Q, P)` is an AJ-Gorenstein triple. -/
theorem IsCastleTriple.isAJGorenstein (hC : IsCastleTriple k F Q P) : IsAJGorenstein k F Q P := by
  obtain ⟨x, hx⟩ := hC.isCastleCurve.exists_isCastleFunction
  obtain ⟨hne, hdiv⟩ := hC.principal_pow_card_sub_self hx
  exact ⟨hC.isFunctionField, hC.one_le_genus, hC.degree_point, hC.degree_eval, hC.injective_eval,
    hC.ne_point, hC.isSymmetricNumerical, ⟨Units.mk0 (x ^ Fintype.card k - x) hne, hdiv⟩⟩

/-- Dimension along the injective Castle flag: for `λ_j < |ι|`, `dim C_j = j + 1`. -/
theorem IsCastleTriple.finrank_nongapCode (hC : IsCastleTriple k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) :
    Module.finrank k (nongapCode Q P hC.degree_eval hC.ne_point j) = j + 1 :=
  finrank_nongapCode_of_lt_card hC.isAJGorenstein hj

/-- **Strict Castle flag**: on a Castle triple `(F / k, Q, P)`, for `i < j` with `λ_j < |ι|`,
`C_i < C_j` strictly. -/
theorem castle_nongapCode_strictMono (hC : IsCastleTriple k F Q P) {i j : ℕ} (hij : i < j)
    (hj : Q.weierstrassNongap j < Fintype.card ι) :
    nongapCode Q P hC.degree_eval hC.ne_point i < nongapCode Q P hC.degree_eval hC.ne_point j := by
  have hi : Q.weierstrassNongap i < Fintype.card ι :=
    lt_trans ((Q.weierstrassNongap_lt_weierstrassNongap_iff hC.isFunctionField).mpr hij) hj
  have hle := onePointCode_mono Q P hC.degree_eval hC.ne_point (Nat.cast_le.mpr
    ((Q.weierstrassNongap_le_weierstrassNongap_iff hC.isFunctionField).mpr hij.le))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdim := congrArg (fun C : LinearCode k ι ↦ Module.finrank k C) heq
  rw [hC.finrank_nongapCode hi, hC.finrank_nongapCode hj] at hdim; omega

omit [Fintype ι] in
/-- On a Castle triple, every multiple `t * λ_1` (`0 ≤ t ≤ |k|`) belongs to `Φ_X`. -/
theorem IsCastleTriple.mul_weierstrassNongap_one_mem_fullLevelSet (hC : IsCastleTriple k F Q P)
    {t : ℕ} (ht : t ≤ Fintype.card k) :
    t * Q.weierstrassNongap 1 ∈ fullLevelSet hC.isFunctionField Q P := by
  classical
  let _ := hC.fintypeIndex
  obtain ⟨x, hx⟩ := hC.isCastleCurve.exists_isCastleFunction
  let hx_int : ∀ i : ι, x ∈ (P i).integers := fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)
  have hfib := castleFiber_card_and_isFullExtremizer hC hx hx_int
  let e : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  let U : Fin (Fintype.card k) → Finset ι := fun ν ↦ castleFiber P hC.degree_eval x hx_int (e ν)
  have hAJ := hC.isAJGorenstein
  have hF_eq : hAJ.isFunctionField = hC.isFunctionField := Subsingleton.elim _ _
  have hU_mem : ∀ ν : Fin (Fintype.card k), U ν ∈ fullSupportFamily hAJ.isFunctionField Q P :=
    fun ν ↦ hF_eq ▸ ⟨x - algebraMap k F (e ν), (hfib (e ν)).2⟩
  have hdisj : Pairwise fun ν₁ ν₂ : Fin (Fintype.card k) ↦ Disjoint (U ν₁) (U ν₂) :=
    fun ν₁ ν₂ hne ↦ castleFiber_pairwiseDisjoint P hC.degree_eval x hx_int (e.injective.ne hne)
  let I : Finset (Fin (Fintype.card k)) :=
    (Finset.univ : Finset (Fin t)).map ⟨fun l ↦ ⟨l.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsum := sum_mem_fullLevelSet_of_pairwiseDisjoint hAJ hU_mem hdisj I
  have hsum_val : ∑ ν ∈ I, (U ν).card = t * Q.weierstrassNongap 1 := by
    rw [Finset.sum_congr rfl fun ν _ ↦ (hfib (e ν)).1, Finset.sum_const,
      show I.card = t by simp [I], smul_eq_mul]
  rwa [hsum_val, hF_eq] at hsum

omit [Fintype ι] in
/-- On a Castle triple, if `λ_j = t * λ_1` with `t ≤ |k| - 1`, then `M_{j, 1} = t * λ_1`. -/
theorem castle_zeroRowEntry_one_of_eq_mul (hC : IsCastleTriple k F Q P) {j t : ℕ}
    (ht : t ≤ Fintype.card k - 1) (hj_eq : Q.weierstrassNongap j = t * Q.weierstrassNongap 1) :
    zeroRowEntry Q P hC.degree_eval hC.ne_point j 1 = t * Q.weierstrassNongap 1 := by
  let _ := hC.fintypeIndex
  have hq : 1 ≤ Fintype.card k := Fintype.card_pos
  have hl1 := hC.isCastleCurve.one_le_weierstrassNongap_one
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι := by
    rw [hj_eq, hC.card_eq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hAJ := hC.isAJGorenstein
  have hF_eq : hAJ.isFunctionField = hC.isFunctionField := Subsingleton.elim _ _
  have hmem : Q.weierstrassNongap j ∈ fullLevelSet hAJ.isFunctionField Q P := by
    rw [hj_eq, hF_eq]
    exact hC.mul_weierstrassNongap_one_mem_fullLevelSet (Nat.le_trans ht (Nat.sub_le _ _))
  exact ((mem_fullLevelSet_iff_zeroRowEntry_one hAJ hj_lt).mp hmem).trans hj_eq

/-- **Universal fiber packing** on a Castle triple `(F / k, Q, P)`: for any Castle function `x` at
`Q`, the fibers `F_a = {i | x(P_i) = a}` (`a ∈ k`) are pairwise disjoint, have size `λ_1`, satisfy
`div(x - a) = D_{F_a} - λ_1 Q`, belong to `G_X`, realize `t * λ_1 ∈ Φ_X` (`1 ≤ t ≤ |k| - 1`), and
give `M_{j, 1} = t * λ_1` whenever `λ_j = t * λ_1`. -/
theorem universal_fiber_packing (hC : IsCastleTriple k F Q P) {x : F}
    (hx : IsCastleFunction Q x) :
    (Pairwise fun a b : k ↦
        Disjoint (castleFiber P hC.degree_eval x (fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)) a)
          (castleFiber P hC.degree_eval x (fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)) b)) ∧
      (∀ a : k,
        (castleFiber P hC.degree_eval x (fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)) a).card =
          Q.weierstrassNongap 1) ∧
      (∀ a : k, IsFullExtremizer hC.isFunctionField Q P
        (castleFiber P hC.degree_eval x (fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)) a)
        (x - algebraMap k F a)) ∧
      (∀ a : k, castleFiber P hC.degree_eval x (fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)) a ∈
        fullSupportFamily hC.isFunctionField Q P) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card k - 1 →
        t * Q.weierstrassNongap 1 ∈ fullLevelSet hC.isFunctionField Q P) ∧
      (∀ (j t : ℕ), 1 ≤ t → t ≤ Fintype.card k - 1 →
        Q.weierstrassNongap j = t * Q.weierstrassNongap 1 →
        zeroRowEntry Q P hC.degree_eval hC.ne_point j 1 = t * Q.weierstrassNongap 1) := by
  let hx_int : ∀ i : ι, x ∈ (P i).integers := fun i ↦ hx.mem_integers_of_ne (hC.ne_point i)
  have hfib := castleFiber_card_and_isFullExtremizer hC hx hx_int
  exact ⟨castleFiber_pairwiseDisjoint P hC.degree_eval x hx_int, fun a ↦ (hfib a).1,
    fun a ↦ (hfib a).2, fun a ↦ ⟨x - algebraMap k F a, (hfib a).2⟩,
    fun _ _ ht ↦ hC.mul_weierstrassNongap_one_mem_fullLevelSet (Nat.le_trans ht (Nat.sub_le _ _)),
    fun _ _ _ ht hj_eq ↦ castle_zeroRowEntry_one_of_eq_mul hC ht hj_eq⟩

end TripleFibers
end CastleFibers

/-! ### 3. Cartesian coordinate towers and subdiagonal propagation -/

private lemma card_finPiRestrict_fiber {α : Type*} [Fintype α] [DecidableEq α] {j T : ℕ}
    (hjT : j ≤ T) (z : Fin j → α) :
    (Finset.univ.filter fun y : Fin T → α ↦
      (fun l : Fin j ↦ y ⟨l.1, Nat.lt_of_lt_of_le l.2 hjT⟩) = z).card =
      (Fintype.card α) ^ (T - j) := by
  let S := Finset.univ.filter fun y : Fin T → α ↦
    (fun l : Fin j ↦ y ⟨l.1, Nat.lt_of_lt_of_le l.2 hjT⟩) = z
  let e : S ≃ (Fin (T - j) → α) :=
    { toFun := fun y r ↦ y.1 ⟨j + r.1, by omega⟩
      invFun := fun w ↦ ⟨fun m ↦ if hm : m.1 < j then z ⟨m.1, hm⟩ else w ⟨m.1 - j, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun l ↦ by simp [l.2]⟩⟩
      left_inv := fun y ↦ Subtype.ext (funext fun m ↦ by
        by_cases hm : m.1 < j
        · simpa [hm] using (congrFun (Finset.mem_filter.mp y.2).2 ⟨m.1, hm⟩).symm
        · simp only [hm, ↓reduceDIte]; exact congrArg y.1 (Fin.ext (by dsimp; omega)))
      right_inv := fun w ↦ funext fun r ↦ by
        have hnot : ¬ j + r.1 < j := by omega
        simp only [hnot, ↓reduceDIte]; exact congrArg w (Fin.ext (by dsimp; omega)) }
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_pi]; simp

private lemma nestedCoordMap_eq_coordMap {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (Q : Place k F) (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (hPQ : ∀ i, P i ≠ Q) (f : ℕ → F)
    (hf : ∀ m : ℕ, f m ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap m))) (j : ℕ) :
    nestedCoordMap Q P hP hPQ f hf j = coordMap Q P hP hPQ (fun l : Fin j ↦
      ⟨f (l.1 + 1), mem_riemannRochSpace_weierstrassNongap_of_le hF Q
        (Nat.succ_le_of_lt l.2) (hf (l.1 + 1))⟩) := by
  ext i l; rw [nestedCoordMap_apply, coordMap_apply, onePointEvalLinearMap_apply,
    onePointEvalLinearMap_apply]

section CartesianTowers

variable {k F ι : Type*} [Field k] [Fintype k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

/-- **Cartesian coordinate tower theorem**: on a Castle triple `(F / k, Q, P)` with nested basis
sequence `f`, if at level `T` (`λ_T < |ι|`) the nested coordinate map `φ_T : ι → (Fin T → k)` is
surjective with uniform fibers, then for every `0 ≤ j ≤ T` and `1 ≤ s ≤ j`,
`M_{j, s} = |ι| / |k|^s` and `M_{j, j + 1} = 0`. -/
theorem cartesian_tower [DecidableEq k] (hC : IsCastleTriple k F Q P) {f : ℕ → F}
    (hf : IsNestedBasisSequence hC.isFunctionField Q (Fintype.card ι) f) {T : ℕ}
    (hT : Q.weierstrassNongap T < Fintype.card ι)
    (hsurj : Function.Surjective
      (nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace T))
    (hfib : ∃ ρ : ℕ, ∀ y : Fin T → k,
      (Finset.univ.filter fun i : ι ↦
        nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace T i = y).card = ρ)
    {j : ℕ} (hjT : j ≤ T) :
    (∀ s : ℕ, 1 ≤ s → s ≤ j →
      zeroRowEntry Q P hC.degree_eval hC.ne_point j s = Fintype.card ι / (Fintype.card k) ^ s) ∧
      zeroRowEntry Q P hC.degree_eval hC.ne_point j (j + 1) = 0 := by
  have hAJ := hC.isAJGorenstein
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    lt_of_le_of_lt ((Q.weierstrassNongap_le_weierstrassNongap_iff hC.isFunctionField).mpr hjT) hT
  refine ⟨fun s _ hsj ↦ ?_, zeroRowEntry_diag_eq_zero hAJ hj_lt⟩
  obtain ⟨ρ, hρ⟩ := hfib
  let φT := nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace T
  let φj := nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace j
  let π : (Fin T → k) → (Fin j → k) := fun y l ↦ y ⟨l.1, Nat.lt_of_lt_of_le l.2 hjT⟩
  have hcomp : φj = π ∘ φT := rfl
  have hπ_surj : Function.Surjective π := fun z ↦
    ⟨fun m ↦ if hm : m.1 < j then z ⟨m.1, hm⟩ else 0, funext fun l ↦ by simp [π, l.2]⟩
  have hφj_fib : ∀ z : Fin j → k,
      (Finset.univ.filter fun i : ι ↦ φj i = z).card = ρ * (Fintype.card k) ^ (T - j) := fun z ↦ by
    let Yz := Finset.univ.filter fun y : Fin T → k ↦ π y = z
    let Iz := Finset.univ.filter fun i : ι ↦ φj i = z
    rw [Finset.card_eq_sum_card_fiberwise (s := Iz) (t := Yz) (f := φT) fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩]
    have hterm : ∀ y ∈ Yz, (Iz.filter fun i ↦ φT i = y).card = ρ := fun y hy ↦ by
      have heq : (Iz.filter fun i ↦ φT i = y) = Finset.univ.filter fun i ↦ φT i = y := by
        ext i; simp only [Iz, Finset.mem_filter, Finset.mem_univ, true_and, hcomp,
          Function.comp_apply]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩⟩
      rw [heq, hρ y]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_finPiRestrict_fiber hjT z, mul_comm]
  let gj : Fin j → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j)) := fun l ↦
    ⟨f (l.1 + 1), mem_riemannRochSpace_weierstrassNongap_of_le hC.isFunctionField Q
      (Nat.succ_le_of_lt l.2) (hf.mem_riemannRochSpace (l.1 + 1))⟩
  have hcoord : φj = coordMap Q P hAJ.degree_eval hAJ.ne_point gj :=
    nestedCoordMap_eq_coordMap hC.isFunctionField Q P hC.degree_eval hC.ne_point f
      hf.mem_riemannRochSpace j
  obtain ⟨hcard_ι, hM⟩ := zeroRowEntry_eq_mul_pow_of_surjective_coordMap hAJ hj_lt gj
    (hcoord ▸ hcomp ▸ hπ_surj.comp hsurj) (ρ * (Fintype.card k) ^ (T - j))
    (fun z ↦ by simpa only [← hcoord] using hφj_fib z) hsj
  have hpow_T : ρ * (Fintype.card k) ^ (T - j) * (Fintype.card k) ^ j =
      (ρ * (Fintype.card k) ^ (T - s)) * (Fintype.card k) ^ s := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjT, mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hsj.trans hjT)]
  have hpow_j : ρ * (Fintype.card k) ^ (T - j) * (Fintype.card k) ^ (j - s) =
      ρ * (Fintype.card k) ^ (T - s) := by
    rw [mul_assoc, ← pow_add, show T - j + (j - s) = T - s by omega]
  rw [hM, hpow_j, hcard_ι, hpow_T, Nat.mul_div_cancel _ (pow_pos Fintype.card_pos s)]

/-- **Cartesian grade at least one**: on any Castle triple `(F / k, Q, P)` and nested basis
sequence `f`, `f 1` is a Castle function at `Q` and `φ_1 : ι → (Fin 1 → k)` is surjective with
uniform fibers of size `λ_1`. -/
theorem castle_cartesian_grade_one [DecidableEq k] (hC : IsCastleTriple k F Q P) {f : ℕ → F}
    (hf : IsNestedBasisSequence hC.isFunctionField Q (Fintype.card ι) f) :
    IsCastleFunction Q (f 1) ∧
      Function.Surjective
        (nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace 1) ∧
      ∀ y : Fin 1 → k,
        (Finset.univ.filter fun i : ι ↦
          nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace 1 i = y).card =
          Q.weierstrassNongap 1 := by
  have hF := hC.isFunctionField
  have hl1_pos := hC.isCastleCurve.one_le_weierstrassNongap_one
  have hli := hf.linearIndependent hC.weierstrassNongap_one_lt_card
  have hf1_castle : IsCastleFunction Q (f 1) := by
    rw [isCastleFunction_iff_mem_riemannRochSpace hF]
    refine ⟨hf.mem_riemannRochSpace 1, fun hmem_low ↦ ?_⟩
    let D0 := onePointDivisor Q ((Q.weierstrassNongap 1 - 1 : ℕ) : ℤ)
    have _ := finiteDimensional_riemannRochSpace hF D0
    have hdim0 : Module.finrank k (riemannRochSpace D0) = 1 := by
      rw [← Divisor.dim_def]; dsimp only [D0]; rw [onePointDivisor_def]
      exact Q.dim_eq_of_lt_weierstrassNongap hF hC.degree_point (j := 0)
        (by rw [Q.weierstrassNongap_zero]; exact Nat.zero_le _)
        (by simpa only [zero_add] using Nat.sub_lt hl1_pos Nat.zero_lt_one)
    let v : Fin 2 → riemannRochSpace D0 :=
      Fin.cons ⟨1, one_mem_riemannRochSpace_onePointDivisor Q (Nat.cast_nonneg _)⟩
        (fun _ ↦ ⟨f 1, hmem_low⟩)
    have hle_rr : riemannRochSpace D0 ≤
        riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap 1)) :=
      riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg Q)
        (by omega : ((Q.weierstrassNongap 1 - 1 : ℕ) : ℤ) ≤ Q.weierstrassNongap 1))
    have hv_li : LinearIndependent k v := by
      refine LinearIndependent.of_comp (Submodule.inclusion hle_rr) ?_
      have heq : (Submodule.inclusion hle_rr ∘ v) = fun l : Fin 2 ↦
          (⟨f l.1, mem_riemannRochSpace_weierstrassNongap_of_le hF Q
            (Nat.lt_succ_iff.mp l.2) (hf.mem_riemannRochSpace l.1)⟩ :
            riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap 1))) := by
        ext l : 2; refine Fin.cases hf.zero_eq.symm (fun r ↦ ?_) l
        rw [Subsingleton.elim r 0]; rfl
      rwa [heq]
    have hcard_le := hv_li.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim0] at hcard_le; omega
  let hx_int : ∀ i : ι, f 1 ∈ (P i).integers := fun i ↦
    hf1_castle.mem_integers_of_ne (hC.ne_point i)
  have hfib := castleFiber_card_and_isFullExtremizer hC hf1_castle hx_int
  have hcard_y : ∀ y : Fin 1 → k,
      (Finset.univ.filter fun i : ι ↦
        nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace 1 i = y).card =
        Q.weierstrassNongap 1 := fun y ↦ by
    have hset_eq : (Finset.univ.filter fun i : ι ↦
        nestedCoordMap Q P hC.degree_eval hC.ne_point f hf.mem_riemannRochSpace 1 i = y) =
        castleFiber P hC.degree_eval (f 1) hx_int (y 0) := by
      ext i; rw [Finset.mem_filter, mem_castleFiber_iff]; simp only [Finset.mem_univ, true_and]
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have hi0 := congrFun hi 0
        rwa [nestedCoordMap_apply, onePointEvalLinearMap_apply] at hi0
      · ext l; rw [Subsingleton.elim l 0, nestedCoordMap_apply, onePointEvalLinearMap_apply]
        exact hi
    rw [hset_eq, (hfib (y 0)).1]
  refine ⟨hf1_castle, fun y ↦ ?_, hcard_y⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcard_y y]; omega)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- **Point-separation propagation on Castle curves**: if `φ_{j_0}` (`1 ≤ j_0`) separates `ι`,
then `M_{j, j} = 1` for every `j ≥ j_0` with `λ_j < |ι|`. -/
theorem castle_zeroRowEntry_diag_eq_one_of_separatesPoints (hC : IsCastleTriple k F Q P)
    {f : ℕ → F} {hf : ∀ m : ℕ, f m ∈ riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap m))}
    {j₀ j : ℕ} (hj₀ : 1 ≤ j₀)
    (hsep : SeparatesPoints (nestedCoordMap Q P hC.degree_eval hC.ne_point f hf j₀))
    (hj₀j : j₀ ≤ j) (hj : Q.weierstrassNongap j < Fintype.card ι) :
    zeroRowEntry Q P hC.degree_eval hC.ne_point j j = 1 := by
  have hAJ := hC.isAJGorenstein
  have hj₀_lt : Q.weierstrassNongap j₀ < Fintype.card ι :=
    lt_of_le_of_lt ((Q.weierstrassNongap_le_weierstrassNongap_iff hC.isFunctionField).mpr hj₀j) hj
  let g₀ : Fin j₀ → riemannRochSpace (onePointDivisor Q (Q.weierstrassNongap j₀)) := fun l ↦
    ⟨f (l.1 + 1), mem_riemannRochSpace_weierstrassNongap_of_le hC.isFunctionField Q
      (Nat.succ_le_of_lt l.2) (hf (l.1 + 1))⟩
  have hsep_coord : SeparatesPoints (coordMap Q P hAJ.degree_eval hAJ.ne_point g₀) := by
    rwa [← nestedCoordMap_eq_coordMap hC.isFunctionField Q P hC.degree_eval hC.ne_point f hf j₀]
  have hM₀ := zeroRowEntry_sub_diag_eq_one_of_separatesPoints hAJ hj₀_lt hj₀ g₀ hsep_coord
  simpa [diagZeroEntry_def] using diagZeroEntry_eq_of_eq_succ hAJ (d := 0) (J := j₀) (j := j) hj₀
    (by simpa [diagZeroEntry_def] using hM₀) hj₀j hj

end CartesianTowers

/-! ### 4. Gonality bounds for Castle curves -/

section CastleGonality

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F] {Q : Place k F}

/-- **Two-sided gonality estimate for Castle curves**: on any Castle curve `(F / k, Q)` over `k`,
`(|k| λ_1 + 1) / (|k| + 1) ≤ γ(F / k)` (in `ℝ`, via `Nat.ceil`, and in integer ceiling division)
and `γ(F / k) ≤ λ_1`. -/
theorem castle_gonality (hC : IsCastleCurve k F Q) :
    (((Fintype.card k * Q.weierstrassNongap 1 + 1 : ℕ) : ℝ) / (Fintype.card k + 1 : ℝ) ≤
        (gonality k F : ℝ)) ∧
      Nat.ceil (((Fintype.card k * Q.weierstrassNongap 1 + 1 : ℕ) : ℝ) /
          (Fintype.card k + 1 : ℝ)) ≤ gonality k F ∧
      (Fintype.card k * Q.weierstrassNongap 1 + Fintype.card k + 1) / (Fintype.card k + 1) ≤
        gonality k F ∧
      gonality k F ≤ Q.weierstrassNongap 1 := by
  have hmul : Fintype.card k * Q.weierstrassNongap 1 + 1 ≤
      (Fintype.card k + 1) * gonality k F := by
    have hbound := natCard_place_degree_eq_one_le_card_add_one_mul_gonality hC.isFunctionField
    rwa [hC.natCard_degree_eq_one, Nat.card_eq_fintype_card] at hbound
  have hgon_le : gonality k F ≤ Q.weierstrassNongap 1 := by
    rw [← higherGonality_one hC.isFunctionField hC.isIntegrallyClosedIn]
    exact higherGonality_one_le_of_isPoleNumber hC.isFunctionField hC.degree_point
      hC.one_le_weierstrassNongap_one
      (Q.mem_weierstrassSemigroup_iff.mp (Q.weierstrassNongap_mem hC.isFunctionField 1))
  have hq_pos : (0 : ℝ) < (Fintype.card k + 1 : ℝ) := by positivity
  have hreal : ((Fintype.card k * Q.weierstrassNongap 1 + 1 : ℕ) : ℝ) /
      (Fintype.card k + 1 : ℝ) ≤ (gonality k F : ℝ) := by
    have hmulR : ((Fintype.card k * Q.weierstrassNongap 1 + 1 : ℕ) : ℝ) ≤
        (((Fintype.card k + 1) * gonality k F : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    push_cast at hmulR ⊢; rw [div_le_iff₀ hq_pos]; linarith
  have hdiv : (Fintype.card k * Q.weierstrassNongap 1 + Fintype.card k + 1) /
      (Fintype.card k + 1) ≤ gonality k F := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos _)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; omega
  exact ⟨hreal, Nat.ceil_le.mpr hreal, hdiv, hgon_le⟩

/-- On a Castle curve `(F / k, Q)`, whenever `λ_1 ≤ |k| + 1`, the gonality equals `λ_1`. -/
theorem castle_gonality_eq_of_le (hC : IsCastleCurve k F Q)
    (hle : Q.weierstrassNongap 1 ≤ Fintype.card k + 1) :
    gonality k F = Q.weierstrassNongap 1 := by
  have hmul := natCard_place_degree_eq_one_le_card_add_one_mul_gonality hC.isFunctionField
  rw [hC.natCard_degree_eq_one, Nat.card_eq_fintype_card] at hmul
  have hgon_le := (castle_gonality hC).2.2.2
  have hl1 := hC.one_le_weierstrassNongap_one
  by_contra hne
  have hprod : (Fintype.card k + 1) * gonality k F ≤
      (Fintype.card k + 1) * (Q.weierstrassNongap 1 - 1) := Nat.mul_le_mul_left _ (by omega)
  zify [hl1] at hprod hmul hle; nlinarith

end CastleGonality

/-! ### 5. Concrete Hermitian Castle curve witness over `GaloisField 2 2` -/

section HermitianWitness

/-- Scoped `Fintype` instance on `GaloisField 2 2` (`GF(4)`). -/
noncomputable scoped instance instFintypeGaloisFieldTwoTwo : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

private lemma card_galoisField_two_two : Fintype.card (GaloisField 2 2) = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; decide

/-- Polynomial `X ^ 3` over `GaloisField 2 2` defining the Hermitian curve `y ^ 2 - y = x ^ 3`. -/
noncomputable def hermitianPolyGF4 : (GaloisField 2 2)[X] := Polynomial.X ^ 3
/-- Definitional formula for `hermitianPolyGF4`. -/
theorem hermitianPolyGF4_def : hermitianPolyGF4 = (Polynomial.X ^ 3 : (GaloisField 2 2)[X]) := rfl

private lemma natDegree_hermitianPolyGF4 : hermitianPolyGF4.natDegree = 3 := by
  rw [hermitianPolyGF4_def, Polynomial.natDegree_X_pow]

/-- The degree `3` of `hermitianPolyGF4` is not divisible by the characteristic `2`. -/
scoped instance instFactNotDvdHermitianPolyGF4 : Fact (¬ 2 ∣ hermitianPolyGF4.natDegree) :=
  ⟨by rw [natDegree_hermitianPolyGF4]; decide⟩

/-- The function field of the Hermitian curve `y ^ 2 - y = x ^ 3` over `GaloisField 2 2`. -/
abbrev HermitianGF4 : Type :=
  ArtinSchreierPoly.FunctionField (GaloisField 2 2) 2 hermitianPolyGF4

/-- The unique rational place at infinity `P_∞` of `HermitianGF4`. -/
noncomputable def hermitianInftyGF4 : Place (GaloisField 2 2) HermitianGF4 :=
  ArtinSchreierPoly.inftyPlace (GaloisField 2 2) 2 hermitianPolyGF4
/-- Definitional formula for `hermitianInftyGF4`. -/
theorem hermitianInftyGF4_def :
    hermitianInftyGF4 = ArtinSchreierPoly.inftyPlace (GaloisField 2 2) 2 hermitianPolyGF4 := rfl

/-- `HermitianGF4` has genus `1` over `GaloisField 2 2`. -/
theorem genus_hermitianGF4 : genus (GaloisField 2 2) HermitianGF4 = 1 := by
  rw [ArtinSchreierPoly.genus_eq, natDegree_hermitianPolyGF4]

/-- The place at infinity `hermitianInftyGF4` has degree `1`. -/
theorem degree_hermitianInftyGF4 : hermitianInftyGF4.degree = 1 :=
  ArtinSchreierPoly.degree_inftyPlace (GaloisField 2 2) 2 hermitianPolyGF4

/-- The Hermitian curve `y ^ 2 - y = x ^ 3` over `GaloisField 2 2` has `9` rational places. -/
theorem natCard_degree_one_places_hermitianGF4 :
    Nat.card {R : Place (GaloisField 2 2) HermitianGF4 // R.degree = 1} = 9 := by
  classical
  rw [ArtinSchreierPoly.natCard_degree_one_places hermitianPolyGF4]
  have htr_zero : ∀ a : GaloisField 2 2,
      Algebra.trace (ZMod 2) (GaloisField 2 2) (hermitianPolyGF4.eval a) = 0 := fun a ↦ by
    rw [hermitianPolyGF4_def, Polynomial.eval_pow, Polynomial.eval_X]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have ha3 : a ^ 3 = 1 := by
        simpa [card_galoisField_two_two] using FiniteField.pow_card_sub_one_eq_one a ha0
      rw [ha3, show (1 : GaloisField 2 2) = algebraMap (ZMod 2) (GaloisField 2 2) 1 from
        (map_one _).symm, Algebra.trace_algebraMap, GaloisField.finrank 2 (by decide : 2 ≠ 0)]
      decide
  have hfilt : (Finset.univ.filter fun a : GaloisField 2 2 ↦
      Algebra.trace (ZMod 2) (GaloisField 2 2) (hermitianPolyGF4.eval a) = 0) = Finset.univ := by
    ext a; simp [htr_zero a]
  rw [hfilt, Finset.card_univ, card_galoisField_two_two]

/-- At `hermitianInftyGF4`, the first positive Weierstrass nongap is `2`. -/
theorem weierstrassNongap_one_hermitianInftyGF4 :
    hermitianInftyGF4.weierstrassNongap 1 = 2 := by
  have h := hermitianInftyGF4.weierstrassNongap_eq_genus_add
    (ArtinSchreierPoly.isFunctionField (GaloisField 2 2) 2 hermitianPolyGF4)
    degree_hermitianInftyGF4 (j := 1) (by rw [genus_hermitianGF4])
  rwa [genus_hermitianGF4] at h

/-- `HermitianGF4` pointed at `hermitianInftyGF4` is a Castle curve over `GaloisField 2 2`. -/
theorem isCastleCurve_hermitianGF4 :
    IsCastleCurve (GaloisField 2 2) HermitianGF4 hermitianInftyGF4 := by
  refine ⟨ArtinSchreierPoly.isFunctionField (GaloisField 2 2) 2 hermitianPolyGF4,
    by rw [genus_hermitianGF4], degree_hermitianInftyGF4,
    Place.isSymmetricNumerical_weierstrassSemigroup_artinSchreierPoly 2 hermitianPolyGF4, ?_⟩
  rw [natCard_degree_one_places_hermitianGF4, card_galoisField_two_two,
    weierstrassNongap_one_hermitianInftyGF4]

/-- Canonical `Fin 8`-indexed evaluation family of the `8` affine rational places of
`HermitianGF4`. -/
noncomputable def hermitianEvalPlaceGF4 : Fin 8 → Place (GaloisField 2 2) HermitianGF4 :=
  fun i ↦ isCastleCurve_hermitianGF4.finEvalPlace
    (Fin.cast (by rw [card_galoisField_two_two, weierstrassNongap_one_hermitianInftyGF4]) i)
/-- Definitional formula for `hermitianEvalPlaceGF4`. -/
theorem hermitianEvalPlaceGF4_def :
    hermitianEvalPlaceGF4 = fun i ↦ isCastleCurve_hermitianGF4.finEvalPlace
      (Fin.cast (by rw [card_galoisField_two_two, weierstrassNongap_one_hermitianInftyGF4]) i) :=
  rfl

/-- `(HermitianGF4, hermitianInftyGF4, hermitianEvalPlaceGF4)` is a Castle triple of length `8`. -/
theorem isCastleTriple_hermitianGF4 :
    IsCastleTriple (GaloisField 2 2) HermitianGF4 hermitianInftyGF4 hermitianEvalPlaceGF4 := by
  have hcast : Fintype.card (GaloisField 2 2) * hermitianInftyGF4.weierstrassNongap 1 = 8 := by
    rw [card_galoisField_two_two, weierstrassNongap_one_hermitianInftyGF4]
  have hbase := isCastleCurve_hermitianGF4.isCastleTriple_finEvalPlace
  refine ⟨isCastleCurve_hermitianGF4,
    hbase.injective_eval.comp (Fin.castOrderIso hcast.symm).injective,
    fun i ↦ hbase.degree_eval _, fun i ↦ hbase.ne_point _, ?_⟩
  rw [← hbase.range_eq]; ext R; simp only [hermitianEvalPlaceGF4_def, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.cast hcast j, by simpa using hj⟩⟩

/-- `(HermitianGF4, hermitianInftyGF4, hermitianEvalPlaceGF4)` is an AJ-Gorenstein triple. -/
theorem isAJGorenstein_hermitianGF4 :
    IsAJGorenstein (GaloisField 2 2) HermitianGF4 hermitianInftyGF4 hermitianEvalPlaceGF4 :=
  isCastleTriple_hermitianGF4.isAJGorenstein

/-- The Hermitian curve `HermitianGF4` over `GaloisField 2 2` has gonality `2`. -/
theorem gonality_hermitianGF4 : gonality (GaloisField 2 2) HermitianGF4 = 2 := by
  rw [castle_gonality_eq_of_le isCastleCurve_hermitianGF4
    (by rw [weierstrassNongap_one_hermitianInftyGF4, card_galoisField_two_two]; decide),
    weierstrassNongap_one_hermitianInftyGF4]

/-- Bundled intended-domain non-vacuity witness on the Hermitian curve `y ^ 2 - y = x ^ 3` over
`GaloisField 2 2`: `|GF(4)| = 4`, Castle curve, Castle triple of length `8` (both on `Fin 8` and
on `CastleEvalIndex`), AJ-Gorenstein triple, `5 * genus < 8`, `λ_1 ≤ |k| + 1`, and `γ = 2`. -/
theorem hermitianGF4_castle_witness :
    Fintype.card (GaloisField 2 2) = 4 ∧
      IsCastleCurve (GaloisField 2 2) HermitianGF4 hermitianInftyGF4 ∧
      IsCastleTriple (GaloisField 2 2) HermitianGF4 hermitianInftyGF4 hermitianEvalPlaceGF4 ∧
      IsAJGorenstein (GaloisField 2 2) HermitianGF4 hermitianInftyGF4 hermitianEvalPlaceGF4 ∧
      Fintype.card (Fin 8) = 8 ∧
      @Fintype.card (CastleEvalIndex (GaloisField 2 2) HermitianGF4 hermitianInftyGF4)
        isCastleCurve_hermitianGF4.fintypeEvalSubtype = 8 ∧
      5 * genus (GaloisField 2 2) HermitianGF4 < 8 ∧
      hermitianInftyGF4.weierstrassNongap 1 ≤ Fintype.card (GaloisField 2 2) + 1 ∧
      gonality (GaloisField 2 2) HermitianGF4 = 2 := by
  let _ := isCastleCurve_hermitianGF4.fintypeEvalSubtype
  refine ⟨card_galoisField_two_two, isCastleCurve_hermitianGF4, isCastleTriple_hermitianGF4,
    isAJGorenstein_hermitianGF4, Fintype.card_fin 8, ?_, ?_, ?_, gonality_hermitianGF4⟩
  · rw [isCastleCurve_hermitianGF4.isCastleTriple_subtype.card_eq, card_galoisField_two_two,
      weierstrassNongap_one_hermitianInftyGF4]
  · rw [genus_hermitianGF4]; decide
  · rw [weierstrassNongap_one_hermitianInftyGF4, card_galoisField_two_two]; decide

end HermitianWitness

end Papers.arxiv_2608_29508

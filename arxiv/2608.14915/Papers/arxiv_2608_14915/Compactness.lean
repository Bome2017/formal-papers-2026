module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14915.Distances
public import Papers.arxiv_2608_14915.PresentationCones
public import Papers.arxiv_2608_14915.ResolutionLipschitz

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Compactness of Bounded Betti Subsets of Tame Persistence Functors

Sections 10.5–10.8 (lines 2198–2276) of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`)
formalized under standard Lean axioms: bounded Betti subsets $\mathcal{T}(D, n, m)$ of isomorphism
classes of tame functors, the resolution-cokernel parametrization $\Psi$ over compact presentation
slices $\mathcal{S}_{P, D}$, compactness of $\mathcal{T}(D, n, m)$ for finite fields and continuous
contours (plus closedness, completeness, and total boundedness when unital), closed lower Betti
strata and open exact-Betti strata, and the one-dimensional examples on non-closedness for
non-unital contours and compact curves not of the form $\mathcal{T}(D, n, m)$.

## Main declarations

- `Persistence.tameBoundedSet`, `Persistence.mem_tameBoundedSet_iff`,
  `Persistence.mk_mem_tameBoundedSet_iff`, `Persistence.zero_mem_tameBoundedSet`,
  `Persistence.tameBoundedSet_nonempty`, `Persistence.tameBoundedSet_zero_zero`,
  `Persistence.tameBoundedSet_empty`, `Persistence.tameBoundedSet_mono`.
- `Persistence.cokerResIsoMap`, `Persistence.presentationSliceIn`,
  `Persistence.sigmaCokerResIsoMap`, `Persistence.sigmaPresentationSliceIn`,
  `Persistence.edist_cokerResIsoMap_le`, `Persistence.isCompact_presentationSliceIn`,
  `Persistence.isCompact_sigmaPresentationSliceIn`, `Persistence.cokerResIsoMap_mem_tameBoundedSet`,
  `Persistence.tameBoundedSet_eq_biUnion_image_sigmaCokerResIsoMap`.
- `Persistence.isCompact_tameBoundedSet`, `Persistence.isCompact_tameBoundedSet_of_isSimpleNorm`,
  `Persistence.isClosed_tameBoundedSet`, `Persistence.isComplete_tameBoundedSet`,
  `Persistence.totallyBounded_tameBoundedSet`,
  `Persistence.isCompact_isComplete_totallyBounded_tameBoundedSet`.
- `Persistence.isClosed_subtype_tameBoundedSet_pred_left`,
  `Persistence.isClosed_subtype_tameBoundedSet_pred_right`,
  `Persistence.isOpen_subtype_not_mem_tameBoundedSet_pred_left`,
  `Persistence.isOpen_subtype_not_mem_tameBoundedSet_pred_union`,
  `Persistence.mem_tameBoundedSet_diff_union_iff`.
- `Persistence.shiftedStandardContour`, `Persistence.not_isUnital_shiftedStandardContour`,
  `Persistence.tameIsoDist_shiftedStandardContour_half_threeQuarters`,
  `Persistence.tameBoundedSet_Icc_one_zero`,
  `Persistence.not_isClosed_tameBoundedSet_shiftedStandardContour`,
  `Persistence.not_isClosed_image_tameFreeOne_shiftedStandardContour`.
- `Persistence.diagFreeTwoMap`, `Persistence.tameIsoDist_standard_diagFreeTwoMap`,
  `Persistence.isometry_diagFreeTwoMap`, `Persistence.isCompact_image_diagFreeTwoMap_Icc`,
  `Persistence.not_exists_tameBoundedSet_eq_image_diagFreeTwoMap`.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - Lines 2199–2209: `Persistence.tameBoundedSet`, `Persistence.mem_tameBoundedSet_iff`.
  - `\label{sadfhfggjh}` (Section 10.5, lines 2213–2248): `Persistence.sigmaCokerResIsoMap`,
    `Persistence.tameBoundedSet_eq_biUnion_image_sigmaCokerResIsoMap`,
    `Persistence.isCompact_tameBoundedSet`,
    `Persistence.isCompact_isComplete_totallyBounded_tameBoundedSet`.
  - Section 10.6 (lines 2250–2252): `Persistence.isClosed_subtype_tameBoundedSet_pred_left`,
    `Persistence.isClosed_subtype_tameBoundedSet_pred_right`,
    `Persistence.isOpen_subtype_not_mem_tameBoundedSet_pred_union`,
    `Persistence.mem_tameBoundedSet_diff_union_iff`.
  - Section 10.7 (lines 2257–2270): `Persistence.shiftedStandardContour`,
    `Persistence.tameBoundedSet_Icc_one_zero`,
    `Persistence.not_isClosed_tameBoundedSet_shiftedStandardContour`.
  - Section 10.8 (lines 2271–2276): `Persistence.diagFreeTwoMap`,
    `Persistence.isometry_diagFreeTwoMap`,
    `Persistence.not_exists_tameBoundedSet_eq_image_diagFreeTwoMap`.

## Formalization Notes

* Line 2239 (`\label{sadfhfggjh}` proof, `arXiv:2608.14915v1`) writes
  $\mathcal{T}(D, n, m) = \Psi(\coprod_{n \times m \text{ matrices } P} \mathcal{S}_{P, D})$ at a
  single matrix size $n \times m$. Because $\mathcal{S}_P \subseteq ([0, \infty)^\ell)^m \times
  ([0, \infty)^\ell)^n$ consists of finite parameter tuples, padding a smaller resolution need not
  exist when $n > m$: for $(n, m) = (2, 1)$ in dimension $\ell = 1$ with $D = [0, 1]$,
  $[0] \in \mathcal{T}(D, 2, 1)$ lies outside $\Psi(\coprod_{2 \times 1} \mathcal{S}_{P, D})$
  (`zero_mem_tameBoundedSet_not_mem_image_sigmaCokerResIsoMap`). Taking the finite union over
  $0 \le n' \le n$ and $0 \le m' \le m$ gives the exact decomposition
  (`tameBoundedSet_eq_biUnion_image_sigmaCokerResIsoMap`), and compactness, completeness, and total
  boundedness hold for all $n, m \in \mathbb{N}$ (`isCompact_tameBoundedSet`,
  `isCompact_isComplete_totallyBounded_tameBoundedSet`).
* Line 2251 (Section 10.6, `arXiv:2608.14915v1`) writes $\mathcal{T}(D, m, n - 1)$ with transposed
  indices in place of $\mathcal{T}(D, n, m - 1)$ (as written in the next sentence); for $\ell = 1$,
  $D = \{0\}$, $n = 1$, and $m = 2$, $[K(0, -)^{\oplus 2}] \in \mathcal{T}(D, m, n - 1) \setminus
  \mathcal{T}(D, n, m)$ (`not_tameBoundedSet_swap_subset`), whereas $\mathcal{T}(D, n - 1, m)$ and
  $\mathcal{T}(D, n, m - 1)$ are closed subsets of $\mathcal{T}(D, n, m)$
  (`isClosed_subtype_tameBoundedSet_pred_left`, `isClosed_subtype_tameBoundedSet_pred_right`).
* Line 2269 (Section 10.7, `arXiv:2608.14915v1`) describes $\mathcal{T}([0, 0.5], 1, 0)$ as
  coinciding with $\{[K(v, -)] \mid v \in [0, 0.5]\}$, omitting the zero functor class $[0]$
  (`zero_mem_tameBoundedSet_diff_image_tameFreeOne`, `tameBoundedSet_Icc_one_zero`,
  `tameBoundedSet_Icc_one_zero_diff_zero_zero`); both sets are compact, omit $[K(0.75, -)]$, and
  fail to be closed (`not_isClosed_tameBoundedSet_shiftedStandardContour`,
  `not_isClosed_image_tameFreeOne_shiftedStandardContour`).
-/

@[expose] public section
open scoped NNReal ENNReal Topology
noncomputable section

namespace Papers.arxiv_2608_14915.Persistence

open CategoryTheory CategoryTheory.Limits ZeroObject
universe u

section Helpers
private lemma totalBetti0_eq_sum {K : Type u} [Field K] {ℓ : ℕ} (X : TameFunctor K ℓ) :
    totalBetti0 X = (betti0 X).sum fun _ k ↦ k := rfl
private lemma totalBetti1_eq_sum {K : Type u} [Field K] {ℓ : ℕ} (X : TameFunctor K ℓ) :
    totalBetti1 X = (betti1 X).sum fun _ k ↦ k := rfl
private lemma diagramOfTuple_eq_sum {ℓ m : ℕ} (v : ParamTuple ℓ m) :
    diagramOfTuple ℓ v = ∑ j : Fin m, Finsupp.single (v j) 1 := rfl
private lemma betti0_zero (K : Type u) [Field K] (ℓ : ℕ) : betti0 (0 : TameFunctor K ℓ) = 0 := by
  rw [(betti_eq_of_iso ((isZero_zero _).iso isZero_tameFreeOne_top)).1, betti0_tameFreeOne_top]
private lemma betti1_zero (K : Type u) [Field K] (ℓ : ℕ) : betti1 (0 : TameFunctor K ℓ) = 0 := by
  rw [(betti_eq_of_iso ((isZero_zero _).iso isZero_tameFreeOne_top)).2, betti1_tameFreeOne_top]
private lemma totalBetti0_zero (K : Type u) [Field K] (ℓ : ℕ) :
    totalBetti0 (0 : TameFunctor K ℓ) = 0 := by rw [totalBetti0_eq_sum, betti0_zero]; simp
private lemma totalBetti1_zero (K : Type u) [Field K] (ℓ : ℕ) :
    totalBetti1 (0 : TameFunctor K ℓ) = 0 := by rw [totalBetti1_eq_sum, betti1_zero]; simp
end Helpers

/-! ### Bounded Betti subsets $\mathcal{T}(D, n, m)$ -/

/-- Subset $\mathcal{T}(D, n, m)$ of isomorphism classes of tame functors on $[0, \infty)^\ell$
over $K$ whose Betti diagrams are supported in $D$ and satisfy $\sum \beta_0 \le n$ and
$\sum \beta_1 \le m$. -/
def tameBoundedSet (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ)) (n m : ℕ) :
    Set (TameIsoClass K ℓ) :=
  {q : TameIsoClass K ℓ | (↑(q.betti0.support) : Set (ParamPoset ℓ)) ⊆ D ∧
    (↑(q.betti1.support) : Set (ParamPoset ℓ)) ⊆ D ∧ q.totalBetti0 ≤ n ∧ q.totalBetti1 ≤ m}

lemma tameBoundedSet_def (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ)) (n m : ℕ) :
    tameBoundedSet K D n m =
      {q : TameIsoClass K ℓ | (↑(q.betti0.support) : Set (ParamPoset ℓ)) ⊆ D ∧
        (↑(q.betti1.support) : Set (ParamPoset ℓ)) ⊆ D ∧
        q.totalBetti0 ≤ n ∧ q.totalBetti1 ≤ m} := rfl

@[simp, grind =] theorem mem_tameBoundedSet_iff {K : Type u} [Field K] {ℓ : ℕ}
    {D : Set (ParamPoset ℓ)} {n m : ℕ} {q : TameIsoClass K ℓ} :
    q ∈ tameBoundedSet K D n m ↔ (↑(q.betti0.support) : Set (ParamPoset ℓ)) ⊆ D ∧
      (↑(q.betti1.support) : Set (ParamPoset ℓ)) ⊆ D ∧
      q.totalBetti0 ≤ n ∧ q.totalBetti1 ≤ m := Iff.rfl

@[grind =] theorem mk_mem_tameBoundedSet_iff {K : Type u} [Field K] {ℓ : ℕ}
    {D : Set (ParamPoset ℓ)} {n m : ℕ} {X : TameFunctor K ℓ} :
    TameIsoClass.mk X ∈ tameBoundedSet K D n m ↔
      (↑(betti0 X).support : Set (ParamPoset ℓ)) ⊆ D ∧
        (↑(betti1 X).support : Set (ParamPoset ℓ)) ⊆ D ∧
        totalBetti0 X ≤ n ∧ totalBetti1 X ≤ m := Iff.rfl

/-- The zero functor class belongs to `tameBoundedSet K D n m` for all `D`, `n`, and `m`. -/
theorem zero_mem_tameBoundedSet (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ))
    (n m : ℕ) : TameIsoClass.mk (0 : TameFunctor K ℓ) ∈ tameBoundedSet K D n m := by
  rw [mk_mem_tameBoundedSet_iff, betti0_zero, betti1_zero, totalBetti0_zero, totalBetti1_zero]; simp

/-- Every bounded Betti set `tameBoundedSet K D n m` is nonempty. -/
theorem tameBoundedSet_nonempty (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ))
    (n m : ℕ) : (tameBoundedSet K D n m).Nonempty :=
  ⟨TameIsoClass.mk 0, zero_mem_tameBoundedSet K D n m⟩

/-- For `(n, m) = (0, 0)`, `tameBoundedSet K D 0 0` consists solely of the zero functor class. -/
@[simp] theorem tameBoundedSet_zero_zero (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ)) :
    tameBoundedSet K D 0 0 = {TameIsoClass.mk (0 : TameFunctor K ℓ)} := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_)
    (Set.singleton_subset_iff.mpr (zero_mem_tameBoundedSet K D 0 0))
  induction q using TameIsoClass.ind with | _ X =>
    exact Set.mem_singleton_iff.mpr (TameIsoClass.mk_eq_of_iso
      ((totalBetti0_eq_zero_iff_isZero X).mp (Nat.eq_zero_of_le_zero hq.2.2.1)).isoZero)

/-- Over `∅`, `tameBoundedSet K ∅ n m` consists solely of the zero functor class. -/
@[simp] theorem tameBoundedSet_empty (K : Type u) [Field K] {ℓ : ℕ} (n m : ℕ) :
    tameBoundedSet K (∅ : Set (ParamPoset ℓ)) n m = {TameIsoClass.mk (0 : TameFunctor K ℓ)} := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_)
    (Set.singleton_subset_iff.mpr (zero_mem_tameBoundedSet K ∅ n m))
  induction q using TameIsoClass.ind with | _ X =>
    have hb0 : betti0 X = 0 :=
      Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hq.1))
    have ht0 : totalBetti0 X = 0 := by rw [totalBetti0_eq_sum, hb0]; simp
    exact Set.mem_singleton_iff.mpr
      (TameIsoClass.mk_eq_of_iso ((totalBetti0_eq_zero_iff_isZero X).mp ht0).isoZero)

/-- Monotonicity of `tameBoundedSet` in the support set `D` and total Betti bounds `n`, `m`. -/
theorem tameBoundedSet_mono {K : Type u} [Field K] {ℓ : ℕ} {D₁ D₂ : Set (ParamPoset ℓ)}
    {n₁ n₂ m₁ m₂ : ℕ} (hD : D₁ ⊆ D₂) (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    tameBoundedSet K D₁ n₁ m₁ ⊆ tameBoundedSet K D₂ n₂ m₂ :=
  fun _ ⟨h₀, h₁, hb₀, hb₁⟩ ↦ ⟨h₀.trans hD, h₁.trans hD, hb₀.trans hn, hb₁.trans hm⟩

/-! ### Resolution-cokernel parametrization $\Psi$ and compactness of $\mathcal{T}(D, n, m)$ -/

/-- Map sending `p ∈ presentationCone ℓ P` to the isomorphism class of `cokerResMap K P p`. -/
def cokerResIsoMap (K : Type u) [Field K] {ℓ m n : ℕ} (P : Matrix (Fin n) (Fin m) K)
    (p : ↥(presentationCone ℓ P)) : TameIsoClass K ℓ := TameIsoClass.mk (cokerResMap K P p)
lemma cokerResIsoMap_def (K : Type u) [Field K] {ℓ m n : ℕ} (P : Matrix (Fin n) (Fin m) K)
    (p : ↥(presentationCone ℓ P)) : cokerResIsoMap K P p = TameIsoClass.mk (cokerResMap K P p) :=
  rfl

/-- Bounded slice `{p : ↥(presentationCone ℓ P) | p.1 ∈ presentationConeIn D P}` in
`↥(presentationCone ℓ P)`. -/
def presentationSliceIn {K : Type u} [Zero K] {ℓ m n : ℕ} (D : Set (ParamPoset ℓ))
    (P : Matrix (Fin n) (Fin m) K) : Set ↥(presentationCone ℓ P) :=
  {p | p.1 ∈ presentationConeIn D P}
lemma presentationSliceIn_def {K : Type u} [Zero K] {ℓ m n : ℕ} (D : Set (ParamPoset ℓ))
    (P : Matrix (Fin n) (Fin m) K) :
    presentationSliceIn D P = {p | p.1 ∈ presentationConeIn D P} := rfl
@[simp, grind =] lemma mem_presentationSliceIn_iff {K : Type u} [Zero K] {ℓ m n : ℕ}
    {D : Set (ParamPoset ℓ)} {P : Matrix (Fin n) (Fin m) K} {p : ↥(presentationCone ℓ P)} :
    p ∈ presentationSliceIn D P ↔ p.1 ∈ presentationConeIn D P := Iff.rfl

/-- Resolution-cokernel parametrization $\Psi$ on the dependent coproduct
`(P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)` over all `n × m` matrices `P`. -/
def sigmaCokerResIsoMap (K : Type u) [Field K] {ℓ m n : ℕ}
    (x : (P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)) : TameIsoClass K ℓ :=
  cokerResIsoMap K x.1 x.2
lemma sigmaCokerResIsoMap_def (K : Type u) [Field K] {ℓ m n : ℕ}
    (x : (P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)) :
    sigmaCokerResIsoMap K x = cokerResIsoMap K x.1 x.2 := rfl
@[simp] lemma sigmaCokerResIsoMap_mk (K : Type u) [Field K] {ℓ m n : ℕ}
    (P : Matrix (Fin n) (Fin m) K) (p : ↥(presentationCone ℓ P)) :
    sigmaCokerResIsoMap K ⟨P, p⟩ = cokerResIsoMap K P p := rfl

/-- Disjoint union $\coprod_P \mathcal{S}_{P, D}$ of the slices `presentationSliceIn D P` inside
`(P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)`. -/
def sigmaPresentationSliceIn {K : Type u} [Zero K] {ℓ m n : ℕ} (D : Set (ParamPoset ℓ)) :
    Set ((P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)) :=
  {x | x.2 ∈ presentationSliceIn D x.1}
lemma sigmaPresentationSliceIn_def {K : Type u} [Zero K] {ℓ m n : ℕ} (D : Set (ParamPoset ℓ)) :
    sigmaPresentationSliceIn (K := K) (m := m) (n := n) D =
      {x | x.2 ∈ presentationSliceIn D x.1} := rfl
@[simp, grind =] lemma mem_sigmaPresentationSliceIn_iff {K : Type u} [Zero K] {ℓ m n : ℕ}
    {D : Set (ParamPoset ℓ)} {x : (P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)} :
    x ∈ sigmaPresentationSliceIn D ↔ x.2 ∈ presentationSliceIn D x.1 := Iff.rfl

/-- `cokerResIsoMap K P` is `1`-Lipschitz from `(presentationCone ℓ P, c.pairTupleDist)` to
`(TameIsoClass K ℓ, tameIsoDist c)`. -/
theorem edist_cokerResIsoMap_le {K : Type u} [Field K] {ℓ m n : ℕ} (c : Contour ℓ)
    {P : Matrix (Fin n) (Fin m) K} (p q : ↥(presentationCone ℓ P)) :
    tameIsoDist c (cokerResIsoMap K P p) (cokerResIsoMap K P q) ≤ c.pairTupleDist p.1 q.1 :=
  dist_cokerResMap_le c p q

/-- `cokerResIsoMap K P` is continuous from `c.presentationConeTopology P` to
`tameIsoTopology K c` for every contour `c` and `n × m` matrix `P`. -/
theorem continuous_cokerResIsoMap_presentationConeTopology {K : Type u} [Field K] {ℓ m n : ℕ}
    (c : Contour ℓ) (P : Matrix (Fin n) (Fin m) K) :
    @Continuous ↥(presentationCone ℓ P) (TameIsoClass K ℓ)
      (c.presentationConeTopology P) (tameIsoTopology K c) (cokerResIsoMap K P) := by
  let _ := c.presentationConePseudoEMetricSpace P; let _ := tameIsoPseudoEMetricSpace K c
  refine LipschitzWith.continuous (K := 1) fun p q ↦ ?_
  simpa only [ENNReal.coe_one, one_mul, Contour.presentationConePseudoEMetricSpace_edist,
    tameIsoPseudoEMetricSpace_edist] using edist_cokerResIsoMap_le c p q

/-- If `c` is a continuous contour, then `cokerResIsoMap K P` is continuous from
`↥(presentationCone ℓ P)` with its standard subspace topology to `tameIsoTopology K c`. -/
theorem Contour.IsContinuous.continuous_cokerResIsoMap {K : Type u} [Field K] {ℓ m n : ℕ}
    {c : Contour ℓ} (hc : c.IsContinuous) (P : Matrix (Fin n) (Fin m) K) :
    @Continuous ↥(presentationCone ℓ P) (TameIsoClass K ℓ)
      inferInstance (tameIsoTopology K c) (cokerResIsoMap K P) :=
  @Continuous.comp _ _ _ inferInstance (c.presentationConeTopology P) (tameIsoTopology K c)
    id (cokerResIsoMap K P) (continuous_cokerResIsoMap_presentationConeTopology c P)
    (hc.continuous_id_presentationCone P)

/-- If `c` is a continuous contour, then `sigmaCokerResIsoMap K` is continuous from
`(P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)` to `tameIsoTopology K c`. -/
theorem Contour.IsContinuous.continuous_sigmaCokerResIsoMap {K : Type u} [Field K] {ℓ m n : ℕ}
    {c : Contour ℓ} (hc : c.IsContinuous) :
    @Continuous ((P : Matrix (Fin n) (Fin m) K) × ↥(presentationCone ℓ P)) (TameIsoClass K ℓ)
      inferInstance (tameIsoTopology K c) (sigmaCokerResIsoMap K) := by
  let _ := tameIsoTopology K c
  exact continuous_sigma fun P ↦ hc.continuous_cokerResIsoMap P

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationSliceIn D P` is a
compact subset of `↥(presentationCone ℓ P)`. -/
theorem isCompact_presentationSliceIn {K : Type u} [Zero K] {ℓ m n : ℕ}
    {D : Set (ParamPoset ℓ)} (hD : IsCompact D) (P : Matrix (Fin n) (Fin m) K) :
    IsCompact (presentationSliceIn D P) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' presentationSliceIn D P = presentationConeIn D P := by
    ext x; simp only [Set.mem_image, mem_presentationSliceIn_iff]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp,
      fun hx ↦ ⟨⟨x, presentationConeIn_subset_presentationCone D P hx⟩, hx, rfl⟩⟩
  exact himg ▸ isCompact_presentationConeIn hD P

/-- Over a finite type `K` with `0`, if `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then
the coproduct slice `sigmaPresentationSliceIn D` over all `n × m` matrices is compact. -/
theorem isCompact_sigmaPresentationSliceIn (K : Type u) [Zero K] [Finite K] {ℓ m n : ℕ}
    {D : Set (ParamPoset ℓ)} (hD : IsCompact D) :
    IsCompact (sigmaPresentationSliceIn (K := K) (ℓ := ℓ) (m := m) (n := n) D) := by
  have heq : sigmaPresentationSliceIn (K := K) (ℓ := ℓ) (m := m) (n := n) D =
      ⋃ P : Matrix (Fin n) (Fin m) K, Sigma.mk P '' presentationSliceIn D P := by
    ext ⟨P, p⟩; simp only [mem_sigmaPresentationSliceIn_iff, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun hp ↦ ⟨P, p, hp, rfl⟩, by rintro ⟨_, _, hp', hEq⟩; cases hEq; exact hp'⟩
  exact heq ▸ isCompact_iUnion fun P ↦ (isCompact_presentationSliceIn hD P).image continuous_sigmaMk

/-- For every `n × m` matrix `P` and `p ∈ presentationSliceIn D P`, `cokerResIsoMap K P p` lies in
`tameBoundedSet K D n m`. -/
theorem cokerResIsoMap_mem_tameBoundedSet {K : Type u} [Field K] {ℓ m n : ℕ}
    {D : Set (ParamPoset ℓ)} {P : Matrix (Fin n) (Fin m) K} {p : ↥(presentationCone ℓ P)}
    (hp : p ∈ presentationSliceIn D P) : cokerResIsoMap K P p ∈ tameBoundedSet K D n m := by
  obtain ⟨h₀, h₁, hb₀, hb₁⟩ := betti_bounds_cokerResMap P p; obtain ⟨_, hp₁, hp₂⟩ := hp
  exact ⟨h₀.trans (by rintro _ ⟨i, rfl⟩; exact hp₂ i),
    h₁.trans (by rintro _ ⟨j, rfl⟩; exact hp₁ j), hb₀, hb₁⟩

/-- Exact finite-union decomposition of `tameBoundedSet K D n m` over `0 ≤ n' ≤ n` and
`0 ≤ m' ≤ m` as images of `sigmaPresentationSliceIn D` under `sigmaCokerResIsoMap K`. -/
theorem tameBoundedSet_eq_biUnion_image_sigmaCokerResIsoMap (K : Type u) [Field K] {ℓ : ℕ}
    (D : Set (ParamPoset ℓ)) (n m : ℕ) :
    tameBoundedSet K D n m =
      ⋃ n' ∈ Finset.range (n + 1), ⋃ m' ∈ Finset.range (m + 1),
        sigmaCokerResIsoMap K (ℓ := ℓ) (n := n') (m := m') '' sigmaPresentationSliceIn D := by
  ext q; simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_image, exists_prop]
  refine ⟨?_, fun ⟨n', hn', m', hm', _, hx, hq⟩ ↦
    hq ▸ tameBoundedSet_mono Set.Subset.rfl hn' hm' (cokerResIsoMap_mem_tameBoundedSet hx)⟩
  induction q using TameIsoClass.ind with | _ X =>
    rintro ⟨h₀, h₁, hn, hm⟩
    obtain ⟨P, p, hp, ⟨e⟩⟩ := exists_cokerResMap_of_betti_subset X h₀ h₁
    exact ⟨totalBetti0 X, hn, totalBetti1 X, hm, ⟨P, p⟩, hp, TameIsoClass.mk_eq_of_iso e⟩

private lemma epi_of_isZero_cokernel {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (f : X ⟶ Y) (hZ : IsZero (cokernel f)) : Epi f :=
  ⟨fun {_} g₁ g₂ hg ↦ by
    have hd : f ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero.mpr hg]
    have hfac := (cokernel.π_desc f (g₁ - g₂) hd).symm
    rw [hZ.eq_of_tgt (cokernel.π f) 0, zero_comp] at hfac; exact sub_eq_zero.mp hfac⟩
private lemma betti0_tameFreeTuple (K : Type u) [Field K] (ℓ : ℕ) {n : ℕ} (w : ParamTuple ℓ n) :
    betti0 (tameFreeTuple K ℓ w) = diagramOfTuple ℓ w := by
  let e : tameFreeTuple K ℓ w ≅ tameFreeByDiagram K ℓ (diagramOfTuple ℓ w) :=
    (isTame K ℓ).ι.preimageIso (freeTupleIsoFreeByDiagram K ℓ w)
  rw [(betti_eq_of_iso e).1]; ext u; exact finrank_topQuot_freeByDiagram K ℓ (diagramOfTuple ℓ w) u
private lemma betti1_tameFreeTuple (K : Type u) [Field K] (ℓ : ℕ) {n : ℕ} (w : ParamTuple ℓ n) :
    betti1 (tameFreeTuple K ℓ w) = 0 :=
  le_bot_iff.mp <| betti1_le_of_freePresentation (tameFreeTuple K ℓ w)
    (FreePresentation.ofFreeIso (diagramOfTuple ℓ w) (freeTupleIsoFreeByDiagram K ℓ w).symm)
private lemma totalBetti0_tameFreeTuple (K : Type u) [Field K] (ℓ : ℕ) {n : ℕ}
    (w : ParamTuple ℓ n) : totalBetti0 (tameFreeTuple K ℓ w) = n := by
  rw [totalBetti0_eq_sum, betti0_tameFreeTuple]; exact diagramOfTuple_sum ℓ w

/-- Counterexample showing that for `(n, m) = (2, 1)` in dimension `ℓ = 1` over any field `K` and
`D = [0, 1]`, the zero functor class lies in `tameBoundedSet K D 2 1` yet does not belong to the
fixed-size image `sigmaCokerResIsoMap K (n := 2) (m := 1) '' sigmaPresentationSliceIn D`. -/
theorem zero_mem_tameBoundedSet_not_mem_image_sigmaCokerResIsoMap (K : Type u) [Field K] :
    let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 1)
    TameIsoClass.mk (0 : TameFunctor K 1) ∈ tameBoundedSet K D 2 1 ∧
      TameIsoClass.mk (0 : TameFunctor K 1) ∉
        sigmaCokerResIsoMap K (ℓ := 1) (n := 2) (m := 1) '' sigmaPresentationSliceIn D := by
  dsimp only; refine ⟨zero_mem_tameBoundedSet K _ 2 1, fun ⟨⟨P, p⟩, _, heq⟩ ↦ ?_⟩
  obtain ⟨e⟩ := TameIsoClass.mk_eq_mk_iff.mp heq
  let f := tameFreeTupleHomOfCone K 1 p.2
  have _ : Epi f := epi_of_isZero_cokernel f
    (IsZero.of_iso (isZero_zero _) ((cokerResMapIsoCokernel K P p).symm ≪≫ e))
  have hle : totalBetti0 (tameFreeTuple K 1 p.1.2) ≤ 1 := totalBetti0_le_of_epi_tameFreeTuple f
  rw [totalBetti0_tameFreeTuple] at hle; omega

/-- Over a finite field `K`, if `c` is continuous and `D ⊆ [0, ∞)^ℓ` is compact in the standard
topology, then `tameBoundedSet K D n m` is compact in `tameIsoTopology K c` for all `n, m : ℕ`. -/
theorem isCompact_tameBoundedSet (K : Type u) [Field K] [Finite K] {ℓ : ℕ} {c : Contour ℓ}
    (hc : c.IsContinuous) {D : Set (ParamPoset ℓ)} (hD : IsCompact D) (n m : ℕ) :
    @IsCompact (TameIsoClass K ℓ) (tameIsoTopology K c) (tameBoundedSet K D n m) := by
  let _ := tameIsoTopology K c
  rw [tameBoundedSet_eq_biUnion_image_sigmaCokerResIsoMap K D n m]
  exact Finset.isCompact_biUnion _ fun n' _ ↦ Finset.isCompact_biUnion _ fun m' _ ↦
    (isCompact_sigmaPresentationSliceIn K hD).image hc.continuous_sigmaCokerResIsoMap

/-- Over a finite field `K`, if `inducedContour hN` of a simple norm `N` is continuous and
`D ⊆ [0, ∞)^ℓ` is compact, then `tameBoundedSet K D n m` is compact. -/
theorem isCompact_tameBoundedSet_of_isSimpleNorm (K : Type u) [Field K] [Finite K] {ℓ : ℕ}
    {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N)
    (hc : (inducedContour hN).IsContinuous) {D : Set (ParamPoset ℓ)} (hD : IsCompact D) (n m : ℕ) :
    @IsCompact (TameIsoClass K ℓ) (tameIsoTopology K (inducedContour hN))
      (tameBoundedSet K D n m) := isCompact_tameBoundedSet K hc hD n m

/-- Over a finite field `K`, if `c` is continuous and unital and `D ⊆ [0, ∞)^ℓ` is compact, then
`tameBoundedSet K D n m` is closed in `tameIsoTopology K c`. -/
theorem isClosed_tameBoundedSet (K : Type u) [Field K] [Finite K] {ℓ : ℕ} {c : Contour ℓ}
    (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (n m : ℕ) : @IsClosed (TameIsoClass K ℓ) (tameIsoTopology K c) (tameBoundedSet K D n m) := by
  let _ := tameIsoEMetricSpace K hu; exact (isCompact_tameBoundedSet K hc hD n m).isClosed

/-- Over a finite field `K`, if `inducedContour hN` of a simple norm `N` is continuous and unital
and `D ⊆ [0, ∞)^ℓ` is compact, then `tameBoundedSet K D n m` is closed. -/
theorem isClosed_tameBoundedSet_of_isSimpleNorm (K : Type u) [Field K] [Finite K] {ℓ : ℕ}
    {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N)
    (hc : (inducedContour hN).IsContinuous) (hu : (inducedContour hN).IsUnital)
    {D : Set (ParamPoset ℓ)} (hD : IsCompact D) (n m : ℕ) :
    @IsClosed (TameIsoClass K ℓ) (tameIsoTopology K (inducedContour hN))
      (tameBoundedSet K D n m) := isClosed_tameBoundedSet K hc hu hD n m

/-- Over a finite field `K`, if `c` is continuous and unital and `D ⊆ [0, ∞)^ℓ` is compact, then
`tameBoundedSet K D n m` is complete with respect to `tameIsoEMetricSpace K hu`. -/
theorem isComplete_tameBoundedSet (K : Type u) [Field K] [Finite K] {ℓ : ℕ} {c : Contour ℓ}
    (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (n m : ℕ) :
    @IsComplete (TameIsoClass K ℓ) (tameIsoEMetricSpace K hu).toUniformSpace
      (tameBoundedSet K D n m) := by
  let _ := tameIsoEMetricSpace K hu; exact (isCompact_tameBoundedSet K hc hD n m).isComplete

/-- Over a finite field `K`, if `c` is continuous and unital and `D ⊆ [0, ∞)^ℓ` is compact, then
`tameBoundedSet K D n m` is totally bounded with respect to `tameIsoEMetricSpace K hu`. -/
theorem totallyBounded_tameBoundedSet (K : Type u) [Field K] [Finite K] {ℓ : ℕ} {c : Contour ℓ}
    (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (n m : ℕ) :
    @TotallyBounded (TameIsoClass K ℓ) (tameIsoEMetricSpace K hu).toUniformSpace
      (tameBoundedSet K D n m) := by
  let _ := tameIsoEMetricSpace K hu; exact (isCompact_tameBoundedSet K hc hD n m).totallyBounded

/-- Over a finite field `K`, if `c` is continuous and unital and `D ⊆ [0, ∞)^ℓ` is compact, then
`tameBoundedSet K D n m` is compact, complete, and totally bounded with respect to
`tameIsoEMetricSpace K hu`. -/
theorem isCompact_isComplete_totallyBounded_tameBoundedSet (K : Type u) [Field K] [Finite K]
    {ℓ : ℕ} {c : Contour ℓ} (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)}
    (hD : IsCompact D) (n m : ℕ) :
    @IsCompact (TameIsoClass K ℓ) (tameIsoTopology K c) (tameBoundedSet K D n m) ∧
      @IsComplete (TameIsoClass K ℓ) (tameIsoEMetricSpace K hu).toUniformSpace
        (tameBoundedSet K D n m) ∧
      @TotallyBounded (TameIsoClass K ℓ) (tameIsoEMetricSpace K hu).toUniformSpace
        (tameBoundedSet K D n m) :=
  ⟨isCompact_tameBoundedSet K hc hD n m, isComplete_tameBoundedSet K hc hu hD n m,
    totallyBounded_tameBoundedSet K hc hu hD n m⟩

/-- Over a finite field `K`, if `inducedContour hN` of a simple norm `N` is continuous and unital
and `D ⊆ [0, ∞)^ℓ` is compact, then `tameBoundedSet K D n m` is compact, complete, and totally
bounded. -/
theorem isCompact_isComplete_totallyBounded_tameBoundedSet_of_isSimpleNorm (K : Type u) [Field K]
    [Finite K] {ℓ : ℕ} {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N)
    (hc : (inducedContour hN).IsContinuous) (hu : (inducedContour hN).IsUnital)
    {D : Set (ParamPoset ℓ)} (hD : IsCompact D) (n m : ℕ) :
    @IsCompact (TameIsoClass K ℓ) (tameIsoTopology K (inducedContour hN))
        (tameBoundedSet K D n m) ∧
      @IsComplete (TameIsoClass K ℓ) (tameIsoEMetricSpace K hu).toUniformSpace
        (tameBoundedSet K D n m) ∧
      @TotallyBounded (TameIsoClass K ℓ) (tameIsoEMetricSpace K hu).toUniformSpace
        (tameBoundedSet K D n m) :=
  isCompact_isComplete_totallyBounded_tameBoundedSet K hc hu hD n m

/-! ### Closed lower Betti strata and open exact-Betti strata -/

/-- Lower generator stratum inclusion `tameBoundedSet K D (n - 1) m ⊆ tameBoundedSet K D n m`. -/
theorem tameBoundedSet_pred_left_subset (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ))
    (n m : ℕ) : tameBoundedSet K D (n - 1) m ⊆ tameBoundedSet K D n m :=
  tameBoundedSet_mono Set.Subset.rfl (Nat.sub_le n 1) le_rfl

/-- Lower relation stratum inclusion `tameBoundedSet K D n (m - 1) ⊆ tameBoundedSet K D n m`. -/
theorem tameBoundedSet_pred_right_subset (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ))
    (n m : ℕ) : tameBoundedSet K D n (m - 1) ⊆ tameBoundedSet K D n m :=
  tameBoundedSet_mono Set.Subset.rfl le_rfl (Nat.sub_le m 1)

/-- Counterexample to swapped indices: for `ℓ = 1`, `D = {0}`, `n = 1`, and `m = 2`, the class of
`tameFreePower K 1 ↑0 2` belongs to `tameBoundedSet K {0} m (n - 1)` but not to
`tameBoundedSet K {0} n m`. -/
theorem not_tameBoundedSet_swap_subset (K : Type u) [Field K] :
    let z : ParamPoset 1 := 0
    let X : TameFunctor K 1 := tameFreePower K 1 (z : ExtParamPoset 1) 2
    TameIsoClass.mk X ∈ tameBoundedSet K {z} 2 (1 - 1) ∧
      TameIsoClass.mk X ∉ tameBoundedSet K {z} 1 2 ∧
      ¬ (tameBoundedSet K {z} 2 (1 - 1) ⊆ tameBoundedSet K {z} 1 2) := by
  dsimp only
  let z : ParamPoset 1 := 0; let X : TameFunctor K 1 := tameFreePower K 1 (z : ExtParamPoset 1) 2
  have hb0 : betti0 X = Finsupp.single z 2 := betti0_tameFreePower_coe K 1 z 2
  have hb1 : betti1 X = 0 := by
    rw [(betti_eq_of_iso (tameBiproductFreeOneIso K 1 (fun _ : Fin 2 ↦ z))).2]
    exact betti1_tameFreeTuple K 1 (fun _ : Fin 2 ↦ z)
  have ht0 : totalBetti0 X = 2 := by rw [totalBetti0_eq_sum, hb0, Finsupp.sum_single_index rfl]
  have ht1 : totalBetti1 X = 0 := by rw [totalBetti1_eq_sum, hb1]; simp
  have hmem : TameIsoClass.mk X ∈ tameBoundedSet K {z} 2 (1 - 1) := by
    rw [mk_mem_tameBoundedSet_iff, hb0, hb1, ht0, ht1]
    exact ⟨fun x hx ↦ Set.mem_singleton_iff.mpr
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)), by simp, le_rfl, le_rfl⟩
  have hnot : TameIsoClass.mk X ∉ tameBoundedSet K {z} 1 2 := by
    rw [mk_mem_tameBoundedSet_iff, ht0]; omega
  exact ⟨hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

/-- Over a finite field `K`, for continuous unital `c` and compact `D`, the lower generator
stratum `{x | x.1 ∈ tameBoundedSet K D (n - 1) m}` is closed in `↥(tameBoundedSet K D n m)`. -/
theorem isClosed_subtype_tameBoundedSet_pred_left (K : Type u) [Field K] [Finite K] {ℓ : ℕ}
    {c : Contour ℓ} (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)}
    (hD : IsCompact D) (n m : ℕ) : @IsClosed ↥(tameBoundedSet K D n m)
      (TopologicalSpace.induced Subtype.val (tameIsoTopology K c))
      {x | x.1 ∈ tameBoundedSet K D (n - 1) m} := by
  let _ := tameIsoTopology K c
  exact (isClosed_tameBoundedSet K hc hu hD (n - 1) m).preimage continuous_subtype_val

/-- Over a finite field `K`, for continuous unital `c` and compact `D`, the lower relation stratum
`{x | x.1 ∈ tameBoundedSet K D n (m - 1)}` is closed in `↥(tameBoundedSet K D n m)`. -/
theorem isClosed_subtype_tameBoundedSet_pred_right (K : Type u) [Field K] [Finite K] {ℓ : ℕ}
    {c : Contour ℓ} (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)}
    (hD : IsCompact D) (n m : ℕ) : @IsClosed ↥(tameBoundedSet K D n m)
      (TopologicalSpace.induced Subtype.val (tameIsoTopology K c))
      {x | x.1 ∈ tameBoundedSet K D n (m - 1)} := by
  let _ := tameIsoTopology K c
  exact (isClosed_tameBoundedSet K hc hu hD n (m - 1)).preimage continuous_subtype_val

/-- Over a finite field `K`, for continuous unital `c` and compact `D`, the relative complement
`{x | x.1 ∉ tameBoundedSet K D (n - 1) m}` is open in `↥(tameBoundedSet K D n m)`. -/
theorem isOpen_subtype_not_mem_tameBoundedSet_pred_left (K : Type u) [Field K] [Finite K] {ℓ : ℕ}
    {c : Contour ℓ} (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)}
    (hD : IsCompact D) (n m : ℕ) : @IsOpen ↥(tameBoundedSet K D n m)
      (TopologicalSpace.induced Subtype.val (tameIsoTopology K c))
      {x | x.1 ∉ tameBoundedSet K D (n - 1) m} := by
  let _ := tameIsoTopology K c
  exact (isClosed_subtype_tameBoundedSet_pred_left K hc hu hD n m).isOpen_compl

/-- Over a finite field `K`, for continuous unital `c` and compact `D`, the exact-Betti stratum
`{x | x.1 ∉ tameBoundedSet K D (n - 1) m ∪ tameBoundedSet K D n (m - 1)}` is open in
`↥(tameBoundedSet K D n m)`. -/
theorem isOpen_subtype_not_mem_tameBoundedSet_pred_union (K : Type u) [Field K] [Finite K] {ℓ : ℕ}
    {c : Contour ℓ} (hc : c.IsContinuous) (hu : c.IsUnital) {D : Set (ParamPoset ℓ)}
    (hD : IsCompact D) (n m : ℕ) : @IsOpen ↥(tameBoundedSet K D n m)
      (TopologicalSpace.induced Subtype.val (tameIsoTopology K c))
      {x | x.1 ∉ tameBoundedSet K D (n - 1) m ∪ tameBoundedSet K D n (m - 1)} := by
  let _ := tameIsoTopology K c
  have heq : {x : ↥(tameBoundedSet K D n m) |
      x.1 ∉ tameBoundedSet K D (n - 1) m ∪ tameBoundedSet K D n (m - 1)} =
      ({x | x.1 ∈ tameBoundedSet K D (n - 1) m} ∪
        {x | x.1 ∈ tameBoundedSet K D n (m - 1)})ᶜ := by ext x; simp [Set.mem_union]
  exact heq ▸ ((isClosed_subtype_tameBoundedSet_pred_left K hc hu hD n m).union
    (isClosed_subtype_tameBoundedSet_pred_right K hc hu hD n m)).isOpen_compl

/-- For positive integers `n` and `m`, the complement
`tameBoundedSet K D n m \ (tameBoundedSet K D (n - 1) m ∪ tameBoundedSet K D n (m - 1))` consists
precisely of isomorphism classes supported in `D` with `totalBetti0 = n` and `totalBetti1 = m`. -/
theorem mem_tameBoundedSet_diff_union_iff {K : Type u} [Field K] {ℓ : ℕ}
    {D : Set (ParamPoset ℓ)} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {q : TameIsoClass K ℓ} :
    q ∈ tameBoundedSet K D n m \
        (tameBoundedSet K D (n - 1) m ∪ tameBoundedSet K D n (m - 1)) ↔
      (↑(q.betti0.support) : Set (ParamPoset ℓ)) ⊆ D ∧
        (↑(q.betti1.support) : Set (ParamPoset ℓ)) ⊆ D ∧
        q.totalBetti0 = n ∧ q.totalBetti1 = m := by
  simp only [Set.mem_sdiff, Set.mem_union, mem_tameBoundedSet_iff]
  refine ⟨fun ⟨⟨h₀, h₁, hbn, hbm⟩, hnot⟩ ↦ ⟨h₀, h₁, ?_, ?_⟩, fun ⟨h₀, h₁, rfl, rfl⟩ ↦
    ⟨⟨h₀, h₁, le_rfl, le_rfl⟩, by rintro (⟨_, _, hle, _⟩ | ⟨_, _, _, hle⟩) <;> omega⟩⟩
  · by_contra hne; exact hnot (Or.inl ⟨h₀, h₁, by omega, hbm⟩)
  · by_contra hne; exact hnot (Or.inr ⟨h₀, h₁, hbn, by omega⟩)

/-! ### Translated standard contour in dimension `1`: compact yet non-closed $\mathcal{T}$ -/

/-- Translation of the `1`-dimensional standard contour by `1 ∈ [0, ∞)`:
`v * t = max(v, 1) + t` for finite `v` and `⊤ * t = ⊤`. -/
def shiftedStandardContour : Contour 1 := (Contour.standard 1).translate ↑(ParamPoset.diag 1 1)
lemma shiftedStandardContour_def :
    shiftedStandardContour = (Contour.standard 1).translate ↑(ParamPoset.diag 1 1) := rfl

/-- Explicit action of `shiftedStandardContour` on finite parameters `v ∈ [0, ∞)^1`. -/
@[simp] theorem shiftedStandardContour_apply_coe (v : ParamPoset 1) (t : ℝ≥0) :
    shiftedStandardContour (v : ExtParamPoset 1) t =
      ↑((v ⊔ ParamPoset.diag 1 1) + ParamPoset.diag 1 t) := by
  rw [shiftedStandardContour, Contour.translate_apply, ← ExtParamPoset.coe_sup,
    Contour.standard_apply_coe]

/-- Explicit action of `shiftedStandardContour` at `⊤`. -/
theorem shiftedStandardContour_apply_top (t : ℝ≥0) : shiftedStandardContour ⊤ t = ⊤ :=
  shiftedStandardContour.apply_top t

/-- For `v ≤ 1` in `[0, ∞)^1`, `shiftedStandardContour ↑v 0 = ↑1`. -/
theorem shiftedStandardContour_apply_zero_of_le {v : ParamPoset 1}
    (hv : v ≤ ParamPoset.diag 1 1) :
    shiftedStandardContour (v : ExtParamPoset 1) 0 = ↑(ParamPoset.diag 1 1) := by
  rw [shiftedStandardContour_apply_coe, sup_eq_right.mpr hv, ParamPoset.diag_zero, add_zero]

/-- `shiftedStandardContour` is not unital. -/
theorem not_isUnital_shiftedStandardContour : ¬ shiftedStandardContour.IsUnital := fun hu ↦ by
  have h0 : shiftedStandardContour ↑(0 : ParamPoset 1) 0 = ↑(0 : ParamPoset 1) := hu _
  rw [shiftedStandardContour_apply_zero_of_le (v := 0) (fun _ ↦ zero_le)] at h0
  have hcoord := congr_fun (WithTop.coe_inj.mp h0) (0 : Fin 1); simp at hcoord

private lemma symmDist_shiftedStandardContour_eq_zero_of_le {v w : ParamPoset 1}
    (hv : v ≤ ParamPoset.diag 1 1) (hw : w ≤ ParamPoset.diag 1 1) :
    shiftedStandardContour.symmDist (v : ExtParamPoset 1) ↑w = 0 := by
  have hstep : ∀ {a b : ParamPoset 1}, a ≤ ParamPoset.diag 1 1 → b ≤ ParamPoset.diag 1 1 →
      shiftedStandardContour.stepFunction (a : ExtParamPoset 1) ↑b = 0 := fun ha hb ↦ by
    rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, Contour.stepFunction_le_coe_iff,
      shiftedStandardContour_apply_zero_of_le ha]
    exact WithTop.coe_le_coe.mpr hb
  rw [Contour.symmDist_def, hstep hv hw, hstep hw hv, add_zero]

/-- Under `shiftedStandardContour`, the non-isomorphic free functors `K(1/2, -)` and `K(3/4, -)`
have zero `tameIsoDist`. -/
theorem tameIsoDist_shiftedStandardContour_half_threeQuarters (K : Type u) [Field K] :
    let v₀ := ParamPoset.diag 1 (1 / 2 : ℝ≥0)
    let w₀ := ParamPoset.diag 1 (3 / 4 : ℝ≥0)
    TameIsoClass.mk (tameFreeOne K 1 ↑v₀) ≠ TameIsoClass.mk (tameFreeOne K 1 ↑w₀) ∧
      tameIsoDist shiftedStandardContour (TameIsoClass.mk (tameFreeOne K 1 ↑v₀))
        (TameIsoClass.mk (tameFreeOne K 1 ↑w₀)) = 0 := by
  dsimp only
  let v₀ := ParamPoset.diag 1 (1 / 2 : ℝ≥0); let w₀ := ParamPoset.diag 1 (3 / 4 : ℝ≥0)
  have hne : TameIsoClass.mk (tameFreeOne K 1 ↑v₀) ≠ TameIsoClass.mk (tameFreeOne K 1 ↑w₀) := by
    intro heq
    have hvweq := (nonempty_iso_tameFreeOne_iff K 1).mp (TameIsoClass.mk_eq_mk_iff.mp heq)
    have hcoord : ((1 / 2 : ℝ≥0) : ℝ) = ((3 / 4 : ℝ≥0) : ℝ) :=
      congrArg NNReal.toReal (congr_fun (WithTop.coe_inj.mp hvweq) (0 : Fin 1))
    norm_num at hcoord
  have hv₀ : v₀ ≤ ParamPoset.diag 1 1 :=
    ParamPoset.diag_mono (by rw [← NNReal.coe_le_coe]; norm_num)
  have hw₀ : w₀ ≤ ParamPoset.diag 1 1 :=
    ParamPoset.diag_mono (by rw [← NNReal.coe_le_coe]; norm_num)
  rw [tameIsoDist_mk, contourNorm_dist_tameFreeOne]
  exact ⟨hne, symmDist_shiftedStandardContour_eq_zero_of_le hv₀ hw₀⟩

/-- `shiftedStandardContour` is a continuous contour. -/
theorem isContinuous_shiftedStandardContour : shiftedStandardContour.IsContinuous :=
  (Contour.isContinuous_standard 1).translate ↑(ParamPoset.diag 1 1)

private lemma isCompact_Icc_paramPoset {ℓ : ℕ} (a b : ParamPoset ℓ) : IsCompact (Set.Icc a b) := by
  have heq : Set.Icc a b = Set.univ.pi fun i : Fin ℓ ↦ Set.Icc (a i) (b i) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  exact heq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed interval `[0, 1/2]` in `[0, ∞)^1` is compact in the standard topology. -/
theorem isCompact_Icc_half :
    IsCompact (Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))) :=
  isCompact_Icc_paramPoset 0 (ParamPoset.diag 1 (1 / 2 : ℝ≥0))

private lemma mono_of_isZero_kernel {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (f : X ⟶ Y) (hZ : IsZero (kernel f)) : Mono f :=
  ⟨fun {_} g₁ g₂ hg ↦ by
    have hd : (g₁ - g₂) ≫ f = 0 := by rw [Preadditive.sub_comp, sub_eq_zero.mpr hg]
    have hfac := (kernel.lift_ι f (g₁ - g₂) hd).symm
    rw [hZ.eq_of_src (kernel.ι f) 0, comp_zero] at hfac; exact sub_eq_zero.mp hfac⟩
private lemma eq_single_one_of_finsupp_sum_eq_one {α : Type*} {β : α →₀ ℕ}
    (hsum : (β.sum fun _ k ↦ k) = 1) : ∃ v ∈ β.support, β = Finsupp.single v 1 := by
  classical
  have hne : β ≠ 0 := by rintro rfl; rw [Finsupp.sum_zero_index] at hsum; exact zero_ne_one hsum
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hsum' : ∑ x ∈ β.support, β x = 1 := hsum
  have hsub : β.support ⊆ {v} := fun w hw ↦ by
    rw [Finset.mem_singleton]; by_contra hwv
    have hpair : ({v, w} : Finset α) ⊆ β.support := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hv) (fun hxw ↦ Finset.mem_singleton.mp hxw ▸ hw)
    have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ β x) hpair
    rw [Finset.sum_pair (Ne.symm hwv), hsum'] at hle
    have hv_pos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hw_pos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
    omega
  have hsupp_eq := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hv)
  have hβv : β v = 1 := by rwa [hsupp_eq, Finset.sum_singleton] at hsum'
  refine ⟨v, hv, Finsupp.ext fun x ↦ ?_⟩; rw [Finsupp.single_apply]
  by_cases hvx : v = x
  · subst hvx; simp [hβv]
  · have hxnot : x ∉ β.support := by rw [hsupp_eq]; simp [Ne.symm hvx]
    simp [hvx, Finsupp.notMem_support_iff.mp hxnot]
private lemma exists_iso_tameFreeOne_of_totalBetti0_eq_one_totalBetti1_eq_zero
    {K : Type u} [Field K] {ℓ : ℕ} (X : TameFunctor K ℓ)
    (h0 : totalBetti0 X = 1) (h1 : totalBetti1 X = 0) :
    ∃ v ∈ (betti0 X).support, Nonempty (tameFreeOne K ℓ ↑v ≅ X) := by
  have hsyz : IsZero (minSyzygy X) := (totalBetti0_eq_zero_iff_isZero (minSyzygy X)).mp h1
  have _ : Mono (minCover X) := mono_of_isZero_kernel (minCover X)
    ((Rep.isZero_iff _).mpr ((TameFunctor.isZero_iff (minSyzygy X)).mp hsyz))
  have _ : IsIso (minCover X) := isIso_of_mono_of_epi (minCover X)
  obtain ⟨v, hv, hβ⟩ := eq_single_one_of_finsupp_sum_eq_one h0
  exact ⟨v, hv, ⟨(isTame K ℓ).ι.preimageIso <| (freeByDiagramSingleIso K ℓ v).symm ≪≫
    eqToIso (congrArg (freeByDiagram K ℓ) hβ.symm) ≪≫ asIso (minCover X)⟩⟩

/-- For any `D ⊆ [0, ∞)^ℓ`, `tameBoundedSet K D 1 0` equals the union of `{[0]}` and the locus of
single-generator free functors `{[K(v, -)] | v ∈ D}`. -/
theorem tameBoundedSet_one_zero (K : Type u) [Field K] {ℓ : ℕ} (D : Set (ParamPoset ℓ)) :
    tameBoundedSet K D 1 0 =
      insert (TameIsoClass.mk (0 : TameFunctor K ℓ))
        ((fun v : ParamPoset ℓ ↦ TameIsoClass.mk (tameFreeOne K ℓ ↑v)) '' D) := by
  ext q; simp only [Set.mem_insert_iff, Set.mem_image]
  constructor
  · induction q using TameIsoClass.ind with | _ X =>
      rintro ⟨h₀, _, hb₀, hb₁⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb₀ with hb₀_zero | hb₀_one
      · exact Or.inl <| TameIsoClass.mk_eq_of_iso
          ((totalBetti0_eq_zero_iff_isZero X).mp hb₀_zero).isoZero
      · obtain ⟨v, hv, ⟨e⟩⟩ := exists_iso_tameFreeOne_of_totalBetti0_eq_one_totalBetti1_eq_zero X
          hb₀_one (Nat.eq_zero_of_le_zero hb₁)
        exact Or.inr ⟨v, h₀ hv, TameIsoClass.mk_eq_of_iso e⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact zero_mem_tameBoundedSet K D 1 0
    · rw [mk_mem_tameBoundedSet_iff, totalBetti1_eq_sum, betti0_tameFreeOne_coe,
        betti1_tameFreeOne_coe, totalBetti0_tameFreeOne_coe]
      exact ⟨fun _ hx ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ hv,
        by simp, le_rfl, by simp⟩

/-- Over any field `K`, `tameBoundedSet K [0, 1/2] 1 0` equals the union of `{[0]}` and
`{[K(v, -)] | v ∈ [0, 1/2]}`. -/
theorem tameBoundedSet_Icc_one_zero (K : Type u) [Field K] :
    let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
    tameBoundedSet K D 1 0 =
      insert (TameIsoClass.mk (0 : TameFunctor K 1))
        ((fun v : ParamPoset 1 ↦ TameIsoClass.mk (tameFreeOne K 1 ↑v)) '' D) :=
  tameBoundedSet_one_zero K _

/-- The zero functor class belongs to `tameBoundedSet K [0, 1/2] 1 0` yet not to the pure
free-functor locus `{[K(v, -)] | v ∈ [0, 1/2]}`. -/
theorem zero_mem_tameBoundedSet_diff_image_tameFreeOne (K : Type u) [Field K] :
    let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
    TameIsoClass.mk (0 : TameFunctor K 1) ∈
      tameBoundedSet K D 1 0 \
        ((fun v : ParamPoset 1 ↦ TameIsoClass.mk (tameFreeOne K 1 ↑v)) '' D) := by
  refine ⟨zero_mem_tameBoundedSet K _ 1 0, fun ⟨_, _, heq⟩ ↦ ?_⟩
  have h := congrArg TameIsoClass.totalBetti0 heq
  rw [TameIsoClass.totalBetti0_mk, TameIsoClass.totalBetti0_mk,
    totalBetti0_tameFreeOne_coe, totalBetti0_zero] at h
  exact one_ne_zero h

/-- Removing `tameBoundedSet K D 0 0` from `tameBoundedSet K D 1 0` recovers the exact pure
free-functor locus `{[K(v, -)] | v ∈ D}`. -/
theorem tameBoundedSet_Icc_one_zero_diff_zero_zero (K : Type u) [Field K] :
    let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
    tameBoundedSet K D 1 0 \ tameBoundedSet K D 0 0 =
      (fun v : ParamPoset 1 ↦ TameIsoClass.mk (tameFreeOne K 1 ↑v)) '' D := by
  dsimp only; let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
  rw [tameBoundedSet_one_zero K D, tameBoundedSet_zero_zero K D]
  ext q; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | hmem, hne⟩; exacts [absurd rfl hne, hmem], fun hmem ↦
    ⟨Or.inr hmem, fun h0 ↦ (zero_mem_tameBoundedSet_diff_image_tameFreeOne K).2 (h0 ▸ hmem)⟩⟩

private lemma continuous_mk_tameFreeOne {K : Type u} [Field K] {ℓ : ℕ} {c : Contour ℓ}
    (hc : c.IsContinuous) :
    @Continuous (ParamPoset ℓ) (TameIsoClass K ℓ) inferInstance (tameIsoTopology K c)
      (fun v : ParamPoset ℓ ↦ TameIsoClass.mk (tameFreeOne K ℓ ↑v)) := by
  have hisom : @Isometry (ParamPoset ℓ) (TameIsoClass K ℓ)
      c.paramPseudoEMetricSpace (tameIsoPseudoEMetricSpace K c)
      (fun v : ParamPoset ℓ ↦ TameIsoClass.mk (tameFreeOne K ℓ ↑v)) := fun v w ↦ by
    simp only [tameIsoPseudoEMetricSpace_edist, tameIsoDist_mk, contourNorm_dist_tameFreeOne,
      Contour.paramPseudoEMetricSpace_edist]
  exact @Continuous.comp _ _ _ inferInstance c.paramTopology (tameIsoTopology K c) id _
    (@Isometry.continuous _ _ c.paramPseudoEMetricSpace (tameIsoPseudoEMetricSpace K c) _ hisom) hc
private lemma not_isClosed_of_edist_eq_zero {α : Type*} [PseudoEMetricSpace α] {s : Set α}
    {x y : α} (hx : x ∈ s) (hy : y ∉ s) (hd : edist x y = 0) : ¬ IsClosed s := fun hs ↦
  let ⟨_, hε, hball⟩ := EMetric.isOpen_iff.mp hs.isOpen_compl y hy
  hball (Metric.mem_eball.mpr (hd.trans_lt hε)) hx
private lemma threeQuarters_not_mem_tameBoundedSet_half (K : Type u) [Field K] :
    TameIsoClass.mk (tameFreeOne K 1 ↑(ParamPoset.diag 1 (3 / 4 : ℝ≥0))) ∉
      tameBoundedSet K (Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))) 1 0 := by
  intro hmem
  have hw_supp : ParamPoset.diag 1 (3 / 4 : ℝ≥0) ∈
      (betti0 (tameFreeOne K 1 ↑(ParamPoset.diag 1 (3 / 4 : ℝ≥0)))).support := by
    rw [betti0_tameFreeOne_coe]; simp
  have hle : ((3 / 4 : ℝ≥0) : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr ((hmem.1 hw_supp).2 (0 : Fin 1))
  norm_num at hle

/-- Over any field `K`, `tameBoundedSet K [0, 1/2] 1 0` is compact in
`tameIsoTopology K shiftedStandardContour`, omits `[K(3/4, -)]`, and fails to be closed. -/
theorem not_isClosed_tameBoundedSet_shiftedStandardContour (K : Type u) [Field K] :
    let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
    let w₀ := ParamPoset.diag 1 (3 / 4 : ℝ≥0)
    @IsCompact (TameIsoClass K 1) (tameIsoTopology K shiftedStandardContour)
        (tameBoundedSet K D 1 0) ∧
      TameIsoClass.mk (tameFreeOne K 1 ↑w₀) ∉ tameBoundedSet K D 1 0 ∧
      ¬ @IsClosed (TameIsoClass K 1) (tameIsoTopology K shiftedStandardContour)
          (tameBoundedSet K D 1 0) := by
  dsimp only; let _ := tameIsoPseudoEMetricSpace K shiftedStandardContour
  let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
  let v₀ := ParamPoset.diag 1 (1 / 2 : ℝ≥0)
  have hcomp : IsCompact (tameBoundedSet K D 1 0) := (tameBoundedSet_one_zero K D).symm ▸
    (isCompact_Icc_half.image (continuous_mk_tameFreeOne isContinuous_shiftedStandardContour)
      |>.insert _)
  have hv₀_mem : TameIsoClass.mk (tameFreeOne K 1 ↑v₀) ∈ tameBoundedSet K D 1 0 :=
    (tameBoundedSet_one_zero K D).symm ▸
      Set.mem_insert_of_mem _ ⟨v₀, ⟨fun _ ↦ zero_le, le_rfl⟩, rfl⟩
  exact ⟨hcomp, threeQuarters_not_mem_tameBoundedSet_half K,
    not_isClosed_of_edist_eq_zero hv₀_mem (threeQuarters_not_mem_tameBoundedSet_half K)
      (tameIsoDist_shiftedStandardContour_half_threeQuarters K).2⟩

/-- Over any field `K`, the pure free-functor locus `{[K(v, -)] | v ∈ [0, 1/2]}` is also compact
in `tameIsoTopology K shiftedStandardContour`, omits `[K(3/4, -)]`, and fails to be closed. -/
theorem not_isClosed_image_tameFreeOne_shiftedStandardContour (K : Type u) [Field K] :
    let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
    let S := (fun v : ParamPoset 1 ↦ TameIsoClass.mk (tameFreeOne K 1 ↑v)) '' D
    let w₀ := ParamPoset.diag 1 (3 / 4 : ℝ≥0)
    @IsCompact (TameIsoClass K 1) (tameIsoTopology K shiftedStandardContour) S ∧
      TameIsoClass.mk (tameFreeOne K 1 ↑w₀) ∉ S ∧
      ¬ @IsClosed (TameIsoClass K 1) (tameIsoTopology K shiftedStandardContour) S := by
  dsimp only; let _ := tameIsoPseudoEMetricSpace K shiftedStandardContour
  let D := Set.Icc (0 : ParamPoset 1) (ParamPoset.diag 1 (1 / 2 : ℝ≥0))
  let S := (fun v : ParamPoset 1 ↦ TameIsoClass.mk (tameFreeOne K 1 ↑v)) '' D
  let v₀ := ParamPoset.diag 1 (1 / 2 : ℝ≥0); let w₀ := ParamPoset.diag 1 (3 / 4 : ℝ≥0)
  have hcomp : IsCompact S :=
    isCompact_Icc_half.image (continuous_mk_tameFreeOne isContinuous_shiftedStandardContour)
  have hv₀_mem : TameIsoClass.mk (tameFreeOne K 1 ↑v₀) ∈ S := ⟨v₀, ⟨fun _ ↦ zero_le, le_rfl⟩, rfl⟩
  have hw₀_not : TameIsoClass.mk (tameFreeOne K 1 ↑w₀) ∉ S := fun hS ↦
    threeQuarters_not_mem_tameBoundedSet_half K
      ((tameBoundedSet_one_zero K D).symm ▸ Set.mem_insert_of_mem _ hS)
  exact ⟨hcomp, hw₀_not, not_isClosed_of_edist_eq_zero hv₀_mem hw₀_not
    (tameIsoDist_shiftedStandardContour_half_threeQuarters K).2⟩

/-! ### Isometric diagonal free-sum curve in dimension `1` not of the form $\mathcal{T}(D, n, m)$ -/

/-- Diagonal direct-sum map sending `t ∈ [0, ∞)` to the isomorphism class of
`K(t, -) ⊕ K(t, -)` in `TameIsoClass K 1`. -/
def diagFreeTwoMap (K : Type u) [Field K] (t : ℝ≥0) : TameIsoClass K 1 := TameIsoClass.mk
  (tameFreeOne K 1 ↑(ParamPoset.diag 1 t) ⊞ tameFreeOne K 1 ↑(ParamPoset.diag 1 t))
lemma diagFreeTwoMap_def (K : Type u) [Field K] (t : ℝ≥0) : diagFreeTwoMap K t = TameIsoClass.mk
  (tameFreeOne K 1 ↑(ParamPoset.diag 1 t) ⊞ tameFreeOne K 1 ↑(ParamPoset.diag 1 t)) := rfl

private def biprodTameFreeOneSelfIso (K : Type u) [Field K] (ℓ : ℕ) (v : ExtParamPoset ℓ) :
    tameFreeOne K ℓ v ⊞ tameFreeOne K ℓ v ≅ tameFreePower K ℓ v 2 :=
  biprod.mapIso (tameFreePowerOneIso K ℓ v).symm (tameFreePowerOneIso K ℓ v).symm ≪≫
    tameFreePowerAddIso K ℓ v 1 1
private lemma diagFreeTwoMap_eq_mk_tameFreePower (K : Type u) [Field K] (t : ℝ≥0) :
    diagFreeTwoMap K t = TameIsoClass.mk (tameFreePower K 1 ↑(ParamPoset.diag 1 t) 2) :=
  TameIsoClass.mk_eq_of_iso (biprodTameFreeOneSelfIso K 1 ↑(ParamPoset.diag 1 t))
private lemma betti0_diagFreeTwoMap (K : Type u) [Field K] (t : ℝ≥0) :
    (diagFreeTwoMap K t).betti0 = Finsupp.single (ParamPoset.diag 1 t) 2 := by
  rw [diagFreeTwoMap_eq_mk_tameFreePower, TameIsoClass.betti0_mk, betti0_tameFreePower_coe]
private lemma totalBetti0_diagFreeTwoMap (K : Type u) [Field K] (t : ℝ≥0) :
    (diagFreeTwoMap K t).totalBetti0 = 2 := by
  rw [diagFreeTwoMap_eq_mk_tameFreePower, TameIsoClass.totalBetti0_mk, totalBetti0_eq_sum,
    betti0_tameFreePower_coe, Finsupp.sum_single_index rfl]

/-- Under the `1`-dimensional standard contour, `diagFreeTwoMap K` preserves extended distances:
`tameIsoDist (Contour.standard 1) (diagFreeTwoMap K s) (diagFreeTwoMap K t) = edist s t`. -/
theorem tameIsoDist_standard_diagFreeTwoMap (K : Type u) [Field K] (s t : ℝ≥0) :
    tameIsoDist (Contour.standard 1) (diagFreeTwoMap K s) (diagFreeTwoMap K t) = edist s t := by
  rw [diagFreeTwoMap_eq_mk_tameFreePower, diagFreeTwoMap_eq_mk_tameFreePower, tameIsoDist_mk,
    contourNorm_dist_tameFreePower (Contour.standard 1) _ _ (by decide : 0 < 2) le_rfl]
  simp only [↓reduceIte, Contour.stepFunction_standard_coe]
  have hsup : ∀ a b : ℝ≥0, (Finset.univ.sup fun i : Fin 1 ↦
      ParamPoset.diag 1 b i - ParamPoset.diag 1 a i) = b - a := fun a b ↦ by
    rw [Finset.univ_unique, Finset.sup_singleton, ParamPoset.diag_apply, ParamPoset.diag_apply]
  rw [hsup s t, hsup t s, ← ENNReal.coe_add, edist_nndist, NNReal.nndist_eq]; congr 1
  rcases le_total s t with hst | hts
  · rw [tsub_eq_zero_of_le hst, add_zero, zero_max]
  · rw [tsub_eq_zero_of_le hts, zero_add, max_zero]

/-- `diagFreeTwoMap K` is an isometry from `[0, ∞)` into `TameIsoClass K 1` equipped with the
standard-contour metric `tameIsoEMetricSpace K (Contour.isUnital_standard 1)`. -/
theorem isometry_diagFreeTwoMap (K : Type u) [Field K] :
    @Isometry ℝ≥0 (TameIsoClass K 1) inferInstance
      (tameIsoEMetricSpace K (Contour.isUnital_standard 1)).toPseudoEMetricSpace
      (diagFreeTwoMap K) := fun s t ↦ tameIsoDist_standard_diagFreeTwoMap K s t

/-- The curve image `diagFreeTwoMap K '' [0, 1]` is compact in
`tameIsoTopology K (Contour.standard 1)`. -/
theorem isCompact_image_diagFreeTwoMap_Icc (K : Type u) [Field K] :
    @IsCompact (TameIsoClass K 1) (tameIsoTopology K (Contour.standard 1))
      (diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1) := by
  let _ := tameIsoPseudoEMetricSpace K (Contour.standard 1)
  exact isCompact_Icc.image (isometry_diagFreeTwoMap K).continuous

private def biprodIsoFinTwo {K : Type u} [Field K] {ℓ : ℕ} (F : Fin 2 → TameFunctor K ℓ) :
    F 0 ⊞ F 1 ≅ ⨁ F where
  hom := biprod.desc (biproduct.ι F 0) (biproduct.ι F 1)
  inv := biprod.lift (biproduct.π F 0) (biproduct.π F 1)
  hom_inv_id := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [biproduct.ι_π_ne F h01, biproduct.ι_π_ne F h01.symm]
  inv_hom_id := biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp

/-- Every bounded Betti set `tameBoundedSet K D n m` containing `diagFreeTwoMap K '' [0, 1]` also
contains `[0]` and `[K(0, -) ⊕ K(1, -)]`, neither of which lies in `diagFreeTwoMap K '' [0, 1]`. -/
theorem mem_tameBoundedSet_of_image_diagFreeTwoMap_subset (K : Type u) [Field K]
    {D : Set (ParamPoset 1)} {n m : ℕ}
    (hsub : diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1 ⊆ tameBoundedSet K D n m) :
    let q₀ := TameIsoClass.mk (0 : TameFunctor K 1)
    let q₀₁ := TameIsoClass.mk
      (tameFreeOne K 1 ↑(0 : ParamPoset 1) ⊞ tameFreeOne K 1 ↑(ParamPoset.diag 1 1))
    q₀ ∈ tameBoundedSet K D n m ∧ q₀ ∉ diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1 ∧
      q₀₁ ∈ tameBoundedSet K D n m ∧ q₀₁ ∉ diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1 := by
  dsimp only; have hmem0 := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hmem1 := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h0D : (0 : ParamPoset 1) ∈ D := by
    simpa using hmem0.1 (by rw [betti0_diagFreeTwoMap]; simp :
      ParamPoset.diag 1 0 ∈ (diagFreeTwoMap K 0).betti0.support)
  have h1D : ParamPoset.diag 1 1 ∈ D := hmem1.1 (by rw [betti0_diagFreeTwoMap]; simp)
  have hn2 : 2 ≤ n := by have h := hmem0.2.2.1; rwa [totalBetti0_diagFreeTwoMap] at h
  have hq₀_not : TameIsoClass.mk (0 : TameFunctor K 1) ∉
      diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1 := by
    rintro ⟨t, _, heq⟩; have h := congrArg TameIsoClass.totalBetti0 heq
    rw [totalBetti0_diagFreeTwoMap, TameIsoClass.totalBetti0_mk, totalBetti0_zero] at h; omega
  let tup : ParamTuple 1 2 := Fin.cases 0 fun _ ↦ ParamPoset.diag 1 1
  let X₀₁ := tameFreeOne K 1 ↑(0 : ParamPoset 1) ⊞ tameFreeOne K 1 ↑(ParamPoset.diag 1 1)
  let e₀₁ : X₀₁ ≅ tameFreeTuple K 1 tup :=
    biprodIsoFinTwo (fun j : Fin 2 ↦ tameFreeOne K 1 ↑(tup j)) ≪≫ tameBiproductFreeOneIso K 1 tup
  have hb0_₀₁ : betti0 X₀₁ =
      Finsupp.single (0 : ParamPoset 1) 1 + Finsupp.single (ParamPoset.diag 1 1) 1 := by
    rw [(betti_eq_of_iso e₀₁).1, betti0_tameFreeTuple, diagramOfTuple_eq_sum, Fin.sum_univ_two]; rfl
  have hb1_₀₁ : betti1 X₀₁ = 0 := by rw [(betti_eq_of_iso e₀₁).2, betti1_tameFreeTuple]
  have ht0_₀₁ : totalBetti0 X₀₁ = 2 := by
    rw [totalBetti0_eq_of_iso e₀₁, totalBetti0_tameFreeTuple]
  have ht1_₀₁ : totalBetti1 X₀₁ = 0 := by rw [totalBetti1_eq_sum, hb1_₀₁]; simp
  have hq₀₁_mem : TameIsoClass.mk X₀₁ ∈ tameBoundedSet K D n m := by
    rw [mk_mem_tameBoundedSet_iff, hb0_₀₁, hb1_₀₁, ht0_₀₁, ht1_₀₁]
    refine ⟨fun x hx ↦ ?_, by simp, hn2, Nat.zero_le m⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx0 | hx1
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hx0)) ▸ h0D
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)) ▸ h1D
  have hq₀₁_not : TameIsoClass.mk X₀₁ ∉ diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1 := by
    rintro ⟨t, _, heq⟩; have hval := congrArg (fun q : TameIsoClass K 1 ↦ q.betti0 0) heq
    have hne10 : ParamPoset.diag 1 1 ≠ (0 : ParamPoset 1) := fun h ↦ by
      have hc := congr_fun h (0 : Fin 1); simp at hc
    rw [betti0_diagFreeTwoMap, TameIsoClass.betti0_mk, hb0_₀₁, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne10.symm, add_zero,
      Finsupp.single_apply] at hval; split_ifs at hval; omega
  exact ⟨zero_mem_tameBoundedSet K D n m, hq₀_not, hq₀₁_mem, hq₀₁_not⟩

/-- The compact curve image `diagFreeTwoMap K '' [0, 1]` does not equal `tameBoundedSet K D n m`
for any `D ⊆ [0, ∞)^1` and `n, m : ℕ`. -/
theorem not_exists_tameBoundedSet_eq_image_diagFreeTwoMap (K : Type u) [Field K] :
    ¬ ∃ (D : Set (ParamPoset 1)) (n m : ℕ),
        diagFreeTwoMap K '' Set.Icc (0 : ℝ≥0) 1 = tameBoundedSet K D n m := fun ⟨_, _, _, heq⟩ ↦
  let ⟨hmem, hnot, _, _⟩ := mem_tameBoundedSet_of_image_diagFreeTwoMap_subset K heq.le
  hnot (heq.symm ▸ hmem)
end Papers.arxiv_2608_14915.Persistence
end

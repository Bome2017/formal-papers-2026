module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "Zero-divisor graphs and
   zero-divisor real rank of $C^*$-algebras", arXiv:2610.15160,
   https://arxiv.org/abs/2610.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.RealRankZero
public import PaperLib.Analysis.VonNeumannAlgebra.TypeOneSummand
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Topology.UrysohnsLemma

/-!
# Definitions and Basic API for Positive Zero-Divisor Graphs and Zero-Divisor Real Rank

This module formalizes the foundational definitions and basic algebraic/topological properties from
Sections 2 and 3 of Ali Taghavi, *"Zero-divisor graphs and zero-divisor real rank of
$C^*$-algebras"* (`arXiv:2610.15160`):

1. **Positive zero divisors and the positive zero-divisor graph $\Gamma_+(A)$**
   (`Positive_Graph-ZDRR.tex`, lines 144--165):
   - `IsZeroDivisor`, `IsPositiveZeroDivisor`, `PositiveZeroDivisor`, `positiveZeroDivisorSet`:
     zero divisors and nonzero positive zero divisors $Z_+(A)$ in a $C^*$-algebra $A$, together
     with the positive witness equivalence (`isZeroDivisor_iff_exists_pos_of_nonneg`,
     `isPositiveZeroDivisor_iff`).
   - `posZeroDivisorGraph`: the undirected simple graph $\Gamma_+(A)$ on $Z_+(A)$ with adjacency
     $a \sim b \iff a b = 0$, and its invariance under $*$-isomorphisms (`posZeroDivisorGraphIso`).
2. **Non-zero-divisors, zero-divisor real rank $ZDRR(A)$, and real rank $RR(A)$**
   (`Positive_Graph-ZDRR.tex`, Definitions 3.1--3.2, lines 754--828, and Remark 3.3,
   lines 1114--1119):
   - `IsNonZeroDivisor`, `isNonZeroDivisor_iff_mul_right_of_isSelfAdjoint`: two-sided and one-sided
     annihilator characterizations for self-adjoint elements.
   - `HasZeroDivisorRealRankLE`, `zeroDivisorRealRank`, `HasRealRankLE`, `realRank`: the conditions
     $ZDRR(A) \le n$ and $RR(A) \le n$, the $\mathbb{N}_\infty$-valued invariants $ZDRR(A)$ and
     $RR(A)$, the inequality $ZDRR(A) \le RR(A)$, compatibility with
     `CStarAlgebra.HasRealRankZero`, and vanishing of $ZDRR$ on von Neumann algebras.
   - `isNonZeroDivisor_continuousMap_iff_interior_zeroSet_eq_empty`: in $C(X, \mathbb{C})$ for a
     compact Hausdorff space $X$, $f$ is a non-zero-divisor iff $\mathrm{int}(f^{-1}(\{0\})) =
     \emptyset$.
-/

public section

namespace Papers.arxiv_2610_15160

open Filter Function Set Topology
open scoped CStarAlgebra ENNReal NNReal

/-! ### Section 1: Positive Zero Divisors and the Graph $\Gamma_+(A)$ -/

section PositiveZeroDivisorGraph

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- An element $x$ of a $C^*$-algebra $A$ is a **zero divisor** if $x \neq 0$ and there exists a
nonzero $y \in A$ such that $x y = 0$ or $y x = 0$ (`Positive_Graph-ZDRR.tex`, line 146). -/
def IsZeroDivisor (x : A) : Prop :=
  x ≠ 0 ∧ ∃ y : A, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)

/-- Definitional equality for `IsZeroDivisor`. -/
theorem isZeroDivisor_def (x : A) :
    IsZeroDivisor x = (x ≠ 0 ∧ ∃ y : A, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)) := by
  rfl

/-- Characterization of `IsZeroDivisor`. -/
@[simp]
theorem isZeroDivisor_iff {x : A} :
    IsZeroDivisor x ↔ x ≠ 0 ∧ ∃ y : A, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) := by
  rfl

variable [PartialOrder A]

/-- An element $x \in A$ is a **positive zero divisor** ($x \in Z_+(A)$) if $x \ge 0$ and $x$ is a
zero divisor (`Positive_Graph-ZDRR.tex`, lines 146--147). -/
def IsPositiveZeroDivisor (x : A) : Prop :=
  0 ≤ x ∧ IsZeroDivisor x

/-- Definitional equality for `IsPositiveZeroDivisor`. -/
theorem isPositiveZeroDivisor_def (x : A) :
    IsPositiveZeroDivisor x = (0 ≤ x ∧ IsZeroDivisor x) := by
  rfl

variable (A) in
/-- The set $Z_+(A)$ of positive zero divisors of a $C^*$-algebra $A$
(`Positive_Graph-ZDRR.tex`, lines 146--147). -/
def positiveZeroDivisorSet : Set A :=
  {x : A | IsPositiveZeroDivisor x}

variable (A) in
/-- Definitional equality for `positiveZeroDivisorSet`. -/
theorem positiveZeroDivisorSet_def :
    positiveZeroDivisorSet A = {x : A | IsPositiveZeroDivisor x} := by
  rfl

/-- Membership in `positiveZeroDivisorSet A`. -/
@[simp]
theorem mem_positiveZeroDivisorSet_iff {x : A} :
    x ∈ positiveZeroDivisorSet A ↔ IsPositiveZeroDivisor x := by
  rfl

variable (A) in
/-- The vertex carrier type $Z_+(A)$ of positive zero divisors of $A$. -/
abbrev PositiveZeroDivisor : Type _ :=
  {x : A // IsPositiveZeroDivisor x}

/-- Every vertex $a \in Z_+(A)$ is nonnegative. -/
theorem PositiveZeroDivisor.coe_nonneg (a : PositiveZeroDivisor A) : 0 ≤ (a : A) :=
  a.2.1

/-- Every vertex $a \in Z_+(A)$ is nonzero. -/
theorem PositiveZeroDivisor.coe_ne_zero (a : PositiveZeroDivisor A) : (a : A) ≠ 0 :=
  a.2.2.1

variable [StarOrderedRing A]

/-- For positive elements $a, b \ge 0$ in a $C^*$-algebra, $a b = 0$ is symmetric:
$a b = 0 \iff b a = 0$ (`Positive_Graph-ZDRR.tex`, line 154). -/
theorem mul_eq_zero_comm_of_nonneg {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b = 0 ↔ b * a = 0 := by
  have hsa : star a = a := (IsSelfAdjoint.of_nonneg ha).star_eq
  have hsb : star b = b := (IsSelfAdjoint.of_nonneg hb).star_eq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hst := congrArg star h
    rwa [star_mul, star_zero, hsa, hsb] at hst
  · have hst := congrArg star h
    rwa [star_mul, star_zero, hsa, hsb] at hst

/-- A positive element whose square vanishes is zero (`Positive_Graph-ZDRR.tex`, line 419). -/
theorem eq_zero_of_nonneg_of_mul_self_eq_zero {a : A} (ha : 0 ≤ a) (hsq : a * a = 0) :
    a = 0 := by
  have hsa : star a = a := (IsSelfAdjoint.of_nonneg ha).star_eq
  have hstar : star a * a = 0 := by rwa [hsa]
  exact star_mul_self_eq_zero.mp hstar

/-- For $x \ge 0$ in a $C^*$-algebra $A$, $x$ is a zero divisor if and only if $x \neq 0$ and there
exists a nonzero positive $z \in A$ with $x z = 0$: if $x y = 0$ we take $z = y y^*$, and if
$y x = 0$ then $x y^* = 0$ and we take $z = y^* y$ (`Positive_Graph-ZDRR.tex`, lines 146--147). -/
theorem isZeroDivisor_iff_exists_pos_of_nonneg {x : A} (hx : 0 ≤ x) :
    IsZeroDivisor x ↔ x ≠ 0 ∧ ∃ z : A, 0 ≤ z ∧ z ≠ 0 ∧ x * z = 0 := by
  rw [isZeroDivisor_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨z, _, hz_ne, hxz⟩ ↦ ⟨z, hz_ne, Or.inl hxz⟩⟩
  rintro ⟨y, hy_ne, hxy | hyx⟩
  · refine ⟨y * star y, mul_star_self_nonneg y, ?_, ?_⟩
    · exact mt mul_star_self_eq_zero.mp hy_ne
    · rw [← mul_assoc, hxy, zero_mul]
  · have hx_sa : star x = x := (IsSelfAdjoint.of_nonneg hx).star_eq
    have hxy_star : x * star y = 0 := by
      have hst := congrArg star hyx
      rwa [star_mul, star_zero, hx_sa] at hst
    refine ⟨star y * y, star_mul_self_nonneg y, ?_, ?_⟩
    · exact mt star_mul_self_eq_zero.mp hy_ne
    · rw [← mul_assoc, hxy_star, zero_mul]

/-- Characterization of `IsPositiveZeroDivisor` in terms of a nonzero positive orthogonal witness
(`Positive_Graph-ZDRR.tex`, lines 146--147). -/
@[simp]
theorem isPositiveZeroDivisor_iff {x : A} :
    IsPositiveZeroDivisor x ↔ 0 ≤ x ∧ x ≠ 0 ∧ ∃ z : A, 0 ≤ z ∧ z ≠ 0 ∧ x * z = 0 := by
  rw [IsPositiveZeroDivisor]
  exact and_congr_right fun hx ↦ isZeroDivisor_iff_exists_pos_of_nonneg hx

/-- Every vertex $a \in Z_+(A)$ is self-adjoint. -/
theorem PositiveZeroDivisor.isSelfAdjoint_coe (a : PositiveZeroDivisor A) :
    IsSelfAdjoint (a : A) :=
  IsSelfAdjoint.of_nonneg a.coe_nonneg

/-- Consecutive orthogonal positive zero divisors are automatically distinct, since a positive
element whose square vanishes is zero (`Positive_Graph-ZDRR.tex`, line 419). -/
theorem PositiveZeroDivisor.ne_of_mul_eq_zero {a b : PositiveZeroDivisor A}
    (h : (a : A) * (b : A) = 0) : a ≠ b := by
  intro hab
  subst hab
  exact a.coe_ne_zero (eq_zero_of_nonneg_of_mul_self_eq_zero a.coe_nonneg h)

variable (A) in
/-- The **positive zero-divisor graph** $\Gamma_+(A)$ of a $C^*$-algebra $A$, whose vertices are
the elements of $Z_+(A)$ and in which two distinct vertices $a, b$ are joined by an edge if and
only if $a b = 0$ (`Positive_Graph-ZDRR.tex`, lines 147--155). -/
def posZeroDivisorGraph : SimpleGraph (PositiveZeroDivisor A) where
  Adj a b := (a : A) * (b : A) = 0
  symm := ⟨fun a b h ↦
    (mul_eq_zero_comm_of_nonneg (PositiveZeroDivisor.coe_nonneg a)
      (PositiveZeroDivisor.coe_nonneg b)).mp h⟩
  loopless := ⟨fun _ h ↦ PositiveZeroDivisor.ne_of_mul_eq_zero h rfl⟩

/-- Definitional adjacency characterization in $\Gamma_+(A)$. -/
@[simp]
theorem posZeroDivisorGraph_adj {a b : PositiveZeroDivisor A} :
    (posZeroDivisorGraph A).Adj a b ↔ (a : A) * (b : A) = 0 := by
  rfl

/-- Adjacency in $\Gamma_+(A)$ expressed with explicit distinctness $a \neq b$ and $a b = 0$. -/
theorem posZeroDivisorGraph_adj_iff_ne_and_mul_eq_zero {a b : PositiveZeroDivisor A} :
    (posZeroDivisorGraph A).Adj a b ↔ a ≠ b ∧ (a : A) * (b : A) = 0 :=
  ⟨fun h ↦ ⟨PositiveZeroDivisor.ne_of_mul_eq_zero h, h⟩, fun h ↦ h.2⟩

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma starAlgEquiv_nonneg_iff (e : A ≃⋆ₐ[ℂ] B) {x : A} :
    0 ≤ e x ↔ 0 ≤ x := by
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self, CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨e.symm d, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨e c, ?_⟩⟩
  · rw [← e.symm_apply_apply x, hd, map_mul, map_star]
  · rw [hc, map_mul, map_star]

/-- A $*$-isomorphism $e : A \simeq_{\star\text{-}\mathrm{alg}} B$ preserves `IsPositiveZeroDivisor`
(`Positive_Graph-ZDRR.tex`, line 147). -/
theorem isPositiveZeroDivisor_map_starAlgEquiv_iff (e : A ≃⋆ₐ[ℂ] B) {x : A} :
    IsPositiveZeroDivisor (e x) ↔ IsPositiveZeroDivisor x := by
  simp only [isPositiveZeroDivisor_iff, starAlgEquiv_nonneg_iff, map_ne_zero_iff e e.injective]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw_pos, hw_ne, hmul⟩
    refine ⟨e.symm w, (starAlgEquiv_nonneg_iff e.symm).mpr hw_pos,
      (map_ne_zero_iff e.symm e.symm.injective).mpr hw_ne, ?_⟩
    have hmap : e (x * e.symm w) = 0 := by
      rw [map_mul, e.apply_symm_apply, hmul]
    exact (map_eq_zero_iff e e.injective).mp hmap
  · rintro ⟨z, hz_pos, hz_ne, hmul⟩
    refine ⟨e z, (starAlgEquiv_nonneg_iff e).mpr hz_pos,
      (map_ne_zero_iff e e.injective).mpr hz_ne, ?_⟩
    rw [← map_mul, hmul, map_zero]

/-- The graph isomorphism $\Gamma_+(A) \simeq_g \Gamma_+(B)$ induced by a $*$-algebra isomorphism
$e : A \simeq_{\star\text{-}\mathrm{alg}} B$ (`Positive_Graph-ZDRR.tex`, line 147). -/
def posZeroDivisorGraphIso (e : A ≃⋆ₐ[ℂ] B) :
    posZeroDivisorGraph A ≃g posZeroDivisorGraph B where
  toFun a := ⟨e a.1, (isPositiveZeroDivisor_map_starAlgEquiv_iff e).mpr a.2⟩
  invFun b := ⟨e.symm b.1, (isPositiveZeroDivisor_map_starAlgEquiv_iff e.symm).mpr b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_rel_iff' {a₁ a₂} := by
    simp only [Equiv.coe_fn_mk, posZeroDivisorGraph_adj, ← map_mul,
      map_eq_zero_iff e e.injective]

/-- Action of `posZeroDivisorGraphIso` on coercion to the underlying $C^*$-algebra. -/
@[simp]
theorem coe_posZeroDivisorGraphIso_apply (e : A ≃⋆ₐ[ℂ] B) (a : PositiveZeroDivisor A) :
    ((posZeroDivisorGraphIso e a : PositiveZeroDivisor B) : B) = e a := by
  rfl

/-- Connectedness of $\Gamma_+(A)$ is invariant under $*$-isomorphisms. -/
theorem connected_posZeroDivisorGraph_iff_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    (posZeroDivisorGraph A).Connected ↔ (posZeroDivisorGraph B).Connected :=
  (posZeroDivisorGraphIso e).connected_iff

/-- Extended diameter `ediam` of $\Gamma_+(A)$ is invariant under $*$-isomorphisms. -/
theorem ediam_posZeroDivisorGraph_eq_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    (posZeroDivisorGraph A).ediam = (posZeroDivisorGraph B).ediam := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [← (posZeroDivisorGraphIso e).edist_eq u v]
    exact SimpleGraph.edist_le_ediam
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [← (posZeroDivisorGraphIso e.symm).edist_eq u v]
    exact SimpleGraph.edist_le_ediam

/-- Diameter `diam` of $\Gamma_+(A)$ is invariant under $*$-isomorphisms. -/
theorem diam_posZeroDivisorGraph_eq_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    (posZeroDivisorGraph A).diam = (posZeroDivisorGraph B).diam := by
  rw [SimpleGraph.diam, SimpleGraph.diam, ediam_posZeroDivisorGraph_eq_of_starAlgEquiv e]

/-- Scoped spectral partial order on a $C^*$-algebra quotient `A ⧸ I`. -/
noncomputable scoped instance instPartialOrderQuotient {C : Type*} [NonUnitalCStarAlgebra C]
    (I : TwoSidedIdeal C) [IsClosed (I : Set C)] : PartialOrder (C ⧸ I) :=
  CStarAlgebra.spectralOrder (C ⧸ I)

/-- Scoped spectral `StarOrderedRing` structure on a $C^*$-algebra quotient `A ⧸ I`. -/
scoped instance instStarOrderedRingQuotient {C : Type*} [NonUnitalCStarAlgebra C]
    (I : TwoSidedIdeal C) [IsClosed (I : Set C)] : StarOrderedRing (C ⧸ I) :=
  CStarAlgebra.spectralOrderedRing (C ⧸ I)

/-- Scoped `StarOrderedRing` structure on a concrete von Neumann algebra `M : VonNeumannAlgebra H`
with respect to its inherited operator partial order. -/
scoped instance instStarOrderedRingVonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    StarOrderedRing M := by
  refine StarOrderedRing.of_nonneg_iff' (fun {x y} hxy z ↦ add_le_add_right hxy z) fun x ↦ ?_
  refine ⟨fun hx ↦ ?_,
    fun ⟨s, hs⟩ ↦ hs ▸ Subtype.coe_le_coe.mp (star_mul_self_nonneg (s : H →L[ℂ] H))⟩
  have hx_clm : 0 ≤ (x : H →L[ℂ] H) := Subtype.coe_le_coe.mpr hx
  let s : M := ⟨CFC.sqrt (x : H →L[ℂ] H), cfcₙ_nnreal_mem NNReal.sqrt x.2⟩
  refine ⟨s, Subtype.ext ?_⟩
  change (x : H →L[ℂ] H) = star (CFC.sqrt (x : H →L[ℂ] H)) * CFC.sqrt (x : H →L[ℂ] H)
  rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (x : H →L[ℂ] H))).star_eq,
    CFC.sqrt_mul_sqrt_self (x : H →L[ℂ] H) hx_clm]

end PositiveZeroDivisorGraph

/-! ### Section 2: Zero-Divisor Real Rank $ZDRR(A)$ and Real Rank $RR(A)$ -/

section ZeroDivisorRealRank

/-- An element $x \in A$ is a **non-zero-divisor** if it is not annihilated on the left or right by
any nonzero element of $A$ (`Positive_Graph-ZDRR.tex`, lines 775--778). -/
def IsNonZeroDivisor {A : Type*} [NonUnitalCStarAlgebra A] (x : A) : Prop :=
  ∀ y : A, (x * y = 0 ∨ y * x = 0) → y = 0

/-- Definitional equality for `IsNonZeroDivisor`. -/
theorem isNonZeroDivisor_def {A : Type*} [NonUnitalCStarAlgebra A] (x : A) :
    IsNonZeroDivisor x = ∀ y : A, (x * y = 0 ∨ y * x = 0) → y = 0 := by
  rfl

/-- Characterization of `IsNonZeroDivisor`. -/
@[simp]
theorem isNonZeroDivisor_iff {A : Type*} [NonUnitalCStarAlgebra A] {x : A} :
    IsNonZeroDivisor x ↔ ∀ y : A, (x * y = 0 ∨ y * x = 0) → y = 0 := by
  rfl

/-- For a self-adjoint element $x \in A$, the vanishing of its left and right annihilators are
equivalent, so `IsNonZeroDivisor x` reduces to `∀ y : A, x * y = 0 → y = 0`
(`Positive_Graph-ZDRR.tex`, lines 776--778). -/
theorem isNonZeroDivisor_iff_mul_right_of_isSelfAdjoint {A : Type*} [NonUnitalCStarAlgebra A]
    {x : A} (hx : IsSelfAdjoint x) :
    IsNonZeroDivisor x ↔ ∀ y : A, x * y = 0 → y = 0 := by
  refine ⟨fun h y hxy ↦ h y (Or.inl hxy), fun h y hy ↦ ?_⟩
  rcases hy with hxy | hyx
  · exact h y hxy
  · have hst := congrArg star hyx
    rw [star_mul, star_zero, hx.star_eq] at hst
    exact star_eq_zero.mp (h (star y) hst)

/-- Every invertible element of a unital $C^*$-algebra is a non-zero-divisor
(`Positive_Graph-ZDRR.tex`, lines 815--818). -/
theorem IsUnit.isNonZeroDivisor {A : Type*} [CStarAlgebra A] {x : A} (hx : IsUnit x) :
    IsNonZeroDivisor x := by
  obtain ⟨u, rfl⟩ := hx
  intro y hy
  rcases hy with hxy | hyx
  · simpa using congrArg ((↑u⁻¹ : A) * ·) hxy
  · simpa using congrArg (· * (↑u⁻¹ : A)) hyx

/-- For a unital $C^*$-algebra $A$ and $n \ge 0$, we say that $ZDRR(A) \le n$
(`HasZeroDivisorRealRankLE A n`) if for every $(n + 1)$-tuple $(a_1, \dots, a_{n+1}) \in
A_{\mathrm{sa}}^{n+1}$ and every $\varepsilon > 0$, there exists a tuple
$(b_1, \dots, b_{n+1}) \in A_{\mathrm{sa}}^{n+1}$ such that $\|a_i - b_i\| < \varepsilon$ for all
$i$ and $\sum_{i=1}^{n+1} b_i^2$ is a non-zero-divisor in $A$
(`Positive_Graph-ZDRR.tex`, Definition 3.1, lines 754--778). -/
def HasZeroDivisorRealRankLE (A : Type*) [CStarAlgebra A] (n : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (a i)) → ∀ ε : ℝ, 0 < ε →
    ∃ b : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, ‖a i - b i‖ < ε) ∧
      IsNonZeroDivisor (∑ i : Fin (n + 1), b i ^ 2)

/-- Definitional equality for `HasZeroDivisorRealRankLE`. -/
theorem hasZeroDivisorRealRankLE_def (A : Type*) [CStarAlgebra A] (n : ℕ) :
    HasZeroDivisorRealRankLE A n =
      (∀ a : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (a i)) → ∀ ε : ℝ, 0 < ε →
        ∃ b : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, ‖a i - b i‖ < ε) ∧
          IsNonZeroDivisor (∑ i : Fin (n + 1), b i ^ 2)) := by
  rfl

/-- Characterization of `HasZeroDivisorRealRankLE`. -/
@[simp]
theorem hasZeroDivisorRealRankLE_iff {A : Type*} [CStarAlgebra A] {n : ℕ} :
    HasZeroDivisorRealRankLE A n ↔
      ∀ a : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (a i)) → ∀ ε : ℝ, 0 < ε →
        ∃ b : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, ‖a i - b i‖ < ε) ∧
          IsNonZeroDivisor (∑ i : Fin (n + 1), b i ^ 2) := by
  rfl

/-- If $0 \le u \le v$ in a $C^*$-algebra and $u$ is a non-zero-divisor, then $v$ is a
non-zero-divisor. -/
theorem IsNonZeroDivisor.of_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {u v : A} (hu_pos : 0 ≤ u) (huv : u ≤ v) (hu : IsNonZeroDivisor u) : IsNonZeroDivisor v := by
  have hv_pos : 0 ≤ v := hu_pos.trans huv
  rw [isNonZeroDivisor_iff_mul_right_of_isSelfAdjoint (.of_nonneg hv_pos)]
  rw [isNonZeroDivisor_iff_mul_right_of_isSelfAdjoint (.of_nonneg hu_pos)] at hu
  intro y hvy
  have hvy_star : star y * v * y = 0 := by rw [mul_assoc, hvy, mul_zero]
  have huy_le : star y * u * y ≤ star y * v * y :=
    star_left_conjugate_le_conjugate huv y
  have huy_pos : 0 ≤ star y * u * y :=
    star_left_conjugate_nonneg hu_pos y
  have huy_zero : star y * u * y = 0 := le_antisymm (huy_le.trans_eq hvy_star) huy_pos
  obtain ⟨r, hr_sq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu_pos
  have hry : star (r * y) * (r * y) = 0 := by
    calc star (r * y) * (r * y) = star y * (star r * r) * y := by
          rw [star_mul]; simp only [mul_assoc]
      _ = star y * u * y := by rw [← hr_sq]
      _ = 0 := huy_zero
  have hry0 : r * y = 0 := star_mul_self_eq_zero.mp hry
  have huy0 : u * y = 0 := by
    rw [hr_sq, mul_assoc, hry0, mul_zero]
  exact hu y huy0

/-- Monotonicity of `HasZeroDivisorRealRankLE` in the rank threshold $n$. -/
theorem HasZeroDivisorRealRankLE.mono {A : Type*} [CStarAlgebra A] {m n : ℕ} (hmn : m ≤ n)
    (h : HasZeroDivisorRealRankLE A m) : HasZeroDivisorRealRankLE A n := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha ε hε
  let a₀ : Fin (m + 1) → A :=
    fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hmn 1)⟩
  obtain ⟨b₀, hb₀_sa, hb₀_dist, hb₀_nzd⟩ :=
    h a₀ (fun i ↦ ha ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hmn 1)⟩) ε hε
  let b : Fin (n + 1) → A := fun j ↦
    if hj : j.1 < m + 1 then b₀ ⟨j.1, hj⟩ else a j
  refine ⟨b, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · dsimp [b]; split_ifs with hj
    · exact hb₀_sa ⟨j.1, hj⟩
    · exact ha j
  · dsimp [b]; split_ifs with hj
    · exact hb₀_dist ⟨j.1, hj⟩
    · simpa using hε
  · have hsq_pos : ∀ j : Fin (n + 1), 0 ≤ b j ^ 2 := fun j ↦ by
      have hj_sa : IsSelfAdjoint (b j) := by
        dsimp [b]; split_ifs with hj <;> [exact hb₀_sa ⟨j.1, hj⟩; exact ha j]
      calc (0 : A) ≤ star (b j) * b j := star_mul_self_nonneg (b j)
        _ = b j ^ 2 := by rw [hj_sa.star_eq, sq]
    let emb : Fin (m + 1) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.add_le_add_right hmn 1)
    have hb_emb : ∀ i : Fin (m + 1), b (emb i) = b₀ i := fun i ↦ by
      simp only [b, emb, Fin.castLEEmb_apply, Fin.val_castLE, i.2, ↓reduceDIte, Fin.eta]
    have hsum_eq : ∑ i : Fin (m + 1), b₀ i ^ 2 =
        ∑ j ∈ Finset.univ.map emb, b j ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_emb i]
    have hsum_pos : 0 ≤ ∑ i : Fin (m + 1), b₀ i ^ 2 :=
      hsum_eq ▸ Finset.sum_nonneg fun j _ ↦ hsq_pos j
    have hsum_le : ∑ i : Fin (m + 1), b₀ i ^ 2 ≤ ∑ j : Fin (n + 1), b j ^ 2 := by
      rw [hsum_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hsq_pos
    exact hb₀_nzd.of_le hsum_pos hsum_le

/-- The **zero-divisor real rank** $ZDRR(A) \in \mathbb{N}_\infty$ of a unital $C^*$-algebra $A$
(`Positive_Graph-ZDRR.tex`, Definition 3.2, lines 780--805). -/
noncomputable def zeroDivisorRealRank (A : Type*) [CStarAlgebra A] : ℕ∞ :=
  sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | HasZeroDivisorRealRankLE A n})

/-- Definitional equality for `zeroDivisorRealRank`. -/
theorem zeroDivisorRealRank_def (A : Type*) [CStarAlgebra A] :
    zeroDivisorRealRank A =
      sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | HasZeroDivisorRealRankLE A n}) := by
  rfl

/-- $ZDRR(A) \le n$ in $\mathbb{N}_\infty$ if and only if `HasZeroDivisorRealRankLE A n` holds. -/
@[simp]
theorem zeroDivisorRealRank_le_iff {A : Type*} [CStarAlgebra A] {n : ℕ} :
    zeroDivisorRealRank A ≤ (n : ℕ∞) ↔ HasZeroDivisorRealRankLE A n := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨n, h, rfl⟩⟩
  by_contra hnot
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ zeroDivisorRealRank A := by
    rw [zeroDivisorRealRank_def]
    refine le_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (by
      by_contra! hmn
      exact hnot (hm.mono (Nat.le_of_lt_succ hmn)))
  exact not_lt_of_ge (hle.trans h) (Nat.cast_lt.mpr (Nat.lt_succ_self n))

/-- $ZDRR(A) = 0$ if and only if $ZDRR(A) \le 0$ (`Positive_Graph-ZDRR.tex`, Definition 3.2,
lines 781--788). -/
@[simp]
theorem zeroDivisorRealRank_eq_zero_iff {A : Type*} [CStarAlgebra A] :
    zeroDivisorRealRank A = 0 ↔ HasZeroDivisorRealRankLE A 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, zeroDivisorRealRank_le_iff]

/-- For $n \ge 1$, $ZDRR(A) = n$ if and only if $ZDRR(A) \le n$ and $ZDRR(A) \not\le n - 1$
(`Positive_Graph-ZDRR.tex`, Definition 3.2, lines 789--800). -/
theorem zeroDivisorRealRank_eq_nat_iff {A : Type*} [CStarAlgebra A] {n : ℕ} (hn : 1 ≤ n) :
    zeroDivisorRealRank A = (n : ℕ∞) ↔
      HasZeroDivisorRealRankLE A n ∧ ¬ HasZeroDivisorRealRankLE A (n - 1) := by
  rw [← zeroDivisorRealRank_le_iff, ← zeroDivisorRealRank_le_iff]
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hle, hnot⟩ ↦ le_antisymm hle ?_⟩
  · rw [h, Nat.cast_le]; omega
  · by_contra! hlt
    cases h : zeroDivisorRealRank A using ENat.recTopCoe with
    | top => rw [h] at hlt; exact not_top_lt hlt
    | coe m =>
      rw [h, Nat.cast_lt] at hlt
      exact hnot (h ▸ (Nat.cast_le.mpr (by omega : m ≤ n - 1)))

/-- $ZDRR(A) = \infty$ if and only if there is no finite $n \in \mathbb{N}$ with $ZDRR(A) \le n$
(`Positive_Graph-ZDRR.tex`, Definition 3.2, lines 801--804). -/
theorem zeroDivisorRealRank_eq_top_iff {A : Type*} [CStarAlgebra A] :
    zeroDivisorRealRank A = ⊤ ↔ ∀ n : ℕ, ¬ HasZeroDivisorRealRankLE A n := by
  simp_rw [← zeroDivisorRealRank_le_iff]
  refine ⟨fun h n hle ↦ by
    rw [h] at hle
    exact ENat.top_ne_natCast n (top_unique hle).symm, fun h ↦ ?_⟩
  cases hA : zeroDivisorRealRank A using ENat.recTopCoe with
  | top => rfl
  | coe n => exact False.elim (h n (by rw [hA]))

/-- For a unital $C^*$-algebra $A$ and $n \ge 0$, we say that $RR(A) \le n$ (`HasRealRankLE A n`)
if every $(n + 1)$-tuple of self-adjoint elements of $A$ can be approximated within any coordinate
norm tolerance $\varepsilon > 0$ by a self-adjoint tuple $(b_1, \dots, b_{n+1})$ such that
$b_1^2 + \dots + b_{n+1}^2$ is invertible (`Positive_Graph-ZDRR.tex`, lines 808--815). -/
def HasRealRankLE (A : Type*) [CStarAlgebra A] (n : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (a i)) → ∀ ε : ℝ, 0 < ε →
    ∃ b : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, ‖a i - b i‖ < ε) ∧
      IsUnit (∑ i : Fin (n + 1), b i ^ 2)

/-- Definitional equality for `HasRealRankLE`. -/
theorem hasRealRankLE_def (A : Type*) [CStarAlgebra A] (n : ℕ) :
    HasRealRankLE A n =
      (∀ a : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (a i)) → ∀ ε : ℝ, 0 < ε →
        ∃ b : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, ‖a i - b i‖ < ε) ∧
          IsUnit (∑ i : Fin (n + 1), b i ^ 2)) := by
  rfl

/-- Characterization of `HasRealRankLE`. -/
@[simp]
theorem hasRealRankLE_iff {A : Type*} [CStarAlgebra A] {n : ℕ} :
    HasRealRankLE A n ↔
      ∀ a : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (a i)) → ∀ ε : ℝ, 0 < ε →
        ∃ b : Fin (n + 1) → A, (∀ i, IsSelfAdjoint (b i)) ∧ (∀ i, ‖a i - b i‖ < ε) ∧
          IsUnit (∑ i : Fin (n + 1), b i ^ 2) := by
  rfl

/-- Monotonicity of `HasRealRankLE` in the rank threshold $n$. -/
theorem HasRealRankLE.mono {A : Type*} [CStarAlgebra A] {m n : ℕ} (hmn : m ≤ n)
    (h : HasRealRankLE A m) : HasRealRankLE A n := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro a ha ε hε
  let a₀ : Fin (m + 1) → A :=
    fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hmn 1)⟩
  obtain ⟨b₀, hb₀_sa, hb₀_dist, hb₀_unit⟩ :=
    h a₀ (fun i ↦ ha ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hmn 1)⟩) ε hε
  let b : Fin (n + 1) → A := fun j ↦
    if hj : j.1 < m + 1 then b₀ ⟨j.1, hj⟩ else a j
  refine ⟨b, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · dsimp [b]; split_ifs with hj
    · exact hb₀_sa ⟨j.1, hj⟩
    · exact ha j
  · dsimp [b]; split_ifs with hj
    · exact hb₀_dist ⟨j.1, hj⟩
    · simpa using hε
  · have hsq_pos : ∀ j : Fin (n + 1), 0 ≤ b j ^ 2 := fun j ↦ by
      have hj_sa : IsSelfAdjoint (b j) := by
        dsimp [b]; split_ifs with hj <;> [exact hb₀_sa ⟨j.1, hj⟩; exact ha j]
      calc (0 : A) ≤ star (b j) * b j := star_mul_self_nonneg (b j)
        _ = b j ^ 2 := by rw [hj_sa.star_eq, sq]
    let emb : Fin (m + 1) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.add_le_add_right hmn 1)
    have hb_emb : ∀ i : Fin (m + 1), b (emb i) = b₀ i := fun i ↦ by
      simp only [b, emb, Fin.castLEEmb_apply, Fin.val_castLE, i.2, ↓reduceDIte, Fin.eta]
    have hsum_eq : ∑ i : Fin (m + 1), b₀ i ^ 2 =
        ∑ j ∈ Finset.univ.map emb, b j ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_emb i]
    have hsum_pos : 0 ≤ ∑ i : Fin (m + 1), b₀ i ^ 2 :=
      hsum_eq ▸ Finset.sum_nonneg fun j _ ↦ hsq_pos j
    have hsum_le : ∑ i : Fin (m + 1), b₀ i ^ 2 ≤ ∑ j : Fin (n + 1), b j ^ 2 := by
      rw [hsum_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hsq_pos
    exact CStarAlgebra.isUnit_of_le (∑ i : Fin (m + 1), b₀ i ^ 2) hsum_le
      (hb₀_unit.isStrictlyPositive hsum_pos)

/-- The **real rank** $RR(A) \in \mathbb{N}_\infty$ of a unital $C^*$-algebra $A$
(`Positive_Graph-ZDRR.tex`, lines 807--820). -/
noncomputable def realRank (A : Type*) [CStarAlgebra A] : ℕ∞ :=
  sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | HasRealRankLE A n})

/-- Definitional equality for `realRank`. -/
theorem realRank_def (A : Type*) [CStarAlgebra A] :
    realRank A = sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | HasRealRankLE A n}) := by
  rfl

/-- $RR(A) \le n$ in $\mathbb{N}_\infty$ if and only if `HasRealRankLE A n` holds. -/
@[simp]
theorem realRank_le_iff {A : Type*} [CStarAlgebra A] {n : ℕ} :
    realRank A ≤ (n : ℕ∞) ↔ HasRealRankLE A n := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨n, h, rfl⟩⟩
  by_contra hnot
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ realRank A := by
    rw [realRank_def]
    refine le_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (by
      by_contra! hmn
      exact hnot (hm.mono (Nat.le_of_lt_succ hmn)))
  exact not_lt_of_ge (hle.trans h) (Nat.cast_lt.mpr (Nat.lt_succ_self n))

/-- $RR(A) = 0$ if and only if `HasRealRankLE A 0` holds. -/
@[simp]
theorem realRank_eq_zero_iff {A : Type*} [CStarAlgebra A] :
    realRank A = 0 ↔ HasRealRankLE A 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, realRank_le_iff]

/-- Equivalence between `HasRealRankLE A 0` and `CStarAlgebra.HasRealRankZero A`. -/
theorem hasRealRankLE_zero_iff_hasRealRankZero (A : Type*) [CStarAlgebra A] :
    HasRealRankLE A 0 ↔ CStarAlgebra.HasRealRankZero A := by
  rw [CStarAlgebra.hasRealRankZero_iff_unital, hasRealRankLE_iff]
  refine ⟨fun h a ha ε hε ↦ ?_, fun h a ha ε hε ↦ ?_⟩
  · obtain ⟨b, hb_sa, hb_dist, hb_unit⟩ := h (fun _ ↦ a) (fun _ ↦ ha) ε hε
    rw [Fin.sum_univ_one, sq] at hb_unit
    have hright : b 0 * (b 0 * ↑hb_unit.unit⁻¹) = 1 := by
      rw [← mul_assoc, IsUnit.mul_val_inv]
    have hleft : (↑hb_unit.unit⁻¹ * b 0) * b 0 = 1 := by
      rw [mul_assoc, IsUnit.val_inv_mul]
    have hlr : ↑hb_unit.unit⁻¹ * b 0 = b 0 * ↑hb_unit.unit⁻¹ :=
      left_inv_eq_right_inv hleft hright
    have hb0_unit : IsUnit (b 0) :=
      ⟨⟨b 0, b 0 * ↑hb_unit.unit⁻¹, hright, hlr ▸ hleft⟩, rfl⟩
    exact ⟨b 0, hb_sa 0, hb0_unit, by rw [norm_sub_rev]; exact hb_dist 0⟩
  · obtain ⟨b, hb_sa, hb_unit, hb_dist⟩ := h (a 0) (ha 0) ε hε
    refine ⟨fun _ ↦ b, fun _ ↦ hb_sa, Fin.forall_fin_one.mpr ?_, ?_⟩
    · rw [norm_sub_rev]; exact hb_dist
    · rw [Fin.sum_univ_one, sq]
      exact hb_unit.mul hb_unit

/-- $RR(A) = 0$ if and only if `CStarAlgebra.HasRealRankZero A` holds. -/
theorem realRank_eq_zero_iff_hasRealRankZero (A : Type*) [CStarAlgebra A] :
    realRank A = 0 ↔ CStarAlgebra.HasRealRankZero A :=
  realRank_eq_zero_iff.trans (hasRealRankLE_zero_iff_hasRealRankZero A)

/-- For $n \ge 1$, $RR(A) = n$ if and only if $RR(A) \le n$ and $RR(A) \not\le n - 1$. -/
theorem realRank_eq_nat_iff {A : Type*} [CStarAlgebra A] {n : ℕ} (hn : 1 ≤ n) :
    realRank A = (n : ℕ∞) ↔ HasRealRankLE A n ∧ ¬ HasRealRankLE A (n - 1) := by
  rw [← realRank_le_iff, ← realRank_le_iff]
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hle, hnot⟩ ↦ le_antisymm hle ?_⟩
  · rw [h, Nat.cast_le]; omega
  · by_contra! hlt
    cases h : realRank A using ENat.recTopCoe with
    | top => rw [h] at hlt; exact not_top_lt hlt
    | coe m =>
      rw [h, Nat.cast_lt] at hlt
      exact hnot (h ▸ (Nat.cast_le.mpr (by omega : m ≤ n - 1)))

/-- Every unital $C^*$-algebra satisfying $RR(A) \le n$ satisfies $ZDRR(A) \le n$
(`Positive_Graph-ZDRR.tex`, lines 815--820). -/
theorem HasRealRankLE.hasZeroDivisorRealRankLE {A : Type*} [CStarAlgebra A] {n : ℕ}
    (h : HasRealRankLE A n) : HasZeroDivisorRealRankLE A n :=
  fun a ha ε hε ↦
    let ⟨b, hb_sa, hb_dist, hb_unit⟩ := h a ha ε hε
    ⟨b, hb_sa, hb_dist, IsUnit.isNonZeroDivisor hb_unit⟩

/-- The fundamental inequality $ZDRR(A) \le RR(A)$ for every unital $C^*$-algebra $A$
(`Positive_Graph-ZDRR.tex`, line 819). -/
theorem zeroDivisorRealRank_le_realRank (A : Type*) [CStarAlgebra A] :
    zeroDivisorRealRank A ≤ realRank A := by
  cases h : realRank A using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    exact zeroDivisorRealRank_le_iff.mpr (realRank_le_iff.mp h.le).hasZeroDivisorRealRankLE

/-- Whenever $RR(A) = 0$ (i.e. `CStarAlgebra.HasRealRankZero A`), we have $ZDRR(A) = 0$
(`Positive_Graph-ZDRR.tex`, Remark 3.3, lines 1114--1116). -/
theorem zeroDivisorRealRank_eq_zero_of_hasRealRankZero {A : Type*} [CStarAlgebra A]
    (h : CStarAlgebra.HasRealRankZero A) : zeroDivisorRealRank A = 0 :=
  le_antisymm ((zeroDivisorRealRank_le_realRank A).trans_eq
    ((realRank_eq_zero_iff_hasRealRankZero A).mpr h)) zero_le

/-- Every von Neumann algebra has $ZDRR(M) = 0$ (`Positive_Graph-ZDRR.tex`, Remark 3.3,
lines 1116--1117). -/
theorem zeroDivisorRealRank_vonNeumannAlgebra_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    zeroDivisorRealRank M = 0 :=
  zeroDivisorRealRank_eq_zero_of_hasRealRankZero M.hasRealRankZero

private theorem hasZeroDivisorRealRankLE_of_starAlgEquiv {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (f : A ≃⋆ₐ[ℂ] B) {n : ℕ} (hA : HasZeroDivisorRealRankLE A n) :
    HasZeroDivisorRealRankLE B n := by
  have hf_iso : Isometry f := StarAlgEquiv.isometry f
  intro a ha ε hε
  obtain ⟨b, hb_sa, hb_dist, hb_nzd⟩ := hA (fun i ↦ f.symm (a i))
    (fun i ↦ (ha i).map f.symm) ε hε
  refine ⟨fun i ↦ f (b i), fun i ↦ (hb_sa i).map f, fun i ↦ ?_, ?_⟩
  · have hnorm : ‖a i - f (b i)‖ = ‖f.symm (a i) - b i‖ := by
      simpa [dist_eq_norm, f.apply_symm_apply] using hf_iso.dist_eq (f.symm (a i)) (b i)
    rw [hnorm]; exact hb_dist i
  · intro y hy
    have hy' : (∑ i : Fin (n + 1), b i ^ 2) * f.symm y = 0 ∨
        f.symm y * (∑ i : Fin (n + 1), b i ^ 2) = 0 := by
      rcases hy with h1 | h2
      · left
        have hmap : f ((∑ i : Fin (n + 1), b i ^ 2) * f.symm y) = 0 := by
          rw [map_mul, map_sum, f.apply_symm_apply]
          simpa [map_pow] using h1
        exact (map_eq_zero_iff f f.injective).mp hmap
      · right
        have hmap : f (f.symm y * ∑ i : Fin (n + 1), b i ^ 2) = 0 := by
          rw [map_mul, map_sum, f.apply_symm_apply]
          simpa [map_pow] using h2
        exact (map_eq_zero_iff f f.injective).mp hmap
    exact (map_eq_zero_iff f.symm f.symm.injective).mp (hb_nzd (f.symm y) hy')

/-- Invariance of `HasZeroDivisorRealRankLE` under $*$-isomorphisms. -/
theorem StarAlgEquiv.hasZeroDivisorRealRankLE_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) {n : ℕ} :
    HasZeroDivisorRealRankLE A n ↔ HasZeroDivisorRealRankLE B n :=
  ⟨hasZeroDivisorRealRankLE_of_starAlgEquiv e, hasZeroDivisorRealRankLE_of_starAlgEquiv e.symm⟩

/-- Invariance of `zeroDivisorRealRank` under $*$-isomorphisms. -/
theorem StarAlgEquiv.zeroDivisorRealRank_eq {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : zeroDivisorRealRank A = zeroDivisorRealRank B := by
  simp_rw [zeroDivisorRealRank_def, StarAlgEquiv.hasZeroDivisorRealRankLE_iff e]

private theorem hasRealRankLE_of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A ≃⋆ₐ[ℂ] B) {n : ℕ} (hA : HasRealRankLE A n) : HasRealRankLE B n := by
  have hf_iso : Isometry f := StarAlgEquiv.isometry f
  intro a ha ε hε
  obtain ⟨b, hb_sa, hb_dist, hb_unit⟩ := hA (fun i ↦ f.symm (a i))
    (fun i ↦ (ha i).map f.symm) ε hε
  refine ⟨fun i ↦ f (b i), fun i ↦ (hb_sa i).map f, fun i ↦ ?_, ?_⟩
  · have hnorm : ‖a i - f (b i)‖ = ‖f.symm (a i) - b i‖ := by
      simpa [dist_eq_norm, f.apply_symm_apply] using hf_iso.dist_eq (f.symm (a i)) (b i)
    rw [hnorm]; exact hb_dist i
  · have hmap : f (∑ i : Fin (n + 1), b i ^ 2) = ∑ i : Fin (n + 1), f (b i) ^ 2 := by
      simp [map_sum, map_pow]
    rw [← hmap]
    exact hb_unit.map f

/-- Invariance of `HasRealRankLE` under $*$-isomorphisms. -/
theorem StarAlgEquiv.hasRealRankLE_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) {n : ℕ} :
    HasRealRankLE A n ↔ HasRealRankLE B n :=
  ⟨hasRealRankLE_of_starAlgEquiv e, hasRealRankLE_of_starAlgEquiv e.symm⟩

/-- Invariance of `realRank` under $*$-isomorphisms. -/
theorem StarAlgEquiv.realRank_eq {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : realRank A = realRank B := by
  simp_rw [realRank_def, StarAlgEquiv.hasRealRankLE_iff e]

/-- In $C(X, \mathbb{C})$ for a compact Hausdorff space $X$, a continuous function $f \in C(X)$ is
a non-zero-divisor if and only if its zero set $\{x \in X \mid f(x) = 0\}$ has empty interior
(`Positive_Graph-ZDRR.tex`, lines 823--828 and 889--894). -/
theorem isNonZeroDivisor_continuousMap_iff_interior_zeroSet_eq_empty {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (f : C(X, ℂ)) :
    IsNonZeroDivisor f ↔ interior {x : X | f x = 0} = ∅ := by
  refine ⟨fun hf ↦ eq_empty_iff_forall_notMem.mpr fun x₀ hx₀ ↦ ?_, fun hint g hfg ↦ ?_⟩
  · have hopen : IsOpen (interior {x : X | f x = 0}) := isOpen_interior
    obtain ⟨ψ, hψ_zero, hψ_one, _⟩ := exists_continuous_zero_one_of_isClosed
      hopen.isClosed_compl isClosed_singleton
      (disjoint_compl_left_iff_subset.mpr (singleton_subset_iff.mpr hx₀))
    let g : C(X, ℂ) := ⟨fun x ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
    have hfg : f * g = 0 := by
      ext x
      change f x * (ψ x : ℂ) = 0
      by_cases hx : x ∈ interior {x : X | f x = 0}
      · rw [interior_subset hx, zero_mul]
      · have hψx : ψ x = 0 := by simpa using hψ_zero hx
        rw [hψx, Complex.ofReal_zero, mul_zero]
    have hg0 : g = 0 := hf g (Or.inl hfg)
    have h10 : (1 : ℂ) = 0 := by
      have hval := congrFun (congrArg DFunLike.coe hg0) x₀
      have hψx₀ : ψ x₀ = 1 := by simpa using hψ_one (mem_singleton x₀)
      simp [g, hψx₀] at hval
    exact one_ne_zero h10
  · have hmul : f * g = 0 := hfg.elim id fun hgf ↦ by rw [mul_comm, hgf]
    by_contra hg_ne
    have hex : ∃ x₀ : X, g x₀ ≠ 0 := by
      by_contra! hall
      exact hg_ne (ContinuousMap.ext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    let U : Set X := {x : X | g x ≠ 0}
    have hUo : IsOpen U := isOpen_ne_fun g.continuous continuous_const
    have hU_sub : U ⊆ {x : X | f x = 0} := fun x hxU ↦ by
      have hprod : f x * g x = 0 := congrFun (congrArg DFunLike.coe hmul) x
      exact (mul_eq_zero.mp hprod).resolve_right hxU
    have hx₀_int : x₀ ∈ interior {x : X | f x = 0} :=
      mem_interior.mpr ⟨U, hU_sub, hUo, hx₀⟩
    rw [hint] at hx₀_int
    exact hx₀_int

end ZeroDivisorRealRank

end Papers.arxiv_2610_15160

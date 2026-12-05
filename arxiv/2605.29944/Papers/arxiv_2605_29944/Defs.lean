module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Quadratic Sums-of-Powers and Rank-Width Decompositions

This module defines the graph-width and sum-of-powers carriers of arXiv:2605.29944
("Quadratic Sums-of-Powers for Fixed-Parameter Tractable Quantum-Circuit Simulation",
Sections 2.1, 3.1, and 4.1):

## Main definitions

* `omegaRoot`: the primitive `r`-th root of unity `ω_r = exp(2πi / r)` via `ZMod.stdAddChar 1`.
* `QuadraticSop`: a general quadratic sum-of-powers instance `(G, r, c, b, R)` with even positive
  modulus `r` and edge coefficient `η = r / 2` (eq. `eq:sop`, Definition `def:sopcount`).
* `QuadraticSop.phasePoly`, `QuadraticSop.sopCount`, `QuadraticSop.sopSum`,
  `QuadraticSop.sopValue`: the quadratic phase polynomial `f(x) ∈ ZMod r`, residue counts `N_j`,
  unnormalized sum, and normalized amplitude `Z`.
* `linearPrefix`, `linearLayoutWidth`, `HasLinearRankwidthLe`, `linearRankwidth`: linear
  rank-width `lrw(G)` (Section 2.1).
* `RootedBinTree`, `RootedRankDecomp`: rooted binary rank-decompositions of a finite simple graph
  (Section 4.1).
-/

public section

namespace Papers.arxiv_2605_29944

/-! ### 1. Roots of Unity and Quadratic Sums-of-Powers (Definition `def:sopcount`, `eq:sop`) -/

/-- The primitive `r`-th root of unity `ω_r = exp(2πi / r)`, realized via `ZMod.stdAddChar 1`. -/
noncomputable def omegaRoot (r : ℕ) [NeZero r] : ℂ :=
  ZMod.stdAddChar (1 : ZMod r)

/-- Formula relating `omegaRoot r` to `ZMod.stdAddChar 1`. -/
theorem omegaRoot_eq (r : ℕ) [NeZero r] : omegaRoot r = ZMod.stdAddChar (1 : ZMod r) := by
  rfl

/-- Raising `ω_r` to the power `k.val` agrees with `ZMod.stdAddChar k`. -/
theorem stdAddChar_eq_omegaRoot_pow (r : ℕ) [NeZero r] (k : ZMod r) :
    ZMod.stdAddChar k = omegaRoot r ^ k.val := by
  have hk : k = k.val • (1 : ZMod r) := by simp
  conv_lhs => rw [hk]
  rw [AddChar.map_nsmul_eq_pow, omegaRoot]

/-- `ω_r` has complex norm `1`. -/
@[simp]
theorem norm_omegaRoot (r : ℕ) [NeZero r] : ‖omegaRoot r‖ = 1 := by
  rw [omegaRoot, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Every value of `ZMod.stdAddChar` has complex norm `1`. -/
theorem norm_stdAddChar (r : ℕ) [NeZero r] (k : ZMod r) :
    ‖ZMod.stdAddChar k‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- For an even positive modulus `r`, `ω_r ^ (r / 2) = -1`. -/
theorem stdAddChar_half_eq_neg_one {r : ℕ} [NeZero r] (hr : Even r) :
    ZMod.stdAddChar ((r / 2 : ℕ) : ZMod r) = -1 := by
  obtain ⟨m, rfl⟩ := hr
  have hm_ne : m ≠ 0 := by
    intro hm
    exact NeZero.ne (m + m) (by omega)
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  have hcast : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ)) / ((m + m : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    push_cast
    field_simp [hmC]
    ring
  rw [hcast, Complex.exp_pi_mul_I]

/-- Explicit value `ω_8 = exp(iπ / 4)` for the `T` gate phase. -/
theorem omegaRoot_eight_eq_exp :
    omegaRoot 8 = Complex.exp (Complex.I * Real.pi / 4) := by
  rw [omegaRoot]
  have h1 : (1 : ZMod 8) = ((1 : ℤ) : ZMod 8) := by simp
  rw [h1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- `ZMod.stdAddChar (2 : ZMod 8) = I`. -/
theorem stdAddChar_two_zmod8 : ZMod.stdAddChar (2 : ZMod 8) = Complex.I := by
  have h2 : (2 : ZMod 8) = ((2 : ℤ) : ZMod 8) := by simp
  rw [h2, ZMod.stdAddChar_coe]
  have harg : (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ)) / ((8 : ℕ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

/-- A general quadratic sum-of-powers instance (eq. `eq:sop`, Definition `def:sopcount`):
an even positive modulus `r`, a simple graph `G` on `V`, constant phase `c ∈ ZMod r`,
linear coefficients `b : V → ZMod r`, and normalization scalar `normFactor`. -/
@[ext]
structure QuadraticSop (V : Type*) (r : ℕ) where
  /-- The underlying SOP variable graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Positivity of the modulus `r`. -/
  modulus_pos : 0 < r
  /-- Parity of the modulus `r`, ensuring `η = r / 2` satisfies `2η = r`. -/
  modulus_even : Even r
  /-- Constant phase term `c ∈ ZMod r`. -/
  constTerm : ZMod r
  /-- Linear phase coefficients `b_v ∈ ZMod r`. -/
  linearCoeff : V → ZMod r
  /-- Normalization denominator `R` in `Z = (1 / R) ∑ ω_r^{f(x)}`. -/
  normFactor : ℂ

namespace QuadraticSop

/-- Positivity of `r` supplies `NeZero r` from an instance `I : QuadraticSop V r`. -/
theorem neZero_modulus {V : Type*} {r : ℕ} (I : QuadraticSop V r) : NeZero r :=
  ⟨Nat.ne_of_gt I.modulus_pos⟩

/-- The canonical half-modulus edge coefficient `η = r / 2` in `ZMod r`. -/
def edgeCoeff {V : Type*} {r : ℕ} (_I : QuadraticSop V r) : ZMod r :=
  ((r / 2 : ℕ) : ZMod r)

/-- Explicit cast formula for `edgeCoeff`. -/
theorem edgeCoeff_eq {V : Type*} {r : ℕ} (I : QuadraticSop V r) :
    I.edgeCoeff = ((r / 2 : ℕ) : ZMod r) := by
  rfl

/-- Twice the edge coefficient vanishes modulo `r`: `η + η = 0`. -/
theorem edgeCoeff_add_self {V : Type*} {r : ℕ} (I : QuadraticSop V r) :
    I.edgeCoeff + I.edgeCoeff = 0 := by
  obtain ⟨m, hm⟩ := I.modulus_even
  have h2 : r / 2 + r / 2 = r := by omega
  rw [edgeCoeff, ← Nat.cast_add, h2, ZMod.natCast_self]

/-- Multiplying `η` by any natural number `k` depends only on `k % 2`. -/
theorem edgeCoeff_mul_natCast_mod_two {V : Type*} {r : ℕ} (I : QuadraticSop V r) (k : ℕ) :
    I.edgeCoeff * (k : ZMod r) = I.edgeCoeff * ((k % 2 : ℕ) : ZMod r) := by
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_lhs => rw [hdiv]
  push_cast
  have h2 : I.edgeCoeff * 2 = 0 := by
    rw [mul_two]
    exact I.edgeCoeff_add_self
  rw [mul_add, ← mul_assoc, h2, zero_mul, zero_add]

/-- `ω_r^{η} = -1`. -/
theorem stdAddChar_edgeCoeff {V : Type*} {r : ℕ} [NeZero r] (I : QuadraticSop V r) :
    ZMod.stdAddChar I.edgeCoeff = -1 :=
  stdAddChar_half_eq_neg_one I.modulus_even

/-- The quadratic phase polynomial `f(x) = c + ∑_v b_v x_v + η ∑_{u~v} x_u x_v` in `ZMod r`. -/
noncomputable def phasePoly {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r)
    (x : V → Bool) : ZMod r := by
  classical
  exact I.constTerm
    + ∑ v : V, (if x v then I.linearCoeff v else 0)
    + I.edgeCoeff *
        ((I.graph.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ x u && x v,
          fun _ _ ↦ Bool.and_comm _ _⟩ e).card : ZMod r)

/-- Explicit expansion of `QuadraticSop.phasePoly` for any decidable adjacency on `I.graph`. -/
theorem phasePoly_eq {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r)
    [DecidableRel I.graph.Adj] (x : V → Bool) :
    I.phasePoly x =
      I.constTerm
      + ∑ v : V, (if x v then I.linearCoeff v else 0)
      + I.edgeCoeff *
          ((I.graph.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ x u && x v,
            fun _ _ ↦ Bool.and_comm _ _⟩ e).card : ZMod r) := by
  classical
  unfold phasePoly
  congr 2
  congr 1
  congr 1
  ext e
  simp

/-- The residue count `N_j = #{x ∈ {0,1}^V | f(x) = j}` (Definition `def:sopcount`). -/
noncomputable def sopCount {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r)
    (j : ZMod r) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : V → Bool ↦ I.phasePoly x = j).card

/-- Explicit cardinality characterization of `QuadraticSop.sopCount`. -/
theorem sopCount_eq_card {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (I : QuadraticSop V r)
    (j : ZMod r) :
    I.sopCount j = (Finset.univ.filter fun x : V → Bool ↦ I.phasePoly x = j).card := by
  unfold sopCount
  congr 1
  ext x
  simp

/-- The unnormalized SOP sum `∑_{x ∈ {0,1}^V} ω_r^{f(x)}`. -/
noncomputable def sopSum {V : Type*} [Fintype V] {r : ℕ} [NeZero r] (I : QuadraticSop V r) : ℂ := by
  classical
  exact ∑ x : V → Bool, ZMod.stdAddChar (I.phasePoly x)

/-- Explicit sum characterization of `QuadraticSop.sopSum`. -/
theorem sopSum_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) :
    I.sopSum = ∑ x : V → Bool, ZMod.stdAddChar (I.phasePoly x) := by
  unfold sopSum
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- The SOP value `Z = (1 / R) ∑_{x ∈ {0,1}^V} ω_r^{f(x)}` (eq. `eq:sop`). -/
noncomputable def sopValue {V : Type*} [Fintype V] {r : ℕ} [NeZero r] (I : QuadraticSop V r) : ℂ :=
  I.normFactor⁻¹ * I.sopSum

/-- Formula for `QuadraticSop.sopValue`. -/
theorem sopValue_eq {V : Type*} [Fintype V] {r : ℕ} [NeZero r] (I : QuadraticSop V r) :
    I.sopValue = I.normFactor⁻¹ * I.sopSum := by
  rfl

/-- Grouping assignments by residue recovers `sopSum` from the `SopCount` vector `N_j`. -/
theorem sopSum_eq_sum_sopCount {V : Type*} [Fintype V] {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) :
    I.sopSum = ∑ j : ZMod r, (I.sopCount j : ℂ) * ZMod.stdAddChar j := by
  classical
  unfold sopSum
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (V → Bool))) (t := (Finset.univ : Finset (ZMod r)))
    (g := I.phasePoly) (f := fun x ↦ ZMod.stdAddChar (I.phasePoly x))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x ↦ I.phasePoly x = j),
      ZMod.stdAddChar (I.phasePoly x) =
      ∑ _x ∈ Finset.univ.filter (fun x ↦ I.phasePoly x = j), ZMod.stdAddChar j :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Recovering the SOP value `Z` from the residue counts `N_j` (eq. after Definition 1). -/
theorem sopValue_eq_sum_sopCount {V : Type*} [Fintype V] {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) :
    I.sopValue =
      I.normFactor⁻¹ * ∑ j : ZMod r, (I.sopCount j : ℂ) * ZMod.stdAddChar j := by
  rw [sopValue_eq, sopSum_eq_sum_sopCount]

/-- The residue counts sum to `2 ^ |V|`. -/
theorem sum_sopCount {V : Type*} [Fintype V] {r : ℕ} [NeZero r] (I : QuadraticSop V r) :
    ∑ j : ZMod r, I.sopCount j = 2 ^ Fintype.card V := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (V → Bool))) (t := (Finset.univ : Finset (ZMod r)))
    (g := I.phasePoly)
  simpa [sopCount] using h

end QuadraticSop

/-! ### 2. Linear Rank-Width (Section 2.1) -/

/-- The prefix set `{π j | j.val < i}` of a linear vertex ordering `π : Fin n ≃ V`. -/
def linearPrefix {V : Type*} {n : ℕ} (π : Fin n ≃ V) (i : ℕ) : Set V :=
  {v : V | (π.symm v).val < i}

/-- Membership in `linearPrefix`. -/
@[simp]
theorem mem_linearPrefix_iff {V : Type*} {n : ℕ} (π : Fin n ≃ V) (i : ℕ) (v : V) :
    v ∈ linearPrefix π i ↔ (π.symm v).val < i := by
  rfl

/-- Width of a linear layout `π : Fin n ≃ V` of a finite graph `G`:
`max_{1 ≤ i < n} ρ_G({v_1, ..., v_i})` (Section 2.1). Since `ρ_G(∅) = ρ_G(V) = 0`, taking the
supremum over all `i : Fin (n + 1)` gives the exact same value. -/
noncomputable def linearLayoutWidth {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (π : Fin n ≃ V) : ℕ :=
  Finset.univ.sup fun i : Fin (n + 1) ↦ G.cutRank (linearPrefix π i.val)

/-- Threshold characterization of `linearLayoutWidth G π ≤ k`. -/
theorem linearLayoutWidth_le_iff {V : Type*} {n : ℕ}
    {G : SimpleGraph V} {π : Fin n ≃ V} {k : ℕ} :
    linearLayoutWidth G π ≤ k ↔ ∀ i : Fin (n + 1), G.cutRank (linearPrefix π i.val) ≤ k := by
  rw [linearLayoutWidth, Finset.sup_le_iff]
  simp

/-- Every prefix cut-rank is at most `linearLayoutWidth`. -/
theorem cutRank_linearPrefix_le_linearLayoutWidth {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (π : Fin n ≃ V) (i : Fin (n + 1)) :
    G.cutRank (linearPrefix π i.val) ≤ linearLayoutWidth G π :=
  linearLayoutWidth_le_iff.mp le_rfl i

/-- `G` has linear rank-width at most `k` if there exists a linear ordering `π : Fin n ≃ V` whose
prefix cuts all have binary cut-rank at most `k`. -/
def HasLinearRankwidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (π : Fin n ≃ V), linearLayoutWidth G π ≤ k

/-- Characterization of `HasLinearRankwidthLe`. -/
theorem hasLinearRankwidthLe_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasLinearRankwidthLe G k ↔ ∃ (n : ℕ) (π : Fin n ≃ V), linearLayoutWidth G π ≤ k := by
  rfl

/-- Width monotonicity of `HasLinearRankwidthLe`. -/
theorem HasLinearRankwidthLe.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (h : HasLinearRankwidthLe G k) (hkl : k ≤ l) : HasLinearRankwidthLe G l := by
  obtain ⟨n, π, hπ⟩ := h
  exact ⟨n, π, hπ.trans hkl⟩

/-- The linear rank-width `lrw(G)` of a finite simple graph `G` (Section 2.1). -/
noncomputable def linearRankwidth {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasLinearRankwidthLe G k}

/-- Every finite graph admits a linear layout of width at most `Nat.card V`. -/
theorem hasLinearRankwidthLe_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasLinearRankwidthLe G (Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, (Fintype.equivFin V).symm, linearLayoutWidth_le_iff.mpr fun i ↦ ?_⟩
  exact (G.cutRank_le_ncard _).trans (Set.ncard_le_card _)

/-- Every finite graph achieves `HasLinearRankwidthLe G (linearRankwidth G)`. -/
theorem hasLinearRankwidthLe_linearRankwidth {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasLinearRankwidthLe G (linearRankwidth G) := by
  rw [linearRankwidth]
  exact Nat.sInf_mem (s := {k : ℕ | HasLinearRankwidthLe G k})
    ⟨Nat.card V, hasLinearRankwidthLe_natCard G⟩

/-- Characterization of `linearRankwidth G ≤ k`. -/
theorem linearRankwidth_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    linearRankwidth G ≤ k ↔ HasLinearRankwidthLe G k := by
  constructor
  · intro h
    exact (hasLinearRankwidthLe_linearRankwidth G).mono h
  · intro h
    rw [linearRankwidth]
    exact Nat.sInf_le h

private theorem iso_hasLinearRankwidthLe_imp {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HasLinearRankwidthLe G k) : HasLinearRankwidthLe H k := by
  obtain ⟨n, π, hπ⟩ := h
  refine ⟨n, π.trans e.toEquiv, linearLayoutWidth_le_iff.mpr fun i ↦ ?_⟩
  have himg : e '' linearPrefix π i.val = linearPrefix (π.trans e.toEquiv) i.val := by
    ext b
    simp only [Set.mem_image, mem_linearPrefix_iff, Equiv.symm_trans_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [show e.toEquiv.symm (e a) = a from e.symm_apply_apply a]
      exact ha
    · intro hb
      exact ⟨e.symm b, hb, e.apply_symm_apply b⟩
  rw [← himg, SimpleGraph.cutRank_def, e.cutRankOver_image, ← SimpleGraph.cutRank_def]
  exact linearLayoutWidth_le_iff.mp hπ i

/-- Graph isomorphism invariance of `HasLinearRankwidthLe`. -/
theorem iso_hasLinearRankwidthLe_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    HasLinearRankwidthLe G k ↔ HasLinearRankwidthLe H k :=
  ⟨iso_hasLinearRankwidthLe_imp e, iso_hasLinearRankwidthLe_imp e.symm⟩

/-- Graph isomorphism invariance of `linearRankwidth`. -/
theorem iso_linearRankwidth_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    linearRankwidth G = linearRankwidth H :=
  le_antisymm
    (linearRankwidth_le_iff.mpr
      ((iso_hasLinearRankwidthLe_iff e).mpr (hasLinearRankwidthLe_linearRankwidth H)))
    (linearRankwidth_le_iff.mpr
      ((iso_hasLinearRankwidthLe_iff e).mp (hasLinearRankwidthLe_linearRankwidth G)))

/-! ### 3. Rooted Binary Rank-Decompositions (Section 4.1) -/

/-- A full rooted binary tree with leaves labelled by `V` (Section 4.1). -/
inductive RootedBinTree (V : Type*) : Type _
  /-- A leaf labelled by vertex `v : V`. -/
  | leaf (v : V)
  /-- An internal join node with left and right subtrees. -/
  | join (left right : RootedBinTree V)

namespace RootedBinTree

/-- The list of leaf labels in left-to-right order. -/
def leafList {V : Type*} : RootedBinTree V → List V
  | .leaf v => [v]
  | .join l r => l.leafList ++ r.leafList

@[simp]
theorem leafList_leaf {V : Type*} (v : V) : (RootedBinTree.leaf v).leafList = [v] := by rfl

@[simp]
theorem leafList_join {V : Type*} (l r : RootedBinTree V) :
    (RootedBinTree.join l r).leafList = l.leafList ++ r.leafList := by rfl

/-- The set `X_u ⊆ V` of vertices in the subtree rooted at `u`. -/
def leafSet {V : Type*} : RootedBinTree V → Set V
  | .leaf v => {v}
  | .join l r => l.leafSet ∪ r.leafSet

@[simp]
theorem leafSet_leaf {V : Type*} (v : V) : (RootedBinTree.leaf v).leafSet = {v} := by rfl

@[simp]
theorem leafSet_join {V : Type*} (l r : RootedBinTree V) :
    (RootedBinTree.join l r).leafSet = l.leafSet ∪ r.leafSet := by rfl

/-- Membership in `leafSet` equals membership in `leafList`. -/
theorem mem_leafSet_iff_mem_leafList {V : Type*} (t : RootedBinTree V) (v : V) :
    v ∈ t.leafSet ↔ v ∈ t.leafList := by
  induction t with
  | leaf w => simp
  | join l r ihl ihr => simp [ihl, ihr]

/-- Number of leaves of a rooted binary tree. -/
def leafCount {V : Type*} : RootedBinTree V → ℕ
  | .leaf _ => 1
  | .join l r => l.leafCount + r.leafCount

@[simp]
theorem leafCount_leaf {V : Type*} (v : V) : (RootedBinTree.leaf v).leafCount = 1 := by rfl

@[simp]
theorem leafCount_join {V : Type*} (l r : RootedBinTree V) :
    (RootedBinTree.join l r).leafCount = l.leafCount + r.leafCount := by rfl

/-- Total number of nodes (leaves + internal joins) of a rooted binary tree. -/
def nodeCount {V : Type*} : RootedBinTree V → ℕ
  | .leaf _ => 1
  | .join l r => l.nodeCount + r.nodeCount + 1

@[simp]
theorem nodeCount_leaf {V : Type*} (v : V) : (RootedBinTree.leaf v).nodeCount = 1 := by rfl

@[simp]
theorem nodeCount_join {V : Type*} (l r : RootedBinTree V) :
    (RootedBinTree.join l r).nodeCount = l.nodeCount + r.nodeCount + 1 := by rfl

/-- Number of internal join nodes of a rooted binary tree. -/
def internalCount {V : Type*} : RootedBinTree V → ℕ
  | .leaf _ => 0
  | .join l r => l.internalCount + r.internalCount + 1

@[simp]
theorem internalCount_leaf {V : Type*} (v : V) : (RootedBinTree.leaf v).internalCount = 0 := by rfl

@[simp]
theorem internalCount_join {V : Type*} (l r : RootedBinTree V) :
    (RootedBinTree.join l r).internalCount = l.internalCount + r.internalCount + 1 := by rfl

/-- Depth (height) of a rooted binary tree (`0` at a leaf). -/
def depth {V : Type*} : RootedBinTree V → ℕ
  | .leaf _ => 0
  | .join l r => max l.depth r.depth + 1

@[simp]
theorem depth_leaf {V : Type*} (v : V) : (RootedBinTree.leaf v).depth = 0 := by rfl

@[simp]
theorem depth_join {V : Type*} (l r : RootedBinTree V) :
    (RootedBinTree.join l r).depth = max l.depth r.depth + 1 := by rfl

/-- `leafList.length = leafCount`. -/
theorem length_leafList {V : Type*} (t : RootedBinTree V) : t.leafList.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | join l r ihl ihr => simp [ihl, ihr]

/-- Every rooted binary tree has at least one leaf. -/
theorem one_le_leafCount {V : Type*} (t : RootedBinTree V) : 1 ≤ t.leafCount := by
  induction t with
  | leaf _ => exact le_rfl
  | join l _ ihl _ => simp only [leafCount_join]; omega

/-- A full rooted binary tree with `n` leaves has `2n - 1` total nodes. -/
theorem nodeCount_eq_two_mul_leafCount_sub_one {V : Type*} (t : RootedBinTree V) :
    t.nodeCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf _ => rfl
  | join l r ihl ihr =>
    have hl := l.one_le_leafCount
    have hr := r.one_le_leafCount
    simp only [nodeCount_join, leafCount_join]
    omega

/-- A full rooted binary tree with `n` leaves has `n - 1` internal join nodes. -/
theorem internalCount_eq_leafCount_sub_one {V : Type*} (t : RootedBinTree V) :
    t.internalCount = t.leafCount - 1 := by
  induction t with
  | leaf _ => rfl
  | join l r ihl ihr =>
    have hl := l.one_le_leafCount
    have hr := r.one_le_leafCount
    simp only [internalCount_join, leafCount_join]
    omega

/-- Maximum cut-rank over all subtrees of `t` in `G`. -/
noncomputable def cutWidth {V : Type*} [Finite V] (G : SimpleGraph V) : RootedBinTree V → ℕ
  | .leaf v => G.cutRank {v}
  | .join l r => max (G.cutRank (l.leafSet ∪ r.leafSet)) (max (l.cutWidth G) (r.cutWidth G))

@[simp]
theorem cutWidth_leaf {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    (RootedBinTree.leaf v).cutWidth G = G.cutRank {v} := by rfl

@[simp]
theorem cutWidth_join {V : Type*} [Finite V] (G : SimpleGraph V) (l r : RootedBinTree V) :
    (RootedBinTree.join l r).cutWidth G =
      max (G.cutRank (l.leafSet ∪ r.leafSet)) (max (l.cutWidth G) (r.cutWidth G)) := by rfl

/-- Every node's cut-rank is bounded by the tree's `cutWidth`. -/
theorem cutRank_le_cutWidth {V : Type*} [Finite V] (G : SimpleGraph V) (t : RootedBinTree V) :
    G.cutRank t.leafSet ≤ t.cutWidth G := by
  cases t with
  | leaf v => exact le_rfl
  | join l r => exact le_max_left _ _

end RootedBinTree

/-- A rooted binary rank-decomposition of a finite simple graph `G` (Section 4.1):
a full rooted binary tree whose leaves are in bijection with `V`. -/
structure RootedRankDecomp {V : Type*} [Finite V] (G : SimpleGraph V) where
  /-- The underlying rooted binary tree with leaves in `V`. -/
  tree : RootedBinTree V
  /-- Every vertex appears at most once as a leaf. -/
  nodup : tree.leafList.Nodup
  /-- Every vertex of `V` appears as a leaf. -/
  complete : ∀ v : V, v ∈ tree.leafList

namespace RootedRankDecomp

/-- The width of a rooted rank-decomposition: maximum cut-rank over all subtrees. -/
noncomputable def width {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : RootedRankDecomp G) : ℕ :=
  D.tree.cutWidth G

/-- Explicit formula for `RootedRankDecomp.width`. -/
theorem width_eq {V : Type*} [Finite V] {G : SimpleGraph V} (D : RootedRankDecomp G) :
    D.width = D.tree.cutWidth G := by
  rfl

/-- The root's leaf set is the full vertex set `Set.univ`. -/
theorem leafSet_eq_univ {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : RootedRankDecomp G) : D.tree.leafSet = Set.univ := by
  ext v
  simp [D.tree.mem_leafSet_iff_mem_leafList, D.complete v]

/-- The number of leaves equals `Fintype.card V`. -/
theorem leafCount_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : RootedRankDecomp G) : D.tree.leafCount = Fintype.card V := by
  classical
  rw [← D.tree.length_leafList, ← List.toFinset_card_of_nodup D.nodup]
  congr 1
  ext v
  simp [D.complete v]

/-- The total number of nodes in a rooted rank-decomposition is `2 * |V| - 1`. -/
theorem nodeCount_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : RootedRankDecomp G) : D.tree.nodeCount = 2 * Fintype.card V - 1 := by
  rw [D.tree.nodeCount_eq_two_mul_leafCount_sub_one, D.leafCount_eq_card]

end RootedRankDecomp

end Papers.arxiv_2605_29944

end

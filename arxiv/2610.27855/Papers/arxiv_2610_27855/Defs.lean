module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olesia Zavarzina,
   "Plasticity of the unit sphere of the space $c_0$", arXiv:2610.27855,
   https://arxiv.org/abs/2610.27855v1. Original paper copyright (c) 2026 Olesia Zavarzina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.BallSphere
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Structural Subsets and Signed Coordinate Permutations on the Unit Sphere of $c_0$

This module develops the structural subsets of the unit sphere `Metric.sphere (0 : C₀(I, ℝ)) 1` of
the discrete space `C₀(I, ℝ)` of real families vanishing at infinity (specializing at `I = ℕ` to
the classical real sequence space $c_0$) together with its signed coordinate permutation
automorphisms, following Olesia Zavarzina, "Plasticity of the unit sphere of the space $c_0$".

## Main declarations

* `sphere_norm_eq_one`, `sphere_coe_ne_zero`, `abs_apply_le_one`, `nonempty_of_sphere`,
  `exists_abs_apply_eq_one`, `support_sphere_nonempty`, `sphere_dist_eq_norm_sub`,
  `abs_sub_apply_le_dist`: norm, supremum attainment, support, and distance helpers on
  `Metric.sphere (0 : C₀(I, ℝ)) 1`.
* `finiteSupportSphere`: the subset $S_{c_0}^*$ of elements on the unit sphere with finite
  support.
* `indicatorSphere`: coordinate truncation of a unit-sphere vector onto an index set retaining at
  least one coordinate of modulus $1$.
* `dense_finiteSupportSphere` and `exists_mem_finiteSupportSphere_dist_lt_and_apply_eq`: density of
  $S_{c_0}^*$ in $S_{c_0}$, including coordinate-preserving approximation at any chosen index.
* `basisSphere` and `signedBasisSet`: the standard coordinate unit vectors $e_n$ on the unit
  sphere and the signed basis set $E = \{\pm e_n\}$, together with singleton-support
  characterizations (`mem_signedBasisSet_iff_subsingleton_support`,
  `mem_signedBasisSet_iff_ncard_support_eq_one`) and canonical index/sign decomposition
  (`existsUnique_index_of_mem_signedBasisSet`, `eq_smul_single_of_mem_signedBasisSet`).
* `unitSupportSphere`: the subset $K$ of finitely supported unit-sphere vectors whose nonzero
  coordinates all have modulus $1$, with characterization
  `mem_unitSupportSphere_iff_forall_support` and inclusions $E \subseteq K \subseteq S_{c_0}^*$.
* `abs_eq_one_of_eq_one_or_neg_one`, `mul_self_eq_one_of_eq_one_or_neg_one`, `signedPermLIE`, and
  `signedPermSphere`: elementary $\pm 1$ sign helpers, the linear isometric automorphism $A$ of
  `C₀(I, ℝ)` associated to an index bijection $\sigma$ and sign family $\alpha : I \to \{-1, 1\}$,
  and its restriction $G$ as a bijective isometry of the unit sphere onto itself.

## Source correspondence

* Section 1 (`main.tex`, lines 101–115): unit sphere $S_{c_0}$ (`Metric.sphere (0 : C₀(I, ℝ)) 1`),
  attainment of $\max_n |x^n| = 1$ (`exists_abs_apply_eq_one`), dense finite-support subset
  $S_{c_0}^*$ (`finiteSupportSphere`, `dense_finiteSupportSphere`), standard unit vectors $e_n$
  (`basisSphere`), and signed basis set $E = \{\pm e_n\}$ (`signedBasisSet`,
  `signedBasisSet_subset_finiteSupportSphere`).
* Section 2 (`main.tex`, line 142 and lines 201–206): singleton-support characterization of $E$
  (`mem_signedBasisSet_iff_ncard_support_eq_one`), the signed coordinate permutation linear
  isometric automorphism $A$ (`signedPermLIE`), and its unit-sphere restriction $G$
  (`signedPermSphere`).
* Section 3 (`main.tex`, lines 240 and 246): unit-modulus finite-support set $K$
  (`unitSupportSphere`) and inclusion $E \subseteq K$ (`signedBasisSet_subset_unitSupportSphere`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27855

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

section UnitSphere

section Topological

variable {I : Type*} [TopologicalSpace I]

/-- Every element of the unit sphere of `C₀(I, ℝ)` has norm equal to `1`. -/
theorem sphere_norm_eq_one (x : Metric.sphere (0 : C₀(I, ℝ)) 1) : ‖(x : C₀(I, ℝ))‖ = 1 := by
  simp

/-- Every element of the unit sphere of `C₀(I, ℝ)` is nonzero in `C₀(I, ℝ)`. -/
theorem sphere_coe_ne_zero (x : Metric.sphere (0 : C₀(I, ℝ)) 1) : (x : C₀(I, ℝ)) ≠ 0 := by
  intro h
  have hnorm : ‖(x : C₀(I, ℝ))‖ = 1 := sphere_norm_eq_one x
  simp [h] at hnorm

/-- Every coordinate of an element on the unit sphere of `C₀(I, ℝ)` has absolute value at most
`1`. -/
theorem abs_apply_le_one (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (i : I) : |x.1 i| ≤ 1 := by
  simpa [Real.norm_eq_abs, sphere_norm_eq_one x] using norm_coe_le_norm x.1 i

/-- The existence of a vector on the unit sphere of `C₀(I, ℝ)` forces the index type `I` to be
nonempty. -/
theorem nonempty_of_sphere (x : Metric.sphere (0 : C₀(I, ℝ)) 1) : Nonempty I := by
  by_contra h
  rw [not_nonempty_iff] at h
  apply sphere_coe_ne_zero x
  ext i
  exact h.elim i

/-- The metric distance between two points on the unit sphere of `C₀(I, ℝ)` equals the norm of
their difference in `C₀(I, ℝ)`. -/
theorem sphere_dist_eq_norm_sub (x y : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    dist x y = ‖x.1 - y.1‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

/-- Every coordinate difference between two points on the unit sphere of `C₀(I, ℝ)` is bounded in
absolute value by their spherical distance. -/
theorem abs_sub_apply_le_dist (x y : Metric.sphere (0 : C₀(I, ℝ)) 1) (i : I) :
    |x.1 i - y.1 i| ≤ dist x y := by
  rw [sphere_dist_eq_norm_sub]
  simpa [Real.norm_eq_abs] using norm_coe_le_norm (x.1 - y.1) i

end Topological

section Discrete

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- Every element on the unit sphere of `C₀(I, ℝ)` attains absolute value `1` at some coordinate
index. -/
theorem exists_abs_apply_eq_one (x : Metric.sphere (0 : C₀(I, ℝ)) 1) : ∃ i : I, |x.1 i| = 1 := by
  have := nonempty_of_sphere x
  obtain ⟨i, hi⟩ := exists_norm_coe_eq_norm x.1
  exact ⟨i, by simpa [Real.norm_eq_abs, sphere_norm_eq_one x] using hi⟩

/-- Every element on the unit sphere of `C₀(I, ℝ)` has nonempty coordinate support. -/
theorem support_sphere_nonempty (x : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    (Function.support (x.1 : I → ℝ)).Nonempty := by
  obtain ⟨i, hi⟩ := exists_abs_apply_eq_one x
  refine ⟨i, ?_⟩
  rw [Function.mem_support]
  intro h0
  simp [h0] at hi

end Discrete

end UnitSphere

section FiniteSupportSphere

/-- The subset $S_{c_0}^*$ of the unit sphere of `C₀(I, ℝ)` consisting of all unit vectors with
finite coordinate support. -/
def finiteSupportSphere (I : Type*) [TopologicalSpace I] :
    Set (Metric.sphere (0 : C₀(I, ℝ)) 1) :=
  {x | (Function.support (x.1 : I → ℝ)).Finite}

section

variable {I : Type*} [TopologicalSpace I]

/-- Definitional expansion of `finiteSupportSphere`. -/
theorem finiteSupportSphere_def :
    finiteSupportSphere I =
      {x : Metric.sphere (0 : C₀(I, ℝ)) 1 | (Function.support (x.1 : I → ℝ)).Finite} :=
  (rfl)

@[simp, grind =]
theorem mem_finiteSupportSphere_iff {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    x ∈ finiteSupportSphere I ↔ (Function.support (x.1 : I → ℝ)).Finite :=
  Iff.rfl

/-- Membership in `finiteSupportSphere` is invariant under negation on the unit sphere. -/
theorem neg_mem_finiteSupportSphere_iff {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    -x ∈ finiteSupportSphere I ↔ x ∈ finiteSupportSphere I := by
  simp

section

variable [DiscreteTopology I]

private lemma indicatorCLM_mem_sphere (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (S : Set I)
    (hS : ∃ i ∈ S, |x.1 i| = 1) :
    indicatorCLM ℝ S x.1 ∈ Metric.sphere (0 : C₀(I, ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm ?_ ?_
  · exact (norm_indicatorCLM_apply_le S x.1).trans (sphere_norm_eq_one x).le
  · obtain ⟨i, hiS, hi⟩ := hS
    have hle := norm_coe_le_norm (indicatorCLM ℝ S x.1) i
    simpa [coe_indicatorCLM, Set.indicator_of_mem hiS, Real.norm_eq_abs, hi] using hle

/-- Coordinate truncation of a unit-sphere element `x` onto an index set `S` retaining at least
one coordinate where `|x i| = 1`, as an element of the unit sphere of `C₀(I, ℝ)`. -/
noncomputable def indicatorSphere (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (S : Set I)
    (hS : ∃ i ∈ S, |x.1 i| = 1) : Metric.sphere (0 : C₀(I, ℝ)) 1 :=
  ⟨indicatorCLM ℝ S x.1, indicatorCLM_mem_sphere x S hS⟩

/-- Underlying vector of `indicatorSphere`. -/
theorem indicatorSphere_def (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (S : Set I)
    (hS : ∃ i ∈ S, |x.1 i| = 1) :
    (indicatorSphere x S hS : C₀(I, ℝ)) = indicatorCLM ℝ S x.1 :=
  (rfl)

@[simp]
theorem coe_indicatorSphere (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (S : Set I)
    (hS : ∃ i ∈ S, |x.1 i| = 1) :
    (indicatorSphere x S hS : C₀(I, ℝ)) = indicatorCLM ℝ S x.1 :=
  (rfl)

theorem indicatorSphere_apply_of_mem (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {S : Set I}
    (hS : ∃ i ∈ S, |x.1 i| = 1) {j : I} (hj : j ∈ S) :
    (indicatorSphere x S hS).1 j = x.1 j := by
  simp [hj]

theorem indicatorSphere_apply_of_notMem (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {S : Set I}
    (hS : ∃ i ∈ S, |x.1 i| = 1) {j : I} (hj : j ∉ S) :
    (indicatorSphere x S hS).1 j = 0 := by
  simp [hj]

/-- Truncating a unit-sphere element onto a finite set `S` (containing a norm-attaining index)
produces an element of `finiteSupportSphere`. -/
theorem indicatorSphere_mem_finiteSupportSphere (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {S : Set I}
    (hS : ∃ i ∈ S, |x.1 i| = 1) (hfin : S.Finite) :
    indicatorSphere x S hS ∈ finiteSupportSphere I := by
  rw [mem_finiteSupportSphere_iff]
  refine hfin.subset fun j hj ↦ ?_
  rw [Function.mem_support] at hj
  by_contra hjS
  exact hj (indicatorSphere_apply_of_notMem x hS hjS)

/-- If every coordinate of `x` outside `S` has absolute value at most `C` (with `0 ≤ C`), then the
spherical distance from `indicatorSphere x S hS` to `x` is at most `C`. -/
theorem dist_indicatorSphere_le (x : Metric.sphere (0 : C₀(I, ℝ)) 1) {S : Set I}
    (hS : ∃ i ∈ S, |x.1 i| = 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i ∉ S, |x.1 i| ≤ C) :
    dist (indicatorSphere x S hS) x ≤ C := by
  rw [sphere_dist_eq_norm_sub]
  refine (norm_le hC0).2 fun i ↦ ?_
  by_cases hi : i ∈ S
  · simpa [hi] using hC0
  · simpa [hi, Real.norm_eq_abs] using hC i hi

/-- Coordinate-preserving finite-support approximation on the unit sphere: for every
`x ∈ Metric.sphere (0 : C₀(I, ℝ)) 1`, index `n : I`, and `ε > 0`, there exists an element
`z ∈ finiteSupportSphere I` within distance `ε` of `x` agreeing with `x` at coordinate `n`. -/
theorem exists_mem_finiteSupportSphere_dist_lt_and_apply_eq
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ finiteSupportSphere I, dist z x < ε ∧ z.1 n = x.1 n := by
  obtain ⟨i₀, hi₀⟩ := exists_abs_apply_eq_one x
  let S : Set I := {i | ¬|x.1 i| < ε / 2} ∪ {i₀, n}
  have hfin_base : {i : I | ¬|x.1 i| < ε / 2}.Finite := by
    have ht := NormedAddGroup.tendsto_nhds_zero.1 x.1.tendsto_cofinite (ε / 2) (half_pos hε)
    simpa only [eventually_cofinite, Real.norm_eq_abs] using ht
  have hfin : S.Finite := hfin_base.union ((Set.finite_singleton n).insert i₀)
  have hi₀S : i₀ ∈ S := Set.mem_union_right _ (by simp)
  have hnS : n ∈ S := Set.mem_union_right _ (by simp)
  have hS : ∃ i ∈ S, |x.1 i| = 1 := ⟨i₀, hi₀S, hi₀⟩
  refine ⟨indicatorSphere x S hS, indicatorSphere_mem_finiteSupportSphere x hS hfin, ?_,
    indicatorSphere_apply_of_mem x hS hnS⟩
  refine (dist_indicatorSphere_le x hS (half_pos hε).le fun i hi ↦ ?_).trans_lt (half_lt_self hε)
  have hnot : ¬¬|x.1 i| < ε / 2 := fun h ↦ hi (Set.mem_union_left _ h)
  exact (not_not.1 hnot).le

/-- The set `finiteSupportSphere I` of finitely supported unit vectors is dense in the unit sphere
of `C₀(I, ℝ)`. -/
theorem dense_finiteSupportSphere : Dense (finiteSupportSphere I) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have := nonempty_of_sphere x
  obtain ⟨n⟩ := ‹Nonempty I›
  obtain ⟨z, hz, hdist, -⟩ := exists_mem_finiteSupportSphere_dist_lt_and_apply_eq x n hε
  exact ⟨z, Metric.mem_ball.mpr hdist, hz⟩

end

end

end FiniteSupportSphere

section SignedBasis

section Decidable

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]

/-- The `n`-th standard unit coordinate vector `e_n` as an element of the unit sphere of
`C₀(I, ℝ)`. -/
noncomputable def basisSphere (n : I) : Metric.sphere (0 : C₀(I, ℝ)) 1 :=
  ⟨single n (1 : ℝ), by simp⟩

/-- Underlying vector of `basisSphere`. -/
theorem basisSphere_def (n : I) : (basisSphere n : C₀(I, ℝ)) = single n (1 : ℝ) :=
  (rfl)

@[simp]
theorem coe_basisSphere (n : I) : (basisSphere n : C₀(I, ℝ)) = single n (1 : ℝ) :=
  (rfl)

theorem basisSphere_apply (n j : I) : (basisSphere n).1 j = if j = n then 1 else 0 :=
  single_apply n j 1

theorem basisSphere_apply_self (n : I) : (basisSphere n).1 n = 1 := by
  simp

theorem basisSphere_apply_of_ne {n j : I} (h : j ≠ n) : (basisSphere n).1 j = 0 := by
  simp [h]

/-- The assignment `n ↦ basisSphere n` is injective. -/
theorem basisSphere_injective :
    Function.Injective (basisSphere : I → Metric.sphere (0 : C₀(I, ℝ)) 1) := by
  intro m n h
  by_contra hmn
  have hval : (basisSphere m).1 m = (basisSphere n).1 m := congr(($h).1 m)
  rw [basisSphere_apply_self, basisSphere_apply_of_ne hmn] at hval
  norm_num at hval

/-- No standard basis sphere vector equals the negative of a standard basis sphere vector. -/
theorem basisSphere_ne_neg_basisSphere (m n : I) : basisSphere m ≠ -basisSphere n := by
  intro h
  have hval : (basisSphere m).1 m = (-basisSphere n).1 m := congr(($h).1 m)
  by_cases hmn : m = n
  · subst hmn
    simp at hval
    norm_num at hval
  · simp [hmn] at hval

end Decidable

/-- The signed basis set $E = \{\pm e_n : n \in I\}$ on the unit sphere of `C₀(I, ℝ)`. -/
def signedBasisSet (I : Type*) [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I] :
    Set (Metric.sphere (0 : C₀(I, ℝ)) 1) :=
  {x | ∃ n : I, x = basisSphere n ∨ x = -basisSphere n}

section SignedBasisAPI

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]

/-- Definitional expansion of `signedBasisSet`. -/
theorem signedBasisSet_def :
    signedBasisSet I =
      {x : Metric.sphere (0 : C₀(I, ℝ)) 1 | ∃ n : I, x = basisSphere n ∨ x = -basisSphere n} :=
  (rfl)

@[simp, grind =]
theorem mem_signedBasisSet_iff {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    x ∈ signedBasisSet I ↔ ∃ n : I, x = basisSphere n ∨ x = -basisSphere n :=
  Iff.rfl

theorem basisSphere_mem_signedBasisSet (n : I) : basisSphere n ∈ signedBasisSet I :=
  ⟨n, Or.inl rfl⟩

theorem neg_basisSphere_mem_signedBasisSet (n : I) : -basisSphere n ∈ signedBasisSet I :=
  ⟨n, Or.inr rfl⟩

/-- Membership in `signedBasisSet` is invariant under negation on the unit sphere. -/
theorem neg_mem_signedBasisSet_iff {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    -x ∈ signedBasisSet I ↔ x ∈ signedBasisSet I := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · rcases hn with h | h
    · exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · exact Or.inl (neg_inj.mp h)
  · rcases hn with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

private lemma support_basisSphere (n : I) :
    Function.support ((basisSphere n).1 : I → ℝ) = {n} := by
  ext j
  simp

private lemma support_neg_basisSphere (n : I) :
    Function.support ((-basisSphere n).1 : I → ℝ) = {n} := by
  ext j
  simp

/-- Every element of the signed basis set $E$ has finite coordinate support:
$E \subseteq S_{c_0}^*$. -/
theorem signedBasisSet_subset_finiteSupportSphere :
    signedBasisSet I ⊆ finiteSupportSphere I := by
  rintro x ⟨n, rfl | rfl⟩
  · rw [mem_finiteSupportSphere_iff, support_basisSphere]
    exact Set.finite_singleton n
  · rw [mem_finiteSupportSphere_iff, support_neg_basisSphere]
    exact Set.finite_singleton n

/-- A vector on the unit sphere of `C₀(I, ℝ)` belongs to `signedBasisSet I` if and only if its
coordinate support is a subsingleton. -/
theorem mem_signedBasisSet_iff_subsingleton_support {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    x ∈ signedBasisSet I ↔ (Function.support (x.1 : I → ℝ)).Subsingleton := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro ⟨n, rfl | rfl⟩
    · rw [support_basisSphere]
      exact Set.subsingleton_singleton
    · rw [support_neg_basisSphere]
      exact Set.subsingleton_singleton
  · obtain ⟨n, hn⟩ := exists_abs_apply_eq_one x
    have hn_mem : n ∈ Function.support (x.1 : I → ℝ) := by
      rw [Function.mem_support]
      intro h0
      simp [h0] at hn
    refine ⟨n, ?_⟩
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hn with hpos | hneg
    · left
      ext j
      by_cases hj : j = n
      · subst hj
        simp [hpos]
      · have hj_not : j ∉ Function.support (x.1 : I → ℝ) := fun hmem ↦ hj (hsub hmem hn_mem)
        rw [Function.notMem_support.mp hj_not, basisSphere_apply_of_ne hj]
    · right
      ext j
      by_cases hj : j = n
      · subst hj
        simp [hneg]
      · have hj_not : j ∉ Function.support (x.1 : I → ℝ) := fun hmem ↦ hj (hsub hmem hn_mem)
        simp [Function.notMem_support.mp hj_not, hj]

/-- A vector on the unit sphere of `C₀(I, ℝ)` belongs to `signedBasisSet I` if and only if its
coordinate support has cardinality `1`. -/
theorem mem_signedBasisSet_iff_ncard_support_eq_one {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    x ∈ signedBasisSet I ↔ (Function.support (x.1 : I → ℝ)).ncard = 1 := by
  rw [mem_signedBasisSet_iff_subsingleton_support, Set.ncard_eq_one]
  refine ⟨fun hsub ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ Set.subsingleton_singleton⟩
  obtain ⟨n, hn⟩ := support_sphere_nonempty x
  exact ⟨n, Set.eq_singleton_iff_unique_mem.mpr ⟨hn, fun j hj ↦ hsub hj hn⟩⟩

/-- Every element of `signedBasisSet I` is associated to a unique coordinate index `k : I` for
which `y = basisSphere k` or `y = -basisSphere k`. -/
theorem existsUnique_index_of_mem_signedBasisSet {y : Metric.sphere (0 : C₀(I, ℝ)) 1}
    (hy : y ∈ signedBasisSet I) :
    ∃! k : I, y = basisSphere k ∨ y = -basisSphere k := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨k, hk, fun m hm ↦ ?_⟩
  have hkm : ({m} : Set I) = {k} := by
    calc
      ({m} : Set I) = Function.support (y.1 : I → ℝ) := by
        rcases hm with rfl | rfl
        · exact (support_basisSphere m).symm
        · exact (support_neg_basisSphere m).symm
      _ = {k} := by
        rcases hk with rfl | rfl
        · exact support_basisSphere k
        · exact support_neg_basisSphere k
  exact Set.singleton_eq_singleton_iff.mp hkm

/-- At an index `k` witnessing `y = basisSphere k ∨ y = -basisSphere k`, the coordinate `y k` is
`1` or `-1`, and `y` decomposes as `(y k) • single k 1`. -/
theorem eq_smul_single_of_mem_signedBasisSet {y : Metric.sphere (0 : C₀(I, ℝ)) 1} {k : I}
    (hk : y = basisSphere k ∨ y = -basisSphere k) :
    (y.1 k = 1 ∨ y.1 k = -1) ∧ y.1 = y.1 k • single k (1 : ℝ) := by
  rcases hk with rfl | rfl
  · refine ⟨Or.inl (by simp), ?_⟩
    simp
  · refine ⟨Or.inr (by simp), ?_⟩
    ext j
    simp

end SignedBasisAPI

end SignedBasis

section UnitSupportSphere

/-- The subset $K$ of `finiteSupportSphere I` consisting of finitely supported unit vectors whose
nonzero coordinates all have absolute value `1`. -/
def unitSupportSphere (I : Type*) [TopologicalSpace I] :
    Set (Metric.sphere (0 : C₀(I, ℝ)) 1) :=
  {x ∈ finiteSupportSphere I | ∀ i ∈ Function.support (x.1 : I → ℝ), |x.1 i| = 1}

section

variable {I : Type*} [TopologicalSpace I]

/-- Definitional expansion of `unitSupportSphere`. -/
theorem unitSupportSphere_def :
    unitSupportSphere I =
      {x ∈ finiteSupportSphere I | ∀ i ∈ Function.support (x.1 : I → ℝ), |x.1 i| = 1} :=
  (rfl)

@[simp, grind =]
theorem mem_unitSupportSphere_iff {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    x ∈ unitSupportSphere I ↔
      x ∈ finiteSupportSphere I ∧ ∀ i ∈ Function.support (x.1 : I → ℝ), |x.1 i| = 1 :=
  Iff.rfl

/-- In `C₀(I, ℝ)`, having `|x i| = 1` on all of `Function.support x` automatically forces
`Function.support x` to be finite, characterizing `unitSupportSphere I` without a separate
finiteness assumption. -/
theorem mem_unitSupportSphere_iff_forall_support [DiscreteTopology I]
    {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    x ∈ unitSupportSphere I ↔ ∀ i ∈ Function.support (x.1 : I → ℝ), |x.1 i| = 1 := by
  rw [mem_unitSupportSphere_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [mem_finiteSupportSphere_iff]
  have hfin : {i : I | ¬|x.1 i| < (1 / 2 : ℝ)}.Finite := by
    have ht := NormedAddGroup.tendsto_nhds_zero.1 x.1.tendsto_cofinite (1 / 2) (by positivity)
    simpa only [eventually_cofinite, Real.norm_eq_abs] using ht
  refine hfin.subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq, h i hi]
  norm_num

/-- Membership in `unitSupportSphere` is invariant under negation on the unit sphere. -/
theorem neg_mem_unitSupportSphere_iff {x : Metric.sphere (0 : C₀(I, ℝ)) 1} :
    -x ∈ unitSupportSphere I ↔ x ∈ unitSupportSphere I := by
  simp

/-- Every element of `unitSupportSphere I` has finite coordinate support:
$K \subseteq S_{c_0}^*$. -/
theorem unitSupportSphere_subset_finiteSupportSphere :
    unitSupportSphere I ⊆ finiteSupportSphere I :=
  fun _ hx ↦ hx.1

/-- Every signed standard basis vector belongs to `unitSupportSphere I`: $E \subseteq K$. -/
theorem signedBasisSet_subset_unitSupportSphere [DiscreteTopology I] [DecidableEq I] :
    signedBasisSet I ⊆ unitSupportSphere I := by
  rintro x ⟨n, rfl | rfl⟩
  · rw [mem_unitSupportSphere_iff_forall_support]
    intro i hi
    rw [support_basisSphere, Set.mem_singleton_iff] at hi
    subst hi
    simp
  · rw [mem_unitSupportSphere_iff_forall_support]
    intro i hi
    rw [support_neg_basisSphere, Set.mem_singleton_iff] at hi
    subst hi
    simp

end

end UnitSupportSphere

section SignedPermutation

/-- A real number equal to `1` or `-1` has absolute value `1`. -/
theorem abs_eq_one_of_eq_one_or_neg_one {r : ℝ} (hr : r = 1 ∨ r = -1) : |r| = 1 := by
  rcases hr with rfl | rfl <;> simp

/-- A real number equal to `1` or `-1` squares to `1`. -/
theorem mul_self_eq_one_of_eq_one_or_neg_one {r : ℝ} (hr : r = 1 ∨ r = -1) : r * r = 1 := by
  rcases hr with rfl | rfl <;> norm_num

section

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

private lemma tendsto_signedPerm_cofinite (σ : I ≃ I) (α : I → ℝ)
    (hα : ∀ n : I, α n = 1 ∨ α n = -1) (x : C₀(I, ℝ)) :
    Tendsto (fun k : I ↦ α (σ.symm k) * x (σ.symm k)) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hx : ∀ᶠ n in cofinite, ‖x n‖ < ε :=
    NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_cofinite ε hε
  refine (σ.symm.injective.tendsto_cofinite.eventually hx).mono fun k hk ↦ ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_eq_one_of_eq_one_or_neg_one (hα (σ.symm k))] using hk

private lemma tendsto_signedPerm_symm_cofinite (σ : I ≃ I) (α : I → ℝ)
    (hα : ∀ n : I, α n = 1 ∨ α n = -1) (y : C₀(I, ℝ)) :
    Tendsto (fun n : I ↦ α n * y (σ n)) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hy : ∀ᶠ k in cofinite, ‖y k‖ < ε :=
    NormedAddGroup.tendsto_nhds_zero.1 y.tendsto_cofinite ε hε
  refine (σ.injective.tendsto_cofinite.eventually hy).mono fun n hn ↦ ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_eq_one_of_eq_one_or_neg_one (hα n)] using hn

/-- The signed coordinate permutation linear isometric automorphism $A$ of `C₀(I, ℝ)` associated
to a bijection `σ : I ≃ I` and a sign family `α : I → ℝ` with values in `{1, -1}`, characterized
by `(signedPermLIE σ α hα x) (σ n) = α n * x n`. -/
noncomputable def signedPermLIE (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1) :
    C₀(I, ℝ) ≃ₗᵢ[ℝ] C₀(I, ℝ) where
  toFun x := mkOfDiscrete (fun k ↦ α (σ.symm k) * x (σ.symm k))
    (tendsto_signedPerm_cofinite σ α hα x)
  invFun y := mkOfDiscrete (fun n ↦ α n * y (σ n))
    (tendsto_signedPerm_symm_cofinite σ α hα y)
  left_inv x := by
    ext n
    simp [← mul_assoc, mul_self_eq_one_of_eq_one_or_neg_one (hα n)]
  right_inv y := by
    ext k
    simp [← mul_assoc, mul_self_eq_one_of_eq_one_or_neg_one (hα (σ.symm k))]
  map_add' x y := by
    ext k
    simp [mul_add]
  map_smul' c x := by
    ext k
    simp [mul_left_comm]
  norm_map' x := by
    refine le_antisymm ((norm_le (norm_nonneg x)).2 fun k ↦ ?_)
      ((norm_le (norm_nonneg _)).2 fun n ↦ ?_)
    · simpa [coe_mkOfDiscrete, Real.norm_eq_abs, abs_mul,
        abs_eq_one_of_eq_one_or_neg_one (hα (σ.symm k))] using norm_coe_le_norm x (σ.symm k)
    · have hle := norm_coe_le_norm
        (mkOfDiscrete (fun k ↦ α (σ.symm k) * x (σ.symm k))
          (tendsto_signedPerm_cofinite σ α hα x)) (σ n)
      simpa [coe_mkOfDiscrete, Real.norm_eq_abs, abs_mul,
        abs_eq_one_of_eq_one_or_neg_one (hα n)] using hle

/-- Underlying coordinate family of `signedPermLIE`. -/
theorem signedPermLIE_def (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : C₀(I, ℝ)) :
    ⇑(signedPermLIE σ α hα x) = fun k ↦ α (σ.symm k) * x (σ.symm k) := by
  ext k
  exact congrFun (coe_mkOfDiscrete _ _) k

@[simp, grind =]
theorem signedPermLIE_apply (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : C₀(I, ℝ)) (k : I) :
    signedPermLIE σ α hα x k = α (σ.symm k) * x (σ.symm k) :=
  congrFun (coe_mkOfDiscrete _ _) k

theorem signedPermLIE_apply_perm (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : C₀(I, ℝ)) (n : I) :
    signedPermLIE σ α hα x (σ n) = α n * x n := by
  simp

@[simp, grind =]
theorem signedPermLIE_symm_apply (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (y : C₀(I, ℝ)) (n : I) :
    (signedPermLIE σ α hα).symm y n = α n * y (σ n) :=
  congrFun (coe_mkOfDiscrete _ _) n

@[simp, grind =]
theorem signedPermLIE_single [DecidableEq I] (σ : I ≃ I) (α : I → ℝ)
    (hα : ∀ n : I, α n = 1 ∨ α n = -1) (n : I) (r : ℝ) :
    signedPermLIE σ α hα (single n r) = single (σ n) (α n * r) := by
  ext k
  by_cases hk : k = σ n
  · subst hk
    simp
  · have hsymm : σ.symm k ≠ n := fun h ↦ hk (by simpa using congrArg σ h)
    simp [hk, hsymm]

/-- Restriction $G$ of the signed coordinate permutation linear isometric automorphism
`signedPermLIE σ α hα` to a bijective isometry of the unit sphere `Metric.sphere (0 : C₀(I, ℝ)) 1`
onto itself. -/
noncomputable def signedPermSphere (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1) :
    Metric.sphere (0 : C₀(I, ℝ)) 1 ≃ᵢ Metric.sphere (0 : C₀(I, ℝ)) 1 where
  toFun x := ⟨signedPermLIE σ α hα x.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact sphere_norm_eq_one x⟩
  invFun y := ⟨(signedPermLIE σ α hα).symm y.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact sphere_norm_eq_one y⟩
  left_inv x := Subtype.ext ((signedPermLIE σ α hα).left_inv x.1)
  right_inv y := Subtype.ext ((signedPermLIE σ α hα).right_inv y.1)
  isometry_toFun x y := by
    change edist (signedPermLIE σ α hα x.1) (signedPermLIE σ α hα y.1) = edist x.1 y.1
    exact (signedPermLIE σ α hα).isometry x.1 y.1

/-- Underlying vector of `signedPermSphere` on a unit-sphere element. -/
theorem signedPermSphere_def (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    (signedPermSphere σ α hα x : C₀(I, ℝ)) = signedPermLIE σ α hα x.1 :=
  (rfl)

@[simp]
theorem coe_signedPermSphere (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    (signedPermSphere σ α hα x : C₀(I, ℝ)) = signedPermLIE σ α hα x.1 :=
  (rfl)

@[simp]
theorem coe_signedPermSphere_symm (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (y : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    ((signedPermSphere σ α hα).symm y : C₀(I, ℝ)) = (signedPermLIE σ α hα).symm y.1 :=
  (rfl)

theorem signedPermSphere_apply_perm (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I) :
    (signedPermSphere σ α hα x).1 (σ n) = α n * x.1 n := by
  simp

theorem signedPermSphere_symm_apply (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (y : Metric.sphere (0 : C₀(I, ℝ)) 1) (n : I) :
    ((signedPermSphere σ α hα).symm y).1 n = α n * y.1 (σ n) := by
  simp

@[simp]
theorem signedPermSphere_neg (σ : I ≃ I) (α : I → ℝ) (hα : ∀ n : I, α n = 1 ∨ α n = -1)
    (x : Metric.sphere (0 : C₀(I, ℝ)) 1) :
    signedPermSphere σ α hα (-x) = -signedPermSphere σ α hα x := by
  ext k
  simp

@[simp, grind =]
theorem signedPermSphere_basisSphere [DecidableEq I] (σ : I ≃ I) (α : I → ℝ)
    (hα : ∀ n : I, α n = 1 ∨ α n = -1) (n : I) :
    signedPermSphere σ α hα (basisSphere n) = ⟨single (σ n) (α n), by
      rw [mem_sphere_zero_iff_norm, norm_single, Real.norm_eq_abs]
      exact abs_eq_one_of_eq_one_or_neg_one (hα n)⟩ := by
  ext k
  simp

end

end SignedPermutation

end arxiv_2610_27855

end Papers

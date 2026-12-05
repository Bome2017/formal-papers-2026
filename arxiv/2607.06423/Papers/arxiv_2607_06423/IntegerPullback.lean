module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alonso Castillo-Ramirez, Luguis De Los
   Santos Baños, "Topological Dynamics of Pullback Maps on Full Shifts", arXiv:2607.06423,
   https://arxiv.org/abs/2607.06423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06423.Pullback

/-!
# One-Dimensional Pullback Dynamics on Full Shifts

This module formalizes the topological dynamics of pullback maps `pullback (intMulEnd k)` on
one-dimensional full shifts `ℤ → A` equipped with the standard Cantor metric induced by
`Exhaustion.intStandard`.

## Main declarations

* `stdIntCantorMetricSpace`: standard Cantor metric space on `ℤ → A` induced by
  `Exhaustion.intStandard`.
* `intMulEnd`, `exists_unique_intMulEnd`, `pullback_intMulEnd_iterate`: classification of additive
  endomorphisms of `ℤ` as integer multiplications `n ↦ k * n` and their iterated pullbacks.
* `intRev`, `intRevHomeomorph`, `intRev_eq_pullback_neg_one`, `isometry_intRev`: coordinate
  reversal on `ℤ → A` as a homeomorphism, standard Cantor isometry, and pullback for `k = -1`.
* `mem_equicontinuousPts_intMulEnd_iff`: combinatorial cylinder characterization of equicontinuous
  points of `pullback (intMulEnd k)`.
* `equicontinuous_pullback_intMulEnd_of_mem`: equicontinuity of forward iterates for
  `k ∈ {-1, 0, 1}`.
* `isCofinitelySensitiveWith_half_pullback_intMulEnd_of_not_mem`,
  `isCofinitelySensitive_pullback_intMulEnd_of_not_mem`,
  `equicontinuousPts_pullback_intMulEnd_eq_empty_of_not_mem`: cofinite sensitivity with constant
  `2⁻¹` and absence of equicontinuous points for `k ∉ {-1, 0, 1}`.
* `equicontinuous_pullback_intMulEnd_iff_not_isCofinitelySensitive`,
  `equicontinuous_pullback_intMulEnd_iff_mem`,
  `isCofinitelySensitive_pullback_intMulEnd_iff_not_mem`: sharp one-dimensional dichotomy between
  equicontinuity and cofinite sensitivity.
* `isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `forall_isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `forall_isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `isTopologicallyMixing_addRestrictPullback_intMulEnd_iff`,
  `forall_isTopologicallyMixing_addRestrictPullback_intMulEnd_iff`: topological transitivity and
  topological mixing on invariant origin fibers `addIdFiber A ℤ a` iff `k ∉ {-1, 0, 1}`.
* Concrete non-vacuity checks on `Bool` contrasting `k = 2` and `k = -1`.

## Source correspondence

Corresponds to Section 3 of
`paper_ver7.tex`:

* `\label{rem:integer-endomorphisms}`: `intMulEnd`, `exists_unique_intMulEnd`,
  `pullback_intMulEnd_iterate`.
* Reversal symmetry (`intRev`, `intRevHomeomorph`, `intRev_eq_pullback_neg_one`,
  `isometry_intRev`).
* `\label{rem:combinatorial-equicontinuity}`: `mem_equicontinuousPts_intMulEnd_iff`.
* `\label{rem:isometry-equicontinuous}` and `\label{prop:trivial-a-equicontinuous}`:
  `equicontinuous_pullback_intMulEnd_of_mem`.
* `\label{prop:phi-a-cofinite-sensitive}`:
  `isCofinitelySensitiveWith_half_pullback_intMulEnd_of_not_mem`,
  `isCofinitelySensitive_pullback_intMulEnd_of_not_mem`.
* `\label{cor:no-eq-points-Z}`: `equicontinuousPts_pullback_intMulEnd_eq_empty_of_not_mem`.
* `\label{thm:Z-dichotomy}`: `equicontinuous_pullback_intMulEnd_iff_not_isCofinitelySensitive`,
  `equicontinuous_pullback_intMulEnd_iff_mem`,
  `isCofinitelySensitive_pullback_intMulEnd_iff_not_mem`.
* `\label{thm:Z-transitivity}`:
  `isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `forall_isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `forall_isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`.
* `\label{cor:Z-mixing}`: `isTopologicallyMixing_addRestrictPullback_intMulEnd_iff`,
  `forall_isTopologicallyMixing_addRestrictPullback_intMulEnd_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06423

open SymbolicDynamics.FullShift

/-! ### 1. Standard Cantor Metric and Endomorphisms of `ℤ` -/

section StandardMetricAndEndomorphisms

/-- The standard Cantor metric space on `ℤ → A` induced by `Exhaustion.intStandard`. -/
@[instance_reducible]
noncomputable def stdIntCantorMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℤ → A) :=
  Exhaustion.intStandard.cantorMetricSpace A

/-- Definitional expansion of `stdIntCantorMetricSpace`. -/
lemma stdIntCantorMetricSpace_def (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    stdIntCantorMetricSpace A = Exhaustion.intStandard.cantorMetricSpace A :=
  rfl

/-- Multiplication by `k : ℤ` as an additive endomorphism of `ℤ`. -/
def intMulEnd (k : ℤ) : ℤ →+ ℤ := AddMonoidHom.mulLeft k

/-- Definitional expansion of `intMulEnd`. -/
lemma intMulEnd_def (k : ℤ) : intMulEnd k = AddMonoidHom.mulLeft k := rfl

/-- Pointwise evaluation of `intMulEnd`. -/
@[simp, grind =]
lemma intMulEnd_apply (k n : ℤ) : intMulEnd k n = k * n := rfl

/-- Multiplication by `0` is the zero additive endomorphism of `ℤ`. -/
@[simp]
lemma intMulEnd_zero : intMulEnd 0 = 0 := by ext; simp

/-- Multiplication by `1` is the identity additive endomorphism of `ℤ`. -/
@[simp]
lemma intMulEnd_one : intMulEnd 1 = AddMonoidHom.id ℤ := by ext; simp

/-- Multiplication by `-1` is negation as an additive endomorphism of `ℤ`. -/
@[simp]
lemma intMulEnd_neg_one : intMulEnd (-1) = -AddMonoidHom.id ℤ := by ext; simp

/-- Every additive endomorphism of `ℤ` is multiplication by a unique integer. -/
theorem exists_unique_intMulEnd (φ : ℤ →+ ℤ) : ∃! k : ℤ, φ = intMulEnd k := by
  refine ⟨φ 1, AddMonoidHom.ext_int (by simp), fun k hk ↦ ?_⟩
  rw [hk, intMulEnd_apply, mul_one]

/-- Iterating `intMulEnd k` `n` times equals `intMulEnd (k ^ n)` as a function on `ℤ`. -/
@[simp]
lemma intMulEnd_iterate (k : ℤ) (n : ℕ) : (⇑(intMulEnd k))^[n] = ⇑(intMulEnd (k ^ n)) := by
  ext m
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    simp [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

/-- The `n`-th iterate of `pullback (intMulEnd k)` equals `pullback (intMulEnd (k ^ n))`. -/
theorem pullback_intMulEnd_iterate {A : Type*} (k : ℤ) (n : ℕ) :
    (pullback (A := A) (intMulEnd k))^[n] = pullback (intMulEnd (k ^ n)) := by
  rw [pullback_iterate, intMulEnd_iterate]

/-- Pointwise evaluation of `(pullback (intMulEnd k))^[n]`. -/
@[simp]
lemma pullback_intMulEnd_iterate_apply {A : Type*} (k : ℤ) (n : ℕ) (x : ℤ → A) (i : ℤ) :
    (pullback (A := A) (intMulEnd k))^[n] x i = x (k ^ n * i) := by
  rw [pullback_intMulEnd_iterate, pullback_apply, intMulEnd_apply]

end StandardMetricAndEndomorphisms

/-! ### 2. Coordinate Reversal Symmetry -/

section Reversal

/-- The coordinate reversal map `x ↦ (i ↦ x (-i))` on `ℤ → A`. -/
def intRev {A : Type*} (x : ℤ → A) : ℤ → A := fun i ↦ x (-i)

/-- Definitional expansion of `intRev`. -/
lemma intRev_def {A : Type*} (x : ℤ → A) : intRev x = fun i ↦ x (-i) := rfl

/-- Pointwise evaluation of `intRev`. -/
@[simp, grind =]
lemma intRev_apply {A : Type*} (x : ℤ → A) (i : ℤ) : intRev x i = x (-i) := rfl

/-- Coordinate reversal is an involution on `ℤ → A`. -/
@[simp]
lemma intRev_intRev {A : Type*} (x : ℤ → A) : intRev (intRev x) = x := by
  ext i
  simp

/-- Coordinate reversal is continuous for the product topology on `ℤ → A`. -/
@[fun_prop]
lemma continuous_intRev {A : Type*} [TopologicalSpace A] : Continuous (intRev (A := A)) :=
  continuous_pi fun i ↦ continuous_apply (-i)

/-- Coordinate reversal equals the pullback along multiplication by `-1`. -/
theorem intRev_eq_pullback_neg_one {A : Type*} :
    intRev (A := A) = pullback (intMulEnd (-1)) := by
  ext x i
  simp [pullback_apply]

/-- Coordinate reversal bundled as a self-homeomorphism of `ℤ → A`. -/
def intRevHomeomorph (A : Type*) [TopologicalSpace A] : (ℤ → A) ≃ₜ (ℤ → A) where
  toFun := intRev
  invFun := intRev
  left_inv := intRev_intRev
  right_inv := intRev_intRev
  continuous_toFun := continuous_intRev
  continuous_invFun := continuous_intRev

/-- Evaluation of `intRevHomeomorph`. -/
@[simp]
lemma intRevHomeomorph_apply {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    intRevHomeomorph A x = intRev x :=
  rfl

/-- Inverse evaluation of `intRevHomeomorph`. -/
@[simp]
lemma intRevHomeomorph_symm_apply {A : Type*} [TopologicalSpace A] (x : ℤ → A) :
    (intRevHomeomorph A).symm x = intRev x :=
  rfl

section Isometry

attribute [local instance] stdIntCantorMetricSpace

/-- Coordinate reversal `intRev` is an isometry of `ℤ → A` equipped with the standard Cantor
metric `stdIntCantorMetricSpace A`. -/
theorem isometry_intRev {A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    Isometry (intRev (A := A)) :=
  Exhaustion.intStandard.isometry_comp_of_equiv_image (e := Equiv.neg ℤ)
    Exhaustion.neg_mem_intStandard_iff

end Isometry

end Reversal

/-! ### 3. Equicontinuity, Cofinite Sensitivity, and the One-Dimensional Dichotomy -/

section EquicontinuityAndSensitivity

attribute [local instance] stdIntCantorMetricSpace

private lemma two_le_natAbs_of_not_mem {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    2 ≤ k.natAbs := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
  omega

private lemma ne_zero_of_not_mem {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) : k ≠ 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
  exact hk.2.1

/-- Combinatorial characterization of equicontinuous points of `pullback (intMulEnd k)` under
the standard Cantor metric on `ℤ → A`: `x` is an equicontinuous point iff every centered window
`[-m, m]` is controlled on all forward iterates by agreement on some centered window `[-l, l]`. -/
theorem mem_equicontinuousPts_intMulEnd_iff {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {k : ℤ} {x : ℤ → A} :
    x ∈ Dynamics.equicontinuousPts (pullback (intMulEnd k)) ↔
      ∀ m : ℕ, ∃ l : ℕ, ∀ y : ℤ → A,
        (∀ i ∈ Finset.Icc (-(l : ℤ)) l, x i = y i) →
        ∀ n : ℕ, ∀ j ∈ Finset.Icc (-(m : ℤ)) m, x (k ^ n * j) = y (k ^ n * j) := by
  rw [Dynamics.mem_equicontinuousPts_metric_iff]
  constructor
  · intro h m
    obtain ⟨δ, hδ, hball⟩ := h ((2 : ℝ) ^ (-(m : ℤ))) (zpow_pos zero_lt_two _)
    obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (2 : ℝ) ^ (-(l : ℤ)) < δ := by
      simpa only [zpow_neg, zpow_natCast, ← one_div, one_div_pow] using hl
    refine ⟨l, fun y hy n j hj ↦ ?_⟩
    have hy_ball : y ∈ Metric.ball x ((2 : ℝ) ^ (-(l : ℤ))) := by
      rw [Exhaustion.ball_intStandard_eq_cylinder, mem_cylinder]
      exact fun i hi ↦ (hy i hi).symm
    have hdist := hball y (Metric.mem_ball.mp hy_ball |>.trans hpow) n
    have hxy_cyl : (pullback (intMulEnd k))^[n] x ∈
        Metric.ball ((pullback (intMulEnd k))^[n] y) ((2 : ℝ) ^ (-(m : ℤ))) :=
      Metric.mem_ball.mpr hdist
    rw [Exhaustion.ball_intStandard_eq_cylinder, mem_cylinder] at hxy_cyl
    simpa only [pullback_intMulEnd_iterate_apply] using hxy_cyl j hj
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) < ε := by
      simpa only [zpow_neg, zpow_natCast, ← one_div, one_div_pow] using hm
    obtain ⟨l, hl⟩ := h m
    refine ⟨(2 : ℝ) ^ (-(l : ℤ)), zpow_pos zero_lt_two _, fun y hy n ↦ ?_⟩
    have hy_cyl : y ∈ Metric.ball x ((2 : ℝ) ^ (-(l : ℤ))) := Metric.mem_ball.mpr hy
    rw [Exhaustion.ball_intStandard_eq_cylinder, mem_cylinder] at hy_cyl
    have hagree : ∀ j ∈ Finset.Icc (-(m : ℤ)) m,
        (pullback (intMulEnd k))^[n] x j = (pullback (intMulEnd k))^[n] y j := fun j hj ↦ by
      simpa only [pullback_intMulEnd_iterate_apply] using
        hl y (fun i hi ↦ (hy_cyl i hi).symm) n j hj
    have hball_out : (pullback (intMulEnd k))^[n] x ∈
        Metric.ball ((pullback (intMulEnd k))^[n] y) ((2 : ℝ) ^ (-(m : ℤ))) := by
      rw [Exhaustion.ball_intStandard_eq_cylinder, mem_cylinder]
      exact hagree
    exact (Metric.mem_ball.mp hball_out).trans hpow

/-- For `k ∈ {-1, 0, 1}`, the pullback map `pullback (intMulEnd k)` generates an equicontinuous
iterate family for the standard Cantor metric on `ℤ → A`. -/
theorem equicontinuous_pullback_intMulEnd_of_mem {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {k : ℤ} (hk : k ∈ ({-1, 0, 1} : Set ℤ)) :
    Equicontinuous (fun n : ℕ ↦ (pullback (A := A) (intMulEnd k))^[n]) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl
  · rw [← intRev_eq_pullback_neg_one]
    exact Dynamics.isometry_equicontinuous isometry_intRev
  · rw [Dynamics.equicontinuous_iff_equicontinuousPts_eq_univ, Set.eq_univ_iff_forall]
    intro x
    rw [mem_equicontinuousPts_intMulEnd_iff]
    refine fun m ↦ ⟨m, fun y hy n j hj ↦ ?_⟩
    cases n with
    | zero => simpa using hy j hj
    | succ n =>
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simpa using hy 0 h0
  · have h_id : pullback (A := A) (intMulEnd 1) = id := by
      ext x i
      simp [pullback_apply]
    rw [h_id]
    exact Dynamics.isometry_equicontinuous isometry_id

/-- For `k ∉ {-1, 0, 1}` over a finite discrete alphabet of size at least `2`,
`pullback (intMulEnd k)` is cofinitely sensitive with constant `2⁻¹`. -/
theorem isCofinitelySensitiveWith_half_pullback_intMulEnd_of_not_mem {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    Dynamics.IsCofinitelySensitiveWith (2⁻¹ : ℝ) (pullback (A := A) (intMulEnd k)) := by
  classical
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hk2 : 2 ≤ k.natAbs := two_le_natAbs_of_not_mem hk
  rw [Dynamics.isCofinitelySensitiveWith_iff_eventually]
  refine ⟨by norm_num, fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow : (2 : ℝ) ^ (-(l : ℤ)) < r := by
    simpa only [zpow_neg, zpow_natCast, ← one_div, one_div_pow] using hl
  let y : ℤ → A := fun i ↦
    if i ∈ Finset.Icc (-(l : ℤ)) l then x i else Classical.choose (exists_ne (x i))
  have hyU : y ∈ U := by
    refine hball (Metric.mem_ball.mp ?_)
    have hy_cyl : y ∈ Metric.ball x ((2 : ℝ) ^ (-(l : ℤ))) := by
      rw [Exhaustion.ball_intStandard_eq_cylinder, mem_cylinder]
      intro i hi
      dsimp only [y]
      rw [ite_eq_left hi]
    exact (Metric.mem_ball.mp hy_cyl).trans hpow
  refine Filter.eventually_atTop.mpr ⟨l, fun n hn ↦ ?_⟩
  have hk_pow_gt : l < (k ^ n).natAbs := by
    have hpow_nat : 2 ^ n ≤ k.natAbs ^ n := Nat.pow_le_pow_left hk2 n
    have hlt_pow : l < 2 ^ n := lt_of_le_of_lt hn Nat.lt_two_pow_self
    simpa only [Int.natAbs_pow] using lt_of_lt_of_le hlt_pow hpow_nat
  have hkn_notMem : k ^ n ∉ Finset.Icc (-(l : ℤ)) l := by
    rw [Finset.mem_Icc]
    omega
  have hneq1 : (pullback (intMulEnd k))^[n] x 1 ≠ (pullback (intMulEnd k))^[n] y 1 := by
    rw [pullback_intMulEnd_iterate_apply, pullback_intMulEnd_iterate_apply, mul_one]
    dsimp only [y]
    rw [ite_eq_right hkn_notMem]
    exact (Classical.choose_spec (exists_ne (x (k ^ n)))).symm
  have hdist_ge : (2⁻¹ : ℝ) ≤
      dist ((pullback (intMulEnd k))^[n] x) ((pullback (intMulEnd k))^[n] y) := by
    have hnot : ¬ dist ((pullback (intMulEnd k))^[n] x) ((pullback (intMulEnd k))^[n] y) <
        (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
      intro hlt
      have hmem : (pullback (intMulEnd k))^[n] x ∈
          Metric.ball ((pullback (intMulEnd k))^[n] y) ((2 : ℝ) ^ (-((1 : ℕ) : ℤ))) :=
        Metric.mem_ball.mpr hlt
      rw [Exhaustion.ball_intStandard_eq_cylinder, mem_cylinder] at hmem
      exact hneq1 (hmem 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hle := not_lt.mp hnot
    simpa using hle
  have hbd : Bornology.IsBounded ((pullback (A := A) (intMulEnd k))^[n] '' U) :=
    isCompact_univ.isBounded.subset (Set.subset_univ _)
  exact hdist_ge.trans (Metric.dist_le_diam_of_mem hbd ⟨x, hxU, rfl⟩ ⟨y, hyU, rfl⟩)

/-- For `k ∉ {-1, 0, 1}` over a finite discrete alphabet of size at least `2`,
`pullback (intMulEnd k)` is cofinitely sensitive. -/
theorem isCofinitelySensitive_pullback_intMulEnd_of_not_mem {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    Dynamics.IsCofinitelySensitive (pullback (A := A) (intMulEnd k)) :=
  (isCofinitelySensitiveWith_half_pullback_intMulEnd_of_not_mem hA hk).isCofinitelySensitive

/-- For `k ∉ {-1, 0, 1}` over a finite discrete alphabet of size at least `2`,
`pullback (intMulEnd k)` has no equicontinuous points. -/
theorem equicontinuousPts_pullback_intMulEnd_eq_empty_of_not_mem {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    Dynamics.equicontinuousPts (pullback (A := A) (intMulEnd k)) = ∅ :=
  (isCofinitelySensitive_pullback_intMulEnd_of_not_mem hA hk).equicontinuousPts_eq_empty

/-- For every `k : ℤ`, `pullback (intMulEnd k)` is equicontinuous iff `k ∈ {-1, 0, 1}`. -/
theorem equicontinuous_pullback_intMulEnd_iff_mem {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A) (k : ℤ) :
    Equicontinuous (fun n : ℕ ↦ (pullback (A := A) (intMulEnd k))^[n]) ↔
      k ∈ ({-1, 0, 1} : Set ℤ) := by
  have hA_ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hne : Nonempty (ℤ → A) := inferInstance
  refine ⟨fun heq ↦ ?_, equicontinuous_pullback_intMulEnd_of_mem⟩
  by_contra hnot
  exact (isCofinitelySensitive_pullback_intMulEnd_of_not_mem hA hnot).not_equicontinuous heq

/-- For every `k : ℤ`, `pullback (intMulEnd k)` is cofinitely sensitive iff `k ∉ {-1, 0, 1}`. -/
theorem isCofinitelySensitive_pullback_intMulEnd_iff_not_mem {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A) (k : ℤ) :
    Dynamics.IsCofinitelySensitive (pullback (A := A) (intMulEnd k)) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  have hA_ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hne : Nonempty (ℤ → A) := inferInstance
  refine ⟨fun hcs hk ↦ hcs.not_equicontinuous (equicontinuous_pullback_intMulEnd_of_mem hk),
    isCofinitelySensitive_pullback_intMulEnd_of_not_mem hA⟩

/-- Dichotomy for `pullback (intMulEnd k)` over a finite discrete alphabet of size at least `2`:
the iterate family is equicontinuous iff `pullback (intMulEnd k)` is not cofinitely sensitive. -/
theorem equicontinuous_pullback_intMulEnd_iff_not_isCofinitelySensitive {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A) (k : ℤ) :
    Equicontinuous (fun n : ℕ ↦ (pullback (A := A) (intMulEnd k))^[n]) ↔
      ¬ Dynamics.IsCofinitelySensitive (pullback (A := A) (intMulEnd k)) := by
  rw [equicontinuous_pullback_intMulEnd_iff_mem hA,
    isCofinitelySensitive_pullback_intMulEnd_iff_not_mem hA, not_not]

end EquicontinuityAndSensitivity

/-! ### 4. Transitivity and Mixing on Invariant Identity Fibers -/

section FiberTransitivityAndMixing

private lemma isTopologicallyMixing_addRestrictPullback_intMulEnd_of_not_mem {A : Type*}
    [TopologicalSpace A] {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) (a : A) :
    Dynamics.IsTopologicallyMixing (addRestrictPullback (A := A) (intMulEnd k) a) := by
  classical
  have hk2 : 2 ≤ k.natAbs := two_le_natAbs_of_not_mem hk
  have hk0 : k ≠ 0 := ne_zero_of_not_mem hk
  rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨F₁, h0F₁, hsubU⟩ := exists_cylinder_subset_of_isOpen_addIdFiber hU hu
  obtain ⟨F₂, h0F₂, hsubV⟩ := exists_cylinder_subset_of_isOpen_addIdFiber hV hv
  let l : ℕ := F₁.sup Int.natAbs
  refine ⟨l + 1, fun n hn ↦ ?_⟩
  let zFun : ℤ → A := fun i ↦
    if i = 0 then a
    else if i ∈ F₁ then u.1 i
    else if i ∈ F₂.image (fun j ↦ k ^ n * j) then v.1 (i / k ^ n)
    else a
  have hz0 : zFun ∈ addIdFiber A ℤ a := by
    rw [mem_addIdFiber_iff]
    simp [zFun]
  let z : addIdFiber A ℤ a := ⟨zFun, hz0⟩
  have hzU : z ∈ U := hsubU (mem_cylinder.mpr fun i hi ↦ by
    have hi0 : i ≠ 0 := fun h ↦ h0F₁ (h ▸ hi)
    simp [z, zFun, hi0, hi])
  have hkn0 : k ^ n ≠ 0 := pow_ne_zero n hk0
  have hzV : (addRestrictPullback (A := A) (intMulEnd k) a)^[n] z ∈ V := by
    refine hsubV (mem_cylinder.mpr fun j hj ↦ ?_)
    rw [coe_addRestrictPullback_iterate, pullback_intMulEnd_iterate_apply]
    have hj0 : j ≠ 0 := fun h ↦ h0F₂ (h ▸ hj)
    have hknj0 : k ^ n * j ≠ 0 := mul_ne_zero hkn0 hj0
    have hknj_not_F₁ : k ^ n * j ∉ F₁ := fun hmem ↦ by
      have hle : (k ^ n * j).natAbs ≤ l := Finset.le_sup (f := Int.natAbs) hmem
      have hpow_nat : 2 ^ n ≤ k.natAbs ^ n := Nat.pow_le_pow_left hk2 n
      have hlt_pow : l < 2 ^ n := lt_of_le_of_lt (by omega : l ≤ n) Nat.lt_two_pow_self
      have hj1 : 1 ≤ j.natAbs := Int.natAbs_pos.mpr hj0
      have hprod : k.natAbs ^ n ≤ (k ^ n * j).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_right _ hj1
      omega
    have hknj_img : k ^ n * j ∈ F₂.image (fun j' ↦ k ^ n * j') :=
      Finset.mem_image.mpr ⟨j, hj, rfl⟩
    change zFun (k ^ n * j) = v.1 j
    dsimp only [zFun]
    rw [ite_eq_right hknj0, ite_eq_right hknj_not_F₁, ite_eq_left hknj_img,
      Int.mul_ediv_cancel_left j hkn0]
  exact ⟨(addRestrictPullback (A := A) (intMulEnd k) a)^[n] z, ⟨z, hzU, rfl⟩, hzV⟩

private lemma not_isTopologicallyTransitive_addRestrictPullback_intMulEnd_of_mem {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    {k : ℤ} (hk : k ∈ ({-1, 0, 1} : Set ℤ)) (a : A) :
    ¬ Dynamics.IsTopologicallyTransitive (addRestrictPullback (A := A) (intMulEnd k) a) := by
  classical
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [Dynamics.isTopologicallyTransitive_iff]
  intro htrans
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl
  · obtain ⟨b, c, hbc⟩ := exists_pair_ne A
    let U : Set (addIdFiber A ℤ a) :=
      Subtype.val ⁻¹' cylinder ({-1, 1} : Finset ℤ) (fun _ ↦ b)
    let V : Set (addIdFiber A ℤ a) :=
      Subtype.val ⁻¹' cylinder ({1} : Finset ℤ) (fun _ ↦ c)
    have hU : IsOpen U := (isOpen_cylinder _ _).preimage continuous_subtype_val
    have hV : IsOpen V := (isOpen_cylinder _ _).preimage continuous_subtype_val
    let x₀ : addIdFiber A ℤ a := ⟨fun i ↦ if i = 0 then a else b, by simp [mem_addIdFiber_iff]⟩
    let y₀ : addIdFiber A ℤ a := ⟨fun i ↦ if i = 0 then a else c, by simp [mem_addIdFiber_iff]⟩
    have hx₀ : x₀ ∈ U := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [x₀]
    have hy₀ : y₀ ∈ V := by
      intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [y₀]
    obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := htrans U V hU ⟨x₀, hx₀⟩ hV ⟨y₀, hy₀⟩
    have h1 : x.1 ((-1 : ℤ) ^ n * 1) = c := by
      have hV1 := mem_cylinder.mp hxV 1 (Finset.mem_singleton_self 1)
      simpa only [coe_addRestrictPullback_iterate, pullback_intMulEnd_iterate_apply] using hV1
    have h2 : x.1 ((-1 : ℤ) ^ n * 1) = b := by
      have hpow_or : ∀ m : ℕ, (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rcases ih with h | h <;> simp [pow_succ, h]
      rcases hpow_or n with hpow | hpow <;> rw [hpow]
      · simpa using mem_cylinder.mp hxU 1 (by simp)
      · simpa using mem_cylinder.mp hxU (-1) (by simp)
    exact hbc (h2.symm.trans h1)
  · obtain ⟨c, hc⟩ := exists_ne a
    let U : Set (addIdFiber A ℤ a) :=
      Subtype.val ⁻¹' cylinder ({1} : Finset ℤ) (fun _ ↦ a)
    let V : Set (addIdFiber A ℤ a) :=
      Subtype.val ⁻¹' cylinder ({1} : Finset ℤ) (fun _ ↦ c)
    have hU : IsOpen U := (isOpen_cylinder _ _).preimage continuous_subtype_val
    have hV : IsOpen V := (isOpen_cylinder _ _).preimage continuous_subtype_val
    let x₀ : addIdFiber A ℤ a := ⟨fun _ ↦ a, const_mem_addIdFiber a⟩
    let y₀ : addIdFiber A ℤ a := ⟨fun i ↦ if i = 0 then a else c, by simp [mem_addIdFiber_iff]⟩
    have hx₀ : x₀ ∈ U := fun _ _ ↦ rfl
    have hy₀ : y₀ ∈ V := fun i hi ↦ by
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [y₀]
    obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := htrans U V hU ⟨x₀, hx₀⟩ hV ⟨y₀, hy₀⟩
    have h1 : x.1 ((0 : ℤ) ^ n * 1) = c := by
      have hV1 := mem_cylinder.mp hxV 1 (Finset.mem_singleton_self 1)
      simpa only [coe_addRestrictPullback_iterate, pullback_intMulEnd_iterate_apply] using hV1
    cases n with
    | zero =>
      have h2 : x.1 1 = a := mem_cylinder.mp hxU 1 (Finset.mem_singleton_self 1)
      simp only [pow_zero, one_mul] at h1
      exact hc (h1.symm.trans h2)
    | succ n =>
      simp only [zero_pow (Nat.succ_ne_zero n), zero_mul, addIdFiber_apply_zero] at h1
      exact hc h1.symm
  · obtain ⟨b, c, hbc⟩ := exists_pair_ne A
    let U : Set (addIdFiber A ℤ a) :=
      Subtype.val ⁻¹' cylinder ({1} : Finset ℤ) (fun _ ↦ b)
    let V : Set (addIdFiber A ℤ a) :=
      Subtype.val ⁻¹' cylinder ({1} : Finset ℤ) (fun _ ↦ c)
    have hU : IsOpen U := (isOpen_cylinder _ _).preimage continuous_subtype_val
    have hV : IsOpen V := (isOpen_cylinder _ _).preimage continuous_subtype_val
    let x₀ : addIdFiber A ℤ a := ⟨fun i ↦ if i = 0 then a else b, by simp [mem_addIdFiber_iff]⟩
    let y₀ : addIdFiber A ℤ a := ⟨fun i ↦ if i = 0 then a else c, by simp [mem_addIdFiber_iff]⟩
    have hx₀ : x₀ ∈ U := fun i hi ↦ by
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [x₀]
    have hy₀ : y₀ ∈ V := fun i hi ↦ by
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [y₀]
    obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := htrans U V hU ⟨x₀, hx₀⟩ hV ⟨y₀, hy₀⟩
    have h1 : x.1 1 = c := by
      have hV1 := mem_cylinder.mp hxV 1 (Finset.mem_singleton_self 1)
      simpa only [coe_addRestrictPullback_iterate, pullback_intMulEnd_iterate_apply, one_pow,
        one_mul] using hV1
    have h2 : x.1 1 = b := mem_cylinder.mp hxU 1 (Finset.mem_singleton_self 1)
    exact hbc (h2.symm.trans h1)

/-- For every `a : A`, the restriction of `pullback (intMulEnd k)` to `addIdFiber A ℤ a` is
topologically mixing iff `k ∉ {-1, 0, 1}`. -/
theorem isTopologicallyMixing_addRestrictPullback_intMulEnd_iff {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (k : ℤ) (a : A) :
    Dynamics.IsTopologicallyMixing (addRestrictPullback (A := A) (intMulEnd k) a) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  refine ⟨fun hmix hk ↦ ?_, fun hk ↦
    isTopologicallyMixing_addRestrictPullback_intMulEnd_of_not_mem hk a⟩
  exact not_isTopologicallyTransitive_addRestrictPullback_intMulEnd_of_mem hA hk a
    hmix.isTopologicallyTransitive

/-- The restriction of `pullback (intMulEnd k)` to `addIdFiber A ℤ a` is topologically mixing
for every `a : A` iff `k ∉ {-1, 0, 1}`. -/
theorem forall_isTopologicallyMixing_addRestrictPullback_intMulEnd_iff {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (k : ℤ) :
    (∀ a : A, Dynamics.IsTopologicallyMixing (addRestrictPullback (A := A) (intMulEnd k) a)) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  refine ⟨fun h ↦ (isTopologicallyMixing_addRestrictPullback_intMulEnd_iff hA k a₀).mp (h a₀),
    fun hk a ↦ (isTopologicallyMixing_addRestrictPullback_intMulEnd_iff hA k a).mpr hk⟩

/-- For every `a : A`, the restriction of `pullback (intMulEnd k)` to `addIdFiber A ℤ a` is
positively topologically transitive iff `k ∉ {-1, 0, 1}`. -/
theorem isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (k : ℤ) (a : A) :
    Dynamics.IsPosTopologicallyTransitive (addRestrictPullback (A := A) (intMulEnd k) a) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  refine ⟨fun hpos hk ↦ ?_, fun hk ↦
    (isTopologicallyMixing_addRestrictPullback_intMulEnd_of_not_mem
      hk a).isPosTopologicallyTransitive⟩
  exact not_isTopologicallyTransitive_addRestrictPullback_intMulEnd_of_mem hA hk a
    hpos.isTopologicallyTransitive

/-- The restriction of `pullback (intMulEnd k)` to `addIdFiber A ℤ a` is positively topologically
transitive for every `a : A` iff `k ∉ {-1, 0, 1}`. -/
theorem forall_isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (k : ℤ) :
    (∀ a : A, Dynamics.IsPosTopologicallyTransitive
        (addRestrictPullback (A := A) (intMulEnd k) a)) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  refine ⟨fun h ↦
    (isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff hA k a₀).mp (h a₀),
    fun hk a ↦ (isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff hA k a).mpr hk⟩

/-- For every `a : A`, the restriction of `pullback (intMulEnd k)` to `addIdFiber A ℤ a` is
topologically transitive iff `k ∉ {-1, 0, 1}`. -/
theorem isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (k : ℤ) (a : A) :
    Dynamics.IsTopologicallyTransitive (addRestrictPullback (A := A) (intMulEnd k) a) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  refine ⟨fun htrans hk ↦ ?_, fun hk ↦
    (isTopologicallyMixing_addRestrictPullback_intMulEnd_of_not_mem
      hk a).isTopologicallyTransitive⟩
  exact not_isTopologicallyTransitive_addRestrictPullback_intMulEnd_of_mem hA hk a htrans

/-- The restriction of `pullback (intMulEnd k)` to `addIdFiber A ℤ a` is topologically
transitive for every `a : A` iff `k ∉ {-1, 0, 1}`. -/
theorem forall_isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (k : ℤ) :
    (∀ a : A, Dynamics.IsTopologicallyTransitive
        (addRestrictPullback (A := A) (intMulEnd k) a)) ↔
      k ∉ ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  refine ⟨fun h ↦
    (isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff hA k a₀).mp (h a₀),
    fun hk a ↦ (isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff hA k a).mpr hk⟩

end FiberTransitivityAndMixing

/-! ### 5. Concrete Non-Vacuity Benchmarks on `Bool` -/

section BoolWitnesses

/-- Concrete benchmark on `Bool` for `k = 2`: `pullback (intMulEnd 2)` is cofinitely sensitive,
not equicontinuous, has empty equicontinuity locus, and is topologically mixing and positively
topologically transitive on every invariant origin fiber. -/
theorem bool_intMulEnd_two_witness :
    @Dynamics.IsCofinitelySensitive (ℤ → Bool)
        (stdIntCantorMetricSpace Bool).toPseudoMetricSpace
        (pullback (A := Bool) (intMulEnd 2)) ∧
      ¬ @Equicontinuous ℕ (ℤ → Bool) (ℤ → Bool) Pi.topologicalSpace
          (stdIntCantorMetricSpace Bool).toUniformSpace
          (fun n : ℕ ↦ (pullback (A := Bool) (intMulEnd 2))^[n]) ∧
      @Dynamics.equicontinuousPts (ℤ → Bool)
          (stdIntCantorMetricSpace Bool).toUniformSpace
          (pullback (A := Bool) (intMulEnd 2)) = ∅ ∧
      (∀ a : Bool, Dynamics.IsTopologicallyMixing (addRestrictPullback (A := Bool)
        (intMulEnd 2) a)) ∧
      (∀ a : Bool, Dynamics.IsPosTopologicallyTransitive (addRestrictPullback (A := Bool)
        (intMulEnd 2) a)) := by
  have hcard : 2 ≤ Fintype.card Bool := by decide
  have hk : (2 : ℤ) ∉ ({-1, 0, 1} : Set ℤ) := by decide
  refine ⟨isCofinitelySensitive_pullback_intMulEnd_of_not_mem hcard hk, ?_,
    equicontinuousPts_pullback_intMulEnd_eq_empty_of_not_mem hcard hk,
    (forall_isTopologicallyMixing_addRestrictPullback_intMulEnd_iff hcard 2).mpr hk,
    (forall_isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff hcard 2).mpr hk⟩
  rw [equicontinuous_pullback_intMulEnd_iff_not_isCofinitelySensitive hcard 2, not_not]
  exact isCofinitelySensitive_pullback_intMulEnd_of_not_mem hcard hk

/-- Concrete benchmark on `Bool` for `k = -1`: `pullback (intMulEnd (-1))` is equicontinuous, not
cofinitely sensitive, has every point as an equicontinuous point, and fails topological transitivity
on every invariant origin fiber. -/
theorem bool_intMulEnd_neg_one_witness :
    @Equicontinuous ℕ (ℤ → Bool) (ℤ → Bool) Pi.topologicalSpace
        (stdIntCantorMetricSpace Bool).toUniformSpace
        (fun n : ℕ ↦ (pullback (A := Bool) (intMulEnd (-1)))^[n]) ∧
      ¬ @Dynamics.IsCofinitelySensitive (ℤ → Bool)
          (stdIntCantorMetricSpace Bool).toPseudoMetricSpace
          (pullback (A := Bool) (intMulEnd (-1))) ∧
      @Dynamics.equicontinuousPts (ℤ → Bool)
          (stdIntCantorMetricSpace Bool).toUniformSpace
          (pullback (A := Bool) (intMulEnd (-1))) = Set.univ ∧
      (∀ a : Bool, ¬ Dynamics.IsTopologicallyTransitive (addRestrictPullback (A := Bool)
        (intMulEnd (-1)) a)) := by
  have hcard : 2 ≤ Fintype.card Bool := by decide
  have hk : (-1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by decide
  have heq : @Equicontinuous ℕ (ℤ → Bool) (ℤ → Bool) Pi.topologicalSpace
      (stdIntCantorMetricSpace Bool).toUniformSpace
      (fun n : ℕ ↦ (pullback (A := Bool) (intMulEnd (-1)))^[n]) :=
    equicontinuous_pullback_intMulEnd_of_mem hk
  refine ⟨heq, ?_,
    (@Dynamics.equicontinuous_iff_equicontinuousPts_eq_univ (ℤ → Bool)
      (stdIntCantorMetricSpace Bool).toUniformSpace _).mp heq, ?_⟩
  · exact (equicontinuous_pullback_intMulEnd_iff_not_isCofinitelySensitive hcard (-1)).mp heq
  · intro a htrans
    exact (isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff hcard (-1) a).mp htrans hk

end BoolWitnesses

end Papers.arxiv_2607_06423

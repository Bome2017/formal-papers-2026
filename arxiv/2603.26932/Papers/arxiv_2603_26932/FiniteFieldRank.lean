module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Symmetric Matrix Rank Distributions over Finite Fields

This module formalizes the finite-field symmetric matrix rank distribution, congruence normal form
in arbitrary characteristic, and non-asymptotic convergence bound from `arXiv:2603.26932v1` under
standard Lean axioms, together with shared finite- and infinite-product bounds reused by
`RectangularRankZeta.lean` (which formalizes uniform rectangular matrix rank bounds and the Euler
product of $\mathbb{F}_p[x]$) and downstream profinite statistics modules.

## Main declarations

* `Papers.«arxiv-2603.26932».symMatrixFinset`: the finite set of symmetric `n × n` matrices over a
  finite field `F`, with exact cardinality `card_symMatrixFinset`.
* `Papers.«arxiv-2603.26932».unifSymRankProb`: probability that a uniformly chosen symmetric
  `n × n` matrix over `F` has rank `r`.
* `Papers.«arxiv-2603.26932».exists_isSymm_congruence_fromBlocks`: congruence normal form over an
  arbitrary field (including characteristic `2`).
* `Papers.«arxiv-2603.26932».unifSymRankProb_eq`: Carlitz--MacWilliams closed form for symmetric
  corank-`k` probability.
* `Papers.«arxiv-2603.26932».symRankLimitProb`: limiting symmetric corank-`k` probability as
  `n → ∞`.
* `Papers.«arxiv-2603.26932».abs_unifSymRankProb_sub_symRankLimitProb_le`: non-asymptotic `3 / q^n`
  convergence bound, yielding `tendsto_unifSymRankProb`.

## Source correspondence

* Section 4.2, `\label{eq:BlueClaw}` (`arXiv:2603.26932v1`): `symRankLimitProb`,
  `tendsto_unifSymRankProb`.
* Section 4.3, `\label{eq:NoisyHut}` (`arXiv:2603.26932v1`):
  `abs_unifSymRankProb_sub_symRankLimitProb_le`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Topology
open Filter Matrix

/-! ### Elementary product and infinite-product helpers -/

/-- Splits off the left endpoint `a` of a product over `Finset.Icc a b` when `a ≤ b`. -/
lemma prod_Icc_cons {a b : ℕ} (h : a ≤ b) (f : ℕ → ℝ) :
    f a * (∏ j ∈ Finset.Icc (a + 1) b, f j) = ∏ j ∈ Finset.Icc a b, f j := by
  have hins : insert a (Finset.Icc (a + 1) b) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.prod_insert (by simp)]

/-- Concatenates products over `Finset.Icc a b` and `Finset.Icc (b + 1) c`. -/
lemma prod_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∏ j ∈ Finset.Icc a b, f j) * (∏ j ∈ Finset.Icc (b + 1) c, f j) =
      ∏ j ∈ Finset.Icc a c, f j := by
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.prod_union (Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_Icc] at hx₁ hx₂; omega)]

/-- Elementary Weierstrass-type bounds `0 ≤ ∏ (1 - a_i) ≤ 1` and `1 - ∑ a_i ≤ ∏ (1 - a_i)` for
factors with `0 ≤ a_i ≤ 1`. -/
lemma prod_one_sub_bounds {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    0 ≤ (∏ i ∈ s, (1 - a i)) ∧
      (∏ i ∈ s, (1 - a i)) ≤ 1 ∧
      1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    obtain ⟨hp0, hp1, hsum⟩ := ih
      (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    refine ⟨mul_nonneg (by linarith) hp0, ?_, ?_⟩
    · exact (mul_le_mul (by linarith) hp1 hp0 zero_le_one).trans_eq (one_mul 1)
    · have hmul : (1 - a x) * (1 - ∑ i ∈ t, a i) ≤ (1 - a x) * ∏ i ∈ t, (1 - a i) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have hnonneg : 0 ≤ a x * ∑ i ∈ t, a i :=
        mul_nonneg hx0 (Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      linarith

/-- Nonnegative summable sequences `a : ℕ → ℝ` give multipliable sequences `1 - a i`. -/
lemma multipliable_one_sub_of_nonneg {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hs : Summable a) :
    Multipliable (fun i ↦ 1 - a i) := by
  refine multipliable_one_sub_of_summable ?_
  simpa [Real.norm_of_nonneg (ha0 _)] using hs

/-- Infinite-product Weierstrass bounds `0 ≤ ∏' (1 - a_i) ≤ 1` and `1 - ∑' a_i ≤ ∏' (1 - a_i)`
for summable sequences `0 ≤ a_i ≤ 1`. -/
lemma tprod_one_sub_bounds {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hs : Summable a) :
    0 ≤ (∏' i : ℕ, (1 - a i)) ∧
      (∏' i : ℕ, (1 - a i)) ≤ 1 ∧
      1 - (∑' i : ℕ, a i) ≤ ∏' i : ℕ, (1 - a i) := by
  have hm : Multipliable (fun i ↦ 1 - a i) := multipliable_one_sub_of_nonneg ha0 hs
  have ht : Tendsto (fun N ↦ ∏ i ∈ Finset.range N, (1 - a i)) atTop (𝓝 (∏' i, (1 - a i))) :=
    hm.hasProd.tendsto_prod_nat
  have hst : Tendsto (fun N ↦ 1 - ∑ i ∈ Finset.range N, a i) atTop (𝓝 (1 - ∑' i, a i)) :=
    tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat
  refine ⟨ge_of_tendsto' ht fun N ↦
      (prod_one_sub_bounds (Finset.range N) a (fun i _ ↦ ha0 i) (fun i _ ↦ ha1 i)).1,
    le_of_tendsto' ht fun N ↦
      (prod_one_sub_bounds (Finset.range N) a (fun i _ ↦ ha0 i) (fun i _ ↦ ha1 i)).2.1,
    le_of_tendsto_of_tendsto' hst ht fun N ↦
      (prod_one_sub_bounds (Finset.range N) a (fun i _ ↦ ha0 i) (fun i _ ↦ ha1 i)).2.2⟩

/-- Splits `∏' i, (1 - a i)` into the finite prefix `Finset.range M` times the shifted tail. -/
lemma tprod_one_sub_eq_prod_range_mul_shift {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hs : Summable a) (M : ℕ) :
    (∏' i : ℕ, (1 - a i)) =
      (∏ i ∈ Finset.range M, (1 - a i)) * ∏' j : ℕ, (1 - a (j + M)) := by
  have hm : Multipliable (fun i ↦ 1 - a i) := multipliable_one_sub_of_nonneg ha0 hs
  have hs' : Summable (fun j ↦ a (j + M)) := (summable_nat_add_iff M).2 hs
  have hm' : Multipliable (fun j ↦ 1 - a (j + M)) :=
    multipliable_one_sub_of_nonneg (fun j ↦ ha0 (j + M)) hs'
  have ht1 : Tendsto (fun N ↦ ∏ i ∈ Finset.range (N + M), (1 - a i))
      atTop (𝓝 (∏' i, (1 - a i))) :=
    hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat M)
  have ht2 : Tendsto (fun N ↦ (∏ i ∈ Finset.range M, (1 - a i)) *
      ∏ j ∈ Finset.range N, (1 - a (j + M)))
      atTop (𝓝 ((∏ i ∈ Finset.range M, (1 - a i)) * ∏' j, (1 - a (j + M)))) :=
    hm'.hasProd.tendsto_prod_nat.const_mul _
  have heq : (fun N ↦ ∏ i ∈ Finset.range (N + M), (1 - a i)) =
      fun N ↦ (∏ i ∈ Finset.range M, (1 - a i)) * ∏ j ∈ Finset.range N, (1 - a (j + M)) := by
    ext N
    rw [add_comm N M, Finset.prod_range_add]
    exact congr_arg _ (Finset.prod_congr rfl fun j _ ↦ by rw [add_comm M j])
  exact tendsto_nhds_unique ht1 (heq ▸ ht2)

/-- Distance bound `|x - y| ≤ max a b` when `x ∈ [1 - a, 1]` and `y ∈ [1 - b, 1]`. -/
lemma abs_sub_le_of_mem_Icc {x y a b : ℝ}
    (hx1 : 1 - a ≤ x) (hx2 : x ≤ 1) (hy1 : 1 - b ≤ y) (hy2 : y ≤ 1) :
    |x - y| ≤ max a b := by
  rw [abs_le]
  exact ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩

/-- Closed-form geometric series identity for `∑' m : ℕ, 1 / q ^ (a + d * m)` when `2 ≤ q` and
`1 ≤ d`. -/
lemma tsum_inv_pow_shift {q : ℝ} (hq : 2 ≤ q) (a d : ℕ) (hd : 1 ≤ d) :
    (∑' m : ℕ, 1 / q ^ (a + d * m)) = (1 / q ^ a) / (1 - 1 / q ^ d) := by
  have hqd1 : 1 < q ^ d := one_lt_pow₀ (by linarith : 1 < q) (by omega)
  have hr0 : 0 ≤ 1 / q ^ d := by positivity
  have hr1 : 1 / q ^ d < 1 := (div_lt_one (by positivity)).2 hqd1
  have heq : (fun m : ℕ ↦ 1 / q ^ (a + d * m)) = fun m : ℕ ↦ (1 / q ^ a) * (1 / q ^ d) ^ m := by
    ext m
    rw [pow_add, pow_mul, one_div, one_div, one_div, mul_inv, inv_pow]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]

/-! ### Part 1: Uniform symmetric matrices over a finite field -/

/-- The finite set of symmetric `n × n` matrices over a finite type `F`. -/
noncomputable def symMatrixFinset (F : Type*) [Fintype F] (n : ℕ) :
    Finset (Matrix (Fin n) (Fin n) F) := by
  classical
  exact Finset.univ.filter fun M ↦ M.IsSymm

@[simp]
theorem mem_symMatrixFinset {F : Type*} [Fintype F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} :
    M ∈ symMatrixFinset F n ↔ M.IsSymm := by
  unfold symMatrixFinset
  simp

private lemma two_mul_sum_range_add_one (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, (j + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma card_upperTriIdx (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 ≤ p.2 } = n * (n + 1) / 2 := by
  let e : { p : Fin n × Fin n // p.1 ≤ p.2 } ≃ Σ j : Fin n, Fin (j.1 + 1) :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.1, Nat.lt_succ_of_le p.2⟩⟩
      invFun := fun s ↦ ⟨(⟨s.2.1, lt_of_le_of_lt (Nat.le_of_lt_succ s.2.2) s.1.2⟩, s.1),
        Nat.le_of_lt_succ s.2.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1)]
  have h2 := two_mul_sum_range_add_one n
  omega

/-- Exact cardinality of the finite set of symmetric `n × n` matrices over a finite type `F`,
established by bijection with upper-triangular entries `{ p : Fin n × Fin n // p.1 ≤ p.2 } → F`. -/
theorem card_symMatrixFinset (F : Type*) [Fintype F] (n : ℕ) :
    (symMatrixFinset F n).card = (Fintype.card F) ^ (n * (n + 1) / 2) := by
  classical
  let e : { M : Matrix (Fin n) (Fin n) F // M ∈ symMatrixFinset F n } ≃
      ({ p : Fin n × Fin n // p.1 ≤ p.2 } → F) :=
    { toFun := fun M p ↦ M.1 p.1.1 p.1.2
      invFun := fun u ↦ ⟨Matrix.of fun i j ↦
          if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩, by
        rw [mem_symMatrixFinset, Matrix.IsSymm]
        ext i j
        simp only [transpose_apply, of_apply]
        by_cases hij : j ≤ i <;> by_cases hji : i ≤ j
        · obtain rfl : i = j := le_antisymm hji hij; simp
        · simp [hij, hji]
        · simp [hij, hji]
        · exact absurd (le_of_not_ge hij) hji⟩
      left_inv := fun ⟨M, hM⟩ ↦ by
        rw [mem_symMatrixFinset] at hM
        ext i j; simp only [of_apply]; split_ifs with hij
        · rfl
        · exact hM.apply i j
      right_inv := fun u ↦ by ext ⟨⟨i, j⟩, hij⟩; simp [hij] }
  calc (symMatrixFinset F n).card
      = Fintype.card { M : Matrix (Fin n) (Fin n) F // M ∈ symMatrixFinset F n } :=
        (Fintype.card_coe _).symm
    _ = Fintype.card ({ p : Fin n × Fin n // p.1 ≤ p.2 } → F) := Fintype.card_congr e
    _ = (Fintype.card F) ^ Fintype.card { p : Fin n × Fin n // p.1 ≤ p.2 } := Fintype.card_fun
    _ = (Fintype.card F) ^ (n * (n + 1) / 2) := by rw [card_upperTriIdx]

/-- Probability that a uniformly chosen symmetric `n × n` matrix over a finite field `F`
has rank `r`. -/
noncomputable def unifSymRankProb (F : Type*) [Field F] [Fintype F] (n r : ℕ) : ℝ := by
  classical
  exact (((symMatrixFinset F n).filter fun M ↦ M.rank = r).card : ℝ) /
    ((symMatrixFinset F n).card : ℝ)

theorem unifSymRankProb_def (F : Type*) [Field F] [Fintype F] (n r : ℕ)
    [DecidablePred fun M : Matrix (Fin n) (Fin n) F ↦ M.rank = r] :
    unifSymRankProb F n r =
      (((symMatrixFinset F n).filter fun M ↦ M.rank = r).card : ℝ) /
        ((symMatrixFinset F n).card : ℝ) := by
  unfold unifSymRankProb
  congr 3; ext M; simp only [Finset.mem_filter]

/-! #### Symmetric congruence normal form over an arbitrary field -/

private lemma rank_fromBlocks_diag {F : Type*} [Field F] {r₁ r₂ c₁ c₂ : Type*}
    [Fintype c₁] [Fintype c₂] (A : Matrix r₁ c₁ F) (D : Matrix r₂ c₂ F) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let eOut : (r₁ ⊕ r₂ → F) ≃ₗ[F] (r₁ → F) × (r₂ → F) :=
    LinearEquiv.sumArrowLequivProdArrow r₁ r₂ F F
  have hrange :
      Submodule.map eOut.toLinearMap (LinearMap.range (fromBlocks A 0 0 D).mulVecLin) =
        (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_prod,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, hxy⟩
      refine ⟨⟨x ∘ Sum.inl, ?_⟩, ⟨x ∘ Sum.inr, ?_⟩⟩
      · have h1 := congr_arg Prod.fst hxy
        ext i
        simpa [eOut, fromBlocks_mulVec] using congr_fun h1 i
      · have h2 := congr_arg Prod.snd hxy
        ext j
        simpa [eOut, fromBlocks_mulVec] using congr_fun h2 j
    · rintro ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
      refine ⟨Sum.elim (A *ᵥ x₁) (D *ᵥ x₂), ⟨Sum.elim x₁ x₂, ?_⟩, ?_⟩
      · simp [fromBlocks_mulVec]
      · ext i <;> simp [eOut]
  rw [Matrix.rank, Matrix.rank, Matrix.rank, ← LinearEquiv.finrank_map_eq eOut, hrange,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

private lemma isUnit_of_rank_eq_card {F : Type*} [Field F] {m : ℕ}
    (Q : Matrix (Fin m) (Fin m) F) (hr : Q.rank = m) : IsUnit Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hker_pos : 0 < Module.finrank F (LinearMap.ker Q.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, hQv⟩, Subtype.coe_ne_coe.1 hv0⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  unfold Matrix.rank at hr
  omega

/-- Over any field `F` (both odd and even characteristic), every symmetric matrix
`M : Matrix (Fin n) (Fin n) F` of rank `r = M.rank` is congruent via `G ∈ GL_n(F)` to a
block-diagonal matrix `fromBlocks Q 0 0 0` with `Q ∈ GL_r(F)` symmetric. -/
theorem exists_isSymm_congruence_fromBlocks {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (hM : M.IsSymm) :
    ∃ (G : Matrix.GeneralLinearGroup (Fin n) F)
      (Q : Matrix.GeneralLinearGroup (Fin M.rank) F)
      (e : Fin n ≃ Fin M.rank ⊕ Fin (n - M.rank)),
      (Q : Matrix (Fin M.rank) (Fin M.rank) F).IsSymm ∧
      (G : Matrix (Fin n) (Fin n) F)ᵀ * M * (G : Matrix (Fin n) (Fin n) F) =
        (fromBlocks (Q : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0).submatrix e e := by
  obtain ⟨V, U, e₀, hV, hU, hVMU⟩ := Matrix.exists_rank_normal_form M
  let e : Fin n ≃ Fin M.rank ⊕ Fin (n - M.rank) :=
    e₀.trans (Equiv.refl (Fin M.rank) |>.sumCongr (finCongr (by simp)))
  have hVMU' : V * M * U =
      (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0).submatrix e e := by
    rw [hVMU]
    ext i j
    rcases he₁ : e₀ i with i₁ | i₂ <;> rcases he₂ : e₀ j with j₁ | j₂ <;> simp [e, he₁, he₂]
  obtain ⟨uV, rfl⟩ := hV
  let Vinv : Matrix (Fin n) (Fin n) F := ↑uV⁻¹
  have hVinv_mul : Vinv * (↑uV : Matrix (Fin n) (Fin n) F) = 1 := Units.inv_mul uV
  have hMU_inr : ∀ (i : Fin n) (j : Fin (n - M.rank)), (M * U) i (e.symm (Sum.inr j)) = 0 := by
    have hMU : M * U = Vinv *
        (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0 0).submatrix e e := by
      calc M * U = (Vinv * (↑uV : Matrix (Fin n) (Fin n) F)) * (M * U) := by
            rw [hVinv_mul, Matrix.one_mul]
        _ = Vinv * ((↑uV : Matrix (Fin n) (Fin n) F) * M * U) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hVMU']
    intro i j
    rw [hMU, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases hk : e k with k₁ | k₂ <;> simp [hk]
  let B : Matrix (Fin M.rank ⊕ Fin (n - M.rank)) (Fin M.rank ⊕ Fin (n - M.rank)) F :=
    (Uᵀ * M * U).submatrix e.symm e.symm
  have hB_symm : B.IsSymm := by
    rw [Matrix.IsSymm]; ext x y; simp only [B, transpose_apply, submatrix_apply]
    have hUMU : (Uᵀ * M * U).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]
    exact hUMU.apply _ _
  have hB_col_inr : ∀ x (j : Fin (n - M.rank)), B x (Sum.inr j) = 0 := by
    intro x j
    simp only [B, submatrix_apply, Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hMU_inr k j, mul_zero]
  have hB_row_inr : ∀ (i : Fin (n - M.rank)) y, B (Sum.inr i) y = 0 := fun i y ↦
    (hB_symm.apply (Sum.inr i) y).symm.trans (hB_col_inr y i)
  let Q₀ : Matrix (Fin M.rank) (Fin M.rank) F := B.toBlocks₁₁
  have hB_eq : B = fromBlocks Q₀ 0 0 0 := by
    rw [← fromBlocks_toBlocks B]; congr 1
    · ext i j; exact hB_col_inr (Sum.inl i) j
    · ext i j; exact hB_row_inr i (Sum.inl j)
    · ext i j; exact hB_col_inr (Sum.inr i) j
  have hQ₀_symm : Q₀.IsSymm := (isSymm_fromBlocks_iff.1 (hB_eq ▸ hB_symm)).1
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).1 hU
  have hUTdet : IsUnit Uᵀ.det := by simpa [det_transpose] using hUdet
  have hQ₀_rank : Q₀.rank = M.rank := by
    have h1 : B.rank = M.rank := by
      rw [Matrix.rank_submatrix, Matrix.rank_mul_eq_left_of_isUnit_det U (Uᵀ * M) hUdet,
        Matrix.rank_mul_eq_right_of_isUnit_det Uᵀ M hUTdet]
    rw [hB_eq, rank_fromBlocks_diag, Matrix.rank_zero, add_zero] at h1
    exact h1
  obtain ⟨uU, rfl⟩ := hU
  obtain ⟨uQ, huQ⟩ := isUnit_of_rank_eq_card Q₀ hQ₀_rank
  refine ⟨uU, uQ, e, huQ.symm ▸ hQ₀_symm, ?_⟩
  rw [huQ, ← hB_eq]; ext i j; simp [B]

/-! #### Symmetric bordering rank transition and Carlitz--MacWilliams closed form -/

private def borderZero {F : Type*} [Zero F] {k : ℕ} (v₂ : Fin k → F) (c : F) :
    Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) F :=
  fromBlocks 0 (Matrix.of fun i _ ↦ v₂ i) (Matrix.of fun _ j ↦ v₂ j) (Matrix.of fun _ _ ↦ c)

private lemma rank_borderZero {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (v₂ : Fin k → F) (c : F) :
    (borderZero v₂ c).rank = if v₂ = 0 then (if c = 0 then 0 else 1) else 2 := by
  split_ifs with hv₂ hc
  · subst hv₂; subst hc
    have h0 : borderZero (0 : Fin k → F) (0 : F) = 0 := by
      ext (i | i) (j | j) <;> simp [borderZero]
    rw [h0, Matrix.rank_zero]
  · subst hv₂
    let w : Fin k ⊕ Fin 1 → F := Sum.elim 0 (fun _ ↦ 1)
    have hw0 : w ≠ 0 := fun h ↦ by simpa [w] using congr_fun h (Sum.inr 0)
    have hrange : LinearMap.range (borderZero (0 : Fin k → F) c).mulVecLin =
        Submodule.span F {w} := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨c * x (Sum.inr 0), ?_⟩
        ext (i | i)
        · simp [borderZero, mulVec, dotProduct, w]
        · fin_cases i; simp [borderZero, mulVec, dotProduct, w]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_range]
        refine ⟨Sum.elim 0 (fun _ ↦ c⁻¹), ?_⟩
        ext (i | i)
        · simp [borderZero, mulVec, dotProduct, w]
        · fin_cases i; simp [borderZero, mulVec, dotProduct, w, mul_inv_cancel₀ hc]
    rw [Matrix.rank, hrange, finrank_span_singleton hw0]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀, v₂ j₀ ≠ 0 := Function.ne_iff.1 hv₂
    let u₁ : Fin k ⊕ Fin 1 → F := Sum.elim v₂ 0
    let u₂ : Fin k ⊕ Fin 1 → F := Sum.elim 0 (fun _ ↦ 1)
    have hrange : LinearMap.range (borderZero v₂ c).mulVecLin = Submodule.span F {u₁, u₂} := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        rw [Submodule.mem_span_pair]
        refine ⟨x (Sum.inr 0), (∑ j : Fin k, v₂ j * x (Sum.inl j)) + c * x (Sum.inr 0), ?_⟩
        ext (i | i)
        · simp [borderZero, mulVec, dotProduct, u₁, u₂, mul_comm]
        · fin_cases i; simp [borderZero, mulVec, dotProduct, u₁, u₂]
      · rw [Submodule.span_le]
        rintro y (rfl | rfl) <;> rw [SetLike.mem_coe, LinearMap.mem_range]
        · refine ⟨Sum.elim ((-(v₂ j₀)⁻¹ * c) • Pi.single j₀ 1) (fun _ ↦ 1), ?_⟩
          ext (i | i)
          · simp [borderZero, mulVec, dotProduct, u₁]
          · fin_cases i
            simp [borderZero, mulVec, dotProduct, u₁, Pi.single_apply, ← mul_assoc,
              mul_inv_cancel₀ hj₀]
        · refine ⟨Sum.elim ((v₂ j₀)⁻¹ • Pi.single j₀ 1) 0, ?_⟩
          ext (i | i)
          · simp [borderZero, mulVec, dotProduct, u₂]
          · fin_cases i; simp [borderZero, mulVec, dotProduct, u₂, Pi.single_apply,
              mul_inv_cancel₀ hj₀]
    have hdisj : Disjoint (Submodule.span F {u₁}) (Submodule.span F {u₂}) := by
      rw [Submodule.disjoint_def]
      intro w hw₁ hw₂
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw₁
      obtain ⟨b, hab⟩ := Submodule.mem_span_singleton.1 hw₂
      have h1 : a * v₂ j₀ = 0 := by simpa [u₁, u₂] using (congr_fun hab (Sum.inl j₀)).symm
      rcases mul_eq_zero.1 h1 with rfl | hbad
      · simp
      · exact absurd hbad hj₀
    have hu₁ : u₁ ≠ 0 := fun h ↦ hj₀ (by simpa [u₁] using congr_fun h (Sum.inl j₀))
    have hu₂ : u₂ ≠ 0 := fun h ↦ by simpa [u₂] using congr_fun h (Sum.inr 0)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F {u₁}) (Submodule.span F {u₂})
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu₁,
      finrank_span_singleton hu₂] at hsup
    rw [Matrix.rank, hrange, ← Set.singleton_union, Submodule.span_union, hsup]

private def borderSymBlock {F : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F) (c : F) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F :=
  fromBlocks M (Matrix.of fun i _ ↦ v i) (Matrix.of fun _ j ↦ v j) (Matrix.of fun _ _ ↦ c)

private lemma borderSym_fiber_counts {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (hM : M.IsSymm) (r' : ℕ) :
    (by classical exact ((Finset.univ : Finset ((Fin n → F) × F)).filter
        fun vc ↦ (borderSymBlock M vc.1 vc.2).rank = r').card) =
      if r' = M.rank then (Fintype.card F) ^ M.rank
      else if r' = M.rank + 1 then (Fintype.card F) ^ M.rank * (Fintype.card F - 1)
      else if r' = M.rank + 2 then
        (Fintype.card F) ^ M.rank * ((Fintype.card F) ^ (n - M.rank) - 1) * Fintype.card F
      else 0 := by
  classical
  set q := Fintype.card F
  set r := M.rank
  obtain ⟨G, Q, e, _, hGMG⟩ := exists_isSymm_congruence_fromBlocks M hM
  let G0 : Matrix (Fin n) (Fin n) F := G
  let G0inv : Matrix (Fin n) (Fin n) F := ↑G⁻¹
  let Q0 : Matrix (Fin r) (Fin r) F := Q
  let Q0inv : Matrix (Fin r) (Fin r) F := ↑Q⁻¹
  have hG0_mul_inv : G0 * G0inv = 1 := Units.mul_inv G
  have hG0_inv_mul : G0inv * G0 = 1 := Units.inv_mul G
  have hQ0_mul_inv : Q0 * Q0inv = 1 := Units.mul_inv Q
  have hQ0_inv_mul : Q0inv * Q0 = 1 := Units.inv_mul Q
  let quad : (Fin r → F) → F := fun v₁ ↦ ∑ i, ∑ j, v₁ i * Q0inv i j * v₁ j
  let φ : ((Fin n → F) × F) ≃ ((Fin r → F) × (Fin (n - r) → F) × F) :=
    { toFun := fun ⟨v, c⟩ ↦
        let w := (G0ᵀ *ᵥ v) ∘ e.symm
        (w ∘ Sum.inl, w ∘ Sum.inr, c - quad (w ∘ Sum.inl))
      invFun := fun ⟨v₁, v₂, c'⟩ ↦ (G0invᵀ *ᵥ (Sum.elim v₁ v₂ ∘ e), c' + quad v₁)
      left_inv := fun ⟨v, c⟩ ↦ by
        have hw : Sum.elim (((G0ᵀ *ᵥ v) ∘ e.symm) ∘ Sum.inl)
            (((G0ᵀ *ᵥ v) ∘ e.symm) ∘ Sum.inr) ∘ e = G0ᵀ *ᵥ v := by
          ext i; simp only [Function.comp_apply]
          rcases hk : e i with i₁ | i₂ <;> simp [← hk]
        have hv : G0invᵀ *ᵥ (G0ᵀ *ᵥ v) = v := by
          rw [mulVec_mulVec, ← transpose_mul, hG0_mul_inv, transpose_one, one_mulVec]
        exact Prod.ext (by dsimp only; rw [hw, hv]) (sub_add_cancel c _)
      right_inv := fun ⟨v₁, v₂, c'⟩ ↦ by
        have hv : G0ᵀ *ᵥ (G0invᵀ *ᵥ (Sum.elim v₁ v₂ ∘ e)) = Sum.elim v₁ v₂ ∘ e := by
          rw [mulVec_mulVec, ← transpose_mul, hG0_inv_mul, transpose_one, one_mulVec]
        have h1 : ((Sum.elim v₁ v₂ ∘ e) ∘ e.symm) ∘ Sum.inl = v₁ := by ext i; simp
        have h2 : ((Sum.elim v₁ v₂ ∘ e) ∘ e.symm) ∘ Sum.inr = v₂ := by ext j; simp
        simp [hv, h1, h2] }
  have hrank_φ : ∀ vc : (Fin n → F) × F,
      (borderSymBlock M vc.1 vc.2).rank = r + (borderZero (φ vc).2.1 (φ vc).2.2).rank := by
    rintro ⟨v, c⟩
    set w := (G0ᵀ *ᵥ v) ∘ e.symm
    set v₁ : Fin r → F := w ∘ Sum.inl
    set v₂ : Fin (n - r) → F := w ∘ Sum.inr
    let L₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F := fromBlocks G0ᵀ 0 0 1
    let R₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F := fromBlocks G0 0 0 1
    have hR₁_det : IsUnit R₁.det := by
      rw [det_fromBlocks_zero₂₁, det_one, mul_one]
      exact (Matrix.isUnit_iff_isUnit_det G0).1 G.isUnit
    have hL₁_det : IsUnit L₁.det := by
      rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det G0).1 G.isUnit
    let eA : (Fin r ⊕ (Fin (n - r) ⊕ Fin 1)) ≃ (Fin n ⊕ Fin 1) :=
      (Equiv.sumAssoc (Fin r) (Fin (n - r)) (Fin 1)).symm.trans
        (e.symm.sumCongr (Equiv.refl (Fin 1)))
    let B₁₂ : Matrix (Fin r) (Fin (n - r) ⊕ Fin 1) F :=
      Matrix.of fun i y ↦ match y with | Sum.inl _ => 0 | Sum.inr _ => v₁ i
    let D₀ : Matrix (Fin (n - r) ⊕ Fin 1) (Fin (n - r) ⊕ Fin 1) F := borderZero v₂ c
    have hsub : (L₁ * borderSymBlock M v c * R₁).submatrix eA eA = fromBlocks Q0 B₁₂ B₁₂ᵀ D₀ := by
      have hmid : L₁ * borderSymBlock M v c * R₁ =
          fromBlocks (G0ᵀ * M * G0) (G0ᵀ * Matrix.of fun i _ ↦ v i)
            ((Matrix.of fun _ j ↦ v j) * G0) (Matrix.of fun _ _ ↦ c) := by
        simp [L₁, R₁, borderSymBlock, fromBlocks_multiply, Matrix.mul_assoc]
      rw [hmid, hGMG]
      ext (i | (j | l)) (i' | (j' | l'))
      · simp [eA, Q0]
      · simp [eA, B₁₂]
      · fin_cases l'; simp [eA, B₁₂, v₁, w, mulVec, dotProduct, Matrix.mul_apply]
      · simp [eA, B₁₂]
      · simp [eA, D₀, borderZero]
      · fin_cases l'; simp [eA, D₀, borderZero, v₂, w, mulVec, dotProduct, Matrix.mul_apply]
      · fin_cases l; simp [eA, B₁₂, v₁, w, mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      · fin_cases l
        simp [eA, D₀, borderZero, v₂, w, mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      · fin_cases l; fin_cases l'; simp [eA, D₀, borderZero]
    let X : Matrix (Fin r) (Fin (n - r) ⊕ Fin 1) F := Q0inv * B₁₂
    let Y : Matrix (Fin (n - r) ⊕ Fin 1) (Fin r) F := B₁₂ᵀ * Q0inv
    let L₂ := fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 (-Y)
      (1 : Matrix (Fin (n - r) ⊕ Fin 1) (Fin (n - r) ⊕ Fin 1) F)
    let R₂ := fromBlocks (1 : Matrix (Fin r) (Fin r) F) (-X) 0
      (1 : Matrix (Fin (n - r) ⊕ Fin 1) (Fin (n - r) ⊕ Fin 1) F)
    have hR₂_det : IsUnit R₂.det := by
      rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]; exact isUnit_one
    have hL₂_det : IsUnit L₂.det := by
      rw [det_fromBlocks_zero₁₂, det_one, det_one, mul_one]; exact isUnit_one
    have hschur : L₂ * fromBlocks Q0 B₁₂ B₁₂ᵀ D₀ * R₂ =
        fromBlocks Q0 0 0 (borderZero v₂ (c - quad v₁)) := by
      have hYX : D₀ - Y * B₁₂ = borderZero v₂ (c - quad v₁) := by
        ext (j₁ | l₁) (j₂ | l₂)
        · simp [D₀, borderZero, Y, B₁₂, Matrix.mul_apply]
        · simp [D₀, borderZero, Y, B₁₂, Matrix.mul_apply]
        · simp [D₀, borderZero, Y, B₁₂, Matrix.mul_apply]
        · fin_cases l₁; fin_cases l₂
          have hsum : (Y * B₁₂) (Sum.inr 0) (Sum.inr 0) = quad v₁ := by
            simp only [Y, B₁₂, Matrix.mul_apply, transpose_apply, of_apply, quad]
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
          simp [D₀, borderZero, hsum]
      have hYQ : -Y * Q0 + B₁₂ᵀ = 0 := by simp [Y, Matrix.mul_assoc, hQ0_inv_mul]
      have hQX : Q0 * (-X) + B₁₂ = 0 := by
        calc Q0 * (-X) + B₁₂ = -(Q0 * Q0inv * B₁₂) + B₁₂ := by simp [X, Matrix.mul_assoc]
          _ = 0 := by simp [hQ0_mul_inv]
      simp only [L₂, R₂, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add, hYQ, hQX]
      congr 1; rw [Matrix.neg_mul, ← sub_eq_neg_add]; exact hYX
    have hQ0_rank : Q0.rank = r := by simpa using Matrix.rank_unit Q
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det L₁ _ hL₁_det,
      ← Matrix.rank_mul_eq_left_of_isUnit_det R₁ _ hR₁_det,
      ← Matrix.rank_submatrix _ eA eA, hsub,
      ← Matrix.rank_mul_eq_right_of_isUnit_det L₂ _ hL₂_det,
      ← Matrix.rank_mul_eq_left_of_isUnit_det R₂ _ hR₂_det,
      hschur, rank_fromBlocks_diag, hQ0_rank]
    rfl
  have hcard_eq : ((Finset.univ : Finset ((Fin n → F) × F)).filter
        fun vc ↦ (borderSymBlock M vc.1 vc.2).rank = r').card =
      ((Finset.univ : Finset ((Fin r → F) × (Fin (n - r) → F) × F)).filter
        fun t ↦ r + (borderZero t.2.1 t.2.2).rank = r').card := by
    refine Finset.card_bij (fun vc _ ↦ φ vc) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
    · intro vc hvc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvc ⊢
      rwa [← hrank_φ vc]
    · intro t ht; refine ⟨φ.symm t, ?_, φ.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [hrank_φ, φ.apply_symm_apply]
  rw [hcard_eq]
  simp_rw [rank_borderZero]
  by_cases hr0 : r' = r
  · subst hr0; simp only [↓reduceIte]
    have hfilt : ((Finset.univ : Finset ((Fin r → F) × (Fin (n - r) → F) × F)).filter
        fun t ↦ r + (if t.2.1 = 0 then if t.2.2 = 0 then 0 else 1 else 2) = r) =
        Finset.univ ×ˢ ({(0 : Fin (n - r) → F)} ×ˢ {(0 : F)}) := by
      ext ⟨v₁, v₂, c'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
        true_and]
      split_ifs <;> simp_all
    rw [hfilt]
    simp [q]
  · by_cases hr1 : r' = r + 1
    · subst hr1; simp only [hr0, ↓reduceIte]
      have hfilt : ((Finset.univ : Finset ((Fin r → F) × (Fin (n - r) → F) × F)).filter
          fun t ↦ r + (if t.2.1 = 0 then if t.2.2 = 0 then 0 else 1 else 2) = r + 1) =
          Finset.univ ×ˢ ({(0 : Fin (n - r) → F)} ×ˢ (Finset.univ.erase (0 : F))) := by
        ext ⟨v₁, v₂, c'⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
          Finset.mem_erase, true_and]
        split_ifs <;> simp_all
      rw [hfilt, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [q]
    · by_cases hr2 : r' = r + 2
      · subst hr2; simp only [hr0, hr1, ↓reduceIte]
        have hfilt : ((Finset.univ : Finset ((Fin r → F) × (Fin (n - r) → F) × F)).filter
            fun t ↦ r + (if t.2.1 = 0 then if t.2.2 = 0 then 0 else 1 else 2) = r + 2) =
            Finset.univ ×ˢ ((Finset.univ.erase (0 : Fin (n - r) → F)) ×ˢ Finset.univ) := by
          ext ⟨v₁, v₂, c'⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_erase,
            true_and, and_true]
          split_ifs <;> simp_all
        rw [hfilt, Finset.card_product, Finset.card_product,
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [q, mul_assoc]
      · simp only [hr0, hr1, hr2, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨v₁, v₂, c'⟩ _
        dsimp only
        split_ifs <;> omega

private lemma unifSymRankProb_gt_eq_zero (F : Type*) [Field F] [Fintype F] {n r : ℕ}
    (hr : n < r) : unifSymRankProb F n r = 0 := by
  classical
  unfold unifSymRankProb
  suffices ((symMatrixFinset F n).filter fun M ↦ M.rank = r) = ∅ by simp [this]
  rw [Finset.filter_eq_empty_iff]
  intro M _ hMr
  exact absurd (hMr ▸ M.rank_le_width) (not_le_of_gt hr)

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide)]

private noncomputable def symTransProb (q : ℝ) (n r r' : ℕ) : ℝ :=
  if r' = r then 1 / q ^ (n - r + 1)
  else if r' = r + 1 then (q - 1) / q ^ (n - r + 1)
  else if r' = r + 2 then 1 - 1 / q ^ (n - r)
  else 0

private lemma unifSymRankProb_succ_eq (F : Type*) [Field F] [Fintype F] (n r' : ℕ) :
    unifSymRankProb F (n + 1) r' =
      ∑ r ∈ Finset.range (n + 1),
        unifSymRankProb F n r * symTransProb (Fintype.card F : ℝ) n r r' := by
  classical
  let eIdx : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let eSym : { M' : Matrix (Fin (n + 1)) (Fin (n + 1)) F // M' ∈ symMatrixFinset F (n + 1) } ≃
      { M : Matrix (Fin n) (Fin n) F // M ∈ symMatrixFinset F n } × ((Fin n → F) × F) :=
    { toFun := fun ⟨M', hM'⟩ ↦
        let hMs := mem_symMatrixFinset.1 hM'
        (⟨(M'.submatrix eIdx eIdx).toBlocks₁₁, mem_symMatrixFinset.2
          (isSymm_fromBlocks_iff.1 (by
            rw [fromBlocks_toBlocks]; ext x y; exact hMs.apply _ _)).1⟩,
          (fun i ↦ M' (eIdx (Sum.inl i)) (eIdx (Sum.inr 0)),
           M' (eIdx (Sum.inr 0)) (eIdx (Sum.inr 0))))
      invFun := fun ⟨⟨M, hM⟩, ⟨v, c⟩⟩ ↦
        ⟨(borderSymBlock M v c).submatrix eIdx.symm eIdx.symm, by
          rw [mem_symMatrixFinset, Matrix.IsSymm]; ext i j
          have hb : (borderSymBlock M v c).IsSymm := by
            rw [Matrix.IsSymm]
            ext (x | x) (y | y) <;> simp [borderSymBlock, (mem_symMatrixFinset.1 hM).apply]
          exact hb.apply _ _⟩
      left_inv := fun ⟨M', hM'⟩ ↦ by
        have hMs := mem_symMatrixFinset.1 hM'
        ext i j
        obtain ⟨x, rfl⟩ := eIdx.surjective i
        obtain ⟨y, rfl⟩ := eIdx.surjective j
        rcases x with i' | l <;> rcases y with j' | m
        · simp [borderSymBlock, toBlocks₁₁]
        · fin_cases m; simp [borderSymBlock]
        · fin_cases l; simpa [borderSymBlock] using (hMs.apply _ _).symm
        · fin_cases l; fin_cases m; simp [borderSymBlock]
      right_inv := fun ⟨⟨M, hM⟩, ⟨v, c⟩⟩ ↦ by
        ext <;> simp [borderSymBlock] }
  have hcount : ((symMatrixFinset F (n + 1)).filter fun M ↦ M.rank = r').card =
      ∑ M ∈ symMatrixFinset F n,
        (((Finset.univ : Finset ((Fin n → F) × F)).filter
          fun vc ↦ (borderSymBlock M vc.1 vc.2).rank = r').card) := by
    have h1 : ((symMatrixFinset F (n + 1)).filter fun M ↦ M.rank = r').card =
        Fintype.card { x : { M' // M' ∈ symMatrixFinset F (n + 1) } // x.1.rank = r' } := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨M', hM'⟩ ↦
            ⟨⟨M', (Finset.mem_filter.1 hM').1⟩, (Finset.mem_filter.1 hM').2⟩
          invFun := fun ⟨⟨M', h1⟩, h2⟩ ↦ ⟨M', Finset.mem_filter.2 ⟨h1, h2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have h2 : Fintype.card { x : { M' // M' ∈ symMatrixFinset F (n + 1) } // x.1.rank = r' } =
        Fintype.card { y : { M // M ∈ symMatrixFinset F n } × ((Fin n → F) × F) //
          (borderSymBlock y.1.1 y.2.1 y.2.2).rank = r' } := by
      refine Fintype.card_congr (Equiv.subtypeEquiv eSym fun x ↦ ?_)
      conv_lhs => rw [← eSym.left_inv x]
      change ((borderSymBlock (eSym x).1.1 (eSym x).2.1 (eSym x).2.2).submatrix
        eIdx.symm eIdx.symm).rank = r' ↔ _
      rw [Matrix.rank_submatrix]
    have h3 : Fintype.card { y : { M // M ∈ symMatrixFinset F n } × ((Fin n → F) × F) //
          (borderSymBlock y.1.1 y.2.1 y.2.2).rank = r' } =
        Fintype.card (Σ M : { M // M ∈ symMatrixFinset F n },
          { vc : (Fin n → F) × F // (borderSymBlock M.1 vc.1 vc.2).rank = r' }) :=
      Fintype.card_congr
        { toFun := fun ⟨⟨M, vc⟩, h⟩ ↦ ⟨M, ⟨vc, h⟩⟩
          invFun := fun ⟨M, ⟨vc, h⟩⟩ ↦ ⟨⟨M, vc⟩, h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [h1, h2, h3, Fintype.card_sigma, ← Finset.sum_attach (s := symMatrixFinset F n)]
    refine Finset.sum_congr rfl fun ⟨M, hM⟩ _ ↦ ?_
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun vc ↦ by simp)
  set qN := Fintype.card F
  set q : ℝ := (qN : ℝ)
  have h1lt : 1 < qN := Fintype.one_lt_card
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcard_succ : ((symMatrixFinset F (n + 1)).card : ℝ) =
      ((symMatrixFinset F n).card : ℝ) * q ^ (n + 1) := by
    rw [card_symMatrixFinset, card_symMatrixFinset, tri_succ n, pow_add]
    push_cast
    rfl
  have htrans : ∀ (r : ℕ), r ≤ n →
      ((if r' = r then qN ^ r
        else if r' = r + 1 then qN ^ r * (qN - 1)
        else if r' = r + 2 then qN ^ r * (qN ^ (n - r) - 1) * qN
        else 0 : ℕ) : ℝ) / q ^ (n + 1) = symTransProb q n r r' := by
    intro r hr
    unfold symTransProb
    split_ifs with h0 h1 h2
    · have hpow : q ^ (n + 1) = q ^ r * q ^ (n - r + 1) := by rw [← pow_add]; congr 1; omega
      rw [Nat.cast_pow, hpow]
      field_simp [hq0]; ring
    · have hpow : q ^ (n + 1) = q ^ r * q ^ (n - r + 1) := by rw [← pow_add]; congr 1; omega
      have hsub : ((qN - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [Nat.cast_mul, Nat.cast_pow, hsub, hpow]
      field_simp [hq0]; ring
    · have hpow : q ^ (n + 1) = q ^ r * q ^ (n - r) * q := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have h1pow : 1 ≤ qN ^ (n - r) := Nat.one_le_pow _ _ (by omega)
      have hsub : ((qN ^ (n - r) - 1 : ℕ) : ℝ) = q ^ (n - r) - 1 := by
        rw [Nat.cast_sub h1pow, Nat.cast_pow, Nat.cast_one]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hsub, hpow]
      field_simp [hq0]; ring
    · simp
  unfold unifSymRankProb
  rw [hcount, hcard_succ, Nat.cast_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := symMatrixFinset F n) (t := Finset.range (n + 1)) (g := Matrix.rank)
    (fun M _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le M.rank_le_width))
    (fun M ↦ (((Finset.univ : Finset ((Fin n → F) × F)).filter
      fun vc ↦ (borderSymBlock M vc.1 vc.2).rank = r').card : ℝ))
  rw [← hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hinner : ∑ M ∈ (symMatrixFinset F n).filter (fun M ↦ M.rank = r),
      (((Finset.univ : Finset ((Fin n → F) × F)).filter
        fun vc ↦ (borderSymBlock M vc.1 vc.2).rank = r').card : ℝ) =
      (((symMatrixFinset F n).filter (fun M ↦ M.rank = r)).card : ℝ) *
        (symTransProb q n r r' * q ^ (n + 1)) := by
    have hcongr : ∑ M ∈ (symMatrixFinset F n).filter (fun M ↦ M.rank = r),
        (((Finset.univ : Finset ((Fin n → F) × F)).filter
          fun vc ↦ (borderSymBlock M vc.1 vc.2).rank = r').card : ℝ) =
        ∑ _M ∈ (symMatrixFinset F n).filter (fun M ↦ M.rank = r),
          (symTransProb q n r r' * q ^ (n + 1)) := by
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      obtain ⟨hMs, hMr⟩ := Finset.mem_filter.1 hM
      rw [borderSym_fiber_counts M (mem_symMatrixFinset.1 hMs) r', hMr, ← htrans r hr_le,
        div_mul_cancel₀ _ (pow_ne_zero _ hq0)]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  have hqpow : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
  field_simp [hqpow]

private noncomputable def symClosedForm (q : ℝ) (n r : ℕ) : ℝ :=
  (1 / q ^ ((n - r) * (n - r + 1) / 2)) *
    (∏ j ∈ Finset.Icc (n - r + 1) n, (1 - 1 / q ^ j)) /
    (∏ i ∈ Finset.Icc 1 (r / 2), (1 - 1 / q ^ (2 * i)))

private lemma denom_even_ne_zero {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ (2 * i))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i hi ↦ ?_
  have hi1 : 1 ≤ 2 * i := by simp only [Finset.mem_Icc] at hi; omega
  have hpow : 1 < q ^ (2 * i) := one_lt_pow₀ (by linarith) (by omega)
  have hdiv : 1 / q ^ (2 * i) < 1 := (div_lt_one (by linarith)).2 hpow
  linarith

private lemma symClosedForm_step {q : ℝ} (hq : 2 ≤ q) (n r' : ℕ) (hr' : r' ≤ n + 1) :
    (∑ r ∈ Finset.range (n + 1),
        (if r ≤ n then symClosedForm q n r else 0) * symTransProb q n r r') =
      symClosedForm q (n + 1) r' := by
  have hq0 : q ≠ 0 := by linarith
  rcases r' with _ | _ | r₀
  · -- `r' = 0`
    rw [Finset.sum_eq_single 0]
    · unfold symClosedForm symTransProb
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.zero_div,
        Finset.Icc_eq_empty (by omega : ¬ (n + 1 ≤ n)),
        Finset.Icc_eq_empty (by omega : ¬ (n + 1 + 1 ≤ n + 1)),
        Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)),
        Finset.prod_empty, mul_one, div_one, tri_succ n, pow_add]
      ring
    · intro r _ hr0; simp [symTransProb, Ne.symm hr0]
    · simp
  · -- `r' = 1`
    rcases n with _ | n
    · rw [Finset.range_one, Finset.sum_singleton]
      unfold symClosedForm symTransProb
      simp only [le_refl, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self, zero_mul, Nat.zero_div,
        pow_zero, div_one, Finset.Icc_self, Finset.prod_singleton,
        Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one]
      field_simp [hq0]
      ring
    · have hsub : ∑ r ∈ Finset.range (n + 2),
          (if r ≤ n + 1 then symClosedForm q (n + 1) r else 0) * symTransProb q (n + 1) r 1 =
          symClosedForm q (n + 1) 0 * symTransProb q (n + 1) 0 1 +
            symClosedForm q (n + 1) 1 * symTransProb q (n + 1) 1 1 := by
        have hpair : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          have h1n : 1 ≤ n + 1 := by omega
          simp only [Nat.zero_le, h1n, ↓reduceIte]
        · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          have : symTransProb q (n + 1) x 1 = 0 := by
            unfold symTransProb; split_ifs <;> first | rfl | omega
          rw [this, mul_zero]
      rw [hsub]
      unfold symClosedForm symTransProb
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
      rw [Nat.sub_zero, hsub1, hsub2]
      simp only [Nat.reduceDiv,
        Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)),
        Finset.Icc_eq_empty (by omega : ¬ (n + 1 + 1 ≤ n + 1)),
        Finset.prod_empty, div_one, mul_one, Finset.Icc_self, Finset.prod_singleton]
      rw [tri_succ n, pow_add, pow_succ q (n + 1)]
      field_simp [hq0]
      ring
  · -- `r' = r₀ + 2 ≤ n + 1`
    by_cases htop : r₀ + 2 = n + 1
    · -- Top rank `r' = n + 1`, so `n = r₀ + 1`
      have hn : n = r₀ + 1 := by omega
      subst hn
      have hsub : ∑ r ∈ Finset.range (r₀ + 2),
          (if r ≤ r₀ + 1 then symClosedForm q (r₀ + 1) r else 0) *
            symTransProb q (r₀ + 1) r (r₀ + 2) =
          symClosedForm q (r₀ + 1) r₀ * symTransProb q (r₀ + 1) r₀ (r₀ + 2) +
            symClosedForm q (r₀ + 1) (r₀ + 1) * symTransProb q (r₀ + 1) (r₀ + 1) (r₀ + 2) := by
        have hpair : ({r₀, r₀ + 1} : Finset ℕ) ⊆ Finset.range (r₀ + 2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair (by omega : r₀ ≠ r₀ + 1)]
          simp only [le_refl, Nat.le_succ, ↓reduceIte]
        · intro x hxr hx
          rw [Finset.mem_range] at hxr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          have : symTransProb q (r₀ + 1) x (r₀ + 2) = 0 := by
            unfold symTransProb; split_ifs <;> first | rfl | omega
          rw [this, mul_zero]
      rw [hsub]
      have htr0 : symTransProb q (r₀ + 1) r₀ (r₀ + 2) = 1 - 1 / q := by
        unfold symTransProb; split_ifs <;> try omega
        simp
      have htr1 : symTransProb q (r₀ + 1) (r₀ + 1) (r₀ + 2) = (q - 1) / q := by
        unfold symTransProb; split_ifs <;> try omega
        simp
      rw [htr0, htr1]
      unfold symClosedForm
      have hsub1 : r₀ + 1 - r₀ = 1 := by omega
      rw [hsub1, Nat.sub_self, Nat.sub_self]
      have htri1 : 1 * (1 + 1) / 2 = 1 := rfl
      have htri0 : 0 * (0 + 1) / 2 = 0 := rfl
      rw [htri1, htri0, pow_one, pow_zero, div_one, one_mul]
      have hP1 : (1 - 1 / q ^ 1) * (∏ j ∈ Finset.Icc 2 (r₀ + 1), (1 - 1 / q ^ j)) =
          ∏ j ∈ Finset.Icc 1 (r₀ + 1), (1 - 1 / q ^ j) :=
        prod_Icc_cons (by omega) (fun j ↦ 1 - 1 / q ^ j)
      have hP2 : (∏ j ∈ Finset.Icc (0 + 1) (r₀ + 1 + 1), (1 - 1 / q ^ j)) =
          (∏ j ∈ Finset.Icc 1 (r₀ + 1), (1 - 1 / q ^ j)) * (1 - 1 / q ^ (r₀ + 2)) :=
        Finset.prod_Icc_succ_top (by omega) (fun j ↦ 1 - 1 / q ^ j)
      rw [hP2]
      rcases Nat.even_or_odd' r₀ with ⟨m, rfl | rfl⟩
      · -- `r₀ = 2 * m` (`r₀ + 2 = 2 * (m + 1)` even)
        have hd0 : (2 * m) / 2 = m := by omega
        have hd1 : (2 * m + 1) / 2 = m := by omega
        have hd2 : (2 * m + 2) / 2 = m + 1 := by omega
        rw [hd0, hd1, hd2,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1) (fun i ↦ 1 - 1 / q ^ (2 * i))]
        have hden := denom_even_ne_zero hq m
        set P := ∏ j ∈ Finset.Icc 2 (2 * m + 1), (1 - 1 / q ^ j)
        set D := ∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ (2 * i))
        have hP1' : ∏ j ∈ Finset.Icc 1 (2 * m + 1), (1 - 1 / q ^ j) = (1 - 1 / q) * P := by
          simpa [P] using hP1.symm
        rw [show (0 + 1 : ℕ) = 1 from rfl, hP1']
        have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [h2m]
        have hQ1_pos : 1 < q ^ (2 * (m + 1)) := one_lt_pow₀ (by linarith) (by omega)
        generalize q ^ (2 * (m + 1)) = Q at hQ1_pos ⊢
        have hQ0 : Q ≠ 0 := by linarith
        have hQ1 : Q - 1 ≠ 0 := by linarith
        field_simp [hq0, hden, hQ0, hQ1]
        ring
      · -- `r₀ = 2 * m + 1` (`r₀ + 2 = 2 * m + 3` odd)
        have hd0 : (2 * m + 1) / 2 = m := by omega
        have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hd2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
        rw [hd0, hd1, hd2,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1) (fun i ↦ 1 - 1 / q ^ (2 * i))]
        have hden := denom_even_ne_zero hq m
        set P := ∏ j ∈ Finset.Icc 2 (2 * m + 1 + 1), (1 - 1 / q ^ j)
        set D := ∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ (2 * i))
        have hP1' : ∏ j ∈ Finset.Icc 1 (2 * m + 1 + 1), (1 - 1 / q ^ j) = (1 - 1 / q) * P := by
          simpa [P] using hP1.symm
        rw [show (0 + 1 : ℕ) = 1 from rfl, hP1']
        have hpow_eq : q ^ (2 * m + 1 + 2) = q * q ^ (2 * (m + 1)) := by
          rw [← pow_succ' q (2 * (m + 1))]; congr 1
        rw [hpow_eq]
        have hQ1_pos : 1 < q ^ (2 * (m + 1)) := one_lt_pow₀ (by linarith) (by omega)
        generalize q ^ (2 * (m + 1)) = Q at hQ1_pos ⊢
        have hQ0 : Q ≠ 0 := by linarith
        have hQ1 : Q - 1 ≠ 0 := by linarith
        field_simp [hq0, hden, hQ0, hQ1]
        ring
    · -- Interior rank `r₀ + 2 ≤ n`
      have hle : r₀ + 2 ≤ n := by omega
      set k := n - (r₀ + 2)
      have hn_eq : n = k + (r₀ + 2) := by omega
      have hsub : ∑ r ∈ Finset.range (n + 1),
          (if r ≤ n then symClosedForm q n r else 0) * symTransProb q n r (r₀ + 2) =
          symClosedForm q n r₀ * symTransProb q n r₀ (r₀ + 2) +
            symClosedForm q n (r₀ + 1) * symTransProb q n (r₀ + 1) (r₀ + 2) +
            symClosedForm q n (r₀ + 2) * symTransProb q n (r₀ + 2) (r₀ + 2) := by
        have h3 : ({r₀, r₀ + 1, r₀ + 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset h3]
        · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          have hr0_le : r₀ ≤ n := by omega
          have hr1_le : r₀ + 1 ≤ n := by omega
          simp only [hr0_le, hr1_le, hle, ↓reduceIte, add_assoc]
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          have : symTransProb q n x (r₀ + 2) = 0 := by
            unfold symTransProb; split_ifs <;> first | rfl | omega
          rw [this, mul_zero]
      rw [hsub]
      have htr0 : symTransProb q n r₀ (r₀ + 2) = 1 - 1 / q ^ (k + 2) := by
        unfold symTransProb; split_ifs <;> try omega
        rw [show n - r₀ = k + 2 by omega]
      have htr1 : symTransProb q n (r₀ + 1) (r₀ + 2) = (q - 1) / q ^ (k + 2) := by
        unfold symTransProb; split_ifs <;> try omega
        rw [show n - (r₀ + 1) + 1 = k + 2 by omega]
      have htr2 : symTransProb q n (r₀ + 2) (r₀ + 2) = 1 / q ^ (k + 1) := by
        unfold symTransProb; split_ifs <;> first | rfl | omega
      rw [htr0, htr1, htr2]
      unfold symClosedForm
      have hk0 : n - r₀ = k + 2 := by omega
      have hk1 : n - (r₀ + 1) = k + 1 := by omega
      have hk2 : n - (r₀ + 2) = k := rfl
      have hk3 : n + 1 - (r₀ + 2) = k + 1 := by omega
      rw [hk0, hk1, hk2, hk3]
      set Mprod := ∏ j ∈ Finset.Icc (k + 2) n, (1 - 1 / q ^ j)
      have hN0 : (1 - 1 / q ^ (k + 2)) * (∏ j ∈ Finset.Icc (k + 2 + 1) n, (1 - 1 / q ^ j)) =
          Mprod := prod_Icc_cons (by omega) (fun j ↦ 1 - 1 / q ^ j)
      have hN2 : (∏ j ∈ Finset.Icc (k + 1) n, (1 - 1 / q ^ j)) =
          (1 - 1 / q ^ (k + 1)) * Mprod :=
        (prod_Icc_cons (by omega) (fun j ↦ 1 - 1 / q ^ j)).symm
      have hN_rhs : (∏ j ∈ Finset.Icc (k + 1 + 1) (n + 1), (1 - 1 / q ^ j)) =
          Mprod * (1 - 1 / q ^ (n + 1)) :=
        Finset.prod_Icc_succ_top (by omega) (fun j ↦ 1 - 1 / q ^ j)
      rw [hN2, hN_rhs, tri_succ (k + 1), tri_succ k, pow_add, pow_add]
      rcases Nat.even_or_odd' r₀ with ⟨m, rfl | rfl⟩
      · -- `r₀ = 2 * m` (`r₀ + 2 = 2 * (m + 1)` even)
        have hd0 : (2 * m) / 2 = m := by omega
        have hd1 : (2 * m + 1) / 2 = m := by omega
        have hd2 : (2 * m + 2) / 2 = m + 1 := by omega
        rw [hd0, hd1, hd2,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1) (fun i ↦ 1 - 1 / q ^ (2 * i))]
        have hden := denom_even_ne_zero hq m
        set D := ∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ (2 * i))
        set P0 := ∏ j ∈ Finset.Icc (k + 2 + 1) n, (1 - 1 / q ^ j)
        have hM0 : (1 - 1 / q ^ (k + 2)) * P0 = Mprod := hN0
        have hqn1 : q ^ (n + 1) = q ^ (k + 1) * q ^ (2 * (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hqk2 : q ^ (k + 2) = q ^ (k + 1) * q := pow_succ q (k + 1)
        rw [hqn1, hqk2]
        have hqk1_ne : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
        have hqtk_ne : q ^ (k * (k + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
        calc (1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1) * (q ^ (k + 1) * q))) * P0 / D *
              (1 - 1 / (q ^ (k + 1) * q)) +
            1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1)) * Mprod / D *
              ((q - 1) / (q ^ (k + 1) * q)) +
            1 / q ^ (k * (k + 1) / 2) * ((1 - 1 / q ^ (k + 1)) * Mprod) /
              (D * (1 - 1 / q ^ (2 * (m + 1)))) * (1 / q ^ (k + 1))
            = (1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1) * (q ^ (k + 1) * q))) *
                ((1 - 1 / (q ^ (k + 1) * q)) * P0) / D +
              1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1)) * Mprod / D *
                ((q - 1) / (q ^ (k + 1) * q)) +
              1 / q ^ (k * (k + 1) / 2) * ((1 - 1 / q ^ (k + 1)) * Mprod) /
                (D * (1 - 1 / q ^ (2 * (m + 1)))) * (1 / q ^ (k + 1)) := by ring
          _ = 1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1)) *
                (Mprod * (1 - 1 / (q ^ (k + 1) * q ^ (2 * (m + 1))))) /
                (D * (1 - 1 / q ^ (2 * (m + 1)))) := by
              rw [← hqk2, hM0, hqk2]
              have hQ1_pos : 1 < q ^ (2 * (m + 1)) := one_lt_pow₀ (by linarith) (by omega)
              generalize q ^ (2 * (m + 1)) = Q at hQ1_pos ⊢
              have hQ0 : Q ≠ 0 := by linarith
              have hQ1 : Q - 1 ≠ 0 := by linarith
              field_simp [hq0, hqk1_ne, hqtk_ne, hden, hQ0, hQ1]
              ring
      · -- `r₀ = 2 * m + 1` (`r₀ + 2 = 2 * m + 3` odd)
        have hd0 : (2 * m + 1) / 2 = m := by omega
        have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hd2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
        rw [hd0, hd1, hd2,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1) (fun i ↦ 1 - 1 / q ^ (2 * i))]
        have hden := denom_even_ne_zero hq m
        set D := ∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ (2 * i))
        set P0 := ∏ j ∈ Finset.Icc (k + 2 + 1) n, (1 - 1 / q ^ j)
        have hM0 : (1 - 1 / q ^ (k + 2)) * P0 = Mprod := hN0
        have hqn1 : q ^ (n + 1) = q ^ (k + 1) * q * q ^ (2 * (m + 1)) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have hqk2 : q ^ (k + 2) = q ^ (k + 1) * q := pow_succ q (k + 1)
        rw [hqn1, hqk2]
        have hqk1_ne : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
        have hqtk_ne : q ^ (k * (k + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
        calc (1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1) * (q ^ (k + 1) * q))) * P0 / D *
              (1 - 1 / (q ^ (k + 1) * q)) +
            1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1)) * Mprod /
              (D * (1 - 1 / q ^ (2 * (m + 1)))) * ((q - 1) / (q ^ (k + 1) * q)) +
            1 / q ^ (k * (k + 1) / 2) * ((1 - 1 / q ^ (k + 1)) * Mprod) /
              (D * (1 - 1 / q ^ (2 * (m + 1)))) * (1 / q ^ (k + 1))
            = (1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1) * (q ^ (k + 1) * q))) *
                ((1 - 1 / (q ^ (k + 1) * q)) * P0) / D +
              1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1)) * Mprod /
                (D * (1 - 1 / q ^ (2 * (m + 1)))) * ((q - 1) / (q ^ (k + 1) * q)) +
              1 / q ^ (k * (k + 1) / 2) * ((1 - 1 / q ^ (k + 1)) * Mprod) /
                (D * (1 - 1 / q ^ (2 * (m + 1)))) * (1 / q ^ (k + 1)) := by ring
          _ = 1 / (q ^ (k * (k + 1) / 2) * q ^ (k + 1)) *
                (Mprod * (1 - 1 / (q ^ (k + 1) * q * q ^ (2 * (m + 1))))) /
                (D * (1 - 1 / q ^ (2 * (m + 1)))) := by
              rw [← hqk2, hM0, hqk2]
              have hQ1_pos : 1 < q ^ (2 * (m + 1)) := one_lt_pow₀ (by linarith) (by omega)
              generalize q ^ (2 * (m + 1)) = Q at hQ1_pos ⊢
              have hQ0 : Q ≠ 0 := by linarith
              have hQ1 : Q - 1 ≠ 0 := by linarith
              field_simp [hq0, hqk1_ne, hqtk_ne, hden, hQ0, hQ1]
              ring

private lemma unifSymRankProb_eq_closedForm (F : Type*) [Field F] [Fintype F] :
    ∀ {n r : ℕ}, r ≤ n → unifSymRankProb F n r = symClosedForm (Fintype.card F : ℝ) n r := by
  intro n
  induction n with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by omega
    classical
    unfold unifSymRankProb symClosedForm
    have hcard : (symMatrixFinset F 0).card = 1 := by simp [card_symMatrixFinset]
    have hfilt : (symMatrixFinset F 0).filter (fun M ↦ M.rank = 0) = symMatrixFinset F 0 := by
      rw [Finset.filter_eq_self]
      intro M _
      exact Nat.eq_zero_of_le_zero M.rank_le_width
    rw [hfilt, hcard]
    simp
  | succ n ih =>
    intro r' hr'
    have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) :=
      Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
    rw [unifSymRankProb_succ_eq, ← symClosedForm_step hq n r' hr']
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    simp [hr_le, ih hr_le]

/-- Exact Carlitz--MacWilliams closed form for the probability that a uniformly chosen symmetric
`n × n` matrix over a finite field `F` has rank `n - k` (valid in all characteristics). -/
theorem unifSymRankProb_eq (F : Type*) [Field F] [Fintype F] {n k : ℕ} (hk : k ≤ n) :
    unifSymRankProb F n (n - k) =
      (1 / (Fintype.card F : ℝ) ^ (k * (k + 1) / 2)) *
        (∏ j ∈ Finset.Icc (k + 1) n, (1 - 1 / (Fintype.card F : ℝ) ^ j)) /
        (∏ i ∈ Finset.Icc 1 ((n - k) / 2), (1 - 1 / (Fintype.card F : ℝ) ^ (2 * i))) := by
  rw [unifSymRankProb_eq_closedForm F (Nat.sub_le n k)]
  unfold symClosedForm
  have hnk : n - (n - k) = k := Nat.sub_sub_self hk
  rw [hnk]

/-! #### Limiting symmetric rank distribution and `3 / q^n` convergence bound -/

/-- Limiting probability that a uniform random symmetric matrix over $\mathbb{F}_q$ has corank $k$
as $n \to \infty$. -/
noncomputable def symRankLimitProb (q : ℕ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 k, ((q : ℝ) ^ i - 1)⁻¹) *
    ∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (2 * i + 1))

/-- Unfolding identity for `symRankLimitProb`. -/
theorem symRankLimitProb_def (q k : ℕ) :
    symRankLimitProb q k =
      (∏ i ∈ Finset.Icc 1 k, ((q : ℝ) ^ i - 1)⁻¹) *
        ∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (2 * i + 1)) := by
  rfl

private lemma summable_symOddTail {q : ℝ} (hq : 2 ≤ q) :
    Summable (fun i : ℕ ↦ 1 / q ^ (2 * i + 1)) := by
  have hqd1 : 1 < q ^ 2 := one_lt_pow₀ (by linarith : 1 < q) (by decide)
  have hr0 : 0 ≤ 1 / q ^ 2 := by positivity
  have hr1 : 1 / q ^ 2 < 1 := (div_lt_one (by positivity)).2 hqd1
  have heq : (fun i : ℕ ↦ 1 / q ^ (2 * i + 1)) = fun i ↦ (1 / q) * (1 / q ^ 2) ^ i := by
    ext i; rw [add_comm, pow_add, pow_one, pow_mul, one_div, one_div, one_div, mul_inv, inv_pow]
  rw [heq]
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / q)

/-- Multipliability of the infinite odd-power product in the limiting symmetric rank law for
`2 ≤ q`. -/
theorem multipliable_symRankLimit (q : ℕ) (hq : 2 ≤ q) :
    Multipliable (fun i : ℕ ↦ (1 - 1 / (q : ℝ) ^ (2 * i + 1))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.2 hq
  exact multipliable_one_sub_of_nonneg (fun i ↦ by positivity) (summable_symOddTail hqR)

private lemma prod_Icc_parity_split (n : ℕ) (f : ℕ → ℝ) :
    (∏ j ∈ Finset.Icc 1 n, f j) =
      (∏ i ∈ Finset.range ((n + 1) / 2), f (2 * i + 1)) *
        (∏ i ∈ Finset.Icc 1 (n / 2), f (2 * i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
    · have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have h2 : (n + 1) / 2 = m := by omega
      have h3 : n / 2 = m - 1 := by omega
      have hm1 : 1 ≤ m := by omega
      have hm_eq : m - 1 + 1 = m := by omega
      rw [h1, h2, h3, ← hm_eq, Finset.prod_Icc_succ_top (by omega), hm_eq, hm]
      ring
    · have h1 : (n + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (n + 1) / 2 = m := by omega
      have h3 : n / 2 = m := by omega
      rw [h1, h2, h3, Finset.prod_range_succ, hm]
      ring

private lemma sym_prefactor_identity {q : ℝ} (hq : 2 ≤ q) (k : ℕ) :
    1 / q ^ (k * (k + 1) / 2) =
      (∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)⁻¹) * (∏ j ∈ Finset.Icc 1 k, (1 - 1 / q ^ j)) := by
  have hq0 : q ≠ 0 := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tri_succ k, pow_add, ← one_div_mul_one_div, ih,
      Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have hpow1 : q ^ (k + 1) - 1 ≠ 0 := by
      have : 1 < q ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
      linarith
    have hqk1 : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    have hstep : 1 / q ^ (k + 1) = (q ^ (k + 1) - 1)⁻¹ * (1 - 1 / q ^ (k + 1)) := by
      field_simp [hqk1, hpow1]
    conv_lhs => rw [hstep]
    ring

/-- Fulman--Goldstein non-asymptotic bound: for every finite field `F` and every `k ≤ n`, the
symmetric corank-`k` probability is within `3 / q^n` of its `n → ∞` limit. -/
theorem abs_unifSymRankProb_sub_symRankLimitProb_le (F : Type*) [Field F] [Fintype F]
    {n k : ℕ} (hk : k ≤ n) :
    |unifSymRankProb F n (n - k) - symRankLimitProb (Fintype.card F) k| ≤
      3 / (Fintype.card F : ℝ) ^ n := by
  set qN := Fintype.card F
  set q : ℝ := (qN : ℝ)
  have hqN : 2 ≤ qN := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.2 hqN
  have hq0 : 0 < q := by linarith
  let Pk : ℝ := ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)⁻¹
  let On : ℝ := ∏ i ∈ Finset.range ((n + 1) / 2), (1 - 1 / q ^ (2 * i + 1))
  let Enk : ℝ := ∏ i ∈ Finset.Icc ((n - k) / 2 + 1) (n / 2), (1 - 1 / q ^ (2 * i))
  let Rn : ℝ := ∏' m : ℕ, (1 - 1 / q ^ (2 * (m + (n + 1) / 2) + 1))
  -- Rewrite `unifSymRankProb F n (n - k) = Pk * On * Enk`
  have hlhs : unifSymRankProb F n (n - k) = Pk * On * Enk := by
    rw [unifSymRankProb_eq F hk, sym_prefactor_identity hq k]
    change (Pk * ∏ j ∈ Finset.Icc 1 k, (1 - 1 / q ^ j)) *
        (∏ j ∈ Finset.Icc (k + 1) n, (1 - 1 / q ^ j)) /
        (∏ i ∈ Finset.Icc 1 ((n - k) / 2), (1 - 1 / q ^ (2 * i))) = Pk * On * Enk
    rw [mul_assoc Pk, prod_Icc_split (by omega) hk, prod_Icc_parity_split n]
    have heven : (∏ i ∈ Finset.Icc 1 (n / 2), (1 - 1 / q ^ (2 * i))) =
        (∏ i ∈ Finset.Icc 1 ((n - k) / 2), (1 - 1 / q ^ (2 * i))) * Enk :=
      (prod_Icc_split (by omega) (Nat.div_le_div_right (Nat.sub_le n k)) _).symm
    rw [heven]
    have hden := denom_even_ne_zero hq ((n - k) / 2)
    set D0 := ∏ i ∈ Finset.Icc 1 ((n - k) / 2), (1 - 1 / q ^ (2 * i))
    rw [show Pk * (On * (D0 * Enk)) = (Pk * On * Enk) * D0 by ring,
      mul_div_cancel_right₀ _ hden]
  -- Rewrite `symRankLimitProb qN k = Pk * On * Rn`
  have hrhs : symRankLimitProb qN k = Pk * On * Rn := by
    unfold symRankLimitProb
    rw [tprod_one_sub_eq_prod_range_mul_shift (fun i ↦ by positivity) (summable_symOddTail hq)
      ((n + 1) / 2)]
    change Pk * (On * Rn) = Pk * On * Rn
    ring
  rw [hlhs, hrhs, ← mul_sub, abs_mul]
  have hPk_nonneg : 0 ≤ Pk := Finset.prod_nonneg fun j hj ↦ by
    have : 1 < q ^ j := one_lt_pow₀ (by linarith) (by simp only [Finset.mem_Icc] at hj; omega)
    positivity
  have hPk_le_one : Pk ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have : 1 < q ^ j := one_lt_pow₀ (by linarith) (by simp only [Finset.mem_Icc] at hj; omega)
      positivity
    · simp only [Finset.mem_Icc] at hj
      have : (2 : ℝ) ^ 1 ≤ q ^ j :=
        (pow_le_pow_left₀ (by positivity) hq 1).trans (pow_le_pow_right₀ (by linarith) hj.1)
      exact inv_le_one_of_one_le₀ (by linarith)
  have hOn_bounds := prod_one_sub_bounds (Finset.range ((n + 1) / 2))
    (fun i ↦ 1 / q ^ (2 * i + 1)) (fun i _ ↦ by positivity) (fun i _ ↦ by
      have : 1 ≤ q ^ (2 * i + 1) := one_le_pow₀ (by linarith)
      exact div_le_one_of_le₀ this (by positivity))
  rw [abs_of_nonneg (mul_nonneg hPk_nonneg hOn_bounds.1)]
  -- Tail `Rn` bounds: `1 - b ≤ Rn ≤ 1` with `b ≤ 1 / q^n`
  have hs_tail : Summable (fun m : ℕ ↦ 1 / q ^ (2 * (m + (n + 1) / 2) + 1)) :=
    (summable_nat_add_iff ((n + 1) / 2)).2 (summable_symOddTail hq)
  have hRn_bounds := tprod_one_sub_bounds (a := fun m ↦ 1 / q ^ (2 * (m + (n + 1) / 2) + 1))
    (fun m ↦ by positivity)
    (fun m ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hs_tail
  have hb_le : (∑' m : ℕ, 1 / q ^ (2 * (m + (n + 1) / 2) + 1)) ≤ 1 / q ^ n := by
    have hexp : ∀ m : ℕ, n + 1 + 2 * m ≤ 2 * (m + (n + 1) / 2) + 1 := fun m ↦ by omega
    have hterm : ∀ m : ℕ, 1 / q ^ (2 * (m + (n + 1) / 2) + 1) ≤ 1 / q ^ (n + 1 + 2 * m) :=
      fun m ↦ one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) (hexp m))
    have hs_dom : Summable (fun m : ℕ ↦ 1 / q ^ (n + 1 + 2 * m)) := by
      have hqd1 : 1 < q ^ 2 := one_lt_pow₀ (by linarith) (by decide)
      have heq : (fun m : ℕ ↦ 1 / q ^ (n + 1 + 2 * m)) =
          fun m ↦ (1 / q ^ (n + 1)) * (1 / q ^ 2) ^ m := by
        ext m; rw [pow_add, pow_mul, one_div, one_div, one_div, mul_inv, inv_pow]
      rw [heq]
      exact (summable_geometric_of_lt_one (by positivity)
        ((div_lt_one (by positivity)).2 hqd1)).mul_left _
    calc (∑' m : ℕ, 1 / q ^ (2 * (m + (n + 1) / 2) + 1))
        ≤ ∑' m : ℕ, 1 / q ^ (n + 1 + 2 * m) :=
          Summable.tsum_le_tsum hterm hs_tail hs_dom
      _ = (1 / q ^ (n + 1)) / (1 - 1 / q ^ 2) := tsum_inv_pow_shift hq (n + 1) 2 (by decide)
      _ ≤ 1 / q ^ n := by
        have hq2 : 1 / 2 ≤ 1 - 1 / q ^ 2 := by
          have : (4 : ℝ) ≤ q ^ 2 := by nlinarith
          have : 1 / q ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by positivity) this
          linarith
        have h1 : (1 / q ^ (n + 1)) / (1 - 1 / q ^ 2) ≤ (1 / q ^ (n + 1)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hq2
        have h2 : (1 / q ^ (n + 1)) / (1 / 2) = (2 / q) * (1 / q ^ n) := by
          rw [pow_succ]; field_simp
        have h3 : 2 / q ≤ 1 := (div_le_one hq0).2 hq
        calc (1 / q ^ (n + 1)) / (1 - 1 / q ^ 2)
            ≤ (2 / q) * (1 / q ^ n) := h1.trans_eq h2
          _ ≤ 1 * (1 / q ^ n) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = 1 / q ^ n := one_mul _
  -- Finite factor `Enk` bounds: `1 - a ≤ Enk ≤ 1` with `Pk * a ≤ 1 / q^n`
  have hEnk_bounds := prod_one_sub_bounds (Finset.Icc ((n - k) / 2 + 1) (n / 2))
    (fun i ↦ 1 / q ^ (2 * i)) (fun i _ ↦ by positivity)
    (fun i _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
  set a := ∑ i ∈ Finset.Icc ((n - k) / 2 + 1) (n / 2), (1 / q ^ (2 * i))
  have ha_nonneg : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hPk_a : Pk * a ≤ 1 / q ^ n := by
    rcases k with _ | _ | k₀
    · -- `k = 0`: `Enk` is empty so `a = 0`
      have ha0 : a = 0 := by simp [a]
      rw [ha0, mul_zero]
      positivity
    · -- `k = 1`: at most one term `2 * (n / 2) = n` when `n` is even
      by_cases hlt : (n - 1) / 2 + 1 ≤ n / 2
      · have heq : Finset.Icc ((n - 1) / 2 + 1) (n / 2) = {n / 2} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        have h2n : 2 * (n / 2) = n := by omega
        have ha1 : a = 1 / q ^ n := by simp [a, heq, h2n]
        rw [ha1]
        exact (mul_le_mul_of_nonneg_right hPk_le_one (by positivity)).trans_eq (one_mul _)
      · have hemp : Finset.Icc ((n - 1) / 2 + 1) (n / 2) = ∅ := Finset.Icc_eq_empty hlt
        have ha0 : a = 0 := by simp [a, hemp]
        rw [ha0, mul_zero]
        positivity
    · -- `k = k₀ + 2 ≥ 2`
      set k := k₀ + 2
      have ha_bound : a ≤ (1 / q ^ (n - k + 1)) / (1 - 1 / q ^ 2) := by
        let s₀ := (n - k) / 2 + 1
        have hs_dom : Summable (fun m : ℕ ↦ 1 / q ^ (n - k + 1 + 2 * m)) := by
          have hqd1 : 1 < q ^ 2 := one_lt_pow₀ (by linarith) (by decide)
          have heq : (fun m : ℕ ↦ 1 / q ^ (n - k + 1 + 2 * m)) =
              fun m ↦ (1 / q ^ (n - k + 1)) * (1 / q ^ 2) ^ m := by
            ext m; rw [pow_add, pow_mul, one_div, one_div, one_div, mul_inv, inv_pow]
          rw [heq]
          exact (summable_geometric_of_lt_one (by positivity)
            ((div_lt_one (by positivity)).2 hqd1)).mul_left _
        rw [← tsum_inv_pow_shift hq (n - k + 1) 2 (by decide)]
        calc a = ∑ i ∈ Finset.Icc s₀ (n / 2), 1 / q ^ (2 * i) := rfl
          _ ≤ ∑ i ∈ Finset.Icc s₀ (n / 2), 1 / q ^ (n - k + 1 + 2 * (i - s₀)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            simp only [Finset.mem_Icc] at hi
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by linarith) (by omega))
          _ = ∑ m ∈ (Finset.Icc s₀ (n / 2)).image (· - s₀), 1 / q ^ (n - k + 1 + 2 * m) := by
            rw [Finset.sum_image]
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
            dsimp only at hxy
            omega
          _ ≤ ∑' m : ℕ, 1 / q ^ (n - k + 1 + 2 * m) :=
            hs_dom.sum_le_tsum _ (fun _ _ ↦ by positivity)
      have hPk_k : Pk ≤ 1 / (q ^ k - 1) := by
        have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
        rw [show Pk = (∏ j ∈ (Finset.Icc 1 k).erase k, (q ^ j - 1)⁻¹) * (q ^ k - 1)⁻¹ from
          (Finset.prod_erase_mul _ _ hk_mem).symm]
        have herase : (∏ j ∈ (Finset.Icc 1 k).erase k, (q ^ j - 1)⁻¹) ≤ 1 := by
          refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
          · have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hj)).1
            have : 1 < q ^ j := one_lt_pow₀ (by linarith) (by omega)
            positivity
          · have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hj)).1
            have : (2 : ℝ) ^ 1 ≤ q ^ j :=
              (pow_le_pow_left₀ (by positivity) hq 1).trans (pow_le_pow_right₀ (by linarith) hj1)
            exact inv_le_one_of_one_le₀ (by linarith)
        have hqk_pos : 0 ≤ (q ^ k - 1)⁻¹ := by
          have : 1 < q ^ k := one_lt_pow₀ (by linarith) (by omega)
          positivity
        simpa [one_div] using mul_le_mul_of_nonneg_right herase hqk_pos
      have hqk4 : (4 : ℝ) ≤ q ^ k := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
          _ ≤ q ^ k := pow_le_pow_right₀ (by linarith) (by omega)
      have hq2_4 : (4 : ℝ) ≤ q ^ 2 := by nlinarith
      have hprod_le : (1 / (q ^ k - 1)) * ((1 / q ^ (n - k + 1)) / (1 - 1 / q ^ 2)) ≤
          1 / q ^ n := by
        have hqk_sub_pos : 0 < q ^ k - 1 := by linarith
        have hq2_sub_pos : 0 < q ^ 2 - 1 := by linarith
        have hnum : q ^ 2 * q ^ k ≤ q * (q ^ k - 1) * (q ^ 2 - 1) := by
          have h2 : 2 * (q ^ k - 1) * (q ^ 2 - 1) ≤ q * (q ^ k - 1) * (q ^ 2 - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hqk_sub_pos.le)
              hq2_sub_pos.le
          nlinarith
        have hlhs_eq : (1 / (q ^ k - 1)) * ((1 / q ^ (n - k + 1)) / (1 - 1 / q ^ 2)) =
            q ^ 2 / ((q ^ k - 1) * (q ^ (n - k + 1) * (q ^ 2 - 1))) := by
          have h1 : 1 - 1 / q ^ 2 = (q ^ 2 - 1) / q ^ 2 := by field_simp
          rw [h1]
          field_simp [hqk_sub_pos.ne', hq2_sub_pos.ne']
        rw [hlhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        calc q ^ 2 * q ^ n = (q ^ 2 * q ^ k) * q ^ (n - k) := by
              have : q ^ n = q ^ k * q ^ (n - k) := by rw [← pow_add]; congr 1; omega
              rw [this]; ring
          _ ≤ (q * (q ^ k - 1) * (q ^ 2 - 1)) * q ^ (n - k) :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = 1 * ((q ^ k - 1) * (q ^ (n - k + 1) * (q ^ 2 - 1))) := by
              have : q ^ (n - k + 1) = q ^ (n - k) * q := pow_succ q (n - k)
              rw [this]; ring
      calc Pk * a
          ≤ (1 / (q ^ k - 1)) * ((1 / q ^ (n - k + 1)) / (1 - 1 / q ^ 2)) :=
            mul_le_mul hPk_k ha_bound ha_nonneg (by
              have : 0 < q ^ k - 1 := by linarith
              positivity)
        _ ≤ 1 / q ^ n := hprod_le
  have habs : |Enk - Rn| ≤ a + 1 / q ^ n := by
    have hmax := abs_sub_le_of_mem_Icc hEnk_bounds.2.2 hEnk_bounds.2.1
      ((sub_le_sub_left hb_le 1).trans hRn_bounds.2.2) hRn_bounds.2.1
    have hq_nonneg : 0 ≤ 1 / q ^ n := by positivity
    exact hmax.trans (max_le (le_add_of_nonneg_right hq_nonneg) (le_add_of_nonneg_left ha_nonneg))
  calc Pk * On * |Enk - Rn|
      ≤ Pk * 1 * (a + 1 / q ^ n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hOn_bounds.2.1 hPk_nonneg) habs (abs_nonneg _)
          (mul_nonneg hPk_nonneg zero_le_one)
    _ = Pk * a + Pk * (1 / q ^ n) := by ring
    _ ≤ 1 / q ^ n + 1 * (1 / q ^ n) :=
        add_le_add hPk_a (mul_le_mul_of_nonneg_right hPk_le_one (by positivity))
    _ = 2 / q ^ n := by ring
    _ ≤ 3 / q ^ n := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        norm_num

/-- As `n → ∞`, the probability that a uniform random symmetric `n × n` matrix over a finite field
`F` has rank `n - k` converges to `symRankLimitProb (Fintype.card F) k`. -/
theorem tendsto_unifSymRankProb (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Tendsto (fun n ↦ unifSymRankProb F n (n - k)) atTop
      (𝓝 (symRankLimitProb (Fintype.card F) k)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : (2 : ℝ) ≤ q :=
    Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  have ht0 : Tendsto (fun n : ℕ ↦ 3 * (1 / q) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 (by linarith : 1 < q))).const_mul 3
  rw [Metric.tendsto_atTop] at ht0 ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ht0 ε hε
  refine ⟨max N₀ k, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_unifSymRankProb_sub_symRankLimitProb_le F (le_of_max_le_right hn)
  have h2 := hN₀ n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), _root_.one_div_pow,
    ← div_eq_mul_one_div] at h2
  exact lt_of_le_of_lt h1 h2

end Papers.arxiv_2603_26932

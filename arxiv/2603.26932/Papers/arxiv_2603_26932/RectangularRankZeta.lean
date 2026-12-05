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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Papers.arxiv_2603_26932.FiniteFieldRank

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Multiset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Rectangular Matrix Rank Bounds and the Polynomial Ring Euler Product

This module formalizes two foundational pillars of `arXiv:2603.26932v1` under standard Lean
axioms:

1. **Uniform rectangular matrix rank distribution and convergence bound**: the exact finite-`n`
   Landsberg closed form for the rank distribution of a uniformly chosen `n × (n + m)` matrix over
   a finite field `F`, the limiting corank-`k` distribution `rectRankLimitProb`, and the explicit
   non-asymptotic `3 / q^n` error bound (`\label{eq:GoodOtter}` in Appendix B.1).
2. **Monic irreducible counting bound and Euler product of $\mathbb{F}_p[x]$**: the exact count
   `q^d` of monic degree-`d` polynomials over a finite field, the `≤ q^d` bound on monic
   irreducible degree-`d` polynomials, and the Euler product identity
   `∏' β, (1 - 1 / p ^ (deg(β) * s)) = 1 - 1 / p ^ (s - 1)` for `1 < s` (`\label{lem: Zeta}` in
   Section 4.3), together with integer-exponent corollaries used across the profinite walk-matrix
   and discriminant statistics.

## Main declarations

* `Papers.«arxiv-2603.26932».unifRectRankProb`: probability that a uniformly chosen `n × (n + m)`
  matrix over a finite field `F` has rank `r`.
* `Papers.«arxiv-2603.26932».unifRectRankProb_eq`: exact closed form for `r = n - k` (`k ≤ n`).
* `Papers.«arxiv-2603.26932».rectRankLimitProb`: limiting corank-`k` probability as `n → ∞`.
* `Papers.«arxiv-2603.26932».abs_unifRectRankProb_sub_rectRankLimitProb_le`: non-asymptotic
  `3 / q^n` convergence bound, yielding `tendsto_unifRectRankProb`.
* `Papers.«arxiv-2603.26932».MonicIrredPoly`: subtype of monic irreducible polynomials over a
  field `F`.
* `Papers.«arxiv-2603.26932».card_monic_natDegree_eq` and
  `Papers.«arxiv-2603.26932».card_monicIrredPoly_natDegree_le`: degree-`d` counting identities and
  bounds.
* `Papers.«arxiv-2603.26932».tprod_monicIrredPoly_one_sub_rpow` and
  `Papers.«arxiv-2603.26932».tprod_monicIrredPoly_one_sub_pow`: Euler product formula for the zeta
  function of `(ZMod p)[X]`.

## Source correspondence

* Section 4.3, `\label{lem: Zeta}` and degree-`d` monic irreducible bound (`arXiv:2603.26932v1`):
  `card_monicIrredPoly_natDegree_le`, `tprod_monicIrredPoly_one_sub_rpow`,
  `tprod_monicIrredPoly_one_sub_pow`.
* Appendix B.1, `\label{eq:GoodOtter}` (`arXiv:2603.26932v1`): `rectRankLimitProb`,
  `abs_unifRectRankProb_sub_rectRankLimitProb_le`, `tendsto_unifRectRankProb`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Topology Polynomial
open Filter Matrix

/-! ### Part 1: Uniform rectangular matrix rank distribution and convergence bound -/

/-- Probability that a uniformly chosen `n × (n + m)` matrix over a finite field `F` has rank
`r`. -/
noncomputable def unifRectRankProb (F : Type*) [Field F] [Fintype F] (n m r : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun U : Matrix (Fin n) (Fin (n + m)) F ↦ U.rank = r).card : ℝ) /
    (Fintype.card (Matrix (Fin n) (Fin (n + m)) F) : ℝ)

theorem unifRectRankProb_def (F : Type*) [Field F] [Fintype F] (n m r : ℕ)
    [DecidablePred fun U : Matrix (Fin n) (Fin (n + m)) F ↦ U.rank = r] :
    unifRectRankProb F n m r =
      (((Finset.univ : Finset (Matrix (Fin n) (Fin (n + m)) F)).filter
        fun U ↦ U.rank = r).card : ℝ) /
        (Fintype.card (Matrix (Fin n) (Fin (n + m)) F) : ℝ) := by
  unfold unifRectRankProb
  congr 3; ext U; simp only [Finset.mem_filter]

/-- Auxiliary probability for general `n × c` matrices over `F` with fixed column count `c`. -/
private noncomputable def rectMatRankProb (F : Type*) [Field F] [Fintype F] (n c r : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun U : Matrix (Fin n) (Fin c) F ↦ U.rank = r).card : ℝ) /
    (Fintype.card (Matrix (Fin n) (Fin c) F) : ℝ)

private lemma unifRectRankProb_eq_rectMatRankProb (F : Type*) [Field F] [Fintype F]
    (n m r : ℕ) :
    unifRectRankProb F n m r = rectMatRankProb F n (n + m) r :=
  rfl

/-- Landsberg closed form for the rank-`r` probability of a uniform `n × c` matrix over `𝔽_q`. -/
private noncomputable def rectClosedForm (q n c r : ℕ) : ℝ :=
  if r ≤ n ∧ r ≤ c then
    (1 / (q : ℝ) ^ ((n - r) * (c - r))) *
      (∏ i ∈ Finset.Icc (n - r + 1) n, (1 - 1 / (q : ℝ) ^ i)) *
      (∏ i ∈ Finset.Icc (c - r + 1) c, (1 - 1 / (q : ℝ) ^ i)) /
      (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (q : ℝ) ^ i))
  else 0

private lemma prod_one_sub_inv_pow_ne_zero {q : ℝ} (hq : 2 ≤ q) (a b : ℕ) (ha : 1 ≤ a) :
    (∏ i ∈ Finset.Icc a b, (1 - 1 / q ^ i)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i hi ↦ ?_
  have hi1 : 1 ≤ i := ha.trans (Finset.mem_Icc.1 hi).1
  have hqi : 1 < q ^ i := one_lt_pow₀ (by linarith) (by omega)
  have hlt : 1 / q ^ i < 1 := (div_lt_one (by positivity)).2 hqi
  linarith

private lemma rank_cons_row {F : Type*} [Field F] {n c : ℕ}
    (v : Fin c → F) (U : Matrix (Fin n) (Fin c) F)
    [DecidablePred (· ∈ Submodule.span F (Set.range U.row))] :
    (Matrix.of (Fin.cons v U)).rank =
      if v ∈ Submodule.span F (Set.range U.row) then U.rank else U.rank + 1 := by
  set W : Submodule F (Fin c → F) := Submodule.span F (Set.range U.row)
  have hU_rank : U.rank = Module.finrank F W := Matrix.rank_eq_finrank_span_row U
  have hrange : Set.range (Matrix.of (Fin.cons v U)).row = insert v (Set.range U.row) := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hrange, Submodule.span_insert, hU_rank]
  split_ifs with hv
  · have hsup : (F ∙ v) ⊔ W = W :=
      sup_of_le_right ((Submodule.span_singleton_le_iff_mem v W).2 hv)
    change Module.finrank F ↥((F ∙ v) ⊔ W) = Module.finrank F W
    rw [hsup]
  · change Module.finrank F ↥((F ∙ v) ⊔ W) = Module.finrank F W + 1
    have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
    have hinf : (F ∙ v) ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxv, hxW⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxv
      rcases hxv with ⟨a, rfl⟩
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exfalso
        exact hv (by simpa [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hxW)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) W
    rw [hinf, _root_.finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
    omega

private lemma card_cons_row_rank_eq (F : Type*) [Field F] [Fintype F]
    {n c : ℕ} (U : Matrix (Fin n) (Fin c) F) (r' : ℕ) :
    (by classical exact ((Finset.univ : Finset (Fin c → F)).filter
        fun v ↦ (Matrix.of (Fin.cons v U)).rank = r').card) =
      if U.rank = r' then (Fintype.card F) ^ U.rank
      else if U.rank + 1 = r' then (Fintype.card F) ^ c - (Fintype.card F) ^ U.rank
      else 0 := by
  classical
  set W : Submodule F (Fin c → F) := Submodule.span F (Set.range U.row)
  have hW_card : Fintype.card W = (Fintype.card F) ^ U.rank := by
    rw [Module.card_eq_pow_finrank (K := F) (V := W), ← Matrix.rank_eq_finrank_span_row]
  have hmem_card : ((Finset.univ : Finset (Fin c → F)).filter (· ∈ W)).card =
      (Fintype.card F) ^ U.rank := by
    rw [← hW_card, ← Fintype.card_subtype]
  have hnotmem_card : ((Finset.univ : Finset (Fin c → F)).filter (· ∉ W)).card =
      (Fintype.card F) ^ c - (Fintype.card F) ^ U.rank := by
    have hdisj : Disjoint (Finset.univ.filter (· ∈ W)) (Finset.univ.filter (· ∉ W)) :=
      Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₂ h₁
    have hunion : Finset.univ.filter (· ∈ W) ∪ Finset.univ.filter (· ∉ W) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have htot : (Finset.univ.filter (· ∈ W)).card + (Finset.univ.filter (· ∉ W)).card =
        (Finset.univ : Finset (Fin c → F)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have huniv : (Finset.univ : Finset (Fin c → F)).card = (Fintype.card F) ^ c := by
      simp [Finset.card_univ]
    omega
  have hfilter : ((Finset.univ : Finset (Fin c → F)).filter
      fun v ↦ (Matrix.of (Fin.cons v U)).rank = r') =
      if U.rank = r' then Finset.univ.filter (· ∈ W)
      else if U.rank + 1 = r' then Finset.univ.filter (· ∉ W)
      else ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank_cons_row]
    change (if v ∈ W then U.rank else U.rank + 1) = r' ↔ v ∈ _
    by_cases hv : v ∈ W
    · simp only [eq_true hv, ↓reduceIte]
      split_ifs with h1 h2 <;> simp [h1, hv]
    · simp only [eq_false hv, ↓reduceIte]
      split_ifs with h1 h2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_false hv, iff_false]
        omega
      · simp [h2, hv]
      · simp [h2]
  split_ifs with h1 h2
  · simp [hfilter, h1, hmem_card]
  · simp [hfilter, h1, h2, hnotmem_card]
  · simp [hfilter, h1, h2]

private lemma rectMatRank_card_succ (F : Type*) [Field F] [Fintype F] (n c r' : ℕ) :
    (by classical exact ((Finset.univ : Finset (Matrix (Fin (n + 1)) (Fin c) F)).filter
        fun M ↦ M.rank = r').card) =
      ∑ U ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin c) F)),
        if U.rank = r' then (Fintype.card F) ^ U.rank
        else if U.rank + 1 = r' then (Fintype.card F) ^ c - (Fintype.card F) ^ U.rank
        else 0 := by
  classical
  let e : (Fin c → F) × Matrix (Fin n) (Fin c) F ≃ Matrix (Fin (n + 1)) (Fin c) F :=
    { toFun := fun p ↦ Matrix.of (Fin.cons p.1 p.2)
      invFun := fun M ↦ (M 0, Matrix.of fun i j ↦ M i.succ j)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext j; rfl) (by ext i j; rfl)
      right_inv := fun M ↦ by
        ext i j
        exact Fin.cases rfl (fun _ ↦ rfl) i }
  have hbij : ((Finset.univ : Finset (Matrix (Fin (n + 1)) (Fin c) F)).filter
        fun M ↦ M.rank = r').card =
      ((Finset.univ : Finset ((Fin c → F) × Matrix (Fin n) (Fin c) F)).filter
        fun p ↦ (Matrix.of (Fin.cons p.1 p.2)).rank = r').card := by
    refine Finset.card_bij (fun M _ ↦ e.symm M) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      have heM : Matrix.of (Fin.cons (e.symm M).1 (e.symm M).2) = M := e.apply_symm_apply M
      rwa [heM]
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hbij]
  have hprod : (Finset.univ : Finset ((Fin c → F) × Matrix (Fin n) (Fin c) F)) =
      (Finset.univ : Finset (Fin c → F)) ×ˢ
        (Finset.univ : Finset (Matrix (Fin n) (Fin c) F)) := rfl
  rw [hprod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  exact card_cons_row_rank_eq F U r'

private lemma card_matrix_fin (F : Type*) [Fintype F] (n c : ℕ) :
    Fintype.card (Matrix (Fin n) (Fin c) F) = (Fintype.card F) ^ (n * c) := by
  change Fintype.card (Fin n → Fin c → F) = (Fintype.card F) ^ (n * c)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

private lemma rectMatRankProb_zero (F : Type*) [Field F] [Fintype F] (c r : ℕ) :
    rectMatRankProb F 0 c r = if r = 0 then 1 else 0 := by
  classical
  have hrank : ∀ U : Matrix (Fin 0) (Fin c) F, U.rank = 0 := by
    intro U
    have hle : U.rank ≤ 0 := U.rank_le_height
    omega
  unfold rectMatRankProb
  split_ifs with hr
  · subst hr
    have hall : (Finset.univ : Finset (Matrix (Fin 0) (Fin c) F)).filter (fun U ↦ U.rank = 0) =
        Finset.univ := Finset.filter_eq_self.2 fun U _ ↦ hrank U
    rw [hall, Finset.card_univ, div_self]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  · have hemp : (Finset.univ : Finset (Matrix (Fin 0) (Fin c) F)).filter (fun U ↦ U.rank = r) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U _
      rw [hrank U]
      exact Ne.symm hr
    simp [hemp]

private lemma rectMatRankProb_succ_zero (F : Type*) [Field F] [Fintype F] (n c : ℕ) :
    rectMatRankProb F (n + 1) c 0 =
      rectMatRankProb F n c 0 * (1 / (Fintype.card F : ℝ) ^ c) := by
  classical
  let q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  unfold rectMatRankProb
  rw [rectMatRank_card_succ F n c 0, card_matrix_fin F (n + 1) c, card_matrix_fin F n c]
  have hsum : (∑ U : Matrix (Fin n) (Fin c) F,
        if U.rank = 0 then q ^ U.rank
        else if U.rank + 1 = 0 then q ^ c - q ^ U.rank else 0) =
      ((Finset.univ : Finset (Matrix (Fin n) (Fin c) F)).filter fun U ↦ U.rank = 0).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases h0 : U.rank = 0
    · simp [h0]
    · simp [h0]
  rw [hsum, Nat.succ_mul, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  field_simp

private lemma rectMatRankProb_succ_succ (F : Type*) [Field F] [Fintype F] (n c r : ℕ) :
    rectMatRankProb F (n + 1) c (r + 1) =
      rectMatRankProb F n c (r + 1) * ((Fintype.card F : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ c) +
        rectMatRankProb F n c r *
          (((Fintype.card F) ^ c - (Fintype.card F) ^ r : ℕ) / (Fintype.card F : ℝ) ^ c) := by
  classical
  let q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  unfold rectMatRankProb
  rw [rectMatRank_card_succ F n c (r + 1), card_matrix_fin F (n + 1) c, card_matrix_fin F n c]
  set S₁ := (Finset.univ : Finset (Matrix (Fin n) (Fin c) F)).filter fun U ↦ U.rank = r + 1
  set S₀ := (Finset.univ : Finset (Matrix (Fin n) (Fin c) F)).filter fun U ↦ U.rank = r
  have hsum : (∑ U : Matrix (Fin n) (Fin c) F,
        if U.rank = r + 1 then q ^ U.rank
        else if U.rank + 1 = r + 1 then q ^ c - q ^ U.rank else 0) =
      S₁.card * q ^ (r + 1) + S₀.card * (q ^ c - q ^ r) := by
    have hsplit : ∀ U : Matrix (Fin n) (Fin c) F,
        (if U.rank = r + 1 then q ^ U.rank
          else if U.rank + 1 = r + 1 then q ^ c - q ^ U.rank else 0) =
        (if U.rank = r + 1 then q ^ (r + 1) else 0) +
          (if U.rank = r then q ^ c - q ^ r else 0) := by
      intro U
      by_cases h1 : U.rank = r + 1
      · simp [h1]
      · by_cases h2 : U.rank = r
        · simp [h2]
        · simp [h1, h2]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [S₁, S₀, mul_comm]
  rw [hsum, Nat.succ_mul, pow_add]
  dsimp only [q]
  push_cast
  field_simp
  ring

private lemma rectClosedForm_zero (q c r : ℕ) :
    rectClosedForm q 0 c r = if r = 0 then 1 else 0 := by
  unfold rectClosedForm
  by_cases hr : r = 0
  · subst hr; simp
  · simp [hr]

private lemma rectClosedForm_succ_zero {q : ℕ} (hq : 2 ≤ q) (n c : ℕ) :
    rectClosedForm q (n + 1) c 0 = rectClosedForm q n c 0 * (1 / (q : ℝ) ^ c) := by
  unfold rectClosedForm
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero]
  have hemp1 : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hemp2 : Finset.Icc (n + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
  have hemp3 : Finset.Icc (c + 1) c = ∅ := Finset.Icc_eq_empty (by omega)
  have hemp4 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hemp1, hemp2, hemp3, hemp4, Nat.succ_mul, pow_add]
  simp only [Finset.prod_empty, mul_one, div_one]
  field_simp

private lemma rectClosedForm_succ_succ {q : ℕ} (hq : 2 ≤ q) (n c r : ℕ) :
    rectClosedForm q (n + 1) c (r + 1) =
      rectClosedForm q n c (r + 1) * ((q : ℝ) ^ (r + 1) / (q : ℝ) ^ c) +
        rectClosedForm q n c r * (((q ^ c - q ^ r : ℕ) : ℝ) / (q : ℝ) ^ c) := by
  let Q : ℝ := (q : ℝ)
  have hQ_def : (q : ℝ) = Q := rfl
  have hQ2 : 2 ≤ Q := Nat.ofNat_le_cast.2 hq
  have hQ0 : Q ≠ 0 := by positivity
  by_cases hrc : r + 1 ≤ c
  · by_cases hrn : r ≤ n
    · have hsub_cast : ((q ^ c - q ^ r : ℕ) : ℝ) / Q ^ c = 1 - 1 / Q ^ (c - r) := by
        have hle_pow : q ^ r ≤ q ^ c := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, hQ_def]
        have hsplit : Q ^ c = Q ^ r * Q ^ (c - r) := by rw [← pow_add]; congr 1; omega
        rw [hsplit]
        field_simp
      have hdiv_cast : Q ^ (r + 1) / Q ^ c = 1 / Q ^ (c - (r + 1)) := by
        have hsplit : Q ^ c = Q ^ (r + 1) * Q ^ (c - (r + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        field_simp
      rw [hQ_def, hsub_cast, hdiv_cast]
      rcases eq_or_lt_of_le hrn with rfl | hlt
      · -- Boundary case `r = n`
        have h1 : ¬ (r + 1 ≤ r ∧ r + 1 ≤ c) := by omega
        have h2 : r + 1 ≤ r + 1 ∧ r + 1 ≤ c := ⟨le_rfl, hrc⟩
        have h3 : r ≤ r ∧ r ≤ c := ⟨le_rfl, by omega⟩
        unfold rectClosedForm
        simp only [eq_false h1, eq_true h2, eq_true h3, ↓reduceIte, hQ_def, Nat.sub_self,
          zero_mul, pow_zero, div_self one_ne_zero, one_mul, zero_add]
        have hden_r : (∏ i ∈ Finset.Icc 1 r, (1 - 1 / Q ^ i)) ≠ 0 :=
          prod_one_sub_inv_pow_ne_zero hQ2 1 r le_rfl
        have hden_r1 : (∏ i ∈ Finset.Icc 1 (r + 1), (1 - 1 / Q ^ i)) ≠ 0 :=
          prod_one_sub_inv_pow_ne_zero hQ2 1 (r + 1) le_rfl
        have hc_eq : c - (r + 1) + 1 = c - r := by omega
        have hc_cons : (1 - 1 / Q ^ (c - r)) *
            (∏ i ∈ Finset.Icc (c - r + 1) c, (1 - 1 / Q ^ i)) =
            ∏ i ∈ Finset.Icc (c - (r + 1) + 1) c, (1 - 1 / Q ^ i) := by
          rw [hc_eq]
          exact prod_Icc_cons (by omega : c - r ≤ c) (fun i ↦ 1 - 1 / Q ^ i)
        rw [← hc_cons]
        generalize ∏ i ∈ Finset.Icc 1 (r + 1), (1 - 1 / Q ^ i) = Dr1 at hden_r1 ⊢
        generalize ∏ i ∈ Finset.Icc 1 r, (1 - 1 / Q ^ i) = Dr at hden_r ⊢
        generalize ∏ i ∈ Finset.Icc (c - r + 1) c, (1 - 1 / Q ^ i) = Pc
        generalize 1 - 1 / Q ^ (c - r) = fc
        field_simp [hden_r, hden_r1]
      · -- Interior case `r + 1 ≤ n`
        set s := r + 1
        have hsn : s ≤ n := hlt
        have h1 : s ≤ n + 1 ∧ s ≤ c := ⟨by omega, hrc⟩
        have h2 : s ≤ n ∧ s ≤ c := ⟨hsn, hrc⟩
        have h3 : r ≤ n ∧ r ≤ c := ⟨hrn, by omega⟩
        unfold rectClosedForm
        simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, hQ_def]
        set Pmid := ∏ i ∈ Finset.Icc (n - s + 2) n, (1 - 1 / Q ^ i)
        set Pc := ∏ i ∈ Finset.Icc (c - s + 1) c, (1 - 1 / Q ^ i)
        set Dr := ∏ i ∈ Finset.Icc 1 r, (1 - 1 / Q ^ i)
        have hs_factor0 : 1 - 1 / Q ^ s ≠ 0 := by
          have : 1 < Q ^ s := one_lt_pow₀ (by linarith) (by omega)
          have : 1 / Q ^ s < 1 := (div_lt_one (by positivity)).2 this
          linarith
        have hDs : (∏ i ∈ Finset.Icc 1 s, (1 - 1 / Q ^ i)) = Dr * (1 - 1 / Q ^ s) :=
          Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1) (fun i ↦ 1 - 1 / Q ^ i)
        have hn_lhs : (∏ i ∈ Finset.Icc (n + 1 - s + 1) (n + 1), (1 - 1 / Q ^ i)) =
            Pmid * (1 - 1 / Q ^ (n + 1)) := by
          have heq : n + 1 - s + 1 = n - s + 2 := by omega
          rw [heq]
          exact Finset.prod_Icc_succ_top (by omega : n - s + 2 ≤ n + 1) (fun i ↦ 1 - 1 / Q ^ i)
        have hn_t1 : (∏ i ∈ Finset.Icc (n - s + 1) n, (1 - 1 / Q ^ i)) =
            (1 - 1 / Q ^ (n - s + 1)) * Pmid :=
          (prod_Icc_cons (by omega : n - s + 1 ≤ n) (fun i ↦ 1 - 1 / Q ^ i)).symm
        have hn_t2 : (∏ i ∈ Finset.Icc (n - r + 1) n, (1 - 1 / Q ^ i)) = Pmid := by
          have heq : n - r + 1 = n - s + 2 := by omega
          rw [heq]
        have hc_t2 : (∏ i ∈ Finset.Icc (c - r + 1) c, (1 - 1 / Q ^ i)) *
            (1 - 1 / Q ^ (c - r)) = Pc := by
          rw [mul_comm]
          have heq : c - s + 1 = c - r := by omega
          rw [← heq]
          exact prod_Icc_cons (by omega : c - s + 1 ≤ c) (fun i ↦ 1 - 1 / Q ^ i)
        have hpow_lhs : 1 / Q ^ ((n + 1 - s) * (c - s)) =
            (1 / Q ^ ((n - s) * (c - s))) * (1 / Q ^ (c - s)) := by
          have heq : (n + 1 - s) * (c - s) = (n - s) * (c - s) + (c - s) := by
            have : n + 1 - s = (n - s) + 1 := by omega
            rw [this, add_mul, one_mul]
          rw [heq, pow_add, one_div_mul_one_div]
        have hpow_t2 : 1 / Q ^ ((n - r) * (c - r)) =
            (1 / Q ^ ((n + 1 - s) * (c - s))) * (1 / Q ^ (n - s + 1)) := by
          have heq : (n - r) * (c - r) = (n + 1 - s) * (c - s) + (n - s + 1) := by
            have h1' : n - r = n + 1 - s := by omega
            have h2' : c - r = (c - s) + 1 := by omega
            have h3' : n + 1 - s = n - s + 1 := by omega
            rw [h1', h2', mul_add, mul_one, h3']
          rw [heq, pow_add, one_div_mul_one_div]
        have hkey : (1 - 1 / Q ^ (n - s + 1)) +
            (1 / Q ^ (n - s + 1)) * (1 - 1 / Q ^ s) = 1 - 1 / Q ^ (n + 1) := by
          have hmul : (1 / Q ^ (n - s + 1)) * (1 / Q ^ s) = 1 / Q ^ (n + 1) := by
            rw [one_div_mul_one_div, ← pow_add]
            congr 2; omega
          linarith
        rw [hDs, hn_lhs, hn_t1, hn_t2, hpow_t2]
        -- Combine `(c - r + 1)..c` with `(1 - 1 / Q ^ (c - r))` in the second term
        have ht2 : (1 / Q ^ ((n + 1 - s) * (c - s)) * (1 / Q ^ (n - s + 1))) * Pmid *
            (∏ i ∈ Finset.Icc (c - r + 1) c, (1 - 1 / Q ^ i)) / Dr * (1 - 1 / Q ^ (c - r)) =
            (1 / Q ^ ((n + 1 - s) * (c - s))) * Pmid * Pc / Dr * (1 / Q ^ (n - s + 1)) := by
          rw [← hc_t2]
          ring
        rw [ht2]
        set A := (1 / Q ^ ((n + 1 - s) * (c - s)))
        have hlhs_alg : A * (Pmid * (1 - 1 / Q ^ (n + 1))) * Pc / (Dr * (1 - 1 / Q ^ s)) =
            (A * Pmid * Pc / (Dr * (1 - 1 / Q ^ s))) * (1 - 1 / Q ^ (n + 1)) := by ring
        have hrhs_alg :
            (1 / Q ^ ((n - s) * (c - s))) * ((1 - 1 / Q ^ (n - s + 1)) * Pmid) * Pc /
                (Dr * (1 - 1 / Q ^ s)) * (1 / Q ^ (c - s)) +
              A * Pmid * Pc / Dr * (1 / Q ^ (n - s + 1)) =
            (A * Pmid * Pc / (Dr * (1 - 1 / Q ^ s))) *
              ((1 - 1 / Q ^ (n - s + 1)) + (1 / Q ^ (n - s + 1)) * (1 - 1 / Q ^ s)) := by
          have hA : (1 / Q ^ ((n - s) * (c - s))) * (1 / Q ^ (c - s)) = A := hpow_lhs.symm
          have hdiv_cancel : A * Pmid * Pc / Dr =
              (A * Pmid * Pc / (Dr * (1 - 1 / Q ^ s))) * (1 - 1 / Q ^ s) := by
            symm
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hs_factor0]
          rw [hdiv_cancel, ← hA]
          ring
        rw [hlhs_alg, hrhs_alg, hkey]
    · -- `r > n`, so `r + 1 > n + 1` and all three terms vanish
      have h1 : ¬ (r + 1 ≤ n + 1 ∧ r + 1 ≤ c) := by omega
      have h2 : ¬ (r + 1 ≤ n ∧ r + 1 ≤ c) := by omega
      have h3 : ¬ (r ≤ n ∧ r ≤ c) := by omega
      unfold rectClosedForm
      simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte, zero_mul, add_zero]
  · -- `r + 1 > c`
    have h1 : ¬ (r + 1 ≤ n + 1 ∧ r + 1 ≤ c) := by omega
    have h2 : ¬ (r + 1 ≤ n ∧ r + 1 ≤ c) := by omega
    unfold rectClosedForm
    simp only [eq_false h1, eq_false h2, ↓reduceIte, zero_mul, zero_add]
    by_cases hrc0 : r = c
    · subst hrc0
      simp
    · have h3 : ¬ (r ≤ n ∧ r ≤ c) := by omega
      simp only [eq_false h3, ↓reduceIte, zero_mul]

private lemma rectMatRankProb_eq_closedForm (F : Type*) [Field F] [Fintype F] (n c r : ℕ) :
    rectMatRankProb F n c r = rectClosedForm (Fintype.card F) n c r := by
  have hq : 2 ≤ Fintype.card F := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  induction n generalizing r with
  | zero =>
    rw [rectMatRankProb_zero, rectClosedForm_zero]
  | succ n ih =>
    rcases r with _ | r
    · rw [rectMatRankProb_succ_zero, ih 0, rectClosedForm_succ_zero hq]
    · rw [rectMatRankProb_succ_succ, ih (r + 1), ih r, rectClosedForm_succ_succ hq]

/-- Exact Landsberg closed form for the probability that a uniform random `n × (n + m)` matrix over
a finite field `F` has rank `n - k` (`k ≤ n`). -/
theorem unifRectRankProb_eq (F : Type*) [Field F] [Fintype F] (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    unifRectRankProb F n m (n - k) =
      (1 / (Fintype.card F : ℝ) ^ (k * (m + k))) *
        (∏ i ∈ Finset.Icc (k + 1) (n + m), (1 - 1 / (Fintype.card F : ℝ) ^ i)) *
        (∏ i ∈ Finset.Icc (n - k + 1) n, (1 - 1 / (Fintype.card F : ℝ) ^ i)) /
        (∏ i ∈ Finset.Icc 1 (k + m), (1 - 1 / (Fintype.card F : ℝ) ^ i)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_def : (Fintype.card F : ℝ) = q := rfl
  have hq : 2 ≤ q := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  rw [unifRectRankProb_eq_rectMatRankProb, rectMatRankProb_eq_closedForm]
  unfold rectClosedForm
  have hcond : n - k ≤ n ∧ n - k ≤ n + m := ⟨Nat.sub_le n k, by omega⟩
  simp only [eq_true hcond, ↓reduceIte, hq_def]
  have hsub1 : n - (n - k) = k := by omega
  have hsub2 : n + m - (n - k) = m + k := by omega
  rw [hsub1, hsub2]
  -- Match products via `∏_{1..n} = ∏_{1..k} * ∏_{k+1..n} = ∏_{1..n-k} * ∏_{n-k+1..n}`
  set f : ℕ → ℝ := fun i ↦ 1 - 1 / q ^ i
  have hsplit_n1 : (∏ i ∈ Finset.Icc 1 k, f i) * (∏ i ∈ Finset.Icc (k + 1) n, f i) =
      ∏ i ∈ Finset.Icc 1 n, f i := prod_Icc_split (by omega) hk f
  have hsplit_n2 : (∏ i ∈ Finset.Icc 1 (n - k), f i) * (∏ i ∈ Finset.Icc (n - k + 1) n, f i) =
      ∏ i ∈ Finset.Icc 1 n, f i := prod_Icc_split (by omega) (Nat.sub_le n k) f
  have hsplit_km : (∏ i ∈ Finset.Icc 1 k, f i) * (∏ i ∈ Finset.Icc (k + 1) (k + m), f i) =
      ∏ i ∈ Finset.Icc 1 (k + m), f i := prod_Icc_split (by omega) (by omega) f
  have hsplit_nm : (∏ i ∈ Finset.Icc (k + 1) (k + m), f i) *
      (∏ i ∈ Finset.Icc (k + m + 1) (n + m), f i) =
      ∏ i ∈ Finset.Icc (k + 1) (n + m), f i := prod_Icc_split (by omega) (by omega) f
  have hmk : m + k + 1 = k + m + 1 := by omega
  rw [hmk]
  have hden1 : (∏ i ∈ Finset.Icc 1 (n - k), f i) ≠ 0 :=
    prod_one_sub_inv_pow_ne_zero hq 1 (n - k) le_rfl
  have hden2 : (∏ i ∈ Finset.Icc 1 (k + m), f i) ≠ 0 :=
    prod_one_sub_inv_pow_ne_zero hq 1 (k + m) le_rfl
  rw [div_eq_div_iff hden1 hden2]
  calc (1 / q ^ (k * (m + k))) * (∏ i ∈ Finset.Icc (k + 1) n, f i) *
        (∏ i ∈ Finset.Icc (k + m + 1) (n + m), f i) * (∏ i ∈ Finset.Icc 1 (k + m), f i)
      = (1 / q ^ (k * (m + k))) *
          ((∏ i ∈ Finset.Icc 1 k, f i) * (∏ i ∈ Finset.Icc (k + 1) n, f i)) *
          ((∏ i ∈ Finset.Icc (k + 1) (k + m), f i) *
            (∏ i ∈ Finset.Icc (k + m + 1) (n + m), f i)) := by
        rw [← hsplit_km]; ring
    _ = (1 / q ^ (k * (m + k))) *
          ((∏ i ∈ Finset.Icc 1 (n - k), f i) * (∏ i ∈ Finset.Icc (n - k + 1) n, f i)) *
          (∏ i ∈ Finset.Icc (k + 1) (n + m), f i) := by
        rw [hsplit_n1, ← hsplit_n2, hsplit_nm]
    _ = (1 / q ^ (k * (m + k))) * (∏ i ∈ Finset.Icc (k + 1) (n + m), f i) *
          (∏ i ∈ Finset.Icc (n - k + 1) n, f i) * (∏ i ∈ Finset.Icc 1 (n - k), f i) := by
        ring

/-- Limiting probability as `n → ∞` that a uniform random `n × (n + m)` matrix over `𝔽_q` has
rank `n - k` (`\label{eq:GoodOtter}`). -/
noncomputable def rectRankLimitProb (q m k : ℕ) : ℝ :=
  (1 / (q : ℝ) ^ (k * (m + k))) *
    (∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (i + k + 1))) /
    (∏ i ∈ Finset.Icc 1 (k + m), (1 - 1 / (q : ℝ) ^ i))

/-- Unfolding identity for `rectRankLimitProb`. -/
theorem rectRankLimitProb_def (q m k : ℕ) :
    rectRankLimitProb q m k =
      (1 / (q : ℝ) ^ (k * (m + k))) *
        (∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (i + k + 1))) /
        (∏ i ∈ Finset.Icc 1 (k + m), (1 - 1 / (q : ℝ) ^ i)) := by
  rfl

private lemma summable_inv_pow_add {q : ℝ} (hq : 2 ≤ q) (s₀ : ℕ) :
    Summable (fun i : ℕ ↦ 1 / q ^ (i + s₀)) := by
  have heq : (fun i : ℕ ↦ 1 / q ^ (i + s₀)) = fun i : ℕ ↦ (1 / q ^ s₀) * (1 / q) ^ i := by
    ext i
    rw [add_comm, pow_add, one_div, mul_inv, ← one_div, ← one_div, _root_.one_div_pow]
  rw [heq]
  exact (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))).mul_left _

/-- Convergence of the infinite product in `rectRankLimitProb` for `2 ≤ q`. -/
theorem multipliable_rectRankLimit {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    Multipliable (fun i : ℕ ↦ 1 - 1 / (q : ℝ) ^ (i + k + 1)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.2 hq
  refine multipliable_one_sub_of_nonneg (fun _ ↦ by positivity) ?_
  simpa [ Nat.add_assoc ] using summable_inv_pow_add hqR (k + 1)

private lemma tsum_inv_pow_succ_le {q : ℝ} (hq : 2 ≤ q) (s₀ : ℕ) :
    (∑' i : ℕ, 1 / q ^ (i + s₀ + 1)) ≤ 1 / q ^ s₀ := by
  have hq0 : 0 < q := by linarith
  have heq : (fun i : ℕ ↦ 1 / q ^ (i + s₀ + 1)) = fun i : ℕ ↦ 1 / q ^ ((s₀ + 1) + 1 * i) := by
    ext i; congr 2; omega
  rw [heq, tsum_inv_pow_shift hq (s₀ + 1) 1 le_rfl]
  have hq_half : 1 / 2 ≤ 1 - 1 / q ^ 1 := by
    rw [pow_one]
    have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hq
    linarith
  have h1 : (1 / q ^ (s₀ + 1)) / (1 - 1 / q ^ 1) ≤ (1 / q ^ (s₀ + 1)) / (1 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hq_half
  have h2 : (1 / q ^ (s₀ + 1)) / (1 / 2) = (2 / q) * (1 / q ^ s₀) := by
    rw [pow_succ]; field_simp
  have h3 : 2 / q ≤ 1 := (div_le_one hq0).2 hq
  calc (1 / q ^ (s₀ + 1)) / (1 - 1 / q ^ 1)
      ≤ (2 / q) * (1 / q ^ s₀) := h1.trans_eq h2
    _ ≤ 1 * (1 / q ^ s₀) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 1 / q ^ s₀ := one_mul _

private lemma one_fourth_le_prod_one_sub {q : ℝ} (hq : 2 ≤ q) (L : ℕ) :
    1 / 4 ≤ ∏ i ∈ Finset.Icc 1 L, (1 - 1 / q ^ i) := by
  rcases L with _ | L₀
  · simp; norm_num
  · rw [← prod_Icc_cons (by omega : 1 ≤ L₀ + 1) (fun i ↦ 1 - 1 / q ^ i)]
    have hfirst : 1 / 2 ≤ 1 - 1 / q ^ 1 := by
      rw [pow_one]
      have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hq
      linarith
    have hb := prod_one_sub_bounds (Finset.Icc 2 (L₀ + 1)) (fun i ↦ 1 / q ^ i)
      (fun _ _ ↦ by positivity)
      (fun i _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have hsum_le : (∑ i ∈ Finset.Icc 2 (L₀ + 1), 1 / q ^ i) ≤ 1 / 2 := by
      have hs : Summable (fun m : ℕ ↦ 1 / q ^ (m + 2)) := summable_inv_pow_add hq 2
      have himg : (∑ i ∈ Finset.Icc 2 (L₀ + 1), 1 / q ^ i) =
          ∑ m ∈ (Finset.Icc 2 (L₀ + 1)).image (· - 2), 1 / q ^ (m + 2) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          congr 2; omega
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
          dsimp only at hxy
          omega
      rw [himg]
      calc (∑ m ∈ (Finset.Icc 2 (L₀ + 1)).image (· - 2), 1 / q ^ (m + 2))
          ≤ ∑' m : ℕ, 1 / q ^ (m + 2) := hs.sum_le_tsum _ (fun _ _ ↦ by positivity)
        _ = ∑' m : ℕ, 1 / q ^ (m + 1 + 1) := by rfl
        _ ≤ 1 / q ^ 1 := tsum_inv_pow_succ_le hq 1
        _ ≤ 1 / 2 := by rw [pow_one]; exact one_div_le_one_div_of_le zero_lt_two hq
    have hrest : 1 / 2 ≤ ∏ i ∈ Finset.Icc 2 (L₀ + 1), (1 - 1 / q ^ i) := by
      linarith [hb.2.2]
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ (1 - 1 / q ^ 1) * ∏ i ∈ Finset.Icc 2 (L₀ + 1), (1 - 1 / q ^ i) :=
          mul_le_mul hfirst hrest (by norm_num) (by linarith)

/-- Non-asymptotic `3 / q^n` convergence bound (`\label{eq:GoodOtter}`) for the corank-`k`
probability of a uniform random `n × (n + m)` matrix over a finite field `F`. -/
theorem abs_unifRectRankProb_sub_rectRankLimitProb_le (F : Type*) [Field F] [Fintype F]
    (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    |unifRectRankProb F n m (n - k) - rectRankLimitProb (Fintype.card F) m k| ≤
      3 / (Fintype.card F : ℝ) ^ n := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  have hq0 : 0 < q := by linarith
  rw [unifRectRankProb_eq F m hk, rectRankLimitProb]
  set Tail := ∏' t : ℕ, (1 - 1 / q ^ (t + n + m + 1))
  have hs_tail : Summable (fun t : ℕ ↦ 1 / q ^ (t + n + m + 1)) := by
    simpa [Nat.add_assoc] using summable_inv_pow_add hq (n + m + 1)
  have hTail_bounds := tprod_one_sub_bounds (a := fun t : ℕ ↦ 1 / q ^ (t + n + m + 1))
    (fun _ ↦ by positivity)
    (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    hs_tail
  have hb_le : (∑' t : ℕ, 1 / q ^ (t + n + m + 1)) ≤ 1 / q ^ n := by
    have hnm : (∑' t : ℕ, 1 / q ^ (t + (n + m) + 1)) ≤ 1 / q ^ (n + m) :=
      tsum_inv_pow_succ_le hq (n + m)
    have hpow : 1 / q ^ (n + m) ≤ 1 / q ^ n :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    simpa [Nat.add_assoc] using hnm.trans hpow
  -- Split infinite product `(∏' i, 1 - 1 / q^(i + k + 1)) = Mid * Tail`
  set Mid := ∏ i ∈ Finset.Icc (k + 1) (n + m), (1 - 1 / q ^ i)
  have hMid_bounds := prod_one_sub_bounds (Finset.Icc (k + 1) (n + m)) (fun i ↦ 1 / q ^ i)
    (fun _ _ ↦ by positivity)
    (fun _ _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
  have htprod_split : (∏' i : ℕ, (1 - 1 / q ^ (i + k + 1))) = Mid * Tail := by
    have hs_k : Summable (fun i : ℕ ↦ 1 / q ^ (i + k + 1)) := by
      simpa [Nat.add_assoc] using summable_inv_pow_add hq (k + 1)
    rw [tprod_one_sub_eq_prod_range_mul_shift (fun _ ↦ by positivity) hs_k (n + m - k)]
    congr 1
    · have himg : Finset.Icc (k + 1) (n + m) =
          (Finset.range (n + m - k)).map
            ⟨fun j ↦ j + k + 1, fun a b (h : a + k + 1 = b + k + 1) ↦ by omega⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
        constructor
        · intro hx
          refine ⟨x - (k + 1), by omega, ?_⟩
          change (x - (k + 1)) + k + 1 = x
          omega
        · rintro ⟨j, hj, hEq⟩
          change j + k + 1 = x at hEq
          omega
      symm
      simp only [Mid, himg, Finset.prod_map]; rfl
    · refine tprod_congr fun t ↦ ?_
      congr 3; omega
  rw [htprod_split]
  rcases k with _ | k₀
  · -- Case `k = 0`: `∏_{1..m}` cancels directly from `Mid = ∏_{1..n+m}`
    have hemp : Finset.Icc (n - 0 + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.prod_empty, mul_one]
    simp only [zero_mul, pow_zero, div_self one_ne_zero, one_mul, zero_add]
    have hMid_cancel : Mid =
        (∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ i)) *
          (∏ i ∈ Finset.Icc (m + 1) (n + m), (1 - 1 / q ^ i)) :=
      (prod_Icc_split (by omega : 1 ≤ m + 1) (by omega : m ≤ n + m) _).symm
    have hDm0 : (∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ i)) ≠ 0 :=
      prod_one_sub_inv_pow_ne_zero hq 1 m le_rfl
    set Pnm := ∏ i ∈ Finset.Icc (m + 1) (n + m), (1 - 1 / q ^ i)
    have hPnm_bounds := prod_one_sub_bounds (Finset.Icc (m + 1) (n + m)) (fun i ↦ 1 / q ^ i)
      (fun _ _ ↦ by positivity)
      (fun _ _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have hlhs : Mid / (∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ i)) -
        Mid * Tail / (∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ i)) = Pnm * (1 - Tail) := by
      generalize ∏ i ∈ Finset.Icc 1 m, (1 - 1 / q ^ i) = Dm at hDm0 hMid_cancel ⊢
      rw [hMid_cancel]
      field_simp [hDm0]
    rw [hlhs, abs_mul, abs_of_nonneg hPnm_bounds.1,
      abs_of_nonneg (by linarith [hTail_bounds.2.1])]
    have h1_sub : 1 - Tail ≤ 1 / q ^ n := by linarith [hTail_bounds.2.2]
    calc Pnm * (1 - Tail)
        ≤ 1 * (1 / q ^ n) := mul_le_mul hPnm_bounds.2.1 h1_sub
            (by linarith [hTail_bounds.2.1]) zero_le_one
      _ = 1 / q ^ n := one_mul _
      _ ≤ 3 / q ^ n := by
          rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num
  · -- Case `k = k₀ + 1 ≥ 1`
    set k := k₀ + 1
    set Dkm := ∏ i ∈ Finset.Icc 1 (k + m), (1 - 1 / q ^ i)
    have hDkm_ge : 1 / 4 ≤ Dkm := one_fourth_le_prod_one_sub hq (k + m)
    have hDkm_pos : 0 < Dkm := by linarith
    set Pref := (1 / q ^ (k * (m + k))) / Dkm
    have hPref_nonneg : 0 ≤ Pref := by positivity
    set Enk := ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - 1 / q ^ i)
    have hEnk_bounds := prod_one_sub_bounds (Finset.Icc (n - k + 1) n) (fun i ↦ 1 / q ^ i)
      (fun _ _ ↦ by positivity)
      (fun _ _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    set a := ∑ i ∈ Finset.Icc (n - k + 1) n, 1 / q ^ i
    have ha_nonneg : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hfactor : (1 / q ^ (k * (m + k))) * Mid * Enk / Dkm -
        (1 / q ^ (k * (m + k))) * (Mid * Tail) / Dkm = Pref * Mid * (Enk - Tail) := by
      simp only [Pref]; ring
    rw [hfactor, abs_mul, abs_of_nonneg (mul_nonneg hPref_nonneg hMid_bounds.1)]
    -- Bound `Pref ≤ 1` when `k = 1`, and `Pref ≤ 1 / q^k` when `k ≥ 2`
    rcases k₀ with _ | k₁
    · -- `k = 1`: `Enk = 1 - 1 / q^n` and `Pref ≤ 1`
      have hPref_le_one : Pref ≤ 1 := by
        rcases m with _ | m₀
        · -- `k = 1, m = 0`: `Pref = (1 / q) / (1 - 1 / q) = 1 / (q - 1) ≤ 1`
          have hD1 : Dkm = 1 - 1 / q := by simp [Dkm, k]
          have hP1 : Pref = 1 / (q - 1) := by
            simp only [Pref, hD1, k, zero_add, mul_one, pow_one]
            have hq1 : q - 1 ≠ 0 := by linarith
            field_simp [hq1]
          rw [hP1]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        · -- `k = 1, m ≥ 1`: `q ^ (1 * (m + 1)) ≥ q ^ 2 ≥ 4`
          have hpow4 : (4 : ℝ) ≤ q ^ (k * (m₀ + 1 + k)) := by
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
              _ ≤ q ^ (k * (m₀ + 1 + k)) :=
                  pow_le_pow_right₀ (by linarith) (by simp [k])
          have hnum : 1 / q ^ (k * (m₀ + 1 + k)) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) hpow4
          calc Pref = (1 / q ^ (k * (m₀ + 1 + k))) / Dkm := rfl
            _ ≤ (1 / 4) / (1 / 4) := div_le_div₀ (by norm_num) hnum (by norm_num) hDkm_ge
            _ = 1 := by norm_num
      have ha_eq : a = 1 / q ^ n := by
        have heq : Finset.Icc (n - 1 + 1) n = {n} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        simp [a, k, heq]
      have habs : |Enk - Tail| ≤ 1 / q ^ n := by
        have hmax := abs_sub_le_of_mem_Icc
          (ha_eq ▸ hEnk_bounds.2.2) hEnk_bounds.2.1
          ((sub_le_sub_left hb_le 1).trans hTail_bounds.2.2) hTail_bounds.2.1
        exact hmax.trans_eq (max_self _)
      calc Pref * Mid * |Enk - Tail|
          ≤ 1 * 1 * (1 / q ^ n) :=
            mul_le_mul (mul_le_mul hPref_le_one hMid_bounds.2.1 hMid_bounds.1 zero_le_one)
              habs (abs_nonneg _) (by norm_num)
        _ = 1 / q ^ n := by ring
        _ ≤ 3 / q ^ n := by rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num
    · -- `k = k₁ + 2 ≥ 2`: `Pref ≤ 1 / q^k` and `a ≤ 1 / q^(n - k)`
      have hPref_le : Pref ≤ 1 / q ^ k := by
        have hexp : k + 2 ≤ k * (m + k) := by
          have hk2 : 2 ≤ k := by simp [k]
          nlinarith
        have hpow : 4 * q ^ k ≤ q ^ (k * (m + k)) := by
          calc 4 * q ^ k = 2 ^ 2 * q ^ k := by norm_num
            _ ≤ q ^ 2 * q ^ k := mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
            _ = q ^ (k + 2) := by rw [← pow_add, add_comm]
            _ ≤ q ^ (k * (m + k)) := pow_le_pow_right₀ (by linarith) hexp
        have hnum : 1 / q ^ (k * (m + k)) ≤ 1 / (4 * q ^ k) :=
          one_div_le_one_div_of_le (by positivity) hpow
        calc Pref = (1 / q ^ (k * (m + k))) / Dkm := rfl
          _ ≤ (1 / (4 * q ^ k)) / (1 / 4) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hDkm_ge
          _ = 1 / q ^ k := by field_simp
      have ha_le : a ≤ 1 / q ^ (n - k) := by
        have hs_nk : Summable (fun t : ℕ ↦ 1 / q ^ (t + (n - k) + 1)) := by
          simpa [Nat.add_assoc] using summable_inv_pow_add hq (n - k + 1)
        have himg : a = ∑ t ∈ (Finset.Icc (n - k + 1) n).image (· - (n - k + 1)),
            1 / q ^ (t + (n - k) + 1) := by
          simp only [a]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_Icc] at hi
            congr 2; omega
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
            dsimp only at hxy
            omega
        rw [himg]
        exact (hs_nk.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
          (tsum_inv_pow_succ_le hq (n - k))
      have habs : |Enk - Tail| ≤ max a (1 / q ^ n) :=
        abs_sub_le_of_mem_Icc hEnk_bounds.2.2 hEnk_bounds.2.1
          ((sub_le_sub_left hb_le 1).trans hTail_bounds.2.2) hTail_bounds.2.1
      have hPa : Pref * a ≤ 1 / q ^ n := by
        calc Pref * a ≤ (1 / q ^ k) * (1 / q ^ (n - k)) :=
              mul_le_mul hPref_le ha_le ha_nonneg (by positivity)
          _ = 1 / q ^ n := by
              rw [one_div_mul_one_div, ← pow_add]; congr 2; omega
      have hPb : Pref * (1 / q ^ n) ≤ 1 / q ^ n := by
        have hPref1 : Pref ≤ 1 := hPref_le.trans
          (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
        exact (mul_le_mul_of_nonneg_right hPref1 (by positivity)).trans_eq (one_mul _)
      have hPmax : Pref * max a (1 / q ^ n) ≤ 1 / q ^ n := by
        rcases le_total a (1 / q ^ n) with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
      calc Pref * Mid * |Enk - Tail|
          ≤ Pref * 1 * max a (1 / q ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMid_bounds.2.1 hPref_nonneg) habs
              (abs_nonneg _) (mul_nonneg hPref_nonneg zero_le_one)
        _ = Pref * max a (1 / q ^ n) := by ring
        _ ≤ 1 / q ^ n := hPmax
        _ ≤ 3 / q ^ n := by rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num

/-- As `n → ∞`, the probability that a uniform random `n × (n + m)` matrix over a finite field `F`
has rank `n - k` converges to `rectRankLimitProb (Fintype.card F) m k`. -/
theorem tendsto_unifRectRankProb (F : Type*) [Field F] [Fintype F] (m k : ℕ) :
    Tendsto (fun n ↦ unifRectRankProb F n m (n - k)) atTop
      (𝓝 (rectRankLimitProb (Fintype.card F) m k)) := by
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
  have h1 := abs_unifRectRankProb_sub_rectRankLimitProb_le F m (le_of_max_le_right hn)
  have h2 := hN₀ n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), _root_.one_div_pow,
    ← div_eq_mul_one_div] at h2
  exact lt_of_le_of_lt h1 h2

/-! ### Part 2: Monic irreducible counting bound and Euler product of $\mathbb{F}_p[x]$ -/

/-- Subtype of monic irreducible polynomials in `F[X]` over a field `F`. -/
abbrev MonicIrredPoly (F : Type*) [Field F] : Type _ :=
  { β : Polynomial F // β.Monic ∧ Irreducible β }

private noncomputable def polyOfLowerCoeffs {F : Type*} [Field F] {d : ℕ}
    (c : Fin d → F) : Polynomial F :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.1

private lemma coeff_polyOfLowerCoeffs {F : Type*} [Field F] {d : ℕ}
    (c : Fin d → F) (k : ℕ) :
    (polyOfLowerCoeffs c).coeff k =
      if hk : k < d then c ⟨k, hk⟩ else if k = d then 1 else 0 := by
  unfold polyOfLowerCoeffs
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < d
  · have hkd : k ≠ d := by omega
    simp only [hk, ↓reduceDIte, hkd, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
    · simp
    · intro j _ hj
      have hne : k ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceDIte]
    have hsum0 : (∑ x : Fin d, if k = x.1 then c x else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ j.1 := by omega
      simp [hne]
    rw [hsum0, add_zero]

private lemma monic_and_natDegree_polyOfLowerCoeffs {F : Type*} [Field F] {d : ℕ}
    (c : Fin d → F) :
    (polyOfLowerCoeffs c).Monic ∧ (polyOfLowerCoeffs c).natDegree = d := by
  have hdeg_le : (polyOfLowerCoeffs c).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hNd : N ≠ d := by omega
    have hNlt : ¬ N < d := by omega
    rw [coeff_polyOfLowerCoeffs]
    simp [hNlt, hNd]
  have hcoeff_d : (polyOfLowerCoeffs c).coeff d = 1 := by
    rw [coeff_polyOfLowerCoeffs]
    simp
  have hdeg_ge : d ≤ (polyOfLowerCoeffs c).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  have hdeg : (polyOfLowerCoeffs c).natDegree = d := le_antisymm hdeg_le hdeg_ge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]

/-- Canonical bijection between monic polynomials of degree `d` in `F[X]` and lower-coefficient
tuples `Fin d → F`. -/
noncomputable def equivMonicNatDegree (F : Type*) [Field F] (d : ℕ) :
    { f : Polynomial F // f.Monic ∧ f.natDegree = d } ≃ (Fin d → F) where
  toFun f i := f.1.coeff i.1
  invFun c := ⟨polyOfLowerCoeffs c, monic_and_natDegree_polyOfLowerCoeffs c⟩
  left_inv := fun ⟨f, hfM, hfd⟩ ↦ by
    apply Subtype.ext
    ext k
    rw [coeff_polyOfLowerCoeffs]
    by_cases hk : k < d
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      by_cases hkd : k = d
      · subst hkd
        simp only [↓reduceIte]
        rw [← hfd, ← Polynomial.leadingCoeff, hfM.leadingCoeff]
      · simp only [hkd, ↓reduceIte]
        have hlt : f.natDegree < k := by omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
  right_inv c := by
    ext ⟨k, hk⟩
    simp [coeff_polyOfLowerCoeffs, hk]

/-- Finite set of all monic polynomials in `F[X]` of `natDegree = d` over a finite field `F`. -/
noncomputable def monicNatDegreeFinset (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Finset (Polynomial F) :=
  (Finset.univ : Finset (Fin d → F)).map
    ⟨fun c ↦ ((equivMonicNatDegree F d).symm c).1, fun _ _ h ↦
      (equivMonicNatDegree F d).symm.injective (Subtype.ext h)⟩

@[simp]
theorem mem_monicNatDegreeFinset {F : Type*} [Field F] [Fintype F] {d : ℕ} {f : Polynomial F} :
    f ∈ monicNatDegreeFinset F d ↔ f.Monic ∧ f.natDegree = d := by
  unfold monicNatDegreeFinset
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact ((equivMonicNatDegree F d).symm c).2
  · intro hf
    exact ⟨equivMonicNatDegree F d ⟨f, hf⟩,
      congr_arg Subtype.val ((equivMonicNatDegree F d).symm_apply_apply ⟨f, hf⟩)⟩

/-- Exact cardinality `(Fintype.card F) ^ d` of `monicNatDegreeFinset F d`. -/
theorem card_monicNatDegreeFinset (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (monicNatDegreeFinset F d).card = (Fintype.card F) ^ d := by
  unfold monicNatDegreeFinset
  simp [Finset.card_map, Finset.card_univ]

/-- The number of monic polynomials in `F[X]` of `natDegree = d` is `(Fintype.card F) ^ d`. -/
theorem card_monic_natDegree_eq (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Nat.card { f : Polynomial F // f.Monic ∧ f.natDegree = d } = (Fintype.card F) ^ d := by
  rw [Nat.card_congr (equivMonicNatDegree F d), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-- Finite set of all monic irreducible polynomials in `F[X]` of `natDegree = d` over a finite
field `F`. -/
noncomputable def monicIrredNatDegreeFinset (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Finset (MonicIrredPoly F) := by
  classical
  exact (monicNatDegreeFinset F d).subtype fun f ↦ f.Monic ∧ Irreducible f

@[simp]
theorem mem_monicIrredNatDegreeFinset {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {β : MonicIrredPoly F} :
    β ∈ monicIrredNatDegreeFinset F d ↔ β.1.natDegree = d := by
  classical
  unfold monicIrredNatDegreeFinset
  rw [Finset.mem_subtype, mem_monicNatDegreeFinset]
  exact ⟨fun h ↦ h.2, fun hd ↦ ⟨β.2.1, hd⟩⟩

/-- At most `(Fintype.card F) ^ d` monic irreducible polynomials in `F[X]` have `natDegree = d`. -/
theorem card_monicIrredNatDegreeFinset_le (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (monicIrredNatDegreeFinset F d).card ≤ (Fintype.card F) ^ d := by
  classical
  unfold monicIrredNatDegreeFinset
  rw [← Finset.card_map (Function.Embedding.subtype _), Finset.subtype_map,
    ← card_monicNatDegreeFinset F d]
  exact Finset.card_filter_le _ _

/-- No monic irreducible polynomial over a field has `natDegree = 0`. -/
@[simp]
theorem card_monicIrredNatDegreeFinset_zero (F : Type*) [Field F] [Fintype F] :
    (monicIrredNatDegreeFinset F 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  rw [mem_monicIrredNatDegreeFinset] at hβ
  exact absurd hβ β.2.2.natDegree_pos.ne'

/-- At most `(Fintype.card F) ^ d` monic irreducible polynomials in `F[X]` have `natDegree = d`
(`Nat.card` form). -/
theorem card_monicIrredPoly_natDegree_le (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Nat.card { β : MonicIrredPoly F // β.1.natDegree = d } ≤ (Fintype.card F) ^ d := by
  rw [Nat.subtype_card (monicIrredNatDegreeFinset F d) fun _ ↦ mem_monicIrredNatDegreeFinset]
  exact card_monicIrredNatDegreeFinset_le F d

/-- No monic irreducible polynomial over a field has `natDegree = 0` (`Nat.card` form). -/
@[simp]
theorem card_monicIrredPoly_natDegree_zero (F : Type*) [Field F] :
    Nat.card { β : MonicIrredPoly F // β.1.natDegree = 0 } = 0 := by
  have : IsEmpty { β : MonicIrredPoly F // β.1.natDegree = 0 } :=
    ⟨fun ⟨β, hβ⟩ ↦ β.2.2.natDegree_pos.ne' hβ⟩
  exact Nat.card_of_isEmpty

/-! #### Unique factorization of monic polynomials into monic irreducibles -/

private lemma monic_and_natDegree_finsupp_prod {F : Type*} [Field F]
    (e : MonicIrredPoly F →₀ ℕ) :
    (e.prod fun β k ↦ β.1 ^ k).Monic ∧
      (e.prod fun β k ↦ β.1 ^ k).natDegree = e.sum fun β k ↦ k * β.1.natDegree := by
  classical
  rw [Finsupp.prod, Finsupp.sum]
  induction e.support using Finset.induction_on with
  | empty => simp [Polynomial.monic_one]
  | insert β t hβ ih =>
    obtain ⟨hM, hD⟩ := ih
    have hβM : (β.1 ^ e β).Monic := β.2.1.pow (e β)
    rw [Finset.prod_insert hβ, Finset.sum_insert hβ]
    refine ⟨hβM.mul hM, ?_⟩
    rw [Polynomial.natDegree_mul hβM.ne_zero hM.ne_zero, hD, Polynomial.natDegree_pow]

private lemma monic_finsupp_prod {F : Type*} [Field F] (e : MonicIrredPoly F →₀ ℕ) :
    (e.prod fun β k ↦ β.1 ^ k).Monic :=
  (monic_and_natDegree_finsupp_prod e).1

private lemma natDegree_finsupp_prod {F : Type*} [Field F] (e : MonicIrredPoly F →₀ ℕ) :
    (e.prod fun β k ↦ β.1 ^ k).natDegree = e.sum fun β k ↦ k * β.1.natDegree :=
  (monic_and_natDegree_finsupp_prod e).2

private noncomputable def liftNormalizedFactors {F : Type*} [Field F] [DecidableEq F]
    (f : { p : Polynomial F // p.Monic }) : Multiset (MonicIrredPoly F) :=
  (UniqueFactorizationMonoid.normalizedFactors f.1).pmap
    (fun g hg ↦
      have hmem := (Polynomial.mem_normalizedFactors_iff f.2.ne_zero).1 hg
      ⟨g, hmem.2.1, hmem.1⟩)
    (fun _ h ↦ h)

private lemma map_val_liftNormalizedFactors {F : Type*} [Field F] [DecidableEq F]
    (f : { p : Polynomial F // p.Monic }) :
    (liftNormalizedFactors f).map Subtype.val =
      UniqueFactorizationMonoid.normalizedFactors f.1 := by
  unfold liftNormalizedFactors
  rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']

private lemma prod_map_toMultiset {F : Type*} [Field F] (e : MonicIrredPoly F →₀ ℕ) :
    (e.toMultiset.map Subtype.val).prod = e.prod fun β k ↦ β.1 ^ k := by
  classical
  refine Finsupp.induction e ?_ ?_
  · simp
  · intro β k e' hβ hk ih
    have hadd : (Finsupp.single β k + e').prod (fun (γ : MonicIrredPoly F) (m : ℕ) ↦ γ.1 ^ m) =
        ((Finsupp.single β k).prod fun γ m ↦ γ.1 ^ m) * (e'.prod fun γ m ↦ γ.1 ^ m) :=
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    have hsingle : (Finsupp.single β k).prod (fun (γ : MonicIrredPoly F) (m : ℕ) ↦ γ.1 ^ m) =
        β.1 ^ k :=
      Finsupp.prod_single_index (pow_zero _)
    rw [map_add, Finsupp.toMultiset_single, Multiset.map_add, Multiset.prod_add, ih,
      Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul, Multiset.prod_singleton,
      hadd, hsingle]

/-- Unique factorization bijection between finitely supported multiplicity functions on
`MonicIrredPoly F` and monic polynomials in `F[X]`. -/
private noncomputable def equivFinsuppMonic (F : Type*) [Field F] :
    (MonicIrredPoly F →₀ ℕ) ≃ { f : Polynomial F // f.Monic } := by
  classical
  refine
    { toFun := fun e ↦ ⟨e.prod fun β k ↦ β.1 ^ k, monic_finsupp_prod e⟩
      invFun := fun f ↦ Multiset.toFinsupp (liftNormalizedFactors f)
      left_inv := fun e ↦ ?_
      right_inv := fun f ↦ ?_ }
  · set P : { f : Polynomial F // f.Monic } := ⟨e.prod fun β k ↦ β.1 ^ k, monic_finsupp_prod e⟩
    suffices hlift : liftNormalizedFactors P = e.toMultiset by
      dsimp only
      rw [hlift]; exact Multiset.toFinsupp.right_inv e
    apply Multiset.map_injective Subtype.val_injective
    rw [map_val_liftNormalizedFactors]
    have hP_val : P.1 = (e.toMultiset.map Subtype.val).prod := (prod_map_toMultiset e).symm
    rw [hP_val, UniqueFactorizationMonoid.normalizedFactors_prod_eq]
    · rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' (e.toMultiset.map Subtype.val), Multiset.map_map]
      refine Multiset.map_congr rfl fun β _ ↦ ?_
      exact β.2.1.normalize_eq_self
    · intro g hg
      rcases Multiset.mem_map.1 hg with ⟨β, _, rfl⟩
      exact β.2.2
  · apply Subtype.ext
    dsimp only
    rw [← prod_map_toMultiset]
    have htm : (Multiset.toFinsupp (liftNormalizedFactors f)).toMultiset =
        liftNormalizedFactors f := Multiset.toFinsupp.left_inv (liftNormalizedFactors f)
    rw [htm, map_val_liftNormalizedFactors]
    have hlead := Polynomial.leadingCoeff_mul_prod_normalizedFactors f.1
    rw [f.2.leadingCoeff, map_one, one_mul] at hlead
    exact hlead

private noncomputable def equivSigmaMonic (F : Type*) [Field F] :
    (Σ d : ℕ, (Fin d → F)) ≃ { f : Polynomial F // f.Monic } :=
  (Equiv.sigmaCongrRight fun d ↦ (equivMonicNatDegree F d).symm).trans
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      invFun := fun f ↦ ⟨f.1.natDegree, ⟨f.1, f.2, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, hfd⟩⟩ ↦ by subst hfd; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-! #### Summability and Euler product over finite fields and $\mathbb{F}_p[x]$ -/

private lemma rpow_deg_weight_add {q : ℝ} (hq : 0 < q) (s : ℝ) (d₁ d₂ : ℕ) :
    1 / q ^ (((d₁ + d₂ : ℕ) : ℝ) * s) =
      (1 / q ^ ((d₁ : ℝ) * s)) * (1 / q ^ ((d₂ : ℝ) * s)) := by
  push_cast
  rw [add_mul, Real.rpow_add hq, one_div_mul_one_div]

private lemma rpow_deg_weight_mul {q : ℝ} (hq : 0 < q) (s : ℝ) (k d : ℕ) :
    1 / q ^ (((k * d : ℕ) : ℝ) * s) = (1 / q ^ ((d : ℝ) * s)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, rpow_deg_weight_add hq s _ d, ih, pow_succ]

private lemma card_pow_mul_inv_rpow {q : ℝ} (hq : 0 < q) (s : ℝ) (d : ℕ) :
    q ^ d * (1 / q ^ ((d : ℝ) * s)) = (1 / q ^ (s - 1)) ^ d := by
  have h1 : q ^ d = q ^ (d : ℝ) := (Real.rpow_natCast q d).symm
  have h2 : 1 / q ^ ((d : ℝ) * s) = q ^ (-((d : ℝ) * s)) := by
    rw [one_div, Real.rpow_neg hq.le]
  have h3 : (1 / q ^ (s - 1)) ^ d = q ^ ((d : ℝ) * (1 - s)) := by
    rw [one_div, ← Real.rpow_neg hq.le, neg_sub, ← Real.rpow_natCast (q ^ (1 - s)) d,
      ← Real.rpow_mul hq.le (1 - s) (d : ℝ), mul_comm]
  rw [h1, h2, ← Real.rpow_add hq, h3]
  congr 1; ring

private lemma tsum_degree_fiber_le (F : Type*) [Field F] [Fintype F] (s : ℝ) (d : ℕ) :
    (∑' x : { β : MonicIrredPoly F // β.1.natDegree = d },
      1 / (Fintype.card F : ℝ) ^ ((x.1.1.natDegree : ℝ) * s)) ≤
      if d = 0 then (0 : ℝ) else (1 / (Fintype.card F : ℝ) ^ (s - 1)) ^ d := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  have hq_pos : 0 < q := by linarith
  rcases d with _ | d
  · have : IsEmpty { β : MonicIrredPoly F // β.1.natDegree = 0 } :=
      ⟨fun ⟨β, hβ⟩ ↦ β.2.2.natDegree_pos.ne' hβ⟩
    simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    let eS : ↥(monicIrredNatDegreeFinset F (d + 1)) ≃
        { β : MonicIrredPoly F // β.1.natDegree = d + 1 } :=
      Equiv.subtypeEquivRight fun _ ↦ mem_monicIrredNatDegreeFinset
    have hconst : (fun x : { β : MonicIrredPoly F // β.1.natDegree = d + 1 } ↦
          1 / q ^ ((x.1.1.natDegree : ℝ) * s)) =
        fun _ ↦ 1 / q ^ (((d + 1 : ℕ) : ℝ) * s) := by
      ext ⟨β, hβ⟩; simp [hβ]
    rw [hconst, ← eS.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ← card_pow_mul_inv_rpow hq_pos s (d + 1)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [q]
    rw [← Nat.cast_pow]
    exact Nat.cast_le.2 (card_monicIrredNatDegreeFinset_le F (d + 1))

/-- Summability of `1 / (Fintype.card F) ^ (deg(β) * s)` over all monic irreducibles `β ∈ F[X]`
for `1 < s`, proved by grouping by degree `d ≥ 1` and bounding the degree-`d` fiber count by
`q^d`. -/
theorem summable_monicIrredPoly_inv_rpow (F : Type*) [Field F] [Fintype F] {s : ℝ} (hs : 1 < s) :
    Summable (fun β : MonicIrredPoly F ↦
      1 / (Fintype.card F : ℝ) ^ ((β.1.natDegree : ℝ) * s)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  let e : (Σ d : ℕ, { β : MonicIrredPoly F // β.1.natDegree = d }) ≃ MonicIrredPoly F :=
    Equiv.sigmaFiberEquiv fun β : MonicIrredPoly F ↦ β.1.natDegree
  rw [← e.summable_iff,
    summable_sigma_of_nonneg (fun _ ↦ by dsimp only [Function.comp_apply]; positivity)]
  have hf_fin : ∀ d : ℕ, Finite { β : MonicIrredPoly F // β.1.natDegree = d } := fun d ↦
    Finite.of_equiv ↥(monicIrredNatDegreeFinset F d)
      (Equiv.subtypeEquivRight fun _ ↦ mem_monicIrredNatDegreeFinset)
  refine ⟨fun d ↦ by have := hf_fin d; exact Summable.of_finite, ?_⟩
  have hlt1 : 1 / q ^ (s - 1) < 1 :=
    (div_lt_one (by positivity)).2 (Real.one_lt_rpow (by linarith) (by linarith))
  have hdom : Summable (fun d : ℕ ↦ if d = 0 then (0 : ℝ) else (1 / q ^ (s - 1)) ^ d) :=
    Summable.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
      (fun d ↦ by split_ifs <;> [positivity; exact le_rfl])
      (summable_geometric_of_lt_one (by positivity) hlt1)
  exact Summable.of_nonneg_of_le
    (fun d ↦ tsum_nonneg fun _ ↦ by dsimp only [Function.comp_apply]; positivity)
    (fun d ↦ tsum_degree_fiber_le F s d) hdom

/-- Explicit tail bound `∑' β, 1 / q ^ (deg(β) * s) ≤ (1 / q ^ (s - 1)) / (1 - 1 / q ^ (s - 1))`
for `1 < s`. -/
theorem tsum_monicIrredPoly_inv_rpow_le (F : Type*) [Field F] [Fintype F] {s : ℝ} (hs : 1 < s) :
    (∑' β : MonicIrredPoly F, 1 / (Fintype.card F : ℝ) ^ ((β.1.natDegree : ℝ) * s)) ≤
      (1 / (Fintype.card F : ℝ) ^ (s - 1)) / (1 - 1 / (Fintype.card F : ℝ) ^ (s - 1)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  let e : (Σ d : ℕ, { β : MonicIrredPoly F // β.1.natDegree = d }) ≃ MonicIrredPoly F :=
    Equiv.sigmaFiberEquiv fun β : MonicIrredPoly F ↦ β.1.natDegree
  have hs_all : Summable (fun c : (Σ d : ℕ, { β : MonicIrredPoly F // β.1.natDegree = d }) ↦
      1 / q ^ (((e c).1.natDegree : ℝ) * s)) :=
    (e.summable_iff).2 (summable_monicIrredPoly_inv_rpow F hs)
  rw [← e.tsum_eq (fun β : MonicIrredPoly F ↦ 1 / q ^ ((β.1.natDegree : ℝ) * s)),
    hs_all.tsum_sigma]
  set r := 1 / q ^ (s - 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).2 (Real.one_lt_rpow (by linarith) (by linarith))
  have hs_g : Summable (fun d : ℕ ↦ if d = 0 then (0 : ℝ) else r ^ d) :=
    Summable.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
      (fun d ↦ by split_ifs <;> [positivity; exact le_rfl])
      (summable_geometric_of_lt_one hr0 hr1)
  have hgeom : (∑' d : ℕ, if d = 0 then (0 : ℝ) else r ^ d) = r / (1 - r) := by
    rw [hs_g.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
  rw [← hgeom]
  exact Summable.tsum_le_tsum (fun d ↦ tsum_degree_fiber_le F s d) hs_all.sigma hs_g

private lemma finsupp_weight_eq_prod {F : Type*} [Field F] {q : ℝ} (hq : 0 < q) (s : ℝ)
    (e : MonicIrredPoly F →₀ ℕ) :
    1 / q ^ ((((equivFinsuppMonic F e).1.natDegree : ℕ) : ℝ) * s) =
      e.prod fun β k ↦ (1 / q ^ ((β.1.natDegree : ℝ) * s)) ^ k := by
  classical
  have hdeg : (equivFinsuppMonic F e).1.natDegree = e.sum fun β k ↦ k * β.1.natDegree :=
    natDegree_finsupp_prod e
  rw [hdeg, Finsupp.sum, Finsupp.prod]
  induction e.support using Finset.induction_on with
  | empty => simp
  | insert β t hβ ih =>
    rw [Finset.sum_insert hβ, Finset.prod_insert hβ, rpow_deg_weight_add hq s,
      rpow_deg_weight_mul hq s, ih]

private lemma hasSum_finsupp_supported {ι : Type*} {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (S : Finset ι) :
    HasSum (fun e : { e : ι →₀ ℕ // e.support ⊆ S } ↦ e.1.prod fun i k ↦ (r i) ^ k)
      (∏ i ∈ S, (1 - r i)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let : Unique { e : ι →₀ ℕ // e.support ⊆ ∅ } :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨e, he⟩ ↦ Subtype.ext (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 he)) }
    convert hasSum_unique
      (fun e : { e : ι →₀ ℕ // e.support ⊆ ∅ } ↦ e.1.prod fun i k ↦ (r i) ^ k)
    change 1 = (0 : ι →₀ ℕ).prod fun i k ↦ (r i) ^ k
    simp
  | insert a T ha ih =>
    let splitEquiv : { e : ι →₀ ℕ // e.support ⊆ insert a T } ≃
        ℕ × { e' : ι →₀ ℕ // e'.support ⊆ T } :=
      { toFun := fun e ↦ (e.1 a, ⟨e.1.erase a, fun x hx ↦ by
          have hne0 : (e.1.erase a) x ≠ 0 := Finsupp.mem_support_iff.1 hx
          by_cases hxa : x = a
          · subst hxa; simp at hne0
          · rw [Finsupp.erase_ne hxa] at hne0
            rcases Finset.mem_insert.1 (e.2 (Finsupp.mem_support_iff.2 hne0)) with rfl | hxT
            · exact absurd rfl hxa
            · exact hxT⟩)
        invFun := fun p ↦ ⟨Finsupp.single a p.1 + p.2.1, fun x hx ↦ by
          rcases Finset.mem_union.1 (Finsupp.support_add hx) with h1 | h2
          · exact Finset.mem_insert.2
              (Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h1)))
          · exact Finset.mem_insert_of_mem (p.2.2 h2)⟩
        left_inv := fun ⟨e, he⟩ ↦ by
          apply Subtype.ext; ext x
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa]
        right_inv := fun ⟨k, ⟨e', he'⟩⟩ ↦ by
          have ha0 : e' a = 0 := Finsupp.notMem_support_iff.1 fun hmem ↦ ha (he' hmem)
          refine Prod.ext (by simp [ha0]) (Subtype.ext ?_)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha0]
          · simp [hxa] }
    rw [← splitEquiv.symm.hasSum_iff, Finset.prod_insert ha]
    have hterm : ((fun e : { e : ι →₀ ℕ // e.support ⊆ insert a T } ↦
          e.1.prod fun i k ↦ (r i) ^ k) ∘ splitEquiv.symm) =
        fun p ↦ (r a) ^ p.1 * (p.2.1.prod fun i k ↦ (r i) ^ k) := by
      ext ⟨k, ⟨e', he'⟩⟩
      change (Finsupp.single a k + e').prod (fun i m ↦ (r i) ^ m) =
        (r a) ^ k * (e'.prod fun i m ↦ (r i) ^ m)
      rw [Finsupp.prod_add_index' (h := fun i m ↦ (r i) ^ m)
          (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i m ↦ (r i) ^ m) (pow_zero _)]
    rw [hterm]
    have hgeom : HasSum (fun k : ℕ ↦ (r a) ^ k) (1 - r a)⁻¹ :=
      hasSum_geometric_of_lt_one (hr0 a) (hr1 a)
    have hF_nonneg : ∀ e' : { e' : ι →₀ ℕ // e'.support ⊆ T },
        0 ≤ (e'.1.prod fun i k ↦ (r i) ^ k) :=
      fun e' ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr0 i) _
    have hs_prod : Summable (fun p : ℕ × { e' : ι →₀ ℕ // e'.support ⊆ T } ↦
        (r a) ^ p.1 * (p.2.1.prod fun i k ↦ (r i) ^ k)) := by
      rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (pow_nonneg (hr0 a) _) (hF_nonneg p.2))]
      refine ⟨fun k ↦ (ih.mul_left ((r a) ^ k)).summable, ?_⟩
      have htsum : (fun k : ℕ ↦ ∑' e' : { e' : ι →₀ ℕ // e'.support ⊆ T },
          (r a) ^ k * (e'.1.prod fun i m ↦ (r i) ^ m)) =
          fun k ↦ (r a) ^ k * (∏ i ∈ T, (1 - r i)⁻¹) := by
        ext k; exact (ih.mul_left ((r a) ^ k)).tsum_eq
      rw [htsum]
      exact (hgeom.mul_right _).summable
    have hfib : HasSum (fun k : ℕ ↦ (r a) ^ k * (∏ i ∈ T, (1 - r i)⁻¹))
        ((1 - r a)⁻¹ * (∏ i ∈ T, (1 - r i)⁻¹)) := hgeom.mul_right _
    have huniq := (hs_prod.hasSum.prod_fiberwise fun k ↦ ih.mul_left ((r a) ^ k)).unique hfib
    exact huniq ▸ hs_prod.hasSum

/-- General finite-field Euler product: over any finite field `F` with `q = Fintype.card F` and
real `1 < s`, `HasProd` holds for the Euler factors `1 - 1 / q ^ (deg(β) * s)` with value
`1 - 1 / q ^ (s - 1)`. -/
theorem hasProd_monicIrredPoly_one_sub_rpow_card (F : Type*) [Field F] [Fintype F]
    {s : ℝ} (hs : 1 < s) :
    HasProd (fun β : MonicIrredPoly F ↦
        1 - 1 / (Fintype.card F : ℝ) ^ ((β.1.natDegree : ℝ) * s))
      (1 - 1 / (Fintype.card F : ℝ) ^ (s - 1)) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F)))
  have hq_pos : 0 < q := by linarith
  set r : MonicIrredPoly F → ℝ := fun β ↦ 1 / q ^ ((β.1.natDegree : ℝ) * s)
  have hr0 : ∀ β, 0 ≤ r β := fun _ ↦ by positivity
  have hr1 : ∀ β, r β < 1 := fun β ↦ by
    have hdeg_pos : (0 : ℝ) < (β.1.natDegree : ℝ) := Nat.cast_pos.2 β.2.2.natDegree_pos
    have hexp_pos : 0 < (β.1.natDegree : ℝ) * s := mul_pos hdeg_pos (by linarith)
    exact (div_lt_one (by positivity)).2 (Real.one_lt_rpow (by linarith) hexp_pos)
  set F_term : (MonicIrredPoly F →₀ ℕ) → ℝ := fun e ↦ e.prod fun β k ↦ (r β) ^ k
  have hF_nonneg : ∀ e, 0 ≤ F_term e := fun e ↦ Finset.prod_nonneg fun β _ ↦ pow_nonneg (hr0 β) _
  -- Step 1: Sum of `F_term` over all `e : MonicIrredPoly F →₀ ℕ` equals `(1 - 1 / q^(s - 1))⁻¹`
  set ρ := 1 / q ^ (s - 1)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (by positivity)).2 (Real.one_lt_rpow (by linarith) (by linarith))
  have hZ_pos : 0 < 1 - ρ := by linarith
  let totalEquiv : (Σ d : ℕ, (Fin d → F)) ≃ (MonicIrredPoly F →₀ ℕ) :=
    (equivSigmaMonic F).trans (equivFinsuppMonic F).symm
  have hcomp : F_term ∘ totalEquiv = fun p : (Σ d : ℕ, (Fin d → F)) ↦ 1 / q ^ ((p.1 : ℝ) * s) := by
    ext ⟨d, c⟩
    simp only [Function.comp_apply, totalEquiv, Equiv.trans_apply, F_term, r]
    rw [← finsupp_weight_eq_prod hq_pos s, (equivFinsuppMonic F).apply_symm_apply]
    have hdeg : (equivSigmaMonic F ⟨d, c⟩).1.natDegree = d :=
      ((equivMonicNatDegree F d).symm c).2.2
    rw [hdeg]
  have hfib : (fun d : ℕ ↦ ∑' _ : (Fin d → F), 1 / q ^ ((d : ℝ) * s)) = fun d ↦ ρ ^ d := by
    ext d
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact card_pow_mul_inv_rpow hq_pos s d
  have hs_sigma : Summable (fun p : (Σ d : ℕ, (Fin d → F)) ↦ 1 / q ^ ((p.1 : ℝ) * s)) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    rw [hfib]
    exact summable_geometric_of_lt_one hρ0 hρ1
  have hAll_tsum : (∑' p : (Σ d : ℕ, (Fin d → F)), 1 / q ^ ((p.1 : ℝ) * s)) = (1 - ρ)⁻¹ := by
    rw [hs_sigma.tsum_sigma, hfib, tsum_geometric_of_lt_one hρ0 hρ1]
  have hs_F : Summable F_term := totalEquiv.summable_iff.1 (hcomp ▸ hs_sigma)
  have hts_F : ∑' e, F_term e = (1 - ρ)⁻¹ := by
    rw [← totalEquiv.tsum_eq F_term]
    exact (congr_arg tsum hcomp).trans hAll_tsum
  have hHasSumF : Tendsto (fun U : Finset (MonicIrredPoly F →₀ ℕ) ↦ ∑ e ∈ U, F_term e)
      atTop (𝓝 (1 - ρ)⁻¹) := hts_F ▸ hs_F.hasSum
  -- Step 2: Squeeze `∏ β ∈ S, (1 - r β)⁻¹` to `(1 - ρ)⁻¹` along `atTop`
  have hHasProdInv : HasProd (fun β ↦ (1 - r β)⁻¹) (1 - ρ)⁻¹ := by
    change Tendsto (fun S : Finset (MonicIrredPoly F) ↦ ∏ β ∈ S, (1 - r β)⁻¹) atTop (𝓝 (1 - ρ)⁻¹)
    rw [tendsto_order]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ Eventually.of_forall fun S ↦ ?_⟩
    · have hEv := (tendsto_order.1 hHasSumF).1 z hz
      rw [eventually_atTop] at hEv ⊢
      obtain ⟨U, hU⟩ := hEv
      refine ⟨U.biUnion Finsupp.support, fun S hS ↦ lt_of_lt_of_le (hU U le_rfl) ?_⟩
      have hS_sum := hasSum_finsupp_supported hr0 hr1 S
      let emb : { e // e ∈ U } ↪ { e : MonicIrredPoly F →₀ ℕ // e.support ⊆ S } :=
        ⟨fun x ↦ ⟨x.1, (Finset.subset_biUnion_of_mem Finsupp.support x.2).trans hS⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hU_eq : ∑ e ∈ U, F_term e =
          ∑ y ∈ U.attach.map emb, F_term y.1 := by
        rw [Finset.sum_map, ← Finset.sum_attach U F_term]
        rfl
      rw [hU_eq, ← hS_sum.tsum_eq]
      exact hS_sum.summable.sum_le_tsum _ (fun y _ ↦ hF_nonneg y.1)
    · have hS_sum := hasSum_finsupp_supported hr0 hr1 S
      have hle : (∏ β ∈ S, (1 - r β)⁻¹) ≤ (1 - ρ)⁻¹ := by
        refine hasSum_le_of_sum_le hS_sum fun V ↦ ?_
        have hV_eq : ∑ y ∈ V, F_term y.1 =
            ∑ e ∈ V.map ⟨Subtype.val, Subtype.val_injective⟩, F_term e :=
          (Finset.sum_map V ⟨Subtype.val, Subtype.val_injective⟩ F_term).symm
        rw [hV_eq, ← hts_F]
        exact hs_F.sum_le_tsum _ (fun _ _ ↦ hF_nonneg _)
      exact hle.trans_lt hz
  -- Step 3: Invert both sides of `HasProd (fun β ↦ (1 - r β)⁻¹) (1 - ρ)⁻¹`
  simpa only [inv_inv, r, ρ] using hHasProdInv.inv₀ (inv_ne_zero hZ_pos.ne')

/-- Multipliability of the Euler product factors `1 - 1 / p ^ (deg(β) * s)` over all monic
irreducible polynomials `β ∈ (ZMod p)[X]` for prime `p` and real `1 < s`. -/
theorem multipliable_zetaEulerFactor (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 1 < s) :
    Multipliable (fun β : MonicIrredPoly (ZMod p) ↦
      1 - 1 / (p : ℝ) ^ ((β.1.natDegree : ℝ) * s)) := by
  simpa [ZMod.card p] using (hasProd_monicIrredPoly_one_sub_rpow_card (ZMod p) hs).multipliable

/-- Negative-exponent `Real.rpow` form of `multipliable_zetaEulerFactor`. -/
theorem multipliable_zetaEulerFactor_rpow_neg (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 1 < s) :
    Multipliable (fun β : MonicIrredPoly (ZMod p) ↦
      1 - (p : ℝ) ^ (-(β.1.natDegree : ℝ) * s)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine (multipliable_zetaEulerFactor p hs).congr fun β ↦ ?_
  rw [neg_mul, Real.rpow_neg hp_pos.le, one_div]

/-- Euler product formula (`\label{lem: Zeta}`) for the zeta function of `(ZMod p)[X]`: for every
prime `p` and real `1 < s`,
`∏' β : MonicIrredPoly (ZMod p), (1 - 1 / p ^ (deg(β) * s)) = 1 - 1 / p ^ (s - 1)`. -/
theorem tprod_monicIrredPoly_one_sub_rpow (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 1 < s) :
    (∏' β : MonicIrredPoly (ZMod p), (1 - 1 / (p : ℝ) ^ ((β.1.natDegree : ℝ) * s))) =
      1 - 1 / (p : ℝ) ^ (s - 1) := by
  simpa [ZMod.card p] using (hasProd_monicIrredPoly_one_sub_rpow_card (ZMod p) hs).tprod_eq

/-- Negative-exponent `Real.rpow` form of `tprod_monicIrredPoly_one_sub_rpow`. -/
theorem tprod_monicIrredPoly_one_sub_rpow_neg (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 1 < s) :
    (∏' β : MonicIrredPoly (ZMod p), (1 - (p : ℝ) ^ (-(β.1.natDegree : ℝ) * s))) =
      1 - (p : ℝ) ^ (1 - s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have heq : (fun β : MonicIrredPoly (ZMod p) ↦ 1 - (p : ℝ) ^ (-(β.1.natDegree : ℝ) * s)) =
      fun β ↦ 1 - 1 / (p : ℝ) ^ ((β.1.natDegree : ℝ) * s) := by
    ext β; rw [neg_mul, Real.rpow_neg hp_pos.le, one_div]
  rw [heq, tprod_monicIrredPoly_one_sub_rpow p hs]
  have hrhs : (p : ℝ) ^ (1 - s) = 1 / (p : ℝ) ^ (s - 1) := by
    rw [show (1 - s : ℝ) = -(s - 1) by ring, Real.rpow_neg hp_pos.le, one_div]
  rw [hrhs]

/-- Multipliability of the integer-exponent Euler factors `1 - 1 / p ^ (deg(β) * m)` for prime `p`
and `2 ≤ m`. -/
theorem multipliable_zetaEulerFactor_nat (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    Multipliable (fun β : MonicIrredPoly (ZMod p) ↦
      1 - 1 / (p : ℝ) ^ (β.1.natDegree * m)) := by
  have hs : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  refine (multipliable_zetaEulerFactor p hs).congr fun β ↦ ?_
  rw [← Real.rpow_natCast (p : ℝ) (β.1.natDegree * m), Nat.cast_mul]

/-- Integer-exponent Euler product corollary for `2 ≤ m : ℕ`:
`∏' β : MonicIrredPoly (ZMod p), (1 - 1 / p ^ (deg(β) * m)) = 1 - 1 / p ^ (m - 1)`. -/
theorem tprod_monicIrredPoly_one_sub_pow (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    (∏' β : MonicIrredPoly (ZMod p), (1 - 1 / (p : ℝ) ^ (β.1.natDegree * m))) =
      1 - 1 / (p : ℝ) ^ (m - 1) := by
  have hs : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have heq : (fun β : MonicIrredPoly (ZMod p) ↦ 1 - 1 / (p : ℝ) ^ (β.1.natDegree * m)) =
      fun β ↦ 1 - 1 / (p : ℝ) ^ ((β.1.natDegree : ℝ) * (m : ℝ)) := by
    ext β; rw [← Real.rpow_natCast (p : ℝ) (β.1.natDegree * m), Nat.cast_mul]
  rw [heq, tprod_monicIrredPoly_one_sub_rpow p hs]
  have hm_sub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm_sub, Real.rpow_natCast]

end Papers.arxiv_2603_26932

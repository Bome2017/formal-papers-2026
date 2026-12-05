module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Dobák, Eion Mulrenin, "Recursive
   upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey
   numbers", arXiv:2605.16607, https://arxiv.org/abs/2605.16607. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16607.OnlineBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantitative Tower Bounds, Erdős–Rado Improvements, and Open Problem 7

Formalization of the base-`2` exponential tower function, Corollary 2 (explicit diagonal tower
bound for hypergraph Ramsey numbers), Corollary 3 (both the general $q$-color and two-color
recursive improvements over the Erdős–Rado stepping-down inequality), and the conditional
step-down consequence of Problem 7 from Sections 1, 3, and 4 of `arXiv:2605.16607`, verified
under standard Lean axioms:

1. **Exponential tower function**:
   `tower`, `tower_def`, `tower_zero`, `tower_succ`, `tower_monotone`, `tower_nonneg`, and
   `tower_pos`.
2. **Quantitative diagonal tower bound (Corollary 2)**:
   `hypergraphRamsey₂_le_tower_explicit` and `cor_quantitative_bound`.
3. **Multicolor and two-color Erdős–Rado improvements (Corollary 3)**:
   `le_hypergraphRamsey_of_le`, `one_add_le_rpow_two`, `one_add_le_rpow_of_three_le`,
   `cor_recursive_improvement_multicolor`, and `cor_recursive_improvement`.
4. **Open Problem 7 and conditional step-down improvement**:
   `problem7_iff_vertexOnlineSubbinomialConjecture` and
   `hypergraphRamsey₂_sub_erdos_rado_of_subbinomial`.
5. **Intended-domain non-vacuity checks**:
   `cor_quantitative_bound_witness` and `cor_recursive_improvement_witness`.

## Main declarations

- `tower`, `tower_def`, `tower_zero`, `tower_succ`, `tower_monotone`, `tower_nonneg`,
  `tower_pos`: base-`2` exponential tower function and basic properties.
- `hypergraphRamsey₂_le_tower_explicit`, `cor_quantitative_bound`: explicit and asymptotic
  diagonal hypergraph Ramsey tower bounds.
- `le_hypergraphRamsey_of_le`, `one_add_le_rpow_two`, `one_add_le_rpow_of_three_le`,
  `cor_recursive_improvement_multicolor`, `cor_recursive_improvement`: $q$-color and two-color
  Erdős–Rado recursive dichotomy bounds.
- `problem7_iff_vertexOnlineSubbinomialConjecture`,
  `hypergraphRamsey₂_sub_erdos_rado_of_subbinomial`: characterization of Problem 7 via
  `Finset.VertexOnlineSubbinomialConjecture` and conditional sub-Erdős–Rado upper bound.
- `cor_quantitative_bound_witness`, `cor_recursive_improvement_witness`: concrete non-degenerate
  intended-domain instantiations.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2605.16607`):
- Section 1 (`T_i(x)`): `tower`, `tower_def`, `tower_zero`, `tower_succ`, `tower_monotone`,
  `tower_nonneg`, `tower_pos`
- Corollary 2: `hypergraphRamsey₂_le_tower_explicit`,
  `cor_quantitative_bound`
- Section 3: `le_hypergraphRamsey_of_le`,
  `one_add_le_rpow_two`, `one_add_le_rpow_of_three_le`, `cor_recursive_improvement_multicolor`
- Corollary 3: `cor_recursive_improvement`
- Section 4 Problem 7: `problem7_iff_vertexOnlineSubbinomialConjecture`,
  `hypergraphRamsey₂_sub_erdos_rado_of_subbinomial`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16607

/-! ### 1. Exponential Tower Function -/

/-- Base-`2` exponential tower function `T_i(x)`, defined recursively by
`T_0(x) = x` and `T_{i + 1}(x) = 2 ^ (T_i(x))`. -/
noncomputable def tower : ℕ → ℝ → ℝ
  | 0, x => x
  | i + 1, x => (2 : ℝ) ^ tower i x

/-- Definitional unfolding of `tower`. -/
lemma tower_def (i : ℕ) (x : ℝ) :
    tower i x = match i with | 0 => x | j + 1 => (2 : ℝ) ^ tower j x := by
  cases i <;> rfl

/-- Base case `tower 0 x = x` of the exponential tower function. -/
@[simp]
theorem tower_zero (x : ℝ) : tower 0 x = x := by rfl

/-- Recursive step `tower (i + 1) x = (2 : ℝ) ^ tower i x` of the exponential tower function. -/
@[simp]
theorem tower_succ (i : ℕ) (x : ℝ) : tower (i + 1) x = (2 : ℝ) ^ tower i x := by rfl

/-- Monotonicity of `tower i` in its argument `x`. -/
theorem tower_monotone (i : ℕ) {x y : ℝ} (hxy : x ≤ y) : tower i x ≤ tower i y := by
  induction i with
  | zero => simpa using hxy
  | succ i ih =>
    simp only [tower_succ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ih

/-- Nonnegativity of `tower i x` when `0 ≤ x`. -/
theorem tower_nonneg {i : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tower i x := by
  cases i with
  | zero => simpa using hx
  | succ i =>
    rw [tower_succ]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le

/-- Positivity of `tower i x` when `0 < x`. -/
theorem tower_pos {i : ℕ} {x : ℝ} (hx : 0 < x) : 0 < tower i x := by
  cases i with
  | zero => simpa using hx
  | succ i =>
    rw [tower_succ]
    exact Real.rpow_pos_of_pos (by norm_num) _

private lemma tower_add (i j : ℕ) (x : ℝ) : tower i (tower j x) = tower (i + j) x := by
  induction i with
  | zero => simp
  | succ i ih => rw [tower_succ, ih, Nat.succ_add, tower_succ]

private lemma tower_two_rpow (i : ℕ) (x : ℝ) : tower i ((2 : ℝ) ^ x) = tower (i + 1) x := by
  calc tower i ((2 : ℝ) ^ x)
      = tower i (tower 1 x) := by rw [tower_succ, tower_zero]
    _ = tower (i + 1) x := tower_add i 1 x

/-! ### 2. Quantitative Diagonal Tower Bound -/

private lemma le_two_pow_two_mul_sub_four {M : ℕ} (hM : 3 ≤ M) : M ≤ 2 ^ (2 * M - 4) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 1 ≤ 2 ^ (2 * m - 4) := Nat.one_le_pow _ 2 (by omega)
    have hexp : 2 * (m + 1) - 4 = (2 * m - 4) + 2 := by omega
    rw [hexp, pow_add]
    omega

private lemma logb_two_add_four_le {M : ℕ} (hM : 3 ≤ M) :
    Real.logb 2 (M : ℝ) + 4 ≤ 2 * (M : ℝ) := by
  have hnat : (M : ℝ) ≤ (2 : ℝ) ^ (2 * (M : ℝ) - 4) := by
    have hle : (M : ℝ) ≤ ((2 ^ (2 * M - 4) : ℕ) : ℝ) := by
      exact_mod_cast le_two_pow_two_mul_sub_four hM
    have hcast : ((2 * M - 4 : ℕ) : ℝ) = 2 * (M : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ 2 * M)]
      push_cast
      ring
    calc (M : ℝ)
        ≤ ((2 ^ (2 * M - 4) : ℕ) : ℝ) := hle
      _ = (2 : ℝ) ^ (2 * M - 4) := by push_cast; rfl
      _ = (2 : ℝ) ^ ((2 * M - 4 : ℕ) : ℝ) := (Real.rpow_natCast 2 (2 * M - 4)).symm
      _ = (2 : ℝ) ^ (2 * (M : ℝ) - 4) := by rw [hcast]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hMpos).mpr hnat
  linarith

/-- Explicit quantitative tower upper bound for diagonal hypergraph Ramsey numbers: for
`3 ≤ k < t`, letting `U := 2 * (t : ℝ) * (((2 * (t - k + 1)).choose (t - k + 1) : ℕ) : ℝ)`, we
have `(Finset.hypergraphRamsey₂ k t t : ℝ) ≤ tower (k - 2) (U + Real.logb 2 U + 4)`. -/
theorem hypergraphRamsey₂_le_tower_explicit {k t : ℕ} (hk : 3 ≤ k) (ht : k < t) :
    let U : ℝ := 2 * (t : ℝ) * (((2 * (t - k + 1)).choose (t - k + 1) : ℕ) : ℝ)
    (Finset.hypergraphRamsey₂ k t t : ℝ) ≤ tower (k - 2) (U + Real.logb 2 U + 4) := by
  intro U
  let M : ℕ → ℕ := fun j ↦ Finset.vertexOnlineRamsey₂ j (t - k + j) (t - k + j)
  have hM_ge3 : ∀ j, 2 ≤ j → j ≤ k - 1 → 3 ≤ M j := by
    intro j hj1 hj2
    have hlo := Finset.le_vertexOnlineRamsey₂_of_lt (by omega : 1 ≤ j)
      (by omega : j < t - k + j) (by omega : j < t - k + j)
    have hmax : max (t - k + j) (t - k + j) = t - k + j := max_self _
    dsimp only [M]
    omega
  have hind : ∀ d ≤ k - 3,
      (Finset.hypergraphRamsey₂ k t t : ℝ) ≤
        tower (d + 1) ((M (k - 1 - d) : ℝ) + Real.logb 2 (M (k - 1 - d) : ℝ) + 4) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_zero]
      have hram := hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂
        (by omega : 2 ≤ k) ht ht
      have hMeq : Finset.vertexOnlineRamsey₂ (k - 1) (t - 1) (t - 1) = M (k - 1) := by
        dsimp only [M]
        rw [show t - k + (k - 1) = t - 1 by omega]
      rw [hMeq] at hram
      have hMk1 : t - 1 ≤ M (k - 1) := by
        have hlo := Finset.le_vertexOnlineRamsey₂_of_lt (by omega : 1 ≤ k - 1)
          (by omega : k - 1 < t - 1) (by omega : k - 1 < t - 1)
        have hteq : t - k + (k - 1) = t - 1 := by omega
        dsimp only [M]
        rw [hteq]
        simpa using hlo
      have hk2_le : k - 2 ≤ 2 ^ M (k - 1) :=
        (by omega : k - 2 ≤ t - 1).trans (hMk1.trans Nat.lt_two_pow_self.le)
      have hnat : Finset.hypergraphRamsey₂ k t t ≤ 2 ^ (M (k - 1) + 1) := by
        have h2 : 2 ^ M (k - 1) + k - 2 ≤ 2 ^ M (k - 1) + 2 ^ M (k - 1) := by omega
        calc Finset.hypergraphRamsey₂ k t t
            ≤ 2 ^ M (k - 1) + k - 2 := hram
          _ ≤ 2 ^ M (k - 1) + 2 ^ M (k - 1) := h2
          _ = 2 ^ (M (k - 1) + 1) := by rw [pow_succ]; ring
      have hreal : (Finset.hypergraphRamsey₂ k t t : ℝ) ≤ (2 : ℝ) ^ ((M (k - 1) : ℝ) + 1) := by
        have hcast : (Finset.hypergraphRamsey₂ k t t : ℝ) ≤ ((2 ^ (M (k - 1) + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        calc (Finset.hypergraphRamsey₂ k t t : ℝ)
            ≤ ((2 ^ (M (k - 1) + 1) : ℕ) : ℝ) := hcast
          _ = (2 : ℝ) ^ (M (k - 1) + 1) := by push_cast; rfl
          _ = (2 : ℝ) ^ ((M (k - 1) + 1 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
          _ = (2 : ℝ) ^ ((M (k - 1) : ℝ) + 1) := by push_cast; rfl
      have hM3 : 3 ≤ M (k - 1) := hM_ge3 (k - 1) (by omega) le_rfl
      have hlog_nn : 0 ≤ Real.logb 2 (M (k - 1) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ M (k - 1)))
      have hexp : (M (k - 1) : ℝ) + 1 ≤
          (M (k - 1) : ℝ) + Real.logb 2 (M (k - 1) : ℝ) + 4 := by
        linarith
      rw [tower_succ, tower_zero]
      exact hreal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    | succ d ih =>
      have hih := ih (by omega)
      set j := k - 1 - d
      have hj3 : 3 ≤ j := by omega
      have hjk : j ≤ k - 1 := by omega
      have hj1_ge : 2 ≤ j - 1 := by omega
      have hj1_le : j - 1 ≤ k - 1 := by omega
      have hj_eq : k - 1 - (d + 1) = j - 1 := by omega
      rw [hj_eq]
      have hM_step : M j ≤ M (j - 1) * 2 ^ M (j - 1) := by
        have hmul := vertexOnlineRamsey₂_le_mul_two_pow (k := j) (s := t - k + j) (t := t - k + j)
          (by omega) (by omega) (by omega)
        have hteq : t - k + j - 1 = t - k + (j - 1) := by omega
        dsimp only [M]
        rwa [hteq] at hmul
      have hMj3 : 3 ≤ M j := hM_ge3 j (by omega) hjk
      have hMj1_3 : 3 ≤ M (j - 1) := hM_ge3 (j - 1) hj1_ge hj1_le
      have hlog_j := logb_two_add_four_le hMj3
      have h4M_j : (M j : ℝ) + Real.logb 2 (M j : ℝ) + 4 ≤ 4 * (M j : ℝ) := by
        have hpos : (0 : ℝ) ≤ (M j : ℝ) := Nat.cast_nonneg _
        linarith
      have hmul_real : 4 * (M j : ℝ) ≤ 4 * (M (j - 1) : ℝ) * (2 : ℝ) ^ (M (j - 1) : ℝ) := by
        have hnat_r : (M j : ℝ) ≤ (M (j - 1) : ℝ) * (2 : ℝ) ^ (M (j - 1) : ℕ) := by
          exact_mod_cast hM_step
        calc 4 * (M j : ℝ)
            ≤ 4 * ((M (j - 1) : ℝ) * (2 : ℝ) ^ (M (j - 1) : ℕ)) := by linarith
          _ = 4 * (M (j - 1) : ℝ) * (2 : ℝ) ^ (M (j - 1) : ℝ) := by
            rw [Real.rpow_natCast]; ring
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hMj1_pos : (0 : ℝ) < (M (j - 1) : ℝ) := by
        exact_mod_cast (by omega : 0 < M (j - 1))
      have hpow_eq : 4 * (M (j - 1) : ℝ) * (2 : ℝ) ^ (M (j - 1) : ℝ) =
          (2 : ℝ) ^ ((M (j - 1) : ℝ) + Real.logb 2 (M (j - 1) : ℝ) + 2) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4]
        nth_rw 1 [← Real.rpow_logb h2pos (by norm_num : (2 : ℝ) ≠ 1) hMj1_pos]
        rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
        ring_nf
      have hpow_le :
          (2 : ℝ) ^ ((M (j - 1) : ℝ) + Real.logb 2 (M (j - 1) : ℝ) + 2) ≤
            (2 : ℝ) ^ ((M (j - 1) : ℝ) + Real.logb 2 (M (j - 1) : ℝ) + 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hstep : (M j : ℝ) + Real.logb 2 (M j : ℝ) + 4 ≤
          (2 : ℝ) ^ ((M (j - 1) : ℝ) + Real.logb 2 (M (j - 1) : ℝ) + 4) :=
        h4M_j.trans (hmul_real.trans (hpow_eq ▸ hpow_le))
      have htower := tower_monotone (d + 1) hstep
      have hshift :
          tower (d + 1) ((2 : ℝ) ^ ((M (j - 1) : ℝ) + Real.logb 2 (M (j - 1) : ℝ) + 4)) =
            tower (d + 1 + 1) ((M (j - 1) : ℝ) + Real.logb 2 (M (j - 1) : ℝ) + 4) :=
        tower_two_rpow (d + 1) _
      exact hih.trans (htower.trans_eq hshift)
  have hbase := hind (k - 3) le_rfl
  rw [show k - 3 + 1 = k - 2 by omega, show k - 1 - (k - 3) = 2 by omega] at hbase
  have hM2_le : M 2 ≤ 2 * t * (2 * (t - k + 1)).choose (t - k + 1) := by
    have hcfs := Finset.vertexOnlineRamsey₂_two_le_cfs (s := t - k + 2) (t := t - k + 2)
      (by omega) (by omega) (by omega)
    have hM2_eq : M 2 = Finset.vertexOnlineRamsey₂ 2 (t - k + 2) (t - k + 2) := rfl
    have he1 : t - k + 2 + (t - k + 2) - 4 = 2 * (t - k) := by omega
    have he2 : t - k + 2 + (t - k + 2) - 2 = 2 * (t - k + 1) := by omega
    have he3 : t - k + 2 - 1 = t - k + 1 := by omega
    rw [← hM2_eq, he1, he2, he3] at hcfs
    have hmul_le : 2 * (t - k) * (2 * (t - k + 1)).choose (t - k + 1) ≤
        2 * t * (2 * (t - k + 1)).choose (t - k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact hcfs.trans hmul_le
  have hM2_real : (M 2 : ℝ) ≤ U := by
    dsimp only [U]
    exact_mod_cast hM2_le
  have hM2_pos : (0 : ℝ) < (M 2 : ℝ) := by
    have h3 : 3 ≤ M 2 := hM_ge3 2 (by omega) (by omega)
    exact_mod_cast (by omega : 0 < M 2)
  have hlog_le : Real.logb 2 (M 2 : ℝ) ≤ Real.logb 2 U :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hM2_pos hM2_real
  exact hbase.trans (tower_monotone (k - 2) (by linarith))

/-- Asymptotic diagonal hypergraph Ramsey tower bound: for `3 ≤ k`, there exists a nonnegative
error sequence `ε : ℕ → ℝ` tending to `0` as `t → ∞` such that for all `k < t`,
`(hypergraphRamsey₂ k t t : ℝ) ≤ tower (k - 2) ((1 + ε t) * (2 * t * choose (2 * (t - k + 1))
(t - k + 1)))`. -/
theorem cor_quantitative_bound {k : ℕ} (hk : 3 ≤ k) :
    ∃ ε : ℕ → ℝ, (∀ t, k < t → 0 ≤ ε t) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ t, k < t →
        (Finset.hypergraphRamsey₂ k t t : ℝ) ≤
          tower (k - 2)
            ((1 + ε t) * (2 * (t : ℝ) * (((2 * (t - k + 1)).choose (t - k + 1) : ℕ) : ℝ))) := by
  let U : ℕ → ℝ := fun t ↦ 2 * (t : ℝ) * (((2 * (t - k + 1)).choose (t - k + 1) : ℕ) : ℝ)
  let ε : ℕ → ℝ := fun t ↦ (Real.logb 2 (U t) + 4) / U t
  have hU_ge : ∀ t, k < t → 2 * (t : ℝ) ≤ U t := by
    intro t ht
    have hch : 1 ≤ (2 * (t - k + 1)).choose (t - k + 1) := Nat.choose_pos (by omega)
    have hch_r : (1 : ℝ) ≤ (((2 * (t - k + 1)).choose (t - k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hch
    have ht_nn : (0 : ℝ) ≤ 2 * (t : ℝ) := by positivity
    dsimp only [U]
    nlinarith
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro t ht
    have hge8 : (8 : ℝ) ≤ U t := by
      have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 4 ≤ t)
      linarith [hU_ge t ht]
    have hlog_nn : 0 ≤ Real.logb 2 (U t) := Real.logb_nonneg (by norm_num) (by linarith)
    dsimp only [ε]
    positivity
  · have hU_top : Filter.Tendsto U Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          tendsto_natCast_atTop_atTop).eventually_ge_atTop M)
      refine Filter.eventually_atTop.mpr ⟨max N (k + 1), fun t ht ↦ ?_⟩
      exact (hN t (le_trans (le_max_left _ _) ht)).trans
        (hU_ge t (by have := le_max_right N (k + 1); omega))
    have hreal : Filter.Tendsto (fun x : ℝ ↦ (Real.logb 2 x + 4) / x) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero
      have h2 : Filter.Tendsto (fun x : ℝ ↦ (4 : ℝ) / x) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr fun x ↦ ?_
      rw [add_div]
    simpa only [ε, Function.comp_def] using hreal.comp hU_top
  · intro t ht
    have hU_pos : 0 < U t := by
      have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 4 ≤ t)
      linarith [hU_ge t ht]
    have hexp : (1 + ε t) * U t = U t + Real.logb 2 (U t) + 4 := by
      dsimp only [ε]
      field_simp [hU_pos.ne']
      ring
    simpa only [U, hexp] using hypergraphRamsey₂_le_tower_explicit hk ht

/-! ### 3. Multicolor and Two-Color Erdős–Rado Improvements -/

/-- Trivial lower bound on multicolor hypergraph Ramsey numbers: if every color threshold
satisfies `k ≤ t c'`, then every `t c` is at most `hypergraphRamsey k t`. -/
theorem le_hypergraphRamsey_of_le {k : ℕ} {κ : Type*} [Finite κ] {t : κ → ℕ}
    (ht : ∀ c', k ≤ t c') (c : κ) : t c ≤ Finset.hypergraphRamsey k t := by
  obtain ⟨i, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp
    (Finset.isHypergraphRamsey_hypergraphRamsey k t)
    (fun _ : {e : Finset (Fin (Finset.hypergraphRamsey k t)) // e.card = k} ↦ c)
  obtain ⟨e, heS, hek⟩ := Finset.exists_subset_card_eq ((ht i).trans_eq hScard.symm)
  have hci : c = i := Finset.isUniformMono_iff.mp hSmono e hek heS
  subst hci
  calc t c
      = S.card := hScard.symm
    _ ≤ Fintype.card (Fin (Finset.hypergraphRamsey k t)) := S.card_le_univ
    _ = Finset.hypergraphRamsey k t := Fintype.card_fin _

/-- Exponential absorption bound for base `q ≥ 2`: `1 + v ≤ q ^ (2 * v)` for all `0 ≤ v`. -/
theorem one_add_le_rpow_two {q v : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v) :
    1 + v ≤ q ^ (2 * v) := by
  have hexp_le : Real.exp 1 ≤ q ^ 2 := by
    have hq4 : (4 : ℝ) ≤ q ^ 2 := by nlinarith
    linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ v ≤ (q ^ 2) ^ v :=
    Real.rpow_le_rpow (Real.exp_pos 1).le hexp_le hv
  have hq2_eq : (q ^ 2) ^ v = q ^ (2 * v) := by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul (by linarith)]
    norm_num
  calc 1 + v
      = v + 1 := add_comm 1 v
    _ ≤ Real.exp v := Real.add_one_le_exp v
    _ = (Real.exp 1) ^ v := by rw [← Real.exp_mul, one_mul]
    _ ≤ (q ^ 2) ^ v := hpow
    _ = q ^ (2 * v) := hq2_eq

/-- Exponential absorption bound for base `R ≥ 3`: `1 + u ≤ R ^ u` for all `0 ≤ u`. -/
theorem one_add_le_rpow_of_three_le {R u : ℝ} (hR : 3 ≤ R) (hu : 0 ≤ u) :
    1 + u ≤ R ^ u := by
  have hle : Real.exp 1 ≤ R := by linarith [Real.exp_one_lt_d9]
  calc 1 + u
      = u + 1 := add_comm 1 u
    _ ≤ Real.exp u := Real.add_one_le_exp u
    _ = (Real.exp 1) ^ u := by rw [← Real.exp_mul, one_mul]
    _ ≤ R ^ u := Real.rpow_le_rpow (Real.exp_pos 1).le hle hu

/-- Multicolor Erdős–Rado recursive dichotomy (holds for all `0 < δ`, in particular `δ ∈ (0, 1]`):
there exists a nonnegative error function `ε : (κ → ℕ) → ℝ` tending to `0` as `Finset.univ.sup t →
∞` subject to `∀ c, k < t c`, such that for every `t` with `∀ c, k < t c`, either
`hypergraphRamsey k t` improves upon the Erdős–Rado bound by factor `1 / (δ * k)` in the exponent
or `hypergraphRamsey (k + 1) (fun c ↦ t c + 1)` drops from `q ^ ((R.choose k))` to
`q ^ (R ^ ((1 + ε t) * δ * k))`. -/
theorem cor_recursive_improvement_multicolor {κ : Type*} [Fintype κ] [Nontrivial κ] {k : ℕ}
    (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : (κ → ℕ) → ℝ,
      (∀ t, (∀ c, k < t c) → 0 ≤ ε t) ∧
      Filter.Tendsto ε
        (Filter.comap (fun t : κ → ℕ ↦ Finset.univ.sup t) Filter.atTop ⊓
          Filter.principal {t : κ → ℕ | ∀ c, k < t c})
        (nhds 0) ∧
      ∀ t : κ → ℕ, (∀ c, k < t c) →
        (Finset.hypergraphRamsey k t : ℝ) ≤
          (Fintype.card κ : ℝ) ^
            (((Finset.hypergraphRamsey (k - 1) (fun c ↦ t c - 1)).choose (k - 1) : ℝ) /
              (δ * (k : ℝ))) ∨
        (Finset.hypergraphRamsey (k + 1) (fun c ↦ t c + 1) : ℝ) ≤
          (Fintype.card κ : ℝ) ^
            ((Finset.hypergraphRamsey k t : ℝ) ^ ((1 + ε t) * δ * (k : ℝ))) := by
  let q : ℝ := (Fintype.card κ : ℝ)
  have hq_nat : 2 ≤ Fintype.card κ := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq_nat
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  let m : (κ → ℕ) → ℕ := fun t ↦ Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)
  let m' : (κ → ℕ) → ℕ := fun t ↦ Finset.vertexOnlineRamsey k t
  let ε : (κ → ℕ) → ℝ := fun t ↦
    Real.logb q (m t : ℝ) / (m t : ℝ) +
      2 * ((k - 1 : ℕ) : ℝ) / (q ^ (m' t : ℝ) * (δ * (k : ℝ)))
  have hm_ge_sup : ∀ t : κ → ℕ, (∀ c, k < t c) → Finset.univ.sup t ≤ m t + 1 := by
    intro t ht
    refine Finset.sup_le fun c _ ↦ ?_
    have hlo := Finset.le_vertexOnlineRamsey_of_lt (by omega : 1 ≤ k - 1)
      (t := fun c' ↦ t c' - 1) (fun c' ↦ by have := ht c'; omega) c
    have hc := ht c
    dsimp only [m]
    omega
  have hm'_ge_sup : ∀ t : κ → ℕ, (∀ c, k < t c) → Finset.univ.sup t ≤ m' t := by
    intro t ht
    exact Finset.sup_le fun c _ ↦ Finset.le_vertexOnlineRamsey_of_lt (by omega : 1 ≤ k) ht c
  have hm_ge2 : ∀ t : κ → ℕ, (∀ c, k < t c) → 2 ≤ m t := by
    intro t ht
    let c₀ : κ := Classical.arbitrary κ
    have hlo := Finset.le_vertexOnlineRamsey_of_lt (by omega : 1 ≤ k - 1)
      (t := fun c' ↦ t c' - 1) (fun c' ↦ by have := ht c'; omega) c₀
    have hc₀ := ht c₀
    dsimp only [m]
    omega
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro t ht
    have hm1 : (1 : ℝ) ≤ (m t : ℝ) := by exact_mod_cast (by have := hm_ge2 t ht; omega : 1 ≤ m t)
    have hlog_nn : 0 ≤ Real.logb q (m t : ℝ) := Real.logb_nonneg hq1 hm1
    have hm_nn : 0 ≤ (m t : ℝ) := by linarith
    have hk_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden_pos : 0 < q ^ (m' t : ℝ) * (δ * (k : ℝ)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      exact mul_pos (Real.rpow_pos_of_pos hq0 _) (mul_pos hδ hkpos)
    dsimp only [ε]
    exact add_nonneg (div_nonneg hlog_nn hm_nn) (div_nonneg (mul_nonneg (by norm_num) hk_nn)
      hden_pos.le)
  · set L := Filter.comap (fun t : κ → ℕ ↦ Finset.univ.sup t) Filter.atTop ⊓
      Filter.principal {t : κ → ℕ | ∀ c, k < t c}
    have hmem_prin : {t : κ → ℕ | ∀ c, k < t c} ∈ L :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hsup_top : Filter.Tendsto (fun t : κ → ℕ ↦ Finset.univ.sup t) L Filter.atTop :=
      Filter.tendsto_comap.mono_left inf_le_left
    have hm_top : Filter.Tendsto (fun t : κ → ℕ ↦ (m t : ℝ)) L Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      let N : ℕ := Nat.ceil M + 1
      filter_upwards [hsup_top.eventually_ge_atTop N, hmem_prin] with t hsup ht
      have hle : N ≤ m t + 1 := hsup.trans (hm_ge_sup t ht)
      have hceil : Nat.ceil M ≤ m t := by omega
      exact (Nat.le_ceil M).trans (by exact_mod_cast hceil)
    have hm'_top : Filter.Tendsto (fun t : κ → ℕ ↦ (m' t : ℝ)) L Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [hsup_top.eventually_ge_atTop (Nat.ceil M), hmem_prin] with t hsup ht
      exact (Nat.le_ceil M).trans (by exact_mod_cast hsup.trans (hm'_ge_sup t ht))
    have h1_real : Filter.Tendsto (fun x : ℝ ↦ Real.logb q x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := q) 1 0 1 one_ne_zero
    have h1 : Filter.Tendsto (fun t : κ → ℕ ↦ Real.logb q (m t : ℝ) / (m t : ℝ)) L (nhds 0) :=
      h1_real.comp hm_top
    have hq_pow_top : Filter.Tendsto (fun t : κ → ℕ ↦ q ^ (m' t : ℝ)) L Filter.atTop :=
      (tendsto_rpow_atTop_of_base_gt_one q hq1).comp hm'_top
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hden_top : Filter.Tendsto
        (fun t : κ → ℕ ↦ q ^ (m' t : ℝ) * (δ * (k : ℝ))) L Filter.atTop :=
      hq_pow_top.atTop_mul_const (mul_pos hδ hk_pos)
    have h2 : Filter.Tendsto
        (fun t : κ → ℕ ↦ 2 * ((k - 1 : ℕ) : ℝ) / (q ^ (m' t : ℝ) * (δ * (k : ℝ)))) L (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_top
    simpa only [ε, add_zero] using h1.add h2
  · intro t ht
    let R : ℝ := (Finset.hypergraphRamsey k t : ℝ)
    let μ : ℝ := δ * (1 + Real.logb q (m t : ℝ) / (m t : ℝ))
    have hm2 : 2 ≤ m t := hm_ge2 t ht
    have hm_pos : (0 : ℝ) < (m t : ℝ) := by exact_mod_cast (by omega : 0 < m t)
    have hm_ge1 : (1 : ℝ) ≤ (m t : ℝ) := by exact_mod_cast (by omega : 1 ≤ m t)
    have hlog_nn : 0 ≤ Real.logb q (m t : ℝ) := Real.logb_nonneg hq1 hm_ge1
    have hrel_nn : 0 ≤ Real.logb q (m t : ℝ) / (m t : ℝ) := div_nonneg hlog_nn hm_pos.le
    have hμ_pos : 0 < μ := mul_pos hδ (by linarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hμk_pos : 0 < μ * (k : ℝ) := mul_pos hμ_pos hk_pos
    have hR3 : (3 : ℝ) ≤ R := by
      let c₀ : κ := Classical.arbitrary κ
      have hc₀ := ht c₀
      have hle := le_hypergraphRamsey_of_le (fun c' ↦ (ht c').le) c₀
      dsimp only [R]
      exact_mod_cast (by omega : 3 ≤ Finset.hypergraphRamsey k t)
    have hR_nn : 0 ≤ R := by linarith
    by_cases hcase : (m' t : ℝ) ≤ R ^ (μ * (k : ℝ))
    · right
      have hram_nat : Finset.hypergraphRamsey (k + 1) (fun c ↦ t c + 1) ≤
          Fintype.card κ ^ m' t + (k - 1) := by
        have hbd := hypergraphRamsey_le_pow_vertexOnlineRamsey (k := k + 1) (κ := κ)
          (t := fun c ↦ t c + 1) (by omega) (fun c ↦ by have := ht c; omega)
        have htf : (fun c : κ ↦ (t c + 1) - 1) = t := funext fun c ↦ by omega
        rw [htf] at hbd
        change Finset.hypergraphRamsey (k + 1) (fun c ↦ t c + 1) ≤
          Fintype.card κ ^ m' t + (k + 1) - 2 at hbd
        omega
      have hram_real : (Finset.hypergraphRamsey (k + 1) (fun c ↦ t c + 1) : ℝ) ≤
          q ^ (m' t : ℝ) + ((k - 1 : ℕ) : ℝ) := by
        have hcast : (Finset.hypergraphRamsey (k + 1) (fun c ↦ t c + 1) : ℝ) ≤
            ((Fintype.card κ ^ m' t + (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hram_nat
        calc (Finset.hypergraphRamsey (k + 1) (fun c ↦ t c + 1) : ℝ)
            ≤ ((Fintype.card κ ^ m' t + (k - 1) : ℕ) : ℝ) := hcast
          _ = q ^ (m' t : ℕ) + ((k - 1 : ℕ) : ℝ) := by push_cast; rfl
          _ = q ^ (m' t : ℝ) + ((k - 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      have hqm_pos : 0 < q ^ (m' t : ℝ) := Real.rpow_pos_of_pos hq0 _
      let v : ℝ := ((k - 1 : ℕ) : ℝ) / q ^ (m' t : ℝ)
      have hv_nn : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) hqm_pos.le
      have hfac : q ^ (m' t : ℝ) + ((k - 1 : ℕ) : ℝ) = q ^ (m' t : ℝ) * (1 + v) := by
        dsimp only [v]
        field_simp [hqm_pos.ne']
      have habs1 : q ^ (m' t : ℝ) * (1 + v) ≤ q ^ ((m' t : ℝ) + 2 * v) := by
        calc q ^ (m' t : ℝ) * (1 + v)
            ≤ q ^ (m' t : ℝ) * q ^ (2 * v) :=
              mul_le_mul_of_nonneg_left (one_add_le_rpow_two hq2 hv_nn) hqm_pos.le
          _ = q ^ ((m' t : ℝ) + 2 * v) := (Real.rpow_add hq0 _ _).symm
      have hRpow_ge1 : 1 ≤ R ^ (μ * (k : ℝ)) :=
        Real.one_le_rpow (by linarith) hμk_pos.le
      have h2v_nn : 0 ≤ 2 * v := by positivity
      have hexp1 : (m' t : ℝ) + 2 * v ≤ R ^ (μ * (k : ℝ)) * (1 + 2 * v) := by
        have h2v_le : 2 * v ≤ R ^ (μ * (k : ℝ)) * (2 * v) :=
          le_mul_of_one_le_left h2v_nn hRpow_ge1
        linarith
      have habs2 : R ^ (μ * (k : ℝ)) * (1 + 2 * v) ≤ R ^ ((1 + ε t) * δ * (k : ℝ)) := by
        calc R ^ (μ * (k : ℝ)) * (1 + 2 * v)
            ≤ R ^ (μ * (k : ℝ)) * R ^ (2 * v) :=
              mul_le_mul_of_nonneg_left (one_add_le_rpow_of_three_le hR3 h2v_nn)
                (Real.rpow_nonneg hR_nn _)
          _ = R ^ (μ * (k : ℝ) + 2 * v) := (Real.rpow_add (by linarith) _ _).symm
          _ = R ^ ((1 + ε t) * δ * (k : ℝ)) := by
              congr 1
              dsimp only [μ, ε, v]
              field_simp [hδ.ne', hk_pos.ne', hqm_pos.ne']
              ring
      have hfinal_exp : (m' t : ℝ) + 2 * v ≤ R ^ ((1 + ε t) * δ * (k : ℝ)) :=
        hexp1.trans habs2
      exact hram_real.trans ((hfac.symm ▸ habs1).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hfinal_exp))
    · left
      have hlt : R ^ (μ * (k : ℝ)) < (m' t : ℝ) := lt_of_not_ge hcase
      have hm'_nn : 0 ≤ (m' t : ℝ) := Nat.cast_nonneg _
      have hR_le_inv : R ≤ (m' t : ℝ) ^ (μ * (k : ℝ))⁻¹ :=
        (Real.le_rpow_inv_iff_of_pos hR_nn hm'_nn hμk_pos).mpr hlt.le
      have honline := vertexOnlineRamsey_le_rpow_logb hk ht
      change (m' t : ℝ) ≤ q ^ ((m t : ℝ) + Real.logb q (m t : ℝ)) at honline
      have hm'_inv_le : (m' t : ℝ) ^ (μ * (k : ℝ))⁻¹ ≤
          (q ^ ((m t : ℝ) + Real.logb q (m t : ℝ))) ^ (μ * (k : ℝ))⁻¹ :=
        Real.rpow_le_rpow hm'_nn honline (inv_nonneg.mpr hμk_pos.le)
      have hrpow_eq : (q ^ ((m t : ℝ) + Real.logb q (m t : ℝ))) ^ (μ * (k : ℝ))⁻¹ =
          q ^ ((m t : ℝ) / (δ * (k : ℝ))) := by
        rw [← Real.rpow_mul hq0.le]
        congr 1
        dsimp only [μ]
        have hpos_fac : 0 < 1 + Real.logb q (m t : ℝ) / (m t : ℝ) := by linarith
        field_simp [hδ.ne', hk_pos.ne', hm_pos.ne', hpos_fac.ne']
      have hm_choose : m t ≤
          (Finset.hypergraphRamsey (k - 1) (fun c ↦ t c - 1)).choose (k - 1) :=
        Finset.vertexOnlineRamsey_le_choose_hypergraphRamsey (by omega : 1 ≤ k - 1) _
      have hexp_le : (m t : ℝ) / (δ * (k : ℝ)) ≤
          ((Finset.hypergraphRamsey (k - 1) (fun c ↦ t c - 1)).choose (k - 1) : ℝ) /
            (δ * (k : ℝ)) := by
        have hm_choose_r : (m t : ℝ) ≤
            ((Finset.hypergraphRamsey (k - 1) (fun c ↦ t c - 1)).choose (k - 1) : ℝ) := by
          exact_mod_cast hm_choose
        exact div_le_div_of_nonneg_right hm_choose_r (mul_pos hδ hk_pos).le
      exact hR_le_inv.trans (hm'_inv_le.trans (hrpow_eq ▸
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le))

/-- Two-color Erdős–Rado recursive dichotomy (holds for all `0 < δ`, in particular `δ ∈ (0, 1]`):
for `2 ≤ k` and `0 < δ`, there exists a nonnegative error function `ε : ℕ × ℕ → ℝ` tending to `0`
as `t → ∞` subject to `k < s ≤ t`, such that either `hypergraphRamsey₂ k s t ≤ 2 ^ (choose
(hypergraphRamsey₂ (k - 1) (t - 1) (s - 1)) (k - 1) / (δ * k))` or
`hypergraphRamsey₂ (k + 1) (s + 1) (t + 1) ≤ 2 ^ (hypergraphRamsey₂ k s t ^ ((1 + ε (s, t)) * δ
* k))`. -/
theorem cor_recursive_improvement {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℕ × ℕ → ℝ,
      (∀ s t, k < s → s ≤ t → 0 ≤ ε (s, t)) ∧
      Filter.Tendsto ε
        (Filter.comap Prod.snd Filter.atTop ⊓
          Filter.principal {p : ℕ × ℕ | k < p.1 ∧ p.1 ≤ p.2})
        (nhds 0) ∧
      ∀ s t, k < s → s ≤ t →
        (Finset.hypergraphRamsey₂ k s t : ℝ) ≤
          (2 : ℝ) ^
            (((Finset.hypergraphRamsey₂ (k - 1) (t - 1) (s - 1)).choose (k - 1) : ℝ) /
              (δ * (k : ℝ))) ∨
        (Finset.hypergraphRamsey₂ (k + 1) (s + 1) (t + 1) : ℝ) ≤
          (2 : ℝ) ^ ((Finset.hypergraphRamsey₂ k s t : ℝ) ^ ((1 + ε (s, t)) * δ * (k : ℝ))) := by
  obtain ⟨ε₂, hnn, hlim, hbd⟩ :=
    cor_recursive_improvement_multicolor (κ := Fin 2) hk hδ
  let φ : ℕ × ℕ → Fin 2 → ℕ := fun p ↦ Fin.cases p.1 (fun _ : Fin 1 ↦ p.2)
  have hlt_all : ∀ s t, k < s → s ≤ t → ∀ c : Fin 2, k < φ (s, t) c := by
    intro s t hs hst ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hs
    | 1, _ => exact lt_of_lt_of_le hs hst
  refine ⟨fun p ↦ ε₂ (φ p), ?_, ?_, ?_⟩
  · intro s t hs hst
    exact hnn (φ (s, t)) (hlt_all s t hs hst)
  · set L₂ := Filter.comap Prod.snd Filter.atTop ⊓
      Filter.principal {p : ℕ × ℕ | k < p.1 ∧ p.1 ≤ p.2}
    set Lq := Filter.comap (fun t : Fin 2 → ℕ ↦ Finset.univ.sup t) Filter.atTop ⊓
      Filter.principal {t : Fin 2 → ℕ | ∀ c, k < t c}
    have hφ_tend : Filter.Tendsto φ L₂ Lq := by
      refine Filter.tendsto_inf.mpr ⟨?_, ?_⟩
      · rw [Filter.tendsto_comap_iff]
        have hsnd : Filter.Tendsto Prod.snd L₂ Filter.atTop :=
          Filter.tendsto_comap.mono_left inf_le_left
        refine hsnd.congr' ?_
        filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p ⟨_, hp12⟩
        have hsup : Finset.univ.sup (φ p) = p.2 := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup_le fun ⟨i, hi⟩ _ ↦ ?_
            match i, hi with
            | 0, _ => exact hp12
            | 1, _ => exact le_rfl
          · exact Finset.le_sup (f := φ p) (Finset.mem_univ (1 : Fin 2))
        exact hsup.symm
      · rw [Filter.tendsto_principal]
        filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with p ⟨hp1, hp12⟩
        exact hlt_all p.1 p.2 hp1 hp12
    exact hlim.comp hφ_tend
  · intro s t hs hst
    have hstep := hbd (φ (s, t)) (hlt_all s t hs hst)
    have hcard : (Fintype.card (Fin 2) : ℝ) = (2 : ℝ) := by norm_num
    have hk_eq : Finset.hypergraphRamsey k (φ (s, t)) = Finset.hypergraphRamsey₂ k s t :=
      Finset.hypergraphRamsey_fin_two k s t
    have hsub_eq : Finset.hypergraphRamsey (k - 1) (fun c ↦ φ (s, t) c - 1) =
        Finset.hypergraphRamsey₂ (k - 1) (t - 1) (s - 1) := by
      have hfn : (fun c : Fin 2 ↦ φ (s, t) c - 1) =
          Fin.cases (s - 1) (fun _ : Fin 1 ↦ t - 1) := by
        ext ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hfn, Finset.hypergraphRamsey_fin_two, Finset.hypergraphRamsey₂_comm]
    have hadd_eq : Finset.hypergraphRamsey (k + 1) (fun c ↦ φ (s, t) c + 1) =
        Finset.hypergraphRamsey₂ (k + 1) (s + 1) (t + 1) := by
      have hfn : (fun c : Fin 2 ↦ φ (s, t) c + 1) =
          Fin.cases (s + 1) (fun _ : Fin 1 ↦ t + 1) := by
        ext ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hfn, Finset.hypergraphRamsey_fin_two]
    simpa only [hcard, hk_eq, hsub_eq, hadd_eq] using hstep

/-! ### 4. Open Problem 7 and Conditional Step-Down Improvement -/

/-- Equivalence between the asymptotic sub-binomial vertex online Ramsey growth condition
(`vertexOnlineRamsey₂ k t t = o((hypergraphRamsey₂ k t t).choose k)` for every `2 ≤ k`) and the
canonical open conjecture `Finset.VertexOnlineSubbinomialConjecture`. -/
theorem problem7_iff_vertexOnlineSubbinomialConjecture :
    Finset.VertexOnlineSubbinomialConjecture ↔
      ∀ k : ℕ, 2 ≤ k →
        Asymptotics.IsLittleO Filter.atTop
          (fun t : ℕ ↦ (Finset.vertexOnlineRamsey₂ k t t : ℝ))
          (fun t : ℕ ↦ (((Finset.hypergraphRamsey₂ k t t).choose k : ℕ) : ℝ)) :=
  Finset.vertexOnlineSubbinomialConjecture_iff

/-- Conditional exponential improvement over the Erdős–Rado stepping-down inequality: assuming
`Finset.VertexOnlineSubbinomialConjecture`, for every `3 ≤ k` and `0 < ε`, eventually as `t → ∞`,
`(hypergraphRamsey₂ k t t : ℝ) ≤ 2 ^ (ε * ((hypergraphRamsey₂ (k - 1) (t - 1) (t - 1)).choose
(k - 1)))`. -/
theorem hypergraphRamsey₂_sub_erdos_rado_of_subbinomial
    (h : Finset.VertexOnlineSubbinomialConjecture) {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop,
      (Finset.hypergraphRamsey₂ k t t : ℝ) ≤
        (2 : ℝ) ^
          (ε * (((Finset.hypergraphRamsey₂ (k - 1) (t - 1) (t - 1)).choose (k - 1) : ℕ) : ℝ)) :=
  by
  have hlo_o := Finset.isLittleO_vertexOnlineRamsey₂_of_vertexOnlineSubbinomialConjecture h
    (by omega : 2 ≤ k - 1)
  have hsub_top : Filter.Tendsto (fun t : ℕ ↦ t - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    exact Filter.eventually_atTop.mpr ⟨N + 1, fun t ht ↦ by omega⟩
  have hshift := hlo_o.comp_tendsto hsub_top
  have hev_o := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hshift (half_pos hε))
  obtain ⟨N₁, hN₁⟩ := hev_o
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((Filter.Tendsto.const_mul_atTop (half_pos hε)
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * ((k - 2 : ℕ) : ℝ)))
  refine Filter.eventually_atTop.mpr ⟨max (max N₁ (N₂ + 1)) (k + 1), fun t ht ↦ ?_⟩
  have ht1 : N₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2 : N₂ ≤ t - 1 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    omega
  have htk : k < t := by
    have := (le_max_right (max N₁ (N₂ + 1)) (k + 1)).trans ht
    omega
  let m : ℕ := Finset.vertexOnlineRamsey₂ (k - 1) (t - 1) (t - 1)
  let C : ℕ := (Finset.hypergraphRamsey₂ (k - 1) (t - 1) (t - 1)).choose (k - 1)
  have hbd_o : (m : ℝ) ≤ (ε / 2) * (C : ℝ) := by
    have hnorm := hN₁ t ht1
    simpa only [Function.comp_def, Real.norm_natCast] using hnorm
  have hram : Finset.hypergraphRamsey₂ k t t ≤ 2 ^ m + (k - 2) := by
    have h0 := hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂ (by omega : 2 ≤ k) htk htk
    rw [Nat.add_sub_assoc (by omega : 2 ≤ k)] at h0
    exact h0
  have hram_real : (Finset.hypergraphRamsey₂ k t t : ℝ) ≤
      (2 : ℝ) ^ (m : ℝ) + ((k - 2 : ℕ) : ℝ) := by
    have hcast : (Finset.hypergraphRamsey₂ k t t : ℝ) ≤ ((2 ^ m + (k - 2) : ℕ) : ℝ) := by
      exact_mod_cast hram
    calc (Finset.hypergraphRamsey₂ k t t : ℝ)
        ≤ ((2 ^ m + (k - 2) : ℕ) : ℝ) := hcast
      _ = (2 : ℝ) ^ m + ((k - 2 : ℕ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (m : ℝ) + ((k - 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let v : ℝ := ((k - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m : ℝ)
  have hv_nn : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) h2pos.le
  have hfac : (2 : ℝ) ^ (m : ℝ) + ((k - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) * (1 + v) := by
    dsimp only [v]
    field_simp [h2pos.ne']
  have habs : (2 : ℝ) ^ (m : ℝ) * (1 + v) ≤ (2 : ℝ) ^ ((m : ℝ) + 2 * v) := by
    calc (2 : ℝ) ^ (m : ℝ) * (1 + v)
        ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (2 * v) :=
          mul_le_mul_of_nonneg_left (one_add_le_rpow_two (le_refl 2) hv_nn) h2pos.le
      _ = (2 : ℝ) ^ ((m : ℝ) + 2 * v) := (Real.rpow_add (by norm_num) _ _).symm
  have hm_ge_t1 : t - 1 ≤ m := by
    have hlo := Finset.le_vertexOnlineRamsey₂_of_lt (by omega : 1 ≤ k - 1)
      (by omega : k - 1 < t - 1) (by omega : k - 1 < t - 1)
    simpa [m] using hlo
  have h2m_ge : ((t - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    have hnat : t - 1 ≤ 2 ^ m := hm_ge_t1.trans Nat.lt_two_pow_self.le
    calc ((t - 1 : ℕ) : ℝ)
        ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (2 : ℝ) ^ m := by push_cast; rfl
      _ = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
  have h2v_le : 2 * v ≤ ε / 2 := by
    have hN2' : 2 * ((k - 2 : ℕ) : ℝ) ≤ ε / 2 * ((t - 1 : ℕ) : ℝ) := hN₂ (t - 1) ht2
    have hmul_le : ε / 2 * ((t - 1 : ℕ) : ℝ) ≤ ε / 2 * (2 : ℝ) ^ (m : ℝ) :=
      mul_le_mul_of_nonneg_left h2m_ge (half_pos hε).le
    have hnum : 2 * ((k - 2 : ℕ) : ℝ) ≤ ε / 2 * (2 : ℝ) ^ (m : ℝ) := hN2'.trans hmul_le
    dsimp only [v]
    rw [mul_div_assoc', div_le_iff₀ h2pos]
    exact hnum
  have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by
    have hram_ge : k - 1 ≤ Finset.hypergraphRamsey₂ (k - 1) (t - 1) (t - 1) := by
      have hle := le_hypergraphRamsey_of_le (k := k - 1)
        (t := Fin.cases (t - 1) (fun _ : Fin 1 ↦ t - 1))
        (fun ⟨i, hi⟩ ↦ match i, hi with
          | 0, _ => by change k - 1 ≤ t - 1; omega
          | 1, _ => by change k - 1 ≤ t - 1; omega)
        (0 : Fin 2)
      rw [Finset.hypergraphRamsey_fin_two] at hle
      exact (by omega : k - 1 ≤ t - 1).trans hle
    exact_mod_cast Nat.choose_pos hram_ge
  have hexp_le : (m : ℝ) + 2 * v ≤ ε * (C : ℝ) := by
    have h2v_C : 2 * v ≤ (ε / 2) * (C : ℝ) :=
      h2v_le.trans (le_mul_of_one_le_right (half_pos hε).le hC_ge1)
    linarith
  exact hram_real.trans ((hfac.symm ▸ habs).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate concrete instantiation of `cor_quantitative_bound` at `k = 3`, `t = 4`,
verifying `4 < Finset.hypergraphRamsey₂ 3 4 4`. -/
theorem cor_quantitative_bound_witness :
    ∃ ε : ℕ → ℝ,
      0 ≤ ε 4 ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      4 < Finset.hypergraphRamsey₂ 3 4 4 ∧
      (Finset.hypergraphRamsey₂ 3 4 4 : ℝ) ≤
        tower (3 - 2)
          ((1 + ε 4) * (2 * (4 : ℝ) * (((2 * (4 - 3 + 1)).choose (4 - 3 + 1) : ℕ) : ℝ))) := by
  obtain ⟨ε, hnn, hlim, hbd⟩ := cor_quantitative_bound (k := 3) (by omega)
  exact ⟨ε, hnn 4 (by omega), hlim, Finset.four_lt_hypergraphRamsey₂_three_four_four,
    hbd 4 (by omega)⟩

/-- Non-degenerate concrete instantiation of `cor_recursive_improvement_multicolor` for
`κ = Fin 3`, `k = 3`, `δ = 1 / 2`, and `t = fun _ ↦ 5`. -/
theorem cor_recursive_improvement_witness :
    ∃ ε : (Fin 3 → ℕ) → ℝ,
      0 ≤ ε (fun _ ↦ 5) ∧
      Filter.Tendsto ε
        (Filter.comap (fun t : Fin 3 → ℕ ↦ Finset.univ.sup t) Filter.atTop ⊓
          Filter.principal {t : Fin 3 → ℕ | ∀ c, 3 < t c})
        (nhds 0) ∧
      5 ≤ Finset.hypergraphRamsey 3 (fun _ : Fin 3 ↦ 5) ∧
      ((Finset.hypergraphRamsey 3 (fun _ : Fin 3 ↦ 5) : ℝ) ≤
          (Fintype.card (Fin 3) : ℝ) ^
            (((Finset.hypergraphRamsey (3 - 1) (fun c : Fin 3 ↦ (fun _ ↦ 5) c - 1)).choose
              (3 - 1) : ℝ) / ((1 / 2 : ℝ) * (3 : ℝ))) ∨
        (Finset.hypergraphRamsey (3 + 1) (fun c : Fin 3 ↦ (fun _ ↦ 5) c + 1) : ℝ) ≤
          (Fintype.card (Fin 3) : ℝ) ^
            ((Finset.hypergraphRamsey 3 (fun _ : Fin 3 ↦ 5) : ℝ) ^
              ((1 + ε (fun _ ↦ 5)) * (1 / 2 : ℝ) * (3 : ℝ)))) := by
  obtain ⟨ε, hnn, hlim, hbd⟩ :=
    cor_recursive_improvement_multicolor (κ := Fin 3) (k := 3) (by omega) (δ := 1 / 2)
      (by norm_num)
  have ht : ∀ c : Fin 3, 3 < (fun _ : Fin 3 ↦ 5) c := fun _ ↦ by dsimp; omega
  have h5 : 5 ≤ Finset.hypergraphRamsey 3 (fun _ : Fin 3 ↦ 5) :=
    le_hypergraphRamsey_of_le (t := fun _ : Fin 3 ↦ 5) (fun _ ↦ by omega) (0 : Fin 3)
  exact ⟨ε, hnn _ ht, hlim, h5, hbd _ ht⟩

end Papers.arxiv_2605_16607

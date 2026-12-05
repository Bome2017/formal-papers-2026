/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import Papers.arxiv_2609_25037.GlobalFlow
public import Papers.arxiv_2609_25037.SpectralLimit

/-!
# Bivariate Heat Polynomial and Finite-Time Ultra Log-Concavity

Formalizes Section 1 (`thm:heat`, `eq:ulc`, `eq:minus-one-heat`) and Section 5 (`eq:bivariate`,
`eq:coefficient-sum`, and finite-time normalized complement symmetry and midpoint monotonicity) of
`main.tex` (`arXiv:2609.25037v1`) inside
`namespace Papers.arxiv_2609_25037`:
1. Bivariate specialization $P_{\vartheta, t}(y, x) = \Phi_{\vartheta, t}(y, x, \dots, x)$
   (`bivarSubMatrix`, `bivariateHeatPoly`), exact homogenization expansion
   `bivariateHeatPoly_eq_bivarHomogenize` (`eq:bivariate`, `eq:coefficient-sum`), and Lorentzianity
   `isLorentzian_bivariateHeatPoly`.
2. Finite-time ultra log-concavity `isUltraLogConcaveFin_tokenHeatContent` and
   `tokenHeatContent_ulc` (`thm:heat`, `eq:ulc`), together with exact equality at `t = 0`
   (`tokenHeatContent_ulc_zero_time`) and `ϑ = -1` (`tokenHeatContent_ulc_neg_one`).
3. Normalized heat contents `normTokenHeatContent`, complement symmetry
   `normTokenHeatContent_compl`, logarithmic concavity `normTokenHeatContent_log_concave`, and
   midpoint monotonicity `normTokenHeatContent_mono_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25037

open WeightedGraph
open scoped Matrix

/-! ### 1. Bivariate Specialization `P_{ϑ, t}(y, x)` (`eq:bivariate`, `eq:coefficient-sum`) -/

section BivariateHeatPoly

variable {V : Type*}

/-- Nonnegative linear substitution matrix mapping `none` (variable `y`) to `X 1` and every
`some _` (occupation variable `z_v`) to `X 0` in `MvPolynomial (Fin 2) ℝ`. -/
def bivarSubMatrix (V : Type*) : Option V → Fin 2 → ℝ :=
  fun o i ↦ match o with
    | none => if i = 1 then 1 else 0
    | some _ => if i = 0 then 1 else 0

theorem bivarSubMatrix_def (V : Type*) :
    bivarSubMatrix V =
      fun o i ↦ match o with
        | none => if i = 1 then 1 else 0
        | some _ => if i = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem bivarSubMatrix_none (V : Type*) (i : Fin 2) :
    bivarSubMatrix V none i = if i = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem bivarSubMatrix_some (V : Type*) (v : V) (i : Fin 2) :
    bivarSubMatrix V (some v) i = if i = 0 then 1 else 0 := rfl

/-- All entries of `bivarSubMatrix V` are nonnegative. -/
theorem bivarSubMatrix_nonneg (V : Type*) (o : Option V) (i : Fin 2) :
    0 ≤ bivarSubMatrix V o i := by
  cases o <;> simp <;> split_ifs <;> norm_num

/-- Substituting `bivarSubMatrix V` sends `X none` (the `y` variable) to `X 1`. -/
theorem substLinear_bivarSubMatrix_X_none (V : Type*) :
    MvPolynomial.substLinear (bivarSubMatrix V) (MvPolynomial.X none) = MvPolynomial.X 1 := by
  rw [MvPolynomial.substLinear_X, Fin.sum_univ_two]
  simp

/-- Substituting `bivarSubMatrix V` sends `X (some v)` (an occupation variable) to `X 0`. -/
theorem substLinear_bivarSubMatrix_X_some (V : Type*) (v : V) :
    MvPolynomial.substLinear (bivarSubMatrix V) (MvPolynomial.X (some v)) = MvPolynomial.X 0 := by
  rw [MvPolynomial.substLinear_X, Fin.sum_univ_two]
  simp

/-- Image of a bounded basis monomial `y^q z^S` under `substLinear (bivarSubMatrix V)`. -/
@[simp]
theorem substLinear_bivarSubMatrix_boundedBasisMonomial [Fintype V] (p : BoundedIdx V) :
    MvPolynomial.substLinear (bivarSubMatrix V) (boundedBasisMonomial p) =
      MvPolynomial.X 0 ^ p.2.card * MvPolynomial.X 1 ^ (p.1 : ℕ) := by
  rw [boundedBasisMonomial_def, map_mul, map_pow, map_prod, substLinear_bivarSubMatrix_X_none]
  simp_rw [substLinear_bivarSubMatrix_X_some]
  rw [Finset.prod_const, mul_comm]

/-- Sum of all entries of `exp(t • H_k^(ϑ)) *ᵥ 1_k` equals the heat content `a_k^(ϑ)(t)`. -/
theorem sum_exp_tokenHamiltonian_mulVec_ones [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (k : ℕ) (ϑ t : ℝ) :
    ∑ S : TokenConfig V k,
        (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) S =
      tokenHeatContent w k ϑ t := by
  rw [tokenHeatContent_eq, dotProduct]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [tokenOnes_apply, one_mul]

/-- The bivariate heat-flow polynomial `P_{ϑ, t}(y, x) = Φ_{ϑ, t}(y, x, ..., x)` in
`MvPolynomial (Fin 2) ℝ`, with `X 0` representing `x` and `X 1` representing `y`. -/
noncomputable def bivariateHeatPoly [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.substLinear (bivarSubMatrix V) (globalHeatFlowState w ϑ t)

theorem bivariateHeatPoly_def [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    bivariateHeatPoly w ϑ t =
      MvPolynomial.substLinear (bivarSubMatrix V) (globalHeatFlowState w ϑ t) := rfl

/-- Pointwise evaluation `P_{ϑ, t}(x, y)` equals `Φ_{ϑ, t}(y, x, ..., x)`. -/
theorem bivariateHeatPoly_eq_eval [Fintype V] (w : V → V → ℝ) (ϑ t x y : ℝ) :
    MvPolynomial.eval ![x, y] (bivariateHeatPoly w ϑ t) =
      MvPolynomial.eval (Option.elim · y fun _ ↦ x) (globalHeatFlowState w ϑ t) := by
  rw [bivariateHeatPoly_def, MvPolynomial.eval_substLinear]
  refine congrArg (fun f ↦ MvPolynomial.eval f (globalHeatFlowState w ϑ t)) (funext fun o ↦ ?_)
  cases o <;> simp

/-- Bivariate homogenization formula (`eq:bivariate` and `eq:coefficient-sum`):
`P_{ϑ, t}(y, x) = ∑ k, a_k^(ϑ)(t) * x^k * y^{n - k}`. -/
theorem bivariateHeatPoly_eq_bivarHomogenize [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    bivariateHeatPoly w ϑ t =
      MvPolynomial.bivarHomogenize (Fintype.card V)
        (fun k : Fin (Fintype.card V + 1) ↦ tokenHeatContent w k.1 ϑ t) := by
  classical
  rw [bivariateHeatPoly_def, globalHeatFlowState_eq_sum, map_sum, MvPolynomial.bivarHomogenize_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  have hterm : ∀ S : TokenConfig V k.1,
      MvPolynomial.substLinear (bivarSubMatrix V)
          (MvPolynomial.C
              ((NormedSpace.exp (t • tokenHamiltonian w k.1 ϑ) *ᵥ tokenOnes V k.1) S) *
            boundedBasisMonomial
              (⟨Fintype.card V - k.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1)) =
        MvPolynomial.C ((NormedSpace.exp (t • tokenHamiltonian w k.1 ϑ) *ᵥ tokenOnes V k.1) S) *
          (MvPolynomial.X 0 ^ k.1 * MvPolynomial.X 1 ^ (Fintype.card V - k.1)) := fun S ↦ by
    rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      substLinear_bivarSubMatrix_boundedBasisMonomial, S.2]
  simp_rw [hterm, ← Finset.sum_mul, ← map_sum, sum_exp_tokenHamiltonian_mulVec_ones, mul_assoc]

/-- Explicit bivariate polynomial sum representation of `bivariateHeatPoly w ϑ t`. -/
theorem bivariateHeatPoly_eq_sum [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    bivariateHeatPoly w ϑ t =
      ∑ k : Fin (Fintype.card V + 1),
        MvPolynomial.C (tokenHeatContent w k.1 ϑ t) *
          MvPolynomial.X 0 ^ k.1 * MvPolynomial.X 1 ^ (Fintype.card V - k.1) := by
  rw [bivariateHeatPoly_eq_bivarHomogenize, MvPolynomial.bivarHomogenize_def]

/-- At `t = 0`, `bivariateHeatPoly w ϑ 0 = (X 0 + X 1) ^ Fintype.card V`. -/
@[simp]
theorem bivariateHeatPoly_zero_time [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    bivariateHeatPoly w ϑ 0 =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ Fintype.card V := by
  rw [bivariateHeatPoly_def, globalHeatFlowState_zero_time, initTokenPoly_def, map_prod]
  have hfac : ∀ i : V,
      MvPolynomial.substLinear (bivarSubMatrix V) (MvPolynomial.X none + MvPolynomial.X (some i)) =
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := fun i ↦ by
    rw [map_add, substLinear_bivarSubMatrix_X_none, substLinear_bivarSubMatrix_X_some, add_comm]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ]

/-- At `ϑ = -1`, `bivariateHeatPoly w (-1) t = (X 0 + X 1) ^ Fintype.card V`. -/
theorem bivariateHeatPoly_neg_one [Fintype V] (w : V → V → ℝ) (t : ℝ) :
    bivariateHeatPoly w (-1) t =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ Fintype.card V := by
  rw [bivariateHeatPoly_eq_sum]
  simp_rw [tokenHeatContent_neg_one, map_natCast]
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun k ↦
    ((Fintype.card V).choose k : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (Fintype.card V - k))]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- For a graph weight `w`, `-1 ≤ ϑ ≤ 1`, and `0 ≤ t`, the bivariate polynomial
`bivariateHeatPoly w ϑ t` is Lorentzian of degree `Fintype.card V`. -/
theorem isLorentzian_bivariateHeatPoly [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    (bivariateHeatPoly w ϑ t).IsLorentzian (Fintype.card V) := by
  rw [bivariateHeatPoly_def]
  exact (isLorentzian_globalHeatFlowState hw hϑ ht).substLinear (bivarSubMatrix_nonneg V)

/-- `bivariateHeatPoly w ϑ t` has Lorentzian quadratic derivatives of degree `Fintype.card V`. -/
theorem hasLorentzianQuadDerivs_bivariateHeatPoly [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    (bivariateHeatPoly w ϑ t).HasLorentzianQuadDerivs (Fintype.card V) :=
  (isLorentzian_bivariateHeatPoly hw hϑ ht).hasLorentzianQuadDerivs

end BivariateHeatPoly

/-! ### 2. Finite-Time Ultra Log-Concavity (`thm:heat`, `eq:ulc`) -/

section FiniteTimeULC

variable {V : Type*}

/-- The heat-content sequence `k ↦ a_k^(ϑ)(t)` on `Fin (Fintype.card V + 1)` has no internal
zeros for all `w`, `ϑ`, and `t`. -/
theorem hasNoInternalZerosFin_tokenHeatContent [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    HasNoInternalZerosFin (fun k : Fin (Fintype.card V + 1) ↦ tokenHeatContent w k.1 ϑ t) :=
  hasNoInternalZerosFin_of_pos fun k ↦ tokenHeatContent_pos w (Nat.lt_succ_iff.mp k.2) ϑ t

/-- The heat-content sequence `k ↦ a_k^(ϑ)(t)` on `Fin (Fintype.card V + 1)` is
ultra-log-concave of order `Fintype.card V` for every graph weight `w`, `-1 ≤ ϑ ≤ 1`, and
`0 ≤ t`. -/
theorem isUltraLogConcaveFin_tokenHeatContent [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    IsUltraLogConcaveFin (fun k : Fin (Fintype.card V + 1) ↦ tokenHeatContent w k.1 ϑ t) := by
  have hb : ∀ k : Fin (Fintype.card V + 1), 0 ≤ tokenHeatContent w k.1 ϑ t :=
    fun k ↦ (tokenHeatContent_pos w (Nat.lt_succ_iff.mp k.2) ϑ t).le
  have hquad := hasLorentzianQuadDerivs_bivariateHeatPoly hw hϑ ht
  rw [bivariateHeatPoly_eq_bivarHomogenize] at hquad
  exact (MvPolynomial.hasLorentzianQuadDerivs_bivarHomogenize_iff hb).mp hquad

/-- The unnormalized heat-content sequence `k ↦ a_k^(ϑ)(t)` is log-concave on
`Fin (Fintype.card V + 1)`. -/
theorem isLogConcaveFin_tokenHeatContent [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    IsLogConcaveFin (fun k : Fin (Fintype.card V + 1) ↦ tokenHeatContent w k.1 ϑ t) :=
  (isUltraLogConcaveFin_tokenHeatContent hw hϑ ht).isLogConcaveFin

/-- Cleared-denominator finite-time ultra log-concavity for interior token levels. -/
theorem tokenHeatContent_ulc_cleared [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    ((Fintype.card V).choose k : ℝ) ^ 2 *
        (tokenHeatContent w (k - 1) ϑ t * tokenHeatContent w (k + 1) ϑ t) ≤
      ((Fintype.card V).choose (k - 1) : ℝ) * ((Fintype.card V).choose (k + 1) : ℝ) *
        tokenHeatContent w k ϑ t ^ 2 := by
  have hulc := isUltraLogConcaveFin_tokenHeatContent hw hϑ ht (k - 1) (by omega)
  simpa only [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] using hulc

/-- **Finite-Time Ultra Log-Concavity (`thm:heat`, `eq:ulc`)**: for every graph weight `w`,
`-1 ≤ ϑ ≤ 1`, `0 ≤ t`, and `1 ≤ k ≤ n - 1`,
`(a_{k-1}^(ϑ)(t) / choose n (k - 1)) * (a_{k+1}^(ϑ)(t) / choose n (k + 1)) ≤
(a_k^(ϑ)(t) / choose n k) ^ 2`. -/
theorem tokenHeatContent_ulc [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    (tokenHeatContent w (k - 1) ϑ t / ((Fintype.card V).choose (k - 1) : ℝ)) *
        (tokenHeatContent w (k + 1) ϑ t / ((Fintype.card V).choose (k + 1) : ℝ)) ≤
      (tokenHeatContent w k ϑ t / ((Fintype.card V).choose k : ℝ)) ^ 2 := by
  have hc0 : (0 : ℝ) < ((Fintype.card V).choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1 : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < ((Fintype.card V).choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hc0 hc2) (pow_pos hc1 2)]
  have hcl := tokenHeatContent_ulc_cleared hw hϑ ht hk1 hk2
  linarith

/-- At `t = 0`, equality holds in the finite-time ultra log-concavity inequality with all
normalized heat contents equal to `1`. -/
theorem tokenHeatContent_ulc_zero_time [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    (tokenHeatContent w (k - 1) ϑ 0 / ((Fintype.card V).choose (k - 1) : ℝ)) *
        (tokenHeatContent w (k + 1) ϑ 0 / ((Fintype.card V).choose (k + 1) : ℝ)) =
      (tokenHeatContent w k ϑ 0 / ((Fintype.card V).choose k : ℝ)) ^ 2 := by
  have hc0 : ((Fintype.card V).choose (k - 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hc1 : ((Fintype.card V).choose k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hc2 : ((Fintype.card V).choose (k + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  simp only [tokenHeatContent_zero_time, div_self hc0, div_self hc1, div_self hc2, mul_one,
    one_pow]

/-- At `ϑ = -1`, equality holds in the finite-time ultra log-concavity inequality with all
normalized heat contents equal to `1`. -/
theorem tokenHeatContent_ulc_neg_one [Fintype V] (w : V → V → ℝ) (t : ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    (tokenHeatContent w (k - 1) (-1) t / ((Fintype.card V).choose (k - 1) : ℝ)) *
        (tokenHeatContent w (k + 1) (-1) t / ((Fintype.card V).choose (k + 1) : ℝ)) =
      (tokenHeatContent w k (-1) t / ((Fintype.card V).choose k : ℝ)) ^ 2 := by
  have hc0 : ((Fintype.card V).choose (k - 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hc1 : ((Fintype.card V).choose k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hc2 : ((Fintype.card V).choose (k + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  simp only [tokenHeatContent_neg_one, div_self hc0, div_self hc1, div_self hc2, mul_one, one_pow]

end FiniteTimeULC

/-! ### 3. Normalized Heat Content, Complement Symmetry, and Midpoint Monotonicity -/

section NormalizedMonotonicity

variable {V : Type*}

/-- Normalized heat content `b_k^(ϑ)(t) = a_k^(ϑ)(t) / (n.choose k)`. -/
noncomputable def normTokenHeatContent [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) : ℝ :=
  tokenHeatContent w k ϑ t / ((Fintype.card V).choose k : ℝ)

theorem normTokenHeatContent_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    normTokenHeatContent w k ϑ t =
      tokenHeatContent w k ϑ t / ((Fintype.card V).choose k : ℝ) := rfl

/-- Strict positivity of `normTokenHeatContent w k ϑ t` for every `k ≤ Fintype.card V`. -/
theorem normTokenHeatContent_pos [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ t : ℝ) :
    0 < normTokenHeatContent w k ϑ t := by
  rw [normTokenHeatContent_def]
  exact div_pos (tokenHeatContent_pos w hk ϑ t) (Nat.cast_pos.mpr (Nat.choose_pos hk))

/-- Nonnegativity of `normTokenHeatContent w k ϑ t` for every `k ≤ Fintype.card V`. -/
theorem normTokenHeatContent_nonneg [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ t : ℝ) :
    0 ≤ normTokenHeatContent w k ϑ t :=
  (normTokenHeatContent_pos w hk ϑ t).le

@[simp]
theorem normTokenHeatContent_zero_level [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    normTokenHeatContent w 0 ϑ t = 1 := by
  simp [normTokenHeatContent_def]

@[simp]
theorem normTokenHeatContent_card_level [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    normTokenHeatContent w (Fintype.card V) ϑ t = 1 := by
  simp [normTokenHeatContent_def]

/-- At `t = 0`, `normTokenHeatContent w k ϑ 0 = 1` for every `k ≤ Fintype.card V`. -/
theorem normTokenHeatContent_zero_time [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ : ℝ) :
    normTokenHeatContent w k ϑ 0 = 1 := by
  rw [normTokenHeatContent_def, tokenHeatContent_zero_time,
    div_self (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne']

/-- At `ϑ = -1`, `normTokenHeatContent w k (-1) t = 1` for every `k ≤ Fintype.card V`. -/
theorem normTokenHeatContent_neg_one [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (t : ℝ) :
    normTokenHeatContent w k (-1) t = 1 := by
  rw [normTokenHeatContent_def, tokenHeatContent_neg_one,
    div_self (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne']

/-- Complement symmetry of normalized heat contents:
`normTokenHeatContent w (Fintype.card V - k) ϑ t = normTokenHeatContent w k ϑ t`. -/
theorem normTokenHeatContent_compl [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ t : ℝ) :
    normTokenHeatContent w (Fintype.card V - k) ϑ t = normTokenHeatContent w k ϑ t := by
  rw [normTokenHeatContent_def, normTokenHeatContent_def, tokenHeatContent_compl w hk ϑ t,
    Nat.choose_symm hk]

/-- Normalized form of `tokenHeatContent_ulc` for interior levels `1 ≤ k ≤ n - 1`. -/
theorem normTokenHeatContent_ulc [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    normTokenHeatContent w (k - 1) ϑ t * normTokenHeatContent w (k + 1) ϑ t ≤
      normTokenHeatContent w k ϑ t ^ 2 :=
  tokenHeatContent_ulc hw hϑ ht hk1 hk2

/-- The normalized heat-content sequence `k ↦ a_k^(ϑ)(t) / choose n k` on
`Fin (Fintype.card V + 1)` is log-concave. -/
theorem isLogConcaveFin_normTokenHeatContent [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    IsLogConcaveFin (fun k : Fin (Fintype.card V + 1) ↦ normTokenHeatContent w k.1 ϑ t) := by
  intro k hk
  simpa only [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega] using
    normTokenHeatContent_ulc hw hϑ ht (k := k + 1) (by omega) (by omega)

/-- The normalized heat-content sequence `k ↦ a_k^(ϑ)(t) / choose n k` on
`Fin (Fintype.card V + 1)` is unimodal. -/
theorem isUnimodalFin_normTokenHeatContent [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    IsUnimodalFin (fun k : Fin (Fintype.card V + 1) ↦ normTokenHeatContent w k.1 ϑ t) :=
  (isLogConcaveFin_normTokenHeatContent hw hϑ ht).isUnimodalFin (Nat.succ_pos _)
    (fun k ↦ normTokenHeatContent_nonneg w (Nat.lt_succ_iff.mp k.2) ϑ t)
    (hasNoInternalZerosFin_of_pos fun k ↦ normTokenHeatContent_pos w (Nat.lt_succ_iff.mp k.2) ϑ t)

/-- Logarithmic concavity of normalized heat contents for `1 ≤ k ≤ Fintype.card V - 1`:
`log (normTokenHeatContent w (k - 1) ϑ t) + log (normTokenHeatContent w (k + 1) ϑ t) ≤
2 * log (normTokenHeatContent w k ϑ t)`. -/
theorem normTokenHeatContent_log_concave [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    Real.log (normTokenHeatContent w (k - 1) ϑ t) +
        Real.log (normTokenHeatContent w (k + 1) ϑ t) ≤
      2 * Real.log (normTokenHeatContent w k ϑ t) := by
  have hp0 := normTokenHeatContent_pos w (by omega : k - 1 ≤ Fintype.card V) ϑ t
  have hp1 := normTokenHeatContent_pos w (by omega : k ≤ Fintype.card V) ϑ t
  have hp2 := normTokenHeatContent_pos w (by omega : k + 1 ≤ Fintype.card V) ϑ t
  have hlog := Real.log_le_log (mul_pos hp0 hp2) (normTokenHeatContent_ulc hw hϑ ht hk1 hk2)
  rwa [Real.log_mul hp0.ne' hp2.ne', Real.log_pow, Nat.cast_ofNat] at hlog

private lemma mono_half_of_concave_of_compl (n : ℕ) (f : ℕ → ℝ)
    (hconc : ∀ j, 1 ≤ j → j ≤ n - 1 → f (j - 1) + f (j + 1) ≤ 2 * f j)
    (hcompl : ∀ j ≤ n, f (n - j) = f j) {k : ℕ} (hk : 2 * k < n) :
    f k ≤ f (k + 1) := by
  let d : ℕ → ℝ := fun r ↦ f r - f (r - 1)
  have hd_anti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ n → d j ≤ d i := by
    intro i j hi hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m him ih =>
      have hc := hconc m (by omega) (by omega)
      have hstep : d (m + 1) ≤ d m := by
        dsimp only [d]
        rw [show m + 1 - 1 = m by omega]
        linarith
      exact hstep.trans (ih (by omega))
  have hd_compl : ∀ r, 1 ≤ r → r ≤ n → d (n - r + 1) = -d r := by
    intro r hr1 hrn
    dsimp only [d]
    rw [show n - r + 1 - 1 = n - r by omega, show n - r + 1 = n - (r - 1) by omega,
      hcompl (r - 1) (by omega), hcompl r hrn]
    ring
  have hd_le := hd_anti (i := k + 1) (j := n - (k + 1) + 1) (by omega) (by omega) (by omega)
  rw [hd_compl (k + 1) (by omega) (by omega)] at hd_le
  have hnonneg : 0 ≤ d (k + 1) := by linarith
  dsimp only [d] at hnonneg
  rw [show k + 1 - 1 = k by omega] at hnonneg
  linarith

/-- **Finite-time normalized midpoint monotonicity**: for every graph weight `w`, `-1 ≤ ϑ ≤ 1`,
`0 ≤ t`, and `2 * k < Fintype.card V`,
`normTokenHeatContent w k ϑ t ≤ normTokenHeatContent w (k + 1) ϑ t`. -/
theorem normTokenHeatContent_mono_half [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ} (hk : 2 * k < Fintype.card V) :
    normTokenHeatContent w k ϑ t ≤ normTokenHeatContent w (k + 1) ϑ t := by
  have hlog :
      Real.log (normTokenHeatContent w k ϑ t) ≤
        Real.log (normTokenHeatContent w (k + 1) ϑ t) :=
    mono_half_of_concave_of_compl (Fintype.card V) (fun j ↦ Real.log (normTokenHeatContent w j ϑ t))
      (fun j hj1 hj2 ↦ normTokenHeatContent_log_concave hw hϑ ht hj1 hj2)
      (fun j hj ↦ by rw [normTokenHeatContent_compl w hj ϑ t]) hk
  exact (Real.log_le_log_iff (normTokenHeatContent_pos w (by omega) ϑ t)
    (normTokenHeatContent_pos w (by omega) ϑ t)).mp hlog

/-- Real-division convenience form of `normTokenHeatContent_mono_half` for
`(k : ℝ) < (Fintype.card V : ℝ) / 2`. -/
theorem normTokenHeatContent_mono_half_real [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    normTokenHeatContent w k ϑ t ≤ normTokenHeatContent w (k + 1) ϑ t := by
  have hk_nat : 2 * k < Fintype.card V :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  exact normTokenHeatContent_mono_half hw hϑ ht hk_nat

/-- Multi-step monotonicity of `normTokenHeatContent` up to `Fintype.card V / 2`. -/
theorem normTokenHeatContent_mono_of_le_half [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ Fintype.card V / 2) :
    normTokenHeatContent w i ϑ t ≤ normTokenHeatContent w j ϑ t := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hm_lt : 2 * m < Fintype.card V := by omega
    exact (ih (by omega)).trans (normTokenHeatContent_mono_half hw hϑ ht hm_lt)

/-- Complement-side antitonicity of `normTokenHeatContent` above the midpoint. -/
theorem normTokenHeatContent_anti_half [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk_top : k + 1 ≤ Fintype.card V) (hk_half : Fintype.card V < 2 * (k + 1)) :
    normTokenHeatContent w (k + 1) ϑ t ≤ normTokenHeatContent w k ϑ t := by
  have hcompl := normTokenHeatContent_mono_half hw hϑ ht (k := Fintype.card V - (k + 1)) (by omega)
  rwa [show Fintype.card V - (k + 1) + 1 = Fintype.card V - k by omega,
    normTokenHeatContent_compl w hk_top,
    normTokenHeatContent_compl w (by omega : k ≤ Fintype.card V)] at hcompl

end NormalizedMonotonicity

end Papers.arxiv_2609_25037

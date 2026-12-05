module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristide F. J. -C. Launois, "On a $q$-Skew
   Amitsur's Theorem", arXiv:2605.08100 (v1), https://arxiv.org/abs/2605.08100. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goodearl `q`-Binomial Identities, Nilpotency Degrees, and Asymptotic Coefficient Vanishing

This module formalizes under standard Lean axioms the foundational predicates, Goodearl's
`q`-binomial identities (using canonical `QAnalogue.qBinom`), iterated Goodearl monomial-power
expansions, nilpotency-degree bounds, and asymptotic coefficient-vanishing lemmas for `q`-skew
locally nilpotent Ore extensions `R[X; σ, δ]` (`TauCeti.OreExtension σ δ`) from
`arXiv:2605.08100v1`:

1. **Core predicates and minimal-order invariants (`IsLocallyNilpotent`, `nildeg`,
   `IsLocallyTorsion`, `torDeg`, `IsQSkewWith`, `IsQSkew`)**: locally nilpotent `σ`-derivations
   with minimal nilpotency degree `nildeg`, locally torsion maps with positive minimal torsion
   order `torDeg`, and `q`-skew `σ`-derivations (`δ (σ a) = q • σ (δ a)` with `q ≠ 0`), together
   with iterated commutation formulas between `δ` and `σ`.
2. **Goodearl's `q`-skew formulas on canonical `QAnalogue.qBinom` (`qBinom_mul_prod_pow_sub_one`,
   `qBinom_eq_div`, `X_pow_mul_C_eq_sum_qBinom`, `iterate_sigmaDerivation_mul_eq_sum_qBinom`)**:
   the `(q^j - 1)` rational-quotient formula for `QAnalogue.qBinom`, and the `q`-skew expansions
   for `X ^ n * C a` and `δ^[n] (a * b)`.
3. **Iterated Goodearl formula (`goodearlMap`, `iteratedGoodearlTerm`, `C_mul_X_pow_pow_eq_sum`,
   `coeff_C_mul_X_pow_pow_eq_zero_of_lt`, `coeff_C_mul_X_pow_pow_mul`,
   `coeff_C_smul_mul_X_pow_pow`)**: expansion of `(C a * X ^ n) ^ m` for `1 ≤ m` over
   `(m - 1)`-tuples in `{0, …, n}`, filtered coefficient extraction, degree-bound vanishing, scalar
   homogeneity, and the top-degree twisted product formula at degree `d * n`.
4. **Nilpotency degree inequalities (`nildeg_add_le`, `nildeg_smul_iterate_le`,
   `nildeg_smul_iterate_le_max`, `nildeg_mul_le`)**: ultrametric bound under addition, shift decay
   `nildeg (c • σ^[s] (δ^[d] a)) ≤ nildeg a - d`, and subadditivity under multiplication.
5. **Asymptotic vanishing of monomial-power coefficients (`coeff_C_mul_X_pow_pow_eq_zero_of_le`,
   `exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero`,
   `exists_coeff_neg_C_smul_mul_X_pow_pow_succ_eq_zero`)**: whenever `nildeg a < n`, the
   degree-`k` coefficient of `(C a * X ^ n) ^ m` vanishes for all `m ≥ 1` with
   `k ≤ m * (n - nildeg a)`, giving uniform eventual vanishing at `d * n` and at every degree `k`
   for rescaled powers `(- (C (c • a) * X ^ n)) ^ (m + 1)`.

## Main declarations

- `Papers.arxiv_2605_08100.IsLocallyNilpotent`, `Papers.arxiv_2605_08100.nildeg`,
  `Papers.arxiv_2605_08100.nildeg_le_iff`, `Papers.arxiv_2605_08100.nildeg_eq_iff_of_pos`.
- `Papers.arxiv_2605_08100.IsLocallyTorsion`, `Papers.arxiv_2605_08100.torDeg`,
  `Papers.arxiv_2605_08100.torDeg_pos`, `Papers.arxiv_2605_08100.iterate_mul_torDeg`.
- `Papers.arxiv_2605_08100.IsQSkewWith`, `Papers.arxiv_2605_08100.IsQSkew`,
  `Papers.arxiv_2605_08100.iterate_sigmaDerivation_iterate_sigma`.
- `Papers.arxiv_2605_08100.qBinom_mul_prod_pow_sub_one`,
  `Papers.arxiv_2605_08100.qBinom_eq_div`,
  `Papers.arxiv_2605_08100.X_pow_mul_C_eq_sum_qBinom`,
  `Papers.arxiv_2605_08100.iterate_sigmaDerivation_mul_eq_sum_qBinom`.
- `Papers.arxiv_2605_08100.goodearlMap`, `Papers.arxiv_2605_08100.iteratedGoodearlTerm`,
  `Papers.arxiv_2605_08100.C_mul_X_pow_pow_eq_sum`,
  `Papers.arxiv_2605_08100.coeff_C_mul_X_pow_pow_eq_sum`,
  `Papers.arxiv_2605_08100.coeff_C_mul_X_pow_pow_eq_zero_of_lt`,
  `Papers.arxiv_2605_08100.coeff_C_mul_X_pow_pow_mul`,
  `Papers.arxiv_2605_08100.coeff_C_smul_mul_X_pow_pow`.
- `Papers.arxiv_2605_08100.nildeg_add_le`, `Papers.arxiv_2605_08100.nildeg_smul_iterate_le`,
  `Papers.arxiv_2605_08100.nildeg_smul_iterate_le_max`, `Papers.arxiv_2605_08100.nildeg_mul_le`.
- `Papers.arxiv_2605_08100.coeff_C_mul_X_pow_pow_eq_zero_of_le`,
  `Papers.arxiv_2605_08100.exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero`,
  `Papers.arxiv_2605_08100.exists_coeff_neg_C_smul_mul_X_pow_pow_succ_eq_zero`.
- `Papers.arxiv_2605_08100.exists_matrix_qSkew_locallyNilpotent_locallyTorsion`.

## Source correspondence

- Section 1, p. 1, l. 68 (`arXiv:2605.08100v1`): `IsLocallyNilpotent`, `IsLocallyTorsion`, and
  Section 3, p. 5, l. 275 (`tordeg`): `torDeg`.
- Section 1, p. 2, l. 74 & Section 3, p. 3, l. 137 (`arXiv:2605.08100v1`): `IsQSkewWith`,
  `IsQSkew`.
- Proposition 4 (`\label{GoodearlFormula}`, `arXiv:2605.08100v1`, p. 3, ll. 145–155):
  `QAnalogue.qBinom`, `QAnalogue.polyQBinom`, `QAnalogue.qBinom_one_left`,
  `qBinom_mul_prod_pow_sub_one`, `qBinom_eq_div`, `X_pow_mul_C_eq_sum_qBinom`,
  `iterate_sigmaDerivation_mul_eq_sum_qBinom`.
- Lemma 5 (`\label{iteratedgoodearlformula}`, `arXiv:2605.08100v1`, p. 3, ll. 159–172):
  `goodearlMap`, `iteratedGoodearlTerm`, `C_mul_X_pow_pow_succ_eq_sum`, `C_mul_X_pow_pow_eq_sum`,
  `coeff_C_mul_X_pow_pow_eq_sum`, `coeff_C_mul_X_pow_pow_mul` (with the standard implicit index
  assumption `1 ≤ m` made explicit for `(m - 1)` summation indices).
- Section 3, p. 4, l. 174 & Lemma 6 (`\label{nildeglem}`, `arXiv:2605.08100v1`, p. 4,
  ll. 176–207): `nildeg`, `nildeg_add_le`, `nildeg_smul_iterate_le`,
  `nildeg_smul_iterate_le_max`, `nildeg_mul_le`.
- Lemma 7 (`\label{mexists}`, `arXiv:2605.08100v1`, p. 4, ll. 211–239):
  `coeff_C_mul_X_pow_pow_eq_zero_of_le`, `exists_coeff_C_mul_X_pow_pow_eq_zero`,
  `exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero`,
  `exists_coeff_neg_C_smul_mul_X_pow_pow_succ_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08100

open TauCeti (SigmaDerivation OreExtension)

/-! ### 1. Core predicates: local nilpotency, `nildeg`, local torsion, `torDeg`, and `q`-skewness -/

section LocallyNilpotent
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

private theorem iterate_sigmaDerivation_smul (δ : SigmaDerivation σ) (n : ℕ) (c : k) (a : R) :
    (δ : R → R)^[n] (c • a) = c • (δ : R → R)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem iterate_sigmaDerivation_eq_zero_of_le (δ : SigmaDerivation σ) {a : R} {m n : ℕ}
    (hm : (δ : R → R)^[m] a = 0) (hmn : m ≤ n) : (δ : R → R)^[n] a = 0 := by
  rw [← Nat.sub_add_cancel hmn, Function.iterate_add_apply, hm, iterate_map_zero]

/-- A `σ`-derivation `δ` on `R` is *locally nilpotent* if every element of `R` is annihilated by
some iterate of `δ`. -/
def IsLocallyNilpotent (δ : SigmaDerivation σ) : Prop := ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0

/-- Explicit formula for `IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_def (δ : SigmaDerivation σ) :
    IsLocallyNilpotent δ = ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0 := by rfl

/-- Unfolding equivalence for `IsLocallyNilpotent`. -/
@[simp, grind =] theorem isLocallyNilpotent_iff {δ : SigmaDerivation σ} :
    IsLocallyNilpotent δ ↔ ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0 := by exact Iff.rfl

/-- The zero `σ`-derivation is locally nilpotent. -/
theorem isLocallyNilpotent_zero : IsLocallyNilpotent (0 : SigmaDerivation σ) := by
  exact fun _ ↦ ⟨1, rfl⟩

/-- The *nilpotency degree* `nildeg δ hδ a` of `a : R` under a locally nilpotent `σ`-derivation `δ`
is the smallest natural number `N` such that `δ^[N] a = 0`. -/
def nildeg (δ : SigmaDerivation σ) (hδ : IsLocallyNilpotent δ) (a : R) : ℕ := by
  classical exact Nat.find (hδ a)

/-- `nildeg δ hδ a` coincides with `sInf {n : ℕ | (δ : R → R)^[n] a = 0}`. -/
theorem nildeg_def (δ : SigmaDerivation σ) (hδ : IsLocallyNilpotent δ) (a : R) :
    nildeg δ hδ a = sInf {n : ℕ | (δ : R → R)^[n] a = 0} := by
  classical
  change Nat.find (hδ a) = sInf {n : ℕ | (δ : R → R)^[n] a = 0}
  exact le_antisymm (le_csInf (hδ a) fun _ hn ↦ Nat.find_min' (hδ a) hn)
    (Nat.sInf_le (Nat.find_spec (hδ a)))

/-- Applying `δ` `nildeg δ hδ a` times to `a` yields `0`. -/
@[simp] theorem iterate_nildeg_eq_zero {δ : SigmaDerivation σ} (hδ : IsLocallyNilpotent δ)
    (a : R) : (δ : R → R)^[nildeg δ hδ a] a = 0 := by
  classical exact Nat.find_spec (hδ a)

/-- Any iterate annihilating `a` is an upper bound on `nildeg δ hδ a`. -/
theorem nildeg_le_of_iterate_eq_zero {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} {n : ℕ} (hn : (δ : R → R)^[n] a = 0) : nildeg δ hδ a ≤ n := by
  classical exact Nat.find_min' (hδ a) hn

/-- Any iterate of order at least `nildeg δ hδ a` annihilates `a`. -/
theorem iterate_eq_zero_of_nildeg_le {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} {n : ℕ} (hn : nildeg δ hδ a ≤ n) : (δ : R → R)^[n] a = 0 :=
  iterate_sigmaDerivation_eq_zero_of_le δ (iterate_nildeg_eq_zero hδ a) hn

/-- `nildeg δ hδ a ≤ n` holds if and only if `δ^[n] a = 0`. -/
@[simp, grind =] theorem nildeg_le_iff {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} {n : ℕ} : nildeg δ hδ a ≤ n ↔ (δ : R → R)^[n] a = 0 :=
  ⟨iterate_eq_zero_of_nildeg_le, nildeg_le_of_iterate_eq_zero⟩

/-- `n < nildeg δ hδ a` holds if and only if `δ^[n] a ≠ 0`. -/
@[simp, grind =] theorem lt_nildeg_iff {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} {n : ℕ} : n < nildeg δ hδ a ↔ (δ : R → R)^[n] a ≠ 0 := by
  rw [← not_le, nildeg_le_iff]

/-- The nilpotency degree of `0` is `0`. -/
@[simp] theorem nildeg_zero {δ : SigmaDerivation σ} (hδ : IsLocallyNilpotent δ) :
    nildeg δ hδ 0 = 0 := Nat.eq_zero_of_le_zero (nildeg_le_iff.mpr rfl)

/-- `nildeg δ hδ a = 0` holds if and only if `a = 0`. -/
@[simp, grind =] theorem nildeg_eq_zero_iff {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} : nildeg δ hδ a = 0 ↔ a = 0 := by
  rw [← Nat.le_zero, nildeg_le_iff, Function.iterate_zero_apply]

/-- `0 < nildeg δ hδ a` holds if and only if `a ≠ 0`. -/
theorem nildeg_pos_iff {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} : 0 < nildeg δ hδ a ↔ a ≠ 0 :=
  Nat.pos_iff_ne_zero.trans nildeg_eq_zero_iff.not

/-- For every nonzero element `a`, the `(nildeg δ hδ a - 1)`-st iterate of `δ` at `a` is nonzero. -/
theorem iterate_pred_nildeg_ne_zero {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} (ha : a ≠ 0) : (δ : R → R)^[nildeg δ hδ a - 1] a ≠ 0 :=
  lt_nildeg_iff.mp (Nat.sub_lt (nildeg_pos_iff.mpr ha) Nat.one_pos)

/-- For `1 ≤ N`, `nildeg δ hδ a = N` holds if and only if `δ^[N] a = 0` and `δ^[N - 1] a ≠ 0`. -/
theorem nildeg_eq_iff_of_pos {δ : SigmaDerivation σ} {hδ : IsLocallyNilpotent δ}
    {a : R} {N : ℕ} (hN : 1 ≤ N) :
    nildeg δ hδ a = N ↔ (δ : R → R)^[N] a = 0 ∧ (δ : R → R)^[N - 1] a ≠ 0 := by
  rw [← nildeg_le_iff (hδ := hδ), ← lt_nildeg_iff (hδ := hδ)]; omega

end LocallyNilpotent

section LocallyTorsion

/-- A self-map `σ : α → α` is *locally torsion* if every element `a` is fixed by some positive
iterate `σ^[n]`. -/
def IsLocallyTorsion {α : Type*} (σ : α → α) : Prop := ∀ a : α, ∃ n > 0, σ^[n] a = a

/-- Explicit formula for `IsLocallyTorsion`. -/
theorem isLocallyTorsion_def {α : Type*} (σ : α → α) :
    IsLocallyTorsion σ = ∀ a : α, ∃ n > 0, σ^[n] a = a := by rfl

/-- Unfolding equivalence for `IsLocallyTorsion`. -/
@[simp, grind =] theorem isLocallyTorsion_iff {α : Type*} {σ : α → α} :
    IsLocallyTorsion σ ↔ ∀ a : α, ∃ n > 0, σ^[n] a = a := by exact Iff.rfl

/-- The identity map on any type is locally torsion. -/
theorem isLocallyTorsion_id {α : Type*} : IsLocallyTorsion (id : α → α) := by
  exact fun _ ↦ ⟨1, Nat.one_pos, rfl⟩

/-- The *torsion degree* `torDeg σ hσ a` of `a` under a locally torsion map `σ` is the smallest
positive natural number `m` such that `σ^[m] a = a`. -/
def torDeg {α : Type*} (σ : α → α) (hσ : IsLocallyTorsion σ) (a : α) : ℕ := by
  classical exact Nat.find (hσ a)

/-- `torDeg σ hσ a` coincides with `sInf {n : ℕ | 0 < n ∧ σ^[n] a = a}`. -/
theorem torDeg_def {α : Type*} (σ : α → α) (hσ : IsLocallyTorsion σ) (a : α) :
    torDeg σ hσ a = sInf {n : ℕ | 0 < n ∧ σ^[n] a = a} := by
  classical
  change Nat.find (hσ a) = sInf {n : ℕ | 0 < n ∧ σ^[n] a = a}
  exact le_antisymm (le_csInf (hσ a) fun _ hn ↦ Nat.find_min' (hσ a) hn)
    (Nat.sInf_le (Nat.find_spec (hσ a)))

/-- The torsion degree `torDeg σ hσ a` is strictly positive. -/
theorem torDeg_pos {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ) (a : α) :
    0 < torDeg σ hσ a := by
  classical exact (Nat.find_spec (hσ a)).1

/-- The torsion degree `torDeg σ hσ a` is nonzero. -/
@[simp] theorem torDeg_ne_zero {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ) (a : α) :
    torDeg σ hσ a ≠ 0 := (torDeg_pos hσ a).ne'

/-- Iterating `σ` by `torDeg σ hσ a` fixes `a`. -/
@[simp, grind =] theorem iterate_torDeg {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ)
    (a : α) : σ^[torDeg σ hσ a] a = a := by
  classical exact (Nat.find_spec (hσ a)).2

/-- Minimality of `torDeg σ hσ a` among positive periods of `a`. -/
theorem torDeg_le {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ) {a : α} {n : ℕ}
    (hn : 0 < n) (hfix : σ^[n] a = a) : torDeg σ hσ a ≤ n := by
  classical exact Nat.find_min' (hσ a) ⟨hn, hfix⟩

/-- Every multiple of `torDeg σ hσ a` is a period of `a` under `σ`. -/
@[simp] theorem iterate_mul_torDeg {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ) (a : α)
    (c : ℕ) : σ^[c * torDeg σ hσ a] a = a := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, iterate_torDeg]

/-- Right-multiples of `torDeg σ hσ a` also fix `a`. -/
@[simp] theorem iterate_torDeg_mul {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ) (a : α)
    (c : ℕ) : σ^[torDeg σ hσ a * c] a = a := by
  rw [mul_comm, iterate_mul_torDeg]

/-- Given any bounds `t` and `N`, there exists `n` with `t ≤ n`, `N < n`, and `σ^[n] a = a`. -/
theorem exists_ge_and_gt_and_iterate_eq {α : Type*} {σ : α → α} (hσ : IsLocallyTorsion σ)
    (a : α) (t N : ℕ) : ∃ n : ℕ, t ≤ n ∧ N < n ∧ σ^[n] a = a := by
  have hm : 1 ≤ torDeg σ hσ a := torDeg_pos hσ a
  exact ⟨max t (N + 1) * torDeg σ hσ a,
    (le_max_left t (N + 1)).trans (Nat.le_mul_of_pos_right _ hm),
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right t (N + 1))).trans_le
      (Nat.le_mul_of_pos_right _ hm),
    iterate_mul_torDeg hσ a (max t (N + 1))⟩

end LocallyTorsion

section QSkew
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- A `σ`-derivation `δ` is *`q`-skew with parameter `q : k`* if `q ≠ 0` and
`δ (σ a) = q • σ (δ a)` for every `a : R`. -/
def IsQSkewWith (q : k) (δ : SigmaDerivation σ) : Prop :=
  q ≠ 0 ∧ ∀ a : R, δ (σ a) = q • σ (δ a)

/-- Explicit formula for `IsQSkewWith`. -/
theorem isQSkewWith_def (q : k) (δ : SigmaDerivation σ) :
    IsQSkewWith q δ = (q ≠ 0 ∧ ∀ a : R, δ (σ a) = q • σ (δ a)) := by rfl

/-- Unfolding equivalence for `IsQSkewWith`. -/
@[simp, grind =] theorem isQSkewWith_iff {q : k} {δ : SigmaDerivation σ} :
    IsQSkewWith q δ ↔ q ≠ 0 ∧ ∀ a : R, δ (σ a) = q • σ (δ a) := by exact Iff.rfl

/-- Extract `q ≠ 0` from `IsQSkewWith q δ`. -/
theorem IsQSkewWith.ne_zero {q : k} {δ : SigmaDerivation σ} (h : IsQSkewWith q δ) : q ≠ 0 := by
  exact h.1

/-- Extract the commutation law `δ (σ a) = q • σ (δ a)` from `IsQSkewWith q δ`. -/
theorem IsQSkewWith.map_sigma {q : k} {δ : SigmaDerivation σ} (h : IsQSkewWith q δ) (a : R) :
    δ (σ a) = q • σ (δ a) := by
  exact h.2 a

/-- A `σ`-derivation `δ` is *`q`-skew* if there exists a nonzero scalar `q : k` such that
`δ (σ a) = q • σ (δ a)` for all `a : R`. -/
def IsQSkew (δ : SigmaDerivation σ) : Prop := ∃ q : k, IsQSkewWith q δ

/-- Explicit formula for `IsQSkew`. -/
theorem isQSkew_def (δ : SigmaDerivation σ) : IsQSkew δ = ∃ q : k, IsQSkewWith q δ := by rfl

/-- Unfolding equivalence for `IsQSkew`. -/
@[simp, grind =] theorem isQSkew_iff {δ : SigmaDerivation σ} :
    IsQSkew δ ↔ ∃ q : k, IsQSkewWith q δ := by exact Iff.rfl

/-- Every `IsQSkewWith q δ` witness implies `IsQSkew δ`. -/
theorem IsQSkewWith.isQSkew {q : k} {δ : SigmaDerivation σ} (h : IsQSkewWith q δ) : IsQSkew δ := by
  exact ⟨q, h⟩

/-- The zero `σ`-derivation is `q`-skew for every nonzero scalar `q`. -/
theorem isQSkewWith_zero {q : k} (hq : q ≠ 0) : IsQSkewWith q (0 : SigmaDerivation σ) := by
  exact ⟨hq, fun _ ↦ by simp⟩

/-- Over any nontrivial scalar semiring `k`, the zero `σ`-derivation is `q`-skew. -/
theorem isQSkew_zero [Nontrivial k] : IsQSkew (0 : SigmaDerivation σ) :=
  ⟨1, isQSkewWith_zero one_ne_zero⟩

/-- Commuting `δ` past `s` iterates of `σ` under `δ (σ a) = q • σ (δ a)`. -/
theorem sigmaDerivation_iterate_sigma {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) (s : ℕ) (a : R) :
    δ ((σ : R → R)^[s] a) = q ^ s • (σ : R → R)^[s] (δ a) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hskew, ih, map_smul,
      smul_smul, pow_succ']

/-- Commuting `m` iterates of `δ` past `σ` under `δ (σ a) = q • σ (δ a)`. -/
theorem iterate_sigmaDerivation_sigma {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) (m : ℕ) (a : R) :
    (δ : R → R)^[m] (σ a) = q ^ m • σ ((δ : R → R)^[m] a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul, hskew,
      smul_smul, pow_succ]

/-- Commuting `m` iterates of `δ` past `s` iterates of `σ` picks up `q ^ (m * s)`. -/
theorem iterate_sigmaDerivation_iterate_sigma {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) (m s : ℕ) (a : R) :
    (δ : R → R)^[m] ((σ : R → R)^[s] a) = q ^ (m * s) • (σ : R → R)^[s] ((δ : R → R)^[m] a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul,
      sigmaDerivation_iterate_sigma hskew, smul_smul, ← pow_add, Nat.succ_mul]

/-- Dot-notation wrapper commuting `δ` past `σ^[s]` under `IsQSkewWith q δ`. -/
theorem IsQSkewWith.sigmaDerivation_iterate_sigma {q : k} {δ : SigmaDerivation σ}
    (h : IsQSkewWith q δ) (s : ℕ) (a : R) :
    δ ((σ : R → R)^[s] a) = q ^ s • (σ : R → R)^[s] (δ a) :=
  Papers.arxiv_2605_08100.sigmaDerivation_iterate_sigma h.2 s a

/-- Dot-notation wrapper commuting `δ^[m]` past `σ` under `IsQSkewWith q δ`. -/
theorem IsQSkewWith.iterate_sigmaDerivation_sigma {q : k} {δ : SigmaDerivation σ}
    (h : IsQSkewWith q δ) (m : ℕ) (a : R) :
    (δ : R → R)^[m] (σ a) = q ^ m • σ ((δ : R → R)^[m] a) :=
  Papers.arxiv_2605_08100.iterate_sigmaDerivation_sigma h.2 m a

/-- Dot-notation wrapper commuting `δ^[m]` past `σ^[s]` under `IsQSkewWith q δ`. -/
theorem IsQSkewWith.iterate_sigmaDerivation_iterate_sigma {q : k} {δ : SigmaDerivation σ}
    (h : IsQSkewWith q δ) (m s : ℕ) (a : R) :
    (δ : R → R)^[m] ((σ : R → R)^[s] a) = q ^ (m * s) • (σ : R → R)^[s] ((δ : R → R)^[m] a) :=
  Papers.arxiv_2605_08100.iterate_sigmaDerivation_iterate_sigma h.2 m s a

end QSkew

/-! ### 2. Gaussian `q`-binomial coefficients and Goodearl's `q`-skew formulas -/

section QBinomial

/-- Product identity relating `QAnalogue.qFactorial q m` to `∏ j ∈ range m, (q ^ (j + 1) - 1)`. -/
private theorem qFactorial_mul_sub_one_pow {k : Type*} [CommRing k] (q : k) (m : ℕ) :
    QAnalogue.qFactorial q m * (q - 1) ^ m = ∏ j ∈ Finset.range m, (q ^ (j + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [QAnalogue.qFactorial_succ, pow_succ, Finset.prod_range_succ, ← ih]
    calc
      QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1) * ((q - 1) ^ m * (q - 1))
        = (QAnalogue.qFactorial q m * (q - 1) ^ m) * (QAnalogue.qInt q (m + 1) * (q - 1)) := by ring
      _ = (QAnalogue.qFactorial q m * (q - 1) ^ m) * (q ^ (m + 1) - 1) := by
            rw [QAnalogue.qInt_mul_sub_one]

/-- Cleared denominator identity for canonical `QAnalogue.qBinom q n i` over any commutative ring
`k` when `i ≤ n`. -/
theorem qBinom_mul_prod_pow_sub_one {k : Type*} [CommRing k] (q : k) {n i : ℕ} (hi : i ≤ n) :
    QAnalogue.qBinom q n i * ((∏ j ∈ Finset.range i, (q ^ (j + 1) - 1)) *
        ∏ j ∈ Finset.range (n - i), (q ^ (j + 1) - 1)) =
      ∏ j ∈ Finset.range n, (q ^ (j + 1) - 1) := by
  rw [← qFactorial_mul_sub_one_pow q i, ← qFactorial_mul_sub_one_pow q (n - i),
    ← qFactorial_mul_sub_one_pow q n]
  calc
    QAnalogue.qBinom q n i *
        (QAnalogue.qFactorial q i * (q - 1) ^ i *
          (QAnalogue.qFactorial q (n - i) * (q - 1) ^ (n - i)))
      = (QAnalogue.qBinom q n i * (QAnalogue.qFactorial q i * QAnalogue.qFactorial q (n - i))) *
          ((q - 1) ^ i * (q - 1) ^ (n - i)) := by ring
    _ = QAnalogue.qFactorial q n * (q - 1) ^ n := by
          rw [QAnalogue.qBinom_mul_qFactorial q hi, ← pow_add, Nat.add_sub_of_le hi]

/-- Rational-quotient formula for canonical `QAnalogue.qBinom q n i` over a field `K` whenever
`i ≤ n` and `q ^ (j + 1) ≠ 1` for `j < n`. -/
theorem qBinom_eq_div {K : Type*} [Field K] (q : K) {n i : ℕ} (hi : i ≤ n)
    (hq : ∀ j < n, q ^ (j + 1) ≠ 1) :
    QAnalogue.qBinom q n i = (∏ j ∈ Finset.range n, (q ^ (j + 1) - 1)) /
      ((∏ j ∈ Finset.range i, (q ^ (j + 1) - 1)) *
        ∏ j ∈ Finset.range (n - i), (q ^ (j + 1) - 1)) := by
  have hden1 : (∏ j ∈ Finset.range i, (q ^ (j + 1) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hq j ((Finset.mem_range.mp hj).trans_le hi))
  have hden2 : (∏ j ∈ Finset.range (n - i), (q ^ (j + 1) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hq j ((Finset.mem_range.mp hj).trans_le (Nat.sub_le n i)))
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  exact qBinom_mul_prod_pow_sub_one q hi

end QBinomial

open TauCeti.OreExtension (C X coeff)

section GoodearlFormulas
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {q : k}

/-- Goodearl's `q`-skew commutation identity in `OreExtension σ δ`: if
`∀ a, δ (σ a) = q • σ (δ a)`, then
`X ^ n * C a = ∑ i ∈ range (n + 1), QAnalogue.qBinom q n i • (C (σ^[i] (δ^[n - i] a)) * X ^ i)`.
-/
theorem X_pow_mul_C_eq_sum_qBinom (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) (n : ℕ) (a : R) :
    (X (σ := σ) (δ := δ)) ^ n * C a =
      ∑ i ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n i • (C ((σ : R → R)^[i] ((δ : R → R)^[n - i] a)) * X ^ i) := by
  let term : ℕ → ℕ → OreExtension σ δ :=
    fun m i ↦ C ((σ : R → R)^[i] ((δ : R → R)^[m - i] a)) * X ^ i
  change (X (σ := σ) (δ := δ)) ^ n * C a =
    ∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • term n i
  induction n with
  | zero =>
    rw [pow_zero, one_mul, Finset.sum_range_one, QAnalogue.qBinom_zero_right, one_smul]
    dsimp only [term]
    rw [Nat.sub_zero, Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, mul_one]
  | succ n ih =>
    have hstep : ∀ i ∈ Finset.range (n + 1),
        X * term n i = term (n + 1) (i + 1) + q ^ i • term (n + 1) i := by
      intro i hi
      have hsub : n + 1 - i = n - i + 1 :=
        Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      dsimp only [term]
      rw [← mul_assoc, OreExtension.X_mul_C, add_mul, mul_assoc, ← pow_succ',
        Nat.succ_sub_succ_eq_sub, ← Function.iterate_succ_apply' (f := (σ : R → R)),
        sigmaDerivation_iterate_sigma hskew, map_smul, smul_mul_assoc,
        ← Function.iterate_succ_apply' (f := (δ : R → R)), hsub]
    calc
      (X (σ := σ) (δ := δ)) ^ (n + 1) * C a = X * (X ^ n * C a) := by rw [pow_succ', mul_assoc]
      _ = ∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • (X * term n i) := by
          rw [ih, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _
      _ = (∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • term (n + 1) (i + 1)) +
            ∑ i ∈ Finset.range (n + 1), (QAnalogue.qBinom q n i * q ^ i) • term (n + 1) i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hstep i hi, smul_add, smul_smul]
      _ = (∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • term (n + 1) (i + 1)) +
            ((∑ i ∈ Finset.range n,
                (q ^ (i + 1) * QAnalogue.qBinom q n (i + 1)) • term (n + 1) (i + 1)) +
              term (n + 1) 0) := by
          congr 1
          rw [Finset.sum_range_succ' _ n, QAnalogue.qBinom_zero_right, pow_zero, mul_one, one_smul]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm]
      _ = (∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (i + 1) • term (n + 1) (i + 1)) +
            term (n + 1) 0 := by
          have hpad :
              ∑ i ∈ Finset.range n,
                (q ^ (i + 1) * QAnalogue.qBinom q n (i + 1)) • term (n + 1) (i + 1) =
              ∑ i ∈ Finset.range (n + 1),
                (q ^ (i + 1) * QAnalogue.qBinom q n (i + 1)) • term (n + 1) (i + 1) := by
            rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
              mul_zero, zero_smul, add_zero]
          rw [hpad, ← add_assoc, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← add_smul, add_comm (QAnalogue.qBinom q n i), QAnalogue.qBinom_succ_succ]
      _ = ∑ i ∈ Finset.range (n + 2), QAnalogue.qBinom q (n + 1) i • term (n + 1) i := by
          rw [Finset.sum_range_succ' _ (n + 1), QAnalogue.qBinom_zero_right, one_smul]

/-- Goodearl's `q`-skew higher Leibniz product formula: if `∀ a, δ (σ a) = q • σ (δ a)`, then
`δ^[n] (a * b) = ∑ i ∈ range (n + 1), QAnalogue.qBinom q n i • (σ^[n - i] (δ^[i] a) * δ^[n - i] b)`.
-/
theorem iterate_sigmaDerivation_mul_eq_sum_qBinom (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    (n : ℕ) (a b : R) :
    (δ : R → R)^[n] (a * b) =
      ∑ i ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n i •
          ((σ : R → R)^[n - i] ((δ : R → R)^[i] a) * (δ : R → R)^[n - i] b) := by
  let pterm : ℕ → ℕ → R :=
    fun m i ↦ (σ : R → R)^[m - i] ((δ : R → R)^[i] a) * (δ : R → R)^[m - i] b
  change (δ : R → R)^[n] (a * b) =
    ∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • pterm n i
  induction n with
  | zero => simp [pterm]
  | succ n ih =>
    have hstep : ∀ i ∈ Finset.range (n + 1),
        δ (pterm n i) = pterm (n + 1) i + q ^ (n - i) • pterm (n + 1) (i + 1) := by
      intro i hi
      have hsub : n + 1 - i = n - i + 1 :=
        Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      dsimp only [pterm]
      rw [SigmaDerivation.leibniz, sigmaDerivation_iterate_sigma hskew, smul_mul_assoc, hsub,
        Function.iterate_succ_apply' (f := (σ : R → R)),
        Function.iterate_succ_apply' (f := (δ : R → R)),
        Function.iterate_succ_apply' (f := (δ : R → R)), Nat.succ_sub_succ_eq_sub]
    calc
      (δ : R → R)^[n + 1] (a * b) = δ ((δ : R → R)^[n] (a * b)) :=
        Function.iterate_succ_apply' _ n _
      _ = ∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • δ (pterm n i) := by
          rw [ih, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul δ _ _
      _ = (∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n i • pterm (n + 1) i) +
            ∑ i ∈ Finset.range (n + 1),
              (q ^ (n - i) * QAnalogue.qBinom q n i) • pterm (n + 1) (i + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hstep i hi, smul_add, smul_smul, mul_comm (QAnalogue.qBinom q n i)]
      _ = ((∑ i ∈ Finset.range n, QAnalogue.qBinom q n (i + 1) • pterm (n + 1) (i + 1)) +
              pterm (n + 1) 0) +
            ∑ i ∈ Finset.range (n + 1),
              (q ^ (n - i) * QAnalogue.qBinom q n i) • pterm (n + 1) (i + 1) := by
          rw [Finset.sum_range_succ' _ n, QAnalogue.qBinom_zero_right, one_smul]
      _ = (∑ i ∈ Finset.range (n + 1),
              QAnalogue.qBinom q (n + 1) (i + 1) • pterm (n + 1) (i + 1)) +
            pterm (n + 1) 0 := by
          have hpad :
              ∑ i ∈ Finset.range n, QAnalogue.qBinom q n (i + 1) • pterm (n + 1) (i + 1) =
              ∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom q n (i + 1) • pterm (n + 1) (i + 1) := by
            rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
              zero_smul, add_zero]
          rw [hpad, add_right_comm, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← add_smul, QAnalogue.qBinom_succ_succ']
      _ = ∑ i ∈ Finset.range (n + 2), QAnalogue.qBinom q (n + 1) i • pterm (n + 1) i := by
          rw [Finset.sum_range_succ' _ (n + 1), QAnalogue.qBinom_zero_right, one_smul]

/-- `IsQSkewWith` specialization of `X_pow_mul_C_eq_sum_qBinom`. -/
theorem IsQSkewWith.X_pow_mul_C_eq_sum_qBinom (h : IsQSkewWith q δ) (n : ℕ) (a : R) :
    (X (σ := σ) (δ := δ)) ^ n * C a =
      ∑ i ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n i • (C ((σ : R → R)^[i] ((δ : R → R)^[n - i] a)) * X ^ i) :=
  Papers.arxiv_2605_08100.X_pow_mul_C_eq_sum_qBinom h.2 n a

/-- `IsQSkewWith` specialization of `iterate_sigmaDerivation_mul_eq_sum_qBinom`. -/
theorem IsQSkewWith.iterate_sigmaDerivation_mul_eq_sum_qBinom (h : IsQSkewWith q δ) (n : ℕ)
    (a b : R) :
    (δ : R → R)^[n] (a * b) =
      ∑ i ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n i •
          ((σ : R → R)^[n - i] ((δ : R → R)^[i] a) * (δ : R → R)^[n - i] b) :=
  Papers.arxiv_2605_08100.iterate_sigmaDerivation_mul_eq_sum_qBinom h.2 n a b

end GoodearlFormulas

/-! ### 3. Iterated Goodearl formula and top-degree monomial-power coefficients -/

section IteratedGoodearl
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- The Goodearl operator $F_i(b) := \binom{n}{i}_q \sigma^i \delta^{n - i}(b)$ appearing in the
expansion of `X ^ n * C b`. -/
def goodearlMap (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k) (n i : ℕ) (b : R) : R :=
  QAnalogue.qBinom q n i • (σ : R → R)^[i] ((δ : R → R)^[n - i] b)

/-- Explicit formula for `goodearlMap`. -/
theorem goodearlMap_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k) (n i : ℕ) (b : R) :
    goodearlMap σ δ q n i b = QAnalogue.qBinom q n i • (σ : R → R)^[i] ((δ : R → R)^[n - i] b) :=
  by rfl

/-- `goodearlMap` maps `0` to `0`. -/
@[simp] theorem goodearlMap_zero (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k) (n i : ℕ) :
    goodearlMap σ δ q n i 0 = 0 := by simp [goodearlMap_def, iterate_map_zero]

/-- At the top index `i = n`, `goodearlMap σ δ q n n b = σ^[n] b`. -/
@[simp] theorem goodearlMap_self (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k) (n : ℕ) (b : R) :
    goodearlMap σ δ q n n b = (σ : R → R)^[n] b := by simp [goodearlMap_def]

/-- `X ^ n * C b` written in terms of `goodearlMap` over `Fin (n + 1)`. -/
theorem X_pow_mul_C_eq_sum_goodearlMap {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) (n : ℕ) (b : R) :
    (X (σ := σ) (δ := δ)) ^ n * C b =
      ∑ i : Fin (n + 1), C (goodearlMap σ δ q n (i : ℕ) b) * X ^ (i : ℕ) := by
  rw [X_pow_mul_C_eq_sum_qBinom hskew, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [goodearlMap_def, map_smul, smul_mul_assoc]

/-- The nested Goodearl coefficient term
`a * F_{idx (r - 1)}(a * F_{idx (r - 2)}(... (a * F_{idx 0}(a))...))` associated to an index tuple
`idx : Fin r → ℕ`. -/
def iteratedGoodearlTerm (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k) (n : ℕ)
    (a : R) : ∀ {r : ℕ}, (Fin r → ℕ) → R
  | 0, _ => a
  | r + 1, idx =>
    a * goodearlMap σ δ q n (idx (Fin.last r)) (iteratedGoodearlTerm σ δ q n a (Fin.init idx))

/-- Base value of `iteratedGoodearlTerm` on an empty tuple `Fin 0 → ℕ`. -/
@[simp, grind =] theorem iteratedGoodearlTerm_zero (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k)
    (n : ℕ) (a : R) (idx : Fin 0 → ℕ) : iteratedGoodearlTerm σ δ q n a idx = a := by rfl

/-- Step equation of `iteratedGoodearlTerm` on `Fin (r + 1) → ℕ`. -/
theorem iteratedGoodearlTerm_succ (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k)
    (n : ℕ) (a : R) {r : ℕ} (idx : Fin (r + 1) → ℕ) :
    iteratedGoodearlTerm σ δ q n a idx =
      a * goodearlMap σ δ q n (idx (Fin.last r)) (iteratedGoodearlTerm σ δ q n a (Fin.init idx)) :=
  by rfl

/-- Appending an index `i` via `Fin.snoc` applies `b ↦ a * goodearlMap σ δ q n i b`. -/
@[simp, grind =] theorem iteratedGoodearlTerm_snoc (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (q : k)
    (n : ℕ) (a : R) {r : ℕ} (idx : Fin r → ℕ) (i : ℕ) :
    iteratedGoodearlTerm σ δ q n a (Fin.snoc idx i) =
      a * goodearlMap σ δ q n i (iteratedGoodearlTerm σ δ q n a idx) := by
  rw [iteratedGoodearlTerm_succ, Fin.snoc_last, Fin.init_snoc]

/-- Iterated Goodearl expansion of `(C a * X ^ n) ^ (r + 1)` over `idx : Fin r → Fin (n + 1)`. -/
theorem C_mul_X_pow_pow_succ_eq_sum {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (a : R) (n r : ℕ) :
    (C (σ := σ) (δ := δ) a * X ^ n) ^ (r + 1) =
      ∑ idx : Fin r → Fin (n + 1),
        C (iteratedGoodearlTerm σ δ q n a fun j ↦ (idx j : ℕ)) *
          X ^ ((∑ j : Fin r, (idx j : ℕ)) + n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let snocFn (idx : Fin r → Fin (n + 1)) (i : Fin (n + 1)) : Fin (r + 1) → Fin (n + 1) :=
      Fin.snoc (α := fun _ ↦ Fin (n + 1)) idx i
    have hmul : ∀ idx : Fin r → Fin (n + 1),
        (C (σ := σ) (δ := δ) a * X ^ n) *
          (C (iteratedGoodearlTerm σ δ q n a fun j ↦ (idx j : ℕ)) *
            X ^ ((∑ j : Fin r, (idx j : ℕ)) + n)) =
          ∑ i : Fin (n + 1),
            C (iteratedGoodearlTerm σ δ q n a fun j ↦ (snocFn idx i j : ℕ)) *
              X ^ ((∑ j : Fin (r + 1), (snocFn idx i j : ℕ)) + n) := by
      intro idx
      rw [mul_assoc (C a), ← mul_assoc (X ^ n), X_pow_mul_C_eq_sum_goodearlMap hskew,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsnoc_val : (fun j : Fin (r + 1) ↦ (snocFn idx i j : ℕ)) =
          Fin.snoc (fun j : Fin r ↦ (idx j : ℕ)) (i : ℕ) :=
        funext fun j ↦ Fin.lastCases (by simp [snocFn]) (fun _ ↦ by simp [snocFn]) j
      have hsum : (∑ j : Fin (r + 1), (snocFn idx i j : ℕ)) =
          (∑ j : Fin r, (idx j : ℕ)) + (i : ℕ) := by simp [snocFn, Fin.sum_univ_castSucc]
      rw [hsum, hsnoc_val, iteratedGoodearlTerm_snoc, ← mul_assoc (C a), ← mul_assoc (C a) (C _),
        ← OreExtension.C_mul,
        show (∑ j : Fin r, (idx j : ℕ)) + (i : ℕ) + n =
          (i : ℕ) + ((∑ j : Fin r, (idx j : ℕ)) + n) by omega, mul_assoc, ← pow_add]
    rw [pow_succ' _ (r + 1), ih, Finset.mul_sum]
    simp_rw [hmul, ← Fintype.sum_prod_type']
    let e : (Fin r → Fin (n + 1)) × Fin (n + 1) ≃ (Fin (r + 1) → Fin (n + 1)) :=
      { toFun := fun p ↦ snocFn p.1 p.2
        invFun := fun f ↦ (Fin.init f, f (Fin.last r))
        left_inv := fun ⟨p, x⟩ ↦ by simp [snocFn]
        right_inv := fun f ↦ Fin.snoc_init_self f }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Iterated Goodearl formula for `(C a * X ^ n) ^ m` with `1 ≤ m` over `(m - 1)`-tuples of
indices in `{0, …, n}`. -/
theorem C_mul_X_pow_pow_eq_sum {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (a : R) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (C (σ := σ) (δ := δ) a * X ^ n) ^ m =
      ∑ idx : Fin (m - 1) → Fin (n + 1),
        C (iteratedGoodearlTerm σ δ q n a fun j ↦ (idx j : ℕ)) *
          X ^ ((∑ j : Fin (m - 1), (idx j : ℕ)) + n) := by
  cases m with | zero => omega | succ r => simpa using C_mul_X_pow_pow_succ_eq_sum hskew a n r

/-- `IsQSkewWith` version of `C_mul_X_pow_pow_eq_sum`. -/
theorem IsQSkewWith.C_mul_X_pow_pow_eq_sum {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {q : k}
    (h : IsQSkewWith q δ) (a : R) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (C (σ := σ) (δ := δ) a * X ^ n) ^ m =
      ∑ idx : Fin (m - 1) → Fin (n + 1),
        C (iteratedGoodearlTerm σ δ q n a fun j ↦ (idx j : ℕ)) *
          X ^ ((∑ j : Fin (m - 1), (idx j : ℕ)) + n) :=
  Papers.arxiv_2605_08100.C_mul_X_pow_pow_eq_sum h.2 a n hm

/-- Left-coefficient extraction at degree `k_deg` in `(C a * X ^ n) ^ m` for `1 ≤ m`. -/
theorem coeff_C_mul_X_pow_pow_eq_sum {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {q : k}
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (a : R) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (k_deg : ℕ) :
    coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) k_deg =
      ∑ idx ∈ Finset.univ.filter
          (fun idx : Fin (m - 1) → Fin (n + 1) ↦ (∑ j, (idx j : ℕ)) + n = k_deg),
        iteratedGoodearlTerm σ δ q n a fun j ↦ (idx j : ℕ) := by
  rw [C_mul_X_pow_pow_eq_sum hskew a n hm, OreExtension.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]

/-- Every power `(C a * X ^ n) ^ d` has natural degree at most `d * n`. -/
theorem natDegree_C_mul_X_pow_pow_le {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (a : R) (n d : ℕ) :
    ((C (σ := σ) (δ := δ) a * X ^ n) ^ d).natDegree ≤ d * n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Nat.succ_mul, add_comm (d * n) n]
    refine (OreExtension.natDegree_mul_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [OreExtension.C_mul_X_pow_eq_monomial]; exact OreExtension.natDegree_monomial_le n a

/-- Coefficients of `(C a * X ^ n) ^ d` strictly above `d * n` vanish unconditionally. -/
theorem coeff_C_mul_X_pow_pow_eq_zero_of_lt {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (a : R) {n d k_deg : ℕ} (hk : d * n < k_deg) :
    coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ d) k_deg = 0 :=
  OreExtension.coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_X_pow_pow_le a n d).trans_lt hk)

/-- Top-degree coefficient formula for `(C a * X ^ n) ^ d`: at degree `d * n`, the left
coefficient equals the twisted product `a * σ^[n] a * σ^[2 * n] a * ⋯ * σ^[(d - 1) * n] a`. -/
theorem coeff_C_mul_X_pow_pow_mul {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (a : R) (n d : ℕ) :
    coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ d) (d * n) =
      (List.ofFn fun j : Fin d ↦ (σ : R → R)^[j.val * n] a).prod := by
  induction d with
  | zero => simp [← OreExtension.C_one]
  | succ d ih =>
    have hdeg1 : (C (σ := σ) (δ := δ) a * X ^ n).natDegree ≤ n := by
      rw [OreExtension.C_mul_X_pow_eq_monomial]; exact OreExtension.natDegree_monomial_le n a
    have hdeg2 := natDegree_C_mul_X_pow_pow_le (σ := σ) (δ := δ) a n d
    have hc1 : coeff (C (σ := σ) (δ := δ) a * X ^ n) n = a := by
      simp [OreExtension.C_mul_X_pow_eq_monomial]
    have hmap_prod : ∀ l : List R, (σ : R → R)^[n] l.prod = (l.map (σ : R → R)^[n]).prod := by
      intro l; induction l with
      | nil => exact iterate_map_one σ n
      | cons x xs ih_l => rw [List.prod_cons, iterate_map_mul, ih_l, List.map_cons, List.prod_cons]
    rw [pow_succ', show (d + 1) * n = n + d * n by ring,
      OreExtension.coeff_mul_add_eq_of_natDegree_le hdeg1 hdeg2, hc1, ih, hmap_prod,
      List.ofFn_succ, List.prod_cons]
    congr 1
    · simp
    · rw [List.map_ofFn]
      congr 1; congr 1
      refine funext fun j ↦ ?_
      change (σ : R → R)^[n] ((σ : R → R)^[j.val * n] a) = (σ : R → R)^[(j.val + 1) * n] a
      rw [← Function.iterate_add_apply, show n + j.val * n = (j.val + 1) * n by ring]

/-- Whenever `σ^[n] a = a`, the twisted product `∏_{j < d} σ^[j * n] a` collapses to `a ^ d`. -/
theorem prod_ofFn_iterate_mul_eq_pow {α : Type*} [Monoid α] {σ : α → α} {a : α} {n : ℕ}
    (hfix : σ^[n] a = a) (d : ℕ) :
    (List.ofFn fun j : Fin d ↦ σ^[j.val * n] a).prod = a ^ d := by
  have hterm : ∀ m : ℕ, σ^[m * n] a = a := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hfix]
  rw [show (fun j : Fin d ↦ σ^[j.val * n] a) = fun _ : Fin d ↦ a from funext fun j ↦ hterm j.val,
    List.ofFn_const, List.prod_replicate]

/-- Scalar homogeneity of `(C (c • a) * X ^ n) ^ m` on left coefficients. -/
theorem coeff_C_smul_mul_X_pow_pow {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (c : k) (a : R) (n m k_deg : ℕ) :
    coeff ((C (σ := σ) (δ := δ) (c • a) * X ^ n) ^ m) k_deg =
      c ^ m • coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) k_deg := by
  rw [map_smul, smul_mul_assoc, smul_pow, OreExtension.coeff_smul]

end IteratedGoodearl

section IteratedGoodearlRing
variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Over a `k`-algebra ring `R`, the `k_deg` coefficient of `(- (C (c • a) * X ^ n)) ^ m` equals
`(-c) ^ m` times the `k_deg` coefficient of `(C a * X ^ n) ^ m`. -/
theorem coeff_neg_C_smul_mul_X_pow_pow (c : k) (a : R) (n m k_deg : ℕ) :
    coeff ((- (C (σ := σ) (δ := δ) (c • a) * X ^ n)) ^ m) k_deg =
      (-c) ^ m • coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) k_deg := by
  have hneg : - (C (σ := σ) (δ := δ) (c • a) * X ^ n) = C ((-c) • a) * X ^ n := by
    rw [neg_smul, map_neg, neg_mul]
  rw [hneg, coeff_C_smul_mul_X_pow_pow]

end IteratedGoodearlRing

/-! ### 4. Nilpotency degree bounds -/

section NildegBounds
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Ultrametric inequality for `nildeg` under addition:
`nildeg δ hδ (a + b) ≤ max (nildeg δ hδ a) (nildeg δ hδ b)`. -/
theorem nildeg_add_le (hδ : IsLocallyNilpotent δ) (a b : R) :
    nildeg δ hδ (a + b) ≤ max (nildeg δ hδ a) (nildeg δ hδ b) := by
  rw [nildeg_le_iff, iterate_map_add, iterate_eq_zero_of_nildeg_le (le_max_left _ _),
    iterate_eq_zero_of_nildeg_le (le_max_right _ _), add_zero]

/-- Scalar multiplication does not increase `nildeg`. -/
theorem nildeg_smul_le (hδ : IsLocallyNilpotent δ) (c : k) (a : R) :
    nildeg δ hδ (c • a) ≤ nildeg δ hδ a := by
  rw [nildeg_le_iff, iterate_sigmaDerivation_smul, iterate_nildeg_eq_zero, smul_zero]

/-- Applying `d` iterates of `δ` decreases `nildeg` by at least `d` (in truncated subtraction). -/
theorem nildeg_iterate_sigmaDerivation_le (hδ : IsLocallyNilpotent δ) (d : ℕ) (a : R) :
    nildeg δ hδ ((δ : R → R)^[d] a) ≤ nildeg δ hδ a - d := by
  rw [nildeg_le_iff, ← Function.iterate_add_apply]; exact iterate_eq_zero_of_nildeg_le (by omega)

/-- Under `δ (σ x) = q • σ (δ x)`, applying `c • σ^[s] (δ^[d] a)` satisfies
`nildeg δ hδ (c • σ^[s] (δ^[d] a)) ≤ nildeg δ hδ a - d`. -/
theorem nildeg_smul_iterate_le_of_skew {q : k} (hδ : IsLocallyNilpotent δ)
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (c : k) (s d : ℕ) (a : R) :
    nildeg δ hδ (c • (σ : R → R)^[s] ((δ : R → R)^[d] a)) ≤ nildeg δ hδ a - d := by
  rw [nildeg_le_iff, iterate_sigmaDerivation_smul, iterate_sigmaDerivation_iterate_sigma hskew,
    ← Function.iterate_add_apply, iterate_eq_zero_of_nildeg_le (by omega),
    iterate_map_zero, smul_zero, smul_zero]

/-- Nilpotency degree bound for `c • σ^[s] (δ^[d] a)` under `IsQSkew δ`:
`nildeg δ hδ (c • σ^[s] (δ^[d] a)) ≤ nildeg δ hδ a - d`. -/
theorem nildeg_smul_iterate_le (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    (c : k) (s d : ℕ) (a : R) :
    nildeg δ hδ (c • (σ : R → R)^[s] ((δ : R → R)^[d] a)) ≤ nildeg δ hδ a - d := by
  rcases hskew with ⟨q, -, hq⟩; exact nildeg_smul_iterate_le_of_skew hδ hq c s d a

/-- Equivalent `max 0` formulation of `nildeg_smul_iterate_le`:
`nildeg δ hδ (c • σ^[s] (δ^[d] a)) ≤ max 0 (nildeg δ hδ a - d)`. -/
theorem nildeg_smul_iterate_le_max (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    (c : k) (s d : ℕ) (a : R) :
    nildeg δ hδ (c • (σ : R → R)^[s] ((δ : R → R)^[d] a)) ≤ max 0 (nildeg δ hδ a - d) := by
  rw [Nat.zero_max]; exact nildeg_smul_iterate_le hδ hskew c s d a

/-- Nilpotency degree bound for `goodearlMap σ δ q n i b` under `δ (σ x) = q • σ (δ x)`. -/
theorem nildeg_goodearlMap_le {q : k} (hδ : IsLocallyNilpotent δ)
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (n i : ℕ) (b : R) :
    nildeg δ hδ (goodearlMap σ δ q n i b) ≤ nildeg δ hδ b - (n - i) := by
  exact nildeg_smul_iterate_le_of_skew hδ hskew (QAnalogue.qBinom q n i) i (n - i) b

/-- Subadditivity of `nildeg` on products under `δ (σ x) = q • σ (δ x)`:
`nildeg δ hδ (a * b) ≤ nildeg δ hδ a + nildeg δ hδ b`. -/
theorem nildeg_mul_le_of_skew {q : k} (hδ : IsLocallyNilpotent δ)
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (a b : R) :
    nildeg δ hδ (a * b) ≤ nildeg δ hδ a + nildeg δ hδ b := by
  rw [nildeg_le_iff, iterate_sigmaDerivation_mul_eq_sum_qBinom hskew]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : nildeg δ hδ a ≤ i
  · rw [iterate_eq_zero_of_nildeg_le hi, iterate_map_zero, zero_mul, smul_zero]
  · rw [iterate_eq_zero_of_nildeg_le (show nildeg δ hδ b ≤ nildeg δ hδ a + nildeg δ hδ b - i
      by omega), mul_zero, smul_zero]

/-- Subadditivity of `nildeg` on products under `IsQSkew δ`:
`nildeg δ hδ (a * b) ≤ nildeg δ hδ a + nildeg δ hδ b`. -/
theorem nildeg_mul_le (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ) (a b : R) :
    nildeg δ hδ (a * b) ≤ nildeg δ hδ a + nildeg δ hδ b := by
  rcases hskew with ⟨q, -, hq⟩; exact nildeg_mul_le_of_skew hδ hq a b

end NildegBounds

section NildegBoundsRing
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Negation preserves `nildeg`. -/
@[simp] theorem nildeg_neg (hδ : IsLocallyNilpotent δ) (a : R) :
    nildeg δ hδ (-a) = nildeg δ hδ a := by
  have hle : ∀ x : R, nildeg δ hδ (-x) ≤ nildeg δ hδ x := fun x ↦ by
    rw [nildeg_le_iff, iterate_map_neg, iterate_nildeg_eq_zero, neg_zero]
  exact le_antisymm (hle a) (by simpa only [neg_neg] using hle (-a))

/-- Ultrametric inequality for `nildeg` under subtraction. -/
theorem nildeg_sub_le (hδ : IsLocallyNilpotent δ) (a b : R) :
    nildeg δ hδ (a - b) ≤ max (nildeg δ hδ a) (nildeg δ hδ b) := by
  rw [sub_eq_add_neg, ← nildeg_neg hδ b]; exact nildeg_add_le hδ a (-b)

end NildegBoundsRing

/-! ### 5. Asymptotic vanishing of monomial-power coefficients -/

section AsymptoticVanishing
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

private theorem int_nildeg_iteratedGoodearlTerm_le_of_ne_zero {q : k}
    (hδ : IsLocallyNilpotent δ) (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) (a : R) (n : ℕ) :
    ∀ {r : ℕ} (idx : Fin r → ℕ), (∀ j, idx j ≤ n) →
      iteratedGoodearlTerm σ δ q n a idx ≠ 0 →
      (nildeg δ hδ (iteratedGoodearlTerm σ δ q n a idx) : ℤ) ≤
        ((r + 1 : ℕ) : ℤ) * (nildeg δ hδ a : ℤ) - (r : ℤ) * (n : ℤ) +
          ∑ j : Fin r, (idx j : ℤ) := by
  intro r; induction r with
  | zero => intro _ _ _; simp
  | succ r ih =>
    intro idx hidx hne
    let idx' : Fin r → ℕ := Fin.init idx
    let iLast : ℕ := idx (Fin.last r)
    let t' : R := iteratedGoodearlTerm σ δ q n a idx'
    have ht_eq : iteratedGoodearlTerm σ δ q n a idx = a * goodearlMap σ δ q n iLast t' := rfl
    have hgood_ne : goodearlMap σ δ q n iLast t' ≠ 0 :=
      fun hg ↦ hne (by rw [ht_eq, hg, mul_zero])
    have ht'_ne : t' ≠ 0 := fun ht0 ↦ hgood_ne (by simp [ht0])
    have hiter_ne : (δ : R → R)^[n - iLast] t' ≠ 0 := fun hd0 ↦
      hgood_ne (by rw [goodearlMap_def, hd0, iterate_map_zero, smul_zero])
    have hsub_lt : n - iLast < nildeg δ hδ t' := lt_nildeg_iff.mpr hiter_ne
    have hi_le : iLast ≤ n := hidx (Fin.last r)
    have hstep_nat : nildeg δ hδ (iteratedGoodearlTerm σ δ q n a idx) ≤
        nildeg δ hδ a + (nildeg δ hδ t' - (n - iLast)) := by
      rw [ht_eq]
      exact (nildeg_mul_le_of_skew hδ hskew a _).trans
        (Nat.add_le_add_left (nildeg_goodearlMap_le hδ hskew n iLast t') _)
    have hstep_int : (nildeg δ hδ (iteratedGoodearlTerm σ δ q n a idx) : ℤ) ≤
        (nildeg δ hδ a : ℤ) + ((nildeg δ hδ t' : ℤ) - ((n : ℤ) - (iLast : ℤ))) := by
      have hcast : ((nildeg δ hδ a + (nildeg δ hδ t' - (n - iLast)) : ℕ) : ℤ) =
          (nildeg δ hδ a : ℤ) + ((nildeg δ hδ t' : ℤ) - ((n : ℤ) - (iLast : ℤ))) := by
        rw [Nat.cast_add, Nat.cast_sub hsub_lt.le, Nat.cast_sub hi_le]
      exact hcast ▸ Int.ofNat_le.mpr hstep_nat
    have hih := ih idx' (fun j ↦ hidx j.castSucc) ht'_ne
    have hsum : (∑ j : Fin (r + 1), (idx j : ℤ)) = (∑ j : Fin r, (idx' j : ℤ)) + (iLast : ℤ) :=
      Fin.sum_univ_castSucc fun j ↦ (idx j : ℤ)
    push_cast at hih ⊢; linarith

/-- Quantitative coefficient vanishing under `δ (σ x) = q • σ (δ x)`: when `nildeg δ hδ a < n`,
`1 ≤ m`, and `k_deg ≤ m * (n - nildeg δ hδ a)`, the degree-`k_deg` coefficient of
`(C a * X ^ n) ^ m` vanishes. -/
theorem coeff_C_mul_X_pow_pow_eq_zero_of_le_of_skew {q : k} (hδ : IsLocallyNilpotent δ)
    (hskew : ∀ x : R, δ (σ x) = q • σ (δ x)) {a : R} {n m k_deg : ℕ}
    (hn : nildeg δ hδ a < n) (hm : 1 ≤ m) (hk : k_deg ≤ m * (n - nildeg δ hδ a)) :
    coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) k_deg = 0 := by
  rw [coeff_C_mul_X_pow_pow_eq_sum hskew a n hm k_deg]
  refine Finset.sum_eq_zero fun idx hmem ↦ ?_
  by_contra hne
  have hsum_nat : (∑ j : Fin (m - 1), (idx j : ℕ)) + n = k_deg := (Finset.mem_filter.mp hmem).2
  have hidx_le : ∀ j : Fin (m - 1), (idx j : ℕ) ≤ n := fun j ↦ Nat.lt_succ_iff.mp (idx j).isLt
  have hpos : 1 ≤ (nildeg δ hδ (iteratedGoodearlTerm σ δ q n a fun j ↦ (idx j : ℕ)) : ℤ) := by
    exact_mod_cast nildeg_pos_iff.mpr hne
  have hbound :=
    int_nildeg_iteratedGoodearlTerm_le_of_ne_zero hδ hskew a n (fun j ↦ (idx j : ℕ)) hidx_le hne
  have hsum_int : (∑ j : Fin (m - 1), ((idx j : ℕ) : ℤ)) + (n : ℤ) = (k_deg : ℤ) := by
    exact_mod_cast hsum_nat
  have hk_int : (k_deg : ℤ) ≤ (m : ℤ) * ((n : ℤ) - (nildeg δ hδ a : ℤ)) := by
    have hcast : ((m * (n - nildeg δ hδ a) : ℕ) : ℤ) =
        (m : ℤ) * ((n : ℤ) - (nildeg δ hδ a : ℤ)) := by rw [Nat.cast_mul, Nat.cast_sub hn.le]
    exact hcast ▸ Int.ofNat_le.mpr hk
  have hm1 : ((m - 1 + 1 : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.sub_add_cancel hm
  have hm2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hm1, hm2] at hbound; linarith

/-- Quantitative coefficient vanishing under `IsQSkew δ`: when `nildeg δ hδ a < n`, `1 ≤ m`, and
`k_deg ≤ m * (n - nildeg δ hδ a)`, the degree-`k_deg` coefficient of `(C a * X ^ n) ^ m` vanishes.
-/
theorem coeff_C_mul_X_pow_pow_eq_zero_of_le (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    {a : R} {n m k_deg : ℕ} (hn : nildeg δ hδ a < n) (hm : 1 ≤ m)
    (hk : k_deg ≤ m * (n - nildeg δ hδ a)) :
    coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) k_deg = 0 := by
  rcases hskew with ⟨q, -, hq⟩; exact coeff_C_mul_X_pow_pow_eq_zero_of_le_of_skew hδ hq hn hm hk

/-- Eventual vanishing at any target degree `k_deg`: if `nildeg δ hδ a < n`, there exists `M : ℕ`
such that `coeff ((C a * X ^ n) ^ m) k_deg = 0` for all `m ≥ M`. -/
theorem exists_coeff_C_mul_X_pow_pow_eq_zero (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    {a : R} {n : ℕ} (hn : nildeg δ hδ a < n) (k_deg : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) k_deg = 0 := by
  refine ⟨k_deg + 1, fun m hm ↦ coeff_C_mul_X_pow_pow_eq_zero_of_le hδ hskew hn (by omega) ?_⟩
  calc
    k_deg ≤ m * 1 := by omega
    _ ≤ m * (n - nildeg δ hδ a) := Nat.mul_le_mul_left m (by omega)

/-- Eventual vanishing of the degree-`d * n` coefficient of `(C a * X ^ n) ^ m` for all
sufficiently large `m` whenever `nildeg δ hδ a < n`. -/
theorem exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero (hδ : IsLocallyNilpotent δ)
    (hskew : IsQSkew δ) {a : R} {n : ℕ} (hn : nildeg δ hδ a < n) (d : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) (d * n) = 0 :=
  exists_coeff_C_mul_X_pow_pow_eq_zero hδ hskew hn (d * n)

/-- `IsQSkewWith` specialization of `exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero`. -/
theorem IsQSkewWith.exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero {q : k}
    (h : IsQSkewWith q δ) (hδ : IsLocallyNilpotent δ) {a : R} {n : ℕ} (hn : nildeg δ hδ a < n)
    (d : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, coeff ((C (σ := σ) (δ := δ) a * X ^ n) ^ m) (d * n) = 0 :=
  Papers.arxiv_2605_08100.exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero hδ h.isQSkew hn d

end AsymptoticVanishing

section AsymptoticVanishingRing
variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Uniform quantitative vanishing of `(- (C (c • a) * X ^ n)) ^ m` at degree `k_deg` across all
scalars `c : k` whenever `nildeg δ hδ a < n`, `1 ≤ m`, and `k_deg ≤ m * (n - nildeg δ hδ a)`. -/
theorem coeff_neg_C_smul_mul_X_pow_pow_eq_zero_of_le (hδ : IsLocallyNilpotent δ)
    (hskew : IsQSkew δ) {a : R} {n m k_deg : ℕ} (hn : nildeg δ hδ a < n) (hm : 1 ≤ m)
    (hk : k_deg ≤ m * (n - nildeg δ hδ a)) (c : k) :
    coeff ((- (C (σ := σ) (δ := δ) (c • a) * X ^ n)) ^ m) k_deg = 0 := by
  rw [coeff_neg_C_smul_mul_X_pow_pow,
    coeff_C_mul_X_pow_pow_eq_zero_of_le hδ hskew hn hm hk, smul_zero]

/-- Uniform eventual vanishing of `(- (C (c • a) * X ^ n)) ^ (m + 1)` at every degree `k_deg`
whenever `nildeg δ hδ a < n`, with a bound `M` independent of the scalar `c : k`. -/
theorem exists_coeff_neg_C_smul_mul_X_pow_pow_succ_eq_zero (hδ : IsLocallyNilpotent δ)
    (hskew : IsQSkew δ) {a : R} {n : ℕ} (hn : nildeg δ hδ a < n) (k_deg : ℕ) :
    ∃ M : ℕ, ∀ (c : k), ∀ m ≥ M,
      coeff ((- (C (σ := σ) (δ := δ) (c • a) * X ^ n)) ^ (m + 1)) k_deg = 0 := by
  refine ⟨k_deg, fun c m hm ↦
    coeff_neg_C_smul_mul_X_pow_pow_eq_zero_of_le hδ hskew hn (Nat.succ_pos m) ?_ c⟩
  calc
    k_deg ≤ (m + 1) * 1 := by omega
    _ ≤ (m + 1) * (n - nildeg δ hδ a) := Nat.mul_le_mul_left (m + 1) (by omega)

/-- Eventual vanishing of `(- (C a * X ^ n)) ^ (m + 1)` at every degree `k_deg` whenever
`nildeg δ hδ a < n`. -/
theorem exists_coeff_neg_C_mul_X_pow_pow_succ_eq_zero (hδ : IsLocallyNilpotent δ)
    (hskew : IsQSkew δ) {a : R} {n : ℕ} (hn : nildeg δ hδ a < n) (k_deg : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, coeff ((- (C (σ := σ) (δ := δ) a * X ^ n)) ^ (m + 1)) k_deg = 0 := by
  obtain ⟨M, hM⟩ := exists_coeff_neg_C_smul_mul_X_pow_pow_succ_eq_zero hδ hskew hn k_deg
  exact ⟨M, fun m hm ↦ by simpa using hM 1 m hm⟩

end AsymptoticVanishingRing

/-! ### 6. Noncommutative non-vacuity witness -/

section NonVacuity

/-- Concrete noncommutative benchmark on `Matrix (Fin 2) (Fin 2) ℚ`: conjugation by `diag(1, -1)`
and the inner `σ`-derivation generated by `E₀₁` jointly satisfy `IsLocallyTorsion`,
`IsLocallyNilpotent`, and `IsQSkewWith (-1)` with nontrivial torsion and nilpotency degrees `2`. -/
theorem exists_matrix_qSkew_locallyNilpotent_locallyTorsion :
    ∃ (σ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
      (δ : SigmaDerivation σ.toAlgHom) (hσ : IsLocallyTorsion σ) (hδ : IsLocallyNilpotent δ),
      IsQSkewWith (-1 : ℚ) δ ∧ (∃ a, torDeg σ hσ a = 2) ∧ (∃ b, nildeg δ hδ b = 2) := by
  let sMap : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ :=
    fun A ↦ Matrix.of fun i j ↦ if i = j then A i j else -A i j
  have hs_inv : ∀ A, sMap (sMap A) = A := fun A ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sMap]
  let σ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := sMap, invFun := sMap, left_inv := hs_inv, right_inv := hs_inv
      map_mul' := fun A B ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sMap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      map_add' := fun A B ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sMap] <;> ring
      commutes' := fun c ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sMap, Algebra.algebraMap_eq_smul_one] }
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let δ : SigmaDerivation σ.toAlgHom := SigmaDerivation.inner σ.toAlgHom e01
  have hσ : IsLocallyTorsion σ := fun A ↦ ⟨2, by omega, hs_inv A⟩
  have hδ_sq : ∀ A, δ (δ A) = 0 := fun A ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [δ, σ, sMap, e01, Matrix.mul_apply]
  have hδ : IsLocallyNilpotent δ := fun A ↦ ⟨2, hδ_sq A⟩
  have hskew : IsQSkewWith (-1 : ℚ) δ := ⟨by norm_num, fun A ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [δ, σ, sMap, e01, Matrix.mul_apply]⟩
  have htor : torDeg σ hσ e01 = 2 := by
    refine le_antisymm (torDeg_le hσ (by omega) (hs_inv e01)) ?_
    by_contra hlt
    have heq1 : torDeg σ hσ e01 = 1 := by have := torDeg_pos hσ e01; omega
    have hfix1 : σ e01 = e01 := by simpa [heq1] using iterate_torDeg hσ e01
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hfix1
    simp [σ, sMap, e01] at h01; norm_num at h01
  have hnil : nildeg δ hδ e11 = 2 := by
    refine (nildeg_eq_iff_of_pos (by omega)).mpr ⟨hδ_sq e11, fun h1 ↦ ?_⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h1
    simp [δ, σ, sMap, e01, e11, Matrix.mul_apply] at h01
  exact ⟨σ, δ, hσ, hδ, hskew, ⟨e01, htor⟩, ⟨e11, hnil⟩⟩

end NonVacuity

end Papers.arxiv_2605_08100

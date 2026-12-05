module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Formal Vector Fields, Prepared Form, and Degree-Raising Derivations

Formalizes the formal vector field framework of Section 2 of Jacky Cresson
and Jordy Palafox, "Variance of vector fields -- Definition and properties" (`arXiv:2601.05382`),
using `MvPowerSeries (Fin d) ℂ` and
`Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ)` as canonical carriers.

## Main declarations

- `Papers.arxiv_2601_05382.FormalSeries`, `Papers.arxiv_2601_05382.FormalVF`:
  formal power series `ℂ[[x₁, ..., x_d]]` and formal `ℂ`-derivations (vector fields).
- `Papers.arxiv_2601_05382.weight`, `Papers.arxiv_2601_05382.IsResonant`,
  `Papers.arxiv_2601_05382.totalDeg`, `Papers.arxiv_2601_05382.IsPreparedIndex`:
  resonance pairing `⟨n, λ⟩`, resonance predicate, total degree, and prepared-alphabet indices.
- `Papers.arxiv_2601_05382.linearVF`, `Papers.arxiv_2601_05382.IsHomogDeriv`,
  `Papers.arxiv_2601_05382.RaisesDeg`, `Papers.arxiv_2601_05382.PreparedVF`:
  diagonal linear vector field `X_lin`, homogeneous derivations `B_n` of multidegree `n`,
  degree-raising derivations, and prepared formal vector fields `X_lin + ∑_{n ∈ A} B_n`.
- `Papers.arxiv_2601_05382.IsHomogDeriv.lie_linearVF`,
  `Papers.arxiv_2601_05382.IsHomogDeriv.lie_homog`: bracket identities
  `[X_lin, B_n] = ω(n) • B_n` and homogeneity of `[B_n, B_m]`.

## Source correspondence

- `main.tex` (`\label{infini}`, lines 132–176).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Line 340 writes `[B_c, X_lin] = ω(c) B_c`; with the standard Lie bracket `[Y, θ] = Yθ - θY`,
  we have `[X_lin, B_c] = ω(c) B_c` and `[B_c, X_lin] = -ω(c) B_c` (verified in
  `IsHomogDeriv.lie_linearVF`).
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Formal power series, vector fields, weights, and prepared indices -/

/-- The algebra of formal power series `ℂ[[x₁, ..., x_d]]` in `d` commuting variables. -/
abbrev FormalSeries (d : ℕ) : Type := MvPowerSeries (Fin d) ℂ

/-- A formal vector field on `ℂ^d`, realized as a `ℂ`-derivation of `ℂ[[x₁, ..., x_d]]`. -/
abbrev FormalVF (d : ℕ) : Type := Derivation ℂ (FormalSeries d) (FormalSeries d)

/-- Construct a formal power series `FormalSeries d` from its coefficient function. -/
def ofCoeff {d : ℕ} (c : (Fin d →₀ ℕ) → ℂ) : FormalSeries d := c

/-- Definitional formula for `ofCoeff`. -/
theorem ofCoeff_def {d : ℕ} (c : (Fin d →₀ ℕ) → ℂ) :
    ofCoeff c = (c : FormalSeries d) := by rfl

/-- Coefficient evaluation of `ofCoeff`. -/
@[simp] theorem coeff_ofCoeff {d : ℕ} (c : (Fin d →₀ ℕ) → ℂ) (e : Fin d →₀ ℕ) :
    coeff e (ofCoeff c) = c e := by rfl

section WeightsAndIndices

variable {d : ℕ}

/-- Scalar weight pairing `ω(n) = ∑ i, n i * λ i` for `n ∈ ℤ^d` and eigenvalues `λ : Fin d → ℂ`. -/
def weight (lam : Fin d → ℂ) (n : Fin d → ℤ) : ℂ :=
  ∑ i : Fin d, (n i : ℂ) * lam i

/-- Definitional formula for `weight`. -/
theorem weight_def (lam : Fin d → ℂ) (n : Fin d → ℤ) :
    weight lam n = ∑ i : Fin d, (n i : ℂ) * lam i := by rfl

@[simp] theorem weight_zero (lam : Fin d → ℂ) : weight lam 0 = 0 := by
  simp [weight_def]

@[simp] theorem weight_add (lam : Fin d → ℂ) (m n : Fin d → ℤ) :
    weight lam (m + n) = weight lam m + weight lam n := by
  simp [weight_def, add_mul, Finset.sum_add_distrib]

@[simp] theorem weight_sub (lam : Fin d → ℂ) (m n : Fin d → ℤ) :
    weight lam (m - n) = weight lam m - weight lam n := by
  simp [weight_def, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem weight_neg (lam : Fin d → ℂ) (n : Fin d → ℤ) :
    weight lam (-n) = -weight lam n := by
  simp [weight_def, Finset.sum_neg_distrib]

@[simp] theorem weight_single (lam : Fin d → ℂ) (j : Fin d) (k : ℤ) :
    weight lam (Pi.single j k) = (k : ℂ) * lam j := by
  classical
  rw [weight_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- A letter `n ∈ ℤ^d` is resonant with respect to `lam` iff `weight lam n = 0`. -/
def IsResonant (lam : Fin d → ℂ) (n : Fin d → ℤ) : Prop :=
  weight lam n = 0

/-- Logical unfolding of `IsResonant`. -/
@[simp] theorem isResonant_iff {lam : Fin d → ℂ} {n : Fin d → ℤ} :
    IsResonant lam n ↔ weight lam n = 0 := Iff.rfl

/-- Total degree `|n| = ∑ i, n i` of a multidegree vector `n : Fin d → ℤ`. -/
def totalDeg (n : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, n i

/-- Definitional formula for `totalDeg`. -/
theorem totalDeg_def (n : Fin d → ℤ) : totalDeg n = ∑ i : Fin d, n i := by rfl

@[simp] theorem totalDeg_zero : totalDeg (0 : Fin d → ℤ) = 0 := by
  simp [totalDeg_def]

@[simp] theorem totalDeg_add (m n : Fin d → ℤ) :
    totalDeg (m + n) = totalDeg m + totalDeg n := by
  simp [totalDeg_def, Finset.sum_add_distrib]

@[simp] theorem totalDeg_sub (m n : Fin d → ℤ) :
    totalDeg (m - n) = totalDeg m - totalDeg n := by
  simp [totalDeg_def, Finset.sum_sub_distrib]

@[simp] theorem totalDeg_single (j : Fin d) (k : ℤ) :
    totalDeg (Pi.single j k) = k := by
  classical
  rw [totalDeg_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp] theorem totalDeg_finsupp_coe (e : Fin d →₀ ℕ) :
    totalDeg (fun k ↦ (e k : ℤ)) = (e.degree : ℤ) := by
  rw [totalDeg_def]
  norm_cast
  exact (Finsupp.sum_fintype e (fun _ n ↦ n) (fun _ ↦ rfl)).symm

/-- An index `n : Fin d → ℤ` belongs to a prepared vector field alphabet iff all coordinates are
nonnegative except possibly one equal to `-1`, and `1 ≤ totalDeg n`. -/
def IsPreparedIndex (n : Fin d → ℤ) : Prop :=
  (∃ i : Fin d, -1 ≤ n i ∧ ∀ j : Fin d, j ≠ i → 0 ≤ n j) ∧ 1 ≤ totalDeg n

/-- Characterization of `IsPreparedIndex`. -/
theorem isPreparedIndex_iff {n : Fin d → ℤ} :
    IsPreparedIndex n ↔
      (∃ i : Fin d, -1 ≤ n i ∧ ∀ j : Fin d, j ≠ i → 0 ≤ n j) ∧ 1 ≤ totalDeg n :=
  Iff.rfl

/-- Every coordinate of a prepared index is at least `-1`. -/
theorem IsPreparedIndex.neg_one_le {n : Fin d → ℤ} (hn : IsPreparedIndex n) (k : Fin d) :
    -1 ≤ n k := by
  rcases hn.1 with ⟨i, hi, hj⟩
  by_cases hki : k = i
  · subst hki; exact hi
  · exact le_trans (by decide) (hj k hki)

/-- Every coordinate of a prepared index with `totalDeg n ≤ K` is bounded above by `K + d`. -/
theorem IsPreparedIndex.le_add_card {n : Fin d → ℤ} (hn : IsPreparedIndex n) {K : ℤ}
    (hK : totalDeg n ≤ K) (k : Fin d) :
    n k ≤ K + (d : ℤ) := by
  have hsum : ∑ j ∈ Finset.univ.erase k, n j ≤ K - n k := by
    have hsplit := Finset.add_sum_erase Finset.univ n (Finset.mem_univ k)
    rw [← totalDeg_def] at hsplit
    omega
  have hcard : ((Finset.univ.erase k : Finset (Fin d)).card : ℤ) = (d : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact Fin.elim0 k
    omega
  have hlow : -((d : ℤ) - 1) ≤ ∑ j ∈ Finset.univ.erase k, n j := by
    have hle : ∑ j ∈ Finset.univ.erase k, (-1 : ℤ) ≤ ∑ j ∈ Finset.univ.erase k, n j :=
      Finset.sum_le_sum fun j _ ↦ hn.neg_one_le j
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle
    linarith
  omega

/-- For any bound `K : ℕ`, there are only finitely many prepared indices of total degree `≤ K`. -/
theorem finite_isPreparedIndex_totalDeg_le (d K : ℕ) :
    {n : Fin d → ℤ | IsPreparedIndex n ∧ totalDeg n ≤ K}.Finite := by
  have hS : {n : Fin d → ℤ | ∀ k, n k ∈ Set.Icc (-1 : ℤ) (K + d)}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_Icc (-1 : ℤ) (K + d)
  refine hS.subset fun n ⟨hn, hK⟩ k ↦ ⟨hn.neg_one_le k, hn.le_add_card hK k⟩

/-- Canonical finite superset of all prepared indices of total degree `≤ K`. -/
noncomputable def preparedIndexFinset (d K : ℕ) : Finset (Fin d → ℤ) :=
  (finite_isPreparedIndex_totalDeg_le d K).toFinset

/-- Membership in `preparedIndexFinset d K`. -/
@[simp] theorem mem_preparedIndexFinset {d K : ℕ} {n : Fin d → ℤ} :
    n ∈ preparedIndexFinset d K ↔ IsPreparedIndex n ∧ totalDeg n ≤ K :=
  (finite_isPreparedIndex_totalDeg_le d K).mem_toFinset

end WeightsAndIndices

/-! ### 2. Diagonal linear vector field, homogeneous derivations, and degree raising -/

section HomogVectorFields

variable {d : ℕ}

/-- The diagonal linear formal vector field `X_lin = ∑ i, λ_i x_i ∂_{x_i}`. -/
noncomputable def linearVF (lam : Fin d → ℂ) : FormalVF d :=
  MvPowerSeries.mkDerivation ℂ (Fin d) (fun i ↦ MvPowerSeries.C (lam i) * MvPowerSeries.X i)

/-- Defining formula for `linearVF`. -/
theorem linearVF_def (lam : Fin d → ℂ) :
    linearVF lam =
      MvPowerSeries.mkDerivation ℂ (Fin d)
        (fun i ↦ MvPowerSeries.C (lam i) * MvPowerSeries.X i) := by rfl

@[simp] theorem linearVF_X (lam : Fin d → ℂ) (i : Fin d) :
    linearVF lam (X i) = C (lam i) * X i :=
  mkDerivation_X _ i

private lemma single_le_iff_pos {i : Fin d} {e : Fin d →₀ ℕ} :
    Finsupp.single i 1 ≤ e ↔ 1 ≤ e i := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    simpa using h i
  · intro h k
    by_cases hk : k = i
    · subst hk; simpa using h
    · simp [Finsupp.single_eq_of_ne hk]

/-- Coefficient action of `linearVF lam` on any series `f : FormalSeries d`. -/
@[simp] theorem coeff_linearVF (lam : Fin d → ℂ) (e : Fin d →₀ ℕ) (f : FormalSeries d) :
    coeff e (linearVF lam f) = (∑ i : Fin d, (e i : ℂ) * lam i) * coeff e f := by
  classical
  rw [linearVF_def, mkDerivation_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm (pderiv i f), mul_assoc, coeff_C_mul, X_def, coeff_monomial_mul]
  split_ifs with hi
  · rw [one_mul, coeff_pderiv]
    let e' : Fin d →₀ ℕ := e - Finsupp.single i 1
    have hi1 : 1 ≤ e i := single_le_iff_pos.mp hi
    have hsub : e' + Finsupp.single i 1 = e := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [e']; omega
      · simp [e', Finsupp.single_eq_of_ne hk]
    have heq : (e' i : ℂ) + 1 = (e i : ℂ) := by
      have hn : e' i + 1 = e i := by simp [e']; omega
      exact_mod_cast hn
    change lam i * (coeff (e' + Finsupp.single i 1) f * ((e' i : ℂ) + 1)) =
      (e i : ℂ) * lam i * coeff e f
    rw [hsub, heq]
    ring
  · have hzero : e i = 0 := by
      have hnot : ¬ 1 ≤ e i := fun h ↦ hi (single_le_iff_pos.mpr h)
      omega
    simp [hzero]

/-- A formal derivation `D : FormalVF d` is homogeneous of multidegree `n : Fin d → ℤ` if for
every coordinate `j`, `D (X j)` is supported exclusively on the multidegree `e_j + n`. -/
def IsHomogDeriv (n : Fin d → ℤ) (D : FormalVF d) : Prop :=
  ∀ (j : Fin d) (e : Fin d →₀ ℕ),
    (fun k ↦ (e k : ℤ)) ≠ Pi.single j 1 + n → coeff e (D (X j)) = 0

/-- Logical unfolding of `IsHomogDeriv`. -/
theorem isHomogDeriv_iff {n : Fin d → ℤ} {D : FormalVF d} :
    IsHomogDeriv n D ↔
      ∀ (j : Fin d) (e : Fin d →₀ ℕ),
        (fun k ↦ (e k : ℤ)) ≠ Pi.single j 1 + n → coeff e (D (X j)) = 0 :=
  Iff.rfl

@[simp] theorem isHomogDeriv_zero (n : Fin d → ℤ) : IsHomogDeriv n (0 : FormalVF d) := by
  intro j e _
  simp

theorem IsHomogDeriv.add {n : Fin d → ℤ} {D₁ D₂ : FormalVF d}
    (h₁ : IsHomogDeriv n D₁) (h₂ : IsHomogDeriv n D₂) : IsHomogDeriv n (D₁ + D₂) := by
  intro j e he
  simp [h₁ j e he, h₂ j e he]

theorem IsHomogDeriv.neg {n : Fin d → ℤ} {D : FormalVF d} (h : IsHomogDeriv n D) :
    IsHomogDeriv n (-D) := by
  intro j e he
  simp [h j e he]

theorem IsHomogDeriv.sub {n : Fin d → ℤ} {D₁ D₂ : FormalVF d}
    (h₁ : IsHomogDeriv n D₁) (h₂ : IsHomogDeriv n D₂) : IsHomogDeriv n (D₁ - D₂) := by
  intro j e he
  simp [h₁ j e he, h₂ j e he]

theorem IsHomogDeriv.smul {n : Fin d → ℤ} (c : ℂ) {D : FormalVF d}
    (h : IsHomogDeriv n D) : IsHomogDeriv n (c • D) := by
  intro j e he
  simp [h j e he]

/-- Coefficient formula for an arbitrary formal derivation `D` evaluated on a power series `f`. -/
theorem coeff_derivation_apply (D : FormalVF d) (e : Fin d →₀ ℕ) (f : FormalSeries d) :
    coeff e (D f) =
      ∑ j : Fin d, ∑ u ∈ Finset.antidiagonal e,
        coeff u.1 (pderiv j f) * coeff u.2 (D (X j)) := by
  classical
  rw [derivation_apply_eq_sum_pderiv_smul D f, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, coeff_mul]

/-- Every formal derivation lowers total degree by at most `1`: `coeff e (D f) = 0` whenever
`f` vanishes on all monomials of total degree `≤ e.degree + 1`. -/
theorem coeff_derivation_eq_zero_of_lt_add_two (D : FormalVF d) {k : ℕ} {f : FormalSeries d}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < k + 1 → coeff m f = 0)
    {e : Fin d →₀ ℕ} (he : e.degree < k) :
    coeff e (D f) = 0 := by
  classical
  rw [coeff_derivation_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have hdeg_e : uv.1.degree + uv.2.degree = e.degree := by rw [← map_add, huv]
  have hlt : (uv.1 + Finsupp.single j 1 : Fin d →₀ ℕ).degree < k + 1 := by
    rw [map_add, Finsupp.degree_single]
    omega
  rw [coeff_pderiv, hf _ hlt, zero_mul, zero_mul]

private lemma finsupp_single_int_coe (j k : Fin d) :
    ((Finsupp.single j (1 : ℕ)) k : ℤ) = (Pi.single j (1 : ℤ) : Fin d → ℤ) k := by
  by_cases hk : k = j
  · subst hk; simp
  · simp [Finsupp.single_eq_of_ne hk, Pi.single_eq_of_ne hk]

/-- A homogeneous derivation of multidegree `n` maps monomial `x^m` exclusively into multidegree
`m + n`. -/
theorem IsHomogDeriv.coeff_apply_monomial_eq_zero {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) {m e : Fin d →₀ ℕ} (a : ℂ)
    (he : (fun k ↦ (e k : ℤ)) ≠ (fun k ↦ (m k : ℤ)) + n) :
    coeff e (D (monomial m a)) = 0 := by
  classical
  rw [coeff_derivation_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases h₂ : (fun k ↦ (uv.2 k : ℤ)) = Pi.single j 1 + n
  · by_cases h₁ : (uv.1 + Finsupp.single j 1 : Fin d →₀ ℕ) = m
    · exfalso
      apply he
      ext k
      have hk := congrArg (fun f ↦ (f k : ℤ)) huv
      have hk1 := congrArg (fun f ↦ (f k : ℤ)) h₁
      have hk2 := congrFun h₂ k
      have hjs := finsupp_single_int_coe j k
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add] at hk hk1 hk2 ⊢
      omega
    · rw [coeff_pderiv, coeff_monomial, ite_eq_right h₁, zero_mul, zero_mul]
  · rw [hD j uv.2 h₂, mul_zero]

/-- If `f` vanishes below total degree `k` and `D` is homogeneous of multidegree `n`, then `D f`
vanishes below total degree `k + totalDeg n`. -/
theorem IsHomogDeriv.coeff_eq_zero_of_lt_add {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) {k : ℕ} {f : FormalSeries d}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < k → coeff m f = 0)
    {e : Fin d →₀ ℕ} (he : (e.degree : ℤ) < k + totalDeg n) :
    coeff e (D f) = 0 := by
  classical
  rw [coeff_derivation_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases h₂ : (fun k ↦ (uv.2 k : ℤ)) = Pi.single j 1 + n
  · have hdeg2 : (uv.2.degree : ℤ) = 1 + totalDeg n := by
      calc (uv.2.degree : ℤ)
          = totalDeg (fun k ↦ (uv.2 k : ℤ)) := (totalDeg_finsupp_coe uv.2).symm
        _ = totalDeg (Pi.single j 1 + n) := congrArg totalDeg h₂
        _ = 1 + totalDeg n := by rw [totalDeg_add, totalDeg_single]
    have hdeg_e : uv.1.degree + uv.2.degree = e.degree := by rw [← map_add, huv]
    have hlt : (uv.1 + Finsupp.single j 1 : Fin d →₀ ℕ).degree < k := by
      rw [map_add, Finsupp.degree_single]
      omega
    rw [coeff_pderiv, hf _ hlt, zero_mul, zero_mul]
  · rw [hD j uv.2 h₂, mul_zero]

/-- Predicate that a formal derivation `B : FormalVF d` strictly raises total degree by at least
`1`: whenever `f` vanishes below degree `k`, `B f` vanishes below degree `k + 1`. -/
def RaisesDeg (B : FormalVF d) : Prop :=
  ∀ k (f : FormalSeries d),
    (∀ m : Fin d →₀ ℕ, m.degree < k → coeff m f = 0) →
      ∀ e : Fin d →₀ ℕ, e.degree < k + 1 → coeff e (B f) = 0

/-- Logical unfolding of `RaisesDeg`. -/
@[simp] theorem raisesDeg_iff {B : FormalVF d} :
    RaisesDeg B ↔
      ∀ k (f : FormalSeries d),
        (∀ m : Fin d →₀ ℕ, m.degree < k → coeff m f = 0) →
          ∀ e : Fin d →₀ ℕ, e.degree < k + 1 → coeff e (B f) = 0 :=
  Iff.rfl

theorem raisesDeg_zero : RaisesDeg (0 : FormalVF d) := by
  intro _ _ _ _ _
  simp

theorem RaisesDeg.add {B₁ B₂ : FormalVF d} (h₁ : RaisesDeg B₁) (h₂ : RaisesDeg B₂) :
    RaisesDeg (B₁ + B₂) := by
  intro k f hf e he
  simp [h₁ k f hf e he, h₂ k f hf e he]

theorem RaisesDeg.neg {B : FormalVF d} (h : RaisesDeg B) : RaisesDeg (-B) := by
  intro k f hf e he
  simp [h k f hf e he]

theorem RaisesDeg.sub {B₁ B₂ : FormalVF d} (h₁ : RaisesDeg B₁) (h₂ : RaisesDeg B₂) :
    RaisesDeg (B₁ - B₂) := by
  intro k f hf e he
  simp [h₁ k f hf e he, h₂ k f hf e he]

theorem RaisesDeg.smul (c : ℂ) {B : FormalVF d} (h : RaisesDeg B) : RaisesDeg (c • B) := by
  intro k f hf e he
  simp [h k f hf e he]

/-- If `1 ≤ totalDeg n`, any homogeneous derivation of multidegree `n` satisfies `RaisesDeg`. -/
theorem IsHomogDeriv.raisesDeg {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) (hn : 1 ≤ totalDeg n) : RaisesDeg D :=
  fun _ _ hf _ he ↦ hD.coeff_eq_zero_of_lt_add hf (by omega)

/-- If `B (X j)` vanishes on degrees `≤ 1` for all `j`, then `B` satisfies `RaisesDeg`. -/
theorem raisesDeg_of_coeff_X_le_one {B : FormalVF d}
    (hB : ∀ j (u : Fin d →₀ ℕ), u.degree ≤ 1 → coeff u (B (X j)) = 0) :
    RaisesDeg B := by
  classical
  intro k f hf e he
  rw [coeff_derivation_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu2 : uv.2.degree ≤ 1
  · rw [hB j uv.2 hu2, mul_zero]
  · have hdeg_e : uv.1.degree + uv.2.degree = e.degree := by rw [← map_add, huv]
    have hlt : (uv.1 + Finsupp.single j 1 : Fin d →₀ ℕ).degree < k := by
      rw [map_add, Finsupp.degree_single]
      omega
    rw [coeff_pderiv, hf _ hlt, zero_mul, zero_mul]

/-- Any prepared index `n` with `IsHomogDeriv n D` satisfies `RaisesDeg D`. -/
theorem IsHomogDeriv.raisesDeg_of_prepared {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) (hn : IsPreparedIndex n) : RaisesDeg D :=
  hD.raisesDeg hn.2

/-- Every homogeneous derivation `D` of multidegree `n` satisfies `[X_lin, D] = ω(n) • D`. -/
theorem IsHomogDeriv.lie_linearVF (lam : Fin d → ℂ) {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) :
    ⁅linearVF lam, D⁆ = weight lam n • D := by
  classical
  refine derivation_ext fun j ↦ ?_
  ext e
  rw [Derivation.commutator_apply, map_sub, smul_apply, coeff_smul, coeff_linearVF]
  by_cases he : (fun k ↦ (e k : ℤ)) = Pi.single j 1 + n
  · have hX : D (linearVF lam (X j)) = lam j • D (X j) := by
      rw [linearVF_X, ← smul_eq_C_mul, D.map_smul]
    rw [hX, coeff_smul]
    have hsum : (∑ i : Fin d, (e i : ℂ) * lam i) = lam j + weight lam n := by
      calc (∑ i : Fin d, (e i : ℂ) * lam i)
          = ∑ i : Fin d, (((Pi.single j (1 : ℤ) : Fin d → ℤ) i + n i : ℤ) : ℂ) * lam i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h := congrFun he i
            simp only [Pi.add_apply] at h
            exact congrArg (fun z : ℤ ↦ (z : ℂ) * lam i) h
        _ = weight lam (Pi.single j 1 + n) := by simp [weight_def]
        _ = lam j + weight lam n := by rw [weight_add, weight_single, Int.cast_one, one_mul]
    rw [hsum]
    ring
  · have hX : coeff e (D (linearVF lam (X j))) = 0 := by
      rw [linearVF_X, ← smul_eq_C_mul, D.map_smul, coeff_smul, hD j e he, mul_zero]
    rw [hD j e he, hX, mul_zero, sub_zero, mul_zero]

/-- The Lie bracket `[D₁, D₂]` of homogeneous derivations of multidegrees `n₁` and `n₂` is
homogeneous of multidegree `n₁ + n₂`. -/
theorem IsHomogDeriv.lie_homog {n₁ n₂ : Fin d → ℤ} {D₁ D₂ : FormalVF d}
    (h₁ : IsHomogDeriv n₁ D₁) (h₂ : IsHomogDeriv n₂ D₂) :
    IsHomogDeriv (n₁ + n₂) ⁅D₁, D₂⁆ := by
  classical
  intro j e he
  rw [Derivation.commutator_apply, map_sub]
  have h12 : coeff e (D₁ (D₂ (X j))) = 0 := by
    rw [coeff_derivation_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu2 : (fun i ↦ (uv.2 i : ℤ)) = Pi.single k 1 + n₁
    · have hneq : (fun i ↦ (((uv.1 + Finsupp.single k 1 : Fin d →₀ ℕ) i : ℤ))) ≠
          Pi.single j 1 + n₂ := by
        intro heq
        apply he
        ext i
        have hi := congrArg (fun f ↦ (f i : ℤ)) huv
        have hi1 := congrFun heq i
        have hi2 := congrFun hu2 i
        have hks := finsupp_single_int_coe k i
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add] at hi hi1 hi2 ⊢
        omega
      rw [coeff_pderiv, h₂ j _ hneq, zero_mul, zero_mul]
    · rw [h₁ k uv.2 hu2, mul_zero]
  have h21 : coeff e (D₂ (D₁ (X j))) = 0 := by
    rw [coeff_derivation_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu2 : (fun i ↦ (uv.2 i : ℤ)) = Pi.single k 1 + n₂
    · have hneq : (fun i ↦ (((uv.1 + Finsupp.single k 1 : Fin d →₀ ℕ) i : ℤ))) ≠
          Pi.single j 1 + n₁ := by
        intro heq
        apply he
        ext i
        have hi := congrArg (fun f ↦ (f i : ℤ)) huv
        have hi1 := congrFun heq i
        have hi2 := congrFun hu2 i
        have hks := finsupp_single_int_coe k i
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add] at hi hi1 hi2 ⊢
        omega
      rw [coeff_pderiv, h₁ j _ hneq, zero_mul, zero_mul]
    · rw [h₂ k uv.2 hu2, mul_zero]
  rw [h12, h21, sub_zero]

/-- Any nonzero homogeneous derivation of multidegree `n` with `1 ≤ totalDeg n` has a prepared
index `n`. -/
theorem IsHomogDeriv.isPreparedIndex_of_ne_zero {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) (hdeg : 1 ≤ totalDeg n) (hne : D ≠ 0) :
    IsPreparedIndex n := by
  refine ⟨?_, hdeg⟩
  have hX : ∃ j : Fin d, D (X j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (derivation_ext h)
  rcases hX with ⟨j, hj⟩
  have he : ∃ e : Fin d →₀ ℕ, coeff e (D (X j)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj (MvPowerSeries.ext h)
  rcases he with ⟨e, he⟩
  have hrel : (fun k ↦ (e k : ℤ)) = Pi.single j 1 + n := by
    by_contra hneq
    exact he (hD j e hneq)
  refine ⟨j, ?_, ?_⟩
  · have h := congrFun hrel j
    simp only [Pi.add_apply, Pi.single_eq_same] at h
    omega
  · intro i hij
    have h := congrFun hrel i
    simp only [Pi.add_apply, Pi.single_eq_of_ne hij] at h
    omega

end HomogVectorFields

/-! ### 3. Prepared formal vector fields -/

/-- A formal vector field in prepared form `X = X_lin + ∑_{n ∈ A} B_n`. -/
structure PreparedVF (d : ℕ) where
  /-- Linear diagonal eigenvalues `λ = (λ₁, ..., λ_d) ∈ ℂ^d`. -/
  eig : Fin d → ℂ
  /-- Alphabet `A(X) ⊂ ℤ^d` of prepared multidegree indices. -/
  alphabet : Set (Fin d → ℤ)
  /-- Every index in `A(X)` satisfies the prepared condition (at most one `-1` coordinate and
  total degree `≥ 1`). -/
  alphabet_prepared : ∀ n ∈ alphabet, IsPreparedIndex n
  /-- Homogeneous vector field component `B_n` of multidegree `n`. -/
  term : (Fin d → ℤ) → FormalVF d
  /-- Each `B_n` is homogeneous of multidegree `n`. -/
  term_homog : ∀ n, IsHomogDeriv n (term n)
  /-- Terms outside `A(X)` vanish (`B_n = 0` for `n ∉ A(X)`). -/
  term_outside : ∀ n, n ∉ alphabet → term n = 0

namespace PreparedVF

variable {d : ℕ}

/-- Only finitely many terms `X.term n (X j)` can contribute to a given monomial `e`. -/
theorem coeff_term_X_eq_zero_of_notMem {X : PreparedVF d} {j : Fin d} {e : Fin d →₀ ℕ}
    {n : Fin d → ℤ} (hn : n ∉ preparedIndexFinset d e.degree) :
    coeff e (X.term n (MvPowerSeries.X j)) = 0 := by
  by_cases hmem : n ∈ X.alphabet
  · have hprep := X.alphabet_prepared n hmem
    have hdeg : ¬ totalDeg n ≤ e.degree := fun hle ↦ hn (mem_preparedIndexFinset.mpr ⟨hprep, hle⟩)
    apply X.term_homog n j e
    intro heq
    apply hdeg
    have htd := congrArg totalDeg heq
    rw [totalDeg_finsupp_coe, totalDeg_add, totalDeg_single] at htd
    omega
  · rw [X.term_outside n hmem, zero_apply, coeff_zero]

/-- Coordinate component series of the nonlinear part `∑_{n ∈ A(X)} B_n(X_j)`. -/
noncomputable def nonlinComp (X : PreparedVF d) (j : Fin d) : FormalSeries d :=
  ofCoeff fun e ↦ ∑ n ∈ preparedIndexFinset d e.degree, coeff e (X.term n (MvPowerSeries.X j))

/-- Coefficient formula for `PreparedVF.nonlinComp`. -/
@[simp] theorem coeff_nonlinComp (X : PreparedVF d) (j : Fin d) (e : Fin d →₀ ℕ) :
    coeff e (X.nonlinComp j) =
      ∑ n ∈ preparedIndexFinset d e.degree, coeff e (X.term n (MvPowerSeries.X j)) := by
  rfl

/-- The nonlinear formal vector field `∑_{n ∈ A(X)} B_n`. -/
noncomputable def nonlinOp (X : PreparedVF d) : FormalVF d :=
  MvPowerSeries.mkDerivation ℂ (Fin d) X.nonlinComp

/-- Defining formula for `PreparedVF.nonlinOp`. -/
theorem nonlinOp_def (X : PreparedVF d) :
    X.nonlinOp = MvPowerSeries.mkDerivation ℂ (Fin d) X.nonlinComp := by rfl

/-- Evaluation of `nonlinOp` on `X j` at monomial `e`. -/
@[simp] theorem coeff_nonlinOp_X (X : PreparedVF d) (j : Fin d) (e : Fin d →₀ ℕ) :
    coeff e (X.nonlinOp (MvPowerSeries.X j)) =
      ∑ n ∈ preparedIndexFinset d e.degree, coeff e (X.term n (MvPowerSeries.X j)) := by
  rw [nonlinOp_def, mkDerivation_X, coeff_nonlinComp]

/-- The nonlinear part `X.nonlinOp` strictly raises total degree by at least `1`. -/
theorem raisesDeg_nonlinOp (X : PreparedVF d) : RaisesDeg X.nonlinOp := by
  refine raisesDeg_of_coeff_X_le_one fun j u hu ↦ ?_
  rw [coeff_nonlinOp_X]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  by_cases hmem : n ∈ X.alphabet
  · have hprep := X.alphabet_prepared n hmem
    apply X.term_homog n j u
    intro heq
    have htd := congrArg totalDeg heq
    rw [totalDeg_finsupp_coe, totalDeg_add, totalDeg_single] at htd
    have h1 := hprep.2
    omega
  · rw [X.term_outside n hmem, zero_apply, coeff_zero]

/-- The total formal vector field `X_lin + ∑_{n ∈ A(X)} B_n` as a `FormalVF d`. -/
noncomputable def totalOp (X : PreparedVF d) : FormalVF d :=
  linearVF X.eig + X.nonlinOp

/-- Defining formula for `PreparedVF.totalOp`. -/
theorem totalOp_def (X : PreparedVF d) :
    X.totalOp = linearVF X.eig + X.nonlinOp := by rfl

/-- Evaluation of the total vector field on `X j` at monomial `e`. -/
@[simp] theorem coeff_totalOp_X (X : PreparedVF d) (j : Fin d) (e : Fin d →₀ ℕ) :
    coeff e (X.totalOp (MvPowerSeries.X j)) =
      coeff e (linearVF X.eig (MvPowerSeries.X j)) +
        ∑ n ∈ preparedIndexFinset d e.degree, coeff e (X.term n (MvPowerSeries.X j)) := by
  rw [totalOp_def, add_apply, map_add, coeff_nonlinOp_X]

end PreparedVF

end Papers.arxiv_2601_05382

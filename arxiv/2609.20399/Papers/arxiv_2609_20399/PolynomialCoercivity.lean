module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Noren Myhr, Sølve Eidnes, J. Nathan
   Kutz, "SIPHy: Sparse identification of port-Hamiltonian systems from noisy data",
   arXiv:2609.20399, https://arxiv.org/abs/2609.20399. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CompositionSubdiff
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear Coercivity Condition for Restricted Polynomial Hamiltonians

This module formalizes Section 4.3 of Myhr, Eidnes, and Kutz,
*SIPHy: Sparse identification of port-Hamiltonian systems from noisy data* (`arXiv:2609.20399`),
establishing linear coefficient conditions guaranteeing norm coercivity of restricted polynomial
Hamiltonians and boundedness of their sublevel sets and conservative trajectories.

## Main declarations

* `Papers.arxiv_2609_20399.evalMonomial`: evaluation of a multi-index monomial
  `z ↦ ∏ j, (z j) ^ (α j)` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2609_20399.restrictedPolyHamiltonian`: restricted polynomial Hamiltonian
  combining lower-order monomials of degree `≤ p - 1` with unmixed even-degree leading terms
  `∑ j, aLead j * (z j) ^ p`.
* `Papers.arxiv_2609_20399.sum_le_leadingEvenSum`,
  `Papers.arxiv_2609_20399.leadingEvenSum_ge_norm_pow`: lower bounds on the even-degree leading
  part in terms of `ℓ^p` and Euclidean norms.
* `Papers.arxiv_2609_20399.abs_evalMonomial_le_norm_pow`,
  `Papers.arxiv_2609_20399.abs_lowerOrderSum_le`: upper bounds on the lower-order polynomial
  part of degree at most `p - 1`.
* `Papers.arxiv_2609_20399.restrictedPolyHamiltonian_growth`,
  `Papers.arxiv_2609_20399.restrictedPolyHamiltonian_tendsto_cobounded`,
  `Papers.arxiv_2609_20399.restrictedPolyHamiltonian_isNormCoercive`: linear coercivity
  condition.
* `Papers.arxiv_2609_20399.isBounded_sublevel_restrictedPolyHamiltonian`,
  `Papers.arxiv_2609_20399.isBounded_range_of_const_restrictedPolyHamiltonian`,
  `Papers.arxiv_2609_20399.isBounded_range_of_conservative_phTrajectory`: boundedness of all
  sublevel sets and conservative Hamiltonian trajectories.

## Source correspondence

* `main.tex`, Section 4.1 (`\eqref{eq:index_set}`, lines 478–498):
  `evalMonomial`, `restrictedPolyHamiltonian`.
* `main.tex`, Section 4.3 (`\label{thm:coercivity}`, lines 603–650):
  `sum_le_leadingEvenSum`, `leadingEvenSum_ge_norm_pow`, `abs_evalMonomial_le_norm_pow`,
  `abs_lowerOrderSum_le`, `restrictedPolyHamiltonian_growth`,
  `restrictedPolyHamiltonian_tendsto_cobounded`, `restrictedPolyHamiltonian_isNormCoercive`.
* `main.tex`, Section 4.3 (lines 600–601):
  `isBounded_sublevel_restrictedPolyHamiltonian`,
  `isBounded_range_of_const_restrictedPolyHamiltonian`,
  `exists_norm_le_of_const_restrictedPolyHamiltonian`,
  `isBounded_range_of_conservative_phTrajectory`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Set

namespace Papers.arxiv_2609_20399

/-! ### Restricted polynomial Hamiltonians -/

section Definitions

/-- Evaluation of a multi-index monomial `∏ j, (z j) ^ (α j)` at `z : EuclideanSpace ℝ (Fin n)`. -/
def evalMonomial {n : ℕ} (α : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ j : Fin n, (z j) ^ (α j)

/-- Definitional formula for `evalMonomial`. -/
theorem evalMonomial_def {n : ℕ} (α : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    evalMonomial α z = ∏ j : Fin n, (z j) ^ (α j) := by rfl

/-- Coordinate product evaluation of `evalMonomial`. -/
@[simp, grind =]
theorem evalMonomial_apply {n : ℕ} (α : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    evalMonomial α z = ∏ j : Fin n, (z j) ^ (α j) := by rfl

/-- Restricted polynomial Hamiltonian combining `L` lower-order monomials indexed by `α` with
coefficients `aLower` and unmixed degree-`p` diagonal powers `∑ j, aLead j * (z j) ^ p`. -/
def restrictedPolyHamiltonian {n : ℕ} (L : ℕ) (α : Fin L → (Fin n → ℕ))
    (aLower : Fin L → ℝ) (aLead : Fin n → ℝ) (p : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin L, aLower i * evalMonomial (α i) z) + ∑ j : Fin n, aLead j * (z j) ^ p

/-- Definitional formula for `restrictedPolyHamiltonian`. -/
theorem restrictedPolyHamiltonian_def {n : ℕ} (L : ℕ) (α : Fin L → (Fin n → ℕ))
    (aLower : Fin L → ℝ) (aLead : Fin n → ℝ) (p : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    restrictedPolyHamiltonian L α aLower aLead p z =
      (∑ i : Fin L, aLower i * evalMonomial (α i) z) + ∑ j : Fin n, aLead j * (z j) ^ p := by rfl

/-- Evaluation formula for `restrictedPolyHamiltonian`. -/
@[simp, grind =]
theorem restrictedPolyHamiltonian_apply {n : ℕ} (L : ℕ) (α : Fin L → (Fin n → ℕ))
    (aLower : Fin L → ℝ) (aLead : Fin n → ℝ) (p : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    restrictedPolyHamiltonian L α aLower aLead p z =
      (∑ i : Fin L, aLower i * evalMonomial (α i) z) + ∑ j : Fin n, aLead j * (z j) ^ p := by rfl

end Definitions

/-! ### Leading even-degree lower bound -/

section LeadingLowerBound

/-- When `p` is even and `ε ≤ aLead j` for every coordinate `j`, the leading diagonal form is
bounded below by `ε * ∑ j, |z j| ^ p`. -/
theorem sum_le_leadingEvenSum {n p : ℕ} (hp : Even p) {ε : ℝ} {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) (z : EuclideanSpace ℝ (Fin n)) :
    ε * ∑ j : Fin n, |z j| ^ p ≤ ∑ j : Fin n, aLead j * (z j) ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpow : |z j| ^ p = (z j) ^ p := hp.pow_abs (z j)
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (haLead j) (hp.pow_nonneg (z j))

/-- In `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, some coordinate satisfies
`‖z‖ ≤ Real.sqrt n * |z j₀|`. -/
theorem norm_le_sqrt_mul_coord {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ j₀ : Fin n, ‖z‖ ≤ Real.sqrt n * |z j₀| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |z j|) hne
  refine ⟨j₀, ?_⟩
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt n * |z j₀|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin n, ‖z j‖ ^ 2 ≤ ∑ _ : Fin n, |z j₀| ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hj₀ j (Finset.mem_univ j))
    have hconst : ∑ _ : Fin n, |z j₀| ^ 2 = (Real.sqrt n * |z j₀|) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hsum.trans_eq hconst
  have hnonneg : 0 ≤ Real.sqrt n * |z j₀| := mul_nonneg (Real.sqrt_nonneg n) (abs_nonneg _)
  nlinarith [norm_nonneg z]

/-- Explicit `ℓ^p`-to-Euclidean norm-equivalence lower bound on `EuclideanSpace ℝ (Fin n)` for
`1 ≤ n`: `((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p ≤ ∑ j, |z j| ^ p`. -/
theorem norm_pow_le_sum_abs_pow {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p ≤ ∑ j : Fin n, |z j| ^ p := by
  obtain ⟨j₀, hj₀⟩ := norm_le_sqrt_mul_coord hn z
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hcoord : (Real.sqrt n)⁻¹ * ‖z‖ ≤ |z j₀| := by
    rw [inv_mul_le_iff₀ hsqrt_pos]
    exact hj₀
  have hpow : ((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p ≤ |z j₀| ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (norm_nonneg z)) hcoord p
  exact hpow.trans (Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (z j)) p)
    (Finset.mem_univ j₀))

/-- Positive norm-equivalence constant `c_p = (Real.sqrt n)⁻¹ ^ p > 0` for `1 ≤ n`. -/
theorem inv_sqrt_pow_pos {n : ℕ} (hn : 1 ≤ n) (p : ℕ) : 0 < (Real.sqrt n)⁻¹ ^ p :=
  pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) p

/-- Combined Euclidean norm lower bound for the even-degree leading part on
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem leadingEvenSum_ge_norm_pow {n p : ℕ} (hn : 1 ≤ n) (hp : Even p) {ε : ℝ}
    (hε : 0 ≤ ε) {aLead : Fin n → ℝ} (haLead : ∀ j : Fin n, ε ≤ aLead j)
    (z : EuclideanSpace ℝ (Fin n)) :
    ε * ((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p ≤ ∑ j : Fin n, aLead j * (z j) ^ p := by
  calc ε * ((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p
      = ε * (((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p) := by ring
    _ ≤ ε * ∑ j : Fin n, |z j| ^ p :=
        mul_le_mul_of_nonneg_left (norm_pow_le_sum_abs_pow hn p z) hε
    _ ≤ ∑ j : Fin n, aLead j * (z j) ^ p := sum_le_leadingEvenSum hp haLead z

end LeadingLowerBound

/-! ### Lower-order polynomial bound -/

section LowerOrderBound

/-- Absolute value of a monomial equals the product of coordinate absolute-value powers. -/
theorem abs_evalMonomial {n : ℕ} (α : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    |evalMonomial α z| = ∏ j : Fin n, |z j| ^ (α j) := by
  rw [evalMonomial_apply, Finset.abs_prod]
  refine Finset.prod_congr rfl fun j _ ↦ abs_pow (z j) (α j)

/-- A monomial of total degree `∑ j, β j` satisfies `|evalMonomial β z| ≤ ‖z‖ ^ (∑ j, β j)`. -/
theorem abs_evalMonomial_le_norm_pow {n : ℕ} (β : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    |evalMonomial β z| ≤ ‖z‖ ^ (∑ j : Fin n, β j) := by
  rw [abs_evalMonomial, ← Finset.prod_pow_eq_pow_sum]
  have hprod : ∀ s : Finset (Fin n),
      ∏ j ∈ s, |z j| ^ (β j) ≤ ∏ j ∈ s, ‖z‖ ^ (β j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le : |z a| ^ (β a) ≤ ‖z‖ ^ (β a) := by
        have hj : |z a| ≤ ‖z‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z a
        exact pow_le_pow_left₀ (abs_nonneg (z a)) hj (β a)
      exact mul_le_mul ha_le ih
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg (z j)) (β j))
        (pow_nonneg (norm_nonneg z) (β a))
  exact hprod Finset.univ

/-- For any `r ≥ 0` and `d ≤ m`, `r ^ d ≤ 1 + r ^ m`. -/
theorem pow_le_one_add_pow_of_le {r : ℝ} (hr : 0 ≤ r) {d m : ℕ} (hdm : d ≤ m) :
    r ^ d ≤ 1 + r ^ m := by
  rcases le_or_gt r 1 with hle | hgt
  · have hd : r ^ d ≤ 1 := pow_le_one₀ hr hle
    linarith [pow_nonneg hr m]
  · have hm : r ^ d ≤ r ^ m := pow_le_pow_right₀ hgt.le hdm
    linarith

/-- Any monomial of total degree at most `p - 1` satisfies
`|evalMonomial β z| ≤ 1 + ‖z‖ ^ (p - 1)`. -/
theorem abs_evalMonomial_le_one_add_norm_pow {n p : ℕ} {β : Fin n → ℕ}
    (hβ : ∑ j : Fin n, β j ≤ p - 1) (z : EuclideanSpace ℝ (Fin n)) :
    |evalMonomial β z| ≤ 1 + ‖z‖ ^ (p - 1) :=
  (abs_evalMonomial_le_norm_pow β z).trans (pow_le_one_add_pow_of_le (norm_nonneg z) hβ)

/-- Upper bound on the lower-order polynomial sum of degree at most `p - 1`:
`|∑ i, aLower i * evalMonomial (α i) z| ≤ (∑ i, |aLower i|) * (1 + ‖z‖ ^ (p - 1))`. -/
theorem abs_lowerOrderSum_le {n L p : ℕ} {α : Fin L → (Fin n → ℕ)}
    (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1) (aLower : Fin L → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    |∑ i : Fin L, aLower i * evalMonomial (α i) z| ≤
      (∑ i : Fin L, |aLower i|) * (1 + ‖z‖ ^ (p - 1)) := by
  calc |∑ i : Fin L, aLower i * evalMonomial (α i) z|
      ≤ ∑ i : Fin L, |aLower i * evalMonomial (α i) z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin L, |aLower i| * |evalMonomial (α i) z| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin L, |aLower i| * (1 + ‖z‖ ^ (p - 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (abs_evalMonomial_le_one_add_norm_pow (hdeg i) z) (abs_nonneg _)
    _ = (∑ i : Fin L, |aLower i|) * (1 + ‖z‖ ^ (p - 1)) := (Finset.sum_mul _ _ _).symm

end LowerOrderBound

/-! ### Theorem 4.3: Linear coercivity condition -/

section CoercivityTheorem

/-- Quantitative polynomial coercivity bound of Theorem 4.3:
`ε * c_p * ‖z‖ ^ p - C * (1 + ‖z‖ ^ (p - 1)) ≤ restrictedPolyHamiltonian L α aLower aLead p z`
with `c_p = (Real.sqrt n)⁻¹ ^ p` and `C = ∑ i, |aLower i|`. -/
theorem restrictedPolyHamiltonian_growth {n L p : ℕ} (hn : 1 ≤ n) (hp : Even p)
    {α : Fin L → (Fin n → ℕ)} (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) (z : EuclideanSpace ℝ (Fin n)) :
    ε * ((Real.sqrt n)⁻¹ ^ p) * ‖z‖ ^ p -
        (∑ i : Fin L, |aLower i|) * (1 + ‖z‖ ^ (p - 1)) ≤
      restrictedPolyHamiltonian L α aLower aLead p z := by
  have hlow := (neg_le_of_abs_le (abs_lowerOrderSum_le hdeg aLower z))
  have hlead := leadingEvenSum_ge_norm_pow hn hp hε haLead z
  rw [restrictedPolyHamiltonian_apply]
  linarith

private lemma two_le_of_even_pos {p : ℕ} (hp_even : Even p) (hp_pos : 0 < p) : 2 ≤ p := by
  rcases hp_even with ⟨k, rfl⟩
  omega

private lemma tendsto_poly_growth_atTop {A B : ℝ} (hA : 0 < A) {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun r : ℝ ↦ A * r ^ p - B * (1 + r ^ (p - 1))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  change ∀ᶠ r : ℝ in atTop, r ≤ A * r ^ p - B * (1 + r ^ (p - 1))
  rw [Filter.eventually_atTop]
  refine ⟨max 1 ((2 * |B| + 1) / A), fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr2 : (2 * |B| + 1) / A ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hp_sub : p - 1 + 1 = p := by omega
  have h1le_pow : 1 ≤ r ^ (p - 1) := one_le_pow₀ hr1
  have hr_le_pow : r ≤ r ^ (p - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (by omega : 1 ≤ p - 1)
  have hB_bound : B * (1 + r ^ (p - 1)) ≤ 2 * |B| * r ^ (p - 1) := by
    calc B * (1 + r ^ (p - 1))
        ≤ |B| * (1 + r ^ (p - 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
      _ ≤ |B| * (r ^ (p - 1) + r ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg B)
      _ = 2 * |B| * r ^ (p - 1) := by ring
  have hA_bound : 2 * |B| + 1 ≤ A * r := by linarith [(div_le_iff₀ hA).mp hr2]
  have hp_split : A * r ^ p = r ^ (p - 1) * (A * r) := by
    calc A * r ^ p = A * r ^ (p - 1 + 1) := by rw [hp_sub]
      _ = r ^ (p - 1) * (A * r) := by rw [pow_succ]; ring
  calc r ≤ r ^ (p - 1) * 1 := by linarith
    _ ≤ r ^ (p - 1) * (A * r - 2 * |B|) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 _)
    _ = A * r ^ p - 2 * |B| * r ^ (p - 1) := by rw [hp_split]; ring
    _ ≤ A * r ^ p - B * (1 + r ^ (p - 1)) := by linarith

/-- **Theorem 4.3 (`\label{thm:coercivity}`, Linear coercivity condition).**
If `p` is positive and even, all remaining monomials have total degree at most `p - 1`, and the
leading diagonal coefficients satisfy `aLead j ≥ ε > 0`, then `restrictedPolyHamiltonian` tends
to `+∞` along `Bornology.cobounded (EuclideanSpace ℝ (Fin n))`. -/
theorem restrictedPolyHamiltonian_tendsto_cobounded {n L p : ℕ} (hp_even : Even p) (hp_pos : 0 < p)
    {α : Fin L → (Fin n → ℕ)} (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) :
    Tendsto (restrictedPolyHamiltonian L α aLower aLead p)
      (cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
  by_cases hn : n = 0
  · subst hn
    rw [tendsto_def]
    intro s _
    have hbdd : IsBounded ((restrictedPolyHamiltonian L α aLower aLead p ⁻¹' s)ᶜ) :=
      (isBounded_univ.mpr inferInstance).subset (subset_univ _)
    simpa only [compl_compl] using isBounded_def.mp hbdd
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hA : 0 < ε * ((Real.sqrt n)⁻¹ ^ p) := mul_pos hε (inv_sqrt_pow_pos hn1 p)
    have hlim : Tendsto
        (fun r : ℝ ↦ ε * ((Real.sqrt n)⁻¹ ^ p) * r ^ p -
          (∑ i : Fin L, |aLower i|) * (1 + r ^ (p - 1)))
        atTop atTop :=
      tendsto_poly_growth_atTop hA (two_le_of_even_pos hp_even hp_pos)
    refine tendsto_atTop_mono
      (restrictedPolyHamiltonian_growth hn1 hp_even hdeg aLower hε.le haLead) ?_
    exact hlim.comp tendsto_norm_cobounded_atTop

/-- Parameterized form of Theorem 4.3 for `p = 2 * l` with `1 ≤ l`. -/
theorem restrictedPolyHamiltonian_tendsto_cobounded_two_mul {n L l : ℕ} (hl : 1 ≤ l)
    {α : Fin L → (Fin n → ℕ)} (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ 2 * l - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) :
    Tendsto (restrictedPolyHamiltonian L α aLower aLead (2 * l))
      (cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
  restrictedPolyHamiltonian_tendsto_cobounded (even_two_mul l) (by omega) hdeg aLower hε haLead

/-- Extended-real `TauCeti.IsNormCoercive` form of Theorem 4.3. -/
theorem restrictedPolyHamiltonian_isNormCoercive {n L p : ℕ} (hp_even : Even p) (hp_pos : 0 < p)
    {α : Fin L → (Fin n → ℕ)} (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) :
    TauCeti.IsNormCoercive
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (restrictedPolyHamiltonian L α aLower aLead p z : EReal)) :=
  TauCeti.isNormCoercive_coe_iff_tendsto_cobounded.mpr
    (restrictedPolyHamiltonian_tendsto_cobounded hp_even hp_pos hdeg aLower hε haLead)

end CoercivityTheorem

/-! ### Corollaries: bounded sublevel sets and conservative trajectories -/

section Corollaries

/-- **Sublevel-set boundedness corollary (Section 4.3, line 600).**
Under the linear coercivity condition of Theorem 4.3, every sublevel set
`{z | restrictedPolyHamiltonian L α aLower aLead p z ≤ c}` is norm-bounded. -/
theorem isBounded_sublevel_restrictedPolyHamiltonian {n L p : ℕ} (hp_even : Even p)
    (hp_pos : 0 < p) {α : Fin L → (Fin n → ℕ)}
    (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) (c : ℝ) :
    IsBounded {z : EuclideanSpace ℝ (Fin n) |
      restrictedPolyHamiltonian L α aLower aLead p z ≤ c} := by
  have hcoerc := restrictedPolyHamiltonian_isNormCoercive hp_even hp_pos hdeg aLower hε haLead
  have hset : {z : EuclideanSpace ℝ (Fin n) |
        restrictedPolyHamiltonian L α aLower aLead p z ≤ c} =
      {z : EuclideanSpace ℝ (Fin n) |
        (restrictedPolyHamiltonian L α aLower aLead p z : EReal) ≤ (c : EReal)} := by
    ext z
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
  rw [hset]
  exact TauCeti.isNormCoercive_iff.mp hcoerc c

/-- **Trajectory boundedness corollary (Section 4.3, line 601).**
Along any trajectory `z : ℝ → EuclideanSpace ℝ (Fin n)` preserving the coercive Hamiltonian
`H (z t) = H (z 0)`, the range `Set.range z` is bounded. -/
theorem isBounded_range_of_const_restrictedPolyHamiltonian {n L p : ℕ} (hp_even : Even p)
    (hp_pos : 0 < p) {α : Fin L → (Fin n → ℕ)}
    (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcons : ∀ t : ℝ, restrictedPolyHamiltonian L α aLower aLead p (z t) =
      restrictedPolyHamiltonian L α aLower aLead p (z 0)) :
    IsBounded (Set.range z) := by
  refine (isBounded_sublevel_restrictedPolyHamiltonian hp_even hp_pos hdeg aLower hε haLead
    (restrictedPolyHamiltonian L α aLower aLead p (z 0))).subset ?_
  rintro _ ⟨t, rfl⟩
  exact (hcons t).le

/-- Explicit uniform Euclidean norm bound `∃ R, ∀ t, ‖z t‖ ≤ R` along any trajectory preserving
a coercive restricted polynomial Hamiltonian. -/
theorem exists_norm_le_of_const_restrictedPolyHamiltonian {n L p : ℕ} (hp_even : Even p)
    (hp_pos : 0 < p) {α : Fin L → (Fin n → ℕ)}
    (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j) {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcons : ∀ t : ℝ, restrictedPolyHamiltonian L α aLower aLead p (z t) =
      restrictedPolyHamiltonian L α aLower aLead p (z 0)) :
    ∃ R : ℝ, ∀ t : ℝ, ‖z t‖ ≤ R := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_of_const_restrictedPolyHamiltonian hp_even hp_pos hdeg aLower hε haLead hcons)
  exact ⟨R, fun t ↦ hR (z t) ⟨t, rfl⟩⟩

/-- **Conservative port-Hamiltonian trajectory boundedness.**
For a conservative (`R = 0`, `B = 0`) port-Hamiltonian system whose Hamiltonian is a coercive
restricted polynomial Hamiltonian, every global trajectory `z : ℝ → EuclideanSpace ℝ (Fin n)` has
bounded range `IsBounded (Set.range z)` via `Dynamics.H_eq_H_of_conservative`. -/
theorem isBounded_range_of_conservative_phTrajectory {n L p : ℕ} (hp_even : Even p)
    (hp_pos : 0 < p) {α : Fin L → (Fin n → ℕ)}
    (hdeg : ∀ i : Fin L, ∑ j : Fin n, α i j ≤ p - 1)
    (aLower : Fin L → ℝ) {ε : ℝ} (hε : 0 < ε) {aLead : Fin n → ℝ}
    (haLead : ∀ j : Fin n, ε ≤ aLead j)
    {J : Matrix (Fin n) (Fin n) ℝ} {gradH : (Fin n → ℝ) → (Fin n → ℝ)}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → Fin n → ℝ}
    (hPH : Dynamics.IsPortHamiltonian J 0
      (fun x : Fin n → ℝ ↦ restrictedPolyHamiltonian L α aLower aLead p (WithLp.toLp 2 x)) gradH)
    (htraj : ∀ t : ℝ, Dynamics.IsPortHamiltonianTrajectoryOn J 0
      (0 : Matrix (Fin n) (Fin n) ℝ) gradH (fun s ↦ (z s).ofLp) u (Set.uIcc 0 t)) :
    IsBounded (Set.range z) := by
  refine isBounded_range_of_const_restrictedPolyHamiltonian hp_even hp_pos hdeg aLower hε haLead
    fun t ↦ ?_
  have hcons := Dynamics.H_eq_H_of_conservative hPH (htraj t)
  simpa only [WithLp.toLp_ofLp] using hcons

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for a degree-`4` restricted polynomial
Hamiltonian `H(z₁, z₂) = a₀ z₁ + a₁ z₁ z₂ + z₁⁴ + z₂⁴` (cf. Table 1, line 213). -/
theorem exists_nontrivial_coercive_quartic_fin_two :
    ∃ (α : Fin 2 → (Fin 2 → ℕ)) (aLower : Fin 2 → ℝ) (aLead : Fin 2 → ℝ),
      (∀ i : Fin 2, ∑ j : Fin 2, α i j ≤ 4 - 1) ∧
      (∀ j : Fin 2, (1 : ℝ) ≤ aLead j) ∧
      TauCeti.IsNormCoercive
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (restrictedPolyHamiltonian 2 α aLower aLead 4 z : EReal)) := by
  let α : Fin 2 → (Fin 2 → ℕ) := ![ ![1, 0], ![1, 1] ]
  let aLower : Fin 2 → ℝ := ![1, -2]
  let aLead : Fin 2 → ℝ := ![1, 1]
  have hdeg : ∀ i : Fin 2, ∑ j : Fin 2, α i j ≤ 4 - 1 := by
    intro i
    fin_cases i <;> decide
  have haLead : ∀ j : Fin 2, (1 : ℝ) ≤ aLead j := by
    intro j
    fin_cases j <;> norm_num [aLead]
  exact ⟨α, aLower, aLead, hdeg, haLead,
    restrictedPolyHamiltonian_isNormCoercive (by decide : Even 4) (by decide : 0 < 4)
      hdeg aLower zero_lt_one haLead⟩

end Corollaries

end Papers.arxiv_2609_20399

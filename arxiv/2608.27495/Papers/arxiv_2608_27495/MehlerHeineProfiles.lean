module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.UniformSpace.UniformConvergence

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Mehler--Heine Normalisation, Limit Profiles, and Shift Recurrences

This module formalizes the reciprocal-Gamma Mehler--Heine normalising sequence `mehlerHeineTheta`,
the classical Charlier and Meixner limit profiles `charlierPhi` and `meixnerPhi`, their entirety on
`ℂ` and exact zero sets `ℕ`, parameter-shift and backward-quotient identities, shift ratios,
one-step and `k`-step recurrences, and locally uniform product-ratio limits on compact subsets of
`ℂ`.

## Main declarations

* `Papers.arxiv_2608_27495.mehlerHeineTheta`, `Papers.arxiv_2608_27495.mehlerHeineTheta_def`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_zero`,
  `Papers.arxiv_2608_27495.differentiable_mehlerHeineTheta`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_eq_zero_iff`,
  `Papers.arxiv_2608_27495.zeroSet_mehlerHeineTheta`: reciprocal-Gamma normalising sequence,
  entirety, and zero set.
* `Papers.arxiv_2608_27495.charlierPhi`, `Papers.arxiv_2608_27495.charlierPhi_def`,
  `Papers.arxiv_2608_27495.charlierPhi_eq_exp_div_Gamma`,
  `Papers.arxiv_2608_27495.differentiable_charlierPhi`,
  `Papers.arxiv_2608_27495.charlierPhi_eq_zero_iff`,
  `Papers.arxiv_2608_27495.zeroSet_charlierPhi`: Charlier Mehler--Heine limit profile.
* `Papers.arxiv_2608_27495.meixnerPhi`, `Papers.arxiv_2608_27495.meixnerPhi_def`,
  `Papers.arxiv_2608_27495.one_sub_ofReal_cpow_eq_exp`,
  `Papers.arxiv_2608_27495.meixnerPhi_eq_exp_div_Gamma`,
  `Papers.arxiv_2608_27495.differentiable_meixnerPhi`,
  `Papers.arxiv_2608_27495.meixnerPhi_eq_zero_iff`,
  `Papers.arxiv_2608_27495.zeroSet_meixnerPhi`,
  `Papers.arxiv_2608_27495.meixnerPhi_add_natCast`,
  `Papers.arxiv_2608_27495.mul_meixnerPhi_add_natCast`: Meixner Mehler--Heine limit profile,
  branch characterization, and parameter shift.
* `Papers.arxiv_2608_27495.ascPochhammer_eval_neg_div_Gamma`,
  `Papers.arxiv_2608_27495.descPochhammer_eval_div_Gamma`,
  `Papers.arxiv_2608_27495.descPochhammer_eval_eq_prod`,
  `Papers.arxiv_2608_27495.descPochhammer_eval_ne_zero_iff`,
  `Papers.arxiv_2608_27495.descPochhammer_mul_charlierPhi_sub`,
  `Papers.arxiv_2608_27495.descPochhammer_mul_meixnerPhi_sub`,
  `Papers.arxiv_2608_27495.charlierPhi_sub_natCast_eq_div`,
  `Papers.arxiv_2608_27495.meixnerPhi_sub_natCast_eq_div`: Pochhammer--reciprocal-Gamma
  identities and backward quotient representations.
* `Papers.arxiv_2608_27495.mehlerHeineTheta_eq_mul_sub_one`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_div_sub_one`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_div_sub_one_of_ne`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_div_add_one`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_div_add_one_of_ne`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_eq_mul_pred_sub_one`,
  `Papers.arxiv_2608_27495.sub_one_sub_mul_mehlerHeineTheta`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_eq_div_mul_pred`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_eq_pow_mul_sub`,
  `Papers.arxiv_2608_27495.prod_mul_mehlerHeineTheta_eq`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_eq_pow_div_prod_mul`: shift ratios and
  one-step/`k`-step recurrences.
* `Papers.arxiv_2608_27495.tendsto_descFactorial_div_pow`,
  `Papers.arxiv_2608_27495.tendstoUniformlyOn_descFactorial_div_prod`: scalar and locally
  uniform product-ratio limits.

## Source correspondence

* `MHMP_full.tex`:
  * `\label{eq:theta}`: `mehlerHeineTheta`
  * `\label{eq:phis}`: `charlierPhi`, `meixnerPhi`
  * `\label{lem:shiftratio}`: `mehlerHeineTheta_eq_mul_sub_one`, `mehlerHeineTheta_div_sub_one`,
    `mehlerHeineTheta_div_add_one`
  * `\label{eq:thetarec}`: `mehlerHeineTheta_eq_div_mul_pred`,
    `mehlerHeineTheta_eq_mul_pred_sub_one`
  * `\label{eq:thetareck}`: `mehlerHeineTheta_eq_pow_div_prod_mul`,
    `mehlerHeineTheta_eq_pow_mul_sub`
  * `\label{eq:prodratio}`: `tendstoUniformlyOn_descFactorial_div_prod`,
    `tendsto_descFactorial_div_pow`
  * `\label{eq:phishiftk}`: `meixnerPhi_add_natCast`, `mul_meixnerPhi_add_natCast`
  * `\label{eq:bwdquotient}`: `charlierPhi_sub_natCast_eq_div`, `meixnerPhi_sub_natCast_eq_div`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Filter Set Topology
open scoped Nat

/-! ### Reciprocal-Gamma Normalising Sequence and Classical Limit Functions -/

/-- The reciprocal-Gamma Mehler--Heine normalising sequence `θ_n(z) = κ ^ n / Γ(n - z)`. -/
noncomputable def mehlerHeineTheta (κ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  κ ^ n / Complex.Gamma ((n : ℂ) - z)

/-- Definitional unfolding of `mehlerHeineTheta`. -/
theorem mehlerHeineTheta_def (κ : ℂ) (n : ℕ) (z : ℂ) :
    mehlerHeineTheta κ n z = κ ^ n / Complex.Gamma ((n : ℂ) - z) := by rfl

/-- Evaluation of `mehlerHeineTheta` at index `0`. -/
@[simp, grind =]
theorem mehlerHeineTheta_zero (κ z : ℂ) :
    mehlerHeineTheta κ 0 z = (Complex.Gamma (-z))⁻¹ := by
  simp [mehlerHeineTheta_def]

/-- For every `κ : ℂ` and `n : ℕ`, `mehlerHeineTheta κ n` is an entire function on `ℂ`. -/
theorem differentiable_mehlerHeineTheta (κ : ℂ) (n : ℕ) :
    Differentiable ℂ (mehlerHeineTheta κ n) := by
  have hEq : mehlerHeineTheta κ n = fun z ↦ κ ^ n * (Complex.Gamma ((n : ℂ) - z))⁻¹ := by
    ext z; rw [mehlerHeineTheta_def, div_eq_mul_inv]
  rw [hEq]
  exact (differentiable_const _).mul
    (Complex.differentiable_one_div_Gamma.comp ((differentiable_const _).sub differentiable_id))

/-- Characterization of zeros of `mehlerHeineTheta κ n` for `κ ≠ 0`: they occur precisely at the
shifted nonnegative integers `z = n + m` (`m : ℕ`). -/
theorem mehlerHeineTheta_eq_zero_iff {κ : ℂ} (hκ : κ ≠ 0) (n : ℕ) (z : ℂ) :
    mehlerHeineTheta κ n z = 0 ↔ ∃ m : ℕ, z = ((n + m : ℕ) : ℂ) := by
  rw [mehlerHeineTheta_def, div_eq_zero_iff, pow_eq_zero_iff',
    or_iff_right (fun h ↦ hκ h.1), Complex.Gamma_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by push_cast; linear_combination -hm⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩

/-- Exact zero set of `mehlerHeineTheta κ n` for `κ ≠ 0`. -/
theorem zeroSet_mehlerHeineTheta {κ : ℂ} (hκ : κ ≠ 0) (n : ℕ) :
    {z : ℂ | mehlerHeineTheta κ n z = 0} = {((n + m : ℕ) : ℂ) | m : ℕ} := by
  ext z; simp only [Set.mem_ofPred_eq, mehlerHeineTheta_eq_zero_iff hκ, eq_comm]

/-- Classical Charlier Mehler--Heine limit profile `φ_C(z) = exp(μ) / Γ(-z)`. -/
noncomputable def charlierPhi (μ : ℝ) (z : ℂ) : ℂ :=
  ((Real.exp μ : ℝ) : ℂ) / Complex.Gamma (-z)

/-- Definitional unfolding of `charlierPhi`. -/
theorem charlierPhi_def (μ : ℝ) (z : ℂ) :
    charlierPhi μ z = ((Real.exp μ : ℝ) : ℂ) / Complex.Gamma (-z) := by rfl

/-- Equivalent expression of `charlierPhi` using `Complex.exp`. -/
theorem charlierPhi_eq_exp_div_Gamma (μ : ℝ) (z : ℂ) :
    charlierPhi μ z = Complex.exp (μ : ℂ) / Complex.Gamma (-z) := by
  rw [charlierPhi_def, Complex.ofReal_exp]

/-- For every `μ : ℝ`, `charlierPhi μ` is an entire function on `ℂ`. -/
theorem differentiable_charlierPhi (μ : ℝ) : Differentiable ℂ (charlierPhi μ) := by
  have hEq : charlierPhi μ = fun z ↦ ((Real.exp μ : ℝ) : ℂ) * (Complex.Gamma (-z))⁻¹ := by
    ext z; rw [charlierPhi_def, div_eq_mul_inv]
  rw [hEq]
  exact (differentiable_const _).mul
    (Complex.differentiable_one_div_Gamma.comp differentiable_id.neg)

/-- Characterization of zeros of `charlierPhi μ`: they occur precisely at the nonnegative integers
`z = m` (`m : ℕ`). -/
theorem charlierPhi_eq_zero_iff (μ : ℝ) (z : ℂ) :
    charlierPhi μ z = 0 ↔ ∃ m : ℕ, z = (m : ℂ) := by
  rw [charlierPhi_def, div_eq_zero_iff, Complex.ofReal_eq_zero,
    or_iff_right (Real.exp_ne_zero μ), Complex.Gamma_eq_zero_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linear_combination -hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linear_combination -hm⟩⟩

/-- Exact zero set of `charlierPhi μ`. -/
theorem zeroSet_charlierPhi (μ : ℝ) :
    {z : ℂ | charlierPhi μ z = 0} = {(m : ℂ) | m : ℕ} := by
  ext z; simp only [Set.mem_ofPred_eq]; rw [charlierPhi_eq_zero_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- Classical Meixner Mehler--Heine limit profile `φ_M(z) = ((1 - μ) ^ (γ + z) * Γ(-z))⁻¹`. -/
noncomputable def meixnerPhi (γ μ : ℝ) (z : ℂ) : ℂ :=
  (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z) * Complex.Gamma (-z))⁻¹

/-- Definitional unfolding of `meixnerPhi`. -/
theorem meixnerPhi_def (γ μ : ℝ) (z : ℂ) :
    meixnerPhi γ μ z = (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z) * Complex.Gamma (-z))⁻¹ := by rfl

/-- Real-logarithm branch representation of `((1 - μ : ℝ) : ℂ) ^ w` for `μ < 1`. -/
theorem one_sub_ofReal_cpow_eq_exp {μ : ℝ} (hμ : μ < 1) (w : ℂ) :
    ((1 - μ : ℝ) : ℂ) ^ w = Complex.exp (w * (Real.log (1 - μ) : ℂ)) := by
  have hpos : 0 < 1 - μ := sub_pos.mpr hμ
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm]

/-- Entire exponential-over-Gamma representation of `meixnerPhi` for `μ < 1`. -/
theorem meixnerPhi_eq_exp_div_Gamma {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (z : ℂ) :
    meixnerPhi γ μ z =
      Complex.exp (-(((γ : ℂ) + z) * (Real.log (1 - μ) : ℂ))) / Complex.Gamma (-z) := by
  rw [meixnerPhi_def, one_sub_ofReal_cpow_eq_exp hμ, mul_inv, ← Complex.exp_neg, div_eq_mul_inv]

/-- For `μ < 1` and any `γ : ℝ`, `meixnerPhi γ μ` is an entire function on `ℂ`. -/
theorem differentiable_meixnerPhi {μ : ℝ} (hμ : μ < 1) (γ : ℝ) :
    Differentiable ℂ (meixnerPhi γ μ) := by
  have hEq : meixnerPhi γ μ =
      fun z ↦ Complex.exp (-(((γ : ℂ) + z) * (Real.log (1 - μ) : ℂ))) *
        (Complex.Gamma (-z))⁻¹ := by
    ext z; rw [meixnerPhi_eq_exp_div_Gamma hμ, div_eq_mul_inv]
  rw [hEq]
  exact (Complex.differentiable_exp.comp
    ((((differentiable_const _).add differentiable_id).mul_const _).neg)).mul
    (Complex.differentiable_one_div_Gamma.comp differentiable_id.neg)

/-- Characterization of zeros of `meixnerPhi γ μ` for `μ < 1`: they occur precisely at the
nonnegative integers `z = m` (`m : ℕ`). -/
theorem meixnerPhi_eq_zero_iff {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (z : ℂ) :
    meixnerPhi γ μ z = 0 ↔ ∃ m : ℕ, z = (m : ℂ) := by
  rw [meixnerPhi_eq_exp_div_Gamma hμ, div_eq_zero_iff,
    or_iff_right (Complex.exp_ne_zero _), Complex.Gamma_eq_zero_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linear_combination -hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linear_combination -hm⟩⟩

/-- Exact zero set of `meixnerPhi γ μ` for `μ < 1`. -/
theorem zeroSet_meixnerPhi {μ : ℝ} (hμ : μ < 1) (γ : ℝ) :
    {z : ℂ | meixnerPhi γ μ z = 0} = {(m : ℂ) | m : ℕ} := by
  ext z; simp only [Set.mem_ofPred_eq]; rw [meixnerPhi_eq_zero_iff hμ]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- Parameter-shift identity for the Meixner limit function when `μ < 1`:
`φ_M^{(γ + k)}(z) = φ_M^{(γ)}(z) / (1 - μ) ^ k`. -/
theorem meixnerPhi_add_natCast {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (k : ℕ) (z : ℂ) :
    meixnerPhi (γ + (k : ℝ)) μ z = meixnerPhi γ μ z / ((1 - μ : ℝ) : ℂ) ^ k := by
  have hne : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hμ).ne'
  rw [meixnerPhi_def, meixnerPhi_def,
    show (((γ + (k : ℝ) : ℝ) : ℂ) + z) = ((γ : ℂ) + z) + (k : ℂ) by push_cast; ring,
    Complex.cpow_add _ _ hne, Complex.cpow_natCast]
  ring

/-- Combined sign-and-parameter shift identity for the Meixner limit function when `μ < 1`:
`(μ - 1) ^ k * φ_M^{(γ + k)}(z) = (-1) ^ k * φ_M^{(γ)}(z)`. -/
theorem mul_meixnerPhi_add_natCast {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (k : ℕ) (z : ℂ) :
    ((μ - 1 : ℝ) : ℂ) ^ k * meixnerPhi (γ + (k : ℝ)) μ z = (-1 : ℂ) ^ k * meixnerPhi γ μ z := by
  have hne : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hμ).ne'
  have hneg : ((μ - 1 : ℝ) : ℂ) = (-1 : ℂ) * ((1 - μ : ℝ) : ℂ) := by push_cast; ring
  rw [meixnerPhi_add_natCast hμ, hneg, mul_pow]
  field_simp [hne]

/-- Unconditional rising-Pochhammer reciprocal-Gamma identity valid for all `z : ℂ` and `k : ℕ`
(including integer poles of `Γ`): `(-z)_k / Γ(k - z) = 1 / Γ(-z)`. -/
theorem ascPochhammer_eval_neg_div_Gamma (k : ℕ) (z : ℂ) :
    (ascPochhammer ℂ k).eval (-z) / Complex.Gamma ((k : ℂ) - z) = 1 / Complex.Gamma (-z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, div_eq_mul_inv, mul_assoc,
      show (((k + 1 : ℕ) : ℂ) - z) = ((k : ℂ) - z) + 1 by push_cast; ring,
      show -z + (k : ℂ) = (k : ℂ) - z by ring,
      ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((k : ℂ) - z), ← div_eq_mul_inv]
    exact ih

/-- Unconditional falling-Pochhammer reciprocal-Gamma identity valid for all `z : ℂ` and `k : ℕ`:
`(-1) ^ k * [z]_k / Γ(k - z) = 1 / Γ(-z)`. -/
theorem descPochhammer_eval_div_Gamma (k : ℕ) (z : ℂ) :
    (-1 : ℂ) ^ k * (descPochhammer ℂ k).eval z / Complex.Gamma ((k : ℂ) - z) =
      1 / Complex.Gamma (-z) := by
  rw [← ascPochhammer_eval_neg_eq_descPochhammer]
  exact ascPochhammer_eval_neg_div_Gamma k z

/-- Product representation of the falling Pochhammer polynomial evaluated at `z : ℂ`. -/
theorem descPochhammer_eval_eq_prod (k : ℕ) (z : ℂ) :
    (descPochhammer ℂ k).eval z = ∏ j ∈ Finset.range k, (z - (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]

/-- Nonvanishing criterion for the falling Pochhammer symbol `[z]_k` on `ℂ`. -/
theorem descPochhammer_eval_ne_zero_iff (k : ℕ) (z : ℂ) :
    (descPochhammer ℂ k).eval z ≠ 0 ↔ ∀ j < k, z ≠ (j : ℂ) := by
  rw [descPochhammer_eval_eq_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_range, sub_ne_zero]

/-- Unconditional multiplicative backward-shift identity for `charlierPhi`. -/
theorem descPochhammer_mul_charlierPhi_sub (μ : ℝ) (k : ℕ) (z : ℂ) :
    (descPochhammer ℂ k).eval z * ((-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ))) =
      charlierPhi μ z := by
  rw [charlierPhi_def, charlierPhi_def, show -(z - (k : ℂ)) = (k : ℂ) - z by ring]
  have h := descPochhammer_eval_div_Gamma k z
  calc
    (descPochhammer ℂ k).eval z *
        ((-1 : ℂ) ^ k * (((Real.exp μ : ℝ) : ℂ) / Complex.Gamma ((k : ℂ) - z)))
      = ((Real.exp μ : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval z / Complex.Gamma ((k : ℂ) - z)) := by ring
    _ = ((Real.exp μ : ℝ) : ℂ) * (1 / Complex.Gamma (-z)) := by rw [h]
    _ = ((Real.exp μ : ℝ) : ℂ) / Complex.Gamma (-z) := by ring

/-- Unconditional multiplicative backward-shift identity for `meixnerPhi` when `μ < 1`. -/
theorem descPochhammer_mul_meixnerPhi_sub {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (k : ℕ) (z : ℂ) :
    (descPochhammer ℂ k).eval z * ((-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ))) =
      ((1 - μ : ℝ) : ℂ) ^ k * meixnerPhi γ μ z := by
  have hne : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hμ).ne'
  rw [meixnerPhi_def, meixnerPhi_def, show -(z - (k : ℂ)) = (k : ℂ) - z by ring]
  have hpow : ((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + (z - (k : ℂ))) * ((1 - μ : ℝ) : ℂ) ^ k =
      ((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hne]; congr 1; ring
  have hpow_ne : ((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + (z - (k : ℂ))) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  have hpow_inv : (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + (z - (k : ℂ))))⁻¹ =
      ((1 - μ : ℝ) : ℂ) ^ k * (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z))⁻¹ := by
    rw [← hpow, mul_inv]; field_simp [hne, hpow_ne]
  rw [mul_inv, mul_inv, hpow_inv]
  calc
    (descPochhammer ℂ k).eval z *
        ((-1 : ℂ) ^ k *
          (((1 - μ : ℝ) : ℂ) ^ k * (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z))⁻¹ *
            (Complex.Gamma ((k : ℂ) - z))⁻¹))
      = ((1 - μ : ℝ) : ℂ) ^ k * (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z))⁻¹ *
          ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval z / Complex.Gamma ((k : ℂ) - z)) := by ring
    _ = ((1 - μ : ℝ) : ℂ) ^ k * (((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z))⁻¹ *
          (1 / Complex.Gamma (-z)) := by rw [descPochhammer_eval_div_Gamma]
    _ = ((1 - μ : ℝ) : ℂ) ^ k *
          ((((1 - μ : ℝ) : ℂ) ^ ((γ : ℂ) + z))⁻¹ * (Complex.Gamma (-z))⁻¹) := by ring

/-- Backward quotient representation of `charlierPhi` away from `{0, ..., k - 1}`. -/
theorem charlierPhi_sub_natCast_eq_div (μ : ℝ) (k : ℕ) {z : ℂ} (hz : ∀ j < k, z ≠ (j : ℂ)) :
    (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ)) =
      charlierPhi μ z / (descPochhammer ℂ k).eval z := by
  rw [eq_div_iff ((descPochhammer_eval_ne_zero_iff k z).mpr hz), mul_comm]
  exact descPochhammer_mul_charlierPhi_sub μ k z

/-- Backward quotient representation of `meixnerPhi` away from `{0, ..., k - 1}` when `μ < 1`. -/
theorem meixnerPhi_sub_natCast_eq_div {μ : ℝ} (hμ : μ < 1) (γ : ℝ) (k : ℕ) {z : ℂ}
    (hz : ∀ j < k, z ≠ (j : ℂ)) :
    (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ)) =
      ((1 - μ : ℝ) : ℂ) ^ k / (descPochhammer ℂ k).eval z * meixnerPhi γ μ z := by
  rw [div_mul_eq_mul_div, eq_div_iff ((descPochhammer_eval_ne_zero_iff k z).mpr hz), mul_comm]
  exact descPochhammer_mul_meixnerPhi_sub hμ γ k z

/-! ### Shift Ratios, Recurrences, and Locally Uniform Product-Ratio Limits -/

/-- Unconditional unit-shift product identity for `mehlerHeineTheta`:
`θ_n(z) = (n - z) * θ_n(z - 1)`. -/
theorem mehlerHeineTheta_eq_mul_sub_one (κ : ℂ) (n : ℕ) (z : ℂ) :
    mehlerHeineTheta κ n z = ((n : ℂ) - z) * mehlerHeineTheta κ n (z - 1) := by
  rw [mehlerHeineTheta_def, mehlerHeineTheta_def, div_eq_mul_inv, div_eq_mul_inv,
    show (n : ℂ) - (z - 1) = ((n : ℂ) - z) + 1 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((n : ℂ) - z)]
  ring

/-- First shift ratio for `mehlerHeineTheta`:
`θ_n(z) / θ_n(z - 1) = n - z` wherever `θ_n(z - 1) ≠ 0`. -/
theorem mehlerHeineTheta_div_sub_one {κ : ℂ} {n : ℕ} {z : ℂ}
    (h : mehlerHeineTheta κ n (z - 1) ≠ 0) :
    mehlerHeineTheta κ n z / mehlerHeineTheta κ n (z - 1) = (n : ℂ) - z := by
  rw [mehlerHeineTheta_eq_mul_sub_one κ n z, mul_div_cancel_right₀ _ h]

/-- First shift ratio for `mehlerHeineTheta` under explicit nonvanishing hypotheses. -/
theorem mehlerHeineTheta_div_sub_one_of_ne {κ : ℂ} (hκ : κ ≠ 0) (n : ℕ) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ ((n + 1 + m : ℕ) : ℂ)) :
    mehlerHeineTheta κ n z / mehlerHeineTheta κ n (z - 1) = (n : ℂ) - z := by
  refine mehlerHeineTheta_div_sub_one fun h0 ↦ ?_
  rcases (mehlerHeineTheta_eq_zero_iff hκ n (z - 1)).mp h0 with ⟨m, hm⟩
  refine hz m ?_
  push_cast at hm ⊢
  linear_combination hm

/-- Second shift ratio for `mehlerHeineTheta`:
`θ_n(z) / θ_n(z + 1) = 1 / (n - z - 1)` wherever `θ_n(z + 1) ≠ 0`. -/
theorem mehlerHeineTheta_div_add_one {κ : ℂ} {n : ℕ} {z : ℂ}
    (h : mehlerHeineTheta κ n (z + 1) ≠ 0) :
    mehlerHeineTheta κ n z / mehlerHeineTheta κ n (z + 1) = 1 / ((n : ℂ) - z - 1) := by
  have hrel : mehlerHeineTheta κ n (z + 1) = ((n : ℂ) - z - 1) * mehlerHeineTheta κ n z := by
    simpa [sub_sub] using mehlerHeineTheta_eq_mul_sub_one κ n (z + 1)
  have hnz : ((n : ℂ) - z - 1) ≠ 0 := fun h0 ↦ h (by rw [hrel, h0, zero_mul])
  have hθ : mehlerHeineTheta κ n z ≠ 0 := fun h0 ↦ h (by rw [hrel, h0, mul_zero])
  rw [hrel]; field_simp [hnz, hθ]

/-- Second shift ratio for `mehlerHeineTheta` under explicit nonvanishing hypotheses. -/
theorem mehlerHeineTheta_div_add_one_of_ne {κ : ℂ} (hκ : κ ≠ 0) (n : ℕ) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ (n : ℂ) - 1 + (m : ℂ)) :
    mehlerHeineTheta κ n z / mehlerHeineTheta κ n (z + 1) = 1 / ((n : ℂ) - z - 1) := by
  refine mehlerHeineTheta_div_add_one fun h0 ↦ ?_
  rcases (mehlerHeineTheta_eq_zero_iff hκ n (z + 1)).mp h0 with ⟨m, hm⟩
  refine hz m ?_
  push_cast at hm
  linear_combination hm

/-- One-step shifted-argument recurrence for `mehlerHeineTheta` (`1 ≤ n`):
`θ_n(z) = κ * θ_{n - 1}(z - 1)`. -/
theorem mehlerHeineTheta_eq_mul_pred_sub_one (κ : ℂ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    mehlerHeineTheta κ n z = κ * mehlerHeineTheta κ (n - 1) (z - 1) := by
  rw [mehlerHeineTheta_def, mehlerHeineTheta_def]
  have hpow : κ ^ n = κ * κ ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ']
  have harg : (n : ℂ) - z = ((n - 1 : ℕ) : ℂ) - (z - 1) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hpow, harg, mul_div_assoc]

/-- Unconditional one-step fixed-argument recurrence for `mehlerHeineTheta` (`1 ≤ n`):
`(n - 1 - z) * θ_n(z) = κ * θ_{n - 1}(z)`. -/
theorem sub_one_sub_mul_mehlerHeineTheta (κ : ℂ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ((n : ℂ) - 1 - z) * mehlerHeineTheta κ n z = κ * mehlerHeineTheta κ (n - 1) z := by
  rw [mehlerHeineTheta_eq_mul_pred_sub_one κ hn z,
    mehlerHeineTheta_eq_mul_sub_one κ (n - 1) z, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Quotient form of the one-step fixed-argument recurrence for `mehlerHeineTheta`
(`1 ≤ n`, `z ≠ n - 1`). -/
theorem mehlerHeineTheta_eq_div_mul_pred (κ : ℂ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ≠ (n : ℂ) - 1) :
    mehlerHeineTheta κ n z = (κ / ((n : ℂ) - 1 - z)) * mehlerHeineTheta κ (n - 1) z := by
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hz.symm), mul_comm]
  exact sub_one_sub_mul_mehlerHeineTheta κ hn z

/-- Iterated `k`-step shifted-argument recurrence for `mehlerHeineTheta` (`k ≤ n`):
`θ_n(z) = κ ^ k * θ_{n - k}(z - k)`. -/
theorem mehlerHeineTheta_eq_pow_mul_sub (κ : ℂ) {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    mehlerHeineTheta κ n z = κ ^ k * mehlerHeineTheta κ (n - k) (z - (k : ℂ)) := by
  rw [mehlerHeineTheta_def, mehlerHeineTheta_def,
    show κ ^ n = κ ^ k * κ ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hk],
    show (n : ℂ) - z = ((n - k : ℕ) : ℂ) - (z - (k : ℂ)) by rw [Nat.cast_sub hk]; ring,
    mul_div_assoc]

/-- Unconditional iterated `k`-step fixed-argument recurrence for `mehlerHeineTheta` (`k ≤ n`). -/
theorem prod_mul_mehlerHeineTheta_eq (κ : ℂ) {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    (∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z)) * mehlerHeineTheta κ n z =
      κ ^ k * mehlerHeineTheta κ (n - k) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [Finset.prod_range_succ, mul_comm _ ((n : ℂ) - 1 - (k : ℂ) - z), mul_assoc, ih hk',
      show (n : ℂ) - 1 - (k : ℂ) - z = ((n - k : ℕ) : ℂ) - 1 - z by rw [Nat.cast_sub hk']; ring,
      ← mul_assoc, mul_comm (((n - k : ℕ) : ℂ) - 1 - z) (κ ^ k), mul_assoc,
      sub_one_sub_mul_mehlerHeineTheta κ (Nat.le_sub_of_add_le' hk) z, ← mul_assoc, ← pow_succ,
      Nat.sub_sub]

/-- Quotient form of the iterated `k`-step fixed-argument recurrence for `mehlerHeineTheta`
(`k ≤ n`, `∀ j < k, z ≠ n - 1 - j`). -/
theorem mehlerHeineTheta_eq_pow_div_prod_mul (κ : ℂ) {n k : ℕ} (hk : k ≤ n) {z : ℂ}
    (hz : ∀ j < k, z ≠ (n : ℂ) - 1 - (j : ℂ)) :
    mehlerHeineTheta κ n z =
      (κ ^ k / ∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z)) *
        mehlerHeineTheta κ (n - k) z := by
  have hne : (∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hz j (Finset.mem_range.mp hj)).symm
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  exact prod_mul_mehlerHeineTheta_eq κ hk z

private lemma descFactorial_natCast_eq_prod {n k : ℕ} (hk : k ≤ n) :
    (n.descFactorial k : ℂ) = ∏ j ∈ Finset.range k, ((n : ℂ) - (j : ℂ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j hj ↦
    Nat.cast_sub (le_trans (le_of_lt (Finset.mem_range.mp hj)) hk)

/-- Scalar asymptotic limit `[n]_k / n ^ k → 1` as `n → ∞` for every fixed `k : ℕ`. -/
theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℂ) / (n : ℂ) ^ k) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range k, ((1 : ℂ) - (j : ℂ) / (n : ℂ)))
      atTop (𝓝 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      have hfac : Tendsto (fun n : ℕ ↦ (1 : ℂ) - (k : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (k : ℂ) / (n : ℂ)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : (fun n : ℕ ↦ ‖(k : ℂ) / (n : ℂ)‖) = fun n : ℕ ↦ (k : ℝ) / (n : ℝ) := by
            ext n; simp
          rw [hnorm]
          exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub hdiv
      simpa using ih.mul hfac
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hn0 : (n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := le_trans (le_max_right k 1) hn; omega)
  rw [descFactorial_natCast_eq_prod (le_trans (le_max_left _ _) hn),
    show (n : ℂ) ^ k = ∏ _j ∈ Finset.range k, (n : ℂ) by simp, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hn0]

private lemma tendstoUniformlyOn_mul_const_one {f g : ℕ → ℂ → ℂ} {K : Set ℂ}
    (hf : TendstoUniformlyOn f (fun _ ↦ (1 : ℂ)) atTop K)
    (hg : TendstoUniformlyOn g (fun _ ↦ (1 : ℂ)) atTop K) :
    TendstoUniformlyOn (fun n z ↦ f n z * g n z) (fun _ ↦ (1 : ℂ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  set δ : ℝ := min 1 (ε / 3)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [hf δ hδ_pos, hg δ hδ_pos] with n hfn hgn z hz
  have h1 : ‖f n z - 1‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hfn z hz
  have h2 : ‖g n z - 1‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hgn z hz
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ3 : δ ≤ ε / 3 := min_le_right _ _
  rw [dist_eq_norm, norm_sub_rev,
    show f n z * g n z - 1 = (f n z - 1) * (g n z - 1) + (f n z - 1) + (g n z - 1) by ring]
  have htri : ‖(f n z - 1) * (g n z - 1) + (f n z - 1) + (g n z - 1)‖ ≤
      ‖f n z - 1‖ * ‖g n z - 1‖ + ‖f n z - 1‖ + ‖g n z - 1‖ := by
    have hA := norm_add_le ((f n z - 1) * (g n z - 1) + (f n z - 1)) (g n z - 1)
    have hB := norm_add_le ((f n z - 1) * (g n z - 1)) (f n z - 1)
    rw [norm_mul] at hB
    linarith
  have hmul : ‖f n z - 1‖ * ‖g n z - 1‖ < δ * δ :=
    mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  nlinarith

private lemma tendstoUniformlyOn_sub_div_sub_sub_one (j : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ ((n : ℂ) - (j : ℂ)) / ((n : ℂ) - 1 - (j : ℂ) - z))
      (fun _ ↦ (1 : ℂ)) atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hKM : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ by
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    exact hzR.trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + M) / ε + (1 + (j : ℝ) + M))
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have hzn : ‖z‖ ≤ M := hKM z hz
  have hn_gt : (1 + M) / ε + (1 + (j : ℝ) + M) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hden_pos : 0 < (n : ℝ) - 1 - (j : ℝ) - M := by
    have : 0 < (1 + M) / ε := by positivity
    linarith
  have hden_ge : (n : ℝ) - 1 - (j : ℝ) - M ≤ ‖(n : ℂ) - 1 - (j : ℂ) - z‖ := by
    have hre_z : z.re ≤ M := (Complex.re_le_norm z).trans hzn
    have hre : ((n : ℂ) - 1 - (j : ℂ) - z).re = (n : ℝ) - 1 - (j : ℝ) - z.re := by simp
    exact (by linarith : (n : ℝ) - 1 - (j : ℝ) - M ≤ ((n : ℂ) - 1 - (j : ℂ) - z).re).trans
      (Complex.re_le_norm _)
  have hden_ne : (n : ℂ) - 1 - (j : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden_pos hden_ge)
  rw [dist_eq_norm, norm_sub_rev,
    show ((n : ℂ) - (j : ℂ)) / ((n : ℂ) - 1 - (j : ℂ) - z) - 1 =
      (1 + z) / ((n : ℂ) - 1 - (j : ℂ) - z) by field_simp [hden_ne]; ring,
    norm_div]
  have hnum : ‖(1 : ℂ) + z‖ ≤ 1 + M := (norm_add_le 1 z).trans (by rw [norm_one]; linarith)
  calc
    ‖(1 : ℂ) + z‖ / ‖(n : ℂ) - 1 - (j : ℂ) - z‖
      ≤ (1 + M) / ((n : ℝ) - 1 - (j : ℝ) - M) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_ge
    _ < ε := by
        rw [div_lt_iff₀ hden_pos]
        have hlt : (1 + M) / ε < (n : ℝ) - 1 - (j : ℝ) - M := by linarith
        rwa [div_lt_iff₀ hε, mul_comm] at hlt

/-- Locally uniform product-ratio limit on every compact set `K ⊆ ℂ`:
`[n]_k / ∏ j ∈ range k, (n - 1 - j - z) → 1` uniformly on `K` as `n → ∞`. -/
theorem tendstoUniformlyOn_descFactorial_div_prod (k : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (n.descFactorial k : ℂ) / ∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z))
      (fun _ ↦ (1 : ℂ)) atTop K := by
  have hprod : TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        ∏ j ∈ Finset.range k, (((n : ℂ) - (j : ℂ)) / ((n : ℂ) - 1 - (j : ℂ) - z)))
      (fun _ ↦ (1 : ℂ)) atTop K := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact tendsto_const_nhds.tendstoUniformlyOn_const K
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      exact tendstoUniformlyOn_mul_const_one ih (tendstoUniformlyOn_sub_div_sub_sub_one k hK)
  rw [Metric.tendstoUniformlyOn_iff] at hprod ⊢
  intro ε hε
  filter_upwards [hprod ε hε, eventually_ge_atTop k] with n hn hkn z hz
  have h := hn z hz
  rwa [descFactorial_natCast_eq_prod hkn, ← Finset.prod_div_distrib]

end Papers.arxiv_2608_27495

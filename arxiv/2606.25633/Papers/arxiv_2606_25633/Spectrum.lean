module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Complex symmetric
   generalized product type operators on weighted Bergman spaces", arXiv:2606.25633,
   https://arxiv.org/abs/2606.25633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25633.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectrum and Eigenvalues of Normal Generalized Product Type Operators (`arXiv:2606.25633`)

Formalization under standard Lean axioms of Section 3, Theorem 5 of Aakriti Sharma,
"Complex symmetric generalized product type operators on weighted Bergman spaces"
(`arXiv:2606.25633`), characterizing the spectrum, point spectrum (eigenvalues), and monomial
eigenvectors of bounded monomial-symbol weighted composition-differentiation operators
$W_{a z^n, c z}^n$ on $A_\beta^2(\mathbb{D})$.

In the source paper's convention $\mathbb{N} = \{1, 2, \dots\}$ (`1 ≤ n`), boundedness of
$W_{a z^n, c z}^n$ with $a \neq 0$ automatically forces $|c| < 1$, compact-type decay of the
diagonal entries along the monomial Hilbert basis, and $0$ to be an eigenvalue (on $z^0 = 1$). We
also provide `theorem5_spectrum_of_norm_lt_one` covering all `n : ℕ` (including `n = 0`) whenever
`‖c‖ < 1 ∨ a = 0`.

## Main declarations

* `theorem5_monomial_hasEigenvector`: for every `m ≥ n`, `monomial 2 β m` is an eigenvector of
  `W_{a z^n, c z}^n` with eigenvalue `(m! / (m - n)!) * a * c ^ (m - n)`.
* `theorem5_iteratedDeriv_zero`, `theorem5_eigenvalue_mem`: iterated-derivative evaluation of
  `W_{a z^n, c z}^n f` at the origin and order-of-vanishing classification showing every eigenvalue
  belongs to `{0} ∪ {(m! / (m - n)!) * a * c ^ (m - n) | m ≥ n}`.
* `theorem5_spectrum_of_norm_lt_one`: exact Banach-algebra spectrum for all `n : ℕ` when
  `‖c‖ < 1 ∨ a = 0`.
* `theorem5_spectrum_and_eigenvalues`: Section 3, Theorem 5 for `1 ≤ n`, proving
  equality of both `spectrum ℂ (weightedCompDiffOp β n hW)` and the eigenvalue set with
  `{0} ∪ {(m! / (m - n)!) * a * c ^ (m - n) | m ≥ n}`, together with the monomial eigenvector
  property for all `m ≥ n`.
* `theorem5_nonvacuity_witness`: joint intended-domain non-vacuity witness on
  $A_{1/2}^2(\mathbb{D})$ (`n = 1`, `a = 1`, `c = 1 / 2`).

## Source correspondence

* Section 3, Theorem 5: `theorem5_spectrum_and_eigenvalues`,
  `theorem5_monomial_hasEigenvector`, `theorem5_iteratedDeriv_zero`, `theorem5_eigenvalue_mem`,
  `theorem5_spectrum_of_norm_lt_one`, `theorem5_nonvacuity_witness`.

## Formalization Notes

None (in the source paper's standing convention $\mathbb{N} = \mathbb{Z}_{\ge 1}$, formalized by
`1 ≤ n`; display equation `\eqref{q1}` in the proof has a harmless extra factor $c^n$ that is not
used in the theorem statement or the monomial formula `(3.17)`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real

namespace Papers.arxiv_2606_25633

open Complex.DiskWeightedBergmanSpace

/-! ### Section 3, Theorem 5: Monomial Eigenvectors, Point Spectrum, and Full Spectrum -/

section Theorem5

private lemma monomial_ne_zero (β : ℝ) [Fact (-1 < β)] (m : ℕ) :
    monomial 2 β m ≠ 0 := by
  intro h0
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hval := congrArg (fun f : DiskWeightedBergmanSpace 2 β ↦ f (1 / 2)) h0
  rw [monomial_apply_of_mem 2 β m hz, DiskWeightedBergmanSpace.zero_apply] at hval
  exact pow_ne_zero m (by norm_num : (1 / 2 : ℂ) ≠ 0) hval

private lemma descFactorial_eq_div_factorial {m n : ℕ} (hnm : n ≤ m) :
    (m.descFactorial n : ℂ) = (m.factorial : ℂ) / ((m - n).factorial : ℂ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - n))]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnm

private lemma descFactorial_ge_self {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    m ≤ m.descFactorial n := by
  have hm1 : 1 ≤ m := hn.trans hnm
  have hsub : m - n ≤ m - 1 := Nat.sub_le_sub_left hn m
  have hfac_le : (m - n).factorial ≤ (m - 1).factorial := Nat.factorial_le hsub
  have hdesc_mul : m.descFactorial n * (m - n).factorial = m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm n.factorial]
    exact Nat.choose_mul_factorial_mul_factorial hnm
  have hmul : m * (m - 1).factorial ≤ m.descFactorial n * (m - 1).factorial := by
    calc m * (m - 1).factorial
        = m.factorial := Nat.mul_factorial_pred (by omega)
      _ = m.descFactorial n * (m - n).factorial := hdesc_mul.symm
      _ ≤ m.descFactorial n * (m - 1).factorial := Nat.mul_le_mul_left _ hfac_le
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos (m - 1))

private lemma norm_symbol_lt_one_of_bounded {β : ℝ} [Fact (-1 < β)] {n : ℕ} (hn : 1 ≤ n)
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ) {a c : ℂ} (ha : a ≠ 0)
    (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) : ‖c‖ < 1 := by
  by_contra hc_not_lt
  have hc_ge_one : 1 ≤ ‖c‖ := not_lt.mp hc_not_lt
  have hdiag := isDiagonalOnBasis_monomial_weight_symbol hW hu hϑ
  let T := weightedCompDiffOp β n hW
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let m : ℕ := max n (Nat.floor (‖T‖ / ‖a‖) + 1)
  have hnm : n ≤ m := le_max_left _ _
  have hm_gt : ‖T‖ / ‖a‖ < (m : ℝ) :=
    (Nat.lt_floor_add_one (‖T‖ / ‖a‖)).trans_le (by exact_mod_cast le_max_right n _)
  have hT_lt : ‖T‖ < (m : ℝ) * ‖a‖ := (div_lt_iff₀ ha_pos).mp hm_gt
  have hbound := ContinuousLinearMap.norm_diag_le_opNorm hdiag m
  have hm_not_lt : ¬ m < n := not_lt.mpr hnm
  simp only [hm_not_lt, ↓reduceIte, ← descFactorial_eq_div_factorial hnm, norm_mul, norm_pow,
    Complex.norm_natCast] at hbound
  have hdesc_ge : (m : ℝ) ≤ (m.descFactorial n : ℝ) := by
    exact_mod_cast descFactorial_ge_self hn hnm
  have hpow_ge : (1 : ℝ) ≤ ‖c‖ ^ (m - n) := one_le_pow₀ hc_ge_one
  have hm_le : (m : ℝ) * ‖a‖ ≤ (m.descFactorial n : ℝ) * ‖a‖ * ‖c‖ ^ (m - n) := by
    calc (m : ℝ) * ‖a‖ ≤ (m.descFactorial n : ℝ) * ‖a‖ :=
          mul_le_mul_of_nonneg_right hdesc_ge ha_pos.le
      _ = (m.descFactorial n : ℝ) * ‖a‖ * 1 := (mul_one _).symm
      _ ≤ (m.descFactorial n : ℝ) * ‖a‖ * ‖c‖ ^ (m - n) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  linarith

private lemma tendsto_monomial_diag_zero {n : ℕ} {a c : ℂ} (hc : ‖c‖ < 1 ∨ a = 0) :
    Tendsto (fun m : ℕ ↦
      if m < n then (0 : ℂ) else ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n))
      atTop (𝓝 0) := by
  rcases hc with hc_lt | rfl
  · by_cases hc0 : c = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      have hnot : ¬ m < n := by omega
      have hsub : m - n ≠ 0 := by omega
      simp [hnot, hc0, zero_pow hsub]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have htend := (tendsto_pow_const_mul_const_pow_of_lt_one n hc_pos.le hc_lt).const_mul
        (‖a‖ * (‖c‖⁻¹) ^ n)
      rw [mul_zero] at htend
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
      filter_upwards [eventually_ge_atTop n] with m hnm
      have hnot : ¬ m < n := not_lt.mpr hnm
      simp only [hnot, ↓reduceIte, ← descFactorial_eq_div_factorial hnm, norm_mul, norm_pow,
        Complex.norm_natCast]
      have hdesc : (m.descFactorial n : ℝ) ≤ (m : ℝ) ^ n := by
        exact_mod_cast Nat.descFactorial_le_pow m n
      have hcpow : ‖c‖ ^ (m - n) = (‖c‖⁻¹) ^ n * ‖c‖ ^ m := by
        have h1 : ‖c‖ ^ m = ‖c‖ ^ n * ‖c‖ ^ (m - n) := by
          rw [← pow_add, Nat.add_sub_of_le hnm]
        rw [h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc_pos.ne', one_pow, one_mul]
      rw [hcpow]
      calc (m.descFactorial n : ℝ) * ‖a‖ * (‖c‖⁻¹ ^ n * ‖c‖ ^ m)
          = (‖a‖ * ‖c‖⁻¹ ^ n) * ((m.descFactorial n : ℝ) * ‖c‖ ^ m) := by ring
        _ ≤ (‖a‖ * ‖c‖⁻¹ ^ n) * ((m : ℝ) ^ n * ‖c‖ ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdesc (pow_nonneg hc_pos.le m)) (by positivity)
  · convert tendsto_const_nhds (x := (0 : ℂ)) using 1
    ext m; split_ifs <;> simp

/-- For every `m ≥ n`, the monomial `DiskWeightedBergmanSpace.monomial 2 β m` is an eigenvector of
`W_{a z^n, c z}^n` associated with the eigenvalue `((m.factorial : ℂ) / (m - n).factorial) * a *
c ^ (m - n)`. -/
theorem theorem5_monomial_hasEigenvector {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {a c : ℂ} (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) {m : ℕ} (hm : n ≤ m) :
    Module.End.HasEigenvector
      (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW).toLinearMap
      (((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n))
      (Complex.DiskWeightedBergmanSpace.monomial 2 β m) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, monomial_ne_zero β m⟩
  have h := weightedCompDiffOp_monomial_weight_symbol_monomial hW hu hϑ m
  have hnot : ¬ m < n := not_lt.mpr hm
  simpa [hnot] using h

private lemma derivReproducingKernel_zero_eq_smul_orthonormalBasis {β : ℝ} [Fact (-1 < β)]
    (m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧
      derivReproducingKernel β m 0 (mem_ball_self zero_lt_one) =
        (c : ℂ) • orthonormalBasis β m := by
  have hβ : -1 < β := Fact.out
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hnorm_ne : ‖monomial 2 β m‖ ≠ 0 := norm_ne_zero_iff.mpr (monomial_ne_zero β m)
  let c : ℝ := (β + 1) * (∏ i ∈ Finset.range m, (β + 2 + i)) * ‖monomial 2 β m‖
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (by linarith)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))
    hnorm_ne
  refine ⟨c, hc_ne, ?_⟩
  ext z hz
  rw [derivReproducingKernel_apply_of_mem β m 0 h0 hz, weightedBergmanDerivKernel_def,
    orthonormalBasis_apply, smul_smul, DiskWeightedBergmanSpace.smul_apply,
    monomial_apply_of_mem 2 β m hz]
  simp only [star_zero, zero_mul, sub_zero, Complex.one_cpow, mul_one]
  dsimp only [c]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hnorm_ne]

/-- At the origin, the `m`-th derivative of `W_{a z^n, c z}^n f` vanishes for `m < n` and equals
`((m.factorial : ℂ) / (m - n).factorial) * a * c ^ (m - n) * iteratedDeriv m f 0` for `m ≥ n`. -/
theorem theorem5_iteratedDeriv_zero {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {a c : ℂ} (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z)
    (f : Complex.DiskWeightedBergmanSpace 2 β) (m : ℕ) :
    iteratedDeriv m (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW f : ℂ → ℂ) 0 =
      (if m < n then (0 : ℂ)
        else ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n)) *
        iteratedDeriv m (f : ℂ → ℂ) 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨cm, _, hker_eq⟩ := derivReproducingKernel_zero_eq_smul_orthonormalBasis (β := β) m
  have hadj := ContinuousLinearMap.isDiagonalOnBasis_adjoint
    (isDiagonalOnBasis_monomial_weight_symbol hW hu hϑ) m
  rw [← inner_derivReproducingKernel m h0 (weightedCompDiffOp β n hW f),
    ← inner_derivReproducingKernel m h0 f,
    ← ContinuousLinearMap.adjoint_inner_left, hker_eq, map_smul, hadj, smul_comm,
    inner_smul_left, starRingEnd_apply, star_star]

/-- Every eigenvalue of `W_{a z^n, c z}^n` on `DiskWeightedBergmanSpace 2 β` belongs to
`{0} ∪ {((m.factorial : ℂ) / (m - n).factorial) * a * c ^ (m - n) | m ≥ n}`. -/
theorem theorem5_eigenvalue_mem {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {a c : ℂ} (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW).toLinearMap μ) :
    μ ∈ ({0} : Set ℂ) ∪
      {ν : ℂ | ∃ m ≥ n, ν = ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n)} := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hf
  obtain ⟨hf_eig, hf_ne⟩ := hf
  have hex : ∃ m : ℕ, iteratedDeriv m (f : ℂ → ℂ) 0 ≠ 0 := by
    by_contra hall; push Not at hall
    refine hf_ne ((orthonormalBasis β).repr.injective ?_)
    ext m
    obtain ⟨cm, hcm_ne, hker_eq⟩ := derivReproducingKernel_zero_eq_smul_orthonormalBasis (β := β) m
    have hin0 := hall m
    rw [← inner_derivReproducingKernel m (mem_ball_self zero_lt_one) f, hker_eq, inner_smul_left,
      starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] at hin0
    have horth : ⟪orthonormalBasis β m, f⟫_ℂ = 0 :=
      (mul_eq_zero.mp hin0).resolve_left (Complex.ofReal_ne_zero.mpr hcm_ne)
    rw [(orthonormalBasis β).repr_apply_apply, horth, map_zero]; rfl
  classical
  let m := Nat.find hex
  have hm_ne : iteratedDeriv m (f : ℂ → ℂ) 0 ≠ 0 := Nat.find_spec hex
  have hTf_eq : weightedCompDiffOp β n hW f = μ • f := hf_eig
  have hLHS : iteratedDeriv m (weightedCompDiffOp β n hW f : ℂ → ℂ) 0 =
      μ * iteratedDeriv m (f : ℂ → ℂ) 0 := by
    rw [hTf_eq]
    have hev : ((μ • f : DiskWeightedBergmanSpace 2 β) : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ ↦ μ * (f : ℂ → ℂ) z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact DiskWeightedBergmanSpace.smul_apply μ f z
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field]
  have hRHS := theorem5_iteratedDeriv_zero hW hu hϑ f m
  have hμ_eq : μ = if m < n then (0 : ℂ)
      else ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n) :=
    mul_right_cancel₀ hm_ne (hLHS.symm.trans hRHS)
  split_ifs at hμ_eq with hmn
  · exact Or.inl (mem_singleton_iff.mpr hμ_eq)
  · exact Or.inr ⟨m, Nat.le_of_not_lt hmn, hμ_eq⟩

/-- For all `n : ℕ` (including `n = 0`) whenever `‖c‖ < 1 ∨ a = 0`, the Banach-algebra spectrum of
`W_{a z^n, c z}^n` on `DiskWeightedBergmanSpace 2 β` equals
`{0} ∪ {((m.factorial : ℂ) / (m - n).factorial) * a * c ^ (m - n) | m ≥ n}`. -/
theorem theorem5_spectrum_of_norm_lt_one {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {a c : ℂ} (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) (hc : ‖c‖ < 1 ∨ a = 0) :
    spectrum ℂ (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) =
      ({0} : Set ℂ) ∪
        {μ : ℂ | ∃ m ≥ n,
          μ = ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n)} := by
  rw [ContinuousLinearMap.spectrum_eq_insert_zero_of_isDiagonalOnBasis_tendsto_zero
    (isDiagonalOnBasis_monomial_weight_symbol hW hu hϑ) (tendsto_monomial_diag_zero hc)]
  ext μ
  simp only [mem_insert_iff, mem_range, singleton_union]
  change (μ = 0 ∨ _) ↔ (μ = 0 ∨ ∃ m ≥ n, _)
  constructor
  · rintro (rfl | ⟨m, rfl⟩)
    · exact Or.inl rfl
    · split_ifs with hmn
      · exact Or.inl rfl
      · exact Or.inr ⟨m, Nat.le_of_not_lt hmn, rfl⟩
  · rintro (rfl | ⟨m, hnm, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨m, ?_⟩
      have hnot : ¬ m < n := not_lt.mpr hnm
      simp [hnot]

/-- For `-1 < β`, `1 ≤ n`, and a bounded weighted composition-differentiation operator
`W_{u,ϑ}^n` on `DiskWeightedBergmanSpace 2 β` with `u z = a * z ^ n` and `ϑ z = c * z` on
`Metric.ball (0 : ℂ) 1`:
1. the spectrum `spectrum ℂ (weightedCompDiffOp β n hW)` equals
   `{0} ∪ {((m.factorial : ℂ) / (m - n).factorial) * a * c ^ (m - n) | m ≥ n}`;
2. the set of eigenvalues `{μ | HasEigenvalue (weightedCompDiffOp β n hW).toLinearMap μ}` coincides
   with that same set;
3. for every `m ≥ n`, `monomial 2 β m` is an eigenvector associated with the eigenvalue
   `((m.factorial : ℂ) / (m - n).factorial) * a * c ^ (m - n)`. -/
theorem theorem5_spectrum_and_eigenvalues {β : ℝ} [Fact (-1 < β)] {n : ℕ} (hn : 1 ≤ n)
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {a c : ℂ} (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) :
    spectrum ℂ (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) =
        ({0} : Set ℂ) ∪
          {μ : ℂ | ∃ m ≥ n,
            μ = ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n)} ∧
      {μ : ℂ | Module.End.HasEigenvalue
          (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW).toLinearMap μ} =
        ({0} : Set ℂ) ∪
          {μ : ℂ | ∃ m ≥ n,
            μ = ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n)} ∧
      (∀ m ≥ n, Module.End.HasEigenvector
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW).toLinearMap
        (((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n))
        (Complex.DiskWeightedBergmanSpace.monomial 2 β m)) := by
  have hc : ‖c‖ < 1 ∨ a = 0 := by
    by_cases ha : a = 0
    · exact Or.inr ha
    · exact Or.inl (norm_symbol_lt_one_of_bounded hn hW ha hu hϑ)
  refine ⟨theorem5_spectrum_of_norm_lt_one hW hu hϑ hc, ?_,
    fun m hm ↦ theorem5_monomial_hasEigenvector hW hu hϑ hm⟩
  ext μ
  refine ⟨fun hμ ↦ theorem5_eigenvalue_mem hW hu hϑ hμ, ?_⟩
  rintro (h0 | ⟨m, hm, rfl⟩)
  · rw [mem_singleton_iff.mp h0]
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := monomial 2 β 0) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, monomial_ne_zero β 0⟩
    have h := weightedCompDiffOp_monomial_weight_symbol_monomial hW hu hϑ 0
    have hlt : 0 < n := hn
    simpa [hlt] using h
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      (theorem5_monomial_hasEigenvector hW hu hϑ hm)

/-- Explicit bounded weighted composition-differentiation operator `W_{z, z / 2}^1` on
`DiskWeightedBergmanSpace 2 (1 / 2)` satisfying the hypotheses of
`theorem5_spectrum_and_eigenvalues` with `1 ≤ 1`, `a = 1`, `c = 1 / 2`, and non-zero eigenvalue `1`
on `monomial 2 (1 / 2) 2`. -/
theorem theorem5_nonvacuity_witness :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ),
      1 ≤ (1 : ℕ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, u z = (1 : ℂ) * z ^ 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ϑ z = (1 / 2 : ℂ) * z) ∧
      (1 : ℂ) ∈ spectrum ℂ (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) ∧
      Module.End.HasEigenvector
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW).toLinearMap
        (1 : ℂ) (Complex.DiskWeightedBergmanSpace.monomial 2 (1 / 2) 2) := by
  let u : ℂ → ℂ := fun z ↦ z
  let ϑ : ℂ → ℂ := fun z ↦ z / 2
  have hW : IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ :=
    isBoundedWeightedCompDiff_of_supNorm_lt_one (1 / 2) 1 differentiableOn_id
      (differentiable_id.div_const 2).differentiableOn (by norm_num : (1 / 2 : ℝ) < 1)
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [ϑ]; rw [norm_div, Complex.norm_ofNat]; linarith)
      (fun z hz ↦ (mem_ball_zero_iff.mp hz).le)
  have hu : ∀ z ∈ ball (0 : ℂ) 1, u z = (1 : ℂ) * z ^ 1 := fun z _ ↦ by simp [u]
  have hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = (1 / 2 : ℂ) * z := fun z _ ↦ by dsimp only [ϑ]; ring
  obtain ⟨hspec, _, heig⟩ := theorem5_spectrum_and_eigenvalues le_rfl hW hu hϑ
  have hval : (((2 : ℕ).factorial : ℂ) / (((2 - 1 : ℕ).factorial : ℂ))) * (1 : ℂ) *
      (1 / 2 : ℂ) ^ (2 - 1 : ℕ) = (1 : ℂ) := by norm_num
  refine ⟨u, ϑ, hW, le_rfl, hu, hϑ, ?_, ?_⟩
  · rw [hspec]; exact Or.inr ⟨2, by omega, hval.symm⟩
  · have hm2 := heig 2 (by omega); rwa [hval] at hm2

end Theorem5

end Papers.arxiv_2606_25633

end

end

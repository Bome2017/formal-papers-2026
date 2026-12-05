module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2604_10771.PiecewiseTransfer
public import Papers.arxiv_2604_10771.RegularSymmetric

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Non-Attaining Finite-Codimensional Families in Real $C([0, 1])$

Formalizes Section 5 (`\label{sec:examples}`, lines 785–992 of
`main.tex`) and the main theorems of Section 1
(`\label{thm:intro-duality}`, lines 145–167) of Kania and Lewicki
(`arXiv:2604.10771`) over the real scalar field:

1. **Two-dimensional family (Theorem 5.2):** for every
   `2 < Λ ≤ (3 + √2) / 2`, there exists a closed codimension-`2` subspace `Y ⊆ C([0, 1], ℝ)` with
   `λ(Y, C([0, 1])) = Λ` that admits no minimal projection.
2. **Rademacher expectation and Stirling asymptotics (Lemma 5.3):**
   on the uniform probability space `(Ω_n, P_n)` (`Ω_n = {-1, 1}^n`) for even `n ≥ 2`, the
   Rademacher expectation `β_n = E_{P_n} |∑_{j=1}^n ε_j|` satisfies
   `β_n = C_n / 2^{n - 1} = n * 2^{-n} * Nat.choose n (n / 2)` and
   `β_n / √(2n / π) → 1` as `n → ∞` along even integers.
3. **Even-codimensional family (Theorem 5.4):** for every even `n ≥ 4`
   and every `2 < Λ ≤ 1 + β_n`, there exists a closed codimension-`n` subspace `Y ⊆ C([0, 1], ℝ)`
   with `λ(Y, C([0, 1])) = Λ` that admits no minimal projection.
4. **Full range `[2, ∞)` (Corollaries 5.5–5.6 and Theorem 1.2):** for every `Λ ∈ [2, ∞)`, there
   exists a closed finite-codimensional subspace `Y ⊆ C([0, 1], ℝ)` with `λ(Y, C([0, 1])) = Λ`
   that admits no minimal projection.

## Main declarations

- `Papers.arxiv_2604_10771.twoDimRatio`,
  `Papers.arxiv_2604_10771.exists_twoDimRatio_eq`: parameter curve `ρ(t) = (1 + t) / (1 + t^2)`
  covering `(1, (1 + √2) / 2]`.
- `Papers.arxiv_2604_10771.exists_codim_two_nonAttaining_continuousMap_unitInterval`: Theorem 5.2.
- `Papers.arxiv_2604_10771.rademacherProbMeasure`,
  `Papers.arxiv_2604_10771.rademacherCoord`,
  `Papers.arxiv_2604_10771.rademacherAbsSumExpectation`,
  `Papers.arxiv_2604_10771.rademacherAbsSumExpectation_eq_evenCombConst`,
  `Papers.arxiv_2604_10771.rademacherAbsSumExpectation_eq_choose`,
  `Papers.arxiv_2604_10771.tendsto_rademacherAbsSumExpectation_div_sqrt`,
  `Papers.arxiv_2604_10771.tendsto_rademacherAbsSumExpectation_atTop`: Lemma 5.3.
- `Papers.arxiv_2604_10771.exists_even_codim_nonAttaining_continuousMap_unitInterval`: Theorem 5.4.
- `Papers.arxiv_2604_10771.exists_finiteCodim_nonAttaining_of_two_lt`: Corollary 5.5.
- `Papers.arxiv_2604_10771.exists_finiteCodim_nonAttaining`: Corollary 5.6 and Theorem 1.2.
- `Papers.arxiv_2604_10771.intro_daugavet_duality`: Theorem 1.1.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1.1 (`\label{thm:intro-duality}`, `lines 145–158`): `intro_daugavet_duality`.
- Theorem 1.2 (`\label{thm:intro-main}`, `lines 160–167`): `exists_finiteCodim_nonAttaining`.
- Theorem 5.2 (`\label{thm:codim2}`, `lines 789–833`): `twoDimRatio`,
  `exists_codim_two_nonAttaining_continuousMap_unitInterval`.
- Lemma 5.3 (`\label{lem:Cn-rademacher}`, `lines 841–924`): `rademacherProbMeasure`,
  `rademacherAbsSumExpectation`, `rademacherAbsSumExpectation_eq_evenCombConst`,
  `rademacherAbsSumExpectation_eq_choose`, `tendsto_rademacherAbsSumExpectation_div_sqrt`.
- Theorem 5.4 (`\label{thm:even-codim}`, `lines 926–965`):
  `exists_even_codim_nonAttaining_continuousMap_unitInterval`.
- Corollary 5.5 (`\label{cor:all-lambda->2}`, `lines 967–978`):
  `exists_finiteCodim_nonAttaining_of_two_lt`.
- Corollary 5.6 (`\label{cor:all-lambda>=2}`, `lines 980–991`): `exists_finiteCodim_nonAttaining`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open PaperLib
open Daugavet Filter Function MeasureTheory Module NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Theorem 5.2: Two-dimensional non-attaining family -/

section CodimTwo

/-- Parameter function `ρ(t) = (1 + t) / (1 + t^2)` (`0 < t < 1`) realizing the projection
constants of the two-dimensional regular symmetric spaces `V_{1, t} ⊆ \ell_1^8(ℝ)`. -/
noncomputable def twoDimRatio (t : ℝ) : ℝ :=
  (1 + t) / (1 + t ^ 2)

/-- Definitional unfolding of `twoDimRatio`. -/
theorem twoDimRatio_def (t : ℝ) :
    twoDimRatio t = (1 + t) / (1 + t ^ 2) :=
  (rfl)

/-- `twoDimRatio` is continuous on `ℝ`. -/
theorem continuous_twoDimRatio : Continuous twoDimRatio := by
  unfold twoDimRatio
  refine (continuous_const.add continuous_id).div (continuous_const.add (continuous_id.pow 2)) ?_
  intro t
  positivity

/-- At `t = 1`, `twoDimRatio 1 = 1`. -/
theorem twoDimRatio_one : twoDimRatio 1 = 1 := by
  rw [twoDimRatio_def]
  norm_num

/-- At `t = √2 - 1`, `twoDimRatio (√2 - 1) = (1 + √2) / 2`. -/
theorem twoDimRatio_sqrt_two_sub_one :
    twoDimRatio (Real.sqrt 2 - 1) = (1 + Real.sqrt 2) / 2 := by
  rw [twoDimRatio_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden1 : 1 + (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 (by norm_num : (2 : ℝ) ≠ 0)]
  nlinarith [hsq]

/-- For every `1 < r ≤ (1 + √2) / 2`, there exists `t ∈ (0, 1)` with `twoDimRatio t = r`. -/
theorem exists_twoDimRatio_eq {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ (1 + Real.sqrt 2) / 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ twoDimRatio t = r := by
  let t₀ : ℝ := Real.sqrt 2 - 1
  have ht₀_pos : 0 < t₀ := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    dsimp [t₀]; linarith
  have ht₀_lt_one : t₀ < 1 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt 2 < 2 := by
      rw [h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [t₀]; linarith
  have hmem : r ∈ Set.Icc (twoDimRatio 1) (twoDimRatio t₀) := by
    rw [twoDimRatio_one, twoDimRatio_sqrt_two_sub_one]
    exact ⟨hr1.le, hr2⟩
  obtain ⟨t, ht_icc, htr⟩ :=
    intermediate_value_Icc' ht₀_lt_one.le continuous_twoDimRatio.continuousOn hmem
  refine ⟨t, ht₀_pos.trans_le ht_icc.1, lt_of_le_of_ne ht_icc.2 ?_, htr⟩
  intro ht1
  rw [ht1, twoDimRatio_one] at htr
  linarith

/-- **Theorem 5.2:** for every `2 < Λ ≤ (3 + √2) / 2`, there exists a
closed codimension-`2` subspace `Y` of the real space `C([0, 1], ℝ)` such that
`λ(Y, C([0, 1])) = Λ` and the infimum defining `λ(Y, C([0, 1]))` is not attained. -/
theorem exists_codim_two_nonAttaining_continuousMap_unitInterval
    {Λ : ℝ} (hΛ1 : 2 < Λ) (hΛ2 : Λ ≤ (3 + Real.sqrt 2) / 2) :
    ∃ Y : Submodule ℝ C(unitInterval, ℝ),
      IsClosed (Y : Set C(unitInterval, ℝ)) ∧
      Module.finrank ℝ (C(unitInterval, ℝ) ⧸ Y) = 2 ∧
      Y.relativeProjectionConstant = ENNReal.ofReal Λ ∧
      ¬ ∃ P : C(unitInterval, ℝ) →L[ℝ] Y, isMinimalProjection Y P := by
  let r : ℝ := Λ - 1
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2 : r ≤ (1 + Real.sqrt 2) / 2 := by dsimp [r]; linarith
  obtain ⟨t, ht0, ht1, htr⟩ := exists_twoDimRatio_eq hr1 hr2
  have hformula : ((1 : ℝ) ^ 2 + 1 * t) / ((1 : ℝ) ^ 2 + t ^ 2) = r := by
    have : ((1 : ℝ) ^ 2 + 1 * t) / ((1 : ℝ) ^ 2 + t ^ 2) = twoDimRatio t := by
      rw [twoDimRatio_def]; ring
    rw [this, htr]
  obtain ⟨V, hV_dim, hV_lam, hV_dup⟩ := exists_regSymmTwoDim ht0 ht1
  rw [hformula] at hV_lam
  let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval ℝ
  let W : Submodule ℝ (StrongDual ℝ C(unitInterval, ℝ)) :=
    (piecewiseCopyMeas (by omega : 0 < 8) V).map R.toLinearEquiv.toLinearMap
  have hfd : FiniteDimensional ℝ (piecewiseCopyMeas (by omega : 0 < 8) V) :=
    Module.Finite.equiv (piecewiseCopyMeasEquiv (by omega : 0 < 8) V).toLinearEquiv
  refine ⟨preAnnihilator W, isClosed_preAnnihilator W, ?_, ?_, ?_⟩
  · dsimp only [W]
    rw [finrank_quotient_preAnnihilator_map_rieszIsometryEquiv_unitInterval,
      finrank_piecewiseCopyMeas, hV_dim]
  · change (preAnnihilator (piecewiseCopyDual (by omega : 0 < 8) V)).relativeProjectionConstant =
      ENNReal.ofReal Λ
    rw [relativeProjectionConstant_preAnnihilator_piecewiseCopyDual (by omega : 0 < 8) V, hV_lam,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 1; dsimp [r]; ring
  · exact not_exists_isMinimalProjection_preAnnihilator_piecewiseCopyDual
      (by omega : 0 < 8) V hV_dup (by omega)

end CodimTwo

/-! ### Lemma 5.3: Rademacher expectation and Stirling asymptotic -/

section Rademacher

/-- Uniform probability measure `P_n(A) = 2^{-n} #A` on `Ω_n = {-1, 1}^n` (`Fin n → ℤˣ`),
equipped with the discrete power-set σ-algebra `⊤`. -/
noncomputable def rademacherProbMeasure (n : ℕ) : @Measure (Fin n → ℤˣ) ⊤ :=
  @HSMul.hSMul ℝ≥0∞ (@Measure (Fin n → ℤˣ) ⊤) (@Measure (Fin n → ℤˣ) ⊤) instHSMul
    (((2 : ℝ≥0∞) ^ n)⁻¹) (@Measure.count (Fin n → ℤˣ) ⊤)

/-- Definitional unfolding of `rademacherProbMeasure`. -/
theorem rademacherProbMeasure_def (n : ℕ) :
    rademacherProbMeasure n =
      @HSMul.hSMul ℝ≥0∞ (@Measure (Fin n → ℤˣ) ⊤) (@Measure (Fin n → ℤˣ) ⊤) instHSMul
        (((2 : ℝ≥0∞) ^ n)⁻¹) (@Measure.count (Fin n → ℤˣ) ⊤) :=
  (rfl)

/-- `rademacherProbMeasure n` is a probability measure on `Fin n → ℤˣ`. -/
theorem isProbabilityMeasure_rademacherProbMeasure (n : ℕ) :
    @IsProbabilityMeasure (Fin n → ℤˣ) ⊤ (rademacherProbMeasure n) := by
  let _ : MeasurableSpace (Fin n → ℤˣ) := ⊤
  refine ⟨?_⟩
  rw [rademacherProbMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fun, card_units_int, Fintype.card_fin]
  push_cast
  exact ENNReal.inv_mul_cancel (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- The `j`-th Rademacher coordinate `ε_j(ω) = ω_j ∈ {-1, 1}` on `Ω_n = Fin n → ℤˣ`. -/
def rademacherCoord (n : ℕ) (j : Fin n) (ω : Fin n → ℤˣ) : ℝ :=
  (ω j : ℝ)

/-- Definitional unfolding of `rademacherCoord`. -/
theorem rademacherCoord_def (n : ℕ) (j : Fin n) (ω : Fin n → ℤˣ) :
    rademacherCoord n j ω = (ω j : ℝ) :=
  (rfl)

/-- Expected absolute displacement `β_n = E_{P_n} |∑_{j=1}^n ε_j|` after `n` steps of the simple
symmetric random walk (`Lemma 5.3`). -/
noncomputable def rademacherAbsSumExpectation (n : ℕ) : ℝ :=
  @MeasureTheory.integral (Fin n → ℤˣ) ℝ _ _ ⊤ (rademacherProbMeasure n)
    (fun ω ↦ |∑ j : Fin n, rademacherCoord n j ω|)

/-- Definitional unfolding of `rademacherAbsSumExpectation`. -/
theorem rademacherAbsSumExpectation_def (n : ℕ) :
    rademacherAbsSumExpectation n =
      @MeasureTheory.integral (Fin n → ℤˣ) ℝ _ _ ⊤ (rademacherProbMeasure n)
        (fun ω ↦ |∑ j : Fin n, rademacherCoord n j ω|) :=
  (rfl)

/-- Finite-sum formula `β_n = 2^{-n} ∑_{ω ∈ {-1, 1}^n} |∑_{j=1}^n ω_j|`. -/
theorem rademacherAbsSumExpectation_eq_sum (n : ℕ) :
    rademacherAbsSumExpectation n =
      (2 : ℝ)⁻¹ ^ n * ∑ ω : Fin n → ℤˣ, |∑ j : Fin n, (ω j : ℝ)| := by
  have : @MeasurableSingletonClass (Fin n → ℤˣ) ⊤ :=
    @MeasurableSingletonClass.mk (Fin n → ℤˣ) ⊤ (fun _ ↦ trivial)
  rw [rademacherAbsSumExpectation_def, rademacherProbMeasure_def, integral_smul_measure,
    integral_fintype (mX := ⊤) _, ENNReal.toReal_inv, ENNReal.toReal_pow]
  · simp [Measure.real_def, Measure.count_singleton', rademacherCoord_def, inv_pow]
  · exact Integrable.of_finite (m := ⊤)

/-- **Lemma 5.3, first identity:** for every even `n ≥ 2`,
`β_n = C_n / 2^{n - 1}`. -/
theorem rademacherAbsSumExpectation_eq_evenCombConst {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    rademacherAbsSumExpectation n = (evenCombConst n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  rw [rademacherAbsSumExpectation_eq_sum, sum_abs_units_int_sum hn_even]
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ d => simp [pow_succ']
  rw [inv_pow, h2n]
  field_simp

private lemma sum_choose_mul_sub_two_eq (n : ℕ) :
    ∀ m : ℕ, 1 ≤ m → 2 * m ≤ n →
      ∑ l ∈ Finset.range m, n.choose l * (n - 2 * l) = n * (n - 1).choose (m - 1) := by
  intro m hm1 hm2
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1' : 1 ≤ m := by omega
      rw [Finset.sum_range_succ, ih hm1' (by omega)]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp only [Nat.succ_sub_one]
      have hrec : (d + 1).choose (r + 1) = d.choose r + d.choose (r + 1) :=
        Nat.choose_succ_succ d r
      have habs1 : (r + 1) * d.choose (r + 1) = (d - r) * d.choose r := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ d by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ d by omega)
        have hfr : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
        have hfd : (d - r).factorial = (d - r) * (d - (r + 1)).factorial := by
          have : d - r = (d - (r + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
        rw [hfr] at h1
        rw [hfd] at h2
        have hpos : 0 < r.factorial * (d - (r + 1)).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have heq : ((r + 1) * d.choose (r + 1)) * (r.factorial * (d - (r + 1)).factorial) =
            ((d - r) * d.choose r) * (r.factorial * (d - (r + 1)).factorial) := by
          calc ((r + 1) * d.choose (r + 1)) * (r.factorial * (d - (r + 1)).factorial)
              = d.choose (r + 1) * ((r + 1) * r.factorial) * (d - (r + 1)).factorial := by ring
            _ = d.factorial := h1
            _ = d.choose r * r.factorial * ((d - r) * (d - (r + 1)).factorial) := h2.symm
            _ = ((d - r) * d.choose r) * (r.factorial * (d - (r + 1)).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      have habs2 : (d + 1) * d.choose (r + 1) =
          (d.choose r + d.choose (r + 1)) * (d + 1 - 2 * (r + 1)) + (d + 1) * d.choose r := by
        zify [show r ≤ d by omega, show 2 * (r + 1) ≤ d + 1 by omega] at habs1 ⊢
        linarith
      rw [hrec]
      linarith

/-- Telescoping identity `C_n = n * Nat.choose (n - 1) (n / 2 - 1)` for every even `n ≥ 2`. -/
theorem evenCombConst_eq_mul_choose {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    evenCombConst n = n * (n - 1).choose (n / 2 - 1) := by
  rw [evenCombConst_def]
  obtain ⟨k, rfl⟩ := hn_even
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  exact sum_choose_mul_sub_two_eq (k + k) k hk (by omega)

/-- **Lemma 5.3, second identity:** for every even `n ≥ 2`,
`β_n = n * 2^{-n} * Nat.choose n (n / 2)`. -/
theorem rademacherAbsSumExpectation_eq_choose {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    rademacherAbsSumExpectation n =
      (n : ℝ) * (2 : ℝ)⁻¹ ^ n * (n.choose (n / 2) : ℝ) := by
  rw [rademacherAbsSumExpectation_eq_evenCombConst hn_even hn2,
    evenCombConst_eq_mul_choose hn_even hn2]
  obtain ⟨k, rfl⟩ := hn_even
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hchoose_symm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    simpa [hsub] using (Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)).symm
  have hcentral : (k + k).choose k = 2 * (k + k - 1).choose (k - 1) := by
    have hkk : k + k = 2 * m + 2 := by omega
    have hk1 : k - 1 = m := by omega
    rw [hkk, hk1, show 2 * m + 2 - 1 = 2 * m + 1 by omega, hm, Nat.choose_succ_succ,
      hchoose_symm]
    ring
  rw [hdiv, hcentral]
  have h2pow : (2 : ℝ) ^ (k + k) = 2 * (2 : ℝ) ^ (k + k - 1) := by
    cases h : k + k with
    | zero => omega
    | succ d => simp [pow_succ']
  push_cast
  rw [inv_pow, h2pow]
  field_simp

private lemma stirling_centralBinom_ratio_eq (k : ℕ) (hk : 1 ≤ k) :
    rademacherAbsSumExpectation (2 * k) / Real.sqrt (2 * ((2 * k : ℕ) : ℝ) / Real.pi) =
      Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) := by
  have heven : Even (2 * k) := ⟨k, by ring⟩
  have hn2 : 2 ≤ 2 * k := by omega
  rw [rademacherAbsSumExpectation_eq_choose heven hn2]
  have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by omega)
  rw [hdiv, ← Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  have hchoose_fac : (((2 * k).choose k : ℕ) : ℝ) =
      ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
    have hmul : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have hsub : 2 * k - k = k := by omega
      rwa [hsub] at h
    have hmulR : (((2 * k).choose k : ℕ) : ℝ) * ((k.factorial : ℝ) ^ 2) =
        ((2 * k).factorial : ℝ) := by
      have hmulR' : (((2 * k).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
          ((2 * k).factorial : ℝ) := by exact_mod_cast hmul
      linarith [show (((2 * k).choose k : ℕ) : ℝ) * ((k.factorial : ℝ) ^ 2) =
        (((2 * k).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) by ring]
    have hfac_ne : (k.factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    exact eq_div_of_mul_eq hfac_ne hmulR
  rw [hchoose_fac]
  dsimp only [Stirling.stirlingSeq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hsqrt1 : Real.sqrt (2 * ((2 * k : ℕ) : ℝ) / Real.pi) =
      2 * Real.sqrt (k : ℝ) / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by positivity),
      show 2 * ((2 * k : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (k : ℝ) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) = 2 * Real.sqrt (k : ℝ) := by
    rw [show 2 * ((2 * k : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (k : ℝ) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt3 : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by norm_num) (k : ℝ)
  have hpow1 : (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) =
      (2 : ℝ) ^ (2 * k) * ((k : ℝ) / Real.exp 1) ^ (2 * k) := by
    rw [show ((2 * k : ℕ) : ℝ) / Real.exp 1 = 2 * ((k : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow]
  have hpow2 : ((k : ℝ) / Real.exp 1) ^ (2 * k) = (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2]
  rw [hsqrt1, hsqrt2, hsqrt3, hpow1, hpow2, inv_pow]
  have hpow_ne : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtk_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  push_cast
  field_simp
  nlinarith [hsqrt2_sq, hsqrtk_sq]

/-- **Lemma 5.3, Stirling asymptotic:**
`β_{2(k+1)} / √(2 * 2(k+1) / π) → 1` as `k → ∞`. -/
theorem tendsto_rademacherAbsSumExpectation_div_sqrt :
    Tendsto
      (fun k : ℕ ↦
        rademacherAbsSumExpectation (2 * (k + 1)) /
          Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi))
      atTop (𝓝 1) := by
  have hrew :
      (fun k : ℕ ↦
        rademacherAbsSumExpectation (2 * (k + 1)) /
          Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi)) =
      fun k : ℕ ↦
        Real.sqrt Real.pi *
          (Stirling.stirlingSeq (2 * (k + 1)) / (Stirling.stirlingSeq (k + 1)) ^ 2) :=
    funext fun k ↦ stirling_centralBinom_ratio_eq (k + 1) (Nat.succ_pos k)
  rw [hrew]
  have h1 : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (2 * (k + 1)))
      atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have h2 : Tendsto (fun k : ℕ ↦ (Stirling.stirlingSeq (k + 1)) ^ 2) atTop
      (𝓝 ((Real.sqrt Real.pi) ^ 2)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).pow 2
  have hpi_ne : (Real.sqrt Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim : Tendsto
      (fun k : ℕ ↦ Real.sqrt Real.pi *
        (Stirling.stirlingSeq (2 * (k + 1)) / (Stirling.stirlingSeq (k + 1)) ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi * (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2))) :=
    tendsto_const_nhds.mul (h1.div h2 hpi_ne)
  have hval : Real.sqrt Real.pi * (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2) = 1 := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    field_simp
  rwa [hval] at hlim

/-- Along the even integers `2 * (k + 1)`, `β_{2(k+1)} → +∞` as `k → ∞`. -/
theorem tendsto_rademacherAbsSumExpectation_atTop :
    Tendsto (fun k : ℕ ↦ rademacherAbsSumExpectation (2 * (k + 1))) atTop atTop := by
  have hsqrt_tendsto :
      Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi)) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((max b 0) ^ 2 * Real.pi / 4)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hb0 : b ≤ max b 0 := le_max_left b 0
    have hmax_nonneg : 0 ≤ max b 0 := le_max_right b 0
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hkR : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have harg : (max b 0) ^ 2 ≤ 2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi := by
      rw [le_div_iff₀ hpi_pos]
      push_cast
      linarith
    calc b ≤ max b 0 := hb0
      _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq hmax_nonneg).symm
      _ ≤ Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi) := Real.sqrt_le_sqrt harg
  have hmul :
      Tendsto
        (fun k : ℕ ↦
          (rademacherAbsSumExpectation (2 * (k + 1)) /
            Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi)) *
          Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi))
        atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one
      tendsto_rademacherAbsSumExpectation_div_sqrt hsqrt_tendsto
  refine hmul.congr fun k ↦ ?_
  have hpos : 0 < Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ) / Real.pi) :=
    Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  exact div_mul_cancel₀ _ hpos.ne'

end Rademacher

/-! ### Theorem 5.4, Corollaries 5.5–5.6, and Main Theorems 1.1–1.2 -/

section EvenCodimAndMain

private lemma continuousOn_rhoN_Ici {n : ℕ} (hn4 : 4 ≤ n) :
    ContinuousOn (rhoN n) (Set.Ici 0) := by
  have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hrew : rhoN n = fun a : ℝ ↦
      ((2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a) +
        a / ((2 : ℝ) ^ (n - 1) + a))⁻¹ :=
    funext fun a ↦ rhoN_def n a
  rw [hrew]
  refine ContinuousOn.inv₀ ?_ fun a ha ↦ ?_
  · refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro a ha
      have : 0 ≤ a := ha
      positivity
    · refine continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_
      intro a ha
      have : 0 ≤ a := ha
      positivity
  · have : 0 ≤ a := ha
    positivity

private lemma tendsto_rhoN_atTop {n : ℕ} (hn4 : 4 ≤ n) :
    Tendsto (rhoN n) atTop (𝓝 1) := by
  have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hrew : rhoN n = fun a : ℝ ↦
      ((2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a) +
        a / ((2 : ℝ) ^ (n - 1) + a))⁻¹ :=
    funext fun a ↦ rhoN_def n a
  rw [hrew]
  have ht1 : Tendsto (fun a : ℝ ↦ (2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop (evenCombConst n : ℝ)
        (Filter.Tendsto.const_mul_atTop hn tendsto_id))
  have ht2_eq : ∀ᶠ a : ℝ in atTop,
      a / ((2 : ℝ) ^ (n - 1) + a) = 1 - (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) + a) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
    have hden : (2 : ℝ) ^ (n - 1) + a ≠ 0 := by linarith
    field_simp
    ring
  have ht2 : Tendsto (fun a : ℝ ↦ a / ((2 : ℝ) ^ (n - 1) + a)) atTop (𝓝 1) := by
    rw [tendsto_congr' ht2_eq]
    have hsub : Tendsto (fun a : ℝ ↦ (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) + a)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop ((2 : ℝ) ^ (n - 1)) tendsto_id)
    simpa using tendsto_const_nhds.sub hsub
  have hsum : Tendsto
      (fun a : ℝ ↦ (2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a) +
        a / ((2 : ℝ) ^ (n - 1) + a))
      atTop (𝓝 (0 + 1)) :=
    ht1.add ht2
  simpa using hsum.inv₀ (by norm_num)

/-- For every even `n ≥ 4` and every `1 < r ≤ β_n`, there exists `a ≥ 0` with `rhoN n a = r`. -/
theorem exists_rhoN_eq {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ rademacherAbsSumExpectation n) :
    ∃ a : ℝ, 0 ≤ a ∧ rhoN n a = r := by
  have h0 : rhoN n 0 = rademacherAbsSumExpectation n := by
    rw [rhoN_zero, rademacherAbsSumExpectation_eq_evenCombConst hn_even (by omega)]
  have hev := (Metric.tendsto_nhds.mp (tendsto_rhoN_atTop hn4) (r - 1) (by linarith)).and
    (Filter.eventually_ge_atTop (0 : ℝ))
  obtain ⟨A, hA_dist, hA_nonneg⟩ := hev.exists
  have hA_lt : rhoN n A < r := by
    have habs := abs_lt.mp hA_dist
    linarith [habs.2]
  have hmem : r ∈ Set.Icc (rhoN n A) (rhoN n 0) := ⟨hA_lt.le, h0 ▸ hr2⟩
  obtain ⟨a, ha_icc, har⟩ :=
    intermediate_value_Icc' hA_nonneg
      ((continuousOn_rhoN_Ici hn4).mono (Set.Icc_subset_Ici_self)) hmem
  exact ⟨a, ha_icc.1, har⟩

/-- **Theorem 5.4:** for every even `n ≥ 4` and every
`2 < Λ ≤ 1 + β_n`, there exists a closed codimension-`n` subspace `Y` of the real space
`C([0, 1], ℝ)` such that `λ(Y, C([0, 1])) = Λ` and the infimum defining `λ(Y, C([0, 1]))` is not
attained. -/
theorem exists_even_codim_nonAttaining_continuousMap_unitInterval
    {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {Λ : ℝ} (hΛ1 : 2 < Λ) (hΛ2 : Λ ≤ 1 + rademacherAbsSumExpectation n) :
    ∃ Y : Submodule ℝ C(unitInterval, ℝ),
      IsClosed (Y : Set C(unitInterval, ℝ)) ∧
      Module.finrank ℝ (C(unitInterval, ℝ) ⧸ Y) = n ∧
      Y.relativeProjectionConstant = ENNReal.ofReal Λ ∧
      ¬ ∃ P : C(unitInterval, ℝ) →L[ℝ] Y, isMinimalProjection Y P := by
  let r : ℝ := Λ - 1
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr2 : r ≤ rademacherAbsSumExpectation n := by dsimp [r]; linarith
  obtain ⟨a, ha, har⟩ := exists_rhoN_eq hn_even hn4 hr1 hr2
  let N : ℕ := 2 * n.factorial * 2 ^ n
  have hN : 0 < N := by
    dsimp [N]
    have h1 := Nat.factorial_pos n
    have h2 : 0 < 2 ^ n := pow_pos (by omega) n
    positivity
  obtain ⟨V, hV_dim, hV_lam, hV_dup⟩ := exists_regSymmEvenDim hn_even hn4 ha
  rw [har] at hV_lam
  let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval ℝ
  let W : Submodule ℝ (StrongDual ℝ C(unitInterval, ℝ)) :=
    (piecewiseCopyMeas hN V).map R.toLinearEquiv.toLinearMap
  have hfd : FiniteDimensional ℝ (piecewiseCopyMeas hN V) :=
    Module.Finite.equiv (piecewiseCopyMeasEquiv hN V).toLinearEquiv
  refine ⟨preAnnihilator W, isClosed_preAnnihilator W, ?_, ?_, ?_⟩
  · dsimp only [W]
    rw [finrank_quotient_preAnnihilator_map_rieszIsometryEquiv_unitInterval,
      finrank_piecewiseCopyMeas, hV_dim]
  · change (preAnnihilator (piecewiseCopyDual hN V)).relativeProjectionConstant =
      ENNReal.ofReal Λ
    rw [relativeProjectionConstant_preAnnihilator_piecewiseCopyDual hN V, hV_lam,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 1; dsimp [r]; ring
  · exact not_exists_isMinimalProjection_preAnnihilator_piecewiseCopyDual
      hN V hV_dup (by rw [hV_dim]; omega)

/-- **Corollary 5.5:** for every `Λ > 2`, there exists a closed
finite-codimensional subspace `Y` of the real space `C([0, 1], ℝ)` such that
`λ(Y, C([0, 1])) = Λ` and the infimum defining `λ(Y, C([0, 1]))` is not attained. -/
theorem exists_finiteCodim_nonAttaining_of_two_lt {Λ : ℝ} (hΛ : 2 < Λ) :
    ∃ Y : Submodule ℝ C(unitInterval, ℝ),
      IsClosed (Y : Set C(unitInterval, ℝ)) ∧
      FiniteDimensional ℝ (C(unitInterval, ℝ) ⧸ Y) ∧
      Y.relativeProjectionConstant = ENNReal.ofReal Λ ∧
      ¬ ∃ P : C(unitInterval, ℝ) →L[ℝ] Y, isMinimalProjection Y P := by
  have hev := (Filter.tendsto_atTop.mp tendsto_rademacherAbsSumExpectation_atTop (Λ - 1)).and
    (Filter.eventually_ge_atTop (1 : ℕ))
  obtain ⟨k, hk_ge, hk1⟩ := hev.exists
  let n : ℕ := 2 * (k + 1)
  have hn_even : Even n := ⟨k + 1, by dsimp [n]; ring⟩
  have hn4 : 4 ≤ n := by dsimp [n]; omega
  obtain ⟨Y, hY_closed, hY_codim, hY_lam, hY_no⟩ :=
    exists_even_codim_nonAttaining_continuousMap_unitInterval hn_even hn4 hΛ (by linarith)
  have hfd : FiniteDimensional ℝ (C(unitInterval, ℝ) ⧸ Y) :=
    Module.finite_of_finrank_pos (by omega)
  exact ⟨Y, hY_closed, hfd, hY_lam, hY_no⟩

/-- **Corollary 5.6 and Theorem 1.2:**
for every `Λ ∈ [2, ∞)`, there exists a closed finite-codimensional subspace `Y` of the real space
`C([0, 1], ℝ)` such that `λ(Y, C([0, 1])) = Λ` and the infimum defining `λ(Y, C([0, 1]))` is not
attained. -/
theorem exists_finiteCodim_nonAttaining {Λ : ℝ} (hΛ : 2 ≤ Λ) :
    ∃ Y : Submodule ℝ C(unitInterval, ℝ),
      IsClosed (Y : Set C(unitInterval, ℝ)) ∧
      FiniteDimensional ℝ (C(unitInterval, ℝ) ⧸ Y) ∧
      Y.relativeProjectionConstant = ENNReal.ofReal Λ ∧
      ¬ ∃ P : C(unitInterval, ℝ) →L[ℝ] Y, isMinimalProjection Y P := by
  rcases eq_or_lt_of_le hΛ with rfl | hgt
  · let Y : Submodule ℝ C(unitInterval, ℝ) :=
      LinearMap.ker (diracSeriesFunctional ℝ).toLinearMap
    have hY_closed : IsClosed (Y : Set C(unitInterval, ℝ)) :=
      isClosed_eq (diracSeriesFunctional ℝ).continuous continuous_const
    have hY_codim : Module.finrank ℝ (C(unitInterval, ℝ) ⧸ Y) = 1 :=
      finrank_quotient_ker_diracSeriesFunctional ℝ
    have hfd : FiniteDimensional ℝ (C(unitInterval, ℝ) ⧸ Y) :=
      Module.finite_of_finrank_pos (by omega)
    refine ⟨Y, hY_closed, hfd, ?_, not_exists_isMinimalProjection_ker_diracSeriesFunctional ℝ⟩
    rw [relativeProjectionConstant_ker_diracSeriesFunctional ℝ]
    norm_num
  · exact exists_finiteCodim_nonAttaining_of_two_lt hgt

/-- **Theorem 1.1:** for a normed space `X` over `𝕜 ∈ {ℝ, ℂ}` with
the Daugavet property, a finite family `f : Fin n → StrongDual 𝕜 X`, `Y = ⋂ j, ker (f j)`, and
`W = span (range f)`, we have `λ(Y, X) = 1 + λ(W, X*)`, and `Y` admits a minimal projection from
`X` if and only if `W` admits a weak*-continuous minimal projection from `X*`. -/
theorem intro_daugavet_duality
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [HasDaugavetProperty 𝕜 X] {n : ℕ} (f : Fin n → StrongDual 𝕜 X) :
    (commonKer f).relativeProjectionConstant = 1 + (spanDual f).relativeProjectionConstant ∧
      ((∃ P : X →L[𝕜] commonKer f, isMinimalProjection (commonKer f) P) ↔
        (∃ Q : StrongDual 𝕜 X →L[𝕜] spanDual f, isWeakStarMinimalProjection (spanDual f) Q)) :=
  ⟨relativeProjectionConstant_commonKer f, exists_isMinimalProjection_commonKer_iff f⟩

end EvenCodimAndMain

end Papers.arxiv_2604_10771

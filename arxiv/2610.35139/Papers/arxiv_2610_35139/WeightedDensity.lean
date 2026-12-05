module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35139.MeanValue
public import Papers.arxiv_2610_35139.MomentBounds

/-!
# Weighted Density Criteria, Explicit Iterated-Logarithmic Weight, and Axiom A Witnesses

This module proves the general weighted covering-density theorem, its simplified two-series
corollary, the explicit iterated-logarithmic weight specialization together with its asymptotic
comparison against `1 + (log x)^{3 + ε} / x`, and the critical Axiom A (`ρ = 1`) corollaries
and concrete `ℤ` / `𝓞 K` witnesses over a Dedekind domain `D` with finite residue quotients.

## Main declarations

- **Prime inverse-square convergence**:
  `Papers.arxiv_2610_35139.HasMertensUpper.summable_inv_absNorm_sq`,
  `Papers.arxiv_2610_35139.primeInvSqSum`, `Papers.arxiv_2610_35139.primeInvSqSum_def`, and
  `Papers.arxiv_2610_35139.primeInvSqSum_nonneg`.
- **Stage Euler-product bound**: `Papers.arxiv_2610_35139.eulerProduct_bound_of_hasMertensUpper`.
- **General and simplified weighted density criteria**:
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_of_weighted_criterion` and
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_of_simple_criterion`.
- **Explicit iterated-logarithmic weight**: `Papers.arxiv_2610_35139.iterLog`,
  `Papers.arxiv_2610_35139.iterLog_def`, `Papers.arxiv_2610_35139.one_le_iterLog`,
  `Papers.arxiv_2610_35139.iterLog_pos`, `Papers.arxiv_2610_35139.iterLog_le_iterLog`,
  `Papers.arxiv_2610_35139.explicitWeightFun`, `Papers.arxiv_2610_35139.explicitWeightFun_def`,
  `Papers.arxiv_2610_35139.explicitWeightFun_pos`,
  `Papers.arxiv_2610_35139.explicitWeightFun_nonneg`,
  `Papers.arxiv_2610_35139.tendsto_explicitWeightFun_atTop`,
  `Papers.arxiv_2610_35139.summable_explicitWeightFun_div_absNorm`,
  `Papers.arxiv_2610_35139.summable_log_cube_div_explicitWeightFun`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_explicitWeight`,
  `Papers.arxiv_2610_35139.explicitWeightFun_isLittleO_log_rpow_div`,
  `Papers.arxiv_2610_35139.eventually_explicitWeightFun_lt`,
  `Papers.arxiv_2610_35139.eventually_explicitWeightFun_lt_nat`, and
  `Papers.arxiv_2610_35139.eventually_explicitWeightFun_lt_prime`.
- **Critical Axiom A and concrete witnesses**:
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_of_isAxiomA_one`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_explicitWeight_of_isAxiomA_one`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_explicitWeight_int`, and
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_explicitWeight_ringOfIntegers`.

## Source correspondence

- `arXiv:2610.35139`:
  - Section 1 (`\label{thm:mainWeighted}`, `\eqref{eq:mainDensity}`, `\eqref{eq:explicitWeight}`):
    `periodicDensity_uncoveredSet_ge_of_weighted_criterion`, `iterLog`, `explicitWeightFun`,
    `periodicDensity_uncoveredSet_ge_explicitWeight`, `explicitWeightFun_isLittleO_log_rpow_div`,
    `eventually_explicitWeightFun_lt_prime`.
  - Section 4 (`\label{lem:eulerProduct}`, `\eqref{eq:eulerProductBound}`,
    `\eqref{eq:primeSquareSum}`):
    `HasMertensUpper.summable_inv_absNorm_sq`, `primeInvSqSum`,
    `eulerProduct_bound_of_hasMertensUpper`,
    `periodicDensity_uncoveredSet_ge_of_weighted_criterion`,
    `periodicDensity_uncoveredSet_ge_of_simple_criterion`,
    `periodicDensity_uncoveredSet_ge_explicitWeight`.
  - Section 5.1 (`\label{cor:AxiomACritical}` and number-field / integer specialization):
    `periodicDensity_uncoveredSet_ge_of_isAxiomA_one`,
    `periodicDensity_uncoveredSet_ge_explicitWeight_of_isAxiomA_one`,
    `periodicDensity_uncoveredSet_ge_explicitWeight_int`,
    `periodicDensity_uncoveredSet_ge_explicitWeight_ringOfIntegers`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35139

open IsDedekindDomain PaperLib.IsDedekindDomain

open Asymptotics Filter
open scoped nonZeroDivisors NumberField Topology

section PrimeInvSqDef

variable (D : Type*) [CommRing D] [IsDedekindDomain D]

/-- The sum `∑' P, (N(P) ^ 2)⁻¹` of inverse squares of prime-ideal norms over `D`. -/
noncomputable def primeInvSqSum : ℝ :=
  ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹

/-- Definitional equality for `Papers.arxiv_2610_35139.primeInvSqSum`. -/
theorem primeInvSqSum_def :
    primeInvSqSum D = ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ :=
  rfl

/-- `primeInvSqSum D` is nonnegative. -/
theorem primeInvSqSum_nonneg : 0 ≤ primeInvSqSum D := by
  rw [primeInvSqSum_def]
  exact tsum_nonneg fun _ ↦ by positivity

end PrimeInvSqDef

section PrimeInvSq

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private lemma sum_primesLE_two_pow_inv_sq_le (C_D : ℝ)
    (hC_D : ∀ x : ℝ, 2 ≤ x →
      ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ P ∈ primesLE D ((2 : ℝ) ^ M), ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ ≤
      ∑ P ∈ primesLE D 2, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ +
        ∑ m ∈ Finset.Ico 1 M, (2 : ℝ)⁻¹ ^ m * ((m + 1 : ℝ) + max C_D 0) := by
  classical
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    rw [← Finset.sum_sdiff (primesLE_mono D hpow_le)]
    have hshell :
        ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
          ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ ≤
          (2 : ℝ)⁻¹ ^ m * ((m + 1 : ℝ) + max C_D 0) := by
      have hterm : ∀ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
          ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ ≤
            (2 : ℝ)⁻¹ ^ m * (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := fun P hP ↦ by
        simp only [Finset.mem_sdiff, mem_primesLE, not_le] at hP
        have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by linarith [two_le_absNorm_asIdeal_real P]
        have hinv : (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ m := by
          rw [inv_pow]
          exact inv_anti₀ (by positivity) hP.2.le
        rw [sq, mul_inv]
        exact mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hpos.le)
      have hsub_sum :
          ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤
            ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)), (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
      have hsum_le :
          ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
            ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ ≤
            (2 : ℝ)⁻¹ ^ m *
              ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)), (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
        calc ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
              ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹
            ≤ ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
                (2 : ℝ)⁻¹ ^ m * (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := Finset.sum_le_sum hterm
          _ = (2 : ℝ)⁻¹ ^ m * ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)) \ primesLE D ((2 : ℝ) ^ m),
                (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 : ℝ)⁻¹ ^ m *
                ∑ P ∈ primesLE D ((2 : ℝ) ^ (m + 1)), (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 m)
      have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (m + 1)) :=
        Real.log_pos (lt_of_lt_of_le one_lt_two h2le)
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
      have hlog_le : Real.log ((2 : ℝ) ^ (m + 1)) ≤ (m + 1 : ℝ) := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        exact mul_le_of_le_one_right (by positivity) hlog2
      have hloglog : Real.log (Real.log ((2 : ℝ) ^ (m + 1))) ≤ (m + 1 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hlog_pos]
      have hmert := hC_D ((2 : ℝ) ^ (m + 1)) h2le
      have hcd : C_D ≤ max C_D 0 := le_max_left _ _
      exact hsum_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rw [Finset.sum_Ico_succ_top hm]
    linarith

/-- Under `HasMertensUpper D`, the prime inverse-square series `∑' P, N(P)⁻¹ ^ 2` converges. -/
theorem HasMertensUpper.summable_inv_absNorm_sq (hM : HasMertensUpper D) :
    Summable fun P : HeightOneSpectrum D ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C_D, hC_D⟩ := hM.exists_bound_ge_two
  let g : ℕ → ℝ := fun m ↦ (2 : ℝ)⁻¹ ^ m * ((m + 1 : ℝ) + max C_D 0)
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦
    mul_nonneg (by positivity) (add_nonneg (by positivity) (le_max_right _ _))
  have hg_sum : Summable g := by
    have h1 : Summable fun m : ℕ ↦ (m : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)).summable
    have h2 : Summable fun m : ℕ ↦ (1 + max C_D 0) * (2 : ℝ)⁻¹ ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact (h1.add h2).congr fun m ↦ by dsimp only [g]; ring
  refine summable_of_sum_le
    (c := ∑ P ∈ primesLE D 2, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ + ∑' m : ℕ, g m)
    (fun _ ↦ by positivity) fun u ↦ ?_
  let M : ℕ := max 1 (u.sup fun P ↦ Ideal.absNorm P.asIdeal)
  have hu_sub : u ⊆ primesLE D ((2 : ℝ) ^ M) := fun P hP ↦ by
    rw [mem_primesLE]
    have hlt : Ideal.absNorm P.asIdeal < 2 ^ M :=
      ((Finset.le_sup (f := fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) hP).trans
        (le_max_right _ _)).trans_lt Nat.lt_two_pow_self
    exact_mod_cast hlt.le
  have hsum_u : ∑ P ∈ u, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ ≤
      ∑ P ∈ primesLE D ((2 : ℝ) ^ M), ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun _ _ _ ↦ by positivity
  have hdyad := sum_primesLE_two_pow_inv_sq_le C_D hC_D (M := M) (le_max_left 1 _)
  have htail := hg_sum.sum_le_tsum (Finset.Ico 1 M) fun m _ ↦ hg_nn m
  exact hsum_u.trans (hdyad.trans (add_le_add le_rfl htail))

end PrimeInvSq

section EulerProductBound

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private lemma euler_term_bound_aux {q a θ : ℝ} (hq : 2 ≤ q) (ha0 : 0 ≤ a)
    (hθ : θ = 0 ∨ ((1 - θ)⁻¹ = 1 + a ∧ a ≤ 1)) :
    0 ≤ (3 * q - 1) / ((1 - θ) * (q - 1) ^ 2) ∧
      (3 * q - 1) / ((1 - θ) * (q - 1) ^ 2) ≤ 3 / q + 3 * a / q + 40 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hb_id : (3 * q - 1) / (q - 1) ^ 2 - 3 / q = (5 * q - 3) / (q * (q - 1) ^ 2) := by
    field_simp [hq0.ne', hq1.ne']
    ring
  have hb_nn : 0 ≤ (3 * q - 1) / (q - 1) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hb_diff : (3 * q - 1) / (q - 1) ^ 2 - 3 / q ≤ 20 / q ^ 2 := by
    rw [hb_id]
    have hden : q * (q / 2) ^ 2 ≤ q * (q - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hq0.le
    calc (5 * q - 3) / (q * (q - 1) ^ 2)
        ≤ (5 * q) / (q * (q - 1) ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (5 * q) / (q * (q / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 20 / q ^ 2 := by field_simp [hq0.ne']; ring
  have hb_le : (3 * q - 1) / (q - 1) ^ 2 ≤ 3 / q + 20 / q ^ 2 := by linarith
  rcases hθ with rfl | ⟨hinv, ha1⟩
  · simp only [sub_zero, one_mul]
    have h3a : 0 ≤ 3 * a / q := by positivity
    have h20 : 20 / q ^ 2 ≤ 40 / q ^ 2 := by gcongr; norm_num
    exact ⟨hb_nn, by linarith⟩
  · have hrew : (3 * q - 1) / ((1 - θ) * (q - 1) ^ 2) =
        (1 + a) * ((3 * q - 1) / (q - 1) ^ 2) := by
      rw [mul_comm (1 - θ), ← div_div, div_eq_mul_inv (b := 1 - θ), hinv, mul_comm]
    rw [hrew]
    refine ⟨mul_nonneg (by linarith) hb_nn, ?_⟩
    have h1a2 : 1 + a ≤ 2 := by linarith
    calc (1 + a) * ((3 * q - 1) / (q - 1) ^ 2)
        ≤ (1 + a) * (3 / q + 20 / q ^ 2) := mul_le_mul_of_nonneg_left hb_le (by linarith)
      _ = 3 / q + 3 * a / q + (1 + a) * (20 / q ^ 2) := by ring
      _ ≤ 3 / q + 3 * a / q + 2 * (20 / q ^ 2) := by gcongr
      _ = 3 / q + 3 * a / q + 40 / q ^ 2 := by ring

/-- Euler-product bound for the second-moment distortion factor: under
`HasMertensUpper D`, there is a constant `C₀ > 0` depending only on `D` such that for any
nonnegative `a` on `[2, ∞)` and any stage family `(I, θ)` satisfying `θ_j = 0` or
`(1 - θ_j)⁻¹ = 1 + a(q_j)` with `a(q_j) ≤ 1` for all `j < i`,
`∏_{j < i} (1 + (3 q_j - 1) / ((1 - θ_j)(q_j - 1)^2)) ≤ C₀ · (log q_i)^3 · exp(3 A_a(q_i))`. -/
theorem eulerProduct_bound_of_hasMertensUpper (hM : HasMertensUpper D) :
    ∃ C₀ > 0, ∀ (a : ℝ → ℝ), (∀ q ≥ (2 : ℝ), 0 ≤ a q) →
      ∀ {Λ : Type*} [Fintype Λ] (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
        (i : Fin (stageCount I)),
        (∀ j : Fin (stageCount I), j.1 < i.1 → θ j = 0 ∨
          ((1 - θ j)⁻¹ = 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ∧
            a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ 1)) →
        ∏ j : Fin (stageCount I) with j.1 < i.1,
          (1 + (3 * ((stagePrime I j).asIdeal.absNorm : ℝ) - 1) /
            ((1 - θ j) * (((stagePrime I j).asIdeal.absNorm : ℝ) - 1) ^ 2)) ≤
          C₀ * (Real.log (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)) ^ 3 *
            Real.exp (3 * primeWeightedSum D a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)) := by
  classical
  obtain ⟨C_D, hC_D⟩ := hM.exists_bound_ge_two
  have hsq_sum := hM.summable_inv_absNorm_sq
  refine ⟨Real.exp (3 * C_D + 40 * primeInvSqSum D), Real.exp_pos _,
    fun a ha Λ _ I θ i hθ ↦ ?_⟩
  let S : Finset (Fin (stageCount I)) := Finset.univ.filter fun j ↦ j.1 < i.1
  let u : Fin (stageCount I) → ℝ := fun j ↦
    (3 * ((stagePrime I j).asIdeal.absNorm : ℝ) - 1) /
      ((1 - θ j) * (((stagePrime I j).asIdeal.absNorm : ℝ) - 1) ^ 2)
  have hu : ∀ j ∈ S, 0 ≤ u j ∧
      u j ≤ 3 * (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)⁻¹ +
        3 * (a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
          (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) +
        40 * ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹ := fun j hj ↦ by
    have hq : (2 : ℝ) ≤ Ideal.absNorm (stagePrime I j).asIdeal :=
      two_le_absNorm_asIdeal_real (stagePrime I j)
    have haux := euler_term_bound_aux hq (ha _ hq) (hθ j (Finset.mem_filter.mp hj).2)
    refine ⟨haux.1, haux.2.trans_eq ?_⟩
    ring
  have hprod_le : ∏ j ∈ S, (1 + u j) ≤ Real.exp (∑ j ∈ S, u j) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j hj ↦ by linarith [(hu j hj).1])
      fun j _ ↦ by linarith [Real.add_one_le_exp (u j)]
  let q_i : ℝ := (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)
  have hqi2 : 2 ≤ q_i := two_le_absNorm_asIdeal_real (stagePrime I i)
  let P_S : Finset (HeightOneSpectrum D) := S.image (stagePrime I)
  have hP_sub : P_S ⊆ primesLE D q_i := fun P hP ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
    rw [mem_primesLE]
    dsimp only [q_i]
    exact_mod_cast stagePrime_monotone I (Finset.mem_filter.mp hj).2.le
  have hinj : Set.InjOn (stagePrime I) S := fun x _ y _ h ↦ stagePrime_injective I h
  have hsum1 : ∑ j ∈ S, (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)⁻¹ ≤
      Real.log (Real.log q_i) + C_D := by
    rw [← Finset.sum_image hinj (f := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity).trans
      (hC_D q_i hqi2)
  have hsum2 :
      ∑ j ∈ S, a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
        (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ primeWeightedSum D a q_i := by
    rw [primeWeightedSum_def, ← Finset.sum_image hinj
      (f := fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun P _ _ ↦
      div_nonneg (ha _ (two_le_absNorm_asIdeal_real P)) (Nat.cast_nonneg _)
  have hsum3 : ∑ j ∈ S, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹ ≤
      primeInvSqSum D := by
    rw [primeInvSqSum_def, ← Finset.sum_image hinj
      (f := fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹)]
    exact hsq_sum.sum_le_tsum P_S fun _ _ ↦ by positivity
  have hsum_u : ∑ j ∈ S, u j ≤ 3 * Real.log (Real.log q_i) + 3 * C_D +
      3 * primeWeightedSum D a q_i + 40 * primeInvSqSum D := by
    calc ∑ j ∈ S, u j
        ≤ ∑ j ∈ S, (3 * (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)⁻¹ +
            3 * (a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
              (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) +
            40 * ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun j hj ↦ (hu j hj).2
      _ = 3 * (∑ j ∈ S, (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)⁻¹) +
            3 * (∑ j ∈ S, a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
              (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) +
            40 * (∑ j ∈ S, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * (Real.log (Real.log q_i) + C_D) + 3 * primeWeightedSum D a q_i +
            40 * primeInvSqSum D := by gcongr
      _ = 3 * Real.log (Real.log q_i) + 3 * C_D + 3 * primeWeightedSum D a q_i +
            40 * primeInvSqSum D := by ring
  have hlog_qi_pos : 0 < Real.log q_i := Real.log_pos (by linarith)
  have hexp_log : Real.exp (3 * Real.log (Real.log q_i)) = (Real.log q_i) ^ 3 := by
    rw [show (3 : ℝ) * Real.log (Real.log q_i) = Real.log ((Real.log q_i) ^ 3) by
        rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hlog_qi_pos 3)]
  calc ∏ j ∈ S, (1 + u j)
      ≤ Real.exp (∑ j ∈ S, u j) := hprod_le
    _ ≤ Real.exp ((3 * C_D + 40 * primeInvSqSum D) + 3 * Real.log (Real.log q_i) +
          3 * primeWeightedSum D a q_i) := Real.exp_le_exp.mpr (by linarith [hsum_u])
    _ = Real.exp (3 * C_D + 40 * primeInvSqSum D) * (Real.log q_i) ^ 3 *
          Real.exp (3 * primeWeightedSum D a q_i) := by
        rw [Real.exp_add, Real.exp_add, hexp_log]

end EulerProductBound

section StageFactorHelpers

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

private lemma dvd_stageModulus_index_lt {Λ : Type*} [Fintype Λ] (I : Λ → (Ideal D)⁰)
    (k : ℕ) (j : Fin (stageCount I))
    (hdvd : (stagePrime I j).asIdeal ∣ (stageModulus I k : Ideal D)) :
    j.1 < k := by
  rw [coe_stageModulus] at hdvd
  obtain ⟨j', hj', hpj'⟩ := (stagePrime I j).prime.exists_mem_finset_dvd hdvd
  have heq := stagePrime_injective I (HeightOneSpectrum.ext
    ((stagePrime I j').isMaximal.eq_of_le (stagePrime I j).isPrime.ne_top
      (Ideal.dvd_iff_le.mp ((stagePrime I j).prime.dvd_of_dvd_pow hpj'))).symm)
  rw [heq]
  exact (Finset.mem_filter.mp hj').2

private lemma distortNu_stagePrefix_eq_one {Λ : Type*} [Fintype Λ] (I : Λ → (Ideal D)⁰)
    {Y : ℝ} {θ : Fin (stageCount I) → ℝ}
    (hθ0 : ∀ j : Fin (stageCount I), (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y → θ j = 0)
    {i : Fin (stageCount I)} (hi : (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y)
    {l : Λ} (hl : l ∈ stageIndices I i) :
    distortNu I θ (stagePrefix I i (I l) : Ideal D) = 1 := by
  classical
  rw [distortNu_def]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hQ : (stagePrime I j).asIdeal ∣ (stageModulus I i.1 : Ideal D) :=
    dvd_trans (Finset.mem_filter.mp hj).2
      (stagePrefix_dvd_stageModulus I i ((mem_stageIndices_iff I i l).mp hl).1)
  have hji : j ≤ i := (dvd_stageModulus_index_lt I i.1 j hQ).le
  rw [hθ0 j (le_trans (by exact_mod_cast stagePrime_monotone I hji) hi), sub_zero, inv_one]

private lemma stageIndices_smooth_of_le {Λ : Type*} [Fintype Λ] (I : Λ → (Ideal D)⁰)
    {Y : ℝ} {i : Fin (stageCount I)} (hi : (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y)
    {l : Λ} (hl : l ∈ stageIndices I i) :
    ∀ P ∈ idealPrimeFactors (I l), (Ideal.absNorm P.asIdeal : ℝ) ≤ Y := by
  intro P hP
  have hP_dvd : P.asIdeal ∣ (stageModulus I (i.1 + 1) : Ideal D) :=
    dvd_trans (mem_idealPrimeFactors_iff.mp hP) ((mem_stageIndices_iff I i l).mp hl).1
  rw [coe_stageModulus] at hP_dvd
  obtain ⟨j, hj, hpj⟩ := P.prime.exists_mem_finset_dvd hP_dvd
  have hPj : P = stagePrime I j := HeightOneSpectrum.ext
    ((stagePrime I j).isMaximal.eq_of_le P.isPrime.ne_top
      (Ideal.dvd_iff_le.mp (P.prime.dvd_of_dvd_pow hpj))).symm
  have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
  rw [hPj]
  exact le_trans (by exact_mod_cast stagePrime_monotone I hji) hi

end StageFactorHelpers

section WeightedDensityTheorem

private abbrev SmoothIdeal (D : Type*) [CommRing D] [IsDedekindDomain D] (Y : ℝ) :=
  {J : (Ideal D)⁰ // ∀ P ∈ idealPrimeFactors J, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y}

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private lemma exists_finset_sum_compl_le {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hf_nn : ∀ x, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : Finset ι, ∀ t : Finset ι, Disjoint t s₀ → ∑ x ∈ t, f x ≤ δ := by
  classical
  have hev := hf.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' x, f x) hδ))
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hev
  have hs₀_lt : ∑' x, f x - δ < ∑ x ∈ s₀, f x := hs₀ s₀ le_rfl
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsum_le : ∑ x ∈ t, f x + ∑ x ∈ s₀, f x ≤ ∑' x, f x := by
    rw [← Finset.sum_union ht]
    exact hf.sum_le_tsum (t ∪ s₀) fun x _ ↦ hf_nn x
  linarith

private lemma summable_inv_prod_prime_pow (S : Finset (HeightOneSpectrum D)) :
    Summable fun e : S → ℕ ↦ (∏ P : S, (Ideal.absNorm P.1.asIdeal : ℝ) ^ e P)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Summable.of_finite
  | @insert P s hPs ih =>
    let φ : (↥(insert P s) → ℕ) → ℕ × (↥s → ℕ) := fun e ↦
      (e ⟨P, Finset.mem_insert_self P s⟩, fun Q ↦ e ⟨Q.1, Finset.mem_insert_of_mem Q.2⟩)
    have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ funext fun Q ↦ by
      rcases Finset.mem_insert.mp Q.2 with hQP | hQs
      · have hQ : Q = ⟨P, Finset.mem_insert_self P s⟩ := Subtype.ext hQP
        rw [hQ]
        exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨Q.1, hQs⟩
    have hprod_eq : ∀ e : ↥(insert P s) → ℕ,
        (∏ Q : ↥(insert P s), (Ideal.absNorm Q.1.asIdeal : ℝ) ^ e Q)⁻¹ =
          ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ (φ e).1 *
            (∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ (φ e).2 Q)⁻¹ := fun e ↦ by
      let e_ext : HeightOneSpectrum D → ℕ := fun Q ↦
        if h : Q ∈ insert P s then e ⟨Q, h⟩ else 0
      have h1 : ∏ Q : ↥(insert P s), (Ideal.absNorm Q.1.asIdeal : ℝ) ^ e Q =
          ∏ Q ∈ insert P s, (Ideal.absNorm Q.asIdeal : ℝ) ^ e_ext Q := by
        rw [← Finset.prod_coe_sort (insert P s)]
        refine Fintype.prod_congr _ _ fun Q ↦ ?_
        simp only [e_ext, dite_eq_left Q.2]
      have h2 : ∏ Q ∈ s, (Ideal.absNorm Q.asIdeal : ℝ) ^ e_ext Q =
          ∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ (φ e).2 Q := by
        rw [← Finset.prod_coe_sort s]
        refine Fintype.prod_congr _ _ fun Q ↦ ?_
        simp only [e_ext, φ, dite_eq_left (Finset.mem_insert_of_mem Q.2)]
      have hP_eq : (Ideal.absNorm P.asIdeal : ℝ) ^ e_ext P =
          (Ideal.absNorm P.asIdeal : ℝ) ^ (φ e).1 := by
        simp only [e_ext, φ, dite_eq_left (Finset.mem_insert_self P s)]
      rw [h1, Finset.prod_insert hPs, hP_eq, h2, mul_inv, inv_pow]
    have hP_lt : (Ideal.absNorm P.asIdeal : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (lt_of_lt_of_le one_lt_two (two_le_absNorm_asIdeal_real P))
    have hgeom : Summable fun k : ℕ ↦ ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ k :=
      summable_geometric_of_lt_one (by positivity) hP_lt
    have hprod_sum : Summable fun p : ℕ × (↥s → ℕ) ↦
        ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ p.1 *
          (∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ p.2 Q)⁻¹ := by
      have hnn : (0 : ℕ × (↥s → ℕ) → ℝ) ≤ fun p ↦
          ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ p.1 *
            (∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ p.2 Q)⁻¹ :=
        fun p ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
          (inv_nonneg.mpr (Finset.prod_nonneg fun Q _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
      refine (summable_prod_of_nonneg hnn).mpr
        ⟨fun k ↦ ih.mul_left (((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ k), ?_⟩
      simp_rw [tsum_mul_left]
      exact hgeom.mul_right _
    exact (hprod_sum.comp_injective hφ_inj).congr fun e ↦ (hprod_eq e).symm

private lemma summable_inv_absNorm_smooth (Y : ℝ) :
    Summable fun J : SmoothIdeal D Y ↦ (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹ := by
  classical
  let toExp : SmoothIdeal D Y → (↥(primesLE D Y) → ℕ) :=
    fun J P ↦ Multiset.count P.1.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D))
  have hprod_eq : ∀ J : SmoothIdeal D Y,
      ∏ P : ↥(primesLE D Y), P.1.asIdeal ^ toExp J P = (J.1 : Ideal D) := fun J ↦ by
    have hJ0 : (J.1 : Ideal D) ≠ ⊥ := by
      simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero J.1.2
    let m := UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D)
    let S_im := (primesLE D Y).image HeightOneSpectrum.asIdeal
    have hsub : m.toFinset ⊆ S_im := fun p hp ↦ by
      have hm := Multiset.mem_toFinset.mp hp
      have hpi := (Ideal.mem_normalizedFactors_iff hJ0).mp hm
      have hp0 : p ≠ ⊥ := by
        simpa only [Submodule.zero_eq_bot] using
          UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm
      let P₀ : HeightOneSpectrum D := ⟨p, hpi.1, hp0⟩
      exact Finset.mem_image.mpr ⟨P₀, (mem_primesLE).mpr
        (J.2 P₀ ((mem_idealPrimeFactors_iff).mpr (Ideal.dvd_iff_le.mpr hpi.2))), rfl⟩
    have h1 := (Finset.prod_multiset_count_of_subset m S_im hsub).symm.trans
      (Ideal.prod_normalizedFactors_eq_self hJ0)
    have h2 : ∏ p ∈ S_im, p ^ Multiset.count p m =
        ∏ P : ↥(primesLE D Y), P.1.asIdeal ^ toExp J P := by
      rw [Finset.prod_image (f := fun p ↦ p ^ Multiset.count p m)
          (fun _ _ _ _ h ↦ HeightOneSpectrum.asIdeal_injective h),
        ← Finset.prod_coe_sort (primesLE D Y)]
    exact h2.symm.trans h1
  have hinj : Function.Injective toExp := fun J₁ J₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext; rw [← hprod_eq J₁, ← hprod_eq J₂, h]
  have hnorm_eq : ∀ J : SmoothIdeal D Y,
      (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹ =
        (∏ P : ↥(primesLE D Y), (Ideal.absNorm P.1.asIdeal : ℝ) ^ toExp J P)⁻¹ := fun J ↦ by
    have hn : Ideal.absNorm (J.1 : Ideal D) =
        ∏ P : ↥(primesLE D Y), Ideal.absNorm P.1.asIdeal ^ toExp J P := by
      calc Ideal.absNorm (J.1 : Ideal D)
          = Ideal.absNorm (∏ P : ↥(primesLE D Y), P.1.asIdeal ^ toExp J P) := by rw [hprod_eq J]
        _ = ∏ P : ↥(primesLE D Y), Ideal.absNorm (P.1.asIdeal ^ toExp J P) := map_prod _ _ _
        _ = ∏ P : ↥(primesLE D Y), Ideal.absNorm P.1.asIdeal ^ toExp J P :=
            Finset.prod_congr rfl fun P _ ↦ map_pow _ _ _
    rw [hn, Nat.cast_prod]
    simp_rw [Nat.cast_pow]
  simp_rw [hnorm_eq]
  exact (summable_inv_prod_prime_pow (primesLE D Y)).comp_injective hinj

private lemma exists_finset_smooth_tail_le (Y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ (2 : ℝ), ∀ (U : Finset (Ideal D)⁰),
      (∀ J ∈ U, ∀ P ∈ idealPrimeFactors J, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y) →
      (∀ J ∈ U, M ≤ (Ideal.absNorm (J : Ideal D) : ℝ)) →
      ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ ≤ δ := by
  classical
  obtain ⟨G₀, hG₀_tail⟩ := exists_finset_sum_compl_le (summable_inv_absNorm_smooth (D := D) Y)
    (fun _ ↦ by positivity) hδ
  let M : ℝ := max 2 ((G₀.sup fun J ↦ Ideal.absNorm (J.1 : Ideal D) : ℕ) + 1 : ℝ)
  refine ⟨M, le_max_left _ _, fun U hU_smooth hU_ge ↦ ?_⟩
  let V : Finset (SmoothIdeal D Y) :=
    Finset.univ.image fun J : ↥U ↦ (⟨J.1, hU_smooth J.1 J.2⟩ : SmoothIdeal D Y)
  have hV_disj : Disjoint V G₀ := Finset.disjoint_left.mpr fun J hJV hJG ↦ by
    obtain ⟨J₀, _, rfl⟩ := Finset.mem_image.mp hJV
    have hnat : Ideal.absNorm (J₀.1 : Ideal D) <
        (G₀.sup fun J ↦ Ideal.absNorm (J.1 : Ideal D)) + 1 :=
      Nat.lt_succ_of_le
        (Finset.le_sup (f := fun J : SmoothIdeal D Y ↦ Ideal.absNorm (J.1 : Ideal D)) hJG)
    have hlt : (Ideal.absNorm (J₀.1 : Ideal D) : ℝ) < M :=
      (by exact_mod_cast hnat : (Ideal.absNorm (J₀.1 : Ideal D) : ℝ) <
        ((G₀.sup fun J ↦ Ideal.absNorm (J.1 : Ideal D) : ℕ) : ℝ) + 1).trans_le
        (le_max_right _ _)
    have hge := hU_ge J₀.1 J₀.2
    linarith
  have hU_eq_V : ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ =
      ∑ J ∈ V, (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹ := by
    rw [← Finset.sum_attach U (fun J ↦ (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹),
      ← Finset.univ_eq_attach]
    refine (Finset.sum_image (f := fun J : SmoothIdeal D Y ↦ (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹)
      (g := fun J : ↥U ↦ (⟨J.1, hU_smooth J.1 J.2⟩ : SmoothIdeal D Y)) ?_).symm
    intro x _ y _ h
    exact Subtype.ext (congrArg (Subtype.val : SmoothIdeal D Y → (Ideal D)⁰) h)
  rw [hU_eq_V]
  exact hG₀_tail V hV_disj

private lemma small_prime_beta_sum_le {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {Y : ℝ} {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (hθ0 : ∀ j : Fin (stageCount I), (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y → θ j = 0)
    {s : ℕ} (hmult : coveringMultiplicity I ≤ s)
    {M : ℝ} (hM : ∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ))
    {δ : ℝ}
    (hU_tail : ∀ U : Finset (Ideal D)⁰,
      (∀ J ∈ U, ∀ P ∈ idealPrimeFactors J, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y) →
      (∀ J ∈ U, M ≤ (Ideal.absNorm (J : Ideal D) : ℝ)) →
      ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ ≤ δ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (stageCount I) ↦
        (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y),
      stageBeta a₀ I θ i ≤ (s : ℝ) * δ := by
  classical
  let S_sm := Finset.univ.filter fun i : Fin (stageCount I) ↦
    (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y
  have hstage : ∀ i ∈ S_sm, stageBeta a₀ I θ i ≤
      ∑ l ∈ stageIndices I i, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ := fun i hi ↦ by
    have hqi : (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y := (Finset.mem_filter.mp hi).2
    rw [stageBeta_def, ite_eq_left (hθ0 i hqi)]
    refine (stageMoment1_le_sharp a₀ I hθ i).trans (Finset.sum_le_sum fun l hl ↦ ?_)
    rw [distortNu_stagePrefix_eq_one I hθ0 hqi hl, one_div,
      absNorm_eq_absNorm_stagePrefix_mul_of_mem_stageIndices I i hl, Nat.cast_mul, Nat.cast_pow]
    exact le_of_eq (by ring)
  let B : Finset Λ := S_sm.biUnion (stageIndices I)
  have hdisj : (S_sm : Set (Fin (stageCount I))).PairwiseDisjoint (stageIndices I) :=
    fun _ _ _ _ h ↦ stageIndices_disjoint I h
  have hsum_B : ∑ i ∈ S_sm, stageBeta a₀ I θ i ≤
      ∑ l ∈ B, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ :=
    (Finset.sum_le_sum hstage).trans_eq (Finset.sum_biUnion hdisj).symm
  let U : Finset (Ideal D)⁰ := B.image I
  have hfib : ∑ l ∈ B, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ ≤
      (s : ℝ) * ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := B) (t := U) (g := I)
        (fun l hl ↦ Finset.mem_image_of_mem I hl), Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    have hcongr : ∑ l ∈ B with I l = J, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ =
        ∑ _l ∈ B.filter (fun l ↦ I l = J), (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        ((card_filter_le_coveringMultiplicity I J).trans hmult)
  have hU_smooth : ∀ J ∈ U, ∀ P ∈ idealPrimeFactors J,
      (Ideal.absNorm P.asIdeal : ℝ) ≤ Y := fun J hJ ↦ by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨i, hi, hli⟩ := Finset.mem_biUnion.mp hl
    exact stageIndices_smooth_of_le I (Finset.mem_filter.mp hi).2 hli
  have hU_ge : ∀ J ∈ U, M ≤ (Ideal.absNorm (J : Ideal D) : ℝ) := fun J hJ ↦ by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hM l
  calc ∑ i ∈ S_sm, stageBeta a₀ I θ i
      ≤ ∑ l ∈ B, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ := hsum_B
    _ ≤ (s : ℝ) * ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ := hfib
    _ ≤ (s : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (hU_tail U hU_smooth hU_ge) (Nat.cast_nonneg _)

private lemma large_prime_beta_sum_le {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x) {Y : ℝ} (ha_le1 : ∀ x, Y < x → a x ≤ 1)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (hθ_eq : ∀ j : Fin (stageCount I), ¬ (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y →
      θ j = a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
        (1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)))
    {s : ℕ} (hmult : coveringMultiplicity I ≤ s) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hEuler : ∀ (i : Fin (stageCount I)),
      ∏ j : Fin (stageCount I) with j.1 < i.1,
        (1 + (3 * ((stagePrime I j).asIdeal.absNorm : ℝ) - 1) /
          ((1 - θ j) * (((stagePrime I j).asIdeal.absNorm : ℝ) - 1) ^ 2)) ≤
        C₀ * (Real.log (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)) ^ 3 *
          Real.exp (3 * primeWeightedSum D a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)))
    {F₀ : Finset (HeightOneSpectrum D)} (hF₀ : ∀ P ∈ F₀, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y)
    {δ : ℝ}
    (hF₀_tail : ∀ t : Finset (HeightOneSpectrum D), Disjoint t F₀ →
      ∑ P ∈ t, (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)) ≤ δ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (stageCount I) ↦
        ¬ (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y),
      stageBeta a₀ I θ i ≤ (4 * (s : ℝ) ^ 2 * C₀) * δ := by
  classical
  let f : HeightOneSpectrum D → ℝ := fun P ↦
    (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
      Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
      ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ))
  let S_lg := Finset.univ.filter fun i : Fin (stageCount I) ↦
    ¬ (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y
  have hterm : ∀ i ∈ S_lg,
      stageBeta a₀ I θ i ≤ (4 * (s : ℝ) ^ 2 * C₀) * f (stagePrime I i) := fun i hi ↦ by
    have hnot : ¬ (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y :=
      (Finset.mem_filter.mp hi).2
    let q_i : ℝ := (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)
    have hqi2 : 2 ≤ q_i := two_le_absNorm_asIdeal_real (stagePrime I i)
    have ha_p : 0 < a q_i := ha_pos q_i hqi2
    have ha_1 : a q_i ≤ 1 := ha_le1 q_i (not_le.mp hnot)
    have hθ_val : θ i = a q_i / (1 + a q_i) := hθ_eq i hnot
    have hθ_pos : 0 < θ i := by rw [hθ_val]; positivity
    have hbeta_le : stageBeta a₀ I θ i ≤ stageMoment2 a₀ I θ i / (4 * θ i * (1 - θ i)) := by
      rw [stageBeta_def, ite_eq_right hθ_pos.ne']
      exact min_le_right _ _
    have hmom2 : stageMoment2 a₀ I θ i ≤
        ((s : ℝ) / (q_i - 1)) ^ 2 *
          (C₀ * (Real.log q_i) ^ 3 * Real.exp (3 * primeWeightedSum D a q_i)) :=
      (stageMoment2_le_prod a₀ I hmult hθ i).trans
        (mul_le_mul_of_nonneg_left (hEuler i) (sq_nonneg _))
    have hq_sq : ((s : ℝ) / (q_i - 1)) ^ 2 ≤ 4 * (s : ℝ) ^ 2 / q_i ^ 2 := by
      have hinv : (q_i - 1)⁻¹ ≤ 2 / q_i := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have hdiv : (s : ℝ) / (q_i - 1) ≤ 2 * (s : ℝ) / q_i :=
        calc (s : ℝ) / (q_i - 1) = (s : ℝ) * (q_i - 1)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (s : ℝ) * (2 / q_i) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
          _ = 2 * (s : ℝ) / q_i := by ring
      exact (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith)) hdiv 2).trans_eq
        (by ring)
    have hden_inv : (4 * θ i * (1 - θ i))⁻¹ ≤ (a q_i)⁻¹ := by
      have h4eq : 4 * θ i * (1 - θ i) = 4 * a q_i / (1 + a q_i) ^ 2 := by
        rw [hθ_val]; field_simp [show 1 + a q_i ≠ 0 by linarith]; ring
      rw [h4eq]
      refine inv_anti₀ ha_p ?_
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : (1 + a q_i) ^ 2 ≤ 4) ha_p.le).trans_eq
        (by ring)
    have hnum_nn : 0 ≤ C₀ * (Real.log q_i) ^ 3 * Real.exp (3 * primeWeightedSum D a q_i) := by
      have hlog_nn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ q_i)
      positivity
    have hden_nn : 0 ≤ (4 * θ i * (1 - θ i))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hθ_pos.le) (by linarith [(hθ i).2]))
    calc stageBeta a₀ I θ i
        ≤ stageMoment2 a₀ I θ i * (4 * θ i * (1 - θ i))⁻¹ := hbeta_le.trans_eq (div_eq_mul_inv _ _)
      _ ≤ (4 * (s : ℝ) ^ 2 / q_i ^ 2 *
            (C₀ * (Real.log q_i) ^ 3 * Real.exp (3 * primeWeightedSum D a q_i))) * (a q_i)⁻¹ :=
          mul_le_mul (hmom2.trans (mul_le_mul_of_nonneg_right hq_sq hnum_nn)) hden_inv hden_nn
            (by positivity)
      _ = (4 * (s : ℝ) ^ 2 * C₀) * f (stagePrime I i) := by dsimp only [f, q_i]; ring
  let T : Finset (HeightOneSpectrum D) := S_lg.image (stagePrime I)
  have hT_disj : Disjoint T F₀ := Finset.disjoint_left.mpr fun P hPT hPF ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hPT
    exact (Finset.mem_filter.mp hi).2 (hF₀ _ hPF)
  have hinj : Set.InjOn (stagePrime I) S_lg := fun x _ y _ h ↦ stagePrime_injective I h
  calc ∑ i ∈ S_lg, stageBeta a₀ I θ i
      ≤ ∑ i ∈ S_lg, (4 * (s : ℝ) ^ 2 * C₀) * f (stagePrime I i) := Finset.sum_le_sum hterm
    _ = (4 * (s : ℝ) ^ 2 * C₀) * ∑ P ∈ T, f P := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (4 * (s : ℝ) ^ 2 * C₀) * δ := mul_le_mul_of_nonneg_left (hF₀_tail T hT_disj) (by positivity)

/-- General weighted density criterion: assuming `HasMertensUpper D`, if
`a : ℝ → ℝ` is positive on `[2, ∞)`, `a(x) → 0` as `x → ∞`, and
`∑_p (log N(p))^3 · exp(3 A_a(N(p))) / (N(p)^2 a(N(p))) < ∞`, then for every fixed multiplicity
`s ≥ 1` there exists a modulus-norm threshold `M` such that every finite family `{a_λ + I_λ}` of
multiplicity at most `s` and all `N(I_λ) ≥ M` leaves an uncovered set of periodic density at least
`(1 / 2) * exp(-4 * ∑_λ μ_a(I_λ) / N(I_λ))`. -/
theorem periodicDensity_uncoveredSet_ge_of_weighted_criterion
    (hM : HasMertensUpper D) {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_crit : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)))
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
        periodicDensity D (uncoveredSet a₀ I) := by
  classical
  obtain ⟨C₀, hC₀, hEuler⟩ := eulerProduct_bound_of_hasMertensUpper hM
  have ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q := fun q hq ↦ (ha_pos q hq).le
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hK_pos : 0 < 4 * (s : ℝ) ^ 2 * C₀ := by positivity
  have hcrit_nn : ∀ P : HeightOneSpectrum D,
      0 ≤ (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)) := fun P ↦ by
    have ha_p := (ha_pos _ (two_le_absNorm_asIdeal_real P)).le
    have hlog_nn := Real.log_nonneg (by linarith [two_le_absNorm_asIdeal_real P] :
      (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
    positivity
  obtain ⟨F₀, hF₀_tail⟩ := exists_finset_sum_compl_le ha_crit hcrit_nn
    (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hK_pos)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (ha_tend.eventually (ge_mem_nhds zero_lt_one))
  let Y : ℝ := max Y₀ (F₀.sup fun P ↦ Ideal.absNorm P.asIdeal : ℕ)
  have ha_le1 : ∀ x : ℝ, Y < x → a x ≤ 1 := fun x hx ↦ hY₀ x ((le_max_left _ _).trans hx.le)
  have hF₀ : ∀ P ∈ F₀, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y := fun P hP ↦
    le_trans (by exact_mod_cast Finset.le_sup (f := fun P : HeightOneSpectrum D ↦
      Ideal.absNorm P.asIdeal) hP) (le_max_right _ _)
  obtain ⟨M, hM2, hU_tail⟩ := exists_finset_smooth_tail_le (D := D) Y
    (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hs_pos)
  refine ⟨M, fun {Λ} _ a₀ I hmult hI ↦ ?_⟩
  have hI_top : ∀ l : Λ, (I l : Ideal D) ≠ ⊤ := fun l htop ↦ by
    have h2 : (2 : ℝ) ≤ Ideal.absNorm (I l : Ideal D) := hM2.trans (hI l)
    rw [htop, Ideal.absNorm_top, Nat.cast_one] at h2
    linarith
  let θ : Fin (stageCount I) → ℝ := fun i ↦
    if (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y then 0
    else a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) /
      (1 + a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ))
  have hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2) := fun i ↦ by
    dsimp only [θ]; split_ifs with hle
    · norm_num
    · have ha_p := ha_pos _ (two_le_absNorm_asIdeal_real (stagePrime I i))
      have ha_1 := ha_le1 _ (not_le.mp hle)
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hθ0 : ∀ j, (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y → θ j = 0 := fun j hj ↦
    ite_eq_left hj
  have hθ_eq : ∀ j, ¬ (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y →
      θ j = a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
        (1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) := fun j hj ↦ ite_eq_right hj
  have hθ_euler : ∀ (i j : Fin (stageCount I)), j.1 < i.1 → θ j = 0 ∨
      ((1 - θ j)⁻¹ = 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ∧
        a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ 1) := fun _ j _ ↦ by
    by_cases hj : (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y
    · exact Or.inl (hθ0 j hj)
    · have ha_1 := ha_le1 _ (not_le.mp hj)
      have ha_p := ha_pos _ (two_le_absNorm_asIdeal_real (stagePrime I j))
      refine Or.inr ⟨?_, ha_1⟩
      rw [hθ_eq j hj]
      field_simp [show 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≠ 0 by linarith]; ring
  have hbeta_sm := small_prime_beta_sum_le a₀ I hθ hθ0 hmult hI hU_tail
  have hbeta_lg := large_prime_beta_sum_le a₀ I ha_pos ha_le1 hθ hθ_eq hmult hC₀
    (fun i ↦ hEuler a ha_nn I θ i (hθ_euler i)) hF₀ hF₀_tail
  have hbeta_le : totalBeta a₀ I θ ≤ 1 / 2 := by
    rw [totalBeta_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (stageCount I) ↦ (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y)]
    have hsm_val : (s : ℝ) * ((1 / 4 : ℝ) / (s : ℝ)) = 1 / 4 := by field_simp [hs_pos.ne']
    have hlg_val : (4 * (s : ℝ) ^ 2 * C₀) * ((1 / 4 : ℝ) / (4 * (s : ℝ) ^ 2 * C₀)) = 1 / 4 := by
      field_simp [hK_pos.ne']
    linarith [hbeta_sm, hbeta_lg]
  have hdist := periodicDensity_uncoveredSet_ge_of_totalBeta_le_half a₀ I hθ hI_top hbeta_le
  have hnu_le : ∀ l : Λ, distortNu I θ (I l : Ideal D) ≤ idealWeightOfFun D a (I l) := fun l ↦ by
    rw [distortNu_def, idealWeightOfFun_def, idealMultWeight_def]
    let S_l := @Finset.filter (Fin (stageCount I))
      (fun j ↦ (stagePrime I j).asIdeal ∣ (I l : Ideal D)) (Classical.decPred _) Finset.univ
    have hinv_le : ∀ j ∈ S_l,
        (1 - θ j)⁻¹ ≤ 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) := fun j _ ↦ by
      by_cases hj : (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ Y
      · rw [hθ0 j hj, sub_zero, inv_one]
        linarith [ha_pos _ (two_le_absNorm_asIdeal_real (stagePrime I j))]
      · have ha_p := ha_pos _ (two_le_absNorm_asIdeal_real (stagePrime I j))
        rw [hθ_eq j hj]
        exact le_of_eq (by
          field_simp [show 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≠ 0 by linarith]
          ring)
    have hprod_1 : ∏ j ∈ S_l, (1 - θ j)⁻¹ ≤
        ∏ j ∈ S_l, (1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (by linarith [(hθ j).2])) hinv_le
    have hinj : Set.InjOn (stagePrime I) S_l := fun x _ y _ h ↦ stagePrime_injective I h
    have hsub : S_l.image (stagePrime I) ⊆ idealPrimeFactors (I l) := fun P hP ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
      exact (mem_idealPrimeFactors_iff).mpr (Finset.mem_filter.mp hj).2
    calc ∏ j ∈ S_l, (1 - θ j)⁻¹
        ≤ ∏ j ∈ S_l, (1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) := hprod_1
      _ = ∏ P ∈ S_l.image (stagePrime I), (1 + a (Ideal.absNorm P.asIdeal : ℝ)) :=
          (Finset.prod_image (f := fun P : HeightOneSpectrum D ↦
            1 + a (Ideal.absNorm P.asIdeal : ℝ)) hinj).symm
      _ ≤ ∏ P ∈ idealPrimeFactors (I l), (1 + a (Ideal.absNorm P.asIdeal : ℝ)) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun P _ ↦ by linarith [ha_pos _ (two_le_absNorm_asIdeal_real P)])
            (fun P _ _ ↦ by linarith [ha_pos _ (two_le_absNorm_asIdeal_real P)])
  have hsum_le : ∑ l : Λ, distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ) ≤
      ∑ l : Λ, idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ) :=
    Finset.sum_le_sum fun l _ ↦ div_le_div_of_nonneg_right (hnu_le l) (Nat.cast_nonneg _)
  have hexp_le : (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum_le (by norm_num))) (by norm_num)
  exact hexp_le.trans hdist

/-- Simplified two-series criterion: assuming `HasMertensUpper D`, if `a` is
positive on `[2, ∞)`, `a(x) → 0`, and both `∑_p a(N(p)) / N(p)` and
`∑_p (log N(p))^3 / (N(p)^2 a(N(p)))` converge, then the weighted density bound holds. -/
theorem periodicDensity_uncoveredSet_ge_of_simple_criterion
    (hM : HasMertensUpper D) {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_sumA : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    (ha_sumB : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)))
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
        periodicDensity D (uncoveredSet a₀ I) := by
  let S_A : ℝ := ∑' P : HeightOneSpectrum D,
    a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)
  have ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q := fun q hq ↦ (ha_pos q hq).le
  have hcrit : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)) := by
    refine (ha_sumB.mul_left (Real.exp (3 * S_A))).of_nonneg_of_le (fun P ↦ ?_) (fun P ↦ ?_)
    · have ha_p := (ha_pos _ (two_le_absNorm_asIdeal_real P)).le
      have hlog_nn := Real.log_nonneg (by linarith [two_le_absNorm_asIdeal_real P] :
        (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
      positivity
    · have hexp_le : Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) ≤
          Real.exp (3 * S_A) :=
        Real.exp_le_exp.mpr (by gcongr; exact primeWeightedSum_le_tsum D ha_nn ha_sumA _)
      have ha_p := (ha_pos _ (two_le_absNorm_asIdeal_real P)).le
      have hlog_nn := Real.log_nonneg (by linarith [two_le_absNorm_asIdeal_real P] :
        (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
      calc (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
            Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
            ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ))
          ≤ (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 * Real.exp (3 * S_A) /
              ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)) := by gcongr
        _ = Real.exp (3 * S_A) * ((Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 /
              ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ))) := by ring
  exact periodicDensity_uncoveredSet_ge_of_weighted_criterion hM ha_pos ha_tend hcrit hs

end WeightedDensityTheorem

section ExplicitWeight

/-- The truncated iterated logarithm `ℓ_2(x) = max 1 (log (log x))`. -/
noncomputable def iterLog (x : ℝ) : ℝ :=
  max 1 (Real.log (Real.log x))

/-- Definitional equality for `Papers.arxiv_2610_35139.iterLog`. -/
theorem iterLog_def (x : ℝ) : iterLog x = max 1 (Real.log (Real.log x)) :=
  rfl

/-- `iterLog x` is always at least `1`. -/
theorem one_le_iterLog (x : ℝ) : 1 ≤ iterLog x :=
  le_max_left _ _

/-- `iterLog x` is strictly positive for every `x`. -/
theorem iterLog_pos (x : ℝ) : 0 < iterLog x :=
  zero_lt_one.trans_le (one_le_iterLog x)

/-- Monotonicity of `iterLog` on `[1, ∞)`. -/
theorem iterLog_le_iterLog {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : iterLog x ≤ iterLog y := by
  rw [iterLog_def, iterLog_def]
  rcases le_or_gt (Real.log x) 1 with hx1 | hx1
  · have hll : Real.log (Real.log x) ≤ 0 := by
      rcases le_or_gt (Real.log x) 0 with h0 | h0
      · rw [show Real.log x = 0 from le_antisymm h0 (Real.log_nonneg hx), Real.log_zero]
      · exact Real.log_nonpos h0.le hx1
    rw [max_eq_left (by linarith)]
    exact le_max_left _ _
  · exact max_le_max_left 1
      (Real.log_le_log (zero_lt_one.trans hx1) (Real.log_le_log (by linarith) hxy))

/-- The explicit prime-power excess weight `(log x)^3 · ℓ_2(x)^{1 + ε} / x`. -/
noncomputable def explicitWeightFun (ε x : ℝ) : ℝ :=
  (Real.log x) ^ 3 * iterLog x ^ (1 + ε) / x

/-- Definitional equality for `Papers.arxiv_2610_35139.explicitWeightFun`. -/
theorem explicitWeightFun_def (ε x : ℝ) :
    explicitWeightFun ε x = (Real.log x) ^ 3 * iterLog x ^ (1 + ε) / x :=
  rfl

/-- For every `ε : ℝ` and `x ≥ 2`, `explicitWeightFun ε x` is strictly positive. -/
theorem explicitWeightFun_pos (ε : ℝ) {x : ℝ} (hx : 2 ≤ x) : 0 < explicitWeightFun ε x := by
  rw [explicitWeightFun_def]
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hiter : 0 < iterLog x := iterLog_pos x
  positivity

/-- For every `ε : ℝ` and `x ≥ 1`, `explicitWeightFun ε x` is nonnegative. -/
theorem explicitWeightFun_nonneg (ε : ℝ) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ explicitWeightFun ε x := by
  rw [explicitWeightFun_def]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hiter : 0 ≤ iterLog x := (iterLog_pos x).le
  positivity

/-- For every `ε : ℝ`, `explicitWeightFun ε x → 0` as `x → ∞`. -/
theorem tendsto_explicitWeightFun_atTop (ε : ℝ) :
    Tendsto (explicitWeightFun ε) atTop (𝓝 0) := by
  let r : ℝ := max (1 + ε) 0
  have ho : (fun x : ℝ ↦ (Real.log x) ^ (3 + r)) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (3 + r) zero_lt_one
  have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (3 + r) / x) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero.congr fun x ↦ by rw [Real.rpow_one]
  refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦
    explicitWeightFun_nonneg ε hx) ?_ hlim
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hx)).mpr hx
  have hlog_pos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hiter_le : iterLog x ≤ Real.log x := by
    rw [iterLog_def]
    exact max_le hlog1 (by linarith [Real.log_le_sub_one_of_pos hlog_pos])
  have hrpow : iterLog x ^ (1 + ε) ≤ (Real.log x) ^ r :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_iterLog x) (le_max_left _ _)).trans
      (Real.rpow_le_rpow (iterLog_pos x).le hiter_le (le_max_right _ _))
  rw [explicitWeightFun_def]
  calc (Real.log x) ^ 3 * iterLog x ^ (1 + ε) / x
      ≤ (Real.log x) ^ 3 * (Real.log x) ^ r / x :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow (pow_nonneg hlog_pos.le 3))
          (lt_of_lt_of_le (Real.exp_pos 1) hx).le
    _ = (Real.log x) ^ (3 : ℝ) * (Real.log x) ^ r / x := by
        rw [← Real.rpow_natCast (Real.log x) 3, Nat.cast_ofNat]
    _ = (Real.log x) ^ (3 + r) / x := by rw [← Real.rpow_add hlog_pos]

private lemma sum_floor_log_fiber_le {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (u : Finset (HeightOneSpectrum D))
    (f : HeightOneSpectrum D → ℝ) {C : ℝ}
    (hC : ∀ x ≥ (2 : ℝ), (primeCount D x : ℝ) ≤ C * (x / Real.log x))
    (t : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ P ∈ u, ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t → f P ≤ B) :
    ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t), f P ≤
      C * (Real.exp ((t + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)) * B := by
  classical
  have hsub : u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t) ⊆
      primesLE D (Real.exp ((t + 1 : ℕ) : ℝ)) := fun P hP ↦ by
    rw [mem_primesLE]
    have ht : ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t := (Finset.mem_filter.mp hP).2
    have hlt : Real.log (Ideal.absNorm P.asIdeal : ℝ) < ((t + 1 : ℕ) : ℝ) := by
      rw [← ht, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact (Real.lt_exp_of_log_lt hlt).le
  have hcard : ((u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t)).card : ℝ) ≤
      C * (Real.exp ((t + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)) := by
    have h2 : (2 : ℝ) ≤ Real.exp ((t + 1 : ℕ) : ℝ) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by exact_mod_cast Nat.succ_pos t))
    have hpi := hC (Real.exp ((t + 1 : ℕ) : ℝ)) h2
    rw [Real.log_exp] at hpi
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
    rw [show C * (Real.exp ((t + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)) =
        C * (Real.exp ((t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) by rw [hcast]]
    have hle_card :
        (u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t)).card ≤
          primeCount D (Real.exp ((t + 1 : ℕ) : ℝ)) := by
      rw [primeCount_def]; exact Finset.card_le_card hsub
    exact (Nat.cast_le (α := ℝ).mpr hle_card).trans hpi
  calc ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t), f P
      ≤ ∑ _P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t), B :=
        Finset.sum_le_sum fun P hP ↦
          hf P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2
    _ = ((u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (Real.exp ((t + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)) * B :=
        mul_le_mul_of_nonneg_right hcard hB

private lemma summable_add_one_rpow_mul_exp_neg (s : ℝ) :
    Summable fun t : ℕ ↦ ((t : ℝ) + 1) ^ s * Real.exp (-(t : ℝ)) := by
  let k : ℕ := ⌈max s 0⌉₊
  have hsk : s ≤ (k : ℝ) := (le_max_left s 0).trans (Nat.le_ceil _)
  have hpow : Summable fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-1 * (n : ℝ)) :=
    Real.summable_pow_mul_exp_neg_nat_mul k one_pos
  have hshift : Summable fun t : ℕ ↦ ((t : ℝ) + 1) ^ k * Real.exp (-(t : ℝ)) := by
    rw [← summable_nat_add_iff 1] at hpow
    refine (hpow.mul_left (Real.exp 1)).congr fun t ↦ ?_
    push_cast
    calc Real.exp 1 * (((t : ℝ) + 1) ^ k * Real.exp (-1 * ((t : ℝ) + 1)))
        = ((t : ℝ) + 1) ^ k * (Real.exp 1 * Real.exp (-1 * ((t : ℝ) + 1))) := by ring
      _ = ((t : ℝ) + 1) ^ k * Real.exp (-(t : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun t ↦ ?_
  have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
  have hle : ((t : ℝ) + 1) ^ s ≤ ((t : ℝ) + 1) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le ht1 hsk).trans_eq (Real.rpow_natCast _ k)
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under `HasPrimeIdealUpper D`, `explicitWeightFun ε (N(p)) / N(p)` is summable over all
height-one prime ideals of `D`. -/
theorem summable_explicitWeightFun_div_absNorm (hP : HasPrimeIdealUpper D) (ε : ℝ) :
    Summable fun P : HeightOneSpectrum D ↦
      explicitWeightFun ε (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) := by
  classical
  obtain ⟨C, _, hC⟩ := hP.exists_bound_ge_two
  let r : ℝ := max (1 + ε) 0
  let g : ℕ → ℝ := fun t ↦ (C * Real.exp 1) * (((t : ℝ) + 1) ^ (2 + r) * Real.exp (-(t : ℝ)))
  have hg_sum : Summable g := (summable_add_one_rpow_mul_exp_neg (2 + r)).mul_left _
  refine summable_of_sum_le (c := ∑' t : ℕ, g t) (fun P ↦ div_nonneg
    (explicitWeightFun_nonneg ε (one_le_two.trans (two_le_absNorm_asIdeal_real P)))
    (Nat.cast_nonneg _)) fun u ↦ ?_
  let T : ℕ := u.sup fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊
  have hmaps : ∀ P ∈ u, ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ ∈ Finset.range (T + 1) :=
    fun P hP ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun P : HeightOneSpectrum D ↦
        ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊) hP))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ t ∈ Finset.range (T + 1),
      ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t),
        explicitWeightFun ε (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ≤
        g t := fun t _ ↦ by
    let B : ℝ := ((t : ℝ) + 1) ^ (3 + r) * Real.exp (-2 * (t : ℝ))
    have hle_B : ∀ P ∈ u, ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t →
        explicitWeightFun ε (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ≤ B :=
      fun P _ ht ↦ by
      let q : ℝ := (Ideal.absNorm P.asIdeal : ℝ)
      have hq2 := two_le_absNorm_asIdeal_real P
      have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
      have ht_le : (t : ℝ) ≤ Real.log q := ht ▸ Nat.floor_le hlog_nn
      have ht_lt : Real.log q < (t : ℝ) + 1 := ht ▸ Nat.lt_floor_add_one (Real.log q)
      have hq_inv : q⁻¹ ≤ Real.exp (-(t : ℝ)) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by linarith)).mp ht_le)
      have hiter_le : iterLog q ≤ (t : ℝ) + 1 := by
        rw [iterLog_def]
        refine max_le (by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]) ?_
        rcases le_or_gt (Real.log q) 0 with h0 | h0
        · rw [show Real.log q = 0 from le_antisymm h0 hlog_nn, Real.log_zero]; positivity
        · exact (by linarith [Real.log_le_sub_one_of_pos h0] :
            Real.log (Real.log q) ≤ Real.log q).trans ht_lt.le
      have hiter_rpow : iterLog q ^ (1 + ε) ≤ ((t : ℝ) + 1) ^ r :=
        (Real.rpow_le_rpow_of_exponent_le (one_le_iterLog q) (le_max_left _ _)).trans
          (Real.rpow_le_rpow (iterLog_pos q).le hiter_le (le_max_right _ _))
      have hlog_cub : (Real.log q) ^ 3 ≤ ((t : ℝ) + 1) ^ (3 : ℝ) :=
        (pow_le_pow_left₀ hlog_nn ht_lt.le 3).trans_eq
          (Real.rpow_natCast ((t : ℝ) + 1) 3).symm
      have hiter_nn : 0 ≤ iterLog q ^ (1 + ε) := Real.rpow_nonneg (iterLog_pos q).le _
      rw [explicitWeightFun_def]
      calc (Real.log q) ^ 3 * iterLog q ^ (1 + ε) / q / q
          = ((Real.log q) ^ 3 * iterLog q ^ (1 + ε)) * (q⁻¹ * q⁻¹) := by ring
        _ ≤ (((t : ℝ) + 1) ^ (3 : ℝ) * ((t : ℝ) + 1) ^ r) *
              (Real.exp (-(t : ℝ)) * Real.exp (-(t : ℝ))) := by gcongr
        _ = B := by
            dsimp only [B]
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (t : ℝ) + 1), ← Real.exp_add]
            congr 2; ring
    refine (sum_floor_log_fiber_le u _ hC t (by positivity) hle_B).trans_eq ?_
    dsimp only [B, g]
    have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.exp_add, Real.exp_neg,
      show (-2 * (t : ℝ)) = -(2 * (t : ℝ)) by ring, Real.exp_neg,
      show ((t : ℝ) + 1) ^ (3 + r) = ((t : ℝ) + 1) * ((t : ℝ) + 1) ^ (2 + r) by
        rw [show (3 : ℝ) + r = 1 + (2 + r) by ring, Real.rpow_add (by positivity), Real.rpow_one],
      show Real.exp (2 * (t : ℝ)) = Real.exp (t : ℝ) * Real.exp (t : ℝ) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [ht1, (Real.exp_pos (t : ℝ)).ne']
  exact (Finset.sum_le_sum hfib).trans (hg_sum.sum_le_tsum _ fun t _ ↦ by
    dsimp only [g]; positivity)

private lemma summable_inv_nat_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun t : ℕ ↦ if t < 2 then (0 : ℝ) else ((t : ℝ) * (Real.log t) ^ (1 + ε))⁻¹ := by
  let g : ℕ → ℝ := fun t ↦ if t < 2 then 0 else ((t : ℝ) * (Real.log t) ^ (1 + ε))⁻¹
  have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t ↦ by
    dsimp only [g]; split_ifs with h
    · exact le_rfl
    · have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast not_lt.mp h
      have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
      positivity
  have hg_anti : ∀ᶠ k : ℕ in atTop, g (k + 1) ≤ g k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    dsimp only [g]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hsucc : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    refine inv_anti₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos hlog_pos _)) ?_
    exact mul_le_mul hsucc
      (Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by linarith) hsucc) (by linarith))
      (Real.rpow_nonneg hlog_pos.le _) (by linarith)
  refine (summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall hg_nn) hg_anti).mp ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : Summable fun k : ℕ ↦ (Real.log 2) ^ (-(1 + ε)) * ((k : ℝ) ^ (1 + ε))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
  rw [← summable_nat_add_iff 1] at hp ⊢
  refine hp.congr fun k ↦ ?_
  let m : ℕ := k + 1
  have hm2 : 2 ≤ 2 ^ m := Nat.le_self_pow (Nat.succ_ne_zero k) 2
  dsimp only [g]; rw [ite_eq_right (not_lt.mpr hm2)]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m by push_cast; rfl, Real.log_pow,
    Real.mul_rpow (Nat.cast_nonneg m) hlog2.le, mul_inv, mul_inv, ← mul_assoc ((2 : ℝ) ^ m),
    mul_inv_cancel₀ h2m_ne, one_mul, ← Real.rpow_neg hlog2.le, mul_comm]

/-- Under `HasPrimeIdealUpper D` and `0 < ε`, `(log N(p))^3 / (N(p)^2 · explicitWeightFun ε N(p))`
is summable over all height-one prime ideals of `D`. -/
theorem summable_log_cube_div_explicitWeightFun (hP : HasPrimeIdealUpper D)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 *
          explicitWeightFun ε (Ideal.absNorm P.asIdeal : ℝ)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hP.exists_bound_ge_two
  let g : ℕ → ℝ := fun t ↦ if t < 2 then 0 else ((t : ℝ) * (Real.log t) ^ (1 + ε))⁻¹
  have hg_sum := summable_inv_nat_mul_log_rpow hε
  have hsimpl : ∀ P : HeightOneSpectrum D,
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 *
          explicitWeightFun ε (Ideal.absNorm P.asIdeal : ℝ)) =
        ((Ideal.absNorm P.asIdeal : ℝ) *
          iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹ := fun P ↦ by
    set q : ℝ := (Ideal.absNorm P.asIdeal : ℝ)
    have hq2 : 2 ≤ q := two_le_absNorm_asIdeal_real P
    have hlog_ne : Real.log q ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hiter_ne : iterLog q ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos (iterLog_pos q) _).ne'
    rw [explicitWeightFun_def]
    field_simp [hlog_ne, hiter_ne, show q ≠ 0 by linarith]
  simp_rw [hsimpl]
  refine summable_of_sum_le
    (c := (primeCount D (Real.exp 3) : ℝ) + (C * Real.exp 1) * ∑' t : ℕ, g t)
    (fun P ↦ inv_nonneg.mpr
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (iterLog_pos _).le _)))
    fun u ↦ ?_
  let T : ℕ := u.sup fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊
  have hmaps : ∀ P ∈ u, ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ ∈ Finset.range (T + 1) :=
    fun P hP ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun P : HeightOneSpectrum D ↦
        ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊) hP))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1)) (fun t : ℕ ↦ t < 3)]
  have hsmall_sub :
      (u.filter fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ < 3) ⊆
        primesLE D (Real.exp 3) := fun P hP ↦ by
    rw [mem_primesLE]
    have hlog_lt : Real.log (Ideal.absNorm P.asIdeal : ℝ) < 3 := by
      have ht : (⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ : ℝ) + 1 ≤ 3 := by
        exact_mod_cast (Finset.mem_filter.mp hP).2
      linarith [Nat.lt_floor_add_one (Real.log (Ideal.absNorm P.asIdeal : ℝ))]
    exact (Real.lt_exp_of_log_lt hlog_lt).le
  have hsmall :
      ∑ t ∈ (Finset.range (T + 1)).filter (fun t : ℕ ↦ t < 3),
        ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t),
          ((Ideal.absNorm P.asIdeal : ℝ) * iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹ ≤
        (primeCount D (Real.exp 3) : ℝ) := by
    have hdisj : ((Finset.range (T + 1)).filter (fun t : ℕ ↦ t < 3) : Set ℕ).PairwiseDisjoint
        (fun t ↦ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t)) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_biUnion hdisj]
    let U_sm := ((Finset.range (T + 1)).filter (fun t : ℕ ↦ t < 3)).biUnion
      (fun t ↦ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t))
    have hbu_sub : U_sm ⊆ primesLE D (Real.exp 3) := fun P hP ↦ by
      obtain ⟨t, ht, hPt⟩ := Finset.mem_biUnion.mp hP
      refine hsmall_sub (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hPt).1, ?_⟩)
      rw [(Finset.mem_filter.mp hPt).2]; exact (Finset.mem_filter.mp ht).2
    calc ∑ P ∈ U_sm,
          ((Ideal.absNorm P.asIdeal : ℝ) * iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹
        ≤ ∑ _P ∈ U_sm, (1 : ℝ) := by
          refine Finset.sum_le_sum fun P _ ↦ inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
            (by linarith [two_le_absNorm_asIdeal_real P])
            (Real.one_le_rpow (one_le_iterLog _) (by linarith)))
      _ = (U_sm.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (primeCount D (Real.exp 3) : ℝ) := by
          rw [primeCount_def]; exact_mod_cast Finset.card_le_card hbu_sub
  have hlarge :
      ∑ t ∈ (Finset.range (T + 1)).filter (fun t : ℕ ↦ ¬ t < 3),
        ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t),
          ((Ideal.absNorm P.asIdeal : ℝ) * iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹ ≤
        (C * Real.exp 1) * ∑' t : ℕ, g t := by
    have hfib_lg : ∀ t ∈ (Finset.range (T + 1)).filter (fun t : ℕ ↦ ¬ t < 3),
        ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t),
          ((Ideal.absNorm P.asIdeal : ℝ) * iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹ ≤
          (C * Real.exp 1) * g t := fun t ht ↦ by
      have ht3 : 3 ≤ t := not_lt.mp (Finset.mem_filter.mp ht).2
      have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
      have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
      let B : ℝ := (Real.exp (t : ℝ) * (Real.log (t : ℝ)) ^ (1 + ε))⁻¹
      have hle_B : ∀ P ∈ u, ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t →
          ((Ideal.absNorm P.asIdeal : ℝ) * iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹ ≤ B :=
        fun P _ hPt ↦ by
        let q : ℝ := (Ideal.absNorm P.asIdeal : ℝ)
        have hq2 := two_le_absNorm_asIdeal_real P
        have ht_le : (t : ℝ) ≤ Real.log q := hPt ▸ Nat.floor_le (Real.log_nonneg (by linarith))
        have hexp_le : Real.exp (t : ℝ) ≤ q := (Real.le_log_iff_exp_le (by linarith)).mp ht_le
        have hlog_t_le : Real.log (t : ℝ) ≤ iterLog q := by
          rw [iterLog_def]
          exact le_max_of_le_right (Real.log_le_log (by linarith) ht_le)
        exact inv_anti₀ (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hlogt _))
          (mul_le_mul hexp_le (Real.rpow_le_rpow hlogt.le hlog_t_le (by linarith))
            (Real.rpow_nonneg hlogt.le _) (by linarith))
      refine (sum_floor_log_fiber_le u _ hC t (by positivity) hle_B).trans ?_
      dsimp only [B, g]
      rw [ite_eq_right (by omega), Nat.cast_add, Nat.cast_one, Real.exp_add]
      have hfrac : Real.exp (t : ℝ) * Real.exp 1 / ((t : ℝ) + 1) ≤
          Real.exp 1 * Real.exp (t : ℝ) / (t : ℝ) := by
        rw [mul_comm (Real.exp (t : ℝ)) (Real.exp 1)]; gcongr; linarith
      calc C * (Real.exp (t : ℝ) * Real.exp 1 / ((t : ℝ) + 1)) *
            (Real.exp (t : ℝ) * (Real.log (t : ℝ)) ^ (1 + ε))⁻¹
          ≤ C * (Real.exp 1 * Real.exp (t : ℝ) / (t : ℝ)) *
              (Real.exp (t : ℝ) * (Real.log (t : ℝ)) ^ (1 + ε))⁻¹ := by gcongr
        _ = (C * Real.exp 1) * ((t : ℝ) * (Real.log (t : ℝ)) ^ (1 + ε))⁻¹ := by
            field_simp [(Real.exp_pos (t : ℝ)).ne', show (t : ℝ) ≠ 0 by linarith,
              (Real.rpow_pos_of_pos hlogt (1 + ε)).ne']
    calc ∑ t ∈ (Finset.range (T + 1)).filter (fun t : ℕ ↦ ¬ t < 3),
          ∑ P ∈ u.filter (fun P ↦ ⌊Real.log (Ideal.absNorm P.asIdeal : ℝ)⌋₊ = t),
            ((Ideal.absNorm P.asIdeal : ℝ) * iterLog (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + ε))⁻¹
        ≤ (C * Real.exp 1) * ∑ t ∈ (Finset.range (T + 1)).filter (fun t : ℕ ↦ ¬ t < 3), g t := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hfib_lg
      _ ≤ (C * Real.exp 1) * ∑' t : ℕ, g t := by
          refine mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum _ fun t _ ↦ ?_) (by positivity)
          dsimp only [g]; split_ifs with h
          · exact le_rfl
          · have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast not_lt.mp h
            have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
            positivity
  linarith

/-- Explicit iterated-logarithmic weight criterion: under `HasMertensUpper D` and
`HasPrimeIdealUpper D`, the weighted density theorem holds for every `ε > 0` and `s ≥ 1` with
prime-power excess weight `explicitWeightFun ε x = (log x)^3 · ℓ_2(x)^{1 + ε} / x`. -/
theorem periodicDensity_uncoveredSet_ge_explicitWeight
    (hM : HasMertensUpper D) (hP : HasPrimeIdealUpper D) {ε : ℝ} (hε : 0 < ε)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun D (explicitWeightFun ε) (I l) /
          (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
        periodicDensity D (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_of_simple_criterion hM
    (fun _ hx ↦ explicitWeightFun_pos ε hx)
    (tendsto_explicitWeightFun_atTop ε)
    (summable_explicitWeightFun_div_absNorm hP ε)
    (summable_log_cube_div_explicitWeightFun hP hε)
    hs

/-- Asymptotic comparison for `explicitWeightFun`: for every `ε > 0`,
`explicitWeightFun ε x = o((log x)^{3 + ε} / x)` as `x → ∞`. -/
theorem explicitWeightFun_isLittleO_log_rpow_div {ε : ℝ} (hε : 0 < ε) :
    explicitWeightFun ε =o[atTop] fun x : ℝ ↦ (Real.log x) ^ (3 + ε) / x := by
  have h2 : (fun x : ℝ ↦ (Real.log (Real.log x)) ^ (1 + ε)) =o[atTop]
      fun x : ℝ ↦ (Real.log x) ^ ε :=
    (isLittleO_log_rpow_rpow_atTop (1 + ε) hε).comp_tendsto Real.tendsto_log_atTop
  have hiter_eq : (fun x : ℝ ↦ iterLog x ^ (1 + ε)) =ᶠ[atTop]
      fun x : ℝ ↦ (Real.log (Real.log x)) ^ (1 + ε) := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
    have h1' : Real.exp 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx
    have hlog1 : 1 ≤ Real.log (Real.log x) :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h1')).mpr h1'
    rw [iterLog_def, max_eq_right hlog1]
  have h3 : (fun x : ℝ ↦ iterLog x ^ (1 + ε)) =o[atTop] fun x : ℝ ↦ (Real.log x) ^ ε :=
    h2.congr' hiter_eq.symm EventuallyEq.rfl
  refine ((isBigO_refl (fun x : ℝ ↦ (Real.log x) ^ 3 / x) atTop).mul_isLittleO h3).congr'
    (Eventually.of_forall fun x ↦ by rw [explicitWeightFun_def]; ring) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  calc (Real.log x) ^ 3 / x * (Real.log x) ^ ε
      = ((Real.log x) ^ (3 : ℝ) * (Real.log x) ^ ε) / x := by
        rw [← Real.rpow_natCast (Real.log x) 3]; ring
    _ = (Real.log x) ^ (3 + ε) / x := by rw [← Real.rpow_add hlog_pos]

/-- For every `ε > 0`, `1 + explicitWeightFun ε x < 1 + (log x)^{3 + ε} / x` for all
sufficiently large real `x`. -/
theorem eventually_explicitWeightFun_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      1 + explicitWeightFun ε x < 1 + (Real.log x) ^ (3 + ε) / x := by
  filter_upwards [(explicitWeightFun_isLittleO_log_rpow_div hε).bound
      (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (2 : ℝ)] with x hx_bd hx2
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hrhs : 0 < (Real.log x) ^ (3 + ε) / x := by positivity
  rw [Real.norm_of_nonneg (explicitWeightFun_nonneg ε (by linarith)),
    Real.norm_of_nonneg hrhs.le] at hx_bd
  linarith

/-- For every `ε > 0`, `1 + explicitWeightFun ε n < 1 + (log n)^{3 + ε} / n` for all
sufficiently large natural numbers `n`. -/
theorem eventually_explicitWeightFun_lt_nat {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 + explicitWeightFun ε (n : ℝ) < 1 + (Real.log (n : ℝ)) ^ (3 + ε) / (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_explicitWeightFun_lt hε)

/-- For every `ε > 0`, at all sufficiently large rational primes `p` (the prime-power weight on
`ℤ`), `1 + explicitWeightFun ε p < 1 + (log p)^{3 + ε} / p`. -/
theorem eventually_explicitWeightFun_lt_prime {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p →
      1 + explicitWeightFun ε (p : ℝ) < 1 + (Real.log (p : ℝ)) ^ (3 + ε) / (p : ℝ) :=
  (eventually_explicitWeightFun_lt_nat hε).mono fun _ h _ ↦ h

end ExplicitWeight

section AxiomACritical

/-- Under Axiom A with critical exponent `1`, the general weighted covering
density criterion holds whenever `a` is positive on `[2, ∞)`, `a(x) → 0`, and
`∑_p (log N(p))^3 exp(3 A_a(N(p))) / (N(p)^2 a(N(p))) < ∞`. -/
theorem periodicDensity_uncoveredSet_ge_of_isAxiomA_one
    {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]
    (hA : IsAxiomA D 1) {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_crit : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)))
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
        periodicDensity D (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_of_weighted_criterion (hasMertensUpper_of_isAxiomA hA) ha_pos
    ha_tend ha_crit hs

/-- Under Axiom A with critical exponent `1`, the explicit
iterated-logarithmic weighted density bound holds for every `ε > 0` and `s ≥ 1`. -/
theorem periodicDensity_uncoveredSet_ge_explicitWeight_of_isAxiomA_one
    {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]
    (hA : IsAxiomA D 1) {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun D (explicitWeightFun ε) (I l) /
          (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
        periodicDensity D (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_explicitWeight (hasMertensUpper_of_isAxiomA hA)
    (hasPrimeIdealUpper_of_isAxiomA hA) hε hs

/-- Concrete instantiation over `ℤ`: the explicit iterated-logarithmic weighted density bound
holds for every `ε > 0` and `s ≥ 1`. -/
theorem periodicDensity_uncoveredSet_ge_explicitWeight_int
    {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → ℤ) (I : Λ → (Ideal ℤ)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal ℤ) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun ℤ (explicitWeightFun ε) (I l) /
          (Ideal.absNorm (I l : Ideal ℤ) : ℝ)) ≤
        periodicDensity ℤ (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_explicitWeight_of_isAxiomA_one isAxiomA_int hε hs

/-- Concrete instantiation over the ring of integers `𝓞 K` of any number field `K`: the explicit
iterated-logarithmic weighted density bound holds for every `ε > 0` and `s ≥ 1`. -/
theorem periodicDensity_uncoveredSet_ge_explicitWeight_ringOfIntegers
    (K : Type*) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → 𝓞 K) (I : Λ → (Ideal (𝓞 K))⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal (𝓞 K)) : ℝ)) →
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
        idealWeightOfFun (𝓞 K) (explicitWeightFun ε) (I l) /
          (Ideal.absNorm (I l : Ideal (𝓞 K)) : ℝ)) ≤
        periodicDensity (𝓞 K) (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_explicitWeight_of_isAxiomA_one (isAxiomA_ringOfIntegers K) hε hs

end AxiomACritical

end Papers.arxiv_2610_35139

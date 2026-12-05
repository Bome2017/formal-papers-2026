module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.BulkTaylorSetup
public import Papers.arxiv_2608_16144.DivergenceBridges

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2608_16144.BulkExpansion
import Papers.arxiv_2608_16144.FiniteOrderSummability
import Papers.arxiv_2608_16144.FiniteOrderTailBounds
import Papers.arxiv_2608_16144.SubGaussian
import Papers.arxiv_2608_16144.SublatticeConcentration
import Papers.arxiv_2608_16144.TailEstimates

/-!
# Three-Zone Tail Rényi Decay and `A_{n,α}` Asymptotic Expansion

Formalizes the lower- and upper-tail Rényi decay `o(n ^ (-η / (16 * β)))` (`eq:I_1+I_2+I_3`),
the full bulk-plus-tail asymptotic expansion of `renyiSumA` (`A_{n,α}`), and `A_{n,α} → 1`
(`A_n to 1`) from Section 8.1 (`ssec:sufficiency`) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.tendsto_lower_tail_renyi_zero`: three-zone lower-tail Rényi decay
  `o(n ^ (-η / (16 * β)))` below `-M_n(η)` (`eq:I_1+I_2+I_3`).
* `Papers.arxiv_2608_16144.tendsto_upper_tail_renyi_zero`: three-zone upper-tail Rényi decay
  above `M_n(η)`, deduced via sign-reversal symmetry `-X`.
* `Papers.arxiv_2608_16144.renyiSumA_asymptotic_expansion`: full asymptotic expansion
  `A_{n,α} = 1 + ∑_{j=1}^{⌊(s-2)/2⌋} b_j n^{-j} + o(n^{-(s-2)/2})` for `s ≥ 3`.
* `Papers.arxiv_2608_16144.tendsto_renyiSumA_one`: convergence `A_{n,α} → 1` (`A_n to 1`).

## Source correspondence

* Section 8.1 (`ssec:sufficiency`, `eq:A_n expansion`, `eq:1st term`, `eq:2nd term`, `eq:I_1`,
  `eq:I_2`, `eq:I_3`, `eq:I_1+I_2+I_3`, `A_n to 1`, lines 1821--1926) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_16144

/-- **Lower-tail Rényi decay (`eq:I_1+I_2+I_3`)**: for every `η : ℕ` with `4 + 8 * α * β < η`,
the lower tail of `A_{n,α}` below `-M_n(η)` is `o(n ^ (-η / (16 * β)))`. -/
theorem tendsto_lower_tail_renyi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2))
    {η : ℕ} (hη : 4 + 8 * α * β < (η : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((η : ℝ) / (16 * β)) *
      ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n}
        (fun k ↦ (sumMass P X a h n k) ^ α /
          (quantizedGaussianWeight a h n k) ^ (α - 1)) k) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  have hh : 0 < h := hlat.pos_span
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 1 < β := by rw [hβ]; exact (one_lt_div hα1_pos).mpr (sub_lt_self α zero_lt_one)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hη3 : 3 ≤ η := by
    have : (12 : ℝ) < (η : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (η : ℝ))
  obtain ⟨hint, hA_pos⟩ := exp_and_pos_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  obtain ⟨x₀, hx₀_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, hLD⟩ :=
    coro_large_deviation hα hβ hn₀ h_indep hX h_law hlat h_div
  obtain ⟨r₀, hr₀_pos, hr₀_bd⟩ := exists_local_tilted_mgf_gaussian_bound hβ1 hint hmean hvar
  let r : ℝ := min r₀ (x₀ / (2 * β))
  have hr_pos : 0 < r := lt_min hr₀_pos (div_pos hx₀_pos (by positivity))
  let x₁ : ℝ := β * r
  have hx₁_pos : 0 < x₁ := mul_pos hβ_pos hr_pos
  have hx₁_lt : x₁ < x₀ := by
    have : x₁ ≤ x₀ / 2 := calc
      β * r ≤ β * (x₀ / (2 * β)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ_pos.le
      _ = x₀ / 2 := by field_simp [hβ_pos.ne']
    linarith
  let ψ : ℝ → ℝ := fun t ↦ mgf id μ t * Real.exp (-β * t ^ 2 / 2)
  have hψ_cont : Continuous ψ :=
    (continuous_mgf fun t ↦ (integrable_map_measure
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable
      (hX 0)).mp (h_law 0 ▸ hint t)).congr (fun t ↦ by rw [← h_law 0, mgf_id_map (hX 0)]) |>.mul
      (by fun_prop)
  have hψ_le1 : ∀ t : ℝ, ψ t ≤ 1 := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp [ψ]
    · dsimp only [ψ]
      rw [show Real.exp (-β * t ^ 2 / 2) = (Real.exp (β * t ^ 2 / 2))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (h_subG t ht).le
  have hIcc_ne : (Set.Icc (-x₀ / β) (-x₁ / β)).Nonempty :=
    Set.nonempty_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hβ_pos.le)
  obtain ⟨t_m, ht_m_mem, ht_m_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hψ_cont.continuousOn
  let ρ₁ : ℝ := ψ t_m
  have hρ₁_pos : 0 < ρ₁ := mul_pos (mgf_pos' (NeZero.ne μ) (hint t_m)) (Real.exp_pos _)
  have hρ₁_lt1 : ρ₁ < 1 := by
    have ht_m_ne : t_m ≠ 0 := by
      have hneg : -x₁ / β < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hx₁_pos) hβ_pos
      exact ne_of_lt (lt_of_le_of_lt ht_m_mem.2 hneg)
    dsimp only [ρ₁, ψ]
    rw [show Real.exp (-β * t_m ^ 2 / 2) = (Real.exp (β * t_m ^ 2 / 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr (h_subG t_m ht_m_ne)
  obtain ⟨C_int, hC_int_pos, hψ_sum⟩ :=
    summable_and_tsum_tilted_mgf_pow_le hα hβ hn₀ h_indep hX h_law hlat h_div
  let ℓ : ℕ := Nat.ceil α
  let nβ : ℝ := max 2 β * (n₀ : ℝ)
  let C : ℝ := tailModConstant α β h n₀ (renyiSumA P X a h n₀ α)
  have hC_pos : 0 < C := tailModConstant_pos hα hβ hh hn₀ hA_pos
  let K_pref : ℝ := (Real.sqrt (2 * Real.pi) / h) ^ (α - 1)
  let C₁ : ℝ := K_pref * C_int
  let C₂ : ℝ := C ^ α * K_pref * ((x₀ - x₁) / h + 1)
  let C₃ : ℝ := C ^ α * K_pref * (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) *
    (1 + h / (2 * Real.sqrt β)) * Real.exp (2 * ((η : ℝ) - 2) * h / (8 * β))
  let γ_exp : ℝ := (η : ℝ) / (16 * β) + (α + 1) / 2
  let θ_exp : ℝ := (η : ℝ) / (16 * β) + α / 2 - ((η : ℝ) - 2) / (8 * β)
  have hθ_neg : θ_exp < 0 := by
    have hnum : (η : ℝ) + 8 * α * β - 2 * ((η : ℝ) - 2) < 0 := by linarith
    have heq : θ_exp = ((η : ℝ) + 8 * α * β - 2 * ((η : ℝ) - 2)) / (16 * β) := by
      dsimp only [θ_exp]; field_simp [hβ_pos.ne']; ring
    rw [heq]; exact div_neg_of_neg_of_pos hnum (by positivity)
  have hmaj_lim : Tendsto (fun n : ℕ ↦
      C₁ * ((n : ℝ) ^ γ_exp * (ρ ^ α) ^ n) +
      C₂ * ((n : ℝ) ^ γ_exp * (ρ₁ ^ (α / 2)) ^ n) +
      C₃ * (n : ℝ) ^ θ_exp) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_const_pow_zero γ_exp (Real.rpow_nonneg hρ_pos.le α)
      (Real.rpow_lt_one hρ_pos.le hρ_lt1 hα_pos)).const_mul C₁
    have h2 := (tendsto_rpow_mul_const_pow_zero γ_exp (Real.rpow_nonneg hρ₁_pos.le _)
      (Real.rpow_lt_one hρ₁_pos.le hρ₁_lt1 (half_pos hα_pos))).const_mul C₂
    have h3 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hθ_neg)).comp
      tendsto_natCast_atTop_atTop).const_mul C₃
    simpa [neg_neg] using (h1.add h2).add h3
  have hev_sum := eventually_summable_and_renyiDiv_lt_top_of_subGaussian
    hα hβ hn₀ h_indep hX h_law hlat h_div h_subG
  have hM_ratio : Tendsto (fun n : ℕ ↦ bulkRadiusM η n / Real.sqrt n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_bulkRadiusM_pow_mul_inv_sqrt_zero η 1
  let N_min : ℕ := Nat.ceil (2 * nβ + 2 * ((ℓ * n₀ : ℕ) : ℝ) / α + 1) + 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ div_nonneg
        (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le n j) _)) k)) ?_
  filter_upwards [eventually_ge_atTop N_min, hLD, hev_sum,
    hM_ratio.eventually (Iio_mem_nhds hx₁_pos)] with n hn hLD_n ⟨hs_n, _⟩ hM_lt
  have hn_N : 2 * nβ + 2 * ((ℓ * n₀ : ℕ) : ℝ) / α + 1 ≤ (n : ℝ) := by
    have hc := Nat.le_ceil (2 * nβ + 2 * ((ℓ * n₀ : ℕ) : ℝ) / α + 1)
    have h1 : (Nat.ceil (2 * nβ + 2 * ((ℓ * n₀ : ℕ) : ℝ) / α + 1) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 2) hn)
    exact hc.trans h1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hnβ_nn : 0 ≤ nβ := by positivity
  have h2ℓn₀_nn : (0 : ℝ) ≤ 2 * ((ℓ * n₀ : ℕ) : ℝ) / α := by positivity
  have hn_nβ : nβ ≤ (n : ℝ) := by linarith only [hn_N, hnβ_nn, h2ℓn₀_nn]
  have hhalf_le : (n : ℝ) / 2 ≤ (n : ℝ) - nβ := by linarith only [hn_N, h2ℓn₀_nn]
  have hℓn₀_le : ((ℓ * n₀ : ℕ) : ℝ) ≤ α * ((n : ℝ) / 2) := by
    have h2_le : 2 * ((ℓ * n₀ : ℕ) : ℝ) / α ≤ (n : ℝ) := by linarith only [hn_N, hnβ_nn]
    have hdiv_le : ((ℓ * n₀ : ℕ) : ℝ) / α ≤ (n : ℝ) / 2 := by
      linarith only [h2_le, show 2 * ((ℓ * n₀ : ℕ) : ℝ) / α =
        2 * (((ℓ * n₀ : ℕ) : ℝ) / α) by ring]
    exact ((div_le_iff₀ hα_pos).mp hdiv_le).trans_eq (mul_comm _ _)
  have hM_nn : 0 ≤ bulkRadiusM η n := bulkRadiusM_nonneg η n
  have hM_lt_x₁ : bulkRadiusM η n < x₁ * Real.sqrt n := by
    simpa [div_lt_iff₀ hsqn_pos] using hM_lt
  let w : ℤ → ℝ := fun k ↦
    (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)
  have hw_nn : ∀ k : ℤ, 0 ≤ w k := fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn1 k) _).le
  let Λ₁ : Set ℤ := {k : ℤ | latticePoint a h n k < -x₀ * Real.sqrt n}
  let Λ₂ : Set ℤ := {k : ℤ | -x₀ * Real.sqrt n ≤ latticePoint a h n k ∧
    latticePoint a h n k < -x₁ * Real.sqrt n}
  let Λ₃ : Set ℤ := {k : ℤ | -x₁ * Real.sqrt n ≤ latticePoint a h n k ∧
    latticePoint a h n k < -bulkRadiusM η n}
  have hsplit_ind : ∀ k : ℤ,
      Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k ≤
      Λ₁.indicator w k + Λ₂.indicator w k + Λ₃.indicator w k := fun k ↦ by
    by_cases hk : latticePoint a h n k < -bulkRadiusM η n
    · rw [Set.indicator_of_mem hk]
      rcases lt_or_ge (latticePoint a h n k) (-x₀ * Real.sqrt n) with h1 | h1
      · rw [Set.indicator_of_mem h1]
        linarith [Set.indicator_nonneg (fun j _ ↦ hw_nn j) k (s := Λ₂),
          Set.indicator_nonneg (fun j _ ↦ hw_nn j) k (s := Λ₃)]
      · rcases lt_or_ge (latticePoint a h n k) (-x₁ * Real.sqrt n) with h2 | h2
        · rw [Set.indicator_of_mem (s := Λ₂) ⟨h1, h2⟩]
          linarith [Set.indicator_nonneg (fun j _ ↦ hw_nn j) k (s := Λ₁),
            Set.indicator_nonneg (fun j _ ↦ hw_nn j) k (s := Λ₃)]
        · rw [Set.indicator_of_mem (s := Λ₃) ⟨h2, hk⟩]
          linarith [Set.indicator_nonneg (fun j _ ↦ hw_nn j) k (s := Λ₁),
            Set.indicator_nonneg (fun j _ ↦ hw_nn j) k (s := Λ₂)]
    · rw [Set.indicator_of_notMem hk]
      exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun j _ ↦ hw_nn j) k)
        (Set.indicator_nonneg (fun j _ ↦ hw_nn j) k))
        (Set.indicator_nonneg (fun j _ ↦ hw_nn j) k)
  have htsum_split : (∑' k : ℤ,
      Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k) ≤
      (∑' k : ℤ, Λ₁.indicator w k) + (∑' k : ℤ, Λ₂.indicator w k) +
        (∑' k : ℤ, Λ₃.indicator w k) := by
    have h12 : Summable fun k : ℤ ↦ Λ₁.indicator w k + Λ₂.indicator w k :=
      (hs_n.indicator Λ₁).add (hs_n.indicator Λ₂)
    calc (∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k)
        ≤ ∑' k : ℤ, (Λ₁.indicator w k + Λ₂.indicator w k + Λ₃.indicator w k) :=
          (hs_n.indicator _).tsum_le_tsum hsplit_ind (h12.add (hs_n.indicator Λ₃))
      _ = _ := by rw [h12.tsum_add (hs_n.indicator Λ₃),
          (hs_n.indicator Λ₁).tsum_add (hs_n.indicator Λ₂)]
  have hpref_eq : (Real.sqrt (2 * Real.pi) / latticeSpanN h n) ^ (α - 1) =
      K_pref * (n : ℝ) ^ ((α - 1) / 2) := by
    dsimp only [K_pref]; rw [latticeSpanN_def, div_div_eq_mul_div,
      Real.div_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh.le,
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.div_rpow (Real.sqrt_nonneg _) hh.le, Real.sqrt_eq_rpow (n : ℝ),
      ← Real.rpow_mul hn_pos.le]
    ring
  have hI1_bd : ∑' k : ℤ, Λ₁.indicator w k ≤ C₁ * (n : ℝ) ^ ((α + 1) / 2) * (ρ ^ α) ^ n := by
    have hterm : ∀ k : ℤ, Λ₁.indicator w k ≤
        ρ ^ (α * (n : ℝ)) * K_pref * (n : ℝ) ^ ((α - 1) / 2) *
          (ψ (latticePoint a h n k / (β * Real.sqrt n))) ^ (ℓ * n₀) := fun k ↦ by
      have hψ_pos : 0 < ψ (latticePoint a h n k / (β * Real.sqrt n)) :=
        mul_pos (mgf_pos' (NeZero.ne μ) (hint _)) (Real.exp_pos _)
      by_cases hk : k ∈ Λ₁
      · rw [Set.indicator_of_mem hk]
        have hx0_k : x₀ * Real.sqrt n ≤ |latticePoint a h n k| := by
          have hk' : latticePoint a h n k < -x₀ * Real.sqrt n := hk
          rw [abs_of_neg (by linarith [mul_pos hx₀_pos hsqn_pos])]; linarith
        have hrat := ratio_rpow_le_of_sumMass_le hα hβ hh hn1 measureReal_nonneg
          (pow_nonneg hρ_pos.le n) (Real.rpow_nonneg hψ_pos.le _) (hLD_n k hx0_k)
        rw [hpref_eq] at hrat
        have hρ_pow : ((ρ ^ n) ^ α) = ρ ^ (α * (n : ℝ)) := by
          rw [← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ_pos.le, mul_comm]
        have hψ_pow : ((ψ (latticePoint a h n k / (β * Real.sqrt n))) ^ ((n : ℝ) / 2)) ^ α ≤
            (ψ (latticePoint a h n k / (β * Real.sqrt n))) ^ (ℓ * n₀) := by
          rw [← Real.rpow_mul hψ_pos.le, ← Real.rpow_natCast _ (ℓ * n₀)]
          exact Real.rpow_le_rpow_of_exponent_ge hψ_pos (hψ_le1 _) (by linarith)
        have hw_eq : w k = (normalizedSumLaw P X n).real {latticePoint a h n k} ^ α /
            (quantizedGaussianWeight a h n k) ^ (α - 1) := by
          dsimp only [w]; rw [sumMass_def]
        rw [hw_eq]
        calc (normalizedSumLaw P X n).real {latticePoint a h n k} ^ α /
                (quantizedGaussianWeight a h n k) ^ (α - 1)
            ≤ (ρ ^ n) ^ α * (K_pref * (n : ℝ) ^ ((α - 1) / 2)) *
                ((ψ (latticePoint a h n k / (β * Real.sqrt n))) ^ ((n : ℝ) / 2)) ^ α := hrat
          _ ≤ ρ ^ (α * (n : ℝ)) * (K_pref * (n : ℝ) ^ ((α - 1) / 2)) *
                (ψ (latticePoint a h n k / (β * Real.sqrt n))) ^ (ℓ * n₀) := by
              rw [hρ_pow]
              exact mul_le_mul_of_nonneg_left hψ_pow
                (mul_nonneg (Real.rpow_nonneg hρ_pos.le _)
                  (mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)))
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hk]; positivity
    have hsum_maj := (hψ_sum hn1).1.mul_left
      (ρ ^ (α * (n : ℝ)) * K_pref * (n : ℝ) ^ ((α - 1) / 2))
    have hts := (hs_n.indicator Λ₁).tsum_le_tsum hterm hsum_maj
    rw [tsum_mul_left] at hts
    have h2 := (hψ_sum hn1).2
    have hρ_nat : ρ ^ (α * (n : ℝ)) = (ρ ^ α) ^ n := by
      rw [← Real.rpow_natCast (ρ ^ α) n, ← Real.rpow_mul hρ_pos.le]
    have hpow_n : (n : ℝ) ^ ((α - 1) / 2) * (n : ℝ) = (n : ℝ) ^ ((α + 1) / 2) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc ∑' k : ℤ, Λ₁.indicator w k
        ≤ ρ ^ (α * (n : ℝ)) * K_pref * (n : ℝ) ^ ((α - 1) / 2) * (C_int * (n : ℝ)) :=
          hts.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C₁ * (n : ℝ) ^ ((α + 1) / 2) * (ρ ^ α) ^ n := by
          dsimp only [C₁]; rw [← hρ_nat, ← hpow_n]; ring
  have hI2_bd : ∑' k : ℤ, Λ₂.indicator w k ≤ C₂ * (n : ℝ) ^ ((α + 1) / 2) * (ρ₁ ^ (α / 2)) ^ n := by
    have hS₂ := card_lattice_Ioo_le a h x₀ x₁ hh hx₁_lt.le hn1
    set S₂ : Finset ℤ := Finset.Icc ⌈(-x₀ * n - (n : ℝ) * a) / h⌉ ⌊(-x₁ * n - (n : ℝ) * a) / h⌋
    have hS₂_mem := hS₂.1
    have hS₂_card := hS₂.2
    have hzero : ∀ k : ℤ, k ∉ S₂ → Λ₂.indicator w k = 0 := fun k hk ↦
      Set.indicator_of_notMem (fun hk2 ↦ hk (hS₂_mem k hk2)) w
    rw [tsum_eq_sum hzero]
    have hterm : ∀ k ∈ S₂, Λ₂.indicator w k ≤
        C ^ α * K_pref * (n : ℝ) ^ ((α - 1) / 2) * (ρ₁ ^ (α / 2)) ^ n := fun k _ ↦ by
      by_cases hk : k ∈ Λ₂
      · rw [Set.indicator_of_mem hk]
        have hψ_pos : 0 < ψ (latticePoint a h n k / (β * Real.sqrt n)) :=
          mul_pos (mgf_pos' (NeZero.ne μ) (hint _)) (Real.exp_pos _)
        have hrat := ratio_rpow_le_of_sumMass_le hα hβ hh hn1 measureReal_nonneg hC_pos.le
          (Real.rpow_nonneg hψ_pos.le _) (prop_moderate_large_deviation hα hβ hn₀ h_indep hX h_law
            hlat h_div hn_nβ k)
        have htk_mem : latticePoint a h n k / (β * Real.sqrt n) ∈ Set.Icc (-x₀ / β) (-x₁ / β) := by
          have hden_pos : 0 < β * Real.sqrt n := mul_pos hβ_pos hsqn_pos
          have h1 : -x₀ * Real.sqrt n ≤ latticePoint a h n k := hk.1
          have h2 : latticePoint a h n k < -x₁ * Real.sqrt n := hk.2
          constructor
          · rw [div_le_div_iff₀ hβ_pos hden_pos]
            calc (-x₀) * (β * Real.sqrt n) = (-x₀ * Real.sqrt n) * β := by ring
              _ ≤ latticePoint a h n k * β := mul_le_mul_of_nonneg_right h1 hβ_pos.le
          · rw [div_le_div_iff₀ hden_pos hβ_pos]
            calc latticePoint a h n k * β ≤ (-x₁ * Real.sqrt n) * β :=
                  mul_le_mul_of_nonneg_right h2.le hβ_pos.le
              _ = (-x₁) * (β * Real.sqrt n) := by ring
        have hψ_le_ρ₁ : ψ (latticePoint a h n k / (β * Real.sqrt n)) ≤ ρ₁ := ht_m_max htk_mem
        have hψ_pow : ((ψ (latticePoint a h n k / (β * Real.sqrt n))) ^ ((n : ℝ) - nβ)) ^ α ≤
            (ρ₁ ^ (α / 2)) ^ n := by
          rw [← Real.rpow_mul hψ_pos.le, ← Real.rpow_natCast (ρ₁ ^ (α / 2)) n,
            ← Real.rpow_mul hρ₁_pos.le]
          have hexp_ge : α / 2 * (n : ℝ) ≤ ((n : ℝ) - nβ) * α := by
            have : (n : ℝ) / 2 ≤ (n : ℝ) - nβ := hhalf_le
            calc α / 2 * (n : ℝ) = ((n : ℝ) / 2) * α := by ring
              _ ≤ ((n : ℝ) - nβ) * α := mul_le_mul_of_nonneg_right this hα_pos.le
          calc ψ (latticePoint a h n k / (β * Real.sqrt n)) ^ (((n : ℝ) - nβ) * α)
              ≤ ρ₁ ^ (((n : ℝ) - nβ) * α) :=
                Real.rpow_le_rpow hψ_pos.le hψ_le_ρ₁ (mul_nonneg (sub_nonneg.mpr hn_nβ) hα_pos.le)
            _ ≤ ρ₁ ^ (α / 2 * (n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge hρ₁_pos hρ₁_lt1.le hexp_ge
        rw [hpref_eq] at hrat
        have hmul_nn : 0 ≤ C ^ α * (K_pref * (n : ℝ) ^ ((α - 1) / 2)) :=
          mul_nonneg (Real.rpow_nonneg hC_pos.le _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _))
        have hsum_le_rhs : sumMass P X a h n k ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) ≤
            C ^ α * (K_pref * (n : ℝ) ^ ((α - 1) / 2)) * (ρ₁ ^ (α / 2)) ^ n :=
          hrat.trans (mul_le_mul_of_nonneg_left hψ_pow hmul_nn)
        exact hsum_le_rhs.trans_eq (by ring)
      · rw [Set.indicator_of_notMem hk]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_pos.le _) (by positivity))
          (Real.rpow_nonneg hn_pos.le _)) (pow_nonneg (Real.rpow_nonneg hρ₁_pos.le _) n)
    have hsum_le := (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, nsmul_eq_mul])
    have hn_le1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hS₂_n : (S₂.card : ℝ) ≤ ((x₀ - x₁) / h + 1) * (n : ℝ) := by
      have hmul_eq : (x₀ - x₁) * (n : ℝ) / h = (x₀ - x₁) / h * (n : ℝ) := by ring
      have : (x₀ - x₁) * (n : ℝ) / h + 1 ≤ ((x₀ - x₁) / h + 1) * (n : ℝ) := by
        rw [hmul_eq]; nlinarith [div_nonneg (sub_nonneg.mpr hx₁_lt.le) hh.le]
      linarith [hS₂_card]
    have hpow_n : (n : ℝ) ^ ((α - 1) / 2) * (n : ℝ) = (n : ℝ) ^ ((α + 1) / 2) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hterm_nn : 0 ≤ C ^ α * K_pref * (n : ℝ) ^ ((α - 1) / 2) * (ρ₁ ^ (α / 2)) ^ n :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_pos.le _) (by positivity))
        (Real.rpow_nonneg hn_pos.le _)) (pow_nonneg (Real.rpow_nonneg hρ₁_pos.le _) n)
    calc ∑ k ∈ S₂, Λ₂.indicator w k
        ≤ (S₂.card : ℝ) * (C ^ α * K_pref * (n : ℝ) ^ ((α - 1) / 2) * (ρ₁ ^ (α / 2)) ^ n) :=
          hsum_le
      _ ≤ (((x₀ - x₁) / h + 1) * (n : ℝ)) *
            (C ^ α * K_pref * (n : ℝ) ^ ((α - 1) / 2) * (ρ₁ ^ (α / 2)) ^ n) :=
          mul_le_mul_of_nonneg_right hS₂_n hterm_nn
      _ = C₂ * (n : ℝ) ^ ((α + 1) / 2) * (ρ₁ ^ (α / 2)) ^ n := by
          dsimp only [C₂]; rw [← hpow_n]; ring
  have hI3_bd : ∑' k : ℤ, Λ₃.indicator w k ≤
      C₃ * (n : ℝ) ^ (α / 2 - ((η : ℝ) - 2) / (8 * β)) := by
    have hp_bd : ∀ k : ℤ, -β * r * Real.sqrt n ≤ latticePoint a h n k →
        latticePoint a h n k < -bulkRadiusM η n →
        sumMass P X a h n k ≤ C * Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) *
          Real.exp (-(β - 1) * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 4 *
            ((n : ℝ) / 2)) := fun k hk1 hk2 ↦ by
      have hmod := prop_moderate_large_deviation hα hβ hn₀ h_indep hX h_law hlat h_div hn_nβ k
      refine hmod.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      let t := latticePoint a h n k / (β * Real.sqrt n)
      have hψ_pos : 0 < ψ t := mul_pos (mgf_pos' (NeZero.ne μ) (hint t)) (Real.exp_pos _)
      have ht_bd : |t| ≤ r := by
        rw [abs_of_neg (div_neg_of_neg_of_pos (lt_of_lt_of_le hk2 (neg_nonpos.mpr hM_nn))
          (mul_pos hβ_pos hsqn_pos))]
        change -(latticePoint a h n k / (β * Real.sqrt n)) ≤ r
        rw [show -(latticePoint a h n k / (β * Real.sqrt n)) =
          (-latticePoint a h n k) / (β * Real.sqrt n) by ring,
          div_le_iff₀ (mul_pos hβ_pos hsqn_pos)]
        linarith
      have hlocal := hr₀_bd t (ht_bd.trans (min_le_left _ _))
      have hexp_le1 : Real.exp (-(β - 1) * t ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [show -(β - 1) * t ^ 2 / 4 = -((β - 1) * t ^ 2 / 4) by ring]
        exact neg_nonpos.mpr (by positivity))
      calc (ψ t) ^ ((n : ℝ) - nβ)
          ≤ (Real.exp (-(β - 1) * t ^ 2 / 4)) ^ ((n : ℝ) - nβ) :=
            Real.rpow_le_rpow hψ_pos.le hlocal (sub_nonneg.mpr hn_nβ)
        _ ≤ (Real.exp (-(β - 1) * t ^ 2 / 4)) ^ ((n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _) hexp_le1 hhalf_le
        _ = Real.exp (-(β - 1) * t ^ 2 / 4 * ((n : ℝ) / 2)) := (Real.exp_mul _ _).symm
    have h3_raw := lower_tail_I3_bound hα hβ hh hM_nn hn1 hC_pos.le
      (fun k ↦ measureReal_nonneg) hp_bd (by
        exact hs_n.indicator _)
    have hΛ₃_le : ∑' k : ℤ, Λ₃.indicator w k ≤
        ∑' k : ℤ, Set.indicator {k : ℤ | -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
            latticePoint a h n k < -bulkRadiusM η n} w k :=
      (hs_n.indicator Λ₃).tsum_le_tsum (fun k ↦ by
        by_cases hk : k ∈ Λ₃
        · rw [Set.indicator_of_mem hk,
            Set.indicator_of_mem (⟨by linarith [hk.1], hk.2⟩ :
              -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
                latticePoint a h n k < -bulkRadiusM η n)]
        · rw [Set.indicator_of_notMem hk]
          exact Set.indicator_nonneg (fun j _ ↦ hw_nn j) k) (hs_n.indicator _)
    have hexp_tail := exp_neg_bulkRadiusM_sub_le hh hβ_pos hη3 hn1
    calc ∑' k : ℤ, Λ₃.indicator w k
        ≤ C ^ α * (Real.sqrt (2 * Real.pi) / h) ^ (α - 1) *
            (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) *
            (1 + h / (2 * Real.sqrt β)) * (n : ℝ) ^ (α / 2) *
            Real.exp (-(max 0 (bulkRadiusM η n - latticeSpanN h n)) ^ 2 / (8 * β)) :=
          hΛ₃_le.trans h3_raw
      _ ≤ C ^ α * (Real.sqrt (2 * Real.pi) / h) ^ (α - 1) *
            (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) *
            (1 + h / (2 * Real.sqrt β)) * (n : ℝ) ^ (α / 2) *
            (Real.exp (2 * ((η : ℝ) - 2) * h / (8 * β)) *
              (n : ℝ) ^ (-(((η : ℝ) - 2) / (8 * β)))) := by gcongr
      _ = C₃ * (n : ℝ) ^ (α / 2 - ((η : ℝ) - 2) / (8 * β)) := by
          dsimp only [C₃]
          have hrpow_mul : (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (-(((η : ℝ) - 2) / (8 * β))) =
              (n : ℝ) ^ (α / 2 - ((η : ℝ) - 2) / (8 * β)) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
          have hK : K_pref = (Real.sqrt (2 * Real.pi) / h) ^ (α - 1) := rfl
          rw [hK]
          linear_combination (C ^ α * (Real.sqrt (2 * Real.pi) / h) ^ (α - 1) *
            (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) *
            (1 + h / (2 * Real.sqrt β)) * Real.exp (2 * ((η : ℝ) - 2) * h / (8 * β))) * hrpow_mul
  have hcomb : (n : ℝ) ^ ((η : ℝ) / (16 * β)) *
      ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k ≤
      C₁ * ((n : ℝ) ^ γ_exp * (ρ ^ α) ^ n) +
      C₂ * ((n : ℝ) ^ γ_exp * (ρ₁ ^ (α / 2)) ^ n) +
      C₃ * (n : ℝ) ^ θ_exp := by
    have hpow1 : (n : ℝ) ^ ((η : ℝ) / (16 * β)) * (n : ℝ) ^ ((α + 1) / 2) = (n : ℝ) ^ γ_exp := by
      rw [← Real.rpow_add hn_pos]
    have hpow2 : (n : ℝ) ^ ((η : ℝ) / (16 * β)) * (n : ℝ) ^ (α / 2 - ((η : ℝ) - 2) / (8 * β)) =
        (n : ℝ) ^ θ_exp := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [θ_exp]; ring
    calc (n : ℝ) ^ ((η : ℝ) / (16 * β)) *
          ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k
        ≤ (n : ℝ) ^ ((η : ℝ) / (16 * β)) *
            (C₁ * (n : ℝ) ^ ((α + 1) / 2) * (ρ ^ α) ^ n +
              C₂ * (n : ℝ) ^ ((α + 1) / 2) * (ρ₁ ^ (α / 2)) ^ n +
              C₃ * (n : ℝ) ^ (α / 2 - ((η : ℝ) - 2) / (8 * β))) := by
          refine mul_le_mul_of_nonneg_left (htsum_split.trans ?_) (by positivity)
          exact add_le_add (add_le_add hI1_bd hI2_bd) hI3_bd
      _ = _ := by
          rw [mul_add, mul_add]
          simp_rw [← mul_assoc]
          rw [show (n : ℝ) ^ ((η : ℝ) / (16 * β)) * C₁ * (n : ℝ) ^ ((α + 1) / 2) =
            C₁ * (n : ℝ) ^ γ_exp by rw [← hpow1]; ring,
            show (n : ℝ) ^ ((η : ℝ) / (16 * β)) * C₂ * (n : ℝ) ^ ((α + 1) / 2) =
            C₂ * (n : ℝ) ^ γ_exp by rw [← hpow1]; ring,
            show (n : ℝ) ^ ((η : ℝ) / (16 * β)) * C₃ *
              (n : ℝ) ^ (α / 2 - ((η : ℝ) - 2) / (8 * β)) =
            C₃ * (n : ℝ) ^ θ_exp by rw [← hpow2]; ring]
  exact hcomb

private lemma sumMass_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (a h : ℝ) (n : ℕ) (k : ℤ) :
    sumMass P (fun i ω ↦ -X i ω) (-a) h n (-k) = sumMass P X a h n k := by
  rw [sumMass_eq_prob (X := fun i ω ↦ -X i ω) (fun i ↦ (hX i).neg) (-a) h n (-k),
    sumMass_eq_prob hX]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, normalizedSum_def, Finset.sum_neg_distrib, neg_div,
    latticePoint_def, Int.cast_neg]
  have hrhs : ((n : ℝ) * -a + (-(k : ℝ)) * h) / Real.sqrt n =
      -(((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n) := by ring
  rw [hrhs, neg_inj]

/-- **Upper-tail Rényi decay**: for every `η : ℕ` with `4 + 8 * α * β < η`, the upper tail of
`A_{n,α}` above `M_n(η)` is `o(n ^ (-η / (16 * β)))`, deduced by applying
`tendsto_lower_tail_renyi_zero` to the negated sequence `-X`. -/
theorem tendsto_upper_tail_renyi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2))
    {η : ℕ} (hη : 4 + 8 * α * β < (η : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((η : ℝ) / (16 * β)) *
      ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k}
        (fun k ↦ (sumMass P X a h n k) ^ α /
          (quantizedGaussianWeight a h n k) ^ (α - 1)) k) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun i ω ↦ -X i ω
  let μ_neg : Measure ℝ := μ.map Neg.neg
  have hY_indep : iIndepFun Y P := h_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hX i).neg
  have hY_law : ∀ i, P.map (Y i) = μ_neg := fun i ↦ by
    dsimp only [Y, μ_neg]; rw [← h_law i]
    exact (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hX i)).symm
  have hh : 0 < h := hlat.pos_span
  have hlat_neg : IsLatticeLaw μ_neg (-a) h := by
    rw [isLatticeLaw_iff]
    refine ⟨hh, ?_⟩
    have hr_meas : MeasurableSet (Set.range fun k : ℤ ↦ -a + (k : ℝ) * h) :=
      (Set.countable_range _).measurableSet
    rw [Measure.map_apply measurable_neg hr_meas.compl]
    have hsub : Neg.neg ⁻¹' (Set.range fun k : ℤ ↦ -a + (k : ℝ) * h)ᶜ ⊆
        (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ := by
      rintro x hx ⟨k, rfl⟩; apply hx; refine ⟨-k, ?_⟩; simp only [Int.cast_neg]; linarith
    exact measure_mono_null hsub ((isLatticeLaw_iff μ a h).mp hlat).2
  have hmean_neg : ∫ x : ℝ, x ∂μ_neg = 0 := by
    dsimp only [μ_neg]
    rw [integral_map measurable_neg.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ x).aestronglyMeasurable]
    rw [integral_neg, hmean, neg_zero]
  have hvar_neg : ∫ x : ℝ, x ^ 2 ∂μ_neg = 1 := by
    dsimp only [μ_neg]
    rw [integral_map measurable_neg.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
    simpa using hvar
  have hsubG_neg : ∀ t : ℝ, t ≠ 0 → mgf id μ_neg t < Real.exp (β * t ^ 2 / 2) := fun t ht ↦ by
    have hmgf_eq : mgf id μ_neg t = mgf id μ (-t) := by
      dsimp only [mgf, μ_neg, id]
      rw [integral_map measurable_neg.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_neg, neg_mul])
    rw [hmgf_eq, show β * t ^ 2 / 2 = β * (-t) ^ 2 / 2 by ring]
    exact h_subG (-t) (neg_ne_zero.mpr ht)
  have hpt_neg : ∀ (n : ℕ) (k : ℤ),
      latticePoint (-a) h n (-k) = -latticePoint a h n k := fun n k ↦ by
    rw [latticePoint_def, latticePoint_def]; push_cast; ring
  have hwt_neg : ∀ (n : ℕ) (k : ℤ),
      quantizedGaussianWeight (-a) h n (-k) = quantizedGaussianWeight a h n k := fun n k ↦ by
    rw [quantizedGaussianWeight_def, quantizedGaussianWeight_def, hpt_neg, stdGaussianPDF_neg]
  have hdiv_neg : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P Y n₀)
      (quantizedGaussianMeasure (-a) h n₀) < ⊤ := by
    have : IsProbabilityMeasure (normalizedSumLaw P X n₀) :=
      isProbabilityMeasure_normalizedSumLaw hX n₀
    have : IsProbabilityMeasure (normalizedSumLaw P Y n₀) :=
      isProbabilityMeasure_normalizedSumLaw hY n₀
    have hs_X := (renyiDiv_lt_top_iff_summable hh hn₀
      (isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀) hα).mp h_div
    refine (renyiDiv_lt_top_iff_summable hh hn₀
      (isLatticeLaw_normalizedSumLaw hY hY_law hlat_neg hn₀) hα).mpr ?_
    rw [← (Equiv.neg ℤ).summable_iff]
    refine hs_X.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, Equiv.neg_apply]
    rw [← sumMass_def, ← sumMass_def, ← hwt_neg n₀ k]
    congr 2
    exact (sumMass_neg_eq hX a h n₀ k).symm
  have hlow := tendsto_lower_tail_renyi_zero hα hβ hn₀ hY_indep hY hY_law hlat_neg
    hmean_neg hvar_neg hdiv_neg hsubG_neg hη
  refine hlow.congr fun n ↦ ?_
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Equiv.neg_apply]
  have hmem_iff : latticePoint (-a) h n (-k) < -bulkRadiusM η n ↔
      bulkRadiusM η n < latticePoint a h n k := by
    rw [hpt_neg]; constructor <;> intro hlt <;> linarith
  by_cases hk : bulkRadiusM η n < latticePoint a h n k
  · rw [Set.indicator_of_mem (by simpa using hmem_iff.mpr hk),
      Set.indicator_of_mem (by simpa using hk)]
    dsimp only [Y]; rw [sumMass_neg_eq hX a h n k, hwt_neg n k]
  · rw [Set.indicator_of_notMem (by simpa using mt hmem_iff.mp hk),
      Set.indicator_of_notMem (by simpa using hk)]

/-- **Asymptotic expansion of `renyiSumA` (`A_{n,α}`, `A_n to 1`)**: under the sufficiency
conditions of `thm:main`, for every integer `s ≥ 3`,
`A_{n,α} = 1 + ∑_{j=1}^{⌊(s-2)/2⌋} b_j n ^ (-j) + o(n ^ (-(s - 2) / 2))`. -/
theorem renyiSumA_asymptotic_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2))
    {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |renyiSumA P X a h n α -
        (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
          bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))|) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  have hlat : IsLatticeLaw μ a h := hmax.isLatticeLaw
  have hh : 0 < h := hlat.pos_span
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  let B_η : ℝ := max (5 + 8 * α * β) (16 * β * (((s : ℝ) - 2) / 2 + 1))
  let η : ℕ := max s (Nat.ceil B_η)
  have hs_le_η : s ≤ η := le_max_left _ _
  have hη3 : 3 ≤ η := hs.trans hs_le_η
  have hη_ceil : B_η ≤ (η : ℝ) := (Nat.le_ceil B_η).trans (by exact_mod_cast le_max_right s _)
  have hη_gt : 4 + 8 * α * β < (η : ℝ) := by
    have h1 := (le_max_left (5 + 8 * α * β) (16 * β * (((s : ℝ) - 2) / 2 + 1))).trans hη_ceil
    linarith
  have hs_lt_ηβ : ((s : ℝ) - 2) / 2 < (η : ℝ) / (16 * β) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := (le_max_right (5 + 8 * α * β) (16 * β * (((s : ℝ) - 2) / 2 + 1))).trans hη_ceil
    nlinarith
  have hint_η : Integrable (fun x : ℝ ↦ |x| ^ η) μ := by
    simpa only [Real.rpow_natCast] using integrable_abs_rpow_measure_of_renyiDiv_lt_top
      hα hn₀ h_indep hX h_law hlat h_div (Nat.cast_nonneg η)
  have hbulk_η := prop_bulk_expansion h_indep hX h_law hmax hη3 hα hint_η hmean hvar
  have hbulk_s : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |latticeBulkSum (normalizedSumLaw P X n) a h η n α -
        (1 + ∑ j ∈ Finset.Icc 1 ((η - 2) / 2),
          bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbulk_η
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (abs_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_le : ((s : ℝ) - 2) / 2 ≤ ((η : ℝ) - 2) / 2 := by
      have : (s : ℝ) ≤ (η : ℝ) := by exact_mod_cast hs_le_η
      linarith
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1_r hexp_le) (abs_nonneg _)
  have hlow_η := tendsto_lower_tail_renyi_zero hα hβ hn₀ h_indep hX h_law hlat
    hmean hvar h_div h_subG hη_gt
  have hup_η := tendsto_upper_tail_renyi_zero hα hβ hn₀ h_indep hX h_law hlat
    hmean hvar h_div h_subG hη_gt
  have hlow_s : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n}
        (fun k ↦ (sumMass P X a h n k) ^ α /
          (quantizedGaussianWeight a h n k) ^ (α - 1)) k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlow_η
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ div_nonneg
          (Real.rpow_nonneg measureReal_nonneg _)
          (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le n j) _)) k)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1_r hs_lt_ηβ.le)
      (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ div_nonneg
        (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le n j) _)) k)
  have hup_s : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k}
        (fun k ↦ (sumMass P X a h n k) ^ α /
          (quantizedGaussianWeight a h n k) ^ (α - 1)) k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_η
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ div_nonneg
          (Real.rpow_nonneg measureReal_nonneg _)
          (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le n j) _)) k)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1_r hs_lt_ηβ.le)
      (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ div_nonneg
        (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le n j) _)) k)
  let tailPolyIdx : Finset ℕ := Finset.Icc ((s - 2) / 2 + 1) ((η - 2) / 2)
  have hpoly_tail : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |∑ j ∈ tailPolyIdx, bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))|) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j ∈ tailPolyIdx,
        |bulkExpansionCoeff μ α j| * (n : ℝ) ^ (((s : ℝ) - 2) / 2 - (j : ℝ))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ tailPolyIdx, 0 by rw [Finset.sum_const_zero]]
      refine tendsto_finsetSum _ fun j hj ↦ ?_
      have hj_ge : (s - 2) / 2 + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h2j : s - 2 < 2 * j := by omega
      have hexp_neg : ((s : ℝ) - 2) / 2 - (j : ℝ) < 0 := by
        have : ((s - 2 : ℕ) : ℝ) < 2 * (j : ℝ) := by exact_mod_cast h2j
        rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat] at this; linarith
      simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp
        tendsto_natCast_atTop_atTop).const_mul |bulkExpansionCoeff μ α j| |>.congr
          (fun n ↦ by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (abs_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (Real.rpow_nonneg hn_pos.le _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos (zpow_pos hn_pos _), ← Real.rpow_intCast (n : ℝ) (-(j : ℤ)),
      Int.cast_neg, Int.cast_natCast, mul_left_comm, ← Real.rpow_add hn_pos]
    exact le_of_eq (by ring)
  have htot := ((hbulk_s.add hlow_s).add hup_s).add hpoly_tail
  simp only [add_zero] at htot
  have hev_sum := eventually_summable_and_renyiDiv_lt_top_of_subGaussian
    hα hβ hn₀ h_indep hX h_law hlat h_div h_subG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (abs_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1, hev_sum] with n hn ⟨hs_n, _⟩
  let w : ℤ → ℝ := fun k ↦
    (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)
  have hw_nn : ∀ k : ℤ, 0 ≤ w k := fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le
  have hA_decomp : renyiSumA P X a h n α =
      latticeBulkSum (normalizedSumLaw P X n) a h η n α +
      (∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k) +
      (∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k} w k) := by
    have hpt : ∀ k : ℤ, w k =
        (if |latticePoint a h n k| ≤ bulkRadiusM η n then w k else 0) +
        (Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k +
          Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k} w k) := fun k ↦ by
      by_cases hb : |latticePoint a h n k| ≤ bulkRadiusM η n
      · obtain ⟨h1, h2⟩ := abs_le.mp hb
        rw [ite_eq_left hb,
          Set.indicator_of_notMem (by simp; linarith),
          Set.indicator_of_notMem (by simp; linarith)]; ring
      · rw [ite_eq_right hb]
        rcases lt_or_ge (latticePoint a h n k) (-bulkRadiusM η n) with hlt | hge
        · have hnup : ¬(bulkRadiusM η n < latticePoint a h n k) := by
            linarith [bulkRadiusM_nonneg η n]
          rw [Set.indicator_of_mem hlt, Set.indicator_of_notMem hnup]; ring
        · have hup : bulkRadiusM η n < latticePoint a h n k := by
            by_contra hle; exact hb (abs_le.mpr ⟨hge, not_lt.mp hle⟩)
          rw [Set.indicator_of_notMem (not_lt.mpr hge), Set.indicator_of_mem hup]; ring
    have hs_bulk : Summable fun k : ℤ ↦
        if |latticePoint a h n k| ≤ bulkRadiusM η n then w k else 0 :=
      (hs_n.indicator {k : ℤ | |latticePoint a h n k| ≤ bulkRadiusM η n}).congr fun k ↦ by
        by_cases hb : |latticePoint a h n k| ≤ bulkRadiusM η n <;> simp [hb, w]
    rw [renyiSumA_def, latticeBulkSum_def]
    simp_rw [← sumMass_def]
    change (∑' k : ℤ, w k) = _
    rw [tsum_congr hpt, hs_bulk.tsum_add ((hs_n.indicator _).add (hs_n.indicator _)),
      (hs_n.indicator _).tsum_add (hs_n.indicator _), ← add_assoc]
  have hIcc_union : Finset.Icc 1 ((η - 2) / 2) =
      Finset.Icc 1 ((s - 2) / 2) ∪ tailPolyIdx := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, tailPolyIdx]
    have : (s - 2) / 2 ≤ (η - 2) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hs_le_η 2)
    omega
  have hIcc_disj : Disjoint (Finset.Icc 1 ((s - 2) / 2)) tailPolyIdx := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc, tailPolyIdx] at hj1 hj2; omega
  have hpoly_eq : (∑ j ∈ Finset.Icc 1 ((η - 2) / 2),
      bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))) =
      (∑ j ∈ Finset.Icc 1 ((s - 2) / 2), bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))) +
        ∑ j ∈ tailPolyIdx, bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)) := by
    rw [hIcc_union, Finset.sum_union hIcc_disj]
  have hlow_nn : 0 ≤ ∑' k : ℤ,
      Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k :=
    tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ hw_nn j) k
  have hup_nn : 0 ≤ ∑' k : ℤ,
      Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k} w k :=
    tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ hw_nn j) k
  have htri : |renyiSumA P X a h n α -
      (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2), bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))| ≤
      |latticeBulkSum (normalizedSumLaw P X n) a h η n α -
        (1 + ∑ j ∈ Finset.Icc 1 ((η - 2) / 2),
          bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))| +
      (∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k) +
      (∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k} w k) +
      |∑ j ∈ tailPolyIdx, bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))| := by
    rw [hA_decomp, hpoly_eq]
    set B_sum := latticeBulkSum (normalizedSumLaw P X n) a h η n α
    set L_sum := ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k
    set U_sum := ∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k} w k
    set P_s := ∑ j ∈ Finset.Icc 1 ((s - 2) / 2), bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))
    set P_t := ∑ j ∈ tailPolyIdx, bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))
    have hrew : B_sum + L_sum + U_sum - (1 + P_s) =
        (B_sum - (1 + (P_s + P_t))) + L_sum + U_sum + P_t := by ring
    rw [hrew]
    calc |(B_sum - (1 + (P_s + P_t))) + L_sum + U_sum + P_t|
        ≤ |(B_sum - (1 + (P_s + P_t))) + L_sum + U_sum| + |P_t| := abs_add_le _ _
      _ ≤ (|(B_sum - (1 + (P_s + P_t))) + L_sum| + |U_sum|) + |P_t| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((|B_sum - (1 + (P_s + P_t))| + |L_sum|) + |U_sum|) + |P_t| := by
          gcongr; exact abs_add_le _ _
      _ = |B_sum - (1 + (P_s + P_t))| + L_sum + U_sum + |P_t| := by
          rw [abs_of_nonneg hlow_nn, abs_of_nonneg hup_nn]
  calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α -
          (1 + ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
            bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))|
      ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          (|latticeBulkSum (normalizedSumLaw P X n) a h η n α -
            (1 + ∑ j ∈ Finset.Icc 1 ((η - 2) / 2),
              bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ)))| +
          (∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -bulkRadiusM η n} w k) +
          (∑' k : ℤ, Set.indicator {k : ℤ | bulkRadiusM η n < latticePoint a h n k} w k) +
          |∑ j ∈ tailPolyIdx, bulkExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))|) :=
        mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = _ := by dsimp only [w]; ring

/-- Convergence `A_{n,α} → 1` under the sufficiency conditions of `thm:main`. -/
theorem tendsto_renyiSumA_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) :
    Tendsto (fun n : ℕ ↦ renyiSumA P X a h n α) atTop (𝓝 1) := by
  have hexp3 := renyiSumA_asymptotic_expansion hα hβ hn₀ h_indep hX h_law hmax
    hmean hvar h_div h_subG (s := 3) le_rfl
  simp only [show (3 - 2) / 2 = 0 from rfl, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
    Finset.sum_empty, add_zero] at hexp3
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp3
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 2) := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.one_le_rpow hn1_r (by norm_num)
  exact le_mul_of_one_le_left (abs_nonneg _) h1

end Papers.arxiv_2608_16144

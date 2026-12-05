module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27129.BranchingOperator
public import Papers.arxiv_2610_27129.GreenFunction
public import Papers.arxiv_2610_27129.NestedWalk

import Papers.arxiv_2610_27129.CubeIntegral
import Papers.arxiv_2610_27129.HeavyTailSymbol

/-!
# Heavy-Tail Green's Function Criteria and Dimension Monotonicity

This module establishes the recurrence and transience criteria for the diagonal Green's function
`G_λ(d, 0)` under regular heavy-tailed jump intensities, together with general dimension
monotonicity for `G_0(d, 0)`, the critical source intensity `β_c(d)`, and the principal positive
eigenvalue `λ_0(d, β)` of the single-source branching random walk evolution operator on increasing
nested lattice-consistent families of random walks, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_27129.tendsto_greenFunctionZero_nhdsWithin_zero_of_hasHeavyTail`,
  `Papers.arxiv_2610_27129.greenFunctionAtZero_eq_top_of_hasHeavyTail`,
  `Papers.arxiv_2610_27129.criticalIntensity_eq_zero_of_hasHeavyTail`: heavy-tail recurrence
  `G_λ(1, 0) → ∞` as `λ → 0⁺` (`G_0(1, 0) = ∞`, `β_c = 0`) in dimension `d = 1` for `α ∈ [1, 2)`.
- `Papers.arxiv_2610_27129.greenFunctionAtZero_lt_top_of_hasHeavyTail`,
  `Papers.arxiv_2610_27129.exists_tendsto_greenFunctionZero_of_hasHeavyTail`,
  `Papers.arxiv_2610_27129.criticalIntensity_pos_of_hasHeavyTail`: heavy-tail transience
  `G_0(d, 0) < ∞` and `β_c > 0` for `d = 1, α ∈ (0, 1)` and for `d ≥ 2, α ∈ (0, 2)`.
- `Papers.arxiv_2610_27129.greenFunctionAtZero_antitone_dim`,
  `Papers.arxiv_2610_27129.criticalIntensity_mono_dim`,
  `Papers.arxiv_2610_27129.principalEigenvalue_strictAnti_step`,
  `Papers.arxiv_2610_27129.principalEigenvalue_strictAnti_dim`: dimension monotonicity of
  `G_0(d, 0)`, `β_c(d)`, and strict monotonic decrease of `λ_0(d, β)` in `d`.
- `Papers.arxiv_2610_27129.supercritical_dim_trichotomy`,
  `Papers.arxiv_2610_27129.theorem_T6_finite_cutoff`,
  `Papers.arxiv_2610_27129.theorem_T6_of_tendsto_greenFunctionAtZero_zero`: trichotomy of
  supercritical dimensions and sharp finite-cutoff characterization for `λ_0(d, β)`.
- `Papers.arxiv_2610_27129.corollary_C1_existsUnique`,
  `Papers.arxiv_2610_27129.corollary_C1_ineq_and_tendsto`: finite-variance existence and
  small-intensity convergence `λ_0(1, β) - λ_0(2, β) → 0` as `β → 0⁺`.
- `Papers.arxiv_2610_27129.corollary_C2_recurrent`,
  `Papers.arxiv_2610_27129.corollary_C2_transient`: corrected heavy-tail dichotomy between
  unconditional existence for `d = 1, α ∈ [1, 2)` and threshold existence in transient regimes.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129v1`):
  - Section 3 (lines 440–444): heavy-tail Green's function divergence and finiteness
    criteria.
  - Section 5 (Theorem 4, Eq. (13)): dimension
    monotonicity of `λ_0(d, β)`, supercritical dimension trichotomy, and finite-cutoff existence.
  - Section 5 (Corollary 1): dimensions `d = 1, 2` under finite variance
    and `lim_{β → 0⁺} (λ_0(1, β) - λ_0(2, β)) = 0`.
  - Section 5 (Corollary 2): heavy-tail existence regimes.

## Formalization notes

- In Theorem 4, existence of a finite dimension cutoff `d(β)` requires `β_c(1) < β`
  together with a condition ensuring `β ≤ β_c(d)` for some `d ≥ 1` (for example `G_0(d, 0) → 0`
  as `d → ∞`). `supercritical_dim_trichotomy`, `theorem_T6_finite_cutoff`, and
  `theorem_T6_of_tendsto_greenFunctionAtZero_zero` record the complete trichotomy and sharp
  finite-cutoff characterization.
- In Corollary 2, the stated parameter range `α ∈ [0, 1)` for `d = 1` swaps the
  recurrent and transient regimes (whereas Section 3 and the proof of Corollary
  2 identify `α ∈ [1, 2)` as the recurrent regime). `corollary_C2_recurrent` and
  `corollary_C2_transient` formalize the corrected ranges.
-/

public section

namespace Papers.arxiv_2610_27129

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Real

/-! ### Heavy-Tail Green's Function Divergence and Finiteness Criteria -/

section HeavyTailGreenCriteria

private lemma integrableOn_inv_sub_fourierSymbol {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) (fourierCube d) := by
  refine ContinuousOn.integrableOn_compact (isCompact_fourierCube d)
    (Continuous.continuousOn ?_)
  refine (continuous_const.sub (continuous_fourierSymbol hA)).inv₀ fun θ ↦ ?_
  simp only [Pi.sub_apply]
  linarith [fourierSymbol_nonpos hA θ]

/-- Recurrence under regular heavy tails in dimension `d = 1` for `α ∈ [1, 2)`:
`G_λ(1, 0) → ∞` as `λ → 0⁺`. -/
theorem tendsto_greenFunctionZero_nhdsWithin_zero_of_hasHeavyTail
    {d : ℕ} (hd : d = 1) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) (hα : α ∈ Set.Ico 1 2) :
    Filter.Tendsto (greenFunctionZero A) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  obtain ⟨_, C, _, hC_pos, hbounds⟩ := fourierSymbol_bounds_of_hasHeavyTail hA hHT
  have hd1 : 1 ≤ d := by omega
  have hα_pos : 0 < α := by linarith [hα.1]
  have hds : (d : ℝ) ≤ α := by
    rw [hd, Nat.cast_one]
    exact hα.1
  have hlim := tendsto_integral_inv_add_realNormSq_rpow_atTop hd1 hα_pos hds hC_pos
  have hconst_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ)) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  have hlim_scaled :
      Filter.Tendsto (fun lam : ℝ ↦
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ θ in fourierCube d, (lam + C * realNormSq θ ^ (α / 2))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hconst_pos hlim
  refine tendsto_atTop_mono' _ ?_ hlim_scaled
  rw [Filter.EventuallyLE, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := hlam
  rw [greenFunctionZero_def, cubeAvg_def]
  refine mul_le_mul_of_nonneg_left ?_ hconst_pos.le
  have hcont_rns : Continuous (fun θ : Fin d → ℝ ↦ realNormSq θ) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2
  have hcont_pow : Continuous (fun θ : Fin d → ℝ ↦ realNormSq θ ^ (α / 2)) :=
    hcont_rns.rpow_const fun _ ↦ Or.inr (by positivity)
  have hint1 : IntegrableOn
      (fun θ : Fin d → ℝ ↦ (lam + C * realNormSq θ ^ (α / 2))⁻¹) (fourierCube d) := by
    refine ContinuousOn.integrableOn_compact (isCompact_fourierCube d)
      (Continuous.continuousOn ?_)
    refine (continuous_const.add (continuous_const.mul hcont_pow)).inv₀ fun θ ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    have hnn : 0 ≤ C * realNormSq θ ^ (α / 2) :=
      mul_nonneg hC_pos.le (Real.rpow_nonneg (realNormSq_nonneg θ) _)
    linarith
  have hint2 := integrableOn_inv_sub_fourierSymbol hA hlam_pos
  refine setIntegral_mono_on hint1 hint2 (measurableSet_fourierCube d) fun θ hθ ↦ ?_
  have hupper := (hbounds θ (mem_fourierCube_iff.mp hθ)).2
  have hdenom_pos : 0 < lam - fourierSymbol A θ := by
    linarith [fourierSymbol_nonpos hA θ]
  have hdenom_le : lam - fourierSymbol A θ ≤ lam + C * realNormSq θ ^ (α / 2) := by
    rw [realNormSq_def]
    linarith
  exact inv_anti₀ hdenom_pos hdenom_le

/-- Divergence `G_0(1, 0) = ∞` under regular heavy tails in dimension `d = 1` for
`α ∈ [1, 2)`. -/
theorem greenFunctionAtZero_eq_top_of_hasHeavyTail
    {d : ℕ} (hd : d = 1) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) (hα : α ∈ Set.Ico 1 2) :
    greenFunctionAtZero A = ⊤ :=
  (greenFunctionAtZero_eq_top_iff_tendsto_atTop hA).mpr
    (tendsto_greenFunctionZero_nhdsWithin_zero_of_hasHeavyTail hd hA hHT hα)

/-- Vanishing of the critical source intensity `β_c = 0` under regular heavy tails in dimension
`d = 1` for `α ∈ [1, 2)`. -/
theorem criticalIntensity_eq_zero_of_hasHeavyTail
    {d : ℕ} (hd : d = 1) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) (hα : α ∈ Set.Ico 1 2) :
    criticalIntensity A = 0 :=
  (criticalIntensity_eq_zero_iff hA).mpr
    (greenFunctionAtZero_eq_top_of_hasHeavyTail hd hA hHT hα)

/-- Transience `G_0(d, 0) < ∞` under regular heavy tails for `d = 1, α ∈ (0, 1)` and for
`d ≥ 2, α ∈ (0, 2)`. -/
theorem greenFunctionAtZero_lt_top_of_hasHeavyTail
    {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H)
    (hcase : (d = 1 ∧ α ∈ Set.Ioo 0 1) ∨ (2 ≤ d ∧ α ∈ Set.Ioo 0 2)) :
    greenFunctionAtZero A < ⊤ := by
  obtain ⟨c, _, hc_pos, _, hbounds⟩ := fourierSymbol_bounds_of_hasHeavyTail hA hHT
  have hd1 : 1 ≤ d := hA.one_le_dim
  have hα_pos : 0 < α := by
    rcases hcase with ⟨_, hα⟩ | ⟨_, hα⟩ <;> exact hα.1
  have hαd : α < (d : ℝ) := by
    rcases hcase with ⟨rfl, hα⟩ | ⟨hd2, hα⟩
    · simpa using hα.2
    · exact hα.2.trans_le (by exact_mod_cast hd2)
  have hint_dom : IntegrableOn
      (fun θ : Fin d → ℝ ↦ c⁻¹ * realNormSq θ ^ (-(α / 2))) (fourierCube d) :=
    (integrableOn_realNormSq_rpow_fourierCube hd1 hα_pos hαd).const_mul c⁻¹
  let M : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ θ in fourierCube d, c⁻¹ * realNormSq θ ^ (-(α / 2))
  have hbdd : ∀ lam : ℝ, 0 < lam → greenFunctionZero A lam ≤ M := by
    intro lam hlam
    rw [greenFunctionZero_def, cubeAvg_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Real.two_pi_pos.le _)
    have hint_g := integrableOn_inv_sub_fourierSymbol hA hlam
    have hae_ne : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      exact ae_iff.mpr (by simp)
    refine integral_mono_ae hint_g hint_dom
      ((ae_restrict_iff' (measurableSet_fourierCube d)).mpr (hae_ne.mono fun θ hne hθ ↦ ?_))
    have hrns_pos : 0 < realNormSq θ := by
      have hex : ∃ i : Fin d, θ i ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      rcases hex with ⟨i, hi⟩
      rw [realNormSq_def]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i))
    have hpow_neg : realNormSq θ ^ (-(α / 2)) = (realNormSq θ ^ (α / 2))⁻¹ :=
      Real.rpow_neg hrns_pos.le (α / 2)
    dsimp only
    rw [hpow_neg, ← mul_inv_rev, mul_comm (realNormSq θ ^ (α / 2)) c]
    have hlo : c * realNormSq θ ^ (α / 2) ≤ lam - fourierSymbol A θ := by
      have h1 := (hbounds θ (mem_fourierCube_iff.mp hθ)).1
      rw [realNormSq_def]
      linarith
    exact inv_anti₀ (mul_pos hc_pos (Real.rpow_pos_of_pos hrns_pos _)) hlo
  have hsup_le : greenFunctionAtZero A ≤ ENNReal.ofReal M :=
    iSup₂_le fun lam hlam ↦ ENNReal.ofReal_le_ofReal (hbdd lam hlam)
  exact hsup_le.trans_lt ENNReal.ofReal_lt_top

/-- Convergence of `G_λ(d, 0)` as `λ → 0⁺` to a finite positive limit under regular heavy tails
for `d = 1, α ∈ (0, 1)` and for `d ≥ 2, α ∈ (0, 2)`. -/
theorem exists_tendsto_greenFunctionZero_of_hasHeavyTail
    {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H)
    (hcase : (d = 1 ∧ α ∈ Set.Ioo 0 1) ∨ (2 ≤ d ∧ α ∈ Set.Ioo 0 2)) :
    ∃ G0 > 0, Filter.Tendsto (greenFunctionZero A) (nhdsWithin 0 (Set.Ioi 0)) (nhds G0) :=
  (greenFunctionAtZero_lt_top_iff_exists_tendsto_nhds hA).mp
    (greenFunctionAtZero_lt_top_of_hasHeavyTail hA hHT hcase)

/-- Strict positivity of the critical source intensity `0 < β_c` under regular heavy tails for
`d = 1, α ∈ (0, 1)` and for `d ≥ 2, α ∈ (0, 2)`. -/
theorem criticalIntensity_pos_of_hasHeavyTail
    {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H)
    (hcase : (d = 1 ∧ α ∈ Set.Ioo 0 1) ∨ (2 ≤ d ∧ α ∈ Set.Ioo 0 2)) :
    0 < criticalIntensity A := by
  have hlt := greenFunctionAtZero_lt_top_of_hasHeavyTail hA hHT hcase
  have hne : criticalIntensity A ≠ 0 :=
    fun h ↦ hlt.ne ((criticalIntensity_eq_zero_iff hA).mp h)
  exact lt_of_le_of_ne (criticalIntensity_nonneg A) hne.symm

end HeavyTailGreenCriteria

/-! ### Dimension Monotonicity and Supercritical Cutoff Trichotomy -/

section DimensionMonotonicity

private lemma greenFunctionAtZero_antitone_step
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A) {d : ℕ} (hd : 1 ≤ d)
    (hAd : IsLatticeRateMatrix (A d)) (hAd1 : IsLatticeRateMatrix (A (d + 1))) :
    greenFunctionAtZero (A (d + 1)) ≤ greenFunctionAtZero (A d) := by
  rw [greenFunctionAtZero_def, greenFunctionAtZero_def]
  refine iSup₂_le fun lam hlam ↦ ?_
  exact (ENNReal.ofReal_le_ofReal
    (greenFunctionZero_antitone_dim hinc hd hAd hAd1 hlam)).trans
    (le_iSup₂_of_le lam hlam le_rfl)

/-- Antitonicity of `G_0(d, 0)` with respect to the lattice dimension `d` for an increasing nested
lattice-consistent family of random walks. -/
theorem greenFunctionAtZero_antitone_dim
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d))
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    greenFunctionAtZero (A d₂) ≤ greenFunctionAtZero (A d₁) := by
  induction d₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk1 : 1 ≤ k := hd₁.trans hk
    exact (greenFunctionAtZero_antitone_step hinc hk1 (hmat k hk1)
      (hmat (k + 1) (by omega))).trans ih

/-- Monotonicity of the critical source intensity `β_c(d)` with respect to the lattice dimension
`d` for an increasing nested lattice-consistent family of random walks. -/
theorem criticalIntensity_mono_dim
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d))
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    criticalIntensity (A d₁) ≤ criticalIntensity (A d₂) := by
  by_contra! hlt
  have hβ : 0 < criticalIntensity (A d₁) := lt_of_le_of_lt (criticalIntensity_nonneg _) hlt
  have h1 : ENNReal.ofReal (criticalIntensity (A d₁))⁻¹ < greenFunctionAtZero (A d₂) :=
    (criticalIntensity_lt_iff (hmat d₂ (hd₁.trans hle)) hβ).mp hlt
  have h2 : ENNReal.ofReal (criticalIntensity (A d₁))⁻¹ < greenFunctionAtZero (A d₁) :=
    h1.trans_le (greenFunctionAtZero_antitone_dim hinc hmat hd₁ hle)
  exact lt_irrefl _ ((criticalIntensity_lt_iff (hmat d₁ hd₁) hβ).mpr h2)

private lemma principalEigenvalue_strictAnti_step_of_matrices
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A) {d : ℕ} (hd : 1 ≤ d)
    (hAd : IsLatticeRateMatrix (A d)) (hAd1 : IsLatticeRateMatrix (A (d + 1)))
    {β : ℝ} (hβ : 0 < β) (hsuper1 : criticalIntensity (A (d + 1)) < β) :
    criticalIntensity (A d) < β ∧
      principalEigenvalue (A (d + 1)) β < principalEigenvalue (A d) β := by
  have hsuper0 : criticalIntensity (A d) < β := by
    have hlt1 := (criticalIntensity_lt_iff hAd1 hβ).mp hsuper1
    have hlt0 := hlt1.trans_le (greenFunctionAtZero_antitone_step hinc hd hAd hAd1)
    exact (criticalIntensity_lt_iff hAd hβ).mpr hlt0
  refine ⟨hsuper0, ?_⟩
  have hspec1 := principalEigenvalue_spec hAd1 hβ hsuper1
  have hspec0 := principalEigenvalue_spec hAd hβ hsuper0
  have hG_lt : greenFunctionZero (A (d + 1)) (principalEigenvalue (A (d + 1)) β) <
      greenFunctionZero (A d) (principalEigenvalue (A (d + 1)) β) :=
    greenFunctionZero_strictAnti_dim hinc hd hAd hAd1 hspec1.1
  rw [hspec1.2, ← hspec0.2] at hG_lt
  by_contra! hle
  have hanti := (greenFunctionZero_strictAntiOn hAd).antitoneOn hspec0.1 hspec1.1 hle
  linarith

/-- One-step strict decrease `λ_0(d + 1, β) < λ_0(d, β)` of the principal positive eigenvalue with
respect to lattice dimension whenever dimension `d + 1` is supercritical. -/
theorem principalEigenvalue_strictAnti_step
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d))
    {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hsuper : criticalIntensity (A (d + 1)) < β) :
    criticalIntensity (A d) < β ∧
      principalEigenvalue (A (d + 1)) β < principalEigenvalue (A d) β :=
  principalEigenvalue_strictAnti_step_of_matrices hinc hd (hmat d hd)
    (hmat (d + 1) (by omega)) hβ hsuper

/-- Strict dimension monotonicity and range bounds
`0 < λ_0(d₂, β) < λ_0(d₁, β) < β` for `1 ≤ d₁ < d₂` whenever dimension `d₂` is supercritical. -/
theorem principalEigenvalue_strictAnti_dim
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d))
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) {β : ℝ} (hβ : 0 < β)
    (hsuper : criticalIntensity (A d₂) < β) :
    0 < principalEigenvalue (A d₂) β ∧
      principalEigenvalue (A d₂) β < principalEigenvalue (A d₁) β ∧
      principalEigenvalue (A d₁) β < β := by
  have hd₂ : 1 ≤ d₂ := by omega
  have hpos : 0 < principalEigenvalue (A d₂) β :=
    principalEigenvalue_pos (hmat d₂ hd₂) hβ hsuper
  have hsuper₁ : criticalIntensity (A d₁) < β :=
    (criticalIntensity_mono_dim hinc hmat hd₁ hlt.le).trans_lt hsuper
  have hlt_β : principalEigenvalue (A d₁) β < β :=
    principalEigenvalue_lt (hmat d₁ hd₁) hβ hsuper₁
  have hchain : ∀ k : ℕ, d₁ + 1 ≤ k → criticalIntensity (A k) < β →
      principalEigenvalue (A k) β < principalEigenvalue (A d₁) β := by
    intro k hsucc
    induction k, hsucc using Nat.le_induction with
    | base =>
      intro hsuper'
      exact (principalEigenvalue_strictAnti_step hinc hmat hd₁ hβ hsuper').2
    | succ m hm ih =>
      intro hsuper'
      have hm1 : 1 ≤ m := by omega
      have hstep := principalEigenvalue_strictAnti_step hinc hmat hm1 hβ hsuper'
      exact hstep.2.trans (ih hstep.1)
  exact ⟨hpos, hchain d₂ hlt hsuper, hlt_β⟩

/-- Complete trichotomy of supercritical dimensions for an increasing nested lattice-consistent
family of random walks: for any threshold `β`, either no dimension `d ≥ 1` is supercritical, or
there exists a unique finite cutoff `d_β ≥ 1` separating supercritical dimensions `1 ≤ d ≤ d_β`
from non-supercritical dimensions `d > d_β`, or every dimension `d ≥ 1` is supercritical. -/
theorem supercritical_dim_trichotomy
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d)) (β : ℝ) :
    (∀ d ≥ 1, β ≤ criticalIntensity (A d)) ∨
      (∃! dβ : ℕ, 1 ≤ dβ ∧
        (∀ d ∈ Set.Icc 1 dβ, criticalIntensity (A d) < β) ∧
        (∀ d > dβ, β ≤ criticalIntensity (A d))) ∨
      (∀ d ≥ 1, criticalIntensity (A d) < β) := by
  classical
  by_cases hsuper : ∃ d ≥ 1, criticalIntensity (A d) < β
  · by_cases hcut : ∃ d ≥ 1, β ≤ criticalIntensity (A d)
    · right
      left
      let dFail : ℕ := Nat.find hcut
      have hdFail_spec : 1 ≤ dFail ∧ β ≤ criticalIntensity (A dFail) := Nat.find_spec hcut
      obtain ⟨dOk, hdOk1, hltOk⟩ := hsuper
      have h1_lt : criticalIntensity (A 1) < β :=
        (criticalIntensity_mono_dim hinc hmat le_rfl hdOk1).trans_lt hltOk
      have hdFail_ne1 : dFail ≠ 1 := by
        intro h1
        rw [h1] at hdFail_spec
        linarith [hdFail_spec.2]
      have hdFail_ge2 : 2 ≤ dFail := by omega
      refine ⟨dFail - 1, ⟨by omega, ?_, ?_⟩, ?_⟩
      · rintro d ⟨hd1, hd2⟩
        have hlt_fail : d < dFail := by omega
        have hnot := Nat.find_min hcut hlt_fail
        push Not at hnot
        exact hnot hd1
      · intro d hd
        have hle_d : dFail ≤ d := by omega
        exact hdFail_spec.2.trans (criticalIntensity_mono_dim hinc hmat hdFail_spec.1 hle_d)
      · rintro d' ⟨hd'1, hlt', hge'⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbad1 : β ≤ criticalIntensity (A (dFail - 1)) := hge' (dFail - 1) hlt
          have hbad2 : criticalIntensity (A (dFail - 1)) < β := by
            have hlt_fail : dFail - 1 < dFail := by omega
            have hnot := Nat.find_min hcut hlt_fail
            push Not at hnot
            exact hnot (by omega)
          linarith
        · have hbad1 : β ≤ criticalIntensity (A d') :=
            hdFail_spec.2.trans (criticalIntensity_mono_dim hinc hmat hdFail_spec.1 (by omega))
          have hbad2 : criticalIntensity (A d') < β := hlt' d' ⟨hd'1, le_rfl⟩
          linarith
    · right
      right
      push Not at hcut
      exact hcut
  · left
    push Not at hsuper
    exact hsuper

private lemma exists_greenFunctionZero_eq_inv_iff {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β : ℝ} (hβ : 0 < β) :
    (∃ lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹) ↔ criticalIntensity A < β := by
  rw [← existsUnique_greenFunctionZero_eq_inv_iff hA hβ]
  constructor
  · rintro ⟨lam, hlam, hG⟩
    exact ⟨lam, ⟨hlam, hG⟩, fun lam' ⟨hlam', hG'⟩ ↦
      (greenFunctionZero_strictAntiOn hA).injOn hlam' hlam (hG'.trans hG.symm)⟩
  · exact ExistsUnique.exists

/-- Sharp finite-cutoff characterization for increasing nested lattice-consistent random walks:
when `β > β_c(1)` and `β ≤ β_c(d)` for some `d ≥ 1`, there exists a unique integer `d_β ≥ 1` such
that `G_λ(d, 0) = β⁻¹` has a unique positive solution `λ_0(d, β) ∈ (0, β)` for `1 ≤ d ≤ d_β`, has
no positive solution for `d > d_β`, and `d ↦ λ_0(d, β)` is strictly decreasing on `[1, d_β]`. -/
theorem theorem_T6_finite_cutoff
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d))
    {β : ℝ} (hβ : 0 < β) (h1 : criticalIntensity (A 1) < β)
    (hcut : ∃ d ≥ 1, β ≤ criticalIntensity (A d)) :
    ∃! dβ : ℕ, 1 ≤ dβ ∧
      (∀ d ∈ Set.Icc 1 dβ,
        (∃! lam : ℝ, 0 < lam ∧ greenFunctionZero (A d) lam = β⁻¹) ∧
          principalEigenvalue (A d) β ∈ Set.Ioo 0 β) ∧
      (∀ d > dβ, ¬ ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero (A d) lam = β⁻¹) ∧
      StrictAntiOn (fun d ↦ principalEigenvalue (A d) β) (Set.Icc 1 dβ) := by
  rcases supercritical_dim_trichotomy hinc hmat β with hnone | hmid | hall
  · exfalso
    linarith [hnone 1 le_rfl]
  · rcases hmid with ⟨dβ, ⟨hdβ1, hlt_dβ, hge_dβ⟩, huniq⟩
    refine ⟨dβ, ⟨hdβ1, ?_, ?_, ?_⟩, ?_⟩
    · intro d hd
      have hAd := hmat d hd.1
      have hsuper := hlt_dβ d hd
      exact ⟨(existsUnique_greenFunctionZero_eq_inv_iff hAd hβ).mpr hsuper,
        ⟨principalEigenvalue_pos hAd hβ hsuper, principalEigenvalue_lt hAd hβ hsuper⟩⟩
    · intro d hd
      have hAd := hmat d (by omega)
      rw [exists_greenFunctionZero_eq_inv_iff hAd hβ]
      exact not_lt.mpr (hge_dβ d hd)
    · intro d₁ hd₁ d₂ hd₂ hlt
      exact (principalEigenvalue_strictAnti_dim hinc hmat hd₁.1 hlt hβ (hlt_dβ d₂ hd₂)).2.1
    · rintro d' ⟨hd'1, hsol', hnosol', _⟩
      refine huniq d' ⟨hd'1, ?_, ?_⟩
      · intro d hd
        exact (existsUnique_greenFunctionZero_eq_inv_iff (hmat d hd.1) hβ).mp (hsol' d hd).1
      · intro d hd
        have hnot := hnosol' d hd
        rw [exists_greenFunctionZero_eq_inv_iff (hmat d (by omega)) hβ, not_lt] at hnot
        exact hnot
  · exfalso
    obtain ⟨d, hd1, hge⟩ := hcut
    linarith [hall d hd1]

/-- Finite-cutoff existence and strict dimension monotonicity of `λ_0(d, β)` under the natural
asymptotic transience condition `G_0(d, 0) → 0` as `d → ∞` together with `β > β_c(1)`. -/
theorem theorem_T6_of_tendsto_greenFunctionAtZero_zero
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hmat : ∀ d, 1 ≤ d → IsLatticeRateMatrix (A d))
    (htend : Filter.Tendsto (fun d ↦ greenFunctionAtZero (A d)) Filter.atTop (nhds 0))
    {β : ℝ} (hβ : 0 < β) (h1 : criticalIntensity (A 1) < β) :
    ∃! dβ : ℕ, 1 ≤ dβ ∧
      (∀ d ∈ Set.Icc 1 dβ,
        (∃! lam : ℝ, 0 < lam ∧ greenFunctionZero (A d) lam = β⁻¹) ∧
          principalEigenvalue (A d) β ∈ Set.Ioo 0 β) ∧
      (∀ d > dβ, ¬ ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero (A d) lam = β⁻¹) ∧
      StrictAntiOn (fun d ↦ principalEigenvalue (A d) β) (Set.Icc 1 dβ) := by
  have hpos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal β⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr hβ)
  have hev : ∀ᶠ d : ℕ in Filter.atTop,
      1 ≤ d ∧ greenFunctionAtZero (A d) < ENNReal.ofReal β⁻¹ :=
    (Filter.eventually_ge_atTop 1).and (htend.eventually (Iio_mem_nhds hpos_enn))
  obtain ⟨d, hd1, hlt⟩ := hev.exists
  have hge : β ≤ criticalIntensity (A d) := by
    by_contra! hsuper
    exact lt_asymm hlt ((criticalIntensity_lt_iff (hmat d hd1) hβ).mp hsuper)
  exact theorem_T6_finite_cutoff hinc hmat hβ h1 ⟨d, hd1, hge⟩

end DimensionMonotonicity

/-! ### Finite-Variance Low-Dimensional Existence and Small-Intensity Limit -/

section FiniteVarianceCorollary

/-- Under finite jump variance in dimensions `d = 1` and `d = 2`, the eigenvalue equation
`G_λ(d, 0) = β⁻¹` has a unique positive solution for every `β > 0`. -/
theorem corollary_C1_existsUnique
    {d : ℕ} (hd : d = 1 ∨ d = 2) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (hvar : HasFiniteJumpVariance A)
    {β : ℝ} (hβ : 0 < β) :
    ∃! lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹ := by
  have hcrit : criticalIntensity A = 0 :=
    (criticalIntensity_eq_zero_iff hA).mpr
      (greenFunctionAtZero_eq_top_of_hasFiniteJumpVariance hd hA hvar)
  exact (existsUnique_greenFunctionZero_eq_inv_iff hA hβ).mpr (by linarith)

/-- For an increasing nested lattice-consistent walk with finite jump variance in dimensions `1`
and `2`, the principal eigenvalues satisfy `0 < λ_0(2, β) < λ_0(1, β) < β` for all `β > 0` and
their gap vanishes as `β → 0⁺`. -/
theorem corollary_C1_ineq_and_tendsto
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    (hA1 : IsLatticeRateMatrix (A 1)) (hA2 : IsLatticeRateMatrix (A 2))
    (hvar1 : HasFiniteJumpVariance (A 1)) (hvar2 : HasFiniteJumpVariance (A 2)) :
    (∀ β > 0,
        0 < principalEigenvalue (A 2) β ∧
          principalEigenvalue (A 2) β < principalEigenvalue (A 1) β ∧
          principalEigenvalue (A 1) β < β) ∧
      Filter.Tendsto (fun β ↦ principalEigenvalue (A 1) β - principalEigenvalue (A 2) β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcrit1 : criticalIntensity (A 1) = 0 :=
    (criticalIntensity_eq_zero_iff hA1).mpr
      (greenFunctionAtZero_eq_top_of_hasFiniteJumpVariance (Or.inl rfl) hA1 hvar1)
  have hcrit2 : criticalIntensity (A 2) = 0 :=
    (criticalIntensity_eq_zero_iff hA2).mpr
      (greenFunctionAtZero_eq_top_of_hasFiniteJumpVariance (Or.inr rfl) hA2 hvar2)
  have hineq : ∀ β > 0,
      0 < principalEigenvalue (A 2) β ∧
        principalEigenvalue (A 2) β < principalEigenvalue (A 1) β ∧
        principalEigenvalue (A 1) β < β := by
    intro β hβ
    have hsuper1 : criticalIntensity (A 1) < β := by linarith
    have hsuper2 : criticalIntensity (A 2) < β := by linarith
    have hstep :=
      principalEigenvalue_strictAnti_step_of_matrices hinc le_rfl hA1 hA2 hβ hsuper2
    exact ⟨principalEigenvalue_pos hA2 hβ hsuper2, hstep.2,
      principalEigenvalue_lt hA1 hβ hsuper1⟩
  refine ⟨hineq, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun β hβ ↦ by
      linarith [(hineq β hβ).2.1]
  · exact eventually_nhdsWithin_of_forall fun β hβ ↦ by
      dsimp only [id_eq]
      linarith [(hineq β hβ).1, (hineq β hβ).2.2]

end FiniteVarianceCorollary

/-! ### Heavy-Tail Supercriticality Dichotomy -/

section HeavyTailCorollary

/-- In the recurrent heavy-tail regime (`d = 1` and `α ∈ [1, 2)`), the eigenvalue equation
`G_λ(1, 0) = β⁻¹` has a unique positive solution for every `β > 0`. -/
theorem corollary_C2_recurrent
    {d : ℕ} (hd : d = 1) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H)
    (hα : α ∈ Set.Ico 1 2) {β : ℝ} (hβ : 0 < β) :
    ∃! lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹ := by
  have hcrit := criticalIntensity_eq_zero_of_hasHeavyTail hd hA hHT hα
  exact (existsUnique_greenFunctionZero_eq_inv_iff hA hβ).mpr (by linarith)

/-- In the transient heavy-tail regimes (`d = 1, α ∈ (0, 1)` and `d ≥ 2, α ∈ (0, 2)`), one has
`G_0(d, 0) < ∞` and `β_c > 0`, and for every `β > 0` the eigenvalue equation `G_λ(d, 0) = β⁻¹`
has a unique positive solution if and only if `β⁻¹ < G_0(d, 0)` (equivalently, if and only if
`β⁻¹ < G_λ(d, 0)` for some `λ > 0`). -/
theorem corollary_C2_transient
    {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H)
    (hcase : (d = 1 ∧ α ∈ Set.Ioo 0 1) ∨ (2 ≤ d ∧ α ∈ Set.Ioo 0 2)) :
    greenFunctionAtZero A < ⊤ ∧ 0 < criticalIntensity A ∧
      ∀ β > 0,
        ((∃! lam : ℝ, 0 < lam ∧ greenFunctionZero A lam = β⁻¹) ↔
          ENNReal.ofReal β⁻¹ < greenFunctionAtZero A) ∧
        (ENNReal.ofReal β⁻¹ < greenFunctionAtZero A ↔
          ∃ lam > 0, β⁻¹ < greenFunctionZero A lam) := by
  refine ⟨greenFunctionAtZero_lt_top_of_hasHeavyTail hA hHT hcase,
    criticalIntensity_pos_of_hasHeavyTail hA hHT hcase, fun β hβ ↦ ?_⟩
  exact ⟨(existsUnique_greenFunctionZero_eq_inv_iff hA hβ).trans (criticalIntensity_lt_iff hA hβ),
    (criticalIntensity_lt_iff hA hβ).symm.trans
      (criticalIntensity_lt_iff_exists_greenFunctionZero_gt hA hβ)⟩

end HeavyTailCorollary

end Papers.arxiv_2610_27129

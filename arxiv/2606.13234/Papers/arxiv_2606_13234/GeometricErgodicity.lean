module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.LyapunovParams
public import Papers.arxiv_2606_13234.Minorization
public import Papers.arxiv_2606_13234.QuantIFT
public import Papers.arxiv_2606_13234.SplittingSchemes

import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Invariance

/-!
# Uniform-in-Stepsize Geometric Ergodicity for `[SEBES]`

Proof of Theorem 4.1 (`sebes_geom_erg_thrm`, `main.tex:466-484`) establishing existence and
uniqueness of the invariant probability measure `μ_h` of `[SEBES]` for all `0 < h ≤ h₀` and
uniform-in-`h` exponential convergence in weighted total variation `L^∞_V` (Hairer–Mattingly
criterion on a fixed-time minorized skeleton `κ_h^(N * K_ε)` combined with the
skeleton-to-all-steps lift) for A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from
mixture distributions* (`arXiv:2606.13234v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13234.sebes_geom_erg_uniform`: uniform-in-`h` existence/uniqueness of `μ_h`,
  weighted-TV exponential decay `K * W(x, v) * exp(-n γ h)`, and `W`-integrability of `μ_h` with
  explicit Lyapunov parameters `(lyapA L κ φ lam, lyapB, lyapC L κ φ lam)`.
* `Papers.arxiv_2606_13234.sebes_geom_erg_thrm`: paper Theorem 4.1 statement for `[SEBES]`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 466–484): Theorem~\ref{sebes_geom_erg_thrm}.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2606_13234

section GeometricErgodicity

variable {d m : ℕ}

private lemma isSmallSetDoeblinMinorized_pow_succ {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S} {α : ℝ} {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C α ν) (M : ℕ) :
    ∃ ν' : Measure S, IsProbabilityMeasure ν' ∧
      IsSmallSetDoeblinMinorized (κ ^ (M + 1)) C α ν' := by
  rcases isSmallSetDoeblinMinorized_iff.mp hmin with ⟨hα0, hν_prob, hbound⟩
  let ν' : Measure S := (κ ^ M : Kernel S S) ∘ₘ ν
  have hν'_prob : IsProbabilityMeasure ν' := by
    change IsProbabilityMeasure (ν.bind (κ ^ M : Kernel S S)); infer_instance
  refine ⟨ν', hν'_prob, isSmallSetDoeblinMinorized_iff.mpr ⟨hα0, hν'_prob, fun x hx A hA ↦ ?_⟩⟩
  have hle_meas : ENNReal.ofReal α • ν ≤ κ x := Measure.le_iff.mpr fun B hB ↦ by
    simpa only [_root_.smul_apply, smul_eq_mul] using hbound x hx hB
  have hpow : (κ ^ (M + 1) : Kernel S S) = (κ ^ M : Kernel S S) ∘ₖ κ := pow_succ κ M
  rw [hpow, Kernel.comp_apply,
    Measure.bind_apply hA (κ ^ M : Kernel S S).aemeasurable,
    Measure.bind_apply hA (κ ^ M : Kernel S S).aemeasurable]
  calc ENNReal.ofReal α * ∫⁻ y, (κ ^ M) y A ∂ν
      = ∫⁻ y, (κ ^ M) y A ∂(ENNReal.ofReal α • ν) := by
          rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ y, (κ ^ M) y A ∂(κ x) := lintegral_mono' hle_meas le_rfl

private lemma kernel_invariant_of_pow_invariant_unique {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {N : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
    (hpow : (κ ^ N).Invariant μ)
    (huniq : ∀ π' : Measure S, IsProbabilityMeasure π' → (κ ^ N).Invariant π' → π' = μ) :
    κ.Invariant μ := by
  have hπ'_prob : IsProbabilityMeasure (κ ∘ₘ μ) := inferInstance
  have hcomm_k : κ ∘ₖ (κ ^ N : Kernel S S) = (κ ^ N : Kernel S S) ∘ₖ κ := by
    have h1 : (κ ^ (N + 1) : Kernel S S) = κ ∘ₖ (κ ^ N : Kernel S S) := pow_succ' κ N
    have h2 : (κ ^ (N + 1) : Kernel S S) = (κ ^ N : Kernel S S) ∘ₖ κ := pow_succ κ N
    exact h1.symm.trans h2
  have hcomm : κ ∘ₘ ((κ ^ N : Kernel S S) ∘ₘ μ) = (κ ^ N : Kernel S S) ∘ₘ (κ ∘ₘ μ) := by
    rw [Measure.comp_assoc, hcomm_k, ← Measure.comp_assoc]
  have hpow' : (κ ^ N).Invariant (κ ∘ₘ μ) := by
    change (κ ^ N : Kernel S S) ∘ₘ (κ ∘ₘ μ) = κ ∘ₘ μ
    rw [← hcomm, show (κ ^ N : Kernel S S) ∘ₘ μ = μ from hpow]
  exact huniq (κ ∘ₘ μ) hπ'_prob hpow'

private lemma kernel_pow_invariant_of_invariant {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {μ : Measure S} (hμ : κ.Invariant μ) (N : ℕ) :
    (κ ^ N).Invariant μ := by
  induction N with
  | zero =>
    change (κ ^ 0 : Kernel S S) ∘ₘ μ = μ; rw [pow_zero, Kernel.one_def, Measure.id_comp]
  | succ k ih =>
    change (κ ^ (k + 1) : Kernel S S) ∘ₘ μ = μ
    have h1 : (κ ^ (k + 1) : Kernel S S) = κ ∘ₖ (κ ^ k : Kernel S S) := pow_succ' κ k
    rw [h1, ← Measure.comp_assoc]
    change κ ∘ₘ ((κ ^ k : Kernel S S) ∘ₘ μ) = μ
    rw [show (κ ^ k : Kernel S S) ∘ₘ μ = μ from ih]
    exact hμ

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by simpa only [one_div, inv_inv] using h2_lt_e)

/-- **Uniform-in-`h` geometric ergodicity for `[SEBES]`** with explicit quadratic Lyapunov weights
`a = lyapA L κ φ lam`, `b = lyapB`, `c = lyapC L κ φ lam`: returns uniform constants `h₀, K, γ > 0`
and for each `0 < h ≤ h₀` the unique invariant probability measure `μ_h` of `sebesKernel`, with
both `weightedTVDist` exponential convergence and observable error bounds. -/
theorem sebes_geom_erg_uniform [NeZero m]
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {L Lq qBound κ ℓ φ lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hlam : LambdaCondition L κ φ lam) :
    let a : ℝ := lyapA L κ φ lam
    let b : ℝ := lyapB
    let c : ℝ := lyapC L κ φ lam
    ∃ h₀ K γ : ℝ,
      0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < K ∧ 0 < γ ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        let κ_h := sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h
        ∃ μ_h : Measure (RegimeState d m),
          IsProbabilityMeasure μ_h ∧ κ_h.Invariant μ_h ∧
          (∀ π' : Measure (RegimeState d m),
            IsProbabilityMeasure π' → κ_h.Invariant π' → π' = μ_h) ∧
          Integrable (fun z ↦ lyapunovW a b c z.1) μ_h ∧
          (∀ (z : RegimeState d m) (n : ℕ),
            ProbabilityTheory.weightedTVDist (fun z' ↦ lyapunovW a b c z'.1)
              ((κ_h ^ n) z) μ_h ≤
              K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h)) ∧
          (∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
            Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
              |∫ z', ψ z' ∂((κ_h ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
                K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h)) := by
  intro a b c
  let hQm : ∀ i j, Measurable (fun x ↦ Q x i j) := fun i j ↦ (h1.continuous_Q i j).measurable
  have ha : 0 < a := lyapA_pos h1.L_pos h2.kappa_pos hlam
  have hb : 0 < b := lyapB_pos
  have hdisc : c ^ 2 / 4 < a * b := lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam
  have hlam_pos : 0 < lam := hlam.lam_pos h1.L_pos.le h2.kappa_pos
  obtain ⟨c₁, c₂, h₀_lyap, hc₁_pos, hc₁_lt, hc₂_nn, hh₀_lyap0, hh₀_lyap1, hc₁h₀, hone, hpowK, _⟩ :=
    lyapunov_drift_sebes (d := d) (m := m) hQm h1 h2 hlam
  let Vst : RegimeState d m → ℝ := fun z ↦ lyapunovQuad a b c z.1
  have hVst_meas : Measurable Vst := (measurable_lyapunovQuad a b c).comp measurable_fst
  have hVst_nn : ∀ z : RegimeState d m, 0 ≤ Vst z := fun z ↦ lyapunovQuad_nonneg ha hb hdisc z.1
  have hW_eq : ∀ z : RegimeState d m, lyapunovW a b c z.1 = 1 + Vst z :=
    fun z ↦ lyapunovW_apply a b c z.1
  let K_skel : ℝ := c₂ / c₁ + 1
  have hK_skel_nn : 0 ≤ K_skel := by positivity
  let R₀ : ℝ := 4 * K_skel + 2
  let C : Set (PhaseSpace d) := {p : PhaseSpace d | lyapunovW a b c p ≤ 1 + R₀}
  have hC : IsCompact C := isCompact_lyapunovSublevel ha hb hdisc (1 + R₀)
  obtain ⟨ε, h₀_min, α, ν, hε_pos, _, hh₀_min0, hh₀_min_le, hα_pos, hν_prob, _, hminor⟩ :=
    lemma_uniform_minor_sebes h1 h2 hlam_pos hlam.phi_pos hlam.phi_le_pi_div_two hC
  let N_raw : ℕ := Nat.ceil (1 / (c₁ * ε))
  let N : ℕ := max 1 N_raw
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N_raw)
  have hN_real : 1 / (c₁ * ε) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 N_raw)
  let γ_skel : ℝ := Real.exp (-c₁ * (N : ℝ) * ε)
  have hγ_skel0 : 0 ≤ γ_skel := (Real.exp_pos _).le
  have hγ_skel_le_half : γ_skel ≤ 1 / 2 := by
    have h1_le : 1 ≤ c₁ * (N : ℝ) * ε := by
      have hc1e : 0 < c₁ * ε := mul_pos hc₁_pos hε_pos
      calc 1 = (1 / (c₁ * ε)) * (c₁ * ε) := by field_simp [hc1e.ne']
        _ ≤ (N : ℝ) * (c₁ * ε) := mul_le_mul_of_nonneg_right hN_real hc1e.le
        _ = c₁ * (N : ℝ) * ε := by ring
    exact (Real.exp_le_exp.mpr (by linarith only [h1_le])).trans exp_neg_one_lt_half.le
  have hγ_skel_lt : γ_skel < 1 := lt_of_le_of_lt hγ_skel_le_half (by norm_num)
  have hR₀ : 2 * K_skel / (1 - γ_skel) < R₀ := by
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 - γ_skel := by linarith only [hγ_skel_le_half]
    have hdiv : 2 * K_skel / (1 - γ_skel) ≤ 2 * K_skel / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf_le
    linarith only [hdiv]
  let h₀ : ℝ := min h₀_lyap h₀_min
  have hh₀_pos : 0 < h₀ := lt_min hh₀_lyap0 hh₀_min0
  have hh₀_le_one : h₀ ≤ 1 := (min_le_left _ _).trans hh₀_lyap1.le
  let β₀ : ℝ := α / (2 * (K_skel + 1))
  let γbar : ℝ := γ_skel + 2 * K_skel / R₀
  let ρ₀ : ℝ := max ((2 + β₀ * γbar * R₀) / (2 + β₀ * R₀)) (max (1 - α / 2) γ_skel)
  let M₀ : ℝ := (min 1 β₀)⁻¹ * (max 1 β₀ + 1 + β₀ * (K_skel / (1 - γ_skel)))
  let ε_big : ℝ := (N : ℝ) * ε
  let h₀_big : ℝ := (N : ℝ) * h₀_min
  let γ_unif : ℝ := -Real.log ρ₀ / (ε_big + h₀_big)
  let K_unif : ℝ := max M₀ 1 * (1 + c₂ / c₁) * ρ₀⁻¹
  have h_for_h : ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
      (0 < K_unif ∧ 0 < γ_unif) ∧
        let κ_h := sebesKernel U Q hQm lam φ h
        ∃ μ_h : Measure (RegimeState d m),
          IsProbabilityMeasure μ_h ∧ κ_h.Invariant μ_h ∧
          (∀ π' : Measure (RegimeState d m),
            IsProbabilityMeasure π' → κ_h.Invariant π' → π' = μ_h) ∧
          Integrable (fun z ↦ lyapunovW a b c z.1) μ_h ∧
          (∀ (z : RegimeState d m) (n : ℕ),
            ProbabilityTheory.weightedTVDist (fun z' ↦ lyapunovW a b c z'.1)
              ((κ_h ^ n) z) μ_h ≤
              K_unif * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ_unif * h)) ∧
          (∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
            Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
              |∫ z', ψ z' ∂((κ_h ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
                K_unif * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ_unif * h)) := by
    intro h hh_pos hh_le
    have hh_lyap : h ≤ h₀_lyap := hh_le.trans (min_le_left _ _)
    have hh_min : h ≤ h₀_min := hh_le.trans (min_le_right _ _)
    have hc₁h : c₁ * h < 1 := (mul_le_mul_of_nonneg_left hh_lyap hc₁_pos.le).trans_lt hc₁h₀
    let κ_h := sebesKernel U Q hQm lam φ h
    let K_ε : ℕ := Nat.ceil (ε / h)
    let K_big : ℕ := N * K_ε
    let κ_big : Kernel (RegimeState d m) (RegimeState d m) := κ_h ^ K_big
    have hKε_lo : ε ≤ (K_ε : ℝ) * h := (div_le_iff₀ hh_pos).mp (Nat.le_ceil (ε / h))
    have hKε_hi : (K_ε : ℝ) * h ≤ ε + h₀_min := by
      have h1_c := Nat.ceil_lt_add_one (div_pos hε_pos hh_pos).le
      have h2_c : (K_ε : ℝ) * h < (ε / h + 1) * h := mul_lt_mul_of_pos_right h1_c hh_pos
      rw [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at h2_c
      linarith only [h2_c, hh_min]
    have hdrift_one : ∀ z : RegimeState d m,
        Integrable Vst (κ_h z) ∧ ∫ z', Vst z' ∂(κ_h z) ≤ (1 - c₁ * h) * Vst z + c₂ * h := by
      intro z
      obtain ⟨hW_int, hW_le⟩ := hone h hh_pos hh_lyap z
      have hV_eq : Vst = fun z' : RegimeState d m ↦ lyapunovW a b c z'.1 - 1 :=
        funext fun z' ↦ by rw [hW_eq z']; ring
      have hV_int : Integrable Vst (κ_h z) := by
        rw [hV_eq]; exact hW_int.sub (integrable_const 1)
      have hsub : ∫ z', Vst z' ∂(κ_h z) = ∫ z', lyapunovW a b c z'.1 ∂(κ_h z) - 1 := by
        rw [hV_eq, integral_sub hW_int (integrable_const 1), integral_const, smul_eq_mul,
          Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      have hW_z : lyapunovW a b c z.1 = 1 + Vst z := hW_eq z
      have hc1h_nn : 0 ≤ c₁ * h := mul_nonneg hc₁_pos.le hh_pos.le
      rw [hsub]
      rw [hW_z] at hW_le
      exact ⟨hV_int, by linarith only [hW_le, hc1h_nn]⟩
    have hdrift_big : ∀ z : RegimeState d m,
        Integrable Vst (κ_big z) ∧ ∫ z', Vst z' ∂(κ_big z) ≤ γ_skel * Vst z + K_skel := by
      intro z
      obtain ⟨hW_int, hW_le⟩ := hpowK h hh_pos hh_lyap K_big z
      have hV_eq : Vst = fun z' : RegimeState d m ↦ lyapunovW a b c z'.1 - 1 :=
        funext fun z' ↦ by rw [hW_eq z']; ring
      have hV_int : Integrable Vst (κ_big z) := by
        rw [hV_eq]; exact hW_int.sub (integrable_const 1)
      have hsub : ∫ z', Vst z' ∂(κ_big z) = ∫ z', lyapunovW a b c z'.1 ∂(κ_big z) - 1 := by
        rw [hV_eq, integral_sub hW_int (integrable_const 1), integral_const, smul_eq_mul,
          Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      have htime : (N : ℝ) * ε ≤ (K_big : ℝ) * h := by
        calc (N : ℝ) * ε ≤ (N : ℝ) * ((K_ε : ℝ) * h) :=
              mul_le_mul_of_nonneg_left hKε_lo (by positivity)
          _ = (K_big : ℝ) * h := by simp [K_big]; ring
      have hexp_le : Real.exp (-c₁ * (K_big : ℝ) * h) ≤ γ_skel :=
        Real.exp_le_exp.mpr (by nlinarith only [hc₁_pos.le, htime])
      have hW_nn : 0 ≤ lyapunovW a b c z.1 := by linarith only [hW_eq z, hVst_nn z]
      have hW_le' : ∫ z', lyapunovW a b c z'.1 ∂(κ_big z) ≤
          γ_skel * (1 + Vst z) + c₂ / c₁ := by
        have hW_le0 : ∫ z', lyapunovW a b c z'.1 ∂(κ_big z) ≤
            Real.exp (-c₁ * (K_big : ℝ) * h) * lyapunovW a b c z.1 + c₂ / c₁ := hW_le
        refine hW_le0.trans ?_
        rw [← hW_eq z]
        exact add_le_add (mul_le_mul_of_nonneg_right hexp_le hW_nn) le_rfl
      refine ⟨hV_int, ?_⟩
      dsimp only [K_skel]
      linarith only [hsub, hW_le', hγ_skel_lt]
    have hset_eq : {z : RegimeState d m | Vst z ≤ R₀} = C ×ˢ Set.univ := by
      ext ⟨p, i⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, C,
        Vst, lyapunovW_apply]; constructor <;> intro hle <;> linarith only [hle]
    obtain ⟨ν_h, _, hminor_pow⟩ :=
      isSmallSetDoeblinMinorized_pow_succ (κ_h ^ K_ε) (hminor hh_pos hh_min) (N - 1)
    have hN_split : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
    have hκ_big_eq : (κ_h ^ K_ε) ^ (N - 1 + 1) = κ_big := by
      rw [hN_split, ← pow_mul, mul_comm K_ε N]
    have hminor_big :
        IsSmallSetDoeblinMinorized κ_big {z : RegimeState d m | Vst z ≤ R₀} α ν_h := by
      rw [hset_eq, ← hκ_big_eq]; exact hminor_pow
    obtain ⟨hM₀_pos, ⟨hρ₀_pos, hρ₀_lt⟩, μ_h, hμ_prob, hμ_inv_big, hμ_uniq_big, hV_μ, _, hskel⟩ :=
      explicit_weightedTVDist_pow_le_of_drift_minorization hVst_meas hVst_nn hγ_skel0 hγ_skel_lt
        hK_skel_nn hR₀ hα_pos hdrift_big hminor_big
    have hμ_inv : κ_h.Invariant μ_h :=
      kernel_invariant_of_pow_invariant_unique κ_h hμ_inv_big hμ_uniq_big
    have hμ_uniq : ∀ π' : Measure (RegimeState d m),
        IsProbabilityMeasure π' → κ_h.Invariant π' → π' = μ_h := fun π' hπ1 hπ2 ↦
      hμ_uniq_big π' hπ1 (kernel_pow_invariant_of_invariant κ_h hπ2 K_big)
    have hKbig_mem : (K_big : ℝ) * h ∈ Icc ε_big (ε_big + h₀_big) := by
      refine ⟨?_, ?_⟩
      · calc ε_big = (N : ℝ) * ε := rfl
          _ ≤ (N : ℝ) * ((K_ε : ℝ) * h) := mul_le_mul_of_nonneg_left hKε_lo (by positivity)
          _ = (K_big : ℝ) * h := by simp [K_big]; ring
      · calc (K_big : ℝ) * h = (N : ℝ) * ((K_ε : ℝ) * h) := by simp [K_big]; ring
          _ ≤ (N : ℝ) * (ε + h₀_min) := mul_le_mul_of_nonneg_left hKε_hi (by positivity)
          _ = ε_big + h₀_big := by dsimp only [ε_big, h₀_big]; ring
    have hskel' : ∀ (z : RegimeState d m) (q : ℕ),
        ProbabilityTheory.weightedTVDist (fun z' ↦ 1 + Vst z')
          (((κ_h ^ K_big) ^ q) z) μ_h ≤ M₀ * (1 + Vst z) * ρ₀ ^ q := fun z q ↦ hskel z q
    have hε_big_pos : 0 < ε_big := mul_pos (Nat.cast_pos.mpr hN_pos) hε_pos
    have hh₀_big_nn : 0 ≤ h₀_big := mul_nonneg (Nat.cast_nonneg N) hh₀_min0.le
    obtain ⟨hK_pos, hγ_pos, hall_obs⟩ := uniform_skeleton_to_all_steps_ergodic hμ_inv hVst_meas
      hVst_nn hh_pos hc₁_pos hc₂_nn hc₁h hε_big_pos hh₀_big_nn hM₀_pos.le hρ₀_pos hρ₀_lt
      hKbig_mem hdrift_one hskel'
    obtain ⟨_, _, hall_wTV⟩ := uniform_skeleton_to_all_steps_weightedTVDist hμ_inv hVst_meas
      hVst_nn hh_pos hc₁_pos hc₂_nn hc₁h hε_big_pos hh₀_big_nn hM₀_pos.le hρ₀_pos hρ₀_lt
      hKbig_mem hdrift_one hskel'
    have hW_μ : Integrable (fun z ↦ lyapunovW a b c z.1) μ_h := by
      simp_rw [hW_eq]; exact (integrable_const 1).add hV_μ
    refine ⟨⟨hK_pos, hγ_pos⟩, μ_h, hμ_prob, hμ_inv, hμ_uniq, hW_μ, ?_, ?_⟩
    · intro z n
      simpa only [← hW_eq] using hall_wTV z n
    · intro z n ψ hψm hψle
      have hψle' : ∀ z', |ψ z'| ≤ 1 + Vst z' := fun z' ↦ by simpa only [← hW_eq] using hψle z'
      simpa only [← hW_eq] using hall_obs z n hψm hψle'
  obtain ⟨hK_pos, hγ_pos⟩ := (h_for_h hh₀_pos le_rfl).1
  exact ⟨h₀, K_unif, γ_unif, hh₀_pos, hh₀_le_one, hK_pos, hγ_pos,
    fun {h} hh_pos hh_le ↦ (h_for_h hh_pos hh_le).2⟩

/-- **Geometric ergodicity of `[SEBES]`** (Theorem 4.1, `sebes_geom_erg_thrm`,
`main.tex:466-484`): under `IsAssumption1`, `IsAssumption2`, and `LambdaCondition`, there exist
Lyapunov parameters `a, b > 0` with `c^2 / 4 < a * b` (`W(x, v) = 1 + a‖x‖² + b‖v‖² + c⟪x, v⟫`),
threshold `h₀ ∈ (0, 1]`, and `h`-independent constants `K, γ > 0` such that for all `0 < h ≤ h₀`,
`sebesKernel` admits a unique invariant probability measure `μ_h`, and for any measurable observable
`φ` satisfying `|φ z| ≤ W z.1`,
`|∫ φ d((sebesKernel^n) z) - ∫ φ dμ_h| ≤ K * W z.1 * exp(-n * γ * h)`. -/
theorem sebes_geom_erg_thrm [NeZero m]
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {L Lq qBound κ ℓ φ lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hlam : LambdaCondition L κ φ lam) :
    ∃ a b c h₀ K γ : ℝ,
      0 < a ∧ 0 < b ∧ c ^ 2 / 4 < a * b ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < K ∧ 0 < γ ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        let κ_h := sebesKernel U Q (fun i j ↦ (h1.continuous_Q i j).measurable) lam φ h
        ∃ μ_h : Measure (RegimeState d m),
          IsProbabilityMeasure μ_h ∧ κ_h.Invariant μ_h ∧
          (∀ π' : Measure (RegimeState d m),
            IsProbabilityMeasure π' → κ_h.Invariant π' → π' = μ_h) ∧
          ∀ (z : RegimeState d m) (n : ℕ) {ψ : RegimeState d m → ℝ},
            Measurable ψ → (∀ z', |ψ z'| ≤ lyapunovW a b c z'.1) →
              |∫ z', ψ z' ∂((κ_h ^ n) z) - ∫ z', ψ z' ∂μ_h| ≤
                K * lyapunovW a b c z.1 * Real.exp (-(n : ℝ) * γ * h) := by
  obtain ⟨h₀, K, γ, hh₀, hh₀1, hK, hγ, hall⟩ := sebes_geom_erg_uniform (d := d) (m := m) h1 h2 hlam
  refine ⟨lyapA L κ φ lam, lyapB, lyapC L κ φ lam, h₀, K, γ,
    lyapA_pos h1.L_pos h2.kappa_pos hlam, lyapB_pos,
    lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam, hh₀, hh₀1, hK, hγ, fun {h} hh0 hhle ↦ ?_⟩
  obtain ⟨μ_h, hμp, hμi, hμu, _, _, hobs⟩ := hall hh0 hhle
  exact ⟨μ_h, hμp, hμi, hμu, hobs⟩

end GeometricErgodicity

end Papers.arxiv_2606_13234

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05062.ElementaryChanges
public import Papers.arxiv_2606_05062.MultinomialMoments
public import Papers.arxiv_2606_05062.PairEquilibria

/-!
# Partisan Voter Model on Complex Networks: Pair-Approximation Master-Equation Derivation

Formalizes the master-equation derivation (`Eqs. (15), (A6a)–(A6f) → (A10a)–(A10f)`) of Section 3
and Appendix A of Jaume Llabrés, Maxi San Miguel, and Raúl Toral, *Partisan voter model on complex
networks: Dynamics of local ordering* (`arXiv:2606.05062v2`).

## Main declarations

- `fullMasterDrift`: master-equation drift
  `(1 / δt) ∑_k ∑_{s,p} ∑_n x_s^p P_k M_s^p(k,n) P_{s→-s} δX` with `δt = 1 / N` (Equation (15)).
- `fullMasterDrift_delta_eq`: derivation of `dΔ/dt = (ε / 2)(ρ^+ - ρ^-)` (Equation (A10a)).
- `fullMasterDrift_sigma_eq`: derivation of
  `dΣ/dt = (1 / 2)[ε(ρ^+ + ρ^-) + (1 + ε)ρ^u - (1 - ε)ρ^s]` (Equation (A10b)).
- `fullMasterDrift_rhoPlus_eq`: derivation of `dρ^+/dt` with `1 ± 2Δ` denominators
  (Equation (A6c) → Equation (A10c)).
- `fullMasterDrift_rhoMinus_eq`: derivation of `d(ρ^-)/dt` with `1 ± 2Δ` denominators
  (Equation (A6d) → Equation (A10d)).
- `fullMasterDrift_rhoSat_eq`: derivation of `dρ^s/dt` with `1 ± 2Δ` denominators
  (Equation (A6e) → Equation (A10e)).
- `fullMasterDrift_rhoUnsat_eq`: derivation of `dρ^u/dt` with `1 ± 2Δ` denominators
  (Equation (A6f) → Equation (A10f)).
- `fullMasterDrift_rho_eq_sum`: conservation of total active-link master-equation drift
  `δρ = δρ^+ + δρ^- + δρ^s + δρ^u`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_05062

open Finset

section MasterEquationDerivation

/-- Expectation over the conditional four-class multinomial neighborhood distribution
`M_s^p(k, n)` parameterized by `P(s', p' | s, p)` (`main_v3_arXiv.tex`, Eqs. (15), (19)). -/
noncomputable def condMultinomial4Expect (Δ S rp rm rs ru : ℝ) (s p : Spin) (k : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  multinomial4Expect
    (condLinkProb Δ S rp rm rs ru s p .plus .plus)
    (condLinkProb Δ S rp rm rs ru s p .minus .plus)
    (condLinkProb Δ S rp rm rs ru s p .plus .minus)
    (condLinkProb Δ S rp rm rs ru s p .minus .minus)
    k f

/-- Master-equation drift `(1 / δt) ∑_k ∑_{s,p} ∑_n x_s^p P_k M_s^p(k, n) P_{s → -s} δX`
with `δt = 1 / N` (`main_v3_arXiv.tex`, Eq. (15)). -/
@[expose] noncomputable def fullMasterDrift (K : Finset ℕ) (P : ℕ → ℝ)
    (N ε Δ S rp rm rs ru : ℝ) (δX : Spin → Spin → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  N * ∑ k ∈ K, ∑ s : Spin, ∑ p : Spin,
    stateClassDensity Δ S s p * P k *
      condMultinomial4Expect Δ S rp rm rs ru s p k
        (fun n1 n2 n3 n4 ↦
          let nopp : ℝ :=
            match s with
            | .plus => (n2 : ℝ) + (n4 : ℝ)
            | .minus => (n1 : ℝ) + (n3 : ℝ)
          (nopp / (k : ℝ)) * ((1 - s.toReal * p.toReal * ε) / 2) * δX s p n1 n2 n3 n4)

private theorem condLinkProb_sum4 {Δ S : ℝ} (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (rp rm rs ru : ℝ) {s p : Spin} (hsd : stateClassDensity Δ S s p ≠ 0) :
    condLinkProb Δ S rp rm rs ru s p .plus .plus +
    condLinkProb Δ S rp rm rs ru s p .minus .plus +
    condLinkProb Δ S rp rm rs ru s p .plus .minus +
    condLinkProb Δ S rp rm rs ru s p .minus .minus = 1 := by
  have h := sum_condLinkProb_eq_one h1p h1m rp rm rs ru hsd
  simp only [Spin.sum_univ] at h
  linarith

private theorem stateClassDensity_denoms_ne_zero {Δ S : ℝ}
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) :
    S + Δ ≠ 0 ∧ 1 - S + Δ ≠ 0 ∧ 1 - S - Δ ≠ 0 ∧ S - Δ ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hsd .plus .plus
    rw [stateClassDensity_plus_plus] at h
    intro h0; apply h; rw [h0]; ring
  · have h := hsd .plus .minus
    rw [stateClassDensity_plus_minus] at h
    intro h0; apply h; rw [h0]; ring
  · have h := hsd .minus .plus
    rw [stateClassDensity_minus_plus] at h
    intro h0; apply h; rw [h0]; ring
  · have h := hsd .minus .minus
    rw [stateClassDensity_minus_minus] at h
    intro h0; apply h; rw [h0]; ring

private theorem sum_mul_div_const {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (d : ℝ) :
    (∑ i ∈ s, a i * (b i / d)) = (∑ i ∈ s, a i * b i) / d := by
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

private theorem fullMasterDrift_linear_observable {K : Finset ℕ} {P : ℕ → ℝ} {N Δ S : ℝ}
    (hN : N ≠ 0) (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0)
    (ε rp rm rs ru : ℝ) (c : Spin → Spin → ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru (fun s p _ _ _ _ ↦ c s p / N) =
      (S + Δ) / 2 * ((1 - ε) / 2) * (c .plus .plus) * ((rp + rs) / (S + Δ)) +
      (1 - S + Δ) / 2 * ((1 + ε) / 2) * (c .plus .minus) * ((rm + ru) / (1 - S + Δ)) +
      (1 - S - Δ) / 2 * ((1 + ε) / 2) * (c .minus .plus) * ((rp + ru) / (1 - S - Δ)) +
      (S - Δ) / 2 * ((1 - ε) / 2) * (c .minus .minus) * ((rm + rs) / (S - Δ)) := by
  have hinner : ∀ k ∈ K, ∀ s p : Spin,
      condMultinomial4Expect Δ S rp rm rs ru s p k
        (fun n1 n2 n3 n4 ↦
          let nopp : ℝ :=
            match s with
            | .plus => (n2 : ℝ) + (n4 : ℝ)
            | .minus => (n1 : ℝ) + (n3 : ℝ)
          (nopp / (k : ℝ)) * ((1 - s.toReal * p.toReal * ε) / 2) * (c s p / N)) =
      ((1 - s.toReal * p.toReal * ε) / 2) * (c s p / N) *
        (condLinkProb Δ S rp rm rs ru s p s.neg .plus +
         condLinkProb Δ S rp rm rs ru s p s.neg .minus) := by
    intro k hkmem s p
    have hkne := hkpos k hkmem
    have hp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd s p)
    cases s
    · have hrew :
          (fun n1 n2 n3 n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - Spin.plus.toReal * p.toReal * ε) / 2) * (c .plus p / N)) =
          (fun n1 n2 n3 n4 : ℕ ↦
            (((1 - Spin.plus.toReal * p.toReal * ε) / 2) * (c .plus p / N) / (k : ℝ)) *
              ((n2 : ℝ) + (n4 : ℝ))) := by funext _ _ _ _; ring
      simp only [condMultinomial4Expect, Spin.neg_plus]
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n2 hp k, multinomial4Expect_n4 hp k]
      field_simp [hkne]
    · have hrew :
          (fun n1 n2 n3 n4 : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - Spin.minus.toReal * p.toReal * ε) / 2) * (c .minus p / N)) =
          (fun n1 n2 n3 n4 : ℕ ↦
            (((1 - Spin.minus.toReal * p.toReal * ε) / 2) * (c .minus p / N) / (k : ℝ)) *
              ((n1 : ℝ) + (n3 : ℝ))) := by funext _ _ _ _; ring
      simp only [condMultinomial4Expect, Spin.neg_minus]
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n1 hp k, multinomial4Expect_n3 hp k]
      field_simp [hkne]
  unfold fullMasterDrift
  dsimp only
  rw [Finset.sum_congr rfl fun k hk ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
      by rw [hinner k hk s p]]
  simp only [Spin.sum_univ, Spin.neg_plus, Spin.neg_minus, Spin.toReal_plus, Spin.toReal_minus,
    stateClassDensity_plus_plus, stateClassDensity_plus_minus,
    stateClassDensity_minus_plus, stateClassDensity_minus_minus,
    condLinkProb_plus_plus_minus_plus, condLinkProb_plus_plus_minus_minus,
    condLinkProb_plus_minus_minus_plus, condLinkProb_plus_minus_minus_minus,
    condLinkProb_minus_plus_plus_plus, condLinkProb_minus_plus_plus_minus,
    condLinkProb_minus_minus_plus_plus, condLinkProb_minus_minus_plus_minus]
  have hfactor : ∀ k ∈ K,
      ((S + Δ) / 2 * P k *
         ((1 - 1 * 1 * ε) / 2 * (c .plus .plus / N) * (rp / (S + Δ) + rs / (S + Δ))) +
       (1 - S + Δ) / 2 * P k *
         ((1 - 1 * -1 * ε) / 2 * (c .plus .minus / N) *
           (ru / (1 - S + Δ) + rm / (1 - S + Δ))) +
       ((1 - S - Δ) / 2 * P k *
         ((1 - -1 * 1 * ε) / 2 * (c .minus .plus / N) *
           (rp / (1 - S - Δ) + ru / (1 - S - Δ))) +
        (S - Δ) / 2 * P k *
         ((1 - -1 * -1 * ε) / 2 * (c .minus .minus / N) * (rs / (S - Δ) + rm / (S - Δ))))) =
      P k * ((
        (S + Δ) / 2 * ((1 - ε) / 2) * (c .plus .plus) * ((rp + rs) / (S + Δ)) +
        (1 - S + Δ) / 2 * ((1 + ε) / 2) * (c .plus .minus) * ((rm + ru) / (1 - S + Δ)) +
        (1 - S - Δ) / 2 * ((1 + ε) / 2) * (c .minus .plus) * ((rp + ru) / (1 - S - Δ)) +
        (S - Δ) / 2 * ((1 - ε) / 2) * (c .minus .minus) * ((rm + rs) / (S - Δ))) / N) := by
    intro k _
    field_simp [hN]
    ring
  rw [Finset.sum_congr rfl hfactor, sum_mul_div_const, ← Finset.sum_mul, hPsum]
  field_simp [hN]

/-- Master-equation derivation of `dΔ/dt = (ε / 2)(ρ^+ - ρ^-)` (`main_v3_arXiv.tex`,
Eq. (A6a) → Eq. (A10a)). -/
theorem fullMasterDrift_delta_eq {K : Finset ℕ} {P : ℕ → ℝ} {N Δ S : ℝ} (hN : N ≠ 0)
    (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) (ε rp rm rs ru : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru (fun s _ _ _ _ _ ↦ -s.toReal / N) =
      fullPaDeltaRhs ε rp rm := by
  obtain ⟨h1, h2, h3, h4⟩ := stateClassDensity_denoms_ne_zero hsd
  rw [fullMasterDrift_linear_observable hN hkpos hPsum h1p h1m hsd ε rp rm rs ru
    (fun s _ ↦ -s.toReal), fullPaDeltaRhs_def]
  simp only [Spin.toReal_plus, Spin.toReal_minus]
  field_simp [h1, h2, h3, h4]
  ring

/-- Master-equation derivation of `dΣ/dt = (1 / 2)[ε(ρ^+ + ρ^-) + (1 + ε)ρ^u - (1 - ε)ρ^s]`
(`main_v3_arXiv.tex`, Eq. (A6b) → Eq. (A10b)). -/
theorem fullMasterDrift_sigma_eq {K : Finset ℕ} {P : ℕ → ℝ} {N Δ S : ℝ} (hN : N ≠ 0)
    (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) (ε rp rm rs ru : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru (fun s p _ _ _ _ ↦ -s.toReal * p.toReal / N) =
      fullPaSigmaRhs ε rp rm rs ru := by
  obtain ⟨h1, h2, h3, h4⟩ := stateClassDensity_denoms_ne_zero hsd
  rw [fullMasterDrift_linear_observable hN hkpos hPsum h1p h1m hsd ε rp rm rs ru
    (fun s p ↦ -s.toReal * p.toReal), fullPaSigmaRhs_def]
  simp only [Spin.toReal_plus, Spin.toReal_minus]
  field_simp [h1, h2, h3, h4]
  ring

private theorem sum_deg_sub_one_eq {K : Finset ℕ} {P : ℕ → ℝ} {μ : ℝ}
    (hPsum : ∑ k ∈ K, P k = 1) (hPmean : ∑ k ∈ K, (k : ℝ) * P k = μ) :
    ∑ k ∈ K, P k * ((k : ℝ) - 1) = μ - 1 := by
  have hmul : ∑ k ∈ K, P k * ((k : ℝ) - 1) = ∑ k ∈ K, ((k : ℝ) * P k - P k) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul, Finset.sum_sub_distrib, hPmean, hPsum]

private theorem condLinkProb_plus_plus_plus_minus {Δ S rp rm rs ru : ℝ}
    (hpp : S + Δ ≠ 0) (h1p : 1 + 2 * Δ ≠ 0)
    (hsum : condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus +
      condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus +
      condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus +
      condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus = 1) :
    condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus =
      (1 - (rp + rs) / (S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ)) := by
  rw [condLinkProb_plus_plus_minus_plus, condLinkProb_plus_plus_minus_minus,
    condLinkProb_plus_plus_plus_plus hpp] at hsum
  have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
  have heq : 1 - (1 - (rp + rs) / (S + Δ)) * ((S + Δ) / (1 + 2 * Δ)) -
      rp / (S + Δ) - rs / (S + Δ) =
      (1 - (rp + rs) / (S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ)) := by
    field_simp [hpp, h1p']
    ring
  linarith

private theorem fullMasterDrift_congr_k (K : Finset ℕ) (P : ℕ → ℝ)
    (N ε Δ S rp rm rs ru : ℝ) (δX : Spin → Spin → ℕ → ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ k ∈ K,
      ((S + Δ) / 2 * P k *
         multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus)
           (condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus)
           (condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus)
           (condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus) k
           (fun n1 n2 n3 n4 ↦
             (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) * ((1 - 1 * 1 * ε) / 2) *
               δX .plus .plus n1 n2 n3 n4) +
       (1 - S + Δ) / 2 * P k *
         multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .minus .plus .plus)
           (condLinkProb Δ S rp rm rs ru .plus .minus .minus .plus)
           (condLinkProb Δ S rp rm rs ru .plus .minus .plus .minus)
           (condLinkProb Δ S rp rm rs ru .plus .minus .minus .minus) k
           (fun n1 n2 n3 n4 ↦
             (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) * ((1 - 1 * -1 * ε) / 2) *
               δX .plus .minus n1 n2 n3 n4)) +
      ((1 - S - Δ) / 2 * P k *
         multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .plus .plus .plus)
           (condLinkProb Δ S rp rm rs ru .minus .plus .minus .plus)
           (condLinkProb Δ S rp rm rs ru .minus .plus .plus .minus)
           (condLinkProb Δ S rp rm rs ru .minus .plus .minus .minus) k
           (fun n1 n2 n3 n4 ↦
             (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) * ((1 - -1 * 1 * ε) / 2) *
               δX .minus .plus n1 n2 n3 n4) +
       (S - Δ) / 2 * P k *
         multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .minus .plus .plus)
           (condLinkProb Δ S rp rm rs ru .minus .minus .minus .plus)
           (condLinkProb Δ S rp rm rs ru .minus .minus .plus .minus)
           (condLinkProb Δ S rp rm rs ru .minus .minus .minus .minus) k
           (fun n1 n2 n3 n4 ↦
             (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) * ((1 - -1 * -1 * ε) / 2) *
               δX .minus .minus n1 n2 n3 n4)) = g k) :
    fullMasterDrift K P N ε Δ S rp rm rs ru δX = N * ∑ k ∈ K, g k := by
  unfold fullMasterDrift
  refine congrArg (N * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have h := hg k hk
  simp only [Spin.sum_univ, Spin.toReal_plus, Spin.toReal_minus,
    stateClassDensity_plus_plus, stateClassDensity_plus_minus,
    stateClassDensity_minus_plus, stateClassDensity_minus_minus, condMultinomial4Expect]
  exact h

/-- Master-equation derivation of `dρ^+/dt` (`main_v3_arXiv.tex`, Eq. (A6c) → Eq. (A10c)). -/
theorem fullMasterDrift_rhoPlus_eq {K : Finset ℕ} {P : ℕ → ℝ} {N μ Δ S : ℝ} (hN : N ≠ 0)
    (hμ : μ ≠ 0) (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (hPmean : ∑ k ∈ K, (k : ℝ) * P k = μ) (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) (ε rp rm rs ru : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p n1 n2 _ _ ↦
          s.toReal * ((1 + p.toReal) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2)) =
      fullPaRhoPlusRhs μ ε Δ S rp rs ru := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := stateClassDensity_denoms_ne_zero hsd
  have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
  have h1m' : 1 - Δ * 2 ≠ 0 := by intro h; apply h1m; linarith
  rw [fullMasterDrift_congr_k K P N ε Δ S rp rm rs ru _
    (fun k ↦ P k * (
      (-rp +
       (1 - ε) * ((k : ℝ) - 1) / 2 * (rp + rs) *
         ((S + Δ - rp - rs) / (1 + 2 * Δ) - rp / (S + Δ)) +
       (1 + ε) * ((k : ℝ) - 1) / 2 * (rp + ru) *
         ((1 - S - Δ - rp - ru) / (1 - 2 * Δ) - rp / (1 - S - Δ))) /
      (μ * N))), sum_mul_div_const]
  swap
  · intro k hkmem
    have hkne := hkpos k hkmem
    have hp_pp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .plus .plus)
    have hp_mp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .minus .plus)
    simp only [Spin.toReal_plus, Spin.toReal_minus]
    have e1 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus) k
          (fun n1 n2 _ n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) * (1 * ((1 + 1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) =
        (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rp + rs) / (S + Δ)) * ((S + Δ) / (1 + 2 * Δ))) * (rp / (S + Δ)) +
           (k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rp + rs) / (S + Δ)) * ((S + Δ) / (1 + 2 * Δ))) * (rs / (S + Δ)) -
           ((k : ℝ) * (rp / (S + Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (rp / (S + Δ)) ^ 2) -
           (k : ℝ) * ((k : ℝ) - 1) * (rp / (S + Δ)) * (rs / (S + Δ))) := by
      have hrew :
          (fun n1 n2 _ n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) *
              (1 * ((1 + 1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) =
          (fun n1 n2 _ n4 : ℕ ↦
            (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n1 : ℝ) * (n2 : ℝ) + (n1 : ℝ) * (n4 : ℝ) -
               (n2 : ℝ) ^ 2 - (n2 : ℝ) * (n4 : ℝ))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul]
      have hsplit4 :
          (fun n1 n2 _ n4 : ℕ ↦
            (n1 : ℝ) * (n2 : ℝ) + (n1 : ℝ) * (n4 : ℝ) -
              (n2 : ℝ) ^ 2 - (n2 : ℝ) * (n4 : ℝ)) =
          (fun n1 n2 _ n4 : ℕ ↦
            ((n1 : ℝ) * (n2 : ℝ) + (n1 : ℝ) * (n4 : ℝ)) +
            (-((n2 : ℝ) ^ 2) + -((n2 : ℝ) * (n4 : ℝ)))) := by funext _ _ _ _; ring
      have hneg1 :
          (fun _ n2 _ _ : ℕ ↦ -((n2 : ℝ) ^ 2)) =
          fun _ n2 _ _ : ℕ ↦ (-1 : ℝ) * (n2 : ℝ) ^ 2 := by funext _ _ _ _; ring
      have hneg2 :
          (fun _ n2 _ n4 : ℕ ↦ -((n2 : ℝ) * (n4 : ℝ))) =
          fun _ n2 _ n4 : ℕ ↦ (-1 : ℝ) * ((n2 : ℝ) * (n4 : ℝ)) := by funext _ _ _ _; ring
      rw [hsplit4, multinomial4Expect_add, multinomial4Expect_add, multinomial4Expect_add,
        hneg1, hneg2, multinomial4Expect_const_mul, multinomial4Expect_const_mul,
        multinomial4Expect_n1_n2 hp_pp k, multinomial4Expect_n1_n4 hp_pp k,
        multinomial4Expect_n2_sq hp_pp k, multinomial4Expect_n2_n4 hp_pp k,
        condLinkProb_plus_plus_plus_plus hpp]
      simp only [condLinkProb_plus_plus_minus_plus, condLinkProb_plus_plus_minus_minus]
      ring
    have e2 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .minus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .minus .minus) k
          (fun n1 n2 _ n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) *
              (1 * ((1 + -1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) = 0 := by
      have hzero :
          (fun n1 n2 _ n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) *
              (1 * ((1 + -1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) =
          fun _ _ _ _ : ℕ ↦ (0 : ℝ) * 1 := by funext _ _ _ _; ring
      rw [hzero, multinomial4Expect_const_mul, zero_mul]
    have e3 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .minus .minus) k
          (fun n1 n2 n3 _ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) *
              (-1 * ((1 + 1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) =
        (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          (-((k : ℝ) * (rp / (1 - S - Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (rp / (1 - S - Δ)) ^ 2) -
           (k : ℝ) * ((k : ℝ) - 1) * (rp / (1 - S - Δ)) * (ru / (1 - S - Δ)) +
           (k : ℝ) * ((k : ℝ) - 1) * (rp / (1 - S - Δ)) *
             ((1 - (rp + ru) / (1 - S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ))) +
           (k : ℝ) * ((k : ℝ) - 1) *
             ((1 - (rp + ru) / (1 - S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ))) *
             (ru / (1 - S - Δ))) := by
      have hp2 : condLinkProb Δ S rp rm rs ru .minus .plus .minus .plus =
          (1 - (rp + ru) / (1 - S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ)) := by
        have hsum := hp_mp
        rw [condLinkProb_minus_plus_plus_plus, condLinkProb_minus_plus_plus_minus,
          condLinkProb_minus_plus_minus_minus hmp] at hsum
        have heq : 1 - rp / (1 - S - Δ) - ru / (1 - S - Δ) -
            (1 - (rp + ru) / (1 - S - Δ)) * ((S - Δ) / (1 - 2 * Δ)) =
            (1 - (rp + ru) / (1 - S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ)) := by
          field_simp [hmp, h1m']
          ring
        linarith
      have hrew :
          (fun n1 n2 n3 _ : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) *
              (-1 * ((1 + 1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) =
          (fun n1 n2 n3 _ : ℕ ↦
            (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((-1 : ℝ) * (n1 : ℝ) ^ 2 + (-1 : ℝ) * ((n1 : ℝ) * (n3 : ℝ)) +
               ((n1 : ℝ) * (n2 : ℝ) + (n2 : ℝ) * (n3 : ℝ)))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add, multinomial4Expect_add,
        multinomial4Expect_add, multinomial4Expect_const_mul, multinomial4Expect_const_mul,
        multinomial4Expect_n1_sq hp_mp k, multinomial4Expect_n1_n3 hp_mp k,
        multinomial4Expect_n1_n2 hp_mp k, multinomial4Expect_n2_n3 hp_mp k, hp2]
      simp only [condLinkProb_minus_plus_plus_plus, condLinkProb_minus_plus_plus_minus]
      ring
    have e4 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .minus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .minus .minus) k
          (fun n1 n2 n3 _ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) *
              (-1 * ((1 + -1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) = 0 := by
      have hzero :
          (fun n1 n2 n3 _ : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) *
              (-1 * ((1 + -1) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / (μ * N / 2))) =
          fun _ _ _ _ : ℕ ↦ (0 : ℝ) * 1 := by funext _ _ _ _; ring
      rw [hzero, multinomial4Expect_const_mul, zero_mul]
    rw [e1, e2, e3, e4]
    field_simp [hN, hμ, hkne, hpp, hmp, h1p', h1m']
    ring
  have hsplit :
      (∑ k ∈ K, P k *
        (-rp +
         (1 - ε) * ((k : ℝ) - 1) / 2 * (rp + rs) *
           ((S + Δ - rp - rs) / (1 + 2 * Δ) - rp / (S + Δ)) +
         (1 + ε) * ((k : ℝ) - 1) / 2 * (rp + ru) *
           ((1 - S - Δ - rp - ru) / (1 - 2 * Δ) - rp / (1 - S - Δ)))) =
      -rp * (∑ k ∈ K, P k) +
       ((1 - ε) / 2 * (rp + rs) * ((S + Δ - rp - rs) / (1 + 2 * Δ) - rp / (S + Δ)) +
        (1 + ε) / 2 * (rp + ru) * ((1 - S - Δ - rp - ru) / (1 - 2 * Δ) - rp / (1 - S - Δ))) *
         (∑ k ∈ K, P k * ((k : ℝ) - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hPsum, sum_deg_sub_one_eq hPsum hPmean, fullPaRhoPlusRhs_def]
  field_simp [hN, hμ]
  ring

/-- Master-equation derivation of `d(ρ^-)/dt` (`main_v3_arXiv.tex`, Eq. (A6d) → Eq. (A10d)). -/
theorem fullMasterDrift_rhoMinus_eq {K : Finset ℕ} {P : ℕ → ℝ} {N μ Δ S : ℝ} (hN : N ≠ 0)
    (hμ : μ ≠ 0) (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (hPmean : ∑ k ∈ K, (k : ℝ) * P k = μ) (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) (ε rp rm rs ru : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p _ _ n3 n4 ↦
          s.toReal * ((1 - p.toReal) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2)) =
      fullPaRhoMinusRhs μ ε Δ S rm rs ru := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := stateClassDensity_denoms_ne_zero hsd
  have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
  have h1m' : 1 - Δ * 2 ≠ 0 := by intro h; apply h1m; linarith
  rw [fullMasterDrift_congr_k K P N ε Δ S rp rm rs ru _
    (fun k ↦ P k * (
      (-rm +
       (1 - ε) * ((k : ℝ) - 1) / 2 * (rm + rs) *
         ((S - Δ - rm - rs) / (1 - 2 * Δ) - rm / (S - Δ)) +
       (1 + ε) * ((k : ℝ) - 1) / 2 * (rm + ru) *
         ((1 - S + Δ - rm - ru) / (1 + 2 * Δ) - rm / (1 - S + Δ))) /
      (μ * N))), sum_mul_div_const]
  swap
  · intro k hkmem
    have hkne := hkpos k hkmem
    have hp_pm := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .plus .minus)
    have hp_mm := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .minus .minus)
    simp only [Spin.toReal_plus, Spin.toReal_minus]
    have e1 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus) k
          (fun _ n2 n3 n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) *
              (1 * ((1 - 1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) = 0 := by
      have hzero :
          (fun _ n2 n3 n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) *
              (1 * ((1 - 1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) =
          fun _ _ _ _ : ℕ ↦ (0 : ℝ) * 1 := by funext _ _ _ _; ring
      rw [hzero, multinomial4Expect_const_mul, zero_mul]
    have e2 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .minus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .minus .minus) k
          (fun _ n2 n3 n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) *
              (1 * ((1 - -1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) =
        (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) * (ru / (1 - S + Δ)) *
            ((1 - (rm + ru) / (1 - S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ))) +
           (k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rm + ru) / (1 - S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ))) * (rm / (1 - S + Δ)) -
           (k : ℝ) * ((k : ℝ) - 1) * (ru / (1 - S + Δ)) * (rm / (1 - S + Δ)) -
           ((k : ℝ) * (rm / (1 - S + Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (rm / (1 - S + Δ)) ^ 2)) := by
      have hrew :
          (fun _ n2 n3 n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) *
              (1 * ((1 - -1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) =
          (fun _ n2 n3 n4 : ℕ ↦
            (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              (((n2 : ℝ) * (n3 : ℝ) + (n3 : ℝ) * (n4 : ℝ)) +
               ((-1 : ℝ) * ((n2 : ℝ) * (n4 : ℝ)) + (-1 : ℝ) * (n4 : ℝ) ^ 2))) := by
        funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add, multinomial4Expect_add,
        multinomial4Expect_add, multinomial4Expect_const_mul, multinomial4Expect_const_mul,
        multinomial4Expect_n2_n3 hp_pm k, multinomial4Expect_n3_n4 hp_pm k,
        multinomial4Expect_n2_n4 hp_pm k, multinomial4Expect_n4_sq hp_pm k,
        condLinkProb_plus_minus_plus_minus hpm]
      simp only [condLinkProb_plus_minus_minus_plus, condLinkProb_plus_minus_minus_minus]
      ring
    have e3 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .minus .minus) k
          (fun n1 _ n3 n4 ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) *
              (-1 * ((1 - 1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) = 0 := by
      have hzero :
          (fun n1 _ n3 n4 : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) *
              (-1 * ((1 - 1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) =
          fun _ _ _ _ : ℕ ↦ (0 : ℝ) * 1 := by funext _ _ _ _; ring
      rw [hzero, multinomial4Expect_const_mul, zero_mul]
    have e4 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .minus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .minus .minus) k
          (fun n1 _ n3 n4 ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) *
              (-1 * ((1 - -1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) =
        (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          (-(k : ℝ) * ((k : ℝ) - 1) * (rs / (S - Δ)) * (rm / (S - Δ)) -
           ((k : ℝ) * (rm / (S - Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (rm / (S - Δ)) ^ 2) +
           (k : ℝ) * ((k : ℝ) - 1) * (rs / (S - Δ)) *
             ((1 - (rm + rs) / (S - Δ)) * ((S - Δ) / (1 - 2 * Δ))) +
           (k : ℝ) * ((k : ℝ) - 1) * (rm / (S - Δ)) *
             ((1 - (rm + rs) / (S - Δ)) * ((S - Δ) / (1 - 2 * Δ)))) := by
      have hp4 : condLinkProb Δ S rp rm rs ru .minus .minus .minus .minus =
          (1 - (rm + rs) / (S - Δ)) * ((S - Δ) / (1 - 2 * Δ)) := by
        have hsum := hp_mm
        rw [condLinkProb_minus_minus_plus_plus, condLinkProb_minus_minus_plus_minus,
          condLinkProb_minus_minus_minus_plus hmm] at hsum
        have heq : 1 - rs / (S - Δ) -
            (1 - (rm + rs) / (S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ)) -
            rm / (S - Δ) =
            (1 - (rm + rs) / (S - Δ)) * ((S - Δ) / (1 - 2 * Δ)) := by
          field_simp [hmm, h1m']
          ring
        linarith
      have hrew :
          (fun n1 _ n3 n4 : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) *
              (-1 * ((1 - -1) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / (μ * N / 2))) =
          (fun n1 _ n3 n4 : ℕ ↦
            (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((-1 : ℝ) * ((n1 : ℝ) * (n3 : ℝ)) + (-1 : ℝ) * (n3 : ℝ) ^ 2 +
               ((n1 : ℝ) * (n4 : ℝ) + (n3 : ℝ) * (n4 : ℝ)))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add, multinomial4Expect_add,
        multinomial4Expect_add, multinomial4Expect_const_mul, multinomial4Expect_const_mul,
        multinomial4Expect_n1_n3 hp_mm k, multinomial4Expect_n3_sq hp_mm k,
        multinomial4Expect_n1_n4 hp_mm k, multinomial4Expect_n3_n4 hp_mm k, hp4]
      simp only [condLinkProb_minus_minus_plus_plus, condLinkProb_minus_minus_plus_minus]
      ring
    rw [e1, e2, e3, e4]
    field_simp [hN, hμ, hkne, hpm, hmm, h1p', h1m']
    ring
  have hsplit :
      (∑ k ∈ K, P k *
        (-rm +
         (1 - ε) * ((k : ℝ) - 1) / 2 * (rm + rs) *
           ((S - Δ - rm - rs) / (1 - 2 * Δ) - rm / (S - Δ)) +
         (1 + ε) * ((k : ℝ) - 1) / 2 * (rm + ru) *
           ((1 - S + Δ - rm - ru) / (1 + 2 * Δ) - rm / (1 - S + Δ)))) =
      -rm * (∑ k ∈ K, P k) +
       ((1 - ε) / 2 * (rm + rs) * ((S - Δ - rm - rs) / (1 - 2 * Δ) - rm / (S - Δ)) +
        (1 + ε) / 2 * (rm + ru) * ((1 - S + Δ - rm - ru) / (1 + 2 * Δ) - rm / (1 - S + Δ))) *
         (∑ k ∈ K, P k * ((k : ℝ) - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hPsum, sum_deg_sub_one_eq hPsum hPmean, fullPaRhoMinusRhs_def]
  field_simp [hN, hμ]
  ring

/-- Master-equation derivation of `dρ^s/dt` (`main_v3_arXiv.tex`, Eq. (A6e) → Eq. (A10e)). -/
theorem fullMasterDrift_rhoSat_eq {K : Finset ℕ} {P : ℕ → ℝ} {N μ Δ S : ℝ} (hN : N ≠ 0)
    (hμ : μ ≠ 0) (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (hPmean : ∑ k ∈ K, (k : ℝ) * P k = μ) (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) (ε rp rm rs ru : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p n1 _ _ n4 ↦
          -s.toReal * p.toReal * (if p = .plus then (n4 : ℝ) else (n1 : ℝ)) / (μ * N / 2)) =
      fullPaRhoSatRhs μ ε Δ S rp rm rs ru := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := stateClassDensity_denoms_ne_zero hsd
  rw [fullMasterDrift_congr_k K P N ε Δ S rp rm rs ru _
    (fun k ↦ P k * (
      (-(1 - ε) * rs -
       (1 - ε) * ((k : ℝ) - 1) / 2 * rs * ((rp + rs) / (S + Δ) + (rm + rs) / (S - Δ)) +
       (1 + ε) * ((k : ℝ) - 1) / 2 * ((S - Δ) / (1 - 2 * Δ)) *
         (rp + ru) * (1 - (rp + ru) / (1 - S - Δ)) +
       (1 + ε) * ((k : ℝ) - 1) / 2 * ((S + Δ) / (1 + 2 * Δ)) *
         (rm + ru) * (1 - (rm + ru) / (1 - S + Δ))) /
      (μ * N))), sum_mul_div_const]
  swap
  · intro k hkmem
    have hkne := hkpos k hkmem
    have hp_pp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .plus .plus)
    have hp_pm := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .plus .minus)
    have hp_mp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .minus .plus)
    have hp_mm := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .minus .minus)
    simp only [Spin.toReal_plus, Spin.toReal_minus, reduceCtorEq, ↓reduceIte]
    have e1 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus) k
          (fun _ n2 _ n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) * (-1 * 1 * (n4 : ℝ) / (μ * N / 2))) =
        (-((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) * (rp / (S + Δ)) * (rs / (S + Δ)) +
           ((k : ℝ) * (rs / (S + Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (rs / (S + Δ)) ^ 2)) := by
      have hrew :
          (fun _ n2 _ n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) * (-1 * 1 * (n4 : ℝ) / (μ * N / 2))) =
          (fun _ n2 _ n4 : ℕ ↦
            (-((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) * ((n2 : ℝ) * (n4 : ℝ) + (n4 : ℝ) ^ 2)) := by
        funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n2_n4 hp_pp k, multinomial4Expect_n4_sq hp_pp k]
      simp only [condLinkProb_plus_plus_minus_plus, condLinkProb_plus_plus_minus_minus]
    have e2 : condMultinomial4Expect Δ S rp rm rs ru .plus .minus k
          (fun n1 n2 _ n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) * (-1 * -1 * (n1 : ℝ) / (μ * N / 2))) =
        (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rm + ru) / (1 - S + Δ)) * ((S + Δ) / (1 + 2 * Δ))) * (ru / (1 - S + Δ)) +
           (k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rm + ru) / (1 - S + Δ)) * ((S + Δ) / (1 + 2 * Δ))) * (rm / (1 - S + Δ))) := by
      unfold condMultinomial4Expect
      have hrew :
          (fun n1 n2 _ n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) * (-1 * -1 * (n1 : ℝ) / (μ * N / 2))) =
          (fun n1 n2 _ n4 : ℕ ↦
            (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n1 : ℝ) * (n2 : ℝ) + (n1 : ℝ) * (n4 : ℝ))) := by funext _ _ _ _; ring
      have hp1 : condLinkProb Δ S rp rm rs ru .plus .minus .plus .plus =
          (1 - (rm + ru) / (1 - S + Δ)) * ((S + Δ) / (1 + 2 * Δ)) := by
        have hsum := hp_pm
        rw [condLinkProb_plus_minus_minus_plus, condLinkProb_plus_minus_minus_minus,
          condLinkProb_plus_minus_plus_minus hpm] at hsum
        have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
        have heq : 1 - ru / (1 - S + Δ) -
            (1 - (rm + ru) / (1 - S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ)) -
            rm / (1 - S + Δ) =
            (1 - (rm + ru) / (1 - S + Δ)) * ((S + Δ) / (1 + 2 * Δ)) := by
          field_simp [hpm, h1p']
          ring
        linarith
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n1_n2 hp_pm k, multinomial4Expect_n1_n4 hp_pm k, hp1]
      simp only [condLinkProb_plus_minus_minus_plus, condLinkProb_plus_minus_minus_minus]
    have e3 : condMultinomial4Expect Δ S rp rm rs ru .minus .plus k
          (fun n1 _ n3 n4 ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) * (- -1 * 1 * (n4 : ℝ) / (μ * N / 2))) =
        (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) * (rp / (1 - S - Δ)) *
            ((1 - (rp + ru) / (1 - S - Δ)) * ((S - Δ) / (1 - 2 * Δ))) +
           (k : ℝ) * ((k : ℝ) - 1) * (ru / (1 - S - Δ)) *
            ((1 - (rp + ru) / (1 - S - Δ)) * ((S - Δ) / (1 - 2 * Δ)))) := by
      unfold condMultinomial4Expect
      have hrew :
          (fun n1 _ n3 n4 : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) * (- -1 * 1 * (n4 : ℝ) / (μ * N / 2))) =
          (fun n1 _ n3 n4 : ℕ ↦
            (((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n1 : ℝ) * (n4 : ℝ) + (n3 : ℝ) * (n4 : ℝ))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n1_n4 hp_mp k, multinomial4Expect_n3_n4 hp_mp k,
        condLinkProb_minus_plus_minus_minus hmp]
      simp only [condLinkProb_minus_plus_plus_plus, condLinkProb_minus_plus_plus_minus]
    have e4 : condMultinomial4Expect Δ S rp rm rs ru .minus .minus k
          (fun n1 _ n3 _ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) * (- -1 * -1 * (n1 : ℝ) / (μ * N / 2))) =
        (-((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          (((k : ℝ) * (rs / (S - Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (rs / (S - Δ)) ^ 2) +
           (k : ℝ) * ((k : ℝ) - 1) * (rs / (S - Δ)) * (rm / (S - Δ))) := by
      unfold condMultinomial4Expect
      have hrew :
          (fun n1 _ n3 _ : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) * (- -1 * -1 * (n1 : ℝ) / (μ * N / 2))) =
          (fun n1 _ n3 _ : ℕ ↦
            (-((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n1 : ℝ) ^ 2 + (n1 : ℝ) * (n3 : ℝ))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n1_sq hp_mm k, multinomial4Expect_n1_n3 hp_mm k]
      simp only [condLinkProb_minus_minus_plus_plus, condLinkProb_minus_minus_plus_minus]
    unfold condMultinomial4Expect at e2 e3 e4
    rw [e1, e2, e3, e4]
    have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
    have h1m' : 1 - Δ * 2 ≠ 0 := by intro h; apply h1m; linarith
    field_simp [hN, hμ, hkne, hpp, hpm, hmp, hmm, h1p', h1m']
    ring
  have hsplit :
      (∑ k ∈ K, P k *
        (-(1 - ε) * rs -
         (1 - ε) * ((k : ℝ) - 1) / 2 * rs * ((rp + rs) / (S + Δ) + (rm + rs) / (S - Δ)) +
         (1 + ε) * ((k : ℝ) - 1) / 2 * ((S - Δ) / (1 - 2 * Δ)) *
           (rp + ru) * (1 - (rp + ru) / (1 - S - Δ)) +
         (1 + ε) * ((k : ℝ) - 1) / 2 * ((S + Δ) / (1 + 2 * Δ)) *
           (rm + ru) * (1 - (rm + ru) / (1 - S + Δ)))) =
      -(1 - ε) * rs * (∑ k ∈ K, P k) +
       (-(1 - ε) / 2 * rs * ((rp + rs) / (S + Δ) + (rm + rs) / (S - Δ)) +
        (1 + ε) / 2 * ((S - Δ) / (1 - 2 * Δ)) * (rp + ru) * (1 - (rp + ru) / (1 - S - Δ)) +
        (1 + ε) / 2 * ((S + Δ) / (1 + 2 * Δ)) * (rm + ru) * (1 - (rm + ru) / (1 - S + Δ))) *
         (∑ k ∈ K, P k * ((k : ℝ) - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hPsum, sum_deg_sub_one_eq hPsum hPmean, fullPaRhoSatRhs_def]
  field_simp [hN, hμ]
  ring

/-- Master-equation derivation of `dρ^u/dt` (`main_v3_arXiv.tex`, Eq. (A6f) → Eq. (A10f)). -/
theorem fullMasterDrift_rhoUnsat_eq {K : Finset ℕ} {P : ℕ → ℝ} {N μ Δ S : ℝ} (hN : N ≠ 0)
    (hμ : μ ≠ 0) (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (hPmean : ∑ k ∈ K, (k : ℝ) * P k = μ) (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (hsd : ∀ s p : Spin, stateClassDensity Δ S s p ≠ 0) (ε rp rm rs ru : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p _ n2 n3 _ ↦
          s.toReal * p.toReal * (if p = .plus then (n3 : ℝ) else (n2 : ℝ)) / (μ * N / 2)) =
      fullPaRhoUnsatRhs μ ε Δ S rp rm rs ru := by
  obtain ⟨hpp, hpm, hmp, hmm⟩ := stateClassDensity_denoms_ne_zero hsd
  rw [fullMasterDrift_congr_k K P N ε Δ S rp rm rs ru _
    (fun k ↦ P k * (
      (-(1 + ε) * ru -
       (1 + ε) * ((k : ℝ) - 1) / 2 * ru * ((rp + ru) / (1 - S - Δ) + (rm + ru) / (1 - S + Δ)) +
       (1 - ε) * ((k : ℝ) - 1) / 2 * ((1 - S + Δ) / (1 + 2 * Δ)) *
         (rp + rs) * (1 - (rp + rs) / (S + Δ)) +
       (1 - ε) * ((k : ℝ) - 1) / 2 * ((1 - S - Δ) / (1 - 2 * Δ)) *
         (rm + rs) * (1 - (rm + rs) / (S - Δ))) /
      (μ * N))), sum_mul_div_const]
  swap
  · intro k hkmem
    have hkne := hkpos k hkmem
    have hp_pp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .plus .plus)
    have hp_pm := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .plus .minus)
    have hp_mp := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .minus .plus)
    have hp_mm := condLinkProb_sum4 h1p h1m rp rm rs ru (hsd .minus .minus)
    simp only [Spin.toReal_plus, Spin.toReal_minus, reduceCtorEq, ↓reduceIte]
    have e1 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .plus .minus .minus) k
          (fun _ n2 n3 n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) * (1 * 1 * (n3 : ℝ) / (μ * N / 2))) =
        (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) * (rp / (S + Δ)) *
            ((1 - (rp + rs) / (S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ))) +
           (k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rp + rs) / (S + Δ)) * ((1 - S + Δ) / (1 + 2 * Δ))) * (rs / (S + Δ))) := by
      have hrew :
          (fun _ n2 n3 n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * 1 * ε) / 2) * (1 * 1 * (n3 : ℝ) / (μ * N / 2))) =
          (fun _ n2 n3 n4 : ℕ ↦
            (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n2 : ℝ) * (n3 : ℝ) + (n3 : ℝ) * (n4 : ℝ))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n2_n3 hp_pp k, multinomial4Expect_n3_n4 hp_pp k,
        condLinkProb_plus_plus_plus_minus hpp h1p hp_pp]
      simp only [condLinkProb_plus_plus_minus_plus, condLinkProb_plus_plus_minus_minus]
    have e2 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .plus .minus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .plus .minus .minus .minus) k
          (fun _ n2 _ n4 ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) * (1 * -1 * (n2 : ℝ) / (μ * N / 2))) =
        (-((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          (((k : ℝ) * (ru / (1 - S + Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (ru / (1 - S + Δ)) ^ 2) +
           (k : ℝ) * ((k : ℝ) - 1) * (ru / (1 - S + Δ)) * (rm / (1 - S + Δ))) := by
      have hrew :
          (fun _ n2 _ n4 : ℕ ↦
            (((n2 : ℝ) + (n4 : ℝ)) / (k : ℝ)) *
              ((1 - 1 * -1 * ε) / 2) * (1 * -1 * (n2 : ℝ) / (μ * N / 2))) =
          (fun _ n2 _ n4 : ℕ ↦
            (-((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n2 : ℝ) ^ 2 + (n2 : ℝ) * (n4 : ℝ))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n2_sq hp_pm k, multinomial4Expect_n2_n4 hp_pm k]
      simp only [condLinkProb_plus_minus_minus_plus, condLinkProb_plus_minus_minus_minus]
    have e3 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .plus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .minus .plus .minus .minus) k
          (fun n1 _ n3 _ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) * (-1 * 1 * (n3 : ℝ) / (μ * N / 2))) =
        (-((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) * (rp / (1 - S - Δ)) * (ru / (1 - S - Δ)) +
           ((k : ℝ) * (ru / (1 - S - Δ)) + (k : ℝ) * ((k : ℝ) - 1) * (ru / (1 - S - Δ)) ^ 2)) := by
      have hrew :
          (fun n1 _ n3 _ : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * 1 * ε) / 2) * (-1 * 1 * (n3 : ℝ) / (μ * N / 2))) =
          (fun n1 _ n3 _ : ℕ ↦
            (-((1 + ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n1 : ℝ) * (n3 : ℝ) + (n3 : ℝ) ^ 2)) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n1_n3 hp_mp k, multinomial4Expect_n3_sq hp_mp k]
      simp only [condLinkProb_minus_plus_plus_plus, condLinkProb_minus_plus_plus_minus]
    have e4 :
        multinomial4Expect (condLinkProb Δ S rp rm rs ru .minus .minus .plus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .minus .plus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .plus .minus)
          (condLinkProb Δ S rp rm rs ru .minus .minus .minus .minus) k
          (fun n1 n2 n3 _ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) * (-1 * -1 * (n2 : ℝ) / (μ * N / 2))) =
        (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
          ((k : ℝ) * ((k : ℝ) - 1) * (rs / (S - Δ)) *
            ((1 - (rm + rs) / (S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ))) +
           (k : ℝ) * ((k : ℝ) - 1) *
            ((1 - (rm + rs) / (S - Δ)) * ((1 - S - Δ) / (1 - 2 * Δ))) * (rm / (S - Δ))) := by
      have hrew :
          (fun n1 n2 n3 _ : ℕ ↦
            (((n1 : ℝ) + (n3 : ℝ)) / (k : ℝ)) *
              ((1 - -1 * -1 * ε) / 2) * (-1 * -1 * (n2 : ℝ) / (μ * N / 2))) =
          (fun n1 n2 n3 _ : ℕ ↦
            (((1 - ε) / 2) / ((k : ℝ) * (μ * N / 2))) *
              ((n1 : ℝ) * (n2 : ℝ) + (n2 : ℝ) * (n3 : ℝ))) := by funext _ _ _ _; ring
      rw [hrew, multinomial4Expect_const_mul, multinomial4Expect_add,
        multinomial4Expect_n1_n2 hp_mm k, multinomial4Expect_n2_n3 hp_mm k,
        condLinkProb_minus_minus_minus_plus hmm]
      simp only [condLinkProb_minus_minus_plus_plus, condLinkProb_minus_minus_plus_minus]
    rw [e1, e2, e3, e4]
    have h1p' : 1 + Δ * 2 ≠ 0 := by intro h; apply h1p; linarith
    have h1m' : 1 - Δ * 2 ≠ 0 := by intro h; apply h1m; linarith
    field_simp [hN, hμ, hkne, hpp, hpm, hmp, hmm, h1p', h1m']
    ring
  have hsplit :
      (∑ k ∈ K, P k *
        (-(1 + ε) * ru -
         (1 + ε) * ((k : ℝ) - 1) / 2 * ru * ((rp + ru) / (1 - S - Δ) + (rm + ru) / (1 - S + Δ)) +
         (1 - ε) * ((k : ℝ) - 1) / 2 * ((1 - S + Δ) / (1 + 2 * Δ)) *
           (rp + rs) * (1 - (rp + rs) / (S + Δ)) +
         (1 - ε) * ((k : ℝ) - 1) / 2 * ((1 - S - Δ) / (1 - 2 * Δ)) *
           (rm + rs) * (1 - (rm + rs) / (S - Δ)))) =
      -(1 + ε) * ru * (∑ k ∈ K, P k) +
       (-(1 + ε) / 2 * ru * ((rp + ru) / (1 - S - Δ) + (rm + ru) / (1 - S + Δ)) +
        (1 - ε) / 2 * ((1 - S + Δ) / (1 + 2 * Δ)) * (rp + rs) * (1 - (rp + rs) / (S + Δ)) +
        (1 - ε) / 2 * ((1 - S - Δ) / (1 - 2 * Δ)) * (rm + rs) * (1 - (rm + rs) / (S - Δ))) *
         (∑ k ∈ K, P k * ((k : ℝ) - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hPsum, sum_deg_sub_one_eq hPsum hPmean, fullPaRhoUnsatRhs_def]
  field_simp [hN, hμ]
  ring

/-- Exact conservation of total active-link master-equation drift: evaluating `fullMasterDrift` on
the total active-link elementary variation `δρ` equals the sum of the four component drifts
`δρ^+ + δρ^- + δρ^s + δρ^u` (`main_v3_arXiv.tex`, Table 1 & Eq. (15)). -/
theorem fullMasterDrift_rho_eq_sum (K : Finset ℕ) (P : ℕ → ℝ) (N ε Δ S rp rm rs ru E : ℝ) :
    fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s _ n1 n2 n3 n4 ↦
          s.toReal * ((n1 : ℝ) + (n3 : ℝ) - (n2 : ℝ) - (n4 : ℝ)) / E) =
      fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p n1 n2 _ _ ↦
          s.toReal * ((1 + p.toReal) / 2) * ((n1 : ℝ) - (n2 : ℝ)) / E) +
      fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p _ _ n3 n4 ↦
          s.toReal * ((1 - p.toReal) / 2) * ((n3 : ℝ) - (n4 : ℝ)) / E) +
      fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p n1 _ _ n4 ↦
          -s.toReal * p.toReal * (if p = .plus then (n4 : ℝ) else (n1 : ℝ)) / E) +
      fullMasterDrift K P N ε Δ S rp rm rs ru
        (fun s p _ n2 n3 _ ↦
          s.toReal * p.toReal * (if p = .plus then (n3 : ℝ) else (n2 : ℝ)) / E) := by
  unfold fullMasterDrift condMultinomial4Expect
  simp only [← mul_add, ← Finset.sum_add_distrib, ← multinomial4Expect_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  apply congrArg
  funext n1 n2 n3 n4
  cases s <;> cases p <;>
    simp only [Spin.toReal_plus, Spin.toReal_minus, reduceCtorEq, ↓reduceIte] <;>
    ring

end MasterEquationDerivation

end Papers.arxiv_2606_05062

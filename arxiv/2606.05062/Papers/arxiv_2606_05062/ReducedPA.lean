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

public import Papers.arxiv_2606_05062.Defs
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Nat.Choose.Sum

/-!
# Partisan Voter Model on Complex Networks: Reduced Pair Approximation

Formalizes Appendix B of Jaume Llabrés, Maxi San Miguel, and Raúl Toral,
*Partisan voter model on complex networks: Dynamics of local ordering* (`arXiv:2606.05062v2`).
All results are proved under standard Lean axioms.

## Main declarations

- `stateClassDensity`: agent-class densities `x_s^p` expressed in terms of macroscopic imbalance `Δ`
  and satisfied-agent density `Σ` under equal preferences (`stateClassDensity_eq_classDensity`).
- `reducedDeltaRho`, `reducedCondProb`, `binomialWeight`: elementary link-density variation
  `(k - 2n) / E`, preference-independent conditional opposite-state neighbor probability
  `ρ / (1 ± 2Δ)`, and binomial degree-neighborhood weight `B_s(k, n)` (Equations (B3)–(B5)).
- `sum_binomialWeight`, `sum_mul_binomialWeight`, `sum_sq_mul_binomialWeight`,
  `sum_sub_two_mul_self_binomialWeight`: exact normalization and first two moments of `B_s(k, n)`
  (Equations (B10)–(B11)).
- `reducedMasterDrift`, `reducedPaDeltaRhs`, `reducedPaSigmaRhs`, `reducedPaRhoRhs`: reduced
  master-equation drift and closed 3-variable ODE system `(dΔ/dt, dΣ/dt, dρ/dt)`
  (Equations (B1), (B7)–(B9), (B12a)–(B12c); `reducedPaRhoRhs` uses the exact `ρ / (2μ)`
  prefactor, see `README.md ## Formalization Notes`).
- `reducedAnsatzPlus`, `reducedAnsatzMinus`, `reducedAnsatzSat`, `reducedAnsatzUnsat`: reduced
  four-component active-link closure `x_s^p x_{-s}^{p'} ρ / (x_s x_{-s})`, proved to sum to `ρ`
  and project the 6-variable PA ODEs onto the closed 3-variable PA ODEs identically.
- `isReducedPAFixedPoint_consensus_plus`, `isReducedPAFixedPoint_consensus_minus`,
  `isReducedPAFixedPoint_coexistence`, `reducedPa_coexistence_unique`,
  `reducedPa_coexistence_matches_fullPa`: consensus and coexistence stationary states
  (Equations (B13)–(B14)) and exact agreement with the full 6-variable PA coexistence state.

## Source correspondence

- `main_v3_arXiv.tex`, Appendix B, Equations (B1)–(B14).
-/

public section

namespace Papers.arxiv_2606_05062

open Finset Filter

section ClassDensitiesAndBinomial

/-- Agent-class density `x_s^p` parametrized by imbalance `Δ` and satisfied-agent density `Σ`
under equal preferences (`x_+^+ = (Σ + Δ)/2`, `x_-^- = (Σ - Δ)/2`, `x_-^+ = (1 - Σ - Δ)/2`,
`x_+^- = (1 - Σ + Δ)/2`). -/
@[expose] noncomputable def stateClassDensity (Δ S : ℝ) (s p : Spin) : ℝ :=
  match s, p with
  | .plus, .plus => (S + Δ) / 2
  | .minus, .minus => (S - Δ) / 2
  | .minus, .plus => (1 - S - Δ) / 2
  | .plus, .minus => (1 - S + Δ) / 2

@[simp]
theorem stateClassDensity_plus_plus (Δ S : ℝ) :
    stateClassDensity Δ S .plus .plus = (S + Δ) / 2 := rfl

@[simp]
theorem stateClassDensity_minus_minus (Δ S : ℝ) :
    stateClassDensity Δ S .minus .minus = (S - Δ) / 2 := rfl

@[simp]
theorem stateClassDensity_minus_plus (Δ S : ℝ) :
    stateClassDensity Δ S .minus .plus = (1 - S - Δ) / 2 := rfl

@[simp]
theorem stateClassDensity_plus_minus (Δ S : ℝ) :
    stateClassDensity Δ S .plus .minus = (1 - S + Δ) / 2 := rfl

/-- On any finite nonempty population with `EqualPreference p`, `stateClassDensity` coincides with
the empirical class density `classDensity s p σ π`. -/
theorem stateClassDensity_eq_classDensity {V : Type*} [Fintype V] [Nonempty V]
    {p : V → Spin} (hp : EqualPreference p) (s : V → Spin) (σ π : Spin) :
    stateClassDensity (imbalance s p) (satisfiedDensity s p) σ π = classDensity s p σ π := by
  cases σ <;> cases π
  · exact (classDensity_plus_plus_eq s p).symm
  · exact (classDensity_plus_minus_eq hp s).symm
  · exact (classDensity_minus_plus_eq hp s).symm
  · exact (classDensity_minus_minus_eq s p).symm

theorem sum_stateClassDensity (Δ S : ℝ) :
    stateClassDensity Δ S .plus .plus + stateClassDensity Δ S .minus .plus +
      stateClassDensity Δ S .plus .minus + stateClassDensity Δ S .minus .minus = 1 := by
  simp only [stateClassDensity_plus_plus, stateClassDensity_minus_plus,
    stateClassDensity_plus_minus, stateClassDensity_minus_minus]
  ring

theorem stateClassDensity_plus_add (Δ S : ℝ) :
    stateClassDensity Δ S .plus .plus + stateClassDensity Δ S .plus .minus = (1 + 2 * Δ) / 2 := by
  simp only [stateClassDensity_plus_plus, stateClassDensity_plus_minus]
  ring

theorem stateClassDensity_minus_add (Δ S : ℝ) :
    stateClassDensity Δ S .minus .plus + stateClassDensity Δ S .minus .minus = (1 - 2 * Δ) / 2 := by
  simp only [stateClassDensity_minus_plus, stateClassDensity_minus_minus]
  ring

/-- Elementary variation `δρ(s → -s, n) = (k - 2n) / E` of the total active-link density under a
single flip of a node of degree `k` having `n` opposite-state neighbors
(`main_v3_arXiv.tex`, Eq. (B3)). -/
@[expose] noncomputable def reducedDeltaRho (k n : ℕ) (E : ℝ) : ℝ :=
  ((k : ℝ) - 2 * (n : ℝ)) / E

theorem reducedDeltaRho_def (k n : ℕ) (E : ℝ) :
    reducedDeltaRho k n E = ((k : ℝ) - 2 * (n : ℝ)) / E := rfl

/-- Preference-independent reduced conditional probability `P(-s | s) = ρ / (2 x_s)` of selecting
a neighbor in the opposite state (`main_v3_arXiv.tex`, Eq. (B4)). -/
@[expose] noncomputable def reducedCondProb (Δ ρ : ℝ) (s : Spin) : ℝ :=
  match s with
  | .plus => ρ / (1 + 2 * Δ)
  | .minus => ρ / (1 - 2 * Δ)

@[simp]
theorem reducedCondProb_plus (Δ ρ : ℝ) :
    reducedCondProb Δ ρ .plus = ρ / (1 + 2 * Δ) := rfl

@[simp]
theorem reducedCondProb_minus (Δ ρ : ℝ) :
    reducedCondProb Δ ρ .minus = ρ / (1 - 2 * Δ) := rfl

/-- Binomial probability `B_s(k, n) = choose k n * q^n * (1 - q)^(k - n)` that a node of state `s`
and degree `k` has `n` neighbors in the opposite state (`main_v3_arXiv.tex`, Eq. (B5)). -/
@[expose] noncomputable def binomialWeight (k n : ℕ) (q : ℝ) : ℝ :=
  (Nat.choose k n : ℝ) * q ^ n * (1 - q) ^ (k - n)

theorem binomialWeight_def (k n : ℕ) (q : ℝ) :
    binomialWeight k n q = (Nat.choose k n : ℝ) * q ^ n * (1 - q) ^ (k - n) := rfl

/-- Normalization `∑_{n=0}^k B_s(k, n) = 1` of the binomial neighborhood weights. -/
theorem sum_binomialWeight (k : ℕ) (q : ℝ) :
    ∑ n ∈ Finset.range (k + 1), binomialWeight k n q = 1 := by
  have h := add_pow q (1 - q) k
  have h1 : q + (1 - q) = 1 := by ring
  rw [h1, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [binomialWeight_def]
  ring

private theorem succ_mul_choose_nat (k m : ℕ) :
    (k + 1) * Nat.choose k m = Nat.choose (k + 1) (m + 1) * (m + 1) := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have hz : Nat.choose 1 (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz]
  | succ k ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 := ih m
      have h2 := ih (m + 1)
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢
      linarith

private theorem succ_mul_binomialWeight (k m : ℕ) (q : ℝ) :
    ((m + 1 : ℕ) : ℝ) * binomialWeight (k + 1) (m + 1) q =
      ((k + 1 : ℕ) : ℝ) * q * binomialWeight k m q := by
  have hchoose : ((k + 1 : ℕ) : ℝ) * (Nat.choose k m : ℝ) =
      (Nat.choose (k + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast succ_mul_choose_nat k m
  simp only [binomialWeight_def, Nat.succ_sub_succ_eq_sub, pow_succ']
  calc
    ((m + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) (m + 1) : ℝ) * (q * q ^ m) * (1 - q) ^ (k - m))
      = ((Nat.choose (k + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * q * q ^ m * (1 - q) ^ (k - m) := by
          ring
    _ = (((k + 1 : ℕ) : ℝ) * (Nat.choose k m : ℝ)) * q * q ^ m * (1 - q) ^ (k - m) := by
          rw [hchoose]
    _ = ((k + 1 : ℕ) : ℝ) * q * ((Nat.choose k m : ℝ) * q ^ m * (1 - q) ^ (k - m)) := by
          ring

/-- First binomial moment `⟨n⟩ = ∑_{n=0}^k n B_s(k, n) = k q` (`main_v3_arXiv.tex`, Eq. (B10)). -/
theorem sum_mul_binomialWeight (k : ℕ) (q : ℝ) :
    ∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n q = (k : ℝ) * q := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    simp_rw [succ_mul_binomialWeight, ← Finset.mul_sum, sum_binomialWeight, mul_one]

/-- Second binomial moment `⟨n^2⟩ = ∑_{n=0}^k n^2 B_s(k, n) = k q + k(k - 1) q^2`
(`main_v3_arXiv.tex`, Eq. (B11)). -/
theorem sum_sq_mul_binomialWeight (k : ℕ) (q : ℝ) :
    ∑ n ∈ Finset.range (k + 1), (n : ℝ) ^ 2 * binomialWeight k n q =
      (k : ℝ) * q + (k : ℝ) * ((k : ℝ) - 1) * q ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    have hterm : ∀ m : ℕ,
        ((m + 1 : ℕ) : ℝ) ^ 2 * binomialWeight (k + 1) (m + 1) q =
          ((k + 1 : ℕ) : ℝ) * q *
            ((m : ℝ) * binomialWeight k m q + binomialWeight k m q) := by
      intro m
      have hs := succ_mul_binomialWeight k m q
      calc
        ((m + 1 : ℕ) : ℝ) ^ 2 * binomialWeight (k + 1) (m + 1) q
          = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * binomialWeight (k + 1) (m + 1) q) := by
              ring
        _ = ((m + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * q * binomialWeight k m q) := by
              rw [hs]
        _ = ((k + 1 : ℕ) : ℝ) * q *
              ((m : ℝ) * binomialWeight k m q + binomialWeight k m q) := by
              push_cast
              ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_mul_binomialWeight,
      sum_binomialWeight]
    push_cast
    ring

/-- Mixed binomial expectation `⟨(k - 2n) n⟩ = k(k - 2) q - 2 k(k - 1) q^2` appearing in the
reduced active-link evolution equation (`main_v3_arXiv.tex`, Eqs. (B9)–(B11)). -/
theorem sum_sub_two_mul_self_binomialWeight (k : ℕ) (q : ℝ) :
    ∑ n ∈ Finset.range (k + 1), ((k : ℝ) - 2 * (n : ℝ)) * (n : ℝ) * binomialWeight k n q =
      (k : ℝ) * ((k : ℝ) - 2) * q - 2 * (k : ℝ) * ((k : ℝ) - 1) * q ^ 2 := by
  have hterm : ∀ n : ℕ,
      ((k : ℝ) - 2 * (n : ℝ)) * (n : ℝ) * binomialWeight k n q =
        (k : ℝ) * ((n : ℝ) * binomialWeight k n q) -
          2 * ((n : ℝ) ^ 2 * binomialWeight k n q) := by
    intro n
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mul_binomialWeight,
    sum_sq_mul_binomialWeight]
  ring

end ClassDensitiesAndBinomial

section ReducedMasterAndODE

/-- Reduced pair-approximation master-equation drift `(1 / δt) ∑_{k,s,p,n} P(s,p,k,n) P_{s→-s} δX`
with `δt = 1 / N` and `P(s, p, k, n) = x_s^p P_k B_s(k, n)` (`main_v3_arXiv.tex`, Eq. (B1)). -/
@[expose] noncomputable def reducedMasterDrift (K : Finset ℕ) (P : ℕ → ℝ) (N ε Δ S ρ : ℝ)
    (δX : Spin → Spin → ℕ → ℕ → ℝ) : ℝ :=
  N * ∑ k ∈ K, ∑ s : Spin, ∑ p : Spin, ∑ n ∈ Finset.range (k + 1),
    stateClassDensity Δ S s p * P k * binomialWeight k n (reducedCondProb Δ ρ s) *
      nbhdFlipProb ε s p k n * δX s p k n

theorem reducedMasterDrift_def (K : Finset ℕ) (P : ℕ → ℝ) (N ε Δ S ρ : ℝ)
    (δX : Spin → Spin → ℕ → ℕ → ℝ) :
    reducedMasterDrift K P N ε Δ S ρ δX =
      N * ∑ k ∈ K, ∑ s : Spin, ∑ p : Spin, ∑ n ∈ Finset.range (k + 1),
        stateClassDensity Δ S s p * P k * binomialWeight k n (reducedCondProb Δ ρ s) *
          nbhdFlipProb ε s p k n * δX s p k n := rfl

/-- Right-hand side of the reduced pair-approximation ODE for imbalance `Δ`
(`main_v3_arXiv.tex`, Eq. (B12a)). -/
@[expose] noncomputable def reducedPaDeltaRhs (ε Δ S ρ : ℝ) : ℝ :=
  ε * Δ * ρ * (1 - 2 * S) / (1 - 4 * Δ ^ 2)

theorem reducedPaDeltaRhs_def (ε Δ S ρ : ℝ) :
    reducedPaDeltaRhs ε Δ S ρ = ε * Δ * ρ * (1 - 2 * S) / (1 - 4 * Δ ^ 2) := rfl

/-- Right-hand side of the reduced pair-approximation ODE for satisfied-agent density `Σ`
(`main_v3_arXiv.tex`, Eq. (B12b)). -/
@[expose] noncomputable def reducedPaSigmaRhs (ε Δ S ρ : ℝ) : ℝ :=
  1 / 2 * (ρ * (1 + ε - 4 * ε * Δ ^ 2 - 2 * S) / (1 - 4 * Δ ^ 2))

theorem reducedPaSigmaRhs_def (ε Δ S ρ : ℝ) :
    reducedPaSigmaRhs ε Δ S ρ =
      1 / 2 * (ρ * (1 + ε - 4 * ε * Δ ^ 2 - 2 * S) / (1 - 4 * Δ ^ 2)) := rfl

/-- Right-hand side of the reduced pair-approximation ODE for total active-link density `ρ`
(`main_v3_arXiv.tex`, Eq. (B12c), with exact `ρ / (2μ)` prefactor). -/
@[expose] noncomputable def reducedPaRhoRhs (μ ε Δ S ρ : ℝ) : ℝ :=
  ρ / (2 * μ) *
    ((1 + 2 * Δ - ε * (2 * S - 1)) / (1 + 2 * Δ) *
        (μ - 2 - 2 * (μ - 1) * ρ / (1 + 2 * Δ)) +
      (1 - 2 * Δ - ε * (2 * S - 1)) / (1 - 2 * Δ) *
        (μ - 2 - 2 * (μ - 1) * ρ / (1 - 2 * Δ)))

theorem reducedPaRhoRhs_def (μ ε Δ S ρ : ℝ) :
    reducedPaRhoRhs μ ε Δ S ρ =
      ρ / (2 * μ) *
        ((1 + 2 * Δ - ε * (2 * S - 1)) / (1 + 2 * Δ) *
            (μ - 2 - 2 * (μ - 1) * ρ / (1 + 2 * Δ)) +
          (1 - 2 * Δ - ε * (2 * S - 1)) / (1 - 2 * Δ) *
            (μ - 2 - 2 * (μ - 1) * ρ / (1 - 2 * Δ))) := rfl

private theorem reducedMasterDrift_eq_sum_spin (K : Finset ℕ) (P : ℕ → ℝ) (N ε Δ S ρ : ℝ)
    (δX : Spin → Spin → ℕ → ℕ → ℝ) :
    reducedMasterDrift K P N ε Δ S ρ δX =
      ∑ s : Spin, ∑ p : Spin, ∑ k ∈ K, ∑ n ∈ Finset.range (k + 1),
        N * (stateClassDensity Δ S s p * P k * binomialWeight k n (reducedCondProb Δ ρ s) *
          nbhdFlipProb ε s p k n * δX s p k n) := by
  rw [reducedMasterDrift_def, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := K), Finset.mul_sum]

/-- Master-equation drift for `Δ` (`δΔ = -s / N`) reduces to the binomial expectation formula
(`main_v3_arXiv.tex`, Eq. (B7)). -/
theorem reducedMasterDrift_delta_eq_moment {K : Finset ℕ} {P : ℕ → ℝ} {N : ℝ} (hN : N ≠ 0)
    (ε Δ S ρ : ℝ) :
    reducedMasterDrift K P N ε Δ S ρ (fun s _ _ _ ↦ -s.toReal / N) =
      -(1 / 2) * ∑ s : Spin, ∑ p : Spin,
        s.toReal * stateClassDensity Δ S s p * (1 - s.toReal * p.toReal * ε) *
          ∑ k ∈ K, (P k / (k : ℝ)) *
            ∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s) := by
  rw [reducedMasterDrift_eq_sum_spin]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [nbhdFlipProb_def, flipProb_def]
  field_simp [hN]

/-- Master-equation drift for `Σ` (`δΣ = -s p / N`) reduces to the binomial expectation formula
(`main_v3_arXiv.tex`, Eq. (B8)). -/
theorem reducedMasterDrift_sigma_eq_moment {K : Finset ℕ} {P : ℕ → ℝ} {N : ℝ} (hN : N ≠ 0)
    (ε Δ S ρ : ℝ) :
    reducedMasterDrift K P N ε Δ S ρ (fun s p _ _ ↦ -(s.toReal * p.toReal) / N) =
      -(1 / 2) * ∑ s : Spin, ∑ p : Spin,
        s.toReal * p.toReal * stateClassDensity Δ S s p * (1 - s.toReal * p.toReal * ε) *
          ∑ k ∈ K, (P k / (k : ℝ)) *
            ∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s) := by
  rw [reducedMasterDrift_eq_sum_spin]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [nbhdFlipProb_def, flipProb_def]
  field_simp [hN]

/-- Master-equation drift for `ρ` (`δρ = (k - 2n) / E` with `E = μ N / 2`) reduces to the
binomial expectation formula (`main_v3_arXiv.tex`, Eq. (B9)). -/
theorem reducedMasterDrift_rho_eq_moment {K : Finset ℕ} {P : ℕ → ℝ} {N μ : ℝ} (hN : N ≠ 0)
    (hμ : μ ≠ 0) (ε Δ S ρ : ℝ) :
    reducedMasterDrift K P N ε Δ S ρ (fun _ _ k n ↦ reducedDeltaRho k n (μ * N / 2)) =
      (1 / μ) * ∑ s : Spin, ∑ p : Spin,
        stateClassDensity Δ S s p * (1 - s.toReal * p.toReal * ε) *
          ∑ k ∈ K, (P k / (k : ℝ)) *
            ∑ n ∈ Finset.range (k + 1),
              ((k : ℝ) - 2 * (n : ℝ)) * (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s) := by
  rw [reducedMasterDrift_eq_sum_spin]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [nbhdFlipProb_def, flipProb_def, reducedDeltaRho_def]
  field_simp [hN, hμ]

/-- Evaluating the reduced master equation for `Δ` yields `reducedPaDeltaRhs`
(`main_v3_arXiv.tex`, Eq. (B12a)). -/
theorem reducedMasterDrift_delta_eq {K : Finset ℕ} {P : ℕ → ℝ} {N Δ : ℝ} (hN : N ≠ 0)
    (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0) (ε S ρ : ℝ) :
    reducedMasterDrift K P N ε Δ S ρ (fun s _ _ _ ↦ -s.toReal / N) =
      reducedPaDeltaRhs ε Δ S ρ := by
  rw [reducedMasterDrift_delta_eq_moment hN]
  have hinner : ∀ s : Spin,
      (∑ k ∈ K, (P k / (k : ℝ)) *
        ∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s)) =
      reducedCondProb Δ ρ s := by
    intro s
    have hk : ∀ k ∈ K,
        (P k / (k : ℝ)) *
          (∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s)) =
        P k * reducedCondProb Δ ρ s := by
      intro k hkmem
      rw [sum_mul_binomialWeight]
      have hkne := hkpos k hkmem
      field_simp [hkne]
    rw [Finset.sum_congr rfl hk, ← Finset.sum_mul, hPsum, one_mul]
  simp_rw [hinner, Spin.sum_univ, Spin.toReal_plus, Spin.toReal_minus, stateClassDensity_plus_plus,
    stateClassDensity_plus_minus, stateClassDensity_minus_plus, stateClassDensity_minus_minus,
    reducedCondProb_plus, reducedCondProb_minus, reducedPaDeltaRhs_def]
  have hsq : 1 - 4 * Δ ^ 2 = (1 + 2 * Δ) * (1 - 2 * Δ) := by ring
  rw [hsq]
  field_simp [h1p, h1m]
  ring

/-- Evaluating the reduced master equation for `Σ` yields `reducedPaSigmaRhs`
(`main_v3_arXiv.tex`, Eq. (B12b)). -/
theorem reducedMasterDrift_sigma_eq {K : Finset ℕ} {P : ℕ → ℝ} {N Δ : ℝ} (hN : N ≠ 0)
    (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0) (ε S ρ : ℝ) :
    reducedMasterDrift K P N ε Δ S ρ (fun s p _ _ ↦ -(s.toReal * p.toReal) / N) =
      reducedPaSigmaRhs ε Δ S ρ := by
  rw [reducedMasterDrift_sigma_eq_moment hN]
  have hinner : ∀ s : Spin,
      (∑ k ∈ K, (P k / (k : ℝ)) *
        ∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s)) =
      reducedCondProb Δ ρ s := by
    intro s
    have hk : ∀ k ∈ K,
        (P k / (k : ℝ)) *
          (∑ n ∈ Finset.range (k + 1), (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s)) =
        P k * reducedCondProb Δ ρ s := by
      intro k hkmem
      rw [sum_mul_binomialWeight]
      have hkne := hkpos k hkmem
      field_simp [hkne]
    rw [Finset.sum_congr rfl hk, ← Finset.sum_mul, hPsum, one_mul]
  simp_rw [hinner, Spin.sum_univ, Spin.toReal_plus, Spin.toReal_minus, stateClassDensity_plus_plus,
    stateClassDensity_plus_minus, stateClassDensity_minus_plus, stateClassDensity_minus_minus,
    reducedCondProb_plus, reducedCondProb_minus, reducedPaSigmaRhs_def]
  have hsq : 1 - 4 * Δ ^ 2 = (1 + 2 * Δ) * (1 - 2 * Δ) := by ring
  rw [hsq]
  field_simp [h1p, h1m]
  ring

/-- Evaluating the reduced master equation for `ρ` yields `reducedPaRhoRhs`
(`main_v3_arXiv.tex`, Eq. (B12c), with exact `ρ / (2μ)` prefactor). -/
theorem reducedMasterDrift_rho_eq {K : Finset ℕ} {P : ℕ → ℝ} {N μ : ℝ} (hN : N ≠ 0)
    (hμ : μ ≠ 0) (hkpos : ∀ k ∈ K, (k : ℝ) ≠ 0) (hPsum : ∑ k ∈ K, P k = 1)
    (hPmean : ∑ k ∈ K, (k : ℝ) * P k = μ) (ε Δ S ρ : ℝ) :
    reducedMasterDrift K P N ε Δ S ρ (fun _ _ k n ↦ reducedDeltaRho k n (μ * N / 2)) =
      reducedPaRhoRhs μ ε Δ S ρ := by
  rw [reducedMasterDrift_rho_eq_moment hN hμ]
  have hinner : ∀ s : Spin,
      (∑ k ∈ K, (P k / (k : ℝ)) *
        ∑ n ∈ Finset.range (k + 1),
          ((k : ℝ) - 2 * (n : ℝ)) * (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s)) =
      (μ - 2) * reducedCondProb Δ ρ s - 2 * (μ - 1) * reducedCondProb Δ ρ s ^ 2 := by
    intro s
    have hk : ∀ k ∈ K,
        (P k / (k : ℝ)) *
          (∑ n ∈ Finset.range (k + 1),
            ((k : ℝ) - 2 * (n : ℝ)) * (n : ℝ) * binomialWeight k n (reducedCondProb Δ ρ s)) =
        (((k : ℝ) * P k - 2 * P k) * reducedCondProb Δ ρ s -
          2 * ((k : ℝ) * P k - P k) * reducedCondProb Δ ρ s ^ 2) := by
      intro k hkmem
      rw [sum_sub_two_mul_self_binomialWeight]
      have hkne := hkpos k hkmem
      field_simp [hkne]
    rw [Finset.sum_congr rfl hk, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hPmean, hPsum]
    ring
  have hlin : ∀ r : ℝ,
      (μ - 2) * r - 2 * (μ - 1) * r ^ 2 = r * (μ - 2 - 2 * (μ - 1) * r) := fun r ↦ by ring
  simp_rw [hinner, Spin.sum_univ, Spin.toReal_plus, Spin.toReal_minus, stateClassDensity_plus_plus,
    stateClassDensity_plus_minus, stateClassDensity_minus_plus, stateClassDensity_minus_minus,
    reducedCondProb_plus, reducedCondProb_minus, hlin, reducedPaRhoRhs_def]
  field_simp [hμ]
  ring

end ReducedMasterAndODE

section ProjectionFromFullPA

/-- Reduced active-link ansatz `ρ^+ = x_+^+ x_-^+ ρ / (x_+ x_-) = (Σ + Δ)(1 - Σ - Δ) ρ / (1 - 4Δ^2)`
(`main_v3_arXiv.tex`, Appendix B). -/
@[expose] noncomputable def reducedAnsatzPlus (Δ S ρ : ℝ) : ℝ :=
  (S + Δ) * (1 - S - Δ) * ρ / (1 - 4 * Δ ^ 2)

theorem reducedAnsatzPlus_def (Δ S ρ : ℝ) :
    reducedAnsatzPlus Δ S ρ = (S + Δ) * (1 - S - Δ) * ρ / (1 - 4 * Δ ^ 2) := rfl

/-- Reduced active-link ansatz `ρ^- = x_+^- x_-^- ρ / (x_+ x_-) = (1 - Σ + Δ)(Σ - Δ) ρ / (1 - 4Δ^2)`
(`main_v3_arXiv.tex`, Appendix B). -/
@[expose] noncomputable def reducedAnsatzMinus (Δ S ρ : ℝ) : ℝ :=
  (1 - S + Δ) * (S - Δ) * ρ / (1 - 4 * Δ ^ 2)

theorem reducedAnsatzMinus_def (Δ S ρ : ℝ) :
    reducedAnsatzMinus Δ S ρ = (1 - S + Δ) * (S - Δ) * ρ / (1 - 4 * Δ ^ 2) := rfl

/-- Reduced active-link ansatz `ρ^s = x_+^+ x_-^- ρ / (x_+ x_-) = (Σ + Δ)(Σ - Δ) ρ / (1 - 4Δ^2)`
(`main_v3_arXiv.tex`, Appendix B). -/
@[expose] noncomputable def reducedAnsatzSat (Δ S ρ : ℝ) : ℝ :=
  (S + Δ) * (S - Δ) * ρ / (1 - 4 * Δ ^ 2)

theorem reducedAnsatzSat_def (Δ S ρ : ℝ) :
    reducedAnsatzSat Δ S ρ = (S + Δ) * (S - Δ) * ρ / (1 - 4 * Δ ^ 2) := rfl

/-- Reduced active-link ansatz
`ρ^u = x_+^- x_-^+ ρ / (x_+ x_-) = (1 - Σ + Δ)(1 - Σ - Δ) ρ / (1 - 4Δ^2)`. -/
@[expose] noncomputable def reducedAnsatzUnsat (Δ S ρ : ℝ) : ℝ :=
  (1 - S + Δ) * (1 - S - Δ) * ρ / (1 - 4 * Δ ^ 2)

theorem reducedAnsatzUnsat_def (Δ S ρ : ℝ) :
    reducedAnsatzUnsat Δ S ρ = (1 - S + Δ) * (1 - S - Δ) * ρ / (1 - 4 * Δ ^ 2) := rfl

private theorem div_one_sub_four_sq {Δ : ℝ} (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0) (a : ℝ) :
    a / (1 - 4 * Δ ^ 2) = a * (1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹ := by
  have h : (1 - 4 * Δ ^ 2) * ((1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹) = 1 := by
    calc (1 - 4 * Δ ^ 2) * ((1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹)
        = ((1 + 2 * Δ) * (1 + 2 * Δ)⁻¹) * ((1 - 2 * Δ) * (1 - 2 * Δ)⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ h1p, mul_inv_cancel₀ h1m]
      _ = 1 := mul_one 1
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right h]
  ring

/-- The four reduced active-link ansatz components sum identically to `ρ` whenever
`1 + 2Δ ≠ 0` and `1 - 2Δ ≠ 0`. -/
theorem sum_reducedAnsatz {Δ : ℝ} (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0) (S ρ : ℝ) :
    reducedAnsatzPlus Δ S ρ + reducedAnsatzMinus Δ S ρ +
      reducedAnsatzSat Δ S ρ + reducedAnsatzUnsat Δ S ρ = ρ := by
  rw [reducedAnsatzPlus_def, reducedAnsatzMinus_def, reducedAnsatzSat_def,
    reducedAnsatzUnsat_def, div_one_sub_four_sq h1p h1m, div_one_sub_four_sq h1p h1m,
    div_one_sub_four_sq h1p h1m, div_one_sub_four_sq h1p h1m]
  have hp := mul_inv_cancel₀ h1p
  have hm := mul_inv_cancel₀ h1m
  calc
    (S + Δ) * (1 - S - Δ) * ρ * (1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹ +
      (1 - S + Δ) * (S - Δ) * ρ * (1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹ +
      (S + Δ) * (S - Δ) * ρ * (1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹ +
      (1 - S + Δ) * (1 - S - Δ) * ρ * (1 + 2 * Δ)⁻¹ * (1 - 2 * Δ)⁻¹
      = ρ * ((1 + 2 * Δ) * (1 + 2 * Δ)⁻¹) * ((1 - 2 * Δ) * (1 - 2 * Δ)⁻¹) := by ring
    _ = ρ := by rw [hp, hm]; ring

/-- Right-hand side of the 6-variable PA ODE for `ρ^+` (with exact `1 ± 2Δ` group denominators). -/
@[expose] noncomputable def fullPaRhoPlusRhs (μ ε Δ S rp rs ru : ℝ) : ℝ :=
  -rp / μ +
    (μ - 1) / (2 * μ) * (1 - ε) * (rp + rs) *
      ((S + Δ - rp - rs) / (1 + 2 * Δ) - rp / (S + Δ)) +
    (μ - 1) / (2 * μ) * (1 + ε) * (rp + ru) *
      ((1 - S - Δ - rp - ru) / (1 - 2 * Δ) - rp / (1 - S - Δ))

theorem fullPaRhoPlusRhs_def (μ ε Δ S rp rs ru : ℝ) :
    fullPaRhoPlusRhs μ ε Δ S rp rs ru =
      -rp / μ +
        (μ - 1) / (2 * μ) * (1 - ε) * (rp + rs) *
          ((S + Δ - rp - rs) / (1 + 2 * Δ) - rp / (S + Δ)) +
        (μ - 1) / (2 * μ) * (1 + ε) * (rp + ru) *
          ((1 - S - Δ - rp - ru) / (1 - 2 * Δ) - rp / (1 - S - Δ)) := rfl

/-- Right-hand side of the 6-variable PA ODE for `ρ^-` (with exact `1 ± 2Δ` group denominators). -/
@[expose] noncomputable def fullPaRhoMinusRhs (μ ε Δ S rm rs ru : ℝ) : ℝ :=
  -rm / μ +
    (μ - 1) / (2 * μ) * (1 - ε) * (rm + rs) *
      ((S - Δ - rm - rs) / (1 - 2 * Δ) - rm / (S - Δ)) +
    (μ - 1) / (2 * μ) * (1 + ε) * (rm + ru) *
      ((1 - S + Δ - rm - ru) / (1 + 2 * Δ) - rm / (1 - S + Δ))

theorem fullPaRhoMinusRhs_def (μ ε Δ S rm rs ru : ℝ) :
    fullPaRhoMinusRhs μ ε Δ S rm rs ru =
      -rm / μ +
        (μ - 1) / (2 * μ) * (1 - ε) * (rm + rs) *
          ((S - Δ - rm - rs) / (1 - 2 * Δ) - rm / (S - Δ)) +
        (μ - 1) / (2 * μ) * (1 + ε) * (rm + ru) *
          ((1 - S + Δ - rm - ru) / (1 + 2 * Δ) - rm / (1 - S + Δ)) := rfl

/-- Right-hand side of the 6-variable PA ODE for `ρ^s` (with exact `1 ± 2Δ` group denominators). -/
@[expose] noncomputable def fullPaRhoSatRhs (μ ε Δ S rp rm rs ru : ℝ) : ℝ :=
  -(1 - ε) / μ * rs -
    (1 - ε) * (μ - 1) / (2 * μ) * rs * ((rp + rs) / (S + Δ) + (rm + rs) / (S - Δ)) +
    (1 + ε) * (μ - 1) / (2 * μ) * ((S - Δ) / (1 - 2 * Δ)) * (rp + ru) *
      (1 - (rp + ru) / (1 - S - Δ)) +
    (1 + ε) * (μ - 1) / (2 * μ) * ((S + Δ) / (1 + 2 * Δ)) * (rm + ru) *
      (1 - (rm + ru) / (1 - S + Δ))

theorem fullPaRhoSatRhs_def (μ ε Δ S rp rm rs ru : ℝ) :
    fullPaRhoSatRhs μ ε Δ S rp rm rs ru =
      -(1 - ε) / μ * rs -
        (1 - ε) * (μ - 1) / (2 * μ) * rs * ((rp + rs) / (S + Δ) + (rm + rs) / (S - Δ)) +
        (1 + ε) * (μ - 1) / (2 * μ) * ((S - Δ) / (1 - 2 * Δ)) * (rp + ru) *
          (1 - (rp + ru) / (1 - S - Δ)) +
        (1 + ε) * (μ - 1) / (2 * μ) * ((S + Δ) / (1 + 2 * Δ)) * (rm + ru) *
          (1 - (rm + ru) / (1 - S + Δ)) := rfl

/-- Right-hand side of the 6-variable PA ODE for `ρ^u` (with exact `1 ± 2Δ` group denominators). -/
@[expose] noncomputable def fullPaRhoUnsatRhs (μ ε Δ S rp rm rs ru : ℝ) : ℝ :=
  -(1 + ε) / μ * ru -
    (1 + ε) * (μ - 1) / (2 * μ) * ru * ((rp + ru) / (1 - S - Δ) + (rm + ru) / (1 - S + Δ)) +
    (1 - ε) * (μ - 1) / (2 * μ) * ((1 - S + Δ) / (1 + 2 * Δ)) * (rp + rs) *
      (1 - (rp + rs) / (S + Δ)) +
    (1 - ε) * (μ - 1) / (2 * μ) * ((1 - S - Δ) / (1 - 2 * Δ)) * (rm + rs) *
      (1 - (rm + rs) / (S - Δ))

theorem fullPaRhoUnsatRhs_def (μ ε Δ S rp rm rs ru : ℝ) :
    fullPaRhoUnsatRhs μ ε Δ S rp rm rs ru =
      -(1 + ε) / μ * ru -
        (1 + ε) * (μ - 1) / (2 * μ) * ru * ((rp + ru) / (1 - S - Δ) + (rm + ru) / (1 - S + Δ)) +
        (1 - ε) * (μ - 1) / (2 * μ) * ((1 - S + Δ) / (1 + 2 * Δ)) * (rp + rs) *
          (1 - (rp + rs) / (S + Δ)) +
        (1 - ε) * (μ - 1) / (2 * μ) * ((1 - S - Δ) / (1 - 2 * Δ)) * (rm + rs) *
          (1 - (rm + rs) / (S - Δ)) := rfl

/-- Exact projection of the 6-variable PA `dΔ/dt` equation onto `reducedPaDeltaRhs`. -/
theorem fullPaDelta_on_reducedAnsatz {Δ : ℝ} (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (ε S ρ : ℝ) :
    ε / 2 * (reducedAnsatzPlus Δ S ρ - reducedAnsatzMinus Δ S ρ) =
      reducedPaDeltaRhs ε Δ S ρ := by
  rw [reducedAnsatzPlus_def, reducedAnsatzMinus_def, reducedPaDeltaRhs_def,
    div_one_sub_four_sq h1p h1m, div_one_sub_four_sq h1p h1m, div_one_sub_four_sq h1p h1m]
  ring

/-- Exact projection of the 6-variable PA `dΣ/dt` equation onto `reducedPaSigmaRhs`. -/
theorem fullPaSigma_on_reducedAnsatz {Δ : ℝ} (h1p : 1 + 2 * Δ ≠ 0) (h1m : 1 - 2 * Δ ≠ 0)
    (ε S ρ : ℝ) :
    1 / 2 * (ε * (reducedAnsatzPlus Δ S ρ + reducedAnsatzMinus Δ S ρ) +
      (1 + ε) * reducedAnsatzUnsat Δ S ρ - (1 - ε) * reducedAnsatzSat Δ S ρ) =
      reducedPaSigmaRhs ε Δ S ρ := by
  rw [reducedAnsatzPlus_def, reducedAnsatzMinus_def, reducedAnsatzSat_def,
    reducedAnsatzUnsat_def, reducedPaSigmaRhs_def, div_one_sub_four_sq h1p h1m,
    div_one_sub_four_sq h1p h1m, div_one_sub_four_sq h1p h1m, div_one_sub_four_sq h1p h1m,
    div_one_sub_four_sq h1p h1m]
  ring

/-- Exact projection of the sum of the four 6-variable PA active-link ODEs onto `reducedPaRhoRhs`
on the symmetric manifold `Δ = 0` (`main_v3_arXiv.tex`, Appendix B). -/
theorem fullPaRho_on_reducedAnsatz_of_delta_zero {μ S : ℝ} (hμ : μ ≠ 0)
    (hS : S ≠ 0) (h1S : 1 - S ≠ 0) (ε ρ : ℝ) :
    fullPaRhoPlusRhs μ ε 0 S
        (reducedAnsatzPlus 0 S ρ) (reducedAnsatzSat 0 S ρ) (reducedAnsatzUnsat 0 S ρ) +
      fullPaRhoMinusRhs μ ε 0 S
        (reducedAnsatzMinus 0 S ρ) (reducedAnsatzSat 0 S ρ) (reducedAnsatzUnsat 0 S ρ) +
      fullPaRhoSatRhs μ ε 0 S
        (reducedAnsatzPlus 0 S ρ) (reducedAnsatzMinus 0 S ρ)
        (reducedAnsatzSat 0 S ρ) (reducedAnsatzUnsat 0 S ρ) +
      fullPaRhoUnsatRhs μ ε 0 S
        (reducedAnsatzPlus 0 S ρ) (reducedAnsatzMinus 0 S ρ)
        (reducedAnsatzSat 0 S ρ) (reducedAnsatzUnsat 0 S ρ) =
      reducedPaRhoRhs μ ε 0 S ρ := by
  have h1 : reducedAnsatzPlus 0 S ρ = S * (1 - S) * ρ := by rw [reducedAnsatzPlus_def]; ring
  have h2 : reducedAnsatzMinus 0 S ρ = (1 - S) * S * ρ := by rw [reducedAnsatzMinus_def]; ring
  have h3 : reducedAnsatzSat 0 S ρ = S * S * ρ := by rw [reducedAnsatzSat_def]; ring
  have h4 : reducedAnsatzUnsat 0 S ρ = (1 - S) * (1 - S) * ρ := by
    rw [reducedAnsatzUnsat_def]; ring
  rw [h1, h2, h3, h4, fullPaRhoPlusRhs_def, fullPaRhoMinusRhs_def,
    fullPaRhoSatRhs_def, fullPaRhoUnsatRhs_def, reducedPaRhoRhs_def]
  have hS0 : S + (0 : ℝ) ≠ 0 := by simpa using hS
  have hS1 : 1 - S - (0 : ℝ) ≠ 0 := by simpa using h1S
  have hS2 : S - (0 : ℝ) ≠ 0 := by simpa using hS
  have hS3 : 1 - S + (0 : ℝ) ≠ 0 := by simpa using h1S
  field_simp [hμ, hS0, hS1, hS2, hS3]
  ring

end ProjectionFromFullPA

section FixedPoints

/-- Stationary-point predicate for the closed 3-variable reduced pair-approximation ODE system
(`main_v3_arXiv.tex`, Eq. (B12)). -/
@[expose] def IsReducedPAFixedPoint (μ ε Δ S ρ : ℝ) : Prop :=
  reducedPaDeltaRhs ε Δ S ρ = 0 ∧
  reducedPaSigmaRhs ε Δ S ρ = 0 ∧
  reducedPaRhoRhs μ ε Δ S ρ = 0

@[simp]
theorem isReducedPAFixedPoint_iff (μ ε Δ S ρ : ℝ) :
    IsReducedPAFixedPoint μ ε Δ S ρ ↔
      reducedPaDeltaRhs ε Δ S ρ = 0 ∧
      reducedPaSigmaRhs ε Δ S ρ = 0 ∧
      reducedPaRhoRhs μ ε Δ S ρ = 0 := Iff.rfl

/-- Positive consensus `(Δ_st, Σ_st, ρ_st) = (1/2, 1/2, 0)` is a stationary solution of the reduced
pair approximation (`main_v3_arXiv.tex`, Eq. (B13)). -/
theorem isReducedPAFixedPoint_consensus_plus (μ ε : ℝ) :
    IsReducedPAFixedPoint μ ε (1 / 2) (1 / 2) 0 := by
  rw [isReducedPAFixedPoint_iff, reducedPaDeltaRhs_def, reducedPaSigmaRhs_def, reducedPaRhoRhs_def]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Negative consensus `(Δ_st, Σ_st, ρ_st) = (-1/2, 1/2, 0)` is a stationary solution of the reduced
pair approximation (`main_v3_arXiv.tex`, Eq. (B13)). -/
theorem isReducedPAFixedPoint_consensus_minus (μ ε : ℝ) :
    IsReducedPAFixedPoint μ ε (-1 / 2) (1 / 2) 0 := by
  rw [isReducedPAFixedPoint_iff, reducedPaDeltaRhs_def, reducedPaSigmaRhs_def, reducedPaRhoRhs_def]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Every state `(Δ, Σ, 0)` on the absorbing manifold `ρ = 0` is stationary in the reduced PA
dynamics. -/
theorem isReducedPAFixedPoint_absorbing (μ ε Δ S : ℝ) :
    IsReducedPAFixedPoint μ ε Δ S 0 := by
  rw [isReducedPAFixedPoint_iff, reducedPaDeltaRhs_def, reducedPaSigmaRhs_def, reducedPaRhoRhs_def]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- In the absorbing limit `ρ → 0`, all three reduced PA right-hand sides vanish continuously. -/
theorem tendsto_reducedPa_absorbing (μ ε Δ S : ℝ) :
    Tendsto (fun ρ : ℝ ↦ reducedPaDeltaRhs ε Δ S ρ) (nhds 0) (nhds 0) ∧
    Tendsto (fun ρ : ℝ ↦ reducedPaSigmaRhs ε Δ S ρ) (nhds 0) (nhds 0) ∧
    Tendsto (fun ρ : ℝ ↦ reducedPaRhoRhs μ ε Δ S ρ) (nhds 0) (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : Continuous (fun ρ : ℝ ↦ reducedPaDeltaRhs ε Δ S ρ) := by
      unfold reducedPaDeltaRhs
      fun_prop
    simpa [reducedPaDeltaRhs_def] using h.tendsto 0
  · have h : Continuous (fun ρ : ℝ ↦ reducedPaSigmaRhs ε Δ S ρ) := by
      unfold reducedPaSigmaRhs
      fun_prop
    simpa [reducedPaSigmaRhs_def] using h.tendsto 0
  · have h : Continuous (fun ρ : ℝ ↦ reducedPaRhoRhs μ ε Δ S ρ) := by
      unfold reducedPaRhoRhs
      fun_prop
    simpa [reducedPaRhoRhs_def] using h.tendsto 0

/-- Coexistence stationary state `(Δ_st, Σ_st, ρ_st) = (0, (1 + ε)/2, (μ - 2)/(2(μ - 1)))` of the
reduced pair approximation (`main_v3_arXiv.tex`, Eq. (B14)). -/
theorem isReducedPAFixedPoint_coexistence {μ : ℝ} (hμ1 : μ ≠ 1) (ε : ℝ) :
    IsReducedPAFixedPoint μ ε 0 ((1 + ε) / 2) ((μ - 2) / (2 * (μ - 1))) := by
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  rw [isReducedPAFixedPoint_iff, reducedPaDeltaRhs_def, reducedPaSigmaRhs_def, reducedPaRhoRhs_def]
  refine ⟨by ring, by ring, ?_⟩
  field_simp [hm1]
  ring

/-- Uniqueness of the active coexistence fixed point in the interior `Δ ∈ (-1/2, 1/2)` for
non-voter, non-zealot bias (`ε ≠ 0`, `ε^2 ≠ 1`) and `μ ∉ {0, 1}`. -/
theorem reducedPa_coexistence_unique {μ ε Δ S ρ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (hε0 : ε ≠ 0) (hε1 : ε ^ 2 ≠ 1) (hΔ : Δ ∈ Set.Ioo (-1 / 2) (1 / 2)) (hρ : ρ ≠ 0)
    (hfp : IsReducedPAFixedPoint μ ε Δ S ρ) :
    Δ = 0 ∧ S = (1 + ε) / 2 ∧ ρ = (μ - 2) / (2 * (μ - 1)) := by
  have h1p : 1 + 2 * Δ ≠ 0 := by linarith [hΔ.1]
  have h1m : 1 - 2 * Δ ≠ 0 := by linarith [hΔ.2]
  have hsq : 1 - 4 * Δ ^ 2 ≠ 0 := by
    have : 1 - 4 * Δ ^ 2 = (1 + 2 * Δ) * (1 - 2 * Δ) := by ring
    rw [this]
    exact mul_ne_zero h1p h1m
  rw [isReducedPAFixedPoint_iff, reducedPaDeltaRhs_def, reducedPaSigmaRhs_def,
    reducedPaRhoRhs_def] at hfp
  rcases hfp with ⟨h1, h2, h3⟩
  have h2' : ρ * (1 + ε - 4 * ε * Δ ^ 2 - 2 * S) / (1 - 4 * Δ ^ 2) = 0 := by linarith
  have hΔS : Δ * (1 - 2 * S) = 0 := by
    have hnum : ε * Δ * ρ * (1 - 2 * S) = 0 := (div_eq_zero_iff.mp h1).resolve_right hsq
    have hassoc : (ε * ρ) * (Δ * (1 - 2 * S)) = 0 := by linear_combination hnum
    exact (mul_eq_zero.mp hassoc).resolve_left (mul_ne_zero hε0 hρ)
  have hΔ0 : Δ = 0 := by
    rcases mul_eq_zero.mp hΔS with hΔzero | hShalf
    · exact hΔzero
    · exfalso
      have hnum2 : ρ * (1 + ε - 4 * ε * Δ ^ 2 - 2 * S) = 0 :=
        (div_eq_zero_iff.mp h2').resolve_right hsq
      have hSval : 2 * S = 1 := by linarith
      have hassoc : (ρ * ε) * (1 - 4 * Δ ^ 2) = 0 := by
        linear_combination hnum2 + ρ * hSval
      exact hsq ((mul_eq_zero.mp hassoc).resolve_left (mul_ne_zero hρ hε0))
  have hS0 : S = (1 + ε) / 2 := by
    rw [hΔ0] at h2'
    have hnum2 : ρ * (1 + ε - 4 * ε * 0 ^ 2 - 2 * S) = 0 :=
      (div_eq_zero_iff.mp h2').resolve_right (by norm_num)
    have hlin : 1 + ε - 2 * S = 0 := by
      have : ρ * (1 + ε - 2 * S) = 0 := by linear_combination hnum2
      exact (mul_eq_zero.mp this).resolve_left hρ
    linarith
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hρ0 : ρ = (μ - 2) / (2 * (μ - 1)) := by
    rw [hΔ0, hS0] at h3
    have hsimp :
        ρ / (2 * μ) *
          ((1 + 2 * 0 - ε * (2 * ((1 + ε) / 2) - 1)) / (1 + 2 * 0) *
              (μ - 2 - 2 * (μ - 1) * ρ / (1 + 2 * 0)) +
            (1 - 2 * 0 - ε * (2 * ((1 + ε) / 2) - 1)) / (1 - 2 * 0) *
              (μ - 2 - 2 * (μ - 1) * ρ / (1 - 2 * 0))) =
        ρ * (1 - ε ^ 2) * (μ - 2 - 2 * (μ - 1) * ρ) / μ := by
      field_simp [hμ0]
      ring
    rw [hsimp] at h3
    have hnum3 : ρ * (1 - ε ^ 2) * (μ - 2 - 2 * (μ - 1) * ρ) = 0 :=
      (div_eq_zero_iff.mp h3).resolve_right hμ0
    have h1me2 : 1 - ε ^ 2 ≠ 0 := sub_ne_zero.mpr hε1.symm
    have hlin : μ - 2 - 2 * (μ - 1) * ρ = 0 :=
      (mul_eq_zero.mp hnum3).resolve_left (mul_ne_zero hρ h1me2)
    field_simp [hm1]
    linarith
  exact ⟨hΔ0, hS0, hρ0⟩

/-- Exact coincidence with the full 6-variable PA coexistence state: at `(0, (1 + ε)/2, ξ)` with
`ξ = (μ - 2)/(2(μ - 1))`, the reduced ansatz recovers `(ρ^+, ρ^-, ρ^s, ρ^u)` of Eq. (21). -/
theorem reducedPa_coexistence_matches_fullPa (μ ε : ℝ) :
    let ξ := (μ - 2) / (2 * (μ - 1))
    reducedAnsatzPlus 0 ((1 + ε) / 2) ξ = ξ / 4 * (1 - ε ^ 2) ∧
    reducedAnsatzMinus 0 ((1 + ε) / 2) ξ = ξ / 4 * (1 - ε ^ 2) ∧
    reducedAnsatzSat 0 ((1 + ε) / 2) ξ = ξ / 4 * (1 + ε) ^ 2 ∧
    reducedAnsatzUnsat 0 ((1 + ε) / 2) ξ = ξ / 4 * (1 - ε) ^ 2 := by
  intro ξ
  rw [reducedAnsatzPlus_def, reducedAnsatzMinus_def, reducedAnsatzSat_def, reducedAnsatzUnsat_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end FixedPoints

end Papers.arxiv_2606_05062

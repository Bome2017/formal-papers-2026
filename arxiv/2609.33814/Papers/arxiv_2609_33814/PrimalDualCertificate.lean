module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel J. K. Chin, Maximilian Schiffer,
   "Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear
   Memory", arXiv:2609.33814 (v1), https://arxiv.org/abs/2609.33814. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33814.Defs

/-!
# Linear-Memory Primal--Dual Certificate and Shift-Stabilized Log-Domain Upper Bound

This module formalizes the anytime linear-memory primal--dual certificate for unregularized
discrete optimal transport and its shift-stabilized log-domain upper-bound evaluation under
standard Lean axioms.

## Main declarations

- `certPlan`, `certColMarginal`, `certDualF`, `certDualG`, `certDelta`, `certCostWeight`,
  `certLowerBound`, `certUpperBound`, `certRepairedPlan`: intermediate plan, column marginal,
  Kantorovich dual potentials, column total-variation residual, cost-weighted kernel reduction,
  primal--dual bounds, and one-sided repaired plan (`sum_certPlan_row`, `sum_certPlan_col`,
  `sum_posPart_sub_eq_half_l1`, `unregularizedTransportCost_certPlan`).
- `certDual_sub_cost_eq_log_div`, `certDual_feasible`, `primalDualCertificate_of_sum_eq`,
  `primalDualCertificate`, `exists_primalDualCertificate`, `primalDualCertificate_unitCost`:
  Kantorovich dual feasibility and certified primal--dual optimality intervals in equal-mass,
  unit-mass, and `[0, 1]`-cost forms.
- `stableLogWeight`, `stableColMax`, `stableShiftedExp`, `stableColDenom`, `stableColNumer`,
  `stableColMeanCost`, `stableLogColSum`, `stableColMass`, `stableDelta`, `stableUpperBound`,
  `stableShiftedExp_bounds`, `one_le_stableColDenom_and_le_card`, `stableColMeanCost_bounds`,
  `stableUpperBound_eq_certUpperBound`: column-max-shifted log-domain evaluation, stability
  bounds, and exact algebraic equivalence with `certUpperBound`.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex`
  (§3.4, ):
  - `\eqref{eq:cert_normalizations}`--`\eqref{eq:cert_bounds}`: `certPlan`, `certColMarginal`,
    `certDualF`, `certDualG`, `certDelta`, `certCostWeight`, `certLowerBound`, `certUpperBound`.
  - , `\eqref{eq:cert_interval}`, `\eqref{eq:cert_gap}`:
    `primalDualCertificate_of_sum_eq`, `primalDualCertificate`, `exists_primalDualCertificate`,
    `primalDualCertificate_unitCost`.
- `appendices/app_dual_state_certificate.tex`:
  - `\eqref{eq:cert_proof_rows}`--`\eqref{eq:cert_implicit_cost}`: `sum_certPlan_row`,
    `sum_certPlan_col`, `sum_certColMarginal_eq_sum_row`, `sum_certColMarginal_eq_one`,
    `certDual_sub_cost_eq_log_div`, `certDual_feasible`, `sum_posPart_sub_eq_half_l1`,
    `sum_certColMarginal_surplus_deficit_eq_certDelta`, `certRepairedPlan`,
    `unregularizedTransportCost_certPlan`.
  - `\eqref{eq:cert_column_mean_cost}`, `\eqref{eq:cert_log_column_sum}`,
    : `stableLogWeight`, `stableColMax`, `stableShiftedExp`,
    `stableColDenom`, `stableColNumer`, `stableColMeanCost`, `stableLogColSum`, `stableColMass`,
    `stableDelta`, `stableUpperBound`, `stableShiftedExp_bounds`,
    `one_le_stableColDenom_and_le_card`, `stableColMeanCost_bounds`, `stableColMeanCost_eq_div`,
    `stableColMeanCost_eq_certPlan_div`, `stableLogColSum_eq_log`,
    `stableColMass_eq_certColMarginal`, `sum_stableColMass_mul_meanCost_eq`,
    `sum_stableColMass_mul_meanCost_eq_cost`, `stableUpperBound_eq_certUpperBound`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Intermediate plan, marginals, and certificate quantities -/

section CertificateDefinitions
variable {ι κ : Type*}

/-- Implicit intermediate transport plan `Z_{ij} = A_i (K_ε)_{ij} t_j` after the row update. -/
def certPlan (C : Matrix ι κ ℝ) (A : ι → ℝ) (t : κ → ℝ) (ε : ℝ) : Matrix ι κ ℝ :=
  of fun i j ↦ A i * gibbsKernel C ε i j * t j
theorem certPlan_def (C : Matrix ι κ ℝ) (A : ι → ℝ) (t : κ → ℝ) (ε : ℝ) :
    certPlan C A t ε = of fun i j ↦ A i * gibbsKernel C ε i j * t j := by rfl
@[simp, grind =] theorem certPlan_apply (C : Matrix ι κ ℝ) (A : ι → ℝ) (t : κ → ℝ) (ε : ℝ)
    (i : ι) (j : κ) : certPlan C A t ε i j = A i * gibbsKernel C ε i j * t j := by rfl

/-- Diagonal-scaling matrix factorization `Z = \mathrm{diag}(A) K_ε \mathrm{diag}(t)`. -/
theorem certPlan_eq_diagonal_mul [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (A : ι → ℝ) (t : κ → ℝ) (ε : ℝ) :
    certPlan C A t ε = diagonal A * gibbsKernel C ε * diagonal t := by
  ext i j; simp [diagonal_mul, mul_diagonal]

/-- Elementwise column marginal `s_j = c_j t_j / B_j` from target `c` and scalings `B, t`. -/
def certColMarginal (c B t : κ → ℝ) : κ → ℝ := fun j ↦ c j * t j / B j
theorem certColMarginal_def (c B t : κ → ℝ) : certColMarginal c B t = fun j ↦ c j * t j / B j := by
  rfl
@[simp, grind =] theorem certColMarginal_apply (c B t : κ → ℝ) (j : κ) :
    certColMarginal c B t j = c j * t j / B j := by rfl

/-- Certificate row dual potential `f_i = ε \log A_i`. -/
def certDualF (A : ι → ℝ) (ε : ℝ) : ι → ℝ := fun i ↦ ε * Real.log (A i)
theorem certDualF_def (A : ι → ℝ) (ε : ℝ) : certDualF A ε = fun i ↦ ε * Real.log (A i) := by rfl
@[simp, grind =] theorem certDualF_apply (A : ι → ℝ) (ε : ℝ) (i : ι) :
    certDualF A ε i = ε * Real.log (A i) := by rfl

/-- Certificate column dual potential `g_j = ε \log (B_j / c_j)`. -/
def certDualG (c B : κ → ℝ) (ε : ℝ) : κ → ℝ := fun j ↦ ε * Real.log (B j / c j)
theorem certDualG_def (c B : κ → ℝ) (ε : ℝ) :
    certDualG c B ε = fun j ↦ ε * Real.log (B j / c j) := by rfl
@[simp, grind =] theorem certDualG_apply (c B : κ → ℝ) (ε : ℝ) (j : κ) :
    certDualG c B ε j = ε * Real.log (B j / c j) := by rfl

/-- Column total-variation residual `δ = (1 / 2) ∑_j |s_j - c_j|` of `certColMarginal`. -/
def certDelta [Fintype κ] (c B t : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, |certColMarginal c B t j - c j|
theorem certDelta_def [Fintype κ] (c B t : κ → ℝ) :
    certDelta c B t = (1 / 2 : ℝ) * ∑ j, |certColMarginal c B t j - c j| := by rfl

/-- Nonnegativity of the column total-variation residual `certDelta`. -/
theorem certDelta_nonneg [Fintype κ] (c B t : κ → ℝ) : 0 ≤ certDelta c B t :=
  certDelta_def c B t ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Cost-weighted Gibbs reduction vector `w_j = ∑_i (C_{ij} (K_ε)_{ij}) A_i`. -/
def certCostWeight [Fintype ι] (C : Matrix ι κ ℝ) (A : ι → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ ∑ i, (C i j * gibbsKernel C ε i j) * A i
theorem certCostWeight_def [Fintype ι] (C : Matrix ι κ ℝ) (A : ι → ℝ) (ε : ℝ) :
    certCostWeight C A ε = fun j ↦ ∑ i, (C i j * gibbsKernel C ε i j) * A i := by rfl
@[simp, grind =] theorem certCostWeight_apply [Fintype ι] (C : Matrix ι κ ℝ) (A : ι → ℝ)
    (ε : ℝ) (j : κ) : certCostWeight C A ε j = ∑ i, (C i j * gibbsKernel C ε i j) * A i := by rfl

/-- Matrix-vector form `w = (C ⊙ K_ε)ᵀ *ᵥ A` of `certCostWeight`. -/
theorem certCostWeight_eq_mulVec_transpose [Fintype ι] (C : Matrix ι κ ℝ) (A : ι → ℝ) (ε : ℝ) :
    certCostWeight C A ε = (C ⊙ gibbsKernel C ε)ᵀ *ᵥ A := by ext j; simp [mulVec_apply_eq_sum]

/-- Certificate dual lower bound `L = ⟨r, f⟩ + ⟨c, g⟩` at `(certDualF A ε, certDualG c B ε)`. -/
def certLowerBound [Fintype ι] [Fintype κ] (r : ι → ℝ) (c : κ → ℝ) (A : ι → ℝ) (B : κ → ℝ)
    (ε : ℝ) : ℝ := unregularizedDualValue r c (certDualF A ε) (certDualG c B ε)
theorem certLowerBound_def [Fintype ι] [Fintype κ] (r : ι → ℝ) (c : κ → ℝ) (A : ι → ℝ)
    (B : κ → ℝ) (ε : ℝ) :
    certLowerBound r c A B ε =
      unregularizedDualValue r c (certDualF A ε) (certDualG c B ε) := by rfl

/-- Certificate primal upper bound `U = ⟨t, w⟩ + Ω δ`. -/
def certUpperBound [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (A : ι → ℝ)
    (B t : κ → ℝ) (ε Ω : ℝ) : ℝ := (∑ j, t j * certCostWeight C A ε j) + Ω * certDelta c B t
theorem certUpperBound_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (A : ι → ℝ)
    (B t : κ → ℝ) (ε Ω : ℝ) :
    certUpperBound C c A B t ε Ω =
      (∑ j, t j * certCostWeight C A ε j) + Ω * certDelta c B t := by rfl

/-- One-sided row-preserving repaired plan `\widehat Z` toward target column marginal `c`. -/
def certRepairedPlan [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (A : ι → ℝ)
    (t : κ → ℝ) (ε : ℝ) : Matrix ι κ ℝ := (certPlan C A t ε).rowFeasibleRepair c
theorem certRepairedPlan_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (A : ι → ℝ)
    (t : κ → ℝ) (ε : ℝ) :
    certRepairedPlan C c A t ε = (certPlan C A t ε).rowFeasibleRepair c := by rfl
@[simp, grind =] theorem certRepairedPlan_apply [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    (c : κ → ℝ) (A : ι → ℝ) (t : κ → ℝ) (ε : ℝ) (i : ι) (j : κ) :
    certRepairedPlan C c A t ε i j = (certPlan C A t ε).rowFeasibleRepair c i j := by rfl

end CertificateDefinitions

section CertificateMarginals
variable {ι κ : Type*}

/-- Strict positivity of `A = r / (K_ε t)` when `r > 0` and `t > 0` on a nonempty grid. -/
theorem certA_pos [Fintype κ] [Nonempty κ] {C : Matrix ι κ ℝ} {r A : ι → ℝ} {t : κ → ℝ} {ε : ℝ}
    (hr : ∀ i, 0 < r i) (ht : ∀ j, 0 < t j)
    (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j) (i : ι) : 0 < A i :=
  hA i ▸ div_pos (hr i)
    (Finset.sum_pos (fun j _ ↦ mul_pos (gibbsKernel_pos C ε i j) (ht j)) Finset.univ_nonempty)

private theorem certB_pos_of_pos [Fintype ι] [Nonempty ι] {C : Matrix ι κ ℝ} {c B : κ → ℝ}
    {A : ι → ℝ} {ε : ℝ} (hc : ∀ j, 0 < c j) (hA_pos : ∀ i, 0 < A i)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (j : κ) : 0 < B j :=
  hB j ▸ div_pos (hc j)
    (Finset.sum_pos (fun i _ ↦ mul_pos (gibbsKernel_pos C ε i j) (hA_pos i))
      Finset.univ_nonempty)

/-- Strict positivity of `B = c / (K_εᵀ A)` under the normalizations for `r, c, t > 0`. -/
theorem certB_pos [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {C : Matrix ι κ ℝ}
    {r A : ι → ℝ} {c B t : κ → ℝ} {ε : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (ht : ∀ j, 0 < t j) (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (j : κ) : 0 < B j :=
  certB_pos_of_pos hc (certA_pos hr ht hA) hB j

/-- Strict positivity of every entry of `certPlan C A t ε` when `A > 0` and `t > 0`. -/
theorem certPlan_pos (C : Matrix ι κ ℝ) {A : ι → ℝ} {t : κ → ℝ}
    (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j) (ε : ℝ) (i : ι) (j : κ) : 0 < certPlan C A t ε i j :=
  certPlan_apply C A t ε i j ▸ mul_pos (mul_pos (hA i) (gibbsKernel_pos C ε i j)) (ht j)

/-- Strict positivity of `certColMarginal c B t` when `c > 0`, `B > 0`, and `t > 0`. -/
theorem certColMarginal_pos {c B t : κ → ℝ}
    (hc : ∀ j, 0 < c j) (hB : ∀ j, 0 < B j) (ht : ∀ j, 0 < t j) (j : κ) :
    0 < certColMarginal c B t j :=
  certColMarginal_apply c B t j ▸ div_pos (mul_pos (hc j) (ht j)) (hB j)

/-- Row marginal identity `∑_j Z_{ij} = r_i` for `certPlan C A t ε` under `A = r / (K_ε t)`. -/
theorem sum_certPlan_row [Fintype κ] [Nonempty κ] {C : Matrix ι κ ℝ} {r A : ι → ℝ} {t : κ → ℝ}
    {ε : ℝ} (ht : ∀ j, 0 < t j)
    (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j) (i : ι) :
    ∑ j, certPlan C A t ε i j = r i := by
  have hden : 0 < ∑ j, gibbsKernel C ε i j * t j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (gibbsKernel_pos C ε i j) (ht j)) Finset.univ_nonempty
  calc ∑ j, certPlan C A t ε i j
      = ∑ j, A i * (gibbsKernel C ε i j * t j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [certPlan_apply, mul_assoc]
    _ = A i * ∑ j, gibbsKernel C ε i j * t j := (Finset.mul_sum _ _ _).symm
    _ = r i := by rw [hA i, div_mul_cancel₀ _ hden.ne']

/-- Factored column sum identity `∑_i Z_{ij} = t_j * ∑_i (K_ε)_{ij} A_i` for `certPlan`. -/
theorem sum_certPlan_col_eq_mul_sum [Fintype ι] (C : Matrix ι κ ℝ) (A : ι → ℝ) (t : κ → ℝ)
    (ε : ℝ) (j : κ) : ∑ i, certPlan C A t ε i j = t j * ∑ i, gibbsKernel C ε i j * A i := by
  simp_rw [certPlan_apply]; rw [← Finset.sum_mul, mul_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Column marginal identity `∑_i Z_{ij} = s_j` under `c > 0` and `B = c / (K_εᵀ A)`. -/
theorem sum_certPlan_col [Fintype ι] {C : Matrix ι κ ℝ} {c B t : κ → ℝ} {A : ι → ℝ} {ε : ℝ}
    (hc : ∀ j, 0 < c j) (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (j : κ) :
    ∑ i, certPlan C A t ε i j = certColMarginal c B t j := by
  rw [sum_certPlan_col_eq_mul_sum, certColMarginal_apply, hB j, div_div_eq_mul_div,
    mul_assoc, mul_div_cancel_left₀ _ (hc j).ne']

/-- Total mass conservation `∑_j s_j = ∑_i r_i` under the certificate normalizations. -/
theorem sum_certColMarginal_eq_sum_row [Fintype ι] [Fintype κ] [Nonempty κ] {C : Matrix ι κ ℝ}
    {r A : ι → ℝ} {c B t : κ → ℝ} {ε : ℝ} (hc : ∀ j, 0 < c j) (ht : ∀ j, 0 < t j)
    (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) :
    ∑ j, certColMarginal c B t j = ∑ i, r i := by
  simp_rw [← sum_certPlan_col hc hB]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_certPlan_row ht hA i

/-- Unit-mass specialization `∑_j s_j = 1` when `∑_i r_i = 1`. -/
theorem sum_certColMarginal_eq_one [Fintype ι] [Fintype κ] [Nonempty κ] {C : Matrix ι κ ℝ}
    {r A : ι → ℝ} {c B t : κ → ℝ} {ε : ℝ} (hc : ∀ j, 0 < c j) (ht : ∀ j, 0 < t j)
    (hr_mass : ∑ i, r i = 1) (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) : ∑ j, certColMarginal c B t j = 1 :=
  (sum_certColMarginal_eq_sum_row hc ht hA hB).trans hr_mass

/-- Surplus and deficit identity: when `∑_j s_j = ∑_j c_j`, both `∑_j \max(s_j - c_j, 0)` and
`∑_j \max(c_j - s_j, 0)` equal `(1 / 2) ∑_j |s_j - c_j|`. -/
theorem sum_posPart_sub_eq_half_l1 [Fintype κ] {s c : κ → ℝ} (hmass : ∑ j, s j = ∑ j, c j) :
    (∑ j, max (s j - c j) 0 = (1 / 2 : ℝ) * ∑ j, |s j - c j|) ∧
      (∑ j, max (c j - s j) 0 = (1 / 2 : ℝ) * ∑ j, |s j - c j|) := by
  have hpos (x : ℝ) : 2 * max x 0 = |x| + x := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  have h1 : 2 * ∑ j, max (s j - c j) 0 = (∑ j, |s j - c j|) + ((∑ j, s j) - ∑ j, c j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpos (s j - c j)
  have h2 : 2 * ∑ j, max (c j - s j) 0 = (∑ j, |s j - c j|) + ((∑ j, c j) - ∑ j, s j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm (s j) (c j) ▸ hpos (c j - s j)
  constructor <;> linarith

/-- Surplus and deficit identity specialized to `certColMarginal` and `certDelta`. -/
theorem sum_certColMarginal_surplus_deficit_eq_certDelta [Fintype ι] [Fintype κ] [Nonempty κ]
    {C : Matrix ι κ ℝ} {r A : ι → ℝ} {c B t : κ → ℝ} {ε : ℝ}
    (hc : ∀ j, 0 < c j) (ht : ∀ j, 0 < t j) (hmass : ∑ i, r i = ∑ j, c j)
    (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) :
    (∑ j, max (certColMarginal c B t j - c j) 0 = certDelta c B t) ∧
      (∑ j, max (c j - certColMarginal c B t j) 0 = certDelta c B t) :=
  certDelta_def c B t ▸
    sum_posPart_sub_eq_half_l1 ((sum_certColMarginal_eq_sum_row hc ht hA hB).trans hmass)

/-- Implicit intermediate plan cost identity `⟨C, Z⟩ = ⟨t, w⟩` for `Z = certPlan C A t ε`. -/
theorem unregularizedTransportCost_certPlan [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (A : ι → ℝ) (t : κ → ℝ) (ε : ℝ) :
    C.unregularizedTransportCost (certPlan C A t ε) = ∑ j, t j * certCostWeight C A ε j := by
  rw [unregularizedTransportCost_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [certCostWeight_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [certPlan_apply]; ring

end CertificateMarginals

/-! ### 2. Primal--dual certificate theorem -/

section PrimalDualCertificate
variable {ι κ : Type*}

/-- Dual log-ratio identity `f_i + g_j - C_{ij} = ε \log (Z_{ij} / s_j)` for `c, A, B, t`. -/
theorem certDual_sub_cost_eq_log_div (C : Matrix ι κ ℝ) {c B t : κ → ℝ} {A : ι → ℝ} {ε : ℝ}
    (hc : ∀ j, 0 < c j) (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) (ht : ∀ j, 0 < t j)
    (hε : 0 < ε) (i : ι) (j : κ) :
    certDualF A ε i + certDualG c B ε j - C i j =
      ε * Real.log (certPlan C A t ε i j / certColMarginal c B t j) := by
  have hc0 : c j ≠ 0 := (hc j).ne'; have hB0 : B j ≠ 0 := (hB j).ne'
  have ht0 : t j ≠ 0 := (ht j).ne'; have hε0 : ε ≠ 0 := hε.ne'
  have hratio : certPlan C A t ε i j / certColMarginal c B t j =
      A i * (B j / c j) * Real.exp (-C i j / ε) := by
    rw [certPlan_apply, certColMarginal_apply, gibbsKernel_apply]; field_simp
  rw [certDualF_apply, certDualG_apply, hratio,
    Real.log_mul (mul_pos (hA i) (div_pos (hB j) (hc j))).ne' (Real.exp_pos _).ne',
    Real.log_mul (hA i).ne' (div_pos (hB j) (hc j)).ne', Real.log_exp]
  field_simp; ring

/-- Kantorovich dual feasibility `f_i + g_j ≤ C_{ij}` under `B = c / (K_εᵀ A)` and `ε > 0`. -/
theorem certDual_feasible [Fintype ι] {C : Matrix ι κ ℝ} {c B t : κ → ℝ} {A : ι → ℝ} {ε : ℝ}
    (hc : ∀ j, 0 < c j) (hA : ∀ i, 0 < A i) (hB_pos : ∀ j, 0 < B j) (ht : ∀ j, 0 < t j)
    (hε : 0 < ε) (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (i : ι) (j : κ) :
    certDualF A ε i + certDualG c B ε j ≤ C i j := by
  have hZpos : ∀ i', 0 < certPlan C A t ε i' j := fun i' ↦ certPlan_pos C hA ht ε i' j
  have hs_eq := (sum_certPlan_col (t := t) hc hB j).symm
  have hs_pos : 0 < certColMarginal c B t j := certColMarginal_pos hc hB_pos ht j
  have hle_col : certPlan C A t ε i j ≤ certColMarginal c B t j :=
    hs_eq ▸ Finset.single_le_sum (fun i' _ ↦ (hZpos i').le) (Finset.mem_univ i)
  have hlog_nonpos : Real.log (certPlan C A t ε i j / certColMarginal c B t j) ≤ 0 :=
    Real.log_nonpos (div_nonneg (hZpos i).le hs_pos.le) ((div_le_one hs_pos).2 hle_col)
  have hdiff : certDualF A ε i + certDualG c B ε j - C i j ≤ 0 :=
    certDual_sub_cost_eq_log_div C hc hA hB_pos ht hε i j ▸
      mul_nonpos_of_nonneg_of_nonpos hε.le hlog_nonpos
  linarith

variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- **Linear-memory primal--dual certificate (equal-mass form).** Under `r, c, t, ε > 0`,
`∑_i r_i = ∑_j c_j`, `A = r / (K_ε t)`, `B = c / (K_εᵀ A)`, and `C.osc ≤ Ω`, `(f, g)` is dual
feasible and `\widehat Z ∈ transportPolytope r c` satisfies `L ≤ p★ ≤ ⟨C, \widehat Z⟩ ≤ U`. -/
theorem primalDualCertificate_of_sum_eq (C : Matrix ι κ ℝ) {r A : ι → ℝ} {c B t : κ → ℝ}
    {ε Ω : ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hmass : ∑ i, r i = ∑ j, c j)
    (ht : ∀ j, 0 < t j) (hε : 0 < ε) (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (hΩ : C.osc ≤ Ω) :
    (∀ i j, certDualF A ε i + certDualG c B ε j ≤ C i j) ∧
      certRepairedPlan C c A t ε ∈ transportPolytope r c ∧
      certLowerBound r c A B ε ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportValue r c ≤
        C.unregularizedTransportCost (certRepairedPlan C c A t ε) ∧
      C.unregularizedTransportCost (certRepairedPlan C c A t ε) ≤
        certUpperBound C c A B t ε Ω ∧
      0 ≤ C.unregularizedTransportCost (certRepairedPlan C c A t ε) -
        C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (certRepairedPlan C c A t ε) -
        C.unregularizedTransportValue r c ≤
        certUpperBound C c A B t ε Ω - certLowerBound r c A B ε := by
  have hA_pos := certA_pos hr ht hA; have hB_pos := certB_pos hr hc ht hA hB
  have hfeas := certDual_feasible hc hA_pos hB_pos ht hε hB
  have hZ_nonneg : ∀ i j, 0 ≤ certPlan C A t ε i j :=
    fun i j ↦ (certPlan_pos C hA_pos ht ε i j).le
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hZ_row : ∀ i, ∑ j, certPlan C A t ε i j = r i := sum_certPlan_row ht hA
  have hZhat_mem : certRepairedPlan C c A t ε ∈ transportPolytope r c :=
    certRepairedPlan_def C c A t ε ▸
      rowFeasibleRepair_mem_transportPolytope_of_rowSum_eq hZ_nonneg hc_nonneg hZ_row hmass
  have hL : certLowerBound r c A B ε ≤ C.unregularizedTransportValue r c :=
    certLowerBound_def r c A B ε ▸
      unregularizedDualValue_le_unregularizedTransportValue hr_nonneg hc_nonneg hmass hfeas
  have hpStar := C.unregularizedTransportValue_le_unregularizedTransportCost hZhat_mem
  have hZ_mass : ∑ i, (∑ j, certPlan C A t ε i j) = ∑ j, c j := by simp_rw [hZ_row]; exact hmass
  have hU : C.unregularizedTransportCost (certRepairedPlan C c A t ε) ≤
      certUpperBound C c A B t ε Ω := by
    rw [certRepairedPlan_def, certUpperBound_def, certDelta_def,
      ← unregularizedTransportCost_certPlan C A t ε]
    simp_rw [← sum_certPlan_col hc hB]
    exact unregularizedTransportCost_rowFeasibleRepair_le_of_osc_le
      hZ_nonneg hc_nonneg hZ_mass hΩ
  exact ⟨hfeas, hZhat_mem, hL, hpStar, hU, by linarith, by linarith⟩

/-- **Linear-memory primal--dual certificate (unit-mass form).** Unit-mass specialization of
`primalDualCertificate_of_sum_eq` for probability marginals `∑_i r_i = 1` and `∑_j c_j = 1`. -/
theorem primalDualCertificate (C : Matrix ι κ ℝ) {r A : ι → ℝ} {c B t : κ → ℝ} {ε Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (ht : ∀ j, 0 < t j) (hε : 0 < ε) (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (hΩ : C.osc ≤ Ω) :
    (∀ i j, certDualF A ε i + certDualG c B ε j ≤ C i j) ∧
      certRepairedPlan C c A t ε ∈ transportPolytope r c ∧
      certLowerBound r c A B ε ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportValue r c ≤
        C.unregularizedTransportCost (certRepairedPlan C c A t ε) ∧
      C.unregularizedTransportCost (certRepairedPlan C c A t ε) ≤
        certUpperBound C c A B t ε Ω ∧
      0 ≤ C.unregularizedTransportCost (certRepairedPlan C c A t ε) -
        C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (certRepairedPlan C c A t ε) -
        C.unregularizedTransportValue r c ≤
        certUpperBound C c A B t ε Ω - certLowerBound r c A B ε :=
  primalDualCertificate_of_sum_eq C hr hc (hr_mass.trans hc_mass.symm) ht hε hA hB hΩ

/-- Existential form of the linear-memory primal--dual certificate for unit-mass `r, c`. -/
theorem exists_primalDualCertificate (C : Matrix ι κ ℝ) {r A : ι → ℝ} {c B t : κ → ℝ} {ε Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (ht : ∀ j, 0 < t j) (hε : 0 < ε) (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (hΩ : C.osc ≤ Ω) :
    (∀ i j, certDualF A ε i + certDualG c B ε j ≤ C i j) ∧
      ∃ Zhat ∈ transportPolytope r c,
        certLowerBound r c A B ε ≤ C.unregularizedTransportValue r c ∧
        C.unregularizedTransportValue r c ≤ C.unregularizedTransportCost Zhat ∧
        C.unregularizedTransportCost Zhat ≤ certUpperBound C c A B t ε Ω ∧
        0 ≤ C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ∧
        C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ≤
          certUpperBound C c A B t ε Ω - certLowerBound r c A B ε := by
  obtain ⟨hfeas, hmem, hL, hp, hU, hgap0, hgap⟩ :=
    primalDualCertificate C hr hc hr_mass hc_mass ht hε hA hB hΩ
  exact ⟨hfeas, certRepairedPlan C c A t ε, hmem, hL, hp, hU, hgap0, hgap⟩

/-- Unit-cost specialization of `primalDualCertificate` with `Ω = 1` when `C_{ij} ∈ [0, 1]`. -/
theorem primalDualCertificate_unitCost (C : Matrix ι κ ℝ) {r A : ι → ℝ} {c B t : κ → ℝ} {ε : ℝ}
    (hC : ∀ i j, C i j ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1) (ht : ∀ j, 0 < t j) (hε : 0 < ε)
    (hA : ∀ i, A i = r i / ∑ j, gibbsKernel C ε i j * t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) :
    (∀ i j, certDualF A ε i + certDualG c B ε j ≤ C i j) ∧
      certRepairedPlan C c A t ε ∈ transportPolytope r c ∧
      certLowerBound r c A B ε ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportValue r c ≤
        C.unregularizedTransportCost (certRepairedPlan C c A t ε) ∧
      C.unregularizedTransportCost (certRepairedPlan C c A t ε) ≤
        certUpperBound C c A B t ε 1 ∧
      0 ≤ C.unregularizedTransportCost (certRepairedPlan C c A t ε) -
        C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (certRepairedPlan C c A t ε) -
        C.unregularizedTransportValue r c ≤
        certUpperBound C c A B t ε 1 - certLowerBound r c A B ε :=
  primalDualCertificate C hr hc hr_mass hc_mass ht hε hA hB (osc_le_one_of_mem_Icc hC)

end PrimalDualCertificate

/-! ### 3. Shift-stabilized log-domain upper bound -/

section StableLogUpperBound
variable {ι κ : Type*}

/-- Unshifted log-domain kernel weight `ℓ_{ij} = \log A_i - C_{ij} / ε` in column `j`. -/
def stableLogWeight (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : ι → κ → ℝ :=
  fun i j ↦ logA i - C i j / ε
theorem stableLogWeight_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) :
    stableLogWeight C logA ε = fun i j ↦ logA i - C i j / ε := by rfl
@[simp, grind =] theorem stableLogWeight_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ)
    (i : ι) (j : κ) : stableLogWeight C logA ε i j = logA i - C i j / ε := by rfl

section ColumnStabilized
variable [Fintype ι] [Nonempty ι]

/-- Columnwise maximum log weight `M_j = \max_i ℓ_{ij}` used to shift column `j`. -/
def stableColMax (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ stableLogWeight C logA ε i j
theorem stableColMax_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : stableColMax C logA ε =
    fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ stableLogWeight C logA ε i j := by rfl
@[simp, grind =] theorem stableColMax_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) (j : κ) :
    stableColMax C logA ε j =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ stableLogWeight C logA ε i j := by rfl

/-- Max-shifted exponential weight `E_{ij} = \exp(ℓ_{ij} - M_j)` in `(0, 1]`. -/
def stableShiftedExp (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : ι → κ → ℝ :=
  fun i j ↦ Real.exp (stableLogWeight C logA ε i j - stableColMax C logA ε j)
theorem stableShiftedExp_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) :
    stableShiftedExp C logA ε =
      fun i j ↦ Real.exp (stableLogWeight C logA ε i j - stableColMax C logA ε j) := by rfl
@[simp, grind =] theorem stableShiftedExp_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ)
    (i : ι) (j : κ) : stableShiftedExp C logA ε i j =
      Real.exp (stableLogWeight C logA ε i j - stableColMax C logA ε j) := by rfl

/-- Shifted column denominator `D_j = ∑_i E_{ij}`. -/
def stableColDenom (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ ∑ i, stableShiftedExp C logA ε i j
theorem stableColDenom_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) :
    stableColDenom C logA ε = fun j ↦ ∑ i, stableShiftedExp C logA ε i j := by rfl
@[simp, grind =] theorem stableColDenom_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ)
    (j : κ) : stableColDenom C logA ε j = ∑ i, stableShiftedExp C logA ε i j := by rfl

/-- Shifted cost-weighted column numerator `N_j = ∑_i C_{ij} E_{ij}`. -/
def stableColNumer (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ ∑ i, C i j * stableShiftedExp C logA ε i j
theorem stableColNumer_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) :
    stableColNumer C logA ε = fun j ↦ ∑ i, C i j * stableShiftedExp C logA ε i j := by rfl
@[simp, grind =] theorem stableColNumer_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ)
    (j : κ) : stableColNumer C logA ε j = ∑ i, C i j * stableShiftedExp C logA ε i j := by rfl

/-- Stabilized column mean transport cost `μ_j = N_j / D_j`. -/
def stableColMeanCost (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ stableColNumer C logA ε j / stableColDenom C logA ε j
theorem stableColMeanCost_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) :
    stableColMeanCost C logA ε =
      fun j ↦ stableColNumer C logA ε j / stableColDenom C logA ε j := by rfl
@[simp, grind =] theorem stableColMeanCost_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ)
    (j : κ) : stableColMeanCost C logA ε j =
      stableColNumer C logA ε j / stableColDenom C logA ε j := by rfl

/-- Log-sum-exp column reduction `d_j = M_j + \log D_j`. -/
def stableLogColSum (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ stableColMax C logA ε j + Real.log (stableColDenom C logA ε j)
theorem stableLogColSum_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) :
    stableLogColSum C logA ε =
      fun j ↦ stableColMax C logA ε j + Real.log (stableColDenom C logA ε j) := by rfl
@[simp, grind =] theorem stableLogColSum_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ)
    (j : κ) : stableLogColSum C logA ε j =
      stableColMax C logA ε j + Real.log (stableColDenom C logA ε j) := by rfl

/-- Log-domain reconstructed column mass `s_j = \exp(\log t_j + d_j)`. -/
def stableColMass (C : Matrix ι κ ℝ) (logA : ι → ℝ) (logT : κ → ℝ) (ε : ℝ) : κ → ℝ :=
  fun j ↦ Real.exp (logT j + stableLogColSum C logA ε j)
theorem stableColMass_def (C : Matrix ι κ ℝ) (logA : ι → ℝ) (logT : κ → ℝ) (ε : ℝ) :
    stableColMass C logA logT ε =
      fun j ↦ Real.exp (logT j + stableLogColSum C logA ε j) := by rfl
@[simp, grind =] theorem stableColMass_apply (C : Matrix ι κ ℝ) (logA : ι → ℝ) (logT : κ → ℝ)
    (ε : ℝ) (j : κ) :
    stableColMass C logA logT ε j = Real.exp (logT j + stableLogColSum C logA ε j) := by rfl

/-- Log-domain column total-variation residual `δ = (1 / 2) ∑_j |s_j - c_j|`. -/
def stableDelta [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (logA : ι → ℝ) (logT : κ → ℝ)
    (ε : ℝ) : ℝ := (1 / 2 : ℝ) * ∑ j, |stableColMass C logA logT ε j - c j|
theorem stableDelta_def [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (logA : ι → ℝ)
    (logT : κ → ℝ) (ε : ℝ) : stableDelta C c logA logT ε =
      (1 / 2 : ℝ) * ∑ j, |stableColMass C logA logT ε j - c j| := by rfl

/-- Shift-stabilized log-domain primal upper bound `U = ∑_j s_j μ_j + Ω δ`. -/
def stableUpperBound [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (logA : ι → ℝ) (logT : κ → ℝ)
    (ε Ω : ℝ) : ℝ :=
  (∑ j, stableColMass C logA logT ε j * stableColMeanCost C logA ε j) +
    Ω * stableDelta C c logA logT ε
theorem stableUpperBound_def [Fintype κ] (C : Matrix ι κ ℝ) (c : κ → ℝ) (logA : ι → ℝ)
    (logT : κ → ℝ) (ε Ω : ℝ) : stableUpperBound C c logA logT ε Ω =
      (∑ j, stableColMass C logA logT ε j * stableColMeanCost C logA ε j) +
        Ω * stableDelta C c logA logT ε := by rfl

/-- Every shifted exponential weight `stableShiftedExp C logA ε i j` lies in `(0, 1]`. -/
theorem stableShiftedExp_bounds (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) (i : ι) (j : κ) :
    0 < stableShiftedExp C logA ε i j ∧ stableShiftedExp C logA ε i j ≤ 1 := by
  rw [stableShiftedExp_apply]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (sub_nonpos.2 ?_)⟩
  rw [stableColMax_apply]
  exact Finset.le_sup' (f := fun i' ↦ stableLogWeight C logA ε i' j) (Finset.mem_univ i)

/-- Underflow-freedom bounds `1 ≤ D_j ≤ |ι|` on `D_j = stableColDenom C logA ε j`. -/
theorem one_le_stableColDenom_and_le_card (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) (j : κ) :
    1 ≤ stableColDenom C logA ε j ∧ stableColDenom C logA ε j ≤ (Fintype.card ι : ℝ) := by
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ stableLogWeight C logA ε i j)
  have hi₀_one : stableShiftedExp C logA ε i₀ j = 1 := by
    rw [stableShiftedExp_apply, stableColMax_apply, hi₀_eq, sub_self, Real.exp_zero]
  rw [stableColDenom_apply]
  refine ⟨hi₀_one ▸ Finset.single_le_sum
    (fun i _ ↦ (stableShiftedExp_bounds C logA ε i j).1.le) hi₀_mem, ?_⟩
  calc ∑ i, stableShiftedExp C logA ε i j
      ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (stableShiftedExp_bounds C logA ε i j).2
    _ = (Fintype.card ι : ℝ) := by simp

/-- Strict positivity of the shifted column denominator `stableColDenom C logA ε j`. -/
theorem stableColDenom_pos (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) (j : κ) :
    0 < stableColDenom C logA ε j :=
  zero_lt_one.trans_le (one_le_stableColDenom_and_le_card C logA ε j).1

/-- Columnwise convex-hull bounds `\min_i C_{ij} ≤ μ_j ≤ \max_i C_{ij}` on `μ_j`. -/
theorem stableColMeanCost_bounds (C : Matrix ι κ ℝ) (logA : ι → ℝ) (ε : ℝ) (j : κ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ C i j) ≤ stableColMeanCost C logA ε j ∧
      stableColMeanCost C logA ε j ≤ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ C i j) := by
  have hD : 0 < stableColDenom C logA ε j := stableColDenom_pos C logA ε j
  rw [stableColMeanCost_apply, le_div_iff₀ hD, div_le_iff₀ hD, stableColDenom_apply,
    stableColNumer_apply, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (f := fun i' ↦ C i' j) (Finset.mem_univ i))
      (stableShiftedExp_bounds C logA ε i j).1.le,
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun i' ↦ C i' j) (Finset.mem_univ i))
      (stableShiftedExp_bounds C logA ε i j).1.le⟩

private theorem exp_stableColMax_mul_shiftedExp_eq (C : Matrix ι κ ℝ) {A : ι → ℝ}
    (hA : ∀ i, 0 < A i) (ε : ℝ) (i : ι) (j : κ) :
    Real.exp (stableColMax C (fun i' ↦ Real.log (A i')) ε j) *
        stableShiftedExp C (fun i' ↦ Real.log (A i')) ε i j =
      gibbsKernel C ε i j * A i := by
  rw [stableShiftedExp_apply, ← Real.exp_add, add_sub_cancel, stableLogWeight_apply,
    sub_eq_add_neg, Real.exp_add, Real.exp_log (hA i), gibbsKernel_apply, neg_div, mul_comm]

private theorem exp_stableColMax_mul_denom_eq (C : Matrix ι κ ℝ) {A : ι → ℝ}
    (hA : ∀ i, 0 < A i) (ε : ℝ) (j : κ) :
    Real.exp (stableColMax C (fun i ↦ Real.log (A i)) ε j) *
        stableColDenom C (fun i ↦ Real.log (A i)) ε j = ∑ i, gibbsKernel C ε i j * A i := by
  rw [stableColDenom_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ exp_stableColMax_mul_shiftedExp_eq C hA ε i j

private theorem exp_stableColMax_mul_numer_eq (C : Matrix ι κ ℝ) {A : ι → ℝ}
    (hA : ∀ i, 0 < A i) (ε : ℝ) (j : κ) :
    Real.exp (stableColMax C (fun i ↦ Real.log (A i)) ε j) *
        stableColNumer C (fun i ↦ Real.log (A i)) ε j = certCostWeight C A ε j := by
  rw [stableColNumer_apply, certCostWeight_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_left_comm, exp_stableColMax_mul_shiftedExp_eq C hA ε i j, mul_assoc]

/-- Shift cancellation `μ_j = w_j / ∑_i (K_ε)_{ij} A_i` for `A > 0`. -/
theorem stableColMeanCost_eq_div (C : Matrix ι κ ℝ) {A : ι → ℝ}
    (hA : ∀ i, 0 < A i) (ε : ℝ) (j : κ) :
    stableColMeanCost C (fun i ↦ Real.log (A i)) ε j =
      certCostWeight C A ε j / ∑ i, gibbsKernel C ε i j * A i := by
  rw [← exp_stableColMax_mul_numer_eq C hA ε j, ← exp_stableColMax_mul_denom_eq C hA ε j,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', stableColMeanCost_apply]

/-- Columnwise mean cost representation `μ_j = (∑_i C_{ij} Z_{ij}) / s_j` for `Z = certPlan`. -/
theorem stableColMeanCost_eq_certPlan_div (C : Matrix ι κ ℝ) {c B t : κ → ℝ} {A : ι → ℝ} {ε : ℝ}
    (hc : ∀ j, 0 < c j) (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (j : κ) :
    stableColMeanCost C (fun i ↦ Real.log (A i)) ε j =
      (∑ i, C i j * certPlan C A t ε i j) / certColMarginal c B t j := by
  have hnum : ∑ i, C i j * certPlan C A t ε i j = t j * certCostWeight C A ε j := by
    rw [certCostWeight_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [certPlan_apply]; ring
  rw [hnum, ← sum_certPlan_col hc hB j, sum_certPlan_col_eq_mul_sum,
    mul_div_mul_left _ _ (ht j).ne', stableColMeanCost_eq_div C hA ε j]

/-- Log-sum-exp identity `d_j = \log (∑_i (K_ε)_{ij} A_i)` for `A > 0`. -/
theorem stableLogColSum_eq_log (C : Matrix ι κ ℝ) {A : ι → ℝ}
    (hA : ∀ i, 0 < A i) (ε : ℝ) (j : κ) :
    stableLogColSum C (fun i ↦ Real.log (A i)) ε j =
      Real.log (∑ i, gibbsKernel C ε i j * A i) := by
  rw [← exp_stableColMax_mul_denom_eq C hA ε j,
    Real.log_mul (Real.exp_pos _).ne' (stableColDenom_pos C _ ε j).ne',
    Real.log_exp, stableLogColSum_apply]

private theorem stableColMass_eq_mul_sum (C : Matrix ι κ ℝ) {A : ι → ℝ} {t : κ → ℝ}
    (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j) (ε : ℝ) (j : κ) :
    stableColMass C (fun i ↦ Real.log (A i)) (fun j' ↦ Real.log (t j')) ε j =
      t j * ∑ i, gibbsKernel C ε i j * A i := by
  have hsum_pos : 0 < ∑ i, gibbsKernel C ε i j * A i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (gibbsKernel_pos C ε i j) (hA i)) Finset.univ_nonempty
  rw [stableColMass_apply, stableLogColSum_eq_log C hA ε j, Real.exp_add,
    Real.exp_log (ht j), Real.exp_log hsum_pos]

/-- Exact agreement between `stableColMass` and `certColMarginal` under `B = c / (K_εᵀ A)`. -/
theorem stableColMass_eq_certColMarginal (C : Matrix ι κ ℝ) {c B t : κ → ℝ} {A : ι → ℝ} {ε : ℝ}
    (hc : ∀ j, 0 < c j) (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) (j : κ) :
    stableColMass C (fun i ↦ Real.log (A i)) (fun j' ↦ Real.log (t j')) ε j =
      certColMarginal c B t j := by
  rw [stableColMass_eq_mul_sum C hA ht ε j, ← sum_certPlan_col_eq_mul_sum C A t ε j,
    sum_certPlan_col hc hB j]

/-- Exact equality `∑_j s_j μ_j = ∑_j t_j w_j` for `A > 0` and `t > 0`. -/
theorem sum_stableColMass_mul_meanCost_eq [Fintype κ] (C : Matrix ι κ ℝ) {A : ι → ℝ} {t : κ → ℝ}
    (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j) (ε : ℝ) :
    ∑ j, stableColMass C (fun i ↦ Real.log (A i)) (fun j' ↦ Real.log (t j')) ε j *
        stableColMeanCost C (fun i ↦ Real.log (A i)) ε j =
      ∑ j, t j * certCostWeight C A ε j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum_pos : 0 < ∑ i, gibbsKernel C ε i j * A i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (gibbsKernel_pos C ε i j) (hA i)) Finset.univ_nonempty
  rw [stableColMass_eq_mul_sum C hA ht ε j, stableColMeanCost_eq_div C hA ε j,
    mul_assoc, mul_div_cancel₀ _ hsum_pos.ne']

/-- Equality `∑_j s_j μ_j = ⟨C, Z⟩` for `Z = certPlan C A t ε` when `A > 0` and `t > 0`. -/
theorem sum_stableColMass_mul_meanCost_eq_cost [Fintype κ] (C : Matrix ι κ ℝ) {A : ι → ℝ}
    {t : κ → ℝ} (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j) (ε : ℝ) :
    ∑ j, stableColMass C (fun i ↦ Real.log (A i)) (fun j' ↦ Real.log (t j')) ε j *
        stableColMeanCost C (fun i ↦ Real.log (A i)) ε j =
      C.unregularizedTransportCost (certPlan C A t ε) :=
  (sum_stableColMass_mul_meanCost_eq C hA ht ε).trans
    (unregularizedTransportCost_certPlan C A t ε).symm

/-- Exact algebraic equivalence between `stableUpperBound` and `certUpperBound`. -/
theorem stableUpperBound_eq_certUpperBound [Fintype κ] (C : Matrix ι κ ℝ) {c B t : κ → ℝ}
    {A : ι → ℝ} {ε Ω : ℝ} (hc : ∀ j, 0 < c j) (hA : ∀ i, 0 < A i) (ht : ∀ j, 0 < t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) :
    stableUpperBound C c (fun i ↦ Real.log (A i)) (fun j ↦ Real.log (t j)) ε Ω =
      certUpperBound C c A B t ε Ω := by
  have hδ : stableDelta C c (fun i ↦ Real.log (A i)) (fun j ↦ Real.log (t j)) ε =
      certDelta c B t := by
    rw [stableDelta_def, certDelta_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stableColMass_eq_certColMarginal C hc hA ht hB j]
  rw [stableUpperBound_def, certUpperBound_def, sum_stableColMass_mul_meanCost_eq C hA ht ε, hδ]

/-- Log-input form of `stableUpperBound_eq_certUpperBound` when `Real.exp ∘ logA = A` and
`Real.exp ∘ logT = t`. -/
theorem stableUpperBound_eq_certUpperBound_of_exp [Fintype κ] (C : Matrix ι κ ℝ)
    {c B t logT : κ → ℝ} {A logA : ι → ℝ} {ε Ω : ℝ} (hc : ∀ j, 0 < c j)
    (hlogA : ∀ i, Real.exp (logA i) = A i) (hlogT : ∀ j, Real.exp (logT j) = t j)
    (hB : ∀ j, B j = c j / ∑ i, gibbsKernel C ε i j * A i) :
    stableUpperBound C c logA logT ε Ω = certUpperBound C c A B t ε Ω := by
  have hA : ∀ i, 0 < A i := fun i ↦ hlogA i ▸ Real.exp_pos (logA i)
  have ht : ∀ j, 0 < t j := fun j ↦ hlogT j ▸ Real.exp_pos (logT j)
  have hA_eq : logA = fun i ↦ Real.log (A i) := funext fun i ↦ by rw [← hlogA i, Real.log_exp]
  have ht_eq : logT = fun j ↦ Real.log (t j) := funext fun j ↦ by rw [← hlogT j, Real.log_exp]
  rw [hA_eq, ht_eq]; exact stableUpperBound_eq_certUpperBound C hc hA ht hB

end ColumnStabilized
end StableLogUpperBound

end Papers.arxiv_2609_33814

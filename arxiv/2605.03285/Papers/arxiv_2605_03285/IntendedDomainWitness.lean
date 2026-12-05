module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.FiniteModelHelpers

/-!
# Intended-Domain Joint-Satisfiability Witness

Constructs a non-degenerate finite probability model jointly satisfying all identification
assumptions `(A1)`–`(A4)`, nuisance conditional-expectation specifications, overlap, $L^2(P)$
integrability, area-varying sampling probabilities $\pi_S$, non-constant sample propensities $e_0$
and area probabilities $\pi_{A,0}$, and heterogeneous nonzero area-specific average treatment
effects for *Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.exists_intended_domain_causal_sae_witness`: 32-point, two-area,
  two-stratum witness verifying non-vacuity of the main identification and efficiency hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2605_03285

public section

/-! ### Intended-domain joint-satisfiability witness -/

section IntendedDomainWitness

private def witX (ω : Fin 32) : Bool := decide (12 ≤ ω.val)
private def witA (ω : Fin 32) : Bool := decide ((6 ≤ ω.val ∧ ω.val < 12) ∨ 20 ≤ ω.val)
private def witZ (ω : Fin 32) : Bool :=
  decide ((14 ≤ ω.val ∧ ω.val < 16) ∨ (18 ≤ ω.val ∧ ω.val < 20) ∨
    (24 ≤ ω.val ∧ ω.val < 28) ∨ 30 ≤ ω.val)
private def witS (ω : Fin 32) : Bool :=
  decide (ω.val < 3 ∨ (6 ≤ ω.val ∧ ω.val < 9) ∨ (12 ≤ ω.val ∧ ω.val < 16) ∨
    (20 ≤ ω.val ∧ ω.val < 28))
private def witT (ω : Fin 32) : Bool :=
  decide (if ω.val < 12 then ω.val % 3 = 0 else ω.val % 2 = 1)
private def witY (t : Bool) (ω : Fin 32) : ℝ :=
  if t then (if witX ω then (if witZ ω then 6 else 4) else 1) else 0

private lemma wit_S_real : (unifFin 32).real {ω | witS ω = true} = 9 / 16 := by
  rw [unifFin_real_bool_of_len witS 18 (by decide)]; norm_num

private lemma wit_S_ne_zero : unifFin 32 {ω | witS ω = true} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [wit_S_real]; norm_num)

private lemma wit_ST_ne_zero (t : Bool) :
    unifFin 32 {ω | witS ω = true ∧ witT ω = t} ≠ 0 := by
  refine unifFin_ne_zero_of_real_pos ?_
  cases t
  · rw [unifFin_real_and_eq_of_len witS witT false 10 (by decide)]; norm_num
  · rw [unifFin_real_and_eq_of_len witS witT true 8 (by decide)]; norm_num

private lemma wit_areaProb (j : Bool) :
    areaProb (unifFin 32) witA j = if j then 9 / 16 else 7 / 16 := by
  cases j
  · rw [areaProb_unifFin_of_len witA false 14 (by decide)]; norm_num
  · rw [areaProb_unifFin_of_len witA true 18 (by decide)]; norm_num

/-- **Intended-domain joint-satisfiability witness**: exhibits a non-degenerate 32-point,
two-area (`𝒜 = Bool`), two-stratum (`𝒳 = Bool`, `𝒵 = Bool`) probability model simultaneously
satisfying `(A1)`–`(A4)`, all nuisance specifications, $L^2(P)$ integrability, area-varying
sampling probabilities $\pi_S$, non-constant sample propensities $e_0$ and area probabilities
$\pi_{A,0}$, and heterogeneous nonzero area-specific average treatment effects. -/
theorem exists_intended_domain_causal_sae_witness :
    ∃ (P : Measure (Fin 32)) (_ : IsProbabilityMeasure P)
      (X : Fin 32 → Bool) (Z : Fin 32 → Bool) (A : Fin 32 → Bool) (T S : Fin 32 → Bool)
      (Y : Bool → Fin 32 → ℝ) (πS : Bool → Bool → ℝ) (πA₀ : Bool → Bool → Bool → ℝ)
      (e₀ : Bool → Bool → ℝ) (m₀ : Bool → Bool → Bool → ℝ)
      (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A),
      MemLp (Y false) 2 P ∧ MemLp (Y true) 2 P ∧
      IsSamplingProb P X A S πS ∧
      IsSampleAreaProb P X Z A S πA₀ ∧
      IsSamplePropensity P X Z T S e₀ ∧
      IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀ ∧
      IsSamplingIgnorable P X Z A T S Y hX hA ∧
      IsSampleUnconfounded P X Z T S Y hX hZ ∧
      HasAreaCausalOverlap πS πA₀ e₀ ∧
      IsAreaIgnorable P X Z A T S Y hX hZ ∧
      areaATE P A Y false ≠ areaATE P A Y true ∧
      areaATE P A Y true ≠ 0 ∧
      (∃ x a₁ a₂, πS x a₁ ≠ πS x a₂) ∧
      (∃ x₁ z₁ x₂ z₂, e₀ x₁ z₁ ≠ e₀ x₂ z₂) ∧
      (∃ j x₁ z₁ x₂ z₂, πA₀ j x₁ z₁ ≠ πA₀ j x₂ z₂) := by
  let πS : Bool → Bool → ℝ := fun x a ↦ if x && a then 2 / 3 else 1 / 2
  let πA₀ : Bool → Bool → Bool → ℝ := fun j x _ ↦
    if x then (if j then 2 / 3 else 1 / 3) else 1 / 2
  let e₀ : Bool → Bool → ℝ := fun x _ ↦ if x then 1 / 2 else 1 / 3
  let m₀ : Bool → Bool → Bool → ℝ := fun t x z ↦
    if t then (if x then (if z then 6 else 4) else 1) else 0
  let witG : Bool → Fin 32 → ℤ := fun j ω ↦
    if witA ω == j then (if witX ω then (if witZ ω then 6 else 4) else 1) else 0
  have hτ_false : areaATE (unifFin 32) witA witY false = 23 / 7 := by
    rw [areaATE_unifFin_of_int witA witY false (7 / 16) (wit_areaProb false) (witG false)
      (fun ω ↦ by by_cases h : witA ω = false <;> cases witX ω <;> cases witZ ω <;>
        simp [h, witY, witG])
      46 (by decide)]
    norm_num
  have hτ_true : areaATE (unifFin 32) witA witY true = 11 / 3 := by
    rw [areaATE_unifFin_of_int witA witY true (9 / 16) (wit_areaProb true) (witG true)
      (fun ω ↦ by by_cases h : witA ω = true <;> cases witX ω <;> cases witZ ω <;>
        simp [h, witY, witG])
      66 (by decide)]
    norm_num
  refine ⟨unifFin 32, inferInstance, witX, witZ, witA, witT, witS, witY, πS, πA₀, e₀, m₀,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    memLp_two_of_finite _, memLp_two_of_finite _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hτ_false, hτ_true]; norm_num,
    by rw [hτ_true]; norm_num,
    ⟨true, false, true, by norm_num [πS]⟩,
    ⟨false, false, true, false, by norm_num [e₀]⟩,
    ⟨true, false, false, true, false, by norm_num [πA₀]⟩⟩
  · refine isSamplingProb_unifFin witX witA witS πS fun x a ↦ ?_
    cases x <;> cases a
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πS]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πS]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πS]) ?_; decide
    · refine nat_ratio_cast _ 2 3 (by norm_num) (by norm_num [πS]) ?_; decide
  · refine isSampleAreaProb_unifFin witX witZ witA witS wit_S_ne_zero πA₀ fun j x z ↦ ?_
    cases x <;> cases z <;> cases j
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 1 3 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 2 3 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 1 3 (by norm_num) (by norm_num [πA₀]) ?_; decide
    · refine nat_ratio_cast _ 2 3 (by norm_num) (by norm_num [πA₀]) ?_; decide
  · refine isSamplePropensity_unifFin witX witZ witT witS wit_S_ne_zero e₀ fun x z ↦ ?_
    cases x <;> cases z
    · refine nat_ratio_cast _ 1 3 (by norm_num) (by norm_num [e₀]) ?_; decide
    · refine nat_ratio_cast _ 1 3 (by norm_num) (by norm_num [e₀]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [e₀]) ?_; decide
    · refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [e₀]) ?_; decide
  · refine isOutcomeRegression_unifFin witX witZ witT witS witY wit_ST_ne_zero m₀ fun t x z ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with h
    · obtain ⟨⟨_, ht⟩, hxz⟩ := h
      obtain ⟨hx, hz⟩ := Prod.mk.inj hxz
      simp [realizedOutcome_apply, witY, m₀, ht, hx, hz]
    · ring
  · let pN : Bool × Bool → Bool × Bool × Bool → ℕ := fun q b ↦
      if b.1 != q.1 then 0 else if !q.1 then (if b.2.1 then 0 else if b.2.2 then 1 else 2) else 1
    let pD : Bool × Bool → Bool × Bool × Bool → ℕ := fun q b ↦
      if b.1 != q.1 then 1 else if !q.1 then (if b.2.1 then 1 else 3) else 4
    refine isSamplingIgnorable_unifFin witX witZ witA witT witS witY
      (fun ω ↦ (witX ω, witZ ω, witT ω))
      (fun b : Bool × Bool × Bool ↦
        ((0 : ℝ), (if b.1 then (if b.2.1 then (6 : ℝ) else 4) else 1), b.2.2, b.2.1))
      (fun q b ↦ (pN q b : ℝ) / (pD q b : ℝ)) (fun _ ↦ by simp [witY])
      (fun s ⟨x, a⟩ ⟨x', z', t'⟩ ↦ ?_) (fun ⟨x, a⟩ ⟨x', z', t'⟩ ↦ ?_)
    · cases s <;> cases x <;> cases a <;> cases x' <;> cases z' <;> cases t' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases x <;> cases a <;> cases x' <;> cases z' <;> cases t' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
  · let qN : Bool × Bool → Bool × Bool → ℕ := fun q b ↦ if q == b then 1 else 0
    refine isSampleUnconfounded_unifFin witX witZ witT witS witY wit_S_ne_zero
      (fun ω ↦ (witX ω, witZ ω))
      (fun b : Bool × Bool ↦ ((0 : ℝ), if b.1 then (if b.2 then (6 : ℝ) else 4) else 1))
      (fun q b ↦ (qN q b : ℝ) / ((1 : ℕ) : ℝ)) (fun _ ↦ by simp [witY])
      (fun t ⟨x, z⟩ ⟨x', z'⟩ ↦ ?_) (fun ⟨x, z⟩ ⟨x', z'⟩ ↦ ?_)
    · cases t <;> cases x <;> cases z <;> cases x' <;> cases z' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases x <;> cases z <;> cases x' <;> cases z' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
  · refine hasAreaCausalOverlap_iff.mpr ⟨1 / 4, by norm_num, ?_, ?_, ?_⟩
    · intro x a; cases x <;> cases a <;>
        (simp only [πS, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
         exact ⟨by norm_num, by norm_num⟩)
    · intro j x z; cases j <;> cases x <;> cases z <;>
        (simp only [πA₀, Bool.false_eq_true, ↓reduceIte]; exact ⟨by norm_num, by norm_num⟩)
    · intro x z; cases x <;> cases z <;>
        (simp only [e₀, Bool.false_eq_true, ↓reduceIte]; exact ⟨by norm_num, by norm_num⟩)
  · let rN : Bool × Bool → Bool × Bool × Bool → ℕ := fun q b ↦
      if (b.1, b.2.1) != q then 0 else if !q.1 then (if b.2.2 then 1 else 2) else 1
    let rD : Bool × Bool → Bool × Bool × Bool → ℕ := fun q b ↦
      if (b.1, b.2.1) != q then 1 else if !q.1 then 3 else 2
    refine isAreaIgnorable_unifFin witX witZ witA witT witS witY wit_S_ne_zero
      (fun ω ↦ (witX ω, witZ ω, witT ω))
      (fun b : Bool × Bool × Bool ↦
        ((0 : ℝ), (if b.1 then (if b.2.1 then (6 : ℝ) else 4) else 1), b.2.2))
      (fun q b ↦ (rN q b : ℝ) / (rD q b : ℝ)) (fun _ ↦ by simp [witY])
      (fun a ⟨x, z⟩ ⟨x', z', t'⟩ ↦ ?_) (fun ⟨x, z⟩ ⟨x', z', t'⟩ ↦ ?_)
    · cases a <;> cases x <;> cases z <;> cases x' <;> cases z' <;> cases t' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases x <;> cases z <;> cases x' <;> cases z' <;> cases t' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)

end IntendedDomainWitness

end

end Papers.arxiv_2605_03285

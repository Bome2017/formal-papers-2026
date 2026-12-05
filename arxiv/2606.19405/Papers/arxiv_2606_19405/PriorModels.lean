module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19405.Model
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epidemiological Reparameterisation, Latent-State Marginalisation, and Prior Models

This module formalizes Section 2.5 (`sec:reparam`), Section 4.1 (`subsubsec:bayes_model`), and
Section 5.3 (`subsec:assumptions`) of `arXiv:2606.19405v1` under standard Lean axioms:
- Epidemiological reparameterisations `BranchingParams.ofPerDegree` (`eq:reparam_inv`) and
  `BranchingParams.ofUncondR0` (`eq:R0_random`), rate rescaling `scaleRates`, and unit-timescale
  normalization `unitRate` (`eq:scaling`).
- Bayesian latent-state marginalisation `stateMargTerm` (`eq:state_marg`), positivity validating
  `Real.log (stateMargTerm ...)`, and the disproof `literal_eq_state_marg_fixed_i_false`.
- LogNormal prior densities `r0PriorSimPDF`, `r0PriorCovidPDF`, and `meanDegPriorCovidPDF` via
  `TauCeti.Probability.logNormalPDFReal`.
- Truncated Negative Binomial contact-degree distribution `negBinDegreeDist` via
  `TauCeti.Probability.negativeBinomialWeightReal`, with `1 ≤ E[K]` and `1 < E[K]` (`Kmax ≥ 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

namespace BranchingParams

/-! ### Epidemiological reparameterisation and rate scaling (`sec:reparam`) -/

/-- Reparameterised `BranchingParams` specified by per-degree reproduction number `R0k`, degree
`k ≥ 1`, total removal rate `γ > 0`, and sampling probability `pObs ∈ [0, 1]`
(`eq:reparam_inv`). -/
def ofPerDegree (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) : BranchingParams where
  β := R0k * γ / (k : ℝ)
  μ := (1 - pObs) * γ
  σ := pObs * γ
  β_nonneg := div_nonneg (mul_nonneg hR0 hγ.le) (Nat.cast_pos.mpr hk).le
  μ_nonneg := mul_nonneg (sub_nonneg.mpr hp1) hγ.le
  σ_nonneg := mul_nonneg hp0 hγ.le
  gamma_pos := by linarith

theorem ofPerDegree_def (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1 =
      ⟨R0k * γ / (k : ℝ), (1 - pObs) * γ, pObs * γ,
        div_nonneg (mul_nonneg hR0 hγ.le) (Nat.cast_pos.mpr hk).le,
        mul_nonneg (sub_nonneg.mpr hp1) hγ.le, mul_nonneg hp0 hγ.le, by linarith⟩ := by
  unfold ofPerDegree; rfl

@[simp]
theorem ofPerDegree_β (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1).β = R0k * γ / (k : ℝ) := by
  unfold ofPerDegree; rfl

@[simp]
theorem ofPerDegree_μ (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1).μ = (1 - pObs) * γ := by
  unfold ofPerDegree; rfl

@[simp]
theorem ofPerDegree_σ (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1).σ = pObs * γ := by
  unfold ofPerDegree; rfl

@[simp]
theorem ofPerDegree_γ (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1).γ = γ := by
  rw [BranchingParams.γ_def, ofPerDegree_μ, ofPerDegree_σ]; ring

@[simp]
theorem ofPerDegree_pObs (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1).pObs = pObs := by
  rw [BranchingParams.pObs_def, ofPerDegree_σ, ofPerDegree_γ]
  have hne : γ ≠ 0 := hγ.ne'; field_simp [hne]

@[simp]
theorem ofPerDegree_perDegreeR0 (R0k : ℝ) (k : ℕ) (hk : 1 ≤ k) (γ pObs : ℝ)
    (hR0 : 0 ≤ R0k) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofPerDegree R0k k hk γ pObs hR0 hγ hp0 hp1).perDegreeR0 k = R0k := by
  rw [BranchingParams.perDegreeR0_def, ofPerDegree_β, ofPerDegree_γ]
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγne : γ ≠ 0 := hγ.ne'; field_simp [hkne, hγne]

/-- Reparameterised `BranchingParams` specified by unconditional basic reproduction number `R0`,
degree distribution `W` with `0 < W.meanDeg`, total removal rate `γ > 0`, and sampling
probability `pObs ∈ [0, 1]` (`eq:R0_random`). -/
def ofUncondR0 (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) : BranchingParams where
  β := R0 * γ / W.meanDeg
  μ := (1 - pObs) * γ
  σ := pObs * γ
  β_nonneg := div_nonneg (mul_nonneg hR0 hγ.le) hW.le
  μ_nonneg := mul_nonneg (sub_nonneg.mpr hp1) hγ.le
  σ_nonneg := mul_nonneg hp0 hγ.le
  gamma_pos := by linarith

theorem ofUncondR0_def (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1 =
      ⟨R0 * γ / W.meanDeg, (1 - pObs) * γ, pObs * γ,
        div_nonneg (mul_nonneg hR0 hγ.le) hW.le,
        mul_nonneg (sub_nonneg.mpr hp1) hγ.le, mul_nonneg hp0 hγ.le, by linarith⟩ := by
  unfold ofUncondR0; rfl

@[simp]
theorem ofUncondR0_β (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1).β = R0 * γ / W.meanDeg := by
  unfold ofUncondR0; rfl

@[simp]
theorem ofUncondR0_μ (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1).μ = (1 - pObs) * γ := by
  unfold ofUncondR0; rfl

@[simp]
theorem ofUncondR0_σ (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1).σ = pObs * γ := by
  unfold ofUncondR0; rfl

@[simp]
theorem ofUncondR0_γ (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1).γ = γ := by
  rw [BranchingParams.γ_def, ofUncondR0_μ, ofUncondR0_σ]; ring

@[simp]
theorem ofUncondR0_pObs (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1).pObs = pObs := by
  rw [BranchingParams.pObs_def, ofUncondR0_σ, ofUncondR0_γ]
  have hne : γ ≠ 0 := hγ.ne'; field_simp [hne]

/-- The unconditional basic reproduction number of `ofUncondR0` equals `R0` (`eq:R0_random`). -/
theorem basicR0_ofUncondR0 (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) :
    W.basicR0 (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1) = R0 := by
  rw [DegreeDist.basicR0_def, ofUncondR0_β, ofUncondR0_γ]
  have hWne : W.meanDeg ≠ 0 := hW.ne'; have hγne : γ ≠ 0 := hγ.ne'; field_simp [hWne, hγne]

/-- The per-degree reproduction number induced by `ofUncondR0` is `k * R0 / E[K]`. -/
theorem perDegreeR0_ofUncondR0 (W : DegreeDist) (R0 γ pObs : ℝ) (hW : 0 < W.meanDeg)
    (hR0 : 0 ≤ R0) (hγ : 0 < γ) (hp0 : 0 ≤ pObs) (hp1 : pObs ≤ 1) (k : ℕ) :
    (ofUncondR0 W R0 γ pObs hW hR0 hγ hp0 hp1).perDegreeR0 k = (k : ℝ) * R0 / W.meanDeg := by
  rw [BranchingParams.perDegreeR0_def, ofUncondR0_β, ofUncondR0_γ]
  have hγne : γ ≠ 0 := hγ.ne'; field_simp [hγne]

/-- Positive scalar rescaling `(c * β, c * μ, c * σ)` of rate parameters (`eq:scaling`). -/
def scaleRates (c : ℝ) (hc : 0 < c) (θ : BranchingParams) : BranchingParams where
  β := c * θ.β
  μ := c * θ.μ
  σ := c * θ.σ
  β_nonneg := mul_nonneg hc.le θ.β_nonneg
  μ_nonneg := mul_nonneg hc.le θ.μ_nonneg
  σ_nonneg := mul_nonneg hc.le θ.σ_nonneg
  gamma_pos := by
    have h : c * θ.μ + c * θ.σ = c * (θ.μ + θ.σ) := by ring
    rw [h]; exact mul_pos hc θ.gamma_pos

@[simp]
theorem scaleRates_β (c : ℝ) (hc : 0 < c) (θ : BranchingParams) :
    (θ.scaleRates c hc).β = c * θ.β := by unfold scaleRates; rfl

@[simp]
theorem scaleRates_μ (c : ℝ) (hc : 0 < c) (θ : BranchingParams) :
    (θ.scaleRates c hc).μ = c * θ.μ := by unfold scaleRates; rfl

@[simp]
theorem scaleRates_σ (c : ℝ) (hc : 0 < c) (θ : BranchingParams) :
    (θ.scaleRates c hc).σ = c * θ.σ := by unfold scaleRates; rfl

@[simp]
theorem scaleRates_γ (c : ℝ) (hc : 0 < c) (θ : BranchingParams) :
    (θ.scaleRates c hc).γ = c * θ.γ := by
  rw [BranchingParams.γ_def, scaleRates_μ, scaleRates_σ, BranchingParams.γ_def]; ring

@[simp]
theorem scaleRates_pObs (c : ℝ) (hc : 0 < c) (θ : BranchingParams) :
    (θ.scaleRates c hc).pObs = θ.pObs := by
  rw [BranchingParams.pObs_def, scaleRates_σ, scaleRates_γ, BranchingParams.pObs_def]
  have hcne : c ≠ 0 := hc.ne'; have hγne : θ.γ ≠ 0 := θ.γ_ne_zero; field_simp [hcne, hγne]

@[simp]
theorem scaleRates_infRate (c : ℝ) (hc : 0 < c) (θ : BranchingParams) (k i : ℕ) :
    (θ.scaleRates c hc).infRate k i = c * θ.infRate k i := by
  rw [BranchingParams.infRate_def, scaleRates_β, BranchingParams.infRate_def]; ring

@[simp]
theorem scaleRates_exitRate (c : ℝ) (hc : 0 < c) (θ : BranchingParams) (k i : ℕ) :
    (θ.scaleRates c hc).exitRate k i = c * θ.exitRate k i := by
  rw [BranchingParams.exitRate_def, scaleRates_γ, scaleRates_infRate, BranchingParams.exitRate_def]
  ring

@[simp]
theorem scaleRates_perDegreeR0 (c : ℝ) (hc : 0 < c) (θ : BranchingParams) (k : ℕ) :
    (θ.scaleRates c hc).perDegreeR0 k = θ.perDegreeR0 k := by
  rw [BranchingParams.perDegreeR0_def, scaleRates_β, scaleRates_γ, BranchingParams.perDegreeR0_def]
  have hcne : c ≠ 0 := hc.ne'; have hγne : θ.γ ≠ 0 := θ.γ_ne_zero; field_simp [hcne, hγne]

/-- Unconditional basic reproduction number is invariant under rate rescaling. -/
theorem basicR0_scaleRates (W : DegreeDist) (c : ℝ) (hc : 0 < c) (θ : BranchingParams) :
    W.basicR0 (θ.scaleRates c hc) = W.basicR0 θ := by
  rw [DegreeDist.basicR0_def, scaleRates_β, scaleRates_γ, DegreeDist.basicR0_def]
  have hcne : c ≠ 0 := hc.ne'; have hγne : θ.γ ≠ 0 := θ.γ_ne_zero; field_simp [hcne, hγne]

/-- Unit-timescale normalization `γ = 1` obtained by dividing all rates by `θ.γ`
(`eq:scaling`). -/
def unitRate (θ : BranchingParams) : BranchingParams :=
  θ.scaleRates θ.γ⁻¹ (inv_pos.mpr θ.γ_pos)

theorem unitRate_def (θ : BranchingParams) :
    θ.unitRate = θ.scaleRates θ.γ⁻¹ (inv_pos.mpr θ.γ_pos) := by unfold unitRate; rfl

@[simp]
theorem unitRate_γ (θ : BranchingParams) : θ.unitRate.γ = 1 := by
  rw [unitRate_def, scaleRates_γ, inv_mul_cancel₀ θ.γ_ne_zero]

@[simp]
theorem unitRate_pObs (θ : BranchingParams) : θ.unitRate.pObs = θ.pObs := by
  rw [unitRate_def, scaleRates_pObs]

@[simp]
theorem unitRate_perDegreeR0 (θ : BranchingParams) (k : ℕ) :
    θ.unitRate.perDegreeR0 k = θ.perDegreeR0 k := by
  rw [unitRate_def, scaleRates_perDegreeR0]

/-- Rescaling `θ.unitRate` by `θ.γ` recovers `θ` identically (`eq:scaling`). -/
theorem scaleRates_γ_unitRate (θ : BranchingParams) :
    θ.unitRate.scaleRates θ.γ θ.γ_pos = θ := by
  rcases θ with ⟨β, μ, σ, hβ, hμ, hσ, hγ⟩
  have hne : μ + σ ≠ 0 := ne_of_gt hγ
  simp only [unitRate, scaleRates, BranchingParams.γ_def]
  congr 1 <;> field_simp [hne]

end BranchingParams

/-! ### Bayesian latent-state marginalisation (`eq:state_marg`) -/

/-- Latent-state marginalised branching contribution at a latent internal node with parent-edge
duration `δ` (`eq:state_marg`), summing over latent state `s ∈ {0, ..., k}`. -/
def stateMargTerm (θ : BranchingParams) (π : ℕ → ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (k + 1), π s * θ.infRate k s * Real.exp (-θ.exitRate k s * δ)

theorem stateMargTerm_def (θ : BranchingParams) (π : ℕ → ℝ) (k : ℕ) (δ : ℝ) :
    stateMargTerm θ π k δ =
      ∑ s ∈ Finset.range (k + 1), π s * θ.infRate k s * Real.exp (-θ.exitRate k s * δ) := by
  unfold stateMargTerm; rfl

/-- The saturated term `s = k` vanishes (`infRate k k = 0`), reducing the sum to `range k`. -/
theorem stateMargTerm_eq_sum_range (θ : BranchingParams) (π : ℕ → ℝ) (k : ℕ) (δ : ℝ) :
    stateMargTerm θ π k δ =
      ∑ s ∈ Finset.range k, π s * θ.infRate k s * Real.exp (-θ.exitRate k s * δ) := by
  rw [stateMargTerm_def, Finset.sum_range_succ, BranchingParams.infRate_self, mul_zero,
    zero_mul, add_zero]

/-- `stateMargTerm` is non-negative when the weights `π s` for `s < k` are non-negative. -/
theorem stateMargTerm_nonneg (θ : BranchingParams) {π : ℕ → ℝ} {k : ℕ}
    (hπ : ∀ s < k, 0 ≤ π s) (δ : ℝ) : 0 ≤ stateMargTerm θ π k δ := by
  rw [stateMargTerm_eq_sum_range]
  refine Finset.sum_nonneg fun s hs => ?_
  exact mul_nonneg (mul_nonneg (hπ s (Finset.mem_range.mp hs)) (θ.infRate_nonneg k s))
    (Real.exp_pos _).le

/-- `stateMargTerm` is strictly positive (validating `Real.log (stateMargTerm θ π k δ)`) when
`0 < θ.β`, `π s ≥ 0` on `s < k`, and some `s < k` has `0 < π s`. -/
theorem stateMargTerm_pos (θ : BranchingParams) (hβ : 0 < θ.β) {π : ℕ → ℝ} {k : ℕ}
    (hπ : ∀ s < k, 0 ≤ π s) (hpos : ∃ s < k, 0 < π s) (δ : ℝ) :
    0 < stateMargTerm θ π k δ := by
  rcases hpos with ⟨s₀, hs₀, hπs₀⟩
  rw [stateMargTerm_eq_sum_range]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s hs => ?_) (Finset.mem_range.mpr hs₀))
  · have hsub : 0 < ((k - s₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hs₀
    have hinf : 0 < θ.infRate k s₀ := by rw [BranchingParams.infRate_def]; exact mul_pos hsub hβ
    exact mul_pos (mul_pos hπs₀ hinf) (Real.exp_pos _)
  · exact mul_nonneg (mul_nonneg (hπ s (Finset.mem_range.mp hs)) (θ.infRate_nonneg k s))
      (Real.exp_pos _).le

/-- Counterexample refuting the literal fixed-`i` expression written in `eq:state_marg`
(`Manuscript.tex:1167`), where `i` was printed instead of the summation index `s`. Under genuine
strictly positive parameters `(θ, π, k, i, δ)`, the literal fixed-`i` sum differs from the true
latent-state marginalisation `stateMargTerm θ π k δ`. -/
theorem literal_eq_state_marg_fixed_i_false :
    ∃ (θ : BranchingParams) (π : ℕ → ℝ) (k i : ℕ) (δ : ℝ),
      k = 2 ∧ i = 0 ∧ 0 < θ.β ∧ 0 < θ.μ ∧ 0 < θ.σ ∧
        (∀ s, 0 ≤ π s) ∧ (∀ s ≤ k, 0 < π s) ∧
        ∑ s ∈ Finset.range (k + 1), π s = 1 ∧ 0 < δ ∧
        (∑ s ∈ Finset.range (k + 1),
          π s * θ.infRate k i * Real.exp (-θ.exitRate k i * δ)) ≠
          stateMargTerm θ π k δ := by
  let θ : BranchingParams :=
    ⟨1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let π : ℕ → ℝ := fun s => if s = 1 then 1 / 2 else if s ≤ 2 then 1 / 4 else 0
  refine ⟨θ, π, 2, 0, 1, rfl, rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    by norm_num, ?_⟩
  · intro s; dsimp [π]; split_ifs <;> norm_num
  · intro s _; dsimp [π]; split_ifs <;> norm_num
  · simp [π, Finset.sum_range_succ]; norm_num
  · have hγ : θ.γ = 1 := by rw [BranchingParams.γ_def]; norm_num [θ]
    have hi0 : θ.infRate 2 0 = 2 := by rw [BranchingParams.infRate_def]; norm_num [θ]
    have he0 : θ.exitRate 2 0 = 3 := by rw [BranchingParams.exitRate_def, hγ, hi0]; norm_num
    have hi1 : θ.infRate 2 1 = 1 := by rw [BranchingParams.infRate_def]; norm_num [θ]
    have he1 : θ.exitRate 2 1 = 2 := by rw [BranchingParams.exitRate_def, hγ, hi1]; norm_num
    have hlhs :
        (∑ s ∈ Finset.range 3, π s * θ.infRate 2 0 * Real.exp (-θ.exitRate 2 0 * 1)) =
          2 * Real.exp (-3) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [π]; rw [hi0, he0]; norm_num; ring
    have hrhs :
        stateMargTerm θ π 2 1 = 1 / 2 * Real.exp (-3) + 1 / 2 * Real.exp (-2) := by
      rw [stateMargTerm_eq_sum_range]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [π]; rw [hi0, he0, hi1, he1]; norm_num
    intro heq
    rw [hlhs, hrhs] at heq
    have hmul := congrArg (· * Real.exp 3) heq
    have hexp3 : Real.exp (-3 : ℝ) * Real.exp 3 = 1 := by rw [← Real.exp_add]; norm_num
    have hexp23 : Real.exp (-2 : ℝ) * Real.exp 3 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hlin : (2 : ℝ) = 1 / 2 + 1 / 2 * Real.exp 1 := by
      calc (2 : ℝ) = 2 * Real.exp (-3 : ℝ) * Real.exp 3 := by rw [mul_assoc, hexp3, mul_one]
        _ = (1 / 2 * Real.exp (-3 : ℝ) + 1 / 2 * Real.exp (-2 : ℝ)) * Real.exp 3 := hmul
        _ = 1 / 2 * (Real.exp (-3 : ℝ) * Real.exp 3) +
              1 / 2 * (Real.exp (-2 : ℝ) * Real.exp 3) := by ring
        _ = 1 / 2 + 1 / 2 * Real.exp 1 := by rw [hexp3, hexp23, mul_one]
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith

/-! ### LogNormal prior densities (`subsubsec:bayes_model`, `subsec:assumptions`) -/

/-- Simulation-study prior density `R_0 ~ LogNormal(log 5, 1)` (`subsubsec:bayes_model`). -/
def r0PriorSimPDF (x : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (Real.log 5) 1 x

theorem r0PriorSimPDF_def (x : ℝ) :
    r0PriorSimPDF x = TauCeti.Probability.logNormalPDFReal (Real.log 5) 1 x := by
  unfold r0PriorSimPDF; rfl

theorem r0PriorSimPDF_pos {x : ℝ} (hx : 0 < x) : 0 < r0PriorSimPDF x := by
  rw [r0PriorSimPDF_def]; exact TauCeti.Probability.logNormalPDFReal_pos (Real.log 5) one_ne_zero hx

@[simp]
theorem r0PriorSimPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) : r0PriorSimPDF x = 0 := by
  rw [r0PriorSimPDF_def]; exact TauCeti.Probability.logNormalPDFReal_of_nonpos hx (Real.log 5) 1

theorem r0PriorSimPDF_nonneg (x : ℝ) : 0 ≤ r0PriorSimPDF x := by
  rw [r0PriorSimPDF_def]; exact TauCeti.Probability.logNormalPDFReal_nonneg (Real.log 5) 1 x

/-- Karnataka COVID-19 prior density `R_0 ~ LogNormal(log 3, 1)` (`subsec:assumptions`). -/
def r0PriorCovidPDF (x : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (Real.log 3) 1 x

theorem r0PriorCovidPDF_def (x : ℝ) :
    r0PriorCovidPDF x = TauCeti.Probability.logNormalPDFReal (Real.log 3) 1 x := by
  unfold r0PriorCovidPDF; rfl

theorem r0PriorCovidPDF_pos {x : ℝ} (hx : 0 < x) : 0 < r0PriorCovidPDF x := by
  rw [r0PriorCovidPDF_def]
  exact TauCeti.Probability.logNormalPDFReal_pos (Real.log 3) one_ne_zero hx

@[simp]
theorem r0PriorCovidPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) : r0PriorCovidPDF x = 0 := by
  rw [r0PriorCovidPDF_def]; exact TauCeti.Probability.logNormalPDFReal_of_nonpos hx (Real.log 3) 1

theorem r0PriorCovidPDF_nonneg (x : ℝ) : 0 ≤ r0PriorCovidPDF x := by
  rw [r0PriorCovidPDF_def]; exact TauCeti.Probability.logNormalPDFReal_nonneg (Real.log 3) 1 x

/-- Karnataka COVID-19 prior density `μ_K ~ LogNormal(log 11, 0.5)` with log-standard-deviation
`0.5`, hence log-variance `0.5^2 = 1 / 4` (`subsec:assumptions`). -/
def meanDegPriorCovidPDF (x : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (Real.log 11) ⟨1 / 4, by norm_num⟩ x

theorem meanDegPriorCovidPDF_def (x : ℝ) :
    meanDegPriorCovidPDF x =
      TauCeti.Probability.logNormalPDFReal (Real.log 11) ⟨1 / 4, by norm_num⟩ x := by
  unfold meanDegPriorCovidPDF; rfl

theorem meanDegPriorCovidPDF_pos {x : ℝ} (hx : 0 < x) : 0 < meanDegPriorCovidPDF x := by
  rw [meanDegPriorCovidPDF_def]
  have hv : (⟨1 / 4, by norm_num⟩ : NNReal) ≠ 0 := by
    intro h
    have hval : (1 / 4 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at hval
  exact TauCeti.Probability.logNormalPDFReal_pos (Real.log 11) hv hx

@[simp]
theorem meanDegPriorCovidPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) : meanDegPriorCovidPDF x = 0 := by
  rw [meanDegPriorCovidPDF_def]
  exact TauCeti.Probability.logNormalPDFReal_of_nonpos hx (Real.log 11) ⟨1 / 4, by norm_num⟩

theorem meanDegPriorCovidPDF_nonneg (x : ℝ) : 0 ≤ meanDegPriorCovidPDF x := by
  rw [meanDegPriorCovidPDF_def]
  exact TauCeti.Probability.logNormalPDFReal_nonneg (Real.log 11) ⟨1 / 4, by norm_num⟩ x

/-! ### Truncated Negative Binomial degree distribution (`subsec:assumptions`) -/

/-- Success probability `p = φ_K / (μ_K + φ_K)` matching mean `μ_K` and dispersion `φ_K`. -/
def negBinSuccessProb (μK φK : ℝ) : ℝ := φK / (μK + φK)

theorem negBinSuccessProb_def (μK φK : ℝ) :
    negBinSuccessProb μK φK = φK / (μK + φK) := by unfold negBinSuccessProb; rfl

theorem negBinSuccessProb_pos {μK φK : ℝ} (hμ : 0 < μK) (hφ : 0 < φK) :
    0 < negBinSuccessProb μK φK := by
  rw [negBinSuccessProb_def]; exact div_pos hφ (add_pos hμ hφ)

theorem negBinSuccessProb_lt_one {μK φK : ℝ} (hμ : 0 < μK) (hφ : 0 < φK) :
    negBinSuccessProb μK φK < 1 := by
  rw [negBinSuccessProb_def, div_lt_one (add_pos hμ hφ)]; linarith

theorem one_sub_negBinSuccessProb {μK φK : ℝ} (hμ : 0 < μK) (hφ : 0 < φK) :
    1 - negBinSuccessProb μK φK = μK / (μK + φK) := by
  rw [negBinSuccessProb_def]
  have hne : μK + φK ≠ 0 := (add_pos hμ hφ).ne'; field_simp [hne]; ring

/-- Explicit Gamma-ratio formula for the Negative Binomial weight under `(μ_K, φ_K)`
reparameterisation (`subsec:assumptions`). -/
theorem negBinDegreeDist_weight_formula {μK φK : ℝ} (hμ : 0 < μK) (hφ : 0 < φK) (k : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal φK (negBinSuccessProb μK φK) k =
      Real.Gamma ((k : ℝ) + φK) / ((k.factorial : ℝ) * Real.Gamma φK) *
        (φK / (μK + φK)) ^ φK * (μK / (μK + φK)) ^ k := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hφ.ne' k,
    one_sub_negBinSuccessProb hμ hφ, negBinSuccessProb_def]
  rfl

private theorem negBinWeight_pos {μK φK : ℝ} (hμ : 0 < μK) (hφ : 0 < φK) (k : ℕ) :
    0 < TauCeti.Probability.negativeBinomialWeightReal φK (negBinSuccessProb μK φK) k :=
  (TauCeti.Probability.negativeBinomialWeightReal_pos_iff hφ.le
    (negBinSuccessProb_pos hμ hφ) (negBinSuccessProb_lt_one hμ hφ).le k).mpr
    (Or.inr ⟨hφ, negBinSuccessProb_lt_one hμ hφ⟩)

/-- Normalising constant `Z = ∑_{k=1}^{Kmax} w_NB(k; φ_K, φ_K / (μ_K + φ_K))` of the
truncated Negative Binomial degree distribution on `{1, ..., Kmax}`. -/
def negBinNormConst (Kmax : ℕ) (μK φK : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 Kmax,
    TauCeti.Probability.negativeBinomialWeightReal φK (negBinSuccessProb μK φK) k

theorem negBinNormConst_def (Kmax : ℕ) (μK φK : ℝ) :
    negBinNormConst Kmax μK φK =
      ∑ k ∈ Finset.Icc 1 Kmax,
        TauCeti.Probability.negativeBinomialWeightReal φK (negBinSuccessProb μK φK) k := by
  unfold negBinNormConst; rfl

theorem negBinNormConst_pos {Kmax : ℕ} (hK : 1 ≤ Kmax) {μK φK : ℝ}
    (hμ : 0 < μK) (hφ : 0 < φK) : 0 < negBinNormConst Kmax μK φK := by
  rw [negBinNormConst_def]
  exact Finset.sum_pos (fun k _ => negBinWeight_pos hμ hφ k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩

/-- Zero-truncated Negative Binomial contact degree distribution supported on `{1, ..., Kmax}`
(`subsec:assumptions`). -/
def negBinDegreeDist (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) : DegreeDist where
  maxDeg := Kmax
  w := fun k =>
    if 1 ≤ k ∧ k ≤ Kmax then
      TauCeti.Probability.negativeBinomialWeightReal φK (negBinSuccessProb μK φK) k /
        negBinNormConst Kmax μK φK
    else 0
  w_nonneg := fun k => by
    split_ifs
    · exact div_nonneg (negBinWeight_pos hμ hφ k).le (negBinNormConst_pos hK hμ hφ).le
    · exact le_rfl
  w_support := fun k hk => by
    have hnot : ¬ (1 ≤ k ∧ k ≤ Kmax) := by omega
    exact ite_eq_right_iff.mpr fun h => (hnot h).elim
  w_sum_one := by
    have hfilt : (Finset.range (Kmax + 1)).filter (fun k => 1 ≤ k ∧ k ≤ Kmax) =
        Finset.Icc 1 Kmax := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_div, ← negBinNormConst_def,
      div_self (negBinNormConst_pos hK hμ hφ).ne']

@[simp]
theorem negBinDegreeDist_maxDeg (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) :
    (negBinDegreeDist Kmax hK μK φK hμ hφ).maxDeg = Kmax := by
  unfold negBinDegreeDist; rfl

theorem negBinDegreeDist_w_of_mem (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Kmax) :
    (negBinDegreeDist Kmax hK μK φK hμ hφ).w k =
      TauCeti.Probability.negativeBinomialWeightReal φK (negBinSuccessProb μK φK) k /
        negBinNormConst Kmax μK φK := by
  unfold negBinDegreeDist; exact ite_eq_left_iff.mpr fun h => (h ⟨hk1, hk2⟩).elim

@[simp]
theorem negBinDegreeDist_w_zero (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) :
    (negBinDegreeDist Kmax hK μK φK hμ hφ).w 0 = 0 := by
  simp [negBinDegreeDist]

theorem negBinDegreeDist_w_pos (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Kmax) :
    0 < (negBinDegreeDist Kmax hK μK φK hμ hφ).w k := by
  rw [negBinDegreeDist_w_of_mem Kmax hK μK φK hμ hφ hk1 hk2]
  exact div_pos (negBinWeight_pos hμ hφ k) (negBinNormConst_pos hK hμ hφ)

/-- Since the truncated Negative Binomial distribution is supported on `{1, ..., Kmax}`, its
expected contact degree satisfies `1 ≤ E[K]`. -/
theorem one_le_negBinDegreeDist_meanDeg (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) :
    1 ≤ (negBinDegreeDist Kmax hK μK φK hμ hφ).meanDeg := by
  let W := negBinDegreeDist Kmax hK μK φK hμ hφ
  rw [DegreeDist.meanDeg_def, ← W.w_sum_one, negBinDegreeDist_maxDeg]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [W]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact le_mul_of_one_le_left (W.w_nonneg k) hk1

theorem negBinDegreeDist_meanDeg_pos (Kmax : ℕ) (hK : 1 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) :
    0 < (negBinDegreeDist Kmax hK μK φK hμ hφ).meanDeg :=
  lt_of_lt_of_le zero_lt_one (one_le_negBinDegreeDist_meanDeg Kmax hK μK φK hμ hφ)

/-- When `2 ≤ Kmax`, the truncated Negative Binomial degree distribution has strict mean-degree
lower bound `1 < E[K]`. -/
theorem one_lt_negBinDegreeDist_meanDeg (Kmax : ℕ) (hK : 2 ≤ Kmax) (μK φK : ℝ)
    (hμ : 0 < μK) (hφ : 0 < φK) :
    1 < (negBinDegreeDist Kmax (by omega) μK φK hμ hφ).meanDeg := by
  let W := negBinDegreeDist Kmax (by omega) μK φK hμ hφ
  rw [DegreeDist.meanDeg_def, ← W.w_sum_one, negBinDegreeDist_maxDeg]
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨2, Finset.mem_range.mpr (by omega), ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [W]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact le_mul_of_one_le_left (W.w_nonneg k) hk1
  · have hw2 : 0 < W.w 2 := negBinDegreeDist_w_pos Kmax (by omega) μK φK hμ hφ (by omega) hK
    have h2 : W.w 2 < (2 : ℝ) * W.w 2 := by linarith
    simpa using h2

end Papers.arxiv_2606_19405

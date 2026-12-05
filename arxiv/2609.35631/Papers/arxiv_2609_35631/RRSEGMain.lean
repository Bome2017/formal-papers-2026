module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35631.RRSEGTracking

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# RRSEG Output Accuracy, Main Theorem, Explicit Corollary, and Equation Bound

Formalization under standard Lean axioms of the composite output analysis, main convergence theorem,
concrete finite-horizon parameter schedule, asymptotic $O(L^2 D^2 / N^2 + \sigma^2 \log^3 N / N)$
rate, and equation-case last-iterate bound for Recentered Regularized Stochastic Extragradient
(RRSEG) from *Accelerated Algorithms for Stochastic Monotone Inclusions with Fixed Queries*
(`arXiv:2609.35631`):
1. Horizon parameter $Q_{N,\gamma}(a_0)$, averaging window $m = \lfloor\min\{Q, N\}\rfloor$,
   averaged oracle evaluation $\overline{F}_N$, final resolvent output $\widehat{z}_N$, and
   explicit schedule parameters `rrsegExplicitA0`, `rrsegExplicitQ`, `rrsegExplicitM`.
2. Averaged oracle accuracy bound (Lemma D.10) via suffix regularization ratio lower bounds,
   suffix clustering, and martingale-difference orthogonality.
3. Pointwise and $L^2$ residual bounds for the final resolvent output $\widehat{z}_N$ (Lemma D.11).
4. Main finite-horizon RMS residual theorem (Theorem 6.1).
5. Explicit parameter corollary, asymptotic squared residual rate (Corollary 6.2), and concrete
   equation-case last-iterate bound.

## Source correspondence

Anchored to `sections/rrseg_fbf_main.tex` (lines 47–180) and
`appendices/rrseg_fbf_proof.tex` (lines 624–847):
- Parameter definitions (lines 47–63): `rrsegQ`, `rrsegWindowM`, `rrsegAvgOracle`, `rrsegOutput`,
  `rrsegExplicitA0`, `rrsegExplicitQ`, `rrsegExplicitM`.
- `\label{rr:lem:output-average}` (`\label{rr:eq:output-average}`):
  `rrsegPower_output_average_bound`.
- `\label{rr:lem:output-residual}` (`\label{rr:eq:output-residual}`):
  `residual_rrsegHat_le`, `sqrt_integral_residual_rrsegHat_sq_le`.
- `\label{rr:thm:main}` (`\label{rr:eq:rms-main}`): `rrseg_main_theorem`.
- `\label{rr:cor:explicit}`: `rrsegExplicitQ_gt_one`, `rrseg_explicit_corollary`,
  `rrseg_explicit_asymptotic_rate`.
- `\label{rr:eq:equation-bound}`: `rrseg_explicit_equation_bound`,
  `rrseg_explicit_equation_asymptotic_rate`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. RRSEG Horizon Parameters, Averaged Oracle, and Composite Output -/

section OutputDefinitions

/-- Horizon-dependent regularization parameter
$Q_{N,\gamma}(a_0) := \frac{\frac{\gamma N}{3} - (L / a_0 - 1)}{\log(L / a_0)}$. -/
noncomputable def rrsegQ (N : ℕ) (γ a₀ L : ℝ) : ℝ :=
  (γ * (N : ℝ) / 3 - (L / a₀ - 1)) / Real.log (L / a₀)

/-- Definitional unfolding of `rrsegQ`. -/
theorem rrsegQ_def (N : ℕ) (γ a₀ L : ℝ) :
    rrsegQ N γ a₀ L = (γ * (N : ℝ) / 3 - (L / a₀ - 1)) / Real.log (L / a₀) := by
  unfold rrsegQ; rfl

/-- Pointwise evaluation formula for `rrsegQ`. -/
@[simp, grind =]
theorem rrsegQ_apply (N : ℕ) (γ a₀ L : ℝ) :
    rrsegQ N γ a₀ L = (γ * (N : ℝ) / 3 - (L / a₀ - 1)) / Real.log (L / a₀) :=
  rrsegQ_def N γ a₀ L

/-- Averaging window length $m := \lfloor \min\{Q, N\} \rfloor$ for the composite output. -/
noncomputable def rrsegWindowM (Q : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (min Q (N : ℝ))

/-- Definitional unfolding of `rrsegWindowM`. -/
theorem rrsegWindowM_def (Q : ℝ) (N : ℕ) :
    rrsegWindowM Q N = Nat.floor (min Q (N : ℝ)) := by
  unfold rrsegWindowM; rfl

/-- Pointwise evaluation formula for `rrsegWindowM`. -/
@[simp, grind =]
theorem rrsegWindowM_apply (Q : ℝ) (N : ℕ) :
    rrsegWindowM Q N = Nat.floor (min Q (N : ℝ)) :=
  rrsegWindowM_def Q N

/-- Averaged stochastic oracle evaluation
$\overline{F}_N := \frac{1}{m} \sum_{k=N-m}^{N-1} F_{\xi_k}(z_k)$ over the final $m$ iterates. -/
noncomputable def rrsegAvgOracle {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Fξ : Ξ → H → H) (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (N m : ℕ) : H :=
  ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N, Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k)

/-- Definitional unfolding of `rrsegAvgOracle`. -/
theorem rrsegAvgOracle_def {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Fξ : Ξ → H → H) (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (N m : ℕ) :
    rrsegAvgOracle Fξ A z₀ a₀ η lam ξ ζ N m =
      ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N, Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k) := by
  unfold rrsegAvgOracle; rfl

/-- Pointwise evaluation formula for `rrsegAvgOracle`. -/
@[simp, grind =]
theorem rrsegAvgOracle_apply {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Fξ : Ξ → H → H) (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (N m : ℕ) :
    rrsegAvgOracle Fξ A z₀ a₀ η lam ξ ζ N m =
      ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N, Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k) :=
  rrsegAvgOracle_def Fξ A z₀ a₀ η lam ξ ζ N m

/-- Final composite RRSEG output $\widehat{z}_N := J_{L^{-1} A}(z_N - L^{-1} \overline{F}_N)$. -/
noncomputable def rrsegOutput {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Fξ : Ξ → H → H) (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (L : ℝ) (N m : ℕ) : H :=
  MonotoneOperator.resolvent A (1 / L)
    (rrsegZ A Fξ z₀ a₀ η lam ξ ζ N - (1 / L) • rrsegAvgOracle Fξ A z₀ a₀ η lam ξ ζ N m)

/-- Definitional unfolding of `rrsegOutput`. -/
theorem rrsegOutput_def {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Fξ : Ξ → H → H) (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (L : ℝ) (N m : ℕ) :
    rrsegOutput Fξ A z₀ a₀ η lam ξ ζ L N m =
      MonotoneOperator.resolvent A (1 / L)
        (rrsegZ A Fξ z₀ a₀ η lam ξ ζ N - (1 / L) • rrsegAvgOracle Fξ A z₀ a₀ η lam ξ ζ N m) := by
  unfold rrsegOutput; rfl

/-- Pointwise evaluation formula for `rrsegOutput`. -/
@[simp, grind =]
theorem rrsegOutput_apply {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Fξ : Ξ → H → H) (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (L : ℝ) (N m : ℕ) :
    rrsegOutput Fξ A z₀ a₀ η lam ξ ζ L N m =
      MonotoneOperator.resolvent A (1 / L)
        (rrsegZ A Fξ z₀ a₀ η lam ξ ζ N - (1 / L) • rrsegAvgOracle Fξ A z₀ a₀ η lam ξ ζ N m) :=
  rrsegOutput_def Fξ A z₀ a₀ η lam ξ ζ L N m

/-- Concrete initial regularization parameter $a_0 := 18 L / N$ from the explicit schedule. -/
noncomputable def rrsegExplicitA0 (L : ℝ) (N : ℕ) : ℝ := 18 * L / (N : ℝ)

/-- Definitional unfolding of `rrsegExplicitA0`. -/
theorem rrsegExplicitA0_def (L : ℝ) (N : ℕ) : rrsegExplicitA0 L N = 18 * L / (N : ℝ) := by
  unfold rrsegExplicitA0; rfl

/-- Pointwise evaluation formula for `rrsegExplicitA0`. -/
@[simp, grind =]
theorem rrsegExplicitA0_apply (L : ℝ) (N : ℕ) : rrsegExplicitA0 L N = 18 * L / (N : ℝ) :=
  rrsegExplicitA0_def L N

/-- Concrete horizon parameter $Q_N := \frac{N / 18 + 1}{\log(N / 18)}$ from the explicit
schedule. -/
noncomputable def rrsegExplicitQ (N : ℕ) : ℝ :=
  ((N : ℝ) / 18 + 1) / Real.log ((N : ℝ) / 18)

/-- Definitional unfolding of `rrsegExplicitQ`. -/
theorem rrsegExplicitQ_def (N : ℕ) :
    rrsegExplicitQ N = ((N : ℝ) / 18 + 1) / Real.log ((N : ℝ) / 18) := by
  unfold rrsegExplicitQ; rfl

/-- Pointwise evaluation formula for `rrsegExplicitQ`. -/
@[simp, grind =]
theorem rrsegExplicitQ_apply (N : ℕ) :
    rrsegExplicitQ N = ((N : ℝ) / 18 + 1) / Real.log ((N : ℝ) / 18) :=
  rrsegExplicitQ_def N

/-- Concrete averaging window $m_N := \lfloor \min\{Q_N, N\} \rfloor$ from the explicit
schedule. -/
noncomputable def rrsegExplicitM (N : ℕ) : ℕ := rrsegWindowM (rrsegExplicitQ N) N

/-- Definitional unfolding of `rrsegExplicitM`. -/
theorem rrsegExplicitM_def (N : ℕ) : rrsegExplicitM N = rrsegWindowM (rrsegExplicitQ N) N := by
  unfold rrsegExplicitM; rfl

/-- Pointwise evaluation formula for `rrsegExplicitM`. -/
@[simp, grind =]
theorem rrsegExplicitM_apply (N : ℕ) : rrsegExplicitM N = rrsegWindowM (rrsegExplicitQ N) N :=
  rrsegExplicitM_def N

/-- Window length bounds: when $1 \le Q$ and $1 \le N$, the window `rrsegWindowM Q N` satisfies
$1 \le m$, $m \le N$, and $(m : \mathbb{R}) \le Q$. -/
theorem rrsegWindowM_bounds {Q : ℝ} {N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) :
    1 ≤ rrsegWindowM Q N ∧ rrsegWindowM Q N ≤ N ∧ (rrsegWindowM Q N : ℝ) ≤ Q := by
  rw [rrsegWindowM_apply]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmin_ge1 : (1 : ℝ) ≤ min Q (N : ℝ) := le_min hQ hN_ge1
  have h1 : 1 ≤ Nat.floor (min Q (N : ℝ)) := Nat.le_floor (by simpa using hmin_ge1)
  have hle_min : (Nat.floor (min Q (N : ℝ)) : ℝ) ≤ min Q (N : ℝ) := Nat.floor_le (by linarith)
  have hle_N : Nat.floor (min Q (N : ℝ)) ≤ N := by
    exact_mod_cast hle_min.trans (min_le_right _ _)
  exact ⟨h1, hle_N, hle_min.trans (min_le_left _ _)⟩

/-- The choice $Q = Q_{N,\gamma}(a_0)$ meets the traversal condition with equality. -/
theorem traversal_eq_of_rrsegQ {L γ a₀ : ℝ} {N : ℕ} (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    (hγ : 0 < γ) :
    (3 / γ) * (L / a₀ - 1 + rrsegQ N γ a₀ L * Real.log (L / a₀)) = (N : ℝ) := by
  have hlog : 0 < Real.log (L / a₀) := Real.log_pos ((one_lt_div ha₀).mpr ha₀L)
  rw [rrsegQ_apply, div_mul_cancel₀ _ hlog.ne']; field_simp [hγ.ne']; ring

end OutputDefinitions

/-! ### 2. Lemma D.10: Accuracy of Averaged Oracle Evaluations -/

section OutputAverage

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 := hu0 a (Finset.mem_insert_self a s)
      have ha1 := hu1 a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ hu0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, u i ≤ 1 := fun i hi ↦ hu1 i (Finset.mem_insert_of_mem hi)
      have hih := ih hs0 hs1
      have hsum_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hs0
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hmul := mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr ha1)
      nlinarith [mul_nonneg ha0 hsum_nn]

private lemma prod_div_succ_Ico {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → k ≤ b → f k ≠ 0) :
    ∏ k ∈ Finset.Ico a b, f k / f (k + 1) = f a / f b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => simp [div_self (hf a le_rfl le_rfl)]
  | succ r ih =>
      have hsplit : Finset.Ico a (a + (r + 1)) = insert (a + r) (Finset.Ico a (a + r)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp),
        ih (by omega) (fun k hk1 hk2 ↦ hf k hk1 (by omega)), ← add_assoc]
      have hne : f (a + r) ≠ 0 := hf (a + r) (by omega) (by omega)
      have hne1 : f (a + r + 1) ≠ 0 := hf (a + r + 1) (by omega) (by omega)
      field_simp [hne, hne1]

private lemma rrsegPowerA_one_sub_div_le {L Q γ a₀ : ℝ}
    (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L) (k : ℕ) :
    1 - rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) ≤ 1 / (9 * (Q + 1)) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hdiv := rrsegPowerA_div_succ_ge ha₀ ha₀L.le hQ0 hγ.le hγ_lt k
  have hηa := rrsegPowerEta_mul_a_le ha₀ ha₀L.le hQ0 hγ.le hγ_lt k
  have hηa_nn : 0 ≤ rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k :=
    mul_nonneg (rrsegPowerEta_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt k).le
      (rrsegPowerA_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt k).le
  have h1 : γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k ≤
      (1 / 3 : ℝ) * (1 / (3 * (Q + 1))) := by
    have h2 := mul_le_mul hγ13 hηa hηa_nn (by norm_num)
    linarith [show γ * rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k =
      γ * (rrsegPowerEta L Q γ a₀ k * rrsegPowerA L Q γ a₀ k) by ring]
  have hQ1 : Q + 1 ≠ 0 := by linarith
  have h3 : (1 / 3 : ℝ) * (1 / (3 * (Q + 1))) = 1 / (9 * (Q + 1)) := by field_simp [hQ1]; ring
  linarith

private lemma rrsegPowerA_suffix_ratio_gt {L Q γ a₀ : ℝ} {N m : ℕ}
    (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    (hmN : m ≤ N) (hmQ : (m : ℝ) ≤ Q) (haN : rrsegPowerA L Q γ a₀ N = L) :
    (8 / 9 : ℝ) < rrsegPowerA L Q γ a₀ (N - m) / L := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hpos : ∀ k, 0 < rrsegPowerA L Q γ a₀ k :=
    fun k ↦ rrsegPowerA_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt k
  have hmono := monotone_rrsegPowerA ha₀ ha₀L.le hQ0 hγ.le hγ_lt
  have hprod_eq : rrsegPowerA L Q γ a₀ (N - m) / L =
      ∏ k ∈ Finset.Ico (N - m) N,
        (1 - (1 - rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1))) := by
    calc rrsegPowerA L Q γ a₀ (N - m) / L
        = rrsegPowerA L Q γ a₀ (N - m) / rrsegPowerA L Q γ a₀ N := by rw [haN]
      _ = ∏ k ∈ Finset.Ico (N - m) N,
            rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1) :=
          (prod_div_succ_Ico (Nat.sub_le N m) (fun k _ _ ↦ (hpos k).ne')).symm
      _ = _ := Finset.prod_congr rfl fun k _ ↦ by ring
  have hprod_ge : 1 - ∑ k ∈ Finset.Ico (N - m) N,
        (1 - rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1)) ≤
      rrsegPowerA L Q γ a₀ (N - m) / L := by
    rw [hprod_eq]
    refine one_sub_sum_le_prod_one_sub _ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · rw [sub_nonneg, div_le_one (hpos (k + 1))]; exact hmono (Nat.le_succ k)
    · linarith [div_pos (hpos k) (hpos (k + 1))]
  have hsum_le : ∑ k ∈ Finset.Ico (N - m) N,
        (1 - rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1)) ≤
      (m : ℝ) / (9 * (Q + 1)) := by
    calc ∑ k ∈ Finset.Ico (N - m) N,
            (1 - rrsegPowerA L Q γ a₀ k / rrsegPowerA L Q γ a₀ (k + 1))
        ≤ ∑ _k ∈ Finset.Ico (N - m) N, (1 / (9 * (Q + 1))) :=
          Finset.sum_le_sum fun k _ ↦ rrsegPowerA_one_sub_div_le hγ hγ13 hQ ha₀ ha₀L k
      _ = (m : ℝ) / (9 * (Q + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, show N - (N - m) = m by omega, nsmul_eq_mul]; ring
  have hfrac_lt : (m : ℝ) / (9 * (Q + 1)) < 1 / 9 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma sqrt_quartic_tracking_le {a₀ a D σ γ Q : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hD : 0 < D) (hσ : 0 ≤ σ) (hγ23 : γ < 2 / 3) (hQ : 1 ≤ Q) :
    Real.sqrt ((a₀ / a) ^ (4 : ℝ) * D ^ 2 + 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) ≤
      (a₀ ^ 2 / a ^ 2) * D + σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) / a := by
  have h23 : 0 < 2 - 3 * γ := by linarith
  have hQ1 : 0 < Q + 1 := by linarith
  have hpow4 : (a₀ / a) ^ (4 : ℝ) = (a₀ ^ 2 / a ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; field_simp [ha.ne']
  rw [hpow4]
  have h1_nn : 0 ≤ (a₀ ^ 2 / a ^ 2) ^ 2 * D ^ 2 := by positivity
  have h2_nn : 0 ≤ 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2) := by positivity
  have hsplit : Real.sqrt ((a₀ ^ 2 / a ^ 2) ^ 2 * D ^ 2 +
      5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) ≤
      Real.sqrt ((a₀ ^ 2 / a ^ 2) ^ 2 * D ^ 2) +
        Real.sqrt (5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
    nlinarith [Real.sqrt_nonneg ((a₀ ^ 2 / a ^ 2) ^ 2 * D ^ 2),
      Real.sqrt_nonneg (5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2))]
  have hsq1 : Real.sqrt ((a₀ ^ 2 / a ^ 2) ^ 2 * D ^ 2) = (a₀ ^ 2 / a ^ 2) * D := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hsq2 : Real.sqrt (5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2)) =
      σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) / a := by
    rw [show 5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a ^ 2) =
        (σ / a) ^ 2 * (5 / (4 * (2 - 3 * γ) * (Q + 1))) by
      field_simp [h23.ne', hQ1.ne', ha.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hσ ha.le)]
    ring
  linarith

private lemma integrable_inner_of_memLp_two {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v : Ω → H}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P := by
  have hu_sq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv_sq := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine (hu_sq.add hv_sq).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (u ω) (v ω)).trans
    (by nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖), norm_nonneg (u ω), norm_nonneg (v ω)])

private lemma memLp_finset_sum_local {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma stronglyMeasurable_finset_sum_local {ι Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact stronglyMeasurable_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_oracleNoise_sq_le {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    [IsProbabilityMeasure Pξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (a r : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.Ico a (a + r),
        oracleNoise F Fξ (ξ k ω)
          (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)‖ ^ 2 ∂P ≤
      (r : ℝ) * σ ^ 2 := by
  obtain ⟨hξ_meas, hζ_meas, hξ_law, -, hindep⟩ := isRRSEGSampleSeq_iff.mp hsamp
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  let X : ℕ → Ω → H := fun k ω ↦
    oracleNoise F Fξ (ξ k ω) (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k)
  have hind : ∀ k, Indep (ℱ (2 * k)) (MeasurableSpace.comap (ξ k) inferInstance) P := fun k ↦ by
    simpa only [rrsegInterleave_two_mul] using
      hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
  have hzk_sm : ∀ k, StronglyMeasurable[ℱ (2 * k)]
      (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) := fun k ↦
    stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k
  have hX_sm : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (X k) := fun k ↦ by
    have hzk := (hzk_sm k).mono (ℱ.mono (Nat.le_succ (2 * k)))
    have hξk : Measurable[ℱ (2 * k + 1)] (ξ k) := by
      simpa only [rrsegInterleave_two_mul] using
        measurable_prefixFiltration_succ (rrsegInterleave ξ ζ)
          (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
    exact (stronglyMeasurable_eval_oracle hor.2.1 hξk hzk).sub
      (hprob.continuous_F.comp_stronglyMeasurable hzk)
  have hX_lp : ∀ k, MemLp (X k) 2 P := fun k ↦
    memLp_oracleNoise_comp (ℱ.le (2 * k)) hprob.continuous_F hor (hξ_meas k) (hξ_law k)
      (hind k) (hzk_sm k)
  have hX_cond0 : ∀ k, P[X k | ℱ (2 * k)] =ᵐ[P] 0 := fun k ↦
    condExp_oracleNoise_comp_ae_eq_zero (ℱ.le (2 * k)) hprob.continuous_F hor (hξ_meas k)
      (hξ_law k) (hind k) (hzk_sm k)
  have hX_sq : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ σ ^ 2 := fun k ↦
    integral_norm_oracleNoise_comp_sq_le (ℱ.le (2 * k)) hprob.continuous_F hor (hξ_meas k)
      (hξ_law k) (hind k) (hzk_sm k)
  induction r with
  | zero => simp
  | succ r ih =>
      let S : Ω → H := fun ω ↦ ∑ k ∈ Finset.Ico a (a + r), X k ω
      have hsplit : Finset.Ico a (a + (r + 1)) = insert (a + r) (Finset.Ico a (a + r)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hS_lp : MemLp S 2 P := memLp_finset_sum_local _ fun k _ ↦ hX_lp k
      have hS_sm : StronglyMeasurable[ℱ (2 * (a + r))] S :=
        stronglyMeasurable_finset_sum_local (Finset.Ico a (a + r)) fun k hk ↦
          (hX_sm k).mono (ℱ.mono (by have := (Finset.mem_Ico.mp hk).2; omega))
      have hS_sq_int := (memLp_two_iff_integrable_sq_norm hS_lp.aestronglyMeasurable).mp hS_lp
      have hXr_sq_int :=
        (memLp_two_iff_integrable_sq_norm (hX_lp (a + r)).aestronglyMeasurable).mp (hX_lp (a + r))
      have hin_int := integrable_inner_of_memLp_two hS_lp (hX_lp (a + r))
      have hcross_zero : ∫ ω, ⟪S ω, X (a + r) ω⟫_ℝ ∂P = 0 := by
        have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hS_sm hin_int
          ((hX_lp (a + r)).integrable one_le_two)
        have hce0 : P[fun ω ↦ ⟪S ω, X (a + r) ω⟫_ℝ | ℱ (2 * (a + r))] =ᵐ[P] 0 := by
          filter_upwards [hpull, hX_cond0 (a + r)] with ω hω h0
          change P[fun ω ↦ ⟪S ω, X (a + r) ω⟫_ℝ | ℱ (2 * (a + r))] ω =
            ⟪S ω, P[X (a + r) | ℱ (2 * (a + r))] ω⟫_ℝ at hω
          rw [hω, h0]; simp
        rw [← integral_condExp (ℱ.le (2 * (a + r))), integral_congr_ae hce0]; simp
      have hadd1 := integral_add hS_sq_int (hin_int.const_mul 2)
      have hadd2 := integral_add (hS_sq_int.add (hin_int.const_mul 2)) hXr_sq_int
      dsimp only [Pi.add_apply] at hadd1 hadd2
      have hexp : ∫ ω, ‖∑ k ∈ Finset.Ico a (a + (r + 1)), X k ω‖ ^ 2 ∂P =
          ∫ ω, ‖S ω‖ ^ 2 ∂P + ∫ ω, ‖X (a + r) ω‖ ^ 2 ∂P := by
        have hfun : (fun ω ↦ ‖∑ k ∈ Finset.Ico a (a + (r + 1)), X k ω‖ ^ 2) =
            fun ω ↦ (‖S ω‖ ^ 2 + 2 * ⟪S ω, X (a + r) ω⟫_ℝ) + ‖X (a + r) ω‖ ^ 2 := by
          ext ω; rw [hsplit, Finset.sum_insert (by simp), add_comm, norm_add_sq_real]
        rw [hfun, hadd2, hadd1, integral_const_mul, hcross_zero, mul_zero, add_zero]
      change ∫ ω, ‖∑ k ∈ Finset.Ico a (a + (r + 1)), X k ω‖ ^ 2 ∂P ≤ _
      rw [hexp]; push_cast; linarith [ih, hX_sq (a + r)]

private lemma rrsegPower_suffix_clustering {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ : ℝ} (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N m : ℕ}
    (hmN : m ≤ N) (hmQ : (m : ℝ) ≤ Q) (haN : rrsegPowerA L Q γ a₀ N = L)
    {k : ℕ} (hk_lo : N - m ≤ k) (hk_hi : k ≤ N) :
    Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k -
          rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N‖ ^ 2 ∂P) ≤
      (77 / 32 : ℝ) * (a₀ ^ 2 / L ^ 2) * D +
        (9 / 4 : ℝ) * (σ / L) * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hγ23 : γ < 2 / 3 := by linarith
  let η := rrsegPowerEta L Q γ a₀
  let lam := rrsegPowerLam L Q γ a₀
  let a := rrsegPowerA L Q γ a₀
  let z : ℕ → Ω → H := fun i ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) i
  let r : ℕ → Ω → H := fun i ω ↦ rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) i
  have hη_pos : ∀ j, 0 < η j := fun j ↦ rrsegPowerEta_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt j
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ rrsegPowerLam_nonneg ha₀ ha₀L.le hQ0 hγ.le hγ_lt j
  have hmono := monotone_rrsegPowerA ha₀ ha₀L.le hQ0 hγ.le hγ_lt
  have hratio_gt := rrsegPowerA_suffix_ratio_gt hγ hγ13 hQ ha₀ ha₀L hmN hmQ haN
  have hL : 0 < L := hprob.1
  have hD : 0 < D := hprob.2.1
  have hσ : 0 ≤ σ := hor.1
  let Cσ : ℝ := Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1)))
  let B : ℝ := (81 / 64 : ℝ) * (a₀ ^ 2 / L ^ 2) * D + (9 / 8 : ℝ) * (σ / L) * Cσ
  have hbound_of_a : ∀ {x : ℝ} {j : ℕ}, N - m ≤ j →
      x ≤ (a₀ / a j) ^ (4 : ℝ) * D ^ 2 +
        5 * σ ^ 2 / (4 * (2 - 3 * γ) * (Q + 1) * a j ^ 2) →
      Real.sqrt x ≤ B := fun {x j} hj hx ↦ by
    have haj : 0 < a j := rrsegPowerA_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt j
    have h89 : (8 / 9 : ℝ) * L < a j := lt_of_lt_of_le ((lt_div_iff₀ hL).mp hratio_gt) (hmono hj)
    have hinv : 1 / a j ≤ 9 / (8 * L) := by rw [div_le_div_iff₀ haj (by positivity)]; linarith
    have hinv2 : 1 / a j ^ 2 ≤ 81 / (64 * L ^ 2) := by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / a j) hinv 2
      linarith [show (1 / a j) ^ 2 = 1 / a j ^ 2 by ring,
        show (9 / (8 * L)) ^ 2 = 81 / (64 * L ^ 2) by ring]
    have hsq := (Real.sqrt_le_sqrt hx).trans (sqrt_quartic_tracking_le ha₀ haj hD hσ hγ23 hQ)
    have hdet : a₀ ^ 2 / a j ^ 2 * D ≤ (81 / 64 : ℝ) * (a₀ ^ 2 / L ^ 2) * D := by
      rw [show a₀ ^ 2 / a j ^ 2 = a₀ ^ 2 * (1 / a j ^ 2) by ring,
        show (81 / 64 : ℝ) * (a₀ ^ 2 / L ^ 2) = a₀ ^ 2 * (81 / (64 * L ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2 (sq_nonneg a₀)) hD.le
    have hnoi : σ * Cσ / a j ≤ (9 / 8 : ℝ) * (σ / L) * Cσ := by
      rw [show σ * Cσ / a j = (σ * Cσ) * (1 / a j) by ring,
        show (9 / 8 : ℝ) * (σ / L) * Cσ = (σ * Cσ) * (9 / (8 * L)) by ring]
      exact mul_le_mul_of_nonneg_left hinv (mul_nonneg hσ (Real.sqrt_nonneg _))
    dsimp only [B]; linarith
  have hzk_rk : Real.sqrt (∫ ω, ‖z k ω - r k ω‖ ^ 2 ∂P) ≤ B :=
    hbound_of_a hk_lo (rrsegPower_tracking_bound (p := 4) hprob hor (by norm_num) hγ hγ23
      (by linarith) hQ ha₀ ha₀L.le hsamp k)
  have hzN_rN : Real.sqrt (∫ ω, ‖z N ω - r N ω‖ ^ 2 ∂P) ≤ (a₀ ^ 2 / L ^ 2) * D + (σ / L) * Cσ := by
    have htr := rrsegPower_tracking_bound (p := 4) hprob hor (by norm_num) hγ hγ23
      (by linarith) hQ ha₀ ha₀L.le hsamp N
    rw [haN] at htr
    have hsq := (Real.sqrt_le_sqrt htr).trans (sqrt_quartic_tracking_le ha₀ hL hD hσ hγ23 hQ)
    linarith [show σ * Cσ / L = (σ / L) * Cσ by ring]
  have hr_step_lp : ∀ j ∈ Finset.Ico k N, MemLp (fun ω ↦ ‖r (j + 1) ω - r j ω‖) 2 P := fun j _ ↦
    ((memLp_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp (j + 1)).sub
      (memLp_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp j)).norm
  have hrk_rN : Real.sqrt (∫ ω, ‖r k ω - r N ω‖ ^ 2 ∂P) ≤ (1 / 9 : ℝ) * B := by
    have hpw : ∀ ω, ‖r k ω - r N ω‖ ≤ ∑ j ∈ Finset.Ico k N, ‖r (j + 1) ω - r j ω‖ := fun ω ↦ by
      rw [norm_sub_rev, ← Finset.sum_Ico_sub (fun j ↦ r j ω) hk_hi]
      exact norm_sum_le (Finset.Ico k N) _
    have hsum_lp := memLp_finset_sum_local (Finset.Ico k N) hr_step_lp
    have hsum_int : Integrable (fun ω ↦ (∑ j ∈ Finset.Ico k N, ‖r (j + 1) ω - r j ω‖) ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hsum_lp.aestronglyMeasurable).mp hsum_lp
    have hmink := (Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
      hsum_int (ae_of_all P fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hpw ω) 2))).trans
      (sqrt_integral_sq_sum_le (Finset.Ico k N) hr_step_lp)
    have hB_nn : 0 ≤ B := by positivity
    have hterm_bd : ∀ j ∈ Finset.Ico k N,
        Real.sqrt (∫ ω, ‖r (j + 1) ω - r j ω‖ ^ 2 ∂P) ≤ (1 / (9 * (Q + 1))) * B := fun j hj ↦ by
      have hj_lo : N - m ≤ j + 1 := by have := (Finset.mem_Ico.mp hj).1; omega
      have hrm := sqrt_integral_rrsegRoot_succ_sub_rrsegRoot_le hprob.2.2.1 hprob.2.2.2.1
        hprob.2.2.2.2.1 Fξ z₀ η lam ξ ζ (rrsegA_pos ha₀ hlam_nn j)
        (rrsegA_pos ha₀ hlam_nn (j + 1)) (hlam_nn j)
        (memLp_rrsegZ_succ_sub_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp j)
      have hratio_le : lam j / rrsegA a₀ lam (j + 1) ≤ 1 / (9 * (Q + 1)) := by
        dsimp only [lam]
        rw [rrsegA_rrsegPowerLam, rrsegPowerLam_apply]
        have haj1 := rrsegPowerA_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt (j + 1)
        rw [show (rrsegPowerA L Q γ a₀ (j + 1) - rrsegPowerA L Q γ a₀ j) /
            rrsegPowerA L Q γ a₀ (j + 1) =
            1 - rrsegPowerA L Q γ a₀ j / rrsegPowerA L Q γ a₀ (j + 1) by field_simp [haj1.ne']]
        exact rrsegPowerA_one_sub_div_le hγ hγ13 hQ ha₀ ha₀L j
      have hpre := hbound_of_a hj_lo (rrsegPower_pretransport_bound (p := 4) hprob hor
        (by norm_num) hγ hγ23 (by linarith) hQ ha₀ ha₀L.le hsamp j)
      exact hrm.trans (mul_le_mul hratio_le hpre (Real.sqrt_nonneg _) (by positivity))
    refine hmink.trans ((Finset.sum_le_sum hterm_bd).trans ?_)
    have hcard : ((Finset.Ico k N).card : ℝ) ≤ Q + 1 := by
      rw [Nat.card_Ico]
      exact (show ((N - k : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : N - k ≤ m)).trans
        (by linarith)
    have hfrac : ((Finset.Ico k N).card : ℝ) * (1 / (9 * (Q + 1))) ≤ 1 / 9 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.Ico k N).card : ℝ) * ((1 / (9 * (Q + 1))) * B)
        = (((Finset.Ico k N).card : ℝ) * (1 / (9 * (Q + 1)))) * B := by ring
      _ ≤ (1 / 9 : ℝ) * B := mul_le_mul_of_nonneg_right hfrac hB_nn
  have hzr_k_lp : MemLp (fun ω ↦ z k ω - r k ω) 2 P :=
    memLp_rrsegZ_sub_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp k
  have hrr_lp : MemLp (fun ω ↦ r k ω - r N ω) 2 P :=
    (memLp_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp k).sub
      (memLp_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp N)
  have hrz_N_lp : MemLp (fun ω ↦ r N ω - z N ω) 2 P :=
    (memLp_rrsegRoot hprob hor ha₀ η lam hη_pos hlam_nn hsamp N).sub
      (memLp_rrsegZ hprob hor a₀ η lam hη_pos hsamp N)
  have htri1 := sqrt_integral_norm_add_le hzr_k_lp hrr_lp
  have htri2 := sqrt_integral_norm_add_le (hzr_k_lp.add hrr_lp) hrz_N_lp
  dsimp only [Pi.add_apply] at htri2
  have hrew1 : (fun ω ↦ ‖(z k ω - r k ω) + (r k ω - r N ω) + (r N ω - z N ω)‖ ^ 2) =
      fun ω ↦ ‖z k ω - z N ω‖ ^ 2 := funext fun ω ↦ by congr 2; abel
  have hrew2 : (fun ω ↦ ‖r N ω - z N ω‖ ^ 2) = fun ω ↦ ‖z N ω - r N ω‖ ^ 2 :=
    funext fun ω ↦ by rw [norm_sub_rev]
  rw [hrew1, hrew2] at htri2
  have halg : (1 + 1 / 9 : ℝ) * B + ((a₀ ^ 2 / L ^ 2) * D + (σ / L) * Cσ) =
      (77 / 32 : ℝ) * (a₀ ^ 2 / L ^ 2) * D + (9 / 4 : ℝ) * (σ / L) * Cσ := by
    dsimp only [B]; ring
  change Real.sqrt (∫ ω, ‖z k ω - z N ω‖ ^ 2 ∂P) ≤ _
  linarith

/-- **Lemma D.10 (`rr:lem:output-average`, `rr:eq:output-average`)**: accuracy of the averaged
stochastic oracle evaluation $\overline{F}_N = \frac{1}{m}\sum_{k=N-m}^{N-1} F_{\xi_k}(z_k)$
under the quartic ($p = 4$) power-law schedule with $a_N = L$:
$$\left(\mathbb{E}\|\overline{F}_N - F(z_N)\|^2\right)^{1/2} \le
  \frac{77}{32} \frac{a_0^2}{L} D + \frac{\sigma}{\sqrt{m}} +
  \frac{9}{4} \sigma \sqrt{\frac{5}{4(2 - 3\gamma)(Q + 1)}}.$$ -/
theorem rrsegPower_output_average_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {Q γ a₀ : ℝ} (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3) (hQ : 1 ≤ Q) (ha₀ : 0 < a₀) (ha₀L : a₀ < L)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ} (hN : 1 ≤ N)
    (haN : rrsegPowerA L Q γ a₀ N = L) :
    let m := rrsegWindowM Q N
    Real.sqrt (∫ ω, ‖rrsegAvgOracle Fξ A z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N m -
          F (rrsegZ A Fξ z₀ a₀ (rrsegPowerEta L Q γ a₀) (rrsegPowerLam L Q γ a₀)
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)‖ ^ 2 ∂P) ≤
      (77 / 32 : ℝ) * (a₀ ^ 2 / L) * D + σ / Real.sqrt (m : ℝ) +
        (9 / 4 : ℝ) * σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) := by
  intro m
  obtain ⟨hm1, hmN, hmQ⟩ := rrsegWindowM_bounds hQ hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  let η := rrsegPowerEta L Q γ a₀
  let lam := rrsegPowerLam L Q γ a₀
  let z : ℕ → Ω → H := fun i ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) i
  have hη_pos : ∀ j, 0 < η j := fun j ↦ rrsegPowerEta_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt j
  obtain ⟨hξ_meas, hζ_meas, hξ_law, -, hindep⟩ := isRRSEGSampleSeq_iff.mp hsamp
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  let S₁ : Ω → H := fun ω ↦
    ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N, oracleNoise F Fξ (ξ k ω) (z k ω)
  let S₂ : Ω → H := fun ω ↦ ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N, (F (z k ω) - F (z N ω))
  have hdecomp : ∀ ω, rrsegAvgOracle Fξ A z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N m -
      F (z N ω) = S₁ ω + S₂ ω := fun ω ↦ by
    dsimp only [S₁, S₂, z]
    rw [rrsegAvgOracle_apply, ← smul_add, ← Finset.sum_add_distrib]
    have hsum_F : ((m : ℝ)⁻¹) • ∑ _k ∈ Finset.Ico (N - m) N, F (z N ω) = F (z N ω) := by
      rw [Finset.sum_const, Nat.card_Ico, show N - (N - m) = m by omega,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    conv_lhs => rw [← hsum_F]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [oracleNoise_apply]; abel
  have hS₁_lp : MemLp S₁ 2 P := by
    refine (memLp_finset_sum_local (Finset.Ico (N - m) N) fun k _ ↦ ?_).const_smul (m : ℝ)⁻¹
    have hzk := stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη_pos
      hξ_meas hζ_meas k
    have hind : Indep (ℱ (2 * k)) (MeasurableSpace.comap (ξ k) inferInstance) P := by
      simpa only [rrsegInterleave_two_mul] using
        hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
    exact memLp_oracleNoise_comp (ℱ.le (2 * k)) hprob.continuous_F hor (hξ_meas k) (hξ_law k)
      hind hzk
  have hdiff_lp : ∀ k, MemLp (fun ω ↦ F (z k ω) - F (z N ω)) 2 P := fun k ↦ by
    have hzk_sm := (stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη_pos
      hξ_meas hζ_meas k).mono (ℱ.le (2 * k))
    have hzN_sm := (stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη_pos
      hξ_meas hζ_meas N).mono (ℱ.le (2 * N))
    have hsm : StronglyMeasurable (fun ω ↦ F (z k ω) - F (z N ω)) :=
      (hprob.continuous_F.comp_stronglyMeasurable hzk_sm).sub
        (hprob.continuous_F.comp_stronglyMeasurable hzN_sm)
    have hzk_zN_lp := (memLp_rrsegZ hprob hor a₀ η lam hη_pos hsamp k).sub
      (memLp_rrsegZ hprob hor a₀ η lam hη_pos hsamp N)
    exact MemLp.mono' (hzk_zN_lp.norm.const_mul L) hsm.aestronglyMeasurable
      (ae_of_all P fun ω ↦ hprob.norm_sub_le _ _)
  have hS₂_lp : MemLp S₂ 2 P :=
    (memLp_finset_sum_local (Finset.Ico (N - m) N) fun k _ ↦ hdiff_lp k).const_smul (m : ℝ)⁻¹
  have hS₁_bd : Real.sqrt (∫ ω, ‖S₁ ω‖ ^ 2 ∂P) ≤ σ / Real.sqrt (m : ℝ) := by
    have hmart := integral_sum_oracleNoise_sq_le hprob hor a₀ η lam hη_pos hsamp (N - m) m
    rw [show N - m + m = N by omega] at hmart
    have hscale : ∫ ω, ‖S₁ ω‖ ^ 2 ∂P ≤ σ ^ 2 / (m : ℝ) := by
      have hrew : (fun ω ↦ ‖S₁ ω‖ ^ 2) = fun ω ↦ ((m : ℝ)⁻¹) ^ 2 *
          ‖∑ k ∈ Finset.Ico (N - m) N, oracleNoise F Fξ (ξ k ω) (z k ω)‖ ^ 2 := by
        ext ω; dsimp only [S₁]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow]
      rw [hrew, integral_const_mul]
      calc ((m : ℝ)⁻¹) ^ 2 * ∫ ω, _ ∂P ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * σ ^ 2) :=
            mul_le_mul_of_nonneg_left hmart (sq_nonneg _)
        _ = σ ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
    exact (Real.sqrt_le_sqrt hscale).trans_eq (by
      rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hor.1])
  have hS₂_bd : Real.sqrt (∫ ω, ‖S₂ ω‖ ^ 2 ∂P) ≤
      (77 / 32 : ℝ) * (a₀ ^ 2 / L) * D +
        (9 / 4 : ℝ) * σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) := by
    have hsum_norm_lp : MemLp (fun ω ↦ ∑ k ∈ Finset.Ico (N - m) N, ‖F (z k ω) - F (z N ω)‖) 2 P :=
      memLp_finset_sum_local _ fun k _ ↦ (hdiff_lp k).norm
    have hsum_int : Integrable (fun ω ↦
        (∑ k ∈ Finset.Ico (N - m) N, ‖F (z k ω) - F (z N ω)‖) ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hsum_norm_lp.aestronglyMeasurable).mp hsum_norm_lp
    have hscale_eq : Real.sqrt (∫ ω, ‖S₂ ω‖ ^ 2 ∂P) = (m : ℝ)⁻¹ * Real.sqrt (∫ ω,
        ‖∑ k ∈ Finset.Ico (N - m) N, (F (z k ω) - F (z N ω))‖ ^ 2 ∂P) := by
      have hrew : (fun ω ↦ ‖S₂ ω‖ ^ 2) = fun ω ↦ ((m : ℝ)⁻¹) ^ 2 *
          ‖∑ k ∈ Finset.Ico (N - m) N, (F (z k ω) - F (z N ω))‖ ^ 2 := by
        ext ω; dsimp only [S₂]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow]
      rw [hrew, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (inv_nonneg.mpr hm_pos.le)]
    have hmono := integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hsum_int
      (ae_of_all P fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le (Finset.Ico (N - m) N) fun k ↦ F (z k ω) - F (z N ω)) 2)
    have hmink := (Real.sqrt_le_sqrt hmono).trans
      (sqrt_integral_sq_sum_le (Finset.Ico (N - m) N) fun k _ ↦ (hdiff_lp k).norm)
    have hterm_bd : ∀ k ∈ Finset.Ico (N - m) N,
        Real.sqrt (∫ ω, ‖F (z k ω) - F (z N ω)‖ ^ 2 ∂P) ≤
          (77 / 32 : ℝ) * (a₀ ^ 2 / L) * D +
            (9 / 4 : ℝ) * σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) := fun k hk ↦ by
      have hzk_zN_lp := (memLp_rrsegZ hprob hor a₀ η lam hη_pos hsamp k).sub
        (memLp_rrsegZ hprob hor a₀ η lam hη_pos hsamp N)
      have hzk_int := ((memLp_two_iff_integrable_sq_norm
        hzk_zN_lp.aestronglyMeasurable).mp hzk_zN_lp).const_mul (L ^ 2)
      have hlip_int : ∫ ω, ‖F (z k ω) - F (z N ω)‖ ^ 2 ∂P ≤
          L ^ 2 * ∫ ω, ‖z k ω - z N ω‖ ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hzk_int
          (ae_of_all P fun ω ↦ ?_)
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hprob.norm_sub_le _ _) 2
      have hlip_sq : Real.sqrt (∫ ω, ‖F (z k ω) - F (z N ω)‖ ^ 2 ∂P) ≤
          L * Real.sqrt (∫ ω, ‖z k ω - z N ω‖ ^ 2 ∂P) :=
        (Real.sqrt_le_sqrt hlip_int).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hprob.1.le])
      have hcl := rrsegPower_suffix_clustering hprob hor hγ hγ13 hQ ha₀ ha₀L hsamp hmN hmQ haN
        (Finset.mem_Ico.mp hk).1 (Nat.le_of_lt (Finset.mem_Ico.mp hk).2)
      refine hlip_sq.trans ((mul_le_mul_of_nonneg_left hcl hprob.1.le).trans_eq ?_)
      field_simp [hprob.1.ne']
    rw [hscale_eq]
    calc (m : ℝ)⁻¹ * Real.sqrt _
        ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico (N - m) N,
            Real.sqrt (∫ ω, ‖F (z k ω) - F (z N ω)‖ ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hmink (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _k ∈ Finset.Ico (N - m) N,
            ((77 / 32 : ℝ) * (a₀ ^ 2 / L) * D +
              (9 / 4 : ℝ) * σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (inv_nonneg.mpr hm_pos.le)
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, show N - (N - m) = m by omega, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have htri := sqrt_integral_norm_add_le hS₁_lp hS₂_lp
  have hrew : (fun ω ↦ ‖rrsegAvgOracle Fξ A z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N m -
        F (z N ω)‖ ^ 2) = fun ω ↦ ‖S₁ ω + S₂ ω‖ ^ 2 := funext fun ω ↦ by rw [hdecomp ω]
  change Real.sqrt (∫ ω, ‖rrsegAvgOracle Fξ A z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N m -
      F (z N ω)‖ ^ 2 ∂P) ≤ _
  rw [hrew]; linarith

end OutputAverage

/-! ### 3. Lemma D.11: Residual of the Final Resolvent Point -/

section OutputResidual

/-- **Lemma D.11 (`rr:lem:output-residual`, deterministic form `rr:eq:output-residual`)**:
for any $z, \overline{F} \in H$, with $p := J_{L^{-1} A}(z - L^{-1} F(z))$ and
$\widehat{z} := J_{L^{-1} A}(z - L^{-1} \overline{F})$,
$$\mathcal{R}(\widehat{z}) \le \sqrt{2} L \|z - p\| + \sqrt{2} \|\overline{F} - F(z)\|.$$ -/
theorem residual_rrsegHat_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {A : H → Set H} {L : ℝ} (hL : 0 < L)
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L.toNNReal F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (z Fbar : H) :
    residual F A (MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • Fbar)) ≤
      Real.sqrt 2 * L * ‖z - MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • F z)‖ +
        Real.sqrt 2 * ‖Fbar - F z‖ := by
  have hinvL : 0 < (1 : ℝ) / L := one_div_pos.mpr hL
  set p := MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • F z)
  set zHat := MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • Fbar)
  set hp := L • (z - p) - F z
  set hHat := L • (z - zHat) - Fbar
  have hres_mem : ∀ (u w : H), w = MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • u) →
      L • (z - w) - u ∈ A w := fun u w hw ↦ by
    have h := (hA.eq_resolvent_iff_mem hinvL).mp hw
    have heq : ((1 : ℝ) / L)⁻¹ • (z - (1 / L) • u - w) = L • (z - w) - u := by
      rw [one_div, inv_inv, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      module
    rwa [heq] at h
  have hHat_mem : hHat ∈ A zHat := hres_mem Fbar zHat rfl
  have hlip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    have h := hF_lip.dist_le_mul x y
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at h
  have hFp_le : ‖F p + hp‖ ≤ Real.sqrt 2 * L * ‖z - p‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [show F p + hp = L • (z - p) - (F z - F p) by dsimp only [hp]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hL.le, real_inner_smul_left]
    have hmono : 0 ≤ ⟪z - p, F z - F p⟫_ℝ := by rw [real_inner_comm]; exact hF_mono z p
    have hlip_sq : ‖F z - F p‖ ^ 2 ≤ (L * ‖z - p‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlip z p) 2
    have htarget : (Real.sqrt 2 * L * ‖z - p‖) ^ 2 = 2 * (L * ‖z - p‖) ^ 2 := by
      calc (Real.sqrt 2 * L * ‖z - p‖) ^ 2 = Real.sqrt 2 ^ 2 * (L * ‖z - p‖) ^ 2 := by ring
        _ = 2 * (L * ‖z - p‖) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    rw [htarget]; nlinarith [mul_nonneg hL.le hmono]
  set e := zHat - p
  set δ := Fbar - F z
  have hfirm := hA.isFirmlyNonexpansive_resolvent hinvL (z - (1 / L) • Fbar) (z - (1 / L) • F z)
  have hfirm_sq : ‖e‖ ^ 2 + ‖e + (1 / L) • δ‖ ^ 2 ≤ ((1 / L) * ‖δ‖) ^ 2 := by
    have h1 : z - (1 / L) • Fbar - zHat - (z - (1 / L) • F z - p) = -(e + (1 / L) • δ) := by
      dsimp only [e, δ]; rw [smul_sub]; abel
    have h2 : z - (1 / L) • Fbar - (z - (1 / L) • F z) = -((1 / L) • δ) := by
      dsimp only [δ]; rw [smul_sub]; abel
    change ‖e‖ ^ 2 + ‖z - (1 / L) • Fbar - zHat - (z - (1 / L) • F z - p)‖ ^ 2 ≤
      ‖z - (1 / L) • Fbar - (z - (1 / L) • F z)‖ ^ 2 at hfirm
    rwa [h1, h2, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg hinvL.le] at hfirm
  have hdiff_le : ‖(F zHat + hHat) - (F p + hp)‖ ≤ Real.sqrt 2 * ‖δ‖ := by
    have hsub_id : (F zHat + hHat) - (F p + hp) = (F zHat - F p) - L • (e + (1 / L) • δ) := by
      dsimp only [hHat, hp, e, δ]
      rw [smul_add, smul_smul, mul_one_div_cancel hL.ne', one_smul]; module
    have htri : ‖(F zHat + hHat) - (F p + hp)‖ ≤ L * ‖e‖ + L * ‖e + (1 / L) • δ‖ := by
      rw [hsub_id]
      have h1 := norm_sub_le (F zHat - F p) (L • (e + (1 / L) • δ))
      rw [norm_smul, Real.norm_of_nonneg hL.le] at h1
      linarith [hlip zHat p]
    refine htri.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
    have hL2 := mul_le_mul_of_nonneg_left hfirm_sq (sq_nonneg L)
    have hL_cancel : L ^ 2 * ((1 / L) * ‖δ‖) ^ 2 = ‖δ‖ ^ 2 := by field_simp [hL.ne']
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (L * ‖e‖ - L * ‖e + (1 / L) • δ‖)]
  have hres : residual F A zHat ≤ ‖F zHat + hHat‖ := residual_le_norm_add_of_mem hHat_mem
  have htri_tot : ‖F zHat + hHat‖ ≤ ‖F p + hp‖ + ‖(F zHat + hHat) - (F p + hp)‖ := by
    simpa [add_sub_cancel] using norm_add_le (F p + hp) ((F zHat + hHat) - (F p + hp))
  linarith

/-- **Lemma D.11 (`rr:lem:output-residual`, $L^2$ expectation lift)**:
$$\left(\mathbb{E}[\mathcal{R}(\widehat{z})^2]\right)^{1/2} \le
  \sqrt{2} L \left(\mathbb{E}\|z - p\|^2\right)^{1/2} +
  \sqrt{2} \left(\mathbb{E}\|\overline{F} - F(z)\|^2\right)^{1/2}.$$ -/
theorem sqrt_integral_residual_rrsegHat_sq_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {L : ℝ} (hL : 0 < L)
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L.toNNReal F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {z Fbar : Ω → H}
    (hzp_lp : MemLp (fun ω ↦ z ω - MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • F (z ω)))
      2 P)
    (hδ_lp : MemLp (fun ω ↦ Fbar ω - F (z ω)) 2 P) :
    Real.sqrt (∫ ω, residual F A
        (MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • Fbar ω)) ^ 2 ∂P) ≤
      Real.sqrt 2 * L * Real.sqrt (∫ ω, ‖z ω -
          MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • F (z ω))‖ ^ 2 ∂P) +
        Real.sqrt 2 * Real.sqrt (∫ ω, ‖Fbar ω - F (z ω)‖ ^ 2 ∂P) := by
  let f : Ω → ℝ := fun ω ↦ Real.sqrt 2 * L *
    ‖z ω - MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • F (z ω))‖
  let g : Ω → ℝ := fun ω ↦ Real.sqrt 2 * ‖Fbar ω - F (z ω)‖
  have hf_lp : MemLp f 2 P := hzp_lp.norm.const_mul (Real.sqrt 2 * L)
  have hg_lp : MemLp g 2 P := hδ_lp.norm.const_mul (Real.sqrt 2)
  have hfg_int : Integrable (fun ω ↦ (f ω + g ω) ^ 2) P := by
    have h := hf_lp.add hg_lp
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hmono : ∫ ω, residual F A
        (MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • Fbar ω)) ^ 2 ∂P ≤
      ∫ ω, (f ω + g ω) ^ 2 ∂P :=
    integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hfg_int
      (ae_of_all P fun ω ↦ pow_le_pow_left₀ (residual_nonneg _ _ _)
        (residual_rrsegHat_le hL hF_mono hF_lip hA (z ω) (Fbar ω)) 2)
  refine ((Real.sqrt_le_sqrt hmono).trans (sqrt_integral_sq_add_le hf_lp hg_lp)).trans_eq ?_
  have hf_eq : Real.sqrt (∫ ω, f ω ^ 2 ∂P) = Real.sqrt 2 * L * Real.sqrt (∫ ω, ‖z ω -
      MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • F (z ω))‖ ^ 2 ∂P) := by
    rw [show (fun ω ↦ f ω ^ 2) = fun ω ↦ (Real.sqrt 2 * L) ^ 2 *
        ‖z ω - MonotoneOperator.resolvent A (1 / L) (z ω - (1 / L) • F (z ω))‖ ^ 2 by
      ext ω; dsimp only [f]; ring,
      integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hg_eq : Real.sqrt (∫ ω, g ω ^ 2 ∂P) =
      Real.sqrt 2 * Real.sqrt (∫ ω, ‖Fbar ω - F (z ω)‖ ^ 2 ∂P) := by
    rw [show (fun ω ↦ g ω ^ 2) = fun ω ↦ Real.sqrt 2 ^ 2 * ‖Fbar ω - F (z ω)‖ ^ 2 by
      ext ω; dsimp only [g]; ring,
      integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg 2)]
  rw [hf_eq, hg_eq]

end OutputResidual

/-! ### 4. Theorem 6.1: Main Finite-Horizon RRSEG Convergence Guarantee -/

section MainTheorem

private lemma memLp_sub_fb_of_rrseg {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (N : ℕ) :
    MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
        MonotoneOperator.resolvent A (1 / L)
          (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
            (1 / L) • F (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N))) 2 P := by
  obtain ⟨hξ_meas, hζ_meas, -, -, -⟩ := isRRSEGSampleSeq_iff.mp hsamp
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  let zN : Ω → H := fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N
  have hz_sm : StronglyMeasurable zN :=
    (stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas N).mono
      (ℱ.le (2 * N))
  have hz_lp : MemLp zN 2 P := memLp_rrsegZ hprob hor a₀ η lam hη hsamp N
  have hres_lip := (hprob.2.2.2.2.1.isFirmlyNonexpansive_resolvent
    (one_div_pos.mpr hprob.1)).lipschitzWith_one
  let g : H → H := fun z ↦ z - MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • F z)
  have hg_cont : Continuous g :=
    continuous_id.sub (hres_lip.continuous.comp
      (continuous_id.sub (hprob.continuous_F.const_smul (1 / L))))
  have hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ 3 * ‖x - y‖ := fun x y ↦ by
    dsimp only [g]
    rw [show x - MonotoneOperator.resolvent A (1 / L) (x - (1 / L) • F x) -
        (y - MonotoneOperator.resolvent A (1 / L) (y - (1 / L) • F y)) =
        (x - y) - (MonotoneOperator.resolvent A (1 / L) (x - (1 / L) • F x) -
          MonotoneOperator.resolvent A (1 / L) (y - (1 / L) • F y)) by abel]
    have hres : ‖MonotoneOperator.resolvent A (1 / L) (x - (1 / L) • F x) -
        MonotoneOperator.resolvent A (1 / L) (y - (1 / L) • F y)‖ ≤
        ‖(x - (1 / L) • F x) - (y - (1 / L) • F y)‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        hres_lip.dist_le_mul (x - (1 / L) • F x) (y - (1 / L) • F y)
    have harg : ‖(x - (1 / L) • F x) - (y - (1 / L) • F y)‖ ≤ 2 * ‖x - y‖ := by
      rw [show (x - (1 / L) • F x) - (y - (1 / L) • F y) = (x - y) - (1 / L) • (F x - F y) by
        rw [smul_sub]; abel]
      have htri := norm_sub_le (x - y) ((1 / L) • (F x - F y))
      rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hprob.1).le] at htri
      have hF := mul_le_mul_of_nonneg_left (hprob.norm_sub_le x y) (one_div_pos.mpr hprob.1).le
      rw [show (1 / L) * (L * ‖x - y‖) = ‖x - y‖ by field_simp [hprob.1.ne']] at hF
      linarith
    linarith [norm_sub_le (x - y) (MonotoneOperator.resolvent A (1 / L) (x - (1 / L) • F x) -
      MonotoneOperator.resolvent A (1 / L) (y - (1 / L) • F y))]
  have hsub_lp : MemLp (fun ω ↦ g (zN ω) - g 0) 2 P :=
    hz_lp.of_le_mul (c := 3)
      ((hg_cont.comp_stronglyMeasurable hz_sm).sub stronglyMeasurable_const).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa only [sub_zero] using hg_lip (zN ω) 0)
  change MemLp (fun ω ↦ g (zN ω)) 2 P
  rw [show (fun ω ↦ g (zN ω)) = fun ω ↦ g 0 + (g (zN ω) - g 0) by ext ω; abel]
  exact (memLp_const (g 0)).add hsub_lp

private lemma memLp_rrsegAvgOracle_sub_F {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (a₀ : ℝ) (η lam : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) (N m : ℕ) :
    MemLp (fun ω ↦ rrsegAvgOracle Fξ A z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N m -
        F (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)) 2 P := by
  obtain ⟨hξ_meas, hζ_meas, hξ_law, -, hindep⟩ := isRRSEGSampleSeq_iff.mp hsamp
  let ℱ := prefixFiltration (rrsegInterleave ξ ζ) (measurable_rrsegInterleave hξ_meas hζ_meas)
  let z : ℕ → Ω → H := fun k ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k
  have hF_lp : ∀ k, MemLp (fun ω ↦ F (z k ω)) 2 P := fun k ↦ by
    have hzk_sm : StronglyMeasurable (z k) :=
      (stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη hξ_meas hζ_meas k).mono
        (ℱ.le (2 * k))
    have hsub_sm : StronglyMeasurable (fun ω ↦ F (z k ω) - F 0) :=
      (hprob.continuous_F.comp_stronglyMeasurable hzk_sm).sub stronglyMeasurable_const
    have hsub_lp : MemLp (fun ω ↦ F (z k ω) - F 0) 2 P :=
      (memLp_rrsegZ hprob hor a₀ η lam hη hsamp k).of_le_mul (c := L)
        hsub_sm.aestronglyMeasurable
        (ae_of_all P fun ω ↦ by simpa only [sub_zero] using hprob.norm_sub_le (z k ω) 0)
    rw [show (fun ω ↦ F (z k ω)) = fun ω ↦ F 0 + (F (z k ω) - F 0) by ext ω; abel]
    exact (memLp_const (F 0)).add hsub_lp
  have hFξ_lp : ∀ k, MemLp (fun ω ↦ Fξ (ξ k ω) (z k ω)) 2 P := fun k ↦ by
    have hzk := stronglyMeasurable_rrsegZ hprob.2.2.2.2.1 hor.2.1 z₀ a₀ η lam hη
      hξ_meas hζ_meas k
    have hind : Indep (ℱ (2 * k)) (MeasurableSpace.comap (ξ k) inferInstance) P := by
      simpa only [rrsegInterleave_two_mul] using
        hindep.indep_prefixFiltration (measurable_rrsegInterleave hξ_meas hζ_meas) (2 * k)
    have hδ := memLp_oracleNoise_comp (ℱ.le (2 * k)) hprob.continuous_F hor (hξ_meas k)
      (hξ_law k) hind hzk
    rw [show (fun ω ↦ Fξ (ξ k ω) (z k ω)) =
        fun ω ↦ F (z k ω) + oracleNoise F Fξ (ξ k ω) (z k ω) by
      ext ω; exact oracle_eq_add_oracleNoise F Fξ _ _]
    exact (hF_lp k).add hδ
  have havg_lp : MemLp (fun ω ↦
      rrsegAvgOracle Fξ A z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N m) 2 P := by
    simp_rw [rrsegAvgOracle_apply]
    exact (memLp_finset_sum_local _ fun k _ ↦ hFξ_lp k).const_smul (m : ℝ)⁻¹
  exact havg_lp.sub (hF_lp N)

/-- **Theorem 6.1 (`rr:thm:main`, `rr:eq:rms-main`)**: under Assumptions 2.1 and 2.2, for $N \ge 2$,
$0 < a_0 < L$, $0 < \gamma \le 1/3$, and $1 \le Q_{N,\gamma}(a_0)$, the power-law schedule reaches
$a_N = L$ and the final resolvent output $\widehat{z}_N$ satisfies
$$\left(\mathbb{E}[\mathcal{R}(\widehat{z}_N)^2]\right)^{1/2} \le
  \sqrt{2} L D \left[2\frac{a_0}{L} + \left(\sqrt{2} - 1 + \frac{77}{32}\right)
    \left(\frac{a_0}{L}\right)^2\right] + \frac{\sqrt{2}\sigma}{\sqrt{m}} +
  \sigma\sqrt{\frac{5}{2(2 - 3\gamma)(Q_{N,\gamma}(a_0) + 1)}}
    \left(\log\frac{L}{a_0} + \sqrt{2} + \frac{9}{4}\right).$$ -/
theorem rrseg_main_theorem {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ)
    {N : ℕ} (hN : 2 ≤ N) {γ a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha₀L : a₀ < L) (hγ : 0 < γ) (hγ13 : γ ≤ 1 / 3)
    (hQ : 1 ≤ rrsegQ N γ a₀ L) :
    let Q := rrsegQ N γ a₀ L
    let η := rrsegPowerEta L Q γ a₀
    let lam := rrsegPowerLam L Q γ a₀
    let m := rrsegWindowM Q N
    rrsegPowerA L Q γ a₀ N = L ∧
      Real.sqrt (∫ ω, residual F A
          (rrsegOutput Fξ A z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L N m) ^ 2 ∂P) ≤
        Real.sqrt 2 * L * D *
            (2 * (a₀ / L) + (Real.sqrt 2 - 1 + 77 / 32) * (a₀ / L) ^ 2) +
          Real.sqrt 2 * σ / Real.sqrt (m : ℝ) +
          σ * Real.sqrt (5 / (2 * (2 - 3 * γ) * (Q + 1))) *
            (Real.log (L / a₀) + Real.sqrt 2 + 9 / 4) := by
  intro Q η lam m
  have hQ0 : 0 ≤ Q := by linarith
  have hγ_lt : γ < 3 * (Q + 1) := by linarith
  have hη_pos : ∀ j, 0 < η j := fun j ↦ rrsegPowerEta_pos ha₀ ha₀L.le hQ0 hγ.le hγ_lt j
  have htrav : (3 / γ) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ) :=
    (traversal_eq_of_rrsegQ ha₀ ha₀L hγ).le
  have haN : rrsegPowerA L Q γ a₀ N = L :=
    rrsegPowerA_eq_of_traversal ha₀ ha₀L.le hQ0 hγ hγ_lt htrav
  refine ⟨haN, ?_⟩
  have hfb := rrsegPower_quartic_fb_bound hprob hor hγ hγ13 hQ ha₀ ha₀L hsamp htrav
  have havg := rrsegPower_output_average_bound hprob hor hγ hγ13 hQ ha₀ ha₀L hsamp
    (by omega : 1 ≤ N) haN
  have hres := sqrt_integral_residual_rrsegHat_sq_le hprob.1 hprob.2.2.1 hprob.2.2.2.1
    hprob.2.2.2.2.1
    (memLp_sub_fb_of_rrseg hprob hor a₀ η lam hη_pos hsamp N)
    (memLp_rrsegAvgOracle_sub_F hprob hor a₀ η lam hη_pos hsamp N m)
  have h23 : 2 - 3 * γ ≠ 0 := by linarith
  have hQ1 : Q + 1 ≠ 0 := by linarith
  have hrt2_comb : Real.sqrt 2 * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) =
      Real.sqrt (5 / (2 * (2 - 3 * γ) * (Q + 1))) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; field_simp [h23, hQ1]; ring
  have hstep1 := mul_le_mul_of_nonneg_left hfb (Real.sqrt_nonneg 2)
  have hstep2 := mul_le_mul_of_nonneg_left havg (Real.sqrt_nonneg 2)
  have hdet_alg : Real.sqrt 2 * ((2 * a₀ + (Real.sqrt 2 - 1) * (a₀ ^ 2 / L)) * D) +
      Real.sqrt 2 * ((77 / 32 : ℝ) * (a₀ ^ 2 / L) * D) =
      Real.sqrt 2 * L * D * (2 * (a₀ / L) + (Real.sqrt 2 - 1 + 77 / 32) * (a₀ / L) ^ 2) := by
    field_simp [hprob.1.ne']; ring
  have hnoi_alg : Real.sqrt 2 *
        (σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1))) * (Real.log (L / a₀) + Real.sqrt 2)) +
      Real.sqrt 2 * ((9 / 4 : ℝ) * σ * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1)))) =
      σ * Real.sqrt (5 / (2 * (2 - 3 * γ) * (Q + 1))) *
        (Real.log (L / a₀) + Real.sqrt 2 + 9 / 4) := by
    calc _ = σ * (Real.sqrt 2 * Real.sqrt (5 / (4 * (2 - 3 * γ) * (Q + 1)))) *
          (Real.log (L / a₀) + Real.sqrt 2 + 9 / 4) := by ring
      _ = _ := by rw [hrt2_comb]
  have havg_alg : Real.sqrt 2 * (σ / Real.sqrt (m : ℝ)) = Real.sqrt 2 * σ / Real.sqrt (m : ℝ) := by
    ring
  simp_rw [rrsegOutput_apply]
  linarith [show Real.sqrt 2 * L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
        MonotoneOperator.resolvent A (1 / L) (rrsegZ A Fξ z₀ a₀ η lam
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
          (1 / L) • F (rrsegZ A Fξ z₀ a₀ η lam
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N))‖ ^ 2 ∂P) =
      Real.sqrt 2 * (L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
        MonotoneOperator.resolvent A (1 / L) (rrsegZ A Fξ z₀ a₀ η lam
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N -
          (1 / L) • F (rrsegZ A Fξ z₀ a₀ η lam
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N))‖ ^ 2 ∂P)) by ring]

end MainTheorem

/-! ### 5. Corollary 6.2 and Concrete Equation-Case Last-Iterate Bound -/

section ExplicitCorollary

/-- For $L > 0$ and $N \ge 19$, substituting $\gamma = 1/3$ and $a_0 = 18 L / N$ into `rrsegQ`
yields `rrsegExplicitQ N`. -/
theorem rrsegQ_explicit {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 19 ≤ N) :
    rrsegQ N (1 / 3) (rrsegExplicitA0 L N) L = rrsegExplicitQ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [rrsegQ_apply, rrsegExplicitA0_apply, rrsegExplicitQ_apply]
  rw [show L / (18 * L / (N : ℝ)) = (N : ℝ) / 18 by field_simp [hL.ne', hN_pos.ne']]
  congr 1; ring

/-- Positivity and strict upper bound $0 < a_0 < L$ for `rrsegExplicitA0 L N` when $L > 0$ and
$N \ge 19$. -/
theorem rrsegExplicitA0_bounds {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 19 ≤ N) :
    0 < rrsegExplicitA0 L N ∧ rrsegExplicitA0 L N < L := by
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [rrsegExplicitA0_apply]
  exact ⟨by positivity, (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- For $N \ge 19$, the explicit schedule satisfies $1 < Q_N$. -/
theorem rrsegExplicitQ_gt_one {N : ℕ} (hN : 19 ≤ N) : 1 < rrsegExplicitQ N := by
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log ((N : ℝ) / 18) := Real.log_pos (by linarith)
  rw [rrsegExplicitQ_apply, one_lt_div hlog_pos]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (N : ℝ) / 18)]

/-- **Corollary 6.2 (`rr:cor:explicit`, explicit RMS bound)**: for $N \ge 19$ with $\gamma = 1/3$,
$a_0 = 18 L / N$, $Q_N = (N/18 + 1)/\log(N/18)$, and $m_N = \lfloor \min\{Q_N, N\} \rfloor$,
$$\left(\mathbb{E}[\mathcal{R}(\widehat{z}_N)^2]\right)^{1/2} \le
  \frac{36\sqrt{2} L D}{N} + \frac{324\sqrt{2} L D}{N^2}\left(\sqrt{2} - 1 + \frac{77}{32}\right)
  + \frac{\sqrt{2}\sigma}{\sqrt{m_N}} +
  \sigma\sqrt{\frac{5}{2(Q_N + 1)}}\left(\log\frac{N}{18} + \sqrt{2} + \frac{9}{4}\right).$$ -/
theorem rrseg_explicit_corollary {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ} (hN : 19 ≤ N) :
    let a₀ := rrsegExplicitA0 L N
    let Q := rrsegExplicitQ N
    let m := rrsegExplicitM N
    Real.sqrt (∫ ω, residual F A
        (rrsegOutput Fξ A z₀ a₀ (rrsegPowerEta L Q (1 / 3) a₀)
          (rrsegPowerLam L Q (1 / 3) a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L N m) ^ 2 ∂P) ≤
      36 * Real.sqrt 2 * L * D / (N : ℝ) +
        324 * Real.sqrt 2 * L * D / (N : ℝ) ^ 2 * (Real.sqrt 2 - 1 + 77 / 32) +
        Real.sqrt 2 * σ / Real.sqrt (m : ℝ) +
        σ * Real.sqrt (5 / (2 * (Q + 1))) *
          (Real.log ((N : ℝ) / 18) + Real.sqrt 2 + 9 / 4) := by
  intro a₀ Q m
  have ha₀_bds := rrsegExplicitA0_bounds hprob.1 hN
  have hQ_eq : rrsegQ N (1 / 3) a₀ L = Q := rrsegQ_explicit hprob.1 hN
  have hQ_ge1 : 1 ≤ rrsegQ N (1 / 3) a₀ L := by rw [hQ_eq]; exact (rrsegExplicitQ_gt_one hN).le
  have hmain := (rrseg_main_theorem hprob hor hsamp (by omega : 2 ≤ N) ha₀_bds.1 ha₀_bds.2
    (by norm_num) le_rfl hQ_ge1).2
  rw [hQ_eq] at hmain
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hratio : L / a₀ = (N : ℝ) / 18 := by
    dsimp only [a₀]; rw [rrsegExplicitA0_apply]; field_simp [hprob.1.ne', hN_pos.ne']
  have hratio_inv : a₀ / L = 18 / (N : ℝ) := by
    dsimp only [a₀]; rw [rrsegExplicitA0_apply]; field_simp [hprob.1.ne', hN_pos.ne']
  rw [hratio, hratio_inv, show (2 : ℝ) - 3 * (1 / 3 : ℝ) = 1 by norm_num, mul_one] at hmain
  refine hmain.trans_eq ?_
  dsimp only [m]; rw [rrsegExplicitM_apply]; ring

private lemma one_lt_log_of_ge_19 {N : ℕ} (hN : 19 ≤ N) : (1 : ℝ) < Real.log (N : ℝ) := by
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))

private lemma rrsegExplicitQ_ge {N : ℕ} (hN : 19 ≤ N) :
    (N : ℝ) / (18 * Real.log (N : ℝ)) ≤ rrsegExplicitQ N := by
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_19 hN)
  have hlog18_pos : 0 < Real.log ((N : ℝ) / 18) := Real.log_pos (by linarith)
  have hlog18_le : Real.log ((N : ℝ) / 18) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [rrsegExplicitQ_apply, div_le_div_iff₀ (by positivity) hlog18_pos]; nlinarith

private lemma rrsegExplicitM_ge {N : ℕ} (hN : 19 ≤ N) :
    (N : ℝ) / (36 * Real.log (N : ℝ)) ≤ (rrsegExplicitM N : ℝ) := by
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_gt1 := one_lt_log_of_ge_19 hN
  have hmin_ge : (N : ℝ) / (18 * Real.log (N : ℝ)) ≤ min (rrsegExplicitQ N) (N : ℝ) :=
    le_min (rrsegExplicitQ_ge hN) ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  have hm1 : (1 : ℝ) ≤ (rrsegExplicitM N : ℝ) := by
    exact_mod_cast (rrsegWindowM_bounds (rrsegExplicitQ_gt_one hN).le (by omega : 1 ≤ N)).1
  have hfloor_lt : min (rrsegExplicitQ N) (N : ℝ) < (rrsegExplicitM N : ℝ) + 1 := by
    rw [rrsegExplicitM_apply, rrsegWindowM_apply]; exact Nat.lt_floor_add_one _
  linarith [show (N : ℝ) / (36 * Real.log (N : ℝ)) =
    ((N : ℝ) / (18 * Real.log (N : ℝ))) / 2 by ring]

/-- **Corollary 6.2 (`rr:cor:explicit`, asymptotic squared residual rate)**: there is an explicit
universal constant ($C = 35000$) independent of $H, \Omega, \Xi, F, A, F_\xi, L, D, \sigma, N$
such that for every $N \ge 19$,
$$\mathbb{E}[\mathcal{R}(\widehat{z}_N)^2] \le
  35000 \left(\frac{L^2 D^2}{N^2} + \frac{\sigma^2 (\log N)^3}{N}\right).$$ -/
theorem rrseg_explicit_asymptotic_rate {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ} (hN : 19 ≤ N) :
    let a₀ := rrsegExplicitA0 L N
    let Q := rrsegExplicitQ N
    let m := rrsegExplicitM N
    ∫ ω, residual F A
        (rrsegOutput Fξ A z₀ a₀ (rrsegPowerEta L Q (1 / 3) a₀)
          (rrsegPowerLam L Q (1 / 3) a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L N m) ^ 2 ∂P ≤
      35000 * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 +
        σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by
  intro a₀ Q m
  have hcor := rrseg_explicit_corollary hprob hor hsamp hN
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_gt1 := one_lt_log_of_ge_19 hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlogN_gt1
  have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hL : 0 < L := hprob.1; have hD : 0 < D := hprob.2.1
  have hdet_le : 36 * Real.sqrt 2 * L * D / (N : ℝ) +
      324 * Real.sqrt 2 * L * D / (N : ℝ) ^ 2 * (Real.sqrt 2 - 1 + 77 / 32) ≤
      132 * (L * D / (N : ℝ)) := by
    have ht1 : 36 * Real.sqrt 2 * L * D / (N : ℝ) ≤ 54 * (L * D / (N : ℝ)) := by
      rw [show 36 * Real.sqrt 2 * L * D / (N : ℝ) = (36 * Real.sqrt 2) * (L * D / (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hcoef : 324 * Real.sqrt 2 * (Real.sqrt 2 - 1 + 77 / 32) ≤ 1413 := by
      nlinarith [Real.sqrt_nonneg 2]
    have hN19 : 1413 / (N : ℝ) ≤ 78 := (div_le_iff₀ hN_pos).mpr (by linarith)
    have ht2 : 324 * Real.sqrt 2 * L * D / (N : ℝ) ^ 2 * (Real.sqrt 2 - 1 + 77 / 32) ≤
        78 * (L * D / (N : ℝ)) := by
      calc 324 * Real.sqrt 2 * L * D / (N : ℝ) ^ 2 * (Real.sqrt 2 - 1 + 77 / 32)
          = (324 * Real.sqrt 2 * (Real.sqrt 2 - 1 + 77 / 32)) / (N : ℝ) * (L * D / (N : ℝ)) := by
            ring
        _ ≤ (1413 / (N : ℝ)) * (L * D / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hN_pos.le) (by positivity)
        _ ≤ 78 * (L * D / (N : ℝ)) := mul_le_mul_of_nonneg_right hN19 (by positivity)
    linarith
  have hm_ge := rrsegExplicitM_ge hN
  have hQ1_ge : (N : ℝ) / (18 * Real.log (N : ℝ)) ≤ Q + 1 := by linarith [rrsegExplicitQ_ge hN]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hQ1_pos : 0 < Q + 1 := lt_of_lt_of_le (by positivity) hQ1_ge
  have hlog_le_cube : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 3 := by
    have : 1 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  set T₁ := 132 * (L * D / (N : ℝ))
  set T₂ := Real.sqrt 2 * σ / Real.sqrt (m : ℝ)
  set T₃ := σ * Real.sqrt (5 / (2 * (Q + 1))) * (Real.log ((N : ℝ) / 18) + Real.sqrt 2 + 9 / 4)
  have hT₁_sq : T₁ ^ 2 = 17424 * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2) := by dsimp only [T₁]; ring
  have hT₂_sq : T₂ ^ 2 ≤ 72 * (σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by
    dsimp only [T₂]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm_pos.le]
    have hinv_m : 1 / (m : ℝ) ≤ 36 * Real.log (N : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hN_pos]
      linarith [(div_le_iff₀ (by positivity : 0 < 36 * Real.log (N : ℝ))).mp hm_ge]
    calc 2 * σ ^ 2 / (m : ℝ) = (2 * σ ^ 2) * (1 / (m : ℝ)) := by ring
      _ ≤ (2 * σ ^ 2) * (36 * Real.log (N : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_m (by positivity)
      _ = 72 * (σ ^ 2 * Real.log (N : ℝ) / (N : ℝ)) := by ring
      _ ≤ 72 * (σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by gcongr
  have hT₃_sq : T₃ ^ 2 ≤ 1620 * (σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by
    have hlog18_le : Real.log ((N : ℝ) / 18) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog18_pos : 0 < Real.log ((N : ℝ) / 18) := Real.log_pos (by linarith)
    have hfac_sq : (Real.log ((N : ℝ) / 18) + Real.sqrt 2 + 9 / 4) ^ 2 ≤
        36 * Real.log (N : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg 2])
        (by linarith : Real.log ((N : ℝ) / 18) + Real.sqrt 2 + 9 / 4 ≤ 6 * Real.log (N : ℝ)) 2
      linarith [show (6 * Real.log (N : ℝ)) ^ 2 = 36 * Real.log (N : ℝ) ^ 2 by ring]
    have hinv_Q : 5 / (2 * (Q + 1)) ≤ 45 * Real.log (N : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      have h1 := (div_le_iff₀ (by positivity : 0 < 18 * Real.log (N : ℝ))).mp hQ1_ge
      nlinarith
    dsimp only [T₃]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc σ ^ 2 * (5 / (2 * (Q + 1))) * (Real.log ((N : ℝ) / 18) + Real.sqrt 2 + 9 / 4) ^ 2
        ≤ σ ^ 2 * (45 * Real.log (N : ℝ) / (N : ℝ)) * (36 * Real.log (N : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_Q (sq_nonneg σ)) hfac_sq
            (sq_nonneg _) (by positivity)
      _ = 1620 * (σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by ring
  have hint_nn : 0 ≤ ∫ ω, residual F A
      (rrsegOutput Fξ A z₀ a₀ (rrsegPowerEta L Q (1 / 3) a₀)
        (rrsegPowerLam L Q (1 / 3) a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L N m) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_all : ∫ ω, residual F A
      (rrsegOutput Fξ A z₀ a₀ (rrsegPowerEta L Q (1 / 3) a₀)
        (rrsegPowerLam L Q (1 / 3) a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L N m) ^ 2 ∂P ≤
      (T₁ + (T₂ + T₃)) ^ 2 := by
    rw [← Real.sq_sqrt hint_nn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp only [T₁, T₂, T₃]; linarith) 2
  have hquad : (T₁ + (T₂ + T₃)) ^ 2 ≤ 2 * T₁ ^ 2 + 4 * T₂ ^ 2 + 4 * T₃ ^ 2 := by
    nlinarith [sq_nonneg (T₁ - (T₂ + T₃)), sq_nonneg (T₂ - T₃)]
  have hdet_nn : 0 ≤ L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 := by positivity
  have hnoi_nn : 0 ≤ σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ) := by positivity
  linarith

/-- Concrete equation-case last-iterate bound (`rr:eq:equation-bound`): when $A = 0$
(`MonotoneOperator.ofFun 0`) and $N \ge 19$,
$$\left(\mathbb{E}\|F(z_N)\|^2\right)^{1/2} \le \frac{36 L D}{N} +
  \sigma \sqrt{\frac{5}{4(Q_N + 1)}} \left(\log\frac{N}{18} + 1\right).$$ -/
theorem rrseg_explicit_equation_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun (0 : H → H)) z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ} (hN : 19 ≤ N) :
    let a₀ := rrsegExplicitA0 L N
    let Q := rrsegExplicitQ N
    Real.sqrt (∫ ω, ‖F (rrsegZ (MonotoneOperator.ofFun (0 : H → H)) Fξ z₀ a₀
        (rrsegPowerEta L Q (1 / 3) a₀) (rrsegPowerLam L Q (1 / 3) a₀)
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)‖ ^ 2 ∂P) ≤
      36 * L * D / (N : ℝ) +
        σ * Real.sqrt (5 / (4 * (Q + 1))) * (Real.log ((N : ℝ) / 18) + 1) := by
  intro a₀ Q
  have ha₀_bds := rrsegExplicitA0_bounds hprob.1 hN
  have hQ_eq : rrsegQ N (1 / 3) a₀ L = Q := rrsegQ_explicit hprob.1 hN
  have htrav : (3 / (1 / 3 : ℝ)) * (L / a₀ - 1 + Q * Real.log (L / a₀)) ≤ (N : ℝ) := by
    rw [← hQ_eq]; exact (traversal_eq_of_rrsegQ ha₀_bds.1 ha₀_bds.2 (by norm_num)).le
  have heq := rrsegPower_equation_last_iterate_bound hprob hor (by norm_num) le_rfl
    (rrsegExplicitQ_gt_one hN).le ha₀_bds.1 ha₀_bds.2 hsamp htrav
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hratio : L / a₀ = (N : ℝ) / 18 := by
    dsimp only [a₀]; rw [rrsegExplicitA0_apply]; field_simp [hprob.1.ne', hN_pos.ne']
  rw [hratio, show (2 : ℝ) - 3 * (1 / 3 : ℝ) = 1 by norm_num, mul_one] at heq
  refine heq.trans_eq ?_
  rw [rrsegExplicitA0_apply]; ring

/-- Asymptotic squared last-iterate bound for the equation case $A = 0$ and $N \ge 19$:
$$\mathbb{E}\|F(z_N)\|^2 \le 3000 \left(\frac{L^2 D^2}{N^2} +
  \frac{\sigma^2 (\log N)^3}{N}\right).$$ -/
theorem rrseg_explicit_equation_asymptotic_rate {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    [IsProbabilityMeasure Pξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun (0 : H → H)) z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ) {N : ℕ} (hN : 19 ≤ N) :
    let a₀ := rrsegExplicitA0 L N
    let Q := rrsegExplicitQ N
    ∫ ω, ‖F (rrsegZ (MonotoneOperator.ofFun (0 : H → H)) Fξ z₀ a₀
        (rrsegPowerEta L Q (1 / 3) a₀) (rrsegPowerLam L Q (1 / 3) a₀)
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)‖ ^ 2 ∂P ≤
      3000 * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 + σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by
  intro a₀ Q
  have hbd := rrseg_explicit_equation_bound hprob hor hsamp hN
  have hN_ge : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_gt1 := one_lt_log_of_ge_19 hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlogN_gt1
  have hQ1_ge : (N : ℝ) / (18 * Real.log (N : ℝ)) ≤ Q + 1 := by linarith [rrsegExplicitQ_ge hN]
  have hQ1_pos : 0 < Q + 1 := lt_of_lt_of_le (by positivity) hQ1_ge
  set T₁ := 36 * L * D / (N : ℝ)
  set T₂ := σ * Real.sqrt (5 / (4 * (Q + 1))) * (Real.log ((N : ℝ) / 18) + 1)
  have hint_nn : 0 ≤ ∫ ω, ‖F (rrsegZ (MonotoneOperator.ofFun (0 : H → H)) Fξ z₀ a₀
      (rrsegPowerEta L Q (1 / 3) a₀) (rrsegPowerLam L Q (1 / 3) a₀)
      (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_all : ∫ ω, ‖F (rrsegZ (MonotoneOperator.ofFun (0 : H → H)) Fξ z₀ a₀
      (rrsegPowerEta L Q (1 / 3) a₀) (rrsegPowerLam L Q (1 / 3) a₀)
      (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N)‖ ^ 2 ∂P ≤ (T₁ + T₂) ^ 2 := by
    rw [← Real.sq_sqrt hint_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd 2
  have hT₁_sq : T₁ ^ 2 = 1296 * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2) := by dsimp only [T₁]; ring
  have hT₂_sq : T₂ ^ 2 ≤ 90 * (σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by
    have hlog18_le : Real.log ((N : ℝ) / 18) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog18_pos : 0 < Real.log ((N : ℝ) / 18) := Real.log_pos (by linarith)
    have hfac_sq : (Real.log ((N : ℝ) / 18) + 1) ^ 2 ≤ 4 * Real.log (N : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith)
        (by linarith : Real.log ((N : ℝ) / 18) + 1 ≤ 2 * Real.log (N : ℝ)) 2
      linarith [show (2 * Real.log (N : ℝ)) ^ 2 = 4 * Real.log (N : ℝ) ^ 2 by ring]
    have hinv_Q : 5 / (4 * (Q + 1)) ≤ 45 / 2 * Real.log (N : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      have h1 := (div_le_iff₀ (by positivity : 0 < 18 * Real.log (N : ℝ))).mp hQ1_ge
      nlinarith
    dsimp only [T₂]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc σ ^ 2 * (5 / (4 * (Q + 1))) * (Real.log ((N : ℝ) / 18) + 1) ^ 2
        ≤ σ ^ 2 * (45 / 2 * Real.log (N : ℝ) / (N : ℝ)) * (4 * Real.log (N : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_Q (sq_nonneg σ)) hfac_sq
            (sq_nonneg _) (by positivity)
      _ = 90 * (σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by ring
  have hquad : (T₁ + T₂) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * T₂ ^ 2 := by nlinarith [sq_nonneg (T₁ - T₂)]
  have hdet_nn : 0 ≤ L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 := by positivity
  have hnoi_nn : 0 ≤ σ ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ) := by positivity
  linarith

end ExplicitCorollary

end Papers.arxiv_2609_35631

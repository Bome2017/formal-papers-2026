module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04135.HomogeneousLowerBound

/-!
# Heterogeneous-Trial Aggregate Operator, Perturbation Bounds, and Minimax Lower Bounds

Formalizes Section 5
and Appendix A of Lee and Kennedy
(`arXiv:2610.04135`):

1. **Aggregate trial profile and eigendecomposition** (`maxTrials`, `aggregateInfo`,
   `aggregateBernsteinDurrmeyerOp`, `aggregate_eigendecomposition`): defines the largest trial
   count $T = \max_{1 \le i \le n} t_i$, the degree-specific effective sample size
   $\mathcal{I}_k = \sum_{i=1}^n \lambda_{t_i, k}$ (`\eqref{eq:aggregate_information}`), and the
   aggregate Bernstein–Durrmeyer operator
   $\mathtt{BD}_{\mathbf{t}} = \sum_{i=1}^n \mathtt{BD}_{t_i}$, proving Proposition 2 that
   $\mathtt{BD}_{\mathbf{t}}\phi_k = \mathcal{I}_k\phi_k$.
2. **Admissible constants under trial heterogeneity** (`IsAdmissibleHeteroConstants`,
   `admissibleDegreesHetero`): formalizes Assumption 2 and the
   admissible degree set
   $\mathcal{M}_{\mathbf{t}} = \{m \in \mathbb{N} : m_0 \le m \le \lfloor \rho T \rfloor\}$.
3. **Heterogeneous intermediate-$t$ perturbation and lower bound** (`intBlockHet`,
   `perturbationHetInt`, `heterogeneous_perturbation_bound`, `heterogeneous_operator_bound`,
   `hetStatLowerBoundAmplitude`, `hetStatLowerBoundPlus`, `hetStatLowerBoundMinus`,
   `heterogeneous_statistical_lower_bound`): proves Lemma 8, Lemma 9,
   and Corollary 6.
4. **Heterogeneous small-$t$ and combined minimax lower bounds** (`smallBlockHet`,
   `perturbationHetSmall`, `hetTrialLowerBoundAmplitude`, `hetTrialLowerBoundPlus`,
   `hetTrialLowerBoundMinus`, `heterogeneous_trial_lower_bound`, `heterogeneous_lower_bound`):
   proves Corollary 7 and Theorem 5.

## Main declarations

* `maxTrials`, `maxTrials_def`, `le_maxTrials`, `exists_eq_maxTrials`,
  `aggregateInfo`, `aggregateInfo_def`, `aggregateInfo_nonneg`, `aggregateInfo_zero`,
  `aggregateInfo_antitone`, `aggregateInfo_eq_zero_of_lt`, `aggregateInfo_pos_of_le`,
  `aggregateInfo_const`, `aggregateBernsteinDurrmeyerOp`, `aggregateBernsteinDurrmeyerOp_def`,
  `aggregateBernsteinDurrmeyerOp_const`, `aggregate_eigendecomposition`
* `IsAdmissibleHeteroConstants`, `admissibleDegreesHetero`, `admissibleDegreesHetero_def`,
  `mem_admissibleDegreesHetero_iff`, `nonempty_admissibleDegreesHetero`,
  `one_le_maxTrials_of_admissibleHetero`, `le_maxTrials_of_mem_admissibleDegreesHetero`
* `intBlockHet`, `intBlockHet_def`, `mem_intBlockHet_iff`, `card_intBlockHet`,
  `perturbationHetInt`, `perturbationHetInt_def`, `perturbationHetInt_self`,
  `integral_perturbationHetInt`, `heterogeneous_perturbation_bound`,
  `heterogeneous_operator_bound`, `hetStatLowerBoundAmplitude`, `hetStatLowerBoundAmplitude_def`,
  `hetStatLowerBoundPlus`, `hetStatLowerBoundPlus_def`, `hetStatLowerBoundPlus_apply`,
  `hetStatLowerBoundMinus`, `hetStatLowerBoundMinus_def`, `hetStatLowerBoundMinus_apply`,
  `heterogeneous_statistical_lower_bound`
* `smallBlockHet`, `smallBlockHet_def`, `mem_smallBlockHet_iff`, `card_smallBlockHet`,
  `perturbationHetSmall`, `perturbationHetSmall_def`, `perturbationHetSmall_self`,
  `integral_perturbationHetSmall`, `binomialMixtureOp_perturbationHetSmall`,
  `hetTrialLowerBoundAmplitude`, `hetTrialLowerBoundAmplitude_def`,
  `hetTrialLowerBoundPlus`, `hetTrialLowerBoundPlus_def`, `hetTrialLowerBoundPlus_apply`,
  `hetTrialLowerBoundMinus`, `hetTrialLowerBoundMinus_def`, `hetTrialLowerBoundMinus_apply`,
  `heterogeneous_trial_lower_bound`, `heterogeneous_lower_bound`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{eq:aggregate_information}`,
    `\label{thm:heterogeneous_lower_bound}`: `maxTrials`, `aggregateInfo`,
    `IsAdmissibleHeteroConstants`, `admissibleDegreesHetero`, `heterogeneous_lower_bound`.
  - `\label{sec:trial_heterogeneity_details}`: `aggregateBernsteinDurrmeyerOp`,
    `aggregate_eigendecomposition`, `intBlockHet`, `perturbationHetInt`,
    `heterogeneous_perturbation_bound`, `heterogeneous_operator_bound`,
    `heterogeneous_statistical_lower_bound`, `smallBlockHet`, `perturbationHetSmall`,
    `heterogeneous_trial_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Real Set
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Aggregate Information and Eigendecomposition (Proposition 2) -/

section AggregateOperator

/-- Largest trial count $T = \max_{1 \le i \le n} t_i$ across observations. -/
@[expose] def maxTrials {n : ℕ} (t : Fin n → ℕ) : ℕ :=
  Finset.univ.sup t

/-- Definitional unfolding of `maxTrials`. -/
lemma maxTrials_def {n : ℕ} (t : Fin n → ℕ) : maxTrials t = Finset.univ.sup t := rfl

/-- Each unit's trial count is bounded above by `maxTrials t`. -/
theorem le_maxTrials {n : ℕ} (t : Fin n → ℕ) (i : Fin n) : t i ≤ maxTrials t :=
  Finset.le_sup (Finset.mem_univ i)

/-- When $1 \le n$, some observation attains `maxTrials t`. -/
theorem exists_eq_maxTrials {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℕ) :
    ∃ i : Fin n, t i = maxTrials t := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne t
  exact ⟨i, hi.symm⟩

/-- Degree-specific effective sample size (aggregate information)
$\mathcal{I}_k = \sum_{i=1}^n \lambda_{t_i, k}$ (`\eqref{eq:aggregate_information}`). -/
@[expose] def aggregateInfo {n : ℕ} (t : Fin n → ℕ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, bernsteinDurrmeyerEigenval (t i) k

/-- Definitional unfolding of `aggregateInfo`. -/
lemma aggregateInfo_def {n : ℕ} (t : Fin n → ℕ) (k : ℕ) :
    aggregateInfo t k = ∑ i : Fin n, bernsteinDurrmeyerEigenval (t i) k := rfl

/-- Nonnegativity of `aggregateInfo t k`. -/
theorem aggregateInfo_nonneg {n : ℕ} (t : Fin n → ℕ) (k : ℕ) : 0 ≤ aggregateInfo t k :=
  Finset.sum_nonneg fun i _ ↦ bernsteinDurrmeyerEigenval_nonneg (t i) k

/-- Zero-degree effective sample size $\mathcal{I}_0 = n$. -/
@[simp, grind =]
theorem aggregateInfo_zero {n : ℕ} (t : Fin n → ℕ) : aggregateInfo t 0 = (n : ℝ) := by
  simp [aggregateInfo_def]

/-- Spectral antitonicity: $k \mapsto \mathcal{I}_k$ is nonincreasing on $\mathbb{N}$. -/
theorem aggregateInfo_antitone {n : ℕ} (t : Fin n → ℕ) : Antitone (aggregateInfo t) :=
  fun _ _ hk ↦ Finset.sum_le_sum fun i _ ↦ bernsteinDurrmeyerEigenval_antitone (t i) hk

/-- Vanishing of $\mathcal{I}_k$ above the largest trial count ($T < k$). -/
@[simp, grind =]
theorem aggregateInfo_eq_zero_of_lt {n : ℕ} (t : Fin n → ℕ) {k : ℕ} (hk : maxTrials t < k) :
    aggregateInfo t k = 0 := by
  rw [aggregateInfo_def]
  exact Finset.sum_eq_zero fun i _ ↦
    bernsteinDurrmeyerEigenval_eq_zero_of_lt ((le_maxTrials t i).trans_lt hk)

/-- Strict positivity $0 < \mathcal{I}_k$ whenever $1 \le n$ and $k \le \mathrm{maxTrials}\;t$. -/
theorem aggregateInfo_pos_of_le {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℕ) {k : ℕ}
    (hk : k ≤ maxTrials t) : 0 < aggregateInfo t k := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxTrials hn t
  have hpos : 0 < bernsteinDurrmeyerEigenval (t i₀) k :=
    bernsteinDurrmeyerEigenval_pos (hi₀ ▸ hk)
  rw [aggregateInfo_def]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ ↦ bernsteinDurrmeyerEigenval_nonneg (t i) k)
      (Finset.mem_univ i₀))

/-- Homogeneous specialization $\mathcal{I}_k = n \lambda_{t_0, k}$ when $t_i = t_0$. -/
theorem aggregateInfo_const {n : ℕ} (t₀ k : ℕ) :
    aggregateInfo (fun _ : Fin n ↦ t₀) k =
      (n : ℝ) * bernsteinDurrmeyerEigenval t₀ k := by
  rw [aggregateInfo_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Aggregate Bernstein–Durrmeyer operator
$\mathtt{BD}_{\mathbf{t}} f(q) = \sum_{i=1}^n \mathtt{BD}_{t_i} f(q)$. -/
@[expose] def aggregateBernsteinDurrmeyerOp {n : ℕ} (t : Fin n → ℕ) (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∑ i : Fin n, bernsteinDurrmeyerOp (t i) f q

/-- Definitional unfolding of `aggregateBernsteinDurrmeyerOp`. -/
lemma aggregateBernsteinDurrmeyerOp_def {n : ℕ} (t : Fin n → ℕ) (f : ℝ → ℝ) (q : ℝ) :
    aggregateBernsteinDurrmeyerOp t f q =
      ∑ i : Fin n, bernsteinDurrmeyerOp (t i) f q := rfl

/-- Homogeneous specialization $\mathtt{BD}_{\mathbf{t}} f(q) = n \mathtt{BD}_{t_0} f(q)$ when
$t_i = t_0$. -/
theorem aggregateBernsteinDurrmeyerOp_const {n : ℕ} (t₀ : ℕ) (f : ℝ → ℝ) (q : ℝ) :
    aggregateBernsteinDurrmeyerOp (fun _ : Fin n ↦ t₀) f q =
      (n : ℝ) * bernsteinDurrmeyerOp t₀ f q := by
  rw [aggregateBernsteinDurrmeyerOp_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Proposition 2**: for every degree $k \ge 0$,
$\mathtt{BD}_{\mathbf{t}} \phi_k = \mathcal{I}_k \phi_k$. -/
theorem aggregate_eigendecomposition {n : ℕ} (t : Fin n → ℕ) (k : ℕ) (q : ℝ) :
    aggregateBernsteinDurrmeyerOp t
      (fun x ↦ Polynomial.shiftedLegendreOrthonormal k x) q =
      aggregateInfo t k * Polynomial.shiftedLegendreOrthonormal k q := by
  rw [aggregateBernsteinDurrmeyerOp_def, aggregateInfo_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦
    bernsteinDurrmeyerOp_shiftedLegendreOrthonormal (t i) k q

end AggregateOperator

/-! ### Section 2: Admissible Constants under Trial Heterogeneity (Assumption 2) -/

section AdmissibleHeteroConstants

/-- **Assumption 2**: admissible parameter tuple
`(δ, r, R, W₀, c_blk, C_blk, ρ, m₀, t₀)` for the heterogeneous-trial lower bound, bundling
`IsAdmissibleHomoConstants` together with
$T = \max_{1 \le i \le n} t_i \ge \lceil m_0 / \rho \rceil$. -/
structure IsAdmissibleHeteroConstants {n : ℕ} (t : Fin n → ℕ) (δ : ℝ) (r R W₀ : ℕ)
    (c_blk C_blk ρ : ℝ) (m₀ t₀ : ℕ) : Prop where
  /-- Underlying homogeneous admissible parameter tuple from Assumption 1. -/
  homo : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀
  /-- Largest trial count satisfies $T \ge \lceil m_0 / \rho \rceil$. -/
  hT : Nat.ceil ((m₀ : ℝ) / ρ) ≤ maxTrials t

/-- Admissible polynomial degree set under trial heterogeneity:
$\mathcal{M}_{\mathbf{t}} = \{m \in \mathbb{N} : m_0 \le m \le \lfloor \rho T \rfloor\} =
\mathcal{M}_T$. -/
@[expose] def admissibleDegreesHetero (ρ : ℝ) (m₀ : ℕ) {n : ℕ} (t : Fin n → ℕ) : Finset ℕ :=
  admissibleDegreesHomo ρ m₀ (maxTrials t)

/-- Definitional unfolding of `admissibleDegreesHetero`. -/
lemma admissibleDegreesHetero_def (ρ : ℝ) (m₀ : ℕ) {n : ℕ} (t : Fin n → ℕ) :
    admissibleDegreesHetero ρ m₀ t = admissibleDegreesHomo ρ m₀ (maxTrials t) := rfl

/-- Membership characterization for `admissibleDegreesHetero`. -/
@[simp, grind =]
theorem mem_admissibleDegreesHetero_iff (ρ : ℝ) (m₀ : ℕ) {n : ℕ} (t : Fin n → ℕ) (m : ℕ) :
    m ∈ admissibleDegreesHetero ρ m₀ t ↔ m₀ ≤ m ∧ m ≤ Nat.floor (ρ * (maxTrials t : ℝ)) :=
  mem_admissibleDegreesHomo_iff ρ m₀ (maxTrials t) m

/-- Under Assumption 2, $\mathcal{M}_{\mathbf{t}}$ is nonempty (containing $m_0$). -/
theorem nonempty_admissibleDegreesHetero {n : ℕ} {t : Fin n → ℕ} {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHeteroConstants t δ r R W₀ c_blk C_blk ρ m₀ t₀) :
    (admissibleDegreesHetero ρ m₀ t).Nonempty := by
  refine ⟨m₀, (mem_admissibleDegreesHetero_iff ρ m₀ t m₀).mpr ⟨le_rfl, ?_⟩⟩
  have hceil : (m₀ : ℝ) / ρ ≤ (maxTrials t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h.hT)
  exact Nat.le_floor (((div_le_iff₀ h.homo.hρ.1).mp hceil).trans_eq (mul_comm _ _))

/-- Under Assumption 2, $1 \le \mathrm{maxTrials}\;t$. -/
theorem one_le_maxTrials_of_admissibleHetero {n : ℕ} {t : Fin n → ℕ} {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHeteroConstants t δ r R W₀ c_blk C_blk ρ m₀ t₀) :
    1 ≤ maxTrials t := by
  obtain ⟨m, hm⟩ := nonempty_admissibleDegreesHetero h
  have hm1 : 1 ≤ m := one_le_of_mem_admissibleDegreesHomo h.homo hm
  have hm_le_ρT : (m : ℝ) ≤ ρ * (maxTrials t : ℝ) :=
    cast_le_mul_of_mem_admissibleDegreesHomo h.homo.hρ.1.le hm
  have hT_pos : (0 : ℝ) < (maxTrials t : ℝ) := by
    nlinarith [h.homo.hρ.1, h.homo.hρ.2, (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1)]
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hT_pos)

/-- Every $m \in \mathcal{M}_{\mathbf{t}}$ satisfies $m \le \mathrm{maxTrials}\;t$ under
Assumption 2. -/
theorem le_maxTrials_of_mem_admissibleDegreesHetero {n : ℕ} {t : Fin n → ℕ} {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ m : ℕ}
    (h : IsAdmissibleHeteroConstants t δ r R W₀ c_blk C_blk ρ m₀ t₀)
    (hm : m ∈ admissibleDegreesHetero ρ m₀ t) :
    m ≤ maxTrials t := by
  have hm_le_ρT := cast_le_mul_of_mem_admissibleDegreesHomo h.homo.hρ.1.le hm
  have hle : (m : ℝ) ≤ (maxTrials t : ℝ) :=
    hm_le_ρT.trans (mul_le_of_le_one_left (Nat.cast_nonneg (maxTrials t)) h.homo.hρ.2.le)
  exact_mod_cast hle

end AdmissibleHeteroConstants

/-! ### Section 3: Heterogeneous Intermediate-$t$ Perturbation and Lower Bound -/

section HeterogeneousStatLowerBound

/-- Heterogeneous intermediate-$t$ active index block
$J_{\mathrm{int}}^{\mathrm{het}} = J(m + 2R, m) = \{m + 2R + 1, \dots, 2m + 2R\}$. -/
@[expose] def intBlockHet (R m : ℕ) : Finset ℕ := indexBlock (m + 2 * R) m

/-- Definitional unfolding of `intBlockHet`. -/
lemma intBlockHet_def (R m : ℕ) : intBlockHet R m = indexBlock (m + 2 * R) m := rfl

/-- Membership characterization for `intBlockHet`. -/
@[simp, grind =]
theorem mem_intBlockHet_iff (R m k : ℕ) :
    k ∈ intBlockHet R m ↔ m + 2 * R + 1 ≤ k ∧ k ≤ 2 * m + 2 * R := by
  rw [intBlockHet_def, mem_indexBlock_iff]; omega

/-- Cardinality `(intBlockHet R m).card = m`. -/
@[simp, grind =]
theorem card_intBlockHet (R m : ℕ) : (intBlockHet R m).card = m :=
  card_indexBlock (m + 2 * R) m

/-- Tapered heterogeneous intermediate-$t$ perturbation:
$g_{J_{\mathrm{int}}^{\mathrm{het}}}(q) = w_R(q)
\frac{\sum_{k \in J_{\mathrm{int}}^{\mathrm{het}}} \phi_k(u)\phi_k(q)}
{\sum_{k \in J_{\mathrm{int}}^{\mathrm{het}}} \phi_k(u)^2}$. -/
@[expose] def perturbationHetInt (R m : ℕ) (u q : ℝ) : ℝ :=
  normalizedTaperedLegendreSum (intBlockHet R m) (fun _ ↦ 1)
    (∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) R u q

/-- Definitional unfolding of `perturbationHetInt`. -/
lemma perturbationHetInt_def (R m : ℕ) (u q : ℝ) :
    perturbationHetInt R m u q =
      normalizedTaperedLegendreSum (intBlockHet R m) (fun _ ↦ 1)
        (∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) R u q := rfl

/-- Normalization `perturbationHetInt R m u u = 1` when $u \in (0, 1)$ and the block denominator
is positive. -/
theorem perturbationHetInt_self {R m : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hden : 0 < ∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) :
    perturbationHetInt R m u u = 1 := by
  rw [perturbationHetInt_def, normalizedTaperedLegendreSum_def, taperPoly_self hu0 hu1 R, one_mul,
    show (∑ k ∈ intBlockHet R m,
        (1 : ℝ) * Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k u) =
      ∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 from
      Finset.sum_congr rfl fun k _ ↦ by ring,
    inv_mul_cancel₀ hden.ne']

/-- Zero mean $\int_0^1 g_{J_{\mathrm{int}}^{\mathrm{het}}}(q)\,dq = 0$. -/
theorem integral_perturbationHetInt (R m : ℕ) (u : ℝ) :
    ∫ q in (0 : ℝ)..1, perturbationHetInt R m u q = 0 := by
  let den : ℝ := ∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
  have hrew : perturbationHetInt R m u =
      fun q ↦ ∑ k ∈ intBlockHet R m,
        (den⁻¹ * Polynomial.shiftedLegendreOrthonormal k u) *
          (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q
    rw [perturbationHetInt_def, normalizedTaperedLegendreSum_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [den]; ring
  rw [hrew, intervalIntegral.integral_finsetSum
    (f := fun k q ↦ (den⁻¹ * Polynomial.shiftedLegendreOrthonormal k u) *
      (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q))
    fun k _ ↦ (continuous_const.mul ((continuous_taperPoly R u).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2R : 2 * R < k := by have := ((mem_intBlockHet_iff R m k).mp hk).1; omega
  rw [intervalIntegral.integral_const_mul,
    integral_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero hk2R u, mul_zero]

private lemma exists_perturbationHetInt_iteratedDeriv_bound
    {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ} :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ),
      IsAdmissibleHeteroConstants t δ r R W₀ c_blk C_blk ρ m₀ t₀ →
        ∀ m ∈ admissibleDegreesHetero ρ m₀ t, ∀ u ∈ Set.Icc δ (1 - δ),
          ∀ j ≤ r + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
            |iteratedDeriv j (perturbationHetInt R m u) q| ≤ C * (m : ℝ) ^ j := by
  by_cases h_ok : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ r + 2 ≤ R ∧ 0 < c_blk
  · obtain ⟨hδ, hR, hc_blk⟩ := h_ok
    obtain ⟨C_td, hC_td_pos, hC_td⟩ := exists_tapered_legendre_iteratedDeriv_bound hδ R r hR
    obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound hδ
    let M_scale : ℝ := ((2 + 2 * R : ℕ) : ℝ) ^ (r + 1)
    have hM_scale_pos : 0 < M_scale := pow_pos (Nat.cast_pos.mpr (by omega)) (r + 1)
    refine ⟨C_td * C_φ * M_scale / c_blk, by positivity, fun t ht m hm u hu j hj q hq ↦ ?_⟩
    have hm1 : 1 ≤ m := one_le_of_mem_admissibleDegreesHomo ht.homo hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
    have hW₀_m : W₀ ≤ m := by
      have := le_sub_two_mul_of_mem_admissibleDegreesHomo ht.homo hm; omega
    let den : ℝ := ∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
    have hden_ge : c_blk * (m : ℝ) ≤ den := (ht.homo.hblock u hu (m + 2 * R) m hW₀_m).1
    have hden_pos : 0 < den := lt_of_lt_of_le (mul_pos hc_blk hm_pos) hden_ge
    rw [funext (perturbationHetInt_def R m u)]
    refine (abs_iteratedDeriv_normalizedTaperedLegendreSum_le (intBlockHet R m)
      (fun _ ↦ 1) hden_pos (fun _ _ ↦ zero_le_one) hu hq hj
      (fun k hk ↦ by have := ((mem_intBlockHet_iff R m k).mp hk).1; omega)
      hC_φ hC_td).trans ?_
    have hsum_m :
        (∑ k ∈ intBlockHet R m, (1 : ℝ) * (k : ℝ) ^ j) ≤
          (m : ℝ) * (M_scale * (m : ℝ) ^ j) := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
        (by rw [Finset.sum_const, card_intBlockHet, nsmul_eq_mul])
      have hk_hi := ((mem_intBlockHet_iff R m k).mp hk).2
      have hk_le : (k : ℝ) ≤ ((2 + 2 * R : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast (show k ≤ (2 + 2 * R) * m by nlinarith)
      rw [one_mul]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le j).trans
        ((mul_pow _ _ j).le.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_cast; omega) hj) (pow_nonneg hm_pos.le j)))
    calc C_td * C_φ * (den⁻¹ * ∑ k ∈ intBlockHet R m, (1 : ℝ) * (k : ℝ) ^ j)
        ≤ C_td * C_φ * ((c_blk * (m : ℝ))⁻¹ * ((m : ℝ) * (M_scale * (m : ℝ) ^ j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ (mul_pos hc_blk hm_pos) hden_ge)
            hsum_m (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (inv_nonneg.mpr (mul_pos hc_blk hm_pos).le)) (by positivity)
      _ = C_td * C_φ * M_scale / c_blk * (m : ℝ) ^ j := by
          field_simp [hc_blk.ne', hm_pos.ne']
  · refine ⟨1, zero_lt_one, fun t ht ↦ False.elim ?_⟩
    exact h_ok ⟨ht.homo.hδ, ht.homo.hR, ht.homo.hc_blk⟩

/-- **Lemma 8**: under Assumption 2 with
$r = \lfloor s \rfloor^*$, there exists $C > 0$ such that
$\|g_{J_{\mathrm{int}}^{\mathrm{het}}}\|_{C^s([0, 1])} \le C m^s$ uniformly over $n$,
$\mathbf{t}$, $m \in \mathcal{M}_{\mathbf{t}}$, and $u \in [\delta, 1 - \delta]$. -/
theorem heterogeneous_perturbation_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ} :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ),
      IsAdmissibleHeteroConstants t δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀ →
        ∀ m ∈ admissibleDegreesHetero ρ m₀ t, ∀ u ∈ Set.Icc δ (1 - δ),
          Real.holderNormIcc s (perturbationHetInt R m u) ≤ C * (m : ℝ) ^ s := by
  obtain ⟨C_d, hC_d_pos, hderiv⟩ := exists_perturbationHetInt_iteratedDeriv_bound
    (δ := δ) (r := Real.holderIntPart s) (R := R) (W₀ := W₀)
    (c_blk := c_blk) (C_blk := C_blk) (ρ := ρ) (m₀ := m₀) (t₀ := t₀)
  refine ⟨((Real.holderIntPart s : ℝ) + 3) * C_d, by positivity, fun t ht m hm u hu ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_of_mem_admissibleDegreesHomo ht.homo hm
  rw [funext (perturbationHetInt_def R m u)]
  exact holderNormIcc_le_of_iteratedDeriv_bounds hs hC_d_pos.le hm1
    (contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
    (fun j hj q hq ↦ by
      rw [← funext (perturbationHetInt_def R m u)]; exact hderiv t ht m hm u hu j hj q hq)

private noncomputable def hetTaperedLegendrePoly (R k : ℕ) (u : ℝ) : ℝ[X] :=
  C ((u * (1 - u))⁻¹ ^ R * Real.sqrt (2 * (k : ℝ) + 1)) *
    ((X * (1 - X)) ^ R * (Polynomial.legendre k).comp (2 * X - 1))

private lemma eval_hetTaperedLegendrePoly (R k : ℕ) (u q : ℝ) :
    (hetTaperedLegendrePoly R k u).eval q =
      taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q := by
  simp only [hetTaperedLegendrePoly, taperPoly_def, Polynomial.shiftedLegendreOrthonormal_apply,
    eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, eval_comp, eval_ofNat]
  rw [div_eq_mul_inv]
  calc (u * (1 - u))⁻¹ ^ R * Real.sqrt (2 * (k : ℝ) + 1) *
          ((q * (1 - q)) ^ R * (Polynomial.legendre k).eval (2 * q - 1))
      = ((q * (1 - q)) * (u * (1 - u))⁻¹) ^ R *
          (Real.sqrt (2 * (k : ℝ) + 1) * (Polynomial.legendre k).eval (2 * q - 1)) := by
        rw [show ((q * (1 - q)) * (u * (1 - u))⁻¹) ^ R =
          (q * (1 - q)) ^ R * (u * (1 - u))⁻¹ ^ R by rw [mul_pow]]; ring

private lemma degree_hetTaperedLegendrePoly_le (R k : ℕ) (u : ℝ) :
    (hetTaperedLegendrePoly R k u).degree ≤ ((2 * R + k : ℕ) : WithBot ℕ) := by
  rw [hetTaperedLegendrePoly]
  refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_mul_le _ _)).trans ?_)
  rw [zero_add]
  have hquad : (X * (1 - X) : ℝ[X]).degree ≤ (2 : WithBot ℕ) :=
    (degree_mul_le _ _).trans
      ((add_le_add degree_X_le ((degree_sub_le (1 : ℝ[X]) X).trans
        (max_le (degree_one_le.trans (by norm_num)) degree_X_le))).trans (by norm_num))
  have hpow : ((X * (1 - X) : ℝ[X]) ^ R).degree ≤ ((2 * R : ℕ) : WithBot ℕ) :=
    (degree_pow_le _ R).trans ((nsmul_le_nsmul_right hquad R).trans_eq (by
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm]))
  have hlin : (2 * X - 1 : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le (p := 2) (q := X)).trans
      (by simp)) (by simp))
  have hcomp : ((Polynomial.legendre k).comp (2 * X - 1)).degree ≤ (k : WithBot ℕ) :=
    Polynomial.degree_le_of_natDegree_le ((natDegree_comp_le).trans
      ((Nat.mul_le_mul (Polynomial.natDegree_legendre k).le hlin).trans_eq (mul_one k)))
  exact (add_le_add hpow hcomp).trans_eq (by norm_cast)

private lemma integral_taperPoly_shiftedLegendre_mul_eq_zero_of_lt {R ℓ k : ℕ}
    (hlt : ℓ + 2 * R < k) (u : ℝ) :
    ∫ x in (0 : ℝ)..1,
      (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
        Polynomial.shiftedLegendreOrthonormal ℓ x = 0 := by
  have hdeg : ((2 * R + ℓ : ℕ) : WithBot ℕ) < (k : WithBot ℕ) :=
    Nat.cast_lt.mpr (by omega)
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
    ((degree_hetTaperedLegendrePoly_le R ℓ u).trans_lt hdeg)
  have hfn :
      (fun x ↦ (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
        Polynomial.shiftedLegendreOrthonormal ℓ x) =
      fun x ↦ ∑ j ∈ Finset.range k,
        c j * (Polynomial.shiftedLegendreOrthonormal j x *
          Polynomial.shiftedLegendreOrthonormal k x) := by
    ext x
    have hmul_comm :
        (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
          Polynomial.shiftedLegendreOrthonormal ℓ x =
        (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal ℓ x) *
          Polynomial.shiftedLegendreOrthonormal k x := by ring
    rw [hmul_comm, ← eval_hetTaperedLegendrePoly, hc x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn, intervalIntegral.integral_finsetSum
    (f := fun j x ↦ c j * (Polynomial.shiftedLegendreOrthonormal j x *
      Polynomial.shiftedLegendreOrthonormal k x))
    fun j _ ↦ (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal j).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hj).ne), mul_zero]

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_mul_aggregateBernsteinDurrmeyerOp_legendreSum
    {n : ℕ} (t : Fin n → ℕ) (M : ℕ) (c : ℕ → ℝ) :
    (∫ q in (0 : ℝ)..1,
      (∑ ℓ ∈ Finset.range (M + 1), c ℓ * Polynomial.shiftedLegendreOrthonormal ℓ q) *
        aggregateBernsteinDurrmeyerOp t
          (fun x ↦ ∑ ℓ ∈ Finset.range (M + 1), c ℓ * Polynomial.shiftedLegendreOrthonormal ℓ x)
          q) =
      ∑ ℓ ∈ Finset.range (M + 1), aggregateInfo t ℓ * (c ℓ) ^ 2 := by
  let g : ℝ → ℝ := fun q ↦
    ∑ ℓ ∈ Finset.range (M + 1), c ℓ * Polynomial.shiftedLegendreOrthonormal ℓ q
  have hg_cont : Continuous g :=
    continuous_finset_sum_real _ _ fun ℓ _ ↦
      continuous_const.mul (Polynomial.continuous_shiftedLegendreOrthonormal ℓ)
  have hrew :
      (fun q ↦ g q * aggregateBernsteinDurrmeyerOp t g q) =
      fun q ↦ ∑ i : Fin n, g q * bernsteinDurrmeyerOp (t i) g q := by
    ext q; rw [aggregateBernsteinDurrmeyerOp_def, Finset.mul_sum]
  rw [hrew, intervalIntegral.integral_finsetSum
    (f := fun i q ↦ g q * bernsteinDurrmeyerOp (t i) g q)
    fun i _ ↦
      (hg_cont.mul (continuous_bernsteinDurrmeyerOp (t i) g)).intervalIntegrable 0 1]
  dsimp only [g]
  simp_rw [integral_mul_bernsteinDurrmeyerOp_legendreSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [aggregateInfo_def, Finset.sum_mul]

/-- **Lemma 9**: under Assumption 2, there exists
$C > 0$ such that
$\langle g_{J_{\mathrm{int}}^{\mathrm{het}}}, \mathtt{BD}_{\mathbf{t}}
g_{J_{\mathrm{int}}^{\mathrm{het}}} \rangle_{L^2([0, 1])} \le C (\mathcal{I}_m / m)$
uniformly over $n$, $\mathbf{t}$, $m \in \mathcal{M}_{\mathbf{t}}$, and
$u \in [\delta, 1 - \delta]$. -/
theorem heterogeneous_operator_bound
    {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ} :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ),
      IsAdmissibleHeteroConstants t δ r R W₀ c_blk C_blk ρ m₀ t₀ →
        ∀ m ∈ admissibleDegreesHetero ρ m₀ t, ∀ u ∈ Set.Icc δ (1 - δ),
          (∫ q in (0 : ℝ)..1,
            perturbationHetInt R m u q *
              aggregateBernsteinDurrmeyerOp t (perturbationHetInt R m u) q) ≤
            C * (aggregateInfo t m / (m : ℝ)) := by
  by_cases h_ok : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < c_blk
  · obtain ⟨hδ, hc_blk⟩ := h_ok
    have hδ1 : 0 < 1 - δ := by linarith [hδ.2]
    let M_w : ℝ := (4 * δ * (1 - δ))⁻¹ ^ R
    have hM_w_pos : 0 < M_w :=
      pow_pos (inv_pos.mpr (mul_pos (mul_pos (by norm_num) hδ.1) hδ1)) R
    refine ⟨M_w ^ 2 / c_blk, by positivity, fun t ht m hm u hu ↦ ?_⟩
    have hm1 : 1 ≤ m := one_le_of_mem_admissibleDegreesHomo ht.homo hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
    have hW₀_m : W₀ ≤ m := by
      have := le_sub_two_mul_of_mem_admissibleDegreesHomo ht.homo hm; omega
    let den : ℝ := ∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
    have hden_ge : c_blk * (m : ℝ) ≤ den := (ht.homo.hblock u hu (m + 2 * R) m hW₀_m).1
    have hden_pos : 0 < den := lt_of_lt_of_le (mul_pos hc_blk hm_pos) hden_ge
    let f_unnorm : ℝ → ℝ := fun q ↦
      ∑ k ∈ intBlockHet R m,
        Polynomial.shiftedLegendreOrthonormal k u * Polynomial.shiftedLegendreOrthonormal k q
    let g_unnorm : ℝ → ℝ := fun q ↦ taperPoly R u q * f_unnorm q
    have hg_scale : perturbationHetInt R m u = den⁻¹ • g_unnorm := by
      ext q
      rw [perturbationHetInt_def, normalizedTaperedLegendreSum_def, Pi.smul_apply, smul_eq_mul]
      simp only [one_mul, g_unnorm, f_unnorm, den]
    have hquad_scale :
        (∫ q in (0 : ℝ)..1,
          perturbationHetInt R m u q *
            aggregateBernsteinDurrmeyerOp t (perturbationHetInt R m u) q) =
          den⁻¹ ^ 2 *
            ∫ q in (0 : ℝ)..1, g_unnorm q * aggregateBernsteinDurrmeyerOp t g_unnorm q := by
      rw [hg_scale, show (fun q ↦ (den⁻¹ • g_unnorm) q *
          aggregateBernsteinDurrmeyerOp t (den⁻¹ • g_unnorm) q) =
        fun q ↦ den⁻¹ ^ 2 * (g_unnorm q * aggregateBernsteinDurrmeyerOp t g_unnorm q) by
          ext q
          rw [Pi.smul_apply, smul_eq_mul, aggregateBernsteinDurrmeyerOp_def,
            aggregateBernsteinDurrmeyerOp_def]
          simp_rw [bernsteinDurrmeyerOp_smul]
          rw [← Finset.mul_sum]; ring,
        intervalIntegral.integral_const_mul]
    let M : ℕ := 2 * m + 4 * R
    let G_poly : ℝ[X] := ∑ k ∈ intBlockHet R m,
      C (Polynomial.shiftedLegendreOrthonormal k u) * hetTaperedLegendrePoly R k u
    have hG_eval : ∀ q : ℝ, G_poly.eval q = g_unnorm q := fun q ↦ by
      dsimp only [G_poly, g_unnorm, f_unnorm]
      rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_mul, eval_C, eval_hetTaperedLegendrePoly]; ring
    have hG_deg : G_poly.degree < ((M + 1 : ℕ) : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
      intro k hk
      have hk_hi : k ≤ 2 * m + 2 * R := ((mem_intBlockHet_iff R m k).mp hk).2
      calc (C (Polynomial.shiftedLegendreOrthonormal k u) * hetTaperedLegendrePoly R k u).degree
          ≤ (C (Polynomial.shiftedLegendreOrthonormal k u)).degree +
              (hetTaperedLegendrePoly R k u).degree := degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + ((2 * R + k : ℕ) : WithBot ℕ) :=
              add_le_add degree_C_le (degree_hetTaperedLegendrePoly_le R k u)
        _ < ((M + 1 : ℕ) : WithBot ℕ) := by
              rw [zero_add]; exact Nat.cast_lt.mpr (by dsimp only [M]; omega)
    let c_coeff : ℕ → ℝ := fun ℓ ↦ Polynomial.legendreCoeff g_unnorm ℓ
    have hg_exp : g_unnorm = fun q ↦
        ∑ ℓ ∈ Finset.range (M + 1), c_coeff ℓ * Polynomial.shiftedLegendreOrthonormal ℓ q := by
      ext q
      have hproj := Polynomial.legendreProj_eval_eq_of_degree_lt hG_deg q
      simp_rw [hG_eval] at hproj
      rw [← hproj, Polynomial.legendreProj_apply]
    have hc_zero_le : ∀ ℓ ≤ m, c_coeff ℓ = 0 := fun ℓ hℓm ↦ by
      dsimp only [c_coeff, g_unnorm, f_unnorm]
      rw [Polynomial.legendreCoeff_def]
      have hrew :
          (fun x ↦ (taperPoly R u x * ∑ k ∈ intBlockHet R m,
            Polynomial.shiftedLegendreOrthonormal k u * Polynomial.shiftedLegendreOrthonormal k x) *
            Polynomial.shiftedLegendreOrthonormal ℓ x) =
          fun x ↦ ∑ k ∈ intBlockHet R m,
            Polynomial.shiftedLegendreOrthonormal k u *
              ((taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
                Polynomial.shiftedLegendreOrthonormal ℓ x) := by
        ext x; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum
        (f := fun k x ↦ Polynomial.shiftedLegendreOrthonormal k u *
          ((taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
            Polynomial.shiftedLegendreOrthonormal ℓ x))
        fun k _ ↦
          (continuous_const.mul (((continuous_taperPoly R u).mul
            (Polynomial.continuous_shiftedLegendreOrthonormal k)).mul
            (Polynomial.continuous_shiftedLegendreOrthonormal ℓ))).intervalIntegrable 0 1]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lo : m + 2 * R + 1 ≤ k := ((mem_intBlockHet_iff R m k).mp hk).1
      rw [intervalIntegral.integral_const_mul,
        integral_taperPoly_shiftedLegendre_mul_eq_zero_of_lt (by omega : ℓ + 2 * R < k) u,
        mul_zero]
    have hf_cont : Continuous f_unnorm :=
      continuous_finset_sum_real _ _ fun k _ ↦
        continuous_const.mul (Polynomial.continuous_shiftedLegendreOrthonormal k)
    have hg_cont : Continuous g_unnorm := (continuous_taperPoly R u).mul hf_cont
    have hf_l2 : (∫ q in (0 : ℝ)..1, (f_unnorm q) ^ 2) = den := by
      have hsq :
          (fun q ↦ (f_unnorm q) ^ 2) =
          fun q ↦ ∑ j ∈ intBlockHet R m, ∑ k ∈ intBlockHet R m,
            (Polynomial.shiftedLegendreOrthonormal j u *
              Polynomial.shiftedLegendreOrthonormal k u) *
              (Polynomial.shiftedLegendreOrthonormal j q *
                Polynomial.shiftedLegendreOrthonormal k q) := by
        ext q; dsimp only [f_unnorm]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsq, intervalIntegral.integral_finsetSum
        (f := fun j q ↦ ∑ k ∈ intBlockHet R m,
          (Polynomial.shiftedLegendreOrthonormal j u * Polynomial.shiftedLegendreOrthonormal k u) *
            (Polynomial.shiftedLegendreOrthonormal j q *
              Polynomial.shiftedLegendreOrthonormal k q))
        fun j _ ↦
          (continuous_finset_sum_real _ _ fun k _ ↦ continuous_const.mul
            ((Polynomial.continuous_shiftedLegendreOrthonormal j).mul
              (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun k q ↦
          (Polynomial.shiftedLegendreOrthonormal j u * Polynomial.shiftedLegendreOrthonormal k u) *
            (Polynomial.shiftedLegendreOrthonormal j q *
              Polynomial.shiftedLegendreOrthonormal k q))
        fun k _ ↦
          (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal j).mul
            (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
      have horth : ∀ k ∈ intBlockHet R m,
          (∫ q in (0 : ℝ)..1,
            (Polynomial.shiftedLegendreOrthonormal j u *
              Polynomial.shiftedLegendreOrthonormal k u) *
              (Polynomial.shiftedLegendreOrthonormal j q *
                Polynomial.shiftedLegendreOrthonormal k q)) =
            if j = k then (Polynomial.shiftedLegendreOrthonormal j u) ^ 2 else 0 := fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul]
        split_ifs with hjk
        · subst hjk; ring
        · simp
      rw [Finset.sum_congr rfl horth]
      simp [hj]
    have hg_l2 : (∫ q in (0 : ℝ)..1, (g_unnorm q) ^ 2) ≤ M_w ^ 2 * den := by
      have hint_le : (∫ q in (0 : ℝ)..1, (g_unnorm q) ^ 2) ≤
          ∫ q in (0 : ℝ)..1, M_w ^ 2 * (f_unnorm q) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hg_cont.pow 2).intervalIntegrable 0 1)
          ((continuous_const.mul (hf_cont.pow 2)).intervalIntegrable 0 1) fun q hq ↦ ?_
        have hw_nn :=
          taperPoly_nonneg ⟨(lt_of_lt_of_le hδ.1 hu.1).le, by linarith [hδ.1, hu.2]⟩ hq R
        have hw_le : taperPoly R u q ≤ M_w := by
          simpa only [M_w] using taperPoly_le_of_mem_Icc hδ hu hq R
        dsimp only [g_unnorm]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw_nn hw_le 2) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul, hf_l2] at hint_le
      exact hint_le
    have hquad_g :
        (∫ q in (0 : ℝ)..1, g_unnorm q * aggregateBernsteinDurrmeyerOp t g_unnorm q) ≤
          aggregateInfo t m * (M_w ^ 2 * den) := by
      rw [hg_exp, integral_mul_aggregateBernsteinDurrmeyerOp_legendreSum]
      calc (∑ ℓ ∈ Finset.range (M + 1), aggregateInfo t ℓ * (c_coeff ℓ) ^ 2)
          ≤ ∑ ℓ ∈ Finset.range (M + 1), aggregateInfo t m * (c_coeff ℓ) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            rcases le_or_gt ℓ m with hℓm | hmℓ
            · simp [hc_zero_le ℓ hℓm]
            · exact mul_le_mul_of_nonneg_right (aggregateInfo_antitone t hmℓ.le) (sq_nonneg _)
        _ = aggregateInfo t m * ∑ ℓ ∈ Finset.range (M + 1), (c_coeff ℓ) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ aggregateInfo t m * (∫ q in (0 : ℝ)..1, (g_unnorm q) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Polynomial.sum_legendreCoeff_sq_le_integral_sq
                (hg_cont.intervalIntegrable 0 1) ((hg_cont.pow 2).intervalIntegrable 0 1) (M + 1))
              (aggregateInfo_nonneg t m)
        _ ≤ aggregateInfo t m * (M_w ^ 2 * den) :=
            mul_le_mul_of_nonneg_left hg_l2 (aggregateInfo_nonneg t m)
    calc (∫ q in (0 : ℝ)..1,
            perturbationHetInt R m u q *
              aggregateBernsteinDurrmeyerOp t (perturbationHetInt R m u) q)
        ≤ den⁻¹ ^ 2 * (aggregateInfo t m * (M_w ^ 2 * den)) := by
          rw [hquad_scale]; exact mul_le_mul_of_nonneg_left hquad_g (sq_nonneg _)
      _ = M_w ^ 2 * aggregateInfo t m * den⁻¹ := by field_simp [hden_pos.ne']
      _ ≤ M_w ^ 2 * aggregateInfo t m * (c_blk * (m : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hc_blk hm_pos) hden_ge)
            (mul_nonneg (sq_nonneg _) (aggregateInfo_nonneg t m))
      _ = (M_w ^ 2 / c_blk) * (aggregateInfo t m / (m : ℝ)) := by
          field_simp [hc_blk.ne', hm_pos.ne']
  · refine ⟨1, zero_lt_one, fun t ht ↦ False.elim ?_⟩
    exact h_ok ⟨ht.homo.hδ, ht.homo.hc_blk⟩

/-- Heterogeneous intermediate-$t$ perturbation amplitude
$\Delta_m^{\mathrm{het}} = c \min\{m^{-s}, \sqrt{m / \mathcal{I}_m}\}$. -/
@[expose] def hetStatLowerBoundAmplitude {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (m : ℕ) : ℝ :=
  c * min ((m : ℝ) ^ (-s)) (Real.sqrt ((m : ℝ) / aggregateInfo t m))

/-- Definitional unfolding of `hetStatLowerBoundAmplitude`. -/
lemma hetStatLowerBoundAmplitude_def {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (m : ℕ) :
    hetStatLowerBoundAmplitude t c s m =
      c * min ((m : ℝ) ^ (-s)) (Real.sqrt ((m : ℝ) / aggregateInfo t m)) := rfl

/-- Upper hypothesis density $p_{+, \Delta_m^{\mathrm{het}}}(q) =
1 + \Delta_m^{\mathrm{het}} g_{J_{\mathrm{int}}^{\mathrm{het}}}(q)$. -/
@[expose] def hetStatLowerBoundPlus {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R m : ℕ)
    (u q : ℝ) : ℝ :=
  1 + hetStatLowerBoundAmplitude t c s m * perturbationHetInt R m u q

/-- Definitional unfolding of `hetStatLowerBoundPlus`. -/
lemma hetStatLowerBoundPlus_def {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R m : ℕ) (u : ℝ) :
    hetStatLowerBoundPlus t c s R m u =
      fun q ↦ 1 + hetStatLowerBoundAmplitude t c s m * perturbationHetInt R m u q := rfl

/-- Pointwise evaluation of `hetStatLowerBoundPlus`. -/
@[simp, grind =]
theorem hetStatLowerBoundPlus_apply {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R m : ℕ) (u q : ℝ) :
    hetStatLowerBoundPlus t c s R m u q =
      1 + hetStatLowerBoundAmplitude t c s m * perturbationHetInt R m u q := rfl

/-- Lower hypothesis density $p_{-, \Delta_m^{\mathrm{het}}}(q) =
1 - \Delta_m^{\mathrm{het}} g_{J_{\mathrm{int}}^{\mathrm{het}}}(q)$. -/
@[expose] def hetStatLowerBoundMinus {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R m : ℕ)
    (u q : ℝ) : ℝ :=
  1 - hetStatLowerBoundAmplitude t c s m * perturbationHetInt R m u q

/-- Definitional unfolding of `hetStatLowerBoundMinus`. -/
lemma hetStatLowerBoundMinus_def {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R m : ℕ) (u : ℝ) :
    hetStatLowerBoundMinus t c s R m u =
      fun q ↦ 1 - hetStatLowerBoundAmplitude t c s m * perturbationHetInt R m u q := rfl

/-- Pointwise evaluation of `hetStatLowerBoundMinus`. -/
@[simp, grind =]
theorem hetStatLowerBoundMinus_apply {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R m : ℕ) (u q : ℝ) :
    hetStatLowerBoundMinus t c s R m u q =
      1 - hetStatLowerBoundAmplitude t c s m * perturbationHetInt R m u q := rfl

/-- **Corollary 6**: intermediate-$t$
minimax lower bound under trial heterogeneity: for $1 \le n$, Assumption 2,
$u \in [\delta, 1 - \delta]$, $L, p_{\max} > 1$, and $m \in \mathcal{M}_{\mathbf{t}}$,
$c_{\mathrm{lb}} \min\{m^{-s}, \sqrt{m / \mathcal{I}_m}\} \le \mathcal{R}_{n, \mathbf{t}}$. -/
theorem heterogeneous_statistical_lower_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ c_lb > 0, ∀ {n : ℕ} (t : Fin n → ℕ), 1 ≤ n →
      IsAdmissibleHeteroConstants t δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀ →
        ∀ m ∈ admissibleDegreesHetero ρ m₀ t,
          c_lb * min ((m : ℝ) ^ (-s)) (Real.sqrt ((m : ℝ) / aggregateInfo t m)) ≤
            minimaxRiskHet n t s L pMax u := by
  obtain ⟨C_d, hC_d_pos, hderiv⟩ := exists_perturbationHetInt_iteratedDeriv_bound
    (δ := δ) (r := Real.holderIntPart s) (R := R) (W₀ := W₀)
    (c_blk := c_blk) (C_blk := C_blk) (ρ := ρ) (m₀ := m₀) (t₀ := t₀)
  obtain ⟨C_H, hC_H_pos, hholder⟩ := heterogeneous_perturbation_bound hs
    (δ := δ) (R := R) (W₀ := W₀) (c_blk := c_blk) (C_blk := C_blk) (ρ := ρ) (m₀ := m₀) (t₀ := t₀)
  obtain ⟨C_op, _, hop⟩ := heterogeneous_operator_bound
    (δ := δ) (r := Real.holderIntPart s) (R := R) (W₀ := W₀)
    (c_blk := c_blk) (C_blk := C_blk) (ρ := ρ) (m₀ := m₀) (t₀ := t₀)
  have hmargin : 0 < min (L - 1) (pMax - 1) := lt_min (sub_pos.mpr hL) (sub_pos.mpr hpMax)
  let c : ℝ := min ((min (L - 1) (pMax - 1)) / C_H) ((1 / 2) / C_H)
  have hc_pos : 0 < c := lt_min (div_pos hmargin hC_H_pos) (div_pos (by norm_num) hC_H_pos)
  let α₀ : ℝ := 8 * C_op * c ^ 2
  let c_lb : ℝ := (1 / 4 : ℝ) * c * Real.exp (-α₀)
  refine ⟨c_lb, by positivity, fun {n} t hn ht m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := one_le_of_mem_admissibleDegreesHomo ht.homo hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hu0 : 0 < u := lt_of_lt_of_le ht.homo.hδ.1 hu.1
  have hu1 : u < 1 := by linarith [ht.homo.hδ.1, hu.2]
  have hW₀_m : W₀ ≤ m := by
    have := le_sub_two_mul_of_mem_admissibleDegreesHomo ht.homo hm; omega
  have hden_pos :
      0 < ∑ k ∈ intBlockHet R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
    lt_of_lt_of_le (mul_pos ht.homo.hc_blk hm_pos) (ht.homo.hblock u hu (m + 2 * R) m hW₀_m).1
  have hI_pos : 0 < aggregateInfo t m :=
    aggregateInfo_pos_of_le hn t (le_maxTrials_of_mem_admissibleDegreesHetero ht hm)
  let g : ℝ → ℝ := perturbationHetInt R m u
  let Δ : ℝ := hetStatLowerBoundAmplitude t c s m
  have hΔ_nn : 0 ≤ Δ :=
    mul_nonneg hc_pos.le (le_min (Real.rpow_nonneg hm_pos.le _) (Real.sqrt_nonneg _))
  obtain ⟨hg_cd, hpPlus_mem, hpMinus_mem, hpMinus_ge, hsep⟩ :=
    symmetric_perturbation_two_hypotheses hs hL hpMax hC_d_pos hC_H_pos hm_pos hm1_r hΔ_nn
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le)
      (by
        rw [funext (perturbationHetInt_def R m u)]
        exact contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
      (hderiv t ht m hm u hu) (hholder t ht m hm u hu)
      (integral_perturbationHetInt R m u)
      (perturbationHetInt_self hu0 hu1 hden_pos)
  have hterm_nn : ∀ i : Fin n,
      0 ≤ (4 * Δ ^ 2 / (1 / 2)) *
        ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp (t i) g q := fun i ↦ by
    have hquad_nn : 0 ≤ ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp (t i) g q := by
      rw [integral_mul_bernsteinDurrmeyerOp (t i) g
        (hg_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (s := Finset.range (t i + 1)) fun x _ ↦ mul_self_nonneg _)
    exact mul_nonneg (by positivity) hquad_nn
  have hΔ_sq : Δ ^ 2 ≤ c ^ 2 * ((m : ℝ) / aggregateInfo t m) :=
    (pow_le_pow_left₀ hΔ_nn (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le) 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hm_pos.le hI_pos.le)])
  have h4Δ : 4 * Δ ^ 2 / (1 / 2) ≤ 8 * c ^ 2 * ((m : ℝ) / aggregateInfo t m) := by linarith
  have hagg_nn : 0 ≤ ∫ q in (0 : ℝ)..1, g q * aggregateBernsteinDurrmeyerOp t g q := by
    have hrew :
        (fun q ↦ g q * aggregateBernsteinDurrmeyerOp t g q) =
        fun q ↦ ∑ i : Fin n, g q * bernsteinDurrmeyerOp (t i) g q := by
      ext q; rw [aggregateBernsteinDurrmeyerOp_def, Finset.mul_sum]
    rw [hrew, intervalIntegral.integral_finsetSum
      (f := fun i q ↦ g q * bernsteinDurrmeyerOp (t i) g q)
      fun i _ ↦
        (hg_cd.continuousOn.mul
          (continuous_bernsteinDurrmeyerOp (t i) g).continuousOn)
          |>.intervalIntegrable_of_Icc zero_le_one]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [integral_mul_bernsteinDurrmeyerOp (t i) g
        (hg_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (s := Finset.range (t i + 1)) fun x _ ↦ mul_self_nonneg _)
  have hsum_real_le :
      (∑ i : Fin n, (4 * Δ ^ 2 / (1 / 2)) *
        ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp (t i) g q) ≤ α₀ := by
    have hrew :
        (fun q ↦ g q * aggregateBernsteinDurrmeyerOp t g q) =
        fun q ↦ ∑ i : Fin n, g q * bernsteinDurrmeyerOp (t i) g q := by
      ext q; rw [aggregateBernsteinDurrmeyerOp_def, Finset.mul_sum]
    rw [← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum
        (f := fun i q ↦ g q * bernsteinDurrmeyerOp (t i) g q)
        fun i _ ↦
          (hg_cd.continuousOn.mul
            (continuous_bernsteinDurrmeyerOp (t i) g).continuousOn)
            |>.intervalIntegrable_of_Icc zero_le_one,
      ← hrew]
    calc (4 * Δ ^ 2 / (1 / 2)) *
            (∫ q in (0 : ℝ)..1, g q * aggregateBernsteinDurrmeyerOp t g q)
        ≤ (8 * c ^ 2 * ((m : ℝ) / aggregateInfo t m)) *
            (C_op * (aggregateInfo t m / (m : ℝ))) :=
          mul_le_mul h4Δ (hop t ht m hm u hu) hagg_nn (by positivity)
      _ = α₀ := by
          dsimp only [α₀]; field_simp [hm_pos.ne', hI_pos.ne']
  have hchi_sum :
      ∑ i : Fin n,
        InformationTheory.chiSqDiv
          (binomialMixtureMeasure (t i) (hetStatLowerBoundPlus t c s R m u))
          (binomialMixtureMeasure (t i) (hetStatLowerBoundMinus t c s R m u)) ≤
        ENNReal.ofReal α₀ := by
    calc ∑ i : Fin n,
          InformationTheory.chiSqDiv
            (binomialMixtureMeasure (t i) (hetStatLowerBoundPlus t c s R m u))
            (binomialMixtureMeasure (t i) (hetStatLowerBoundMinus t c s R m u))
        ≤ ∑ i : Fin n, ENNReal.ofReal ((4 * Δ ^ 2 / (1 / 2)) *
            ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp (t i) g q) :=
          Finset.sum_le_sum fun i _ ↦
            chiSqDiv_binomialMixtureMeasure_le (t i) hpPlus_mem hpMinus_mem
              (fun _ _ ↦ ⟨rfl, rfl⟩) (by norm_num : (0 : ℝ) < 1 / 2) hpMinus_ge hg_cd.continuousOn
      _ = ENNReal.ofReal (∑ i : Fin n, (4 * Δ ^ 2 / (1 / 2)) *
            ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp (t i) g q) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nn i).symm
      _ ≤ ENNReal.ofReal α₀ := ENNReal.ofReal_le_ofReal hsum_real_le
  calc c_lb * min ((m : ℝ) ^ (-s)) (Real.sqrt ((m : ℝ) / aggregateInfo t m))
      = (1 / 4 : ℝ) * Δ * Real.exp (-α₀) := by
        dsimp only [c_lb, Δ, hetStatLowerBoundAmplitude]; ring
    _ ≤ minimaxRiskHet n t s L pMax u :=
        minimaxRiskHet_ge_of_two_hypotheses_chiSq t hpPlus_mem hpMinus_mem
          ⟨hu0.le, hu1.le⟩ hΔ_nn hsep (by positivity) hchi_sum

end HeterogeneousStatLowerBound

/-! ### Section 4: Heterogeneous Small-$t$ and Combined Minimax Lower Bounds -/

section HeterogeneousTrialAndCombined

/-- Heterogeneous small-$t$ unobservable index block
$J_{\mathrm{small}}^{\mathrm{het}} = J(T + 2R, W_0) = \{T + 2R + 1, \dots, T + 2R + W_0\}$. -/
@[expose] def smallBlockHet {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ) : Finset ℕ :=
  smallBlockHomo (maxTrials t) R W₀

/-- Definitional unfolding of `smallBlockHet`. -/
lemma smallBlockHet_def {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ) :
    smallBlockHet t R W₀ = smallBlockHomo (maxTrials t) R W₀ := rfl

/-- Membership characterization for `smallBlockHet`. -/
@[simp, grind =]
theorem mem_smallBlockHet_iff {n : ℕ} (t : Fin n → ℕ) (R W₀ k : ℕ) :
    k ∈ smallBlockHet t R W₀ ↔ maxTrials t + 2 * R + 1 ≤ k ∧ k ≤ maxTrials t + 2 * R + W₀ :=
  mem_smallBlockHomo_iff (maxTrials t) R W₀ k

/-- Cardinality `(smallBlockHet t R W₀).card = W₀`. -/
@[simp, grind =]
theorem card_smallBlockHet {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ) :
    (smallBlockHet t R W₀).card = W₀ :=
  card_smallBlockHomo (maxTrials t) R W₀

/-- Small-$t$ unobservable perturbation under trial heterogeneity:
$g_{J_{\mathrm{small}}^{\mathrm{het}}}(q) = w_R(q)
\frac{\sum_{k \in J_{\mathrm{small}}^{\mathrm{het}}} \phi_k(u)\phi_k(q)}
{\sum_{k \in J_{\mathrm{small}}^{\mathrm{het}}} \phi_k(u)^2}$. -/
@[expose] def perturbationHetSmall {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ) (u q : ℝ) : ℝ :=
  normalizedTaperedLegendreSum (smallBlockHet t R W₀) (fun _ ↦ 1)
    (∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) R u q

/-- Definitional unfolding of `perturbationHetSmall`. -/
lemma perturbationHetSmall_def {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ) (u q : ℝ) :
    perturbationHetSmall t R W₀ u q =
      normalizedTaperedLegendreSum (smallBlockHet t R W₀) (fun _ ↦ 1)
        (∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) R u q := rfl

/-- Normalization `perturbationHetSmall t R W₀ u u = 1` when $u \in (0, 1)$ and the block
denominator is positive. -/
theorem perturbationHetSmall_self {n : ℕ} {t : Fin n → ℕ} {R W₀ : ℕ} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hden : 0 < ∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) :
    perturbationHetSmall t R W₀ u u = 1 := by
  rw [perturbationHetSmall_def, normalizedTaperedLegendreSum_def, taperPoly_self hu0 hu1 R, one_mul,
    show (∑ k ∈ smallBlockHet t R W₀,
        (1 : ℝ) * Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k u) =
      ∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 from
      Finset.sum_congr rfl fun k _ ↦ by ring,
    inv_mul_cancel₀ hden.ne']

/-- Zero mean $\int_0^1 g_{J_{\mathrm{small}}^{\mathrm{het}}}(q)\,dq = 0$. -/
theorem integral_perturbationHetSmall {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ) (u : ℝ) :
    ∫ q in (0 : ℝ)..1, perturbationHetSmall t R W₀ u q = 0 := by
  let den : ℝ := ∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
  have hrew : perturbationHetSmall t R W₀ u =
      fun q ↦ ∑ k ∈ smallBlockHet t R W₀,
        (den⁻¹ * Polynomial.shiftedLegendreOrthonormal k u) *
          (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q
    rw [perturbationHetSmall_def, normalizedTaperedLegendreSum_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [den]; ring
  rw [hrew, intervalIntegral.integral_finsetSum
    (f := fun k q ↦ (den⁻¹ * Polynomial.shiftedLegendreOrthonormal k u) *
      (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q))
    fun k _ ↦ (continuous_const.mul ((continuous_taperPoly R u).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2R : 2 * R < k := by have := ((mem_smallBlockHet_iff t R W₀ k).mp hk).1; omega
  rw [intervalIntegral.integral_const_mul,
    integral_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero hk2R u, mul_zero]

/-- Binomial-mixture annihilation $\mathcal{B}_{t_i} g_{J_{\mathrm{small}}^{\mathrm{het}}}(x) = 0$
for every observation $i \in \mathrm{Fin}\;n$ and $x \in \mathbb{N}$. -/
theorem binomialMixtureOp_perturbationHetSmall {n : ℕ} (t : Fin n → ℕ) (R W₀ : ℕ)
    (u : ℝ) (i : Fin n) (x : ℕ) :
    binomialMixtureOp (t i) (perturbationHetSmall t R W₀ u) x = 0 := by
  let den : ℝ := ∑ j ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal j u) ^ 2
  have hrew : perturbationHetSmall t R W₀ u =
      fun q ↦ ∑ k ∈ smallBlockHet t R W₀,
        (Polynomial.shiftedLegendreOrthonormal k u / den) *
          (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q
    rw [perturbationHetSmall_def, normalizedTaperedLegendreSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [den]; ring
  have hsum_op :
      ∀ s : Finset ℕ, (∀ k ∈ s, k ∈ smallBlockHet t R W₀) →
        binomialMixtureOp (t i)
          (fun q ↦ ∑ k ∈ s, (Polynomial.shiftedLegendreOrthonormal k u / den) *
            (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q)) x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      by_cases hxt : x ≤ t i
      · simpa using binomialMixtureOp_const hxt 0
      · exact binomialMixtureOp_of_lt (Nat.lt_of_not_ge hxt) _
    | @insert a s ha ih =>
      intro hs
      have h_split :
          (fun q ↦ ∑ k ∈ insert a s, (Polynomial.shiftedLegendreOrthonormal k u / den) *
            (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q)) =
          ((Polynomial.shiftedLegendreOrthonormal a u / den) •
            fun y ↦ taperPoly R u y * Polynomial.shiftedLegendreOrthonormal a y) +
          fun q ↦ ∑ k ∈ s, (Polynomial.shiftedLegendreOrthonormal k u / den) *
            (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) := by
        ext q
        rw [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha_cont :
          Continuous ((Polynomial.shiftedLegendreOrthonormal a u / den) •
            fun y ↦ taperPoly R u y * Polynomial.shiftedLegendreOrthonormal a y) :=
        continuous_const.mul ((continuous_taperPoly R u).mul
          (Polynomial.continuous_shiftedLegendreOrthonormal a))
      have hs_cont :
          Continuous (fun q ↦ ∑ k ∈ s, (Polynomial.shiftedLegendreOrthonormal k u / den) *
            (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q)) :=
        continuous_finset_sum_real _ _ fun k _ ↦
          continuous_const.mul ((continuous_taperPoly R u).mul
            (Polynomial.continuous_shiftedLegendreOrthonormal k))
      have hka : t i + 2 * R < a := by
        have h1 := ((mem_smallBlockHet_iff t R W₀ a).mp (hs a (Finset.mem_insert_self a s))).1
        have h2 := le_maxTrials t i
        omega
      rw [h_split, binomialMixtureOp_add (t i) x
        (ha_cont.intervalIntegrable 0 1) (hs_cont.intervalIntegrable 0 1),
        binomialMixtureOp_smul,
        binomialMixtureOp_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero hka u x,
        mul_zero, zero_add, ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)]
  rw [hrew]
  exact hsum_op (smallBlockHet t R W₀) fun _ hk ↦ hk

private lemma hetTrial_perturbation_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {R W₀ : ℕ}
    (hR : Real.holderIntPart s + 2 ≤ R) (hW₀ : 1 ≤ W₀) {c_blk : ℝ} (hc_blk : 0 < c_blk)
    (hblock : ∀ u ∈ Set.Icc δ (1 - δ), ∀ a : ℕ,
      c_blk * (W₀ : ℝ) ≤ ∑ k ∈ indexBlock a W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ), 1 ≤ maxTrials t → ∀ u ∈ Set.Icc δ (1 - δ),
      Real.holderNormIcc s (perturbationHetSmall t R W₀ u) ≤ C * (maxTrials t : ℝ) ^ s := by
  let r : ℕ := Real.holderIntPart s
  obtain ⟨C_td, hC_td_pos, hC_td⟩ := exists_tapered_legendre_iteratedDeriv_bound hδ R r hR
  obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound hδ
  let M_scale : ℝ := ((1 + 2 * R + W₀ : ℕ) : ℝ) ^ (r + 1)
  have hM_scale_pos : 0 < M_scale := pow_pos (Nat.cast_pos.mpr (by omega)) (r + 1)
  let C_d : ℝ := C_td * C_φ * M_scale / c_blk
  have hC_d_pos : 0 < C_d := by positivity
  refine ⟨((r : ℝ) + 3) * C_d, by positivity, fun t hT u hu ↦ ?_⟩
  let T : ℕ := maxTrials t
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hW₀)
  let den : ℝ := ∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
  have hden_ge : c_blk * (W₀ : ℝ) ≤ den := hblock u hu (T + 2 * R)
  have hden_pos : 0 < den := lt_of_lt_of_le (mul_pos hc_blk hW₀_pos) hden_ge
  have hderiv : ∀ j ≤ r + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j (perturbationHetSmall t R W₀ u) q| ≤ C_d * (T : ℝ) ^ j := by
    intro j hj q hq
    rw [funext (perturbationHetSmall_def t R W₀ u)]
    refine (abs_iteratedDeriv_normalizedTaperedLegendreSum_le (smallBlockHet t R W₀)
      (fun _ ↦ 1) hden_pos (fun _ _ ↦ zero_le_one) hu hq hj
      (fun k hk ↦ by have := ((mem_smallBlockHet_iff t R W₀ k).mp hk).1; omega)
      hC_φ hC_td).trans ?_
    have hsum_T :
        (∑ k ∈ smallBlockHet t R W₀, (1 : ℝ) * (k : ℝ) ^ j) ≤
          (W₀ : ℝ) * (M_scale * (T : ℝ) ^ j) := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
        (by rw [Finset.sum_const, card_smallBlockHet, nsmul_eq_mul])
      have hk_hi := ((mem_smallBlockHet_iff t R W₀ k).mp hk).2
      have hk_le : (k : ℝ) ≤ ((1 + 2 * R + W₀ : ℕ) : ℝ) * (T : ℝ) := by
        exact_mod_cast (show k ≤ (1 + 2 * R + W₀) * T by nlinarith)
      rw [one_mul]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le j).trans
        ((mul_pow _ _ j).le.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_cast; omega) hj) (pow_nonneg hT_pos.le j)))
    calc C_td * C_φ * (den⁻¹ * ∑ k ∈ smallBlockHet t R W₀, (1 : ℝ) * (k : ℝ) ^ j)
        ≤ C_td * C_φ * ((c_blk * (W₀ : ℝ))⁻¹ * ((W₀ : ℝ) * (M_scale * (T : ℝ) ^ j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ (mul_pos hc_blk hW₀_pos) hden_ge)
            hsum_T (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (inv_nonneg.mpr (mul_pos hc_blk hW₀_pos).le)) (by positivity)
      _ = C_d * (T : ℝ) ^ j := by
          dsimp only [C_d]; field_simp [hc_blk.ne', hW₀_pos.ne']
  rw [funext (perturbationHetSmall_def t R W₀ u)]
  exact holderNormIcc_le_of_iteratedDeriv_bounds hs hC_d_pos.le hT1
    (contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
    (fun j hj q hq ↦ by
      rw [← funext (perturbationHetSmall_def t R W₀ u)]; exact hderiv j hj q hq)

/-- Heterogeneous small-$t$ perturbation amplitude $\Delta_T = c T^{-s}$. -/
@[expose] def hetTrialLowerBoundAmplitude {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) : ℝ :=
  c * (maxTrials t : ℝ) ^ (-s)

/-- Definitional unfolding of `hetTrialLowerBoundAmplitude`. -/
lemma hetTrialLowerBoundAmplitude_def {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) :
    hetTrialLowerBoundAmplitude t c s = c * (maxTrials t : ℝ) ^ (-s) := rfl

/-- Upper hypothesis density
$p_{+, \Delta_T}(q) = 1 + \Delta_T g_{J_{\mathrm{small}}^{\mathrm{het}}}(q)$. -/
@[expose] def hetTrialLowerBoundPlus {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R W₀ : ℕ)
    (u q : ℝ) : ℝ :=
  1 + hetTrialLowerBoundAmplitude t c s * perturbationHetSmall t R W₀ u q

/-- Definitional unfolding of `hetTrialLowerBoundPlus`. -/
lemma hetTrialLowerBoundPlus_def {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R W₀ : ℕ) (u : ℝ) :
    hetTrialLowerBoundPlus t c s R W₀ u =
      fun q ↦ 1 + hetTrialLowerBoundAmplitude t c s * perturbationHetSmall t R W₀ u q := rfl

/-- Pointwise evaluation of `hetTrialLowerBoundPlus`. -/
@[simp, grind =]
theorem hetTrialLowerBoundPlus_apply {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R W₀ : ℕ) (u q : ℝ) :
    hetTrialLowerBoundPlus t c s R W₀ u q =
      1 + hetTrialLowerBoundAmplitude t c s * perturbationHetSmall t R W₀ u q := rfl

/-- Lower hypothesis density
$p_{-, \Delta_T}(q) = 1 - \Delta_T g_{J_{\mathrm{small}}^{\mathrm{het}}}(q)$. -/
@[expose] def hetTrialLowerBoundMinus {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R W₀ : ℕ)
    (u q : ℝ) : ℝ :=
  1 - hetTrialLowerBoundAmplitude t c s * perturbationHetSmall t R W₀ u q

/-- Definitional unfolding of `hetTrialLowerBoundMinus`. -/
lemma hetTrialLowerBoundMinus_def {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R W₀ : ℕ) (u : ℝ) :
    hetTrialLowerBoundMinus t c s R W₀ u =
      fun q ↦ 1 - hetTrialLowerBoundAmplitude t c s * perturbationHetSmall t R W₀ u q := rfl

/-- Pointwise evaluation of `hetTrialLowerBoundMinus`. -/
@[simp, grind =]
theorem hetTrialLowerBoundMinus_apply {n : ℕ} (t : Fin n → ℕ) (c s : ℝ) (R W₀ : ℕ) (u q : ℝ) :
    hetTrialLowerBoundMinus t c s R W₀ u q =
      1 - hetTrialLowerBoundAmplitude t c s * perturbationHetSmall t R W₀ u q := rfl

/-- **Corollary 7**: small-$t$ minimax lower
bound under trial heterogeneity: for $1 \le n$, $1 \le T = \max_i t_i$,
$u \in [\delta, 1 - \delta]$, and $L, p_{\max} > 1$,
$c_{\mathrm{lb}} T^{-s} \le \mathcal{R}_{n, \mathbf{t}}$. -/
theorem heterogeneous_trial_lower_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ c_lb > 0, ∀ {n : ℕ} (t : Fin n → ℕ), 1 ≤ n → 1 ≤ maxTrials t →
      c_lb * (maxTrials t : ℝ) ^ (-s) ≤ minimaxRiskHet n t s L pMax u := by
  let R : ℕ := Real.holderIntPart s + 2
  obtain ⟨W₀, c_blk, _, hW₀, hc_blk, _, hblock⟩ := exists_legendre_block_bounds hδ
  have hblock_W₀ : ∀ u' ∈ Set.Icc δ (1 - δ), ∀ a : ℕ,
      c_blk * (W₀ : ℝ) ≤ ∑ k ∈ indexBlock a W₀, (Polynomial.shiftedLegendreOrthonormal k u') ^ 2 :=
    fun u' hu' a ↦ (hblock u' hu' a W₀ le_rfl).1
  obtain ⟨C_H, hC_H_pos, hholder⟩ :=
    hetTrial_perturbation_bound hs hδ le_rfl hW₀ hc_blk hblock_W₀
  have hmargin : 0 < min (L - 1) (pMax - 1) := lt_min (sub_pos.mpr hL) (sub_pos.mpr hpMax)
  let c : ℝ := min ((min (L - 1) (pMax - 1)) / C_H) ((1 / 2) / C_H)
  have hc_pos : 0 < c := lt_min (div_pos hmargin hC_H_pos) (div_pos (by norm_num) hC_H_pos)
  refine ⟨c, hc_pos, fun {n} t _ hT ↦ ?_⟩
  let T : ℕ := maxTrials t
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have hu0 : 0 < u := lt_of_lt_of_le hδ.1 hu.1
  have hu1 : u < 1 := by linarith [hδ.1, hu.2]
  let g : ℝ → ℝ := perturbationHetSmall t R W₀ u
  let Δ : ℝ := hetTrialLowerBoundAmplitude t c s
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hc_pos.le (Real.rpow_nonneg hT_pos.le _)
  have hden_pos :
      0 < ∑ k ∈ smallBlockHet t R W₀, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
    lt_of_lt_of_le (mul_pos hc_blk (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hW₀)))
      (hblock_W₀ u hu (T + 2 * R))
  have hg_cd_full : ContDiff ℝ (Real.holderIntPart s + 1) g := by
    dsimp only [g]
    rw [funext (perturbationHetSmall_def t R W₀ u)]
    exact contDiff_normalizedTaperedLegendreSum _ _ _ R u _
  have hg_cd : ContDiffOn ℝ (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) :=
    (hg_cd_full.of_le (by exact_mod_cast Nat.le_succ _)).contDiffOn
  have hg_holder : ∃ H ≥ 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q -
        iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q'| ≤
        H * |q - q'| ^ Real.holderFracPart s := by
    have hg_cd_succ : ContDiff ℝ ((Real.holderIntPart s + 1 : ℕ) : WithTop ℕ∞) g := by
      exact_mod_cast hg_cd_full
    have hfr_cd : ContDiffOn ℝ 1 (iteratedDeriv (Real.holderIntPart s) g) (Set.Icc (0 : ℝ) 1) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg_cd_succ).2.contDiffOn
    have hwithin : ∀ q ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) q =
          iteratedDeriv (Real.holderIntPart s) g q := fun q hq ↦
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg_cd_full.contDiffAt.of_le (by exact_mod_cast Nat.le_succ _)) hq
    have hfr_within : ContDiffOn ℝ 1
        (iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
      hfr_cd.congr hwithin
    refine ⟨Real.holderSeminormIcc (Real.holderFracPart s)
        (iteratedDerivWithin (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1)),
      Real.holderSeminormIcc_nonneg _ _, fun q hq q' hq' ↦ ?_⟩
    exact Real.abs_sub_le_holderSeminormIcc_mul_of_bddAbove
      (Real.bddAbove_holderSeminormIcc_set_of_contDiffOn
        (Real.holderFracPart_mem_Ioc hs) hfr_within)
      hq hq'
  have hΔ_norm : Δ * Real.holderNormIcc s g ≤ c * C_H :=
    (mul_le_mul_of_nonneg_left (hholder t hT u hu) hΔ_nn).trans_eq (by
      dsimp only [Δ, hetTrialLowerBoundAmplitude, T]
      rw [mul_mul_mul_comm, ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, mul_one])
  have hc_H1 : c * C_H ≤ min (L - 1) (pMax - 1) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hC_H_pos.le).trans_eq
      (div_mul_cancel₀ _ hC_H_pos.ne')
  have hc_H2 : c * C_H ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_H_pos.le).trans_eq
      (div_mul_cancel₀ _ hC_H_pos.ne')
  have hsup_le : Real.supNormIcc g ≤ Real.holderNormIcc s g := by
    simpa only [iteratedDerivWithin_zero] using
      Real.supNormIcc_iteratedDerivWithin_le_holderNormIcc (Nat.zero_le (Real.holderIntPart s)) g
  have hΔ_sup : Δ * Real.supNormIcc g ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsup_le hΔ_nn).trans (hΔ_norm.trans hc_H2)
  have hpPlus_mem := (one_add_smul_mem_holderDensityClass hg_cd hg_holder
    (integral_perturbationHetSmall t R W₀ u)
    (by rw [abs_of_nonneg hΔ_nn]; exact hΔ_norm.trans hc_H1)
    (by rw [abs_of_nonneg hΔ_nn]; exact hΔ_sup)).1
  have hpMinus_pair := one_add_smul_mem_holderDensityClass (c := -Δ) hg_cd hg_holder
    (integral_perturbationHetSmall t R W₀ u)
    (by rw [abs_neg, abs_of_nonneg hΔ_nn]; exact hΔ_norm.trans hc_H1)
    (by rw [abs_neg, abs_of_nonneg hΔ_nn]; exact hΔ_sup)
  have hfun_neg : (fun q ↦ 1 + (-Δ) * g q) = fun q ↦ 1 - Δ * g q := by ext q; ring
  rw [hfun_neg] at hpMinus_pair
  have hgu : g u = 1 := perturbationHetSmall_self hu0 hu1 hden_pos
  have hsep : 2 * Δ ≤ |(1 + Δ * g u) - (1 - Δ * g u)| := by
    rw [show (1 + Δ * g u) - (1 - Δ * g u) = 2 * Δ by rw [hgu]; ring,
      abs_of_nonneg (mul_nonneg zero_le_two hΔ_nn)]
  have heq_laws : ∀ i : Fin n,
      binomialMixtureMeasure (t i) (hetTrialLowerBoundPlus t c s R W₀ u) =
        binomialMixtureMeasure (t i) (hetTrialLowerBoundMinus t c s R W₀ u) := fun i ↦
    binomialMixtureMeasure_eq_of_perturbation_zero (t i)
      ((mem_holderDensityClass_iff s L pMax _).mp hpPlus_mem).2.2.1.continuousOn
      ((mem_holderDensityClass_iff s L pMax _).mp hpPlus_mem).1
      ((mem_holderDensityClass_iff s L pMax _).mp hpMinus_pair.1).2.2.1.continuousOn
      ((mem_holderDensityClass_iff s L pMax _).mp hpMinus_pair.1).1
      hg_cd.continuousOn (fun _ _ ↦ ⟨rfl, rfl⟩)
      (binomialMixtureOp_perturbationHetSmall t R W₀ u i)
  exact minimaxRiskHet_ge_of_eq_laws t hpPlus_mem hpMinus_pair.1 ⟨hu0.le, hu1.le⟩ hsep heq_laws

/-- **Theorem 5**: minimax lower bound under trial
heterogeneity: for $s > 0$, $u \in [\delta, 1 - \delta]$, $L, p_{\max} > 1$, and Assumption 2,
there exists $c_{\mathrm{lb}} > 0$ such that for all $n \ge 1$ and every trial profile
$\mathbf{t} : \mathrm{Fin}\;n \to \mathbb{N}$ satisfying Assumption 2, there exists
$m \in \mathcal{M}_{\mathbf{t}}$ with
$c_{\mathrm{lb}} (m^{-s} + \sqrt{m / \mathcal{I}_m}) \le \mathcal{R}_{n, \mathbf{t}}$. -/
theorem heterogeneous_lower_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ c_lb > 0, ∀ {n : ℕ} (t : Fin n → ℕ), 1 ≤ n →
      IsAdmissibleHeteroConstants t δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀ →
        ∃ m ∈ admissibleDegreesHetero ρ m₀ t,
          c_lb * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m)) ≤
            minimaxRiskHet n t s L pMax u := by
  by_cases h_ok : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < ρ ∧ ρ < 1 ∧ 4 ≤ m₀
  · obtain ⟨hδ, hρ0, hρ1, hm₀_ge4⟩ := h_ok
    obtain ⟨c₁, hc₁_pos, hstat⟩ := heterogeneous_statistical_lower_bound hs hu hL hpMax
      (R := R) (W₀ := W₀) (c_blk := c_blk) (C_blk := C_blk) (ρ := ρ) (m₀ := m₀) (t₀ := t₀)
    obtain ⟨c₂, hc₂_pos, htrial⟩ := heterogeneous_trial_lower_bound hs hδ hu hL hpMax
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    let lam₀ : ℝ := bernsteinDurrmeyerEigenval m₀ m₀
    have hlam₀_pos : 0 < lam₀ := bernsteinDurrmeyerEigenval_pos (le_refl m₀)
    let C_m₀ : ℝ := Real.sqrt ((m₀ : ℝ) / lam₀) * (m₀ : ℝ) ^ s
    have hC_m₀_pos : 0 < C_m₀ := by positivity
    let k₁ : ℝ := c₁ / (1 + C_m₀)
    let k₂ : ℝ := c₁ / ((2 : ℝ) ^ s + 1)
    let k₃ : ℝ := ((2 / ρ) ^ s / c₂ + 1 / c₁)⁻¹
    have hk₁_pos : 0 < k₁ := by positivity
    have hk₂_pos : 0 < k₂ := by positivity
    have hk₃_pos : 0 < k₃ := inv_pos.mpr (by positivity)
    let c_lb : ℝ := min k₁ (min k₂ k₃)
    refine ⟨c_lb, lt_min hk₁_pos (lt_min hk₂_pos hk₃_pos), fun {n} t hn ht ↦ ?_⟩
    let T : ℕ := maxTrials t
    have hT1 : 1 ≤ T := one_le_maxTrials_of_admissibleHetero ht
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT1)
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-s)
    let b : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) / aggregateInfo t k)
    let M : ℕ := Nat.floor (ρ * (T : ℝ))
    have hm₀_mem : m₀ ∈ admissibleDegreesHetero ρ m₀ t :=
      (nonempty_admissibleDegreesHetero ht).choose_spec |> fun hm' ↦
        (mem_admissibleDegreesHetero_iff ρ m₀ t m₀).mpr
          ⟨le_rfl, (le_of_mem_admissibleDegreesHomo hm').trans
            ((mem_admissibleDegreesHetero_iff ρ m₀ t _).mp hm').2⟩
    have hM_mem : M ∈ admissibleDegreesHetero ρ m₀ t :=
      (mem_admissibleDegreesHetero_iff ρ m₀ t M).mpr
        ⟨((mem_admissibleDegreesHetero_iff ρ m₀ t m₀).mp hm₀_mem).2, le_rfl⟩
    by_cases hcross : ∃ k ∈ admissibleDegreesHetero ρ m₀ t, a k ≤ b k
    · let crossSet : Finset ℕ := (admissibleDegreesHetero ρ m₀ t).filter (fun k ↦ a k ≤ b k)
      have hcross_ne : crossSet.Nonempty := by
        obtain ⟨k, hk, hkab⟩ := hcross; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkab⟩⟩
      let mStar : ℕ := crossSet.min' hcross_ne
      have hmStar_mem := (Finset.mem_filter.mp (Finset.min'_mem crossSet hcross_ne)).1
      have hmStar_ab := (Finset.mem_filter.mp (Finset.min'_mem crossSet hcross_ne)).2
      have hmStar_ge := le_of_mem_admissibleDegreesHomo hmStar_mem
      have hmStar_le_M := ((mem_admissibleDegreesHetero_iff ρ m₀ t mStar).mp hmStar_mem).2
      rcases eq_or_lt_of_le hmStar_ge with hmStar_eq | hmStar_gt
      · rw [← hmStar_eq] at hmStar_ab
        refine ⟨m₀, hm₀_mem, ?_⟩
        have hm₀_le_T : m₀ ≤ T := le_maxTrials_of_mem_admissibleDegreesHetero ht hm₀_mem
        obtain ⟨i₀, hi₀⟩ := exists_eq_maxTrials hn t
        have hIm₀_ge : lam₀ ≤ aggregateInfo t m₀ := by
          have hm₀_ti₀ : m₀ ≤ t i₀ := by rw [hi₀]; exact hm₀_le_T
          have hmono := bernsteinDurrmeyerEigenval_mono_left hm₀_ti₀ m₀
          rw [aggregateInfo_def]
          exact hmono.trans
            (Finset.single_le_sum (fun i _ ↦ bernsteinDurrmeyerEigenval_nonneg (t i) m₀)
              (Finset.mem_univ i₀))
        have hbm₀_le : b m₀ ≤ C_m₀ * a m₀ := by
          have hsqrt := Real.sqrt_le_sqrt
            (div_le_div_of_nonneg_left hm₀_pos.le hlam₀_pos hIm₀_ge)
          refine hsqrt.trans_eq ?_
          dsimp only [C_m₀, a]
          rw [mul_assoc, ← Real.rpow_add hm₀_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        have hstat_m₀ : c₁ * a m₀ ≤ minimaxRiskHet n t s L pMax u := by
          have h := hstat t hn ht m₀ hm₀_mem; rwa [min_eq_left hmStar_ab] at h
        calc c_lb * (a m₀ + b m₀)
            ≤ k₁ * ((1 + C_m₀) * a m₀) :=
              mul_le_mul (min_le_left _ _) (by linarith)
                (add_nonneg (Real.rpow_nonneg hm₀_pos.le _) (Real.sqrt_nonneg _)) hk₁_pos.le
          _ ≤ minimaxRiskHet n t s L pMax u := by
              rw [show k₁ * ((1 + C_m₀) * a m₀) = c₁ * a m₀ by
                dsimp only [k₁]; field_simp [(by positivity : 1 + C_m₀ ≠ 0)]]
              exact hstat_m₀
      · let mPrev : ℕ := mStar - 1
        have hmPrev_mem : mPrev ∈ admissibleDegreesHetero ρ m₀ t :=
          (mem_admissibleDegreesHetero_iff ρ m₀ t mPrev).mpr ⟨by omega, by omega⟩
        refine ⟨mPrev, hmPrev_mem, ?_⟩
        have hmPrev_lt : b mPrev < a mPrev := by
          by_contra hle; push Not at hle
          have hle_min := Finset.min'_le crossSet mPrev (Finset.mem_filter.mpr ⟨hmPrev_mem, hle⟩)
          omega
        have hmPrev_pos : (0 : ℝ) < (mPrev : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmStar_pos : (0 : ℝ) < (mStar : ℝ) := Nat.cast_pos.mpr (by omega)
        have haPrev_le : a mPrev ≤ (2 : ℝ) ^ s * a mStar := by
          have hpos_rpow := Real.rpow_le_rpow hmStar_pos.le
            (by exact_mod_cast (show mStar ≤ 2 * mPrev by omega) : (mStar : ℝ) ≤ 2 * (mPrev : ℝ))
            hs.le
          rw [Real.mul_rpow zero_le_two hmPrev_pos.le] at hpos_rpow
          have h1 : a mPrev * (mStar : ℝ) ^ s ≤ (2 : ℝ) ^ s :=
            (mul_le_mul_of_nonneg_left hpos_rpow (Real.rpow_nonneg hmPrev_pos.le _)).trans_eq (by
              rw [mul_left_comm, ← Real.rpow_add hmPrev_pos, neg_add_cancel,
                Real.rpow_zero, mul_one])
          have h2 := (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hmStar_pos s)).mpr h1
          rwa [← Real.rpow_neg hmStar_pos.le] at h2
        have hstat_Star : c₁ * a mStar ≤ minimaxRiskHet n t s L pMax u := by
          have h := hstat t hn ht mStar hmStar_mem; rwa [min_eq_left hmStar_ab] at h
        have hstat_Prev : c₁ * b mPrev ≤ minimaxRiskHet n t s L pMax u := by
          have h := hstat t hn ht mPrev hmPrev_mem; rwa [min_eq_right hmPrev_lt.le] at h
        have hden_ne : (2 : ℝ) ^ s + 1 ≠ 0 := by positivity
        calc c_lb * (a mPrev + b mPrev)
            ≤ k₂ * ((2 : ℝ) ^ s * a mStar + b mPrev) :=
              mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
                (add_nonneg (Real.rpow_nonneg hmPrev_pos.le _) (Real.sqrt_nonneg _)) hk₂_pos.le
          _ ≤ ((2 : ℝ) ^ s * minimaxRiskHet n t s L pMax u + minimaxRiskHet n t s L pMax u) /
                ((2 : ℝ) ^ s + 1) := by
              rw [show k₂ * ((2 : ℝ) ^ s * a mStar + b mPrev) =
                  ((2 : ℝ) ^ s * (c₁ * a mStar) + c₁ * b mPrev) / ((2 : ℝ) ^ s + 1) by
                dsimp only [k₂]; field_simp [hden_ne]]
              exact div_le_div_of_nonneg_right
                (add_le_add (mul_le_mul_of_nonneg_left hstat_Star (by positivity)) hstat_Prev)
                (by positivity)
          _ = minimaxRiskHet n t s L pMax u := by field_simp [hden_ne]
    · push Not at hcross
      refine ⟨M, hM_mem, ?_⟩
      have hM_lt : b M < a M := hcross M hM_mem
      have hM_ge_m₀ := le_of_mem_admissibleDegreesHomo hM_mem
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hρT_ge4 : 4 ≤ ρ * (T : ℝ) := by
        have := cast_le_mul_of_mem_admissibleDegreesHomo hρ0.le hm₀_mem
        have : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge4
        linarith
      have hM_ge_half : (ρ / 2) * (T : ℝ) ≤ (M : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (ρ * (T : ℝ))
        have hM_eq : (M : ℝ) = (Nat.floor (ρ * (T : ℝ)) : ℝ) := rfl
        linarith
      have haM_le : a M ≤ (2 / ρ) ^ s * (T : ℝ) ^ (-s) := by
        have h1 := Real.rpow_le_rpow (mul_pos (half_pos hρ0) hT_pos).le hM_ge_half hs.le
        rw [Real.mul_rpow (half_pos hρ0).le hT_pos.le] at h1
        have h2 : a M * ((ρ / 2) ^ s * (T : ℝ) ^ s) ≤ 1 :=
          (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le _)).trans_eq (by
            rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero])
        have hden_pos' : 0 < (ρ / 2) ^ s * (T : ℝ) ^ s :=
          mul_pos (Real.rpow_pos_of_pos (half_pos hρ0) s) (Real.rpow_pos_of_pos hT_pos s)
        calc a M ≤ 1 / ((ρ / 2) ^ s * (T : ℝ) ^ s) := (le_div_iff₀ hden_pos').mpr h2
          _ = (((ρ / 2) ^ s * (T : ℝ) ^ s))⁻¹ := one_div _
          _ = (2 / ρ) ^ s * (T : ℝ) ^ (-s) := by
              rw [mul_inv, ← Real.inv_rpow (half_pos hρ0).le, inv_div, ← Real.rpow_neg hT_pos.le]
      have hstat_M : c₁ * b M ≤ minimaxRiskHet n t s L pMax u := by
        have h := hstat t hn ht M hM_mem; rwa [min_eq_right hM_lt.le] at h
      have htrial_T := htrial t hn hT1
      have hcoef_pos : 0 < (2 / ρ) ^ s / c₂ + 1 / c₁ := by positivity
      calc c_lb * (a M + b M)
          ≤ k₃ * ((2 / ρ) ^ s * (T : ℝ) ^ (-s) + b M) :=
            mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
              (add_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.sqrt_nonneg _)) hk₃_pos.le
        _ ≤ k₃ * ((2 / ρ) ^ s * (minimaxRiskHet n t s L pMax u / c₂) +
              minimaxRiskHet n t s L pMax u / c₁) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc₂_pos).mpr
                (by linarith [mul_comm c₂ ((T : ℝ) ^ (-s))])) (by positivity))
              ((le_div_iff₀ hc₁_pos).mpr (by linarith [mul_comm c₁ (b M)]))) hk₃_pos.le
        _ = minimaxRiskHet n t s L pMax u := by
            dsimp only [k₃]
            rw [show ((2 / ρ) ^ s / c₂ + 1 / c₁)⁻¹ *
                  ((2 / ρ) ^ s * (minimaxRiskHet n t s L pMax u / c₂) +
                    minimaxRiskHet n t s L pMax u / c₁) =
                (((2 / ρ) ^ s / c₂ + 1 / c₁)⁻¹ * ((2 / ρ) ^ s / c₂ + 1 / c₁)) *
                  minimaxRiskHet n t s L pMax u by ring,
              inv_mul_cancel₀ hcoef_pos.ne', one_mul]
  · refine ⟨1, zero_lt_one, fun t _ ht ↦ False.elim ?_⟩
    have hW₀ := ht.homo.hW₀
    have hm₀ := (le_max_left _ _).trans ht.homo.hm₀
    exact h_ok ⟨ht.homo.hδ, ht.homo.hρ.1, ht.homo.hρ.2, by omega⟩

end HeterogeneousTrialAndCombined

end Papers.arxiv_2610_04135

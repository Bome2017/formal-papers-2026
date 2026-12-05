module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.ActiveInference
public import Papers.arxiv_2605_12536.DynamicBayesianNetworks
public import Papers.arxiv_2605_12536.MaxCalDeviation
public import Papers.arxiv_2605_12536.PartitionedNetworks
public import Papers.arxiv_2605_12536.IsingLDP
public import Papers.arxiv_2605_12536.ComplexityScaling
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formalization Notes: Counterexamples and Sharp Repairs (`arXiv:2605.12536v1`)

Compiling Lean 4 counterexamples on genuine non-degenerate mathematical carriers together with
proved sharp repairs for the fourteen compiled-source discrepancies verified in
`arXiv:2605.12536v1` (see `## Formalization Notes` in `Papers/arxiv_2605_12536/README.md`):

1. **Section 3.2.1 (`3-bays/3_bays.tex:193-210`)**: hierarchical Dirac-posterior Gaussian ELBO
   normalization written as `$-L \log(2\pi)$` instead of
   `$-\frac{1}{2}(\sum_{l=1}^L n_l)\log(2\pi)$`.
2. **Section 3.3.1.1 (`3-bays/3_bays.tex:345`)**: inverted probability inequality
   `$p(o) \ge 1$` claimed as the reason for `$-\log p(o) \ge 0$`.
3. **Section 3.3.2.2 (`3-bays/3_bays.tex:487-515`)**: active inference
   expected free energy omitting action conditioning `$\alpha^\gamma$` in `$-\log p(\eta^\Gamma,
   \omega^\Gamma)$` and mixing random `$\omega^\Gamma$` with fixed `$\omega^\gamma$`.
4. **Section 3.3.2.2 (`3-bays/3_bays.tex:602, 605-611`)**: discrete POMDP
   expected free energy integrating over internal states `$\bm{x}^{0:T}$` via
   `$\mathbb{P}(\bm{x}^{0:T} \mid \omega^{0:T}, A)$` inside `$-\log \mathbb{P}(\bm{x}^{0:T},
   \omega^{0:T}, A)$` at fixed `$\omega^{0:T}$` instead of averaging over future observations
   `$\omega^{0:T}$` under the external-state POMDP likelihood `$\mathbb{P}(\omega^{0:T} \mid
   \eta^{0:T}, A)$`.
5. **Section 5.1.2 & Theorem 5.1 (`5-IIT-FEP/5_IIT_FEP.tex:87, 201`)**:
   Gibbs inverse temperature written as `$\beta = -1$` instead of `$\beta = +1$`.
6. **Section 5.1.3 (`5-IIT-FEP/5_IIT_FEP.tex:264`)**: derived-prior partition inequality
   `$\log \kappa_d \le \log \kappa$` claimed without `$P_V(\bm{x}^t, \bm{v}^{t+1}) = 1$`.
7. **Sections 5.4.1–5.4.3 (`5-IIT-FEP/5_IIT_FEP.tex:710, 725-730, 766-770, 808`)**:
   CLT log-determinant exponent discrepancy (`\label{freeEn_clt}` vs `\label{info_clt}` vs exact
   Gaussian NLL of `$\mathcal{N}(\pi, \frac{1}{T+1}\Sigma_x)$`).
8. **Section 5.5.3 (`5-IIT-FEP/5_IIT_FEP.tex:1116-1125, 1226`)**:
   LDP information sign written as `$\psi_{\mathrm{ldp}}(\nu) \approx +\log \mathbb{P}(\nu^T \asymp
   \nu)$` rather than negated-log surprisal `$-\log \mathbb{P}(\nu^T \asymp \nu)$`, and line
   1226 writing `$\phi_{\mathrm{ldp}}(\phi)$` instead of `$\phi_{\mathrm{ldp}}(\nu)$`.
9. **Section 5.5.4 (`5-IIT-FEP/5_IIT_FEP.tex:1178-1203`)**:
   LDP normalization factor `$2^{n-1}(2^n - 1)\log(2\pi)$` instead of
   `$2^{n-1}(2^n + 1)\log(2\pi)$`.
10. **Section 6.2.4 (`6-complexity/6_complexity.tex:295, 386`)**:
    Figure 6.1 caption writes `$d(5) = 4$` whereas row 5 of `$\bm{A}$` (`fig6AdjMatrix`) has
    row sum `5` (including the hub self-loop, matching `$\bm{P}_{\mathrm{GRW}}$`,
    `$\pi_{\mathrm{GRW}}$`, and `$\mathrm{PP}_{\mathrm{GRW}}(5) = 5$`), and line 386 writes
    `$6 = \pi_{\mathrm{GRW}}(5) / \pi_{\mathrm{GRW}}(1)$` whereas `$(5/15)/(1/15) = 5 \ne 6$`.
11. **Section 6.4 (`6-complexity/6_complexity.tex:702-704`)**:
    `$O(-\log N)$` bound sign claimed for MaxCal deviation on the hub-looped `$N$`-node star
    graph `loopedStarAdj N` (whose mean degree `$m_0 = 2 - \frac{1}{N}$` matches `$d \in \{1, N\}$`
    while `$\psi_{\mathrm{MERW}} \in (0, 2 \log N]$` is positive and `$\psi_{\mathrm{GRW}} = 0$`).
12. **Section 3.1 (`3-bays/3_bays.tex:52-77`)**:
    1D and multivariable second-order Taylor expansions written without the `$\frac{1}{2}$`
    coefficient on the quadratic term.
13. **Section 4.1.1 (`4-info-dev/4_info_dev.tex:78`)**:
    $T$-step DBN trajectory distribution written over `$t = 1, \dots, T$` as
    `$\rho(\bm{X}^0)\prod_{t=1}^T \bm{P}(\bm{X}^t, \bm{X}^{t+1})$` (failing normalization for
    `$|X| \ge 2$`) instead of `$t = 0, \dots, T - 1$` on `Fin (T + 1) → X`.
14. **Section 5.1.4 (`5-IIT-FEP/5_IIT_FEP.tex:325`)**:
    parenthetical equality `$\rho \bm{P}^{\rho}_{\mathcal{P}} = \rho \bm{P}$` claimed for
    `$\rho = \rho_1 \otimes \rho_2$` (whereas `$\rho \bm{P}^{\rho}_{\mathcal{P}} = (\rho \bm{P})_1
    \otimes (\rho \bm{P})_2$`, which agrees with `$\rho \bm{P}$` when `$\bm{P}$` factorizes
    rather than for general coupled `$\bm{P}$`).

## Main declarations

- `Papers.arxiv_2605_12536.erratum_3_2_1_counterexample`,
  `Papers.arxiv_2605_12536.erratum_3_2_1_repair`
- `Papers.arxiv_2605_12536.erratum_3_3_1_counterexample`,
  `Papers.arxiv_2605_12536.erratum_3_3_1_repair`
- `Papers.arxiv_2605_12536.erratum_3_3_2_counterexample`,
  `Papers.arxiv_2605_12536.erratum_3_3_2_repair`
- `Papers.arxiv_2605_12536.erratum_3_3_2_disc_counterexample`,
  `Papers.arxiv_2605_12536.erratum_3_3_2_disc_repair`
- `Papers.arxiv_2605_12536.erratum_5_1_2_counterexample`,
  `Papers.arxiv_2605_12536.erratum_5_1_2_repair`
- `Papers.arxiv_2605_12536.erratum_5_1_3_counterexample`,
  `Papers.arxiv_2605_12536.erratum_5_1_3_repair`
- `Papers.arxiv_2605_12536.erratum_5_4_counterexample`,
  `Papers.arxiv_2605_12536.erratum_5_4_repair`
- `Papers.arxiv_2605_12536.erratum_5_5_3_counterexample`,
  `Papers.arxiv_2605_12536.erratum_5_5_3_repair`
- `Papers.arxiv_2605_12536.erratum_5_5_4_counterexample`,
  `Papers.arxiv_2605_12536.erratum_5_5_4_repair`
- `Papers.arxiv_2605_12536.erratum_6_2_4_counterexample`,
  `Papers.arxiv_2605_12536.erratum_6_2_4_repair`
- `Papers.arxiv_2605_12536.erratum_6_4_counterexample`,
  `Papers.arxiv_2605_12536.erratum_6_4_repair`
- `Papers.arxiv_2605_12536.erratum_3_1_taylor_counterexample`,
  `Papers.arxiv_2605_12536.erratum_3_1_taylor_repair`
- `Papers.arxiv_2605_12536.erratum_4_1_1_counterexample`,
  `Papers.arxiv_2605_12536.erratum_4_1_1_repair`
- `Papers.arxiv_2605_12536.erratum_5_1_4_counterexample`,
  `Papers.arxiv_2605_12536.erratum_5_1_4_repair`
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section CompiledSourceNotes

/-! ### 1. Section 3.2.1 (`3_bays.tex:193-210`): Hierarchical ELBO `-L log(2π)` normalization -/

/-- **Note 1 counterexample (`3_bays.tex:193-210`)**:
for a 1-layer (`L = 1`) Gaussian predictive coding model on `Fin 4` with positive-definite identity
covariance `S_cov 0 = 1` and zero error `ε = 0`, the exact Gaussian ELBO differs from the full
literal `3_bays.tex:194-210` RHS `-L * log(2π) - (1/2) * ∑ l, (ε_lᵀ Σ_l⁻¹ ε_l + log |Σ_l|)`
(`-2 * log(2π) ≠ -log(2π)`). -/
theorem erratum_3_2_1_counterexample :
    ∃ (nLayer : Fin 1 → Type) (_ : ∀ l, Fintype (nLayer l)) (_ : ∀ l, DecidableEq (nLayer l))
      (S_cov : ∀ l, Matrix (nLayer l) (nLayer l) ℝ) (ε : ∀ l, nLayer l → ℝ),
      (∀ l, (S_cov l).PosDef) ∧
        hierarchicalGaussianElbo nLayer S_cov ε ≠
          -((1 : ℝ) * Real.log (2 * Real.pi)) -
            (1 / 2) * ∑ l : Fin 1,
              (dotProduct (ε l) ((S_cov l)⁻¹.mulVec (ε l)) + Real.log (S_cov l).det) := by
  let nLayer : Fin 1 → Type := fun _ ↦ Fin 4
  let S_cov : ∀ l : Fin 1, Matrix (nLayer l) (nLayer l) ℝ := fun _ ↦ 1
  let ε : ∀ l : Fin 1, nLayer l → ℝ := fun _ _ ↦ 0
  have hpd : ∀ l : Fin 1, (S_cov l).PosDef := fun _ ↦ Matrix.PosDef.one
  refine ⟨nLayer, inferInstance, inferInstance, S_cov, ε, hpd, ?_⟩
  rw [hierarchicalGaussianElbo_eq nLayer hpd ε]
  have hcard : (∑ l : Fin 1, (Fintype.card (nLayer l) : ℝ)) = 4 := by
    simp [nLayer]
  rw [hcard]
  have hlogpi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  intro heq
  linarith

/-- **Note 1 sharp repair (`VariationalBayes.lean`, `hierarchicalGaussianElbo_eq`)**:
for any index set `L_idx` of Gaussian layers with positive-definite covariances `S_cov l` and
dimensions `|nLayer l|`, the exact $(2\pi)$ normalization coefficient is
$-\frac{1}{2} \sum_l |\mathrm{nLayer}(l)| \log(2\pi)$. -/
theorem erratum_3_2_1_repair {L_idx : Type*} [Fintype L_idx] (nLayer : L_idx → Type*)
    [∀ l, Fintype (nLayer l)] [∀ l, DecidableEq (nLayer l)]
    {S_cov : ∀ l, Matrix (nLayer l) (nLayer l) ℝ} (hS_cov : ∀ l, (S_cov l).PosDef)
    (ε : ∀ l, nLayer l → ℝ) :
    hierarchicalGaussianElbo nLayer S_cov ε =
      -(1 / 2) * (∑ l : L_idx, (Fintype.card (nLayer l) : ℝ)) * Real.log (2 * Real.pi) -
        (1 / 2) * ∑ l : L_idx,
          (dotProduct (ε l) ((S_cov l)⁻¹.mulVec (ε l)) + Real.log (S_cov l).det) :=
  hierarchicalGaussianElbo_eq nLayer hS_cov ε

/-! ### 2. Section 3.3.1.1 (`3_bays.tex:345`): Inverted inequality `p(o) ≥ 1` -/

/-- **Note 2 counterexample (`3_bays.tex:345`)**:
on a genuine non-degenerate symmetric binary observation distribution `pBool : Bool → ℝ`,
`pBool true = 1 / 2 < 1` (violating `p(o) ≥ 1`), while `-Real.log (pBool true) = Real.log 2 > 0`;
conversely, any scaled function `pScaled : Unit → ℝ` with `pScaled () = 2 > 1` satisfies
`1 ≤ pScaled ()` yet has strictly negative `-Real.log (pScaled ()) < 0`. -/
theorem erratum_3_3_1_counterexample :
    ∃ (pBool : Bool → ℝ) (pScaled : Unit → ℝ),
      IsProbDist pBool ∧ pBool true < 1 ∧ 0 < -Real.log (pBool true) ∧
        1 ≤ pScaled () ∧ -Real.log (pScaled ()) < 0 := by
  let pBool : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  let pScaled : Unit → ℝ := fun _ ↦ 2
  have hpBool : IsProbDist pBool := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [pBool], by simp [pBool]⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨pBool, pScaled, hpBool, by norm_num [pBool], ?_, by norm_num [pScaled], ?_⟩
  · have h : -Real.log (pBool true) = Real.log 2 := by
      dsimp [pBool]
      rw [one_div, Real.log_inv, neg_neg]
    linarith
  · exact neg_lt_zero.mpr hlog2

/-- **Note 2 sharp repair (`VariationalBayes.lean`, `sensorySurprisal_nonneg`)**:
for every discrete probability distribution `p` and observation `o` with `0 < p o`,
`p o ≤ 1` and consequently `0 ≤ -Real.log (p o)`. -/
theorem erratum_3_3_1_repair {O : Type*} [Fintype O] {p : O → ℝ} (hp : IsProbDist p)
    {o : O} (hpo : 0 < p o) :
    p o ≤ 1 ∧ 0 ≤ -Real.log (p o) :=
  sensorySurprisal_nonneg hp hpo

/-! ### 3. Section 3.3.2.2 (`3_bays.tex:487-515`): Active inference EFE -/

/-- **Note 3 counterexample (`3_bays.tex:487-515`, `\label{freeEns}` second equation)**:
on the strictly positive uniform joint probability distribution `pJoint` on `Bool × Bool × Bool`
(`IsProbDist pJoint` and `∀ z, 0 < pJoint z`, with all marginals and conditionals induced strictly
by `pJoint`), the literal `\label{freeEns}` formula `activeInferenceEFE` evaluates to `Real.log 2`,
whereas `-Real.log p(α, ω) = Real.log 4`. -/
theorem erratum_3_3_2_counterexample :
    ∃ (pJoint : Bool × Bool × Bool → ℝ),
      IsProbDist pJoint ∧ (∀ z, 0 < pJoint z) ∧
      let p_act_obs : ℝ := ∑ η : Bool, pJoint (η, false, false)
      let p_cond_joint : Bool → Bool → ℝ := fun η ω ↦
        pJoint (η, ω, false) / ∑ η' : Bool, ∑ ω' : Bool, pJoint (η', ω', false)
      let p_marg_ext_obs : Bool → Bool → ℝ := fun η ω ↦ ∑ α : Bool, pJoint (η, ω, α)
      let p_ext_given_act_obs : Bool → ℝ := fun η ↦ pJoint (η, false, false) / p_act_obs
      0 < p_act_obs ∧
        activeInferenceEFE p_cond_joint p_marg_ext_obs p_ext_given_act_obs ≠
          -Real.log p_act_obs := by
  let pJoint : Bool × Bool × Bool → ℝ := fun _ ↦ (1 : ℝ) / 8
  have hp : IsProbDist pJoint := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [pJoint], by simp [pJoint]⟩
  have hp_pos : ∀ z, 0 < pJoint z := fun _ ↦ by norm_num [pJoint]
  refine ⟨pJoint, hp, hp_pos, ?_⟩
  dsimp only
  have hact : (∑ η : Bool, pJoint (η, false, false)) = (1 : ℝ) / 4 := by
    simp [pJoint]; norm_num
  have hdenom : (∑ η' : Bool, ∑ ω' : Bool, pJoint (η', ω', false)) = (1 : ℝ) / 2 := by
    simp [pJoint]; norm_num
  have hmarg : ∀ η ω : Bool, (∑ α : Bool, pJoint (η, ω, α)) = (1 : ℝ) / 4 := fun η ω ↦ by
    simp [pJoint]; norm_num
  rw [hact]
  refine ⟨by norm_num, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hefe : activeInferenceEFE
      (fun η ω ↦ pJoint (η, ω, false) / ∑ η' : Bool, ∑ ω' : Bool, pJoint (η', ω', false))
      (fun η ω ↦ ∑ α : Bool, pJoint (η, ω, α))
      (fun η ↦ pJoint (η, false, false) / (1 / 4)) = Real.log 2 := by
    rw [activeInferenceEFE_def]
    simp_rw [hdenom, hmarg]
    have hpt : ∀ η ω : Bool,
        (pJoint (η, ω, false) / (1 / 2)) *
          (-Real.log (1 / 4) + Real.log (pJoint (η, false, false) / (1 / 4))) =
        (1 / 4) * Real.log 2 := fun η ω ↦ by
      dsimp [pJoint]
      have hnorm1 : ((1 : ℝ) / 8 / (1 / 2)) = 1 / 4 := by norm_num
      have hnorm2 : ((1 : ℝ) / 8 / (1 / 4)) = 1 / 2 := by norm_num
      rw [hnorm1, hnorm2, one_div (4 : ℝ), one_div (2 : ℝ), Real.log_inv, Real.log_inv, hlog4]
      ring
    simp_rw [hpt]
    simp
    ring
  rw [hefe, one_div (4 : ℝ), Real.log_inv, neg_neg, hlog4]
  linarith

/-- **Note 3 sharp repair (`ActiveInference.lean`, `activeInferenceEFE_fixed_obs_eq_neg_log`)**:
including `α^γ` inside the joint probability and fixing observation `ω^γ` yields
`-Real.log p(α^γ, ω^γ)`. -/
theorem erratum_3_3_2_repair {Ω_extPath : Type*} [Fintype Ω_extPath]
    {p_cond : Ω_extPath → ℝ} {p_act_obs : ℝ}
    (hp_cond : IsProbDist p_cond) (hp_act_obs : 0 < p_act_obs) :
    (∑ η : Ω_extPath, p_cond η * (-Real.log (p_cond η * p_act_obs) + Real.log (p_cond η))) =
      -Real.log p_act_obs :=
  activeInferenceEFE_fixed_obs_eq_neg_log hp_cond hp_act_obs

/-! ### 4. Section 3.3.2.2 (`3_bays.tex:602, 605-611`): Discrete POMDP EFE -/

/-- **Note 4 counterexample (`3_bays.tex:602, 605-611`, `\label{freeEnsDisc}` second equation)**:
on a strictly positive normalized $T = 0$ binary POMDP generative model
(`isProbDist_pomdpGenerativeModel`) with prior `pEta0 = ![3/4, 1/4]`, noisy symmetric sensor
`pObs e () o = if o = e then 3/4 else 1/4`, and strictly positive belief `q_extA` placing `3/4` on
`η 0 = true` and `1/4` on `η 0 = false`, every probability entering `Real.log` is strictly positive
(`∀ z, 0 < q_extA z` and `∀ ω η A, 0 < p_joint ω η A`), yet evaluating the literal
`\label{freeEnsDisc}` formula `discretePomdpEFELiteral` at `ω₀ = (fun _ ↦ false)` differs from
`discretePomdpEFE` by `(1 / 2) * Real.log 3 > 0`. -/
theorem erratum_3_3_2_disc_counterexample :
    ∃ (pAlpha : (Fin 1 → Unit) → ℝ) (pA : Unit → ℝ) (pEta0 : Bool → ℝ)
      (pTrans : Bool → (Fin 1 → Unit) → Bool → ℝ) (pObs : Bool → Unit → Bool → ℝ)
      (q_extA : (Fin 1 → Bool) × Unit → ℝ) (ω₀ : Fin 1 → Bool),
      IsProbDist pAlpha ∧ IsProbDist pA ∧ IsProbDist pEta0 ∧
        (∀ e α, IsProbDist (pTrans e α)) ∧ (∀ e A, IsProbDist (pObs e A)) ∧
        IsProbDist q_extA ∧ (∀ z, 0 < q_extA z) ∧
        let p_joint : (Fin 1 → Bool) → (Fin 1 → Bool) → Unit → ℝ := fun ω η A ↦
          ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω η A α
        let p_int_given_obsA : (Fin 1 → Bool) → Unit → (Fin 1 → Bool) → ℝ := fun ω A x ↦
          p_joint ω x A / ∑ x' : Fin 1 → Bool, p_joint ω x' A
        (∀ ω η A, 0 < p_joint ω η A) ∧ (∀ A, IsProbDist (p_int_given_obsA ω₀ A)) ∧
          discretePomdpEFELiteral q_extA p_int_given_obsA (fun x ω A ↦ p_joint ω x A) ω₀ ≠
            discretePomdpEFE 0 q_extA pObs p_joint := by
  let pAlpha : (Fin 1 → Unit) → ℝ := fun _ ↦ 1
  let pA : Unit → ℝ := fun _ ↦ 1
  let pEta0 : Bool → ℝ := fun b ↦ if b then (3 : ℝ) / 4 else 1 / 4
  let pTrans : Bool → (Fin 1 → Unit) → Bool → ℝ := fun _ _ _ ↦ (1 : ℝ) / 2
  let pObs : Bool → Unit → Bool → ℝ := fun e _ o ↦ if o = e then (3 : ℝ) / 4 else 1 / 4
  let q_extA : (Fin 1 → Bool) × Unit → ℝ := fun z ↦ if z.1 0 = true then (3 : ℝ) / 4 else 1 / 4
  let ω₀ : Fin 1 → Bool := fun _ ↦ false
  let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hpAlpha : IsProbDist pAlpha := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ zero_le_one, by simp [pAlpha]⟩
  have hpA : IsProbDist pA := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ zero_le_one, by simp [pA]⟩
  have hpEta0 : IsProbDist pEta0 := by
    rw [isProbDist_iff]
    exact ⟨fun b ↦ by cases b <;> norm_num [pEta0], by norm_num [pEta0, Fintype.sum_bool]⟩
  have hpTrans : ∀ e α, IsProbDist (pTrans e α) := fun _ _ ↦ by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [pTrans], by simp [pTrans]⟩
  have hpObs : ∀ e A, IsProbDist (pObs e A) := fun e _ ↦ by
    rw [isProbDist_iff]
    refine ⟨fun o ↦ by dsimp [pObs]; split_ifs <;> norm_num, ?_⟩
    cases e <;> norm_num [pObs, Fintype.sum_bool]
  have hq : IsProbDist q_extA := by
    rw [isProbDist_iff]
    refine ⟨fun z ↦ by dsimp [q_extA]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [← Equiv.sum_comp e1.symm]
    norm_num [q_extA, e1, Fintype.sum_bool]
  have hq_pos : ∀ z, 0 < q_extA z := fun z ↦ by dsimp [q_extA]; split_ifs <;> norm_num
  refine ⟨pAlpha, pA, pEta0, pTrans, pObs, q_extA, ω₀,
    hpAlpha, hpA, hpEta0, hpTrans, hpObs, hq, hq_pos, ?_⟩
  dsimp only
  have hpjoint_eq : ∀ (ω η : Fin 1 → Bool) (A : Unit),
      (∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω η A α) =
        pEta0 (η 0) * pObs (η 0) () (ω 0) := fun ω η ⟨⟩ ↦ by
    simp [pomdpGenerativeModel_def, pAlpha, pA]
  have hpjoint_pos : ∀ (ω η : Fin 1 → Bool) (A : Unit),
      0 < ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω η A α := by
    intro ω η A
    rw [hpjoint_eq]
    have h1 : 0 < pEta0 (η 0) := by cases η 0 <;> norm_num [pEta0]
    have h2 : 0 < pObs (η 0) () (ω 0) := by dsimp [pObs]; split_ifs <;> norm_num
    exact mul_pos h1 h2
  have hsum_f : (∑ x' : Fin 1 → Bool,
      ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x' () α) =
      3 / 8 := by
    simp_rw [hpjoint_eq]
    rw [← Equiv.sum_comp e1.symm]
    norm_num [pEta0, pObs, ω₀, e1, Fintype.sum_bool]
  have hpint : ∀ A : Unit, IsProbDist (fun x ↦
      (∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x A α) /
        ∑ x' : Fin 1 → Bool,
          ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x' A α) :=
    fun ⟨⟩ ↦ by
      rw [hsum_f, isProbDist_iff]
      refine ⟨fun x ↦ div_nonneg (hpjoint_pos ω₀ x ()).le (by norm_num), ?_⟩
      rw [← Finset.sum_div, hsum_f, div_self (by norm_num)]
  refine ⟨hpjoint_pos, hpint, ?_⟩
  have hpint_half : ∀ x : Fin 1 → Bool,
      (∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x () α) /
        (3 / 8 : ℝ) = 1 / 2 := fun x ↦ by
    rw [hpjoint_eq]
    cases hx : x 0 <;> norm_num [pEta0, pObs, ω₀]
  have hlit :
      discretePomdpEFELiteral q_extA
          (fun ω A x ↦
            (∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω x A α) /
              ∑ x' : Fin 1 → Bool,
                ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω x' A α)
          (fun x ω A ↦
            ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω x A α)
          ω₀ =
        -Real.log (3 / 16) - finiteShannonEntropy q_extA := by
    rw [discretePomdpEFELiteral_def, finiteShannonEntropy_def]
    have h1 :
        (∑ z : (Fin 1 → Bool) × Unit, ∑ x : Fin 1 → Bool,
          q_extA z *
            ((∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x z.2 α) /
              ∑ x' : Fin 1 → Bool,
                ∑ α : Fin 1 → Unit,
                  pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x' z.2 α) *
            (-Real.log
              (∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x z.2 α)))
        = -Real.log (3 / 16) := by
      have hinner : ∀ z : (Fin 1 → Bool) × Unit,
          (∑ x : Fin 1 → Bool,
            q_extA z *
              ((∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x z.2 α) /
                ∑ x' : Fin 1 → Bool,
                  ∑ α : Fin 1 → Unit,
                    pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x' z.2 α) *
              (-Real.log (∑ α : Fin 1 → Unit,
                pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x z.2 α))) =
          q_extA z * (-Real.log (3 / 16)) := fun ⟨η, ⟨⟩⟩ ↦ by
        have hval : ∀ x : Fin 1 → Bool,
            (∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x () α) =
              3 / 16 := fun x ↦ by
          rw [hpjoint_eq]; cases x 0 <;> norm_num [pEta0, pObs, ω₀]
        simp_rw [hsum_f, hpint_half, hval]
        rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
        ring
      simp_rw [hinner, ← Finset.sum_mul, hq.sum_eq_one, one_mul]
    have h2 :
        (∑ z : (Fin 1 → Bool) × Unit, ∑ x : Fin 1 → Bool,
          q_extA z *
            ((∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x z.2 α) /
              ∑ x' : Fin 1 → Bool,
                ∑ α : Fin 1 → Unit,
                  pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω₀ x' z.2 α) *
            (-Real.log (q_extA z))) =
          -∑ z : (Fin 1 → Bool) × Unit, q_extA z * Real.log (q_extA z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ⟨η, ⟨⟩⟩ _ ↦ ?_
      simp_rw [hsum_f, hpint_half]
      rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
      ring
    rw [h1, h2]
  have href :
      discretePomdpEFE 0 q_extA pObs
          (fun ω η A ↦
            ∑ α : Fin 1 → Unit, pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω η A α) =
        (-Real.log (3 / 16) - (1 / 2) * Real.log 3) - finiteShannonEntropy q_extA := by
    rw [discretePomdpEFE_eq_energy_sub_entropy 0 hpObs]
    congr 1
    rw [Fintype.sum_prod_type]
    have hsum_u : ∀ f : Unit → ℝ, (∑ A : Unit, f A) = f () := fun _ ↦ Fintype.sum_unique _
    simp_rw [hsum_u]
    rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
    have hsum_w : ∀ c : Bool,
        (∑ ω : Fin 1 → Bool,
          q_extA (e1.symm c, ()) * (∏ t : Fin 1, pObs (e1.symm c t) () (ω t)) *
            (-Real.log (∑ α : Fin 1 → Unit,
              pomdpGenerativeModel 0 pAlpha pA pEta0 pTrans pObs ω (e1.symm c) () α))) =
          ∑ b : Bool, q_extA (e1.symm c, ()) * pObs c () b * (-Real.log (pEta0 c * pObs c () b)) :=
      fun c ↦ by
        rw [← Equiv.sum_comp e1.symm]
        refine Finset.sum_congr rfl fun b _ ↦ by
          rw [Fin.prod_univ_one, hpjoint_eq]; rfl
    rw [hsum_w true, hsum_w false, Fintype.sum_bool, Fintype.sum_bool]
    dsimp [e1, q_extA, pObs, pEta0]
    norm_num
    have hlog916 : Real.log ((9 : ℝ) / 16) = Real.log (3 / 16) + Real.log 3 := by
      rw [show (9 : ℝ) / 16 = (3 / 16) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlog116 : Real.log ((1 : ℝ) / 16) = Real.log (3 / 16) - Real.log 3 := by
      rw [show (1 : ℝ) / 16 = (3 / 16) / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    rw [hlog916, hlog116]
    ring
  rw [hlit, href]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- **Note 4 sharp repair (`ActiveInference.lean`, `discretePomdpEFE_eq_energy_sub_entropy`)**:
replacing `x^{0:T}` with observation marginalization `∏ t, pObs (η t) A (ω t)` over future
observations `ω^{0:T}` yields the canonical discrete POMDP Expected Free Energy decomposition. -/
theorem erratum_3_3_2_disc_repair {Ω_obs Ω_ext Θ : Type*}
    [Fintype Ω_obs] [Fintype Ω_ext] [Fintype Θ] (T : ℕ)
    {q_extA : (Fin (T + 1) → Ω_ext) × Θ → ℝ} {pObs : Ω_ext → Θ → Ω_obs → ℝ}
    (hpObs : ∀ e A, IsProbDist (pObs e A))
    (p_joint_obs_ext_A : (Fin (T + 1) → Ω_obs) → (Fin (T + 1) → Ω_ext) → Θ → ℝ) :
    discretePomdpEFE T q_extA pObs p_joint_obs_ext_A =
      (∑ z : (Fin (T + 1) → Ω_ext) × Θ, ∑ ω : Fin (T + 1) → Ω_obs,
          q_extA z * (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) *
            (-Real.log (p_joint_obs_ext_A ω z.1 z.2))) -
        finiteShannonEntropy q_extA :=
  discretePomdpEFE_eq_energy_sub_entropy T hpObs p_joint_obs_ext_A

/-! ### 5. Section 5.1.2 & Theorem 5.1 (`5_IIT_FEP.tex:87, 201`): Inverse temperature `β = -1` -/

/-- **Note 5 counterexample (`5_IIT_FEP.tex:87, 201`)**:
on a strictly positive non-uniform stochastic transition matrix `P : Matrix Bool (Bool × Bool) ℝ`
(`IsStochasticMatrix P` and `∀ x vw, 0 < P x vw`),
(a) the properly normalized Gibbs distribution at `β = -1` with energy `-Real.log (P false ·)`
evaluates to `3 / 8 ≠ 1 / 8 = P false (true, true)`; and
(b) the properly normalized Gibbs distribution at `β = -1` with energy `derivedPriorEnergy P true`
evaluates to `1 / 4 ≠ 3 / 4 = derivedPrior P Finset.univ true false`. -/
theorem erratum_5_1_2_counterexample :
    ∃ (P : Matrix Bool (Bool × Bool) ℝ),
      IsStochasticMatrix P ∧ (∀ x vw, 0 < P x vw) ∧
        (∀ x, 0 < outputMarginalProb P x true) ∧
        Real.exp (-((-1 : ℝ) * (-Real.log (P false (true, true))))) /
          (∑ vw : Bool × Bool, Real.exp (-((-1 : ℝ) * (-Real.log (P false vw))))) ≠
          P false (true, true) ∧
        Real.exp (-((-1 : ℝ) * derivedPriorEnergy P true false)) /
          (∑ x : Bool, Real.exp (-((-1 : ℝ) * derivedPriorEnergy P true x))) ≠
          derivedPrior P Finset.univ true false := by
  let P : Matrix Bool (Bool × Bool) ℝ := fun x vw ↦
    if x = false then (if vw.1 = true then (1 : ℝ) / 8 else 3 / 8)
    else (if vw.1 = true then (3 : ℝ) / 8 else 1 / 8)
  have hP_pos : ∀ x vw, 0 < P x vw := fun x vw ↦ by
    dsimp [P]; split_ifs <;> norm_num
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun x vw ↦ (hP_pos x vw).le, fun x ↦ ?_⟩
    cases x <;> rw [Fintype.sum_prod_type] <;> simp [P] <;> norm_num
  have hPV_false : outputMarginalProb P false true = 1 / 4 := by
    rw [outputMarginalProb_apply, Fintype.sum_bool]
    simp [P]; norm_num
  have hPV_true : outputMarginalProb P true true = 3 / 4 := by
    rw [outputMarginalProb_apply, Fintype.sum_bool]
    simp [P]; norm_num
  have hPV_pos : ∀ x, 0 < outputMarginalProb P x true := fun x ↦ by
    cases x <;> [rw [hPV_false]; rw [hPV_true]] <;> norm_num
  refine ⟨P, hP, hP_pos, hPV_pos, ?_, ?_⟩
  · have hterm : ∀ vw : Bool × Bool,
        Real.exp (-((-1 : ℝ) * (-Real.log (P false vw)))) = (P false vw)⁻¹ := fun vw ↦ by
      rw [neg_mul, one_mul, neg_neg, ← Real.log_inv, Real.exp_log (inv_pos.mpr (hP_pos false vw))]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, P, ite_true, ite_false, Bool.false_eq_true]
    norm_num
  · have hh : ∀ x : Bool, condOutputEntropy P true x = Real.log 2 := fun x ↦ by
      rw [condOutputEntropy_def, finiteShannonEntropy_def, Fintype.sum_bool]
      have hcw : ∀ w : Bool, condOutputDist P true x w = 1 / 2 := fun w ↦ by
        rw [condOutputDist_apply]
        cases x
        · rw [hPV_false]; simp [P]; norm_num
        · rw [hPV_true]; simp [P]; norm_num
      simp_rw [hcw, one_div, Real.log_inv]
      ring
    have hexp_pos : ∀ x : Bool,
        Real.exp (-((-1 : ℝ) * derivedPriorEnergy P true x)) = outputMarginalProb P x true / 2 :=
      fun x ↦ by
        rw [neg_mul, one_mul, neg_neg, derivedPriorEnergy_def, hh x,
          Real.exp_sub, Real.exp_log (hPV_pos x), Real.exp_log (by norm_num)]
    have hexp_neg : ∀ x : Bool,
        Real.exp (condOutputEntropy P true x) / outputMarginalProb P x true =
          2 / outputMarginalProb P x true := fun x ↦ by
      rw [hh x, Real.exp_log (by norm_num)]
    simp_rw [hexp_pos]
    rw [derivedPrior_apply, derivedPriorPartition_def]
    simp only [Finset.mem_univ, ite_true, Fintype.sum_bool, hexp_neg, hPV_false, hPV_true,
      hh false]
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num

/-- **Note 5 sharp repair (`MaxCalDeviation.lean`, `derivedPrior_eq_gibbs`)**:
under `β = +1`, both `P(x, ·)` and `μ_d` satisfy exact Gibbs identities
`exp(-(1 * (-log p))) = p` and `μ_d(x) = exp(-(1 * E_d(x))) / κ_d`. -/
theorem erratum_5_1_2_repair {X V_out W_out : Type*} [DecidableEq X] [Fintype W_out]
    (P : Matrix X (V_out × W_out) ℝ) {S : Finset X} (hS : S.Nonempty) {v₀ : V_out}
    (hpos : ∀ x ∈ S, 0 < outputMarginalProb P x v₀) {x : X} (hx : x ∈ S)
    {p : ℝ} (hp : 0 < p) :
    Real.exp (-((1 : ℝ) * (-Real.log p))) = p ∧
      derivedPrior P S v₀ x =
        Real.exp (-((1 : ℝ) * derivedPriorEnergy P v₀ x)) / derivedPriorPartition P S v₀ :=
  ⟨by rw [one_mul, neg_neg, Real.exp_log hp], (derivedPrior_eq_gibbs P hS hpos hx).2.1⟩

/-! ### 6. Section 5.1.3 (`5_IIT_FEP.tex:264`): Reserve inequality `log κ_d ≤ log κ` -/

/-- **Note 6 counterexample (`5_IIT_FEP.tex:264`)**:
on the genuine stochastic matrix `P : Matrix Bool (Bool × Unit) ℝ` placing mass `1 / 4` on
`v = true` and `3 / 4` on `v = false`, `κ_d = 8` whereas `κ ≤ 4`, so
`Real.log (maxCalPartition P) < Real.log (derivedPriorPartition P Finset.univ true)` (disproving
unconditional `log κ_d ≤ log κ`). -/
theorem erratum_5_1_3_counterexample :
    ∃ (P : Matrix Bool (Bool × Unit) ℝ),
      IsStochasticMatrix P ∧ (∀ x, 0 < outputMarginalProb P x true) ∧
        Real.log (maxCalPartition P) <
          Real.log (derivedPriorPartition P Finset.univ true) := by
  let P : Matrix Bool (Bool × Unit) ℝ := fun _ vw ↦
    if vw.1 = true then (1 : ℝ) / 4 else 3 / 4
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun _ vw ↦ by dsimp [P]; split_ifs <;> norm_num, fun _ ↦ ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [P]; norm_num
  have hPV : ∀ x : Bool, outputMarginalProb P x true = 1 / 4 := fun x ↦ by
    rw [outputMarginalProb_apply, Fintype.sum_unique (ι := Unit)]
    simp [P]
  have hPV_pos : ∀ x, 0 < outputMarginalProb P x true := fun x ↦ by rw [hPV x]; norm_num
  have hκ_le : maxCalPartition P ≤ 4 := by
    rw [maxCalPartition_def, Fintype.sum_bool]
    have hrow_le : ∀ x : Bool, Real.exp (rowCondEntropy P x) ≤ 2 := fun x ↦ by
      have hle := rowCondEntropy_le_log_card hP x
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_unique, mul_one, Nat.cast_ofNat]
        at hle
      calc Real.exp (rowCondEntropy P x) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hle
        _ = 2 := Real.exp_log (by norm_num)
    linarith [hrow_le true, hrow_le false]
  have hκd_eq : derivedPriorPartition P Finset.univ true = 8 := by
    rw [derivedPriorPartition_def]
    have hpt : ∀ x : Bool,
        Real.exp (condOutputEntropy P true x) / outputMarginalProb P x true = 4 := fun x ↦ by
      have hh : condOutputEntropy P true x = 0 := by
        rw [condOutputEntropy_def, finiteShannonEntropy_def, Fintype.sum_unique (ι := Unit)]
        have hc : condOutputDist P true x () = 1 := by
          rw [condOutputDist_apply, hPV x]
          simp [P]
        rw [hc]
        simp
      rw [hh, Real.exp_zero, hPV x]
      norm_num
    simp_rw [hpt]
    simp; norm_num
  refine ⟨P, hP, hPV_pos, ?_⟩
  rw [hκd_eq]
  exact Real.log_lt_log (maxCalPartition_pos P) (by linarith)

/-- **Note 6 sharp repair (`MaxCalDeviation.lean`,
`log_derivedPriorPartition_le_log_maxCalPartition`)**: whenever $P_V(x, v_0) = 1$ across a
nonempty support $S$, $\log \kappa_d \le \log \kappa(\bm{P})$. -/
theorem erratum_5_1_3_repair {X V_out W_out : Type*} [Fintype X] [Fintype V_out] [Fintype W_out]
    {P : Matrix X (V_out × W_out) ℝ} (hP : IsStochasticMatrix P) {S : Finset X}
    (hS : S.Nonempty) {v₀ : V_out} (hPV : ∀ x ∈ S, outputMarginalProb P x v₀ = 1) :
    Real.log (derivedPriorPartition P S v₀) ≤ Real.log (maxCalPartition P) :=
  log_derivedPriorPartition_le_log_maxCalPartition hP hS hPV

/-! ### 7. Sections 5.4.1–5.4.3 (`5_IIT_FEP.tex:710, 725-730, 766-770, 808`): CLT discrepancy -/

/-- **Note 7 counterexample (`5_IIT_FEP.tex:710, 725-730, 766-770, 808`)**:
(a) for `T = 1` and positive-definite `S_x = 2 • 1`, `S_b = 1` on `Fin 2`, literal Eq.
`\label{freeEn_clt}` (`cltVFELiteral`) disagrees with `\label{freeEn_clt_psi}` (`cltInfo + ...`)
due to the contradictory determinant exponents `(T + 1)` vs `(T + 1)⁻¹`;
(b) for `T = 1` and positive-definite `S_x = 1` on `Fin 2`, the exact multivariate Gaussian
negative log-density `cltInfoGaussian` of `𝒩(π, (T+1)⁻¹ Σ_x)` disagrees with `\label{info_clt}`
(`cltInfo`) by `-((Fintype.card X : ℝ) / 2) * Real.log (T + 1) = -Real.log 2`. -/
theorem erratum_5_4_counterexample :
    ∃ (S_x S_b : Matrix (Fin 2) (Fin 2) ℝ),
      S_x.PosDef ∧ S_b.PosDef ∧
      cltVFELiteral 1 S_x S_b 0 0 ≠
        cltInfo (1 : ℝ) S_x 0 +
          (1 / 2) * gaussianPrecisionQuadForm S_b 0 +
          (1 / 2) * Real.log S_b.det +
          ((Fintype.card (Fin 2) : ℝ) / 2) * Real.log (2 * Real.pi) ∧
      cltInfoGaussian (1 : ℝ) S_b 0 ≠ cltInfo (1 : ℝ) S_b 0 := by
  let S_x : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let S_b : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hSx_pd : S_x.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hSx_det : S_x.det = 4 := by
    rw [show S_x = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨S_x, S_b, hSx_pd, Matrix.PosDef.one, ?_, ?_⟩
  · rw [cltVFELiteral_def, cltInfo_def, gaussianPrecisionQuadForm_def,
      gaussianPrecisionQuadForm_def]
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero,
      Fintype.card_fin, Nat.cast_ofNat, hSx_det, show S_b.det = 1 by simp [S_b], Real.log_one,
      one_mul, Nat.cast_one]
    have hlog16 : Real.log ((4 : ℝ) ^ (1 + 1)) = 4 * Real.log 2 := by
      rw [show (4 : ℝ) ^ (1 + 1) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    rw [hlog16, hlog4]
    intro heq
    linarith
  · rw [cltInfoGaussian_eq (by norm_num : (0 : ℝ) < (1 : ℝ) + 1)
      (Matrix.PosDef.one : S_b.PosDef), cltInfo_def, gaussianPrecisionQuadForm_def]
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero,
      Fintype.card_fin, Nat.cast_ofNat, show S_b.det = 1 by simp [S_b], Matrix.det_one,
      Real.log_one, show (2 : ℝ) / 2 = 1 by norm_num, one_mul]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    intro heq
    linarith

/-- **Note 7 sharp repair (`AsymptoticRegimes.lean`, `cltInfoGaussian_eq` &
`cltVFEGaussian_eq_cltInfoGaussian_add`)**:
exact Gaussian negative log-density for `𝒩(π, (T+1)⁻¹ Σ_x)` under `0 < T + 1` and
positive-definite covariances decomposes cleanly with determinant term
`\frac{1}{2}\log|\Sigma_x| - \frac{|X|}{2}\log(T+1)`. -/
theorem erratum_5_4_repair {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    {T : ℝ} (hT : 0 < T + 1) {S_x : Matrix X X ℝ} (hS_x : S_x.PosDef)
    {S_b : Matrix B B ℝ} (hS_b : S_b.PosDef) (ε_x : X → ℝ) (ε_b : B → ℝ) :
    cltVFEGaussian T S_x S_b ε_x ε_b =
      cltInfoGaussian T S_x ε_x +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        (1 / 2) * Real.log S_b.det +
        ((Fintype.card B : ℝ) / 2) * Real.log (2 * Real.pi) ∧
      cltInfoGaussian T S_x ε_x =
        ((Fintype.card X : ℝ) / 2) * Real.log (2 * Real.pi) +
          (1 / 2) * Real.log S_x.det -
          ((Fintype.card X : ℝ) / 2) * Real.log (T + 1) +
          ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x :=
  ⟨cltVFEGaussian_eq_cltInfoGaussian_add hT hS_x hS_b ε_x ε_b,
   cltInfoGaussian_eq hT hS_x ε_x⟩

/-! ### 8. Section 5.5.3 (`5_IIT_FEP.tex:1116-1125, 1226`): LDP sign -/

/-- **Note 8 counterexample (`5_IIT_FEP.tex:1116-1125`)**:
on a non-degenerate uniform binary Markov chain (`IsProbDist π`, `IsStochasticMatrix P`, `T = 1`)
and trajectory `γ = ![false, true]`, the trajectory log-probability
`Real.log (markovPathDist 1 π P γ)` is strictly negative (`-Real.log 4 < 0`) whereas
`ldpInfo ρ π ν P 1 ≥ 0` for every valid `(ρ, ν)` and `-Real.log (markovPathDist 1 π P γ) > 0`. -/
theorem erratum_5_5_3_counterexample :
    ∃ (π : Bool → ℝ) (P : Matrix Bool Bool ℝ) (γ : Fin 2 → Bool),
      IsProbDist π ∧ IsStochasticMatrix P ∧
        0 < markovPathDist 1 π P γ ∧ Real.log (markovPathDist 1 π P γ) < 0 ∧
        0 < -Real.log (markovPathDist 1 π P γ) ∧
        ∀ (ρ : Bool → ℝ) (ν : Bool × Bool → ℝ),
          IsProbDist ρ → IsProbDist ν →
          (∀ x, π x = 0 → ρ x = 0) →
          (∀ p, pathEnsemble ρ P p = 0 → ν p = 0) →
          Real.log (markovPathDist 1 π P γ) < ldpInfo ρ π ν P 1 := by
  let π : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  let P : Matrix Bool Bool ℝ := fun _ _ ↦ (1 : ℝ) / 2
  let γ : Fin 2 → Bool := ![false, true]
  have hπ : IsProbDist π := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num [π], by simp [π]⟩
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [P], fun _ ↦ by simp [P]⟩
  have hM : markovPathDist 1 π P γ = 1 / 4 := by
    rw [markovPathDist_def]
    simp [π, P]
    norm_num
  have hlog4 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨π, P, γ, hπ, hP, by rw [hM]; norm_num, by rw [hM, hlog4]; linarith,
    by rw [hM, hlog4]; linarith, fun ρ ν hρ hν hπs hPs ↦ ?_⟩
  have hnn : 0 ≤ ldpInfo ρ π ν P 1 := ldpInfo_nonneg 1 hρ hπ hν hP hπs hPs
  rw [hM, hlog4]
  linarith

/-- **Note 8 sharp repair (`IsingLDP.lean`, `neg_log_markovPathDist_eq_empiricalPairDist` &
`ldpInfo_nonneg`)**:
the trajectory surprisal `-Real.log (markovPathDist T π P γ)` matches the positive sign of
`ldpInfo ρ π ν P T ≥ 0` and decomposes into `-log π(γ₀) - T ∑ ν^T log P`. -/
theorem erratum_5_5_3_repair {X : Type*} [Fintype X] [DecidableEq X] {T : ℕ} (hT : 0 < T)
    {ρ π : X → ℝ} {ν : X × X → ℝ} {P : Matrix X X ℝ} (γ : Fin (T + 1) → X)
    (hρ : IsProbDist ρ) (hπ : IsProbDist π) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    (hπ_supp : ∀ x, π x = 0 → ρ x = 0) (hP_supp : ∀ p, pathEnsemble ρ P p = 0 → ν p = 0)
    (hπ0 : 0 < π (γ 0)) (hPt : ∀ t : Fin T, 0 < P (γ t.castSucc) (γ t.succ)) :
    -Real.log (markovPathDist T π P γ) =
        -Real.log (π (γ 0)) -
          (T : ℝ) * ∑ p : X × X, empiricalPairDist T γ p * Real.log (P p.1 p.2) ∧
      0 ≤ ldpInfo ρ π ν P T :=
  ⟨neg_log_markovPathDist_eq_empiricalPairDist hT γ hπ0 hPt,
   ldpInfo_nonneg T hρ hπ hν hP hπ_supp hP_supp⟩

/-! ### 9. Section 5.5.4 (`5_IIT_FEP.tex:1178-1203`): LDP normalization -/

/-- Dimension identity explaining `5_IIT_FEP.tex:1180`: for `n ≥ 1` binary neurons with
`|L| = 2^(2n)` synaptic parameters and `|B| = 2^n` bias parameters, the Gaussian normalization
coefficient `(|L| + |B|) / 2` equals `2^(n - 1) * (2^n + 1)` rather than
`2^(n - 1) * (2^n - 1)`. -/
theorem erratum_5_5_4_dim_identity {n : ℕ} (hn : 1 ≤ n) :
    (((2 : ℝ) ^ (2 * n) + (2 : ℝ) ^ n) / 2) = (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  rw [show 2 * (1 + k) = (k + k) + 2 by ring, pow_add, pow_add]
  ring

/-- **Note 9 counterexample (`5_IIT_FEP.tex:1178-1203`)**:
for an `n = 1` binary neuronal network (`X = Bool`, `|X| = 2`, `L = Bool × Bool`, `B = Bool`)
with positive-definite covariances `S_w = 1`, `S_b = 1` and uniform stochastic chain `(ρ, π, P)`,
literal `ldpVFE 1` evaluates to `Real.log (2 * Real.pi)`, whereas the exact Gaussian free energy
`ldpVFEGaussian` evaluates to `3 * Real.log (2 * Real.pi)`. -/
theorem erratum_5_5_4_counterexample :
    ∃ (S_w : Matrix (Bool × Bool) (Bool × Bool) ℝ) (S_b : Matrix Bool Bool ℝ)
      (ρ π : Bool → ℝ) (P : Matrix Bool Bool ℝ),
      S_w.PosDef ∧ S_b.PosDef ∧ IsProbDist ρ ∧ IsProbDist π ∧ IsStochasticMatrix P ∧
        ldpVFE 1 S_w S_b 0 0 ρ π (pathEnsemble ρ P) P 0 ≠
          ldpVFEGaussian S_w S_b 0 0 ρ π (pathEnsemble ρ P) P 0 := by
  let S_w : Matrix (Bool × Bool) (Bool × Bool) ℝ := 1
  let S_b : Matrix Bool Bool ℝ := 1
  let ρ : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  let π : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  let P : Matrix Bool Bool ℝ := fun _ _ ↦ (1 : ℝ) / 2
  have hρ : IsProbDist ρ := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [ρ], by simp [ρ]⟩
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [P], fun _ ↦ by simp [P]⟩
  have hldp : ldpInfo ρ π (pathEnsemble ρ P) P 0 = 0 := by
    rw [ldpInfo_def, Nat.cast_zero, zero_mul, add_zero]
    exact discreteKLDiv_self ρ
  have hlogpi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨S_w, S_b, ρ, π, P, Matrix.PosDef.one, Matrix.PosDef.one, hρ, hρ, hP, ?_⟩
  rw [ldpVFE_def, ldpVFEGaussian_eq (Matrix.PosDef.one : S_w.PosDef)
      (Matrix.PosDef.one : S_b.PosDef), ldpRegularizer_def, gaussianPrecisionQuadForm_def,
    gaussianPrecisionQuadForm_def, hldp]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero,
    show S_w.det = 1 by simp [S_w], show S_b.det = 1 by simp [S_b], one_mul, Real.log_one,
    Nat.sub_self, pow_zero, pow_one, Fintype.card_prod, Fintype.card_bool]
  norm_num
  linarith

/-- **Note 9 sharp repair (`IsingLDP.lean`, `ldpVFEGaussian_eq`)**:
exact Gaussian negative log-density normalization under positive-definite covariances
replaces `2^(n-1)(2^n - 1)` with `(|L| + |B|) / 2` (`2^(n-1)(2^n + 1)` when `|L| = 2^(2n)` and
`|B| = 2^n` for `n ≥ 1`). -/
theorem erratum_5_5_4_repair {X L B : Type*} [Fintype X] [Fintype L] [DecidableEq L]
    [Fintype B] [DecidableEq B] {S_w : Matrix L L ℝ} {S_b : Matrix B B ℝ}
    (hS_w : S_w.PosDef) (hS_b : S_b.PosDef)
    (ε_w : L → ℝ) (ε_b : B → ℝ) (ρ π : X → ℝ) (ν : X × X → ℝ) (P : Matrix X X ℝ) (T : ℕ) :
    ldpVFEGaussian S_w S_b ε_w ε_b ρ π ν P T =
      ldpRegularizer S_w S_b ε_w ε_b +
        ldpInfo ρ π ν P T +
        ((((Fintype.card L : ℝ) + (Fintype.card B : ℝ)) / 2) * Real.log (2 * Real.pi) +
          (1 / 2) * Real.log (S_w.det * S_b.det)) :=
  ldpVFEGaussian_eq hS_w hS_b ε_w ε_b ρ π ν P T

/-! ### 10. Section 6.2.4 (`6_complexity.tex:295, 386`): Figure 6.1 values -/

/-- **Note 10 counterexample (`6_complexity.tex:295, 386`)**:
on the 5-vertex Figure 6.1 benchmark graph `fig6AdjMatrix` (`Fin 5` index `4` = paper node `5`,
index `0` = paper node `1`), the adjacency row sum at hub vertex `4` (including its self-loop
`fig6AdjMatrix 4 4 = 1`) is `5 ≠ 4` (contradicting the caption `d(5) = 4` on line 295), and the
GRW stationary occupancy ratio is `5 ≠ 6` (contradicting `6 = π_GRW(5) / π_GRW(1)` on line 386). -/
theorem erratum_6_2_4_counterexample :
    fig6AdjMatrix.IsSymm ∧
      (∀ i j, fig6AdjMatrix i j = 0 ∨ fig6AdjMatrix i j = 1) ∧
      adjDegree fig6AdjMatrix 4 ≠ 4 ∧
      grwStationary fig6AdjMatrix 4 / grwStationary fig6AdjMatrix 0 ≠ 6 := by
  refine ⟨fig6AdjMatrix_isSymm, fig6AdjMatrix_zero_or_one, ?_, ?_⟩
  · rw [adjDegree_fig6AdjMatrix]
    norm_num
  · rw [grwStationary_fig6_ratio_four_zero]
    norm_num

/-- **Note 10 sharp repair (`ComplexityScaling.lean`)**:
on `fig6AdjMatrix`, the hub degree is `adjDegree fig6AdjMatrix 4 = 5`, the GRW hub-to-leaf ratio is
`5`, and the MERW localization increase `5 < 6 + 4√2` holds strictly. -/
theorem erratum_6_2_4_repair :
    adjDegree fig6AdjMatrix 4 = 5 ∧
      grwStationary fig6AdjMatrix 4 / grwStationary fig6AdjMatrix 0 = 5 ∧
      grwStationary fig6AdjMatrix 4 / grwStationary fig6AdjMatrix 0 <
        merwStationary fig6Eigenvector 4 / merwStationary fig6Eigenvector 0 := by
  have hdeg4 : adjDegree fig6AdjMatrix 4 = 5 := by
    rw [adjDegree_fig6AdjMatrix]; rfl
  refine ⟨hdeg4, grwStationary_fig6_ratio_four_zero, ?_⟩
  obtain ⟨h1, h2⟩ := fig6_localization_ratio_gt
  exact lt_trans h1 h2

/-! ### 11. Section 6.4 (`6_complexity.tex:702-704`): Star graph `O(-log N)` bound sign -/

/-- **Note 11 counterexample (`6_complexity.tex:702-704`)**:
for any `N ≥ 2`, the hub-looped undirected star graph `loopedStarAdj N` is symmetric,
`{0, 1}`-valued, satisfies the exact degree dichotomy `d(i) ∈ {1, N}`, and achieves mean degree
`m₀ = 2 - 1 / N` (`6_complexity.tex:701-704`), yet for every `C > 0`:
`C * (-Real.log N) < 0 = ψ_GRW < ψ_MERW ≤ 2 * Real.log N`,
disproving the `O(-log N)` bound sign in `6_complexity.tex:703`. -/
theorem erratum_6_4_counterexample {N : ℕ} (hN : 2 ≤ N) :
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    let A := loopedStarAdj N
    let lam := loopedStarEigenvalue N
    let v := loopedStarEigenvector N
    let P_merw := merwMatrix A lam v
    A.IsSymm ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, adjDegree A i = 1 ∨ adjDegree A i = (N : ℝ)) ∧
      (∑ i : Fin N, adjDegree A i) / (N : ℝ) = 2 - 1 / (N : ℝ) ∧
      stochasticInfo (grwStationary A) (grwMatrix A) = 0 ∧
      0 < stochasticInfo (merwStationary v) P_merw ∧
      stochasticInfo (merwStationary v) P_merw ≤ 2 * Real.log (N : ℝ) ∧
      ∀ C : ℝ, 0 < C →
        C * (-Real.log (N : ℝ)) < 0 ∧
          C * (-Real.log (N : ℝ)) < stochasticInfo (merwStationary v) P_merw := by
  have h1 : 1 ≤ N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, h1⟩⟩
  have hN1gt : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  obtain ⟨hpos, hle⟩ := loopedStarMerw_stochasticInfo_bounds hN
  refine ⟨loopedStarAdj_isSymm N, loopedStarAdj_zero_or_one N,
    loopedStarAdj_degree_dichotomy h1, loopedStarAdj_mean_degree h1,
    stochasticInfo_grw_loopedStarAdj h1, hpos, hle, fun C hC ↦ ?_⟩
  have hneg : C * (-Real.log (N : ℝ)) < 0 := neg_log_mul_lt_zero_of_one_lt hC hN1gt
  exact ⟨hneg, lt_trans hneg hpos⟩

/-- **Note 11 sharp repair (`ComplexityScaling.lean` & `Basic.lean`)**:
the hub-looped star graph `loopedStarAdj N` (`N ≥ 2`) has mean degree `2 - 1 / N` and MERW MaxCal
deviation in the positive `O(log N)` interval `(0, 2 log N]`, the simple star graph `looplessStarAdj
N` (`K_{1, N-1}`) has mean degree `2 - 2 / N`, and `0 ≤ stochasticInfo ρ P` universally. -/
theorem erratum_6_4_repair {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {N : ℕ} (hN : 2 ≤ N) {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    (∑ i : Fin N, adjDegree (loopedStarAdj N) i) / (N : ℝ) = 2 - 1 / (N : ℝ) ∧
      (∑ i : Fin N, adjDegree (looplessStarAdj N) i) / (N : ℝ) = 2 - 2 / (N : ℝ) ∧
      0 < stochasticInfo (merwStationary (loopedStarEigenvector N))
        (merwMatrix (loopedStarAdj N) (loopedStarEigenvalue N) (loopedStarEigenvector N)) ∧
      stochasticInfo (merwStationary (loopedStarEigenvector N))
        (merwMatrix (loopedStarAdj N) (loopedStarEigenvalue N) (loopedStarEigenvector N)) ≤
        2 * Real.log (N : ℝ) ∧
      0 ≤ stochasticInfo ρ P := by
  have h1 : 1 ≤ N := by omega
  obtain ⟨hpos, hle⟩ := loopedStarMerw_stochasticInfo_bounds hN
  exact ⟨loopedStarAdj_mean_degree h1, looplessStarAdj_mean_degree hN, hpos, hle,
    stochasticInfo_nonneg hρ hP⟩

/-! ### 12. Section 3.1 (`3_bays.tex:52-77`): Second-order Taylor quadratic coefficient -/

open Asymptotics in
/-- **Note 12 counterexample (`3_bays.tex:52-77`)**:
for `ℓ : ℝ → ℝ := fun x ↦ x ^ 2` (`ContDiff ℝ 2 ℓ`) expanded around `x₀ = 0`, the literal
coefficient-`1` quadratic approximation evaluates to `2 ≠ 1 = ℓ 1` at `x = 1`, and its remainder
is not `o((x - 0) ^ 2)` as `x → 0`. -/
theorem erratum_3_1_taylor_counterexample :
    let ℓ : ℝ → ℝ := fun x ↦ x ^ 2
    ContDiff ℝ 2 ℓ ∧
      ℓ 1 ≠ ℓ 0 + deriv ℓ 0 * (1 - 0) + deriv (deriv ℓ) 0 * (1 - 0) ^ 2 ∧
      ¬ ((fun x ↦ ℓ x - (ℓ 0 + deriv ℓ 0 * (x - 0) + deriv (deriv ℓ) 0 * (x - 0) ^ 2))
          =o[nhds 0] (fun x ↦ (x - 0) ^ 2)) := by
  let ℓ : ℝ → ℝ := fun x ↦ x ^ 2
  have hℓ : ContDiff ℝ 2 ℓ := contDiff_id.pow 2
  have hderiv : deriv ℓ = fun x : ℝ ↦ 2 * x := by
    ext x
    simp [ℓ]
  have hderiv0 : deriv ℓ 0 = 0 := by simp [hderiv]
  have hdderiv0 : deriv (deriv ℓ) 0 = 2 := by
    rw [hderiv]
    simp
  refine ⟨hℓ, ?_, ?_⟩
  · norm_num [ℓ, hderiv0, hdderiv0]
  · intro ho
    have hTaylor := taylor_second_order_1d (x₀ := (0 : ℝ)) hℓ
    have hdiff := hTaylor.sub ho
    have hsq :
        (fun x : ℝ ↦
          (ℓ x - (ℓ 0 + deriv ℓ 0 * (x - 0) + (1 / 2) * deriv (deriv ℓ) 0 * (x - 0) ^ 2)) -
            (ℓ x - (ℓ 0 + deriv ℓ 0 * (x - 0) + deriv (deriv ℓ) 0 * (x - 0) ^ 2))) =
          fun x : ℝ ↦ (x - 0) ^ 2 := by
      ext x
      rw [hdderiv0]
      ring
    rw [hsq] at hdiff
    have hbound := (Asymptotics.isLittleO_iff.mp hdiff) (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound
    let x : ℝ := min (δ / 2) 1
    have hx_pos : 0 < x := lt_min (half_pos hδ) one_pos
    have hx_lt : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hle := hball hx_lt
    simp only [sub_zero, Real.norm_eq_abs, abs_sq] at hle
    have hxsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    linarith

open Asymptotics in
/-- **Note 12 sharp repair (`VariationalBayes.lean`, `taylor_second_order_1d` &
`taylor_second_order_joint`)**:
including the exact `(1 / 2)` coefficient on the second-order term yields an `o((x - x₁)^2)`
remainder in 1D and an `o(‖z - (x₀, o₀)‖^2)` remainder in multivariable joint space. -/
theorem erratum_3_1_taylor_repair {E_X E_O : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [NormedAddCommGroup E_O] [NormedSpace ℝ E_O]
    {ℓ₁ : ℝ → ℝ} {x₁ : ℝ} (hℓ₁ : ContDiff ℝ 2 ℓ₁)
    {ℓ₂ : E_X × E_O → ℝ} {x₀ : E_X} {o₀ : E_O} (hℓ₂ : ContDiff ℝ 2 ℓ₂) :
    ((fun x ↦ ℓ₁ x - (ℓ₁ x₁ + deriv ℓ₁ x₁ * (x - x₁) +
      (1 / 2) * deriv (deriv ℓ₁) x₁ * (x - x₁) ^ 2)) =o[nhds x₁] fun x ↦ (x - x₁) ^ 2) ∧
      ((fun z : E_X × E_O ↦ ℓ₂ z - (ℓ₂ (x₀, o₀) + fderiv ℝ ℓ₂ (x₀, o₀) (z - (x₀, o₀)) +
        (1 / 2) * fderiv ℝ (fderiv ℝ ℓ₂) (x₀, o₀) (z - (x₀, o₀)) (z - (x₀, o₀)))) =o[
          nhds (x₀, o₀)] fun z ↦ ‖z - (x₀, o₀)‖ ^ 2) :=
  ⟨taylor_second_order_1d hℓ₁, taylor_second_order_joint hℓ₂⟩

/-! ### 13. Section 4.1.1 (`4_info_dev.tex:78`): Product index range `t = 1..T` -/

/-- **Note 13 counterexample (`4_info_dev.tex:78`)**:
for `T = 1`, `X = Bool`, uniform `ρ : Bool → ℝ := fun _ ↦ 1 / 2` (`IsProbDist ρ`), and
identity transition `P : Matrix Bool Bool ℝ := 1` (`IsStochasticMatrix P`), summing the literal
`t = 1..T` product `ρ (γ 0) * ∏ t : Fin T, P (γ t.succ.castSucc) (γ t.succ.succ)` over
`γ : Fin (T + 2) → Bool` gives `2 ≠ 1`, violating `IsProbDist`. -/
theorem erratum_4_1_1_counterexample :
    let T : ℕ := 1
    let ρ : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
    let P : Matrix Bool Bool ℝ := 1
    let literalDist : (Fin (T + 2) → Bool) → ℝ := fun γ ↦
      ρ (γ 0) * ∏ t : Fin T, P (γ t.succ.castSucc) (γ t.succ.succ)
    IsProbDist ρ ∧ IsStochasticMatrix P ∧
      (∑ γ : Fin (T + 2) → Bool, literalDist γ) = 2 ∧
      (∑ γ : Fin (T + 2) → Bool, literalDist γ) ≠ 1 ∧
      ¬ IsProbDist literalDist := by
  let T : ℕ := 1
  let ρ : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  let P : Matrix Bool Bool ℝ := 1
  let literalDist : (Fin (T + 2) → Bool) → ℝ := fun γ ↦
    ρ (γ 0) * ∏ t : Fin T, P (γ t.succ.castSucc) (γ t.succ.succ)
  have hρ : IsProbDist ρ := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [ρ], by simp [ρ]⟩
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j <;> simp [P, hij]
    · cases i <;> simp [P]
  let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1, f 2)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum : (∑ γ : Fin (T + 2) → Bool, literalDist γ) = 2 := by
    change (∑ γ : Fin 3 → Bool, literalDist γ) = 2
    rw [← Equiv.sum_comp e3.symm]
    simp_rw [Fintype.sum_prod_type]
    have heval : ∀ b0 b1 b2 : Bool,
        literalDist (e3.symm (b0, b1, b2)) =
          ((1 : ℝ) / 2) * (if b1 = b2 then 1 else 0) := fun b0 b1 b2 ↦ by
      simp [literalDist, T, ρ, P, e3, Matrix.one_apply]
    simp_rw [heval, Fintype.sum_bool]
    norm_num
  refine ⟨hρ, hP, hsum, by rw [hsum]; norm_num, fun hdist ↦ ?_⟩
  have h1 : (∑ γ : Fin (T + 2) → Bool, literalDist γ) = 1 := hdist.sum_eq_one
  linarith

/-- **Note 13 sharp repair (`DynamicBayesianNetworks.lean`, `isProbDist_dbnPathDist`)**:
indexing the Markov transitions over `t = 0..T - 1` (`t : Fin T`) on `Fin (T + 1) → X` makes
`dbnPathDist T ρ P` a normalized probability distribution on `(T + 1)`-state trajectories. -/
theorem erratum_4_1_1_repair {X : Type*} [Fintype X] (T : ℕ) {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsProbDist (dbnPathDist T ρ P) ∧
      (∑ γ : Fin (T + 1) → X, ρ (γ 0) * ∏ t : Fin T, P (γ t.castSucc) (γ t.succ)) = 1 :=
  ⟨isProbDist_dbnPathDist T hρ hP,
    by simpa [dbnPathDist_def] using (isProbDist_dbnPathDist T hρ hP).sum_eq_one⟩

/-! ### 14. Section 5.1.4 (`5_IIT_FEP.tex:325`):
Parenthetical `= ρ P` -/

/-- **Note 14 counterexample (`5_IIT_FEP.tex:325`)**:
for the uniform product distribution `ρ := prodDist (fun _ : Bool ↦ 1 / 2) (fun _ : Bool ↦ 1 / 2)`
and deterministic copy-first-coordinate transition `P x y = if y.1 = x.1 ∧ y.2 = x.1 then 1 else 0`,
`outputMarginal ρ P (true, false) = 0 ≠ 1 / 4 = outputMarginal ρ (partitionedMatrix ρ P)
(true, false)`. -/
theorem erratum_5_1_4_counterexample :
    let ρ : Bool × Bool → ℝ :=
      prodDist (fun _ : Bool ↦ (1 : ℝ) / 2) (fun _ : Bool ↦ (1 : ℝ) / 2)
    let P : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
      fun x y ↦ if y.1 = x.1 ∧ y.2 = x.1 then 1 else 0
    IsProbDist ρ ∧ IsStochasticMatrix P ∧
      outputMarginal ρ P (true, false) = 0 ∧
      outputMarginal ρ (partitionedMatrix ρ P) (true, false) = 1 / 4 ∧
      outputMarginal ρ P (true, false) ≠
        outputMarginal ρ (partitionedMatrix ρ P) (true, false) := by
  let ρ₁ : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  let ρ : Bool × Bool → ℝ := prodDist ρ₁ ρ₁
  let P : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
    fun x y ↦ if y.1 = x.1 ∧ y.2 = x.1 then 1 else 0
  have hρ₁ : IsProbDist ρ₁ := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [ρ₁], by simp [ρ₁]⟩
  have hρ : IsProbDist ρ := isProbDist_prodDist hρ₁ hρ₁
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun x y ↦ by dsimp [P]; split_ifs <;> norm_num, fun x ↦ ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, P]
    cases x.1 <;> norm_num
  have hout : outputMarginal ρ P (true, false) = 0 := by
    rw [outputMarginal_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hP0 : P x (true, false) = 0 := by
      dsimp [P]
      rw [ite_eq_right_iff.mpr]
      intro ⟨h1, h2⟩
      exact False.elim (Bool.false_ne_true (h2.trans h1.symm))
    rw [hP0, mul_zero]
  have hout_part : outputMarginal ρ (partitionedMatrix ρ P) (true, false) = 1 / 4 := by
    rw [show ρ = prodDist ρ₁ ρ₁ from rfl,
      outputMarginal_partitionedMatrix_prodDist hρ₁ hρ₁ P true false,
      fstMarginal_apply, sndMarginal_apply]
    have hfst : (∑ y₂ : Bool, outputMarginal (prodDist ρ₁ ρ₁) P (true, y₂)) = 1 / 2 := by
      simp_rw [outputMarginal_apply, Fintype.sum_bool, Fintype.sum_prod_type, prodDist_apply]
      norm_num [ρ₁, P]
    have hsnd : (∑ y₁ : Bool, outputMarginal (prodDist ρ₁ ρ₁) P (y₁, false)) = 1 / 2 := by
      simp_rw [outputMarginal_apply, Fintype.sum_bool, Fintype.sum_prod_type, prodDist_apply]
      norm_num [ρ₁, P]
    rw [hfst, hsnd]
    norm_num
  refine ⟨hρ, hP, hout, hout_part, ?_⟩
  rw [hout, hout_part]
  norm_num

/-- **Note 14 sharp repair (`PartitionedNetworks.lean`,
`outputMarginal_partitionedMatrix_prodDist` & `partitionedMatrix_tensorMatrix`)**:
under a product input `ρ = prodDist ρ₁ ρ₂`, the partitioned output marginal always factorizes as
`(ρ P)₁ ⊗ (ρ P)₂`, and agrees identically with `ρ P` when `P = tensorMatrix P₁ P₂` factorizes
across the partition. -/
theorem erratum_5_1_4_repair {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ₁ : X₁ → ℝ} {ρ₂ : X₂ → ℝ} (hρ₁ : IsProbDist ρ₁) (hρ₂ : IsProbDist ρ₂)
    (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ)
    {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) (y₁ : Y₁) (y₂ : Y₂) :
    outputMarginal (prodDist ρ₁ ρ₂) (partitionedMatrix (prodDist ρ₁ ρ₂) P) (y₁, y₂) =
        fstMarginal (outputMarginal (prodDist ρ₁ ρ₂) P) y₁ *
          sndMarginal (outputMarginal (prodDist ρ₁ ρ₂) P) y₂ ∧
      outputMarginal (prodDist ρ₁ ρ₂)
          (partitionedMatrix (prodDist ρ₁ ρ₂) (tensorMatrix P₁ P₂)) (y₁, y₂) =
        outputMarginal (prodDist ρ₁ ρ₂) (tensorMatrix P₁ P₂) (y₁, y₂) ∧
      outputMarginal (prodDist ρ₁ ρ₂) (tensorMatrix P₁ P₂) (y₁, y₂) =
        outputMarginal ρ₁ P₁ y₁ * outputMarginal ρ₂ P₂ y₂ := by
  refine ⟨outputMarginal_partitionedMatrix_prodDist hρ₁ hρ₂ P y₁ y₂, ?_, ?_⟩
  · rw [partitionedMatrix_tensorMatrix (isProbDist_prodDist hρ₁ hρ₂) hP₁ hP₂]
  · rw [outputMarginal_apply, Fintype.sum_prod_type]
    simp_rw [prodDist_apply, tensorMatrix_apply]
    rw [outputMarginal_apply, outputMarginal_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ by ring

end CompiledSourceNotes

end Papers.arxiv_2605_12536

end

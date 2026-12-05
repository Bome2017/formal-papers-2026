module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh Chau Le, Thi My Kieu Tran, "A phase
   field model of coupled crack and dislocations: emission, blunting, and the necessity of
   dissipative toughening", arXiv:2608.04781 (v1), https://arxiv.org/abs/2608.04781v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04781.VariationalModel
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Method, Verification Certificates, and Zero Dissipative Toughening

Formalization of Section 4 (alternate minimization under damage irreversibility, block convexity,
ADMM splitting, soft-thresholding optimality, and micro-stress KKT conditions), Section 6.3
(thermodynamic energy-rate decomposition and zero dissipative toughening in the dissipationless
limit), and Appendix B (AT2 equipartition diagnostic, primal-gap energy bound, finite-slack
monotonicity assertion, and shielding lower bound) from `arXiv:2608.04781v1` under standard Lean
axioms.

## Source correspondence (`PCD_F.tex`)

- `\label{sec:num-stag}`, `\eqref{eq:irrev}`, B.4: `IrreversibleDamage`, `alternateMin_step_le`,
  `alternateMin_seq_le`, `alternateMin_slack_check`, `elasticEnergyDensity_convexOn`,
  `dislocEnergyDensity_convexOn`, `blockA_pointwise_convexOn`, `blockB_alpha_strictConvexOn`.
- `\label{sec:num-admm}`, `\eqref{eq:admm-L}`, `\eqref{eq:admm-it}`, `\label{app:duality}`:
  `smoothSlipEnergy`, `augmentedLagrangian`, `admmXiIntegrand`, `admmXiUpdate`, `admmDualUpdate`,
  `admmXiIntegrand_eq_proximal`, `admmXiIntegrand_le_forall_iff_eq_admmXiUpdate`,
  `augmentedLagrangian_xiUpdate_le`, `admm_fixedPoint_microstress_iff`,
  `admm_fixedPoint_microstress_sign`, `admm_fixedPoint_sSup_ratio_eq_one`.
- `\label{sec:num-cert}`, `\label{app:certificates}` (B.2, B.3, B.6): `localFractureEnergy`,
  `gradFractureEnergy`, `equipartitionRatio`, `intervalIntegral_at2Profile_local`,
  `intervalIntegral_at2Profile_grad`, `integral_at2Profile_fractureEnergy`,
  `integral_at2Profile_equipartitionRatio`, `primalGap`, `primalGapEnergyBound`,
  `abs_dislocEnergyDensity_sub_le`, `abs_integral_dislocEnergyDensity_sub_le`,
  `energyReleaseRate`, `shieldingIncrement`, `shieldingIncrement_ge_of_no_initiation`.
- `\label{sec:coupled-null}`, `\eqref{eq:null}`: `elasticEnergy`, `dislocEnergy`,
  `fractureEnergy`, `coupledEnergy`, `coupledEnergy_eq_add`, `coupledEnergy_hasDerivAt`,
  `dislocEnergy_translate_eq`, `hasDerivAt_dislocEnergy_traveling`, `dissipatedResistance`,
  `zero_dissipative_toughening`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Interval

namespace Papers.arxiv_2608_04781

/-! ### 1. Alternate Minimization and Block Convexity -/

section AlternateMinimization

/-- Pointwise damage irreversibility $\alpha_{\mathrm{prev}} \le \alpha \le 1$ on $\Omega$
(`eq:irrev`); slip $\beta$ carries no irreversibility constraint. -/
def IrreversibleDamage (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α_prev α : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x ∈ Ω, α_prev x ≤ α x ∧ α x ≤ 1

lemma irreversibleDamage_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α_prev α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IrreversibleDamage Ω α_prev α ↔ ∀ x ∈ Ω, α_prev x ≤ α x ∧ α x ≤ 1 := by
  rw [IrreversibleDamage]

/-- Reflexivity of `IrreversibleDamage` whenever $\alpha \le 1$ on $\Omega$. -/
theorem irreversibleDamage_self {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α : EuclideanSpace ℝ (Fin 2) → ℝ} (hα : ∀ x ∈ Ω, α x ≤ 1) :
    IrreversibleDamage Ω α α := fun x hx ↦ ⟨le_rfl, hα x hx⟩

/-- Transitivity of damage irreversibility across loading steps. -/
theorem irreversibleDamage_trans {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α₀ α₁ α₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h01 : IrreversibleDamage Ω α₀ α₁) (h12 : IrreversibleDamage Ω α₁ α₂) :
    IrreversibleDamage Ω α₀ α₂ := fun x hx ↦ ⟨le_trans (h01 x hx).1 (h12 x hx).1, (h12 x hx).2⟩

section Staggered
variable (lam mu eta φ qc c2 Gc ell : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
  (Ω : Set (EuclideanSpace ℝ (Fin 2)))

/-- **Staggered Alternate Minimization Monotonicity**:
Block A minimizes $J$ over $(\mathbf{u}, \beta)$ at frozen $\alpha_{\mathrm{prev}}$ and Block B
minimizes $J$ over irreversible $\alpha \in [\alpha_{\mathrm{prev}}, 1]$ at frozen
$(\mathbf{u}_{\mathrm{new}}, \beta_{\mathrm{new}})$, yielding $J_{\mathrm{new}} \le
J_{\mathrm{prev}}$. -/
theorem alternateMin_step_le
    {AdmUB : Set ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) → ℝ))}
    {AdmA : Set (EuclideanSpace ℝ (Fin 2) → ℝ)}
    {u_prev u_new : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {β_prev β_new α_prev α_new : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hprevUB : (u_prev, β_prev) ∈ AdmUB) (hprevA : α_prev ∈ AdmA)
    (hprev_le : ∀ x ∈ Ω, α_prev x ≤ 1)
    (hminA : ∀ p ∈ AdmUB,
      totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u_new β_new α_prev ≤
        totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω p.1 p.2 α_prev)
    (hminB : ∀ α ∈ AdmA, IrreversibleDamage Ω α_prev α →
      totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u_new β_new α_new ≤
        totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u_new β_new α) :
    totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u_new β_new α_new ≤
      totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω u_prev β_prev α_prev :=
  le_trans (hminB α_prev hprevA (irreversibleDamage_self hprev_le))
    (hminA (u_prev, β_prev) hprevUB)

/-- Multi-step monotonicity and irreversibility along an alternate-minimization sequence. -/
theorem alternateMin_seq_le
    (AdmUB : Set ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) → ℝ)))
    (AdmA : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
    (u : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hadmUB : ∀ k, (u k, β k) ∈ AdmUB) (hadmA : ∀ k, α k ∈ AdmA)
    (hα0 : ∀ x ∈ Ω, α 0 x ≤ 1) (hirrev : ∀ k, IrreversibleDamage Ω (α k) (α (k + 1)))
    (hminA : ∀ k, ∀ p ∈ AdmUB,
      totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω (u (k + 1)) (β (k + 1)) (α k) ≤
        totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω p.1 p.2 (α k))
    (hminB : ∀ k, ∀ a ∈ AdmA, IrreversibleDamage Ω (α k) a →
      totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω (u (k + 1)) (β (k + 1)) (α (k + 1)) ≤
        totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω (u (k + 1)) (β (k + 1)) a)
    {m n : ℕ} (hmn : m ≤ n) :
    IrreversibleDamage Ω (α m) (α n) ∧
      totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω (u n) (β n) (α n) ≤
        totalEnergyFunctional lam mu eta φ qc c2 Gc ell μΩ Ω (u m) (β m) (α m) := by
  have hle1 : ∀ k, ∀ x ∈ Ω, α k x ≤ 1 := fun k ↦ match k with
    | 0 => hα0 | k + 1 => fun x hx ↦ (hirrev k x hx).2
  induction hmn with
  | refl => exact ⟨irreversibleDamage_self (hle1 m), le_rfl⟩
  | @step k _ ih =>
    have hstep := alternateMin_step_le lam mu eta φ qc c2 Gc ell μΩ Ω
      (hadmUB k) (hadmA k) (hle1 k) (hminA k) (hminB k)
    exact ⟨irreversibleDamage_trans ih.1 (hirrev k), le_trans hstep ih.2⟩

end Staggered

/-- Appendix B.4 finite-slack monotonicity assertion $J_{\mathrm{new}} \le J_{\mathrm{old}} +
\epsilon_J(1 + |J_{\mathrm{old}}|)$ for $\epsilon_J \ge 0$. -/
theorem alternateMin_slack_check {Jold Jnew epsJ : ℝ} (hmono : Jnew ≤ Jold) (heps : 0 ≤ epsJ) :
    Jnew ≤ Jold + epsJ * (1 + |Jold|) := by
  linarith [show 0 ≤ epsJ * (1 + |Jold|) by positivity]

/-- Convexity of the isotropic elastic strain energy density $\psi_e(\mathbf{E})$ for
$\lambda, \mu \ge 0$. -/
theorem elasticEnergyDensity_convexOn {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    ConvexOn ℝ Set.univ (elasticEnergyDensity lam mu) := by
  refine ⟨convex_univ, fun E₁ _ E₂ _ a b ha hb hab ↦ ?_⟩
  have hquad : ∀ E : Matrix (Fin 2) (Fin 2) ℝ, elasticEnergyDensity lam mu E =
      (lam / 2) * E.trace ^ 2 + mu * ∑ i : Fin 2, ∑ j : Fin 2, E i j ^ 2 := fun E ↦ by
    simp only [elasticEnergyDensity_def, frobeniusInner2_def, isotropicStress_def,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.trace,
      Matrix.diag_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, mul_one, one_ne_zero,
      mul_zero, zero_add, zero_ne_one]; ring
  rw [hquad (a • E₁ + b • E₂), hquad E₁, hquad E₂]
  have htr : (a • E₁ + b • E₂).trace = a * E₁.trace + b * E₂.trace := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have htr_gap : a * ((lam / 2) * E₁.trace ^ 2) + b * ((lam / 2) * E₂.trace ^ 2) -
      (lam / 2) * (a • E₁ + b • E₂).trace ^ 2 =
      (lam / 2) * (a * b) * (E₁.trace - E₂.trace) ^ 2 := by rw [htr, hb']; ring
  have hfrob_gap : a * (mu * ∑ i : Fin 2, ∑ j : Fin 2, E₁ i j ^ 2) +
      b * (mu * ∑ i : Fin 2, ∑ j : Fin 2, E₂ i j ^ 2) -
      mu * ∑ i : Fin 2, ∑ j : Fin 2, (a • E₁ + b • E₂) i j ^ 2 =
      mu * (a * b) * ∑ i : Fin 2, ∑ j : Fin 2, (E₁ i j - E₂ i j) ^ 2 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; rw [hb']; ring
  have h1 : 0 ≤ (lam / 2) * (a * b) * (E₁.trace - E₂.trace) ^ 2 := by positivity
  have h2 : 0 ≤ mu * (a * b) * ∑ i : Fin 2, ∑ j : Fin 2, (E₁ i j - E₂ i j) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [smul_eq_mul]; linarith

/-- Convexity of $\psi_d(\partial_s\beta) = q_c |\partial_s\beta| + \frac{c_2}{2}
(\partial_s\beta)^2$ for $q_c, c_2 \ge 0$. -/
theorem dislocEnergyDensity_convexOn {qc c2 : ℝ} (hqc : 0 ≤ qc) (hc2 : 0 ≤ c2) :
    ConvexOn ℝ Set.univ (dislocEnergyDensity qc c2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dislocEnergyDensity_def, smul_eq_mul]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hb' : b = 1 - a := by linarith
    have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by rw [hb']; ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 by positivity]
  nlinarith

/-- Joint convexity of $(E, d) \mapsto g(\alpha)\psi_e(E) + \psi_d(d)$ for Block A ($g(\alpha)
\ge 0$). -/
theorem blockA_pointwise_convexOn {lam mu galpha qc c2 : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hg : 0 ≤ galpha) (hqc : 0 ≤ qc) (hc2 : 0 ≤ c2) :
    ConvexOn ℝ Set.univ (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ ↦
      galpha * elasticEnergyDensity lam mu p.1 + dislocEnergyDensity qc c2 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hel := (elasticEnergyDensity_convexOn hlam hmu).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  have hdis := (dislocEnergyDensity_convexOn hqc hc2).2 (mem_univ p.2) (mem_univ q.2) ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hel hdis ⊢
  nlinarith

/-- Strict convexity of the Block B damage potential $\alpha \mapsto g(\alpha)\psi_e +
G_c \frac{\alpha^2}{4\ell}$ at frozen $\psi_e \ge 0$ ($\eta \le 1$, $G_c > 0$, $\ell > 0$). -/
theorem blockB_alpha_strictConvexOn {eta psi_e Gc ell : ℝ}
    (heta : eta ≤ 1) (hpsi : 0 ≤ psi_e) (hGc : 0 < Gc) (hell : 0 < ell) :
    StrictConvexOn ℝ Set.univ
      (fun a : ℝ ↦ degradation eta a * psi_e + Gc * (a ^ 2 / (4 * ell))) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [degradation_def, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have hgap : a * (((1 - eta) * (1 - x) ^ 2 + eta) * psi_e + Gc * (x ^ 2 / (4 * ell))) +
      b * (((1 - eta) * (1 - y) ^ 2 + eta) * psi_e + Gc * (y ^ 2 / (4 * ell))) -
      (((1 - eta) * (1 - (a * x + b * y)) ^ 2 + eta) * psi_e +
        Gc * ((a * x + b * y) ^ 2 / (4 * ell))) =
      a * b * ((1 - eta) * psi_e + Gc / (4 * ell)) * (x - y) ^ 2 := by
    rw [hb']; field_simp; ring
  have : 0 < (1 - eta) * psi_e + Gc / (4 * ell) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr heta) hpsi) (by positivity)
  have : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  linarith [show 0 < a * b * ((1 - eta) * psi_e + Gc / (4 * ell)) * (x - y) ^ 2 by positivity]

end AlternateMinimization

/-! ### 2. ADMM Splitting, Soft Thresholding, and Micro-Stress KKT -/

section ADMM

section ADMMDefs
variable (lam mu eta φ c2 qc r : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
  (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (α β ξ y : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Smooth part $F[\mathbf{u}, \beta]$ of Block A at frozen damage $\alpha$ (`eq:admm-L`). -/
noncomputable def smoothSlipEnergy : ℝ :=
  ∫ x in Ω, (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
    (c2 / 2) * slipDirDeriv φ β x ^ 2) ∂μΩ

lemma smoothSlipEnergy_def : smoothSlipEnergy lam mu eta φ c2 μΩ Ω u α β =
    ∫ x in Ω, (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
      (c2 / 2) * slipDirDeriv φ β x ^ 2) ∂μΩ := by rw [smoothSlipEnergy]

/-- Augmented Lagrangian $L_r[\mathbf{u}, \beta, \xi, y]$ (`eq:admm-L`) for $\xi = \partial_s
\beta$, multiplier $y$, and penalty $r > 0$. -/
noncomputable def augmentedLagrangian : ℝ :=
  smoothSlipEnergy lam mu eta φ c2 μΩ Ω u α β + ∫ x in Ω, qc * |ξ x| ∂μΩ +
    ∫ x in Ω, y x * (slipDirDeriv φ β x - ξ x) ∂μΩ +
    (r / 2) * ∫ x in Ω, (slipDirDeriv φ β x - ξ x) ^ 2 ∂μΩ

lemma augmentedLagrangian_def : augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β ξ y =
    smoothSlipEnergy lam mu eta φ c2 μΩ Ω u α β + ∫ x in Ω, qc * |ξ x| ∂μΩ +
      ∫ x in Ω, y x * (slipDirDeriv φ β x - ξ x) ∂μΩ +
      (r / 2) * ∫ x in Ω, (slipDirDeriv φ β x - ξ x) ^ 2 ∂μΩ := by rw [augmentedLagrangian]

end ADMMDefs

/-- Pointwise $\xi$-subproblem integrand $q_c|\xi| + y(\partial_s\beta - \xi) +
\frac{r}{2}(\partial_s\beta - \xi)^2$ (`eq:admm-L`). -/
noncomputable def admmXiIntegrand (qc r dsβ xi y : ℝ) : ℝ :=
  qc * |xi| + y * (dsβ - xi) + (r / 2) * (dsβ - xi) ^ 2

lemma admmXiIntegrand_def (qc r dsβ xi y : ℝ) : admmXiIntegrand qc r dsβ xi y =
    qc * |xi| + y * (dsβ - xi) + (r / 2) * (dsβ - xi) ^ 2 := by rw [admmXiIntegrand]

/-- Closed-form ADMM $\xi$-update (`eq:admm-it`):
$\xi^* = S_{q_c/r}(\partial_s \beta + y/r)$, using `Real.softThreshold`. -/
noncomputable def admmXiUpdate (qc r dsβ y : ℝ) : ℝ :=
  Real.softThreshold (qc / r) (dsβ + y / r)

lemma admmXiUpdate_def (qc r dsβ y : ℝ) :
    admmXiUpdate qc r dsβ y = Real.softThreshold (qc / r) (dsβ + y / r) := by rw [admmXiUpdate]

/-- ADMM dual update (`eq:admm-it`): $y_{\mathrm{new}} = y + r(\partial_s\beta - \xi)$. -/
def admmDualUpdate (r dsβ xi y : ℝ) : ℝ := y + r * (dsβ - xi)

lemma admmDualUpdate_def (r dsβ xi y : ℝ) :
    admmDualUpdate r dsβ xi y = y + r * (dsβ - xi) := by rw [admmDualUpdate]

/-- Exact completion-of-the-square equivalence between `admmXiIntegrand` and the scaled
quadratic proximal $\ell_1$ objective. -/
theorem admmXiIntegrand_eq_proximal {qc r : ℝ} (hr : r ≠ 0) (dsβ xi y : ℝ) :
    admmXiIntegrand qc r dsβ xi y =
      r * ((1 / 2 : ℝ) * ((dsβ + y / r) - xi) ^ 2 + (qc / r) * |xi|) - y ^ 2 / (2 * r) := by
  rw [admmXiIntegrand_def]; field_simp; ring

/-- Strong-convexity gap of `admmXiUpdate` in `admmXiIntegrand` for $q_c \ge 0$, $r > 0$. -/
theorem admmXiIntegrand_gap {qc r : ℝ} (hqc : 0 ≤ qc) (hr : 0 < r) (dsβ xi y : ℝ) :
    admmXiIntegrand qc r dsβ (admmXiUpdate qc r dsβ y) y +
        (r / 2) * (xi - admmXiUpdate qc r dsβ y) ^ 2 ≤
      admmXiIntegrand qc r dsβ xi y := by
  have hgap := Real.proximal_gap_softThreshold (div_nonneg hqc hr.le) (dsβ + y / r) xi
  rw [admmXiIntegrand_eq_proximal hr.ne', admmXiIntegrand_eq_proximal hr.ne', admmXiUpdate_def]
  nlinarith

/-- **Unique pointwise optimality of the ADMM $\xi$-update (`eq:admm-it`)**:
for $q_c \ge 0$ and $r > 0$, $\xi$ minimizes `admmXiIntegrand` over $\mathbb{R}$ iff
$\xi = S_{q_c/r}(\partial_s \beta + y/r)$, via `Real.proximal_le_forall_iff_eq_softThreshold`. -/
theorem admmXiIntegrand_le_forall_iff_eq_admmXiUpdate
    {qc r : ℝ} (hqc : 0 ≤ qc) (hr : 0 < r) (dsβ xi y : ℝ) :
    (∀ xi' : ℝ, admmXiIntegrand qc r dsβ xi y ≤ admmXiIntegrand qc r dsβ xi' y) ↔
      xi = admmXiUpdate qc r dsβ y := by
  have hprox : (∀ xi' : ℝ, admmXiIntegrand qc r dsβ xi y ≤ admmXiIntegrand qc r dsβ xi' y) ↔
      (∀ xi' : ℝ, (1 / 2 : ℝ) * ((dsβ + y / r) - xi) ^ 2 + (qc / r) * |xi| ≤
        (1 / 2 : ℝ) * ((dsβ + y / r) - xi') ^ 2 + (qc / r) * |xi'|) := by
    refine forall_congr' fun xi' ↦ ?_
    rw [admmXiIntegrand_eq_proximal hr.ne', admmXiIntegrand_eq_proximal hr.ne']
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hprox, admmXiUpdate_def]
  exact Real.proximal_le_forall_iff_eq_softThreshold (div_nonneg hqc hr.le) (dsβ + y / r) xi

/-- Combined integral representation of `augmentedLagrangian` in terms of `admmXiIntegrand`. -/
theorem augmentedLagrangian_eq_smooth_add_integral_xiIntegrand
    (lam mu eta φ c2 qc r : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α β ξ y : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hInt1 : IntegrableOn (fun x ↦ qc * |ξ x|) Ω μΩ)
    (hInt2 : IntegrableOn (fun x ↦ y x * (slipDirDeriv φ β x - ξ x)) Ω μΩ)
    (hInt3 : IntegrableOn (fun x ↦ (slipDirDeriv φ β x - ξ x) ^ 2) Ω μΩ) :
    augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β ξ y =
      smoothSlipEnergy lam mu eta φ c2 μΩ Ω u α β +
        ∫ x in Ω, admmXiIntegrand qc r (slipDirDeriv φ β x) (ξ x) (y x) ∂μΩ := by
  rw [augmentedLagrangian_def]
  have h12 := integral_add hInt1 hInt2
  have h123 := integral_add (hInt1.add hInt2) (hInt3.const_mul (r / 2))
  dsimp only [Pi.add_apply] at h12 h123
  have hpt : (fun x ↦ qc * |ξ x| + y x * (slipDirDeriv φ β x - ξ x) +
      (r / 2) * (slipDirDeriv φ β x - ξ x) ^ 2) =
      fun x ↦ admmXiIntegrand qc r (slipDirDeriv φ β x) (ξ x) (y x) :=
    funext fun x ↦ (admmXiIntegrand_def qc r (slipDirDeriv φ β x) (ξ x) (y x)).symm
  rw [← integral_const_mul, ← hpt]; linarith

/-- Global optimality and quadratic strong-convexity gap of the ADMM $\xi$-update
$\xi^* = S_{q_c/r}(\partial_s\beta + y/r)$ in `augmentedLagrangian`. -/
theorem augmentedLagrangian_xiUpdate_le
    {lam mu eta φ c2 qc r : ℝ} (hqc : 0 ≤ qc) (hr : 0 < r)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (α β ξ y : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hInt1 : IntegrableOn (fun x ↦ qc * |ξ x|) Ω μΩ)
    (hInt2 : IntegrableOn (fun x ↦ y x * (slipDirDeriv φ β x - ξ x)) Ω μΩ)
    (hInt3 : IntegrableOn (fun x ↦ (slipDirDeriv φ β x - ξ x) ^ 2) Ω μΩ)
    (hInt1s : IntegrableOn (fun x ↦ qc * |admmXiUpdate qc r (slipDirDeriv φ β x) (y x)|) Ω μΩ)
    (hInt2s : IntegrableOn (fun x ↦
      y x * (slipDirDeriv φ β x - admmXiUpdate qc r (slipDirDeriv φ β x) (y x))) Ω μΩ)
    (hInt3s : IntegrableOn (fun x ↦
      (slipDirDeriv φ β x - admmXiUpdate qc r (slipDirDeriv φ β x) (y x)) ^ 2) Ω μΩ)
    (hIntDiff : IntegrableOn
      (fun x ↦ (ξ x - admmXiUpdate qc r (slipDirDeriv φ β x) (y x)) ^ 2) Ω μΩ) :
    augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β
        (fun x ↦ admmXiUpdate qc r (slipDirDeriv φ β x) (y x)) y +
        (r / 2) * ∫ x in Ω, (ξ x - admmXiUpdate qc r (slipDirDeriv φ β x) (y x)) ^ 2 ∂μΩ ≤
      augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β ξ y ∧
    augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β
        (fun x ↦ admmXiUpdate qc r (slipDirDeriv φ β x) (y x)) y ≤
      augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β ξ y := by
  let ξs := fun x ↦ admmXiUpdate qc r (slipDirDeriv φ β x) (y x)
  have hIntXi : IntegrableOn
      (fun x ↦ admmXiIntegrand qc r (slipDirDeriv φ β x) (ξ x) (y x)) Ω μΩ :=
    ((hInt1.add hInt2).add (hInt3.const_mul (r / 2))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; rw [admmXiIntegrand_def])
  have hIntXis : IntegrableOn
      (fun x ↦ admmXiIntegrand qc r (slipDirDeriv φ β x) (ξs x) (y x)) Ω μΩ :=
    ((hInt1s.add hInt2s).add (hInt3s.const_mul (r / 2))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; rw [admmXiIntegrand_def])
  have hmono := integral_mono (hIntXis.add (hIntDiff.const_mul (r / 2))) hIntXi fun x ↦
    admmXiIntegrand_gap hqc hr (slipDirDeriv φ β x) (ξ x) (y x)
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hIntXis (hIntDiff.const_mul (r / 2)), integral_const_mul] at hmono
  have hgap : augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β ξs y +
      (r / 2) * ∫ x in Ω, (ξ x - ξs x) ^ 2 ∂μΩ ≤
      augmentedLagrangian lam mu eta φ c2 qc r μΩ Ω u α β ξ y := by
    rw [augmentedLagrangian_eq_smooth_add_integral_xiIntegrand lam mu eta φ c2 qc r μΩ Ω u α β
        ξ y hInt1 hInt2 hInt3,
      augmentedLagrangian_eq_smooth_add_integral_xiIntegrand lam mu eta φ c2 qc r μΩ Ω u α β
        ξs y hInt1s hInt2s hInt3s]
    linarith
  have : 0 ≤ (r / 2) * ∫ x in Ω, (ξ x - ξs x) ^ 2 ∂μΩ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨hgap, by linarith⟩

/-- Dual fixed-point characterization (`eq:admm-it`): for $r \ne 0$, $y_{\mathrm{new}} = y$
iff $\xi = \partial_s \beta$. -/
@[simp]
theorem admmDualUpdate_eq_self_iff {r : ℝ} (hr : r ≠ 0) (dsβ xi y : ℝ) :
    admmDualUpdate r dsβ xi y = y ↔ xi = dsβ := by
  rw [admmDualUpdate_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  rcases mul_eq_zero.mp (show r * (dsβ - xi) = 0 by linarith) with hr0 | hdiff
  · exact absurd hr0 hr
  · linarith

/-- **Micro-stress KKT characterization at an ADMM fixed point**:
for $q_c \ge 0$ and $r > 0$, $(\xi, y)$ is a fixed point iff $\xi = \partial_s\beta$,
$|y| \le q_c$, $y = q_c$ when $\xi > 0$, and $y = -q_c$ when $\xi < 0$. -/
theorem admm_fixedPoint_microstress_iff
    {qc r : ℝ} (hqc : 0 ≤ qc) (hr : 0 < r) (dsβ xi y : ℝ) :
    (xi = admmXiUpdate qc r dsβ y ∧ admmDualUpdate r dsβ xi y = y) ↔
      (xi = dsβ ∧ |y| ≤ qc ∧ (0 < xi → y = qc) ∧ (xi < 0 → y = -qc)) := by
  have hlam : 0 ≤ qc / r := div_nonneg hqc hr.le
  rw [admmDualUpdate_eq_self_iff hr.ne', admmXiUpdate_def]
  constructor
  · rintro ⟨hxi, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · have hsub := Real.abs_softThreshold_sub_self_le hlam (xi + y / r)
      have hdiff : Real.softThreshold (qc / r) (xi + y / r) - (xi + y / r) = -(y / r) := by
        rw [← hxi]; ring
      rw [hdiff, abs_neg, abs_div, abs_of_pos hr] at hsub
      exact (div_le_div_iff_of_pos_right hr).mp hsub
    · intro hpos
      have heq := Real.softThreshold_of_ge hlam
        ((Real.softThreshold_pos_iff hlam).mp (hxi ▸ hpos)).le
      rw [← hxi] at heq; exact (div_left_inj₀ hr.ne').mp (by linarith)
    · intro hneg
      have heq := Real.softThreshold_of_le_neg hlam
        ((Real.softThreshold_neg_iff hlam).mp (hxi ▸ hneg)).le
      rw [← hxi] at heq; exact (div_left_inj₀ hr.ne').mp (by rw [neg_div]; linarith)
  · rintro ⟨rfl, habs, hpos, hneg⟩
    refine ⟨?_, rfl⟩
    rcases lt_trichotomy xi 0 with hlt | rfl | hgt
    · rw [hneg hlt, Real.softThreshold_of_le_neg hlam (by rw [neg_div]; linarith), neg_div]; ring
    · have habs' : |0 + y / r| ≤ qc / r := by
        rw [zero_add, abs_div, abs_of_pos hr]; exact div_le_div_of_nonneg_right habs hr.le
      exact (Real.softThreshold_of_abs_le habs').symm
    · rw [hpos hgt, Real.softThreshold_of_ge hlam (by linarith)]; ring

/-- Sign and unit-saturation law at an ADMM fixed point on the slipped set $\xi \ne 0$:
$|y| \le q_c$ everywhere, $y = q_c\,\mathrm{sign}(\xi)$ for $\xi \ne 0$, and $|y|/q_c = 1$
when $q_c > 0$ and $\xi \ne 0$. -/
theorem admm_fixedPoint_microstress_sign
    {qc r : ℝ} (hqc : 0 ≤ qc) (hr : 0 < r) {dsβ xi y : ℝ}
    (hfp : xi = admmXiUpdate qc r dsβ y ∧ admmDualUpdate r dsβ xi y = y) :
    xi = dsβ ∧ |y| ≤ qc ∧ (xi ≠ 0 → y = qc * Real.sign xi) ∧
      (0 < qc → xi ≠ 0 → |y| / qc = 1) := by
  obtain ⟨hxi, hy, hpos, hneg⟩ := (admm_fixedPoint_microstress_iff hqc hr dsβ xi y).mp hfp
  refine ⟨hxi, hy, fun hne ↦ ?_, fun hqc_pos hne ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hneg hlt, Real.sign_of_neg hlt]; ring
    · rw [hpos hgt, Real.sign_of_pos hgt]; ring
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hneg hlt, abs_neg, abs_of_pos hqc_pos, div_self hqc_pos.ne']
    · rw [hpos hgt, abs_of_pos hqc_pos, div_self hqc_pos.ne']

/-- Nucleation-detector saturation: on $\Omega$ with a nonempty slipped set $\{\xi \ne 0\} \cap
\Omega$, an ADMM fixed point satisfies $|y|/q_c \le 1$ on $\Omega$ and
$\sup_{x \in \Omega} |y(x)|/q_c = 1$. -/
theorem admm_fixedPoint_sSup_ratio_eq_one
    {qc r : ℝ} (hqc : 0 < qc) (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {dsβ xi y : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfp : ∀ x ∈ Ω, xi x = admmXiUpdate qc r (dsβ x) (y x) ∧
      admmDualUpdate r (dsβ x) (xi x) (y x) = y x)
    (hslipped : ∃ x₀ ∈ Ω, xi x₀ ≠ 0) :
    (∀ x ∈ Ω, |y x| / qc ≤ 1) ∧ sSup ((fun x ↦ |y x| / qc) '' Ω) = 1 := by
  have hle : ∀ x ∈ Ω, |y x| / qc ≤ 1 := fun x hx ↦
    (div_le_one hqc).mpr (admm_fixedPoint_microstress_sign hqc.le hr (hfp x hx)).2.1
  obtain ⟨x₀, hx₀, hne₀⟩ := hslipped
  have hsat := (admm_fixedPoint_microstress_sign hqc.le hr (hfp x₀ hx₀)).2.2.2 hqc hne₀
  exact ⟨hle, le_antisymm
    (csSup_le ⟨|y x₀| / qc, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx)
    (le_csSup ⟨1, fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx⟩ ⟨x₀, hx₀, hsat⟩)⟩

end ADMM

/-! ### 3. Equipartition Diagnostic and Exact 1D AT2 Identity (`\label{app:certificates}` B.2) -/

section Equipartition

section EquipartitionDefs
variable (Gc ell : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2)))
  (W : Set (EuclideanSpace ℝ (Fin 2))) (α : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Local AT2 fracture energy $\int_W G_c \frac{\alpha^2}{4\ell}\,da$ over a wake window $W$. -/
noncomputable def localFractureEnergy : ℝ := ∫ x in W, Gc * (α x ^ 2 / (4 * ell)) ∂μΩ

lemma localFractureEnergy_def : localFractureEnergy Gc ell μΩ W α =
    ∫ x in W, Gc * (α x ^ 2 / (4 * ell)) ∂μΩ := by rw [localFractureEnergy]

/-- Gradient AT2 fracture energy $\int_W G_c \ell |\nabla\alpha|^2\,da$ over $W$. -/
noncomputable def gradFractureEnergy : ℝ := ∫ x in W, Gc * (ell * ‖fderiv ℝ α x‖ ^ 2) ∂μΩ

lemma gradFractureEnergy_def : gradFractureEnergy Gc ell μΩ W α =
    ∫ x in W, Gc * (ell * ‖fderiv ℝ α x‖ ^ 2) ∂μΩ := by rw [gradFractureEnergy]

/-- Equipartition diagnostic $R_{\mathrm{eq}} = (\int_W G_c \alpha^2 / (4\ell)) /
(\int_W G_c \ell |\nabla\alpha|^2)$ (Appendix B.2). -/
noncomputable def equipartitionRatio : ℝ :=
  localFractureEnergy Gc ell μΩ W α / gradFractureEnergy Gc ell μΩ W α

lemma equipartitionRatio_def : equipartitionRatio Gc ell μΩ W α =
    localFractureEnergy Gc ell μΩ W α / gradFractureEnergy Gc ell μΩ W α := by
  rw [equipartitionRatio]

end EquipartitionDefs

/-- Decomposition of AT2 fracture energy over $W$ into local and gradient contributions. -/
theorem fractureEnergy_eq_local_add_grad
    {Gc ell : ℝ} {μΩ : Measure (EuclideanSpace ℝ (Fin 2))}
    {W : Set (EuclideanSpace ℝ (Fin 2))} {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hloc : IntegrableOn (fun x ↦ Gc * (α x ^ 2 / (4 * ell))) W μΩ)
    (hgrad : IntegrableOn (fun x ↦ Gc * (ell * ‖fderiv ℝ α x‖ ^ 2)) W μΩ) :
    ∫ x in W, fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2) ∂μΩ =
      localFractureEnergy Gc ell μΩ W α + gradFractureEnergy Gc ell μΩ W α := by
  rw [localFractureEnergy_def, gradFractureEnergy_def, ← integral_add hloc hgrad]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [fractureEnergyDensity_def, mul_add]

/-- When local and nonzero gradient fracture energies are equal, $R_{\mathrm{eq}} = 1$. -/
theorem equipartitionRatio_eq_one_of_eq
    {Gc ell : ℝ} {μΩ : Measure (EuclideanSpace ℝ (Fin 2))}
    {W : Set (EuclideanSpace ℝ (Fin 2))} {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (heq : localFractureEnergy Gc ell μΩ W α = gradFractureEnergy Gc ell μΩ W α)
    (hne : gradFractureEnergy Gc ell μΩ W α ≠ 0) :
    equipartitionRatio Gc ell μΩ W α = 1 := by rw [equipartitionRatio_def, heq, div_self hne]

private lemma continuous_at2Profile_local (ell : ℝ) :
    Continuous (fun d ↦ at2Profile ell d ^ 2 / (4 * ell)) := by
  have hdef : (fun d ↦ at2Profile ell d ^ 2 / (4 * ell)) =
      fun d ↦ Real.exp (-|d| / (2 * ell)) ^ 2 / (4 * ell) := funext fun d ↦ by rw [at2Profile_def]
  rw [hdef]; fun_prop

private lemma ae_ne_zero_real : ∀ᵐ d ∂(volume : Measure ℝ), d ≠ 0 := by simp [ae_iff]

private lemma eqOn_at2Profile_local_Ioi (ell : ℝ) :
    EqOn (fun d ↦ at2Profile ell d ^ 2 / (4 * ell))
      (fun d ↦ (1 / (4 * ell)) * Real.exp (-(1 / ell) * d)) (Ioi 0) := by
  intro d hd; dsimp only
  rw [at2Profile_def, abs_of_pos hd, ← Real.exp_nat_mul,
    show (2 : ℕ) * (-d / (2 * ell)) = -(1 / ell) * d by push_cast; field_simp]; ring

private lemma eqOn_at2Profile_local_Iic (ell : ℝ) :
    EqOn (fun d ↦ at2Profile ell d ^ 2 / (4 * ell))
      (fun d ↦ (1 / (4 * ell)) * Real.exp ((1 / ell) * d)) (Iic 0) := by
  intro d hd; dsimp only
  rw [at2Profile_def, abs_of_nonpos hd, neg_neg, ← Real.exp_nat_mul,
    show (2 : ℕ) * (d / (2 * ell)) = (1 / ell) * d by push_cast; field_simp]; ring

/-- Exact 1D local AT2 fracture energy on $[-R, R]$ for `at2Profile ell`:
$\int_{-R}^R \frac{\alpha(d)^2}{4\ell}\,dd = \frac{1}{2}(1 - e^{-R/\ell})$. -/
theorem intervalIntegral_at2Profile_local {ell R : ℝ} (hell : 0 < ell) (hR : 0 ≤ R) :
    ∫ d in (-R)..R, at2Profile ell d ^ 2 / (4 * ell) =
      (1 / 2 : ℝ) * (1 - Real.exp (-R / ell)) := by
  let F : ℝ → ℝ := fun d ↦ -(1 / 4 : ℝ) * Real.exp (-d / ell)
  have hhalf : ∫ d in (0 : ℝ)..R, at2Profile ell d ^ 2 / (4 * ell) =
      (1 / 4 : ℝ) * (1 - Real.exp (-R / ell)) := by
    have hderiv : ∀ d ∈ uIcc 0 R, HasDerivAt F (at2Profile ell d ^ 2 / (4 * ell)) d := by
      intro d hd; rw [uIcc_of_le hR, mem_Icc] at hd
      have h1 : HasDerivAt (fun t ↦ -t / ell) (-1 / ell) d := by
        simpa [neg_div] using (hasDerivAt_id d).neg.div_const ell
      have hF : HasDerivAt F ((1 / (4 * ell)) * Real.exp (-d / ell)) d := by
        convert h1.exp.const_mul (-(1 / 4 : ℝ)) using 1; ring
      have heq : (1 / (4 * ell)) * Real.exp (-d / ell) = at2Profile ell d ^ 2 / (4 * ell) := by
        rw [at2Profile_def, abs_of_nonneg hd.1, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-d / (2 * ell)) = -d / ell by push_cast; field_simp]; ring
      rwa [heq] at hF
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_at2Profile_local ell).intervalIntegrable (μ := volume) 0 R)]
    dsimp only [F]; rw [neg_zero, zero_div, Real.exp_zero]; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_at2Profile_local ell).intervalIntegrable (μ := volume) (-R) 0)
    ((continuous_at2Profile_local ell).intervalIntegrable (μ := volume) 0 R)
  have hsymm : ∫ d in (-R)..0, at2Profile ell d ^ 2 / (4 * ell) =
      ∫ d in (0 : ℝ)..R, at2Profile ell d ^ 2 / (4 * ell) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun d ↦ at2Profile ell d ^ 2 / (4 * ell)) (a := 0) (b := R)
    simp only [neg_zero] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun d _ ↦ by simp only [at2Profile_def, abs_neg]
  rw [← hsplit, hsymm, hhalf]; ring

/-- Exact 1D gradient AT2 fracture energy on $[-R, R]$ for `at2Profile ell`:
$\int_{-R}^R \ell (\alpha'(d))^2\,dd = \frac{1}{2}(1 - e^{-R/\ell})$. -/
theorem intervalIntegral_at2Profile_grad {ell R : ℝ} (hell : 0 < ell) (hR : 0 ≤ R) :
    ∫ d in (-R)..R, ell * deriv (at2Profile ell) d ^ 2 =
      (1 / 2 : ℝ) * (1 - Real.exp (-R / ell)) := by
  have hae : ∀ᵐ d ∂volume, d ∈ uIoc (-R) R →
      ell * deriv (at2Profile ell) d ^ 2 = at2Profile ell d ^ 2 / (4 * ell) := by
    filter_upwards [ae_ne_zero_real] with d hd _
    exact (at2Profile_pointwise_equipartition hell hd).symm
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral_at2Profile_local hell hR]

/-- Exact 1D AT2 equipartition on $[-R, R]$ for `at2Profile ell`. -/
theorem intervalIntegral_at2Profile_equipartition {ell R : ℝ} (hell : 0 < ell) (hR : 0 ≤ R) :
    ∫ d in (-R)..R, at2Profile ell d ^ 2 / (4 * ell) =
      ∫ d in (-R)..R, ell * deriv (at2Profile ell) d ^ 2 := by
  rw [intervalIntegral_at2Profile_local hell hR, intervalIntegral_at2Profile_grad hell hR]

/-- Exact 1D AT2 fracture energy on $[-R, R]$ for `at2Profile ell`:
$\int_{-R}^R \psi_c(\alpha, (\alpha')^2)\,dd = G_c(1 - e^{-R/\ell})$. -/
theorem intervalIntegral_at2Profile_fractureEnergy {Gc ell R : ℝ}
    (hell : 0 < ell) (hR : 0 ≤ R) :
    ∫ d in (-R)..R, fractureEnergyDensity Gc ell (at2Profile ell d)
        (deriv (at2Profile ell) d ^ 2) = Gc * (1 - Real.exp (-R / ell)) := by
  have h1 := (continuous_at2Profile_local ell).intervalIntegrable (μ := volume) (-R) R
  have h2 : IntervalIntegrable (fun d ↦ ell * deriv (at2Profile ell) d ^ 2) volume (-R) R :=
    h1.congr_ae (ae_restrict_of_ae (by
      filter_upwards [ae_ne_zero_real] with d hd
      exact at2Profile_pointwise_equipartition hell hd))
  have hdef : (fun d ↦ fractureEnergyDensity Gc ell (at2Profile ell d)
        (deriv (at2Profile ell) d ^ 2)) =
      fun d ↦ Gc * (at2Profile ell d ^ 2 / (4 * ell) + ell * deriv (at2Profile ell) d ^ 2) :=
    funext fun d ↦ fractureEnergyDensity_def Gc ell (at2Profile ell d) _
  rw [hdef, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
    intervalIntegral_at2Profile_local hell hR, intervalIntegral_at2Profile_grad hell hR]; ring

/-- Exact 1D equipartition ratio $R_{\mathrm{eq}} = 1$ on $[-R, R]$ ($R > 0$, $G_c \ne 0$). -/
theorem intervalIntegral_at2Profile_equipartitionRatio {Gc ell R : ℝ}
    (hGc : Gc ≠ 0) (hell : 0 < ell) (hR : 0 < R) :
    (∫ d in (-R)..R, Gc * (at2Profile ell d ^ 2 / (4 * ell))) /
        (∫ d in (-R)..R, Gc * (ell * deriv (at2Profile ell) d ^ 2)) = 1 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_at2Profile_local hell hR.le, intervalIntegral_at2Profile_grad hell hR.le]
  have hexp : Real.exp (-R / ell) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hR) hell)
  exact div_self (mul_ne_zero hGc (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hexp.ne')))

/-- Integrability on $\mathbb{R}$ of the local AT2 energy density for `at2Profile ell`. -/
theorem integrable_at2Profile_local {ell : ℝ} (hell : 0 < ell) :
    Integrable (fun d : ℝ ↦ at2Profile ell d ^ 2 / (4 * ell)) := by
  have hIoi0 : IntegrableOn (fun d : ℝ ↦ (1 / (4 * ell)) * Real.exp (-(1 / ell) * d)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (one_div_pos.mpr hell)) 0).const_mul _
  have hIic0 : IntegrableOn (fun d : ℝ ↦ (1 / (4 * ell)) * Real.exp ((1 / ell) * d)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (one_div_pos.mpr hell) 0).const_mul _
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIic0.congr_fun (fun d hd ↦ (eqOn_at2Profile_local_Iic ell hd).symm)
    measurableSet_Iic).union
    (hIoi0.congr_fun (fun d hd ↦ (eqOn_at2Profile_local_Ioi ell hd).symm) measurableSet_Ioi)

/-- Exact 1D local AT2 energy on $\mathbb{R}$:
$\int_{\mathbb{R}} \frac{\alpha(d)^2}{4\ell}\,dd = \frac{1}{2}$. -/
theorem integral_at2Profile_local {ell : ℝ} (hell : 0 < ell) :
    ∫ d : ℝ, at2Profile ell d ^ 2 / (4 * ell) = 1 / 2 := by
  have hIoi : ∫ d in Ioi (0 : ℝ), at2Profile ell d ^ 2 / (4 * ell) = 1 / 4 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_at2Profile_local_Ioi ell),
      integral_const_mul, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr (one_div_pos.mpr hell)) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp
  have hIic : ∫ d in Iic (0 : ℝ), at2Profile ell d ^ 2 / (4 * ell) = 1 / 4 := by
    rw [setIntegral_congr_fun measurableSet_Iic (eqOn_at2Profile_local_Iic ell),
      integral_const_mul, integral_exp_mul_Iic (one_div_pos.mpr hell) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp
  have hint := integrable_at2Profile_local hell
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, hIic, hIoi]; norm_num

/-- Integrability on $\mathbb{R}$ of the gradient AT2 energy density for `at2Profile ell`. -/
theorem integrable_at2Profile_grad {ell : ℝ} (hell : 0 < ell) :
    Integrable (fun d : ℝ ↦ ell * deriv (at2Profile ell) d ^ 2) :=
  (integrable_at2Profile_local hell).congr (by
    filter_upwards [ae_ne_zero_real] with d hd; exact at2Profile_pointwise_equipartition hell hd)

/-- Exact 1D gradient AT2 energy on $\mathbb{R}$:
$\int_{\mathbb{R}} \ell (\alpha'(d))^2\,dd = \frac{1}{2}$. -/
theorem integral_at2Profile_grad {ell : ℝ} (hell : 0 < ell) :
    ∫ d : ℝ, ell * deriv (at2Profile ell) d ^ 2 = 1 / 2 := by
  have hae : (fun d : ℝ ↦ ell * deriv (at2Profile ell) d ^ 2) =ᵐ[volume]
      fun d : ℝ ↦ at2Profile ell d ^ 2 / (4 * ell) := by
    filter_upwards [ae_ne_zero_real] with d hd
    exact (at2Profile_pointwise_equipartition hell hd).symm
  rw [integral_congr_ae hae, integral_at2Profile_local hell]

/-- Exact total 1D AT2 fracture energy of `at2Profile ell` on $\mathbb{R}$ equals $G_c$. -/
theorem integral_at2Profile_fractureEnergy {Gc ell : ℝ} (hell : 0 < ell) :
    ∫ d : ℝ, fractureEnergyDensity Gc ell (at2Profile ell d)
        (deriv (at2Profile ell) d ^ 2) = Gc := by
  have hdef : (fun d : ℝ ↦ fractureEnergyDensity Gc ell (at2Profile ell d)
        (deriv (at2Profile ell) d ^ 2)) =
      fun d ↦ Gc * (at2Profile ell d ^ 2 / (4 * ell) + ell * deriv (at2Profile ell) d ^ 2) :=
    funext fun d ↦ fractureEnergyDensity_def Gc ell (at2Profile ell d) _
  rw [hdef, integral_const_mul,
    integral_add (integrable_at2Profile_local hell) (integrable_at2Profile_grad hell),
    integral_at2Profile_local hell, integral_at2Profile_grad hell]; ring

/-- Exact 1D equipartition ratio $R_{\mathrm{eq}} = 1$ on $\mathbb{R}$
($G_c \ne 0$, $\ell > 0$). -/
theorem integral_at2Profile_equipartitionRatio {Gc ell : ℝ} (hGc : Gc ≠ 0) (hell : 0 < ell) :
    (∫ d : ℝ, Gc * (at2Profile ell d ^ 2 / (4 * ell))) /
        (∫ d : ℝ, Gc * (ell * deriv (at2Profile ell) d ^ 2)) = 1 := by
  rw [integral_const_mul, integral_const_mul, integral_at2Profile_local hell,
    integral_at2Profile_grad hell]
  exact div_self (mul_ne_zero hGc (by norm_num))

end Equipartition

/-! ### 4. Primal-Gap Energy Bound and Shielding Lower Bound -/

section PrimalGapAndShielding

/-- Pointwise ADMM constraint gap $\gamma = \partial_s \beta - \xi$ (Appendix B.3). -/
noncomputable def primalGap (φ : ℝ) (β ξ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := slipDirDeriv φ β x - ξ x

lemma primalGap_def (φ : ℝ) (β ξ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : primalGap φ β ξ x = slipDirDeriv φ β x - ξ x := by
  rw [primalGap]

/-- A-posteriori primal-gap energy bound $q_c \int_\Omega |\gamma|\,da + \frac{c_2}{2}\int_\Omega
|\gamma|\,|\partial_s\beta + \xi|\,da$ (Appendix B.3). -/
noncomputable def primalGapEnergyBound (qc c2 φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (β ξ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  qc * ∫ x in Ω, |primalGap φ β ξ x| ∂μΩ +
    (c2 / 2) * ∫ x in Ω, |primalGap φ β ξ x| * |slipDirDeriv φ β x + ξ x| ∂μΩ

lemma primalGapEnergyBound_def (qc c2 φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (β ξ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    primalGapEnergyBound qc c2 φ μΩ Ω β ξ =
      qc * ∫ x in Ω, |primalGap φ β ξ x| ∂μΩ +
        (c2 / 2) * ∫ x in Ω, |primalGap φ β ξ x| * |slipDirDeriv φ β x + ξ x| ∂μΩ := by
  rw [primalGapEnergyBound]

/-- Nonnegativity of `primalGapEnergyBound` for $q_c, c_2 \ge 0$. -/
theorem primalGapEnergyBound_nonneg {qc c2 : ℝ} (hqc : 0 ≤ qc) (hc2 : 0 ≤ c2) (φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (β ξ : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ primalGapEnergyBound qc c2 φ μΩ Ω β ξ := by
  rw [primalGapEnergyBound_def]
  have : 0 ≤ ∫ x in Ω, |primalGap φ β ξ x| ∂μΩ := integral_nonneg fun _ ↦ abs_nonneg _
  have : 0 ≤ ∫ x in Ω, |primalGap φ β ξ x| * |slipDirDeriv φ β x + ξ x| ∂μΩ :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  positivity

/-- **Pointwise a-posteriori primal-gap energy bound (Appendix B.3)**:
$|\psi_d(\partial_s\beta) - \psi_d(\xi)| \le q_c |\gamma| +
\frac{c_2}{2}|\gamma|\,|\partial_s\beta + \xi|$ for $q_c, c_2 \ge 0$. -/
theorem abs_dislocEnergyDensity_sub_le
    {qc c2 : ℝ} (hqc : 0 ≤ qc) (hc2 : 0 ≤ c2) (dsβ xi : ℝ) :
    |dislocEnergyDensity qc c2 dsβ - dislocEnergyDensity qc c2 xi| ≤
      qc * |dsβ - xi| + (c2 / 2) * |dsβ - xi| * |dsβ + xi| := by
  rw [dislocEnergyDensity_def, dislocEnergyDensity_def]
  have hid : qc * |dsβ| + (c2 / 2) * dsβ ^ 2 - (qc * |xi| + (c2 / 2) * xi ^ 2) =
      qc * (|dsβ| - |xi|) + (c2 / 2) * ((dsβ - xi) * (dsβ + xi)) := by ring
  have h1 : |qc * (|dsβ| - |xi|)| ≤ qc * |dsβ - xi| := by
    rw [abs_mul, abs_of_nonneg hqc]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub dsβ xi) hqc
  have h2 : |(c2 / 2) * ((dsβ - xi) * (dsβ + xi))| = (c2 / 2) * |dsβ - xi| * |dsβ + xi| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c2 / 2), mul_assoc]
  rw [hid]; linarith [abs_add_le (qc * (|dsβ| - |xi|)) ((c2 / 2) * ((dsβ - xi) * (dsβ + xi)))]

/-- **Integrated a-posteriori primal-gap energy bound (Appendix B.3)**:
$\big|\int_\Omega \psi_d(\partial_s\beta)\,da - \int_\Omega \psi_d(\xi)\,da\big| \le
q_c \int_\Omega |\gamma|\,da + \frac{c_2}{2}\int_\Omega |\gamma|\,|\partial_s\beta + \xi|\,da$. -/
theorem abs_integral_dislocEnergyDensity_sub_le
    {qc c2 φ : ℝ} (hqc : 0 ≤ qc) (hc2 : 0 ≤ c2)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (β ξ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIntβ : IntegrableOn (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ β x)) Ω μΩ)
    (hIntξ : IntegrableOn (fun x ↦ dislocEnergyDensity qc c2 (ξ x)) Ω μΩ)
    (hIntGap1 : IntegrableOn (fun x ↦ |primalGap φ β ξ x|) Ω μΩ)
    (hIntGap2 : IntegrableOn
      (fun x ↦ |primalGap φ β ξ x| * |slipDirDeriv φ β x + ξ x|) Ω μΩ) :
    |∫ x in Ω, dislocEnergyDensity qc c2 (slipDirDeriv φ β x) ∂μΩ -
        ∫ x in Ω, dislocEnergyDensity qc c2 (ξ x) ∂μΩ| ≤
      primalGapEnergyBound qc c2 φ μΩ Ω β ξ := by
  rw [← integral_sub hIntβ hIntξ]
  have hnorm : |∫ x in Ω, (dislocEnergyDensity qc c2 (slipDirDeriv φ β x) -
        dislocEnergyDensity qc c2 (ξ x)) ∂μΩ| ≤
      ∫ x in Ω, |dislocEnergyDensity qc c2 (slipDirDeriv φ β x) -
        dislocEnergyDensity qc c2 (ξ x)| ∂μΩ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ β x) - dislocEnergyDensity qc c2 (ξ x))
  have hmono := integral_mono (hIntβ.sub hIntξ).abs
    ((hIntGap1.const_mul qc).add (hIntGap2.const_mul (c2 / 2))) fun x ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]; rw [primalGap_def]
      linarith [abs_dislocEnergyDensity_sub_le hqc hc2 (slipDirDeriv φ β x) (ξ x)]
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hIntGap1.const_mul qc) (hIntGap2.const_mul (c2 / 2)),
    integral_const_mul, integral_const_mul, ← primalGapEnergyBound_def] at hmono
  exact le_trans hnorm hmono

/-- Mode I energy release rate $G(\kappa) = (\mu \kappa)^2 / E'$ for plane strain. -/
noncomputable def energyReleaseRate (mu nu kappa : ℝ) : ℝ :=
  (mu * kappa) ^ 2 / planeStrainModulus mu nu

lemma energyReleaseRate_def (mu nu kappa : ℝ) :
    energyReleaseRate mu nu kappa = (mu * kappa) ^ 2 / planeStrainModulus mu nu := by
  rw [energyReleaseRate]

/-- Normalized stress-intensity shielding increment $\Delta K_{\mathrm{shield}} =
\kappa_{\mathrm{init}} - \kappa_c$ (Appendix B.6). -/
noncomputable def shieldingIncrement (mu nu Gc kappaInit : ℝ) : ℝ :=
  kappaInit - griffithLoad mu nu Gc

lemma shieldingIncrement_def (mu nu Gc kappaInit : ℝ) :
    shieldingIncrement mu nu Gc kappaInit = kappaInit - griffithLoad mu nu Gc := by
  rw [shieldingIncrement]

/-- At the Griffith load $\kappa_c = \sqrt{E' G_c}/\mu$, the energy release rate equals $G_c$. -/
@[simp, grind =]
theorem energyReleaseRate_griffithLoad {mu nu Gc : ℝ}
    (hmu : 0 < mu) (hnu : nu < 1) (hGc : 0 ≤ Gc) :
    energyReleaseRate mu nu (griffithLoad mu nu Gc) = Gc := by
  rw [energyReleaseRate_def]; exact griffithLoad_sq_mul_planeStrainModulus hmu hnu hGc

/-- Exact relation $\kappa - \kappa_c = (\sqrt{G(\kappa)/G_c} - 1)\kappa_c$ for $\kappa \ge 0$. -/
theorem shieldingIncrement_eq_sqrt_ratio {mu nu Gc kappa : ℝ}
    (hmu : 0 < mu) (hnu : nu < 1) (hGc : 0 < Gc) (hk : 0 ≤ kappa) :
    shieldingIncrement mu nu Gc kappa =
      (Real.sqrt (energyReleaseRate mu nu kappa / Gc) - 1) * griffithLoad mu nu Gc := by
  have hE : 0 < planeStrainModulus mu nu := by
    rw [planeStrainModulus_def]; have : 0 < 1 - nu := sub_pos.mpr hnu; positivity
  have hκc : 0 < griffithLoad mu nu Gc := by rw [griffithLoad_def]; positivity
  have hratio : energyReleaseRate mu nu kappa / Gc = (kappa / griffithLoad mu nu Gc) ^ 2 := by
    rw [energyReleaseRate_def, griffithLoad_def, div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hratio, Real.sqrt_sq (by positivity), sub_mul, one_mul, div_mul_cancel₀ _ hκc.ne',
    shieldingIncrement_def]

/-- **Shielding Lower Bound (Appendix B.6)**:
If a crack fails to initiate at $\kappa_{\mathrm{hold}} \ge 0$ with $G_{\mathrm{init}} =
(\mu \kappa_{\mathrm{hold}})^2 / E' \ge G_c$, then $\kappa_{\mathrm{init}} \ge
\kappa_{\mathrm{hold}}$ satisfies $\Delta K_{\mathrm{shield}} = \kappa_{\mathrm{init}} - \kappa_c
\ge (\sqrt{G_{\mathrm{init}}/G_c} - 1)\kappa_c$ and
$\kappa_{\mathrm{init}}/\kappa_c \ge \sqrt{G_{\mathrm{init}}/G_c} \ge 1$. -/
theorem shieldingIncrement_ge_of_no_initiation {mu nu Gc kappaHold kappaInit : ℝ}
    (hmu : 0 < mu) (hnu : nu < 1) (hGc : 0 < Gc)
    (hkHold : 0 ≤ kappaHold) (hfail : kappaHold ≤ kappaInit)
    (hG : Gc ≤ energyReleaseRate mu nu kappaHold) :
    let Ginit := energyReleaseRate mu nu kappaHold
    (Real.sqrt (Ginit / Gc) - 1) * griffithLoad mu nu Gc ≤
        shieldingIncrement mu nu Gc kappaInit ∧
      1 ≤ Real.sqrt (Ginit / Gc) ∧
      Real.sqrt (Ginit / Gc) ≤ kappaInit / griffithLoad mu nu Gc := by
  intro Ginit
  have hE : 0 < planeStrainModulus mu nu := by
    rw [planeStrainModulus_def]; have : 0 < 1 - nu := sub_pos.mpr hnu; positivity
  have hκc : 0 < griffithLoad mu nu Gc := by rw [griffithLoad_def]; positivity
  have heq := shieldingIncrement_eq_sqrt_ratio hmu hnu hGc hkHold
  have hlb : (Real.sqrt (Ginit / Gc) - 1) * griffithLoad mu nu Gc ≤
      shieldingIncrement mu nu Gc kappaInit := by
    dsimp only [Ginit]; rw [← heq, shieldingIncrement_def, shieldingIncrement_def]; linarith
  have hrat : Real.sqrt (Ginit / Gc) ≤ kappaInit / griffithLoad mu nu Gc := by
    rw [shieldingIncrement_def] at hlb
    refine (le_div_iff₀ hκc).mpr ?_
    linarith [show (Real.sqrt (Ginit / Gc) - 1) * griffithLoad mu nu Gc =
      Real.sqrt (Ginit / Gc) * griffithLoad mu nu Gc - griffithLoad mu nu Gc by ring]
  exact ⟨hlb, Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hGc).mpr hG), hrat⟩

end PrimalGapAndShielding

/-! ### 5. Thermodynamic Decomposition and Zero Dissipative Toughening (`sec:coupled-null`) -/

section ZeroDissipativeToughening

/-- Stored elastic energy $E_{\mathrm{el}} = \int_\Omega g(\alpha)\psi_e(\boldsymbol{\varepsilon}
(\mathbf{u}) - \beta\mathbf{P})\,da$. -/
noncomputable def elasticEnergy (lam mu eta φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) ∂μΩ

lemma elasticEnergy_def (lam mu eta φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ) : elasticEnergy lam mu eta φ μΩ Ω u β α =
    ∫ x in Ω, degradation eta (α x) *
      elasticEnergyDensity lam mu (elasticStrain φ u β x) ∂μΩ := by rw [elasticEnergy]

/-- Reversible stored dislocation energy
$E_{\mathrm{dis}} = \int_\Omega \psi_d(\partial_s\beta)\,da$. -/
noncomputable def dislocEnergy (qc c2 φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (β : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, dislocEnergyDensity qc c2 (slipDirDeriv φ β x) ∂μΩ

lemma dislocEnergy_def (qc c2 φ : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (β : EuclideanSpace ℝ (Fin 2) → ℝ) : dislocEnergy qc c2 φ μΩ Ω β =
    ∫ x in Ω, dislocEnergyDensity qc c2 (slipDirDeriv φ β x) ∂μΩ := by rw [dislocEnergy]

/-- Irreversible AT2 fracture energy
$E_{\mathrm{cr}} = \int_\Omega \psi_c(\alpha, \nabla\alpha)\,da$. -/
noncomputable def fractureEnergy (Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2) ∂μΩ

lemma fractureEnergy_def (Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) : fractureEnergy Gc ell μΩ Ω α =
    ∫ x in Ω, fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2) ∂μΩ := by
  rw [fractureEnergy]

/-- Decomposed total coupled energy
$J = \int_\Omega (g(\alpha)\psi_e + \psi_d + \psi_c)\,da$. -/
noncomputable def coupledEnergy (lam mu eta φ qc c2 Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
    dislocEnergyDensity qc c2 (slipDirDeriv φ β x) +
    fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) ∂μΩ

lemma coupledEnergy_def (lam mu eta φ qc c2 Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    coupledEnergy lam mu eta φ qc c2 Gc ell μΩ Ω u β α =
      ∫ x in Ω, (degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x) +
        dislocEnergyDensity qc c2 (slipDirDeriv φ β x) +
        fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) ∂μΩ := by rw [coupledEnergy]

/-- Thermodynamic decomposition $J = E_{\mathrm{el}} + E_{\mathrm{dis}} + E_{\mathrm{cr}}$. -/
theorem coupledEnergy_eq_add (lam mu eta φ qc c2 Gc ell : ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hEl : IntegrableOn
      (fun x ↦ degradation eta (α x) * elasticEnergyDensity lam mu (elasticStrain φ u β x)) Ω μΩ)
    (hDis : IntegrableOn (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ β x)) Ω μΩ)
    (hCr : IntegrableOn
      (fun x ↦ fractureEnergyDensity Gc ell (α x) (‖fderiv ℝ α x‖ ^ 2)) Ω μΩ) :
    coupledEnergy lam mu eta φ qc c2 Gc ell μΩ Ω u β α =
      elasticEnergy lam mu eta φ μΩ Ω u β α +
        dislocEnergy qc c2 φ μΩ Ω β + fractureEnergy Gc ell μΩ Ω α := by
  have h12 := integral_add hEl hDis
  have h123 := integral_add (hEl.add hDis) hCr
  dsimp only [Pi.add_apply] at h12 h123
  rw [coupledEnergy_def, elasticEnergy_def, dislocEnergy_def, fractureEnergy_def]; linarith

/-- Energy-rate decomposition $dJ/da = dE_{\mathrm{el}}/da + dE_{\mathrm{dis}}/da +
dE_{\mathrm{cr}}/da$ along a crack-advance curve. -/
theorem coupledEnergy_hasDerivAt
    {lam mu eta φ qc c2 Gc ell a dEel dEdis dEcr : ℝ}
    {μΩ : Measure (EuclideanSpace ℝ (Fin 2))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {β α : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hInt : ∀ t, IntegrableOn
      (fun x ↦ degradation eta (α t x) *
        elasticEnergyDensity lam mu (elasticStrain φ (u t) (β t) x)) Ω μΩ ∧
      IntegrableOn (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ (β t) x)) Ω μΩ ∧
      IntegrableOn
        (fun x ↦ fractureEnergyDensity Gc ell (α t x) (‖fderiv ℝ (α t) x‖ ^ 2)) Ω μΩ)
    (hEl : HasDerivAt (fun t ↦ elasticEnergy lam mu eta φ μΩ Ω (u t) (β t) (α t)) dEel a)
    (hDis : HasDerivAt (fun t ↦ dislocEnergy qc c2 φ μΩ Ω (β t)) dEdis a)
    (hCr : HasDerivAt (fun t ↦ fractureEnergy Gc ell μΩ Ω (α t)) dEcr a) :
    HasDerivAt (fun t ↦ coupledEnergy lam mu eta φ qc c2 Gc ell μΩ Ω (u t) (β t) (α t))
      (dEel + dEdis + dEcr) a := by
  have heq : (fun t ↦ coupledEnergy lam mu eta φ qc c2 Gc ell μΩ Ω (u t) (β t) (α t)) =
      fun t ↦ elasticEnergy lam mu eta φ μΩ Ω (u t) (β t) (α t) +
        dislocEnergy qc c2 φ μΩ Ω (β t) + fractureEnergy Gc ell μΩ Ω (α t) := funext fun t ↦
    coupledEnergy_eq_add lam mu eta φ qc c2 Gc ell μΩ Ω (u t) (β t) (α t)
      (hInt t).1 (hInt t).2.1 (hInt t).2.2
  rw [heq]; exact (hEl.add hDis).add hCr

/-- Translation covariance $\partial_s(\beta_0(\cdot - c))(x) = (\partial_s\beta_0)(x - c)$. -/
theorem slipDirDeriv_comp_sub (φ : ℝ) {β₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x c : EuclideanSpace ℝ (Fin 2)} (hβ : DifferentiableAt ℝ β₀ (x - c)) :
    slipDirDeriv φ (fun y ↦ β₀ (y - c)) x = slipDirDeriv φ β₀ (x - c) := by
  have hcomp : HasFDerivAt (fun y ↦ β₀ (y - c))
      ((fderiv ℝ β₀ (x - c)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
    hβ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  rw [slipDirDeriv_def, slipDirDeriv_def, hcomp.fderiv]; rfl

/-- Translation invariance of $E_{\mathrm{dis}}$ on $\mathbb{R}^2$ under $\beta_0(\cdot - c)$
for any right-translation-invariant measure (including Lebesgue measure `volume`). -/
theorem dislocEnergy_translate_eq
    (qc c2 φ : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) [μΩ.IsAddRightInvariant]
    {β₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hβ : Differentiable ℝ β₀)
    (c : EuclideanSpace ℝ (Fin 2)) :
    dislocEnergy qc c2 φ μΩ Set.univ (fun y ↦ β₀ (y - c)) =
      dislocEnergy qc c2 φ μΩ Set.univ β₀ := by
  rw [dislocEnergy_def, dislocEnergy_def, setIntegral_univ, setIntegral_univ]
  have hpt : (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ (fun y ↦ β₀ (y - c)) x)) =
      fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ β₀ (x - c)) :=
    funext fun x ↦ by rw [slipDirDeriv_comp_sub φ (hβ (x - c))]
  rw [hpt]
  exact integral_sub_right_eq_self (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ β₀ x)) c

/-- For a rigidly translating steady-state cluster $\beta_a(x) = \beta_0(x - a \mathbf{v})$ on
$\mathbb{R}^2$, $E_{\mathrm{dis}}(a)$ is constant in $a$ and $dE_{\mathrm{dis}}/da = 0$. -/
theorem hasDerivAt_dislocEnergy_traveling
    (qc c2 φ : ℝ) (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) [μΩ.IsAddRightInvariant]
    {β₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hβ : Differentiable ℝ β₀)
    (v : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ dislocEnergy qc c2 φ μΩ Set.univ (fun y ↦ β₀ (y - t • v))) 0 a := by
  have hconst : (fun t : ℝ ↦ dislocEnergy qc c2 φ μΩ Set.univ (fun y ↦ β₀ (y - t • v))) =
      fun _ ↦ dislocEnergy qc c2 φ μΩ Set.univ β₀ :=
    funext fun t ↦ dislocEnergy_translate_eq qc c2 φ μΩ hβ (t • v)
  rw [hconst]; exact hasDerivAt_const a _

/-- Total dissipated resistance $\Gamma_{\mathrm{diss}} = dE_{\mathrm{cr}}/da +
d\mathcal{D}_{\mathrm{pl}}/da$, decomposing into irreversible damage and plastic dissipation. -/
def dissipatedResistance (dEcr dDissPl : ℝ) : ℝ := dEcr + dDissPl

lemma dissipatedResistance_def (dEcr dDissPl : ℝ) :
    dissipatedResistance dEcr dDissPl = dEcr + dDissPl := by rw [dissipatedResistance]

/-- **Zero Dissipative Toughening in the Dissipationless Limit**:
Because slip $\beta$ carries no irreversibility constraint ($\tau_f = 0$, plastic dissipation rate
$d\mathcal{D}_{\mathrm{pl}}/da = 0$) and $E_{\mathrm{dis}}$ is reversible stored energy:
in an unbounded steady-traveling cluster $\beta_a(x) = \beta_0(x - a \mathbf{v})$,
$dE_{\mathrm{dis}}/da = 0$, $dJ/da = dE_{\mathrm{el}}/da + dE_{\mathrm{cr}}/da$, and
$\Gamma(0) = dE_{\mathrm{cr}}/da$ (zero dissipative toughening above the fracture energy rate). -/
theorem zero_dissipative_toughening
    {lam mu eta φ qc c2 Gc ell a dEel dEcr : ℝ}
    (μΩ : Measure (EuclideanSpace ℝ (Fin 2))) [μΩ.IsAddRightInvariant]
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hβ₀ : Differentiable ℝ β₀)
    (v : EuclideanSpace ℝ (Fin 2))
    (hInt : ∀ t, IntegrableOn
      (fun x ↦ degradation eta (α t x) * elasticEnergyDensity lam mu
        (elasticStrain φ (u t) (fun y ↦ β₀ (y - t • v)) x)) Set.univ μΩ ∧
      IntegrableOn
        (fun x ↦ dislocEnergyDensity qc c2 (slipDirDeriv φ (fun y ↦ β₀ (y - t • v)) x))
        Set.univ μΩ ∧
      IntegrableOn
        (fun x ↦ fractureEnergyDensity Gc ell (α t x) (‖fderiv ℝ (α t) x‖ ^ 2)) Set.univ μΩ)
    (hEl : HasDerivAt
      (fun t ↦ elasticEnergy lam mu eta φ μΩ Set.univ (u t) (fun y ↦ β₀ (y - t • v)) (α t))
      dEel a)
    (hCr : HasDerivAt (fun t ↦ fractureEnergy Gc ell μΩ Set.univ (α t)) dEcr a) :
    HasDerivAt
        (fun t ↦ dislocEnergy qc c2 φ μΩ Set.univ (fun y ↦ β₀ (y - t • v))) 0 a ∧
      HasDerivAt (fun t ↦ coupledEnergy lam mu eta φ qc c2 Gc ell μΩ Set.univ
          (u t) (fun y ↦ β₀ (y - t • v)) (α t)) (dEel + dEcr) a ∧
      dissipatedResistance dEcr 0 = dEcr := by
  have hDis := hasDerivAt_dislocEnergy_traveling qc c2 φ μΩ hβ₀ v a
  have hJ := coupledEnergy_hasDerivAt hInt hEl hDis hCr
  rw [add_zero] at hJ
  exact ⟨hDis, hJ, by rw [dissipatedResistance_def, add_zero]⟩

end ZeroDissipativeToughening

end Papers.arxiv_2608_04781

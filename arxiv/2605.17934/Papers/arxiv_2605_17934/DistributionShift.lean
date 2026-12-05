module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2605_17934.Coverage

import PaperLib.Probability.Coupling.PseudoMinorization

/-!
# C-SymmPI Near-Conditional Coverage under Distribution Shift

This module formalizes the near-conditional coverage guarantee of C-SymmPI under distribution shift
(when $\mathcal{G}$-distributional invariance need not hold) from Section 3.2.2 and Appendix G.3 of
Shen and Yu, *Conditional Predictive Inference for General Structured Data with Group Symmetries*
(`arXiv:2605.17934v1`), under standard Lean axioms.

## Main declarations

* `probTVDist`, `probTVDist_eq_iSup_abs`, `probTVDist_self`, `probTVDist_comm`,
  `probTVDist_nonneg`, `abs_measureReal_sub_le_probTVDist`,
  `probTVDist_map_eq_zero_of_isDistInvariant`, `abs_integral_sub_le_two_mul_probTVDist`:
  probability-scale total variation distance $\mathrm{TV}(P, Q) = \frac{1}{2} \mathrm{tvDist}(P, Q)$
  and the bounded test-function integral difference inequality
  $|\int \varphi\,dP - \int \varphi\,dQ| \le 2 B\,\mathrm{TV}(P, Q)$.
* `shiftPenaltyError`, `shiftPenaltyError_eq_penaltyError_of_inv`,
  `shiftPenaltyError_eq_penaltyError`, `shiftInterpError`,
  `shiftInterpError_eq_interpError_of_isDistInvariant`: distribution-shift penalty and interpolation
  error functionals $\varepsilon_{\mathrm{pen}}^{\mathrm{shift}}$ and
  $\varepsilon_{\mathrm{int}}^{\mathrm{shift}}$ and their reductions to `penaltyError` and
  `interpError` under orbit invariance and $\mathcal{G}$-distributional invariance.
* `cSymmpi_distribution_shift_coverage`: Theorem 3.2, bounding
  the weighted conditional coverage residual by
  $\varepsilon_{\mathrm{pen}}^{\mathrm{shift}} + \varepsilon_{\mathrm{int}}^{\mathrm{shift}} +
  2 (1 + \alpha) B \mathbb{E}_G[\mathrm{TV}(P, P_{\rho(G)Z})]$.
* `cSymmpi_distribution_shift_rhs_eq_of_isDistInvariant` and
  `cSymmpi_near_conditional_coverage_of_distribution_shift`: reduction showing that when
  $\mathcal{G}$-distributional invariance holds, the distribution-shift bound specializes back to
  Theorem 3.1.
* `exists_distribution_shift_nonvacuous_witness`: concrete non-degenerate joint non-vacuity witness
  on $S_2 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,2)$ acting on $\{0, 1\}^2$ under a non-invariant
  probability measure $P$ with strictly positive orbit-averaged total variation distance and
  strictly positive weighted coverage residual.

## Source correspondence

* Section 3.2.2, Theorem 3.2 (`\label{thm:distribution_shift}`, `method.tex:126-146`) and
  Appendix G.3 (`\label{sec:proof_distribution_shift}`, `appendix.tex:597-660`):
  `probTVDist`, `abs_integral_sub_le_two_mul_probTVDist`, `shiftPenaltyError`,
  `shiftInterpError`, `cSymmpi_distribution_shift_coverage`,
  `cSymmpi_distribution_shift_rhs_eq_of_isDistInvariant`,
  `cSymmpi_near_conditional_coverage_of_distribution_shift`.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-! ### Probability-Scale Total Variation Distance -/

/-- Probability-scale total variation distance between two measures $P$ and $Q$ on a measurable
space $\mathcal{Z}$: $\mathrm{TV}(P, Q) = \frac{1}{2} \mathrm{tvDist}(P, Q)$, coinciding with
$\sup_{A \in \Sigma_{\mathcal{Z}}} |P(A) - Q(A)|$ whenever $P(\mathcal{Z}) = Q(\mathcal{Z}) <
\infty$. -/
noncomputable def probTVDist {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) : ℝ :=
  MeasureTheory.tvDist P Q / 2

theorem probTVDist_def {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) :
    probTVDist P Q = MeasureTheory.tvDist P Q / 2 := by
  unfold probTVDist; rfl

/-- For finite equal-mass measures $P$ and $Q$ (in particular any two probability measures),
`probTVDist P Q` coincides with $\sup_{A \in \Sigma_{\mathcal{Z}}} |P(A) - Q(A)|$. -/
theorem probTVDist_eq_iSup_abs {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z}
    [IsFiniteMeasure P] (h : P Set.univ = Q Set.univ) :
    probTVDist P Q = ⨆ (A : Set Z) (_ : MeasurableSet A), |P.real A - Q.real A| := by
  rw [probTVDist_def]
  exact ProbabilityTheory.tvDist_div_two_eq_iSup_abs h

@[simp, grind =]
theorem probTVDist_self {Z : Type*} [MeasurableSpace Z] (P : Measure Z) :
    probTVDist P P = 0 := by
  rw [probTVDist_def, MeasureTheory.tvDist_self, zero_div]

theorem probTVDist_comm {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) :
    probTVDist P Q = probTVDist Q P := by
  rw [probTVDist_def, probTVDist_def, MeasureTheory.tvDist_comm]

theorem probTVDist_nonneg {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) :
    0 ≤ probTVDist P Q := by
  rw [probTVDist_def]
  exact div_nonneg MeasureTheory.tvDist_nonneg zero_le_two

/-- For finite equal-mass measures $P$ and $Q$ and any measurable set $A$,
$|P(A) - Q(A)| \le \mathrm{TV}(P, Q)$. -/
theorem abs_measureReal_sub_le_probTVDist {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z}
    [IsFiniteMeasure P] (h : P Set.univ = Q Set.univ) {A : Set Z} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ probTVDist P Q := by
  rw [probTVDist_def]
  exact ProbabilityTheory.abs_measureReal_sub_le_tvDist_div_two h hA

/-- Under `IsDistInvariant ρ P`, the total variation distance between $P$ and the pushforward
`Measure.map (ρ g) P` vanishes for every $g \in \mathcal{G}$. -/
theorem probTVDist_map_eq_zero_of_isDistInvariant {G Z : Type*} [MeasurableSpace Z]
    {ρ : G → Z → Z} {P : Measure Z} (hdist : IsDistInvariant ρ P) (g : G) :
    probTVDist P (Measure.map (ρ g) P) = 0 := by
  rw [(isDistInvariant_def ρ P).mp hdist g, probTVDist_self]

/-- For any bounded function $\varphi : \mathcal{Z} \to \mathbb{R}$ with $|\varphi(z)| \le B$ and
any finite measure $\mu$, $|\int \varphi\,d\mu| \le B\,\mu(\mathcal{Z})$. -/
private theorem abs_integral_le_mul_measureReal_univ {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {φ : Z → ℝ} {B : ℝ}
    (hφ : Integrable φ μ) (hB : ∀ z : Z, |φ z| ≤ B) :
    |∫ z, φ z ∂μ| ≤ B * μ.real Set.univ := by
  calc |∫ z, φ z ∂μ| ≤ ∫ z, |φ z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Z, B ∂μ := integral_mono hφ.norm (integrable_const B) hB
    _ = B * μ.real Set.univ := by simp [mul_comm]

/-- Bounded test-function total-variation integral inequality: for any finite measures $P, Q$ on
$\mathcal{Z}$ and any integrable function $\varphi : \mathcal{Z} \to \mathbb{R}$ bounded by
$|\varphi(z)| \le B$,
$\left|\int_{\mathcal{Z}} \varphi\,dP - \int_{\mathcal{Z}} \varphi\,dQ\right| \le
2 B\,\mathrm{TV}(P, Q)$. -/
theorem abs_integral_sub_le_two_mul_probTVDist {Z : Type*} [MeasurableSpace Z]
    {P Q : Measure Z} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {φ : Z → ℝ} {B : ℝ} (hφP : Integrable φ P) (hφQ : Integrable φ Q)
    (hB : ∀ z : Z, |φ z| ≤ B) :
    |(∫ z, φ z ∂P) - (∫ z, φ z ∂Q)| ≤ 2 * B * probTVDist P Q := by
  have : IsFiniteMeasure (P ⊓ Q) := isFiniteMeasure_of_le P inf_le_left
  have : IsFiniteMeasure (P - (P ⊓ Q)) := isFiniteMeasure_of_le P Measure.sub_le
  have : IsFiniteMeasure (Q - (P ⊓ Q)) := isFiniteMeasure_of_le Q Measure.sub_le
  have hφ_inf : Integrable φ (P ⊓ Q) := hφP.mono_measure inf_le_left
  have hφ_Psub : Integrable φ (P - (P ⊓ Q)) := hφP.mono_measure Measure.sub_le
  have hφ_Qsub : Integrable φ (Q - (P ⊓ Q)) := hφQ.mono_measure Measure.sub_le
  have hP_decomp : (P - (P ⊓ Q)) + (P ⊓ Q) = P := Measure.sub_add_cancel_of_le inf_le_left
  have hQ_decomp : (Q - (P ⊓ Q)) + (P ⊓ Q) = Q := Measure.sub_add_cancel_of_le inf_le_right
  have hP_int : (∫ z, φ z ∂P) = (∫ z, φ z ∂(P - (P ⊓ Q))) + (∫ z, φ z ∂(P ⊓ Q)) := by
    nth_rw 1 [← hP_decomp]
    exact integral_add_measure hφ_Psub hφ_inf
  have hQ_int : (∫ z, φ z ∂Q) = (∫ z, φ z ∂(Q - (P ⊓ Q))) + (∫ z, φ z ∂(P ⊓ Q)) := by
    nth_rw 1 [← hQ_decomp]
    exact integral_add_measure hφ_Qsub hφ_inf
  have hdiff :
      (∫ z, φ z ∂P) - (∫ z, φ z ∂Q) =
        (∫ z, φ z ∂(P - (P ⊓ Q))) - (∫ z, φ z ∂(Q - (P ⊓ Q))) := by
    linarith
  rw [hdiff, probTVDist_def]
  have h1 := abs_integral_le_mul_measureReal_univ (P - (P ⊓ Q)) hφ_Psub hB
  have h2 := abs_integral_le_mul_measureReal_univ (Q - (P ⊓ Q)) hφ_Qsub hB
  have htv := ProbabilityTheory.tvDist_eq_sub_inf_real_univ_add (μ := P) (ν := Q)
  have hB_tv :
      B * (P - (P ⊓ Q)).real Set.univ + B * (Q - (P ⊓ Q)).real Set.univ =
        2 * B * (tvDist P Q / 2) := by
    rw [htv]; ring
  have htri := abs_sub (∫ z, φ z ∂(P - (P ⊓ Q))) (∫ z, φ z ∂(Q - (P ⊓ Q)))
  linarith

/-! ### Section 3.2.2: Distribution-Shift Penalty and Interpolation Errors -/

/-- The distribution-shift penalty error
$\varepsilon_{\mathrm{pen}}^{\mathrm{shift}} =
\left|\mathbb{E}_{G, Z}[D_f \mathcal{R}(\hat{t}_{\rho(G)Z})]\right|$. -/
noncomputable def shiftPenaltyError {G Z O : Type*} [Fintype G] [MeasurableSpace Z]
    (P : Measure Z) (ρ : G → Z → Z) (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) : ℝ :=
  |(1 / (Fintype.card G : ℝ)) * ∑ g : G, ∫ z, dirDeriv R (t_hat (ρ g z)) f ∂P|

theorem shiftPenaltyError_def {G Z O : Type*} [Fintype G] [MeasurableSpace Z]
    (P : Measure Z) (ρ : G → Z → Z) (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) :
    shiftPenaltyError P ρ R t_hat f =
      |(1 / (Fintype.card G : ℝ)) * ∑ g : G, ∫ z, dirDeriv R (t_hat (ρ g z)) f ∂P| := by
  unfold shiftPenaltyError; rfl

/-- When $\hat{t}_{\rho(g)z} = \hat{t}_z$ for all $g \in \mathcal{G}$ and $z \in \mathcal{Z}$,
`shiftPenaltyError` coincides identically with `penaltyError`. -/
theorem shiftPenaltyError_eq_penaltyError_of_inv {G Z O : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Z] (P : Measure Z) (ρ : G → Z → Z) (R : (O → ℝ) → ℝ)
    {t_hat : Z → O → ℝ} (ht_inv : ∀ g : G, ∀ z : Z, t_hat (ρ g z) = t_hat z) (f : O → ℝ) :
    shiftPenaltyError P ρ R t_hat f = penaltyError P R t_hat f := by
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [shiftPenaltyError_def, penaltyError_def]
  simp [ht_inv, hcard_ne]

/-- Under `IsDistInvariant ρ P`, `shiftPenaltyError` reduces identically to `penaltyError`. -/
theorem shiftPenaltyError_eq_penaltyError {G Z O : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Z] {P : Measure Z} {ρ : G → Z → Z} (hdist : IsDistInvariant ρ P)
    (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) (f : O → ℝ) (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (hdir_meas : AEStronglyMeasurable (fun z ↦ dirDeriv R (t_hat z) f) P) :
    shiftPenaltyError P ρ R t_hat f = penaltyError P R t_hat f := by
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [shiftPenaltyError_def, penaltyError_def]
  have heach : ∀ g : G,
      (∫ z, dirDeriv R (t_hat (ρ g z)) f ∂P) = ∫ z, dirDeriv R (t_hat z) f ∂P := fun g ↦
    hdist.integral_comp g (hρ g) hdir_meas
  simp [heach, hcard_ne]

/-- The distribution-shift interpolation error
$\varepsilon_{\mathrm{int}}^{\mathrm{shift}} =
\mathbb{E}_{G, Z}[|f(\mathrm{obs}(\rho(G)Z))|
\mathbf{1}\{\psi(V(\rho(G)Z)) = \hat{t}_{\rho(G)Z}(\mathrm{obs}(\rho(G)Z))\}]$. -/
noncomputable def shiftInterpError {G Z O Ztilde : Type*} [Fintype G] [MeasurableSpace Z]
    (P : Measure Z) (ρ : G → Z → Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (f : O → ℝ) : ℝ :=
  (1 / (Fintype.card G : ℝ)) *
    ∑ g : G, ∫ z, (if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then
      |f (obs (ρ g z))| else 0) ∂P

theorem shiftInterpError_def {G Z O Ztilde : Type*} [Fintype G] [MeasurableSpace Z]
    (P : Measure Z) (ρ : G → Z → Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (f : O → ℝ) :
    shiftInterpError P ρ obs V ψ t_hat f =
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, ∫ z, (if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then
          |f (obs (ρ g z))| else 0) ∂P := by
  unfold shiftInterpError; rfl

/-- Under `IsDistInvariant ρ P`, `shiftInterpError` reduces identically to `interpError`. -/
theorem shiftInterpError_eq_interpError_of_isDistInvariant {G Z O Ztilde : Type*}
    [Fintype G] [Nonempty G] [MeasurableSpace Z] {P : Measure Z} {ρ : G → Z → Z}
    (hdist : IsDistInvariant ρ P) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → O → ℝ) (f : O → ℝ) (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (hitp_meas : AEStronglyMeasurable
      (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P) :
    shiftInterpError P ρ obs V ψ t_hat f = interpError P obs V ψ t_hat f := by
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [shiftInterpError_def]
  have heach : ∀ g : G,
      (∫ z, (if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then |f (obs (ρ g z))| else 0) ∂P) =
        interpError P obs V ψ t_hat f := fun g ↦
    cSymmpi_integral_interp_orbit_eq hdist obs V ψ t_hat f g (hρ g) hitp_meas
  simp [heach, hcard_ne]

/-! ### Theorem 3.2: Near-Conditional Coverage under Distribution Shift -/

/-- Near-conditional coverage guarantee of C-SymmPI under distribution shift (Theorem 3.2): when
$\mathcal{G}$-distributional invariance need not hold, for any probability measure $P$ on
$\mathcal{Z}$ and any bounded test function $f : \mathcal{O} \to \mathbb{R}$ with
$|f(o)| \le B$,
$\left|\mathbb{E}_Z[f(\mathrm{obs}(Z))(\mathbf{1}\{Z \in
T^{\mathrm{C\text{-}SymmPI}}(\mathrm{obs}(Z))\} - (1 - \alpha))]\right| \le
\varepsilon_{\mathrm{pen}}^{\mathrm{shift}} + \varepsilon_{\mathrm{int}}^{\mathrm{shift}} +
2 (1 + \alpha) B \mathbb{E}_G[\mathrm{TV}(P, P_{\rho(G)Z})]$. -/
theorem cSymmpi_distribution_shift_coverage {G Z O Ztilde : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hequiv : IsDetEquivariant ρ ρtilde V)
    {t_hat : Z → O → ℝ} (ht : IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat)
    (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (f : O → ℝ) {B : ℝ} (hB : ∀ o : O, |f o| ≤ B)
    (hres_meas : AEStronglyMeasurable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hres_map_meas : ∀ g : G, AEStronglyMeasurable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)))
      (Measure.map (ρ g) P))
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_g_int : ∀ g : G, Integrable
      (fun z ↦ if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then |f (obs (ρ g z))| else 0) P) :
    |∫ z, f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| ≤
      shiftPenaltyError P ρ R t_hat f + shiftInterpError P ρ obs V ψ t_hat f +
        2 * (1 + α) * B *
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G, probTVDist P (Measure.map (ρ g) P)) := by
  classical
  let φ : Z → ℝ := fun z ↦
    f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))
  let itp : G → Z → ℝ := fun g z ↦
    if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then |f (obs (ρ g z))| else 0
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hcard_nonneg : 0 ≤ (1 / (Fintype.card G : ℝ)) := by positivity
  obtain ⟨z₀⟩ : Nonempty Z := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hB_nonneg : 0 ≤ B := (abs_nonneg (f (obs z₀))).trans (hB (obs z₀))
  have hφ_bdd : ∀ z : Z, |φ z| ≤ (1 + α) * B := fun z ↦ by
    dsimp [φ]
    rw [abs_mul, mul_comm (1 + α) B]
    exact mul_le_mul (hB (obs z))
      (abs_covIndicator_sub_one_sub_le obs (cSymmpiSet obs V ψ t_hat) hα₀ hα₁ z)
      (abs_nonneg _) hB_nonneg
  have hφP_int : Integrable φ P :=
    Integrable.of_bound hres_meas ((1 + α) * B) (Eventually.of_forall hφ_bdd)
  have hφQ_int : ∀ g : G, Integrable φ (Measure.map (ρ g) P) := fun g ↦ by
    have : IsProbabilityMeasure (Measure.map (ρ g) P) :=
      (Measure.isProbabilityMeasure_map_iff (hρ g)).mpr inferInstance
    exact Integrable.of_bound (hres_map_meas g) ((1 + α) * B) (Eventually.of_forall hφ_bdd)
  have hφ_comp_int : ∀ g : G, Integrable (fun z ↦ φ (ρ g z)) P := fun g ↦
    (hφQ_int g).comp_aemeasurable (hρ g)
  have htermI_each : ∀ g : G,
      |(∫ z, φ z ∂P) - (∫ z, φ (ρ g z) ∂P)| ≤
        2 * ((1 + α) * B) * probTVDist P (Measure.map (ρ g) P) := fun g ↦ by
    have : IsProbabilityMeasure (Measure.map (ρ g) P) :=
      (Measure.isProbabilityMeasure_map_iff (hρ g)).mpr inferInstance
    have hmap_eq : (∫ z, φ z ∂(Measure.map (ρ g) P)) = ∫ z, φ (ρ g z) ∂P :=
      integral_map (hρ g) (hres_map_meas g)
    rw [← hmap_eq]
    exact abs_integral_sub_le_two_mul_probTVDist hφP_int (hφQ_int g) hφ_bdd
  have htermI :
      |(∫ z, φ z ∂P) -
          (1 / (Fintype.card G : ℝ)) * (∑ g : G, ∫ z, φ (ρ g z) ∂P)| ≤
        2 * (1 + α) * B *
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G, probTVDist P (Measure.map (ρ g) P)) := by
    have hconst :
        (∫ z, φ z ∂P) =
          (1 / (Fintype.card G : ℝ)) * ∑ _g : G, ∫ z, φ z ∂P := by
      simp [hcard_ne]
    nth_rw 1 [hconst]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hcard_nonneg]
    have hsum_le :
        |∑ g : G, ((∫ z, φ z ∂P) - (∫ z, φ (ρ g z) ∂P))| ≤
          ∑ g : G, (2 * ((1 + α) * B) * probTVDist P (Measure.map (ρ g) P)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ ↦ htermI_each g)
    rw [← Finset.mul_sum] at hsum_le
    calc (1 / (Fintype.card G : ℝ)) * |∑ g : G, ((∫ z, φ z ∂P) - (∫ z, φ (ρ g z) ∂P))|
        ≤ (1 / (Fintype.card G : ℝ)) *
            ((2 * ((1 + α) * B)) * ∑ g : G, probTVDist P (Measure.map (ρ g) P)) :=
          mul_le_mul_of_nonneg_left hsum_le hcard_nonneg
      _ = 2 * (1 + α) * B *
            ((1 / (Fintype.card G : ℝ)) * ∑ g : G, probTVDist P (Measure.map (ρ g) P)) := by
          ring
  have havg_φ_int :
      Integrable (fun z ↦ (1 / (Fintype.card G : ℝ)) * (∑ g : G, φ (ρ g z))) P :=
    (integrable_finsetSum Finset.univ fun g _ ↦ hφ_comp_int g).const_mul _
  have havg_itp_int :
      Integrable (fun z ↦ (1 / (Fintype.card G : ℝ)) * (∑ g : G, itp g z)) P :=
    (integrable_finsetSum Finset.univ fun g _ ↦ hitp_g_int g).const_mul _
  have htermII_add :
      |((1 / (Fintype.card G : ℝ)) * (∑ g : G, ∫ z, φ (ρ g z) ∂P)) +
          (∫ z, dirDeriv R (t_hat z) f ∂P)| ≤
        shiftInterpError P ρ obs V ψ t_hat f := by
    rw [← integral_finsetSum Finset.univ (fun g _ ↦ hφ_comp_int g),
      ← integral_const_mul, ← integral_add havg_φ_int hdir_int, shiftInterpError_def]
    rw [← integral_finsetSum Finset.univ (fun g _ ↦ hitp_g_int g), ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono (havg_φ_int.add hdir_int).norm havg_itp_int fun z ↦ ?_
    exact cSymmpi_orbit_error_le ρ ρtilde obs V ψ α hR hequiv ht z f
  have ht_inv : ∀ g : G, ∀ z : Z, t_hat (ρ g z) = t_hat z :=
    ((isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mp ht).1
  have htermII :
      |(1 / (Fintype.card G : ℝ)) * (∑ g : G, ∫ z, φ (ρ g z) ∂P)| ≤
        shiftPenaltyError P ρ R t_hat f + shiftInterpError P ρ obs V ψ t_hat f := by
    rw [shiftPenaltyError_eq_penaltyError_of_inv P ρ R ht_inv f, penaltyError_def]
    have h1 := abs_add_le
      (((1 / (Fintype.card G : ℝ)) * (∑ g : G, ∫ z, φ (ρ g z) ∂P)) +
        (∫ z, dirDeriv R (t_hat z) f ∂P))
      (-(∫ z, dirDeriv R (t_hat z) f ∂P))
    rw [add_neg_cancel_right, abs_neg] at h1
    linarith
  have htri := abs_add_le
    ((∫ z, φ z ∂P) - (1 / (Fintype.card G : ℝ)) * (∑ g : G, ∫ z, φ (ρ g z) ∂P))
    ((1 / (Fintype.card G : ℝ)) * (∑ g : G, ∫ z, φ (ρ g z) ∂P))
  rw [sub_add_cancel] at htri
  linarith

/-- Under $\mathcal{G}$-distributional invariance (`IsDistInvariant ρ P`), the total variation term
in Theorem 3.2 vanishes and `shiftPenaltyError` and `shiftInterpError` reduce to `penaltyError` and
`interpError`, so the right-hand side of Theorem 3.2 coincides with Theorem 3.1. -/
theorem cSymmpi_distribution_shift_rhs_eq_of_isDistInvariant {G Z O Ztilde : Type*}
    [Fintype G] [Nonempty G] [MeasurableSpace Z] (P : Measure Z)
    (ρ : G → Z → Z) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (R : (O → ℝ) → ℝ) (t_hat : Z → O → ℝ) (α : ℝ) (f : O → ℝ) (B : ℝ)
    (hdist : IsDistInvariant ρ P) (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (hdir_meas : AEStronglyMeasurable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_meas : AEStronglyMeasurable
      (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P) :
    shiftPenaltyError P ρ R t_hat f + shiftInterpError P ρ obs V ψ t_hat f +
        2 * (1 + α) * B *
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G, probTVDist P (Measure.map (ρ g) P)) =
      penaltyError P R t_hat f + interpError P obs V ψ t_hat f := by
  rw [shiftPenaltyError_eq_penaltyError hdist R t_hat f hρ hdir_meas,
    shiftInterpError_eq_interpError_of_isDistInvariant hdist obs V ψ t_hat f hρ hitp_meas]
  simp [probTVDist_map_eq_zero_of_isDistInvariant hdist]

/-- Specialization of Theorem 3.2 back to Theorem 3.1: when `IsDistInvariant ρ P` holds for a
bounded test function $f$, `cSymmpi_distribution_shift_coverage` recovers the bound
`penaltyError P R t_hat f + interpError P obs V ψ t_hat f`. -/
theorem cSymmpi_near_conditional_coverage_of_distribution_shift {G Z O Ztilde : Type*}
    [Fintype G] [Nonempty G] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (ρ : G → Z → Z) (ρtilde : G → Ztilde → Ztilde) (obs : Z → O) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {R : (O → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hdist : IsDistInvariant ρ P) (hequiv : IsDetEquivariant ρ ρtilde V)
    {t_hat : Z → O → ℝ} (ht : IsCSymmpiThreshold ρ ρtilde obs V ψ α R t_hat)
    (hρ : ∀ g : G, AEMeasurable (ρ g) P)
    (f : O → ℝ) {B : ℝ} (hB : ∀ o : O, |f o| ≤ B)
    (hres_meas : AEStronglyMeasurable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α))) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable
      (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0) P) :
    |∫ z, f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| ≤
      penaltyError P R t_hat f + interpError P obs V ψ t_hat f := by
  have hres_map_meas : ∀ g : G, AEStronglyMeasurable
      (fun z ↦ f (obs z) * (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - α)))
      (Measure.map (ρ g) P) := fun g ↦ by
    rwa [(isDistInvariant_def ρ P).mp hdist g]
  have hitp_g_int : ∀ g : G, Integrable
      (fun z ↦ if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then |f (obs (ρ g z))| else 0)
      P := fun g ↦ by
    have hmap : Integrable
        (fun z ↦ if ψ (V z) = t_hat z (obs z) then |f (obs z)| else 0)
        (Measure.map (ρ g) P) := by
      rwa [(isDistInvariant_def ρ P).mp hdist g]
    exact hmap.comp_aemeasurable (hρ g)
  have hbound := cSymmpi_distribution_shift_coverage P ρ ρtilde obs V ψ hα₀ hα₁ hR hequiv ht hρ
    f hB hres_meas hres_map_meas hdir_int hitp_g_int
  rwa [cSymmpi_distribution_shift_rhs_eq_of_isDistInvariant P ρ obs V ψ R t_hat α f B hdist hρ
    hdir_int.aestronglyMeasurable hitp_int.aestronglyMeasurable] at hbound

/-! ### Concrete Non-Degenerate Distribution-Shift Joint Non-Vacuity Witness -/

/-- Expansion of an orbit sum over $S_2 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,2)$ into $(0, 1)$ and
$(1, 0)$. -/
private theorem sum_perm_fin2 (F : Fin 2 × Fin 2 → ℝ) :
    (∑ g : Equiv.Perm (Fin 2), F (g⁻¹ 0, g⁻¹ 1)) = F (0, 1) + F (1, 0) := by
  classical
  let g₀ : Equiv.Perm (Fin 2) := 1
  let g₁ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let s : Finset (Equiv.Perm (Fin 2)) := {g₀, g₁}
  have hg₀₁ : g₀ ∉ ({g₁} : Finset (Equiv.Perm (Fin 2))) := by decide
  have hs_card : s.card = Fintype.card (Equiv.Perm (Fin 2)) := by
    simp only [s, Finset.card_insert_of_notMem hg₀₁, Finset.card_singleton, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s hs_card
  have hp₀ : (g₀⁻¹ 0, g₀⁻¹ 1) = (0, 1) := by decide
  have hp₁ : (g₁⁻¹ 0, g₁⁻¹ 1) = (1, 0) := by decide
  rw [← hs_univ]
  simp only [s, Finset.sum_insert hg₀₁, Finset.sum_singleton, hp₀, hp₁]

private theorem half_pinball_zero_sq_nonneg (u : ℝ) :
    0 ≤ (1 / 2 : ℝ) * pinballLoss (1 / 2) u 0 + u ^ 2 := by
  have h := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) u 0
  positivity

private theorem fifteen_64ths_le_half_pinball_one_sq (v : ℝ) :
    15 / 64 ≤ (1 / 2 : ℝ) * pinballLoss (1 / 2) v 1 + v ^ 2 := by
  rcases le_total v 1 with hv | hv
  · rw [pinballLoss_eq_of_le (1 / 2) v 1 hv]
    nlinarith [sq_nonneg (v - 1 / 8)]
  · rw [pinballLoss_eq_of_ge (1 / 2) v 1 hv]
    nlinarith [sq_nonneg (v - 1 / 8)]

private theorem seven_16ths_le_pinball_one_sq (u : ℝ) :
    7 / 16 ≤ pinballLoss (1 / 2) u 1 + u ^ 2 := by
  rcases le_total u 1 with hu | hu
  · rw [pinballLoss_eq_of_le (1 / 2) u 1 hu]
    nlinarith [sq_nonneg (u - 1 / 4)]
  · rw [pinballLoss_eq_of_ge (1 / 2) u 1 hu]
    nlinarith [sq_nonneg (u - 1 / 4)]

/-- Non-degenerate intended-domain joint non-vacuity witness for Theorem 3.2
(`cSymmpi_distribution_shift_coverage`): for $G = S_2 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,2)$ acting
by coordinate permutation on $Z = \mathrm{Fin}\,2 \to \mathrm{Bool}$ with a non-invariant
probability measure $P = \frac{1}{4}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,0)} +
\frac{1}{8}\delta_{(0,1)} + \frac{1}{8}\delta_{(1,1)}$, observation map $\mathrm{obs}(z) = z_0$,
equivariant map $V = \mathrm{id}$, score $\psi(z) = \mathbf{1}\{z_1 = \mathrm{true}\}$,
$\alpha = 1/2$, quadratic regularizer $\mathcal{R}(t) = t(\mathrm{true})^2 + t(\mathrm{false})^2$,
and non-constant bounded weighting function $f(b) = 2\mathbf{1}\{b\} - \mathbf{1}\{\neg b\}$,
$P$ is not $G$-invariant (`¬ IsDistInvariant ρ P`), the total variation distance under swap is
strictly positive, all hypotheses of `cSymmpi_distribution_shift_coverage` hold simultaneously, and
the distribution-shift coverage inequality holds. -/
theorem exists_distribution_shift_nonvacuous_witness :
    let P : Measure (Fin 2 → Bool) :=
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![false, false] +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ![true, false] +
      (8 : ℝ≥0∞)⁻¹ • Measure.dirac ![false, true] +
      (8 : ℝ≥0∞)⁻¹ • Measure.dirac ![true, true]
    let ρ : Equiv.Perm (Fin 2) → (Fin 2 → Bool) → (Fin 2 → Bool) := permAction
    let obs : (Fin 2 → Bool) → Bool := fun z ↦ z 0
    let V : (Fin 2 → Bool) → (Fin 2 → Bool) := id
    let ψ : (Fin 2 → Bool) → ℝ := fun z ↦ if z 1 then 1 else 0
    let R : (Bool → ℝ) → ℝ := fun t ↦ (t true) ^ 2 + (t false) ^ 2
    let f : Bool → ℝ := fun b ↦ if b then 2 else -1
    ∃ t_hat : (Fin 2 → Bool) → Bool → ℝ,
      IsProbabilityMeasure P ∧
      ¬ IsDistInvariant ρ P ∧
      0 < probTVDist P (Measure.map (ρ (Equiv.swap 0 1)) P) ∧
      0 < (1 / (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)) *
        ∑ g : Equiv.Perm (Fin 2), probTVDist P (Measure.map (ρ g) P) ∧
      (∃ (g : Equiv.Perm (Fin 2)) (z : Fin 2 → Bool), ρ g z ≠ z) ∧
      (∃ (g : Equiv.Perm (Fin 2)) (z : Fin 2 → Bool), obs (ρ g z) ≠ obs z) ∧
      (∃ z₁ z₂ : Fin 2 → Bool, t_hat z₁ ≠ t_hat z₂) ∧
      f true ≠ f false ∧
      IsConvexDirDiff R ∧
      IsDetEquivariant ρ ρ V ∧
      (∀ z : Fin 2 → Bool, ∀ t : Bool → ℝ,
        cSymmpiObj ρ ρ obs V ψ (1 / 2) R z (t_hat z) ≤
          cSymmpiObj ρ ρ obs V ψ (1 / 2) R z t) ∧
      IsCSymmpiThreshold ρ ρ obs V ψ (1 / 2) R t_hat ∧
      (∀ g : Equiv.Perm (Fin 2), AEMeasurable (ρ g) P) ∧
      (∀ b : Bool, |f b| ≤ (2 : ℝ)) ∧
      AEStronglyMeasurable (fun z ↦ f (obs z) *
        (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ)))) P ∧
      (∀ g : Equiv.Perm (Fin 2), AEStronglyMeasurable (fun z ↦ f (obs z) *
        (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ))))
        (Measure.map (ρ g) P)) ∧
      Integrable (fun z ↦ dirDeriv R (t_hat z) f) P ∧
      (∀ g : Equiv.Perm (Fin 2), Integrable
        (fun z ↦ if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then
          |f (obs (ρ g z))| else 0) P) ∧
      |∫ z, f (obs z) *
        (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ))) ∂P| ≤
        shiftPenaltyError P ρ R t_hat f + shiftInterpError P ρ obs V ψ t_hat f +
          2 * (1 + (1 / 2 : ℝ)) * (2 : ℝ) *
            ((1 / (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)) *
              ∑ g : Equiv.Perm (Fin 2), probTVDist P (Measure.map (ρ g) P)) := by
  classical
  intro P ρ obs V ψ R f
  let wt : (Fin 2 → Bool) → ℕ := fun z ↦ ∑ i : Fin 2, if z i then 1 else 0
  let t_hat : (Fin 2 → Bool) → Bool → ℝ := fun z b ↦
    match b with
    | true => if wt z = 2 then 1 / 4 else 0
    | false => if wt z = 1 then 1 / 8 else 0
  have hwt_perm : ∀ (g : Equiv.Perm (Fin 2)) (z : Fin 2 → Bool), wt (ρ g z) = wt z := by
    intro g z
    dsimp [wt, ρ]
    exact Fintype.sum_equiv g⁻¹ _ _ fun i ↦ by simp [permAction_apply]
  have ht_inv : ∀ (g : Equiv.Perm (Fin 2)) (z : Fin 2 → Bool), t_hat (ρ g z) = t_hat z := by
    intro g z
    ext b
    cases b <;> simp [t_hat, hwt_perm]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp [P]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]
    have h8 : (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]
    rw [h4, h2, h8, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let g_swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have htv_pos : 0 < probTVDist P (Measure.map (ρ g_swap) P) := by
    let z₁₀ : Fin 2 → Bool := ![true, false]
    let z₀₀ : Fin 2 → Bool := ![false, false]
    let z₀₁ : Fin 2 → Bool := ![false, true]
    let z₁₁ : Fin 2 → Bool := ![true, true]
    have hmeas_sing : MeasurableSet ({z₁₀} : Set (Fin 2 → Bool)) := MeasurableSet.singleton z₁₀
    have hne₀₀ : z₀₀ ≠ z₁₀ := by decide
    have hne₀₁ : z₀₁ ≠ z₁₀ := by decide
    have hne₁₁ : z₁₁ ≠ z₁₀ := by decide
    have hP_sing : P {z₁₀} = (2 : ℝ≥0∞)⁻¹ := by
      dsimp [P]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas_sing]
      rw [Set.indicator_of_notMem hne₀₀, Set.indicator_of_mem rfl,
        Set.indicator_of_notMem hne₀₁, Set.indicator_of_notMem hne₁₁]
      simp
    have hmap_pre : ρ g_swap ⁻¹' ({z₁₀} : Set (Fin 2 → Bool)) = {z₀₁} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ρ, g_swap]
      constructor
      · intro h
        ext i
        fin_cases i
        · have h1 := congr_fun h 1
          simpa [permAction_apply, z₁₀, z₀₁] using h1
        · have h0 := congr_fun h 0
          simpa [permAction_apply, z₁₀, z₀₁] using h0
      · rintro rfl
        ext i
        fin_cases i <;> simp [permAction_apply, z₁₀, z₀₁]
    have hQ_sing : (Measure.map (ρ g_swap) P) {z₁₀} = (8 : ℝ≥0∞)⁻¹ := by
      rw [Measure.map_apply (measurable_permAction g_swap) hmeas_sing, hmap_pre]
      have h00 : z₀₀ ≠ z₀₁ := by decide
      have h10 : z₁₀ ≠ z₀₁ := by decide
      have h11 : z₁₁ ≠ z₀₁ := by decide
      dsimp [P]
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.singleton z₀₁)]
      rw [Set.indicator_of_notMem h00, Set.indicator_of_notMem h10,
        Set.indicator_of_mem rfl, Set.indicator_of_notMem h11]
      simp
    have huniv : P Set.univ = (Measure.map (ρ g_swap) P) Set.univ := by
      have : IsProbabilityMeasure (Measure.map (ρ g_swap) P) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_permAction g_swap).aemeasurable).mpr inferInstance
      simp
    have hdiff : |P.real {z₁₀} - (Measure.map (ρ g_swap) P).real {z₁₀}| = 3 / 8 := by
      rw [Measure.real, Measure.real, hP_sing, hQ_sing, ENNReal.toReal_inv, ENNReal.toReal_inv]
      norm_num
    have hle := abs_measureReal_sub_le_probTVDist huniv hmeas_sing
    rw [hdiff] at hle
    linarith
  have hnot_dist : ¬ IsDistInvariant ρ P := fun hdist ↦ by
    have hz := probTVDist_map_eq_zero_of_isDistInvariant hdist g_swap
    linarith
  have havg_tv_pos :
      0 < (1 / (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)) *
        ∑ g : Equiv.Perm (Fin 2), probTVDist P (Measure.map (ρ g) P) := by
    have hcard_pos : (0 : ℝ) < 1 / (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) := by
      have hc : 0 < Fintype.card (Equiv.Perm (Fin 2)) := Fintype.card_pos
      positivity
    have hsum_pos :
        0 < ∑ g : Equiv.Perm (Fin 2), probTVDist P (Measure.map (ρ g) P) :=
      Finset.sum_pos' (fun g _ ↦ probTVDist_nonneg P (Measure.map (ρ g) P))
        ⟨g_swap, Finset.mem_univ g_swap, htv_pos⟩
    exact mul_pos hcard_pos hsum_pos
  have hact_nontriv : ∃ (g : Equiv.Perm (Fin 2)) (z : Fin 2 → Bool), ρ g z ≠ z := by
    refine ⟨g_swap, ![true, false], fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    simp [ρ, g_swap, permAction_apply] at h0
  have hobs_nontriv : ∃ (g : Equiv.Perm (Fin 2)) (z : Fin 2 → Bool), obs (ρ g z) ≠ obs z := by
    refine ⟨g_swap, ![true, false], fun h ↦ ?_⟩
    simp [obs, ρ, g_swap, permAction_apply] at h
  have ht_nontriv : ∃ z₁ z₂ : Fin 2 → Bool, t_hat z₁ ≠ t_hat z₂ := by
    refine ⟨![false, false], ![true, true], fun h ↦ ?_⟩
    have htrue := congr_fun h true
    have hw0 : wt ![false, false] = 0 := by dsimp [wt]; rw [Fin.sum_univ_two]; simp
    have hw2 : wt ![true, true] = 2 := by dsimp [wt]; rw [Fin.sum_univ_two]; simp
    simp [t_hat, hw0, hw2] at htrue
  have hf_nontriv : f true ≠ f false := by simp [f]; norm_num
  have hR : IsConvexDirDiff R := by
    have heq : R = fun g : Bool → ℝ ↦ ∑ b : Bool, (1 : ℝ) * (g (id b)) ^ 2 := by
      ext g
      simp [R]
    rw [heq]
    exact isConvexDirDiff_weightedSqNorm (fun _ ↦ zero_le_one) id
  have hequiv : IsDetEquivariant ρ ρ V := (isDetEquivariant_def ρ ρ V).mpr fun _ _ ↦ rfl
  have hmin : ∀ z : Fin 2 → Bool, ∀ t : Bool → ℝ,
      cSymmpiObj ρ ρ obs V ψ (1 / 2) R z (t_hat z) ≤
        cSymmpiObj ρ ρ obs V ψ (1 / 2) R z t := by
    intro z t
    have hcard_g : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    have hobj_eq : ∀ t' : Bool → ℝ,
        cSymmpiObj ρ ρ obs V ψ (1 / 2) R z t' =
          (1 / 2 : ℝ) *
            (pinballLoss (1 / 2) (t' (z 0)) (if z 1 then 1 else 0) +
              pinballLoss (1 / 2) (t' (z 1)) (if z 0 then 1 else 0)) +
            ((t' true) ^ 2 + (t' false) ^ 2) := by
      intro t'
      rw [cSymmpiObj_def, hcard_g]
      have hsum := sum_perm_fin2 (fun p : Fin 2 × Fin 2 ↦
        pinballLoss (1 / 2) (t' (z p.1)) (if z p.2 then 1 else 0))
      have hterm :
          (∑ g : Equiv.Perm (Fin 2),
            pinballLoss (1 / 2) (t' (obs (ρ g z))) (ψ (ρ g (V z)))) =
          ∑ g : Equiv.Perm (Fin 2),
            pinballLoss (1 / 2) (t' (z (g⁻¹ 0))) (if z (g⁻¹ 1) then 1 else 0) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [obs, ρ, V, ψ, permAction_apply]
      rw [hterm, hsum]
      norm_num [R]
    rw [hobj_eq (t_hat z), hobj_eq t]
    have hpin_half_zero : pinballLoss (1 / 2) 0 0 = 0 := pinballLoss_self (1 / 2) 0
    have hpin_quarter_one : pinballLoss (1 / 2) (1 / 4) 1 = 3 / 8 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 4) 1 (by norm_num)]; norm_num
    have hpin_eighth_one : pinballLoss (1 / 2) (1 / 8) 1 = 7 / 16 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 8) 1 (by norm_num)]; norm_num
    cases hz0 : z 0 <;> cases hz1 : z 1
    · have hwt : wt z = 0 := by dsimp [wt]; rw [Fin.sum_univ_two]; simp [hz0, hz1]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero]
      have hpin := pinballLoss_nonneg (α := 1 / 2) (by norm_num) (by norm_num) (t false) 0
      have ha : 0 ≤ (t true) ^ 2 := sq_nonneg (t true)
      have hb : 0 ≤ (t false) ^ 2 := sq_nonneg (t false)
      linarith
    · have hwt : wt z = 1 := by dsimp [wt]; rw [Fin.sum_univ_two]; simp [hz0, hz1]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 1 / 8 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_eighth_one]
      have ha := half_pinball_zero_sq_nonneg (t true)
      have hb := fifteen_64ths_le_half_pinball_one_sq (t false)
      linarith
    · have hwt : wt z = 1 := by dsimp [wt]; rw [Fin.sum_univ_two]; simp [hz0, hz1]
      have htt : t_hat z true = 0 := by simp [t_hat, hwt]
      have htf : t_hat z false = 1 / 8 := by simp [t_hat, hwt]
      simp only [Bool.false_eq_true, ↓reduceIte, htt, htf, hpin_half_zero, hpin_eighth_one]
      have ha := half_pinball_zero_sq_nonneg (t true)
      have hb := fifteen_64ths_le_half_pinball_one_sq (t false)
      linarith
    · have hwt : wt z = 2 := by dsimp [wt]; rw [Fin.sum_univ_two]; simp [hz0, hz1]
      have htt : t_hat z true = 1 / 4 := by simp [t_hat, hwt]
      have htf : t_hat z false = 0 := by simp [t_hat, hwt]
      simp only [↓reduceIte, htt, htf, hpin_quarter_one]
      have ha := seven_16ths_le_pinball_one_sq (t true)
      have hb : 0 ≤ (t false) ^ 2 := sq_nonneg (t false)
      linarith
  have ht : IsCSymmpiThreshold ρ ρ obs V ψ (1 / 2) R t_hat :=
    (isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr ⟨ht_inv, fun z f' ε ↦ hmin z (t_hat z + ε • f')⟩
  have hρ_meas : ∀ g : Equiv.Perm (Fin 2), AEMeasurable (ρ g) P := fun g ↦
    (measurable_permAction g).aemeasurable
  have hf_bdd : ∀ b : Bool, |f b| ≤ (2 : ℝ) := fun b ↦ by cases b <;> norm_num [f]
  have hres_meas : AEStronglyMeasurable (fun z ↦ f (obs z) *
      (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ)))) P :=
    (measurable_of_finite _).aestronglyMeasurable
  have hres_map_meas : ∀ g : Equiv.Perm (Fin 2), AEStronglyMeasurable (fun z ↦ f (obs z) *
      (covIndicator obs (cSymmpiSet obs V ψ t_hat) z - (1 - (1 / 2 : ℝ))))
      (Measure.map (ρ g) P) := fun _ ↦
    (measurable_of_finite _).aestronglyMeasurable
  have hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P :=
    Integrable.of_finite
  have hitp_g_int : ∀ g : Equiv.Perm (Fin 2), Integrable
      (fun z ↦ if ψ (V (ρ g z)) = t_hat (ρ g z) (obs (ρ g z)) then
        |f (obs (ρ g z))| else 0) P := fun _ ↦
    Integrable.of_finite
  exact ⟨t_hat, hP_prob, hnot_dist, htv_pos, havg_tv_pos, hact_nontriv, hobs_nontriv, ht_nontriv,
    hf_nontriv, hR, hequiv, hmin, ht, hρ_meas, hf_bdd, hres_meas, hres_map_meas, hdir_int,
    hitp_g_int, cSymmpi_distribution_shift_coverage P ρ ρ obs V ψ (by norm_num) (by norm_num) hR
      hequiv ht hρ_meas f hf_bdd hres_meas hres_map_meas hdir_int hitp_g_int⟩

end Papers.arxiv_2605_17934

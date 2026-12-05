module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# Generalised Projective Integration Scheme and Butcher Tableau Equivalence

Formalization of the Generalised Projective Integration (GPI) algorithm, its explicit
Runge--Kutta Butcher tableau representation, final-micro-step independence, and special-case
multiscale method reductions on canonical `ButcherTableau` and `forwardEulerStep` carriers.

## Main declarations

  - `gpiMicroTimes`, `gpiMicroStates`, `gpiExtendMicroSteps`, `gpiEulerMicroStep`, `gpiSlope`,
    `gpiMesoStep`, `gpiRatio`, `gpiExtrapolationForm`, `gpiMesoStep_eq_extrapolationForm`,
    `gpiMacroStep`, `gpiMesoStartTime`: three-scale GPI rollout and projective extrapolation.
  - `gpiButcherTableau`, `gpiButcherTableau_congr`, `gpiButcherTableau_isExplicit`,
    `gpiButcherTableau_isNodeConsistent`, `gpiButcherTableau_isOrderOne`,
    `gpiButcherTableau_weights_nonneg`, `gpiMesoStep_euler_eq_nonAutExplicitStep`,
    `gpiMesoStep_euler_autonomous_eq`, `gpiMesoStep_euler_independent_of_last`:
    explicit Runge--Kutta representation via `ButcherTableau.explicitStepNonauto` and
    `ButcherTableau.explicitStep`, plus final-step independence.
  - `gpiButcherTableau_zero`, `gpiMesoStep_zero_euler`, `gpiMacroStep_one_eq_mesoStep`,
    `gpiButcherTableau_one`, `gpiMacroStep_euler_independent_of_last`,
    `gpiMacroStep_one_euler_eq_nonAutExplicitStep`, `gpiMacroStep_one_zero_euler`,
    `gpiMesoStep_one_euler_eq`, `gpiMacroStep_euler_eq_foldl`,
    `gpiMacroStep_uniform_flavors`, `gpiMacroStep_vshmm`, `gpiMacroStartTime`,
    `gpiOuterRollout`, `gpiOuterRollout_euler_independent_of_last`,
    `gpiOuterRollout_euler_eq_foldl`, `gpiOuterRollout_pi`, `gpiOuterRollout_pd`,
    `gpiOuterRollout_flavors`, `gpiOuterRollout_vshmm`:
    special-case reductions to `PI`, `PD`, `GPD-I`, `PRK1`, `HMM`, `FLAVORS`, `VSHMM`, and `BA`,
    plus multi-macro outer rollout over `[t₀, T]`.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Micro_Discretisation_General}`--`\label{eqn:Micro_Discretisation}`,
    `\label{table:GPI_Generalised}`.

## Formalization Notes

None for the definitions and general identities in this module.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_02419

/-! ### Multiscale GPI Micro, Meso, and Macro Rollout -/

section MicroTimesAndStates

/-- Micro time levels `T^{n,m,p}` generated from initial time `t₀` and step sizes `δT`. -/
def gpiMicroTimes (t₀ : ℝ) (δT : ℕ → ℝ) : ℕ → ℝ
  | 0 => t₀
  | p + 1 => gpiMicroTimes t₀ δT p + δT p
@[simp, grind =] lemma gpiMicroTimes_zero (t₀ : ℝ) (δT : ℕ → ℝ) :
    gpiMicroTimes t₀ δT 0 = t₀ := rfl
@[simp, grind =] lemma gpiMicroTimes_succ (t₀ : ℝ) (δT : ℕ → ℝ) (p : ℕ) :
    gpiMicroTimes t₀ δT (p + 1) = gpiMicroTimes t₀ δT p + δT p := rfl
/-- Closed-form sum representation of `gpiMicroTimes`. -/
lemma gpiMicroTimes_eq_add_sum (t₀ : ℝ) (δT : ℕ → ℝ) (p : ℕ) :
    gpiMicroTimes t₀ δT p = t₀ + ∑ j ∈ Finset.range p, δT j := by
  induction p with
  | zero => simp
  | succ k ih => rw [gpiMicroTimes_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Inner micro-integrator state sequence `u^{n,m,p}` driven by non-autonomous step map `Φ`. -/
def gpiMicroStates {E : Type*} (Φ : ℝ → ℝ → E → E) (t₀ : ℝ) (δT : ℕ → ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | p + 1 => Φ (gpiMicroTimes t₀ δT p) (δT p) (gpiMicroStates Φ t₀ δT u₀ p)
@[simp, grind =] lemma gpiMicroStates_zero {E : Type*} (Φ : ℝ → ℝ → E → E) (t₀ : ℝ)
    (δT : ℕ → ℝ) (u₀ : E) : gpiMicroStates Φ t₀ δT u₀ 0 = u₀ := rfl
@[simp, grind =] lemma gpiMicroStates_succ {E : Type*} (Φ : ℝ → ℝ → E → E) (t₀ : ℝ)
    (δT : ℕ → ℝ) (u₀ : E) (p : ℕ) :
    gpiMicroStates Φ t₀ δT u₀ (p + 1) =
      Φ (gpiMicroTimes t₀ δT p) (δT p) (gpiMicroStates Φ t₀ δT u₀ p) := rfl

/-- Zero-extended sequence on `ℕ` obtained from a finite micro-step vector `δT`. -/
def gpiExtendMicroSteps {M : ℕ} (δT : Fin (M + 1) → ℝ) (p : ℕ) : ℝ :=
  if hp : p < M + 1 then δT ⟨p, hp⟩ else 0
lemma gpiExtendMicroSteps_def {M : ℕ} (δT : Fin (M + 1) → ℝ) (p : ℕ) :
    gpiExtendMicroSteps δT p = if hp : p < M + 1 then δT ⟨p, hp⟩ else 0 := rfl
@[simp, grind =] lemma gpiExtendMicroSteps_of_lt {M : ℕ} (δT : Fin (M + 1) → ℝ) {p : ℕ}
    (hp : p < M + 1) : gpiExtendMicroSteps δT p = δT ⟨p, hp⟩ := by
  simp [gpiExtendMicroSteps_def, hp]
@[simp, grind =] lemma gpiExtendMicroSteps_fin {M : ℕ} (δT : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    gpiExtendMicroSteps δT i.1 = δT i := by simpa using gpiExtendMicroSteps_of_lt δT i.2

private lemma gpiMicroTimes_congr_le (t₀ : ℝ) {δT₁ δT₂ : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, δT₁ j = δT₂ j) :
    gpiMicroTimes t₀ δT₁ k = gpiMicroTimes t₀ δT₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [gpiMicroTimes_succ, gpiMicroTimes_succ, ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h m (Nat.lt_succ_self m)]

private lemma gpiMicroStates_congr_le {E : Type*} (Φ : ℝ → ℝ → E → E) (t₀ : ℝ)
    {δT₁ δT₂ : ℕ → ℝ} (u₀ : E) {k : ℕ} (h : ∀ j < k, δT₁ j = δT₂ j) :
    gpiMicroStates Φ t₀ δT₁ u₀ k = gpiMicroStates Φ t₀ δT₂ u₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hlt : ∀ j < m, δT₁ j = δT₂ j := fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [gpiMicroStates_succ, gpiMicroStates_succ, gpiMicroTimes_congr_le t₀ hlt,
      h m (Nat.lt_succ_self m), ih hlt]
end MicroTimesAndStates

section MesoAndMacroRollout

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Non-autonomous forward Euler micro-integrator step `u + h • F t u`. -/
def gpiEulerMicroStep (F : ℝ → E → E) (t h : ℝ) (u : E) : E := forwardEulerStep (F t) h u
lemma gpiEulerMicroStep_def (F : ℝ → E → E) (t h : ℝ) (u : E) :
    gpiEulerMicroStep F t h u = forwardEulerStep (F t) h u := rfl
@[simp, grind =] lemma gpiEulerMicroStep_apply (F : ℝ → E → E) (t h : ℝ) (u : E) :
    gpiEulerMicroStep F t h u = u + h • F t u := forwardEulerStep_apply (F t) h u

private lemma gpiMicroStates_euler_eq_add_sum (F : ℝ → E → E) (t₀ : ℝ) (δT : ℕ → ℝ) (u₀ : E)
    (k : ℕ) :
    gpiMicroStates (gpiEulerMicroStep F) t₀ δT u₀ k =
      u₀ + ∑ p ∈ Finset.range k, δT p •
        F (gpiMicroTimes t₀ δT p) (gpiMicroStates (gpiEulerMicroStep F) t₀ δT u₀ p) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [gpiMicroStates_succ, gpiEulerMicroStep_apply, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- Projective derivative estimate `(uNext - uCurr) / δT_last` from the final micro step. -/
noncomputable def gpiSlope (uCurr uNext : E) (δT_last : ℝ) : E := δT_last⁻¹ • (uNext - uCurr)
lemma gpiSlope_def (uCurr uNext : E) (δT_last : ℝ) :
    gpiSlope uCurr uNext δT_last = δT_last⁻¹ • (uNext - uCurr) := rfl
@[simp, grind =] lemma gpiSlope_apply (uCurr uNext : E) (δT_last : ℝ) :
    gpiSlope uCurr uNext δT_last = δT_last⁻¹ • (uNext - uCurr) := rfl

/-- Single GPI mesoscopic step advancing `u₀` across `[t₀, t₀ + dT]` using `M + 1` micro steps
`δT` and projective extrapolation over the remainder `dT - ∑ p, δT p`. -/
noncomputable def gpiMesoStep (Φ : ℝ → ℝ → E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (u₀ : E) : E :=
  let states := gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀
  let rem := dT - ∑ p : Fin (M + 1), δT p
  states (M + 1) + rem • gpiSlope (states M) (states (M + 1)) (δT (Fin.last M))
lemma gpiMesoStep_def (Φ : ℝ → ℝ → E → E) (M : ℕ) (t₀ dT : ℝ) (δT : Fin (M + 1) → ℝ) (u₀ : E) :
    gpiMesoStep Φ M t₀ dT δT u₀ =
      gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ (M + 1) +
        (dT - ∑ p : Fin (M + 1), δT p) •
          gpiSlope (gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ M)
            (gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ (M + 1)) (δT (Fin.last M)) := rfl
@[simp, grind =] lemma gpiMesoStep_apply (Φ : ℝ → ℝ → E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (u₀ : E) :
    gpiMesoStep Φ M t₀ dT δT u₀ =
      gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ (M + 1) +
        (dT - ∑ p : Fin (M + 1), δT p) •
          gpiSlope (gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ M)
            (gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ (M + 1)) (δT (Fin.last M)) := rfl

/-- Projective extrapolation ratio `R = (dT - ∑ p, δT p) / δT (Fin.last M)`. -/
noncomputable def gpiRatio (M : ℕ) (dT : ℝ) (δT : Fin (M + 1) → ℝ) : ℝ :=
  (dT - ∑ p : Fin (M + 1), δT p) / δT (Fin.last M)
lemma gpiRatio_def (M : ℕ) (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    gpiRatio M dT δT = (dT - ∑ p : Fin (M + 1), δT p) / δT (Fin.last M) := rfl
@[simp, grind =] lemma gpiRatio_apply (M : ℕ) (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    gpiRatio M dT δT = (dT - ∑ p : Fin (M + 1), δT p) / δT (Fin.last M) := rfl

/-- Algebraic extrapolation form `(R + 1) • uM1 - R • uM` of a projective step. -/
def gpiExtrapolationForm (R : ℝ) (uM uM1 : E) : E := (R + 1) • uM1 - R • uM
lemma gpiExtrapolationForm_def (R : ℝ) (uM uM1 : E) :
    gpiExtrapolationForm R uM uM1 = (R + 1) • uM1 - R • uM := rfl
@[simp, grind =] lemma gpiExtrapolationForm_apply (R : ℝ) (uM uM1 : E) :
    gpiExtrapolationForm R uM uM1 = (R + 1) • uM1 - R • uM := rfl

/-- Equivalence between the projective-slope form and extrapolation-ratio form of a GPI
mesoscopic step when the final micro step `δT (Fin.last M)` is nonzero. -/
theorem gpiMesoStep_eq_extrapolationForm (Φ : ℝ → ℝ → E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (u₀ : E) (hlast : δT (Fin.last M) ≠ 0) :
    gpiMesoStep Φ M t₀ dT δT u₀ =
      gpiExtrapolationForm (gpiRatio M dT δT)
        (gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ M)
        (gpiMicroStates Φ t₀ (gpiExtendMicroSteps δT) u₀ (M + 1)) := by
  have hmul : (dT - ∑ p : Fin (M + 1), δT p) * (δT (Fin.last M))⁻¹ =
      gpiRatio M dT δT * (δT (Fin.last M) * (δT (Fin.last M))⁻¹) := by
    rw [mul_inv_cancel₀ hlast, mul_one, gpiRatio_apply, div_eq_mul_inv]
  rw [gpiMesoStep_apply, gpiSlope_apply, gpiExtrapolationForm_apply, smul_smul, hmul,
    mul_inv_cancel₀ hlast, mul_one, add_smul, one_smul, smul_sub]
  abel

/-- Full GPI macroscopic step composing `l` mesoscopic steps over subintervals `dT` with micro
counts `M` and micro-step profiles `δT`. -/
noncomputable def gpiMacroStep (Φ : ℝ → ℝ → E → E) :
    (l : ℕ) → ℝ → (Fin l → ℝ) → (M : Fin l → ℕ) → ((m : Fin l) → Fin (M m + 1) → ℝ) → E → E
  | 0, _, _, _, _, u₀ => u₀
  | l + 1, t₀, dT, M, δT, u₀ =>
      gpiMacroStep Φ l (t₀ + dT 0) (fun m ↦ dT m.succ) (fun m ↦ M m.succ) (fun m ↦ δT m.succ)
        (gpiMesoStep Φ (M 0) t₀ (dT 0) (δT 0) u₀)
@[simp] lemma gpiMacroStep_zero (Φ : ℝ → ℝ → E → E) (t₀ : ℝ) (dT : Fin 0 → ℝ)
    (M : Fin 0 → ℕ) (δT : (m : Fin 0) → Fin (M m + 1) → ℝ) (u₀ : E) :
    gpiMacroStep Φ 0 t₀ dT M δT u₀ = u₀ := rfl
@[simp] lemma gpiMacroStep_succ (Φ : ℝ → ℝ → E → E) (l : ℕ) (t₀ : ℝ) (dT : Fin (l + 1) → ℝ)
    (M : Fin (l + 1) → ℕ) (δT : (m : Fin (l + 1)) → Fin (M m + 1) → ℝ) (u₀ : E) :
    gpiMacroStep Φ (l + 1) t₀ dT M δT u₀ =
      gpiMacroStep Φ l (t₀ + dT 0) (fun m ↦ dT m.succ) (fun m ↦ M m.succ) (fun m ↦ δT m.succ)
        (gpiMesoStep Φ (M 0) t₀ (dT 0) (δT 0) u₀) := rfl

/-- Starting time of the `m`-th mesoscopic subinterval within a GPI macro step. -/
def gpiMesoStartTime {l : ℕ} (t₀ : ℝ) (dT : Fin l → ℝ) (m : Fin l) : ℝ :=
  t₀ + ∑ j : Fin l, if j < m then dT j else 0
lemma gpiMesoStartTime_def {l : ℕ} (t₀ : ℝ) (dT : Fin l → ℝ) (m : Fin l) :
    gpiMesoStartTime t₀ dT m = t₀ + ∑ j : Fin l, if j < m then dT j else 0 := rfl
@[simp, grind =] lemma gpiMesoStartTime_apply {l : ℕ} (t₀ : ℝ) (dT : Fin l → ℝ) (m : Fin l) :
    gpiMesoStartTime t₀ dT m = t₀ + ∑ j : Fin l, if j < m then dT j else 0 := rfl
@[grind =] lemma gpiMesoStartTime_zero {l : ℕ} (t₀ : ℝ) (dT : Fin (l + 1) → ℝ) :
    gpiMesoStartTime t₀ dT 0 = t₀ := by simp
@[grind =] lemma gpiMesoStartTime_succ {l : ℕ} (t₀ : ℝ) (dT : Fin (l + 1) → ℝ)
    (m : Fin l) :
    gpiMesoStartTime t₀ dT m.succ = gpiMesoStartTime (t₀ + dT 0) (fun k ↦ dT k.succ) m := by
  simp only [gpiMesoStartTime_apply, Fin.sum_univ_succ, Fin.succ_pos, ↓reduceIte,
    Fin.succ_lt_succ_iff]
  ring
end MesoAndMacroRollout

/-! ### Explicit Butcher Tableau Representation and Equivalence -/

section ButcherTableauGPI

/-- Explicit `(M + 1)`-stage Butcher tableau representing a single GPI mesoscopic step of length
`dT` and micro steps `δT : Fin (M + 1) → ℝ`. -/
noncomputable def gpiButcherTableau {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    ButcherTableau (M + 1) where
  matrix := Matrix.of fun i j ↦ if j < i then δT j / dT else 0
  weights := fun i ↦ if i < Fin.last M then δT i / dT else 1 - ∑ j : Fin M, δT j.castSucc / dT
  nodes := fun i ↦ ∑ j : Fin (M + 1), if j < i then δT j / dT else 0
lemma gpiButcherTableau_def {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    gpiButcherTableau dT δT =
      ⟨Matrix.of fun i j ↦ if j < i then δT j / dT else 0,
       fun i ↦ if i < Fin.last M then δT i / dT else 1 - ∑ j : Fin M, δT j.castSucc / dT,
       fun i ↦ ∑ j : Fin (M + 1), if j < i then δT j / dT else 0⟩ := rfl
@[simp, grind =] lemma gpiButcherTableau_matrix_apply {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ)
    (i j : Fin (M + 1)) :
    (gpiButcherTableau dT δT).matrix i j = if j < i then δT j / dT else 0 := rfl
@[simp, grind =] lemma gpiButcherTableau_weights_apply {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    (gpiButcherTableau dT δT).weights i =
      if i < Fin.last M then δT i / dT else 1 - ∑ j : Fin M, δT j.castSucc / dT := rfl
@[simp, grind =] lemma gpiButcherTableau_nodes_apply {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    (gpiButcherTableau dT δT).nodes i =
      ∑ j : Fin (M + 1), if j < i then δT j / dT else 0 := rfl
lemma gpiButcherTableau_nodes_eq_sum_filter {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    (gpiButcherTableau dT δT).nodes i = ∑ j ∈ Finset.univ.filter (· < i), δT j / dT := by
  rw [gpiButcherTableau_nodes_apply, Finset.sum_filter]
@[grind =] lemma gpiButcherTableau_weights_castSucc {M : ℕ} (dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (j : Fin M) :
    (gpiButcherTableau dT δT).weights j.castSucc = δT j.castSucc / dT := by
  simp [Fin.castSucc_lt_last j]
@[grind =] lemma gpiButcherTableau_weights_last {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    (gpiButcherTableau dT δT).weights (Fin.last M) = 1 - ∑ j : Fin M, δT j.castSucc / dT := by
  simp

/-- The GPI Butcher tableau is independent of the final micro step `δT (Fin.last M)`. -/
theorem gpiButcherTableau_congr {M : ℕ} (dT : ℝ) {δT₁ δT₂ : Fin (M + 1) → ℝ}
    (hagree : ∀ j : Fin (M + 1), j.1 < M → δT₁ j = δT₂ j) :
    gpiButcherTableau dT δT₁ = gpiButcherTableau dT δT₂ := by
  have hcast : ∀ j : Fin M, δT₁ j.castSucc = δT₂ j.castSucc := fun j ↦ hagree j.castSucc j.2
  ext i j
  · simp only [gpiButcherTableau_matrix_apply]
    split_ifs with hji
    · rw [hagree j (lt_of_lt_of_le hji (Nat.le_of_lt_succ i.2))]
    · rfl
  · simp only [gpiButcherTableau_weights_apply]
    split_ifs with hi
    · rw [hagree i (Fin.lt_def.mp hi)]
    · simp only [hcast]
  · simp only [gpiButcherTableau_nodes_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hki
    · rw [hagree k (lt_of_lt_of_le hki (Nat.le_of_lt_succ i.2))]
    · rfl

/-- Every GPI Butcher tableau is explicit. -/
theorem gpiButcherTableau_isExplicit {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    (gpiButcherTableau dT δT).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij; simp [not_lt_of_ge hij]

/-- Every GPI Butcher tableau is node-consistent (`c_i = ∑ j, a_{ij}`). -/
theorem gpiButcherTableau_isNodeConsistent {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    (gpiButcherTableau dT δT).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; simp

/-- Every GPI Butcher tableau satisfies the order-1 consistency condition `∑ i, b_i = 1`. -/
theorem gpiButcherTableau_isOrderOne {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) :
    (gpiButcherTableau dT δT).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_castSucc]; simp

/-- Nonnegativity of all quadrature weights of `gpiButcherTableau` when `0 < dT`, all micro steps
are nonnegative, and `∑ j, δT j ≤ dT` (i.e. `0 ≤ R`). -/
theorem gpiButcherTableau_weights_nonneg {M : ℕ} {dT : ℝ} {δT : Fin (M + 1) → ℝ}
    (hdT : 0 < dT) (hδT : ∀ j : Fin (M + 1), 0 ≤ δT j)
    (hsum : ∑ j : Fin (M + 1), δT j ≤ dT) (i : Fin (M + 1)) :
    0 ≤ (gpiButcherTableau dT δT).weights i := by
  rw [gpiButcherTableau_weights_apply]
  split_ifs with hi
  · exact div_nonneg (hδT i) hdT.le
  · rw [sub_nonneg, ← Finset.sum_div]
    have hcast : ∑ j : Fin M, δT j.castSucc ≤ ∑ j : Fin (M + 1), δT j := by
      rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (hδT (Fin.last M))
    exact (div_le_one hdT).mpr (hcast.trans hsum)

section EquivalenceAndReductions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_fin_lt_eq_sum_range {α : Type*} [AddCommMonoid α] {M : ℕ}
    (f : ℕ → α) (k : Fin (M + 1)) :
    (∑ j : Fin (M + 1), if j < k then f j.1 else 0) = ∑ p ∈ Finset.range k.1, f p := by
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun p ↦ if p < k.1 then f p else 0) (M + 1),
    ← Finset.sum_filter]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h k.2, h⟩⟩

private lemma gpi_times_eq_tableau_node {M : ℕ} {dT : ℝ} (hdT : dT ≠ 0)
    (δT : Fin (M + 1) → ℝ) (t₀ : ℝ) (i : Fin (M + 1)) :
    gpiMicroTimes t₀ (gpiExtendMicroSteps δT) i.1 =
      t₀ + dT * (gpiButcherTableau dT δT).nodes i := by
  rw [gpiMicroTimes_eq_add_sum, gpiButcherTableau_nodes_apply, Finset.mul_sum,
    ← sum_fin_lt_eq_sum_range (gpiExtendMicroSteps δT) i]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · simp [mul_div_cancel₀ _ hdT]
  · ring

private lemma gpi_stages_eq_microStates {M : ℕ} {dT : ℝ} (hdT : dT ≠ 0)
    (δT : Fin (M + 1) → ℝ) (F : ℝ → E → E) (t₀ : ℝ) (u₀ : E) (i : Fin (M + 1)) :
    (gpiButcherTableau dT δT).explicitStagesNonauto F t₀ dT u₀ i =
      gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ i.1 := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin (M + 1), m.1 = k →
      (gpiButcherTableau dT δT).explicitStagesNonauto F t₀ dT u₀ m =
        gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ m.1 from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [ButcherTableau.explicitStagesNonauto_apply, gpiMicroStates_euler_eq_add_sum,
      Finset.smul_sum]
    congr 1
    rw [← sum_fin_lt_eq_sum_range (fun p ↦ gpiExtendMicroSteps δT p •
      F (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) p)
        (gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ p)) m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j < m
    · have hjm' : j.1 < m.1 := Fin.lt_def.mp hjm
      have ihj := ih j.1 (hm ▸ hjm') j rfl
      simp only [hjm, hjm', ↓reduceIte, gpiButcherTableau_matrix_apply, smul_smul,
        mul_div_cancel₀ _ hdT, ← gpi_times_eq_tableau_node hdT δT t₀ j, ihj,
        gpiExtendMicroSteps_fin]
    · have hjm' : ¬ j.1 < m.1 := fun h ↦ hjm (Fin.lt_def.mpr h)
      simp [hjm, hjm']

private lemma gpiMesoStep_euler_closed (F : ℝ → E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (u₀ : E) (hlast : δT (Fin.last M) ≠ 0) :
    gpiMesoStep (gpiEulerMicroStep F) M t₀ dT δT u₀ =
      gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ M +
        (dT - ∑ j : Fin M, δT j.castSucc) •
          F (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) M)
            (gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ M) := by
  let extδT := gpiExtendMicroSteps δT
  let states := gpiMicroStates (gpiEulerMicroStep F) t₀ extδT u₀
  have hsucc : states (M + 1) =
      states M + δT (Fin.last M) • F (gpiMicroTimes t₀ extδT M) (states M) := by
    simp [states, extδT]; rfl
  have hslope : gpiSlope (states M) (states (M + 1)) (δT (Fin.last M)) =
      F (gpiMicroTimes t₀ extδT M) (states M) := by
    rw [gpiSlope_apply, hsucc, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlast, one_smul]
  rw [gpiMesoStep_apply, show gpiMicroStates (gpiEulerMicroStep F) t₀ extδT u₀ = states from rfl,
    hslope, hsucc, Fin.sum_univ_castSucc, add_assoc, ← add_smul]
  congr 2; ring

/-- **Main Butcher Equivalence**: for `dT ≠ 0` and `δT (Fin.last M) ≠ 0`, a single GPI Euler
mesoscopic step coincides with `ButcherTableau.explicitStepNonauto` of `gpiButcherTableau dT δT`. -/
theorem gpiMesoStep_euler_eq_nonAutExplicitStep (F : ℝ → E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (u₀ : E) (hdT : dT ≠ 0) (hlast : δT (Fin.last M) ≠ 0) :
    gpiMesoStep (gpiEulerMicroStep F) M t₀ dT δT u₀ =
      (gpiButcherTableau dT δT).explicitStepNonauto F t₀ dT u₀ := by
  rw [gpiMesoStep_euler_closed F M t₀ dT δT u₀ hlast,
    ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_castSucc, smul_add,
    Finset.smul_sum]
  have hinit : (∑ j : Fin M, dT • ((gpiButcherTableau dT δT).weights j.castSucc •
      F (t₀ + dT * (gpiButcherTableau dT δT).nodes j.castSucc)
        ((gpiButcherTableau dT δT).explicitStagesNonauto F t₀ dT u₀ j.castSucc))) =
      ∑ p ∈ Finset.range M, gpiExtendMicroSteps δT p •
        F (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) p)
          (gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gpiButcherTableau_weights_castSucc, smul_smul, mul_div_cancel₀ _ hdT,
      ← gpi_times_eq_tableau_node hdT δT t₀ j.castSucc,
      gpi_stages_eq_microStates hdT δT F t₀ u₀ j.castSucc, ← gpiExtendMicroSteps_fin δT j.castSucc]
    rfl
  have hterm : dT • ((gpiButcherTableau dT δT).weights (Fin.last M) •
      F (t₀ + dT * (gpiButcherTableau dT δT).nodes (Fin.last M))
        ((gpiButcherTableau dT δT).explicitStagesNonauto F t₀ dT u₀ (Fin.last M))) =
      (dT - ∑ j : Fin M, δT j.castSucc) •
        F (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) M)
          (gpiMicroStates (gpiEulerMicroStep F) t₀ (gpiExtendMicroSteps δT) u₀ M) := by
    rw [gpiButcherTableau_weights_last, smul_smul, mul_sub, mul_one, Finset.mul_sum]
    simp_rw [mul_div_cancel₀ _ hdT]
    rw [← gpi_times_eq_tableau_node hdT δT t₀ (Fin.last M),
      gpi_stages_eq_microStates hdT δT F t₀ u₀ (Fin.last M)]
    rfl
  rw [hinit, hterm, ← add_assoc, ← gpiMicroStates_euler_eq_add_sum]

/-- Autonomous Butcher equivalence: for a time-independent vector field `f`, a GPI Euler
mesoscopic step coincides with `ButcherTableau.explicitStep` of `gpiButcherTableau dT δT`. -/
theorem gpiMesoStep_euler_autonomous_eq (f : E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT : Fin (M + 1) → ℝ) (u₀ : E) (hdT : dT ≠ 0) (hlast : δT (Fin.last M) ≠ 0) :
    gpiMesoStep (gpiEulerMicroStep (fun _ ↦ f)) M t₀ dT δT u₀ =
      (gpiButcherTableau dT δT).explicitStep f dT u₀ := by
  rw [gpiMesoStep_euler_eq_nonAutExplicitStep (fun _ ↦ f) M t₀ dT δT u₀ hdT hlast,
    ButcherTableau.explicitStepNonauto_const]

/-- **Final-Micro-Step Independence**: when both final micro steps are nonzero and `δT₁`, `δT₂`
agree on all indices `j < M`, the two GPI Euler mesoscopic steps are equal. -/
theorem gpiMesoStep_euler_independent_of_last (F : ℝ → E → E) (M : ℕ) (t₀ dT : ℝ)
    (δT₁ δT₂ : Fin (M + 1) → ℝ) (u₀ : E)
    (hlast₁ : δT₁ (Fin.last M) ≠ 0) (hlast₂ : δT₂ (Fin.last M) ≠ 0)
    (hagree : ∀ j : Fin (M + 1), j.1 < M → δT₁ j = δT₂ j) :
    gpiMesoStep (gpiEulerMicroStep F) M t₀ dT δT₁ u₀ =
      gpiMesoStep (gpiEulerMicroStep F) M t₀ dT δT₂ u₀ := by
  rw [gpiMesoStep_euler_closed F M t₀ dT δT₁ u₀ hlast₁,
    gpiMesoStep_euler_closed F M t₀ dT δT₂ u₀ hlast₂]
  have hext : ∀ p < M, gpiExtendMicroSteps δT₁ p = gpiExtendMicroSteps δT₂ p := fun p hp ↦ by
    have hp1 : p < M + 1 := Nat.lt_succ_of_lt hp
    rw [gpiExtendMicroSteps_of_lt δT₁ hp1, gpiExtendMicroSteps_of_lt δT₂ hp1]
    exact hagree ⟨p, hp1⟩ hp
  rw [gpiMicroTimes_congr_le t₀ hext, gpiMicroStates_congr_le (gpiEulerMicroStep F) t₀ u₀ hext,
    Finset.sum_congr rfl fun j _ ↦ hagree j.castSucc j.2]

/-- Special-case reduction (`M = 0`): 1-stage GPI Butcher tableau equals `forwardEulerTableau`. -/
theorem gpiButcherTableau_zero (dT : ℝ) (δT : Fin 1 → ℝ) :
    gpiButcherTableau (M := 0) dT δT = forwardEulerTableau := by
  ext i j <;> fin_cases i <;> [fin_cases j; skip; skip] <;> simp

/-- Special-case reduction (`M = 0`): a 1-micro-step GPI Euler mesoscopic step with `δT 0 ≠ 0`
equals `forwardEulerStep (F t₀) dT u₀`. -/
theorem gpiMesoStep_zero_euler (F : ℝ → E → E) (t₀ dT : ℝ) (δT : Fin 1 → ℝ) (u₀ : E)
    (hlast : δT 0 ≠ 0) :
    gpiMesoStep (gpiEulerMicroStep F) 0 t₀ dT δT u₀ = forwardEulerStep (F t₀) dT u₀ := by
  rw [gpiMesoStep_euler_closed F 0 t₀ dT δT u₀ hlast]; simp [forwardEulerStep_apply]

/-- Special-case reduction (`l = 1`): a single-meso-interval GPI macro step reduces directly to a
single GPI mesoscopic step. -/
theorem gpiMacroStep_one_eq_mesoStep (Φ : ℝ → ℝ → E → E) (t₀ : ℝ) (dT : Fin 1 → ℝ)
    (M : Fin 1 → ℕ) (δT : (m : Fin 1) → Fin (M m + 1) → ℝ) (u₀ : E) :
    gpiMacroStep Φ 1 t₀ dT M δT u₀ = gpiMesoStep Φ (M 0) t₀ (dT 0) (δT 0) u₀ := by simp

/-- Special-case reduction (`M = 1`): explicit 2-stage Butcher tableau entry formulas for two micro
steps per mesoscopic interval. -/
theorem gpiButcherTableau_one (dT : ℝ) (δT : Fin 2 → ℝ) :
    gpiButcherTableau (M := 1) dT δT =
      ⟨Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 0 then δT 0 / dT else 0,
       fun i : Fin 2 ↦ if i.1 = 0 then δT 0 / dT else 1 - δT 0 / dT,
       fun i : Fin 2 ↦ if i.1 = 0 then 0 else δT 0 / dT⟩ := by
  ext i j <;> fin_cases i <;> [fin_cases j; fin_cases j; skip; skip; skip; skip] <;> simp

/-- Macroscopic final-micro-step independence: changing the final micro step
`δT m (Fin.last (M m))` among nonzero values leaves `gpiMacroStep` unchanged for Euler micro steps.
-/
theorem gpiMacroStep_euler_independent_of_last (F : ℝ → E → E) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ)
    (M : Fin l → ℕ) (δT₁ δT₂ : (m : Fin l) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hlast₁ : ∀ m : Fin l, δT₁ m (Fin.last (M m)) ≠ 0)
    (hlast₂ : ∀ m : Fin l, δT₂ m (Fin.last (M m)) ≠ 0)
    (hagree : ∀ m : Fin l, ∀ j : Fin (M m + 1), j.1 < M m → δT₁ m j = δT₂ m j) :
    gpiMacroStep (gpiEulerMicroStep F) l t₀ dT M δT₁ u₀ =
      gpiMacroStep (gpiEulerMicroStep F) l t₀ dT M δT₂ u₀ := by
  induction l generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiMacroStep_succ, gpiMacroStep_succ,
      gpiMesoStep_euler_independent_of_last F (M 0) t₀ (dT 0) (δT₁ 0) (δT₂ 0) u₀
        (hlast₁ 0) (hlast₂ 0) (hagree 0)]
    exact ih (t₀ + dT 0) (fun m ↦ dT m.succ) (fun m ↦ M m.succ)
      (fun m ↦ δT₁ m.succ) (fun m ↦ δT₂ m.succ) _
      (fun m ↦ hlast₁ m.succ) (fun m ↦ hlast₂ m.succ) (fun m ↦ hagree m.succ)

/-- Special-case reduction (`l = 1`, `PI` / `PRK1` / `HMM`): a single-meso-interval GPI Euler
macro step with `dT 0 ≠ 0` and `δT 0 (Fin.last (M 0)) ≠ 0` coincides with the explicit Runge--Kutta
step of `gpiButcherTableau (dT 0) (δT 0)`. -/
theorem gpiMacroStep_one_euler_eq_nonAutExplicitStep (F : ℝ → E → E) (t₀ : ℝ) (dT : Fin 1 → ℝ)
    (M : Fin 1 → ℕ) (δT : (m : Fin 1) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hdT : dT 0 ≠ 0) (hlast : δT 0 (Fin.last (M 0)) ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep F) 1 t₀ dT M δT u₀ =
      (gpiButcherTableau (dT 0) (δT 0)).explicitStepNonauto F t₀ (dT 0) u₀ := by
  rw [gpiMacroStep_one_eq_mesoStep,
    gpiMesoStep_euler_eq_nonAutExplicitStep F (M 0) t₀ (dT 0) (δT 0) u₀ hdT hlast]

/-- Special-case reduction (`l = 1`, `M 0 = 0`, `PI` version of `PD`): a single-meso,
single-micro-step GPI Euler macro step with `δT 0 ≠ 0` equals `forwardEulerStep (F t₀) (dT 0) u₀`.
-/
theorem gpiMacroStep_one_zero_euler (F : ℝ → E → E) (t₀ : ℝ) (dT : Fin 1 → ℝ)
    (δT : Fin 1 → ℝ) (u₀ : E) (hlast : δT 0 ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep F) 1 t₀ dT (fun _ ↦ 0) (fun _ ↦ δT) u₀ =
      forwardEulerStep (F t₀) (dT 0) u₀ := by
  rw [gpiMacroStep_one_eq_mesoStep, gpiMesoStep_zero_euler F t₀ (dT 0) δT u₀ hlast]

/-- Special-case reduction (`M = 1`): closed-form 2-stage formula for a single GPI Euler
mesoscopic step with `δT 1 ≠ 0`, underlying `FLAVORS`, `VSHMM`, and `BA`. -/
theorem gpiMesoStep_one_euler_eq (F : ℝ → E → E) (t₀ dT : ℝ) (δT : Fin 2 → ℝ) (u₀ : E)
    (hlast : δT 1 ≠ 0) :
    gpiMesoStep (gpiEulerMicroStep F) 1 t₀ dT δT u₀ =
      u₀ + δT 0 • F t₀ u₀ + (dT - δT 0) • F (t₀ + δT 0) (u₀ + δT 0 • F t₀ u₀) := by
  have hcl := gpiMesoStep_euler_closed F 1 t₀ dT δT u₀ hlast
  simpa [Fin.sum_univ_one] using hcl

/-- General explicit Runge--Kutta composition (`GPD-I` / full `GPI`): when `dT m ≠ 0` and
`δT m (Fin.last (M m)) ≠ 0` for all `m : Fin l`, `gpiMacroStep` equals the sequential fold of
`gpiButcherTableau (dT m) (δT m)` over the mesoscopic intervals `[T^{n,m}, T^{n,m+1}]`. -/
theorem gpiMacroStep_euler_eq_foldl (F : ℝ → E → E) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ)
    (M : Fin l → ℕ) (δT : (m : Fin l) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hdT : ∀ m : Fin l, dT m ≠ 0) (hlast : ∀ m : Fin l, δT m (Fin.last (M m)) ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep F) l t₀ dT M δT u₀ =
      (List.finRange l).foldl
        (fun u m ↦ (gpiButcherTableau (dT m) (δT m)).explicitStepNonauto
          F (gpiMesoStartTime t₀ dT m) (dT m) u)
        u₀ := by
  induction l generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiMacroStep_succ, List.finRange_succ, List.foldl_cons, List.foldl_map]
    rw [gpiMesoStartTime_zero,
      gpiMesoStep_euler_eq_nonAutExplicitStep F (M 0) t₀ (dT 0) (δT 0) u₀ (hdT 0) (hlast 0)]
    rw [ih (t₀ + dT 0) (fun m ↦ dT m.succ) (fun m ↦ M m.succ) (fun m ↦ δT m.succ) _
      (fun m ↦ hdT m.succ) (fun m ↦ hlast m.succ)]
    congr 1; funext u m; rw [gpiMesoStartTime_succ]

/-- Special-case reduction (`FLAVORS` / `BA`): when `l` meso steps have uniform size `dT`,
`M m = 1`, and uniform micro step `δ ≠ 0`, `gpiMacroStep` coincides with `l` iterates of the
2-stage projective step `(t, u) ↦ (t + dT, u + δ • F t u + (dT - δ) • F (t + δ) (u + δ • F t u))`.
-/
theorem gpiMacroStep_uniform_flavors (F : ℝ → E → E) (l : ℕ) (t₀ dT δ : ℝ) (u₀ : E)
    (hδ : δ ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep F) l t₀ (fun _ ↦ dT) (fun _ ↦ 1) (fun _ _ ↦ δ) u₀ =
      ((fun p : ℝ × E ↦
          (p.1 + dT, p.2 + δ • F p.1 p.2 + (dT - δ) • F (p.1 + δ) (p.2 + δ • F p.1 p.2)))^[l]
        (t₀, u₀)).2 := by
  induction l generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiMacroStep_succ, Function.iterate_succ_apply,
      gpiMesoStep_one_euler_eq F t₀ dT (fun _ ↦ δ) u₀ hδ]
    exact ih (t₀ + dT) (u₀ + δ • F t₀ u₀ + (dT - δ) • F (t₀ + δ) (u₀ + δ • F t₀ u₀))

/-- Special-case reduction (`VSHMM`): with non-uniform meso steps `dT : Fin l → ℝ`, `M m = 1`,
and uniform micro step `δ ≠ 0`, `gpiMacroStep` evaluates the sequential 2-stage fold over `m`. -/
theorem gpiMacroStep_vshmm (F : ℝ → E → E) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ) (δ : ℝ) (u₀ : E)
    (hδ : δ ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep F) l t₀ dT (fun _ ↦ 1) (fun _ _ ↦ δ) u₀ =
      (List.finRange l).foldl
        (fun u m ↦
          let t := gpiMesoStartTime t₀ dT m
          u + δ • F t u + (dT m - δ) • F (t + δ) (u + δ • F t u))
        u₀ := by
  induction l generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiMacroStep_succ, List.finRange_succ, List.foldl_cons, List.foldl_map]
    rw [gpiMesoStep_one_euler_eq F t₀ (dT 0) (fun _ ↦ δ) u₀ hδ, ih (t₀ + dT 0) (fun m ↦ dT m.succ)]
    simp only [gpiMesoStartTime_zero, gpiMesoStartTime_succ]

end EquivalenceAndReductions

section MultiMacroOuterRollout

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Starting time `T^n = t₀ + ∑_{k < n} ΔT k` of the `n`-th macroscopic step. -/
def gpiMacroStartTime {Nt : ℕ} (t₀ : ℝ) (ΔT : Fin Nt → ℝ) (n : Fin Nt) : ℝ :=
  t₀ + ∑ k : Fin Nt, if k < n then ΔT k else 0
lemma gpiMacroStartTime_def {Nt : ℕ} (t₀ : ℝ) (ΔT : Fin Nt → ℝ) (n : Fin Nt) :
    gpiMacroStartTime t₀ ΔT n = t₀ + ∑ k : Fin Nt, if k < n then ΔT k else 0 := rfl
@[simp, grind =] lemma gpiMacroStartTime_apply {Nt : ℕ} (t₀ : ℝ) (ΔT : Fin Nt → ℝ) (n : Fin Nt) :
    gpiMacroStartTime t₀ ΔT n = t₀ + ∑ k : Fin Nt, if k < n then ΔT k else 0 := rfl
@[grind =] lemma gpiMacroStartTime_zero {Nt : ℕ} (t₀ : ℝ) (ΔT : Fin (Nt + 1) → ℝ) :
    gpiMacroStartTime t₀ ΔT 0 = t₀ := by simp
@[grind =] lemma gpiMacroStartTime_succ {Nt : ℕ} (t₀ : ℝ) (ΔT : Fin (Nt + 1) → ℝ)
    (n : Fin Nt) :
    gpiMacroStartTime t₀ ΔT n.succ = gpiMacroStartTime (t₀ + ΔT 0) (fun k ↦ ΔT k.succ) n := by
  simp only [gpiMacroStartTime_apply, Fin.sum_univ_succ, Fin.succ_pos, ↓reduceIte,
    Fin.succ_lt_succ_iff]
  ring

/-- Multi-macro-step GPI rollout composing `Nt` macro steps over variable intervals `ΔT n`,
variable meso counts `l n`, meso partitions `dT n`, micro counts `M n`, and micro steps `δT n`. -/
noncomputable def gpiOuterRollout (Φ : ℝ → ℝ → E → E) :
    (Nt : ℕ) → ℝ → (ΔT : Fin Nt → ℝ) → (l : Fin Nt → ℕ) → ((n : Fin Nt) → Fin (l n) → ℝ) →
      (M : (n : Fin Nt) → Fin (l n) → ℕ) →
      ((n : Fin Nt) → (m : Fin (l n)) → Fin (M n m + 1) → ℝ) → E → E
  | 0, _, _, _, _, _, _, u₀ => u₀
  | Nt + 1, t₀, ΔT, l, dT, M, δT, u₀ =>
      gpiOuterRollout Φ Nt (t₀ + ΔT 0) (fun n ↦ ΔT n.succ) (fun n ↦ l n.succ)
        (fun n ↦ dT n.succ) (fun n ↦ M n.succ) (fun n ↦ δT n.succ)
        (gpiMacroStep Φ (l 0) t₀ (dT 0) (M 0) (δT 0) u₀)
@[simp] lemma gpiOuterRollout_zero (Φ : ℝ → ℝ → E → E) (t₀ : ℝ) (ΔT : Fin 0 → ℝ)
    (l : Fin 0 → ℕ) (dT : (n : Fin 0) → Fin (l n) → ℝ) (M : (n : Fin 0) → Fin (l n) → ℕ)
    (δT : (n : Fin 0) → (m : Fin (l n)) → Fin (M n m + 1) → ℝ) (u₀ : E) :
    gpiOuterRollout Φ 0 t₀ ΔT l dT M δT u₀ = u₀ := rfl
@[simp] lemma gpiOuterRollout_succ (Φ : ℝ → ℝ → E → E) (Nt : ℕ) (t₀ : ℝ)
    (ΔT : Fin (Nt + 1) → ℝ) (l : Fin (Nt + 1) → ℕ) (dT : (n : Fin (Nt + 1)) → Fin (l n) → ℝ)
    (M : (n : Fin (Nt + 1)) → Fin (l n) → ℕ)
    (δT : (n : Fin (Nt + 1)) → (m : Fin (l n)) → Fin (M n m + 1) → ℝ) (u₀ : E) :
    gpiOuterRollout Φ (Nt + 1) t₀ ΔT l dT M δT u₀ =
      gpiOuterRollout Φ Nt (t₀ + ΔT 0) (fun n ↦ ΔT n.succ) (fun n ↦ l n.succ)
        (fun n ↦ dT n.succ) (fun n ↦ M n.succ) (fun n ↦ δT n.succ)
        (gpiMacroStep Φ (l 0) t₀ (dT 0) (M 0) (δT 0) u₀) := rfl

/-- Multi-macro final-micro-step independence for Forward Euler inner integration. -/
theorem gpiOuterRollout_euler_independent_of_last (F : ℝ → E → E) (Nt : ℕ) (t₀ : ℝ)
    (ΔT : Fin Nt → ℝ) (l : Fin Nt → ℕ) (dT : (n : Fin Nt) → Fin (l n) → ℝ)
    (M : (n : Fin Nt) → Fin (l n) → ℕ)
    (δT₁ δT₂ : (n : Fin Nt) → (m : Fin (l n)) → Fin (M n m + 1) → ℝ) (u₀ : E)
    (hlast₁ : ∀ n m, δT₁ n m (Fin.last (M n m)) ≠ 0)
    (hlast₂ : ∀ n m, δT₂ n m (Fin.last (M n m)) ≠ 0)
    (hagree : ∀ n m, ∀ j : Fin (M n m + 1), j.1 < M n m → δT₁ n m j = δT₂ n m j) :
    gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ ΔT l dT M δT₁ u₀ =
      gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ ΔT l dT M δT₂ u₀ := by
  induction Nt generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiOuterRollout_succ, gpiOuterRollout_succ,
      gpiMacroStep_euler_independent_of_last F (l 0) t₀ (dT 0) (M 0) (δT₁ 0) (δT₂ 0) u₀
        (hlast₁ 0) (hlast₂ 0) (hagree 0)]
    exact ih (t₀ + ΔT 0) (fun n ↦ ΔT n.succ) (fun n ↦ l n.succ) (fun n ↦ dT n.succ)
      (fun n ↦ M n.succ) (fun n ↦ δT₁ n.succ) (fun n ↦ δT₂ n.succ) _
      (fun n ↦ hlast₁ n.succ) (fun n ↦ hlast₂ n.succ) (fun n ↦ hagree n.succ)

/-- Multi-macro explicit Runge--Kutta fold representation of `gpiOuterRollout`. -/
theorem gpiOuterRollout_euler_eq_foldl (F : ℝ → E → E) (Nt : ℕ) (t₀ : ℝ) (ΔT : Fin Nt → ℝ)
    (l : Fin Nt → ℕ) (dT : (n : Fin Nt) → Fin (l n) → ℝ) (M : (n : Fin Nt) → Fin (l n) → ℕ)
    (δT : (n : Fin Nt) → (m : Fin (l n)) → Fin (M n m + 1) → ℝ) (u₀ : E)
    (hdT : ∀ n m, dT n m ≠ 0) (hlast : ∀ n m, δT n m (Fin.last (M n m)) ≠ 0) :
    gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ ΔT l dT M δT u₀ =
      (List.finRange Nt).foldl
        (fun u n ↦
          let Tn := gpiMacroStartTime t₀ ΔT n
          (List.finRange (l n)).foldl
            (fun v m ↦ (gpiButcherTableau (dT n m) (δT n m)).explicitStepNonauto
              F (gpiMesoStartTime Tn (dT n) m) (dT n m) v)
            u)
        u₀ := by
  induction Nt generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiOuterRollout_succ, List.finRange_succ, List.foldl_cons, List.foldl_map]
    rw [gpiMacroStartTime_zero,
      gpiMacroStep_euler_eq_foldl F (l 0) t₀ (dT 0) (M 0) (δT 0) u₀ (hdT 0) (hlast 0)]
    rw [ih (t₀ + ΔT 0) (fun n ↦ ΔT n.succ) (fun n ↦ l n.succ) (fun n ↦ dT n.succ)
      (fun n ↦ M n.succ) (fun n ↦ δT n.succ) _ (fun n ↦ hdT n.succ) (fun n ↦ hlast n.succ)]
    congr 1; funext u n; simp only [gpiMacroStartTime_succ]

/-- Multi-macro reduction to classical `PI` / `PRK1` / `HMM` (`l_n = 1`, uniform `ΔT`, `M₀`,
`δ`). -/
theorem gpiOuterRollout_pi (F : ℝ → E → E) (Nt : ℕ) (t₀ ΔT : ℝ) (M₀ : ℕ) (δ : ℝ) (u₀ : E)
    (hΔT : ΔT ≠ 0) (hδ : δ ≠ 0) :
    gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ (fun _ ↦ ΔT) (fun _ ↦ 1) (fun _ _ ↦ ΔT)
        (fun _ _ ↦ M₀) (fun _ _ _ ↦ δ) u₀ =
      ((fun p : ℝ × E ↦
          (p.1 + ΔT,
           (gpiButcherTableau (M := M₀) ΔT (fun _ ↦ δ)).explicitStepNonauto F p.1 ΔT p.2))^[Nt]
        (t₀, u₀)).2 := by
  induction Nt generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiOuterRollout_succ, Function.iterate_succ_apply,
      gpiMacroStep_one_euler_eq_nonAutExplicitStep F t₀ (fun _ ↦ ΔT) (fun _ ↦ M₀) (fun _ _ ↦ δ)
        u₀ hΔT hδ]
    exact ih (t₀ + ΔT) _

/-- Multi-macro reduction to `PD` (`l_n = 1`, `M_{n,0} = 0`): `Nt` steps of Forward Euler with
macro step `ΔT`. -/
theorem gpiOuterRollout_pd (F : ℝ → E → E) (Nt : ℕ) (t₀ ΔT δ : ℝ) (u₀ : E) (hδ : δ ≠ 0) :
    gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ (fun _ ↦ ΔT) (fun _ ↦ 1) (fun _ _ ↦ ΔT)
        (fun _ _ ↦ 0) (fun _ _ _ ↦ δ) u₀ =
      ((fun p : ℝ × E ↦ (p.1 + ΔT, forwardEulerStep (F p.1) ΔT p.2))^[Nt] (t₀, u₀)).2 := by
  induction Nt generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiOuterRollout_succ, Function.iterate_succ_apply,
      gpiMacroStep_one_zero_euler F t₀ (fun _ ↦ ΔT) (fun _ ↦ δ) u₀ hδ]
    exact ih (t₀ + ΔT) _

/-- Multi-macro reduction to `FLAVORS` / `BA`: uniform `ΔT`, uniform `l`, `M_{n,m} = 1`, uniform
meso/micro steps. -/
theorem gpiOuterRollout_flavors (F : ℝ → E → E) (Nt l : ℕ) (t₀ ΔT dT δ : ℝ) (u₀ : E)
    (hδ : δ ≠ 0) :
    gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ (fun _ ↦ ΔT) (fun _ ↦ l) (fun _ _ ↦ dT)
        (fun _ _ ↦ 1) (fun _ _ _ ↦ δ) u₀ =
      ((fun p : ℝ × E ↦
          (p.1 + ΔT,
           ((fun q : ℝ × E ↦
              (q.1 + dT,
               q.2 + δ • F q.1 q.2 + (dT - δ) • F (q.1 + δ) (q.2 + δ • F q.1 q.2)))^[l]
             (p.1, p.2)).2))^[Nt] (t₀, u₀)).2 := by
  induction Nt generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiOuterRollout_succ, Function.iterate_succ_apply,
      gpiMacroStep_uniform_flavors F l t₀ dT δ u₀ hδ]
    exact ih (t₀ + ΔT) _

/-- Multi-macro reduction to `VSHMM`: variable macro/meso steps, uniform `l`, `M_{n,m} = 1`,
uniform micro step `δ ≠ 0`. -/
theorem gpiOuterRollout_vshmm (F : ℝ → E → E) (Nt l : ℕ) (t₀ : ℝ) (ΔT : Fin Nt → ℝ)
    (dT : Fin Nt → Fin l → ℝ) (δ : ℝ) (u₀ : E) (hδ : δ ≠ 0) :
    gpiOuterRollout (gpiEulerMicroStep F) Nt t₀ ΔT (fun _ ↦ l) dT (fun _ _ ↦ 1)
        (fun _ _ _ ↦ δ) u₀ =
      (List.finRange Nt).foldl
        (fun u n ↦
          let Tn := gpiMacroStartTime t₀ ΔT n
          (List.finRange l).foldl
            (fun v m ↦
              let t := gpiMesoStartTime Tn (dT n) m
              v + δ • F t v + (dT n m - δ) • F (t + δ) (v + δ • F t v))
            u)
        u₀ := by
  induction Nt generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiOuterRollout_succ, List.finRange_succ, List.foldl_cons, List.foldl_map,
      gpiMacroStartTime_zero, gpiMacroStep_vshmm F l t₀ (dT 0) δ u₀ hδ,
      ih (t₀ + ΔT 0) (fun n ↦ ΔT n.succ) (fun n ↦ dT n.succ) _]
    congr 1; funext u n; simp only [gpiMacroStartTime_succ]

end MultiMacroOuterRollout

end ButcherTableauGPI

end Papers.arxiv_2608_02419

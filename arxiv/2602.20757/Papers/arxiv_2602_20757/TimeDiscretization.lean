module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.SchemesAndStability
public import Papers.arxiv_2602_20757.TimeIntegrators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully Discrete Section 5 Explicit SSP-RK and IMEX-ARK Schemes

Formalization of the fully discrete Section 5 schemes (`cas-sc-main.tex:722-759`) of Singh,
Kumar, Bhoriya, and Balsara (`arXiv:2602.20757v2`) under standard Lean axioms, pairing the
higher-order semi-discrete operators from `SchemesAndStability.lean` with the explicit SSP-RK and
L-stable ARK-IMEX time integrators from `TimeIntegrators.lean`:

1. Grid operators `cglGridRhs` (`\mathcal{L}_{i,j}`) and `isoGridSource` (`\mathbf{s}(\mathbf{U})`),
   constant-state equilibrium preservation, and order `2, 3, 4` semi-discrete entropy stability.
2. Explicit schemes `o2esExpStep` (`\ote`, 2nd-order SSP-RK), `o3esExpStep` (`\othe`, 3rd-order
   SSP-RK), and `o4esExpStep` (`\ofe`, 4th-order RK4, with the negative 4-stage SSP obstruction
   inherited from `TimeIntegrators.lean`).
3. Partitioned IMEX-ARK stage equations (`IsIMEXGridStageSolution`, `imexGridStageOut`) with an
   exact closed-form cellwise implicit solver (`isoBackwardEulerCell`, `imexIsoDirkStages`) for
   the stiff isotropic pressure relaxation source `\eqref{eq:src_mhd}` across all `\tau > 0`,
   existence and uniqueness of DIRK-Explicit stage solutions, stiff-limit isotropization bounds,
   and instantiations `o2esImexStep` (`\oti`), `o3esImexStep` (`\othi`), and `o4esImexStep`
   (`\ofi`).

## Source correspondence

* `cas-sc-main.tex:722-759` (`arXiv:2602.20757v2`):
  Eq. `\eqref{fullydiscrete}`, explicit schemes `\ote`, `\othe`, `\ofe`, and IMEX-ARK schemes
  `\oti`, `\othi`, `\ofi`.
-/

public section

namespace Papers.arxiv_2602_20757

open NumericalAnalysis

section GridOperators

/-- Grid-level semi-discrete CGL spatial operator `\mathcal{L}` (`cas-sc-main.tex:727, 735-737`).
-/
noncomputable def cglGridRhs (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) : ℤ → ℤ → Fin 10 → ℝ :=
  fun i j ↦ semiDiscreteRhs ch k p cp dx dy U i j

theorem cglGridRhs_def (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    cglGridRhs ch k p cp dx dy U = fun i j ↦ semiDiscreteRhs ch k p cp dx dy U i j := by rfl

@[simp] theorem cglGridRhs_apply (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    cglGridRhs ch k p cp dx dy U i j = semiDiscreteRhs ch k p cp dx dy U i j := by rfl

/-- Grid-level isotropic relaxation source `\mathbf{s}(\mathbf{U}_{i,j})` (`L714, L727`). -/
noncomputable def isoGridSource (τ : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) : ℤ → ℤ → Fin 10 → ℝ :=
  fun i j ↦ isoSource τ (U i j)

theorem isoGridSource_def (τ : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    isoGridSource τ U = fun i j ↦ isoSource τ (U i j) := by rfl

@[simp] theorem isoGridSource_apply (τ : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    isoGridSource τ U i j = isoSource τ (U i j) := by rfl

private lemma sum_centeredDiffWeight_eq_zero (p : ℕ) :
    (∑ j : Fin (2 * p + 1), centeredDiffWeight p 1 j) = 0 := by
  have hm0 := sum_centeredDiffWeight_mul_pow (p := p) (k := 1) (m := 0) (by omega)
  simpa using hm0

private lemma cdiff2pX_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (cp : ℕ) (dx : ℝ) (a₀ : E) (i j : ℤ) :
    cdiff2pX cp dx (fun _ _ ↦ a₀) i j = 0 := by
  rw [cdiff2pX_apply, centeredStencilDeriv_apply, ← Finset.sum_smul,
    sum_centeredDiffWeight_eq_zero, zero_smul, smul_zero]

private lemma cdiff2pY_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (cp : ℕ) (dy : ℝ) (a₀ : E) (i j : ℤ) :
    cdiff2pY cp dy (fun _ _ ↦ a₀) i j = 0 := by
  rw [cdiff2pY_apply, centeredStencilDeriv_apply, ← Finset.sum_smul,
    sum_centeredDiffWeight_eq_zero, zero_smul, smul_zero]

/-- Any spatially constant positive state is an equilibrium of `cglGridRhs`. -/
theorem cglGridRhs_const (ch : ℝ) {k p cp : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (dx dy : ℝ)
    {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) :
    cglGridRhs ch k p cp dx dy (fun _ _ ↦ U₀) = 0 := by
  ext i j m
  rw [Pi.zero_apply, cglGridRhs_apply, semiDiscreteRhs_def]
  simp only [esFluxX_const ch hk hp hU, esFluxY_const ch hk hp hU, cdiff2pX_const,
    cdiff2pY_const, sub_self, smul_zero, add_zero, zero_smul, Matrix.mulVec_zero, neg_zero,
    Pi.zero_apply]

/-- `isoGridSource τ` vanishes on any cellwise isotropic grid state. -/
theorem isoGridSource_eq_zero_of_iso (τ : ℝ) {U : ℤ → ℤ → Fin 10 → ℝ}
    (hiso : ∀ i j, pPerp (U i j) = U i j 4) : isoGridSource τ U = 0 := by
  ext i j m
  simp only [isoGridSource_apply, isoSource_eq_zero_of_iso τ (hiso i j), Pi.zero_apply]

end GridOperators

section ExplicitSchemes

/-- Fully discrete 2nd-order explicit SSP-RK scheme `\ote` (`cas-sc-main.tex:743`):
`p = 1` EC flux, `k = 2` MinMod dissipation, 2nd-order central diffs, `heunTableau`. -/
noncomputable def o2esExpStep (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  heunTableau.explicitStep (cglGridRhs ch 2 1 1 dx dy) dt U

theorem o2esExpStep_def (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    o2esExpStep ch dx dy dt U =
      heunTableau.explicitStep (cglGridRhs ch 2 1 1 dx dy) dt U := by rfl

/-- Fully discrete 3rd-order explicit SSP-RK scheme `\othe` (`cas-sc-main.tex:745`):
`p = 2` EC flux, `k = 3` ENO dissipation, 4th-order central diffs, `shuOsherRK3Tableau`. -/
noncomputable def o3esExpStep (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  shuOsherRK3Tableau.explicitStep (cglGridRhs ch 3 2 2 dx dy) dt U

theorem o3esExpStep_def (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    o3esExpStep ch dx dy dt U =
      shuOsherRK3Tableau.explicitStep (cglGridRhs ch 3 2 2 dx dy) dt U := by rfl

/-- Fully discrete 4th-order explicit RK scheme `\ofe` (`cas-sc-main.tex:747`):
`p = 2` EC flux, `k = 4` ENO dissipation, 4th-order central diffs, `rk4Tableau` (note
`not_rk4Tableau_shuOsher_ssp` in `TimeIntegrators.lean`). -/
noncomputable def o4esExpStep (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  rk4Tableau.explicitStep (cglGridRhs ch 4 2 2 dx dy) dt U

theorem o4esExpStep_def (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    o4esExpStep ch dx dy dt U =
      rk4Tableau.explicitStep (cglGridRhs ch 4 2 2 dx dy) dt U := by rfl

theorem o2esExpStep_eq_sspRK2Step (ch dx dy t dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    o2esExpStep ch dx dy dt U =
      NumericalAnalysis.TimeIntegration.sspRK2Step t dt
        (fun _ ↦ cglGridRhs ch 2 1 1 dx dy) U :=
  heunTableau_explicitStep_eq_sspRK2Step (cglGridRhs ch 2 1 1 dx dy) t dt U

theorem o3esExpStep_eq_shuOsherStages (ch dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    o3esExpStep ch dx dy dt U =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (cglGridRhs ch 3 2 2 dx dy) dt U 3 :=
  shuOsherRK3Tableau_explicitStep_eq_shuOsherStages (cglGridRhs ch 3 2 2 dx dy) dt U

theorem o4esExpStep_eq_rk4Step (ch dx dy dt t : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    o4esExpStep ch dx dy dt U =
      rk4Step (fun _ ↦ cglGridRhs ch 4 2 2 dx dy) dt t U :=
  rk4Tableau_explicitStep_eq_rk4Step (cglGridRhs ch 4 2 2 dx dy) dt t U

/-- Convex invariant-set preservation for `\ote` under forward-Euler CFL (`[gottlieb2001strong]`).
-/
theorem o2esExpStep_ssp_convex_invariant {ch dx dy dt : ℝ}
    {C : Set (ℤ → ℤ → Fin 10 → ℝ)} (hC : Convex ℝ C) {U : ℤ → ℤ → Fin 10 → ℝ} (hU : U ∈ C)
    (hfe : ∀ V, V ∈ C → V + dt • cglGridRhs ch 2 1 1 dx dy V ∈ C) :
    o2esExpStep ch dx dy dt U ∈ C := by
  rw [o2esExpStep_eq_sspRK2Step ch dx dy 0 dt U]
  refine NumericalAnalysis.TimeIntegration.sspRK2Step_invariant_convex hC hU ?_
  have h1 : NumericalAnalysis.TimeIntegration.forwardEulerStep 0 dt
      (fun _ ↦ cglGridRhs ch 2 1 1 dx dy) U ∈ C := by
    simpa [NumericalAnalysis.TimeIntegration.forwardEulerStep_def] using hfe U hU
  simpa [NumericalAnalysis.TimeIntegration.forwardEulerStep_def] using hfe _ h1

/-- Strong stability preservation for `\othe` under `0 ≤ dt ≤ τ_FE` (`[gottlieb2001strong]`). -/
theorem o3esExpStep_strong_stability {ch dx dy τ_FE dt : ℝ}
    {J : (ℤ → ℤ → Fin 10 → ℝ) → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ V, J (forwardEulerStep (cglGridRhs ch 3 2 2 dx dy) τ V) ≤ J V)
    (hdt0 : 0 ≤ dt) (hdt : dt ≤ τ_FE) (U : ℤ → ℤ → Fin 10 → ℝ) :
    J (o3esExpStep ch dx dy dt U) ≤ J U :=
  o3esExp_strong_stability U hJ hFE hdt0 hdt

private lemma explicitStep_const_eq_self {s : ℕ} (T : ButcherTableau s) (hExp : T.IsExplicit)
    {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E → E} {y₀ : E} (hF : F y₀ = 0) (dt : ℝ) :
    T.explicitStep F dt y₀ = y₀ := by
  have hzero : T.IsStageSolution F dt y₀ (fun _ ↦ y₀) := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i; simp only [hF, smul_zero, Finset.sum_const_zero, add_zero]
  have hst : T.explicitStages F dt y₀ = fun _ ↦ y₀ :=
    (T.eq_explicitStages_of_isStageSolution hExp hzero).symm
  rw [ButcherTableau.explicitStep_eq_add_smul, hst]
  simp only [hF, smul_zero, Finset.sum_const_zero, add_zero]

/-- Constant-state steady-state preservation for `\ote`, `\othe`, and `\ofe`. -/
theorem o2esExpStep_const (ch dx dy dt : ℝ) {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) :
    o2esExpStep ch dx dy dt (fun _ _ ↦ U₀) = fun _ _ ↦ U₀ :=
  explicitStep_const_eq_self heunTableau heunTableau_isExplicit
    (cglGridRhs_const ch (by norm_num) le_rfl dx dy hU) dt

theorem o3esExpStep_const (ch dx dy dt : ℝ) {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) :
    o3esExpStep ch dx dy dt (fun _ _ ↦ U₀) = fun _ _ ↦ U₀ :=
  explicitStep_const_eq_self shuOsherRK3Tableau shuOsherRK3Tableau_isExplicit
    (cglGridRhs_const ch (by norm_num) (by norm_num) dx dy hU) dt

theorem o4esExpStep_const (ch dx dy dt : ℝ) {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) :
    o4esExpStep ch dx dy dt (fun _ _ ↦ U₀) = fun _ _ ↦ U₀ :=
  explicitStep_const_eq_self rk4Tableau rk4Tableau_isExplicit
    (cglGridRhs_const ch (by norm_num) (by norm_num) dx dy hU) dt

end ExplicitSchemes

section IMEXSchemes

/-- Partitioned IMEX-RK stage equations (`cas-sc-main.tex:727, 750-759`) treating `Fexp`
explicitly and `Fimp` implicitly over 2D grid fields. -/
def IsIMEXGridStageSolution {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp Fimp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (Y : Fin s → ℤ → ℤ → Fin 10 → ℝ) : Prop :=
  ∀ i : Fin s,
    Y i = U₀ + dt • ((∑ j : Fin s, T.explicit.matrix i j • Fexp (Y j)) +
      (∑ j : Fin s, T.implicit.matrix i j • Fimp (Y j)))

theorem isIMEXGridStageSolution_def {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp Fimp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (Y : Fin s → ℤ → ℤ → Fin 10 → ℝ) :
    IsIMEXGridStageSolution T Fexp Fimp dt U₀ Y =
      (∀ i : Fin s, Y i = U₀ + dt • ((∑ j : Fin s, T.explicit.matrix i j • Fexp (Y j)) +
        (∑ j : Fin s, T.implicit.matrix i j • Fimp (Y j)))) := by rfl

/-- Partitioned IMEX-RK stage update `U^{n+1} = U^n + \Delta t \sum (b_i^I F_imp + b_i^E F_exp)`.
-/
noncomputable def imexGridStageOut {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp Fimp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (Y : Fin s → ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  U₀ + dt • ((∑ i : Fin s, T.implicit.weights i • Fimp (Y i)) +
    (∑ i : Fin s, T.explicit.weights i • Fexp (Y i)))

theorem imexGridStageOut_def {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp Fimp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (Y : Fin s → ℤ → ℤ → Fin 10 → ℝ) :
    imexGridStageOut T Fexp Fimp dt U₀ Y =
      U₀ + dt • ((∑ i : Fin s, T.implicit.weights i • Fimp (Y i)) +
        (∑ i : Fin s, T.explicit.weights i • Fexp (Y i))) := by rfl

/-- Components of `pPerp U` independent of `p_\parallel = U_4`:
`pPerp U = isoBasePressure U - U 4 / 2`. -/
noncomputable def isoBasePressure (U : Fin 10 → ℝ) : ℝ :=
  U 5 - (1 / 2 : ℝ) * (U 0 * velSq U) - (1 / 2 : ℝ) * magSq U - (1 / 2 : ℝ) * U 9 ^ 2

theorem pPerp_eq_isoBasePressure_sub (U : Fin 10 → ℝ) :
    pPerp U = isoBasePressure U - (1 / 2 : ℝ) * U 4 := by
  rw [pPerp_def, isoBasePressure]; ring

/-- Closed-form cellwise implicit backward-Euler relaxation operator solving
`Y = R + c_eff • isoSource τ Y` (`c = c_eff / τ`). -/
noncomputable def isoBackwardEulerCell (c : ℝ) (R : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun m ↦ if m = 4 then (R 4 + c * isoBasePressure R) / (1 + (3 / 2 : ℝ) * c) else R m

theorem isoBackwardEulerCell_def (c : ℝ) (R : Fin 10 → ℝ) :
    isoBackwardEulerCell c R =
      fun m ↦ if m = 4 then (R 4 + c * isoBasePressure R) / (1 + (3 / 2 : ℝ) * c) else R m := by
  rfl

private lemma isoBasePressure_eq_of_other_eq {U V : Fin 10 → ℝ}
    (h : ∀ m : Fin 10, m ≠ 4 → U m = V m) : isoBasePressure U = isoBasePressure V := by
  have h0 : U 0 = V 0 := h 0 (by decide)
  have h1 : U 1 = V 1 := h 1 (by decide)
  have h2 : U 2 = V 2 := h 2 (by decide)
  have h3 : U 3 = V 3 := h 3 (by decide)
  have h5 : U 5 = V 5 := h 5 (by decide)
  have h6 : U 6 = V 6 := h 6 (by decide)
  have h7 : U 7 = V 7 := h 7 (by decide)
  have h8 : U 8 = V 8 := h 8 (by decide)
  have h9 : U 9 = V 9 := h 9 (by decide)
  simp only [isoBasePressure, velSq_apply, magSq_apply, h0, h1, h2, h3, h5, h6, h7, h8, h9]

/-- Exact equivalence between the nonlinear implicit relaxation equation
`Y = R + (τ * c) • isoSource τ Y` and the closed-form state `isoBackwardEulerCell c R`. -/
theorem isoBackwardEulerCell_iff {c τ : ℝ} (hτ : τ ≠ 0) (hden : 1 + (3 / 2 : ℝ) * c ≠ 0)
    (R Y : Fin 10 → ℝ) :
    Y = R + (τ * c) • isoSource τ Y ↔ Y = isoBackwardEulerCell c R := by
  constructor
  · intro hY
    have hother : ∀ m : Fin 10, m ≠ 4 → Y m = R m := fun m hm ↦ by
      have hm_eq := congrFun hY m
      simp only [Pi.add_apply, Pi.smul_apply, isoSource_apply, hm, ↓reduceIte, smul_zero,
        add_zero] at hm_eq
      exact hm_eq
    have hbase : isoBasePressure Y = isoBasePressure R := isoBasePressure_eq_of_other_eq hother
    have h4eq := congrFun hY 4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, isoSource_apply, ↓reduceIte,
      pPerp_eq_isoBasePressure_sub, hbase] at h4eq
    have h4mul : Y 4 * (1 + (3 / 2 : ℝ) * c) = R 4 + c * isoBasePressure R := by
      field_simp [hτ] at h4eq
      linear_combination (1 / 2 : ℝ) * h4eq
    have h4val : Y 4 = (R 4 + c * isoBasePressure R) / (1 + (3 / 2 : ℝ) * c) :=
      eq_div_of_mul_eq hden h4mul
    ext m; by_cases hm : m = 4
    · subst hm; simp [isoBackwardEulerCell, h4val]
    · simp [isoBackwardEulerCell, hm, hother m hm]
  · intro hY; subst hY
    have hother : ∀ m : Fin 10, m ≠ 4 → isoBackwardEulerCell c R m = R m := fun m hm ↦ by
      simp [isoBackwardEulerCell, hm]
    have hbase : isoBasePressure (isoBackwardEulerCell c R) = isoBasePressure R :=
      isoBasePressure_eq_of_other_eq hother
    have hden2 : (2 : ℝ) + c * 3 ≠ 0 := fun h ↦ hden (by linarith)
    ext m; by_cases hm : m = 4
    · subst hm
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, isoSource_apply, ↓reduceIte,
        pPerp_eq_isoBasePressure_sub, hbase, isoBackwardEulerCell]
      field_simp [hτ, hden2]; ring
    · simp [isoBackwardEulerCell, hm]

/-- Stiff-limit relaxation contraction: `p_⊥ - p_∥` shrinks by `(1 + (3 / 2) * c)⁻¹` per implicit
backward-Euler relaxation solve. -/
theorem pPerp_sub_pPar_isoBackwardEulerCell {c : ℝ} (hden : 1 + (3 / 2 : ℝ) * c ≠ 0)
    (R : Fin 10 → ℝ) :
    pPerp (isoBackwardEulerCell c R) - isoBackwardEulerCell c R 4 =
      (pPerp R - R 4) / (1 + (3 / 2 : ℝ) * c) := by
  have hbase : isoBasePressure (isoBackwardEulerCell c R) = isoBasePressure R :=
    isoBasePressure_eq_of_other_eq fun m hm ↦ by simp [isoBackwardEulerCell, hm]
  have hden2 : (2 : ℝ) + c * 3 ≠ 0 := fun h ↦ hden (by linarith)
  rw [pPerp_eq_isoBasePressure_sub, pPerp_eq_isoBasePressure_sub, hbase]
  simp only [isoBackwardEulerCell, ↓reduceIte]
  field_simp [hden2]; ring

private noncomputable def dirkIsoStageAux {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp Fimp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (τ dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) :
    ℕ → ℤ → ℤ → Fin 10 → ℝ
  | 0 => fun i j ↦
      if h0 : 0 < s then
        let c := dt * T.implicit.matrix ⟨0, h0⟩ ⟨0, h0⟩ / τ
        isoBackwardEulerCell c (U₀ i j)
      else U₀ i j
  | n + 1 =>
      let prev := fun (k : Fin s) ↦ if k.1 ≤ n then dirkIsoStageAux T Fexp Fimp τ dt U₀ k.1
        else U₀
      fun i j ↦
        if hn1 : n + 1 < s then
          let idx : Fin s := ⟨n + 1, hn1⟩
          let R : ℤ → ℤ → Fin 10 → ℝ :=
            U₀ + dt • ((∑ k ∈ Finset.univ.filter (· < idx),
                T.explicit.matrix idx k • Fexp (prev k)) +
              (∑ k ∈ Finset.univ.filter (· < idx), T.implicit.matrix idx k • Fimp (prev k)))
          let c := dt * T.implicit.matrix idx idx / τ
          isoBackwardEulerCell c (R i j)
        else U₀ i j

/-- Explicit closed-form forward-substitution stages for any DIRK-Explicit IMEX tableau pairing
`Fexp` with the stiff isotropic relaxation source `isoGridSource τ`. -/
noncomputable def imexIsoDirkStages {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (τ dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (i : Fin s) : ℤ → ℤ → Fin 10 → ℝ :=
  dirkIsoStageAux T Fexp (isoGridSource τ) τ dt U₀ i.1

private lemma dirkIsoStageAux_eq {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (τ dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (n : ℕ) (hn : n < s) (i j : ℤ) :
    dirkIsoStageAux T Fexp (isoGridSource τ) τ dt U₀ n i j =
      isoBackwardEulerCell (dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ / τ)
        ((U₀ + dt • ((∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
            T.explicit.matrix ⟨n, hn⟩ k •
              Fexp (dirkIsoStageAux T Fexp (isoGridSource τ) τ dt U₀ k.1)) +
          (∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
            T.implicit.matrix ⟨n, hn⟩ k •
              isoGridSource τ (dirkIsoStageAux T Fexp (isoGridSource τ) τ dt U₀ k.1)))) i j) := by
  cases n with
  | zero =>
    simp only [dirkIsoStageAux, hn, ↓reduceDIte]
    have hlt : Finset.univ.filter (· < (⟨0, hn⟩ : Fin s)) = ∅ := by
      ext k; simp [Fin.lt_def]
    simp [hlt]
  | succ m =>
    simp only [dirkIsoStageAux, hn, ↓reduceDIte]
    refine congrArg (isoBackwardEulerCell _) (congrFun (congrFun ?_ i) j)
    refine congrArg (fun x ↦ U₀ + dt • x) (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k.1 ≤ m := by
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and] at hk; omega
      simp [hkm]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k.1 ≤ m := by
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and] at hk; omega
      simp [hkm]

/-- The explicit closed-form `imexIsoDirkStages` satisfies `IsIMEXGridStageSolution` whenever
`τ ≠ 0` and `1 + (3 / 2) * (dt * a_{ii} / τ) ≠ 0`. -/
theorem imexIsoDirkStages_isStageSolution {s : ℕ} (T : IMEXButcherTableau s)
    (hDIRK : T.IsDIRKExplicit)
    (Fexp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    {τ dt : ℝ} (hτ : τ ≠ 0)
    (hden : ∀ i : Fin s, 1 + (3 / 2 : ℝ) * (dt * T.implicit.matrix i i / τ) ≠ 0)
    (U₀ : ℤ → ℤ → Fin 10 → ℝ) :
    IsIMEXGridStageSolution T Fexp (isoGridSource τ) dt U₀
      (imexIsoDirkStages T Fexp τ dt U₀) := by
  intro idx
  rcases idx with ⟨n, hn⟩
  have hcell : ∀ i j,
      imexIsoDirkStages T Fexp τ dt U₀ ⟨n, hn⟩ i j =
        ((U₀ + dt • ((∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
            T.explicit.matrix ⟨n, hn⟩ k • Fexp (imexIsoDirkStages T Fexp τ dt U₀ k)) +
          (∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
            T.implicit.matrix ⟨n, hn⟩ k •
              isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ k)))) i j) +
          (τ * (dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ / τ)) •
            isoSource τ (imexIsoDirkStages T Fexp τ dt U₀ ⟨n, hn⟩ i j) := by
    intro i j
    rw [isoBackwardEulerCell_iff hτ (hden ⟨n, hn⟩)]
    exact dirkIsoStageAux_eq T Fexp τ dt U₀ n hn i j
  ext i j m
  have hij := congrFun (hcell i j) m
  have hmul : τ * (dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ / τ) =
      dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ := by field_simp [hτ]
  rw [hmul] at hij
  have hexp_sum : (∑ k : Fin s, T.explicit.matrix ⟨n, hn⟩ k •
        Fexp (imexIsoDirkStages T Fexp τ dt U₀ k)) =
      ∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
        T.explicit.matrix ⟨n, hn⟩ k • Fexp (imexIsoDirkStages T Fexp τ dt U₀ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (p := (· < (⟨n, hn⟩ : Fin s)))]
    have hzero : (∑ k ∈ Finset.univ.filter (fun x ↦ ¬ x < (⟨n, hn⟩ : Fin s)),
        T.explicit.matrix ⟨n, hn⟩ k • Fexp (imexIsoDirkStages T Fexp τ dt U₀ k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        rw [hDIRK.2 ⟨n, hn⟩ k hk, zero_smul]
    rw [hzero, add_zero]
  have himp_split : (∑ k : Fin s, T.implicit.matrix ⟨n, hn⟩ k •
        isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ k)) =
      (∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
          T.implicit.matrix ⟨n, hn⟩ k •
            isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ k)) +
        T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ •
          isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ ⟨n, hn⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not (p := (· < (⟨n, hn⟩ : Fin s)))]
    congr 1
    have hrest : Finset.univ.filter (fun k : Fin s ↦ ¬ k < (⟨n, hn⟩ : Fin s)) =
        insert (⟨n, hn⟩ : Fin s)
          (Finset.univ.filter (fun k : Fin s ↦ (⟨n, hn⟩ : Fin s) < k)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_lt, le_iff_eq_or_lt, eq_comm]
    rw [hrest, Finset.sum_insert (by simp)]
    have hgt : (∑ k ∈ Finset.univ.filter (fun k : Fin s ↦ (⟨n, hn⟩ : Fin s) < k),
        T.implicit.matrix ⟨n, hn⟩ k •
          isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [hDIRK.1 ⟨n, hn⟩ k hk, zero_smul]
    rw [hgt, add_zero]
  rw [hexp_sum, himp_split]
  simpa [smul_add, smul_smul, add_assoc] using hij

/-- Existence and uniqueness of the DIRK-Explicit IMEX grid stage solution with stiff
`isoGridSource τ`, whenever `0 < τ` and `1 + (3 / 2) * (dt * a_{ii} / τ) ≠ 0` (automatic for
all `dt ≥ 0` and nonnegative DIRK diagonals). -/
theorem existsUnique_isIMEXGridStageSolution_isoSource {s : ℕ} (T : IMEXButcherTableau s)
    (hDIRK : T.IsDIRKExplicit)
    (Fexp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    {τ dt : ℝ} (hτ : τ ≠ 0)
    (hden : ∀ i : Fin s, 1 + (3 / 2 : ℝ) * (dt * T.implicit.matrix i i / τ) ≠ 0)
    (U₀ : ℤ → ℤ → Fin 10 → ℝ) :
    ∃! Y : Fin s → ℤ → ℤ → Fin 10 → ℝ,
      IsIMEXGridStageSolution T Fexp (isoGridSource τ) dt U₀ Y := by
  refine ⟨imexIsoDirkStages T Fexp τ dt U₀,
    imexIsoDirkStages_isStageSolution T hDIRK Fexp hτ hden U₀, ?_⟩
  intro Y hY
  have huniq : ∀ n (hn : n < s), Y ⟨n, hn⟩ = imexIsoDirkStages T Fexp τ dt U₀ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hlt_eq : ∀ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
          Y k = imexIsoDirkStages T Fexp τ dt U₀ k := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and] at hk
        exact ih k.1 hk k.isLt
      have hYn := hY ⟨n, hn⟩
      have hexp_sum : (∑ k : Fin s, T.explicit.matrix ⟨n, hn⟩ k • Fexp (Y k)) =
          ∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
            T.explicit.matrix ⟨n, hn⟩ k •
              Fexp (imexIsoDirkStages T Fexp τ dt U₀ k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (p := (· < (⟨n, hn⟩ : Fin s)))]
        have hz : (∑ k ∈ Finset.univ.filter (fun k : Fin s ↦ ¬ k < (⟨n, hn⟩ : Fin s)),
            T.explicit.matrix ⟨n, hn⟩ k • Fexp (Y k)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
            rw [hDIRK.2 ⟨n, hn⟩ k hk, zero_smul]
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hlt_eq k hk]
      have himp_split : (∑ k : Fin s, T.implicit.matrix ⟨n, hn⟩ k • isoGridSource τ (Y k)) =
          (∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
              T.implicit.matrix ⟨n, hn⟩ k •
                isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ k)) +
            T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ • isoGridSource τ (Y ⟨n, hn⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not (p := (· < (⟨n, hn⟩ : Fin s)))]
        congr 1
        · exact Finset.sum_congr rfl fun k hk ↦ by rw [hlt_eq k hk]
        · have hrest : Finset.univ.filter (fun k : Fin s ↦ ¬ k < (⟨n, hn⟩ : Fin s)) =
              insert (⟨n, hn⟩ : Fin s)
                (Finset.univ.filter (fun k : Fin s ↦ (⟨n, hn⟩ : Fin s) < k)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              not_lt, le_iff_eq_or_lt, eq_comm]
          rw [hrest, Finset.sum_insert (by simp)]
          have hgt : (∑ k ∈ Finset.univ.filter (fun k : Fin s ↦ (⟨n, hn⟩ : Fin s) < k),
              T.implicit.matrix ⟨n, hn⟩ k • isoGridSource τ (Y k)) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [hDIRK.1 ⟨n, hn⟩ k hk, zero_smul]
          rw [hgt, add_zero]
      rw [hexp_sum, himp_split] at hYn
      ext i j m
      have hij : Y ⟨n, hn⟩ i j =
          ((U₀ + dt • ((∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
              T.explicit.matrix ⟨n, hn⟩ k • Fexp (imexIsoDirkStages T Fexp τ dt U₀ k)) +
            (∑ k ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin s)),
              T.implicit.matrix ⟨n, hn⟩ k •
                isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ k)))) i j) +
            (τ * (dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ / τ)) •
              isoSource τ (Y ⟨n, hn⟩ i j) := by
        have hmul : τ * (dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ / τ) =
            dt * T.implicit.matrix ⟨n, hn⟩ ⟨n, hn⟩ := by field_simp [hτ]
        rw [hmul]; ext r
        have hYr := congrFun (congrFun (congrFun hYn i) j) r
        simpa [smul_add, smul_smul, add_assoc] using hYr
      rw [isoBackwardEulerCell_iff hτ (hden ⟨n, hn⟩)] at hij
      have hdirk := congrFun (dirkIsoStageAux_eq T Fexp τ dt U₀ n hn i j) m
      exact (congrFun hij m).trans hdirk.symm
  ext ⟨n, hn⟩ i j m; exact congrFun (congrFun (congrFun (huniq n hn) i) j) m

/-- Fully discrete 2nd-order L-stable IMEX-ARK scheme `\oti` (`cas-sc-main.tex:753`), pairing
`semiDiscreteRhs2` explicitly and `isoSource τ` implicitly via `ssp222ImexTableau`. -/
noncomputable def o2esImexStep (ch τ dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  imexGridStageOut ssp222ImexTableau (cglGridRhs ch 2 1 1 dx dy) (isoGridSource τ) dt U
    (imexIsoDirkStages ssp222ImexTableau (cglGridRhs ch 2 1 1 dx dy) τ dt U)

/-- Fully discrete 3rd-order L-stable IMEX-ARK scheme `\othi` (`cas-sc-main.tex:755`), pairing
`semiDiscreteRhs3` explicitly and `isoSource τ` implicitly via `ark324L2saTableau`. -/
noncomputable def o3esImexStep (ch τ dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  imexGridStageOut ark324L2saTableau (cglGridRhs ch 3 2 2 dx dy) (isoGridSource τ) dt U
    (imexIsoDirkStages ark324L2saTableau (cglGridRhs ch 3 2 2 dx dy) τ dt U)

/-- Fully discrete 4th-order L-stable IMEX-ARK scheme `\ofi` (`cas-sc-main.tex:758`), pairing
`semiDiscreteRhs4` explicitly and `isoSource τ` implicitly via `ark436L2saTableau`. -/
noncomputable def o4esImexStep (ch τ dx dy dt : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) :
    ℤ → ℤ → Fin 10 → ℝ :=
  imexGridStageOut ark436L2saTableau (cglGridRhs ch 4 2 2 dx dy) (isoGridSource τ) dt U
    (imexIsoDirkStages ark436L2saTableau (cglGridRhs ch 4 2 2 dx dy) τ dt U)

private lemma dirk_diag_pos_imex_den {τ dt a : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt) (ha : 0 ≤ a) :
    1 + (3 / 2 : ℝ) * (dt * a / τ) ≠ 0 := by
  have h1 : 0 ≤ dt * a / τ := div_nonneg (mul_nonneg hdt ha) hτ.le
  linarith

private lemma o2esImex_den {τ dt : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt) (i : Fin 2) :
    1 + (3 / 2 : ℝ) * (dt * ssp222ImexTableau.implicit.matrix i i / τ) ≠ 0 := by
  refine dirk_diag_pos_imex_den hτ hdt ?_
  fin_cases i
  · change 0 ≤ ssp222ImexTableau.implicit.matrix 0 0
    rw [ssp222ImexTableau_implicit_matrix_zero_zero]; exact dirk2Nu_pos.le
  · change 0 ≤ ssp222ImexTableau.implicit.matrix 1 1
    rw [ssp222ImexTableau_implicit_matrix_one_one]; exact dirk2Nu_pos.le

private lemma o3esImex_den {τ dt : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt) (i : Fin 4) :
    1 + (3 / 2 : ℝ) * (dt * ark324L2saTableau.implicit.matrix i i / τ) ≠ 0 := by
  refine dirk_diag_pos_imex_den hτ hdt ?_
  fin_cases i
  · simp only [ark324L2saTableau_implicit_matrix_apply]; exact le_rfl
  · simp only [ark324L2saTableau_implicit_matrix_apply]; exact dirk3Nu_pos.le
  · simp only [ark324L2saTableau_implicit_matrix_apply]; exact dirk3Nu_pos.le
  · simp only [ark324L2saTableau_implicit_matrix_apply, ark324L2saTableau_implicit_weights_apply]
    exact dirk3Nu_pos.le

private lemma o4esImex_den {τ dt : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt) (i : Fin 6) :
    1 + (3 / 2 : ℝ) * (dt * ark436L2saTableau.implicit.matrix i i / τ) ≠ 0 :=
  dirk_diag_pos_imex_den hτ hdt (by
    fin_cases i <;> norm_num [ark436L2saTableau_implicit_matrix_apply])

/-- Unique stage solvability of `\oti`, `\othi`, and `\ofi` for every `τ > 0` and `dt ≥ 0`. -/
theorem o2esImex_unique_stages {ch τ dx dy dt : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt)
    (U : ℤ → ℤ → Fin 10 → ℝ) :
    ∃! Y : Fin 2 → ℤ → ℤ → Fin 10 → ℝ,
      IsIMEXGridStageSolution ssp222ImexTableau (cglGridRhs ch 2 1 1 dx dy)
        (isoGridSource τ) dt U Y :=
  existsUnique_isIMEXGridStageSolution_isoSource ssp222ImexTableau
    ssp222ImexTableau_isDIRKExplicit _ hτ.ne' (o2esImex_den hτ hdt) U

theorem o3esImex_unique_stages {ch τ dx dy dt : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt)
    (U : ℤ → ℤ → Fin 10 → ℝ) :
    ∃! Y : Fin 4 → ℤ → ℤ → Fin 10 → ℝ,
      IsIMEXGridStageSolution ark324L2saTableau (cglGridRhs ch 3 2 2 dx dy)
        (isoGridSource τ) dt U Y :=
  existsUnique_isIMEXGridStageSolution_isoSource ark324L2saTableau
    ark324L2saTableau_isDIRKExplicit _ hτ.ne' (o3esImex_den hτ hdt) U

theorem o4esImex_unique_stages {ch τ dx dy dt : ℝ} (hτ : 0 < τ) (hdt : 0 ≤ dt)
    (U : ℤ → ℤ → Fin 10 → ℝ) :
    ∃! Y : Fin 6 → ℤ → ℤ → Fin 10 → ℝ,
      IsIMEXGridStageSolution ark436L2saTableau (cglGridRhs ch 4 2 2 dx dy)
        (isoGridSource τ) dt U Y :=
  existsUnique_isIMEXGridStageSolution_isoSource ark436L2saTableau
    ark436L2saTableau_isDIRKExplicit _ hτ.ne' (o4esImex_den hτ hdt) U

/-- For any IMEX tableau whose implicit part is stiffly accurate (`T.implicit.IsStifflyAccurate`),
the stiff source `Fimp` vanishes identically from the update difference `U^{n+1} - Y_{s-1}`. -/
theorem imexGridStageOut_sub_last_of_implicit_stifflyAccurate {s : ℕ}
    (T : IMEXButcherTableau (s + 1)) (hSA : T.implicit.IsStifflyAccurate)
    (Fexp Fimp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    (dt : ℝ) (U₀ : ℤ → ℤ → Fin 10 → ℝ) (Y : Fin (s + 1) → ℤ → ℤ → Fin 10 → ℝ)
    (hY : IsIMEXGridStageSolution T Fexp Fimp dt U₀ Y) :
    imexGridStageOut T Fexp Fimp dt U₀ Y =
      Y (Fin.last s) +
        dt • ∑ j : Fin (s + 1), (T.explicit.weights j - T.explicit.matrix (Fin.last s) j) •
          Fexp (Y j) := by
  have hlast := hY (Fin.last s)
  rw [imexGridStageOut_def, hlast]
  have himp : (∑ j : Fin (s + 1), T.implicit.weights j • Fimp (Y j)) =
      ∑ j : Fin (s + 1), T.implicit.matrix (Fin.last s) j • Fimp (Y j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]
  rw [himp]
  have hexp : (∑ j : Fin (s + 1), T.explicit.weights j • Fexp (Y j)) =
      (∑ j : Fin (s + 1), T.explicit.matrix (Fin.last s) j • Fexp (Y j)) +
        ∑ j : Fin (s + 1), (T.explicit.weights j - T.explicit.matrix (Fin.last s) j) •
          Fexp (Y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul, add_sub_cancel]
  rw [hexp]
  simp only [smul_add]
  abel

/-- Any constant isotropic positive state `U₀` (`pPerp U₀ = U₀ 4`) is an exact fixed point of the
DIRK-IMEX grid stage solver and of `\oti`, `\othi`, and `\ofi`. -/
theorem imexIsoDirkStages_const {s : ℕ} (T : IMEXButcherTableau s) (hDIRK : T.IsDIRKExplicit)
    (ch : ℝ) {k p cp : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (dx dy τ dt : ℝ) (hτ : τ ≠ 0)
    (hden : ∀ i : Fin s, 1 + (3 / 2 : ℝ) * (dt * T.implicit.matrix i i / τ) ≠ 0)
    {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) (hiso : pPerp U₀ = U₀ 4) :
    imexIsoDirkStages T (cglGridRhs ch k p cp dx dy) τ dt (fun _ _ ↦ U₀) =
      fun _ _ _ ↦ U₀ := by
  have hconst : IsIMEXGridStageSolution T (cglGridRhs ch k p cp dx dy) (isoGridSource τ) dt
      (fun _ _ ↦ U₀) (fun _ _ _ ↦ U₀) := by
    intro i
    dsimp only
    rw [cglGridRhs_const ch hk hp dx dy hU,
      isoGridSource_eq_zero_of_iso τ fun _ _ ↦ hiso]
    simp only [smul_zero, Finset.sum_const_zero, add_zero]
  exact (existsUnique_isIMEXGridStageSolution_isoSource T hDIRK
    (cglGridRhs ch k p cp dx dy) hτ hden (fun _ _ ↦ U₀)).unique
    (imexIsoDirkStages_isStageSolution T hDIRK _ hτ hden (fun _ _ ↦ U₀)) hconst

theorem o2esImexStep_const (ch dx dy τ dt : ℝ) (hτ : 0 < τ) (hdt : 0 ≤ dt)
    {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) (hiso : pPerp U₀ = U₀ 4) :
    o2esImexStep ch τ dx dy dt (fun _ _ ↦ U₀) = fun _ _ ↦ U₀ := by
  have hst := imexIsoDirkStages_const ssp222ImexTableau ssp222ImexTableau_isDIRKExplicit
    ch (k := 2) (p := 1) (cp := 1) (by norm_num) le_rfl dx dy τ dt hτ.ne'
    (o2esImex_den hτ hdt) hU hiso
  rw [o2esImexStep, hst, imexGridStageOut_def,
    cglGridRhs_const ch (k := 2) (p := 1) (cp := 1) (by norm_num) le_rfl dx dy hU,
    isoGridSource_eq_zero_of_iso τ fun _ _ ↦ hiso]
  simp only [smul_zero, Finset.sum_const_zero, add_zero]

theorem o3esImexStep_const (ch dx dy τ dt : ℝ) (hτ : 0 < τ) (hdt : 0 ≤ dt)
    {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) (hiso : pPerp U₀ = U₀ 4) :
    o3esImexStep ch τ dx dy dt (fun _ _ ↦ U₀) = fun _ _ ↦ U₀ := by
  have hst := imexIsoDirkStages_const ark324L2saTableau ark324L2saTableau_isDIRKExplicit
    ch (k := 3) (p := 2) (cp := 2) (by norm_num) (by norm_num) dx dy τ dt hτ.ne'
    (o3esImex_den hτ hdt) hU hiso
  rw [o3esImexStep, hst, imexGridStageOut_def,
    cglGridRhs_const ch (k := 3) (p := 2) (cp := 2) (by norm_num) (by norm_num) dx dy hU,
    isoGridSource_eq_zero_of_iso τ fun _ _ ↦ hiso]
  simp only [smul_zero, Finset.sum_const_zero, add_zero]

theorem o4esImexStep_const (ch dx dy τ dt : ℝ) (hτ : 0 < τ) (hdt : 0 ≤ dt)
    {U₀ : Fin 10 → ℝ} (hU : IsPositiveState U₀) (hiso : pPerp U₀ = U₀ 4) :
    o4esImexStep ch τ dx dy dt (fun _ _ ↦ U₀) = fun _ _ ↦ U₀ := by
  have hst := imexIsoDirkStages_const ark436L2saTableau ark436L2saTableau_isDIRKExplicit
    ch (k := 4) (p := 2) (cp := 2) (by norm_num) (by norm_num) dx dy τ dt hτ.ne'
    (o4esImex_den hτ hdt) hU hiso
  rw [o4esImexStep, hst, imexGridStageOut_def,
    cglGridRhs_const ch (k := 4) (p := 2) (cp := 2) (by norm_num) (by norm_num) dx dy hU,
    isoGridSource_eq_zero_of_iso τ fun _ _ ↦ hiso]
  simp only [smul_zero, Finset.sum_const_zero, add_zero]

/-- Pointwise stiff-relaxation contraction at any stage `k` of `imexIsoDirkStages`:
the pressure anisotropy `p_⊥ - p_∥` is damped by `(1 + (3 / 2) * (dt * a_{kk} / τ))⁻¹`. -/
theorem imexIsoDirkStages_iso_gap {s : ℕ} (T : IMEXButcherTableau s)
    (Fexp : (ℤ → ℤ → Fin 10 → ℝ) → (ℤ → ℤ → Fin 10 → ℝ))
    {τ dt : ℝ} (hden : ∀ k : Fin s, 1 + (3 / 2 : ℝ) * (dt * T.implicit.matrix k k / τ) ≠ 0)
    (U₀ : ℤ → ℤ → Fin 10 → ℝ) (k : Fin s) (i j : ℤ) :
    let Y := imexIsoDirkStages T Fexp τ dt U₀
    let R := (U₀ + dt • ((∑ l ∈ Finset.univ.filter (· < k), T.explicit.matrix k l • Fexp (Y l)) +
      (∑ l ∈ Finset.univ.filter (· < k), T.implicit.matrix k l • isoGridSource τ (Y l)))) i j
    pPerp (Y k i j) - Y k i j 4 =
      (pPerp R - R 4) / (1 + (3 / 2 : ℝ) * (dt * T.implicit.matrix k k / τ)) := by
  dsimp only
  have hst : imexIsoDirkStages T Fexp τ dt U₀ k i j =
      isoBackwardEulerCell (dt * T.implicit.matrix k k / τ)
        ((U₀ + dt • ((∑ l ∈ Finset.univ.filter (· < k),
            T.explicit.matrix k l • Fexp (imexIsoDirkStages T Fexp τ dt U₀ l)) +
          (∑ l ∈ Finset.univ.filter (· < k),
            T.implicit.matrix k l •
              isoGridSource τ (imexIsoDirkStages T Fexp τ dt U₀ l)))) i j) := by
    simpa [imexIsoDirkStages] using dirkIsoStageAux_eq T Fexp τ dt U₀ k.1 k.isLt i j
  rw [hst]
  exact pPerp_sub_pPar_isoBackwardEulerCell (hden k) _

end IMEXSchemes

end Papers.arxiv_2602_20757


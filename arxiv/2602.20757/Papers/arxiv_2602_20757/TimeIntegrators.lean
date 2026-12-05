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

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.SecondOrderSSP
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit SSP-RK and IMEX-ARK Time Integrators (Section 5)

Formalization of the time-integration schemes cited in Section 5 (`cas-sc-main.tex:741-759`) of
Singh, Kumar, Bhoriya, and Balsara (`arXiv:2602.20757v2`) under standard Lean axioms:

1. **Fourth-order classical and IMEX Butcher conditions** (`IsOrderFour`, `IsIMEXOrderFour`) and
   their shared-node, equal-weight reduction (`isIMEXOrderFour_iff_of_hasSharedNodes_eq_weights`).
2. **Explicit SSP-RK schemes (`[gottlieb2001strong]`)**: bridges for 2nd-order SSP-RK
   (`heunTableau`, `sspRK2Step`) and 3rd-order SSP-RK (`shuOsherRK3Tableau`,
   `shuOsherRK3_strong_stability`), plus the classical 4-stage 4th-order `rk4Tableau`
   (`rk4Tableau_isOrderFour`, `rk4Tableau_explicitStep_eq_rk4Step`,
   `not_rk4Tableau_isAStable`, `not_rk4Tableau_shuOsher_ssp`).
3. **2nd-order L-stable IMEX (`[pareschi2005implicit]` `SSP2(2,2,2)`)**: `ssp222ImexTableau`
   (`ssp222ImexTableau_isIMEXOrderTwo`, `ssp222ImexTableau_implicit_isAStable`,
   `ssp222ImexTableau_implicit_isLStable`).
4. **3rd-order L-stable IMEX (`[kennedy2003additive]` `ARK3(2)4L[2]SA`)**: `ark324L2saTableau`
   parametrized over `dirk3Nu` (`ark324L2saTableau_isIMEXOrderThree`,
   `ark324L2saTableau_implicit_isStifflyAccurate`, `ark324L2saTableau_implicit_isAStable`,
   `ark324L2saTableau_implicit_isLStable`).
5. **4th-order L-stable IMEX (`[kennedy2003additive]` `ARK4(3)6L[2]SA`)**: `ark436L2saTableau`
   with exact rationals (`ark436L2saTableau_isIMEXOrderFour`,
   `ark436L2saTableau_implicit_isStifflyAccurate`, `ark436L2saTableau_implicit_isAStable`,
   `ark436L2saTableau_implicit_isLStable`).

## Source correspondence

* `cas-sc-main.tex:741-759` (`arXiv:2602.20757v2`), citing
  Gottlieb--Shu--Tadmor (2001), Pareschi--Russo (2005), and Kennedy--Carpenter (2003).
-/

public section

namespace Papers.arxiv_2602_20757

open NumericalAnalysis
open scoped Topology Matrix

section OrderFourConditions

/-- Classical order-4 Butcher conditions extending `ButcherTableau.IsOrderThree` with all four
quartic rooted-tree quadrature conditions. -/
def IsOrderFour {s : ℕ} (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24

/-- Definitional unfolding of `IsOrderFour`. -/
lemma isOrderFour_def {s : ℕ} (T : ButcherTableau s) :
    IsOrderFour T = (T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24) := by rfl

/-- Characterization of `IsOrderFour`. -/
@[simp, grind =] lemma isOrderFour_iff {s : ℕ} {T : ButcherTableau s} :
    IsOrderFour T ↔ T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := by exact Iff.rfl

/-- Order-4 Butcher conditions imply `ButcherTableau.IsOrderThree`. -/
theorem IsOrderFour.isOrderThree {s : ℕ} {T : ButcherTableau s} (h : IsOrderFour T) :
    T.IsOrderThree := h.1

/-- Classical order-4 IMEX Butcher conditions: `IsIMEXOrderThree`, individual `IsOrderFour`
for both constituent tableaus, and all 4-node colored P-series tree conditions indexed by
`Bool` (`false` = implicit, `true` = explicit). -/
def IsIMEXOrderFour {s : ℕ} (T : IMEXButcherTableau s) : Prop :=
  T.IsIMEXOrderThree ∧ IsOrderFour T.implicit ∧ IsOrderFour T.explicit ∧
    ∀ p q r u : Bool,
      let tab : Bool → ButcherTableau s := fun b ↦ cond b T.explicit T.implicit
      (∑ i : Fin s, (tab p).weights i * (tab q).nodes i * (tab r).nodes i * (tab u).nodes i) =
        1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        (tab p).weights i * (tab q).nodes i * (tab r).matrix i j * (tab u).nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        (tab p).weights i * (tab q).matrix i j * (tab r).nodes j * (tab u).nodes j) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        (tab p).weights i * (tab q).matrix i j * (tab r).matrix j k * (tab u).nodes k) = 1 / 24

/-- Definitional unfolding of `IsIMEXOrderFour`. -/
lemma isIMEXOrderFour_def {s : ℕ} (T : IMEXButcherTableau s) :
    IsIMEXOrderFour T = (T.IsIMEXOrderThree ∧ IsOrderFour T.implicit ∧ IsOrderFour T.explicit ∧
      ∀ p q r u : Bool,
        let tab : Bool → ButcherTableau s := fun b ↦ cond b T.explicit T.implicit
        (∑ i : Fin s, (tab p).weights i * (tab q).nodes i * (tab r).nodes i * (tab u).nodes i) =
          1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          (tab p).weights i * (tab q).nodes i * (tab r).matrix i j * (tab u).nodes j) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          (tab p).weights i * (tab q).matrix i j * (tab r).nodes j * (tab u).nodes j) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          (tab p).weights i * (tab q).matrix i j * (tab r).matrix j k * (tab u).nodes k) =
          1 / 24) := by rfl

/-- Characterization of `IsIMEXOrderFour`. -/
@[simp, grind =] lemma isIMEXOrderFour_iff {s : ℕ} {T : IMEXButcherTableau s} :
    IsIMEXOrderFour T ↔ T.IsIMEXOrderThree ∧ IsOrderFour T.implicit ∧ IsOrderFour T.explicit ∧
      ∀ p q r u : Bool,
        let tab : Bool → ButcherTableau s := fun b ↦ cond b T.explicit T.implicit
        (∑ i : Fin s, (tab p).weights i * (tab q).nodes i * (tab r).nodes i * (tab u).nodes i) =
          1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          (tab p).weights i * (tab q).nodes i * (tab r).matrix i j * (tab u).nodes j) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          (tab p).weights i * (tab q).matrix i j * (tab r).nodes j * (tab u).nodes j) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          (tab p).weights i * (tab q).matrix i j * (tab r).matrix j k * (tab u).nodes k) =
          1 / 24 := by exact Iff.rfl

/-- Order-4 IMEX conditions imply `IMEXButcherTableau.IsIMEXOrderThree`. -/
theorem IsIMEXOrderFour.isIMEXOrderThree {s : ℕ} {T : IMEXButcherTableau s}
    (h : IsIMEXOrderFour T) : T.IsIMEXOrderThree := h.1

/-- Under shared nodes `c = ĉ` and shared weights `b = b̂`, `IsIMEXOrderFour` reduces to
`IsIMEXOrderThree`, individual `IsOrderFour`, and the two mixed tall quartic trees
`bᵀ A_I A_E c = 1/24` and `bᵀ A_E A_I c = 1/24`. -/
theorem isIMEXOrderFour_iff_of_hasSharedNodes_eq_weights {s : ℕ} {T : IMEXButcherTableau s}
    (hc : T.HasSharedNodes) (hb : T.implicit.weights = T.explicit.weights) :
    IsIMEXOrderFour T ↔
      T.IsIMEXOrderThree ∧ IsOrderFour T.implicit ∧ IsOrderFour T.explicit ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.implicit.weights i * T.implicit.matrix i j * T.explicit.matrix j k *
            T.implicit.nodes k) = 1 / 24 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.implicit.weights i * T.explicit.matrix i j * T.implicit.matrix j k *
            T.implicit.nodes k) = 1 / 24 := by
  rw [isIMEXOrderFour_iff]
  constructor
  · rintro ⟨h3, hi, he, htrees⟩
    exact ⟨h3, hi, he, (htrees false false true false).2.2.2,
      (htrees false true false false).2.2.2⟩
  · rintro ⟨h3, hi, he, hie, hei⟩
    refine ⟨h3, hi, he, fun p q r u ↦ ?_⟩
    have hi' := isOrderFour_iff.mp hi
    have he' := isOrderFour_iff.mp he
    have hc' : T.explicit.nodes = T.implicit.nodes :=
      (IMEXButcherTableau.hasSharedNodes_iff.mp hc).symm
    have htab_w : ∀ x : Bool, (cond x T.explicit T.implicit).weights = T.implicit.weights := by
      intro x; cases x <;> simp [hb]
    have htab_c : ∀ x : Bool, (cond x T.explicit T.implicit).nodes = T.implicit.nodes := by
      intro x; cases x <;> simp [hc']
    simp only [htab_w, htab_c]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [pow_succ, mul_assoc] using hi'.2.1
    · cases r
      · exact hi'.2.2.1
      · simpa [hb, hc'] using he'.2.2.1
    · cases q
      · simpa [sq, mul_assoc] using hi'.2.2.2.1
      · simpa [hb, hc', sq, mul_assoc] using he'.2.2.2.1
    · cases q <;> cases r
      · exact hi'.2.2.2.2
      · exact hie
      · exact hei
      · simpa [hb, hc'] using he'.2.2.2.2

end OrderFourConditions

section StabilityHelpers

private lemma isDiagonallyImplicit_det_stabilityPencil {s : ℕ} {T : ButcherTableau s}
    (hDI : T.IsDiagonallyImplicit) (z : ℂ) :
    (T.stabilityPencil z).det = ∏ i : Fin s, (1 - z * (T.matrix i i : ℂ)) := by
  have hLT : (T.stabilityPencil z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, hij'.ne, ite_false,
      hDI i j hij', Complex.ofReal_zero, mul_zero, sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ hLT]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [ButcherTableau.stabilityPencil_apply]

private lemma stabilityFunction_of_mulVec_eq_one {s : ℕ} {T : ButcherTableau s}
    (hDI : T.IsDiagonallyImplicit) {z : ℂ} (hdiag : ∀ i : Fin s, 1 - z * (T.matrix i i : ℂ) ≠ 0)
    (x : Fin s → ℂ) (hx : T.stabilityPencil z *ᵥ x = 1) :
    (T.stabilityPencil z).det ≠ 0 ∧
      T.stabilityFunction z = 1 + z * dotProduct T.complexWeights x := by
  have hdet : (T.stabilityPencil z).det ≠ 0 := by
    rw [isDiagonallyImplicit_det_stabilityPencil hDI]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  have hinv : (T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ) = x := by
    calc
      (T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)
          = (T.stabilityPencil z)⁻¹ *ᵥ (T.stabilityPencil z *ᵥ x) := by rw [hx]
      _ = ((T.stabilityPencil z)⁻¹ * T.stabilityPencil z) *ᵥ x := by
          rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin s) (Fin s) ℂ) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
      _ = x := Matrix.one_mulVec x
  refine ⟨hdet, ?_⟩
  rw [T.stabilityFunction_of_det_ne_zero hdet, hinv]

private lemma complex_norm_sq_div_le_one {n d : ℂ} (hd : d ≠ 0)
    (hle : Complex.normSq n ≤ Complex.normSq d) : ‖n / d‖ ≤ 1 := by
  rw [norm_div]
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [div_le_one hd_pos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  exact hle

private lemma tendsto_inv_cobounded_poly_div {n : ℕ} (γ : ℝ) (hγ : γ ≠ 0)
    {P R : ℂ → ℂ} (hN : ∀ z : ℂ, z ≠ 0 → 1 - (γ : ℂ) * z ≠ 0 →
      R z = P (z⁻¹) / (z⁻¹ - (γ : ℂ)) ^ n)
    (hP : Filter.Tendsto P (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ))) :
    Filter.Tendsto R (Bornology.cobounded ℂ) (𝓝 (0 : ℂ)) := by
  have hinv : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 (0 : ℂ)) :=
    Filter.tendsto_inv₀_cobounded
  have hnum : Filter.Tendsto (fun z : ℂ ↦ P (z⁻¹)) (Bornology.cobounded ℂ) (𝓝 (0 : ℂ)) :=
    hP.comp hinv
  have hden_lim : (-(γ : ℂ)) ^ n ≠ 0 :=
    pow_ne_zero n (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hγ))
  have hden : Filter.Tendsto (fun z : ℂ ↦ (z⁻¹ - (γ : ℂ)) ^ n)
      (Bornology.cobounded ℂ) (𝓝 ((-(γ : ℂ)) ^ n)) := by
    simpa using ((hinv.sub_const (γ : ℂ)).pow n)
  have hquot : Filter.Tendsto (fun z : ℂ ↦ P (z⁻¹) / (z⁻¹ - (γ : ℂ)) ^ n)
      (Bornology.cobounded ℂ) (𝓝 (0 : ℂ)) := by
    simpa [Pi.div_def, zero_div] using hnum.div hden hden_lim
  refine hquot.congr' ?_
  have hz0 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0
    subst h0; norm_num at hz
  have hzg : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 - (γ : ℂ) * z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (1 / |γ| + 1)] with z hz h0
    have hmul : (γ : ℂ) * z = 1 := by
      have : 1 - (γ : ℂ) * z = 0 := h0
      linear_combination -this
    have hnorm : |γ| * ‖z‖ = 1 := by
      have := congrArg norm hmul
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using this
    have hge : 1 < |γ| * ‖z‖ := by
      have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
      calc
        1 = |γ| * (1 / |γ|) := by field_simp
        _ < |γ| * (1 / |γ| + 1) := by nlinarith
        _ ≤ |γ| * ‖z‖ := mul_le_mul_of_nonneg_left hz hγ_pos.le
    linarith
  filter_upwards [hz0, hzg] with z hz0' hzg'
  exact (hN z hz0' hzg').symm

end StabilityHelpers

/-! ### Explicit SSP-RK Methods (`[gottlieb2001strong]`, `cas-sc-main.tex:741-747`) -/

section ExplicitSSPRK

/-- Consistency, explicitness, and order-2 verification for the 2nd-order SSP-RK (`O2esExp`)
time integrator `heunTableau` (`[gottlieb2001strong]`). -/
theorem o2esExp_tableau_props :
    heunTableau.IsNodeConsistent ∧ heunTableau.IsExplicit ∧ heunTableau.IsOrderTwo :=
  ⟨heunTableau_isNodeConsistent, heunTableau_isExplicit, heunTableau_isOrderTwo⟩

/-- For an autonomous field `F : E → E`, `heunTableau.explicitStep F dt y` equals the 2nd-order
Shu--Osher convex-combination step `sspRK2Step t dt (fun _ ↦ F) y`. -/
theorem heunTableau_explicitStep_eq_sspRK2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (t dt : ℝ) (y : E) :
    heunTableau.explicitStep F dt y =
      NumericalAnalysis.TimeIntegration.sspRK2Step t dt (fun _ ↦ F) y := by
  rw [heunTableau_explicitStep_eq_heunStep, heunStep_apply,
    NumericalAnalysis.TimeIntegration.sspRK2Step_def,
    NumericalAnalysis.TimeIntegration.forwardEulerStep_def]
  dsimp only
  module

/-- Convex invariant-set preservation for the 2nd-order SSP-RK step `sspRK2Step` under the
forward-Euler CFL condition (`[gottlieb2001strong]`). -/
private theorem o2esExp_ssp_convex_invariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {t dt : ℝ} {f : ℝ → E → E} {y : E} (hy : y ∈ C)
    (hfe : ∀ s u, u ∈ C → NumericalAnalysis.TimeIntegration.forwardEulerStep s dt f u ∈ C) :
    NumericalAnalysis.TimeIntegration.sspRK2Step t dt f y ∈ C :=
  NumericalAnalysis.TimeIntegration.sspRK2Step_invariant_convex hC hy
    (hfe (t + dt) _ (hfe t y hy))

/-- Consistency, explicitness, and order-3 verification for the 3rd-order SSP-RK (`O3esExp`)
time integrator `shuOsherRK3Tableau` (`[gottlieb2001strong]`). -/
theorem o3esExp_tableau_props :
    shuOsherRK3Tableau.IsNodeConsistent ∧ shuOsherRK3Tableau.IsExplicit ∧
      shuOsherRK3Tableau.IsOrderThree :=
  ⟨shuOsherRK3Tableau_isNodeConsistent, shuOsherRK3Tableau_isExplicit,
    shuOsherRK3Tableau_isOrderThree⟩

/-- Equivalence between `shuOsherRK3Tableau.explicitStep` and the 3-stage Shu--Osher SSP
recursion `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta` over any real module `E`. -/
theorem shuOsherRK3Tableau_explicitStep_eq_shuOsherStages {E : Type*} [AddCommGroup E]
    [Module ℝ E] (L : E → E) (Δt : ℝ) (u₀ : E) :
    shuOsherRK3Tableau.explicitStep L Δt u₀ =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 := by
  have hsol := shuOsherRK3Tableau_isStageSolution L Δt u₀
  have hstages := shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution
    shuOsherRK3Tableau_isExplicit hsol
  rw [shuOsherStages_three_eq_stageOut, ButcherTableau.explicitStep_apply, hstages]

/-- Strong stability preservation for the 3rd-order SSP-RK (`O3esExp`) integrator under
`0 ≤ Δt ≤ τ_FE` (`[gottlieb2001strong]`). -/
theorem o3esExp_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (shuOsherRK3Tableau.explicitStep L Δt u₀) ≤ J u₀ := by
  rw [shuOsherRK3Tableau_explicitStep_eq_shuOsherStages]
  exact (shuOsherRK3_strong_stability u₀ hJ hFE hΔt_nonneg hΔt_le).2

/-- The classical 4-stage, 4th-order explicit Runge--Kutta (`O4esExp`, RK4) Butcher tableau:
`A = [[0,0,0,0], [1/2,0,0,0], [0,1/2,0,0], [0,0,1,0]]`, `b = [1/6, 1/3, 1/3, 1/6]`,
`c = [0, 1/2, 1/2, 1]`. -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- Definitional unfolding of `rk4Tableau`. -/
lemma rk4Tableau_def :
    rk4Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1 / 2
          | 2, 1 => 1 / 2
          | 3, 2 => 1
          | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := by rfl

@[simp, grind =] lemma rk4Tableau_matrix_apply (i j : Fin 4) :
    rk4Tableau.matrix i j =
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0 := by rfl
@[simp, grind =] lemma rk4Tableau_weights_apply (i : Fin 4) :
    rk4Tableau.weights i =
      match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6 := by rfl
@[simp, grind =] lemma rk4Tableau_nodes_apply (i : Fin 4) :
    rk4Tableau.nodes i =
      match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 := by rfl

/-- `rk4Tableau` is node-consistent. -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- `rk4Tableau` is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `rk4Tableau` satisfies all 8 classical Butcher order conditions up to order 4. -/
theorem rk4Tableau_isOrderFour : IsOrderFour rk4Tableau := by
  rw [isOrderFour_iff, ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma rk4Tableau_explicitStages_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h x : ℝ) (y₀ : E) :
    rk4Tableau.explicitStages F h y₀ 0 = y₀ ∧
    F (rk4Tableau.explicitStages F h y₀ 0) = rk4Stage1 (fun _ ↦ F) x y₀ ∧
    rk4Tableau.explicitStages F h y₀ 1 = y₀ + (h / 2) • rk4Stage1 (fun _ ↦ F) x y₀ ∧
    F (rk4Tableau.explicitStages F h y₀ 1) = rk4Stage2 (fun _ ↦ F) h x y₀ ∧
    rk4Tableau.explicitStages F h y₀ 2 = y₀ + (h / 2) • rk4Stage2 (fun _ ↦ F) h x y₀ ∧
    F (rk4Tableau.explicitStages F h y₀ 2) = rk4Stage3 (fun _ ↦ F) h x y₀ ∧
    rk4Tableau.explicitStages F h y₀ 3 = y₀ + h • rk4Stage3 (fun _ ↦ F) h x y₀ ∧
    F (rk4Tableau.explicitStages F h y₀ 3) = rk4Stage4 (fun _ ↦ F) h x y₀ := by
  have h0 : rk4Tableau.explicitStages F h y₀ 0 = y₀ := rk4Tableau.explicitStages_zero F h y₀
  have hf0 : F (rk4Tableau.explicitStages F h y₀ 0) = rk4Stage1 (fun _ ↦ F) x y₀ := by
    rw [h0, rk4Stage1_apply]
  have h1 : rk4Tableau.explicitStages F h y₀ 1 = y₀ + (h / 2) • rk4Stage1 (fun _ ↦ F) x y₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [smul_smul, div_eq_mul_inv]
  have hf1 : F (rk4Tableau.explicitStages F h y₀ 1) = rk4Stage2 (fun _ ↦ F) h x y₀ := by
    rw [h1, rk4Stage2_apply]
  have h2 : rk4Tableau.explicitStages F h y₀ 2 = y₀ + (h / 2) • rk4Stage2 (fun _ ↦ F) h x y₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [hf1, smul_smul, div_eq_mul_inv]
  have hf2 : F (rk4Tableau.explicitStages F h y₀ 2) = rk4Stage3 (fun _ ↦ F) h x y₀ := by
    rw [h2, rk4Stage3_apply]
  have h3 : rk4Tableau.explicitStages F h y₀ 3 = y₀ + h • rk4Stage3 (fun _ ↦ F) h x y₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [hf2]
  have hf3 : F (rk4Tableau.explicitStages F h y₀ 3) = rk4Stage4 (fun _ ↦ F) h x y₀ := by
    rw [h3, rk4Stage4_apply]
  exact ⟨h0, hf0, h1, hf1, h2, hf2, h3, hf3⟩

private lemma fin4_val_three : (3 : Fin 4).1 = 3 := rfl

/-- For an autonomous field `F : E → E`, `rk4Tableau.stageOut` at `rk4Tableau.explicitStages`
coincides with `RungeKuttaFour.rk4Step (fun _ ↦ F) h x y₀`. -/
theorem rk4Tableau_stageOut_eq_rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h x : ℝ) (y₀ : E) :
    rk4Tableau.stageOut F h y₀ (rk4Tableau.explicitStages F h y₀) =
      rk4Step (fun _ ↦ F) h x y₀ := by
  obtain ⟨_, hf0, _, hf1, _, hf2, _, hf3⟩ := rk4Tableau_explicitStages_eval F h x y₀
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_four, rk4Step_eq_add_div_six_smul]
  simp only [Fin.isValue, rk4Tableau_weights_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin4_val_three, hf0, hf1, hf2, hf3]
  module

/-- For an autonomous field `F : E → E`, `rk4Tableau.explicitStep F h y₀` equals `rk4Step`. -/
theorem rk4Tableau_explicitStep_eq_rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h x : ℝ) (y₀ : E) :
    rk4Tableau.explicitStep F h y₀ = rk4Step (fun _ ↦ F) h x y₀ :=
  rk4Tableau_stageOut_eq_rk4Step F h x y₀

/-- Stability polynomial `R(z) = 1 + z + z^2/2 + z^3/6 + z^4/24` of `rk4Tableau`. -/
theorem rk4Tableau_stabilityFunction (z : ℂ) :
    rk4Tableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  let x : Fin 4 → ℂ := ![1, 1 + z / 2, 1 + z / 2 + z ^ 2 / 4, 1 + z + z ^ 2 / 2 + z ^ 3 / 4]
  have hx : rk4Tableau.stabilityPencil z *ᵥ x = 1 := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x] <;> ring
  have hsf := (stabilityFunction_of_mulVec_eq_one rk4Tableau_isExplicit.isDiagonallyImplicit
    (fun i ↦ by fin_cases i <;> simp) x hx).2
  rw [hsf, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, ButcherTableau.complexWeights_apply, rk4Tableau_weights_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, x]
  push_cast
  ring

/-- Real restriction of `rk4Tableau.stabilityFunction` matches `rk4StabilityPoly`. -/
theorem rk4Tableau_stabilityFunction_ofReal (x : ℝ) :
    rk4Tableau.stabilityFunction x = (rk4StabilityPoly x : ℂ) := by
  rw [rk4Tableau_stabilityFunction, rk4StabilityPoly_apply]
  push_cast
  ring

/-- `rk4Tableau` is NOT $A$-stable (`R(-4) = 5`, violating `‖R(z)‖ ≤ 1` for `z.re ≤ 0`). -/
theorem not_rk4Tableau_isAStable : ¬ rk4Tableau.IsAStable := by
  intro hA
  have h4 := (hA (-4) (by norm_num)).2
  rw [rk4Tableau_stabilityFunction] at h4
  norm_num at h4

/-- Lipschitz perturbation bound for `rk4Tableau.explicitStep` inherited from
`norm_rk4Step_sub_le`. -/
theorem norm_rk4Tableau_explicitStep_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : ℝ} (hF : ∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ L * ‖z₁ - z₂‖) (h : ℝ) (y₁ y₂ : E) :
    ‖rk4Tableau.explicitStep F h y₁ - rk4Tableau.explicitStep F h y₂‖ ≤
      rk4StabilityPoly (|h| * L) * ‖y₁ - y₂‖ := by
  rw [rk4Tableau_explicitStep_eq_rk4Step F h 0 y₁, rk4Tableau_explicitStep_eq_rk4Step F h 0 y₂]
  exact norm_rk4Step_sub_le (fun _ ↦ hF) h 0 y₁ y₂

/-- Negative SSP obstruction for 4-stage 4th-order RK (`[gottlieb2001strong]`): `rk4Tableau`
admits no nonnegative Shu--Osher convex-combination representation `(α, β)` with a finite positive
CFL coefficient (`α_{3k} = 0 → β_{3k} = 0`). -/
theorem not_rk4Tableau_shuOsher_ssp :
    ¬ ∃ (α β : ℕ → ℕ → ℝ) (τ : ℝ), 0 < τ ∧
      (∀ i, 1 ≤ i → i ≤ 3 → ∀ k : Fin i, 0 ≤ α i k ∧ 0 ≤ β i k ∧ β i k ≤ τ * α i k) ∧
      (∀ (L : ℝ → ℝ) (i : Fin 4),
        shuOsherStages α β L 1 0 i = rk4Tableau.explicitStages L 1 0 i) := by
  rintro ⟨α, β, _, _, hnonneg, hmatch⟩
  let L₁ : ℝ → ℝ := fun x ↦ if x = 0 then 2 else if x = 1 then 4 else 0
  have h1 : shuOsherStages α β L₁ 1 0 3 = rk4Tableau.explicitStages L₁ 1 0 3 := hmatch L₁ 3
  obtain ⟨h10, _, h11, _, h12, _, h13, _⟩ := rk4Tableau_explicitStages_eval L₁ 1 0 0
  have hY0 : rk4Tableau.explicitStages L₁ 1 0 0 = 0 := h10
  have hY1 : rk4Tableau.explicitStages L₁ 1 0 1 = 1 := by
    rw [h11, rk4Stage1_apply]; norm_num [L₁]
  have hY2 : rk4Tableau.explicitStages L₁ 1 0 2 = 2 := by
    rw [h12, rk4Stage2_apply, rk4Stage1_apply]; norm_num [L₁]
  have hY3 : rk4Tableau.explicitStages L₁ 1 0 3 = 0 := by
    rw [h13, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]; norm_num [L₁]
  have hs0 : shuOsherStages α β L₁ 1 0 0 = 0 := (hmatch L₁ 0).trans hY0
  have hs1 : shuOsherStages α β L₁ 1 0 1 = 1 := (hmatch L₁ 1).trans hY1
  have hs2 : shuOsherStages α β L₁ 1 0 2 = 2 := (hmatch L₁ 2).trans hY2
  rw [shuOsherStages_succ, Fin.sum_univ_three] at h1
  simp only [Nat.reduceAdd, Fin.val_zero, Fin.val_one, Fin.val_two, hs0, hs1, hs2,
    smul_eq_mul, one_mul, mul_zero, zero_add] at h1
  rw [hY3] at h1
  have hL0 : L₁ 0 = 2 := by norm_num [L₁]
  have hL1 : L₁ 1 = 4 := by norm_num [L₁]
  have hL2 : L₁ 2 = 0 := by norm_num [L₁]
  rw [hL0, hL1, hL2] at h1
  have h0 := hnonneg 3 (by norm_num) le_rfl 0
  have h1p := hnonneg 3 (by norm_num) le_rfl 1
  have h2p := hnonneg 3 (by norm_num) le_rfl 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1p h2p
  have hβ0 : β 3 0 = 0 := by linarith [h1, h0.2.1, h1p.1, h1p.2.1, h2p.1]
  have hα1 : α 3 1 = 0 := by linarith [h1, h0.2.1, h1p.1, h1p.2.1, h2p.1]
  have hβ1 : β 3 1 = 0 := by linarith [h1, h0.2.1, h1p.1, h1p.2.1, h2p.1]
  have hα2 : α 3 2 = 0 := by linarith [h1, h0.2.1, h1p.1, h1p.2.1, h2p.1]
  have hβ2 : β 3 2 = 0 := by
    have h := h2p.2.2
    rw [hα2, mul_zero] at h
    exact le_antisymm h h2p.2.1
  let L₂ : ℝ → ℝ := fun x ↦ if x = 0 then 2 else if x = 1 then 4 else 1
  have h2 : shuOsherStages α β L₂ 1 0 3 = rk4Tableau.explicitStages L₂ 1 0 3 := hmatch L₂ 3
  obtain ⟨h20, _, h21, _, h22, _, h23, _⟩ := rk4Tableau_explicitStages_eval L₂ 1 0 0
  have hY0' : rk4Tableau.explicitStages L₂ 1 0 0 = 0 := h20
  have hY1' : rk4Tableau.explicitStages L₂ 1 0 1 = 1 := by
    rw [h21, rk4Stage1_apply]; norm_num [L₂]
  have hY2' : rk4Tableau.explicitStages L₂ 1 0 2 = 2 := by
    rw [h22, rk4Stage2_apply, rk4Stage1_apply]; norm_num [L₂]
  have hY3' : rk4Tableau.explicitStages L₂ 1 0 3 = 1 := by
    rw [h23, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]; norm_num [L₂]
  have hs0' : shuOsherStages α β L₂ 1 0 0 = 0 := (hmatch L₂ 0).trans hY0'
  have hs1' : shuOsherStages α β L₂ 1 0 1 = 1 := (hmatch L₂ 1).trans hY1'
  have hs2' : shuOsherStages α β L₂ 1 0 2 = 2 := (hmatch L₂ 2).trans hY2'
  rw [shuOsherStages_succ, Fin.sum_univ_three, hY3'] at h2
  simp only [Nat.reduceAdd, Fin.val_zero, Fin.val_one, Fin.val_two, hs0', hs1', hs2',
    smul_eq_mul, hβ0, hα1, hβ1, hα2, hβ2, zero_mul] at h2
  norm_num at h2

end ExplicitSSPRK

/-! ### 2nd-Order L-Stable IMEX: Pareschi--Russo `SSP2(2,2,2)` (`O2esImex`) -/

section SSP222

/-- The 2-stage, 2nd-order L-stable Pareschi--Russo (`[pareschi2005implicit]`) IMEX-RK tableau
`SSP2(2,2,2)` with `γ = dirk2Nu = 1 - √2 / 2` and explicit Heun partner `heunTableau`. -/
noncomputable def ssp222ImexTableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => dirk2Nu
        | 1, 0 => 1 - 2 * dirk2Nu
        | 1, 1 => dirk2Nu
        | _, _ => 0
      weights := fun _ ↦ 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => dirk2Nu | _ => 1 - dirk2Nu }
  explicit := heunTableau

/-- Definitional unfolding of `ssp222ImexTableau`. -/
lemma ssp222ImexTableau_def :
    ssp222ImexTableau =
      ⟨⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => dirk2Nu
          | 1, 0 => 1 - 2 * dirk2Nu
          | 1, 1 => dirk2Nu
          | _, _ => 0,
          fun _ ↦ 1 / 2, fun i ↦ match i.1 with | 0 => dirk2Nu | _ => 1 - dirk2Nu⟩,
        heunTableau⟩ := by rfl

@[simp, grind =] lemma ssp222ImexTableau_implicit_matrix_zero_zero :
    ssp222ImexTableau.implicit.matrix 0 0 = dirk2Nu := by rfl
@[simp, grind =] lemma ssp222ImexTableau_implicit_matrix_zero_one :
    ssp222ImexTableau.implicit.matrix 0 1 = 0 := by rfl
@[simp, grind =] lemma ssp222ImexTableau_implicit_matrix_one_zero :
    ssp222ImexTableau.implicit.matrix 1 0 = 1 - 2 * dirk2Nu := by rfl
@[simp, grind =] lemma ssp222ImexTableau_implicit_matrix_one_one :
    ssp222ImexTableau.implicit.matrix 1 1 = dirk2Nu := by rfl
@[simp, grind =] lemma ssp222ImexTableau_implicit_weights (i : Fin 2) :
    ssp222ImexTableau.implicit.weights i = 1 / 2 := by rfl
@[simp, grind =] lemma ssp222ImexTableau_implicit_nodes_zero :
    ssp222ImexTableau.implicit.nodes 0 = dirk2Nu := by rfl
@[simp, grind =] lemma ssp222ImexTableau_implicit_nodes_one :
    ssp222ImexTableau.implicit.nodes 1 = 1 - dirk2Nu := by rfl

/-- The explicit component of `ssp222ImexTableau` coincides with `heunTableau`. -/
theorem ssp222ImexTableau_explicit_eq_heun : ssp222ImexTableau.explicit = heunTableau := by rfl

/-- The implicit component of `ssp222ImexTableau` is node-consistent. -/
theorem ssp222ImexTableau_implicit_isNodeConsistent :
    ssp222ImexTableau.implicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; ring

/-- The explicit component of `ssp222ImexTableau` is node-consistent. -/
theorem ssp222ImexTableau_explicit_isNodeConsistent :
    ssp222ImexTableau.explicit.IsNodeConsistent := heunTableau_isNodeConsistent

/-- `ssp222ImexTableau` does NOT have shared nodes (`c_0 = dirk2Nu ≠ 0 = ĉ_0`). -/
theorem not_ssp222ImexTableau_hasSharedNodes : ¬ ssp222ImexTableau.HasSharedNodes := by
  intro h
  have h0 := h.apply 0
  simp only [ssp222ImexTableau_implicit_nodes_zero, ssp222ImexTableau_explicit_eq_heun,
    heunTableau_nodes_zero] at h0
  exact dirk2Nu_ne_zero h0

/-- `ssp222ImexTableau` is DIRK--explicit. -/
theorem ssp222ImexTableau_isDIRKExplicit : ssp222ImexTableau.IsDIRKExplicit := by
  refine ⟨fun i j hij ↦ ?_, heunTableau_isExplicit⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- `ssp222ImexTableau.implicit` is NOT stiffly accurate (`b_1 = 1/2 ≠ dirk2Nu`). -/
theorem not_ssp222ImexTableau_implicit_isStifflyAccurate :
    ¬ ssp222ImexTableau.implicit.IsStifflyAccurate := by
  intro h
  have h1 := h 1
  change ssp222ImexTableau.implicit.matrix 1 1 = ssp222ImexTableau.implicit.weights 1 at h1
  simp only [ssp222ImexTableau_implicit_matrix_one_one,
    ssp222ImexTableau_implicit_weights] at h1
  linarith [dirk2Nu_lt_one_third]

/-- `ssp222ImexTableau` satisfies the classical and coupled 2nd-order IMEX Butcher conditions. -/
theorem ssp222ImexTableau_isIMEXOrderTwo : ssp222ImexTableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, ssp222ImexTableau_implicit_weights,
    ssp222ImexTableau_implicit_nodes_zero, ssp222ImexTableau_implicit_nodes_one,
    ssp222ImexTableau_explicit_eq_heun, heunTableau_isOrderTwo]
  refine ⟨⟨by ring, by ring⟩, trivial, ?_, ?_⟩
  · simp [heunTableau_nodes_zero, heunTableau_nodes_one]
  · simp [heunTableau_weights_apply]; ring

/-- Determinant of the `ssp222ImexTableau.implicit` stability pencil matches `dirk2Tableau`. -/
theorem det_ssp222ImexTableau_implicit_stabilityPencil (z : ℂ) :
    (ssp222ImexTableau.implicit.stabilityPencil z).det = (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
  rw [isDiagonallyImplicit_det_stabilityPencil ssp222ImexTableau_isDIRKExplicit.1,
    Fin.prod_univ_two]
  simp only [Fin.isValue, ssp222ImexTableau_implicit_matrix_zero_zero,
    ssp222ImexTableau_implicit_matrix_one_one, sq]
  ring

/-- The implicit stability function of `ssp222ImexTableau` equals `dirk2Tableau.stabilityFunction`
pointwise on `ℂ` (both `(1 + (1 - 2ν) z) / (1 - ν z)^2` away from `1 - ν z = 0`, and `0` at
`1 - ν z = 0`). -/
theorem ssp222ImexTableau_implicit_stabilityFunction_eq_dirk2 (z : ℂ) :
    ssp222ImexTableau.implicit.stabilityFunction z = dirk2Tableau.stabilityFunction z := by
  by_cases hz : 1 - (dirk2Nu : ℂ) * z = 0
  · have hdet1 : (ssp222ImexTableau.implicit.stabilityPencil z).det = 0 := by
      rw [det_ssp222ImexTableau_implicit_stabilityPencil, hz, zero_pow (by norm_num)]
    have hdet2 : (dirk2Tableau.stabilityPencil z).det = 0 := by
      rw [det_dirk2Tableau_stabilityPencil, hz, zero_pow (by norm_num)]
    rw [ssp222ImexTableau.implicit.stabilityFunction_of_det_eq_zero hdet1,
      dirk2Tableau.stabilityFunction_of_det_eq_zero hdet2]
  · have hdet1 : (ssp222ImexTableau.implicit.stabilityPencil z).det ≠ 0 := by
      rw [det_ssp222ImexTableau_implicit_stabilityPencil]
      exact pow_ne_zero 2 hz
    rw [ssp222ImexTableau.implicit.stabilityFunction_eq_det_div hdet1,
      det_ssp222ImexTableau_implicit_stabilityPencil, dirk2Tableau_stabilityFunction hz]
    congr 1
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
      Matrix.one_apply, Fin.isValue, ssp222ImexTableau_implicit_matrix_zero_zero,
      ssp222ImexTableau_implicit_matrix_zero_one, ssp222ImexTableau_implicit_matrix_one_zero,
      ssp222ImexTableau_implicit_matrix_one_one, ssp222ImexTableau_implicit_weights]
    have hsq : (dirk2Nu : ℂ) ^ 2 - 2 * (dirk2Nu : ℂ) + 1 / 2 = 0 := by
      simpa using congrArg Complex.ofReal dirk2Nu_sq
    push_cast
    linear_combination z ^ 2 * hsq

/-- `ssp222ImexTableau.implicit` is $A$-stable (`O2esImex`). -/
theorem ssp222ImexTableau_implicit_isAStable : ssp222ImexTableau.implicit.IsAStable := by
  intro z hz
  have h2 := dirk2Tableau_isAStable z hz
  have hlin : 1 - (dirk2Nu : ℂ) * z ≠ 0 := fun h0 ↦ by
    apply h2.1
    rw [det_dirk2Tableau_stabilityPencil, h0, zero_pow (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [det_ssp222ImexTableau_implicit_stabilityPencil]
    exact pow_ne_zero 2 hlin
  · rw [ssp222ImexTableau_implicit_stabilityFunction_eq_dirk2]
    exact h2.2

/-- `ssp222ImexTableau.implicit` is $L$-stable (`O2esImex`). -/
theorem ssp222ImexTableau_implicit_isLStable : ssp222ImexTableau.implicit.IsLStable :=
  ⟨ssp222ImexTableau_implicit_isAStable,
    dirk2Tableau_isLStable.2.congr
      (fun z ↦ (ssp222ImexTableau_implicit_stabilityFunction_eq_dirk2 z).symm)⟩

end SSP222

/-! ### 3rd-Order L-Stable IMEX: Kennedy--Carpenter `ARK3(2)4L[2]SA` (`O3esImex`) -/

section ARK324L2SA

private noncomputable def ark3Weights (i : Fin 4) : ℝ :=
  match i.1 with
  | 0 => dirk3Nu ^ 2 / 6 + dirk3Nu / 6 + 1 / 12
  | 1 => 393 * dirk3Nu ^ 2 / 242 - 1049 * dirk3Nu / 242 + 477 / 484
  | 2 => -650 * dirk3Nu ^ 2 / 363 + 1150 * dirk3Nu / 363 - 25 / 363
  | _ => dirk3Nu

private noncomputable def ark3Nodes (i : Fin 4) : ℝ :=
  match i.1 with | 0 => 0 | 1 => 2 * dirk3Nu | 2 => 3 / 5 | _ => 1

private noncomputable def ark3ImplicitMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => dirk3Nu
    | 1, 1 => dirk3Nu
    | 2, 0 => -27 * dirk3Nu ^ 2 / 50 + 31 * dirk3Nu / 50 + 9 / 100
    | 2, 1 => 27 * dirk3Nu ^ 2 / 50 - 81 * dirk3Nu / 50 + 51 / 100
    | 2, 2 => dirk3Nu
    | 3, _ => ark3Weights j
    | _, _ => 0

private noncomputable def ark3ExplicitMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 2 * dirk3Nu
    | 2, 0 => -27 * dirk3Nu ^ 2 / 50 + 81 * dirk3Nu / 50 - 21 / 100
    | 2, 1 => 27 * dirk3Nu ^ 2 / 50 - 81 * dirk3Nu / 50 + 81 / 100
    | 3, 0 => -136 * dirk3Nu ^ 2 / 121 + 1271 * dirk3Nu / 363 - 413 / 726
    | 3, 1 => 156 * dirk3Nu ^ 2 / 121 - 397 * dirk3Nu / 121 + 133 / 242
    | 3, 2 => -20 * dirk3Nu ^ 2 / 121 - 80 * dirk3Nu / 363 + 370 / 363
    | _, _ => 0

/-- The 4-stage, 3rd-order L-stable Kennedy--Carpenter (`[kennedy2003additive]`) IMEX-RK tableau
`ARK3(2)4L[2]SA` parametrized exactly over `ℚ(dirk3Nu)` (`6γ^3 - 18γ^2 + 9γ - 1 = 0`). -/
noncomputable def ark324L2saTableau : IMEXButcherTableau 4 where
  implicit := ⟨ark3ImplicitMatrix, ark3Weights, ark3Nodes⟩
  explicit := ⟨ark3ExplicitMatrix, ark3Weights, ark3Nodes⟩

@[simp, grind =] lemma ark324L2saTableau_implicit_weights_apply (i : Fin 4) :
    ark324L2saTableau.implicit.weights i =
      match i.1 with
      | 0 => dirk3Nu ^ 2 / 6 + dirk3Nu / 6 + 1 / 12
      | 1 => 393 * dirk3Nu ^ 2 / 242 - 1049 * dirk3Nu / 242 + 477 / 484
      | 2 => -650 * dirk3Nu ^ 2 / 363 + 1150 * dirk3Nu / 363 - 25 / 363
      | _ => dirk3Nu := by rfl

@[simp, grind =] lemma ark324L2saTableau_explicit_weights_apply (i : Fin 4) :
    ark324L2saTableau.explicit.weights i = ark324L2saTableau.implicit.weights i := by rfl

@[simp, grind =] lemma ark324L2saTableau_implicit_nodes_apply (i : Fin 4) :
    ark324L2saTableau.implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => 2 * dirk3Nu | 2 => 3 / 5 | _ => 1 := by rfl

@[simp, grind =] lemma ark324L2saTableau_explicit_nodes_apply (i : Fin 4) :
    ark324L2saTableau.explicit.nodes i = ark324L2saTableau.implicit.nodes i := by rfl

@[simp, grind =] lemma ark324L2saTableau_implicit_matrix_apply (i j : Fin 4) :
    ark324L2saTableau.implicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => dirk3Nu
      | 1, 1 => dirk3Nu
      | 2, 0 => -27 * dirk3Nu ^ 2 / 50 + 31 * dirk3Nu / 50 + 9 / 100
      | 2, 1 => 27 * dirk3Nu ^ 2 / 50 - 81 * dirk3Nu / 50 + 51 / 100
      | 2, 2 => dirk3Nu
      | 3, _ => ark324L2saTableau.implicit.weights j
      | _, _ => 0 := by rfl

@[simp, grind =] lemma ark324L2saTableau_explicit_matrix_apply (i j : Fin 4) :
    ark324L2saTableau.explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => 2 * dirk3Nu
      | 2, 0 => -27 * dirk3Nu ^ 2 / 50 + 81 * dirk3Nu / 50 - 21 / 100
      | 2, 1 => 27 * dirk3Nu ^ 2 / 50 - 81 * dirk3Nu / 50 + 81 / 100
      | 3, 0 => -136 * dirk3Nu ^ 2 / 121 + 1271 * dirk3Nu / 363 - 413 / 726
      | 3, 1 => 156 * dirk3Nu ^ 2 / 121 - 397 * dirk3Nu / 121 + 133 / 242
      | 3, 2 => -20 * dirk3Nu ^ 2 / 121 - 80 * dirk3Nu / 363 + 370 / 363
      | _, _ => 0 := by rfl

/-- `ark324L2saTableau` has shared nodes `c = ĉ`. -/
theorem ark324L2saTableau_hasSharedNodes : ark324L2saTableau.HasSharedNodes := by rfl

/-- `ark324L2saTableau` is node-consistent (both parts and shared nodes). -/
theorem ark324L2saTableau_isNodeConsistent : ark324L2saTableau.IsNodeConsistent := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ark324L2saTableau_hasSharedNodes⟩
  · fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  · fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

/-- `ark324L2saTableau` is DIRK--explicit. -/
theorem ark324L2saTableau_isDIRKExplicit : ark324L2saTableau.IsDIRKExplicit := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit component `ark324L2saTableau.implicit` is stiffly accurate. -/
theorem ark324L2saTableau_implicit_isStifflyAccurate :
    ark324L2saTableau.implicit.IsStifflyAccurate := by
  intro j
  fin_cases j <;> rfl

/-- Composite `IMEXButcherTableau.IsStifflyAccurate` fails for `ark324L2saTableau` because the
explicit tableau satisfies `a^E_{3,3} = 0 ≠ dirk3Nu = b^E_3`. -/
theorem not_ark324L2saTableau_isStifflyAccurate : ¬ ark324L2saTableau.IsStifflyAccurate := by
  intro h
  have h3 := h.2 3
  simp at h3
  exact dirk3Nu_ne_zero h3.symm

/-- `ark324L2saTableau` satisfies all classical and coupled 3rd-order IMEX Butcher conditions. -/
theorem ark324L2saTableau_isIMEXOrderThree : ark324L2saTableau.IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes ark324L2saTableau_hasSharedNodes]
  have hpoly := dirk3Nu_poly
  have hB1 : (∑ i : Fin 4, ark3Weights i) = 1 := by
    simp [Fin.sum_univ_four, ark3Weights]; ring
  have hB2 : (∑ i : Fin 4, ark3Weights i * ark3Nodes i) = 1 / 2 := by
    simp [Fin.sum_univ_four, ark3Weights, ark3Nodes]
    linear_combination (131 / 242 : ℝ) * hpoly
  have hB3 : (∑ i : Fin 4, ark3Weights i * ark3Nodes i ^ 2) = 1 / 3 := by
    simp [Fin.sum_univ_four, ark3Weights, ark3Nodes]
    linear_combination (131 / 121 * dirk3Nu + 130 / 363 : ℝ) * hpoly
  have hAI : (∑ i : Fin 4, ∑ j : Fin 4,
      ark3Weights i * ark3ImplicitMatrix i j * ark3Nodes j) = 1 / 6 := by
    simp only [Fin.sum_univ_four, ark3ImplicitMatrix, ark3Weights, ark3Nodes, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
    linear_combination (-39 / 121 * dirk3Nu ^ 2 + 200 / 121 * dirk3Nu + 1 / 6 : ℝ) * hpoly
  have hAE : (∑ i : Fin 4, ∑ j : Fin 4,
      ark3Weights i * ark3ExplicitMatrix i j * ark3Nodes j) = 1 / 6 := by
    simp only [Fin.sum_univ_four, ark3ExplicitMatrix, ark3Weights, ark3Nodes, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
    linear_combination (-39 / 121 * dirk3Nu ^ 2 + dirk3Nu + 1 / 6 : ℝ) * hpoly
  have hImp3 : ark324L2saTableau.implicit.IsOrderThree := ⟨⟨hB1, hB2⟩, hB3, hAI⟩
  have hExp3 : ark324L2saTableau.explicit.IsOrderThree := ⟨⟨hB1, hB2⟩, hB3, hAE⟩
  exact ⟨hImp3, hExp3, hAE, hAI⟩

/-- Determinant of the `ark324L2saTableau.implicit` stability pencil:
`det(I₄ - z A_I) = (1 - γ z)^3`. -/
theorem det_ark324L2saTableau_implicit_stabilityPencil (z : ℂ) :
    (ark324L2saTableau.implicit.stabilityPencil z).det = (1 - (dirk3Nu : ℂ) * z) ^ 3 := by
  rw [isDiagonallyImplicit_det_stabilityPencil ark324L2saTableau_isDIRKExplicit.1,
    Fin.prod_univ_four]
  simp only [Fin.isValue, ark324L2saTableau_implicit_matrix_apply,
    ark324L2saTableau_implicit_weights_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin4_val_three, Complex.ofReal_zero, mul_zero, sub_zero, one_mul]
  ring

/-- Explicit rational stability function of `ark324L2saTableau.implicit`:
`R(z) = (1 + (1 - 3γ) z + (3γ^2 - 3γ + 1/2) z^2) / (1 - γ z)^3` whenever `1 - γ z ≠ 0`. -/
theorem ark324L2saTableau_implicit_stabilityFunction {z : ℂ}
    (hz : 1 - (dirk3Nu : ℂ) * z ≠ 0) :
    ark324L2saTableau.implicit.stabilityFunction z =
      (1 + (1 - 3 * (dirk3Nu : ℂ)) * z +
        (3 * (dirk3Nu : ℂ) ^ 2 - 3 * (dirk3Nu : ℂ) + 1 / 2) * z ^ 2) /
          (1 - (dirk3Nu : ℂ) * z) ^ 3 := by
  let g : ℂ := dirk3Nu
  let d : ℂ := 1 - g * z
  have hd : d ≠ 0 := hz
  have hg : (dirk3Nu : ℂ) = g := rfl
  have hd_eq : 1 - z * g = d := by dsimp [d]; ring
  let w0 : ℂ := 1
  let w1 : ℂ := 1 + g * z
  let w2 : ℂ := 1 + (3 / 5 - 2 * g) * z + (g ^ 2 - 6 / 5 * g + 9 / 50) * z ^ 2
  let w3 : ℂ := 1 + (1 - 3 * g) * z + (3 * g ^ 2 - 3 * g + 1 / 2) * z ^ 2
  let x : Fin 4 → ℂ := ![w0, w1 / d, w2 / d ^ 2, w3 / d ^ 3]
  have hpoly : 6 * g ^ 3 - 18 * g ^ 2 + 9 * g - 1 = 0 := by
    simpa [g] using congrArg Complex.ofReal dirk3Nu_poly
  have hrow2 : w2 - z * ((-27 * g ^ 2 / 50 + 31 * g / 50 + 9 / 100) * d +
      (27 * g ^ 2 / 50 - 81 * g / 50 + 51 / 100) * w1) = d := by
    linear_combination (-(9 / 50 : ℂ) * z ^ 2) * hpoly
  have hrow3 : w3 - z * ((g ^ 2 / 6 + g / 6 + 1 / 12) * d ^ 2 +
      (393 * g ^ 2 / 242 - 1049 * g / 242 + 477 / 484) * w1 * d +
      (-650 * g ^ 2 / 363 + 1150 * g / 363 - 25 / 363) * w2) = d ^ 2 := by
    linear_combination ((131 / 242 * g - 3 / 242) * z ^ 3 - 131 / 242 * z ^ 2) * hpoly
  have hx : ark324L2saTableau.implicit.stabilityPencil z *ᵥ x = 1 := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x, w0]
    · simp only [Matrix.mulVec, dotProduct, Fin.mk_one, Fin.isValue,
        ButcherTableau.stabilityPencil_apply, ark324L2saTableau_implicit_matrix_apply,
        Fin.coe_ofNat_eq_mod, Nat.one_mod, neg_mul, ark324L2saTableau_implicit_weights_apply,
        one_div, Fin.sum_univ_four, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
        Nat.zero_mod, zero_sub, Matrix.cons_val_zero, mul_one, Matrix.one_apply_eq,
        Matrix.cons_val_one, Fin.reduceEq, Nat.reduceMod, Complex.ofReal_zero, mul_zero, sub_self,
        Matrix.cons_val, zero_mul, add_zero, Nat.mod_succ, Pi.one_apply, x, w0, w1]
      simp only [hg]; rw [hd_eq]; field_simp [hd]; ring
    · change (ark324L2saTableau.implicit.stabilityPencil z *ᵥ x) 2 = 1
      have hr : (ark324L2saTableau.implicit.stabilityPencil z *ᵥ x) 2 =
          (w2 - z * ((-27 * g ^ 2 / 50 + 31 * g / 50 + 9 / 100) * d +
            (27 * g ^ 2 / 50 - 81 * g / 50 + 51 / 100) * w1)) / d := by
        simp only [Matrix.mulVec, dotProduct, Fin.isValue, ButcherTableau.stabilityPencil_apply,
          ark324L2saTableau_implicit_matrix_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod, neg_mul,
          ark324L2saTableau_implicit_weights_apply, one_div, Fin.sum_univ_four, ne_eq,
          Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne, Nat.zero_mod, Complex.ofReal_add,
          Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_pow, zero_sub, Matrix.cons_val_zero, mul_one, Nat.one_mod,
          Complex.ofReal_sub, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.cons_val,
          Nat.mod_succ, Complex.ofReal_zero, mul_zero, sub_self, zero_mul, add_zero, x, w0, w1,
          w2]
        simp only [hg]; rw [hd_eq]; field_simp [hd]; ring
      rw [hr, hrow2, div_self hd]
    · change (ark324L2saTableau.implicit.stabilityPencil z *ᵥ x) 3 = 1
      have hr : (ark324L2saTableau.implicit.stabilityPencil z *ᵥ x) 3 =
          (w3 - z * ((g ^ 2 / 6 + g / 6 + 1 / 12) * d ^ 2 +
            (393 * g ^ 2 / 242 - 1049 * g / 242 + 477 / 484) * w1 * d +
            (-650 * g ^ 2 / 363 + 1150 * g / 363 - 25 / 363) * w2)) / d ^ 2 := by
        simp only [Matrix.mulVec, dotProduct, Fin.isValue, ButcherTableau.stabilityPencil_apply,
          ark324L2saTableau_implicit_matrix_apply, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
          ark324L2saTableau_implicit_weights_apply, one_div, neg_mul, Fin.sum_univ_four, ne_eq,
          Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne, Nat.zero_mod, Complex.ofReal_add,
          Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_inv,
          zero_sub, Matrix.cons_val_zero, mul_one, Nat.one_mod, Complex.ofReal_sub,
          Complex.ofReal_mul, Matrix.cons_val_one, Nat.reduceMod, Complex.ofReal_neg,
          Matrix.cons_val, Matrix.one_apply_eq, x, w0, w1, w2, w3]
        simp only [hg]; rw [hd_eq]; field_simp [hd]; ring
      rw [hr, hrow3, div_self (pow_ne_zero 2 hd)]
  have hsf := (stabilityFunction_of_mulVec_eq_one ark324L2saTableau_isDIRKExplicit.1
    (fun i ↦ by
      fin_cases i <;> simp <;> simpa [d, g, mul_comm] using hd) x hx).2
  have hx3 := congrFun hx 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hx3
  rw [hsf, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, ButcherTableau.complexWeights_apply,
    ark324L2saTableau_implicit_weights_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin4_val_three]
  have hxw : x 3 = w3 / d ^ 3 := rfl
  rw [← hxw]
  push_cast
  linear_combination -hx3

private lemma ark3_poly_diff (g u y : ℝ) (hpoly : 6 * g ^ 3 - 18 * g ^ 2 + 9 * g - 1 = 0) :
    ((1 + g * u) ^ 2 + (g * y) ^ 2) ^ 3 -
        ((1 - (1 - 3 * g) * u + (3 * g ^ 2 - 3 * g + 1 / 2) * (u ^ 2 - y ^ 2)) ^ 2 +
          ((1 - 3 * g) * y - 2 * (3 * g ^ 2 - 3 * g + 1 / 2) * u * y) ^ 2) =
      (175 * g ^ 2 / 4 - 26 * g + 109 / 36) * (u ^ 2 + y ^ 2) ^ 3 +
        (109 * g ^ 2 - 129 * g / 2 + 15 / 2) * u * (u ^ 2 + y ^ 2) ^ 2 +
        (-3 * g ^ 2 + 2 * g - 1 / 4) * (y ^ 2) ^ 2 + 2 * u + 6 * g ^ 2 * u * y ^ 2 +
        (12 * g - 2) * u ^ 2 + (84 * g ^ 2 - 48 * g + 11 / 2) * u ^ 2 * y ^ 2 +
        (30 * g ^ 2 - 12 * g + 4 / 3) * u ^ 3 + (87 * g ^ 2 - 50 * g + 23 / 4) * u ^ 4 := by
  linear_combination
    ((g ^ 3 / 6 + g ^ 2 / 2 + 5 * g / 4 + 109 / 36) * (u ^ 2 + y ^ 2) ^ 3 +
      (g ^ 2 + 3 * g + 15 / 2) * u * (u ^ 2 + y ^ 2) ^ 2 + (g + 6) * u ^ 4 +
      (1 / 3 : ℝ) * u ^ 3 + 6 * u ^ 2 * y ^ 2 - g * y ^ 4 - u * y ^ 2) * hpoly

/-- `ark324L2saTableau.implicit` is $A$-stable (`O3esImex`). -/
theorem ark324L2saTableau_implicit_isAStable : ark324L2saTableau.implicit.IsAStable := by
  intro z hz
  have hg_pos : 0 < dirk3Nu := lt_trans (by norm_num) dirk3Nu_gt
  have hlin : 1 - (dirk3Nu : ℂ) * z ≠ 0 := by
    intro h0
    have hre : 1 - dirk3Nu * z.re = 0 := by
      simpa [Complex.mul_re] using congrArg Complex.re h0
    nlinarith
  have hdet : (ark324L2saTableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [det_ark324L2saTableau_implicit_stabilityPencil]
    exact pow_ne_zero 3 hlin
  refine ⟨hdet, ?_⟩
  rw [ark324L2saTableau_implicit_stabilityFunction hlin]
  refine complex_norm_sq_div_le_one (pow_ne_zero 3 hlin) ?_
  let g : ℝ := dirk3Nu
  let u : ℝ := -z.re
  have hu : 0 ≤ u := neg_nonneg.mpr hz
  have hc02 : 0 < -3 * g ^ 2 + 2 * g - 1 / 4 := by nlinarith [dirk3Nu_gt, dirk3Nu_lt]
  have hc03 : 0 < 175 * g ^ 2 / 4 - 26 * g + 109 / 36 := by nlinarith [dirk3Nu_gt, dirk3Nu_lt]
  have hc12 : 0 < 109 * g ^ 2 - 129 * g / 2 + 15 / 2 := by nlinarith [dirk3Nu_gt, dirk3Nu_lt]
  have hc20 : 0 < 12 * g - 2 := by nlinarith [dirk3Nu_gt]
  have hc21 : 0 < 84 * g ^ 2 - 48 * g + 11 / 2 := by nlinarith [dirk3Nu_gt, dirk3Nu_lt]
  have hc30 : 0 < 30 * g ^ 2 - 12 * g + 4 / 3 := by nlinarith [dirk3Nu_gt, dirk3Nu_lt]
  have hc40 : 0 < 87 * g ^ 2 - 50 * g + 23 / 4 := by nlinarith [dirk3Nu_gt, dirk3Nu_lt]
  have h1 : Complex.normSq ((1 - (dirk3Nu : ℂ) * z) ^ 3) =
      ((1 + g * u) ^ 2 + (g * z.im) ^ 2) ^ 3 := by
    rw [map_pow Complex.normSq _ 3]
    simp [Complex.normSq_apply, g, u]
    ring
  have h2 : Complex.normSq (1 + (1 - 3 * (dirk3Nu : ℂ)) * z +
      (3 * (dirk3Nu : ℂ) ^ 2 - 3 * (dirk3Nu : ℂ) + 1 / 2) * z ^ 2) =
      (1 - (1 - 3 * g) * u + (3 * g ^ 2 - 3 * g + 1 / 2) * (u ^ 2 - z.im ^ 2)) ^ 2 +
        ((1 - 3 * g) * z.im - 2 * (3 * g ^ 2 - 3 * g + 1 / 2) * u * z.im) ^ 2 := by
    simp [Complex.normSq_apply, g, u, pow_two]
    ring
  have hnonneg :
      0 ≤ Complex.normSq ((1 - (dirk3Nu : ℂ) * z) ^ 3) -
        Complex.normSq (1 + (1 - 3 * (dirk3Nu : ℂ)) * z +
          (3 * (dirk3Nu : ℂ) ^ 2 - 3 * (dirk3Nu : ℂ) + 1 / 2) * z ^ 2) := by
    rw [h1, h2, ark3_poly_diff g u z.im dirk3Nu_poly]
    positivity
  linarith

/-- `ark324L2saTableau.implicit` is $L$-stable (`O3esImex`). -/
theorem ark324L2saTableau_implicit_isLStable : ark324L2saTableau.implicit.IsLStable := by
  refine ⟨ark324L2saTableau_implicit_isAStable, ?_⟩
  let g : ℂ := dirk3Nu
  let P : ℂ → ℂ := fun w ↦
    w ^ 3 + (1 - 3 * g) * w ^ 2 + (3 * g ^ 2 - 3 * g + 1 / 2) * w
  refine tendsto_inv_cobounded_poly_div (n := 3) dirk3Nu dirk3Nu_ne_zero (P := P) ?_ ?_
  · intro z hz0 hzg
    rw [ark324L2saTableau_implicit_stabilityFunction hzg]
    have hfac : (z⁻¹ - g) ^ 3 * z ^ 3 = (1 - g * z) ^ 3 := by
      rw [← mul_pow]; congr 1; field_simp [hz0]
    have hnum : P z⁻¹ * z ^ 3 = 1 + (1 - 3 * g) * z + (3 * g ^ 2 - 3 * g + 1 / 2) * z ^ 2 := by
      simp only [P]; field_simp [hz0]
    rw [← hnum, ← hfac, mul_div_mul_right _ _ (pow_ne_zero 3 hz0)]
  · have hcont : Continuous P :=
      ((continuous_pow 3).add ((continuous_const.mul (continuous_pow 2)))).add
        (continuous_const.mul continuous_id)
    simpa [P] using hcont.tendsto 0

end ARK324L2SA

/-! ### 4th-Order L-Stable IMEX: Kennedy--Carpenter `ARK4(3)6L[2]SA` (`O4esImex`) -/

section ARK436L2SA

private lemma fin6_val_three : (3 : Fin 6).1 = 3 := rfl
private lemma fin6_val_four : (4 : Fin 6).1 = 4 := rfl
private lemma fin6_val_five : (5 : Fin 6).1 = 5 := rfl

private noncomputable def ark4Weights (i : Fin 6) : ℝ :=
  match i.1 with
  | 0 => 82889 / 524892
  | 1 => 0
  | 2 => 15625 / 83664
  | 3 => 69875 / 102672
  | 4 => -2260 / 8211
  | _ => 1 / 4

private noncomputable def ark4Nodes (i : Fin 6) : ℝ :=
  match i.1 with
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 83 / 250
  | 3 => 31 / 50
  | 4 => 17 / 20
  | _ => 1

private noncomputable def ark4ImplicitMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 4
    | 1, 1 => 1 / 4
    | 2, 0 => 8611 / 62500
    | 2, 1 => -1743 / 31250
    | 2, 2 => 1 / 4
    | 3, 0 => 5012029 / 34652500
    | 3, 1 => -654441 / 2922500
    | 3, 2 => 174375 / 388108
    | 3, 3 => 1 / 4
    | 4, 0 => 15267082809 / 155376265600
    | 4, 1 => -71443401 / 120774400
    | 4, 2 => 730878875 / 902184768
    | 4, 3 => 2285395 / 8070912
    | 4, 4 => 1 / 4
    | 5, _ => ark4Weights j
    | _, _ => 0

private noncomputable def ark4ExplicitMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 0 => 13861 / 62500
    | 2, 1 => 6889 / 62500
    | 3, 0 => 20183573 / 115992500
    | 3, 1 => 2569683 / 9782500
    | 3, 2 => 119071 / 649558
    | 4, 0 => -549287 / 5604800
    | 4, 1 => 2047667 / 1084800
    | 4, 3 => -1263899 / 1345152
    | 5, 0 => -226 / 1955
    | 5, 1 => 1031 / 805
    | 5, 4 => -452 / 2737
    | _, _ => 0

/-- The 6-stage, 4th-order L-stable Kennedy--Carpenter (`[kennedy2003additive]`) IMEX-RK tableau
`ARK4(3)6L[2]SA` with exact rational coefficients and implicit diagonal `γ = 1/4`. -/
noncomputable def ark436L2saTableau : IMEXButcherTableau 6 where
  implicit := ⟨ark4ImplicitMatrix, ark4Weights, ark4Nodes⟩
  explicit := ⟨ark4ExplicitMatrix, ark4Weights, ark4Nodes⟩

@[simp, grind =] lemma ark436L2saTableau_implicit_weights_apply (i : Fin 6) :
    ark436L2saTableau.implicit.weights i =
      match i.1 with
      | 0 => 82889 / 524892
      | 1 => 0
      | 2 => 15625 / 83664
      | 3 => 69875 / 102672
      | 4 => -2260 / 8211
      | _ => 1 / 4 := by rfl

@[simp, grind =] lemma ark436L2saTableau_explicit_weights_apply (i : Fin 6) :
    ark436L2saTableau.explicit.weights i = ark436L2saTableau.implicit.weights i := by rfl

@[simp, grind =] lemma ark436L2saTableau_implicit_nodes_apply (i : Fin 6) :
    ark436L2saTableau.implicit.nodes i =
      match i.1 with
      | 0 => 0
      | 1 => 1 / 2
      | 2 => 83 / 250
      | 3 => 31 / 50
      | 4 => 17 / 20
      | _ => 1 := by rfl

@[simp, grind =] lemma ark436L2saTableau_explicit_nodes_apply (i : Fin 6) :
    ark436L2saTableau.explicit.nodes i = ark436L2saTableau.implicit.nodes i := by rfl

@[simp, grind =] lemma ark436L2saTableau_implicit_matrix_apply (i j : Fin 6) :
    ark436L2saTableau.implicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => 1 / 4
      | 1, 1 => 1 / 4
      | 2, 0 => 8611 / 62500
      | 2, 1 => -1743 / 31250
      | 2, 2 => 1 / 4
      | 3, 0 => 5012029 / 34652500
      | 3, 1 => -654441 / 2922500
      | 3, 2 => 174375 / 388108
      | 3, 3 => 1 / 4
      | 4, 0 => 15267082809 / 155376265600
      | 4, 1 => -71443401 / 120774400
      | 4, 2 => 730878875 / 902184768
      | 4, 3 => 2285395 / 8070912
      | 4, 4 => 1 / 4
      | 5, _ => ark436L2saTableau.implicit.weights j
      | _, _ => 0 := by rfl

@[simp, grind =] lemma ark436L2saTableau_explicit_matrix_apply (i j : Fin 6) :
    ark436L2saTableau.explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => 1 / 2
      | 2, 0 => 13861 / 62500
      | 2, 1 => 6889 / 62500
      | 3, 0 => 20183573 / 115992500
      | 3, 1 => 2569683 / 9782500
      | 3, 2 => 119071 / 649558
      | 4, 0 => -549287 / 5604800
      | 4, 1 => 2047667 / 1084800
      | 4, 3 => -1263899 / 1345152
      | 5, 0 => -226 / 1955
      | 5, 1 => 1031 / 805
      | 5, 4 => -452 / 2737
      | _, _ => 0 := by rfl

/-- `ark436L2saTableau` has shared nodes `c = ĉ`. -/
theorem ark436L2saTableau_hasSharedNodes : ark436L2saTableau.HasSharedNodes := by rfl

/-- `ark436L2saTableau` is node-consistent (both parts and shared nodes). -/
theorem ark436L2saTableau_isNodeConsistent : ark436L2saTableau.IsNodeConsistent := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ark436L2saTableau_hasSharedNodes⟩
  · fin_cases i <;>
      norm_num [Fin.sum_univ_six, fin6_val_three, fin6_val_four, fin6_val_five]
  · fin_cases i <;>
      norm_num [Fin.sum_univ_six, fin6_val_three, fin6_val_four, fin6_val_five]

/-- `ark436L2saTableau` is DIRK--explicit. -/
theorem ark436L2saTableau_isDIRKExplicit : ark436L2saTableau.IsDIRKExplicit := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit component `ark436L2saTableau.implicit` is stiffly accurate. -/
theorem ark436L2saTableau_implicit_isStifflyAccurate :
    ark436L2saTableau.implicit.IsStifflyAccurate := by
  intro j
  fin_cases j <;> rfl

/-- Composite `IMEXButcherTableau.IsStifflyAccurate` fails for `ark436L2saTableau` because the
explicit tableau satisfies `a^E_{5,5} = 0 ≠ 1/4 = b^E_5`. -/
theorem not_ark436L2saTableau_isStifflyAccurate : ¬ ark436L2saTableau.IsStifflyAccurate := by
  intro h
  have h5 := h.2 5
  norm_num [fin6_val_five] at h5

private lemma ark4_imp_mulVec_nodes (i : Fin 6) :
    (∑ j : Fin 6, ark4ImplicitMatrix i j * ark4Nodes j) =
      match i.1 with
      | 0 => 0
      | 1 => 1 / 8
      | 2 => 6889 / 125000
      | 3 => 961 / 5000
      | 4 => 289 / 800
      | _ => 1 / 2 := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_six, ark4ImplicitMatrix, ark4Weights, ark4Nodes,
      fin6_val_three, fin6_val_four, fin6_val_five]

private lemma ark4_exp_mulVec_nodes (i : Fin 6) :
    (∑ j : Fin 6, ark4ExplicitMatrix i j * ark4Nodes j) =
      match i.1 with
      | 0 => 0
      | 1 => 0
      | 2 => 6889 / 125000
      | 3 => 961 / 5000
      | 4 => 289 / 800
      | _ => 1 / 2 := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_six, ark4ExplicitMatrix, ark4Nodes,
      fin6_val_three, fin6_val_four, fin6_val_five]

private lemma ark4_weights_vecMul_imp (j : Fin 6) :
    (∑ i : Fin 6, ark4Weights i * ark4ImplicitMatrix i j) =
      match j.1 with
      | 0 => 286801 / 2099568
      | 1 => 0
      | 2 => 176875 / 1003968
      | 3 => 323225 / 1232064
      | 4 => -1130 / 8211
      | _ => 1 / 16 := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_six, ark4ImplicitMatrix, ark4Weights,
      fin6_val_three, fin6_val_four, fin6_val_five]

private lemma ark4_weights_vecMul_exp (j : Fin 6) :
    (∑ i : Fin 6, ark4Weights i * ark4ExplicitMatrix i j) =
      match j.1 with
      | 0 => 82889 / 524892
      | 1 => 0
      | 2 => 20875 / 167328
      | 3 => 53105 / 205344
      | 4 => -113 / 2737
      | _ => 0 := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_six, ark4ExplicitMatrix, ark4Weights,
      fin6_val_three, fin6_val_four, fin6_val_five]

private lemma ark4_triple_sum (A B : Matrix (Fin 6) (Fin 6) ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, ark4Weights i * A i j * B j k * ark4Nodes k) =
      ∑ j : Fin 6, (∑ i : Fin 6, ark4Weights i * A i j) * (∑ k : Fin 6, B j k * ark4Nodes k) := by
  calc
    (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, ark4Weights i * A i j * B j k * ark4Nodes k)
        = ∑ j : Fin 6, ∑ i : Fin 6,
            (ark4Weights i * A i j) * (∑ k : Fin 6, B j k * ark4Nodes k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin 6, (∑ i : Fin 6, ark4Weights i * A i j) *
          (∑ k : Fin 6, B j k * ark4Nodes k) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]

/-- `ark436L2saTableau` satisfies all classical and 52 coupled 4th-order IMEX Butcher
conditions (`O4esImex`). -/
theorem ark436L2saTableau_isIMEXOrderFour : IsIMEXOrderFour ark436L2saTableau := by
  rw [isIMEXOrderFour_iff_of_hasSharedNodes_eq_weights ark436L2saTableau_hasSharedNodes rfl,
    IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes ark436L2saTableau_hasSharedNodes]
  have hB1 : (∑ i : Fin 6, ark4Weights i) = 1 := by
    norm_num [Fin.sum_univ_six, ark4Weights, fin6_val_three, fin6_val_four, fin6_val_five]
  have hB2 : (∑ i : Fin 6, ark4Weights i * ark4Nodes i) = 1 / 2 := by
    norm_num [Fin.sum_univ_six, ark4Weights, ark4Nodes, fin6_val_three, fin6_val_four,
      fin6_val_five]
  have hB3 : (∑ i : Fin 6, ark4Weights i * ark4Nodes i ^ 2) = 1 / 3 := by
    norm_num [Fin.sum_univ_six, ark4Weights, ark4Nodes, fin6_val_three, fin6_val_four,
      fin6_val_five]
  have hB4 : (∑ i : Fin 6, ark4Weights i * ark4Nodes i ^ 3) = 1 / 4 := by
    norm_num [Fin.sum_univ_six, ark4Weights, ark4Nodes, fin6_val_three, fin6_val_four,
      fin6_val_five]
  have hAI2 : (∑ i : Fin 6, ∑ j : Fin 6, ark4Weights i * ark4ImplicitMatrix i j * ark4Nodes j) =
      1 / 6 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ark4_imp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, ark4Weights, fin6_val_three, fin6_val_four, fin6_val_five]
  have hAE2 : (∑ i : Fin 6, ∑ j : Fin 6, ark4Weights i * ark4ExplicitMatrix i j * ark4Nodes j) =
      1 / 6 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ark4_exp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, ark4Weights, fin6_val_three, fin6_val_four, fin6_val_five]
  have hAI3 : (∑ i : Fin 6, ∑ j : Fin 6,
      ark4Weights i * ark4Nodes i * ark4ImplicitMatrix i j * ark4Nodes j) = 1 / 8 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ark4_imp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, ark4Weights, ark4Nodes, fin6_val_three, fin6_val_four,
      fin6_val_five]
  have hAE3 : (∑ i : Fin 6, ∑ j : Fin 6,
      ark4Weights i * ark4Nodes i * ark4ExplicitMatrix i j * ark4Nodes j) = 1 / 8 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ark4_exp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, ark4Weights, ark4Nodes, fin6_val_three, fin6_val_four,
      fin6_val_five]
  have hAI4 : (∑ i : Fin 6, ∑ j : Fin 6,
      ark4Weights i * ark4ImplicitMatrix i j * ark4Nodes j ^ 2) = 1 / 12 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ark4_weights_vecMul_imp]
    norm_num [Fin.sum_univ_six, ark4Nodes, fin6_val_three, fin6_val_four, fin6_val_five]
  have hAE4 : (∑ i : Fin 6, ∑ j : Fin 6,
      ark4Weights i * ark4ExplicitMatrix i j * ark4Nodes j ^ 2) = 1 / 12 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ark4_weights_vecMul_exp]
    norm_num [Fin.sum_univ_six, ark4Nodes, fin6_val_three, fin6_val_four, fin6_val_five]
  have hII : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      ark4Weights i * ark4ImplicitMatrix i j * ark4ImplicitMatrix j k * ark4Nodes k) = 1 / 24 := by
    rw [ark4_triple_sum]
    simp only [ark4_weights_vecMul_imp, ark4_imp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, fin6_val_three, fin6_val_four, fin6_val_five]
  have hEE : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      ark4Weights i * ark4ExplicitMatrix i j * ark4ExplicitMatrix j k * ark4Nodes k) = 1 / 24 := by
    rw [ark4_triple_sum]
    simp only [ark4_weights_vecMul_exp, ark4_exp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, fin6_val_three, fin6_val_four, fin6_val_five]
  have hIE : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      ark4Weights i * ark4ImplicitMatrix i j * ark4ExplicitMatrix j k * ark4Nodes k) = 1 / 24 := by
    rw [ark4_triple_sum]
    simp only [ark4_weights_vecMul_imp, ark4_exp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, fin6_val_three, fin6_val_four, fin6_val_five]
  have hEI : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      ark4Weights i * ark4ExplicitMatrix i j * ark4ImplicitMatrix j k * ark4Nodes k) = 1 / 24 := by
    rw [ark4_triple_sum]
    simp only [ark4_weights_vecMul_exp, ark4_imp_mulVec_nodes]
    norm_num [Fin.sum_univ_six, fin6_val_three, fin6_val_four, fin6_val_five]
  exact ⟨⟨⟨⟨hB1, hB2⟩, hB3, hAI2⟩, ⟨⟨hB1, hB2⟩, hB3, hAE2⟩, hAE2, hAI2⟩,
    ⟨⟨⟨⟨hB1, hB2⟩, hB3, hAI2⟩, hB4, hAI3, hAI4, hII⟩,
      ⟨⟨⟨hB1, hB2⟩, hB3, hAE2⟩, hB4, hAE3, hAE4, hEE⟩, hIE, hEI⟩⟩

/-- Determinant of the `ark436L2saTableau.implicit` stability pencil:
`det(I₆ - z A_I) = (1 - z/4)^5`. -/
theorem det_ark436L2saTableau_implicit_stabilityPencil (z : ℂ) :
    (ark436L2saTableau.implicit.stabilityPencil z).det = (1 - (1 / 4 : ℂ) * z) ^ 5 := by
  rw [isDiagonallyImplicit_det_stabilityPencil ark436L2saTableau_isDIRKExplicit.1,
    Fin.prod_univ_six]
  simp only [Fin.isValue, ark436L2saTableau_implicit_matrix_apply,
    ark436L2saTableau_implicit_weights_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin6_val_three, fin6_val_four, fin6_val_five, Complex.ofReal_zero, mul_zero, sub_zero,
    one_mul]
  push_cast
  ring

/-- Explicit rational stability function of `ark436L2saTableau.implicit`:
`R(z) = (1 - z/4 - z^2/8 + z^3/96 + 7 z^4/768) / (1 - z/4)^5` whenever `1 - z/4 ≠ 0`. -/
theorem ark436L2saTableau_implicit_stabilityFunction {z : ℂ} (hz : 1 - (1 / 4 : ℂ) * z ≠ 0) :
    ark436L2saTableau.implicit.stabilityFunction z =
      (1 - z / 4 - z ^ 2 / 8 + z ^ 3 / 96 + 7 * z ^ 4 / 768) /
        (1 - (1 / 4 : ℂ) * z) ^ 5 := by
  let d : ℂ := 1 - (1 / 4 : ℂ) * z
  have hd : d ≠ 0 := hz
  have hd_eq : (1 : ℂ) - z * 4⁻¹ = d := by dsimp [d]; ring
  let p0 : ℂ := 1
  let p1 : ℂ := 1 + z / 4
  let p2 : ℂ := 1 - 21 * z / 125 - 12097 * z ^ 2 / 250000
  let p3 : ℂ := 1 - 13 * z / 100 - 853 * z ^ 2 / 10000 + 8651 * z ^ 3 / 6680000
  let p4 : ℂ := 1 - 3 * z / 20 - 91 * z ^ 2 / 800 + 5044051 * z ^ 3 / 483097600 -
    295377 * z ^ 4 / 483097600
  let p5 : ℂ := 1 - z / 4 - z ^ 2 / 8 + z ^ 3 / 96 + 7 * z ^ 4 / 768
  let x : Fin 6 → ℂ := ![p0, p1 / d, p2 / d ^ 2, p3 / d ^ 3, p4 / d ^ 4, p5 / d ^ 5]
  have hx : ark436L2saTableau.implicit.stabilityPencil z *ᵥ x = 1 := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, x, p0]
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fin.isValue, ButcherTableau.stabilityPencil_apply,
        ark436L2saTableau_implicit_matrix_apply, Fin.coe_ofNat_eq_mod, Nat.one_mod, one_div,
        ark436L2saTableau_implicit_weights_apply, Fin.sum_univ_six, Matrix.one_apply, Fin.ext_iff,
        Nat.reduceEqDiff, ite_true, ite_false, Nat.zero_mod, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_div,
        zero_sub, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Nat.reduceMod,
        Complex.ofReal_zero, mul_zero, sub_self, Matrix.cons_val, zero_mul, add_zero,
        Nat.mod_succ, Pi.one_apply, x, p0, p1, p2, p3, p4, p5]
      rw [hd_eq]
      field_simp [hd]
      ring
  have hsf := (stabilityFunction_of_mulVec_eq_one ark436L2saTableau_isDIRKExplicit.1
    (fun i ↦ by fin_cases i <;> simp <;> simpa [d, mul_comm] using hd) x hx).2
  have hx5 := congrFun hx 5
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hx5
  rw [hsf, dotProduct, Fin.sum_univ_six]
  simp only [Fin.isValue, ButcherTableau.complexWeights_apply,
    ark436L2saTableau_implicit_weights_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin6_val_three, fin6_val_four, fin6_val_five]
  have hxw : x 5 = p5 / d ^ 5 := rfl
  rw [← hxw]
  push_cast
  linear_combination -hx5

/-- `ark436L2saTableau.implicit` is $A$-stable (`O4esImex`). -/
theorem ark436L2saTableau_implicit_isAStable : ark436L2saTableau.implicit.IsAStable := by
  intro z hz
  have hlin : 1 - (1 / 4 : ℂ) * z ≠ 0 := by
    intro h0
    have hre : 1 - (1 / 4 : ℝ) * z.re = 0 := by
      simpa [Complex.mul_re] using congrArg Complex.re h0
    linarith
  have hdet : (ark436L2saTableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [det_ark436L2saTableau_implicit_stabilityPencil]
    exact pow_ne_zero 5 hlin
  refine ⟨hdet, ?_⟩
  rw [ark436L2saTableau_implicit_stabilityFunction hlin]
  refine complex_norm_sq_div_le_one (pow_ne_zero 5 hlin) ?_
  let u : ℝ := -z.re
  let v : ℝ := z.im ^ 2
  have hu : 0 ≤ u := neg_nonneg.mpr hz
  have hv : 0 ≤ v := sq_nonneg z.im
  have hdiff :
      Complex.normSq ((1 - (1 / 4 : ℂ) * z) ^ 5) -
          Complex.normSq (1 - z / 4 - z ^ 2 / 8 + z ^ 3 / 96 + 7 * z ^ 4 / 768) =
        (v ^ 3 / 9437184) * ((3 * v - 32 / 3) ^ 2 + 3584 / 9) +
          2 * u + (5 / 8) * u * v + (107 / 1536) * u * v ^ 2 + (97 / 36864) * u * v ^ 3 +
          (5 / 131072) * u * v ^ 4 + 3 * u ^ 2 + (5 / 8) * u ^ 2 * v +
          (209 / 6144) * u ^ 2 * v ^ 2 + (43 / 73728) * u ^ 2 * v ^ 3 +
          (5 / 1048576) * u ^ 2 * v ^ 4 + (47 / 24) * u ^ 3 + (71 / 256) * u ^ 3 * v +
          (157 / 12288) * u ^ 3 * v ^ 2 + (5 / 32768) * u ^ 3 * v ^ 3 + (19 / 24) * u ^ 4 +
          (179 / 2048) * u ^ 4 * v + (11 / 6144) * u ^ 4 * v ^ 2 +
          (5 / 524288) * u ^ 4 * v ^ 3 + (367 / 1536) * u ^ 5 + (217 / 12288) * u ^ 5 * v +
          (15 / 65536) * u ^ 5 * v ^ 2 + (985 / 18432) * u ^ 6 +
          (133 / 73728) * u ^ 6 * v + (5 / 524288) * u ^ 6 * v ^ 2 +
          (277 / 36864) * u ^ 7 + (5 / 32768) * u ^ 7 * v + (89 / 147456) * u ^ 8 +
          (5 / 1048576) * u ^ 8 * v + (5 / 131072) * u ^ 9 + (1 / 1048576) * u ^ 10 := by
    rw [map_pow Complex.normSq _ 5]
    rw [show z ^ 2 = z * z by ring, show z ^ 3 = z * z * z by ring,
      show z ^ 4 = z * z * z * z by ring]
    dsimp only [u, v]
    simp [Complex.normSq_apply]
    ring
  have hnonneg :
      0 ≤ Complex.normSq ((1 - (1 / 4 : ℂ) * z) ^ 5) -
        Complex.normSq (1 - z / 4 - z ^ 2 / 8 + z ^ 3 / 96 + 7 * z ^ 4 / 768) := by
    rw [hdiff]
    positivity
  linarith

/-- `ark436L2saTableau.implicit` is $L$-stable (`O4esImex`). -/
theorem ark436L2saTableau_implicit_isLStable : ark436L2saTableau.implicit.IsLStable := by
  refine ⟨ark436L2saTableau_implicit_isAStable, ?_⟩
  let P : ℂ → ℂ := fun w ↦
    w ^ 5 - w ^ 4 / 4 - w ^ 3 / 8 + w ^ 2 / 96 + 7 * w / 768
  refine tendsto_inv_cobounded_poly_div (n := 5) (1 / 4) (by norm_num) (P := P) ?_ ?_
  · intro z hz0 hzg
    rw [ark436L2saTableau_implicit_stabilityFunction (by push_cast at hzg; exact hzg)]
    have hfac : (z⁻¹ - ((1 / 4 : ℝ) : ℂ)) ^ 5 * z ^ 5 = (1 - (1 / 4 : ℂ) * z) ^ 5 := by
      rw [← mul_pow]; congr 1; push_cast; field_simp [hz0]
    have hnum : P z⁻¹ * z ^ 5 = 1 - z / 4 - z ^ 2 / 8 + z ^ 3 / 96 + 7 * z ^ 4 / 768 := by
      simp only [P]; field_simp [hz0]
    rw [← hnum, ← hfac, mul_div_mul_right _ _ (pow_ne_zero 5 hz0)]
  · have hcont : Continuous P :=
      ((((continuous_pow 5).sub ((continuous_pow 4).div_const 4)).sub
        ((continuous_pow 3).div_const 8)).add ((continuous_pow 2).div_const 96)).add
        ((continuous_const.mul continuous_id).div_const 768)
    simpa [P] using hcont.tendsto 0

end ARK436L2SA

end Papers.arxiv_2602_20757

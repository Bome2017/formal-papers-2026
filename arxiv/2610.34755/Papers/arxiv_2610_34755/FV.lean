module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.FVCore

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Complete GC-FV Scheme, Companion Law, and Path Defects

This module formalizes Section 3.3.1, Remark 3.2, and Appendices B.2–B.3 of `arXiv:2610.34755` in
Lean under standard Lean axioms:
* the nondissipative GC-FV volume pairs `gcVolumePairMinus`, `gcVolumePairPlus` and complete
  stabilized face fluctuations `gcfvFluctMinus`, `gcfvFluctPlus` with exchange and orientation
  identities (`lem_app_GC_exchange_orientation`);
* the semidiscrete GC-FV update `gcfvCellRHS` and Theorem `thm_GC_FV` deriving the exact
  conservative central–LF density balance and conservative momentum/total-energy balances on closed
  polyhedral cells;
* the volume and dissipative path-sum defects `volumePathDefect`, `lfPathDefect`, their
  `O(τ^3)` / `O(|\ell_f| τ^2)` smooth-state cancellation bounds (`app_GC_path_estimates`), and
  Remark 3.2 (`rem_G_path_regularity`) on the equal-state degeneracy of direct zero-sum
  projection and the rank-1 Gram singularity / infeasibility of simultaneous path-sum and
  endpoint density-flux constraints along `A_R = c A_L`.

## Main declarations

* `Papers.arxiv_2610_34755.gcVolumePairMinus`, `Papers.arxiv_2610_34755.gcVolumePairPlus`,
  `Papers.arxiv_2610_34755.gcfvFluctMinus`, `Papers.arxiv_2610_34755.gcfvFluctPlus`:
  nondissipative volume and complete dissipative GC-FV fluctuations.
* `Papers.arxiv_2610_34755.lem_app_GC_exchange_orientation`: fixed-normal exchange symmetry and
  simultaneous exchange-orientation invariance.
* `Papers.arxiv_2610_34755.gcfvCellRHS`, `Papers.arxiv_2610_34755.thm_GC_FV`: semidiscrete
  GC-FV cell balance and induced conservative central–LF density law.
* `Papers.arxiv_2610_34755.pathDefects_eq`, `Papers.arxiv_2610_34755.app_GC_path_estimates`,
  `Papers.arxiv_2610_34755.rem_G_path_regularity`: exact path-sum defect identities, smooth-state
  cubic/quadratic asymptotic estimates, and path-sum consistency vs. algebraic regularity.

## Source correspondence

* Remark 3.2: `rem_G_path_regularity`.
* Section 3.3.1 (`\label{sec:complete-FV}`, `\label{eq:G-volume-pair}`–`\label{thm:GC-FV}`,
  `\label{eq:G-volume-path-defect}`–`\label{eq:PLF-path-defect}`): `centralYFlux`,
  `gcVolumePairMinus`, `gcVolumePairPlus`, `gcfvFluctMinus`, `gcfvFluctPlus`, `gcfvYFlux`,
  `gcfvDensityFlux`, `gcfvCellRHS`, `IsClosedCellGeometry`, `thm_GC_FV`, `volumePathDefect`,
  `lfPathDefect`, `pathDefects_eq`.
* Appendix B.2–B.3 (`\label{app:GC-exchange-identities}`, Lemma
  `\label{lem:app-GC-exchange-orientation}`):
  `lem_app_GC_exchange_orientation`, `app_GC_path_estimates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix

/-! ### 1. Complete GC-FV Scheme, Exchange/Orientation, and Companion Law -/

section CompleteGCFV

/-- Nondissipative conservative flux `F_Y^0 = \frac{1}{2}(f_Y(U_L; n) + f_Y(U_R; n))` for
`Y = (m, \mathcal{E})^T`. -/
noncomputable def centralYFlux (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : ConsBlock :=
  (1 / 2 : ℝ) • (C.physFluxY UL n + C.physFluxY UR n)

/-- Definitional equation for `centralYFlux`. -/
theorem centralYFlux_def (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralYFlux C UL UR n = (1 / 2 : ℝ) • (C.physFluxY UL n + C.physFluxY UR n) := rfl

theorem centralYFlux_swap (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralYFlux C UR UL n = centralYFlux C UL UR n := by
  simp only [centralYFlux]
  rw [add_comm]

@[simp]
theorem centralYFlux_neg_normal (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralYFlux C UL UR (-n) = -centralYFlux C UL UR n := by
  simp only [centralYFlux, GPRClosure.physFluxY_neg_normal]
  ext <;> simp <;> ring

/-- Nondissipative GC-FV volume pair `\mathcal{K}^{-,G}`: conservative flux difference
`F_Y^0 - f_Y(U_L; n)`, companion distortion fluctuation `\mathcal{H}_A^{-,G}`, and
straight-path thermal-impulse fluctuation `\mathcal{H}_{J,0}^-`. -/
noncomputable def gcVolumePairMinus (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : ReducedGPRState :=
  { Y := centralYFlux C UL UR n - C.physFluxY UL n
    A := gcFluctAMinus C.ρ₀ UL UR n
    J := baselineFluctJMinus C UL UR n }

/-- Definitional equation for `gcVolumePairMinus`. -/
theorem gcVolumePairMinus_def (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcVolumePairMinus C UL UR n =
      { Y := centralYFlux C UL UR n - C.physFluxY UL n
        A := gcFluctAMinus C.ρ₀ UL UR n
        J := baselineFluctJMinus C UL UR n } := rfl

/-- Right-side nondissipative GC-FV volume fluctuation `\mathcal{K}^{+,G}`. -/
noncomputable def gcVolumePairPlus (C : GPRClosure) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : ReducedGPRState :=
  { Y := C.physFluxY UR n - centralYFlux C UL UR n
    A := gcFluctAPlus C.ρ₀ UL UR n
    J := baselineFluctJPlus C UL UR n }

/-- Definitional equation for `gcVolumePairPlus`. -/
theorem gcVolumePairPlus_def (C : GPRClosure) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcVolumePairPlus C UL UR n =
      { Y := C.physFluxY UR n - centralYFlux C UL UR n
        A := gcFluctAPlus C.ρ₀ UL UR n
        J := baselineFluctJPlus C UL UR n } := rfl

/-- Complete stabilized left GC-FV face fluctuation
`\widehat{\mathcal{K}}_G^-(U_L, U_R; n; \ell_f)`. -/
noncomputable def gcfvFluctMinus (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : ReducedGPRState :=
  { Y := (centralYFlux C UL UR n - C.physFluxY UL n) + (-lf) • (UR.Y - UL.Y)
    A := gcFluctAMinus C.ρ₀ UL UR n + projLFDistortionMinus lf UL UR
    J := baselineFluctJMinus C UL UR n + (-lf) • (UR.J - UL.J) }

/-- Definitional equation for `gcfvFluctMinus`. -/
theorem gcfvFluctMinus_def (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvFluctMinus C lf UL UR n =
      { Y := (centralYFlux C UL UR n - C.physFluxY UL n) + (-lf) • (UR.Y - UL.Y)
        A := gcFluctAMinus C.ρ₀ UL UR n + projLFDistortionMinus lf UL UR
        J := baselineFluctJMinus C UL UR n + (-lf) • (UR.J - UL.J) } := rfl

/-- Complete stabilized right GC-FV face fluctuation
`\widehat{\mathcal{K}}_G^+(U_L, U_R; n; \ell_f)`. -/
noncomputable def gcfvFluctPlus (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : ReducedGPRState :=
  { Y := (C.physFluxY UR n - centralYFlux C UL UR n) + lf • (UR.Y - UL.Y)
    A := gcFluctAPlus C.ρ₀ UL UR n + projLFDistortionPlus lf UL UR
    J := baselineFluctJPlus C UL UR n + lf • (UR.J - UL.J) }

/-- Definitional equation for `gcfvFluctPlus`. -/
theorem gcfvFluctPlus_def (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvFluctPlus C lf UL UR n =
      { Y := (C.physFluxY UR n - centralYFlux C UL UR n) + lf • (UR.Y - UL.Y)
        A := gcFluctAPlus C.ρ₀ UL UR n + projLFDistortionPlus lf UL UR
        J := baselineFluctJPlus C UL UR n + lf • (UR.J - UL.J) } := rfl

/-- Single-valued conservative central–LF flux for `Y = (m, \mathcal{E})^T`:
`\widehat F_Y = F_Y^0 - \ell_f (Y_R - Y_L)`. -/
noncomputable def gcfvYFlux (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : ConsBlock :=
  centralYFlux C UL UR n - lf • (UR.Y - UL.Y)

/-- Definitional equation for `gcfvYFlux`. -/
theorem gcfvYFlux_def (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvYFlux C lf UL UR n = centralYFlux C UL UR n - lf • (UR.Y - UL.Y) := rfl

/-- Single-valued central–LF density flux
`\widehat F_\rho = F_\rho^0 - \ell_f (\rho_R - \rho_L)`. -/
noncomputable def gcfvDensityFlux (ρ₀ lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) : ℝ :=
  centralMassFlux ρ₀ UL UR n - lf * (recoveredDensity ρ₀ UR - recoveredDensity ρ₀ UL)

/-- Definitional equation for `gcfvDensityFlux`. -/
theorem gcfvDensityFlux_def (ρ₀ lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvDensityFlux ρ₀ lf UL UR n =
      centralMassFlux ρ₀ UL UR n - lf * (recoveredDensity ρ₀ UR - recoveredDensity ρ₀ UL) := rfl

theorem gcfvFluctMinus_Y_eq (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    (gcfvFluctMinus C lf UL UR n).Y = gcfvYFlux C lf UL UR n - C.physFluxY UL n := by
  simp only [gcfvFluctMinus, gcfvYFlux, neg_smul, sub_eq_add_neg]
  abel

theorem gcfvFluctPlus_Y_eq (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    (gcfvFluctPlus C lf UL UR n).Y = C.physFluxY UR n - gcfvYFlux C lf UL UR n := by
  simp only [gcfvFluctPlus, gcfvYFlux]
  abel

/-- **Exchange and orientation properties of the GC-FV pairs**:
1. Fixed-normal exchange symmetry of the nondissipative volume pair:
   `\mathcal{K}^{-,G}(U_R, U_L; n) = -\mathcal{K}^{+,G}(U_L, U_R; n)`.
2. Face-orientation identity of the complete dissipative pair (for symmetric `lf`):
   `\widehat{\mathcal{K}}_G^-(U_R, U_L; -n) = \widehat{\mathcal{K}}_G^+(U_L, U_R; n)`. -/
theorem lem_app_GC_exchange_orientation (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    gcVolumePairMinus C UR UL n = -gcVolumePairPlus C UL UR n ∧
    gcfvFluctMinus C lf UR UL (-n) = gcfvFluctPlus C lf UL UR n := by
  constructor
  · ext i j
    · simp [gcVolumePairMinus, gcVolumePairPlus, centralYFlux_swap]
    · simp [gcVolumePairMinus, gcVolumePairPlus, centralYFlux_swap]
    · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
        (gcFluctAMinus_swap C.ρ₀ UL UR n)
    · exact congrFun (baselineFluctJMinus_swap C UL UR n) i
  · ext i j
    · simp only [gcfvFluctMinus, gcfvFluctPlus, centralYFlux_neg_normal, centralYFlux_swap,
        GPRClosure.physFluxY_neg_normal, ConsBlock.add_m, ConsBlock.sub_m, ConsBlock.smul_m,
        ConsBlock.neg_m, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    · simp only [gcfvFluctMinus, gcfvFluctPlus, centralYFlux_neg_normal, centralYFlux_swap,
        GPRClosure.physFluxY_neg_normal, ConsBlock.add_totalEnergy, ConsBlock.sub_totalEnergy,
        ConsBlock.smul_totalEnergy, ConsBlock.neg_totalEnergy]
      ring
    · simp only [gcfvFluctMinus, gcfvFluctPlus, Matrix.add_apply]
      have hG := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
        (gcFluctAMinus_swap_neg_normal C.ρ₀ UL UR n)
      have hD : projLFDistortionMinus lf UR UL i j = projLFDistortionPlus lf UL UR i j := by
        simp only [projLFDistortionMinus_def, projLFDistortionPlus_def, lfProjGammaL_swap,
          Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring
      rw [hG, hD]
    · simp only [gcfvFluctMinus, gcfvFluctPlus, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      have hJ : baselineFluctJMinus C UR UL (-n) = baselineFluctJPlus C UL UR n := by
        rw [baselineFluctJMinus_neg_normal, baselineFluctJMinus_swap, neg_neg]
      rw [hJ]
      ring

/-- Geometric-compatible finite-volume semidiscrete cell ODE right-hand side
`dU_K/dt = S_U(U_K) - |K|⁻¹ ∑_{f ∈ F(K)} |f| \widehat{\mathcal{K}}_G^-(U_K, U_{K_f}; n_{Kf})`. -/
noncomputable def gcfvCellRHS {ι : Type*} (F : Finset ι) (volK : ℝ) (area : ι → ℝ)
    (normal : ι → Fin 3 → ℝ) (lf : ι → ℝ) (nbrState : ι → ReducedGPRState)
    (C : GPRClosure) (UK : ReducedGPRState) : ReducedGPRState :=
  C.sourceU UK - volK⁻¹ • ∑ f ∈ F, area f • gcfvFluctMinus C (lf f) UK (nbrState f) (normal f)

/-- Definitional equation for `gcfvCellRHS`. -/
theorem gcfvCellRHS_def {ι : Type*} (F : Finset ι) (volK : ℝ) (area : ι → ℝ)
    (normal : ι → Fin 3 → ℝ) (lf : ι → ℝ) (nbrState : ι → ReducedGPRState)
    (C : GPRClosure) (UK : ReducedGPRState) :
    gcfvCellRHS F volK area normal lf nbrState C UK =
      C.sourceU UK -
        volK⁻¹ • ∑ f ∈ F, area f • gcfvFluctMinus C (lf f) UK (nbrState f) (normal f) := rfl

/-- **Closed polyhedral cell geometric identity**: `∑_{f ∈ F(K)} |f| n_{Kf} = 0`. -/
def IsClosedCellGeometry {ι : Type*} (F : Finset ι) (area : ι → ℝ)
    (normal : ι → Fin 3 → ℝ) : Prop :=
  (∑ f ∈ F, area f • normal f) = 0

/-- Definitional characterization of `IsClosedCellGeometry`. -/
theorem isClosedCellGeometry_iff {ι : Type*} (F : Finset ι) (area : ι → ℝ)
    (normal : ι → Fin 3 → ℝ) :
    IsClosedCellGeometry F area normal ↔ (∑ f ∈ F, area f • normal f) = 0 := Iff.rfl

@[simp]
theorem ConsBlock.sum_m {ι : Type*} (F : Finset ι) (g : ι → ConsBlock) :
    (∑ f ∈ F, g f).m = ∑ f ∈ F, (g f).m := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ConsBlock.add_m, ih]

@[simp]
theorem ConsBlock.sum_totalEnergy {ι : Type*} (F : Finset ι) (g : ι → ConsBlock) :
    (∑ f ∈ F, g f).totalEnergy = ∑ f ∈ F, (g f).totalEnergy := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ConsBlock.add_totalEnergy, ih]

@[simp]
theorem ReducedGPRState.sum_Y {ι : Type*} (F : Finset ι) (g : ι → ReducedGPRState) :
    (∑ f ∈ F, g f).Y = ∑ f ∈ F, (g f).Y := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ReducedGPRState.add_Y, ih]

@[simp]
theorem ReducedGPRState.sum_A {ι : Type*} (F : Finset ι) (g : ι → ReducedGPRState) :
    (∑ f ∈ F, g f).A = ∑ f ∈ F, (g f).A := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ReducedGPRState.add_A, ih]

@[simp]
theorem ReducedGPRState.sum_J {ι : Type*} (F : Finset ι) (g : ι → ReducedGPRState) :
    (∑ f ∈ F, g f).J = ∑ f ∈ F, (g f).J := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ReducedGPRState.add_J, ih]

theorem frobeniusInner_sum_right {ι m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    (F : Finset ι) (g : ι → Matrix m n ℝ) :
    frobeniusInner X (∑ f ∈ F, g f) = ∑ f ∈ F, frobeniusInner X (g f) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, frobeniusInner_add_right, ih]

/-- **GC-FV determinant companion law**:
for any cell `K` of volume `|K| ≠ 0` with closed polyhedral boundary `∑_f |f| n_{Kf} = 0`, any
admissible state curve `t ↦ U_K(t)` (`\det A_K(t) > 0`, `C.\mathrm{IsAdmissible}(U_K(t))`)
satisfying the semidiscrete GC-FV equation `(d/dt) U_K = gcfvCellRHS ...` with an isochoric
distortion source `w : S_A = 0` induces:
1. the exact conservative density balance
   `dρ_K/dt + |K|⁻¹ ∑_{f} |f| \widehat F_{\rho,f} = 0`, where `ρ_K = ρ₀ \det(A_K)` and
   `\widehat F_{\rho,f} = F_{\rho,f}^0 - \ell_f (ρ_{K_f} - ρ_K)`;
2. the conservative momentum and total-energy balance
   `dY_K/dt + |K|⁻¹ ∑_{f} |f| \widehat F_{Y,f} = 0`. -/
theorem thm_GC_FV {ι : Type*} (F : Finset ι) (volK : ℝ)
    (area : ι → ℝ) (normal : ι → Fin 3 → ℝ) (hclosed : IsClosedCellGeometry F area normal)
    (lf : ι → ℝ) (nbrState : ι → ℝ → ReducedGPRState)
    (C : GPRClosure) (hiso : IsIsochoricSource C.sourceA)
    (UK : ℝ → ReducedGPRState) {t : ℝ}
    (hadm : C.IsAdmissible (UK t))
    (hdiff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun τ ↦ (UK τ).A i j) t)
    (hode : deriv (fun τ ↦ (UK τ).Y.m) t =
        (gcfvCellRHS F volK area normal lf (fun f ↦ nbrState f t) C (UK t)).Y.m ∧
      deriv (fun τ ↦ (UK τ).Y.totalEnergy) t =
        (gcfvCellRHS F volK area normal lf (fun f ↦ nbrState f t) C (UK t)).Y.totalEnergy ∧
      (∀ i j : Fin 3, deriv (fun τ ↦ (UK τ).A i j) t =
        (gcfvCellRHS F volK area normal lf (fun f ↦ nbrState f t) C (UK t)).A i j)) :
    deriv (fun τ ↦ recoveredDensity C.ρ₀ (UK τ)) t +
        volK⁻¹ * ∑ f ∈ F, area f * gcfvDensityFlux C.ρ₀ (lf f) (UK t) (nbrState f t) (normal f) =
      0 ∧
    deriv (fun τ ↦ (UK τ).Y.m) t +
        volK⁻¹ • ∑ f ∈ F, area f • (gcfvYFlux C (lf f) (UK t) (nbrState f t) (normal f)).m =
      0 ∧
    deriv (fun τ ↦ (UK τ).Y.totalEnergy) t +
        volK⁻¹ * ∑ f ∈ F, area f *
          (gcfvYFlux C (lf f) (UK t) (nbrState f t) (normal f)).totalEnergy =
      0 := by
  let U := UK t
  let nbr := fun f ↦ nbrState f t
  have hgpos : 0 < U.A.det := hadm.2.1
  have hUne : U.A.det ≠ 0 := hgpos.ne'
  have hface_A : ∀ f ∈ F,
      C.ρ₀ * frobeniusInner U.A.cofactor (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).A =
        gcfvDensityFlux C.ρ₀ (lf f) U (nbr f) (normal f) -
          physMassFlux C.ρ₀ U (normal f) := by
    intro f _
    change C.ρ₀ * frobeniusInner U.A.cofactor
        (gcFluctAMinus C.ρ₀ U (nbr f) (normal f) + projLFDistortionMinus (lf f) U (nbr f)) =
      gcfvDensityFlux C.ρ₀ (lf f) U (nbr f) (normal f) - physMassFlux C.ρ₀ U (normal f)
    rw [frobeniusInner_add_right]
    have h1 : frobeniusInner U.A.cofactor (gcFluctAMinus C.ρ₀ U (nbr f) (normal f)) =
        targetDetFlux C.ρ₀ U (nbr f) (normal f) -
          physDetFlux U.A (recoveredVelocity C.ρ₀ U) (normal f) := by
      rw [gcFluctAMinus_def, frobeniusInner_add_right, frobeniusInner_smul_right,
        frobeniusInner_cofactor_cofactorProjector hUne, mul_one, projResidualL_def,
        baselineDetCandL_def]
      ring
    have h2 : frobeniusInner U.A.cofactor (projLFDistortionMinus (lf f) U (nbr f)) =
        -(lf f) * ((nbr f).A.det - U.A.det) := by
      rw [projLFDistortionMinus_def, frobeniusInner_smul_right, frobeniusInner_add_right,
        frobeniusInner_smul_right, frobeniusInner_cofactor_cofactorProjector hUne, mul_one,
        lfProjGammaL_eq]
      ring
    rw [h1, h2, gcfvDensityFlux, centralMassFlux_eq_rho0_mul_targetDetFlux,
      physMassFlux_eq_rho0_mul_physDetFlux, recoveredDensity_def, recoveredDensity_def]
    ring
  have hclosed_mass : ∑ f ∈ F, area f * physMassFlux C.ρ₀ U (normal f) = 0 := by
    have hmul : ∀ f ∈ F,
        area f * physMassFlux C.ρ₀ U (normal f) =
          ((C.ρ₀ * U.A.det) • recoveredVelocity C.ρ₀ U) ⬝ᵥ (area f • normal f) := by
      intro f _
      rw [physMassFlux_eq_rho0_mul_physDetFlux, physDetFlux_def, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    calc
      ∑ f ∈ F, area f * physMassFlux C.ρ₀ U (normal f)
        = ∑ f ∈ F, ((C.ρ₀ * U.A.det) • recoveredVelocity C.ρ₀ U) ⬝ᵥ (area f • normal f) :=
            Finset.sum_congr rfl hmul
      _ = ((C.ρ₀ * U.A.det) • recoveredVelocity C.ρ₀ U) ⬝ᵥ ∑ f ∈ F, area f • normal f := by
            rw [dotProduct_sum]
      _ = 0 := by rw [hclosed, dotProduct_zero]
  have hclosed_Y : ∑ f ∈ F, area f • C.physFluxY U (normal f) = 0 := by
    ext k
    · rw [ConsBlock.sum_m, ConsBlock.zero_m, Finset.sum_fn]
      simp_rw [ConsBlock.smul_m]
      change ∑ f ∈ F, area f * ((C.momentumFluxTensor U *ᵥ normal f) k) = 0
      have hrow : ∀ f ∈ F, area f * ((C.momentumFluxTensor U *ᵥ normal f) k) =
          C.momentumFluxTensor U k ⬝ᵥ (area f • normal f) := by
        intro f _
        rw [Matrix.mulVec, dotProduct_smul, smul_eq_mul]
      calc
        ∑ f ∈ F, area f * ((C.momentumFluxTensor U *ᵥ normal f) k)
          = ∑ f ∈ F, C.momentumFluxTensor U k ⬝ᵥ (area f • normal f) :=
              Finset.sum_congr rfl hrow
        _ = C.momentumFluxTensor U k ⬝ᵥ ∑ f ∈ F, area f • normal f := by rw [dotProduct_sum]
        _ = 0 := by rw [hclosed, dotProduct_zero]
    · rw [ConsBlock.sum_totalEnergy, ConsBlock.zero_totalEnergy]
      simp_rw [ConsBlock.smul_totalEnergy]
      change ∑ f ∈ F, area f * (C.energyFluxVec U ⬝ᵥ normal f) = 0
      have hdot : ∀ f ∈ F, area f * (C.energyFluxVec U ⬝ᵥ normal f) =
          C.energyFluxVec U ⬝ᵥ (area f • normal f) := by
        intro f _
        rw [dotProduct_smul, smul_eq_mul]
      calc
        ∑ f ∈ F, area f * (C.energyFluxVec U ⬝ᵥ normal f)
          = ∑ f ∈ F, C.energyFluxVec U ⬝ᵥ (area f • normal f) := Finset.sum_congr rfl hdot
        _ = C.energyFluxVec U ⬝ᵥ ∑ f ∈ F, area f • normal f := by rw [dotProduct_sum]
        _ = 0 := by rw [hclosed, dotProduct_zero]
  refine ⟨?_, ?_, ?_⟩
  · let Adot : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ deriv (fun τ ↦ (UK τ).A i j) t
    have hdet_deriv : deriv (fun τ ↦ recoveredDensity C.ρ₀ (UK τ)) t =
        C.ρ₀ * frobeniusInner U.A.cofactor Adot := by
      have hdet : HasDerivAt (fun τ ↦ (UK τ).A.det) (frobeniusInner U.A.cofactor Adot) t :=
        hasDerivAt_det fun i j ↦ (hdiff i j).hasDerivAt
      change deriv (fun τ ↦ C.ρ₀ * (UK τ).A.det) t = _
      exact (hdet.const_mul C.ρ₀).deriv
    have hAdot_eq : Adot =
        C.sourceA U -
          volK⁻¹ • ∑ f ∈ F, area f • (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).A := by
      ext i j
      dsimp only [Adot]
      rw [Matrix.of_apply, hode.2.2 i j]
      simp only [gcfvCellRHS, GPRClosure.sourceU_def, ReducedGPRState.sub_A,
        ReducedGPRState.smul_A, ReducedGPRState.sum_A, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
      rfl
    have hcontr : C.ρ₀ * frobeniusInner U.A.cofactor Adot =
        - (volK⁻¹ * ∑ f ∈ F, area f *
          (gcfvDensityFlux C.ρ₀ (lf f) U (nbr f) (normal f) -
            physMassFlux C.ρ₀ U (normal f))) := by
      rw [hAdot_eq, frobeniusInner_sub_right, hiso U, zero_sub, frobeniusInner_smul_right,
        frobeniusInner_sum_right]
      simp_rw [frobeniusInner_smul_right]
      rw [mul_neg, mul_left_comm, Finset.mul_sum]
      refine congrArg Neg.neg (congrArg (fun s ↦ volK⁻¹ * s) (Finset.sum_congr rfl fun f hf ↦ ?_))
      rw [← mul_assoc, mul_comm C.ρ₀ (area f), mul_assoc, hface_A f hf]
    have hsplit : ∑ f ∈ F, area f *
        (gcfvDensityFlux C.ρ₀ (lf f) U (nbr f) (normal f) - physMassFlux C.ρ₀ U (normal f)) =
        (∑ f ∈ F, area f * gcfvDensityFlux C.ρ₀ (lf f) U (nbr f) (normal f)) -
          ∑ f ∈ F, area f * physMassFlux C.ρ₀ U (normal f) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hdet_deriv, hcontr, hsplit, hclosed_mass, sub_zero]
    ring
  · rw [hode.1]
    have hm_rhs : (gcfvCellRHS F volK area normal lf nbr C U).Y.m =
        -(volK⁻¹ • ∑ f ∈ F, area f • (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).Y.m) := by
      simp only [gcfvCellRHS, GPRClosure.sourceU_def, ReducedGPRState.sub_Y,
        ReducedGPRState.smul_Y, ReducedGPRState.sum_Y, ConsBlock.smul_m,
        ConsBlock.sum_m, ConsBlock.neg_m, zero_sub]
    have hsum_m : ∑ f ∈ F, area f • (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).Y.m =
        (∑ f ∈ F, area f • (gcfvYFlux C (lf f) U (nbr f) (normal f)).m) -
          ∑ f ∈ F, area f • (C.physFluxY U (normal f)).m := by
      have hterm : ∀ f ∈ F,
          area f • (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).Y.m =
            area f • (gcfvYFlux C (lf f) U (nbr f) (normal f)).m -
              area f • (C.physFluxY U (normal f)).m := by
        intro f _
        rw [gcfvFluctMinus_Y_eq, ConsBlock.sub_m, smul_sub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hcm : (∑ f ∈ F, area f • (C.physFluxY U (normal f)).m) = 0 := by
      have hm_eq := congrArg ConsBlock.m hclosed_Y
      simpa [ConsBlock.sum_m, ConsBlock.smul_m] using hm_eq
    rw [hm_rhs, hsum_m, hcm, sub_zero, neg_add_cancel]
  · rw [hode.2.1]
    have hE_rhs : (gcfvCellRHS F volK area normal lf nbr C U).Y.totalEnergy =
        -(volK⁻¹ * ∑ f ∈ F, area f *
          (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).Y.totalEnergy) := by
      simp only [gcfvCellRHS, GPRClosure.sourceU_def, ReducedGPRState.sub_Y,
        ReducedGPRState.smul_Y, ReducedGPRState.sum_Y, ConsBlock.smul_totalEnergy,
        ConsBlock.sum_totalEnergy, ConsBlock.neg_totalEnergy, zero_sub]
    have hsum_E : ∑ f ∈ F, area f *
        (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).Y.totalEnergy =
        (∑ f ∈ F, area f * (gcfvYFlux C (lf f) U (nbr f) (normal f)).totalEnergy) -
          ∑ f ∈ F, area f * (C.physFluxY U (normal f)).totalEnergy := by
      have hterm : ∀ f ∈ F,
          area f * (gcfvFluctMinus C (lf f) U (nbr f) (normal f)).Y.totalEnergy =
            area f * (gcfvYFlux C (lf f) U (nbr f) (normal f)).totalEnergy -
              area f * (C.physFluxY U (normal f)).totalEnergy := by
        intro f _
        rw [gcfvFluctMinus_Y_eq, ConsBlock.sub_totalEnergy, mul_sub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hcE : ∑ f ∈ F, area f * (C.physFluxY U (normal f)).totalEnergy = 0 := by
      have hE_eq := congrArg ConsBlock.totalEnergy hclosed_Y
      simpa [ConsBlock.sum_totalEnergy, ConsBlock.smul_totalEnergy] using hE_eq
    rw [hE_rhs, hsum_E, hcE, sub_zero, neg_add_cancel]

end CompleteGCFV

/-! ### 2. Path-Sum Defects and Smooth-State Asymptotic Estimates -/

section PathDefects

/-- Volume-projection path-sum defect
`\mathcal{P}_A^{V,G} = \mathcal{H}_A^{-,G} + \mathcal{H}_A^{+,G} - \mathcal{J}_A^{\mathrm{lin}}`.
-/
noncomputable def volumePathDefect (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  gcFluctAMinus ρ₀ UL UR n + gcFluctAPlus ρ₀ UL UR n - straightPathJumpA ρ₀ UL UR n

/-- Definitional equation for `volumePathDefect`. -/
theorem volumePathDefect_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    volumePathDefect ρ₀ UL UR n =
      gcFluctAMinus ρ₀ UL UR n + gcFluctAPlus ρ₀ UL UR n - straightPathJumpA ρ₀ UL UR n := rfl

/-- Dissipative LF path-sum defect `\mathcal{P}_A^{D,G} = D_A^- + D_A^+`. -/
noncomputable def lfPathDefect (lf : ℝ) (UL UR : ReducedGPRState) : Matrix (Fin 3) (Fin 3) ℝ :=
  projLFDistortionMinus lf UL UR + projLFDistortionPlus lf UL UR

/-- Definitional equation for `lfPathDefect`. -/
theorem lfPathDefect_def (lf : ℝ) (UL UR : ReducedGPRState) :
    lfPathDefect lf UL UR = projLFDistortionMinus lf UL UR + projLFDistortionPlus lf UL UR := rfl

/-- Exact closed-form formulas for the two path-sum defects:
`\mathcal{P}_A^{V,G} = R_L^G P_L + R_R^G P_R` and
`\mathcal{P}_A^{D,G} = -\frac{\ell_f}{2}(a_{\Delta A}(P_L + P_R) + d_{\Delta A}(P_R - P_L))`. -/
theorem pathDefects_eq (ρ₀ lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    volumePathDefect ρ₀ UL UR n =
      projResidualL ρ₀ UL UR n • cofactorProjector UL.A +
        projResidualR ρ₀ UL UR n • cofactorProjector UR.A ∧
    lfPathDefect lf UL UR =
      (-(lf / 2 : ℝ)) •
        (quadJumpPoly UL.A UR.A • (cofactorProjector UL.A + cofactorProjector UR.A) +
          cubicJumpPoly UL.A UR.A • (cofactorProjector UR.A - cofactorProjector UL.A)) := by
  constructor
  · rw [volumePathDefect, gcFluctAMinus_def, gcFluctAPlus_def]
    have hbase := baselineFluctA_add ρ₀ UL UR n
    rw [add_add_add_comm, hbase]
    abel
  · rw [lfPathDefect, projLFDistortionMinus_def, projLFDistortionPlus_def, lfProjGammaL_def,
      lfProjGammaR_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem frobeniusInner_sq_le_aux (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner X Y ^ 2 ≤ frobeniusNormSq X * frobeniusNormSq Y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p ↦ X p.1 p.2) (fun p ↦ Y p.1 p.2)
  have heq1 : (∑ p : Fin 3 × Fin 3, X p.1 p.2 * Y p.1 p.2) = frobeniusInner X Y := by
    rw [frobeniusInner_def, Fintype.sum_prod_type]
  have heq2 : (∑ p : Fin 3 × Fin 3, X p.1 p.2 ^ 2) = frobeniusNormSq X := by
    simp only [frobeniusNormSq_def, frobeniusInner_def, sq, Fintype.sum_prod_type]
  have heq3 : (∑ p : Fin 3 × Fin 3, Y p.1 p.2 ^ 2) = frobeniusNormSq Y := by
    simp only [frobeniusNormSq_def, frobeniusInner_def, sq, Fintype.sum_prod_type]
  rwa [heq1, heq2, heq3] at hcs

private theorem frobeniusNormSq_add_le (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (X + Y) ≤
      (Real.sqrt (frobeniusNormSq X) + Real.sqrt (frobeniusNormSq Y)) ^ 2 := by
  have hcs := frobeniusInner_sq_le_aux X Y
  have hnnX : 0 ≤ frobeniusNormSq X := frobeniusNormSq_nonneg X
  have hnnY : 0 ≤ frobeniusNormSq Y := frobeniusNormSq_nonneg Y
  have hin :
      frobeniusInner X Y ≤ Real.sqrt (frobeniusNormSq X) * Real.sqrt (frobeniusNormSq Y) := by
    have hsq : frobeniusInner X Y ^ 2 ≤
        (Real.sqrt (frobeniusNormSq X) * Real.sqrt (frobeniusNormSq Y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnnX, Real.sq_sqrt hnnY]
      exact hcs
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))
  rw [frobeniusNormSq_def, frobeniusInner_add_left, frobeniusInner_add_right,
    frobeniusInner_add_right, frobeniusInner_comm Y X, ← frobeniusNormSq_def,
    ← frobeniusNormSq_def, add_sq, Real.sq_sqrt hnnX, Real.sq_sqrt hnnY]
  linarith

private theorem frobeniusNormSq_sub_le (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (X - Y) ≤
      (Real.sqrt (frobeniusNormSq X) + Real.sqrt (frobeniusNormSq Y)) ^ 2 := by
  rw [sub_eq_add_neg]
  simpa [frobeniusNormSq_neg] using frobeniusNormSq_add_le X (-Y)

private theorem sqrt_frobeniusNormSq_add_le (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt (frobeniusNormSq (X + Y)) ≤
      Real.sqrt (frobeniusNormSq X) + Real.sqrt (frobeniusNormSq Y) := by
  have hle := Real.sqrt_le_sqrt (frobeniusNormSq_add_le X Y)
  have hnn : 0 ≤ Real.sqrt (frobeniusNormSq X) + Real.sqrt (frobeniusNormSq Y) := by positivity
  rwa [Real.sqrt_sq hnn] at hle

private theorem sqrt_frobeniusNormSq_sub_le (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt (frobeniusNormSq (X - Y)) ≤
      Real.sqrt (frobeniusNormSq X) + Real.sqrt (frobeniusNormSq Y) := by
  have hle := Real.sqrt_le_sqrt (frobeniusNormSq_sub_le X Y)
  have hnn : 0 ≤ Real.sqrt (frobeniusNormSq X) + Real.sqrt (frobeniusNormSq Y) := by positivity
  rwa [Real.sqrt_sq hnn] at hle

private theorem sqrt_frobeniusNormSq_smul (c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt (frobeniusNormSq (c • X)) = |c| * Real.sqrt (frobeniusNormSq X) := by
  rw [frobeniusNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Smooth-state path-sum defect cancellation and asymptotic orders**:
1. Exact cancellation identity
   `R_L^G + R_R^G = h_{0,R} - h_{0,L} = -\frac{1}{2} \overline v_n d_{\Delta A}` and
   `\mathcal{P}_A^{V,G} = (R_L^G + R_R^G) \overline P + \frac{1}{2}(R_R^G - R_L^G) Δ P`.
2. Along smooth perturbations `U_L = U`, `U_R = U + τ V` with `|g(τ)| ≥ δ₀ > 0` on `|τ| ≤ r₀`:
   `‖\mathcal{P}_A^{V,G}‖_F ≤ C_V |τ|^3` and `‖\mathcal{P}_A^{D,G}‖_F ≤ C_D |\ell_f| τ^2`. -/
theorem app_GC_path_estimates {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {U V : ReducedGPRState}
    (hg : U.A.det ≠ 0) (n : Fin 3 → ℝ) :
    (∀ UL UR : ReducedGPRState,
      projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n =
        -(1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n * cubicJumpPoly UL.A UR.A ∧
      volumePathDefect ρ₀ UL UR n =
        (projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n) •
            ((1 / 2 : ℝ) • (cofactorProjector UL.A + cofactorProjector UR.A)) +
          ((1 / 2 : ℝ) * (projResidualR ρ₀ UL UR n - projResidualL ρ₀ UL UR n)) •
            (cofactorProjector UR.A - cofactorProjector UL.A)) ∧
    ∀ r₀ δ₀ : ℝ, 0 < r₀ → 0 < δ₀ →
      (∀ τ : ℝ, |τ| ≤ r₀ → δ₀ ≤ |(U.A + τ • V.A).det|) →
      ∃ CV CD : ℝ, 0 ≤ CV ∧ 0 ≤ CD ∧ ∀ τ lf : ℝ, |τ| ≤ r₀ →
        frobeniusNormSq (volumePathDefect ρ₀ U (U + τ • V) n) ≤ (CV * |τ| ^ 3) ^ 2 ∧
        frobeniusNormSq (lfPathDefect lf U (U + τ • V)) ≤ (CD * |lf| * τ ^ 2) ^ 2 := by
  have hident : ∀ UL UR : ReducedGPRState,
      projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n =
        -(1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n * cubicJumpPoly UL.A UR.A ∧
      volumePathDefect ρ₀ UL UR n =
        (projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n) •
            ((1 / 2 : ℝ) • (cofactorProjector UL.A + cofactorProjector UR.A)) +
          ((1 / 2 : ℝ) * (projResidualR ρ₀ UL UR n - projResidualL ρ₀ UL UR n)) •
            (cofactorProjector UR.A - cofactorProjector UL.A) := by
    intro UL UR
    constructor
    · rw [projResidualL_def, projResidualR_def]
      linarith [baselineDetDefect_eq ρ₀ UL UR n]
    · rw [(pathDefects_eq ρ₀ 0 UL UR n).1]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  refine ⟨hident, fun r₀ δ₀ hr₀ hδ₀ hdet_bd ↦ ?_⟩
  have hnorm_pos : ∀ τ : ℝ, |τ| ≤ r₀ →
      0 < frobeniusNormSq (U.A + τ • V.A).cofactor := by
    intro τ hτ
    have hdet_ne : (U.A + τ • V.A).det ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le hδ₀ (hdet_bd τ hτ))
    exact (frobeniusNormSq_pos_iff _).mpr (cofactor_ne_zero_of_det_ne_zero hdet_ne)
  have hcof_diff : ∀ τ : ℝ,
      (U.A + τ • V.A).cofactor - U.A.cofactor =
        τ • tensorCross U.A V.A + (τ ^ 2 / 2 : ℝ) • tensorCross V.A V.A := by
    intro τ
    have hsub := cofactor_sub_eq_tensorCross U.A (U.A + τ • V.A)
    have hdiff : (U.A + τ • V.A) - U.A = τ • V.A := by ext i j; simp
    have havg : (1 / 2 : ℝ) • (U.A + (U.A + τ • V.A)) = U.A + (τ / 2 : ℝ) • V.A := by
      ext i j; simp; ring
    rw [hdiff, havg, tensorCross_add_left, tensorCross_smul_left, tensorCross_smul_right,
      tensorCross_smul_right] at hsub
    rw [hsub]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rcases (gcFluctA_smooth_equal_state_regularity hρ₀ hg n).2.2 r₀ δ₀ hr₀ hδ₀ hdet_bd with
    ⟨C₀, hC₀_nn, hR_bd⟩
  let nA : ℝ := Real.sqrt (frobeniusNormSq U.A) + r₀ * Real.sqrt (frobeniusNormSq V.A)
  have hA_bd : ∀ τ : ℝ, |τ| ≤ r₀ → Real.sqrt (frobeniusNormSq (U.A + τ • V.A)) ≤ nA := by
    intro τ hτ
    have h1 := sqrt_frobeniusNormSq_add_le U.A (τ • V.A)
    rw [sqrt_frobeniusNormSq_smul] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ (Real.sqrt_nonneg _)))
  have hnA_pos : 0 < nA := by
    have hUA_ne : U.A ≠ 0 := by
      intro h0
      rw [h0, Matrix.det_zero] at hg
      exact hg rfl
    have hpos_rt : 0 < Real.sqrt (frobeniusNormSq U.A) :=
      Real.sqrt_pos.mpr ((frobeniusNormSq_pos_iff U.A).mpr hUA_ne)
    linarith [mul_nonneg hr₀.le (Real.sqrt_nonneg (frobeniusNormSq V.A))]
  have hw_lower : ∀ τ : ℝ, |τ| ≤ r₀ →
      3 * δ₀ / nA ≤ Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) := by
    intro τ hτ
    have hcs := frobeniusInner_sq_le_aux (U.A + τ • V.A).cofactor (U.A + τ • V.A)
    rw [frobeniusInner_cofactor_self] at hcs
    have h3d : 3 * δ₀ ≤ |3 * (U.A + τ • V.A).det| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hdet_bd τ hτ) (by norm_num)
    have hrt : |3 * (U.A + τ • V.A).det| ≤
        Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) *
          Real.sqrt (frobeniusNormSq (U.A + τ • V.A)) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (frobeniusNormSq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    have hle : 3 * δ₀ ≤ Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) * nA :=
      h3d.trans (hrt.trans (mul_le_mul_of_nonneg_left (hA_bd τ hτ) (Real.sqrt_nonneg _)))
    exact (div_le_iff₀ hnA_pos).mpr hle
  let wMin : ℝ := 3 * δ₀ / nA
  have hwMin_pos : 0 < wMin := div_pos (by positivity) hnA_pos
  have hP_bd : ∀ τ : ℝ, |τ| ≤ r₀ →
      Real.sqrt (frobeniusNormSq (cofactorProjector (U.A + τ • V.A))) ≤ wMin⁻¹ := by
    intro τ hτ
    rw [cofactorProjector_def, sqrt_frobeniusNormSq_smul, abs_inv, abs_of_pos (hnorm_pos τ hτ)]
    have hw_pos : 0 < Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) :=
      lt_of_lt_of_le hwMin_pos (hw_lower τ hτ)
    have hinv_rw : (frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ *
        Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) =
        (Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor))⁻¹ := by
      have hsq : frobeniusNormSq (U.A + τ • V.A).cofactor =
          Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) *
            Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) :=
        (Real.mul_self_sqrt (frobeniusNormSq_nonneg _)).symm
      nth_rw 1 [hsq]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
    rw [hinv_rw]
    exact inv_anti₀ hwMin_pos (hw_lower τ hτ)
  let nP0 : ℝ := Real.sqrt (frobeniusNormSq (cofactorProjector U.A))
  have hP0_bd : nP0 ≤ wMin⁻¹ := by
    have h0 := hP_bd 0 (by simpa using hr₀.le)
    simpa [nP0] using h0
  let nAB : ℝ := Real.sqrt (frobeniusNormSq (tensorCross U.A V.A))
  let nBB : ℝ := Real.sqrt (frobeniusNormSq (tensorCross V.A V.A))
  let Cw : ℝ := nAB + (r₀ / 2 : ℝ) * nBB
  have hw_diff_bd : ∀ τ : ℝ, |τ| ≤ r₀ →
      Real.sqrt (frobeniusNormSq ((U.A + τ • V.A).cofactor - U.A.cofactor)) ≤ Cw * |τ| := by
    intro τ hτ
    rw [hcof_diff]
    have h1 := sqrt_frobeniusNormSq_add_le (τ • tensorCross U.A V.A)
      ((τ ^ 2 / 2 : ℝ) • tensorCross V.A V.A)
    rw [sqrt_frobeniusNormSq_smul, sqrt_frobeniusNormSq_smul] at h1
    have h2 : |τ ^ 2 / 2| * nBB ≤ (r₀ / 2 : ℝ) * nBB * |τ| := by
      rw [abs_div, (abs_of_pos two_pos : |(2 : ℝ)| = 2), sq, abs_mul]
      calc
        |τ| * |τ| / 2 * nBB = (|τ| / 2 * nBB) * |τ| := by ring
        _ ≤ (r₀ / 2 * nBB) * |τ| := by
            have hle : |τ| / 2 * nBB ≤ r₀ / 2 * nBB :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ (by norm_num))
                (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    calc
      Real.sqrt (frobeniusNormSq (τ • tensorCross U.A V.A + (τ ^ 2 / 2 : ℝ) • tensorCross V.A V.A))
        ≤ |τ| * nAB + |τ ^ 2 / 2| * nBB := h1
      _ ≤ |τ| * nAB + (r₀ / 2 : ℝ) * nBB * |τ| := add_le_add le_rfl h2
      _ = Cw * |τ| := by ring
  let nW0 : ℝ := Real.sqrt (frobeniusNormSq U.A.cofactor)
  let CP : ℝ := Cw / wMin ^ 2 + Cw * (nW0 + (nW0 + Cw * r₀)) / wMin ^ 3
  have hP_diff_bd : ∀ τ : ℝ, |τ| ≤ r₀ →
      Real.sqrt (frobeniusNormSq (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A)) ≤
        CP * |τ| := by
    intro τ hτ
    have hw_norm_sq : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ,
        |Real.sqrt (frobeniusNormSq X) - Real.sqrt (frobeniusNormSq Y)| ≤
          Real.sqrt (frobeniusNormSq (X - Y)) := by
      intro X Y
      have h1 : Real.sqrt (frobeniusNormSq X) ≤
          Real.sqrt (frobeniusNormSq (X - Y)) + Real.sqrt (frobeniusNormSq Y) := by
        have hx : X = (X - Y) + Y := by abel
        conv_lhs => rw [hx]
        exact sqrt_frobeniusNormSq_add_le (X - Y) Y
      have h2 : Real.sqrt (frobeniusNormSq Y) ≤
          Real.sqrt (frobeniusNormSq (X - Y)) + Real.sqrt (frobeniusNormSq X) := by
        have hy : Y = X - (X - Y) := by abel
        conv_lhs => rw [hy]
        linarith [sqrt_frobeniusNormSq_sub_le X (X - Y)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_split : cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A =
        (frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ •
            ((U.A + τ • V.A).cofactor - U.A.cofactor) +
          ((frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ *
            (frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor)) •
            cofactorProjector U.A := by
      have hwτ_ne : frobeniusNormSq (U.A + τ • V.A).cofactor ≠ 0 := (hnorm_pos τ hτ).ne'
      have hw0_ne : frobeniusNormSq U.A.cofactor ≠ 0 :=
        ((frobeniusNormSq_pos_iff U.A.cofactor).mpr (cofactor_ne_zero_of_det_ne_zero hg)).ne'
      rw [cofactorProjector_def, cofactorProjector_def]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    have htri : Real.sqrt (frobeniusNormSq
        ((frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ • ((U.A + τ • V.A).cofactor - U.A.cofactor) +
          ((frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ *
            (frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor)) •
            cofactorProjector U.A)) ≤
        |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹| *
            Real.sqrt (frobeniusNormSq ((U.A + τ • V.A).cofactor - U.A.cofactor)) +
          |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ *
            (frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor)| * nP0 := by
      have h0 := sqrt_frobeniusNormSq_add_le
        ((frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ • ((U.A + τ • V.A).cofactor - U.A.cofactor))
        (((frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ *
          (frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor)) •
          cofactorProjector U.A)
      rwa [sqrt_frobeniusNormSq_smul, sqrt_frobeniusNormSq_smul] at h0
    have hinv_le : |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹| ≤ (wMin ^ 2)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (hnorm_pos τ hτ))]
      have hlo := hw_lower τ hτ
      have hlo2 : wMin ^ 2 ≤ frobeniusNormSq (U.A + τ • V.A).cofactor := by
        have := mul_le_mul hlo hlo hwMin_pos.le (Real.sqrt_nonneg _)
        rwa [← sq, Real.mul_self_sqrt (frobeniusNormSq_nonneg _)] at this
      exact inv_anti₀ (sq_pos_of_pos hwMin_pos) hlo2
    have hnormW_τ : Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) ≤ nW0 + Cw * r₀ := by
      have h1 := hw_norm_sq (U.A + τ • V.A).cofactor U.A.cofactor
      have h2 := (abs_le.mp h1).2
      have h3 := hw_diff_bd τ hτ
      have hCw : 0 ≤ Cw := by positivity
      have h4 : Cw * |τ| ≤ Cw * r₀ := mul_le_mul_of_nonneg_left hτ hCw
      linarith
    have hsq_diff : |frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor| ≤
        (nW0 + (nW0 + Cw * r₀)) * (Cw * |τ|) := by
      have hsq : frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor =
          (nW0 - Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor)) *
            (nW0 + Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor)) := by
        rw [mul_add, sub_mul, sub_mul, Real.mul_self_sqrt (frobeniusNormSq_nonneg _),
          Real.mul_self_sqrt (frobeniusNormSq_nonneg _)]
        ring
      have hsum_nn : 0 ≤ nW0 + Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) := by
        positivity
      rw [hsq, abs_mul, abs_of_nonneg hsum_nn]
      have hsub_le : |nW0 - Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor)| ≤ Cw * |τ| := by
        have h1 := hw_norm_sq U.A.cofactor (U.A + τ • V.A).cofactor
        have hneg : U.A.cofactor - (U.A + τ • V.A).cofactor =
            -((U.A + τ • V.A).cofactor - U.A.cofactor) := by abel
        have hsq_neg : frobeniusNormSq (U.A.cofactor - (U.A + τ • V.A).cofactor) =
            frobeniusNormSq ((U.A + τ • V.A).cofactor - U.A.cofactor) := by
          rw [hneg, frobeniusNormSq_neg]
        rw [hsq_neg] at h1
        exact h1.trans (hw_diff_bd τ hτ)
      have hsum_le : nW0 + Real.sqrt (frobeniusNormSq (U.A + τ • V.A).cofactor) ≤
          nW0 + (nW0 + Cw * r₀) := add_le_add le_rfl hnormW_τ
      have hCw : 0 ≤ Cw := by positivity
      rw [mul_comm]
      exact mul_le_mul hsum_le hsub_le (abs_nonneg _) (by positivity)
    have hterm1 : |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹| *
        Real.sqrt (frobeniusNormSq ((U.A + τ • V.A).cofactor - U.A.cofactor)) ≤
        (Cw / wMin ^ 2) * |τ| := by
      calc
        |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹| *
            Real.sqrt (frobeniusNormSq ((U.A + τ • V.A).cofactor - U.A.cofactor))
          ≤ (wMin ^ 2)⁻¹ * (Cw * |τ|) :=
              mul_le_mul hinv_le (hw_diff_bd τ hτ) (Real.sqrt_nonneg _) (by positivity)
        _ = (Cw / wMin ^ 2) * |τ| := by ring
    have hterm2 : |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹ *
        (frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor)| * nP0 ≤
        (Cw * (nW0 + (nW0 + Cw * r₀)) / wMin ^ 3) * |τ| := by
      have hCw : 0 ≤ Cw := by positivity
      have hnW0 : 0 ≤ nW0 := Real.sqrt_nonneg _
      rw [abs_mul]
      calc
        |(frobeniusNormSq (U.A + τ • V.A).cofactor)⁻¹| *
            |frobeniusNormSq U.A.cofactor - frobeniusNormSq (U.A + τ • V.A).cofactor| * nP0
          ≤ (wMin ^ 2)⁻¹ * ((nW0 + (nW0 + Cw * r₀)) * (Cw * |τ|)) * wMin⁻¹ := by
              refine mul_le_mul (mul_le_mul hinv_le hsq_diff (abs_nonneg _) (by positivity))
                hP0_bd (Real.sqrt_nonneg _) (by positivity)
        _ = (Cw * (nW0 + (nW0 + Cw * r₀)) / wMin ^ 3) * |τ| := by ring
    rw [hdiff_split]
    calc
      Real.sqrt (frobeniusNormSq (_ + _ : Matrix (Fin 3) (Fin 3) ℝ)) ≤ _ := htri
      _ ≤ (Cw / wMin ^ 2) * |τ| + (Cw * (nW0 + (nW0 + Cw * r₀)) / wMin ^ 3) * |τ| :=
          add_le_add hterm1 hterm2
      _ = CP * |τ| := by simp only [CP]; ring
  have hCw_nn : 0 ≤ Cw := by positivity
  have hnW0_nn : 0 ≤ nW0 := Real.sqrt_nonneg _
  have hCP : 0 ≤ CP := by simp only [CP]; positivity
  let qa : ℝ := frobeniusInner (tensorCross U.A V.A) V.A
  let qb : ℝ := (1 / 2 : ℝ) * frobeniusInner (tensorCross V.A V.A) V.A
  let Cquad : ℝ := |qa| + |qb| * r₀
  have ha_bd : ∀ τ : ℝ, |τ| ≤ r₀ → |quadJumpPoly U.A (U.A + τ • V.A)| ≤ Cquad * τ ^ 2 := by
    intro τ hτ
    have ha_eq : quadJumpPoly U.A (U.A + τ • V.A) = qa * τ ^ 2 + qb * τ ^ 3 := by
      have hdiff : (U.A + τ • V.A) - U.A = τ • V.A := by ext i j; simp
      have havg : (1 / 2 : ℝ) • (U.A + (U.A + τ • V.A)) = U.A + (τ / 2 : ℝ) • V.A := by
        ext i j; simp; ring
      have hsub : (U.A + τ • V.A).cofactor - U.A.cofactor =
          tensorCross (U.A + (τ / 2 : ℝ) • V.A) (τ • V.A) := by
        have hs := cofactor_sub_eq_tensorCross U.A (U.A + τ • V.A)
        rw [havg, hdiff] at hs
        exact hs
      change frobeniusInner ((U.A + τ • V.A).cofactor - U.A.cofactor) ((U.A + τ • V.A) - U.A) = _
      rw [hsub, hdiff, tensorCross_add_left, tensorCross_smul_left, tensorCross_smul_right,
        tensorCross_smul_right, frobeniusInner_add_left, frobeniusInner_smul_left,
        frobeniusInner_smul_left, frobeniusInner_smul_left, frobeniusInner_smul_right,
        frobeniusInner_smul_right]
      dsimp [qa, qb]
      ring
    rw [ha_eq]
    have h1 : |qa * τ ^ 2| = |qa| * τ ^ 2 := by rw [abs_mul, abs_sq]
    have h2 : |qb * τ ^ 3| ≤ |qb| * r₀ * τ ^ 2 := by
      have hpow : |τ ^ 3| = |τ| * τ ^ 2 := by rw [abs_pow, pow_succ', sq_abs]
      rw [abs_mul, hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (abs_nonneg _)) (sq_nonneg _)
    calc
      |qa * τ ^ 2 + qb * τ ^ 3|
        ≤ |qa * τ ^ 2| + |qb * τ ^ 3| := abs_add_le _ _
      _ ≤ |qa| * τ ^ 2 + |qb| * r₀ * τ ^ 2 := add_le_add h1.le h2
      _ = Cquad * τ ^ 2 := by ring
  have hd_eq : ∀ τ : ℝ, cubicJumpPoly U.A (U.A + τ • V.A) = τ ^ 3 * V.A.det := by
    intro τ
    have hdiff : (U.A + τ • V.A) - U.A = τ • V.A := by ext i j; simp
    change ((U.A + τ • V.A) - U.A).det = _
    rw [hdiff, Matrix.det_smul, Fintype.card_fin]
  let Vmax_avg : ℝ :=
    (1 / 2 : ℝ) * (|normalVel ρ₀ U n| + (|U.Y.m ⬝ᵥ n| + r₀ * |V.Y.m ⬝ᵥ n|) / (|ρ₀| * δ₀))
  have hvn_avg_bd : ∀ τ : ℝ, |τ| ≤ r₀ → |avgNormalVel ρ₀ U (U + τ • V) n| ≤ Vmax_avg := by
    intro τ hτ
    have hτ_le : |normalVel ρ₀ (U + τ • V) n| ≤
        (|U.Y.m ⬝ᵥ n| + r₀ * |V.Y.m ⬝ᵥ n|) / (|ρ₀| * δ₀) := by
      rw [normalVel_def, recoveredVelocity_def, recoveredDensity_def, ReducedGPRState.add_Y,
        ReducedGPRState.smul_Y, ConsBlock.add_m, ConsBlock.smul_m, smul_dotProduct,
        add_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, abs_mul, abs_inv, abs_mul]
      have hden_pos : 0 < |ρ₀| * δ₀ := mul_pos (abs_pos.mpr hρ₀) hδ₀
      have hden_le : |ρ₀| * δ₀ ≤ |ρ₀| * |(U + τ • V).A.det| :=
        mul_le_mul_of_nonneg_left (hdet_bd τ hτ) (abs_nonneg _)
      have hnum : |U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)| ≤ |U.Y.m ⬝ᵥ n| + r₀ * |V.Y.m ⬝ᵥ n| := by
        calc
          |U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)|
            ≤ |U.Y.m ⬝ᵥ n| + |τ * (V.Y.m ⬝ᵥ n)| := abs_add_le _ _
          _ = |U.Y.m ⬝ᵥ n| + |τ| * |V.Y.m ⬝ᵥ n| := by rw [abs_mul]
          _ ≤ |U.Y.m ⬝ᵥ n| + r₀ * |V.Y.m ⬝ᵥ n| :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ (abs_nonneg _))
      calc
        (|ρ₀| * |(U + τ • V).A.det|)⁻¹ * |U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)|
          = |U.Y.m ⬝ᵥ n + τ * (V.Y.m ⬝ᵥ n)| / (|ρ₀| * |(U + τ • V).A.det|) := by rw [inv_mul_eq_div]
        _ ≤ (|U.Y.m ⬝ᵥ n| + r₀ * |V.Y.m ⬝ᵥ n|) / (|ρ₀| * δ₀) := by
            refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
            exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    rw [avgNormalVel_def, arithAvg_def, abs_mul, abs_of_pos (by norm_num)]
    calc
      (1 / 2 : ℝ) * |normalVel ρ₀ U n + normalVel ρ₀ (U + τ • V) n|
        ≤ (1 / 2 : ℝ) * (|normalVel ρ₀ U n| + |normalVel ρ₀ (U + τ • V) n|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ Vmax_avg := by simp only [Vmax_avg]; linarith
  have hVmax_avg : 0 ≤ Vmax_avg := by simp only [Vmax_avg]; positivity
  let CV : ℝ := ((1 / 2 : ℝ) * Vmax_avg * |V.A.det|) * wMin⁻¹ + C₀ * CP
  let CD : ℝ := (1 / 2 : ℝ) * (Cquad * (2 * wMin⁻¹) + |V.A.det| * CP * r₀ ^ 2)
  have hCquad_nn : 0 ≤ Cquad := by positivity
  refine ⟨CV, CD, by positivity, by positivity, fun τ lf hτ ↦ ?_⟩
  have hP_avg_bd : Real.sqrt (frobeniusNormSq ((1 / 2 : ℝ) •
      (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A)))) ≤ wMin⁻¹ := by
    rw [sqrt_frobeniusNormSq_smul, abs_of_pos (by norm_num)]
    have h0 := sqrt_frobeniusNormSq_add_le (cofactorProjector U.A)
      (cofactorProjector (U.A + τ • V.A))
    linarith [h0, hP0_bd, hP_bd τ hτ]
  have hV_bd :
      Real.sqrt (frobeniusNormSq (volumePathDefect ρ₀ U (U + τ • V) n)) ≤ CV * |τ| ^ 3 := by
    rw [(hident U (U + τ • V)).2, ReducedGPRState.add_A, ReducedGPRState.smul_A]
    have htri : Real.sqrt (frobeniusNormSq
        ((projResidualL ρ₀ U (U + τ • V) n + projResidualR ρ₀ U (U + τ • V) n) •
            ((1 / 2 : ℝ) • (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A))) +
          ((1 / 2 : ℝ) * (projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n)) •
            (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A))) ≤
        |projResidualL ρ₀ U (U + τ • V) n + projResidualR ρ₀ U (U + τ • V) n| *
            Real.sqrt (frobeniusNormSq ((1 / 2 : ℝ) •
              (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A)))) +
          |(1 / 2 : ℝ) * (projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n)| *
            Real.sqrt (frobeniusNormSq
              (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A)) := by
      have h0 := sqrt_frobeniusNormSq_add_le
        ((projResidualL ρ₀ U (U + τ • V) n + projResidualR ρ₀ U (U + τ • V) n) •
          ((1 / 2 : ℝ) • (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A))))
        (((1 / 2 : ℝ) * (projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n)) •
          (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A))
      rwa [sqrt_frobeniusNormSq_smul
          (projResidualL ρ₀ U (U + τ • V) n + projResidualR ρ₀ U (U + τ • V) n),
        sqrt_frobeniusNormSq_smul
          ((1 / 2 : ℝ) * (projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n))]
        at h0
    have hRsum : |projResidualL ρ₀ U (U + τ • V) n + projResidualR ρ₀ U (U + τ • V) n| ≤
        (1 / 2 : ℝ) * Vmax_avg * |V.A.det| * |τ| ^ 3 := by
      rw [(hident U (U + τ • V)).1, ReducedGPRState.add_A, ReducedGPRState.smul_A, hd_eq,
        abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
      calc
        (1 / 2 : ℝ) * |avgNormalVel ρ₀ U (U + τ • V) n| * (|τ| ^ 3 * |V.A.det|)
          ≤ (1 / 2 : ℝ) * Vmax_avg * (|τ| ^ 3 * |V.A.det|) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (hvn_avg_bd τ hτ) (by norm_num)
        _ = (1 / 2 : ℝ) * Vmax_avg * |V.A.det| * |τ| ^ 3 := by ring
    have hRdiff :
        |(1 / 2 : ℝ) * (projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n)| ≤
          C₀ * τ ^ 2 := by
      rcases hR_bd τ hτ with ⟨hRL, hRR⟩
      rw [abs_mul, abs_of_pos (by norm_num)]
      have hsub : |projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n| ≤
          2 * (C₀ * τ ^ 2) := by
        linarith [abs_sub (projResidualR ρ₀ U (U + τ • V) n) (projResidualL ρ₀ U (U + τ • V) n)]
      linarith
    have ht1 : |projResidualL ρ₀ U (U + τ • V) n + projResidualR ρ₀ U (U + τ • V) n| *
        Real.sqrt (frobeniusNormSq ((1 / 2 : ℝ) •
          (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A)))) ≤
        (((1 / 2 : ℝ) * Vmax_avg * |V.A.det|) * wMin⁻¹) * |τ| ^ 3 := by
      calc
        _ ≤ ((1 / 2 : ℝ) * Vmax_avg * |V.A.det| * |τ| ^ 3) * wMin⁻¹ :=
            mul_le_mul hRsum hP_avg_bd (Real.sqrt_nonneg _) (by positivity)
        _ = (((1 / 2 : ℝ) * Vmax_avg * |V.A.det|) * wMin⁻¹) * |τ| ^ 3 := by ring
    have ht2 :
        |(1 / 2 : ℝ) * (projResidualR ρ₀ U (U + τ • V) n - projResidualL ρ₀ U (U + τ • V) n)| *
            Real.sqrt (frobeniusNormSq
              (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A)) ≤
          (C₀ * CP) * |τ| ^ 3 := by
      calc
        _ ≤ (C₀ * τ ^ 2) * (CP * |τ|) :=
            mul_le_mul hRdiff (hP_diff_bd τ hτ) (Real.sqrt_nonneg _) (by positivity)
        _ = (C₀ * CP) * |τ| ^ 3 := by rw [← sq_abs, pow_succ]; ring
    calc
      _ ≤ _ := htri
      _ ≤ (((1 / 2 : ℝ) * Vmax_avg * |V.A.det|) * wMin⁻¹) * |τ| ^ 3 + (C₀ * CP) * |τ| ^ 3 :=
          add_le_add ht1 ht2
      _ = CV * |τ| ^ 3 := by simp only [CV]; ring
  have hD_bd : Real.sqrt (frobeniusNormSq (lfPathDefect lf U (U + τ • V))) ≤
      CD * |lf| * τ ^ 2 := by
    rw [(pathDefects_eq ρ₀ lf U (U + τ • V) n).2, sqrt_frobeniusNormSq_smul, abs_neg, abs_div,
      (abs_of_pos two_pos : |(2 : ℝ)| = 2)]
    change (|lf| / 2) * Real.sqrt (frobeniusNormSq
        (quadJumpPoly U.A (U.A + τ • V.A) •
            (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A)) +
          cubicJumpPoly U.A (U.A + τ • V.A) •
            (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A))) ≤ _
    have htri : Real.sqrt (frobeniusNormSq
        (quadJumpPoly U.A (U.A + τ • V.A) •
            (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A)) +
          cubicJumpPoly U.A (U.A + τ • V.A) •
            (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A))) ≤
        |quadJumpPoly U.A (U.A + τ • V.A)| *
            Real.sqrt (frobeniusNormSq
              (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A))) +
          |cubicJumpPoly U.A (U.A + τ • V.A)| *
            Real.sqrt (frobeniusNormSq
              (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A)) := by
      have h0 := sqrt_frobeniusNormSq_add_le
        (quadJumpPoly U.A (U.A + τ • V.A) •
          (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A)))
        (cubicJumpPoly U.A (U.A + τ • V.A) •
          (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A))
      rwa [sqrt_frobeniusNormSq_smul, sqrt_frobeniusNormSq_smul] at h0
    have hPsum : Real.sqrt (frobeniusNormSq
        (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A))) ≤ 2 * wMin⁻¹ := by
      have h0 := sqrt_frobeniusNormSq_add_le (cofactorProjector U.A)
        (cofactorProjector (U.A + τ • V.A))
      linarith [h0, hP0_bd, hP_bd τ hτ]
    have ht1 : |quadJumpPoly U.A (U.A + τ • V.A)| *
        Real.sqrt (frobeniusNormSq (cofactorProjector U.A + cofactorProjector (U.A + τ • V.A))) ≤
        (Cquad * (2 * wMin⁻¹)) * τ ^ 2 := by
      calc
        _ ≤ (Cquad * τ ^ 2) * (2 * wMin⁻¹) :=
            mul_le_mul (ha_bd τ hτ) hPsum (Real.sqrt_nonneg _) (by positivity)
        _ = (Cquad * (2 * wMin⁻¹)) * τ ^ 2 := by ring
    have ht2 : |cubicJumpPoly U.A (U.A + τ • V.A)| *
        Real.sqrt (frobeniusNormSq (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A)) ≤
        (|V.A.det| * CP * r₀ ^ 2) * τ ^ 2 := by
      have hd_abs : |cubicJumpPoly U.A (U.A + τ • V.A)| = |τ| ^ 3 * |V.A.det| := by
        rw [hd_eq, abs_mul, abs_pow]
      have hτ4 : |τ| ^ 3 * |τ| ≤ r₀ ^ 2 * τ ^ 2 := by
        have hsq : |τ| * |τ| ≤ r₀ * r₀ := mul_le_mul hτ hτ (abs_nonneg _) hr₀.le
        have hle : (|τ| * |τ|) * τ ^ 2 ≤ (r₀ * r₀) * τ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        calc
          |τ| ^ 3 * |τ| = (|τ| * |τ|) * τ ^ 2 := by rw [← sq_abs, pow_succ', sq]; ring
          _ ≤ (r₀ * r₀) * τ ^ 2 := hle
          _ = r₀ ^ 2 * τ ^ 2 := by rw [← sq]
      calc
        |cubicJumpPoly U.A (U.A + τ • V.A)| *
            Real.sqrt (frobeniusNormSq (cofactorProjector (U.A + τ • V.A) - cofactorProjector U.A))
          ≤ (|τ| ^ 3 * |V.A.det|) * (CP * |τ|) := by
              rw [hd_abs]
              exact mul_le_mul le_rfl (hP_diff_bd τ hτ) (Real.sqrt_nonneg _) (by positivity)
        _ = |V.A.det| * CP * (|τ| ^ 3 * |τ|) := by ring
        _ ≤ |V.A.det| * CP * (r₀ ^ 2 * τ ^ 2) :=
            mul_le_mul_of_nonneg_left hτ4 (by positivity)
        _ = (|V.A.det| * CP * r₀ ^ 2) * τ ^ 2 := by ring
    calc
      _ ≤ (|lf| / 2) * _ := mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ (|lf| / 2) * ((Cquad * (2 * wMin⁻¹)) * τ ^ 2 + (|V.A.det| * CP * r₀ ^ 2) * τ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = CD * |lf| * τ ^ 2 := by simp only [CD]; ring
  constructor
  · rw [← Real.sq_sqrt (frobeniusNormSq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hV_bd 2
  · rw [← Real.sq_sqrt (frobeniusNormSq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hD_bd 2

private theorem cofactor_smul3 (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (c • A).cofactor = c ^ 2 • A.cofactor := by
  rw [cofactor_eq_half_tensorCross, cofactor_eq_half_tensorCross, tensorCross_smul_left,
    tensorCross_smul_right]
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring

private theorem gramDet2_cofactor_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A.cofactor A.cofactor *
        frobeniusInner (c • A).cofactor (c • A).cofactor -
      frobeniusInner A.cofactor (c • A).cofactor ^ 2 = 0 := by
  rw [cofactor_smul3, frobeniusInner_smul_left, frobeniusInner_smul_right]
  ring

private theorem quadJumpPoly_smul_right (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadJumpPoly A (c • A) = 3 * (c ^ 2 - 1) * (c - 1) * A.det := by
  rw [quadJumpPoly_def, cofactor_smul3]
  have h1 : c ^ 2 • A.cofactor - A.cofactor = (c ^ 2 - 1) • A.cofactor := by
    ext i j; simp; ring
  have h2 : c • A - A = (c - 1) • A := by ext i j; simp; ring
  rw [h1, h2, frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_cofactor_self]
  ring

private theorem cubicJumpPoly_smul_right (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cubicJumpPoly A (c • A) = (c - 1) ^ 3 * A.det := by
  have h2 : c • A - A = (c - 1) • A := by ext i j; simp; ring
  rw [cubicJumpPoly_def, h2, Matrix.det_smul, Fintype.card_fin]

private theorem projResidual_smul_right (ρ₀ : ℝ) {UL UR : ReducedGPRState} {n : Fin 3 → ℝ}
    {c : ℝ} (hA : UR.A = c • UL.A) (hvn : normalVel ρ₀ UL n = normalVel ρ₀ UR n) :
    projResidualL ρ₀ UL UR n =
        (1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 2 * (c + 2) ∧
      projResidualR ρ₀ UL UR n =
        -(1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 2 * (2 * c + 1) ∧
      c ^ 2 * projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n =
        (1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 3 * (c ^ 2 + 3 * c + 1) := by
  have hj : jumpNormalVel ρ₀ UL UR n = 0 := by rw [jumpNormalVel_def, hvn, sub_self]
  have ha : avgNormalVel ρ₀ UL UR n = normalVel ρ₀ UL n := by
    rw [avgNormalVel_def, arithAvg_def, ← hvn]; ring
  have hL : projResidualL ρ₀ UL UR n =
      (1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 2 * (c + 2) := by
    rw [projResidualL_eq, hj, ha, hA, quadJumpPoly_smul_right, cubicJumpPoly_smul_right]; ring
  have hR : projResidualR ρ₀ UL UR n =
      -(1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 2 * (2 * c + 1) := by
    rw [projResidualR_eq, hj, ha, hA, quadJumpPoly_smul_right, cubicJumpPoly_smul_right]; ring
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR]; ring

private theorem zeroSum_companion_iff (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ)
    (δ : Matrix (Fin 3) (Fin 3) ℝ) :
    let HM := baselineFluctAMinus ρ₀ UL UR n + δ
    let HP := baselineFluctAPlus ρ₀ UL UR n - δ
    (HM + HP - straightPathJumpA ρ₀ UL UR n = 0) ∧
      (frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP =
          physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
            physDetFlux UL.A (recoveredVelocity ρ₀ UL) n ↔
        frobeniusInner (UR.A.cofactor - UL.A.cofactor) δ =
          -(projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n)) := by
  intro HM HP
  refine ⟨by dsimp only [HM, HP]; rw [← baselineFluctA_add ρ₀ UL UR n]; abel, ?_⟩
  have hinner : frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP =
      (frobeniusInner UL.A.cofactor (baselineFluctAMinus ρ₀ UL UR n) +
        frobeniusInner UR.A.cofactor (baselineFluctAPlus ρ₀ UL UR n)) -
        frobeniusInner (UR.A.cofactor - UL.A.cofactor) δ := by
    dsimp only [HM, HP]
    rw [frobeniusInner_add_right, frobeniusInner_sub_right, frobeniusInner_sub_left]; ring
  have hres : projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n =
      (physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
        physDetFlux UL.A (recoveredVelocity ρ₀ UL) n) -
        (frobeniusInner UL.A.cofactor (baselineFluctAMinus ρ₀ UL UR n) +
          frobeniusInner UR.A.cofactor (baselineFluctAPlus ρ₀ UL UR n)) := by
    rw [projResidualL_def, projResidualR_def, baselineDetCandL_def, baselineDetCandR_def]; ring
  rw [hinner, hres]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem gcFluct_inner_eq (ρ₀ : ℝ) {UL UR : ReducedGPRState}
    (hgL : UL.A.det ≠ 0) (hgR : UR.A.det ≠ 0) (n : Fin 3 → ℝ) :
    frobeniusInner UL.A.cofactor (gcFluctAMinus ρ₀ UL UR n) =
        targetDetFlux ρ₀ UL UR n - physDetFlux UL.A (recoveredVelocity ρ₀ UL) n ∧
      frobeniusInner UR.A.cofactor (gcFluctAPlus ρ₀ UL UR n) =
        physDetFlux UR.A (recoveredVelocity ρ₀ UR) n - targetDetFlux ρ₀ UL UR n := by
  refine ⟨?_, ?_⟩
  · rw [gcFluctAMinus_def, frobeniusInner_add_right, frobeniusInner_smul_right,
      frobeniusInner_cofactor_cofactorProjector hgL, mul_one, projResidualL_def,
      baselineDetCandL_def]; ring
  · rw [gcFluctAPlus_def, frobeniusInner_add_right, frobeniusInner_smul_right,
      frobeniusInner_cofactor_cofactorProjector hgR, mul_one, projResidualR_def,
      baselineDetCandR_def]; ring

private theorem zeroSum_defectCancel_companion_iff (ρ₀ : ℝ) {UL UR : ReducedGPRState}
    (hgL : UL.A.det ≠ 0) (hgR : UR.A.det ≠ 0) (n : Fin 3 → ℝ)
    (η : Matrix (Fin 3) (Fin 3) ℝ) :
    let HM := gcFluctAMinus ρ₀ UL UR n - (1 / 2 : ℝ) • volumePathDefect ρ₀ UL UR n + η
    let HP := gcFluctAPlus ρ₀ UL UR n - (1 / 2 : ℝ) • volumePathDefect ρ₀ UL UR n - η
    (HM + HP - straightPathJumpA ρ₀ UL UR n = 0) ∧
      (frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP =
          physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
            physDetFlux UL.A (recoveredVelocity ρ₀ UL) n ↔
        frobeniusInner (UR.A.cofactor - UL.A.cofactor) η =
          -(1 / 2 : ℝ) *
            frobeniusInner (UL.A.cofactor + UR.A.cofactor) (volumePathDefect ρ₀ UL UR n)) := by
  intro HM HP
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [HM, HP, volumePathDefect_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · rcases gcFluct_inner_eq ρ₀ hgL hgR n with ⟨hgcL, hgcR⟩
    have hinner : frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP =
        (physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
          physDetFlux UL.A (recoveredVelocity ρ₀ UL) n) -
          (1 / 2 : ℝ) *
            frobeniusInner (UL.A.cofactor + UR.A.cofactor) (volumePathDefect ρ₀ UL UR n) -
          frobeniusInner (UR.A.cofactor - UL.A.cofactor) η := by
      dsimp only [HM, HP]
      rw [frobeniusInner_add_right, frobeniusInner_sub_right, frobeniusInner_smul_right,
        frobeniusInner_sub_right, frobeniusInner_sub_right, frobeniusInner_smul_right,
        frobeniusInner_add_left, frobeniusInner_sub_left, hgcL, hgcR]; ring
    rw [hinner]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem exists_zeroSum_endpoint_flux_iff (ρ₀ : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) :
    (∃ δ : Matrix (Fin 3) (Fin 3) ℝ,
      frobeniusInner UL.A.cofactor δ = projResidualL ρ₀ UL UR n ∧
      frobeniusInner UR.A.cofactor (-δ) = projResidualR ρ₀ UL UR n) ↔
    (∃ HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ,
      HMinus + HPlus - straightPathJumpA ρ₀ UL UR n = 0 ∧
      physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
        frobeniusInner UL.A.cofactor HMinus = targetDetFlux ρ₀ UL UR n ∧
      physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
        frobeniusInner UR.A.cofactor HPlus = targetDetFlux ρ₀ UL UR n) := by
  have hpt : ∀ δ : Matrix (Fin 3) (Fin 3) ℝ,
      (baselineFluctAMinus ρ₀ UL UR n + δ) + (baselineFluctAPlus ρ₀ UL UR n - δ) -
          straightPathJumpA ρ₀ UL UR n = 0 ∧
        (physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
            frobeniusInner UL.A.cofactor (baselineFluctAMinus ρ₀ UL UR n + δ) =
            targetDetFlux ρ₀ UL UR n ↔
          frobeniusInner UL.A.cofactor δ = projResidualL ρ₀ UL UR n) ∧
        (physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
            frobeniusInner UR.A.cofactor (baselineFluctAPlus ρ₀ UL UR n - δ) =
            targetDetFlux ρ₀ UL UR n ↔
          frobeniusInner UR.A.cofactor (-δ) = projResidualR ρ₀ UL UR n) := by
    intro δ
    refine ⟨by rw [← baselineFluctA_add ρ₀ UL UR n]; abel, ?_, ?_⟩
    · rw [frobeniusInner_add_right, projResidualL_def, baselineDetCandL_def]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [frobeniusInner_sub_right, frobeniusInner_neg_right, projResidualR_def,
        baselineDetCandR_def]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨δ, hL, hR⟩
    exact ⟨_, _, (hpt δ).1, (hpt δ).2.1.mpr hL, (hpt δ).2.2.mpr hR⟩
  · rintro ⟨HMinus, HPlus, hsum, hL, hR⟩
    let δ : Matrix (Fin 3) (Fin 3) ℝ := HMinus - baselineFluctAMinus ρ₀ UL UR n
    have hHM : HMinus = baselineFluctAMinus ρ₀ UL UR n + δ := by dsimp [δ]; abel
    have hHP : HPlus = baselineFluctAPlus ρ₀ UL UR n - δ := by
      have hs : HMinus + HPlus =
          baselineFluctAMinus ρ₀ UL UR n + baselineFluctAPlus ρ₀ UL UR n := by
        rw [baselineFluctA_add]; exact sub_eq_zero.mp hsum
      calc
        HPlus = (HMinus + HPlus) - HMinus := by abel
        _ = (baselineFluctAMinus ρ₀ UL UR n + baselineFluctAPlus ρ₀ UL UR n) -
              (baselineFluctAMinus ρ₀ UL UR n + δ) := by rw [hs, hHM]
        _ = baselineFluctAPlus ρ₀ UL UR n - δ := by abel
    rw [hHM] at hL; rw [hHP] at hR
    exact ⟨δ, (hpt δ).2.1.mp hL, (hpt δ).2.2.mp hR⟩

private theorem exists_defectCancel_endpoint_flux_iff (ρ₀ : ℝ) {UL UR : ReducedGPRState}
    (hgL : UL.A.det ≠ 0) (hgR : UR.A.det ≠ 0) (n : Fin 3 → ℝ) :
    (∃ ηMinus ηPlus : Matrix (Fin 3) (Fin 3) ℝ,
      ηMinus + ηPlus = -volumePathDefect ρ₀ UL UR n ∧
      frobeniusInner UL.A.cofactor ηMinus = 0 ∧
      frobeniusInner UR.A.cofactor ηPlus = 0) ↔
    (∃ HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ,
      HMinus + HPlus - straightPathJumpA ρ₀ UL UR n = 0 ∧
      physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
        frobeniusInner UL.A.cofactor HMinus = targetDetFlux ρ₀ UL UR n ∧
      physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
        frobeniusInner UR.A.cofactor HPlus = targetDetFlux ρ₀ UL UR n) := by
  rcases gcFluct_inner_eq ρ₀ hgL hgR n with ⟨hgcL, hgcR⟩
  constructor
  · rintro ⟨ηMinus, ηPlus, hsum, hL, hR⟩
    refine ⟨gcFluctAMinus ρ₀ UL UR n + ηMinus, gcFluctAPlus ρ₀ UL UR n + ηPlus, ?_, ?_, ?_⟩
    · calc
        (gcFluctAMinus ρ₀ UL UR n + ηMinus) + (gcFluctAPlus ρ₀ UL UR n + ηPlus) -
            straightPathJumpA ρ₀ UL UR n
          = volumePathDefect ρ₀ UL UR n + (ηMinus + ηPlus) := by
              rw [volumePathDefect_def]; abel
        _ = 0 := by rw [hsum, add_neg_cancel]
    · rw [frobeniusInner_add_right, hgcL, hL]; ring
    · rw [frobeniusInner_add_right, hgcR, hR]; ring
  · rintro ⟨HMinus, HPlus, hsum, hL, hR⟩
    refine ⟨HMinus - gcFluctAMinus ρ₀ UL UR n, HPlus - gcFluctAPlus ρ₀ UL UR n, ?_, ?_, ?_⟩
    · have hs : HMinus + HPlus = straightPathJumpA ρ₀ UL UR n := sub_eq_zero.mp hsum
      calc
        (HMinus - gcFluctAMinus ρ₀ UL UR n) + (HPlus - gcFluctAPlus ρ₀ UL UR n)
          = (HMinus + HPlus) - (gcFluctAMinus ρ₀ UL UR n + gcFluctAPlus ρ₀ UL UR n) := by abel
        _ = -volumePathDefect ρ₀ UL UR n := by rw [hs, volumePathDefect_def]; abel
    · rw [frobeniusInner_sub_right, hgcL]; linarith
    · rw [frobeniusInner_sub_right, hgcR]; linarith

/-- **Path-sum consistency versus algebraic regularity**
(Remark 3.2, `\ref{rem:G-path-regularity}`):
1. *Direct zero-sum companion projection and equal-state degeneracy*: enforcing zero path-sum
   defect `H^- + H^+ - \mathcal{J}_A^{\mathrm{lin}} = 0` (`H^- = \mathcal{H}_{A,0}^- + \delta`,
   `H^+ = \mathcal{H}_{A,0}^+ - \delta`, or symmetric cancellation of `\mathcal{P}_A^{V,G}`)
   together with Tadmor's two-state companion identity `w_L : H^- + w_R : H^+ = h_R - h_L` reduces
   to the single hyperplane constraint with normal `C = \Delta w = w_R - w_L` (`UR.A.cofactor -
   UL.A.cofactor`), whose minimum-Frobenius-norm projection `frobeniusMinProj C X_0 b` divides by
   `frobeniusNormSq (UR.A.cofactor - UL.A.cofactor)` and degenerates at `UR.A = UL.A`.
2. *Rank-1 Gram singularity and infeasibility of simultaneous path-sum and endpoint density-flux
   constraints*: enforcing BOTH zero path-sum defect and both endpoint density-flux constraints
   (`w_L : \delta = R_L^G` and `w_R : (-\delta) = R_R^G`, equivalently zero-defect endpoint
   modifications) yields a `2 × 2` Gram determinant `(w_L : w_L)(w_R : w_R) - (w_L : w_R)^2 = 0`
   along every scaling ray `UR.A = c • UL.A`, where `(c^2 • w_L) : \delta = c^2 R_L^G` and
   `c^2 R_L^G + R_R^G = \frac{1}{2} v_n (\det A_L) (c - 1)^3 (c^2 + 3c + 1) \ne 0`, rendering
   the combined system infeasible whenever `\det A_L > 0`, `c > 0`, `c \ne 1`, and
   `v_{n,L} = v_{n,R} \ne 0` (a jointly satisfiable regime whenever `\rho_0 \ne 0` and
   `n \ne 0`). -/
theorem rem_G_path_regularity (ρ₀ : ℝ) :
    ((∀ (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) (δ : Matrix (Fin 3) (Fin 3) ℝ),
        let HM := baselineFluctAMinus ρ₀ UL UR n + δ
        let HP := baselineFluctAPlus ρ₀ UL UR n - δ
        (HM + HP - straightPathJumpA ρ₀ UL UR n = 0) ∧
          (frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP =
              physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
                physDetFlux UL.A (recoveredVelocity ρ₀ UL) n ↔
            frobeniusInner (UR.A.cofactor - UL.A.cofactor) δ =
              -(projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n)) ∧
          -(projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n) =
            (1 / 2 : ℝ) * avgNormalVel ρ₀ UL UR n * cubicJumpPoly UL.A UR.A) ∧
      (∀ {UL UR : ReducedGPRState}, UL.A.det ≠ 0 → UR.A.det ≠ 0 →
        ∀ (n : Fin 3 → ℝ) (η : Matrix (Fin 3) (Fin 3) ℝ),
          let HM := gcFluctAMinus ρ₀ UL UR n - (1 / 2 : ℝ) • volumePathDefect ρ₀ UL UR n + η
          let HP := gcFluctAPlus ρ₀ UL UR n - (1 / 2 : ℝ) • volumePathDefect ρ₀ UL UR n - η
          (HM + HP - straightPathJumpA ρ₀ UL UR n = 0) ∧
            (frobeniusInner UL.A.cofactor HM + frobeniusInner UR.A.cofactor HP =
                physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
                  physDetFlux UL.A (recoveredVelocity ρ₀ UL) n ↔
              frobeniusInner (UR.A.cofactor - UL.A.cofactor) η =
                -(1 / 2 : ℝ) *
                  frobeniusInner (UL.A.cofactor + UR.A.cofactor)
                    (volumePathDefect ρ₀ UL UR n))) ∧
      (∀ (UL UR : ReducedGPRState) (X₀ : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ),
        frobeniusMinProj (UR.A.cofactor - UL.A.cofactor) X₀ b =
          X₀ + ((b - frobeniusInner (UR.A.cofactor - UL.A.cofactor) X₀) /
            frobeniusNormSq (UR.A.cofactor - UL.A.cofactor)) •
              (UR.A.cofactor - UL.A.cofactor)) ∧
      (∀ (UL UR : ReducedGPRState) (n : Fin 3 → ℝ),
        UR.A.cofactor ≠ UL.A.cofactor →
          let C := UR.A.cofactor - UL.A.cofactor
          let b := -(projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n)
          let δStar := frobeniusMinProj C 0 b
          frobeniusInner C δStar = b ∧
            ∀ δ : Matrix (Fin 3) (Fin 3) ℝ,
              frobeniusInner C δ = b → frobeniusNormSq δStar ≤ frobeniusNormSq δ) ∧
      (∀ UL UR : ReducedGPRState,
        UR.A = UL.A →
          UR.A.cofactor - UL.A.cofactor = 0 ∧
            frobeniusNormSq (UR.A.cofactor - UL.A.cofactor) = 0)) ∧
    ((∀ (UL UR : ReducedGPRState) (n : Fin 3 → ℝ),
        (∃ δ : Matrix (Fin 3) (Fin 3) ℝ,
          frobeniusInner UL.A.cofactor δ = projResidualL ρ₀ UL UR n ∧
          frobeniusInner UR.A.cofactor (-δ) = projResidualR ρ₀ UL UR n) ↔
        (∃ HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ,
          HMinus + HPlus - straightPathJumpA ρ₀ UL UR n = 0 ∧
          physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
            frobeniusInner UL.A.cofactor HMinus = targetDetFlux ρ₀ UL UR n ∧
          physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
            frobeniusInner UR.A.cofactor HPlus = targetDetFlux ρ₀ UL UR n)) ∧
      (∀ {UL UR : ReducedGPRState}, UL.A.det ≠ 0 → UR.A.det ≠ 0 → ∀ n : Fin 3 → ℝ,
        (∃ ηMinus ηPlus : Matrix (Fin 3) (Fin 3) ℝ,
          ηMinus + ηPlus = -volumePathDefect ρ₀ UL UR n ∧
          frobeniusInner UL.A.cofactor ηMinus = 0 ∧
          frobeniusInner UR.A.cofactor ηPlus = 0) ↔
        (∃ HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ,
          HMinus + HPlus - straightPathJumpA ρ₀ UL UR n = 0 ∧
          physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
            frobeniusInner UL.A.cofactor HMinus = targetDetFlux ρ₀ UL UR n ∧
          physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
            frobeniusInner UR.A.cofactor HPlus = targetDetFlux ρ₀ UL UR n)) ∧
      (∀ (UL UR : ReducedGPRState) (c : ℝ),
        UR.A = c • UL.A →
          UR.A.cofactor = c ^ 2 • UL.A.cofactor ∧
            frobeniusInner UL.A.cofactor UL.A.cofactor *
                frobeniusInner UR.A.cofactor UR.A.cofactor -
              frobeniusInner UL.A.cofactor UR.A.cofactor ^ 2 = 0 ∧
            frobeniusNormSq UL.A.cofactor * frobeniusNormSq UR.A.cofactor -
              frobeniusInner UL.A.cofactor UR.A.cofactor ^ 2 = 0) ∧
      (∀ (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) (c : ℝ),
        UR.A = c • UL.A →
        normalVel ρ₀ UL n = normalVel ρ₀ UR n →
          (∀ δ : Matrix (Fin 3) (Fin 3) ℝ,
            frobeniusInner UL.A.cofactor δ = projResidualL ρ₀ UL UR n →
              frobeniusInner (c ^ 2 • UL.A.cofactor) δ = c ^ 2 * projResidualL ρ₀ UL UR n) ∧
          projResidualL ρ₀ UL UR n =
            (1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 2 * (c + 2) ∧
          projResidualR ρ₀ UL UR n =
            -(1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 2 * (2 * c + 1) ∧
          c ^ 2 * projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n =
            (1 / 2 : ℝ) * normalVel ρ₀ UL n * UL.A.det * (c - 1) ^ 3 * (c ^ 2 + 3 * c + 1)) ∧
      (∀ (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) (c : ℝ),
        UR.A = c • UL.A →
        0 < UL.A.det →
        0 < c →
        c ≠ 1 →
        normalVel ρ₀ UL n = normalVel ρ₀ UR n →
        normalVel ρ₀ UL n ≠ 0 →
          c ^ 2 * projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n ≠ 0 ∧
          (¬ ∃ δ : Matrix (Fin 3) (Fin 3) ℝ,
            frobeniusInner UL.A.cofactor δ = projResidualL ρ₀ UL UR n ∧
            frobeniusInner UR.A.cofactor (-δ) = projResidualR ρ₀ UL UR n) ∧
          (¬ ∃ HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ,
            HMinus + HPlus - straightPathJumpA ρ₀ UL UR n = 0 ∧
            physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
              frobeniusInner UL.A.cofactor HMinus = targetDetFlux ρ₀ UL UR n ∧
            physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
              frobeniusInner UR.A.cofactor HPlus = targetDetFlux ρ₀ UL UR n) ∧
          (¬ ∃ ηMinus ηPlus : Matrix (Fin 3) (Fin 3) ℝ,
            ηMinus + ηPlus = -volumePathDefect ρ₀ UL UR n ∧
            frobeniusInner UL.A.cofactor ηMinus = 0 ∧
            frobeniusInner UR.A.cofactor ηPlus = 0)) ∧
      (∀ n : Fin 3 → ℝ, ρ₀ ≠ 0 → n ≠ 0 →
        ∃ UL UR : ReducedGPRState, ∃ c : ℝ,
          UR.A = c • UL.A ∧ 0 < UL.A.det ∧ 0 < UR.A.det ∧ 0 < c ∧ c ≠ 1 ∧
            normalVel ρ₀ UL n = normalVel ρ₀ UR n ∧ normalVel ρ₀ UL n ≠ 0)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro UL UR n δ
    rcases zeroSum_companion_iff ρ₀ UL UR n δ with ⟨hsum, hcomp⟩
    refine ⟨hsum, hcomp, ?_⟩
    rw [projResidualL_def, projResidualR_def]
    linarith [baselineDetDefect_eq ρ₀ UL UR n]
  · intro UL UR hgL hgR n η
    exact zeroSum_defectCancel_companion_iff ρ₀ hgL hgR n η
  · intro UL UR X₀ b
    rw [frobeniusMinProj_def, frobeniusNormSq_def]
  · intro UL UR n hC C b δStar
    rcases frobeniusMinProj_unique_minimizer (sub_ne_zero.mpr hC) 0 b with ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun δ hδ ↦ ?_⟩
    have hle := (hmin δ hδ).1
    have h0 : ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
        (1 / 2 : ℝ) * frobeniusNormSq (X - 0) = (1 / 2 : ℝ) * frobeniusNormSq X := fun X ↦ by
      rw [sub_zero]
    rw [h0, h0] at hle; linarith
  · intro UL UR hA
    rw [hA, sub_self]; exact ⟨rfl, frobeniusNormSq_zero⟩
  · intro UL UR n
    exact exists_zeroSum_endpoint_flux_iff ρ₀ UL UR n
  · intro UL UR hgL hgR n
    exact exists_defectCancel_endpoint_flux_iff ρ₀ hgL hgR n
  · intro UL UR c hA
    rw [hA]
    refine ⟨cofactor_smul3 c UL.A, gramDet2_cofactor_smul c UL.A, ?_⟩
    simpa only [frobeniusNormSq_def] using gramDet2_cofactor_smul c UL.A
  · intro UL UR n c hA hvn
    exact ⟨fun δ hδ ↦ by rw [frobeniusInner_smul_left, hδ],
      projResidual_smul_right ρ₀ hA hvn⟩
  · intro UL UR n c hA hgL hc_pos hc_ne hvn_eq hvn_ne
    have hres := (projResidual_smul_right ρ₀ hA hvn_eq).2.2
    have hne : c ^ 2 * projResidualL ρ₀ UL UR n + projResidualR ρ₀ UL UR n ≠ 0 := by
      rw [hres]
      have hpoly : c ^ 2 + 3 * c + 1 ≠ 0 := by nlinarith [sq_nonneg c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hvn_ne) hgL.ne')
        (pow_ne_zero 3 (sub_ne_zero.mpr hc_ne))) hpoly
    have hno_delta : ¬ ∃ δ : Matrix (Fin 3) (Fin 3) ℝ,
        frobeniusInner UL.A.cofactor δ = projResidualL ρ₀ UL UR n ∧
        frobeniusInner UR.A.cofactor (-δ) = projResidualR ρ₀ UL UR n := by
      rintro ⟨δ, hL, hR⟩
      have hcL : frobeniusInner (c ^ 2 • UL.A.cofactor) δ =
          c ^ 2 * projResidualL ρ₀ UL UR n := by rw [frobeniusInner_smul_left, hL]
      have hcR : frobeniusInner UR.A.cofactor (-δ) = -(c ^ 2 * projResidualL ρ₀ UL UR n) := by
        rw [hA, cofactor_smul3, frobeniusInner_neg_right, hcL]
      exact hne (by linarith)
    have hno_H : ¬ ∃ HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ,
        HMinus + HPlus - straightPathJumpA ρ₀ UL UR n = 0 ∧
        physDetFlux UL.A (recoveredVelocity ρ₀ UL) n +
          frobeniusInner UL.A.cofactor HMinus = targetDetFlux ρ₀ UL UR n ∧
        physDetFlux UR.A (recoveredVelocity ρ₀ UR) n -
          frobeniusInner UR.A.cofactor HPlus = targetDetFlux ρ₀ UL UR n := by
      rw [← exists_zeroSum_endpoint_flux_iff]; exact hno_delta
    have hgR : UR.A.det ≠ 0 := by
      rw [hA, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero 3 hc_pos.ne') hgL.ne'
    have hno_eta : ¬ ∃ ηMinus ηPlus : Matrix (Fin 3) (Fin 3) ℝ,
        ηMinus + ηPlus = -volumePathDefect ρ₀ UL UR n ∧
        frobeniusInner UL.A.cofactor ηMinus = 0 ∧
        frobeniusInner UR.A.cofactor ηPlus = 0 := by
      rw [exists_defectCancel_endpoint_flux_iff ρ₀ hgL.ne' hgR n]; exact hno_H
    exact ⟨hne, hno_delta, hno_H, hno_eta⟩
  · intro n hρ₀ hn
    have hnn : n ⬝ᵥ n ≠ 0 := by
      intro hdot
      have hsum : (∑ i : Fin 3, n i ^ 2) = 0 := by simpa [dotProduct, sq] using hdot
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (n i)).mp hsum
      exact hn (funext fun i ↦ sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))
    let UL : ReducedGPRState := ⟨⟨ρ₀ • n, 0⟩, (1 : Matrix (Fin 3) (Fin 3) ℝ), 0⟩
    let UR : ReducedGPRState :=
      ⟨⟨(8 * ρ₀) • n, 0⟩, (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), 0⟩
    have hdetL : UL.A.det = 1 := Matrix.det_one
    have hdetR : UR.A.det = 8 := by
      change ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
    have hvnL : normalVel ρ₀ UL n = n ⬝ᵥ n := by
      rw [normalVel_def, recoveredVelocity_def, recoveredDensity_def]
      change (ρ₀ * UL.A.det)⁻¹ • (ρ₀ • n) ⬝ᵥ n = n ⬝ᵥ n
      rw [hdetL, mul_one, smul_smul, inv_mul_cancel₀ hρ₀, one_smul]
    have hvnR : normalVel ρ₀ UR n = n ⬝ᵥ n := by
      rw [normalVel_def, recoveredVelocity_def, recoveredDensity_def]
      change (ρ₀ * UR.A.det)⁻¹ • ((8 * ρ₀) • n) ⬝ᵥ n = n ⬝ᵥ n
      have h8ρ : ρ₀ * UR.A.det = 8 * ρ₀ := by rw [hdetR]; ring
      rw [h8ρ, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hρ₀), one_smul]
    refine ⟨UL, UR, 2, rfl, by linarith, by linarith, by norm_num, by norm_num,
      hvnL.trans hvnR.symm, ?_⟩
    rw [hvnL]; exact hnn

end PathDefects

end Papers.arxiv_2610_34755

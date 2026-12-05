module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxin Lu, Jiwei Jia, Young Ju Lee,
   "Beyond binary scission: a generalized three-species cascade breakage model for wormlike
   micellar solutions", arXiv:2606.31059 (v1), https://arxiv.org/abs/2606.31059v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Species Cascade Breakage Model: Kinematics, Kinetics, and Non-Dimensionalization

This module formalizes the tensor kinematics, stoichiometric mass conservation, species flux
non-dimensionalization, timescale relations, constitutive coefficients, flow-enhanced scission
rates, and homogeneous mass conservation of the three-species cascade breakage model in
Rongxin Lu, Jiwei Jia, and Young Ju Lee, *Beyond binary scission: a generalized three-species
cascade breakage model for wormlike micellar solutions* (`arXiv:2606.31059v1`, Section 2).

## Main declarations

- `rateOfStrain`, `upperConvected`, `simpleShearGrad`, `frobInner_rateOfStrain_simpleShear`:
  rate-of-strain and upper-convected derivative on `Matrix (Fin 3) (Fin 3) ℝ`, reusing
  `Matrix.frobInner` for Frobenius double contraction.
- `dimReactionRates`, `total_mass_reaction_rate`, `stoichiometric_mass_conservation_iff`:
  dimensional reaction source/sink terms and exact mass balance criterion `p * α + β = p * q`.
- `nondim_flux_coefficients`, `lamEff_relation`: verification of the dimensionless diffusion and
  stress-migration coefficients in Eqs. (4a–c) and the effective relaxation time identity
  `λ_eff⁻¹ = λ_A⁻¹ + c'_{4,eq}`.
- `CascadeCoefficients`: dimensionless constitutive coefficients of the three-species model.
- `scissionRateB`, `scissionRateA`, `micellarStress`, `extraStress`, `viscometricStress`:
  flow-enhanced scission rates (Eqs. 6a–b) and dimensionless stress tensors.
- `homogeneous_mass_balance_rate`, `homogeneous_mass_conserved`: conservation of total
  dimensionless micellar mass `p q n_A + p n_B + n_C` along homogeneous trajectories.

## Source correspondence

- `PR-manuscript.tex` (`\label{sec-math}`, Eq. (1)–(6),
  lines 138–256)
- `species_conversion.png` (`\label{fig:species_conversion}`,
  lines 140–145)
-/

namespace Papers.arxiv_2606_31059

open Matrix Set

public section

/-- Rate-of-strain tensor `γ̇ = ∇v + (∇v)ᵀ` associated with a velocity gradient `∇v`. -/
def rateOfStrain (gradV : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gradV + gradVᵀ

lemma rateOfStrain_def (gradV : Matrix (Fin 3) (Fin 3) ℝ) :
    rateOfStrain gradV = gradV + gradVᵀ := by
  unfold rateOfStrain; rfl

@[simp]
lemma rateOfStrain_apply (gradV : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rateOfStrain gradV i j = gradV i j + gradV j i := by
  unfold rateOfStrain; rfl

@[simp]
lemma rateOfStrain_zero : rateOfStrain 0 = 0 := by
  ext i j; simp

/-- Upper-convected time derivative `M_{(1)} = dM/dt - (∇v)ᵀ M - M (∇v)` of a conformation
tensor `M` with material time derivative `dMdt` in a flow with velocity gradient `∇v`
(`PR-manuscript.tex`, line 208). -/
def upperConvected (dMdt gradV M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dMdt - gradVᵀ * M - M * gradV

lemma upperConvected_def (dMdt gradV M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected dMdt gradV M = dMdt - gradVᵀ * M - M * gradV := by
  unfold upperConvected; rfl

@[simp]
lemma upperConvected_apply (dMdt gradV M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    upperConvected dMdt gradV M i j =
      dMdt i j - ∑ k : Fin 3, gradV k i * M k j - ∑ k : Fin 3, M i k * gradV k j := by
  simp [upperConvected, Matrix.mul_apply]

@[simp]
lemma upperConvected_zero_gradV (dMdt M : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvected dMdt 0 M = dMdt := by
  simp [upperConvected]

/-- Simple shear velocity gradient `(∇v)_{0,1} = γ̇` (indices `0 = r, 1 = θ, 2 = z`). -/
def simpleShearGrad (gdot : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then gdot else 0

lemma simpleShearGrad_def (gdot : ℝ) :
    simpleShearGrad gdot = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then gdot else 0 := by
  unfold simpleShearGrad; rfl

@[simp]
lemma simpleShearGrad_apply (gdot : ℝ) (i j : Fin 3) :
    simpleShearGrad gdot i j = if i = 0 ∧ j = 1 then gdot else 0 := by
  unfold simpleShearGrad; rfl

@[simp]
lemma simpleShearGrad_zero : simpleShearGrad 0 = 0 := by
  ext i j; simp

@[simp]
lemma frobInner_rateOfStrain_simpleShear (gdot : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.frobInner (rateOfStrain (simpleShearGrad gdot)) M = gdot * (M 0 1 + M 1 0) := by
  rw [Matrix.frobInner_eq_sum]
  simp only [rateOfStrain_apply, simpleShearGrad_apply, Fin.sum_univ_three]
  norm_num
  ring

/-! ### Stoichiometric Mass Balance and Non-Dimensionalization (Section 2, Eqs. (1)–(4)) -/

/-- Net dimensional reaction source/sink terms `(R_A', R_B', R_C')` for the number densities
`(n_A', n_B', n_C')` under the cascade pathways `B → p C` (`c_1'`), `q B → A` (`c_2'`),
`p C → B` (`c_3'`), and `A → α B + β C` (`c_4'`) (`PR-manuscript.tex`, Eqs. (2a–c),
lines 191–193). -/
noncomputable def dimReactionRates (p q : ℕ) (α β c1' c2' c3' c4' nA' nB' nC' : ℝ) :
    ℝ × ℝ × ℝ :=
  (c2' * nB' ^ q / (Nat.factorial q : ℝ) - c4' * nA',
   -c1' * nB' - c2' * nB' ^ q / (Nat.factorial (q - 1) : ℝ)
     + c3' * nC' ^ p / (Nat.factorial p : ℝ) + α * c4' * nA',
   (p : ℝ) * c1' * nB' - c3' * nC' ^ p / (Nat.factorial (p - 1) : ℝ) + β * c4' * nA')

lemma dimReactionRates_def (p q : ℕ) (α β c1' c2' c3' c4' nA' nB' nC' : ℝ) :
    dimReactionRates p q α β c1' c2' c3' c4' nA' nB' nC' =
      (c2' * nB' ^ q / (Nat.factorial q : ℝ) - c4' * nA',
       -c1' * nB' - c2' * nB' ^ q / (Nat.factorial (q - 1) : ℝ)
         + c3' * nC' ^ p / (Nat.factorial p : ℝ) + α * c4' * nA',
       (p : ℝ) * c1' * nB' - c3' * nC' ^ p / (Nat.factorial (p - 1) : ℝ) + β * c4' * nA') := by
  unfold dimReactionRates; rfl

/-- Total dimensional mass reaction rate `2 p q m R_A' + 2 p m R_B' + 2 m R_C'` given unit chain
mass `2 m` and mass densities `ρ_A' = 2 p q m n_A'`, `ρ_B' = 2 p m n_B'`, `ρ_C' = 2 m n_C'`. -/
theorem total_mass_reaction_rate (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (m α β c1' c2' c3' c4' nA' nB' nC' : ℝ) :
    let r := dimReactionRates p q α β c1' c2' c3' c4' nA' nB' nC'
    2 * (p : ℝ) * (q : ℝ) * m * r.1 + 2 * (p : ℝ) * m * r.2.1 + 2 * m * r.2.2 =
      2 * m * ((p : ℝ) * α + β - (p : ℝ) * (q : ℝ)) * c4' * nA' := by
  intro r
  have hq_fac : (Nat.factorial q : ℝ) = (q : ℝ) * (Nat.factorial (q - 1) : ℝ) := by
    have hq0 : q ≠ 0 := by omega
    exact_mod_cast (Nat.mul_factorial_pred hq0).symm
  have hp_fac : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    have hp0 : p ≠ 0 := by omega
    exact_mod_cast (Nat.mul_factorial_pred hp0).symm
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq1_pos : (0 : ℝ) < (Nat.factorial (q - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (q - 1)
  have hp1_pos : (0 : ℝ) < (Nat.factorial (p - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 1)
  dsimp only [r, dimReactionRates]
  rw [hq_fac, hp_fac]
  field_simp
  ring

/-- **Stoichiometric mass conservation theorem** (`PR-manuscript.tex`, Section 2, line 188):
for positive unit mass `m > 0`, integer fragment counts `p, q ≥ 1`, and strictly positive
breakage rate `c_4' > 0` and gel density `n_A' > 0`, total micellar mass is conserved across the
cascade transitions if and only if `p * α + β = p * q`. -/
theorem stoichiometric_mass_conservation_iff (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {m c4' nA' : ℝ} (hm : 0 < m) (hc4 : 0 < c4') (hnA : 0 < nA')
    (α β c1' c2' c3' nB' nC' : ℝ) :
    let r := dimReactionRates p q α β c1' c2' c3' c4' nA' nB' nC'
    (2 * (p : ℝ) * (q : ℝ) * m * r.1 + 2 * (p : ℝ) * m * r.2.1 + 2 * m * r.2.2 = 0) ↔
      (p : ℝ) * α + β = (p : ℝ) * (q : ℝ) := by
  dsimp only
  rw [total_mass_reaction_rate p q hp hq]
  have hne : 2 * m * c4' * nA' ≠ 0 := by positivity
  constructor
  · intro h
    have hmul : (2 * m * c4' * nA') * ((p : ℝ) * α + β - (p : ℝ) * (q : ℝ)) = 0 := by
      linarith [show 2 * m * ((p : ℝ) * α + β - (p : ℝ) * (q : ℝ)) * c4' * nA' =
        (2 * m * c4' * nA') * ((p : ℝ) * α + β - (p : ℝ) * (q : ℝ)) by ring]
    rcases mul_eq_zero.mp hmul with h0 | hdiff
    · exact absurd h0 hne
    · linarith
  · intro hbal
    have hdiff : (p : ℝ) * α + β - (p : ℝ) * (q : ℝ) = 0 := by linarith
    rw [hdiff]
    ring

/-- **Species flux and non-dimensional diffusion/stress-migration coefficients**
(`PR-manuscript.tex`, lines 188–223): from `D_α = kT / (2 ζ_α)`, `H_B = q H_A`, `H_C = p q H_A`,
and `δ_α = λ_A D_α / d^2`, the dimensional flux `j_A'` gives diffusivity `2 D_A` and stress
migration coefficient `D_A H_A / (kT)`, whose dimensionless counterparts in Eqs. (4a–c) carry
prefactors `δ_A`, `q δ_B`, and `p q δ_C`. -/
theorem nondim_flux_coefficients (p q : ℕ) {k T ζA HA lamA d nA0' DA DB DC : ℝ}
    (hk : k ≠ 0) (hT : T ≠ 0) (hζA : ζA ≠ 0) (hHA : HA ≠ 0)
    (hd : d ≠ 0) (hnA0 : nA0' ≠ 0)
    (hDA : DA = k * T / (2 * ζA)) :
    let δA := lamA * DA / d ^ 2
    let δB := lamA * DB / d ^ 2
    let δC := lamA * DC / d ^ 2
    let HB := (q : ℝ) * HA
    let HC := (p : ℝ) * (q : ℝ) * HA
    k * T / ζA = 2 * DA ∧
    HA / (2 * ζA) = DA * HA / (k * T) ∧
    (lamA / nA0') * (DA * HA / (k * T)) * (nA0' * k * T / (HA * d ^ 2)) = δA ∧
    (lamA / nA0') * (DB * HB / (k * T)) * (nA0' * k * T / (HA * d ^ 2)) = (q : ℝ) * δB ∧
    (lamA / nA0') * (DC * HC / (k * T)) * (nA0' * k * T / (HA * d ^ 2)) =
      (p : ℝ) * (q : ℝ) * δC := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hDA]; field_simp
  · rw [hDA]; field_simp
  · field_simp
  · field_simp
  · field_simp

/-- **Effective relaxation time identity** (`PR-manuscript.tex`, lines 214, 284):
`λ_eff⁻¹ = λ_A⁻¹ + c'_{4,eq}` holds if and only if `λ_A / λ_eff = 1 + λ_A c'_{4,eq}`
(equivalently `λ_eff = λ_A / (1 + c_{4,eq})` for `c_{4,eq} = λ_A c'_{4,eq}`). -/
theorem lamEff_relation {lamA lamEff c4Eq' : ℝ} (hlamA : 0 < lamA) (hlamEff : 0 < lamEff) :
    lamEff⁻¹ = lamA⁻¹ + c4Eq' ↔ lamA / lamEff = 1 + lamA * c4Eq' := by
  have hA : lamA ≠ 0 := ne_of_gt hlamA
  have hE : lamEff ≠ 0 := ne_of_gt hlamEff
  constructor
  · intro h
    calc lamA / lamEff = lamA * lamEff⁻¹ := div_eq_mul_inv lamA lamEff
      _ = lamA * (lamA⁻¹ + c4Eq') := by rw [h]
      _ = 1 + lamA * c4Eq' := by field_simp
  · intro h
    have hmul : lamA * lamEff⁻¹ = lamA * (lamA⁻¹ + c4Eq') := by
      calc lamA * lamEff⁻¹ = lamA / lamEff := (div_eq_mul_inv lamA lamEff).symm
        _ = 1 + lamA * c4Eq' := h
        _ = lamA * (lamA⁻¹ + c4Eq') := by field_simp
    exact mul_left_cancel₀ hA hmul

/-! ### Dimensionless Coefficients and Constitutive Definitions (Section 2.1) -/

/-- Dimensionless constitutive coefficients of the three-species cascade breakage model
(`PR-manuscript.tex`, Section 2.1, lines 210–276). -/
structure CascadeCoefficients where
  /-- Number of short chains `C` produced per long chain `B` (`p ≥ 1`). -/
  p : ℕ
  /-- Number of long chains `B` coalescing into one gel strand `A` (`q ≥ 1`). -/
  q : ℕ
  /-- Stoichiometric yield of species `B` from breakage of `A`. -/
  α : ℝ
  /-- Stoichiometric yield of species `C` from breakage of `A`. -/
  β : ℝ
  /-- Relative relaxation time ratio `ε_B = λ_B / λ_A`. -/
  epsB : ℝ
  /-- Relative relaxation time ratio `ε_C = λ_C / λ_A`. -/
  epsC : ℝ
  /-- Dimensionless equilibrium rate `c_{1,eq}` (`B → p C`). -/
  c1Eq : ℝ
  /-- Dimensionless equilibrium rate `c_{2,eq}` (`q B → A`). -/
  c2Eq : ℝ
  /-- Dimensionless equilibrium rate `c_{3,eq}` (`p C → B`). -/
  c3Eq : ℝ
  /-- Dimensionless equilibrium breakage rate `c_{4,eq}` (`A → α B + β C`). -/
  c4Eq : ℝ
  /-- Non-affine flow-induced scission sensitivity of species `B`. -/
  xi1 : ℝ
  /-- Non-affine flow-induced scission sensitivity of species `A`. -/
  xi4 : ℝ
  /-- Dimensionless solvent viscosity ratio `β_s = η_s / η_0'`. -/
  betaS : ℝ
  hp : 1 ≤ p
  hq : 1 ≤ q
  hα : 0 < α
  hβ : 0 < β
  hmass : (p : ℝ) * α + β = (p : ℝ) * (q : ℝ)
  hepsC_pos : 0 < epsC
  heps_lt : epsC < epsB
  hepsB_lt : epsB < 1
  hc1_pos : 0 < c1Eq
  hc2_pos : 0 < c2Eq
  hc3_pos : 0 < c3Eq
  hc4_pos : 0 < c4Eq
  hxi1_nonneg : 0 ≤ xi1
  hxi4_nonneg : 0 ≤ xi4
  hbetaS_nonneg : 0 ≤ betaS

namespace CascadeCoefficients

/-- Strict positivity of `ε_B = λ_B / λ_A`. -/
lemma epsB_pos (P : CascadeCoefficients) : 0 < P.epsB := lt_trans P.hepsC_pos P.heps_lt

/-- Strict positivity of `ε_C = λ_C / λ_A`. -/
lemma epsC_pos (P : CascadeCoefficients) : 0 < P.epsC := P.hepsC_pos

/-- Strict positivity of `α`. -/
lemma alpha_pos (P : CascadeCoefficients) : 0 < P.α := P.hα

/-- Strict positivity of `β`. -/
lemma beta_pos (P : CascadeCoefficients) : 0 < P.β := P.hβ

/-- Mass conservation `p α + β = p q` with `β > 0` forces `α < q`. -/
lemma alpha_lt_q (P : CascadeCoefficients) : P.α < (P.q : ℝ) := by
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  have hdiff : (P.p : ℝ) * ((P.q : ℝ) - P.α) = P.β := by linarith [P.hmass]
  have hpos : 0 < (P.p : ℝ) * ((P.q : ℝ) - P.α) := by rw [hdiff]; exact P.hβ
  have : 0 < (P.q : ℝ) - P.α := (mul_pos_iff_of_pos_left hp_pos).mp hpos
  linarith

/-- Coupling ratio `μ_A = λ_A / λ_eff = 1 + c_{4,eq}`. -/
def muA (P : CascadeCoefficients) : ℝ := 1 + P.c4Eq

lemma muA_def (P : CascadeCoefficients) : P.muA = 1 + P.c4Eq := by unfold muA; rfl

lemma muA_pos (P : CascadeCoefficients) : 0 < P.muA := by
  have := P.hc4_pos; rw [muA_def]; linarith

lemma one_lt_muA (P : CascadeCoefficients) : 1 < P.muA := by
  have := P.hc4_pos; rw [muA_def]; linarith

/-- Coupling ratio `μ_B = λ_B / λ_eff = ε_B μ_A`. -/
def muB (P : CascadeCoefficients) : ℝ := P.epsB * P.muA

lemma muB_def (P : CascadeCoefficients) : P.muB = P.epsB * P.muA := by unfold muB; rfl

lemma muB_pos (P : CascadeCoefficients) : 0 < P.muB := mul_pos P.epsB_pos P.muA_pos

/-- Coupling ratio `μ_C = λ_C / λ_eff = ε_C μ_A`. -/
def muC (P : CascadeCoefficients) : ℝ := P.epsC * P.muA

lemma muC_def (P : CascadeCoefficients) : P.muC = P.epsC * P.muA := by unfold muC; rfl

lemma muC_pos (P : CascadeCoefficients) : 0 < P.muC := mul_pos P.epsC_pos P.muA_pos

/-- Relative spring constant `H_B^* = q` of species `B`. -/
def springB (P : CascadeCoefficients) : ℝ := (P.q : ℝ)

lemma springB_def (P : CascadeCoefficients) : P.springB = (P.q : ℝ) := by unfold springB; rfl

lemma springB_pos (P : CascadeCoefficients) : 0 < P.springB := by
  rw [springB_def]; exact_mod_cast (by have := P.hq; omega : 0 < P.q)

/-- Relative spring constant `H_C^* = p q` of species `C`. -/
def springC (P : CascadeCoefficients) : ℝ := (P.p : ℝ) * (P.q : ℝ)

lemma springC_def (P : CascadeCoefficients) : P.springC = (P.p : ℝ) * (P.q : ℝ) := by
  unfold springC; rfl

lemma springC_pos (P : CascadeCoefficients) : 0 < P.springC := by
  have hp : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast (by have := P.hp; omega : 0 < P.p)
  exact mul_pos hp P.springB_pos

/-- Flow-enhanced scission rate `c_1` of species `B` (`PR-manuscript.tex`, Eq. (6a)). -/
noncomputable def scissionRateB (P : CascadeCoefficients) (gdot : Matrix (Fin 3) (Fin 3) ℝ)
    (nB : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  P.c1Eq + (1 / 3 : ℝ) * P.xi1 * P.muB * (Matrix.frobInner gdot B / nB)

lemma scissionRateB_def (P : CascadeCoefficients) (gdot : Matrix (Fin 3) (Fin 3) ℝ)
    (nB : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    P.scissionRateB gdot nB B =
      P.c1Eq + (1 / 3 : ℝ) * P.xi1 * P.muB * (Matrix.frobInner gdot B / nB) := by
  unfold scissionRateB; rfl

@[simp]
lemma scissionRateB_zero (P : CascadeCoefficients) (nB : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    P.scissionRateB 0 nB B = P.c1Eq := by
  simp [scissionRateB_def]

/-- Flow-enhanced scission rate `c_4` of species `A` (`PR-manuscript.tex`, Eq. (6b)). -/
noncomputable def scissionRateA (P : CascadeCoefficients) (gdot : Matrix (Fin 3) (Fin 3) ℝ)
    (nA : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  P.c4Eq + (1 / 3 : ℝ) * P.xi4 * P.muA * (Matrix.frobInner gdot A / nA)

lemma scissionRateA_def (P : CascadeCoefficients) (gdot : Matrix (Fin 3) (Fin 3) ℝ)
    (nA : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    P.scissionRateA gdot nA A =
      P.c4Eq + (1 / 3 : ℝ) * P.xi4 * P.muA * (Matrix.frobInner gdot A / nA) := by
  unfold scissionRateA; rfl

@[simp]
lemma scissionRateA_zero (P : CascadeCoefficients) (nA : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    P.scissionRateA 0 nA A = P.c4Eq := by
  simp [scissionRateA_def]

/-- Dimensionless micellar stress tensor `σ = A + q B + p q C` (`PR-manuscript.tex`, line 215). -/
def micellarStress (P : CascadeCoefficients) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  A + (P.q : ℝ) • B + ((P.p : ℝ) * (P.q : ℝ)) • C

lemma micellarStress_def (P : CascadeCoefficients) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    P.micellarStress A B C = A + (P.q : ℝ) • B + ((P.p : ℝ) * (P.q : ℝ)) • C := by
  unfold micellarStress; rfl

@[simp]
lemma micellarStress_apply (P : CascadeCoefficients) (A B C : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    P.micellarStress A B C i j = A i j + (P.q : ℝ) * B i j + (P.p : ℝ) * (P.q : ℝ) * C i j := by
  simp [micellarStress_def, mul_assoc]

/-- Dimensionless polymer extra stress `τ = (A + q B + p q C) - (n_A + n_B + n_C) I`
(`PR-manuscript.tex`, line 246). -/
def extraStress (P : CascadeCoefficients) (nA nB nC : ℝ) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  P.micellarStress A B C - (nA + nB + nC) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma extraStress_def (P : CascadeCoefficients) (nA nB nC : ℝ) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    P.extraStress nA nB nC A B C =
      P.micellarStress A B C - (nA + nB + nC) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold extraStress; rfl

/-- Total dimensionless viscometric stress `Σ = τ + β_s γ̇` (`PR-manuscript.tex`, line 242). -/
def viscometricStress (P : CascadeCoefficients) (nA nB nC : ℝ)
    (A B C gdot : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  P.extraStress nA nB nC A B C + P.betaS • gdot

lemma viscometricStress_def (P : CascadeCoefficients) (nA nB nC : ℝ)
    (A B C gdot : Matrix (Fin 3) (Fin 3) ℝ) :
    P.viscometricStress nA nB nC A B C gdot =
      P.extraStress nA nB nC A B C + P.betaS • gdot := by
  unfold viscometricStress; rfl

/-! ### Dimensionless Homogeneous Mass Conservation (Section 2.1, Eqs. (4a–c)) -/

/-- Net dimensionless reaction rates `(R_A, R_B, R_C)` on the right-hand sides of Eqs. (4a–c)
(`PR-manuscript.tex`, lines 219–222). -/
noncomputable def reactionRates (P : CascadeCoefficients) (c1 c4 nA nB nC : ℝ) : ℝ × ℝ × ℝ :=
  (P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) - c4 * nA,
   -c1 * nB - P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) +
     P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) + P.α * c4 * nA,
   (P.p : ℝ) * c1 * nB - P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) + P.β * c4 * nA)

lemma reactionRates_def (P : CascadeCoefficients) (c1 c4 nA nB nC : ℝ) :
    P.reactionRates c1 c4 nA nB nC =
      (P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) - c4 * nA,
       -c1 * nB - P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) +
         P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) + P.α * c4 * nA,
       (P.p : ℝ) * c1 * nB - P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) +
         P.β * c4 * nA) := by
  unfold reactionRates; rfl

/-- Exact stoichiometric cancellation `p q R_A + p R_B + R_C = 0` for the dimensionless reaction
terms of Eqs. (4a–c). -/
theorem homogeneous_mass_balance_rate (P : CascadeCoefficients) (c1 c4 nA nB nC : ℝ) :
    let r := P.reactionRates c1 c4 nA nB nC
    (P.p : ℝ) * (P.q : ℝ) * r.1 + (P.p : ℝ) * r.2.1 + r.2.2 = 0 := by
  have h := total_mass_reaction_rate P.p P.q P.hp P.hq (1 / 2 : ℝ) P.α P.β
    c1 P.c2Eq P.c3Eq c4 nA nB nC
  have hmass : (P.p : ℝ) * P.α + P.β - (P.p : ℝ) * (P.q : ℝ) = 0 := by linarith [P.hmass]
  dsimp only
  rw [reactionRates_def]
  have h' : 2 * (P.p : ℝ) * (P.q : ℝ) * (1 / 2 : ℝ) *
        (P.c2Eq * nB ^ P.q / (Nat.factorial P.q : ℝ) - c4 * nA) +
      2 * (P.p : ℝ) * (1 / 2 : ℝ) *
        (-c1 * nB - P.c2Eq * nB ^ P.q / (Nat.factorial (P.q - 1) : ℝ) +
          P.c3Eq * nC ^ P.p / (Nat.factorial P.p : ℝ) + P.α * c4 * nA) +
      2 * (1 / 2 : ℝ) *
        ((P.p : ℝ) * c1 * nB - P.c3Eq * nC ^ P.p / (Nat.factorial (P.p - 1) : ℝ) +
          P.β * c4 * nA) =
      2 * (1 / 2 : ℝ) * ((P.p : ℝ) * P.α + P.β - (P.p : ℝ) * (P.q : ℝ)) * c4 * nA := h
  rw [hmass] at h'
  linarith

/-- **Dimensionless total mass conservation in homogeneous flow** (`PR-manuscript.tex`, Eqs. 4a–c):
along any differentiable homogeneous density trajectory `(n_A, n_B, n_C)` on `[0, T]` solving
`μ_A d n_α / dt = R_α` (`∇ = 0`), the total dimensionless micellar mass
`p q n_A(t) + p n_B(t) + n_C(t)` is invariant in time. -/
theorem homogeneous_mass_conserved (P : CascadeCoefficients) {T : ℝ}
    {nA nB nC c1 c4 : ℝ → ℝ}
    (hode : ∀ t ∈ Icc 0 T,
      let r := P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)
      HasDerivAt nA (r.1 / P.muA) t ∧
      HasDerivAt nB (r.2.1 / P.muA) t ∧
      HasDerivAt nC (r.2.2 / P.muA) t) :
    ∀ t ∈ Icc 0 T,
      (P.p : ℝ) * (P.q : ℝ) * nA t + (P.p : ℝ) * nB t + nC t =
        (P.p : ℝ) * (P.q : ℝ) * nA 0 + (P.p : ℝ) * nB 0 + nC 0 := by
  let M : ℝ → ℝ := fun t ↦ (P.p : ℝ) * (P.q : ℝ) * nA t + (P.p : ℝ) * nB t + nC t
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivAt M 0 t := by
    intro t ht
    rcases hode t ht with ⟨hA, hB, hC⟩
    have hsum := ((hA.const_mul ((P.p : ℝ) * (P.q : ℝ))).add
      (hB.const_mul (P.p : ℝ))).add hC
    have hbal := P.homogeneous_mass_balance_rate (c1 t) (c4 t) (nA t) (nB t) (nC t)
    have hzero : (P.p : ℝ) * (P.q : ℝ) * ((P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).1 /
        P.muA) +
        (P.p : ℝ) * ((P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).2.1 / P.muA) +
        (P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).2.2 / P.muA = 0 := by
      have : ((P.p : ℝ) * (P.q : ℝ) *
          ((P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).1 / P.muA) +
          (P.p : ℝ) * ((P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).2.1 / P.muA) +
          (P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).2.2 / P.muA) =
          ((P.p : ℝ) * (P.q : ℝ) * (P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).1 +
          (P.p : ℝ) * (P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).2.1 +
          (P.reactionRates (c1 t) (c4 t) (nA t) (nB t) (nC t)).2.2) / P.muA := by ring
      rw [this, hbal, zero_div]
    convert hsum using 1
    exact hzero.symm
  have hcont : ContinuousOn M (Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hright : ∀ t ∈ Ico 0 T, HasDerivWithinAt M 0 (Ici t) t :=
    fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  intro t ht
  exact constant_of_has_deriv_right_zero hcont hright t ht

end CascadeCoefficients

end

end Papers.arxiv_2606_31059

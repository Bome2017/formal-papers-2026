module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# D2Q9 Lattice Boltzmann Model, Isotropy Tensors, and Equilibrium Moments

Formalization of the two-dimensional nine-velocity (D2Q9) lattice Boltzmann model, its lattice
BGK collision operator, preconditioned equilibrium distribution (PLBE), lattice velocity isotropy
tensors, equilibrium velocity moments, and BGK conservation laws.

## Main declarations

- **D2Q9 discrete velocities, weights, sound speed, and viscosity**:
  - `Papers.arxiv_2611_22078.d2q9C`, `Papers.arxiv_2611_22078.d2q9Xi`,
    `Papers.arxiv_2611_22078.soundSpeed`, `Papers.arxiv_2611_22078.soundSpeed_sq`,
    `Papers.arxiv_2611_22078.soundSpeed_pos`, `Papers.arxiv_2611_22078.soundSpeed_ne_zero`,
    `Papers.arxiv_2611_22078.d2q9Weight`, `Papers.arxiv_2611_22078.sum_d2q9Weight`,
    `Papers.arxiv_2611_22078.lbeViscosity`, `Papers.arxiv_2611_22078.lbeViscosity_pos`.
- **Macroscopic quantities, equilibrium distributions, and BGK collision**:
  - `Papers.arxiv_2611_22078.macroDensityPressure`,
    `Papers.arxiv_2611_22078.macroVelocity`, `Papers.arxiv_2611_22078.d2q9Equilibrium`,
    `Papers.arxiv_2611_22078.bgkCollision`, `Papers.arxiv_2611_22078.bgkCollisionScaled`.
- **Preconditioned LBE (PLBE)**:
  - `Papers.arxiv_2611_22078.plbeEquilibrium`, `Papers.arxiv_2611_22078.plbeEquilibrium_one`,
    `Papers.arxiv_2611_22078.lbeViscosity_eq_mul_of_plbe`.
- **Lattice isotropy tensors and equilibrium moments**:
  - `Papers.arxiv_2611_22078.latticeTensor`, `Papers.arxiv_2611_22078.latticeTensor_zero`,
    `Papers.arxiv_2611_22078.latticeTensor_two`, `Papers.arxiv_2611_22078.latticeTensor_four`,
    `Papers.arxiv_2611_22078.latticeTensor_odd_eq_zero`.
  - `Papers.arxiv_2611_22078.plbeEquilibrium_moment_zero`,
    `Papers.arxiv_2611_22078.plbeEquilibrium_moment_one`,
    `Papers.arxiv_2611_22078.plbeEquilibrium_moment_two`,
    `Papers.arxiv_2611_22078.plbeEquilibrium_moment_three`.
  - `Papers.arxiv_2611_22078.d2q9Equilibrium_moment_zero`,
    `Papers.arxiv_2611_22078.d2q9Equilibrium_moment_one`,
    `Papers.arxiv_2611_22078.d2q9Equilibrium_moment_two`,
    `Papers.arxiv_2611_22078.d2q9Equilibrium_moment_three`.
  - `Papers.arxiv_2611_22078.bgkCollisionScaled_sum_eq_zero`,
    `Papers.arxiv_2611_22078.bgkCollisionScaled_momentum_eq_zero`,
    `Papers.arxiv_2611_22078.bgkCollision_sum_eq_zero`,
    `Papers.arxiv_2611_22078.bgkCollision_momentum_eq_zero`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2611.22078v1`):
- Section 2 (`lines 363–433`): D2Q9 lattice velocities, BGK collision `\label{eqn:Omega}`,
  equilibrium `\label{eqn:fzero}`, weights, viscosity, and speed of sound.
- Section 3.1 (`lines 931–972`): PLBE equilibrium distribution and relaxation equivalence.
- Appendix (`lines 2127–2200`): Lattice tensors `\label{eq:lattice-tensor}`, D2Q9 isotropy
  identities `\label{eq:lattice-isotropy}`, and equilibrium moments `\label{eq:eq-second-moment}`,
  `\label{eq:eq-third-moment}`.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

open scoped InnerProductSpace

/-- Dimensionless D2Q9 discrete lattice velocity vectors `c_α ∈ ℝ²` for `α ∈ Fin 9`. -/
def d2q9C : Fin 9 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[0, 1]
  | 3 => !₂[-1, 0]
  | 4 => !₂[0, -1]
  | 5 => !₂[1, 1]
  | 6 => !₂[-1, 1]
  | 7 => !₂[-1, -1]
  | 8 => !₂[1, -1]

theorem d2q9C_zero : d2q9C 0 = !₂[0, 0] := rfl
theorem d2q9C_one : d2q9C 1 = !₂[1, 0] := rfl
theorem d2q9C_two : d2q9C 2 = !₂[0, 1] := rfl
theorem d2q9C_three : d2q9C 3 = !₂[-1, 0] := rfl
theorem d2q9C_four : d2q9C 4 = !₂[0, -1] := rfl
theorem d2q9C_five : d2q9C 5 = !₂[1, 1] := rfl
theorem d2q9C_six : d2q9C 6 = !₂[-1, 1] := rfl
theorem d2q9C_seven : d2q9C 7 = !₂[-1, -1] := rfl
theorem d2q9C_eight : d2q9C 8 = !₂[1, -1] := rfl

/-- Discrete particle velocities `ξ_α = c • c_α` for lattice speed scale `c : ℝ`. -/
def d2q9Xi (c : ℝ) (α : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  c • d2q9C α

theorem d2q9Xi_def (c : ℝ) (α : Fin 9) : d2q9Xi c α = c • d2q9C α := rfl

@[simp, grind =]
theorem d2q9Xi_apply (c : ℝ) (α : Fin 9) (i : Fin 2) :
    d2q9Xi c α i = c * d2q9C α i := rfl

/-- Speed of sound `c_s = c / √3` in the D2Q9 lattice Boltzmann model. -/
noncomputable def soundSpeed (c : ℝ) : ℝ :=
  c / Real.sqrt 3

theorem soundSpeed_def (c : ℝ) : soundSpeed c = c / Real.sqrt 3 := rfl

@[grind =]
theorem soundSpeed_sq (c : ℝ) : soundSpeed c ^ 2 = c ^ 2 / 3 := by
  rw [soundSpeed_def, div_pow, Real.sq_sqrt (by norm_num)]

/-- The speed of sound `c_s = c / √3` is positive for `c > 0`. -/
theorem soundSpeed_pos {c : ℝ} (hc : 0 < c) : 0 < soundSpeed c := by
  rw [soundSpeed_def]
  exact div_pos hc (Real.sqrt_pos.mpr (by norm_num))

/-- The speed of sound `c_s = c / √3` is nonzero for `c ≠ 0`. -/
theorem soundSpeed_ne_zero {c : ℝ} (hc : c ≠ 0) : soundSpeed c ≠ 0 := by
  rw [soundSpeed_def]
  exact div_ne_zero hc (Real.sqrt_ne_zero'.mpr (by norm_num))

theorem soundSpeed_sq_ne_zero {c : ℝ} (hc : c ≠ 0) : soundSpeed c ^ 2 ≠ 0 :=
  pow_ne_zero 2 (soundSpeed_ne_zero hc)

theorem soundSpeed_sq_pos {c : ℝ} (hc : c ≠ 0) : 0 < soundSpeed c ^ 2 := by
  rw [soundSpeed_sq]
  exact div_pos (sq_pos_of_ne_zero hc) (by norm_num)

/-- D2Q9 lattice weight coefficients `w_α`: `4/9` at rest, `1/9` axial, `1/36` diagonal. -/
noncomputable def d2q9Weight : Fin 9 → ℝ
  | 0 => 4 / 9
  | 1 => 1 / 9
  | 2 => 1 / 9
  | 3 => 1 / 9
  | 4 => 1 / 9
  | 5 => 1 / 36
  | 6 => 1 / 36
  | 7 => 1 / 36
  | 8 => 1 / 36

theorem d2q9Weight_zero : d2q9Weight 0 = 4 / 9 := rfl
theorem d2q9Weight_one : d2q9Weight 1 = 1 / 9 := rfl
theorem d2q9Weight_two : d2q9Weight 2 = 1 / 9 := rfl
theorem d2q9Weight_three : d2q9Weight 3 = 1 / 9 := rfl
theorem d2q9Weight_four : d2q9Weight 4 = 1 / 9 := rfl
theorem d2q9Weight_five : d2q9Weight 5 = 1 / 36 := rfl
theorem d2q9Weight_six : d2q9Weight 6 = 1 / 36 := rfl
theorem d2q9Weight_seven : d2q9Weight 7 = 1 / 36 := rfl
theorem d2q9Weight_eight : d2q9Weight 8 = 1 / 36 := rfl

/-- Sum of D2Q9 lattice weights equals `1`. -/
theorem sum_d2q9Weight : ∑ α : Fin 9, d2q9Weight α = 1 := by
  rw [Fin.sum_univ_succ]
  norm_num [Fin.sum_univ_eight, d2q9Weight]

/-- Kinematic viscosity `ν = c_s² δ_t (1 / ω - 1 / 2)` of the lattice BGK model. -/
noncomputable def lbeViscosity (c δt ω : ℝ) : ℝ :=
  soundSpeed c ^ 2 * δt * (1 / ω - 1 / 2)

theorem lbeViscosity_def (c δt ω : ℝ) :
    lbeViscosity c δt ω = soundSpeed c ^ 2 * δt * (1 / ω - 1 / 2) := rfl

/-- Kinematic viscosity is positive when `c ≠ 0`, `δ_t > 0`, and `0 < ω < 2`. -/
theorem lbeViscosity_pos {c δt ω : ℝ} (hc : c ≠ 0) (hδt : 0 < δt)
    (hω0 : 0 < ω) (hω2 : ω < 2) : 0 < lbeViscosity c δt ω := by
  rw [lbeViscosity_def]
  have h1 : 0 < soundSpeed c ^ 2 * δt := mul_pos (soundSpeed_sq_pos hc) hδt
  have h2 : 0 < 1 / ω - 1 / 2 := by
    rw [sub_pos, one_div_lt_one_div (by norm_num) hω0]
    exact hω2
  exact mul_pos h1 h2

/-- Macroscopic normalized pressure `p̂ = c_s² ∑_α f_α` from a distribution `f`. -/
noncomputable def macroDensityPressure (c : ℝ) (f : Fin 9 → ℝ) : ℝ :=
  soundSpeed c ^ 2 * ∑ α : Fin 9, f α

theorem macroDensityPressure_def (c : ℝ) (f : Fin 9 → ℝ) :
    macroDensityPressure c f = soundSpeed c ^ 2 * ∑ α : Fin 9, f α := rfl

/-- Macroscopic velocity `u = ∑_α f_α ξ_α` from a distribution `f`. -/
def macroVelocity (c : ℝ) (f : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ α : Fin 9, f α • d2q9Xi c α

theorem macroVelocity_def (c : ℝ) (f : Fin 9 → ℝ) :
    macroVelocity c f = ∑ α : Fin 9, f α • d2q9Xi c α := rfl

theorem macroVelocity_apply (c : ℝ) (f : Fin 9 → ℝ) (i : Fin 2) :
    macroVelocity c f i = ∑ α : Fin 9, f α * d2q9Xi c α i := by
  rw [macroVelocity_def]
  simp [smul_eq_mul, Finset.sum_apply]

/-- D2Q9 incompressible equilibrium distribution `f_α^{(0)}(p̂, u)`. -/
noncomputable def d2q9Equilibrium (c pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (α : Fin 9) : ℝ :=
  (d2q9Weight α / soundSpeed c ^ 2) *
    (pHat + ⟪d2q9Xi c α, u⟫_ℝ +
      (1 / 2) * (⟪d2q9Xi c α, u⟫_ℝ ^ 2 / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ))

theorem d2q9Equilibrium_def (c pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    d2q9Equilibrium c pHat u = fun α ↦
      (d2q9Weight α / soundSpeed c ^ 2) *
        (pHat + ⟪d2q9Xi c α, u⟫_ℝ +
          (1 / 2) * (⟪d2q9Xi c α, u⟫_ℝ ^ 2 / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ)) := rfl

@[simp, grind =]
theorem d2q9Equilibrium_apply (c pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (α : Fin 9) :
    d2q9Equilibrium c pHat u α =
      (d2q9Weight α / soundSpeed c ^ 2) *
        (pHat + ⟪d2q9Xi c α, u⟫_ℝ +
          (1 / 2) * (⟪d2q9Xi c α, u⟫_ℝ ^ 2 / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ)) := rfl

/-- Lattice BGK collision operator `Ω_α = -(ω / δ_t) (f_α - f_α^{(0)})`. -/
noncomputable def bgkCollision (ω δt : ℝ) (f f0 : Fin 9 → ℝ) (α : Fin 9) : ℝ :=
  -(ω / δt) * (f α - f0 α)

theorem bgkCollision_def (ω δt : ℝ) (f f0 : Fin 9 → ℝ) :
    bgkCollision ω δt f f0 = fun α ↦ -(ω / δt) * (f α - f0 α) := rfl

@[simp, grind =]
theorem bgkCollision_apply (ω δt : ℝ) (f f0 : Fin 9 → ℝ) (α : Fin 9) :
    bgkCollision ω δt f f0 α = -(ω / δt) * (f α - f0 α) := rfl

/-- Scaled lattice BGK collision operator `δ_t Ω_α = -ω (f_α - f_α^{(0)})`. -/
noncomputable def bgkCollisionScaled (ω : ℝ) (f f0 : Fin 9 → ℝ) (α : Fin 9) : ℝ :=
  -ω * (f α - f0 α)

theorem bgkCollisionScaled_def (ω : ℝ) (f f0 : Fin 9 → ℝ) :
    bgkCollisionScaled ω f f0 = fun α ↦ -ω * (f α - f0 α) := rfl

@[simp, grind =]
theorem bgkCollisionScaled_apply (ω : ℝ) (f f0 : Fin 9 → ℝ) (α : Fin 9) :
    bgkCollisionScaled ω f f0 α = -ω * (f α - f0 α) := rfl

theorem bgkCollisionScaled_eq_mul_bgkCollision {ω δt : ℝ} (hδt : δt ≠ 0)
    (f f0 : Fin 9 → ℝ) (α : Fin 9) :
    δt * bgkCollision ω δt f f0 α = bgkCollisionScaled ω f f0 α := by
  simp only [bgkCollision_apply, bgkCollisionScaled_apply]
  field_simp

/-- Preconditioned LBE (PLBE) equilibrium distribution with preconditioning parameter `γ`. -/
noncomputable def plbeEquilibrium (c γ pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (α : Fin 9) : ℝ :=
  (d2q9Weight α / soundSpeed c ^ 2) *
    (pHat + ⟪d2q9Xi c α, u⟫_ℝ +
      (1 / (2 * γ)) * (⟪d2q9Xi c α, u⟫_ℝ ^ 2 / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ))

theorem plbeEquilibrium_def (c γ pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    plbeEquilibrium c γ pHat u = fun α ↦
      (d2q9Weight α / soundSpeed c ^ 2) *
        (pHat + ⟪d2q9Xi c α, u⟫_ℝ +
          (1 / (2 * γ)) * (⟪d2q9Xi c α, u⟫_ℝ ^ 2 / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ)) := rfl

@[simp, grind =]
theorem plbeEquilibrium_apply (c γ pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (α : Fin 9) :
    plbeEquilibrium c γ pHat u α =
      (d2q9Weight α / soundSpeed c ^ 2) *
        (pHat + ⟪d2q9Xi c α, u⟫_ℝ +
          (1 / (2 * γ)) * (⟪d2q9Xi c α, u⟫_ℝ ^ 2 / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ)) := rfl

/-- Standard LBE equilibrium is recovered from PLBE equilibrium at `γ = 1`. -/
@[simp]
theorem plbeEquilibrium_one (c pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    plbeEquilibrium c 1 pHat u = d2q9Equilibrium c pHat u := by
  ext α
  simp [plbeEquilibrium_apply, d2q9Equilibrium_apply]

/-- Viscosity equivalence between standard LBE and PLBE under
`1 / ω - 1 / 2 = γ (1 / ω_p - 1 / 2)`. -/
theorem lbeViscosity_eq_mul_of_plbe {c δt γ ω ωp : ℝ} (hω0 : ω ≠ 0) (hωp0 : ωp ≠ 0)
    (hω : 1 / ω - 1 / 2 = γ * (1 / ωp - 1 / 2)) :
    lbeViscosity c δt ω = γ * lbeViscosity c δt ωp := by
  rw [lbeViscosity_def, lbeViscosity_def]
  field_simp [hω0, hωp0] at hω ⊢
  linear_combination soundSpeed c ^ 2 * δt * hω

/-- The `n`-th order D2Q9 lattice velocity tensor
`E^{(n)}_{i_1 \cdots i_n} = ∑_α w_α ξ_{α, i_1} \cdots ξ_{α, i_n}`. -/
noncomputable def latticeTensor (c : ℝ) {n : ℕ} (idx : Fin n → Fin 2) : ℝ :=
  ∑ α : Fin 9, d2q9Weight α * ∏ k : Fin n, d2q9Xi c α (idx k)

theorem latticeTensor_def (c : ℝ) {n : ℕ} (idx : Fin n → Fin 2) :
    latticeTensor c idx = ∑ α : Fin 9, d2q9Weight α * ∏ k : Fin n, d2q9Xi c α (idx k) := rfl

/-- Zeroth-order D2Q9 lattice tensor equals `1`. -/
theorem latticeTensor_zero (c : ℝ) (idx : Fin 0 → Fin 2) :
    latticeTensor c idx = 1 := by
  rw [latticeTensor_def]
  simpa using sum_d2q9Weight

private def d2q9Opp : Fin 9 → Fin 9
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 7
  | 6 => 8
  | 7 => 5
  | 8 => 6

private lemma d2q9Opp_involutive : Function.Involutive d2q9Opp := by
  intro α
  fin_cases α <;> rfl

private lemma d2q9Weight_opp (α : Fin 9) : d2q9Weight (d2q9Opp α) = d2q9Weight α := by
  fin_cases α <;> rfl

private lemma d2q9C_opp (α : Fin 9) : d2q9C (d2q9Opp α) = -d2q9C α := by
  fin_cases α <;> ext i <;> fin_cases i <;> simp [d2q9Opp, d2q9C]

private lemma d2q9Xi_opp (c : ℝ) (α : Fin 9) (i : Fin 2) :
    d2q9Xi c (d2q9Opp α) i = -d2q9Xi c α i := by
  simp [d2q9Xi_apply, d2q9C_opp]

/-- All odd-order D2Q9 lattice tensors vanish identically. -/
theorem latticeTensor_odd_eq_zero (c : ℝ) (m : ℕ) (idx : Fin (2 * m + 1) → Fin 2) :
    latticeTensor c idx = 0 := by
  rw [latticeTensor_def]
  let e : Fin 9 ≃ Fin 9 := d2q9Opp_involutive.toPerm d2q9Opp
  have hsum :
      ∑ α : Fin 9, d2q9Weight α * ∏ k : Fin (2 * m + 1), d2q9Xi c α (idx k) =
        ∑ α : Fin 9,
          d2q9Weight (d2q9Opp α) * ∏ k : Fin (2 * m + 1), d2q9Xi c (d2q9Opp α) (idx k) :=
    (Equiv.sum_comp e (fun α ↦ d2q9Weight α * ∏ k : Fin (2 * m + 1), d2q9Xi c α (idx k))).symm
  have hneg :
      ∑ α : Fin 9,
          d2q9Weight (d2q9Opp α) * ∏ k : Fin (2 * m + 1), d2q9Xi c (d2q9Opp α) (idx k) =
        - ∑ α : Fin 9, d2q9Weight α * ∏ k : Fin (2 * m + 1), d2q9Xi c α (idx k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [d2q9Weight_opp]
    have hprod :
        ∏ k : Fin (2 * m + 1), d2q9Xi c (d2q9Opp α) (idx k) =
          - ∏ k : Fin (2 * m + 1), d2q9Xi c α (idx k) := by
      simp_rw [d2q9Xi_opp, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [Odd.neg_one_pow ⟨m, rfl⟩]
      ring
    rw [hprod]
    ring
  linarith

/-- Second-order D2Q9 lattice tensor: `E^{(2)}_{ij} = c_s² δ_{ij}`. -/
theorem latticeTensor_two (c : ℝ) (i j : Fin 2) :
    latticeTensor c ![i, j] = soundSpeed c ^ 2 * (if i = j then 1 else 0) := by
  rw [latticeTensor_def, soundSpeed_sq]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, d2q9Xi_apply]
  rw [Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_eight, d2q9Weight, d2q9C] <;> ring

private lemma sum_d2q9Weight_mul_xi_two (c : ℝ) (i j : Fin 2) :
    ∑ α : Fin 9, d2q9Weight α * d2q9Xi c α i * d2q9Xi c α j =
      soundSpeed c ^ 2 * (if i = j then 1 else 0) := by
  have h := latticeTensor_two c i j
  rw [latticeTensor_def] at h
  simpa [Fin.prod_univ_two, mul_assoc] using h

/-- Fourth-order D2Q9 lattice tensor:
`E^{(4)}_{ijkl} = c_s⁴ (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
theorem latticeTensor_four (c : ℝ) (i j k l : Fin 2) :
    latticeTensor c ![i, j, k, l] =
      soundSpeed c ^ 4 *
        ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  rw [latticeTensor_def]
  have hcs4 : soundSpeed c ^ 4 = c ^ 4 / 9 := by
    have hsq := soundSpeed_sq c
    calc
      soundSpeed c ^ 4 = (soundSpeed c ^ 2) ^ 2 := by ring
      _ = (c ^ 2 / 3) ^ 2 := by rw [hsq]
      _ = c ^ 4 / 9 := by ring
  rw [hcs4]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, d2q9Xi_apply]
  rw [Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_eight, d2q9Weight, d2q9C] <;> ring

private lemma sum_d2q9Weight_mul_xi_four (c : ℝ) (i j k l : Fin 2) :
    ∑ α : Fin 9, d2q9Weight α * d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * d2q9Xi c α l =
      soundSpeed c ^ 4 *
        ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have h := latticeTensor_four c i j k l
  rw [latticeTensor_def] at h
  simpa [Fin.prod_univ_four, mul_assoc] using h

private lemma sum_d2q9Weight_mul_xi_one (c : ℝ) (i : Fin 2) :
    ∑ α : Fin 9, d2q9Weight α * d2q9Xi c α i = 0 := by
  have h := latticeTensor_odd_eq_zero c 0 ![i]
  rw [latticeTensor_def] at h
  simpa using h

private lemma sum_d2q9Weight_mul_xi_three (c : ℝ) (i j k : Fin 2) :
    ∑ α : Fin 9, d2q9Weight α * d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k = 0 := by
  have h := latticeTensor_odd_eq_zero c 1 ![i, j, k]
  rw [latticeTensor_def] at h
  simpa [Fin.prod_univ_three, mul_assoc] using h

private lemma sum_d2q9Weight_mul_xi_five (c : ℝ) (i j k l m : Fin 2) :
    ∑ α : Fin 9,
        d2q9Weight α * d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k *
          d2q9Xi c α l * d2q9Xi c α m =
      0 := by
  have h := latticeTensor_odd_eq_zero c 2 ![i, j, k, l, m]
  rw [latticeTensor_def] at h
  simpa [Fin.prod_univ_five, mul_assoc] using h

private lemma inner_xi_eq (c : ℝ) (α : Fin 9) (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪d2q9Xi c α, u⟫_ℝ = d2q9Xi c α 0 * u 0 + d2q9Xi c α 1 * u 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma inner_self_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, u⟫_ℝ = u 0 * u 0 + u 1 * u 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

private lemma plbeEquilibrium_expand {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (α : Fin 9) :
    plbeEquilibrium c γ pHat u α =
      (pHat / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ / (2 * γ * soundSpeed c ^ 2)) * d2q9Weight α +
        (u 0 / soundSpeed c ^ 2) * (d2q9Weight α * d2q9Xi c α 0) +
        (u 1 / soundSpeed c ^ 2) * (d2q9Weight α * d2q9Xi c α 1) +
        (u 0 ^ 2 / (2 * γ * soundSpeed c ^ 4)) *
          (d2q9Weight α * d2q9Xi c α 0 * d2q9Xi c α 0) +
        (u 0 * u 1 / (γ * soundSpeed c ^ 4)) *
          (d2q9Weight α * d2q9Xi c α 0 * d2q9Xi c α 1) +
        (u 1 ^ 2 / (2 * γ * soundSpeed c ^ 4)) *
          (d2q9Weight α * d2q9Xi c α 1 * d2q9Xi c α 1) := by
  have hcs1 : soundSpeed c ≠ 0 := soundSpeed_ne_zero hc
  rw [plbeEquilibrium_apply, inner_xi_eq]
  field_simp
  ring

private lemma sum_mul_plbeEquilibrium {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (g : Fin 9 → ℝ) :
    ∑ α : Fin 9, g α * plbeEquilibrium c γ pHat u α =
      (pHat / soundSpeed c ^ 2 - ⟪u, u⟫_ℝ / (2 * γ * soundSpeed c ^ 2)) *
          (∑ α : Fin 9, d2q9Weight α * g α) +
        (u 0 / soundSpeed c ^ 2) * (∑ α : Fin 9, d2q9Weight α * g α * d2q9Xi c α 0) +
        (u 1 / soundSpeed c ^ 2) * (∑ α : Fin 9, d2q9Weight α * g α * d2q9Xi c α 1) +
        (u 0 ^ 2 / (2 * γ * soundSpeed c ^ 4)) *
          (∑ α : Fin 9, d2q9Weight α * g α * d2q9Xi c α 0 * d2q9Xi c α 0) +
        (u 0 * u 1 / (γ * soundSpeed c ^ 4)) *
          (∑ α : Fin 9, d2q9Weight α * g α * d2q9Xi c α 0 * d2q9Xi c α 1) +
        (u 1 ^ 2 / (2 * γ * soundSpeed c ^ 4)) *
          (∑ α : Fin 9, d2q9Weight α * g α * d2q9Xi c α 1 * d2q9Xi c α 1) := by
  have hs : ∀ (C : ℝ) (T1 T2 : Fin 9 → ℝ), (∀ α, g α * (C * T1 α) = C * T2 α) →
      ∑ α : Fin 9, g α * (C * T1 α) = C * ∑ α : Fin 9, T2 α := by
    intro C T1 T2 h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ h α
  simp_rw [plbeEquilibrium_expand hc hγ pHat u, mul_add, Finset.sum_add_distrib]
  iterate 5 refine congrArg₂ (· + ·) ?_ ?_
  all_goals exact hs _ _ _ fun α ↦ by ring

/-- Zeroth moment of the PLBE equilibrium distribution: `∑_α f_α^{(0)} = p̂ / c_s²`. -/
theorem plbeEquilibrium_moment_zero {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 9, plbeEquilibrium c γ pHat u α = pHat / soundSpeed c ^ 2 := by
  have h := sum_mul_plbeEquilibrium hc hγ pHat u (fun _ ↦ 1)
  dsimp only at h
  simp only [one_mul, mul_one] at h
  rw [h, sum_d2q9Weight, sum_d2q9Weight_mul_xi_one, sum_d2q9Weight_mul_xi_one,
    sum_d2q9Weight_mul_xi_two, sum_d2q9Weight_mul_xi_two, sum_d2q9Weight_mul_xi_two,
    inner_self_eq]
  have hcs1 : soundSpeed c ≠ 0 := soundSpeed_ne_zero hc
  simp only [↓reduceIte, Fin.isValue]
  norm_num
  field_simp
  ring

private lemma plbeEquilibrium_moment_one_coord {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ∑ α : Fin 9, plbeEquilibrium c γ pHat u α * d2q9Xi c α i = u i := by
  have h := sum_mul_plbeEquilibrium hc hγ pHat u (fun α ↦ d2q9Xi c α i)
  dsimp only at h
  simp_rw [mul_comm (d2q9Xi c _ i) (plbeEquilibrium c γ pHat u _)] at h
  rw [h, sum_d2q9Weight_mul_xi_one, sum_d2q9Weight_mul_xi_two, sum_d2q9Weight_mul_xi_two,
    sum_d2q9Weight_mul_xi_three, sum_d2q9Weight_mul_xi_three, sum_d2q9Weight_mul_xi_three]
  have hcs1 : soundSpeed c ≠ 0 := soundSpeed_ne_zero hc
  fin_cases i <;> simp <;> field_simp

/-- First moment of the PLBE equilibrium distribution: `∑_α f_α^{(0)} ξ_α = u`. -/
theorem plbeEquilibrium_moment_one {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 9, plbeEquilibrium c γ pHat u α • d2q9Xi c α = u := by
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact plbeEquilibrium_moment_one_coord hc hγ pHat u i

/-- Second moment of the PLBE equilibrium distribution:
`∑_α ξ_{α, i} ξ_{α, j} f_α^{(0)} = p̂ δ_{ij} + (1 / γ) u_i u_j`. -/
theorem plbeEquilibrium_moment_two {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α j * plbeEquilibrium c γ pHat u α =
      pHat * (if i = j then 1 else 0) + (1 / γ) * u i * u j := by
  have h := sum_mul_plbeEquilibrium hc hγ pHat u (fun α ↦ d2q9Xi c α i * d2q9Xi c α j)
  dsimp only at h
  simp_rw [← mul_assoc] at h
  rw [h, sum_d2q9Weight_mul_xi_two, sum_d2q9Weight_mul_xi_three, sum_d2q9Weight_mul_xi_three,
    sum_d2q9Weight_mul_xi_four, sum_d2q9Weight_mul_xi_four, sum_d2q9Weight_mul_xi_four,
    inner_self_eq]
  have hcs1 : soundSpeed c ≠ 0 := soundSpeed_ne_zero hc
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Third moment of the PLBE equilibrium distribution:
`∑_α ξ_{α, i} ξ_{α, j} ξ_{α, k} f_α^{(0)} = c_s² (δ_{ij} u_k + δ_{ik} u_j + δ_{jk} u_i)`. -/
theorem plbeEquilibrium_moment_three {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i j k : Fin 2) :
    ∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * plbeEquilibrium c γ pHat u α =
      soundSpeed c ^ 2 *
        ((if i = j then 1 else 0) * u k + (if i = k then 1 else 0) * u j +
          (if j = k then 1 else 0) * u i) := by
  have h := sum_mul_plbeEquilibrium hc hγ pHat u
    (fun α ↦ d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k)
  dsimp only at h
  simp_rw [← mul_assoc] at h
  rw [h, sum_d2q9Weight_mul_xi_three, sum_d2q9Weight_mul_xi_four, sum_d2q9Weight_mul_xi_four,
    sum_d2q9Weight_mul_xi_five, sum_d2q9Weight_mul_xi_five, sum_d2q9Weight_mul_xi_five]
  have hcs1 : soundSpeed c ≠ 0 := soundSpeed_ne_zero hc
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> field_simp

/-- Zeroth moment of the D2Q9 equilibrium distribution: `∑_α f_α^{(0)} = p̂ / c_s²`. -/
theorem d2q9Equilibrium_moment_zero {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 9, d2q9Equilibrium c pHat u α = pHat / soundSpeed c ^ 2 := by
  simpa [plbeEquilibrium_one] using plbeEquilibrium_moment_zero hc one_ne_zero pHat u

/-- First moment of the D2Q9 equilibrium distribution: `∑_α f_α^{(0)} ξ_α = u`. -/
theorem d2q9Equilibrium_moment_one {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 9, d2q9Equilibrium c pHat u α • d2q9Xi c α = u := by
  simpa [plbeEquilibrium_one] using plbeEquilibrium_moment_one hc one_ne_zero pHat u

/-- Second moment of the D2Q9 equilibrium distribution:
`∑_α ξ_{α, i} ξ_{α, j} f_α^{(0)} = p̂ δ_{ij} + u_i u_j`. -/
theorem d2q9Equilibrium_moment_two {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α j * d2q9Equilibrium c pHat u α =
      pHat * (if i = j then 1 else 0) + u i * u j := by
  simpa [plbeEquilibrium_one] using plbeEquilibrium_moment_two hc one_ne_zero pHat u i j

/-- Third moment of the D2Q9 equilibrium distribution:
`∑_α ξ_{α, i} ξ_{α, j} ξ_{α, k} f_α^{(0)} = c_s² (δ_{ij} u_k + δ_{ik} u_j + δ_{jk} u_i)`. -/
theorem d2q9Equilibrium_moment_three {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i j k : Fin 2) :
    ∑ α : Fin 9, d2q9Xi c α i * d2q9Xi c α j * d2q9Xi c α k * d2q9Equilibrium c pHat u α =
      soundSpeed c ^ 2 *
        ((if i = j then 1 else 0) * u k + (if i = k then 1 else 0) * u j +
          (if j = k then 1 else 0) * u i) := by
  simpa [plbeEquilibrium_one] using plbeEquilibrium_moment_three hc one_ne_zero pHat u i j k

/-- Recovering macroscopic pressure from the D2Q9 equilibrium distribution. -/
theorem macroDensityPressure_d2q9Equilibrium {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    macroDensityPressure c (d2q9Equilibrium c pHat u) = pHat := by
  rw [macroDensityPressure_def, d2q9Equilibrium_moment_zero hc]
  exact mul_div_cancel₀ pHat (soundSpeed_sq_ne_zero hc)

/-- Recovering macroscopic velocity from the D2Q9 equilibrium distribution. -/
theorem macroVelocity_d2q9Equilibrium {c : ℝ} (hc : c ≠ 0) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    macroVelocity c (d2q9Equilibrium c pHat u) = u := by
  rw [macroVelocity_def]
  exact d2q9Equilibrium_moment_one hc pHat u

/-- Mass conservation for the scaled BGK collision operator. -/
theorem bgkCollisionScaled_sum_eq_zero {c : ℝ} (hc : c ≠ 0) (ω : ℝ) (f : Fin 9 → ℝ) :
    ∑ α : Fin 9,
      bgkCollisionScaled ω f (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α =
    0 := by
  simp only [bgkCollisionScaled_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [d2q9Equilibrium_moment_zero hc, macroDensityPressure_def]
  rw [mul_div_cancel_left₀ _ (soundSpeed_sq_ne_zero hc)]
  simp

/-- Momentum conservation for the scaled BGK collision operator. -/
theorem bgkCollisionScaled_momentum_eq_zero {c : ℝ} (hc : c ≠ 0) (ω : ℝ) (f : Fin 9 → ℝ) :
    ∑ α : Fin 9,
      bgkCollisionScaled ω f (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α •
        d2q9Xi c α =
    0 := by
  simp only [bgkCollisionScaled_apply, neg_mul, neg_smul, Finset.sum_neg_distrib,
    mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  rw [d2q9Equilibrium_moment_one hc, macroVelocity_def]
  simp

/-- Mass conservation for the unscaled BGK collision operator. -/
theorem bgkCollision_sum_eq_zero {c : ℝ} (hc : c ≠ 0) (ω : ℝ) {δt : ℝ} (hδt : δt ≠ 0)
    (f : Fin 9 → ℝ) :
    ∑ α : Fin 9,
      bgkCollision ω δt f (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α =
    0 := by
  have hscaled := bgkCollisionScaled_sum_eq_zero hc ω f
  have hmul :
      δt * ∑ α : Fin 9,
        bgkCollision ω δt f (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α =
      0 := by
    rw [Finset.mul_sum]
    simpa only [bgkCollisionScaled_eq_mul_bgkCollision hδt] using hscaled
  exact (mul_eq_zero.mp hmul).resolve_left hδt

/-- Momentum conservation for the unscaled BGK collision operator. -/
theorem bgkCollision_momentum_eq_zero {c : ℝ} (hc : c ≠ 0) (ω : ℝ) {δt : ℝ} (hδt : δt ≠ 0)
    (f : Fin 9 → ℝ) :
    ∑ α : Fin 9,
      bgkCollision ω δt f (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α •
        d2q9Xi c α =
    0 := by
  have hscaled := bgkCollisionScaled_momentum_eq_zero hc ω f
  have hmul :
      δt • ∑ α : Fin 9,
        bgkCollision ω δt f (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α •
          d2q9Xi c α =
      0 := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul, bgkCollisionScaled_eq_mul_bgkCollision hδt]
    exact hscaled
  exact (smul_eq_zero.mp hmul).resolve_left hδt

end Papers.arxiv_2611_22078

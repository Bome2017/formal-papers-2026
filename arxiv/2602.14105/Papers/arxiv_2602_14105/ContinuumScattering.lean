module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14105.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Basic

/-!
# Continuum Triple-Delta Scattering and Transfer Matrix (`arXiv:2602.14105`)

Formalization of Sec. 2.1 and Appendix A of Naomichi Hatano and Gonzalo Ordonez,
*Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem*
(`arXiv:2602.14105v1`).

## Main declarations

* `Papers.arxiv_2602_14105.tripleDeltaWave`, `Papers.arxiv_2602_14105.siegertWave`:
  piecewise continuum scattering and Siegert wavefunctions on `(-∞, -ℓ)`, `(-ℓ, 0)`, `(0, ℓ)`,
  and `(ℓ, +∞)`, satisfying the free Helmholtz equation on each open interval (`eq10`, `eq40`,
  `eq80`, `eqA10`).
* `Papers.arxiv_2602_14105.DeltaMatchingConds`, `Papers.arxiv_2602_14105.transferMat`,
  `Papers.arxiv_2602_14105.transferEntry11`: equivalence between the six delta-matching
  equations (`eqA30`), the three `2 × 2` matrix equations (`eqA50`), and the transfer matrix
  representation (`eqA70`, `eqA80`), yielding `t_amp = 1 / T₁₁` (`eq60`) and `𝒯 = 1 / ‖T₁₁‖²`
  (`eq70`). (Signs in App. A L2583--2620 are verified exact.)

## Source correspondence

* `RMP-Hatano-Ordonez.tex`: Sec. 2.1 (`subsec2-1`, L162--232), App. A (`appA-1`, L2481--2692).
-/

public section

namespace Papers.arxiv_2602_14105

open scoped ComplexConjugate Matrix Topology
open Filter

noncomputable section

/-! ### Section 1: Piecewise Wavefunctions and Free Helmholtz Equation -/

/-- Piecewise continuum wavefunction on `ℝ` for the triple-delta potential with region amplitudes
`(A, B)` on `(-∞, -ℓ)`, `(J, M)` on `[-ℓ, 0)`, `(F, G)` on `[0, ℓ)`, and `C` on `[ℓ, +∞)`
(`eq40`, `eqA10`). -/
def tripleDeltaWave (p : TripleDeltaPotential) (K A B J M F G C : ℂ) (x : ℝ) : ℂ :=
  if x < -p.ell then A * Complex.exp (Complex.I * K * x) + B * Complex.exp (-Complex.I * K * x)
  else if x < 0 then J * Complex.exp (Complex.I * K * x) + M * Complex.exp (-Complex.I * K * x)
  else if x < p.ell then F * Complex.exp (Complex.I * K * x) + G * Complex.exp (-Complex.I * K * x)
  else C * Complex.exp (Complex.I * K * x)

theorem tripleDeltaWave_def (p : TripleDeltaPotential) (K A B J M F G C : ℂ) (x : ℝ) :
    tripleDeltaWave p K A B J M F G C x =
      if x < -p.ell then A * Complex.exp (Complex.I * K * x) + B * Complex.exp (-Complex.I * K * x)
      else if x < 0 then J * Complex.exp (Complex.I * K * x) + M * Complex.exp (-Complex.I * K * x)
      else if x < p.ell then
        F * Complex.exp (Complex.I * K * x) + G * Complex.exp (-Complex.I * K * x)
      else C * Complex.exp (Complex.I * K * x) := by rfl

@[simp, grind =]
theorem tripleDeltaWave_lt_neg_ell (p : TripleDeltaPotential) (K A B J M F G C : ℂ) {x : ℝ}
    (hx : x < -p.ell) : tripleDeltaWave p K A B J M F G C x =
      A * Complex.exp (Complex.I * K * x) + B * Complex.exp (-Complex.I * K * x) := by
  rw [tripleDeltaWave_def]; split_ifs; rfl

@[simp, grind =]
theorem tripleDeltaWave_Ico_neg_ell_zero (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hlo : -p.ell ≤ x) (hhi : x < 0) : tripleDeltaWave p K A B J M F G C x =
      J * Complex.exp (Complex.I * K * x) + M * Complex.exp (-Complex.I * K * x) := by
  rw [tripleDeltaWave_def]; split_ifs <;> first | rfl | exfalso; linarith

@[simp, grind =]
theorem tripleDeltaWave_Ico_zero_ell (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hlo : 0 ≤ x) (hhi : x < p.ell) : tripleDeltaWave p K A B J M F G C x =
      F * Complex.exp (Complex.I * K * x) + G * Complex.exp (-Complex.I * K * x) := by
  rw [tripleDeltaWave_def]; split_ifs <;> first | rfl | exfalso; linarith [p.hℓ]

@[simp, grind =]
theorem tripleDeltaWave_ge_ell (p : TripleDeltaPotential) (K A B J M F G C : ℂ) {x : ℝ}
    (hx : p.ell ≤ x) :
    tripleDeltaWave p K A B J M F G C x = C * Complex.exp (Complex.I * K * x) := by
  rw [tripleDeltaWave_def]; split_ifs <;> first | rfl | exfalso; linarith [p.hℓ]

/-- Siegert outgoing-only wavefunction obtained by setting `A = 0` (`eq80`). -/
def siegertWave (p : TripleDeltaPotential) (K B J M F G C : ℂ) (x : ℝ) : ℂ :=
  tripleDeltaWave p K 0 B J M F G C x

theorem siegertWave_def (p : TripleDeltaPotential) (K B J M F G C : ℂ) (x : ℝ) :
    siegertWave p K B J M F G C x = tripleDeltaWave p K 0 B J M F G C x := by rfl

@[simp, grind =]
theorem siegertWave_apply (p : TripleDeltaPotential) (K B J M F G C : ℂ) (x : ℝ) :
    siegertWave p K B J M F G C x = tripleDeltaWave p K 0 B J M F G C x := by rfl

private lemma hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * y)) (c * Complex.exp (c * x)) x := by
  have hlin : HasDerivAt (fun y : ℂ ↦ c * y) c x := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul c
  rw [mul_comm c]
  exact ((Complex.hasDerivAt_exp (c * x)).comp (x : ℂ) hlin).comp_ofReal

private lemma hasDerivAt_planeWave (K c₁ c₂ : ℂ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ c₁ * Complex.exp (Complex.I * K * y) +
        c₂ * Complex.exp (-Complex.I * K * y))
      (c₁ * (Complex.I * K) * Complex.exp (Complex.I * K * x) +
        c₂ * (-Complex.I * K) * Complex.exp (-Complex.I * K * x)) x := by
  have he1 := (hasDerivAt_cexp_mul (Complex.I * K) x).const_mul c₁
  have he2 := (hasDerivAt_cexp_mul (-Complex.I * K) x).const_mul c₂
  convert he1.add he2 using 1
  ring

private lemma helmholtz_of_eventuallyEq (p : TripleDeltaPotential) (K c₁ c₂ : ℂ) {ψ : ℝ → ℂ}
    {x : ℝ} (hEq : ψ =ᶠ[𝓝 x] fun y : ℝ ↦
      c₁ * Complex.exp (Complex.I * K * y) + c₂ * Complex.exp (-Complex.I * K * y)) :
    -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * deriv (deriv ψ) x = p.energy K * ψ x := by
  have hderiv_ev : deriv ψ =ᶠ[𝓝 x] fun y : ℝ ↦ c₁ * (Complex.I * K) *
      Complex.exp (Complex.I * K * y) + c₂ * (-Complex.I * K) * Complex.exp (-Complex.I * K * y) :=
    hEq.deriv.mono fun y hy ↦ by rw [hy, (hasDerivAt_planeWave K c₁ c₂ y).deriv]
  have hd2 : deriv (deriv ψ) x =
      c₁ * (Complex.I * K) * (Complex.I * K) * Complex.exp (Complex.I * K * x) +
        c₂ * (-Complex.I * K) * (-Complex.I * K) * Complex.exp (-Complex.I * K * x) := by
    rw [hderiv_ev.deriv.self_of_nhds]
    exact (hasDerivAt_planeWave K (c₁ * (Complex.I * K)) (c₂ * (-Complex.I * K)) x).deriv
  rw [hd2, hEq.self_of_nhds, TripleDeltaPotential.energy_apply]
  have hm : (p.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hm.ne'
  rw [mul_assoc c₁, show Complex.I * K * (Complex.I * K) = -K ^ 2 by
      linear_combination K ^ 2 * Complex.I_sq, mul_assoc c₂,
    show -Complex.I * K * (-Complex.I * K) = -K ^ 2 by linear_combination K ^ 2 * Complex.I_sq]
  field_simp [hm]; ring

private lemma wave_nhds_left (p : TripleDeltaPotential) (K A B J M F G C : ℂ) {x : ℝ}
    (hx : x ∈ Set.Iio (-p.ell)) : tripleDeltaWave p K A B J M F G C =ᶠ[𝓝 x] fun y : ℝ ↦
      A * Complex.exp (Complex.I * K * y) + B * Complex.exp (-Complex.I * K * y) :=
  eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ hy ↦
    tripleDeltaWave_lt_neg_ell p K A B J M F G C hy

private lemma wave_nhds_midLeft (p : TripleDeltaPotential) (K A B J M F G C : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-p.ell) 0) : tripleDeltaWave p K A B J M F G C =ᶠ[𝓝 x] fun y : ℝ ↦
      J * Complex.exp (Complex.I * K * y) + M * Complex.exp (-Complex.I * K * y) :=
  eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦
    tripleDeltaWave_Ico_neg_ell_zero p K A B J M F G C hy.1.le hy.2

private lemma wave_nhds_midRight (p : TripleDeltaPotential) (K A B J M F G C : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 p.ell) : tripleDeltaWave p K A B J M F G C =ᶠ[𝓝 x] fun y : ℝ ↦
      F * Complex.exp (Complex.I * K * y) + G * Complex.exp (-Complex.I * K * y) :=
  eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦
    tripleDeltaWave_Ico_zero_ell p K A B J M F G C hy.1.le hy.2

private lemma wave_nhds_right (p : TripleDeltaPotential) (K A B J M F G C : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioi p.ell) : tripleDeltaWave p K A B J M F G C =ᶠ[𝓝 x] fun y : ℝ ↦
      C * Complex.exp (Complex.I * K * y) + 0 * Complex.exp (-Complex.I * K * y) :=
  eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ by
    simp [tripleDeltaWave_ge_ell p K A B J M F G C hy.le]

/-- On `(-∞, -ℓ)`, `tripleDeltaWave` satisfies the free Helmholtz equation (`eq10`, `eq40`). -/
theorem tripleDeltaWave_helmholtz_left (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hx : x ∈ Set.Iio (-p.ell)) : -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
      deriv (deriv (tripleDeltaWave p K A B J M F G C)) x =
      p.energy K * tripleDeltaWave p K A B J M F G C x :=
  helmholtz_of_eventuallyEq p K A B (wave_nhds_left p K A B J M F G C hx)

/-- On `(-ℓ, 0)`, `tripleDeltaWave` satisfies the free Helmholtz equation (`eq10`, `eqA10`). -/
theorem tripleDeltaWave_helmholtz_midLeft (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-p.ell) 0) : -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
      deriv (deriv (tripleDeltaWave p K A B J M F G C)) x =
      p.energy K * tripleDeltaWave p K A B J M F G C x :=
  helmholtz_of_eventuallyEq p K J M (wave_nhds_midLeft p K A B J M F G C hx)

/-- On `(0, ℓ)`, `tripleDeltaWave` satisfies the free Helmholtz equation (`eq10`, `eqA10`). -/
theorem tripleDeltaWave_helmholtz_midRight (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 p.ell) : -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
      deriv (deriv (tripleDeltaWave p K A B J M F G C)) x =
      p.energy K * tripleDeltaWave p K A B J M F G C x :=
  helmholtz_of_eventuallyEq p K F G (wave_nhds_midRight p K A B J M F G C hx)

/-- On `(ℓ, +∞)`, `tripleDeltaWave` satisfies the free Helmholtz equation (`eq10`, `eq40`). -/
theorem tripleDeltaWave_helmholtz_right (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioi p.ell) : -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
      deriv (deriv (tripleDeltaWave p K A B J M F G C)) x =
      p.energy K * tripleDeltaWave p K A B J M F G C x :=
  helmholtz_of_eventuallyEq p K C 0 (wave_nhds_right p K A B J M F G C hx)

/-- Outside `{-ℓ, 0, ℓ}`, `tripleDeltaWave` satisfies the free Helmholtz equation (`eq10`). -/
theorem tripleDeltaWave_helmholtz_of_ne (p : TripleDeltaPotential) (K A B J M F G C : ℂ)
    {x : ℝ} (hm : x ≠ -p.ell) (hz : x ≠ 0) (hp : x ≠ p.ell) :
    -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
        deriv (deriv (tripleDeltaWave p K A B J M F G C)) x =
      p.energy K * tripleDeltaWave p K A B J M F G C x := by
  rcases lt_trichotomy x (-p.ell) with h1 | rfl | h1
  · exact tripleDeltaWave_helmholtz_left p K A B J M F G C h1
  · exact absurd rfl hm
  · rcases lt_trichotomy x 0 with h2 | rfl | h2
    · exact tripleDeltaWave_helmholtz_midLeft p K A B J M F G C ⟨h1, h2⟩
    · exact absurd rfl hz
    · rcases lt_trichotomy x p.ell with h3 | rfl | h3
      · exact tripleDeltaWave_helmholtz_midRight p K A B J M F G C ⟨h2, h3⟩
      · exact absurd rfl hp
      · exact tripleDeltaWave_helmholtz_right p K A B J M F G C h3

private lemma siegertWave_symm_aux (p : TripleDeltaPotential) (K σ F G C : ℂ) {x : ℝ}
    (hm : x ≠ -p.ell) (hz : x ≠ 0) (hp : x ≠ p.ell) (hσ : σ = 1 ∨ σ = -1) :
    siegertWave p K (σ * C) (σ * G) (σ * F) F G C (-x) =
      σ * siegertWave p K (σ * C) (σ * G) (σ * F) F G C x := by
  have he1 : Complex.I * K * ((-x : ℝ) : ℂ) = -Complex.I * K * x := by push_cast; ring
  have he2 : -Complex.I * K * ((-x : ℝ) : ℂ) = Complex.I * K * x := by push_cast; ring
  rcases lt_trichotomy x (-p.ell) with h1 | rfl | h1
  · rw [siegertWave_apply, siegertWave_apply,
      tripleDeltaWave_ge_ell p K 0 (σ * C) (σ * G) (σ * F) F G C (by linarith),
      tripleDeltaWave_lt_neg_ell p K 0 (σ * C) (σ * G) (σ * F) F G C h1, he1, zero_mul, zero_add]
    rcases hσ with rfl | rfl <;> ring
  · exact absurd rfl hm
  · rcases lt_trichotomy x 0 with h2 | rfl | h2
    · rw [siegertWave_apply, siegertWave_apply,
        tripleDeltaWave_Ico_zero_ell p K 0 (σ * C) (σ * G) (σ * F) F G C
          (by linarith) (by linarith),
        tripleDeltaWave_Ico_neg_ell_zero p K 0 (σ * C) (σ * G) (σ * F) F G C h1.le h2, he1, he2]
      rcases hσ with rfl | rfl <;> ring
    · exact absurd rfl hz
    · rcases lt_trichotomy x p.ell with h3 | rfl | h3
      · rw [siegertWave_apply, siegertWave_apply,
          tripleDeltaWave_Ico_neg_ell_zero p K 0 (σ * C) (σ * G) (σ * F) F G C
            (by linarith) (by linarith),
          tripleDeltaWave_Ico_zero_ell p K 0 (σ * C) (σ * G) (σ * F) F G C h2.le h3, he1, he2]
        rcases hσ with rfl | rfl <;> ring
      · exact absurd rfl hp
      · rw [siegertWave_apply, siegertWave_apply,
          tripleDeltaWave_lt_neg_ell p K 0 (σ * C) (σ * G) (σ * F) F G C (by linarith),
          tripleDeltaWave_ge_ell p K 0 (σ * C) (σ * G) (σ * F) F G C h3.le, he2]
        ring

/-- For `B = σ C, J = F, M = G = σ F` (`σ = ±1`), `siegertWave` has parity `σ` outside
`{-ℓ, 0, ℓ}` (`eq93`, `eq90`). -/
theorem siegertWave_parity_symm (p : TripleDeltaPotential) (K σ F C : ℂ) {x : ℝ}
    (hm : x ≠ -p.ell) (hz : x ≠ 0) (hp : x ≠ p.ell) (hσ : σ = 1 ∨ σ = -1) :
    siegertWave p K (σ * C) F (σ * F) F (σ * F) C (-x) =
      σ * siegertWave p K (σ * C) F (σ * F) F (σ * F) C x := by
  have hsq : σ * (σ * F) = F := by rcases hσ with rfl | rfl <;> ring
  simpa [hsq] using siegertWave_symm_aux p K σ F (σ * F) C hm hz hp hσ

/-- For `B = C, J = G, M = F`, `siegertWave` is an even function outside `{-ℓ, 0, ℓ}`
(`eq90`). -/
theorem siegertWave_even_symm (p : TripleDeltaPotential) (K F G C : ℂ) {x : ℝ}
    (hm : x ≠ -p.ell) (hz : x ≠ 0) (hp : x ≠ p.ell) :
    siegertWave p K C G F F G C (-x) = siegertWave p K C G F F G C x := by
  simpa using siegertWave_symm_aux p K 1 F G C hm hz hp (Or.inl rfl)

/-! ### Section 2: Delta-Matching Conditions and Matrix Equations (`eqA20`--`eqA50`) -/

/-- The six delta-potential connection equations at `x = -ℓ`, `x = 0`, and `x = +ℓ` (`eqA30`). -/
def DeltaMatchingConds (p : TripleDeltaPotential) (K A B J M F G C : ℂ) : Prop :=
  (A * Complex.exp (-Complex.I * K * p.ell) + B * Complex.exp (Complex.I * K * p.ell) =
      J * Complex.exp (-Complex.I * K * p.ell) + M * Complex.exp (Complex.I * K * p.ell)) ∧
  (Complex.I * K * A * Complex.exp (-Complex.I * K * p.ell) -
        Complex.I * K * B * Complex.exp (Complex.I * K * p.ell) =
      Complex.I * K * J * Complex.exp (-Complex.I * K * p.ell) -
        Complex.I * K * M * Complex.exp (Complex.I * K * p.ell) -
        (p.v₁ : ℂ) * (A * Complex.exp (-Complex.I * K * p.ell) +
          B * Complex.exp (Complex.I * K * p.ell) + J * Complex.exp (-Complex.I * K * p.ell) +
          M * Complex.exp (Complex.I * K * p.ell))) ∧
  (J + M = F + G) ∧
  (Complex.I * K * J - Complex.I * K * M =
      Complex.I * K * F - Complex.I * K * G + (p.v₀ : ℂ) * (J + M + F + G)) ∧
  (F * Complex.exp (Complex.I * K * p.ell) + G * Complex.exp (-Complex.I * K * p.ell) =
      C * Complex.exp (Complex.I * K * p.ell)) ∧
  (Complex.I * K * F * Complex.exp (Complex.I * K * p.ell) -
        Complex.I * K * G * Complex.exp (-Complex.I * K * p.ell) =
      Complex.I * K * C * Complex.exp (Complex.I * K * p.ell) -
        (p.v₁ : ℂ) * (F * Complex.exp (Complex.I * K * p.ell) +
          G * Complex.exp (-Complex.I * K * p.ell) + C * Complex.exp (Complex.I * K * p.ell)))

theorem deltaMatchingConds_def (p : TripleDeltaPotential) (K A B J M F G C : ℂ) :
    DeltaMatchingConds p K A B J M F G C ↔
      (A * Complex.exp (-Complex.I * K * p.ell) + B * Complex.exp (Complex.I * K * p.ell) =
          J * Complex.exp (-Complex.I * K * p.ell) + M * Complex.exp (Complex.I * K * p.ell)) ∧
      (Complex.I * K * A * Complex.exp (-Complex.I * K * p.ell) -
            Complex.I * K * B * Complex.exp (Complex.I * K * p.ell) =
          Complex.I * K * J * Complex.exp (-Complex.I * K * p.ell) -
            Complex.I * K * M * Complex.exp (Complex.I * K * p.ell) -
            (p.v₁ : ℂ) * (A * Complex.exp (-Complex.I * K * p.ell) +
              B * Complex.exp (Complex.I * K * p.ell) + J * Complex.exp (-Complex.I * K * p.ell) +
              M * Complex.exp (Complex.I * K * p.ell))) ∧
      (J + M = F + G) ∧ (Complex.I * K * J - Complex.I * K * M =
          Complex.I * K * F - Complex.I * K * G + (p.v₀ : ℂ) * (J + M + F + G)) ∧
      (F * Complex.exp (Complex.I * K * p.ell) + G * Complex.exp (-Complex.I * K * p.ell) =
          C * Complex.exp (Complex.I * K * p.ell)) ∧
      (Complex.I * K * F * Complex.exp (Complex.I * K * p.ell) -
            Complex.I * K * G * Complex.exp (-Complex.I * K * p.ell) =
          Complex.I * K * C * Complex.exp (Complex.I * K * p.ell) -
            (p.v₁ : ℂ) * (F * Complex.exp (Complex.I * K * p.ell) +
              G * Complex.exp (-Complex.I * K * p.ell) +
              C * Complex.exp (Complex.I * K * p.ell))) := by rfl

private lemma tendsto_wave_and_deriv {ψ : ℝ → ℂ} {K c₁ c₂ : ℂ} {x₀ : ℝ} {s : Filter ℝ}
    (hs : s ≤ 𝓝 x₀) (hEv : ∀ᶠ y in s, ψ =ᶠ[𝓝 y] fun z : ℝ ↦
      c₁ * Complex.exp (Complex.I * K * z) + c₂ * Complex.exp (-Complex.I * K * z)) :
    Tendsto ψ s (𝓝 (c₁ * Complex.exp (Complex.I * K * x₀) +
        c₂ * Complex.exp (-Complex.I * K * x₀))) ∧ Tendsto (deriv ψ) s
      (𝓝 (Complex.I * K * c₁ * Complex.exp (Complex.I * K * x₀) -
        Complex.I * K * c₂ * Complex.exp (-Complex.I * K * x₀))) := by
  have hval_ev : ψ =ᶠ[s] fun z : ℝ ↦
      c₁ * Complex.exp (Complex.I * K * z) + c₂ * Complex.exp (-Complex.I * K * z) :=
    Filter.Eventually.mono hEv fun _ hy ↦ hy.self_of_nhds
  have hderiv_ev : deriv ψ =ᶠ[s] fun z : ℝ ↦ c₁ * (Complex.I * K) *
      Complex.exp (Complex.I * K * z) + c₂ * (-Complex.I * K) * Complex.exp (-Complex.I * K * z) :=
    Filter.Eventually.mono hEv fun y hy ↦ by
      rw [hy.deriv.self_of_nhds, (hasDerivAt_planeWave K c₁ c₂ y).deriv]
  refine ⟨((hasDerivAt_planeWave K c₁ c₂ x₀).continuousAt.tendsto.mono_left hs).congr'
    hval_ev.symm, ?_⟩
  convert ((hasDerivAt_planeWave K (c₁ * (Complex.I * K))
    (c₂ * (-Complex.I * K)) x₀).continuousAt.tendsto.mono_left hs).congr'
    hderiv_ev.symm using 2; ring

/-- One-sided limit continuity and derivative-jump formulation (`eqA20`) of the delta-matching
conditions for `tripleDeltaWave`, proved equivalent to `DeltaMatchingConds` (`eqA30`). -/
theorem deltaMatchingConds_iff_oneSidedLimits (p : TripleDeltaPotential) (K A B J M F G C : ℂ) :
    DeltaMatchingConds p K A B J M F G C ↔
      ∃ ψL_neg ψR_neg ψ'L_neg ψ'R_neg ψL_0 ψR_0 ψ'L_0 ψ'R_0 ψL_pos ψR_pos ψ'L_pos ψ'R_pos : ℂ,
        let ψ := tripleDeltaWave p K A B J M F G C
        Tendsto ψ (𝓝[<] (-p.ell)) (𝓝 ψL_neg) ∧ Tendsto ψ (𝓝[>] (-p.ell)) (𝓝 ψR_neg) ∧
        Tendsto (deriv ψ) (𝓝[<] (-p.ell)) (𝓝 ψ'L_neg) ∧
        Tendsto (deriv ψ) (𝓝[>] (-p.ell)) (𝓝 ψ'R_neg) ∧
        Tendsto ψ (𝓝[<] 0) (𝓝 ψL_0) ∧ Tendsto ψ (𝓝[>] 0) (𝓝 ψR_0) ∧
        Tendsto (deriv ψ) (𝓝[<] 0) (𝓝 ψ'L_0) ∧ Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 ψ'R_0) ∧
        Tendsto ψ (𝓝[<] p.ell) (𝓝 ψL_pos) ∧ Tendsto ψ (𝓝[>] p.ell) (𝓝 ψR_pos) ∧
        Tendsto (deriv ψ) (𝓝[<] p.ell) (𝓝 ψ'L_pos) ∧
        Tendsto (deriv ψ) (𝓝[>] p.ell) (𝓝 ψ'R_pos) ∧
        ψL_neg = ψR_neg ∧ ψ'L_neg = ψ'R_neg - 2 * (p.v₁ : ℂ) * ψL_neg ∧
        ψL_0 = ψR_0 ∧ ψ'L_0 = ψ'R_0 + 2 * (p.v₀ : ℂ) * ψL_0 ∧
        ψL_pos = ψR_pos ∧ ψ'L_pos = ψ'R_pos - 2 * (p.v₁ : ℂ) * ψR_pos := by
  have heL : Complex.I * K * ((-p.ell : ℝ) : ℂ) = -Complex.I * K * p.ell := by push_cast; ring
  have heR : -Complex.I * K * ((-p.ell : ℝ) : ℂ) = Complex.I * K * p.ell := by push_cast; ring
  obtain ⟨h1L, hd1L⟩ := tendsto_wave_and_deriv nhdsWithin_le_nhds
    (eventually_of_mem self_mem_nhdsWithin fun _ ↦ wave_nhds_left p K A B J M F G C)
  obtain ⟨h1R, hd1R⟩ := tendsto_wave_and_deriv nhdsWithin_le_nhds (eventually_of_mem
    (Ioo_mem_nhdsGT (by linarith [p.hℓ])) fun _ ↦ wave_nhds_midLeft p K A B J M F G C)
  obtain ⟨h2L, hd2L⟩ := tendsto_wave_and_deriv nhdsWithin_le_nhds (eventually_of_mem
    (Ioo_mem_nhdsLT (by linarith [p.hℓ])) fun _ ↦ wave_nhds_midLeft p K A B J M F G C)
  obtain ⟨h2R, hd2R⟩ := tendsto_wave_and_deriv nhdsWithin_le_nhds
    (eventually_of_mem (Ioo_mem_nhdsGT p.hℓ) fun _ ↦ wave_nhds_midRight p K A B J M F G C)
  obtain ⟨h3L, hd3L⟩ := tendsto_wave_and_deriv nhdsWithin_le_nhds
    (eventually_of_mem (Ioo_mem_nhdsLT p.hℓ) fun _ ↦ wave_nhds_midRight p K A B J M F G C)
  obtain ⟨h3R, hd3R⟩ := tendsto_wave_and_deriv nhdsWithin_le_nhds
    (eventually_of_mem self_mem_nhdsWithin fun _ ↦ wave_nhds_right p K A B J M F G C)
  rw [heL, heR] at h1L hd1L h1R hd1R
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul, add_zero,
    sub_zero] at h2L hd2L h2R hd2R h3R hd3R
  constructor
  · intro h; rcases (deltaMatchingConds_def p K A B J M F G C).mp h with ⟨e1, e2, e3, e4, e5, e6⟩
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1L, h1R, hd1L, hd1R, h2L, h2R, hd2L, hd2R,
      h3L, h3R, hd3L, hd3R, e1, by linear_combination e2 + (p.v₁ : ℂ) * e1, e3,
      by linear_combination e4 - (p.v₀ : ℂ) * e3, e5, by linear_combination e6 - (p.v₁ : ℂ) * e5⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        t1L, t1R, td1L, td1R, t2L, t2R, td2L, td2R, t3L, t3R, td3L, td3R, e1, e2, e3, e4, e5, e6⟩
    obtain rfl := tendsto_nhds_unique t1L h1L; obtain rfl := tendsto_nhds_unique t1R h1R
    obtain rfl := tendsto_nhds_unique td1L hd1L; obtain rfl := tendsto_nhds_unique td1R hd1R
    obtain rfl := tendsto_nhds_unique t2L h2L; obtain rfl := tendsto_nhds_unique t2R h2R
    obtain rfl := tendsto_nhds_unique td2L hd2L; obtain rfl := tendsto_nhds_unique td2R hd2R
    obtain rfl := tendsto_nhds_unique t3L h3L; obtain rfl := tendsto_nhds_unique t3R h3R
    obtain rfl := tendsto_nhds_unique td3L hd3L; obtain rfl := tendsto_nhds_unique td3R hd3R
    exact (deltaMatchingConds_def p K A B J M F G C).mpr ⟨e1,
      by linear_combination e2 - (p.v₁ : ℂ) * e1, e3, by linear_combination e4 + (p.v₀ : ℂ) * e3,
      e5, by linear_combination e6 + (p.v₁ : ℂ) * e5⟩

/-- Explicit `2 × 2` complex matrix constructor `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

theorem mat2_def (a b c d : ℂ) : mat2 a b c d = Matrix.of fun i j ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by rfl

@[simp] theorem mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := by rfl

private lemma mat2_eq_iff (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩,
   by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

private lemma mat2_smul (k a b c d : ℂ) : k • mat2 a b c d = mat2 (k * a) (k * b) (k * c) (k * d) :=
  by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_mulVec (a b c d x y : ℂ) :
    mat2 a b c d *ᵥ ![x, y] = ![a * x + b * y, c * x + d * y] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma vec2_eq_iff (x₁ y₁ x₂ y₂ : ℂ) :
    (![x₁, y₁] : Fin 2 → ℂ) = ![x₂, y₂] ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Left outer matching matrix at `x = -ℓ` (`eqA50`, first LHS). -/
def leftOutMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.exp (-Complex.I * K * p.ell)) (Complex.exp (Complex.I * K * p.ell))
    ((Complex.I * K + p.v₁) * Complex.exp (-Complex.I * K * p.ell))
    ((-Complex.I * K + p.v₁) * Complex.exp (Complex.I * K * p.ell))

/-- Left inner matching matrix at `x = -ℓ` (`eqA50`, first RHS). -/
def leftInMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.exp (-Complex.I * K * p.ell)) (Complex.exp (Complex.I * K * p.ell))
    ((Complex.I * K - p.v₁) * Complex.exp (-Complex.I * K * p.ell))
    ((-Complex.I * K - p.v₁) * Complex.exp (Complex.I * K * p.ell))

/-- Central left matching matrix at `x = 0` (`eqA50`, second LHS). -/
def centerLeftMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 1 1 (Complex.I * K - p.v₀) (-Complex.I * K - p.v₀)

/-- Central right matching matrix at `x = 0` (`eqA50`, second RHS). -/
def centerRightMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 1 1 (Complex.I * K + p.v₀) (-Complex.I * K + p.v₀)

/-- Right inner matching matrix at `x = +ℓ` (`eqA50c`, third LHS). -/
def rightInMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.exp (Complex.I * K * p.ell)) (Complex.exp (-Complex.I * K * p.ell))
    ((Complex.I * K + p.v₁) * Complex.exp (Complex.I * K * p.ell))
    ((-Complex.I * K + p.v₁) * Complex.exp (-Complex.I * K * p.ell))

/-- Right outer matching matrix at `x = +ℓ` (`eqA50c`, third RHS). -/
def rightOutMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.exp (Complex.I * K * p.ell)) (Complex.exp (-Complex.I * K * p.ell))
    ((Complex.I * K - p.v₁) * Complex.exp (Complex.I * K * p.ell))
    ((-Complex.I * K - p.v₁) * Complex.exp (-Complex.I * K * p.ell))

theorem leftOutMat_def (p : TripleDeltaPotential) (K : ℂ) : leftOutMat p K =
    mat2 (Complex.exp (-Complex.I * K * p.ell)) (Complex.exp (Complex.I * K * p.ell))
      ((Complex.I * K + p.v₁) * Complex.exp (-Complex.I * K * p.ell))
      ((-Complex.I * K + p.v₁) * Complex.exp (Complex.I * K * p.ell)) := by rfl

theorem leftInMat_def (p : TripleDeltaPotential) (K : ℂ) : leftInMat p K =
    mat2 (Complex.exp (-Complex.I * K * p.ell)) (Complex.exp (Complex.I * K * p.ell))
      ((Complex.I * K - p.v₁) * Complex.exp (-Complex.I * K * p.ell))
      ((-Complex.I * K - p.v₁) * Complex.exp (Complex.I * K * p.ell)) := by rfl

theorem centerLeftMat_def (p : TripleDeltaPotential) (K : ℂ) :
    centerLeftMat p K = mat2 1 1 (Complex.I * K - p.v₀) (-Complex.I * K - p.v₀) := by rfl

theorem centerRightMat_def (p : TripleDeltaPotential) (K : ℂ) :
    centerRightMat p K = mat2 1 1 (Complex.I * K + p.v₀) (-Complex.I * K + p.v₀) := by rfl

theorem rightInMat_def (p : TripleDeltaPotential) (K : ℂ) : rightInMat p K =
    mat2 (Complex.exp (Complex.I * K * p.ell)) (Complex.exp (-Complex.I * K * p.ell))
      ((Complex.I * K + p.v₁) * Complex.exp (Complex.I * K * p.ell))
      ((-Complex.I * K + p.v₁) * Complex.exp (-Complex.I * K * p.ell)) := by rfl

theorem rightOutMat_def (p : TripleDeltaPotential) (K : ℂ) : rightOutMat p K =
    mat2 (Complex.exp (Complex.I * K * p.ell)) (Complex.exp (-Complex.I * K * p.ell))
      ((Complex.I * K - p.v₁) * Complex.exp (Complex.I * K * p.ell))
      ((-Complex.I * K - p.v₁) * Complex.exp (-Complex.I * K * p.ell)) := by rfl

/-- Equivalence between the six delta-connection equations (`eqA30`) and the three `2 × 2`
matrix matching equations (`eqA50`). -/
theorem deltaMatchingConds_iff_matrixEqs (p : TripleDeltaPotential) (K A B J M F G C : ℂ) :
    DeltaMatchingConds p K A B J M F G C ↔
      leftOutMat p K *ᵥ ![A, B] = leftInMat p K *ᵥ ![J, M] ∧
      centerLeftMat p K *ᵥ ![J, M] = centerRightMat p K *ᵥ ![F, G] ∧
      rightInMat p K *ᵥ ![F, G] = rightOutMat p K *ᵥ ![C, 0] := by
  rw [deltaMatchingConds_def, leftOutMat_def, leftInMat_def, centerLeftMat_def, centerRightMat_def,
    rightInMat_def, rightOutMat_def]; simp only [mat2_mulVec, vec2_eq_iff]
  exact ⟨fun ⟨e1, e2, e3, e4, e5, e6⟩ ↦ ⟨⟨by linear_combination e1, by linear_combination e2⟩,
      ⟨by linear_combination e3, by linear_combination e4⟩,
      ⟨by linear_combination e5, by linear_combination e6⟩⟩,
    fun ⟨⟨m1, m2⟩, ⟨m3, m4⟩, ⟨m5, m6⟩⟩ ↦ ⟨by linear_combination m1, by linear_combination m2,
      by linear_combination m3, by linear_combination m4, by linear_combination m5,
      by linear_combination m6⟩⟩

/-! ### Section 3: Transfer Matrix, `T₁₁`, and Transmission (`eqA70`, `eqA80`, `eq60`, `eq70`) -/

/-- Scaled adjugate factor `(2 i K) (leftOutMat p K)⁻¹` (App. A, L2589--2592). -/
def leftOutInvFactor (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((Complex.I * K - p.v₁) * Complex.exp (Complex.I * K * p.ell))
    (Complex.exp (Complex.I * K * p.ell))
    ((Complex.I * K + p.v₁) * Complex.exp (-Complex.I * K * p.ell))
    (-Complex.exp (-Complex.I * K * p.ell))

/-- Scaled adjugate factor `(2 i K) (centerLeftMat p K)⁻¹` (App. A, L2599--2602). -/
def centerLeftInvFactor (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.I * K + p.v₀) 1 (Complex.I * K - p.v₀) (-1)

/-- Scaled adjugate factor `(2 i K) (rightInMat p K)⁻¹` (App. A, L2609--2612). -/
def rightInInvFactor (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((Complex.I * K - p.v₁) * Complex.exp (-Complex.I * K * p.ell))
    (Complex.exp (-Complex.I * K * p.ell))
    ((Complex.I * K + p.v₁) * Complex.exp (Complex.I * K * p.ell))
    (-Complex.exp (Complex.I * K * p.ell))

theorem leftOutInvFactor_def (p : TripleDeltaPotential) (K : ℂ) : leftOutInvFactor p K =
    mat2 ((Complex.I * K - p.v₁) * Complex.exp (Complex.I * K * p.ell))
      (Complex.exp (Complex.I * K * p.ell))
      ((Complex.I * K + p.v₁) * Complex.exp (-Complex.I * K * p.ell))
      (-Complex.exp (-Complex.I * K * p.ell)) := by rfl

theorem centerLeftInvFactor_def (p : TripleDeltaPotential) (K : ℂ) :
    centerLeftInvFactor p K = mat2 (Complex.I * K + p.v₀) 1 (Complex.I * K - p.v₀) (-1) := by rfl

theorem rightInInvFactor_def (p : TripleDeltaPotential) (K : ℂ) : rightInInvFactor p K =
    mat2 ((Complex.I * K - p.v₁) * Complex.exp (-Complex.I * K * p.ell))
      (Complex.exp (-Complex.I * K * p.ell))
      ((Complex.I * K + p.v₁) * Complex.exp (Complex.I * K * p.ell))
      (-Complex.exp (Complex.I * K * p.ell)) := by rfl

private lemma exp_mul_eq_one {a b : ℂ} (h : a + b = 0) : Complex.exp a * Complex.exp b = 1 := by
  rw [← Complex.exp_add, h, Complex.exp_zero]

private lemma exp_mul_eq {a b c : ℂ} (h : a + b = c) :
    Complex.exp a * Complex.exp b = Complex.exp c := by rw [← Complex.exp_add, h]

private lemma exp_iK_pn (K : ℂ) (ℓ : ℝ) :
    Complex.exp (Complex.I * K * ℓ) * Complex.exp (-Complex.I * K * ℓ) = 1 :=
  exp_mul_eq_one (by ring)

private lemma exp_iK_np (K : ℂ) (ℓ : ℝ) :
    Complex.exp (-Complex.I * K * ℓ) * Complex.exp (Complex.I * K * ℓ) = 1 :=
  exp_mul_eq_one (by ring)

private lemma exp_iK_pp (K : ℂ) (ℓ : ℝ) :
    Complex.exp (Complex.I * K * ℓ) * Complex.exp (Complex.I * K * ℓ) =
      Complex.exp (2 * Complex.I * K * ℓ) := exp_mul_eq (by ring)

private lemma exp_iK_nn (K : ℂ) (ℓ : ℝ) :
    Complex.exp (-Complex.I * K * ℓ) * Complex.exp (-Complex.I * K * ℓ) =
      Complex.exp (-2 * Complex.I * K * ℓ) := exp_mul_eq (by ring)

private lemma exp_iK_2pp (K : ℂ) (ℓ : ℝ) :
    Complex.exp (2 * Complex.I * K * ℓ) * Complex.exp (2 * Complex.I * K * ℓ) =
      Complex.exp (4 * Complex.I * K * ℓ) := exp_mul_eq (by ring)

private lemma leftOutInvFactor_mul (p : TripleDeltaPotential) (K : ℂ) :
    leftOutInvFactor p K * leftOutMat p K = (2 * Complex.I * K) • 1 := by
  rw [leftOutInvFactor_def, leftOutMat_def, mat2_mul, mat2_one, mat2_smul, mat2_eq_iff]
  exact ⟨by linear_combination (2 * Complex.I * K) * (exp_iK_pn K p.ell), by ring, by ring,
    by linear_combination (2 * Complex.I * K) * (exp_iK_np K p.ell)⟩

private lemma centerLeftInvFactor_mul (p : TripleDeltaPotential) (K : ℂ) :
    centerLeftInvFactor p K * centerLeftMat p K = (2 * Complex.I * K) • 1 := by
  rw [centerLeftInvFactor_def, centerLeftMat_def, mat2_mul, mat2_one, mat2_smul, mat2_eq_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma rightInInvFactor_mul (p : TripleDeltaPotential) (K : ℂ) :
    rightInInvFactor p K * rightInMat p K = (2 * Complex.I * K) • 1 := by
  rw [rightInInvFactor_def, rightInMat_def, mat2_mul, mat2_one, mat2_smul, mat2_eq_iff]
  exact ⟨by linear_combination (2 * Complex.I * K) * (exp_iK_np K p.ell), by ring, by ring,
    by linear_combination (2 * Complex.I * K) * (exp_iK_pn K p.ell)⟩

private lemma mat2_inv_of_factor {L F : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hFL : F * L = c • 1) : L⁻¹ = c⁻¹ • F :=
  Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, hFL, smul_smul, inv_mul_cancel₀ hc, one_smul])

/-- Explicit inverses of the three LHS matching matrices of `eqA50` when `K ≠ 0`. -/
theorem matchingMat_inverses (p : TripleDeltaPotential) {K : ℂ} (hK : K ≠ 0) :
    (leftOutMat p K)⁻¹ = (2 * Complex.I * K)⁻¹ • leftOutInvFactor p K ∧
    (centerLeftMat p K)⁻¹ = (2 * Complex.I * K)⁻¹ • centerLeftInvFactor p K ∧
    (rightInMat p K)⁻¹ = (2 * Complex.I * K)⁻¹ • rightInInvFactor p K := by
  have hc : 2 * Complex.I * K ≠ 0 := by simp [hK, Complex.I_ne_zero]
  exact ⟨mat2_inv_of_factor hc (leftOutInvFactor_mul p K),
    mat2_inv_of_factor hc (centerLeftInvFactor_mul p K),
    mat2_inv_of_factor hc (rightInInvFactor_mul p K)⟩

/-- Total `2 × 2` transfer matrix `T` (`eqA70`, App. A L2587--2620). -/
def transferMat (p : TripleDeltaPotential) (K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * Complex.I * K) ^ 3)⁻¹ •
    (leftOutInvFactor p K * leftInMat p K * centerLeftInvFactor p K * centerRightMat p K *
      rightInInvFactor p K * rightOutMat p K)

theorem transferMat_def (p : TripleDeltaPotential) (K : ℂ) :
    transferMat p K = ((2 * Complex.I * K) ^ 3)⁻¹ •
      (leftOutInvFactor p K * leftInMat p K * centerLeftInvFactor p K * centerRightMat p K *
        rightInInvFactor p K * rightOutMat p K) := by rfl

/-- `transferMat` equals the ordered inverse-product of the six matrices of `eqA50` when
`K ≠ 0`. -/
theorem transferMat_eq_inv_prod (p : TripleDeltaPotential) {K : ℂ} (hK : K ≠ 0) :
    transferMat p K =
      (leftOutMat p K)⁻¹ * leftInMat p K * (centerLeftMat p K)⁻¹ * centerRightMat p K *
        (rightInMat p K)⁻¹ * rightOutMat p K := by
  rcases matchingMat_inverses p hK with ⟨h1, h2, h3⟩
  rw [transferMat_def, h1, h2, h3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; ring

/-- Equivalence between `DeltaMatchingConds` and `![A, B] = transferMat p K *ᵥ ![C, 0]` (`eqA70`)
for `K ≠ 0`. -/
theorem deltaMatchingConds_iff_transferMat (p : TripleDeltaPotential) {K : ℂ} (hK : K ≠ 0)
    (A B C : ℂ) : (∃ J M F G : ℂ, DeltaMatchingConds p K A B J M F G C) ↔
      ![A, B] = transferMat p K *ᵥ ![C, 0] := by
  have hc : 2 * Complex.I * K ≠ 0 := by simp [hK, Complex.I_ne_zero]
  rcases matchingMat_inverses p hK with ⟨hinv1, hinv2, hinv3⟩
  have mkLR : ∀ {L F : Matrix (Fin 2) (Fin 2) ℂ},
      L⁻¹ = (2 * Complex.I * K)⁻¹ • F → F * L = (2 * Complex.I * K) • 1 →
      L⁻¹ * L = 1 ∧ L * L⁻¹ = 1 := fun {L F} hi hm ↦ by
    have hl : L⁻¹ * L = 1 := by
      rw [hi, Matrix.smul_mul, hm, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ⟨hl, mul_eq_one_comm.mp hl⟩
  obtain ⟨hl1, hr1⟩ := mkLR hinv1 (leftOutInvFactor_mul p K)
  obtain ⟨hl2, hr2⟩ := mkLR hinv2 (centerLeftInvFactor_mul p K)
  obtain ⟨hl3, hr3⟩ := mkLR hinv3 (rightInInvFactor_mul p K)
  constructor
  · rintro ⟨J, M, F, G, h⟩
    rcases (deltaMatchingConds_iff_matrixEqs p K A B J M F G C).mp h with ⟨e1, e2, e3⟩
    have step : ∀ {L R : Matrix (Fin 2) (Fin 2) ℂ} {u v : Fin 2 → ℂ},
        L⁻¹ * L = 1 → L *ᵥ u = R *ᵥ v → u = (L⁻¹ * R) *ᵥ v := fun {L R u v} hl heq ↦ by
      rw [← Matrix.one_mulVec u, ← hl, ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_mulVec]
    rw [step hl1 e1, step hl2 e2, step hl3 e3, transferMat_eq_inv_prod p hK]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  · intro hAB
    let vFG := ((rightInMat p K)⁻¹ * rightOutMat p K) *ᵥ ![C, 0]
    let vJM := ((centerLeftMat p K)⁻¹ * centerRightMat p K) *ᵥ vFG
    refine ⟨vJM 0, vJM 1, vFG 0, vFG 1, ?_⟩
    rw [deltaMatchingConds_iff_matrixEqs, show ![vFG 0, vFG 1] = vFG by ext i; fin_cases i <;> rfl,
      show ![vJM 0, vJM 1] = vJM by ext i; fin_cases i <;> rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hAB, transferMat_eq_inv_prod p hK]; simp only [vJM, vFG, Matrix.mul_assoc,
        Matrix.mulVec_mulVec]; rw [← Matrix.mul_assoc (leftOutMat p K), hr1, Matrix.one_mul]
    · dsimp only [vJM]; rw [Matrix.mulVec_mulVec (M := centerLeftMat p K), ← Matrix.mul_assoc,
        hr2, Matrix.one_mul]
    · dsimp only [vFG]; rw [Matrix.mulVec_mulVec (M := rightInMat p K), ← Matrix.mul_assoc,
        hr3, Matrix.one_mul]

/-- Explicit closed form of the `(1, 1)` entry `T₁₁` of the transfer matrix (`eqA80`). -/
def transferEntry11 (p : TripleDeltaPotential) (K : ℂ) : ℂ :=
  (Complex.I / K ^ 3) * ((Complex.I * K - p.v₁) ^ 2 * (Complex.I * K + p.v₀) +
    2 * p.v₀ * p.v₁ * (Complex.I * K - p.v₁) * Complex.exp (2 * Complex.I * K * p.ell) -
    p.v₁ ^ 2 * (Complex.I * K - p.v₀) * Complex.exp (4 * Complex.I * K * p.ell))

theorem transferEntry11_def (p : TripleDeltaPotential) (K : ℂ) :
    transferEntry11 p K = (Complex.I / K ^ 3) *
      ((Complex.I * K - p.v₁) ^ 2 * (Complex.I * K + p.v₀) +
        2 * p.v₀ * p.v₁ * (Complex.I * K - p.v₁) * Complex.exp (2 * Complex.I * K * p.ell) -
        p.v₁ ^ 2 * (Complex.I * K - p.v₀) * Complex.exp (4 * Complex.I * K * p.ell)) := by rfl

private lemma leftPair_prod (p : TripleDeltaPotential) (K : ℂ) :
    leftOutInvFactor p K * leftInMat p K =
      mat2 (2 * (Complex.I * K - p.v₁)) (-2 * p.v₁ * Complex.exp (2 * Complex.I * K * p.ell))
        (2 * p.v₁ * Complex.exp (-2 * Complex.I * K * p.ell)) (2 * (Complex.I * K + p.v₁)) := by
  rw [leftOutInvFactor_def, leftInMat_def, mat2_mul, mat2_eq_iff]
  exact ⟨by linear_combination 2 * (Complex.I * K - p.v₁) * (exp_iK_pn K p.ell),
    by linear_combination (-2 * p.v₁) * (exp_iK_pp K p.ell),
    by linear_combination (2 * p.v₁) * (exp_iK_nn K p.ell),
    by linear_combination 2 * (Complex.I * K + p.v₁) * (exp_iK_np K p.ell)⟩

private lemma centerPair_prod (p : TripleDeltaPotential) (K : ℂ) :
    centerLeftInvFactor p K * centerRightMat p K =
      mat2 (2 * (Complex.I * K + p.v₀)) (2 * p.v₀) (-2 * p.v₀) (2 * (Complex.I * K - p.v₀)) := by
  rw [centerLeftInvFactor_def, centerRightMat_def, mat2_mul, mat2_eq_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma rightPair_prod (p : TripleDeltaPotential) (K : ℂ) :
    rightInInvFactor p K * rightOutMat p K =
      mat2 (2 * (Complex.I * K - p.v₁)) (-2 * p.v₁ * Complex.exp (-2 * Complex.I * K * p.ell))
        (2 * p.v₁ * Complex.exp (2 * Complex.I * K * p.ell)) (2 * (Complex.I * K + p.v₁)) := by
  rw [rightInInvFactor_def, rightOutMat_def, mat2_mul, mat2_eq_iff]
  exact ⟨by linear_combination 2 * (Complex.I * K - p.v₁) * (exp_iK_np K p.ell),
    by linear_combination (-2 * p.v₁) * (exp_iK_nn K p.ell),
    by linear_combination (2 * p.v₁) * (exp_iK_pp K p.ell),
    by linear_combination 2 * (Complex.I * K + p.v₁) * (exp_iK_pn K p.ell)⟩

/-- The `(0, 0)` entry of `transferMat p K` equals `transferEntry11 p K` (`eqA80`). -/
theorem transferMat_zero_zero (p : TripleDeltaPotential) (K : ℂ) :
    transferMat p K 0 0 = transferEntry11 p K := by
  rw [transferMat_def, transferEntry11_def, show leftOutInvFactor p K * leftInMat p K *
      centerLeftInvFactor p K * centerRightMat p K * rightInInvFactor p K * rightOutMat p K =
      (leftOutInvFactor p K * leftInMat p K) * (centerLeftInvFactor p K * centerRightMat p K) *
      (rightInInvFactor p K * rightOutMat p K) by simp only [Matrix.mul_assoc],
    leftPair_prod, centerPair_prod, rightPair_prod, mat2_mul, mat2_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mat2_00]
  have hI3 : (2 * Complex.I * K) ^ 3 = -8 * Complex.I * K ^ 3 := by
    linear_combination 8 * Complex.I * K ^ 3 * Complex.I_sq
  have hpref : ((2 * Complex.I * K) ^ 3)⁻¹ * 8 = Complex.I / K ^ 3 := by
    by_cases hK : K = 0
    · simp [hK]
    · rw [hI3]; have hne : -8 * Complex.I * K ^ 3 ≠ 0 := by simp [hK, Complex.I_ne_zero]
      field_simp [hne, Complex.I_ne_zero, hK]; rw [Complex.I_sq]
  have h8 : (2 * (Complex.I * K - p.v₁) * (2 * (Complex.I * K + p.v₀)) +
        -2 * p.v₁ * Complex.exp (2 * Complex.I * K * p.ell) * (-2 * p.v₀)) *
        (2 * (Complex.I * K - p.v₁)) +
      (2 * (Complex.I * K - p.v₁) * (2 * p.v₀) +
        -2 * p.v₁ * Complex.exp (2 * Complex.I * K * p.ell) * (2 * (Complex.I * K - p.v₀))) *
        (2 * p.v₁ * Complex.exp (2 * Complex.I * K * p.ell)) =
      8 * ((Complex.I * K - p.v₁) ^ 2 * (Complex.I * K + p.v₀) +
        2 * p.v₀ * p.v₁ * (Complex.I * K - p.v₁) * Complex.exp (2 * Complex.I * K * p.ell) -
        p.v₁ ^ 2 * (Complex.I * K - p.v₀) * Complex.exp (4 * Complex.I * K * p.ell)) := by
    linear_combination -8 * p.v₁ ^ 2 * (Complex.I * K - p.v₀) * (exp_iK_2pp K p.ell)
  rw [h8, ← mul_assoc, hpref]

/-- Exact parity factorization of `transferEntry11` for general `V₀` and `V₁`. -/
theorem transferEntry11_factor (p : TripleDeltaPotential) (K : ℂ) :
    transferEntry11 p K = -(Complex.I / K ^ 3) *
      (p.v₁ * Complex.exp (2 * Complex.I * K * p.ell) + (Complex.I * K - p.v₁)) *
      (p.v₁ * (Complex.I * K - p.v₀) * Complex.exp (2 * Complex.I * K * p.ell) -
        (Complex.I * K + p.v₀) * (Complex.I * K - p.v₁)) := by
  rw [transferEntry11_def]
  linear_combination (Complex.I / K ^ 3) * p.v₁ ^ 2 * (Complex.I * K - p.v₀) * (exp_iK_2pp K p.ell)

/-- Transmission amplitude `t_amp = C / A = 1 / T₁₁` (`eq60`, Sec. 2.1 L216 & App. A L2683). -/
theorem transmissionAmp_eq_inv_T11 (p : TripleDeltaPotential) {K A B J M F G C : ℂ}
    (hK : K ≠ 0) (hA : A ≠ 0) (hMatch : DeltaMatchingConds p K A B J M F G C) :
    A = transferEntry11 p K * C ∧ transferEntry11 p K ≠ 0 ∧
      C / A = (transferEntry11 p K)⁻¹ := by
  have h0 := congrFun ((deltaMatchingConds_iff_transferMat p hK A B C).mp ⟨J, M, F, G, hMatch⟩) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, transferMat_zero_zero] at h0
  have hTne : transferEntry11 p K ≠ 0 := fun h0z ↦ hA (by rw [h0, h0z, zero_mul])
  have hC : C ≠ 0 := fun hCz ↦ hA (by rw [h0, hCz, mul_zero])
  exact ⟨h0, hTne, by rw [h0]; field_simp [hTne, hC]⟩

/-- Transmission coefficient `𝒯 = ‖C / A‖² = 1 / ‖T₁₁‖²` (`eq70`, Sec. 2.1 L222 &
App. A L2688). -/
theorem transmissionCoeff_eq_inv_norm_sq (p : TripleDeltaPotential) {K A B J M F G C : ℂ}
    (hK : K ≠ 0) (hA : A ≠ 0) (hMatch : DeltaMatchingConds p K A B J M F G C) :
    ‖C / A‖ ^ 2 = (‖transferEntry11 p K‖ ^ 2)⁻¹ := by
  rcases transmissionAmp_eq_inv_T11 p hK hA hMatch with ⟨_, _, hamp⟩
  rw [hamp, norm_inv, inv_pow]

end

end Papers.arxiv_2602_14105

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_26058.ModulusBound

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal-Parameter Resolution and Branch Monotonicity

Formalization of the equal-parameter resolution (`eq:equal-parameters`, `eq:factor-resolution`,
`eq:ito-attaining`), implicit $C^1$ regularity of the candidate radius $\rho(\vartheta)$, and
strict monotonicity and bijectivity of the equal-parameter branch $\beta(\vartheta)$ from
*A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Equal-parameter resolution**: `branchAlpha`, `branchBeta`,
  `equal_parameters_factor_resolution`, and `equal_parameters_of_farey_arc`.
* **Implicit regularity & $\beta(\vartheta)$ monotonicity**: `hasDerivAt_candidateRoot_Ioo`,
  `contDiffOn_candidateRoot_Ioo`, `hasDerivAt_beta_branch_ne_zero`,
  `tendsto_beta_branch_endpoints`, `strictAntiOn_beta_branch`, and `bijOn_beta_branch`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2609_26058

/-! ### Equal-Parameter Resolution -/

/-- Equal-parameter weight $\alpha = \rho^{s/m} \sin A / \sin(A + B)$ from
`(eq:equal-parameters)`. -/
noncomputable def branchAlpha (s m : ℕ) (A B ρ : ℝ) : ℝ :=
  ρ ^ ((s : ℝ) / m) * Real.sin A / Real.sin (A + B)

/-- Definitional unfolding of `branchAlpha`. -/
theorem branchAlpha_def (s m : ℕ) (A B ρ : ℝ) :
    branchAlpha s m A B ρ = ρ ^ ((s : ℝ) / m) * Real.sin A / Real.sin (A + B) :=
  rfl

/-- Equal-parameter weight $\beta = \rho^q \sin B / \sin(A + B)$ from `(eq:equal-parameters)`. -/
noncomputable def branchBeta (q : ℕ) (A B ρ : ℝ) : ℝ :=
  ρ ^ q * Real.sin B / Real.sin (A + B)

/-- Definitional unfolding of `branchBeta`. -/
theorem branchBeta_def (q : ℕ) (A B ρ : ℝ) :
    branchBeta q A B ρ = ρ ^ q * Real.sin B / Real.sin (A + B) :=
  rfl

/-- Equal-parameter factor resolution (`eq:equal-parameters`, `eq:factor-resolution`,
`eq:ito-attaining`) and real phase identity at the candidate root
$\rho = \rho_*(q, s, m, A, B)$. -/
theorem equal_parameters_factor_resolution {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hs : 0 < s) (hm : 0 < m) {ϑ : ℝ}
    (hA : 0 < arcA q p ϑ) (hB : 0 < arcB m s r ϑ) (hAB : arcA q p ϑ + arcB m s r ϑ < Real.pi) :
    let A := arcA q p ϑ; let B := arcB m s r ϑ; let ρ := candidateRoot q s m A B
    let ω := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
    let α := branchAlpha s m A B ρ; let β := branchBeta q A B ρ
    α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ α + β = 1 ∧
      ω ^ q - (β : ℂ) =
        ((α * ρ ^ ((q : ℝ) - (s : ℝ) / m) : ℝ) : ℂ) *
          Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) ∧
      Complex.arg (ω ^ q - (β : ℂ)) = A + B ∧
      ω ^ s * (ω ^ q - (β : ℂ)) ^ m = (α : ℂ) ^ m * ω ^ (m * q) ∧
      ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * (ω ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m ∧
      ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ + (m : ℝ) * Complex.arg (ω ^ q - (β : ℂ)) =
        2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ)) := by
  set A := arcA q p ϑ; set B := arcB m s r ϑ; set ρ := candidateRoot q s m A B
  set ω : ℂ := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
  set α := branchAlpha s m A B ρ; set β := branchBeta q A B ρ
  have hρ := candidateRoot_mem_Ioo hq hs hm hA hB hAB
  have hρ_eq := radialEqLHS_candidateRoot hq hs hm hA hB hAB
  have hsA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsAB := Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB
  have hα0 : 0 < α := div_pos (mul_pos (Real.rpow_pos_of_pos hρ.1 _) hsA) hsAB
  have hβ0 : 0 < β := div_pos (mul_pos (pow_pos hρ.1 q) hsB) hsAB
  have hsum : α + β = 1 := by
    dsimp only [α, β]
    rw [branchAlpha_def, branchBeta_def, ← add_div, ← radialEqLHS_def, hρ_eq, div_self hsAB.ne']
  have hω_pow : ∀ k : ℕ, ω ^ k = ((ρ ^ k : ℝ) : ℂ) *
      Complex.exp (((k : ℝ) * ϑ : ℝ) * Complex.I) := fun k ↦ by
    dsimp only [ω]; rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hωq := (omega_pow_q_props (p := p) (q := q) hρ.1 hA (by linarith)).1
  have hcoeff : α * ρ ^ ((q : ℝ) - (s : ℝ) / m) = ρ ^ q * Real.sin A / Real.sin (A + B) := by
    dsimp only [α]; rw [branchAlpha_def, div_mul_eq_mul_div, mul_right_comm, ← Real.rpow_add hρ.1,
      show (s : ℝ) / m + ((q : ℝ) - (s : ℝ) / m) = (q : ℝ) by ring, Real.rpow_natCast]
  have hfac : ω ^ q - (β : ℂ) = ((α * ρ ^ ((q : ℝ) - (s : ℝ) / m) : ℝ) : ℂ) *
      Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) := by
    rw [hcoeff]; dsimp only [ω, β]; rw [show arcA q p ϑ = A from rfl] at hωq
    rw [hωq, branchBeta_def]; apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      have hsinB : Real.sin B =
          Real.sin (A + B) * Real.cos A - Real.cos (A + B) * Real.sin A := by
        nth_rw 1 [show B = (A + B) - A by ring, Real.sin_sub]
      rw [hsinB]; field_simp [hsAB.ne']; ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.exp_ofReal_mul_I_im]
      field_simp [hsAB.ne']; ring
  have harg : Complex.arg (ω ^ q - (β : ℂ)) = A + B := by
    rw [hfac, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I
      (by rw [hcoeff]; exact div_pos (mul_pos (pow_pos hρ.1 q) hsA) hsAB)
      ⟨by linarith [Real.pi_pos, add_pos hA hB], hAB.le⟩
  have hphase_id : ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ + (m : ℝ) * Complex.arg (ω ^ q - (β : ℂ)) =
      2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ)) := by
    rw [harg]; dsimp only [A, B]; rw [arcA_def, arcB_def]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp; ring
  have hρ_pow : ρ ^ s * (α * ρ ^ ((q : ℝ) - (s : ℝ) / m)) ^ m = α ^ m * ρ ^ (m * q) := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    calc ρ ^ s * (α * ρ ^ ((q : ℝ) - (s : ℝ) / m)) ^ m
        = α ^ m * (ρ ^ (s : ℝ) * (ρ ^ ((q : ℝ) - (s : ℝ) / m)) ^ (m : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast ρ s,
              ← Real.rpow_natCast (ρ ^ ((q : ℝ) - (s : ℝ) / m)) m]; ring
      _ = α ^ m * ρ ^ ((s : ℝ) + ((q : ℝ) - (s : ℝ) / m) * m) := by
            rw [← Real.rpow_mul hρ.1.le, ← Real.rpow_add hρ.1]
      _ = α ^ m * ρ ^ (m * q) := by
            rw [← Real.rpow_natCast ρ (m * q)]; congr 2; push_cast; field_simp; ring
  have hexp_ang : ((s : ℝ) * ϑ : ℂ) * Complex.I + (m : ℂ) * (((A + B : ℝ) : ℂ) * Complex.I) =
      ((((m * q : ℕ) : ℝ) * ϑ : ℝ) : ℂ) * Complex.I +
        (2 * Real.pi * ((r - (m : ℤ) * p : ℤ) : ℝ) : ℂ) * Complex.I := by
    have hphase' : ((s : ℝ) - (m : ℝ) * q) * ϑ + (m : ℝ) * (A + B) =
        2 * Real.pi * ((r : ℝ) - m * p) := harg ▸ hphase_id
    apply Complex.ext <;> simp [Complex.add_im, Complex.mul_im]; linarith
  have hexp_one :
      Complex.exp ((2 * Real.pi * ((r - (m : ℤ) * p : ℤ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (2 * Real.pi * ((r - (m : ℤ) * p : ℤ) : ℝ) : ℂ) * Complex.I =
        ((r - (m : ℤ) * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hito : ω ^ s * (ω ^ q - (β : ℂ)) ^ m = (α : ℂ) ^ m * ω ^ (m * q) := by
    rw [hω_pow s, hω_pow (m * q), hfac, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show (((ρ ^ s : ℝ) : ℂ) * Complex.exp (((s : ℝ) * ϑ : ℝ) * Complex.I)) *
          ((((α * ρ ^ ((q : ℝ) - (s : ℝ) / m)) ^ m : ℝ) : ℂ) *
            Complex.exp ((m : ℂ) * (((A + B : ℝ) : ℂ) * Complex.I))) =
        ((ρ ^ s * (α * ρ ^ ((q : ℝ) - (s : ℝ) / m)) ^ m : ℝ) : ℂ) *
          Complex.exp (((s : ℝ) * ϑ : ℂ) * Complex.I +
            (m : ℂ) * (((A + B : ℝ) : ℂ) * Complex.I)) by push_cast; rw [Complex.exp_add]; ring,
      hρ_pow, hexp_ang, Complex.exp_add, hexp_one, mul_one]
    push_cast; ring
  have hω_ne : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.1.ne') (Complex.exp_ne_zero _)
  have hito_zpow :
      ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * (ω ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m := by
    rw [show (1 - β : ℝ) = α by linarith]
    have hexp : ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ω ^ (m * q) = ω ^ s := by
      rw [← zpow_natCast ω (m * q), ← zpow_add₀ hω_ne]; push_cast; ring_nf; rw [zpow_natCast]
    have hpow_ne : ω ^ (m * q) ≠ 0 := pow_ne_zero _ hω_ne
    calc ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * (ω ^ q - (β : ℂ)) ^ m
        = (ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ω ^ (m * q)) * (ω ^ q - (β : ℂ)) ^ m /
            ω ^ (m * q) := by field_simp
      _ = (ω ^ s * (ω ^ q - (β : ℂ)) ^ m) / ω ^ (m * q) := by rw [hexp]
      _ = ((α : ℂ) ^ m * ω ^ (m * q)) / ω ^ (m * q) := by rw [hito]
      _ = (α : ℂ) ^ m := by field_simp
  exact ⟨⟨hα0, by linarith⟩, ⟨hβ0, by linarith⟩, hsum, hfac, harg, hito, hito_zpow, hphase_id⟩

/-- Specialization of `equal_parameters_factor_resolution` directly on an oriented open Farey
interval `(f, g)` of `F_n^+` when `3 ≤ n`. -/
theorem equal_parameters_of_farey_arc {n : ℕ} (hn : 3 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) {x : ℝ} (hx_lo : (f : ℝ) < x) (hx_hi : x < (g : ℝ)) :
    let d := orientFareyPair f g x
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
    let m := arcM n q; let ϑ := 2 * Real.pi * y
    let A := arcA q p ϑ; let B := arcB m s r ϑ; let ρ := candidateRoot q s m A B
    let ω := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
    let α := branchAlpha s m A B ρ; let β := branchBeta q A B ρ
    α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ α + β = 1 ∧
      ω ^ q - (β : ℂ) =
        ((α * ρ ^ ((q : ℝ) - (s : ℝ) / m) : ℝ) : ℂ) *
          Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) ∧
      Complex.arg (ω ^ q - (β : ℂ)) = A + B ∧
      ω ^ s * (ω ^ q - (β : ℂ)) ^ m = (α : ℂ) ^ m * ω ^ (m * q) ∧
      ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * (ω ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m ∧
      ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ + (m : ℝ) * Complex.arg (ω ^ q - (β : ℂ)) =
        2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ)) := by
  have hspec := orientFareyPair_spec (by omega) hcons hx_lo hx_hi
  have hbud := angle_budget hn hcons hx_lo hx_hi
  dsimp only at hspec hbud ⊢
  exact equal_parameters_factor_resolution hspec.1 (lt_trans hspec.1 hspec.2.1)
    hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1

/-! ### Implicit Regularity and Strict Monotonicity of $\beta(\vartheta)$ -/

private noncomputable def radialResidual (q s m : ℕ) (p r : ℤ) (ρ ϑ : ℝ) : ℝ :=
  radialEqLHS q s m (arcA q p ϑ) (arcB m s r ϑ) ρ - Real.sin (arcA q p ϑ + arcB m s r ϑ)

private noncomputable def radialPartialRho (q s m : ℕ) (p r : ℤ) (ρ ϑ : ℝ) : ℝ :=
  ((s : ℝ) / m) * ρ ^ ((s : ℝ) / m - 1) * Real.sin (arcA q p ϑ) +
    (q : ℝ) * ρ ^ (q - 1) * Real.sin (arcB m s r ϑ)

private noncomputable def radialPartialTheta (q s m : ℕ) (p r : ℤ) (ρ ϑ : ℝ) : ℝ :=
  (q : ℝ) * ρ ^ ((s : ℝ) / m) * Real.cos (arcA q p ϑ) -
    ((s : ℝ) / m) * ρ ^ q * Real.cos (arcB m s r ϑ) -
    ((q : ℝ) - (s : ℝ) / m) * Real.cos (arcA q p ϑ + arcB m s r ϑ)

private lemma continuousAt_radialPartialTheta (q s m : ℕ) (p r : ℤ) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (ϑ₀ : ℝ) : ContinuousAt (fun z : ℝ × ℝ ↦ radialPartialTheta q s m p r z.1 z.2) (ρ₀, ϑ₀) := by
  simp only [radialPartialTheta, arcA_def, arcB_def]
  exact (((continuousAt_const.mul (continuousAt_fst.rpow_const (Or.inl hρ₀))).mul
      (Real.continuous_cos.continuousAt.comp
        ((continuousAt_const.mul continuousAt_snd).sub continuousAt_const))).sub
    ((continuousAt_const.mul (continuousAt_fst.pow q)).mul
      (Real.continuous_cos.continuousAt.comp
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)).div_const _)))).sub
    (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp
      (((continuousAt_const.mul continuousAt_snd).sub continuousAt_const).add
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)).div_const _))))

private lemma continuousAt_radialPartialRho (q s m : ℕ) (p r : ℤ) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (ϑ₀ : ℝ) : ContinuousAt (fun z : ℝ × ℝ ↦ radialPartialRho q s m p r z.1 z.2) (ρ₀, ϑ₀) := by
  simp only [radialPartialRho, arcA_def, arcB_def]
  exact ((continuousAt_const.mul (continuousAt_fst.rpow_const (Or.inl hρ₀))).mul
      (Real.continuous_sin.continuousAt.comp
        ((continuousAt_const.mul continuousAt_snd).sub continuousAt_const))).add
    ((continuousAt_const.mul (continuousAt_fst.pow (q - 1))).mul
      (Real.continuous_sin.continuousAt.comp
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)).div_const _)))

private lemma radialSlope_near (q s m : ℕ) (p r : ℤ) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (ϑ₀ : ℝ) (hden : radialPartialRho q s m p r ρ₀ ϑ₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ϑ₁ ϑ ξ : ℝ,
      dist ϑ₁ ϑ₀ < δ → dist ϑ ϑ₀ < δ → dist ξ ρ₀ < δ →
      dist (-(radialPartialTheta q s m p r ρ₀ ϑ₁ / radialPartialRho q s m p r ξ ϑ))
        (-(radialPartialTheta q s m p r ρ₀ ϑ₀ / radialPartialRho q s m p r ρ₀ ϑ₀)) < ε := by
  set a₀ := radialPartialTheta q s m p r ρ₀ ϑ₀
  set b₀ := radialPartialRho q s m p r ρ₀ ϑ₀
  have hb₀_pos : 0 < |b₀| := abs_pos.mpr hden
  set f₁ : ℝ → ℝ := fun x ↦ ((s : ℝ) / m) * x ^ ((s : ℝ) / m - 1)
  set g₁ : ℝ → ℝ := fun t ↦ Real.sin (arcA q p t)
  set f₂ : ℝ → ℝ := fun x ↦ (q : ℝ) * x ^ (q - 1)
  set g₂ : ℝ → ℝ := fun t ↦ Real.sin (arcB m s r t)
  have hθ_cont : ContinuousAt (fun t : ℝ ↦ radialPartialTheta q s m p r ρ₀ t) ϑ₀ :=
    (continuousAt_radialPartialTheta q s m p r hρ₀ ϑ₀).comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl
  have hf₁_cont : ContinuousAt f₁ ρ₀ :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hρ₀))
  have hg₁_cont : ContinuousAt g₁ ϑ₀ :=
    Real.continuous_sin.continuousAt.comp (continuous_arcA q p).continuousAt
  have hf₂_cont : ContinuousAt f₂ ρ₀ := continuousAt_const.mul (continuousAt_id.pow (q - 1))
  have hg₂_cont : ContinuousAt g₂ ϑ₀ :=
    Real.continuous_sin.continuousAt.comp (continuous_arcB m s r).continuousAt
  set εa := ε * b₀ ^ 2 / (4 * (|b₀| + 1))
  set η := min (|b₀| / 2) (ε * b₀ ^ 2 / (4 * (|a₀| + 1)))
  have hεa : 0 < εa := by positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηg₁ : 0 < η / (4 * (|f₁ ρ₀| + 1)) := by positivity
  have hηg₂ : 0 < η / (4 * (|f₂ ρ₀| + 1)) := by positivity
  obtain ⟨δa, hδa, ha_ball⟩ := Metric.continuousAt_iff.mp hθ_cont εa hεa
  obtain ⟨δ₁, hδ₁, hf₁_ball⟩ := Metric.continuousAt_iff.mp hf₁_cont (η / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hg₁_ball⟩ := Metric.continuousAt_iff.mp hg₁_cont _ hηg₁
  obtain ⟨δ₃, hδ₃, hf₂_ball⟩ := Metric.continuousAt_iff.mp hf₂_cont (η / 4) (by positivity)
  obtain ⟨δ₄, hδ₄, hg₂_ball⟩ := Metric.continuousAt_iff.mp hg₂_cont _ hηg₂
  refine ⟨min δa (min (min δ₁ δ₂) (min δ₃ δ₄)),
    lt_min hδa (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)), fun ϑ₁ ϑ ξ h1 h2 h3 ↦ ?_⟩
  have hda : |radialPartialTheta q s m p r ρ₀ ϑ₁ - a₀| < εa := by
    simpa [Real.dist_eq] using ha_ball (lt_of_lt_of_le h1 (min_le_left _ _))
  have hd1 : |f₁ ξ - f₁ ρ₀| < η / 4 := by
    simpa [Real.dist_eq] using
      hf₁_ball (lt_of_lt_of_le h3 (min_le_right _ _ |>.trans (min_le_left _ _ |>.trans
        (min_le_left _ _))))
  have hd2 : |g₁ ϑ - g₁ ϑ₀| < η / (4 * (|f₁ ρ₀| + 1)) := by
    simpa [Real.dist_eq] using
      hg₁_ball (lt_of_lt_of_le h2 (min_le_right _ _ |>.trans (min_le_left _ _ |>.trans
        (min_le_right _ _))))
  have hd3 : |f₂ ξ - f₂ ρ₀| < η / 4 := by
    simpa [Real.dist_eq] using
      hf₂_ball (lt_of_lt_of_le h3 (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
        (min_le_left _ _))))
  have hd4 : |g₂ ϑ - g₂ ϑ₀| < η / (4 * (|f₂ ρ₀| + 1)) := by
    simpa [Real.dist_eq] using
      hg₂_ball (lt_of_lt_of_le h2 (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans
        (min_le_right _ _))))
  set a := radialPartialTheta q s m p r ρ₀ ϑ₁
  set b := radialPartialRho q s m p r ξ ϑ
  have hb_eq : b - b₀ =
      (f₁ ξ - f₁ ρ₀) * g₁ ϑ + f₁ ρ₀ * (g₁ ϑ - g₁ ϑ₀) +
        ((f₂ ξ - f₂ ρ₀) * g₂ ϑ + f₂ ρ₀ * (g₂ ϑ - g₂ ϑ₀)) := by
    dsimp only [b, b₀, radialPartialRho, f₁, g₁, f₂, g₂]; ring
  have ht1 : |(f₁ ξ - f₁ ρ₀) * g₁ ϑ| < η / 4 := by
    rw [abs_mul]
    calc |f₁ ξ - f₁ ρ₀| * |g₁ ϑ| ≤ |f₁ ξ - f₁ ρ₀| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ < η / 4 := by linarith
  have ht2 : |f₁ ρ₀ * (g₁ ϑ - g₁ ϑ₀)| < η / 4 := by
    rw [abs_mul]
    have hle : |f₁ ρ₀| * |g₁ ϑ - g₁ ϑ₀| ≤ (|f₁ ρ₀| + 1) * |g₁ ϑ - g₁ ϑ₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hlt : (|f₁ ρ₀| + 1) * |g₁ ϑ - g₁ ϑ₀| < (|f₁ ρ₀| + 1) * (η / (4 * (|f₁ ρ₀| + 1))) :=
      mul_lt_mul_of_pos_left hd2 (by positivity)
    have heq : (|f₁ ρ₀| + 1) * (η / (4 * (|f₁ ρ₀| + 1))) = η / 4 := by
      have hne : |f₁ ρ₀| + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have ht3 : |(f₂ ξ - f₂ ρ₀) * g₂ ϑ| < η / 4 := by
    rw [abs_mul]
    calc |f₂ ξ - f₂ ρ₀| * |g₂ ϑ| ≤ |f₂ ξ - f₂ ρ₀| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ < η / 4 := by linarith
  have ht4 : |f₂ ρ₀ * (g₂ ϑ - g₂ ϑ₀)| < η / 4 := by
    rw [abs_mul]
    have hle : |f₂ ρ₀| * |g₂ ϑ - g₂ ϑ₀| ≤ (|f₂ ρ₀| + 1) * |g₂ ϑ - g₂ ϑ₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hlt : (|f₂ ρ₀| + 1) * |g₂ ϑ - g₂ ϑ₀| < (|f₂ ρ₀| + 1) * (η / (4 * (|f₂ ρ₀| + 1))) :=
      mul_lt_mul_of_pos_left hd4 (by positivity)
    have heq : (|f₂ ρ₀| + 1) * (η / (4 * (|f₂ ρ₀| + 1))) = η / 4 := by
      have hne : |f₂ ρ₀| + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hdb : |b - b₀| < η := by
    rw [hb_eq]
    have := abs_add_le ((f₁ ξ - f₁ ρ₀) * g₁ ϑ + f₁ ρ₀ * (g₁ ϑ - g₁ ϑ₀))
      ((f₂ ξ - f₂ ρ₀) * g₂ ϑ + f₂ ρ₀ * (g₂ ϑ - g₂ ϑ₀))
    have := abs_add_le ((f₁ ξ - f₁ ρ₀) * g₁ ϑ) (f₁ ρ₀ * (g₁ ϑ - g₁ ϑ₀))
    have := abs_add_le ((f₂ ξ - f₂ ρ₀) * g₂ ϑ) (f₂ ρ₀ * (g₂ ϑ - g₂ ϑ₀))
    linarith
  have hdb_half : |b - b₀| < |b₀| / 2 := lt_of_lt_of_le hdb (min_le_left _ _)
  have hdb_eps : |b - b₀| < ε * b₀ ^ 2 / (4 * (|a₀| + 1)) := lt_of_lt_of_le hdb (min_le_right _ _)
  have hb_abs : |b₀| / 2 < |b| := by
    have := abs_sub_abs_le_abs_sub b₀ b
    rw [abs_sub_comm] at this
    linarith
  have hb_ne : b ≠ 0 := abs_pos.mp (by linarith)
  have hbb₀_pos : 0 < |b * b₀| := abs_pos.mpr (mul_ne_zero hb_ne hden)
  have hbb₀_lb : b₀ ^ 2 / 2 < |b * b₀| := by
    rw [abs_mul, show b₀ ^ 2 / 2 = (|b₀| / 2) * |b₀| by rw [← sq_abs]; ring]
    exact mul_lt_mul_of_pos_right hb_abs hb₀_pos
  have hnum : |a₀ * (b - b₀) + (a₀ - a) * b₀| < ε * b₀ ^ 2 / 2 := by
    have h1a : |a₀| * |b - b₀| < ε * b₀ ^ 2 / 4 := by
      have hle : |a₀| * |b - b₀| ≤ (|a₀| + 1) * |b - b₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hlt : (|a₀| + 1) * |b - b₀| < (|a₀| + 1) * (ε * b₀ ^ 2 / (4 * (|a₀| + 1))) :=
        mul_lt_mul_of_pos_left hdb_eps (by positivity)
      have heq : (|a₀| + 1) * (ε * b₀ ^ 2 / (4 * (|a₀| + 1))) = ε * b₀ ^ 2 / 4 := by
        have hne : |a₀| + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have h2a : |a₀ - a| * |b₀| < ε * b₀ ^ 2 / 4 := by
      rw [abs_sub_comm]
      have hle : |a - a₀| * |b₀| ≤ |a - a₀| * (|b₀| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have hlt : |a - a₀| * (|b₀| + 1) < εa * (|b₀| + 1) :=
        mul_lt_mul_of_pos_right hda (by positivity)
      have heq : εa * (|b₀| + 1) = ε * b₀ ^ 2 / 4 := by
        have hne : |b₀| + 1 ≠ 0 := by positivity
        dsimp only [εa]; field_simp [hne]
      linarith
    calc |a₀ * (b - b₀) + (a₀ - a) * b₀|
        ≤ |a₀ * (b - b₀)| + |(a₀ - a) * b₀| := abs_add_le _ _
      _ = |a₀| * |b - b₀| + |a₀ - a| * |b₀| := by rw [abs_mul, abs_mul]
      _ < ε * b₀ ^ 2 / 2 := by linarith
  have hdiff_eq : -(a / b) - -(a₀ / b₀) = (a₀ * (b - b₀) + (a₀ - a) * b₀) / (b * b₀) := by
    field_simp [hb_ne, hden]; ring
  rw [Real.dist_eq, hdiff_eq, abs_div, div_lt_iff₀ hbb₀_pos]
  have hmul_lt : ε * (b₀ ^ 2 / 2) < ε * |b * b₀| := mul_lt_mul_of_pos_left hbb₀_lb hε
  linarith

private lemma hasDerivAt_radialResidual_theta (q s m : ℕ) (p r : ℤ) (ρ₀ t : ℝ) :
    HasDerivAt (fun τ ↦ radialResidual q s m p r ρ₀ τ) (radialPartialTheta q s m p r ρ₀ t) t := by
  have hA : HasDerivAt (arcA q p) q t := by
    rw [show arcA q p = fun x ↦ (q : ℝ) * x - 2 * Real.pi * (p : ℝ) from funext (arcA_def q p)]
    simpa using ((hasDerivAt_id t).const_mul (q : ℝ)).sub_const (2 * Real.pi * (p : ℝ))
  have hB : HasDerivAt (arcB m s r) (-((s : ℝ) / m)) t := by
    rw [show arcB m s r = fun x ↦ (2 * Real.pi * (r : ℝ) - (s : ℝ) * x) / (m : ℝ) from
      funext (arcB_def m s r)]
    simpa [neg_div] using
      ((hasDerivAt_id t).const_mul (s : ℝ) |>.const_sub (2 * Real.pi * (r : ℝ))).div_const m
  have hd : HasDerivAt (fun τ ↦ ρ₀ ^ ((s : ℝ) / m) * Real.sin (arcA q p τ) +
      ρ₀ ^ q * Real.sin (arcB m s r τ) - Real.sin (arcA q p τ + arcB m s r τ))
      (radialPartialTheta q s m p r ρ₀ t) t :=
    (((hA.sin.const_mul _).fun_add (hB.sin.const_mul _)).fun_sub
      (hA.fun_add hB).sin).congr_deriv (by dsimp only [radialPartialTheta]; ring)
  simpa only [radialResidual, radialEqLHS_def] using hd

private lemma hasDerivAt_radialResidual_rho (q s m : ℕ) (p r : ℤ) {x : ℝ} (hx : x ≠ 0) (ϑ : ℝ) :
    HasDerivAt (fun y ↦ radialResidual q s m p r y ϑ) (radialPartialRho q s m p r x ϑ) x := by
  rw [show (fun y ↦ radialResidual q s m p r y ϑ) = fun y ↦
      y ^ ((s : ℝ) / m) * Real.sin (arcA q p ϑ) + y ^ q * Real.sin (arcB m s r ϑ) -
        Real.sin (arcA q p ϑ + arcB m s r ϑ) from
    funext fun y ↦ by simp only [radialResidual, radialEqLHS_def]]
  exact (((Real.hasDerivAt_rpow_const (Or.inl hx)).mul_const _).add
    ((hasDerivAt_pow q x).mul_const _)).sub_const _

private lemma exists_mvt_Ioo {f f' : ℝ → ℝ} {L R a b : ℝ} (ha : a ∈ Set.Ioo L R)
    (hb : b ∈ Set.Ioo L R) (hf : ∀ x ∈ Set.Ioo L R, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo L R, dist c a ≤ dist a b ∧ f b - f a = f' c * (b - a) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hsub := Set.Icc_subset_Ioo ha.1 hb.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (hsub (Set.Ioo_subset_Icc_self hx)))
    refine ⟨c, hsub (Set.Ioo_subset_Icc_self hc), ?_, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1),
        abs_of_neg (sub_neg.mpr hlt), neg_sub]; linarith [hc.2]
    · have := sub_ne_zero.mpr hlt.ne'; rw [hslope]; field_simp
  · exact ⟨a, ha, by simp, by simp⟩
  · have hsub := Set.Icc_subset_Ioo hb.1 ha.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (hsub (Set.Ioo_subset_Icc_self hx)))
    refine ⟨c, hsub (Set.Ioo_subset_Icc_self hc), ?_, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2), neg_sub,
        abs_of_pos (sub_pos.mpr hgt)]; linarith [hc.1]
    · have := sub_ne_zero.mpr hgt.ne'; rw [hslope]; field_simp; ring

private lemma radialPartialRho_pos {p r : ℤ} {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {ϑ x : ℝ} (hA : 0 < arcA q p ϑ) (hB : 0 < arcB m s r ϑ)
    (hAB : arcA q p ϑ + arcB m s r ϑ < Real.pi) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < radialPartialRho q s m p r x ϑ := by
  have hsA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hr1 := Real.rpow_pos_of_pos hx.1 ((s : ℝ) / m - 1)
  have hr2 := pow_pos hx.1 (q - 1)
  have : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp only [radialPartialRho]; positivity

private lemma hasDerivAt_of_residual_zero (p r : ℤ) (q s m : ℕ) (hq : 0 < q) (hs : 0 < s)
    (hm : 0 < m) {I : Set ℝ} (hI : IsOpen I) (ρ : ℝ → ℝ)
    (hρ_mem : ∀ ϑ ∈ I, ρ ϑ ∈ Set.Ioo 0 1) (hρ_cont : ContinuousOn ρ I)
    (hbud : ∀ ϑ ∈ I, 0 < arcA q p ϑ ∧ 0 < arcB m s r ϑ ∧ arcA q p ϑ + arcB m s r ϑ < Real.pi)
    (hres : ∀ ϑ ∈ I, radialResidual q s m p r (ρ ϑ) ϑ = 0) {ϑ₀ : ℝ} (hϑ₀ : ϑ₀ ∈ I) :
    0 < radialPartialRho q s m p r (ρ ϑ₀) ϑ₀ ∧
      HasDerivAt ρ (-(radialPartialTheta q s m p r (ρ ϑ₀) ϑ₀ /
        radialPartialRho q s m p r (ρ ϑ₀) ϑ₀)) ϑ₀ := by
  have hRρ_pos := radialPartialRho_pos hq hs hm (hbud ϑ₀ hϑ₀).1 (hbud ϑ₀ hϑ₀).2.1
    (hbud ϑ₀ hϑ₀).2.2 (hρ_mem ϑ₀ hϑ₀)
  refine ⟨hRρ_pos, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hG_ball⟩ :=
    radialSlope_near q s m p r (hρ_mem ϑ₀ hϑ₀).1.ne' ϑ₀ hRρ_pos.ne' hε
  obtain ⟨δ₂, hδ₂, hI_ball⟩ := Metric.isOpen_iff.mp hI ϑ₀ hϑ₀
  set δ₃ := min (ρ ϑ₀) (1 - ρ ϑ₀)
  have hδ₃ : 0 < δ₃ := lt_min (hρ_mem ϑ₀ hϑ₀).1 (sub_pos.mpr (hρ_mem ϑ₀ hϑ₀).2)
  have hρ_ball : ∀ y : ℝ, dist y (ρ ϑ₀) < δ₃ → y ∈ Set.Ioo 0 1 := fun y hy ↦ by
    rw [Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith [min_le_left (ρ ϑ₀) (1 - ρ ϑ₀)],
      by linarith [min_le_right (ρ ϑ₀) (1 - ρ ϑ₀)]⟩
  set δ₀ := min δ₁ (min δ₂ δ₃)
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδ₀_le : δ₀ ≤ δ₁ := min_le_left δ₁ (min δ₂ δ₃)
  obtain ⟨δ₄, hδ₄, hρ_near⟩ := Metric.continuousAt_iff.mp
    (hρ_cont.continuousAt (hI.mem_nhds hϑ₀)) δ₀ hδ₀
  refine ⟨min δ₀ δ₄, lt_min hδ₀ hδ₄, fun ϑ hϑ_ne hdist ↦ ?_⟩
  have hϑ_δ₀ : dist ϑ ϑ₀ < δ₀ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hϑ_δ₂ : dist ϑ ϑ₀ < δ₂ :=
    lt_of_lt_of_le hϑ_δ₀ (min_le_right _ _ |>.trans (min_le_left _ _))
  have hϑ_I : ϑ ∈ I := hI_ball hϑ_δ₂
  have hϑ_J : ϑ ∈ Set.Ioo (ϑ₀ - δ₂) (ϑ₀ + δ₂) := by
    rw [Real.dist_eq, abs_lt] at hϑ_δ₂; exact ⟨by linarith, by linarith⟩
  have hϑ₀_J : ϑ₀ ∈ Set.Ioo (ϑ₀ - δ₂) (ϑ₀ + δ₂) := ⟨by linarith, by linarith⟩
  have hρϑ_dist : dist (ρ ϑ) (ρ ϑ₀) < δ₀ := hρ_near (lt_of_lt_of_le hdist (min_le_right _ _))
  have hρϑ_Ioo : ρ ϑ ∈ Set.Ioo 0 1 :=
    hρ_ball (ρ ϑ) (lt_of_lt_of_le hρϑ_dist (min_le_right _ _ |>.trans (min_le_right _ _)))
  obtain ⟨ϑ₁, _, hϑ₁_le, hMVT_θ⟩ := exists_mvt_Ioo hϑ₀_J hϑ_J
    fun t _ ↦ hasDerivAt_radialResidual_theta q s m p r (ρ ϑ₀) t
  obtain ⟨ξ, hξ_Ioo, hξ_le, hMVT_ρ⟩ := exists_mvt_Ioo (hρ_mem ϑ₀ hϑ₀) hρϑ_Ioo
    fun x hx ↦ hasDerivAt_radialResidual_rho q s m p r hx.1.ne' ϑ
  have hsum_zero : radialPartialRho q s m p r ξ ϑ * (ρ ϑ - ρ ϑ₀) +
      radialPartialTheta q s m p r (ρ ϑ₀) ϑ₁ * (ϑ - ϑ₀) = 0 := by
    rw [← hMVT_ρ, ← hMVT_θ, hres ϑ hϑ_I, hres ϑ₀ hϑ₀]; ring
  have h1 : ϑ - ϑ₀ ≠ 0 := sub_ne_zero.mpr hϑ_ne
  have h2 : radialPartialRho q s m p r ξ ϑ ≠ 0 :=
    (radialPartialRho_pos hq hs hm (hbud ϑ hϑ_I).1 (hbud ϑ hϑ_I).2.1
      (hbud ϑ hϑ_I).2.2 hξ_Ioo).ne'
  have hslope_eq : slope ρ ϑ₀ ϑ =
      -(radialPartialTheta q s m p r (ρ ϑ₀) ϑ₁ / radialPartialRho q s m p r ξ ϑ) := by
    rw [slope_def_field, ← neg_div, div_eq_div_iff h1 h2]; linear_combination hsum_zero
  rw [hslope_eq]
  have hρϑ_dist' : dist (ρ ϑ₀) (ρ ϑ) < δ₁ := by
    rw [dist_comm]; exact lt_of_lt_of_le hρϑ_dist hδ₀_le
  exact hG_ball ϑ₁ ϑ ξ
    (lt_of_le_of_lt (by simpa [dist_comm] using hϑ₁_le) (lt_of_lt_of_le hϑ_δ₀ hδ₀_le))
    (lt_of_lt_of_le hϑ_δ₀ hδ₀_le) (lt_of_le_of_lt hξ_le hρϑ_dist')

private lemma contDiffOn_of_residual_zero (p r : ℤ) (q s m : ℕ) (hq : 0 < q) (hs : 0 < s)
    (hm : 0 < m) {I : Set ℝ} (hI : IsOpen I) (ρ : ℝ → ℝ)
    (hρ_mem : ∀ ϑ ∈ I, ρ ϑ ∈ Set.Ioo 0 1) (hρ_cont : ContinuousOn ρ I)
    (hbud : ∀ ϑ ∈ I, 0 < arcA q p ϑ ∧ 0 < arcB m s r ϑ ∧ arcA q p ϑ + arcB m s r ϑ < Real.pi)
    (hres : ∀ ϑ ∈ I, radialResidual q s m p r (ρ ϑ) ϑ = 0) : ContDiffOn ℝ 1 ρ I := by
  rw [contDiffOn_one_iff_derivWithin hI.uniqueDiffOn]
  refine ⟨fun ϑ hϑ ↦ (hasDerivAt_of_residual_zero p r q s m hq hs hm hI ρ hρ_mem hρ_cont hbud hres
    hϑ).2.differentiableAt.differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn
      (fun ϑ ↦ -(radialPartialTheta q s m p r (ρ ϑ) ϑ / radialPartialRho q s m p r (ρ ϑ) ϑ)) I :=
    fun ϑ hϑ ↦ by
      have hd := hasDerivAt_of_residual_zero p r q s m hq hs hm hI ρ hρ_mem hρ_cont hbud hres hϑ
      have hρ_ne := (hρ_mem ϑ hϑ).1.ne'
      have hpair : ContinuousWithinAt (fun x ↦ (ρ x, x)) I ϑ :=
        (hρ_cont ϑ hϑ).prodMk continuousWithinAt_id
      exact (((continuousAt_radialPartialTheta q s m p r hρ_ne ϑ).tendsto.comp hpair).div
        ((continuousAt_radialPartialRho q s m p r hρ_ne ϑ).tendsto.comp hpair) hd.1.ne').neg
  exact hcont.congr fun ϑ hϑ ↦ by
    rw [derivWithin_of_isOpen hI hϑ]
    exact
      (hasDerivAt_of_residual_zero p r q s m hq hs hm hI ρ hρ_mem hρ_cont hbud hres hϑ).2.deriv

/-- Implicit derivative formula $\rho'(\vartheta) = -\mathcal R_\vartheta / \mathcal R_\rho$ for
$\rho(\vartheta) = \mathrm{candidateRoot}(q, s, m, A(\vartheta), B(\vartheta))$ on
$(2\pi p/q, 2\pi r/s)$. -/
theorem hasDerivAt_candidateRoot_Ioo {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hs3 : 3 ≤ s) (hmq2 : 2 ≤ m * q) {ϑ₀ : ℝ}
    (hϑ₀ : ϑ₀ ∈ Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) :
    let ρ := fun ϑ : ℝ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)
    let Rρ := ((s : ℝ) / m) * (ρ ϑ₀) ^ ((s : ℝ) / m - 1) * Real.sin (arcA q p ϑ₀) +
      (q : ℝ) * (ρ ϑ₀) ^ (q - 1) * Real.sin (arcB m s r ϑ₀)
    let Rϑ := (q : ℝ) * (ρ ϑ₀) ^ ((s : ℝ) / m) * Real.cos (arcA q p ϑ₀) -
      ((s : ℝ) / m) * (ρ ϑ₀) ^ q * Real.cos (arcB m s r ϑ₀) -
      ((q : ℝ) - (s : ℝ) / m) * Real.cos (arcA q p ϑ₀ + arcB m s r ϑ₀)
    0 < Rρ ∧ HasDerivAt ρ (-(Rϑ / Rρ)) ϑ₀ := by
  have hs_pos := lt_trans hq hqs
  have hcont : ContinuousOn (fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
      (Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) := by
    simpa only [Function.comp_def] using (continuousOn_candidateRoot hq hs_pos hm).comp
      ((continuous_arcA q p).continuousOn.prodMk (continuous_arcB m s r).continuousOn)
      (fun _ hϑ ↦ arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ)
  have hres := hasDerivAt_of_residual_zero p r q s m hq hs_pos hm isOpen_Ioo
    (fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
    (fun _ hϑ ↦ let b := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ
      candidateRoot_mem_Ioo hq hs_pos hm b.1 b.2.1 b.2.2)
    hcont (fun _ hϑ ↦ arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ)
    (fun _ hϑ ↦ let b := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ
      sub_eq_zero.mpr (radialEqLHS_candidateRoot hq hs_pos hm b.1 b.2.1 b.2.2))
    hϑ₀
  dsimp only [radialPartialRho, radialPartialTheta] at hres; exact hres

/-- The candidate radius $\rho(\vartheta)$ is $C^1$ on $(2\pi p/q, 2\pi r/s)$. -/
theorem contDiffOn_candidateRoot_Ioo {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hs3 : 3 ≤ s) (hmq2 : 2 ≤ m * q) :
    ContDiffOn ℝ 1 (fun ϑ : ℝ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
      (Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) := by
  have hs_pos := lt_trans hq hqs
  have hcont : ContinuousOn (fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
      (Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) := by
    simpa only [Function.comp_def] using (continuousOn_candidateRoot hq hs_pos hm).comp
      ((continuous_arcA q p).continuousOn.prodMk (continuous_arcB m s r).continuousOn)
      (fun _ hϑ ↦ arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ)
  exact contDiffOn_of_residual_zero p r q s m hq hs_pos hm isOpen_Ioo
    (fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
    (fun _ hϑ ↦ let b := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ
      candidateRoot_mem_Ioo hq hs_pos hm b.1 b.2.1 b.2.2)
    hcont (fun _ hϑ ↦ arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ)
    (fun _ hϑ ↦ let b := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ
      sub_eq_zero.mpr (radialEqLHS_candidateRoot hq hs_pos hm b.1 b.2.1 b.2.2))

/-- Along the candidate arc $\omega(\vartheta) = \rho(\vartheta) e^{i\vartheta}$, the velocity
$\omega'(\vartheta) \ne 0$ and the equal-parameter branch satisfies $\beta'(\vartheta) \ne 0$. -/
theorem hasDerivAt_beta_branch_ne_zero {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hs3 : 3 ≤ s) (hmq2 : 2 ≤ m * q) {ϑ₀ : ℝ}
    (hϑ₀ : ϑ₀ ∈ Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) :
    let ρ := fun ϑ : ℝ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)
    let ω := fun ϑ : ℝ ↦ (ρ ϑ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
    let β := fun ϑ : ℝ ↦ branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (ρ ϑ)
    (∃ ω' : ℂ, HasDerivAt ω ω' ϑ₀ ∧ ω' ≠ 0) ∧
      (∃ β' : ℝ, HasDerivAt β β' ϑ₀ ∧ β' ≠ 0) := by
  have hs_pos := lt_trans hq hqs
  set ρ : ℝ → ℝ := fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)
  set ω : ℝ → ℂ := fun ϑ ↦ (ρ ϑ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
  set β : ℝ → ℝ := fun ϑ ↦ branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (ρ ϑ)
  obtain ⟨_, hρ_deriv⟩ := hasDerivAt_candidateRoot_Ioo hq hqs hm hdet hs3 hmq2 hϑ₀
  set ρ' := -(radialPartialTheta q s m p r (ρ ϑ₀) ϑ₀ / radialPartialRho q s m p r (ρ ϑ₀) ϑ₀)
  have hbud₀ := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ₀
  have hρ₀_mem := candidateRoot_mem_Ioo hq hs_pos hm hbud₀.1 hbud₀.2.1 hbud₀.2.2
  have hexp_d : HasDerivAt (fun ϑ : ℝ ↦ Complex.exp ((ϑ : ℂ) * Complex.I))
      (Complex.exp ((ϑ₀ : ℂ) * Complex.I) * Complex.I) ϑ₀ :=
    (by simpa using (hasDerivAt_id ϑ₀).ofReal_comp.mul_const Complex.I :
      HasDerivAt (fun ϑ : ℝ ↦ (ϑ : ℂ) * Complex.I) Complex.I ϑ₀).cexp
  set ω' := Complex.exp ((ϑ₀ : ℂ) * Complex.I) * ((ρ' : ℂ) + (ρ ϑ₀ : ℂ) * Complex.I)
  have hω_deriv : HasDerivAt ω ω' ϑ₀ := by
    convert hρ_deriv.ofReal_comp.mul hexp_d using 1
    dsimp only [ω', ρ', radialPartialTheta, radialPartialRho]; push_cast; ring
  have hω'_ne : ω' ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Complex.zero_im] at him
    linarith [hρ₀_mem.1]
  have hsAB_ne := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hbud₀.1, hbud₀.2.1]) hbud₀.2.2).ne'
  have hAdiff : DifferentiableAt ℝ (arcA q p) ϑ₀ := by
    rw [show arcA q p = fun x ↦ (q : ℝ) * x - 2 * Real.pi * (p : ℝ) from funext (arcA_def q p)]
    fun_prop
  have hBdiff : DifferentiableAt ℝ (arcB m s r) ϑ₀ := by
    rw [show arcB m s r = fun x ↦ (2 * Real.pi * (r : ℝ) - (s : ℝ) * x) / (m : ℝ) from
      funext (arcB_def m s r)]
    fun_prop
  have hβ_deriv : HasDerivAt β (deriv β ϑ₀) ϑ₀ :=
    (((hρ_deriv.differentiableAt.pow q).mul hBdiff.sin).div
      (hAdiff.add hBdiff).sin hsAB_ne).hasDerivAt
  set β' := deriv β ϑ₀
  refine ⟨⟨ω', hω_deriv, hω'_ne⟩, ⟨β', hβ_deriv, fun hβ'0 ↦ ?_⟩⟩
  set e : ℤ := (s : ℤ) - (m : ℤ) * (q : ℤ)
  let H : ℝ → ℂ := fun ϑ ↦ ω ϑ ^ e * (ω ϑ ^ q - (β ϑ : ℂ)) ^ m - ((1 - β ϑ : ℝ) : ℂ) ^ m
  have hH_ev : H =ᶠ[𝓝 ϑ₀] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hϑ₀] with ϑ hϑ
    have hb := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ
    exact sub_eq_zero.mpr
      (equal_parameters_factor_resolution hq hs_pos hm hb.1 hb.2.1 hb.2.2).2.2.2.2.2.2.1
  have hω₀_ne : ω ϑ₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ₀_mem.1.ne') (Complex.exp_ne_zero _)
  have hze : HasDerivAt (fun ϑ ↦ ω ϑ ^ e) (ω' * ((e : ℂ) * ω ϑ₀ ^ (e - 1))) ϑ₀ := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_zpow e (ω ϑ₀) (Or.inl hω₀_ne)).scomp ϑ₀ hω_deriv
  have hzq1 : HasDerivAt (fun ϑ ↦ ω ϑ ^ q) ((q : ℂ) * ω ϑ₀ ^ (q - 1) * ω') ϑ₀ := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm ω'] using
      (hasDerivAt_pow q (ω ϑ₀)).scomp ϑ₀ hω_deriv
  have hpowm : HasDerivAt (fun ϑ ↦ (ω ϑ ^ q - (β ϑ : ℂ)) ^ m)
      ((m : ℂ) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ (m - 1) *
        ((q : ℂ) * ω ϑ₀ ^ (q - 1) * ω' - (β' : ℂ))) ϑ₀ := by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (hasDerivAt_pow m (ω ϑ₀ ^ q - (β ϑ₀ : ℂ))).scomp ϑ₀ (hzq1.fun_sub hβ_deriv.ofReal_comp)
  have h1β : HasDerivAt (fun ϑ ↦ ((1 - β ϑ : ℝ) : ℂ) ^ m)
      ((m : ℂ) * ((1 - β ϑ₀ : ℝ) : ℂ) ^ (m - 1) * (-(β' : ℂ))) ϑ₀ := by
    have hsub : HasDerivAt (fun ϑ ↦ ((1 - β ϑ : ℝ) : ℂ)) (-(β' : ℂ)) ϑ₀ := by
      simpa using (hβ_deriv.const_sub (1 : ℝ)).ofReal_comp
    simpa only [Function.comp_def, smul_eq_mul, mul_comm (-(β' : ℂ))] using
      (hasDerivAt_pow m ((1 - β ϑ₀ : ℝ) : ℂ)).scomp ϑ₀ hsub
  have hd0 := ((hze.mul hpowm).sub h1β).deriv
  have hd_zero : deriv H ϑ₀ = 0 :=
    ((hasDerivAt_const ϑ₀ (0 : ℂ)).congr_of_eventuallyEq hH_ev).deriv
  change deriv H ϑ₀ = _ at hd0; rw [hd_zero] at hd0
  simp only [hβ'0, Complex.ofReal_zero, neg_zero, mul_zero, sub_zero] at hd0
  have hs_eq : (e : ℂ) + (m : ℂ) * q = s := by dsimp only [e]; push_cast; ring
  have hω_rel : ω' * ((e : ℂ) * ω ϑ₀ ^ (e - 1)) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ m +
      ω ϑ₀ ^ e * ((m : ℂ) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ (m - 1) * ((q : ℂ) * ω ϑ₀ ^ (q - 1) * ω')) =
      ω' * ω ϑ₀ ^ (e - 1) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ (m - 1) *
        ((s : ℂ) * ω ϑ₀ ^ q - (e : ℂ) * (β ϑ₀ : ℂ)) := by
    rw [show (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ m =
        (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ (m - 1) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) by
          rw [← pow_succ, Nat.sub_add_cancel hm],
      show ω ϑ₀ ^ e = ω ϑ₀ ^ (e - 1) * ω ϑ₀ by rw [← zpow_add_one₀ hω₀_ne]; ring_nf]
    calc _ = ω' * ω ϑ₀ ^ (e - 1) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ)) ^ (m - 1) *
          ((m : ℂ) * (q : ℂ) * (ω ϑ₀ ^ (q - 1) * ω ϑ₀) +
            (e : ℂ) * (ω ϑ₀ ^ q - (β ϑ₀ : ℂ))) := by ring
      _ = _ := by
          rw [show ω ϑ₀ ^ (q - 1) * ω ϑ₀ = ω ϑ₀ ^ q by rw [← pow_succ, Nat.sub_add_cancel hq],
            ← hs_eq]; ring
  rw [hω_rel] at hd0
  have hw_im_pos : 0 < (ω ϑ₀ ^ q).im :=
    (omega_pow_q_props (p := p) (q := q) hρ₀_mem.1 hbud₀.1 (by linarith)).2.2.2.1
  have hfac_ne : ω ϑ₀ ^ q - (β ϑ₀ : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him; linarith
  have hlin_ne : (s : ℂ) * ω ϑ₀ ^ q - (e : ℂ) * (β ϑ₀ : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, Complex.zero_im] at him
    have : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos; nlinarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hω'_ne (zpow_ne_zero _ hω₀_ne))
    (pow_ne_zero _ hfac_ne)) hlin_ne hd0.symm

/-- Endpoint limits of the equal-parameter branch $\beta(\vartheta)$ when $3 \le s$ and
$3 \le m q$ (which holds for all $n \ge 4$): $\beta(\vartheta) \to 1$ as $\vartheta \downarrow
2\pi p / q$, and $\beta(\vartheta) \to 0$ as $\vartheta \uparrow 2\pi r / s$. -/
theorem tendsto_beta_branch_endpoints {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hs3 : 3 ≤ s) (hmq3 : 3 ≤ m * q) :
    let a := 2 * Real.pi * (p : ℝ) / q; let b := 2 * Real.pi * (r : ℝ) / s
    let β := fun ϑ : ℝ ↦
      branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
    Filter.Tendsto β (𝓝[>] a) (𝓝 1) ∧ Filter.Tendsto β (𝓝[<] b) (𝓝 0) := by
  obtain ⟨_, hB₀, hA₀, hAa, hBa, hAb, hBb⟩ := arc_endpoints_eval hq hqs hm hdet hs3 hmq3
  obtain ⟨hρ_a, hρ_b⟩ := tendsto_radialBranch_endpoints hq hqs hm hdet hs3 hmq3
  have hA := continuous_arcA q p; have hB := continuous_arcB m s r
  set βfun : ℝ → ℝ := fun ϑ ↦
    candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ) ^ q *
      Real.sin (arcB m s r ϑ) / Real.sin (arcA q p ϑ + arcB m s r ϑ)
  have hβ_eq : (fun ϑ ↦ branchBeta q (arcA q p ϑ) (arcB m s r ϑ)
      (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))) = βfun :=
    funext fun _ ↦ branchBeta_def q _ _ _
  dsimp only; rw [hβ_eq]; constructor
  · have hsBa := Real.sin_pos_of_pos_of_lt_pi (hBa ▸ hB₀.1) (hBa ▸ hB₀.2)
    have h1 := (hρ_a.pow q).mul
      ((Real.continuous_sin.comp hB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 := (Real.continuous_sin.comp (hA.fun_add hB)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (2 * Real.pi * (p : ℝ) / q) ≤ 𝓝 _)
    have hd : Filter.Tendsto βfun (𝓝[>] (2 * Real.pi * (p : ℝ) / q))
        (𝓝 (1 ^ q * Real.sin (arcB m s r (2 * Real.pi * (p : ℝ) / q)) /
          Real.sin (arcA q p (2 * Real.pi * (p : ℝ) / q) +
            arcB m s r (2 * Real.pi * (p : ℝ) / q)))) :=
      h1.div h2 (by simpa [hAa, zero_add] using hsBa.ne')
    simpa [hAa, zero_add, div_self hsBa.ne'] using hd
  · have hsAb := Real.sin_pos_of_pos_of_lt_pi (hAb ▸ hA₀.1) (hAb ▸ hA₀.2)
    have h1 := (hρ_b.pow q).mul
      ((Real.continuous_sin.comp hB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 := (Real.continuous_sin.comp (hA.fun_add hB)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (2 * Real.pi * (r : ℝ) / s) ≤ 𝓝 _)
    have hd : Filter.Tendsto βfun (𝓝[<] (2 * Real.pi * (r : ℝ) / s))
        (𝓝 (1 ^ q * Real.sin (arcB m s r (2 * Real.pi * (r : ℝ) / s)) /
          Real.sin (arcA q p (2 * Real.pi * (r : ℝ) / s) +
            arcB m s r (2 * Real.pi * (r : ℝ) / s)))) :=
      h1.div h2 (by simpa [hBb, add_zero] using hsAb.ne')
    simpa [hBb, Real.sin_zero] using hd

/-- Strict monotonicity (decreasing) and bijectivity of $\beta(\vartheta)$ mapping
$(2\pi p / q, 2\pi r / s)$ onto $(0, 1)$ when $3 \le s$ and $3 \le m q$ (in particular for all
$n \ge 4$). -/
theorem strictAntiOn_beta_branch {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hs3 : 3 ≤ s) (hmq3 : 3 ≤ m * q) :
    let a := 2 * Real.pi * (p : ℝ) / q; let b := 2 * Real.pi * (r : ℝ) / s
    let β := fun ϑ : ℝ ↦
      branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
    StrictAntiOn β (Set.Ioo a b) ∧ Set.BijOn β (Set.Ioo a b) (Set.Ioo 0 1) := by
  have hs_pos := lt_trans hq hqs; have hmq2 : 2 ≤ m * q := by omega
  set I := Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)
  set β : ℝ → ℝ := fun ϑ ↦
    branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
  have hβ_mem : ∀ ϑ ∈ I, β ϑ ∈ Set.Ioo 0 1 := fun ϑ hϑ ↦
    have hb := arc_budget_Ioo hq hqs hm hdet hs3 hmq2 hϑ
    (equal_parameters_factor_resolution hq hs_pos hm hb.1 hb.2.1 hb.2.2).2.1
  have hβ_deriv : ∀ ϑ ∈ I, HasDerivAt β (deriv β ϑ) ϑ ∧ deriv β ϑ ≠ 0 := fun ϑ hϑ ↦ by
    obtain ⟨β', hd, hne⟩ := (hasDerivAt_beta_branch_ne_zero hq hqs hm hdet hs3 hmq2 hϑ).2
    rw [← hd.deriv] at hne; exact ⟨hd.deriv ▸ hd, hne⟩
  have hβ_cont : ContinuousOn β I := fun ϑ hϑ ↦ (hβ_deriv ϑ hϑ).1.continuousAt.continuousWithinAt
  have hβ_inj : I.InjOn β := fun ϑ₁ h1 ϑ₂ h2 heq ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub := Set.Icc_subset_Ioo h1.1 h2.2
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt (hβ_cont.mono hsub) heq
        fun x hx ↦ (hβ_deriv x (hsub (Set.Ioo_subset_Icc_self hx))).1
      exact (hβ_deriv c (hsub (Set.Ioo_subset_Icc_self hc))).2 hc0
    · have hsub := Set.Icc_subset_Ioo h2.1 h1.2
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hgt (hβ_cont.mono hsub) heq.symm
        fun x hx ↦ (hβ_deriv x (hsub (Set.Ioo_subset_Icc_self hx))).1
      exact (hβ_deriv c (hsub (Set.Ioo_subset_Icc_self hc))).2 hc0
  obtain ⟨hleft, hright⟩ := tendsto_beta_branch_endpoints hq hqs hm hdet hs3 hmq3
  have hanti : StrictAntiOn β I := fun ϑ₁ h1 ϑ₂ h2 hlt ↦ by_contra fun hle ↦ by
    have hlt_β := lt_of_le_of_ne (le_of_not_gt hle) fun heq ↦ hlt.ne (hβ_inj h1 h2 heq)
    obtain ⟨ϑ₀, hϑ₀, hϑ₀_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT h1.1)
      (hleft.eventually (lt_mem_nhds (hβ_mem ϑ₂ h2).2))).exists
    have hsub := Set.Icc_subset_Ioo hϑ₀.1 h1.2
    obtain ⟨ϑs, hϑs, hϑs_eq⟩ :=
      intermediate_value_Ioo' hϑ₀.2.le (hβ_cont.mono hsub) ⟨hlt_β, hϑ₀_gt⟩
    exact ne_of_lt (lt_trans hϑs.2 hlt) (hβ_inj (hsub (Set.Ioo_subset_Icc_self hϑs)) h2 hϑs_eq)
  have hab := (arc_endpoints_eval hq hqs hm hdet hs3 hmq3).1
  refine ⟨hanti, hβ_mem, hanti.injOn, fun y hy ↦ ?_⟩
  obtain ⟨ϑ₁, hϑ₁, hϑ₁_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hab) (hleft.eventually (lt_mem_nhds hy.2))).exists
  obtain ⟨ϑ₂, hϑ₂, hϑ₂_lt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hϑ₁.2) (hright.eventually (gt_mem_nhds hy.1))).exists
  have hsub := Set.Icc_subset_Ioo hϑ₁.1 hϑ₂.2
  obtain ⟨ϑs, hϑs, hϑs_eq⟩ :=
    intermediate_value_Ioo' hϑ₂.1.le (hβ_cont.mono hsub) ⟨hϑ₂_lt, hϑ₁_gt⟩
  exact ⟨ϑs, hsub (Set.Ioo_subset_Icc_self hϑs), hϑs_eq⟩

/-- Bijectivity specialization of `strictAntiOn_beta_branch` directly for a Farey interval of
`F_n^+` when `4 ≤ n`. -/
theorem bijOn_beta_branch {n : ℕ} (hn : 4 ≤ n) {f g : ℚ} (hcons : IsConsecutiveFareyPos n f g) :
    let d := orientFareyPair f g (((f : ℝ) + (g : ℝ)) / 2)
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let m := arcM n q
    let β := fun ϑ : ℝ ↦
      branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
    StrictAntiOn β (Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) ∧
      Set.BijOn β (Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s))
        (Set.Ioo 0 1) := by
  have hlt : (f : ℝ) < (g : ℝ) := Rat.cast_lt.mpr hcons.1.lt
  have hspec := orientFareyPair_spec (by omega) hcons
    (by linarith : (f : ℝ) < ((f : ℝ) + (g : ℝ)) / 2) (by linarith)
  have h4 := angle_budget_four_le hn hcons
    (by linarith : (f : ℝ) < ((f : ℝ) + (g : ℝ)) / 2) (by linarith)
  dsimp only at hspec h4 ⊢
  exact strictAntiOn_beta_branch hspec.1 hspec.2.1 hspec.2.2.2.2.2.2.2.2.2.2.2.2.1
    hspec.2.2.2.2.2.1 h4.1 h4.2.1

end Papers.arxiv_2609_26058

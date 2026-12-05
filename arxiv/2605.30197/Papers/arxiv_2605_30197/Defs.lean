module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Arnold, Stefan Egger, "Connection of
   hypocoercivity and hypocontractivity via the $θ$-methods", arXiv:2605.30197 (v2),
   https://arxiv.org/abs/2605.30197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Hypocoercivity

import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Definitions for $\theta$-Methods, Discrete Hypocontractivity, and Möbius Maps

Core definitions and foundational operator API for Arnold and Egger,
"Connection of hypocoercivity and hypocontractivity via the $\theta$-methods"
(`arXiv:2605.30197v2`), Sections 1–3:

1. **Discrete contractivity and hypocontractivity**: `IsContractive`, `IsSemiContractive`,
   `IsHypocontractive`, the discrete hypocontractivity Gram operator `dhcGram` with its telescoping
   identity `dhcGram_eq_one_sub`, and the discrete hypocontractivity index `HasDHCIndex`.
2. **Scalar Möbius map and $\theta$-method operator**: `mobiusTheta` (with general-$\theta$ and
   midpoint-rule unit-disk mapping properties), `mobiusThetaOp`, `thetaMethodOp`, spectral and
   coercivity invertibility criteria for $I + \theta \tau B$, and equivalence to the
   $\theta$-method one-step recurrence.
3. **Non-vacuity witness**: joint inhabitation of the standing hypotheses on `ℂ`
   (`standing_hypotheses_inhabited`).

## Main declarations

* `Papers.«arxiv-2605.30197».IsContractive`, `Papers.«arxiv-2605.30197».IsSemiContractive`,
  `Papers.«arxiv-2605.30197».IsHypocontractive`
* `Papers.«arxiv-2605.30197».dhcGram`, `Papers.«arxiv-2605.30197».dhcGram_eq_one_sub`,
  `Papers.«arxiv-2605.30197».HasDHCIndex`
* `Papers.«arxiv-2605.30197».mobiusTheta`, `Papers.«arxiv-2605.30197».mobiusTheta_norm_lt_one_iff`,
  `Papers.«arxiv-2605.30197».mobiusThetaOp`, `Papers.«arxiv-2605.30197».thetaMethodOp`
* `Papers.«arxiv-2605.30197».isUnit_one_sub_theta_smul_iff`,
  `Papers.«arxiv-2605.30197».isUnit_one_add_theta_smul_iff`,
  `Papers.«arxiv-2605.30197».isUnit_one_add_theta_smul_iff_neg`,
  `Papers.«arxiv-2605.30197».isUnit_one_add_theta_smul_zero`,
  `Papers.«arxiv-2605.30197».isUnit_one_sub_theta_smul_zero`,
  `Papers.«arxiv-2605.30197».isUnit_one_add_theta_smul_of_hermitianPart_nonneg`,
  `Papers.«arxiv-2605.30197».isUnit_one_add_theta_smul_of_isHypocoercive`,
  `Papers.«arxiv-2605.30197».thetaMethod_recurrence_iff`
* `Papers.«arxiv-2605.30197».standing_hypotheses_inhabited`
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30197

open Complex Metric Set
open scoped InnerProductSpace

/-! ### Discrete contractivity, hypocontractivity, and dHC-index -/

section DiscreteContractivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator `D : H →L[ℂ] H` is *contractive* if `‖D‖ < 1`. -/
def IsContractive (D : H →L[ℂ] H) : Prop := ‖D‖ < 1

/-- Definitional expansion of `IsContractive`. -/
theorem isContractive_def (D : H →L[ℂ] H) : IsContractive D = (‖D‖ < 1) := by
  rw [IsContractive]

/-- Norm characterization of `IsContractive`. -/
@[simp]
theorem isContractive_iff (D : H →L[ℂ] H) : IsContractive D ↔ ‖D‖ < 1 := by
  rw [isContractive_def]

/-- A bounded operator `D : H →L[ℂ] H` is *semi-contractive* if `‖D‖ ≤ 1`. -/
def IsSemiContractive (D : H →L[ℂ] H) : Prop := ‖D‖ ≤ 1

/-- Definitional expansion of `IsSemiContractive`. -/
theorem isSemiContractive_def (D : H →L[ℂ] H) : IsSemiContractive D = (‖D‖ ≤ 1) := by
  rw [IsSemiContractive]

/-- Norm characterization of `IsSemiContractive`. -/
@[simp]
theorem isSemiContractive_iff (D : H →L[ℂ] H) : IsSemiContractive D ↔ ‖D‖ ≤ 1 := by
  rw [isSemiContractive_def]

/-- Every contractive operator is semi-contractive. -/
theorem IsContractive.isSemiContractive {D : H →L[ℂ] H} (hD : IsContractive D) :
    IsSemiContractive D := by
  rw [isSemiContractive_iff]; rw [isContractive_iff] at hD; exact hD.le

/-- A bounded operator `D : H →L[ℂ] H` is *hypocontractive* if there exist `C ≥ 1` and
`0 < λ < 1` such that `‖(D ^ k) x‖ ≤ C * λ ^ k * ‖x‖` for all `k : ℕ` and `x : H`. -/
def IsHypocontractive (D : H →L[ℂ] H) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
    ∀ k : ℕ, ∀ x : H, ‖(D ^ k) x‖ ≤ C * lam ^ k * ‖x‖

/-- Definitional expansion of `IsHypocontractive`. -/
theorem isHypocontractive_def (D : H →L[ℂ] H) :
    IsHypocontractive D =
      (∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∀ k : ℕ, ∀ x : H, ‖(D ^ k) x‖ ≤ C * lam ^ k * ‖x‖) := by
  rw [IsHypocontractive]

/-- Vector-norm characterization of `IsHypocontractive`. -/
theorem isHypocontractive_iff (D : H →L[ℂ] H) :
    IsHypocontractive D ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∀ k : ℕ, ∀ x : H, ‖(D ^ k) x‖ ≤ C * lam ^ k * ‖x‖ := by
  rw [isHypocontractive_def]

/-- Operator-norm characterization of `IsHypocontractive`. -/
theorem isHypocontractive_iff_norm_pow_le (D : H →L[ℂ] H) :
    IsHypocontractive D ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∀ k : ℕ, ‖D ^ k‖ ≤ C * lam ^ k := by
  rw [isHypocontractive_iff]
  refine ⟨fun ⟨C, hC, lam, h0, h1, h⟩ ↦ ⟨C, hC, lam, h0, h1, fun k ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h k)⟩,
    fun ⟨C, hC, lam, h0, h1, h⟩ ↦ ⟨C, hC, lam, h0, h1, fun k x ↦
      ((D ^ k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg x))⟩⟩

/-- Every contractive operator is hypocontractive. -/
theorem IsContractive.isHypocontractive {D : H →L[ℂ] H} (hD : IsContractive D) :
    IsHypocontractive D := by
  rw [isContractive_iff] at hD; rw [isHypocontractive_iff]
  set lam : ℝ := (‖D‖ + 1) / 2
  have hD_le : ‖D‖ ≤ lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith [norm_nonneg D]
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  refine ⟨1, le_rfl, lam, hlam_pos, hlam_lt, fun k x ↦ ?_⟩
  rw [one_mul]
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖D ((D ^ k) x)‖ ≤ ‖D‖ * ‖(D ^ k) x‖ := D.le_opNorm _
      _ ≤ lam * (lam ^ k * ‖x‖) := mul_le_mul hD_le ih (norm_nonneg _) hlam_pos.le
      _ = lam * lam ^ k * ‖x‖ := by ring

end DiscreteContractivity

section DHCIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `m`-th discrete hypocontractivity Gram operator
$\sum_{j=0}^{m} (D^*)^j (I - D^* D) D^j$. -/
def dhcGram (D : H →L[ℂ] H) (m : ℕ) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range (m + 1), (D.adjoint ^ j) ∘L (1 - D.adjoint ∘L D) ∘L (D ^ j)

/-- Definitional expansion of `dhcGram`. -/
theorem dhcGram_def (D : H →L[ℂ] H) (m : ℕ) :
    dhcGram D m =
      ∑ j ∈ Finset.range (m + 1), (D.adjoint ^ j) ∘L (1 - D.adjoint ∘L D) ∘L (D ^ j) := by
  rw [dhcGram]

/-- Base case `m = 0` for `dhcGram`. -/
@[simp]
theorem dhcGram_zero (D : H →L[ℂ] H) : dhcGram D 0 = 1 - D.adjoint ∘L D := by
  rw [dhcGram_def]; simp [ContinuousLinearMap.one_def]

/-- Inductive step for `dhcGram`. -/
@[simp]
theorem dhcGram_succ (D : H →L[ℂ] H) (m : ℕ) :
    dhcGram D (m + 1) =
      dhcGram D m + (D.adjoint ^ (m + 1)) ∘L (1 - D.adjoint ∘L D) ∘L (D ^ (m + 1)) := by
  rw [dhcGram_def, dhcGram_def, Finset.sum_range_succ]

/-- Telescoping identity for `dhcGram`:
$\sum_{j=0}^{m} (D^*)^j (I - D^* D) D^j = I - (D^*)^{m+1} D^{m+1}$. -/
theorem dhcGram_eq_one_sub (D : H →L[ℂ] H) (m : ℕ) :
    dhcGram D m = 1 - (D.adjoint ^ (m + 1)) ∘L (D ^ (m + 1)) := by
  induction m with
  | zero => rw [dhcGram_zero, pow_one, pow_one]
  | succ m ih =>
    rw [dhcGram_succ, ih]
    have hterm :
        (D.adjoint ^ (m + 1)) ∘L (1 - D.adjoint ∘L D) ∘L (D ^ (m + 1)) =
          (D.adjoint ^ (m + 1)) ∘L (D ^ (m + 1)) -
            (D.adjoint ^ (m + 2)) ∘L (D ^ (m + 2)) := by
      simp only [← ContinuousLinearMap.mul_def]
      rw [pow_succ D.adjoint (m + 1), pow_succ' D (m + 1)]; noncomm_ring
    rw [hterm]; abel

/-- `dhcGram D m` is self-adjoint for every `m : ℕ`. -/
theorem isSelfAdjoint_dhcGram (D : H →L[ℂ] H) (m : ℕ) : IsSelfAdjoint (dhcGram D m) := by
  rw [dhcGram_eq_one_sub, IsSelfAdjoint, star_sub, star_one, ← ContinuousLinearMap.mul_def,
    star_mul, ← ContinuousLinearMap.star_eq_adjoint, star_pow, star_pow, star_star,
    ContinuousLinearMap.mul_def]

private lemma re_inner_one_sub_adjoint_comp_self (A : H →L[ℂ] H) (x : H) :
    (⟪(1 - A.adjoint ∘L A) x, x⟫_ℂ).re = ‖x‖ ^ 2 - ‖A x‖ ^ 2 := by
  rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_left, Complex.sub_re,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Quadratic form of `dhcGram D m`:
`Re ⟪dhcGram D m x, x⟫ = ‖x‖ ^ 2 - ‖(D ^ (m + 1)) x‖ ^ 2`. -/
@[simp]
theorem re_inner_dhcGram_apply_self (D : H →L[ℂ] H) (m : ℕ) (x : H) :
    (⟪dhcGram D m x, x⟫_ℂ).re = ‖x‖ ^ 2 - ‖(D ^ (m + 1)) x‖ ^ 2 := by
  have hadj : (D ^ (m + 1)).adjoint = D.adjoint ^ (m + 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  rw [dhcGram_eq_one_sub, ← hadj]
  exact re_inner_one_sub_adjoint_comp_self (D ^ (m + 1)) x

/-- `m` is the *discrete hypocontractivity index (dHC-index)* of `D` if `D` is
semi-contractive and `m` is the smallest integer such that `dhcGram D m ≥ κ • 1` for some
`κ > 0`. -/
def HasDHCIndex (D : H →L[ℂ] H) (m : ℕ) : Prop :=
  IsSemiContractive D ∧
    (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D m) ∧
    (∀ k < m, ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D k)

/-- Definitional expansion of `HasDHCIndex`. -/
theorem hasDHCIndex_def (D : H →L[ℂ] H) (m : ℕ) :
    HasDHCIndex D m =
      (IsSemiContractive D ∧
        (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D m) ∧
        (∀ k < m, ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D k)) := by
  rw [HasDHCIndex]

/-- Expanded characterization of `HasDHCIndex`. -/
@[simp]
theorem hasDHCIndex_iff (D : H →L[ℂ] H) (m : ℕ) :
    HasDHCIndex D m ↔
      ‖D‖ ≤ 1 ∧
        (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D m) ∧
        (∀ k < m, ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D k) := by
  rw [hasDHCIndex_def, isSemiContractive_iff]

/-- Every operator with a dHC-index is semi-contractive. -/
theorem HasDHCIndex.isSemiContractive {D : H →L[ℂ] H} {m : ℕ} (hm : HasDHCIndex D m) :
    IsSemiContractive D :=
  ((hasDHCIndex_def D m) ▸ hm).1

/-- The dHC-index of an operator is unique if it exists. -/
theorem HasDHCIndex.unique {D : H →L[ℂ] H} {m₁ m₂ : ℕ}
    (h₁ : HasDHCIndex D m₁) (h₂ : HasDHCIndex D m₂) : m₁ = m₂ := by
  rw [hasDHCIndex_def] at h₁ h₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 m₁ hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 m₂ hgt)

/-- `HasDHCIndex D 0` holds if and only if `1 - D^* D` is uniformly coercive. -/
theorem hasDHCIndex_zero_iff (D : H →L[ℂ] H) :
    HasDHCIndex D 0 ↔ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ 1 - D.adjoint ∘L D := by
  rw [hasDHCIndex_def, isSemiContractive_iff, dhcGram_zero]
  have hsa : IsSelfAdjoint (1 - D.adjoint ∘L D) := by
    simpa only [dhcGram_zero] using isSelfAdjoint_dhcGram D 0
  refine ⟨fun ⟨_, hκ, _⟩ ↦ hκ, fun ⟨κ, hκ_pos, hκ⟩ ↦ ?_⟩
  have hquad := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint hsa κ).mp hκ
  have hsemi : ‖D‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    have hx := hquad x
    rw [re_inner_one_sub_adjoint_comp_self D x] at hx
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖x‖, hκ_pos])
  exact ⟨hsemi, ⟨κ, hκ_pos, hκ⟩, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩

/-- Existence of a finite dHC-index for a semi-contractive operator reduces to existence of
some `m` for which `dhcGram D m` is coercive. -/
theorem exists_hasDHCIndex_iff_exists_coercive {D : H →L[ℂ] H} (hD : IsSemiContractive D) :
    (∃ m : ℕ, HasDHCIndex D m) ↔
      ∃ m : ℕ, ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D m := by
  classical
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ((hasDHCIndex_def D m) ▸ hm).2.1⟩, fun h ↦ ?_⟩
  exact ⟨Nat.find h, (hasDHCIndex_def D _).mpr ⟨hD, Nat.find_spec h, fun k hk ↦ Nat.find_min h hk⟩⟩

/-- Every contractive operator has dHC-index `0`. -/
theorem IsContractive.hasDHCIndex_zero {D : H →L[ℂ] H} (hD : IsContractive D) :
    HasDHCIndex D 0 := by
  rw [isContractive_iff] at hD; rw [hasDHCIndex_zero_iff]
  have hsa : IsSelfAdjoint (1 - D.adjoint ∘L D) := by
    simpa only [dhcGram_zero] using isSelfAdjoint_dhcGram D 0
  refine ⟨1 - ‖D‖ ^ 2, sub_pos.mpr (by nlinarith [norm_nonneg D]), ?_⟩
  rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint hsa]
  intro x; rw [re_inner_one_sub_adjoint_comp_self D x]
  have hDx : ‖D x‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm x) 2
  linarith

end DHCIndex

/-! ### Scalar Möbius transformation and $\theta$-method operator -/

section ThetaMethod

/-- Scalar Möbius transformation
$M_{\theta,\tau}(z) = \frac{1 + (1 - \theta)\tau z}{1 - \theta \tau z}$
associated to the $\theta$-method. -/
def mobiusTheta (θ τ : ℝ) (z : ℂ) : ℂ :=
  (1 + (((1 - θ) * τ : ℝ) : ℂ) * z) / (1 - ((θ * τ : ℝ) : ℂ) * z)

/-- Definitional expansion of `mobiusTheta`. -/
theorem mobiusTheta_def (θ τ : ℝ) (z : ℂ) :
    mobiusTheta θ τ z = (1 + (((1 - θ) * τ : ℝ) : ℂ) * z) / (1 - ((θ * τ : ℝ) : ℂ) * z) := by
  rw [mobiusTheta]

/-- Characterization of the pole `1 - θ τ z = 0` for `θ ≠ 0` and `τ ≠ 0`. -/
theorem mobiusTheta_denom_ne_zero_iff {θ τ : ℝ} (hθ : θ ≠ 0) (hτ : τ ≠ 0) (z : ℂ) :
    1 - ((θ * τ : ℝ) : ℂ) * z ≠ 0 ↔ z ≠ ((1 / (θ * τ) : ℝ) : ℂ) := by
  have hprod : ((θ * τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hθ hτ)
  rw [ne_eq, ne_eq, sub_eq_zero]
  constructor
  · intro h hz; apply h; rw [hz]; push_cast; field_simp [hθ, hτ]
  · intro h heq; apply h
    have h1 : z = ((θ * τ : ℝ) : ℂ)⁻¹ := by
      calc z = (((θ * τ : ℝ) : ℂ)⁻¹ * ((θ * τ : ℝ) : ℂ)) * z := by
            rw [inv_mul_cancel₀ hprod, one_mul]
        _ = ((θ * τ : ℝ) : ℂ)⁻¹ * (((θ * τ : ℝ) : ℂ) * z) := by ring
        _ = ((θ * τ : ℝ) : ℂ)⁻¹ := by rw [← heq, mul_one]
    rw [h1]; push_cast; simp

/-- When `θ ≥ 0`, `τ > 0`, and `z.re < 0`, the denominator `1 - θ τ z` of `mobiusTheta θ τ z` is
nonzero. -/
theorem mobiusTheta_denom_ne_zero_of_re_neg {θ τ : ℝ} (hθ : 0 ≤ θ) (hτ : 0 < τ) {z : ℂ}
    (hz : z.re < 0) :
    1 - ((θ * τ : ℝ) : ℂ) * z ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.zero_re] at hre
  nlinarith [mul_nonneg hθ hτ.le]

/-- Scalar contractivity criterion for `mobiusTheta θ τ`: whenever `1 - θ τ z ≠ 0`,
`‖mobiusTheta θ τ z‖ < 1` if and only if `2 * z.re * τ + (1 - 2 * θ) * ‖z‖ ^ 2 * τ ^ 2 < 0`
(Remark 2 of `arXiv:2605.30197v2`). -/
theorem mobiusTheta_norm_lt_one_iff {θ τ : ℝ} {z : ℂ}
    (hden : 1 - ((θ * τ : ℝ) : ℂ) * z ≠ 0) :
    ‖mobiusTheta θ τ z‖ < 1 ↔
      2 * z.re * τ + (1 - 2 * θ) * ‖z‖ ^ 2 * τ ^ 2 < 0 := by
  rw [mobiusTheta_def, norm_div, div_lt_one (norm_pos_iff.mpr hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    zero_add, zero_sub]
  constructor <;> intro h <;> nlinarith

private lemma mobiusTheta_half_eq {τ : ℝ} (z : ℂ) :
    mobiusTheta (1 / 2) τ z = (1 + ((τ / 2 : ℝ) : ℂ) * z) / (1 - ((τ / 2 : ℝ) : ℂ) * z) := by
  rw [mobiusTheta_def]
  rw [show ((1 - (1 / 2 : ℝ)) * τ : ℝ) = τ / 2 by ring,
    show ((1 / 2 : ℝ) * τ : ℝ) = τ / 2 by ring]

private lemma mobiusTheta_half_denom_ne_zero {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ≠ ((2 / τ : ℝ) : ℂ)) : 1 - ((τ / 2 : ℝ) : ℂ) * z ≠ 0 := by
  have heq : (1 / ((1 / 2 : ℝ) * τ) : ℝ) = 2 / τ := by ring
  have h := (mobiusTheta_denom_ne_zero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0) hτ.ne' z).mpr
    (heq ▸ hz)
  have h2 : ((1 / 2 : ℝ) * τ : ℝ) = τ / 2 := by ring
  simpa only [h2] using h

private lemma norm_one_add_sq_sub_norm_one_sub_sq (w : ℂ) :
    ‖1 + w‖ ^ 2 - ‖1 - w‖ ^ 2 = 4 * w.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re,
    Complex.sub_im, zero_add, zero_sub]
  ring

/-- On its domain $\mathbb{C} \setminus \{2 / \tau\}$, the midpoint-rule Möbius map
`mobiusTheta (1 / 2) τ` maps into the open unit disk if and only if `z.re < 0`. -/
theorem mobiusTheta_half_norm_lt_one_iff {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ≠ ((2 / τ : ℝ) : ℂ)) :
    ‖mobiusTheta (1 / 2) τ z‖ < 1 ↔ z.re < 0 := by
  rw [mobiusTheta_half_eq]
  set w : ℂ := ((τ / 2 : ℝ) : ℂ) * z
  have hden_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (mobiusTheta_half_denom_ne_zero hτ hz)
  rw [norm_div, div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := norm_one_add_sq_sub_norm_one_sub_sq w
  have hwre : w.re = (τ / 2) * z.re := by simp only [w, Complex.re_ofReal_mul]
  have ht2 : 0 < τ / 2 := by positivity
  constructor <;> intro h <;> nlinarith

/-- If `z.re < 0` and `τ > 0`, then `‖mobiusTheta (1 / 2) τ z‖ < 1`. -/
theorem mobiusTheta_half_norm_lt_one_of_re_neg {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z.re < 0) :
    ‖mobiusTheta (1 / 2) τ z‖ < 1 := by
  have hne : z ≠ ((2 / τ : ℝ) : ℂ) := fun heq ↦ by
    have hre : z.re = 2 / τ := by rw [heq, Complex.ofReal_re]
    have hpos : 0 < 2 / τ := by positivity
    linarith
  exact (mobiusTheta_half_norm_lt_one_iff hτ hne).mpr hz

/-- On its domain $\mathbb{C} \setminus \{2 / \tau\}$, `‖mobiusTheta (1 / 2) τ z‖ ≤ 1` if and
only if `z.re ≤ 0`. -/
theorem mobiusTheta_half_norm_le_one_iff {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ≠ ((2 / τ : ℝ) : ℂ)) :
    ‖mobiusTheta (1 / 2) τ z‖ ≤ 1 ↔ z.re ≤ 0 := by
  rw [mobiusTheta_half_eq]
  set w : ℂ := ((τ / 2 : ℝ) : ℂ) * z
  have hden_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (mobiusTheta_half_denom_ne_zero hτ hz)
  rw [norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := norm_one_add_sq_sub_norm_one_sub_sq w
  have hwre : w.re = (τ / 2) * z.re := by simp only [w, Complex.re_ofReal_mul]
  have ht2 : 0 < τ / 2 := by positivity
  constructor <;> intro h <;> nlinarith

/-- Explicit inverse formula for `mobiusTheta (1 / 2) τ` on `ℂ \ {-1}`. -/
theorem mobiusTheta_half_inv {τ : ℝ} (hτ : τ ≠ 0) {w : ℂ} (hw : w ≠ -1) :
    mobiusTheta (1 / 2) τ (((2 / τ : ℝ) : ℂ) * ((w - 1) / (w + 1))) = w := by
  rw [mobiusTheta_half_eq]
  have hw1 : w + 1 ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hprod : ((τ / 2 : ℝ) : ℂ) * ((2 / τ : ℝ) : ℂ) = 1 := by
    push_cast; field_simp [hτc]
  rw [← mul_assoc, hprod, one_mul]
  field_simp [hw1]; ring

/-- `mobiusTheta (1 / 2) τ` maps `{z : ℂ | z.re < 0}` surjectively onto `Metric.ball 0 1`
when `τ > 0`. -/
theorem mobiusTheta_half_surjOn_unitDisk {τ : ℝ} (hτ : 0 < τ) :
    Set.SurjOn (mobiusTheta (1 / 2) τ) {z : ℂ | z.re < 0} (Metric.ball 0 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_ne : w ≠ -1 := fun heq ↦ by rw [heq, norm_neg, norm_one] at hw; exact lt_irrefl 1 hw
  have hw1 : w + 1 ≠ 0 := fun h ↦ hw_ne (eq_neg_of_add_eq_zero_left h)
  refine ⟨((2 / τ : ℝ) : ℂ) * ((w - 1) / (w + 1)), ?_, mobiusTheta_half_inv hτ.ne' hw_ne⟩
  change (((2 / τ : ℝ) : ℂ) * ((w - 1) / (w + 1))).re < 0
  rw [Complex.re_ofReal_mul]
  have hquot_re : ((w - 1) / (w + 1)).re < 0 := by
    have hnorm : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    rw [Complex.div_re, ← add_div]
    refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr hw1)
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, sub_zero, add_zero]
    rw [Complex.normSq_apply] at hnorm; nlinarith
  exact mul_neg_of_pos_of_neg (by positivity) hquot_re

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Operator Möbius transformation
$M_{\theta,\tau}(A) = (I - \theta \tau A)^{-1} (I + (1 - \theta) \tau A)$. -/
def mobiusThetaOp (θ τ : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (1 - ((θ * τ : ℝ) : ℂ) • A) * (1 + (((1 - θ) * τ : ℝ) : ℂ) • A)

/-- Definitional expansion of `mobiusThetaOp`. -/
theorem mobiusThetaOp_def (θ τ : ℝ) (A : H →L[ℂ] H) :
    mobiusThetaOp θ τ A =
      Ring.inverse (1 - ((θ * τ : ℝ) : ℂ) • A) * (1 + (((1 - θ) * τ : ℝ) : ℂ) • A) := by
  rw [mobiusThetaOp]

/-- The factors `I - θ τ A` and `I + (1 - θ) τ A` commute. -/
theorem commute_one_sub_smul (θ τ : ℝ) (A : H →L[ℂ] H) :
    Commute (1 - ((θ * τ : ℝ) : ℂ) • A) (1 + (((1 - θ) * τ : ℝ) : ℂ) • A) :=
  (Commute.one_right _).add_right
    ((Commute.one_left _).sub_left (((Commute.refl A).smul_left _).smul_right _))

/-- Left cancellation for `mobiusThetaOp` when `I - θ τ A` is invertible. -/
theorem one_sub_smul_mul_mobiusThetaOp {θ τ : ℝ} {A : H →L[ℂ] H}
    (h : IsUnit (1 - ((θ * τ : ℝ) : ℂ) • A)) :
    (1 - ((θ * τ : ℝ) : ℂ) • A) * mobiusThetaOp θ τ A =
      1 + (((1 - θ) * τ : ℝ) : ℂ) • A := by
  rw [mobiusThetaOp_def, ← mul_assoc, Ring.mul_inverse_cancel _ h, one_mul]

/-- The discrete $\theta$-method iteration operator
$D = M_{\theta,\tau}(-B) = (I + \theta \tau B)^{-1} (I - (1 - \theta)\tau B)$. -/
def thetaMethodOp (θ τ : ℝ) (B : H →L[ℂ] H) : H →L[ℂ] H := mobiusThetaOp θ τ (-B)

/-- Definitional expansion of `thetaMethodOp`. -/
theorem thetaMethodOp_def (θ τ : ℝ) (B : H →L[ℂ] H) :
    thetaMethodOp θ τ B = mobiusThetaOp θ τ (-B) := by rw [thetaMethodOp]

/-- Explicit formula `D = (I + θ τ B)⁻¹ * (I - (1 - θ) τ B)` for `thetaMethodOp`. -/
theorem thetaMethodOp_eq (θ τ : ℝ) (B : H →L[ℂ] H) :
    thetaMethodOp θ τ B =
      Ring.inverse (1 + ((θ * τ : ℝ) : ℂ) • B) * (1 - (((1 - θ) * τ : ℝ) : ℂ) • B) := by
  rw [thetaMethodOp_def, mobiusThetaOp_def, smul_neg, sub_neg_eq_add, smul_neg, ← sub_eq_add_neg]

/-- For `θ > 0` and `τ > 0`, `I - θ τ A` is invertible if and only if
`1 / (θ τ) ∉ spectrum ℂ A`. -/
theorem isUnit_one_sub_theta_smul_iff {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (A : H →L[ℂ] H) :
    IsUnit (1 - ((θ * τ : ℝ) : ℂ) • A) ↔ ((1 / (θ * τ) : ℝ) : ℂ) ∉ spectrum ℂ A := by
  rw [_root_.spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  set r : ℝ := θ * τ
  have hr : r ≠ 0 := (mul_pos hθ hτ).ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : 1 - (r : ℂ) • A = (r : ℂ) • (((1 / r : ℝ) : ℂ) • (1 : H →L[ℂ] H) - A) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hr, Complex.ofReal_one,
      one_smul]
  rw [heq, show (r : ℂ) • (((1 / r : ℝ) : ℂ) • (1 : H →L[ℂ] H) - A) =
      algebraMap ℂ (H →L[ℂ] H) (r : ℂ) * (((1 / r : ℝ) : ℂ) • 1 - A) by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]]
  have hinv : ((1 / r : ℝ) : ℂ) * (r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div_mul_cancel hr, Complex.ofReal_one]
  constructor
  · intro h
    have hu := ((Ne.isUnit (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hr))).map
      (algebraMap ℂ (H →L[ℂ] H))).mul h
    simpa only [← mul_assoc, ← map_mul, hinv, map_one, one_mul] using hu
  · exact ((Ne.isUnit hrc).map (algebraMap ℂ (H →L[ℂ] H))).mul

/-- For `θ > 0` and `τ > 0`, `I + θ τ B` is invertible if and only if
`1 / (θ τ) ∉ spectrum ℂ (-B)` (equivalently `-(1 / (θ τ)) ∉ spectrum ℂ B`). -/
theorem isUnit_one_add_theta_smul_iff {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (B : H →L[ℂ] H) :
    IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B) ↔ ((1 / (θ * τ) : ℝ) : ℂ) ∉ spectrum ℂ (-B) := by
  have heq : 1 + ((θ * τ : ℝ) : ℂ) • B = 1 - ((θ * τ : ℝ) : ℂ) • (-B) := by
    rw [smul_neg, sub_neg_eq_add]
  rw [heq]
  exact isUnit_one_sub_theta_smul_iff hθ hτ (-B)

/-- For `θ > 0` and `τ > 0`, `I + θ τ B` is invertible if and only if
`-(1 / (θ τ)) ∉ spectrum ℂ B`. -/
theorem isUnit_one_add_theta_smul_iff_neg {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (B : H →L[ℂ] H) :
    IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B) ↔ ((-(1 / (θ * τ)) : ℝ) : ℂ) ∉ spectrum ℂ B := by
  rw [isUnit_one_add_theta_smul_iff hθ hτ B, _root_.spectrum.notMem_iff,
    _root_.spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  have heq :
      ((1 / (θ * τ) : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (-B) =
        -(((-(1 / (θ * τ)) : ℝ) : ℂ) • (1 : H →L[ℂ] H) - B) := by
    rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add, neg_sub, sub_neg_eq_add, add_comm]
  rw [heq]
  exact ⟨fun h ↦ by have h' := h.neg; rwa [neg_neg] at h', fun h ↦ h.neg⟩

/-- At `θ = 0`, `I + (0 * τ) • B` is always invertible. -/
theorem isUnit_one_add_theta_smul_zero (τ : ℝ) (B : H →L[ℂ] H) :
    IsUnit (1 + ((0 * τ : ℝ) : ℂ) • B) := by simp

/-- At `θ = 0`, `I - (0 * τ) • A` is always invertible. -/
theorem isUnit_one_sub_theta_smul_zero (τ : ℝ) (A : H →L[ℂ] H) :
    IsUnit (1 - ((0 * τ : ℝ) : ℂ) • A) := by simp

/-- When `-B` is semi-dissipative (`0 ≤ B.hermitianPart`), `I + θ τ B` is invertible for every
`θ ≥ 0` and `τ > 0`. -/
theorem isUnit_one_add_theta_smul_of_hermitianPart_nonneg [CompleteSpace H] {θ τ : ℝ}
    (hθ : 0 ≤ θ) (hτ : 0 < τ) {B : H →L[ℂ] H} (hB : 0 ≤ B.hermitianPart) :
    IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B) := by
  have hre := (ContinuousLinearMap.hermitianPart_nonneg_iff B).mp hB
  refine ContinuousLinearMap.isUnit_of_coercive _ zero_lt_one fun x ↦ ?_
  rw [one_mul, add_apply, one_apply_eq_self, smul_apply, inner_add_left,
    inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.add_re,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith [mul_nonneg (mul_nonneg hθ hτ.le) (hre x)]

/-- When `B` is hypocoercive, `I + θ τ B` is invertible for every `θ ≥ 0` and `τ > 0`
(since `spectrum ℂ (-B)` lies in the open left half-plane). -/
theorem isUnit_one_add_theta_smul_of_isHypocoercive [CompleteSpace H] {θ τ : ℝ}
    (hθ : 0 ≤ θ) (hτ : 0 < τ) {B : H →L[ℂ] H} (hB : B.IsHypocoercive) :
    IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B) := by
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · exact isUnit_one_add_theta_smul_zero τ B
  · rw [isUnit_one_add_theta_smul_iff hθ_pos hτ B]
    intro hmem
    have hre :=
      (ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane B).mp hB _ hmem
    rw [Complex.ofReal_re] at hre
    linarith [div_pos zero_lt_one (mul_pos hθ_pos hτ)]

/-- Equivalence between the one-step $\theta$-method recurrence and `y = thetaMethodOp θ τ B x`
whenever `I + θ τ B` is invertible and `τ ≠ 0`. -/
theorem thetaMethod_recurrence_iff {θ τ : ℝ} (hτ : τ ≠ 0) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B)) (x y : H) :
    ((τ⁻¹ : ℝ) : ℂ) • (y - x) = -B (((θ : ℝ) : ℂ) • y + ((1 - θ : ℝ) : ℂ) • x) ↔
      y = thetaMethodOp θ τ B x := by
  have hτc : ((τ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hτ)
  have hstep :
      ((τ⁻¹ : ℝ) : ℂ) • (y - x) = -B (((θ : ℝ) : ℂ) • y + ((1 - θ : ℝ) : ℂ) • x) ↔
        (1 + ((θ * τ : ℝ) : ℂ) • B) y = (1 - (((1 - θ) * τ : ℝ) : ℂ) • B) x := by
    have hid :
        ((τ⁻¹ : ℝ) : ℂ) •
            ((1 + ((θ * τ : ℝ) : ℂ) • B) y - (1 - (((1 - θ) * τ : ℝ) : ℂ) • B) x) =
          ((τ⁻¹ : ℝ) : ℂ) • (y - x) + B (((θ : ℝ) : ℂ) • y + ((1 - θ : ℝ) : ℂ) • x) := by
      simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add,
        map_smul, smul_sub, smul_add, smul_smul]
      rw [show ((τ⁻¹ : ℝ) : ℂ) * ((θ * τ : ℝ) : ℂ) = ((θ : ℝ) : ℂ) by push_cast; field_simp [hτ],
        show ((τ⁻¹ : ℝ) : ℂ) * (((1 - θ) * τ : ℝ) : ℂ) = ((1 - θ : ℝ) : ℂ) by
          push_cast; field_simp [hτ]]
      abel
    rw [eq_neg_iff_add_eq_zero, ← hid, smul_eq_zero, or_iff_right hτc, sub_eq_zero]
  rw [hstep, thetaMethodOp_eq]
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, Ring.inverse_unit]
  constructor
  · intro h
    calc y = ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) y := by simp
      _ = (↑u⁻¹ : H →L[ℂ] H) ((1 - (((1 - θ) * τ : ℝ) : ℂ) • B) x) := by rw [← h]; rfl
  · intro h
    rw [h]
    calc (u : H →L[ℂ] H) (((↑u⁻¹ : H →L[ℂ] H) * (1 - (((1 - θ) * τ : ℝ) : ℂ) • B)) x)
        = (((u : H →L[ℂ] H) * (↑u⁻¹ : H →L[ℂ] H)) * (1 - (((1 - θ) * τ : ℝ) : ℂ) • B)) x := by
            simp only [mul_apply_eq_comp]
      _ = (1 - (((1 - θ) * τ : ℝ) : ℂ) • B) x := by simp

end ThetaMethod

/-! ### Standing-hypothesis non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness: the standing hypotheses `0 ≤ B.hermitianPart`, `LinearMap.ker B = ⊥`,
`B.IsHypocoercive`, and `IsUnit (1 + θ τ B)` are jointly inhabited on `ℂ` for every `θ ≥ 0` and
`τ > 0` by `B = 1`. -/
theorem standing_hypotheses_inhabited {θ τ : ℝ} (hθ : 0 ≤ θ) (hτ : 0 < τ) :
    ∃ B : ℂ →L[ℂ] ℂ,
      0 ≤ B.hermitianPart ∧ LinearMap.ker B.toLinearMap = ⊥ ∧ B.IsHypocoercive ∧
        IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B) := by
  refine ⟨1, ContinuousLinearMap.hasHCIndex_one_id.hermitianPart_nonneg,
    LinearMap.ker_id, ?_,
    isUnit_one_add_theta_smul_of_hermitianPart_nonneg hθ hτ
      ContinuousLinearMap.hasHCIndex_one_id.hermitianPart_nonneg⟩
  rw [ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane]
  intro z hz
  rw [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at hz
  have hzero : z + 1 = 0 := by
    by_contra hne
    apply hz
    rw [show z • (1 : ℂ →L[ℂ] ℂ) + 1 = algebraMap ℂ (ℂ →L[ℂ] ℂ) (z + 1) by
      rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]]
    exact (Ne.isUnit hne).map (algebraMap ℂ (ℂ →L[ℂ] ℂ))
  rw [eq_neg_of_add_eq_zero_left hzero]
  norm_num

end Witnesses

end Papers.arxiv_2605_30197

end

end

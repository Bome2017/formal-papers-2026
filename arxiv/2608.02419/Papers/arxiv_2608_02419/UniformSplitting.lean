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

public import Papers.arxiv_2608_02419.LinearStability
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Set.Card

/-!
# Uniform Extrapolation Stability Splitting: Root Classification

Formalization of the first half of the uniform-ratio stability gap analysis in `GPI_Scheme.tex`:
real macroscopic amplification factor, boundary equations `LR1` and
`LR2`, interior critical point and derivative structure across the four real intervals, and
Case I--IV real root counts (at most four distinct real boundary roots).

## Main declarations

  - `uniformMacroAmp`, `constRhoMacroAmplification_uniform`, `uniformRealStabilityRegion`,
    `uniformLR1`, `uniformLR2`, `abs_uniformMacroAmp_eq_one_iff`: uniform amplification factor and
    boundary equations.
  - `uniformRootStar`, `uniformCritRho`, `hasDerivAt_uniformMacroAmp`,
    `uniformCritRho_unique_interior`, `uniformSignedAmp`: critical point, derivative structure,
    and signed interior amplitude.
  - `uniformRootCounts_even_even`, `uniformRootCounts_even_odd`,
    `uniformRootCounts_odd_even`, `uniformRootCounts_odd_odd`,
    `abs_uniformMacroAmp_eq_one_root_bound`: Case I--IV root classification and `≤ 4` bound.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Stability_Uniform_Amplification_Factor}`--
    `\label{eqn:Stability_Uniform_Root_Finding_Equations_LR2}`,
    `\label{fig:Schematic_Stability_Chart_Roots}`.

## Formalization Notes

None in the Case I--IV total root-count bounds below; see `UniformThreshold.lean` for Case I
positive-root counterexamples and the sharp classification across `(0, ∞)`.
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

/-! ### Uniform Amplification Factor and Boundary Equations -/

section UniformAmplification

/-- Uniform-ratio real macroscopic amplification factor `((R + 1) * ρ - R) ^ l * ρ ^ M`. -/
def uniformMacroAmp (l M : ℕ) (R ρ : ℝ) : ℝ := ((R + 1) * ρ - R) ^ l * ρ ^ M
lemma uniformMacroAmp_def (l M : ℕ) (R ρ : ℝ) :
    uniformMacroAmp l M R ρ = ((R + 1) * ρ - R) ^ l * ρ ^ M := rfl
@[simp, grind =] lemma uniformMacroAmp_apply (l M : ℕ) (R ρ : ℝ) :
    uniformMacroAmp l M R ρ = ((R + 1) * ρ - R) ^ l * ρ ^ M := rfl

@[grind =] lemma uniformMacroAmp_one (l M : ℕ) (R : ℝ) :
    uniformMacroAmp l M R 1 = 1 := by simp

/-- At `ρ = 0` with `1 ≤ M`, `uniformMacroAmp l M R 0 = 0`. -/
lemma uniformMacroAmp_zero_of_pos (l : ℕ) {M : ℕ} (hM : 1 ≤ M) (R : ℝ) :
    uniformMacroAmp l M R 0 = 0 := by
  simp [uniformMacroAmp_apply, zero_pow (Nat.pos_iff_ne_zero.mp hM)]

/-- At `ρ = R / (R + 1)` with `1 ≤ l` and `R ≠ -1`, `uniformMacroAmp l M R (R / (R + 1)) = 0`. -/
lemma uniformMacroAmp_star_of_pos {l : ℕ} (hl : 1 ≤ l) (M : ℕ) {R : ℝ} (hR : R ≠ -1) :
    uniformMacroAmp l M R (R / (R + 1)) = 0 := by
  have hR1 : R + 1 ≠ 0 := fun h ↦ hR (eq_neg_of_add_eq_zero_left h)
  rw [uniformMacroAmp_apply, mul_div_cancel₀ _ hR1, sub_self,
    zero_pow (Nat.pos_iff_ne_zero.mp hl), zero_mul]

/-- Specialization of `constRhoMacroAmplification` to a uniform ratio `R` and real `ρ`. -/
theorem constRhoMacroAmplification_uniform (l : ℕ) (M_vec : Fin l → ℕ) (M : ℕ)
    (hM : ∑ m : Fin l, M_vec m = M) (R ρ : ℝ) :
    constRhoMacroAmplification l M_vec (fun _ ↦ R) (ρ : ℂ) = (uniformMacroAmp l M R ρ : ℂ) := by
  simp [constRhoMacroAmplification_apply, hM, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Real stability region `{ρ : ℝ | |uniformMacroAmp l M R ρ| ≤ 1}` in the `ρ`-line. -/
def uniformRealStabilityRegion (l M : ℕ) (R : ℝ) : Set ℝ :=
  {ρ : ℝ | |uniformMacroAmp l M R ρ| ≤ 1}
lemma uniformRealStabilityRegion_def (l M : ℕ) (R : ℝ) :
    uniformRealStabilityRegion l M R = {ρ : ℝ | |uniformMacroAmp l M R ρ| ≤ 1} := rfl
@[simp, grind =] lemma mem_uniformRealStabilityRegion_iff {l M : ℕ} {R ρ : ℝ} :
    ρ ∈ uniformRealStabilityRegion l M R ↔ |uniformMacroAmp l M R ρ| ≤ 1 := Iff.rfl

/-- Compatibility of `uniformRealStabilityRegion` with `gpiStabilityRegion` on `ℝ ⊆ ℂ`. -/
theorem mem_uniformRealStabilityRegion_iff_ofReal_mem_gpiStabilityRegion {l : ℕ}
    {M_vec : Fin l → ℕ} {M : ℕ} (hM : ∑ m : Fin l, M_vec m = M) (R ρ : ℝ) :
    ρ ∈ uniformRealStabilityRegion l M R ↔
      (ρ : ℂ) ∈ gpiStabilityRegion l M_vec (fun _ ↦ R) := by
  rw [mem_uniformRealStabilityRegion_iff, mem_gpiStabilityRegion_iff,
    constRhoMacroAmplification_uniform l M_vec M hM R ρ, Complex.norm_real, Real.norm_eq_abs]

/-- First boundary equation (`LR1`): `uniformMacroAmp l M R ρ = (-1 : ℝ) ^ l`. -/
def uniformLR1 (l M : ℕ) (R ρ : ℝ) : Prop := uniformMacroAmp l M R ρ = (-1 : ℝ) ^ l
lemma uniformLR1_def (l M : ℕ) (R ρ : ℝ) :
    uniformLR1 l M R ρ = (uniformMacroAmp l M R ρ = (-1 : ℝ) ^ l) := rfl
@[simp, grind =] lemma uniformLR1_iff {l M : ℕ} {R ρ : ℝ} :
    uniformLR1 l M R ρ ↔ uniformMacroAmp l M R ρ = (-1 : ℝ) ^ l := Iff.rfl

/-- Second boundary equation (`LR2`): `uniformMacroAmp l M R ρ = (-1 : ℝ) ^ (l + 1)`. -/
def uniformLR2 (l M : ℕ) (R ρ : ℝ) : Prop := uniformMacroAmp l M R ρ = (-1 : ℝ) ^ (l + 1)
lemma uniformLR2_def (l M : ℕ) (R ρ : ℝ) :
    uniformLR2 l M R ρ = (uniformMacroAmp l M R ρ = (-1 : ℝ) ^ (l + 1)) := rfl
@[simp, grind =] lemma uniformLR2_iff {l M : ℕ} {R ρ : ℝ} :
    uniformLR2 l M R ρ ↔ uniformMacroAmp l M R ρ = (-1 : ℝ) ^ (l + 1) := Iff.rfl

private lemma mul_pow_eq_sign_iff {a b s : ℝ} (hb : b ≠ 0) (hs : s * s = 1) :
    a * b = s ↔ 1 / b = s * a := by
  constructor
  · intro h
    rw [div_eq_iff hb]
    calc (1 : ℝ) = s * s := hs.symm
      _ = s * (a * b) := by rw [h]
      _ = s * a * b := by ring
  · intro h
    have h1 : (1 : ℝ) = s * a * b := (div_eq_iff hb).mp h
    calc a * b = s * s * (a * b) := by rw [hs, one_mul]
      _ = s * (s * a * b) := by ring
      _ = s := by rw [← h1, mul_one]

/-- For `ρ ≠ 0`, `uniformLR1` is equivalent to `1 / ρ ^ M = (-1) ^ l * ((R + 1) * ρ - R) ^ l`. -/
theorem uniformLR1_iff_inv_pow {l M : ℕ} {R ρ : ℝ} (hρ : ρ ≠ 0) :
    uniformLR1 l M R ρ ↔ 1 / ρ ^ M = (-1 : ℝ) ^ l * ((R + 1) * ρ - R) ^ l :=
  mul_pow_eq_sign_iff (pow_ne_zero M hρ) (by rw [← mul_pow]; norm_num)

/-- For `ρ ≠ 0`, `uniformLR2` is equivalent to `1 / ρ ^ M = (-1) ^ (l + 1) * ((R + 1) * ρ - R) ^ l`.
-/
theorem uniformLR2_iff_inv_pow {l M : ℕ} {R ρ : ℝ} (hρ : ρ ≠ 0) :
    uniformLR2 l M R ρ ↔ 1 / ρ ^ M = (-1 : ℝ) ^ (l + 1) * ((R + 1) * ρ - R) ^ l :=
  mul_pow_eq_sign_iff (pow_ne_zero M hρ) (by rw [← mul_pow]; norm_num)

/-- Real boundary characterization `|uniformMacroAmp l M R ρ| = 1 ↔ LR1 ∨ LR2`. -/
theorem abs_uniformMacroAmp_eq_one_iff (l M : ℕ) (R ρ : ℝ) :
    |uniformMacroAmp l M R ρ| = 1 ↔ uniformLR1 l M R ρ ∨ uniformLR2 l M R ρ := by
  rw [abs_eq (by positivity : (0 : ℝ) ≤ 1), uniformLR1_iff, uniformLR2_iff]
  rcases Nat.even_or_odd l with he | ho
  · have h1 : (-1 : ℝ) ^ l = 1 := he.neg_one_pow
    have h2 : (-1 : ℝ) ^ (l + 1) = -1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]
  · have h1 : (-1 : ℝ) ^ l = -1 := ho.neg_one_pow
    have h2 : (-1 : ℝ) ^ (l + 1) = 1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2, or_comm]

end UniformAmplification

/-! ### Critical Point, Derivative, and Region Monotonicity -/

section CriticalPointAndDerivative

/-- Polynomial root `R / (R + 1)` of `(R + 1) * ρ - R`. -/
noncomputable def uniformRootStar (R : ℝ) : ℝ := R / (R + 1)
lemma uniformRootStar_def (R : ℝ) : uniformRootStar R = R / (R + 1) := rfl
@[simp, grind =] lemma uniformRootStar_apply (R : ℝ) : uniformRootStar R = R / (R + 1) := rfl

/-- For `0 < R`, `uniformRootStar R ∈ (0, 1)`. -/
lemma uniformRootStar_mem_Ioo {R : ℝ} (hR : 0 < R) : uniformRootStar R ∈ Set.Ioo 0 1 :=
  ⟨div_pos hR (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Interior critical point `ρ_c = (M / (M + l)) * (R / (R + 1))`. -/
noncomputable def uniformCritRho (l M : ℕ) (R : ℝ) : ℝ :=
  (M : ℝ) / ((M : ℝ) + l) * (R / (R + 1))
lemma uniformCritRho_def (l M : ℕ) (R : ℝ) :
    uniformCritRho l M R = (M : ℝ) / ((M : ℝ) + l) * (R / (R + 1)) := rfl
@[simp, grind =] lemma uniformCritRho_apply (l M : ℕ) (R : ℝ) :
    uniformCritRho l M R = (M : ℝ) / ((M : ℝ) + l) * (R / (R + 1)) := rfl

/-- For `1 ≤ l`, `1 ≤ M`, `0 < R`, `uniformCritRho l M R ∈ (0, R / (R + 1))`. -/
lemma uniformCritRho_mem_Ioo {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    uniformCritRho l M R ∈ Set.Ioo 0 (uniformRootStar R) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstar : 0 < uniformRootStar R := (uniformRootStar_mem_Ioo hR).1
  rw [Set.mem_Ioo, uniformCritRho_apply, ← uniformRootStar_apply]
  exact ⟨mul_pos (div_pos hM_pos (by linarith)) hstar,
    mul_lt_of_lt_one_left hstar ((div_lt_one (by linarith)).mpr (by linarith))⟩

/-- Exact derivative formula for `uniformMacroAmp l M R` when `1 ≤ l` and `1 ≤ M`. -/
theorem hasDerivAt_uniformMacroAmp {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) (R ρ : ℝ) :
    HasDerivAt (uniformMacroAmp l M R)
      (((R + 1) * ρ - R) ^ (l - 1) * ρ ^ (M - 1) *
        (((M : ℝ) + l) * (R + 1) * ρ - M * R)) ρ := by
  have hu : HasDerivAt (fun x : ℝ ↦ (R + 1) * x - R) (R + 1) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul (R + 1)).sub_const R
  have hv : HasDerivAt (fun x : ℝ ↦ x ^ M) (↑M * ρ ^ (M - 1)) ρ := hasDerivAt_pow M ρ
  refine ((hu.pow l).mul hv).congr_deriv ?_
  have hp1 : ((R + 1) * ρ - R) ^ l = ((R + 1) * ρ - R) ^ (l - 1) * ((R + 1) * ρ - R) := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  have hp2 : ρ ^ M = ρ ^ (M - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hM]
  dsimp only [Pi.pow_apply]; rw [hp1, hp2]; ring

/-- Factored `deriv` formula for `uniformMacroAmp` using `uniformCritRho` when `R ≠ -1`. -/
theorem deriv_uniformMacroAmp_eq {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : R ≠ -1)
    (ρ : ℝ) :
    deriv (uniformMacroAmp l M R) ρ =
      ((M : ℝ) + l) * (R + 1) * ((R + 1) * ρ - R) ^ (l - 1) * ρ ^ (M - 1) *
        (ρ - uniformCritRho l M R) := by
  rw [(hasDerivAt_uniformMacroAmp hl hM R ρ).deriv, uniformCritRho_apply]
  have hMl : (M : ℝ) + l ≠ 0 := by positivity
  have hR1 : R + 1 ≠ 0 := fun h ↦ hR (eq_neg_of_add_eq_zero_left h)
  field_simp [hMl, hR1]

/-- `uniformCritRho l M R` is a critical point of `uniformMacroAmp l M R`. -/
theorem deriv_uniformMacroAmp_critRho {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : R ≠ -1) :
    deriv (uniformMacroAmp l M R) (uniformCritRho l M R) = 0 := by
  rw [deriv_uniformMacroAmp_eq hl hM hR, sub_self, mul_zero]

/-- `uniformCritRho l M R` is the unique critical point of `uniformMacroAmp` in
`(0, R / (R + 1))`. -/
theorem uniformCritRho_unique_interior {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 (uniformRootStar R))
    (hderiv : deriv (uniformMacroAmp l M R) ρ = 0) :
    ρ = uniformCritRho l M R := by
  rw [deriv_uniformMacroAmp_eq hl hM (by linarith)] at hderiv
  have hMl : (M : ℝ) + l ≠ 0 := by positivity
  have hR1 : R + 1 ≠ 0 := by linarith
  have hlin : (R + 1) * ρ - R ≠ 0 := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ.2; linarith
  have hpref : ((M : ℝ) + l) * (R + 1) * ((R + 1) * ρ - R) ^ (l - 1) * ρ ^ (M - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hMl hR1) (pow_ne_zero _ hlin)) (pow_ne_zero _ hρ.1.ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hderiv).resolve_left hpref)

/-- Non-vanishing of the derivative on `(-∞, 0)`. -/
lemma deriv_uniformMacroAmp_ne_zero_neg {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) {ρ : ℝ} (hρ : ρ < 0) :
    deriv (uniformMacroAmp l M R) ρ ≠ 0 := by
  rw [deriv_uniformMacroAmp_eq hl hM (by linarith)]
  have hMl : (M : ℝ) + l ≠ 0 := by positivity
  have hc := (uniformCritRho_mem_Ioo hl hM hR).1
  have hlin : (R + 1) * ρ - R < 0 := by nlinarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hMl (by linarith))
    (pow_ne_zero _ hlin.ne)) (pow_ne_zero _ hρ.ne)) (by linarith)

/-- Strict positivity of the derivative on `(R / (R + 1), ∞)`. -/
lemma deriv_uniformMacroAmp_pos_right {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) {ρ : ℝ} (hρ : uniformRootStar R < ρ) :
    0 < deriv (uniformMacroAmp l M R) ρ := by
  rw [deriv_uniformMacroAmp_eq hl hM (by linarith)]
  have hMl : (0 : ℝ) < (M : ℝ) + l := by exact_mod_cast Nat.add_pos_left hM l
  have hc := (uniformCritRho_mem_Ioo hl hM hR).2
  have hρ_pos : 0 < ρ := (uniformRootStar_mem_Ioo hR).1.trans hρ
  have hlin : 0 < (R + 1) * ρ - R := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ; linarith
  have hc_lt : 0 < ρ - uniformCritRho l M R := by linarith
  positivity

/-- Signed macroscopic amplitude `(R - (R + 1) * ρ) ^ l * ρ ^ M`, nonnegative on `[0, R/(R+1)]`. -/
noncomputable def uniformSignedAmp (l M : ℕ) (R ρ : ℝ) : ℝ :=
  (R - (R + 1) * ρ) ^ l * ρ ^ M
lemma uniformSignedAmp_def (l M : ℕ) (R ρ : ℝ) :
    uniformSignedAmp l M R ρ = (R - (R + 1) * ρ) ^ l * ρ ^ M := rfl

lemma uniformSignedAmp_eq (l M : ℕ) (R ρ : ℝ) :
    uniformSignedAmp l M R ρ = (-1 : ℝ) ^ l * uniformMacroAmp l M R ρ := by
  rw [uniformSignedAmp, uniformMacroAmp_apply, ← mul_assoc, ← mul_pow]; congr 2; ring

lemma abs_uniformMacroAmp_eq_signed_on_Icc {l M : ℕ} {R ρ : ℝ}
    (hR : 0 < R) (hρ : ρ ∈ Set.Icc 0 (uniformRootStar R)) :
    |uniformMacroAmp l M R ρ| = uniformSignedAmp l M R ρ := by
  have hlin : 0 ≤ R - (R + 1) * ρ := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ.2; linarith
  have hnonneg : 0 ≤ uniformSignedAmp l M R ρ := mul_nonneg (pow_nonneg hlin l) (pow_nonneg hρ.1 M)
  rw [← abs_of_nonneg hnonneg, uniformSignedAmp_eq, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

private lemma hasDerivAt_uniformSignedAmp {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) (ρ : ℝ) :
    HasDerivAt (uniformSignedAmp l M R)
      (((M : ℝ) + l) * (R + 1) * (R - (R + 1) * ρ) ^ (l - 1) * ρ ^ (M - 1) *
        (uniformCritRho l M R - ρ)) ρ := by
  rw [show uniformSignedAmp l M R = fun x ↦ (-1 : ℝ) ^ l * uniformMacroAmp l M R x from
    funext (uniformSignedAmp_eq l M R)]
  refine ((hasDerivAt_uniformMacroAmp hl hM R ρ).const_mul ((-1 : ℝ) ^ l)).congr_deriv ?_
  have hMl : (M : ℝ) + l ≠ 0 := by positivity
  have hR1 : R + 1 ≠ 0 := by linarith
  have hneg : (-1 : ℝ) ^ l * ((R + 1) * ρ - R) ^ (l - 1) = -(R - (R + 1) * ρ) ^ (l - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl) with ⟨k, rfl⟩
    calc (-1 : ℝ) ^ k.succ * ((R + 1) * ρ - R) ^ (k.succ - 1)
        = (-1 : ℝ) * ((-1 : ℝ) * ((R + 1) * ρ - R)) ^ k := by
          rw [Nat.succ_sub_one, pow_succ, mul_pow]; ring
      _ = -(R - (R + 1) * ρ) ^ (k.succ - 1) := by
          rw [Nat.succ_sub_one, show (-1 : ℝ) * ((R + 1) * ρ - R) = R - (R + 1) * ρ by ring]
          ring
  rw [uniformCritRho_apply]
  calc (-1 : ℝ) ^ l *
        (((R + 1) * ρ - R) ^ (l - 1) * ρ ^ (M - 1) * (((M : ℝ) + l) * (R + 1) * ρ - M * R))
      = ((-1 : ℝ) ^ l * ((R + 1) * ρ - R) ^ (l - 1)) * ρ ^ (M - 1) *
          (((M : ℝ) + l) * (R + 1) * ρ - M * R) := by ring
    _ = ((M : ℝ) + l) * (R + 1) * (R - (R + 1) * ρ) ^ (l - 1) * ρ ^ (M - 1) *
          (M / (M + l) * (R / (R + 1)) - ρ) := by rw [hneg]; field_simp [hMl, hR1]; ring

lemma strictMonoOn_uniformSignedAmp_left {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M)
    {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (uniformSignedAmp l M R) (Set.Icc 0 (uniformCritRho l M R)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold uniformSignedAmp; fun_prop) ?_
  intro ρ hρ; rw [interior_Icc] at hρ; rw [(hasDerivAt_uniformSignedAmp hl hM hR ρ).deriv]
  have hMl : (0 : ℝ) < (M : ℝ) + l := by exact_mod_cast Nat.add_pos_left hM l
  have hlin : 0 < R - (R + 1) * ρ := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp
      (hρ.2.trans (uniformCritRho_mem_Ioo hl hM hR).2); linarith
  have hρ_pos : 0 < ρ := hρ.1
  have hdiff : 0 < uniformCritRho l M R - ρ := sub_pos.mpr hρ.2
  positivity

lemma strictAntiOn_uniformSignedAmp_right {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M)
    {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (uniformSignedAmp l M R)
      (Set.Icc (uniformCritRho l M R) (uniformRootStar R)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold uniformSignedAmp; fun_prop) ?_
  intro ρ hρ; rw [interior_Icc] at hρ; rw [(hasDerivAt_uniformSignedAmp hl hM hR ρ).deriv]
  have hMl : (0 : ℝ) < (M : ℝ) + l := by exact_mod_cast Nat.add_pos_left hM l
  have hlin : 0 < R - (R + 1) * ρ := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ.2; linarith
  have hρ_pos : 0 < ρ := (uniformCritRho_mem_Ioo hl hM hR).1.trans hρ.1
  have hpref : 0 < ((M : ℝ) + l) * (R + 1) * (R - (R + 1) * ρ) ^ (l - 1) * ρ ^ (M - 1) := by
    positivity
  exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr hρ.1)

/-- On `(-∞, 0]`, `|uniformMacroAmp l M R ·|` is strictly decreasing. -/
theorem strictAntiOn_abs_uniformMacroAmp_Iic {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) :
    StrictAntiOn (fun ρ ↦ |uniformMacroAmp l M R ρ|) (Set.Iic 0) := by
  have heq : ∀ ρ ≤ 0, |uniformMacroAmp l M R ρ| = (R - (R + 1) * ρ) ^ l * (-ρ) ^ M := fun ρ hρ ↦ by
    rw [uniformMacroAmp_apply, abs_mul, abs_pow, abs_pow,
      show (R + 1) * ρ - R = -(R - (R + 1) * ρ) by ring, abs_neg,
      abs_of_pos (by nlinarith), abs_of_nonpos hρ]
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt; dsimp only
  rw [Set.mem_Iic] at hρ₁ hρ₂
  rw [heq ρ₁ hρ₁, heq ρ₂ hρ₂]
  exact mul_lt_mul'
    (pow_lt_pow_left₀ (by nlinarith) (by nlinarith) (Nat.pos_iff_ne_zero.mp hl)).le
    (pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.pos_iff_ne_zero.mp hM))
    (pow_nonneg (by linarith) M) (pow_pos (by nlinarith) l)

/-- On `[R / (R + 1), ∞)`, `uniformMacroAmp l M R` is nonnegative and strictly increasing. -/
theorem strictMonoOn_uniformMacroAmp_Ici {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) :
    StrictMonoOn (uniformMacroAmp l M R) (Set.Ici (uniformRootStar R)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hlin₁ : 0 ≤ (R + 1) * ρ₁ - R := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ₁; linarith
  have hρ₁_pos : 0 < ρ₁ := (uniformRootStar_mem_Ioo hR).1.trans_le hρ₁
  exact mul_lt_mul'
    (pow_lt_pow_left₀ (by nlinarith) hlin₁ (Nat.pos_iff_ne_zero.mp hl)).le
    (pow_lt_pow_left₀ hlt hρ₁_pos.le (Nat.pos_iff_ne_zero.mp hM))
    (pow_nonneg hρ₁_pos.le M) (pow_pos (by nlinarith) l)

end CriticalPointAndDerivative

/-! ### Case I--IV Real Root Classification -/

section RegionRootClassification

/-- Unique negative real root `ρ_neg ∈ (-1, 0)` of `|uniformMacroAmp l M R ρ| = 1`. -/
theorem existsUnique_neg_abs_uniformMacroAmp_eq_one {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) :
    ∃! ρ : ℝ, ρ < 0 ∧ |uniformMacroAmp l M R ρ| = 1 := by
  have hcont : ContinuousOn (fun ρ ↦ |uniformMacroAmp l M R ρ|) (Set.Icc (-1) 0) :=
    (Continuous.abs (by unfold uniformMacroAmp; fun_prop)).continuousOn
  have h0 : |uniformMacroAmp l M R 0| = 0 := by rw [uniformMacroAmp_zero_of_pos l hM, abs_zero]
  have hm1 : 1 < |uniformMacroAmp l M R (-1)| := by
    rw [uniformMacroAmp_apply, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      show (R + 1) * (-1 : ℝ) - R = -(2 * R + 1) by ring, abs_neg, abs_of_pos (by linarith)]
    exact one_lt_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp hl)
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hcont
    (⟨by linarith, hm1.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
  have hρ₀_lt : ρ₀ < 0 := lt_of_le_of_ne hρ₀_mem.2 fun h ↦ by
    dsimp only at hρ₀_eq; rw [h, h0] at hρ₀_eq; exact zero_ne_one hρ₀_eq
  refine ⟨ρ₀, ⟨hρ₀_lt, hρ₀_eq⟩, fun ρ ⟨hρ_lt, hρ_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_abs_uniformMacroAmp_Iic hl hM hR).injOn hρ_lt.le hρ₀_lt.le
    (hρ_eq.trans hρ₀_eq.symm)

private lemma neg_signed_amp_sign {l M : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : ρ < 0) :
    (Even M → 0 < (-1 : ℝ) ^ l * uniformMacroAmp l M R ρ) ∧
    (Odd M → (-1 : ℝ) ^ l * uniformMacroAmp l M R ρ < 0) := by
  rw [← uniformSignedAmp_eq, uniformSignedAmp]
  have hpow : 0 < (R - (R + 1) * ρ) ^ l := pow_pos (by nlinarith) l
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ho ↦ mul_neg_of_pos_of_neg hpow (ho.pow_neg hρ)⟩
  rw [hk, ← two_mul, pow_mul]
  exact mul_pos hpow (pow_pos (sq_pos_iff.mpr hρ.ne) k)

/-- On `(-∞, 0)`, `LR1` has a unique root iff `Even M`, and `LR2` has a unique root iff `Odd M`.
-/
theorem uniform_neg_roots {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    (Even M → (∃! ρ : ℝ, ρ < 0 ∧ uniformLR1 l M R ρ) ∧
      {ρ : ℝ | ρ < 0 ∧ uniformLR2 l M R ρ} = ∅) ∧
    (Odd M → {ρ : ℝ | ρ < 0 ∧ uniformLR1 l M R ρ} = ∅ ∧
      ∃! ρ : ℝ, ρ < 0 ∧ uniformLR2 l M R ρ) := by
  have hsq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨ρ₀, ⟨hρ₀_lt, hρ₀_abs⟩, huniq⟩ := existsUnique_neg_abs_uniformMacroAmp_eq_one hl hM hR
  constructor
  · intro hev
    have hpos := (neg_signed_amp_sign (l := l) (M := M) hR hρ₀_lt).1 hev
    have hlr1 : uniformLR1 l M R ρ₀ := by
      rcases (abs_uniformMacroAmp_eq_one_iff l M R ρ₀).mp hρ₀_abs with h1 | h2
      · exact h1
      · rw [uniformLR2_iff] at h2
        have : (-1 : ℝ) ^ l * uniformMacroAmp l M R ρ₀ = -1 := by rw [h2, pow_succ]; linarith
        linarith
    refine ⟨⟨ρ₀, ⟨hρ₀_lt, hlr1⟩, fun ρ ⟨hρ_lt, h⟩ ↦
      huniq ρ ⟨hρ_lt, (abs_uniformMacroAmp_eq_one_iff l M R ρ).mpr (Or.inl h)⟩⟩, ?_⟩
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hρ_lt h2
    have hpos' := (neg_signed_amp_sign (l := l) (M := M) hR hρ_lt).1 hev
    rw [uniformLR2_iff] at h2; rw [h2, pow_succ, ← mul_assoc, hsq, one_mul] at hpos'; linarith
  · intro hodd
    have hneg := (neg_signed_amp_sign (l := l) (M := M) hR hρ₀_lt).2 hodd
    have hlr2 : uniformLR2 l M R ρ₀ := by
      rcases (abs_uniformMacroAmp_eq_one_iff l M R ρ₀).mp hρ₀_abs with h1 | h2
      · rw [uniformLR1_iff] at h1; rw [h1, hsq] at hneg; linarith
      · exact h2
    refine ⟨?_, ⟨ρ₀, ⟨hρ₀_lt, hlr2⟩, fun ρ ⟨hρ_lt, h⟩ ↦
      huniq ρ ⟨hρ_lt, (abs_uniformMacroAmp_eq_one_iff l M R ρ).mpr (Or.inr h)⟩⟩⟩
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hρ_lt h1
    have hneg' := (neg_signed_amp_sign (l := l) (M := M) hR hρ_lt).2 hodd
    rw [uniformLR1_iff] at h1; rw [h1, hsq] at hneg'; linarith

/-- On `[0, R / (R + 1)]`, `LR2` has zero real roots. -/
theorem uniformLR2_interior_empty (l M : ℕ) {R : ℝ} (hR : 0 < R) :
    {ρ : ℝ | ρ ∈ Set.Icc 0 (uniformRootStar R) ∧ uniformLR2 l M R ρ} = ∅ := by
  ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hρ hlr2
  have hlin : 0 ≤ R - (R + 1) * ρ := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ.2; linarith
  have hsgn : 0 ≤ (-1 : ℝ) ^ l * uniformMacroAmp l M R ρ := by
    rw [← uniformSignedAmp_eq]; exact mul_nonneg (pow_nonneg hlin l) (pow_nonneg hρ.1 M)
  have hsq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  rw [uniformLR2_iff] at hlr2; rw [hlr2, pow_succ, ← mul_assoc, hsq, one_mul] at hsgn; linarith

/-- On `(0, R / (R + 1))`, `LR1` has `0`, `1`, or `2` roots according to `|f(ρ_c)| < 1`, `= 1`,
or `> 1`. -/
theorem uniformLR1_interior_cases {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    (|uniformMacroAmp l M R (uniformCritRho l M R)| < 1 →
      {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ} = ∅) ∧
    (|uniformMacroAmp l M R (uniformCritRho l M R)| = 1 →
      {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ} =
        {uniformCritRho l M R}) ∧
    (1 < |uniformMacroAmp l M R (uniformCritRho l M R)| →
      ∃ ρa ρb : ℝ, 0 < ρa ∧ ρa < uniformCritRho l M R ∧ uniformCritRho l M R < ρb ∧
        ρb < uniformRootStar R ∧
        {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ} = {ρa, ρb}) := by
  have hc_mem := uniformCritRho_mem_Ioo hl hM hR
  have hc_icc : uniformCritRho l M R ∈ Set.Icc 0 (uniformRootStar R) :=
    Set.Ioo_subset_Icc_self hc_mem
  have hmono := strictMonoOn_uniformSignedAmp_left hl hM hR
  have hanti := strictAntiOn_uniformSignedAmp_right hl hM hR
  have hsq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hlr1_iff : ∀ ρ, uniformLR1 l M R ρ ↔ uniformSignedAmp l M R ρ = 1 := fun ρ ↦ by
    rw [uniformLR1_iff, uniformSignedAmp_eq]
    exact ⟨fun h ↦ by rw [h, hsq], fun h ↦ by
      have := congrArg ((-1 : ℝ) ^ l * ·) h; rwa [← mul_assoc, hsq, one_mul, mul_one] at this⟩
  have hmax : ∀ ρ ∈ Set.Icc 0 (uniformRootStar R),
      uniformSignedAmp l M R ρ ≤ uniformSignedAmp l M R (uniformCritRho l M R) := fun ρ hρ ↦ by
    rcases le_total ρ (uniformCritRho l M R) with hle | hge
    · exact hmono.monotoneOn ⟨hρ.1, hle⟩ ⟨hc_mem.1.le, le_rfl⟩ hle
    · exact hanti.antitoneOn ⟨le_rfl, hc_mem.2.le⟩ ⟨hge, hρ.2⟩ hge
  have hpeak : uniformSignedAmp l M R (uniformCritRho l M R) =
      |uniformMacroAmp l M R (uniformCritRho l M R)| :=
    (abs_uniformMacroAmp_eq_signed_on_Icc hR hc_icc).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hρ hlr1; rw [hlr1_iff] at hlr1
    linarith [hmax ρ (Set.Ioo_subset_Icc_self hρ)]
  · intro heq; ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hρ, hlr1⟩ ↦ ?_, fun h ↦ h ▸ ⟨hc_mem, (hlr1_iff _).mpr (hpeak.trans heq)⟩⟩
    rw [hlr1_iff] at hlr1
    rcases lt_trichotomy ρ (uniformCritRho l M R) with h1 | rfl | h2
    · linarith [hmono ⟨hρ.1.le, h1.le⟩ ⟨hc_mem.1.le, le_rfl⟩ h1]
    · rfl
    · linarith [hanti ⟨le_rfl, hc_mem.2.le⟩ ⟨h2.le, hρ.2.le⟩ h2]
  · intro hgt
    have hg0 : uniformSignedAmp l M R 0 = 0 := by
      rw [uniformSignedAmp_eq, uniformMacroAmp_zero_of_pos l hM, mul_zero]
    have hgstar : uniformSignedAmp l M R (uniformRootStar R) = 0 := by
      rw [uniformSignedAmp_eq, uniformRootStar_apply,
        uniformMacroAmp_star_of_pos hl M (by linarith), mul_zero]
    have hcont : Continuous (uniformSignedAmp l M R) := by unfold uniformSignedAmp; fun_prop
    obtain ⟨ρa, hρa_mem, hρa_eq⟩ := intermediate_value_Icc hc_mem.1.le hcont.continuousOn
      (⟨by linarith, by rw [hpeak]; exact hgt.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
    obtain ⟨ρb, hρb_mem, hρb_eq⟩ := intermediate_value_Icc' hc_mem.2.le hcont.continuousOn
      (⟨by linarith, by rw [hpeak]; exact hgt.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
    have ha_pos : 0 < ρa := lt_of_le_of_ne hρa_mem.1 fun h ↦ by
      rw [← h, hg0] at hρa_eq; exact zero_ne_one hρa_eq
    have ha_lt : ρa < uniformCritRho l M R := lt_of_le_of_ne hρa_mem.2 fun h ↦ by
      rw [h, hpeak] at hρa_eq; linarith
    have hb_gt : uniformCritRho l M R < ρb := lt_of_le_of_ne hρb_mem.1 fun h ↦ by
      rw [← h, hpeak] at hρb_eq; linarith
    have hb_lt : ρb < uniformRootStar R := lt_of_le_of_ne hρb_mem.2 fun h ↦ by
      rw [h, hgstar] at hρb_eq; exact zero_ne_one hρb_eq
    refine ⟨ρa, ρb, ha_pos, ha_lt, hb_gt, hb_lt, ?_⟩
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hρ, hlr1⟩; rw [hlr1_iff] at hlr1
      rcases le_total ρ (uniformCritRho l M R) with hle | hge
      · exact Or.inl (hmono.injOn ⟨hρ.1.le, hle⟩ hρa_mem (hlr1.trans hρa_eq.symm))
      · exact Or.inr (hanti.injOn ⟨hge, hρ.2.le⟩ hρb_mem (hlr1.trans hρb_eq.symm))
    · rintro (rfl | rfl)
      · exact ⟨⟨ha_pos, ha_lt.trans hc_mem.2⟩, (hlr1_iff _).mpr hρa_eq⟩
      · exact ⟨⟨hc_mem.1.trans hb_gt, hb_lt⟩, (hlr1_iff _).mpr hρb_eq⟩

/-- On `(R / (R + 1), ∞)`, `LR1` has unique root `1` iff `Even l` (0 if `Odd l`), and `LR2`
has unique root `1` iff `Odd l` (0 if `Even l`). -/
theorem uniform_right_roots {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    (Even l → {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR1 l M R ρ} = {1} ∧
      {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR2 l M R ρ} = ∅) ∧
    (Odd l → {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR1 l M R ρ} = ∅ ∧
      {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR2 l M R ρ} = {1}) := by
  have hmono := strictMonoOn_uniformMacroAmp_Ici hl hM hR
  have h1_gt : uniformRootStar R < 1 := (uniformRootStar_mem_Ioo hR).2
  have hpos : ∀ ρ, uniformRootStar R < ρ → 0 < uniformMacroAmp l M R ρ := fun ρ hρ ↦ by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ
    have hρ_pos : 0 < ρ := (uniformRootStar_mem_Ioo hR).1.trans hρ
    rw [uniformMacroAmp_apply]; exact mul_pos (pow_pos (by linarith) l) (pow_pos hρ_pos M)
  have huniq : ∀ ρ, uniformRootStar R < ρ → (uniformMacroAmp l M R ρ = 1 ↔ ρ = 1) := fun ρ hρ ↦
    ⟨fun h ↦ hmono.injOn hρ.le h1_gt.le (h.trans (uniformMacroAmp_one l M R).symm),
      fun h ↦ h ▸ uniformMacroAmp_one l M R⟩
  constructor
  · intro hev
    have he1 : (-1 : ℝ) ^ l = 1 := hev.neg_one_pow
    have ho1 : (-1 : ℝ) ^ (l + 1) = -1 := by rw [pow_succ, he1]; norm_num
    refine ⟨?_, ?_⟩ <;> ext ρ <;>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and, uniformLR1_iff, uniformLR2_iff, he1, ho1]
    · exact ⟨fun ⟨hρ, h⟩ ↦ (huniq ρ hρ).mp h, fun h ↦ ⟨h ▸ h1_gt, h ▸ uniformMacroAmp_one l M R⟩⟩
    · intro hρ h; linarith [hpos ρ hρ]
  · intro hodd
    have ho1 : (-1 : ℝ) ^ l = -1 := hodd.neg_one_pow
    have he1 : (-1 : ℝ) ^ (l + 1) = 1 := by rw [pow_succ, ho1]; norm_num
    refine ⟨?_, ?_⟩ <;> ext ρ <;>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and, uniformLR1_iff, uniformLR2_iff, he1, ho1]
    · intro hρ h; linarith [hpos ρ hρ]
    · exact ⟨fun ⟨hρ, h⟩ ↦ (huniq ρ hρ).mp h, fun h ↦ ⟨h ▸ h1_gt, h ▸ uniformMacroAmp_one l M R⟩⟩

lemma not_lr_at_zero_and_star {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    ¬ uniformLR1 l M R 0 ∧ ¬ uniformLR1 l M R (uniformRootStar R) ∧
    ¬ uniformLR2 l M R 0 ∧ ¬ uniformLR2 l M R (uniformRootStar R) := by
  have h1 : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have h2 : (-1 : ℝ) ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [uniformLR1_iff, uniformLR2_iff]
  · rw [uniformMacroAmp_zero_of_pos l hM]; exact h1.symm
  · rw [uniformRootStar_apply, uniformMacroAmp_star_of_pos hl M (by linarith)]; exact h1.symm
  · rw [uniformMacroAmp_zero_of_pos l hM]; exact h2.symm
  · rw [uniformRootStar_apply, uniformMacroAmp_star_of_pos hl M (by linarith)]; exact h2.symm

private lemma split_root_set {R : ℝ} (P : ℝ → Prop) (h0 : ¬ P 0)
    (hstar : ¬ P (uniformRootStar R)) :
    {ρ : ℝ | P ρ} = {ρ : ℝ | ρ < 0 ∧ P ρ} ∪
      ({ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ P ρ} ∪
       {ρ : ℝ | uniformRootStar R < ρ ∧ P ρ}) := by
  ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
  refine ⟨fun hP ↦ ?_, by rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> exact h⟩
  rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
  · exact Or.inl ⟨hlt, hP⟩
  · exact absurd hP h0
  · rcases lt_trichotomy ρ (uniformRootStar R) with h1 | heq | h2
    · exact Or.inr (Or.inl ⟨⟨hgt, h1⟩, hP⟩)
    · exact absurd (heq ▸ hP) hstar
    · exact Or.inr (Or.inr ⟨h2, hP⟩)

private lemma lr1_lr2_root_counts {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    {ρ : ℝ | uniformLR1 l M R ρ}.Finite ∧
    {ρ : ℝ | uniformLR1 l M R ρ}.ncard ≤
      (if Even M then 1 else 0) + 2 + (if Even l then 1 else 0) ∧
    {ρ : ℝ | uniformLR2 l M R ρ}.Finite ∧
    {ρ : ℝ | uniformLR2 l M R ρ}.ncard =
      (if Odd M then 1 else 0) + (if Odd l then 1 else 0) := by
  have ⟨h01, hs1, h02, hs2⟩ := not_lr_at_zero_and_star hl hM hR
  have hneg := uniform_neg_roots hl hM hR
  have hr := uniform_right_roots hl hM hR
  have h1_int : {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ}.Finite ∧
      {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ}.ncard ≤ 2 := by
    obtain ⟨c1, c2, c3⟩ := uniformLR1_interior_cases hl hM hR
    rcases lt_trichotomy |uniformMacroAmp l M R (uniformCritRho l M R)| 1 with hlt | heq | hgt
    · rw [c1 hlt]; exact ⟨Set.finite_empty, by simp⟩
    · rw [c2 heq]; exact ⟨Set.finite_singleton _, by simp⟩
    · obtain ⟨a, b, _, _, _, _, hset⟩ := c3 hgt
      rw [hset]
      exact ⟨(Set.finite_singleton b).insert a, (Set.ncard_insert_le _ _).trans (by simp)⟩
  have h2_int : {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR2 l M R ρ} = ∅ := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hρ h2
    have hmem : ρ ∈ {x : ℝ | x ∈ Set.Icc 0 (uniformRootStar R) ∧ uniformLR2 l M R x} :=
      ⟨Set.Ioo_subset_Icc_self hρ, h2⟩
    rwa [uniformLR2_interior_empty l M hR] at hmem
  have hneg1 : {ρ : ℝ | ρ < 0 ∧ uniformLR1 l M R ρ}.Finite ∧
      {ρ : ℝ | ρ < 0 ∧ uniformLR1 l M R ρ}.ncard = (if Even M then 1 else 0) := by
    rcases Nat.even_or_odd M with he | ho
    · obtain ⟨ρ₀, hρ₀, huniq⟩ := (hneg.1 he).1
      rw [show {ρ : ℝ | ρ < 0 ∧ uniformLR1 l M R ρ} = {ρ₀} from
        Set.ext fun ρ ↦ ⟨fun h ↦ huniq ρ h, fun h ↦ h ▸ hρ₀⟩]
      exact ⟨Set.finite_singleton _, by simp [he]⟩
    · rw [(hneg.2 ho).1]; exact ⟨Set.finite_empty, by simp [Nat.not_even_iff_odd.mpr ho]⟩
  have hneg2 : {ρ : ℝ | ρ < 0 ∧ uniformLR2 l M R ρ}.Finite ∧
      {ρ : ℝ | ρ < 0 ∧ uniformLR2 l M R ρ}.ncard = (if Odd M then 1 else 0) := by
    rcases Nat.even_or_odd M with he | ho
    · rw [(hneg.1 he).2]; exact ⟨Set.finite_empty, by simp [Nat.not_odd_iff_even.mpr he]⟩
    · obtain ⟨ρ₀, hρ₀, huniq⟩ := (hneg.2 ho).2
      rw [show {ρ : ℝ | ρ < 0 ∧ uniformLR2 l M R ρ} = {ρ₀} from
        Set.ext fun ρ ↦ ⟨fun h ↦ huniq ρ h, fun h ↦ h ▸ hρ₀⟩]
      exact ⟨Set.finite_singleton _, by simp [ho]⟩
  have hr1 : {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR1 l M R ρ}.Finite ∧
      {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR1 l M R ρ}.ncard = (if Even l then 1 else 0) := by
    rcases Nat.even_or_odd l with he | ho
    · rw [(hr.1 he).1]; exact ⟨Set.finite_singleton _, by simp [he]⟩
    · rw [(hr.2 ho).1]; exact ⟨Set.finite_empty, by simp [Nat.not_even_iff_odd.mpr ho]⟩
  have hr2 : {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR2 l M R ρ}.Finite ∧
      {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR2 l M R ρ}.ncard = (if Odd l then 1 else 0) := by
    rcases Nat.even_or_odd l with he | ho
    · rw [(hr.1 he).2]; exact ⟨Set.finite_empty, by simp [Nat.not_odd_iff_even.mpr he]⟩
    · rw [(hr.2 ho).2]; exact ⟨Set.finite_singleton _, by simp [ho]⟩
  rw [split_root_set (uniformLR1 l M R) h01 hs1,
    split_root_set (uniformLR2 l M R) h02 hs2, h2_int, Set.empty_union]
  have hdisj : Disjoint {ρ : ℝ | ρ < 0 ∧ uniformLR2 l M R ρ}
      {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR2 l M R ρ} :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [(uniformRootStar_mem_Ioo hR).1, hx1.1, hx2.1]
  refine ⟨hneg1.1.union (h1_int.1.union hr1.1), ?_, hneg2.1.union hr2.1, ?_⟩
  · calc _ ≤ {ρ : ℝ | ρ < 0 ∧ uniformLR1 l M R ρ}.ncard +
          ({ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ}.ncard +
            {ρ : ℝ | uniformRootStar R < ρ ∧ uniformLR1 l M R ρ}.ncard) :=
          (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
      _ ≤ _ := by rw [hneg1.2, hr1.2]; omega
  · rw [Set.ncard_union_eq hdisj hneg2.1 hr2.1, hneg2.2, hr2.2]

/-- Root counts for `Even l`, `Even M`: `LR1` has `≤ 4` real roots and `LR2` has `0` real roots. -/
theorem uniformRootCounts_even_even {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (hel : Even l) (heM : Even M) :
    {ρ : ℝ | uniformLR1 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR1 l M R ρ}.ncard ≤ 4 ∧
    {ρ : ℝ | uniformLR2 l M R ρ} = ∅ := by
  obtain ⟨hf1, hc1, hf2, hc2⟩ := lr1_lr2_root_counts hl hM hR
  simp only [hel, heM, Nat.not_odd_iff_even.mpr heM,
    Nat.not_odd_iff_even.mpr hel, ↓reduceIte] at hc1 hc2
  exact ⟨hf1, hc1, (Set.ncard_eq_zero (hs := hf2)).mp hc2⟩

/-- Root counts for `Even l`, `Odd M`: `LR1` has `≤ 3` real roots and `LR2` has `1` real root. -/
theorem uniformRootCounts_even_odd {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (hel : Even l) (hoM : Odd M) :
    {ρ : ℝ | uniformLR1 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR1 l M R ρ}.ncard ≤ 3 ∧
    {ρ : ℝ | uniformLR2 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR2 l M R ρ}.ncard = 1 := by
  obtain ⟨hf1, hc1, hf2, hc2⟩ := lr1_lr2_root_counts hl hM hR
  simp only [hel, hoM, Nat.not_even_iff_odd.mpr hoM,
    Nat.not_odd_iff_even.mpr hel, ↓reduceIte] at hc1 hc2
  exact ⟨hf1, hc1, hf2, hc2⟩

/-- Root counts for `Odd l`, `Even M`: `LR1` has `≤ 3` real roots and `LR2` has `1` real root. -/
theorem uniformRootCounts_odd_even {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (hol : Odd l) (heM : Even M) :
    {ρ : ℝ | uniformLR1 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR1 l M R ρ}.ncard ≤ 3 ∧
    {ρ : ℝ | uniformLR2 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR2 l M R ρ}.ncard = 1 := by
  obtain ⟨hf1, hc1, hf2, hc2⟩ := lr1_lr2_root_counts hl hM hR
  simp only [hol, heM, Nat.not_even_iff_odd.mpr hol,
    Nat.not_odd_iff_even.mpr heM, ↓reduceIte] at hc1 hc2
  exact ⟨hf1, hc1, hf2, hc2⟩

/-- Root counts for `Odd l`, `Odd M`: `LR1` has `≤ 2` real roots and `LR2` has `2` real roots. -/
theorem uniformRootCounts_odd_odd {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (hol : Odd l) (hoM : Odd M) :
    {ρ : ℝ | uniformLR1 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR1 l M R ρ}.ncard ≤ 2 ∧
    {ρ : ℝ | uniformLR2 l M R ρ}.Finite ∧ {ρ : ℝ | uniformLR2 l M R ρ}.ncard = 2 := by
  obtain ⟨hf1, hc1, hf2, hc2⟩ := lr1_lr2_root_counts hl hM hR
  simp only [hol, hoM, Nat.not_even_iff_odd.mpr hol,
    Nat.not_even_iff_odd.mpr hoM, ↓reduceIte] at hc1 hc2
  exact ⟨hf1, hc1, hf2, hc2⟩

/-- Total real root bound: `|uniformMacroAmp l M R ρ| = 1` has at most 4 distinct real roots. -/
theorem abs_uniformMacroAmp_eq_one_root_bound {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) :
    {ρ : ℝ | |uniformMacroAmp l M R ρ| = 1}.Finite ∧
    {ρ : ℝ | |uniformMacroAmp l M R ρ| = 1}.ncard ≤ 4 := by
  rw [show {ρ : ℝ | |uniformMacroAmp l M R ρ| = 1} =
      {ρ : ℝ | uniformLR1 l M R ρ} ∪ {ρ : ℝ | uniformLR2 l M R ρ} from
    Set.ext (abs_uniformMacroAmp_eq_one_iff l M R)]
  obtain ⟨hf1, hc1, hf2, hc2⟩ := lr1_lr2_root_counts hl hM hR
  refine ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans ?_⟩
  rcases Nat.even_or_odd l with hel | hol <;> rcases Nat.even_or_odd M with heM | hoM
  · simp only [hel, heM, Nat.not_odd_iff_even.mpr hel, Nat.not_odd_iff_even.mpr heM,
      ↓reduceIte] at hc1 hc2; omega
  · simp only [hel, hoM, Nat.not_odd_iff_even.mpr hel, Nat.not_even_iff_odd.mpr hoM,
      ↓reduceIte] at hc1 hc2; omega
  · simp only [hol, heM, Nat.not_even_iff_odd.mpr hol, Nat.not_odd_iff_even.mpr heM,
      ↓reduceIte] at hc1 hc2; omega
  · simp only [hol, hoM, Nat.not_even_iff_odd.mpr hol, Nat.not_even_iff_odd.mpr hoM,
      ↓reduceIte] at hc1 hc2; omega

end RegionRootClassification

end Papers.arxiv_2608_02419

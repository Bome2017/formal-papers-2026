module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Papers.arxiv_2608_24389.Preliminaries
public import Papers.arxiv_2608_24389.GammaBeta
public import Papers.arxiv_2608_24389.Constants
public import Papers.arxiv_2608_24389.GroundState
public import Papers.arxiv_2608_24389.Criticality

/-!
# The Quadratic Case (`p = 2`) and the Fractional Laplacian

Formalization of Section 3.2 (`\label{ss.p2}`) from Bogdan, Dyda, and Szczukiewicz (*Critical
fractional Hardy inequalities*, `arXiv:2608.24389`): the quadratic Hardy weights $m_{k, r, \rho}$
and $M_{k, r}$, Corollaries `\label{corollary: case p = 2 ground state}`,
`\label{corollary: case p = 2 critical weight}`, and `\label{corollary: case p = 2 constant}`,
and Corollary `\label{c.La2}` for the one-dimensional fractional Laplacian across all
$\alpha \in (0, 2)$ and $\beta \in (-1, \alpha)$.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Quadratic Hardy weights**: `quadHardyWeight` ($m_{k, r, \rho}$) and `quadCritHardyWeight`
  ($M_{k, r}$), with `_def`, `quadHardyWeight_eq`, `quadCritHardyWeight_eq_critHardyWeight`,
  and sign-branch / measurability lemmas.
- **Corollaries 3.9 & 3.10**: `quad_ground_state_representation`, `quad_hardy_inequality`, and
  `isCriticalHardyWeight_quadCritHardyWeight`.
- **Corollary 3.11**: `quadParamA`, `quadParamB`, `quadParamD`, `quadBalancedParam` ($r_0$),
  `quadSymConst` ($D$), `quadParamD_pos`, `quadBalancedParam_pos`, `quadCritHardyWeight_balanced`,
  `quadSymConst_one`, `quadSymConst_nonneg`, `quadSymConst_pos_of_ne_one`, and
  `isCriticalHardyWeight_quadSymConst`.
- **Corollary 3.12 (`\label{c.La2}`)**: `fracLapKernel`, `isHomogKernel_fracLapKernel`,
  `isIrreducibleKernel_fracLapKernel`, `constPlus_fracLapKernel_one`,
  `constMinus_fracLapKernel_one`, `quadHardyWeight_fracLapKernel_one`,
  `fracLap_ground_state_representation`, `isCriticalHardyWeight_fracLap`, and
  `fracLap_hardy_inequality`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 1 (`\eqref{e:p2}`, `\eqref{e:hardy-quad}`, lines 153–199) and Section 3.2
    (`\label{ss.p2}`, lines 687–763).
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Quadratic Hardy weights `m_{k, r, ρ}` and `M_{k, r}` -/

private lemma rpow_sq_half {r : ℝ} (hr : 0 ≤ r) : (r ^ 2 : ℝ) ^ (1 / 2 : ℝ) = r := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

private lemma groundState_two_sq {ρ r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    groundState 2 (2 * ρ) (r ^ 2) x = groundStateBase ρ r x := by
  rw [groundState_def, show 2 * ρ / 2 = ρ by ring, rpow_sq_half hr]

/-- The quadratic Hardy weight `m_{k, r, ρ} := hardyWeight α k 2 (r ^ 2) (2 * ρ)`. -/
noncomputable def quadHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ x : ℝ) : ℝ :=
  hardyWeight α k 2 (r ^ 2) (2 * ρ) x

/-- Defining formula for `quadHardyWeight`. -/
theorem quadHardyWeight_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ x : ℝ) :
    quadHardyWeight α k r ρ x = hardyWeight α k 2 (r ^ 2) (2 * ρ) x := rfl

/-- Reduction of `coeffPlus` at `p = 2` with `s = r ^ 2` and `β = 2 * ρ` to `constPlus`. -/
theorem coeffPlus_two_sq (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) (ρ : ℝ) :
    coeffPlus α k 2 (r ^ 2) (2 * ρ) = constPlus α k r ρ := by
  rw [coeffPlus_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num, show 2 * ρ / 2 = ρ by ring,
    rpow_sq_half hr]; ring

/-- Reduction of `coeffMinus` at `p = 2` with `s = r ^ 2` and `β = 2 * ρ` to `constMinus`. -/
theorem coeffMinus_two_sq (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) (ρ : ℝ) :
    coeffMinus α k 2 (r ^ 2) (2 * ρ) = constMinus α k r ρ := by
  rw [coeffMinus_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num, show 2 * ρ / 2 = ρ by ring,
    rpow_sq_half hr]; ring

/-- Piecewise expression for `quadHardyWeight` when `0 < r`:
`m_{k, r, \rho}(x) = |x|^{-\alpha} C_\pm(k, r, \rho)` off `0`, vanishing at `0`. -/
theorem quadHardyWeight_eq (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (ρ x : ℝ) :
    quadHardyWeight α k r ρ x =
      |x| ^ (-α) * (if 0 < x then constPlus α k r ρ else if x < 0 then constMinus α k r ρ else 0) :=
  by rw [quadHardyWeight_def, hardyWeight_def, coeffPlus_two_sq α k hr.le ρ,
    coeffMinus_two_sq α k hr.le ρ]

/-- Evaluation of `quadHardyWeight` on `(0, ∞)` for `0 < r`. -/
theorem quadHardyWeight_of_pos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (ρ : ℝ)
    {x : ℝ} (hx : 0 < x) : quadHardyWeight α k r ρ x = x ^ (-α) * constPlus α k r ρ := by
  simp [quadHardyWeight_eq α k hr ρ x, abs_of_pos hx, hx]

/-- Evaluation of `quadHardyWeight` on `(-∞, 0)` for `0 < r`. -/
theorem quadHardyWeight_of_neg (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (ρ : ℝ)
    {x : ℝ} (hx : x < 0) : quadHardyWeight α k r ρ x = (-x) ^ (-α) * constMinus α k r ρ := by
  simp [quadHardyWeight_eq α k hr ρ x, abs_of_neg hx, hx, hx.not_gt]

/-- Evaluation of `quadHardyWeight` at `0`. -/
@[simp] theorem quadHardyWeight_zero (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    quadHardyWeight α k r ρ 0 = 0 := by simp [quadHardyWeight_def]

/-- Borel measurability of `quadHardyWeight α k r ρ`. -/
@[fun_prop] theorem measurable_quadHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    Measurable (quadHardyWeight α k r ρ) := measurable_hardyWeight α k 2 (r ^ 2) (2 * ρ)

/-- The critical quadratic Hardy weight `M_{k, r} := quadHardyWeight α k r ((α - 1) / 2)`. -/
noncomputable def quadCritHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r x : ℝ) : ℝ :=
  quadHardyWeight α k r ((α - 1) / 2) x

/-- Defining formula for `quadCritHardyWeight`. -/
theorem quadCritHardyWeight_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r x : ℝ) :
    quadCritHardyWeight α k r x = quadHardyWeight α k r ((α - 1) / 2) x := rfl

/-- Identification `M_{k, r} = W_{k, 2, r^2}` (`quadCritHardyWeight = critHardyWeight`). -/
theorem quadCritHardyWeight_eq_critHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r : ℝ) :
    quadCritHardyWeight α k r = critHardyWeight α k 2 (r ^ 2) := by
  ext x; rw [quadCritHardyWeight_def, quadHardyWeight_def, critHardyWeight_def,
    show 2 * ((α - 1) / 2) = α - 1 by ring]

/-- Evaluation of `quadCritHardyWeight` on `(0, ∞)` for `0 < r`. -/
theorem quadCritHardyWeight_of_pos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) :
    quadCritHardyWeight α k r x = x ^ (-α) * constPlus α k r ((α - 1) / 2) :=
  quadHardyWeight_of_pos α k hr ((α - 1) / 2) hx

/-- Evaluation of `quadCritHardyWeight` on `(-∞, 0)` for `0 < r`. -/
theorem quadCritHardyWeight_of_neg (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    {x : ℝ} (hx : x < 0) :
    quadCritHardyWeight α k r x = (-x) ^ (-α) * constMinus α k r ((α - 1) / 2) :=
  quadHardyWeight_of_neg α k hr ((α - 1) / 2) hx

/-- Evaluation of `quadCritHardyWeight` at `0`. -/
@[simp] theorem quadCritHardyWeight_zero (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r : ℝ) :
    quadCritHardyWeight α k r 0 = 0 := by simp [quadCritHardyWeight_def]

/-- Borel measurability of `quadCritHardyWeight α k r`. -/
@[fun_prop] theorem measurable_quadCritHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r : ℝ) :
    Measurable (quadCritHardyWeight α k r) := measurable_quadHardyWeight α k r ((α - 1) / 2)

/-! ### Corollaries 3.9 and 3.10: `p = 2` ground state representation and criticality -/

/-- Quadratic ground state representation: for `0 < α < 2`, `-1 < ρ < α`, `0 < r`, `k ∈ K_\alpha`,
and measurable `u ∈ L^2(weightMeasure α)`, `quadDirichletForm k u` equals
`∫ (u x) ^ 2 * quadHardyWeight α k r ρ x` plus the weighted Dirichlet remainder with ground state
`groundStateBase ρ r`. -/
theorem quad_ground_state_representation {α ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ) (hρα : ρ < α) (hr : 0 < r)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 (weightMeasure α)) :
    (quadDirichletForm k u : EReal) =
      ((∫ x, (u x) ^ 2 * quadHardyWeight α k r ρ x : ℝ) : EReal) +
        ((2⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal ((u x / groundStateBase ρ r x - u y / groundStateBase ρ r y) ^ 2 *
            groundStateBase ρ r x * groundStateBase ρ r y) * k x y : ℝ≥0∞) : EReal) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hrep := ground_state_representation (k := k) hα₀ hα₂ hpq (by linarith : -(2 : ℝ) < 2 * ρ)
    (by linarith : 2 * ρ < 2 * α) (by linarith : -(2 : ℝ) < 2 * ρ) (by linarith : 2 * ρ < 2 * α)
    (sq_pos_of_pos hr) hu_meas (by simpa using hu)
  rw [quadDirichletForm_def, hrep]
  congr 1
  · congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs, quadHardyWeight_def]
  · congr 1
    rw [groundStateRemainder_def, show (ENNReal.ofReal (2 : ℝ))⁻¹ = (2 : ℝ≥0∞)⁻¹ by norm_num]
    congr 1; refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [bregmanPow_two, sub_sq_comm, groundState_two_sq hr.le, groundState_two_sq hr.le]

/-- General quadratic Hardy inequality: for `0 < α < 2`, `-1 < ρ < α`, `0 < r`, `k ∈ K_\alpha`,
and measurable `u ∈ L^2(weightMeasure α)`,
`∫ (u x) ^ 2 * quadHardyWeight α k r ρ x ≤ quadDirichletForm k u` in `EReal`. -/
theorem quad_hardy_inequality {α ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ) (hρα : ρ < α) (hr : 0 < r)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 (weightMeasure α)) :
    ((∫ x, (u x) ^ 2 * quadHardyWeight α k r ρ x : ℝ) : EReal) ≤
      (quadDirichletForm k u : EReal) := by
  rw [quad_ground_state_representation hα₀ hα₂ hρ₁ hρα hr hu_meas hu]
  exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)

/-- For `0 < α < 2`, `0 < r`, and `k ∈ K_\alpha`, `quadCritHardyWeight α k r` is a critical
`(k, 2)`-Hardy weight. -/
theorem isCriticalHardyWeight_quadCritHardyWeight {α r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) :
    IsCriticalHardyWeight k 2 (quadCritHardyWeight α k r) := by
  rw [quadCritHardyWeight_eq_critHardyWeight]
  exact isCriticalHardyWeight_critHardyWeight hα₀ hα₂ one_lt_two (sq_pos_of_pos hr)

/-! ### Corollary 3.11 (`corollary: case p = 2 constant`): explicit symmetric critical constant -/

/-- Asymmetry integral parameter `a(α, k)` governing the difference between the positive- and
negative-side quadratic critical Hardy constants. -/
noncomputable def quadParamA (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : ℝ :=
  (∫ t in Ioo (0 : ℝ) 1,
    (1 - t ^ ((α - 1) / 2)) ^ 2 * ((k 1 t).toReal - (k (-1) (-t)).toReal)) +
    ∫ t in Ioi (0 : ℝ), (1 - t ^ (α - 1)) * (k 1 (-t)).toReal

/-- Defining formula for `quadParamA`. -/
theorem quadParamA_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) :
    quadParamA α k =
      (∫ t in Ioo (0 : ℝ) 1,
        (1 - t ^ ((α - 1) / 2)) ^ 2 * ((k 1 t).toReal - (k (-1) (-t)).toReal)) +
        ∫ t in Ioi (0 : ℝ), (1 - t ^ (α - 1)) * (k 1 (-t)).toReal := rfl

/-- Sum integral parameter `b(α, k)` governing the sum of the positive- and negative-side
quadratic critical Hardy constants. -/
noncomputable def quadParamB (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : ℝ :=
  (∫ t in Ioo (0 : ℝ) 1,
    (1 - t ^ ((α - 1) / 2)) ^ 2 * ((k 1 t).toReal + (k (-1) (-t)).toReal)) +
    ∫ t in Ioi (0 : ℝ), (1 + t ^ (α - 1)) * (k 1 (-t)).toReal

/-- Defining formula for `quadParamB`. -/
theorem quadParamB_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) :
    quadParamB α k =
      (∫ t in Ioo (0 : ℝ) 1,
        (1 - t ^ ((α - 1) / 2)) ^ 2 * ((k 1 t).toReal + (k (-1) (-t)).toReal)) +
        ∫ t in Ioi (0 : ℝ), (1 + t ^ (α - 1)) * (k 1 (-t)).toReal := rfl

/-- Cross-sign integral parameter `d(α, k) := ∫ t in Ioi 0, t ^ ((α - 1) / 2) * (k 1 (-t)).toReal`
for the quadratic critical balancing formula. -/
noncomputable def quadParamD (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / 2) * (k 1 (-t)).toReal

/-- Defining formula for `quadParamD`. -/
theorem quadParamD_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) :
    quadParamD α k = ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / 2) * (k 1 (-t)).toReal := rfl

/-- Explicit balancing asymmetry parameter `r₀ := a / (2 * d) + √(1 + (a / (2 * d)) ^ 2)`
equalizing the positive- and negative-side quadratic critical Hardy constants. -/
noncomputable def quadBalancedParam (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : ℝ :=
  let a := quadParamA α k; let d := quadParamD α k
  a / (2 * d) + Real.sqrt (1 + (a / (2 * d)) ^ 2)

/-- Defining formula for `quadBalancedParam`. -/
theorem quadBalancedParam_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) :
    quadBalancedParam α k =
      let a := quadParamA α k; let d := quadParamD α k
      a / (2 * d) + Real.sqrt (1 + (a / (2 * d)) ^ 2) := rfl

/-- Symmetric critical quadratic Hardy constant `D := (b - √(a ^ 2 + 4 * d ^ 2)) / 2` realized by
`quadCritHardyWeight α k (quadBalancedParam α k)`. -/
noncomputable def quadSymConst (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : ℝ :=
  let a := quadParamA α k; let b := quadParamB α k; let d := quadParamD α k
  2⁻¹ * (b - Real.sqrt (a ^ 2 + 4 * d ^ 2))

/-- Defining formula for `quadSymConst`. -/
theorem quadSymConst_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) :
    quadSymConst α k =
      let a := quadParamA α k; let b := quadParamB α k; let d := quadParamD α k
      2⁻¹ * (b - Real.sqrt (a ^ 2 + 4 * d ^ 2)) := rfl

/-- Nonnegativity of `quadParamD α k`. -/
theorem quadParamD_nonneg (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : 0 ≤ quadParamD α k :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg

private lemma quadParamD_eq_neg_one {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    quadParamD α k = ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / 2) * (k (-1) t).toReal := by
  rw [quadParamD_def, integral_Ioi_rpow_mul_kernel_neg_one_eq (α := α),
    show α - 1 - (α - 1) / 2 = (α - 1) / 2 by ring]

/-- Strict positivity of `quadParamD α k` for `0 < α` and irreducible `k ∈ K_\alpha`. -/
theorem quadParamD_pos {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] (hα₀ : 0 < α)
    (hirr : IsIrreducibleKernel α k) : 0 < quadParamD α k := by
  refine lt_of_le_of_ne (quadParamD_nonneg α k) fun h0 ↦ hirr ?_
  have hint := integrableOn_rpow_mul_kernel_neg_one (α := α) (ρ := (α - 1) / 2) (k := k)
    (by linarith) (by linarith)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ t ^ ((α - 1) / 2) * (k (-1) t).toReal :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg
  have hae :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp (quadParamD_eq_neg_one.symm.trans h0.symm)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht hpos
  have htr : (k (-1) t).toReal = 0 :=
    (mul_eq_zero.mp ht).resolve_left (Real.rpow_pos_of_pos hpos _).ne'
  rw [← IsHomogKernel.ofReal_toReal_of_ne (α := α) (k := k) (by linarith [mem_Ioi.mp hpos]), htr,
    ENNReal.ofReal_zero]

/-- Strict positivity of the balancing parameter `quadBalancedParam α k` (`r_0 > 0`). -/
theorem quadBalancedParam_pos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : 0 < quadBalancedParam α k := by
  rw [quadBalancedParam_def]
  set u : ℝ := quadParamA α k / (2 * quadParamD α k)
  have hlt : |u| < Real.sqrt (1 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  linarith [neg_le_abs u]

private lemma quadParamA_and_B {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    quadParamA α k =
        (gammaPlus α k ((α - 1) / 2) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
          (gammaMinus α k ((α - 1) / 2) + ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal) ∧
      quadParamB α k =
        (gammaPlus α k ((α - 1) / 2) + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) +
          (gammaMinus α k ((α - 1) / 2) +
            ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal) := by
  have hexp : α - 1 - (α - 1) / 2 = (α - 1) / 2 := by ring
  have hgP := integrableOn_gammaPlus_integrand (α := α) (ρ := (α - 1) / 2) (k := k)
    hα₀ hα₂ (by linarith) (by linarith)
  have hgM := integrableOn_gammaMinus_integrand (α := α) (ρ := (α - 1) / 2) (k := k)
    hα₀ hα₂ (by linarith) (by linarith)
  have hI0 := integrableOn_kernel_one_neg hα₀ (k := k)
  have hI1 := integrableOn_rpow_mul_kernel_one_neg (α := α) (ρ := α - 1) (k := k)
    (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · have h1 : ∫ t in Ioo (0 : ℝ) 1,
        (1 - t ^ ((α - 1) / 2)) ^ 2 * ((k 1 t).toReal - (k (-1) (-t)).toReal) =
        gammaPlus α k ((α - 1) / 2) - gammaMinus α k ((α - 1) / 2) := by
      rw [gammaPlus_def, gammaMinus_def, ← integral_sub hgP hgM]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [hexp]; ring
    have h2 : ∫ t in Ioi (0 : ℝ), (1 - t ^ (α - 1)) * (k 1 (-t)).toReal =
        (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
          ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal := by
      rw [← integral_sub hI0 hI1]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [quadParamA_def, h1, h2]; ring
  · have h1 : ∫ t in Ioo (0 : ℝ) 1,
        (1 - t ^ ((α - 1) / 2)) ^ 2 * ((k 1 t).toReal + (k (-1) (-t)).toReal) =
        gammaPlus α k ((α - 1) / 2) + gammaMinus α k ((α - 1) / 2) := by
      rw [gammaPlus_def, gammaMinus_def, ← integral_add hgP hgM]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [hexp]; ring
    have h2 : ∫ t in Ioi (0 : ℝ), (1 + t ^ (α - 1)) * (k 1 (-t)).toReal =
        (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) +
          ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal := by
      rw [← integral_add hI0 hI1]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [quadParamB_def, h1, h2]; ring

private lemma two_mul_sqrt_one_add_div_sq {a d : ℝ} (hd : 0 < d) :
    2 * d * Real.sqrt (1 + (a / (2 * d)) ^ 2) = Real.sqrt (a ^ 2 + 4 * d ^ 2) := by
  calc 2 * d * Real.sqrt (1 + (a / (2 * d)) ^ 2)
      = Real.sqrt ((2 * d) ^ 2) * Real.sqrt (1 + (a / (2 * d)) ^ 2) := by
          rw [Real.sqrt_sq (by linarith)]
    _ = Real.sqrt ((2 * d) ^ 2 * (1 + (a / (2 * d)) ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (a ^ 2 + 4 * d ^ 2) := by congr 1; field_simp [hd.ne']; ring

private lemma balancedParam_mul_d {a d : ℝ} (hd : 0 < d) :
    (a / (2 * d) + Real.sqrt (1 + (a / (2 * d)) ^ 2)) * d =
      2⁻¹ * (a + Real.sqrt (a ^ 2 + 4 * d ^ 2)) := by
  calc (a / (2 * d) + Real.sqrt (1 + (a / (2 * d)) ^ 2)) * d
      = a / 2 + 2⁻¹ * (2 * d * Real.sqrt (1 + (a / (2 * d)) ^ 2)) := by field_simp [hd.ne']
    _ = 2⁻¹ * (a + Real.sqrt (a ^ 2 + 4 * d ^ 2)) := by rw [two_mul_sqrt_one_add_div_sq hd]; ring

private lemma balancedParam_inv_mul_d {a d : ℝ} (hd : 0 < d) :
    (a / (2 * d) + Real.sqrt (1 + (a / (2 * d)) ^ 2))⁻¹ * d =
      2⁻¹ * (Real.sqrt (a ^ 2 + 4 * d ^ 2) - a) := by
  set u : ℝ := a / (2 * d)
  have hinv : (u + Real.sqrt (1 + u ^ 2))⁻¹ = Real.sqrt (1 + u ^ 2) - u :=
    inv_eq_of_mul_eq_one_right <| by
      linear_combination Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)
  rw [hinv]
  calc (Real.sqrt (1 + u ^ 2) - u) * d
      = 2⁻¹ * (2 * d * Real.sqrt (1 + (a / (2 * d)) ^ 2)) - a / 2 := by
          dsimp [u]; field_simp [hd.ne']
    _ = 2⁻¹ * (Real.sqrt (a ^ 2 + 4 * d ^ 2) - a) := by rw [two_mul_sqrt_one_add_div_sq hd]; ring

/-- At `r_0 = quadBalancedParam α k`, `C_+(k, r_0, (\alpha - 1)/2) = quadSymConst α k`. -/
theorem constPlus_quadBalancedParam {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hirr : IsIrreducibleKernel α k) :
    constPlus α k (quadBalancedParam α k) ((α - 1) / 2) = quadSymConst α k := by
  obtain ⟨ha, hb⟩ := quadParamA_and_B (k := k) hα₀ hα₂
  rw [constPlus_def, ← quadParamD_def, quadBalancedParam_def,
    balancedParam_mul_d (quadParamD_pos hα₀ hirr), quadSymConst_def]
  linarith

/-- At `r_0 = quadBalancedParam α k`, `C_-(k, r_0, (\alpha - 1)/2) = quadSymConst α k`. -/
theorem constMinus_quadBalancedParam {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hirr : IsIrreducibleKernel α k) :
    constMinus α k (quadBalancedParam α k) ((α - 1) / 2) = quadSymConst α k := by
  obtain ⟨ha, hb⟩ := quadParamA_and_B (k := k) hα₀ hα₂
  rw [constMinus_def, integral_Ioi_kernel_neg_one_eq (α := α), ← quadParamD_eq_neg_one (α := α),
    quadBalancedParam_def, balancedParam_inv_mul_d (quadParamD_pos hα₀ hirr), quadSymConst_def]
  linarith

/-- For `0 < α < 2` and irreducible `k ∈ K_\alpha`,
`quadCritHardyWeight α k (quadBalancedParam α k) x = quadSymConst α k * |x| ^ (-α)` for all
`x : ℝ`. -/
theorem quadCritHardyWeight_balanced {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hirr : IsIrreducibleKernel α k) (x : ℝ) :
    quadCritHardyWeight α k (quadBalancedParam α k) x = quadSymConst α k * |x| ^ (-α) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [quadCritHardyWeight_of_neg α k (quadBalancedParam_pos α k) hx,
      constMinus_quadBalancedParam hα₀ hα₂ hirr, abs_of_neg hx, mul_comm]
  · rw [quadCritHardyWeight_zero, abs_zero, Real.zero_rpow (by linarith : -α ≠ 0), mul_zero]
  · rw [quadCritHardyWeight_of_pos α k (quadBalancedParam_pos α k) hx,
      constPlus_quadBalancedParam hα₀ hα₂ hirr, abs_of_pos hx, mul_comm]

/-- At `α = 1`, the symmetric quadratic Hardy constant vanishes: `quadSymConst 1 k = 0`. -/
theorem quadSymConst_one (k : ℝ → ℝ → ℝ≥0∞) : quadSymConst 1 k = 0 := by
  have ha : quadParamA 1 k = 0 := by simp [quadParamA_def]
  have hb : quadParamB 1 k = 2 * quadParamD 1 k := by
    rw [quadParamB_def, quadParamD_def]
    simp only [sub_self, zero_div, Real.rpow_zero, zero_pow two_ne_zero, zero_mul,
      integral_zero, zero_add, one_mul]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, integral_const_mul]
  rw [quadSymConst_def, ha, hb]; dsimp only
  rw [zero_pow two_ne_zero, zero_add,
    show 4 * quadParamD 1 k ^ 2 = (2 * quadParamD 1 k) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg zero_le_two (quadParamD_nonneg 1 k)), sub_self, mul_zero]

private lemma integrableOn_quad_sq_kernel {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (r : ℝ) :
    IntegrableOn (fun t ↦ (1 - r * t ^ ((α - 1) / 2)) ^ 2 * (k 1 (-t)).toReal)
      (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), (1 - r * t ^ ((α - 1) / 2)) ^ 2 * (k 1 (-t)).toReal =
        (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) - 2 * r * quadParamD α k +
          r ^ 2 * ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal := by
  have hI0 := integrableOn_kernel_one_neg hα₀ (k := k)
  have hd_int := integrableOn_rpow_mul_kernel_one_neg (α := α) (ρ := (α - 1) / 2) (k := k)
    (by linarith) (by linarith)
  have hI1 := integrableOn_rpow_mul_kernel_one_neg (α := α) (ρ := α - 1) (k := k)
    (by linarith) (by linarith)
  have hsub : IntegrableOn
      (fun t ↦ (k 1 (-t)).toReal - 2 * r * (t ^ ((α - 1) / 2) * (k 1 (-t)).toReal))
      (Ioi (0 : ℝ)) volume := hI0.sub (hd_int.const_mul (2 * r))
  have heq : ∀ t ∈ Ioi (0 : ℝ),
      (k 1 (-t)).toReal - 2 * r * (t ^ ((α - 1) / 2) * (k 1 (-t)).toReal) +
        r ^ 2 * (t ^ (α - 1) * (k 1 (-t)).toReal) =
      (1 - r * t ^ ((α - 1) / 2)) ^ 2 * (k 1 (-t)).toReal := fun t ht ↦ by
    have hsq : (t ^ ((α - 1) / 2)) ^ 2 = t ^ (α - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le, Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero]
    rw [← hsq]; ring
  refine ⟨(hsub.add (hI1.const_mul (r ^ 2))).congr_fun heq measurableSet_Ioi, ?_⟩
  rw [quadParamD_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hI0 (hd_int.const_mul (2 * r)),
    ← integral_add hsub (hI1.const_mul (r ^ 2))]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (heq t ht).symm

private lemma one_add_sq_mul_quadSymConst {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hirr : IsIrreducibleKernel α k) :
    (1 + quadBalancedParam α k ^ 2) * quadSymConst α k =
      gammaPlus α k ((α - 1) / 2) + quadBalancedParam α k ^ 2 * gammaMinus α k ((α - 1) / 2) +
        ∫ t in Ioi (0 : ℝ),
          (1 - quadBalancedParam α k * t ^ ((α - 1) / 2)) ^ 2 * (k 1 (-t)).toReal := by
  set r := quadBalancedParam α k
  have hr : 0 < r := quadBalancedParam_pos α k
  have hplus := constPlus_quadBalancedParam (k := k) hα₀ hα₂ hirr
  have hminus := constMinus_quadBalancedParam (k := k) hα₀ hα₂ hirr
  rw [constPlus_def, ← quadParamD_def] at hplus
  rw [constMinus_def, integral_Ioi_kernel_neg_one_eq (α := α),
    ← quadParamD_eq_neg_one (α := α)] at hminus
  rw [(integrableOn_quad_sq_kernel (k := k) hα₀ r).2]
  have hr_inv : r ^ 2 * r⁻¹ = r := by field_simp [hr.ne']
  linear_combination -hplus - r ^ 2 * hminus - quadParamD α k * hr_inv

/-- Nonnegativity of `quadSymConst α k` (`D ≥ 0`) for `0 < α < 2` and irreducible `k ∈ K_\alpha`.
-/
theorem quadSymConst_nonneg {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hirr : IsIrreducibleKernel α k) : 0 ≤ quadSymConst α k := by
  have h := one_add_sq_mul_quadSymConst (k := k) hα₀ hα₂ hirr
  have hrhs : 0 ≤ (1 + quadBalancedParam α k ^ 2) * quadSymConst α k :=
    h ▸ add_nonneg (add_nonneg (gammaPlus_nonneg_of_eq one_le_two k)
      (mul_nonneg (sq_nonneg _) (gammaMinus_nonneg_of_eq one_le_two k)))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
  exact nonneg_of_mul_nonneg_right hrhs (by positivity)

/-- Strict positivity of `quadSymConst α k` (`D > 0`) for `0 < α < 2`, `α ≠ 1`, and irreducible
`k ∈ K_\alpha`. -/
theorem quadSymConst_pos_of_ne_one {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) (hirr : IsIrreducibleKernel α k) :
    0 < quadSymConst α k := by
  set r := quadBalancedParam α k
  have hr : 0 < r := quadBalancedParam_pos α k
  have hd : 0 < quadParamD α k := quadParamD_pos hα₀ hirr
  let g : ℝ → ℝ := fun t ↦ (1 - r * t ^ ((α - 1) / 2)) ^ 2 * (k 1 (-t)).toReal
  have hg_pos : 0 < ∫ t in Ioi (0 : ℝ), g t := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) fun h0 ↦ hd.ne' ?_
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g :=
      ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    let t₀ : ℝ := r⁻¹ ^ (2 / (α - 1))
    have hne : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ t₀ :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    rw [quadParamD_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_, integral_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn
        (integrableOn_quad_sq_kernel (k := k) hα₀ r).1).mp h0.symm, hne,
      ae_restrict_mem measurableSet_Ioi] with t ht htne hpos
    have hfac : 1 - r * t ^ ((α - 1) / 2) ≠ 0 := fun hzero ↦ htne <| by
      have heq : t ^ ((α - 1) / 2) = r⁻¹ :=
        mul_left_cancel₀ hr.ne' (by rw [mul_inv_cancel₀ hr.ne']; linarith)
      calc t = t ^ (((α - 1) / 2) * (2 / (α - 1))) := by
              rw [show ((α - 1) / 2) * (2 / (α - 1)) = 1 by field_simp [sub_ne_zero.mpr hα₁],
                Real.rpow_one]
        _ = (t ^ ((α - 1) / 2)) ^ (2 / (α - 1)) := Real.rpow_mul hpos.le _ _
        _ = t₀ := by rw [heq]
    have hk0 : (k 1 (-t)).toReal = 0 := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 hfac)
    simp [hk0]
  have hmul_pos : 0 < (1 + r ^ 2) * quadSymConst α k := by
    rw [one_add_sq_mul_quadSymConst (k := k) hα₀ hα₂ hirr]
    exact add_pos_of_nonneg_of_pos (add_nonneg (gammaPlus_nonneg_of_eq one_le_two k)
      (mul_nonneg (sq_nonneg _) (gammaMinus_nonneg_of_eq one_le_two k))) hg_pos
  exact pos_of_mul_pos_right hmul_pos (by positivity)

/-- Symmetric critical Hardy weight statement from Corollaries 3.10 and 3.11: for `0 < α < 2` and
irreducible `k ∈ K_\alpha`, `x ↦ quadSymConst α k * |x| ^ (-α)` is a critical `(k, 2)`-Hardy
weight. -/
theorem isCriticalHardyWeight_quadSymConst {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hirr : IsIrreducibleKernel α k) :
    IsCriticalHardyWeight k 2 (fun x ↦ quadSymConst α k * |x| ^ (-α)) := by
  rw [show (fun x ↦ quadSymConst α k * |x| ^ (-α)) =
      quadCritHardyWeight α k (quadBalancedParam α k) from
    funext fun x ↦ (quadCritHardyWeight_balanced hα₀ hα₂ hirr x).symm]
  exact isCriticalHardyWeight_quadCritHardyWeight hα₀ hα₂ (quadBalancedParam_pos α k)

/-! ### Corollary 3.12 (`c.La2`): fractional Laplacian ground state and critical weight -/

/-- The one-dimensional fractional Laplacian jump kernel `\mathcal{A}_\alpha \nu_\alpha(x, y)`. -/
noncomputable def fracLapKernel (α : ℝ) : ℝ → ℝ → ℝ≥0∞ :=
  fun x y ↦ ENNReal.ofReal (fracLapConst α) * nuAlpha α x y

/-- Defining formula for `fracLapKernel`. -/
theorem fracLapKernel_def (α x y : ℝ) :
    fracLapKernel α x y = ENNReal.ofReal (fracLapConst α) * nuAlpha α x y := rfl

/-- For `0 < α < 2`, the fractional Laplacian kernel belongs to `K_\alpha`. -/
theorem isHomogKernel_fracLapKernel {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsHomogKernel α (fracLapKernel α) := by
  have : IsHomogKernel α (nuAlpha α) := isHomogKernel_nuAlpha α
  exact isHomogKernel_const_mul (fracLapConst_pos hα₀ hα₂).le

/-- For `0 < α < 2`, the fractional Laplacian kernel is irreducible. -/
theorem isIrreducibleKernel_fracLapKernel {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsIrreducibleKernel α (fracLapKernel α) := by
  intro hred
  have hfalse : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [hred, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    rw [fracLapKernel_def, nuAlpha_of_ne α (by linarith [mem_Ioi.mp hmem] : (-1 : ℝ) ≠ t)] at ht
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (fracLapConst_pos hα₀ hα₂)).ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
        (abs_pos.mpr (by linarith [mem_Ioi.mp hmem] : (-1 : ℝ) - t ≠ 0)) _)).ne' ht
  have h := ae_iff.mp hfalse; simp at h

private lemma toReal_fracLapKernel_of_ne {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    {x y : ℝ} (hxy : x ≠ y) :
    (fracLapKernel α x y).toReal = fracLapConst α * |x - y| ^ (-α - 1) := by
  rw [fracLapKernel_def, nuAlpha_of_ne α hxy, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (fracLapConst_pos hα₀ hα₂).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]

/-- Evaluation of `gammaPlus` for `fracLapKernel α` in terms of `gammaConst`. -/
theorem gammaPlus_fracLapKernel {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (ρ : ℝ) :
    gammaPlus α (fracLapKernel α) ρ = fracLapConst α * (-gammaConst α ρ) := by
  rw [gammaPlus_def, neg_gammaConst_eq_integral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [toReal_fracLapKernel_of_ne hα₀ hα₂ ht.2.ne', abs_of_pos (sub_pos.mpr ht.2)]; ring

/-- Evaluation of `constPlus` at `r = 1` for the fractional Laplacian kernel:
`C_+(\mathcal{A}_\alpha \nu_\alpha, 1, \beta) = \kappa_{-\beta}`. -/
theorem constPlus_fracLapKernel_one {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ₁ : -1 < β) (hβα : β < α) :
    constPlus α (fracLapKernel α) 1 β = kappaDelta α (-β) := by
  have h1 : ∫ t in Ioi (0 : ℝ), (fracLapKernel α 1 (-t)).toReal = fracLapConst α * (1 / α) := by
    rw [← integral_Ioi_one_add_rpow_neg hα₀, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [toReal_fracLapKernel_of_ne hα₀ hα₂ (by linarith [mem_Ioi.mp ht]), sub_neg_eq_add,
      abs_of_pos (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < 1 + t)]
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ β * (fracLapKernel α 1 (-t)).toReal =
      fracLapConst α * ProbabilityTheory.beta (β + 1) (α - β) := by
    rw [← integral_Ioi_rpow_mul_one_add_rpow_neg hβ₁ hβα, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [toReal_fracLapKernel_of_ne hα₀ hα₂ (by linarith [mem_Ioi.mp ht]), sub_neg_eq_add,
      abs_of_pos (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < 1 + t)]; ring
  rw [constPlus_def, gammaPlus_fracLapKernel hα₀ hα₂ β, h1, h2, one_mul,
    ← fracLapConst_mul_neg_gammaConst_add_eq_kappaDelta hα₀ hα₂ hβ₁ hβα]; ring

/-- Evaluation of `constMinus` at `r = 1` for the fractional Laplacian kernel:
`C_-(\mathcal{A}_\alpha \nu_\alpha, 1, \beta) = \kappa_{-\beta}`. -/
theorem constMinus_fracLapKernel_one {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ₁ : -1 < β) (hβα : β < α) :
    constMinus α (fracLapKernel α) 1 β = kappaDelta α (-β) := by
  have hrefl : (fun x y ↦ fracLapKernel α (-x) (-y)) = fracLapKernel α := by
    ext x y; simp [fracLapKernel_def, nuAlpha_neg]
  rw [constMinus_eq_constPlus_reflect, hrefl, inv_one]
  exact constPlus_fracLapKernel_one hα₀ hα₂ hβ₁ hβα

/-- Evaluation of `quadHardyWeight` at `r = 1` for the fractional Laplacian kernel:
`m_{\mathcal{A}_\alpha \nu_\alpha, 1, \beta}(x) = \kappa_{-\beta} |x|^{-\alpha}`. -/
theorem quadHardyWeight_fracLapKernel_one {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ₁ : -1 < β) (hβα : β < α) (x : ℝ) :
    quadHardyWeight α (fracLapKernel α) 1 β x = kappaDelta α (-β) * |x| ^ (-α) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [quadHardyWeight_of_neg α _ one_pos β hx, constMinus_fracLapKernel_one hα₀ hα₂ hβ₁ hβα,
      abs_of_neg hx, mul_comm]
  · rw [quadHardyWeight_zero, abs_zero, Real.zero_rpow (by linarith : -α ≠ 0), mul_zero]
  · rw [quadHardyWeight_of_pos α _ one_pos β hx, constPlus_fracLapKernel_one hα₀ hα₂ hβ₁ hβα,
      abs_of_pos hx, mul_comm]

/-- Classical one-dimensional fractional Laplacian ground state representation: for `0 < α < 2`,
`-1 < β < α`, and measurable `u ∈ L^2(weightMeasure α)`, `quadDirichletForm (fracLapKernel α) u`
splits into `∫ (u x) ^ 2 * (kappaDelta α (-β) * |x| ^ (-α))` plus the nonnegative `|x| ^ β`
remainder form. -/
theorem fracLap_ground_state_representation {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ₁ : -1 < β) (hβα : β < α) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u 2 (weightMeasure α)) :
    (quadDirichletForm (fracLapKernel α) u : EReal) =
      ((∫ x, (u x) ^ 2 * (kappaDelta α (-β) * |x| ^ (-α)) : ℝ) : EReal) +
        ((2⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal ((u x / |x| ^ β - u y / |y| ^ β) ^ 2 * |x| ^ β * |y| ^ β) *
            fracLapKernel α x y : ℝ≥0∞) : EReal) := by
  have : IsHomogKernel α (fracLapKernel α) := isHomogKernel_fracLapKernel hα₀ hα₂
  rw [quad_ground_state_representation (k := fracLapKernel α) hα₀ hα₂ hβ₁ hβα one_pos hu_meas hu]
  congr 1
  · congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [quadHardyWeight_fracLapKernel_one hα₀ hα₂ hβ₁ hβα x]
  · congr 1; congr 1
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    refine lintegral_congr_ae (hne.mono fun x hx ↦ lintegral_congr_ae (hne.mono fun y hy ↦ ?_))
    dsimp only; rw [groundStateBase_one β hx, groundStateBase_one β hy]

/-- For all `0 < α < 2`, `x ↦ kappaDelta α ((1 - α) / 2) * |x| ^ (-α)` is a critical Hardy weight
for `fracLapKernel α` with exponent `2`. -/
theorem isCriticalHardyWeight_fracLap {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsCriticalHardyWeight (fracLapKernel α) 2 (fun x ↦ kappaDelta α ((1 - α) / 2) * |x| ^ (-α)) :=
  by
  have : IsHomogKernel α (fracLapKernel α) := isHomogKernel_fracLapKernel hα₀ hα₂
  rw [show (fun x ↦ kappaDelta α ((1 - α) / 2) * |x| ^ (-α)) =
      quadCritHardyWeight α (fracLapKernel α) 1 from funext fun x ↦ by
    rw [quadCritHardyWeight_def, quadHardyWeight_fracLapKernel_one hα₀ hα₂ (by linarith)
      (by linarith) x, show -((α - 1) / 2) = (1 - α) / 2 by ring]]
  exact isCriticalHardyWeight_quadCritHardyWeight hα₀ hα₂ one_pos

/-- Fractional Laplacian quadratic Hardy inequality: for all `0 < α < 2` and measurable
`u ∈ L^2(weightMeasure α)`,
`∫ (u x) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α)) ≤ quadDirichletForm (fracLapKernel α) u`
in `EReal`. -/
theorem fracLap_hardy_inequality {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 (weightMeasure α)) :
    ((∫ x, (u x) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α)) : ℝ) : EReal) ≤
      (quadDirichletForm (fracLapKernel α) u : EReal) := by
  have hrep := fracLap_ground_state_representation hα₀ hα₂ (β := (α - 1) / 2) (by linarith)
    (by linarith) hu_meas hu
  rw [show -((α - 1) / 2) = (1 - α) / 2 by ring] at hrep; rw [hrep]
  exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)

end Papers.arxiv_2608_24389

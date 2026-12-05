module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Cieszyński, "Nonexistence of universal Fourier summation formulas for the degree below the
Hölder threshold α=1/3", arXiv:2607.23598 (arXiv:2607.23598v1), https://arxiv.org/abs/2607.23598.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2607.23598/README.md. -/

public import PaperLib.Analysis.Sobolev.CircleVmoDegree
public import PaperLib.Analysis.Holder.Periodic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.Analysis.Holder.Algebra

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Circle-Valued Hölder Spaces and Degree Theory on the Unit Circle

Foundational definitions and preliminary estimates for Michal Cieszynski's paper *Nonexistence of
universal Fourier summation formulas for the degree below the Holder threshold $\alpha = 1/3$*
(`main.tex`, `arXiv:2607.23598v1`), built over the canonical
`TauCeti.HolderSpace` Banach space on `AddCircle (2 * π)` with geodesic quotient distance, the
normalized Haar probability measure `AddCircle.haarAddCircle`, and the Brezis--Nirenberg VMO degree
`AddCircle.vmoDegree`.

## Main declarations

* `Papers.«arxiv-2607.23598».dist_le_two_rpow_mul_lipschitz`,
  `Papers.«arxiv-2607.23598».nnHolderNorm_le_two_rpow_mul_lipschitz`: pointwise and global
  Lipschitz-to-Hölder interpolation `[u]_{C^{0,α}} ≤ 2^{1 - α} ‖u‖_∞^{1 - α} L^α` (`0 ≤ α ≤ 1`).
* `Papers.«arxiv-2607.23598».nnHolderNorm_mul_sub_one_le`,
  `Papers.«arxiv-2607.23598».norm_mul_sub_left_le`: Hölder multiplication bounds
  `[F (G - 1)]_{C^{0,α}} ≤ [G - 1]_{C^{0,α}} + ‖G - 1‖_∞ [F]_{C^{0,α}}` for `‖F‖_∞ ≤ 1`.
* `Papers.«arxiv-2607.23598».lipschitzWith_lift_of_periodic`,
  `Papers.«arxiv-2607.23598».lipschitzWith_fourier`: Lipschitz descent of periodic functions and
  Lipschitz regularity of Fourier characters on `AddCircle (2 * π)`.
* `Papers.«arxiv-2607.23598».circleHolderSet`,
  `Papers.«arxiv-2607.23598».isClosed_circleHolderSet`,
  `Papers.«arxiv-2607.23598».CircleHolder`,
  `Papers.«arxiv-2607.23598».CircleHolder.instCompleteSpace`,
  `Papers.«arxiv-2607.23598».CircleHolder.instBaireSpace`: the complete Baire metric space
  `C^{0,α}(S¹; S¹)` of unimodular Hölder maps on `AddCircle (2 * π)`.
* `Papers.«arxiv-2607.23598».CircleHolder.toCircleMap`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_eq_vmoDegree`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_one`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_mul`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_star`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_fourier`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_fourier_mul`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_eq_of_dist_lt`,
  `Papers.«arxiv-2607.23598».CircleHolder.continuous_deg`,
  `Papers.«arxiv-2607.23598».CircleHolder.dist_star_one`,
  `Papers.«arxiv-2607.23598».CircleHolder.translate`,
  `Papers.«arxiv-2607.23598».CircleHolder.dist_translate_one`,
  `Papers.«arxiv-2607.23598».CircleHolder.deg_translate`: continuous circle lift, degree
  identities, symmetries, and local constancy on `CircleHolder α`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.23598v1`), Section 2:
* `C^{0,α}(S¹; C)`, `C^{0,α}(S¹; S¹)`, and completeness of `C^{0,α}(S¹; S¹)`:
  `circleHolderSet`, `isClosed_circleHolderSet`, `CircleHolder`,
  `CircleHolder.instCompleteSpace`, `CircleHolder.instBaireSpace`.
* Degree identities (`eq:degree-identities`) and local constancy:
  `CircleHolder.deg_mul`, `CircleHolder.deg_star`, `CircleHolder.deg_fourier_mul`,
  `CircleHolder.deg_one`, `CircleHolder.deg_eq_of_dist_lt`, `CircleHolder.continuous_deg`.
* Multiplication estimate (`eq:multiplication`):
  `nnHolderNorm_mul_sub_one_le`, `norm_mul_sub_left_le`, `CircleHolder.norm_mul_sub_left_le`.
* Pointwise and global Lipschitz-to-Hölder interpolation (`eq:pointwise-interpolation`,
  `eq:holder-interpolation`):
  `dist_le_two_rpow_mul_lipschitz`, `nnHolderNorm_le_two_rpow_mul_lipschitz`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23598

open AddCircle Filter MeasureTheory Metric Set TauCeti.HolderSpace Topology
open scoped BoundedContinuousFunction ComplexConjugate NNReal

/-! ### 1. Hölder Interpolation and Multiplication Estimates -/

section Interpolation

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

/-- **Pointwise Lipschitz-to-Hölder interpolation (`\eqref{eq:pointwise-interpolation}`).** If
`‖f x‖ ≤ M` (`0 ≤ M`) everywhere and `f` is `L`-Lipschitz, then for `0 ≤ α ≤ 1`,
`dist (f x) (f y) ≤ 2^(1 - α) * M^(1 - α) * (L * dist x y)^α`. -/
theorem dist_le_two_rpow_mul_lipschitz {α L : ℝ≥0} (hα : α ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    {f : X → E} (hM : ∀ x, ‖f x‖ ≤ M) (hL : LipschitzWith L f) (x y : X) :
    dist (f x) (f y) ≤
      2 ^ (1 - (α : ℝ)) * M ^ (1 - (α : ℝ)) * ((L : ℝ) * dist x y) ^ (α : ℝ) := by
  have h1α : (0 : ℝ) ≤ 1 - (α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hα)
  have hbound : dist (f x) (f y) ≤ 2 * M := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hM x, hM y])
  have hlip : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y
  rcases eq_or_lt_of_le (dist_nonneg (x := f x) (y := f y)) with hd0 | hdpos
  · rw [← hd0]
    positivity
  · rw [show dist (f x) (f y) =
        dist (f x) (f y) ^ (1 - (α : ℝ)) * dist (f x) (f y) ^ (α : ℝ) by
      rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]]
    calc
      dist (f x) (f y) ^ (1 - (α : ℝ)) * dist (f x) (f y) ^ (α : ℝ)
          ≤ (2 * M) ^ (1 - (α : ℝ)) * ((L : ℝ) * dist x y) ^ (α : ℝ) := by gcongr
      _ = 2 ^ (1 - (α : ℝ)) * M ^ (1 - (α : ℝ)) * ((L : ℝ) * dist x y) ^ (α : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hM0]

/-- **Lipschitz-to-Hölder seminorm interpolation (`\eqref{eq:holder-interpolation}`):**
`[f]_α ≤ 2^(1 - α) * M^(1 - α) * L^α` for `α ≤ 1`, `0 ≤ M`, `∀ x, ‖f x‖ ≤ M`, and
`LipschitzWith L f`. -/
theorem nnHolderNorm_le_two_rpow_mul_lipschitz {α L : ℝ≥0} (hα : α ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    {f : X → E} (hM : ∀ x, ‖f x‖ ≤ M) (hL : LipschitzWith L f) :
    (nnHolderNorm α f : ℝ) ≤
      2 ^ (1 - (α : ℝ)) * M ^ (1 - (α : ℝ)) * (L : ℝ) ^ (α : ℝ) := by
  have h := TauCeti.nnHolderNorm_le_of_lipschitzWith hα hM0 hM hL
  rwa [Real.mul_rpow (by norm_num) hM0] at h

end Interpolation

section Multiplication

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X] [NormedRing A] [NormedAlgebra ℝ A]

/-- Subtracting a constant preserves the global Hölder seminorm of a `HolderSpace` element. -/
@[simp]
theorem nnHolderNorm_sub_const (G : TauCeti.HolderSpace α X A) (c : A) :
    nnHolderNorm α (fun x ↦ G x - c) = nnHolderNorm α (G : X → A) := by
  have hiff (K : ℝ≥0) :
      HolderWith K α (fun x ↦ G x - c) ↔ HolderWith K α (G : X → A) := by
    refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
    · simpa [eDist_eq_eNorm_sub, sub_sub_sub_cancel_right] using h x y
    · simpa [eDist_eq_eNorm_sub, sub_sub_sub_cancel_right] using h x y
  exact le_antisymm
    ((hiff _).mpr G.holderWith |>.nnholderNorm_le)
    ((hiff _).mp (((hiff _).mpr G.holderWith).memHolder.holderWith) |>.nnholderNorm_le)

/-- **Hölder multiplication estimate (`\eqref{eq:multiplication}`):** if `‖F x‖ ≤ 1` everywhere,
then `[F * (G - 1)]_α ≤ [G - 1]_α + ‖G - 1‖_∞ * [F]_α`. -/
theorem nnHolderNorm_mul_sub_one_le (F G : TauCeti.HolderSpace α X A) (hF : ∀ x, ‖F x‖ ≤ 1) :
    (nnHolderNorm α ((F * (G - 1) : TauCeti.HolderSpace α X A) : X → A) : ℝ) ≤
      (nnHolderNorm α ((G - 1 : TauCeti.HolderSpace α X A) : X → A) : ℝ) +
        ‖(G - 1).toBoundedContinuousFunction‖ *
          (nnHolderNorm α (F : X → A) : ℝ) := by
  set M : ℝ≥0 := ‖(G - 1).toBoundedContinuousFunction‖₊
  set K : ℝ≥0 :=
    nnHolderNorm α ((G - 1 : TauCeti.HolderSpace α X A) : X → A) +
      M * nnHolderNorm α (F : X → A)
  have hH : HolderWith K α ((F * (G - 1) : TauCeti.HolderSpace α X A) : X → A) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    have hsplit : F x * (G x - 1) - F y * (G y - 1) =
        F x * ((G - 1) x - (G - 1) y) + (F x - F y) * (G y - 1) := by
      simp only [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.one_apply]
      noncomm_ring
    have hG_dist : ‖(G - 1) x - (G - 1) y‖ ≤
        (nnHolderNorm α ((G - 1 : TauCeti.HolderSpace α X A) : X → A) : ℝ) *
          dist x y ^ (α : ℝ) := by
      rw [← dist_eq_norm]
      exact (G - 1).holderWith.dist_le x y
    have hF_dist : ‖F x - F y‖ ≤
        (nnHolderNorm α (F : X → A) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [← dist_eq_norm]
      exact F.holderWith.dist_le x y
    have hGy : ‖G y - 1‖ ≤ (M : ℝ) := by
      simpa only [M, coe_nnNorm, toBoundedContinuousFunction_apply,
        TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.one_apply] using
        (G - 1).toBoundedContinuousFunction.norm_coe_le_norm y
    rw [dist_eq_norm]
    simp only [TauCeti.HolderSpace.mul_apply, TauCeti.HolderSpace.sub_apply,
      TauCeti.HolderSpace.one_apply]
    rw [hsplit]
    calc
      ‖F x * ((G - 1) x - (G - 1) y) + (F x - F y) * (G y - 1)‖
          ≤ ‖F x‖ * ‖(G - 1) x - (G - 1) y‖ + ‖F x - F y‖ * ‖G y - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ((nnHolderNorm α ((G - 1 : TauCeti.HolderSpace α X A) : X → A) : ℝ) *
            dist x y ^ (α : ℝ)) +
          ((nnHolderNorm α (F : X → A) : ℝ) * dist x y ^ (α : ℝ)) * (M : ℝ) :=
        add_le_add
          (mul_le_mul (hF x) hG_dist (norm_nonneg _) zero_le_one)
          (mul_le_mul hF_dist hGy (norm_nonneg _)
            (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)))
      _ = (K : ℝ) * dist x y ^ (α : ℝ) := by
          simp only [K, NNReal.coe_add, NNReal.coe_mul]
          ring
  exact_mod_cast hH.nnholderNorm_le

/-- **Norm bound for perturbations `F * G - F`:** if `‖F x‖ ≤ 1` everywhere, then
`‖F * G - F‖ ≤ (1 + [F]_α) * ‖G - 1‖`. -/
theorem norm_mul_sub_left_le (F G : TauCeti.HolderSpace α X A) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖F * G - F‖ ≤ (1 + (nnHolderNorm α (F : X → A) : ℝ)) * ‖G - 1‖ := by
  have hfac : F * G - F = F * (G - 1) := by rw [mul_sub, mul_one]
  rw [hfac, norm_def]
  have hsup : ‖(F * (G - 1)).toBoundedContinuousFunction‖ ≤
      ‖(G - 1).toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    rw [toBoundedContinuousFunction_apply, TauCeti.HolderSpace.mul_apply]
    calc
      ‖F x * (G - 1) x‖ ≤ ‖F x‖ * ‖(G - 1) x‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(G - 1).toBoundedContinuousFunction‖ := by
          refine mul_le_mul (hF x) ?_ (norm_nonneg _) zero_le_one
          simpa only [toBoundedContinuousFunction_apply] using
            (G - 1).toBoundedContinuousFunction.norm_coe_le_norm x
      _ = ‖(G - 1).toBoundedContinuousFunction‖ := one_mul _
  have hsemi := nnHolderNorm_mul_sub_one_le F G hF
  have hle : ‖(G - 1).toBoundedContinuousFunction‖ ≤ ‖G - 1‖ :=
    norm_toBoundedContinuousFunction_le (G - 1)
  have hF_nn : 0 ≤ (nnHolderNorm α (F : X → A) : ℝ) := NNReal.coe_nonneg _
  calc
    ‖(F * (G - 1)).toBoundedContinuousFunction‖ +
        (nnHolderNorm α
          ((F * (G - 1)).toBoundedContinuousFunction : X → A) : ℝ)
        ≤ ‖(G - 1).toBoundedContinuousFunction‖ +
          ((nnHolderNorm α ((G - 1 : TauCeti.HolderSpace α X A) : X → A) : ℝ) +
            ‖(G - 1).toBoundedContinuousFunction‖ *
              (nnHolderNorm α (F : X → A) : ℝ)) := by
          rw [coe_toBoundedContinuousFunction]
          exact add_le_add hsup hsemi
    _ = ‖G - 1‖ + ‖(G - 1).toBoundedContinuousFunction‖ *
          (nnHolderNorm α (F : X → A) : ℝ) := by
          rw [norm_def (G - 1), coe_toBoundedContinuousFunction]
          ring
    _ ≤ ‖G - 1‖ + ‖G - 1‖ * (nnHolderNorm α (F : X → A) : ℝ) := by gcongr
    _ = (1 + (nnHolderNorm α (F : X → A) : ℝ)) * ‖G - 1‖ := by ring

end Multiplication

/-! ### 2. `AddCircle (2 * π)` Geometry, `CircleHolder`, and Degree Theory -/

/-- Canonical `Fact (0 < 2 * π)` instance scoped to `Papers.«arxiv-2607.23598»`. -/
scoped instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section LipschitzHelpers

/-- A `T`-periodic `L`-Lipschitz function on `ℝ` descends to an `L`-Lipschitz function on
`AddCircle T` when `0 < T`. -/
theorem lipschitzWith_lift_of_periodic {T : ℝ} [hT : Fact (0 < T)] {E : Type*} [PseudoMetricSpace E]
    {L : ℝ≥0} {u : ℝ → E} (hu : Function.Periodic u T) (hL : LipschitzWith L u) :
    LipschitzWith L hu.lift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  induction y using QuotientAddGroup.induction_on with
  | H t₀ =>
    let s : ℝ := equivIoc T (-(T / 2)) (x - (t₀ : AddCircle T))
    have hs_mem : s ∈ Set.Ioc (-(T / 2)) (-(T / 2) + T) :=
      (equivIoc T (-(T / 2)) (x - (t₀ : AddCircle T))).2
    have hs_coe : (s : AddCircle T) = x - (t₀ : AddCircle T) :=
      (equivIoc T (-(T / 2))).symm_apply_apply (x - (t₀ : AddCircle T))
    have hs_abs : |s| ≤ |T| / 2 := by
      rw [abs_of_pos hT.out, abs_le]
      exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hx : x = ((t₀ + s : ℝ) : AddCircle T) := by
      rw [coe_add, hs_coe, add_sub_cancel]
    have hdist : dist x (t₀ : AddCircle T) = |s| := by
      rw [dist_eq_norm, ← hs_coe, (norm_coe_eq_abs_iff T hT.out.ne').mpr hs_abs]
    rw [hx, hu.lift_coe, hu.lift_coe, ← hx, hdist]
    calc
      dist (u (t₀ + s)) (u t₀) ≤ (L : ℝ) * dist (t₀ + s) t₀ := hL.dist_le_mul (t₀ + s) t₀
      _ = (L : ℝ) * |s| := by rw [Real.dist_eq, add_sub_cancel_left]

/-- Every Fourier character `fourier n` on `AddCircle (2 * π)` is `|n|`-Lipschitz with respect to
the quotient geodesic metric. -/
theorem lipschitzWith_fourier (n : ℤ) :
    LipschitzWith n.natAbs (_root_.fourier (T := 2 * Real.pi) n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let t : ℝ := equivIoc (2 * Real.pi) (-Real.pi) (x - y)
  have ht_mem : t ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (equivIoc (2 * Real.pi) (-Real.pi) (x - y)).2
  have ht_coe : (t : AddCircle (2 * Real.pi)) = x - y :=
    (equivIoc (2 * Real.pi) (-Real.pi)).symm_apply_apply (x - y)
  have ht_abs : |t| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, abs_le]
    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hdist : dist x y = |t| := by
    rw [dist_eq_norm, ← ht_coe, (norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr ht_abs]
  have hx : x = y + (t : AddCircle (2 * Real.pi)) := by rw [ht_coe, add_sub_cancel]
  have hmul : _root_.fourier (T := 2 * Real.pi) n x =
      _root_.fourier (T := 2 * Real.pi) n y *
        _root_.fourier (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi)) := by
    rw [hx, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul, ← fourier_apply,
      ← fourier_apply]
  have hexp : _root_.fourier (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  rw [dist_eq_norm, hmul,
    show _root_.fourier n y * _root_.fourier n (t : AddCircle (2 * Real.pi)) -
        _root_.fourier n y =
      _root_.fourier n y * (_root_.fourier n (t : AddCircle (2 * Real.pi)) - 1) by ring,
    norm_mul, fourier_apply, Circle.norm_coe, one_mul, hexp]
  calc
    ‖Complex.exp (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) - 1‖
        ≤ ‖(n : ℝ) * t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = (n.natAbs : ℝ) * dist x y := by
        rw [Real.norm_eq_abs, abs_mul, hdist, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

end LipschitzHelpers

section CircleHolderSpace

/-- The subset of unimodular (unit-circle-valued) maps in
`TauCeti.HolderSpace α (AddCircle (2 * π)) ℂ`. -/
def circleHolderSet (α : ℝ≥0) :
    Set (TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :=
  {f | ∀ x : AddCircle (2 * Real.pi), ‖f x‖ = 1}

/-- Definitional unfolding of `circleHolderSet`. -/
theorem circleHolderSet_def (α : ℝ≥0) :
    circleHolderSet α = {f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ |
      ∀ x : AddCircle (2 * Real.pi), ‖f x‖ = 1} := by rfl

@[simp, grind =]
theorem mem_circleHolderSet_iff {α : ℝ≥0}
    {f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ} :
    f ∈ circleHolderSet α ↔ ∀ x : AddCircle (2 * Real.pi), ‖f x‖ = 1 := Iff.rfl

/-- `circleHolderSet α` is closed in `TauCeti.HolderSpace α (AddCircle (2 * π)) ℂ`. -/
theorem isClosed_circleHolderSet (α : ℝ≥0) : IsClosed (circleHolderSet α) := by
  have heq : circleHolderSet α = ⋂ x : AddCircle (2 * Real.pi),
      (fun f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ ↦
        ‖evalCLM x f‖) ⁻¹' {1} := by
    ext f
    simp [circleHolderSet_def, evalCLM_apply]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_singleton.preimage
    (continuous_norm.comp (evalCLM x).continuous)

/-- The space `C^{0,α}(S¹; S¹)` of unimodular `α`-Hölder functions on `AddCircle (2 * π)`,
realized as the closed metric subspace of maps in `TauCeti.HolderSpace α (AddCircle (2 * π)) ℂ`
taking values of norm `1`. -/
@[expose] def CircleHolder (α : ℝ≥0) : Type :=
  {f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ // ∀ x, ‖f x‖ = 1}

namespace CircleHolder

variable {α : ℝ≥0}

/-- Constructor for `CircleHolder α` from a `HolderSpace` element taking values on `S¹`. -/
@[expose] def mk (f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    CircleHolder α := ⟨f, hf⟩

/-- The underlying element of `TauCeti.HolderSpace α (AddCircle (2 * π)) ℂ`. -/
@[expose] def toHolder (f : CircleHolder α) :
    TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ := f.1

instance instCoeFun : CoeFun (CircleHolder α) fun _ ↦ AddCircle (2 * Real.pi) → ℂ :=
  ⟨fun f ↦ f.toHolder⟩

/-- Extensionality for `CircleHolder α` by pointwise equality. -/
@[ext]
theorem ext {f g : CircleHolder α} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (TauCeti.HolderSpace.ext h)

/-- `toHolder` is injective on `CircleHolder α`. -/
theorem toHolder_injective : Function.Injective (toHolder (α := α)) :=
  fun _ _ h ↦ Subtype.ext h

@[simp, grind =]
theorem coe_toHolder (f : CircleHolder α) (x : AddCircle (2 * Real.pi)) : f.toHolder x = f x := rfl

@[simp, grind =]
theorem mk_apply (f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (x : AddCircle (2 * Real.pi)) : mk f hf x = f x := rfl

@[simp]
theorem toHolder_mk (f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ)
    (hf : ∀ x, ‖f x‖ = 1) : (mk f hf).toHolder = f := rfl

/-- Every `f : CircleHolder α` takes values of modulus `1` everywhere. -/
theorem norm_apply (f : CircleHolder α) (x : AddCircle (2 * Real.pi)) : ‖f x‖ = 1 := f.2 x

/-- Every `f : CircleHolder α` is continuous on `AddCircle (2 * π)`. -/
theorem continuous (f : CircleHolder α) : Continuous (f : AddCircle (2 * Real.pi) → ℂ) :=
  f.toHolder.continuous

/-- Every `f : CircleHolder α` is circle-valued almost everywhere with respect to
`haarAddCircle`. -/
theorem isCircleValuedAE (f : CircleHolder α) :
    IsCircleValuedAE (2 * Real.pi) (f : AddCircle (2 * Real.pi) → ℂ) :=
  isCircleValuedAE_iff.mpr (ae_of_all _ f.norm_apply)

/-- Every `f : CircleHolder α` belongs to `TauCeti.MemVMO` with respect to `haarAddCircle`. -/
theorem memVMO (f : CircleHolder α) :
    TauCeti.MemVMO (f : AddCircle (2 * Real.pi) → ℂ) haarAddCircle :=
  memVMO_of_continuous f.continuous

/-- Every `f : CircleHolder α` is square-integrable with respect to `haarAddCircle`. -/
theorem memLp_two (f : CircleHolder α) :
    MeasureTheory.MemLp (f : AddCircle (2 * Real.pi) → ℂ) 2 haarAddCircle :=
  (f.isCircleValuedAE.memLp_top f.continuous.aestronglyMeasurable).mono_exponent le_top

/-- Subspace metric structure on `CircleHolder α` inherited from `TauCeti.HolderSpace`. -/
instance instMetricSpace : MetricSpace (CircleHolder α) :=
  Subtype.metricSpace

@[simp, grind =]
theorem dist_eq (f g : CircleHolder α) : dist f g = dist f.toHolder g.toHolder := rfl

/-- Distance on `CircleHolder α` is the `C^{0,α}` norm of the difference. -/
theorem dist_eq_norm (f g : CircleHolder α) : dist f g = ‖f.toHolder - g.toHolder‖ :=
  _root_.dist_eq_norm f.toHolder g.toHolder

/-- Pointwise values of `f, g : CircleHolder α` differ by at most `dist f g`. -/
theorem norm_sub_le_dist (f g : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    ‖f x - g x‖ ≤ dist f g := by
  rw [dist_eq_norm]
  exact (f.toHolder - g.toHolder).norm_apply_le x

/-- `CircleHolder α` is a complete metric space, as a closed subspace of the Banach space
`TauCeti.HolderSpace α (AddCircle (2 * π)) ℂ`. -/
instance instCompleteSpace : CompleteSpace (CircleHolder α) := by
  change CompleteSpace (circleHolderSet α)
  exact (isClosed_circleHolderSet α).completeSpace_coe

/-- By the Baire category theorem, `CircleHolder α` is a Baire space. -/
instance instBaireSpace : BaireSpace (CircleHolder α) :=
  BaireSpace.of_completelyPseudoMetrizable

instance instOne : One (CircleHolder α) :=
  ⟨mk 1 fun x ↦ by simp⟩

instance instMul : Mul (CircleHolder α) :=
  ⟨fun f g ↦ mk (f.toHolder * g.toHolder) fun x ↦ by
    simp [f.norm_apply x, g.norm_apply x]⟩

instance instStar : Star (CircleHolder α) :=
  ⟨fun f ↦ mk (compLeftL Complex.conjCLE.toContinuousLinearMap f.toHolder)
    fun x ↦ by
      simp [compLeftL_apply, f.norm_apply x]⟩

instance instInv : Inv (CircleHolder α) :=
  ⟨fun f ↦ star f⟩

instance instDiv : Div (CircleHolder α) :=
  ⟨fun f g ↦ f * g⁻¹⟩

@[simp, grind =]
theorem one_apply (x : AddCircle (2 * Real.pi)) : (1 : CircleHolder α) x = 1 := by
  change (1 : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) x = 1
  exact TauCeti.HolderSpace.one_apply x

@[simp, grind =]
theorem mul_apply (f g : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    (f * g) x = f x * g x := by
  change (f.toHolder * g.toHolder) x = f.toHolder x * g.toHolder x
  exact TauCeti.HolderSpace.mul_apply f.toHolder g.toHolder x

@[simp, grind =]
theorem star_apply (f : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    (star f) x = conj (f x) :=
  compLeftL_apply Complex.conjCLE.toContinuousLinearMap f.toHolder x

@[simp, grind =]
theorem inv_apply (f : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    f⁻¹ x = (f x)⁻¹ := by
  change (star f) x = (f x)⁻¹
  rw [star_apply, Complex.inv_def, Complex.normSq_eq_norm_sq, f.norm_apply x]
  simp

@[simp, grind =]
theorem div_apply (f g : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    (f / g) x = f x / g x := by
  change (f * g⁻¹) x = f x / g x
  rw [mul_apply, inv_apply, div_eq_mul_inv]

theorem toHolder_one : (1 : CircleHolder α).toHolder = 1 := rfl

theorem toHolder_mul (f g : CircleHolder α) : (f * g).toHolder = f.toHolder * g.toHolder := rfl

/-- Pointwise inversion in `CircleHolder α` equals complex conjugation `star`. -/
theorem inv_eq_star (f : CircleHolder α) : f⁻¹ = star f := rfl

instance instCommGroup : CommGroup (CircleHolder α) where
  mul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  one_mul _ := ext fun _ ↦ by simp
  mul_one _ := ext fun _ ↦ by simp
  mul_comm _ _ := ext fun _ ↦ by simp [mul_comm]
  inv_mul_cancel f := ext fun x ↦ by
    simp only [mul_apply, inv_apply, one_apply]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [f.norm_apply x]; norm_num))
  div_eq_mul_inv _ _ := rfl

instance instInvolutiveStar : InvolutiveStar (CircleHolder α) where
  star_involutive f := ext fun x ↦ by simp

/-- **Multiplication estimate in `CircleHolder α`:**
`dist (f * g) f ≤ (1 + [f]_α) * dist g 1`. -/
theorem norm_mul_sub_left_le (f g : CircleHolder α) :
    dist (f * g) f ≤
      (1 + (nnHolderNorm α (f.toHolder : AddCircle (2 * Real.pi) → ℂ) : ℝ)) *
        dist g 1 := by
  rw [dist_eq_norm, dist_eq_norm, toHolder_mul, toHolder_one]
  exact Papers.arxiv_2607_23598.norm_mul_sub_left_le f.toHolder g.toHolder
    fun x ↦ (f.norm_apply x).le

/-- The `n`-th Fourier character `x ↦ fourier n x` inside `CircleHolder α` for `α ≤ 1`. -/
def fourier (hα : α ≤ 1) (n : ℤ) : CircleHolder α :=
  mk (ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (_root_.fourier n)
      (_root_.fourier n).continuous 1 fun x ↦ by
        rw [fourier_apply, Circle.norm_coe])
    (by
      have h := TauCeti.holderWith_of_lipschitzWith hα zero_le_one
        (fun x ↦ by rw [fourier_apply, Circle.norm_coe]) (lipschitzWith_fourier n)
      simpa using h.memHolder))
    fun x ↦ by
      change ‖ofBoundedContinuousFunction
          (BoundedContinuousFunction.ofNormedAddCommGroup (_root_.fourier n)
            (_root_.fourier n).continuous 1 _) _ x‖ = 1
      rw [ofBoundedContinuousFunction_apply]
      change ‖_root_.fourier n x‖ = 1
      rw [fourier_apply, Circle.norm_coe]

@[simp, grind =]
theorem fourier_apply (hα : α ≤ 1) (n : ℤ) (x : AddCircle (2 * Real.pi)) :
    fourier hα n x = _root_.fourier n x := by
  change ofBoundedContinuousFunction _ _ x = _root_.fourier n x
  rw [ofBoundedContinuousFunction_apply]
  rfl

/-- Bundled continuous map `C(AddCircle (2 * π), Circle)` associated to `f : CircleHolder α`. -/
def toCircleMap (f : CircleHolder α) : C(AddCircle (2 * Real.pi), Circle) where
  toFun x := ⟨f x, mem_sphere_zero_iff_norm.mpr (f.norm_apply x)⟩
  continuous_toFun := f.continuous.subtype_mk _

/-- Definitional unfolding of `CircleHolder.toCircleMap`. -/
theorem toCircleMap_def (f : CircleHolder α) :
    f.toCircleMap =
      ⟨fun x ↦ ⟨f x, mem_sphere_zero_iff_norm.mpr (f.norm_apply x)⟩,
        f.continuous.subtype_mk _⟩ := by rfl

theorem toCircleMap_apply (f : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    f.toCircleMap x = ⟨f x, mem_sphere_zero_iff_norm.mpr (f.norm_apply x)⟩ := by rfl

@[simp, grind =]
theorem coe_toCircleMap_apply (f : CircleHolder α) (x : AddCircle (2 * Real.pi)) :
    (f.toCircleMap x : ℂ) = f x := by rfl

@[simp]
theorem toCircleMap_one : (1 : CircleHolder α).toCircleMap = 1 := by
  ext x
  rw [coe_toCircleMap_apply, one_apply]
  rfl

@[simp]
theorem toCircleMap_mul (f g : CircleHolder α) :
    (f * g).toCircleMap = f.toCircleMap * g.toCircleMap := by
  ext x
  rw [coe_toCircleMap_apply, mul_apply, ContinuousMap.mul_apply, Circle.coe_mul,
    coe_toCircleMap_apply, coe_toCircleMap_apply]

@[simp]
theorem toCircleMap_star (f : CircleHolder α) :
    (star f).toCircleMap = f.toCircleMap⁻¹ := by
  ext x
  rw [coe_toCircleMap_apply, star_apply, ContinuousMap.inv_apply, Circle.coe_inv_eq_conj,
    coe_toCircleMap_apply]

@[simp]
theorem toCircleMap_inv (f : CircleHolder α) :
    f⁻¹.toCircleMap = f.toCircleMap⁻¹ :=
  toCircleMap_star f

@[simp]
theorem toCircleMap_fourier (hα : α ≤ 1) (n : ℤ) :
    (fourier hα n).toCircleMap = fourierCircle n := by
  ext x
  rw [coe_toCircleMap_apply, fourier_apply, coe_fourierCircle_apply]

/-- Topological winding degree of `f : CircleHolder α`, defined via `AddCircle.circleMapDegree`. -/
def deg (f : CircleHolder α) : ℤ :=
  circleMapDegree f.toCircleMap

/-- Definitional unfolding of `CircleHolder.deg`. -/
theorem deg_def (f : CircleHolder α) : f.deg = circleMapDegree f.toCircleMap := by rfl

/-- On `CircleHolder α`, `deg` coincides with the Brezis--Nirenberg VMO degree. -/
theorem deg_eq_vmoDegree (f : CircleHolder α) :
    f.deg = vmoDegree (f : AddCircle (2 * Real.pi) → ℂ) := by
  have heq : (f : AddCircle (2 * Real.pi) → ℂ) = fun x ↦ (f.toCircleMap x : ℂ) :=
    funext fun x ↦ (coe_toCircleMap_apply f x).symm
  rw [deg_def, heq, vmoDegree_eq_circleMapDegree_of_continuous]

@[simp]
theorem deg_one : (1 : CircleHolder α).deg = 0 := by
  rw [deg_def, toCircleMap_one, circleMapDegree_one]

@[simp]
theorem deg_mul (f g : CircleHolder α) : (f * g).deg = f.deg + g.deg := by
  rw [deg_def, deg_def, deg_def, toCircleMap_mul, circleMapDegree_mul]

@[simp]
theorem deg_star (f : CircleHolder α) : (star f).deg = -f.deg := by
  rw [deg_def, deg_def, toCircleMap_star, circleMapDegree_inv]

@[simp]
theorem deg_inv (f : CircleHolder α) : f⁻¹.deg = -f.deg :=
  deg_star f

@[simp]
theorem deg_div (f g : CircleHolder α) : (f / g).deg = f.deg - g.deg := by
  rw [div_eq_mul_inv, deg_mul, deg_inv, sub_eq_add_neg]

@[simp]
theorem deg_fourier (hα : α ≤ 1) (n : ℤ) : (fourier hα n).deg = n := by
  rw [deg_def, toCircleMap_fourier, circleMapDegree_fourierCircle]

theorem deg_fourier_mul (hα : α ≤ 1) (n : ℤ) (f : CircleHolder α) :
    (fourier hα n * f).deg = n + f.deg := by
  rw [deg_mul, deg_fourier]

/-- **Local constancy of `deg` on `CircleHolder α`:** maps at distance `< 2` have equal degree. -/
theorem deg_eq_of_dist_lt {f g : CircleHolder α} (h : dist g f < 2) : g.deg = f.deg := by
  rw [deg_def, deg_def]
  refine circleMapDegree_eq_of_forall_ne_neg fun x hneg ↦ ?_
  have hnorm : ‖g x - f x‖ < 2 := (norm_sub_le_dist g f x).trans_lt h
  have hneg' : g x = -f x := by
    simpa only [Circle.coe_neg, coe_toCircleMap_apply] using
      congrArg (fun z : Circle ↦ (z : ℂ)) hneg
  rw [hneg', show -f x - f x = (-2 : ℂ) * f x by ring, norm_mul, f.norm_apply x, mul_one] at hnorm
  norm_num at hnorm

/-- The degree map `CircleHolder α → ℤ` is continuous (for the discrete topology on `ℤ`). -/
theorem continuous_deg : Continuous (deg (α := α)) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨2, zero_lt_two, fun g hg ↦ ?_⟩
  rwa [deg_eq_of_dist_lt hg, dist_self]

/-- The degree map `CircleHolder α → ℤ` is locally constant. -/
theorem isLocallyConstant_deg : IsLocallyConstant (deg (α := α)) :=
  (IsLocallyConstant.iff_continuous (deg (α := α))).mpr continuous_deg

/-- Complex conjugation preserves the `C^{0,α}` distance to `1`. -/
theorem dist_star_one (f : CircleHolder α) : dist (star f) 1 = dist f 1 := by
  have hle (g : CircleHolder α) : dist (star g) 1 ≤ dist g 1 := by
    rw [dist_eq_norm, dist_eq_norm, toHolder_one]
    have hL : (star g).toHolder - 1 =
        compLeftL Complex.conjCLE.toContinuousLinearMap (g.toHolder - 1) := by
      ext x
      simp [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.one_apply,
        compLeftL_apply, coe_toHolder]
    rw [hL]
    have hconj : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
    exact ((compLeftL (α := α) (X := AddCircle (2 * Real.pi))
      Complex.conjCLE.toContinuousLinearMap).le_opNorm (g.toHolder - 1)).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_compLeftL_le _).trans hconj))
  refine le_antisymm (hle f) ?_
  simpa using hle (star f)

private lemma lipschitzWith_add_right (θ : AddCircle (2 * Real.pi)) :
    LipschitzWith 1 (fun x : AddCircle (2 * Real.pi) ↦ x + θ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, _root_.dist_eq_norm, _root_.dist_eq_norm,
      add_sub_add_right_eq_sub]

/-- Rotation (additive translation by `θ` on `AddCircle (2 * π)`) on `CircleHolder α`. -/
def translate (θ : AddCircle (2 * Real.pi)) (f : CircleHolder α) : CircleHolder α :=
  mk (compLipschitzL (fun x ↦ x + θ) (lipschitzWith_add_right θ) f.toHolder)
    fun x ↦ by
      rw [compLipschitzL_apply, coe_toHolder]
      exact f.norm_apply (x + θ)

@[simp, grind =]
theorem translate_apply (θ : AddCircle (2 * Real.pi)) (f : CircleHolder α)
    (x : AddCircle (2 * Real.pi)) : f.translate θ x = f (x + θ) := by
  change compLipschitzL _ _ f.toHolder x = f (x + θ)
  rw [compLipschitzL_apply, coe_toHolder]

/-- Additive translation preserves the `C^{0,α}` distance to `1`. -/
theorem dist_translate_one (θ : AddCircle (2 * Real.pi)) (f : CircleHolder α) :
    dist (f.translate θ) 1 = dist f 1 := by
  have hle (ϑ : AddCircle (2 * Real.pi)) (g : CircleHolder α) :
      dist (g.translate ϑ) 1 ≤ dist g 1 := by
    rw [dist_eq_norm, dist_eq_norm, toHolder_one]
    have hL : (g.translate ϑ).toHolder - 1 =
        compLipschitzL (fun x ↦ x + ϑ) (lipschitzWith_add_right ϑ) (g.toHolder - 1) := by
      ext x
      simp [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.one_apply,
        compLipschitzL_apply, coe_toHolder, translate_apply]
    rw [hL]
    exact ((compLipschitzL (α := α) (Y := ℂ)
      (fun x ↦ x + ϑ) (lipschitzWith_add_right ϑ)).le_opNorm (g.toHolder - 1)).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (norm_compLipschitzL_le_one _))
  refine le_antisymm (hle θ f) ?_
  have hback : (f.translate θ).translate (-θ) = f := by ext x; simp
  conv_lhs => rw [← hback]
  exact hle (-θ) (f.translate θ)

/-- Additive translation preserves the winding degree on `CircleHolder α`. -/
theorem deg_translate (θ : AddCircle (2 * Real.pi)) (f : CircleHolder α) :
    (f.translate θ).deg = f.deg := by
  induction θ using QuotientAddGroup.induction_on with
  | H t₀ =>
    let H : C(unitInterval × AddCircle (2 * Real.pi), Circle) :=
      ⟨fun p ↦ f.toCircleMap (p.2 + (((p.1 : ℝ) * t₀ : ℝ) : AddCircle (2 * Real.pi))),
        f.toCircleMap.continuous.comp (continuous_snd.add
          ((AddCircle.continuous_mk' (2 * Real.pi)).comp
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))⟩
    rw [deg_def, deg_def]
    symm
    refine circleMapDegree_eq_of_homotopic ⟨⟨H, ?_, ?_⟩⟩
    · intro x; simp [H]
    · intro x; ext; simp [H, coe_toCircleMap_apply]

end CircleHolder

end CircleHolderSpace

end Papers.arxiv_2607_23598

end

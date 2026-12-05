module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23145.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Fourier Null Structure, Real Analyticity, and Singular Integral Equivalence

Formalization of the Fourier null structure, real analyticity of the traveling-wave map on
$X^s \times (0, \infty)$ ($s > 3/2$), and singular integral equivalence for `arXiv:2609.23145`.

## Main declarations

- `nullSymbol`, `nullTrilinearOp`, `nullTrilinearXs`, `nullOp`, `inclusion_nullOp`
- `algCubicTrilinearOp`, `cubicTrilinearOp`, `cubicTrilinearXs`, `cubicOp`, `cubicOpXs`,
  `travelingWaveMap`, `analyticOnNhd_travelingWaveMap`, `travelingWaveMap_trivialWave`
- `two_div_pi_sq_mul_norm_sq_le_one_sub_cos`, `fejer_integral_eq_abs`,
  `singularIntegralPart`, `singularCubicIntegrand`,
  `fourierCoeff_singularCubicIntegrand_eq_cubicOp`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology TauCeti
open scoped ENNReal DiscreteConvolution

namespace Papers.arxiv_2609_23145

noncomputable section

local instance instFactTwoPiPosNull : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "e𝕋" => fourier (T := 2 * Real.pi)
local notation "toC" => CircleSobolev.toContinuousMap (2 * Real.pi)
local notation "wS" => CircleSobolev.weight
local notation "μ𝕋" => AddCircle.haarAddCircle
local notation "ofR" => ENNReal.ofReal
local notation "conjS" => TauCeti.PDE.circleConj
local notation "Pos2" => {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j}
local notation "Hs" => fun s ↦ CircleSobolev s ℂ

private def mkRealTrilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E → E) (ha₁ : ∀ f₁ f₂ g h, F (f₁ + f₂) g h = F f₁ g h + F f₂ g h)
    (hs₁ : ∀ (c : ℝ) f g h, F (c • f) g h = c • F f g h)
    (ha₂ : ∀ f g₁ g₂ h, F f (g₁ + g₂) h = F f g₁ h + F f g₂ h)
    (hs₂ : ∀ (c : ℝ) f g h, F f (c • g) h = c • F f g h)
    (ha₃ : ∀ f g h₁ h₂, F f g (h₁ + h₂) = F f g h₁ + F f g h₂)
    (hs₃ : ∀ (c : ℝ) f g h, F f g (c • h) = c • F f g h)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ f g h, ‖F f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  let F₃ f g : E →L[ℝ] E :=
    LinearMap.mkContinuous ⟨⟨F f g, ha₃ f g⟩, (hs₃ · f g ·)⟩ (C * ‖f‖ * ‖g‖) (hbd f g)
  let F₂ f : E →L[ℝ] E →L[ℝ] E := LinearMap.mkContinuous
    ⟨⟨F₃ f, fun _ _ ↦ ContinuousLinearMap.ext fun h ↦ by simpa [F₃] using ha₂ f _ _ h⟩,
      fun _ _ ↦ ContinuousLinearMap.ext fun h ↦ by simpa [F₃] using hs₂ _ f _ h⟩ (C * ‖f‖)
    fun g ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hbd f g)
  LinearMap.mkContinuous ⟨⟨F₂, fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
      ContinuousLinearMap.ext fun h ↦ by simpa [F₂, F₃] using ha₁ _ _ _ h⟩,
    fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun h ↦ by
      simpa [F₂, F₃] using hs₁ _ _ _ h⟩ C
    fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hbd f g)
private def restrictTrilinearXs {s : ℝ} (T : Hs s →L[ℝ] Hs s →L[ℝ] Hs s →L[ℝ] Hs s)
    (hmem : ∀ f g h : Xs s, T f.1 g.1 h.1 ∈ Xs s) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ f g h : Hs s, ‖T f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) :
    Xs s →L[ℝ] Xs s →L[ℝ] Xs s →L[ℝ] Xs s :=
  mkRealTrilinear (fun f g h ↦ ⟨T f.1 g.1 h.1, hmem f g h⟩)
    (fun _ _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ _ ↦ Subtype.ext (by simp))
    C hC fun f g h ↦ hbd f.1 g.1 h.1

/-! ### 1. Null Symbol and Trilinear Null Operator -/

/-- The symmetrized trilinear Fourier null symbol $\min\{i, j, \ell, m\}$. -/
def nullSymbol (i j l m : ℤ) : ℤ := min (min i j) (min l m)
theorem nullSymbol_def (i j l m : ℤ) : nullSymbol i j l m = min (min i j) (min l m) := (rfl)
theorem nullSymbol_symm (i j l m : ℤ) : nullSymbol l j i m = nullSymbol i j l m := by
  simp only [nullSymbol_def]; omega
theorem nullSymbol_le_snd (i j l m : ℤ) : nullSymbol i j l m ≤ j :=
  (min_le_left _ _).trans (min_le_right _ _)
theorem nullSymbol_nonneg {i j l m : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    0 ≤ nullSymbol i j l m := le_min (le_min hi hj) (le_min hl hm)
/-- Identity $i + \ell - |i - j| - |\ell - j| = 2\min\{i, j, \ell, m\}$ for $i + \ell = j + m$. -/
theorem nullSymbol_symm_id {i j l m : ℤ} (h : i + l = j + m) :
    i + l - |i - j| - |l - j| = 2 * nullSymbol i j l m := by
  rcases le_total i j with hij | hij <;> rcases le_total l j with hlj | hlj <;>
    simp only [nullSymbol_def, min_def, abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos,
      hij, hlj] <;> split_ifs <;> omega
/-- Real-division form of the symmetrization identity when $i + \ell = j + m$. -/
theorem nullSymbol_symm_div_two {i j l m : ℤ} (h : i + l = j + m) :
    ((i : ℝ) + l - |(i : ℝ) - j| - |(l : ℝ) - j|) / 2 = (nullSymbol i j l m : ℝ) := by
  have hr := congrArg (Int.cast (R := ℝ)) (nullSymbol_symm_id h); push_cast at hr; linarith
/-- Explicit constant $C_s$ in the trilinear null estimate on `CircleSobolev s ℂ` ($s > 3/2$). -/
def nullConst (s : ℝ) : ℝ :=
  2 ^ (s + 1) * √(∑' n : ℤ, wS (-(2 * s)) n) * √(∑' n : ℤ, wS (2 - 2 * s) n)
theorem nullConst_def (s : ℝ) : nullConst s = 2 ^ (s + 1) *
    √(∑' n : ℤ, CircleSobolev.weight (-(2 * s)) n) *
    √(∑' n : ℤ, CircleSobolev.weight (2 - 2 * s) n) := (rfl)
theorem nullConst_nonneg (s : ℝ) : 0 ≤ nullConst s := by rw [nullConst_def]; positivity
private lemma summable_one_add_abs_mul_norm_coeff {s : ℝ} (hs : 3 / 2 < s) (u : Hs s) :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) * ‖u.coeff n‖) ∧
      ∑' n : ℤ, (1 + |(n : ℝ)|) * ‖u.coeff n‖ ≤ √(∑' n : ℤ, wS (2 - 2 * s) n) * ‖u‖ := by
  have hsq (n : ℤ) : wS (1 - s) n ^ (2 : ℝ) = wS (2 - 2 * s) n := by
    rw [Real.rpow_two, sq, ← CircleSobolev.weight_add]; ring_nf
  have hg := CircleSobolev.hasSum_sq_weight_mul_norm_coeff u; simp only [← Real.rpow_two] at hg
  obtain ⟨h₁, h₂⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun n ↦ CircleSobolev.weight_nonneg (1 - s) n)
    (fun n ↦ mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))
    (by simpa only [hsq] using CircleSobolev.summable_weight (r := 2 - 2 * s) (by linarith))
    hg.summable
  have hkey (n : ℤ) : wS (1 - s) n * (wS s n * ‖u.coeff n‖) = (1 + |(n : ℝ)|) * ‖u.coeff n‖ := by
    rw [← mul_assoc, ← CircleSobolev.weight_add, show 1 - s + s = 1 by ring,
      CircleSobolev.weight_def 1, Real.rpow_one]
  simp only [hkey] at h₁ h₂; refine ⟨h₁, h₂.trans_eq ?_⟩
  rw [hg.tsum_eq, tsum_congr hsq, ← Real.rpow_mul (norm_nonneg _), Real.sqrt_eq_rpow]; norm_num
private lemma summable_abs_mul_norm_coeff {s : ℝ} (hs : 3 / 2 < s) (u : Hs s) :
    Summable fun n : ℤ ↦ (|(n : ℤ)| : ℝ) * ‖u.coeff n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (n : ℝ)]) (norm_nonneg _))
    (summable_one_add_abs_mul_norm_coeff hs u).1
private lemma l1_pos_tsum_sq_le {f g : ℤ → ℝ} {B : ℝ} (hnn : ∀ n, 1 ≤ n → 0 ≤ f n)
    (hle : ∀ n, 1 ≤ n → f n ≤ g n) (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g) (hB : ∑' n, g n ≤ B) :
    (∑' n : ℤ, if 1 ≤ n then ofR (f n) else 0) ^ 2 ≤ ofR (B ^ 2) := by
  have hnn' (n : ℤ) : 0 ≤ if 1 ≤ n then f n else 0 := by split_ifs with h <;> [exact hnn n h; rfl]
  have hle' (n : ℤ) : (if 1 ≤ n then f n else 0) ≤ g n := by
    split_ifs with h <;> [exact hle n h; exact hg0 n]
  have hsum := Summable.of_nonneg_of_le hnn' hle' hg
  rw [tsum_congr fun n ↦ (by split_ifs <;> simp :
      (if 1 ≤ n then ofR (f n) else 0) = ofR (if 1 ≤ n then f n else 0)),
    ← ENNReal.ofReal_tsum_of_nonneg hnn' hsum, ← ENNReal.ofReal_pow (tsum_nonneg hnn')]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (tsum_nonneg hnn') ((hsum.tsum_le_tsum hle' hg).trans hB) 2)
private lemma norm_coeff_le_norm {s : ℝ} (hs : 0 ≤ s) (u : Hs s) (n : ℤ) : ‖u.coeff n‖ ≤ ‖u‖ :=
  (CircleSobolev.norm_coeff_le u n).trans <| mul_le_of_le_one_left (norm_nonneg u) (by
    rw [CircleSobolev.weight_neg]; exact inv_le_one_of_one_le₀ (CircleSobolev.one_le_weight hs n))
private def nullTerm {s : ℝ} (m : ℤ) (f g h : Hs s) (p : Pos2) : ℂ :=
  if 1 ≤ m - p.1.1 + p.2.1 then (nullSymbol p.1.1 p.2.1 (m - p.1.1 + p.2.1) m : ℂ) *
    f.coeff p.1.1 * star (g.coeff p.2.1) * h.coeff (m - p.1.1 + p.2.1) else 0
private lemma posPair_injective : Function.Injective fun p : Pos2 ↦ (p.1.1, p.2.1) := by
  rintro ⟨⟨i, _⟩, ⟨j, _⟩⟩ ⟨⟨i', _⟩, ⟨j', _⟩⟩ h; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]
private lemma norm_nullSymbol_le {i j l m : ℤ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hm : 1 ≤ m) : ‖(nullSymbol i j l m : ℂ)‖ ≤ (j : ℝ) := by
  rw [Complex.norm_intCast, abs_of_nonneg (mod_cast nullSymbol_nonneg (by omega) (by omega)
    (by omega) (by omega))]; exact_mod_cast nullSymbol_le_snd i j l m
private lemma summable_nullTerm {s : ℝ} (hs : 3 / 2 < s) {m : ℤ} (hm : 1 ≤ m) (f g h : Hs s) :
    Summable fun p : Pos2 ↦ nullTerm m f g h p := by
  refine Summable.of_norm_bounded ((((CircleSobolev.summable_norm_coeff (by linarith)
    f).mul_of_nonneg (summable_abs_mul_norm_coeff hs g) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by positivity)).mul_left ‖h‖).comp_injective posPair_injective) fun p ↦ ?_
  dsimp only [Function.comp_apply, nullTerm]; split_ifs with hl
  · have hsn := (norm_nullSymbol_le p.1.2 p.2.2 hl hm).trans (le_abs_self _)
    have hhn := norm_coeff_le_norm (by linarith) h (m - p.1.1 + p.2.1)
    simp only [norm_mul, norm_star]
    exact (by gcongr : _ ≤ |(p.2.1 : ℝ)| * ‖f.coeff p.1.1‖ * ‖g.coeff p.2.1‖ * ‖h‖).trans_eq
      (by ring)
  · rw [norm_zero]; positivity
private lemma weight_add_sub_le {s : ℝ} (hs : 0 ≤ s) {m i j l : ℤ} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hl : 1 ≤ l) (hrel : m = i - j + l) (hj : 1 ≤ j) : wS s m ≤ 2 ^ s * (wS s i + wS s l) := by
  have h1m : (1 : ℝ) + |(m : ℝ)| ≤ 2 * max (1 + |(i : ℝ)|) (1 + |(l : ℝ)|) := by
    rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ m)),
      abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ i)),
      abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ l))]
    have : (m : ℝ) ≤ i + l := by exact_mod_cast (by omega : m ≤ i + l)
    linarith [le_max_left (1 + (i : ℝ)) (1 + (l : ℝ)), le_max_right (1 + (i : ℝ)) (1 + (l : ℝ))]
  refine ((CircleSobolev.weight_def s m).trans_le ((Real.rpow_le_rpow (by positivity) h1m
    hs).trans_eq (Real.mul_rpow zero_le_two (le_trans (by positivity) (le_max_left _ _))))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (1 + |(i : ℝ)|) (1 + |(l : ℝ)|) with hle | hle <;>
    [rw [max_eq_right hle, ← CircleSobolev.weight_def s l];
     rw [max_eq_left hle, ← CircleSobolev.weight_def s i]] <;>
    [exact le_add_of_nonneg_left (CircleSobolev.weight_nonneg s i);
     exact le_add_of_nonneg_right (CircleSobolev.weight_nonneg s l)]
private def nullCoeff {s : ℝ} (f g h : Hs s) (m : ℤ) : ℂ :=
  if 1 ≤ m then ∑' p : Pos2, nullTerm m f g h p else 0
private lemma sum_ennreal_triple_eq_addRingConvolution (u v w : ℤ → ℝ≥0∞) (m : ℤ) :
    (∑' p : ℤ × ℤ, u p.1 * v p.2 * w (m - p.1 + p.2)) = ((u ⋆ᵣ₊ w) ⋆ᵣ₊ (fun k ↦ v (-k))) m := by
  rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, neg_neg, sub_neg_eq_add]
  rw [tsum_prod (f := fun i j ↦ u i * v j * w (m - i + j)), tsum_comm]
  refine tsum_congr fun j ↦ ?_
  simp_rw [show ∀ i : ℤ, u i * v j * w (m - i + j) = (u i * w (-i + (m + j))) * v j from
    fun i ↦ by rw [show m - i + j = -i + (m + j) by ring]; ring]
  rw [ENNReal.tsum_mul_right, DiscreteConvolution.addRingConvolution_eq_tsum_neg_add]
private lemma l2_pos_weight_coeff_sq_le (s : ℝ) (u : Hs s) :
    ∑' n : ℤ, (if 1 ≤ n then ofR (wS s n * ‖u.coeff n‖) else 0) ^ 2 ≤ ofR (‖u‖ ^ 2) := by
  rw [CircleSobolev.ofReal_norm_sq_eq_tsum u]; refine _root_.tsum_le_tsum fun n ↦ ?_
  split_ifs <;> [rw [← ENNReal.ofReal_pow (mul_nonneg (CircleSobolev.weight_nonneg _ _)
    (norm_nonneg _)), mul_pow, sq, ← CircleSobolev.weight_add, ← two_mul]; simp]
private lemma nullTerm_ennreal_le {s : ℝ} (hs : 3 / 2 < s) {m : ℤ} (hm : 1 ≤ m) (f g h : Hs s)
    (p : Pos2) : let l := m - p.1.1 + p.2.1
    ofR (wS s m) * ‖nullTerm m f g h p‖ₑ ≤ ofR (2 ^ s) *
      ((if 1 ≤ p.1.1 then ofR (wS s p.1.1 * ‖f.coeff p.1.1‖) else 0) *
         (if 1 ≤ p.2.1 then ofR ((p.2.1 : ℝ) * ‖g.coeff p.2.1‖) else 0) *
         (if 1 ≤ l then ofR ‖h.coeff l‖ else 0) +
       (if 1 ≤ p.1.1 then ofR ‖f.coeff p.1.1‖ else 0) *
         (if 1 ≤ p.2.1 then ofR ((p.2.1 : ℝ) * ‖g.coeff p.2.1‖) else 0) *
         (if 1 ≤ l then ofR (wS s l * ‖h.coeff l‖) else 0)) := by
  intro l; simp only [nullTerm, p.1.2, p.2.2, ↓reduceIte]
  change ofR (wS s m) * ‖if 1 ≤ l then (nullSymbol p.1.1 p.2.1 l m : ℂ) * f.coeff p.1.1 *
    star (g.coeff p.2.1) * h.coeff l else 0‖ₑ ≤ _
  by_cases hl : 1 ≤ l <;> [simp only [hl, ↓reduceIte]; simp [hl]]
  have hsn := norm_nullSymbol_le p.1.2 p.2.2 hl hm
  have hw_le := weight_add_sub_le (by linarith : 0 ≤ s) hm p.1.2 hl (by dsimp [l]; ring) p.2.2
  have hwf := CircleSobolev.weight_nonneg s p.1.1; have hwh := CircleSobolev.weight_nonneg s l
  have hjr : (0 : ℝ) ≤ p.2.1 := by exact_mod_cast (by have := p.2.2; omega : 0 ≤ p.2.1)
  have hb2 : 0 ≤ (p.2.1 : ℝ) * ‖g.coeff p.2.1‖ := by positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (CircleSobolev.weight_nonneg s m),
    ← ENNReal.ofReal_mul (mul_nonneg hwf (norm_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hwf (norm_nonneg _)) hb2),
    ← ENNReal.ofReal_mul (norm_nonneg (f.coeff p.1.1)),
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg (f.coeff p.1.1)) hb2),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; simp only [norm_mul, norm_star]
  exact (by gcongr : _ ≤ (2 ^ s * (wS s p.1.1 + wS s l)) *
    ((p.2.1 : ℝ) * ‖f.coeff p.1.1‖ * ‖g.coeff p.2.1‖ * ‖h.coeff l‖)).trans_eq (by ring)
private lemma tsum_ofReal_weight_sq_nullCoeff_le {s : ℝ} (hs : 3 / 2 < s) (f g h : Hs s) :
    ∑' m : ℤ, ofR ((wS s m * ‖nullCoeff f g h m‖) ^ 2) ≤
      ofR ((nullConst s * ‖f‖ * ‖g‖ * ‖h‖) ^ 2) := by
  let a (u : Hs s) (n : ℤ) := if 1 ≤ n then ofR (wS s n * ‖u.coeff n‖) else 0
  let c (u : Hs s) (n : ℤ) := if 1 ≤ n then ofR ‖u.coeff n‖ else 0
  let bg (n : ℤ) := if 1 ≤ n then ofR ((n : ℝ) * ‖g.coeff n‖) else 0; let btg (n : ℤ) := bg (-n)
  let U := (a f ⋆ᵣ₊ c h) ⋆ᵣ₊ btg; let V := (c f ⋆ᵣ₊ a h) ⋆ᵣ₊ btg
  let B₁ (u : Hs s) := (√(∑' n : ℤ, wS (-(2 * s)) n) * ‖u‖) ^ 2
  let Bg := (√(∑' n : ℤ, wS (2 - 2 * s) n) * ‖g‖) ^ 2
  have hpt (m : ℤ) : ofR (wS s m * ‖nullCoeff f g h m‖) ≤ ofR (2 ^ s) * (U m + V m) := by
    by_cases hm : 1 ≤ m
    · rw [nullCoeff, ite_eq_left_iff.mpr fun h_abs ↦ absurd hm h_abs,
        ENNReal.ofReal_mul (CircleSobolev.weight_nonneg _ _), ofReal_norm]
      let G (p : ℤ × ℤ) := ofR (2 ^ s) *
        (a f p.1 * bg p.2 * c h (m - p.1 + p.2) + c f p.1 * bg p.2 * a h (m - p.1 + p.2))
      refine (((mul_le_mul_right eNorm_tsum_le_tsum_eNorm _).trans_eq
        ENNReal.tsum_mul_left.symm).trans (_root_.tsum_le_tsum
        (nullTerm_ennreal_le hs hm f g h))).trans
        ((_root_.tsum_comp_le_tsum_of_injective posPair_injective G).trans_eq ?_)
      rw [ENNReal.tsum_mul_left, _root_.tsum_add]; simp only [U, V, btg]
      rw [sum_ennreal_triple_eq_addRingConvolution (a f) bg (c h) m,
        sum_ennreal_triple_eq_addRingConvolution (c f) bg (a h) m]
    · simp [nullCoeff, hm]
  have hsq2 (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    have := ENNReal.rpow_add_le_mul_rpow_add_rpow x y one_le_two
    norm_num [ENNReal.rpow_two] at this; exact this
  have hU := (DiscreteConvolution.tsum_addRingConvolution_sq_le (a f ⋆ᵣ₊ c h) btg).trans
    (mul_le_mul_right (DiscreteConvolution.tsum_addRingConvolution_sq_le (a f) (c h)) _)
  have hV := (DiscreteConvolution.tsum_addRingConvolution_sq_le (c f ⋆ᵣ₊ a h) btg).trans
    (mul_le_mul_right (DiscreteConvolution.tsum_addRingConvolution_sq_le' (c f) (a h)) _)
  have hl1 (u : Hs s) : (∑' n : ℤ, c u n) ^ 2 ≤ ofR (B₁ u) :=
    l1_pos_tsum_sq_le (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)
      (CircleSobolev.summable_norm_coeff (by linarith) u)
      (CircleSobolev.tsum_norm_coeff_le (by linarith) u)
  have hbg : (∑' n : ℤ, btg n) ^ 2 ≤ ofR Bg := by
    rw [show (∑' n : ℤ, btg n) = ∑' n : ℤ, bg n from (Equiv.neg ℤ).tsum_eq bg]
    obtain ⟨hs1, ht1⟩ := summable_one_add_abs_mul_norm_coeff hs g
    exact l1_pos_tsum_sq_le (fun n hn ↦ mul_nonneg (by exact_mod_cast (by omega : 0 ≤ n))
      (norm_nonneg _)) (fun n _ ↦ mul_le_mul_of_nonneg_right (by linarith [le_abs_self (n : ℝ)])
      (norm_nonneg _)) (fun _ ↦ by positivity) hs1 ht1
  calc ∑' m : ℤ, ofR ((wS s m * ‖nullCoeff f g h m‖) ^ 2)
      = ∑' m : ℤ, ofR (wS s m * ‖nullCoeff f g h m‖) ^ 2 := tsum_congr fun _ ↦
        ENNReal.ofReal_pow (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) 2
    _ ≤ 2 * ofR (2 ^ s) ^ 2 * (∑' m, U m ^ 2 + ∑' m, V m ^ 2) :=
        (_root_.tsum_le_tsum fun m ↦ ((pow_le_pow_left' (hpt m) 2).trans_eq (mul_pow _ _ _)).trans
          ((mul_le_mul_right (hsq2 _ _) _).trans_eq
            (by ring : _ = 2 * ofR (2 ^ s) ^ 2 * (U m ^ 2 + V m ^ 2)))).trans_eq
          (by rw [ENNReal.tsum_mul_left, _root_.tsum_add])
    _ ≤ 2 * ofR (2 ^ s) ^ 2 * (ofR Bg * (ofR (B₁ h) * ofR (‖f‖ ^ 2)) +
          ofR Bg * (ofR (B₁ f) * ofR (‖h‖ ^ 2))) :=
        (mul_le_mul_right (add_le_add hU hV) _).trans (mul_le_mul_right (add_le_add
          (mul_le_mul hbg (mul_le_mul (hl1 h) (l2_pos_weight_coeff_sq_le s f) bot_le bot_le)
            bot_le bot_le)
          (mul_le_mul hbg (mul_le_mul (hl1 f) (l2_pos_weight_coeff_sq_le s h) bot_le bot_le)
            bot_le bot_le)) _)
    _ = ofR ((nullConst s * ‖f‖ * ‖g‖ * ‖h‖) ^ 2) := by
        dsimp only [B₁, Bg]; rw [show (2 : ℝ≥0∞) = ofR 2 by norm_num,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul zero_le_two]
        simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [nullConst_def, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
private def nullTrilinearRaw {s : ℝ} (hs : 3 / 2 < s) (f g h : Hs s) : Hs s :=
  ⟨nullCoeff f g h, (CircleSobolev.memℓp_weight_smul_iff (nullCoeff f g h)).mpr <|
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (tsum_ofReal_weight_sq_nullCoeff_le hs f g h))).congr fun _ ↦
        ENNReal.toReal_ofReal (sq_nonneg _)⟩
private lemma norm_nullTrilinearRaw_le {s : ℝ} (hs : 3 / 2 < s) (f g h : Hs s) :
    ‖nullTrilinearRaw hs f g h‖ ≤ nullConst s * ‖f‖ * ‖g‖ * ‖h‖ := by
  have hsum := CircleSobolev.hasSum_sq_weight_mul_norm_coeff (nullTrilinearRaw hs f g h)
  have hle :
      ofR (‖nullTrilinearRaw hs f g h‖ ^ 2) ≤ ofR ((nullConst s * ‖f‖ * ‖g‖ * ‖h‖) ^ 2) := by
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
    exact (tsum_ofReal_weight_sq_nullCoeff_le hs f g h).trans_eq' (tsum_congr fun _ ↦ rfl)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by have := nullConst_nonneg s; positivity)
    two_ne_zero).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hle)
private lemma nullRaw_add {s : ℝ} (hs : 3 / 2 < s) {f g h f₁ g₁ h₁ f₂ g₂ h₂ : Hs s}
    (heq : ∀ m : ℤ, 1 ≤ m → ∀ p : Pos2,
      nullTerm m f g h p = nullTerm m f₁ g₁ h₁ p + nullTerm m f₂ g₂ h₂ p) :
    nullTrilinearRaw hs f g h = nullTrilinearRaw hs f₁ g₁ h₁ + nullTrilinearRaw hs f₂ g₂ h₂ :=
  CircleSobolev.ext <| funext fun m ↦ by
    change nullCoeff f g h m = nullCoeff f₁ g₁ h₁ m + nullCoeff f₂ g₂ h₂ m
    simp only [nullCoeff]; split_ifs with hm <;> [skip; simp]
    rw [← (summable_nullTerm hs hm f₁ g₁ h₁).tsum_add (summable_nullTerm hs hm f₂ g₂ h₂)]
    exact tsum_congr (heq m hm)
private lemma nullRaw_smul {s : ℝ} (hs : 3 / 2 < s) (c : ℝ) {f g h f' g' h' : Hs s}
    (heq : ∀ m : ℤ, 1 ≤ m → ∀ p : Pos2, nullTerm m f' g' h' p = (c : ℂ) * nullTerm m f g h p) :
    nullTrilinearRaw hs f' g' h' = c • nullTrilinearRaw hs f g h :=
  CircleSobolev.ext <| funext fun m ↦ by
    change nullCoeff f' g' h' m = (c : ℂ) * nullCoeff f g h m
    simp only [nullCoeff]; split_ifs with hm <;> [skip; simp]
    rw [← ((summable_nullTerm hs hm f g h).hasSum.mul_left (c : ℂ)).tsum_eq]
    exact tsum_congr (heq m hm)
/-- Bounded $\mathbb{R}$-trilinear null operator $\mathcal{T}$ on $H^s(\mathbb{T})$. -/
def nullTrilinearOp {s : ℝ} (hs : 3 / 2 < s) :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  mkRealTrilinear (nullTrilinearRaw hs)
    (fun _ _ _ _ ↦ nullRaw_add hs fun _ _ _ ↦ by
      simp only [nullTerm]; split_ifs <;> simp [mul_add, add_mul])
    (fun c _ _ _ ↦ nullRaw_smul hs c fun _ _ _ ↦ by
      simp only [nullTerm]; split_ifs <;> simp [Complex.real_smul, mul_left_comm, mul_assoc])
    (fun _ _ _ _ ↦ nullRaw_add hs fun _ _ _ ↦ by
      simp only [nullTerm]; split_ifs <;> simp [star_add, mul_add, add_mul])
    (fun c _ _ _ ↦ nullRaw_smul hs c fun _ _ _ ↦ by
      simp only [nullTerm]; split_ifs <;> simp [Complex.real_smul, mul_left_comm, mul_assoc])
    (fun _ _ _ _ ↦ nullRaw_add hs fun _ _ _ ↦ by simp [nullTerm]; split_ifs <;> simp [mul_add])
    (fun c _ _ _ ↦ nullRaw_smul hs c fun _ _ _ ↦ by
      simp only [nullTerm]; split_ifs <;> simp [Complex.real_smul, mul_left_comm, mul_assoc])
    (nullConst s) (nullConst_nonneg s) (norm_nullTrilinearRaw_le hs)
@[simp] theorem coeff_nullTrilinearOp_pos {s : ℝ} (hs : 3 / 2 < s) (f g h : CircleSobolev s ℂ)
    {m : ℤ} (hm : 1 ≤ m) :
    (nullTrilinearOp hs f g h).coeff m = ∑' p : {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j},
      if 1 ≤ m - p.1.1 + p.2.1 then (nullSymbol p.1.1 p.2.1 (m - p.1.1 + p.2.1) m : ℂ) *
        f.coeff p.1.1 * star (g.coeff p.2.1) * h.coeff (m - p.1.1 + p.2.1) else 0 := by
  change nullCoeff f g h m = _; simp [nullCoeff, hm, nullTerm]
@[simp] theorem coeff_nullTrilinearOp_nonpos {s : ℝ} (hs : 3 / 2 < s) (f g h : CircleSobolev s ℂ)
    {m : ℤ} (hm : m ≤ 0) : (nullTrilinearOp hs f g h).coeff m = 0 := by
  change nullCoeff f g h m = 0; simp [nullCoeff, show ¬ (1 ≤ m) by omega]
theorem norm_nullTrilinearOp_le {s : ℝ} (hs : 3 / 2 < s) (f g h : CircleSobolev s ℂ) :
    ‖nullTrilinearOp hs f g h‖ ≤ nullConst s * ‖f‖ * ‖g‖ * ‖h‖ :=
  norm_nullTrilinearRaw_le hs f g h
theorem nullTrilinearOp_mem_HPlus {s : ℝ} (hs : 3 / 2 < s) (f g h : CircleSobolev s ℂ) :
    nullTrilinearOp hs f g h ∈ HPlus s :=
  mem_HPlus_iff.mpr fun _ hm ↦ coeff_nullTrilinearOp_nonpos hs f g h hm
theorem nullTrilinearOp_mem_Xs {s : ℝ} (hs : 3 / 2 < s) {f g h : CircleSobolev s ℂ}
    (hf : f ∈ Xs s) (hg : g ∈ Xs s) (hh : h ∈ Xs s) : nullTrilinearOp hs f g h ∈ Xs s := by
  refine ⟨fun m hm ↦ coeff_nullTrilinearOp_nonpos hs f g h hm, fun m hm ↦ ?_⟩
  rw [coeff_nullTrilinearOp_pos hs f g h hm]; change Complex.imCLM (∑' p, nullTerm m f g h p) = 0
  rw [Complex.imCLM.map_tsum (summable_nullTerm hs hm f g h)]
  refine (tsum_congr fun p ↦ ?_).trans tsum_zero
  simp only [Complex.imCLM_apply, nullTerm]; split_ifs <;> [skip; simp]
  rw [coeff_eq_ofReal_re_of_mem_Xs hf p.1.1, coeff_eq_ofReal_re_of_mem_Xs hg p.2.1,
    coeff_eq_ofReal_re_of_mem_Xs hh (m - p.1.1 + p.2.1)]; simp
/-- The continuous $\mathbb{R}$-trilinear null operator $\mathcal{T}$ restricted to $X^s$. -/
def nullTrilinearXs {s : ℝ} (hs : 3 / 2 < s) : Xs s →L[ℝ] Xs s →L[ℝ] Xs s →L[ℝ] Xs s :=
  restrictTrilinearXs (nullTrilinearOp hs) (fun f g h ↦ nullTrilinearOp_mem_Xs hs f.2 g.2 h.2)
    (nullConst s) (nullConst_nonneg s) (norm_nullTrilinearOp_le hs)
@[simp] theorem coe_nullTrilinearXs {s : ℝ} (hs : 3 / 2 < s) (f g h : Xs s) :
    ((nullTrilinearXs hs f g h : Xs s) : CircleSobolev s ℂ) =
      nullTrilinearOp hs f.1 g.1 h.1 := (rfl)
theorem norm_nullTrilinearXs_le {s : ℝ} (hs : 3 / 2 < s) (f g h : Xs s) :
    ‖nullTrilinearXs hs f g h‖ ≤ nullConst s * ‖f‖ * ‖g‖ * ‖h‖ :=
  norm_nullTrilinearOp_le hs f.1 g.1 h.1
/-- Diagonal null operator $G[u] := \mathcal{T}(u, u, u)$ on `CircleSobolev s ℂ` ($s > 3/2$). -/
def nullOp {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  nullTrilinearOp hs u u u
theorem nullOp_def {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) :
    nullOp hs u = nullTrilinearOp hs u u u := (rfl)
theorem nullOp_mem_HPlus {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) :
    nullOp hs u ∈ HPlus s := nullTrilinearOp_mem_HPlus hs u u u
theorem nullOp_mem_Xs {s : ℝ} (hs : 3 / 2 < s) {u : CircleSobolev s ℂ} (hu : u ∈ Xs s) :
    nullOp hs u ∈ Xs s := nullTrilinearOp_mem_Xs hs hu hu hu
/-- Cubic $H^s$ bound for `nullOp` ($s > 3/2$): $\|G[u]\|_{H^s} \le C_s \|u\|_{H^s}^3$. -/
theorem norm_nullOp_le {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) :
    ‖nullOp hs u‖ ≤ nullConst s * ‖u‖ ^ 3 := by
  rw [nullOp_def]; exact (norm_nullTrilinearOp_le hs u u u).trans_eq (by ring)
/-- Local Lipschitz bound for `nullOp` ($s > 3/2$). -/
theorem norm_nullOp_sub_le {s : ℝ} (hs : 3 / 2 < s) (u v : CircleSobolev s ℂ) :
    ‖nullOp hs u - nullOp hs v‖ ≤ 2 * nullConst s * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ := by
  let T := nullTrilinearOp hs
  rw [nullOp_def, nullOp_def, show T u u u - T v v v = T (u - v) u u + T v (u - v) u +
      T v v (u - v) by simp only [map_sub, sub_apply]; abel]
  have htri := (norm_add_le (T (u - v) u u + T v (u - v) u) (T v v (u - v))).trans
    (add_le_add_left (norm_add_le _ _) _)
  have h1 := norm_nullTrilinearOp_le hs (u - v) u u
  have h2 := norm_nullTrilinearOp_le hs v (u - v) u
  have h3 := norm_nullTrilinearOp_le hs v v (u - v); have hc := nullConst_nonneg s
  have hcross : ‖v‖ * ‖u‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine (by linarith : _ ≤ nullConst s * (‖u‖ ^ 2 + ‖v‖ * ‖u‖ + ‖v‖ ^ 2) * ‖u - v‖).trans
    ((by gcongr; linarith : _ ≤ nullConst s * (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) * ‖u - v‖).trans_eq
      (by ring))
private lemma summable_triple_coeff_norm {s : ℝ} (hs : 1 / 2 < s) (f g h : Hs s) (m : ℤ) :
    Summable fun p : ℤ × ℤ ↦ ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ‖h.coeff (m - p.1 + p.2)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦
    (by have := norm_coeff_le_norm (by linarith) h (m - p.1 + p.2); gcongr :
      _ ≤ ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ‖h‖).trans_eq (by ring))
    (((CircleSobolev.summable_norm_coeff hs f).mul_of_nonneg
      (CircleSobolev.summable_norm_coeff hs g) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).mul_left ‖h‖)
private lemma coeff_mul_circleConj_eq_tsum {s : ℝ} [Fact (1 / 2 < s)] (f g : Hs s) (k : ℤ) :
    Summable (fun j : ℤ ↦ f.coeff (k + j) * star (g.coeff j)) ∧
      (f * conjS g).coeff k = ∑' j : ℤ, f.coeff (k + j) * star (g.coeff j) :=
  ⟨((Equiv.neg ℤ).summable_iff.2 (CircleSobolev.hasSum_coeff_mul f (conjS g) k).summable).congr
      fun _ ↦ by simp [Equiv.neg_apply, sub_neg_eq_add, TauCeti.PDE.coeff_circleConj], by
    rw [CircleSobolev.coeff_mul,
      ← (Equiv.neg ℤ).tsum_eq fun j ↦ f.coeff (k - j) * (conjS g).coeff j]
    exact tsum_congr fun _ ↦ by
      simp [Equiv.neg_apply, sub_neg_eq_add, TauCeti.PDE.coeff_circleConj]⟩
private lemma coeff_mul_circleConj_mul_eq_tsum {s : ℝ} (hs : 1 / 2 < s) [Fact (1 / 2 < s)]
    (f g h : Hs s) (m : ℤ) : ((f * conjS g) * h).coeff m =
      ∑' p : ℤ × ℤ, f.coeff p.1 * star (g.coeff p.2) * h.coeff (m - p.1 + p.2) := by
  rw [CircleSobolev.coeff_mul]
  simp_rw [show ∀ l : ℤ, (f * conjS g).coeff (m - l) * h.coeff l =
      ∑' j : ℤ, f.coeff (m - l + j) * star (g.coeff j) * h.coeff l from fun l ↦ by
    obtain ⟨hsum_j, hcoeff⟩ := coeff_mul_circleConj_eq_tsum f g (m - l)
    rw [hcoeff, ← (hsum_j.hasSum.mul_right (h.coeff l)).tsum_eq]]
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.mk (fun p ↦ (m - p.1 + p.2, p.2))
    (fun q ↦ (m - q.1 + q.2, q.2)) (fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl)
    (fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl)
  have hS_tr :
      Summable fun p : ℤ × ℤ ↦ f.coeff p.1 * star (g.coeff p.2) * h.coeff (m - p.1 + p.2) :=
    (summable_triple_coeff_norm hs f g h m).of_norm_bounded fun _ ↦ by simp
  have hSe :
      Summable fun q : ℤ × ℤ ↦ f.coeff (m - q.1 + q.2) * star (g.coeff q.2) * h.coeff q.1 :=
    (e.summable_iff.2 hS_tr).congr fun q ↦ by
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
      rw [show m - (m - q.1 + q.2) + q.2 = q.1 by ring]
  rw [← hSe.tsum_prod, ← e.tsum_eq]; exact tsum_congr fun q ↦ by
    dsimp only [e, Equiv.coe_fn_mk]; rw [show m - (m - q.1 + q.2) + q.2 = q.1 by ring]
private lemma summable_triple_diff_weighted_norm {s : ℝ} (hs : 3 / 2 < s) (f g h : Hs s) (m : ℤ) :
    Summable fun p : ℤ × ℤ ↦
      (|(p.1 - p.2 : ℤ)| : ℝ) * ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ‖h.coeff (m - p.1 + p.2)‖ := by
  have hf := CircleSobolev.summable_norm_coeff (by linarith) f
  have hg := CircleSobolev.summable_norm_coeff (by linarith) g
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((((summable_abs_mul_norm_coeff hs f).mul_of_nonneg hg (fun _ ↦ by positivity)
      (fun _ ↦ norm_nonneg _)).mul_left ‖h‖).add
      ((hf.mul_of_nonneg (summable_abs_mul_norm_coeff hs g) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ by positivity)).mul_left ‖h‖))
  have hhn := norm_coeff_le_norm (by linarith) h (m - p.1 + p.2)
  have habs : (|(p.1 - p.2 : ℤ)| : ℝ) ≤ (|(p.1 : ℤ)| : ℝ) + (|(p.2 : ℤ)| : ℝ) :=
    mod_cast abs_sub p.1 p.2; exact (by gcongr : _ ≤ ((|(p.1 : ℤ)| : ℝ) + (|(p.2 : ℤ)| : ℝ)) *
    ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ‖h‖).trans_eq (by ring)
private lemma tsum_pos_subtype_eq_tsum_prod {F : ℤ × ℤ → ℂ}
    (hF : ∀ p : ℤ × ℤ, ¬ (1 ≤ p.1 ∧ 1 ≤ p.2) → F p = 0) :
    (∑' p : Pos2, F (p.1.1, p.2.1)) = ∑' p : ℤ × ℤ, F p := by
  let S : Set (ℤ × ℤ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2}
  let e : Pos2 ≃ S := Equiv.mk (fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩)
    (fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)
  change (∑' p, (fun q : S ↦ F q.1) (e p)) = _; rw [e.tsum_eq (fun q : S ↦ F q.1)]
  exact tsum_subtype_eq_of_support_subset (s := S) fun p hp ↦ by by_contra hn; exact hp (hF p hn)
private lemma coeff_triple_vanish_of_mem_HPlus {s : ℝ} {u : Hs s} (hu : u ∈ HPlus s) {i j l : ℤ}
    (h : ¬ (1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ l)) : u.coeff i * star (u.coeff j) * u.coeff l = 0 := by
  have hu' := mem_HPlus_iff.mp hu; rcases not_and_or.mp h with hi | hjl
  · simp [hu' i (by omega)]
  · rcases not_and_or.mp hjl with hj | hl <;> [simp [hu' j (by omega)]; simp [hu' l (by omega)]]
private lemma nullSymbol_coeff_vanish_of_mem_HPlus {s : ℝ} {u : Hs s} (hu : u ∈ HPlus s)
    {i j l m : ℤ} (h : ¬ (1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ l)) : (if 1 ≤ l then
      (nullSymbol i j l m : ℂ) * u.coeff i * star (u.coeff j) * u.coeff l else 0) = 0 := by
  split_ifs <;> [skip; rfl]
  rw [mul_assoc (nullSymbol _ _ _ _ : ℂ), mul_assoc (nullSymbol _ _ _ _ : ℂ),
    coeff_triple_vanish_of_mem_HPlus hu h, mul_zero]
/-- Compatibility between `nullOp` in $H^s(\mathbb{T})$ and `nullPartLocal` in
$H^{s-1}(\mathbb{T})$ for $u \in H^s_+(\mathbb{T})$ ($s > 3/2$). -/
theorem inclusion_nullOp {s : ℝ} (hs : 3 / 2 < s) {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) :
    CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (nullOp hs u) = nullPartLocal hs u := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩; have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
  ext m; rw [CircleSobolev.coeff_inclusion, nullPartLocal_def, coeff_projPlus]
  by_cases hm : 1 ≤ m; swap
  · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hm]
    exact coeff_nullTrilinearOp_nonpos hs u u u (by omega : m ≤ 0)
  rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hm h_abs, nullOp_def,
    coeff_nullTrilinearOp_pos hs u u u hm, CircleSobolev.coeff_sub, Pi.sub_apply]
  let u' : Hs (s - 1) := CircleSobolev.inclusion (by linarith) u; let absSq : Hs s := u * conjS u
  let P (p : ℤ × ℤ) : Prop := 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 1 ≤ m - p.1 + p.2
  let C (p : ℤ × ℤ) : ℂ := u.coeff p.1 * star (u.coeff p.2) * u.coeff (m - p.1 + p.2)
  have hP (p : ℤ × ℤ) (hp : ¬ P p) : C p = 0 := coeff_triple_vanish_of_mem_HPlus hu hp
  have h1 : (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) absSq *
        lambdaOp (s := s - 1) (t := s) (by linarith) u).coeff m =
      ∑' p : ℤ × ℤ, if P p then ((m - p.1 + p.2 : ℤ) : ℂ) * C p else 0 := by
    rw [show CircleSobolev.inclusion (by linarith : s - 1 ≤ s) absSq = u' * conjS u' by
        simp only [absSq, u', CircleSobolev.mul_def, TauCeti.PDE.inclusion_circleConj,
          ← CircleSobolev.convolution_inclusion (by linarith : 1 / 2 < s - 1) (by linarith)],
      coeff_mul_circleConj_mul_eq_tsum (by linarith) u' u' _ m]
    refine tsum_congr fun p ↦ ?_; simp only [u', CircleSobolev.coeff_inclusion, coeff_lambdaOp]
    by_cases hp : P p
    · have habs : |((m - p.1 + p.2 : ℤ) : ℝ)| = ((m - p.1 + p.2 : ℤ) : ℝ) :=
        mod_cast abs_of_nonneg (by have := hp.2.2; omega : 0 ≤ m - p.1 + p.2)
      simp only [hp, ↓reduceIte, habs, C]; push_cast; ring
    · simp only [hp, ↓reduceIte]
      exact (by dsimp [C]; ring : _ = ((|((m - p.1 + p.2 : ℤ) : ℝ)| : ℝ) : ℂ) * C p).trans
        (by rw [hP p hp, mul_zero])
  have hdiff2_all : Summable fun p : ℤ × ℤ ↦ ((|(p.1 - p.2 : ℤ)| : ℝ) : ℂ) * C p :=
    Summable.of_norm_bounded (summable_triple_diff_weighted_norm hs u u u m) fun _ ↦ by
      simp only [C, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, norm_star]
      exact le_of_eq (by ring)
  have h2 : (u' * lambdaOp (s := s - 1) (t := s) (by linarith) absSq).coeff m =
      ∑' p : ℤ × ℤ, if P p then ((|(p.1 - p.2 : ℤ)| : ℝ) : ℂ) * C p else 0 := by
    rw [CircleSobolev.coeff_mul]; simp_rw [show ∀ k : ℤ, u'.coeff (m - k) *
        (lambdaOp (s := s - 1) (t := s) (by linarith) absSq).coeff k =
        ∑' j : ℤ, ((|(k : ℤ)| : ℝ) : ℂ) * (u.coeff (k + j) * star (u.coeff j) * u.coeff (m - k))
      from fun k ↦ by obtain ⟨hsum_j, hcoeff⟩ := coeff_mul_circleConj_eq_tsum u u k
                      rw [CircleSobolev.coeff_inclusion, coeff_lambdaOp, hcoeff, ← mul_assoc,
                        ← (hsum_j.hasSum.mul_left _).tsum_eq]
                      exact tsum_congr fun _ ↦ by simp only [← Int.cast_abs]; push_cast; ring]
    let e₂ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.mk (fun p ↦ (p.1 - p.2, p.2)) (fun q ↦ (q.1 + q.2, q.2))
      (fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl) (fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl)
    have hS' : Summable fun q : ℤ × ℤ ↦ ((|(q.1 : ℤ)| : ℝ) : ℂ) *
        (u.coeff (q.1 + q.2) * star (u.coeff q.2) * u.coeff (m - q.1)) :=
      (e₂.symm.summable_iff.2 hdiff2_all).congr fun q ↦ by
        dsimp only [Function.comp_apply, e₂, Equiv.coe_fn_symm_mk, C]
        rw [add_sub_cancel_right, show m - (q.1 + q.2) + q.2 = m - q.1 by ring]
    rw [← hS'.tsum_prod, ← e₂.tsum_eq]; refine tsum_congr fun p ↦ ?_
    dsimp only [e₂, Equiv.coe_fn_mk]
    rw [sub_add_cancel, show m - (p.1 - p.2) = m - p.1 + p.2 by ring]
    change _ * C p = _; by_cases hp : P p <;> simp [hp, hP]
  have hdiff1 : Summable fun p : ℤ × ℤ ↦ if P p then ((m - p.1 + p.2 : ℤ) : ℂ) * C p else 0 := by
    let e₁ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.mk (fun p ↦ (p.1, m - p.1 + p.2))
      (fun q ↦ (q.1, q.2 - m + q.1)) (fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring))
      (fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring))
    refine Summable.of_norm_bounded ((e₁.summable_iff.2
      ((CircleSobolev.summable_norm_coeff (by linarith) u).mul_of_nonneg
        (summable_abs_mul_norm_coeff hs u) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ by positivity))).mul_left ‖u‖) fun p ↦ ?_
    dsimp only [Function.comp_apply, e₁, Equiv.coe_fn_mk, C]; split_ifs
    · have hgn := norm_coeff_le_norm (by linarith) u p.2
      simp only [norm_mul, Complex.norm_intCast, norm_star]
      exact (by gcongr : _ ≤ (|(m - p.1 + p.2 : ℤ)| : ℝ) * (‖u.coeff p.1‖ * ‖u‖ *
        ‖u.coeff (m - p.1 + p.2)‖)).trans_eq (by ring)
    · rw [norm_zero]; positivity
  have hdiff2 : Summable fun p : ℤ × ℤ ↦ if P p then ((|(p.1 - p.2 : ℤ)| : ℝ) : ℂ) * C p else 0 :=
    hdiff2_all.congr fun p ↦ by by_cases hp : P p <;> simp [hp, hP]
  let A (p : ℤ × ℤ) : ℂ := if P p then (((m - p.1 + p.2 - |p.1 - p.2| : ℤ) : ℝ) : ℂ) * C p else 0
  have hA_sum : Summable A := (hdiff1.sub hdiff2).congr fun _ ↦ by
    dsimp only [A]; split_ifs <;> push_cast <;> ring
  let τ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.mk (fun p ↦ (m - p.1 + p.2, p.2)) (fun p ↦ (m - p.1 + p.2, p.2))
    (fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl) (fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl)
  have hA_double : (2 : ℂ) * ∑' p : ℤ × ℤ, A p = ∑' p : ℤ × ℤ, (A p + A (τ p)) := by
    have hAτ : Summable fun p ↦ A (τ p) := τ.summable_iff.2 hA_sum
    rw [two_mul, hA_sum.tsum_add hAτ]; exact congrArg (_ + ·) (τ.tsum_eq A).symm
  have hsym_eq : ∑' p : ℤ × ℤ, (A p + A (τ p)) = (2 : ℂ) * ∑' p : Pos2, nullTerm m u u u p := by
    simp_rw [nullTerm]
    rw [tsum_pos_subtype_eq_tsum_prod (F := fun p : ℤ × ℤ ↦ if 1 ≤ m - p.1 + p.2 then
        (nullSymbol p.1 p.2 (m - p.1 + p.2) m : ℂ) * u.coeff p.1 * star (u.coeff p.2) *
          u.coeff (m - p.1 + p.2) else 0)
        (fun p hp ↦ nullSymbol_coeff_vanish_of_mem_HPlus hu (by tauto)), ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [A, τ, Equiv.coe_fn_mk, P, C]; set l := m - p.1 + p.2
    simp only [show m - l + p.2 = p.1 by dsimp [l]; ring,
      show (1 ≤ l ∧ 1 ≤ p.2 ∧ 1 ≤ p.1) ↔ (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 1 ≤ l) by tauto]
    by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 1 ≤ l
    · have hc : (((l - |p.1 - p.2| : ℤ) : ℝ) : ℂ) + (((p.1 - |l - p.2| : ℤ) : ℝ) : ℂ) =
          (2 : ℂ) * (nullSymbol p.1 p.2 l m : ℂ) := by
        have := nullSymbol_symm_id (i := p.1) (j := p.2) (l := l) (m := m) (by dsimp [l]; ring)
        exact_mod_cast (by linarith :
          (l - |p.1 - p.2|) + (p.1 - |l - p.2|) = 2 * nullSymbol p.1 p.2 l m)
      simp only [hp.1, hp.2.1, hp.2.2, and_self, ↓reduceIte]
      linear_combination u.coeff p.1 * star (u.coeff p.2) * u.coeff l * hc
    · simp only [hp, ↓reduceIte, add_zero, nullSymbol_coeff_vanish_of_mem_HPlus hu hp, mul_zero]
  rw [h1, h2, ← hdiff1.tsum_sub hdiff2,
    (tsum_congr fun _ ↦ by dsimp only [A]; split_ifs <;> push_cast <;> ring :
      (∑' p, ((if P p then ((m - p.1 + p.2 : ℤ) : ℂ) * C p else 0) -
        if P p then ((|(p.1 - p.2 : ℤ)| : ℝ) : ℂ) * C p else 0)) = ∑' p, A p)]
  exact (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (hA_double.trans hsym_eq)).symm

/-! ### 2. Cubic Operator and Regularity of the Traveling-Wave Map -/

private lemma mul_real_smul_left {s : ℝ} [Fact (1 / 2 < s)] (c : ℝ) (a b : Hs s) :
    (c • a) * b = c • (a * b) := by
  ext n; rw [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
    ← (CircleSobolev.hasSum_coeff_mul (c • a) b n).tsum_eq,
    ← ((CircleSobolev.hasSum_coeff_mul a b n).mul_left (c : ℂ)).tsum_eq]
  exact tsum_congr fun _ ↦ by
    simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul]; ring
private lemma norm_projPlus_mul_circleConj_mul_le {s : ℝ} [Fact (1 / 2 < s)] (f g h : Hs s) :
    ‖projPlus s (f * conjS g * h)‖ ≤ CircleSobolev.mulConst s ^ 2 * ‖f‖ * ‖g‖ * ‖h‖ := by
  have h1 := CircleSobolev.norm_indicator_le posFreqSet (f * conjS g * h)
  have h2 := CircleSobolev.norm_mul_le_mulConst (f * conjS g) h
  have h3 := (CircleSobolev.norm_mul_le_mulConst f (conjS g)).trans_eq
    (by rw [TauCeti.PDE.norm_circleConj])
  have hc : 0 ≤ CircleSobolev.mulConst s := zero_le_one.trans CircleSobolev.one_le_mulConst
  rw [projPlus_def]; exact (h1.trans h2).trans ((by gcongr : _ ≤
    CircleSobolev.mulConst s * (CircleSobolev.mulConst s * ‖f‖ * ‖g‖) * ‖h‖).trans_eq (by ring))
/-- Algebraic cubic $\mathcal{S}(f, g, h) := \mathbb{P}_+(f \overline{g} h)$ ($s > 3/2$). -/
def algCubicTrilinearOp {s : ℝ} (hs : 3 / 2 < s) :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  mkRealTrilinear (fun f g h ↦ projPlus s (f * conjS g * h))
    (fun _ _ _ _ ↦ by simp only [add_mul, map_add])
    (fun c _ _ _ ↦ by
      rw [mul_real_smul_left, mul_real_smul_left, ← algebraMap_smul ℂ c, map_smul,
        algebraMap_smul])
    (fun _ _ _ _ ↦ by simp only [TauCeti.PDE.circleConj_add, mul_add, add_mul, map_add])
    (fun c _ _ _ ↦ by
      rw [TauCeti.PDE.circleConj_smul_real, mul_comm _ (c • _), mul_real_smul_left,
        mul_comm (conjS _), mul_real_smul_left, ← algebraMap_smul ℂ c, map_smul, algebraMap_smul])
    (fun _ _ _ _ ↦ by simp only [mul_add, map_add])
    (fun c _ _ _ ↦ by
      rw [mul_comm _ (c • _), mul_real_smul_left, mul_comm, ← algebraMap_smul ℂ c, map_smul,
        algebraMap_smul]) (CircleSobolev.mulConst s ^ 2) (by positivity)
    norm_projPlus_mul_circleConj_mul_le
@[simp] theorem algCubicTrilinearOp_apply {s : ℝ} (hs : 3 / 2 < s) [Fact (1 / 2 < s)]
    (f g h : CircleSobolev s ℂ) :
    algCubicTrilinearOp hs f g h = projPlus s (f * TauCeti.PDE.circleConj g * h) := by
  change projPlus s (CircleSobolev.convolution (by linarith) (.mul ℂ ℂ)
    (CircleSobolev.convolution (by linarith) (.mul ℂ ℂ) f (conjS g)) h) = _
  simp [CircleSobolev.mul_def]
theorem norm_algCubicTrilinearOp_le {s : ℝ} (hs : 3 / 2 < s) (f g h : CircleSobolev s ℂ) :
    ‖algCubicTrilinearOp hs f g h‖ ≤ CircleSobolev.mulConst s ^ 2 * ‖f‖ * ‖g‖ * ‖h‖ := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  rw [algCubicTrilinearOp_apply]; exact norm_projPlus_mul_circleConj_mul_le f g h
theorem algCubicTrilinearOp_mem_HPlus {s : ℝ} (hs : 3 / 2 < s) (f g h : CircleSobolev s ℂ) :
    algCubicTrilinearOp hs f g h ∈ HPlus s := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  rw [algCubicTrilinearOp_apply]; exact projPlus_mem_HPlus s _
private lemma coeff_mul_im_eq_zero {s : ℝ} [Fact (1 / 2 < s)] {a b : Hs s}
    (ha : ∀ k : ℤ, (a.coeff k).im = 0) (hb : ∀ k : ℤ, (b.coeff k).im = 0) (n : ℤ) :
    ((a * b).coeff n).im = 0 := by
  change Complex.imCLM ((a * b).coeff n) = 0
  rw [← ((CircleSobolev.hasSum_coeff_mul a b n).mapL Complex.imCLM).tsum_eq]
  exact (tsum_congr fun _ ↦ by simp [Complex.imCLM_apply, Complex.mul_im, ha, hb]).trans tsum_zero
theorem algCubicTrilinearOp_mem_Xs {s : ℝ} (hs : 3 / 2 < s) {f g h : CircleSobolev s ℂ}
    (hf : f ∈ Xs s) (hg : g ∈ Xs s) (hh : h ∈ Xs s) : algCubicTrilinearOp hs f g h ∈ Xs s := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩; rw [algCubicTrilinearOp_apply]
  refine ⟨fun n hn ↦ by simp [show ¬ (1 ≤ n) by omega], fun n hn ↦ ?_⟩
  simp only [coeff_projPlus, hn, ↓reduceIte]
  refine coeff_mul_im_eq_zero (coeff_mul_im_eq_zero (coeff_im_eq_zero_of_mem_Xs hf) fun k ↦ ?_)
    (coeff_im_eq_zero_of_mem_Xs hh) n
  rw [TauCeti.PDE.coeff_circleConj, Complex.star_def, Complex.conj_im,
    coeff_im_eq_zero_of_mem_Xs hg (-k), neg_zero]
/-- Constant $C_{s,\sigma}$ in bounds for $\mathcal{Q}_\sigma$ and $\mathcal{C}_\sigma$. -/
def cubicConst (s σ : ℝ) : ℝ := nullConst s + |σ| * CircleSobolev.mulConst s ^ 2
theorem cubicConst_def (s σ : ℝ) :
    cubicConst s σ = nullConst s + |σ| * CircleSobolev.mulConst s ^ 2 := (rfl)
theorem cubicConst_nonneg (s σ : ℝ) : 0 ≤ cubicConst s σ := by
  rw [cubicConst_def]; have := nullConst_nonneg s; positivity
/-- Trilinear cubic $\mathcal{Q}_\sigma := \mathcal{T} - \sigma \mathcal{S}$ ($s > 3/2$). -/
def cubicTrilinearOp {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  nullTrilinearOp hs - σ • algCubicTrilinearOp hs
theorem cubicTrilinearOp_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) :
    cubicTrilinearOp hs σ = nullTrilinearOp hs - σ • algCubicTrilinearOp hs := (rfl)
@[simp] theorem cubicTrilinearOp_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    (f g h : CircleSobolev s ℂ) : cubicTrilinearOp hs σ f g h =
      nullTrilinearOp hs f g h - σ • algCubicTrilinearOp hs f g h := (rfl)
theorem cubicTrilinearOp_mem_HPlus {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (f g h : CircleSobolev s ℂ) :
    cubicTrilinearOp hs σ f g h ∈ HPlus s :=
  (HPlus s).sub_mem (nullTrilinearOp_mem_HPlus hs f g h)
    ((HPlus s).smul_mem (σ : ℂ) (algCubicTrilinearOp_mem_HPlus hs f g h))
theorem cubicTrilinearOp_mem_Xs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {f g h : CircleSobolev s ℂ}
    (hf : f ∈ Xs s) (hg : g ∈ Xs s) (hh : h ∈ Xs s) : cubicTrilinearOp hs σ f g h ∈ Xs s :=
  (Xs s).sub_mem (nullTrilinearOp_mem_Xs hs hf hg hh)
    ((Xs s).smul_mem σ (algCubicTrilinearOp_mem_Xs hs hf hg hh))
theorem norm_cubicTrilinearOp_le {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (f g h : CircleSobolev s ℂ) :
    ‖cubicTrilinearOp hs σ f g h‖ ≤ cubicConst s σ * ‖f‖ * ‖g‖ * ‖h‖ := by
  rw [cubicTrilinearOp_apply, cubicConst_def]
  exact ((norm_sub_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])).trans
    ((add_le_add (norm_nullTrilinearOp_le hs f g h) (mul_le_mul_of_nonneg_left
      (norm_algCubicTrilinearOp_le hs f g h) (abs_nonneg σ))).trans_eq (by ring))
/-- The continuous $\mathbb{R}$-trilinear cubic operator $\mathcal{Q}_\sigma$ on $X^s$. -/
def cubicTrilinearXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) : Xs s →L[ℝ] Xs s →L[ℝ] Xs s →L[ℝ] Xs s :=
  restrictTrilinearXs (cubicTrilinearOp hs σ)
    (fun f g h ↦ cubicTrilinearOp_mem_Xs hs σ f.2 g.2 h.2)
    (cubicConst s σ) (cubicConst_nonneg s σ) (norm_cubicTrilinearOp_le hs σ)
@[simp] theorem coe_cubicTrilinearXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (f g h : Xs s) :
    ((cubicTrilinearXs hs σ f g h : Xs s) : CircleSobolev s ℂ) =
      cubicTrilinearOp hs σ f.1 g.1 h.1 := (rfl)
theorem coeff_cubicTrilinearOp_nonpos {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    (f g h : CircleSobolev s ℂ) {m : ℤ} (hm : m ≤ 0) :
    (cubicTrilinearOp hs σ f g h).coeff m = 0 :=
  mem_HPlus_iff.mp (cubicTrilinearOp_mem_HPlus hs σ f g h) m hm
/-- Fourier coefficient of $\mathcal{Q}_\sigma(f, g, h)$ at $m \ge 1$ ($f, g, h \in H^s_+$). -/
theorem coeff_cubicTrilinearOp_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    {f g h : CircleSobolev s ℂ} (hf : f ∈ HPlus s) (hg : g ∈ HPlus s) (hh : h ∈ HPlus s)
    {m : ℤ} (hm : 1 ≤ m) :
    (cubicTrilinearOp hs σ f g h).coeff m = ∑' p : {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j},
      if 1 ≤ m - p.1.1 + p.2.1 then
        ((((nullSymbol p.1.1 p.2.1 (m - p.1.1 + p.2.1) m : ℤ) : ℝ) - σ : ℝ) : ℂ) *
          f.coeff p.1.1 * star (g.coeff p.2.1) * h.coeff (m - p.1.1 + p.2.1) else 0 := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  rw [cubicTrilinearOp_apply, CircleSobolev.coeff_sub, Pi.sub_apply,
    CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
    coeff_nullTrilinearOp_pos hs f g h hm, algCubicTrilinearOp_apply, coeff_projPlus,
    ite_eq_left_iff.mpr fun h_abs ↦ absurd hm h_abs,
    coeff_mul_circleConj_mul_eq_tsum (by linarith) f g h m]
  have halg_sum : Summable fun p : Pos2 ↦ if 1 ≤ m - p.1.1 + p.2.1 then
      f.coeff p.1.1 * star (g.coeff p.2.1) * h.coeff (m - p.1.1 + p.2.1) else 0 :=
    Summable.of_norm_bounded ((summable_triple_coeff_norm (by linarith) f g h m).comp_injective
      posPair_injective) fun _ ↦ by dsimp only [Function.comp_apply]; split_ifs <;>
        [simp only [norm_mul, norm_star, le_rfl]; (rw [norm_zero]; positivity)]
  have halg_eq : (∑' p : ℤ × ℤ, f.coeff p.1 * star (g.coeff p.2) * h.coeff (m - p.1 + p.2)) =
      ∑' p : Pos2, if 1 ≤ m - p.1.1 + p.2.1 then
        f.coeff p.1.1 * star (g.coeff p.2.1) * h.coeff (m - p.1.1 + p.2.1) else 0 := by
    rw [tsum_pos_subtype_eq_tsum_prod (F := fun p : ℤ × ℤ ↦ if 1 ≤ m - p.1 + p.2 then
      f.coeff p.1 * star (g.coeff p.2) * h.coeff (m - p.1 + p.2) else 0) (fun p _ ↦ by
        split_ifs <;> [skip; rfl]; by_cases hp1 : 1 ≤ p.1 <;>
          [simp [mem_HPlus_iff.mp hg p.2 (by omega)]; simp [mem_HPlus_iff.mp hf p.1 (by omega)]])]
    exact tsum_congr fun p ↦ by by_cases hl : 1 ≤ m - p.1 + p.2 <;>
      [simp [hl]; simp [hl, mem_HPlus_iff.mp hh (m - p.1 + p.2) (by omega)]]
  change (∑' p, nullTerm m f g h p) - (σ : ℂ) * _ = _
  rw [halg_eq, ← (halg_sum.hasSum.mul_left (σ : ℂ)).tsum_eq,
    ← (summable_nullTerm hs hm f g h).tsum_sub (halg_sum.mul_left (σ : ℂ))]
  exact tsum_congr fun _ ↦ by simp only [nullTerm]; split_ifs <;> [(push_cast; ring); simp]
/-- Diagonal cubic operator $\mathcal{C}_\sigma[u] := \mathcal{Q}_\sigma(u, u, u)$ ($s > 3/2$). -/
def cubicOp {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  cubicTrilinearOp hs σ u u u
theorem cubicOp_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) :
    cubicOp hs σ u = cubicTrilinearOp hs σ u u u := (rfl)
/-- The diagonal cubic operator $\mathcal{C}_\sigma$ restricted to $X^s$. -/
def cubicOpXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : Xs s) : Xs s := cubicTrilinearXs hs σ u u u
theorem cubicOpXs_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : Xs s) :
    cubicOpXs hs σ u = cubicTrilinearXs hs σ u u u := (rfl)
@[simp] theorem coe_cubicOpXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : Xs s) :
    ((cubicOpXs hs σ u : Xs s) : CircleSobolev s ℂ) = cubicOp hs σ u.1 := (rfl)
theorem cubicOp_mem_HPlus {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) :
    cubicOp hs σ u ∈ HPlus s := cubicTrilinearOp_mem_HPlus hs σ u u u
theorem cubicOp_mem_Xs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {u : CircleSobolev s ℂ} (hu : u ∈ Xs s) :
    cubicOp hs σ u ∈ Xs s := cubicTrilinearOp_mem_Xs hs σ hu hu hu
/-- Compatibility of `cubicOp` and `localCubicOp` on $H^s_+$ ($s > 3/2$). -/
theorem inclusion_cubicOp_eq_localCubicOp {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) :
    CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (cubicOp hs σ u) = localCubicOp hs σ u := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩; have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
  ext n; rw [CircleSobolev.coeff_inclusion, cubicOp_def, cubicTrilinearOp_apply,
    CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_real_smul, Pi.smul_apply,
    localCubicOp_def, CircleSobolev.coeff_sub, Pi.sub_apply, ← nullOp_def hs u,
    ← inclusion_nullOp hs hu, CircleSobolev.coeff_inclusion, algCubicTrilinearOp_apply,
    CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  congr 1; simp only [coeff_projPlus]; split_ifs <;> [skip; simp]
  rw [← CircleSobolev.coeff_inclusion (by linarith : s - 1 ≤ s)]; congr 1
  simp only [CircleSobolev.mul_def, TauCeti.PDE.inclusion_circleConj,
    ← CircleSobolev.convolution_inclusion (by linarith : 1 / 2 < s - 1) (by linarith)]
theorem norm_cubicOp_le {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) :
    ‖cubicOp hs σ u‖ ≤ cubicConst s σ * ‖u‖ ^ 3 := by
  rw [cubicOp_def]; exact (norm_cubicTrilinearOp_le hs σ u u u).trans_eq (by ring)
theorem norm_cubicOpXs_le {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : Xs s) :
    ‖cubicOpXs hs σ u‖ ≤ cubicConst s σ * ‖u‖ ^ 3 := norm_cubicOp_le hs σ u.1
private lemma analyticAt_trilinear_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (u : E) : AnalyticAt ℝ (fun v : E ↦ T v v v) u :=
  have hid : AnalyticAt ℝ (fun v : E ↦ v) u := analyticAt_id
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear (T u u, u)).comp₂
    ((T.analyticAt_bilinear (u, u)).comp₂ hid hid) hid
private lemma hasFDerivAt_trilinear_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (u : E) :
    HasFDerivAt (fun v : E ↦ T v v v) (T u u + ((T u).flip u + (T.flip u).flip u)) u :=
  (show (T u u + ((T u).flip u + (T.flip u).flip u)) = (T u u).comp (ContinuousLinearMap.id ℝ E) +
        ((T u).comp (ContinuousLinearMap.id ℝ E) + T.flip u).flip u by ext v; simp) ▸
    (T.hasFDerivAt.clm_apply (hasFDerivAt_id u)).clm_apply (hasFDerivAt_id u)
/-- Real analyticity of $\mathcal{C}_\sigma$ on $X^s$ for $s > 3/2$. -/
theorem analyticAt_cubicOpXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : Xs s) :
    AnalyticAt ℝ (cubicOpXs hs σ) u :=
  funext (cubicOpXs_def hs σ) ▸ analyticAt_trilinear_diag (cubicTrilinearXs hs σ) u
theorem analyticOnNhd_cubicOpXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) :
    AnalyticOnNhd ℝ (cubicOpXs hs σ) Set.univ := fun u _ ↦ analyticAt_cubicOpXs hs σ u
/-- Explicit Fréchet derivative of $\mathcal{C}_\sigma$ on $X^s$ at $u \in X^s$. -/
theorem hasFDerivAt_cubicOpXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (u : Xs s) :
    HasFDerivAt (cubicOpXs hs σ) (cubicTrilinearXs hs σ u u + ((cubicTrilinearXs hs σ u).flip u +
      ((cubicTrilinearXs hs σ).flip u).flip u)) u :=
  funext (cubicOpXs_def hs σ) ▸ hasFDerivAt_trilinear_diag (cubicTrilinearXs hs σ) u
/-- Single-mode evaluation $\mathcal{C}_\sigma[e^{ikx}] = (k - \sigma) e^{ikx}$ ($k \ge 1$). -/
theorem cubicOpXs_modeXs {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    cubicOpXs hs σ (modeXs s k (by exact_mod_cast hk)) =
      ((k : ℝ) - σ) • modeXs s k (by exact_mod_cast hk) := by
  have hk' : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  apply Subtype.ext; ext m; simp only [coe_cubicOpXs, cubicOp_def, coe_modeXs, Submodule.coe_smul,
    CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul, coeff_modeVec]
  by_cases hm : 1 ≤ m; swap
  · rw [coeff_cubicTrilinearOp_nonpos hs σ _ _ _ (by omega)]; simp [show m ≠ (k : ℤ) by omega]
  have hmem : modeVec s (k : ℤ) ∈ HPlus s := mem_HPlus_of_mem_Xs (modeVec_mem_Xs hk')
  rw [coeff_cubicTrilinearOp_apply hs σ hmem hmem hmem hm]; by_cases hmk : m = (k : ℤ)
  · subst hmk; rw [tsum_eq_single (⟨(k : ℤ), hk'⟩, ⟨(k : ℤ), hk'⟩)]
    · simp [nullSymbol_def, show k ≠ 0 by omega]
    · rintro ⟨⟨i, _⟩, ⟨j, _⟩⟩ hne; split_ifs <;> [skip; rfl]
      by_cases hik : i = (k : ℤ) <;> [by_cases hjk : j = (k : ℤ); simp [hik]] <;>
        [exact absurd (by ext <;> assumption) hne; simp [hjk]]
  · refine ((tsum_congr fun p ↦ ?_).trans tsum_zero).trans (by simp [hmk])
    split_ifs <;> [skip; rfl]
    by_cases hp1 : p.1.1 = (k : ℤ) <;> [by_cases hp2 : p.2.1 = (k : ℤ); simp [hp1]] <;>
      [(rw [hp1, hp2]; simp [hmk]); simp [hp2]]
/-- Traveling-wave map $\mathcal{F}(\Phi, \lambda) := -c(\lambda)\Phi + \omega\Lambda^{-1}\Phi -
\mathcal{C}_\sigma[\Phi]$ on $X^s \times \mathbb{R}$ ($s > 3/2$). -/
def travelingWaveMap {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (Φ : Xs s) (lam : ℝ) : Xs s :=
  -waveSpeed ω σ k lam • Φ + ω • lambdaInvXs s Φ - cubicOpXs hs σ Φ
theorem travelingWaveMap_def {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (Φ : Xs s) (lam : ℝ) :
    travelingWaveMap hs ω σ k Φ lam =
      -waveSpeed ω σ k lam • Φ + ω • lambdaInvXs s Φ - cubicOpXs hs σ Φ := (rfl)
/-- Norm bound for the traveling-wave map $\mathcal{F}(u, \lambda)$ in $X^s$ for $s > 3/2$. -/
theorem norm_travelingWaveMap_le {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (Φ : Xs s) (lam : ℝ) :
    ‖travelingWaveMap hs ω σ k Φ lam‖ ≤
      (|ω| / (k : ℝ) + |lam| * |(k : ℝ) - σ| + |ω|) * ‖Φ‖ + cubicConst s σ * ‖Φ‖ ^ 3 := by
  rw [travelingWaveMap_def]
  have hc : ‖-waveSpeed ω σ k lam • Φ‖ ≤ (|ω| / (k : ℝ) + |lam| * |(k : ℝ) - σ|) * ‖Φ‖ := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, waveSpeed_def]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans_eq
      (by rw [abs_div, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), abs_mul])) (norm_nonneg Φ)
  have hl : ‖ω • lambdaInvXs s Φ‖ ≤ |ω| * ‖Φ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_lambdaInvXs_le s Φ) (by positivity)
  exact (((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
    (add_le_add (add_le_add hc hl) (norm_cubicOpXs_le hs σ Φ))).trans_eq (by ring)
theorem norm_travelingWaveMap_le_of_nonneg {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ)
    (Φ : Xs s) {lam : ℝ} (hlam : 0 ≤ lam) : ‖travelingWaveMap hs ω σ k Φ lam‖ ≤
      (|ω| / (k : ℝ) + lam * |(k : ℝ) - σ| + |ω|) * ‖Φ‖ + cubicConst s σ * ‖Φ‖ ^ 3 := by
  simpa only [abs_of_nonneg hlam] using norm_travelingWaveMap_le hs ω σ k Φ lam
theorem analyticAt_travelingWaveMap {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (p : Xs s × ℝ) :
    AnalyticAt ℝ (fun q : Xs s × ℝ ↦ travelingWaveMap hs ω σ k q.1 q.2) p := by
  rw [show (fun q : Xs s × ℝ ↦ travelingWaveMap hs ω σ k q.1 q.2) =
      fun q : Xs s × ℝ ↦ (-(ω / (k : ℝ))) • q.1 + ((k : ℝ) - σ) • (q.2 • q.1) +
        ω • lambdaInvXs s q.1 - cubicOpXs hs σ q.1 by
    ext q n; simp only [travelingWaveMap_def, waveSpeed_def, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, CircleSobolev.coeff_sub, CircleSobolev.coeff_add,
      CircleSobolev.coeff_real_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast; ring]; exact (((analyticAt_const.fun_smul analyticAt_fst).add
    (analyticAt_const.fun_smul (analyticAt_snd.fun_smul analyticAt_fst))).add
    (analyticAt_const.fun_smul (((lambdaInvXs s).analyticAt p.1).comp analyticAt_fst))).sub
    ((analyticAt_cubicOpXs hs σ p.1).comp analyticAt_fst)
/-- Real analyticity of $\mathcal{F} : X^s \times (0, \infty) \to X^s$ for $s > 3/2$. -/
theorem analyticOnNhd_travelingWaveMap {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) :
    AnalyticOnNhd ℝ (fun p : Xs s × ℝ ↦ travelingWaveMap hs ω σ k p.1 p.2)
      (Set.univ ×ˢ Set.Ioi 0) := fun p _ ↦ analyticAt_travelingWaveMap hs ω σ k p
/-- Vanishing of $\mathcal{F}$ on $\Phi_0(\lambda) = \sqrt{\lambda}e^{ikx}$ ($k \ge 1$). -/
theorem travelingWaveMap_trivialWave {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) : travelingWaveMap hs ω σ k (trivialWave s k hk lam) lam = 0 := by
  rw [travelingWaveMap_def, trivialWave_def]; have hk' : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  have hlinv : lambdaInvXs s (Real.sqrt lam • modeXs s k hk') =
      (Real.sqrt lam * (k : ℝ)⁻¹) • modeXs s k hk' := by
    rw [map_smul, lambdaInvXs_modeXs, smul_smul]; push_cast; rfl
  have hcub : cubicOpXs hs σ (Real.sqrt lam • modeXs s k hk') =
      (Real.sqrt lam ^ 3 * ((k : ℝ) - σ)) • modeXs s k hk' := by
    rw [cubicOpXs_def, map_smul]; simp only [smul_apply, map_smul]
    rw [← cubicOpXs_def, cubicOpXs_modeXs hs σ hk, smul_smul, smul_smul, smul_smul]; ring_nf
  rw [hlinv, hcub, smul_smul, smul_smul, ← add_smul, ← sub_smul,
    show Real.sqrt lam ^ 3 = lam * Real.sqrt lam by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hlam.le], waveSpeed_def,
    show -(ω / (k : ℝ) - lam * ((k : ℝ) - σ)) * Real.sqrt lam +
      ω * (Real.sqrt lam * (k : ℝ)⁻¹) - lam * Real.sqrt lam * ((k : ℝ) - σ) = 0 by ring,
    zero_smul]

/-! ### 3. Singular Integral Equivalence -/

private lemma exists_rep_abs_le_pi (h : 𝕋) :
    ∃ x : ℝ, (x : 𝕋) = h ∧ |x| ≤ Real.pi ∧ ‖h‖ = |x| := by
  induction h using QuotientAddGroup.induction_on with | H y => ?_
  let q : ℤ := round ((2 * Real.pi)⁻¹ * y); let x : ℝ := y - (q : ℝ) * (2 * Real.pi)
  have hx_coe : (x : 𝕋) = (y : 𝕋) := by
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]; exact ⟨q, zsmul_eq_mul _ _⟩
  have hx_le : |x| ≤ Real.pi := by
    have hr : |(2 * Real.pi)⁻¹ * y - (q : ℝ)| ≤ 1 / 2 := abs_sub_round _
    rw [show x = 2 * Real.pi * ((2 * Real.pi)⁻¹ * y - (q : ℝ)) by
      dsimp only [x]; field_simp [Real.two_pi_pos.ne'], abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  exact ⟨x, hx_coe, hx_le, hx_coe ▸ (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi)
    Real.two_pi_pos.ne').2 (by rw [abs_of_pos Real.two_pi_pos]; linarith)⟩
/-- Lower bound $1 - \cos h \ge \frac{2}{\pi^2} \|h\|^2$ on `AddCircle (2 * Real.pi)`. -/
theorem two_div_pi_sq_mul_norm_sq_le_one_sub_cos (h : AddCircle (2 * Real.pi)) :
    2 / Real.pi ^ 2 * ‖h‖ ^ 2 ≤ 1 - (fourier (T := 2 * Real.pi) 1 h).re := by
  obtain ⟨x, rfl, hx_le, hnorm⟩ := exists_rep_abs_le_pi h
  have hfour : (e𝕋 1 (x : 𝕋)).re = Real.cos x := by
    rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (x : ℂ) * Complex.I by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      Complex.exp_ofReal_mul_I_re]
  rw [hnorm, sq_abs, hfour]; linarith [Real.cos_le_one_sub_mul_cos_sq hx_le]
private lemma haarAddCircle_singleton_zero : μ𝕋 ({0} : Set 𝕋) = 0 := by simp
private lemma fourier_apply_neg (k : ℤ) (h : 𝕋) : e𝕋 k (-h) = star (e𝕋 k h) := by
  rw [fourier_apply, smul_neg, fourier_neg', Complex.star_def]
private def fejerQuot (n : ℤ) (h : 𝕋) : ℝ := (1 - (e𝕋 n h).re) / (1 - (e𝕋 1 h).re)
private lemma fejerQuot_neg (n : ℤ) (h : 𝕋) : fejerQuot (-n) h = fejerQuot n h := by
  simp [fejerQuot, Complex.conj_re]
private lemma fejerQuot_ae_eq_norm_sq (m : ℕ) :
    fejerQuot (m : ℤ) =ᵐ[μ𝕋] fun h ↦ ‖∑ k ∈ Finset.range m, e𝕋 (k : ℤ) h‖ ^ 2 := by
  filter_upwards [show ∀ᵐ h : 𝕋 ∂μ𝕋, h ≠ 0 by rw [ae_iff]; simp]
    with h hh
  have hden : 0 < 1 - (e𝕋 1 h).re :=
    (by have := norm_pos_iff.mpr hh; positivity : 0 < 2 / Real.pi ^ 2 * ‖h‖ ^ 2).trans_le
      (two_div_pi_sq_mul_norm_sq_le_one_sub_cos h)
  have hsq (w : ℂ) (hw : ‖w‖ = 1) : ‖w - 1‖ ^ 2 = 2 * (1 - w.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hw,
      Complex.normSq_one, Complex.mul_re]; simp; ring
  have hzpow (n : ℤ) : e𝕋 n h = (e𝕋 1 h) ^ n := by
    induction h using QuotientAddGroup.induction_on with | H x => ?_
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hnorm_eq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (show
    (e𝕋 1 h - 1) * (∑ k ∈ Finset.range m, e𝕋 (k : ℤ) h) = e𝕋 (m : ℤ) h - 1 by
      rw [hzpow m, zpow_natCast, Finset.sum_congr rfl fun k _ ↦ by rw [hzpow k, zpow_natCast],
        mul_comm]; exact geom_sum_mul _ m)
  rw [norm_mul, mul_pow, hsq _ (by rw [fourier_apply, Circle.norm_coe]),
    hsq _ (by rw [fourier_apply, Circle.norm_coe])] at hnorm_eq
  rw [fejerQuot, div_eq_iff hden.ne']; linarith
private lemma integrable_fejerQuot (n : ℤ) : Integrable (fejerQuot n) μ𝕋 := by
  have hnat (m : ℕ) : Integrable (fejerQuot (m : ℤ)) μ𝕋 :=
    ((by fun_prop : Continuous fun h : 𝕋 ↦ ‖∑ k ∈ Finset.range m, e𝕋 (k : ℤ) h‖ ^ 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (fejerQuot_ae_eq_norm_sq m).symm; rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; exact hnat n
  · lift -n to ℕ using (by omega : 0 ≤ -n) with m hm
    exact (show fejerQuot n = fejerQuot (m : ℤ) by ext h; rw [← fejerQuot_neg, hm]) ▸ hnat m
/-- Fejér identity: $\frac{1}{2\pi}\int_0^{2\pi}\frac{1-\cos(nh)}{1-\cos h}\,dh = |n|$. -/
theorem fejer_integral_eq_abs (n : ℤ) : ∫ h : AddCircle (2 * Real.pi),
      (1 - (fourier (T := 2 * Real.pi) n h).re) /
        (1 - (fourier (T := 2 * Real.pi) 1 h).re) ∂AddCircle.haarAddCircle = |(n : ℝ)| := by
  have hnat (m : ℕ) : ∫ h, fejerQuot (m : ℤ) h ∂μ𝕋 = (m : ℝ) := by
    rw [integral_congr_ae (fejerQuot_ae_eq_norm_sq m)]
    have hF_sq (h : 𝕋) : ‖∑ k ∈ Finset.range m, e𝕋 (k : ℤ) h‖ ^ 2 =
        (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, e𝕋 (j : ℤ) h * star (e𝕋 (k : ℤ) h)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, Complex.star_def, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hint_jk (j k : ℕ) : Integrable (fun h : 𝕋 ↦ e𝕋 (j : ℤ) h * star (e𝕋 (k : ℤ) h)) μ𝕋 :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [hF_sq]; change (∫ h : 𝕋, Complex.reCLM _ ∂μ𝕋) = (m : ℝ)
    rw [Complex.reCLM.integral_comp_comm (integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hint_jk j k), Complex.reCLM_apply,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
    simp_rw [integral_finsetSum _ fun k _ ↦ hint_jk _ k]
    have hjk (j k : ℕ) : (∫ h : 𝕋, e𝕋 (j : ℤ) h * star (e𝕋 (k : ℤ) h) ∂μ𝕋) =
        if j = k then 1 else 0 := by
      rw [show (fun h : 𝕋 ↦ e𝕋 (j : ℤ) h * star (e𝕋 (k : ℤ) h)) = fun h ↦
        e𝕋 (-(k : ℤ)) h * e𝕋 (j : ℤ) h from funext fun h ↦ by rw [fourier_neg, Complex.star_def,
          mul_comm]]; change fourierCoeff (e𝕋 (j : ℤ)) (k : ℤ) = _; rw [fourierCoeff_fourier]
      by_cases h : j = k <;> [simp [h]; simp [h, Ne.symm (by exact_mod_cast h : (j : ℤ) ≠ k)]]
    simp only [hjk, Finset.sum_ite_eq, Finset.mem_range, Complex.re_sum]
    rw [Finset.sum_congr rfl fun j hj ↦ (by simp [Finset.mem_range.mp hj] :
      (if j < m then (1 : ℂ) else 0).re = (1 : ℝ))]; simp
  change ∫ h : 𝕋, fejerQuot n h ∂μ𝕋 = |(n : ℝ)|; rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; simpa using hnat n
  · lift -n to ℕ using (by omega : 0 ≤ -n) with m hm
    rw [show (fun h ↦ fejerQuot n h) = fun h ↦ fejerQuot (m : ℤ) h from
      funext fun h ↦ by rw [← fejerQuot_neg, hm], hnat m, abs_of_neg (by exact_mod_cast hn)]
    linarith [show (-n : ℝ) = (m : ℝ) by exact_mod_cast hm.symm]
private lemma norm_one_sub_fourier_le (k : ℤ) (h : 𝕋) : ‖1 - e𝕋 k h‖ ≤ |(k : ℝ)| * ‖h‖ := by
  have h1 := TauCeti.norm_fourier_sub_one_le (T := 2 * Real.pi) k h
  rw [TauCeti.norm_two_pi_I_mul_intCast_div Real.two_pi_pos, div_self Real.two_pi_pos.ne',
    one_mul, norm_sub_rev] at h1; exact h1
private lemma norm_one_sub_fourier_le_two (k : ℤ) (h : 𝕋) : ‖1 - e𝕋 k h‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [norm_one, fourier_apply, Circle.norm_coe]; norm_num)
private def singKernel (i j l : ℤ) (h : 𝕋) : ℂ :=
  (1 - e𝕋 i h) * (1 - e𝕋 (-j) h) * (1 - e𝕋 l h) / ((1 - (e𝕋 1 h).re : ℝ) : ℂ)
private lemma norm_singKernel_le (i j l : ℤ) (h : 𝕋) :
    ‖singKernel i j l h‖ ≤ Real.pi ^ 2 * |(i : ℝ)| * |(j : ℝ)| := by
  by_cases hh : h = 0
  · subst hh; rw [singKernel]; simp only [fourier_apply, smul_zero, AddCircle.toCircle_zero,
      Circle.coe_one, sub_self, mul_zero, Complex.one_re, Complex.ofReal_zero, div_zero,
      norm_zero]; positivity
  have hden_ge := two_div_pi_sq_mul_norm_sq_le_one_sub_cos h
  have hden_pos : 0 < 1 - (e𝕋 1 h).re :=
    (by have := norm_pos_iff.mpr hh; positivity : 0 < 2 / Real.pi ^ 2 * ‖h‖ ^ 2).trans_le hden_ge
  have h1 := norm_one_sub_fourier_le i h
  have h2 : ‖1 - e𝕋 (-j) h‖ ≤ |(j : ℝ)| * ‖h‖ := by simpa using norm_one_sub_fourier_le (-j) h
  have h3 := norm_one_sub_fourier_le_two l h
  rw [singKernel, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le, div_le_iff₀ hden_pos]
  exact (by gcongr : _ ≤ (|(i : ℝ)| * ‖h‖) * (|(j : ℝ)| * ‖h‖) * 2).trans
    ((by field_simp [Real.pi_ne_zero] : _ = Real.pi ^ 2 * |(i : ℝ)| * |(j : ℝ)| *
      (2 / Real.pi ^ 2 * ‖h‖ ^ 2)).trans_le (by gcongr))
private lemma integrable_singKernel (i j l : ℤ) : Integrable (singKernel i j l) μ𝕋 :=
  Integrable.of_bound ((by fun_prop : Measurable fun h : 𝕋 ↦ (1 - e𝕋 i h) * (1 - e𝕋 (-j) h) *
    (1 - e𝕋 l h) / ((1 - (e𝕋 1 h).re : ℝ) : ℂ)).aestronglyMeasurable)
    (Real.pi ^ 2 * |(i : ℝ)| * |(j : ℝ)|) (Eventually.of_forall (norm_singKernel_le i j l))
private lemma re_singKernel_eq (i j l : ℤ) (h : 𝕋) :
    (singKernel i j l h).re = fejerQuot i h + fejerQuot j h + fejerQuot l h -
      fejerQuot (i - j) h - fejerQuot (l - j) h - fejerQuot (i + l) h +
      fejerQuot (i - j + l) h := by
  let z (k : ℤ) := e𝕋 k h; have hz (a b : ℤ) : z a * z b = z (a + b) := (fourier_add).symm
  have h1 : z i * z (-j) = z (i - j) := by rw [hz, ← sub_eq_add_neg]
  have h2 : z (-j) * z l = z (l - j) := by rw [hz, show -j + l = l - j by ring]
  have hexp : (1 - z i) * (1 - z (-j)) * (1 - z l) =
      1 - z i - z (-j) - z l + z (i - j) + z (l - j) + z (i + l) - z (i - j + l) := by
    rw [← show z i * z (-j) * z l = z (i - j + l) by rw [h1, hz], ← h1, ← h2, ← hz i l]; ring
  rw [singKernel]; change ((1 - z i) * (1 - z (-j)) * (1 - z l) / ((1 - (z 1).re : ℝ) : ℂ)).re = _
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, hexp]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, fejerQuot, z, div_eq_mul_inv,
    show (e𝕋 (-j) h).re = (e𝕋 j h).re by simp]; ring
private lemma integral_singKernel_eq (i j l : ℤ) :
    (1 / (2 : ℂ)) * ∫ h : 𝕋, singKernel i j l h ∂μ𝕋 =
      ((((|(i : ℝ)| + |(j : ℝ)| + |(l : ℝ)| - |(i - j : ℝ)| - |(l - j : ℝ)| - |(i + l : ℝ)| +
        |(i - j + l : ℝ)|) / 2 : ℝ) : ℂ)) := by
  have hint := integrable_singKernel i j l
  have h2 : (2 : ℂ) * ∫ h, singKernel i j l h ∂μ𝕋 =
      ∫ h, (((2 * (singKernel i j l h).re : ℝ) : ℂ)) ∂μ𝕋 := by
    rw [two_mul]; nth_rw 2 [(integral_neg_eq_self (singKernel i j l) μ𝕋).symm]
    rw [← integral_add hint hint.comp_neg]
    exact integral_congr_ae (Eventually.of_forall fun h ↦ by
      dsimp only; rw [show singKernel i j l (-h) = star (singKernel i j l h) by
        simp only [singKernel, fourier_apply_neg, Complex.star_def, Complex.conj_re, map_div₀,
          map_mul, map_sub, map_one, Complex.conj_ofReal]]
      apply Complex.ext <;> simp [two_mul])
  have hre_int : ∫ h : 𝕋, (singKernel i j l h).re ∂μ𝕋 =
      |(i : ℝ)| + |(j : ℝ)| + |(l : ℝ)| - |(i - j : ℝ)| - |(l - j : ℝ)| - |(i + l : ℝ)| +
        |(i - j + l : ℝ)| := by
    simp_rw [re_singKernel_eq i j l]; have hq := integrable_fejerQuot
    have h1 := (hq i).add (hq j); have h2' := h1.add (hq l); have h3 := h2'.sub (hq (i - j))
    have h4 := h3.sub (hq (l - j)); have h5 := h4.sub (hq (i + l))
    simp only [Pi.add_def, Pi.sub_def] at h1 h2' h3 h4 h5
    rw [integral_add h5 (hq (i - j + l)), integral_sub h4 (hq (i + l)),
      integral_sub h3 (hq (l - j)), integral_sub h2' (hq (i - j)), integral_add h1 (hq l),
      integral_add (hq i) (hq j)]; simp only [fejerQuot, fejer_integral_eq_abs]; push_cast; ring
  have hint_re : Integrable (fun h ↦ 2 * (singKernel i j l h).re) μ𝕋 := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integrable_comp hint).const_mul (2 : ℝ)
  have hof : (∫ h, (((2 * (singKernel i j l h).re : ℝ) : ℂ)) ∂μ𝕋) =
      (((2 * ∫ h, (singKernel i j l h).re ∂μ𝕋 : ℝ) : ℂ)) := by
    simpa [Complex.ofRealCLM_apply, integral_const_mul] using
      Complex.ofRealCLM.integral_comp_comm hint_re
  have hhalf := congrArg (fun z : ℂ ↦ (1 / (4 : ℂ)) * z) (h2.trans hof)
  rw [← mul_assoc, show (1 / (4 : ℂ)) * (2 : ℂ) = 1 / (2 : ℂ) by norm_num, hre_int] at hhalf
  refine hhalf.trans ?_; push_cast; ring
/-- Singular integral part
$\frac{1}{4\pi}\int_0^{2\pi} \frac{|u(x)-u(y)|^2(u(x)-u(y))}{1-\cos(x-y)}\,dy$ ($s > 1/2$). -/
def singularIntegralPart {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  let U := CircleSobolev.toContinuousMap (2 * Real.pi) hs u
  (1 / (4 * Real.pi) : ℝ) • ∫ y : AddCircle (2 * Real.pi),
    ((‖U x - U y‖ ^ 2 : ℝ) : ℂ) * (U x - U y) /
      ((1 - (fourier (T := 2 * Real.pi) 1 (x - y)).re : ℝ) : ℂ)
theorem singularIntegralPart_def {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ)
    (x : AddCircle (2 * Real.pi)) : singularIntegralPart hs u x = let U := toC hs u
      (1 / (4 * Real.pi) : ℝ) • ∫ y : 𝕋,
        ((‖U x - U y‖ ^ 2 : ℝ) : ℂ) * (U x - U y) / ((1 - (e𝕋 1 (x - y)).re : ℝ) : ℂ) := (rfl)
/-- Full integrand inside $\mathbb{P}_+[\cdots]$ for `singularCubicIntegrand`. -/
def singularCubicIntegrand {s : ℝ} (hs : 1 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  let U := CircleSobolev.toContinuousMap (2 * Real.pi) hs u
  singularIntegralPart hs u x - (σ : ℂ) * ((‖U x‖ ^ 2 : ℝ) : ℂ) * U x
theorem singularCubicIntegrand_def {s : ℝ} (hs : 1 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ)
    (x : AddCircle (2 * Real.pi)) : singularCubicIntegrand hs σ u x = let U := toC hs u
      singularIntegralPart hs u x - (σ : ℂ) * ((‖U x‖ ^ 2 : ℝ) : ℂ) * U x := (rfl)
private lemma toContinuousMap_sub_eq_tsum {s : ℝ} (hs' : 1 / 2 < s) (u : Hs s) (x y : 𝕋) :
    toC hs' u x - toC hs' u y = ∑' n : ℤ, (e𝕋 n x - e𝕋 n y) • u.coeff n := by
  have hsum := CircleSobolev.summable_norm_coeff hs' u
  rw [CircleSobolev.toContinuousMap_apply, CircleSobolev.toContinuousMap_apply,
    ← (hsum.of_norm_bounded fun _ ↦ by simp [fourier_apply]).tsum_sub
      (hsum.of_norm_bounded fun _ ↦ by simp [fourier_apply])]
  exact tsum_congr fun _ ↦ (sub_smul _ _ _).symm
theorem integrable_singularIntegralPart {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ)
    (x : AddCircle (2 * Real.pi)) : Integrable (fun y : AddCircle (2 * Real.pi) ↦
      ((‖CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u x -
          CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u y‖ ^ 2 : ℝ) : ℂ) *
        (CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u x -
          CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u y) /
        ((1 - (fourier (T := 2 * Real.pi) 1 (x - y)).re : ℝ) : ℂ)) volume := by
  have hs' : 1 / 2 < s := by linarith
  let U := toC hs' u; let L : ℝ := ∑' n : ℤ, (1 + |(n : ℝ)|) * ‖u.coeff n‖
  have hL0 : 0 ≤ L := tsum_nonneg fun _ ↦ by positivity
  have hLip (y : 𝕋) : ‖U x - U y‖ ≤ L * ‖x - y‖ := by
    have hsub : Summable fun n : ℤ ↦ ‖(e𝕋 n x - e𝕋 n y) • u.coeff n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right
          (norm_sub_le _ _ |>.trans_eq (by simp [fourier_apply]; norm_num)) (norm_nonneg _))
        ((CircleSobolev.summable_norm_coeff hs' u).mul_left 2)
    rw [toContinuousMap_sub_eq_tsum hs' u x y]
    refine (norm_tsum_le_tsum_norm hsub).trans ((hsub.tsum_le_tsum (fun n ↦ ?_)
      ((summable_one_add_abs_mul_norm_coeff hs u).1.mul_right _)).trans_eq tsum_mul_right)
    have hfn := norm_one_sub_fourier_le n (x - y)
    have hn1 : |(n : ℝ)| ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_left zero_le_one
    rw [norm_smul, show e𝕋 n x - e𝕋 n y = e𝕋 n y * -(1 - e𝕋 n (x - y)) by
        rw [mul_neg, mul_sub, mul_one, ← TauCeti.fourier_apply_add, add_sub_cancel]; ring,
      norm_mul, norm_neg, fourier_apply, Circle.norm_coe, one_mul]
    exact (mul_le_mul_of_nonneg_right hfn (norm_nonneg _)).trans
      ((by gcongr : _ ≤ (1 + |(n : ℝ)|) * ‖x - y‖ * ‖u.coeff n‖).trans_eq (by ring))
  refine Integrable.of_bound ((by fun_prop : Measurable fun y : 𝕋 ↦
      ((‖U x - U y‖ ^ 2 : ℝ) : ℂ) * (U x - U y) /
        ((1 - (e𝕋 1 (x - y)).re : ℝ) : ℂ)).aestronglyMeasurable)
    (Real.pi ^ 2 / 2 * L ^ 3 * Real.pi) (Eventually.of_forall fun y ↦ ?_)
  by_cases hxy : x - y = 0
  · obtain rfl : x = y := sub_eq_zero.mp hxy
    rw [sub_self, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul, zero_div,
      norm_zero]; positivity
  have hcos := two_div_pi_sq_mul_norm_sq_le_one_sub_cos (x - y)
  have hden_pos : 0 < 1 - (e𝕋 1 (x - y)).re := (by have := norm_pos_iff.mpr hxy; positivity :
      0 < 2 / Real.pi ^ 2 * ‖x - y‖ ^ 2).trans_le hcos
  have hxy_le : ‖x - y‖ ≤ Real.pi := let ⟨_, _, hx, hn⟩ := exists_rep_abs_le_pi (x - y); hn ▸ hx
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_le_iff₀ hden_pos]
  calc ‖U x - U y‖ ^ 2 * ‖U x - U y‖ = ‖U x - U y‖ ^ 3 := by ring
    _ ≤ (L * ‖x - y‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hLip y) 3
    _ ≤ L ^ 3 * Real.pi * ‖x - y‖ ^ 2 := by
        rw [show (L * ‖x - y‖) ^ 3 = L ^ 3 * ‖x - y‖ * ‖x - y‖ ^ 2 by ring]; gcongr
    _ ≤ (Real.pi ^ 2 / 2 * L ^ 3 * Real.pi) * (1 - (e𝕋 1 (x - y)).re) :=
        (by field_simp [Real.pi_ne_zero] : L ^ 3 * Real.pi * ‖x - y‖ ^ 2 =
          (Real.pi ^ 2 / 2 * L ^ 3 * Real.pi) * (2 / Real.pi ^ 2 * ‖x - y‖ ^ 2)).trans_le
          (by gcongr)
private lemma singKernel_nullSymbol_coeff_eq {i j l : ℤ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l) :
    (|(i : ℝ)| + |(j : ℝ)| + |(l : ℝ)| - |(i - j : ℝ)| - |(l - j : ℝ)| - |(i + l : ℝ)| +
      |(i - j + l : ℝ)|) / 2 =
      if 1 ≤ i - j + l then (nullSymbol i j l (i - j + l) : ℝ) else 0 := by
  have hid := nullSymbol_symm_id (i := i) (j := j) (l := l) (m := i - j + l) (by ring)
  have hz : |i| + |j| + |l| - |i - j| - |l - j| - |i + l| + |i - j + l| =
      2 * if 1 ≤ i - j + l then nullSymbol i j l (i - j + l) else 0 := by
    rw [abs_of_nonneg (by omega : 0 ≤ i), abs_of_nonneg (by omega : 0 ≤ j),
      abs_of_nonneg (by omega : 0 ≤ l), abs_of_nonneg (by omega : 0 ≤ i + l)]
    split_ifs with hm
    · rw [abs_of_nonneg (by omega : 0 ≤ i - j + l)]; linarith [hid]
    · rw [abs_of_nonpos (by omega : i - j ≤ 0), abs_of_nonpos (by omega : l - j ≤ 0),
        abs_of_nonpos (by omega : i - j + l ≤ 0)]; ring
  have hr := congrArg (Int.cast (R := ℝ)) hz; push_cast at hr; linarith
private lemma diff_cube_div_eq_tsum_singKernel {s : ℝ} (hs' : 1 / 2 < s) (u : Hs s) (x h : 𝕋) :
    ((‖toC hs' u x - toC hs' u (x + h)‖ ^ 2 : ℝ) : ℂ) * (toC hs' u x - toC hs' u (x + h)) /
      ((1 - (e𝕋 1 h).re : ℝ) : ℂ) = ∑' p : ℤ × ℤ × ℤ, e𝕋 (p.1 - p.2.1 + p.2.2) x *
        u.coeff p.1 * star (u.coeff p.2.1) * u.coeff p.2.2 * singKernel p.1 p.2.1 p.2.2 h := by
  let U := toC hs' u; let a (n : ℤ) := e𝕋 n x * (1 - e𝕋 n h) * u.coeff n
  let b (j : ℤ) := star (a j); have ha_sum : Summable fun n : ℤ ↦ ‖a n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      dsimp only [a]; rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      exact mul_le_mul_of_nonneg_right (norm_one_sub_fourier_le_two n h) (norm_nonneg _))
      ((CircleSobolev.summable_norm_coeff hs' u).mul_left 2)
  have hb_sum : Summable fun j : ℤ ↦ ‖b j‖ := ha_sum.congr fun j ↦ (norm_star (a j)).symm
  have hdiff : U x - U (x + h) = ∑' n : ℤ, a n :=
    (toContinuousMap_sub_eq_tsum hs' u x (x + h)).trans <|
      tsum_congr fun n ↦ by simp only [a, smul_eq_mul, TauCeti.fourier_apply_add]; ring
  have hstar : star (U x - U (x + h)) = ∑' j : ℤ, b j := by
    rw [hdiff, Complex.star_def, ← Complex.conjCLE_apply]
    exact (ha_sum.of_norm.hasSum.mapL Complex.conjCLE.toContinuousLinearMap).tsum_eq.symm
  have hab_sum : Summable fun p : ℤ × ℤ ↦ ‖a p.1 * b p.2‖ :=
    (ha_sum.mul_of_nonneg hb_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun _ ↦ (norm_mul _ _).symm
  have h3_sum : Summable fun q : (ℤ × ℤ) × ℤ ↦ a q.1.1 * b q.1.2 * a q.2 :=
    (hab_sum.mul_of_nonneg ha_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
      fun _ ↦ by rw [norm_mul]
  let eassoc : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ := Equiv.mk (fun q ↦ (q.1.1, q.1.2, q.2))
    (fun p ↦ ((p.1, p.2.1), p.2.2)) (fun ⟨⟨_, _⟩, _⟩ ↦ rfl) (fun ⟨_, _, _⟩ ↦ rfl)
  rw [show ((‖U x - U (x + h)‖ ^ 2 : ℝ) : ℂ) * (U x - U (x + h)) =
      ((U x - U (x + h)) * star (U x - U (x + h))) * (U x - U (x + h)) by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
    hstar, hdiff, tsum_mul_tsum_of_summable_norm ha_sum hb_sum,
    tsum_mul_tsum_of_summable_norm hab_sum ha_sum, div_eq_mul_inv,
    ← (h3_sum.hasSum.mul_right (((1 - (e𝕋 1 h).re : ℝ) : ℂ)⁻¹)).tsum_eq, ← eassoc.tsum_eq]
  refine tsum_congr fun q ↦ ?_; dsimp only [eassoc, Equiv.coe_fn_mk]
  rw [show b q.1.2 = e𝕋 (-q.1.2) x * (1 - e𝕋 (-q.1.2) h) * star (u.coeff q.1.2) by
    simp only [b, a, Complex.star_def, map_mul, map_sub, map_one, ← fourier_neg]]
  dsimp only [a, singKernel]
  rw [show e𝕋 (q.1.1 - q.1.2 + q.2) x = e𝕋 q.1.1 x * e𝕋 (-q.1.2) x * e𝕋 q.2 x by
    rw [← fourier_add, ← fourier_add, ← sub_eq_add_neg], div_eq_mul_inv]; ring
/-- Pointwise Fourier equivalence for the singular integral part ($u \in H^s_+$, $s > 3/2$). -/
theorem singularIntegralPart_eq_toContinuousMap_nullOp {s : ℝ} (hs : 3 / 2 < s)
    {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) (x : AddCircle (2 * Real.pi)) :
    singularIntegralPart (by linarith) u x =
      CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) (nullOp hs u) x := by
  have hs' : 1 / 2 < s := by linarith
  let U := toC hs' u; rw [singularIntegralPart_def]
  change (1 / (4 * Real.pi) : ℝ) • ∫ y : 𝕋,
      ((‖U x - U y‖ ^ 2 : ℝ) : ℂ) * (U x - U y) / ((1 - (e𝕋 1 (x - y)).re : ℝ) : ℂ) = _
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_smul,
    show (1 / (4 * Real.pi) : ℝ) * (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]; ring]
  have hshift := integral_add_left_eq_self (μ := μ𝕋)
    (fun y ↦ ((‖U x - U y‖ ^ 2 : ℝ) : ℂ) * (U x - U y) / ((1 - (e𝕋 1 (x - y)).re : ℝ) : ℂ)) x
  simp_rw [show ∀ y : 𝕋, x - (x + y) = -y from fun y ↦ by abel,
    fourier_apply_neg 1, Complex.star_def, Complex.conj_re] at hshift
  rw [← hshift, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  let T (p : ℤ × ℤ × ℤ) (h : 𝕋) : ℂ := e𝕋 (p.1 - p.2.1 + p.2.2) x * u.coeff p.1 *
    star (u.coeff p.2.1) * u.coeff p.2.2 * singKernel p.1 p.2.1 p.2.2 h
  simp_rw [show ∀ y : 𝕋, ((‖U x - U (x + y)‖ ^ 2 : ℝ) : ℂ) * (U x - U (x + y)) /
      ((1 - (e𝕋 1 y).re : ℝ) : ℂ) = ∑' p : ℤ × ℤ × ℤ, T p y from
    fun y ↦ diff_cube_div_eq_tsum_singKernel hs' u x y]
  have hT_int (p : ℤ × ℤ × ℤ) : Integrable (T p) μ𝕋 :=
    (integrable_singKernel p.1 p.2.1 p.2.2).const_mul _
  have hT_norm : Summable fun p : ℤ × ℤ × ℤ ↦ ∫ h, ‖T p h‖ ∂μ𝕋 := by
    have h1 := summable_abs_mul_norm_coeff hs u
    have h12 := h1.mul_of_nonneg (CircleSobolev.summable_norm_coeff hs' u) (fun _ ↦ by positivity)
      (fun _ ↦ norm_nonneg _)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((h1.mul_of_nonneg h12 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (Real.pi ^ 2))
    refine (integral_mono (hT_int p).norm (integrable_const _) fun h ↦ ?_).trans_eq
      (by rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul]); have hsk := norm_singKernel_le p.1 p.2.1 p.2.2 h
    dsimp only [T]; simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_star]
    exact (by gcongr : _ ≤ ‖u.coeff p.1‖ * ‖u.coeff p.2.1‖ * ‖u.coeff p.2.2‖ *
      (Real.pi ^ 2 * |(p.1 : ℝ)| * |(p.2.1 : ℝ)|)).trans_eq (by ring)
  rw [← integral_tsum_of_summable_integral_norm hT_int hT_norm]; let F (p : ℤ × ℤ × ℤ) : ℂ :=
    if 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ p.1 - p.2.1 + p.2.2 then
      e𝕋 (p.1 - p.2.1 + p.2.2) x * ((nullSymbol p.1 p.2.1 p.2.2 (p.1 - p.2.1 + p.2.2) : ℂ) *
        u.coeff p.1 * star (u.coeff p.2.1) * u.coeff p.2.2) else 0
  have hterm_int (p : ℤ × ℤ × ℤ) : (1 / (2 : ℂ)) * ∫ h, T p h ∂μ𝕋 = F p := by
    dsimp only [T, F]; rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 : ℂ)), mul_assoc,
      integral_singKernel_eq p.1 p.2.1 p.2.2]; by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2
    · rw [singKernel_nullSymbol_coeff_eq hp.1 hp.2.1 hp.2.2]
      by_cases hm : 1 ≤ p.1 - p.2.1 + p.2.2 <;>
        [simp only [hp.1, hp.2.1, hp.2.2, hm, and_self, ↓reduceIte]; simp [hm]]; push_cast; ring
    · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs (by tauto), mul_assoc (e𝕋 _ x),
        mul_assoc (e𝕋 _ x), coeff_triple_vanish_of_mem_HPlus hu hp, mul_zero, zero_mul]
  have hsum_int : Summable fun p : ℤ × ℤ × ℤ ↦ ∫ h, T p h ∂μ𝕋 :=
    Summable.of_norm_bounded hT_norm fun _ ↦ norm_integral_le_integral_norm _
  rw [← (hsum_int.hasSum.mul_left (1 / (2 : ℂ))).tsum_eq]; simp_rw [hterm_int]
  let e : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ := Equiv.mk (fun q ↦ (q.2.1, q.2.2, q.1 - q.2.1 + q.2.2))
    (fun p ↦ (p.1 - p.2.1 + p.2.2, (p.1, p.2.1)))
    (fun ⟨_, ⟨_, _⟩⟩ ↦ Prod.ext (by dsimp; ring) rfl)
    (fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (by dsimp; ring)))
  have hSe : Summable fun c : ℤ × (ℤ × ℤ) ↦ F (e c) :=
    e.summable_iff.2 ((hsum_int.mul_left (1 / (2 : ℂ))).congr hterm_int)
  rw [← e.tsum_eq F, hSe.tsum_prod, CircleSobolev.toContinuousMap_apply]
  refine tsum_congr fun m ↦ ?_; dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, F]
  simp_rw [show ∀ i j : ℤ, i - j + (m - i + j) = m from fun i j ↦ by ring]; by_cases hm : 1 ≤ m
  · rw [nullOp_def, coeff_nullTrilinearOp_pos hs u u u hm, smul_eq_mul, ← tsum_mul_left,
      tsum_pos_subtype_eq_tsum_prod (F := fun q : ℤ × ℤ ↦ e𝕋 m x *
      (if 1 ≤ m - q.1 + q.2 then (nullSymbol q.1 q.2 (m - q.1 + q.2) m : ℂ) * u.coeff q.1 *
        star (u.coeff q.2) * u.coeff (m - q.1 + q.2) else 0)) (fun q hq ↦ by
          rw [nullSymbol_coeff_vanish_of_mem_HPlus hu (by tauto), mul_zero])]
    refine tsum_congr fun q ↦ ?_; by_cases hq : 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ 1 ≤ m - q.1 + q.2
    · simp only [hq.1, hq.2.1, hq.2.2, hm, and_self, ↓reduceIte]
    · have hlhs : (if 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ 1 ≤ m - q.1 + q.2 ∧ 1 ≤ m then
          e𝕋 m x * ((nullSymbol q.1 q.2 (m - q.1 + q.2) m : ℂ) * u.coeff q.1 *
            star (u.coeff q.2) * u.coeff (m - q.1 + q.2)) else 0) = 0 := by
        rw [ite_eq_right_iff]; exact fun h_abs ↦ absurd ⟨h_abs.1, h_abs.2.1, h_abs.2.2.1⟩ hq
      rw [hlhs, nullSymbol_coeff_vanish_of_mem_HPlus hu hq, mul_zero]
  · rw [nullOp_def, coeff_nullTrilinearOp_nonpos hs u u u (by omega : m ≤ 0), smul_zero]
    exact (tsum_congr fun q ↦ by
      simp [show ¬ (1 ≤ q.1 ∧ 1 ≤ q.2 ∧ 1 ≤ m - q.1 + q.2 ∧ 1 ≤ m) from fun h ↦ hm h.2.2.2]).trans
      tsum_zero
/-- Continuous representative for the singular cubic integrand ($u \in H^s_+$, $s > 3/2$). -/
theorem singularCubicIntegrand_eq_toContinuousMap {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) (x : AddCircle (2 * Real.pi)) :
    singularCubicIntegrand (by linarith) σ u x =
      CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith)
        (have : Fact (1 / 2 < s) := ⟨by linarith⟩; nullOp hs u - σ • TauCeti.PDE.circleCubic u)
        x := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩; rw [singularCubicIntegrand_def]; dsimp only
  rw [singularIntegralPart_eq_toContinuousMap_nullOp hs hu x, mul_assoc,
    ← TauCeti.PDE.toContinuousMap_circleCubic_apply (2 * Real.pi) u x, ← algebraMap_smul ℂ σ,
    map_sub, map_smul, algebraMap_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    Complex.real_smul]
/-- Fourier equivalence between `singularCubicIntegrand` and `cubicOp` ($u \in H^s_+$). -/
theorem fourierCoeff_singularCubicIntegrand_eq_cubicOp {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) (m : ℤ) :
    (if 1 ≤ m then fourierCoeff (singularCubicIntegrand (by linarith) σ u) m else 0) =
      (cubicOp hs σ u).coeff m := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  have hfun : singularCubicIntegrand (by linarith) σ u =
      toC (by linarith) (nullOp hs u - σ • TauCeti.PDE.circleCubic u) :=
    funext fun x ↦ singularCubicIntegrand_eq_toContinuousMap hs σ hu x; by_cases hm : 1 ≤ m
  · rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hm h_abs, hfun,
      CircleSobolev.fourierCoeff_toContinuousMap (T := 2 * Real.pi) (by linarith) _ m,
      cubicOp_def, cubicTrilinearOp_apply, CircleSobolev.coeff_sub, Pi.sub_apply,
      CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_real_smul, Pi.smul_apply,
      CircleSobolev.coeff_real_smul, Pi.smul_apply, algCubicTrilinearOp_apply, coeff_projPlus,
      ite_eq_left_iff.mpr fun h_abs ↦ absurd hm h_abs, TauCeti.PDE.circleCubic_def, nullOp_def]
  · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hm, cubicOp_def,
      coeff_cubicTrilinearOp_nonpos hs σ u u u (by omega)]
theorem fourierCoeff_singularCubicIntegrand_eq_localCubicOp {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    {u : CircleSobolev s ℂ} (hu : u ∈ HPlus s) (m : ℤ) :
    (if 1 ≤ m then fourierCoeff (singularCubicIntegrand (by linarith) σ u) m else 0) =
      (localCubicOp hs σ u).coeff m := by
  rw [fourierCoeff_singularCubicIntegrand_eq_cubicOp hs σ hu m,
    ← CircleSobolev.coeff_inclusion (by linarith : s - 1 ≤ s),
    inclusion_cubicOp_eq_localCubicOp hs σ hu]
end
end Papers.arxiv_2609_23145
end

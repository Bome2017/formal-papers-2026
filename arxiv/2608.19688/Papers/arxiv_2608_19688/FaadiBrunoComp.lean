module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Faà di Bruno Compact-Set $C^r(K)$ Composition, Difference, and Chain Bounds

Quantitative compact-set $C^r(K)$ composition bounds, recursive Lipschitz-difference bounds along
line segments, post-composition continuity, and multi-stage `chainComp` perturbation bounds on
open neighborhoods and global normed spaces.

## Main declarations

- **Composition bounds**: `crCompConst`, `crCompConst_pos`, `one_le_crCompConst`,
  `crCompConst_mono`, `crNormOn_comp_le`, `crNormOn_comp_le_of_contDiff`.
- **Difference bounds**: `crCompDiffConst`, `crCompDiffConst_nonneg`, `crCompDiffConst_mono`,
  `crNormOn_comp_sub_le`, `exists_delta_crNormOn_comp_sub_lt`.
- **Multi-stage chain perturbation**: `exists_deltas_crNormOn_chainComp_sub_lt`,
  `exists_deltas_crNormOn_chainComp_sub_lt_univ`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{thm:Convergence of first-order one-step methods}` (Faà di Bruno composition bounds) and
  `\label{thm:Universal approximation theorem for GFHNNs}`,
  `\label{thm:Universal approximation theorem for PGFHNNs}` (multi-stage $C^r(K)$ composition
  perturbation): `crNormOn_comp_le`, `crNormOn_comp_sub_le`,
  `exists_deltas_crNormOn_chainComp_sub_lt`, `exists_deltas_crNormOn_chainComp_sub_lt_univ`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

section CrCompositionBounds

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

/-- Polynomial Faà di Bruno composition constant `r! * (max B 1) ^ r`. -/
@[expose] def crCompConst (r : ℕ) (B : ℝ) : ℝ :=
  (r.factorial : ℝ) * (max B 1) ^ r

theorem crCompConst_def (r : ℕ) (B : ℝ) :
    crCompConst r B = (r.factorial : ℝ) * (max B 1) ^ r := rfl

/-- Positivity of `crCompConst r B`. -/
theorem crCompConst_pos (r : ℕ) (B : ℝ) : 0 < crCompConst r B := by
  rw [crCompConst_def]
  have h1 : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h2 : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  positivity

/-- Lower bound `1 ≤ crCompConst r B`. -/
theorem one_le_crCompConst (r : ℕ) (B : ℝ) : 1 ≤ crCompConst r B := by
  rw [crCompConst_def]
  have h1 : (1 : ℝ) ≤ r.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos r)
  have h2 : (1 : ℝ) ≤ (max B 1) ^ r := one_le_pow₀ (le_max_right B 1)
  nlinarith

/-- Monotonicity of `crCompConst r B` in `B`. -/
theorem crCompConst_mono (r : ℕ) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    crCompConst r B₁ ≤ crCompConst r B₂ := by
  rw [crCompConst_def, crCompConst_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_trans zero_le_one (le_max_right B₁ 1)) (max_le_max_right 1 hB) r)
    (Nat.cast_nonneg _)

/-- Faà di Bruno composition bound `crNormOn r K (g ∘ f) ≤ crCompConst r B * crNormOn r K' g`
on compact sets `K ⊆ U` and `K' ⊆ V` with `MapsTo f K K'`. -/
theorem crNormOn_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} {K U : Set E} {K' V : Set F} {f : E → F} {g : F → G} {B : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hK' : IsCompact K') (hV : IsOpen V) (hK'V : K' ⊆ V)
    (hf : ContDiffOn ℝ (r : ℕ∞) f U) (hg : ContDiffOn ℝ (r : ℕ∞) g V)
    (hmap : Set.MapsTo f K K') (_hB0 : 0 ≤ B) (hBf : crNormOn r K f ≤ B) :
    crNormOn r K (g ∘ f) ≤ crCompConst r B * crNormOn r K' g := by
  let W : Set E := U ∩ f ⁻¹' V
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU hV
  have hKW : K ⊆ W := fun x hx ↦ ⟨hKU hx, hK'V (hmap hx)⟩
  have hcomp : ContDiffOn ℝ (r : ℕ∞) (g ∘ f) W :=
    hg.comp (hf.mono Set.inter_subset_left) fun _ hy ↦ hy.2
  rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv_open hW hKW hcomp hl)
    (mul_nonneg (crCompConst_pos r B).le (crNormOn_nonneg r K' g))]
  intro l hl x hx
  rw [← iteratedFDerivWithin_of_isOpen l hW (hKW hx)]
  have hfb := norm_iteratedFDerivWithin_comp_le (hg.of_le (by exact_mod_cast hl))
    ((hf.mono Set.inter_subset_left).of_le (by exact_mod_cast hl)) le_rfl
    hV.uniqueDiffOn hW.uniqueDiffOn (fun _ hy ↦ hy.2) (hKW hx)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hV (hK'V (hmap hx))]
      exact norm_iteratedFDeriv_le_crNormOn hK' hV hK'V hg (hi.trans hl) (hmap hx))
    (fun i hi1 hil ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hW (hKW hx)]
      exact ((norm_iteratedFDeriv_le_crNormOn hK hU hKU hf (hil.trans hl) hx).trans
        (hBf.trans (le_max_left B 1))).trans
        (le_self_pow₀ (le_max_right B 1) (Nat.one_le_iff_ne_zero.mp hi1)))
  have hfac : (l.factorial : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hl)
  have hpow : (max B 1) ^ l ≤ (max B 1) ^ r := pow_le_pow_right₀ (le_max_right B 1) hl
  have hCg0 : 0 ≤ crNormOn r K' g := crNormOn_nonneg r K' g
  have hmax0 : 0 ≤ (max B 1) ^ l := pow_nonneg (le_trans zero_le_one (le_max_right B 1)) l
  refine hfb.trans ?_
  rw [crCompConst_def]
  calc (l.factorial : ℝ) * crNormOn r K' g * (max B 1) ^ l
    _ ≤ (r.factorial : ℝ) * crNormOn r K' g * (max B 1) ^ r := by gcongr
    _ = (r.factorial : ℝ) * (max B 1) ^ r * crNormOn r K' g := by ring

private lemma norm_iteratedFDeriv_clm_comp_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : ℕ} {W : Set E} (hW : IsOpen W) {x : E} (hx : x ∈ W)
    {A : E → F →L[ℝ] G} {B : E → E →L[ℝ] F}
    (hA : ContDiffOn ℝ (k : ℕ∞) A W) (hB : ContDiffOn ℝ (k : ℕ∞) B W)
    {MA MB : ℝ} (hMA0 : 0 ≤ MA)
    (hMA : ∀ i ≤ k, ‖iteratedFDeriv ℝ i A x‖ ≤ MA)
    (hMB : ∀ j ≤ k, ‖iteratedFDeriv ℝ j B x‖ ≤ MB) :
    ‖iteratedFDeriv ℝ k (fun y ↦ (A y).comp (B y)) x‖ ≤ (2 : ℝ) ^ k * MA * MB := by
  let compBil : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
    ContinuousLinearMap.compL ℝ E F G
  have hbil : ‖compBil‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L₂ ↦ by
      simpa [compBil] using ContinuousLinearMap.opNorm_comp_le L₁ L₂
  have hleib := compBil.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hA.of_le (by exact_mod_cast le_rfl)) (hB.of_le (by exact_mod_cast le_rfl))
    hW.uniqueDiffOn hx le_rfl hbil
  rw [iteratedFDerivWithin_of_isOpen k hW hx] at hleib
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i A W x‖ *
        ‖iteratedFDerivWithin ℝ (k - i) B W x‖) ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * MA * MB := Finset.sum_le_sum fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW hx, iteratedFDerivWithin_of_isOpen (k - i) hW hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hMA i hik) (Nat.cast_nonneg _))
      (hMB (k - i) (Nat.sub_le k i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMA0)
  have hbinom : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * MA * MB) =
      (2 : ℝ) ^ k * MA * MB := by
    simp only [← Finset.sum_mul]; congr 2; norm_cast; exact Nat.sum_range_choose k
  exact hleib.trans (hsum.trans_eq hbinom)

/-- Recursive Lipschitz constant for `crNormOn r K (g ∘ f₁ - g ∘ f₂)`. -/
@[expose] def crCompDiffConst : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, Bg, _, _ => Bg
  | r + 1, Bg, B₁, B₂ =>
      max Bg ((2 : ℝ) ^ r * (crCompDiffConst r Bg B₁ B₂ * B₁ + crCompConst r B₂ * Bg))

@[simp] theorem crCompDiffConst_zero (Bg B₁ B₂ : ℝ) :
    crCompDiffConst 0 Bg B₁ B₂ = Bg := rfl

@[simp] theorem crCompDiffConst_succ (r : ℕ) (Bg B₁ B₂ : ℝ) :
    crCompDiffConst (r + 1) Bg B₁ B₂ =
      max Bg ((2 : ℝ) ^ r * (crCompDiffConst r Bg B₁ B₂ * B₁ + crCompConst r B₂ * Bg)) := rfl

/-- Nonnegativity of `crCompDiffConst r Bg B₁ B₂` for `0 ≤ Bg, B₁, B₂`. -/
theorem crCompDiffConst_nonneg (r : ℕ) {Bg B₁ B₂ : ℝ}
    (hBg : 0 ≤ Bg) (_hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂) :
    0 ≤ crCompDiffConst r Bg B₁ B₂ := by
  induction r with
  | zero => exact hBg
  | succ r _ => exact le_trans hBg (le_max_left _ _)

/-- Monotonicity of `crCompDiffConst r Bg B₁ B₂` in `(Bg, B₁, B₂)`. -/
theorem crCompDiffConst_mono (r : ℕ) {Bg₁ Bg₂ B₁ B₁' B₂ B₂' : ℝ}
    (_hBg0 : 0 ≤ Bg₁) (hBg : Bg₁ ≤ Bg₂) (hB₁0 : 0 ≤ B₁) (hB₁ : B₁ ≤ B₁')
    (hB₂0 : 0 ≤ B₂) (hB₂ : B₂ ≤ B₂') :
    crCompDiffConst r Bg₁ B₁ B₂ ≤ crCompDiffConst r Bg₂ B₁' B₂' := by
  induction r with
  | zero => exact hBg
  | succ r ih =>
    simp only [crCompDiffConst_succ]
    refine max_le_max hBg (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · exact mul_le_mul ih hB₁ hB₁0 (crCompDiffConst_nonneg r (_hBg0.trans hBg)
        (hB₁0.trans hB₁) (hB₂0.trans hB₂))
    · exact mul_le_mul (crCompConst_mono r hB₂) hBg _hBg0 (crCompConst_pos r B₂').le

private lemma norm_sub_comp_le_of_segment {E F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K' V : Set F} {f₁ f₂ : E → F} {g : F → G} {Bg : ℝ}
    (hK' : IsCompact K') (hV : IsOpen V) (hK'V : K' ⊆ V)
    (hg : ContDiffOn ℝ (1 : ℕ∞) g V) (hBg : crNormOn 1 K' g ≤ Bg)
    {x : E} (hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • f₂ x + θ • f₁ x ∈ K') :
    ‖g (f₁ x) - g (f₂ x)‖ ≤ Bg * ‖f₁ x - f₂ x‖ := by
  let γ : ℝ → F := fun θ ↦ (1 - θ) • f₂ x + θ • f₁ x
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (f₁ x - f₂ x) θ := fun θ ↦ by
    have hsub1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) θ := by
      have hd := (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)
      rw [zero_sub] at hd; exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsum := (hsub1.smul_const (f₂ x)).add ((hasDerivAt_id θ).smul_const (f₁ x))
    have heq : (-1 : ℝ) • f₂ x + (1 : ℝ) • f₁ x = f₁ x - f₂ x := by module
    rw [heq] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  simpa [γ] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ hθ ↦ (((hg.contDiffAt (hV.mem_nhds (hK'V (hseg θ hθ)))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)).hasDerivWithinAt)
    (fun θ hθ ↦ ((fderiv ℝ g (γ θ)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by rw [← norm_iteratedFDeriv_one]
          exact (norm_iteratedFDeriv_le_crNormOn hK' hV hK'V hg le_rfl (hseg θ hθ)).trans hBg)
      (norm_nonneg _)))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

private lemma crNormOn_comp_sub_le_aux.{uE, uF, uG} (r : ℕ) :
    ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {G : Type (max uF uG)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {K U : Set E} {K' V : Set F} {f₁ f₂ : E → F} {g : F → G} {Bg B₁ B₂ : ℝ},
      IsCompact K → IsOpen U → K ⊆ U → IsCompact K' → IsOpen V → K' ⊆ V →
      (∀ x ∈ K, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • f₂ x + θ • f₁ x ∈ K') →
      ContDiffOn ℝ (r : ℕ∞) f₁ U → ContDiffOn ℝ (r : ℕ∞) f₂ U →
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g V →
      0 ≤ Bg → crNormOn (r + 1) K' g ≤ Bg →
      0 ≤ B₁ → crNormOn r K f₁ ≤ B₁ → 0 ≤ B₂ → crNormOn r K f₂ ≤ B₂ →
      crNormOn r K (fun x ↦ g (f₁ x) - g (f₂ x)) ≤
        crCompDiffConst r Bg B₁ B₂ * crNormOn r K (fun x ↦ f₁ x - f₂ x) := by
  induction r with
  | zero =>
    intro E _ _ F _ _ G _ _ K U K' V f₁ f₂ g Bg B₁ B₂ hK hU hKU hK' hV hK'V hseg
      hf₁ hf₂ hg hBg0 hBg _ _ _ _
    let W : Set E := (U ∩ f₁ ⁻¹' V) ∩ (U ∩ f₂ ⁻¹' V)
    have hW : IsOpen W := (hf₁.continuousOn.isOpen_inter_preimage hU hV).inter
      (hf₂.continuousOn.isOpen_inter_preimage hU hV)
    have hKW : K ⊆ W := fun x hx ↦
      ⟨⟨hKU hx, hK'V (by simpa using hseg x hx 1 (by simp))⟩,
       ⟨hKU hx, hK'V (by simpa using hseg x hx 0 (by simp))⟩⟩
    have hh : ContDiffOn ℝ (0 : ℕ∞) (fun x ↦ g (f₁ x) - g (f₂ x)) W :=
      ((hg.of_le (by simp)).comp (hf₁.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        fun _ hy ↦ hy.1.2).sub
      ((hg.of_le (by simp)).comp (hf₂.mono (Set.inter_subset_right.trans Set.inter_subset_left))
        fun _ hy ↦ hy.2.2)
    rw [crCompDiffConst_zero, crNormOn_le_iff hK
      (fun _ hl ↦ contOn_norm_iteratedFDeriv_open hW hKW hh hl)
      (mul_nonneg hBg0 (crNormOn_nonneg 0 K (fun x ↦ f₁ x - f₂ x)))]
    intro l hl x hx
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl
    rw [norm_iteratedFDeriv_zero]
    refine (norm_sub_comp_le_of_segment hK' hV hK'V (by exact_mod_cast hg) hBg
      (hseg x hx)).trans (mul_le_mul_of_nonneg_left ?_ hBg0)
    simpa [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_le_crNormOn hK hU hKU (hf₁.sub hf₂) le_rfl hx
  | succ r ih =>
    intro E _ _ F _ _ G _ _ K U K' V f₁ f₂ g Bg B₁ B₂ hK hU hKU hK' hV hK'V hseg
      hf₁ hf₂ hg hBg0 hBg hB₁0 hB₁ hB₂0 hB₂
    let W : Set E := (U ∩ f₁ ⁻¹' V) ∩ (U ∩ f₂ ⁻¹' V)
    have hW : IsOpen W := (hf₁.continuousOn.isOpen_inter_preimage hU hV).inter
      (hf₂.continuousOn.isOpen_inter_preimage hU hV)
    have hf₁_map : Set.MapsTo f₁ K K' := fun x hx ↦ by simpa using hseg x hx 1 (by simp)
    have hf₂_map : Set.MapsTo f₂ K K' := fun x hx ↦ by simpa using hseg x hx 0 (by simp)
    have hKW : K ⊆ W := fun x hx ↦ ⟨⟨hKU hx, hK'V (hf₁_map hx)⟩, ⟨hKU hx, hK'V (hf₂_map hx)⟩⟩
    have hf₁W : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f₁ W :=
      hf₁.mono (Set.inter_subset_left.trans Set.inter_subset_left)
    have hf₂W : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f₂ W :=
      hf₂.mono (Set.inter_subset_right.trans Set.inter_subset_left)
    let h : E → G := fun x ↦ g (f₁ x) - g (f₂ x)
    have hh : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) h W :=
      ((hg.of_le (by exact_mod_cast Nat.le_succ (r + 1))).comp hf₁W fun _ hy ↦ hy.1.2).sub
      ((hg.of_le (by exact_mod_cast Nat.le_succ (r + 1))).comp hf₂W fun _ hy ↦ hy.2.2)
    rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv_open hW hKW hh hl)
      (mul_nonneg (crCompDiffConst_nonneg (r + 1) hBg0 hB₁0 hB₂0) (crNormOn_nonneg (r + 1) K _))]
    intro l hl x hx
    cases l with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have h0 := norm_sub_comp_le_of_segment hK' hV hK'V
        (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (r + 1))))
        ((crNormOn_mono_order (Nat.succ_le_succ (Nat.zero_le (r + 1))) K' g).trans hBg)
        (hseg x hx)
      have hdiff0 : ‖f₁ x - f₂ x‖ ≤ crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y) := by
        simpa [norm_iteratedFDeriv_zero] using
          norm_iteratedFDeriv_le_crNormOn hK hU hKU (hf₁.sub hf₂) (Nat.zero_le _) hx
      exact h0.trans ((mul_le_mul_of_nonneg_left hdiff0 hBg0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (crNormOn_nonneg (r + 1) K _)))
    | succ k =>
      have hkr : k ≤ r := Nat.succ_le_succ_iff.mp hl
      have hfg' : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fderiv ℝ g) V :=
        ((by simpa [Nat.cast_add] using hg :
          ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) + 1) g V).fderivWithin
          hV.uniqueDiffOn le_rfl).congr fun _ hy ↦ (fderivWithin_of_isOpen hV hy).symm
      have hfg'_bound : crNormOn (r + 1) K' (fderiv ℝ g) ≤ Bg := by
        rw [crNormOn_le_iff hK'
          (fun _ hj ↦ contOn_norm_iteratedFDeriv_open hV hK'V hfg' hj) hBg0]
        intro j hj y hy; rw [norm_iteratedFDeriv_fderiv]
        exact (norm_iteratedFDeriv_le_crNormOn hK' hV hK'V hg (Nat.succ_le_succ hj) hy).trans hBg
      have hdf₁ : ContDiffOn ℝ (r : ℕ∞) (fderiv ℝ f₁) W :=
        ((by simpa [Nat.cast_add] using hf₁W : ContDiffOn ℝ ((r : ℕ∞) + 1) f₁ W).fderivWithin
          hW.uniqueDiffOn le_rfl).congr fun _ hy ↦ (fderivWithin_of_isOpen hW hy).symm
      have hdf₂ : ContDiffOn ℝ (r : ℕ∞) (fderiv ℝ f₂) W :=
        ((by simpa [Nat.cast_add] using hf₂W : ContDiffOn ℝ ((r : ℕ∞) + 1) f₂ W).fderivWithin
          hW.uniqueDiffOn le_rfl).congr fun _ hy ↦ (fderivWithin_of_isOpen hW hy).symm
      have hdf₁_bound : crNormOn r K (fderiv ℝ f₁) ≤ B₁ := by
        rw [crNormOn_le_iff hK (fun _ hj ↦ contOn_norm_iteratedFDeriv_open hW hKW hdf₁ hj) hB₁0]
        intro j hj y hy; rw [norm_iteratedFDeriv_fderiv]
        exact (norm_iteratedFDeriv_le_crNormOn hK hU hKU hf₁ (Nat.succ_le_succ hj) hy).trans hB₁
      have hdiff_der : crNormOn r K (fun y ↦ fderiv ℝ f₁ y - fderiv ℝ f₂ y) ≤
          crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y) := by
        rw [crNormOn_le_iff hK
          (fun _ hj ↦ contOn_norm_iteratedFDeriv_open hW hKW (hdf₁.sub hdf₂) hj)
          (crNormOn_nonneg (r + 1) K _)]
        intro j hj y hy
        have heq_sub : Set.EqOn (fderiv ℝ f₁ - fderiv ℝ f₂) (fderiv ℝ (fun z ↦ f₁ z - f₂ z)) W :=
          fun z hz ↦ (fderiv_fun_sub
            ((hf₁W.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
            ((hf₂W.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))).symm
        rw [← iteratedFDerivWithin_of_isOpen j hW (hKW hy)]
        change ‖iteratedFDerivWithin ℝ j (fderiv ℝ f₁ - fderiv ℝ f₂) W y‖ ≤ _
        rw [iteratedFDerivWithin_congr heq_sub (hKW hy),
          iteratedFDerivWithin_of_isOpen j hW (hKW hy), norm_iteratedFDeriv_fderiv]
        exact norm_iteratedFDeriv_le_crNormOn hK hU hKU (hf₁.sub hf₂) (Nat.succ_le_succ hj) hy
      have hf₁W_r : ContDiffOn ℝ (r : ℕ∞) f₁ W := hf₁W.of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hf₂W_r : ContDiffOn ℝ (r : ℕ∞) f₂ W := hf₂W.of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hfg'_r : ContDiffOn ℝ (r : ℕ∞) (fderiv ℝ g) V :=
        hfg'.of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hrec := ih (E := E) (F := F) (G := F →L[ℝ] G)
        hK hW hKW hK' hV hK'V hseg hf₁W_r hf₂W_r hfg' hBg0 hfg'_bound
        hB₁0 ((crNormOn_mono_order (Nat.le_succ r) K f₁).trans hB₁)
        hB₂0 ((crNormOn_mono_order (Nat.le_succ r) K f₂).trans hB₂)
      have hcomp_g2 : crNormOn r K (fderiv ℝ g ∘ f₂) ≤ crCompConst r B₂ * Bg :=
        (crNormOn_comp_le hK hW hKW hK' hV hK'V hf₂W_r hfg'_r hf₂_map hB₂0
          ((crNormOn_mono_order (Nat.le_succ r) K f₂).trans hB₂)).trans
          (mul_le_mul_of_nonneg_left ((crNormOn_mono_order (Nat.le_succ r) K' _).trans hfg'_bound)
            (crCompConst_pos r B₂).le)
      let T₁ : E → E →L[ℝ] G := fun y ↦ (fderiv ℝ g (f₁ y) - fderiv ℝ g (f₂ y)).comp (fderiv ℝ f₁ y)
      let T₂ : E → E →L[ℝ] G := fun y ↦ (fderiv ℝ g (f₂ y)).comp (fderiv ℝ f₁ y - fderiv ℝ f₂ y)
      have hev : Set.EqOn (fderiv ℝ h) (T₁ + T₂) W := fun y hy ↦ by
        have d1 := (hf₁W.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
        have d2 := (hf₂W.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
        have dg1 := (hg.contDiffAt (hV.mem_nhds hy.1.2)).differentiableAt (by simp)
        have dg2 := (hg.contDiffAt (hV.mem_nhds hy.2.2)).differentiableAt (by simp)
        change fderiv ℝ (g ∘ f₁ - g ∘ f₂) y = T₁ y + T₂ y
        rw [fderiv_sub (dg1.comp y d1) (dg2.comp y d2), fderiv_comp y dg1 d1,
          fderiv_comp y dg2 d2]
        ext v; simp [T₁, T₂]
      have hA₁ : ContDiffOn ℝ (k : ℕ∞) (fun y ↦ fderiv ℝ g (f₁ y) - fderiv ℝ g (f₂ y)) W :=
        ((hfg'.of_le (Nat.cast_le.mpr (by omega))).comp
          (hf₁W.of_le (Nat.cast_le.mpr (by omega))) fun _ hy ↦ hy.1.2).sub
        ((hfg'.of_le (Nat.cast_le.mpr (by omega))).comp
          (hf₂W.of_le (Nat.cast_le.mpr (by omega))) fun _ hy ↦ hy.2.2)
      have hA₂ : ContDiffOn ℝ (k : ℕ∞) (fun y ↦ fderiv ℝ g (f₂ y)) W :=
        (hfg'.of_le (Nat.cast_le.mpr (by omega))).comp
          (hf₂W.of_le (Nat.cast_le.mpr (by omega))) fun _ hy ↦ hy.2.2
      have hdf₁_k : ContDiffOn ℝ (k : ℕ∞) (fderiv ℝ f₁) W := hdf₁.of_le (Nat.cast_le.mpr hkr)
      have hdf₂_diff_k : ContDiffOn ℝ (k : ℕ∞) (fun y ↦ fderiv ℝ f₁ y - fderiv ℝ f₂ y) W :=
        (hdf₁.sub hdf₂).of_le (Nat.cast_le.mpr hkr)
      have hT₁_cont : ContDiffAt ℝ (k : ℕ∞) T₁ x :=
        ((ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
          hA₁ hdf₁_k).contDiffAt (hW.mem_nhds (hKW hx))
      have hT₂_cont : ContDiffAt ℝ (k : ℕ∞) T₂ x :=
        ((ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
          hA₂ hdf₂_diff_k).contDiffAt (hW.mem_nhds (hKW hx))
      have hrec_step : crNormOn r K (fun y ↦ fderiv ℝ g (f₁ y) - fderiv ℝ g (f₂ y)) ≤
          crCompDiffConst r Bg B₁ B₂ * crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y) :=
        hrec.trans (mul_le_mul_of_nonneg_left
          (crNormOn_mono_order (Nat.le_succ r) K _) (crCompDiffConst_nonneg r hBg0 hB₁0 hB₂0))
      have hB₁_T₁ := norm_iteratedFDeriv_clm_comp_le hW (hKW hx) hA₁ hdf₁_k
        (mul_nonneg (crCompDiffConst_nonneg r hBg0 hB₁0 hB₂0) (crNormOn_nonneg (r + 1) K _))
        (fun i hi ↦ (norm_iteratedFDeriv_le_crNormOn hK hW hKW
          ((hfg'_r.comp hf₁W_r fun _ hy ↦ hy.1.2).sub (hfg'_r.comp hf₂W_r fun _ hy ↦ hy.2.2))
          (hi.trans hkr) hx).trans hrec_step)
        (fun j hj ↦ (norm_iteratedFDeriv_le_crNormOn hK hW hKW hdf₁ (hj.trans hkr) hx).trans
          hdf₁_bound)
      have hB₂_T₂ := norm_iteratedFDeriv_clm_comp_le hW (hKW hx) hA₂ hdf₂_diff_k
        (mul_nonneg (crCompConst_pos r B₂).le hBg0)
        (fun i hi ↦ (norm_iteratedFDeriv_le_crNormOn hK hW hKW
          (hfg'_r.comp hf₂W_r fun _ hy ↦ hy.2.2) (hi.trans hkr) hx).trans hcomp_g2)
        (fun j hj ↦ (norm_iteratedFDeriv_le_crNormOn hK hW hKW (hdf₁.sub hdf₂)
          (hj.trans hkr) hx).trans hdiff_der)
      rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen k hW (hKW hx),
        iteratedFDerivWithin_congr hev (hKW hx), iteratedFDerivWithin_of_isOpen k hW (hKW hx),
        iteratedFDeriv_add_apply hT₁_cont hT₂_cont]
      have hpow2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hkr
      have hmid_nn : 0 ≤ (crCompDiffConst r Bg B₁ B₂ * B₁ + crCompConst r B₂ * Bg) *
          crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y) :=
        mul_nonneg (add_nonneg (mul_nonneg (crCompDiffConst_nonneg r hBg0 hB₁0 hB₂0) hB₁0)
          (mul_nonneg (crCompConst_pos r B₂).le hBg0)) (crNormOn_nonneg (r + 1) K _)
      calc ‖iteratedFDeriv ℝ k T₁ x + iteratedFDeriv ℝ k T₂ x‖
        _ ≤ ‖iteratedFDeriv ℝ k T₁ x‖ + ‖iteratedFDeriv ℝ k T₂ x‖ := norm_add_le _ _
        _ ≤ (2 : ℝ) ^ k * ((crCompDiffConst r Bg B₁ B₂ * B₁ + crCompConst r B₂ * Bg) *
              crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y)) := by
            linarith [show (2 : ℝ) ^ k * (crCompDiffConst r Bg B₁ B₂ *
              crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y)) * B₁ +
              (2 : ℝ) ^ k * (crCompConst r B₂ * Bg) * crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y) =
              (2 : ℝ) ^ k * ((crCompDiffConst r Bg B₁ B₂ * B₁ + crCompConst r B₂ * Bg) *
              crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y)) by ring]
        _ ≤ (2 : ℝ) ^ r * ((crCompDiffConst r Bg B₁ B₂ * B₁ + crCompConst r B₂ * Bg) *
              crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y)) :=
            mul_le_mul_of_nonneg_right hpow2 hmid_nn
        _ ≤ crCompDiffConst (r + 1) Bg B₁ B₂ * crNormOn (r + 1) K (fun y ↦ f₁ y - f₂ y) := by
            rw [← mul_assoc, crCompDiffConst_succ]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (crNormOn_nonneg (r + 1) K _)

private lemma crNormOn_linearIsometryEquiv_comp {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (e : Y ≃ₗᵢ[ℝ] Z) (m : ℕ) (S : Set X) (q : X → Y) :
    crNormOn m S (e ∘ q) = crNormOn m S q := by
  rw [crNormOn_def, crNormOn_def]
  refine Finset.sup'_congr _ rfl fun l _ ↦ ?_
  simp only [derivSupOn_def]; congr 1; ext v; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (e.norm_iteratedFDeriv_comp_left q x l).symm.trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (e.norm_iteratedFDeriv_comp_left q x l).trans h⟩⟩

/-- Quantitative $C^r(K)$ Lipschitz-difference bound for `g ∘ f₁ - g ∘ f₂`
along segments in `K'`. -/
theorem crNormOn_comp_sub_le.{uE, uF, uG} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type uG} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℕ} {K U : Set E} {K' V : Set F}
    {f₁ f₂ : E → F} {g : F → G} {Bg B₁ B₂ : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hK' : IsCompact K') (hV : IsOpen V) (hK'V : K' ⊆ V)
    (hseg : ∀ x ∈ K, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • f₂ x + θ • f₁ x ∈ K')
    (hf₁ : ContDiffOn ℝ (r : ℕ∞) f₁ U) (hf₂ : ContDiffOn ℝ (r : ℕ∞) f₂ U)
    (hg : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g V)
    (hBg0 : 0 ≤ Bg) (hBg : crNormOn (r + 1) K' g ≤ Bg)
    (hB₁0 : 0 ≤ B₁) (hB₁ : crNormOn r K f₁ ≤ B₁)
    (hB₂0 : 0 ≤ B₂) (hB₂ : crNormOn r K f₂ ≤ B₂) :
    crNormOn r K (fun x ↦ g (f₁ x) - g (f₂ x)) ≤
      crCompDiffConst r Bg B₁ B₂ * crNormOn r K (fun x ↦ f₁ x - f₂ x) := by
  let isoG : ULift.{uF, uG} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  have hmain := crNormOn_comp_sub_le_aux r hK hU hKU hK' hV hK'V hseg hf₁ hf₂
    (isoG.symm.contDiff.comp_contDiffOn hg) hBg0
    (by linarith [crNormOn_linearIsometryEquiv_comp isoG.symm (r + 1) K' g])
    hB₁0 hB₁ hB₂0 hB₂
  have hfun : (fun x ↦ (isoG.symm ∘ g) (f₁ x) - (isoG.symm ∘ g) (f₂ x)) =
      isoG.symm ∘ (fun y ↦ g (f₁ y) - g (f₂ y)) := funext fun x ↦ by simp [map_sub]
  rwa [hfun, crNormOn_linearIsometryEquiv_comp isoG.symm r K] at hmain

private lemma norm_segment_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : F} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    dist ((1 - θ) • b + θ • a) a ≤ ‖a - b‖ := by
  rw [dist_eq_norm, show (1 - θ) • b + θ • a - a = -((1 - θ) • (a - b)) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])

private lemma exists_delta_crNormOn_comp_sub_lt_nhd {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ} {K U : Set E} {V : Set F}
    {f : E → F} {g : F → G} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hV : IsOpen V) (hf : ContDiffOn ℝ (r : ℕ∞) f U) (hg : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g V)
    (hmap : Set.MapsTo f K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {U' : Set E}, IsOpen U' → K ⊆ U' → ∀ f' : E → F,
      ContDiffOn ℝ (r : ℕ∞) f' U' → crNormOn r K (fun x ↦ f x - f' x) < δ →
      Set.MapsTo f' K V ∧ crNormOn r K (fun x ↦ g (f x) - g (f' x)) < ε := by
  have himg : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨η, hη, hthick⟩ := himg.exists_thickening_subset_open hV (Set.image_subset_iff.mpr hmap)
  let K' : Set F := Metric.cthickening (η / 2) (f '' K)
  have hK'V : K' ⊆ V := (Metric.cthickening_subset_thickening (δ₁ := ⟨η / 2, (half_pos hη).le⟩)
    (half_lt_self hη) (f '' K)).trans hthick
  let B₁ : ℝ := crNormOn r K f; let B₂ : ℝ := B₁ + 1; let Bg : ℝ := crNormOn (r + 1) K' g
  let L : ℝ := crCompDiffConst r Bg B₁ B₂ + 1
  have hL : 0 < L := by
    have := crCompDiffConst_nonneg r (crNormOn_nonneg (r + 1) K' g) (crNormOn_nonneg r K f)
      (by linarith [crNormOn_nonneg r K f] : 0 ≤ B₂)
    dsimp only [L]; linarith
  refine ⟨min (min 1 (η / 2)) (ε / L), by positivity, fun {U'} hU' hKU' f' hf' hclose ↦ ?_⟩
  let W : Set E := U ∩ U'
  have hW : IsOpen W := hU.inter hU'
  have hKW : K ⊆ W := Set.subset_inter hKU hKU'
  have hfW : ContDiffOn ℝ (r : ℕ∞) f W := hf.mono Set.inter_subset_left
  have hf'W : ContDiffOn ℝ (r : ℕ∞) f' W := hf'.mono Set.inter_subset_right
  have hseg : ∀ x ∈ K, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • f' x + θ • f x ∈ K' := by
    intro x hx θ hθ
    have h0 := norm_iteratedFDeriv_le_crNormOn hK hW hKW (hfW.sub hf'W) (Nat.zero_le r) hx
    rw [norm_iteratedFDeriv_zero] at h0
    have hdist : dist ((1 - θ) • f' x + θ • f x) (f x) ≤ η / 2 :=
      (norm_segment_sub_le hθ).trans (h0.trans_lt
        (hclose.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).le
    refine Metric.mem_cthickening_iff.mpr
      ((Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem f hx)).trans ?_)
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist
  have hB₂ : crNormOn r K f' ≤ B₂ := by
    have hadd := crNormOn_add_le hK hW hKW hfW (hfW.sub hf'W).neg
    rw [show (fun x ↦ f x + -(f x - f' x)) = f' from funext fun _ ↦ by abel, crNormOn_neg] at hadd
    have hle1 : crNormOn r K (fun x ↦ f x - f' x) ≤ 1 :=
      (hclose.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    dsimp only [B₂, B₁]; linarith
  have hbound := crNormOn_comp_sub_le hK hW hKW himg.cthickening hV hK'V hseg hfW hf'W hg
    (crNormOn_nonneg (r + 1) K' g) le_rfl (crNormOn_nonneg r K f) le_rfl
    (by dsimp only [B₂]; linarith [crNormOn_nonneg r K f]) hB₂
  refine ⟨fun x hx ↦ hK'V (by simpa using hseg x hx 0 (Set.left_mem_Icc.mpr zero_le_one)),
    hbound.trans_lt ?_⟩
  have hL1 : crCompDiffConst r Bg B₁ B₂ < L := by dsimp only [L]; linarith
  calc crCompDiffConst r Bg B₁ B₂ * crNormOn r K (fun x ↦ f x - f' x)
    _ ≤ L * crNormOn r K (fun x ↦ f x - f' x) :=
        mul_le_mul_of_nonneg_right hL1.le (crNormOn_nonneg r K _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (hclose.trans_le (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Qualitative $C^r(K)$ continuity of post-composition `f' ↦ g ∘ f'` on a proper target `F`. -/
theorem exists_delta_crNormOn_comp_sub_lt {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ} {K U : Set E} {V : Set F}
    {f : E → F} {g : F → G} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hV : IsOpen V) (hf : ContDiffOn ℝ (r : ℕ∞) f U) (hg : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g V)
    (hmap : Set.MapsTo f K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f' : E → F, ContDiffOn ℝ (r : ℕ∞) f' U →
      crNormOn r K (fun x ↦ f x - f' x) < δ →
      Set.MapsTo f' K V ∧ crNormOn r K (fun x ↦ g (f x) - g (f' x)) < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_delta_crNormOn_comp_sub_lt_nhd hK hU hKU hV hf hg hmap hε
  exact ⟨δ, hδ, fun f' hf' hclose ↦ h hU hKU f' hf' hclose⟩

private lemma exists_open_contDiffOn_chainComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ∞} {U : Set E} (hU : IsOpen U) {K : Set E} (hKU : K ⊆ U)
    {m : ℕ} (C : Fin m → E → E) (hC : ∀ i : Fin m, ContDiffOn ℝ s (C i) U)
    (hC_map : ∀ (k : ℕ) (hk : k ≤ m), Set.MapsTo (chainComp (C ∘ Fin.castLE hk)) K U) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ContDiffOn ℝ s (chainComp C) W := by
  induction m with
  | zero => exact ⟨U, hU, hKU, Set.Subset.rfl, contDiffOn_id⟩
  | succ m ih =>
    obtain ⟨W₀, hW₀, hKW₀, hW₀U, hinit_cont⟩ := ih (Fin.init C) (fun i ↦ hC i.castSucc)
      fun k hk ↦ hC_map k (hk.trans (Nat.le_succ m))
    refine ⟨W₀ ∩ (chainComp (Fin.init C)) ⁻¹' U,
      hinit_cont.continuousOn.isOpen_inter_preimage hW₀ hU,
      fun x hx ↦ ⟨hKW₀ hx, hC_map m (Nat.le_succ m) hx⟩, Set.inter_subset_left.trans hW₀U, ?_⟩
    rw [show chainComp C = C (Fin.last m) ∘ chainComp (Fin.init C) from
      funext fun x ↦ chainComp_succ C x]
    exact (hC (Fin.last m)).comp (hinit_cont.mono Set.inter_subset_left) fun _ hy ↦ hy.2

private lemma exists_deltas_crNormOn_chainComp_sub_lt_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : ℕ} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {m : ℕ} (A : Fin m → E → E)
    (hA : ∀ i : Fin m, ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (A i) U)
    (hA_map : ∀ (k : ℕ) (hk : k ≤ m), Set.MapsTo (chainComp (A ∘ Fin.castLE hk)) K U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_stage : Fin m → Set E) (δ : Fin m → ℝ),
      (∀ i : Fin m, IsCompact (K_stage i) ∧ K_stage i ⊆ U ∧ 0 < δ i) ∧
      ∀ B : Fin m → E → E, (∀ i : Fin m, ContDiffOn ℝ (r : ℕ∞) (B i) U) →
        (∀ i : Fin m, crNormOn r (K_stage i) (fun x ↦ A i x - B i x) < δ i) →
        ∃ W_B : Set E, IsOpen W_B ∧ K ⊆ W_B ∧ W_B ⊆ U ∧
          ContDiffOn ℝ (r : ℕ∞) (chainComp B) W_B ∧
          crNormOn r K (fun x ↦ chainComp A x - chainComp B x) < ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun B _ _ ↦
      ⟨U, hU, hKU, Set.Subset.rfl, contDiffOn_id, ?_⟩⟩
    rw [show (fun x : E ↦ chainComp A x - chainComp B x) = (0 : E → E) from
      funext fun x ↦ sub_self x, crNormOn_zero]
    exact hε
  | succ m ih =>
    let A_init : Fin m → E → E := Fin.init A; let A_last : E → E := A (Fin.last m)
    obtain ⟨W_A, hW_A, hKW_A, _, hA_init_cont⟩ := exists_open_contDiffOn_chainComp hU hKU A_init
      (fun i ↦ hA i.castSucc) (fun k hk ↦ hA_map k (hk.trans (Nat.le_succ m)))
    have hA_init_K : Set.MapsTo (chainComp A_init) K U := hA_map m (Nat.le_succ m)
    have himg : IsCompact ((chainComp A_init) '' K) :=
      hK.image_of_continuousOn (hA_init_cont.continuousOn.mono hKW_A)
    obtain ⟨η, hη, hthick⟩ :=
      himg.exists_thickening_subset_open hU (Set.image_subset_iff.mpr hA_init_K)
    let K_last : Set E := Metric.cthickening (η / 2) ((chainComp A_init) '' K)
    have hK_last_U : K_last ⊆ U :=
      (Metric.cthickening_subset_thickening (δ₁ := ⟨η / 2, (half_pos hη).le⟩)
        (half_lt_self hη) _).trans hthick
    have hA_init_r : ContDiffOn ℝ (r : ℕ∞) (chainComp A_init) W_A :=
      hA_init_cont.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hA_last_r : ContDiffOn ℝ (r : ℕ∞) A_last U :=
      (hA (Fin.last m)).of_le (Nat.cast_le.mpr (Nat.le_succ r))
    obtain ⟨δ₁, hδ₁, hcomp_sub⟩ := exists_delta_crNormOn_comp_sub_lt_nhd hK hW_A hKW_A
      Metric.isOpen_thickening hA_init_r
      ((hA (Fin.last m)).mono ((Metric.thickening_subset_cthickening (η / 2) _).trans hK_last_U))
      (fun x hx ↦ Metric.self_subset_thickening (half_pos hη) _ (Set.mem_image_of_mem _ hx))
      (half_pos hε)
    let B₂ : ℝ := crNormOn r K (chainComp A_init) + 1
    have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; linarith [crNormOn_nonneg r K (chainComp A_init)]
    let C_b : ℝ := crCompConst r B₂
    have hC_pos : 0 < C_b := crCompConst_pos r B₂
    let δ_last : ℝ := (ε / 2) / C_b
    obtain ⟨K_init, δ_init, hinit_spec, hinit_bound⟩ := ih A_init (fun i ↦ hA i.castSucc)
      (fun k hk ↦ hA_map k (hk.trans (Nat.le_succ m))) (lt_min hδ₁ zero_lt_one)
    refine ⟨Fin.snoc K_init K_last, Fin.snoc δ_init δ_last,
      fun i ↦ Fin.lastCases
        (by simpa using ⟨himg.cthickening, hK_last_U, div_pos (half_pos hε) hC_pos⟩)
        (fun j ↦ by simpa using hinit_spec j) i,
      fun B hB hclose ↦ ?_⟩
    let B_init : Fin m → E → E := Fin.init B; let B_last : E → E := B (Fin.last m)
    obtain ⟨W_B, hW_B, hKW_B, hW_BU, hB_init_cont, hdiff_init⟩ := hinit_bound B_init
      (fun j ↦ hB j.castSucc) fun j ↦ by
        simpa only [A_init, B_init, Fin.init_def, Fin.snoc_castSucc] using hclose j.castSucc
    have hclose_last : crNormOn r K_last (fun x ↦ A_last x - B_last x) < δ_last := by
      simpa only [A_last, B_last, Fin.snoc_last] using hclose (Fin.last m)
    obtain ⟨hB_thick, hterm1⟩ := hcomp_sub hW_B hKW_B (chainComp B_init) hB_init_cont
      (hdiff_init.trans_le (min_le_left _ _))
    have hB_map_K_last : Set.MapsTo (chainComp B_init) K K_last :=
      hB_thick.mono_right (Metric.thickening_subset_cthickening (η / 2) _)
    have hB_map_U : Set.MapsTo (chainComp B_init) K U := hB_map_K_last.mono_right hK_last_U
    let W_B' : Set E := W_B ∩ (chainComp B_init) ⁻¹' U
    have hW_B' : IsOpen W_B' := hB_init_cont.continuousOn.isOpen_inter_preimage hW_B hU
    have hKW_B' : K ⊆ W_B' := fun x hx ↦ ⟨hKW_B hx, hB_map_U hx⟩
    have hB_cont : ContDiffOn ℝ (r : ℕ∞) (chainComp B) W_B' := by
      rw [show chainComp B = B_last ∘ chainComp B_init from funext fun x ↦ chainComp_succ B x]
      exact (hB (Fin.last m)).comp (hB_init_cont.mono Set.inter_subset_left) fun _ hy ↦ hy.2
    have hB_norm_le : crNormOn r K (chainComp B_init) ≤ B₂ := by
      have hAB := (hA_init_r.mono Set.inter_subset_left).sub
        (hB_init_cont.mono (Set.inter_subset_right : W_A ∩ W_B ⊆ W_B))
      have hadd := crNormOn_add_le hK (hW_A.inter hW_B) (Set.subset_inter hKW_A hKW_B)
        (hA_init_r.mono Set.inter_subset_left) hAB.neg
      rw [show (fun x ↦ chainComp A_init x + -(chainComp A_init x - chainComp B_init x)) =
        chainComp B_init from funext fun _ ↦ by abel, crNormOn_neg] at hadd
      have hle1 : crNormOn r K (fun x ↦ chainComp A_init x - chainComp B_init x) ≤ 1 :=
        (hdiff_init.trans_le (min_le_right _ _)).le
      dsimp only [B₂]; linarith
    have hterm2 : crNormOn r K ((fun y ↦ A_last y - B_last y) ∘ chainComp B_init) < ε / 2 := by
      have hcomp := crNormOn_comp_le hK hW_B hKW_B himg.cthickening hU hK_last_U hB_init_cont
        (hA_last_r.sub (hB (Fin.last m))) hB_map_K_last hB₂_nn hB_norm_le
      exact hcomp.trans_lt ((mul_lt_mul_of_pos_left hclose_last hC_pos).trans_eq
        (mul_div_cancel₀ (ε / 2) hC_pos.ne'))
    let W_A' : Set E := W_A ∩ (chainComp A_init) ⁻¹' U
    have hW_A' : IsOpen W_A' := hA_init_r.continuousOn.isOpen_inter_preimage hW_A hU
    have hKW_A' : K ⊆ W_A' := fun x hx ↦ ⟨hKW_A hx, hA_init_K hx⟩
    let W_all : Set E := W_A' ∩ W_B'
    have hf₁ : ContDiffOn ℝ (r : ℕ∞)
        (fun x ↦ A_last (chainComp A_init x) - A_last (chainComp B_init x)) W_all :=
      (hA_last_r.comp (hA_init_r.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        fun _ hy ↦ hy.1.2).sub
      (hA_last_r.comp (hB_init_cont.mono (Set.inter_subset_right.trans Set.inter_subset_left))
        fun _ hy ↦ hy.2.2)
    have hf₂ : ContDiffOn ℝ (r : ℕ∞) ((fun y ↦ A_last y - B_last y) ∘ chainComp B_init) W_all :=
      ((hA_last_r.sub (hB (Fin.last m))).comp
        (hB_init_cont.mono (Set.inter_subset_right.trans Set.inter_subset_left)) fun _ hy ↦ hy.2.2)
    have htri := crNormOn_add_le hK (hW_A'.inter hW_B') (Set.subset_inter hKW_A' hKW_B') hf₁ hf₂
    have hsplit : (fun x ↦ (A_last (chainComp A_init x) - A_last (chainComp B_init x)) +
        ((fun y ↦ A_last y - B_last y) ∘ chainComp B_init) x) =
        fun x ↦ chainComp A x - chainComp B x := by
      ext x
      simp only [Function.comp_apply, A_init, A_last, B_init, B_last]
      rw [chainComp_succ A x, chainComp_succ B x]
      abel
    rw [hsplit] at htri
    exact ⟨W_B', hW_B', hKW_B', Set.inter_subset_left.trans hW_BU, hB_cont,
      htri.trans_lt (by linarith)⟩

/-- Multi-stage $C^r(K)$ continuity of `chainComp`: given $C^{r+1}$ stages `A : Fin m → E → E`
whose prefixes map `K` into open `U`, there exist compact sets `K_i ⊆ U` and tolerances `δ_i > 0`
such that any $C^r$ stages `B : Fin m → E → E` within `δ_i` of `A i` on `K_i` satisfy
`crNormOn r K (fun x ↦ chainComp A x - chainComp B x) < ε`. -/
theorem exists_deltas_crNormOn_chainComp_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r m : ℕ} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {A : Fin m → E → E} (hA : ∀ i : Fin m, ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (A i) U)
    (hA_map : ∀ (k : ℕ) (hk : k ≤ m), Set.MapsTo (chainComp (A ∘ Fin.castLE hk)) K U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_stage : Fin m → Set E) (δ : Fin m → ℝ),
      (∀ i : Fin m, IsCompact (K_stage i) ∧ K_stage i ⊆ U ∧ 0 < δ i) ∧
      ∀ B : Fin m → E → E,
        (∀ i : Fin m, ContDiffOn ℝ (r : ℕ∞) (B i) U) →
        (∀ i : Fin m, crNormOn r (K_stage i) (fun x ↦ A i x - B i x) < δ i) →
        crNormOn r K (fun x ↦ chainComp A x - chainComp B x) < ε := by
  obtain ⟨K_stage, δ, hspec, hbound⟩ :=
    exists_deltas_crNormOn_chainComp_sub_lt_aux hK hU hKU A hA hA_map hε
  refine ⟨K_stage, δ, hspec, fun B hB hclose ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hres⟩ := hbound B hB hclose
  exact hres

/-- Global (`U = Set.univ`) specialization of `exists_deltas_crNormOn_chainComp_sub_lt`. -/
theorem exists_deltas_crNormOn_chainComp_sub_lt_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r m : ℕ} {K : Set E} (hK : IsCompact K)
    {A : Fin m → E → E} (hA : ∀ i : Fin m, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (A i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_stage : Fin m → Set E) (δ : Fin m → ℝ),
      (∀ i : Fin m, IsCompact (K_stage i) ∧ 0 < δ i) ∧
      ∀ B : Fin m → E → E,
        (∀ i : Fin m, ContDiff ℝ (r : ℕ∞) (B i)) →
        (∀ i : Fin m, crNormOn r (K_stage i) (fun x ↦ A i x - B i x) < δ i) →
        crNormOn r K (fun x ↦ chainComp A x - chainComp B x) < ε := by
  obtain ⟨K_stage, δ, hspec, hbound⟩ := exists_deltas_crNormOn_chainComp_sub_lt hK isOpen_univ
    (Set.subset_univ K) (A := A) (fun i : Fin m ↦ (hA i).contDiffOn) (fun _ _ _ _ ↦ trivial) hε
  exact ⟨K_stage, δ, fun i ↦ ⟨(hspec i).1, (hspec i).2.2⟩,
    fun B hB hclose ↦ hbound B (fun i : Fin m ↦ (hB i).contDiffOn) hclose⟩

/-- Global `ContDiff` specialization of `crNormOn_comp_le`. -/
theorem crNormOn_comp_le_of_contDiff {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} {K : Set E} {K' : Set F} {f : E → F} {g : F → G} {B : ℝ}
    (hK : IsCompact K) (hK' : IsCompact K') (hf : ContDiff ℝ (r : ℕ∞) f)
    (hg : ContDiff ℝ (r : ℕ∞) g) (hmap : Set.MapsTo f K K') (hB0 : 0 ≤ B)
    (hBf : crNormOn r K f ≤ B) :
    crNormOn r K (g ∘ f) ≤ crCompConst r B * crNormOn r K' g :=
  crNormOn_comp_le hK isOpen_univ (Set.subset_univ K) hK' isOpen_univ (Set.subset_univ K')
    hf.contDiffOn hg.contDiffOn hmap hB0 hBf

end CrCompositionBounds

end Papers.arxiv_2608_19688
end
end

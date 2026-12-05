module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Ghost Transitions, Hyperbolic-Strip Contour `γ_M`, and Leibniz Deformation

This module defines the ghost-transition predicates and the hyperbolic-strip contour machinery
used throughout Section 6 (`sec_ghosts`) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- `IsGhostTransition` and `IsAbsContGhostTransition` (Definition, L953–957),
- the hyperbolic-strip region `ghostRegion M` and boundary contour `ghostContourSet M`
  (`eq:gammaM`),
- the counterclockwise contour integral `ghostContourIntegralCCW M G` and raw integral
  `ghostRawContourCCW M G`,
- super-exponential decay integrability lemmas `integrableOn_ghostRight_of_exp_bound` and
  `integrableOn_ghostLeft_of_exp_bound`,
- the 1D Leibniz contour-deformation theorem `ghostContourIntegralCCW_eq_of_differentiableOn`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Definition (Ghost Transition, L950–955): `IsGhostTransition`, `IsAbsContGhostTransition`,
    `IsAbsContGhostTransition.toIsGhostTransition`.
  - Contour `eq:gammaM` (L974–978): `ghostRegion`, `ghostContourSet`, `ghostBottomPoint`,
    `ghostRightCurve`, `ghostLeftCurve`, `ghostRawContourCCW`, `ghostContourIntegralCCW`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

/-! ### Ghost Transition Definitions -/

/-- A holomorphic function $F$ on $\Omega_{a, b}$ forming a Laplace pair $(\mu_l, \mu_r)$ with
separatrix $\mathrm{Re}\,s = c$ is a *ghost transition* if $\mu_r - \mu_l$ is nonzero on a set of
positive Lebesgue measure (`sec_ghosts`, L953–957). -/
def IsGhostTransition (F : ℂ → ℂ) (μ_l μ_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) : Prop :=
  DifferentiableOn ℂ F (verticalStrip a b) ∧ IsLaplacePair F μ_l μ_r a c b ∧
    0 < volume {t : ℝ | μ_r t ≠ μ_l t}

/-- Characterization of `IsGhostTransition`. -/
@[simp, grind =]
theorem isGhostTransition_iff (F : ℂ → ℂ) (μ_l μ_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) :
    IsGhostTransition F μ_l μ_r a c b ↔
      DifferentiableOn ℂ F (verticalStrip a b) ∧ IsLaplacePair F μ_l μ_r a c b ∧
        0 < volume {t : ℝ | μ_r t ≠ μ_l t} :=
  Iff.rfl

/-- An absolutely continuous Laplace pair $(f_l, f_r)$ for a holomorphic function $F$ on
$\Omega_{a, b}$ is an *absolutely continuous ghost transition* if $f_r - f_l$ is nonzero on a set
of positive Lebesgue measure (`sec_ghosts`, L953–957). -/
def IsAbsContGhostTransition (F : ℂ → ℂ) (f_l f_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) :
    Prop :=
  DifferentiableOn ℂ F (verticalStrip a b) ∧ IsAbsContLaplacePair F f_l f_r a c b ∧
    0 < volume {t : ℝ | f_r t ≠ f_l t}

/-- Characterization of `IsAbsContGhostTransition`. -/
@[simp, grind =]
theorem isAbsContGhostTransition_iff (F : ℂ → ℂ) (f_l f_r : ℝ → ℂ)
    (a : EReal) (c : ℝ) (b : EReal) :
    IsAbsContGhostTransition F f_l f_r a c b ↔
      DifferentiableOn ℂ F (verticalStrip a b) ∧ IsAbsContLaplacePair F f_l f_r a c b ∧
        0 < volume {t : ℝ | f_r t ≠ f_l t} :=
  Iff.rfl

/-- Every absolutely continuous ghost transition induces a ghost transition on the cumulative
primitives `(absContPrimitive f_l, absContPrimitive f_r)`. -/
theorem IsAbsContGhostTransition.toIsGhostTransition {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsAbsContGhostTransition F f_l f_r a c b) :
    IsGhostTransition F (absContPrimitive f_l) (absContPrimitive f_r) a c b := by
  refine ⟨h.1, h.2.1.toIsLaplacePair, ?_⟩
  by_contra hle
  have hzero : volume {t : ℝ | absContPrimitive f_r t ≠ absContPrimitive f_l t} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hopen : IsOpen {t : ℝ | absContPrimitive f_r t ≠ absContPrimitive f_l t} :=
    isOpen_ne_fun (continuous_absContPrimitive h.2.1.locInt_right)
      (continuous_absContPrimitive h.2.1.locInt_left)
  have hempty : {t : ℝ | absContPrimitive f_r t ≠ absContPrimitive f_l t} = ∅ :=
    (hopen.measure_eq_zero_iff volume).mp hzero
  have heq : ∀ t : ℝ, absContPrimitive (fun u ↦ f_r u - f_l u) t = 0 := fun t ↦ by
    have ht : absContPrimitive f_r t = absContPrimitive f_l t := by
      by_contra hne
      exact (Set.eq_empty_iff_forall_notMem.1 hempty t) hne
    have hi_r := (h.2.1.locInt_right.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (a := 0) (b := t)
    have hi_l := (h.2.1.locInt_left.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (a := 0) (b := t)
    simp only [absContPrimitive_apply] at ht ⊢
    rw [intervalIntegral.integral_sub hi_r hi_l, ht, sub_self]
  have hae := _root_.LocallyIntegrable.ae_hasDerivAt_integral
    (h.2.1.locInt_right.sub h.2.1.locInt_left)
  have heq' : (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, (f_r - f_l) u) = fun _ ↦ 0 := by
    ext x
    simpa [absContPrimitive_apply] using heq x
  have hae_eq : ∀ᵐ t ∂volume, f_r t = f_l t := by
    filter_upwards [hae] with t ht
    have h0 := (ht 0).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ congrFun heq'.symm x)
    have hzero_deriv : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) 0 t := hasDerivAt_const t 0
    exact sub_eq_zero.mp (h0.unique hzero_deriv)
  exact h.2.2.ne' (ae_iff.mp hae_eq)

/-! ### Hyperbolic-Strip Region `D_M` and Boundary Contour `γ_M` -/

/-- The open hyperbolic-strip region $D_M = \{\zeta \in \mathbb{C} :
\mathrm{Im}\,\zeta > M,\; |\mathrm{Re}\,\zeta| < \frac{\pi}{2\,\mathrm{Im}\,\zeta}\}$
(`eq:gammaM`). -/
def ghostRegion (M : ℝ) : Set ℂ :=
  {ζ : ℂ | M < ζ.im ∧ |ζ.re| < Real.pi / (2 * ζ.im)}

/-- Function-level unfolding of `ghostRegion`. -/
theorem ghostRegion_def (M : ℝ) :
    ghostRegion M = {ζ : ℂ | M < ζ.im ∧ |ζ.re| < Real.pi / (2 * ζ.im)} := by
  unfold ghostRegion; rfl

/-- Membership characterization of `ghostRegion`. -/
@[simp, grind =]
theorem mem_ghostRegion_iff (M : ℝ) (ζ : ℂ) :
    ζ ∈ ghostRegion M ↔ M < ζ.im ∧ |ζ.re| < Real.pi / (2 * ζ.im) := by
  unfold ghostRegion; rfl

/-- For `M > 0`, `ghostRegion M` is open in `ℂ`. -/
theorem isOpen_ghostRegion {M : ℝ} (hM : 0 < M) : IsOpen (ghostRegion M) := by
  have heq : ghostRegion M =
      {ζ : ℂ | M < ζ.im} ∩ {ζ : ℂ | |ζ.re| * (2 * ζ.im) < Real.pi} := by
    ext ζ
    simp only [mem_ghostRegion_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (lt_div_iff₀ (by linarith)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (lt_div_iff₀ (by linarith)).mpr h2⟩
  rw [heq]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt ((continuous_abs.comp Complex.continuous_re).mul
      (continuous_const.mul Complex.continuous_im)) continuous_const)

/-- `ghostRegion` is antitone in `M`. -/
theorem ghostRegion_anti {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) : ghostRegion M₂ ⊆ ghostRegion M₁ :=
  fun _ h ↦ ⟨lt_of_le_of_lt hM h.1, h.2⟩

/-- The boundary contour $\gamma_M$ of `ghostRegion M` (`eq:gammaM`). -/
def ghostContourSet (M : ℝ) : Set ℂ :=
  {ζ : ℂ | (M ≤ ζ.im ∧ |ζ.re| = Real.pi / (2 * ζ.im)) ∨
    (ζ.im = M ∧ |ζ.re| ≤ Real.pi / (2 * M))}

/-- Function-level unfolding of `ghostContourSet`. -/
theorem ghostContourSet_def (M : ℝ) :
    ghostContourSet M =
      {ζ : ℂ | (M ≤ ζ.im ∧ |ζ.re| = Real.pi / (2 * ζ.im)) ∨
        (ζ.im = M ∧ |ζ.re| ≤ Real.pi / (2 * M))} := by
  unfold ghostContourSet; rfl

/-- Membership characterization of `ghostContourSet`. -/
@[simp, grind =]
theorem mem_ghostContourSet_iff (M : ℝ) (ζ : ℂ) :
    ζ ∈ ghostContourSet M ↔
      (M ≤ ζ.im ∧ |ζ.re| = Real.pi / (2 * ζ.im)) ∨
        (ζ.im = M ∧ |ζ.re| ≤ Real.pi / (2 * M)) := by
  unfold ghostContourSet; rfl

/-- For `M > 0`, `closure (ghostRegion M)` is `{ζ | M ≤ ζ.im ∧ |ζ.re| ≤ π / (2 * ζ.im)}`. -/
theorem closure_ghostRegion_eq {M : ℝ} (hM : 0 < M) :
    closure (ghostRegion M) = {ζ : ℂ | M ≤ ζ.im ∧ |ζ.re| ≤ Real.pi / (2 * ζ.im)} := by
  let S : Set ℂ := {ζ : ℂ | M ≤ ζ.im ∧ |ζ.re| ≤ Real.pi / (2 * ζ.im)}
  have hS_closed : IsClosed S := by
    have heq : S = {ζ : ℂ | M ≤ ζ.im} ∩ {ζ : ℂ | |ζ.re| * (2 * ζ.im) ≤ Real.pi} := by
      ext ζ
      simp only [S, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (le_div_iff₀ (by linarith)).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (le_div_iff₀ (by linarith)).mpr h2⟩
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le ((continuous_abs.comp Complex.continuous_re).mul
        (continuous_const.mul Complex.continuous_im)) continuous_const)
  apply Subset.antisymm
  · refine closure_minimal (fun ζ hζ ↦ ⟨hζ.1.le, hζ.2.le⟩) hS_closed
  · intro ζ hζ
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 4) (min (1 / 2) (ε / (4 * (|ζ.re| / M + 1))))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    let τ' : ℝ := ζ.im + δ
    have hτ' : M < τ' := by linarith [hζ.1]
    have hτ'_pos : 0 < τ' := hM.trans hτ'
    let σ' : ℝ := ((ζ.im / τ') * (1 - δ / (|ζ.re| + 1))) * ζ.re
    have hscale_nonneg : 0 ≤ 1 - δ / (|ζ.re| + 1) := by
      have : δ / (|ζ.re| + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [min_le_right (ε / 4) (min (1 / 2) (ε / (4 * (|ζ.re| / M + 1)))),
          min_le_left (1 / 2 : ℝ) (ε / (4 * (|ζ.re| / M + 1))), abs_nonneg ζ.re]
      linarith
    have hscale_lt : 1 - δ / (|ζ.re| + 1) < 1 := by
      have : 0 < δ / (|ζ.re| + 1) := by positivity
      linarith
    let w : ℂ := (σ' : ℂ) + (τ' : ℂ) * Complex.I
    refine ⟨w, ?_, ?_⟩
    · rw [mem_ghostRegion_iff]
      have hwre : |w.re| = |σ'| := by simp [w]
      have hwim : w.im = τ' := by simp [w]
      rw [hwre, hwim]
      refine ⟨hτ', ?_⟩
      have hratio : 0 < ζ.im / τ' := div_pos (hM.trans_le hζ.1) hτ'_pos
      rw [show σ' = (ζ.im / τ') * (1 - δ / (|ζ.re| + 1)) * ζ.re from rfl, abs_mul, abs_mul,
        abs_of_pos hratio, abs_of_nonneg hscale_nonneg]
      have hre_bd : |ζ.re| ≤ Real.pi / (2 * ζ.im) := hζ.2
      calc
        ζ.im / τ' * (1 - δ / (|ζ.re| + 1)) * |ζ.re|
          ≤ ζ.im / τ' * (1 - δ / (|ζ.re| + 1)) * (Real.pi / (2 * ζ.im)) := by gcongr
        _ = (1 - δ / (|ζ.re| + 1)) * (Real.pi / (2 * τ')) := by
            have hzim : ζ.im ≠ 0 := (hM.trans_le hζ.1).ne'
            field_simp [hzim, hτ'_pos.ne']
        _ < 1 * (Real.pi / (2 * τ')) := by gcongr
        _ = Real.pi / (2 * τ') := one_mul _
    · rw [dist_comm, dist_eq_norm]
      have hre_diff : w.re - ζ.re =
          -((δ / τ' + (ζ.im / τ') * (δ / (|ζ.re| + 1))) * ζ.re) := by
        have hτ'_ne : τ' ≠ 0 := hτ'_pos.ne'
        simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, σ']
        field_simp [hτ'_ne]
        dsimp [τ']
        ring
      have hre_abs : |w.re - ζ.re| ≤ ε / 4 := by
        rw [hre_diff, abs_neg, abs_mul]
        have h1 : |δ / τ' + ζ.im / τ' * (δ / (|ζ.re| + 1))| ≤ δ / M + δ / (|ζ.re| + 1) := by
          have hpos1 : 0 ≤ δ / τ' := div_nonneg hδ.le hτ'_pos.le
          have hpos2 : 0 ≤ ζ.im / τ' * (δ / (|ζ.re| + 1)) :=
            mul_nonneg (div_nonneg (hM.trans_le hζ.1).le hτ'_pos.le)
              (div_nonneg hδ.le (by positivity))
          rw [abs_of_nonneg (add_nonneg hpos1 hpos2)]
          have hle1 : δ / τ' ≤ δ / M := div_le_div_of_nonneg_left hδ.le hM hτ'.le
          have hle2 : ζ.im / τ' ≤ 1 := (div_le_one hτ'_pos).mpr (by dsimp [τ']; linarith)
          have hle3 : ζ.im / τ' * (δ / (|ζ.re| + 1)) ≤ 1 * (δ / (|ζ.re| + 1)) :=
            mul_le_mul_of_nonneg_right hle2 (div_nonneg hδ.le (by positivity))
          linarith
        have h2 : |ζ.re| / (|ζ.re| + 1) ≤ 1 :=
          (div_le_one (by positivity : 0 < |ζ.re| + 1)).mpr (by linarith)
        have hδ_bd : δ ≤ ε / (4 * (|ζ.re| / M + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc
          |δ / τ' + ζ.im / τ' * (δ / (|ζ.re| + 1))| * |ζ.re|
            ≤ (δ / M + δ / (|ζ.re| + 1)) * |ζ.re| := by gcongr
          _ = δ * (|ζ.re| / M + |ζ.re| / (|ζ.re| + 1)) := by ring
          _ ≤ δ * (|ζ.re| / M + 1) := by gcongr
          _ ≤ (ε / (4 * (|ζ.re| / M + 1))) * (|ζ.re| / M + 1) := by gcongr
          _ = ε / 4 := by
              have hpos : (0 : ℝ) < |ζ.re| / M + 1 := by positivity
              field_simp [hpos.ne']
      have him_abs : |w.im - ζ.im| ≤ ε / 4 := by
        have hδ_bd : δ ≤ ε / 4 := min_le_left _ _
        simpa [w, τ', abs_of_pos hδ] using hδ_bd
      have hdecomp : w - ζ = ((w.re - ζ.re : ℝ) : ℂ) + ((w.im - ζ.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      calc
        ‖w - ζ‖ = ‖((w.re - ζ.re : ℝ) : ℂ) + ((w.im - ζ.im : ℝ) : ℂ) * Complex.I‖ := by
            rw [hdecomp]
        _ ≤ ‖((w.re - ζ.re : ℝ) : ℂ)‖ + ‖((w.im - ζ.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |w.re - ζ.re| + |w.im - ζ.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ε / 4 + ε / 4 := add_le_add hre_abs him_abs
        _ < ε := by linarith

/-- `closure (ghostRegion M)` decomposes into `ghostRegion M` and `ghostContourSet M`. -/
theorem closure_ghostRegion_eq_union {M : ℝ} (hM : 0 < M) :
    closure (ghostRegion M) = ghostRegion M ∪ ghostContourSet M := by
  rw [closure_ghostRegion_eq hM]
  ext ζ
  simp only [mem_ofPred_eq, mem_union, mem_ghostRegion_iff, mem_ghostContourSet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact Or.inr (Or.inr ⟨rfl, h2⟩)
    · rcases eq_or_lt_of_le h2 with h2' | h2'
      · exact Or.inr (Or.inl ⟨h1'.le, h2'⟩)
      · exact Or.inl ⟨h1', h2'⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h2⟩)
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨h1, h2.le⟩
    · exact ⟨le_rfl, h2⟩

/-- `ghostRegion M` and `ghostContourSet M` are disjoint. -/
theorem disjoint_ghostRegion_ghostContourSet (M : ℝ) :
    Disjoint (ghostRegion M) (ghostContourSet M) := by
  rw [Set.disjoint_left]
  rintro ζ ⟨h1, h2⟩ (⟨_, h3⟩ | ⟨h3, _⟩) <;> linarith

/-! ### Contour Parametrization and Super-Exponential Decay -/

/-- Bottom segment parametrization $\sigma + i M$ of $\gamma_M$. -/
noncomputable def ghostBottomPoint (M σ : ℝ) : ℂ :=
  (σ : ℂ) + (M : ℂ) * Complex.I

/-- Right hyperbolic branch parametrization $\frac{\pi}{2\tau} + i\tau$ of $\gamma_M$. -/
noncomputable def ghostRightCurve (τ : ℝ) : ℂ :=
  ((Real.pi / (2 * τ) : ℝ) : ℂ) + (τ : ℂ) * Complex.I

/-- Derivative $-\frac{\pi}{2\tau^2} + i$ of `ghostRightCurve`. -/
noncomputable def ghostRightDeriv (τ : ℝ) : ℂ :=
  ((-Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I

/-- Left hyperbolic branch parametrization $-\frac{\pi}{2\tau} + i\tau$ of $\gamma_M$. -/
noncomputable def ghostLeftCurve (τ : ℝ) : ℂ :=
  ((-Real.pi / (2 * τ) : ℝ) : ℂ) + (τ : ℂ) * Complex.I

/-- Derivative $\frac{\pi}{2\tau^2} + i$ of `ghostLeftCurve`. -/
noncomputable def ghostLeftDeriv (τ : ℝ) : ℂ :=
  ((Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I

/-- The super-exponential kernel $e^{e^{-\zeta^2}}$. -/
noncomputable def ghostExp (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.exp (-ζ ^ 2))

theorem ghostBottomPoint_def (M σ : ℝ) :
    ghostBottomPoint M σ = (σ : ℂ) + (M : ℂ) * Complex.I := by
  unfold ghostBottomPoint; rfl

theorem ghostRightCurve_def (τ : ℝ) :
    ghostRightCurve τ = ((Real.pi / (2 * τ) : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by
  unfold ghostRightCurve; rfl

theorem ghostRightDeriv_def (τ : ℝ) :
    ghostRightDeriv τ = ((-Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I := by
  unfold ghostRightDeriv; rfl

theorem ghostLeftCurve_def (τ : ℝ) :
    ghostLeftCurve τ = ((-Real.pi / (2 * τ) : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by
  unfold ghostLeftCurve; rfl

theorem ghostLeftDeriv_def (τ : ℝ) :
    ghostLeftDeriv τ = ((Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I := by
  unfold ghostLeftDeriv; rfl

theorem ghostExp_def (ζ : ℂ) : ghostExp ζ = Complex.exp (Complex.exp (-ζ ^ 2)) := by
  unfold ghostExp; rfl

theorem continuous_ghostBottomPoint (M : ℝ) : Continuous (ghostBottomPoint M) := by
  have h : ghostBottomPoint M = fun σ : ℝ ↦ (σ : ℂ) + (M : ℂ) * Complex.I :=
    funext (ghostBottomPoint_def M)
  rw [h]
  exact Complex.continuous_ofReal.add continuous_const

@[simp]
theorem ghostBottomPoint_re (M σ : ℝ) : (ghostBottomPoint M σ).re = σ := by
  unfold ghostBottomPoint
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]

@[simp]
theorem ghostBottomPoint_im (M σ : ℝ) : (ghostBottomPoint M σ).im = M := by
  unfold ghostBottomPoint
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

@[simp]
theorem ghostRightCurve_re (τ : ℝ) : (ghostRightCurve τ).re = Real.pi / (2 * τ) := by
  unfold ghostRightCurve
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp]
theorem ghostRightCurve_im (τ : ℝ) : (ghostRightCurve τ).im = τ := by
  unfold ghostRightCurve
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

@[simp]
theorem ghostLeftCurve_re (τ : ℝ) : (ghostLeftCurve τ).re = -Real.pi / (2 * τ) := by
  unfold ghostLeftCurve
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp]
theorem ghostLeftCurve_im (τ : ℝ) : (ghostLeftCurve τ).im = τ := by
  unfold ghostLeftCurve
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

theorem ghostBottomPoint_mem_ghostContourSet {M σ : ℝ} (hσ : |σ| ≤ Real.pi / (2 * M)) :
    ghostBottomPoint M σ ∈ ghostContourSet M :=
  Or.inr ⟨ghostBottomPoint_im M σ, by rw [ghostBottomPoint_re]; exact hσ⟩

theorem ghostRightCurve_mem_ghostContourSet {M τ : ℝ} (hM : 0 < M) (hτ : M ≤ τ) :
    ghostRightCurve τ ∈ ghostContourSet M := by
  refine Or.inl ⟨by rw [ghostRightCurve_im]; exact hτ, ?_⟩
  rw [ghostRightCurve_re, ghostRightCurve_im,
    abs_of_pos (div_pos Real.pi_pos (by linarith))]

theorem ghostLeftCurve_mem_ghostContourSet {M τ : ℝ} (hM : 0 < M) (hτ : M ≤ τ) :
    ghostLeftCurve τ ∈ ghostContourSet M := by
  refine Or.inl ⟨by rw [ghostLeftCurve_im]; exact hτ, ?_⟩
  rw [ghostLeftCurve_re, ghostLeftCurve_im, neg_div, abs_neg,
    abs_of_pos (div_pos Real.pi_pos (by linarith))]

theorem ghostExp_differentiable : Differentiable ℂ ghostExp :=
  (Differentiable.cexp (differentiable_pow 2).neg).cexp

theorem ghostExp_continuous : Continuous ghostExp :=
  ghostExp_differentiable.continuous

theorem hasDerivAt_ghostRightCurve {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt ghostRightCurve (ghostRightDeriv τ) τ := by
  have hre : HasDerivAt (fun t : ℝ ↦ Real.pi / (2 * t)) (-Real.pi / (2 * τ ^ 2)) τ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hdiv := (hasDerivAt_const τ Real.pi).div hmul (mul_ne_zero two_ne_zero hτ)
    convert hdiv using 1
    field_simp [hτ]
    ring
  have him : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
  exact (hre.ofReal_comp).add him

theorem hasDerivAt_ghostLeftCurve {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt ghostLeftCurve (ghostLeftDeriv τ) τ := by
  have hre : HasDerivAt (fun t : ℝ ↦ -Real.pi / (2 * t)) (Real.pi / (2 * τ ^ 2)) τ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hdiv := (hasDerivAt_const τ (-Real.pi)).div hmul (mul_ne_zero two_ne_zero hτ)
    convert hdiv using 1
    field_simp [hτ]
    ring
  have him : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
  exact (hre.ofReal_comp).add him

/-- Along the right hyperbolic branch, `exp (-ζ^2) = -exp (τ^2 - (π / (2τ))^2)` is negative real.
-/
theorem cexp_neg_sq_ghostRightCurve {τ : ℝ} (hτ : τ ≠ 0) :
    Complex.exp (-(ghostRightCurve τ) ^ 2) =
      -(Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2) : ℂ) := by
  have hsq : -(ghostRightCurve τ) ^ 2 =
      ((τ ^ 2 - (Real.pi / (2 * τ)) ^ 2 : ℝ) : ℂ) - ((Real.pi : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.neg_re, sq, Complex.mul_re, ghostRightCurve_re, ghostRightCurve_im,
        Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]
      ring
    · rw [Complex.neg_im, sq, Complex.mul_im, ghostRightCurve_re, ghostRightCurve_im,
        Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      field_simp [hτ]
      ring
  rw [hsq, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
    inv_one, mul_neg_one, Complex.ofReal_exp]

/-- Along the left hyperbolic branch, `exp (-ζ^2) = -exp (τ^2 - (π / (2τ))^2)` is negative real.
-/
theorem cexp_neg_sq_ghostLeftCurve {τ : ℝ} (hτ : τ ≠ 0) :
    Complex.exp (-(ghostLeftCurve τ) ^ 2) =
      -(Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2) : ℂ) := by
  have hsq : -(ghostLeftCurve τ) ^ 2 =
      ((τ ^ 2 - (Real.pi / (2 * τ)) ^ 2 : ℝ) : ℂ) + ((Real.pi : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.neg_re, sq, Complex.mul_re, ghostLeftCurve_re, ghostLeftCurve_im,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, neg_div]
      ring
    · rw [Complex.neg_im, sq, Complex.mul_im, ghostLeftCurve_re, ghostLeftCurve_im,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      field_simp [hτ]
      ring
  rw [hsq, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.ofReal_exp]

/-- Norm of `ghostExp` along the right hyperbolic branch. -/
theorem norm_ghostExp_ghostRightCurve {τ : ℝ} (hτ : τ ≠ 0) :
    ‖ghostExp (ghostRightCurve τ)‖ =
      Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) := by
  simp only [ghostExp, cexp_neg_sq_ghostRightCurve hτ, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Norm of `ghostExp` along the left hyperbolic branch. -/
theorem norm_ghostExp_ghostLeftCurve {τ : ℝ} (hτ : τ ≠ 0) :
    ‖ghostExp (ghostLeftCurve τ)‖ =
      Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) := by
  simp only [ghostExp, cexp_neg_sq_ghostLeftCurve hτ, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Counterclockwise raw contour integral $\int_{\gamma_M^{\mathrm{CCW}}} G(\zeta)\,d\zeta$. -/
noncomputable def ghostRawContourCCW (M : ℝ) (G : ℂ → ℂ) : ℂ :=
  (∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)), G (ghostBottomPoint M σ)) +
    (∫ τ in Ioi M, ghostRightDeriv τ * G (ghostRightCurve τ)) -
    (∫ τ in Ioi M, ghostLeftDeriv τ * G (ghostLeftCurve τ))

/-- Unfolding lemma for `ghostRawContourCCW`. -/
theorem ghostRawContourCCW_def (M : ℝ) (G : ℂ → ℂ) :
    ghostRawContourCCW M G =
      (∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)), G (ghostBottomPoint M σ)) +
        (∫ τ in Ioi M, ghostRightDeriv τ * G (ghostRightCurve τ)) -
        (∫ τ in Ioi M, ghostLeftDeriv τ * G (ghostLeftCurve τ)) := by
  unfold ghostRawContourCCW; rfl

/-- Normalized counterclockwise contour integral
$\frac{1}{2\pi i}\int_{\gamma_M^{\mathrm{CCW}}} G(\zeta)\,d\zeta$. -/
noncomputable def ghostContourIntegralCCW (M : ℝ) (G : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ghostRawContourCCW M G

theorem ghostContourIntegralCCW_def (M : ℝ) (G : ℂ → ℂ) :
    ghostContourIntegralCCW M G = (2 * Real.pi * Complex.I)⁻¹ * ghostRawContourCCW M G := by
  unfold ghostContourIntegralCCW; rfl

/-! ### Super-Exponential Integrability Along $\gamma_M$ -/

private lemma ghost_decay_le_exp_neg {τ A : ℝ} (hτ2 : 2 ≤ τ) (hτA : |A| + 2 ≤ τ) :
    Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) * Real.exp (A * τ) ≤
      Real.exp (-2 * τ) := by
  have hτ_pos : 0 < τ := by linarith
  have hpi_le : Real.pi / (2 * τ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_lt_d2]
  have hpi_nonneg : 0 ≤ Real.pi / (2 * τ) := by positivity
  have hsq_le : (Real.pi / (2 * τ)) ^ 2 ≤ 1 := by nlinarith
  have hexp_ge : τ ^ 2 ≤ Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2) := by
    have h1 : τ ^ 2 ≤ (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2) + 1 := by linarith
    exact h1.trans (Real.add_one_le_exp _)
  have hAτ : A * τ ≤ |A| * τ :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hτ_pos.le
  have hτ_sq : (|A| + 2) * τ ≤ τ ^ 2 := by nlinarith
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem continuousAt_ghostRightDeriv {τ : ℝ} (hτ : τ ≠ 0) :
    ContinuousAt ghostRightDeriv τ := by
  unfold ghostRightDeriv
  have hreal : ContinuousAt (fun t : ℝ ↦ -Real.pi / (2 * t ^ 2)) τ :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ))
  exact (Complex.continuous_ofReal.continuousAt.comp hreal).add continuousAt_const

theorem continuousAt_ghostLeftDeriv {τ : ℝ} (hτ : τ ≠ 0) :
    ContinuousAt ghostLeftDeriv τ := by
  unfold ghostLeftDeriv
  have hreal : ContinuousAt (fun t : ℝ ↦ Real.pi / (2 * t ^ 2)) τ :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ))
  exact (Complex.continuous_ofReal.continuousAt.comp hreal).add continuousAt_const

/-- Any function continuous on `Ici M` and bounded by `B * exp (A * τ)` along `ghostRightCurve`
is integrable against `ghostRightDeriv * ghostExp` on `Ioi M`. -/
theorem integrableOn_ghostRight_of_exp_bound {M : ℝ} (hM : 0 < M) {G : ℂ → ℂ}
    (hcont : ContinuousOn (fun τ ↦ G (ghostRightCurve τ)) (Ici M))
    {A B : ℝ} (hbd : ∀ τ ∈ Ici M, ‖G (ghostRightCurve τ)‖ ≤ B * Real.exp (A * τ)) :
    IntegrableOn (fun τ ↦ ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
      G (ghostRightCurve τ))) (Ioi M) := by
  let T : ℝ := max (M + 1) (max 2 (|A| + 2))
  have hMT : M < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hd_cont : ContinuousOn ghostRightDeriv (Ici M) := fun τ hτ ↦
    (continuousAt_ghostRightDeriv (hM.trans_le hτ).ne').continuousWithinAt
  have hge_cont : ContinuousOn (fun τ ↦ ghostExp (ghostRightCurve τ)) (Ici M) := fun τ hτ ↦
    (ghostExp_continuous.continuousAt.comp
      (hasDerivAt_ghostRightCurve (hM.trans_le hτ).ne').continuousAt).continuousWithinAt
  have hprod_cont : ContinuousOn (fun τ ↦ ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
      G (ghostRightCurve τ))) (Ici M) := hd_cont.mul (hge_cont.mul hcont)
  have hIoc : IntegrableOn (fun τ ↦ ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
      G (ghostRightCurve τ))) (Ioc M T) :=
    (hprod_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun τ ↦ ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
      G (ghostRightCurve τ))) (Ioi T) := by
    let C : ℝ := (Real.pi / (2 * M ^ 2) + 1) * max B 0
    have hC_int : IntegrableOn (fun τ : ℝ ↦ C * Real.exp (-2 * τ)) (Ioi T) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) T).const_mul C
    refine hC_int.mono' ((hprod_cont.mono (Ioi_subset_Ici hMT.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : T < τ)
    have hτM : M ≤ τ := (hMT.trans hτ).le
    have hτ2 : 2 ≤ τ := ((le_max_left 2 (|A| + 2)).trans (le_max_right (M + 1) _)).trans hτ.le
    have hτA : |A| + 2 ≤ τ :=
      ((le_max_right 2 (|A| + 2)).trans (le_max_right (M + 1) _)).trans hτ.le
    have hτ0 : τ ≠ 0 := (hM.trans_le hτM).ne'
    have hd_bd : ‖ghostRightDeriv τ‖ ≤ Real.pi / (2 * M ^ 2) + 1 := by
      unfold ghostRightDeriv
      calc
        ‖((-Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I‖
          ≤ ‖((-Real.pi / (2 * τ ^ 2) : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
        _ = Real.pi / (2 * τ ^ 2) + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
              abs_of_pos (div_pos Real.pi_pos (by positivity)), Complex.norm_I]
        _ ≤ Real.pi / (2 * M ^ 2) + 1 := by gcongr
    have hG_bd : ‖G (ghostRightCurve τ)‖ ≤ max B 0 * Real.exp (A * τ) :=
      (hbd τ hτM).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos _).le)
    calc
      ‖ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) * G (ghostRightCurve τ))‖
        = ‖ghostRightDeriv τ‖ * (‖ghostExp (ghostRightCurve τ)‖ * ‖G (ghostRightCurve τ)‖) := by
            rw [norm_mul, norm_mul]
      _ ≤ (Real.pi / (2 * M ^ 2) + 1) *
            (Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) *
              (max B 0 * Real.exp (A * τ))) := by
            rw [norm_ghostExp_ghostRightCurve hτ0]
            gcongr
      _ = C * (Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) * Real.exp (A * τ)) := by
            dsimp [C]; ring
      _ ≤ C * Real.exp (-2 * τ) := by
            gcongr
            exact ghost_decay_le_exp_neg hτ2 hτA
  rw [← Set.Ioc_union_Ioi_eq_Ioi hMT.le]
  exact hIoc.union hIoi

/-- Any function continuous on `Ici M` and bounded by `B * exp (A * τ)` along `ghostLeftCurve`
is integrable against `ghostLeftDeriv * ghostExp` on `Ioi M`. -/
theorem integrableOn_ghostLeft_of_exp_bound {M : ℝ} (hM : 0 < M) {G : ℂ → ℂ}
    (hcont : ContinuousOn (fun τ ↦ G (ghostLeftCurve τ)) (Ici M))
    {A B : ℝ} (hbd : ∀ τ ∈ Ici M, ‖G (ghostLeftCurve τ)‖ ≤ B * Real.exp (A * τ)) :
    IntegrableOn (fun τ ↦ ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) *
      G (ghostLeftCurve τ))) (Ioi M) := by
  let T : ℝ := max (M + 1) (max 2 (|A| + 2))
  have hMT : M < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hd_cont : ContinuousOn ghostLeftDeriv (Ici M) := fun τ hτ ↦
    (continuousAt_ghostLeftDeriv (hM.trans_le hτ).ne').continuousWithinAt
  have hge_cont : ContinuousOn (fun τ ↦ ghostExp (ghostLeftCurve τ)) (Ici M) := fun τ hτ ↦
    (ghostExp_continuous.continuousAt.comp
      (hasDerivAt_ghostLeftCurve (hM.trans_le hτ).ne').continuousAt).continuousWithinAt
  have hprod_cont : ContinuousOn (fun τ ↦ ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) *
      G (ghostLeftCurve τ))) (Ici M) := hd_cont.mul (hge_cont.mul hcont)
  have hIoc : IntegrableOn (fun τ ↦ ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) *
      G (ghostLeftCurve τ))) (Ioc M T) :=
    (hprod_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun τ ↦ ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) *
      G (ghostLeftCurve τ))) (Ioi T) := by
    let C : ℝ := (Real.pi / (2 * M ^ 2) + 1) * max B 0
    have hC_int : IntegrableOn (fun τ : ℝ ↦ C * Real.exp (-2 * τ)) (Ioi T) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) T).const_mul C
    refine hC_int.mono' ((hprod_cont.mono (Ioi_subset_Ici hMT.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : T < τ)
    have hτM : M ≤ τ := (hMT.trans hτ).le
    have hτ2 : 2 ≤ τ := ((le_max_left 2 (|A| + 2)).trans (le_max_right (M + 1) _)).trans hτ.le
    have hτA : |A| + 2 ≤ τ :=
      ((le_max_right 2 (|A| + 2)).trans (le_max_right (M + 1) _)).trans hτ.le
    have hτ0 : τ ≠ 0 := (hM.trans_le hτM).ne'
    have hd_bd : ‖ghostLeftDeriv τ‖ ≤ Real.pi / (2 * M ^ 2) + 1 := by
      unfold ghostLeftDeriv
      calc
        ‖((Real.pi / (2 * τ ^ 2) : ℝ) : ℂ) + Complex.I‖
          ≤ ‖((Real.pi / (2 * τ ^ 2) : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
        _ = Real.pi / (2 * τ ^ 2) + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos Real.pi_pos (by positivity)), Complex.norm_I]
        _ ≤ Real.pi / (2 * M ^ 2) + 1 := by gcongr
    have hG_bd : ‖G (ghostLeftCurve τ)‖ ≤ max B 0 * Real.exp (A * τ) :=
      (hbd τ hτM).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos _).le)
    calc
      ‖ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * G (ghostLeftCurve τ))‖
        = ‖ghostLeftDeriv τ‖ * (‖ghostExp (ghostLeftCurve τ)‖ * ‖G (ghostLeftCurve τ)‖) := by
            rw [norm_mul, norm_mul]
      _ ≤ (Real.pi / (2 * M ^ 2) + 1) *
            (Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) *
              (max B 0 * Real.exp (A * τ))) := by
            rw [norm_ghostExp_ghostLeftCurve hτ0]
            gcongr
      _ = C * (Real.exp (-Real.exp (τ ^ 2 - (Real.pi / (2 * τ)) ^ 2)) * Real.exp (A * τ)) := by
            dsimp [C]; ring
      _ ≤ C * Real.exp (-2 * τ) := by
            gcongr
            exact ghost_decay_le_exp_neg hτ2 hτA
  rw [← Set.Ioc_union_Ioi_eq_Ioi hMT.le]
  exact hIoc.union hIoi

/-! ### 1D Leibniz Contour Deformation -/

private lemma hasDerivAt_intervalIntegral_right_endpoint {G : ℂ → ℂ} {α : ℝ → ℝ} {α' τ₀ : ℝ}
    (hα : HasDerivAt α α' τ₀) (hG_cont : ∀ᶠ p : ℝ × ℝ in 𝓝 (α τ₀, τ₀),
      ContinuousAt (fun z : ℝ × ℝ ↦ G ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) p) :
    HasDerivAt (fun τ : ℝ ↦ ∫ σ in (α τ₀)..(α τ), G ((σ : ℂ) + (τ : ℂ) * Complex.I))
      ((α' : ℂ) * G ((α τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I)) τ₀ := by
  let L : ℂ := G ((α τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I)
  have h1 : HasDerivAt (fun τ : ℝ ↦ ((α τ - α τ₀ : ℝ) : ℂ) * L) ((α' : ℂ) * L) τ₀ :=
    ((hα.sub_const (α τ₀)).ofReal_comp).mul_const L
  have h2 : HasDerivAt
      (fun τ : ℝ ↦ ∫ σ in (α τ₀)..(α τ), (G ((σ : ℂ) + (τ : ℂ) * Complex.I) - L)) 0 τ₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let η : ℝ := c / (2 * (|α'| + 1))
    have hη : 0 < η := by positivity
    have hL_cont : ContinuousAt (fun z : ℝ × ℝ ↦ G ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))
        (α τ₀, τ₀) := hG_cont.self_of_nhds
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.1
      ((Metric.tendsto_nhds.1 hL_cont.tendsto η hη).and hG_cont)
    have h_ev_τ : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| < δ₁ / 2 ∧ |α τ - α τ₀| < δ₁ / 2 ∧
        |α τ - α τ₀| ≤ (|α'| + 1) * |τ - τ₀| := by
      have ht1 : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| < δ₁ / 2 :=
        Metric.tendsto_nhds.1 tendsto_id (δ₁ / 2) (half_pos hδ₁_pos)
      have ht2 : ∀ᶠ τ in 𝓝 τ₀, |α τ - α τ₀| < δ₁ / 2 :=
        Metric.tendsto_nhds.1 hα.continuousAt.tendsto (δ₁ / 2) (half_pos hδ₁_pos)
      have ht3 : ∀ᶠ τ in 𝓝 τ₀, |α τ - α τ₀ - (τ - τ₀) * α'| ≤ 1 * |τ - τ₀| := by
        simpa [Real.norm_eq_abs, smul_eq_mul] using
          (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hα) (by norm_num : (0 : ℝ) < 1))
      filter_upwards [ht1, ht2, ht3] with τ h1' h2' h3'
      refine ⟨h1', h2', ?_⟩
      calc
        |α τ - α τ₀| = |(α τ - α τ₀ - (τ - τ₀) * α') + (τ - τ₀) * α'| := by ring_nf
        _ ≤ |α τ - α τ₀ - (τ - τ₀) * α'| + |(τ - τ₀) * α'| := abs_add_le _ _
        _ ≤ 1 * |τ - τ₀| + |τ - τ₀| * |α'| := by rw [abs_mul]; gcongr
        _ = (|α'| + 1) * |τ - τ₀| := by ring
    filter_upwards [h_ev_τ] with τ ⟨hτ_d, hα_d, hα_lip⟩
    have hbd_sub : ∀ σ ∈ uIoc (α τ₀) (α τ),
        ‖G ((σ : ℂ) + (τ : ℂ) * Complex.I) - L‖ ≤ η := fun σ hσ ↦ by
      have hσ_uIcc := uIoc_subset_uIcc hσ
      have hσ_le : |σ - α τ₀| ≤ |α τ - α τ₀| := by
        rcases le_total (α τ₀) (α τ) with hle | hle
        · rw [uIcc_of_le hle] at hσ_uIcc
          rw [abs_of_nonneg (sub_nonneg.2 hσ_uIcc.1), abs_of_nonneg (sub_nonneg.2 hle)]
          linarith [hσ_uIcc.2]
        · rw [uIcc_of_ge hle] at hσ_uIcc
          rw [abs_of_nonpos (sub_nonpos.2 hσ_uIcc.2), abs_of_nonpos (sub_nonpos.2 hle)]
          linarith [hσ_uIcc.1]
      have hdist_pair : dist (σ, τ) (α τ₀, τ₀) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using (hσ_le.trans_lt hα_d).trans (half_lt_self hδ₁_pos),
          by simpa [Real.dist_eq] using hτ_d.trans (half_lt_self hδ₁_pos)⟩
      exact (by simpa [dist_eq_norm, L] using (hδ₁_ball hdist_pair).1.le)
    have hnorm : ‖∫ σ in (α τ₀)..(α τ), (G ((σ : ℂ) + (τ : ℂ) * Complex.I) - L)‖ ≤
        η * |α τ - α τ₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbd_sub
    simpa only [sub_zero, smul_zero, Real.norm_eq_abs] using calc
      ‖∫ σ in (α τ₀)..(α τ), (G ((σ : ℂ) + (τ : ℂ) * Complex.I) - L)‖
        ≤ η * |α τ - α τ₀| := hnorm
      _ ≤ η * ((|α'| + 1) * |τ - τ₀|) := mul_le_mul_of_nonneg_left hα_lip hη.le
      _ = (c / 2) * |τ - τ₀| := by
          dsimp [η]
          have hpos : (0 : ℝ) < |α'| + 1 := by positivity
          field_simp [hpos.ne']
      _ ≤ c * |τ - τ₀| := by nlinarith [abs_nonneg (τ - τ₀)]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.1 hG_cont
  have h_ev_int : ∀ᶠ (τ : ℝ) in 𝓝 τ₀,
      IntervalIntegrable (fun σ ↦ G ((σ : ℂ) + (τ : ℂ) * Complex.I)) volume (α τ₀) (α τ) := by
    have ht1 : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| < δ₀ :=
      Metric.tendsto_nhds.1 tendsto_id δ₀ hδ₀_pos
    have ht2 : ∀ᶠ τ in 𝓝 τ₀, |α τ - α τ₀| < δ₀ :=
      Metric.tendsto_nhds.1 hα.continuousAt.tendsto δ₀ hδ₀_pos
    filter_upwards [ht1, ht2] with τ hτ_d hα_d
    refine ContinuousOn.intervalIntegrable fun σ hσ ↦ ?_
    have hσ_le : |σ - α τ₀| ≤ |α τ - α τ₀| := by
      rcases le_total (α τ₀) (α τ) with hle | hle
      · rw [uIcc_of_le hle] at hσ
        rw [abs_of_nonneg (sub_nonneg.2 hσ.1), abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [hσ.2]
      · rw [uIcc_of_ge hle] at hσ
        rw [abs_of_nonpos (sub_nonpos.2 hσ.2), abs_of_nonpos (sub_nonpos.2 hle)]
        linarith [hσ.1]
    have hdist_pair : dist (σ, τ) (α τ₀, τ₀) < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hσ_le.trans_lt hα_d,
        by simpa [Real.dist_eq] using hτ_d⟩
    have hcat : ContinuousAt (fun z : ℝ × ℝ ↦ G ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) (σ, τ) :=
      hδ₀_ball hdist_pair
    have hline : ContinuousAt (fun s : ℝ ↦ (s, τ)) σ :=
      continuousAt_id.prodMk continuousAt_const
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ (s, τ)) hcat hline).continuousWithinAt
  have hsum := (h1.add h2).congr_deriv (add_zero _)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [h_ev_int] with τ hint
  dsimp only [Pi.add_apply]
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  simp only [L]
  ring

private lemma ghostTrapezoid_hasDerivAt {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H U) {α β : ℝ → ℝ} {α' β' τ₀ : ℝ}
    (hα : HasDerivAt α α' τ₀) (hβ : HasDerivAt β β' τ₀) (hαβ : α τ₀ ≤ β τ₀)
    (hseg : ∀ σ ∈ Icc (α τ₀) (β τ₀), (σ : ℂ) + (τ₀ : ℂ) * Complex.I ∈ U) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ σ in (α τ)..(β τ), H ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (((β' : ℂ) + Complex.I) * H ((β τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I) -
        ((α' : ℂ) + Complex.I) * H ((α τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I)) τ₀ := by
  have hex_r : ∀ σ : ℝ, σ ∈ Icc (α τ₀) (β τ₀) →
      ∃ r > (0 : ℝ), Metric.ball ((σ : ℂ) + (τ₀ : ℂ) * Complex.I) (2 * r) ⊆ U := fun σ hσ ↦ by
    have hmem : (σ : ℂ) + (τ₀ : ℂ) * Complex.I ∈ U := hseg σ hσ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hmem
    refine ⟨r / 2, half_pos hr, ?_⟩
    simpa [mul_div_cancel₀ r two_ne_zero] using hball
  choose r hr_pos hr_ball using fun σ (hσ : σ ∈ Icc (α τ₀) (β τ₀)) ↦ hex_r σ hσ
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun σ : Icc (α τ₀) (β τ₀) ↦ Metric.ball (σ : ℝ) (r σ.1 σ.2))
    (fun _ ↦ Metric.isOpen_ball)
    fun σ hσ ↦ mem_iUnion.2 ⟨⟨σ, hσ⟩, Metric.mem_ball_self (hr_pos σ hσ)⟩
  have h0_mem : α τ₀ ∈ Icc (α τ₀) (β τ₀) := ⟨le_rfl, hαβ⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨σ₀, hσ₀s, _⟩ := mem_iUnion₂.1 (hs h0_mem)
    exact ⟨σ₀, hσ₀s⟩
  let r₀ : ℝ := s.inf' hs_ne fun σ ↦ r σ.1 σ.2
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).2 fun σ _ ↦ hr_pos σ.1 σ.2
  let K_box : Set (ℝ × ℝ) :=
    Icc (α τ₀ - r₀ / 2) (β τ₀ + r₀ / 2) ×ˢ Icc (τ₀ - r₀ / 2) (τ₀ + r₀ / 2)
  have hK_box_compact : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hK_box_sub : ∀ p ∈ K_box, (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ U := by
    rintro ⟨σ, τ⟩ ⟨hσ_box, hτ_box⟩
    let σ' : ℝ := max (α τ₀) (min (β τ₀) σ)
    have hσ'_mem : σ' ∈ Icc (α τ₀) (β τ₀) :=
      ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩
    have hσ_diff : |σ - σ'| ≤ r₀ / 2 := by
      dsimp [σ']
      rcases le_total σ (α τ₀) with hle | hge
      · rw [min_eq_right (hle.trans hαβ), max_eq_left hle, abs_of_nonpos (by linarith)]
        linarith [hσ_box.1]
      · rcases le_total σ (β τ₀) with hle2 | hge2
        · rw [min_eq_right hle2, max_eq_right hge, sub_self, abs_zero]
          positivity
        · rw [min_eq_left hge2, max_eq_right hαβ, abs_of_nonneg (by linarith)]
          linarith [hσ_box.2]
    obtain ⟨σ₀, hσ₀s, hσ₀_ball⟩ := mem_iUnion₂.1 (hs hσ'_mem)
    have hr₀_le : r₀ ≤ r σ₀.1 σ₀.2 :=
      Finset.inf'_le (fun v : Icc (α τ₀) (β τ₀) ↦ r v.1 v.2) hσ₀s
    have hdist : dist ((σ : ℂ) + (τ : ℂ) * Complex.I) ((σ₀.1 : ℂ) + (τ₀ : ℂ) * Complex.I) <
        2 * r σ₀.1 σ₀.2 := by
      have h1 : |σ - σ₀.1| < r σ₀.1 σ₀.2 + r₀ / 2 := by
        have hball' : |σ' - σ₀.1| < r σ₀.1 σ₀.2 := by
          simpa [Real.dist_eq] using Metric.mem_ball.1 hσ₀_ball
        calc
          |σ - σ₀.1| = |(σ - σ') + (σ' - σ₀.1)| := by ring_nf
          _ ≤ |σ - σ'| + |σ' - σ₀.1| := abs_add_le _ _
          _ < r₀ / 2 + r σ₀.1 σ₀.2 := by linarith
          _ = r σ₀.1 σ₀.2 + r₀ / 2 := add_comm _ _
      have h2 : |τ - τ₀| ≤ r₀ / 2 :=
        abs_sub_le_iff.2 ⟨by linarith [hτ_box.2], by linarith [hτ_box.1]⟩
      have hdecomp : ((σ : ℂ) + (τ : ℂ) * Complex.I) - ((σ₀.1 : ℂ) + (τ₀ : ℂ) * Complex.I) =
          ((σ - σ₀.1 : ℝ) : ℂ) + ((τ - τ₀ : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, hdecomp]
      calc
        ‖((σ - σ₀.1 : ℝ) : ℂ) + ((τ - τ₀ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((σ - σ₀.1 : ℝ) : ℂ)‖ + ‖((τ - τ₀ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ - σ₀.1| + |τ - τ₀| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ < (r σ₀.1 σ₀.2 + r₀ / 2) + r₀ / 2 := by linarith
        _ = r σ₀.1 σ₀.2 + r₀ := by ring
        _ ≤ 2 * r σ₀.1 σ₀.2 := by linarith
    exact hr_ball σ₀.1 σ₀.2 hdist
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hderiv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      K_box :=
    (hH.deriv hU).continuousOn.comp hφ_cont.continuousOn fun p hp ↦ hK_box_sub p hp
  obtain ⟨B, hB⟩ := hK_box_compact.bddAbove_image hderiv_cont.norm
  let δ : ℝ := r₀ / 4
  have hδ : 0 < δ := by positivity
  have h_box_mem : ∀ σ ∈ Icc (α τ₀ - r₀ / 2) (β τ₀ + r₀ / 2),
      ∀ τ ∈ Metric.ball τ₀ δ, (σ, τ) ∈ K_box := fun σ hσ τ hτ ↦ by
    have hτd : |τ - τ₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.1 hτ
    have hτr : |τ - τ₀| ≤ r₀ / 2 := hτd.le.trans (by dsimp [δ]; linarith)
    exact ⟨hσ, ⟨by linarith [abs_sub_le_iff.1 hτr], by linarith [abs_sub_le_iff.1 hτr]⟩⟩
  have hterm1 : HasDerivAt
      (fun τ : ℝ ↦ ∫ σ in (α τ₀)..(β τ₀), H ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (Complex.I * (H ((β τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I) -
        H ((α τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I))) τ₀ := by
    have h_diff_τ : ∀ σ ∈ Icc (α τ₀) (β τ₀), ∀ τ ∈ Metric.ball τ₀ δ,
        HasDerivAt (fun t : ℝ ↦ H ((σ : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * deriv H ((σ : ℂ) + (τ : ℂ) * Complex.I)) τ := fun σ hσ τ hτ ↦ by
      have hσ_box : σ ∈ Icc (α τ₀ - r₀ / 2) (β τ₀ + r₀ / 2) :=
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hmem : (σ : ℂ) + (τ : ℂ) * Complex.I ∈ U :=
        hK_box_sub (σ, τ) (h_box_mem σ hσ_box τ hτ)
      have hH_at : HasDerivAt H (deriv H ((σ : ℂ) + (τ : ℂ) * Complex.I))
          ((σ : ℂ) + (τ : ℂ) * Complex.I) := (hH.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) Complex.I τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (σ : ℂ)
      have hcomp := hH_at.comp τ hlin
      simpa only [Function.comp_def, mul_comm] using hcomp
    have h_meas : ∀ᶠ (τ : ℝ) in 𝓝 τ₀, AEStronglyMeasurable
        (fun σ : ℝ ↦ H ((σ : ℂ) + (τ : ℂ) * Complex.I))
        (volume.restrict (Ioc (α τ₀) (β τ₀))) := by
      filter_upwards [Metric.ball_mem_nhds τ₀ hδ] with τ hτ
      have hcont_σ : ContinuousOn (fun σ : ℝ ↦ H ((σ : ℂ) + (τ : ℂ) * Complex.I))
          (Ioc (α τ₀) (β τ₀)) := fun σ hσ ↦ by
        have hσ_box : σ ∈ Icc (α τ₀ - r₀ / 2) (β τ₀ + r₀ / 2) :=
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hmem := hK_box_sub (σ, τ) (h_box_mem σ hσ_box τ hτ)
        have hline : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (τ : ℂ) * Complex.I) σ :=
          Complex.continuous_ofReal.continuousAt.add continuousAt_const
        exact (ContinuousAt.comp (g := H) (f := fun x : ℝ ↦ (x : ℂ) + (τ : ℂ) * Complex.I)
          (hH.differentiableAt (hU.mem_nhds hmem)).continuousAt hline).continuousWithinAt
      exact hcont_σ.aestronglyMeasurable measurableSet_Ioc
    have h_int0 : Integrable (fun σ : ℝ ↦ H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
        (volume.restrict (Ioc (α τ₀) (β τ₀))) := by
      have hcont0 : ContinuousOn (fun σ : ℝ ↦ H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
          (Icc (α τ₀) (β τ₀)) := fun σ hσ ↦ by
        have hmem := hseg σ hσ
        have hline : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (τ₀ : ℂ) * Complex.I) σ :=
          Complex.continuous_ofReal.continuousAt.add continuousAt_const
        exact (ContinuousAt.comp (g := H) (f := fun x : ℝ ↦ (x : ℂ) + (τ₀ : ℂ) * Complex.I)
          (hH.differentiableAt (hU.mem_nhds hmem)).continuousAt hline).continuousWithinAt
      exact (hcont0.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h_meas' : AEStronglyMeasurable
        (fun σ : ℝ ↦ Complex.I * deriv H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
        (volume.restrict (Ioc (α τ₀) (β τ₀))) := by
      have hcont' : ContinuousOn (fun σ : ℝ ↦ Complex.I * deriv H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
          (Icc (α τ₀) (β τ₀)) := fun σ hσ ↦ by
        have hmem := hseg σ hσ
        have hline : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (τ₀ : ℂ) * Complex.I) σ :=
          Complex.continuous_ofReal.continuousAt.add continuousAt_const
        have hd_at : ContinuousAt (fun σ : ℝ ↦ deriv H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I)) σ :=
          ContinuousAt.comp (g := deriv H) (f := fun x : ℝ ↦ (x : ℂ) + (τ₀ : ℂ) * Complex.I)
            ((hH.deriv hU).differentiableAt (hU.mem_nhds hmem)).continuousAt hline
        exact (ContinuousAt.mul continuousAt_const hd_at).continuousWithinAt
      exact (hcont'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ᵐ (σ : ℝ) ∂(volume.restrict (Ioc (α τ₀) (β τ₀))),
        ∀ (τ : ℝ), τ ∈ Metric.ball τ₀ δ →
          ‖Complex.I * deriv H ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ max B 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ τ hτ
      have hσ_box : σ ∈ Icc (α τ₀ - r₀ / 2) (β τ₀ + r₀ / 2) :=
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hle : ‖deriv H ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ B :=
        hB ⟨(σ, τ), h_box_mem σ hσ_box τ hτ, rfl⟩
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hle.trans (le_max_left _ _)
    have h_diff_ae : ∀ᵐ (σ : ℝ) ∂(volume.restrict (Ioc (α τ₀) (β τ₀))),
        ∀ (τ : ℝ), τ ∈ Metric.ball τ₀ δ →
          HasDerivAt (fun t : ℝ ↦ H ((σ : ℂ) + (t : ℂ) * Complex.I))
            (Complex.I * deriv H ((σ : ℂ) + (τ : ℂ) * Complex.I)) τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ τ hτ
      exact h_diff_τ σ ⟨hσ.1.le, hσ.2⟩ τ hτ
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds τ₀ hδ) h_meas h_int0 h_meas' h_bound (integrable_const (max B 0))
      h_diff_ae).2
    have hcongr_int : (fun τ : ℝ ↦ ∫ σ in (α τ₀)..(β τ₀), H ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
        fun τ : ℝ ↦ ∫ σ in Ioc (α τ₀) (β τ₀), H ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
      ext τ; exact intervalIntegral.integral_of_le hαβ
    rw [hcongr_int]
    refine hpar.congr_deriv ?_
    rw [← intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := α τ₀) (b := β τ₀)
      (f := fun σ : ℝ ↦ H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
      (f' := fun σ : ℝ ↦ deriv H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
      (fun σ hσ ↦ by
        rw [uIcc_of_le hαβ] at hσ
        have hmem := hseg σ hσ
        have hHat := (hH.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (τ₀ : ℂ) * Complex.I) 1 σ := by
          simpa using (Complex.ofRealCLM.hasDerivAt).add_const ((τ₀ : ℂ) * Complex.I)
        simpa only [Function.comp_def, one_smul] using hHat.scomp σ hlin)
      (by
        have hcont' : ContinuousOn (fun σ : ℝ ↦ deriv H ((σ : ℂ) + (τ₀ : ℂ) * Complex.I))
            (Icc (α τ₀) (β τ₀)) := fun σ hσ ↦ by
          have hmem := hseg σ hσ
          have hline : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (τ₀ : ℂ) * Complex.I) σ :=
            Complex.continuous_ofReal.continuousAt.add continuousAt_const
          exact (ContinuousAt.comp (g := deriv H) (f := fun x : ℝ ↦ (x : ℂ) + (τ₀ : ℂ) * Complex.I)
            ((hH.deriv hU).differentiableAt (hU.mem_nhds hmem)).continuousAt
            hline).continuousWithinAt
        exact (hcont'.mono (by rw [uIcc_of_le hαβ])).intervalIntegrable)
  have hG_nhds_right : ∀ᶠ p : ℝ × ℝ in 𝓝 (β τ₀, τ₀),
      ContinuousAt (fun z : ℝ × ℝ ↦ H ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) p := by
    have hmem : (β τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I ∈ U := hseg (β τ₀) ⟨hαβ, le_rfl⟩
    have hopen_pre : IsOpen {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ U} :=
      hU.preimage hφ_cont
    filter_upwards [hopen_pre.mem_nhds hmem] with p hp
    exact ContinuousAt.comp (g := H) (f := fun z : ℝ × ℝ ↦ (z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
      (hH.differentiableAt (hU.mem_nhds hp)).continuousAt hφ_cont.continuousAt
  have hG_nhds_left : ∀ᶠ p : ℝ × ℝ in 𝓝 (α τ₀, τ₀),
      ContinuousAt (fun z : ℝ × ℝ ↦ H ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) p := by
    have hmem : (α τ₀ : ℂ) + (τ₀ : ℂ) * Complex.I ∈ U := hseg (α τ₀) ⟨le_rfl, hαβ⟩
    have hopen_pre : IsOpen {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ U} :=
      hU.preimage hφ_cont
    filter_upwards [hopen_pre.mem_nhds hmem] with p hp
    exact ContinuousAt.comp (g := H) (f := fun z : ℝ × ℝ ↦ (z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
      (hH.differentiableAt (hU.mem_nhds hp)).continuousAt hφ_cont.continuousAt
  have hterm2 := hasDerivAt_intervalIntegral_right_endpoint hβ hG_nhds_right
  have hterm3 := hasDerivAt_intervalIntegral_right_endpoint hα hG_nhds_left
  have hsum := (hterm1.add hterm2).sub hterm3
  have hev_eq : (fun τ : ℝ ↦ ∫ σ in (α τ)..(β τ), H ((σ : ℂ) + (τ : ℂ) * Complex.I)) =ᶠ[𝓝 τ₀]
      fun τ : ℝ ↦
        (∫ σ in (α τ₀)..(β τ₀), H ((σ : ℂ) + (τ : ℂ) * Complex.I)) +
          (∫ σ in (β τ₀)..(β τ), H ((σ : ℂ) + (τ : ℂ) * Complex.I)) -
          (∫ σ in (α τ₀)..(α τ), H ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have ht1 : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| < r₀ / 2 :=
      Metric.tendsto_nhds.1 tendsto_id (r₀ / 2) (half_pos hr₀_pos)
    have ht2 : ∀ᶠ τ in 𝓝 τ₀, |β τ - β τ₀| < r₀ / 2 :=
      Metric.tendsto_nhds.1 hβ.continuousAt.tendsto (r₀ / 2) (half_pos hr₀_pos)
    have ht3 : ∀ᶠ τ in 𝓝 τ₀, |α τ - α τ₀| < r₀ / 2 :=
      Metric.tendsto_nhds.1 hα.continuousAt.tendsto (r₀ / 2) (half_pos hr₀_pos)
    filter_upwards [ht1, ht2, ht3] with τ hτd hβd hαd
    have hτ_mem : τ ∈ Icc (τ₀ - r₀ / 2) (τ₀ + r₀ / 2) :=
      ⟨by linarith [abs_sub_le_iff.1 hτd.le], by linarith [abs_sub_le_iff.1 hτd.le]⟩
    have hcont_σ : ContinuousOn (fun σ : ℝ ↦ H ((σ : ℂ) + (τ : ℂ) * Complex.I))
        (Icc (α τ₀ - r₀ / 2) (β τ₀ + r₀ / 2)) := fun σ hσ ↦ by
      have hmem := hK_box_sub (σ, τ) ⟨hσ, hτ_mem⟩
      have hline : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (τ : ℂ) * Complex.I) σ :=
        Complex.continuous_ofReal.continuousAt.add continuousAt_const
      exact (ContinuousAt.comp (g := H) (f := fun x : ℝ ↦ (x : ℂ) + (τ : ℂ) * Complex.I)
        (hH.differentiableAt (hU.mem_nhds hmem)).continuousAt hline).continuousWithinAt
    have hI1 : IntervalIntegrable
        (fun σ ↦ H ((σ : ℂ) + (τ : ℂ) * Complex.I)) volume (α τ) (α τ₀) := by
      refine (hcont_σ.mono fun σ hσ ↦ ?_).intervalIntegrable
      have hlo : α τ₀ - r₀ / 2 ≤ α τ := by linarith [abs_sub_le_iff.1 hαd.le]
      have hhi : α τ ≤ β τ₀ + r₀ / 2 := by linarith [abs_sub_le_iff.1 hαd.le]
      rcases le_total (α τ) (α τ₀) with hle | hle
      · rw [uIcc_of_le hle] at hσ; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      · rw [uIcc_of_ge hle] at hσ; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hI2 : IntervalIntegrable
        (fun σ ↦ H ((σ : ℂ) + (τ : ℂ) * Complex.I)) volume (α τ₀) (β τ₀) :=
      (hcont_σ.mono fun σ hσ ↦ by
        rw [uIcc_of_le hαβ] at hσ
        exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).intervalIntegrable
    have hI3 : IntervalIntegrable
        (fun σ ↦ H ((σ : ℂ) + (τ : ℂ) * Complex.I)) volume (β τ₀) (β τ) := by
      refine (hcont_σ.mono fun σ hσ ↦ ?_).intervalIntegrable
      have hlo : α τ₀ - r₀ / 2 ≤ β τ := by linarith [abs_sub_le_iff.1 hβd.le]
      have hhi : β τ ≤ β τ₀ + r₀ / 2 := by linarith [abs_sub_le_iff.1 hβd.le]
      rcases le_total (β τ₀) (β τ) with hle | hle
      · rw [uIcc_of_le hle] at hσ; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      · rw [uIcc_of_ge hle] at hσ; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
    rw [intervalIntegral.integral_symm (α τ₀) (α τ)] at hadd1
    rw [← hadd2, ← hadd1]
    ring
  refine (hsum.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  ring

/-- General trapezoid Cauchy theorem on `{σ + i τ : τ ∈ [a, b], α τ ≤ σ ≤ β τ}` proved via
1D Leibniz differentiation and FTC. -/
theorem ghostTrapezoid_eq_zero {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H U) {α β α' β' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hα : ∀ τ ∈ Icc a b, HasDerivAt α (α' τ) τ)
    (hβ : ∀ τ ∈ Icc a b, HasDerivAt β (β' τ) τ)
    (hαβ : ∀ τ ∈ Icc a b, α τ ≤ β τ)
    (hα' : ContinuousOn α' (Icc a b)) (hβ' : ContinuousOn β' (Icc a b))
    (hstrip : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → α ζ.im ≤ ζ.re → ζ.re ≤ β ζ.im → ζ ∈ U) :
    (∫ σ in (α a)..(β a), H ((σ : ℂ) + (a : ℂ) * Complex.I)) -
      (∫ σ in (α b)..(β b), H ((σ : ℂ) + (b : ℂ) * Complex.I)) +
      (∫ τ in a..b, ((β' τ : ℂ) + Complex.I) * H ((β τ : ℂ) + (τ : ℂ) * Complex.I)) -
      (∫ τ in a..b, ((α' τ : ℂ) + Complex.I) * H ((α τ : ℂ) + (τ : ℂ) * Complex.I)) = 0 := by
  let Φ : ℝ → ℂ := fun τ ↦ ∫ σ in (α τ)..(β τ), H ((σ : ℂ) + (τ : ℂ) * Complex.I)
  have hΦ_deriv : ∀ τ ∈ uIcc a b,
      HasDerivAt Φ
        (((β' τ : ℂ) + Complex.I) * H ((β τ : ℂ) + (τ : ℂ) * Complex.I) -
          ((α' τ : ℂ) + Complex.I) * H ((α τ : ℂ) + (τ : ℂ) * Complex.I)) τ := fun τ hτ ↦ by
    rw [uIcc_of_le hab] at hτ
    refine ghostTrapezoid_hasDerivAt hU hH (hα τ hτ) (hβ τ hτ) (hαβ τ hτ) fun σ hσ ↦ ?_
    apply hstrip ((σ : ℂ) + (τ : ℂ) * Complex.I)
    · simpa using hτ.1
    · simpa using hτ.2
    · simpa using hσ.1
    · simpa using hσ.2
  have hcontR : ContinuousOn
      (fun τ ↦ ((β' τ : ℂ) + Complex.I) * H ((β τ : ℂ) + (τ : ℂ) * Complex.I)) (Icc a b) :=
    fun τ hτ ↦ by
      have hmemR : (β τ : ℂ) + (τ : ℂ) * Complex.I ∈ U := hstrip _
        (by simp [hτ.1]) (by simp [hτ.2]) (by simp [hαβ τ hτ]) (by simp)
      have hβ_cont : ContinuousWithinAt (fun t : ℝ ↦ (β t : ℂ) + (t : ℂ) * Complex.I)
          (Icc a b) τ :=
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (hβ τ hτ).continuousAt.continuousWithinAt).add
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            continuousWithinAt_id).mul continuousWithinAt_const)
      have hHR : ContinuousWithinAt
          (fun t : ℝ ↦ H ((β t : ℂ) + (t : ℂ) * Complex.I)) (Icc a b) τ :=
        ContinuousAt.comp_continuousWithinAt
          (f := fun t : ℝ ↦ (β t : ℂ) + (t : ℂ) * Complex.I)
          (hH.differentiableAt (hU.mem_nhds hmemR)).continuousAt hβ_cont
      have hβ'c : ContinuousWithinAt (fun t : ℝ ↦ (β' t : ℂ) + Complex.I) (Icc a b) τ :=
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hβ' τ hτ)).add
          continuousWithinAt_const
      exact hβ'c.mul hHR
  have hcontL : ContinuousOn
      (fun τ ↦ ((α' τ : ℂ) + Complex.I) * H ((α τ : ℂ) + (τ : ℂ) * Complex.I)) (Icc a b) :=
    fun τ hτ ↦ by
      have hmemL : (α τ : ℂ) + (τ : ℂ) * Complex.I ∈ U := hstrip _
        (by simp [hτ.1]) (by simp [hτ.2]) (by simp) (by simp [hαβ τ hτ])
      have hα_cont : ContinuousWithinAt (fun t : ℝ ↦ (α t : ℂ) + (t : ℂ) * Complex.I)
          (Icc a b) τ :=
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (hα τ hτ).continuousAt.continuousWithinAt).add
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            continuousWithinAt_id).mul continuousWithinAt_const)
      have hHL : ContinuousWithinAt
          (fun t : ℝ ↦ H ((α t : ℂ) + (t : ℂ) * Complex.I)) (Icc a b) τ :=
        ContinuousAt.comp_continuousWithinAt
          (f := fun t : ℝ ↦ (α t : ℂ) + (t : ℂ) * Complex.I)
          (hH.differentiableAt (hU.mem_nhds hmemL)).continuousAt hα_cont
      have hα'c : ContinuousWithinAt (fun t : ℝ ↦ (α' t : ℂ) + Complex.I) (Icc a b) τ :=
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hα' τ hτ)).add
          continuousWithinAt_const
      exact hα'c.mul hHL
  have hintR : IntervalIntegrable
      (fun τ ↦ ((β' τ : ℂ) + Complex.I) * H ((β τ : ℂ) + (τ : ℂ) * Complex.I)) volume a b :=
    (hcontR.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hintL : IntervalIntegrable
      (fun τ ↦ ((α' τ : ℂ) + Complex.I) * H ((α τ : ℂ) + (τ : ℂ) * Complex.I)) volume a b :=
    (hcontL.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hintR.sub hintL)
  rw [intervalIntegral.integral_sub hintR hintL] at hftc
  have hΦ_a : Φ a = ∫ σ in (α a)..(β a), H ((σ : ℂ) + (a : ℂ) * Complex.I) := rfl
  have hΦ_b : Φ b = ∫ σ in (α b)..(β b), H ((σ : ℂ) + (b : ℂ) * Complex.I) := rfl
  rw [← hΦ_a, ← hΦ_b]
  linear_combination hftc

/-- Finite-strip Cauchy theorem between heights `a ≤ b` (`0 < a`) proved via 1D Leibniz
differentiation and FTC. -/
theorem ghostFiniteStrip_eq_zero {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H U) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hstrip : ∀ ζ : ℂ, a ≤ ζ.im → ζ.im ≤ b → |ζ.re| ≤ Real.pi / (2 * ζ.im) → ζ ∈ U) :
    (∫ σ in (-Real.pi / (2 * a))..(Real.pi / (2 * a)), H (ghostBottomPoint a σ)) -
      (∫ σ in (-Real.pi / (2 * b))..(Real.pi / (2 * b)), H (ghostBottomPoint b σ)) +
      (∫ τ in a..b, ghostRightDeriv τ * H (ghostRightCurve τ)) -
      (∫ τ in a..b, ghostLeftDeriv τ * H (ghostLeftCurve τ)) = 0 := by
  let β : ℝ → ℝ := fun τ ↦ Real.pi / (2 * τ)
  let β' : ℝ → ℝ := fun τ ↦ -Real.pi / (2 * τ ^ 2)
  have hβ : ∀ τ ∈ Icc a b, HasDerivAt β (β' τ) τ := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := (ha.trans_le hτ.1).ne'
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hdiv := (hasDerivAt_const τ Real.pi).div hmul (mul_ne_zero two_ne_zero hτ0)
    convert hdiv using 1
    dsimp [β']; field_simp [hτ0]; ring
  have hα : ∀ τ ∈ Icc a b, HasDerivAt (fun t ↦ -β t) (-β' τ) τ := fun τ hτ ↦ (hβ τ hτ).neg
  have hβ'c : ContinuousOn β' (Icc a b) := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := (ha.trans_le hτ.1).ne'
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ0))).continuousWithinAt
  have htrap := ghostTrapezoid_eq_zero hU hH hab hα hβ
    (fun τ hτ ↦ by
      have hpos : 0 ≤ β τ := div_nonneg Real.pi_pos.le (by linarith [ha.trans_le hτ.1])
      linarith)
    hβ'c.neg hβ'c
    (fun ζ h1 h2 h3 h4 ↦ hstrip ζ h1 h2 (abs_le.2 ⟨h3, h4⟩))
  simpa only [β, β', neg_div, neg_neg, ghostBottomPoint, ghostRightCurve, ghostRightDeriv,
    ghostLeftCurve, ghostLeftDeriv] using htrap

/-- Contour invariance of `ghostContourIntegralCCW`: if `H` is holomorphic on a neighborhood of the
bounded hyperbolic-strip block between `M₁` and `M₂` (`0 < M₁ ≤ M₂`) and integrable along the
hyperbolic branches from `M₁`, then `ghostContourIntegralCCW M₁ H = ghostContourIntegralCCW M₂ H`.
-/
theorem ghostContourIntegralCCW_eq_of_differentiableOn {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H U) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂)
    (hstrip : ∀ ζ : ℂ, M₁ ≤ ζ.im → ζ.im ≤ M₂ → |ζ.re| ≤ Real.pi / (2 * ζ.im) → ζ ∈ U)
    (hintR : IntegrableOn (fun τ ↦ ghostRightDeriv τ * H (ghostRightCurve τ)) (Ioi M₁))
    (hintL : IntegrableOn (fun τ ↦ ghostLeftDeriv τ * H (ghostLeftCurve τ)) (Ioi M₁)) :
    ghostContourIntegralCCW M₁ H = ghostContourIntegralCCW M₂ H := by
  unfold ghostContourIntegralCCW ghostRawContourCCW
  congr 1
  have h0 := ghostFiniteStrip_eq_zero hU hH hM₁ hM₁₂ hstrip
  have hsplitR : ∫ τ in Ioi M₁, ghostRightDeriv τ * H (ghostRightCurve τ) =
      (∫ τ in M₁..M₂, ghostRightDeriv τ * H (ghostRightCurve τ)) +
        ∫ τ in Ioi M₂, ghostRightDeriv τ * H (ghostRightCurve τ) := by
    rw [intervalIntegral.integral_of_le hM₁₂, ← setIntegral_union
      (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hintR.mono_set Ioc_subset_Ioi_self) (hintR.mono_set (Ioi_subset_Ioi hM₁₂)),
      Set.Ioc_union_Ioi_eq_Ioi hM₁₂]
  have hsplitL : ∫ τ in Ioi M₁, ghostLeftDeriv τ * H (ghostLeftCurve τ) =
      (∫ τ in M₁..M₂, ghostLeftDeriv τ * H (ghostLeftCurve τ)) +
        ∫ τ in Ioi M₂, ghostLeftDeriv τ * H (ghostLeftCurve τ) := by
    rw [intervalIntegral.integral_of_le hM₁₂, ← setIntegral_union
      (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hintL.mono_set Ioc_subset_Ioi_self) (hintL.mono_set (Ioi_subset_Ioi hM₁₂)),
      Set.Ioc_union_Ioi_eq_Ioi hM₁₂]
  rw [hsplitR, hsplitL]
  linear_combination h0

end Papers.arxiv_2604_04162

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Radius of Last Sign Change and Trigonometric Polynomials on the Circle

This module formalizes the foundational metric-space notion of eventual nonnegativity and radius
of last sign change, together with trigonometric polynomials on the unit additive circle
`AddCircle (1 : ℝ)`, following Section 1 of Tolibjon Ismoilov, *Sharp sign uncertainty for
trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».IsEventuallyNonnegWith`,
  `Papers.«arxiv-2606.02299».IsEventuallyNonneg`: eventual nonnegativity outside a ball around a
  distinguished basepoint.
* `Papers.«arxiv-2606.02299».lastSignChangeRadiusWith`,
  `Papers.«arxiv-2606.02299».lastSignChangeRadius`: the infimum radius outside which a real-valued
  function is nonnegative.
* `Papers.«arxiv-2606.02299».norm_le_half`,
  `Papers.«arxiv-2606.02299».norm_coe_eq_abs_of_abs_le_half`,
  `Papers.«arxiv-2606.02299».coe_norm_eq_or_eq_neg`, `Papers.«arxiv-2606.02299».norm_eq_half_iff`:
  norm characterizations on `AddCircle (1 : ℝ)`.
* `Papers.«arxiv-2606.02299».isEventuallyNonneg_addCircle`,
  `Papers.«arxiv-2606.02299».lastSignChangeRadius_addCircle_le_half`: boundedness of the radius of
  last sign change on `AddCircle (1 : ℝ)`.
* `Papers.«arxiv-2606.02299».homeomorphCircleOne`,
  `Papers.«arxiv-2606.02299».coe_toCircle_eq_fourier_one`,
  `Papers.«arxiv-2606.02299».coe_toCircle_coe_eq_exp`,
  `Papers.«arxiv-2606.02299».fourier_one_coe`: homeomorphism and character identities between
  `AddCircle (1 : ℝ)` and `Circle`.
* `Papers.«arxiv-2606.02299».IsRealTrigPoly`: real-valued trigonometric polynomials of degree at
  most `N` on `AddCircle (1 : ℝ)`, Fourier-coefficient recovery, polynomial lifting to `ℂ[X]` of
  degree at most `2 * N`, and the `2 * N` zero bound.

## Source correspondence

* Equation `\eqref{eq:definition-of-r-of-f}` (Section 1.1 of `arXiv:2606.02299v1`):
  `IsEventuallyNonnegWith`, `lastSignChangeRadiusWith`, `IsEventuallyNonneg`,
  `lastSignChangeRadius`.
* Trigonometric polynomials `\sum_{n=-N}^N \widehat{f}(n) e^{2\pi i n x}` and Zygmund zero bound
  (Section 1.2 and Section 4.4 of `arXiv:2606.02299v1`): `IsRealTrigPoly`,
  `IsRealTrigPoly.exists_polynomial_lift`, `IsRealTrigPoly.encard_zeroSet_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02299

open Set MeasureTheory
open scoped ENNReal Pointwise Polynomial

/-! ### Radius of last sign change -/

section WithKernel

variable {X : Type*}

/-- A function `f : X → ℝ` is eventually nonnegative with respect to a kernel `d : X → X → ℝ`
and basepoint `x₀ : X` if `0 ≤ f x` whenever `d x₀ x ≥ r` for some positive radius `r > 0`. -/
def IsEventuallyNonnegWith (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) : Prop :=
  ∃ r > 0, ∀ x : X, r ≤ d x₀ x → 0 ≤ f x

theorem isEventuallyNonnegWith_def (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) :
    IsEventuallyNonnegWith d x₀ f = (∃ r > 0, ∀ x : X, r ≤ d x₀ x → 0 ≤ f x) := rfl

@[simp, grind =]
theorem isEventuallyNonnegWith_iff {d : X → X → ℝ} {x₀ : X} {f : X → ℝ} :
    IsEventuallyNonnegWith d x₀ f ↔ ∃ r > 0, ∀ x : X, r ≤ d x₀ x → 0 ≤ f x := Iff.rfl

/-- The radius of last sign change of `f : X → ℝ` with respect to `d : X → X → ℝ` and basepoint
`x₀ : X`, defined as the infimum of all `r > 0` such that `0 ≤ f x` whenever `r ≤ d x₀ x`. -/
noncomputable def lastSignChangeRadiusWith (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ d x₀ x → 0 ≤ f x}

theorem lastSignChangeRadiusWith_def (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) :
    lastSignChangeRadiusWith d x₀ f = sInf {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ d x₀ x → 0 ≤ f x} := rfl

/-- The set of admissible positive sign-change radii for `(d, x₀, f)` is bounded below by `0`. -/
theorem bddBelow_lastSignChangeSet (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) :
    BddBelow {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ d x₀ x → 0 ≤ f x} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- Eventual nonnegativity is equivalent to nonemptiness of the admissible radius set. -/
theorem nonempty_lastSignChangeSet_of_isEventuallyNonnegWith {d : X → X → ℝ} {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonnegWith d x₀ f) :
    {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ d x₀ x → 0 ≤ f x}.Nonempty := by
  rcases hf with ⟨r, hr, hrf⟩
  exact ⟨r, hr, hrf⟩

/-- The radius of last sign change with respect to any kernel is nonnegative. -/
theorem lastSignChangeRadiusWith_nonneg (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) :
    0 ≤ lastSignChangeRadiusWith d x₀ f :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Any positive radius `r` outside which `f` is nonnegative bounds `lastSignChangeRadiusWith`
from above. -/
theorem lastSignChangeRadiusWith_le_of_pos {d : X → X → ℝ} {x₀ : X} {f : X → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ x : X, r ≤ d x₀ x → 0 ≤ f x) :
    lastSignChangeRadiusWith d x₀ f ≤ r :=
  csInf_le (bddBelow_lastSignChangeSet d x₀ f) ⟨hr, hf⟩

/-- Any nonnegative radius `r` strictly outside which `f` is nonnegative bounds
`lastSignChangeRadiusWith` from above. -/
theorem lastSignChangeRadiusWith_le_of_lt {d : X → X → ℝ} {x₀ : X} {f : X → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x : X, r < d x₀ x → 0 ≤ f x) :
    lastSignChangeRadiusWith d x₀ f ≤ r := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hle : lastSignChangeRadiusWith d x₀ f ≤ r + ε / 2 :=
    lastSignChangeRadiusWith_le_of_pos (by linarith) fun x hx ↦ hf x (by linarith)
  linarith

/-- If `d x₀ x ≤ R` for all `x` with `0 ≤ R`, then every function is eventually nonnegative and
its radius of last sign change is at most `R`. -/
theorem isEventuallyNonnegWith_of_bounded {d : X → X → ℝ} {x₀ : X} {R : ℝ}
    (hR : 0 ≤ R) (hd : ∀ x : X, d x₀ x ≤ R) (f : X → ℝ) :
    IsEventuallyNonnegWith d x₀ f :=
  ⟨R + 1, by linarith, fun x hx ↦ absurd (hx.trans (hd x)) (by linarith)⟩

/-- If `d x₀ x ≤ R` for all `x` with `0 ≤ R`, then `lastSignChangeRadiusWith d x₀ f ≤ R`. -/
theorem lastSignChangeRadiusWith_le_of_bounded {d : X → X → ℝ} {x₀ : X} {R : ℝ}
    (hR : 0 ≤ R) (hd : ∀ x : X, d x₀ x ≤ R) (f : X → ℝ) :
    lastSignChangeRadiusWith d x₀ f ≤ R :=
  lastSignChangeRadiusWith_le_of_lt hR fun x hx ↦ absurd (hd x) (not_le.mpr hx)

/-- If `d x₀ x < R` for all `x` with `0 < R`, then every function is eventually nonnegative. -/
theorem isEventuallyNonnegWith_of_forall_lt {d : X → X → ℝ} {x₀ : X} {R : ℝ}
    (hR : 0 < R) (hd : ∀ x : X, d x₀ x < R) (f : X → ℝ) :
    IsEventuallyNonnegWith d x₀ f :=
  ⟨R, hR, fun x hx ↦ absurd (hd x) (not_lt.mpr hx)⟩

/-- Everywhere nonnegative functions are eventually nonnegative. -/
theorem isEventuallyNonnegWith_of_nonneg {d : X → X → ℝ} {x₀ : X} {f : X → ℝ}
    (hf : ∀ x : X, 0 ≤ f x) :
    IsEventuallyNonnegWith d x₀ f :=
  ⟨1, zero_lt_one, fun x _ ↦ hf x⟩

/-- Everywhere nonnegative functions have radius of last sign change equal to `0`. -/
theorem lastSignChangeRadiusWith_eq_zero_of_nonneg {d : X → X → ℝ} {x₀ : X} {f : X → ℝ}
    (hf : ∀ x : X, 0 ≤ f x) :
    lastSignChangeRadiusWith d x₀ f = 0 :=
  le_antisymm (lastSignChangeRadiusWith_le_of_lt le_rfl fun x _ ↦ hf x)
    (lastSignChangeRadiusWith_nonneg d x₀ f)

/-- An eventually nonnegative function is nonnegative strictly outside its radius of last sign
change. -/
theorem nonneg_of_lastSignChangeRadiusWith_lt {d : X → X → ℝ} {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonnegWith d x₀ f) {x : X}
    (h : lastSignChangeRadiusWith d x₀ f < d x₀ x) :
    0 ≤ f x := by
  obtain ⟨r, ⟨_, hrf⟩, hrx⟩ :=
    exists_lt_of_csInf_lt (nonempty_lastSignChangeSet_of_isEventuallyNonnegWith hf) h
  exact hrf x hrx.le

/-- Any point where an eventually nonnegative function is strictly negative lies at distance at
most `lastSignChangeRadiusWith d x₀ f` from `x₀`. -/
theorem le_lastSignChangeRadiusWith_of_neg {d : X → X → ℝ} {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonnegWith d x₀ f) {x : X} (hfx : f x < 0) :
    d x₀ x ≤ lastSignChangeRadiusWith d x₀ f := by
  by_contra hlt
  exact (not_le.mpr hfx) (nonneg_of_lastSignChangeRadiusWith_lt hf (not_le.mp hlt))

/-- If an eventually nonnegative function satisfies `f x < 0` at a point with `r₀ ≤ d x₀ x`, then
`r₀ ≤ lastSignChangeRadiusWith d x₀ f`. -/
theorem le_lastSignChangeRadiusWith_of_ge_of_neg {d : X → X → ℝ} {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonnegWith d x₀ f) {r₀ : ℝ} {x : X}
    (hx : r₀ ≤ d x₀ x) (hfx : f x < 0) :
    r₀ ≤ lastSignChangeRadiusWith d x₀ f :=
  hx.trans (le_lastSignChangeRadiusWith_of_neg hf hfx)

/-- Pointwise larger functions preserve eventual nonnegativity. -/
theorem IsEventuallyNonnegWith.mono {d : X → X → ℝ} {x₀ : X} {f g : X → ℝ}
    (hf : IsEventuallyNonnegWith d x₀ f) (hfg : ∀ x : X, f x ≤ g x) :
    IsEventuallyNonnegWith d x₀ g := by
  rcases hf with ⟨r, hr, hrf⟩
  exact ⟨r, hr, fun x hx ↦ (hrf x hx).trans (hfg x)⟩

/-- Pointwise dominance reverses the order on `lastSignChangeRadiusWith` for eventually nonnegative
functions. -/
theorem lastSignChangeRadiusWith_anti {d : X → X → ℝ} {x₀ : X} {f g : X → ℝ}
    (hf : IsEventuallyNonnegWith d x₀ f) (hfg : ∀ x : X, f x ≤ g x) :
    lastSignChangeRadiusWith d x₀ g ≤ lastSignChangeRadiusWith d x₀ f :=
  csInf_le_csInf (bddBelow_lastSignChangeSet d x₀ g)
    (nonempty_lastSignChangeSet_of_isEventuallyNonnegWith hf)
    fun _ hr ↦ ⟨hr.1, fun x hx ↦ (hr.2 x hx).trans (hfg x)⟩

/-- Eventual nonnegativity is invariant under multiplication by a positive scalar. -/
theorem isEventuallyNonnegWith_const_mul_pos_iff {d : X → X → ℝ} {x₀ : X} {f : X → ℝ} {c : ℝ}
    (hc : 0 < c) :
    IsEventuallyNonnegWith d x₀ (fun x ↦ c * f x) ↔ IsEventuallyNonnegWith d x₀ f := by
  simp only [isEventuallyNonnegWith_iff]
  exact ⟨fun ⟨r, hr, hrf⟩ ↦ ⟨r, hr, fun x hx ↦ nonneg_of_mul_nonneg_right (hrf x hx) hc⟩,
    fun ⟨r, hr, hrf⟩ ↦ ⟨r, hr, fun x hx ↦ mul_nonneg hc.le (hrf x hx)⟩⟩

/-- Scaling a function by a positive constant leaves `lastSignChangeRadiusWith` unchanged. -/
theorem lastSignChangeRadiusWith_const_mul_of_pos (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) {c : ℝ}
    (hc : 0 < c) :
    lastSignChangeRadiusWith d x₀ (fun x ↦ c * f x) = lastSignChangeRadiusWith d x₀ f := by
  rw [lastSignChangeRadiusWith_def, lastSignChangeRadiusWith_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h x hx ↦ nonneg_of_mul_nonneg_right (h x hx) hc,
    fun h x hx ↦ mul_nonneg hc.le (h x hx)⟩

/-- Eventual nonnegativity is invariant under positive scaling of the distance kernel. -/
theorem isEventuallyNonnegWith_const_mul_dist_iff {d : X → X → ℝ} {x₀ : X} {f : X → ℝ} {c : ℝ}
    (hc : 0 < c) :
    IsEventuallyNonnegWith (fun x y ↦ c * d x y) x₀ f ↔ IsEventuallyNonnegWith d x₀ f := by
  simp only [isEventuallyNonnegWith_iff]
  exact ⟨fun ⟨r, hr, hrf⟩ ↦ ⟨r / c, div_pos hr hc, fun x hx ↦ hrf x ((div_le_iff₀' hc).mp hx)⟩,
    fun ⟨r, hr, hrf⟩ ↦ ⟨c * r, mul_pos hc hr, fun x hx ↦ hrf x (le_of_mul_le_mul_left hx hc)⟩⟩

/-- Scaling the distance kernel by a positive constant `c > 0` scales `lastSignChangeRadiusWith`
by `c`. -/
theorem lastSignChangeRadiusWith_const_mul_dist (d : X → X → ℝ) (x₀ : X) (f : X → ℝ) {c : ℝ}
    (hc : 0 < c) :
    lastSignChangeRadiusWith (fun x y ↦ c * d x y) x₀ f =
      c * lastSignChangeRadiusWith d x₀ f := by
  let S := {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ d x₀ x → 0 ≤ f x}
  have hEq : {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ c * d x₀ x → 0 ≤ f x} = c • S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, S]
    refine ⟨fun ⟨hr, hrf⟩ ↦ ⟨r / c, ⟨div_pos hr hc, fun x hx ↦ hrf x ?_⟩, mul_div_cancel₀ r hc.ne'⟩,
      fun ⟨s, ⟨hs, hsf⟩, hsr⟩ ↦ ?_⟩
    · exact (div_le_iff₀' hc).mp hx
    · subst hsr
      exact ⟨mul_pos hc hs, fun x hx ↦ hsf x (le_of_mul_le_mul_left hx hc)⟩
  rw [lastSignChangeRadiusWith_def, lastSignChangeRadiusWith_def, hEq,
    Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- Pulling back an eventually nonnegative function along a distance-preserving map preserves
eventual nonnegativity and does not increase the radius of last sign change. -/
theorem lastSignChangeRadiusWith_comp_le {Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {x₀ : X} {y₀ : Y} {g : Y → X} {f : X → ℝ}
    (hg : ∀ y : Y, dY y₀ y = dX x₀ (g y)) (hf : IsEventuallyNonnegWith dX x₀ f) :
    lastSignChangeRadiusWith dY y₀ (fun y ↦ f (g y)) ≤ lastSignChangeRadiusWith dX x₀ f :=
  csInf_le_csInf (bddBelow_lastSignChangeSet dY y₀ (fun y ↦ f (g y)))
    (nonempty_lastSignChangeSet_of_isEventuallyNonnegWith hf)
    fun _ hr ↦ ⟨hr.1, fun y hy ↦ hr.2 (g y) (hg y ▸ hy)⟩

end WithKernel

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A function `f : X → ℝ` on a pseudo-metric space is eventually nonnegative around `x₀ : X` if
there exists `r > 0` such that `0 ≤ f x` whenever `r ≤ dist x₀ x`. -/
def IsEventuallyNonneg (x₀ : X) (f : X → ℝ) : Prop :=
  IsEventuallyNonnegWith dist x₀ f

theorem isEventuallyNonneg_def (x₀ : X) (f : X → ℝ) :
    IsEventuallyNonneg x₀ f = IsEventuallyNonnegWith dist x₀ f := rfl

@[simp, grind =]
theorem isEventuallyNonneg_iff {x₀ : X} {f : X → ℝ} :
    IsEventuallyNonneg x₀ f ↔ ∃ r > 0, ∀ x : X, r ≤ dist x₀ x → 0 ≤ f x := Iff.rfl

/-- Eventual nonnegativity around `x₀` is equivalent to nonnegativity outside an open metric ball
`Metric.ball x₀ r` of positive radius `r > 0`. -/
theorem isEventuallyNonneg_iff_compl_ball {x₀ : X} {f : X → ℝ} :
    IsEventuallyNonneg x₀ f ↔ ∃ r > 0, ∀ x ∉ Metric.ball x₀ r, 0 ≤ f x := by
  simp only [isEventuallyNonneg_iff, Metric.mem_ball, dist_comm, not_lt]

/-- The radius of last sign change of `f : X → ℝ` around `x₀ : X` in a pseudo-metric space. -/
noncomputable def lastSignChangeRadius (x₀ : X) (f : X → ℝ) : ℝ :=
  lastSignChangeRadiusWith dist x₀ f

theorem lastSignChangeRadius_def (x₀ : X) (f : X → ℝ) :
    lastSignChangeRadius x₀ f = lastSignChangeRadiusWith dist x₀ f := rfl

theorem lastSignChangeRadius_eq_sInf (x₀ : X) (f : X → ℝ) :
    lastSignChangeRadius x₀ f = sInf {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ dist x₀ x → 0 ≤ f x} := rfl

/-- Characterization of `lastSignChangeRadius` in terms of complements of open balls. -/
theorem lastSignChangeRadius_eq_sInf_compl_ball (x₀ : X) (f : X → ℝ) :
    lastSignChangeRadius x₀ f = sInf {r : ℝ | 0 < r ∧ ∀ x ∉ Metric.ball x₀ r, 0 ≤ f x} := by
  simp only [lastSignChangeRadius_eq_sInf, Metric.mem_ball, dist_comm, not_lt]

/-- Nonemptiness of the admissible radius set for an eventually nonnegative function on a
pseudo-metric space. -/
theorem nonempty_lastSignChangeSet_of_isEventuallyNonneg {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonneg x₀ f) :
    {r : ℝ | 0 < r ∧ ∀ x : X, r ≤ dist x₀ x → 0 ≤ f x}.Nonempty :=
  nonempty_lastSignChangeSet_of_isEventuallyNonnegWith hf

/-- The radius of last sign change on a pseudo-metric space is nonnegative. -/
theorem lastSignChangeRadius_nonneg (x₀ : X) (f : X → ℝ) :
    0 ≤ lastSignChangeRadius x₀ f :=
  lastSignChangeRadiusWith_nonneg dist x₀ f

/-- Any positive radius `r` outside which `f` is nonnegative bounds `lastSignChangeRadius x₀ f`
from above. -/
theorem lastSignChangeRadius_le_of_pos {x₀ : X} {f : X → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ x : X, r ≤ dist x₀ x → 0 ≤ f x) :
    lastSignChangeRadius x₀ f ≤ r :=
  lastSignChangeRadiusWith_le_of_pos hr hf

/-- Any nonnegative radius `r` strictly outside which `f` is nonnegative bounds
`lastSignChangeRadius x₀ f` from above. -/
theorem lastSignChangeRadius_le_of_lt {x₀ : X} {f : X → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x : X, r < dist x₀ x → 0 ≤ f x) :
    lastSignChangeRadius x₀ f ≤ r :=
  lastSignChangeRadiusWith_le_of_lt hr hf

/-- If `dist x₀ x ≤ R` for all `x` with `0 ≤ R`, then `f` is eventually nonnegative around `x₀`. -/
theorem isEventuallyNonneg_of_bounded {x₀ : X} {R : ℝ}
    (hR : 0 ≤ R) (hd : ∀ x : X, dist x₀ x ≤ R) (f : X → ℝ) :
    IsEventuallyNonneg x₀ f :=
  isEventuallyNonnegWith_of_bounded hR hd f

/-- If `dist x₀ x ≤ R` for all `x` with `0 ≤ R`, then `lastSignChangeRadius x₀ f ≤ R`. -/
theorem lastSignChangeRadius_le_of_bounded {x₀ : X} {R : ℝ}
    (hR : 0 ≤ R) (hd : ∀ x : X, dist x₀ x ≤ R) (f : X → ℝ) :
    lastSignChangeRadius x₀ f ≤ R :=
  lastSignChangeRadiusWith_le_of_bounded hR hd f

/-- On a bounded pseudo-metric space, every real-valued function is eventually nonnegative around
every basepoint. -/
theorem IsEventuallyNonneg.of_boundedSpace [BoundedSpace X] (x₀ : X) (f : X → ℝ) :
    IsEventuallyNonneg x₀ f := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
  exact isEventuallyNonneg_of_bounded (le_max_right C 0)
    (fun x ↦ (hC trivial trivial).trans (le_max_left C 0)) f

/-- Everywhere nonnegative functions on a pseudo-metric space are eventually nonnegative. -/
theorem isEventuallyNonneg_of_nonneg {x₀ : X} {f : X → ℝ} (hf : ∀ x : X, 0 ≤ f x) :
    IsEventuallyNonneg x₀ f :=
  isEventuallyNonnegWith_of_nonneg hf

/-- Everywhere nonnegative functions have radius of last sign change equal to `0`. -/
theorem lastSignChangeRadius_eq_zero_of_nonneg {x₀ : X} {f : X → ℝ} (hf : ∀ x : X, 0 ≤ f x) :
    lastSignChangeRadius x₀ f = 0 :=
  lastSignChangeRadiusWith_eq_zero_of_nonneg hf

/-- An eventually nonnegative function is nonnegative at every point strictly beyond
`lastSignChangeRadius x₀ f`. -/
theorem nonneg_of_lastSignChangeRadius_lt {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonneg x₀ f) {x : X} (h : lastSignChangeRadius x₀ f < dist x₀ x) :
    0 ≤ f x :=
  nonneg_of_lastSignChangeRadiusWith_lt hf h

/-- Any point where an eventually nonnegative function is strictly negative has distance at most
`lastSignChangeRadius x₀ f` from `x₀`. -/
theorem le_lastSignChangeRadius_of_neg {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonneg x₀ f) {x : X} (hfx : f x < 0) :
    dist x₀ x ≤ lastSignChangeRadius x₀ f :=
  le_lastSignChangeRadiusWith_of_neg hf hfx

/-- If `f` is eventually nonnegative and `f x < 0` at a point with `r₀ ≤ dist x₀ x`, then
`r₀ ≤ lastSignChangeRadius x₀ f`. -/
theorem le_lastSignChangeRadius_of_ge_of_neg {x₀ : X} {f : X → ℝ}
    (hf : IsEventuallyNonneg x₀ f) {r₀ : ℝ} {x : X} (hx : r₀ ≤ dist x₀ x) (hfx : f x < 0) :
    r₀ ≤ lastSignChangeRadius x₀ f :=
  le_lastSignChangeRadiusWith_of_ge_of_neg hf hx hfx

/-- Pointwise larger functions preserve eventual nonnegativity on a pseudo-metric space. -/
theorem IsEventuallyNonneg.mono {x₀ : X} {f g : X → ℝ}
    (hf : IsEventuallyNonneg x₀ f) (hfg : ∀ x : X, f x ≤ g x) :
    IsEventuallyNonneg x₀ g :=
  IsEventuallyNonnegWith.mono hf hfg

/-- Pointwise dominance reverses the inequality on `lastSignChangeRadius` for eventually
nonnegative functions. -/
theorem lastSignChangeRadius_anti {x₀ : X} {f g : X → ℝ}
    (hf : IsEventuallyNonneg x₀ f) (hfg : ∀ x : X, f x ≤ g x) :
    lastSignChangeRadius x₀ g ≤ lastSignChangeRadius x₀ f :=
  lastSignChangeRadiusWith_anti hf hfg

/-- Eventual nonnegativity on a pseudo-metric space is invariant under positive scalar
multiplication. -/
theorem isEventuallyNonneg_const_mul_pos_iff {x₀ : X} {f : X → ℝ} {c : ℝ} (hc : 0 < c) :
    IsEventuallyNonneg x₀ (fun x ↦ c * f x) ↔ IsEventuallyNonneg x₀ f :=
  isEventuallyNonnegWith_const_mul_pos_iff hc

/-- Scaling a function by a positive constant preserves `lastSignChangeRadius`. -/
theorem lastSignChangeRadius_const_mul_of_pos (x₀ : X) (f : X → ℝ) {c : ℝ} (hc : 0 < c) :
    lastSignChangeRadius x₀ (fun x ↦ c * f x) = lastSignChangeRadius x₀ f :=
  lastSignChangeRadiusWith_const_mul_of_pos dist x₀ f hc

end PseudoMetricSpace

/-! ### Circle norms, trigonometric polynomials, and zero bounds -/

/-- Every element of `AddCircle (1 : ℝ)` has norm at most `1 / 2`. -/
theorem norm_le_half (x : AddCircle (1 : ℝ)) : ‖x‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)

/-- On `[-1 / 2, 1 / 2]`, the quotient norm on `AddCircle (1 : ℝ)` coincides with absolute value. -/
theorem norm_coe_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : AddCircle (1 : ℝ))‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using ht)

/-- Every point `x : AddCircle (1 : ℝ)` is the class of either `‖x‖` or `-‖x‖`, so `↑‖x‖` equals
`x` or `-x`. -/
theorem coe_norm_eq_or_eq_neg (x : AddCircle (1 : ℝ)) :
    (‖x‖ : AddCircle (1 : ℝ)) = x ∨ (‖x‖ : AddCircle (1 : ℝ)) = -x := by
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) x : ℝ)
  have ht_mem : t ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) x).2
  have ht_coe : (t : AddCircle (1 : ℝ)) = x :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnorm : ‖x‖ = |t| := by
    rw [← ht_coe]
    exact norm_coe_eq_abs_of_abs_le_half ht_abs
  rw [hnorm]
  rcases abs_choice t with h | h
  · left
    rw [h, ht_coe]
  · right
    rw [h, AddCircle.coe_neg, ht_coe]

/-- On `AddCircle (1 : ℝ)`, the only element of norm `1 / 2` is the class of `1 / 2`. -/
theorem norm_eq_half_iff {x : AddCircle (1 : ℝ)} :
    ‖x‖ = 1 / 2 ↔ x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases coe_norm_eq_or_eq_neg x with h | h
    · rw [← h, hx]
    · have hneg : -x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by rw [← h, hx]
      have hx' : x = -((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := neg_eq_iff_eq_neg.mp hneg
      rw [hx', ← AddCircle.coe_neg]
      have hper := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
      norm_num at hper
      exact hper.symm
  · subst hx
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)

/-- Every real-valued function on `AddCircle (1 : ℝ)` is eventually nonnegative around `0`. -/
theorem isEventuallyNonneg_addCircle (f : AddCircle (1 : ℝ) → ℝ) :
    IsEventuallyNonneg (0 : AddCircle (1 : ℝ)) f :=
  isEventuallyNonneg_of_bounded (R := 1 / 2) (by norm_num)
    (fun x ↦ by simpa [dist_zero_left] using norm_le_half x) f

/-- On `AddCircle (1 : ℝ)`, the radius of last sign change around `0` never exceeds `1 / 2`. -/
theorem lastSignChangeRadius_addCircle_le_half (f : AddCircle (1 : ℝ) → ℝ) :
    lastSignChangeRadius (0 : AddCircle (1 : ℝ)) f ≤ 1 / 2 :=
  lastSignChangeRadius_le_of_bounded (R := 1 / 2) (by norm_num)
    (fun x ↦ by simpa [dist_zero_left] using norm_le_half x) f

/-- Canonical homeomorphism between `AddCircle (1 : ℝ)` and the complex unit circle `Circle`. -/
noncomputable def homeomorphCircleOne : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

theorem homeomorphCircleOne_def :
    homeomorphCircleOne = AddCircle.homeomorphCircle one_ne_zero :=
  rfl

@[simp, grind =]
theorem homeomorphCircleOne_apply (x : AddCircle (1 : ℝ)) :
    homeomorphCircleOne x = AddCircle.toCircle x :=
  AddCircle.homeomorphCircle_apply one_ne_zero x

@[simp, grind =]
theorem toCircle_homeomorphCircleOne_symm (z : Circle) :
    AddCircle.toCircle (homeomorphCircleOne.symm z) = z := by
  rw [← homeomorphCircleOne_apply, Homeomorph.apply_symm_apply]

@[simp, grind =]
theorem homeomorphCircleOne_symm_toCircle (x : AddCircle (1 : ℝ)) :
    homeomorphCircleOne.symm (AddCircle.toCircle x) = x := by
  rw [← homeomorphCircleOne_apply, Homeomorph.symm_apply_apply]

/-- Embedding `AddCircle (1 : ℝ)` into `ℂ` via `AddCircle.toCircle` coincides with the first
Fourier character `fourier 1`. -/
theorem coe_toCircle_eq_fourier_one (x : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle x : ℂ) = fourier 1 x :=
  (fourier_one (T := (1 : ℝ)) (x := x)).symm

/-- Explicit complex exponential formula for `fourier 1` on `AddCircle (1 : ℝ)`. -/
theorem fourier_one_coe (t : ℝ) :
    fourier 1 (t : AddCircle (1 : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * t) := by
  simpa using fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := t)

/-- Explicit complex exponential formula for `AddCircle.toCircle` on `AddCircle (1 : ℝ)`. -/
theorem coe_toCircle_coe_eq_exp (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * t) := by
  rw [coe_toCircle_eq_fourier_one, fourier_one_coe]

/-- Real part of the `n`-th Fourier mode on `AddCircle (1 : ℝ)` evaluated at `t : ℝ`. -/
theorem re_fourier_coe_one (n : ℤ) (t : ℝ) :
    (fourier n (t : AddCircle (1 : ℝ))).re = Real.cos (2 * Real.pi * n * t) := by
  have hexp : fourier n (t : AddCircle (1 : ℝ)) =
      Complex.exp (((2 * Real.pi * n * t : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast; congr 1; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- Real-valued trigonometric polynomials of degree at most `N` on `AddCircle (1 : ℝ)`. -/
def IsRealTrigPoly (N : ℕ) (f : AddCircle (1 : ℝ) → ℝ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ x : AddCircle (1 : ℝ),
    (f x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * fourier n x

theorem isRealTrigPoly_def (N : ℕ) (f : AddCircle (1 : ℝ) → ℝ) :
    IsRealTrigPoly N f =
      (∃ c : ℤ → ℂ, ∀ x : AddCircle (1 : ℝ),
        (f x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * fourier n x) :=
  rfl

@[simp, grind =]
theorem isRealTrigPoly_iff {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ} :
    IsRealTrigPoly N f ↔
      ∃ c : ℤ → ℂ, ∀ x : AddCircle (1 : ℝ),
        (f x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * fourier n x :=
  Iff.rfl

/-- Every real trigonometric polynomial on `AddCircle (1 : ℝ)` is continuous. -/
theorem IsRealTrigPoly.continuous {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : Continuous f := by
  rcases hf with ⟨c, hc⟩
  have hcontC : Continuous (fun x : AddCircle (1 : ℝ) ↦ (f x : ℂ)) := by
    rw [funext hc]
    fun_prop
  have hre : (fun x : AddCircle (1 : ℝ) ↦ ((f x : ℂ)).re) = f :=
    funext fun x ↦ Complex.ofReal_re (f x)
  rw [← hre]
  exact Complex.continuous_re.comp hcontC

/-- Every real trigonometric polynomial on `AddCircle (1 : ℝ)` is integrable with respect to any
finite Borel measure. -/
theorem IsRealTrigPoly.integrable {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (μ : Measure (AddCircle (1 : ℝ)) := by volume_tac)
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  exact Integrable.of_bound hf.continuous.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC x trivial)

/-- Degree monotonicity for real trigonometric polynomials. -/
theorem IsRealTrigPoly.mono {N M : ℕ} (hNM : N ≤ M) {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : IsRealTrigPoly M f := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then c n else 0, fun x ↦ ?_⟩
  rw [hc x]
  have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset hsub fun n _ hn ↦ by simp [hn]]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

/-- Constant functions are real trigonometric polynomials of any degree `N`. -/
theorem IsRealTrigPoly.const (N : ℕ) (a : ℝ) :
    IsRealTrigPoly N (fun _ : AddCircle (1 : ℝ) ↦ a) := by
  refine ⟨fun n ↦ if n = 0 then (a : ℂ) else 0, fun x ↦ ?_⟩
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp [ite_mul, hmem]

/-- The zero function is a real trigonometric polynomial of any degree `N`. -/
theorem IsRealTrigPoly.zero (N : ℕ) : IsRealTrigPoly N (0 : AddCircle (1 : ℝ) → ℝ) :=
  IsRealTrigPoly.const N 0

/-- Real trigonometric polynomials of degree at most `N` are closed under addition. -/
theorem IsRealTrigPoly.add {N : ℕ} {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hg : IsRealTrigPoly N g) :
    IsRealTrigPoly N (fun x ↦ f x + g x) := by
  rcases hf with ⟨cf, hcf⟩; rcases hg with ⟨cg, hcg⟩
  refine ⟨fun n ↦ cf n + cg n, fun x ↦ ?_⟩
  push_cast; rw [hcf x, hcg x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ (add_mul (cf n) (cg n) (fourier n x)).symm

/-- Real trigonometric polynomials of degree at most `N` are closed under negation. -/
theorem IsRealTrigPoly.neg {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : IsRealTrigPoly N (fun x ↦ -f x) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun n ↦ -c n, fun x ↦ ?_⟩
  push_cast; rw [hc x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ (neg_mul (c n) (fourier n x)).symm

/-- Real trigonometric polynomials of degree at most `N` are closed under subtraction. -/
theorem IsRealTrigPoly.sub {N : ℕ} {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hg : IsRealTrigPoly N g) :
    IsRealTrigPoly N (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Real trigonometric polynomials of degree at most `N` are closed under real scalar
multiplication. -/
theorem IsRealTrigPoly.const_mul {N : ℕ} (r : ℝ) {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : IsRealTrigPoly N (fun x ↦ r * f x) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun n ↦ (r : ℂ) * c n, fun x ↦ ?_⟩
  push_cast; rw [hc x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ (mul_assoc (r : ℂ) (c n) (fourier n x)).symm

/-- Real trigonometric polynomials of degree at most `N` are closed under `ℝ`-module scalar
multiplication. -/
theorem IsRealTrigPoly.smul {N : ℕ} (r : ℝ) {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : IsRealTrigPoly N (r • f) :=
  hf.const_mul r

/-- Precomposing with negation `x ↦ -x` preserves real trigonometric polynomials of degree at
most `N`. -/
theorem IsRealTrigPoly.comp_neg {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : IsRealTrigPoly N (fun x ↦ f (-x)) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun n ↦ c (-n), fun x ↦ ?_⟩
  rw [hc (-x)]
  refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
  · intro a _ b _ hab; exact neg_inj.mp hab
  · intro b hb; rw [Finset.mem_Icc] at hb
    exact ⟨-b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg b⟩
  · intro n _; simp [fourier_apply]

/-- The even part `x ↦ (f x + f (-x)) / 2` of a real trigonometric polynomial of degree at most `N`
is again a real trigonometric polynomial of degree at most `N`. -/
theorem IsRealTrigPoly.evenPart {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) : IsRealTrigPoly N (fun x ↦ (f x + f (-x)) / 2) := by
  simpa [div_eq_inv_mul] using (hf.add hf.comp_neg).const_mul (1 / 2 : ℝ)

/-- For `k ≤ N`, the real cosine mode `x ↦ (fourier (k : ℤ) x).re` is a real trigonometric
polynomial of degree at most `N`. -/
theorem isRealTrigPoly_re_fourier {k N : ℕ} (hk : k ≤ N) :
    IsRealTrigPoly N (fun x : AddCircle (1 : ℝ) ↦ (fourier (k : ℤ) x).re) := by
  refine ⟨fun n ↦ (if n = (k : ℤ) then (1 / 2 : ℂ) else 0) +
      (if n = -(k : ℤ) then (1 / 2 : ℂ) else 0), fun x ↦ ?_⟩
  have hk_mem : (k : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnk_mem : -(k : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hk_mem,
    hnk_mem, ↓reduceIte, fourier_neg]
  exact Complex.ext (by simp; ring) (by simp)

/-- If `(f x : ℂ) = ∑ n ∈ Finset.Icc (-N) N, c n * fourier n x`, then for every
`m ∈ Finset.Icc (-N) N` the `m`-th Fourier coefficient of `f` equals `c m`. -/
theorem fourierCoeff_of_eq_sum_fourier {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ} {c : ℤ → ℂ}
    (hc : ∀ x : AddCircle (1 : ℝ),
      (f x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * fourier n x)
    {m : ℤ} (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (f x : ℂ)) m = c m := by
  have hfun : (fun x : AddCircle (1 : ℝ) ↦ (f x : ℂ)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n • ⇑(fourier (T := (1 : ℝ)) n) := by
    ext x; rw [hc x, Finset.sum_apply]; simp
  rw [hfun, fourierCoeff.sum]
  · rw [Finset.sum_apply]
    simp_rw [fourierCoeff.const_smul, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    simp [hm]
  · intro n _
    exact (continuous_const.smul (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Every real trigonometric polynomial of degree at most `N` is uniquely expanded in terms of its
own Fourier coefficients on `Finset.Icc (-N) N`. -/
theorem IsRealTrigPoly.eq_sum_fourierCoeff {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (x : AddCircle (1 : ℝ)) :
    (f x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ (f y : ℂ)) n * fourier n x := by
  rcases hf with ⟨c, hc⟩
  rw [hc x]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [fourierCoeff_of_eq_sum_fourier hc hn]

/-- Algebraic polynomial lift: every real trigonometric polynomial `f` of degree at most `N`
satisfies `(AddCircle.toCircle x) ^ N * f x = P.eval (AddCircle.toCircle x)` for some complex
polynomial `P : ℂ[X]` of degree at most `2 * N`. -/
theorem IsRealTrigPoly.exists_polynomial_lift {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * N ∧
      ∀ x : AddCircle (1 : ℝ),
        (AddCircle.toCircle x : ℂ) ^ N * (f x : ℂ) = P.eval (AddCircle.toCircle x : ℂ) := by
  rcases hf with ⟨c, hc⟩
  refine ⟨∑ k ∈ Finset.range (2 * N + 1), Polynomial.monomial k (c ((k : ℤ) - (N : ℤ))), ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · intro x
    let z : ℂ := (AddCircle.toCircle x : ℂ)
    have hz0 : z ≠ 0 := by
      intro hz
      have hnorm : ‖z‖ = 1 := Circle.norm_coe (AddCircle.toCircle x)
      simp [hz] at hnorm
    rw [hc x, Finset.mul_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_bij (fun n _ ↦ (n + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨(k : ℤ) - (N : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hnk : (((n + (N : ℤ)).toNat : ℤ) - (N : ℤ)) = n := by omega
      have hfourier : fourier n x = z ^ n := by
        rw [fourier_apply, AddCircle.toCircle_zsmul]; simp [z]
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, hnk, hfourier]
      have hzpow : z ^ N * z ^ n = z ^ (n + (N : ℤ)).toNat := by
        rw [← zpow_natCast z N, ← zpow_add₀ hz0, ← zpow_natCast]; congr 1; omega
      calc
        z ^ N * (c n * z ^ n) = c n * (z ^ N * z ^ n) := by ring
        _ = c n * z ^ (n + (N : ℤ)).toNat := by rw [hzpow]

/-- A nonzero real trigonometric polynomial of degree at most `N` has at most `2 * N` zeros on
`AddCircle (1 : ℝ)` (`Set.encard` formulation). -/
theorem IsRealTrigPoly.encard_zeroSet_le {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hne : f ≠ 0) :
    {x : AddCircle (1 : ℝ) | f x = 0}.encard ≤ 2 * (N : ℕ∞) := by
  obtain ⟨P, hdeg, hP⟩ := hf.exists_polynomial_lift
  have hP_ne : P ≠ 0 := by
    intro hP0; apply hne; ext x
    have hx := hP x
    rw [hP0, Polynomial.eval_zero, mul_eq_zero] at hx
    rcases hx with hpow | hfx
    · exfalso
      have hnorm : ‖(AddCircle.toCircle x : ℂ) ^ N‖ = 1 := by simp [Circle.norm_coe]
      simp [hpow] at hnorm
    · exact Complex.ofReal_eq_zero.mp hfx
  let g : AddCircle (1 : ℝ) → ℂ := fun x ↦ (AddCircle.toCircle x : ℂ)
  have hg_inj : Function.Injective g :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have hsub : g '' {x : AddCircle (1 : ℝ) | f x = 0} ⊆ (P.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      ← hP x, hx, Complex.ofReal_zero, mul_zero]
  calc
    {x : AddCircle (1 : ℝ) | f x = 0}.encard
      = (g '' {x : AddCircle (1 : ℝ) | f x = 0}).encard := (hg_inj.encard_image _).symm
    _ ≤ (P.roots.toFinset : Set ℂ).encard := Set.encard_le_encard hsub
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard P.roots.toFinset
    _ ≤ (Multiset.card P.roots : ℕ∞) := Nat.cast_le.mpr (Multiset.toFinset_card_le P.roots)
    _ ≤ (P.natDegree : ℕ∞) := Nat.cast_le.mpr (Polynomial.card_roots' P)
    _ ≤ ((2 * N : ℕ) : ℕ∞) := Nat.cast_le.mpr hdeg
    _ = 2 * (N : ℕ∞) := by push_cast; rfl

/-- The zero set of a nonzero real trigonometric polynomial on `AddCircle (1 : ℝ)` is finite. -/
theorem IsRealTrigPoly.finite_zeroSet {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hne : f ≠ 0) :
    {x : AddCircle (1 : ℝ) | f x = 0}.Finite := by
  rw [← Set.encard_lt_top_iff]
  refine (hf.encard_zeroSet_le hne).trans_lt ?_
  rw [← Nat.cast_ofNat, ← Nat.cast_mul]
  exact ENat.natCast_lt_top (2 * N)

/-- On every nonempty open interval `Ioo a b ⊆ ℝ` (`a < b`), a nonzero real trigonometric
polynomial does not vanish identically. -/
theorem IsRealTrigPoly.exists_Ioo_ne_zero {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hne : f ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, f (t : AddCircle (1 : ℝ)) ≠ 0 := by
  by_contra! hzero
  let δ : ℝ := min ((b - a) / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hsub_Ioo : Ioo a (a + δ) ⊆ Ioo a b := by
    intro t ht
    have hδ_lt : δ < b - a := (min_le_left _ _).trans_lt (by linarith)
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hinj : InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Ioo a (a + δ)) := by
    intro x hx y hy hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
      ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩).mp hxy
  have hinf : (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a (a + δ)).Infinite :=
    (Ioo_infinite (by linarith : a < a + δ)).image hinj
  have himg_sub : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a (a + δ) ⊆
      {x : AddCircle (1 : ℝ) | f x = 0} := by
    rintro _ ⟨t, ht, rfl⟩
    exact hzero t (hsub_Ioo ht)
  exact hinf ((hf.finite_zeroSet hne).subset himg_sub)

/-- A nonzero real trigonometric polynomial cannot vanish identically on any nonempty open subset
of `AddCircle (1 : ℝ)`. -/
theorem IsRealTrigPoly.exists_mem_isOpen_ne_zero {N : ℕ} {f : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly N f) (hne : f ≠ 0) {U : Set (AddCircle (1 : ℝ))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ x ∈ U, f x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  have hpre_open : IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U) :=
    hU_open.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open t₀ hx₀
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨t, ht, hft⟩ := hf.exists_Ioo_ne_zero hne (by linarith : t₀ - ε < t₀ + ε)
  exact ⟨(t : AddCircle (1 : ℝ)), hball ht, hft⟩

end Papers.arxiv_2606_02299

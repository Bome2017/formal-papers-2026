module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Hölder Interpolation, Density Supremum Bounds, and Rohde's Interval Lemmas

Develops regularity, derivative interpolation, and quantitative lower-bound interval estimates for
the Hölder smoothness classes `HolderClass` and `HolderClassOn` defined in
`Papers/arxiv-2604.25668/Defs.lean`.

## Main declarations

* `Papers.«arxiv-2604.25668».strictFloor_lt`, `Papers.«arxiv-2604.25668».le_strictFloor_add_one`,
  `Papers.«arxiv-2604.25668».sub_strictFloor_pos`,
  `Papers.«arxiv-2604.25668».sub_strictFloor_le_one`,
  `Papers.«arxiv-2604.25668».strictFloor_of_le_one`: basic `strictFloor` arithmetic.
* `Papers.«arxiv-2604.25668».holderClass_subset_holderClassOn`,
  `Papers.«arxiv-2604.25668».holderClassOn_mono_set`,
  `Papers.«arxiv-2604.25668».holderClassOn_mono_const`,
  `Papers.«arxiv-2604.25668».holderClassOn_smul_inv`,
  `Papers.«arxiv-2604.25668».holderClassOn_shift`,
  `Papers.«arxiv-2604.25668».holderClassOn_add_const`: inclusions and transformations.
* `Papers.«arxiv-2604.25668».fwdDiff`, `Papers.«arxiv-2604.25668».abs_fwdDiff_le`,
  `Papers.«arxiv-2604.25668».exists_fwdDiff_eq_iteratedDerivWithin`,
  `Papers.«arxiv-2604.25668».deriv_interpolation_Icc`: forward-difference MVT and derivative
  interpolation on closed intervals.
* `Papers.«arxiv-2604.25668».holderDensitySupConst`,
  `Papers.«arxiv-2604.25668».holder_density_sup_le`: uniform supremum bound for Hölder
  densities on `[0, 1]`.
* `Papers.«arxiv-2604.25668».rohdeLowerWidthConst`, `Papers.«arxiv-2604.25668».rohde2`,
  `Papers.«arxiv-2604.25668».rohde2_unit`: uniform half-height neighborhood bound.
* `Papers.«arxiv-2604.25668».rohdeIntervalConst`, `Papers.«arxiv-2604.25668».rohde1`,
  `Papers.«arxiv-2604.25668».rohde1_unit`: repaired interval-width lower bound under an
  explicit supremum bound `M`.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Section 3.2 (L341-345) and Section 4,
  Lemmas 4.1 (`\label{lem:rohde1}`, L444-448), 4.2 (`\label{lem:rohde2}`, L452-458), and 4.5
  (`\label{lemma:Hölder_density_sup_bounded}`, L813-821). Note that `rohde1` and `rohde2`
  make the interval half-width `a`-dependence and supremum bound `M` explicit via
  `rohdeIntervalConst a M β L` and `rohdeLowerWidthConst a β L`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology Nat

namespace Papers.arxiv_2604_25668

/-! ### Strict floor and Hölder class properties -/

private lemma one_le_ceil_of_pos {β : ℝ} (hβ : 0 < β) : 1 ≤ Nat.ceil β :=
  Nat.ceil_pos.mpr hβ

/-- For `β > 0`, `strictFloor β` is strictly smaller than `β`. -/
theorem strictFloor_lt {β : ℝ} (hβ : 0 < β) : (strictFloor β : ℝ) < β := by
  rw [strictFloor_def]
  have h1 : 1 ≤ Nat.ceil β := one_le_ceil_of_pos hβ
  have hcast : ((Nat.ceil β - 1 : ℕ) : ℝ) = (Nat.ceil β : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast]
  linarith [Nat.ceil_lt_add_one hβ.le]

/-- For `β > 0`, `β ≤ strictFloor β + 1`. -/
theorem le_strictFloor_add_one {β : ℝ} (hβ : 0 < β) : β ≤ (strictFloor β : ℝ) + 1 := by
  rw [strictFloor_def]
  have h1 : 1 ≤ Nat.ceil β := one_le_ceil_of_pos hβ
  have hcast : ((Nat.ceil β - 1 : ℕ) : ℝ) = (Nat.ceil β : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast, sub_add_cancel]
  exact Nat.le_ceil β

/-- For `β > 0`, the fractional remainder `β - strictFloor β` is strictly positive. -/
theorem sub_strictFloor_pos {β : ℝ} (hβ : 0 < β) : 0 < β - (strictFloor β : ℝ) :=
  sub_pos.mpr (strictFloor_lt hβ)

/-- For `β > 0`, the fractional remainder `β - strictFloor β` is at most `1`. -/
theorem sub_strictFloor_le_one {β : ℝ} (hβ : 0 < β) : β - (strictFloor β : ℝ) ≤ 1 :=
  sub_le_iff_le_add'.mpr (le_strictFloor_add_one hβ)

/-- For `0 < β ≤ 1`, `strictFloor β = 0`. -/
theorem strictFloor_of_le_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) : strictFloor β = 0 := by
  rw [strictFloor_def]
  have h1 : 1 ≤ Nat.ceil β := one_le_ceil_of_pos hβ
  have h2 : Nat.ceil β ≤ 1 := Nat.ceil_le.mpr (by simpa using hβ1)
  omega

/-- For `β > 0`, `strictFloor β = 0` if and only if `β ≤ 1`. -/
theorem strictFloor_eq_zero_iff {β : ℝ} (hβ : 0 < β) : strictFloor β = 0 ↔ β ≤ 1 :=
  ⟨fun h ↦ by simpa [h] using le_strictFloor_add_one hβ, strictFloor_of_le_one hβ⟩

private lemma iteratedDerivWithin_subset_eq {n : ℕ} {s t : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ n f t) (hx : x ∈ s) :
    iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hf hx]

private lemma holderOnWith_of_abs_sub_le {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    {g : ℝ → ℝ} {s : Set ℝ} (hg : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ L * |x - y| ^ r) :
    HolderOnWith L.toNNReal r.toNNReal g s := by
  intro x hx y hy
  have hdist : dist (g x) (g y) ≤ L * dist x y ^ r := by
    simpa only [Real.dist_eq] using hg x hx y hy
  rw [edist_dist, edist_dist, Real.coe_toNNReal r hr,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) hr,
    ENNReal.coe_nnreal_eq, Real.coe_toNNReal L hL, ← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal hdist

private lemma abs_sub_le_of_holderOnWith {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    {g : ℝ → ℝ} {s : Set ℝ} (hg : HolderOnWith L.toNNReal r.toNNReal g s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |g x - g y| ≤ L * |x - y| ^ r := by
  have hd := hg.dist_le hx hy
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL, Real.coe_toNNReal r hr] at hd

private lemma holderOnWith_congr {C r : ℝ≥0} {f g : ℝ → ℝ} {s : Set ℝ}
    (hfg : EqOn f g s) (hf : HolderOnWith C r f s) : HolderOnWith C r g s := fun x hx y hy ↦ by
  simpa only [← hfg hx, ← hfg hy] using hf x hx y hy

/-- Any function in `HolderClass β L` belongs to `HolderClassOn β L s` on any `UniqueDiffOn` set
`s ⊆ ℝ`. -/
theorem holderClass_subset_holderClassOn {β L : ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f : ℝ → ℝ} (hf : f ∈ HolderClass β L) : f ∈ HolderClassOn β L s := by
  rw [mem_holderClass_iff] at hf
  rw [mem_holderClassOn_iff]
  refine ⟨hf.1.contDiffOn, holderOnWith_congr (fun x hx ↦ ?_) (hf.2.holderOnWith s)⟩
  exact (iteratedDerivWithin_eq_iteratedDeriv hs (hf.1.contDiffAt) hx).symm

/-- Any function in `HolderClass β L` belongs to `HolderClassOn β L (Icc a b)` when `a < b`. -/
theorem holderClass_subset_holderClassOn_Icc {β L a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : f ∈ HolderClass β L) : f ∈ HolderClassOn β L (Icc a b) :=
  holderClass_subset_holderClassOn (uniqueDiffOn_Icc hab) hf

/-- Restriction of `HolderClassOn β L t` to a `UniqueDiffOn` subset `s ⊆ t`. -/
theorem holderClassOn_mono_set {β L : ℝ} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L t) : f ∈ HolderClassOn β L s := by
  rw [mem_holderClassOn_iff] at hf ⊢
  exact ⟨hf.1.mono hst, holderOnWith_congr (fun x hx ↦
    (iteratedDerivWithin_subset_eq hst hs ht hf.1 hx).symm) (hf.2.mono hst)⟩

/-- Monotonicity of `HolderClassOn β L s` in the Hölder constant `L`. -/
theorem holderClassOn_mono_const {β L L' : ℝ} {s : Set ℝ} (hL : L ≤ L')
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L s) : f ∈ HolderClassOn β L' s := by
  rw [mem_holderClassOn_iff] at hf ⊢
  exact ⟨hf.1, hf.2.mono_const (Real.toNNReal_le_toNNReal hL)⟩

/-- Monotonicity of `HolderClass β L` in the Hölder constant `L`. -/
theorem holderClass_mono_const {β L L' : ℝ} (hL : L ≤ L')
    {f : ℝ → ℝ} (hf : f ∈ HolderClass β L) : f ∈ HolderClass β L' := by
  rw [mem_holderClass_iff] at hf ⊢
  exact ⟨hf.1, hf.2.mono (Real.toNNReal_le_toNNReal hL)⟩

/-- Scaling a function by `c : ℝ` scales its Hölder constant by `|c|`. -/
theorem holderClassOn_const_mul {β L : ℝ} {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L s) :
    (fun x ↦ c * f x) ∈ HolderClassOn β (|c| * L) s := by
  rw [mem_holderClassOn_iff] at hf ⊢
  refine ⟨hf.1.const_smul c, fun x hx y hy ↦ ?_⟩
  have hderiv : ∀ z, iteratedDerivWithin (strictFloor β) (fun w ↦ c * f w) s z =
      c * iteratedDerivWithin (strictFloor β) f s z :=
    fun z ↦ iteratedDerivWithin_const_mul_field c f
  simp_rw [hderiv, ← smul_eq_mul, edist_smul₀, ENNReal.smul_def, smul_eq_mul]
  rw [Real.toNNReal_mul (abs_nonneg c), ENNReal.coe_mul, mul_assoc]
  have hc : ‖c‖₊ = |c|.toNNReal := by ext; simp [Real.norm_eq_abs]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (by positivity)

/-- Dividing a function in `HolderClassOn β L s` by `c > 0` gives `HolderClassOn β (L / c) s`. -/
theorem holderClassOn_smul_inv {β L c : ℝ} {s : Set ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L s) :
    (fun x ↦ f x / c) ∈ HolderClassOn β (L / c) s := by
  have heq : (fun x ↦ f x / c) = (fun x ↦ c⁻¹ * f x) := by ext x; ring
  have hconst : |c⁻¹| * L = L / c := by rw [abs_of_pos (inv_pos.mpr hc)]; ring
  simpa only [heq, hconst] using holderClassOn_const_mul c⁻¹ hf

/-- Negating a function preserves `HolderClassOn β L s`. -/
theorem holderClassOn_neg {β L : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L s) :
    (fun x ↦ -f x) ∈ HolderClassOn β L s := by
  have heq : (fun x ↦ -f x) = (fun x ↦ (-1 : ℝ) * f x) := by ext x; ring
  simpa only [heq, abs_neg, abs_one, one_mul] using holderClassOn_const_mul (-1 : ℝ) hf

/-- Adding a constant preserves `HolderClassOn β L s`. -/
theorem holderClassOn_add_const {β L : ℝ} {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L s) :
    (fun x ↦ f x + c) ∈ HolderClassOn β L s := by
  rw [mem_holderClassOn_iff] at hf ⊢
  refine ⟨hf.1.add contDiffOn_const, ?_⟩
  rcases Nat.eq_zero_or_pos (strictFloor β) with hk | hk
  · intro x hx y hy
    have hed : edist (f x + c) (f y + c) = edist (f x) (f y) := by
      simp [edist_dist, Real.dist_eq]
    simpa only [hk, iteratedDerivWithin_zero, hed] using hf.2 x hx y hy
  · refine holderOnWith_congr (fun x _ ↦ ?_) hf.2
    have hadd : (fun z ↦ f z + c) = (fun z ↦ c + f z) := by ext z; ring
    rw [hadd, iteratedDerivWithin_const_add hk c]

/-- Subtracting a constant preserves `HolderClassOn β L s`. -/
theorem holderClassOn_sub_const {β L : ℝ} {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L s) :
    (fun x ↦ f x - c) ∈ HolderClassOn β L s := by
  simpa only [sub_eq_add_neg] using holderClassOn_add_const (-c) hf

open scoped Pointwise in
/-- Translating a function in `HolderClassOn β L (c +ᵥ s)` gives a function in
`HolderClassOn β L s`. -/
theorem holderClassOn_shift {β L : ℝ} {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L (c +ᵥ s)) :
    (fun x ↦ f (x + c)) ∈ HolderClassOn β L s := by
  rw [mem_holderClassOn_iff] at hf ⊢
  have hmaps : MapsTo (fun x ↦ x + c) s (c +ᵥ s) := fun x hx ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    simpa [neg_add_cancel_comm] using hx
  refine ⟨hf.1.comp (contDiffOn_id.add contDiffOn_const) hmaps, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_comp_add_const c]
  have hsub : edist (x + c) (y + c) = edist x y := by
    simp only [edist_dist, Real.dist_eq, add_sub_add_right_eq_sub]
  simpa only [hsub] using hf.2 (x + c) (hmaps hx) (y + c) (hmaps hy)

open scoped Pointwise in
private lemma vadd_Icc (a b c : ℝ) : c +ᵥ Icc a b = Icc (a + c) (b + c) := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp only [mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Interval translation lemma for `HolderClassOn` on closed intervals. -/
theorem holderClassOn_shift_Icc {β L a b c : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L (Icc (a + c) (b + c))) :
    (fun x ↦ f (x + c)) ∈ HolderClassOn β L (Icc a b) := by
  apply holderClassOn_shift c
  rwa [vadd_Icc]

/-- Any function in `HolderClassOn β L s` with `β > 0` is continuous on `s`. -/
theorem holderClassOn_continuousOn {β L : ℝ} {s : Set ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L s) : ContinuousOn f s := by
  rw [mem_holderClassOn_iff] at hf
  rcases Nat.eq_zero_or_pos (strictFloor β) with hk | hk
  · have hr : 0 < (β - (strictFloor β : ℝ)).toNNReal :=
      Real.toNNReal_pos.mpr (sub_strictFloor_pos hβ)
    simpa only [hk, iteratedDerivWithin_zero] using hf.2.continuousOn hr
  · exact hf.1.continuousOn

/-! ### Forward differences and derivative interpolation on `[a, b]` -/

/-- `m`-th forward difference of `g` with step `h` at `x`. -/
def fwdDiff : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, g, x => g x
  | m + 1, h, g, x => fwdDiff m h g (x + h) - fwdDiff m h g x

@[simp]
theorem fwdDiff_zero (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : fwdDiff 0 h g x = g x := (rfl)

theorem fwdDiff_succ (m : ℕ) (h : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fwdDiff (m + 1) h g x = fwdDiff m h g (x + h) - fwdDiff m h g x := (rfl)

private lemma fwdDiff_succ_eq_fwdDiff_diff (m : ℕ) (h : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fwdDiff (m + 1) h g x = fwdDiff m h (fun t ↦ g (t + h) - g t) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [fwdDiff_succ, ih (x + h), ih x, fwdDiff_succ]

/-- Uniform bound `|fwdDiff m h g x| ≤ 2^m * M` from `|g| ≤ M` on `[a, b]`. -/
theorem abs_fwdDiff_le {m : ℕ} {h M : ℝ} {g : ℝ → ℝ} {a b x : ℝ}
    (hh : 0 ≤ h) (hax : a ≤ x) (hxb : x + (m : ℝ) * h ≤ b)
    (hM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    |fwdDiff m h g x| ≤ (2 : ℝ) ^ m * M := by
  induction m generalizing x with
  | zero =>
    simp only [fwdDiff_zero, pow_zero, one_mul]
    exact hM x ⟨hax, by simpa using hxb⟩
  | succ m ih =>
    rw [fwdDiff_succ]
    push_cast at hxb
    have hleft := ih (x := x + h) (by linarith) (by linarith)
    have hright := ih (x := x) hax (by linarith)
    calc
      |fwdDiff m h g (x + h) - fwdDiff m h g x|
          ≤ |fwdDiff m h g (x + h)| + |fwdDiff m h g x| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * M + (2 : ℝ) ^ m * M := add_le_add hleft hright
      _ = (2 : ℝ) ^ (m + 1) * M := by ring

open scoped Pointwise in
private lemma neg_Icc (a b : ℝ) : -(Icc (-b) (-a)) = Icc a b := by
  ext x
  simp only [Set.mem_neg, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma exists_fwdDiff_one_eq_derivWithin {a b x h : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) (hh : 0 < h) (hax : a ≤ x) (hxb : x + h ≤ b) :
    ∃ ξ ∈ Icc x (x + h), fwdDiff 1 h g x = h * iteratedDerivWithin 1 g (Icc a b) ξ := by
  have hxlt : x < x + h := lt_add_of_pos_right x hh
  have hc : ContinuousOn g (Icc x (x + h)) := hg.continuousOn.mono (Icc_subset_Icc hax hxb)
  have hd : ∀ t ∈ Ioo x (x + h), HasDerivAt g (iteratedDerivWithin 1 g (Icc a b) t) t := by
    intro t ht
    have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds (hax.trans_lt ht.1) (ht.2.trans_le hxb)
    simpa only [iteratedDerivWithin_zero, zero_add] using
      hg.hasDerivAt_iteratedDerivWithin (k := 0) (by norm_num) hmem
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
    (iteratedDerivWithin 1 g (Icc a b)) hxlt hc hd
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  rw [fwdDiff_succ, fwdDiff_zero, fwdDiff_zero, hslope, add_sub_cancel_left]
  field_simp [hh.ne']

/-- Forward-difference mean-value theorem: if `g` is `C^m` on `[a, b]` (`a < b`) and
`[x, x + m * h] ⊆ [a, b]` with `h > 0`, then `fwdDiff m h g x = h ^ m * g^{(m)}(ξ)` for some
`ξ ∈ [x, x + m * h]`. -/
theorem exists_fwdDiff_eq_iteratedDerivWithin {m : ℕ} {a b x h : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ m g (Icc a b)) (hh : 0 < h)
    (hax : a ≤ x) (hxb : x + (m : ℝ) * h ≤ b) :
    ∃ ξ ∈ Icc x (x + (m : ℝ) * h),
      fwdDiff m h g x = h ^ m * iteratedDerivWithin m g (Icc a b) ξ := by
  induction m generalizing a b x g with
  | zero => exact ⟨x, ⟨le_rfl, by simp⟩, by simp [iteratedDerivWithin_zero]⟩
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using exists_fwdDiff_one_eq_derivWithin (by simpa using hg) hh hax (by simpa using hxb)
    set g₁ : ℝ → ℝ := fun t ↦ g (t + h) - g t
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hxb_sub : x + (m : ℝ) * h ≤ b - h := by push_cast at hxb; linarith
    have hab_sub : a < b - h := by linarith [mul_pos hm_r hh]
    have hmaps : MapsTo (fun t ↦ t + h) (Icc a (b - h)) (Icc a b) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hg_m : ContDiffOn ℝ m g (Icc a b) := hg.of_le (by norm_cast; omega)
    have hg₁_cd : ContDiffOn ℝ m g₁ (Icc a (b - h)) :=
      (hg_m.comp (contDiffOn_id.add contDiffOn_const) hmaps).sub
        (hg_m.mono (Icc_subset_Icc_right (by linarith)))
    obtain ⟨η, hη, hη_eq⟩ := ih hab_sub hg₁_cd hax hxb_sub
    have hη_sub_ab : η ∈ Icc a (b - h) := ⟨hax.trans hη.1, hη.2.trans hxb_sub⟩
    have hderiv_g₁ : iteratedDerivWithin m g₁ (Icc a (b - h)) η =
        iteratedDerivWithin m g (Icc a b) (η + h) -
          iteratedDerivWithin m g (Icc a b) η := by
      have hu_sub : UniqueDiffOn ℝ (Icc a (b - h)) := uniqueDiffOn_Icc hab_sub
      have hu_ab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
      have hcd_shift : ContDiffWithinAt ℝ m (fun t ↦ g (t + h)) (Icc a (b - h)) η :=
        (hg_m.comp (contDiffOn_id.add contDiffOn_const) hmaps) η hη_sub_ab
      have hcd_base : ContDiffWithinAt ℝ m g (Icc a (b - h)) η :=
        (hg_m.mono (Icc_subset_Icc_right (by linarith))) η hη_sub_ab
      change iteratedDerivWithin m ((fun t ↦ g (t + h)) - g) (Icc a (b - h)) η = _
      rw [iteratedDerivWithin_sub hη_sub_ab hu_sub hcd_shift hcd_base]
      have h1 : iteratedDerivWithin m (fun t ↦ g (t + h)) (Icc a (b - h)) η =
          iteratedDerivWithin m g (Icc a b) (η + h) := by
        rw [iteratedDerivWithin_comp_add_const h, vadd_Icc, sub_add_cancel]
        exact iteratedDerivWithin_subset_eq (Icc_subset_Icc_left (by linarith))
          (uniqueDiffOn_Icc (by linarith)) hu_ab hg_m
          ⟨by linarith [hη_sub_ab.1], by linarith [hη_sub_ab.2]⟩
      have h2 : iteratedDerivWithin m g (Icc a (b - h)) η =
          iteratedDerivWithin m g (Icc a b) η :=
        iteratedDerivWithin_subset_eq (Icc_subset_Icc_right (by linarith))
          hu_sub hu_ab hg_m hη_sub_ab
      rw [h1, h2]
    have hη_sub : Icc η (η + h) ⊆ Icc a b :=
      Icc_subset_Icc (hax.trans hη.1) (by push_cast at hxb; linarith [hη.2])
    have hc_m : ContinuousOn (iteratedDerivWithin m g (Icc a b)) (Icc η (η + h)) :=
      (hg.continuousOn_iteratedDerivWithin (by norm_cast; omega)
        (uniqueDiffOn_Icc hab)).mono hη_sub
    have hd_m : ∀ t ∈ Ioo η (η + h),
        HasDerivAt (iteratedDerivWithin m g (Icc a b))
          (iteratedDerivWithin (m + 1) g (Icc a b) t) t := fun t ht ↦
      hg.hasDerivAt_iteratedDerivWithin (by norm_cast; omega)
        (Icc_mem_nhds ((hax.trans hη.1).trans_lt ht.1)
          (ht.2.trans_le (by push_cast at hxb; linarith [hη.2])))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (iteratedDerivWithin m g (Icc a b)) (iteratedDerivWithin (m + 1) g (Icc a b))
      (lt_add_of_pos_right η hh) hc_m hd_m
    refine ⟨ξ, ⟨hη.1.trans hξ.1.le, ?_⟩, ?_⟩
    · have hη_le : η ≤ x + (m : ℝ) * h := hη.2
      push_cast
      linarith [hξ.2]
    · rw [fwdDiff_succ_eq_fwdDiff_diff, hη_eq, hderiv_g₁, hslope, add_sub_cancel_left]
      field_simp [hh.ne']
      ring

/-- Recursive coefficient bound `interpBound m d` for descending derivative interpolation. -/
def interpBound (m : ℕ) : ℕ → ℝ
  | 0 => (2 : ℝ) ^ m + (m : ℝ)
  | d + 1 => (2 : ℝ) ^ m + (m : ℝ) * interpBound m d

@[simp]
theorem interpBound_zero (m : ℕ) : interpBound m 0 = (2 : ℝ) ^ m + (m : ℝ) := (rfl)

theorem interpBound_succ (m d : ℕ) :
    interpBound m (d + 1) = (2 : ℝ) ^ m + (m : ℝ) * interpBound m d := (rfl)

theorem interpBound_nonneg (m d : ℕ) : 0 ≤ interpBound m d := by
  induction d with
  | zero => rw [interpBound_zero]; positivity
  | succ d ih => rw [interpBound_succ]; positivity

theorem one_le_interpBound (m d : ℕ) : 1 ≤ interpBound m d := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  cases d with
  | zero => rw [interpBound_zero]; linarith [Nat.cast_nonneg (α := ℝ) m]
  | succ d =>
    rw [interpBound_succ]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [mul_nonneg hm_nn (interpBound_nonneg m d)]

theorem interpBound_le (m d : ℕ) (hd : d ≤ m) :
    interpBound m d ≤ (2 * ((m : ℝ) + 1)) ^ (m + 1) := by
  have hstep : ∀ d : ℕ, interpBound m d ≤ (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ d := by
    intro d
    induction d with
    | zero =>
      rw [interpBound_zero, pow_zero, mul_one, pow_succ']
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      linarith
    | succ d ih =>
      rw [interpBound_succ]
      have hpow1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ d :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ d := by
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
        calc
          (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := h2
          _ = (2 : ℝ) ^ (m + 1) * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ d := by gcongr
      calc
        (2 : ℝ) ^ m + (m : ℝ) * interpBound m d
            ≤ (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ d +
                (m : ℝ) * ((2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ d) := by gcongr
        _ = (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ (d + 1) := by ring
  calc
    interpBound m d ≤ (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ d := hstep d
    _ ≤ (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ (m + 1) := by
      gcongr
      · linarith [Nat.cast_nonneg (α := ℝ) m]
      · omega
    _ = (2 * ((m : ℝ) + 1)) ^ (m + 1) := (mul_pow 2 ((m : ℝ) + 1) (m + 1)).symm

private lemma natCast_rpow_le_natCast (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (m : ℝ) ^ r ≤ (m : ℝ) := by
  cases m with
  | zero => simp [Real.zero_rpow hr0.ne']
  | succ m =>
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm1 hr1

private lemma deriv_interp_base_left {m : ℕ} {a b h M L r y : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ m g (Icc a b))
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hL : 0 ≤ L) (hh : 0 < h) (hh_step : (m : ℝ) * h ≤ (b - a) / 2)
    (hhold : HolderOnWith L.toNNReal r.toNNReal (iteratedDerivWithin m g (Icc a b)) (Icc a b))
    (hM_nonneg : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |g t| ≤ M)
    (hya : a ≤ y) (hy_mid : y ≤ (a + b) / 2) :
    h ^ m * |iteratedDerivWithin m g (Icc a b) y| ≤
      interpBound m 0 * (M + L * h ^ ((m : ℝ) + r)) := by
  have hy_mem : y ∈ Icc a b := ⟨hya, by linarith⟩
  have hym : y + (m : ℝ) * h ≤ b := by linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_fwdDiff_eq_iteratedDerivWithin hab hg hh hya hym
  have hξ_mem : ξ ∈ Icc a b := ⟨hya.trans hξ.1, hξ.2.trans hym⟩
  have hξ_abs : h ^ m * |iteratedDerivWithin m g (Icc a b) ξ| ≤ (2 : ℝ) ^ m * M := by
    have h1 := abs_fwdDiff_le hh.le hya hym hM
    rwa [hξ_eq, abs_mul, abs_of_nonneg (pow_nonneg hh.le m)] at h1
  have hyξ : |y - ξ| ≤ (m : ℝ) * h := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ.1)]; linarith [hξ.2]
  have hdiff : |iteratedDerivWithin m g (Icc a b) y - iteratedDerivWithin m g (Icc a b) ξ| ≤
      L * ((m : ℝ) * h) ^ r :=
    (abs_sub_le_of_holderOnWith hL hr0.le hhold hy_mem hξ_mem).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hyξ hr0.le) hL)
  have hrpow : h ^ m * ((m : ℝ) * h) ^ r ≤ (m : ℝ) * h ^ ((m : ℝ) + r) := by
    rw [Real.mul_rpow (Nat.cast_nonneg m) hh.le, ← Real.rpow_natCast h m,
      show h ^ (m : ℝ) * ((m : ℝ) ^ r * h ^ r) = (m : ℝ) ^ r * h ^ ((m : ℝ) + r) by
        rw [mul_left_comm, ← Real.rpow_add hh]]
    exact mul_le_mul_of_nonneg_right (natCast_rpow_le_natCast m hr0 hr1) (Real.rpow_nonneg hh.le _)
  have hnonneg : 0 ≤ L * h ^ ((m : ℝ) + r) := mul_nonneg hL (Real.rpow_nonneg hh.le _)
  calc
    h ^ m * |iteratedDerivWithin m g (Icc a b) y|
        ≤ h ^ m * (|iteratedDerivWithin m g (Icc a b) ξ| +
            |iteratedDerivWithin m g (Icc a b) y - iteratedDerivWithin m g (Icc a b) ξ|) := by
          gcongr
          simpa [add_sub_cancel] using abs_add_le (iteratedDerivWithin m g (Icc a b) ξ)
            (iteratedDerivWithin m g (Icc a b) y - iteratedDerivWithin m g (Icc a b) ξ)
    _ ≤ (2 : ℝ) ^ m * M + L * ((m : ℝ) * h ^ ((m : ℝ) + r)) := by
          rw [mul_add]
          refine add_le_add hξ_abs ?_
          calc
            h ^ m * |iteratedDerivWithin m g (Icc a b) y -
                iteratedDerivWithin m g (Icc a b) ξ|
                ≤ h ^ m * (L * ((m : ℝ) * h) ^ r) :=
              mul_le_mul_of_nonneg_left hdiff (pow_nonneg hh.le m)
            _ = L * (h ^ m * ((m : ℝ) * h) ^ r) := by ring
            _ ≤ L * ((m : ℝ) * h ^ ((m : ℝ) + r)) := mul_le_mul_of_nonneg_left hrpow hL
    _ ≤ (2 : ℝ) ^ m * (M + L * h ^ ((m : ℝ) + r)) +
          (m : ℝ) * (M + L * h ^ ((m : ℝ) + r)) := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m, Nat.cast_nonneg (α := ℝ) m]
    _ = interpBound m 0 * (M + L * h ^ ((m : ℝ) + r)) := by rw [interpBound_zero]; ring

private lemma deriv_interp_step_left {m j : ℕ} {a b h M B L r y : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ m g (Icc a b)) (hj : j < m)
    (hh : 0 < h) (hh_step : (m : ℝ) * h ≤ (b - a) / 2)
    (hB_nonneg : 0 ≤ B)
    (hnext : ∀ z ∈ Icc a b,
      h ^ (j + 1) * |iteratedDerivWithin (j + 1) g (Icc a b) z| ≤
        B * (M + L * h ^ ((m : ℝ) + r)))
    (hL : 0 ≤ L) (hM_nonneg : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |g t| ≤ M)
    (hya : a ≤ y) (hy_mid : y ≤ (a + b) / 2) :
    h ^ j * |iteratedDerivWithin j g (Icc a b) y| ≤
      ((2 : ℝ) ^ m + (m : ℝ) * B) * (M + L * h ^ ((m : ℝ) + r)) := by
  have hy_mem : y ∈ Icc a b := ⟨hya, by linarith⟩
  have hjm : (j : ℝ) * h ≤ (b - a) / 2 := by
    have : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj.le; nlinarith
  have hyj : y + (j : ℝ) * h ≤ b := by linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ :=
    exists_fwdDiff_eq_iteratedDerivWithin hab (hg.of_le (by norm_cast; omega)) hh hya hyj
  have hξ_mem : ξ ∈ Icc a b := ⟨hya.trans hξ.1, hξ.2.trans hyj⟩
  have hξ_abs : h ^ j * |iteratedDerivWithin j g (Icc a b) ξ| ≤ (2 : ℝ) ^ j * M := by
    have hfwd := abs_fwdDiff_le hh.le hya hyj hM
    rwa [hξ_eq, abs_mul, abs_of_nonneg (pow_nonneg hh.le j)] at hfwd
  have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin j g (Icc a b)) (Icc a b) :=
    hg.differentiableOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc hab)
  have hbound_deriv : ∀ z ∈ Icc a b,
      ‖derivWithin (iteratedDerivWithin j g (Icc a b)) (Icc a b) z‖ ≤
        B * (M + L * h ^ ((m : ℝ) + r)) / h ^ (j + 1) := fun z hz ↦ by
    rw [← iteratedDerivWithin_succ, Real.norm_eq_abs, le_div_iff₀ (pow_pos hh (j + 1)), mul_comm]
    exact hnext z hz
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hdiff_on hbound_deriv
    hy_mem hξ_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (iteratedDerivWithin j g (Icc a b) ξ),
    abs_sub_comm ξ y] at hmvt
  have hLh_nonneg : 0 ≤ L * h ^ ((m : ℝ) + r) := mul_nonneg hL (Real.rpow_nonneg hh.le _)
  have hML : 0 ≤ M + L * h ^ ((m : ℝ) + r) := by linarith
  have hyξ : |y - ξ| ≤ (j : ℝ) * h := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ.1)]; linarith [hξ.2]
  have hdiff_j : h ^ j * |iteratedDerivWithin j g (Icc a b) y -
      iteratedDerivWithin j g (Icc a b) ξ| ≤ (j : ℝ) * B * (M + L * h ^ ((m : ℝ) + r)) := by
    have hdiv_nonneg : 0 ≤ B * (M + L * h ^ ((m : ℝ) + r)) / h ^ (j + 1) := by positivity
    calc
      h ^ j * |iteratedDerivWithin j g (Icc a b) y - iteratedDerivWithin j g (Icc a b) ξ|
          ≤ h ^ j * (B * (M + L * h ^ ((m : ℝ) + r)) / h ^ (j + 1) * |y - ξ|) := by gcongr
      _ ≤ h ^ j * (B * (M + L * h ^ ((m : ℝ) + r)) / h ^ (j + 1) * ((j : ℝ) * h)) := by gcongr
      _ = (j : ℝ) * B * (M + L * h ^ ((m : ℝ) + r)) := by
            have hne : h ≠ 0 := hh.ne'; rw [pow_succ]; field_simp
  have h2jm : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj.le
  have hjm_nat : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj.le
  calc
    h ^ j * |iteratedDerivWithin j g (Icc a b) y|
        ≤ h ^ j * (|iteratedDerivWithin j g (Icc a b) ξ| +
            |iteratedDerivWithin j g (Icc a b) y - iteratedDerivWithin j g (Icc a b) ξ|) := by
          gcongr
          simpa [add_sub_cancel] using abs_add_le (iteratedDerivWithin j g (Icc a b) ξ)
            (iteratedDerivWithin j g (Icc a b) y - iteratedDerivWithin j g (Icc a b) ξ)
    _ ≤ (2 : ℝ) ^ j * M + (j : ℝ) * B * (M + L * h ^ ((m : ℝ) + r)) := by
          rw [mul_add]; gcongr
    _ ≤ (2 : ℝ) ^ m * (M + L * h ^ ((m : ℝ) + r)) +
          (m : ℝ) * B * (M + L * h ^ ((m : ℝ) + r)) := by
          have hM_le : M ≤ M + L * h ^ ((m : ℝ) + r) := le_add_of_nonneg_right hLh_nonneg
          gcongr
    _ = ((2 : ℝ) ^ m + (m : ℝ) * B) * (M + L * h ^ ((m : ℝ) + r)) := by ring

private lemma deriv_interp_neg_transfer {m : ℕ} {a b L r : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Icc a b)) (hL : 0 ≤ L) (hr0 : 0 ≤ r)
    (hhold : HolderOnWith L.toNNReal r.toNNReal (iteratedDerivWithin m g (Icc a b)) (Icc a b)) :
    ContDiffOn ℝ m (fun t ↦ g (-t)) (Icc (-b) (-a)) ∧
      HolderOnWith L.toNNReal r.toNNReal
        (iteratedDerivWithin m (fun t ↦ g (-t)) (Icc (-b) (-a))) (Icc (-b) (-a)) ∧
      ∀ (j : ℕ) (z : ℝ), |iteratedDerivWithin j (fun t ↦ g (-t)) (Icc (-b) (-a)) z| =
        |iteratedDerivWithin j g (Icc a b) (-z)| := by
  have hmaps : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcd : ContDiffOn ℝ m (fun t ↦ g (-t)) (Icc (-b) (-a)) :=
    hg.comp contDiffOn_id.neg hmaps
  have hderiv : ∀ (j : ℕ) (z : ℝ),
      |iteratedDerivWithin j (fun t ↦ g (-t)) (Icc (-b) (-a)) z| =
        |iteratedDerivWithin j g (Icc a b) (-z)| := by
    intro j z
    rw [iteratedDerivWithin_comp_neg, neg_Icc, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  refine ⟨hcd, holderOnWith_of_abs_sub_le hL hr0 fun x hx y hy ↦ ?_, hderiv⟩
  have h1 : iteratedDerivWithin m (fun t ↦ g (-t)) (Icc (-b) (-a)) x =
      (-1 : ℝ) ^ m * iteratedDerivWithin m g (Icc a b) (-x) := by
    rw [iteratedDerivWithin_comp_neg, neg_Icc, smul_eq_mul]
  have h2 : iteratedDerivWithin m (fun t ↦ g (-t)) (Icc (-b) (-a)) y =
      (-1 : ℝ) ^ m * iteratedDerivWithin m g (Icc a b) (-y) := by
    rw [iteratedDerivWithin_comp_neg, neg_Icc, smul_eq_mul]
  have h0 : |iteratedDerivWithin m g (Icc a b) (-x) - iteratedDerivWithin m g (Icc a b) (-y)| ≤
      L * |x - y| ^ r :=
    (abs_sub_le_of_holderOnWith hL hr0 hhold (hmaps hx) (hmaps hy)).trans_eq
      (by rw [show (-x) - (-y) = -(x - y) by ring, abs_neg])
  calc
    |iteratedDerivWithin m (fun t ↦ g (-t)) (Icc (-b) (-a)) x -
        iteratedDerivWithin m (fun t ↦ g (-t)) (Icc (-b) (-a)) y|
        = |(-1 : ℝ) ^ m * (iteratedDerivWithin m g (Icc a b) (-x) -
            iteratedDerivWithin m g (Icc a b) (-y))| := by rw [h1, h2, ← mul_sub]
    _ = |iteratedDerivWithin m g (Icc a b) (-x) - iteratedDerivWithin m g (Icc a b) (-y)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ L * |x - y| ^ r := h0

/-- Forward-difference derivative interpolation on a closed interval `[a, b]` (`a < b`). -/
theorem deriv_interpolation_Icc {m : ℕ} {a b h M L r : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ m g (Icc a b))
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hL : 0 ≤ L)
    (hh : 0 < h) (hh_step : (m : ℝ) * h ≤ (b - a) / 2)
    (hhold : HolderOnWith L.toNNReal r.toNNReal (iteratedDerivWithin m g (Icc a b)) (Icc a b))
    (hM_nonneg : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    ∀ j ≤ m, ∀ y ∈ Icc a b,
      h ^ j * |iteratedDerivWithin j g (Icc a b) y| ≤
        interpBound m (m - j) * (M + L * h ^ ((m : ℝ) + r)) := by
  have hdesc : ∀ d : ℕ, d ≤ m → ∀ y ∈ Icc a b,
      h ^ (m - d) * |iteratedDerivWithin (m - d) g (Icc a b) y| ≤
        interpBound m d * (M + L * h ^ ((m : ℝ) + r)) := by
    intro d
    induction d with
    | zero =>
      intro _ y hy
      rw [Nat.sub_zero]
      rcases le_total y ((a + b) / 2) with hy_mid | hy_mid
      · exact deriv_interp_base_left hab hg hr0 hr1 hL hh hh_step hhold hM_nonneg hM hy.1 hy_mid
      · obtain ⟨hg_neg, hhold_neg, hderiv_neg⟩ := deriv_interp_neg_transfer hg hL hr0.le hhold
        have hM_neg : ∀ t ∈ Icc (-b) (-a), |g (-t)| ≤ M := fun t ht ↦
          hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hbound := deriv_interp_base_left (y := -y) (by linarith : -b < -a) hg_neg hr0 hr1 hL
          hh (by linarith) hhold_neg hM_nonneg hM_neg (by linarith [hy.2]) (by linarith)
        simpa only [hderiv_neg m (-y), neg_neg] using hbound
    | succ d ih =>
      intro hd y hy
      have hprev := ih (Nat.le_of_succ_le hd)
      have hj_lt : m - (d + 1) < m := by omega
      have hsucc_eq : m - (d + 1) + 1 = m - d := by omega
      have hnext : ∀ z ∈ Icc a b,
          h ^ (m - (d + 1) + 1) * |iteratedDerivWithin (m - (d + 1) + 1) g (Icc a b) z| ≤
            interpBound m d * (M + L * h ^ ((m : ℝ) + r)) := by
        simpa only [hsucc_eq] using hprev
      rw [interpBound_succ]
      rcases le_total y ((a + b) / 2) with hy_mid | hy_mid
      · exact deriv_interp_step_left hab hg hj_lt hh hh_step (interpBound_nonneg m d) hnext
          hL hM_nonneg hM hy.1 hy_mid
      · obtain ⟨hg_neg, hhold_neg, hderiv_neg⟩ := deriv_interp_neg_transfer hg hL hr0.le hhold
        have hM_neg : ∀ t ∈ Icc (-b) (-a), |g (-t)| ≤ M := fun t ht ↦
          hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hnext_neg : ∀ z ∈ Icc (-b) (-a),
            h ^ (m - (d + 1) + 1) *
              |iteratedDerivWithin (m - (d + 1) + 1) (fun t ↦ g (-t)) (Icc (-b) (-a)) z| ≤
              interpBound m d * (M + L * h ^ ((m : ℝ) + r)) := fun z hz ↦ by
          rw [hderiv_neg]; exact hnext (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
        have hbound := deriv_interp_step_left (y := -y) (by linarith : -b < -a) hg_neg hj_lt hh
          (by linarith) (interpBound_nonneg m d) hnext_neg hL hM_nonneg hM_neg
          (by linarith [hy.2]) (by linarith)
        simpa only [hderiv_neg (m - (d + 1)) (-y), neg_neg] using hbound
  intro j hj y hy
  simpa only [Nat.sub_sub_self hj] using hdesc (m - j) (Nat.sub_le m j) y hy

/-! ### Lemma 4.5: Uniform supremum bound for Hölder densities -/

/-- Explicit positive continuous constant `C(β, L)` for the supremum bound of Hölder densities
on `[0, 1]`. -/
def holderDensitySupConst (β L : ℝ) : ℝ :=
  √(2 * (2 * (β + 2)) ^ (β + 2) * max (2 * (β + 2)) (L ^ (1 / (β + 1))))

theorem holderDensitySupConst_def (β L : ℝ) :
    holderDensitySupConst β L =
      √(2 * (2 * (β + 2)) ^ (β + 2) * max (2 * (β + 2)) (L ^ (1 / (β + 1)))) := (rfl)

/-- Positivity of `holderDensitySupConst β L` for `β > 0`. -/
theorem holderDensitySupConst_pos {β L : ℝ} (hβ : 0 < β) :
    0 < holderDensitySupConst β L := by
  rw [holderDensitySupConst_def, Real.sqrt_pos]
  have h1 : 0 < 2 * (β + 2) := by linarith
  have h2 : 0 < (2 * (β + 2)) ^ (β + 2) := Real.rpow_pos_of_pos h1 _
  have h3 : 0 < max (2 * (β + 2)) (L ^ (1 / (β + 1))) := lt_max_of_lt_left h1
  positivity

/-- Continuity of `holderDensitySupConst` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_holderDensitySupConst :
    ContinuousOn (fun p : ℝ × ℝ ↦ holderDensitySupConst p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  simp_rw [holderDensitySupConst_def]
  refine ContinuousOn.sqrt (ContinuousOn.mul (continuousOn_const.mul ?_) ?_)
  · exact ContinuousOn.rpow (continuousOn_const.mul (continuousOn_fst.add continuousOn_const))
      (continuousOn_fst.add continuousOn_const) fun p hp ↦
        Or.inl (by have h1 : 0 < p.1 := hp.1; linarith)
  · refine continuous_max.comp_continuousOn ((continuousOn_const.mul
      (continuousOn_fst.add continuousOn_const)).prodMk ?_)
    exact ContinuousOn.rpow continuousOn_snd
      (continuousOn_const.div (continuousOn_fst.add continuousOn_const) fun p hp ↦
        by have h1 : 0 < p.1 := hp.1; linarith) fun p hp ↦ Or.inl hp.2.ne'

private lemma isValidVolatility_unitL2Sq_pos {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) :
    0 < unitL2Sq σ := by
  rw [isValidVolatility_iff] at hσ
  rw [unitL2Sq_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun s ↦ sq_nonneg (σ s)) hσ.2.2).2 ?_
  have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (fun s ↦ (σ s) ^ 2) ∩ Ioc (0 : ℝ) 1 := fun s hs ↦
    ⟨ne_of_gt (sq_pos_of_pos (hσ.2.1 s (Ioc_subset_Icc_self hs))), hs⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma antideriv_contDiffOn_and_deriv {β L : ℝ} (hβ : 0 < β) {p : ℝ → ℝ}
    (hp : p ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) :
    let P : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, p s
    let k := strictFloor β
    ContDiffOn ℝ (k + 1) P (Icc (0 : ℝ) 1) ∧
      EqOn (iteratedDerivWithin 1 P (Icc (0 : ℝ) 1)) p (Icc (0 : ℝ) 1) ∧
      EqOn (iteratedDerivWithin (k + 1) P (Icc (0 : ℝ) 1))
        (iteratedDerivWithin k p (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
  intro P k
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := holderClassOn_continuousOn hβ hp
  rw [mem_holderClassOn_iff] at hp
  have hp_cd : ContDiffOn ℝ k p (Icc (0 : ℝ) 1) := hp.1
  let p_ext : ℝ → ℝ := fun x ↦ p (Set.projIcc 0 1 zero_le_one x)
  have hp_ext_cont : Continuous p_ext := hp_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (Set.projIcc 0 1 zero_le_one x).2
  let P_ext : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, p_ext s
  have hP_eq : EqOn P P_ext (Icc (0 : ℝ) 1) := fun u hu ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hu.1] at hs; exact ⟨hs.1, hs.2.trans hu.2⟩
      simp only [p_ext, Set.projIcc_of_mem zero_le_one hs01]
  have hP_cont : ContinuousOn P (Icc (0 : ℝ) 1) :=
    (intervalIntegral.differentiable_integral_of_continuous
      hp_ext_cont).continuous.continuousOn.congr hP_eq
  have hP_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt P (p x) x := fun x hx ↦ by
    have h_ext : HasDerivAt P_ext (p_ext x) x :=
      (hp_ext_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hev : P_ext =ᶠ[𝓝 x] P := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
      exact (hP_eq (Ioo_subset_Icc_self hu)).symm
    have hpx : p_ext x = p x := by
      simp only [p_ext, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
    rw [hpx] at h_ext
    exact h_ext.congr_of_eventuallyEq hev.symm
  let J : ℕ → ℝ → ℝ
    | 0 => P
    | j + 1 => iteratedDerivWithin j p (Icc (0 : ℝ) 1)
  have hc : ∀ j ≤ k + 1, ContinuousOn (J j) (Icc (0 : ℝ) 1) := by
    intro j hj
    cases j with
    | zero => exact hP_cont
    | succ j =>
      exact hp_cd.continuousOn_iteratedDerivWithin (by norm_cast; omega)
        (uniqueDiffOn_Icc zero_lt_one)
  have hd : ∀ j < k + 1, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (J j) (J (j + 1) x) x := by
    intro j hj x hx
    cases j with
    | zero => simpa only [J, iteratedDerivWithin_zero] using hP_deriv x hx
    | succ j =>
      exact hp_cd.hasDerivAt_iteratedDerivWithin (by norm_cast; omega) (Icc_mem_nhds hx.1 hx.2)
  exact ⟨TauCeti.contDiffOn_Icc_of_continuous_jet (n := k + 1) (eqOn_refl _ _) hc hd,
    by simpa only [J, iteratedDerivWithin_zero] using
      TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one
        (n := k + 1) (eqOn_refl _ _) hc hd (j := 1) (by omega),
    TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one
      (n := k + 1) (eqOn_refl _ _) hc hd (j := k + 1) le_rfl⟩

private lemma holder_prob_density_sup_le {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) {p : ℝ → ℝ}
    (hp_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x)
    (hp_int : ∫ x in Ioc (0 : ℝ) 1, p x = 1)
    (hp : p ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ (holderDensitySupConst β L) ^ 2 := by
  set k := strictFloor β
  set P : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, p s
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := holderClassOn_continuousOn hβ hp
  have hP_bound : ∀ x ∈ Icc (0 : ℝ) 1, |P x| ≤ 1 := fun x hx ↦ by
    have hi1 : IntervalIntegrable p volume 0 x :=
      (hp_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have hi2 : IntervalIntegrable p volume x 1 :=
      (hp_cont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
    have hP_nonneg : 0 ≤ P x :=
      intervalIntegral.integral_nonneg hx.1 fun s hs ↦ hp_nonneg s ⟨hs.1, hs.2.trans hx.2⟩
    have hP_rem : 0 ≤ ∫ s in x..1, p s :=
      intervalIntegral.integral_nonneg hx.2 fun s hs ↦ hp_nonneg s ⟨hx.1.trans hs.1, hs.2⟩
    have hP_one : P 1 = 1 := by
      simpa only [P, intervalIntegral.integral_of_le zero_le_one] using hp_int
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    change P x + ∫ s in x..1, p s = P 1 at hadd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hP_cd, hP_d1, hP_dk1⟩ := antideriv_contDiffOn_and_deriv hβ hp
  rw [mem_holderClassOn_iff] at hp
  have hhold_P : HolderOnWith L.toNNReal (β - (k : ℝ)).toNNReal
      (iteratedDerivWithin (k + 1) P (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    holderOnWith_congr hP_dk1.symm hp.2
  set h := min (1 / (2 * (β + 2))) (L ^ (-1 / (β + 1)))
  have hh_pos : 0 < h := lt_min (by positivity) (Real.rpow_pos_of_pos hL _)
  have hk_lt : (k : ℝ) < β := strictFloor_lt hβ
  have hh_step : ((k + 1 : ℕ) : ℝ) * h ≤ (1 - 0) / 2 := by
    have h1 : h ≤ 1 / (2 * (β + 2)) := min_le_left _ _
    have h3 : ((k + 1 : ℕ) : ℝ) * (1 / (2 * (β + 2))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; push_cast; linarith
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (by linarith)
  have hLh : L * h ^ (β + 1) ≤ 1 := by
    have h2 : h ^ (β + 1) ≤ (L ^ (-1 / (β + 1))) ^ (β + 1) :=
      Real.rpow_le_rpow hh_pos.le (min_le_right _ _) (by linarith)
    have h3 : (L ^ (-1 / (β + 1))) ^ (β + 1) = L⁻¹ := by
      rw [← Real.rpow_mul hL.le]
      have hne : β + 1 ≠ 0 := by linarith
      rw [show (-1 / (β + 1)) * (β + 1) = -1 by field_simp, Real.rpow_neg_one]
    calc
      L * h ^ (β + 1) ≤ L * L⁻¹ := by gcongr; exact h2.trans_eq h3
      _ = 1 := mul_inv_cancel₀ hL.ne'
  have h_interp := deriv_interpolation_Icc (m := k + 1) zero_lt_one hP_cd
    (sub_strictFloor_pos hβ) (sub_strictFloor_le_one hβ) hL.le hh_pos hh_step hhold_P
    zero_le_one hP_bound 1 (by omega)
  intro x hx
  have hexp : ((k + 1 : ℕ) : ℝ) + (β - (k : ℝ)) = β + 1 := by push_cast; ring
  have h1 := h_interp x hx
  rw [hexp, pow_one, hP_d1 hx, abs_of_nonneg (hp_nonneg x hx)] at h1
  have hC : interpBound (k + 1) (k + 1 - 1) ≤ (2 * (β + 2)) ^ (β + 2) := by
    have hC1 : interpBound (k + 1) (k + 1 - 1) ≤ (2 * ((k + 1 : ℝ) + 1)) ^ (k + 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        interpBound_le (k + 1) (k + 1 - 1) (Nat.sub_le _ _)
    have hpow : (2 * ((k + 1 : ℝ) + 1)) ^ (k + 2) ≤ (2 * (β + 2)) ^ (k + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hrpow2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * (β + 2))
      (by push_cast; linarith : ((k + 2 : ℕ) : ℝ) ≤ β + 2)
    rw [Real.rpow_natCast] at hrpow2
    exact hC1.trans (hpow.trans hrpow2)
  have h2 : p x * h ≤ 2 * (2 * (β + 2)) ^ (β + 2) := by
    have hsum : 1 + L * h ^ (β + 1) ≤ 2 := by linarith
    calc
      p x * h = h * p x := mul_comm _ _
      _ ≤ interpBound (k + 1) (k + 1 - 1) * (1 + L * h ^ (β + 1)) := h1
      _ ≤ (2 * (β + 2)) ^ (β + 2) * 2 := mul_le_mul hC hsum (by positivity) (by positivity)
      _ = 2 * (2 * (β + 2)) ^ (β + 2) := by ring
  have hh_inv : h⁻¹ = max (2 * (β + 2)) (L ^ (1 / (β + 1))) := by
    have h1a : 0 < 1 / (2 * (β + 2)) := by positivity
    have h1b : 0 < L ^ (-1 / (β + 1)) := Real.rpow_pos_of_pos hL _
    rcases le_total (1 / (2 * (β + 2))) (L ^ (-1 / (β + 1))) with hle | hle
    · have hmax : L ^ (1 / (β + 1)) ≤ 2 * (β + 2) := by
        have hinv := inv_anti₀ h1a hle
        rw [one_div, inv_inv, ← Real.rpow_neg hL.le] at hinv
        simpa only [neg_div, neg_neg] using hinv
      dsimp only [h]
      rw [min_eq_left hle, max_eq_left hmax, one_div, inv_inv]
    · have hmax : 2 * (β + 2) ≤ L ^ (1 / (β + 1)) := by
        have hinv := inv_anti₀ h1b hle
        rw [one_div, inv_inv, ← Real.rpow_neg hL.le] at hinv
        simpa only [neg_div, neg_neg] using hinv
      dsimp only [h]
      rw [min_eq_right hle, max_eq_right hmax, ← Real.rpow_neg hL.le]
      simp only [neg_div, neg_neg]
  have hsq : (holderDensitySupConst β L) ^ 2 =
      2 * (2 * (β + 2)) ^ (β + 2) * max (2 * (β + 2)) (L ^ (1 / (β + 1))) := by
    rw [holderDensitySupConst_def]
    refine Real.sq_sqrt ?_
    have h1 : 0 ≤ 2 * (β + 2) := by linarith
    have h2 : 0 ≤ (2 * (β + 2)) ^ (β + 2) := Real.rpow_nonneg h1 _
    have h3 : 0 ≤ max (2 * (β + 2)) (L ^ (1 / (β + 1))) := le_max_of_le_left h1
    positivity
  rw [hsq, ← hh_inv, mul_comm (2 * (2 * (β + 2)) ^ (β + 2)) h⁻¹]
  rw [← le_div_iff₀ hh_pos] at h2
  simpa only [div_eq_inv_mul] using h2

/-- Lemma 4.5 (`\label{lemma:Hölder_density_sup_bounded}`): any function `f` on `[0, 1]` with
`0 < unitL2Sq f` and `f^2 / unitL2Sq f ∈ HolderClassOn β L (Icc 0 1)` satisfies
`|f x| ≤ holderDensitySupConst β L * √(unitL2Sq f)` for all `x ∈ [0, 1]`. -/
theorem holder_density_sup_le {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) {f : ℝ → ℝ}
    (hnorm : 0 < unitL2Sq f)
    (hp : (fun s ↦ (f s) ^ 2 / unitL2Sq f) ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ holderDensitySupConst β L * √(unitL2Sq f) := by
  let p : ℝ → ℝ := fun s ↦ (f s) ^ 2 / unitL2Sq f
  have hp_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ p s := fun s _ ↦ div_nonneg (sq_nonneg _) hnorm.le
  have hp_int : ∫ s in Ioc (0 : ℝ) 1, p s = 1 := by
    change ∫ s in Ioc (0 : ℝ) 1, (f s) ^ 2 / unitL2Sq f = 1
    rw [integral_div, ← unitL2Sq_def, div_self hnorm.ne']
  have hp_bound := holder_prob_density_sup_le hβ hL hp_nonneg hp_int hp
  intro x hx
  have h1 := hp_bound x hx
  rw [div_le_iff₀ hnorm] at h1
  have h2 : (f x) ^ 2 ≤ (holderDensitySupConst β L * √(unitL2Sq f)) ^ 2 := by
    calc
      (f x) ^ 2 ≤ (holderDensitySupConst β L) ^ 2 * unitL2Sq f := h1
      _ = (holderDensitySupConst β L) ^ 2 * (√(unitL2Sq f)) ^ 2 := by
        rw [Real.sq_sqrt hnorm.le]
      _ = (holderDensitySupConst β L * √(unitL2Sq f)) ^ 2 := by ring
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq
      (mul_nonneg (holderDensitySupConst_pos hβ).le (Real.sqrt_nonneg _)))

/-- Corollary of Lemma 4.5 for valid volatility functions `σ`. -/
theorem holder_density_sup_le_of_isValidVolatility {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    (hp : (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1, |σ x| ≤ holderDensitySupConst β L * √(unitL2Sq σ) :=
  holder_density_sup_le hβ hL (isValidVolatility_unitL2Sq_pos hσ) hp

/-- Corollary of Lemma 4.5 when `f^2 / unitL2Sq f ∈ HolderClass β L`. -/
theorem holder_density_sup_le_of_holderClass {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hnorm : 0 < unitL2Sq f)
    (hp : (fun s ↦ (f s) ^ 2 / unitL2Sq f) ∈ HolderClass β L) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ holderDensitySupConst β L * √(unitL2Sq f) :=
  holder_density_sup_le hβ hL hnorm (holderClass_subset_holderClassOn_Icc zero_lt_one hp)

/-! ### Rohde's interval lemmas (Lemmas 4.1 and 4.2) -/

/-- Explicit continuous positive width constant `c(a, M, β, L)` for Rohde's interval bounds on
`[-a, a]` when `|f(x^*)| ≤ M`. -/
def rohdeIntervalConst (a M β L : ℝ) : ℝ :=
  min ((2 * L) ^ (-1 / β))
    (1 / (8 * (2 * (β + 1)) ^ (β + 1) * max (L ^ (1 / β)) (M ^ (1 / β) * (β + 1) / a)))

theorem rohdeIntervalConst_def (a M β L : ℝ) :
    rohdeIntervalConst a M β L =
      min ((2 * L) ^ (-1 / β))
        (1 / (8 * (2 * (β + 1)) ^ (β + 1) * max (L ^ (1 / β)) (M ^ (1 / β) * (β + 1) / a))) :=
  (rfl)

/-- Explicit continuous positive constant `c(a, β, L)` for Lemma 4.2 (`M = 1`). -/
def rohdeLowerWidthConst (a β L : ℝ) : ℝ :=
  rohdeIntervalConst a 1 β L

theorem rohdeLowerWidthConst_def (a β L : ℝ) :
    rohdeLowerWidthConst a β L = rohdeIntervalConst a 1 β L := (rfl)

/-- Positivity of `rohdeIntervalConst a M β L` for `a, M, β, L > 0`. -/
theorem rohdeIntervalConst_pos {a M β L : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L) :
    0 < rohdeIntervalConst a M β L := by
  rw [rohdeIntervalConst_def, lt_min_iff]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  have h1 : 0 < (2 * (β + 1)) ^ (β + 1) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < M ^ (1 / β) := Real.rpow_pos_of_pos hM _
  have h4 : 0 < max (L ^ (1 / β)) (M ^ (1 / β) * (β + 1) / a) :=
    lt_max_of_lt_right (div_pos (mul_pos h3 (by linarith)) ha)
  positivity

/-- Positivity of `rohdeLowerWidthConst a β L` for `a, β, L > 0`. -/
theorem rohdeLowerWidthConst_pos {a β L : ℝ} (ha : 0 < a) (hβ : 0 < β) (hL : 0 < L) :
    0 < rohdeLowerWidthConst a β L :=
  rohdeIntervalConst_pos ha zero_lt_one hβ hL

/-- Joint continuity of `rohdeIntervalConst a M β L` in `(M, β, L)` on `(0, ∞)^3` for `a > 0`. -/
theorem continuousOn_rohdeIntervalConst_joint {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ rohdeIntervalConst a p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
  simp_rw [rohdeIntervalConst_def]
  have hβ_pos : ∀ p ∈ (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))), p.2.1 ≠ 0 :=
    fun _ hp ↦ hp.2.1.ne'
  refine continuous_min.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · exact ContinuousOn.rpow (continuousOn_const.mul continuousOn_snd.snd)
      (continuousOn_const.div continuousOn_snd.fst hβ_pos)
      fun p hp ↦ Or.inl (by have h22 : 0 < p.2.2 := hp.2.2; linarith)
  · refine continuousOn_const.div ?_ fun p hp ↦ ?_
    · refine (continuousOn_const.mul ?_).mul ?_
      · exact ContinuousOn.rpow
          (continuousOn_const.mul (continuousOn_snd.fst.add continuousOn_const))
          (continuousOn_snd.fst.add continuousOn_const) fun p hp ↦
            Or.inl (by have h21 : 0 < p.2.1 := hp.2.1; linarith)
      · refine continuous_max.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
        · exact ContinuousOn.rpow continuousOn_snd.snd
            (continuousOn_const.div continuousOn_snd.fst hβ_pos)
            fun p hp ↦ Or.inl hp.2.2.ne'
        · refine (ContinuousOn.mul ?_ (continuousOn_snd.fst.add continuousOn_const)).div
            continuousOn_const fun _ _ ↦ ha.ne'
          exact ContinuousOn.rpow continuousOn_fst
            (continuousOn_const.div continuousOn_snd.fst hβ_pos)
            fun p hp ↦ Or.inl hp.1.ne'
    · have h21 : 0 < p.2.1 := hp.2.1
      have h1 : 0 < (2 * (p.2.1 + 1)) ^ (p.2.1 + 1) :=
        Real.rpow_pos_of_pos (by linarith) _
      have h2 : 0 < p.2.2 ^ (1 / p.2.1) := Real.rpow_pos_of_pos hp.2.2 _
      have h3 : 0 < max (p.2.2 ^ (1 / p.2.1)) (p.1 ^ (1 / p.2.1) * (p.2.1 + 1) / a) :=
        lt_max_of_lt_left h2
      positivity

/-- Continuity of `rohdeIntervalConst a M β L` in `(β, L)` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_rohdeIntervalConst {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rohdeIntervalConst a M p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
  (continuousOn_rohdeIntervalConst_joint ha).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hM, hp⟩

/-- Continuity of `rohdeLowerWidthConst a β L` in `(β, L)` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_rohdeLowerWidthConst {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rohdeLowerWidthConst a p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  simpa only [rohdeLowerWidthConst_def] using continuousOn_rohdeIntervalConst ha zero_lt_one

private lemma inv_factorial_succ_le_half_pow (j : ℕ) :
    (((j + 1)! : ℝ)⁻¹) ≤ (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ']
    have h1 : (((j + 2 : ℕ) : ℝ)⁻¹) ≤ (1 / 2 : ℝ) := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      norm_cast; omega
    exact mul_le_mul h1 ih (by positivity) (by norm_num)

private lemma sum_inv_factorial_succ_le (k : ℕ) :
    (∑ j ∈ Finset.range k, (((j + 1)! : ℝ)⁻¹)) ≤ 2 := by
  have h1 : (∑ j ∈ Finset.range k, (((j + 1)! : ℝ)⁻¹)) ≤
      ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ ↦ inv_factorial_succ_le_half_pow j
  have h2 : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
    rw [show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) by ring]
    linarith
  exact h1.trans h2

private lemma taylor_diff_le_of_deriv_bound {k : ℕ} {a b C xStar x ρ θ : ℝ}
    {f : ℝ → ℝ} (hk : 1 ≤ k) (hab : a < b) (hf : ContDiffOn ℝ k f (Icc a b))
    (hxStar : xStar ∈ Icc a b) (hx : x ∈ Icc a b) (hne : xStar ≠ x)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hderiv : ∀ j ≤ k, ∀ z ∈ Icc a b,
      |x - xStar| ^ j * |iteratedDerivWithin j f (Icc a b) z| ≤ θ ^ j * (2 * C * ρ)) :
    |f x - f xStar| ≤ 2 * θ * (2 * C * ρ) := by
  have hsub : uIcc xStar x ⊆ Icc a b := uIcc_subset_Icc hxStar hx
  have hu_ab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hu_sub : UniqueDiffOn ℝ (uIcc xStar x) := uniqueDiffOn_uIcc hne
  have hk_lt : k - 1 < k := by omega
  have hf_sub : ContDiffOn ℝ (k - 1) f (uIcc xStar x) :=
    (hf.mono hsub).of_le (Nat.cast_le.mpr (Nat.sub_le k 1))
  have hf_diff : DifferentiableOn ℝ
      (iteratedDerivWithin (k - 1) f (uIcc xStar x)) (uIoo xStar x) :=
    ((hf.mono hsub).differentiableOn_iteratedDerivWithin (by exact_mod_cast hk_lt) hu_sub).mono
      Ioo_subset_Icc_self
  obtain ⟨ξ, hξ_oo, hrem⟩ := taylor_mean_remainder_lagrange hne hf_sub hf_diff
  have hξ_ab : ξ ∈ Icc a b := hsub (Ioo_subset_Icc_self hξ_oo)
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq] at hrem
  have htaylor : taylorWithinEval f (k - 1) (uIcc xStar x) xStar x =
      f xStar + ∑ j ∈ Finset.range (k - 1),
        (((j + 1)! : ℝ)⁻¹ * (x - xStar) ^ (j + 1)) *
          iteratedDerivWithin (j + 1) f (Icc a b) xStar := by
    rw [taylor_within_apply, ← hk_eq, Finset.sum_range_succ']
    have h0 : (((0 : ℕ)! : ℝ)⁻¹ * (x - xStar) ^ 0) •
        iteratedDerivWithin 0 f (uIcc xStar x) xStar = f xStar := by
      simp [iteratedDerivWithin_zero]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    rw [iteratedDerivWithin_subset_eq hsub hu_sub hu_ab
      (hf.of_le (Nat.cast_le.mpr (by omega))) left_mem_uIcc, smul_eq_mul]
  have heq_k : iteratedDerivWithin k f (uIcc xStar x) ξ =
      iteratedDerivWithin k f (Icc a b) ξ :=
    iteratedDerivWithin_subset_eq hsub hu_sub hu_ab hf (Ioo_subset_Icc_self hξ_oo)
  have hfx : f x - f xStar =
      (∑ j ∈ Finset.range (k - 1),
        (((j + 1)! : ℝ)⁻¹ * (x - xStar) ^ (j + 1)) *
          iteratedDerivWithin (j + 1) f (Icc a b) xStar) +
      iteratedDerivWithin k f (Icc a b) ξ * (x - xStar) ^ k / (k ! : ℝ) := by
    rw [← heq_k, ← hrem, htaylor]; ring
  have hterm : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ z ∈ Icc a b,
      ((m ! : ℝ)⁻¹) * (|x - xStar| ^ m * |iteratedDerivWithin m f (Icc a b) z|) ≤
        ((m ! : ℝ)⁻¹) * (θ * (2 * C * ρ)) := fun m hm1 hmk z hz ↦ by
    have hθm : θ ^ m ≤ θ := by simpa only [pow_one] using pow_le_pow_of_le_one hθ0 hθ1 hm1
    exact mul_le_mul_of_nonneg_left ((hderiv m hmk z hz).trans
      (mul_le_mul_of_nonneg_right hθm (by positivity))) (by positivity)
  have hsum_le : |∑ j ∈ Finset.range (k - 1),
      (((j + 1)! : ℝ)⁻¹ * (x - xStar) ^ (j + 1)) *
        iteratedDerivWithin (j + 1) f (Icc a b) xStar| ≤
      (∑ j ∈ Finset.range (k - 1), (((j + 1)! : ℝ)⁻¹)) * (θ * (2 * C * ρ)) := by
    calc
      |∑ j ∈ Finset.range (k - 1),
          (((j + 1)! : ℝ)⁻¹ * (x - xStar) ^ (j + 1)) *
            iteratedDerivWithin (j + 1) f (Icc a b) xStar|
          ≤ ∑ j ∈ Finset.range (k - 1),
            (((j + 1)! : ℝ)⁻¹) * (|x - xStar| ^ (j + 1) *
              |iteratedDerivWithin (j + 1) f (Icc a b) xStar|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, mul_assoc]
      _ ≤ (∑ j ∈ Finset.range (k - 1), (((j + 1)! : ℝ)⁻¹)) * (θ * (2 * C * ρ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j hj ↦
            hterm (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega) xStar hxStar
  have hrem_le : |iteratedDerivWithin k f (Icc a b) ξ * (x - xStar) ^ k / (k ! : ℝ)| ≤
      ((k ! : ℝ)⁻¹) * (θ * (2 * C * ρ)) := by
    have hk_inv_nn : 0 ≤ ((k ! : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [div_eq_inv_mul, abs_mul, abs_of_nonneg hk_inv_nn,
      abs_mul, abs_pow, mul_comm |iteratedDerivWithin k f (Icc a b) ξ|]
    exact hterm k hk le_rfl ξ hξ_ab
  calc
    |f x - f xStar|
        ≤ |∑ j ∈ Finset.range (k - 1),
            (((j + 1)! : ℝ)⁻¹ * (x - xStar) ^ (j + 1)) *
              iteratedDerivWithin (j + 1) f (Icc a b) xStar| +
          |iteratedDerivWithin k f (Icc a b) ξ * (x - xStar) ^ k / (k ! : ℝ)| := by
          rw [hfx]; exact abs_add_le _ _
    _ ≤ ((∑ j ∈ Finset.range (k - 1), (((j + 1)! : ℝ)⁻¹)) + ((k ! : ℝ)⁻¹)) *
          (θ * (2 * C * ρ)) := by linarith
    _ = (∑ j ∈ Finset.range k, (((j + 1)! : ℝ)⁻¹)) * (θ * (2 * C * ρ)) := by
          congr 1; conv_rhs => rw [← hk_eq, Finset.sum_range_succ, hk_eq]
    _ ≤ 2 * (θ * (2 * C * ρ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_factorial_succ_le k) (by positivity)
    _ = 2 * θ * (2 * C * ρ) := by ring

/-- Generalization of Lemma 4.2 to an arbitrary supremum bound `|f(x^*)| ≤ M`. -/
theorem rohde2_of_le {a M β L : ℝ} (ha : 0 < a) (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L (Icc (-a) a)) {xStar : ℝ}
    (hxStar : xStar ∈ Icc (-a) a) (hmax : ∀ t ∈ Icc (-a) a, |f t| ≤ |f xStar|)
    (hle : |f xStar| ≤ M) :
    ∀ x ∈ Icc (-a) a ∩
        Icc (xStar - rohdeIntervalConst a M β L * |f xStar| ^ (1 / β))
          (xStar + rohdeIntervalConst a M β L * |f xStar| ^ (1 / β)),
      (1 / 2 : ℝ) * |f xStar| ≤ |f x| := by
  rcases eq_or_lt_of_le (abs_nonneg (f xStar)) with hzero | hpos
  · intro x _; rw [← hzero, mul_zero]; exact abs_nonneg _
  set ρ := |f xStar|
  set c := rohdeIntervalConst a M β L
  have hc_pos : 0 < c := rohdeIntervalConst_pos ha hM hβ hL
  intro x ⟨hx_ab, hx_ball⟩
  have hdx : |x - xStar| ≤ c * ρ ^ (1 / β) :=
    abs_le.mpr ⟨by linarith [hx_ball.1], by linarith [hx_ball.2]⟩
  suffices hdiff : |f x - f xStar| ≤ (1 / 2 : ℝ) * ρ by
    have htri := abs_sub_abs_le_abs_sub (f xStar) (f x)
    rw [abs_sub_comm (f xStar) (f x)] at htri
    linarith
  rw [mem_holderClassOn_iff] at hf
  set k := strictFloor β
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have hhold : HolderOnWith L.toNNReal β.toNNReal f (Icc (-a) a) := by
      have h2 := hf.2
      rwa [hk, Nat.cast_zero, sub_zero, iteratedDerivWithin_zero] at h2
    have hfdiff := abs_sub_le_of_holderOnWith hL.le hβ.le hhold hx_ab hxStar
    have hcβ : c ^ β ≤ (2 * L)⁻¹ := by
      refine (Real.rpow_le_rpow hc_pos.le (min_le_left _ _) hβ.le).trans_eq ?_
      rw [← Real.rpow_mul (by linarith), show (-1 / β) * β = -1 by field_simp [hβ.ne'],
        Real.rpow_neg_one]
    have hdxβ : |x - xStar| ^ β ≤ c ^ β * ρ := by
      refine (Real.rpow_le_rpow (abs_nonneg _) hdx hβ.le).trans_eq ?_
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
        one_div_mul_cancel hβ.ne', Real.rpow_one]
    calc
      |f x - f xStar| ≤ L * |x - xStar| ^ β := hfdiff
      _ ≤ L * (c ^ β * ρ) := mul_le_mul_of_nonneg_left hdxβ hL.le
      _ ≤ L * ((2 * L)⁻¹ * ρ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcβ hpos.le) hL.le
      _ = (1 / 2 : ℝ) * ρ := by field_simp [hL.ne']
  · by_cases heq : xStar = x
    · rw [heq, sub_self, abs_zero]; positivity
    set h := min (a / ((k : ℝ) + 1)) ((ρ / L) ^ (1 / β))
    have hh_pos : 0 < h := lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos hpos hL) _)
    have hh_step : (k : ℝ) * h ≤ (a - (-a)) / 2 := by
      have h2 : (k : ℝ) * (a / ((k : ℝ) + 1)) ≤ a := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k)).trans (by linarith)
    have hLh : L * h ^ β ≤ ρ := by
      have h2 := Real.rpow_le_rpow hh_pos.le (min_le_right _ _) hβ.le
      rw [← Real.rpow_mul (div_pos hpos hL).le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h2
      exact (mul_le_mul_of_nonneg_left h2 hL.le).trans_eq (mul_div_cancel₀ ρ hL.ne')
    have hinterp := deriv_interpolation_Icc (m := k) (by linarith : -a < a) hf.1
      (sub_strictFloor_pos hβ) (sub_strictFloor_le_one hβ) hL.le hh_pos hh_step hf.2
      hpos.le hmax
    set C := (2 * (β + 1)) ^ (β + 1)
    have hC_ge : (2 : ℝ) ≤ C := by
      have h2 := Real.rpow_le_rpow (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * (β + 1)) zero_le_one
      have h3 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * (β + 1))
        (by linarith : (1 : ℝ) ≤ β + 1)
      simpa only [Real.rpow_one] using h2.trans h3
    have hC_bound : ∀ j ≤ k, interpBound k (k - j) ≤ C := fun j hj ↦ by
      have h2 : (2 * ((k : ℝ) + 1)) ^ (k + 1) ≤ (2 * (β + 1)) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [strictFloor_lt hβ]) _
      have hr := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * (β + 1))
        (by push_cast; linarith [strictFloor_lt hβ] : ((k + 1 : ℕ) : ℝ) ≤ β + 1)
      rw [Real.rpow_natCast] at hr
      exact (interpBound_le k (k - j) (Nat.sub_le k j)).trans (h2.trans hr)
    set θ := |x - xStar| / h
    have hθ0 : 0 ≤ θ := div_nonneg (abs_nonneg _) hh_pos.le
    have hc_le : c ≤ 1 / (8 * C * max (L ^ (1 / β)) (M ^ (1 / β) * (β + 1) / a)) :=
      min_le_right _ _
    have hθ_bound : θ ≤ 1 / (8 * C) := by
      rcases le_total ((ρ / L) ^ (1 / β)) (a / ((k : ℝ) + 1)) with hcase | hcase
      · have h1 : c ≤ 1 / (8 * C * L ^ (1 / β)) :=
          hc_le.trans (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
        have hρ_pos : 0 < ρ ^ (1 / β) := Real.rpow_pos_of_pos hpos _
        have hL_pos : 0 < L ^ (1 / β) := Real.rpow_pos_of_pos hL _
        calc
          θ = |x - xStar| / (ρ ^ (1 / β) / L ^ (1 / β)) := by
            dsimp only [θ, h]; rw [min_eq_right hcase, Real.div_rpow hpos.le hL.le]
          _ ≤ (c * ρ ^ (1 / β)) / (ρ ^ (1 / β) / L ^ (1 / β)) :=
            div_le_div_of_nonneg_right hdx (div_pos hρ_pos hL_pos).le
          _ = c * L ^ (1 / β) := by field_simp [hρ_pos.ne', hL_pos.ne']
          _ ≤ (1 / (8 * C * L ^ (1 / β))) * L ^ (1 / β) :=
            mul_le_mul_of_nonneg_right h1 hL_pos.le
          _ = 1 / (8 * C) := by field_simp [hL_pos.ne', show C ≠ 0 by linarith]
      · have hh_ge : a / (β + 1) ≤ h := by
          dsimp only [h]
          rw [min_eq_left hcase]
          exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith [strictFloor_lt hβ])
        have hρM := Real.rpow_le_rpow hpos.le hle (by positivity : 0 ≤ 1 / β)
        have h1 : c ≤ 1 / (8 * C * (M ^ (1 / β) * (β + 1) / a)) :=
          hc_le.trans (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
        have hM_pos : 0 < M ^ (1 / β) := Real.rpow_pos_of_pos hM _
        calc
          θ ≤ (c * M ^ (1 / β)) / (a / (β + 1)) :=
            div_le_div₀ (by positivity) (hdx.trans (mul_le_mul_of_nonneg_left hρM hc_pos.le))
              (by positivity) hh_ge
          _ = c * (M ^ (1 / β) * (β + 1) / a) := by field_simp
          _ ≤ (1 / (8 * C * (M ^ (1 / β) * (β + 1) / a))) * (M ^ (1 / β) * (β + 1) / a) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 / (8 * C) := by
            have hne : M ^ (1 / β) * (β + 1) / a ≠ 0 := by positivity
            field_simp [hne, show C ≠ 0 by linarith]
    have hθ1 : θ ≤ 1 := hθ_bound.trans (by rw [div_le_one (by linarith)]; linarith)
    have hderiv_bound : ∀ j ≤ k, ∀ z ∈ Icc (-a) a,
        |x - xStar| ^ j * |iteratedDerivWithin j f (Icc (-a) a) z| ≤ θ ^ j * (2 * C * ρ) := by
      intro j hj z hz
      rw [show |x - xStar| ^ j = θ ^ j * h ^ j by
        rw [← mul_pow]; congr 1; simp only [θ, div_mul_cancel₀ _ hh_pos.ne'], mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ0 j)
      have hj_interp := hinterp j hj z hz
      rw [show (k : ℝ) + (β - (k : ℝ)) = β by ring] at hj_interp
      have hLh_nn : 0 ≤ L * h ^ β := mul_nonneg hL.le (Real.rpow_nonneg hh_pos.le _)
      calc
        h ^ j * |iteratedDerivWithin j f (Icc (-a) a) z|
            ≤ interpBound k (k - j) * (ρ + L * h ^ β) := hj_interp
        _ ≤ C * (2 * ρ) :=
            mul_le_mul (hC_bound j hj) (by linarith) (by linarith) (by linarith)
        _ = 2 * C * ρ := by ring
    have ht := taylor_diff_le_of_deriv_bound hk (by linarith : -a < a) hf.1 hxStar hx_ab heq
      hθ0 hθ1 hpos.le (by linarith) hderiv_bound
    calc
      |f x - f xStar| ≤ 2 * θ * (2 * C * ρ) := ht
      _ ≤ 2 * (1 / (8 * C)) * (2 * C * ρ) := by gcongr
      _ = (1 / 2 : ℝ) * ρ := by
        have hC_ne : C ≠ 0 := by linarith
        field_simp [hC_ne]
        ring

/-- Lemma 4.2 (`\label{lem:rohde2}`): uniform half-height neighborhood bound on `[-a, a]` when
`|f(x^*)| ≤ 1`, with continuous constant `rohdeLowerWidthConst a β L`. -/
theorem rohde2 {a β L : ℝ} (ha : 0 < a) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L (Icc (-a) a)) {xStar : ℝ}
    (hxStar : xStar ∈ Icc (-a) a) (hmax : ∀ t ∈ Icc (-a) a, |f t| ≤ |f xStar|)
    (hle : |f xStar| ≤ 1) :
    ∀ x ∈ Icc (-a) a ∩
        Icc (xStar - rohdeLowerWidthConst a β L * |f xStar| ^ (1 / β))
          (xStar + rohdeLowerWidthConst a β L * |f xStar| ^ (1 / β)),
      (1 / 2 : ℝ) * |f xStar| ≤ |f x| := by
  simpa only [rohdeLowerWidthConst_def] using
    rohde2_of_le ha zero_lt_one hβ hL hf hxStar hmax hle

/-- Repaired Lemma 4.1 (`\label{lem:rohde1}`): when `|f(x^*)| ≤ M`, there exists a closed
subinterval `[u, v] ⊆ [-a, a]` of length at least `rohdeIntervalConst a M β L * |f(x^*)|^{1/β}`
on which `|f(x)| ≥ (1 / 2) * |f(x^*)|`. -/
theorem rohde1 {a M β L : ℝ} (ha : 0 < a) (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L (Icc (-a) a)) {xStar : ℝ}
    (hxStar : xStar ∈ Icc (-a) a) (hmax : ∀ t ∈ Icc (-a) a, |f t| ≤ |f xStar|)
    (hle : |f xStar| ≤ M) :
    ∃ u v : ℝ, -a ≤ u ∧ u ≤ v ∧ v ≤ a ∧
      rohdeIntervalConst a M β L * |f xStar| ^ (1 / β) ≤ v - u ∧
      ∀ x ∈ Icc u v, (1 / 2 : ℝ) * |f xStar| ≤ |f x| := by
  rcases eq_or_lt_of_le (abs_nonneg (f xStar)) with hzero | hpos
  · refine ⟨0, 0, by linarith, le_rfl, ha.le, ?_, fun x _ ↦ ?_⟩
    · rw [← hzero, Real.zero_rpow (one_div_pos.mpr hβ).ne', mul_zero, sub_self]
    · rw [← hzero, mul_zero]; exact abs_nonneg _
  set c := rohdeIntervalConst a M β L
  set r := c * |f xStar| ^ (1 / β)
  have hc_pos : 0 < c := rohdeIntervalConst_pos ha hM hβ hL
  have hr_pos : 0 < r := mul_pos hc_pos (Real.rpow_pos_of_pos hpos _)
  set u := max (-a) (xStar - r)
  set v := min a (xStar + r)
  have hux : u ≤ xStar := max_le hxStar.1 (by linarith)
  have hxv : xStar ≤ v := le_min hxStar.2 (by linarith)
  refine ⟨u, v, le_max_left _ _, hux.trans hxv, min_le_left _ _, ?_, ?_⟩
  · have hc_le_a : r ≤ a := by
      have hC_ge : (2 : ℝ) ≤ (2 * (β + 1)) ^ (β + 1) := by
        have h1 := Real.rpow_le_rpow (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * (β + 1)) zero_le_one
        have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * (β + 1))
          (by linarith : (1 : ℝ) ≤ β + 1)
        simpa only [Real.rpow_one] using h1.trans h2
      have hM_pos : 0 < M ^ (1 / β) := Real.rpow_pos_of_pos hM _
      have hc1 : c ≤ 1 / (8 * (2 * (β + 1)) ^ (β + 1) * (M ^ (1 / β) * (β + 1) / a)) :=
        (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have hc2 : c ≤ a / M ^ (1 / β) := by
        refine hc1.trans ?_
        have h16 : (1 : ℝ) ≤ 8 * (2 * (β + 1)) ^ (β + 1) * (β + 1) := by nlinarith
        rw [div_le_div_iff₀ (by positivity) hM_pos]
        calc
          1 * M ^ (1 / β) = M ^ (1 / β) := one_mul _
          _ ≤ M ^ (1 / β) * (8 * (2 * (β + 1)) ^ (β + 1) * (β + 1)) :=
            le_mul_of_one_le_right hM_pos.le h16
          _ = a * (8 * (2 * (β + 1)) ^ (β + 1) * (M ^ (1 / β) * (β + 1) / a)) := by
            field_simp [ha.ne']
      have hρM := Real.rpow_le_rpow hpos.le hle (by positivity : 0 ≤ 1 / β)
      calc
        r = c * |f xStar| ^ (1 / β) := rfl
        _ ≤ (a / M ^ (1 / β)) * M ^ (1 / β) :=
          mul_le_mul hc2 hρM (Real.rpow_nonneg hpos.le _) (by positivity)
        _ = a := div_mul_cancel₀ a hM_pos.ne'
    dsimp only [u, v]
    rcases max_cases (-a) (xStar - r) with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
      rcases min_cases a (xStar + r) with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
      rw [hu, hv] <;> linarith [hxStar.1, hxStar.2]
  · intro x hx
    refine rohde2_of_le ha hM hβ hL hf hxStar hmax hle x ⟨?_, ?_⟩
    · exact ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    · exact ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩

private lemma shift_unit_to_half {β L M : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) {xStar : ℝ} (hxStar : xStar ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ |f xStar|) (hle : |f xStar| ≤ M) :
    let g : ℝ → ℝ := fun t ↦ f (t + 1 / 2)
    g ∈ HolderClassOn β L (Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      xStar - 1 / 2 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      (∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |g t| ≤ |g (xStar - 1 / 2)|) ∧
      |g (xStar - 1 / 2)| ≤ M := by
  refine ⟨?_, ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩, ?_, ?_⟩
  · apply holderClassOn_shift_Icc
    have : Icc (-(1 / 2 : ℝ) + 1 / 2) ((1 / 2 : ℝ) + 1 / 2) = Icc (0 : ℝ) 1 := by norm_num
    simpa only [this] using hf
  · intro t ht
    simpa only [sub_add_cancel] using hmax (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simpa only [sub_add_cancel] using hle

/-- Shifted `[0, 1]` version of `rohde2_of_le` with `a = 1 / 2`. -/
theorem rohde2_of_le_unit {M β L : ℝ} (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) {xStar : ℝ}
    (hxStar : xStar ∈ Icc (0 : ℝ) 1) (hmax : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ |f xStar|)
    (hle : |f xStar| ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1 ∩
        Icc (xStar - rohdeIntervalConst (1 / 2) M β L * |f xStar| ^ (1 / β))
          (xStar + rohdeIntervalConst (1 / 2) M β L * |f xStar| ^ (1 / β)),
      (1 / 2 : ℝ) * |f xStar| ≤ |f x| := by
  obtain ⟨hg, hyStar, hmax_g, hle_g⟩ := shift_unit_to_half hf hxStar hmax hle
  intro x ⟨hx01, hxball⟩
  have hmem : x - 1 / 2 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∩
      Icc ((xStar - 1 / 2) -
          rohdeIntervalConst (1 / 2) M β L * |f (xStar - 1 / 2 + 1 / 2)| ^ (1 / β))
        ((xStar - 1 / 2) +
          rohdeIntervalConst (1 / 2) M β L * |f (xStar - 1 / 2 + 1 / 2)| ^ (1 / β)) := by
    simp only [sub_add_cancel]
    exact ⟨⟨by linarith [hx01.1], by linarith [hx01.2]⟩,
      ⟨by linarith [hxball.1], by linarith [hxball.2]⟩⟩
  simpa only [sub_add_cancel] using
    rohde2_of_le (a := 1 / 2) (by norm_num) hM hβ hL hg hyStar hmax_g hle_g (x - 1 / 2) hmem

/-- Shifted `[0, 1]` version of Lemma 4.2 (`M = 1`, `a = 1 / 2`). -/
theorem rohde2_unit {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) {xStar : ℝ}
    (hxStar : xStar ∈ Icc (0 : ℝ) 1) (hmax : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ |f xStar|)
    (hle : |f xStar| ≤ 1) :
    ∀ x ∈ Icc (0 : ℝ) 1 ∩
        Icc (xStar - rohdeLowerWidthConst (1 / 2) β L * |f xStar| ^ (1 / β))
          (xStar + rohdeLowerWidthConst (1 / 2) β L * |f xStar| ^ (1 / β)),
      (1 / 2 : ℝ) * |f xStar| ≤ |f x| := by
  simpa only [rohdeLowerWidthConst_def] using
    rohde2_of_le_unit zero_lt_one hβ hL hf hxStar hmax hle

/-- Shifted `[0, 1]` version of repaired Lemma 4.1 (`a = 1 / 2`). -/
theorem rohde1_unit {M β L : ℝ} (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClassOn β L (Icc (0 : ℝ) 1)) {xStar : ℝ}
    (hxStar : xStar ∈ Icc (0 : ℝ) 1) (hmax : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ |f xStar|)
    (hle : |f xStar| ≤ M) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧
      rohdeIntervalConst (1 / 2) M β L * |f xStar| ^ (1 / β) ≤ v - u ∧
      ∀ x ∈ Icc u v, (1 / 2 : ℝ) * |f xStar| ≤ |f x| := by
  obtain ⟨hg, hyStar, hmax_g, hle_g⟩ := shift_unit_to_half hf hxStar hmax hle
  obtain ⟨u', v', hu', huv', hv', hlen, hbd⟩ :=
    rohde1 (a := 1 / 2) (by norm_num) hM hβ hL hg hyStar hmax_g hle_g
  refine ⟨u' + 1 / 2, v' + 1 / 2, by linarith, by linarith, by linarith, ?_, fun x hx ↦ ?_⟩
  · simpa only [sub_add_cancel, add_sub_add_right_eq_sub] using hlen
  · simpa only [sub_add_cancel] using hbd (x - 1 / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Corollary of Lemma 4.2 when `f ∈ HolderClass β L`. -/
theorem rohde2_of_holderClass {a β L : ℝ} (ha : 0 < a) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClass β L) {xStar : ℝ} (hxStar : xStar ∈ Icc (-a) a)
    (hmax : ∀ t ∈ Icc (-a) a, |f t| ≤ |f xStar|) (hle : |f xStar| ≤ 1) :
    ∀ x ∈ Icc (-a) a ∩
        Icc (xStar - rohdeLowerWidthConst a β L * |f xStar| ^ (1 / β))
          (xStar + rohdeLowerWidthConst a β L * |f xStar| ^ (1 / β)),
      (1 / 2 : ℝ) * |f xStar| ≤ |f x| :=
  rohde2 ha hβ hL (holderClass_subset_holderClassOn_Icc (by linarith) hf) hxStar hmax hle

/-- Corollary of repaired Lemma 4.1 when `f ∈ HolderClass β L`. -/
theorem rohde1_of_holderClass {a M β L : ℝ} (ha : 0 < a) (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : f ∈ HolderClass β L) {xStar : ℝ} (hxStar : xStar ∈ Icc (-a) a)
    (hmax : ∀ t ∈ Icc (-a) a, |f t| ≤ |f xStar|) (hle : |f xStar| ≤ M) :
    ∃ u v : ℝ, -a ≤ u ∧ u ≤ v ∧ v ≤ a ∧
      rohdeIntervalConst a M β L * |f xStar| ^ (1 / β) ≤ v - u ∧
      ∀ x ∈ Icc u v, (1 / 2 : ℝ) * |f xStar| ≤ |f x| :=
  rohde1 ha hM hβ hL (holderClass_subset_holderClassOn_Icc (by linarith) hf) hxStar hmax hle

end Papers.arxiv_2604_25668

end
end

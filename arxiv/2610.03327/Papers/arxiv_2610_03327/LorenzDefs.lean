module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.SymbolicDefs
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import Mathlib.Analysis.Real.Cardinality

/-!
# Decreasing Lorenz Maps, One-Sided Itineraries, and Precritical Sets

This module develops, in Lean with standard axioms, the foundational interval-dynamical API for
general and topologically expansive decreasing Lorenz maps on $[0, 1]$, their precritical sets,
symbolic itineraries, one-sided itinerary limits $\tau_f(x-)$ and $\tau_f(x+)$, kneading invariants
$(k_-(f), k_+(f))$, shift identities, and precritical word-prefix formulas.

## Main declarations

* `Papers.arxiv_2610_03327.limLeft`, `limRight`, `IsDecreasingLorenzMap`: one-sided branch
  limits at the critical point $c \in (0, 1)$, decreasing Lorenz maps, one-sided filter convergence,
  and branch image bounds.
* `Papers.arxiv_2610_03327.precriticalLevel`, `precriticalSet`,
  `IsExpansiveDecreasingLorenzMap`: first-visit precritical levels $C_k$ (finite of cardinality at
  most $2^k$), countable precritical set $C(f)$, density of $[0, 1] \setminus C(f)$, and
  topologically expansive decreasing Lorenz maps.
* `Papers.arxiv_2610_03327.itinerary`, `lowerItinerary`, `upperItinerary`, `kneadingNeg`,
  `kneadingPos`, `kneadingSpace`: symbolic itineraries, local constancy off $C(f)$, one-sided
  limits $\tau_f(x-)$ and $\tau_f(x+)$, endpoint values, one-sided shift identities, and
  precritical word-prefix formulas.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.1: `limLeft`,
    `limRight`, `IsDecreasingLorenzMap`, `precriticalLevel`, `precriticalSet`,
    `IsExpansiveDecreasingLorenzMap`, `itinerary`, `lowerItinerary`, `upperItinerary`,
    `kneadingNeg`, `kneadingPos`, `kneadingSpace`.
  - Section 2: one-sided shift identities and precritical
    word-prefix identities `lower_upper_itinerary_of_mem_precriticalLevel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. One-sided branch limits and decreasing Lorenz maps -/

/-- Left-branch limit $f(c-) = \inf_{x \in [0, c)} f(x)$ at the critical point $c$. -/
noncomputable def limLeft (f : ℝ → ℝ) (c : ℝ) : ℝ := sInf (f '' Ico 0 c)

theorem limLeft_def (f : ℝ → ℝ) (c : ℝ) : limLeft f c = sInf (f '' Ico 0 c) := rfl

/-- Right-branch limit $f(c+) = \sup_{x \in (c, 1]} f(x)$ at the critical point $c$. -/
noncomputable def limRight (f : ℝ → ℝ) (c : ℝ) : ℝ := sSup (f '' Ioc c 1)

theorem limRight_def (f : ℝ → ℝ) (c : ℝ) : limRight f c = sSup (f '' Ioc c 1) := rfl

/-- Predicate stating that $f : \mathbb{R} \to \mathbb{R}$ is a decreasing Lorenz map on $[0, 1]$
with critical point $c \in (0, 1)$: $f$ maps $[0, 1]$ into $[0, 1]$, is continuous and strictly
decreasing on $[0, c)$ and on $(c, 1]$, satisfies $f(0) = 1$ and $f(1) = 0$, and has an upward jump
$f(c-) < f(c+)$. -/
def IsDecreasingLorenzMap (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ Ioo 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    ContinuousOn f (Ico 0 c) ∧ StrictAntiOn f (Ico 0 c) ∧
    ContinuousOn f (Ioc c 1) ∧ StrictAntiOn f (Ioc c 1) ∧
    f 0 = 1 ∧ f 1 = 0 ∧ limLeft f c < limRight f c

theorem isDecreasingLorenzMap_def (f : ℝ → ℝ) (c : ℝ) :
    IsDecreasingLorenzMap f c =
      (c ∈ Ioo 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
        ContinuousOn f (Ico 0 c) ∧ StrictAntiOn f (Ico 0 c) ∧
        ContinuousOn f (Ioc c 1) ∧ StrictAntiOn f (Ioc c 1) ∧
        f 0 = 1 ∧ f 1 = 0 ∧ limLeft f c < limRight f c) := rfl

theorem isDecreasingLorenzMap_iff {f : ℝ → ℝ} {c : ℝ} :
    IsDecreasingLorenzMap f c ↔
      c ∈ Ioo 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
        ContinuousOn f (Ico 0 c) ∧ StrictAntiOn f (Ico 0 c) ∧
        ContinuousOn f (Ioc c 1) ∧ StrictAntiOn f (Ioc c 1) ∧
        f 0 = 1 ∧ f 1 = 0 ∧ limLeft f c < limRight f c := Iff.rfl

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- The critical point $c$ lies in $(0, 1)$. -/
theorem c_mem_Ioo (hf : IsDecreasingLorenzMap f c) : c ∈ Ioo 0 1 := hf.1

/-- Positivity $0 < c$ of the critical point. -/
theorem c_pos (hf : IsDecreasingLorenzMap f c) : 0 < c := hf.1.1

/-- Upper bound $c < 1$ on the critical point. -/
theorem c_lt_one (hf : IsDecreasingLorenzMap f c) : c < 1 := hf.1.2

/-- The critical point $c$ belongs to $[0, 1]$. -/
theorem c_mem_Icc (hf : IsDecreasingLorenzMap f c) : c ∈ Icc 0 1 := ⟨hf.c_pos.le, hf.c_lt_one.le⟩

/-- Forward invariance of $[0, 1]$ under $f$. -/
theorem mapsTo (hf : IsDecreasingLorenzMap f c) : MapsTo f (Icc 0 1) (Icc 0 1) := hf.2.1

/-- Forward invariance of $[0, 1]$ under every iterate $f^n$. -/
theorem mapsTo_iterate (hf : IsDecreasingLorenzMap f c) (n : ℕ) :
    MapsTo (f^[n]) (Icc 0 1) (Icc 0 1) := hf.mapsTo.iterate n

/-- Continuity of $f$ on the left branch $[0, c)$. -/
theorem continuousOn_left (hf : IsDecreasingLorenzMap f c) : ContinuousOn f (Ico 0 c) := hf.2.2.1

/-- Strict antitonicity of $f$ on the left branch $[0, c)$. -/
theorem strictAntiOn_left (hf : IsDecreasingLorenzMap f c) : StrictAntiOn f (Ico 0 c) :=
  hf.2.2.2.1

/-- Continuity of $f$ on the right branch $(c, 1]$. -/
theorem continuousOn_right (hf : IsDecreasingLorenzMap f c) : ContinuousOn f (Ioc c 1) :=
  hf.2.2.2.2.1

/-- Strict antitonicity of $f$ on the right branch $(c, 1]$. -/
theorem strictAntiOn_right (hf : IsDecreasingLorenzMap f c) : StrictAntiOn f (Ioc c 1) :=
  hf.2.2.2.2.2.1

/-- Left endpoint boundary condition $f(0) = 1$. -/
theorem map_zero (hf : IsDecreasingLorenzMap f c) : f 0 = 1 := hf.2.2.2.2.2.2.1

/-- Right endpoint boundary condition $f(1) = 0$. -/
theorem map_one (hf : IsDecreasingLorenzMap f c) : f 1 = 0 := hf.2.2.2.2.2.2.2.1

/-- Upward jump condition $f(c-) < f(c+)$. -/
theorem limLeft_lt_limRight (hf : IsDecreasingLorenzMap f c) : limLeft f c < limRight f c :=
  hf.2.2.2.2.2.2.2.2

private theorem image_left_nonempty (hf : IsDecreasingLorenzMap f c) : (f '' Ico 0 c).Nonempty :=
  ⟨f 0, mem_image_of_mem f ⟨le_rfl, hf.c_pos⟩⟩

private theorem bddBelow_image_left (hf : IsDecreasingLorenzMap f c) : BddBelow (f '' Ico 0 c) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hf.mapsTo ⟨hx.1, hx.2.le.trans hf.c_lt_one.le⟩).1⟩

private theorem image_right_nonempty (hf : IsDecreasingLorenzMap f c) : (f '' Ioc c 1).Nonempty :=
  ⟨f 1, mem_image_of_mem f ⟨hf.c_lt_one, le_rfl⟩⟩

private theorem bddAbove_image_right (hf : IsDecreasingLorenzMap f c) : BddAbove (f '' Ioc c 1) :=
  ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (hf.mapsTo ⟨hf.c_pos.le.trans hx.1.le, hx.2⟩).2⟩

/-- Nonnegativity $0 \le f(c-)$ of the left-branch limit. -/
theorem limLeft_nonneg (hf : IsDecreasingLorenzMap f c) : 0 ≤ limLeft f c :=
  le_csInf hf.image_left_nonempty (by
    rintro _ ⟨x, hx, rfl⟩; exact (hf.mapsTo ⟨hx.1, hx.2.le.trans hf.c_lt_one.le⟩).1)

/-- Strict lower bound $f(c-) < f(x)$ on $[0, c)$. -/
theorem limLeft_lt_apply (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ico 0 c) :
    limLeft f c < f x := by
  let z : ℝ := (x + c) / 2
  have hxz : x < z := by dsimp [z]; linarith [hx.2]
  have hz : z ∈ Ico 0 c := ⟨hx.1.trans hxz.le, by dsimp [z]; linarith [hx.2]⟩
  exact (csInf_le hf.bddBelow_image_left (mem_image_of_mem f hz)).trans_lt
    (hf.strictAntiOn_left hx hz hxz)

/-- Strict upper bound $f(c-) < 1$. -/
theorem limLeft_lt_one (hf : IsDecreasingLorenzMap f c) : limLeft f c < 1 := by
  simpa [hf.map_zero] using hf.limLeft_lt_apply ⟨le_rfl, hf.c_pos⟩

/-- The left-branch limit $f(c-)$ belongs to $[0, 1)$. -/
theorem limLeft_mem_Ico (hf : IsDecreasingLorenzMap f c) : limLeft f c ∈ Ico 0 1 :=
  ⟨hf.limLeft_nonneg, hf.limLeft_lt_one⟩

/-- The left-branch limit $f(c-)$ belongs to $[0, 1]$. -/
theorem limLeft_mem_Icc (hf : IsDecreasingLorenzMap f c) : limLeft f c ∈ Icc 0 1 :=
  ⟨hf.limLeft_nonneg, hf.limLeft_lt_one.le⟩

/-- Upper bound $f(c+) \le 1$ on the right-branch limit. -/
theorem limRight_le_one (hf : IsDecreasingLorenzMap f c) : limRight f c ≤ 1 :=
  csSup_le hf.image_right_nonempty (by
    rintro _ ⟨x, hx, rfl⟩; exact (hf.mapsTo ⟨hf.c_pos.le.trans hx.1.le, hx.2⟩).2)

/-- Strict upper bound $f(x) < f(c+)$ on $(c, 1]$. -/
theorem apply_lt_limRight (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioc c 1) :
    f x < limRight f c := by
  let z : ℝ := (c + x) / 2
  have hzx : z < x := by dsimp [z]; linarith [hx.1]
  have hz : z ∈ Ioc c 1 := ⟨by dsimp [z]; linarith [hx.1], hzx.le.trans hx.2⟩
  exact (hf.strictAntiOn_right hz hx hzx).trans_le
    (le_csSup hf.bddAbove_image_right (mem_image_of_mem f hz))

/-- Strict positivity $0 < f(c+)$ of the right-branch limit. -/
theorem limRight_pos (hf : IsDecreasingLorenzMap f c) : 0 < limRight f c := by
  simpa [hf.map_one] using hf.apply_lt_limRight ⟨hf.c_lt_one, le_rfl⟩

/-- The right-branch limit $f(c+)$ belongs to $(0, 1]$. -/
theorem limRight_mem_Ioc (hf : IsDecreasingLorenzMap f c) : limRight f c ∈ Ioc 0 1 :=
  ⟨hf.limRight_pos, hf.limRight_le_one⟩

/-- The right-branch limit $f(c+)$ belongs to $[0, 1]$. -/
theorem limRight_mem_Icc (hf : IsDecreasingLorenzMap f c) : limRight f c ∈ Icc 0 1 :=
  ⟨hf.limRight_pos.le, hf.limRight_le_one⟩

/-- For $x \in (0, c)$, $f(x) \in (f(c-), 1)$. -/
theorem apply_mem_Ioo_left (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioo 0 c) :
    f x ∈ Ioo (limLeft f c) 1 :=
  ⟨hf.limLeft_lt_apply ⟨hx.1.le, hx.2⟩,
    hf.map_zero ▸ hf.strictAntiOn_left ⟨le_rfl, hf.c_pos⟩ ⟨hx.1.le, hx.2⟩ hx.1⟩

/-- For $x \in (c, 1)$, $f(x) \in (0, f(c+))$. -/
theorem apply_mem_Ioo_right (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioo c 1) :
    f x ∈ Ioo 0 (limRight f c) :=
  ⟨hf.map_one ▸ hf.strictAntiOn_right ⟨hx.1, hx.2.le⟩ ⟨hf.c_lt_one, le_rfl⟩ hx.2,
    hf.apply_lt_limRight ⟨hx.1, hx.2.le⟩⟩

/-- For $x \in (0, 1) \setminus \{c\}$, $f(x) \in (0, 1)$. -/
theorem apply_mem_Ioo_of_ne (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hne : x ≠ c) : f x ∈ Ioo 0 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hf.apply_mem_Ioo_left ⟨hx.1, hlt⟩
    exact ⟨hf.limLeft_nonneg.trans_lt h.1, h.2⟩
  · have h := hf.apply_mem_Ioo_right ⟨hgt, hx.2⟩
    exact ⟨h.1, h.2.trans_le hf.limRight_le_one⟩

/-- Left-hand convergence $\lim_{x \uparrow c} f(x) = f(c-)$. -/
theorem tendsto_nhdsLT (hf : IsDecreasingLorenzMap f c) :
    Tendsto f (𝓝[<] c) (𝓝 (limLeft f c)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hf.c_pos] with x hx
    exact ha.trans (hf.limLeft_lt_apply ⟨hx.1.le, hx.2⟩)
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hfx₀⟩ := exists_lt_of_csInf_lt hf.image_left_nonempty hb
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
    exact (hf.strictAntiOn_left hx₀ ⟨hx₀.1.trans hx.1.le, hx.2⟩ hx.1).trans hfx₀

/-- Right-hand convergence $\lim_{x \downarrow c} f(x) = f(c+)$. -/
theorem tendsto_nhdsGT (hf : IsDecreasingLorenzMap f c) :
    Tendsto f (𝓝[>] c) (𝓝 (limRight f c)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hfx₀⟩ := exists_lt_of_lt_csSup hf.image_right_nonempty ha
    filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
    exact hfx₀.trans (hf.strictAntiOn_right ⟨hx.1, hx.2.le.trans hx₀.2⟩ hx₀ hx.2)
  · filter_upwards [Ioo_mem_nhdsGT hf.c_lt_one] with x hx
    exact (hf.apply_lt_limRight ⟨hx.1, hx.2.le⟩).trans hb

/-- Left-hand approach to $c$ maps into the right neighborhood filter of $f(c-)$. -/
theorem tendsto_nhdsLT_nhdsGT_limLeft (hf : IsDecreasingLorenzMap f c) :
    Tendsto f (𝓝[<] c) (𝓝[>] (limLeft f c)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hf.tendsto_nhdsLT, by
    filter_upwards [Ioo_mem_nhdsLT hf.c_pos] with x hx using hf.limLeft_lt_apply ⟨hx.1.le, hx.2⟩⟩

/-- Right-hand approach to $c$ maps into the left neighborhood filter of $f(c+)$. -/
theorem tendsto_nhdsGT_nhdsLT_limRight (hf : IsDecreasingLorenzMap f c) :
    Tendsto f (𝓝[>] c) (𝓝[<] (limRight f c)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hf.tendsto_nhdsGT, by
    filter_upwards [Ioo_mem_nhdsGT hf.c_lt_one] with x hx using
      hf.apply_lt_limRight ⟨hx.1, hx.2.le⟩⟩

/-- Right-hand approach to $0$ maps into the left neighborhood filter of $1$. -/
theorem tendsto_nhdsGT_zero (hf : IsDecreasingLorenzMap f c) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  have hcont : Tendsto f (𝓝[Ico 0 c] 0) (𝓝 1) := by
    simpa [hf.map_zero] using (hf.continuousOn_left 0 ⟨le_rfl, hf.c_pos⟩).tendsto
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 c] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hf.c_pos]
    exact nhdsWithin_mono 0 Ioo_subset_Ico_self
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left hle, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hf.c_pos] with x hx
  exact (hf.apply_mem_Ioo_left hx).2

/-- Left-hand approach to $1$ maps into the right neighborhood filter of $0$. -/
theorem tendsto_nhdsLT_one (hf : IsDecreasingLorenzMap f c) :
    Tendsto f (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hcont : Tendsto f (𝓝[Ioc c 1] 1) (𝓝 0) := by
    simpa [hf.map_one] using (hf.continuousOn_right 1 ⟨hf.c_lt_one, le_rfl⟩).tendsto
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Ioc c 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hf.c_lt_one]
    exact nhdsWithin_mono 1 Ioo_subset_Ioc_self
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left hle, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hf.c_lt_one] with x hx
  exact (hf.apply_mem_Ioo_right hx).1

/-- For $x \in (0, c)$, left-hand approach to $x$ maps into the right neighborhood filter of
$f(x)$. -/
theorem tendsto_nhdsLT_left (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioo 0 c) :
    Tendsto f (𝓝[<] x) (𝓝[>] (f x)) := by
  have hcont : Tendsto f (𝓝[Ico 0 c] x) (𝓝 (f x)) :=
    (hf.continuousOn_left x ⟨hx.1.le, hx.2⟩).tendsto
  have hle : 𝓝[<] x ≤ 𝓝[Ico 0 c] x := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx.1]
    exact nhdsWithin_mono x (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hx.2.le))
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left hle, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact hf.strictAntiOn_left ⟨hy.1.le, hy.2.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hy.2

/-- For $x \in (0, c)$, right-hand approach to $x$ maps into the left neighborhood filter of
$f(x)$. -/
theorem tendsto_nhdsGT_left (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioo 0 c) :
    Tendsto f (𝓝[>] x) (𝓝[<] (f x)) := by
  have hcont : Tendsto f (𝓝[Ico 0 c] x) (𝓝 (f x)) :=
    (hf.continuousOn_left x ⟨hx.1.le, hx.2⟩).tendsto
  have hle : 𝓝[>] x ≤ 𝓝[Ico 0 c] x := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hx.2]
    exact nhdsWithin_mono x (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left hx.1.le))
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left hle, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  exact hf.strictAntiOn_left ⟨hx.1.le, hx.2⟩ ⟨hx.1.le.trans hy.1.le, hy.2⟩ hy.1

/-- For $x \in (c, 1)$, left-hand approach to $x$ maps into the right neighborhood filter of
$f(x)$. -/
theorem tendsto_nhdsLT_right (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioo c 1) :
    Tendsto f (𝓝[<] x) (𝓝[>] (f x)) := by
  have hcont : Tendsto f (𝓝[Ioc c 1] x) (𝓝 (f x)) :=
    (hf.continuousOn_right x ⟨hx.1, hx.2.le⟩).tendsto
  have hle : 𝓝[<] x ≤ 𝓝[Ioc c 1] x := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx.1]
    exact nhdsWithin_mono x (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hx.2.le))
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left hle, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact hf.strictAntiOn_right ⟨hy.1, hy.2.le.trans hx.2.le⟩ ⟨hx.1, hx.2.le⟩ hy.2

/-- For $x \in (c, 1)$, right-hand approach to $x$ maps into the left neighborhood filter of
$f(x)$. -/
theorem tendsto_nhdsGT_right (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioo c 1) :
    Tendsto f (𝓝[>] x) (𝓝[<] (f x)) := by
  have hcont : Tendsto f (𝓝[Ioc c 1] x) (𝓝 (f x)) :=
    (hf.continuousOn_right x ⟨hx.1, hx.2.le⟩).tendsto
  have hle : 𝓝[>] x ≤ 𝓝[Ioc c 1] x := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hx.2]
    exact nhdsWithin_mono x (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left hx.1.le))
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left hle, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  exact hf.strictAntiOn_right ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hy.1, hy.2.le⟩ hy.1

/-- For any $x \in (0, 1) \setminus \{c\}$, left approach maps to right approach at $f(x)$. -/
theorem tendsto_nhdsLT_of_ne (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hne : x ≠ c) : Tendsto f (𝓝[<] x) (𝓝[>] (f x)) :=
  (lt_or_gt_of_ne hne).elim (fun hlt ↦ hf.tendsto_nhdsLT_left ⟨hx.1, hlt⟩)
    fun hgt ↦ hf.tendsto_nhdsLT_right ⟨hgt, hx.2⟩

/-- For any $x \in (0, 1) \setminus \{c\}$, right approach maps to left approach at $f(x)$. -/
theorem tendsto_nhdsGT_of_ne (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hne : x ≠ c) : Tendsto f (𝓝[>] x) (𝓝[<] (f x)) :=
  (lt_or_gt_of_ne hne).elim (fun hlt ↦ hf.tendsto_nhdsGT_left ⟨hx.1, hlt⟩)
    fun hgt ↦ hf.tendsto_nhdsGT_right ⟨hgt, hx.2⟩

end IsDecreasingLorenzMap

/-! ### 2. First-visit precritical sets and topological expansivity -/

/-- Level-$k$ first-visit precritical set $C_k$ of $f$ at $c$: points $x \in [0, 1]$ whose orbit
avoids $c$ before time $k$ and visits $c$ at time $k$. -/
def precriticalLevel (f : ℝ → ℝ) (c : ℝ) (k : ℕ) : Set ℝ :=
  {x ∈ Icc 0 1 | (∀ j < k, f^[j] x ≠ c) ∧ f^[k] x = c}

theorem precriticalLevel_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    precriticalLevel f c k = {x ∈ Icc 0 1 | (∀ j < k, f^[j] x ≠ c) ∧ f^[k] x = c} := rfl

@[simp, grind =] theorem mem_precriticalLevel_iff {f : ℝ → ℝ} {c : ℝ} {k : ℕ} {x : ℝ} :
    x ∈ precriticalLevel f c k ↔ x ∈ Icc 0 1 ∧ (∀ j < k, f^[j] x ≠ c) ∧ f^[k] x = c := Iff.rfl

/-- Total precritical set $C(f) = \bigcup_{k \ge 0} C_k$. -/
def precriticalSet (f : ℝ → ℝ) (c : ℝ) : Set ℝ := ⋃ k : ℕ, precriticalLevel f c k

theorem precriticalSet_def (f : ℝ → ℝ) (c : ℝ) :
    precriticalSet f c = ⋃ k : ℕ, precriticalLevel f c k := rfl

@[simp] theorem mem_precriticalSet_iff {f : ℝ → ℝ} {c : ℝ} {x : ℝ} :
    x ∈ precriticalSet f c ↔ ∃ k : ℕ, x ∈ precriticalLevel f c k := mem_iUnion

/-- At level $0$, $C_0 = \{c\}$ whenever $c \in [0, 1]$. -/
@[simp] theorem precriticalLevel_zero {f : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc 0 1) :
    precriticalLevel f c 0 = {c} := by
  ext x
  simp only [mem_precriticalLevel_iff, not_lt_zero, IsEmpty.forall_iff, implies_true,
    Function.iterate_zero_apply, true_and, mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hc, h⟩⟩

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- For a decreasing Lorenz map, $C_0 = \{c\}$. -/
theorem precriticalLevel_zero (hf : IsDecreasingLorenzMap f c) : precriticalLevel f c 0 = {c} :=
  Papers.arxiv_2610_03327.precriticalLevel_zero hf.c_mem_Icc

/-- For $k \ge 1$, $x \in C_k$ iff $x \in [0, 1]$, $x \ne c$, and $f(x) \in C_{k-1}$. -/
theorem mem_precriticalLevel_succ_iff (hf : IsDecreasingLorenzMap f c) {k : ℕ} {x : ℝ} :
    x ∈ precriticalLevel f c (k + 1) ↔
      x ∈ Icc 0 1 ∧ x ≠ c ∧ f x ∈ precriticalLevel f c k := by
  refine ⟨fun ⟨hx, hne, hfk⟩ ↦ ⟨hx, ?_, hf.mapsTo hx, fun j hj ↦ ?_, ?_⟩,
      fun ⟨hx, hxc, _, hne, hfk⟩ ↦ ⟨hx, fun j hj ↦ ?_, ?_⟩⟩
  · simpa using hne 0 (Nat.zero_lt_succ k)
  · simpa [Function.iterate_succ_apply] using hne (j + 1) (Nat.succ_lt_succ hj)
  · simpa [Function.iterate_succ_apply] using hfk
  · cases j with
    | zero => exact hxc
    | succ j => simpa [Function.iterate_succ_apply] using hne j (Nat.lt_of_succ_lt_succ hj)
  · simpa [Function.iterate_succ_apply] using hfk

/-- Even iterates of $0$ satisfy $f^{2r}(0) = 0$. -/
theorem iterate_two_mul_zero (hf : IsDecreasingLorenzMap f c) (r : ℕ) :
    f^[2 * r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r) + 2 by omega, add_comm (2 * r) 2,
      Function.iterate_add_apply, ih, Function.iterate_succ_apply', Function.iterate_one,
      hf.map_zero, hf.map_one]

/-- Odd iterates of $0$ satisfy $f^{2r+1}(0) = 1$. -/
theorem iterate_two_mul_add_one_zero (hf : IsDecreasingLorenzMap f c) (r : ℕ) :
    f^[2 * r + 1] 0 = 1 := by
  rw [Function.iterate_succ_apply', hf.iterate_two_mul_zero r, hf.map_zero]

/-- Precritical points have no visits to the endpoints $0$ or $1$ before reaching $c$, and for
$k \ge 1$ lie in $(0, 1) \setminus \{c\}$. -/
theorem mem_Ioo_of_mem_precriticalLevel_succ (hf : IsDecreasingLorenzMap f c) {k : ℕ} {x : ℝ}
    (hx : x ∈ precriticalLevel f c (k + 1)) : x ∈ Ioo 0 1 ∧ x ≠ c := by
  obtain ⟨hxIcc, hxc, _⟩ := hf.mem_precriticalLevel_succ_iff.mp hx
  have h0_ne : ∀ m : ℕ, f^[m] 0 ≠ c := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, hf.iterate_two_mul_zero r]; exact hf.c_pos.ne
    · rw [hf.iterate_two_mul_add_one_zero r]; exact hf.c_lt_one.ne'
  have h1_ne : ∀ m : ℕ, f^[m] 1 ≠ c := fun m ↦ by
    have := h0_ne (m + 1)
    rwa [Function.iterate_succ_apply, hf.map_zero] at this
  refine ⟨⟨lt_of_le_of_ne hxIcc.1 fun h0 ↦ h0_ne (k + 1) (h0 ▸ hx.2.2),
    lt_of_le_of_ne hxIcc.2 fun h1 ↦ h1_ne (k + 1) (h1.symm ▸ hx.2.2)⟩, hxc⟩

/-- Neither $0$ nor $1$ belongs to $C(f)$. -/
theorem zero_notMem_precriticalSet (hf : IsDecreasingLorenzMap f c) :
    (0 : ℝ) ∉ precriticalSet f c := by
  rw [mem_precriticalSet_iff]
  rintro ⟨_ | k, hk⟩
  · rw [hf.precriticalLevel_zero, mem_singleton_iff] at hk; exact hf.c_pos.ne hk
  · exact (hf.mem_Ioo_of_mem_precriticalLevel_succ hk).1.1.ne rfl

/-- Neither $0$ nor $1$ belongs to $C(f)$. -/
theorem one_notMem_precriticalSet (hf : IsDecreasingLorenzMap f c) :
    (1 : ℝ) ∉ precriticalSet f c := by
  rw [mem_precriticalSet_iff]
  rintro ⟨_ | k, hk⟩
  · rw [hf.precriticalLevel_zero, mem_singleton_iff] at hk; exact hf.c_lt_one.ne' hk
  · exact (hf.mem_Ioo_of_mem_precriticalLevel_succ hk).1.2.ne rfl

/-- Each level $C_k$ is finite with cardinality at most $2^k$. -/
theorem finite_and_natCard_precriticalLevel (hf : IsDecreasingLorenzMap f c) (k : ℕ) :
    (precriticalLevel f c k).Finite ∧ Nat.card (precriticalLevel f c k) ≤ 2 ^ k := by
  induction k with
  | zero =>
    rw [hf.precriticalLevel_zero]
    exact ⟨finite_singleton c, by simp⟩
  | succ k ih =>
    obtain ⟨hfin, hcard⟩ := ih
    let S := precriticalLevel f c k
    let L := {x ∈ Ico 0 c | f x ∈ S}
    let R := {x ∈ Ioc c 1 | f x ∈ S}
    have hsub : precriticalLevel f c (k + 1) ⊆ L ∪ R := by
      intro x hx
      obtain ⟨hxIcc, hxc, hfx⟩ := hf.mem_precriticalLevel_succ_iff.mp hx
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · exact Or.inl ⟨⟨hxIcc.1, hlt⟩, hfx⟩
      · exact Or.inr ⟨⟨hgt, hxIcc.2⟩, hfx⟩
    have hL_inj : InjOn f L := fun x hx y hy hxy ↦ hf.strictAntiOn_left.injOn hx.1 hy.1 hxy
    have hR_inj : InjOn f R := fun x hx y hy hxy ↦ hf.strictAntiOn_right.injOn hx.1 hy.1 hxy
    have hL_sub : f '' L ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hR_sub : f '' R ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hL_fin : L.Finite := (Set.finite_image_iff hL_inj).mp (hfin.subset hL_sub)
    have hR_fin : R.Finite := (Set.finite_image_iff hR_inj).mp (hfin.subset hR_sub)
    have hL_card : Nat.card L ≤ Nat.card S := by
      rw [← Nat.card_image_of_injOn hL_inj]
      exact Nat.card_mono hfin hL_sub
    have hR_card : Nat.card R ≤ Nat.card S := by
      rw [← Nat.card_image_of_injOn hR_inj]
      exact Nat.card_mono hfin hR_sub
    refine ⟨(hL_fin.union hR_fin).subset hsub, ?_⟩
    calc
      Nat.card (precriticalLevel f c (k + 1)) ≤ Nat.card (L ∪ R : Set ℝ) :=
        Nat.card_mono (hL_fin.union hR_fin) hsub
      _ ≤ Nat.card L + Nat.card R := Set.card_union_le L R
      _ ≤ Nat.card S + Nat.card S := add_le_add hL_card hR_card
      _ ≤ 2 ^ k + 2 ^ k := add_le_add hcard hcard
      _ = 2 ^ (k + 1) := by ring

/-- Every level $C_k$ is finite. -/
theorem finite_precriticalLevel (hf : IsDecreasingLorenzMap f c) (k : ℕ) :
    (precriticalLevel f c k).Finite :=
  (hf.finite_and_natCard_precriticalLevel k).1

/-- Cardinality bound $\# C_k \le 2^k$. -/
theorem natCard_precriticalLevel_le (hf : IsDecreasingLorenzMap f c) (k : ℕ) :
    Nat.card (precriticalLevel f c k) ≤ 2 ^ k :=
  (hf.finite_and_natCard_precriticalLevel k).2

/-- The precritical set $C(f)$ is countable. -/
theorem countable_precriticalSet (hf : IsDecreasingLorenzMap f c) :
    (precriticalSet f c).Countable :=
  countable_iUnion fun k ↦ (hf.finite_precriticalLevel k).countable

/-- Membership in $C(f)$ is backward-invariant on $[0, 1] \setminus \{c\}$. -/
theorem mem_precriticalSet_iff_of_ne (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) (hxc : x ≠ c) :
    x ∈ precriticalSet f c ↔ f x ∈ precriticalSet f c := by
  simp only [mem_precriticalSet_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, hf.mem_precriticalLevel_succ_iff.mpr ⟨hx, hxc, hk⟩⟩⟩
  rintro ⟨_ | k, hk⟩
  · rw [hf.precriticalLevel_zero, mem_singleton_iff] at hk; exact (hxc hk).elim
  · exact ⟨k, (hf.mem_precriticalLevel_succ_iff.mp hk).2.2⟩

/-- Any nontrivial open interval $(u, v)$ meets $\mathbb{R} \setminus C(f)$. -/
theorem nonempty_Ioo_sdiff_precriticalSet (hf : IsDecreasingLorenzMap f c) {u v : ℝ}
    (huv : u < v) : (Ioo u v \ precriticalSet f c).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact (not_le_of_gt huv) (Cardinal.Real.Ioo_countable_iff.mp (hf.countable_precriticalSet.mono h))

/-- Density of $[0, 1] \setminus C(f)$ in $[0, 1]$. -/
theorem Icc_subset_closure_sdiff_precriticalSet (hf : IsDecreasingLorenzMap f c) :
    Icc 0 1 ⊆ closure (Icc 0 1 \ precriticalSet f c) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hx_lt : x < 1
  · let v := min (x + ε) 1
    have hxv : x < v := lt_min (by linarith) hx_lt
    obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hxv
    refine ⟨y, ⟨⟨hx.1.trans hyIoo.1.le, hyIoo.2.le.trans (min_le_right _ _)⟩, hy_not⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hyIoo.1)]
    linarith [hyIoo.2, min_le_left (x + ε) 1]
  · have hx1 : x = 1 := le_antisymm hx.2 (not_lt.mp hx_lt)
    refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hf.one_notMem_precriticalSet⟩, ?_⟩
    simpa [hx1] using hε

end IsDecreasingLorenzMap

/-- Predicate for a topologically expansive decreasing Lorenz map: $f$ is a decreasing Lorenz map
with critical point $c \in (0, 1)$ and dense precritical set $C(f)$ in $[0, 1]$. -/
def IsExpansiveDecreasingLorenzMap (f : ℝ → ℝ) (c : ℝ) : Prop :=
  IsDecreasingLorenzMap f c ∧ Icc 0 1 ⊆ closure (precriticalSet f c)

theorem isExpansiveDecreasingLorenzMap_def (f : ℝ → ℝ) (c : ℝ) :
    IsExpansiveDecreasingLorenzMap f c =
      (IsDecreasingLorenzMap f c ∧ Icc 0 1 ⊆ closure (precriticalSet f c)) := rfl

theorem isExpansiveDecreasingLorenzMap_iff {f : ℝ → ℝ} {c : ℝ} :
    IsExpansiveDecreasingLorenzMap f c ↔
      IsDecreasingLorenzMap f c ∧ Icc 0 1 ⊆ closure (precriticalSet f c) := Iff.rfl

/-- Characterization of topological expansivity via intersection of $C(f)$ with every nonempty
open subinterval $(u, v) \subseteq [0, 1]$. -/
theorem isExpansiveDecreasingLorenzMap_iff_inter_Ioo {f : ℝ → ℝ} {c : ℝ} :
    IsExpansiveDecreasingLorenzMap f c ↔
      IsDecreasingLorenzMap f c ∧
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → (Ioo u v ∩ precriticalSet f c).Nonempty := by
  refine ⟨fun ⟨hf, hcl⟩ ↦ ⟨hf, fun u v hu huv hv ↦ ?_⟩,
    fun ⟨hf, hIoo⟩ ↦ ⟨hf, fun x hx ↦ ?_⟩⟩
  · let m := (u + v) / 2
    let δ := (v - u) / 2
    have hm : m ∈ Icc 0 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨y, hyC, hym⟩ := Metric.mem_closure_iff.mp (hcl hm) δ hδ
    rw [Real.dist_eq, abs_sub_lt_iff] at hym
    exact ⟨y, ⟨⟨by dsimp [m, δ] at hym; linarith, by dsimp [m, δ] at hym; linarith⟩, hyC⟩⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    by_cases hx0 : x = 0
    · obtain ⟨y, hyIoo, hyC⟩ := hIoo 0 (min ε 1) le_rfl (lt_min hε zero_lt_one) (min_le_right _ _)
      refine ⟨y, hyC, ?_⟩
      rw [hx0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hyIoo.1]
      exact hyIoo.2.trans_le (min_le_left _ _)
    · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      let u := max 0 (x - ε)
      have hux : u < x := max_lt hpos (by linarith)
      obtain ⟨y, hyIoo, hyC⟩ := hIoo u x (le_max_left _ _) hux hx.2
      refine ⟨y, hyC, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyIoo.2)]
      linarith [hyIoo.1, le_max_right 0 (x - ε)]

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Forgetfulness to `IsDecreasingLorenzMap`. -/
theorem isDecreasingLorenzMap (hf : IsExpansiveDecreasingLorenzMap f c) :
    IsDecreasingLorenzMap f c := hf.1

/-- Density of $C(f)$ in $[0, 1]$. -/
theorem Icc_subset_closure_precriticalSet (hf : IsExpansiveDecreasingLorenzMap f c) :
    Icc 0 1 ⊆ closure (precriticalSet f c) := hf.2

/-- Every nontrivial open subinterval $(u, v) \subseteq [0, 1]$ contains a precritical point. -/
theorem nonempty_Ioo_inter_precriticalSet (hf : IsExpansiveDecreasingLorenzMap f c) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : (Ioo u v ∩ precriticalSet f c).Nonempty :=
  (isExpansiveDecreasingLorenzMap_iff_inter_Ioo.mp hf).2 u v hu huv hv

end IsExpansiveDecreasingLorenzMap

/-! ### 3. Itineraries, one-sided limits, kneading space, and shift identities -/

/-- Symbolic itinerary $\tau_f(x) \in \{1, 2\}^{\mathbb{N}}$ of a point $x \in \mathbb{R}$,
assigning symbol $1$ when $f^i(x) < c$ and $2$ otherwise (faithful off $C(f)$). -/
noncomputable def itinerary (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℕ → Sym :=
  fun i ↦ if f^[i] x < c then .one else .two

theorem itinerary_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) (i : ℕ) :
    itinerary f c x i = if f^[i] x < c then .one else .two := rfl

@[simp, grind =] theorem itinerary_apply (f : ℝ → ℝ) (c : ℝ) (x : ℝ) (i : ℕ) :
    itinerary f c x i = if f^[i] x < c then .one else .two := rfl

/-- At time $0$, `itinerary f c x 0 = .one` iff $x < c$. -/
theorem itinerary_zero_eq_one_iff {f : ℝ → ℝ} {c x : ℝ} :
    itinerary f c x 0 = .one ↔ x < c := by
  simp only [itinerary_apply, Function.iterate_zero_apply]; split_ifs with h <;> simp [h]

/-- At time $0$, `itinerary f c x 0 = .two` iff $c \le x$. -/
theorem itinerary_zero_eq_two_iff {f : ℝ → ℝ} {c x : ℝ} :
    itinerary f c x 0 = .two ↔ c ≤ x := by
  rw [itinerary_apply, Function.iterate_zero_apply]
  split_ifs with h
  · exact iff_of_false (by decide) (not_le_of_gt h)
  · exact iff_of_true rfl (not_lt.mp h)

/-- Shift identity for raw itineraries: $\sigma(\tau_f(x)) = \tau_f(f(x))$. -/
theorem shift_one_itinerary (f : ℝ → ℝ) (c x : ℝ) :
    shift 1 (itinerary f c x) = itinerary f c (f x) := by
  ext i
  rw [shift_apply, itinerary_apply, itinerary_apply, add_comm, Function.iterate_add_apply,
    Function.iterate_one]

/-- Iterated shift identity for raw itineraries: $\sigma^n(\tau_f(x)) = \tau_f(f^n(x))$. -/
@[simp] theorem shift_itinerary (f : ℝ → ℝ) (c x : ℝ) (n : ℕ) :
    shift n (itinerary f c x) = itinerary f c (f^[n] x) := by
  ext i
  rw [shift_apply, itinerary_apply, itinerary_apply, add_comm, Function.iterate_add_apply]

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Itinerary at $0$ equals $(12)^\infty$. -/
@[simp] theorem itinerary_zero (hf : IsDecreasingLorenzMap f c) :
    itinerary f c 0 = eZero := by
  ext i
  rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [itinerary_apply, ← two_mul, hf.iterate_two_mul_zero r, ite_eq_left hf.c_pos,
      eZero_of_even (even_two_mul r)]
  · rw [itinerary_apply, hf.iterate_two_mul_add_one_zero r,
      ite_eq_right (not_lt_of_ge hf.c_lt_one.le), eZero_of_odd ⟨r, rfl⟩]

/-- Itinerary at $1$ equals $(21)^\infty$. -/
@[simp] theorem itinerary_one (hf : IsDecreasingLorenzMap f c) :
    itinerary f c 1 = eOne := by
  rw [← hf.map_zero, ← shift_one_itinerary, hf.itinerary_zero, shift_one_eZero]

private theorem continuousWithinAt_Ico_left (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ico 0 c) : ContinuousWithinAt f (Icc 0 1) x := by
  have hc : ContinuousWithinAt f (Ico 0 c) x := hf.continuousOn_left x hx
  have hmem : Ico 0 c ∈ 𝓝[Icc 0 1] x :=
    mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hx.2, fun _ hy ↦ ⟨hy.2.1, hy.1⟩⟩
  exact hc.mono_of_mem_nhdsWithin hmem

private theorem continuousWithinAt_Ioc_right (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioc c 1) : ContinuousWithinAt f (Icc 0 1) x := by
  have hc : ContinuousWithinAt f (Ioc c 1) x := hf.continuousOn_right x hx
  have hmem : Ioc c 1 ∈ 𝓝[Icc 0 1] x :=
    mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, hx.1, fun _ hy ↦ ⟨hy.1, hy.2.2⟩⟩
  exact hc.mono_of_mem_nhdsWithin hmem

private theorem continuousWithinAt_iterate_of_ne (hf : IsDecreasingLorenzMap f c) :
    ∀ k : ℕ, ∀ {x : ℝ}, x ∈ Icc 0 1 → (∀ j < k, f^[j] x ≠ c) →
      ContinuousWithinAt (f^[k]) (Icc 0 1) x
  | 0, x, _, _ => continuousWithinAt_id
  | k + 1, x, hx, hne => by
    have hx_ne : x ≠ c := by simpa using hne 0 (Nat.zero_lt_succ k)
    have hfx_cont : ContinuousWithinAt f (Icc 0 1) x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · exact hf.continuousWithinAt_Ico_left ⟨hx.1, hlt⟩
      · exact hf.continuousWithinAt_Ioc_right ⟨hgt, hx.2⟩
    have hfk_cont : ContinuousWithinAt (f^[k]) (Icc 0 1) (f x) :=
      hf.continuousWithinAt_iterate_of_ne k (hf.mapsTo hx) fun j hj ↦ by
        simpa [Function.iterate_succ_apply] using hne (j + 1) (Nat.succ_lt_succ hj)
    have hcomp := hfk_cont.comp hfx_cont (fun _ hy ↦ hf.mapsTo hy)
    simpa [Function.iterate_succ] using hcomp

private theorem exists_Ioo_itinerary_const_aux (hf : IsDecreasingLorenzMap f c) :
    ∀ n : ℕ,
      (∀ {x : ℝ}, x ∈ Ioc 0 1 → ∃ δ > 0, 0 ≤ x - δ ∧
        ∃ s : Sym, ∀ y ∈ Ioo (x - δ) x, itinerary f c y n = s) ∧
      (∀ {x : ℝ}, x ∈ Ico 0 1 → ∃ δ > 0, x + δ ≤ 1 ∧
        ∃ s : Sym, ∀ y ∈ Ioo x (x + δ), itinerary f c y n = s)
  | 0 => ⟨fun {x} hx ↦ by
      by_cases hxc : x ≤ c
      · refine ⟨x, hx.1, by linarith, .one, fun y hy ↦ ?_⟩
        exact itinerary_zero_eq_one_iff.mpr (hy.2.trans_le hxc)
      · exact ⟨x - c, sub_pos.mpr (not_le.mp hxc), by linarith [hf.c_pos], .two,
          fun y hy ↦ itinerary_zero_eq_two_iff.mpr (by linarith [hy.1])⟩,
    fun {x} hx ↦ by
      by_cases hxc : x < c
      · exact ⟨c - x, sub_pos.mpr hxc, by linarith [hf.c_lt_one], .one,
          fun y hy ↦ itinerary_zero_eq_one_iff.mpr (by linarith [hy.2])⟩
      · exact ⟨1 - x, sub_pos.mpr hx.2, by linarith, .two,
          fun y hy ↦ itinerary_zero_eq_two_iff.mpr ((not_lt.mp hxc).trans hy.1.le)⟩⟩
  | n + 1 => by
    obtain ⟨ihL, ihR⟩ := exists_Ioo_itinerary_const_aux hf n
    refine ⟨fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩
    · by_cases hxc : x = c
      · subst hxc
        obtain ⟨δ₁, hδ₁, _, s, hs⟩ := ihR hf.limLeft_mem_Ico
        have hmem : Ioo (limLeft f x) (limLeft f x + δ₁) ∈ 𝓝[>] (limLeft f x) :=
          Ioo_mem_nhdsGT (by linarith)
        have hpre : f ⁻¹' Ioo (limLeft f x) (limLeft f x + δ₁) ∈ 𝓝[<] x :=
          hf.tendsto_nhdsLT_nhdsGT_limLeft hmem
        obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx.1).mp hpre
        let a := max 0 u
        have hax : a < x := max_lt hx.1 hu
        refine ⟨x - a, sub_pos.mpr hax, by linarith [le_max_left 0 u], s, fun y hy ↦ ?_⟩
        rw [itinerary_apply, Function.iterate_succ_apply, ← itinerary_apply]
        have hyu : y ∈ Ioo u x := ⟨(le_max_right 0 u).trans_lt (by linarith [hy.1]), hy.2⟩
        exact hs (f y) (hsub hyu)
      · have htend : Tendsto f (𝓝[<] x) (𝓝[>] (f x)) := by
          by_cases hx1 : x = 1
          · simpa [hx1, hf.map_one] using hf.tendsto_nhdsLT_one
          · exact hf.tendsto_nhdsLT_of_ne ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩ hxc
        have hfx_Ico : f x ∈ Ico 0 1 := by
          rcases lt_or_gt_of_ne hxc with hlt | hgt
          · have hgt_lim := hf.limLeft_lt_apply ⟨hx.1.le, hlt⟩
            refine ⟨hf.limLeft_nonneg.trans hgt_lim.le, ?_⟩
            rw [← hf.map_zero]
            exact hf.strictAntiOn_left ⟨le_rfl, hf.c_pos⟩ ⟨hx.1.le, hlt⟩ hx.1
          · have hlt_lim := hf.apply_lt_limRight ⟨hgt, hx.2⟩
            exact ⟨(hf.mapsTo ⟨hx.1.le, hx.2⟩).1, hlt_lim.trans_le hf.limRight_le_one⟩
        obtain ⟨δ₁, hδ₁, _, s, hs⟩ := ihR hfx_Ico
        have hmem : Ioo (f x) (f x + δ₁) ∈ 𝓝[>] (f x) := Ioo_mem_nhdsGT (by linarith)
        have hpre : f ⁻¹' Ioo (f x) (f x + δ₁) ∈ 𝓝[<] x := htend hmem
        obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx.1).mp hpre
        let a := max 0 u
        have hax : a < x := max_lt hx.1 hu
        refine ⟨x - a, sub_pos.mpr hax, by linarith [le_max_left 0 u], s, fun y hy ↦ ?_⟩
        rw [itinerary_apply, Function.iterate_succ_apply, ← itinerary_apply]
        have hyu : y ∈ Ioo u x := ⟨(le_max_right 0 u).trans_lt (by linarith [hy.1]), hy.2⟩
        exact hs (f y) (hsub hyu)
    · by_cases hxc : x = c
      · subst hxc
        obtain ⟨δ₁, hδ₁, _, s, hs⟩ := ihL hf.limRight_mem_Ioc
        have hmem : Ioo (limRight f x - δ₁) (limRight f x) ∈ 𝓝[<] (limRight f x) :=
          Ioo_mem_nhdsLT (by linarith)
        have hpre : f ⁻¹' Ioo (limRight f x - δ₁) (limRight f x) ∈ 𝓝[>] x :=
          hf.tendsto_nhdsGT_nhdsLT_limRight hmem
        obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx.2).mp hpre
        let b := min 1 u
        have hxb : x < b := lt_min hx.2 hu
        refine ⟨b - x, sub_pos.mpr hxb, by linarith [min_le_left 1 u], s, fun y hy ↦ ?_⟩
        rw [itinerary_apply, Function.iterate_succ_apply, ← itinerary_apply]
        have hyu : y ∈ Ioo x u := ⟨hy.1, (by linarith [hy.2] : y < b).trans_le (min_le_right 1 u)⟩
        exact hs (f y) (hsub hyu)
      · have htend : Tendsto f (𝓝[>] x) (𝓝[<] (f x)) := by
          by_cases hx0 : x = 0
          · simpa [hx0, hf.map_zero] using hf.tendsto_nhdsGT_zero
          · exact hf.tendsto_nhdsGT_of_ne ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩ hxc
        have hfx_Ioc : f x ∈ Ioc 0 1 := by
          rcases lt_or_gt_of_ne hxc with hlt | hgt
          · have := hf.limLeft_lt_apply ⟨hx.1, hlt⟩
            exact ⟨hf.limLeft_nonneg.trans_lt this, (hf.mapsTo ⟨hx.1, hx.2.le⟩).2⟩
          · have := hf.apply_lt_limRight ⟨hgt, hx.2.le⟩
            have hpos : 0 < f x := by
              rw [← hf.map_one]
              exact hf.strictAntiOn_right ⟨hgt, hx.2.le⟩ ⟨hf.c_lt_one, le_rfl⟩ hx.2
            exact ⟨hpos, this.le.trans hf.limRight_le_one⟩
        obtain ⟨δ₁, hδ₁, _, s, hs⟩ := ihL hfx_Ioc
        have hmem : Ioo (f x - δ₁) (f x) ∈ 𝓝[<] (f x) := Ioo_mem_nhdsLT (by linarith)
        have hpre : f ⁻¹' Ioo (f x - δ₁) (f x) ∈ 𝓝[>] x := htend hmem
        obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx.2).mp hpre
        let b := min 1 u
        have hxb : x < b := lt_min hx.2 hu
        refine ⟨b - x, sub_pos.mpr hxb, by linarith [min_le_left 1 u], s, fun y hy ↦ ?_⟩
        rw [itinerary_apply, Function.iterate_succ_apply, ← itinerary_apply]
        have hyu : y ∈ Ioo x u := ⟨hy.1, (by linarith [hy.2] : y < b).trans_le (min_le_right 1 u)⟩
        exact hs (f y) (hsub hyu)

/-- For any $x \in (0, 1]$ and coordinate $i \in \mathbb{N}$, the $i$-th itinerary symbol is
constant on some open interval $(x - \delta, x) \subseteq [0, x)$. -/
theorem exists_Ioo_left_itinerary_coord_const (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioc 0 1) (i : ℕ) :
    ∃ δ > 0, 0 ≤ x - δ ∧ ∃ s : Sym, ∀ y ∈ Ioo (x - δ) x, itinerary f c y i = s :=
  (exists_Ioo_itinerary_const_aux hf i).1 hx

/-- For any $x \in [0, 1)$ and coordinate $i \in \mathbb{N}$, the $i$-th itinerary symbol is
constant on some open interval $(x, x + \delta) \subseteq (x, 1]$. -/
theorem exists_Ioo_right_itinerary_coord_const (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ico 0 1) (i : ℕ) :
    ∃ δ > 0, x + δ ≤ 1 ∧ ∃ s : Sym, ∀ y ∈ Ioo x (x + δ), itinerary f c y i = s :=
  (exists_Ioo_itinerary_const_aux hf i).2 hx

/-- For any $x \in (0, 1]$ and prefix length $N \in \mathbb{N}$, the length-$N$ prefix of
$\tau_f(y)$ is constant on some $(x - \delta, x) \subseteq [0, x)$. -/
theorem exists_Ioo_left_prefixWord_const (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioc 0 1) (N : ℕ) :
    ∃ δ > 0, 0 ≤ x - δ ∧
      ∃ w : Fin N → Sym, ∀ y ∈ Ioo (x - δ) x, prefixWord (itinerary f c y) N = w := by
  induction N with
  | zero =>
    refine ⟨x, hx.1, by linarith, Fin.elim0, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h0₁, w, hw⟩ := ih
    obtain ⟨δ₂, hδ₂, h0₂, s, hs⟩ := hf.exists_Ioo_left_itinerary_coord_const hx N
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, by linarith [min_le_left δ₁ δ₂],
      fun i ↦ if hi : i.1 < N then w ⟨i.1, hi⟩ else s, fun y hy ↦ funext fun i ↦ ?_⟩
    have hy₁ : y ∈ Ioo (x - δ₁) x := ⟨by linarith [hy.1, min_le_left δ₁ δ₂], hy.2⟩
    have hy₂ : y ∈ Ioo (x - δ₂) x := ⟨by linarith [hy.1, min_le_right δ₁ δ₂], hy.2⟩
    by_cases hi : i.1 < N
    · simp only [prefixWord_apply, dite_eq_left hi]
      exact congr_fun (hw y hy₁) ⟨i.1, hi⟩
    · have hi_eq : i.1 = N := by omega
      rw [prefixWord_apply, dite_eq_right hi, hi_eq]
      exact hs y hy₂

/-- For any $x \in [0, 1)$ and prefix length $N \in \mathbb{N}$, the length-$N$ prefix of
$\tau_f(y)$ is constant on some $(x, x + \delta) \subseteq (x, 1]$. -/
theorem exists_Ioo_right_prefixWord_const (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ico 0 1) (N : ℕ) :
    ∃ δ > 0, x + δ ≤ 1 ∧
      ∃ w : Fin N → Sym, ∀ y ∈ Ioo x (x + δ), prefixWord (itinerary f c y) N = w := by
  induction N with
  | zero =>
    refine ⟨1 - x, sub_pos.mpr hx.2, by linarith, Fin.elim0,
      fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h1₁, w, hw⟩ := ih
    obtain ⟨δ₂, hδ₂, h1₂, s, hs⟩ := hf.exists_Ioo_right_itinerary_coord_const hx N
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, by linarith [min_le_left δ₁ δ₂],
      fun i ↦ if hi : i.1 < N then w ⟨i.1, hi⟩ else s, fun y hy ↦ funext fun i ↦ ?_⟩
    have hy₁ : y ∈ Ioo x (x + δ₁) := ⟨hy.1, by linarith [hy.2, min_le_left δ₁ δ₂]⟩
    have hy₂ : y ∈ Ioo x (x + δ₂) := ⟨hy.1, by linarith [hy.2, min_le_right δ₁ δ₂]⟩
    by_cases hi : i.1 < N
    · simp only [prefixWord_apply, dite_eq_left hi]
      exact congr_fun (hw y hy₁) ⟨i.1, hi⟩
    · have hi_eq : i.1 = N := by omega
      rw [prefixWord_apply, dite_eq_right hi, hi_eq]
      exact hs y hy₂

/-- On $[0, 1] \setminus C(f)$, the itinerary map is continuous. -/
theorem continuousOn_itinerary_sdiff_precriticalSet (hf : IsDecreasingLorenzMap f c) :
    ContinuousOn (itinerary f c) (Icc 0 1 \ precriticalSet f c) := by
  refine continuousOn_pi.mpr fun i x ⟨hxIcc, hx_not⟩ ↦ ?_
  have hne : ∀ j < i + 1, f^[j] x ≠ c := fun j hj heq ↦ by
    apply hx_not
    have hex : ∃ m ≤ j, f^[m] x = c := ⟨j, le_rfl, heq⟩
    classical
    let m := Nat.find hex
    have hm_spec : m ≤ j ∧ f^[m] x = c := Nat.find_spec hex
    exact mem_precriticalSet_iff.mpr
      ⟨m, hxIcc, fun r hr heqr ↦ Nat.find_min hex hr ⟨hr.le.trans hm_spec.1, heqr⟩, hm_spec.2⟩
  have hcont : ContinuousWithinAt (fun y ↦ f^[i] y) (Icc 0 1) x :=
    hf.continuousWithinAt_iterate_of_ne i hxIcc fun j hj ↦ hne j (hj.trans (Nat.lt_succ_self i))
  have hfix_ne : f^[i] x ≠ c := hne i (Nat.lt_succ_self i)
  have hev_lt_gt : ∀ᶠ y in 𝓝[Icc 0 1] x, (f^[i] y < c ↔ f^[i] x < c) := by
    rcases lt_or_gt_of_ne hfix_ne with hlt | hgt
    · filter_upwards [hcont (isOpen_Iio.mem_nhds hlt)] with y hy
      exact iff_of_true hy hlt
    · filter_upwards [hcont (isOpen_Ioi.mem_nhds hgt)] with y hy
      exact iff_of_false (not_lt_of_gt hy) (not_lt_of_gt hgt)
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  filter_upwards [nhdsWithin_mono x sdiff_subset hev_lt_gt] with y hy
  simp only [itinerary_apply, hy]

end IsDecreasingLorenzMap

/-- Lower one-sided itinerary $\tau_f(x-) = \lim_{y \uparrow x} \tau_f(y)$ (defined for $x > 0$ via
the left filter limit `Filter.limUnder (𝓝[<] x) (itinerary f c)` and for $x \le 0$ via the interior
right limit at $0$). -/
noncomputable def lowerItinerary (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℕ → Sym :=
  if 0 < x then Filter.limUnder (𝓝[<] x) (itinerary f c)
  else Filter.limUnder (𝓝[>] (0 : ℝ)) (itinerary f c)

/-- Upper one-sided itinerary $\tau_f(x+) = \lim_{y \downarrow x} \tau_f(y)$ (defined for $x < 1$
via the right filter limit `Filter.limUnder (𝓝[>] x) (itinerary f c)` and for $x \ge 1$ via the
interior left limit at $1$). -/
noncomputable def upperItinerary (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℕ → Sym :=
  if x < 1 then Filter.limUnder (𝓝[>] x) (itinerary f c)
  else Filter.limUnder (𝓝[<] (1 : ℝ)) (itinerary f c)

theorem lowerItinerary_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    lowerItinerary f c x =
      if 0 < x then Filter.limUnder (𝓝[<] x) (itinerary f c)
      else Filter.limUnder (𝓝[>] (0 : ℝ)) (itinerary f c) := rfl

theorem upperItinerary_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    upperItinerary f c x =
      if x < 1 then Filter.limUnder (𝓝[>] x) (itinerary f c)
      else Filter.limUnder (𝓝[<] (1 : ℝ)) (itinerary f c) := rfl

/-- Left critical kneading invariant $k_-(f) = \tau_f(c-)$. -/
noncomputable def kneadingNeg (f : ℝ → ℝ) (c : ℝ) : ℕ → Sym := lowerItinerary f c c

theorem kneadingNeg_def (f : ℝ → ℝ) (c : ℝ) : kneadingNeg f c = lowerItinerary f c c := rfl

/-- Right critical kneading invariant $k_+(f) = \tau_f(c+)$. -/
noncomputable def kneadingPos (f : ℝ → ℝ) (c : ℝ) : ℕ → Sym := upperItinerary f c c

theorem kneadingPos_def (f : ℝ → ℝ) (c : ℝ) : kneadingPos f c = upperItinerary f c c := rfl

/-- Kneading space (decreasing Lorenz shift) $\Omega(f) = \{\tau_f(x\pm) : x \in [0, 1]\}$. -/
def kneadingSpace (f : ℝ → ℝ) (c : ℝ) : Set (ℕ → Sym) :=
  {ω | ∃ x ∈ Icc 0 1, ω = lowerItinerary f c x ∨ ω = upperItinerary f c x}

theorem kneadingSpace_def (f : ℝ → ℝ) (c : ℝ) :
    kneadingSpace f c =
      {ω | ∃ x ∈ Icc 0 1, ω = lowerItinerary f c x ∨ ω = upperItinerary f c x} := rfl

@[simp] theorem mem_kneadingSpace_iff {f : ℝ → ℝ} {c : ℝ} {ω : ℕ → Sym} :
    ω ∈ kneadingSpace f c ↔ ∃ x ∈ Icc 0 1, ω = lowerItinerary f c x ∨ ω = upperItinerary f c x :=
  Iff.rfl

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- For every $x \in (0, 1]$, `itinerary f c` converges along `𝓝[<] x` to `lowerItinerary f c x`. -/
theorem tendsto_itinerary_nhdsLT (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    Tendsto (itinerary f c) (𝓝[<] x) (𝓝 (lowerItinerary f c x)) := by
  have hex : ∃ ω : ℕ → Sym, Tendsto (itinerary f c) (𝓝[<] x) (𝓝 ω) := by
    have hspec : ∀ i : ℕ, ∃ s : Sym, ∃ δ > 0, ∀ y ∈ Ioo (x - δ) x, itinerary f c y i = s :=
      fun i ↦ let ⟨δ, hδ, _, s, hs⟩ := hf.exists_Ioo_left_itinerary_coord_const hx i
        ⟨s, δ, hδ, hs⟩
    let ω : ℕ → Sym := fun i ↦ (hspec i).choose
    refine ⟨ω, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    obtain ⟨δ, hδ, hs⟩ := (hspec i).choose_spec
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [Ioo_mem_nhdsLT (by linarith : x - δ < x)] with y hy
    exact hs y hy
  obtain ⟨ω, hω⟩ := hex
  have hlim : lowerItinerary f c x = ω := by
    rw [lowerItinerary_def, ite_eq_left hx.1]
    exact hω.limUnder_eq
  simpa [hlim] using hω

/-- For every $x \in [0, 1)$, `itinerary f c` converges along `𝓝[>] x` to `upperItinerary f c x`. -/
theorem tendsto_itinerary_nhdsGT (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ico 0 1) :
    Tendsto (itinerary f c) (𝓝[>] x) (𝓝 (upperItinerary f c x)) := by
  have hex : ∃ ω : ℕ → Sym, Tendsto (itinerary f c) (𝓝[>] x) (𝓝 ω) := by
    have hspec : ∀ i : ℕ, ∃ s : Sym, ∃ δ > 0, ∀ y ∈ Ioo x (x + δ), itinerary f c y i = s :=
      fun i ↦ let ⟨δ, hδ, _, s, hs⟩ := hf.exists_Ioo_right_itinerary_coord_const hx i
        ⟨s, δ, hδ, hs⟩
    let ω : ℕ → Sym := fun i ↦ (hspec i).choose
    refine ⟨ω, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    obtain ⟨δ, hδ, hs⟩ := (hspec i).choose_spec
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + δ)] with y hy
    exact hs y hy
  obtain ⟨ω, hω⟩ := hex
  have hlim : upperItinerary f c x = ω := by
    rw [upperItinerary_def, ite_eq_left hx.2]
    exact hω.limUnder_eq
  simpa [hlim] using hω

/-- Convergence of `itinerary f c` restricted to `[0, 1] \ C(f)` along `𝓝[<] x`. -/
theorem tendsto_itinerary_nhdsLT_sdiff (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    Tendsto (itinerary f c) (𝓝[<] x ⊓ 𝓟 (Icc 0 1 \ precriticalSet f c))
      (𝓝 (lowerItinerary f c x)) :=
  (hf.tendsto_itinerary_nhdsLT hx).mono_left inf_le_left

/-- Convergence of `itinerary f c` restricted to `[0, 1] \ C(f)` along `𝓝[>] x`. -/
theorem tendsto_itinerary_nhdsGT_sdiff (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ico 0 1) :
    Tendsto (itinerary f c) (𝓝[>] x ⊓ 𝓟 (Icc 0 1 \ precriticalSet f c))
      (𝓝 (upperItinerary f c x)) :=
  (hf.tendsto_itinerary_nhdsGT hx).mono_left inf_le_left

/-- Every nonempty left neighborhood `(x - δ, x)` of `x ∈ Ioc 0 1` meets `[0, 1] \ C(f)`,
yielding non-precritical points with prescribed prefix of `lowerItinerary f c x`. -/
theorem exists_mem_Ioo_sdiff_prefixWord_lower (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioc 0 1) (N : ℕ) :
    ∃ y ∈ Ioo 0 x \ precriticalSet f c,
      prefixWord (itinerary f c y) N = prefixWord (lowerItinerary f c x) N := by
  have htend := hf.tendsto_itinerary_nhdsLT hx
  have hpre : (fun u ↦ prefixWord u N) ⁻¹' {prefixWord (lowerItinerary f c x) N} ∈
      𝓝 (lowerItinerary f c x) :=
    ((isOpen_discrete _).preimage (continuous_prefixWord N)).mem_nhds rfl
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx.1).mp (htend hpre)
  let a := max 0 u
  have hax : a < x := max_lt hx.1 hu
  obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hax
  refine ⟨y, ⟨⟨(le_max_left 0 u).trans_lt hyIoo.1, hyIoo.2⟩, hy_not⟩, ?_⟩
  exact hsub ⟨(le_max_right 0 u).trans_lt hyIoo.1, hyIoo.2⟩

/-- Every nonempty right neighborhood `(x, x + δ)` of `x ∈ Ico 0 1` meets `[0, 1] \ C(f)`,
yielding non-precritical points with prescribed prefix of `upperItinerary f c x`. -/
theorem exists_mem_Ioo_sdiff_prefixWord_upper (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ico 0 1) (N : ℕ) :
    ∃ y ∈ Ioo x 1 \ precriticalSet f c,
      prefixWord (itinerary f c y) N = prefixWord (upperItinerary f c x) N := by
  have htend := hf.tendsto_itinerary_nhdsGT hx
  have hpre : (fun u ↦ prefixWord u N) ⁻¹' {prefixWord (upperItinerary f c x) N} ∈
      𝓝 (upperItinerary f c x) :=
    ((isOpen_discrete _).preimage (continuous_prefixWord N)).mem_nhds rfl
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx.2).mp (htend hpre)
  let b := min 1 u
  have hxb : x < b := lt_min hx.2 hu
  obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hxb
  refine ⟨y, ⟨⟨hyIoo.1, hyIoo.2.trans_le (min_le_left 1 u)⟩, hy_not⟩, ?_⟩
  exact hsub ⟨hyIoo.1, hyIoo.2.trans_le (min_le_right 1 u)⟩

/-- Off the precritical set $C(f)$, the lower one-sided itinerary equals `itinerary f c x`. -/
theorem lowerItinerary_eq_itinerary (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1 \ precriticalSet f c) : lowerItinerary f c x = itinerary f c x := by
  have hcont := hf.continuousOn_itinerary_sdiff_precriticalSet x hx
  have htend : Tendsto (itinerary f c) (𝓝[Icc 0 1 \ precriticalSet f c] x)
      (𝓝 (itinerary f c x)) := hcont.tendsto
  ext i
  rcases hx.1.1.eq_or_lt with h0 | hx_pos
  · subst h0
    have htend0 : Tendsto (itinerary f c) (𝓝[>] (0 : ℝ)) (𝓝 (upperItinerary f c 0)) :=
      hf.tendsto_itinerary_nhdsGT ⟨le_rfl, zero_lt_one⟩
    have hpre_l : (fun u ↦ itinerary f c u i) ⁻¹' {upperItinerary f c 0 i} ∈ 𝓝[>] (0 : ℝ) :=
      ((continuous_apply i).tendsto _).comp htend0 |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    have hpre_r : (fun u ↦ itinerary f c u i) ⁻¹' {itinerary f c 0 i} ∈
        𝓝[Icc 0 1 \ precriticalSet f c] (0 : ℝ) :=
      ((continuous_apply i).tendsto _).comp htend |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).mp hpre_l
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre_r
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let b := min (min u₁ 1) ε
    have hb : 0 < b := lt_min (lt_min hu₁ zero_lt_one) hε
    obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hb
    have hy_u₁ : y < u₁ := hyIoo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy₁ : y ∈ Ioo 0 u₁ := ⟨hyIoo.1, hy_u₁⟩
    have hy_le1 : y ≤ 1 := hyIoo.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hy_in : y ∈ V ∩ (Icc 0 1 \ precriticalSet f c) := by
      refine ⟨hball ?_, ⟨⟨hyIoo.1.le, hy_le1⟩, hy_not⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hyIoo.1]
      exact hyIoo.2.trans_le (min_le_right _ _)
    have heq : lowerItinerary f c 0 = upperItinerary f c 0 := by
      rw [lowerItinerary_def, ite_eq_right (lt_irrefl 0), upperItinerary_def,
        ite_eq_left zero_lt_one]
    rw [heq]
    exact (hsub₁ hy₁).symm.trans (hV_sub hy_in)
  · have htendx : Tendsto (itinerary f c) (𝓝[<] x) (𝓝 (lowerItinerary f c x)) :=
      hf.tendsto_itinerary_nhdsLT ⟨hx_pos, hx.1.2⟩
    have hpre_l : (fun u ↦ itinerary f c u i) ⁻¹' {lowerItinerary f c x i} ∈ 𝓝[<] x :=
      ((continuous_apply i).tendsto _).comp htendx |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    have hpre_r : (fun u ↦ itinerary f c u i) ⁻¹' {itinerary f c x i} ∈
        𝓝[Icc 0 1 \ precriticalSet f c] x :=
      ((continuous_apply i).tendsto _).comp htend |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp hpre_l
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre_r
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let a := max (max u₁ 0) (x - ε)
    have ha : a < x := max_lt (max_lt hu₁ hx_pos) (by linarith)
    obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet ha
    have ha_y : max u₁ 0 < y := (le_max_left _ _).trans_lt hyIoo.1
    have hy₁ : y ∈ Ioo u₁ x := ⟨(le_max_left u₁ 0).trans_lt ha_y, hyIoo.2⟩
    have hy_in : y ∈ V ∩ (Icc 0 1 \ precriticalSet f c) := by
      refine ⟨hball ?_, ⟨⟨(le_max_right u₁ 0).trans ha_y.le, hyIoo.2.le.trans hx.1.2⟩, hy_not⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hyIoo.2], by linarith [hyIoo.1, le_max_right (max u₁ 0) (x - ε)]⟩
    exact (hsub₁ hy₁).symm.trans (hV_sub hy_in)

/-- Off the precritical set $C(f)$, the upper one-sided itinerary equals `itinerary f c x`. -/
theorem upperItinerary_eq_itinerary (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1 \ precriticalSet f c) : upperItinerary f c x = itinerary f c x := by
  have hcont := hf.continuousOn_itinerary_sdiff_precriticalSet x hx
  have htend : Tendsto (itinerary f c) (𝓝[Icc 0 1 \ precriticalSet f c] x)
      (𝓝 (itinerary f c x)) := hcont.tendsto
  ext i
  rcases hx.1.2.eq_or_lt with h1 | hx_lt
  · subst h1
    have htend1 : Tendsto (itinerary f c) (𝓝[<] (1 : ℝ)) (𝓝 (lowerItinerary f c 1)) :=
      hf.tendsto_itinerary_nhdsLT ⟨zero_lt_one, le_rfl⟩
    have hpre_l : (fun u ↦ itinerary f c u i) ⁻¹' {lowerItinerary f c 1 i} ∈ 𝓝[<] (1 : ℝ) :=
      ((continuous_apply i).tendsto _).comp htend1 |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    have hpre_r : (fun u ↦ itinerary f c u i) ⁻¹' {itinerary f c 1 i} ∈
        𝓝[Icc 0 1 \ precriticalSet f c] (1 : ℝ) :=
      ((continuous_apply i).tendsto _).comp htend |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp hpre_l
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre_r
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let a := max (max u₁ 0) (1 - ε)
    have ha : a < 1 := max_lt (max_lt hu₁ zero_lt_one) (by linarith)
    obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet ha
    have ha_y : max u₁ 0 < y := (le_max_left _ _).trans_lt hyIoo.1
    have hy₁ : y ∈ Ioo u₁ 1 := ⟨(le_max_left u₁ 0).trans_lt ha_y, hyIoo.2⟩
    have hy_in : y ∈ V ∩ (Icc 0 1 \ precriticalSet f c) := by
      refine ⟨hball ?_, ⟨⟨(le_max_right u₁ 0).trans ha_y.le, hyIoo.2.le⟩, hy_not⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hyIoo.2], by linarith [hyIoo.1, le_max_right (max u₁ 0) (1 - ε)]⟩
    have heq : upperItinerary f c 1 = lowerItinerary f c 1 := by
      rw [upperItinerary_def, ite_eq_right (lt_irrefl 1), lowerItinerary_def,
        ite_eq_left zero_lt_one]
    rw [heq]
    exact (hsub₁ hy₁).symm.trans (hV_sub hy_in)
  · have htendx : Tendsto (itinerary f c) (𝓝[>] x) (𝓝 (upperItinerary f c x)) :=
      hf.tendsto_itinerary_nhdsGT ⟨hx.1.1, hx_lt⟩
    have hpre_l : (fun u ↦ itinerary f c u i) ⁻¹' {upperItinerary f c x i} ∈ 𝓝[>] x :=
      ((continuous_apply i).tendsto _).comp htendx |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    have hpre_r : (fun u ↦ itinerary f c u i) ⁻¹' {itinerary f c x i} ∈
        𝓝[Icc 0 1 \ precriticalSet f c] x :=
      ((continuous_apply i).tendsto _).comp htend |>.eventually_mem
        ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt).mp hpre_l
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre_r
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let b := min (min u₁ 1) (x + ε)
    have hb : x < b := lt_min (lt_min hu₁ hx_lt) (by linarith)
    obtain ⟨y, hyIoo, hy_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hb
    have hy_u₁ : y < u₁ := hyIoo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy₁ : y ∈ Ioo x u₁ := ⟨hyIoo.1, hy_u₁⟩
    have hy_le1 : y ≤ 1 := hyIoo.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hy_in : y ∈ V ∩ (Icc 0 1 \ precriticalSet f c) := by
      refine ⟨hball ?_, ⟨⟨hx.1.1.trans hyIoo.1.le, hy_le1⟩, hy_not⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hyIoo.2, min_le_right (min u₁ 1) (x + ε)], by linarith [hyIoo.1]⟩
    exact (hsub₁ hy₁).symm.trans (hV_sub hy_in)

/-- Endpoint lower itinerary at $0$ is $(12)^\infty$. -/
@[simp] theorem lowerItinerary_zero (hf : IsDecreasingLorenzMap f c) :
    lowerItinerary f c 0 = eZero := by
  rw [hf.lowerItinerary_eq_itinerary ⟨⟨le_rfl, zero_le_one⟩, hf.zero_notMem_precriticalSet⟩,
    hf.itinerary_zero]

/-- Endpoint upper itinerary at $0$ is $(12)^\infty$. -/
@[simp] theorem upperItinerary_zero (hf : IsDecreasingLorenzMap f c) :
    upperItinerary f c 0 = eZero := by
  rw [hf.upperItinerary_eq_itinerary ⟨⟨le_rfl, zero_le_one⟩, hf.zero_notMem_precriticalSet⟩,
    hf.itinerary_zero]

/-- Endpoint lower itinerary at $1$ is $(21)^\infty$. -/
@[simp] theorem lowerItinerary_one (hf : IsDecreasingLorenzMap f c) :
    lowerItinerary f c 1 = eOne := by
  rw [hf.lowerItinerary_eq_itinerary ⟨⟨zero_le_one, le_rfl⟩, hf.one_notMem_precriticalSet⟩,
    hf.itinerary_one]

/-- Endpoint upper itinerary at $1$ is $(21)^\infty$. -/
@[simp] theorem upperItinerary_one (hf : IsDecreasingLorenzMap f c) :
    upperItinerary f c 1 = eOne := by
  rw [hf.upperItinerary_eq_itinerary ⟨⟨zero_le_one, le_rfl⟩, hf.one_notMem_precriticalSet⟩,
    hf.itinerary_one]

/-- Lower itinerary at $x \in (0, c]$ begins with symbol `.one`. -/
theorem lowerItinerary_zero_eq_one (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioc 0 c) :
    lowerItinerary f c x 0 = .one := by
  have htend := ((continuous_apply 0).tendsto _).comp
    (hf.tendsto_itinerary_nhdsLT ⟨hx.1, hx.2.trans hf.c_lt_one.le⟩)
  have hev : ∀ᶠ y in 𝓝[<] x, itinerary f c y 0 = .one := by
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact itinerary_zero_eq_one_iff.mpr (hy.2.trans_le hx.2)
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Lower itinerary at $x \in (c, 1]$ begins with symbol `.two`. -/
theorem lowerItinerary_zero_eq_two (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ioc c 1) :
    lowerItinerary f c x 0 = .two := by
  have htend := ((continuous_apply 0).tendsto _).comp
    (hf.tendsto_itinerary_nhdsLT ⟨hf.c_pos.trans hx.1, hx.2⟩)
  have hev : ∀ᶠ y in 𝓝[<] x, itinerary f c y 0 = .two := by
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact itinerary_zero_eq_two_iff.mpr hy.1.le
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Upper itinerary at $x \in [0, c)$ begins with symbol `.one`. -/
theorem upperItinerary_zero_eq_one (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ico 0 c) :
    upperItinerary f c x 0 = .one := by
  have htend := ((continuous_apply 0).tendsto _).comp
    (hf.tendsto_itinerary_nhdsGT ⟨hx.1, hx.2.trans hf.c_lt_one⟩)
  have hev : ∀ᶠ y in 𝓝[>] x, itinerary f c y 0 = .one := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    exact itinerary_zero_eq_one_iff.mpr hy.2
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Upper itinerary at $x \in [c, 1)$ begins with symbol `.two`. -/
theorem upperItinerary_zero_eq_two (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Ico c 1) :
    upperItinerary f c x 0 = .two := by
  have htend := ((continuous_apply 0).tendsto _).comp
    (hf.tendsto_itinerary_nhdsGT ⟨hf.c_pos.le.trans hx.1, hx.2⟩)
  have hev : ∀ᶠ y in 𝓝[>] x, itinerary f c y 0 = .two := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    exact itinerary_zero_eq_two_iff.mpr (hx.1.trans hy.1.le)
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Left kneading invariant $k_-(f)$ begins with symbol $1$. -/
@[simp] theorem kneadingNeg_zero (hf : IsDecreasingLorenzMap f c) : kneadingNeg f c 0 = .one :=
  hf.lowerItinerary_zero_eq_one ⟨hf.c_pos, le_rfl⟩

/-- Right kneading invariant $k_+(f)$ begins with symbol $2$. -/
@[simp] theorem kneadingPos_zero (hf : IsDecreasingLorenzMap f c) : kneadingPos f c 0 = .two :=
  hf.upperItinerary_zero_eq_two ⟨le_rfl, hf.c_lt_one⟩

/-- One-sided shift identity (lower to upper) on $(0, 1) \setminus \{c\}$:
$\tau_f(f(x)+) = \sigma(\tau_f(x-))$. -/
theorem upperItinerary_apply_eq_shift_lower (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hne : x ≠ c) :
    upperItinerary f c (f x) = shift 1 (lowerItinerary f c x) := by
  have hfx_Ico : f x ∈ Ico 0 1 := by
    have hfx := hf.apply_mem_Ioo_of_ne hx hne
    exact ⟨hfx.1.le, hfx.2⟩
  have htend_l : Tendsto (fun y ↦ shift 1 (itinerary f c y)) (𝓝[<] x)
      (𝓝 (shift 1 (lowerItinerary f c x))) :=
    (continuous_shift 1).continuousAt.tendsto.comp (hf.tendsto_itinerary_nhdsLT ⟨hx.1, hx.2.le⟩)
  have htend_r : Tendsto (fun y ↦ itinerary f c (f y)) (𝓝[<] x) (𝓝 (upperItinerary f c (f x))) :=
    (hf.tendsto_itinerary_nhdsGT hfx_Ico).comp (hf.tendsto_nhdsLT_of_ne hx hne)
  simp only [shift_one_itinerary] at htend_l
  exact (tendsto_nhds_unique htend_l htend_r).symm

/-- One-sided shift identity (upper to lower) on $(0, 1) \setminus \{c\}$:
$\tau_f(f(x)-) = \sigma(\tau_f(x+))$. -/
theorem lowerItinerary_apply_eq_shift_upper (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hne : x ≠ c) :
    lowerItinerary f c (f x) = shift 1 (upperItinerary f c x) := by
  have hfx_Ioc : f x ∈ Ioc 0 1 := by
    have hfx := hf.apply_mem_Ioo_of_ne hx hne
    exact ⟨hfx.1, hfx.2.le⟩
  have htend_l : Tendsto (fun y ↦ shift 1 (itinerary f c y)) (𝓝[>] x)
      (𝓝 (shift 1 (upperItinerary f c x))) :=
    (continuous_shift 1).continuousAt.tendsto.comp (hf.tendsto_itinerary_nhdsGT ⟨hx.1.le, hx.2⟩)
  have htend_r : Tendsto (fun y ↦ itinerary f c (f y)) (𝓝[>] x) (𝓝 (lowerItinerary f c (f x))) :=
    (hf.tendsto_itinerary_nhdsLT hfx_Ioc).comp (hf.tendsto_nhdsGT_of_ne hx hne)
  simp only [shift_one_itinerary] at htend_l
  exact (tendsto_nhds_unique htend_l htend_r).symm

/-- Critical left branch-limit shift identity $\tau_f(f(c-)+) = \sigma(k_-)$. -/
theorem upperItinerary_limLeft_eq_shift_kneadingNeg (hf : IsDecreasingLorenzMap f c) :
    upperItinerary f c (limLeft f c) = shift 1 (kneadingNeg f c) := by
  have htend_l : Tendsto (fun y ↦ shift 1 (itinerary f c y)) (𝓝[<] c)
      (𝓝 (shift 1 (kneadingNeg f c))) :=
    (continuous_shift 1).continuousAt.tendsto.comp
      (hf.tendsto_itinerary_nhdsLT ⟨hf.c_pos, hf.c_lt_one.le⟩)
  have htend_r : Tendsto (fun y ↦ itinerary f c (f y)) (𝓝[<] c)
      (𝓝 (upperItinerary f c (limLeft f c))) :=
    (hf.tendsto_itinerary_nhdsGT hf.limLeft_mem_Ico).comp hf.tendsto_nhdsLT_nhdsGT_limLeft
  simp only [shift_one_itinerary] at htend_l
  exact (tendsto_nhds_unique htend_l htend_r).symm

/-- Critical right branch-limit shift identity $\tau_f(f(c+)-) = \sigma(k_+)$. -/
theorem lowerItinerary_limRight_eq_shift_kneadingPos (hf : IsDecreasingLorenzMap f c) :
    lowerItinerary f c (limRight f c) = shift 1 (kneadingPos f c) := by
  have htend_l : Tendsto (fun y ↦ shift 1 (itinerary f c y)) (𝓝[>] c)
      (𝓝 (shift 1 (kneadingPos f c))) :=
    (continuous_shift 1).continuousAt.tendsto.comp
      (hf.tendsto_itinerary_nhdsGT ⟨hf.c_pos.le, hf.c_lt_one⟩)
  have htend_r : Tendsto (fun y ↦ itinerary f c (f y)) (𝓝[>] c)
      (𝓝 (lowerItinerary f c (limRight f c))) :=
    (hf.tendsto_itinerary_nhdsLT hf.limRight_mem_Ioc).comp hf.tendsto_nhdsGT_nhdsLT_limRight
  simp only [shift_one_itinerary] at htend_l
  exact (tendsto_nhds_unique htend_l htend_r).symm

/-- Lower itinerary of $x \in [0, 1]$ belongs to `kneadingSpace f c`. -/
theorem lowerItinerary_mem_kneadingSpace (_hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) : lowerItinerary f c x ∈ kneadingSpace f c :=
  ⟨x, hx, Or.inl rfl⟩

/-- Upper itinerary of $x \in [0, 1]$ belongs to `kneadingSpace f c`. -/
theorem upperItinerary_mem_kneadingSpace (_hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) : upperItinerary f c x ∈ kneadingSpace f c :=
  ⟨x, hx, Or.inr rfl⟩

/-- Left kneading invariant belongs to `kneadingSpace f c`. -/
theorem kneadingNeg_mem_kneadingSpace (hf : IsDecreasingLorenzMap f c) :
    kneadingNeg f c ∈ kneadingSpace f c :=
  hf.lowerItinerary_mem_kneadingSpace hf.c_mem_Icc

/-- Right kneading invariant belongs to `kneadingSpace f c`. -/
theorem kneadingPos_mem_kneadingSpace (hf : IsDecreasingLorenzMap f c) :
    kneadingPos f c ∈ kneadingSpace f c :=
  hf.upperItinerary_mem_kneadingSpace hf.c_mem_Icc

/-- Precritical word characterization on $C_k$: for $x \in C_k$ ($k$ even),
$\tau_f(x-) = w \, k_-$ and $\tau_f(x+) = w \, k_+$; for $k$ odd,
$\tau_f(x-) = w \, k_+$ and $\tau_f(x+) = w \, k_-$, where $w$ is the length-$k$ branch prefix of
$\tau_f(x)$. -/
theorem lower_upper_itinerary_of_mem_precriticalLevel (hf : IsDecreasingLorenzMap f c) :
    ∀ k : ℕ, ∀ {x : ℝ}, x ∈ precriticalLevel f c k →
      (Even k →
        lowerItinerary f c x = prependWord (prefixWord (itinerary f c x) k) (kneadingNeg f c) ∧
        upperItinerary f c x = prependWord (prefixWord (itinerary f c x) k) (kneadingPos f c)) ∧
      (Odd k →
        lowerItinerary f c x = prependWord (prefixWord (itinerary f c x) k) (kneadingPos f c) ∧
        upperItinerary f c x = prependWord (prefixWord (itinerary f c x) k) (kneadingNeg f c))
  | 0, x, hx => by
    rw [hf.precriticalLevel_zero, mem_singleton_iff] at hx; subst hx
    refine ⟨fun _ ↦ ?_, fun h ↦ (Nat.not_odd_zero h).elim⟩
    simp [kneadingNeg_def, kneadingPos_def]
  | k + 1, x, hx => by
    obtain ⟨hxIoo, hxc⟩ := hf.mem_Ioo_of_mem_precriticalLevel_succ hx
    obtain ⟨_, _, hfx⟩ := hf.mem_precriticalLevel_succ_iff.mp hx
    have ih := hf.lower_upper_itinerary_of_mem_precriticalLevel k hfx
    have hlow := hf.lowerItinerary_apply_eq_shift_upper hxIoo hxc
    have hupp := hf.upperItinerary_apply_eq_shift_lower hxIoo hxc
    have h0L : lowerItinerary f c x 0 = itinerary f c x 0 := by
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · rw [hf.lowerItinerary_zero_eq_one ⟨hxIoo.1, hlt.le⟩, itinerary_zero_eq_one_iff.mpr hlt]
      · rw [hf.lowerItinerary_zero_eq_two ⟨hgt, hxIoo.2.le⟩, itinerary_zero_eq_two_iff.mpr hgt.le]
    have h0U : upperItinerary f c x 0 = itinerary f c x 0 := by
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · rw [hf.upperItinerary_zero_eq_one ⟨hxIoo.1.le, hlt⟩, itinerary_zero_eq_one_iff.mpr hlt]
      · rw [hf.upperItinerary_zero_eq_two ⟨hgt.le, hxIoo.2⟩, itinerary_zero_eq_two_iff.mpr hgt.le]
    have hpre_eq : ∀ z : ℕ → Sym,
        consSym (itinerary f c x 0) (prependWord (prefixWord (itinerary f c (f x)) k) z) =
          prependWord (prefixWord (itinerary f c x) (k + 1)) z := by
      intro z
      rw [prependWord_succ_consSym]
      exact congrArg (fun w ↦ consSym (itinerary f c x 0) (prependWord w z))
        (funext fun i ↦ by
          rw [prefixWord_apply, ← shift_one_itinerary, shift_apply, add_comm]; rfl)
    refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
    · have hk_odd : Odd k := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at he
      obtain ⟨hfxL, hfxU⟩ := ih.2 hk_odd
      refine ⟨?_, ?_⟩
      · rw [← consSym_head_shift_one (lowerItinerary f c x), h0L, ← hupp, hfxU, hpre_eq]
      · rw [← consSym_head_shift_one (upperItinerary f c x), h0U, ← hlow, hfxL, hpre_eq]
    · have hk_even : Even k := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at ho
      obtain ⟨hfxL, hfxU⟩ := ih.1 hk_even
      refine ⟨?_, ?_⟩
      · rw [← consSym_head_shift_one (lowerItinerary f c x), h0L, ← hupp, hfxU, hpre_eq]
      · rw [← consSym_head_shift_one (upperItinerary f c x), h0U, ← hlow, hfxL, hpre_eq]

end IsDecreasingLorenzMap

end Papers.arxiv_2610_03327

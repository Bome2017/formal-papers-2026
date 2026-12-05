module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Waves within a network of slowly time-modulated
   interfaces: time-dependent effective properties, reciprocity and high-order dispersion",
   arXiv:2603.27641 (v1), https://arxiv.org/abs/2603.27641. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27641.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Jump Calculus and Periodic Integration by Parts

Develops the calculus of 1-periodic piecewise-continuous and piecewise-$C^1$ functions on an
interface partition, proving the periodicity boundary jump/mean formulas, the product jump rule,
periodic integration by parts with jumps (Lemma 1), the average-derivative identity (Remark 1),
uniform boundedness on subintervals, and constancy of jump-free functions with vanishing
subinterval derivative.

## Main declarations

- `Papers.«arxiv-2603.27641».periodic_deriv`: the derivative of a 1-periodic function is
  1-periodic.
- `Papers.«arxiv-2603.27641».jump_zero_eq_of_periodic`,
  `Papers.«arxiv-2603.27641».ifaceMean_zero_eq_of_periodic`: periodicity boundary jump/mean
  formulas at $\ell = 0$ ($y_0 = 0$).
- `Papers.«arxiv-2603.27641».jump_mul_pos`: algebraic product jump rule
  $\llbracket pq \rrbracket_\ell = \llbracket p \rrbracket_\ell \llangle q \rrangle_\ell
    + \llangle p \rrangle_\ell \llbracket q \rrbracket_\ell$.
- `Papers.«arxiv-2603.27641».cellMean_deriv_mul`,
  `Papers.«arxiv-2603.27641».cellMean_deriv_mul_expanded`: Lemma 1 (`\label{JClemma}`).
- `Papers.«arxiv-2603.27641».cellMean_deriv`: Remark 1 (`\label{meandy_jump}`).
- `Papers.«arxiv-2603.27641».PiecewiseC1.eq_const_of_deriv_zero_jump_zero`: jump-free
  piecewise-$C^1$ functions with zero subinterval derivative are constant.

## Source correspondence

- `main-unformat.tex` (`arXiv:2603.27641v1`):
  - Section 3.a (`\label{SecHomog2scale}`): eqs. `\label{jump_mean_uj_1}`,
    Lemma 1 (`\label{LemmaAve}`, `\label{JClemma}`), Remark 1 (`\label{meandy_jump}`).

See `README.md#formalization-notes` for formalization notes.
-/

namespace Papers.arxiv_2603_27641

open scoped Topology
open Filter MeasureTheory Set

public section

/-! ### Helper lemmas for periodicity and one-sided limits -/

/-- The derivative of a 1-periodic real function is 1-periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  have hcomp : deriv (fun y ↦ f (y + 1)) x = deriv f (x + 1) := by
    by_cases h : DifferentiableAt ℝ f (x + 1)
    · have h1 := (h.hasDerivAt.comp x ((hasDerivAt_id x).add_const (1 : ℝ))).deriv
      simpa [Function.comp_def] using h1
    · have h' : ¬ DifferentiableAt ℝ (fun y ↦ f (y + 1)) x := by
        intro hd
        have hx : (x + 1 : ℝ) - 1 = x := by ring
        have hd' : DifferentiableAt ℝ (fun y ↦ f (y + 1)) ((x + 1) - 1) := by rwa [hx]
        have hd2 := hd'.comp (x + 1) (differentiableAt_id.sub_const (1 : ℝ))
        have heq : ((fun y : ℝ ↦ f (y + 1)) ∘ fun y : ℝ ↦ id y - 1) = f := by
          funext y; simp
        rw [heq] at hd2
        exact h hd2
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h']
  rw [← hcomp]
  congr 1
  funext y
  exact hf y

private theorem map_add_one_nhdsLT (x : ℝ) :
    Filter.map (fun y : ℝ ↦ y + 1) (𝓝[<] x) = 𝓝[<] (x + 1) := by
  have hadd_cont : Continuous (fun y : ℝ ↦ y + 1) := continuous_id.add continuous_const
  have hsub_cont : Continuous (fun y : ℝ ↦ y - 1) := continuous_id.sub continuous_const
  apply le_antisymm
  · change Tendsto (fun y : ℝ ↦ y + 1) (𝓝[<] x) (𝓝[<] (x + 1))
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun y : ℝ ↦ y + 1)
      ((hadd_cont.tendsto x).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy ↦ by
        change y + 1 < x + 1
        linarith [Set.mem_Iio.mp hy])
  · have hsub : Tendsto (fun y : ℝ ↦ y - 1) (𝓝[<] (x + 1)) (𝓝[<] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun y : ℝ ↦ y - 1)
        (by
          have h := (hsub_cont.tendsto (x + 1)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (x + 1)))
          simpa using h)
        (eventually_nhdsWithin_of_forall fun y hy ↦ by
          change y - 1 < x
          linarith [Set.mem_Iio.mp hy])
    calc 𝓝[<] (x + 1)
        = Filter.map (fun y : ℝ ↦ (y - 1) + 1) (𝓝[<] (x + 1)) := by simp
      _ = Filter.map (fun y : ℝ ↦ y + 1) (Filter.map (fun y : ℝ ↦ y - 1) (𝓝[<] (x + 1))) := by
          rw [Filter.map_map]; rfl
      _ ≤ Filter.map (fun y : ℝ ↦ y + 1) (𝓝[<] x) := Filter.map_mono hsub

/-- If `f` is 1-periodic, then its left-hand limit at `x` equals its left-hand limit at `x + 1`. -/
theorem leftLim_eq_add_one_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    Function.leftLim f x = Function.leftLim f (x + 1) := by
  have hcomp : f = f ∘ (fun y : ℝ ↦ y + 1) := by
    funext y
    exact (hf y).symm
  by_cases hex : ∃ l, Tendsto f (𝓝[<] (x + 1)) (𝓝 l)
  · rcases hex with ⟨l, hl⟩
    have hl' : Tendsto f (𝓝[<] x) (𝓝 l) := by
      rw [hcomp]
      exact hl.comp
        (tendsto_iff_comap.mpr (by rw [← Filter.map_le_iff_le_comap, map_add_one_nhdsLT]))
    rw [leftLim_eq_of_tendsto hl', leftLim_eq_of_tendsto hl]
  · have hex' : ¬ ∃ l, Tendsto f (𝓝[<] x) (𝓝 l) := by
      rintro ⟨l, hl⟩
      apply hex
      refine ⟨l, ?_⟩
      rw [← map_add_one_nhdsLT x, Filter.tendsto_map'_iff]
      simpa [← hcomp] using hl
    rw [leftLim_eq_of_not_tendsto f hex', leftLim_eq_of_not_tendsto f hex, hf x]

/-- For a 1-periodic function `f`, $f(0^-) = f(1^-)$. -/
private theorem leftLim_zero_eq_one_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    Function.leftLim f 0 = Function.leftLim f 1 := by
  simpa using leftLim_eq_add_one_of_periodic hf 0

/-- For a 1-periodic function `f`, $\llbracket f \rrbracket_0 = f(0^+) - f(1^-)$
(eq. `\label{jump_mean_uj_1}`). -/
theorem jump_zero_eq_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    jump f 0 = Function.rightLim f 0 - Function.leftLim f 1 := by
  rw [jump_def, leftLim_zero_eq_one_of_periodic hf]

/-- For a 1-periodic function `f`, $\llangle f \rrangle_0 = \frac{1}{2}(f(0^+) + f(1^-))$
(eq. `\label{jump_mean_uj_1}`). -/
theorem ifaceMean_zero_eq_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    ifaceMean f 0 = (Function.rightLim f 0 + Function.leftLim f 1) / 2 := by
  rw [ifaceMean_def, leftLim_zero_eq_one_of_periodic hf]

/-- At every interface node `P.pos ℓ`, a `PiecewiseCont` function has a finite left-hand limit. -/
theorem PiecewiseCont.hasLeftLim_pos {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    ∃ l, Tendsto f (𝓝[<] (P.pos ℓ)) (𝓝 l) := by
  rw [InterfacePartition.pos_def]
  by_cases h0 : ℓ.1 = 0
  · have hℓ0 : ℓ.castSucc = 0 := Fin.ext h0
    rw [hℓ0, P.nodes_zero]
    have hN : 0 < N := P.pos_N
    let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hlast : lastIdx.succ = Fin.last N := Fin.ext (by
      change N - 1 + 1 = N
      omega)
    rcases hf.hasLeftLim lastIdx with ⟨l, hl⟩
    rw [hlast, P.nodes_last] at hl
    refine ⟨l, ?_⟩
    have hcomp : f = f ∘ (fun y : ℝ ↦ y + 1) := by
      funext y
      exact (hf.periodic y).symm
    rw [hcomp]
    have hmap : Filter.map (fun y : ℝ ↦ y + 1) (𝓝[<] (0 : ℝ)) = 𝓝[<] (1 : ℝ) := by
      have := map_add_one_nhdsLT (0 : ℝ)
      rwa [zero_add] at this
    exact hl.comp (tendsto_iff_comap.mpr (by rw [← Filter.map_le_iff_le_comap, hmap]))
  · let prevIdx : Fin N := ⟨ℓ.1 - 1, by omega⟩
    have hprev : prevIdx.succ = ℓ.castSucc := Fin.ext (by
      change ℓ.1 - 1 + 1 = ℓ.1
      omega)
    rw [← hprev]
    exact hf.hasLeftLim prevIdx

/-- At every interface node `P.pos ℓ`, a `PiecewiseCont` function has a finite right-hand limit. -/
theorem PiecewiseCont.hasRightLim_pos {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    ∃ r, Tendsto f (𝓝[>] (P.pos ℓ)) (𝓝 r) := by
  rw [InterfacePartition.pos_def]
  exact hf.hasRightLim ℓ

/-- A `PiecewiseCont` function tends to its right-hand limit at `P.pos ℓ`. -/
theorem PiecewiseCont.tendsto_rightLim_pos {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    Tendsto f (𝓝[>] (P.pos ℓ)) (𝓝 (Function.rightLim f (P.pos ℓ))) :=
  tendsto_rightLim_of_tendsto (hf.hasRightLim_pos ℓ)

/-- A `PiecewiseCont` function tends to its left-hand limit at `P.pos ℓ`. -/
theorem PiecewiseCont.tendsto_leftLim_pos {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    Tendsto f (𝓝[<] (P.pos ℓ)) (𝓝 (Function.leftLim f (P.pos ℓ))) :=
  tendsto_leftLim_of_tendsto (hf.hasLeftLim_pos ℓ)

/-- A `PiecewiseCont` function tends to its right-hand limit at the left endpoint of subinterval
`ℓ`. -/
theorem PiecewiseCont.tendsto_rightLim_sub {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    Tendsto f (𝓝[>] (P.nodes ℓ.castSucc)) (𝓝 (Function.rightLim f (P.nodes ℓ.castSucc))) :=
  tendsto_rightLim_of_tendsto (hf.hasRightLim ℓ)

/-- A `PiecewiseCont` function tends to its left-hand limit at the right endpoint of subinterval
`ℓ`. -/
theorem PiecewiseCont.tendsto_leftLim_sub {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    Tendsto f (𝓝[<] (P.nodes ℓ.succ)) (𝓝 (Function.leftLim f (P.nodes ℓ.succ))) :=
  tendsto_leftLim_of_tendsto (hf.hasLeftLim ℓ)

/-! ### Algebra of `PiecewiseCont`, `jump`, and `ifaceMean` -/

/-- Constant functions are `PiecewiseCont` on any partition. -/
theorem piecewiseCont_const {N : ℕ} (P : InterfacePartition N) (c : ℝ) :
    PiecewiseCont P (fun _ ↦ c) where
  periodic _ := rfl
  continuousOn _ := continuousOn_const
  hasRightLim _ := ⟨c, tendsto_const_nhds⟩
  hasLeftLim _ := ⟨c, tendsto_const_nhds⟩

/-- Any continuous 1-periodic function is `PiecewiseCont` on any partition. -/
theorem piecewiseCont_of_continuous {N : ℕ} (P : InterfacePartition N) {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hcont : Continuous f) :
    PiecewiseCont P f where
  periodic := hper
  continuousOn _ := hcont.continuousOn
  hasRightLim ℓ := ⟨f (P.nodes ℓ.castSucc), (hcont.tendsto _).mono_left nhdsWithin_le_nhds⟩
  hasLeftLim ℓ := ⟨f (P.nodes ℓ.succ), (hcont.tendsto _).mono_left nhdsWithin_le_nhds⟩

/-- Sum of two `PiecewiseCont` functions is `PiecewiseCont`. -/
theorem PiecewiseCont.add {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) :
    PiecewiseCont P (fun y ↦ f y + g y) where
  periodic y := by simp [hf.periodic y, hg.periodic y]
  continuousOn ℓ := (hf.continuousOn ℓ).add (hg.continuousOn ℓ)
  hasRightLim ℓ := by
    rcases hf.hasRightLim ℓ with ⟨r₁, hr₁⟩
    rcases hg.hasRightLim ℓ with ⟨r₂, hr₂⟩
    exact ⟨r₁ + r₂, hr₁.add hr₂⟩
  hasLeftLim ℓ := by
    rcases hf.hasLeftLim ℓ with ⟨l₁, hl₁⟩
    rcases hg.hasLeftLim ℓ with ⟨l₂, hl₂⟩
    exact ⟨l₁ + l₂, hl₁.add hl₂⟩

/-- Negation of a `PiecewiseCont` function is `PiecewiseCont`. -/
theorem PiecewiseCont.neg {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) :
    PiecewiseCont P (fun y ↦ -f y) where
  periodic y := by simp [hf.periodic y]
  continuousOn ℓ := (hf.continuousOn ℓ).neg
  hasRightLim ℓ := by
    rcases hf.hasRightLim ℓ with ⟨r, hr⟩
    exact ⟨-r, hr.neg⟩
  hasLeftLim ℓ := by
    rcases hf.hasLeftLim ℓ with ⟨l, hl⟩
    exact ⟨-l, hl.neg⟩

/-- Difference of two `PiecewiseCont` functions is `PiecewiseCont`. -/
theorem PiecewiseCont.sub {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) :
    PiecewiseCont P (fun y ↦ f y - g y) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Product of two `PiecewiseCont` functions is `PiecewiseCont`. -/
theorem PiecewiseCont.mul {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) :
    PiecewiseCont P (fun y ↦ f y * g y) where
  periodic y := by simp [hf.periodic y, hg.periodic y]
  continuousOn ℓ := (hf.continuousOn ℓ).mul (hg.continuousOn ℓ)
  hasRightLim ℓ := by
    rcases hf.hasRightLim ℓ with ⟨r₁, hr₁⟩
    rcases hg.hasRightLim ℓ with ⟨r₂, hr₂⟩
    exact ⟨r₁ * r₂, hr₁.mul hr₂⟩
  hasLeftLim ℓ := by
    rcases hf.hasLeftLim ℓ with ⟨l₁, hl₁⟩
    rcases hg.hasLeftLim ℓ with ⟨l₂, hl₂⟩
    exact ⟨l₁ * l₂, hl₁.mul hl₂⟩

/-- Scalar multiple of a `PiecewiseCont` function is `PiecewiseCont`. -/
theorem PiecewiseCont.const_mul {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (c : ℝ) (hf : PiecewiseCont P f) :
    PiecewiseCont P (fun y ↦ c * f y) :=
  (piecewiseCont_const P c).mul hf

/-- If `f` is `PiecewiseCont` and uniformly bounded below by a positive constant `m > 0`,
then `fun y ↦ (f y)⁻¹` is `PiecewiseCont`. -/
theorem PiecewiseCont.inv_of_pos_bound {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) {m : ℝ} (hm : 0 < m) (hbound : ∀ y, m ≤ f y) :
    PiecewiseCont P (fun y ↦ (f y)⁻¹) where
  periodic y := by simp [hf.periodic y]
  continuousOn ℓ := (hf.continuousOn ℓ).inv₀ fun y _ ↦ ne_of_gt (lt_of_lt_of_le hm (hbound y))
  hasRightLim ℓ := by
    rcases hf.hasRightLim ℓ with ⟨r, hr⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hm (ge_of_tendsto hr (Eventually.of_forall hbound))
    exact ⟨r⁻¹, hr.inv₀ (ne_of_gt hr_pos)⟩
  hasLeftLim ℓ := by
    rcases hf.hasLeftLim ℓ with ⟨l, hl⟩
    have hl_pos : 0 < l := lt_of_lt_of_le hm (ge_of_tendsto hl (Eventually.of_forall hbound))
    exact ⟨l⁻¹, hl.inv₀ (ne_of_gt hl_pos)⟩

/-- If `g` is 1-periodic and agrees with a `PiecewiseCont` function `f` on every open subinterval
of `P`, then `g` is `PiecewiseCont`. -/
theorem PiecewiseCont.congr_subintervals {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg_per : Function.Periodic g 1)
    (heq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, g y = f y) :
    PiecewiseCont P g where
  periodic := hg_per
  continuousOn ℓ := (hf.continuousOn ℓ).congr (heq ℓ)
  hasRightLim ℓ := by
    rcases hf.hasRightLim ℓ with ⟨r, hr⟩
    refine ⟨r, hr.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (P.node_lt_succ ℓ)] with y hy
    exact (heq ℓ y (by rwa [InterfacePartition.subinterval_def])).symm
  hasLeftLim ℓ := by
    rcases hf.hasLeftLim ℓ with ⟨l, hl⟩
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (P.node_lt_succ ℓ)] with y hy
    exact (heq ℓ y (by rwa [InterfacePartition.subinterval_def])).symm

/-- Constant functions have zero jump everywhere. -/
@[simp]
theorem jump_const (c x : ℝ) : jump (fun _ ↦ c) x = 0 := by
  rw [jump_def, rightLim_eq_of_tendsto (y := c) tendsto_const_nhds,
    leftLim_eq_of_tendsto (y := c) tendsto_const_nhds, sub_self]

/-- Constant functions have interface mean equal to the constant. -/
@[simp]
theorem ifaceMean_const (c x : ℝ) : ifaceMean (fun _ ↦ c) x = c := by
  rw [ifaceMean_def, rightLim_eq_of_tendsto (y := c) tendsto_const_nhds,
    leftLim_eq_of_tendsto (y := c) tendsto_const_nhds]
  ring

/-- Right limit of a sum equals the sum of right limits when both exist. -/
theorem rightLim_add_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    Function.rightLim (fun y ↦ f y + g y) (P.pos ℓ) =
      Function.rightLim f (P.pos ℓ) + Function.rightLim g (P.pos ℓ) :=
  rightLim_eq_of_tendsto ((hf.tendsto_rightLim_pos ℓ).add (hg.tendsto_rightLim_pos ℓ))

/-- Left limit of a sum equals the sum of left limits when both exist. -/
theorem leftLim_add_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    Function.leftLim (fun y ↦ f y + g y) (P.pos ℓ) =
      Function.leftLim f (P.pos ℓ) + Function.leftLim g (P.pos ℓ) :=
  leftLim_eq_of_tendsto ((hf.tendsto_leftLim_pos ℓ).add (hg.tendsto_leftLim_pos ℓ))

/-- Right limit of a product equals the product of right limits when both exist. -/
theorem rightLim_mul_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    Function.rightLim (fun y ↦ f y * g y) (P.pos ℓ) =
      Function.rightLim f (P.pos ℓ) * Function.rightLim g (P.pos ℓ) :=
  rightLim_eq_of_tendsto ((hf.tendsto_rightLim_pos ℓ).mul (hg.tendsto_rightLim_pos ℓ))

/-- Left limit of a product equals the product of left limits when both exist. -/
theorem leftLim_mul_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    Function.leftLim (fun y ↦ f y * g y) (P.pos ℓ) =
      Function.leftLim f (P.pos ℓ) * Function.leftLim g (P.pos ℓ) :=
  leftLim_eq_of_tendsto ((hf.tendsto_leftLim_pos ℓ).mul (hg.tendsto_leftLim_pos ℓ))

/-- Jump is additive on `PiecewiseCont` functions at interface positions. -/
theorem jump_add_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    jump (fun y ↦ f y + g y) (P.pos ℓ) = jump f (P.pos ℓ) + jump g (P.pos ℓ) := by
  rw [jump_def, jump_def, jump_def, rightLim_add_pos hf hg ℓ, leftLim_add_pos hf hg ℓ]
  ring

/-- Interface mean is additive on `PiecewiseCont` functions at interface positions. -/
theorem ifaceMean_add_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    ifaceMean (fun y ↦ f y + g y) (P.pos ℓ) = ifaceMean f (P.pos ℓ) + ifaceMean g (P.pos ℓ) := by
  rw [ifaceMean_def, ifaceMean_def, ifaceMean_def, rightLim_add_pos hf hg ℓ,
    leftLim_add_pos hf hg ℓ]
  ring

/-- Jump scales linearly under constant multiplication. -/
theorem jump_const_mul_pos {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (c : ℝ) (hf : PiecewiseCont P f) (ℓ : Fin N) :
    jump (fun y ↦ c * f y) (P.pos ℓ) = c * jump f (P.pos ℓ) := by
  rw [jump_def, jump_def, rightLim_mul_pos (piecewiseCont_const P c) hf ℓ,
    leftLim_mul_pos (piecewiseCont_const P c) hf ℓ,
    rightLim_eq_of_tendsto (y := c) tendsto_const_nhds,
    leftLim_eq_of_tendsto (y := c) tendsto_const_nhds]
  ring

/-- Interface mean scales linearly under constant multiplication. -/
theorem ifaceMean_const_mul_pos {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (c : ℝ) (hf : PiecewiseCont P f) (ℓ : Fin N) :
    ifaceMean (fun y ↦ c * f y) (P.pos ℓ) = c * ifaceMean f (P.pos ℓ) := by
  rw [ifaceMean_def, ifaceMean_def, rightLim_mul_pos (piecewiseCont_const P c) hf ℓ,
    leftLim_mul_pos (piecewiseCont_const P c) hf ℓ,
    rightLim_eq_of_tendsto (y := c) tendsto_const_nhds,
    leftLim_eq_of_tendsto (y := c) tendsto_const_nhds]
  ring

/-- Jump of a difference on `PiecewiseCont` functions. -/
theorem jump_sub_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    jump (fun y ↦ f y - g y) (P.pos ℓ) = jump f (P.pos ℓ) - jump g (P.pos ℓ) := by
  have h1 : (fun y ↦ f y - g y) = (fun y ↦ f y + (-1) * g y) := by funext y; ring
  rw [h1, jump_add_pos hf (hg.const_mul (-1)) ℓ, jump_const_mul_pos (-1) hg ℓ]
  ring

/-- Interface mean of a difference on `PiecewiseCont` functions. -/
theorem ifaceMean_sub_pos {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) (ℓ : Fin N) :
    ifaceMean (fun y ↦ f y - g y) (P.pos ℓ) = ifaceMean f (P.pos ℓ) - ifaceMean g (P.pos ℓ) := by
  have h1 : (fun y ↦ f y - g y) = (fun y ↦ f y + (-1) * g y) := by funext y; ring
  rw [h1, ifaceMean_add_pos hf (hg.const_mul (-1)) ℓ, ifaceMean_const_mul_pos (-1) hg ℓ]
  ring

/-- Product jump identity:
$\llbracket p q \rrbracket_\ell = \llbracket p \rrbracket_\ell \llangle q \rrangle_\ell
  + \llangle p \rrangle_\ell \llbracket q \rrbracket_\ell$. -/
theorem jump_mul_pos {N : ℕ} {P : InterfacePartition N} {p q : ℝ → ℝ}
    (hp : PiecewiseCont P p) (hq : PiecewiseCont P q) (ℓ : Fin N) :
    jump (fun y ↦ p y * q y) (P.pos ℓ) =
      jump p (P.pos ℓ) * ifaceMean q (P.pos ℓ) +
        ifaceMean p (P.pos ℓ) * jump q (P.pos ℓ) := by
  rw [jump_def, jump_def, jump_def, ifaceMean_def, ifaceMean_def,
    rightLim_mul_pos hp hq ℓ, leftLim_mul_pos hp hq ℓ]
  ring

/-- Two 1-periodic `PiecewiseCont` functions agreeing on every open subinterval have identical
jumps and interface means at every interface. -/
theorem jump_congr_subintervals {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g)
    (heq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y = g y) (ℓ : Fin N) :
    jump f (P.pos ℓ) = jump g (P.pos ℓ) ∧
      ifaceMean f (P.pos ℓ) = ifaceMean g (P.pos ℓ) := by
  have hR : Function.rightLim f (P.pos ℓ) = Function.rightLim g (P.pos ℓ) := by
    have htf : Tendsto f (𝓝[>] (P.pos ℓ)) (𝓝 (Function.rightLim g (P.pos ℓ))) := by
      refine (hg.tendsto_rightLim_pos ℓ).congr' ?_
      rw [InterfacePartition.pos_def]
      filter_upwards [Ioo_mem_nhdsGT (P.node_lt_succ ℓ)] with y hy
      exact (heq ℓ y (by rwa [InterfacePartition.subinterval_def])).symm
    exact rightLim_eq_of_tendsto htf
  have hL : Function.leftLim f (P.pos ℓ) = Function.leftLim g (P.pos ℓ) := by
    rw [InterfacePartition.pos_def]
    by_cases h0 : ℓ.1 = 0
    · have hℓ0 : ℓ.castSucc = 0 := Fin.ext h0
      rw [hℓ0, P.nodes_zero, leftLim_zero_eq_one_of_periodic hf.periodic,
        leftLim_zero_eq_one_of_periodic hg.periodic]
      have hN : 0 < N := P.pos_N
      let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      have hlast : lastIdx.succ = Fin.last N := Fin.ext (by
        change N - 1 + 1 = N
        omega)
      have htg : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (Function.leftLim g 1)) := by
        have := hg.tendsto_leftLim_sub lastIdx
        rwa [hlast, P.nodes_last] at this
      have htf : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (Function.leftLim g 1)) := by
        refine htg.congr' ?_
        have hlt : P.nodes lastIdx.castSucc < 1 := by
          rw [← P.nodes_last, ← hlast]
          exact P.node_lt_succ lastIdx
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        have hy' : y ∈ P.subinterval lastIdx := by
          rw [InterfacePartition.subinterval_def, hlast, P.nodes_last]
          exact hy
        exact (heq lastIdx y hy').symm
      exact leftLim_eq_of_tendsto htf
    · let prevIdx : Fin N := ⟨ℓ.1 - 1, by omega⟩
      have hprev : prevIdx.succ = ℓ.castSucc := Fin.ext (by
        change ℓ.1 - 1 + 1 = ℓ.1
        omega)
      rw [← hprev]
      have htf : Tendsto f (𝓝[<] (P.nodes prevIdx.succ))
          (𝓝 (Function.leftLim g (P.nodes prevIdx.succ))) := by
        refine (hg.tendsto_leftLim_sub prevIdx).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (P.node_lt_succ prevIdx)] with y hy
        exact (heq prevIdx y (by rwa [InterfacePartition.subinterval_def])).symm
      exact leftLim_eq_of_tendsto htf
  exact ⟨by rw [jump_def, jump_def, hR, hL], by rw [ifaceMean_def, ifaceMean_def, hR, hL]⟩

/-! ### Continuous subinterval extension, integrability, and unit-cell average -/

private noncomputable def subExt (f : ℝ → ℝ) (a b : ℝ) (y : ℝ) : ℝ :=
  if y = a then Function.rightLim f a else if y = b then Function.leftLim f b else f y

private theorem subExt_eq_on_Ioo (f : ℝ → ℝ) {a b y : ℝ} (hy : y ∈ Set.Ioo a b) :
    subExt f a b y = f y := by
  simp [subExt, ne_of_gt hy.1, ne_of_lt hy.2]

private theorem subExt_left (f : ℝ → ℝ) {a b : ℝ} :
    subExt f a b a = Function.rightLim f a := by
  simp [subExt]

private theorem subExt_right (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    subExt f a b b = Function.leftLim f b := by
  simp [subExt, ne_of_gt hab]

private theorem continuousOn_subExt {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    ContinuousOn (subExt f (P.nodes ℓ.castSucc) (P.nodes ℓ.succ))
      (Set.Icc (P.nodes ℓ.castSucc) (P.nodes ℓ.succ)) := by
  set a := P.nodes ℓ.castSucc
  set b := P.nodes ℓ.succ
  have hab : a < b := P.node_lt_succ ℓ
  intro y hy
  by_cases hya : y = a
  · subst hya
    rw [ContinuousWithinAt, subExt_left]
    have ht : Tendsto (subExt f a b) (𝓝[>] a) (𝓝 (Function.rightLim f a)) := by
      refine (hf.tendsto_rightLim_sub ℓ).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with z hz
      exact (subExt_eq_on_Ioo f hz).symm
    have hsplit : 𝓝[Set.Icc a b] a = 𝓝[Set.Ioi a] a ⊔ pure a := by
      have h1 : Set.Icc a b = Set.Ioc a b ∪ {a} := by
        ext z
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hza, hzb⟩
          rcases eq_or_lt_of_le hza with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hlt, hzb⟩
        · rintro (⟨hlt, hzb⟩ | rfl)
          · exact ⟨hlt.le, hzb⟩
          · exact ⟨le_rfl, hab.le⟩
      rw [h1, nhdsWithin_union, nhdsWithin_singleton]
      congr 1
      exact nhdsWithin_Ioc_eq_nhdsGT hab
    rw [hsplit, tendsto_sup]
    refine ⟨ht, ?_⟩
    rw [tendsto_pure_left]
    intro s hs
    rw [subExt_left]
    exact mem_of_mem_nhds hs
  · by_cases hyb : y = b
    · subst hyb
      rw [ContinuousWithinAt, subExt_right f hab]
      have ht : Tendsto (subExt f a b) (𝓝[<] b) (𝓝 (Function.leftLim f b)) := by
        refine (hf.tendsto_leftLim_sub ℓ).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with z hz
        exact (subExt_eq_on_Ioo f hz).symm
      have hsplit : 𝓝[Set.Icc a b] b = 𝓝[Set.Iio b] b ⊔ pure b := by
        have h1 : Set.Icc a b = Set.Ico a b ∪ {b} := by
          ext z
          simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hza, hzb⟩
            rcases eq_or_lt_of_le hzb with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hza, hlt⟩
          · rintro (⟨hza, hlt⟩ | rfl)
            · exact ⟨hza, hlt.le⟩
            · exact ⟨hab.le, le_rfl⟩
        rw [h1, nhdsWithin_union, nhdsWithin_singleton]
        congr 1
        exact nhdsWithin_Ico_eq_nhdsLT hab
      rw [hsplit, tendsto_sup]
      refine ⟨ht, ?_⟩
      rw [tendsto_pure_left]
      intro s hs
      rw [subExt_right f hab]
      exact mem_of_mem_nhds hs
    · have hyoo : y ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), lt_of_le_of_ne hy.2 hyb⟩
      have hySub : y ∈ P.subinterval ℓ := by rwa [InterfacePartition.subinterval_def]
      have hcont : ContinuousAt f y :=
        (hf.continuousOn ℓ).continuousAt ((P.isOpen_subinterval ℓ).mem_nhds hySub)
      have hcont' : ContinuousAt (subExt f a b) y := by
        refine hcont.congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds hyoo] with z hz
        exact (subExt_eq_on_Ioo f hz).symm
      exact hcont'.continuousWithinAt

private theorem intervalIntegral_subExt (f : ℝ → ℝ) (a b : ℝ) :
    (∫ y in a..b, subExt f a b y) = ∫ y in a..b, f y := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂volume, y ≠ a := by rw [ae_iff]; simp
  have h2 : ∀ᵐ y ∂volume, y ≠ b := by rw [ae_iff]; simp
  filter_upwards [h1, h2] with y hya hyb _
  simp [subExt, hya, hyb]

/-- Every `PiecewiseCont` function is uniformly bounded above across all open subintervals. -/
theorem PiecewiseCont.exists_upper_bound {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) :
    ∃ B > 0, ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y ≤ B := by
  have hsub_bdd : ∀ ℓ : Fin N, ∃ B > 0, ∀ y ∈ P.subinterval ℓ, f y ≤ B := by
    intro ℓ
    have hcomp : IsCompact (Set.Icc (P.nodes ℓ.castSucc) (P.nodes ℓ.succ)) := isCompact_Icc
    have hne : (Set.Icc (P.nodes ℓ.castSucc) (P.nodes ℓ.succ)).Nonempty :=
      Set.nonempty_Icc.mpr (P.node_lt_succ ℓ).le
    rcases hcomp.exists_isMaxOn hne (continuousOn_subExt hf ℓ) with ⟨y₀, _, hy₀⟩
    refine ⟨max (subExt f (P.nodes ℓ.castSucc) (P.nodes ℓ.succ) y₀) 1, by positivity, ?_⟩
    intro y hy
    have hyoo : y ∈ Set.Ioo (P.nodes ℓ.castSucc) (P.nodes ℓ.succ) := by
      rwa [← InterfacePartition.subinterval_def]
    rw [← subExt_eq_on_Ioo f hyoo]
    exact le_trans (hy₀ ⟨hyoo.1.le, hyoo.2.le⟩) (le_max_left _ _)
  choose B hBpos hBle using hsub_bdd
  let Bmax : ℝ := Finset.univ.sup' ⟨⟨0, P.pos_N⟩, Finset.mem_univ _⟩ B
  have hBmax_pos : 0 < Bmax := lt_of_lt_of_le (hBpos ⟨0, P.pos_N⟩)
    (Finset.le_sup' B (Finset.mem_univ ⟨0, P.pos_N⟩))
  exact ⟨Bmax, hBmax_pos, fun ℓ y hy ↦
    le_trans (hBle ℓ y hy) (Finset.le_sup' B (Finset.mem_univ ℓ))⟩

/-- Every `PiecewiseCont` function is `IntervalIntegrable` on each subinterval of `P`. -/
theorem PiecewiseCont.intervalIntegrable_sub {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (ℓ : Fin N) :
    IntervalIntegrable f volume (P.nodes ℓ.castSucc) (P.nodes ℓ.succ) := by
  set a := P.nodes ℓ.castSucc
  set b := P.nodes ℓ.succ
  have hab : a ≤ b := (P.node_lt_succ ℓ).le
  have hint : IntervalIntegrable (subExt f a b) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_subExt hf ℓ
  refine hint.congr_ae ?_
  have h1 : ∀ᵐ y ∂volume, y ≠ a := by rw [ae_iff]; simp
  have h2 : ∀ᵐ y ∂volume, y ≠ b := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with y hya hyb
  simp [subExt, hya, hyb]

/-- Every `PiecewiseCont` function is `IntervalIntegrable` on `[0, 1]`. -/
theorem PiecewiseCont.intervalIntegrable {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) :
    IntervalIntegrable f volume 0 1 := by
  have haux : ∀ k : ℕ, (hk : k ≤ N) →
      IntervalIntegrable f volume (P.nodes 0) (P.nodes ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact IntervalIntegrable.refl
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      let ℓ : Fin N := ⟨k, hk⟩
      exact (ih hk').trans (hf.intervalIntegrable_sub ℓ)
  have hN := haux N le_rfl
  rwa [P.nodes_zero, show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl,
    P.nodes_last] at hN

/-- Unit-cell integral average splits as the sum over all subintervals of the partition. -/
theorem cellMean_eq_sum_subintervals {N : ℕ} (P : InterfacePartition N) {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) :
    cellMean f = ∑ ℓ : Fin N, ∫ y in (P.nodes ℓ.castSucc)..(P.nodes ℓ.succ), f y := by
  let g : ℕ → ℝ := fun k ↦ if hk : k ≤ N then P.nodes ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  have hg0 : g 0 = 0 := by simp [g, P.nodes_zero]
  have hgN : g N = 1 := by
    simp only [g, le_refl, ↓reduceDIte]
    exact P.nodes_last
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := g)
    (n := N) (fun k hk ↦ by
      have hk1 : k ≤ N := Nat.le_of_lt hk
      have hk2 : k + 1 ≤ N := hk
      simpa [g, hk1, hk2] using hf.intervalIntegrable_sub ⟨k, hk⟩)
  rw [cellMean_def, ← hg0, ← hgN, ← hsum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ y in g k..g (k + 1), f y)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hk1 : ℓ.1 ≤ N := Nat.le_of_lt ℓ.2
  have hk2 : ℓ.1 + 1 ≤ N := ℓ.2
  simp only [g, hk1, hk2, ↓reduceDIte]
  rfl

/-- Unit-cell average of a constant is the constant itself. -/
@[simp]
theorem cellMean_const (c : ℝ) : cellMean (fun _ ↦ c) = c := by
  rw [cellMean_def]
  simp

/-- Unit-cell average is additive on `PiecewiseCont` functions. -/
theorem cellMean_add {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) :
    cellMean (fun y ↦ f y + g y) = cellMean f + cellMean g := by
  rw [cellMean_def, cellMean_def, cellMean_def]
  exact intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable

/-- Unit-cell average of a difference of `PiecewiseCont` functions. -/
theorem cellMean_sub {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g) :
    cellMean (fun y ↦ f y - g y) = cellMean f - cellMean g := by
  rw [cellMean_def, cellMean_def, cellMean_def]
  exact intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable

/-- Unit-cell average of a negation. -/
theorem cellMean_neg (f : ℝ → ℝ) : cellMean (fun y ↦ -f y) = -cellMean f := by
  rw [cellMean_def, cellMean_def, intervalIntegral.integral_neg]

/-- Unit-cell average pulls out constants. -/
theorem cellMean_const_mul (c : ℝ) (f : ℝ → ℝ) :
    cellMean (fun y ↦ c * f y) = c * cellMean f := by
  rw [cellMean_def, cellMean_def, intervalIntegral.integral_const_mul]

/-- Two `PiecewiseCont` functions agreeing on every open subinterval have the same unit-cell
average. -/
theorem cellMean_congr_subintervals {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g)
    (heq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y = g y) :
    cellMean f = cellMean g := by
  rw [cellMean_eq_sum_subintervals P hf, cellMean_eq_sum_subintervals P hg]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hab : P.nodes ℓ.castSucc ≤ P.nodes ℓ.succ := (P.node_lt_succ ℓ).le
  rw [← intervalIntegral_subExt f, ← intervalIntegral_subExt g]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂volume, y ≠ P.nodes ℓ.castSucc := by rw [ae_iff]; simp
  have h2 : ∀ᵐ y ∂volume, y ≠ P.nodes ℓ.succ := by rw [ae_iff]; simp
  filter_upwards [h1, h2] with y hya hyb hy
  rw [Set.uIoc_of_le hab] at hy
  have hyoo : y ∈ Set.Ioo (P.nodes ℓ.castSucc) (P.nodes ℓ.succ) :=
    ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩
  rw [subExt_eq_on_Ioo f hyoo, subExt_eq_on_Ioo g hyoo,
    heq ℓ y (by rwa [InterfacePartition.subinterval_def])]

/-- Monotonicity of unit-cell average on `PiecewiseCont` functions. -/
theorem cellMean_le_cellMean {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hg : PiecewiseCont P g)
    (hle : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y ≤ g y) :
    cellMean f ≤ cellMean g := by
  rw [cellMean_eq_sum_subintervals P hf, cellMean_eq_sum_subintervals P hg]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hab : P.nodes ℓ.castSucc ≤ P.nodes ℓ.succ := (P.node_lt_succ ℓ).le
  refine intervalIntegral.integral_mono_ae_restrict hab
    (hf.intervalIntegrable_sub ℓ) (hg.intervalIntegrable_sub ℓ) ?_
  have h1 : ∀ᵐ y ∂volume.restrict (Set.Icc (P.nodes ℓ.castSucc) (P.nodes ℓ.succ)),
      y ≠ P.nodes ℓ.castSucc := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have : ∀ᵐ y ∂volume, y ≠ P.nodes ℓ.castSucc := by rw [ae_iff]; simp
    filter_upwards [this] with y hy _; exact hy
  have h2 : ∀ᵐ y ∂volume.restrict (Set.Icc (P.nodes ℓ.castSucc) (P.nodes ℓ.succ)),
      y ≠ P.nodes ℓ.succ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have : ∀ᵐ y ∂volume, y ≠ P.nodes ℓ.succ := by rw [ae_iff]; simp
    filter_upwards [this] with y hy _; exact hy
  filter_upwards [ae_restrict_mem measurableSet_Icc, h1, h2] with y hy hya hyb
  exact hle ℓ y (by
    rw [InterfacePartition.mem_subinterval_iff]
    exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), lt_of_le_of_ne hy.2 hyb⟩)

/-- A `PiecewiseCont` function bounded below by `m > 0` has strictly positive unit-cell average. -/
theorem cellMean_pos_of_pos_bound {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) {m : ℝ} (hm : 0 < m) (hbound : ∀ y, m ≤ f y) :
    0 < cellMean f := by
  have hle : cellMean (fun _ ↦ m) ≤ cellMean f :=
    cellMean_le_cellMean (piecewiseCont_const P m) hf (fun _ y _ ↦ hbound y)
  rw [cellMean_const] at hle
  exact lt_of_lt_of_le hm hle

/-- A nonnegative `PiecewiseCont` function has nonnegative unit-cell average. -/
theorem cellMean_nonneg {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (hf : PiecewiseCont P f) (hnn : ∀ y, 0 ≤ f y) :
    0 ≤ cellMean f := by
  have hle : cellMean (fun _ ↦ 0) ≤ cellMean f :=
    cellMean_le_cellMean (piecewiseCont_const P 0) hf (fun _ y _ ↦ hnn y)
  rwa [cellMean_const] at hle

/-! ### Algebra of `PiecewiseC1` -/

/-- Constant functions are `PiecewiseC1`. -/
theorem piecewiseC1_const {N : ℕ} (P : InterfacePartition N) (c : ℝ) :
    PiecewiseC1 P (fun _ ↦ c) where
  toPiecewiseCont := piecewiseCont_const P c
  differentiableOn _ := differentiableOn_const c
  deriv_piecewiseCont := by
    have : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by funext x; exact deriv_const x c
    rw [this]
    exact piecewiseCont_const P 0

/-- Sum of two `PiecewiseC1` functions is `PiecewiseC1`. -/
theorem PiecewiseC1.add {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseC1 P f) (hg : PiecewiseC1 P g) :
    PiecewiseC1 P (fun y ↦ f y + g y) where
  toPiecewiseCont := hf.toPiecewiseCont.add hg.toPiecewiseCont
  differentiableOn ℓ := (hf.differentiableOn ℓ).add (hg.differentiableOn ℓ)
  deriv_piecewiseCont := by
    refine (hf.deriv_piecewiseCont.add hg.deriv_piecewiseCont).congr_subintervals
      (periodic_deriv (hf.toPiecewiseCont.add hg.toPiecewiseCont).periodic) ?_
    intro ℓ y hy
    have hdf : DifferentiableAt ℝ f y :=
      (hf.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    have hdg : DifferentiableAt ℝ g y :=
      (hg.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    exact deriv_add hdf hdg

/-- Scalar multiple of a `PiecewiseC1` function is `PiecewiseC1`. -/
theorem PiecewiseC1.const_mul {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ}
    (c : ℝ) (hf : PiecewiseC1 P f) :
    PiecewiseC1 P (fun y ↦ c * f y) where
  toPiecewiseCont := hf.toPiecewiseCont.const_mul c
  differentiableOn ℓ := (hf.differentiableOn ℓ).const_mul c
  deriv_piecewiseCont := by
    refine (hf.deriv_piecewiseCont.const_mul c).congr_subintervals
      (periodic_deriv (hf.toPiecewiseCont.const_mul c).periodic) ?_
    intro ℓ y hy
    have hdf : DifferentiableAt ℝ f y :=
      (hf.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    exact deriv_const_mul c hdf

/-- Difference of two `PiecewiseC1` functions is `PiecewiseC1`. -/
theorem PiecewiseC1.sub {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hf : PiecewiseC1 P f) (hg : PiecewiseC1 P g) :
    PiecewiseC1 P (fun y ↦ f y - g y) := by
  have h1 : (fun y ↦ f y - g y) = (fun y ↦ f y + (-1) * g y) := by funext y; ring
  rw [h1]
  exact hf.add (hg.const_mul (-1))

/-! ### Lemma 1 (Integration by parts with jumps) and Remark 1 -/

private theorem sum_subinterval_boundary_eq_neg_sum_jump {N : ℕ} (P : InterfacePartition N)
    {h : ℝ → ℝ} (hh : PiecewiseCont P h) :
    ∑ ℓ : Fin N,
      (Function.leftLim h (P.nodes ℓ.succ) - Function.rightLim h (P.nodes ℓ.castSucc)) =
      -∑ ℓ : Fin N, jump h (P.pos ℓ) := by
  rw [Finset.sum_sub_distrib]
  have hLsum :
      ∑ ℓ : Fin N, Function.leftLim h (P.nodes ℓ.succ) =
        ∑ ℓ : Fin N, Function.leftLim h (P.pos ℓ) := by
    have hN : 0 < N := P.pos_N
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun ℓ ↦ ⟨(ℓ.1 + 1) % N, Nat.mod_lt _ hN⟩
        invFun := fun ℓ ↦ ⟨(ℓ.1 + N - 1) % N, Nat.mod_lt _ hN⟩
        left_inv := fun ℓ ↦ by
          ext
          change ((ℓ.1 + 1) % N + N - 1) % N = ℓ.1
          by_cases hlt : ℓ.1 + 1 < N
          · rw [Nat.mod_eq_of_lt hlt]
            have : ℓ.1 + 1 + N - 1 = ℓ.1 + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.2]
          · have hlast : ℓ.1 + 1 = N := by omega
            rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        right_inv := fun ℓ ↦ by
          ext
          change ((ℓ.1 + N - 1) % N + 1) % N = ℓ.1
          by_cases h0 : ℓ.1 = 0
          · have hsub : 0 + N - 1 < N := by omega
            rw [h0, Nat.mod_eq_of_lt hsub]
            have hsum : 0 + N - 1 + 1 = N := by omega
            rw [hsum, Nat.mod_self]
          · have h1 : ℓ.1 + N - 1 = (ℓ.1 - 1) + N := by omega
            have h2 : ℓ.1 - 1 < N := by omega
            have h3 : ℓ.1 - 1 + 1 = ℓ.1 := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt ℓ.2] }
    rw [← Equiv.sum_comp σ (fun ℓ ↦ Function.leftLim h (P.pos ℓ))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [InterfacePartition.pos_def]
    by_cases hlt : ℓ.1 + 1 < N
    · have hσ : (σ ℓ).castSucc = ℓ.succ := Fin.ext (by
        change (ℓ.1 + 1) % N = ℓ.1 + 1
        exact Nat.mod_eq_of_lt hlt)
      rw [hσ]
    · have hlast : ℓ.1 + 1 = N := by omega
      have hsucc : ℓ.succ = Fin.last N := Fin.ext hlast
      have hσ : (σ ℓ).castSucc = 0 := Fin.ext (by
        change (ℓ.1 + 1) % N = 0
        rw [hlast, Nat.mod_self])
      rw [hsucc, hσ, P.nodes_last, P.nodes_zero, leftLim_zero_eq_one_of_periodic hh.periodic]
  rw [hLsum]
  simp only [jump_def, InterfacePartition.pos_def, Finset.sum_sub_distrib, neg_sub]

/-- **Lemma 1** (`\label{LemmaAve}`, `\label{JClemma}`, first equality):
For any two 1-periodic piecewise-$C^1$ functions $p, q$ with discontinuities at the interfaces of
`P`,
$$\langle p' q \rangle = -\langle p q' \rangle - \sum_{\ell} \llbracket p q \rrbracket_\ell.$$ -/
theorem cellMean_deriv_mul {N : ℕ} {P : InterfacePartition N} {p q : ℝ → ℝ}
    (hp : PiecewiseC1 P p) (hq : PiecewiseC1 P q) :
    cellMean (fun y ↦ deriv p y * q y) =
      -cellMean (fun y ↦ p y * deriv q y) -
        ∑ ℓ : Fin N, jump (fun y ↦ p y * q y) (P.pos ℓ) := by
  have hpq : PiecewiseCont P (fun y ↦ p y * q y) := hp.toPiecewiseCont.mul hq.toPiecewiseCont
  have hp'q : PiecewiseCont P (fun y ↦ deriv p y * q y) :=
    hp.deriv_piecewiseCont.mul hq.toPiecewiseCont
  have hpq' : PiecewiseCont P (fun y ↦ p y * deriv q y) :=
    hp.toPiecewiseCont.mul hq.deriv_piecewiseCont
  have hsum : cellMean (fun y ↦ deriv p y * q y) + cellMean (fun y ↦ p y * deriv q y) =
      -∑ ℓ : Fin N, jump (fun y ↦ p y * q y) (P.pos ℓ) := by
    rw [cellMean_eq_sum_subintervals P hp'q, cellMean_eq_sum_subintervals P hpq',
      ← Finset.sum_add_distrib, ← sum_subinterval_boundary_eq_neg_sum_jump P hpq]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    set a := P.nodes ℓ.castSucc
    set b := P.nodes ℓ.succ
    have hab : a < b := P.node_lt_succ ℓ
    have hcontP : ContinuousOn (subExt p a b) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact continuousOn_subExt hp.toPiecewiseCont ℓ
    have hcontQ : ContinuousOn (subExt q a b) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact continuousOn_subExt hq.toPiecewiseCont ℓ
    have hdP : ∀ y ∈ Set.Ioo (min a b) (max a b),
        HasDerivAt (subExt p a b) (deriv p y) y := by
      intro y hy
      rw [min_eq_left hab.le, max_eq_right hab.le] at hy
      have hySub : y ∈ P.subinterval ℓ := by rwa [InterfacePartition.subinterval_def]
      have hdp : HasDerivAt p (deriv p y) y :=
        ((hp.differentiableOn ℓ).differentiableAt
          ((P.isOpen_subinterval ℓ).mem_nhds hySub)).hasDerivAt
      refine hdp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact subExt_eq_on_Ioo p hz
    have hdQ : ∀ y ∈ Set.Ioo (min a b) (max a b),
        HasDerivAt (subExt q a b) (deriv q y) y := by
      intro y hy
      rw [min_eq_left hab.le, max_eq_right hab.le] at hy
      have hySub : y ∈ P.subinterval ℓ := by rwa [InterfacePartition.subinterval_def]
      have hdq : HasDerivAt q (deriv q y) y :=
        ((hq.differentiableOn ℓ).differentiableAt
          ((P.isOpen_subinterval ℓ).mem_nhds hySub)).hasDerivAt
      refine hdq.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact subExt_eq_on_Ioo q hz
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hcontP hcontQ hdP hdQ (hp.deriv_piecewiseCont.intervalIntegrable_sub ℓ)
      (hq.deriv_piecewiseCont.intervalIntegrable_sub ℓ)
    have hint1 : (∫ y in a..b, subExt p a b y * deriv q y) = ∫ y in a..b, p y * deriv q y := by
      refine intervalIntegral.integral_congr_ae ?_
      have h1 : ∀ᵐ y ∂volume, y ≠ a := by rw [ae_iff]; simp
      have h2 : ∀ᵐ y ∂volume, y ≠ b := by rw [ae_iff]; simp
      filter_upwards [h1, h2] with y hya hyb hy
      rw [Set.uIoc_of_le hab.le] at hy
      rw [subExt_eq_on_Ioo p ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩]
    have hint2 : (∫ y in a..b, deriv p y * subExt q a b y) = ∫ y in a..b, deriv p y * q y := by
      refine intervalIntegral.integral_congr_ae ?_
      have h1 : ∀ᵐ y ∂volume, y ≠ a := by rw [ae_iff]; simp
      have h2 : ∀ᵐ y ∂volume, y ≠ b := by rw [ae_iff]; simp
      filter_upwards [h1, h2] with y hya hyb hy
      rw [Set.uIoc_of_le hab.le] at hy
      rw [subExt_eq_on_Ioo q ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩]
    rw [hint1, hint2, subExt_right p hab, subExt_right q hab, subExt_left p, subExt_left q]
      at hibp
    have hLmul : Function.leftLim (fun y ↦ p y * q y) b =
        Function.leftLim p b * Function.leftLim q b :=
      leftLim_eq_of_tendsto
        ((hp.toPiecewiseCont.tendsto_leftLim_sub ℓ).mul (hq.toPiecewiseCont.tendsto_leftLim_sub ℓ))
    have hRmul : Function.rightLim (fun y ↦ p y * q y) a =
        Function.rightLim p a * Function.rightLim q a :=
      rightLim_eq_of_tendsto
        ((hp.toPiecewiseCont.tendsto_rightLim_sub ℓ).mul
          (hq.toPiecewiseCont.tendsto_rightLim_sub ℓ))
    rw [hLmul, hRmul]
    linarith
  linarith

/-- **Lemma 1** (`\label{LemmaAve}`, `\label{JClemma}`, expanded jump-mean form):
$$\langle p' q \rangle = -\langle p q' \rangle
  - \sum_{\ell} \bigl(\llbracket p \rrbracket_\ell \llangle q \rrangle_\ell
    + \llangle p \rrangle_\ell \llbracket q \rrbracket_\ell\bigr).$$ -/
theorem cellMean_deriv_mul_expanded {N : ℕ} {P : InterfacePartition N} {p q : ℝ → ℝ}
    (hp : PiecewiseC1 P p) (hq : PiecewiseC1 P q) :
    cellMean (fun y ↦ deriv p y * q y) =
      -cellMean (fun y ↦ p y * deriv q y) -
        ∑ ℓ : Fin N,
          (jump p (P.pos ℓ) * ifaceMean q (P.pos ℓ) +
            ifaceMean p (P.pos ℓ) * jump q (P.pos ℓ)) := by
  rw [cellMean_deriv_mul hp hq]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact jump_mul_pos hp.toPiecewiseCont hq.toPiecewiseCont ℓ

/-- **Remark 1** (`\label{meandy_jump}`): Taking $q = 1$ in Lemma 1 gives
$\langle p' \rangle = -\sum_\ell \llbracket p \rrbracket_\ell$. -/
theorem cellMean_deriv {N : ℕ} {P : InterfacePartition N} {p : ℝ → ℝ}
    (hp : PiecewiseC1 P p) :
    cellMean (deriv p) = -∑ ℓ : Fin N, jump p (P.pos ℓ) := by
  have h1 := cellMean_deriv_mul_expanded hp (piecewiseC1_const P 1)
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by funext y; exact deriv_const y 1
  simp only [mul_one, hd1, mul_zero, cellMean_const, neg_zero, jump_const, ifaceMean_const,
    add_zero, zero_sub] at h1
  exact h1

/-! ### Constancy of jump-free functions with vanishing derivative -/

/-- If `f` is `PiecewiseC1` with `deriv f = 0` on every open subinterval and `jump f = 0` at every
interface, then `f` equals a single constant `C = cellMean f` on every open subinterval, and all
one-sided limits and interface means equal `C`. -/
theorem PiecewiseC1.eq_const_of_deriv_zero_jump_zero {N : ℕ} {P : InterfacePartition N}
    {f : ℝ → ℝ} (hf : PiecewiseC1 P f)
    (hderiv : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv f y = 0)
    (hjump : ∀ ℓ : Fin N, jump f (P.pos ℓ) = 0) :
    ∃ C : ℝ,
      (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y = C) ∧
      (∀ ℓ : Fin N, Function.rightLim f (P.pos ℓ) = C ∧ Function.leftLim f (P.pos ℓ) = C) ∧
      (∀ ℓ : Fin N, ifaceMean f (P.pos ℓ) = C) ∧
      cellMean f = C := by
  have hsub_const : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      f y = Function.rightLim f (P.nodes ℓ.castSucc) := by
    intro ℓ y hy
    set a := P.nodes ℓ.castSucc
    set b := P.nodes ℓ.succ
    have hyoo : y ∈ Set.Ioo a b := by rwa [← InterfacePartition.subinterval_def]
    have hcont : ContinuousOn (subExt f a b) (Set.Icc a b) :=
      continuousOn_subExt hf.toPiecewiseCont ℓ
    have hdiff : DifferentiableOn ℝ (subExt f a b) (Set.Ioo a b) := by
      intro z hz
      have hzSub : z ∈ P.subinterval ℓ := by rwa [InterfacePartition.subinterval_def]
      have hdz : DifferentiableAt ℝ f z :=
        (hf.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hzSub)
      have hdz' : DifferentiableAt ℝ (subExt f a b) z := by
        refine hdz.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
        exact subExt_eq_on_Ioo f hw
      exact hdz'.differentiableWithinAt
    have hd0 : ∀ z ∈ Set.Ioo a b, deriv (subExt f a b) z = 0 := by
      intro z hz
      have heq : deriv (subExt f a b) z = deriv f z := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
        exact subExt_eq_on_Ioo f hw
      rw [heq]
      exact hderiv ℓ z (by rwa [InterfacePartition.subinterval_def])
    have hconst : subExt f a b y = subExt f a b a := by
      have hdiff' : ∀ z ∈ Set.Ioo a y, deriv (subExt f a b) z = 0 :=
        fun z hz ↦ hd0 z ⟨hz.1, lt_trans hz.2 hyoo.2⟩
      have hcont' : ContinuousOn (subExt f a b) (Set.Icc a y) :=
        hcont.mono (Set.Icc_subset_Icc_right hyoo.2.le)
      have hdiff_ay : DifferentiableOn ℝ (subExt f a b) (Set.Ioo a y) :=
        hdiff.mono (Set.Ioo_subset_Ioo_right hyoo.2.le)
      rcases exists_deriv_eq_slope (subExt f a b) hyoo.1 hcont' hdiff_ay with ⟨c, hc, hslope⟩
      have hc0 := hdiff' c hc
      rw [hc0] at hslope
      have hne : y - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyoo.1)
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith
    rw [subExt_eq_on_Ioo f hyoo, subExt_left] at hconst
    exact hconst
  have hLR_sub : ∀ ℓ : Fin N,
      Function.leftLim f (P.nodes ℓ.succ) = Function.rightLim f (P.nodes ℓ.castSucc) := by
    intro ℓ
    have ht : Tendsto f (𝓝[<] (P.nodes ℓ.succ))
        (𝓝 (Function.rightLim f (P.nodes ℓ.castSucc))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (P.node_lt_succ ℓ)] with y hy
      exact (hsub_const ℓ y (by rwa [InterfacePartition.subinterval_def])).symm
    exact leftLim_eq_of_tendsto ht
  set C := Function.rightLim f (P.nodes 0)
  have hR_all : ∀ k : ℕ, (hk : k < N) → Function.rightLim f (P.nodes ⟨k, by omega⟩) = C := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let ℓ : Fin N := ⟨k + 1, hk⟩
      let prev : Fin N := ⟨k, by omega⟩
      have hjp := hjump ℓ
      rw [jump_def, InterfacePartition.pos_def] at hjp
      have hprev_succ : prev.succ = ℓ.castSucc := Fin.ext rfl
      have hR_eq_L : Function.rightLim f (P.nodes ℓ.castSucc) =
          Function.leftLim f (P.nodes ℓ.castSucc) := sub_eq_zero.mp hjp
      change Function.rightLim f (P.nodes ℓ.castSucc) = C
      rw [hR_eq_L, ← hprev_succ, hLR_sub prev]
      exact ih (by omega)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro ℓ y hy
    rw [hsub_const ℓ y hy]
    exact hR_all ℓ.1 ℓ.2
  · intro ℓ
    have hR : Function.rightLim f (P.pos ℓ) = C := by
      rw [InterfacePartition.pos_def]
      exact hR_all ℓ.1 ℓ.2
    have hjp := hjump ℓ
    rw [jump_def] at hjp
    exact ⟨hR, by linarith⟩
  · intro ℓ
    have hR : Function.rightLim f (P.pos ℓ) = C := by
      rw [InterfacePartition.pos_def]
      exact hR_all ℓ.1 ℓ.2
    have hjp := hjump ℓ
    rw [jump_def] at hjp
    rw [ifaceMean_def]
    linarith
  · rw [← cellMean_const C]
    refine cellMean_congr_subintervals hf.toPiecewiseCont (piecewiseCont_const P C) ?_
    intro ℓ y hy
    rw [hsub_const ℓ y hy]
    exact hR_all ℓ.1 ℓ.2

end

end Papers.arxiv_2603_27641

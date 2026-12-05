module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Multiparameter Persistence Posets $[0, \infty)^\ell$ and $[0, \infty)^\ell_\infty$

This module develops the order-theoretic and lattice-theoretic foundations of the multiparameter
persistence parameter poset $[0, \infty)^\ell$ (`Fin ℓ → ℝ≥0`) and its top-adjoined completion
$[0, \infty)^\ell_\infty$ (`WithTop (Fin ℓ → ℝ≥0)`), corresponding to Section 5 (`\ref{dfgsfdhfg}`)
of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`).

## Main declarations

- `Persistence.ParamPoset`: the parameter poset `Fin ℓ → ℝ≥0` of `ℓ`-tuples of non-negative reals
  under the coordinatewise product order.
- `Persistence.ExtParamPoset`: the extended parameter poset `WithTop (Fin ℓ → ℝ≥0)` obtained by
  adjoining a global maximum `⊤` (`∞`).
- `Persistence.ExtParamPoset.IsFiniteParam`: finiteness predicate `v < ⊤` (`v ≠ ⊤`).
- `Persistence.ExtParamPoset.WayAbove`: strict coordinatewise dominance `v ≫ w` in
  $[0, \infty)^\ell_\infty$, holding when `v = ⊤` and `w < ⊤`, or when both `v` and `w` are finite
  and `w i < v i` for all `i : Fin ℓ`.
- `Persistence.ExtParamPoset.sInf_le_of_mem`, `Persistence.ExtParamPoset.le_sInf_iff_forall`,
  `Persistence.ExtParamPoset.eq_sInf_iff`, `Persistence.ExtParamPoset.sInf_empty_eq_top`:
  unconditional greatest-lower-bound properties and uniqueness of `sInf T` for arbitrary subsets
  `T : Set (ExtParamPoset ℓ)` (using `OrderBot (ExtParamPoset ℓ)` with `⊥ = ↑0` and `sInf ∅ = ⊤`).

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{dfgsfdhfg}` (Section 5.1, poset $[0,\infty)^\ell$, extended poset
    $[0,\infty)^\ell_\infty$, finite elements, relation $v \gg w$, distributive lattice
    meets/joins, and unique infima $\mathrm{inf}(T)$ with $\mathrm{inf}(\emptyset) = \infty$):
    `Persistence.ParamPoset`, `Persistence.ExtParamPoset`,
    `Persistence.ExtParamPoset.IsFiniteParam`, `Persistence.ExtParamPoset.WayAbove`,
    `Persistence.ExtParamPoset.coe_inf`, `Persistence.ExtParamPoset.coe_sup`,
    `Persistence.ExtParamPoset.sInf_le_of_mem`, `Persistence.ExtParamPoset.le_sInf_iff_forall`,
    `Persistence.ExtParamPoset.eq_sInf_iff`, `Persistence.ExtParamPoset.sInf_empty_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2608_14915.Persistence

/-- The multiparameter persistence poset $[0, \infty)^\ell$, represented canonically as functions
`Fin ℓ → ℝ≥0` with the coordinatewise product partial order and distributive lattice structure. -/
abbrev ParamPoset (ℓ : ℕ) : Type := Fin ℓ → ℝ≥0

/-- The extended parameter poset $[0, \infty)^\ell_\infty$, obtained by adjoining a global maximum
`⊤` (`∞`) to `ParamPoset ℓ = (Fin ℓ → ℝ≥0)`. -/
abbrev ExtParamPoset (ℓ : ℕ) : Type := WithTop (ParamPoset ℓ)

namespace ParamPoset

variable {ℓ : ℕ}

/-- Constant diagonal vector `(t, …, t)` in `[0, ∞)^ℓ`. -/
def diag (ℓ : ℕ) (t : ℝ≥0) : ParamPoset ℓ := fun _ ↦ t

lemma diag_def (ℓ : ℕ) (t : ℝ≥0) : diag ℓ t = fun _ ↦ t := rfl

@[simp, grind =]
lemma diag_apply (ℓ : ℕ) (t : ℝ≥0) (i : Fin ℓ) : diag ℓ t i = t := rfl

@[simp]
lemma diag_zero (ℓ : ℕ) : diag ℓ 0 = 0 := rfl

@[simp]
lemma diag_add (ℓ : ℕ) (s t : ℝ≥0) : diag ℓ (s + t) = diag ℓ s + diag ℓ t := rfl

lemma diag_mono {s t : ℝ≥0} (h : s ≤ t) : diag ℓ s ≤ diag ℓ t :=
  fun _ ↦ h

/-- Strict coordinatewise inequality `w ≪ v` on `[0, ∞)^ℓ`, meaning `w i < v i` for every
coordinate `i : Fin ℓ`. -/
def CoordLT (w v : ParamPoset ℓ) : Prop :=
  ∀ i : Fin ℓ, w i < v i

lemma coordLT_def (w v : ParamPoset ℓ) : CoordLT w v ↔ ∀ i : Fin ℓ, w i < v i := Iff.rfl

@[simp, grind =]
lemma coordLT_iff (w v : ParamPoset ℓ) : CoordLT w v ↔ ∀ i : Fin ℓ, w i < v i := Iff.rfl

lemma CoordLT.le {w v : ParamPoset ℓ} (h : CoordLT w v) : w ≤ v :=
  fun i ↦ (h i).le

lemma CoordLT.trans_le {u w v : ParamPoset ℓ} (h₁ : CoordLT u w) (h₂ : w ≤ v) : CoordLT u v :=
  fun i ↦ lt_of_lt_of_le (h₁ i) (h₂ i)

lemma CoordLT.le_trans {u w v : ParamPoset ℓ} (h₁ : u ≤ w) (h₂ : CoordLT w v) : CoordLT u v :=
  fun i ↦ lt_of_le_of_lt (h₁ i) (h₂ i)

lemma CoordLT.trans {u w v : ParamPoset ℓ} (h₁ : CoordLT u w) (h₂ : CoordLT w v) : CoordLT u v :=
  fun i ↦ lt_trans (h₁ i) (h₂ i)

lemma coordLT_add_diag (v : ParamPoset ℓ) {t : ℝ≥0} (ht : 0 < t) :
    CoordLT v (v + diag ℓ t) :=
  fun i ↦ lt_add_of_pos_right (v i) ht

end ParamPoset

namespace ExtParamPoset

variable {ℓ : ℕ}

/-- An element `v` of $[0, \infty)^\ell_\infty$ is finite if `v < ⊤`. -/
def IsFiniteParam (v : ExtParamPoset ℓ) : Prop := v < ⊤

lemma isFiniteParam_def (v : ExtParamPoset ℓ) : IsFiniteParam v ↔ v < ⊤ := Iff.rfl

@[simp, grind =]
lemma isFiniteParam_iff_lt_top (v : ExtParamPoset ℓ) : IsFiniteParam v ↔ v < ⊤ := Iff.rfl

lemma isFiniteParam_iff_ne_top (v : ExtParamPoset ℓ) : IsFiniteParam v ↔ v ≠ ⊤ :=
  WithTop.lt_top_iff_ne_top

lemma isFiniteParam_coe (v : ParamPoset ℓ) : IsFiniteParam (v : ExtParamPoset ℓ) :=
  WithTop.coe_lt_top v

lemma not_isFiniteParam_top : ¬ IsFiniteParam (⊤ : ExtParamPoset ℓ) :=
  lt_irrefl ⊤

/-- The strict dominance relation `v ≫ w` (`WayAbove v w`) on $[0, \infty)^\ell_\infty$:
either `v = ⊤` and `w < ⊤`, or both `v, w` are finite (`v = ↑v₀`, `w = ↑w₀`) and `w₀ i < v₀ i` for
every coordinate `i : Fin ℓ`. -/
def WayAbove (v w : ExtParamPoset ℓ) : Prop :=
  match v, w with
  | ⊤, ⊤ => False
  | ⊤, ( _ : ParamPoset ℓ) => True
  | ( _ : ParamPoset ℓ), ⊤ => False
  | (v₀ : ParamPoset ℓ), (w₀ : ParamPoset ℓ) => ParamPoset.CoordLT w₀ v₀

lemma wayAbove_def (v w : ExtParamPoset ℓ) :
    WayAbove v w ↔
      (v = ⊤ ∧ w < ⊤) ∨
        ∃ v₀ w₀ : ParamPoset ℓ, v = ↑v₀ ∧ w = ↑w₀ ∧ ParamPoset.CoordLT w₀ v₀ := by
  induction v using WithTop.recTopCoe with
  | top =>
    induction w using WithTop.recTopCoe with
    | top => simp [WayAbove]
    | coe w₀ => simp [WayAbove, WithTop.coe_lt_top]
  | coe v₀ =>
    induction w using WithTop.recTopCoe with
    | top => simp [WayAbove]
    | coe w₀ => simp [WayAbove]

@[simp, grind =]
lemma wayAbove_coe_coe {v w : ParamPoset ℓ} :
    WayAbove (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) ↔ ∀ i : Fin ℓ, w i < v i :=
  Iff.rfl

lemma wayAbove_top_coe (w : ParamPoset ℓ) : WayAbove (⊤ : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) :=
  trivial

@[simp]
lemma not_wayAbove_top (v : ExtParamPoset ℓ) : ¬ WayAbove v ⊤ := by
  induction v using WithTop.recTopCoe <;> simp [WayAbove]

@[simp]
lemma wayAbove_top_iff {w : ExtParamPoset ℓ} : WayAbove ⊤ w ↔ w < ⊤ := by
  induction w using WithTop.recTopCoe with
  | top => simp [WayAbove]
  | coe w₀ => simp [WayAbove, WithTop.coe_lt_top]

lemma WayAbove.le {v w : ExtParamPoset ℓ} (h : WayAbove v w) : w ≤ v := by
  induction v using WithTop.recTopCoe with
  | top => exact le_top
  | coe v₀ =>
    induction w using WithTop.recTopCoe with
    | top => cases h
    | coe w₀ => exact WithTop.coe_le_coe.mpr (ParamPoset.CoordLT.le h)

lemma WayAbove.le_of_le_left {v v' w : ExtParamPoset ℓ} (hv : v ≤ v') (h : WayAbove v w) :
    WayAbove v' w := by
  induction v' using WithTop.recTopCoe with
  | top =>
    induction w using WithTop.recTopCoe with
    | top => cases not_wayAbove_top v h
    | coe w₀ => trivial
  | coe v'₀ =>
    induction v using WithTop.recTopCoe with
    | top => exact absurd hv (WithTop.not_top_le_coe v'₀)
    | coe v₀ =>
      induction w using WithTop.recTopCoe with
      | top => cases h
      | coe w₀ =>
        exact ParamPoset.CoordLT.trans_le h (WithTop.coe_le_coe.mp hv)

lemma WayAbove.of_le_right {v w' w : ExtParamPoset ℓ} (h : WayAbove v w) (hw : w' ≤ w) :
    WayAbove v w' := by
  induction v using WithTop.recTopCoe with
  | top =>
    induction w using WithTop.recTopCoe with
    | top => cases h
    | coe w₀ =>
      induction w' using WithTop.recTopCoe with
      | top => exact absurd hw (WithTop.not_top_le_coe w₀)
      | coe w'₀ => trivial
  | coe v₀ =>
    induction w using WithTop.recTopCoe with
    | top => cases h
    | coe w₀ =>
      induction w' using WithTop.recTopCoe with
      | top => exact absurd hw (WithTop.not_top_le_coe w₀)
      | coe w'₀ =>
        exact ParamPoset.CoordLT.le_trans (WithTop.coe_le_coe.mp hw) h

/-- Coercing finite parameters commutes with coordinatewise meet `⊓`. -/
lemma coe_inf (v w : ParamPoset ℓ) :
    ((v ⊓ w : ParamPoset ℓ) : ExtParamPoset ℓ) = (v : ExtParamPoset ℓ) ⊓ (w : ExtParamPoset ℓ) :=
  WithTop.coe_inf v w

/-- Coercing finite parameters commutes with coordinatewise join `⊔`. -/
lemma coe_sup (v w : ParamPoset ℓ) :
    ((v ⊔ w : ParamPoset ℓ) : ExtParamPoset ℓ) = (v : ExtParamPoset ℓ) ⊔ (w : ExtParamPoset ℓ) :=
  WithTop.coe_sup v w

/-- Every subset of `ExtParamPoset ℓ` is bounded below by `⊥ = ↑0`. -/
lemma bddBelow_set (T : Set (ExtParamPoset ℓ)) : BddBelow T :=
  OrderBot.bddBelow T

/-- For every subset `T` of $[0, \infty)^\ell_\infty$, `sInf T` is a lower bound of `T`. -/
theorem sInf_le_of_mem {T : Set (ExtParamPoset ℓ)} {w : ExtParamPoset ℓ} (hw : w ∈ T) :
    sInf T ≤ w :=
  csInf_le (OrderBot.bddBelow T) hw

/-- Greatest-lower-bound universal property of `sInf T` in $[0, \infty)^\ell_\infty` for any subset
`T` (including `T = ∅`, where `sInf ∅ = ⊤`). -/
theorem le_sInf_iff_forall {T : Set (ExtParamPoset ℓ)} {u : ExtParamPoset ℓ} :
    u ≤ sInf T ↔ ∀ w ∈ T, u ≤ w := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp [WithTop.sInf_empty]
  · exact le_csInf_iff (OrderBot.bddBelow T) hne

/-- If `u ≤ w` for every `w ∈ T`, then `u ≤ sInf T` (unconditionally in `ExtParamPoset ℓ`). -/
theorem le_sInf_of_forall {T : Set (ExtParamPoset ℓ)} {u : ExtParamPoset ℓ}
    (hu : ∀ w ∈ T, u ≤ w) : u ≤ sInf T :=
  le_sInf_iff_forall.mpr hu

/-- `sInf T` is the greatest lower bound of `T` in `ExtParamPoset ℓ` for every subset `T`. -/
theorem isGLB_sInf_set (T : Set (ExtParamPoset ℓ)) : IsGLB T (sInf T) :=
  ⟨fun _ hw ↦ sInf_le_of_mem hw, fun _ hu ↦ le_sInf_of_forall hu⟩

/-- Uniqueness characterization of `sInf T` in $[0, \infty)^\ell_\infty$ matching Section 5.1:
`x = sInf T` if and only if `x` is a lower bound of `T` and every lower bound of `T` is `≤ x`. -/
theorem eq_sInf_iff {T : Set (ExtParamPoset ℓ)} {x : ExtParamPoset ℓ} :
    x = sInf T ↔ (∀ w ∈ T, x ≤ w) ∧ ∀ u : ExtParamPoset ℓ, (∀ w ∈ T, u ≤ w) → u ≤ x := by
  constructor
  · rintro rfl
    exact ⟨fun w hw ↦ sInf_le_of_mem hw, fun u hu ↦ le_sInf_of_forall hu⟩
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm (le_sInf_of_forall h₁) (h₂ (sInf T) fun w hw ↦ sInf_le_of_mem hw)

/-- The infimum of the empty subset of $[0, \infty)^\ell_\infty$ is `⊤` (`∞`). -/
theorem sInf_empty_eq_top : sInf (∅ : Set (ExtParamPoset ℓ)) = (⊤ : ExtParamPoset ℓ) :=
  WithTop.sInf_empty

/-- Explicit coordinatewise formula for `sInf` of a nonempty set of finite elements. -/
theorem coe_sInf_of_nonempty {S : Set (ParamPoset ℓ)} (hS : S.Nonempty) :
    ((sInf S : ParamPoset ℓ) : ExtParamPoset ℓ) = sInf ((↑) '' S : Set (ExtParamPoset ℓ)) := by
  apply le_antisymm
  · refine le_sInf_of_forall ?_
    rintro _ ⟨w, hw, rfl⟩
    exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) hw)
  · obtain ⟨w₀, hw₀⟩ := hS
    have hlt : sInf ((↑) '' S : Set (ExtParamPoset ℓ)) < ⊤ :=
      lt_of_le_of_lt (sInf_le_of_mem ⟨w₀, hw₀, rfl⟩) (WithTop.coe_lt_top w₀)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    rw [← hu, WithTop.coe_le_coe]
    refine le_csInf ⟨w₀, hw₀⟩ fun w hw ↦ ?_
    rw [← WithTop.coe_le_coe, hu]
    exact sInf_le_of_mem ⟨w, hw, rfl⟩

end ExtParamPoset

end Papers.arxiv_2608_14915.Persistence

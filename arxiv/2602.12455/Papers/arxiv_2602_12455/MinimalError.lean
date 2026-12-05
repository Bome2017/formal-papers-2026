module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alizadeh, F. Lara, "Existence Results
   and KKT Optimality Conditions for Generalized Quasiconvex Functions", arXiv:2602.12455,
   https://arxiv.org/abs/2602.12455. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12455/README.md.
-/

public import Papers.arxiv_2602_12455.Defs

/-!
# Minimal Error Bifunctions $e_f$ and $\widetilde{e}_f$

Properties of the minimal $e$-convexity error bifunction $e_f$ and minimal $e$-quasiconvexity
error bifunction $\widetilde{e}_f$, together with the explicit supremum formula (`Proposition 7`)
from Sections 2 and 3 of Alizadeh–Lara (`arXiv:2602.12455`).

## Main declarations

* `Papers.arxiv_2602_12455.minimalConvexError_self`, `minimalConvexError_nonneg`,
  `minimalConvexError_symm`, `isErrorBifunction_minimalConvexError`,
  `minimalConvexError_le_of_isEConvex`, `isEConvex_minimalConvexError`: properties and
  minimality of $e_f$.
* `Papers.arxiv_2602_12455.minimalQuasiconvexError_self`, `minimalQuasiconvexError_nonneg`,
  `minimalQuasiconvexError_symm`, `isErrorBifunction_minimalQuasiconvexError`,
  `minimalQuasiconvexError_le_minimalConvexError`,
  `minimalQuasiconvexError_le_of_isEQuasiconvex`, `isEQuasiconvex_minimalQuasiconvexError`:
  properties and minimality of $\widetilde{e}_f$.
* `Papers.arxiv_2602_12455.minimalQuasiconvexError_eq_max_zero_sSup`: explicit supremum
  characterization (`Proposition 7`).

## Source correspondence

Read against `AL-2026.tex`:
* Section 2 (`\label{sec:02}`, lines 183–191): `minimalConvexError_*`,
  `isErrorBifunction_minimalConvexError`, `isEConvex_minimalConvexError`.
* Section 3 (`\label{sec:03}`, lines 376–388): `minimalQuasiconvexError_*`,
  `isErrorBifunction_minimalQuasiconvexError`, `minimalQuasiconvexError_le_minimalConvexError`,
  `isEQuasiconvex_minimalQuasiconvexError`.
* Proposition 7 (`\label{explisit}`, lines 391–406): `minimalQuasiconvexError_eq_max_zero_sSup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12455

open Set

section MinimalConvexError

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private theorem minimalConvexError_eq_sInf {f : E → EReal} {x y : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) (hy_top : f y ≠ ⊤) (hy_bot : f y ≠ ⊥) :
    minimalConvexError f x y =
      sInf {a : EReal | 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤
          (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
            ((t * (1 - t) : ℝ) : EReal) * a} := by
  classical
  rw [minimalConvexError_def]
  simp [hx_top, hx_bot, hy_top, hy_bot]

/-- The minimal $e$-convexity error bifunction vanishes on the diagonal of `dom f`
(`AL-2026.tex:189-190`). -/
theorem minimalConvexError_self {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) :
    minimalConvexError f x x = 0 := by
  rw [minimalConvexError_eq_sInf hx_top hx_bot hx_top hx_bot]
  apply le_antisymm
  · refine sInf_le ⟨le_rfl, fun t _ _ ↦ ?_⟩
    have hpt : t • x + (1 - t) • x = x := by module
    rw [hpt, mul_zero, add_zero]
    set rx : ℝ := (f x).toReal
    have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    rw [hfx, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith
  · exact le_sInf (fun a ha ↦ ha.1)

/-- The minimal $e$-convexity error bifunction is everywhere nonnegative (`AL-2026.tex:189`). -/
theorem minimalConvexError_nonneg (f : E → EReal) (x y : E) :
    0 ≤ minimalConvexError f x y := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := h
    rw [minimalConvexError_eq_sInf hx1 hx2 hy1 hy2]
    exact le_sInf (fun a ha ↦ ha.1)
  · classical
    rw [minimalConvexError_def]
    simp [h]

/-- The minimal $e$-convexity error bifunction is symmetric (`AL-2026.tex:189`). -/
theorem minimalConvexError_symm (f : E → EReal) (x y : E) :
    minimalConvexError f x y = minimalConvexError f y x := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := h
    rw [minimalConvexError_eq_sInf hx1 hx2 hy1 hy2, minimalConvexError_eq_sInf hy1 hy2 hx1 hx2]
    congr 1
    ext a
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · intro hxy t ht0 ht1
      have hstep := hxy (1 - t) (sub_pos.2 ht1) (sub_lt_self 1 ht0)
      have hpt : (1 - t) • x + (1 - (1 - t)) • y = t • y + (1 - t) • x := by module
      have hsub : (1 - (1 - t) : ℝ) = t := by ring
      have hmul : ((1 - t) * t : ℝ) = t * (1 - t) := by ring
      rw [hpt, hsub] at hstep
      rw [hmul, add_comm (((1 - t : ℝ) : EReal) * f x)] at hstep
      exact hstep
    · intro hyx t ht0 ht1
      have hstep := hyx (1 - t) (sub_pos.2 ht1) (sub_lt_self 1 ht0)
      have hpt : (1 - t) • y + (1 - (1 - t)) • x = t • x + (1 - t) • y := by module
      have hsub : (1 - (1 - t) : ℝ) = t := by ring
      have hmul : ((1 - t) * t : ℝ) = t * (1 - t) := by ring
      rw [hpt, hsub] at hstep
      rw [hmul, add_comm (((1 - t : ℝ) : EReal) * f y)] at hstep
      exact hstep
  · have h' : ¬ (f y ≠ ⊤ ∧ f y ≠ ⊥ ∧ f x ≠ ⊤ ∧ f x ≠ ⊥) := by tauto
    classical
    rw [minimalConvexError_def, minimalConvexError_def]
    simp [h, h']

/-- For any proper function `f`, `minimalConvexError f` is an error bifunction
(`AL-2026.tex:189`). -/
theorem isErrorBifunction_minimalConvexError {f : E → EReal} (hproper : TauCeti.IsProper f) :
    IsErrorBifunction (minimalConvexError f) := by
  obtain ⟨x₀, hx₀⟩ := hproper.exists_ne_top
  refine isErrorBifunction_iff.2 ⟨⟨(x₀, x₀), ?_⟩, minimalConvexError_nonneg f,
    fun x y _ ↦ minimalConvexError_symm f x y⟩
  rw [minimalConvexError_self hx₀ (hproper.ne_bot x₀)]
  exact EReal.zero_ne_top

/-- On `dom f × dom f`, `minimalConvexError f` is pointwise below every error bifunction `e`
for which `f` is $e$-convex (`AL-2026.tex:190-191`). -/
theorem minimalConvexError_le_of_isEConvex {e : E → E → EReal} {f : E → EReal}
    (hf : IsEConvex e f) (hbot : ∀ z : E, f z ≠ ⊥) {x y : E}
    (hx_top : f x ≠ ⊤) (hy_top : f y ≠ ⊤) :
    minimalConvexError f x y ≤ e x y := by
  rw [minimalConvexError_eq_sInf hx_top (hbot x) hy_top (hbot y)]
  exact sInf_le ⟨hf.isErrorBifunction.nonneg x y, fun t ht0 ht1 ↦ hf.ineq ht0 ht1⟩

/-- If `f` is proper and $e$-convex for some error bifunction `e`, then `f` is
`(minimalConvexError f)`-convex (`AL-2026.tex:190-191`). -/
theorem isEConvex_minimalConvexError {f : E → EReal}
    (hex : ∃ e, IsEConvex e f) (hproper : TauCeti.IsProper f) :
    IsEConvex (minimalConvexError f) f := by
  obtain ⟨e, he⟩ := hex
  have herr : IsErrorBifunction (minimalConvexError f) :=
    isErrorBifunction_minimalConvexError hproper
  have hdom : ∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → minimalConvexError f x y ≠ ⊤ := by
    intro x y hx hy
    exact (lt_of_le_of_lt (minimalConvexError_le_of_isEConvex he hproper.ne_bot hx hy)
      (lt_top_iff_ne_top.2 (he.dom_ne_top hx hy))).ne
  refine isEConvex_iff.2 ⟨herr, hdom, fun x y t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have herr_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * minimalConvexError f x y :=
    mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le)) (minimalConvexError_nonneg f x y)
  have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * minimalConvexError f x y ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) herr_nonneg
  by_cases hx : f x = ⊤
  · have hy_bot : ((1 - t : ℝ) : EReal) * f y ≠ ⊥ :=
      (EReal.mul_ne_bot ((1 - t : ℝ) : EReal) (f y)).2
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot y),
          Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 h1t.le)⟩
    rw [hx, EReal.mul_top_of_pos (EReal.coe_pos.2 ht0),
      EReal.top_add_of_ne_bot hy_bot, EReal.top_add_of_ne_bot herr_ne_bot]
    exact le_top
  · by_cases hy : f y = ⊤
    · have hx_bot : (t : EReal) * f x ≠ ⊥ :=
        (EReal.mul_ne_bot (t : EReal) (f x)).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot x),
            Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 ht0.le)⟩
      rw [hy, EReal.mul_top_of_pos (EReal.coe_pos.2 h1t),
        EReal.add_top_of_ne_bot hx_bot, EReal.top_add_of_ne_bot herr_ne_bot]
      exact le_top
    · set z := t • x + (1 - t) • y
      have hz_top : f z ≠ ⊤ := by
        have hze := he.ineq (x := x) (y := y) ht0 ht1
        have hexy : e x y ≠ ⊤ := he.dom_ne_top hx hy
        have hlin_top : (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y ≠ ⊤ := by
          refine EReal.add_ne_top ?_ ?_
          · exact (EReal.mul_ne_top _ _).2 ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot x),
              Or.inl (EReal.coe_ne_top _), Or.inr hx⟩
          · exact (EReal.mul_ne_top _ _).2 ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot y),
              Or.inl (EReal.coe_ne_top _), Or.inr hy⟩
        have herr_top : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊤ :=
          (EReal.mul_ne_top _ _).2 ⟨Or.inl (EReal.coe_ne_bot _),
            Or.inr (he.isErrorBifunction.ne_bot x y),
            Or.inl (EReal.coe_ne_top _), Or.inr hexy⟩
        exact (lt_of_le_of_lt hze (lt_top_iff_ne_top.2 (EReal.add_ne_top hlin_top herr_top))).ne
      set rx := (f x).toReal
      set ry := (f y).toReal
      set rz := (f z).toReal
      set ra := (minimalConvexError f x y).toReal
      have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hproper.ne_bot x)).symm
      have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy (hproper.ne_bot y)).symm
      have hfz : f z = (rz : EReal) := (EReal.coe_toReal hz_top (hproper.ne_bot z)).symm
      have hfa : minimalConvexError f x y = (ra : EReal) :=
        (EReal.coe_toReal (hdom x y hx hy) (herr.ne_bot x y)).symm
      rw [hfz, hfx, hfy, hfa, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hc : 0 < t * (1 - t) := mul_pos ht0 h1t
      have hquot_le : (((rz - (t * rx + (1 - t) * ry)) / (t * (1 - t)) : ℝ) : EReal) ≤
          minimalConvexError f x y := by
        rw [minimalConvexError_eq_sInf hx (hproper.ne_bot x) hy (hproper.ne_bot y)]
        refine le_sInf (fun a ha ↦ ?_)
        cases a using EReal.rec with
        | bot => exact absurd ha.1 (not_le_of_gt (EReal.bot_lt_zero))
        | top => exact le_top
        | coe r =>
          have hstep := ha.2 t ht0 ht1
          rw [hfz, hfx, hfy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
            ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
          rw [EReal.coe_le_coe_iff, div_le_iff₀ hc]
          linarith
      rw [hfa, EReal.coe_le_coe_iff, div_le_iff₀ hc] at hquot_le
      linarith

end MinimalConvexError

section MinimalQuasiconvexError

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private theorem max_coe_ereal (a b : ℝ) :
    max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

private theorem minimalQuasiconvexError_eq_sInf {f : E → EReal} {x y : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) (hy_top : f y ≠ ⊤) (hy_bot : f y ≠ ⊥) :
    minimalQuasiconvexError f x y =
      sInf {a : EReal | 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * a} := by
  classical
  rw [minimalQuasiconvexError_def]
  simp [hx_top, hx_bot, hy_top, hy_bot]

/-- The minimal $e$-quasiconvexity error bifunction vanishes on the diagonal of `dom f`
(`AL-2026.tex:382`). -/
theorem minimalQuasiconvexError_self {f : E → EReal} {x : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥) :
    minimalQuasiconvexError f x x = 0 := by
  rw [minimalQuasiconvexError_eq_sInf hx_top hx_bot hx_top hx_bot]
  apply le_antisymm
  · refine sInf_le ⟨le_rfl, fun t _ _ ↦ ?_⟩
    have hpt : t • x + (1 - t) • x = x := by module
    rw [hpt, max_self, mul_zero, add_zero]
  · exact le_sInf (fun a ha ↦ ha.1)

/-- The minimal $e$-quasiconvexity error bifunction is everywhere nonnegative
(`AL-2026.tex:382`). -/
theorem minimalQuasiconvexError_nonneg (f : E → EReal) (x y : E) :
    0 ≤ minimalQuasiconvexError f x y := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := h
    rw [minimalQuasiconvexError_eq_sInf hx1 hx2 hy1 hy2]
    exact le_sInf (fun a ha ↦ ha.1)
  · classical
    rw [minimalQuasiconvexError_def]
    simp [h]

/-- The minimal $e$-quasiconvexity error bifunction is symmetric (`AL-2026.tex:382`). -/
theorem minimalQuasiconvexError_symm (f : E → EReal) (x y : E) :
    minimalQuasiconvexError f x y = minimalQuasiconvexError f y x := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := h
    rw [minimalQuasiconvexError_eq_sInf hx1 hx2 hy1 hy2,
      minimalQuasiconvexError_eq_sInf hy1 hy2 hx1 hx2]
    congr 1
    ext a
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · intro hxy t ht0 ht1
      have hstep := hxy (1 - t) (sub_pos.2 ht1) (sub_lt_self 1 ht0)
      have hpt : (1 - t) • x + (1 - (1 - t)) • y = t • y + (1 - t) • x := by module
      have hsub : (1 - (1 - t) : ℝ) = t := by ring
      have hmul : ((1 - t) * t : ℝ) = t * (1 - t) := by ring
      rw [hpt, hsub] at hstep
      rw [hmul, max_comm] at hstep
      exact hstep
    · intro hyx t ht0 ht1
      have hstep := hyx (1 - t) (sub_pos.2 ht1) (sub_lt_self 1 ht0)
      have hpt : (1 - t) • y + (1 - (1 - t)) • x = t • x + (1 - t) • y := by module
      have hsub : (1 - (1 - t) : ℝ) = t := by ring
      have hmul : ((1 - t) * t : ℝ) = t * (1 - t) := by ring
      rw [hpt, hsub] at hstep
      rw [hmul, max_comm] at hstep
      exact hstep
  · have h' : ¬ (f y ≠ ⊤ ∧ f y ≠ ⊥ ∧ f x ≠ ⊤ ∧ f x ≠ ⊥) := by tauto
    classical
    rw [minimalQuasiconvexError_def, minimalQuasiconvexError_def]
    simp [h, h']

/-- For any proper function `f`, `minimalQuasiconvexError f` is an error bifunction
(`AL-2026.tex:382`). -/
theorem isErrorBifunction_minimalQuasiconvexError {f : E → EReal} (hproper : TauCeti.IsProper f) :
    IsErrorBifunction (minimalQuasiconvexError f) := by
  obtain ⟨x₀, hx₀⟩ := hproper.exists_ne_top
  refine isErrorBifunction_iff.2 ⟨⟨(x₀, x₀), ?_⟩, minimalQuasiconvexError_nonneg f,
    fun x y _ ↦ minimalQuasiconvexError_symm f x y⟩
  rw [minimalQuasiconvexError_self hx₀ (hproper.ne_bot x₀)]
  exact EReal.zero_ne_top

/-- The minimal $e$-quasiconvexity error bifunction is pointwise below the minimal $e$-convexity
error bifunction. -/
theorem minimalQuasiconvexError_le_minimalConvexError (f : E → EReal) (x y : E) :
    minimalQuasiconvexError f x y ≤ minimalConvexError f x y := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥
  · obtain ⟨hx_top, hx_bot, hy_top, hy_bot⟩ := h
    rw [minimalQuasiconvexError_eq_sInf hx_top hx_bot hy_top hy_bot,
      minimalConvexError_eq_sInf hx_top hx_bot hy_top hy_bot]
    refine le_sInf fun a ha ↦ sInf_le ⟨ha.1, fun t ht0 ht1 ↦ (ha.2 t ht0 ht1).trans ?_⟩
    set rx := (f x).toReal
    set ry := (f y).toReal
    have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
    have hlin : (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y ≤ max (f x) (f y) := by
      rw [hfx, hfy, max_coe_ereal, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hmx : rx ≤ max rx ry := le_max_left _ _
      have hmy : ry ≤ max rx ry := le_max_right _ _
      have h1t : 0 < 1 - t := sub_pos.2 ht1
      nlinarith
    exact add_le_add_left hlin _
  · classical
    rw [minimalQuasiconvexError_def, minimalConvexError_def]
    simp [h]

/-- On `dom f × dom f`, `minimalQuasiconvexError f` is pointwise below every error bifunction `e`
for which `f` is $e$-quasiconvex (`AL-2026.tex:383-387`). -/
theorem minimalQuasiconvexError_le_of_isEQuasiconvex {e : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) (hbot : ∀ z : E, f z ≠ ⊥) {x y : E}
    (hx_top : f x ≠ ⊤) (hy_top : f y ≠ ⊤) :
    minimalQuasiconvexError f x y ≤ e x y := by
  rw [minimalQuasiconvexError_eq_sInf hx_top (hbot x) hy_top (hbot y)]
  exact sInf_le ⟨hf.isErrorBifunction.nonneg x y, fun t ht0 ht1 ↦ hf.ineq ht0 ht1⟩

/-- If `f` is proper and $e$-quasiconvex for some error bifunction `e`, then `f` is
`(minimalQuasiconvexError f)`-quasiconvex (`AL-2026.tex:386-387`). -/
theorem isEQuasiconvex_minimalQuasiconvexError {f : E → EReal}
    (hex : ∃ e, IsEQuasiconvex e f) (hproper : TauCeti.IsProper f) :
    IsEQuasiconvex (minimalQuasiconvexError f) f := by
  obtain ⟨e, he⟩ := hex
  have herr : IsErrorBifunction (minimalQuasiconvexError f) :=
    isErrorBifunction_minimalQuasiconvexError hproper
  have hdom : ∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → minimalQuasiconvexError f x y ≠ ⊤ := by
    intro x y hx hy
    exact (lt_of_le_of_lt (minimalQuasiconvexError_le_of_isEQuasiconvex he hproper.ne_bot hx hy)
      (lt_top_iff_ne_top.2 (he.dom_ne_top hx hy))).ne
  refine isEQuasiconvex_iff.2 ⟨herr, hdom, fun x y t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have herr_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * minimalQuasiconvexError f x y :=
    mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le))
      (minimalQuasiconvexError_nonneg f x y)
  have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * minimalQuasiconvexError f x y ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) herr_nonneg
  by_cases hx : f x = ⊤
  · simp only [hx, max_eq_left (le_top : f y ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot, le_top]
  · by_cases hy : f y = ⊤
    · simp only [hy, max_eq_right (le_top : f x ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot, le_top]
    · set rx := (f x).toReal; set ry := (f y).toReal
      set ra := (minimalQuasiconvexError f x y).toReal
      have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hproper.ne_bot x)).symm
      have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy (hproper.ne_bot y)).symm
      have hfa : minimalQuasiconvexError f x y = (ra : EReal) :=
        (EReal.coe_toReal (hdom x y hx hy) (herr.ne_bot x y)).symm
      have hz_top : f (t • x + (1 - t) • y) ≠ ⊤ := by
        have hze := he.ineq (x := x) (y := y) ht0 ht1
        have he_eq : e x y = ((e x y).toReal : EReal) :=
          (EReal.coe_toReal (he.dom_ne_top hx hy) (he.isErrorBifunction.ne_bot x y)).symm
        rw [hfx, hfy, max_coe_ereal, he_eq, ← EReal.coe_mul, ← EReal.coe_add] at hze
        exact (lt_of_le_of_lt hze (EReal.coe_lt_top _)).ne
      set rz := (f (t • x + (1 - t) • y)).toReal
      have hfz : f (t • x + (1 - t) • y) = (rz : EReal) :=
        (EReal.coe_toReal hz_top (hproper.ne_bot _)).symm
      rw [hfz, hfx, hfy, max_coe_ereal, hfa, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hc : 0 < t * (1 - t) := mul_pos ht0 h1t
      have hquot_le : (((rz - max rx ry) / (t * (1 - t)) : ℝ) : EReal) ≤
          minimalQuasiconvexError f x y := by
        rw [minimalQuasiconvexError_eq_sInf hx (hproper.ne_bot x) hy (hproper.ne_bot y)]
        refine le_sInf (fun a ha ↦ ?_)
        cases a using EReal.rec with
        | bot => exact absurd ha.1 (not_le_of_gt EReal.bot_lt_zero)
        | top => exact le_top
        | coe r =>
          have hstep := ha.2 t ht0 ht1
          rw [hfz, hfx, hfy, max_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hstep
          rw [EReal.coe_le_coe_iff, div_le_iff₀ hc]
          linarith
      rw [hfa, EReal.coe_le_coe_iff, div_le_iff₀ hc] at hquot_le
      linarith

/-- Proposition 7 (`\label{explisit}`, `AL-2026.tex:391-396`): explicit supremum formula for
the minimal $e$-quasiconvexity error bifunction $\widetilde{e}_f$. -/
theorem minimalQuasiconvexError_eq_max_zero_sSup {f : E → EReal}
    (hex : ∃ e, IsEQuasiconvex e f) (hbot : ∀ z : E, f z ≠ ⊥) {x y : E}
    (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) :
    minimalQuasiconvexError f x y =
      max 0 (sSup {q : EReal | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        q = (((t * (1 - t))⁻¹ : ℝ) : EReal) * (f (t • x + (1 - t) • y) - max (f x) (f y))}) := by
  obtain ⟨e, he⟩ := hex
  set S : Set EReal := {q : EReal | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    q = (((t * (1 - t))⁻¹ : ℝ) : EReal) * (f (t • x + (1 - t) • y) - max (f x) (f y))}
  set rx := (f x).toReal; set ry := (f y).toReal
  have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hbot x)).symm
  have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy (hbot y)).symm
  have he_eq : e x y = ((e x y).toReal : EReal) :=
    (EReal.coe_toReal (he.dom_ne_top hx hy) (he.isErrorBifunction.ne_bot x y)).symm
  have hz_prop (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      ∃ rz : ℝ, f (t • x + (1 - t) • y) = (rz : EReal) ∧
        rz ≤ max rx ry + t * (1 - t) * (e x y).toReal := by
    have hze := he.ineq (x := x) (y := y) ht0 ht1
    rw [hfx, hfy, max_coe_ereal, he_eq, ← EReal.coe_mul, ← EReal.coe_add] at hze
    have hz_top : f (t • x + (1 - t) • y) ≠ ⊤ := (lt_of_le_of_lt hze (EReal.coe_lt_top _)).ne
    refine ⟨(f (t • x + (1 - t) • y)).toReal, (EReal.coe_toReal hz_top (hbot _)).symm, ?_⟩
    rw [(EReal.coe_toReal hz_top (hbot _)).symm, EReal.coe_le_coe_iff] at hze
    exact hze
  have hsSup_le_e : sSup S ≤ e x y := by
    refine sSup_le fun q ⟨t, ht0, ht1, hq⟩ ↦ ?_
    obtain ⟨rz, hfz, hrz_le⟩ := hz_prop t ht0 ht1
    rw [hq, hfz, hfx, hfy, max_coe_ereal, he_eq, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    rw [inv_mul_le_iff₀ (mul_pos ht0 (sub_pos.2 ht1))]
    linarith
  apply le_antisymm
  · rw [minimalQuasiconvexError_eq_sInf hx (hbot x) hy (hbot y)]
    refine sInf_le ⟨le_max_left _ _, fun t ht0 ht1 ↦ ?_⟩
    obtain ⟨rz, hfz, _⟩ := hz_prop t ht0 ht1
    have hM_le_e : max 0 (sSup S) ≤ e x y := max_le (he.isErrorBifunction.nonneg x y) hsSup_le_e
    have hM_top : max 0 (sSup S) ≠ ⊤ :=
      (lt_of_le_of_lt hM_le_e (lt_top_iff_ne_top.2 (he.dom_ne_top hx hy))).ne
    have hM_bot : max 0 (sSup S) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (le_max_left _ _)
    set rM := (max 0 (sSup S)).toReal
    have hM_eq : max 0 (sSup S) = (rM : EReal) := (EReal.coe_toReal hM_top hM_bot).symm
    have hqt_mem : (((t * (1 - t))⁻¹ : ℝ) : EReal) *
        (f (t • x + (1 - t) • y) - max (f x) (f y)) ∈ S := ⟨t, ht0, ht1, rfl⟩
    have hqt_le : (((t * (1 - t))⁻¹ : ℝ) : EReal) *
        (f (t • x + (1 - t) • y) - max (f x) (f y)) ≤ max 0 (sSup S) :=
      (le_sSup hqt_mem).trans (le_max_right _ _)
    rw [hfz, hfx, hfy, max_coe_ereal, hM_eq, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at hqt_le
    rw [hfz, hfx, hfy, max_coe_ereal, hM_eq, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    rw [inv_mul_le_iff₀ (mul_pos ht0 (sub_pos.2 ht1))] at hqt_le
    linarith
  · rw [minimalQuasiconvexError_eq_sInf hx (hbot x) hy (hbot y)]
    refine le_sInf fun a ha ↦ max_le ha.1 (sSup_le fun q ⟨t, ht0, ht1, hq⟩ ↦ ?_)
    cases a using EReal.rec with
    | bot => exact absurd ha.1 (not_le_of_gt EReal.bot_lt_zero)
    | top => exact le_top
    | coe r =>
      obtain ⟨rz, hfz, _⟩ := hz_prop t ht0 ht1
      have hstep := ha.2 t ht0 ht1
      rw [hfz, hfx, hfy, max_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hstep
      rw [hq, hfz, hfx, hfy, max_coe_ereal, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      rw [inv_mul_le_iff₀ (mul_pos ht0 (sub_pos.2 ht1))]
      linarith

end MinimalQuasiconvexError

end Papers.arxiv_2602_12455

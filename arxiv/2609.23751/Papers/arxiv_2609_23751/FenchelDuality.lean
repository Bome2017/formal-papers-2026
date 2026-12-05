module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohini Bariya, "Duality in Optimization: A
   Visual Tutorial", arXiv:2609.23751v1, https://arxiv.org/abs/2609.23751v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23751.LagrangianDuality
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# The Fenchel Dual and Supporting Hyperplanes

Formalization of Section 3 ("The Fenchel Dual", excluding Subsections 3.1–3.2) of Mohini Bariya,
*Duality in Optimization: A Visual Tutorial* (`arXiv:2609.23751`).

## Main declarations

- `Papers.«arxiv-2609.23751».fenchelDual`: extended-real Fenchel conjugate
  `f*(λ) = sup_x (λ * x - f(x))`, defined via `TauCeti.fenchelConjugate`.
- `Papers.«arxiv-2609.23751».fenchelDualValue`: real-valued Fenchel conjugate
  `sSup (Set.range fun x ↦ λ * x - f(x))` for use under `BddAbove`.
- `Papers.«arxiv-2609.23751».neg_dualFun_eq_fenchelDual`,
  `Papers.«arxiv-2609.23751».dualFun_eq_neg_fenchelDual`,
  `Papers.«arxiv-2609.23751».neg_dualValue_eq_fenchelDualValue`: exact negation relationship
  `-g(λ) = f*(λ)` between the Lagrangian dual function `g` and the Fenchel conjugate `f*`.
- `Papers.«arxiv-2609.23751».fenchelDual_le_coe_iff_forall_sub_le`,
  `Papers.«arxiv-2609.23751».sub_fenchelDualValue_le`,
  `Papers.«arxiv-2609.23751».sub_fenchelDualValue_eq_iff_isMaxOn`: supporting hyperplane
  parameterization — `Δ = f*(λ)` is the minimal vertical shift making `x ↦ λ * x - Δ` a global
  affine minorant of `f`, grazing `f` at `x₀` iff `x₀` maximizes `x ↦ λ * x - f(x)`.
- `Papers.«arxiv-2609.23751».mem_subdifferential_iff_isMaxOn_sub`,
  `Papers.«arxiv-2609.23751».hasDerivAt_convexOn_supporting_line`: equivalence with subgradients
  and tangent lines of differentiable convex functions.
- `Papers.«arxiv-2609.23751».convex_epigraph_fenchelDual`,
  `Papers.«arxiv-2609.23751».convexOn_fenchelDualValue`: convexity of the Fenchel dual `f*` for
  arbitrary (possibly nonconvex) `f`.
- `Papers.«arxiv-2609.23751».fenchelDual_biconjugate_le`,
  `Papers.«arxiv-2609.23751».fenchelDual_biconjugate_eq_of_convexOn_continuous`: Fenchel–Moreau
  recovery `f**(x) = f(x)` of a continuous convex function from its supporting hyperplanes.

## Source correspondence

- Section 3 (Fenchel conjugate definition and `-g(λ) = f*(λ)`): `fenchelDual`,
  `fenchelDualValue`, `neg_dualFun_eq_fenchelDual`, `dualFun_eq_neg_fenchelDual`,
  `neg_dualValue_eq_fenchelDualValue`.
- Section 3 (`\label{fig:supporting-hyperplanes}`, supporting hyperplanes and tangent lines):
  `fenchelDual_le_coe_iff_forall_sub_le`, `sub_fenchelDualValue_le`,
  `fenchelDualValue_le_of_forall_sub_le`, `sub_fenchelDualValue_eq_iff_isMaxOn`,
  `mem_subdifferential_iff_isMaxOn_sub`, `hasDerivAt_convexOn_supporting_line`.
- Section 3 (`\label{fig:dualvslambda}`, convexity of `f*(λ)` and Fenchel–Moreau recovery):
  `convex_epigraph_fenchelDual`, `convexOn_fenchelDualValue`, `fenchelDual_biconjugate_le`,
  `fenchelDual_biconjugate_eq_of_convexOn_continuous`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Papers.arxiv_2609_23751

/-! ### Fenchel conjugate definitions and basic API -/

/-- The extended-real Fenchel conjugate `f*(λ) = sup_x (λ * x - f(x))` of `f : ℝ → ℝ`,
instantiating `TauCeti.fenchelConjugate` with the standard scalar pairing. -/
def fenchelDual (f : ℝ → ℝ) (lam : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal)) lam

/-- Definitional unfolding of `fenchelDual`. -/
theorem fenchelDual_def (f : ℝ → ℝ) :
    fenchelDual f =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal)) := rfl

/-- Pointwise evaluation formula for `fenchelDual`. -/
theorem fenchelDual_apply (f : ℝ → ℝ) (lam : ℝ) :
    fenchelDual f lam =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal)) lam := rfl

/-- Explicit supremum formula `f*(λ) = ⨆ x : ℝ, (λ * x - f x : EReal)`. -/
theorem fenchelDual_eq_iSup (f : ℝ → ℝ) (lam : ℝ) :
    fenchelDual f lam = ⨆ x : ℝ, ((lam * x - f x : ℝ) : EReal) := by
  rw [fenchelDual_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp only [LinearMap.mul_apply', mul_comm x lam, EReal.coe_sub]

/-- Every primal point `x` gives a lower bound `λ * x - f(x) ≤ f*(λ)`. -/
theorem le_fenchelDual (f : ℝ → ℝ) (x lam : ℝ) :
    ((lam * x - f x : ℝ) : EReal) ≤ fenchelDual f lam := by
  rw [fenchelDual_eq_iSup]
  exact le_iSup (fun y : ℝ ↦ ((lam * y - f y : ℝ) : EReal)) x

/-- Upper-bound characterization of `fenchelDual`. -/
theorem fenchelDual_le_iff {f : ℝ → ℝ} {lam : ℝ} {a : EReal} :
    fenchelDual f lam ≤ a ↔ ∀ x : ℝ, ((lam * x - f x : ℝ) : EReal) ≤ a := by
  rw [fenchelDual_eq_iSup]
  exact iSup_le_iff

/-- `fenchelDual f lam` never equals `⊥`. -/
@[simp, grind .]
theorem fenchelDual_ne_bot (f : ℝ → ℝ) (lam : ℝ) : fenchelDual f lam ≠ ⊥ := by
  rw [fenchelDual_apply]
  exact TauCeti.fenchelConjugate_ne_bot (B := LinearMap.mul ℝ ℝ)
    (f := fun x : ℝ ↦ (f x : EReal)) (EReal.coe_ne_top (f 0)) lam

/-- `fenchelDual f lam` is always bounded below by `-f(0)`. -/
theorem neg_f_zero_le_fenchelDual (f : ℝ → ℝ) (lam : ℝ) :
    ((-f 0 : ℝ) : EReal) ≤ fenchelDual f lam := by
  simpa using le_fenchelDual f 0 lam

/-- Real-valued Fenchel conjugate `sSup (Set.range fun x ↦ λ * x - f(x))`, intended for use
under an explicit `BddAbove` guard. -/
def fenchelDualValue (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ lam * x - f x)

/-- Definitional unfolding of `fenchelDualValue`. -/
theorem fenchelDualValue_def (f : ℝ → ℝ) :
    fenchelDualValue f = fun lam ↦ sSup (Set.range fun x : ℝ ↦ lam * x - f x) := rfl

/-- Pointwise evaluation formula for `fenchelDualValue`. -/
theorem fenchelDualValue_apply (f : ℝ → ℝ) (lam : ℝ) :
    fenchelDualValue f lam = sSup (Set.range fun x : ℝ ↦ lam * x - f x) := rfl

/-- When `x ↦ λ * x - f(x)` is bounded above, `λ * x - f(x) ≤ fenchelDualValue f lam`. -/
theorem le_fenchelDualValue {f : ℝ → ℝ} {lam : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x)) (x : ℝ) :
    lam * x - f x ≤ fenchelDualValue f lam :=
  le_csSup hbdd ⟨x, rfl⟩

/-- Least-upper-bound characterization of `fenchelDualValue` under `BddAbove`. -/
theorem fenchelDualValue_le_iff {f : ℝ → ℝ} {lam r : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x)) :
    fenchelDualValue f lam ≤ r ↔ ∀ x : ℝ, lam * x - f x ≤ r :=
  ⟨fun hr x ↦ (le_fenchelDualValue hbdd x).trans hr,
    fun h ↦ csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 h)⟩

/-- When `x ↦ λ * x - f(x)` is bounded above, `fenchelDualValue f lam` coincides with
`fenchelDual f lam`. -/
theorem coe_fenchelDualValue_eq_fenchelDual {f : ℝ → ℝ} {lam : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x)) :
    (fenchelDualValue f lam : EReal) = fenchelDual f lam := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := hbdd
    have htop : fenchelDual f lam ≤ (r : EReal) :=
      fenchelDual_le_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hr ⟨x, rfl⟩)
    have hne : fenchelDual f lam ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top r) htop
    have hcoe : ((fenchelDual f lam).toReal : EReal) = fenchelDual f lam :=
      EReal.coe_toReal hne (fenchelDual_ne_bot f lam)
    have hle : fenchelDualValue f lam ≤ (fenchelDual f lam).toReal :=
      (fenchelDualValue_le_iff ⟨r, hr⟩).2 fun x ↦ by
        rw [← EReal.coe_le_coe_iff, hcoe]
        exact le_fenchelDual f x lam
    rw [← hcoe]
    exact EReal.coe_le_coe_iff.2 hle
  · exact fenchelDual_le_iff.2 fun x ↦
      EReal.coe_le_coe_iff.2 (le_fenchelDualValue hbdd x)

/-- `fenchelDual f lam` is finite (`≠ ⊤`) if and only if `x ↦ λ * x - f(x)` is bounded above. -/
theorem fenchelDual_ne_top_iff_bddAbove {f : ℝ → ℝ} {lam : ℝ} :
    fenchelDual f lam ≠ ⊤ ↔ BddAbove (Set.range fun x : ℝ ↦ lam * x - f x) := by
  constructor
  · intro hne
    refine ⟨(fenchelDual f lam).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne (fenchelDual_ne_bot f lam)]
    exact le_fenchelDual f x lam
  · rintro ⟨r, hr⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top r)
      (fenchelDual_le_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hr ⟨x, rfl⟩))

/-- When `x₀` maximizes `x ↦ λ * x - f(x)` globally, `fenchelDual f lam` equals
`(λ * x₀ - f x₀ : EReal)`. -/
theorem fenchelDual_eq_coe_of_isMaxOn {f : ℝ → ℝ} {lam x₀ : ℝ}
    (hmax : IsMaxOn (fun x ↦ lam * x - f x) Set.univ x₀) :
    fenchelDual f lam = ((lam * x₀ - f x₀ : ℝ) : EReal) :=
  le_antisymm
    (fenchelDual_le_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hmax (Set.mem_univ x)))
    (le_fenchelDual f x₀ lam)

/-- When `x₀` maximizes `x ↦ λ * x - f(x)` globally,
`fenchelDualValue f lam = λ * x₀ - f(x₀)`. -/
theorem fenchelDualValue_eq_of_isMaxOn {f : ℝ → ℝ} {lam x₀ : ℝ}
    (hmax : IsMaxOn (fun x ↦ lam * x - f x) Set.univ x₀) :
    fenchelDualValue f lam = lam * x₀ - f x₀ := by
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x) :=
    ⟨lam * x₀ - f x₀, Set.forall_mem_range.2 fun x ↦ hmax (Set.mem_univ x)⟩
  exact le_antisymm ((fenchelDualValue_le_iff hbdd).2 fun x ↦ hmax (Set.mem_univ x))
    (le_fenchelDualValue hbdd x₀)

/-! ### Negation relation `-g(λ) = f*(λ)` with the Lagrangian dual -/

/-- Exact identity `-g(λ) = f*(λ)` relating the Lagrangian dual function `dualFun f` and the
Fenchel conjugate `fenchelDual f`. -/
theorem neg_dualFun_eq_fenchelDual (f : ℝ → ℝ) (lam : ℝ) :
    -dualFun f lam = fenchelDual f lam := by
  refine le_antisymm ?_ ?_
  · rw [← neg_neg (fenchelDual f lam), EReal.neg_le_neg_iff, dualFun_apply]
    refine le_iInf fun x ↦ ?_
    have hle : ((lam * x - f x : ℝ) : EReal) ≤ fenchelDual f lam := le_fenchelDual f x lam
    have hneg := EReal.neg_le_neg_iff.2 hle
    have hcoe : -((lam * x - f x : ℝ) : EReal) = (lagrangian f x lam : EReal) := by
      rw [← EReal.coe_neg, lagrangian_apply]
      congr 1
      ring
    rwa [hcoe] at hneg
  · rw [fenchelDual_le_iff]
    intro x
    have hle := dualFun_le f x lam
    have hneg := EReal.neg_le_neg_iff.2 hle
    have hcoe : -(lagrangian f x lam : EReal) = ((lam * x - f x : ℝ) : EReal) := by
      rw [← EReal.coe_neg, lagrangian_apply]
      congr 1
      ring
    rwa [hcoe] at hneg

/-- Dual form `g(λ) = -f*(λ)` expressing the Lagrangian dual function as the negated
Fenchel conjugate. -/
theorem dualFun_eq_neg_fenchelDual (f : ℝ → ℝ) (lam : ℝ) :
    dualFun f lam = -fenchelDual f lam := by
  rw [← neg_dualFun_eq_fenchelDual, neg_neg]

/-- Real-valued negation identity `-dualValue f lam = fenchelDualValue f lam` when
`x ↦ f(x) - λ * x` is bounded below. -/
theorem neg_dualValue_eq_fenchelDualValue {f : ℝ → ℝ} {lam : ℝ}
    (hbdd : BddBelow (Set.range fun x : ℝ ↦ lagrangian f x lam)) :
    -dualValue f lam = fenchelDualValue f lam := by
  have hbdd' : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x) := by
    obtain ⟨r, hr⟩ := hbdd
    refine ⟨-r, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : r ≤ lagrangian f x lam := hr ⟨x, rfl⟩
    simp only [lagrangian_apply] at hx
    linarith
  rw [← EReal.coe_eq_coe_iff, EReal.coe_neg, coe_dualValue_eq_dualFun hbdd,
    coe_fenchelDualValue_eq_fenchelDual hbdd', neg_dualFun_eq_fenchelDual]

/-! ### Supporting hyperplanes and tangent lines -/

/-- A vertical shift `Δ` makes the line `x ↦ λ * x - Δ` a global lower bound of `f`
(`∀ x, λ * x - Δ ≤ f(x)`) if and only if `f*(λ) ≤ Δ`. -/
theorem fenchelDual_le_coe_iff_forall_sub_le (f : ℝ → ℝ) (lam shift : ℝ) :
    fenchelDual f lam ≤ (shift : EReal) ↔ ∀ x : ℝ, lam * x - shift ≤ f x := by
  rw [fenchelDual_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

/-- When `x ↦ λ * x - f(x)` is bounded above, shifting the line `x ↦ λ * x` down by
`Δ_λ = f*(λ)` yields a global affine minorant `λ * x - f*(λ) ≤ f(x)` of `f`. -/
theorem sub_fenchelDualValue_le {f : ℝ → ℝ} {lam : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x)) (x : ℝ) :
    lam * x - fenchelDualValue f lam ≤ f x := by
  have hle := le_fenchelDualValue hbdd x
  linarith

/-- `fenchelDualValue f lam` is the smallest vertical shift `Δ` such that `x ↦ λ * x - Δ`
lies everywhere below `f`. -/
theorem fenchelDualValue_le_of_forall_sub_le {f : ℝ → ℝ} {lam shift : ℝ}
    (h : ∀ x : ℝ, lam * x - shift ≤ f x) :
    fenchelDualValue f lam ≤ shift := by
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x) := by
    refine ⟨shift, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := h x
    linarith
  exact (fenchelDualValue_le_iff hbdd).2 fun x ↦ by
    have hx := h x
    linarith

/-- The shifted line `x ↦ λ * x - f*(λ)` is a global affine minorant that grazes `f` at `x₀`
(`λ * x₀ - f*(λ) = f(x₀)`) if and only if `x₀` maximizes `x ↦ λ * x - f(x)` globally. -/
theorem sub_fenchelDualValue_eq_iff_isMaxOn (f : ℝ → ℝ) (lam x₀ : ℝ) :
    (BddAbove (Set.range fun x : ℝ ↦ lam * x - f x) ∧
      lam * x₀ - fenchelDualValue f lam = f x₀) ↔
      IsMaxOn (fun x : ℝ ↦ lam * x - f x) Set.univ x₀ := by
  constructor
  · rintro ⟨hbdd, heq⟩ x _
    simp only [Set.mem_ofPred_eq]
    have hminor := sub_fenchelDualValue_le hbdd x
    linarith
  · intro hmax
    have hbdd : BddAbove (Set.range fun x : ℝ ↦ lam * x - f x) :=
      ⟨lam * x₀ - f x₀, Set.forall_mem_range.2 fun x ↦ hmax (Set.mem_univ x)⟩
    refine ⟨hbdd, ?_⟩
    rw [fenchelDualValue_eq_of_isMaxOn hmax]
    ring

/-- Subgradient characterization: `λ` belongs to the subdifferential `∂f(x₀)` (with respect
to the scalar pairing) if and only if `x₀` maximizes `x ↦ λ * x - f(x)` globally. -/
theorem mem_subdifferential_iff_isMaxOn_sub (f : ℝ → ℝ) (lam x₀ : ℝ) :
    lam ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal)) x₀ ↔
      IsMaxOn (fun x : ℝ ↦ lam * x - f x) Set.univ x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
  constructor
  · intro hmin x _
    have h := hmin (Set.mem_univ x)
    simp only [Set.mem_ofPred_eq, LinearMap.mul_apply', mul_comm x lam, mul_comm x₀ lam] at h ⊢
    linarith
  · intro hmax x _
    have h := hmax (Set.mem_univ x)
    simp only [Set.mem_ofPred_eq, LinearMap.mul_apply', mul_comm x lam, mul_comm x₀ lam] at h ⊢
    linarith

private lemma convexOn_le_add_deriv_mul {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ lam : ℝ} (hderiv : HasDerivAt f lam x₀) (x : ℝ) :
    f x₀ + lam * (x - x₀) ≤ f x := by
  rcases eq_or_ne x x₀ with rfl | _
  · simp
  · set d : ℝ := x - x₀
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t * d)) (lam * d) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t * d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x₀
      have hderiv' : HasDerivAt f lam (x₀ + (0 : ℝ) * d) := by simpa using hderiv
      exact hderiv'.comp (0 : ℝ) hlin
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x₀ + t * d) - f x₀))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (lam * d)) := by
      have hslope := hcomp.tendsto_slope_zero
      simpa only [zero_mul, add_zero, zero_add] using
        hslope.mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) (t := ({0} : Set ℝ)ᶜ)
            fun _ ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        t⁻¹ • (f (x₀ + t * d) - f x₀) ≤ f x - f x₀ := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hconv := hf.2 (Set.mem_univ x₀) (Set.mem_univ x)
        (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • x₀ + t • x = x₀ + t * d := by
        simp only [smul_eq_mul, d]
        ring
      rw [hpt] at hconv
      simp only [smul_eq_mul] at hconv ⊢
      have hdiff : f (x₀ + t * d) - f x₀ ≤ t * (f x - f x₀) := by linarith
      calc
        t⁻¹ * (f (x₀ + t * d) - f x₀) ≤ t⁻¹ * (t * (f x - f x₀)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 ht0.le)
        _ = f x - f x₀ := inv_mul_cancel_left₀ ht0.ne' _
    have hlim := le_of_tendsto htend hev
    linarith

/-- Tangent line of a differentiable convex function: if `f : ℝ → ℝ` is convex on `ℝ` and
differentiable at `x₀` with slope `λ = f'(x₀)`, then `f*(λ) = λ * x₀ - f(x₀)` and the
tangent line `x ↦ f(x₀) + λ * (x - x₀)` coincides with `x ↦ λ * x - f*(λ)` and supports `f`
globally from below. -/
theorem hasDerivAt_convexOn_supporting_line {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x₀ lam : ℝ} (hderiv : HasDerivAt f lam x₀) :
    IsMaxOn (fun x : ℝ ↦ lam * x - f x) Set.univ x₀ ∧
      fenchelDualValue f lam = lam * x₀ - f x₀ ∧
      (∀ x : ℝ, f x₀ + lam * (x - x₀) = lam * x - fenchelDualValue f lam) ∧
      (∀ x : ℝ, lam * x - fenchelDualValue f lam ≤ f x) := by
  have hmax : IsMaxOn (fun x : ℝ ↦ lam * x - f x) Set.univ x₀ := by
    intro x _
    simp only [Set.mem_ofPred_eq]
    have hsub := convexOn_le_add_deriv_mul hf hderiv x
    linarith
  have hval := fenchelDualValue_eq_of_isMaxOn hmax
  refine ⟨hmax, hval, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hval]
    ring
  · rw [hval]
    have hsub := convexOn_le_add_deriv_mul hf hderiv x
    linarith

/-! ### Convexity of `f*(λ)` and Fenchel–Moreau recovery -/

/-- For an arbitrary (not necessarily convex) function `f : ℝ → ℝ`, the real epigraph
`{(λ, r) | f*(λ) ≤ r}` of the Fenchel conjugate `f*` is convex. -/
theorem convex_epigraph_fenchelDual (f : ℝ → ℝ) :
    Convex ℝ {p : ℝ × ℝ | fenchelDual f p.1 ≤ (p.2 : EReal)} := by
  rw [fenchelDual_def]
  exact TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal))

/-- For an arbitrary function `f : ℝ → ℝ`, `fenchelDualValue f` is convex on every convex
set `D` where `x ↦ λ * x - f(x)` is bounded above. -/
theorem convexOn_fenchelDualValue {f : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hbdd : ∀ lam ∈ D, BddAbove (Set.range fun x : ℝ ↦ lam * x - f x)) :
    ConvexOn ℝ D (fenchelDualValue f) := by
  refine ⟨hD, fun lam₁ h1 lam₂ h2 a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  have h1x : lam₁ * x - f x ≤ fenchelDualValue f lam₁ := le_fenchelDualValue (hbdd lam₁ h1) x
  have h2x : lam₂ * x - f x ≤ fenchelDualValue f lam₂ := le_fenchelDualValue (hbdd lam₂ h2) x
  have haff : (a * lam₁ + b * lam₂) * x - f x =
      a * (lam₁ * x - f x) + b * (lam₂ * x - f x) := by
    calc
      (a * lam₁ + b * lam₂) * x - f x
          = (a * lam₁ + b * lam₂) * x - (a + b) * f x := by rw [hab, one_mul]
      _ = a * (lam₁ * x - f x) + b * (lam₂ * x - f x) := by ring
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1x ha) (mul_le_mul_of_nonneg_left h2x hb)

/-- The biconjugate `f**(x) = ⨆ λ : ℝ, ((λ * x : EReal) - f*(λ))` always bounds `f(x)` from
below (`f**(x) ≤ f(x)`). -/
theorem fenchelDual_biconjugate_le (f : ℝ → ℝ) (x : ℝ) :
    (⨆ lam : ℝ, (((lam * x : ℝ) : EReal) - fenchelDual f lam)) ≤ (f x : EReal) := by
  have hle := TauCeti.fenchelConjugate_flip_fenchelConjugate_le
    (LinearMap.mul ℝ ℝ) (fun z : ℝ ↦ (f z : EReal)) x
  rw [TauCeti.fenchelConjugate_apply] at hle
  simpa [fenchelDual_def, LinearMap.flip_apply, LinearMap.mul_apply'] using hle

/-- **Fenchel–Moreau supporting-hyperplane recovery**: for a continuous convex function
`f : ℝ → ℝ`, its supporting hyperplanes completely recover `f`:
`f**(x) = ⨆ λ : ℝ, ((λ * x : EReal) - f*(λ)) = f(x)` for every `x : ℝ`. -/
theorem fenchelDual_biconjugate_eq_of_convexOn_continuous {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (x : ℝ) :
    (⨆ lam : ℝ, (((lam * x : ℝ) : EReal) - fenchelDual f lam)) = (f x : EReal) := by
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ z : ℝ, LinearMap.mul ℝ ℝ z y = ℓ z := by
    intro ℓ
    refine ⟨ℓ 1, fun z ↦ ?_⟩
    simp only [LinearMap.mul_apply']
    calc
      z * ℓ 1 = ℓ (z • (1 : ℝ)) := by rw [map_smul, smul_eq_mul]
      _ = ℓ z := by simp
  have hepi : Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    have hset : {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ f p.1 ≤ p.2} := by
      ext p
      simp [EReal.coe_le_coe_iff]
    rw [hset]
    exact hf_conv.convex_epigraph
  have hlsc : LowerSemicontinuous (fun z : ℝ ↦ (f z : EReal)) :=
    (EReal.continuous_coe_iff.2 hf_cont).lowerSemicontinuous
  have hfm := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hepi hlsc
    (fun z ↦ EReal.coe_ne_bot (f z))
  have hfm_x := congrFun hfm x
  rw [TauCeti.fenchelConjugate_apply] at hfm_x
  simpa [fenchelDual_def, LinearMap.flip_apply, LinearMap.mul_apply'] using hfm_x

end Papers.arxiv_2609_23751

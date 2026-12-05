module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adrian Göß,
"Clash of MINLP Relaxations: Piecewise Linear vs. Global Parabolic",
arXiv:2603.16505 (v1), https://arxiv.org/abs/2603.16505v1.
Original paper copyright (c) 2026 Adrian Göß, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Global One-Sided Parabolic Bounds and Quadratic-Coefficient Characterization

Foundational definitions and analytic bounds for the global one-sided parabolic (PARA)
approximation method of Adrian Göß, *Clash of MINLP Relaxations: Piecewise Linear vs. Global
Parabolic* (`arXiv:2603.16505v1`), verified under standard Lean axioms.

## Main declarations

- **Parabolas & envelopes**:
  `Papers.arxiv_2603_16505.Parabola`, `Papers.arxiv_2603_16505.paraEnvelope`,
  `Papers.arxiv_2603_16505.paraEnvelope_bounds_of_cover`.
- **Local subproblem**:
  `Papers.arxiv_2603_16505.IsLocalParaSolution`,
  `Papers.arxiv_2603_16505.isLocalParaSolution_iff_sSup`.
- **Boundary system, quadratic factor & parameterized parabola**:
  `Papers.arxiv_2603_16505.EndpointPinned`, `Papers.arxiv_2603_16505.endpointMatrix`,
  `Papers.arxiv_2603_16505.endpointPinned_iff_mulVec`, `Papers.arxiv_2603_16505.pinFactor`,
  `Papers.arxiv_2603_16505.pinnedParabola`,
  `Papers.arxiv_2603_16505.existsUnique_endpointPinned`.
- **Quadratic bounds, endpoint limits & saddle feasibility**: `Papers.arxiv_2603_16505.quadBoundA`,
  `Papers.arxiv_2603_16505.quadBoundB`, `Papers.arxiv_2603_16505.bounds_on_a`,
  `Papers.arxiv_2603_16505.initialQuadUpper`, `Papers.arxiv_2603_16505.a_le_initialQuadUpper`,
  `Papers.arxiv_2603_16505.lowerQuadBoundEReal`, `Papers.arxiv_2603_16505.upperQuadBoundEReal`,
  `Papers.arxiv_2603_16505.exists_localParaSolution_endpointPinned_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_16505

open scoped Matrix

/-! ### Parabolas and Global One-Sided Parabolic Envelopes -/

/-- A univariate quadratic function `x ↦ a * x ^ 2 + b * x + c` representing a parabola. -/
@[ext] structure Parabola where
  /-- Quadratic coefficient `a`. -/
  a : ℝ
  /-- Linear coefficient `b`. -/
  b : ℝ
  /-- Constant coefficient `c`. -/
  c : ℝ

namespace Parabola

/-- Evaluation of a parabola `p` at `x : ℝ`, given by `p.a * x ^ 2 + p.b * x + p.c`. -/
def eval (p : Parabola) (x : ℝ) : ℝ := p.a * x ^ 2 + p.b * x + p.c
theorem eval_def (p : Parabola) : p.eval = fun x ↦ p.a * x ^ 2 + p.b * x + p.c := by rfl
@[simp, grind =] theorem eval_apply (p : Parabola) (x : ℝ) :
    p.eval x = p.a * x ^ 2 + p.b * x + p.c := by rfl
theorem eval_mk (a b c x : ℝ) : (Parabola.mk a b c).eval x = a * x ^ 2 + b * x + c := by rfl
/-- Evaluation of any parabola is continuous on `ℝ`. -/
theorem continuous_eval (p : Parabola) : Continuous p.eval := by rw [eval_def]; fun_prop

/-- The derivative of `p.eval` at `x` is `2 * p.a * x + p.b`. -/
theorem hasDerivAt_eval (p : Parabola) (x : ℝ) : HasDerivAt p.eval (2 * p.a * x + p.b) x := by
  rw [eval_def]
  exact ((((hasDerivAt_pow 2 x).const_mul p.a).fun_add
    ((hasDerivAt_id x).const_mul p.b)).fun_add (hasDerivAt_const x p.c)).congr_deriv (by ring)

/-- Closed-form derivative `deriv p.eval x = 2 * p.a * x + p.b`. -/
@[simp, grind =] theorem deriv_eval (p : Parabola) (x : ℝ) :
    deriv p.eval x = 2 * p.a * x + p.b := (p.hasDerivAt_eval x).deriv

/-- A parabola with nonpositive quadratic coefficient `p.a ≤ 0` is concave on `ℝ`. -/
theorem concaveOn_eval_of_nonpos {p : Parabola} (ha : p.a ≤ 0) :
    ConcaveOn ℝ Set.univ p.eval := by
  have hanti : AntitoneOn (deriv p.eval) (interior Set.univ) := fun x _ y _ hxy ↦ by
    rw [p.deriv_eval, p.deriv_eval]; nlinarith
  exact hanti.concaveOn_of_deriv convex_univ p.continuous_eval.continuousOn
    fun x _ ↦ (p.hasDerivAt_eval x).differentiableAt.differentiableWithinAt

/-- A parabola with negative quadratic coefficient `p.a < 0` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_eval_of_neg {p : Parabola} (ha : p.a < 0) :
    StrictConcaveOn ℝ Set.univ p.eval := by
  have hanti : StrictAntiOn (deriv p.eval) (interior Set.univ) := fun x _ y _ hxy ↦ by
    rw [p.deriv_eval, p.deriv_eval]; nlinarith
  exact hanti.strictConcaveOn_of_deriv convex_univ p.continuous_eval.continuousOn

end Parabola

/-- Global one-sided parabolic envelope `x ↦ max_{k ∈ Fin K} (p k).eval x` of `K > 0` parabolas. -/
def paraEnvelope {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola) (x : ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ (p k).eval x)
theorem paraEnvelope_def {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola) (x : ℝ) :
    paraEnvelope hK p x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ (p k).eval x) := by rfl
/-- Every constituent parabola `(p k).eval x` is bounded above by `paraEnvelope hK p x`. -/
theorem le_paraEnvelope {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola) (k : Fin K) (x : ℝ) :
    (p k).eval x ≤ paraEnvelope hK p x := by
  rw [paraEnvelope_def]; exact Finset.le_sup' (f := fun j ↦ (p j).eval x) (Finset.mem_univ k)

/-- Epigraph reformulation: `paraEnvelope hK p x ≤ y` iff `(p k).eval x ≤ y` for all `k`. -/
@[simp, grind =] theorem paraEnvelope_le_iff {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola)
    (x y : ℝ) : paraEnvelope hK p x ≤ y ↔ ∀ k : Fin K, (p k).eval x ≤ y := by
  rw [paraEnvelope_def, Finset.sup'_le_iff]; simp

/-- At every `x`, `paraEnvelope hK p x` is attained by at least one index `k : Fin K`. -/
theorem exists_eq_paraEnvelope {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola) (x : ℝ) :
    ∃ k : Fin K, (p k).eval x = paraEnvelope hK p x := by
  rw [paraEnvelope_def]
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun j ↦ (p j).eval x)
  exact ⟨k, hk.symm⟩

/-- The finite pointwise maximum `paraEnvelope hK p` is continuous on `ℝ`. -/
theorem continuous_paraEnvelope {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola) :
    Continuous (paraEnvelope hK p) := by
  convert Finset.sup'_induction (p := fun g : ℝ → ℝ ↦ Continuous g)
    (H := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (f := fun k x ↦ (p k).eval x)
    (fun _ hg₁ _ hg₂ ↦ Continuous.sup hg₁ hg₂) (fun k _ ↦ (p k).continuous_eval) using 1
  ext x; rw [paraEnvelope_def, Finset.sup'_apply]

/-- Pointwise `ε`-approximation and underestimation bounds for `paraEnvelope` over covered `D`. -/
theorem paraEnvelope_bounds_of_cover {K : ℕ} (hK : 0 < K) (p : Fin K → Parabola)
    (f : ℝ → ℝ) (D : Set ℝ) (Dsub : Fin K → Set ℝ) (ε : ℝ) (hcover : ⋃ k : Fin K, Dsub k = D)
    (happrox : ∀ k : Fin K, ∀ x ∈ Dsub k, f x - ε ≤ (p k).eval x)
    (hunder : ∀ k : Fin K, ∀ x ∈ D, (p k).eval x ≤ f x) :
    ∀ x ∈ D, f x - ε ≤ paraEnvelope hK p x ∧ paraEnvelope hK p x ≤ f x := by
  intro x hx
  refine ⟨?_, (paraEnvelope_le_iff hK p x (f x)).mpr fun k ↦ hunder k x hx⟩
  rw [← hcover] at hx; obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
  exact (happrox k x hxk).trans (le_paraEnvelope hK p k x)

/-! ### Local Semi-Infinite Subproblem -/

/-- Feasibility predicate for a parabola `p` on `[tLb, tUb] ⊆ [xLb, xUb]` with tolerance `ε`. -/
def IsLocalParaSolution (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (p : Parabola) : Prop :=
  (∀ x ∈ Set.Icc tLb tUb, f x - ε ≤ p.eval x) ∧ (∀ x ∈ Set.Icc xLb xUb, p.eval x ≤ f x)
theorem isLocalParaSolution_def (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (p : Parabola) :
    IsLocalParaSolution f xLb xUb tLb tUb ε p =
      ((∀ x ∈ Set.Icc tLb tUb, f x - ε ≤ p.eval x) ∧ (∀ x ∈ Set.Icc xLb xUb, p.eval x ≤ f x)) := by
  rfl
@[simp, grind =] theorem isLocalParaSolution_iff (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ)
    (p : Parabola) : IsLocalParaSolution f xLb xUb tLb tUb ε p ↔
      (∀ x ∈ Set.Icc tLb tUb, f x - ε ≤ p.eval x) ∧ (∀ x ∈ Set.Icc xLb xUb, p.eval x ≤ f x) := by
  rfl

/-- Attainment of the global underestimation violation maximum of `p.eval - f` on `[xLb, xUb]`. -/
theorem exists_maximizer_global_violation {f : ℝ → ℝ} {xLb xUb : ℝ} (hdom : xLb ≤ xUb)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (p : Parabola) :
    ∃ zGlobal ∈ Set.Icc xLb xUb, IsMaxOn (fun x ↦ p.eval x - f x) (Set.Icc xLb xUb) zGlobal :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hdom) (p.continuous_eval.continuousOn.sub hf)

/-- Attainment of the local approximation violation maximum of `f - p.eval` on `[tLb, tUb]`. -/
theorem exists_maximizer_local_violation {f : ℝ → ℝ} {xLb xUb tLb tUb : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb ≤ tUb) (hU : tUb ≤ xUb)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (p : Parabola) :
    ∃ zLocal ∈ Set.Icc tLb tUb, IsMaxOn (fun x ↦ f x - p.eval x) (Set.Icc tLb tUb) zLocal :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht)
    ((hf.mono (Set.Icc_subset_Icc hL hU)).sub p.continuous_eval.continuousOn)

/-- Compact-interval supremum characterization of `IsLocalParaSolution`. -/
theorem isLocalParaSolution_iff_sSup {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb ≤ tUb) (hU : tUb ≤ xUb)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (p : Parabola) :
    IsLocalParaSolution f xLb xUb tLb tUb ε p ↔
      sSup ((fun x ↦ f x - p.eval x) '' Set.Icc tLb tUb) ≤ ε ∧
        sSup ((fun x ↦ p.eval x - f x) '' Set.Icc xLb xUb) ≤ 0 := by
  have hne_loc := (Set.nonempty_Icc.mpr ht).image (fun x ↦ f x - p.eval x)
  have hne_dom := (Set.nonempty_Icc.mpr (hL.trans (ht.trans hU))).image (fun x ↦ p.eval x - f x)
  have hbdd_loc : BddAbove ((fun x ↦ f x - p.eval x) '' Set.Icc tLb tUb) :=
    (isCompact_Icc.image_of_continuousOn
      ((hf.mono (Set.Icc_subset_Icc hL hU)).sub p.continuous_eval.continuousOn)).bddAbove
  have hbdd_dom : BddAbove ((fun x ↦ p.eval x - f x) '' Set.Icc xLb xUb) :=
    (isCompact_Icc.image_of_continuousOn (p.continuous_eval.continuousOn.sub hf)).bddAbove
  rw [isLocalParaSolution_iff, csSup_le_iff hbdd_loc hne_loc, csSup_le_iff hbdd_dom hne_dom]
  exact ⟨fun ⟨hl, hg⟩ ↦ ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [hl x hx],
      fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [hg x hx]⟩,
    fun ⟨hl, hg⟩ ↦ ⟨fun x hx ↦ by linarith [hl _ ⟨x, hx, rfl⟩],
      fun x hx ↦ by linarith [hg _ ⟨x, hx, rfl⟩]⟩⟩

/-! ### Boundary System, Quadratic Factor, and Parameterized Parabola -/

/-- Endpoint-pinning condition requiring `p` to meet `f - ε` at `tLb` and `tUb`. -/
def EndpointPinned (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) : Prop :=
  p.eval tLb = f tLb - ε ∧ p.eval tUb = f tUb - ε
theorem endpointPinned_def (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) :
    EndpointPinned f tLb tUb ε p = (p.eval tLb = f tLb - ε ∧ p.eval tUb = f tUb - ε) := by rfl
@[simp, grind =] theorem endpointPinned_iff (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) :
    EndpointPinned f tLb tUb ε p ↔ p.eval tLb = f tLb - ε ∧ p.eval tUb = f tUb - ε := by rfl

/-- The `2 × 2` coefficient matrix `[tLb, 1; tUb, 1]` for solving `(b, c)` given `a`. -/
def endpointMatrix (tLb tUb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![tLb, 1], ![tUb, 1]]
theorem endpointMatrix_def (tLb tUb : ℝ) :
    endpointMatrix tLb tUb = Matrix.of ![![tLb, 1], ![tUb, 1]] := by rfl
/-- The determinant of `endpointMatrix tLb tUb` equals `tLb - tUb`. -/
@[simp, grind =] theorem det_endpointMatrix (tLb tUb : ℝ) :
    (endpointMatrix tLb tUb).det = tLb - tUb := by rw [endpointMatrix_def, Matrix.det_fin_two]; simp
/-- For `tLb < tUb`, the determinant of `endpointMatrix tLb tUb` is strictly negative. -/
theorem det_endpointMatrix_neg {tLb tUb : ℝ} (ht : tLb < tUb) :
    (endpointMatrix tLb tUb).det < 0 := by rw [det_endpointMatrix]; linarith

/-- Linear-system reformulation `endpointMatrix tLb tUb *ᵥ ![p.b, p.c] = d` of `EndpointPinned`. -/
theorem endpointPinned_iff_mulVec (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) :
    EndpointPinned f tLb tUb ε p ↔
      endpointMatrix tLb tUb *ᵥ ![p.b, p.c] =
        ![f tLb - ε - p.a * tLb ^ 2, f tUb - ε - p.a * tUb ^ 2] := by
  rw [endpointPinned_iff, Parabola.eval_apply, Parabola.eval_apply, endpointMatrix_def,
    funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue]
  exact ⟨fun ⟨hL, hU⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hL, hU⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Root-factored quadratic weight `q(x) = (x - tLb) * (x - tUb)` multiplying `a`. -/
def pinFactor (tLb tUb x : ℝ) : ℝ := (x - tLb) * (x - tUb)
theorem pinFactor_def (tLb tUb : ℝ) : pinFactor tLb tUb = fun x ↦ (x - tLb) * (x - tUb) := by rfl
@[simp, grind =] theorem pinFactor_apply (tLb tUb x : ℝ) :
    pinFactor tLb tUb x = (x - tLb) * (x - tUb) := by rfl

/-- Outside `[tLb, tUb]` (for `tLb < tUb`), `pinFactor tLb tUb x` is strictly positive. -/
theorem pinFactor_pos_of_not_mem_Icc {tLb tUb x : ℝ} (ht : tLb < tUb) (hx : x ∉ Set.Icc tLb tUb) :
    0 < pinFactor tLb tUb x := by
  rw [pinFactor_apply]; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlt | hgt
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)

/-- Strictly inside `(tLb, tUb)`, `pinFactor tLb tUb x` is strictly negative. -/
theorem pinFactor_neg_of_mem_Ioo {tLb tUb x : ℝ} (hx : x ∈ Set.Ioo tLb tUb) :
    pinFactor tLb tUb x < 0 := by
  rw [pinFactor_apply]; exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])

/-- Value `-(tUb - tLb) ^ 2 / 4` of `pinFactor tLb tUb` at the midpoint `(tLb + tUb) / 2`. -/
theorem pinFactor_midpoint (tLb tUb : ℝ) :
    pinFactor tLb tUb ((tLb + tUb) / 2) = -(tUb - tLb) ^ 2 / 4 := by rw [pinFactor_apply]; ring

/-- Global lower bound `-(tUb - tLb) ^ 2 / 4 ≤ pinFactor tLb tUb x` on `ℝ`. -/
theorem neg_sq_div_four_le_pinFactor (tLb tUb x : ℝ) :
    -(tUb - tLb) ^ 2 / 4 ≤ pinFactor tLb tUb x := by
  rw [pinFactor_apply]; nlinarith [sq_nonneg (2 * x - (tLb + tUb))]

/-- On `[xLb, xUb]`, `pinFactor tLb tUb` is bounded above by the maximum at the endpoints. -/
theorem pinFactor_le_max_endpoints {tLb tUb xLb xUb x : ℝ} (hx : x ∈ Set.Icc xLb xUb) :
    pinFactor tLb tUb x ≤ max (pinFactor tLb tUb xLb) (pinFactor tLb tUb xUb) := by
  rcases le_total (2 * x) (tLb + tUb) with hle | hge
  · refine le_trans ?_ (le_max_left _ _); rw [pinFactor_apply, pinFactor_apply]; nlinarith [hx.1]
  · refine le_trans ?_ (le_max_right _ _); rw [pinFactor_apply, pinFactor_apply]; nlinarith [hx.2]

/-- If `[xLb, xUb] \ [tLb, tUb]` is nonempty, `max (pinFactor ... xLb) (pinFactor ... xUb) > 0`. -/
theorem max_pinFactor_endpoints_pos {tLb tUb xLb xUb : ℝ} (ht : tLb < tUb)
    (hne : (Set.Icc xLb xUb \ Set.Icc tLb tUb).Nonempty) :
    0 < max (pinFactor tLb tUb xLb) (pinFactor tLb tUb xUb) := by
  obtain ⟨x, hxIcc, hxNot⟩ := hne
  exact (pinFactor_pos_of_not_mem_Icc ht hxNot).trans_le (pinFactor_le_max_endpoints hxIcc)

/-- Parabola with quadratic coefficient `a` pinned to `f - ε` at `tLb` and `tUb`. -/
noncomputable def pinnedParabola (f : ℝ → ℝ) (tLb tUb ε a : ℝ) : Parabola where
  a := a
  b := (f tUb - f tLb) / (tUb - tLb) - a * (tUb + tLb)
  c := f tLb - ε + tLb * (a * tUb - (f tUb - f tLb) / (tUb - tLb))
theorem pinnedParabola_def (f : ℝ → ℝ) (tLb tUb ε a : ℝ) :
    pinnedParabola f tLb tUb ε a =
      ⟨a, (f tUb - f tLb) / (tUb - tLb) - a * (tUb + tLb),
        f tLb - ε + tLb * (a * tUb - (f tUb - f tLb) / (tUb - tLb))⟩ := by rfl
@[simp, grind =] theorem pinnedParabola_a (f : ℝ → ℝ) (tLb tUb ε a : ℝ) :
    (pinnedParabola f tLb tUb ε a).a = a := by rfl
@[simp, grind =] theorem pinnedParabola_b (f : ℝ → ℝ) (tLb tUb ε a : ℝ) :
    (pinnedParabola f tLb tUb ε a).b = (f tUb - f tLb) / (tUb - tLb) - a * (tUb + tLb) := by rfl
@[simp, grind =] theorem pinnedParabola_c (f : ℝ → ℝ) (tLb tUb ε a : ℝ) :
    (pinnedParabola f tLb tUb ε a).c =
      f tLb - ε + tLb * (a * tUb - (f tUb - f tLb) / (tUb - tLb)) := by rfl

/-- Symmetric expression for `(pinnedParabola f tLb tUb ε a).c` anchored at `tUb` (`tLb ≠ tUb`). -/
theorem pinnedParabola_c_eq_right (f : ℝ → ℝ) {tLb tUb : ℝ} (hne : tLb ≠ tUb) (ε a : ℝ) :
    (pinnedParabola f tLb tUb ε a).c =
      f tUb - ε + tUb * (a * tLb - (f tUb - f tLb) / (tUb - tLb)) := by
  rw [pinnedParabola_c]; field_simp [sub_ne_zero.mpr hne.symm]; ring

/-- Parameterized form of `pinnedParabola` anchored at `tLb`. -/
theorem pinnedParabola_eval_eq_left (f : ℝ → ℝ) (tLb tUb ε a x : ℝ) :
    (pinnedParabola f tLb tUb ε a).eval x =
      a * ((x - tLb) * (x - tUb)) + (x - tLb) * ((f tUb - f tLb) / (tUb - tLb)) + f tLb - ε := by
  rw [Parabola.eval_apply, pinnedParabola_a, pinnedParabola_b, pinnedParabola_c]; ring

/-- Parameterized form of `pinnedParabola` anchored at `tUb` when `tLb ≠ tUb`. -/
theorem pinnedParabola_eval_eq_right (f : ℝ → ℝ) {tLb tUb : ℝ} (hne : tLb ≠ tUb) (ε a x : ℝ) :
    (pinnedParabola f tLb tUb ε a).eval x =
      a * ((x - tLb) * (x - tUb)) + (x - tUb) * ((f tUb - f tLb) / (tUb - tLb)) + f tUb - ε := by
  rw [pinnedParabola_eval_eq_left]; field_simp [sub_ne_zero.mpr hne.symm]; ring

/-- Pointwise evaluation `(pinnedParabola f tLb tUb ε a).eval x` depends continuously on `a`. -/
theorem continuous_pinnedParabola_a (f : ℝ → ℝ) (tLb tUb ε x : ℝ) :
    Continuous (fun a ↦ (pinnedParabola f tLb tUb ε a).eval x) := by
  simp only [pinnedParabola_eval_eq_left]; fun_prop

/-- Convergence of `aSeq` to `aLim` implies pointwise convergence of `pinnedParabola` values. -/
theorem tendsto_pinnedParabola_eval {α : Type*} {l : Filter α} {aSeq : α → ℝ} {aLim : ℝ}
    (f : ℝ → ℝ) (tLb tUb ε x : ℝ) (ha : Filter.Tendsto aSeq l (nhds aLim)) :
    Filter.Tendsto (fun n ↦ (pinnedParabola f tLb tUb ε (aSeq n)).eval x) l
      (nhds ((pinnedParabola f tLb tUb ε aLim).eval x)) :=
  ((continuous_pinnedParabola_a f tLb tUb ε x).tendsto aLim).comp ha

/-- For `tLb ≠ tUb`, `pinnedParabola f tLb tUb ε a` satisfies `EndpointPinned f tLb tUb ε`. -/
theorem endpointPinned_pinnedParabola (f : ℝ → ℝ) {tLb tUb : ℝ} (hne : tLb ≠ tUb) (ε a : ℝ) :
    EndpointPinned f tLb tUb ε (pinnedParabola f tLb tUb ε a) := by
  rw [endpointPinned_iff]
  exact ⟨by rw [pinnedParabola_eval_eq_left]; ring,
    by rw [pinnedParabola_eval_eq_right f hne]; ring⟩

/-- Any parabola pinned to `f - ε` at `tLb ≠ tUb` coincides with `pinnedParabola` at `p.a`. -/
theorem eq_pinnedParabola_of_endpointPinned {f : ℝ → ℝ} {tLb tUb ε : ℝ} {p : Parabola}
    (hne : tLb ≠ tUb) (hpin : EndpointPinned f tLb tUb ε p) :
    p = pinnedParabola f tLb tUb ε p.a := by
  rcases hpin with ⟨hL, hU⟩; rw [Parabola.eval_apply] at hL hU
  have hb : p.b = (f tUb - f tLb) / (tUb - tLb) - p.a * (tUb + tLb) := by
    have hdiv : p.a * (tUb + tLb) + p.b = (f tUb - f tLb) / (tUb - tLb) :=
      (eq_div_iff (sub_ne_zero.mpr hne.symm)).mpr (by linarith)
    linarith
  exact Parabola.ext rfl (by rw [pinnedParabola_b, hb])
    (by rw [pinnedParabola_c]; rw [hb] at hL; linarith)

/-- For `tLb < tUb` and any `a`, there exists a unique `(b, c)` satisfying `EndpointPinned`. -/
theorem existsUnique_endpointPinned (f : ℝ → ℝ) {tLb tUb : ℝ} (ht : tLb < tUb) (ε a : ℝ) :
    ∃! bc : ℝ × ℝ, EndpointPinned f tLb tUb ε ⟨a, bc.1, bc.2⟩ := by
  refine ⟨((pinnedParabola f tLb tUb ε a).b, (pinnedParabola f tLb tUb ε a).c),
    endpointPinned_pinnedParabola f ht.ne ε a, fun ⟨b, c⟩ hbc ↦ ?_⟩
  have hEq := eq_pinnedParabola_of_endpointPinned ht.ne hbc
  exact Prod.ext (congrArg Parabola.b hEq) (congrArg Parabola.c hEq)

/-- Difference identity between two pinned parabolas at `x`, proportional to `(a₁ - a₂)`. -/
theorem pinnedParabola_eval_sub (f : ℝ → ℝ) (tLb tUb ε a₁ a₂ x : ℝ) :
    (pinnedParabola f tLb tUb ε a₁).eval x - (pinnedParabola f tLb tUb ε a₂).eval x =
      (a₁ - a₂) * ((x - tLb) * (x - tUb)) := by
  rw [pinnedParabola_eval_eq_left, pinnedParabola_eval_eq_left]; ring

/-- Outside `[tLb, tUb]`, `(pinnedParabola f tLb tUb ε a).eval x` is monotone in `a`. -/
theorem pinnedParabola_eval_mono_outside (f : ℝ → ℝ) {xLb xUb tLb tUb ε a₁ a₂ x : ℝ}
    (ht : tLb < tUb) (hx : x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) (ha : a₁ ≤ a₂) :
    (pinnedParabola f tLb tUb ε a₁).eval x ≤ (pinnedParabola f tLb tUb ε a₂).eval x := by
  have hq := pinFactor_pos_of_not_mem_Icc ht hx.2; rw [pinFactor_apply] at hq
  nlinarith [pinnedParabola_eval_sub f tLb tUb ε a₁ a₂ x]

/-- Strictly inside `(tLb, tUb)`, `(pinnedParabola f tLb tUb ε a).eval x` is antitone in `a`. -/
theorem pinnedParabola_eval_anti_interior (f : ℝ → ℝ) {tLb tUb ε a₁ a₂ x : ℝ}
    (hx : x ∈ Set.Ioo tLb tUb) (ha : a₁ ≤ a₂) :
    (pinnedParabola f tLb tUb ε a₂).eval x ≤ (pinnedParabola f tLb tUb ε a₁).eval x := by
  have hq := pinFactor_neg_of_mem_Ioo hx; rw [pinFactor_apply] at hq
  nlinarith [pinnedParabola_eval_sub f tLb tUb ε a₁ a₂ x]

/-! ### Quadratic-Coefficient Bounds -/

/-- Quadratic-coefficient bound `A(xHat)` associated with global underestimation. -/
noncomputable def quadBoundA (f : ℝ → ℝ) (tLb tUb ε xHat : ℝ) : ℝ :=
  (f xHat - f tLb + ε) / ((xHat - tLb) * (xHat - tUb)) -
    (f tUb - f tLb) / ((tUb - tLb) * (xHat - tUb))
theorem quadBoundA_def (f : ℝ → ℝ) (tLb tUb ε xHat : ℝ) :
    quadBoundA f tLb tUb ε xHat =
      (f xHat - f tLb + ε) / ((xHat - tLb) * (xHat - tUb)) -
        (f tUb - f tLb) / ((tUb - tLb) * (xHat - tUb)) := by rfl

/-- Quadratic-coefficient bound `B(xHat)` associated with local approximation. -/
noncomputable def quadBoundB (f : ℝ → ℝ) (tLb tUb xHat : ℝ) : ℝ :=
  (f xHat - f tLb) / ((xHat - tLb) * (xHat - tUb)) -
    (f tUb - f tLb) / ((tUb - tLb) * (xHat - tUb))
theorem quadBoundB_def (f : ℝ → ℝ) (tLb tUb xHat : ℝ) :
    quadBoundB f tLb tUb xHat =
      (f xHat - f tLb) / ((xHat - tLb) * (xHat - tUb)) -
        (f tUb - f tLb) / ((tUb - tLb) * (xHat - tUb)) := by rfl

/-- Factored form of `(pinnedParabola ... a).eval xHat - f xHat` via `quadBoundA`. -/
theorem pinnedParabola_eval_sub_eq_mul_quadBoundA (f : ℝ → ℝ) {tLb tUb xHat : ℝ}
    (ht : tLb ≠ tUb) (hxL : xHat ≠ tLb) (hxU : xHat ≠ tUb) (ε a : ℝ) :
    (pinnedParabola f tLb tUb ε a).eval xHat - f xHat =
      (a - quadBoundA f tLb tUb ε xHat) * ((xHat - tLb) * (xHat - tUb)) := by
  rw [pinnedParabola_eval_eq_left, quadBoundA_def]
  field_simp [sub_ne_zero.mpr ht.symm, sub_ne_zero.mpr hxL, sub_ne_zero.mpr hxU]; ring

/-- Factored form of `(pinnedParabola ... a).eval xHat - (f xHat - ε)` via `quadBoundB`. -/
theorem pinnedParabola_eval_sub_eps_eq_mul_quadBoundB (f : ℝ → ℝ) {tLb tUb xHat : ℝ}
    (ht : tLb ≠ tUb) (hxL : xHat ≠ tLb) (hxU : xHat ≠ tUb) (ε a : ℝ) :
    (pinnedParabola f tLb tUb ε a).eval xHat - (f xHat - ε) =
      (a - quadBoundB f tLb tUb xHat) * ((xHat - tLb) * (xHat - tUb)) := by
  rw [pinnedParabola_eval_eq_left, quadBoundB_def]
  field_simp [sub_ne_zero.mpr ht.symm, sub_ne_zero.mpr hxL, sub_ne_zero.mpr hxU]; ring

/-- Outside `[tLb, tUb]`, `p.eval xHat ≤ f xHat` iff `p.a ≤ quadBoundA f tLb tUb ε xHat`. -/
theorem eval_le_outside_iff_a_le_quadBoundA {f : ℝ → ℝ} {xLb xUb tLb tUb ε xHat : ℝ}
    {p : Parabola} (ht : tLb < tUb) (hpin : EndpointPinned f tLb tUb ε p)
    (hx : xHat ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) :
    p.eval xHat ≤ f xHat ↔ p.a ≤ quadBoundA f tLb tUb ε xHat := by
  have hq := pinFactor_pos_of_not_mem_Icc ht hx.2; rw [pinFactor_apply] at hq
  rw [← sub_nonpos, show p.eval xHat = (pinnedParabola f tLb tUb ε p.a).eval xHat from
    congrArg (·.eval xHat) (eq_pinnedParabola_of_endpointPinned ht.ne hpin),
    pinnedParabola_eval_sub_eq_mul_quadBoundA f ht.ne
      (fun h ↦ by simp [h] at hq) (fun h ↦ by simp [h] at hq) ε p.a]
  exact ⟨fun h ↦ by linarith [nonpos_of_mul_nonpos_left h hq],
    fun h ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le⟩

/-- Inside `(tLb, tUb)`, `p.eval xHat ≤ f xHat` iff `quadBoundA f tLb tUb ε xHat ≤ p.a`. -/
theorem eval_le_interior_iff_quadBoundA_le_a {f : ℝ → ℝ} {tLb tUb ε xHat : ℝ}
    {p : Parabola} (ht : tLb < tUb) (hpin : EndpointPinned f tLb tUb ε p)
    (hx : xHat ∈ Set.Ioo tLb tUb) :
    p.eval xHat ≤ f xHat ↔ quadBoundA f tLb tUb ε xHat ≤ p.a := by
  have hq := pinFactor_neg_of_mem_Ioo hx; rw [pinFactor_apply] at hq
  rw [← sub_nonpos, show p.eval xHat = (pinnedParabola f tLb tUb ε p.a).eval xHat from
    congrArg (·.eval xHat) (eq_pinnedParabola_of_endpointPinned ht.ne hpin),
    pinnedParabola_eval_sub_eq_mul_quadBoundA f ht.ne hx.1.ne' hx.2.ne ε p.a]
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonpos_left h hq],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) hq.le⟩

/-- Inside `(tLb, tUb)`, `f xHat - ε ≤ p.eval xHat` iff `p.a ≤ quadBoundB f tLb tUb xHat`. -/
theorem sub_eps_le_eval_interior_iff_a_le_quadBoundB {f : ℝ → ℝ} {tLb tUb ε xHat : ℝ}
    {p : Parabola} (ht : tLb < tUb) (hpin : EndpointPinned f tLb tUb ε p)
    (hx : xHat ∈ Set.Ioo tLb tUb) :
    f xHat - ε ≤ p.eval xHat ↔ p.a ≤ quadBoundB f tLb tUb xHat := by
  have hq := pinFactor_neg_of_mem_Ioo hx; rw [pinFactor_apply] at hq
  rw [← sub_nonneg, show p.eval xHat = (pinnedParabola f tLb tUb ε p.a).eval xHat from
    congrArg (·.eval xHat) (eq_pinnedParabola_of_endpointPinned ht.ne hpin),
    pinnedParabola_eval_sub_eps_eq_mul_quadBoundB f ht.ne hx.1.ne' hx.2.ne ε p.a]
  exact ⟨fun h ↦ by linarith [nonpos_of_mul_nonneg_left h hq],
    fun h ↦ mul_nonneg_of_nonpos_of_nonpos (by linarith) hq.le⟩

/-- Combined statement of the three pointwise equivalences bounding `p.a`. -/
theorem bounds_on_a {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ} {p : Parabola}
    (ht : tLb < tUb) (hpin : EndpointPinned f tLb tUb ε p) :
    (∀ xHat ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb,
      p.eval xHat ≤ f xHat ↔ p.a ≤ quadBoundA f tLb tUb ε xHat) ∧
    (∀ xHat ∈ Set.Ioo tLb tUb,
      p.eval xHat ≤ f xHat ↔ quadBoundA f tLb tUb ε xHat ≤ p.a) ∧
    (∀ xHat ∈ Set.Ioo tLb tUb,
      f xHat - ε ≤ p.eval xHat ↔ p.a ≤ quadBoundB f tLb tUb xHat) :=
  ⟨fun _ hx ↦ eval_le_outside_iff_a_le_quadBoundA ht hpin hx,
   fun _ hx ↦ eval_le_interior_iff_quadBoundA_le_a ht hpin hx,
   fun _ hx ↦ sub_eps_le_eval_interior_iff_a_le_quadBoundB ht hpin hx⟩

/-! ### Initial Upper Bounds on `a` and Endpoint Limits -/

/-- Partial-fraction identity rewriting endpoint-difference denominators at `tUb` to `tLb`. -/
theorem partial_fraction_endpoint {tLb tUb x : ℝ}
    (ht : tLb ≠ tUb) (hxL : x ≠ tLb) (hxU : x ≠ tUb) :
    1 / ((x - tLb) * (x - tUb)) - 1 / ((tUb - tLb) * (x - tUb)) =
      -(1 / ((tUb - tLb) * (x - tLb))) := by
  field_simp [sub_ne_zero.mpr ht.symm, sub_ne_zero.mpr hxL, sub_ne_zero.mpr hxU]; ring

/-- Equivalent right-endpoint representation of `quadBoundB f tLb tUb x`. -/
theorem quadBoundB_eq_right (f : ℝ → ℝ) {tLb tUb x : ℝ}
    (ht : tLb ≠ tUb) (hxL : x ≠ tLb) (hxU : x ≠ tUb) :
    quadBoundB f tLb tUb x =
      (f x - f tUb) / ((x - tLb) * (x - tUb)) - (f tUb - f tLb) / ((tUb - tLb) * (x - tLb)) := by
  rw [quadBoundB_def]
  field_simp [sub_ne_zero.mpr ht.symm, sub_ne_zero.mpr hxL, sub_ne_zero.mpr hxU]; ring

/-- Equivalent right-endpoint representation of `quadBoundA f tLb tUb ε x`. -/
theorem quadBoundA_eq_right (f : ℝ → ℝ) {tLb tUb x : ℝ}
    (ht : tLb ≠ tUb) (hxL : x ≠ tLb) (hxU : x ≠ tUb) (ε : ℝ) :
    quadBoundA f tLb tUb ε x =
      (f x - f tUb + ε) / ((x - tLb) * (x - tUb)) -
        (f tUb - f tLb) / ((tUb - tLb) * (x - tLb)) := by
  rw [quadBoundA_def]
  field_simp [sub_ne_zero.mpr ht.symm, sub_ne_zero.mpr hxL, sub_ne_zero.mpr hxU]; ring

/-- Right-hand endpoint limit of `quadBoundB` at `tLb`. -/
noncomputable def initialQuadUpperLeft (f : ℝ → ℝ) (f'Lb tLb tUb : ℝ) : ℝ :=
  (f tUb - f tLb + (tLb - tUb) * f'Lb) / (tUb - tLb) ^ 2
theorem initialQuadUpperLeft_def (f : ℝ → ℝ) (f'Lb tLb tUb : ℝ) :
    initialQuadUpperLeft f f'Lb tLb tUb =
      (f tUb - f tLb + (tLb - tUb) * f'Lb) / (tUb - tLb) ^ 2 := by rfl

/-- Left-hand endpoint limit of `quadBoundB` at `tUb`. -/
noncomputable def initialQuadUpperRight (f : ℝ → ℝ) (f'Ub tLb tUb : ℝ) : ℝ :=
  (f tLb - f tUb + (tUb - tLb) * f'Ub) / (tUb - tLb) ^ 2
theorem initialQuadUpperRight_def (f : ℝ → ℝ) (f'Ub tLb tUb : ℝ) :
    initialQuadUpperRight f f'Ub tLb tUb =
      (f tLb - f tUb + (tUb - tLb) * f'Ub) / (tUb - tLb) ^ 2 := by rfl

/-- Initial upper bound `ā₀` for `a`, defined as the minimum of the endpoint limits. -/
noncomputable def initialQuadUpper (f : ℝ → ℝ) (f'Lb f'Ub tLb tUb : ℝ) : ℝ :=
  min (initialQuadUpperLeft f f'Lb tLb tUb) (initialQuadUpperRight f f'Ub tLb tUb)
theorem initialQuadUpper_def (f : ℝ → ℝ) (f'Lb f'Ub tLb tUb : ℝ) :
    initialQuadUpper f f'Lb f'Ub tLb tUb =
      min (initialQuadUpperLeft f f'Lb tLb tUb) (initialQuadUpperRight f f'Ub tLb tUb) := by rfl

private lemma tendsto_slope_endpoint {f : ℝ → ℝ} {f'0 tLb tUb t0 t1 c d : ℝ}
    (h01 : t0 ≠ t1) (hd : d ≠ 0) (hf' : HasDerivWithinAt f f'0 (Set.Icc tLb tUb) t0)
    (hmem : ∀ x ∈ Set.Ioo tLb tUb, x ≠ t0) :
    Filter.Tendsto
      (fun x ↦ (f x - f t0) / (x - t0) * (x - t1)⁻¹ - c / (d * (x - t1)))
      (nhdsWithin t0 (Set.Ioo tLb tUb)) (nhds (f'0 * (t0 - t1)⁻¹ - c / (d * (t0 - t1)))) := by
  have hsub_t : Filter.Tendsto (fun x ↦ x - t1) (nhdsWithin t0 (Set.Ioo tLb tUb))
      (nhds (t0 - t1)) :=
    ((continuous_id.sub continuous_const).tendsto t0).mono_left nhdsWithin_le_nhds
  have hslope : Filter.Tendsto (fun x ↦ (f x - f t0) / (x - t0))
      (nhdsWithin t0 (Set.Ioo tLb tUb)) (nhds f'0) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hf').mono_left
      (nhdsWithin_mono t0 fun x hx ↦ ⟨Set.Ioo_subset_Icc_self hx, hmem x hx⟩)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by rw [slope_def_field])
  exact (hslope.mul (hsub_t.inv₀ (sub_ne_zero.mpr h01))).sub
    ((tendsto_const_nhds (x := c)).div ((tendsto_const_nhds (x := d)).mul hsub_t)
      (mul_ne_zero hd (sub_ne_zero.mpr h01)))

/-- As `x → tLb` within `(tLb, tUb)`, `quadBoundB` converges to `initialQuadUpperLeft`. -/
theorem tendsto_quadBoundB_nhdsWithin_Ioo_left {f : ℝ → ℝ} {f'Lb tLb tUb : ℝ}
    (ht : tLb < tUb) (hf' : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb) :
    Filter.Tendsto (quadBoundB f tLb tUb) (nhdsWithin tLb (Set.Ioo tLb tUb))
      (nhds (initialQuadUpperLeft f f'Lb tLb tUb)) := by
  have hsub : tUb - tLb ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hsub' : tLb - tUb ≠ 0 := sub_ne_zero.mpr ht.ne
  have hcomb := tendsto_slope_endpoint (c := f tUb - f tLb) ht.ne hsub hf' fun _ hx ↦ hx.1.ne'
  have heq : f'Lb * (tLb - tUb)⁻¹ - (f tUb - f tLb) / ((tUb - tLb) * (tLb - tUb)) =
      initialQuadUpperLeft f f'Lb tLb tUb := by
    rw [initialQuadUpperLeft_def]; field_simp [hsub, hsub']; ring
  rw [heq] at hcomb
  refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  rw [quadBoundB_def]; field_simp [hsub, sub_ne_zero.mpr hx.1.ne', sub_ne_zero.mpr hx.2.ne]

/-- As `x → tUb` within `(tLb, tUb)`, `quadBoundB` converges to `initialQuadUpperRight`. -/
theorem tendsto_quadBoundB_nhdsWithin_Ioo_right {f : ℝ → ℝ} {f'Ub tLb tUb : ℝ}
    (ht : tLb < tUb) (hf' : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    Filter.Tendsto (quadBoundB f tLb tUb) (nhdsWithin tUb (Set.Ioo tLb tUb))
      (nhds (initialQuadUpperRight f f'Ub tLb tUb)) := by
  have hsub : tUb - tLb ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hcomb := tendsto_slope_endpoint (c := f tUb - f tLb) ht.ne' hsub hf' fun _ hx ↦ hx.2.ne
  have heq : f'Ub * (tUb - tLb)⁻¹ - (f tUb - f tLb) / ((tUb - tLb) * (tUb - tLb)) =
      initialQuadUpperRight f f'Ub tLb tUb := by
    rw [initialQuadUpperRight_def]; field_simp [hsub]; ring
  rw [heq] at hcomb
  refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  rw [quadBoundB_eq_right f ht.ne hx.1.ne' hx.2.ne]
  field_simp [hsub, sub_ne_zero.mpr hx.1.ne', sub_ne_zero.mpr hx.2.ne]

private lemma nhdsWithin_Ioo_left_neBot {tLb tUb : ℝ} (ht : tLb < tUb) :
    (nhdsWithin tLb (Set.Ioo tLb tUb)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht.ne]; exact Set.left_mem_Icc.mpr ht.le)

private lemma nhdsWithin_Ioo_right_neBot {tLb tUb : ℝ} (ht : tLb < tUb) :
    (nhdsWithin tUb (Set.Ioo tLb tUb)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht.ne]; exact Set.right_mem_Icc.mpr ht.le)

/-- Any endpoint-pinned local parabolic solution `p` satisfies `p.a ≤ initialQuadUpper`. -/
theorem a_le_initialQuadUpper {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ} {p : Parabola}
    (ht : tLb < tUb) (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb)
    (hsol : IsLocalParaSolution f xLb xUb tLb tUb ε p) (hpin : EndpointPinned f tLb tUb ε p) :
    p.a ≤ initialQuadUpper f f'Lb f'Ub tLb tUb := by
  rw [initialQuadUpper_def]
  have hle_B : ∀ x ∈ Set.Ioo tLb tUb, p.a ≤ quadBoundB f tLb tUb x := fun x hx ↦
    (sub_eps_le_eval_interior_iff_a_le_quadBoundB ht hpin hx).mp
      (hsol.1 x (Set.Ioo_subset_Icc_self hx))
  have hL := nhdsWithin_Ioo_left_neBot ht; have hU := nhdsWithin_Ioo_right_neBot ht
  exact le_min (ge_of_tendsto (tendsto_quadBoundB_nhdsWithin_Ioo_left ht hf'Lb)
      (Filter.eventually_of_mem self_mem_nhdsWithin hle_B))
    (ge_of_tendsto (tendsto_quadBoundB_nhdsWithin_Ioo_right ht hf'Ub)
      (Filter.eventually_of_mem self_mem_nhdsWithin hle_B))

/-! ### Extended-Real Feasibility Bounds and Saddle Criterion -/

/-- Exact extended-real lower bound `a_ = sup_{x ∈ (tLb, tUb)} A(x)` for feasible `a`. -/
noncomputable def lowerQuadBoundEReal (f : ℝ → ℝ) (tLb tUb ε : ℝ) : EReal :=
  sSup ((fun x ↦ (quadBoundA f tLb tUb ε x : EReal)) '' Set.Ioo tLb tUb)
theorem lowerQuadBoundEReal_def (f : ℝ → ℝ) (tLb tUb ε : ℝ) :
    lowerQuadBoundEReal f tLb tUb ε =
      sSup ((fun x ↦ (quadBoundA f tLb tUb ε x : EReal)) '' Set.Ioo tLb tUb) := by rfl

/-- Exact extended-real upper bound `ā` for feasible `a`. -/
noncomputable def upperQuadBoundEReal (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) : EReal :=
  min (sInf ((fun x ↦ (quadBoundA f tLb tUb ε x : EReal)) '' (Set.Icc xLb xUb \ Set.Icc tLb tUb)))
    (sInf ((fun x ↦ (quadBoundB f tLb tUb x : EReal)) '' Set.Ioo tLb tUb))
theorem upperQuadBoundEReal_def (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) :
    upperQuadBoundEReal f xLb xUb tLb tUb ε =
      min (sInf ((fun x ↦ (quadBoundA f tLb tUb ε x : EReal)) ''
          (Set.Icc xLb xUb \ Set.Icc tLb tUb)))
        (sInf ((fun x ↦ (quadBoundB f tLb tUb x : EReal)) '' Set.Ioo tLb tUb)) := by rfl

/-- Every interior value `quadBoundA f tLb tUb ε x` is at most `lowerQuadBoundEReal`. -/
theorem le_lowerQuadBoundEReal_of_mem_Ioo {f : ℝ → ℝ} {tLb tUb ε x : ℝ}
    (hx : x ∈ Set.Ioo tLb tUb) :
    (quadBoundA f tLb tUb ε x : EReal) ≤ lowerQuadBoundEReal f tLb tUb ε := by
  rw [lowerQuadBoundEReal_def]; exact le_sSup ⟨x, hx, rfl⟩

/-- `upperQuadBoundEReal` is at most `quadBoundA f tLb tUb ε x` for every exterior point `x`. -/
theorem upperQuadBoundEReal_le_quadBoundA_of_outside {f : ℝ → ℝ} {xLb xUb tLb tUb ε x : ℝ}
    (hx : x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) :
    upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (quadBoundA f tLb tUb ε x : EReal) := by
  rw [upperQuadBoundEReal_def]; exact (min_le_left _ _).trans (sInf_le ⟨x, hx, rfl⟩)

/-- `upperQuadBoundEReal` is at most `quadBoundB f tLb tUb x` for every `x ∈ (tLb, tUb)`. -/
theorem upperQuadBoundEReal_le_quadBoundB_of_mem_Ioo {f : ℝ → ℝ} {xLb xUb tLb tUb ε x : ℝ}
    (hx : x ∈ Set.Ioo tLb tUb) :
    upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (quadBoundB f tLb tUb x : EReal) := by
  rw [upperQuadBoundEReal_def]; exact (min_le_right _ _).trans (sInf_le ⟨x, hx, rfl⟩)

/-- Characterization of endpoint-pinned local parabolic solutions via `EReal` bounds. -/
theorem isLocalParaSolution_and_endpointPinned_iff {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {p : Parabola} (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε) :
    IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p ↔
      p = pinnedParabola f tLb tUb ε p.a ∧
        lowerQuadBoundEReal f tLb tUb ε ≤ (p.a : EReal) ∧
        (p.a : EReal) ≤ upperQuadBoundEReal f xLb xUb tLb tUb ε := by
  constructor
  · rintro ⟨hsol, hpin⟩
    refine ⟨eq_pinnedParabola_of_endpointPinned ht.ne hpin, ?_, ?_⟩
    · rw [lowerQuadBoundEReal_def, sSup_le_iff]; rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr ((eval_le_interior_iff_quadBoundA_le_a ht hpin hx).mp
        (hsol.2 x (Set.Icc_subset_Icc hL hU (Set.Ioo_subset_Icc_self hx))))
    · rw [upperQuadBoundEReal_def, le_min_iff, le_sInf_iff, le_sInf_iff]
      exact ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr
          ((eval_le_outside_iff_a_le_quadBoundA ht hpin hx).mp (hsol.2 x hx.1)),
        fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr
          ((sub_eps_le_eval_interior_iff_a_le_quadBoundB ht hpin hx).mp
            (hsol.1 x (Set.Ioo_subset_Icc_self hx)))⟩
  · rintro ⟨hp, hlo, hhi⟩
    have hpin : EndpointPinned f tLb tUb ε p := hp ▸ endpointPinned_pinnedParabola f ht.ne ε p.a
    refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hpin⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hxL; · linarith [hpin.1]
      rcases eq_or_lt_of_le hx.2 with rfl | hxU; · linarith [hpin.2]
      exact (sub_eps_le_eval_interior_iff_a_le_quadBoundB ht hpin ⟨hxL, hxU⟩).mpr
        (EReal.coe_le_coe_iff.mp
          (hhi.trans (upperQuadBoundEReal_le_quadBoundB_of_mem_Ioo ⟨hxL, hxU⟩)))
    · by_cases hmem : x ∈ Set.Icc tLb tUb
      · rcases eq_or_lt_of_le hmem.1 with rfl | hxL; · linarith [hpin.1, hε]
        rcases eq_or_lt_of_le hmem.2 with rfl | hxU; · linarith [hpin.2, hε]
        exact (eval_le_interior_iff_quadBoundA_le_a ht hpin ⟨hxL, hxU⟩).mpr
          (EReal.coe_le_coe_iff.mp ((le_lowerQuadBoundEReal_of_mem_Ioo ⟨hxL, hxU⟩).trans hlo))
      · exact (eval_le_outside_iff_a_le_quadBoundA ht hpin ⟨hx, hmem⟩).mpr
          (EReal.coe_le_coe_iff.mp
            (hhi.trans (upperQuadBoundEReal_le_quadBoundA_of_outside ⟨hx, hmem⟩)))

private lemma continuousOn_quadBoundA_of_disjoint {f : ℝ → ℝ} {tLb tUb ε : ℝ} {s : Set ℝ}
    (ht : tLb ≠ tUb) (hf : ContinuousOn f s) (hsL : tLb ∉ s) (hsU : tUb ∉ s) :
    ContinuousOn (quadBoundA f tLb tUb ε) s := by
  have hsub : tUb - tLb ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [funext (quadBoundA_def f tLb tUb ε)]; intro x hx
  have hxL : x - tLb ≠ 0 := sub_ne_zero.mpr fun h ↦ hsL (h ▸ hx)
  have hxU : x - tUb ≠ 0 := sub_ne_zero.mpr fun h ↦ hsU (h ▸ hx)
  exact ((((hf x hx).sub continuousWithinAt_const).add continuousWithinAt_const).div
      ((continuousWithinAt_id.sub continuousWithinAt_const).mul
        (continuousWithinAt_id.sub continuousWithinAt_const)) (mul_ne_zero hxL hxU)).sub
    (continuousWithinAt_const.div
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
      (mul_ne_zero hsub hxU))

private lemma isCompact_away_endpoints (xLb xUb tLb tUb δ : ℝ) :
    IsCompact {x ∈ Set.Icc xLb xUb | δ ≤ dist x tLb ∧ δ ≤ dist x tUb} :=
  isCompact_Icc.inter_right
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))

private lemma exists_nhds_sign_bound {f : ℝ → ℝ} {xLb xUb t0 t1 u d ε : ℝ}
    (hf0 : ContinuousWithinAt f (Set.Icc xLb xUb) t0) (hε : 0 < ε) (hd : d ≠ 0) (ht : t0 ≠ t1) :
    ∃ δ > 0, ∃ c : ℝ, ∀ x ∈ Set.Icc xLb xUb, dist x t0 < δ →
      0 ≤ f x - f t0 + ε ∧ c - 1 < -(u / (d * (x - t1))) ∧ -(u / (d * (x - t1))) < c + 1 := by
  set g : ℝ → ℝ := fun x ↦ -(u / (d * (x - t1)))
  have hg : ContinuousAt g t0 := (continuousAt_const.div
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    (mul_ne_zero hd (sub_ne_zero.mpr ht))).neg
  have hnum : ContinuousWithinAt (fun x ↦ f x - f t0 + ε) (Set.Icc xLb xUb) t0 :=
    (hf0.fun_sub continuousWithinAt_const).fun_add continuousWithinAt_const
  obtain ⟨δ, hδ, H⟩ := Metric.mem_nhdsWithin_iff.mp <| Filter.inter_mem
    (hnum (Ici_mem_nhds (by linarith : (0 : ℝ) < f t0 - f t0 + ε)))
    (nhdsWithin_le_nhds (hg (Ioo_mem_nhds (a := g t0 - 1) (b := g t0 + 1)
      (by linarith) (by linarith))))
  exact ⟨δ, hδ, g t0, fun x hx hdist ↦
    let ⟨h1, h2, h3⟩ := H ⟨hdist, hx⟩; ⟨h1, h2, h3⟩⟩

private lemma quadBoundA_near_bounds {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) :
    ∃ (M m : ℝ), (∀ x ∈ Set.Ioo tLb tUb, quadBoundA f tLb tUb ε x ≤ M) ∧
      (∀ x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb, m ≤ quadBoundA f tLb tUb ε x) := by
  have hsub : tUb - tLb ≠ 0 := sub_ne_zero.mpr ht.ne'
  obtain ⟨δL, hδL_pos, cL, hδL⟩ := exists_nhds_sign_bound (u := f tUb - f tLb)
    (hf tLb ⟨hL, ht.le.trans hU⟩) hε hsub ht.ne
  obtain ⟨δU, hδU_pos, cU, hδU⟩ := exists_nhds_sign_bound (u := f tUb - f tLb)
    (hf tUb ⟨hL.trans ht.le, hU⟩) hε hsub ht.ne'
  set δ := min δL δU; have hδ : 0 < δ := lt_min hδL_pos hδU_pos
  set K := {x ∈ Set.Icc xLb xUb | δ ≤ dist x tLb ∧ δ ≤ dist x tUb}
  have hKimg := (isCompact_away_endpoints xLb xUb tLb tUb δ).image_of_continuousOn
    (continuousOn_quadBoundA_of_disjoint (s := K) (ε := ε) ht.ne (hf.mono fun _ hx ↦ hx.1)
      (fun h ↦ by simpa using hδ.trans_le h.2.1) (fun h ↦ by simpa using hδ.trans_le h.2.2))
  obtain ⟨MK, hMK⟩ := hKimg.bddAbove; obtain ⟨mK, hmK⟩ := hKimg.bddBelow
  refine ⟨max MK (max (cL + 1) (cU + 1)), min mK (min (cL - 1) (cU - 1)),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxIcc : x ∈ Set.Icc xLb xUb := Set.Icc_subset_Icc hL hU (Set.Ioo_subset_Icc_self hx)
    have hq : (x - tLb) * (x - tUb) < 0 := by
      simpa only [pinFactor_apply] using pinFactor_neg_of_mem_Ioo hx
    by_cases hdL : dist x tLb < δ
    · obtain ⟨hnum, _, hg⟩ := hδL x hxIcc (lt_of_lt_of_le hdL (min_le_left _ _))
      have ht1 := div_nonpos_of_nonneg_of_nonpos hnum hq.le
      rw [quadBoundA_def]; exact (by linarith : _ ≤ cL + 1).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases hdU : dist x tUb < δ
      · obtain ⟨hnum, _, hg⟩ := hδU x hxIcc (lt_of_lt_of_le hdU (min_le_right _ _))
        have ht1 := div_nonpos_of_nonneg_of_nonpos hnum hq.le
        rw [quadBoundA_eq_right f ht.ne hx.1.ne' hx.2.ne ε]
        exact (by linarith : _ ≤ cU + 1).trans ((le_max_right _ _).trans (le_max_right _ _))
      · push Not at hdL hdU; exact (hMK ⟨x, ⟨hxIcc, hdL, hdU⟩, rfl⟩).trans (le_max_left _ _)
  · have hq : 0 < (x - tLb) * (x - tUb) := by
      simpa only [pinFactor_apply] using pinFactor_pos_of_not_mem_Icc ht hx.2
    have hxL : x ≠ tLb := by rintro rfl; exact hx.2 (Set.left_mem_Icc.mpr ht.le)
    have hxU : x ≠ tUb := by rintro rfl; exact hx.2 (Set.right_mem_Icc.mpr ht.le)
    by_cases hdL : dist x tLb < δ
    · obtain ⟨hnum, hg, _⟩ := hδL x hx.1 (lt_of_lt_of_le hdL (min_le_left _ _))
      have ht1 := div_nonneg hnum hq.le
      rw [quadBoundA_def]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
    · by_cases hdU : dist x tUb < δ
      · obtain ⟨hnum, hg, _⟩ := hδU x hx.1 (lt_of_lt_of_le hdU (min_le_right _ _))
        have ht1 := div_nonneg hnum hq.le
        rw [quadBoundA_eq_right f ht.ne hxL hxU ε]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
      · push Not at hdL hdU; exact (min_le_left _ _).trans (hmK ⟨x, ⟨hx.1, hdL, hdU⟩, rfl⟩)

/-- For continuous `f` on `[xLb, xUb]` and `ε > 0`, `lowerQuadBoundEReal` is strictly `< ⊤`. -/
theorem lowerQuadBoundEReal_lt_top {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) : lowerQuadBoundEReal f tLb tUb ε < ⊤ := by
  obtain ⟨M, _, hM, _⟩ := quadBoundA_near_bounds hL ht hU hε hf
  rw [lowerQuadBoundEReal_def]
  exact lt_of_le_of_lt (sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hM x hx))
    (EReal.coe_lt_top M)

/-- When `tLb < tUb`, `(tLb, tUb)` is nonempty so `⊥ < lowerQuadBoundEReal`. -/
theorem bot_lt_lowerQuadBoundEReal (f : ℝ → ℝ) {tLb tUb : ℝ} (ht : tLb < tUb) (ε : ℝ) :
    ⊥ < lowerQuadBoundEReal f tLb tUb ε :=
  lt_of_lt_of_le (EReal.bot_lt_coe _)
    (le_lowerQuadBoundEReal_of_mem_Ioo (x := (tLb + tUb) / 2) ⟨by linarith, by linarith⟩)

/-- For continuous `f` on `[xLb, xUb]` and `ε > 0`, the exterior `sInf` of `quadBoundA` is `> ⊥`. -/
theorem bot_lt_sInf_quadBoundA_outside {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) :
    ⊥ < sInf ((fun x ↦ (quadBoundA f tLb tUb ε x : EReal)) ''
      (Set.Icc xLb xUb \ Set.Icc tLb tUb)) := by
  obtain ⟨_, m, _, hm⟩ := quadBoundA_near_bounds hL ht hU hε hf
  exact lt_of_lt_of_le (EReal.bot_lt_coe m)
    (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hm x hx))

/-- If `f` is continuous on `[tLb, tUb]` with one-sided derivatives at `tLb` and `tUb`, then
`quadBoundB f tLb tUb` is bounded below on `(tLb, tUb)`. -/
theorem bddBelow_quadBoundB_Ioo {f : ℝ → ℝ} {f'Lb f'Ub tLb tUb : ℝ} (ht : tLb < tUb)
    (hf : ContinuousOn f (Set.Icc tLb tUb)) (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    BddBelow (quadBoundB f tLb tUb '' Set.Ioo tLb tUb) := by
  obtain ⟨δL, hδL_pos, hδL⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (tendsto_quadBoundB_nhdsWithin_Ioo_left ht hf'Lb)
      (Ioi_mem_nhds (a := initialQuadUpperLeft f f'Lb tLb tUb - 1) (by linarith))
  obtain ⟨δU, hδU_pos, hδU⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (tendsto_quadBoundB_nhdsWithin_Ioo_right ht hf'Ub)
      (Ioi_mem_nhds (a := initialQuadUpperRight f f'Ub tLb tUb - 1) (by linarith))
  set δ := min δL δU; have hδ : 0 < δ := lt_min hδL_pos hδU_pos
  set K := {x ∈ Set.Icc tLb tUb | δ ≤ dist x tLb ∧ δ ≤ dist x tUb}
  have hcontB : ContinuousOn (quadBoundB f tLb tUb) K :=
    (continuousOn_quadBoundA_of_disjoint (s := K) (ε := 0) ht.ne (hf.mono fun _ hx ↦ hx.1)
      (fun h ↦ by simpa using hδ.trans_le h.2.1) (fun h ↦ by simpa using hδ.trans_le h.2.2)).congr
      fun x _ ↦ by rw [quadBoundB_def, quadBoundA_def, add_zero]
  obtain ⟨mMid, hmMid⟩ :=
    ((isCompact_away_endpoints tLb tUb tLb tUb δ).image_of_continuousOn hcontB).bddBelow
  refine ⟨min mMid (min (initialQuadUpperLeft f f'Lb tLb tUb - 1)
    (initialQuadUpperRight f f'Ub tLb tUb - 1)), fun y ⟨x, hx, hy⟩ ↦ hy ▸ ?_⟩
  by_cases hdL : dist x tLb < δ
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      (le_of_lt (hδL ⟨lt_of_lt_of_le hdL (min_le_left _ _), hx⟩))
  · by_cases hdU : dist x tUb < δ
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (le_of_lt (hδU ⟨lt_of_lt_of_le hdU (min_le_right _ _), hx⟩))
    · push Not at hdL hdU
      exact (min_le_left _ _).trans (hmMid ⟨x, ⟨Set.Ioo_subset_Icc_self hx, hdL, hdU⟩, rfl⟩)

/-- Under continuity on `[xLb, xUb]` and endpoint derivatives on `[tLb, tUb]`,
`⊥ < upperQuadBoundEReal`. -/
theorem bot_lt_upperQuadBoundEReal {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    ⊥ < upperQuadBoundEReal f xLb xUb tLb tUb ε := by
  rw [upperQuadBoundEReal_def, lt_min_iff]
  refine ⟨bot_lt_sInf_quadBoundA_outside hL ht hU hε hf, ?_⟩
  obtain ⟨m, hm⟩ := bddBelow_quadBoundB_Ioo ht (hf.mono (Set.Icc_subset_Icc hL hU)) hf'Lb hf'Ub
  exact lt_of_lt_of_le (EReal.bot_lt_coe m)
    (le_sInf fun _ ⟨x, hx, hy⟩ ↦ hy ▸ EReal.coe_le_coe_iff.mpr (hm ⟨x, hx, rfl⟩))

/-- `upperQuadBoundEReal` is at most `initialQuadUpper f f'Lb f'Ub tLb tUb`. -/
theorem upperQuadBoundEReal_le_initialQuadUpper {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (ht : tLb < tUb) (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (initialQuadUpper f f'Lb f'Ub tLb tUb : EReal) := by
  rw [upperQuadBoundEReal_def, initialQuadUpper_def]; refine (min_le_right _ _).trans ?_
  set s := sInf ((fun x ↦ (quadBoundB f tLb tUb x : EReal)) '' Set.Ioo tLb tUb)
  have hbound : ∀ {L : ℝ} {F : Filter ℝ} [F.NeBot],
      Filter.Tendsto (quadBoundB f tLb tUb) F (nhds L) →
      (∀ᶠ x in F, x ∈ Set.Ioo tLb tUb) → s ≤ (L : EReal) := fun hlim hev ↦ by
    cases hs : s using EReal.rec with
    | bot => exact bot_le
    | top =>
      have htop : s ≤ (quadBoundB f tLb tUb ((tLb + tUb) / 2) : EReal) :=
        sInf_le ⟨(tLb + tUb) / 2, ⟨by linarith, by linarith⟩, rfl⟩
      rw [hs] at htop; exact absurd htop (not_le_of_gt (EReal.coe_lt_top _))
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr <| ge_of_tendsto hlim (hev.mono fun x hx ↦ ?_)
      have hrx : s ≤ (quadBoundB f tLb tUb x : EReal) := sInf_le ⟨x, hx, rfl⟩
      rw [hs] at hrx; exact EReal.coe_le_coe_iff.mp hrx
  have h1 := nhdsWithin_Ioo_left_neBot ht; have h2 := nhdsWithin_Ioo_right_neBot ht
  have hL := hbound (tendsto_quadBoundB_nhdsWithin_Ioo_left ht hf'Lb) self_mem_nhdsWithin
  have hU := hbound (tendsto_quadBoundB_nhdsWithin_Ioo_right ht hf'Ub) self_mem_nhdsWithin
  rcases le_total (initialQuadUpperLeft f f'Lb tLb tUb) (initialQuadUpperRight f f'Ub tLb tUb) with
    h | h <;> simp [h, hL, hU]

/-- Saddle feasibility criterion: for continuous `f` on `[xLb, xUb]`, `xLb ≤ tLb < tUb ≤ xUb`,
and `ε > 0`, an endpoint-pinned local parabolic solution exists iff `a_ ≤ ā`. -/
theorem exists_localParaSolution_endpointPinned_iff {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) :
    (∃ p : Parabola, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) ↔
      lowerQuadBoundEReal f tLb tUb ε ≤ upperQuadBoundEReal f xLb xUb tLb tUb ε := by
  refine ⟨fun ⟨p, hsol, hpin⟩ ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨_, hlo, hhi⟩ := (isLocalParaSolution_and_endpointPinned_iff hL ht hU hε).mp ⟨hsol, hpin⟩
    exact hlo.trans hhi
  · have ha_eq := EReal.coe_toReal (lowerQuadBoundEReal_lt_top hL ht hU hε hf).ne
      (bot_lt_lowerQuadBoundEReal f ht ε).ne'
    exact ⟨pinnedParabola f tLb tUb ε (lowerQuadBoundEReal f tLb tUb ε).toReal,
      (isLocalParaSolution_and_endpointPinned_iff hL ht hU hε).mpr
        ⟨rfl, by simp [ha_eq], by simp [ha_eq, hle]⟩⟩

end Papers.arxiv_2603_16505

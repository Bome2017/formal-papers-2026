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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_16505.ParabolaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Inner-Loop Subroutine and Quadratic-Coefficient Convergence

Formalization of the iterative inner-loop subroutine and its correctness proof for computing
endpoint-pinned global one-sided parabolic underestimators in Adrian Göß, *Clash of MINLP
Relaxations: Piecewise Linear vs. Global Parabolic* (`arXiv:2603.16505v1`), verified under
standard Lean axioms.

## Source correspondence

- **Inner-loop violation maxima**: `violOutsideEReal`, `violInsideUnderEReal`,
  `violInsideEpsEReal`, `maxViolationEReal`, `maxViolationEReal_le_zero_iff`,
  `exists_isMaxOn_outside_of_pos`, `exists_isMaxOn_inside_under_of_pos`,
  `exists_isMaxOn_inside_eps_of_pos`.
- **Inner-loop subroutine**:
  `InnerLoopState`, `innerLoopInit`, `IsInnerLoopStep`, `IsInnerLoopTrace`, `innerLoopStep`,
  `innerLoopIter`, `InnerLoopOutcome`, `innerLoopRun`.
- **Parametric monotonicity, descent & correctness**: `IsInnerLoopTrace.parabola_eval_anti_outside`,
  `IsInnerLoopTrace.parabola_eval_mono_interior`, `step_aUb_lt_sub_div_qMax_of_outside_viol`,
  `step_aUb_lt_add_div_qMin_of_inside_eps_viol`, `IsInnerLoopTrace.feasible_correctness`,
  `IsInnerLoopTrace.infeasible_terminates`, `innerLoopIter_feasible_correctness`,
  `innerLoopIter_infeasible_terminates`, `correctness_inner_loop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_16505

/-! ### Inner-Loop Subproblem Violation Maxima -/

/-- Extended-real supremum of `p(x) - f(x)` over `[xLb, xUb] \ [tLb, tUb]`. -/
noncomputable def violOutsideEReal (f : ℝ → ℝ) (xLb xUb tLb tUb : ℝ) (p : Parabola) : EReal :=
  sSup ((fun x ↦ ((p.eval x - f x : ℝ) : EReal)) '' (Set.Icc xLb xUb \ Set.Icc tLb tUb))
theorem violOutsideEReal_def (f : ℝ → ℝ) (xLb xUb tLb tUb : ℝ) (p : Parabola) :
    violOutsideEReal f xLb xUb tLb tUb p =
      sSup ((fun x ↦ ((p.eval x - f x : ℝ) : EReal)) '' (Set.Icc xLb xUb \ Set.Icc tLb tUb)) := by
  rfl

/-- Extended-real supremum of `p(x) - f(x)` over the interior `(tLb, tUb)`. -/
noncomputable def violInsideUnderEReal (f : ℝ → ℝ) (tLb tUb : ℝ) (p : Parabola) : EReal :=
  sSup ((fun x ↦ ((p.eval x - f x : ℝ) : EReal)) '' Set.Ioo tLb tUb)
theorem violInsideUnderEReal_def (f : ℝ → ℝ) (tLb tUb : ℝ) (p : Parabola) :
    violInsideUnderEReal f tLb tUb p =
      sSup ((fun x ↦ ((p.eval x - f x : ℝ) : EReal)) '' Set.Ioo tLb tUb) := by rfl

/-- Extended-real supremum of the interior approximation violation `f(x) - p(x) - ε` on
`(tLb, tUb)`. -/
noncomputable def violInsideEpsEReal (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) : EReal :=
  sSup ((fun x ↦ ((f x - p.eval x - ε : ℝ) : EReal)) '' Set.Ioo tLb tUb)
theorem violInsideEpsEReal_def (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) :
    violInsideEpsEReal f tLb tUb ε p =
      sSup ((fun x ↦ ((f x - p.eval x - ε : ℝ) : EReal)) '' Set.Ioo tLb tUb) := by rfl

/-- Combined maximum violation `max(v₁, max(v₂, v₃))` tested by the inner loop. -/
noncomputable def maxViolationEReal (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (p : Parabola) : EReal :=
  max (violOutsideEReal f xLb xUb tLb tUb p)
    (max (violInsideUnderEReal f tLb tUb p) (violInsideEpsEReal f tLb tUb ε p))
theorem maxViolationEReal_def (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (p : Parabola) :
    maxViolationEReal f xLb xUb tLb tUb ε p = max (violOutsideEReal f xLb xUb tLb tUb p)
      (max (violInsideUnderEReal f tLb tUb p) (violInsideEpsEReal f tLb tUb ε p)) := by rfl

private lemma sSup_image_coe_le_zero_iff {S : Set ℝ} {g : ℝ → ℝ} :
    sSup ((fun x ↦ ((g x : ℝ) : EReal)) '' S) ≤ 0 ↔ ∀ x ∈ S, g x ≤ 0 := by
  rw [sSup_le_iff]
  refine ⟨fun h x hx ↦ ?_, fun h _ ⟨x, hx, hEq⟩ ↦ hEq ▸ EReal.coe_nonpos.mpr (h x hx)⟩
  exact EReal.coe_le_coe_iff.mp (by simpa using h _ ⟨x, hx, rfl⟩)

/-- The exterior violation supremum is nonpositive iff `p(x) ≤ f(x)` outside `[tLb, tUb]`. -/
theorem violOutsideEReal_le_zero_iff (f : ℝ → ℝ) (xLb xUb tLb tUb : ℝ) (p : Parabola) :
    violOutsideEReal f xLb xUb tLb tUb p ≤ 0 ↔
      ∀ x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb, p.eval x ≤ f x := by
  rw [violOutsideEReal_def, sSup_image_coe_le_zero_iff]; simp_rw [sub_nonpos]

/-- `violInsideUnderEReal` is nonpositive iff `p(x) ≤ f(x)` on `(tLb, tUb)`. -/
theorem violInsideUnderEReal_le_zero_iff (f : ℝ → ℝ) (tLb tUb : ℝ) (p : Parabola) :
    violInsideUnderEReal f tLb tUb p ≤ 0 ↔ ∀ x ∈ Set.Ioo tLb tUb, p.eval x ≤ f x := by
  rw [violInsideUnderEReal_def, sSup_image_coe_le_zero_iff]; simp_rw [sub_nonpos]

/-- The interior approximation violation supremum is nonpositive iff `f(x) - ε ≤ p(x)` on
`(tLb, tUb)`. -/
theorem violInsideEpsEReal_le_zero_iff (f : ℝ → ℝ) (tLb tUb ε : ℝ) (p : Parabola) :
    violInsideEpsEReal f tLb tUb ε p ≤ 0 ↔ ∀ x ∈ Set.Ioo tLb tUb, f x - ε ≤ p.eval x := by
  rw [violInsideEpsEReal_def, sSup_image_coe_le_zero_iff]
  exact ⟨fun h x hx ↦ by linarith [h x hx], fun h x hx ↦ by linarith [h x hx]⟩

/-- For an endpoint-pinned parabola `p` on `[tLb, tUb] ⊆ [xLb, xUb]` with `ε > 0`, the combined
violation `maxViolationEReal` is nonpositive if and only if `p` solves the local subproblem. -/
theorem maxViolationEReal_le_zero_iff {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ} {p : Parabola}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hpin : EndpointPinned f tLb tUb ε p) :
    maxViolationEReal f xLb xUb tLb tUb ε p ≤ 0 ↔ IsLocalParaSolution f xLb xUb tLb tUb ε p := by
  rw [endpointPinned_iff] at hpin
  rw [maxViolationEReal_def, max_le_iff, max_le_iff, violOutsideEReal_le_zero_iff,
    violInsideUnderEReal_le_zero_iff, violInsideEpsEReal_le_zero_iff, isLocalParaSolution_iff]
  refine ⟨fun ⟨hout, hinU, hinE⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hloc, hglob⟩ ↦
    ⟨fun x hx ↦ hglob x hx.1,
      fun x hx ↦ hglob x (Set.Icc_subset_Icc hL hU (Set.Ioo_subset_Icc_self hx)),
      fun x hx ↦ hloc x (Set.Ioo_subset_Icc_self hx)⟩⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hxL; · linarith [hpin.1]
    rcases eq_or_lt_of_le hx.2 with rfl | hxU; · linarith [hpin.2]
    exact hinE x ⟨hxL, hxU⟩
  · by_cases hmem : x ∈ Set.Icc tLb tUb
    · rcases eq_or_lt_of_le hmem.1 with rfl | hxL; · linarith [hpin.1, hε]
      rcases eq_or_lt_of_le hmem.2 with rfl | hxU; · linarith [hpin.2, hε]
      exact hinU x ⟨hxL, hxU⟩
    · exact hout x ⟨hx, hmem⟩

private lemma exists_isMaxOn_of_compact_superset {S K : Set ℝ} {g : ℝ → ℝ} (hSK : S ⊆ K)
    (hK : IsCompact K) (hg : ContinuousOn g K) (hBoundary : ∀ x ∈ K, 0 < g x → x ∈ S)
    (hpos : (0 : EReal) < sSup ((fun x ↦ ((g x : ℝ) : EReal)) '' S)) :
    ∃ xm ∈ S, IsMaxOn g S xm ∧ 0 < g xm ∧
      ((g xm : ℝ) : EReal) = sSup ((fun x ↦ ((g x : ℝ) : EReal)) '' S) := by
  rw [lt_sSup_iff] at hpos; obtain ⟨_, ⟨x0, hx0S, rfl⟩, hx0pos⟩ := hpos
  obtain ⟨xm, hxmK, hmaxK⟩ := hK.exists_isMaxOn ⟨x0, hSK hx0S⟩ hg
  have hxmPos : 0 < g xm := (EReal.coe_pos.mp hx0pos).trans_le (hmaxK (hSK hx0S))
  have hxmS : xm ∈ S := hBoundary xm hxmK hxmPos
  have hmaxS : IsMaxOn g S xm := hmaxK.of_subset hSK
  refine ⟨xm, hxmS, hmaxS, hxmPos, le_antisymm (le_sSup ⟨xm, hxmS, rfl⟩) ?_⟩
  rw [sSup_le_iff]; rintro _ ⟨x, hxS, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hmaxS hxS)

/-- When `violOutsideEReal > 0`, `p(x) - f(x)` attains its positive maximum outside `[tLb, tUb]`. -/
theorem exists_isMaxOn_outside_of_pos {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ} {p : Parabola}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (hpin : EndpointPinned f tLb tUb ε p)
    (hpos : (0 : EReal) < violOutsideEReal f xLb xUb tLb tUb p) :
    ∃ x1 ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb,
      IsMaxOn (fun x ↦ p.eval x - f x) (Set.Icc xLb xUb \ Set.Icc tLb tUb) x1 ∧
        0 < p.eval x1 - f x1 ∧
        ((p.eval x1 - f x1 : ℝ) : EReal) = violOutsideEReal f xLb xUb tLb tUb p := by
  rw [endpointPinned_iff] at hpin; rw [violOutsideEReal_def] at hpos ⊢
  have hSK : Set.Icc xLb xUb \ Set.Icc tLb tUb ⊆ Set.Icc xLb tLb ∪ Set.Icc tUb xUb :=
    fun x ⟨hxIcc, hxNot⟩ ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxNot
      exact hxNot.elim (fun h ↦ Or.inl ⟨hxIcc.1, h.le⟩) (fun h ↦ Or.inr ⟨h.le, hxIcc.2⟩)
  have hKIcc : Set.Icc xLb tLb ∪ Set.Icc tUb xUb ⊆ Set.Icc xLb xUb :=
    Set.union_subset (Set.Icc_subset_Icc_right (ht.le.trans hU))
      (Set.Icc_subset_Icc_left (hL.trans ht.le))
  refine exists_isMaxOn_of_compact_superset hSK (isCompact_Icc.union isCompact_Icc)
    ((p.continuous_eval.continuousOn.sub hf).mono hKIcc) (fun x hxK hxPos ↦ ⟨hKIcc hxK, ?_⟩) hpos
  exact fun hxt ↦ hxK.elim
    (fun h1 ↦ by obtain rfl := le_antisymm h1.2 hxt.1; linarith [hpin.1, hε])
    (fun h2 ↦ by obtain rfl := le_antisymm hxt.2 h2.1; linarith [hpin.2, hε])

/-- When `violInsideUnderEReal > 0`, `p(x) - f(x)` attains its positive maximum on `(tLb, tUb)`. -/
theorem exists_isMaxOn_inside_under_of_pos {f : ℝ → ℝ} {tLb tUb ε : ℝ} {p : Parabola}
    (ht : tLb < tUb) (hε : 0 < ε) (hf : ContinuousOn f (Set.Icc tLb tUb))
    (hpin : EndpointPinned f tLb tUb ε p)
    (hpos : (0 : EReal) < violInsideUnderEReal f tLb tUb p) :
    ∃ x2 ∈ Set.Ioo tLb tUb, IsMaxOn (fun x ↦ p.eval x - f x) (Set.Ioo tLb tUb) x2 ∧
      0 < p.eval x2 - f x2 ∧
      ((p.eval x2 - f x2 : ℝ) : EReal) = violInsideUnderEReal f tLb tUb p := by
  rw [endpointPinned_iff] at hpin; rw [violInsideUnderEReal_def] at hpos ⊢
  refine exists_isMaxOn_of_compact_superset Set.Ioo_subset_Icc_self isCompact_Icc
    (p.continuous_eval.continuousOn.sub hf) (fun x hx hxPos ↦ ?_) hpos
  exact ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith [hpin.1, hε]),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith [hpin.2, hε])⟩

/-- When `violInsideEpsEReal > 0`, `f(x) - p(x) - ε` attains its positive maximum on
`(tLb, tUb)`. -/
theorem exists_isMaxOn_inside_eps_of_pos {f : ℝ → ℝ} {tLb tUb ε : ℝ} {p : Parabola}
    (ht : tLb < tUb) (hf : ContinuousOn f (Set.Icc tLb tUb))
    (hpin : EndpointPinned f tLb tUb ε p)
    (hpos : (0 : EReal) < violInsideEpsEReal f tLb tUb ε p) :
    ∃ x3 ∈ Set.Ioo tLb tUb, IsMaxOn (fun x ↦ f x - p.eval x - ε) (Set.Ioo tLb tUb) x3 ∧
      0 < f x3 - p.eval x3 - ε ∧
      ((f x3 - p.eval x3 - ε : ℝ) : EReal) = violInsideEpsEReal f tLb tUb ε p := by
  rw [endpointPinned_iff] at hpin; rw [violInsideEpsEReal_def] at hpos ⊢
  refine exists_isMaxOn_of_compact_superset Set.Ioo_subset_Icc_self isCompact_Icc
    ((hf.sub p.continuous_eval.continuousOn).sub continuousOn_const) (fun x hx hxPos ↦ ?_) hpos
  exact ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith [hpin.1]),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith [hpin.2])⟩

/-! ### Inner-Loop State, Step Relation, and Canonical Iterator -/

/-- State `(aLb, aUb)` of the inner-loop quadratic-coefficient solver. -/
@[ext] structure InnerLoopState where
  /-- Current extended-real lower bound on the quadratic coefficient `a` (`⊥` represents `-∞`). -/
  aLb : EReal
  /-- Current real upper bound on the quadratic coefficient `a`, used as the iterate `a_l`. -/
  aUb : ℝ

/-- The endpoint-pinned candidate parabola associated with inner-loop state `s`. -/
noncomputable def InnerLoopState.parabola (s : InnerLoopState) (f : ℝ → ℝ) (tLb tUb ε : ℝ) :
    Parabola := pinnedParabola f tLb tUb ε s.aUb
theorem InnerLoopState.parabola_def (s : InnerLoopState) (f : ℝ → ℝ) (tLb tUb ε : ℝ) :
    s.parabola f tLb tUb ε = pinnedParabola f tLb tUb ε s.aUb := by rfl
@[simp, grind =] theorem InnerLoopState.parabola_a (s : InnerLoopState) (f : ℝ → ℝ)
    (tLb tUb ε : ℝ) : (s.parabola f tLb tUb ε).a = s.aUb := by rw [parabola_def, pinnedParabola_a]

/-- For `tLb ≠ tUb`, the parabola at state `s` is pinned to `f - ε` at `tLb` and `tUb`. -/
theorem InnerLoopState.endpointPinned_parabola (s : InnerLoopState) (f : ℝ → ℝ) {tLb tUb : ℝ}
    (hne : tLb ≠ tUb) (ε : ℝ) : EndpointPinned f tLb tUb ε (s.parabola f tLb tUb ε) :=
  endpointPinned_pinnedParabola f hne ε s.aUb

/-- Initial inner-loop state `(⊥, initialQuadUpper f f'Lb f'Ub tLb tUb)`. -/
noncomputable def innerLoopInit (f : ℝ → ℝ) (f'Lb f'Ub tLb tUb : ℝ) : InnerLoopState :=
  ⟨⊥, initialQuadUpper f f'Lb f'Ub tLb tUb⟩
theorem innerLoopInit_def (f : ℝ → ℝ) (f'Lb f'Ub tLb tUb : ℝ) :
    innerLoopInit f f'Lb f'Ub tLb tUb = ⟨⊥, initialQuadUpper f f'Lb f'Ub tLb tUb⟩ := by rfl
@[simp, grind =] theorem innerLoopInit_aLb (f : ℝ → ℝ) (f'Lb f'Ub tLb tUb : ℝ) :
    (innerLoopInit f f'Lb f'Ub tLb tUb).aLb = ⊥ := by rfl
@[simp, grind =] theorem innerLoopInit_aUb (f : ℝ → ℝ) (f'Lb f'Ub tLb tUb : ℝ) :
    (innerLoopInit f f'Lb f'Ub tLb tUb).aUb = initialQuadUpper f f'Lb f'Ub tLb tUb := by rfl

/-- When `violOutsideEReal ≤ 0`, `min s.aUb (quadBoundA f tLb tUb ε x) = s.aUb` outside
`[tLb, tUb]`. -/
theorem min_aUb_quadBoundA_eq_of_violOutside_le_zero {f : ℝ → ℝ} {xLb xUb tLb tUb ε x : ℝ}
    {s : InnerLoopState} (ht : tLb < tUb)
    (hno : violOutsideEReal f xLb xUb tLb tUb (s.parabola f tLb tUb ε) ≤ 0)
    (hx : x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) :
    min s.aUb (quadBoundA f tLb tUb ε x) = s.aUb := by
  have hle := (violOutsideEReal_le_zero_iff f xLb xUb tLb tUb (s.parabola f tLb tUb ε)).mp hno x hx
  have ha := (eval_le_outside_iff_a_le_quadBoundA ht
    (s.endpointPinned_parabola f ht.ne ε) hx).mp hle
  rw [s.parabola_a] at ha; exact min_eq_left ha

/-- When `violInsideEpsEReal ≤ 0`, `min s.aUb (quadBoundB f tLb tUb x) = s.aUb` on `(tLb, tUb)`. -/
theorem min_aUb_quadBoundB_eq_of_violInsideEps_le_zero {f : ℝ → ℝ} {tLb tUb ε x : ℝ}
    {s : InnerLoopState} (ht : tLb < tUb)
    (hno : violInsideEpsEReal f tLb tUb ε (s.parabola f tLb tUb ε) ≤ 0)
    (hx : x ∈ Set.Ioo tLb tUb) : min s.aUb (quadBoundB f tLb tUb x) = s.aUb := by
  have hle := (violInsideEpsEReal_le_zero_iff f tLb tUb ε (s.parabola f tLb tUb ε)).mp hno x hx
  have ha := (sub_eps_le_eval_interior_iff_a_le_quadBoundB ht
    (s.endpointPinned_parabola f ht.ne ε) hx).mp hle
  rw [s.parabola_a] at ha; exact min_eq_left ha

/-- Relational single-step transition of the inner loop from an active, violated state `s` to `s'`,
allowing any valid argmax points `x¹`, `x²`, `x³` when ties occur. -/
def IsInnerLoopStep (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (s s' : InnerLoopState) : Prop :=
  let p := s.parabola f tLb tUb ε
  s.aLb ≤ (s.aUb : EReal) ∧ (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε p ∧
    (∃ u1 u3 : ℝ,
      ((0 : EReal) < violOutsideEReal f xLb xUb tLb tUb p →
        ∃ x1 ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb,
        IsMaxOn (fun x ↦ p.eval x - f x) (Set.Icc xLb xUb \ Set.Icc tLb tUb) x1 ∧
        u1 = quadBoundA f tLb tUb ε x1) ∧
      (violOutsideEReal f xLb xUb tLb tUb p ≤ 0 → u1 = s.aUb) ∧
      ((0 : EReal) < violInsideEpsEReal f tLb tUb ε p → ∃ x3 ∈ Set.Ioo tLb tUb,
        IsMaxOn (fun x ↦ f x - p.eval x - ε) (Set.Ioo tLb tUb) x3 ∧ u3 = quadBoundB f tLb tUb x3) ∧
      (violInsideEpsEReal f tLb tUb ε p ≤ 0 → u3 = s.aUb) ∧ s'.aUb = min s.aUb (min u1 u3)) ∧
    (((0 : EReal) < violInsideUnderEReal f tLb tUb p → ∃ x2 ∈ Set.Ioo tLb tUb,
        IsMaxOn (fun x ↦ p.eval x - f x) (Set.Ioo tLb tUb) x2 ∧
        s'.aLb = max s.aLb (quadBoundA f tLb tUb ε x2 : EReal)) ∧
      (violInsideUnderEReal f tLb tUb p ≤ 0 → s'.aLb = s.aLb ∨ ∃ x2 ∈ Set.Ioo tLb tUb,
        IsMaxOn (fun x ↦ p.eval x - f x) (Set.Ioo tLb tUb) x2 ∧
        s'.aLb = max s.aLb (quadBoundA f tLb tUb ε x2 : EReal)))

/-- Relational specification of a full inner-loop trace `s : ℕ → InnerLoopState`. -/
def IsInnerLoopTrace (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (s : ℕ → InnerLoopState) : Prop :=
  ∀ l : ℕ,
    ((s l).aLb ≤ ((s l).aUb : EReal) ∧
        (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) →
      IsInnerLoopStep f xLb xUb tLb tUb ε (s l) (s (l + 1))) ∧
    (¬ ((s l).aLb ≤ ((s l).aUb : EReal) ∧
        (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) →
      s (l + 1) = s l)

private noncomputable def chooseMaxVal {α : Type*} (v : EReal) (S : Set ℝ) (g : ℝ → ℝ)
    (evalAt : ℝ → α) (dflt : α) : α := by
  classical
  exact if h : (0 : EReal) < v ∧ ∃ x ∈ S, IsMaxOn g S x then evalAt h.2.choose else dflt

private lemma chooseMaxVal_spec {α : Type*} {v : EReal} {S : Set ℝ} {g : ℝ → ℝ}
    {evalAt : ℝ → α} {dflt : α} (hex : (0 : EReal) < v → ∃ x ∈ S, IsMaxOn g S x) :
    ((0 : EReal) < v → ∃ x ∈ S, IsMaxOn g S x ∧ chooseMaxVal v S g evalAt dflt = evalAt x) ∧
      (v ≤ 0 → chooseMaxVal v S g evalAt dflt = dflt) := by
  classical unfold chooseMaxVal; refine ⟨fun hpos ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨x, hx, hm⟩ := hex hpos; split_ifs with h
    · exact ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2, rfl⟩
    · exact absurd ⟨hpos, x, hx, hm⟩ h
  · split_ifs with h
    · exact absurd h.1 (not_lt_of_ge hle)
    · rfl

/-- Canonical single-step operator of the inner loop, stationary once halted. -/
noncomputable def innerLoopStep (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ) (s : InnerLoopState) :
    InnerLoopState := by
  classical
  let p := s.parabola f tLb tUb ε
  exact if s.aLb ≤ (s.aUb : EReal) ∧ (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε p then
    ⟨chooseMaxVal (violInsideUnderEReal f tLb tUb p) (Set.Ioo tLb tUb) (fun x ↦ p.eval x - f x)
        (fun x2 ↦ max s.aLb (quadBoundA f tLb tUb ε x2 : EReal)) s.aLb,
      min s.aUb (min
        (chooseMaxVal (violOutsideEReal f xLb xUb tLb tUb p) (Set.Icc xLb xUb \ Set.Icc tLb tUb)
          (fun x ↦ p.eval x - f x) (quadBoundA f tLb tUb ε) s.aUb)
        (chooseMaxVal (violInsideEpsEReal f tLb tUb ε p) (Set.Ioo tLb tUb)
          (fun x ↦ f x - p.eval x - ε) (quadBoundB f tLb tUb) s.aUb))⟩
  else s

/-- Once halted, `innerLoopStep` leaves the state unchanged. -/
theorem innerLoopStep_eq_self_of_not_active (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ)
    (s : InnerLoopState) (hnot : ¬ (s.aLb ≤ (s.aUb : EReal) ∧
      (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε (s.parabola f tLb tUb ε))) :
    innerLoopStep f xLb xUb tLb tUb ε s = s := by
  classical unfold innerLoopStep; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- On any active state `s`, `innerLoopStep` satisfies `IsInnerLoopStep`. -/
theorem isInnerLoopStep_innerLoopStep {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ} {s : InnerLoopState}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (ha : s.aLb ≤ (s.aUb : EReal))
    (hv : (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε (s.parabola f tLb tUb ε)) :
    IsInnerLoopStep f xLb xUb tLb tUb ε s (innerLoopStep f xLb xUb tLb tUb ε s) := by
  classical
  set p := s.parabola f tLb tUb ε; have hpin := s.endpointPinned_parabola f ht.ne ε
  have hfLoc := hf.mono (Set.Icc_subset_Icc hL hU)
  have h1 := chooseMaxVal_spec (evalAt := quadBoundA f tLb tUb ε) (dflt := s.aUb) fun hpos ↦
    let ⟨x1, hx1, hm1, _, _⟩ := exists_isMaxOn_outside_of_pos hL ht hU hε hf hpin hpos
    ⟨x1, hx1, hm1⟩
  have h3 := chooseMaxVal_spec (evalAt := quadBoundB f tLb tUb) (dflt := s.aUb) fun hpos ↦
    let ⟨x3, hx3, hm3, _, _⟩ := exists_isMaxOn_inside_eps_of_pos ht hfLoc hpin hpos
    ⟨x3, hx3, hm3⟩
  have h2 := chooseMaxVal_spec
    (evalAt := fun x2 ↦ max s.aLb (quadBoundA f tLb tUb ε x2 : EReal)) (dflt := s.aLb) fun hpos ↦
    let ⟨x2, hx2, hm2, _, _⟩ := exists_isMaxOn_inside_under_of_pos ht hε hfLoc hpin hpos
    ⟨x2, hx2, hm2⟩
  have hstep : innerLoopStep f xLb xUb tLb tUb ε s =
      ⟨chooseMaxVal (violInsideUnderEReal f tLb tUb p) (Set.Ioo tLb tUb) (fun x ↦ p.eval x - f x)
          (fun x2 ↦ max s.aLb (quadBoundA f tLb tUb ε x2 : EReal)) s.aLb,
        min s.aUb (min
          (chooseMaxVal (violOutsideEReal f xLb xUb tLb tUb p) (Set.Icc xLb xUb \ Set.Icc tLb tUb)
            (fun x ↦ p.eval x - f x) (quadBoundA f tLb tUb ε) s.aUb)
          (chooseMaxVal (violInsideEpsEReal f tLb tUb ε p) (Set.Ioo tLb tUb)
            (fun x ↦ f x - p.eval x - ε) (quadBoundB f tLb tUb) s.aUb))⟩ := by
    unfold innerLoopStep; exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ha, hv⟩ hnot
  rw [hstep]; exact ⟨ha, hv, ⟨_, _, h1.1, h1.2, h3.1, h3.2, rfl⟩, h2.1, fun hle ↦ Or.inl (h2.2 hle)⟩

/-- Canonical iteration sequence of the inner loop starting at `innerLoopInit`. -/
noncomputable def innerLoopIter (f : ℝ → ℝ) (f'Lb f'Ub xLb xUb tLb tUb ε : ℝ) : ℕ → InnerLoopState
  | 0 => innerLoopInit f f'Lb f'Ub tLb tUb
  | l + 1 => innerLoopStep f xLb xUb tLb tUb ε (innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε l)
@[simp, grind =] theorem innerLoopIter_zero (f : ℝ → ℝ) (f'Lb f'Ub xLb xUb tLb tUb ε : ℝ) :
    innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε 0 = innerLoopInit f f'Lb f'Ub tLb tUb := by rfl
@[simp, grind =] theorem innerLoopIter_succ (f : ℝ → ℝ) (f'Lb f'Ub xLb xUb tLb tUb ε : ℝ)
    (l : ℕ) : innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε (l + 1) =
      innerLoopStep f xLb xUb tLb tUb ε (innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε l) := by rfl

/-- The canonical sequence `innerLoopIter` forms a valid inner-loop trace `IsInnerLoopTrace`. -/
theorem isInnerLoopTrace_innerLoopIter {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) :
    IsInnerLoopTrace f xLb xUb tLb tUb ε (innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε) :=
  fun _ ↦ ⟨fun ⟨ha, hv⟩ ↦ isInnerLoopStep_innerLoopStep hL ht hU hε hf ha hv,
    fun hnot ↦ innerLoopStep_eq_self_of_not_active f xLb xUb tLb tUb ε _ hnot⟩

/-! ### Invariants, Parametric Monotonicity, and Descent Lemmas -/

/-- Each inner-loop step is non-decreasing in the lower bound `aLb`. -/
theorem IsInnerLoopStep.aLb_le {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ} {s s' : InnerLoopState}
    (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s') : s.aLb ≤ s'.aLb := by
  have ⟨_, _, _, hpos, hle⟩ := hstep
  by_cases hv : (0 : EReal) < violInsideUnderEReal f tLb tUb (s.parabola f tLb tUb ε)
  · obtain ⟨_, _, _, hEq⟩ := hpos hv; rw [hEq]; exact le_max_left _ _
  · exact (hle (le_of_not_gt hv)).elim (fun hEq ↦ hEq ▸ le_rfl) fun ⟨_, _, _, hEq⟩ ↦
      hEq ▸ le_max_left _ _

/-- Each inner-loop step is non-increasing in the upper bound `aUb`. -/
theorem IsInnerLoopStep.aUb_le {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ} {s s' : InnerLoopState}
    (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s') : s'.aUb ≤ s.aUb := by
  have ⟨_, _, ⟨_, _, _, _, _, _, hEq⟩, _⟩ := hstep; rw [hEq]; exact min_le_left _ _

/-- Each inner-loop step preserves `aLb ≤ lowerQuadBoundEReal`. -/
theorem IsInnerLoopStep.aLb_le_lowerQuadBoundEReal {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {s s' : InnerLoopState} (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s')
    (hlo : s.aLb ≤ lowerQuadBoundEReal f tLb tUb ε) : s'.aLb ≤ lowerQuadBoundEReal f tLb tUb ε := by
  have ⟨_, _, _, hpos, hle⟩ := hstep
  by_cases hv : (0 : EReal) < violInsideUnderEReal f tLb tUb (s.parabola f tLb tUb ε)
  · obtain ⟨x2, hx2, _, hEq⟩ := hpos hv
    rw [hEq]; exact max_le hlo (le_lowerQuadBoundEReal_of_mem_Ioo hx2)
  · exact (hle (le_of_not_gt hv)).elim (fun hEq ↦ hEq ▸ hlo) fun ⟨x2, hx2, _, hEq⟩ ↦
      hEq ▸ max_le hlo (le_lowerQuadBoundEReal_of_mem_Ioo hx2)

/-- Each inner-loop step preserves `upperQuadBoundEReal ≤ aUb`. -/
theorem IsInnerLoopStep.upperQuadBoundEReal_le_aUb {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {s s' : InnerLoopState} (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s')
    (hhi : upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (s.aUb : EReal)) :
    upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (s'.aUb : EReal) := by
  have ⟨_, _, ⟨u1, u3, hu1pos, hu1le, hu3pos, hu3le, hEq⟩, _⟩ := hstep
  have hu1 : upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (u1 : EReal) := by
    by_cases hv1 : (0 : EReal) < violOutsideEReal f xLb xUb tLb tUb (s.parabola f tLb tUb ε)
    · obtain ⟨x1, hx1, _, rfl⟩ := hu1pos hv1; exact upperQuadBoundEReal_le_quadBoundA_of_outside hx1
    · rw [hu1le (le_of_not_gt hv1)]; exact hhi
  have hu3 : upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ (u3 : EReal) := by
    by_cases hv3 : (0 : EReal) < violInsideEpsEReal f tLb tUb ε (s.parabola f tLb tUb ε)
    · obtain ⟨x3, hx3, _, rfl⟩ := hu3pos hv3; exact upperQuadBoundEReal_le_quadBoundB_of_mem_Ioo hx3
    · rw [hu3le (le_of_not_gt hv3)]; exact hhi
  rw [hEq]; rcases min_cases s.aUb (min u1 u3) with ⟨hM, _⟩ | ⟨hM, _⟩; · rw [hM]; exact hhi
  rw [hM]; rcases min_cases u1 u3 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> assumption

/-- If `violInsideUnderEReal > 0` at `s`, one inner-loop step yields `s'.aUb < s'.aLb`. -/
theorem IsInnerLoopStep.aUb_lt_aLb_of_pos_violInsideUnder {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {s s' : InnerLoopState} (ht : tLb < tUb) (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s')
    (hv2 : (0 : EReal) < violInsideUnderEReal f tLb tUb (s.parabola f tLb tUb ε)) :
    (s'.aUb : EReal) < s'.aLb := by
  have ⟨_, _, _, hpos, _⟩ := hstep; obtain ⟨x2, hx2, hmax2, hEq⟩ := hpos hv2
  rw [violInsideUnderEReal_def, lt_sSup_iff] at hv2; obtain ⟨_, ⟨x0, hx0, rfl⟩, hx0pos⟩ := hv2
  have hx2pos : 0 < (s.parabola f tLb tUb ε).eval x2 - f x2 :=
    (EReal.coe_pos.mp hx0pos).trans_le (hmax2 hx0)
  have hltA : s.aUb < quadBoundA f tLb tUb ε x2 := lt_of_not_ge fun hge ↦ by
    rw [← s.parabola_a f tLb tUb ε] at hge
    linarith [(eval_le_interior_iff_quadBoundA_le_a ht
      (s.endpointPinned_parabola f ht.ne ε) hx2).mpr hge]
  exact (EReal.coe_le_coe_iff.mpr hstep.aUb_le).trans_lt
    ((EReal.coe_lt_coe_iff.mpr hltA).trans_le (hEq ▸ le_max_right _ _))

/-- Along any inner-loop trace, the lower bounds `(s l).aLb` are monotone non-decreasing. -/
theorem IsInnerLoopTrace.monotone_aLb {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {s : ℕ → InnerLoopState} (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s) :
    Monotone (fun l ↦ (s l).aLb) :=
  monotone_nat_of_le_succ fun l ↦ by
    by_cases h : (s l).aLb ≤ ((s l).aUb : EReal) ∧
        (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)
    · exact ((htrace l).1 h).aLb_le
    · rw [(htrace l).2 h]

/-- Along any inner-loop trace, the upper bounds `(s l).aUb` are antitone non-increasing. -/
theorem IsInnerLoopTrace.antitone_aUb {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {s : ℕ → InnerLoopState} (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s) :
    Antitone (fun l ↦ (s l).aUb) :=
  antitone_nat_of_succ_le fun l ↦ by
    by_cases h : (s l).aLb ≤ ((s l).aUb : EReal) ∧
        (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)
    · exact ((htrace l).1 h).aUb_le
    · rw [(htrace l).2 h]

/-- Parametric monotonicity outside `[tLb, tUb]`: `p(x; a_l)` is antitone in `l`. -/
theorem IsInnerLoopTrace.parabola_eval_anti_outside {f : ℝ → ℝ} {xLb xUb tLb tUb ε x : ℝ}
    {s : ℕ → InnerLoopState} (ht : tLb < tUb) (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hx : x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    ((s l₂).parabola f tLb tUb ε).eval x ≤ ((s l₁).parabola f tLb tUb ε).eval x :=
  pinnedParabola_eval_mono_outside f ht hx (htrace.antitone_aUb hl)

/-- Parametric monotonicity inside `(tLb, tUb)`: `p(x; a_l)` is monotone non-decreasing in `l`. -/
theorem IsInnerLoopTrace.parabola_eval_mono_interior {f : ℝ → ℝ} {xLb xUb tLb tUb ε x : ℝ}
    {s : ℕ → InnerLoopState} (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hx : x ∈ Set.Ioo tLb tUb) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    ((s l₁).parabola f tLb tUb ε).eval x ≤ ((s l₂).parabola f tLb tUb ε).eval x :=
  pinnedParabola_eval_anti_interior f hx (htrace.antitone_aUb hl)

/-- Bound invariant along any inner-loop trace initialized at `innerLoopInit`. -/
theorem IsInnerLoopTrace.bounds_invariant {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    {s : ℕ → InnerLoopState} (ht : tLb < tUb)
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb)
    (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hinit : s 0 = innerLoopInit f f'Lb f'Ub tLb tUb) (l : ℕ) :
    (s l).aLb ≤ lowerQuadBoundEReal f tLb tUb ε ∧
      upperQuadBoundEReal f xLb xUb tLb tUb ε ≤ ((s l).aUb : EReal) := by
  induction l with
  | zero =>
    rw [hinit, innerLoopInit_aLb, innerLoopInit_aUb]
    exact ⟨bot_le, upperQuadBoundEReal_le_initialQuadUpper ht hf'Lb hf'Ub⟩
  | succ l ih =>
    by_cases hact : (s l).aLb ≤ ((s l).aUb : EReal) ∧
        (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)
    · exact ⟨((htrace l).1 hact).aLb_le_lowerQuadBoundEReal ih.1,
        ((htrace l).1 hact).upperQuadBoundEReal_le_aUb ih.2⟩
    · rw [(htrace l).2 hact]; exact ih

private lemma eval_pinned_le_on_Icc_of_lowerBound {f : ℝ → ℝ} {tLb tUb ε a : ℝ}
    (ht : tLb < tUb) (hε : 0 < ε) (hlo : lowerQuadBoundEReal f tLb tUb ε ≤ (a : EReal)) :
    ∀ x ∈ Set.Icc tLb tUb, (pinnedParabola f tLb tUb ε a).eval x ≤ f x := fun x hx ↦ by
  have hpin := endpointPinned_pinnedParabola f ht.ne ε a
  have hpinIff := (endpointPinned_iff f tLb tUb ε _).mp hpin
  rcases eq_or_lt_of_le hx.1 with rfl | hxL; · linarith [hpinIff.1, hε]
  rcases eq_or_lt_of_le hx.2 with rfl | hxU; · linarith [hpinIff.2, hε]
  refine (eval_le_interior_iff_quadBoundA_le_a ht hpin ⟨hxL, hxU⟩).mpr ?_
  rw [pinnedParabola_a]
  exact EReal.coe_le_coe_iff.mp ((le_lowerQuadBoundEReal_of_mem_Ioo ⟨hxL, hxU⟩).trans hlo)

/-- When a solution exists, every iterate satisfies `aLb ≤ aUb` and underestimates `f` locally. -/
theorem IsInnerLoopTrace.feasible_loop_invariant {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    {s : ℕ → InnerLoopState} (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb)
    (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hinit : s 0 = innerLoopInit f f'Lb f'Ub tLb tUb)
    (hfeas : ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p)
    (l : ℕ) : (s l).aLb ≤ ((s l).aUb : EReal) ∧
      ∀ x ∈ Set.Icc tLb tUb, ((s l).parabola f tLb tUb ε).eval x ≤ f x := by
  have hsaddle := (exists_localParaSolution_endpointPinned_iff hL ht hU hε hf).mp hfeas
  obtain ⟨hlo, hhi⟩ := htrace.bounds_invariant ht hf'Lb hf'Ub hinit l
  exact ⟨hlo.trans (hsaddle.trans hhi),
    eval_pinned_le_on_Icc_of_lowerBound ht hε (hsaddle.trans hhi)⟩

/-- Strict descent `s'.aUb < s.aUb - ν / q_max` when an exterior point violates by more than `ν`. -/
theorem step_aUb_lt_sub_div_qMax_of_outside_viol {f : ℝ → ℝ} {xLb xUb tLb tUb ε xTilde ν : ℝ}
    {s s' : InnerLoopState} (ht : tLb < tUb) (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s')
    (hxTilde : xTilde ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) (hν : 0 < ν)
    (hviol : ν < (s.parabola f tLb tUb ε).eval xTilde - f xTilde) :
    s'.aUb < s.aUb - ν / max (pinFactor tLb tUb xLb) (pinFactor tLb tUb xUb) := by
  have hv1 : (0 : EReal) < violOutsideEReal f xLb xUb tLb tUb (s.parabola f tLb tUb ε) := by
    rw [violOutsideEReal_def]
    exact lt_of_lt_of_le (EReal.coe_pos.mpr (hν.trans hviol)) (le_sSup ⟨xTilde, hxTilde, rfl⟩)
  have ⟨_, _, ⟨u1, u3, hu1pos, _, _, _, hEq⟩, _⟩ := hstep
  obtain ⟨x1, hx1, hmax1, rfl⟩ := hu1pos hv1
  have hs'leA : (s'.parabola f tLb tUb ε).a ≤ quadBoundA f tLb tUb ε x1 := by
    rw [s'.parabola_a, hEq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs'eval := (eval_le_outside_iff_a_le_quadBoundA ht
    (s'.endpointPinned_parabola f ht.ne ε) hx1).mpr hs'leA
  have hx1viol : ν < (s.parabola f tLb tUb ε).eval x1 - f x1 := hviol.trans_le (hmax1 hxTilde)
  have hdiff : ν < (s.aUb - s'.aUb) * pinFactor tLb tUb x1 := by
    have hsub := pinnedParabola_eval_sub f tLb tUb ε s.aUb s'.aUb x1
    rw [← s.parabola_def, ← s'.parabola_def, ← pinFactor_apply] at hsub; linarith
  have hda := pos_of_mul_pos_left (hν.trans hdiff) (pinFactor_pos_of_not_mem_Icc ht hx1.2).le
  have hmul : ν < (s.aUb - s'.aUb) * max (pinFactor tLb tUb xLb) (pinFactor tLb tUb xUb) :=
    hdiff.trans_le (mul_le_mul_of_nonneg_left (pinFactor_le_max_endpoints hx1.1) hda.le)
  linarith [(div_lt_iff₀ (max_pinFactor_endpoints_pos ht ⟨xTilde, hxTilde⟩)).mpr hmul]

/-- Strict descent `s'.aUb < s.aUb + ν / q_min` (`q_min = -(tUb - tLb)^2 / 4`) when an interior
point violates `ε`-approximation by more than `ν > 0`. -/
theorem step_aUb_lt_add_div_qMin_of_inside_eps_viol {f : ℝ → ℝ} {xLb xUb tLb tUb ε xTilde ν : ℝ}
    {s s' : InnerLoopState} (ht : tLb < tUb) (hstep : IsInnerLoopStep f xLb xUb tLb tUb ε s s')
    (hxTilde : xTilde ∈ Set.Ioo tLb tUb) (hν : 0 < ν)
    (hviol : (s.parabola f tLb tUb ε).eval xTilde - f xTilde + ε < -ν) :
    s'.aUb < s.aUb + ν / (-(tUb - tLb) ^ 2 / 4) := by
  have hv3 : (0 : EReal) < violInsideEpsEReal f tLb tUb ε (s.parabola f tLb tUb ε) := by
    rw [violInsideEpsEReal_def]
    exact lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith)) (le_sSup ⟨xTilde, hxTilde, rfl⟩)
  have ⟨_, _, ⟨u1, u3, _, _, hu3pos, _, hEq⟩, _⟩ := hstep
  obtain ⟨x3, hx3, hmax3, rfl⟩ := hu3pos hv3
  have hs'leB : (s'.parabola f tLb tUb ε).a ≤ quadBoundB f tLb tUb x3 := by
    rw [s'.parabola_a, hEq]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hs'eval := (sub_eps_le_eval_interior_iff_a_le_quadBoundB ht
    (s'.endpointPinned_parabola f ht.ne ε) hx3).mpr hs'leB
  have hx3viol : ν < f x3 - (s.parabola f tLb tUb ε).eval x3 - ε :=
    (by linarith : ν < f xTilde - (s.parabola f tLb tUb ε).eval xTilde - ε).trans_le (hmax3 hxTilde)
  have hdiff : ν < (s'.aUb - s.aUb) * pinFactor tLb tUb x3 := by
    have hsub := pinnedParabola_eval_sub f tLb tUb ε s'.aUb s.aUb x3
    rw [← s'.parabola_def, ← s.parabola_def, ← pinFactor_apply] at hsub; linarith
  have hda : 0 < s.aUb - s'.aUb := by
    linarith [neg_of_mul_pos_left (hν.trans hdiff) (pinFactor_neg_of_mem_Ioo hx3).le]
  set qMin := -(tUb - tLb) ^ 2 / 4
  have hqge : qMin ≤ pinFactor tLb tUb x3 := neg_sq_div_four_le_pinFactor tLb tUb x3
  have hqMinNeg : qMin < 0 := by
    have hsq : 0 < (tUb - tLb) ^ 2 := sq_pos_of_pos (by linarith)
    change -(tUb - tLb) ^ 2 / 4 < 0; linarith
  have hmul : ν < (s.aUb - s'.aUb) * (-qMin) := by
    have h1 : (s'.aUb - s.aUb) * pinFactor tLb tUb x3 =
        (s.aUb - s'.aUb) * (-pinFactor tLb tUb x3) := by ring
    rw [h1] at hdiff; exact hdiff.trans_le (mul_le_mul_of_nonneg_left (by linarith) hda.le)
  have hdiv : ν / (-qMin) < s.aUb - s'.aUb := (div_lt_iff₀ (by linarith)).mpr hmul
  rw [div_neg] at hdiv; linarith

private lemma not_bddBelow_of_step_sub_pos {aSeq : ℕ → ℝ} {δ m : ℝ} (hδ : 0 < δ)
    (hstep : ∀ l : ℕ, aSeq (l + 1) < aSeq l - δ) (hm : ∀ l : ℕ, m ≤ aSeq l) : False := by
  have hind : ∀ l : ℕ, aSeq l ≤ aSeq 0 - (l : ℝ) * δ := fun l ↦ by
    induction l with | zero => simp | succ l ih => push_cast; linarith [hstep l]
  obtain ⟨L, hL⟩ := exists_nat_gt ((aSeq 0 - m) / δ)
  linarith [hind L, hm L, (div_lt_iff₀ hδ).mp hL]

/-- Exterior convergence bound: for an infinite active inner-loop sequence with `(s l).aUb` bounded
below, the limit parabola underestimates `f` outside `[tLb, tUb]`. -/
theorem limit_eval_le_outside_of_bddBelow {f : ℝ → ℝ} {xLb xUb tLb tUb ε m : ℝ}
    {s : ℕ → InnerLoopState} (ht : tLb < tUb)
    (hsteps : ∀ l : ℕ, IsInnerLoopStep f xLb xUb tLb tUb ε (s l) (s (l + 1)))
    (hm : ∀ l : ℕ, m ≤ (s l).aUb) : ∀ x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb,
      (pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb)).eval x ≤ f x := by
  intro xTilde hxTilde; by_contra hnot; push Not at hnot
  set aLim := ⨅ l : ℕ, (s l).aUb
  set ν := ((pinnedParabola f tLb tUb ε aLim).eval xTilde - f xTilde) / 2
  have hν : 0 < ν := by change 0 < (_ - _) / 2; linarith
  have hbdd : BddBelow (Set.range fun l : ℕ ↦ (s l).aUb) := ⟨m, fun _ ⟨l, hl⟩ ↦ hl ▸ hm l⟩
  refine not_bddBelow_of_step_sub_pos
    (div_pos hν (max_pinFactor_endpoints_pos ht ⟨xTilde, hxTilde⟩)) (fun l ↦ ?_) hm
  have heval := pinnedParabola_eval_mono_outside f (ε := ε) ht hxTilde (ciInf_le hbdd l)
  rw [← (s l).parabola_def] at heval
  exact step_aUb_lt_sub_div_qMax_of_outside_viol ht (hsteps l) hxTilde hν
    (by change (_ - _) / 2 < _; linarith)

/-- Interior convergence bound: for an infinite active inner-loop sequence with `(s l).aUb` bounded
below, the limit parabola `ε`-approximates `f` on `[tLb, tUb]`. -/
theorem sub_eps_le_limit_eval_on_local_of_bddBelow {f : ℝ → ℝ} {xLb xUb tLb tUb ε m : ℝ}
    {s : ℕ → InnerLoopState} (ht : tLb < tUb)
    (hsteps : ∀ l : ℕ, IsInnerLoopStep f xLb xUb tLb tUb ε (s l) (s (l + 1)))
    (hm : ∀ l : ℕ, m ≤ (s l).aUb) : ∀ x ∈ Set.Icc tLb tUb,
      f x - ε ≤ (pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb)).eval x := by
  set aLim := ⨅ l : ℕ, (s l).aUb
  have hpin := (endpointPinned_iff f tLb tUb ε _).mp (endpointPinned_pinnedParabola f ht.ne ε aLim)
  intro xTilde hxTilde
  rcases eq_or_lt_of_le hxTilde.1 with rfl | hxL; · linarith [hpin.1]
  rcases eq_or_lt_of_le hxTilde.2 with rfl | hxU; · linarith [hpin.2]
  by_contra hnot; push Not at hnot
  set ν := (f xTilde - ε - (pinnedParabola f tLb tUb ε aLim).eval xTilde) / 2
  have hν : 0 < ν := by change 0 < (_ - _) / 2; linarith
  have hbdd : BddBelow (Set.range fun l : ℕ ↦ (s l).aUb) := ⟨m, fun _ ⟨l, hl⟩ ↦ hl ▸ hm l⟩
  set qMin := -(tUb - tLb) ^ 2 / 4
  have hqMinNeg : qMin < 0 := by
    have hsq : 0 < (tUb - tLb) ^ 2 := sq_pos_of_pos (by linarith)
    change -(tUb - tLb) ^ 2 / 4 < 0; linarith
  refine not_bddBelow_of_step_sub_pos (neg_pos.mpr (div_neg_of_pos_of_neg hν hqMinNeg))
    (fun l ↦ ?_) hm
  have heval := pinnedParabola_eval_anti_interior f (ε := ε) ⟨hxL, hxU⟩ (ciInf_le hbdd l)
  rw [← (s l).parabola_def] at heval
  have hlt := step_aUb_lt_add_div_qMin_of_inside_eps_viol ht (hsteps l) ⟨hxL, hxU⟩ hν
    (by change _ < -((_ - _) / 2); linarith)
  change (s (l + 1)).aUb < (s l).aUb + ν / qMin at hlt; linarith

/-- Coefficient and pointwise convergence of candidate parabolas when `(s l).aUb` is bounded
below. -/
theorem tendsto_parabola_of_bddBelow (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ)
    {s : ℕ → InnerLoopState} {m : ℝ} (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hm : ∀ l : ℕ, m ≤ (s l).aUb) :
    let pLim := pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb)
    Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).a) Filter.atTop (nhds pLim.a) ∧
      Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).b) Filter.atTop (nhds pLim.b) ∧
      Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).c) Filter.atTop (nhds pLim.c) ∧
      ∀ x : ℝ, Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).eval x) Filter.atTop
        (nhds (pLim.eval x)) := by
  have ha : Filter.Tendsto (fun l ↦ (s l).aUb) Filter.atTop (nhds (⨅ l : ℕ, (s l).aUb)) :=
    tendsto_atTop_ciInf htrace.antitone_aUb ⟨m, fun _ ⟨l, hl⟩ ↦ hl ▸ hm l⟩
  simp only [InnerLoopState.parabola_def, pinnedParabola_a, pinnedParabola_b, pinnedParabola_c]
  exact ⟨ha, tendsto_const_nhds.sub (ha.mul_const _),
    tendsto_const_nhds.add (tendsto_const_nhds.mul ((ha.mul_const _).sub tendsto_const_nhds)),
    fun x ↦ tendsto_pinnedParabola_eval f tLb tUb ε x ha⟩

private lemma limit_solution_of_steps_bddBelow {f : ℝ → ℝ} {xLb xUb tLb tUb ε m : ℝ}
    {s : ℕ → InnerLoopState} (ht : tLb < tUb) (hε : 0 < ε)
    (hsteps : ∀ l : ℕ, IsInnerLoopStep f xLb xUb tLb tUb ε (s l) (s (l + 1)))
    (hm : ∀ l : ℕ, m ≤ (s l).aUb)
    (hlo : lowerQuadBoundEReal f tLb tUb ε ≤ ((⨅ l : ℕ, (s l).aUb : ℝ) : EReal)) :
    IsLocalParaSolution f xLb xUb tLb tUb ε (pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb)) ∧
      EndpointPinned f tLb tUb ε (pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb)) := by
  refine ⟨(isLocalParaSolution_iff f xLb xUb tLb tUb ε _).mpr
    ⟨sub_eps_le_limit_eval_on_local_of_bddBelow ht hsteps hm, fun x hx ↦ ?_⟩,
    endpointPinned_pinnedParabola f ht.ne ε _⟩
  by_cases hmem : x ∈ Set.Icc tLb tUb
  · exact eval_pinned_le_on_Icc_of_lowerBound ht hε hlo x hmem
  · exact limit_eval_le_outside_of_bddBelow ht hsteps hm x ⟨hx, hmem⟩

/-! ### Correctness of the Inner Loop -/

/-- Feasible correctness for any inner-loop trace initialized at `innerLoopInit`: either a finite
step returns a valid parabola or the trace converges to the `upperQuadBoundEReal` solution. -/
theorem IsInnerLoopTrace.feasible_correctness {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    {s : ℕ → InnerLoopState} (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb)
    (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hinit : s 0 = innerLoopInit f f'Lb f'Ub tLb tUb)
    (hfeas : ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) :
    (∀ l : ℕ, (s l).aLb ≤ ((s l).aUb : EReal)) ∧
    (∀ l : ℕ, ∀ x ∈ Set.Icc tLb tUb, ((s l).parabola f tLb tUb ε).eval x ≤ f x) ∧
    ((∃ l : ℕ, maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) ≤ 0 ∧
        IsLocalParaSolution f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) ∧
        EndpointPinned f tLb tUb ε ((s l).parabola f tLb tUb ε)) ∨
      ((∀ l : ℕ, (0 : EReal) <
          maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) ∧
        ∃ pLim : Parabola, pLim = pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb) ∧
          IsLocalParaSolution f xLb xUb tLb tUb ε pLim ∧ EndpointPinned f tLb tUb ε pLim ∧
          (pLim.a : EReal) = upperQuadBoundEReal f xLb xUb tLb tUb ε ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).a) Filter.atTop (nhds pLim.a) ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).b) Filter.atTop (nhds pLim.b) ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).c) Filter.atTop (nhds pLim.c) ∧
          ∀ x, Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).eval x) Filter.atTop
            (nhds (pLim.eval x)))) := by
  have hinv := fun l ↦ htrace.feasible_loop_invariant hL ht hU hε hf hf'Lb hf'Ub hinit hfeas l
  refine ⟨fun l ↦ (hinv l).1, fun l ↦ (hinv l).2, ?_⟩
  by_cases hret : ∃ l : ℕ, maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) ≤ 0
  · obtain ⟨l, hl⟩ := hret; have hpin := (s l).endpointPinned_parabola f ht.ne ε
    exact Or.inl ⟨l, hl, (maxViolationEReal_le_zero_iff hL ht hU hε hpin).mp hl, hpin⟩
  · push Not at hret; have hsteps := fun l ↦ (htrace l).1 ⟨(hinv l).1, hret l⟩
    set u := upperQuadBoundEReal f xLb xUb tLb tUb ε
    have huEq : ((u.toReal : ℝ) : EReal) = u := EReal.coe_toReal
      ((upperQuadBoundEReal_le_initialQuadUpper ht hf'Lb hf'Ub).trans_lt (EReal.coe_lt_top _)).ne
      (bot_lt_upperQuadBoundEReal hL ht hU hε hf hf'Lb hf'Ub).ne'
    have hm : ∀ l : ℕ, u.toReal ≤ (s l).aUb := fun l ↦ by
      have hhi : u ≤ ((s l).aUb : EReal) := (htrace.bounds_invariant ht hf'Lb hf'Ub hinit l).2
      rw [← huEq] at hhi; exact EReal.coe_le_coe_iff.mp hhi
    have huLeA : u ≤ ((⨅ l : ℕ, (s l).aUb : ℝ) : EReal) :=
      huEq ▸ EReal.coe_le_coe_iff.mpr (le_ciInf hm)
    have hsaddle := (exists_localParaSolution_endpointPinned_iff hL ht hU hε hf).mp hfeas
    obtain ⟨hsolLim, hpinLim⟩ := limit_solution_of_steps_bddBelow ht hε hsteps hm
      (hsaddle.trans huLeA)
    have hconv := tendsto_parabola_of_bddBelow f xLb xUb tLb tUb ε htrace hm
    have haLeU : ((pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb)).a : EReal) ≤ u :=
      ((isLocalParaSolution_and_endpointPinned_iff hL ht hU hε).mp ⟨hsolLim, hpinLim⟩).2.2
    refine Or.inr ⟨hret, _, rfl, hsolLim, hpinLim, le_antisymm haLeU ?_,
      hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2⟩
    rwa [pinnedParabola_a]

/-- Infeasible termination for any inner-loop trace: if no endpoint-pinned local parabolic solution
exists, the trace never returns a solution and reaches `(s L).aUb < (s L).aLb` in finite time. -/
theorem IsInnerLoopTrace.infeasible_terminates {f : ℝ → ℝ} {xLb xUb tLb tUb ε : ℝ}
    {s : ℕ → InnerLoopState} (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb)) (htrace : IsInnerLoopTrace f xLb xUb tLb tUb ε s)
    (hinfeas : ¬ ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) :
    (∀ l : ℕ, (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) ∧
      ∃ L : ℕ, ((s L).aUb : EReal) < (s L).aLb := by
  have hvpos : ∀ l : ℕ,
      (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) := fun l ↦ by
    by_contra hle; push Not at hle; have hpin := (s l).endpointPinned_parabola f ht.ne ε
    exact hinfeas ⟨_, (maxViolationEReal_le_zero_iff hL ht hU hε hpin).mp hle, hpin⟩
  refine ⟨hvpos, ?_⟩; by_contra hnoExit; push Not at hnoExit
  have hsteps := fun l ↦ (htrace l).1 ⟨hnoExit l, hvpos l⟩
  have hloAll : ∀ l : ℕ, lowerQuadBoundEReal f tLb tUb ε ≤ ((s l).aUb : EReal) := fun l ↦ by
    by_contra hlt; push Not at hlt
    rw [lowerQuadBoundEReal_def, lt_sSup_iff] at hlt; obtain ⟨_, ⟨x0, hx0, rfl⟩, hx0gt⟩ := hlt
    have hx0R : ((s l).parabola f tLb tUb ε).a < quadBoundA f tLb tUb ε x0 := by
      rw [(s l).parabola_a]; exact EReal.coe_lt_coe_iff.mp hx0gt
    have hpin := (s l).endpointPinned_parabola f ht.ne ε
    have hnotle : ¬ (((s l).parabola f tLb tUb ε).eval x0 ≤ f x0) := fun hle ↦
      not_le_of_gt hx0R ((eval_le_interior_iff_quadBoundA_le_a ht hpin hx0).mp hle)
    have hv2 : (0 : EReal) < violInsideUnderEReal f tLb tUb ((s l).parabola f tLb tUb ε) := by
      rw [violInsideUnderEReal_def]
      exact lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith)) (le_sSup ⟨x0, hx0, rfl⟩)
    exact not_lt_of_ge (hnoExit (l + 1)) ((hsteps l).aUb_lt_aLb_of_pos_violInsideUnder ht hv2)
  set lo := lowerQuadBoundEReal f tLb tUb ε
  have hloEq : ((lo.toReal : ℝ) : EReal) = lo := EReal.coe_toReal
    (lowerQuadBoundEReal_lt_top hL ht hU hε hf).ne (bot_lt_lowerQuadBoundEReal f ht ε).ne'
  have hm : ∀ l : ℕ, lo.toReal ≤ (s l).aUb := fun l ↦ by
    have h : lo ≤ ((s l).aUb : EReal) := hloAll l
    rw [← hloEq] at h; exact EReal.coe_le_coe_iff.mp h
  obtain ⟨hsolLim, hpinLim⟩ := limit_solution_of_steps_bddBelow ht hε hsteps hm
    (by change lo ≤ _; rw [← hloEq]; exact EReal.coe_le_coe_iff.mpr (le_ciInf hm))
  exact hinfeas ⟨_, hsolLim, hpinLim⟩

/-- Feasible correctness specialized to the canonical iterator `innerLoopIter`. -/
theorem innerLoopIter_feasible_correctness {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb)
    (hfeas : ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) :
    let s := innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε
    (∀ l : ℕ, (s l).aLb ≤ ((s l).aUb : EReal)) ∧
    (∀ l : ℕ, ∀ x ∈ Set.Icc tLb tUb, ((s l).parabola f tLb tUb ε).eval x ≤ f x) ∧
    ((∃ l : ℕ, maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) ≤ 0 ∧
        IsLocalParaSolution f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε) ∧
        EndpointPinned f tLb tUb ε ((s l).parabola f tLb tUb ε)) ∨
      ((∀ l : ℕ, (0 : EReal) <
          maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) ∧
        ∃ pLim : Parabola, pLim = pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb) ∧
          IsLocalParaSolution f xLb xUb tLb tUb ε pLim ∧ EndpointPinned f tLb tUb ε pLim ∧
          (pLim.a : EReal) = upperQuadBoundEReal f xLb xUb tLb tUb ε ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).a) Filter.atTop (nhds pLim.a) ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).b) Filter.atTop (nhds pLim.b) ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).c) Filter.atTop (nhds pLim.c) ∧
          ∀ x, Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).eval x) Filter.atTop
            (nhds (pLim.eval x)))) :=
  (isInnerLoopTrace_innerLoopIter hL ht hU hε hf).feasible_correctness hL ht hU hε hf hf'Lb hf'Ub
    rfl hfeas

/-- Infeasible finite termination specialized to the canonical iterator `innerLoopIter`. -/
theorem innerLoopIter_infeasible_terminates {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hinfeas : ¬ ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) :
    let s := innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε
    (∀ l : ℕ, (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) ∧
      ∃ L : ℕ, ((s L).aUb : EReal) < (s L).aLb :=
  (isInnerLoopTrace_innerLoopIter hL ht hU hε hf).infeasible_terminates hL ht hU hε hf hinfeas

/-- Outcome produced by executing the inner loop on `[tLb, tUb] ⊆ [xLb, xUb]`. -/
inductive InnerLoopOutcome where
  /-- Halts at iteration `l` returning an endpoint-pinned feasible parabola `p`. -/
  | returned (l : ℕ) (p : Parabola)
  /-- Executes infinitely many iterations, converging to the endpoint-pinned parabola `p`. -/
  | converged (p : Parabola)
  /-- Halts at iteration `l` with contradictory bounds `aUb < aLb`, certifying infeasibility. -/
  | infeasible (l : ℕ)

/-- Outcome extracted from an inner-loop trace `s : ℕ → InnerLoopState`. -/
noncomputable def innerLoopTraceRun (f : ℝ → ℝ) (xLb xUb tLb tUb ε : ℝ)
    (s : ℕ → InnerLoopState) : InnerLoopOutcome := by
  classical
  exact if hHalt : ∃ l : ℕ, ¬ ((s l).aLb ≤ ((s l).aUb : EReal) ∧
      (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) then
    let l0 := Nat.find hHalt
    if (s l0).aLb ≤ ((s l0).aUb : EReal) then .returned l0 ((s l0).parabola f tLb tUb ε)
    else .infeasible l0
  else .converged (pinnedParabola f tLb tUb ε (⨅ l : ℕ, (s l).aUb))

/-- Outcome of running the canonical inner loop `innerLoopIter` from `innerLoopInit`. -/
noncomputable def innerLoopRun (f : ℝ → ℝ) (f'Lb f'Ub xLb xUb tLb tUb ε : ℝ) : InnerLoopOutcome :=
  innerLoopTraceRun f xLb xUb tLb tUb ε (innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε)
theorem innerLoopRun_def (f : ℝ → ℝ) (f'Lb f'Ub xLb xUb tLb tUb ε : ℝ) :
    innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε =
      innerLoopTraceRun f xLb xUb tLb tUb ε (innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε) := by rfl

/-- Full correctness of the inner loop: if an endpoint-pinned local parabolic solution exists, then
`innerLoopRun` either returns one at a finite iteration `l` or converges to the canonical
`upperQuadBoundEReal` solution; otherwise, `innerLoopRun` halts at a finite iteration `l`
certifying infeasibility via `aUb < aLb`. -/
theorem correctness_inner_loop {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    let s := innerLoopIter f f'Lb f'Ub xLb xUb tLb tUb ε
    ((∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) →
      (∃ l p, innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε = .returned l p ∧
          p = (s l).parabola f tLb tUb ε ∧ maxViolationEReal f xLb xUb tLb tUb ε p ≤ 0 ∧
          IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) ∨
        (∃ pLim, innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε = .converged pLim ∧
          IsLocalParaSolution f xLb xUb tLb tUb ε pLim ∧ EndpointPinned f tLb tUb ε pLim ∧
          (pLim.a : EReal) = upperQuadBoundEReal f xLb xUb tLb tUb ε ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).a) Filter.atTop (nhds pLim.a) ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).b) Filter.atTop (nhds pLim.b) ∧
          Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).c) Filter.atTop (nhds pLim.c) ∧
          ∀ x, Filter.Tendsto (fun l ↦ ((s l).parabola f tLb tUb ε).eval x) Filter.atTop
            (nhds (pLim.eval x)))) ∧
    ((¬ ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) →
      ∃ l, innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε = .infeasible l ∧
        ((s l).aUb : EReal) < (s l).aLb ∧ (∀ k < l, (s k).aLb ≤ ((s k).aUb : EReal)) ∧
        ∀ k, (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s k).parabola f tLb tUb ε)) := by
  classical
  intro s; constructor
  · intro hfeas
    obtain ⟨haAll, _, hbranch⟩ :=
      innerLoopIter_feasible_correctness hL ht hU hε hf hf'Lb hf'Ub hfeas
    rw [innerLoopRun_def]; unfold innerLoopTraceRun; split_ifs with hHalt
    · set l0 := Nat.find hHalt; have ha0 : (s l0).aLb ≤ ((s l0).aUb : EReal) := haAll l0
      have hv0 : maxViolationEReal f xLb xUb tLb tUb ε ((s l0).parabola f tLb tUb ε) ≤ 0 := by
        by_contra hvpos; push Not at hvpos; exact Nat.find_spec hHalt ⟨ha0, hvpos⟩
      have hpin0 := (s l0).endpointPinned_parabola f ht.ne ε
      have hite : (if (s l0).aLb ≤ ((s l0).aUb : EReal) then
          InnerLoopOutcome.returned l0 ((s l0).parabola f tLb tUb ε)
        else InnerLoopOutcome.infeasible l0) = .returned l0 ((s l0).parabola f tLb tUb ε) :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd ha0 hnot
      exact Or.inl ⟨l0, (s l0).parabola f tLb tUb ε, hite, rfl, hv0,
        (maxViolationEReal_le_zero_iff hL ht hU hε hpin0).mp hv0, hpin0⟩
    · rcases hbranch with ⟨l, hl, _, _⟩ | ⟨_, pLim, hpEq, hsolLim, hpinLim, haU, ha, hb, hc, hx⟩
      · exact absurd ⟨l, fun ⟨_, hv⟩ ↦ not_lt_of_ge hl hv⟩ hHalt
      · exact Or.inr ⟨pLim, hpEq ▸ rfl, hsolLim, hpinLim, haU, ha, hb, hc, hx⟩
  · intro hinfeas
    obtain ⟨hvAll, L, hLlt⟩ := innerLoopIter_infeasible_terminates
      (f'Lb := f'Lb) (f'Ub := f'Ub) hL ht hU hε hf hinfeas
    have hHalt : ∃ l : ℕ, ¬ ((s l).aLb ≤ ((s l).aUb : EReal) ∧
        (0 : EReal) < maxViolationEReal f xLb xUb tLb tUb ε ((s l).parabola f tLb tUb ε)) :=
      ⟨L, fun ⟨ha, _⟩ ↦ not_lt_of_ge ha hLlt⟩
    rw [innerLoopRun_def]; unfold innerLoopTraceRun; split_ifs with hH
    · set l0 := Nat.find hH
      have hnotLe : ¬ ((s l0).aLb ≤ ((s l0).aUb : EReal)) :=
        fun ha0 ↦ Nat.find_spec hH ⟨ha0, hvAll l0⟩
      have hite : (if (s l0).aLb ≤ ((s l0).aUb : EReal) then
          InnerLoopOutcome.returned l0 ((s l0).parabola f tLb tUb ε)
        else InnerLoopOutcome.infeasible l0) = .infeasible l0 :=
        ite_eq_right_iff.mpr fun ha0 ↦ absurd ha0 hnotLe
      refine ⟨l0, hite, lt_of_not_ge hnotLe, fun k hk ↦ ?_, hvAll⟩
      by_contra hkNot; exact Nat.find_min hH hk fun ⟨hak, _⟩ ↦ hkNot hak
    · exact absurd hHalt hH

/-- `innerLoopRun` reports `.infeasible` iff no endpoint-pinned local parabolic solution exists. -/
theorem exists_innerLoopRun_eq_infeasible_iff {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    (∃ l : ℕ, innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε = .infeasible l) ↔
      ¬ ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p := by
  obtain ⟨hfeasImp, hinfeasImp⟩ := correctness_inner_loop hL ht hU hε hf hf'Lb hf'Ub
  refine ⟨fun ⟨l, hl⟩ hfeas ↦ ?_, fun hinfeas ↦ let ⟨l, hl, _⟩ := hinfeasImp hinfeas; ⟨l, hl⟩⟩
  rcases hfeasImp hfeas with ⟨_, _, hret, _⟩ | ⟨_, hconv, _⟩
  · rw [hl] at hret; cases hret
  · rw [hl] at hconv; cases hconv

/-! ### Intended-Domain Non-Vacuity Witnesses on `Real.sin` -/

/-- Feasible intended-domain witness on `Real.sin` over `[-1, π + 1]` with local subinterval
`[0, π]` and tolerance `ε = 3`. -/
theorem exists_localParaSolution_sin_feasible :
    let p := pinnedParabola Real.sin 0 Real.pi 3 (-1)
    IsLocalParaSolution Real.sin (-1) (Real.pi + 1) 0 Real.pi 3 p ∧
      EndpointPinned Real.sin 0 Real.pi 3 p ∧
      ¬ ∃ l : ℕ, innerLoopRun Real.sin 1 (-1) (-1) (Real.pi + 1) 0 Real.pi 3 = .infeasible l := by
  intro p; have hpi3 := Real.pi_gt_three; have hpi315 := Real.pi_lt_d2
  have hpin := endpointPinned_pinnedParabola Real.sin Real.pi_pos.ne 3 (-1)
  have hpEval : ∀ x : ℝ, p.eval x = x * (Real.pi - x) - 3 := fun x ↦ by
    change (pinnedParabola Real.sin 0 Real.pi 3 (-1)).eval x = _
    rw [pinnedParabola_eval_eq_left, Real.sin_zero, Real.sin_pi]; ring
  have hsol : IsLocalParaSolution Real.sin (-1) (Real.pi + 1) 0 Real.pi 3 p := by
    rw [isLocalParaSolution_iff]; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hpEval]; rcases le_total x (Real.pi / 2) with hxHalf | hxHalf
      · nlinarith [Real.sin_le hx.1, hx.1]
      · have hsin : Real.sin x ≤ Real.pi - x := by
          rw [← Real.sin_pi_sub x]; exact Real.sin_le (by linarith [hx.2])
        nlinarith [hsin, hx.2]
    · rw [hpEval]; by_cases hmem : x ∈ Set.Icc 0 Real.pi
      · nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2, sq_nonneg (2 * x - Real.pi)]
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        have hsinge : -1 ≤ Real.sin x := Real.neg_one_le_sin x
        rcases hmem with hlt | hgt
        · linarith [mul_neg_of_neg_of_pos hlt (by linarith : 0 < Real.pi - x)]
        · linarith [mul_neg_of_pos_of_neg (by linarith : 0 < x) (by linarith : Real.pi - x < 0)]
  have hf'0 : HasDerivWithinAt Real.sin 1 (Set.Icc 0 Real.pi) 0 :=
    ((Real.hasDerivAt_sin 0).congr_deriv Real.cos_zero).hasDerivWithinAt
  have hf'pi : HasDerivWithinAt Real.sin (-1) (Set.Icc 0 Real.pi) Real.pi :=
    ((Real.hasDerivAt_sin Real.pi).congr_deriv Real.cos_pi).hasDerivWithinAt
  refine ⟨hsol, hpin, ?_⟩
  rw [exists_innerLoopRun_eq_infeasible_iff (by linarith) Real.pi_pos (by linarith) (by norm_num)
    Real.continuous_sin.continuousOn hf'0 hf'pi]
  exact not_not.mpr ⟨p, hsol, hpin⟩

/-- Infeasible intended-domain witness on `x ↦ -Real.sin x` over `[0, π]` with `ε = 1 / 10`. -/
theorem exists_innerLoopRun_neg_sin_infeasible :
    (¬ ∃ p, IsLocalParaSolution (fun x ↦ -Real.sin x) 0 Real.pi 0 Real.pi (1 / 10) p ∧
        EndpointPinned (fun x ↦ -Real.sin x) 0 Real.pi (1 / 10) p) ∧
      ∃ l, innerLoopRun (fun x ↦ -Real.sin x) (-1) 1 0 Real.pi 0 Real.pi (1 / 10) =
        .infeasible l := by
  set f : ℝ → ℝ := fun x ↦ -Real.sin x
  have hpiPos := Real.pi_pos; have hpi315 := Real.pi_lt_d2
  have hf'0 : HasDerivWithinAt f (-1) (Set.Icc 0 Real.pi) 0 :=
    ((Real.hasDerivAt_sin 0).fun_neg.congr_deriv (by simp [Real.cos_zero])).hasDerivWithinAt
  have hf'pi : HasDerivWithinAt f 1 (Set.Icc 0 Real.pi) Real.pi :=
    ((Real.hasDerivAt_sin Real.pi).fun_neg.congr_deriv (by simp [Real.cos_pi])).hasDerivWithinAt
  have hinfeas : ¬ ∃ p, IsLocalParaSolution f 0 Real.pi 0 Real.pi (1 / 10) p ∧
      EndpointPinned f 0 Real.pi (1 / 10) p := by
    rintro ⟨p, hsol, hpin⟩
    have haUb := a_le_initialQuadUpper hpiPos hf'0 hf'pi hsol hpin
    have hL : initialQuadUpperLeft f (-1) 0 Real.pi = 1 / Real.pi := by
      rw [initialQuadUpperLeft_def]; simp only [f, Real.sin_zero, Real.sin_pi]
      field_simp [hpiPos.ne']; ring
    have hR : initialQuadUpperRight f 1 0 Real.pi = 1 / Real.pi := by
      rw [initialQuadUpperRight_def]; simp only [f, Real.sin_zero, Real.sin_pi]
      field_simp [hpiPos.ne']; ring
    rw [initialQuadUpper_def, hL, hR, min_self] at haUb
    have hxMid : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
    have hsolIff := (isLocalParaSolution_iff f 0 Real.pi 0 Real.pi (1 / 10) p).mp hsol
    have haLb := (eval_le_interior_iff_quadBoundA_le_a hpiPos hpin hxMid).mp
      (hsolIff.2 (Real.pi / 2) (Set.Ioo_subset_Icc_self hxMid))
    have hAEq : quadBoundA f 0 Real.pi (1 / 10) (Real.pi / 2) = 18 / (5 * Real.pi ^ 2) := by
      rw [quadBoundA_def]; simp only [f, Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two]
      field_simp [hpiPos.ne']; ring
    rw [hAEq] at haLb
    nlinarith [(div_le_div_iff₀ (by positivity : 0 < 5 * Real.pi ^ 2) hpiPos).mp
      (haLb.trans haUb)]
  exact ⟨hinfeas, (exists_innerLoopRun_eq_infeasible_iff le_rfl hpiPos le_rfl (by norm_num)
    Real.continuous_sin.neg.continuousOn hf'0 hf'pi).mpr hinfeas⟩

end Papers.arxiv_2603_16505

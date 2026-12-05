module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, "Revisiting the Constant-Rank
Constraint Qualification for Second-Order Cone Programs", arXiv:2604.00365 (v1),
https://arxiv.org/abs/2604.00365. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00365.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Facial Constant Rank Property for Affine SOCP Constraints (`arXiv:2604.00365`, Section 3)

Analysis and characterization of the facial constant rank (FCR) property for affine second-order
cone constraints $g(x) := A x + b \in \mathcal{Q}(E)$ (`\eqref{SOCP}`), formalizing Section 3 of
Chieu, Trang, and Yen, *"Revisiting the Constant-Rank Constraint Qualification for Second-Order Cone
Programs"* (`arXiv:2604.00365`).

## Main declarations

- **Boundary reduction rank helpers**:
  `Papers.«arxiv-2604.00365».fderiv_socEigenMin_affine`,
  `Papers.«arxiv-2604.00365».finrank_map_adjoint_positive_eq_zero`,
  `Papers.«arxiv-2604.00365».finrank_map_adjoint_bot_eq_zero_of_eq_zero`,
  `Papers.«arxiv-2604.00365».finrank_map_adjoint_bot_eq_one_of_ne_zero`.
- **Counterexample (`\ref{ce1}`)**:
  `Papers.«arxiv-2604.00365».ce1Map`, `Papers.«arxiv-2604.00365».counterexample_ce1`.
- **Theorem (`\ref{cy209}`)**:
  `Papers.«arxiv-2604.00365».socHasFCR_affine_iff`.
- **Failure of local preservation (Section 3 Proposition)**:
  `Papers.«arxiv-2604.00365».fcr_not_locally_preserved_witness`,
  `Papers.«arxiv-2604.00365».fcr_not_locally_preserved`.

## Source correspondence

- `2CTY_2026Mar29_Submision.tex` Section 3:
  - Counterexample `\ref{ce1}`: `Papers.«arxiv-2604.00365».ce1Map`,
    `Papers.«arxiv-2604.00365».counterexample_ce1`.
  - Theorem `\ref{cy209}`: `Papers.«arxiv-2604.00365».socHasFCR_affine_iff`.
  - Proposition (failure of local preservation of FCR):
    `Papers.«arxiv-2604.00365».fcr_not_locally_preserved_witness`,
    `Papers.«arxiv-2604.00365».fcr_not_locally_preserved`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2604_00365

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. Boundary Reduction Derivative and Facial Rank Lemmas -/

section BoundaryRank

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of the reduced boundary map `y ↦ ProperCone.socEigenMin (A y + b)` at any point
where `(A x + b).snd ≠ 0`. -/
theorem fderiv_socEigenMin_affine {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {x : X}
    (hx : (A x + b).snd ≠ 0) :
    fderiv ℝ (fun y ↦ ProperCone.socEigenMin (A y + b)) x =
      (fderiv ℝ (ProperCone.socEigenMin (E := E)) (A x + b)).comp A := by
  have hg : HasFDerivAt (fun y ↦ A y + b) A x := (A.hasFDerivAt (x := x)).add_const b
  have hcomp := (hasStrictFDerivAt_socEigenMin hx).hasFDerivAt.differentiableAt.hasFDerivAt.comp
    x hg
  exact hcomp.fderiv

/-- For `F = PointedCone.positive ℝ ℝ`, `F^⊥ = ⊥`, so the mapped rank of any adjoint is `0`. -/
theorem finrank_map_adjoint_positive_eq_zero [CompleteSpace X] (L : X →L[ℝ] ℝ) :
    Module.finrank ℝ (Submodule.map L.adjoint.toLinearMap
      (Submodule.span ℝ ((PointedCone.positive ℝ ℝ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 0 := by
  have hspan : Submodule.span ℝ ((PointedCone.positive ℝ ℝ : PointedCone ℝ ℝ) : Set ℝ) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    rw [show r = r • (1 : ℝ) by simp]
    exact Submodule.smul_mem _ r (Submodule.subset_span (by simp))
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.map_bot, finrank_bot]

/-- For `F = ⊥ : PointedCone ℝ ℝ` (`F^⊥ = ⊤`), `L = 0` yields facial image rank `0`. -/
theorem finrank_map_adjoint_bot_eq_zero_of_eq_zero [CompleteSpace X] {L : X →L[ℝ] ℝ}
    (hL : L = 0) :
    Module.finrank ℝ (Submodule.map L.adjoint.toLinearMap
      (Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 0 := by
  have hadj0 : L.adjoint = 0 := by rw [hL, map_zero]
  have hspan_bot : Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ) = ⊥ :=
    eq_bot_iff.mpr (Submodule.span_le.mpr fun _ h ↦ h)
  rw [hspan_bot, Submodule.bot_orthogonal_eq_top, Submodule.map_top]
  have hrange : LinearMap.range L.adjoint.toLinearMap = ⊥ := by
    ext x
    simp [hadj0]
  rw [hrange, finrank_bot]

/-- For `F = ⊥ : PointedCone ℝ ℝ` (`F^⊥ = ⊤`), `L ≠ 0` yields facial image rank `1`. -/
theorem finrank_map_adjoint_bot_eq_one_of_ne_zero [CompleteSpace X] {L : X →L[ℝ] ℝ}
    (hL : L ≠ 0) :
    Module.finrank ℝ (Submodule.map L.adjoint.toLinearMap
      (Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 1 := by
  have hspan_bot : Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ) = ⊥ :=
    eq_bot_iff.mpr (Submodule.span_le.mpr fun _ h ↦ h)
  rw [hspan_bot, Submodule.bot_orthogonal_eq_top, Submodule.map_top]
  have hadj_ne : L.adjoint 1 ≠ 0 := by
    intro h0
    apply hL
    ext v
    have h1 := ContinuousLinearMap.adjoint_inner_left L v 1
    rw [h0, inner_zero_left] at h1
    simpa [RCLike.inner_apply, RCLike.conj_to_real] using h1.symm
  have hrange : LinearMap.range L.adjoint.toLinearMap = Submodule.span ℝ {L.adjoint 1} := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
    · calc r • L.adjoint 1 = L.adjoint (r • (1 : ℝ)) := (map_smul _ r 1).symm
        _ = L.adjoint r := by simp
        _ = x := hr
    · calc L.adjoint r = L.adjoint (r • (1 : ℝ)) := by simp
        _ = r • L.adjoint 1 := map_smul _ r 1
        _ = x := hr
  rw [hrange, finrank_span_singleton hadj_ne]

end BoundaryRank

/-! ### 2. Counterexample `\ref{ce1}`: FCR Can Fail for Affine SOCP Constraints -/

section Counterexample1

/-- Continuous linear map $A(x_1, x_2, x_3) = (x_1, (x_1, x_3))$ from $\mathbb{R}^3$ to
$\mathbb{R} \times \mathbb{R}^2$. -/
noncomputable def ce1Map :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, !₂[x 0, x 2])
      map_add' := fun x y ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp))
      map_smul' := fun c x ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp)) }

lemma ce1Map_def (x : EuclideanSpace ℝ (Fin 3)) :
    ce1Map x = WithLp.toLp 2 (x 0, !₂[x 0, x 2]) := rfl

@[simp, grind =] lemma ce1Map_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ce1Map x = WithLp.toLp 2 (x 0, !₂[x 0, x 2]) := rfl

private lemma norm_fin_two_pair (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma ce1Map_snd_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 ≠ 0) :
    (ce1Map x).snd ≠ 0 := by
  intro h0
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp only [ce1Map_apply, WithLp.toLp_snd, PiLp.zero_apply, Matrix.cons_val_zero] at h00
  exact hx h00

private lemma ce1Map_eigenMin_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ProperCone.socEigenMin (ce1Map x) = x 0 - √(x 0 ^ 2 + x 2 ^ 2) := by
  rw [ProperCone.socEigenMin_apply, ce1Map_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_fin_two_pair]

private lemma fderiv_ce1_eval_axis {x : EuclideanSpace ℝ (Fin 3)} (hx0 : 0 < x 0) :
    fderiv ℝ (fun y ↦ ProperCone.socEigenMin (ce1Map y + 0)) x !₂[0, 0, 1] =
      -(x 2 / √(x 0 ^ 2 + x 2 ^ 2)) := by
  have hx_snd : (ce1Map x + 0).snd ≠ 0 := by
    rw [add_zero]; exact ce1Map_snd_ne_zero hx0.ne'
  rw [fderiv_socEigenMin_affine hx_snd, ContinuousLinearMap.comp_apply,
    (hasStrictFDerivAt_socEigenMin hx_snd).hasFDerivAt.fderiv]
  simp only [add_zero, ce1Map_apply, WithLp.toLp_snd, norm_fin_two_pair,
    sub_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, WithLp.toLp_fst, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma fderiv_ce1_zero_of_x2_zero {x : EuclideanSpace ℝ (Fin 3)} (hx0 : 0 < x 0)
    (hx2 : x 2 = 0) :
    fderiv ℝ (fun y ↦ ProperCone.socEigenMin (ce1Map y + 0)) x = 0 := by
  have hx_snd : (ce1Map x + 0).snd ≠ 0 := by
    rw [add_zero]; exact ce1Map_snd_ne_zero hx0.ne'
  rw [fderiv_socEigenMin_affine hx_snd]
  ext u
  rw [ContinuousLinearMap.comp_apply, (hasStrictFDerivAt_socEigenMin hx_snd).hasFDerivAt.fderiv]
  simp only [add_zero, ce1Map_apply, WithLp.toLp_snd, hx2, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, norm_fin_two_pair, Real.sqrt_sq hx0.le,
    sub_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, WithLp.toLp_fst, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
    zero_apply]
  rw [mul_comm (u 0), inv_mul_cancel_left₀ hx0.ne', sub_self]

/-- For $g(x) = (x_1, (x_1, x_3))$ on $\mathbb{R}^3$, the feasible point $\bar x = (1, 0, 0)$
maps into $\mathrm{bd}^+(\mathcal{Q}_3)$, the face $F = \{0\}$ has mapped rank $0$ at $\bar x$ and
rank $1$ along the convergent sequence $x^k = (1, 0, 1/(k+1))$, and the facial constant rank
property fails at $\bar x$. -/
theorem counterexample_ce1 :
    let g : EuclideanSpace ℝ (Fin 3) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ce1Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ !₂[1, 0, ((k : ℝ) + 1)⁻¹]
    xBar ∈ socFeasibleSet g ∧
      g xBar ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) ∧
      Tendsto xSeq atTop (𝓝 xBar) ∧
      Module.finrank ℝ (Submodule.map
        (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) xBar).adjoint.toLinearMap
        (Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 0 ∧
      (∀ k : ℕ, Module.finrank ℝ (Submodule.map
        (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) (xSeq k)).adjoint.toLinearMap
        (Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 1) ∧
      ¬ socHasFCR g xBar := by
  intro g xBar xSeq
  have hfeas : xBar ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff, ProperCone.mem_secondOrderCone_iff]
    simp [g, xBar, norm_fin_two_pair]
  have hbd : g xBar ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_socNonzeroBoundary_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
      simp [g, xBar] at hf
    · simp [g, xBar, norm_fin_two_pair]
  have hlim : Tendsto xSeq atTop (𝓝 xBar) := by
    have hseq_eq : xSeq = fun k : ℕ ↦ xBar + ((k : ℝ) + 1)⁻¹ • (!₂[0, 0, 1] :
        EuclideanSpace ℝ (Fin 3)) := by
      funext k
      ext i
      fin_cases i <;> simp [xSeq, xBar]
    rw [hseq_eq]
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [zero_smul, add_zero] using
      tendsto_const_nhds.add (htend.smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
  have hf0 : fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) xBar = 0 :=
    fderiv_ce1_zero_of_x2_zero (by simp [xBar]) (by simp [xBar])
  have hrank0 : Module.finrank ℝ (Submodule.map
      (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) xBar).adjoint.toLinearMap
      (Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 0 :=
    finrank_map_adjoint_bot_eq_zero_of_eq_zero hf0
  have hrank1 : ∀ k : ℕ, Module.finrank ℝ (Submodule.map
      (fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) (xSeq k)).adjoint.toLinearMap
      (Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ))ᗮ) = 1 := by
    intro k
    refine finrank_map_adjoint_bot_eq_one_of_ne_zero fun h0 ↦ ?_
    have hev := DFunLike.congr_fun h0 !₂[0, 0, 1]
    have hx0 : (0 : ℝ) < (xSeq k) 0 := by simp [xSeq]
    rw [fderiv_ce1_eval_axis hx0, zero_apply] at hev
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hden_pos : 0 < √((xSeq k) 0 ^ 2 + (xSeq k) 2 ^ 2) := by positivity
    have hx2_ne : (xSeq k) 2 ≠ 0 := by simp [xSeq, hk_pos.ne']
    have hdiv_ne : -((xSeq k) 2 / √((xSeq k) 0 ^ 2 + (xSeq k) 2 ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hx2_ne hden_pos.ne')
    exact hdiv_ne hev
  have hnfcr : ¬ socHasFCR g xBar := by
    rw [socHasFCR_iff]
    rintro (⟨hint, _⟩ | ⟨hz, _⟩ | ⟨_, V, hV, _, hconst⟩)
    · rw [ProperCone.mem_interior_secondOrderCone_iff] at hint
      simp [g, xBar, norm_fin_two_pair] at hint
    · have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) hz
      simp [g, xBar] at hf
    · obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually hV)
      have heq := hconst ⊥ (isFaceOf_positive_real_iff.mpr (Or.inl rfl)) (xSeq k) (hk k le_rfl)
      rw [hrank1 k, hrank0] at heq
      exact one_ne_zero heq
  exact ⟨hfeas, hbd, hlim, hrank0, hrank1, hnfcr⟩

end Counterexample1

/-! ### 3. Characterization of FCR for Affine SOCPs -/

section TheoremCy209

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a feasible point `xBar` of an affine second-order cone constraint
$g(x) = A x + b \in \mathcal{Q}(E)$, the facial constant rank property holds at `xBar` if and only
if either $A \bar x + b = 0$, or $A \bar x + b \in \mathrm{int}(\mathcal{Q}(E))$, or
$A \bar x + b \in \mathrm{bd}^+(\mathcal{Q}(E))$ with nondegeneracy at `xBar`, or
$A \bar x + b \in \mathrm{bd}^+(\mathcal{Q}(E))$ and `ProperCone.socEigenMin (A · + b)` vanishes on
a neighborhood of `xBar`. -/
theorem socHasFCR_affine_iff {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b) :
    socHasFCR (fun x ↦ A x + b) xBar ↔
      (A xBar + b = 0) ∨
      (A xBar + b ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) ∨
      (A xBar + b ∈ socNonzeroBoundary E ∧ socNonDegenerate (fun x ↦ A x + b) xBar) ∨
      (A xBar + b ∈ socNonzeroBoundary E ∧
        ∃ V ∈ 𝓝 xBar, ∀ x ∈ V, ProperCone.socEigenMin (A x + b) = 0) := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  let ϕ : X → ℝ := fun x ↦ ProperCone.socEigenMin (g x)
  have hg_cont : Continuous g := A.continuous.add continuous_const
  have hg_diff : ∀ x : X, DifferentiableAt ℝ g x := fun x ↦ A.differentiableAt.add_const b
  have hg_fderiv : ∀ x : X, fderiv ℝ g x = A := fun x ↦
    ((A.hasFDerivAt (x := x)).add_const b).fderiv
  rw [socHasFCR_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_secondOrderCone_trichotomy (mem_socFeasibleSet_iff.mp hx) with h0 | hint | hbd
    · exact Or.inl h0
    · exact Or.inr (Or.inl hint)
    · by_cases hnd : socNonDegenerate g xBar
      · exact Or.inr (Or.inr (Or.inl ⟨hbd, hnd⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨hbd, ?_⟩))
        have hϕxBar : fderiv ℝ ϕ xBar = 0 := by
          by_contra hne
          exact hnd ((socNonDegenerate_boundary_iff (hg_diff xBar) hbd).mpr hne)
        rcases h with ⟨hint', _⟩ | ⟨h0', _⟩ | ⟨_, V, hV, hV_sub, hconst⟩
        · exact absurd hint' (fun hi ↦
            ne_of_lt (ProperCone.mem_interior_secondOrderCone_iff.mp hi)
              (mem_socNonzeroBoundary_iff.mp hbd).2)
        · exact absurd h0' (mem_socNonzeroBoundary_iff.mp hbd).1
        · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
          refine ⟨Metric.ball xBar r, Metric.ball_mem_nhds xBar hr, fun x hx_ball ↦ ?_⟩
          have hfx_zero : ∀ y ∈ Metric.ball xBar r, fderiv ℝ ϕ y = 0 := by
            intro y hy_ball
            have hyV : y ∈ V := hball hy_ball
            have heq_rank := hconst ⊥ (isFaceOf_positive_real_iff.mpr (Or.inl rfl)) y hyV
            have h0_rank := finrank_map_adjoint_bot_eq_zero_of_eq_zero hϕxBar
            rw [h0_rank] at heq_rank
            by_contra hne
            have h1 := finrank_map_adjoint_bot_eq_one_of_ne_zero hne
            rw [h1] at heq_rank
            exact one_ne_zero heq_rank
          have hdiff_on : DifferentiableOn ℝ ϕ (Metric.ball xBar r) := fun y hy_ball ↦ by
            have hy_snd : (g y).snd ≠ 0 := hV_sub (hball hy_ball)
            have hc := (hasStrictFDerivAt_socEigenMin hy_snd).hasFDerivAt.comp y
              (hg_diff y).hasFDerivAt
            exact hc.differentiableAt.differentiableWithinAt
          have hderiv_within : ∀ y ∈ Metric.ball xBar r,
              fderivWithin ℝ ϕ (Metric.ball xBar r) y = 0 := fun y hy_ball ↦ by
            rw [DifferentiableAt.fderivWithin
              ((hdiff_on y hy_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hy_ball))
              (Metric.isOpen_ball.uniqueDiffWithinAt hy_ball)]
            exact hfx_zero y hy_ball
          have hconst_ball : ϕ x = ϕ xBar :=
            (convex_ball xBar r).is_const_of_fderivWithin_eq_zero hdiff_on hderiv_within
              hx_ball (Metric.mem_ball_self hr)
          change ϕ x = 0
          rw [hconst_ball]
          change ProperCone.socEigenMin (g xBar) = 0
          rw [ProperCone.socEigenMin_apply, (mem_socNonzeroBoundary_iff.mp hbd).2, sub_self]
  · rcases h with h0 | hint | ⟨hbd, hnd⟩ | ⟨hbd, V, hV, hvanish⟩
    · refine Or.inr (Or.inl ⟨h0, Set.univ, Filter.univ_mem, fun F _ x _ ↦ ?_⟩)
      rw [hg_fderiv x, hg_fderiv xBar]
    · refine Or.inl ⟨hint, g ⁻¹' interior (ProperCone.secondOrderCone E : Set _),
        hg_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint),
        Subset.rfl, fun F _ x _ ↦ ?_⟩
      rw [Subsingleton.elim (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) x)
        (fderiv ℝ (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin 0))) xBar)]
    · refine Or.inr (Or.inr ⟨hbd, ?_⟩)
      have hϕxBar_ne : fderiv ℝ ϕ xBar ≠ 0 :=
        (socNonDegenerate_boundary_iff (hg_diff xBar) hbd).mp hnd
      let U₀ : Set X := {x | (g x).snd ≠ 0}
      have hU₀_open : IsOpen U₀ :=
        isOpen_ne.preimage ((WithLp.sndL 2 ℝ ℝ E).continuous.comp hg_cont)
      have hxBar_U₀ : xBar ∈ U₀ := snd_ne_zero_of_mem_socNonzeroBoundary hbd
      have hU₀_nhds : U₀ ∈ 𝓝 xBar := hU₀_open.mem_nhds hxBar_U₀
      have hg_cd : ContDiff ℝ 2 g := (A.contDiff (n := 2)).add contDiff_const
      have hcontDiff_on : ContDiffOn ℝ 2 ϕ U₀ :=
        contDiffOn_socEigenMin.comp hg_cd.contDiffOn (fun _ hy ↦ hy)
      have hcontDiff_at : ContDiffAt ℝ 2 ϕ xBar := hcontDiff_on.contDiffAt hU₀_nhds
      have hcont_fderiv : ContinuousAt (fderiv ℝ ϕ) xBar :=
        hcontDiff_at.continuousAt_fderiv (by norm_num)
      have hne_nhds : {x | fderiv ℝ ϕ x ≠ 0} ∈ 𝓝 xBar :=
        hcont_fderiv.preimage_mem_nhds (isOpen_ne.mem_nhds hϕxBar_ne)
      refine ⟨U₀ ∩ {x | fderiv ℝ ϕ x ≠ 0}, Filter.inter_mem hU₀_nhds hne_nhds,
        Set.inter_subset_left, fun F hF x hxV ↦ ?_⟩
      rcases isFaceOf_positive_real_iff.mp hF with rfl | rfl
      · rw [finrank_map_adjoint_bot_eq_one_of_ne_zero hxV.2,
          finrank_map_adjoint_bot_eq_one_of_ne_zero hϕxBar_ne]
      · rw [finrank_map_adjoint_positive_eq_zero, finrank_map_adjoint_positive_eq_zero]
    · refine Or.inr (Or.inr ⟨hbd, ?_⟩)
      let U₀ : Set X := {x | (g x).snd ≠ 0}
      have hU₀_open : IsOpen U₀ :=
        isOpen_ne.preimage ((WithLp.sndL 2 ℝ ℝ E).continuous.comp hg_cont)
      have hxBar_U₀ : xBar ∈ U₀ := snd_ne_zero_of_mem_socNonzeroBoundary hbd
      have hW_nhds : interior (V ∩ U₀) ∈ 𝓝 xBar :=
        isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
          (Filter.inter_mem hV (hU₀_open.mem_nhds hxBar_U₀)))
      have hW_sub : interior (V ∩ U₀) ⊆ U₀ :=
        interior_subset.trans Set.inter_subset_right
      have hderiv_zero : ∀ x ∈ interior (V ∩ U₀), fderiv ℝ ϕ x = 0 := fun x hxW ↦ by
        have hev : ϕ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_interior.mem_nhds hxW] with y hyW
          exact hvanish y (interior_subset hyW).1
        rw [hev.fderiv_eq, fderiv_const_apply]
      have hderiv_xBar : fderiv ℝ ϕ xBar = 0 :=
        hderiv_zero xBar (mem_of_mem_nhds hW_nhds)
      refine ⟨interior (V ∩ U₀), hW_nhds, hW_sub, fun F hF x hxW ↦ ?_⟩
      rcases isFaceOf_positive_real_iff.mp hF with rfl | rfl
      · rw [finrank_map_adjoint_bot_eq_zero_of_eq_zero (hderiv_zero x hxW),
          finrank_map_adjoint_bot_eq_zero_of_eq_zero hderiv_xBar]
      · rw [finrank_map_adjoint_positive_eq_zero, finrank_map_adjoint_positive_eq_zero]

end TheoremCy209

/-! ### 4. Failure of Local Preservation of FCR (Section 3 Proposition) -/

section PropositionNotLocallyPreserved

/-- At $\bar x = 0$, the affine constraint $g(x) = (x_1, (x_1, x_3)) \in \mathcal{Q}_3$ satisfies
the facial constant rank property, yet along the feasible sequence $x^k = (1/(k+1), 0, 0) \to 0$,
every $x^k$ fails the facial constant rank property. -/
theorem fcr_not_locally_preserved_witness :
    let g : EuclideanSpace ℝ (Fin 3) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ce1Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 3) := 0
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ !₂[((k : ℝ) + 1)⁻¹, 0, 0]
    xBar ∈ socFeasibleSet g ∧
      socHasFCR g xBar ∧
      Tendsto xSeq atTop (𝓝 xBar) ∧
      (∀ k : ℕ, xSeq k ∈ socFeasibleSet g ∧ ¬ socHasFCR g (xSeq k)) := by
  intro g xBar xSeq
  have hxBar_feas : xBar ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff]
    simp [g, xBar]
  have hxBar_fcr : socHasFCR g xBar :=
    (socHasFCR_affine_iff hxBar_feas).mpr (Or.inl (by simp [xBar]))
  have hlim : Tendsto xSeq atTop (𝓝 xBar) := by
    have hseq_eq : xSeq = fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (!₂[1, 0, 0] :
        EuclideanSpace ℝ (Fin 3)) := by
      funext k
      ext i
      fin_cases i <;> simp [xSeq]
    rw [hseq_eq]
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [xBar, zero_smul] using htend.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
  refine ⟨hxBar_feas, hxBar_fcr, hlim, fun k ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (xSeq k) 0 := by
    simp only [xSeq, Matrix.cons_val_zero]
    positivity
  have hk_feas : xSeq k ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff, ProperCone.mem_secondOrderCone_iff]
    simp [g, xSeq, norm_fin_two_pair, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  refine ⟨hk_feas, fun hk_fcr ↦ ?_⟩
  rw [socHasFCR_affine_iff hk_feas] at hk_fcr
  rcases hk_fcr with h0 | hint | ⟨hbd, hnd⟩ | ⟨_, V, hV, hvanish⟩
  · have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
    simp only [add_zero, ce1Map_apply, WithLp.toLp_fst, WithLp.zero_fst] at hf
    linarith
  · rw [ProperCone.mem_interior_secondOrderCone_iff] at hint
    simp [xSeq, norm_fin_two_pair, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at hint
  · have hfd0 : fderiv ℝ (fun y ↦ ProperCone.socEigenMin (g y)) (xSeq k) = 0 :=
      fderiv_ce1_zero_of_x2_zero hk_pos (by simp [xSeq])
    have hg_diff : DifferentiableAt ℝ g (xSeq k) := ce1Map.differentiableAt.add_const 0
    exact (socNonDegenerate_boundary_iff hg_diff hbd).mp hnd hfd0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    let t : ℝ := r / 2
    have ht_pos : 0 < t := half_pos hr
    let y : EuclideanSpace ℝ (Fin 3) := xSeq k + !₂[0, 0, t]
    have hy_ball : y ∈ Metric.ball (xSeq k) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖(!₂[0, 0, t] : EuclideanSpace ℝ (Fin 3))‖ = t := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Real.sqrt_sq ht_pos.le]
      rw [hnorm]
      exact half_lt_self hr
    have heig0 : ProperCone.socEigenMin (g y) = 0 := hvanish y (hball hy_ball)
    have hy_fst : y 0 = (xSeq k) 0 := by simp [y]
    have hy_snd2 : y 2 = t := by simp [y, xSeq]
    have heig_val : ProperCone.socEigenMin (g y) = (xSeq k) 0 - √((xSeq k) 0 ^ 2 + t ^ 2) := by
      simp only [g, add_zero, ce1Map_eigenMin_apply, hy_fst, hy_snd2]
    rw [heig_val, sub_eq_zero] at heig0
    have hsq := congrArg (· ^ 2) heig0
    rw [Real.sq_sqrt (by positivity)] at hsq
    have ht2 : t ^ 2 = 0 := by linarith
    exact ht_pos.ne' (sq_eq_zero_iff.mp ht2)

/-- The facial constant rank property for affine second-order cone constraints
$g(x) = A x + b \in \mathcal{Q}_3$ on $\mathbb{R}^3$ is not locally preserved along feasible
points near $\bar x$. -/
theorem fcr_not_locally_preserved :
    ¬ ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
        (b : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) (xBar : EuclideanSpace ℝ (Fin 3)),
        xBar ∈ socFeasibleSet (fun x ↦ A x + b) →
        socHasFCR (fun x ↦ A x + b) xBar →
        ∀ᶠ x in 𝓝 xBar, x ∈ socFeasibleSet (fun x ↦ A x + b) → socHasFCR (fun x ↦ A x + b) x := by
  intro hpres
  obtain ⟨hxBar_feas, hxBar_fcr, hlim, hseq⟩ := fcr_not_locally_preserved_witness
  have hev := hlim.eventually (hpres ce1Map 0 0 hxBar_feas hxBar_fcr)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hev
  exact (hseq k).2 (hk k le_rfl (hseq k).1)

end PropositionNotLocallyPreserved

end Papers.arxiv_2604_00365

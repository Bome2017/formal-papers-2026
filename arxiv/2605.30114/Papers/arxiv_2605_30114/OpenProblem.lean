/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.Defs
public import Papers.arxiv_2605_30114.H2Case
public import Papers.arxiv_2605_30114.RationalCase

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Open Problem and Outer-Factor Negative Route (`arXiv:2605.30114v3`, Section 8)

Formalizes Section 8 ("An open problem") of Thomas Ransford,
*"On the coefficient formula for de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`:

* `CoefficientFormulaProblemAt` and `CoefficientFormulaProblem`: formal statements of
  Problem `\label{Pb:open}`.
* Affirmative instances (`arXiv_R2.tex:1419-1420`):
  `coefficientFormulaProblemAt_of_memDiskHardySpace_two` (from Theorem `\label{T:H2}`) and
  `coefficientFormulaProblemAt_of_isRationalHInfty` (from Theorem `\label{T:rational}`).
* Outerness equivalence (`arXiv_R2.tex:1434-1435`): `isOuterElement_iff_exists_outer_div`
  showing that $b$ is outer iff $\phi = b / a$ is outer in $N^+(\mathbb{D})$.
* Proposition `\label{P:open}` (`proposition_open`, `proposition_open_of_smirnovOuter`,
  `proposition_open_not_problem`, `proposition_open_of_summable_zero`): if $b$ is outer (or
  $\phi$ is outer) and there exists $f \in H^2 \setminus \{0\}$ such that
  $\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n) = 0$ for all $m \ge 0$, then the
  answer to Problem `\label{Pb:open}` is negative for `(a, b)`.

## Main declarations

* `Papers.arxiv_2605_30114.CoefficientFormulaProblemAt`
* `Papers.arxiv_2605_30114.CoefficientFormulaProblem`
* `Papers.arxiv_2605_30114.coefficientFormulaProblemAt_of_memDiskHardySpace_two`
* `Papers.arxiv_2605_30114.coefficientFormulaProblemAt_of_isRationalHInfty`
* `Papers.arxiv_2605_30114.isOuterElement_iff_exists_outer_div`
* `Papers.arxiv_2605_30114.proposition_open`
* `Papers.arxiv_2605_30114.proposition_open_of_smirnovOuter`
* `Papers.arxiv_2605_30114.proposition_open_not_problem`
* `Papers.arxiv_2605_30114.proposition_open_of_summable_zero`

## Source correspondence

* `arXiv_R2.tex` (Section 8):
  - `\label{Pb:open,E:opencond,E:openformula}`: `CoefficientFormulaProblemAt`,
    `CoefficientFormulaProblem`, `coefficientFormulaProblemAt_of_memDiskHardySpace_two`,
    `coefficientFormulaProblemAt_of_isRationalHInfty`.
  - `\label{P:open,E:openzerocond}`: `isOuterElement_iff_exists_outer_div`, `proposition_open`,
    `proposition_open_of_smirnovOuter`, `proposition_open_not_problem`,
    `proposition_open_of_summable_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule
open scoped ComplexConjugate InnerProduct InnerProductSpace

open TauCeti DeBrangesRovnyak

/-! ### 1. Problem `\label{Pb:open}` and Affirmative Regimes -/

/-- Pair-specific statement of **Problem `\label{Pb:open}`** (`arXiv_R2.tex:1407-1417`):
for `(a, b)`, whenever $f \in H^2$ has convergent shifted convolution limits
$s(m) = \sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n)$ with
$\sum_{m \ge 0} |s(m)|^2 < \infty$, it holds that $f \in \mathcal{H}(b)$ and
$\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 + \sum_{m \ge 0} |s(m)|^2$. -/
def CoefficientFormulaProblemAt (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ∀ (f : HardySpace) (s : ℕ → ℂ),
    (∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m (s m)) →
    Summable (fun m : ℕ ↦ ‖s m‖ ^ 2) →
    ∃ F : DeBrangesRovnyakSpace b, DeBrangesRovnyakSpace.toHardy b F = f ∧
      ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) + ∑' m : ℕ, ‖s m‖ ^ 2

/-- Unfolding lemma for `CoefficientFormulaProblemAt`. -/
theorem coefficientFormulaProblemAt_def
    (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    CoefficientFormulaProblemAt a b =
      (∀ (f : HardySpace) (s : ℕ → ℂ),
        (∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m (s m)) →
        Summable (fun m : ℕ ↦ ‖s m‖ ^ 2) →
        ∃ F : DeBrangesRovnyakSpace b, DeBrangesRovnyakSpace.toHardy b F = f ∧
          ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) + ∑' m : ℕ, ‖s m‖ ^ 2) := by rfl

/-- Characterization lemma for `CoefficientFormulaProblemAt`. -/
@[simp] theorem coefficientFormulaProblemAt_iff
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} :
    CoefficientFormulaProblemAt a b ↔
      ∀ (f : HardySpace) (s : ℕ → ℂ),
        (∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m (s m)) →
        Summable (fun m : ℕ ↦ ‖s m‖ ^ 2) →
        ∃ F : DeBrangesRovnyakSpace b, DeBrangesRovnyakSpace.toHardy b F = f ∧
          ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) + ∑' m : ℕ, ‖s m‖ ^ 2 := Iff.rfl

/-- **Problem `\label{Pb:open}`** (`arXiv_R2.tex:1407-1417`): does `CoefficientFormulaProblemAt a b`
hold for every Pythagorean pair `(a, b)`? -/
def CoefficientFormulaProblem : Prop :=
  ∀ a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
    Complex.IsPythagoreanPair a b → CoefficientFormulaProblemAt a b

/-- Unfolding lemma for `CoefficientFormulaProblem`. -/
theorem coefficientFormulaProblem_def :
    CoefficientFormulaProblem =
      (∀ a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
        Complex.IsPythagoreanPair a b → CoefficientFormulaProblemAt a b) := by rfl

/-- Characterization lemma for `CoefficientFormulaProblem`. -/
@[simp] theorem coefficientFormulaProblem_iff :
    CoefficientFormulaProblem ↔
      ∀ a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
        Complex.IsPythagoreanPair a b → CoefficientFormulaProblemAt a b := Iff.rfl

/-- Affirmative case of Problem `\label{Pb:open}` when $\phi = b / a \in H^2(\mathbb{D})$
(`arXiv_R2.tex:1419-1420`, via Theorem `\label{T:H2}`). -/
theorem coefficientFormulaProblemAt_of_memDiskHardySpace_two
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) 2) :
    CoefficientFormulaProblemAt a b := by
  intro f s hs hs_l2
  have hsum_inner : ∀ m : ℕ, Summable fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n) := fun m ↦ by
    refine ((h2_case_abs_summable hab hφ f ↑m).1.congr fun n ↦ ?_).of_norm
    rw [show ((m : ℕ) : ℤ) + ((n : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) by push_cast; rfl,
      hardyCoeff_natCast]
  have hs_eq : ∀ m : ℕ,
      s m = ∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
          hardyBasis.repr f (m + n) := fun m ↦
    (hs m).unique (HasCoeffSeriesLimit.of_summable (hsum_inner m))
  have hcond : Summable fun m : ℕ ↦ ‖∑' n : ℕ,
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n)‖ ^ 2 :=
    hs_l2.congr fun m ↦ by rw [hs_eq m]
  obtain ⟨hmem_iff, hnorm_fn⟩ := h2_case_mem_iff_and_norm_sq hab hφ f
  obtain ⟨F, hF⟩ := hmem_iff.mpr hcond
  refine ⟨F, hF, ?_⟩
  rw [hnorm_fn F hF]
  congr 1
  exact tsum_congr fun m ↦ by rw [hs_eq m]

/-- Affirmative case of Problem `\label{Pb:open}` when $\phi = b / a$ is rational
(`arXiv_R2.tex:1420`, via Theorem `\label{T:rational}` part (i)). -/
theorem coefficientFormulaProblemAt_of_isRationalHInfty
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hrat : Complex.IsRationalHInfty b) :
    CoefficientFormulaProblemAt a b :=
  fun _ _ hs hs_l2 ↦ rational_case_mem_and_norm_sq hab hrat hs hs_l2

/-! ### 2. Outerness Equivalence and Proposition `\label{P:open}` -/

/-- For a Pythagorean pair `(a, b)`, `b` is outer in $H^\infty_b(B(0, 1))$ if and only if
$\phi = b / a$ is a ratio of two outer elements of $H^\infty_b(B(0, 1))$ (`arXiv_R2.tex:1434-1435`).
-/
theorem isOuterElement_iff_exists_outer_div
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    Complex.IsOuterElement b ↔
      ∃ ψ χ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
        Complex.IsOuterElement ψ ∧ Complex.IsOuterElement χ ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          smirnovQuot a b z =
            Complex.evalHInftyDisc ψ z / Complex.evalHInftyDisc χ z := by
  have ha_out : Complex.IsOuterElement a := (Complex.isPythagoreanPair_iff.mp hab).2.2.1
  refine ⟨fun hb ↦ ⟨b, a, hb, ha_out, fun z _ ↦ smirnovQuot_def a b z⟩, ?_⟩
  rintro ⟨ψ, χ, hψ, hχ, hquot⟩
  have hmul : b * χ = a * ψ := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    change b.1 z * χ.1 z = a.1 z * ψ.1 z
    have hq := hquot z.1 z.2
    rw [smirnovQuot_apply, Complex.evalHInftyDisc_def, Complex.evalHInftyDisc_def,
      Complex.evalHInftyDisc_def, Complex.evalHInftyDisc_def,
      Complex.bcfZeroExtend_of_mem b.1 z.2, Complex.bcfZeroExtend_of_mem a.1 z.2,
      Complex.bcfZeroExtend_of_mem ψ.1 z.2, Complex.bcfZeroExtend_of_mem χ.1 z.2] at hq
    exact (div_eq_div_iff (ha_out.apply_ne_zero z) (hχ.apply_ne_zero z)).mp hq |>.trans
      (mul_comm _ _)
  have hout : Complex.IsOuterElement (b * χ) := by
    rw [hmul]
    exact ha_out.mul hψ
  exact Complex.IsOuterElement.of_mul_left hout

private lemma denseRange_analyticToeplitz_of_isOuterElement
    {b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : Complex.IsOuterElement b) :
    DenseRange (analyticToeplitz b) := by
  have hout := (TauCeti.isOuterHardy_iff.mp
    (Complex.isOuterHardy_toeplitz_hInftyBoundaryEquiv_zero_of_isOuterElement hb)).2
  rw [← analyticToeplitz_def] at hout
  have hpow (m : ℕ) : (hardyShift ^ m) ∘L analyticToeplitz b =
      analyticToeplitz b ∘L (hardyShift ^ m) := by
    induction m with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih,
        ← ContinuousLinearMap.comp_assoc, ← analyticToeplitz_hInftyCoord,
        ← analyticToeplitz_mul, mul_comm, analyticToeplitz_mul,
        ContinuousLinearMap.comp_assoc]
  have hle : Submodule.span ℂ (Set.range fun n : ℕ ↦
      (hardyShift ^ n) (analyticToeplitz b (hardyBasis 0))) ≤
      LinearMap.range (analyticToeplitz b).toLinearMap :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨n, rfl⟩
      exact ⟨(hardyShift ^ n) (hardyBasis 0),
        (DFunLike.congr_fun (hpow n) (hardyBasis 0)).symm⟩
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (top_unique (hout ▸ Submodule.topologicalClosure_mono hle))

private lemma injective_adjoint_analyticToeplitz_of_isOuterElement
    {b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : Complex.IsOuterElement b) :
    Function.Injective ((analyticToeplitz b)†) := by
  change Function.Injective
    (((analyticToeplitz b)† : HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace)
  rw [← LinearMap.ker_eq_bot]
  change ((analyticToeplitz b)†).ker = ⊥
  rw [← ContinuousLinearMap.orthogonal_range, ← Submodule.orthogonal_closure,
    (Submodule.dense_iff_topologicalClosure_eq_top
      (s := (analyticToeplitz b).range)).mp (denseRange_analyticToeplitz_of_isOuterElement hb)]
  exact Submodule.top_orthogonal_eq_bot

/-- **Proposition `\label{P:open}` (`arXiv_R2.tex:1432-1442`)**: if `(a, b)` is a Pythagorean pair
with `b` outer and there exists $f \in H^2 \setminus \{0\}$ satisfying
$\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n) = 0$ for every $m \ge 0$, then
`CoefficientFormulaProblemAt a b` fails. -/
theorem proposition_open
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : Complex.IsOuterElement b)
    {f : HardySpace} (hf0 : f ≠ 0)
    (hs0 : ∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m 0) :
    ¬ CoefficientFormulaProblemAt a b := by
  intro hprob
  have hs_l2 : Summable (fun _ : ℕ ↦ ‖(0 : ℂ)‖ ^ 2) := by
    simp [summable_zero]
  obtain ⟨F, hF_eq, hF_norm⟩ := hprob f (fun _ ↦ 0) hs0 hs_l2
  have hF_norm_sq : ‖F‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [hF_norm, norm_sq_eq_tsum_hardyBasis_repr f]
    simp
  obtain ⟨g, htb_ta⟩ := (sarason_tb_ta_iff hab f).mp ⟨F, hF_eq⟩
  obtain ⟨_, F', ⟨hF'_eq, hF'_norm⟩, _⟩ := sarason_tb_ta_unique_norm_sq hab htb_ta
  have hFF' : F = F' := DeBrangesRovnyakSpace.injective_toHardy b (hF_eq.trans hF'_eq.symm)
  have hg_norm : ‖g‖ ^ 2 = 0 := by
    have h1 : ‖F‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by rw [hFF', hF'_norm]
    linarith
  have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hg_norm)
  have htb0 : ((analyticToeplitz b)†) f = ((analyticToeplitz b)†) 0 := by
    rw [htb_ta, hg0, map_zero, map_zero]
  exact hf0 (injective_adjoint_analyticToeplitz_of_isOuterElement hb htb0)

/-- Equivalent Smirnov-outer formulation of Proposition `\label{P:open}` (`arXiv_R2.tex:1435`). -/
theorem proposition_open_of_smirnovOuter
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    {ψ χ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hψ : Complex.IsOuterElement ψ) (hχ : Complex.IsOuterElement χ)
    (hquot : ∀ z ∈ ball (0 : ℂ) 1,
      smirnovQuot a b z = Complex.evalHInftyDisc ψ z / Complex.evalHInftyDisc χ z)
    {f : HardySpace} (hf0 : f ≠ 0)
    (hs0 : ∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m 0) :
    ¬ CoefficientFormulaProblemAt a b :=
  proposition_open hab ((isOuterElement_iff_exists_outer_div hab).mpr ⟨ψ, χ, hψ, hχ, hquot⟩)
    hf0 hs0

/-- Unconditional-`tsum` corollary of Proposition `\label{P:open}`. -/
theorem proposition_open_of_summable_zero
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : Complex.IsOuterElement b)
    {f : HardySpace} (hf0 : f ≠ 0)
    (hsum : ∀ m : ℕ, Summable fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n))
    (hzero : ∀ m : ℕ,
      (∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n)) = 0) :
    ¬ CoefficientFormulaProblemAt a b :=
  proposition_open hab hb hf0 fun m ↦ hzero m ▸ HasCoeffSeriesLimit.of_summable (hsum m)

/-- Global negative consequence of Proposition `\label{P:open}` for Problem `\label{Pb:open}`. -/
theorem proposition_open_not_problem
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : Complex.IsOuterElement b)
    {f : HardySpace} (hf0 : f ≠ 0)
    (hs0 : ∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m 0) :
    ¬ CoefficientFormulaProblem :=
  fun hprob ↦ proposition_open hab hb hf0 hs0 (hprob a b hab)

end Papers.arxiv_2605_30114

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra Mitra, "A
   Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms",
   arXiv:2602.05304 (v2), https://arxiv.org/abs/2602.05304. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Core Definitions for Unified Convergence Analysis of SAG, SAGA, and IAG

Core finite-sum optimization setup, last-visit gradient memory, SAG/SAGA/IAG gradient estimators
and iterates, bounded-staleness event, and shifted-window Lyapunov functional from Feng Zhu,
Robert W. Heath Jr., and Aritra Mitra, *A Short and Unified Convergence Analysis of the SAG, SAGA,
and IAG Algorithms* (`arXiv:2602.05304v2`).

## Main declarations

* `Papers.«arxiv-2602.05304».compositeObj`, `hasFDerivAt_compositeObj`, `gradient_compositeObj`,
  `hasLipschitzGrad_compositeObj`, `two_mul_mu_mul_sub_le_norm_gradient_sq`:
  the finite-sum objective `f(x) = (1 / N) ∑_{i=1}^N f_i(x)`, its Fréchet derivative, gradient,
  `L`-smoothness, and the Polyak–Łojasiewicz gradient-domination inequality for `μ`-strongly convex
  `L`-smooth objectives.
* `Papers.«arxiv-2602.05304».hasVisitedBefore`, `lastVisit`, `storedGrad`:
  prior-visit predicate, most recent visit index `τ_{i,k} < k`, and stored component gradient
  memory (zero-initialized prior to the first visit).
* `Papers.«arxiv-2602.05304».sagGrad`, `sagaGrad`, `iagGrad`, `sagIterate`, `sagaIterate`,
  `iagIterate`, `sagaGrad_uniform_avg_eq_gradient`, `uniform_avg_sagaGrad_eq_gradient`:
  gradient estimators and iterate sequences for SAG, SAGA, and IAG, together with unbiasedness of
  SAGA under uniform component sampling.
* `Papers.«arxiv-2602.05304».GoodStalenessEvent`, `goodStalenessEvent_iff_forall_window`,
  `staleness_le_of_goodStalenessEvent`, `hasVisitedBefore_of_goodStalenessEvent`, `suboptGap`,
  `gradError`, `windowEnergy`, `weightedWindowEnergy`, `lyapunovVal`:
  the bounded-staleness event `𝒢`, suboptimality gap `r_k`, gradient error `e_k`, shifted-window
  energies `U_k`, `W_k`, and Lyapunov function `V_k`.

## Source correspondence

From `camera_ready.tex` (`arXiv:2602.05304v2`):

* Section 1 (Problem (1)): `compositeObj`, `hasFDerivAt_compositeObj`,
  `gradient_compositeObj`, `hasLipschitzGrad_compositeObj`.
* Appendix A (gradient domination): `two_mul_mu_mul_sub_le_norm_gradient_sq`.
* Section 2 (SAG and SAGA updates) and Section 4 (IAG):
  `hasVisitedBefore`, `lastVisit`, `storedGrad`, `sagGrad`, `sagaGrad`, `iagGrad`, `sagIterate`,
  `sagaIterate`, `iagIterate`, `sagaGrad_uniform_avg_eq_gradient`,
  `uniform_avg_sagaGrad_eq_gradient`.
* Section 3.1 (good event `𝒢`), Section 3.3 (Lyapunov functional `V_k`), and Section 4
  (bounded-delay condition): `GoodStalenessEvent`, `goodStalenessEvent_iff_forall_window`,
  `staleness_le_of_goodStalenessEvent`, `hasVisitedBefore_of_goodStalenessEvent`, `suboptGap`,
  `gradError`, `windowEnergy`, `weightedWindowEnergy`, `lyapunovVal`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2602_05304

/-! ### 1. Finite-sum composite objective and smoothness/convexity properties -/

section CompositeObjective

/-- The finite-sum composite objective `f(x) = (1 / N) ∑_{i=1}^N f_i(x)`. -/
def compositeObj {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, f_i i x

/-- Defining function equality for `compositeObj`. -/
theorem compositeObj_def {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    compositeObj f_i = fun x ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f_i i x := rfl

/-- Pointwise evaluation of `compositeObj`. -/
@[simp]
theorem compositeObj_apply {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    compositeObj f_i x = (1 / (N : ℝ)) * ∑ i : Fin N, f_i i x := rfl

/-- When each component `f_i i` has `L`-Lipschitz gradient, `compositeObj f_i` is Fréchet
differentiable everywhere with derivative given by inner product against the average gradient. -/
theorem hasFDerivAt_compositeObj {N d : ℕ} {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (compositeObj f_i)
      (innerSL ℝ ((1 / (N : ℝ)) • ∑ i : Fin N, gradient (f_i i) x)) x := by
  have hsum : HasFDerivAt (∑ i : Fin N, f_i i)
      (∑ i : Fin N, innerSL ℝ (gradient (f_i i) x)) x :=
    HasFDerivAt.sum fun i _ ↦ (hf i).hasFDerivAt x
  have hsmul := hsum.const_smul (1 / (N : ℝ))
  have heq : (1 / (N : ℝ)) • ∑ i : Fin N, innerSL ℝ (gradient (f_i i) x) =
      innerSL ℝ ((1 / (N : ℝ)) • ∑ i : Fin N, gradient (f_i i) x) := by
    rw [map_smul, map_sum]
  rw [heq] at hsmul
  convert hsmul using 1
  ext y
  simp

/-- The gradient of `compositeObj f_i` at `x` equals `(1 / N) • ∑ i, gradient (f_i i) x`
whenever each component has `L`-Lipschitz gradient. -/
theorem gradient_compositeObj {N d : ℕ} {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (compositeObj f_i) x = (1 / (N : ℝ)) • ∑ i : Fin N, gradient (f_i i) x := by
  have hd := hasFDerivAt_compositeObj hf x
  have hsymm : (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (innerSL ℝ ((1 / (N : ℝ)) • ∑ i : Fin N, gradient (f_i i) x)) =
      (1 / (N : ℝ)) • ∑ i : Fin N, gradient (f_i i) x :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _
  have hgrad : HasGradientAt (compositeObj f_i)
      ((1 / (N : ℝ)) • ∑ i : Fin N, gradient (f_i i) x) x := by
    rwa [hasFDerivAt_iff_hasGradientAt, hsymm] at hd
  exact hgrad.gradient

/-- If every component `f_i i` has `L`-Lipschitz gradient and `N ≠ 0`, then `compositeObj f_i`
also has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_compositeObj {N d : ℕ} [NeZero N] {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i))) :
    TauCeti.HasLipschitzGrad L (compositeObj f_i) (gradient (compositeObj f_i)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  refine ⟨(hf 0).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_compositeObj hf x]
    exact hasFDerivAt_compositeObj hf x
  · rw [gradient_compositeObj hf x, gradient_compositeObj hf y, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN_pos.le)]
    have hsum_le : ‖∑ i : Fin N, (gradient (f_i i) x - gradient (f_i i) y)‖ ≤
        ∑ i : Fin N, L * ‖x - y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hf i).lipschitz x y)
    calc
      1 / (N : ℝ) * ‖∑ i : Fin N, (gradient (f_i i) x - gradient (f_i i) y)‖ ≤
          1 / (N : ℝ) * ∑ i : Fin N, L * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hN_pos.le)
      _ = 1 / (N : ℝ) * ((N : ℝ) * (L * ‖x - y‖)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = L * ‖x - y‖ := by
        rw [one_div, inv_mul_cancel_left₀ hN_pos.ne']

/-- Gradient domination (Polyak–Łojasiewicz inequality) for a `μ`-strongly convex, `L`-smooth
function `f` with global minimizer `xStar`: `2 * μ * (f y - f xStar) ≤ ‖gradient f y‖ ^ 2`. -/
theorem two_mul_mu_mul_sub_le_norm_gradient_sq {d : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ xStar) (y : EuclideanSpace ℝ (Fin d)) :
    2 * μ * (f y - f xStar) ≤ ‖gradient f y‖ ^ 2 := by
  have hlower : μ / 2 * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
    have htan := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) y
    rw [hsmooth.grad_eq_zero_of_isMin hmin, inner_zero_left, add_zero] at htan
    linarith
  have hupper : f y - f xStar ≤ ‖gradient f y‖ * ‖y - xStar‖ - μ / 2 * ‖y - xStar‖ ^ 2 := by
    have htan := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) xStar
    have hcs : ⟪gradient f y, y - xStar⟫ ≤ ‖gradient f y‖ * ‖y - xStar‖ :=
      real_inner_le_norm (gradient f y) (y - xStar)
    have hneg : ⟪gradient f y, xStar - y⟫ = -⟪gradient f y, y - xStar⟫ := by
      rw [show xStar - y = -(y - xStar) by abel, inner_neg_right]
    rw [hneg, norm_sub_rev] at htan
    linarith
  have hprod : μ * ‖y - xStar‖ ^ 2 ≤ ‖gradient f y‖ * ‖y - xStar‖ := by linarith
  have hlin : μ * ‖y - xStar‖ ≤ ‖gradient f y‖ := by
    rcases (norm_nonneg (y - xStar)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by linarith [show μ * ‖y - xStar‖ ^ 2 =
        (μ * ‖y - xStar‖) * ‖y - xStar‖ by ring]) hpos
  have hsq : 0 ≤ (‖gradient f y‖ - μ * ‖y - xStar‖) ^ 2 := sq_nonneg _
  nlinarith [hlin]

end CompositeObjective

/-! ### 2. Last-visit index and stored component gradient memory -/

section LastVisitAndMemory

/-- Predicate asserting that component `i` has been sampled strictly before iteration `k`. -/
def hasVisitedBefore {N : ℕ} (seq : ℕ → Fin N) (i : Fin N) (k : ℕ) : Prop :=
  ∃ s < k, seq s = i

/-- No component has been visited strictly before iteration `0`. -/
@[simp]
theorem hasVisitedBefore_zero {N : ℕ} (seq : ℕ → Fin N) (i : Fin N) :
    ¬ hasVisitedBefore seq i 0 := by
  rintro ⟨s, hs, _⟩
  exact Nat.not_lt_zero s hs

/-- Component `i` has been visited before `k + 1` iff `seq k = i` or `i` was visited before `k`. -/
@[simp]
theorem hasVisitedBefore_succ {N : ℕ} (seq : ℕ → Fin N) (i : Fin N) (k : ℕ) :
    hasVisitedBefore seq i (k + 1) ↔ seq k = i ∨ hasVisitedBefore seq i k := by
  constructor
  · rintro ⟨s, hs, hsi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | rfl
    · exact Or.inr ⟨s, hlt, hsi⟩
    · exact Or.inl hsi
  · rintro (hk | ⟨s, hs, hsi⟩)
    · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · exact ⟨s, Nat.lt_succ_of_lt hs, hsi⟩

/-- The most recent iteration `τ_{i,k} < k` at which component `i` was visited, or `0` if `i`
has not been visited prior to iteration `k`. -/
def lastVisit {N : ℕ} (seq : ℕ → Fin N) (i : Fin N) (k : ℕ) : ℕ :=
  if _h : ∃ s < k, seq s = i then
    Finset.sup (Finset.filter (fun s ↦ seq s = i) (Finset.range k)) id
  else 0

/-- At iteration `0`, `lastVisit seq i 0 = 0`. -/
@[simp]
theorem lastVisit_zero {N : ℕ} (seq : ℕ → Fin N) (i : Fin N) :
    lastVisit seq i 0 = 0 := by
  simp [lastVisit]

/-- If component `i` has not been visited before iteration `k`, then `lastVisit seq i k = 0`. -/
theorem lastVisit_eq_zero_of_not_hasVisitedBefore {N : ℕ} {seq : ℕ → Fin N} {i : Fin N} {k : ℕ}
    (h : ¬ hasVisitedBefore seq i k) :
    lastVisit seq i k = 0 :=
  dite_eq_right_iff.2 fun hex ↦ False.elim (h hex)

/-- Whenever `0 < k`, the last-visit index satisfies `lastVisit seq i k < k`. -/
theorem lastVisit_lt {N : ℕ} (seq : ℕ → Fin N) (i : Fin N) {k : ℕ} (hk : 0 < k) :
    lastVisit seq i k < k := by
  unfold lastVisit
  split_ifs with h
  · rw [Finset.sup_lt_iff hk]
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    exact hs.1
  · exact hk

/-- If component `i` has been visited before iteration `k`, then `seq (lastVisit seq i k) = i`. -/
theorem seq_lastVisit_eq {N : ℕ} {seq : ℕ → Fin N} {i : Fin N} {k : ℕ}
    (h : hasVisitedBefore seq i k) :
    seq (lastVisit seq i k) = i := by
  have hdef : lastVisit seq i k =
      Finset.sup (Finset.filter (fun s ↦ seq s = i) (Finset.range k)) id :=
    dite_eq_left_iff.2 fun hno ↦ False.elim (hno h)
  rw [hdef]
  have hS_ne : (Finset.filter (fun s ↦ seq s = i) (Finset.range k)).Nonempty := by
    rcases h with ⟨s, hsk, hsi⟩
    exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hsk, hsi⟩⟩
  have hmem : (Finset.filter (fun s ↦ seq s = i) (Finset.range k)).sup id ∈
      Finset.filter (fun s ↦ seq s = i) (Finset.range k) := by
    generalize Finset.filter (fun s ↦ seq s = i) (Finset.range k) = S at hS_ne ⊢
    induction S using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hS_ne)
    | @insert a s ha ih =>
      rw [Finset.sup_insert]
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simp
      · rcases le_total (id a) (s.sup id) with hle | hle
        · rw [sup_eq_right.2 hle]
          exact Finset.mem_insert_of_mem (ih hs_ne)
        · rw [sup_eq_left.2 hle]
          exact Finset.mem_insert_self a s
  exact (Finset.mem_filter.1 hmem).2

/-- Any visit `s < k` to component `i` satisfies `s ≤ lastVisit seq i k`. -/
theorem le_lastVisit_of_lt {N : ℕ} {seq : ℕ → Fin N} {i : Fin N} {s k : ℕ}
    (hsk : s < k) (hsi : seq s = i) :
    s ≤ lastVisit seq i k := by
  have hdef : lastVisit seq i k =
      Finset.sup (Finset.filter (fun t ↦ seq t = i) (Finset.range k)) id :=
    dite_eq_left_iff.2 fun hno ↦ False.elim (hno ⟨s, hsk, hsi⟩)
  rw [hdef]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 hsk, hsi⟩)

/-- If component `i` is sampled at iteration `k`, then `lastVisit seq i (k + 1) = k`. -/
theorem lastVisit_succ_eq_self {N : ℕ} {seq : ℕ → Fin N} {i : Fin N} {k : ℕ}
    (hk : seq k = i) :
    lastVisit seq i (k + 1) = k :=
  le_antisymm
    (Nat.lt_succ_iff.1 (lastVisit_lt seq i (Nat.succ_pos k)))
    (le_lastVisit_of_lt (Nat.lt_succ_self k) hk)

/-- If component `i` is not sampled at iteration `k`, then `lastVisit seq i (k + 1)` equals
`lastVisit seq i k`. -/
theorem lastVisit_succ_of_ne {N : ℕ} {seq : ℕ → Fin N} {i : Fin N} {k : ℕ}
    (hk : seq k ≠ i) :
    lastVisit seq i (k + 1) = lastVisit seq i k := by
  have hfilt : Finset.filter (fun s ↦ seq s = i) (Finset.range (k + 1)) =
      Finset.filter (fun s ↦ seq s = i) (Finset.range k) := by
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right_iff.2 fun h ↦ absurd h hk]
  have hvis : (∃ s < k + 1, seq s = i) ↔ (∃ s < k, seq s = i) :=
    hasVisitedBefore_succ seq i k |>.trans (or_iff_right hk)
  unfold lastVisit
  by_cases h : ∃ s < k, seq s = i
  · rw [dite_eq_left_iff.2 fun hno ↦ False.elim (hno (hvis.2 h)),
      dite_eq_left_iff.2 fun hno ↦ False.elim (hno h), hfilt]
  · rw [dite_eq_right_iff.2 fun hx ↦ absurd (hvis.1 hx) h,
      dite_eq_right_iff.2 fun hx ↦ absurd hx h]

/-- Stored component gradient in memory at iteration `k`: `∇ f_i(x_{τ_{i,k}})` if `i` has been
visited prior to `k`, and `0` otherwise. -/
def storedGrad {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hasVisitedBefore seq i k then gradient (f_i i) (x (lastVisit seq i k)) else 0

/-- At iteration `0`, every stored component gradient is `0`. -/
@[simp]
theorem storedGrad_zero {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    storedGrad f_i seq x i 0 = 0 := by
  unfold storedGrad
  classical
  simp

/-- When component `i` has been visited before `k`, `storedGrad` equals
`gradient (f_i i) (x (lastVisit seq i k))`. -/
theorem storedGrad_of_hasVisitedBefore {N d : ℕ}
    (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) {i : Fin N} {k : ℕ}
    (h : hasVisitedBefore seq i k) :
    storedGrad f_i seq x i k = gradient (f_i i) (x (lastVisit seq i k)) := by
  unfold storedGrad
  classical
  exact ite_eq_left_iff.2 fun hno ↦ False.elim (hno h)

/-- When component `i` has not been visited before `k`, `storedGrad` equals `0`. -/
theorem storedGrad_of_not_hasVisitedBefore {N d : ℕ}
    (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) {i : Fin N} {k : ℕ}
    (h : ¬ hasVisitedBefore seq i k) :
    storedGrad f_i seq x i k = 0 := by
  unfold storedGrad
  classical
  exact ite_eq_right_iff.2 fun hyes ↦ False.elim (h hyes)

end LastVisitAndMemory

/-! ### 3. SAG, SAGA, and IAG gradient estimators and iterates -/

section EstimatorsAndIterates

/-- The SAG gradient estimator `g_k^{SAG}` at iteration `k`. -/
def sagGrad {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, storedGrad f_i seq x i k +
    (1 / (N : ℝ)) • (gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k)

/-- Alternative form of `sagGrad` as the average of the freshly evaluated gradient at `seq k`
and the stored gradients for all `i ≠ seq k`. -/
theorem sagGrad_eq_average {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sagGrad f_i seq x k =
      (1 / (N : ℝ)) • (gradient (f_i (seq k)) (x k) +
        ∑ i ∈ Finset.univ.erase (seq k), storedGrad f_i seq x i k) := by
  unfold sagGrad
  have hsplit : ∑ i : Fin N, storedGrad f_i seq x i k =
      storedGrad f_i seq x (seq k) k +
        ∑ i ∈ Finset.univ.erase (seq k), storedGrad f_i seq x i k :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (seq k))).symm
  rw [hsplit, ← smul_add]
  congr 1
  abel

/-- The SAGA bias-corrected gradient estimator `g_k^{SAGA}` at iteration `k`. -/
def sagaGrad {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, storedGrad f_i seq x i k +
    (gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k)

/-- Defining equation for `sagaGrad`. -/
theorem sagaGrad_def {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sagaGrad f_i seq x k =
      (1 / (N : ℝ)) • ∑ i : Fin N, storedGrad f_i seq x i k +
        (gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k) := rfl

/-- Uniform average of the SAGA estimator over `idx : Fin N` equals the full gradient
`gradient (compositeObj f_i) (x k)` (unbiasedness of SAGA). -/
theorem sagaGrad_uniform_avg_eq_gradient {N d : ℕ} [NeZero N] {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (1 / (N : ℝ)) • ∑ idx : Fin N,
      ((1 / (N : ℝ)) • ∑ i : Fin N, storedGrad f_i seq x i k +
        (gradient (f_i idx) (x k) - storedGrad f_i seq x idx k)) =
      gradient (compositeObj f_i) (x k) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set S : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, storedGrad f_i seq x i k
  have hsum : ∑ idx : Fin N,
      ((1 / (N : ℝ)) • S + (gradient (f_i idx) (x k) - storedGrad f_i seq x idx k)) =
      ∑ idx : Fin N, gradient (f_i idx) (x k) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, S]
    rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_one_div_cancel hN_ne, one_smul,
      add_sub_cancel]
  rw [hsum, gradient_compositeObj hf (x k)]

/-- Uniform average of `sagaGrad` over `idx : Fin N` at step `k` (via `Function.update seq k idx`)
equals the full gradient `gradient (compositeObj f_i) (x k)`. -/
theorem uniform_avg_sagaGrad_eq_gradient {N d : ℕ} [NeZero N] {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (1 / (N : ℝ)) • ∑ idx : Fin N, sagaGrad f_i (Function.update seq k idx) x k =
      gradient (compositeObj f_i) (x k) := by
  have hvis_iff : ∀ idx i : Fin N,
      hasVisitedBefore (Function.update seq k idx) i k ↔ hasVisitedBefore seq i k := by
    intro idx i
    refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
    rw [Function.update_of_ne (Nat.ne_of_lt hs)]
  have hlv : ∀ idx i : Fin N,
      lastVisit (Function.update seq k idx) i k = lastVisit seq i k := by
    intro idx i
    have hfilt : Finset.filter (fun s ↦ Function.update seq k idx s = i) (Finset.range k) =
        Finset.filter (fun s ↦ seq s = i) (Finset.range k) := by
      refine Finset.filter_congr fun s hs ↦ ?_
      rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 hs))]
    by_cases h : hasVisitedBefore seq i k
    · have h' : hasVisitedBefore (Function.update seq k idx) i k := (hvis_iff idx i).2 h
      have h1 : lastVisit (Function.update seq k idx) i k =
          Finset.sup (Finset.filter (fun s ↦ Function.update seq k idx s = i)
            (Finset.range k)) id :=
        dite_eq_left_iff.2 fun hno ↦ False.elim (hno h')
      have h2 : lastVisit seq i k =
          Finset.sup (Finset.filter (fun s ↦ seq s = i) (Finset.range k)) id :=
        dite_eq_left_iff.2 fun hno ↦ False.elim (hno h)
      rw [h1, h2, hfilt]
    · rw [lastVisit_eq_zero_of_not_hasVisitedBefore (mt (hvis_iff idx i).1 h),
        lastVisit_eq_zero_of_not_hasVisitedBefore h]
  have hstored : ∀ idx i : Fin N,
      storedGrad f_i (Function.update seq k idx) x i k = storedGrad f_i seq x i k := by
    intro idx i
    by_cases h : hasVisitedBefore seq i k
    · rw [storedGrad_of_hasVisitedBefore _ _ _ ((hvis_iff idx i).2 h),
        storedGrad_of_hasVisitedBefore _ _ _ h, hlv idx i]
    · rw [storedGrad_of_not_hasVisitedBefore _ _ _ (mt (hvis_iff idx i).1 h),
        storedGrad_of_not_hasVisitedBefore _ _ _ h]
  have hsaga : ∀ idx : Fin N,
      sagaGrad f_i (Function.update seq k idx) x k =
        (1 / (N : ℝ)) • ∑ i : Fin N, storedGrad f_i seq x i k +
          (gradient (f_i idx) (x k) - storedGrad f_i seq x idx k) := by
    intro idx
    rw [sagaGrad_def, Function.update_self]
    simp_rw [hstored idx]
  simp_rw [hsaga]
  exact sagaGrad_uniform_avg_eq_gradient hf seq x k

/-- The IAG gradient estimator `g_k^{IAG}` at iteration `k` (algebraically identical to `sagGrad`
under a deterministic component schedule). -/
def iagGrad {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  sagGrad f_i seq x k

/-- Defining identity `iagGrad = sagGrad`. -/
theorem iagGrad_eq_sagGrad {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    iagGrad f_i seq x k = sagGrad f_i seq x k := rfl

/-- Prefix trajectory table of length `k` generated by a causal one-step update `step` from `0`. -/
def iterPrefix {E : Type*} [Zero E] (step : (ℕ → E) → ℕ → E) : ℕ → ℕ → E
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let prev := iterPrefix step k
    fun j ↦ if j ≤ k then prev j else step prev k

/-- Sequence generated by a causal one-step update `step` initialized at `0`. -/
def iterSeq {E : Type*} [Zero E] (step : (ℕ → E) → ℕ → E) (k : ℕ) : E :=
  iterPrefix step k k

private theorem iterPrefix_agree {E : Type*} [Zero E] (step : (ℕ → E) → ℕ → E)
    {j k : ℕ} (hjk : j ≤ k) :
    iterPrefix step k j = iterSeq step j := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.le_zero.1 hjk
    subst hj
    rfl
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hjk) with hlt | rfl
    · have hle : j ≤ k := Nat.lt_succ_iff.1 hlt
      simp only [iterPrefix, hle, ↓reduceIte]
      exact ih hle
    · rfl

private theorem iterSeq_succ_of_causal {E : Type*} [Zero E] {step : (ℕ → E) → ℕ → E}
    (hcausal : ∀ x y k, (∀ j ≤ k, x j = y j) → step x k = step y k) (k : ℕ) :
    iterSeq step (k + 1) = step (iterSeq step) k := by
  have h1 : iterSeq step (k + 1) = step (iterPrefix step k) k := by
    simp [iterSeq, iterPrefix]
  rw [h1]
  exact hcausal _ _ k fun j hj ↦ iterPrefix_agree step hj

private theorem storedGrad_causal {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) {x y : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hxy : ∀ j ≤ k, x j = y j) (i : Fin N) :
    storedGrad f_i seq x i k = storedGrad f_i seq y i k := by
  by_cases h : hasVisitedBefore seq i k
  · rw [storedGrad_of_hasVisitedBefore _ _ _ h, storedGrad_of_hasVisitedBefore _ _ _ h]
    rcases h with ⟨s, hsk, _⟩
    rw [hxy _ (lastVisit_lt seq i (Nat.zero_lt_of_lt hsk)).le]
  · rw [storedGrad_of_not_hasVisitedBefore _ _ _ h, storedGrad_of_not_hasVisitedBefore _ _ _ h]

/-- Iterate sequence generated by SAG with stepsize `α` initialized at `x_0 = 0`. -/
def sagIterate {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  iterSeq (fun x m ↦ x m - α • sagGrad f_i seq x m) k

/-- Initial iterate `sagIterate f_i seq α 0 = 0`. -/
@[simp]
theorem sagIterate_zero {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) :
    sagIterate f_i seq α 0 = 0 := rfl

/-- Recursive step of `sagIterate`. -/
@[simp]
theorem sagIterate_succ {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) :
    sagIterate f_i seq α (k + 1) =
      sagIterate f_i seq α k - α • sagGrad f_i seq (sagIterate f_i seq α) k := by
  refine iterSeq_succ_of_causal (fun x y m hxy ↦ ?_) k
  simp only [sagGrad, hxy m le_rfl, storedGrad_causal f_i seq hxy]

/-- Iterate sequence generated by SAGA with stepsize `α` initialized at `x_0 = 0`. -/
def sagaIterate {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  iterSeq (fun x m ↦ x m - α • sagaGrad f_i seq x m) k

/-- Initial iterate `sagaIterate f_i seq α 0 = 0`. -/
@[simp]
theorem sagaIterate_zero {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) :
    sagaIterate f_i seq α 0 = 0 := rfl

/-- Recursive step of `sagaIterate`. -/
@[simp]
theorem sagaIterate_succ {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) :
    sagaIterate f_i seq α (k + 1) =
      sagaIterate f_i seq α k - α • sagaGrad f_i seq (sagaIterate f_i seq α) k := by
  refine iterSeq_succ_of_causal (fun x y m hxy ↦ ?_) k
  simp only [sagaGrad, hxy m le_rfl, storedGrad_causal f_i seq hxy]

/-- Iterate sequence generated by IAG with stepsize `α` initialized at `x_0 = 0`. -/
def iagIterate {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  iterSeq (fun x m ↦ x m - α • iagGrad f_i seq x m) k

/-- Initial iterate `iagIterate f_i seq α 0 = 0`. -/
@[simp]
theorem iagIterate_zero {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) :
    iagIterate f_i seq α 0 = 0 := rfl

/-- Recursive step of `iagIterate`. -/
@[simp]
theorem iagIterate_succ {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) :
    iagIterate f_i seq α (k + 1) =
      iagIterate f_i seq α k - α • iagGrad f_i seq (iagIterate f_i seq α) k := by
  refine iterSeq_succ_of_causal (fun x y m hxy ↦ ?_) k
  simp only [iagGrad, sagGrad, hxy m le_rfl, storedGrad_causal f_i seq hxy]

/-- Pointwise agreement between `iagIterate` and `sagIterate` on any component sequence `seq`. -/
theorem iagIterate_eq_sagIterate {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (seq : ℕ → Fin N) (α : ℝ) (k : ℕ) :
    iagIterate f_i seq α k = sagIterate f_i seq α k := rfl

end EstimatorsAndIterates

/-! ### 4. Bounded-staleness event, error quantities, and Lyapunov functional -/

section StalenessAndLyapunov

/-- The bounded-staleness event `𝒢`: for every component `i : Fin N` and every iteration
`τ ≤ k ≤ K - 1`, component `i` is visited at least once in `Finset.Ico (k - τ) k` (so every
component has been visited prior to step `k` and has staleness `k - lastVisit seq i k ≤ τ`). -/
def GoodStalenessEvent {N : ℕ} (K τ : ℕ) (seq : ℕ → Fin N) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, τ ≤ k → k ≤ K - 1 →
    ∃ s ∈ Finset.Ico (k - τ) k, seq s = i

/-- Defining equation for `GoodStalenessEvent`. -/
theorem GoodStalenessEvent_def {N : ℕ} (K τ : ℕ) (seq : ℕ → Fin N) :
    GoodStalenessEvent K τ seq ↔
      ∀ i : Fin N, ∀ k : ℕ, τ ≤ k → k ≤ K - 1 →
        ∃ s ∈ Finset.Ico (k - τ) k, seq s = i := Iff.rfl

/-- Equivalence between `GoodStalenessEvent K τ seq` and `τ`-window coverage. -/
theorem goodStalenessEvent_iff_forall_window {N K τ : ℕ} {seq : ℕ → Fin N} :
    GoodStalenessEvent K τ seq ↔
      ∀ i : Fin N, ∀ k : ℕ, τ ≤ k → k ≤ K - 1 →
        ∃ s ∈ Finset.Ico (k - τ) k, seq s = i := Iff.rfl

/-- On `GoodStalenessEvent K τ seq`, the staleness `k - lastVisit seq i k` is at most `τ` for
every component `i` and every step `0 ≤ k ≤ K - 1`. -/
theorem staleness_le_of_goodStalenessEvent {N K τ : ℕ} {seq : ℕ → Fin N}
    (hG : GoodStalenessEvent K τ seq) (i : Fin N) {k : ℕ} (hkK : k ≤ K - 1) :
    k - lastVisit seq i k ≤ τ := by
  rcases lt_or_ge k τ with hkτ | hτk
  · omega
  · rcases hG i k hτk hkK with ⟨s, hsIco, hsi⟩
    rw [Finset.mem_Ico] at hsIco
    have hslv : s ≤ lastVisit seq i k := le_lastVisit_of_lt hsIco.2 hsi
    omega

/-- On `GoodStalenessEvent K τ seq`, every component `i` has been visited before step `k`
whenever `τ ≤ k ≤ K - 1`. -/
theorem hasVisitedBefore_of_goodStalenessEvent {N K τ : ℕ} {seq : ℕ → Fin N}
    (hG : GoodStalenessEvent K τ seq) {i : Fin N} {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    hasVisitedBefore seq i k := by
  rcases hG i k hτk hkK with ⟨s, hsIco, hsi⟩
  rw [Finset.mem_Ico] at hsIco
  exact ⟨s, hsIco.2, hsi⟩

/-- Function suboptimality gap `r_k = f(x) - f(x^*)`. -/
def suboptGap {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  compositeObj f_i x - compositeObj f_i xStar

/-- Defining equation for `suboptGap`. -/
theorem suboptGap_def {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    suboptGap f_i xStar x = compositeObj f_i x - compositeObj f_i xStar := rfl

/-- Pointwise evaluation of `suboptGap`. -/
@[simp]
theorem suboptGap_apply {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    suboptGap f_i xStar x = compositeObj f_i x - compositeObj f_i xStar := rfl

/-- Gradient estimation error `e_k = g - ∇ f(x)`. -/
def gradError {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  g - gradient (compositeObj f_i) x

/-- Defining equation for `gradError`. -/
theorem gradError_def {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) :
    gradError f_i x g = g - gradient (compositeObj f_i) x := rfl

/-- Pointwise evaluation of `gradError`. -/
@[simp]
theorem gradError_apply {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) :
    gradError f_i x g = g - gradient (compositeObj f_i) x := rfl

/-- Unweighted window energy `U_k = ∑_{j=1}^τ ‖g_{k-j}‖^2`. -/
def windowEnergy {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ ^ 2

/-- Defining equation for `windowEnergy`. -/
theorem windowEnergy_def {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    windowEnergy g_seq τ k = ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ ^ 2 := rfl

/-- Pointwise evaluation of `windowEnergy`. -/
@[simp]
theorem windowEnergy_apply {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    windowEnergy g_seq τ k = ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ ^ 2 := rfl

/-- Nonnegativity of `windowEnergy`. -/
theorem windowEnergy_nonneg {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    0 ≤ windowEnergy g_seq τ k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Shifted-window energy `W_k = ∑_{j=1}^τ (τ - j + 1) ‖g_{k-j}‖^2`. -/
def weightedWindowEnergy {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 τ, ((τ - j + 1 : ℕ) : ℝ) * ‖g_seq (k - j)‖ ^ 2

/-- Defining equation for `weightedWindowEnergy`. -/
theorem weightedWindowEnergy_def {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    weightedWindowEnergy g_seq τ k =
      ∑ j ∈ Finset.Icc 1 τ, ((τ - j + 1 : ℕ) : ℝ) * ‖g_seq (k - j)‖ ^ 2 := rfl

/-- Pointwise evaluation of `weightedWindowEnergy`. -/
@[simp]
theorem weightedWindowEnergy_apply {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    weightedWindowEnergy g_seq τ k =
      ∑ j ∈ Finset.Icc 1 τ, ((τ - j + 1 : ℕ) : ℝ) * ‖g_seq (k - j)‖ ^ 2 := rfl

/-- Nonnegativity of `weightedWindowEnergy`. -/
theorem weightedWindowEnergy_nonneg {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    0 ≤ weightedWindowEnergy g_seq τ k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Shifted-window Lyapunov functional `V_k = f(x_k) - f(x^*) + L α^2 W_k`. -/
def lyapunovVal {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L α : ℝ)
    (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  suboptGap f_i xStar (x k) + L * α ^ 2 * weightedWindowEnergy g_seq τ k

/-- Defining equation for `lyapunovVal`. -/
theorem lyapunovVal_def {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L α : ℝ)
    (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lyapunovVal f_i xStar L α g_seq τ x k =
      suboptGap f_i xStar (x k) + L * α ^ 2 * weightedWindowEnergy g_seq τ k := rfl

/-- Pointwise evaluation of `lyapunovVal`. -/
@[simp]
theorem lyapunovVal_apply {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (L α : ℝ)
    (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lyapunovVal f_i xStar L α g_seq τ x k =
      suboptGap f_i xStar (x k) + L * α ^ 2 * weightedWindowEnergy g_seq τ k := rfl

/-- When `0 ≤ L`, the suboptimality gap is bounded above by the Lyapunov functional `V_k`. -/
theorem suboptGap_le_lyapunovVal {N d : ℕ} (f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) (α : ℝ)
    (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    suboptGap f_i xStar (x k) ≤ lyapunovVal f_i xStar L α g_seq τ x k :=
  le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hL (sq_nonneg α)) (weightedWindowEnergy_nonneg g_seq τ k))

end StalenessAndLyapunov

end Papers.arxiv_2602_05304

end

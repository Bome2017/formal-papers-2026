module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21470.GeneralConvexity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Projected PPI-SVRG++ and Repaired General-Convex Convergence

Provides the Euclidean-ball-projected variant of Algorithm 2 (`PPI-SVRG++`) repairing the missing
bounded-domain projection in Theorem 5.5 (`\label{thm:convergence_ppi_plus}`, Appendix B) of
`arXiv:2601.21470v1` when the PPI snapshot
estimation bias $\epsilon_{\mathrm{bias}} > 0$.

As documented in `Papers/arxiv_2601_21470/README.md` (`## Formalization Notes`) and proved in
`Papers/arxiv_2601_21470/Counterexamples.lean` (`exists_unconstrained_ppiSvrgPlus_diverges`),
unconstrained Algorithm 2 diverges linearly in $T$ when $\epsilon_{\mathrm{bias}} > 0$. Projecting
each inner step onto an arbitrary fixed closed Euclidean ball $\overline{B}(c, D/2)$ of diameter
$D \ge 0$ containing $\theta_\star$ and $\theta_0$ via `TauCeti.projClosedBall c (D / 2)` keeps
all iterates and averaged snapshots inside $\overline{B}(c, D/2)$ (so
$\|\theta - \theta_\star\|_2 \le D$ without depending on the unknown optimum $\theta_\star$),
preserves nonexpansiveness toward $\theta_\star$, and yields the exact $O(1/T) +
C(\eta \sigma_{\mathrm{PPI}}^2 + D \epsilon_{\mathrm{bias}})$ bound of Theorem 5.5 under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_21470.ppiSvrgPlusProjStep`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjPath`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjSnap`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjNextStart`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjState`: closed-ball-projected Algorithm 2 dynamics on
  `Metric.closedBall c (D / 2)` (independent of $\theta_\star$).
* `Papers.arxiv_2601_21470.ppiSvrgPlusProjExpDistSq`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjExpGap`: exact multi-epoch expected boundary squared
  distance and averaged-snapshot suboptimality gap.
* `Papers.arxiv_2601_21470.ppiSvrgPlusProj_one_step_descent`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProj_convergence`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProj_convergence_O_inv_T`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProj_convergence_of_condExpFin`: repaired general-convex
  convergence theorems matching `\label{eq:convergence_ppi_plus}` for arbitrary
  $\epsilon_{\mathrm{bias}} \ge 0$.
* `Papers.arxiv_2601_21470.exists_ppiSvrgPlusProj_witness`: concrete non-vacuity witness with
  strictly positive $\sigma_{\mathrm{PPI}}^2 > 0$, strictly positive $\epsilon_{\mathrm{bias}} > 0$
  from a pooled $N + n$ sample, and diameter $D > 0$.

## Source correspondence

From `arXiv:2601.21470`, Section 4.2 (`sections/03_algorithm_general.tex`),
Section 5.2 (`sections/04_theory_general.tex`), and Appendix B (`appendix/A02_proofs_general.tex`):

* Projected repair of Algorithm 2 on $\overline{B}(c, D/2)$:
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjStep`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProjState`.
* Repaired Theorem 5.5:
  `Papers.arxiv_2601_21470.ppiSvrgPlusProj_convergence`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProj_convergence_O_inv_T`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusProj_convergence_of_condExpFin`,
  `Papers.arxiv_2601_21470.exists_ppiSvrgPlusProj_witness`.
-/

public section

noncomputable section

open Finset Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### Closed-ball-projected Algorithm 2 dynamics -/

section ProjectedDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single Euclidean-projected inner step onto the fixed closed ball $\overline{B}(c, D/2)$ of
diameter $D$: $\theta_{t+1} = \Pi_{\overline{B}(c, D/2)}(\theta_t - \eta v_t)$. -/
def ppiSvrgPlusProjStep (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θ θSnap : E) (i : Fin n) : E :=
  TauCeti.projClosedBall c (D / 2) (ppiSvrgStep n gradEll gradG μSnap η θ θSnap i)

/-- Defining formula for `ppiSvrgPlusProjStep`. -/
theorem ppiSvrgPlusProjStep_def (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θ θSnap : E) (i : Fin n) :
    ppiSvrgPlusProjStep n gradEll gradG μSnap η c D θ θSnap i =
      TauCeti.projClosedBall c (D / 2) (ppiSvrgStep n gradEll gradG μSnap η θ θSnap i) := by rfl

/-- Every projected inner step lies in `Metric.closedBall c (D / 2)` for `0 ≤ D`. -/
theorem mem_closedBall_ppiSvrgPlusProjStep {n : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E)
    (η : ℝ) (c : E) {D : ℝ} (hD : 0 ≤ D) (θ θSnap : E) (i : Fin n) :
    ppiSvrgPlusProjStep n gradEll gradG μSnap η c D θ θSnap i ∈ closedBall c (D / 2) :=
  TauCeti.mem_closedBall_projClosedBall (by linarith) _

/-- Nonexpansiveness of the projected inner step toward any point `θStar ∈ closedBall c (D / 2)`:
$\|\Pi_{\overline{B}(c, D/2)}(\theta - \eta v_t) - \theta_\star\|_2^2 \le
\|\theta - \eta v_t - \theta_\star\|_2^2$. -/
theorem norm_ppiSvrgPlusProjStep_sub_sq_le {n : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E)
    (η : ℝ) {c θStar : E} {D : ℝ} (hStar : θStar ∈ closedBall c (D / 2)) (θ θSnap : E)
    (i : Fin n) :
    ‖ppiSvrgPlusProjStep n gradEll gradG μSnap η c D θ θSnap i - θStar‖ ^ 2 ≤
      ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2 :=
  TauCeti.norm_projClosedBall_sub_sq_le c (D / 2) _ hStar

omit [InnerProductSpace ℝ E] in
/-- Diameter bound on `Metric.closedBall c (D / 2)`: any two points in the ball are within
distance `D`. -/
theorem norm_sub_le_of_mem_closedBall_half {c x y : E} {D : ℝ}
    (hx : x ∈ closedBall c (D / 2)) (hy : y ∈ closedBall c (D / 2)) :
    ‖x - y‖ ≤ D := by
  have hx' : ‖x - c‖ ≤ D / 2 := mem_closedBall_iff_norm.1 hx
  have hy' : ‖y - c‖ ≤ D / 2 := mem_closedBall_iff_norm.1 hy
  have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖c - y‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - c) (c - y)
  rw [norm_sub_rev c y] at htri
  linarith

/-- Projected inner-loop trajectory along sampled index path `ω : Fin m → Fin n` on
`Metric.closedBall c (D / 2)`. -/
def ppiSvrgPlusProjPath (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) :
    ∀ {m : ℕ}, (Fin m → Fin n) → Fin (m + 1) → E
  | 0, _, _ => θInit
  | _ + 1, ω, k =>
    Fin.lastCases
      (ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
        (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap (ω ∘ Fin.castSucc)
          (Fin.last _))
        θSnap (ω (Fin.last _)))
      (fun j ↦
        ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap (ω ∘ Fin.castSucc) j)
      k

/-- At step `0`, `ppiSvrgPlusProjPath` equals `θInit`. -/
@[simp, grind =]
theorem ppiSvrgPlusProjPath_zero (n : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin 0 → Fin n) (k : Fin 1) :
    ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω k = θInit := by rfl

/-- Step-`castSucc` recursion for `ppiSvrgPlusProjPath`. -/
@[simp, grind =]
theorem ppiSvrgPlusProjPath_castSucc {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin (m + 1) → Fin n) (j : Fin (m + 1)) :
    ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc j) =
      ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap (ω ∘ Fin.castSucc) j := by
  simp [ppiSvrgPlusProjPath]

/-- Step-`last` recursion for `ppiSvrgPlusProjPath`. -/
@[simp, grind =]
theorem ppiSvrgPlusProjPath_last_succ {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E)
    (η : ℝ) (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin (m + 1) → Fin n) :
    ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.last (m + 1)) =
      ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
        (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap (ω ∘ Fin.castSucc)
          (Fin.last m))
        θSnap (ω (Fin.last m)) := by
  simp [ppiSvrgPlusProjPath]

/-- Every iterate along `ppiSvrgPlusProjPath` stays in `Metric.closedBall c (D / 2)` whenever
`θInit ∈ Metric.closedBall c (D / 2)` and `0 ≤ D`. -/
theorem mem_closedBall_ppiSvrgPlusProjPath {n m : ℕ} (gradEll gradG : Fin n → E → E) (μSnap : E)
    (η : ℝ) {c : E} {D : ℝ} (hD : 0 ≤ D) {θInit : E} (hInit : θInit ∈ closedBall c (D / 2))
    (θSnap : E) (ω : Fin m → Fin n) (k : Fin (m + 1)) :
    ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω k ∈ closedBall c (D / 2) := by
  induction m with
  | zero => exact hInit
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ k
    · rw [ppiSvrgPlusProjPath_last_succ]
      exact mem_closedBall_ppiSvrgPlusProjStep gradEll gradG μSnap η c hD _ _ _
    · intro j
      rw [ppiSvrgPlusProjPath_castSucc]
      exact ih (ω ∘ Fin.castSucc) j

/-- Projected epoch-averaged snapshot
$\tilde\theta_s = \frac{1}{m}\sum_{t=0}^{m-1} \theta_t^s$. -/
def ppiSvrgPlusProjSnap (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin m → Fin n) : E :=
  (m : ℝ)⁻¹ • ∑ τ : Fin m,
    ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc τ)

/-- Defining formula for `ppiSvrgPlusProjSnap`. -/
theorem ppiSvrgPlusProjSnap_def (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin m → Fin n) :
    ppiSvrgPlusProjSnap n m gradEll gradG μSnap η c D θInit θSnap ω =
      (m : ℝ)⁻¹ • ∑ τ : Fin m,
        ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc τ) := by rfl

/-- Next-epoch starting iterate $\theta_0^{s+1} = \theta_m^s$ of projected Algorithm 2. -/
def ppiSvrgPlusProjNextStart (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin m → Fin n) : E :=
  ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.last m)

/-- Defining formula for `ppiSvrgPlusProjNextStart`. -/
theorem ppiSvrgPlusProjNextStart_def (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (c : E) (D : ℝ) (θInit θSnap : E) (ω : Fin m → Fin n) :
    ppiSvrgPlusProjNextStart n m gradEll gradG μSnap η c D θInit θSnap ω =
      ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.last m) := by rfl

/-- By convexity of `Metric.closedBall c (D / 2)`, the epoch-averaged snapshot
`ppiSvrgPlusProjSnap` lies in `Metric.closedBall c (D / 2)` whenever `0 < m`, `0 ≤ D`, and
`θInit ∈ Metric.closedBall c (D / 2)`. -/
theorem mem_closedBall_ppiSvrgPlusProjSnap {n m : ℕ} (hm : 0 < m)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) {c : E} {D : ℝ} (hD : 0 ≤ D)
    {θInit : E} (hInit : θInit ∈ closedBall c (D / 2)) (θSnap : E) (ω : Fin m → Fin n) :
    ppiSvrgPlusProjSnap n m gradEll gradG μSnap η c D θInit θSnap ω ∈ closedBall c (D / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hconv : Convex ℝ (closedBall c (D / 2)) := convex_closedBall c (D / 2)
  have hmem := hconv.sum_mem (t := univ) (w := fun _ : Fin m ↦ (m : ℝ)⁻¹)
    (z := fun τ : Fin m ↦
      ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc τ))
    (fun _ _ ↦ inv_nonneg.2 hm_pos.le) (by simp [hm_pos.ne'])
    (fun τ _ ↦ mem_closedBall_ppiSvrgPlusProjPath gradEll gradG μSnap η hD hInit θSnap ω _)
  rw [← smul_sum] at hmem
  exact hmem

/-- Multi-epoch projected state $(\theta_0^{s+1}, \tilde\theta_s)$ of projected Algorithm 2 on
`Metric.closedBall c (D / 2)` (independent of $\theta_\star$). -/
def ppiSvrgPlusProjState (n m₀ : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (c : E) (D : ℝ) (θ₀ : E) :
    ∀ (s : ℕ), PpiSvrgPlusHist n m₀ s → E × E
  | 0, _ => (θ₀, θ₀)
  | s + 1, (H, ω) =>
    let st := ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H
    let m := ppiSvrgPlusEpochLen m₀ s
    (ppiSvrgPlusProjNextStart n m gradEll gradG (μSnapFn st.2) η c D st.1 st.2 ω,
     ppiSvrgPlusProjSnap n m gradEll gradG (μSnapFn st.2) η c D st.1 st.2 ω)

/-- Both components of `ppiSvrgPlusProjState` remain in `Metric.closedBall c (D / 2)` at every
epoch `s` whenever `0 < m₀`, `0 ≤ D`, and `θ₀ ∈ Metric.closedBall c (D / 2)`. -/
theorem mem_closedBall_ppiSvrgPlusProjState {n m₀ : ℕ} (hm₀ : 0 < m₀)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) {c : E} {D : ℝ} (hD : 0 ≤ D)
    {θ₀ : E} (h₀ : θ₀ ∈ closedBall c (D / 2)) :
    ∀ (s : ℕ) (H : PpiSvrgPlusHist n m₀ s),
      (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1 ∈ closedBall c (D / 2) ∧
      (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2 ∈ closedBall c (D / 2)
  | 0, _ => ⟨h₀, h₀⟩
  | s + 1, (H, ω) => by
    have ih := mem_closedBall_ppiSvrgPlusProjState hm₀ gradEll gradG μSnapFn η hD h₀ s H
    have hm : 0 < ppiSvrgPlusEpochLen m₀ s := ppiSvrgPlusEpochLen_pos hm₀ s
    refine ⟨?_, ?_⟩
    · exact mem_closedBall_ppiSvrgPlusProjPath gradEll gradG _ η hD ih.1 _ ω _
    · exact mem_closedBall_ppiSvrgPlusProjSnap hm gradEll gradG _ η hD ih.1 _ ω

/-- Expected boundary squared distance $\mathbb{E}[\|\theta_0^{s+1} - \theta_\star\|_2^2]$ of
projected Algorithm 2. -/
def ppiSvrgPlusProjExpDistSq (n m₀ : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (c : E) (D : ℝ) (θStar θ₀ : E) (s : ℕ) : ℝ :=
  ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
    ‖(ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1 - θStar‖ ^ 2)

/-- Expected averaged-snapshot suboptimality gap
$\mathbb{E}[\hat{L}_n(\tilde\theta_s) - \hat{L}_n(\theta_\star)]$ of projected Algorithm 2. -/
def ppiSvrgPlusProjExpGap (n m₀ : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (c : E) (D : ℝ) (θStar θ₀ : E) (s : ℕ) : ℝ :=
  ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
    empiricalLoss n ell (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2 -
      empiricalLoss n ell θStar)

/-- Defining formula for `ppiSvrgPlusProjExpGap`. -/
theorem ppiSvrgPlusProjExpGap_def (n m₀ : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (c : E) (D : ℝ)
    (θStar θ₀ : E) (s : ℕ) :
    ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ s =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        empiricalLoss n ell
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2 -
          empiricalLoss n ell θStar) := by rfl

/-- At `s = 0`, `ppiSvrgPlusProjExpDistSq` equals `‖θ₀ - θStar‖ ^ 2`. -/
@[simp, grind =]
theorem ppiSvrgPlusProjExpDistSq_zero (n m₀ : ℕ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (c : E) (D : ℝ) (θStar θ₀ : E) :
    ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀ 0 = ‖θ₀ - θStar‖ ^ 2 := by
  rw [ppiSvrgPlusProjExpDistSq, ppiSvrgPlusHistMean_def]
  change (Fintype.card PUnit : ℝ)⁻¹ * ∑ _ : PUnit, ‖θ₀ - θStar‖ ^ 2 = ‖θ₀ - θStar‖ ^ 2
  simp

/-- At `s = 0`, `ppiSvrgPlusProjExpGap` equals `empiricalLoss n ell θ₀ - empiricalLoss n ell θStar`.
-/
@[simp, grind =]
theorem ppiSvrgPlusProjExpGap_zero (n m₀ : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (c : E) (D : ℝ)
    (θStar θ₀ : E) :
    ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ 0 =
      empiricalLoss n ell θ₀ - empiricalLoss n ell θStar := by
  rw [ppiSvrgPlusProjExpGap, ppiSvrgPlusHistMean_def]
  change (Fintype.card PUnit : ℝ)⁻¹ *
      ∑ _ : PUnit, (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) =
    empiricalLoss n ell θ₀ - empiricalLoss n ell θStar
  simp

/-- `ppiSvrgPlusProjExpDistSq` is always nonnegative. -/
theorem ppiSvrgPlusProjExpDistSq_nonneg (n m₀ : ℕ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (c : E) (D : ℝ) (θStar θ₀ : E) (s : ℕ) :
    0 ≤ ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀ s := by
  rw [ppiSvrgPlusProjExpDistSq, ppiSvrgPlusHistMean_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (PpiSvrgPlusHist n m₀ s))))
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `θStar` minimizes `empiricalLoss n ell`, `ppiSvrgPlusProjExpGap` is nonnegative. -/
theorem ppiSvrgPlusProjExpGap_nonneg (n m₀ : ℕ) {ell : Fin n → E → ℝ}
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (c : E) (D : ℝ)
    {θStar : E} (θ₀ : E) (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (s : ℕ) :
    0 ≤ ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ s := by
  rw [ppiSvrgPlusProjExpGap, ppiSvrgPlusHistMean_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (PpiSvrgPlusHist n m₀ s))))
    (sum_nonneg fun _ _ ↦ sub_nonneg.2 (hmin (mem_univ _)))

end ProjectedDynamics

/-! ### Projected inner-loop telescoping and repaired general-convex convergence -/

section ProjectedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_ppiSvrgPlusProjPath_castSucc {n m : ℕ} (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (c : E) (D : ℝ) (θInit θSnap : E) (k : Fin (m + 1)) (F : E → ℝ) :
    ∑ ω : Fin (m + 1) → Fin n,
        F (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc k)) =
      (n : ℝ) * ∑ ω₀ : Fin m → Fin n,
        F (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ k) := by
  have heq := (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin n))
    (fun ω : Fin (m + 1) → Fin n ↦
      F (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω
        (Fin.castSucc k)))).symm
  rw [heq, Fintype.sum_prod_type]
  simp [Fin.snocEquiv, ppiSvrgPlusProjPath_castSucc, sum_const, nsmul_eq_mul]

private lemma sum_ppiSvrgPlusProjPath_last_succ {n m : ℕ} (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (c : E) (D : ℝ) (θInit θSnap : E) (F : E → ℝ) :
    ∑ ω : Fin (m + 1) → Fin n,
        F (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.last (m + 1))) =
      ∑ ω₀ : Fin m → Fin n, ∑ i : Fin n,
        F (ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
          (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m))
          θSnap i) := by
  have heq := (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin n))
    (fun ω : Fin (m + 1) → Fin n ↦
      F (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω
        (Fin.last (m + 1))))).symm
  rw [heq, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ω₀ _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp [Fin.snocEquiv, ppiSvrgPlusProjPath_last_succ]

private def projEpochTermDistSq (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E)
    (η : ℝ) (c : E) (D : ℝ) (θStar θInit θSnap : E) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
    ‖ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.last m) - θStar‖ ^ 2

private def projEpochSumGap (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (c : E) (D : ℝ) (θStar θInit θSnap : E) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n, ∑ τ : Fin m,
    (empiricalLoss n ell
      (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc τ)) -
      empiricalLoss n ell θStar)

private def projAvgSnapGap (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (c : E) (D : ℝ) (θStar θInit θSnap : E) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
    (empiricalLoss n ell
      (ppiSvrgPlusProjSnap n m gradEll gradG μSnap η c D θInit θSnap ω) -
      empiricalLoss n ell θStar)

private lemma projEpochSumGap_succ {n m : ℕ} (hn : 0 < n) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (c : E) (D : ℝ)
    (θStar θInit θSnap : E) :
    projEpochSumGap n (m + 1) ell gradEll gradG μSnap η c D θStar θInit θSnap =
      projEpochSumGap n m ell gradEll gradG μSnap η c D θStar θInit θSnap +
        ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          (empiricalLoss n ell
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m)) -
            empiricalLoss n ell θStar) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [projEpochSumGap, sum_comm, Fin.sum_univ_castSucc]
  have h1 : ∑ x : Fin m, ∑ y : Fin (m + 1) → Fin n,
      (empiricalLoss n ell
        (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap y
          (Fin.castSucc (Fin.castSucc x))) - empiricalLoss n ell θStar) =
      (n : ℝ) * ∑ ω₀ : Fin m → Fin n, ∑ x : Fin m,
        (empiricalLoss n ell
          (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.castSucc x)) -
          empiricalLoss n ell θStar) := by
    have hpt : ∀ x : Fin m, ∑ y : Fin (m + 1) → Fin n,
        (empiricalLoss n ell
          (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap y
            (Fin.castSucc (Fin.castSucc x))) - empiricalLoss n ell θStar) =
        (n : ℝ) * ∑ ω₀ : Fin m → Fin n,
          (empiricalLoss n ell
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.castSucc x)) -
            empiricalLoss n ell θStar) :=
      fun x ↦ sum_ppiSvrgPlusProjPath_castSucc gradEll gradG μSnap η c D θInit θSnap
        (Fin.castSucc x) (fun θ ↦ empiricalLoss n ell θ - empiricalLoss n ell θStar)
    simp_rw [hpt, ← mul_sum]
    rw [sum_comm]
  have h2 : ∑ y : Fin (m + 1) → Fin n,
      (empiricalLoss n ell
        (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap y
          (Fin.castSucc (Fin.last m))) - empiricalLoss n ell θStar) =
      (n : ℝ) * ∑ ω₀ : Fin m → Fin n,
        (empiricalLoss n ell
          (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m)) -
          empiricalLoss n ell θStar) :=
    sum_ppiSvrgPlusProjPath_castSucc gradEll gradG μSnap η c D θInit θSnap (Fin.last m)
      (fun θ ↦ empiricalLoss n ell θ - empiricalLoss n ell θStar)
  rw [h1, h2, pow_succ, mul_inv, mul_add]
  congr 1
  · rw [projEpochSumGap, mul_assoc ((n : ℝ) ^ m)⁻¹, inv_mul_cancel_left₀ hn0]
  · rw [mul_assoc ((n : ℝ) ^ m)⁻¹, inv_mul_cancel_left₀ hn0]

private lemma projEpoch_telescoping {n : ℕ} (hn : 0 < n) (m : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (c : E) (D a V : ℝ) (hD : 0 ≤ D)
    {θStar θInit : E} (hInit : θInit ∈ closedBall c (D / 2)) (θSnap : E)
    (hstep : ∀ θ ∈ closedBall c (D / 2),
      empScalarMean (fun i ↦
          ‖ppiSvrgPlusProjStep n gradEll gradG μSnap η c D θ θSnap i - θStar‖ ^ 2) +
        a * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      ‖θ - θStar‖ ^ 2 + V) :
    projEpochTermDistSq n m gradEll gradG μSnap η c D θStar θInit θSnap +
        a * projEpochSumGap n m ell gradEll gradG μSnap η c D θStar θInit θSnap ≤
      ‖θInit - θStar‖ ^ 2 + (m : ℝ) * V := by
  induction m with
  | zero =>
    simp [projEpochTermDistSq, projEpochSumGap]
  | succ m ih =>
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
    have hterm : projEpochTermDistSq n (m + 1) gradEll gradG μSnap η c D θStar θInit θSnap =
        ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          empScalarMean (fun i ↦
            ‖ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
              (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m))
              θSnap i - θStar‖ ^ 2) := by
      have hlast := sum_ppiSvrgPlusProjPath_last_succ (m := m) gradEll gradG μSnap η c D
        θInit θSnap (fun θ ↦ ‖θ - θStar‖ ^ 2)
      rw [projEpochTermDistSq, hlast, pow_succ, mul_inv, mul_assoc]
      simp only [empScalarMean_def, mul_sum]
    have hgap_succ := projEpochSumGap_succ (m := m) hn ell gradEll gradG μSnap η c D θStar θInit
      θSnap
    have hsum_le : ∑ ω₀ : Fin m → Fin n,
        (empScalarMean (fun i ↦
          ‖ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m))
            θSnap i - θStar‖ ^ 2) +
          a * (empiricalLoss n ell
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m)) -
            empiricalLoss n ell θStar)) ≤
        ∑ ω₀ : Fin m → Fin n,
          (‖ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m) -
            θStar‖ ^ 2 + V) :=
      sum_le_sum fun ω₀ _ ↦
        hstep _ (mem_closedBall_ppiSvrgPlusProjPath gradEll gradG μSnap η hD hInit θSnap ω₀ _)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpow_pos.le)
    have hlhs : ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
        (empScalarMean (fun i ↦
          ‖ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m))
            θSnap i - θStar‖ ^ 2) +
          a * (empiricalLoss n ell
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m)) -
            empiricalLoss n ell θStar)) =
        ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          empScalarMean (fun i ↦
            ‖ppiSvrgPlusProjStep n gradEll gradG μSnap η c D
              (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m))
              θSnap i - θStar‖ ^ 2) +
        a * (((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
          (empiricalLoss n ell
            (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m)) -
            empiricalLoss n ell θStar)) := by
      rw [sum_add_distrib, ← mul_sum, mul_add, mul_left_comm a]
    have hrhs : ((n : ℝ) ^ m)⁻¹ * ∑ ω₀ : Fin m → Fin n,
        (‖ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω₀ (Fin.last m) -
          θStar‖ ^ 2 + V) =
        projEpochTermDistSq n m gradEll gradG μSnap η c D θStar θInit θSnap + V := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_pi, prod_const, card_fin,
        Fintype.card_fin, nsmul_eq_mul, mul_add, ← projEpochTermDistSq, Nat.cast_pow,
        ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
    rw [hterm, hgap_succ, mul_add]
    push_cast
    linarith

private lemma mul_projAvgSnapGap_le_sumGap {n m : ℕ} (hm : 0 < m) {ell : Fin n → E → ℝ}
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (c : E) (D : ℝ)
    (θStar θInit θSnap : E) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i)) :
    (m : ℝ) * projAvgSnapGap n m ell gradEll gradG μSnap η c D θStar θInit θSnap ≤
      projEpochSumGap n m ell gradEll gradG μSnap η c D θStar θInit θSnap := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hLconv := convexOn_empiricalLoss hconv
  have hpt : ∀ ω : Fin m → Fin n,
      (m : ℝ) * (empiricalLoss n ell
          (ppiSvrgPlusProjSnap n m gradEll gradG μSnap η c D θInit θSnap ω) -
          empiricalLoss n ell θStar) ≤
        ∑ τ : Fin m, (empiricalLoss n ell
          (ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc τ)) -
          empiricalLoss n ell θStar) := by
    intro ω
    have hj := hLconv.map_sum_le (t := univ) (w := fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (p := fun τ : Fin m ↦
        ppiSvrgPlusProjPath n gradEll gradG μSnap η c D θInit θSnap ω (Fin.castSucc τ))
      (fun _ _ ↦ inv_nonneg.2 hm_pos.le) (by simp [hm0]) (fun _ _ ↦ mem_univ _)
    rw [← smul_sum] at hj
    simp only [smul_eq_mul] at hj
    rw [← mul_sum] at hj
    rw [ppiSvrgPlusProjSnap_def]
    have hmul := mul_le_mul_of_nonneg_left hj hm_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul] at hmul
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hsum := sum_le_sum fun ω (_ : ω ∈ (univ : Finset (Fin m → Fin n))) ↦ hpt ω
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) m))
  rw [projAvgSnapGap, projEpochSumGap]
  rw [← mul_sum, mul_left_comm] at hmul
  exact hmul

/-- Single-step descent for projected Algorithm 2 on `Metric.closedBall c (D / 2)` without
requiring $\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$:
for any $\theta_\star, \theta, \tilde\theta \in \overline{B}(c, D/2)$,
$2\eta(1 - 2\lambda\eta)(\hat{L}_n(\theta) - \hat{L}_n(\theta_\star)) \le
\|\theta - \theta_\star\|_2^2 - \mathbb{E}_i[\|\Pi_{\overline{B}(c, D/2)}(\theta - \eta v_t) -
\theta_\star\|_2^2] + 8\lambda\eta^2(\hat{L}_n(\tilde\theta) - \hat{L}_n(\theta_\star)) +
4\eta^2 \sigma_{\mathrm{PPI}}^2 + 2\eta^2 \epsilon_{\mathrm{bias}}^2 +
2\eta D \epsilon_{\mathrm{bias}}$. -/
theorem ppiSvrgPlusProj_one_step_descent {n : ℕ} (hn : 0 < n) {lam η D σSq εBias : ℝ}
    {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E} (gradG : Fin n → E → E) (μSnapFn : E → E)
    {c θStar : E} (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hStar : θStar ∈ closedBall c (D / 2))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hσ : ∀ θ ∈ closedBall c (D / 2), empSecondMoment (fun i ↦ gradEll i θ - gradG i θ) ≤ σSq)
    (hε : ∀ θ ∈ closedBall c (D / 2), ‖ppiBias n gradG (μSnapFn θ) θ‖ ≤ εBias)
    {θ θSnap : E} (hθ : θ ∈ closedBall c (D / 2)) (hSnap : θSnap ∈ closedBall c (D / 2)) :
    2 * η * (1 - 2 * lam * η) * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      ‖θ - θStar‖ ^ 2 -
        empScalarMean (fun i ↦
          ‖ppiSvrgPlusProjStep n gradEll gradG (μSnapFn θSnap) η c D θ θSnap i - θStar‖ ^ 2) +
        8 * lam * η ^ 2 * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        4 * η ^ 2 * σSq + 2 * η ^ 2 * εBias ^ 2 + 2 * η * D * εBias := by
  have hproj : empScalarMean (fun i ↦
        ‖ppiSvrgPlusProjStep n gradEll gradG (μSnapFn θSnap) η c D θ θSnap i - θStar‖ ^ 2) ≤
      empScalarMean (fun i ↦
        ‖ppiSvrgStep n gradEll gradG (μSnapFn θSnap) η θ θSnap i - θStar‖ ^ 2) :=
    empScalarMean_mono fun i ↦ norm_ppiSvrgPlusProjStep_sub_sq_le gradEll gradG _ η hStar
      θ θSnap i
  have hbase := ppiSvrgPlus_one_step_descent_general hn gradG hlam hη hconv hs hmin
    (μSnapFn θSnap) θ θSnap
  have hθD : ‖θ - θStar‖ ≤ D := norm_sub_le_of_mem_closedBall_half hθ hStar
  have hσ_snap := hσ θSnap hSnap
  have hε_snap := hε θSnap hSnap
  have hσ_term : 4 * η ^ 2 * empSecondMoment (fun i ↦ gradEll i θSnap - gradG i θSnap) ≤
      4 * η ^ 2 * σSq := mul_le_mul_of_nonneg_left hσ_snap (by positivity)
  have hε_sq : 2 * η ^ 2 * ‖ppiBias n gradG (μSnapFn θSnap) θSnap‖ ^ 2 ≤ 2 * η ^ 2 * εBias ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε_snap 2) (by positivity)
  have hprod : 2 * η * ‖θ - θStar‖ * ‖ppiBias n gradG (μSnapFn θSnap) θSnap‖ ≤
      2 * η * D * εBias := by
    have hmul := mul_le_mul hθD hε_snap (norm_nonneg _) hD
    have h2 := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * η)
    linarith
  linarith

private lemma ppiSvrgPlusProjExpGap_succ_le_aux {n m₀ : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀)
    {ell : Fin n → E → ℝ} (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    {c θStar θ₀ : E} {η D a b v : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h₀ : θ₀ ∈ closedBall c (D / 2))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hstep : ∀ θ ∈ closedBall c (D / 2), ∀ θSnap ∈ closedBall c (D / 2),
      empScalarMean (fun i ↦
          ‖ppiSvrgPlusProjStep n gradEll gradG (μSnapFn θSnap) η c D θ θSnap i - θStar‖ ^ 2) +
        a * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      ‖θ - θStar‖ ^ 2 + b * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) + v)
    (s : ℕ) :
    ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀ (s + 1) +
        a * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ (s + 1) ≤
      ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀ s +
        b * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ s +
        (ppiSvrgPlusEpochLen m₀ s : ℝ) * v := by
  have hm : 0 < ppiSvrgPlusEpochLen m₀ s := ppiSvrgPlusEpochLen_pos hm₀ s
  have hcard_pos : (0 : ℝ) < Fintype.card (PpiSvrgPlusHist n m₀ s) :=
    Nat.cast_pos.2 (card_ppiSvrgPlusHist_pos hn m₀ s)
  have hdist_succ : ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀ (s + 1) =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        projEpochTermDistSq n (ppiSvrgPlusEpochLen m₀ s) gradEll gradG
          (μSnapFn (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2) η c D θStar
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2) := by
    rw [ppiSvrgPlusProjExpDistSq, ppiSvrgPlusHistMean_succ]
    refine congrArg (ppiSvrgPlusHistMean n m₀ s) (funext fun H ↦ ?_)
    simp [projEpochTermDistSq, ppiSvrgPlusProjState, ppiSvrgPlusProjNextStart_def]
  have hgap_succ : ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ (s + 1) =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        projAvgSnapGap n (ppiSvrgPlusEpochLen m₀ s) ell gradEll gradG
          (μSnapFn (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2) η c D θStar
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2) := by
    rw [ppiSvrgPlusProjExpGap, ppiSvrgPlusHistMean_succ]
    refine congrArg (ppiSvrgPlusHistMean n m₀ s) (funext fun H ↦ ?_)
    simp [projAvgSnapGap, ppiSvrgPlusProjState]
  have hpt : ∀ H : PpiSvrgPlusHist n m₀ s,
      projEpochTermDistSq n (ppiSvrgPlusEpochLen m₀ s) gradEll gradG
          (μSnapFn (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2) η c D θStar
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1
          (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2 +
        a * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          projAvgSnapGap n (ppiSvrgPlusEpochLen m₀ s) ell gradEll gradG
            (μSnapFn (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2) η c D θStar
            (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1
            (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2 ≤
      ‖(ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).1 - θStar‖ ^ 2 +
        b * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          (empiricalLoss n ell
              (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H).2 -
            empiricalLoss n ell θStar) +
        (ppiSvrgPlusEpochLen m₀ s : ℝ) * v := by
    intro H
    set st := ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s H
    have hst := mem_closedBall_ppiSvrgPlusProjState hm₀ gradEll gradG μSnapFn η hD h₀ s H
    have htel := projEpoch_telescoping hn (ppiSvrgPlusEpochLen m₀ s) ell gradEll gradG
      (μSnapFn st.2) η c D a (b * (empiricalLoss n ell st.2 - empiricalLoss n ell θStar) + v)
      hD hst.1 st.2 (fun θ hθ ↦ by
        have hs' := hstep θ hθ st.2 hst.2
        linarith)
    have hjen := mul_projAvgSnapGap_le_sumGap hm gradEll gradG (μSnapFn st.2) η c D θStar st.1
      st.2 hconv
    have hmul_a := mul_le_mul_of_nonneg_left hjen ha
    linarith
  have hsum := sum_le_sum fun H (_ : H ∈ (univ : Finset (PpiSvrgPlusHist n m₀ s))) ↦ hpt H
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)
  rw [hdist_succ, hgap_succ, ppiSvrgPlusProjExpDistSq, ppiSvrgPlusProjExpGap,
    ppiSvrgPlusHistMean_def, ppiSvrgPlusHistMean_def, ppiSvrgPlusHistMean_def,
    ppiSvrgPlusHistMean_def]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_add] at hmul
  have hconst : (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ *
      ((ppiSvrgPlusEpochLen m₀ s : ℝ) *
        ((Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ) * v)) =
      (ppiSvrgPlusEpochLen m₀ s : ℝ) * v := by
    field_simp [hcard_pos.ne']
  rw [hconst] at hmul
  have hrewL :
      (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ * (a * (ppiSvrgPlusEpochLen m₀ s : ℝ)) *
          ∑ i : PpiSvrgPlusHist n m₀ s,
            projAvgSnapGap n (ppiSvrgPlusEpochLen m₀ s) ell gradEll gradG
              (μSnapFn (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).2) η c D
              θStar (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).1
              (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).2 =
        a * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          ((Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ *
            ∑ i : PpiSvrgPlusHist n m₀ s,
              projAvgSnapGap n (ppiSvrgPlusEpochLen m₀ s) ell gradEll gradG
                (μSnapFn (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).2) η c D
                θStar (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).1
                (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).2) := by ring
  have hrewR :
      (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ *
          (b * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
            ∑ i : PpiSvrgPlusHist n m₀ s,
              (empiricalLoss n ell
                  (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).2 -
                empiricalLoss n ell θStar)) =
        b * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          ((Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ *
            ∑ i : PpiSvrgPlusHist n m₀ s,
              (empiricalLoss n ell
                  (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ s i).2 -
                empiricalLoss n ell θStar)) := by ring
  linarith

private lemma ppiSvrgPlusProjExpGap_le_half_lam_mul_D_sq {n m₀ : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀)
    {lam η D : ℝ} {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E} (gradG : Fin n → E → E)
    (μSnapFn : E → E) {c θStar θ₀ : E} (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hStar : θStar ∈ closedBall c (D / 2)) (h₀ : θ₀ ∈ closedBall c (D / 2))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (S : ℕ) :
    ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ S ≤
      lam / 2 * D ^ 2 := by
  have hLsmooth := hasLipschitzGrad_empiricalLoss hlam hs
  have hcard_pos : (0 : ℝ) < Fintype.card (PpiSvrgPlusHist n m₀ S) :=
    Nat.cast_pos.2 (card_ppiSvrgPlusHist_pos hn m₀ S)
  rw [ppiSvrgPlusProjExpGap, ppiSvrgPlusHistMean_def]
  have hpt : ∀ H : PpiSvrgPlusHist n m₀ S,
      empiricalLoss n ell (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ S H).2 -
          empiricalLoss n ell θStar ≤ lam / 2 * D ^ 2 := fun H ↦ by
    have hmem := (mem_closedBall_ppiSvrgPlusProjState hm₀ gradEll gradG μSnapFn η hD h₀ S H).2
    have hdist : ‖(ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ S H).2 - θStar‖ ≤ D :=
      norm_sub_le_of_mem_closedBall_half hmem hStar
    calc
      empiricalLoss n ell (ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ S H).2 -
          empiricalLoss n ell θStar
        ≤ lam / 2 * ‖(ppiSvrgPlusProjState n m₀ gradEll gradG μSnapFn η c D θ₀ S H).2 - θStar‖ ^ 2
          := hLsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin _
      _ ≤ lam / 2 * D ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity)
  have hsum := sum_le_sum fun H (_ : H ∈ (univ : Finset (PpiSvrgPlusHist n m₀ S))) ↦ hpt H
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul

/-- Repaired general-convex convergence theorem for closed-ball-projected Algorithm 2 on an
arbitrary fixed ball
$\overline{B}(c, D/2)$ containing $\theta_\star$ and $\theta_0$, with general control-variate
variance $\sigma_{\mathrm{PPI}}^2$ and arbitrary PPI snapshot estimation bias
$\epsilon_{\mathrm{bias}} \ge 0$ (without assuming $\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$):
for $0 < \eta \le \frac{1}{10\lambda}$ and $S \ge 1$,
$\mathbb{E}[\hat{L}_n(\tilde\theta_S) - \hat{L}_n(\theta_\star)] \le
\frac{2\|\theta_0 - \theta_\star\|_2^2}{\eta T} +
\frac{8\lambda\eta}{2^{S-1}}(\hat{L}_n(\theta_0) - \hat{L}_n(\theta_\star)) +
8(\eta \sigma_{\mathrm{PPI}}^2 + D \epsilon_{\mathrm{bias}})$. -/
theorem ppiSvrgPlusProj_convergence {n m₀ S : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀) (hS : 0 < S)
    {lam η D σSq εBias : ℝ} {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E}
    (gradG : Fin n → E → E) (μSnapFn : E → E) {c θStar θ₀ : E} (hlam : 0 ≤ lam) (hη : 0 < η)
    (hη_le : 10 * lam * η ≤ 1) (hD : 0 ≤ D) (hσ_nonneg : 0 ≤ σSq) (hε_nonneg : 0 ≤ εBias)
    (hStar : θStar ∈ closedBall c (D / 2)) (h₀ : θ₀ ∈ closedBall c (D / 2))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hσ : ∀ θ ∈ closedBall c (D / 2), empSecondMoment (fun i ↦ gradEll i θ - gradG i θ) ≤ σSq)
    (hε : ∀ θ ∈ closedBall c (D / 2), ‖ppiBias n gradG (μSnapFn θ) θ‖ ≤ εBias) :
    ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ S ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) +
        8 * lam * η / (2 : ℝ) ^ (S - 1) * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) +
        8 * (η * σSq + D * εBias) := by
  by_cases hcase : η * εBias ≤ D
  · have ha_ge : η ≤ 2 * η * (1 - 2 * lam * η) := by nlinarith
    have ha_pos : 0 < 2 * η * (1 - 2 * lam * η) := by linarith
    have hab : 2 * (8 * lam * η ^ 2) ≤ 2 * η * (1 - 2 * lam * η) := by nlinarith
    let v : ℝ := 4 * η ^ 2 * σSq + 2 * η ^ 2 * εBias ^ 2 + 2 * η * D * εBias
    have hv_nonneg : 0 ≤ v := by dsimp [v]; positivity
    have htel := (ppiSvrgPlus_telescoping_bound_general hm₀ hS ha_pos hab
      (e := ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀)
      (d := ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀)
      (by simp) hv_nonneg
      (fun k ↦ ppiSvrgPlusProjExpGap_nonneg n m₀ gradEll gradG μSnapFn η c D θ₀ hmin (k + 1))
      (ppiSvrgPlusProjExpDistSq_nonneg n m₀ gradEll gradG μSnapFn η c D θStar θ₀ S)
      (fun k _ ↦ by
        have hstep := ppiSvrgPlusProjExpGap_succ_le_aux (c := c) (θStar := θStar) (θ₀ := θ₀)
          (η := η) (a := 2 * η * (1 - 2 * lam * η)) (b := 8 * lam * η ^ 2) (v := v)
          hn hm₀ gradEll gradG μSnapFn ha_pos.le hD h₀ hconv (fun θ hθ θSnap hSnap ↦ by
            have hd := ppiSvrgPlusProj_one_step_descent hn gradG μSnapFn hlam hη.le hD hStar hconv
              hs hmin hσ hε hθ hSnap
            rw [show v = 4 * η ^ 2 * σSq + 2 * η ^ 2 * εBias ^ 2 + 2 * η * D * εBias from rfl]
            linarith) k
        linarith)).2
    simp only [ppiSvrgPlusProjExpDistSq_zero, ppiSvrgPlusProjExpGap_zero] at htel
    have hT_pos : (0 : ℝ) < (ppiSvrgPlusTotalIter m₀ S : ℝ) :=
      Nat.cast_pos.2 (ppiSvrgPlusTotalIter_pos hm₀ hS)
    have hterm1 : 2 * ‖θ₀ - θStar‖ ^ 2 /
          (2 * η * (1 - 2 * lam * η) * (ppiSvrgPlusTotalIter m₀ S : ℝ)) ≤
        2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right ha_ge hT_pos.le
    have hdiv_le : 8 * lam * η ^ 2 / (2 * η * (1 - 2 * lam * η)) ≤ 8 * lam * η := by
      rw [div_le_iff₀ ha_pos]
      have hmul := mul_le_mul_of_nonneg_left ha_ge (by positivity : 0 ≤ 8 * lam * η)
      linarith
    have hterm2 : (8 * lam * η ^ 2 / (2 * η * (1 - 2 * lam * η))) / (2 : ℝ) ^ (S - 1) *
          (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) ≤
        8 * lam * η / (2 : ℝ) ^ (S - 1) *
          (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) := by
      have hgap0 : 0 ≤ empiricalLoss n ell θ₀ - empiricalLoss n ell θStar :=
        sub_nonneg.2 (hmin (mem_univ θ₀))
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hdiv_le (by positivity)) hgap0
    have hterm3 : 2 * (v / (2 * η * (1 - 2 * lam * η))) ≤ 8 * (η * σSq + D * εBias) := by
      have hq : v / (2 * η * (1 - 2 * lam * η)) ≤
          4 * η * σSq + 2 * η * εBias ^ 2 + 2 * D * εBias := by
        rw [div_le_iff₀ ha_pos]
        have hmul := mul_le_mul_of_nonneg_left ha_ge
          (by positivity : 0 ≤ 4 * η * σSq + 2 * η * εBias ^ 2 + 2 * D * εBias)
        dsimp [v]
        linarith
      have hsq : η * εBias ^ 2 ≤ D * εBias := by
        calc
          η * εBias ^ 2 = (η * εBias) * εBias := by ring
          _ ≤ D * εBias := mul_le_mul_of_nonneg_right hcase hε_nonneg
      linarith
    linarith
  · push Not at hcase
    have hball := ppiSvrgPlusProjExpGap_le_half_lam_mul_D_sq hn hm₀ (η := η) gradG μSnapFn hlam hD
      hStar h₀ hs hmin S
    have hbound : lam / 2 * D ^ 2 ≤ 8 * D * εBias := by
      have hstep1 : lam / 2 * D ^ 2 ≤ lam / 2 * D * (η * εBias) := by
        have hmul := mul_le_mul_of_nonneg_left hcase.le (by positivity : 0 ≤ lam / 2 * D)
        linarith
      have hstep2 : lam / 2 * D * (η * εBias) = (lam * η / 2) * (D * εBias) := by ring
      have hcoeff : lam * η / 2 ≤ 8 := by linarith
      have hstep3 : (lam * η / 2) * (D * εBias) ≤ 8 * (D * εBias) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hD hε_nonneg)
      linarith
    have hgap0 : 0 ≤ empiricalLoss n ell θ₀ - empiricalLoss n ell θStar :=
      sub_nonneg.2 (hmin (mem_univ θ₀))
    have hnonneg1 : 0 ≤ 2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) := by
      positivity
    have hnonneg2 : 0 ≤ 8 * lam * η / (2 : ℝ) ^ (S - 1) *
        (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) := by positivity
    have hnonneg3 : 0 ≤ 8 * η * σSq := by positivity
    linarith

/-- Pure $O(1/T)$ form of repaired general-convex convergence:
absorbing the initial-gap term via $\hat{L}_n(\theta_0) - \hat{L}_n(\theta_\star) \le
\frac{\lambda}{2}\|\theta_0 - \theta_\star\|_2^2$ and $\frac{1}{2^{S-1}} < \frac{2 m_0}{T}$,
$\mathbb{E}[\hat{L}_n(\tilde\theta_S) - \hat{L}_n(\theta_\star)] \le
(2 + 8\lambda^2 \eta^2 m_0) \frac{\|\theta_0 - \theta_\star\|_2^2}{\eta T} +
8(\eta \sigma_{\mathrm{PPI}}^2 + D \epsilon_{\mathrm{bias}})$. -/
theorem ppiSvrgPlusProj_convergence_O_inv_T {n m₀ S : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀) (hS : 0 < S)
    {lam η D σSq εBias : ℝ} {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E}
    (gradG : Fin n → E → E) (μSnapFn : E → E) {c θStar θ₀ : E} (hlam : 0 ≤ lam) (hη : 0 < η)
    (hη_le : 10 * lam * η ≤ 1) (hD : 0 ≤ D) (hσ_nonneg : 0 ≤ σSq) (hε_nonneg : 0 ≤ εBias)
    (hStar : θStar ∈ closedBall c (D / 2)) (h₀ : θ₀ ∈ closedBall c (D / 2))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hσ : ∀ θ ∈ closedBall c (D / 2), empSecondMoment (fun i ↦ gradEll i θ - gradG i θ) ≤ σSq)
    (hε : ∀ θ ∈ closedBall c (D / 2), ‖ppiBias n gradG (μSnapFn θ) θ‖ ≤ εBias) :
    ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ S ≤
      (2 + 8 * lam ^ 2 * η ^ 2 * (m₀ : ℝ)) *
          (‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ))) +
        8 * (η * σSq + D * εBias) := by
  have hbase := ppiSvrgPlusProj_convergence hn hm₀ hS gradG μSnapFn hlam hη hη_le hD hσ_nonneg
    hε_nonneg hStar h₀ hconv hs hmin hσ hε
  have hLsmooth := hasLipschitzGrad_empiricalLoss hlam hs
  have hgap0 : empiricalLoss n ell θ₀ - empiricalLoss n ell θStar ≤
      lam / 2 * ‖θ₀ - θStar‖ ^ 2 :=
    hLsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin θ₀
  have hpow := (one_div_two_pow_lt_two_mul_init_div_totalIter hm₀ hS).le
  have hterm2 : 8 * lam * η / (2 : ℝ) ^ (S - 1) *
        (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) ≤
      8 * lam ^ 2 * η ^ 2 * (m₀ : ℝ) *
        (‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ))) := by
    have hstep1 : 8 * lam * η / (2 : ℝ) ^ (S - 1) *
          (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) ≤
        (8 * lam * η * (2 * (m₀ : ℝ) / (ppiSvrgPlusTotalIter m₀ S : ℝ))) *
          (lam / 2 * ‖θ₀ - θStar‖ ^ 2) := by
      have ha : 8 * lam * η / (2 : ℝ) ^ (S - 1) ≤
          8 * lam * η * (2 * (m₀ : ℝ) / (ppiSvrgPlusTotalIter m₀ S : ℝ)) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      exact mul_le_mul ha hgap0 (sub_nonneg.2 (hmin (mem_univ θ₀))) (by positivity)
    have heq : (8 * lam * η * (2 * (m₀ : ℝ) / (ppiSvrgPlusTotalIter m₀ S : ℝ))) *
          (lam / 2 * ‖θ₀ - θStar‖ ^ 2) =
        8 * lam ^ 2 * η ^ 2 * (m₀ : ℝ) *
          (‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ))) := by
      have hη0 : η ≠ 0 := hη.ne'
      have hT0 : (ppiSvrgPlusTotalIter m₀ S : ℝ) ≠ 0 :=
        (Nat.cast_pos.2 (ppiSvrgPlusTotalIter_pos hm₀ hS)).ne'
      field_simp [hη0, hT0]
    linarith
  have hfirst : 2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) =
      2 * (‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ))) := by ring
  linarith

/-- Sharper projected general-convex convergence under
$\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$ and $0 < \eta \le \frac{1}{8\lambda}$:
$\mathbb{E}[\hat{L}_n(\tilde\theta_S) - \hat{L}_n(\theta_\star)] \le
\frac{2\|\theta_0 - \theta_\star\|_2^2}{\eta T} +
\frac{4\lambda\eta}{2^{S-1}}(\hat{L}_n(\theta_0) - \hat{L}_n(\theta_\star)) +
4\eta \mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} \mid X, F)] +
8 D \epsilon_{\mathrm{bias}}$. -/
theorem ppiSvrgPlusProj_convergence_of_condExpFin {n m₀ S : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) (hm₀ : 0 < m₀) (hS : 0 < S) {lam η D εBias : ℝ} {ell : Fin n → E → ℝ}
    {gradEll gradG : Fin n → E → E} (π : Fin n → Z) (μSnapFn : E → E) {c θStar θ₀ : E}
    (hlam : 0 ≤ lam) (hη : 0 < η) (hη_le : 8 * lam * η ≤ 1) (hD : 0 ≤ D)
    (hε_nonneg : 0 ≤ εBias) (hStar : θStar ∈ closedBall c (D / 2))
    (h₀ : θ₀ ∈ closedBall c (D / 2))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i)
    (hε : ∀ θ ∈ closedBall c (D / 2), ‖ppiBias n gradG (μSnapFn θ) θ‖ ≤ εBias) :
    ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀ S ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) +
        4 * lam * η / (2 : ℝ) ^ (S - 1) * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) +
        (4 * η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) + 8 * D * εBias) := by
  have hvar_nonneg : 0 ≤ empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) :=
    empScalarMean_nonneg (condVarFin_nonneg π _)
  by_cases hcase : η * εBias ≤ D
  · have h4 : 4 * lam * η ≤ 1 := by nlinarith
    have hvar_eq : empVar (fun i ↦ gradEll i θStar - gradG i θStar) =
        empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
      simpa [← hg θStar] using
        empVar_sub_condExpFin_eq_empScalarMean_condVarFin π (fun i ↦ gradEll i θStar)
    let v : ℝ := 2 * η ^ 2 * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) +
      2 * η ^ 2 * εBias ^ 2 + 2 * η * D * εBias
    have hv_nonneg : 0 ≤ v := by
      have h1 : 0 ≤ 2 * η ^ 2 * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) :=
        mul_nonneg (by positivity) hvar_nonneg
      exact add_nonneg (add_nonneg h1 (by positivity)) (by positivity)
    have hab : 2 * (4 * lam * η ^ 2) ≤ η := by nlinarith
    have htel := (ppiSvrgPlus_telescoping_bound_general hm₀ hS hη hab
      (e := ppiSvrgPlusProjExpGap n m₀ ell gradEll gradG μSnapFn η c D θStar θ₀)
      (d := ppiSvrgPlusProjExpDistSq n m₀ gradEll gradG μSnapFn η c D θStar θ₀)
      (by simp) hv_nonneg
      (fun k ↦ ppiSvrgPlusProjExpGap_nonneg n m₀ gradEll gradG μSnapFn η c D θ₀ hmin (k + 1))
      (ppiSvrgPlusProjExpDistSq_nonneg n m₀ gradEll gradG μSnapFn η c D θStar θ₀ S)
      (fun k _ ↦ by
        have hstep := ppiSvrgPlusProjExpGap_succ_le_aux (c := c) (θStar := θStar) (θ₀ := θ₀)
          (η := η) (a := η) (b := 4 * lam * η ^ 2) (v := v)
          hn hm₀ gradEll gradG μSnapFn hη.le hD h₀ hconv (fun θ hθ θSnap hSnap ↦ by
            have hproj : empScalarMean (fun i ↦
                  ‖ppiSvrgPlusProjStep n gradEll gradG (μSnapFn θSnap) η c D θ θSnap i -
                    θStar‖ ^ 2) ≤
                empScalarMean (fun i ↦
                  ‖ppiSvrgStep n gradEll gradG (μSnapFn θSnap) η θ θSnap i - θStar‖ ^ 2) :=
              empScalarMean_mono fun i ↦ norm_ppiSvrgPlusProjStep_sub_sq_le gradEll gradG _ η hStar
                θ θSnap i
            have hbase := ppiSvrgPlus_one_step_descent hn π hlam hη.le h4 hconv hs hmin hg
              (μSnapFn θSnap) θ θSnap
            have hθD : ‖θ - θStar‖ ≤ D := norm_sub_le_of_mem_closedBall_half hθ hStar
            have hε_snap := hε θSnap hSnap
            have hε_sq : 2 * η ^ 2 * ‖ppiBias n gradG (μSnapFn θSnap) θSnap‖ ^ 2 ≤
                2 * η ^ 2 * εBias ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε_snap 2) (by positivity)
            have hprod : 2 * η * ‖θ - θStar‖ * ‖ppiBias n gradG (μSnapFn θSnap) θSnap‖ ≤
                2 * η * D * εBias := by
              have hmul := mul_le_mul hθD hε_snap (norm_nonneg _) hD
              have h2 := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * η)
              linarith
            rw [hvar_eq] at hbase
            rw [show v = 2 * η ^ 2 * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) +
              2 * η ^ 2 * εBias ^ 2 + 2 * η * D * εBias from rfl]
            linarith) k
        linarith)).2
    simp only [ppiSvrgPlusProjExpDistSq_zero, ppiSvrgPlusProjExpGap_zero] at htel
    have hη0 : η ≠ 0 := hη.ne'
    have hmid : 4 * lam * η ^ 2 / η = 4 * lam * η := by field_simp [hη0]
    have htail : 2 * (v / η) =
        4 * η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) +
          4 * η * εBias ^ 2 + 4 * D * εBias := by
      dsimp [v]
      field_simp [hη0]
      ring
    have hsq : η * εBias ^ 2 ≤ D * εBias := by
      calc
        η * εBias ^ 2 = (η * εBias) * εBias := by ring
        _ ≤ D * εBias := mul_le_mul_of_nonneg_right hcase hε_nonneg
    rw [hmid, htail] at htel
    linarith
  · push Not at hcase
    have hball := ppiSvrgPlusProjExpGap_le_half_lam_mul_D_sq hn hm₀ (η := η) gradG μSnapFn hlam hD
      hStar h₀ hs hmin S
    have hbound : lam / 2 * D ^ 2 ≤ 8 * D * εBias := by
      have hstep1 : lam / 2 * D ^ 2 ≤ lam / 2 * D * (η * εBias) := by
        have hmul := mul_le_mul_of_nonneg_left hcase.le (by positivity : 0 ≤ lam / 2 * D)
        linarith
      have hstep2 : lam / 2 * D * (η * εBias) = (lam * η / 2) * (D * εBias) := by ring
      have hcoeff : lam * η / 2 ≤ 8 := by linarith
      have hstep3 : (lam * η / 2) * (D * εBias) ≤ 8 * (D * εBias) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hD hε_nonneg)
      linarith
    have hgap0 : 0 ≤ empiricalLoss n ell θ₀ - empiricalLoss n ell θStar :=
      sub_nonneg.2 (hmin (mem_univ θ₀))
    have hnonneg1 : 0 ≤ 2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) := by
      positivity
    have hnonneg2 : 0 ≤ 4 * lam * η / (2 : ℝ) ^ (S - 1) *
        (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) := by positivity
    have hnonneg3 : 0 ≤ 4 * η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
      positivity
    linarith

end ProjectedConvergence

/-! ### Non-vacuity witness with nonzero $\sigma_{\mathrm{PPI}}^2$ and $\epsilon_{\mathrm{bias}}$ -/

section NonVacuity

/-- Concrete non-vacuity witness for `ppiSvrgPlusProj_convergence` on the fixed ball
`Metric.closedBall 0 2` (diameter $D = 4 > 0$, center $c = 0$ independent of $\theta_\star$) with
strictly positive control-variate variance $\sigma_{\mathrm{PPI}}^2 = 1 > 0$, strictly positive
PPI estimation bias $\epsilon_{\mathrm{bias}} = 1/2 > 0$ from a pooled $N + n = 4$ sample
(`ppiSnapGrad`) consistent with the labeled auxiliary gradients on the first $n = 2$ entries,
$m_0 = 2$, and $\eta = 1/10$. -/
theorem exists_ppiSvrgPlusProj_witness :
    ∃ (ell : Fin 2 → ℝ → ℝ) (gradEll gradG : Fin 2 → ℝ → ℝ) (gradGAll : Fin 4 → ℝ → ℝ)
      (c θStar : ℝ) (D σSq εBias : ℝ),
      0 < D ∧ 0 < σSq ∧ 0 < εBias ∧
      θStar ∈ closedBall c (D / 2) ∧
      (∀ i : Fin 2, ∀ θ : ℝ, gradGAll (Fin.castAdd 2 i) θ = gradG i θ) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (ell i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ell i) (gradEll i)) ∧
      IsMinOn (empiricalLoss 2 ell) univ θStar ∧
      (∀ θ ∈ closedBall c (D / 2), empSecondMoment (fun i ↦ gradEll i θ - gradG i θ) ≤ σSq) ∧
      (∀ θ ∈ closedBall c (D / 2),
        ‖ppiBias 2 gradG (ppiSnapGrad 4 gradGAll θ) θ‖ ≤ εBias) ∧
      (∀ θ₀ ∈ closedBall c (D / 2), ∀ S : ℕ, 0 < S →
        ppiSvrgPlusProjExpGap 2 2 ell gradEll gradG (ppiSnapGrad 4 gradGAll) (1 / 10 : ℝ) c D
            θStar θ₀ S ≤
          2 * ‖θ₀ - θStar‖ ^ 2 / ((1 / 10 : ℝ) * (ppiSvrgPlusTotalIter 2 S : ℝ)) +
            8 * (1 : ℝ) * (1 / 10 : ℝ) / (2 : ℝ) ^ (S - 1) *
              (empiricalLoss 2 ell θ₀ - empiricalLoss 2 ell θStar) +
            8 * ((1 / 10 : ℝ) * σSq + D * εBias)) := by
  let y : Fin 2 → ℝ := ![1, -1]
  let fAll : Fin 4 → ℝ := ![0, 0, 1, 1]
  let ell : Fin 2 → ℝ → ℝ := fun i θ ↦ (1 / 2 : ℝ) * (θ - y i) ^ 2
  let gradEll : Fin 2 → ℝ → ℝ := fun i θ ↦ θ - y i
  let gradG : Fin 2 → ℝ → ℝ := fun _ θ ↦ θ
  let gradGAll : Fin 4 → ℝ → ℝ := fun j θ ↦ θ - fAll j
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (ell i) := fun i ↦ by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    simp only [ell, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (x - z), mul_nonneg ha (sub_nonneg.2 (show a ≤ 1 by linarith))]
  have hs : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ell i) (gradEll i) := fun i ↦ by
    refine ⟨zero_le_one, fun θ ↦ ?_, fun x z ↦ ?_⟩
    · have h1 : HasFDerivAt (fun t : ℝ ↦ t - y i) (ContinuousLinearMap.id ℝ ℝ) θ :=
        (hasFDerivAt_id θ).sub_const (y i)
      have h2 := (h1.fun_mul h1).const_mul (1 / 2 : ℝ)
      have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y i) * (t - y i))) = ell i := by
        ext t; simp [ell, sq]
      have hlin : (1 / 2 : ℝ) • ((θ - y i) • ContinuousLinearMap.id ℝ ℝ +
          (θ - y i) • ContinuousLinearMap.id ℝ ℝ) = innerSL ℝ (gradEll i θ) := by
        ext; simp [gradEll, innerSL_apply_apply]; ring
      rw [hfun, hlin] at h2
      exact h2
    · simp [gradEll]
  have hmin : IsMinOn (empiricalLoss 2 ell) univ (0 : ℝ) := fun x _ ↦ by
    change empiricalLoss 2 ell 0 ≤ empiricalLoss 2 ell x
    simp only [empiricalLoss_def, ell, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg x]
  have hσ : ∀ θ ∈ closedBall (0 : ℝ) (4 / 2),
      empSecondMoment (fun i ↦ gradEll i θ - gradG i θ) ≤ (1 : ℝ) := fun θ _ ↦ by
    simp only [empSecondMoment_def, gradEll, gradG, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_sub_cancel_left, Real.norm_eq_abs, sq_abs]
    norm_num
  have hε : ∀ θ ∈ closedBall (0 : ℝ) (4 / 2),
      ‖ppiBias 2 gradG (ppiSnapGrad 4 gradGAll θ) θ‖ ≤ (1 / 2 : ℝ) := fun θ _ ↦ by
    have hμ : ppiSnapGrad 4 gradGAll θ = θ - 1 / 2 := by
      simp only [ppiSnapGrad_def, empiricalGrad_def, gradGAll, fAll, Fin.sum_univ_four,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hg : empiricalGrad 2 gradG θ = θ := by
      simp only [empiricalGrad_def, gradG, Fin.sum_univ_two, smul_eq_mul]
      ring
    rw [ppiBias_def, hμ, hg]
    norm_num
  have hpool : ∀ i : Fin 2, ∀ θ : ℝ, gradGAll (Fin.castAdd 2 i) θ = gradG i θ := fun i θ ↦ by
    fin_cases i <;> simp [gradGAll, gradG, fAll]
  refine ⟨ell, gradEll, gradG, gradGAll, 0, 0, 4, 1, 1 / 2, by norm_num, by norm_num, by norm_num,
    by simp; norm_num, hpool, hconv, hs, hmin, hσ, hε, fun θ₀ h₀ S hS ↦ ?_⟩
  exact ppiSvrgPlusProj_convergence (by decide) (by decide) hS gradG (ppiSnapGrad 4 gradGAll)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)
    (by simp; norm_num) h₀ hconv hs hmin hσ hε

end NonVacuity

end Papers.arxiv_2601_21470

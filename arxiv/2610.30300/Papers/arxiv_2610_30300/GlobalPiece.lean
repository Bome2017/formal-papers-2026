module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.GrazingLocal

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Global Piecewise Iteration and Piece Dynamics

Formalization of the global piecewise iteration, global solution
formula from Section 4.1, and the
piecewise dynamics and enter/leave event dichotomy from Appendix B.2.2 of Gabriel P. Langlois,
Akwum Onwunta, and Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`).

## Main declarations

- Global iteration:
  `globalNext`, `globalX`, `globalTau`, `globalDir`, `globalJ`, `globalR`, `globalTauStar`,
  `eq_global_solution`, `strictMono_globalTau`, `grazingTauStar_eq_top_of_slowDirection_eq_zero`.
- Dynamics and event dichotomy: `leaveGrad`, `lsMultiplier_sub_eq_inner`, `lem_pieces_flow`.

## Source correspondence

Read against `sections/3_main-results_II.tex` (lines 6–25) and
`sections/B_appendix_proofs.tex` (lines 231–271, `arXiv:2610.30300`):
- `\label{eq:global_iteration}`, `\label{eq:global_solution}`: `globalNext`, `globalX`,
  `globalTau`, `globalJ`, `globalR`, `globalTauStar`, `eq_global_solution`.
- `\label{lem:pieces_flow}`, `\label{eq:normal_basis}`:
  `lem_pieces_flow`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private analyticity, matrix-norm, and derivative helpers -/

private lemma abs_div_factorial (x : ℝ) (k : ℕ) :
    |x / (k.factorial : ℝ)| = |x| / (k.factorial : ℝ) := by
  have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [abs_div, hfac]

private lemma analyticOnNhd_univ_of_affine_hasSum (c₀ : ℝ) {f : ℝ → ℝ} {a : ℕ → ℝ}
    {C M : ℝ} (hbd : ∀ k : ℕ, |a k| ≤ C * M ^ k)
    (hsum : ∀ τ : ℝ, HasSum (fun k : ℕ ↦ (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) * a k)
      (f τ - c₀)) :
    AnalyticOnNhd ℝ f Set.univ := by
  let coeff : ℕ → ℝ := fun k ↦ if k = 0 then c₀ else a (k - 1) / (k.factorial : ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ coeff
  have hnorm_p : ∀ k : ℕ, ‖p k‖ = |coeff k| := fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable ?_
    have hshift : Summable fun k : ℕ ↦ ‖p (k + 1)‖ * (r : ℝ) ^ (k + 1) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial (M * r)).mul_left (C * r))
      rw [hnorm_p (k + 1)]
      dsimp only [coeff]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel,
        abs_div_factorial, Nat.factorial_succ, Nat.cast_mul]
      have hfac1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      have hdiv : |a k| / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) ≤
          C * M ^ k / (k.factorial : ℝ) := by
        have h1 : |a k| / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) ≤
            |a k| / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.mpr (Nat.factorial_pos k))
            (le_mul_of_one_le_left (Nat.cast_nonneg _) hfac1)
        exact h1.trans (div_le_div_of_nonneg_right (hbd k) (Nat.cast_nonneg _))
      calc |a k| / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * (r : ℝ) ^ (k + 1)
          ≤ (C * M ^ k / (k.factorial : ℝ)) * (r : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = C * r * ((M * (r : ℝ)) ^ k / (k.factorial : ℝ)) := by
            rw [pow_succ', mul_pow]; ring
    exact (summable_nat_add_iff 1).mp hshift
  have hpow : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    rwa [hrad] at h0
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    simpa [Metric.eball_top] using hpow.analyticOnNhd
  have hsum_eq : p.sum = f := funext fun τ ↦ by
    change (∑' k : ℕ, p k (fun _ ↦ τ)) = f τ
    simp_rw [p, FormalMultilinearSeries.ofScalars_apply_eq]
    have hfull : HasSum (fun k : ℕ ↦ coeff k • τ ^ k) (f τ) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      rw [Finset.sum_range_one]
      have h0 : coeff 0 • τ ^ 0 = c₀ := by simp [coeff]
      rw [h0]
      refine (hsum τ).congr_fun fun k ↦ ?_
      simp [coeff, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm]
    exact hfull.tsum_eq
  rwa [hsum_eq] at han

private lemma analyticOnNhd_univ_candidateCurve_affine {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m))
    (α : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℝ (fun τ : ℝ ↦ α + ⟪w, candidateCurve Q A b c x₀ K τ⟫_ℝ) Set.univ := by
  let d₀ := slowDirection Q A b c x₀
  let M : Matrix (Fin n) (Fin n) ℝ := -(nullProj A K * Q)
  let a : ℕ → ℝ := fun k ↦ ⟪w, (M ^ k).toEuclideanLin d₀⟫_ℝ
  have hM_bd : ∀ k : ℕ, ‖(M ^ k).toEuclideanLin d₀‖ ≤ opNormMat Q ^ k * ‖d₀‖ := fun k ↦ by
    induction k with
    | zero =>
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin d₀ = d₀ := by
        apply WithLp.ofLp_injective 2; simp
      rw [pow_zero, h1, pow_zero, one_mul]
    | succ k ih =>
      have hcomp : (M ^ (k + 1)).toEuclideanLin d₀ =
          M.toEuclideanLin ((M ^ k).toEuclideanLin d₀) := by
        apply WithLp.ofLp_injective 2
        rw [pow_succ', toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
          toEuclideanLin_apply_coord, Matrix.mulVec_mulVec]
      rw [hcomp, pow_succ', mul_assoc]
      have hM_le : ‖M.toEuclideanLin ((M ^ k).toEuclideanLin d₀)‖ ≤
          opNormMat Q * ‖(M ^ k).toEuclideanLin d₀‖ := by
        have heq : M.toEuclideanLin ((M ^ k).toEuclideanLin d₀) =
            -((nullProj A K * Q).toEuclideanLin ((M ^ k).toEuclideanLin d₀)) := by
          apply WithLp.ofLp_injective 2; simp [M]
        rw [heq, norm_neg]
        exact norm_nullProj_mul_apply_le Q A K _
      exact hM_le.trans (mul_le_mul_of_nonneg_left ih (opNormMat_nonneg Q))
  have ha_bd : ∀ k : ℕ, |a k| ≤ (‖w‖ * ‖d₀‖) * (opNormMat Q) ^ k := fun k ↦
    (abs_real_inner_le_norm w _).trans
      ((mul_le_mul_of_nonneg_left (hM_bd k) (norm_nonneg w)).trans_eq (by ring))
  refine analyticOnNhd_univ_of_affine_hasSum (α + ⟪w, x₀⟫_ℝ) ha_bd fun τ ↦ ?_
  have hdiff : α + ⟪w, candidateCurve Q A b c x₀ K τ⟫_ℝ - (α + ⟪w, x₀⟫_ℝ) =
      ⟪w, (intExpNegNullProjQ Q A K τ).toEuclideanLin d₀⟫_ℝ := by
    rw [candidateCurve_def, inner_add_right]; ring
  rw [hdiff]
  have hhas := (hasSum_intExpNegNullProjQ Q A K d₀ τ).mapL (innerSL ℝ w)
  refine hhas.congr_fun fun k ↦ ?_
  simp only [a, M, innerSL_apply_apply, inner_smul_right]

private lemma deriv_of_const_mulVec_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y y' : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ} {i : Fin m} {t : ℝ}
    (hconst : ∀ τ : ℝ, (A *ᵥ (y τ).ofLp) i = c)
    (hderiv : HasDerivAt y (y' t) t) : (A *ᵥ (y' t).ofLp) i = 0 := by
  have hd_const : HasDerivAt (fun τ ↦ (A *ᵥ (y τ).ofLp) i) 0 t := by
    rw [show (fun τ ↦ (A *ᵥ (y τ).ofLp) i) = fun _ ↦ c from funext hconst]
    exact hasDerivAt_const t c
  have hd_inner : HasDerivAt (fun τ ↦ (A *ᵥ (y τ).ofLp) i) ((A *ᵥ (y' t).ofLp) i) t := by
    have h1 := (hasDerivAt_const t (rowVec A i)).inner ℝ hderiv
    simp_rw [inner_rowVec_left, inner_zero_left, add_zero] at h1
    exact h1
  exact hd_inner.unique hd_const

/-! ### Global Piecewise Iteration -/

section GlobalPieces
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Single step of the global piecewise iteration `\label{eq:global_iteration}` with `(LI)`
multiplier selector `pSel`. Stops cleanly (`τ = ⊤`) when `grazingTauStar = ⊤`. -/
def globalNext (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (st : EuclideanSpace ℝ (Fin n) × ℝ≥0∞) : EuclideanSpace ℝ (Fin n) × ℝ≥0∞ :=
  if st.2 = ⊤ then (st.1, ⊤)
  else
    let d := slowDirection Q A b c st.1
    let p := pSel st.1
    let K := grazingActiveSet Q A d (activeSet p) (grazingSet Q A b c st.1 p)
    let step := grazingTauStar Q A b c st.1 K
    if step = ⊤ then (st.1, ⊤)
    else (candidateCurve Q A b c st.1 K step.toReal, st.2 + step)

/-- `k`-th breakpoint state `(x^{(k)}, τ^{(k)})` of `\label{eq:global_iteration}`. -/
def globalPair (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) × ℝ≥0∞ :=
  (globalNext Q A b c pSel)^[k] (x₀, 0)

/-- `k`-th breakpoint state `x^{(k)}`. -/
def globalX (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (globalPair Q A b c pSel x₀ k).1

/-- `k`-th breakpoint time `τ^{(k)} : ℝ≥0∞`. -/
def globalTau (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ≥0∞ :=
  (globalPair Q A b c pSel x₀ k).2

/-- Initial velocity `d^{(k)} = d(x^{(k)})` on the `k`-th piece. -/
def globalDir (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  slowDirection Q A b c (globalX Q A b c pSel x₀ k)

/-- Piece active set `J_*^{(k)}` on the `k`-th piece. -/
def globalJ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Finset (Fin m) :=
  let x := globalX Q A b c pSel x₀ k
  let p := pSel x
  grazingActiveSet Q A (slowDirection Q A b c x) (activeSet p) (grazingSet Q A b c x p)

/-- Riding set `R^{(k)}` on the `k`-th piece. -/
def globalR (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Finset (Fin m) :=
  let x := globalX Q A b c pSel x₀ k
  let p := pSel x
  grazingRidingSet Q A (slowDirection Q A b c x) (activeSet p) (grazingSet Q A b c x p)

/-- Piece duration `τ_*^{(k)} = τ_*^+(x^{(k)})` in `ℝ≥0∞`. -/
def globalTauStar (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ≥0∞ :=
  grazingTauStar Q A b c (globalX Q A b c pSel x₀ k) (globalJ Q A b c pSel x₀ k)

@[simp] theorem globalX_zero (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    globalX Q A b c pSel x₀ 0 = x₀ := by
  rw [globalX, globalPair, Function.iterate_zero_apply]

@[simp] theorem globalTau_zero (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    globalTau Q A b c pSel x₀ 0 = 0 := by
  rw [globalTau, globalPair, Function.iterate_zero_apply]

theorem globalPair_succ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    globalPair Q A b c pSel x₀ (k + 1) =
      globalNext Q A b c pSel (globalPair Q A b c pSel x₀ k) :=
  Function.iterate_succ_apply' _ _ _

theorem globalTau_succ_of_ne_top {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {k : ℕ}
    (hk : globalTau Q A b c pSel x₀ k ≠ ⊤) :
    globalTau Q A b c pSel x₀ (k + 1) =
      globalTau Q A b c pSel x₀ k + globalTauStar Q A b c pSel x₀ k := by
  dsimp only [globalTau] at hk ⊢
  rw [globalPair_succ, globalNext]
  split_ifs with h1
  · exact absurd h1 hk
  · dsimp only
    split_ifs with h2
    · change ⊤ = (globalPair Q A b c pSel x₀ k).2 + globalTauStar Q A b c pSel x₀ k
      have hstar : globalTauStar Q A b c pSel x₀ k = ⊤ := h2
      rw [hstar, add_top]
    · rfl

theorem globalX_succ_of_ne_top {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {k : ℕ}
    (hk1 : globalTau Q A b c pSel x₀ (k + 1) ≠ ⊤) :
    globalTau Q A b c pSel x₀ k ≠ ⊤ ∧
    globalTauStar Q A b c pSel x₀ k ≠ ⊤ ∧
    globalX Q A b c pSel x₀ (k + 1) =
      candidateCurve Q A b c (globalX Q A b c pSel x₀ k) (globalJ Q A b c pSel x₀ k)
        (globalTauStar Q A b c pSel x₀ k).toReal := by
  have hk : globalTau Q A b c pSel x₀ k ≠ ⊤ := by
    intro htop
    dsimp only [globalTau] at hk1 htop
    rw [globalPair_succ, globalNext, htop] at hk1
    exact hk1 rfl
  have htau := globalTau_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (x₀ := x₀) hk
  have hstep : globalTauStar Q A b c pSel x₀ k ≠ ⊤ := by
    intro htop; rw [htop, add_top] at htau; exact hk1 htau
  refine ⟨hk, hstep, ?_⟩
  dsimp only [globalX]
  rw [globalPair_succ, globalNext]
  split_ifs with h1
  · exact absurd h1 hk
  · dsimp only
    split_ifs with h2
    · exact absurd h2 hstep
    · rfl

theorem globalTau_ne_top_of_le {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {j k : ℕ}
    (hjk : j ≤ k) (hk : globalTau Q A b c pSel x₀ k ≠ ⊤) :
    globalTau Q A b c pSel x₀ j ≠ ⊤ := by
  have hdiff : ∀ d : ℕ, globalTau Q A b c pSel x₀ (j + d) ≠ ⊤ →
      globalTau Q A b c pSel x₀ j ≠ ⊤ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hjd
      apply ih
      by_contra htop
      dsimp only [globalTau] at hjd htop
      rw [← Nat.add_assoc, globalPair_succ, globalNext, htop] at hjd
      exact hjd rfl
  rw [← Nat.add_sub_of_le hjk] at hk
  exact hdiff (k - j) hk

/-- When `d(x) = 0` at a feasible point `x ∈ C` with `(LI)` multiplier `p`, the grazing piece
duration `grazingTauStar` is `⊤`. -/
theorem grazingTauStar_eq_top_of_slowDirection_eq_zero {p₀ : Fin m → ℝ}
    (hx : x₀ ∈ qpPolyhedron A b) (hd0 : slowDirection Q A b c x₀ = 0) :
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A (slowDirection Q A b c x₀) J G
    grazingTauStar Q A b c x₀ K = ⊤ := by
  intro J G K
  have hcand_const : ∀ τ : ℝ, candidateCurve Q A b c x₀ K τ = x₀ := fun τ ↦ by
    simp [candidateCurve_def, hd0]
  have hfeas : grazingTauFeas Q A b c x₀ K = ⊤ := by
    rw [grazingTauFeas_def]
    convert sInf_empty using 2
    ext τ
    simp only [mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
    rintro ⟨_, _, i, _, ⟨s, _, hs⟩, heq⟩
    rw [hcand_const τ.toReal] at heq
    rw [hcand_const s] at hs
    exact hs heq
  have hJ : grazingTauJ Q A b c x₀ K = ⊤ := by
    rw [grazingTauJ_def]
    convert sInf_empty using 2
    ext τ
    simp only [mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
    rintro ⟨_, _, _, hnot⟩
    rw [grazingNormalPart_def, hcand_const, hd0, map_zero, sub_zero] at hnot
    have hsn : -quadGrad Q c x₀ = slowNormal Q A b c x₀ := by
      have hm := (moreau_decomp_qp Q c hx).1
      rwa [hd0, add_zero] at hm
    rw [hsn] at hnot
    exact hnot (moreau_decomp_qp Q c hx).2.2.2.1
  rw [grazingTauStar_def, hfeas, hJ, min_self]

/-- Core global induction: for any finite stage `globalTau ... k ≠ ⊤`, `globalX ... k ∈ C`,
`globalX ... k = slowSolution Q A b c x₀ (globalTau ... k).toReal`, and the `k`-th piece of
`slowSolution` equals `candidateCurve`. -/
theorem eq_global_solution (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) :
    ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤ →
      globalX Q A b c pSel x₀ k ∈ qpPolyhedron A b ∧
      globalX Q A b c pSel x₀ k =
        slowSolution Q A b c x₀ (globalTau Q A b c pSel x₀ k).toReal ∧
      0 < globalTauStar Q A b c pSel x₀ k ∧
      ∀ τ : ℝ, (globalTau Q A b c pSel x₀ k).toReal ≤ τ →
        ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) →
        slowSolution Q A b c x₀ τ =
          candidateCurve Q A b c (globalX Q A b c pSel x₀ k) (globalJ Q A b c pSel x₀ k)
            (τ - (globalTau Q A b c pSel x₀ k).toReal) ∧
        HasDerivWithinAt (slowSolution Q A b c x₀)
          ((expNegNullProjQ Q A (globalJ Q A b c pSel x₀ k)
            (τ - (globalTau Q A b c pSel x₀ k).toReal)).toEuclideanLin
            (globalDir Q A b c pSel x₀ k)) (Ici τ) τ := by
  intro k
  induction k with
  | zero =>
    intro _
    have hp0 := hpSel x₀ hx₀
    have hloc := thm_scc_local hQ hx₀ hp0
    have htau_succ : globalTau Q A b c pSel x₀ 1 = globalTauStar Q A b c pSel x₀ 0 := by
      rw [globalTau_succ_of_ne_top (by simp), globalTau_zero, zero_add]
    refine ⟨hx₀, by simp, hloc.2.2.1.1, fun τ hτ0 hτ1 ↦ ?_⟩
    rw [globalTau_zero, ENNReal.toReal_zero] at hτ0 ⊢
    rw [htau_succ] at hτ1
    simpa [sub_zero, globalX_zero, globalJ, globalDir] using hloc.2.2.1.2.1 τ hτ0 hτ1
  | succ k ih =>
    intro hk1
    obtain ⟨hk, hstep, hx_succ⟩ :=
      globalX_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (pSel := pSel) (x₀ := x₀) hk1
    obtain ⟨hxk_mem, hxk_eq, hstep_pos, hpiece_k⟩ := ih hk
    have hτk_nn : 0 ≤ (globalTau Q A b c pSel x₀ k).toReal := ENNReal.toReal_nonneg
    have hstep_nn : 0 ≤ (globalTauStar Q A b c pSel x₀ k).toReal := ENNReal.toReal_nonneg
    have hτ1_eq : (globalTau Q A b c pSel x₀ (k + 1)).toReal =
        (globalTau Q A b c pSel x₀ k).toReal + (globalTauStar Q A b c pSel x₀ k).toReal := by
      rw [globalTau_succ_of_ne_top hk, ENNReal.toReal_add hk hstep]
    have hx_cont_slow :
        Tendsto (slowSolution Q A b c x₀) (𝓝[<] (globalTau Q A b c pSel x₀ (k + 1)).toReal)
          (𝓝 (slowSolution Q A b c x₀ (globalTau Q A b c pSel x₀ (k + 1)).toReal)) := by
      refine (((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn _
        ENNReal.toReal_nonneg).mono_of_mem_nhdsWithin ?_).tendsto
      have hpos1 : 0 < globalTau Q A b c pSel x₀ (k + 1) := by
        rw [globalTau_succ_of_ne_top hk]
        exact lt_of_lt_of_le hstep_pos le_add_self
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (ENNReal.toReal_pos hpos1.ne' hk1))] with s hs
      exact (mem_Ioi.mp hs).le
    have hx_cont_cand :
        Tendsto (fun τ ↦ candidateCurve Q A b c (globalX Q A b c pSel x₀ k)
            (globalJ Q A b c pSel x₀ k) (τ - (globalTau Q A b c pSel x₀ k).toReal))
          (𝓝[<] (globalTau Q A b c pSel x₀ (k + 1)).toReal)
          (𝓝 (globalX Q A b c pSel x₀ (k + 1))) := by
      have hval : (globalTau Q A b c pSel x₀ (k + 1)).toReal -
          (globalTau Q A b c pSel x₀ k).toReal = (globalTauStar Q A b c pSel x₀ k).toReal := by
        rw [hτ1_eq]; ring
      rw [hx_succ, ← hval]
      exact (((continuous_candidateCurve Q A b c (globalX Q A b c pSel x₀ k)
        (globalJ Q A b c pSel x₀ k)).comp
        (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hev_eq : slowSolution Q A b c x₀ =ᶠ[𝓝[<] (globalTau Q A b c pSel x₀ (k + 1)).toReal]
        fun τ ↦ candidateCurve Q A b c (globalX Q A b c pSel x₀ k) (globalJ Q A b c pSel x₀ k)
          (τ - (globalTau Q A b c pSel x₀ k).toReal) := by
      have hτk_lt : (globalTau Q A b c pSel x₀ k).toReal <
          (globalTau Q A b c pSel x₀ (k + 1)).toReal := by
        rw [hτ1_eq]; exact lt_add_of_pos_right _ (ENNReal.toReal_pos hstep_pos.ne' hstep)
      filter_upwards [Ico_mem_nhdsLT hτk_lt] with s hs
      exact (hpiece_k s hs.1 ((ENNReal.ofReal_lt_iff_lt_toReal (hτk_nn.trans hs.1) hk1).mpr
        hs.2)).1
    have hx1_eq : globalX Q A b c pSel x₀ (k + 1) =
        slowSolution Q A b c x₀ (globalTau Q A b c pSel x₀ (k + 1)).toReal :=
      tendsto_nhds_unique hx_cont_cand (hx_cont_slow.congr' hev_eq)
    have hx1_mem : globalX Q A b c pSel x₀ (k + 1) ∈ qpPolyhedron A b := by
      rw [hx1_eq]; exact slowSolution_mem_qpPolyhedron hQ c hx₀ ENNReal.toReal_nonneg
    have hloc := thm_scc_local hQ hx1_mem (hpSel _ hx1_mem)
    refine ⟨hx1_mem, hx1_eq, hloc.2.2.1.1, fun τ hτ1 hτ2 ↦ ?_⟩
    set τ1 := (globalTau Q A b c pSel x₀ (k + 1)).toReal
    have hshift : EqOn (slowSolution Q A b c x₀)
        (fun s ↦ slowSolution Q A b c (globalX Q A b c pSel x₀ (k + 1)) (s - τ1)) (Ici τ1) := by
      intro s hs
      have hs1 : τ1 ≤ s := hs
      have hsplit : s = τ1 + (s - τ1) := by ring
      conv_lhs => rw [hsplit, slowSolution_add hQ c hx₀ ENNReal.toReal_nonneg (sub_nonneg.mpr hs1),
        ← hx1_eq]
    have hsub_lt : ENNReal.ofReal (τ - τ1) < globalTauStar Q A b c pSel x₀ (k + 1) := by
      rw [globalTau_succ_of_ne_top hk1] at hτ2
      rcases eq_or_ne (globalTauStar Q A b c pSel x₀ (k + 1)) ⊤ with htop | hfin
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hτ2' := (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ1)
          (by simp [hk1, hfin])).mp hτ2
        rw [ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hτ1) hfin]
        rw [ENNReal.toReal_add hk1 hfin] at hτ2'
        linarith
    obtain ⟨hsol, hderiv⟩ := hloc.2.2.1.2.1 (τ - τ1) (sub_nonneg.mpr hτ1) hsub_lt
    refine ⟨(hshift hτ1).trans hsol, ?_⟩
    have hcomp := hderiv.scomp τ ((hasDerivAt_id' τ).sub_const τ1).hasDerivWithinAt
      (fun s hs ↦ mem_Ici.mpr (sub_le_sub_right (mem_Ici.mp hs) τ1))
    have hmap : slowSolution Q A b c x₀ =ᶠ[𝓝[Ici τ] τ]
        fun s ↦ slowSolution Q A b c (globalX Q A b c pSel x₀ (k + 1)) (s - τ1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hshift (hτ1.trans hs)
    refine (hcomp.congr_of_eventuallyEq hmap (hshift hτ1)).congr_deriv ?_
    rw [one_smul]
    rw [globalJ, globalDir]

theorem slowDirection_ne_zero_of_succ_ne_top (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) {k : ℕ}
    (hk1 : globalTau Q A b c pSel x₀ (k + 1) ≠ ⊤) :
    globalDir Q A b c pSel x₀ k ≠ 0 := by
  obtain ⟨hk, hstep, _⟩ :=
    globalX_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (pSel := pSel) (x₀ := x₀) hk1
  have hmem := (eq_global_solution hQ hx₀ hpSel k hk).1
  intro hd0
  exact hstep (grazingTauStar_eq_top_of_slowDirection_eq_zero hmem hd0)

/-- Breakpoint times `(globalTau ... k).toReal` are strictly increasing on all finite stages. -/
theorem strictMono_globalTau (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) :
    StrictMono (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨hk, hstep, _⟩ :=
      globalX_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (pSel := pSel) (x₀ := x₀)
        (hinf (k + 1))
    have hpos := (eq_global_solution hQ hx₀ hpSel k hk).2.2.1
    rw [globalTau_succ_of_ne_top hk, ENNReal.toReal_add hk hstep]
    exact lt_add_of_pos_right _ (ENNReal.toReal_pos hpos.ne' hstep)

/-- Exponential-velocity identity on the `k`-th piece of `slowSolution`. -/
theorem slowDirection_eq_expNegNullProjQ_on_piece (hQ : Q.PosSemidef)
    (hx₀ : x₀ ∈ qpPolyhedron A b) {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) {k : ℕ}
    (hk : globalTau Q A b c pSel x₀ k ≠ ⊤) {τ : ℝ}
    (hτ1 : (globalTau Q A b c pSel x₀ k).toReal ≤ τ)
    (hτ2 : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1)) :
    slowDirection Q A b c (slowSolution Q A b c x₀ τ) =
      (expNegNullProjQ Q A (globalJ Q A b c pSel x₀ k)
        (τ - (globalTau Q A b c pSel x₀ k).toReal)).toEuclideanLin
        (globalDir Q A b c pSel x₀ k) := by
  have hderiv := ((eq_global_solution hQ hx₀ hpSel k hk).2.2.2 τ hτ1 hτ2).2
  have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg.trans hτ1
  rw [← derivWithin_slowSolution hQ c hx₀ hτ_nn]
  exact hderiv.derivWithin (uniqueDiffWithinAt_Ici τ)

end GlobalPieces

/-! ### Piece Dynamics and Event Exclusion -/

section PiecesAndEvents
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Affine gradient `a_{B,j} ∈ ℝⁿ` of `x ↦ (lsMultiplier Q A c x B) j`:
`lsMultiplier Q A c x B j - lsMultiplier Q A c y B j = ⟪leaveGrad Q A B j, x - y⟫_ℝ`. -/
def leaveGrad (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin m)) (j : B) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-(((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B * Q) j))

theorem leaveGrad_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin m)) (j : B) :
    leaveGrad Q A B j =
      WithLp.toLp 2 (-(((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ *
        submatrixRows A B * Q) j)) := by
  rw [leaveGrad]

theorem lsMultiplier_sub_eq_inner (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x y : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin m)) (j : B) :
    lsMultiplier Q A c x B j - lsMultiplier Q A c y B j = ⟪leaveGrad Q A B j, x - y⟫_ℝ := by
  rw [lsMultiplier_def, lsMultiplier_def, Pi.neg_apply, Pi.neg_apply]
  have hsub : -(((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ
        (quadGrad Q c x).ofLp) j -
      -(((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ
        (quadGrad Q c y).ofLp) j =
      -(((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B * Q) *ᵥ
        (x - y).ofLp) j := by
    rw [neg_sub_neg, ← neg_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub,
      ← WithLp.ofLp_sub, quadGrad_sub, toEuclideanLin_apply_coord, Matrix.mulVec_mulVec]
  rw [hsub, leaveGrad_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma normal_basis_eq_lsMultiplier {p₀ : Fin m → ℝ}
    (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsLINNLSSolution Q A b c x₀ p₀)
    {B : Finset (Fin m)}
    (hB_sub : B ⊆ grazingActiveSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
        (grazingSet Q A b c x₀ p₀) ∪
      grazingRidingSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
        (grazingSet Q A b c x₀ p₀))
    (hB_li : HasLinearIndependentRows A B)
    (hB_span : Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) =
      Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((grazingActiveSet Q A
        (slowDirection Q A b c x₀) (activeSet p₀) (grazingSet Q A b c x₀ p₀) ∪
        grazingRidingSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
          (grazingSet Q A b c x₀ p₀) : Finset (Fin m)) : Set (Fin m))))
    (τ : ℝ) :
    let K := grazingActiveSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
      (grazingSet Q A b c x₀ p₀)
    ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ
        (grazingNormalPart Q A b c x₀ K τ).ofLp =
      lsMultiplier Q A c (candidateCurve Q A b c x₀ K τ) B ∧
    grazingNormalPart Q A b c x₀ K τ =
      (submatrixRows A B)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (lsMultiplier Q A c (candidateCurve Q A b c x₀ K τ) B)) := by
  intro K
  set d₀ := slowDirection Q A b c x₀
  set J := activeSet p₀
  set G := grazingSet Q A b c x₀ p₀
  set R := grazingRidingSet Q A d₀ J G
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hJK : J ⊆ K := subset_grazingActiveSet Q A d₀ J G
  have hKJG : K ⊆ J ∪ G := grazingActiveSet_subset Q A d₀ J G
  have hJE : J ⊆ equicorrelationSet A b x₀ :=
    activeSet_subset_equicorrelationSet (isNNLSSolution_iff.mp hp₀_sol).1
  have hGE : G ⊆ equicorrelationSet A b x₀ := fun i hi ↦ (mem_grazingSet_iff.mp hi).1
  have hKE : K ⊆ equicorrelationSet A b x₀ := hKJG.trans (Finset.union_subset hJE hGE)
  have hdK : ∀ i ∈ K, (A *ᵥ d₀.ofLp) i = 0 := fun i hiK ↦ by
    rcases Finset.mem_union.mp (hKJG hiK) with hiJ | hiG
    · exact nnls_kkt_active_zero hx₀ hp₀_sol hiJ
    · exact (mem_grazingSet_iff.mp hiG).2.2
  have hact := eq_active_piece hx₀ hp₀
  have hconst_KR : ∀ i ∈ K ∪ R, ∀ s : ℝ,
      (A *ᵥ (candidateCurve Q A b c x₀ K s).ofLp) i = b i := fun i hi s ↦ by
    rcases Finset.mem_union.mp hi with hiK | hiR
    · exact mulVec_grazingCand_of_mem hKE hdK s i hiK
    · exact hact.1 i hiR s
  have hderiv_zero : ∀ i ∈ B,
      (A *ᵥ ((expNegNullProjQ Q A K τ).toEuclideanLin d₀).ofLp) i = 0 := fun i hiB ↦
    deriv_of_const_mulVec_sub (hconst_KR i (hB_sub hiB))
      (y' := fun s ↦ (expNegNullProjQ Q A K s).toEuclideanLin d₀)
      (hasDerivAt_candidateCurve Q A b c x₀ K τ)
  have hsub_y' : submatrixRows A B *ᵥ
      ((expNegNullProjQ Q A K τ).toEuclideanLin d₀).ofLp = 0 := by
    ext j; rw [submatrixRows_mulVec_apply, Pi.zero_apply]; exact hderiv_zero j.1 j.2
  have hls_eq :
      ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ
        (grazingNormalPart Q A b c x₀ K τ).ofLp =
      lsMultiplier Q A c (candidateCurve Q A b c x₀ K τ) B := by
    have hzero_term : ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ
        ((expNegNullProjQ Q A K τ).toEuclideanLin d₀).ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub_y', Matrix.mulVec_zero]
    rw [grazingNormalPart_def, WithLp.ofLp_sub, WithLp.ofLp_neg, Matrix.mulVec_sub,
      Matrix.mulVec_neg, show slowDirection Q A b c x₀ = d₀ from rfl, hzero_term, sub_zero,
      lsMultiplier_def]
  have hn_span : grazingNormalPart Q A b c x₀ K τ ∈
      Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) := by
    rw [hB_span]
    obtain ⟨u, hu⟩ := grazingNormalPart_mem_range_transpose hx₀ hp₀_sol hJK hdK τ
    have hn_eq : grazingNormalPart Q A b c x₀ K τ =
        (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 u) := by
      apply WithLp.ofLp_injective 2; exact hu.symm
    rw [hn_eq, transpose_submatrixRows_toEuclideanLin]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j.1, Finset.mem_coe.mpr (Finset.mem_union_left R j.2), rfl⟩)
  rw [Submodule.mem_span_image_iff_exists_fun] at hn_span
  obtain ⟨t, htB, c', hc'⟩ := hn_span
  let w : B → ℝ := fun j ↦ if hj : j.1 ∈ t then c' ⟨j.1, hj⟩ else 0
  have hn_B : grazingNormalPart Q A b c x₀ K τ =
      (submatrixRows A B)ᵀ.toEuclideanLin (WithLp.toLp 2 w) := by
    rw [transpose_submatrixRows_toEuclideanLin, ← hc']
    let f : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      if hi : i ∈ t then c' ⟨i, hi⟩ • rowVec A i else 0
    have hL : ∑ i : t, c' i • rowVec A i.1 = ∑ i ∈ t, f i := by
      rw [← Finset.sum_coe_sort t f]; exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
    have hR : ∑ j : B, w j • rowVec A j.1 = ∑ i ∈ B, f i := by
      rw [← Finset.sum_coe_sort B f]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w, f]; split_ifs <;> simp
    rw [hL, hR]
    exact Finset.sum_subset htB fun i _ hi ↦ by simp [f, hi]
  have hw_eq : w = lsMultiplier Q A c (candidateCurve Q A b c x₀ K τ) B := by
    rw [← hls_eq]
    have hcoord : (grazingNormalPart Q A b c x₀ K τ).ofLp = (submatrixRows A B)ᵀ *ᵥ w := by
      simpa [toEuclideanLin_apply_coord] using congrArg WithLp.ofLp hn_B
    have hdet : IsUnit (submatrixRows A B * (submatrixRows A B)ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram_of_hasLinearIndependentRows hB_li)
    rw [hcoord, Matrix.mulVec_mulVec, Matrix.mul_assoc _ (submatrixRows A B),
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact ⟨hls_eq, by rw [← hw_eq]; exact hn_B⟩

/-- Piece dynamics and enter/leave event dichotomy: on any piece `[τ^{(k)}, τ^{(k+1)})` of the
global iteration, part `(i)` gives active constraints, `d(x(τ)) = -P^⊥_J ∇f(x(τ)) ∈ ker(A_J)`,
riding-set equicorrelation, normal-cone membership in `N^{(k)}`, and endpoint continuity when
`τ^{(k+1)} < ∞`; part `(ii)` shows every finite breakpoint realizes either an enter event or a leave
event. -/
theorem lem_pieces_flow (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) {k : ℕ}
    (hk : globalTau Q A b c pSel x₀ k ≠ ⊤) :
    let x := slowSolution Q A b c x₀
    let τk := (globalTau Q A b c pSel x₀ k).toReal
    let τNext := globalTau Q A b c pSel x₀ (k + 1)
    let J := globalJ Q A b c pSel x₀ k
    let R := globalR Q A b c pSel x₀ k
    let N := activeRowCone A (J ∪ R)
    ((∀ τ : ℝ, τk ≤ τ → ENNReal.ofReal τ < τNext →
        (∀ i ∈ J, (A *ᵥ (x τ).ofLp) i = b i) ∧
        slowDirection Q A b c (x τ) = -(nullProj A J).toEuclideanLin (quadGrad Q c (x τ)) ∧
        (∀ i ∈ J, (A *ᵥ (slowDirection Q A b c (x τ)).ofLp) i = 0)) ∧
      (∀ τ : ℝ, τk < τ → ENNReal.ofReal τ < τNext →
        equicorrelationSet A b (x τ) = J ∪ R ∧
        (∀ i ∈ J ∪ R, (A *ᵥ (slowDirection Q A b c (x τ)).ofLp) i = 0) ∧
        -quadGrad Q c (x τ) - slowDirection Q A b c (x τ) ∈ N) ∧
      (τNext ≠ ⊤ →
        let xNext := globalX Q A b c pSel x₀ (k + 1)
        (∀ i ∈ J ∪ R, (A *ᵥ xNext.ofLp) i = b i) ∧
        Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) (𝓝[<] τNext.toReal)
          (𝓝 (-(nullProj A J).toEuclideanLin (quadGrad Q c xNext))) ∧
        (∀ i ∈ J ∪ R,
          (A *ᵥ ((-(nullProj A J).toEuclideanLin (quadGrad Q c xNext))).ofLp) i = 0) ∧
        -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin (quadGrad Q c xNext) ∈
          N)) ∧
    (τNext ≠ ⊤ →
      let xNext := globalX Q A b c pSel x₀ (k + 1)
      (∃ i : Fin m, i ∉ J ∧
        (∀ τ : ℝ, τk < τ → ENNReal.ofReal τ < τNext → (A *ᵥ (x τ).ofLp) i < b i) ∧
        (A *ᵥ xNext.ofLp) i = b i) ∨
      (∃ (B : Finset (Fin m)) (i : Fin m) (hiB : i ∈ B),
        B ⊆ J ∪ R ∧ HasLinearIndependentRows A B ∧
        Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) =
          Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R) : Set (Fin m))) ∧
        (∃ τ : ℝ, τk < τ ∧ ENNReal.ofReal τ < τNext ∧
          lsMultiplier Q A c (x τ) B ⟨i, hiB⟩ ≠ 0) ∧
        lsMultiplier Q A c xNext B ⟨i, hiB⟩ = 0)) := by
  intro x τk τNext J R N
  set xk := globalX Q A b c pSel x₀ k
  obtain ⟨hxk_mem, _, hstep_pos, hpiece⟩ := eq_global_solution hQ hx₀ hpSel k hk
  have hpk := hpSel xk hxk_mem
  have hpk_sol := (isLINNLSSolution_iff.mp hpk).1
  have hact := eq_active_piece hxk_mem hpk
  have hJK : activeSet (pSel xk) ⊆ J := subset_grazingActiveSet Q A _ _ _
  have hKJG : J ⊆ activeSet (pSel xk) ∪ grazingSet Q A b c xk (pSel xk) :=
    grazingActiveSet_subset Q A _ _ _
  have hJE : activeSet (pSel xk) ⊆ equicorrelationSet A b xk :=
    activeSet_subset_equicorrelationSet (isNNLSSolution_iff.mp hpk_sol).1
  have hGE : grazingSet Q A b c xk (pSel xk) ⊆ equicorrelationSet A b xk := fun i hi ↦
    (mem_grazingSet_iff.mp hi).1
  have hJ_E : J ⊆ equicorrelationSet A b xk := hKJG.trans (Finset.union_subset hJE hGE)
  have hdJ : ∀ i ∈ J, (A *ᵥ (slowDirection Q A b c xk).ofLp) i = 0 := fun i hiJ ↦ by
    rcases Finset.mem_union.mp (hKJG hiJ) with hiA | hiG
    · exact nnls_kkt_active_zero hxk_mem hpk_sol hiA
    · exact (mem_grazingSet_iff.mp hiG).2.2
  have htau_succ : τNext = globalTau Q A b c pSel x₀ k + globalTauStar Q A b c pSel x₀ k :=
    globalTau_succ_of_ne_top hk
  have hstep_eq : globalTauStar Q A b c pSel x₀ k = grazingTauStar Q A b c xk J := by
    rw [globalTauStar]
  have hsub_lt : ∀ {τ : ℝ}, τk ≤ τ → ENNReal.ofReal τ < τNext →
      ENNReal.ofReal (τ - τk) < grazingTauStar Q A b c xk J := by
    intro τ hτ1 hτ2
    rcases eq_or_ne (globalTauStar Q A b c pSel x₀ k) ⊤ with htop | hfin
    · rw [← hstep_eq, htop]; exact ENNReal.ofReal_lt_top
    · have hτNext_fin : τNext ≠ ⊤ := by rw [htau_succ]; simp [hk, hfin]
      have hτ2' := (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ1)
        hτNext_fin).mp hτ2
      rw [htau_succ, ENNReal.toReal_add hk hfin] at hτ2'
      rw [← hstep_eq, ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hτ1) hfin]
      exact sub_lt_iff_lt_add'.mpr hτ2'
  have hsub_lt_feas : ∀ {τ : ℝ}, τk ≤ τ → ENNReal.ofReal τ < τNext →
      ENNReal.ofReal (τ - τk) < grazingTauFeas Q A b c xk J := fun hτ1 hτ2 ↦
    (hsub_lt hτ1 hτ2).trans_le (by rw [grazingTauStar_def]; exact min_le_left _ _)
  have hconst_JR : ∀ i ∈ J ∪ R, ∀ s : ℝ,
      (A *ᵥ (candidateCurve Q A b c xk J s).ofLp) i = b i := fun i hi s ↦ by
    rcases Finset.mem_union.mp hi with hiJ | hiR
    · exact mulVec_grazingCand_of_mem hJ_E hdJ s i hiJ
    · exact hact.1 i hiR s
  have hpiece_i1 : ∀ τ : ℝ, τk ≤ τ → ENNReal.ofReal τ < τNext →
      (∀ i ∈ J, (A *ᵥ (x τ).ofLp) i = b i) ∧
      slowDirection Q A b c (x τ) = -(nullProj A J).toEuclideanLin (quadGrad Q c (x τ)) ∧
      (∀ i ∈ J, (A *ᵥ (slowDirection Q A b c (x τ)).ofLp) i = 0) := fun τ hτ1 hτ2 ↦ by
    have hsol := (hpiece τ hτ1 hτ2).1
    have hvel := slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hk hτ1 hτ2
    have hderiv := deriv_grazingCand_eq hxk_mem hpk_sol hJK hdJ (τ - τk)
    refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · dsimp only [x]; rw [hsol]; exact mulVec_grazingCand_of_mem hJ_E hdJ (τ - τk) i hi
    · have h := hvel.trans hderiv
      dsimp only [x]
      rwa [← hsol] at h
    · rw [hvel.trans hderiv, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
        mulVec_nullProj_apply_of_mem hi, neg_zero]
  have hpiece_i2 : ∀ τ : ℝ, τk < τ → ENNReal.ofReal τ < τNext →
      equicorrelationSet A b (x τ) = J ∪ R ∧
      (∀ i ∈ J ∪ R, (A *ᵥ (slowDirection Q A b c (x τ)).ofLp) i = 0) ∧
      -quadGrad Q c (x τ) - slowDirection Q A b c (x τ) ∈ N := fun τ hτ1 hτ2 ↦ by
    have hsol := (hpiece τ hτ1.le hτ2).1
    have hE := (hact.2.2.2 (τ - τk) (sub_pos.mpr hτ1) (hsub_lt_feas hτ1.le hτ2)).2
    have hvel := slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hk hτ1.le hτ2
    have hderiv_JR : ∀ i ∈ J ∪ R, (A *ᵥ (slowDirection Q A b c (x τ)).ofLp) i = 0 :=
      fun i hi ↦ by
        dsimp only [x] at hvel ⊢
        rw [hvel]
        exact deriv_of_const_mulVec_sub (hconst_JR i hi)
          (y' := fun s ↦ (expNegNullProjQ Q A J s).toEuclideanLin (slowDirection Q A b c xk))
          (hasDerivAt_candidateCurve Q A b c xk J (τ - τk))
    have hxτ_mem := slowSolution_mem_qpPolyhedron hQ c hx₀ (ENNReal.toReal_nonneg.trans hτ1.le)
    have hsn_nc : -quadGrad Q c (x τ) - slowDirection Q A b c (x τ) ∈
        Optimization.normalCone (qpPolyhedron A b) (x τ) := by
      have hm := (moreau_decomp_qp Q c hxτ_mem).1
      have hsn : -quadGrad Q c (x τ) - slowDirection Q A b c (x τ) =
          slowNormal Q A b c (x τ) := by dsimp only [x]; rw [hm]; abel
      rw [hsn]; exact (moreau_decomp_qp Q c hxτ_mem).2.2.2.1
    have hE_x : equicorrelationSet A b (x τ) = J ∪ R := by
      dsimp only [x]; rw [hsol]; exact hE
    refine ⟨hE_x, hderiv_JR, ?_⟩
    obtain ⟨q, hq0, hqsupp, hqeq⟩ := (mem_normalCone_qpPolyhedron_iff hxτ_mem).mp hsn_nc
    rw [mem_activeRowCone_iff]
    refine ⟨q, hq0, fun i hi ↦ hqsupp i (by rwa [hE_x]), ?_⟩
    rw [hqeq, transpose_toEuclideanLin_toLp]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [hqsupp i (by rwa [hE_x])]).symm
  have hpiece_i3 : τNext ≠ ⊤ →
      let xNext := globalX Q A b c pSel x₀ (k + 1)
      (∀ i ∈ J ∪ R, (A *ᵥ xNext.ofLp) i = b i) ∧
      Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) (𝓝[<] τNext.toReal)
        (𝓝 (-(nullProj A J).toEuclideanLin (quadGrad Q c xNext))) ∧
      (∀ i ∈ J ∪ R,
        (A *ᵥ ((-(nullProj A J).toEuclideanLin (quadGrad Q c xNext))).ofLp) i = 0) ∧
      -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin (quadGrad Q c xNext) ∈ N := by
    intro hτNext_fin xNext
    obtain ⟨_, hstep_fin, hxNext_eq⟩ :=
      globalX_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (pSel := pSel) (x₀ := x₀)
        hτNext_fin
    have hτ_lt : τk < τNext.toReal := by
      rw [htau_succ, ENNReal.toReal_add hk hstep_fin]
      exact lt_add_of_pos_right _ (ENNReal.toReal_pos hstep_pos.ne' hstep_fin)
    have hτNext_sub : τNext.toReal - τk = (globalTauStar Q A b c pSel x₀ k).toReal := by
      rw [htau_succ, ENNReal.toReal_add hk hstep_fin]; ring
    have hJR_Next : ∀ i ∈ J ∪ R, (A *ᵥ xNext.ofLp) i = b i := fun i hi ↦ by
      dsimp only [xNext]; rw [hxNext_eq]; exact hconst_JR i hi _
    let dirCand : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
      -(nullProj A J).toEuclideanLin (quadGrad Q c (candidateCurve Q A b c xk J (τ - τk)))
    have hdirCand_cont : Continuous dirCand := by
      have hqg : Continuous (quadGrad Q c) := by
        have h : quadGrad Q c = fun z ↦ Q.toEuclideanLin z + c := funext (quadGrad_def Q c)
        rw [h]; exact Q.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
      exact ((nullProj A J).toEuclideanLin.continuous_of_finiteDimensional.comp
        (hqg.comp ((continuous_candidateCurve Q A b c xk J).comp
          (continuous_id.sub continuous_const)))).neg
    have hdirCand_ev : (fun τ ↦ slowDirection Q A b c (x τ)) =ᶠ[𝓝[<] τNext.toReal] dirCand := by
      filter_upwards [Ico_mem_nhdsLT hτ_lt] with τ hτ
      have hτ_lt_top : ENNReal.ofReal τ < τNext :=
        (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ.1) hτNext_fin).mpr hτ.2
      have hx_eq := (hpiece τ hτ.1 hτ_lt_top).1
      have h1 := (hpiece_i1 τ hτ.1 hτ_lt_top).2.1
      dsimp only [x, dirCand] at h1 ⊢
      rw [h1, hx_eq]
    have hdir_lim : Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) (𝓝[<] τNext.toReal)
        (𝓝 (-(nullProj A J).toEuclideanLin (quadGrad Q c xNext))) := by
      have hval : dirCand τNext.toReal =
          -(nullProj A J).toEuclideanLin (quadGrad Q c xNext) := by
        dsimp only [dirCand, xNext]; rw [hτNext_sub, ← hxNext_eq]
      rw [← hval]
      exact (hdirCand_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hdirCand_ev.symm
    have hker_Next : ∀ i ∈ J ∪ R,
        (A *ᵥ ((-(nullProj A J).toEuclideanLin (quadGrad Q c xNext))).ofLp) i = 0 := by
      intro i hi
      dsimp only [xNext]
      rw [hxNext_eq, ← deriv_grazingCand_eq hxk_mem hpk_sol hJK hdJ _]
      exact deriv_of_const_mulVec_sub (hconst_JR i hi)
        (y' := fun s ↦ (expNegNullProjQ Q A J s).toEuclideanLin (slowDirection Q A b c xk))
        (hasDerivAt_candidateCurve Q A b c xk J _)
    have hnormal_Next :
        -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin
          (quadGrad Q c xNext) ∈ N := by
      set sStep := (globalTauStar Q A b c pSel x₀ k).toReal
      have hsStep_pos : 0 < sStep := ENNReal.toReal_pos hstep_pos.ne' hstep_fin
      dsimp only [xNext]
      rw [hxNext_eq, ← grazingNormalPart_eq_neg_one_sub_nullProj hxk_mem hpk_sol hJK hdJ sStep]
      have hmem_nhds : ∀ᶠ s in 𝓝[<] sStep, grazingNormalPart Q A b c xk J s ∈ N := by
        filter_upwards [Ioo_mem_nhdsLT hsStep_pos] with s hs
        have hs_tau1 : τk < τk + s := lt_add_of_pos_right τk hs.1
        have hτk_nn : 0 ≤ τk := ENNReal.toReal_nonneg
        have hs_tau2 : ENNReal.ofReal (τk + s) < τNext := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hs.1]) hτNext_fin, htau_succ,
            ENNReal.toReal_add hk hstep_fin]
          linarith [hs.2]
        have hx_eq := (hpiece (τk + s) hs_tau1.le hs_tau2).1
        have hvel := slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hk hs_tau1.le hs_tau2
        have hnc := (hpiece_i2 (τk + s) hs_tau1 hs_tau2).2.2
        rw [add_sub_cancel_left] at hx_eq hvel
        dsimp only [globalDir, x] at hvel hnc
        rw [hvel, hx_eq, ← grazingNormalPart_def] at hnc
        exact hnc
      exact (isClosed_activeRowCone A (J ∪ R)).mem_of_tendsto
        ((continuous_grazingNormalPart Q A b c xk J).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) hmem_nhds
    exact ⟨hJR_Next, hdir_lim, hker_Next, hnormal_Next⟩
  have hpiece_ii : τNext ≠ ⊤ →
      let xNext := globalX Q A b c pSel x₀ (k + 1)
      (∃ i : Fin m, i ∉ J ∧
        (∀ τ : ℝ, τk < τ → ENNReal.ofReal τ < τNext → (A *ᵥ (x τ).ofLp) i < b i) ∧
        (A *ᵥ xNext.ofLp) i = b i) ∨
      (∃ (B : Finset (Fin m)) (i : Fin m) (hiB : i ∈ B),
        B ⊆ J ∪ R ∧ HasLinearIndependentRows A B ∧
        Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) =
          Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R) : Set (Fin m))) ∧
        (∃ τ : ℝ, τk < τ ∧ ENNReal.ofReal τ < τNext ∧
          lsMultiplier Q A c (x τ) B ⟨i, hiB⟩ ≠ 0) ∧
        lsMultiplier Q A c xNext B ⟨i, hiB⟩ = 0) := by
    intro hτNext_fin xNext
    obtain ⟨_, hstep_fin, hxNext_eq⟩ :=
      globalX_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (pSel := pSel) (x₀ := x₀)
        hτNext_fin
    set step : ℝ≥0∞ := globalTauStar Q A b c pSel x₀ k
    have hstep_def : step = grazingTauStar Q A b c xk J := by
      change globalTauStar Q A b c pSel x₀ k = _; rw [globalTauStar]
    have hsStep_pos : 0 < step.toReal := ENNReal.toReal_pos hstep_pos.ne' hstep_fin
    rcases le_or_gt (grazingTauFeas Q A b c xk J) (grazingTauJ Q A b c xk J) with
        hfeas_le | hJ_lt
    · left
      have hfeas_eq : grazingTauFeas Q A b c xk J = step := by
        rw [hstep_def, grazingTauStar_def, min_eq_left hfeas_le]
      let S_feas : Set ℝ≥0∞ := {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ J,
        (∃ s : ℝ, 0 ≤ s ∧ (A *ᵥ (candidateCurve Q A b c xk J s).ofLp) i ≠ b i) ∧
        (A *ᵥ (candidateCurve Q A b c xk J τ.toReal).ofLp) i = b i}
      have hchoose : ∀ r : ℕ, ∃ τ ∈ S_feas,
          τ < ENNReal.ofReal (step.toReal + 1 / ((r : ℝ) + 1)) := fun r ↦ by
        refine sInf_lt_iff.mp ?_
        rw [← grazingTauFeas_def, hfeas_eq]
        conv_lhs => rw [← ENNReal.ofReal_toReal hstep_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (lt_add_of_pos_right _ (by positivity))
      choose t ht_mem ht_lt using hchoose
      choose idx hidx_not hidx_nc hidx_eq using fun r ↦ (ht_mem r).2.2
      obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
      obtain ⟨r₀, hr₀⟩ := hi_inf.nonempty
      have hi_not : i ∉ J := hr₀ ▸ hidx_not r₀
      have hi_nc : ∃ s : ℝ, 0 ≤ s ∧ (A *ᵥ (candidateCurve Q A b c xk J s).ofLp) i ≠ b i :=
        hr₀ ▸ hidx_nc r₀
      have hi_Next : (A *ᵥ xNext.ofLp) i = b i := by
        dsimp only [xNext]
        rw [hxNext_eq]
        let g : ℝ → ℝ := fun s ↦ (A *ᵥ (candidateCurve Q A b c xk J s).ofLp) i
        have hg_cont : Continuous g := by
          have heq : g = fun s ↦ ⟪rowVec A i, candidateCurve Q A b c xk J s⟫_ℝ :=
            funext fun s ↦ by simp [g]
          rw [heq]; exact (innerSL ℝ (rowVec A i)).continuous.comp
            (continuous_candidateCurve Q A b c xk J)
        by_contra hne
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
          (hg_cont.continuousAt (x := step.toReal)) |g step.toReal - b i|
          (abs_pos.mpr (sub_ne_zero.mpr hne))
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        obtain ⟨r, hr_mem, hr_gt⟩ := (Set.infinite_coe_iff.mp hi_inf).exists_gt N
        have hr_mem' : idx r = i := hr_mem
        have hstep_le : step ≤ t r := by
          rw [← hfeas_eq, grazingTauFeas_def]; exact sInf_le (ht_mem r)
        have ht_real_ge : step.toReal ≤ (t r).toReal :=
          ENNReal.toReal_mono (ht_mem r).2.1 hstep_le
        have ht_real_lt : (t r).toReal < step.toReal + 1 / ((r : ℝ) + 1) :=
          (ENNReal.lt_ofReal_iff_toReal_lt (ht_mem r).2.1).mp (ht_lt r)
        have hr_inv : 1 / ((r : ℝ) + 1) < δ := by
          have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have h1 : 1 / δ < (r : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N < r + 1))
          exact (div_lt_iff₀ hr_pos).mpr
            (by rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h1)
        have hdist : dist (t r).toReal step.toReal < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_real_ge)]
          linarith
        have hgd := hδ_ball hdist
        rw [Real.dist_eq] at hgd
        have hgeq : g (t r).toReal = b i := by dsimp only [g]; exact hr_mem' ▸ hidx_eq r
        rw [hgeq] at hgd
        exact hgd.ne (abs_sub_comm _ _)
      refine ⟨i, hi_not, fun τ hτ1 hτ2 ↦ ?_, hi_Next⟩
      have hs_pos : 0 < τ - τk := sub_pos.mpr hτ1
      have hs_lt : ENNReal.ofReal (τ - τk) < step := hsub_lt hτ1.le hτ2
      have hx_eq := (hpiece τ hτ1.le hτ2).1
      have hx_mem := slowSolution_mem_qpPolyhedron hQ c hx₀ (ENNReal.toReal_nonneg.trans hτ1.le)
      have hle : (A *ᵥ (x τ).ofLp) i ≤ b i := mem_qpPolyhedron_iff.mp hx_mem i
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hmem_feas : ENNReal.ofReal (τ - τk) ∈ S_feas := by
        refine ⟨ENNReal.ofReal_pos.mpr hs_pos, ENNReal.ofReal_ne_top, i, hi_not, hi_nc, ?_⟩
        rwa [ENNReal.toReal_ofReal hs_pos.le, ← hx_eq]
      have hle_feas : step ≤ ENNReal.ofReal (τ - τk) := by
        rw [← hfeas_eq, grazingTauFeas_def]; exact sInf_le hmem_feas
      exact hle_feas.not_gt hs_lt
    · right
      have hJ_eq : grazingTauJ Q A b c xk J = step := by
        rw [hstep_def, grazingTauStar_def, min_eq_right hJ_lt.le]
      have hnorm_in : grazingNormalPart Q A b c xk J step.toReal ∈ N := by
        rw [grazingNormalPart_eq_neg_one_sub_nullProj hxk_mem hpk_sol hJK hdJ step.toReal,
          ← hxNext_eq]
        exact (hpiece_i3 hτNext_fin).2.2.2
      have hnorm_span : grazingNormalPart Q A b c xk J step.toReal ∈
          Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R : Finset (Fin m)) : Set (Fin m))) := by
        obtain ⟨u, hu⟩ := grazingNormalPart_mem_range_transpose hxk_mem hpk_sol hJK hdJ step.toReal
        have hn_eq : grazingNormalPart Q A b c xk J step.toReal =
            (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 u) := by
          apply WithLp.ofLp_injective 2; exact hu.symm
        rw [hn_eq, transpose_submatrixRows_toEuclideanLin]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨j.1, Finset.mem_coe.mpr (Finset.mem_union_left R j.2), rfl⟩)
      obtain ⟨B, hB_sub, hB_li, hB_span, hB_nonneg⟩ :=
        (mem_activeRowCone_iff_exists_basis hnorm_span).mp hnorm_in
      have hB_span' : Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) =
          Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R) : Set (Fin m))) := by
        simpa [Finset.coe_union] using hB_span
      have hJ_eq_raw : grazingActiveSet Q A (slowDirection Q A b c xk) (activeSet (pSel xk))
          (grazingSet Q A b c xk (pSel xk)) = J := by dsimp only [J]; rw [globalJ]
      have hR_eq_raw : grazingRidingSet Q A (slowDirection Q A b c xk) (activeSet (pSel xk))
          (grazingSet Q A b c xk (pSel xk)) = R := by dsimp only [R]; rw [globalR]
      have hnorm_B := normal_basis_eq_lsMultiplier hxk_mem hpk hB_sub hB_li hB_span
      have hmult_Next_nonneg : ∀ j : B, 0 ≤ lsMultiplier Q A c xNext B j := fun j ↦ by
        dsimp only [xNext]
        have hnb := (hnorm_B step.toReal).1
        rw [hJ_eq_raw] at hnb
        rw [hxNext_eq, ← hnb]
        exact hB_nonneg j
      by_contra hno
      push Not at hno
      let φ : B → ℝ → ℝ := fun j s ↦ lsMultiplier Q A c (candidateCurve Q A b c xk J s) B j
      have hφ_an : ∀ j : B, AnalyticOnNhd ℝ (φ j) Set.univ := fun j ↦ by
        have hfn : φ j = fun s ↦ (φ j 0 - ⟪leaveGrad Q A B j, xk⟫_ℝ) +
            ⟪leaveGrad Q A B j, candidateCurve Q A b c xk J s⟫_ℝ := by
          funext s
          have hsub := lsMultiplier_sub_eq_inner Q A c (candidateCurve Q A b c xk J s) xk B j
          dsimp only [φ] at hsub ⊢
          rw [candidateCurve_zero]
          linarith [inner_sub_right (𝕜 := ℝ) (leaveGrad Q A B j)
            (candidateCurve Q A b c xk J s) xk]
        rw [hfn]
        exact analyticOnNhd_univ_candidateCurve_affine Q A b c xk J
          (φ j 0 - ⟪leaveGrad Q A B j, xk⟫_ℝ) (leaveGrad Q A B j)
      have hj_delta : ∀ j : B, ∃ δj > 0, ∀ s ∈ ball step.toReal δj, 0 ≤ φ j s := fun j ↦ by
        by_cases hj0 : φ j step.toReal = 0
        · have hzero_on_Ioo : ∀ s ∈ Ioo 0 step.toReal, φ j s = 0 := fun s hs ↦ by
            have hs_tau1 : τk < τk + s := lt_add_of_pos_right τk hs.1
            have hτk_nn : 0 ≤ τk := ENNReal.toReal_nonneg
            have hs_tau2 : ENNReal.ofReal (τk + s) < τNext := by
              rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hs.1]) hτNext_fin, htau_succ,
                ENNReal.toReal_add hk hstep_fin]
              linarith [hs.2]
            have hx_eq := (hpiece (τk + s) hs_tau1.le hs_tau2).1
            rw [add_sub_cancel_left] at hx_eq
            by_contra hne
            have hres := hno B j.1 j.2 hB_sub hB_li hB_span' ⟨τk + s, hs_tau1, hs_tau2, by
              dsimp only [φ] at hne; dsimp only [x]; rwa [hx_eq]⟩
            exact hres (by dsimp only [φ, xNext] at hj0 ⊢; rwa [hxNext_eq])
          let s₀ : ℝ := step.toReal / 2
          have hs₀_mem : s₀ ∈ Ioo 0 step.toReal :=
            ⟨half_pos hsStep_pos, half_lt_self hsStep_pos⟩
          have hev_nhds : ∀ᶠ s in 𝓝[≠] s₀, φ j s = 0 :=
            eventually_nhdsWithin_of_eventually_nhds
              ((isOpen_Ioo.eventually_mem hs₀_mem).mono fun s hs ↦ hzero_on_Ioo s hs)
          have hEq := (hφ_an j).eqOn_zero_of_preconnected_of_frequently_eq_zero
            isPreconnected_univ (mem_univ s₀) hev_nhds.frequently
          exact ⟨1, zero_lt_one, fun s _ ↦ by rw [show φ j s = 0 from hEq (mem_univ s)]⟩
        · have hj_pos : 0 < φ j step.toReal := by
            have hge : 0 ≤ φ j step.toReal := by
              dsimp only [φ]; rw [← hxNext_eq]; exact hmult_Next_nonneg j
            exact lt_of_le_of_ne hge (Ne.symm hj0)
          have hcont : ContinuousAt (φ j) step.toReal :=
            ((hφ_an j).continuousOn.continuousWithinAt (mem_univ _)).continuousAt
              Filter.univ_mem
          obtain ⟨δj, hδj_pos, hδj_ball⟩ :=
            Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually (Ioi_mem_nhds hj_pos))
          exact ⟨δj, hδj_pos, fun s hs ↦ (hδj_ball hs).le⟩
      choose δf hδf_pos hδf_ge using hj_delta
      have hAll_pos : ∃ δ > 0, ∀ s ∈ ball step.toReal δ, ∀ j : B, 0 ≤ φ j s := by
        by_cases hB : (Finset.univ : Finset B).Nonempty
        · refine ⟨(Finset.univ : Finset B).inf' hB δf,
            (Finset.lt_inf'_iff hB).mpr fun j _ ↦ hδf_pos j, fun s hs j ↦ ?_⟩
          exact hδf_ge j s (Metric.ball_subset_ball (Finset.inf'_le δf (Finset.mem_univ j)) hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hB
          exact ⟨1, zero_lt_one, fun _ _ j ↦ absurd (Finset.mem_univ j)
            (by rw [hB]; exact Finset.notMem_empty _)⟩
      obtain ⟨δ, hδ_pos, hδ_ge⟩ := hAll_pos
      have hu_hi : ∃ u : ℝ, step.toReal < u ∧ u < step.toReal + δ ∧
          ENNReal.ofReal u < grazingTauFeas Q A b c xk J := by
        rcases eq_or_ne (grazingTauFeas Q A b c xk J) ⊤ with htop | hfeas_fin
        · exact ⟨step.toReal + δ / 2, by linarith, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
        · have hlt_real : step.toReal < (grazingTauFeas Q A b c xk J).toReal :=
            (ENNReal.toReal_lt_toReal hstep_fin hfeas_fin).mpr (hJ_eq ▸ hJ_lt)
          let d := min (δ / 2) (((grazingTauFeas Q A b c xk J).toReal - step.toReal) / 2)
          have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt_real))
          have hd_le1 : d ≤ δ / 2 := min_le_left _ _
          have hd_le2 : d ≤ ((grazingTauFeas Q A b c xk J).toReal - step.toReal) / 2 :=
            min_le_right _ _
          refine ⟨step.toReal + d, by linarith, by linarith, ?_⟩
          rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hsStep_pos.le, hd_pos.le]) hfeas_fin]
          linarith
      obtain ⟨u, hstep_lt_u, hu_lt_δ, hu_lt_feas⟩ := hu_hi
      have hnc_Ioo : ∀ s ∈ Ioo 0 u, grazingNormalPart Q A b c xk J s ∈
          Optimization.normalCone (qpPolyhedron A b) (candidateCurve Q A b c xk J s) := by
        intro s hs
        by_cases hs_lt : s < step.toReal
        · have hs_lt_J : ENNReal.ofReal s < grazingTauJ Q A b c xk J := by
            rw [hJ_eq]; exact (ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hstep_fin).mpr hs_lt
          have hs_lt_feas : ENNReal.ofReal s < grazingTauFeas Q A b c xk J :=
            hs_lt_J.trans (hJ_eq.symm ▸ hJ_lt)
          have hmem_s := (hact.2.2.2 s hs.1 hs_lt_feas).1
          by_contra hnot
          have hle : grazingTauJ Q A b c xk J ≤ ENNReal.ofReal s := by
            rw [grazingTauJ_def]
            exact sInf_le ⟨ENNReal.ofReal_pos.mpr hs.1, ENNReal.ofReal_ne_top,
              by rwa [ENNReal.toReal_ofReal hs.1.le],
              by rwa [ENNReal.toReal_ofReal hs.1.le]⟩
          exact hle.not_gt hs_lt_J
        · push Not at hs_lt
          have hs_ball : s ∈ ball step.toReal δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lt)]
            linarith [hs.2]
          have hs_lt_feas : ENNReal.ofReal s < grazingTauFeas Q A b c xk J :=
            (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hu_lt_feas
          obtain ⟨hmem_s, hE_s⟩ := hact.2.2.2 s hs.1 hs_lt_feas
          change candidateCurve Q A b c xk _ s ∈ qpPolyhedron A b at hmem_s
          change equicorrelationSet A b (candidateCurve Q A b c xk _ s) = _ ∪ _ at hE_s
          rw [hJ_eq_raw] at hmem_s hE_s
          rw [hR_eq_raw] at hE_s
          let p_s : Fin m → ℝ := fun r ↦ if hr : r ∈ B then φ ⟨r, hr⟩ s else 0
          have hp_s_0 : ∀ r, 0 ≤ p_s r := fun r ↦ by
            dsimp [p_s]; split_ifs with hr <;> [exact hδ_ge s hs_ball ⟨r, hr⟩; exact le_rfl]
          have hp_s_supp : ∀ r ∉ equicorrelationSet A b (candidateCurve Q A b c xk J s),
              p_s r = 0 := fun r hr ↦ by
            rw [hE_s] at hr
            have hrB : r ∉ B := fun h ↦ hr (hB_sub h)
            simp [p_s, hrB]
          have hp_s_eq : grazingNormalPart Q A b c xk J s =
              Aᵀ.toEuclideanLin (WithLp.toLp 2 p_s) := by
            have hnb := (hnorm_B s).2
            change grazingNormalPart Q A b c xk _ s = _ at hnb
            rw [hJ_eq_raw] at hnb
            rw [hnb, transpose_toEuclideanLin_eq_submatrixRows A B p_s
              fun r hr ↦ by simp [p_s, hr]]
            congr 2; ext j; dsimp only [p_s, φ]; simp [j.2]; rfl
          exact (mem_normalCone_qpPolyhedron_iff hmem_s).mpr ⟨p_s, hp_s_0, hp_s_supp, hp_s_eq⟩
      have hle_J : ENNReal.ofReal u ≤ grazingTauJ Q A b c xk J := by
        rw [grazingTauJ_def, le_sInf_iff]
        rintro τ ⟨hτ_pos, hτ_top, _, hnot⟩
        by_contra! hlt
        have hτ_real_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
        have hτ_lt_u : τ.toReal < u := (ENNReal.lt_ofReal_iff_toReal_lt hτ_top).mp hlt
        exact hnot (hnc_Ioo τ.toReal ⟨hτ_real_pos, hτ_lt_u⟩)
      have hstep_lt_enn : step < ENNReal.ofReal u := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hstep_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff (hsStep_pos.trans hstep_lt_u)).mpr hstep_lt_u
      exact hstep_lt_enn.not_ge (hJ_eq ▸ hle_J)
  exact ⟨⟨hpiece_i1, hpiece_i2, hpiece_i3⟩, hpiece_ii⟩

end PiecesAndEvents

end Papers.arxiv_2610_30300

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_2608_07910.Imbalance
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Kernel.Invariance

/-!
# Block Markov Chain, Foster Drift, and Positive Recurrence

This module constructs the time-homogeneous $N$-step block Markov chain $X_k = (I_{k N}, H_{k N})$
on `BlockState := Fin 19 × (Fin 3 → ℤ)` under the deterministic feedback policy
`chooseAssignment`, proves the Foster--Lyapunov Euclidean norm drift bound outside a finite ball
$\mathcal{C}$, induces the first-return Markov chain on $\mathcal{C}$, and establishes positive
recurrence of a base state `baseState : BlockState` (`\label{lem:recurrence}`).

## Main declarations

* `Papers.«arxiv-2608.07910».BlockState`: state space `Fin 19 × (Fin 3 → ℤ)` of the $N$-step
  block Markov chain.
* `Papers.«arxiv-2608.07910».blockSteps`, `Papers.«arxiv-2608.07910».driftRadius`: block step
  count $N \ge 1$ and radius $R > 0$ supplied by the Foster--Lyapunov parameter selection.
* `Papers.«arxiv-2608.07910».blockPathStates`, `Papers.«arxiv-2608.07910».blockEndState`,
  `Papers.«arxiv-2608.07910».blockPathWeight`, `Papers.«arxiv-2608.07910».blockPMF`,
  `Papers.«arxiv-2608.07910».blockKernel`: explicit $N$-step interval paths, weights, row PMF on
  `BlockState`, and Markov transition kernel.
* `Papers.«arxiv-2608.07910».blockBall`, `Papers.«arxiv-2608.07910».blockBall_finite`,
  `Papers.«arxiv-2608.07910».blockBall_nonempty`,
  `Papers.«arxiv-2608.07910».norm_blockStep_increment_le`,
  `Papers.«arxiv-2608.07910».blockKernel_foster_drift`: finite nonempty ball
  $\mathcal{C} = \{(i, h) \mid \|h\| \le R\}$, $M_0 N$ displacement bound, and Foster norm drift
  outside $\mathcal{C}$.
* `Papers.«arxiv-2608.07910».meanSetReturnTime_blockBall_lt_top`,
  `Papers.«arxiv-2608.07910».baseState`, `Papers.«arxiv-2608.07910».isPositiveRecurrent_baseState`,
  `Papers.«arxiv-2608.07910».exists_isPositiveRecurrent_blockKernel`: positive recurrence of an
  explicit base state $s = (i_*, h_*)$ (`\label{lem:recurrence}`).

## Source correspondence

* Section 3 (`\label{lem:recurrence}`): choice of $N, R$, $N$-step block Markov chain
  $X_k = (I_{k N}, H_{k N})$, norm displacement bound $M_0 N$, Foster drift outside $\mathcal{C}$,
  induced first-return Markov chain on finite $\mathcal{C}$, and positive recurrence of a base
  state $s \in \mathcal{C}$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_07910

/-! ### 1. State space, Foster parameter choice, and $N$-step path transition kernel -/

/-- State space `Fin 19 × (Fin 3 → ℤ)` recording the coding interval and integer imbalance vector
at block boundaries $t = k N$. -/
abbrev BlockState := Fin 19 × (Fin 3 → ℤ)

/-- Existence witness for `(blockSteps, driftRadius)` specialized to `transMatrix`. -/
theorem exists_blockSteps_and_radius_transMatrix :
    ∃ (N : ℕ) (R : ℝ), 1 ≤ N ∧ 0 < R ∧ uniformAveragingBound + 2 < (N : ℝ) * driftDelta ∧
      ∀ h : Fin 3 → ℤ, R < ‖intToEuclidean3 h‖ →
        h ≠ 0 ∧
          -(N : ℝ) * driftDelta + uniformAveragingBound +
            stepImbalanceNormBound ^ 2 * (N : ℝ) ^ 2 / (2 * ‖intToEuclidean3 h‖) ≤ -1 :=
  exists_blockSteps_and_radius (M₀ := stepImbalanceNormBound) uniformAveragingBound_nonneg

/-- Block length $N \ge 1$ selected so that $N \delta > C_0 + 2$. -/
noncomputable def blockSteps : ℕ :=
  Classical.choose exists_blockSteps_and_radius_transMatrix

/-- Definitional equality for `blockSteps`. -/
theorem blockSteps_def :
    blockSteps = Classical.choose exists_blockSteps_and_radius_transMatrix :=
  rfl

/-- Foster drift radius $R > 0$ selected after `blockSteps` so that the quadratic error term is at
most $1$ whenever $\|h\| > R$. -/
noncomputable def driftRadius : ℝ :=
  Classical.choose (Classical.choose_spec exists_blockSteps_and_radius_transMatrix)

/-- Definitional equality for `driftRadius`. -/
theorem driftRadius_def :
    driftRadius =
      Classical.choose (Classical.choose_spec exists_blockSteps_and_radius_transMatrix) :=
  rfl

private theorem blockSteps_and_driftRadius_spec :
    1 ≤ blockSteps ∧ 0 < driftRadius ∧
      uniformAveragingBound + 2 < (blockSteps : ℝ) * driftDelta ∧
      ∀ h : Fin 3 → ℤ, driftRadius < ‖intToEuclidean3 h‖ →
        h ≠ 0 ∧
          -(blockSteps : ℝ) * driftDelta + uniformAveragingBound +
            stepImbalanceNormBound ^ 2 * (blockSteps : ℝ) ^ 2 / (2 * ‖intToEuclidean3 h‖) ≤ -1 :=
  Classical.choose_spec (Classical.choose_spec exists_blockSteps_and_radius_transMatrix)

/-- `blockSteps` is at least $1$. -/
theorem one_le_blockSteps : 1 ≤ blockSteps :=
  blockSteps_and_driftRadius_spec.1

/-- `driftRadius` is strictly positive. -/
theorem driftRadius_pos : 0 < driftRadius :=
  blockSteps_and_driftRadius_spec.2.1

/-- The $N$ interval steps following initial interval $i_0$ along a step vector
`u : Fin blockSteps → Fin 19`, packaged as a path of length `blockSteps` starting at `i₀`. -/
noncomputable def blockPathStates (i₀ : Fin 19)
    (u : Fin blockSteps → Fin 19) : Fin (blockSteps + 1) → Fin 19 :=
  Fin.cons (α := fun _ ↦ Fin 19) i₀ u

/-- Definitional equality for `blockPathStates`. -/
theorem blockPathStates_def (i₀ : Fin 19) (u : Fin blockSteps → Fin 19) :
    blockPathStates i₀ u = Fin.cons (α := fun _ ↦ Fin 19) i₀ u :=
  rfl

/-- At time `0`, `blockPathStates i₀ u` equals `i₀`. -/
@[simp, grind =]
theorem blockPathStates_zero (i₀ : Fin 19) (u : Fin blockSteps → Fin 19) :
    blockPathStates i₀ u 0 = i₀ :=
  rfl

/-- At successor index `t.succ`, `blockPathStates i₀ u` equals `u t`. -/
@[simp, grind =]
theorem blockPathStates_succ (i₀ : Fin 19) (u : Fin blockSteps → Fin 19) (t : Fin blockSteps) :
    blockPathStates i₀ u t.succ = u t := by
  simp [blockPathStates_def]

/-- State reached in `BlockState` from initial state `x = (i₀, h₀)` after traversing step choices
`u : Fin blockSteps → Fin 19` under fixed assignment `chooseAssignment x.2`. -/
noncomputable def blockEndState (x : BlockState) (u : Fin blockSteps → Fin 19) : BlockState :=
  let α := chooseAssignment x.2
  (blockPathStates x.1 u (Fin.last blockSteps),
    x.2 + ∑ t : Fin blockSteps, stepImbalance α (blockPathStates x.1 u t.castSucc))

/-- Definitional equality for `blockEndState`. -/
theorem blockEndState_def (x : BlockState) (u : Fin blockSteps → Fin 19) :
    blockEndState x u =
      (blockPathStates x.1 u (Fin.last blockSteps),
        x.2 + ∑ t : Fin blockSteps,
          stepImbalance (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc)) :=
  rfl

/-- Real transition probability of the $N$-step path `blockPathStates x.1 u` under `transMatrix α`
where `α = chooseAssignment x.2`. -/
noncomputable def blockPathWeight (x : BlockState) (u : Fin blockSteps → Fin 19) : ℝ :=
  let α := chooseAssignment x.2
  ∏ t : Fin blockSteps,
    transMatrix α (blockPathStates x.1 u t.castSucc) (blockPathStates x.1 u t.succ)

/-- Definitional equality for `blockPathWeight`. -/
theorem blockPathWeight_def (x : BlockState) (u : Fin blockSteps → Fin 19) :
    blockPathWeight x u =
      ∏ t : Fin blockSteps,
        transMatrix (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc)
          (blockPathStates x.1 u t.succ) :=
  rfl

/-- Nonnegativity of `blockPathWeight`. -/
theorem blockPathWeight_nonneg (x : BlockState) (u : Fin blockSteps → Fin 19) :
    0 ≤ blockPathWeight x u :=
  Finset.prod_nonneg fun _ _ ↦ transMatrix_nonneg _ _ _

/-- Equivalence between `Fin (m + 1) → Fin 19` and `Fin 19 × (Fin m → Fin 19)` via head/tail. -/
private def piSuccEquivHeadTail (m : ℕ) :
    (Fin (m + 1) → Fin 19) ≃ Fin 19 × (Fin m → Fin 19) where
  toFun u := (u 0, fun t : Fin m ↦ u t.succ)
  invFun p := Fin.cons (α := fun _ ↦ Fin 19) p.1 p.2
  left_inv u := by
    ext k
    refine Fin.cases rfl (fun t ↦ ?_) k
    simp
  right_inv p := by
    ext
    · rfl
    · simp

private lemma prod_transMatrix_pow_prefix_eq :
    ∀ (m : ℕ) (α : Fin 4) (i₀ : Fin 19) (f : Fin 19 → ℝ),
      ∑ u : Fin m → Fin 19,
        (∏ t : Fin m,
          transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.castSucc)
            ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.succ)) *
          f ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) (Fin.last m)) =
      ∑ j : Fin 19, (transMatrix α ^ m) i₀ j * f j
  | 0, α, i₀, f => by
    simp [Matrix.one_apply, Fin.last]
  | m + 1, α, i₀, f => by
    let αM := transMatrix α
    have heq := Fintype.sum_equiv (piSuccEquivHeadTail m)
      (fun u : Fin (m + 1) → Fin 19 ↦
        (∏ t : Fin (m + 1),
            αM ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.castSucc)
              ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.succ)) *
          f ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) (Fin.last (m + 1))))
      (fun p : Fin 19 × (Fin m → Fin 19) ↦
        αM i₀ p.1 *
          ((∏ t : Fin m,
              αM ((Fin.cons (α := fun _ ↦ Fin 19) p.1 p.2) t.castSucc)
                ((Fin.cons (α := fun _ ↦ Fin 19) p.1 p.2) t.succ)) *
            f ((Fin.cons (α := fun _ ↦ Fin 19) p.1 p.2) (Fin.last m))))
      (fun u ↦ by
        simp only [piSuccEquivHeadTail, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_succ]
        have h0 : (Fin.cons (α := fun _ ↦ Fin 19) i₀ u) (0 : Fin (m + 1)).castSucc = i₀ := rfl
        have h0' : (Fin.cons (α := fun _ ↦ Fin 19) i₀ u) (0 : Fin (m + 1)).succ = u 0 :=
          Fin.cons_succ (α := fun _ ↦ Fin 19) i₀ u 0
        have hcons_eq : ∀ t : Fin (m + 1),
            (Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.succ =
              (Fin.cons (α := fun _ ↦ Fin 19) (u 0) (fun s : Fin m ↦ u s.succ)) t := fun t ↦ by
          refine Fin.cases ?_ (fun s ↦ ?_) t
          · rfl
          · simp
        have hprod :
            ∏ t : Fin m,
                αM ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.succ.castSucc)
                  ((Fin.cons (α := fun _ ↦ Fin 19) i₀ u) t.succ.succ) =
              ∏ t : Fin m,
                αM ((Fin.cons (α := fun _ ↦ Fin 19) (u 0) (fun s : Fin m ↦ u s.succ)) t.castSucc)
                  ((Fin.cons (α := fun _ ↦ Fin 19) (u 0) (fun s : Fin m ↦ u s.succ)) t.succ) := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          have hs1 : t.succ.castSucc = t.castSucc.succ := Fin.succ_castSucc t
          rw [hs1, hcons_eq t.castSucc, hcons_eq t.succ]
        have hlast :
            (Fin.cons (α := fun _ ↦ Fin 19) i₀ u) (Fin.last (m + 1)) =
              (Fin.cons (α := fun _ ↦ Fin 19) (u 0) (fun s : Fin m ↦ u s.succ)) (Fin.last m) := by
          rw [← Fin.succ_last m]
          exact hcons_eq (Fin.last m)
        rw [h0, h0', hprod, hlast, mul_assoc])
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hrec : ∀ i₁ : Fin 19,
        ∑ v : Fin m → Fin 19,
          (∏ t : Fin m,
              αM ((Fin.cons (α := fun _ ↦ Fin 19) i₁ v) t.castSucc)
                ((Fin.cons (α := fun _ ↦ Fin 19) i₁ v) t.succ)) *
            f ((Fin.cons (α := fun _ ↦ Fin 19) i₁ v) (Fin.last m)) =
          ∑ j : Fin 19, (αM ^ m) i₁ j * f j := fun i₁ ↦
      prod_transMatrix_pow_prefix_eq m α i₁ f
    simp_rw [hrec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, pow_succ', Matrix.mul_apply, αM]

private lemma sum_transMatrix_pow_row (α : Fin 4) (m : ℕ) (i : Fin 19) :
    ∑ j : Fin 19, (transMatrix α ^ m) i j = 1 := by
  induction m generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_transMatrix_row, mul_one]
    exact ih i

private lemma sum_blockPathWeight_smul_prefix (x : BlockState) (t : ℕ) (ht : t < blockSteps)
    (f : Fin 19 → EuclideanSpace ℝ (Fin 3)) :
    ∑ u : Fin blockSteps → Fin 19,
        blockPathWeight x u • f (blockPathStates x.1 u ⟨t, by omega⟩) =
      ∑ j : Fin 19, (transMatrix (chooseAssignment x.2) ^ t) x.1 j • f j := by
  let α := chooseAssignment x.2
  let k : ℕ := blockSteps - t
  have hk_eq : t + k = blockSteps := Nat.add_sub_cancel' ht.le
  let e₀ : Fin blockSteps ≃ Fin (t + k) := finCongr hk_eq.symm
  let e : (Fin blockSteps → Fin 19) ≃ (Fin t → Fin 19) × (Fin k → Fin 19) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin 19) e₀).trans ((Fin.appendEquiv t k).symm)
  have he_symm (p : Fin t → Fin 19) (q : Fin k → Fin 19) (i : Fin blockSteps) :
      e.symm (p, q) i = Fin.appendEquiv t k (p, q) (e₀ i) := by
    simp [e]
  have hcons_prefix (p : Fin t → Fin 19) (q : Fin k → Fin 19) :
      ∀ s : Fin (t + 1),
        Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm (p, q)) ⟨s.val, by omega⟩ =
          Fin.cons (α := fun _ ↦ Fin 19) x.1 p s := fun s ↦ by
    refine Fin.cases rfl (fun r ↦ ?_) s
    have hsucc : (⟨r.succ.val, by omega⟩ : Fin (blockSteps + 1)) =
        (⟨r.val, by omega⟩ : Fin blockSteps).succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ, he_symm]
    have hidx : e₀ ⟨r.val, by omega⟩ = Fin.castAdd k r := Fin.ext rfl
    rw [hidx]
    exact Fin.append_left p q r
  have hcons_suffix (p : Fin t → Fin 19) (q : Fin k → Fin 19) :
      ∀ s : Fin (k + 1),
        Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm (p, q)) ⟨t + s.val, by omega⟩ =
          Fin.cons (α := fun _ ↦ Fin 19)
            (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) q s :=
    fun s ↦ by
    refine Fin.cases ?_ (fun r ↦ ?_) s
    · simpa [Fin.last] using hcons_prefix p q (Fin.last t)
    · have hsucc : (⟨t + r.succ.val, by omega⟩ : Fin (blockSteps + 1)) =
          (⟨t + r.val, by omega⟩ : Fin blockSteps).succ := Fin.ext (by simp; omega)
      rw [hsucc, Fin.cons_succ, Fin.cons_succ, he_symm]
      have hidx : e₀ ⟨t + r.val, by omega⟩ = Fin.natAdd t r := Fin.ext rfl
      rw [hidx]
      exact Fin.append_right p q r
  have heq := Fintype.sum_equiv e
    (fun u : Fin blockSteps → Fin 19 ↦
      blockPathWeight x u • f (blockPathStates x.1 u ⟨t, by omega⟩))
    (fun pq : (Fin t → Fin 19) × (Fin k → Fin 19) ↦
      (∏ s : Fin t, transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1) s.castSucc)
          ((Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1) s.succ)) •
        ((∏ r : Fin k,
            transMatrix α
              ((Fin.cons (α := fun _ ↦ Fin 19)
                (Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1 (Fin.last t)) pq.2) r.castSucc)
              ((Fin.cons (α := fun _ ↦ Fin 19)
                (Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1 (Fin.last t)) pq.2) r.succ)) •
          f (Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1 (Fin.last t))))
    (fun u ↦ by
      have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
      nth_rw 1 [hu]
      nth_rw 2 [hu]
      set pq := e u
      rw [blockPathWeight_def, blockPathStates_def]
      have hsplit :
          (∏ s : Fin blockSteps,
              transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq)) s.castSucc)
                ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq)) s.succ)) =
            (∏ s : Fin t,
                transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1) s.castSucc)
                  ((Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1) s.succ)) *
              (∏ r : Fin k,
                transMatrix α
                  ((Fin.cons (α := fun _ ↦ Fin 19)
                    (Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1 (Fin.last t)) pq.2) r.castSucc)
                  ((Fin.cons (α := fun _ ↦ Fin 19)
                    (Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1 (Fin.last t)) pq.2) r.succ)) := by
        have hperm :
            (∏ s : Fin blockSteps,
                transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq)) s.castSucc)
                  ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq)) s.succ)) =
              ∏ s : Fin (t + k),
                transMatrix α
                  ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq))
                    (e₀.symm s).castSucc)
                  ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq))
                    (e₀.symm s).succ) := by
          refine Fintype.prod_equiv e₀ _ _ fun s ↦ ?_
          simp only [Equiv.symm_apply_apply]
        rw [hperm, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          have hc1 : (e₀.symm (Fin.castAdd k s)).castSucc =
              ⟨s.castSucc.val, by omega⟩ := Fin.ext rfl
          have hc2 : (e₀.symm (Fin.castAdd k s)).succ =
              ⟨s.succ.val, by omega⟩ := Fin.ext rfl
          rw [hc1, hc2, hcons_prefix pq.1 pq.2 s.castSucc, hcons_prefix pq.1 pq.2 s.succ]
        · refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hc1 : (e₀.symm (Fin.natAdd t r)).castSucc =
              ⟨t + r.castSucc.val, by omega⟩ := Fin.ext rfl
          have hc2 : (e₀.symm (Fin.natAdd t r)).succ =
              ⟨t + r.succ.val, by omega⟩ := Fin.ext (by
            change (e₀.symm (Fin.natAdd t r)).val + 1 = t + (r.val + 1)
            change (Fin.natAdd t r).val + 1 = t + (r.val + 1)
            simp [Fin.val_natAdd]
            omega)
          rw [hc1, hc2, hcons_suffix pq.1 pq.2 r.castSucc, hcons_suffix pq.1 pq.2 r.succ]
      have hstate :
          Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq) ⟨t, by omega⟩ =
            Fin.cons (α := fun _ ↦ Fin 19) x.1 pq.1 (Fin.last t) := by
        simpa [Fin.last] using hcons_prefix pq.1 pq.2 (Fin.last t)
      change (∏ s : Fin blockSteps,
          transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq)) s.castSucc)
            ((Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq)) s.succ)) •
          f (Fin.cons (α := fun _ ↦ Fin 19) x.1 (e.symm pq) ⟨t, by omega⟩) = _
      rw [hsplit, hstate, mul_smul])
  rw [heq, Fintype.sum_prod_type]
  have htail_one (p : Fin t → Fin 19) :
      ∑ q : Fin k → Fin 19,
        (∏ r : Fin k,
            transMatrix α
              ((Fin.cons (α := fun _ ↦ Fin 19)
                (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) q) r.castSucc)
              ((Fin.cons (α := fun _ ↦ Fin 19)
                (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) q) r.succ)) = 1 := by
    have h1 := prod_transMatrix_pow_prefix_eq k α
      (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1]
    exact sum_transMatrix_pow_row α k _
  have hinner (p : Fin t → Fin 19) :
      ∑ q : Fin k → Fin 19,
        (∏ s : Fin t,
            transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 p) s.castSucc)
              ((Fin.cons (α := fun _ ↦ Fin 19) x.1 p) s.succ)) •
          ((∏ r : Fin k,
              transMatrix α
                ((Fin.cons (α := fun _ ↦ Fin 19)
                  (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) q) r.castSucc)
                ((Fin.cons (α := fun _ ↦ Fin 19)
                  (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) q) r.succ)) •
            f (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t))) =
        (∏ s : Fin t,
            transMatrix α ((Fin.cons (α := fun _ ↦ Fin 19) x.1 p) s.castSucc)
              ((Fin.cons (α := fun _ ↦ Fin 19) x.1 p) s.succ)) •
          f (Fin.cons (α := fun _ ↦ Fin 19) x.1 p (Fin.last t)) := by
    rw [← Finset.smul_sum, ← Finset.sum_smul, htail_one p, one_smul]
  simp_rw [hinner]
  ext c
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact prod_transMatrix_pow_prefix_eq t α x.1 (fun j ↦ f j c)

/-- Total `blockPathWeight` over all `blockSteps`-step paths out of `x` equals $1$. -/
theorem sum_blockPathWeight (x : BlockState) :
    ∑ u : Fin blockSteps → Fin 19, blockPathWeight x u = 1 := by
  have h1 := prod_transMatrix_pow_prefix_eq blockSteps (chooseAssignment x.2) x.1
    (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  change ∑ u : Fin blockSteps → Fin 19, blockPathWeight x u = _ at h1
  rw [h1]
  exact sum_transMatrix_pow_row (chooseAssignment x.2) blockSteps x.1

/-- Summability witness for `blockPathPMF`. -/
theorem hasSum_blockPathPMF (x : BlockState) :
    HasSum (fun u : Fin blockSteps → Fin 19 ↦ ENNReal.ofReal (blockPathWeight x u)) 1 := by
  rw [← ENNReal.ofReal_one, ← sum_blockPathWeight x,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦ blockPathWeight_nonneg x u]
  exact hasSum_fintype _

/-- Path-space PMF over `u : Fin blockSteps → Fin 19` out of `x : BlockState`. -/
noncomputable def blockPathPMF (x : BlockState) : PMF (Fin blockSteps → Fin 19) :=
  ⟨fun u ↦ ENNReal.ofReal (blockPathWeight x u), hasSum_blockPathPMF x⟩

/-- One-step transition PMF of the $N$-step block Markov chain $X_k = (I_{k N}, H_{k N})$ on
`BlockState := Fin 19 × (Fin 3 → ℤ)`. -/
noncomputable def blockPMF (x : BlockState) : PMF BlockState :=
  (blockPathPMF x).map (blockEndState x)

/-- Definitional equality for `blockPMF`. -/
theorem blockPMF_def (x : BlockState) :
    blockPMF x = (blockPathPMF x).map (blockEndState x) :=
  rfl

/-- Exact finite-sum formula for `blockPMF x y`. -/
theorem blockPMF_apply (x y : BlockState) :
    blockPMF x y =
      ENNReal.ofReal (∑ u : Fin blockSteps → Fin 19,
        if blockEndState x u = y then blockPathWeight x u else 0) := by
  rw [blockPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦ by
      split_ifs
      · exact blockPathWeight_nonneg x u
      · exact le_rfl]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : y = blockEndState x u
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h, Ne.symm h]

/-- The time-homogeneous $N$-step block Markov kernel `blockKernel` on `BlockState`. -/
noncomputable def blockKernel : Kernel BlockState BlockState :=
  Kernel.ofPMF blockPMF

/-- Definitional equality for `blockKernel`. -/
theorem blockKernel_def : blockKernel = Kernel.ofPMF blockPMF :=
  rfl

/-- Singleton transition probability of `blockKernel` as a finite sum over $N$-step interval paths.
-/
@[simp, grind =]
theorem blockKernel_apply_singleton (x y : BlockState) :
    blockKernel x {y} =
      ENNReal.ofReal (∑ u : Fin blockSteps → Fin 19,
        if blockEndState x u = y then blockPathWeight x u else 0) := by
  rw [blockKernel_def, Kernel.ofPMF_apply_singleton, blockPMF_apply]

/-- `blockKernel` is a Markov kernel (`IsMarkovKernel`). -/
instance instIsMarkovKernelBlockKernel : IsMarkovKernel blockKernel := by
  rw [blockKernel_def]
  infer_instance

/-- Real singleton transition probability of `blockKernel` as a finite sum over $N$-step paths. -/
theorem blockKernel_real_apply_singleton (x y : BlockState) :
    (blockKernel x).real {y} =
      ∑ u : Fin blockSteps → Fin 19,
        if blockEndState x u = y then blockPathWeight x u else 0 := by
  rw [Measure.real_def, blockKernel_apply_singleton, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun u _ ↦ by
    split_ifs
    · exact blockPathWeight_nonneg x u
    · exact le_rfl

/-- Expectation of a real function under `blockKernel x` equals its expectation over `blockPathPMF`.
-/
private lemma tsum_blockKernel_real_mul (x : BlockState) (f : BlockState → ℝ) :
    Summable (fun y : BlockState ↦ (blockKernel x).real {y} * f y) ∧
      ∑' y : BlockState, (blockKernel x).real {y} * f y =
        ∑ u : Fin blockSteps → Fin 19, blockPathWeight x u * f (blockEndState x u) := by
  have hfin : (Set.range (blockEndState x)).Finite := Set.finite_range _
  have hzero : ∀ y ∉ Set.range (blockEndState x), (blockKernel x).real {y} * f y = 0 := by
    intro y hy
    have h0 : (blockKernel x).real {y} = 0 := by
      rw [blockKernel_real_apply_singleton]
      exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨u, h⟩ hy
    rw [h0, zero_mul]
  have hsum : Summable (fun y : BlockState ↦ (blockKernel x).real {y} * f y) :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun y hy ↦
      hzero y (by simpa [Set.Finite.mem_toFinset] using hy)
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum (s := hfin.toFinset) fun y hy ↦
    hzero y (by simpa [Set.Finite.mem_toFinset] using hy)]
  have hsplit :
      ∑ u : Fin blockSteps → Fin 19, blockPathWeight x u * f (blockEndState x u) =
        ∑ y ∈ hfin.toFinset, ∑ u : Fin blockSteps → Fin 19,
          if blockEndState x u = y then blockPathWeight x u * f y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (blockEndState x u)]
    · simp
    · intro y _ hyu
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hyu
    · intro hnot
      exact absurd (by simp : blockEndState x u ∈ hfin.toFinset) hnot
  rw [hsplit]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [blockKernel_real_apply_singleton, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

private lemma transitionOp_ofReal_eq (x : BlockState) {V : BlockState → ℝ} (hV : ∀ y, 0 ≤ V y) :
    blockKernel.transitionOp (fun y ↦ ENNReal.ofReal (V y)) x =
      ENNReal.ofReal (∑' y : BlockState, (blockKernel x).real {y} * V y) := by
  have hs := (tsum_blockKernel_real_mul x V).1
  rw [blockKernel.transitionOp_apply, lintegral_countable']
  simp_rw [mul_comm (ENNReal.ofReal (V _)) ((blockKernel x) {_})]
  have hterm (y : BlockState) :
      blockKernel x {y} * ENNReal.ofReal (V y) =
        ENNReal.ofReal ((blockKernel x).real {y} * V y) := by
    rw [Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top (blockKernel x) {y})]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hV y)) hs).symm

/-! ### 2. Finite ball $\mathcal{C}$, displacement bound $M_0 N$, and Foster drift -/

/-- The finite ball $\mathcal{C} = \{(i, h) \in \mathrm{Fin}\,19 \times \mathbb{Z}^3 \mid
\|h\| \le R\}$ used in the Foster--Lyapunov recurrence argument. -/
def blockBall : Set BlockState :=
  {x : BlockState | ‖intToEuclidean3 x.2‖ ≤ driftRadius}

/-- Definitional equality for `blockBall`. -/
theorem blockBall_def :
    blockBall = {x : BlockState | ‖intToEuclidean3 x.2‖ ≤ driftRadius} :=
  rfl

/-- Membership characterization for `blockBall`. -/
@[simp, grind =]
theorem mem_blockBall_iff (x : BlockState) :
    x ∈ blockBall ↔ ‖intToEuclidean3 x.2‖ ≤ driftRadius :=
  Iff.rfl

/-- `blockBall` is finite because every coordinate of `h` satisfies `|h c| ≤ driftRadius`. -/
theorem blockBall_finite : blockBall.Finite := by
  let B : ℕ := Nat.floor driftRadius
  have hle_B (h : Fin 3 → ℤ) (hh : ‖intToEuclidean3 h‖ ≤ driftRadius) (c : Fin 3) :
      -(B : ℤ) ≤ h c ∧ h c ≤ (B : ℤ) := by
    have hcoord : |(h c : ℝ)| ≤ driftRadius := by
      have h1 := PiLp.norm_apply_le (intToEuclidean3 h) c
      rw [intToEuclidean3_apply, Real.norm_eq_abs] at h1
      exact h1.trans hh
    have habs : |(h c : ℝ)| < (B : ℝ) + 1 := hcoord.trans_lt (Nat.lt_floor_add_one driftRadius)
    have hlt_int : |h c| < (B : ℤ) + 1 := by exact_mod_cast habs
    have hle_int : |h c| ≤ (B : ℤ) := by omega
    exact abs_le.mp hle_int
  let S_h : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hsub : blockBall ⊆ (Finset.univ ×ˢ S_h : Finset BlockState) := by
    rintro ⟨i, h⟩ hx
    rw [mem_blockBall_iff] at hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and]
    exact Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr (hle_B h hx c)
  exact (Finset.finite_toSet _).subset hsub

/-- `blockBall` is nonempty, containing `(0, 0)`. -/
theorem blockBall_nonempty : blockBall.Nonempty :=
  ⟨(0, 0), by simp [mem_blockBall_iff, driftRadius_pos.le]⟩

/-- The $N$-step Euclidean imbalance displacement along any `blockSteps`-step path is at most
$M_0 N$. -/
theorem norm_blockStep_increment_le (x : BlockState) (u : Fin blockSteps → Fin 19) :
    ‖intToEuclidean3 ((blockEndState x u).2 - x.2)‖ ≤
      stepImbalanceNormBound * (blockSteps : ℝ) := by
  have hdiff : (blockEndState x u).2 - x.2 =
      ∑ t : Fin blockSteps,
        stepImbalance (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc) := by
    rw [blockEndState_def]
    simp
  have hvec : intToEuclidean3 ((blockEndState x u).2 - x.2) =
      ∑ t : Fin blockSteps,
        stepImbalanceVec (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc) := by
    rw [hdiff]
    ext c
    simp only [intToEuclidean3_apply, Finset.sum_apply, Int.cast_sum, WithLp.ofLp_sum,
      stepImbalanceVec_apply]
  rw [hvec]
  calc ‖∑ t : Fin blockSteps,
          stepImbalanceVec (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc)‖
      ≤ ∑ t : Fin blockSteps,
          ‖stepImbalanceVec (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _t : Fin blockSteps, stepImbalanceNormBound :=
        Finset.sum_le_sum fun t _ ↦ norm_stepImbalanceVec_le _ _
    _ = stepImbalanceNormBound * (blockSteps : ℝ) := by
        simp [mul_comm]

/-- Lyapunov function $V(i, h) = \|h\|$ on `BlockState` in `ℝ≥0∞`. -/
noncomputable def blockLyapunov (x : BlockState) : ℝ≥0∞ :=
  ENNReal.ofReal ‖intToEuclidean3 x.2‖

/-- Definitional equality for `blockLyapunov`. -/
theorem blockLyapunov_def (x : BlockState) :
    blockLyapunov x = ENNReal.ofReal ‖intToEuclidean3 x.2‖ :=
  rfl

/-- `blockKernel.transitionOp blockLyapunov x` is finite at every state `x : BlockState`. -/
theorem transitionOp_blockLyapunov_ne_top (x : BlockState) :
    blockKernel.transitionOp blockLyapunov x ≠ ∞ := by
  have hfun : blockLyapunov = fun y : BlockState ↦ ENNReal.ofReal ‖intToEuclidean3 y.2‖ :=
    funext blockLyapunov_def
  rw [hfun, transitionOp_ofReal_eq x fun _ ↦ norm_nonneg _]
  exact ENNReal.ofReal_ne_top

/-- Outside the finite ball `blockBall`, the `blockKernel` satisfies the Foster norm drift
inequality $1 + P_N V(x) \le V(x)$. -/
theorem blockKernel_foster_drift {x : BlockState} (hx : x ∉ blockBall) :
    1 + blockKernel.transitionOp blockLyapunov x ≤ blockLyapunov x := by
  rw [mem_blockBall_iff, not_le] at hx
  obtain ⟨hh_ne, hdrift_bound⟩ := blockSteps_and_driftRadius_spec.2.2.2 x.2 hx
  let Z : (Fin blockSteps → Fin 19) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ intToEuclidean3 ((blockEndState x u).2 - x.2)
  have hZ_sum :
      (∑ u : Fin blockSteps → Fin 19, blockPathWeight x u • Z u) =
        ∑ t ∈ Finset.range blockSteps, ∑ j : Fin 19,
          (transMatrix (chooseAssignment x.2) ^ t) x.1 j •
            stepImbalanceVec (chooseAssignment x.2) j := by
    have hZ_eq (u : Fin blockSteps → Fin 19) :
        Z u = ∑ t : Fin blockSteps,
          stepImbalanceVec (chooseAssignment x.2) (blockPathStates x.1 u t.castSucc) := by
      rw [show Z u = intToEuclidean3 ((blockEndState x u).2 - x.2) from rfl, blockEndState_def]
      ext c
      simp only [add_sub_cancel_left, intToEuclidean3_apply, Finset.sum_apply, Int.cast_sum,
        WithLp.ofLp_sum, stepImbalanceVec_apply]
    simp_rw [hZ_eq, Finset.smul_sum]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (n := blockSteps)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact sum_blockPathWeight_smul_prefix x t.val t.isLt
      (stepImbalanceVec (chooseAssignment x.2))
  have hZ_mean :
      ‖(∑ u : Fin blockSteps → Fin 19, blockPathWeight x u • Z u) -
          (blockSteps : ℝ) • driftVec (chooseAssignment x.2)‖ ≤ uniformAveragingBound := by
    rw [hZ_sum]
    exact norm_sum_transMatrix_pow_smul_sub_nsmul_le (chooseAssignment x.2) x.1 blockSteps
  have hdrift_real :=
    expected_norm_drift_chooseAssignment_le (blockPathWeight_nonneg x) (sum_blockPathWeight x)
      hh_ne (norm_blockStep_increment_le x) hZ_mean
  have hdrift_neg :
      ∑ u : Fin blockSteps → Fin 19,
          blockPathWeight x u * (‖intToEuclidean3 x.2 + Z u‖ - ‖intToEuclidean3 x.2‖) ≤ -1 :=
    hdrift_real.trans hdrift_bound
  have hend_sum :
      ∑ u : Fin blockSteps → Fin 19, blockPathWeight x u * ‖intToEuclidean3 (blockEndState x u).2‖ =
        ∑ u : Fin blockSteps → Fin 19, blockPathWeight x u * ‖intToEuclidean3 x.2 + Z u‖ := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 2
    rw [show Z u = intToEuclidean3 ((blockEndState x u).2 - x.2) from rfl, ← intToEuclidean3_add,
      add_sub_cancel]
  have hdiff_eq :
      (∑ u : Fin blockSteps → Fin 19,
          blockPathWeight x u * ‖intToEuclidean3 (blockEndState x u).2‖) -
          ‖intToEuclidean3 x.2‖ =
        ∑ u : Fin blockSteps → Fin 19,
          blockPathWeight x u * (‖intToEuclidean3 x.2 + Z u‖ - ‖intToEuclidean3 x.2‖) := by
    rw [hend_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_blockPathWeight x, one_mul]
  have hexp_real :
      1 + ∑' y : BlockState, (blockKernel x).real {y} * ‖intToEuclidean3 y.2‖ ≤
        ‖intToEuclidean3 x.2‖ := by
    rw [(tsum_blockKernel_real_mul x (fun y ↦ ‖intToEuclidean3 y.2‖)).2]
    linarith
  have hsum_nonneg :
      0 ≤ ∑' y : BlockState, (blockKernel x).real {y} * ‖intToEuclidean3 y.2‖ :=
    tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have hfun : blockLyapunov = fun y : BlockState ↦ ENNReal.ofReal ‖intToEuclidean3 y.2‖ :=
    funext blockLyapunov_def
  rw [hfun, transitionOp_ofReal_eq x fun _ ↦ norm_nonneg _, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hsum_nonneg]
  exact ENNReal.ofReal_le_ofReal hexp_real

/-! ### 3. Induced first-return chain and positive recurrence (`\label{lem:recurrence}`) -/

/-- The expected first return time to `blockBall` starting from any state $x$ is finite. -/
theorem meanSetReturnTime_blockBall_lt_top (x : BlockState) :
    blockKernel.meanSetReturnTime blockBall x < ∞ :=
  blockKernel.meanSetReturnTime_lt_top_of_foster
    blockBall_finite.countable.measurableSet one_pos ENNReal.one_ne_top Measurable.of_discrete
    (fun _ hz ↦ blockKernel_foster_drift hz) (transitionOp_blockLyapunov_ne_top x)

/-- Starting from any state in `blockBall`, the first positive return to `blockBall` is almost
surely finite. -/
theorem ae_hittingAfter_one_blockBall_ne_top (x : BlockState) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) blockKernel,
      hittingAfter (fun k ω ↦ ω k) blockBall 1 ω ≠ ⊤ :=
  blockKernel.ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top
    blockBall_finite.countable.measurableSet (meanSetReturnTime_blockBall_lt_top x).ne

/-- Induced first-return Markov kernel on the finite ball `blockBall`. -/
noncomputable def firstReturnBallKernel : Kernel blockBall blockBall :=
  blockKernel.firstReturnKernel blockBall_finite.countable

/-- Definitional equality for `firstReturnBallKernel`. -/
theorem firstReturnBallKernel_def :
    firstReturnBallKernel = blockKernel.firstReturnKernel blockBall_finite.countable :=
  rfl

/-- `firstReturnBallKernel` is a Markov kernel (`IsMarkovKernel`). -/
instance instIsMarkovKernelFirstReturnBallKernel : IsMarkovKernel firstReturnBallKernel := by
  rw [firstReturnBallKernel_def]
  exact blockKernel.isMarkovKernel_firstReturnKernel blockBall_finite.countable
    fun a _ ↦ ae_hittingAfter_one_blockBall_ne_top a

/-- Existence of a positive recurrent state in the induced first-return Markov chain on `blockBall`.
-/
theorem exists_positiveRecurrent_in_blockBall :
    ∃ s : blockBall, firstReturnBallKernel.IsPositiveRecurrent s := by
  have : Finite blockBall := blockBall_finite.to_subtype
  have : Nonempty blockBall := blockBall_nonempty.to_subtype
  obtain ⟨s₀, hs₀⟩ := Kernel.exists_isRecurrent (κ := firstReturnBallKernel)
  exact ⟨s₀, hs₀.isPositiveRecurrent_of_finite⟩

/-- Explicit recurrent base state $s = (i_*, h_*) \in \mathcal{C}$ of the induced first-return
chain on `blockBall`. -/
noncomputable def baseBallState : blockBall :=
  Classical.choose exists_positiveRecurrent_in_blockBall

/-- Ambient base state $s = (i_*, h_*) \in \mathrm{Fin}\,19 \times \mathbb{Z}^3$ for the $N$-step
block Markov chain. -/
noncomputable def baseState : BlockState :=
  baseBallState.1

/-- Definitional equality for `baseState`. -/
theorem baseState_def : baseState = baseBallState.1 :=
  rfl

/-- `baseState` belongs to the finite ball `blockBall`. -/
theorem baseState_mem_blockBall : baseState ∈ blockBall :=
  baseBallState.2

/-- `baseBallState` is positive recurrent for `firstReturnBallKernel`. -/
theorem isPositiveRecurrent_firstReturnBallKernel_baseBallState :
    firstReturnBallKernel.IsPositiveRecurrent baseBallState :=
  Classical.choose_spec exists_positiveRecurrent_in_blockBall

private lemma excursionSetMeasure_apply_singleton_of_mem {a b : BlockState}
    (hb : b ∈ blockBall) (hne : b ≠ a) :
    blockKernel.excursionSetMeasure blockBall a {b} = 0 := by
  rw [blockKernel.excursionSetMeasure_apply blockBall a (measurableSet_singleton b)]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  cases n with
  | zero =>
    have hsub : {ω : ℕ → BlockState |
        ((0 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) blockBall 1 ω ∧
          ω 0 ∈ ({b} : Set BlockState)} ⊆ {ω : ℕ → BlockState | ω 0 = b} := fun _ h ↦ h.2
    refine measure_mono_null hsub ?_
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp,
      Measure.dirac_apply' _ (measurableSet_singleton b)]
    simp [hne]
  | succ n =>
    have hempty : {ω : ℕ → BlockState |
        ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) blockBall 1 ω ∧
          ω (n + 1) ∈ ({b} : Set BlockState)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hlt, hmem⟩ ↦
        notMem_of_lt_hittingAfter hlt (Nat.le_add_left 1 n) (hmem.symm ▸ hb)
    rw [hempty, measure_empty]

private lemma excursionSetMeasure_apply_singleton_self {a : BlockState} (ha : a ∈ blockBall) :
    blockKernel.excursionSetMeasure blockBall a {a} = 1 := by
  have hle : blockKernel.excursionSetMeasure blockBall a {a} ≤
      blockKernel.excursionSetMeasure blockBall a blockBall :=
    measure_mono (Set.singleton_subset_iff.mpr ha)
  rw [blockKernel.excursionSetMeasure_apply_self blockBall_finite.countable.measurableSet ha] at hle
  have hge : 1 ≤ blockKernel.excursionSetMeasure blockBall a {a} := by
    rw [blockKernel.excursionSetMeasure_apply blockBall a (measurableSet_singleton a)]
    refine le_trans ?_ (le_tsum (f := fun n : ℕ ↦ markovChainLaw (Measure.dirac a) blockKernel
      {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) blockBall 1 ω ∧ ω n ∈ ({a} : Set _)})
      0)
    have hset : {ω : ℕ → BlockState |
        ((0 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) blockBall 1 ω ∧
          ω 0 ∈ ({a} : Set BlockState)} = {ω : ℕ → BlockState | ω 0 = a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_right_iff_imp]
      exact fun _ ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one) (le_hittingAfter ω)
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def,
      Measure.id_comp, Measure.dirac_apply_of_mem rfl]
  exact le_antisymm hle hge

/-- **Positive recurrence (`\label{lem:recurrence}`).** Under the deterministic feedback choice
`chooseAssignment`, the state `baseState` of the $N$-step block Markov chain `blockKernel` is
positive recurrent. -/
theorem isPositiveRecurrent_baseState : blockKernel.IsPositiveRecurrent baseState := by
  classical
  have : Finite blockBall := blockBall_finite.to_subtype
  have : Nonempty blockBall := blockBall_nonempty.to_subtype
  have : Fintype blockBall := Fintype.ofFinite blockBall
  have hball_meas : MeasurableSet blockBall := blockBall_finite.countable.measurableSet
  have hbase_posrec := isPositiveRecurrent_firstReturnBallKernel_baseBallState
  let πC : Measure blockBall := firstReturnBallKernel.excursionProbMeasure baseBallState
  have hπC_prob : IsProbabilityMeasure πC := hbase_posrec.isProbabilityMeasure_excursionProbMeasure
  have hπC_inv : firstReturnBallKernel.Invariant πC := hbase_posrec.invariant_excursionProbMeasure
  let μ : Measure BlockState :=
    Measure.sum fun a : blockBall ↦ πC {a} • blockKernel.excursionSetMeasure blockBall a.1
  have hμ_apply {C : Set BlockState} (hC : MeasurableSet C) :
      μ C = ∑ a : blockBall, πC {a} * blockKernel.excursionSetMeasure blockBall a.1 C := by
    rw [Measure.sum_apply _ hC, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_apply MeasurableSet.univ]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [blockKernel.excursionSetMeasure_univ hball_meas a.1]
    exact ENNReal.mul_lt_top (measure_lt_top πC {a}) (meanSetReturnTime_blockBall_lt_top a.1)⟩
  have hμ_inv : blockKernel.Invariant μ := by
    rw [Kernel.Invariant]
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := measurableSet_singleton y
    have hbind :
        (blockKernel ∘ₘ μ) {y} =
          ∑ a : blockBall,
            πC {a} * (blockKernel ∘ₘ blockKernel.excursionSetMeasure blockBall a.1) {y} := by
      rw [Measure.bind_apply hy blockKernel.aemeasurable, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hy blockKernel.aemeasurable]
    let νS : ℝ≥0∞ := ∑ a : blockBall, πC {a} * Measure.dirac a.1 {y}
    have hνS_eq :
        νS = ∑ a : blockBall, πC {a} * blockKernel.firstReturnMeasure blockBall a.1 {y} := by
      by_cases hyC : y ∈ blockBall
      · have hi := (Kernel.invariant_iff_singleton.mp hπC_inv) ⟨y, hyC⟩
        rw [tsum_fintype] at hi
        simp only [firstReturnBallKernel_def, blockKernel.firstReturnKernel_apply_singleton] at hi
        rw [hi]
        refine (Finset.sum_eq_single ⟨y, hyC⟩ (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
        have hne' : a.1 ≠ y := mt (fun h ↦ Subtype.ext h) hne
        simp [Measure.dirac_apply' _ hy, hne']
      · have h0 (a : blockBall) : blockKernel.firstReturnMeasure blockBall a.1 {y} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hyC)
            (blockKernel.firstReturnMeasure_compl hball_meas a.1)
        have h1 (a : blockBall) : a.1 ≠ y := fun h ↦ hyC (h ▸ a.2)
        simp [νS, h0, Measure.dirac_apply' _ hy, h1]
    have htele : νS + (blockKernel ∘ₘ μ) {y} = νS + μ {y} := by
      rw [hbind, hμ_apply hy]
      conv_rhs => rw [hνS_eq]
      simp only [νS, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (πC {a} * ·) <| by
        simpa only [add_apply] using congrArg (fun m : Measure BlockState ↦ m {y})
          (blockKernel.dirac_add_comp_excursionSetMeasure_eq hball_meas
            (ae_hittingAfter_one_blockBall_ne_top a.1))
    exact (ENNReal.add_right_inj (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.mul_lt_top (measure_lt_top πC {a}) (measure_lt_top _ _)).ne).mp htele
  have hμ_base : μ {baseState} = πC {baseBallState} := by
    rw [hμ_apply (measurableSet_singleton baseState),
      Finset.sum_eq_single baseBallState (fun a _ hne ↦ ?_) (by simp)]
    · rw [baseState_def, excursionSetMeasure_apply_singleton_self baseBallState.2, mul_one]
    · have hne' : baseState ≠ a.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [excursionSetMeasure_apply_singleton_of_mem baseState_mem_blockBall hne', mul_zero]
  have hπC_pos : 0 < πC {baseBallState} := by
    rw [Kernel.excursionProbMeasure_singleton_self]
    exact ENNReal.inv_pos.mpr hbase_posrec.meanReturnTime_ne_top
  have hμ_base_pos : 0 < μ {baseState} := hμ_base.symm ▸ hπC_pos
  have hdom : μ {baseState} * blockKernel.meanReturnTime baseState ≤ μ Set.univ := by
    simpa only [smul_apply, smul_eq_mul, blockKernel.excursionMeasure_univ] using
      blockKernel.smul_excursionMeasure_le_of_invariant hμ_inv baseState Set.univ
  rw [Kernel.isPositiveRecurrent_iff]
  refine lt_top_iff_ne_top.mpr fun htop ↦ measure_ne_top μ Set.univ (top_unique ?_)
  rwa [htop, ENNReal.mul_top hμ_base_pos.ne'] at hdom

/-- Existential statement of `\label{lem:recurrence}`: there exists a state
$s \in \mathrm{Fin}\,19 \times \mathbb{Z}^3$ that is positive recurrent for `blockKernel`. -/
theorem exists_isPositiveRecurrent_blockKernel :
    ∃ s : BlockState, blockKernel.IsPositiveRecurrent s :=
  ⟨baseState, isPositiveRecurrent_baseState⟩

end Papers.arxiv_2608_07910

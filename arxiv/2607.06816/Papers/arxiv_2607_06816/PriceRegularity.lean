module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Envelope
public import Papers.arxiv_2607_06816.Bellman

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Shadow-Price Max-Affine Regularity and Finite-Choice Envelope Derivatives

Shadow-price convex piecewise-linear (PWL) regularity and finite-choice envelope derivative
identities for the Lagrangian-relaxed single-store staffing POMDP from Pedro Cesar Lopes Gerum,
Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo Giaretti, *Dynamic Driver
Allocation Under Latent Demand Regimes: Indexability of a Partially Observed Markov Decision
Process* (`main.tex`, `arXiv:2607.06816v1`, Sections 6.1–6.2 and
Appendix A).

For every fixed period, backlog, and belief, the shadow-price maps
`lam ↦ valueFunPrice m lam t s b` and `lam ↦ qFunPrice m lam t s b a` are finite max-affine
(`Optimization.ComparativeStatics.IsFiniteMaxAffine`), hence globally convex and continuous in
`lam`. Outside a finite set of shadow-price breakpoints, the finite-choice envelope theorem
(`Optimization.ComparativeStatics.hasDerivAt_finsetSup_of_isMax`) identifies the derivative of
`valueFunPrice` with `-expectedDriversPrice`, the derivative of `qFunPrice` with `qDerivVal`, and
the derivative of the discrete action difference `qFunPrice (a + 1) - qFunPrice a` with the
expected continuation-driver difference used in the indexability reduction lemma. All
declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Shadow-price finite max-affine regularity, convexity, and continuity**:
  - `Papers.arxiv_2607_06816.isFiniteMaxAffine_valueAtRem`,
    `Papers.arxiv_2607_06816.isFiniteMaxAffine_valueFunPrice`,
    `Papers.arxiv_2607_06816.isFiniteMaxAffine_qFunPrice`.
  - `Papers.arxiv_2607_06816.convexOn_valueFunPrice_price`,
    `Papers.arxiv_2607_06816.continuous_valueFunPrice_price`,
    `Papers.arxiv_2607_06816.continuous_qFunPrice_price`,
    `Papers.arxiv_2607_06816.continuous_qFunPrice_diff_price`.
- **Finite-choice envelope derivatives in the shadow price**:
  - `Papers.arxiv_2607_06816.qDerivVal`, `Papers.arxiv_2607_06816.qDerivVal_def`,
    `Papers.arxiv_2607_06816.qDerivVal_eq_of_lt`,
    `Papers.arxiv_2607_06816.qDerivVal_of_le`.
  - `Papers.arxiv_2607_06816.exists_finite_hasDerivAt_valueFunPrice`,
    `Papers.arxiv_2607_06816.exists_finite_hasDerivAt_qFunPrice`,
    `Papers.arxiv_2607_06816.exists_finite_hasDerivAt_qFunPrice_diff`.
- **Concrete intended-domain SuperGlovo witness**:
  - `Papers.arxiv_2607_06816.superGlovo_price_reg_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Appendix A, `\label{lem:reduction}` (lines 1056–1078, shadow-price convex PWL regularity and
  finite-choice envelope derivative identities): `isFiniteMaxAffine_valueAtRem`,
  `isFiniteMaxAffine_valueFunPrice`, `isFiniteMaxAffine_qFunPrice`,
  `convexOn_valueFunPrice_price`, `continuous_valueFunPrice_price`,
  `continuous_qFunPrice_price`, `continuous_qFunPrice_diff_price`, `qDerivVal`,
  `exists_finite_hasDerivAt_valueFunPrice`, `exists_finite_hasDerivAt_qFunPrice`,
  `exists_finite_hasDerivAt_qFunPrice_diff`.
- Sections 4.1, 5.1 & 6.1–6.2: `superGlovo_price_reg_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Shadow-price convex PWL regularity and finite-choice envelope theorem -/

section PriceRegularity

private lemma periodRewardRaw_add_price {K : ℕ} (m : StaffingModel K) (lam : ℝ) (s a x : ℕ) :
    periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x =
      -(a : ℝ) * lam + periodReward m s a x := by
  rw [periodReward_def, periodRewardRaw_def, periodRewardRaw_def]
  ring

private lemma isFiniteMaxAffine_bellman_branch {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s a : ℕ) (b : Convexity.StdSimplex ℝ (Fin K))
    {v : ℝ → ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ}
    (hv : ∀ s' b', Optimization.ComparativeStatics.IsFiniteMaxAffine (fun lam ↦ v lam s' b')) :
    Optimization.ComparativeStatics.IsFiniteMaxAffine fun lam ↦
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              v lam (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := by
  refine Optimization.ComparativeStatics.IsFiniteMaxAffine.sum Finset.univ fun k _ ↦ ?_
  refine Optimization.ComparativeStatics.IsFiniteMaxAffine.smul_nonneg ?_ (b.weights_nonneg k)
  refine Optimization.ComparativeStatics.IsFiniteMaxAffine.sum (Finset.Iic m.xMax) fun x hx_mem ↦ ?_
  have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
  have hrew :
      Optimization.ComparativeStatics.IsFiniteMaxAffine
        (fun lam ↦ periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x) :=
    (Optimization.ComparativeStatics.isFiniteMaxAffine_affine
      (-(a : ℝ)) (periodReward m s a x)).congr
      fun lam ↦ (periodRewardRaw_add_price m lam s a x).symm
  have hcont := hv (nextBacklog m.v s x a) (bayesUpdate m t ht b x hx)
  have hscaled := (hrew.add hcont).smul_nonneg (m.hemission_nonneg t ht k x hx)
  refine hscaled.congr fun lam ↦ ?_
  rw [dite_eq_left hx, mul_comm]

/-- For every remaining horizon `rem`, backlog `s`, and belief `b`, the shadow-price map
`lam ↦ valueAtRem m lam rem s b` is finite max-affine
(`Optimization.ComparativeStatics.IsFiniteMaxAffine`). -/
theorem isFiniteMaxAffine_valueAtRem {K : ℕ} (m : StaffingModel K) (rem s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    Optimization.ComparativeStatics.IsFiniteMaxAffine
      (fun lam ↦ valueAtRem m lam rem s b) := by
  induction rem generalizing s b with
  | zero =>
    exact (Optimization.ComparativeStatics.isFiniteMaxAffine_const (-m.cLost * (s : ℝ))).congr
      fun _ ↦ (valueAtRem_zero m _ s b).symm
  | succ rem ih =>
    have ht : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    refine (Optimization.ComparativeStatics.IsFiniteMaxAffine.sup' m.nonempty_actionSet fun a _ ↦
      isFiniteMaxAffine_bellman_branch m ht s a b ih).congr fun lam ↦ ?_
    rw [valueAtRem_succ]

/-- For every period `t`, backlog `s`, and belief `b`, the shadow-price value function
`lam ↦ valueFunPrice m lam t s b` is finite max-affine. -/
theorem isFiniteMaxAffine_valueFunPrice {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    Optimization.ComparativeStatics.IsFiniteMaxAffine (fun lam ↦ valueFunPrice m lam t s b) :=
  isFiniteMaxAffine_valueAtRem m (m.T - t) s b

/-- For every period `t`, backlog `s`, belief `b`, and action `a`, the shadow-price action-value
function `lam ↦ qFunPrice m lam t s b a` is finite max-affine. -/
theorem isFiniteMaxAffine_qFunPrice {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    Optimization.ComparativeStatics.IsFiniteMaxAffine (fun lam ↦ qFunPrice m lam t s b a) := by
  by_cases ht : t < m.T
  · refine (isFiniteMaxAffine_bellman_branch m ht s a b
      (fun s' b' ↦ isFiniteMaxAffine_valueFunPrice m (t + 1) s' b')).congr fun lam ↦ ?_
    exact (qFunPrice_eq_of_lt m lam ht s b a).symm
  · exact (Optimization.ComparativeStatics.isFiniteMaxAffine_const 0).congr fun lam ↦
      (qFunPrice_of_le m lam (le_of_not_gt ht) s b a).symm

/-- Global convexity of the shadow-price value function `lam ↦ valueFunPrice m lam t s b` on
`Set.univ`. -/
theorem convexOn_valueFunPrice_price {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    ConvexOn ℝ Set.univ (fun lam ↦ valueFunPrice m lam t s b) :=
  (isFiniteMaxAffine_valueFunPrice m t s b).convexOn

/-- Global continuity of the shadow-price value function `lam ↦ valueFunPrice m lam t s b`. -/
theorem continuous_valueFunPrice_price {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    Continuous (fun lam ↦ valueFunPrice m lam t s b) :=
  (isFiniteMaxAffine_valueFunPrice m t s b).continuous

/-- Global continuity of the shadow-price action-value function `lam ↦ qFunPrice m lam t s b a`.
-/
theorem continuous_qFunPrice_price {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    Continuous (fun lam ↦ qFunPrice m lam t s b a) :=
  (isFiniteMaxAffine_qFunPrice m t s b a).continuous

/-- Global continuity of the discrete action difference
`lam ↦ qFunPrice m lam t s b (a + 1) - qFunPrice m lam t s b a`. -/
theorem continuous_qFunPrice_diff_price {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    Continuous (fun lam ↦ qFunPrice m lam t s b (a + 1) - qFunPrice m lam t s b a) :=
  (continuous_qFunPrice_price m t s b (a + 1)).sub (continuous_qFunPrice_price m t s b a)

/-- Explicit shadow-price derivative expression for `qFunPrice m · t s b a`: for `t < m.T`,
`-a - E_x[D_{t+1}(nextBacklog m.v s x a, bayesUpdate m t ht b x hx; lam)]`, and `0` for
`m.T ≤ t`. -/
noncomputable def qDerivVal {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) : ℝ :=
  if ht : t < m.T then
    -(a : ℝ) - ∑ k : Fin K, b.weights k *
      ∑ x ∈ Finset.Iic m.xMax,
        (if hx : x ≤ m.xMax then
          expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
            (bayesUpdate m t ht b x hx)
        else 0) * m.emission t k x
  else 0

/-- Definitional equality for `qDerivVal`. -/
theorem qDerivVal_def {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qDerivVal m lam t s b a =
      if ht : t < m.T then
        -(a : ℝ) - ∑ k : Fin K, b.weights k *
          ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x
      else 0 := rfl

/-- Unfolding of `qDerivVal` during an active decision period `t < m.T`. -/
theorem qDerivVal_eq_of_lt {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qDerivVal m lam t s b a =
      -(a : ℝ) - ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
              (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := by
  rw [qDerivVal_def, dite_eq_left ht]

/-- At or after the terminal period `m.T ≤ t`, `qDerivVal` vanishes. -/
theorem qDerivVal_of_le {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : m.T ≤ t)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qDerivVal m lam t s b a = 0 := by
  rw [qDerivVal_def, dite_eq_right (not_lt_of_ge ht)]

private lemma hasDerivAt_qFunPrice_of_cont {K : ℕ} (m : StaffingModel K) {lam : ℝ}
    {t : ℕ} (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ)
    (hcont : ∀ x : {x // x ∈ Finset.Iic m.xMax},
      HasDerivAt
        (fun l ↦ valueFunPrice m l (t + 1) (nextBacklog m.v s x.1 a)
          (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))
        (-expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
          (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) lam) :
    HasDerivAt (fun l ↦ qFunPrice m l t s b a) (qDerivVal m lam t s b a) lam := by
  have hfun :
      (fun l ↦ qFunPrice m l t s b a) =
        fun l ↦ ∑ k : Fin K, b.weights k *
          ∑ x ∈ (Finset.Iic m.xMax).attach,
            (periodRewardRaw m.p (m.cₐ + l) m.cₚ m.cb m.v s a x.1 +
              valueFunPrice m l (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
              m.emission t k x.1 :=
    funext fun l ↦ qFunPrice_eq_sum_attach m l ht s b a
  have hsum_deriv :
      HasDerivAt
        (fun l ↦ ∑ k : Fin K, b.weights k *
          ∑ x ∈ (Finset.Iic m.xMax).attach,
            (periodRewardRaw m.p (m.cₐ + l) m.cₚ m.cb m.v s a x.1 +
              valueFunPrice m l (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
              m.emission t k x.1)
        (∑ k : Fin K, b.weights k *
          ∑ x ∈ (Finset.Iic m.xMax).attach,
            (-(a : ℝ) +
              -expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
              m.emission t k x.1) lam := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    refine HasDerivAt.const_mul (b.weights k) ?_
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have hrew :
        HasDerivAt (fun l ↦ periodRewardRaw m.p (m.cₐ + l) m.cₚ m.cb m.v s a x.1)
          (-(a : ℝ)) lam := by
      have hlin :
          HasDerivAt (fun l ↦ -(a : ℝ) * l + periodReward m s a x.1) (-(a : ℝ)) lam := by
        simpa only [mul_one] using ((hasDerivAt_id' lam).const_mul (-(a : ℝ))).add_const
          (periodReward m s a x.1)
      exact hlin.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun l ↦ periodRewardRaw_add_price m l s a x.1)
    exact (hrew.add (hcont x)).mul_const (m.emission t k x.1)
  have hderiv_eq :
      (∑ k : Fin K, b.weights k *
        ∑ x ∈ (Finset.Iic m.xMax).attach,
          (-(a : ℝ) +
            -expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
              (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
            m.emission t k x.1) =
        qDerivVal m lam t s b a := by
    rw [qDerivVal_eq_of_lt m lam ht s b a]
    have hinner : ∀ k : Fin K,
        (∑ x ∈ (Finset.Iic m.xMax).attach,
          (-(a : ℝ) +
            -expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
              (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
            m.emission t k x.1) =
          -(a : ℝ) - ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x := by
      intro k
      calc
        ∑ x ∈ (Finset.Iic m.xMax).attach,
            (-(a : ℝ) +
              -expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
              m.emission t k x.1
          = ∑ x ∈ (Finset.Iic m.xMax).attach,
              (-(a : ℝ) * m.emission t k x.1 -
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                  (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) *
                  m.emission t k x.1) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
        _ = (∑ x ∈ (Finset.Iic m.xMax).attach, -(a : ℝ) * m.emission t k x.1) -
            (∑ x ∈ (Finset.Iic m.xMax).attach,
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) *
                m.emission t k x.1) := Finset.sum_sub_distrib _ _
        _ = -(a : ℝ) - ∑ x ∈ Finset.Iic m.xMax,
              (if hx : x ≤ m.xMax then
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                  (bayesUpdate m t ht b x hx)
              else 0) * m.emission t k x := by
            congr 1
            · rw [← Finset.mul_sum, Finset.sum_attach (Finset.Iic m.xMax)
                (fun x ↦ m.emission t k x), m.hemission_sum t ht k, mul_one]
            · rw [← Finset.sum_attach (Finset.Iic m.xMax)]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [dite_eq_left (Finset.mem_Iic.mp x.2)]
    calc
      ∑ k : Fin K, b.weights k *
          ∑ x ∈ (Finset.Iic m.xMax).attach,
            (-(a : ℝ) +
              -expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
              m.emission t k x.1
        = ∑ k : Fin K, (b.weights k * (-(a : ℝ)) -
            b.weights k * ∑ x ∈ Finset.Iic m.xMax,
              (if hx : x ≤ m.xMax then
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                  (bayesUpdate m t ht b x hx)
              else 0) * m.emission t k x) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hinner k, mul_sub]
      _ = (∑ k : Fin K, b.weights k) * (-(a : ℝ)) -
          ∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = -(a : ℝ) - ∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x := by
          rw [b.total_of_fintype, one_mul]
  rw [hfun, ← hderiv_eq]
  exact hsum_deriv

private lemma exists_finite_hasDerivAt_valueFunPrice_aux {K : ℕ} (m : StaffingModel K) :
    ∀ rem t : ℕ, m.T - t = rem →
      ∀ (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)),
        ∃ E : Set ℝ, E.Finite ∧
          ∀ lam ∉ E,
            HasDerivAt (fun l ↦ valueFunPrice m l t s b)
              (-expectedDriversPrice m lam t s b) lam := by
  intro rem
  induction rem with
  | zero =>
    intro t hrem s b
    have hle : m.T ≤ t := Nat.sub_eq_zero_iff_le.mp hrem
    refine ⟨∅, Set.finite_empty, fun lam _ ↦ ?_⟩
    have hfun : (fun l ↦ valueFunPrice m l t s b) = fun _ ↦ -m.cLost * (s : ℝ) :=
      funext fun l ↦ valueFunPrice_of_le m l hle s b
    rw [hfun, expectedDriversPrice_of_le m lam hle s b, neg_zero]
    exact hasDerivAt_const lam (-m.cLost * (s : ℝ))
  | succ rem ih =>
    intro t hrem s b
    have ht : t < m.T := by omega
    have hrem_next : m.T - (t + 1) = rem := by omega
    obtain ⟨E_V, hE_V_fin, hE_V⟩ :=
      (isFiniteMaxAffine_valueFunPrice m t s b).exists_finite_differentiableAt
    have hnext := ih (t + 1) hrem_next
    let E_cont : ℕ → Convexity.StdSimplex ℝ (Fin K) → Set ℝ :=
      fun s' b' ↦ Classical.choose (hnext s' b')
    have hE_cont_spec :
        ∀ s' b', (E_cont s' b').Finite ∧
          ∀ lam ∉ E_cont s' b',
            HasDerivAt (fun l ↦ valueFunPrice m l (t + 1) s' b')
              (-expectedDriversPrice m lam (t + 1) s' b') lam :=
      fun s' b' ↦ Classical.choose_spec (hnext s' b')
    let E : Set ℝ :=
      E_V ∪ ⋃ a ∈ (m.actionSet : Set ℕ),
        ⋃ x ∈ ((Finset.Iic m.xMax).attach : Set {x // x ∈ Finset.Iic m.xMax}),
          E_cont (nextBacklog m.v s x.1 a) (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))
    have hE_fin : E.Finite :=
      hE_V_fin.union
        (m.actionSet.finite_toSet.biUnion fun a _ ↦
          (Finset.Iic m.xMax).attach.finite_toSet.biUnion fun x _ ↦
            (hE_cont_spec _ _).1)
    refine ⟨E, hE_fin, fun lam hlam ↦ ?_⟩
    have hlam_V : lam ∉ E_V := fun h ↦ hlam (Set.mem_union_left _ h)
    have hdiff_V : DifferentiableAt ℝ (fun l ↦ valueFunPrice m l t s b) lam := hE_V lam hlam_V
    let aStar := optimalActionPrice m lam t s b
    have haStar : aStar ∈ m.actionSet := optimalActionPrice_mem m lam t s b
    have hcont :
        ∀ x : {x // x ∈ Finset.Iic m.xMax},
          HasDerivAt
            (fun l ↦ valueFunPrice m l (t + 1) (nextBacklog m.v s x.1 aStar)
              (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))
            (-expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 aStar)
              (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) lam := by
      intro x
      refine (hE_cont_spec _ _).2 lam fun hmem ↦ hlam ?_
      refine Set.mem_union_right _ ?_
      exact Set.mem_biUnion haStar (Set.mem_biUnion (Finset.mem_attach _ x) hmem)
    have hq_deriv :
        HasDerivAt (fun l ↦ qFunPrice m l t s b aStar) (qDerivVal m lam t s b aStar) lam :=
      hasDerivAt_qFunPrice_of_cont m ht s b aStar hcont
    have hsup_eq :
        (fun l ↦ valueFunPrice m l t s b) =
          fun l ↦ m.actionSet.sup' m.nonempty_actionSet fun a ↦ qFunPrice m l t s b a :=
      funext fun l ↦ valueFunPrice_eq_sup'_qFunPrice m l ht s b
    have hmax :
        qFunPrice m lam t s b aStar =
          m.actionSet.sup' m.nonempty_actionSet fun a ↦ qFunPrice m lam t s b a := by
      rw [← valueFunPrice_eq_sup'_qFunPrice m lam ht s b]
      exact qFunPrice_optimalActionPrice m lam ht s b
    have hdiff_sup :
        DifferentiableAt ℝ
          (fun l ↦ m.actionSet.sup' m.nonempty_actionSet fun a ↦ qFunPrice m l t s b a) lam := by
      rwa [← hsup_eq]
    have henv :=
      Optimization.ComparativeStatics.hasDerivAt_finsetSup_of_isMax
        m.nonempty_actionSet haStar hmax hq_deriv hdiff_sup
    have hderiv_val : qDerivVal m lam t s b aStar = -expectedDriversPrice m lam t s b := by
      rw [qDerivVal_eq_of_lt m lam ht s b aStar, expectedDriversPrice_step m lam ht s b]
      ring
    rw [hsup_eq, ← hderiv_val]
    exact henv

/-- Finite-choice envelope theorem for `valueFunPrice`: outside a finite set of shadow-price
breakpoints, `lam ↦ valueFunPrice m lam t s b` is differentiable with derivative
`-expectedDriversPrice m lam t s b`. -/
theorem exists_finite_hasDerivAt_valueFunPrice {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    ∃ E : Set ℝ, E.Finite ∧
      ∀ lam ∉ E,
        HasDerivAt (fun l ↦ valueFunPrice m l t s b)
          (-expectedDriversPrice m lam t s b) lam :=
  exists_finite_hasDerivAt_valueFunPrice_aux m (m.T - t) t rfl s b

/-- Differentiability of `qFunPrice m · t s b a` outside a finite set of shadow-price breakpoints,
with explicit derivative `qDerivVal m lam t s b a`. -/
theorem exists_finite_hasDerivAt_qFunPrice {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧
      ∀ lam ∉ E,
        HasDerivAt (fun l ↦ qFunPrice m l t s b a) (qDerivVal m lam t s b a) lam := by
  by_cases ht : t < m.T
  · let E_x : {x // x ∈ Finset.Iic m.xMax} → Set ℝ :=
      fun x ↦ Classical.choose
        (exists_finite_hasDerivAt_valueFunPrice m (t + 1) (nextBacklog m.v s x.1 a)
          (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))
    have hE_x_spec :
        ∀ x : {x // x ∈ Finset.Iic m.xMax}, (E_x x).Finite ∧
          ∀ lam ∉ E_x x,
            HasDerivAt
              (fun l ↦ valueFunPrice m l (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))
              (-expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
                (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) lam :=
      fun x ↦ Classical.choose_spec
        (exists_finite_hasDerivAt_valueFunPrice m (t + 1) (nextBacklog m.v s x.1 a)
          (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)))
    let E : Set ℝ :=
      ⋃ x ∈ ((Finset.Iic m.xMax).attach : Set {x // x ∈ Finset.Iic m.xMax}), E_x x
    have hE_fin : E.Finite :=
      (Finset.Iic m.xMax).attach.finite_toSet.biUnion fun x _ ↦ (hE_x_spec x).1
    refine ⟨E, hE_fin, fun lam hlam ↦ ?_⟩
    refine hasDerivAt_qFunPrice_of_cont m ht s b a fun x ↦ ?_
    exact (hE_x_spec x).2 lam fun hmem ↦ hlam (Set.mem_biUnion (Finset.mem_attach _ x) hmem)
  · have hle : m.T ≤ t := le_of_not_gt ht
    refine ⟨∅, Set.finite_empty, fun lam _ ↦ ?_⟩
    have hfun : (fun l ↦ qFunPrice m l t s b a) = fun _ ↦ 0 :=
      funext fun l ↦ qFunPrice_of_le m l hle s b a
    rw [hfun, qDerivVal_of_le m lam hle s b a]
    exact hasDerivAt_const lam 0

/-- Shadow-price derivative of the discrete action difference
`lam ↦ qFunPrice m lam t s b (a + 1) - qFunPrice m lam t s b a` outside a finite exception set
during an active decision period `t < m.T`. -/
theorem exists_finite_hasDerivAt_qFunPrice_diff {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧
      ∀ lam ∉ E,
        HasDerivAt (fun l ↦ qFunPrice m l t s b (a + 1) - qFunPrice m l t s b a)
          (-1 + ∑ k : Fin K, b.weights k *
            ∑ x ∈ Finset.Iic m.xMax,
              (if hx : x ≤ m.xMax then
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                  (bayesUpdate m t ht b x hx) -
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x (a + 1))
                  (bayesUpdate m t ht b x hx)
              else 0) * m.emission t k x) lam := by
  obtain ⟨E₁, hE₁_fin, hE₁⟩ := exists_finite_hasDerivAt_qFunPrice m t s b (a + 1)
  obtain ⟨E₂, hE₂_fin, hE₂⟩ := exists_finite_hasDerivAt_qFunPrice m t s b a
  refine ⟨E₁ ∪ E₂, hE₁_fin.union hE₂_fin, fun lam hlam ↦ ?_⟩
  have h1 := hE₁ lam fun h ↦ hlam (Set.mem_union_left _ h)
  have h2 := hE₂ lam fun h ↦ hlam (Set.mem_union_right _ h)
  have hdiff_eq :
      qDerivVal m lam t s b (a + 1) - qDerivVal m lam t s b a =
        -1 + ∑ k : Fin K, b.weights k *
          ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx) -
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x (a + 1))
                (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x := by
    rw [qDerivVal_eq_of_lt m lam ht s b (a + 1), qDerivVal_eq_of_lt m lam ht s b a]
    have hsum :
        (∑ k : Fin K, b.weights k *
            ∑ x ∈ Finset.Iic m.xMax,
              (if hx : x ≤ m.xMax then
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                  (bayesUpdate m t ht b x hx)
              else 0) * m.emission t k x) -
          (∑ k : Fin K, b.weights k *
            ∑ x ∈ Finset.Iic m.xMax,
              (if hx : x ≤ m.xMax then
                expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x (a + 1))
                  (bayesUpdate m t ht b x hx)
              else 0) * m.emission t k x) =
        ∑ k : Fin K, b.weights k *
          ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx) -
              expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x (a + 1))
                (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
      have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
      simp only [dite_eq_left hx, sub_mul]
    rw [← hsum]
    push_cast
    ring
  rw [← hdiff_eq]
  exact h1.sub h2

end PriceRegularity

/-! ### Concrete SuperGlovo shadow-price regularity witness -/

section ConcreteWitness

/-- Concrete intended-domain witness instantiating shadow-price finite max-affine regularity,
convexity, continuity, and the finite-choice envelope derivative identity on
`superGlovoBaseModel` and `superGlovoPrior`. -/
theorem superGlovo_price_reg_witness (t s a : ℕ) :
    Optimization.ComparativeStatics.IsFiniteMaxAffine
      (fun lam ↦ valueFunPrice superGlovoBaseModel lam t s superGlovoPrior) ∧
    ConvexOn ℝ Set.univ
      (fun lam ↦ valueFunPrice superGlovoBaseModel lam t s superGlovoPrior) ∧
    Continuous (fun lam ↦ valueFunPrice superGlovoBaseModel lam t s superGlovoPrior) ∧
    Continuous
      (fun lam ↦ qFunPrice superGlovoBaseModel lam t s superGlovoPrior (a + 1) -
        qFunPrice superGlovoBaseModel lam t s superGlovoPrior a) ∧
    ∃ E : Set ℝ, E.Finite ∧ ∀ lam ∉ E,
      HasDerivAt (fun l ↦ valueFunPrice superGlovoBaseModel l t s superGlovoPrior)
        (-expectedDriversPrice superGlovoBaseModel lam t s superGlovoPrior) lam :=
  ⟨isFiniteMaxAffine_valueFunPrice superGlovoBaseModel t s superGlovoPrior,
   convexOn_valueFunPrice_price superGlovoBaseModel t s superGlovoPrior,
   continuous_valueFunPrice_price superGlovoBaseModel t s superGlovoPrior,
   continuous_qFunPrice_diff_price superGlovoBaseModel t s superGlovoPrior a,
   exists_finite_hasDerivAt_valueFunPrice superGlovoBaseModel t s superGlovoPrior⟩

end ConcreteWitness

end Papers.arxiv_2607_06816

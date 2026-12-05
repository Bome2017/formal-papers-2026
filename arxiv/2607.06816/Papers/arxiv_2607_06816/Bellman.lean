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

public import PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.Topkis
public import Papers.arxiv_2607_06816.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite-Horizon Bellman Recursion, Optimal Staffing, and SuperGlovo Witness

Finite-horizon Bellman value function, action-value (`Q`-)function, smallest-argmax optimal
staffing policy, expected remaining driver-hours functional, shadow-price invariance identities,
and concrete `K = 3` SuperGlovo intended-domain witness for Pedro Cesar Lopes Gerum, Jiong Liu,
Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo Giaretti, *Dynamic Driver Allocation Under
Latent Demand Regimes: Indexability of a Partially Observed Markov Decision Process*
(`main.tex`, `arXiv:2607.06816v1`, Sections 3.3, 4.1, 5.1, and
6.1–6.2).

Decision periods are zero-indexed in Lean (`t < m.T`, corresponding via `t + 1` to periods
`{1, ..., T}` in the source text), with terminal boundary at `t = m.T` (`T + 1` in the source
text). All declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Price-parameterized and unpriced Bellman recursion**:
  - `Papers.arxiv_2607_06816.valueAtRem`, `Papers.arxiv_2607_06816.valueFunPrice`,
    `Papers.arxiv_2607_06816.qFunPrice`, `Papers.arxiv_2607_06816.valueFun`,
    `Papers.arxiv_2607_06816.qFun`, `Papers.arxiv_2607_06816.valueFunPrice_eq_sup'_qFunPrice`.
- **Smallest-index optimal staffing policy and expected remaining driver-hours**:
  - `Papers.arxiv_2607_06816.optimalActionPrice`, `Papers.arxiv_2607_06816.optimalAction`,
    `Papers.arxiv_2607_06816.qFunPrice_optimalActionPrice`,
    `Papers.arxiv_2607_06816.expectedDriversAtRem`,
    `Papers.arxiv_2607_06816.expectedDriversPrice`,
    `Papers.arxiv_2607_06816.expectedDrivers`,
    `Papers.arxiv_2607_06816.expectedDriversPrice_step`.
- **Lagrangian shadow-price shift identities**:
  - `Papers.arxiv_2607_06816.valueFunPrice_withShadowPrice`,
    `Papers.arxiv_2607_06816.qFunPrice_withShadowPrice`,
    `Papers.arxiv_2607_06816.optimalActionPrice_withShadowPrice`,
    `Papers.arxiv_2607_06816.expectedDriversPrice_withShadowPrice`.
- **Concrete `K = 3` SuperGlovo witness and stationary prior**:
  - `Papers.arxiv_2607_06816.superGlovoTrans`, `Papers.arxiv_2607_06816.superGlovoEmission`,
    `Papers.arxiv_2607_06816.superGlovoBaseModel`, `Papers.arxiv_2607_06816.superGlovoPrior`,
    `Papers.arxiv_2607_06816.isStationaryBelief_superGlovoPrior`,
    `Papers.arxiv_2607_06816.superGlovoBaseModel_viability_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Section 3.3 (`\label{sec:bellman}`, lines 282–315): `valueAtRem`, `valueFunPrice`,
  `qFunPrice`, `valueFun`,
  `qFun`, `optimalActionPrice`, `optimalAction`, `valueFunPrice_eq_sup'_qFunPrice`,
  `qFunPrice_optimalActionPrice`.
- Section 6.1 & Section 6.2 (`\label{eq:lagrangian}`, line 797):
  `expectedDriversAtRem`, `expectedDriversPrice`, `expectedDrivers`, `expectedDriversPrice_step`,
  `valueFunPrice_withShadowPrice`, `qFunPrice_withShadowPrice`,
  `optimalActionPrice_withShadowPrice`, `expectedDriversPrice_withShadowPrice`.
- Section 4.1 & Section 5.1 (`\label{sec:transition}`, lines 483–484, 522–555):
  `superGlovoTrans`, `superGlovoEmission`,
  `superGlovoBaseModel`, `superGlovoPrior`, `isStationaryBelief_superGlovoPrior`,
  `superGlovoBaseModel_viability_eq`, `superGlovo_bayesUpdate_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Finite-horizon Bellman recursion and expected remaining driver-hours -/

section BellmanRecursion

/-- Price-parameterized Bellman value function indexed by remaining periods `rem : ℕ`, with
terminal value `-m.cLost * s` at `rem = 0` and augmented driver wage `m.cₐ + lam`. -/
noncomputable def valueAtRem {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ℕ → ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ
  | 0, s, _ => -m.cLost * (s : ℝ)
  | rem + 1, s, b =>
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    m.actionSet.sup' m.nonempty_actionSet fun a ↦
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              valueAtRem m lam rem (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x

/-- Base case `rem = 0` of `valueAtRem`. -/
@[simp]
theorem valueAtRem_zero {K : ℕ} (m : StaffingModel K) (lam : ℝ) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueAtRem m lam 0 s b = -m.cLost * (s : ℝ) := rfl

/-- Recursive step `rem + 1` of `valueAtRem`. -/
theorem valueAtRem_succ {K : ℕ} (m : StaffingModel K) (lam : ℝ) (rem s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    valueAtRem m lam (rem + 1) s b =
      m.actionSet.sup' m.nonempty_actionSet fun a ↦
        ∑ k : Fin K, b.weights k *
          ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
                valueAtRem m lam rem (nextBacklog m.v s x a)
                  (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x := rfl

/-- Price-parameterized finite-horizon value function `V_t(s, b; lam)` at zero-indexed period `t`.
-/
noncomputable def valueFunPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  valueAtRem m lam (m.T - t) s b

/-- Definitional equality for `valueFunPrice`. -/
theorem valueFunPrice_def {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice m lam t s b = valueAtRem m lam (m.T - t) s b := rfl

/-- Terminal value condition `valueFunPrice m lam m.T s b = -m.cLost * s`. -/
@[simp, grind =]
theorem valueFunPrice_terminal {K : ℕ} (m : StaffingModel K) (lam : ℝ) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice m lam m.T s b = -m.cLost * (s : ℝ) := by
  rw [valueFunPrice_def, Nat.sub_self, valueAtRem_zero]

/-- Terminal value condition for all `t ≥ m.T`. -/
theorem valueFunPrice_of_le {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : m.T ≤ t)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice m lam t s b = -m.cLost * (s : ℝ) := by
  rw [valueFunPrice_def, Nat.sub_eq_zero_of_le ht, valueAtRem_zero]

/-- Price-parameterized action-value function `Q_t(s, b, a; lam)` (zero for `t ≥ m.T`). -/
noncomputable def qFunPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) : ℝ :=
  if ht : t < m.T then
    ∑ k : Fin K, b.weights k *
      ∑ x ∈ Finset.Iic m.xMax,
        (if hx : x ≤ m.xMax then
          periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
            valueFunPrice m lam (t + 1) (nextBacklog m.v s x a)
              (bayesUpdate m t ht b x hx)
        else 0) * m.emission t k x
  else 0

/-- Definitional equality for `qFunPrice`. -/
theorem qFunPrice_def {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFunPrice m lam t s b a =
      if ht : t < m.T then
        ∑ k : Fin K, b.weights k *
          ∑ x ∈ Finset.Iic m.xMax,
            (if hx : x ≤ m.xMax then
              periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
                valueFunPrice m lam (t + 1) (nextBacklog m.v s x a)
                  (bayesUpdate m t ht b x hx)
            else 0) * m.emission t k x
      else 0 := rfl

/-- At or after the terminal period `m.T ≤ t`, `qFunPrice` vanishes. -/
theorem qFunPrice_of_le {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : m.T ≤ t)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFunPrice m lam t s b a = 0 := by
  rw [qFunPrice_def, dite_eq_right (not_lt_of_ge ht)]

/-- Unfolding of `qFunPrice` during an active decision period `t < m.T`. -/
theorem qFunPrice_eq_of_lt {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFunPrice m lam t s b a =
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              valueFunPrice m lam (t + 1) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := by
  rw [qFunPrice_def, dite_eq_left ht]

/-- `Finset.attach`-form of `qFunPrice` for `t < m.T`, eliminating the inner `dite` guard. -/
theorem qFunPrice_eq_sum_attach {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFunPrice m lam t s b a =
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ (Finset.Iic m.xMax).attach,
          (periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x.1 +
            valueFunPrice m lam (t + 1) (nextBacklog m.v s x.1 a)
              (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2))) *
            m.emission t k x.1 := by
  rw [qFunPrice_eq_of_lt m lam ht s b a]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [← Finset.sum_attach (Finset.Iic m.xMax)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dite_eq_left (Finset.mem_Iic.mp x.2)]

/-- Bellman equation `V_t(s, b; lam) = max_{a ∈ A} Q_t(s, b, a; lam)` for `t < m.T`. -/
theorem valueFunPrice_eq_sup'_qFunPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice m lam t s b = m.actionSet.sup' m.nonempty_actionSet (qFunPrice m lam t s b) := by
  have hrem : m.T - t = (m.T - (t + 1)) + 1 := by omega
  have ht_eq : m.T - ((m.T - (t + 1)) + 1) = t := by omega
  rw [valueFunPrice_def, hrem, valueAtRem_succ]
  refine Finset.sup'_congr m.nonempty_actionSet rfl fun a _ ↦ ?_
  rw [qFunPrice_eq_of_lt m lam ht s b a]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : x ≤ m.xMax := Finset.mem_Iic.mp hx
  rw [dite_eq_left hx', dite_eq_left hx']
  simp only [ht_eq, valueFunPrice_def]

/-- Unpriced finite-horizon Bellman value function `V_t(s, b)`. -/
noncomputable def valueFun {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  valueFunPrice m 0 t s b

/-- Definitional equality for `valueFun`. -/
theorem valueFun_def {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFun m t s b = valueFunPrice m 0 t s b := rfl

/-- Unpriced finite-horizon action-value function `Q_t(s, b, a)`. -/
noncomputable def qFun {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) : ℝ :=
  qFunPrice m 0 t s b a

/-- Definitional equality for `qFun`. -/
theorem qFun_def {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFun m t s b a = qFunPrice m 0 t s b a := rfl

/-- Smallest-index optimal staffing action `a*_t(s, b; lam)` under shadow price `lam`. -/
noncomputable def optimalActionPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) : ℕ :=
  Optimization.ComparativeStatics.smallestArgmax
    m.actionSet m.nonempty_actionSet (qFunPrice m lam t s b)

/-- Definitional equality for `optimalActionPrice`. -/
theorem optimalActionPrice_def {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalActionPrice m lam t s b =
      Optimization.ComparativeStatics.smallestArgmax
        m.actionSet m.nonempty_actionSet (qFunPrice m lam t s b) := rfl

/-- The optimal action `optimalActionPrice m lam t s b` always belongs to `m.actionSet`. -/
@[grind .]
theorem optimalActionPrice_mem {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalActionPrice m lam t s b ∈ m.actionSet :=
  Optimization.ComparativeStatics.smallestArgmax_mem
    m.actionSet m.nonempty_actionSet (qFunPrice m lam t s b)

/-- Lower bound `m.aMin ≤ optimalActionPrice m lam t s b`. -/
@[simp, grind <=]
theorem aMin_le_optimalActionPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    m.aMin ≤ optimalActionPrice m lam t s b :=
  (StaffingModel.mem_actionSet_iff m).mp (optimalActionPrice_mem m lam t s b) |>.1

/-- Upper bound `optimalActionPrice m lam t s b ≤ m.aMax`. -/
@[simp, grind <=]
theorem optimalActionPrice_le_aMax {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalActionPrice m lam t s b ≤ m.aMax :=
  (StaffingModel.mem_actionSet_iff m).mp (optimalActionPrice_mem m lam t s b) |>.2

/-- Every feasible action has `qFunPrice` at most that of `optimalActionPrice`. -/
theorem le_qFunPrice_optimalActionPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) {a : ℕ} (ha : a ∈ m.actionSet) :
    qFunPrice m lam t s b a ≤ qFunPrice m lam t s b (optimalActionPrice m lam t s b) :=
  Optimization.ComparativeStatics.le_apply_smallestArgmax m.actionSet m.nonempty_actionSet
    (qFunPrice m lam t s b) ha

/-- Evaluating `qFunPrice` at `optimalActionPrice` recovers `valueFunPrice` when `t < m.T`. -/
theorem qFunPrice_optimalActionPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    qFunPrice m lam t s b (optimalActionPrice m lam t s b) = valueFunPrice m lam t s b := by
  rw [valueFunPrice_eq_sup'_qFunPrice m lam ht s b, optimalActionPrice_def]
  exact Optimization.ComparativeStatics.apply_smallestArgmax_eq_sup'
    m.actionSet m.nonempty_actionSet (qFunPrice m lam t s b)

/-- Unpriced smallest-index optimal staffing action `a*_t(s, b)`. -/
noncomputable def optimalAction {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) : ℕ :=
  optimalActionPrice m 0 t s b

/-- Definitional equality for `optimalAction`. -/
theorem optimalAction_def {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalAction m t s b = optimalActionPrice m 0 t s b := rfl

/-- The unpriced optimal action `optimalAction m t s b` belongs to `m.actionSet`. -/
@[grind .]
theorem optimalAction_mem {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalAction m t s b ∈ m.actionSet :=
  optimalActionPrice_mem m 0 t s b

/-- Lower bound `m.aMin ≤ optimalAction m t s b`. -/
@[simp, grind <=]
theorem aMin_le_optimalAction {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    m.aMin ≤ optimalAction m t s b :=
  aMin_le_optimalActionPrice m 0 t s b

/-- Upper bound `optimalAction m t s b ≤ m.aMax`. -/
@[simp, grind <=]
theorem optimalAction_le_aMax {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalAction m t s b ≤ m.aMax :=
  optimalActionPrice_le_aMax m 0 t s b

/-- Equivalence of `valueAtRem` under `withShadowPrice`: replacing `m` by `m.withShadowPrice hlam`
at price offset `lam'` equals `m` at offset `lam + lam'`. -/
theorem valueAtRem_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (lam' : ℝ) (rem s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueAtRem (m.withShadowPrice hlam) lam' rem s b = valueAtRem m (lam + lam') rem s b := by
  induction rem generalizing s b with
  | zero => simp
  | succ rem ih =>
    rw [valueAtRem_succ, valueAtRem_succ]
    refine Finset.sup'_congr (m.withShadowPrice hlam).nonempty_actionSet rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x ≤ m.xMax := Finset.mem_Iic.mp hx
    have hx'' : x ≤ (m.withShadowPrice hlam).xMax := hx'
    rw [dite_eq_left hx'', dite_eq_left hx']
    have ht1 : (m.withShadowPrice hlam).T - (rem + 1) < (m.withShadowPrice hlam).T :=
      Nat.sub_lt (m.withShadowPrice hlam).hT (Nat.succ_pos rem)
    have ht2 : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    rw [bayesUpdate_withShadowPrice_eq m hlam rfl ht1 ht2 b hx'' hx']
    simp only [StaffingModel.withShadowPrice_p, StaffingModel.withShadowPrice_cₐ,
      StaffingModel.withShadowPrice_cₚ, StaffingModel.withShadowPrice_cb,
      StaffingModel.withShadowPrice_v, StaffingModel.withShadowPrice_T,
      StaffingModel.withShadowPrice_emission, add_assoc]
    rw [ih]

@[simp, grind =]
theorem valueFunPrice_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (lam' : ℝ) (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice (m.withShadowPrice hlam) lam' t s b = valueFunPrice m (lam + lam') t s b := by
  rw [valueFunPrice_def, valueFunPrice_def, StaffingModel.withShadowPrice_T,
    valueAtRem_withShadowPrice]

@[simp, grind =]
theorem qFunPrice_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (lam' : ℝ) (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFunPrice (m.withShadowPrice hlam) lam' t s b a = qFunPrice m (lam + lam') t s b a := by
  by_cases ht : t < m.T
  · have ht' : t < (m.withShadowPrice hlam).T := ht
    rw [qFunPrice_eq_of_lt (m.withShadowPrice hlam) lam' ht' s b a,
      qFunPrice_eq_of_lt m (lam + lam') ht s b a]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x ≤ m.xMax := Finset.mem_Iic.mp hx
    have hx'' : x ≤ (m.withShadowPrice hlam).xMax := hx'
    rw [dite_eq_left hx'', dite_eq_left hx']
    rw [bayesUpdate_withShadowPrice_eq m hlam rfl ht' ht b hx'' hx']
    simp only [StaffingModel.withShadowPrice_p, StaffingModel.withShadowPrice_cₐ,
      StaffingModel.withShadowPrice_cₚ, StaffingModel.withShadowPrice_cb,
      StaffingModel.withShadowPrice_v, StaffingModel.withShadowPrice_emission,
      valueFunPrice_withShadowPrice, add_assoc]
  · have hle : m.T ≤ t := le_of_not_gt ht
    have hle' : (m.withShadowPrice hlam).T ≤ t := hle
    rw [qFunPrice_of_le (m.withShadowPrice hlam) lam' hle', qFunPrice_of_le m (lam + lam') hle]

@[simp, grind =]
theorem optimalActionPrice_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ}
    (hlam : 0 ≤ lam) (lam' : ℝ) (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalActionPrice (m.withShadowPrice hlam) lam' t s b =
      optimalActionPrice m (lam + lam') t s b := by
  rw [optimalActionPrice_def, optimalActionPrice_def]
  refine Optimization.ComparativeStatics.smallestArgmax_congr
    (StaffingModel.withShadowPrice_actionSet m hlam) ?_
  intro a _
  exact qFunPrice_withShadowPrice m hlam lam' t s b a

@[simp, grind =]
theorem valueFun_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    valueFun (m.withShadowPrice hlam) t s b = valueFunPrice m lam t s b := by
  rw [valueFun_def, valueFunPrice_withShadowPrice, add_zero]

@[simp, grind =]
theorem qFun_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (a : ℕ) :
    qFun (m.withShadowPrice hlam) t s b a = qFunPrice m lam t s b a := by
  rw [qFun_def, qFunPrice_withShadowPrice, add_zero]

@[simp, grind =]
theorem optimalAction_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    optimalAction (m.withShadowPrice hlam) t s b = optimalActionPrice m lam t s b := by
  rw [optimalAction_def, optimalActionPrice_withShadowPrice, add_zero]

/-- Expected cumulative driver-hours `D_t(s, b; lam)` consumed by the optimal policy from
remaining horizon `rem` onward under shadow price `lam`. -/
noncomputable def expectedDriversAtRem {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ℕ → ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ
  | 0, _, _ => 0
  | rem + 1, s, b =>
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    let aStar := optimalActionPrice m lam t s b
    (aStar : ℝ) + ∑ k : Fin K, b.weights k *
      ∑ x ∈ Finset.Iic m.xMax,
        (if hx : x ≤ m.xMax then
          expectedDriversAtRem m lam rem (nextBacklog m.v s x aStar)
            (bayesUpdate m t ht b x hx)
        else 0) * m.emission t k x

/-- Base case `rem = 0` of `expectedDriversAtRem`. -/
@[simp]
theorem expectedDriversAtRem_zero {K : ℕ} (m : StaffingModel K) (lam : ℝ) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversAtRem m lam 0 s b = 0 := rfl

/-- Recursive step `rem + 1` of `expectedDriversAtRem`. -/
theorem expectedDriversAtRem_succ {K : ℕ} (m : StaffingModel K) (lam : ℝ) (rem s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    let aStar := optimalActionPrice m lam t s b
    expectedDriversAtRem m lam (rem + 1) s b =
      (aStar : ℝ) + ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            expectedDriversAtRem m lam rem (nextBacklog m.v s x aStar)
              (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := rfl

/-- Expected remaining driver-hours `D_t(s, b; lam)` consumed from period `t` to the horizon under
shadow price `lam`. -/
noncomputable def expectedDriversPrice {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  expectedDriversAtRem m lam (m.T - t) s b

/-- Definitional equality for `expectedDriversPrice`. -/
theorem expectedDriversPrice_def {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversPrice m lam t s b = expectedDriversAtRem m lam (m.T - t) s b := rfl

/-- Terminal boundary condition `expectedDriversPrice m lam m.T s b = 0`. -/
@[simp, grind =]
theorem expectedDriversPrice_terminal {K : ℕ} (m : StaffingModel K) (lam : ℝ) (s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversPrice m lam m.T s b = 0 := by
  rw [expectedDriversPrice_def, Nat.sub_self, expectedDriversAtRem_zero]

/-- Terminal boundary condition `expectedDriversPrice m lam t s b = 0` for all `t ≥ m.T`. -/
theorem expectedDriversPrice_of_le {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ}
    (ht : m.T ≤ t) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversPrice m lam t s b = 0 := by
  rw [expectedDriversPrice_def, Nat.sub_eq_zero_of_le ht, expectedDriversAtRem_zero]

/-- One-step Bellman recursion for `expectedDriversPrice` at an active decision period `t < m.T`.
-/
theorem expectedDriversPrice_step {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ} (ht : t < m.T)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    let aStar := optimalActionPrice m lam t s b
    expectedDriversPrice m lam t s b =
      (aStar : ℝ) + ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x aStar)
              (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := by
  have hrem : m.T - t = (m.T - (t + 1)) + 1 := by omega
  have ht_eq : m.T - ((m.T - (t + 1)) + 1) = t := by omega
  rw [expectedDriversPrice_def, hrem, expectedDriversAtRem_succ]
  simp only [ht_eq, expectedDriversPrice_def]

/-- `Finset.attach`-form of `expectedDriversPrice_step` for `t < m.T`. -/
theorem expectedDriversPrice_step_attach {K : ℕ} (m : StaffingModel K) (lam : ℝ) {t : ℕ}
    (ht : t < m.T) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    let aStar := optimalActionPrice m lam t s b
    expectedDriversPrice m lam t s b =
      (aStar : ℝ) + ∑ k : Fin K, b.weights k *
        ∑ x ∈ (Finset.Iic m.xMax).attach,
          expectedDriversPrice m lam (t + 1) (nextBacklog m.v s x.1 aStar)
            (bayesUpdate m t ht b x.1 (Finset.mem_Iic.mp x.2)) * m.emission t k x.1 := by
  rw [expectedDriversPrice_step m lam ht s b]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [← Finset.sum_attach (Finset.Iic m.xMax)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dite_eq_left (Finset.mem_Iic.mp x.2)]

private lemma expectedDriversAtRem_nonneg {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    (rem s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    0 ≤ expectedDriversAtRem m lam rem s b := by
  induction rem generalizing s b with
  | zero => simp
  | succ rem ih =>
    rw [expectedDriversAtRem_succ]
    refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ ↦ ?_)
    refine mul_nonneg (b.weights_nonneg k) (Finset.sum_nonneg fun x hx ↦ ?_)
    have hx' : x ≤ m.xMax := Finset.mem_Iic.mp hx
    rw [dite_eq_left hx']
    have ht : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    exact mul_nonneg (ih _ _) (m.hemission_nonneg _ ht k x hx')

/-- Expected remaining driver-hours `expectedDriversPrice` are nonnegative. -/
theorem expectedDriversPrice_nonneg {K : ℕ} (m : StaffingModel K) (lam : ℝ) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    0 ≤ expectedDriversPrice m lam t s b :=
  expectedDriversAtRem_nonneg m lam (m.T - t) s b

/-- Unpriced expected remaining driver-hours `D_t(s, b)`. -/
noncomputable def expectedDrivers {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  expectedDriversPrice m 0 t s b

/-- Definitional equality for `expectedDrivers`. -/
theorem expectedDrivers_def {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDrivers m t s b = expectedDriversPrice m 0 t s b := rfl

private lemma expectedDriversAtRem_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ}
    (hlam : 0 ≤ lam) (lam' : ℝ) (rem s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversAtRem (m.withShadowPrice hlam) lam' rem s b =
      expectedDriversAtRem m (lam + lam') rem s b := by
  induction rem generalizing s b with
  | zero => simp
  | succ rem ih =>
    rw [expectedDriversAtRem_succ, expectedDriversAtRem_succ]
    congr 1
    · rw [optimalActionPrice_withShadowPrice, StaffingModel.withShadowPrice_T]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x ≤ m.xMax := Finset.mem_Iic.mp hx
      have hx'' : x ≤ (m.withShadowPrice hlam).xMax := hx'
      rw [dite_eq_left hx'', dite_eq_left hx']
      have ht1 : (m.withShadowPrice hlam).T - (rem + 1) < (m.withShadowPrice hlam).T :=
        Nat.sub_lt (m.withShadowPrice hlam).hT (Nat.succ_pos rem)
      have ht2 : m.T - (rem + 1) < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
      rw [bayesUpdate_withShadowPrice_eq m hlam rfl ht1 ht2 b hx'' hx']
      simp only [StaffingModel.withShadowPrice_T, StaffingModel.withShadowPrice_v,
        StaffingModel.withShadowPrice_emission, optimalActionPrice_withShadowPrice]
      rw [ih]

@[simp, grind =]
theorem expectedDriversPrice_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ}
    (hlam : 0 ≤ lam) (lam' : ℝ) (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDriversPrice (m.withShadowPrice hlam) lam' t s b =
      expectedDriversPrice m (lam + lam') t s b := by
  rw [expectedDriversPrice_def, expectedDriversPrice_def, StaffingModel.withShadowPrice_T,
    expectedDriversAtRem_withShadowPrice]

@[simp, grind =]
theorem expectedDrivers_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    expectedDrivers (m.withShadowPrice hlam) t s b = expectedDriversPrice m lam t s b := by
  rw [expectedDrivers_def, expectedDriversPrice_withShadowPrice, add_zero]

end BellmanRecursion

/-! ### Concrete non-degenerate SuperGlovo witness -/

section ConcreteWitness

/-- Persistent non-diagonal 3×3 row-stochastic transition matrix for the `K = 3` SuperGlovo
regime model (`main.tex`, Section 4.1). -/
def superGlovoTrans : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0.64 : ℝ), 0.30, 0.06], ![0.05, 0.70, 0.25], ![0.02, 0.10, 0.88]]

/-- Distinct, strictly positive time- and regime-dependent emission probabilities on `{0, 1, 2}`
for `t < 2` and `k : Fin 3`. -/
def superGlovoEmission (t : ℕ) (k : Fin 3) (x : ℕ) : ℝ :=
  match t, k.val, x with
  | 0, 0, 0 => 0.60
  | 0, 0, 1 => 0.30
  | 0, 0, 2 => 0.10
  | 0, 1, 0 => 0.30
  | 0, 1, 1 => 0.45
  | 0, 1, 2 => 0.25
  | 0, 2, 0 => 0.10
  | 0, 2, 1 => 0.30
  | 0, 2, 2 => 0.60
  | 1, 0, 0 => 0.50
  | 1, 0, 1 => 0.35
  | 1, 0, 2 => 0.15
  | 1, 1, 0 => 0.25
  | 1, 1, 1 => 0.40
  | 1, 1, 2 => 0.35
  | 1, 2, 0 => 0.05
  | 1, 2, 1 => 0.25
  | 1, 2, 2 => 0.70
  | _, _, _ => 0

/-- Nonnegativity of every entry of `superGlovoTrans`. -/
theorem superGlovoTrans_nonneg (i j : Fin 3) : 0 ≤ superGlovoTrans i j := by
  fin_cases i <;> fin_cases j <;> simp [superGlovoTrans] <;> norm_num

/-- Row-stochasticity of `superGlovoTrans`. -/
theorem superGlovoTrans_rowSum (i : Fin 3) : ∑ j : Fin 3, superGlovoTrans i j = 1 := by
  fin_cases i <;> simp [superGlovoTrans, Fin.sum_univ_three] <;> norm_num

/-- Nonnegativity of `superGlovoEmission` on `{0, 1, 2}` for `t < 2`. -/
theorem superGlovoEmission_nonneg :
    ∀ t < 2, ∀ (k : Fin 3) x, x ≤ 2 → 0 ≤ superGlovoEmission t k x := by
  intro t ht k x hx
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals
    fin_cases k <;>
    · obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      all_goals
        simp [superGlovoEmission]
        norm_num

/-- Normalization of `superGlovoEmission` on `Finset.Iic 2` for `t < 2`. -/
theorem superGlovoEmission_sum :
    ∀ t < 2, ∀ (k : Fin 3), ∑ x ∈ Finset.Iic 2, superGlovoEmission t k x = 1 := by
  intro t ht k
  have hIic : Finset.Iic (2 : ℕ) = {0, 1, 2} := by decide
  rw [hIic]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals fin_cases k <;> simp [superGlovoEmission] <;> norm_num

/-- Non-degenerate intended-domain witness `StaffingModel 3` instantiated with the Table 2 economic
parameters (`p = 20`, `cₐ = 15`, `cₚ = 5`, `cb = 18`, `cLost = 25`, `v = 2`, `aMin = 0`,
`aMax = 50`), horizon `T = 2`, demand truncation `xMax = 2`, `superGlovoTrans`, and
`superGlovoEmission`. -/
def superGlovoBaseModel : StaffingModel 3 where
  T := 2
  hT := by omega
  p := 20
  cₐ := 15
  cₚ := 5
  cb := 18
  cLost := 25
  hp := by norm_num
  hca := by norm_num
  hcp := by norm_num
  hcb := by norm_num
  hclost := by norm_num
  hq := by norm_num
  hcb_gt := by norm_num
  hclost_gt := by norm_num
  v := 2
  hv := by omega
  aMin := 0
  aMax := 50
  ha := by omega
  xMax := 2
  trans := superGlovoTrans
  htrans_nonneg := superGlovoTrans_nonneg
  htrans_rowSum := superGlovoTrans_rowSum
  emission := superGlovoEmission
  hemission_nonneg := superGlovoEmission_nonneg
  hemission_sum := superGlovoEmission_sum

/-- Minimum staffing floor `aMin = 0` of `superGlovoBaseModel`. -/
@[simp, grind =]
theorem superGlovoBaseModel_aMin : superGlovoBaseModel.aMin = 0 := rfl

/-- Exact stationary prior belief `(11 / 146, 42 / 146, 93 / 146)` of `superGlovoTrans` on
`Convexity.StdSimplex ℝ (Fin 3)` (`πᵀ T = πᵀ`, `main.tex`, Section
4.1, line 484). -/
noncomputable def superGlovoPrior : Convexity.StdSimplex ℝ (Fin 3) :=
  mkBelief ![11 / 146, 42 / 146, 93 / 146]
    (fun k ↦ by fin_cases k <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- `superGlovoPrior` is an exact stationary belief (`πᵀ T = πᵀ`) of `superGlovoBaseModel`. -/
theorem isStationaryBelief_superGlovoPrior :
    IsStationaryBelief superGlovoBaseModel superGlovoPrior := by
  rw [isStationaryBelief_iff]
  ext j
  fin_cases j <;>
    simp [bayesPredict_weights, bayesPredictVec_def, Fin.sum_univ_three, superGlovoBaseModel,
      superGlovoTrans, superGlovoPrior] <;>
    norm_num

/-- Every entry of `superGlovoBaseModel.trans` is strictly positive. -/
theorem superGlovoBaseModel_trans_pos (i j : Fin 3) : 0 < superGlovoBaseModel.trans i j := by
  fin_cases i <;> fin_cases j <;> simp [superGlovoBaseModel, superGlovoTrans] <;> norm_num

/-- Every active-period emission mass `superGlovoBaseModel.emission t k x` (`t < 2`, `x ≤ 2`) is
strictly positive. -/
theorem superGlovoBaseModel_emission_pos {t : ℕ} (ht : t < superGlovoBaseModel.T) (k : Fin 3)
    {x : ℕ} (hx : x ≤ superGlovoBaseModel.xMax) :
    0 < superGlovoBaseModel.emission t k x := by
  change t < 2 at ht
  change x ≤ 2 at hx
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals
    fin_cases k <;>
    · obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      all_goals
        simp [superGlovoBaseModel, superGlovoEmission]
        norm_num

/-- Every coordinate of `superGlovoPrior` is strictly positive. -/
theorem superGlovoPrior_pos (k : Fin 3) : 0 < superGlovoPrior.weights k := by
  fin_cases k <;> simp [superGlovoPrior]

/-- Sanity check: `bayesUpdate` preserves interiority on `superGlovoBaseModel` and
`superGlovoPrior`. -/
theorem superGlovo_bayesUpdate_pos {t : ℕ} (ht : t < superGlovoBaseModel.T) {x : ℕ}
    (hx : x ≤ superGlovoBaseModel.xMax) (j : Fin 3) :
    0 < (bayesUpdate superGlovoBaseModel t ht superGlovoPrior x hx).weights j :=
  bayesUpdate_mem_interior_of_pos superGlovoBaseModel ht hx superGlovoPrior_pos
    (fun i ↦ superGlovoBaseModel_emission_pos ht i hx) superGlovoBaseModel_trans_pos j

/-- Full-utilization driver-hour margin `v * p - v * cₚ - cₐ = 15 > 0` for `superGlovoBaseModel`
(`main.tex`, Sections 3.1 and 5.1, lines 205 and 522). -/
theorem superGlovoBaseModel_viability_eq :
    (superGlovoBaseModel.v : ℝ) * superGlovoBaseModel.p -
      (superGlovoBaseModel.v : ℝ) * superGlovoBaseModel.cₚ - superGlovoBaseModel.cₐ = 15 := by
  simp [superGlovoBaseModel]
  norm_num

/-- Exact value of the translation constant `superGlovoBaseModel.kappa = -21`. -/
theorem superGlovoBaseModel_kappa_eq : superGlovoBaseModel.kappa = -21 := by
  simp [StaffingModel.kappa_def, StaffingModel.netMargin_def, superGlovoBaseModel]
  norm_num

end ConcreteWitness

end Papers.arxiv_2607_06816

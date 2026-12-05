module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_13630.RadialPushforward

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-$p$ Radial Markov Chain, Drift-Variance Laws, and Bulk Stationarity

Formalizes the depth-$p$ time-inhomogeneous radial Markov chain (`thm:depth-p-radial-markov` in
Appendix B, `app:measure-shell-reduction`) and the one-step drift, variance, bulk fixed point,
reversibility, stationarity, and constructive-angle analysis of Section 5.1
(`subsec:probabilistic-normalized-shell-kernel`) of Onah, Hadfield, and Michielsen, *Separating
Geometry From Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.13630».markovPathWeight`, `Papers.«arxiv-2607.13630».markovPathPMF`,
  `Papers.«arxiv-2607.13630».radialMarginalProb`, `Papers.«arxiv-2607.13630».radialPairProb`,
  `Papers.«arxiv-2607.13630».radialHistoryProb`,
  `Papers.«arxiv-2607.13630».depth_p_radial_markov_joint`,
  `Papers.«arxiv-2607.13630».depth_p_radial_markov_property`,
  `Papers.«arxiv-2607.13630».depth_p_radial_one_step_transition`,
  `Papers.«arxiv-2607.13630».depth_p_radial_markov_recursion`.
- `Papers.«arxiv-2607.13630».radialStepExpectation`,
  `Papers.«arxiv-2607.13630».radialStepVariance`,
  `Papers.«arxiv-2607.13630».radialStepExpectation_eq`,
  `Papers.«arxiv-2607.13630».radialStepVariance_eq`,
  `Papers.«arxiv-2607.13630».integral_poissonBinomialMeasure_eq_radialStepExpectation`,
  `Papers.«arxiv-2607.13630».radial_drift_fixed_point`,
  `Papers.«arxiv-2607.13630».stationaryRadialLaw`,
  `Papers.«arxiv-2607.13630».isProbDist_stationaryRadialLaw`,
  `Papers.«arxiv-2607.13630».isReversibleMeasure_stationaryRadialLaw`,
  `Papers.«arxiv-2607.13630».isStationaryMeasure_stationaryRadialLaw`,
  `Papers.«arxiv-2607.13630».sum_normalizedShellKernel_mul_stationaryRadialLaw`,
  `Papers.«arxiv-2607.13630».radialShellLaw_uniformInitialShellLaw_zero`,
  `Papers.«arxiv-2607.13630».radialShellLaw_uniformInitialShellLaw_eq`,
  `Papers.«arxiv-2607.13630».isProbDist_uniformConfigDist`,
  `Papers.«arxiv-2607.13630».radialMarginalProb_uniform_zero`,
  `Papers.«arxiv-2607.13630».radialMarginalProb_uniform_eq_stationary`,
  `Papers.«arxiv-2607.13630».pPlus_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».pMinus_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».radialStepExpectation_zero_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».witness_radialMarkov_four_two`.

## Source correspondence

Formalizes `thm:depth-p-radial-markov`, `eq:radial-markov-kernel-general`, and
`eq:radial-law-recursion-general` from `app.tex`, together with
`subsec:probabilistic-normalized-shell-kernel` from `main.tex`
(`arXiv:2607.13630v4`).
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators ENNReal unitInterval
open MeasureTheory ProbabilityTheory QuantumInformation

/-! ### 1. Depth-$p$ Radial Markov Chain (`thm:depth-p-radial-markov`) -/

section DepthPRadialMarkov

private lemma filter_hammingDist_eq_hammingSphere {m n : ℕ} (y : Fin m → Fin n) (r : ℕ) :
    (Finset.univ.filter fun z : Fin m → Fin n ↦ hammingDist z y = r) =
      TauCeti.hammingSphere y r := by
  ext z; simp [hammingDist_comm]

/-- Path weight of the time-inhomogeneous depth-$p$ Markov chain on $[n]^m$. -/
noncomputable def markovPathWeight (m n : ℕ) (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) (p : ℕ)
    (path : Fin (p + 1) → Fin m → Fin n) : ℝ :=
  μ₀ (path 0) * ∏ j : Fin p, productProbKernel m n (β j.1) (path j.succ) (path j.castSucc)
lemma markovPathWeight_def (m n : ℕ) (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) (p : ℕ)
    (path : Fin (p + 1) → Fin m → Fin n) :
    markovPathWeight m n μ₀ β p path =
      μ₀ (path 0) *
        ∏ j : Fin p, productProbKernel m n (β j.1) (path j.succ) (path j.castSucc) := by rfl
@[simp] lemma markovPathWeight_zero (m n : ℕ) (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ)
    (path : Fin 1 → Fin m → Fin n) :
    markovPathWeight m n μ₀ β 0 path = μ₀ (path 0) := by simp [markovPathWeight_def]

private def finSnocEquiv (α : Type*) (p : ℕ) :
    (Fin (p + 2) → α) ≃ (Fin (p + 1) → α) × α where
  toFun path := (fun i ↦ path i.castSucc, path (Fin.last (p + 1)))
  invFun q := Fin.snoc (α := fun _ ↦ α) q.1 q.2
  left_inv path := funext fun i ↦ Fin.lastCases (by simp [Fin.snoc_last])
    (fun j ↦ by simp [Fin.snoc_castSucc]) i
  right_inv q :=
    Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) q.2 q.1 i)
      (Fin.snoc_last (α := fun _ ↦ α) q.2 q.1)

private lemma markovPathWeight_snoc (m n : ℕ) (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) (p : ℕ)
    (init : Fin (p + 1) → Fin m → Fin n) (last : Fin m → Fin n) :
    markovPathWeight m n μ₀ β (p + 1) (Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last) =
      markovPathWeight m n μ₀ β p init *
        productProbKernel m n (β p) last (init (Fin.last p)) := by
  rw [markovPathWeight_def, markovPathWeight_def, Fin.prod_univ_castSucc]
  have h0 : Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last 0 = init 0 := by simp
  have hlast : Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last (Fin.last p).succ = last := by
    rw [Fin.succ_last, Fin.snoc_last]
  have hprev : Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last (Fin.last p).castSucc =
      init (Fin.last p) := Fin.snoc_castSucc (α := fun _ ↦ Fin m → Fin n) last init (Fin.last p)
  have hprod : (∏ j : Fin p, productProbKernel m n (β j.castSucc.1)
      (Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last j.castSucc.succ)
      (Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last j.castSucc.castSucc)) =
      ∏ j : Fin p, productProbKernel m n (β j.1) (init j.succ) (init j.castSucc) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Fin.val_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [h0, hlast, hprev, hprod, Fin.val_last]; ring

/-- Nonnegativity of `markovPathWeight` for $n \ge 2$ and nonnegative $\mu_0$. -/
lemma markovPathWeight_nonneg {m n : ℕ} (hn : 2 ≤ n) {μ₀ : (Fin m → Fin n) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (β : ℕ → ℝ) (p : ℕ) (path : Fin (p + 1) → Fin m → Fin n) :
    0 ≤ markovPathWeight m n μ₀ β p path :=
  mul_nonneg (hμ₀ (path 0))
    (Finset.prod_nonneg fun j _ ↦ productProbKernel_nonneg hn (β j.1) _ _)

/-- Marginalizing out future steps beyond depth $\ell \le p$ in `markovPathWeight`. -/
lemma sum_markovPathWeight_prefix {m n : ℕ} (hn : 2 ≤ n) (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ)
    {ℓ p : ℕ} (hℓ : ℓ ≤ p) (g : (Fin (ℓ + 1) → Fin m → Fin n) → ℝ) :
    ∑ path : Fin (p + 1) → Fin m → Fin n,
        g (fun i ↦ path ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hℓ)⟩) *
          markovPathWeight m n μ₀ β p path =
      ∑ pref : Fin (ℓ + 1) → Fin m → Fin n,
        g pref * markovPathWeight m n μ₀ β ℓ pref := by
  induction p with
  | zero => obtain rfl : ℓ = 0 := Nat.eq_zero_of_le_zero hℓ; rfl
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hℓ with rfl | hlt
    · rfl
    · have hle : ℓ ≤ p := Nat.lt_succ_iff.mp hlt
      rw [← Equiv.sum_comp (finSnocEquiv (Fin m → Fin n) p).symm, Fintype.sum_prod_type]
      have hinner : ∀ init : Fin (p + 1) → Fin m → Fin n,
          ∑ last : Fin m → Fin n,
              g (fun i ↦ Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last
                  ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hℓ)⟩) *
                markovPathWeight m n μ₀ β (p + 1)
                  (Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last) =
            g (fun i ↦ init
                ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hle)⟩) *
              markovPathWeight m n μ₀ β p init := by
        intro init
        have harg : ∀ last : Fin m → Fin n,
            (fun i : Fin (ℓ + 1) ↦ Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last
                ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hℓ)⟩) =
              fun i : Fin (ℓ + 1) ↦ init
                ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hle)⟩ := fun last ↦
          funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin m → Fin n) last init
            ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hle)⟩
        simp_rw [harg, markovPathWeight_snoc, ← mul_assoc, ← Finset.mul_sum,
          sum_productProbKernel hn (β p) (init (Fin.last p)), mul_one]
      simp_rw [finSnocEquiv, Equiv.coe_fn_symm_mk, hinner]
      exact ih hle

/-- `markovPathWeight` is a probability distribution on length-$p$ paths for $n \ge 2$. -/
theorem isProbDist_markovPathWeight {m n : ℕ} (hn : 2 ≤ n) {μ₀ : (Fin m → Fin n) → ℝ}
    (hμ₀ : IsProbDist μ₀) (β : ℕ → ℝ) (p : ℕ) :
    IsProbDist (markovPathWeight m n μ₀ β p) := by
  rw [isProbDist_iff]
  refine ⟨markovPathWeight_nonneg hn hμ₀.nonneg β p, ?_⟩
  have h := sum_markovPathWeight_prefix hn μ₀ β (Nat.zero_le p) (fun _ ↦ (1 : ℝ))
  simp only [one_mul, markovPathWeight_zero] at h
  rw [h, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m → Fin n)).symm]
  simpa using hμ₀.sum_eq_one

/-- Path probability mass function of the depth-$p$ Markov chain on $[n]^m$. -/
noncomputable def markovPathPMF {m n : ℕ} (hn : 2 ≤ n) {μ₀ : (Fin m → Fin n) → ℝ}
    (hμ₀ : IsProbDist μ₀) (β : ℕ → ℝ) (p : ℕ) : PMF (Fin (p + 1) → Fin m → Fin n) :=
  (isProbDist_markovPathWeight hn hμ₀ β p).toPMF
lemma markovPathPMF_def {m n : ℕ} (hn : 2 ≤ n) {μ₀ : (Fin m → Fin n) → ℝ}
    (hμ₀ : IsProbDist μ₀) (β : ℕ → ℝ) (p : ℕ) :
    markovPathPMF hn hμ₀ β p = (isProbDist_markovPathWeight hn hμ₀ β p).toPMF := by rfl
@[simp] lemma markovPathPMF_apply {m n : ℕ} (hn : 2 ≤ n) {μ₀ : (Fin m → Fin n) → ℝ}
    (hμ₀ : IsProbDist μ₀) (β : ℕ → ℝ) (p : ℕ) (path : Fin (p + 1) → Fin m → Fin n) :
    markovPathPMF hn hμ₀ β p path = ENNReal.ofReal (markovPathWeight m n μ₀ β p path) := by rfl

/-- Marginal radial probability $\Pr(R_\ell = r)$ at step $\ell \le p$. -/
noncomputable def radialMarginalProb (m n : ℕ) (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) (p ℓ r : ℕ) : ℝ :=
  if h : ℓ ≤ p then
    ∑ path ∈ Finset.univ.filter
        (fun q : Fin (p + 1) → Fin m → Fin n ↦ hammingDist (q ⟨ℓ, Nat.lt_succ_of_le h⟩) y = r),
      markovPathWeight m n μ₀ β p path
  else 0
lemma radialMarginalProb_def (m n : ℕ) (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) (p ℓ r : ℕ) :
    radialMarginalProb m n y μ₀ β p ℓ r =
      if h : ℓ ≤ p then
        ∑ path ∈ Finset.univ.filter
            (fun q : Fin (p + 1) → Fin m → Fin n ↦
              hammingDist (q ⟨ℓ, Nat.lt_succ_of_le h⟩) y = r),
          markovPathWeight m n μ₀ β p path
      else 0 := by rfl
/-- Expansion of `radialMarginalProb` when $\ell \le p$. -/
lemma radialMarginalProb_of_le {m n : ℕ} (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ ≤ p) (r : ℕ) :
    radialMarginalProb m n y μ₀ β p ℓ r =
      ∑ path ∈ Finset.univ.filter
          (fun q : Fin (p + 1) → Fin m → Fin n ↦
            hammingDist (q ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) y = r),
        markovPathWeight m n μ₀ β p path := by simp [radialMarginalProb_def, hℓ]

/-- The pushforward of `markovPathPMF` under the step-$\ell$ radial projection equals
`radialMarginalProb`. -/
theorem toReal_map_markovPathPMF_radial {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    {μ₀ : (Fin m → Fin n) → ℝ} (hμ₀ : IsProbDist μ₀) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ ≤ p)
    (r : Fin (m + 1)) :
    ((markovPathPMF hn hμ₀ β p).map
        (fun q ↦ radialMapFin y (q ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)) r).toReal =
      radialMarginalProb m n y μ₀ β p ℓ r.1 := by
  rw [PMF.map_apply, tsum_fintype, radialMarginalProb_of_le y μ₀ β hℓ r.1]
  trans (ENNReal.ofReal (∑ path ∈ Finset.univ.filter
      (fun q : Fin (p + 1) → Fin m → Fin n ↦
        hammingDist (q ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) y = r.1),
      markovPathWeight m n μ₀ β p path)).toReal
  · congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ markovPathWeight_nonneg hn hμ₀.nonneg β p q,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : hammingDist (q ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) y = r.1
    · simp [Fin.ext_iff, h]
    · simp [Fin.ext_iff, h, Ne.symm h]
  · exact ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun q _ ↦ markovPathWeight_nonneg hn hμ₀.nonneg β p q)

/-- Joint radial history probability $\Pr(R_0 = r_0, \dots, R_\ell = r_\ell)$ for $\ell \le p$. -/
noncomputable def radialHistoryProb (m n : ℕ) (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) (p ℓ : ℕ) (hist : Fin (ℓ + 1) → ℕ) : ℝ :=
  if h : ℓ ≤ p then
    ∑ path ∈ Finset.univ.filter
        (fun q : Fin (p + 1) → Fin m → Fin n ↦
          ∀ i : Fin (ℓ + 1),
            hammingDist (q ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) h)⟩) y =
              hist i),
      markovPathWeight m n μ₀ β p path
  else 0
lemma radialHistoryProb_def (m n : ℕ) (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) (p ℓ : ℕ) (hist : Fin (ℓ + 1) → ℕ) :
    radialHistoryProb m n y μ₀ β p ℓ hist =
      if h : ℓ ≤ p then
        ∑ path ∈ Finset.univ.filter
            (fun q : Fin (p + 1) → Fin m → Fin n ↦
              ∀ i : Fin (ℓ + 1),
                hammingDist (q ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) h)⟩) y =
                  hist i),
          markovPathWeight m n μ₀ β p path
      else 0 := by rfl
/-- Expansion of `radialHistoryProb` when $\ell \le p$. -/
lemma radialHistoryProb_of_le {m n : ℕ} (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ ≤ p) (hist : Fin (ℓ + 1) → ℕ) :
    radialHistoryProb m n y μ₀ β p ℓ hist =
      ∑ path ∈ Finset.univ.filter
          (fun q : Fin (p + 1) → Fin m → Fin n ↦
            ∀ i : Fin (ℓ + 1),
              hammingDist (q ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hℓ)⟩) y =
                hist i),
        markovPathWeight m n μ₀ β p path := by simp [radialHistoryProb_def, hℓ]

private lemma radialHistoryProb_eq_prefix {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ ≤ p) (hist : Fin (ℓ + 1) → ℕ) :
    radialHistoryProb m n y μ₀ β p ℓ hist =
      ∑ pref ∈ Finset.univ.filter
          (fun q : Fin (ℓ + 1) → Fin m → Fin n ↦
            ∀ i : Fin (ℓ + 1), hammingDist (q i) y = hist i),
        markovPathWeight m n μ₀ β ℓ pref := by
  rw [radialHistoryProb_of_le y μ₀ β hℓ hist, Finset.sum_filter, Finset.sum_filter]
  simpa only [ite_mul, one_mul, zero_mul] using sum_markovPathWeight_prefix hn μ₀ β hℓ
    (fun q ↦ if ∀ i : Fin (ℓ + 1), hammingDist (q i) y = hist i then (1 : ℝ) else 0)

/-- Joint full-history Markov identity: extending any radial history $(r_0, \dots, r_\ell)$ by
$R_{\ell + 1} = r$ multiplies the joint probability by $P_{r, r_\ell}^{(\beta_\ell)}$
(`thm:depth-p-radial-markov`, `eq:radial-markov-kernel-general`). -/
theorem depth_p_radial_markov_joint {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p)
    (hist : Fin (ℓ + 1) → ℕ) (r : ℕ) :
    radialHistoryProb m n y μ₀ β p (ℓ + 1) (Fin.snoc (α := fun _ ↦ ℕ) hist r) =
      normalizedShellKernel m n (β ℓ) r (hist (Fin.last ℓ)) *
        radialHistoryProb m n y μ₀ β p ℓ hist := by
  rw [radialHistoryProb_eq_prefix hn y μ₀ β hℓ,
    radialHistoryProb_eq_prefix hn y μ₀ β (Nat.le_of_lt hℓ), Finset.sum_filter,
    ← Equiv.sum_comp (finSnocEquiv (Fin m → Fin n) ℓ).symm, Fintype.sum_prod_type]
  simp_rw [finSnocEquiv, Equiv.coe_fn_symm_mk, markovPathWeight_snoc]
  have hcond : ∀ (init : Fin (ℓ + 1) → Fin m → Fin n) (last : Fin m → Fin n),
      (∀ i : Fin (ℓ + 2),
          hammingDist (Fin.snoc (α := fun _ ↦ Fin m → Fin n) init last i) y =
            Fin.snoc (α := fun _ ↦ ℕ) hist r i) ↔
        (∀ i : Fin (ℓ + 1), hammingDist (init i) y = hist i) ∧ hammingDist last y = r :=
    fun init last ↦ ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
        by simpa [Fin.snoc_last] using h (Fin.last (ℓ + 1))⟩,
      fun ⟨hi, hl⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hl)
        (fun j ↦ by simpa [Fin.snoc_castSucc] using hi j) i⟩
  simp_rw [hcond]; rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun init _ ↦ ?_
  by_cases hinit : ∀ i : Fin (ℓ + 1), hammingDist (init i) y = hist i
  · simp only [iff_true_intro hinit, true_and, ↓reduceIte]
    rw [← Finset.sum_filter, ← Finset.mul_sum, filter_hammingDist_eq_hammingSphere,
      sum_hammingSphere_productProbKernel hn (β ℓ) y (init (Fin.last ℓ)) r,
      hinit (Fin.last ℓ), mul_comm]
  · simp [hinit]

/-- Full-history conditional Markov property: whenever a radial history has nonzero probability,
$\Pr(R_{\ell + 1} = r \mid R_0 = r_0, \dots, R_\ell = r_\ell) = P_{r, r_\ell}^{(\beta_\ell)}$
(`thm:depth-p-radial-markov`, `eq:radial-markov-kernel-general`). -/
theorem depth_p_radial_markov_property {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p)
    (hist : Fin (ℓ + 1) → ℕ) (hpos : radialHistoryProb m n y μ₀ β p ℓ hist ≠ 0) (r : ℕ) :
    radialHistoryProb m n y μ₀ β p (ℓ + 1) (Fin.snoc (α := fun _ ↦ ℕ) hist r) /
        radialHistoryProb m n y μ₀ β p ℓ hist =
      normalizedShellKernel m n (β ℓ) r (hist (Fin.last ℓ)) := by
  rw [depth_p_radial_markov_joint hn y μ₀ β hℓ hist r, mul_div_cancel_right₀ _ hpos]

private lemma radialMarginalProb_eq_prefix {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ ≤ p) (r : ℕ) :
    radialMarginalProb m n y μ₀ β p ℓ r =
      ∑ pref ∈ Finset.univ.filter
          (fun q : Fin (ℓ + 1) → Fin m → Fin n ↦ hammingDist (q (Fin.last ℓ)) y = r),
        markovPathWeight m n μ₀ β ℓ pref := by
  rw [radialMarginalProb_of_le y μ₀ β hℓ r, Finset.sum_filter, Finset.sum_filter]
  simpa only [ite_mul, one_mul, zero_mul, Fin.val_last] using
    sum_markovPathWeight_prefix hn μ₀ β hℓ
      (fun q ↦ if hammingDist (q (Fin.last ℓ)) y = r then (1 : ℝ) else 0)

/-- Joint two-time radial probability $\Pr(R_\ell = t, R_{\ell + 1} = r)$ for $\ell < p$. -/
noncomputable def radialPairProb (m n : ℕ) (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) (p ℓ t r : ℕ) : ℝ :=
  if h : ℓ < p then
    ∑ path ∈ Finset.univ.filter
        (fun q : Fin (p + 1) → Fin m → Fin n ↦
          hammingDist (q ⟨ℓ, Nat.lt_trans h (Nat.lt_succ_self p)⟩) y = t ∧
            hammingDist (q ⟨ℓ + 1, Nat.succ_lt_succ h⟩) y = r),
      markovPathWeight m n μ₀ β p path
  else 0
lemma radialPairProb_def (m n : ℕ) (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) (p ℓ t r : ℕ) :
    radialPairProb m n y μ₀ β p ℓ t r =
      if h : ℓ < p then
        ∑ path ∈ Finset.univ.filter
            (fun q : Fin (p + 1) → Fin m → Fin n ↦
              hammingDist (q ⟨ℓ, Nat.lt_trans h (Nat.lt_succ_self p)⟩) y = t ∧
                hammingDist (q ⟨ℓ + 1, Nat.succ_lt_succ h⟩) y = r),
          markovPathWeight m n μ₀ β p path
      else 0 := by rfl
/-- Expansion of `radialPairProb` when $\ell < p$. -/
lemma radialPairProb_of_lt {m n : ℕ} (y : Fin m → Fin n) (μ₀ : (Fin m → Fin n) → ℝ)
    (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p) (t r : ℕ) :
    radialPairProb m n y μ₀ β p ℓ t r =
      ∑ path ∈ Finset.univ.filter
          (fun q : Fin (p + 1) → Fin m → Fin n ↦
            hammingDist (q ⟨ℓ, Nat.lt_trans hℓ (Nat.lt_succ_self p)⟩) y = t ∧
              hammingDist (q ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩) y = r),
        markovPathWeight m n μ₀ β p path := by simp [radialPairProb_def, hℓ]

/-- The pushforward of `markovPathPMF` under $(R_\ell, R_{\ell + 1})$ equals `radialPairProb`. -/
theorem toReal_map_markovPathPMF_radial_pair {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    {μ₀ : (Fin m → Fin n) → ℝ} (hμ₀ : IsProbDist μ₀) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p)
    (t r : Fin (m + 1)) :
    ((markovPathPMF hn hμ₀ β p).map
        (fun q ↦ (radialMapFin y (q ⟨ℓ, Nat.lt_trans hℓ (Nat.lt_succ_self p)⟩),
          radialMapFin y (q ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩))) (t, r)).toReal =
      radialPairProb m n y μ₀ β p ℓ t.1 r.1 := by
  rw [PMF.map_apply, tsum_fintype, radialPairProb_of_lt y μ₀ β hℓ t.1 r.1]
  trans (ENNReal.ofReal (∑ path ∈ Finset.univ.filter
      (fun q : Fin (p + 1) → Fin m → Fin n ↦
        hammingDist (q ⟨ℓ, Nat.lt_trans hℓ (Nat.lt_succ_self p)⟩) y = t.1 ∧
          hammingDist (q ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩) y = r.1),
      markovPathWeight m n μ₀ β p path)).toReal
  · congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ markovPathWeight_nonneg hn hμ₀.nonneg β p q,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : hammingDist (q ⟨ℓ, Nat.lt_trans hℓ (Nat.lt_succ_self p)⟩) y = t.1 ∧
        hammingDist (q ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩) y = r.1 <;>
      simp [Prod.ext_iff, Fin.ext_iff, h, eq_comm]
  · exact ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun q _ ↦ markovPathWeight_nonneg hn hμ₀.nonneg β p q)

/-- Joint two-time factorization $\Pr(R_\ell = t, R_{\ell + 1} = r) = P_{r, t}^{(\beta_\ell)}
\Pr(R_\ell = t)$ for $\ell < p$ (`thm:depth-p-radial-markov`). -/
theorem depth_p_radial_one_step_joint {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p) (t r : ℕ) :
    radialPairProb m n y μ₀ β p ℓ t r =
      normalizedShellKernel m n (β ℓ) r t * radialMarginalProb m n y μ₀ β p ℓ t := by
  have hred : radialPairProb m n y μ₀ β p ℓ t r =
      ∑ pref : Fin (ℓ + 2) → Fin m → Fin n,
        (if hammingDist (pref (Fin.last ℓ).castSucc) y = t ∧
            hammingDist (pref (Fin.last (ℓ + 1))) y = r then (1 : ℝ) else 0) *
          markovPathWeight m n μ₀ β (ℓ + 1) pref := by
    rw [radialPairProb_of_lt y μ₀ β hℓ t r, Finset.sum_filter]
    simpa only [ite_mul, one_mul, zero_mul, Fin.val_castSucc, Fin.val_last] using
      sum_markovPathWeight_prefix hn μ₀ β hℓ
        (fun pref : Fin (ℓ + 2) → Fin m → Fin n ↦
          if hammingDist (pref (Fin.last ℓ).castSucc) y = t ∧
              hammingDist (pref (Fin.last (ℓ + 1))) y = r then (1 : ℝ) else 0)
  rw [hred, radialMarginalProb_eq_prefix hn y μ₀ β (Nat.le_of_lt hℓ) t,
    ← Equiv.sum_comp (finSnocEquiv (Fin m → Fin n) ℓ).symm, Fintype.sum_prod_type]
  simp_rw [finSnocEquiv, Equiv.coe_fn_symm_mk, markovPathWeight_snoc, Fin.snoc_castSucc,
    Fin.snoc_last]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun init _ ↦ ?_
  by_cases ht : hammingDist (init (Fin.last ℓ)) y = t
  · simp only [ht, true_and, ↓reduceIte, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum, filter_hammingDist_eq_hammingSphere,
      sum_hammingSphere_productProbKernel hn (β ℓ) y (init (Fin.last ℓ)) r, ht, mul_comm]
  · simp [ht]

/-- One-step Markov transition conditional probability: for $\ell < p$ and
`radialMarginalProb m n y μ₀ β p ℓ t ≠ 0`, $\Pr(R_\ell = t, R_{\ell + 1} = r) / \Pr(R_\ell = t) =
P_{r, t}^{(\beta_\ell)}$ (`thm:depth-p-radial-markov`, `eq:radial-markov-kernel-general`). -/
theorem depth_p_radial_one_step_transition {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p) {t : ℕ}
    (hpos : radialMarginalProb m n y μ₀ β p ℓ t ≠ 0) (r : ℕ) :
    radialPairProb m n y μ₀ β p ℓ t r / radialMarginalProb m n y μ₀ β p ℓ t =
      normalizedShellKernel m n (β ℓ) r t := by
  rw [depth_p_radial_one_step_joint hn y μ₀ β hℓ t r, mul_div_cancel_right₀ _ hpos]

/-- Marginal radial recursion
$\rho_r^{(\ell + 1)} = \sum_{t=0}^m P_{r, t}^{(\beta_\ell)} \rho_t^{(\ell)}$
(`thm:depth-p-radial-markov`, `eq:radial-law-recursion-general`). -/
theorem depth_p_radial_markov_recursion {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ < p) (r : ℕ) :
    radialMarginalProb m n y μ₀ β p (ℓ + 1) r =
      ∑ t ∈ Finset.range (m + 1),
        normalizedShellKernel m n (β ℓ) r t * radialMarginalProb m n y μ₀ β p ℓ t := by
  rw [radialMarginalProb_eq_prefix hn y μ₀ β hℓ r, Finset.sum_filter,
    ← Equiv.sum_comp (finSnocEquiv (Fin m → Fin n) ℓ).symm, Fintype.sum_prod_type]
  simp_rw [finSnocEquiv, Equiv.coe_fn_symm_mk, markovPathWeight_snoc, Fin.snoc_last]
  have hinner : ∀ init : Fin (ℓ + 1) → Fin m → Fin n,
      (∑ last : Fin m → Fin n,
          if hammingDist last y = r then
            markovPathWeight m n μ₀ β ℓ init *
              productProbKernel m n (β ℓ) last (init (Fin.last ℓ))
          else 0) =
        normalizedShellKernel m n (β ℓ) r (hammingDist (init (Fin.last ℓ)) y) *
          markovPathWeight m n μ₀ β ℓ init := fun init ↦ by
    rw [← Finset.sum_filter, ← Finset.mul_sum, filter_hammingDist_eq_hammingSphere,
      sum_hammingSphere_productProbKernel hn (β ℓ) y (init (Fin.last ℓ)) r, mul_comm]
  simp_rw [hinner]
  rw [sum_f_comp_eq_sum_fiber (m := m)
    (fun init : Fin (ℓ + 1) → Fin m → Fin n ↦ hammingDist (init (Fin.last ℓ)) y)
    (fun init ↦ hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m))
    (fun t ↦ normalizedShellKernel m n (β ℓ) r t) (markovPathWeight m n μ₀ β ℓ)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [radialMarginalProb_eq_prefix hn y μ₀ β (Nat.le_of_lt hℓ) t]

end DepthPRadialMarkov

/-! ### 2. Drift, Variance, Stationarity, and Constructive Angle
(`subsec:probabilistic-normalized-shell-kernel`) -/

section DriftVarianceStationarity

/-- One-step expected radius $\mathbb{E}[R_{\ell + 1} \mid R_\ell = t]$. -/
noncomputable def radialStepExpectation (m n t : ℕ) (β : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (r : ℝ) * normalizedShellKernel m n β r t
lemma radialStepExpectation_def (m n t : ℕ) (β : ℝ) :
    radialStepExpectation m n t β =
      ∑ r ∈ Finset.range (m + 1), (r : ℝ) * normalizedShellKernel m n β r t := by rfl
/-- One-step radial variance $\mathrm{Var}(R_{\ell + 1} \mid R_\ell = t)$. -/
noncomputable def radialStepVariance (m n t : ℕ) (β : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    ((r : ℝ) - radialStepExpectation m n t β) ^ 2 * normalizedShellKernel m n β r t
lemma radialStepVariance_def (m n t : ℕ) (β : ℝ) :
    radialStepVariance m n t β =
      ∑ r ∈ Finset.range (m + 1),
        ((r : ℝ) - radialStepExpectation m n t β) ^ 2 * normalizedShellKernel m n β r t := by rfl

private lemma sum_bernoulliProd_single {m : ℕ} (p : Fin m → ℝ) (b : Fin m) (g : Bool → ℝ) :
    ∑ u : Fin m → Bool, g (u b) * ∏ c : Fin m, (if u c then p c else 1 - p c) =
      g true * p b + g false * (1 - p b) := by
  have hrw : ∀ u : Fin m → Bool, g (u b) * ∏ c : Fin m, (if u c then p c else 1 - p c) =
      ∏ c : Fin m, (if c = b then g (u c) else 1) * (if u c then p c else 1 - p c) := fun u ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ b (fun c ↦ g (u c))]; simp
  simp_rw [hrw]
  rw [← Fintype.prod_sum (fun c x ↦ (if c = b then g x else 1) * (if x then p c else 1 - p c)),
    Finset.prod_eq_single b]
  · simp
  · intro c _ hcb; simp [hcb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma sum_bernoulliProd_pair {m : ℕ} (p : Fin m → ℝ) {b c : Fin m} (hbc : b ≠ c)
    (g₁ g₂ : Bool → ℝ) :
    ∑ u : Fin m → Bool, g₁ (u b) * g₂ (u c) * ∏ d : Fin m, (if u d then p d else 1 - p d) =
      (g₁ true * p b + g₁ false * (1 - p b)) * (g₂ true * p c + g₂ false * (1 - p c)) := by
  have hrw : ∀ u : Fin m → Bool,
      g₁ (u b) * g₂ (u c) * ∏ d : Fin m, (if u d then p d else 1 - p d) =
        ∏ d : Fin m, (if d = b then g₁ (u d) else if d = c then g₂ (u d) else 1) *
          (if u d then p d else 1 - p d) := fun u ↦ by
    rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]; simp only [↓reduceIte]; congr 1
    rw [Finset.prod_eq_single c]
    · simp [hbc.symm]
    · intro d hd hdc; simp [Finset.ne_of_mem_erase hd, hdc]
    · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ c⟩) hc
  simp_rw [hrw]
  rw [← Fintype.prod_sum (fun d x ↦
      (if d = b then g₁ x else if d = c then g₂ x else 1) * (if x then p d else 1 - p d)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Finset.prod_eq_single c]
  · simp [hbc.symm]
  · intro d hd hdc; simp [Finset.ne_of_mem_erase hd, hdc]
  · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ c⟩) hc

private lemma sum_poissonBinomialVec_eval {m : ℕ} (p : Fin m → ℝ) (f : ℕ → ℝ) :
    ∑ r : Fin (m + 1), f r.1 * poissonBinomialVec p r =
      ∑ u : Fin m → Bool,
        f (Finset.univ.filter fun b : Fin m ↦ u b = true).card *
          ∏ b : Fin m, (if u b then p b else 1 - p b) := by
  simp_rw [poissonBinomialVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let r₀ : Fin (m + 1) :=
    ⟨(Finset.univ.filter fun b : Fin m ↦ u b = true).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩
  rw [Finset.sum_eq_single r₀]
  · simp [r₀]
  · intro r _ hrr₀
    simp [show (Finset.univ.filter fun b : Fin m ↦ u b = true).card ≠ r.1 from
      fun h ↦ hrr₀ (Fin.ext h.symm)]
  · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀

private lemma sum_poissonBinomialVec_mean {m : ℕ} (p : Fin m → ℝ) :
    ∑ r : Fin (m + 1), (r.1 : ℝ) * poissonBinomialVec p r = ∑ b : Fin m, p b := by
  rw [sum_poissonBinomialVec_eval p (fun r ↦ (r : ℝ))]
  have hcard : ∀ u : Fin m → Bool,
      ((Finset.univ.filter fun b : Fin m ↦ u b = true).card : ℝ) =
        ∑ b : Fin m, (if u b then (1 : ℝ) else 0) := fun u ↦ by simp [Finset.sum_boole]
  simp_rw [hcard, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simpa using sum_bernoulliProd_single p b (fun x ↦ if x then (1 : ℝ) else 0)

private lemma sum_poissonBinomialVec_var {m : ℕ} (p : Fin m → ℝ) :
    ∑ r : Fin (m + 1), ((r.1 : ℝ) - ∑ b : Fin m, p b) ^ 2 * poissonBinomialVec p r =
      ∑ b : Fin m, p b * (1 - p b) := by
  rw [sum_poissonBinomialVec_eval p (fun r ↦ ((r : ℝ) - ∑ b : Fin m, p b) ^ 2)]
  have hcent : ∀ u : Fin m → Bool,
      (((Finset.univ.filter fun b : Fin m ↦ u b = true).card : ℝ) - ∑ b : Fin m, p b) ^ 2 =
        ∑ b : Fin m, ∑ c : Fin m,
          ((if u b then (1 : ℝ) else 0) - p b) *
            ((if u c then (1 : ℝ) else 0) - p c) := fun u ↦ by
    have hsub : ((Finset.univ.filter fun b : Fin m ↦ u b = true).card : ℝ) - ∑ b : Fin m, p b =
        ∑ b : Fin m, ((if u b then (1 : ℝ) else 0) - p b) := by
      rw [Finset.sum_sub_distrib]; simp [Finset.sum_boole]
    rw [hsub, sq, Finset.sum_mul_sum]
  simp_rw [hcent, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single b]
  · have h := sum_bernoulliProd_single p b (fun x ↦ ((if x then (1 : ℝ) else 0) - p b) ^ 2)
    simp_rw [show ∀ u : Fin m → Bool,
        ((if u b then (1 : ℝ) else 0) - p b) * ((if u b then (1 : ℝ) else 0) - p b) =
          ((if u b then (1 : ℝ) else 0) - p b) ^ 2 from fun _ ↦ (sq _).symm]
    rw [h]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  · intro c _ hcb
    rw [sum_bernoulliProd_pair p hcb.symm (fun x ↦ (if x then (1 : ℝ) else 0) - p b)
      (fun x ↦ (if x then (1 : ℝ) else 0) - p c)]
    simp only [↓reduceIte, Bool.false_eq_true]; ring
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma sum_twoSpeciesParam_fn {m n t : ℕ} (ht : t ≤ m) (β : ℝ) (f : ℝ → ℝ) :
    ∑ v : Fin m, f (twoSpeciesParam m n t β v) =
      ((m : ℝ) - (t : ℝ)) * f (pPlus n β) + (t : ℝ) * f (1 - pMinus n β) := by
  simp_rw [twoSpeciesParam_def, apply_ite f]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hlt : (Finset.univ.filter fun v : Fin m ↦ v.1 < m - t).card = m - t := by
    have hcard : (Finset.univ.filter fun v : Fin m ↦ v.1 < m - t).card =
        (Finset.range (m - t)).card := Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        by simp [Finset.mem_range.mp hk], rfl⟩)
    rw [hcard, Finset.card_range]
  have hge : (Finset.univ.filter fun v : Fin m ↦ ¬ v.1 < m - t).card = t := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun v : Fin m ↦ v.1 < m - t)
    rw [Finset.card_univ, Fintype.card_fin, hlt] at htot; omega
  rw [hlt, hge, Nat.cast_sub ht]

/-- One-step radial drift law: for $n \ge 2$ and $t \le m$,
$\mathbb{E}[R_{\ell + 1} \mid R_\ell = t] = m p_+(\beta) + (1 - p_+(\beta) - p_-(\beta)) t$
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialStepExpectation_eq {m n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    radialStepExpectation m n t β =
      (m : ℝ) * pPlus n β + (1 - pPlus n β - pMinus n β) * (t : ℝ) := by
  rw [radialStepExpectation_def,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ (r : ℝ) * normalizedShellKernel m n β r t)]
  simp_rw [normalizedShellKernel_eq_poissonBinomialVec hn ht β]
  rw [sum_poissonBinomialVec_mean, sum_twoSpeciesParam_fn ht β (fun x ↦ x)]; ring

/-- One-step radial variance law: for $n \ge 2$ and $t \le m$,
$\mathrm{Var}(R_{\ell + 1} \mid R_\ell = t) =
(m - t) p_+(\beta)(1 - p_+(\beta)) + t p_-(\beta)(1 - p_-(\beta))$
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialStepVariance_eq {m n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    radialStepVariance m n t β =
      ((m : ℝ) - (t : ℝ)) * pPlus n β * (1 - pPlus n β) +
        (t : ℝ) * pMinus n β * (1 - pMinus n β) := by
  have hmean : radialStepExpectation m n t β = ∑ b : Fin m, twoSpeciesParam m n t β b := by
    rw [radialStepExpectation_eq hn ht β, sum_twoSpeciesParam_fn ht β (fun x ↦ x)]; ring
  rw [radialStepVariance_def,
    ← Fin.sum_univ_eq_sum_range
      (fun r ↦ ((r : ℝ) - radialStepExpectation m n t β) ^ 2 * normalizedShellKernel m n β r t)]
  simp_rw [normalizedShellKernel_eq_poissonBinomialVec hn ht β, hmean]
  rw [sum_poissonBinomialVec_var, sum_twoSpeciesParam_fn ht β (fun x ↦ x * (1 - x))]; ring

/-- Bochner-integral bridge identifying `radialStepExpectation m n t β` with the expectation of
`TauCeti.Probability.poissonBinomialMeasure` at `twoSpeciesParam m n t β`. -/
theorem integral_poissonBinomialMeasure_eq_radialStepExpectation {m n t : ℕ} (hn : 2 ≤ n)
    (ht : t ≤ m) (β : ℝ) :
    (∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.poissonBinomialMeasure
        (fun v ↦ ⟨twoSpeciesParam m n t β v, twoSpeciesParam_mem_Icc hn β v⟩)) =
      radialStepExpectation m n t β := by
  let p : Fin m → unitInterval :=
    fun v ↦ ⟨twoSpeciesParam m n t β v, twoSpeciesParam_mem_Icc hn β v⟩
  rw [TauCeti.Probability.integral_poissonBinomialMeasure (fun k : ℕ ↦ (k : ℝ)) p]
  simp_rw [smul_eq_mul, mul_comm _ (_ : ℝ)]
  rw [sum_f_comp_eq_sum_fiber (m := m) Finset.card
    (fun s : Finset (Fin m) ↦ (Finset.card_le_univ s).trans_eq (Fintype.card_fin m))
    (fun r ↦ (r : ℝ)) (fun s ↦ (TauCeti.Probability.poissonBinomialWeight p s : ℝ))]
  have hpow : ∀ r : ℕ, (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card = r) =
      (Finset.univ : Finset (Fin m)).powersetCard r := fun r ↦ by
    ext s; simp [Finset.mem_powersetCard]
  simp_rw [hpow, ← TauCeti.Probability.poissonBinomialMeasure_real_singleton p]
  rw [← Fin.sum_univ_eq_sum_range
    (fun r ↦ (r : ℝ) * (TauCeti.Probability.poissonBinomialMeasure p).real {r}),
    radialStepExpectation_def,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ (r : ℝ) * normalizedShellKernel m n β r t)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec p r,
    ← normalizedShellKernel_eq_poissonBinomialVec hn ht β r]

/-- Stationary one-coordinate mismatch probability and radial drift fixed point for $n \ge 2$ and
$|a_1(\beta)| > 0$: $p_+ / (p_+ + p_-) = (n - 1) / n$ and
$m p_+ / (p_+ + p_-) = m (n - 1) / n$ (`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radial_drift_fixed_point {m n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hpos : 0 < ‖completeXYOffDiagAmp n β‖) :
    pPlus n β / (pPlus n β + pMinus n β) = ((n : ℝ) - 1) / (n : ℝ) ∧
      (m : ℝ) * pPlus n β / (pPlus n β + pMinus n β) =
        (m : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by
  have hq : oneLayerTransferWeight n β ≠ 0 := ne_of_gt (oneLayerTransferWeight_pos hn β)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ha1 : ‖completeXYOffDiagAmp n β‖ ≠ 0 := ne_of_gt hpos
  have hsum : pPlus n β + pMinus n β =
      (n : ℝ) * ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β := by
    rw [pPlus_def, pMinus_def]; field_simp [hq]; ring
  have hpi : pPlus n β / (pPlus n β + pMinus n β) = ((n : ℝ) - 1) / (n : ℝ) := by
    rw [hsum, pPlus_def]; field_simp [hq, hn0, ha1]
  exact ⟨hpi, by rw [mul_div_assoc, hpi]⟩

/-- Stationary Hamming-shell law
$\rho_\infty(r) = \binom{m}{r} \bigl(\frac{n - 1}{n}\bigr)^r \bigl(\frac{1}{n}\bigr)^{m - r}$. -/
noncomputable def stationaryRadialLaw (m n r : ℕ) : ℝ :=
  (Nat.choose m r : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ r * (1 / (n : ℝ)) ^ (m - r)
lemma stationaryRadialLaw_def (m n r : ℕ) :
    stationaryRadialLaw m n r =
      (Nat.choose m r : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ r * (1 / (n : ℝ)) ^ (m - r) := by rfl
/-- For $n \ge 1$ and $r \le m$, $\rho_\infty(r) = \rho_r^{(0)} = |S_r(y)| / n^m$. -/
theorem stationaryRadialLaw_eq_uniformInitialShellLaw {m n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ m) :
    stationaryRadialLaw m n r = uniformInitialShellLaw m n r := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [stationaryRadialLaw_def, uniformInitialShellLaw_def, initialShellCount_def, div_pow,
    one_div, inv_pow]
  have hpow : (n : ℝ) ^ r * (n : ℝ) ^ (m - r) = (n : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  field_simp [hn0]; rw [← hpow]; ring

/-- $\rho_\infty$ is a probability distribution on $\mathrm{Fin}(m + 1)$ for $n \ge 1$. -/
theorem isProbDist_stationaryRadialLaw {m n : ℕ} (hn : 1 ≤ n) :
    IsProbDist (fun r : Fin (m + 1) ↦ stationaryRadialLaw m n r.1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [isProbDist_iff]
  refine ⟨fun r ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (by linarith) (le_of_lt hn0)) _))
      (pow_nonneg (div_nonneg zero_le_one (le_of_lt hn0)) _), ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ stationaryRadialLaw m n r)]
  have hcongr : ∑ r ∈ Finset.range (m + 1), stationaryRadialLaw m n r =
      ∑ r ∈ Finset.range (m + 1), initialShellCount m n r / (n : ℝ) ^ m :=
    Finset.sum_congr rfl fun r hr ↦
      (stationaryRadialLaw_eq_uniformInitialShellLaw hn
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans (uniformInitialShellLaw_def m n r)
  rw [hcongr, ← Finset.sum_div]
  have hsum : (∑ r ∈ Finset.range (m + 1), initialShellCount m n r) = (n : ℝ) ^ m := by
    have hnat := congrArg (fun k : ℕ ↦ (k : ℝ)) (TauCeti.sum_hammingSphereVolume_eq_pow hn m)
    push_cast [TauCeti.hammingSphereVolume_def, Nat.cast_sub hn] at hnat
    simpa [initialShellCount_def] using hnat
  rw [hsum, div_self (pow_ne_zero m (ne_of_gt hn0))]

/-- Detailed balance: $\rho_\infty$ is reversible for `normalizedShellMatrix m n β`
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem isReversibleMeasure_stationaryRadialLaw {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    IsReversibleMeasure (normalizedShellMatrix m n β)
      (fun r : Fin (m + 1) ↦ stationaryRadialLaw m n r.1) := by
  rw [isReversibleMeasure_iff]; intro t r
  have ht : t.1 ≤ m := Nat.lt_succ_iff.mp t.2
  have hr : r.1 ≤ m := Nat.lt_succ_iff.mp r.2
  rw [stationaryRadialLaw_eq_uniformInitialShellLaw (by omega) ht,
    stationaryRadialLaw_eq_uniformInitialShellLaw (by omega) hr, uniformInitialShellLaw_def,
    uniformInitialShellLaw_def, initialShellCount_def, initialShellCount_def,
    normalizedShellMatrix_apply, normalizedShellMatrix_apply, normalizedShellKernel_def,
    normalizedShellKernel_def, div_mul_div_comm, div_mul_div_comm,
    card_hammingSphere_mul_shellTransfer hr ht β]
/-- Stationarity: $\rho_\infty$ is a stationary measure for `normalizedShellMatrix m n β`
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem isStationaryMeasure_stationaryRadialLaw {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    IsStationaryMeasure (normalizedShellMatrix m n β)
      (fun r : Fin (m + 1) ↦ stationaryRadialLaw m n r.1) :=
  (isReversibleMeasure_stationaryRadialLaw hn β).isStationaryMeasure
    (isStochasticMatrix_normalizedShellMatrix hn β)

/-- One-step invariance of `stationaryRadialLaw` under `normalizedShellKernel`
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem sum_normalizedShellKernel_mul_stationaryRadialLaw {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {r : ℕ} (hr : r ≤ m) :
    ∑ t ∈ Finset.range (m + 1), normalizedShellKernel m n β r t * stationaryRadialLaw m n t =
      stationaryRadialLaw m n r := by
  have hq : oneLayerTransferWeight n β ^ m ≠ 0 :=
    pow_ne_zero m (ne_of_gt (oneLayerTransferWeight_pos hn β))
  have hcongr :
      ∑ t ∈ Finset.range (m + 1), normalizedShellKernel m n β r t * stationaryRadialLaw m n t =
        (∑ t ∈ Finset.range (m + 1),
            shellTransfer m n r t β * (Nat.choose m t * (n - 1) ^ t : ℝ)) /
          ((n : ℝ) ^ m * oneLayerTransferWeight n β ^ m) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [stationaryRadialLaw_eq_uniformInitialShellLaw (by omega)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)),
      normalizedShellKernel_def, uniformInitialShellLaw_def, initialShellCount_def,
      div_mul_div_comm, mul_comm (oneLayerTransferWeight n β ^ m)]
  rw [hcongr, sum_shellTransfer_mul_card_hammingSphere hr β, ← div_mul_div_comm, div_self hq,
    mul_one, ← initialShellCount_def m n r, ← uniformInitialShellLaw_def m n r]
  exact (stationaryRadialLaw_eq_uniformInitialShellLaw (by omega) hr).symm

/-- At depth zero, the uniform shell law already attains `stationaryRadialLaw` for $n \ge 1$ and
$r \le m$ (`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialShellLaw_uniformInitialShellLaw_zero {m n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) {r : ℕ}
    (hr : r ≤ m) :
    radialShellLaw m n β (uniformInitialShellLaw m n) 0 r = stationaryRadialLaw m n r := by
  simp only [radialShellLaw_zero, hr, ↓reduceIte]
  exact (stationaryRadialLaw_eq_uniformInitialShellLaw hn hr).symm

/-- Under the uniform initialization `uniformInitialShellLaw m n`, the stationary law
`stationaryRadialLaw m n` is already attained at depth zero and remains unchanged at every
depth $\ell \ge 0$ under `radialShellLaw` (`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialShellLaw_uniformInitialShellLaw_eq {m n : ℕ} (hn : 2 ≤ n) (β : ℕ → ℝ) (ℓ : ℕ)
    {r : ℕ} (hr : r ≤ m) :
    radialShellLaw m n β (uniformInitialShellLaw m n) ℓ r = stationaryRadialLaw m n r := by
  suffices h : ∀ r' ≤ m,
      radialShellLaw m n β (uniformInitialShellLaw m n) ℓ r' = stationaryRadialLaw m n r' from
    h r hr
  induction ℓ with
  | zero =>
    intro r' hr'
    exact radialShellLaw_uniformInitialShellLaw_zero (by omega) β hr'
  | succ ℓ ih =>
    intro r' hr'
    rw [radialShellLaw_succ m n β (uniformInitialShellLaw m n) ℓ r' hr']
    have hcongr :
        ∑ t ∈ Finset.range (m + 1),
            normalizedShellKernel m n (β ℓ) r' t *
              radialShellLaw m n β (uniformInitialShellLaw m n) ℓ t =
          ∑ t ∈ Finset.range (m + 1),
            normalizedShellKernel m n (β ℓ) r' t * stationaryRadialLaw m n t :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [ih t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
    rw [hcongr, sum_normalizedShellKernel_mul_stationaryRadialLaw hn (β ℓ) hr']

/-- The uniform configuration distribution $x \mapsto 1 / n^m$ on $[n]^m$ is a probability
distribution for $n \ge 1$. -/
theorem isProbDist_uniformConfigDist {m n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.IsProbDist (fun _ : Fin m → Fin n ↦ 1 / (n : ℝ) ^ m) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg n) m), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_one_div, div_self (pow_ne_zero m hn0)]

private def finOneEquiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun p := p 0
  invFun x _ := x
  left_inv p := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl

private lemma radialMarginalProb_zero {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (μ₀ : (Fin m → Fin n) → ℝ) (β : ℕ → ℝ) (p r : ℕ) :
    radialMarginalProb m n y μ₀ β p 0 r = ∑ z ∈ TauCeti.hammingSphere y r, μ₀ z := by
  rw [radialMarginalProb_eq_prefix hn y μ₀ β (Nat.zero_le p) r, Finset.sum_filter,
    ← Equiv.sum_comp (finOneEquiv (Fin m → Fin n)).symm,
    ← filter_hammingDist_eq_hammingSphere, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [finOneEquiv, Equiv.coe_fn_symm_mk, markovPathWeight_zero]

/-- At depth zero, the uniform initial configuration distribution $x \mapsto 1 / n^m$ attains
`stationaryRadialLaw m n r` for $n \ge 2$ and $r \le m$
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialMarginalProb_uniform_zero {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (β : ℕ → ℝ) (p : ℕ) {r : ℕ} (hr : r ≤ m) :
    radialMarginalProb m n y (fun _ ↦ 1 / (n : ℝ) ^ m) β p 0 r = stationaryRadialLaw m n r := by
  rw [radialMarginalProb_zero hn y (fun _ ↦ 1 / (n : ℝ) ^ m) β p r, Finset.sum_const,
    nsmul_eq_mul, ← initialShellCount_eq_card_hammingSphere (by omega) y r, mul_one_div,
    ← uniformInitialShellLaw_def m n r]
  exact (stationaryRadialLaw_eq_uniformInitialShellLaw (by omega) hr).symm

/-- For the uniform initial configuration distribution $x \mapsto 1 / n^m$, the marginal radial
law `radialMarginalProb` already attains `stationaryRadialLaw m n` at depth zero and remains
unchanged for all $0 \le \ell \le p$ (`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialMarginalProb_uniform_eq_stationary {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (β : ℕ → ℝ) {p ℓ : ℕ} (hℓ : ℓ ≤ p) {r : ℕ} (hr : r ≤ m) :
    radialMarginalProb m n y (fun _ ↦ 1 / (n : ℝ) ^ m) β p ℓ r = stationaryRadialLaw m n r := by
  suffices h : ∀ ℓ' ≤ p, ∀ r' ≤ m,
      radialMarginalProb m n y (fun _ ↦ 1 / (n : ℝ) ^ m) β p ℓ' r' =
        stationaryRadialLaw m n r' from
    h ℓ hℓ r hr
  intro ℓ'
  induction ℓ' with
  | zero =>
    intro _ r' hr'
    exact radialMarginalProb_uniform_zero hn y β p hr'
  | succ ℓ' ih =>
    intro hsucc r' hr'
    have hlt : ℓ' < p := by omega
    rw [depth_p_radial_markov_recursion hn y (fun _ ↦ 1 / (n : ℝ) ^ m) β hlt r']
    have hcongr :
        ∑ t ∈ Finset.range (m + 1),
            normalizedShellKernel m n (β ℓ') r' t *
              radialMarginalProb m n y (fun _ ↦ 1 / (n : ℝ) ^ m) β p ℓ' t =
          ∑ t ∈ Finset.range (m + 1),
            normalizedShellKernel m n (β ℓ') r' t * stationaryRadialLaw m n t :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [ih (by omega) t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
    rw [hcongr, sum_normalizedShellKernel_mul_stationaryRadialLaw hn (β ℓ') hr']

/-- Constructive-angle outward rate $p_+(\beta_\star) = 2(n - 1) / (3n - 4)$ for $n \ge 2$
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem pPlus_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    pPlus n (constructiveXYAngle n) = 2 * ((n : ℝ) - 1) / (3 * (n : ℝ) - 4) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 3 * (n : ℝ) - 4 ≠ 0 := by linarith
  rw [pPlus_def, norm_completeXYOffDiagAmp_constructiveXYAngle hn,
    oneLayerTransferWeight_constructiveXYAngle hn]
  field_simp [hn0, hden]
/-- Constructive-angle inward rate $p_-(\beta_\star) = 2 / (3n - 4)$ for $n \ge 2$
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem pMinus_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    pMinus n (constructiveXYAngle n) = 2 / (3 * (n : ℝ) - 4) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 3 * (n : ℝ) - 4 ≠ 0 := by linarith
  rw [pMinus_def, norm_completeXYOffDiagAmp_constructiveXYAngle hn,
    oneLayerTransferWeight_constructiveXYAngle hn]
  field_simp [hn0, hden]
/-- Constructive-angle drift from $t = 0$:
$\mathbb{E}[R_{\ell + 1} \mid R_\ell = 0] = m \cdot \frac{2(n - 1)}{3n - 4}$ at $\beta_\star$
(`subsec:probabilistic-normalized-shell-kernel`). -/
theorem radialStepExpectation_zero_constructiveXYAngle (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    radialStepExpectation m n 0 (constructiveXYAngle n) =
      (m : ℝ) * (2 * ((n : ℝ) - 1) / (3 * (n : ℝ) - 4)) := by
  rw [radialStepExpectation_eq hn (Nat.zero_le m), pPlus_constructiveXYAngle hn]; simp

/-- Intended-domain witness ($m = 2$, $n = 4$, $\beta = \beta_\star = 3\pi / 4$):
explicit rates, one-step drift and variance from $t = 0$, stochasticity, reversibility, and
stationarity of $\rho_\infty$. -/
theorem witness_radialMarkov_four_two :
    pPlus 4 (constructiveXYAngle 4) = 3 / 4 ∧
      pMinus 4 (constructiveXYAngle 4) = 1 / 4 ∧
      radialStepExpectation 2 4 0 (constructiveXYAngle 4) = 3 / 2 ∧
      radialStepVariance 2 4 0 (constructiveXYAngle 4) = 3 / 8 ∧
      IsStochasticMatrix (normalizedShellMatrix 2 4 (constructiveXYAngle 4)) ∧
      IsReversibleMeasure (normalizedShellMatrix 2 4 (constructiveXYAngle 4))
        (fun r : Fin 3 ↦ stationaryRadialLaw 2 4 r.1) ∧
      IsStationaryMeasure (normalizedShellMatrix 2 4 (constructiveXYAngle 4))
        (fun r : Fin 3 ↦ stationaryRadialLaw 2 4 r.1) := by
  have h4 : (2 : ℕ) ≤ 4 := by decide
  have hp : pPlus 4 (constructiveXYAngle 4) = 3 / 4 := by
    rw [pPlus_constructiveXYAngle h4]; norm_num
  have hm : pMinus 4 (constructiveXYAngle 4) = 1 / 4 := by
    rw [pMinus_constructiveXYAngle h4]; norm_num
  have hexp : radialStepExpectation 2 4 0 (constructiveXYAngle 4) = 3 / 2 := by
    rw [radialStepExpectation_zero_constructiveXYAngle 2 h4]; norm_num
  have hvar : radialStepVariance 2 4 0 (constructiveXYAngle 4) = 3 / 8 := by
    rw [radialStepVariance_eq h4 (Nat.zero_le 2), hp, hm]; norm_num
  exact ⟨hp, hm, hexp, hvar,
    isStochasticMatrix_normalizedShellMatrix h4 (constructiveXYAngle 4),
    isReversibleMeasure_stationaryRadialLaw h4 (constructiveXYAngle 4),
    isStationaryMeasure_stationaryRadialLaw h4 (constructiveXYAngle 4)⟩

end DriftVarianceStationarity

end Papers.arxiv_2607_13630

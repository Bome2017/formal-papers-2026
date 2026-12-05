module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PoissonBinomial
public import Papers.arxiv_2603_00898.Concentration
public import Papers.arxiv_2603_00898.WorkDepth
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semisort Sampling, Allocation Function, and Space Bounds (Section 3.2.1–3.2.2)

This module formalizes the Bernoulli sampling model, the GSSB allocation function, and the
sampling and allocation guarantees of Section 3.2 of Hutton and Melrod, *High Probability Work
Efficient Parallel Algorithms* (`arXiv:2603.00898`, `main.tex:538-706`):

* Exact i.i.d. Bernoulli sampling PMF `samplePMF n p_s` and exact `ProbabilityTheory.binomial`
  marginal distributions on arbitrary index subsets via `Cslib.Probability.PMF.poissonBinomial`.
* Allocation function `allocFun` (`eq:f-def`, `main.tex:550`) with monotonicity, lower bound, and
  sub-additive upper bound (`eq:f-upper`, `main.tex:693`).
* **Lemma 3.1 (`lem:chernoff-inversion`, `main.tex:648-665`)**: `Pr[f(Ŵ) < W] ≤ n^(-c)`.
* **Lemma 3.2 (`lem:no-under`, `main.tex:667-679`)**: `Pr[E_under] ≤ (n + B) * n^(-c)`.
* **Lemma 3.3 (`lem:total-space`, `main.tex:681-705`)**: deterministic Cauchy–Schwarz upper bound
  and `Θ(n)` high-probability total allocated space bound `T`.

## Main definitions

* `Papers.arxiv_2603_00898.allocFun`: GSSB allocation function `f(s)` (`eq:f-def`).
* `Papers.arxiv_2603_00898.samplePMF`: i.i.d. `Bernoulli(p_s)` sampling PMF on `Fin n`.
* `Papers.arxiv_2603_00898.sampleCount`: number of sampled positions in a subset `T ⊆ Fin n`.
* `Papers.arxiv_2603_00898.underAllocEvent`: under-allocation event `E_under`.
* `Papers.arxiv_2603_00898.totalAllocatedSpace`: total allocated destination space `T`
  (`eq:total-space`).

## Main results

* `Papers.arxiv_2603_00898.sampleCount_toMeasure_eq_binomial`: exact binomial law of subset
  sample counts.
* `Papers.arxiv_2603_00898.chernoff_inversion` (`lem:chernoff-inversion`).
* `Papers.arxiv_2603_00898.no_under_alloc` (`lem:no-under`).
* `Papers.arxiv_2603_00898.totalSpace_bounds_whp` (`lem:total-space`).
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval

/-! ### Exact Bernoulli Sampling & Binomial Marginals -/

/-- Independent `Bernoulli(p_s)` sampling distribution over `n` array positions
(`main.tex:585-586`). -/
noncomputable def samplePMF (n : ℕ) (p_s : I) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n => Cslib.Probability.PMF.coin p_s)

/-- Number of sampled positions in a subset `T ⊆ Fin n` under sample indicator vector `ω`. -/
@[expose]
def sampleCount {n : ℕ} (T : Finset (Fin n)) (ω : Fin n → Bool) : ℕ :=
  (T.filter fun i => ω i = true).card

/-- `sampleCount T ω` is bounded by `T.card`. -/
theorem sampleCount_le_card {n : ℕ} (T : Finset (Fin n)) (ω : Fin n → Bool) :
    sampleCount T ω ≤ T.card :=
  Finset.card_filter_le _ _

private theorem poissonBinomial_replicate_eq_map_pi (m : ℕ) (p : I) :
    Cslib.Probability.PMF.poissonBinomial (List.replicate m p) =
      (Cslib.Probability.PMF.pi (fun _ : Fin m => Cslib.Probability.PMF.coin p)).map
        (fun f => ∑ i : Fin m, if f i then 1 else 0) := by
  induction m with
  | zero =>
    ext k
    simp [Cslib.Probability.PMF.poissonBinomial_nil, PMF.map_apply,
      Cslib.Probability.PMF.pi_apply]
  | succ m ih =>
    rw [List.replicate_succ, Cslib.Probability.PMF.poissonBinomial_cons, ih,
      Cslib.Probability.PMF.pi_fin_succ]
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1
    funext b
    congr 1
    funext f
    simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    cases b <;> simp [Nat.add_comm]

private theorem samplePMF_map_restrict {n : ℕ} (p_s : I) (T : Finset (Fin n)) :
    (samplePMF n p_s).map (fun ω (i : Fin T.card) => ω (T.equivFin.symm i).1) =
      Cslib.Probability.PMF.pi (fun _ : Fin T.card => Cslib.Probability.PMF.coin p_s) := by
  classical
  ext g
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply]
  let eOut : {j : Fin n // j ∉ T} ≃ Fin (Finset.univ \ T).card :=
    (Equiv.subtypeEquivRight fun j => by simp).trans (Finset.univ \ T).equivFin
  let eDom : (Fin n → Bool) ≃ (Fin T.card → Bool) × (Fin (Finset.univ \ T).card → Bool) :=
    { toFun := fun ω =>
        (fun i => ω (T.equivFin.symm i).1, fun j => ω (eOut.symm j).1)
      invFun := fun p j =>
        if h : j ∈ T then p.1 (T.equivFin ⟨j, h⟩) else p.2 (eOut ⟨j, h⟩)
      left_inv := fun ω => by
        funext j
        by_cases h : j ∈ T <;> simp [h]
      right_inv := fun p => by
        ext i
        · simp [(T.equivFin.symm i).2]
        · simp [(eOut.symm i).2] }
  have hprod : ∀ ω : Fin n → Bool,
      samplePMF n p_s ω =
        (∏ i : Fin T.card, Cslib.Probability.PMF.coin p_s ((eDom ω).1 i)) *
        (∏ j : Fin (Finset.univ \ T).card, Cslib.Probability.PMF.coin p_s ((eDom ω).2 j)) := by
    intro ω
    rw [samplePMF, Cslib.Probability.PMF.pi_apply]
    have hsplit : (∏ j : Fin n, Cslib.Probability.PMF.coin p_s (ω j)) =
        (∏ j ∈ T, Cslib.Probability.PMF.coin p_s (ω j)) *
        (∏ j ∈ Finset.univ \ T, Cslib.Probability.PMF.coin p_s (ω j)) := by
      have hdisj : Disjoint T (Finset.univ \ T) := disjoint_sdiff_self_right
      have hunion : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset
        (Finset.subset_univ T)
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit]
    congr 1
    · rw [← Finset.prod_attach T]
      exact Fintype.prod_equiv T.equivFin _ _ (fun x => by simp [eDom])
    · rw [← Finset.prod_attach (Finset.univ \ T)]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight (fun j => by simp) |>.symm.trans eOut)
        _ _ (fun x => ?_)
      simp [eDom, Equiv.symm_apply_apply]
  rw [← Equiv.tsum_eq eDom.symm]
  have htarget : (∑' p : (Fin T.card → Bool) × (Fin (Finset.univ \ T).card → Bool),
      if g = p.1 then
        (∏ i : Fin T.card, Cslib.Probability.PMF.coin p_s (p.1 i)) *
        (∏ j : Fin (Finset.univ \ T).card, Cslib.Probability.PMF.coin p_s (p.2 j))
      else 0) = ∏ i : Fin T.card, Cslib.Probability.PMF.coin p_s (g i) := by
    rw [tsum_prod', tsum_eq_single g (fun g' hg' => by simp [hg'.symm])]
    simp only [↓reduceIte, ENNReal.tsum_mul_left]
    have hones : ∑' h : Fin (Finset.univ \ T).card → Bool,
        ∏ j : Fin (Finset.univ \ T).card, Cslib.Probability.PMF.coin p_s (h j) = 1 := by
      have : (fun h : Fin (Finset.univ \ T).card → Bool =>
          ∏ j : Fin (Finset.univ \ T).card, Cslib.Probability.PMF.coin p_s (h j)) =
        fun h => Cslib.Probability.PMF.pi (fun _ : Fin (Finset.univ \ T).card =>
          Cslib.Probability.PMF.coin p_s) h := by
        funext h; rw [Cslib.Probability.PMF.pi_apply]
      rw [this, PMF.tsum_coe]
    rw [hones, mul_one]
  rw [← htarget]
  refine tsum_congr fun p => ?_
  have he1 : (fun i => eDom.symm p (T.equivFin.symm i).1) = p.1 := by
    funext i; simp [eDom, (T.equivFin.symm i).2]
  by_cases hg : g = p.1
  · rw [ite_eq_left (hg.trans he1.symm), hprod (eDom.symm p), Equiv.apply_symm_apply, ← hg]
    exact (ite_eq_left rfl).symm
  · rw [ite_eq_right (fun h => hg (h.trans he1))]
    exact (ite_eq_right hg).symm

/-- The pushforward PMF of `sampleCount T` under `samplePMF n p_s` equals
`poissonBinomial (List.replicate T.card p_s)`. -/
theorem sampleCount_map_eq_poissonBinomial {n : ℕ} (p_s : I) (T : Finset (Fin n)) :
    (samplePMF n p_s).map (sampleCount T) =
      Cslib.Probability.PMF.poissonBinomial (List.replicate T.card p_s) := by
  rw [poissonBinomial_replicate_eq_map_pi, ← samplePMF_map_restrict p_s T, PMF.map_comp]
  congr 1
  funext ω
  simp only [Function.comp_apply, sampleCount]
  have hsum : (T.filter fun i => ω i = true).card = ∑ i ∈ T, if ω i = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum, ← Finset.sum_attach T]
  exact Fintype.sum_equiv T.equivFin _ _ fun x => by simp

/-- Exact binomial law of subset sample counts under `samplePMF n p_s`
(`main.tex:644, 649, 675`). -/
theorem sampleCount_toMeasure_eq_binomial {n : ℕ} (p_s : I) (T : Finset (Fin n)) :
    ((samplePMF n p_s).map (sampleCount T)).toMeasure =
      ProbabilityTheory.binomial T.card p_s := by
  rw [sampleCount_map_eq_poissonBinomial, Cslib.Probability.PMF.toMeasure_poissonBinomial_replicate]

/-- Probability of any event depending only on `sampleCount T` equals the corresponding
`ProbabilityTheory.binomial T.card p_s` probability. -/
theorem samplePMF_toOuterMeasure_sampleCount_eq {n : ℕ} (p_s : I) (T : Finset (Fin n))
    (P : ℕ → Prop) :
    ((samplePMF n p_s).toOuterMeasure {ω | P (sampleCount T ω)}).toReal =
      (ProbabilityTheory.binomial T.card p_s).real {k | P k} := by
  have h1 : (samplePMF n p_s).toOuterMeasure {ω | P (sampleCount T ω)} =
      ((samplePMF n p_s).map (sampleCount T)).toOuterMeasure {k | P k} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [h1, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    sampleCount_toMeasure_eq_binomial]
  rfl

/-! ### Allocation Function `f` (`eq:f-def`, `eq:f-upper`, `main.tex:550, 693`) -/

/-- The GSSB allocation function (`eq:f-def`, `main.tex:550`):
`f(s) = (s + c log n + √(c² log² n + 2 s c log n)) / p_s`. -/
@[expose]
noncomputable def allocFun (n : ℕ) (p_s c s : ℝ) : ℝ :=
  (s + c * Real.log (n : ℝ) +
    Real.sqrt ((c * Real.log (n : ℝ)) ^ 2 + 2 * s * c * Real.log (n : ℝ))) / p_s

/-- `allocFun` is non-negative when `p_s > 0`, `c * log n ≥ 0`, and `s ≥ 0`. -/
theorem allocFun_nonneg {n : ℕ} {p_s c s : ℝ} (hp : 0 < p_s)
    (hclog : 0 ≤ c * Real.log (n : ℝ)) (hs : 0 ≤ s) :
    0 ≤ allocFun n p_s c s := by
  unfold allocFun
  positivity

/-- `allocFun` is non-decreasing in `s` (`main.tex:653`). -/
theorem allocFun_mono {n : ℕ} {p_s c s₁ s₂ : ℝ} (hp : 0 < p_s)
    (hclog : 0 ≤ c * Real.log (n : ℝ)) (hs : s₁ ≤ s₂) :
    allocFun n p_s c s₁ ≤ allocFun n p_s c s₂ := by
  unfold allocFun
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hsq : (c * Real.log (n : ℝ)) ^ 2 + 2 * s₁ * c * Real.log (n : ℝ) ≤
      (c * Real.log (n : ℝ)) ^ 2 + 2 * s₂ * c * Real.log (n : ℝ) := by
    have : 2 * s₁ * (c * Real.log (n : ℝ)) ≤ 2 * s₂ * (c * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hclog
    linarith
  linarith [Real.sqrt_le_sqrt hsq]

/-- Lower bound `s / p_s ≤ allocFun n p_s c s`. -/
theorem div_le_allocFun {n : ℕ} {p_s c s : ℝ} (hp : 0 < p_s)
    (hclog : 0 ≤ c * Real.log (n : ℝ)) :
    s / p_s ≤ allocFun n p_s c s := by
  unfold allocFun
  refine div_le_div_of_nonneg_right ?_ hp.le
  linarith [Real.sqrt_nonneg ((c * Real.log (n : ℝ)) ^ 2 + 2 * s * c * Real.log (n : ℝ))]

/-- Upper bound `p_s * f(s) ≤ s + 2 c log n + √(2 s c log n)` (`eq:f-upper`, `main.tex:693`). -/
theorem mul_allocFun_le {n : ℕ} {p_s c s : ℝ} (hp : 0 < p_s)
    (hclog : 0 ≤ c * Real.log (n : ℝ)) (hs : 0 ≤ s) :
    p_s * allocFun n p_s c s ≤
      s + 2 * c * Real.log (n : ℝ) + Real.sqrt (2 * s * c * Real.log (n : ℝ)) := by
  unfold allocFun
  rw [mul_div_cancel₀ _ hp.ne']
  have hsqrt : Real.sqrt ((c * Real.log (n : ℝ)) ^ 2 + 2 * s * c * Real.log (n : ℝ)) ≤
      c * Real.log (n : ℝ) + Real.sqrt (2 * s * c * Real.log (n : ℝ)) := by
    have h2 : 0 ≤ 2 * s * c * Real.log (n : ℝ) := by
      have : 2 * s * c * Real.log (n : ℝ) = 2 * s * (c * Real.log (n : ℝ)) := by ring
      rw [this]; positivity
    have hsq : (c * Real.log (n : ℝ)) ^ 2 + 2 * s * c * Real.log (n : ℝ) ≤
        (c * Real.log (n : ℝ) + Real.sqrt (2 * s * c * Real.log (n : ℝ))) ^ 2 := by
      rw [add_sq, Real.sq_sqrt h2]
      have : 0 ≤ 2 * (c * Real.log (n : ℝ)) * Real.sqrt (2 * s * c * Real.log (n : ℝ)) :=
        mul_nonneg (mul_nonneg zero_le_two hclog) (Real.sqrt_nonneg _)
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (add_nonneg hclog (Real.sqrt_nonneg _)))
  linarith

/-! ### Lemma 3.1: Chernoff Inversion (`lem:chernoff-inversion`, `main.tex:648-665`) -/

/-- **Lemma 3.1 (`lem:chernoff-inversion`, `main.tex:648-665`)**:
For any true count `W : ℕ`, sampling probability `p_s > 0`, `n ≥ 1`, and `c ≥ 0`, if
`Ŵ ~ Bin(W, p_s)`, then `Pr[f(Ŵ) < W] ≤ n^(-c)`. -/
theorem chernoff_inversion {n W : ℕ} (hn : 1 ≤ n) {p_s : I} (hp : 0 < (p_s : ℝ))
    {c : ℝ} (hc : 0 ≤ c) :
    (ProbabilityTheory.binomial W p_s).real {k : ℕ | allocFun n p_s c (k : ℝ) < (W : ℝ)} ≤
      (n : ℝ) ^ (-c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hclog : 0 ≤ c * Real.log (n : ℝ) := mul_nonneg hc hlog_nn
  rcases Nat.eq_zero_or_pos W with rfl | hW_pos
  · have hempty : {k : ℕ | allocFun n p_s c (k : ℝ) < ((0 : ℕ) : ℝ)} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_empty_iff_false, iff_false, not_lt]
      exact allocFun_nonneg hp hclog (Nat.cast_nonneg k)
    rw [hempty, measureReal_empty]
    positivity
  set μ : ℝ := (W : ℝ) * (p_s : ℝ)
  have hμ_pos : 0 < μ := mul_pos (Nat.cast_pos.mpr hW_pos) hp
  set δ : ℝ := Real.sqrt (2 * c * Real.log (n : ℝ) / μ)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hsub : {k : ℕ | allocFun n p_s c (k : ℝ) < (W : ℝ)} ⊆
      {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, allocFun, div_lt_iff₀ hp] at hk
    set a : ℝ := c * Real.log (n : ℝ)
    have hmul_ka : 2 * (k : ℝ) * c * Real.log (n : ℝ) = 2 * (k : ℝ) * a := by
      dsimp only [a]; ring
    rw [hmul_ka] at hk
    have ht_gt : a + Real.sqrt (a ^ 2 + 2 * (k : ℝ) * a) < μ - (k : ℝ) := by
      have : (W : ℝ) * (p_s : ℝ) = μ := rfl
      linarith
    have hdiff_gt : Real.sqrt (a ^ 2 + 2 * (k : ℝ) * a) < (μ - (k : ℝ)) - a := by linarith
    have hrad_nn : 0 ≤ a ^ 2 + 2 * (k : ℝ) * a := by
      have : 2 * (k : ℝ) * a = 2 * (k : ℝ) * (c * Real.log (n : ℝ)) := rfl
      positivity
    have hsq_lt : a ^ 2 + 2 * (k : ℝ) * a < ((μ - (k : ℝ)) - a) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hdiff_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt hrad_nn] at h1
    have h2aμ : 2 * a * μ < (μ - (k : ℝ)) ^ 2 := by nlinarith
    have hμk_pos : 0 < μ - (k : ℝ) := by linarith [Real.sqrt_nonneg (a ^ 2 + 2 * (k : ℝ) * a)]
    have hsqrt_le : Real.sqrt (2 * a * μ) ≤ μ - (k : ℝ) := by
      calc Real.sqrt (2 * a * μ)
          ≤ Real.sqrt ((μ - (k : ℝ)) ^ 2) := Real.sqrt_le_sqrt h2aμ.le
        _ = μ - (k : ℝ) := Real.sqrt_sq hμk_pos.le
    have hδμ : δ * μ = Real.sqrt (2 * a * μ) := by
      have h2a_nn : 0 ≤ 2 * a / μ := div_nonneg (mul_nonneg zero_le_two hclog) hμ_pos.le
      calc δ * μ = Real.sqrt (2 * a / μ) * Real.sqrt (μ ^ 2) := by
            rw [Real.sqrt_sq hμ_pos.le]; dsimp only [δ, a]; rw [mul_assoc]
        _ = Real.sqrt (2 * a / μ * μ ^ 2) := (Real.sqrt_mul h2a_nn _).symm
        _ = Real.sqrt (2 * a * μ) := by
            congr 1; field_simp
    simp only [Set.mem_ofPred_eq]
    linarith
  have htail := binomial_lower_tail W p_s hδ_nn
  have hexp_eq : Real.exp (-(δ ^ 2 * μ / 2)) = (n : ℝ) ^ (-c) := by
    have hδsq : δ ^ 2 = 2 * c * Real.log (n : ℝ) / μ :=
      Real.sq_sqrt (div_nonneg (by linarith [hclog]) hμ_pos.le)
    rw [hδsq, Real.rpow_def_of_pos hn_pos]
    congr 1
    field_simp
  exact (measureReal_mono hsub).trans (htail.trans_eq hexp_eq)

/-! ### Lemma 3.2: No Under-Allocation & Sample Size Bounds (`lem:no-under`, `main.tex:644,
  667-679`) -/

/-- Set of array indices carrying key `x`. -/
@[expose]
def keyIndices {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (x : U) : Finset (Fin n) :=
  Finset.univ.filter fun i => A i = x

/-- Membership characterization for `keyIndices`. -/
theorem mem_keyIndices_iff {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (x : U)
    (i : Fin n) : i ∈ keyIndices A x ↔ A i = x := by
  simp [keyIndices]

/-- True multiplicity `N_x` of key `x` in `A` (`main.tex:667`). -/
@[expose]
def keyMult {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (x : U) : ℕ :=
  (keyIndices A x).card

/-- `keyMult` equals the cardinality of `keyIndices`. -/
theorem keyMult_eq_card {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (x : U) :
    keyMult A x = (keyIndices A x).card := rfl

/-- Set of array indices hashed to bucket `b : Fin B`. -/
@[expose]
def bucketIndices {n B : ℕ} {U : Type*} (A : Fin n → U) (bucket : U → Fin B) (b : Fin B) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => bucket (A i) = b

/-- True bucket size `N_b = |{i : bucket(A i) = b}|` (`main.tex:667`). -/
@[expose]
def bucketMult {n B : ℕ} {U : Type*} (A : Fin n → U) (bucket : U → Fin B) (b : Fin B) : ℕ :=
  (bucketIndices A bucket b).card

/-- Observed sample count `σ_x` of key `x` in sample `ω`. -/
@[expose]
def keySampleCount {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (x : U)
    (ω : Fin n → Bool) : ℕ :=
  sampleCount (keyIndices A x) ω

/-- `keySampleCount` equals `sampleCount` restricted to `keyIndices`. -/
theorem keySampleCount_eq_sampleCount {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (x : U)
    (ω : Fin n → Bool) : keySampleCount A x ω = sampleCount (keyIndices A x) ω := rfl

/-- Observed sample count `σ_b` of bucket `b` in sample `ω`. -/
@[expose]
def bucketSampleCount {n B : ℕ} {U : Type*} (A : Fin n → U) (bucket : U → Fin B) (b : Fin B)
    (ω : Fin n → Bool) : ℕ :=
  sampleCount (bucketIndices A bucket b) ω

/-- Under-allocation event `E_under` (`main.tex:668-674`): some key present in `A` or some bucket
`b ∈ [B]` has true multiplicity exceeding `f(σ_x)` or `f(σ_b)`. -/
@[expose]
def underAllocEvent {n B : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (bucket : U → Fin B) (p_s c : ℝ) : Set (Fin n → Bool) :=
  {ω | (∃ x ∈ Finset.univ.image A, allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x) ∨
       (∃ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) < bucketMult A bucket b)}

private theorem samplePMF_biUnion_toReal_le {n : ℕ} {ι : Type*} (p_s : I) (s : Finset ι)
    (E : ι → Set (Fin n → Bool)) :
    ((samplePMF n p_s).toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, ((samplePMF n p_s).toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hu : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext ω; simp
    rw [hu]
    have hsub := measure_union_le (μ := (samplePMF n p_s).toOuterMeasure) (E a) (⋃ i ∈ s, E i)
    have h1 := PMF.toOuterMeasure_ne_top (samplePMF n p_s) (E a)
    have h2 := PMF.toOuterMeasure_ne_top (samplePMF n p_s) (⋃ i ∈ s, E i)
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hsub
    rw [ENNReal.toReal_add h1 h2] at hle
    linarith

/-- **Lemma 3.2 (`lem:no-under`, `main.tex:667-679`)**:
`Pr[E_under] ≤ (n + B) * n^(-c)`. In particular, when `B ≤ n`, `Pr[E_under] ≤ 2 * n^(1 - c)`. -/
theorem no_under_alloc {n B : ℕ} (hn : 1 ≤ n) {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s : I} (hp : 0 < (p_s : ℝ))
    {c : ℝ} (hc : 0 ≤ c) :
    ((samplePMF n p_s).toOuterMeasure (underAllocEvent A bucket p_s c)).toReal ≤
      ((n : ℝ) + (B : ℝ)) * (n : ℝ) ^ (-c) := by
  have hcover : underAllocEvent A bucket p_s c ⊆
      (⋃ x ∈ Finset.univ.image A,
        {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x}) ∪
      (⋃ b ∈ (Finset.univ : Finset (Fin B)),
        {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) < bucketMult A bucket b}) := by
    intro ω hω
    rcases hω with ⟨x, hx, hlt⟩ | ⟨b, hlt⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨x, hx, hlt⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, hlt⟩)
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (OuterMeasure.mono (samplePMF n p_s).toOuterMeasure hcover)
  have hunion : ((samplePMF n p_s).toOuterMeasure
        ((⋃ x ∈ Finset.univ.image A,
          {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x}) ∪
         (⋃ b ∈ (Finset.univ : Finset (Fin B)),
          {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) <
            bucketMult A bucket b}))).toReal ≤
      ((samplePMF n p_s).toOuterMeasure
        (⋃ x ∈ Finset.univ.image A,
          {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x})).toReal +
      ((samplePMF n p_s).toOuterMeasure
        (⋃ b ∈ (Finset.univ : Finset (Fin B)),
          {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) <
            bucketMult A bucket b})).toReal := by
    have hsub := measure_union_le (μ := (samplePMF n p_s).toOuterMeasure)
      (⋃ x ∈ Finset.univ.image A, {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x})
      (⋃ b ∈ (Finset.univ : Finset (Fin B)),
        {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) < bucketMult A bucket b})
    have h1 := PMF.toOuterMeasure_ne_top (samplePMF n p_s)
      (⋃ x ∈ Finset.univ.image A, {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x})
    have h2 := PMF.toOuterMeasure_ne_top (samplePMF n p_s)
      (⋃ b ∈ (Finset.univ : Finset (Fin B)),
        {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) < bucketMult A bucket b})
    simpa only [ENNReal.toReal_add h1 h2] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hsub
  have hkeys : ((samplePMF n p_s).toOuterMeasure
        (⋃ x ∈ Finset.univ.image A,
          {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x})).toReal ≤
      (n : ℝ) * (n : ℝ) ^ (-c) := by
    refine (samplePMF_biUnion_toReal_le p_s (Finset.univ.image A) _).trans ?_
    calc ∑ x ∈ Finset.univ.image A,
            ((samplePMF n p_s).toOuterMeasure
              {ω | allocFun n p_s c (keySampleCount A x ω : ℝ) < keyMult A x}).toReal
        ≤ ∑ _x ∈ Finset.univ.image A, (n : ℝ) ^ (-c) := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold keySampleCount
          rw [samplePMF_toOuterMeasure_sampleCount_eq p_s (keyIndices A x)
            (fun k => allocFun n p_s c (k : ℝ) < keyMult A x)]
          exact chernoff_inversion hn hp hc
      _ = ((Finset.univ.image A).card : ℝ) * (n : ℝ) ^ (-c) := by simp
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-c) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.image A).card ≤ n := by
            simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := A)
          exact_mod_cast hcard
  have hbuckets : ((samplePMF n p_s).toOuterMeasure
        (⋃ b ∈ (Finset.univ : Finset (Fin B)),
          {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) <
            bucketMult A bucket b})).toReal ≤
      (B : ℝ) * (n : ℝ) ^ (-c) := by
    refine (samplePMF_biUnion_toReal_le p_s Finset.univ _).trans ?_
    calc ∑ b ∈ (Finset.univ : Finset (Fin B)),
            ((samplePMF n p_s).toOuterMeasure
              {ω | allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) <
                bucketMult A bucket b}).toReal
        ≤ ∑ _b : Fin B, (n : ℝ) ^ (-c) := by
          refine Finset.sum_le_sum fun b _ => ?_
          unfold bucketSampleCount
          rw [samplePMF_toOuterMeasure_sampleCount_eq p_s (bucketIndices A bucket b)
            (fun k => allocFun n p_s c (k : ℝ) < bucketMult A bucket b)]
          exact chernoff_inversion hn hp hc
      _ = (B : ℝ) * (n : ℝ) ^ (-c) := by simp
  refine hmono.trans (hunion.trans ?_)
  linarith

/-- Corollary of Lemma 3.2 in the `2 * n^(1 - c)` form when `B ≤ n` (`main.tex:678`). -/
theorem no_under_alloc_le_two_pow {n B : ℕ} (hn : 1 ≤ n) (hBn : B ≤ n)
    {U : Type*} [DecidableEq U] (A : Fin n → U) (bucket : U → Fin B)
    {p_s : I} (hp : 0 < (p_s : ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    ((samplePMF n p_s).toOuterMeasure (underAllocEvent A bucket p_s c)).toReal ≤
      2 * (n : ℝ) ^ (1 - c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := no_under_alloc hn A bucket hp hc
  have hB : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBn
  have hpow : (n : ℝ) * (n : ℝ) ^ (-c) = (n : ℝ) ^ (1 - c) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
  calc ((samplePMF n p_s).toOuterMeasure (underAllocEvent A bucket p_s c)).toReal
      ≤ ((n : ℝ) + (B : ℝ)) * (n : ℝ) ^ (-c) := h
    _ ≤ ((n : ℝ) + (n : ℝ)) * (n : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * (n : ℝ) ^ (1 - c) := by linarith

/-- High-probability concentration of the total sample size `|S| ~ Bin(n, p_s)`
(`main.tex:644`): `Pr[|S| ≥ (3/2) n p_s] ≤ exp(-n p_s / 10)` and
`Pr[|S| ≤ (1/2) n p_s] ≤ exp(-n p_s / 8)`. -/
theorem sampleSize_tail (n : ℕ) (p_s : I) :
    ((samplePMF n p_s).toOuterMeasure
      {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)}).toReal ≤
      Real.exp (-((n : ℝ) * (p_s : ℝ) / 10)) ∧
    ((samplePMF n p_s).toOuterMeasure
      {ω | (sampleCount Finset.univ ω : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ))}).toReal ≤
      Real.exp (-((n : ℝ) * (p_s : ℝ) / 8)) := by
  constructor
  · rw [samplePMF_toOuterMeasure_sampleCount_eq p_s Finset.univ
      (fun k => (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (k : ℝ))]
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hcard]
    have h := binomial_upper_tail n p_s (δ := 1 / 2) (by norm_num)
    have h1 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    have h2 : ((1 / 2 : ℝ) ^ 2 * ((n : ℝ) * (p_s : ℝ)) / (2 + 1 / 2)) =
        (n : ℝ) * (p_s : ℝ) / 10 := by ring
    rwa [h1, h2] at h
  · rw [samplePMF_toOuterMeasure_sampleCount_eq p_s Finset.univ
      (fun k => (k : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)))]
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hcard]
    have h := binomial_lower_tail n p_s (δ := 1 / 2) (by norm_num)
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have h2 : ((1 / 2 : ℝ) ^ 2 * ((n : ℝ) * (p_s : ℝ)) / 2) = (n : ℝ) * (p_s : ℝ) / 8 := by ring
    rwa [h1, h2] at h

/-! ### Lemma 3.3: Total Allocated Space (`lem:total-space`, `eq:total-space`,
  `main.tex:681-705`) -/

/-- Set of distinct heavy keys `H = {x ∈ A : σ_x ≥ τ}` (`main.tex:592, 681`). -/
@[expose]
noncomputable def heavyKeys {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U) (τ : ℝ)
    (ω : Fin n → Bool) : Finset U :=
  (Finset.univ.image A).filter fun x => τ ≤ (keySampleCount A x ω : ℝ)

/-- Total allocated destination space `T` (`eq:total-space`, `main.tex:682-685`):
`T = α (∑_{x ∈ H} f(σ_x) + ∑_{b ∈ [B]} f(σ_b))`. -/
@[expose]
noncomputable def totalAllocatedSpace {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) (p_s c α τ : ℝ) (ω : Fin n → Bool) : ℝ :=
  α * (∑ x ∈ heavyKeys A τ ω, allocFun n p_s c (keySampleCount A x ω : ℝ) +
       ∑ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ))

/-- `totalAllocatedSpace` is nonnegative whenever `p_s > 0`, `c * log n ≥ 0`, and `α ≥ 0`. -/
theorem totalAllocatedSpace_nonneg {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s c α τ : ℝ} (hp : 0 < p_s)
    (hclog : 0 ≤ c * Real.log (n : ℝ)) (hα : 0 ≤ α) (ω : Fin n → Bool) :
    0 ≤ totalAllocatedSpace A bucket p_s c α τ ω := by
  unfold totalAllocatedSpace
  refine mul_nonneg hα (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun _ _ => allocFun_nonneg hp hclog (Nat.cast_nonneg _)
  · exact Finset.sum_nonneg fun _ _ => allocFun_nonneg hp hclog (Nat.cast_nonneg _)

/-- Sum of bucket multiplicities equals `n`. -/
theorem sum_bucketMult {n B : ℕ} {U : Type*} (A : Fin n → U) (bucket : U → Fin B) :
    ∑ b : Fin B, bucketMult A bucket b = n := by
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion fun b : Fin B => bucketIndices A bucket b := by
    ext i; simp [bucketIndices]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin B)) (bucketIndices A bucket) := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  calc ∑ b : Fin B, bucketMult A bucket b
      = (Finset.univ.biUnion fun b : Fin B => bucketIndices A bucket b).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Fin n)).card := by rw [← hpart]
    _ = n := by simp

/-- Sum of bucket sample counts equals total sample size `|S|`. -/
theorem sum_bucketSampleCount {n B : ℕ} {U : Type*} (A : Fin n → U)
    (bucket : U → Fin B) (ω : Fin n → Bool) :
    ∑ b : Fin B, bucketSampleCount A bucket b ω = sampleCount Finset.univ ω := by
  have hpart : (Finset.univ.filter fun i : Fin n => ω i = true) =
      Finset.univ.biUnion fun b : Fin B =>
        (bucketIndices A bucket b).filter fun i => ω i = true := by
    ext i; simp [bucketIndices]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin B))
      (fun b => (bucketIndices A bucket b).filter fun i => ω i = true) := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2)
  calc ∑ b : Fin B, bucketSampleCount A bucket b ω
      = (Finset.univ.biUnion fun b : Fin B =>
          (bucketIndices A bucket b).filter fun i => ω i = true).card :=
        (Finset.card_biUnion hdisj).symm
    _ = sampleCount Finset.univ ω := by rw [← hpart]; rfl

/-- Sum of sample counts over distinct keys in `A` equals total sample size `|S|`. -/
theorem sum_keySampleCount {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (ω : Fin n → Bool) :
    ∑ x ∈ Finset.univ.image A, keySampleCount A x ω = sampleCount Finset.univ ω := by
  have hpart : (Finset.univ.filter fun i : Fin n => ω i = true) =
      (Finset.univ.image A).biUnion fun x => (keyIndices A x).filter fun i => ω i = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, keyIndices]
    exact ⟨fun h => ⟨A i, ⟨i, rfl⟩, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ.image A)
      (fun x => (keyIndices A x).filter fun i => ω i = true) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2)
  calc ∑ x ∈ Finset.univ.image A, keySampleCount A x ω
      = ((Finset.univ.image A).biUnion fun x =>
          (keyIndices A x).filter fun i => ω i = true).card := (Finset.card_biUnion hdisj).symm
    _ = sampleCount Finset.univ ω := by rw [← hpart]; rfl

/-- Deterministic lower bound on total allocated space on `¬E_under`: `α * n ≤ T`. -/
theorem totalAllocatedSpace_ge_of_not_underAlloc {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s c α τ : ℝ} (hp : 0 < p_s)
    (hclog : 0 ≤ c * Real.log (n : ℝ)) (hα : 0 ≤ α) {ω : Fin n → Bool}
    (hnot : ω ∉ underAllocEvent A bucket p_s c) :
    α * (n : ℝ) ≤ totalAllocatedSpace A bucket p_s c α τ ω := by
  have hbucket_ge : ∀ b : Fin B,
      (bucketMult A bucket b : ℝ) ≤ allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) := by
    intro b
    by_contra hlt
    exact hnot (Or.inr ⟨b, not_le.mp hlt⟩)
  have hheavy_nn : 0 ≤ ∑ x ∈ heavyKeys A τ ω, allocFun n p_s c (keySampleCount A x ω : ℝ) :=
    Finset.sum_nonneg fun x _ => allocFun_nonneg hp hclog (Nat.cast_nonneg _)
  have hsum_b : (n : ℝ) ≤ ∑ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) := by
    calc (n : ℝ) = ∑ b : Fin B, (bucketMult A bucket b : ℝ) := by
          exact_mod_cast (sum_bucketMult A bucket).symm
      _ ≤ ∑ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) :=
          Finset.sum_le_sum fun b _ => hbucket_ge b
  unfold totalAllocatedSpace
  exact mul_le_mul_of_nonneg_left (by linarith) hα

private theorem sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, Real.sqrt (g i) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, g i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (g i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i ∈ s, Real.sqrt (g i) ^ 2 = ∑ i ∈ s, g i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
  rw [hsq] at hcs
  have hnn : 0 ≤ ∑ i ∈ s, Real.sqrt (g i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc ∑ i ∈ s, Real.sqrt (g i)
      = Real.sqrt ((∑ i ∈ s, Real.sqrt (g i)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, g i) := Real.sqrt_le_sqrt hcs

/-- Deterministic Cauchy–Schwarz upper bound on `p_s * (∑_{x ∈ H} f(σ_x) + ∑_b f(σ_b))`
(`main.tex:691-705`). -/
theorem totalAllocatedSpace_le {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s c α τ : ℝ}
    (hp : 0 < p_s) (hclog : 0 ≤ c * Real.log (n : ℝ)) (hα : 0 ≤ α) (hτ : 0 < τ)
    (ω : Fin n → Bool) :
    let S : ℝ := (sampleCount Finset.univ ω : ℝ)
    let a : ℝ := c * Real.log (n : ℝ)
    totalAllocatedSpace A bucket p_s c α τ ω ≤
      (α / p_s) * ((2 + 2 * a / τ + Real.sqrt (2 * a / τ)) * S +
        2 * a * (B : ℝ) + Real.sqrt (2 * a * (B : ℝ) * S)) := by
  intro S a
  have hS_nn : 0 ≤ S := Nat.cast_nonneg _
  -- Heavy sum bound: `p_s * ∑_{x ∈ H} f(σ_x) ≤ (1 + 2a/τ + √(2a/τ)) * S`
  have hsum_H_le : (∑ x ∈ heavyKeys A τ ω, (keySampleCount A x ω : ℝ)) ≤ S := by
    have hsub : heavyKeys A τ ω ⊆ Finset.univ.image A := Finset.filter_subset _ _
    have hnat : ∑ x ∈ heavyKeys A τ ω, keySampleCount A x ω ≤
        ∑ x ∈ Finset.univ.image A, keySampleCount A x ω :=
      Finset.sum_le_sum_of_subset hsub
    rw [sum_keySampleCount] at hnat
    dsimp only [S]
    exact_mod_cast hnat
  have hcard_H_le : ((heavyKeys A τ ω).card : ℝ) ≤ S / τ := by
    rw [le_div_iff₀ hτ]
    calc ((heavyKeys A τ ω).card : ℝ) * τ
        = ∑ _x ∈ heavyKeys A τ ω, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ heavyKeys A τ ω, (keySampleCount A x ω : ℝ) :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ S := hsum_H_le
  have hheavy : p_s * ∑ x ∈ heavyKeys A τ ω, allocFun n p_s c (keySampleCount A x ω : ℝ) ≤
      (1 + 2 * a / τ + Real.sqrt (2 * a / τ)) * S := by
    rw [Finset.mul_sum]
    have h1 : ∑ x ∈ heavyKeys A τ ω, p_s * allocFun n p_s c (keySampleCount A x ω : ℝ) ≤
        ∑ x ∈ heavyKeys A τ ω,
          ((keySampleCount A x ω : ℝ) + 2 * a +
            Real.sqrt (2 * a) * Real.sqrt (keySampleCount A x ω : ℝ)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hu := mul_allocFun_le (n := n) (c := c) (s := (keySampleCount A x ω : ℝ))
        hp hclog (Nat.cast_nonneg _)
      have hmul : 2 * (keySampleCount A x ω : ℝ) * c * Real.log (n : ℝ) =
          (2 * a) * (keySampleCount A x ω : ℝ) := by dsimp only [a]; ring
      rw [hmul, Real.sqrt_mul (mul_nonneg zero_le_two hclog)] at hu
      dsimp only [a]; linarith
    have hcs_H : ∑ x ∈ heavyKeys A τ ω, Real.sqrt (keySampleCount A x ω : ℝ) ≤
        S / Real.sqrt τ := by
      calc ∑ x ∈ heavyKeys A τ ω, Real.sqrt (keySampleCount A x ω : ℝ)
          ≤ Real.sqrt (((heavyKeys A τ ω).card : ℝ) *
              ∑ x ∈ heavyKeys A τ ω, (keySampleCount A x ω : ℝ)) :=
            sum_sqrt_le_sqrt_card_mul_sum _ _ fun _ _ => Nat.cast_nonneg _
        _ ≤ Real.sqrt ((S / τ) * S) :=
            Real.sqrt_le_sqrt (mul_le_mul hcard_H_le hsum_H_le
              (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (div_nonneg hS_nn hτ.le))
        _ = Real.sqrt (S ^ 2 / τ) := by congr 1; ring
        _ = S / Real.sqrt τ := by rw [Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hS_nn]
    have hsqrt_term : Real.sqrt (2 * a) *
        ∑ x ∈ heavyKeys A τ ω, Real.sqrt (keySampleCount A x ω : ℝ) ≤
        Real.sqrt (2 * a / τ) * S := by
      calc Real.sqrt (2 * a) * ∑ x ∈ heavyKeys A τ ω, Real.sqrt (keySampleCount A x ω : ℝ)
          ≤ Real.sqrt (2 * a) * (S / Real.sqrt τ) :=
            mul_le_mul_of_nonneg_left hcs_H (Real.sqrt_nonneg _)
        _ = (Real.sqrt (2 * a) / Real.sqrt τ) * S := by ring
        _ = Real.sqrt (2 * a / τ) * S := by rw [Real.sqrt_div (mul_nonneg zero_le_two hclog)]
    calc ∑ x ∈ heavyKeys A τ ω, p_s * allocFun n p_s c (keySampleCount A x ω : ℝ)
        ≤ ∑ x ∈ heavyKeys A τ ω,
            ((keySampleCount A x ω : ℝ) + 2 * a +
              Real.sqrt (2 * a) * Real.sqrt (keySampleCount A x ω : ℝ)) := h1
      _ = (∑ x ∈ heavyKeys A τ ω, (keySampleCount A x ω : ℝ)) +
          ((heavyKeys A τ ω).card : ℝ) * (2 * a) +
          Real.sqrt (2 * a) * ∑ x ∈ heavyKeys A τ ω, Real.sqrt (keySampleCount A x ω : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ S + (S / τ) * (2 * a) + Real.sqrt (2 * a / τ) * S := by
          have h2a := mul_le_mul_of_nonneg_right hcard_H_le (mul_nonneg zero_le_two hclog)
          linarith
      _ = (1 + 2 * a / τ + Real.sqrt (2 * a / τ)) * S := by ring
  -- Light sum bound: `p_s * ∑_b f(σ_b) ≤ S + 2 a B + √(2 a B S)`
  have hsum_B_eq : (∑ b : Fin B, (bucketSampleCount A bucket b ω : ℝ)) = S := by
    dsimp only [S]
    exact_mod_cast sum_bucketSampleCount A bucket ω
  have hlight : p_s * ∑ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) ≤
      S + 2 * a * (B : ℝ) + Real.sqrt (2 * a * (B : ℝ) * S) := by
    rw [Finset.mul_sum]
    have h1 : ∑ b : Fin B, p_s * allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) ≤
        ∑ b : Fin B,
          ((bucketSampleCount A bucket b ω : ℝ) + 2 * a +
            Real.sqrt (2 * a) * Real.sqrt (bucketSampleCount A bucket b ω : ℝ)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hu := mul_allocFun_le (n := n) (c := c) (s := (bucketSampleCount A bucket b ω : ℝ))
        hp hclog (Nat.cast_nonneg _)
      have hmul : 2 * (bucketSampleCount A bucket b ω : ℝ) * c * Real.log (n : ℝ) =
          (2 * a) * (bucketSampleCount A bucket b ω : ℝ) := by dsimp only [a]; ring
      rw [hmul, Real.sqrt_mul (mul_nonneg zero_le_two hclog)] at hu
      dsimp only [a]; linarith
    have hcs_B : ∑ b : Fin B, Real.sqrt (bucketSampleCount A bucket b ω : ℝ) ≤
        Real.sqrt ((B : ℝ) * S) := by
      have h := sum_sqrt_le_sqrt_card_mul_sum Finset.univ
        (fun b : Fin B => (bucketSampleCount A bucket b ω : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      simpa [hsum_B_eq] using h
    calc ∑ b : Fin B, p_s * allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ)
        ≤ ∑ b : Fin B,
            ((bucketSampleCount A bucket b ω : ℝ) + 2 * a +
              Real.sqrt (2 * a) * Real.sqrt (bucketSampleCount A bucket b ω : ℝ)) := h1
      _ = S + (B : ℝ) * (2 * a) +
          Real.sqrt (2 * a) * ∑ b : Fin B, Real.sqrt (bucketSampleCount A bucket b ω : ℝ) := by
          simp only [Finset.sum_add_distrib, hsum_B_eq, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ S + (B : ℝ) * (2 * a) + Real.sqrt (2 * a) * Real.sqrt ((B : ℝ) * S) := by
          linarith [mul_le_mul_of_nonneg_left hcs_B (Real.sqrt_nonneg (2 * a))]
      _ = S + 2 * a * (B : ℝ) + Real.sqrt (2 * a * (B : ℝ) * S) := by
          rw [← Real.sqrt_mul (mul_nonneg zero_le_two hclog)]
          congr 1
          · ring
          · congr 1; dsimp only [a]; ring
  -- Combine heavy and light sums
  unfold totalAllocatedSpace
  have hsum_comb : ∑ x ∈ heavyKeys A τ ω, allocFun n p_s c (keySampleCount A x ω : ℝ) +
      ∑ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) ≤
      ((2 + 2 * a / τ + Real.sqrt (2 * a / τ)) * S +
        2 * a * (B : ℝ) + Real.sqrt (2 * a * (B : ℝ) * S)) / p_s := by
    rw [le_div_iff₀ hp, mul_comm, mul_add]
    linarith
  calc α * (∑ x ∈ heavyKeys A τ ω, allocFun n p_s c (keySampleCount A x ω : ℝ) +
        ∑ b : Fin B, allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ))
      ≤ α * (((2 + 2 * a / τ + Real.sqrt (2 * a / τ)) * S +
          2 * a * (B : ℝ) + Real.sqrt (2 * a * (B : ℝ) * S)) / p_s) :=
        mul_le_mul_of_nonneg_left hsum_comb hα
    _ = (α / p_s) * ((2 + 2 * a / τ + Real.sqrt (2 * a / τ)) * S +
          2 * a * (B : ℝ) + Real.sqrt (2 * a * (B : ℝ) * S)) := by ring

/-- **Lemma 3.3 (`lem:total-space`, `main.tex:687-705`)**:
With `p_s = c_p / log n` (`c_p > 0`), `τ = c_τ * log n` (`c_τ > 0`), and
`B ≤ C_B * n / (log n)^2`, there is an explicit constant `C_T` (depending only on
`α, c, c_p, c_τ, C_B`) such that
`Pr[¬(α n ≤ T ≤ C_T n)] ≤ (n + B) n^(-c) + exp(-n p_s / 10)`
(hence `T = Θ(n)` with probability `1 - n^(-Ω(1))` for `c > 1`). -/
theorem totalSpace_bounds_whp {n B : ℕ} (hn : 2 ≤ n) {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B)
    {p_s : I} {c α τ c_p c_τ C_B : ℝ}
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hcp : 0 < c_p) (hcτ : 0 < c_τ) (hCB : 0 ≤ C_B)
    (hp_eq : (p_s : ℝ) = c_p / Real.log (n : ℝ))
    (hτ_eq : τ = c_τ * Real.log (n : ℝ))
    (hB_le : (B : ℝ) ≤ C_B * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    let C_T : ℝ := α * ((3 / 2) * (2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ)) +
      2 * c * C_B / c_p + Real.sqrt (3 * c * C_B / c_p))
    ((samplePMF n p_s).toOuterMeasure
      {ω | ¬(α * (n : ℝ) ≤ totalAllocatedSpace A bucket p_s c α τ ω ∧
             totalAllocatedSpace A bucket p_s c α τ ω ≤ C_T * (n : ℝ))}).toReal ≤
      ((n : ℝ) + (B : ℝ)) * (n : ℝ) ^ (-c) + Real.exp (-((n : ℝ) * (p_s : ℝ) / 10)) := by
  intro C_T
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hp_pos : 0 < (p_s : ℝ) := by rw [hp_eq]; positivity
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  have hclog : 0 ≤ c * Real.log (n : ℝ) := mul_nonneg hc hlog_pos.le
  have hcover : {ω | ¬(α * (n : ℝ) ≤ totalAllocatedSpace A bucket p_s c α τ ω ∧
        totalAllocatedSpace A bucket p_s c α τ ω ≤ C_T * (n : ℝ))} ⊆
      underAllocEvent A bucket p_s c ∪
      {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨hnot_u, hS_lt⟩
    have hlow := totalAllocatedSpace_ge_of_not_underAlloc (τ := τ) A bucket hp_pos hclog hα hnot_u
    have hup := totalAllocatedSpace_le A bucket hp_pos hclog hα hτ_pos ω
    set S : ℝ := (sampleCount Finset.univ ω : ℝ)
    have hS_le : S ≤ (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) := hS_lt.le
    have h2div_τ : 2 * (c * Real.log (n : ℝ)) / τ = 2 * c / c_τ := by
      rw [hτ_eq]; field_simp
    have hterm1 : (2 + 2 * (c * Real.log (n : ℝ)) / τ +
        Real.sqrt (2 * (c * Real.log (n : ℝ)) / τ)) * S / (p_s : ℝ) ≤
        ((3 / 2 : ℝ) * (2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ))) * (n : ℝ) := by
      rw [h2div_τ, div_le_iff₀ hp_pos]
      have hcoef_nn : 0 ≤ 2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ) := by positivity
      calc (2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ)) * S
          ≤ (2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ)) *
              ((3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ))) :=
            mul_le_mul_of_nonneg_left hS_le hcoef_nn
        _ = (3 / 2 : ℝ) * (2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ)) * (n : ℝ) * (p_s : ℝ) := by
            ring
    have hterm2 : 2 * (c * Real.log (n : ℝ)) * (B : ℝ) / (p_s : ℝ) ≤
        (2 * c * C_B / c_p) * (n : ℝ) := by
      rw [hp_eq]
      calc 2 * (c * Real.log (n : ℝ)) * (B : ℝ) / (c_p / Real.log (n : ℝ))
          ≤ 2 * (c * Real.log (n : ℝ)) * (C_B * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) /
              (c_p / Real.log (n : ℝ)) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB_le (mul_nonneg zero_le_two hclog)) (by positivity)
        _ = (2 * c * C_B / c_p) * (n : ℝ) := by field_simp
    have hterm3 : Real.sqrt (2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S) / (p_s : ℝ) ≤
        Real.sqrt (3 * c * C_B / c_p) * (n : ℝ) := by
      have hrad : 2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S ≤
          (3 * c * C_B / c_p) * ((n : ℝ) * (p_s : ℝ)) ^ 2 := by
        have hBS : (B : ℝ) * S ≤
            (C_B * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * ((3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ))) :=
          mul_le_mul hB_le hS_le (Nat.cast_nonneg _) (by positivity)
        calc 2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S
            = 2 * (c * Real.log (n : ℝ)) * ((B : ℝ) * S) := by ring
          _ ≤ 2 * (c * Real.log (n : ℝ)) *
                ((C_B * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) *
                  ((3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)))) :=
              mul_le_mul_of_nonneg_left hBS (mul_nonneg zero_le_two hclog)
          _ = (3 * c * C_B / c_p) * ((n : ℝ) * (p_s : ℝ)) ^ 2 := by
              rw [hp_eq]; field_simp
      rw [div_le_iff₀ hp_pos]
      calc Real.sqrt (2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S)
          ≤ Real.sqrt ((3 * c * C_B / c_p) * ((n : ℝ) * (p_s : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hrad
        _ = Real.sqrt (3 * c * C_B / c_p) * ((n : ℝ) * (p_s : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (3 * c * C_B / c_p) * (n : ℝ) * (p_s : ℝ) := by ring
    have hT_le : totalAllocatedSpace A bucket p_s c α τ ω ≤ C_T * (n : ℝ) := by
      calc totalAllocatedSpace A bucket p_s c α τ ω
          ≤ α * ((2 + 2 * (c * Real.log (n : ℝ)) / τ +
              Real.sqrt (2 * (c * Real.log (n : ℝ)) / τ)) * S / (p_s : ℝ) +
              2 * (c * Real.log (n : ℝ)) * (B : ℝ) / (p_s : ℝ) +
              Real.sqrt (2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S) / (p_s : ℝ)) := by
            have heq : (α / (p_s : ℝ)) * ((2 + 2 * (c * Real.log (n : ℝ)) / τ +
                Real.sqrt (2 * (c * Real.log (n : ℝ)) / τ)) * S +
                2 * (c * Real.log (n : ℝ)) * (B : ℝ) +
                Real.sqrt (2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S)) =
                α * ((2 + 2 * (c * Real.log (n : ℝ)) / τ +
                Real.sqrt (2 * (c * Real.log (n : ℝ)) / τ)) * S / (p_s : ℝ) +
                2 * (c * Real.log (n : ℝ)) * (B : ℝ) / (p_s : ℝ) +
                Real.sqrt (2 * (c * Real.log (n : ℝ)) * (B : ℝ) * S) / (p_s : ℝ)) := by ring
            linarith
        _ ≤ α * (((3 / 2 : ℝ) * (2 + 2 * c / c_τ + Real.sqrt (2 * c / c_τ))) * (n : ℝ) +
              (2 * c * C_B / c_p) * (n : ℝ) + Real.sqrt (3 * c * C_B / c_p) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hα
        _ = C_T * (n : ℝ) := by dsimp only [C_T]; ring
    exact hω ⟨hlow, hT_le⟩
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (OuterMeasure.mono (samplePMF n p_s).toOuterMeasure hcover)
  have hunion : ((samplePMF n p_s).toOuterMeasure
        (underAllocEvent A bucket p_s c ∪
         {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)})).toReal ≤
      ((samplePMF n p_s).toOuterMeasure (underAllocEvent A bucket p_s c)).toReal +
      ((samplePMF n p_s).toOuterMeasure
        {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)}).toReal := by
    have hsub := measure_union_le (μ := (samplePMF n p_s).toOuterMeasure)
      (underAllocEvent A bucket p_s c)
      {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)}
    have h1 := PMF.toOuterMeasure_ne_top (samplePMF n p_s) (underAllocEvent A bucket p_s c)
    have h2 := PMF.toOuterMeasure_ne_top (samplePMF n p_s)
      {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)}
    simpa only [ENNReal.toReal_add h1 h2] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hsub
  have hu := no_under_alloc (by omega : 1 ≤ n) A bucket hp_pos hc
  have hs := (sampleSize_tail n p_s).1
  refine hmono.trans (hunion.trans ?_)
  linarith

end Papers.arxiv_2603_00898

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.OperatorFacts

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fixed-Factor Variance-Reduced Reflected Splitting Subsolver (`VRContract`)

Self-contained Lyapunov analysis of the fixed-factor variance-reduced reflected splitting
routine `VRContract` used in the early stages of `arXiv:2610.05038` (Lemma 4, Appendix A.2),
proved from first principles under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_05038.vrEffN`, `Papers.arxiv_2610_05038.vrEffOp`,
  `Papers.arxiv_2610_05038.vrProb`, `Papers.arxiv_2610_05038.vrStep`,
  `Papers.arxiv_2610_05038.vrSteps`
- `Papers.arxiv_2610_05038.VRStepSample`, `Papers.arxiv_2610_05038.VRState`,
  `Papers.arxiv_2610_05038.vrStepMeasure`, `Papers.arxiv_2610_05038.vrMeasure`
- `Papers.arxiv_2610_05038.vrStepUpdate`, `Papers.arxiv_2610_05038.vrRun`,
  `Papers.arxiv_2610_05038.vrContract`
- `Papers.arxiv_2610_05038.vrCompCostRun`, `Papers.arxiv_2610_05038.vrCompCost`,
  `Papers.arxiv_2610_05038.vrResCost`
- `Papers.arxiv_2610_05038.vrContract_contraction`,
  `Papers.arxiv_2610_05038.vrContract_expected_compCost_le`,
  `Papers.arxiv_2610_05038.vrContract_resCost_le`,
  `Papers.arxiv_2610_05038.vrContract_mem_span_of_G_zero`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

public section

/-! ### Effective component count and algorithm parameters -/

/-- Effective component count `n' = max(2, n)`, duplicating the single component when `n = 1`. -/
def vrEffN (n : ℕ) : ℕ :=
  if n ≤ 1 then 2 else n

theorem vrEffN_def (n : ℕ) : vrEffN n = if n ≤ 1 then 2 else n := by
  unfold vrEffN
  rfl

theorem two_le_vrEffN (n : ℕ) : 2 ≤ vrEffN n := by
  rw [vrEffN_def]
  split_ifs <;> omega

theorem vrEffN_pos (n : ℕ) : 0 < vrEffN n :=
  lt_of_lt_of_le (by norm_num) (two_le_vrEffN n)

theorem le_vrEffN {n : ℕ} (hn : 0 < n) : n ≤ vrEffN n := by
  rw [vrEffN_def]
  split_ifs <;> omega

theorem vrEffN_le_two_mul {n : ℕ} (hn : 0 < n) : vrEffN n ≤ 2 * n := by
  rw [vrEffN_def]
  split_ifs <;> omega

/-- Effective component family on `Fin (vrEffN n)`, using two identical copies of `F 0` when
`n = 1`. -/
noncomputable def vrEffOp {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Fin (vrEffN n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  if h1 : n ≤ 1 then
    if h0 : 0 < n then
      fun _ x ↦ F ⟨0, h0⟩ x
    else
      fun _ _ ↦ 0
  else
    fun i x ↦ F ⟨i.1, by
      have heq : vrEffN n = n := by rw [vrEffN_def]; exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
      omega⟩ x

theorem vrEffOp_apply_of_le_one {n d : ℕ} (h1 : n ≤ 1) (h0 : 0 < n)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin (vrEffN n)) (x : EuclideanSpace ℝ (Fin d)) :
    vrEffOp F i x = F ⟨0, h0⟩ x := by
  unfold vrEffOp
  simp [h1, h0]

theorem vrEffOp_apply_of_not_le_one {n d : ℕ} (h1 : ¬ n ≤ 1)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin (vrEffN n)) (x : EuclideanSpace ℝ (Fin d)) :
    vrEffOp F i x =
      F ⟨i.1, by
        have heq : vrEffN n = n := by
          rw [vrEffN_def]
          exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
        omega⟩ x := by
  unfold vrEffOp
  simp [h1]

theorem meanOp_vrEffOp {n d : ℕ} (hn : 0 < n)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    meanOp (vrEffOp F) = meanOp F := by
  funext x
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    have heff : vrEffN 1 = 2 := by rw [vrEffN_def]; norm_num
    simp only [meanOp_apply, vrEffOp_apply_of_le_one (le_refl 1) hn]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, heff, Fin.sum_univ_one]
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num
  · have heq : vrEffN n = n := by
      rw [vrEffN_def]
      exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
    simp only [meanOp_apply, heq]
    congr 1
    refine Finset.sum_equiv (finCongr heq) (by simp) fun i _ ↦ ?_
    rw [vrEffOp_apply_of_not_le_one h1]
    rfl

theorem isMeanSquareLipschitz_vrEffOp {n d : ℕ} {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hF : IsMeanSquareLipschitz L F) :
    IsMeanSquareLipschitz L (vrEffOp F) := by
  rw [isMeanSquareLipschitz_iff] at hF ⊢
  intro x y
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    have heff : vrEffN 1 = 2 := by rw [vrEffN_def]; norm_num
    have hxy := hF x y
    simp only [vrEffOp_apply_of_le_one (le_refl 1) hn]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, heff]
    rw [Fin.sum_univ_one] at hxy
    simpa [nsmul_eq_mul] using hxy
  · have heq : vrEffN n = n := by
      rw [vrEffN_def]
      exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
    have hsum : ∑ i : Fin (vrEffN n), ‖vrEffOp F i x - vrEffOp F i y‖ ^ 2 =
        ∑ j : Fin n, ‖F j x - F j y‖ ^ 2 := by
      refine Finset.sum_equiv (finCongr heq) (by simp) fun i _ ↦ ?_
      rw [vrEffOp_apply_of_not_le_one h1, vrEffOp_apply_of_not_le_one h1]
      rfl
    rw [hsum, heq]
    exact hF x y

/-- Refresh probability `p = 1 / n'` for variance-reduced reflected splitting. -/
noncomputable def vrProb (n : ℕ) : ℝ :=
  (vrEffN n : ℝ)⁻¹

theorem vrProb_def (n : ℕ) : vrProb n = (vrEffN n : ℝ)⁻¹ := by
  unfold vrProb
  rfl

theorem vrProb_pos (n : ℕ) : 0 < vrProb n := by
  rw [vrProb_def]
  have h : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
  positivity

theorem vrProb_le_half (n : ℕ) : vrProb n ≤ 1 / 2 := by
  rw [vrProb_def]
  have h2 : (2 : ℝ) ≤ (vrEffN n : ℝ) := by exact_mod_cast two_le_vrEffN n
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  simpa [one_div] using hinv

/-- Step size `η = √(p (1 - p)) / (2 L)` for variance-reduced reflected splitting. -/
noncomputable def vrStep (n : ℕ) (L : ℝ) : ℝ :=
  Real.sqrt (vrProb n * (1 - vrProb n)) / (2 * L)

theorem vrStep_def (n : ℕ) (L : ℝ) :
    vrStep n L = Real.sqrt (vrProb n * (1 - vrProb n)) / (2 * L) := by
  unfold vrStep
  rfl

theorem vrStep_pos {n : ℕ} {L : ℝ} (hL : 0 < L) : 0 < vrStep n L := by
  rw [vrStep_def]
  have hp0 : 0 < vrProb n := vrProb_pos n
  have hp1 : 0 < 1 - vrProb n := by linarith [vrProb_le_half n]
  have hsq : 0 < Real.sqrt (vrProb n * (1 - vrProb n)) := Real.sqrt_pos.2 (mul_pos hp0 hp1)
  positivity

/-- Iteration count `M_λ = ⌈14 (n' + √n' L / λ) log(4 √6)⌉`. -/
noncomputable def vrSteps (n : ℕ) (L lam : ℝ) : ℕ :=
  Nat.ceil (14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) *
    Real.log (4 * Real.sqrt 6))

theorem vrSteps_def (n : ℕ) (L lam : ℝ) :
    vrSteps n L lam =
      Nat.ceil (14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) *
        Real.log (4 * Real.sqrt 6)) := by
  unfold vrSteps
  rfl

end

@[expose] public section

/-- Single-step random sample: a uniform component index and a Bernoulli refresh coin. -/
abbrev VRStepSample (n : ℕ) : Type :=
  Fin (vrEffN n) × Bool

/-- Algorithm state triple `(u^t, w^t, w^{t-1})` in `ℝᵈ × ℝᵈ × ℝᵈ`. -/
abbrev VRState (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

end

public section

/-! ### Step and trajectory probability measures -/

/-- Single-step product probability measure `Unif(Fin n') × Bern(p)`. -/
noncomputable def vrStepMeasure (n : ℕ) : Measure (VRStepSample n) :=
  (unifFinMeasure (vrEffN n)).prod (bernMeasure (vrProb n))

theorem vrStepMeasure_def (n : ℕ) :
    vrStepMeasure n = (unifFinMeasure (vrEffN n)).prod (bernMeasure (vrProb n)) := by
  unfold vrStepMeasure
  rfl

theorem isProbabilityMeasure_vrStepMeasure (n : ℕ) :
    IsProbabilityMeasure (vrStepMeasure n) := by
  have h1 : IsProbabilityMeasure (unifFinMeasure (vrEffN n)) :=
    isProbabilityMeasure_unifFinMeasure (vrEffN_pos n)
  have h2 : IsProbabilityMeasure (bernMeasure (vrProb n)) :=
    isProbabilityMeasure_bernMeasure (vrProb_pos n).le (by linarith [vrProb_le_half n])
  rw [vrStepMeasure_def]
  exact ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]⟩

/-- Full trajectory probability measure for `vrSteps n L lam` steps of `VRContract`. -/
noncomputable def vrMeasure (n : ℕ) (L lam : ℝ) :
    Measure (FinStep (VRStepSample n) (vrSteps n L lam)) :=
  finStepMeasure (vrStepMeasure n) (vrSteps n L lam)

theorem vrMeasure_def (n : ℕ) (L lam : ℝ) :
    vrMeasure n L lam = finStepMeasure (vrStepMeasure n) (vrSteps n L lam) := by
  unfold vrMeasure
  rfl

theorem isProbabilityMeasure_vrMeasure (n : ℕ) (L lam : ℝ) :
    IsProbabilityMeasure (vrMeasure n L lam) := by
  have : IsProbabilityMeasure (vrStepMeasure n) := isProbabilityMeasure_vrStepMeasure n
  rw [vrMeasure_def]
  exact isProbabilityMeasure_finStepMeasure (vrStepMeasure n) (vrSteps n L lam)

/-! ### Variance-reduced reflected splitting iteration and oracle cost -/

/-- One stochastic step of `VRContract` mapping `(u^t, w^t, w^{t-1})` and sample `(i, refresh)`
to `(u^{t+1}, w^{t+1}, w^t)`. -/
noncomputable def vrStepUpdate {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (st : VRState d) (s : VRStepSample n) : VRState d :=
  let p := vrProb n
  let η := vrStep n L
  let F' := vrEffOp F
  let u := st.1
  let w := st.2.1
  let wPrev := st.2.2
  let uNext := resolvent (regOp G lam b) η
    ((1 - p) • u + p • w - η • (meanOp F' w - F' s.1 wPrev + F' s.1 u))
  let wNext := if s.2 then uNext else w
  (uNext, wNext, w)

theorem vrStepUpdate_def {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (st : VRState d) (s : VRStepSample n) :
    vrStepUpdate F G L lam b st s =
      let p := vrProb n
      let η := vrStep n L
      let F' := vrEffOp F
      let uNext := resolvent (regOp G lam b) η
        ((1 - p) • st.1 + p • st.2.1 -
          η • (meanOp F' st.2.1 - F' s.1 st.2.2 + F' s.1 st.1))
      (uNext, if s.2 then uNext else st.2.1, st.2.1) := by
  unfold vrStepUpdate
  rfl

/-- Execute `k` steps of `VRContract` starting from `(a, a, a)`. -/
noncomputable def vrRun {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, FinStep (VRStepSample n) k → VRState d
  | 0, _ => (a, a, a)
  | k + 1, (h, s) => vrStepUpdate F G L lam b (vrRun F G L lam b a k h) s

@[simp]
theorem vrRun_zero {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a : EuclideanSpace ℝ (Fin d))
    (ω : FinStep (VRStepSample n) 0) :
    vrRun F G L lam b a 0 ω = (a, a, a) := by
  rfl

@[simp]
theorem vrRun_succ {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (h : FinStep (VRStepSample n) k) (s : VRStepSample n) :
    vrRun F G L lam b a (k + 1) (h, s) =
      vrStepUpdate F G L lam b (vrRun F G L lam b a k h) s := by
  rfl

/-- Output `u^{M_λ}` of the fixed-factor variance-reduced reflected splitting routine. -/
noncomputable def vrContract {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a : EuclideanSpace ℝ (Fin d))
    (ω : FinStep (VRStepSample n) (vrSteps n L lam)) : EuclideanSpace ℝ (Fin d) :=
  (vrRun F G L lam b a (vrSteps n L lam) ω).1

theorem vrContract_def {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a : EuclideanSpace ℝ (Fin d)) :
    vrContract F G L lam b a =
      fun ω ↦ (vrRun F G L lam b a (vrSteps n L lam) ω).1 := by
  funext ω
  unfold vrContract
  rfl

@[simp]
theorem vrContract_apply {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L lam : ℝ) (b a : EuclideanSpace ℝ (Fin d))
    (ω : FinStep (VRStepSample n) (vrSteps n L lam)) :
    vrContract F G L lam b a ω = (vrRun F G L lam b a (vrSteps n L lam) ω).1 := by
  unfold vrContract
  rfl

/-- Component oracle cost over `k` steps: `n` initial calls plus `2` per step and `n` on each
reference refresh. -/
def vrCompCostRun (n : ℕ) : ∀ k : ℕ, FinStep (VRStepSample n) k → ℝ
  | 0, _ => (n : ℝ)
  | k + 1, (h, s) => vrCompCostRun n k h + (2 + if s.2 then (n : ℝ) else 0)

@[simp]
theorem vrCompCostRun_zero (n : ℕ) (ω : FinStep (VRStepSample n) 0) :
    vrCompCostRun n 0 ω = (n : ℝ) := by
  rfl

@[simp]
theorem vrCompCostRun_succ (n k : ℕ)
    (h : FinStep (VRStepSample n) k) (s : VRStepSample n) :
    vrCompCostRun n (k + 1) (h, s) =
      vrCompCostRun n k h + (2 + if s.2 then (n : ℝ) else 0) := by
  rfl

/-- Per-run component oracle cost of `vrContract`. -/
noncomputable def vrCompCost (n : ℕ) (L lam : ℝ)
    (ω : FinStep (VRStepSample n) (vrSteps n L lam)) : ℝ :=
  vrCompCostRun n (vrSteps n L lam) ω

theorem vrCompCost_def (n : ℕ) (L lam : ℝ) :
    vrCompCost n L lam = fun ω ↦ vrCompCostRun n (vrSteps n L lam) ω := by
  funext ω
  unfold vrCompCost
  rfl

@[simp]
theorem vrCompCost_apply (n : ℕ) (L lam : ℝ)
    (ω : FinStep (VRStepSample n) (vrSteps n L lam)) :
    vrCompCost n L lam ω = vrCompCostRun n (vrSteps n L lam) ω := by
  unfold vrCompCost
  rfl

/-- Resolvent oracle cost of `vrContract`: one resolvent evaluation per iteration. -/
noncomputable def vrResCost (n : ℕ) (L lam : ℝ) : ℝ :=
  (vrSteps n L lam : ℝ)

theorem vrResCost_def (n : ℕ) (L lam : ℝ) :
    vrResCost n L lam = (vrSteps n L lam : ℝ) := by
  unfold vrResCost
  rfl

/-! ### Private Lyapunov analysis helpers -/

private theorem two_inner_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    2 * ⟪x - y, y - z⟫ = ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 - ‖y - x‖ ^ 2 := by
  have h1 : x - z = (x - y) + (y - z) := by abel
  have h2 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  rw [h1, norm_add_sq_real, h2]
  ring

private theorem neg_two_mul_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α η : ℝ} (hα : 0 < α) (a b : H) :
    -(2 * η * ⟪a, b⟫) ≤ (η ^ 2 / α) * ‖a‖ ^ 2 + α * ‖b‖ ^ 2 := by
  have h0 : 0 ≤ ‖(η / α) • a + b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
    RCLike.conj_to_real] at h0
  have hmul : 0 ≤ α * ((η / α) ^ 2 * ‖a‖ ^ 2 + 2 * (η / α * ⟪a, b⟫) + ‖b‖ ^ 2) :=
    mul_nonneg hα.le h0
  have hsimp : α * ((η / α) ^ 2 * ‖a‖ ^ 2 + 2 * (η / α * ⟪a, b⟫) + ‖b‖ ^ 2) =
      (η ^ 2 / α) * ‖a‖ ^ 2 + 2 * η * ⟪a, b⟫ + α * ‖b‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

private noncomputable def vrDelta (n : ℕ) (L lam : ℝ) : ℝ :=
  min (1 / 4 : ℝ) (vrStep n L * lam / vrProb n)

private noncomputable def vrCB (n : ℕ) (L lam : ℝ) : ℝ :=
  1 + vrDelta n L lam

private noncomputable def vrCA (n : ℕ) (L lam : ℝ) : ℝ :=
  1 + 2 * vrStep n L * lam - vrCB n L lam * vrProb n

private noncomputable def vrTheta (n : ℕ) (L lam : ℝ) : ℝ :=
  (6 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam))⁻¹

private noncomputable def vrLyap {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) (st : VRState d) : ℝ :=
  vrCA n L lam * ‖st.1 - z‖ ^ 2 +
    vrCB n L lam * ‖st.2.1 - z‖ ^ 2 -
    2 * vrStep n L * ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫ +
    vrProb n * ‖st.1 - st.2.2‖ ^ 2

private theorem vrStep_sq_mul_L_sq {n : ℕ} {L : ℝ} (hL : 0 < L) :
    (vrStep n L) ^ 2 * L ^ 2 = vrProb n * (1 - vrProb n) / 4 := by
  rw [vrStep_def]
  have hp0 : 0 ≤ vrProb n * (1 - vrProb n) :=
    mul_nonneg (vrProb_pos n).le (by linarith [vrProb_le_half n])
  rw [div_pow, Real.sq_sqrt hp0]
  field_simp [hL.ne']
  ring

private theorem vrStep_sq_div_one_sub_mul_L_sq {n : ℕ} {L : ℝ} (hL : 0 < L) :
    (vrStep n L) ^ 2 / (1 - vrProb n) * L ^ 2 = vrProb n / 4 := by
  have h1p : 0 < 1 - vrProb n := by linarith [vrProb_le_half n]
  have hsq := vrStep_sq_mul_L_sq (n := n) hL
  calc (vrStep n L) ^ 2 / (1 - vrProb n) * L ^ 2
      = ((vrStep n L) ^ 2 * L ^ 2) / (1 - vrProb n) := by ring
    _ = (vrProb n * (1 - vrProb n) / 4) / (1 - vrProb n) := by rw [hsq]
    _ = vrProb n / 4 := by field_simp [h1p.ne']

private theorem vrTheta_pos {n : ℕ} {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    0 < vrTheta n L lam := by
  unfold vrTheta
  have hn' : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
  positivity

private theorem vrTheta_le_prob_div_six {n : ℕ} {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    vrTheta n L lam ≤ vrProb n / 6 := by
  unfold vrTheta
  rw [vrProb_def]
  have hn' : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
  have hterm : 0 ≤ Real.sqrt (vrEffN n : ℝ) * L / lam := by positivity
  have hden : 6 * (vrEffN n : ℝ) ≤
      6 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) := by linarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 6 * (vrEffN n : ℝ)) hden
  calc (6 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam))⁻¹
      ≤ (6 * (vrEffN n : ℝ))⁻¹ := hinv
    _ = (vrEffN n : ℝ)⁻¹ / 6 := by field_simp [hn'.ne']

private theorem vrTheta_le_half_eta_lam {n : ℕ} {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    vrTheta n L lam ≤ (1 / 2 : ℝ) * (vrStep n L * lam) := by
  have hn' : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
  have hsn' : 0 < Real.sqrt (vrEffN n : ℝ) := Real.sqrt_pos.2 hn'
  have h1p : (1 / 2 : ℝ) ≤ 1 - vrProb n := by linarith [vrProb_le_half n]
  have hprod : 1 / (2 * (vrEffN n : ℝ)) ≤ vrProb n * (1 - vrProb n) := by
    rw [vrProb_def]
    have := mul_le_mul_of_nonneg_left h1p (inv_nonneg.2 hn'.le)
    calc 1 / (2 * (vrEffN n : ℝ)) = (vrEffN n : ℝ)⁻¹ * (1 / 2) := by ring
      _ ≤ (vrEffN n : ℝ)⁻¹ * (1 - (vrEffN n : ℝ)⁻¹) := this
  have hsq : Real.sqrt (1 / (2 * (vrEffN n : ℝ))) ≤
      Real.sqrt (vrProb n * (1 - vrProb n)) := Real.sqrt_le_sqrt hprod
  have hstep_lb : (1 / (3 * Real.sqrt (vrEffN n : ℝ) * L)) ≤ vrStep n L := by
    rw [vrStep_def]
    have h9 : (2 : ℝ) ≤ 9 / 4 := by norm_num
    have hsq_lb : (2 / 3 : ℝ) / Real.sqrt (vrEffN n : ℝ) ≤
        Real.sqrt (1 / (2 * (vrEffN n : ℝ))) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      rw [div_pow, Real.sq_sqrt hn'.le]
      have : (2 / 3 : ℝ) ^ 2 / (vrEffN n : ℝ) = (4 / 9 : ℝ) / (vrEffN n : ℝ) := by ring
      rw [this]
      rw [div_le_div_iff₀ hn' (by positivity)]
      nlinarith
    have hdiv := div_le_div_of_nonneg_right (hsq_lb.trans hsq) (by positivity : (0 : ℝ) ≤ 2 * L)
    calc 1 / (3 * Real.sqrt (vrEffN n : ℝ) * L)
        = ((2 / 3 : ℝ) / Real.sqrt (vrEffN n : ℝ)) / (2 * L) := by
          field_simp [hsn'.ne', hL.ne']
      _ ≤ Real.sqrt (vrProb n * (1 - vrProb n)) / (2 * L) := hdiv
  have hth_ub : vrTheta n L lam ≤ lam / (6 * Real.sqrt (vrEffN n : ℝ) * L) := by
    unfold vrTheta
    have hden : 6 * (Real.sqrt (vrEffN n : ℝ) * L / lam) ≤
        6 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) := by linarith
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 6 * (Real.sqrt (vrEffN n : ℝ) * L / lam))
      hden
    calc (6 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam))⁻¹
        ≤ (6 * (Real.sqrt (vrEffN n : ℝ) * L / lam))⁻¹ := hinv
      _ = lam / (6 * Real.sqrt (vrEffN n : ℝ) * L) := by
        field_simp [hsn'.ne', hL.ne', hlam.ne']
  have hmul : (1 / 2 : ℝ) * ((1 / (3 * Real.sqrt (vrEffN n : ℝ) * L)) * lam) ≤
      (1 / 2 : ℝ) * (vrStep n L * lam) := by
    have := mul_le_mul_of_nonneg_right hstep_lb hlam.le
    linarith
  have heq : (1 / 2 : ℝ) * ((1 / (3 * Real.sqrt (vrEffN n : ℝ) * L)) * lam) =
      lam / (6 * Real.sqrt (vrEffN n : ℝ) * L) := by
    field_simp [hsn'.ne', hL.ne']
    ring
  linarith

private theorem vrStep_det_ineq {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F)) (hG : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b : EuclideanSpace ℝ (Fin d)) (st : VRState d) (i : Fin (vrEffN n)) :
    let z := shiftedZero (meanOp F) G lam b 0
    let p := vrProb n
    let η := vrStep n L
    let F' := vrEffOp F
    let uNext := (vrStepUpdate F G L lam b st (i, false)).1
    (1 + 2 * η * lam) * ‖uNext - z‖ ^ 2 -
        2 * η * ⟪meanOp F uNext - meanOp F st.2.1, uNext - z⟫ +
        p * ‖uNext - st.2.1‖ ^ 2 ≤
      (1 - p) * ‖st.1 - z‖ ^ 2 + p * ‖st.2.1 - z‖ ^ 2 -
        2 * η * ⟪F' i st.1 - F' i st.2.2, st.1 - z⟫ +
        (η ^ 2 / (1 - p)) * ‖F' i st.1 - F' i st.2.2‖ ^ 2 := by
  dsimp only
  set z := shiftedZero (meanOp F) G lam b 0
  set p := vrProb n
  set η := vrStep n L
  set F' := vrEffOp F
  set u := st.1
  set w := st.2.1
  set wPrev := st.2.2
  set v := meanOp F' w - F' i wPrev + F' i u
  set y := (1 - p) • u + p • w - η • v
  have hη : 0 < η := vrStep_pos hL
  have hp0 : 0 < p := vrProb_pos n
  have h1p : 0 < 1 - p := by linarith [vrProb_le_half n]
  have hF_mean : meanOp F' = meanOp F := meanOp_vrEffOp hn F
  have hF_cont : Continuous (meanOp F) := continuous_meanOp hn hL.le hF_msl
  have hB_max : IsMaximalMonotone (regOp G lam b) := isMaximalMonotone_regOp hG hlam.le b
  have hB_str : IsSetStronglyMonotone lam (regOp G lam b) :=
    isSetStronglyMonotone_regOp hG.isSetMonotone lam b
  set uNext := (vrStepUpdate F G L lam b st (i, false)).1
  have huNext : uNext = resolvent (regOp G lam b) η y := by
    simp only [uNext, vrStepUpdate_def, y, v, p, η, F', u, w, wPrev]
  rcases hB_max.resolvent_spec hη y with ⟨r, hr, hry⟩
  rw [← huNext] at hr hry
  have hz_mem : -meanOp F z ∈ regOp G lam b z := by
    have hz0 := shiftedZero_mem_zeroSet hF_mono hF_cont hG hlam b 0
    rw [mem_zeroSet_iff, mem_shiftedOp_iff] at hz0
    rcases hz0 with ⟨g, hg, hsum⟩
    rw [mem_regOp_iff]
    refine ⟨g, hg, ?_⟩
    have h0 : meanOp F z + (g + (lam • z - b)) = 0 := by simpa using hsum
    exact eq_neg_of_add_eq_zero_right h0
  have hstr : lam * ‖uNext - z‖ ^ 2 ≤ ⟪uNext - z, r - (-meanOp F z)⟫ :=
    (isSetStronglyMonotone_iff.1 hB_str) hr hz_mem
  have hvec : η • (r - (-meanOp F z)) =
      (1 - p) • (u - uNext) + p • (w - uNext) - η • (v - meanOp F z) := by
    have hr_eq : η • r = y - uNext := eq_sub_of_add_eq' hry
    rw [sub_neg_eq_add, smul_add, hr_eq]
    simp only [y, smul_sub, sub_smul, one_smul]
    abel
  have h2str : 2 * η * lam * ‖uNext - z‖ ^ 2 ≤
      2 * (1 - p) * ⟪u - uNext, uNext - z⟫ +
      2 * p * ⟪w - uNext, uNext - z⟫ -
      2 * η * ⟪v - meanOp F z, uNext - z⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hstr (by positivity : (0 : ℝ) ≤ 2 * η)
    have hrhs : 2 * η * ⟪uNext - z, r - (-meanOp F z)⟫ =
        2 * ⟪η • (r - (-meanOp F z)), uNext - z⟫ := by
      rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real]; ring
    rw [hrhs, hvec, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real] at hmul
    linarith
  have hpol_u := two_inner_sub_eq u uNext z
  have hpol_w := two_inner_sub_eq w uNext z
  have hv_split : v - meanOp F z =
      (meanOp F uNext - meanOp F z) - (meanOp F uNext - meanOp F w) +
      (F' i u - F' i wPrev) := by
    simp only [v, hF_mean]
    abel
  have hmono_ip : 0 ≤ ⟪meanOp F uNext - meanOp F z, uNext - z⟫ :=
    (isMonotoneOperator_iff.1 hF_mono) uNext z
  have hv_ip : ⟪v - meanOp F z, uNext - z⟫ =
      ⟪meanOp F uNext - meanOp F z, uNext - z⟫ -
      ⟪meanOp F uNext - meanOp F w, uNext - z⟫ +
      ⟪F' i u - F' i wPrev, u - z⟫ +
      ⟪F' i u - F' i wPrev, uNext - u⟫ := by
    rw [hv_split, inner_add_left, inner_sub_left]
    have hsplit_uz : uNext - z = (u - z) + (uNext - u) := by abel
    conv_lhs =>
      arg 2
      rw [hsplit_uz, inner_add_right]
    ring
  have hyoung := neg_two_mul_inner_le (α := 1 - p) (η := η) h1p
    (F' i u - F' i wPrev) (uNext - u)
  nlinarith

private theorem vrStep_lyap_contract {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F)) (hG : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b : EuclideanSpace ℝ (Fin d)) (st : VRState d) :
    let z := shiftedZero (meanOp F) G lam b 0
    ∫ s, vrLyap F L lam z (vrStepUpdate F G L lam b st s) ∂vrStepMeasure n ≤
      (1 - vrTheta n L lam) * vrLyap F L lam z st := by
  dsimp only
  set z := shiftedZero (meanOp F) G lam b 0
  set p := vrProb n
  set η := vrStep n L
  set F' := vrEffOp F
  set δ := vrDelta n L lam
  set cB := vrCB n L lam
  set cA := vrCA n L lam
  set θ := vrTheta n L lam
  have hn' : 0 < vrEffN n := vrEffN_pos n
  have hp0 : 0 < p := vrProb_pos n
  have hp_half : p ≤ 1 / 2 := vrProb_le_half n
  have h1p : 0 < 1 - p := by linarith
  have hη : 0 < η := vrStep_pos hL
  have hθ0 : 0 < θ := vrTheta_pos hL hlam
  have hθ_p6 : θ ≤ p / 6 := vrTheta_le_prob_div_six hL hlam
  have hθ_hl : θ ≤ (1 / 2 : ℝ) * (η * lam) := vrTheta_le_half_eta_lam hL hlam
  have hprob_u : IsProbabilityMeasure (unifFinMeasure (vrEffN n)) :=
    isProbabilityMeasure_unifFinMeasure hn'
  have hprob_b : IsProbabilityMeasure (bernMeasure p) :=
    isProbabilityMeasure_bernMeasure hp0.le (by linarith)
  have hprob_s : IsProbabilityMeasure (vrStepMeasure n) :=
    isProbabilityMeasure_vrStepMeasure n
  -- Peel the product integral into outer uniform index and inner Bernoulli refresh
  have hpeel : ∫ s, vrLyap F L lam z (vrStepUpdate F G L lam b st s) ∂vrStepMeasure n =
      ∫ i, (∫ c, vrLyap F L lam z (vrStepUpdate F G L lam b st (i, c)) ∂bernMeasure p)
        ∂unifFinMeasure (vrEffN n) := by
    rw [vrStepMeasure_def]
    exact integral_prod (fun s : VRStepSample n ↦
      vrLyap F L lam z (vrStepUpdate F G L lam b st s)) Integrable.of_finite
  rw [hpeel]
  -- Evaluate the inner Bernoulli expectation and bound pointwise in `i`
  have hinner : ∀ i : Fin (vrEffN n),
      ∫ c, vrLyap F L lam z (vrStepUpdate F G L lam b st (i, c)) ∂bernMeasure p ≤
        (1 - p) * ‖st.1 - z‖ ^ 2 + (p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2 -
        2 * η * ⟪F' i st.1 - F' i st.2.2, st.1 - z⟫ +
        (η ^ 2 / (1 - p)) * ‖F' i st.1 - F' i st.2.2‖ ^ 2 := by
    intro i
    rw [integral_bernMeasure hp0.le (by linarith)]
    simp only [smul_eq_mul]
    set uNext := (vrStepUpdate F G L lam b st (i, false)).1
    have ht1 : (vrStepUpdate F G L lam b st (i, true)).1 = uNext := by
      simp [uNext, vrStepUpdate_def]
    have ht21 : (vrStepUpdate F G L lam b st (i, true)).2.1 = uNext := by
      simp [uNext, vrStepUpdate_def]
    have ht22 : (vrStepUpdate F G L lam b st (i, true)).2.2 = st.2.1 := by
      simp [vrStepUpdate_def]
    have hf21 : (vrStepUpdate F G L lam b st (i, false)).2.1 = st.2.1 := by
      simp [vrStepUpdate_def]
    have hf22 : (vrStepUpdate F G L lam b st (i, false)).2.2 = st.2.1 := by
      simp [vrStepUpdate_def]
    have hlhs : p * vrLyap F L lam z (vrStepUpdate F G L lam b st (i, true)) +
        (1 - p) * vrLyap F L lam z (vrStepUpdate F G L lam b st (i, false)) =
        ((1 + 2 * η * lam) * ‖uNext - z‖ ^ 2 -
          2 * η * ⟪meanOp F uNext - meanOp F st.2.1, uNext - z⟫ +
          p * ‖uNext - st.2.1‖ ^ 2) + cB * (1 - p) * ‖st.2.1 - z‖ ^ 2 := by
      simp only [vrLyap, ht1, ht21, ht22, hf21, hf22]
      have hca_eq : cA + cB * p = 1 + 2 * η * lam := by
        simp only [cA, vrCA, cB, η, p]; ring
      change p * (cA * ‖uNext - z‖ ^ 2 + cB * ‖uNext - z‖ ^ 2 -
          2 * η * ⟪meanOp F uNext - meanOp F st.2.1, uNext - z⟫ + p * ‖uNext - st.2.1‖ ^ 2) +
        (1 - p) * (cA * ‖uNext - z‖ ^ 2 + cB * ‖st.2.1 - z‖ ^ 2 -
          2 * η * ⟪meanOp F uNext - meanOp F st.2.1, uNext - z⟫ + p * ‖uNext - st.2.1‖ ^ 2) = _
      nlinarith [hca_eq]
    rw [hlhs]
    have hdet := vrStep_det_ineq hn hL hlam hF_mono hG hF_msl b st i
    dsimp only at hdet
    linarith
  have hint_le := integral_mono (μ := unifFinMeasure (vrEffN n))
    Integrable.of_finite Integrable.of_finite hinner
  -- Evaluate the outer uniform average over `i : Fin (vrEffN n)`
  have houter :
      ∫ i, ((1 - p) * ‖st.1 - z‖ ^ 2 + (p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2 -
          2 * η * ⟪F' i st.1 - F' i st.2.2, st.1 - z⟫ +
          (η ^ 2 / (1 - p)) * ‖F' i st.1 - F' i st.2.2‖ ^ 2) ∂unifFinMeasure (vrEffN n) ≤
        (1 - p) * ‖st.1 - z‖ ^ 2 + (p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2 -
        2 * η * ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫ +
        (p / 4) * ‖st.1 - st.2.2‖ ^ 2 := by
    rw [integral_unifFinMeasure hn']
    simp only [smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hn'_pos : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast hn'
    have hmean_ip : ((vrEffN n : ℝ)⁻¹) * ∑ i : Fin (vrEffN n),
        ⟪F' i st.1 - F' i st.2.2, st.1 - z⟫ =
        ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫ := by
      rw [← meanOp_vrEffOp hn F]
      simp only [meanOp_apply, ← smul_sub, ← Finset.sum_sub_distrib,
        inner_smul_left, RCLike.conj_to_real, sum_inner]
      rfl
    have hmsl' := (isMeanSquareLipschitz_iff.1 (isMeanSquareLipschitz_vrEffOp hn hF_msl))
      st.1 st.2.2
    have hcoeff : (η ^ 2 / (1 - p)) * (L ^ 2 * ‖st.1 - st.2.2‖ ^ 2) =
        (p / 4) * ‖st.1 - st.2.2‖ ^ 2 := by
      have h1 : η ^ 2 / (1 - p) * L ^ 2 = p / 4 := vrStep_sq_div_one_sub_mul_L_sq (n := n) hL
      calc (η ^ 2 / (1 - p)) * (L ^ 2 * ‖st.1 - st.2.2‖ ^ 2)
          = (η ^ 2 / (1 - p) * L ^ 2) * ‖st.1 - st.2.2‖ ^ 2 := by ring
        _ = (p / 4) * ‖st.1 - st.2.2‖ ^ 2 := by rw [h1]
    have hmsl_scaled : (η ^ 2 / (1 - p)) * (((vrEffN n : ℝ)⁻¹) *
        ∑ i : Fin (vrEffN n), ‖F' i st.1 - F' i st.2.2‖ ^ 2) ≤
        (p / 4) * ‖st.1 - st.2.2‖ ^ 2 := by
      have hnonneg : 0 ≤ η ^ 2 / (1 - p) := by positivity
      calc (η ^ 2 / (1 - p)) * (((vrEffN n : ℝ)⁻¹) *
              ∑ i : Fin (vrEffN n), ‖F' i st.1 - F' i st.2.2‖ ^ 2)
          ≤ (η ^ 2 / (1 - p)) * (L ^ 2 * ‖st.1 - st.2.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmsl' hnonneg
        _ = (p / 4) * ‖st.1 - st.2.2‖ ^ 2 := hcoeff
    have hconst : ∀ c : ℝ, (vrEffN n : ℝ)⁻¹ * ((vrEffN n : ℝ) * c) = c := fun c ↦ by
      field_simp [hn'_pos.ne']
    have hrew : (vrEffN n : ℝ)⁻¹ *
        ((vrEffN n : ℝ) * ((1 - p) * ‖st.1 - z‖ ^ 2) +
          (vrEffN n : ℝ) * ((p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2) -
          2 * η * ∑ i : Fin (vrEffN n), ⟪F' i st.1 - F' i st.2.2, st.1 - z⟫ +
          η ^ 2 / (1 - p) * ∑ i : Fin (vrEffN n), ‖F' i st.1 - F' i st.2.2‖ ^ 2) =
        (1 - p) * ‖st.1 - z‖ ^ 2 + (p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2 -
          2 * η * ((vrEffN n : ℝ)⁻¹ * ∑ i : Fin (vrEffN n),
            ⟪F' i st.1 - F' i st.2.2, st.1 - z⟫) +
          (η ^ 2 / (1 - p)) * ((vrEffN n : ℝ)⁻¹ *
            ∑ i : Fin (vrEffN n), ‖F' i st.1 - F' i st.2.2‖ ^ 2) := by
      have h1 := hconst ((1 - p) * ‖st.1 - z‖ ^ 2)
      have h2 := hconst ((p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2)
      ring_nf at h1 h2 ⊢
      linarith
    rw [hrew, hmean_ip]
    linarith
  -- Bound the cross term `-2 η C` via Cauchy-Schwarz and Lipschitzness of `meanOp F`
  have hC_bound : -(2 * η * ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫) ≤
      (1 / 2 : ℝ) * ‖st.1 - z‖ ^ 2 + (p / 2) * ‖st.1 - st.2.2‖ ^ 2 := by
    have hcs : |⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫| ≤
        ‖meanOp F st.1 - meanOp F st.2.2‖ * ‖st.1 - z‖ := abs_real_inner_le_norm _ _
    have hlip : ‖meanOp F st.1 - meanOp F st.2.2‖ ≤ L * ‖st.1 - st.2.2‖ :=
      norm_meanOp_sub_le hn hL.le hF_msl st.1 st.2.2
    have hneg : -⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫ ≤
        L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖ := by
      have h1 := neg_le_abs ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫
      have h2 := mul_le_mul_of_nonneg_right hlip (norm_nonneg (st.1 - z))
      linarith
    have hsq_eta : 2 * η ^ 2 * L ^ 2 ≤ p / 2 := by
      have h1 : η ^ 2 * L ^ 2 = p * (1 - p) / 4 := vrStep_sq_mul_L_sq (n := n) hL
      have h2 : p * (1 - p) ≤ p := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 - p ≤ 1) hp0.le
        linarith
      linarith
    have hyoung : 2 * η * (L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖) ≤
        (1 / 2 : ℝ) * ‖st.1 - z‖ ^ 2 + 2 * η ^ 2 * L ^ 2 * ‖st.1 - st.2.2‖ ^ 2 := by
      have hsq0 : 0 ≤ (‖st.1 - z‖ - 2 * η * L * ‖st.1 - st.2.2‖) ^ 2 := sq_nonneg _
      have hexp : (‖st.1 - z‖ - 2 * η * L * ‖st.1 - st.2.2‖) ^ 2 =
          ‖st.1 - z‖ ^ 2 - 4 * η * (L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖) +
            4 * η ^ 2 * L ^ 2 * ‖st.1 - st.2.2‖ ^ 2 := by ring
      linarith
    have hneg2 : -(2 * η * ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫) ≤
        2 * η * (L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖) := by
      have := mul_le_mul_of_nonneg_left hneg (by positivity : (0 : ℝ) ≤ 2 * η)
      linarith
    have hmulE : 2 * η ^ 2 * L ^ 2 * ‖st.1 - st.2.2‖ ^ 2 ≤ (p / 2) * ‖st.1 - st.2.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq_eta (sq_nonneg _)
    linarith
  -- Check the three Lyapunov coefficient inequalities
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_p : δ * p ≤ η * lam := by
    have hle : δ ≤ η * lam / p := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle hp0.le
    rwa [div_mul_cancel₀ _ hp0.ne'] at this
  have hθ_12 : θ ≤ 1 / 12 := by linarith
  have hcoeff_E : p / 4 + θ * (p / 2) ≤ (1 - θ) * p := by
    have h1 : θ * p ≤ (1 / 12 : ℝ) * p := mul_le_mul_of_nonneg_right hθ_12 hp0.le
    linarith
  have hcoeff_B : p + cB * (1 - p) ≤ (1 - θ) * cB := by
    have hcB_def : cB = 1 + δ := rfl
    have hθ_δp : θ * (5 / 4 : ℝ) ≤ δ * p := by
      have h1 : θ * (5 / 4 : ℝ) ≤ (1 / 4 : ℝ) * p := by linarith
      have h2 : θ * (5 / 4 : ℝ) ≤ η * lam := by linarith
      have hmin : δ * p = min ((1 / 4 : ℝ) * p) (η * lam) := by
        simp only [δ, vrDelta, min_mul_of_nonneg _ _ hp0.le]
        rw [div_mul_cancel₀ _ hp0.ne']
      rw [hmin]
      exact le_min h1 h2
    have hθ_cB : θ * cB ≤ θ * (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith : cB ≤ 5 / 4) hθ0.le
    have hrewB : (1 - θ) * cB - (p + cB * (1 - p)) = δ * p - θ * cB := by
      rw [hcB_def]; ring
    linarith
  have hcoeff_A : (1 - p) + θ * (1 / 2 : ℝ) ≤ (1 - θ) * cA := by
    have hcA_def : cA = 1 + 2 * η * lam - (1 + δ) * p := rfl
    have hcA_lb : 1 - p + η * lam ≤ cA := by
      have : cA - (1 - p) = 2 * η * lam - δ * p := by rw [hcA_def]; ring
      linarith
    have hcA_ub : cA ≤ 1 + 2 * η * lam := by
      have hpos : 0 ≤ (1 + δ) * p := mul_nonneg (by linarith) hp0.le
      linarith
    have hθ_prod : θ * (cA + 1 / 2) ≤ η * lam := by
      have h1 : θ * (cA + 1 / 2) ≤ θ * (3 / 2 + 2 * η * lam) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ0.le
      have h2 : θ * (3 / 2 + 2 * η * lam) = (3 / 2 : ℝ) * θ + 2 * θ * (η * lam) := by ring
      have h3 : 2 * θ * (η * lam) ≤ (1 / 6 : ℝ) * (η * lam) :=
        mul_le_mul_of_nonneg_right (by linarith : 2 * θ ≤ 1 / 6) (mul_pos hη hlam).le
      linarith
    have hrewA : (1 - θ) * cA - ((1 - p) + θ * (1 / 2 : ℝ)) =
        (cA - (1 - p)) - θ * (cA + 1 / 2) := by ring
    linarith
  -- Assemble the one-step Lyapunov contraction
  have hcomb :
      (1 - p) * ‖st.1 - z‖ ^ 2 + (p + cB * (1 - p)) * ‖st.2.1 - z‖ ^ 2 -
          2 * η * ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫ +
          (p / 4) * ‖st.1 - st.2.2‖ ^ 2 ≤
        (1 - θ) * vrLyap F L lam z st := by
    simp only [vrLyap]
    have hθC := mul_le_mul_of_nonneg_left hC_bound hθ0.le
    have hA_mul := mul_le_mul_of_nonneg_right hcoeff_A (sq_nonneg ‖st.1 - z‖)
    have hB_mul := mul_le_mul_of_nonneg_right hcoeff_B (sq_nonneg ‖st.2.1 - z‖)
    have hE_mul := mul_le_mul_of_nonneg_right hcoeff_E (sq_nonneg ‖st.1 - st.2.2‖)
    linarith
  exact hint_le.trans (houter.trans hcomb)

private theorem vrRun_lyap_le {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F)) (hG : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b a : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ,
      let z := shiftedZero (meanOp F) G lam b 0
      ∫ ω, vrLyap F L lam z (vrRun F G L lam b a k ω)
          ∂finStepMeasure (vrStepMeasure n) k ≤
        (1 - vrTheta n L lam) ^ k * vrLyap F L lam z (a, a, a)
  | 0 => by
    dsimp only
    rw [integral_finStepMeasure_zero, pow_zero, one_mul]
    exact le_rfl
  | k + 1 => by
    dsimp only
    have hprob_s : IsProbabilityMeasure (vrStepMeasure n) :=
      isProbabilityMeasure_vrStepMeasure n
    have hprob_k : IsProbabilityMeasure (finStepMeasure (vrStepMeasure n) k) :=
      isProbabilityMeasure_finStepMeasure (vrStepMeasure n) k
    rw [integral_finStepMeasure_succ]
    have hstep : ∀ h : FinStep (VRStepSample n) k,
        ∫ s, vrLyap F L lam (shiftedZero (meanOp F) G lam b 0)
            (vrRun F G L lam b a (k + 1) (h, s)) ∂vrStepMeasure n ≤
          (1 - vrTheta n L lam) *
            vrLyap F L lam (shiftedZero (meanOp F) G lam b 0) (vrRun F G L lam b a k h) := by
      intro h
      simp only [vrRun_succ]
      exact vrStep_lyap_contract hn hL hlam hF_mono hG hF_msl b (vrRun F G L lam b a k h)
    have hint := integral_mono (μ := finStepMeasure (vrStepMeasure n) k)
      Integrable.of_finite Integrable.of_finite hstep
    rw [integral_const_mul] at hint
    have h1θ : 0 ≤ 1 - vrTheta n L lam := by
      have := vrTheta_le_prob_div_six (n := n) hL hlam
      linarith [vrProb_le_half n]
    have ih := vrRun_lyap_le hn hL hlam hF_mono hG hF_msl b a k
    dsimp only at ih
    exact calc ∫ h, (∫ s, vrLyap F L lam (shiftedZero (meanOp F) G lam b 0)
              (vrRun F G L lam b a (k + 1) (h, s)) ∂vrStepMeasure n)
            ∂finStepMeasure (vrStepMeasure n) k
        ≤ (1 - vrTheta n L lam) *
            ∫ h, vrLyap F L lam (shiftedZero (meanOp F) G lam b 0) (vrRun F G L lam b a k h)
              ∂finStepMeasure (vrStepMeasure n) k := hint
      _ ≤ (1 - vrTheta n L lam) *
            ((1 - vrTheta n L lam) ^ k *
              vrLyap F L lam (shiftedZero (meanOp F) G lam b 0) (a, a, a)) :=
            mul_le_mul_of_nonneg_left ih h1θ
      _ = (1 - vrTheta n L lam) ^ (k + 1) *
            vrLyap F L lam (shiftedZero (meanOp F) G lam b 0) (a, a, a) := by
            rw [pow_succ']; ring

private theorem vrLyap_lower_bound {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_msl : IsMeanSquareLipschitz L F)
    (z : EuclideanSpace ℝ (Fin d)) (st : VRState d) :
    (vrCA n L lam - (1 - vrProb n) / 4) * ‖st.1 - z‖ ^ 2 ≤ vrLyap F L lam z st := by
  set p := vrProb n
  set η := vrStep n L
  have hp0 : 0 < p := vrProb_pos n
  have hη : 0 < η := vrStep_pos hL
  have hδ0 : 0 < vrDelta n L lam := lt_min (by norm_num) (by positivity)
  have hcB_pos : 0 < vrCB n L lam := by unfold vrCB; linarith
  have hcs : ⟪meanOp F st.1 - meanOp F st.2.2, st.1 - z⟫ ≤
      L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖ := by
    have h1 := real_inner_le_norm (meanOp F st.1 - meanOp F st.2.2) (st.1 - z)
    have h2 := norm_meanOp_sub_le hn hL.le hF_msl st.1 st.2.2
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (st.1 - z))
    linarith
  have hyoung : 2 * η * (L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖) ≤
      (η ^ 2 * L ^ 2 / p) * ‖st.1 - z‖ ^ 2 + p * ‖st.1 - st.2.2‖ ^ 2 := by
    have h0 : 0 ≤ p * ((η * L / p) * ‖st.1 - z‖ - ‖st.1 - st.2.2‖) ^ 2 :=
      mul_nonneg hp0.le (sq_nonneg _)
    have hsimp : p * ((η * L / p) * ‖st.1 - z‖ - ‖st.1 - st.2.2‖) ^ 2 =
        (η ^ 2 * L ^ 2 / p) * ‖st.1 - z‖ ^ 2 -
        2 * η * (L * ‖st.1 - st.2.2‖ * ‖st.1 - z‖) + p * ‖st.1 - st.2.2‖ ^ 2 := by
      field_simp [hp0.ne']
      ring
    linarith
  have hratio : η ^ 2 * L ^ 2 / p = (1 - p) / 4 := by
    have h1 : η ^ 2 * L ^ 2 = p * (1 - p) / 4 := vrStep_sq_mul_L_sq (n := n) hL
    rw [h1]
    field_simp [hp0.ne']
  rw [hratio] at hyoung
  unfold vrLyap
  nlinarith [sq_nonneg ‖st.2.1 - z‖]

private theorem vrLyap_init {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L lam : ℝ) (z a : EuclideanSpace ℝ (Fin d)) :
    vrLyap F L lam z (a, a, a) = (vrCA n L lam + vrCB n L lam) * ‖a - z‖ ^ 2 := by
  unfold vrLyap
  simp only [sub_self, inner_zero_left, norm_zero, sq, mul_zero, sub_zero, add_zero]
  ring

private theorem vr_exp_factor_le {n : ℕ} {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    9 * (1 - vrTheta n L lam) ^ vrSteps n L lam ≤ 1 / 16 := by
  set θ := vrTheta n L lam
  set M := vrSteps n L lam
  have hθ0 : 0 < θ := vrTheta_pos hL hlam
  have h1θ : 0 ≤ 1 - θ := by
    have := vrTheta_le_prob_div_six (n := n) hL hlam
    linarith [vrProb_le_half n]
  have hpow : (1 - θ) ^ M ≤ Real.exp (-(θ * (M : ℝ))) := by
    have h1 : 1 - θ ≤ Real.exp (-θ) := by
      have := Real.add_one_le_exp (-θ)
      linarith
    calc (1 - θ) ^ M ≤ (Real.exp (-θ)) ^ M := pow_le_pow_left₀ h1θ h1 M
      _ = Real.exp ((M : ℝ) * (-θ)) := (Real.exp_nat_mul (-θ) M).symm
      _ = Real.exp (-(θ * (M : ℝ))) := by ring_nf
  have hlog96 : 2 * Real.log (4 * Real.sqrt 6) = Real.log 96 := by
    have hsq : (4 * Real.sqrt 6) ^ 2 = (96 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← hsq, Real.log_pow]
    norm_num
  have hceil : 14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) *
      Real.log (4 * Real.sqrt 6) ≤ (M : ℝ) := by
    change _ ≤ (vrSteps n L lam : ℝ)
    rw [vrSteps_def]
    exact Nat.le_ceil _
  have hθM : (7 / 6 : ℝ) * Real.log 96 ≤ θ * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hθ0.le
    set D := (vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam
    have hden_pos : 0 < D := by
      have hn' : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
      positivity
    have hsimp : θ * (14 * D * Real.log (4 * Real.sqrt 6)) = (7 / 6 : ℝ) * Real.log 96 := by
      have hθ_eq : θ = (6 * D)⁻¹ := rfl
      rw [hθ_eq]
      have h1 : (6 * D)⁻¹ * (14 * D * Real.log (4 * Real.sqrt 6)) =
          (7 / 6 : ℝ) * (2 * Real.log (4 * Real.sqrt 6)) := by
        field_simp [hden_pos.ne']
        ring
      rw [h1, hlog96]
    linarith
  have hlog144 : Real.log 144 ≤ (7 / 6 : ℝ) * Real.log 96 := by
    have hpow_le : (144 : ℝ) ^ 6 ≤ (96 : ℝ) ^ 7 := by norm_num
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < 144 ^ 6) hpow_le
    rw [Real.log_pow, Real.log_pow] at hlog_le
    norm_num at hlog_le
    linarith
  have hexp_le : Real.exp (-(θ * (M : ℝ))) ≤ 1 / 144 := by
    rw [Real.exp_neg]
    have h144 : (144 : ℝ) ≤ Real.exp (θ * (M : ℝ)) := by
      calc (144 : ℝ) = Real.exp (Real.log 144) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (θ * (M : ℝ)) := Real.exp_le_exp.2 (hlog144.trans hθM)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 144) h144
    simpa [one_div] using hinv
  linarith

/-! ### Main contraction, complexity, and span theorems -/

/-- Fixed-factor $L^2$ contraction of `VRContract`: for any `n ≥ 1`, `L, λ > 0`, monotone mean
`F`, maximally monotone `G`, and mean-square `L`-Lipschitz components `Fᵢ`,
`E‖VRContract(a) - z‖² ≤ (1/16) ‖a - z‖²`, where `z` is the unique zero of `F + B_{λ, b}`. -/
theorem vrContract_contraction {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam)
    (hF_mono : IsMonotoneOperator (meanOp F)) (hG : IsMaximalMonotone G)
    (hF_msl : IsMeanSquareLipschitz L F)
    (b a : EuclideanSpace ℝ (Fin d)) :
    let z := shiftedZero (meanOp F) G lam b 0
    ∫ ω, ‖vrContract F G L lam b a ω - z‖ ^ 2 ∂vrMeasure n L lam ≤
      (1 / 16 : ℝ) * ‖a - z‖ ^ 2 := by
  dsimp only
  set z := shiftedZero (meanOp F) G lam b 0
  set p := vrProb n
  set η := vrStep n L
  set δ := vrDelta n L lam
  set cA := vrCA n L lam
  set cB := vrCB n L lam
  set α := cA - (1 - p) / 4
  have hp0 : 0 < p := vrProb_pos n
  have hp_half : p ≤ 1 / 2 := vrProb_le_half n
  have hη : 0 < η := vrStep_pos hL
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
  have hα_lb : (1 / 4 : ℝ) + 2 * η * lam ≤ α := by
    have h1 : α = 3 / 4 - (3 / 4 + δ) * p + 2 * η * lam := by
      simp only [α, cA, vrCA, vrCB, δ, p, η]; ring
    nlinarith
  have hα_pos : 0 < α := by nlinarith [mul_pos hη hlam]
  have hratio : cA + cB ≤ 9 * α := by
    have h1 : cA + cB = 1 + 2 * η * lam + (1 + δ) * (1 - p) := by
      simp only [cA, vrCA, cB, vrCB, δ, p, η]; ring
    nlinarith [mul_pos hη hlam]
  have hprob : IsProbabilityMeasure (vrMeasure n L lam) :=
    isProbabilityMeasure_vrMeasure n L lam
  have hlb_int : α * ∫ ω, ‖vrContract F G L lam b a ω - z‖ ^ 2 ∂vrMeasure n L lam ≤
      ∫ ω, vrLyap F L lam z (vrRun F G L lam b a (vrSteps n L lam) ω) ∂vrMeasure n L lam := by
    rw [← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    rw [vrContract_apply]
    exact vrLyap_lower_bound hn hL hlam hF_msl z (vrRun F G L lam b a (vrSteps n L lam) ω)
  have hlyap_run := vrRun_lyap_le hn hL hlam hF_mono hG hF_msl b a (vrSteps n L lam)
  dsimp only at hlyap_run
  rw [← vrMeasure_def, vrLyap_init] at hlyap_run
  have h1θ_nn : 0 ≤ (1 - vrTheta n L lam) ^ vrSteps n L lam := by
    refine pow_nonneg ?_ _
    have := vrTheta_le_prob_div_six (n := n) hL hlam
    linarith
  have hinit_le : (1 - vrTheta n L lam) ^ vrSteps n L lam * ((cA + cB) * ‖a - z‖ ^ 2) ≤
      α * ((9 * (1 - vrTheta n L lam) ^ vrSteps n L lam) * ‖a - z‖ ^ 2) := by
    have h1 : (cA + cB) * ‖a - z‖ ^ 2 ≤ (9 * α) * ‖a - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 h1θ_nn
    linarith
  have hexp := vr_exp_factor_le (n := n) hL hlam
  have hfinal : α * ∫ ω, ‖vrContract F G L lam b a ω - z‖ ^ 2 ∂vrMeasure n L lam ≤
      α * ((1 / 16 : ℝ) * ‖a - z‖ ^ 2) := by
    calc α * ∫ ω, ‖vrContract F G L lam b a ω - z‖ ^ 2 ∂vrMeasure n L lam
        ≤ ∫ ω, vrLyap F L lam z (vrRun F G L lam b a (vrSteps n L lam) ω)
            ∂vrMeasure n L lam := hlb_int
      _ ≤ (1 - vrTheta n L lam) ^ vrSteps n L lam * ((cA + cB) * ‖a - z‖ ^ 2) := hlyap_run
      _ ≤ α * ((9 * (1 - vrTheta n L lam) ^ vrSteps n L lam) * ‖a - z‖ ^ 2) := hinit_le
      _ ≤ α * ((1 / 16 : ℝ) * ‖a - z‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hα_pos.le
        exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  exact le_of_mul_le_mul_left hfinal hα_pos

/-- Explicit upper bound on the iteration count `vrSteps n L lam`. -/
theorem vrSteps_le {n : ℕ} {L lam : ℝ} (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam) :
    (vrSteps n L lam : ℝ) ≤ 100 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX_ge_one : (1 : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ) * L / lam := by
    have : 0 ≤ Real.sqrt (n : ℝ) * L / lam := by positivity
    linarith
  have heff_le : (vrEffN n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast vrEffN_le_two_mul hn
  have hsqrt_le : Real.sqrt (vrEffN n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (vrEffN n : ℝ)
        ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt heff_le
      _ = Real.sqrt 2 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) (n : ℝ)
      _ ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsq2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
  have harg_le : (vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam ≤
      2 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by
    have hdiv : Real.sqrt (vrEffN n : ℝ) * L / lam ≤ 2 * (Real.sqrt (n : ℝ) * L / lam) := by
      have hmul := mul_le_mul_of_nonneg_right hsqrt_le (by positivity : (0 : ℝ) ≤ L / lam)
      rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc] at hmul
      simpa [mul_div_assoc] using hmul
    linarith
  have hlog_le : Real.log (4 * Real.sqrt 6) ≤ 7 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h96_le : (96 : ℝ) ≤ Real.exp 7 := by
      have hpow : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2e 7
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hlog96 : Real.log 96 ≤ 7 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 96) h96_le
      rwa [Real.log_exp] at this
    have hsq : (4 * Real.sqrt 6) ^ 2 = (96 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2log : 2 * Real.log (4 * Real.sqrt 6) = Real.log 96 := by
      rw [← hsq, Real.log_pow]
      norm_num
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * Real.sqrt 6) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ Real.sqrt 6 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hinner_nn : 0 ≤ 14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) *
      Real.log (4 * Real.sqrt 6) := by
    have hn' : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
    positivity
  have hceil_lt : (vrSteps n L lam : ℝ) <
      14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) *
        Real.log (4 * Real.sqrt 6) + 1 := by
    rw [vrSteps_def]
    exact Nat.ceil_lt_add_one hinner_nn
  have hprod : 14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) *
      Real.log (4 * Real.sqrt 6) ≤
      98 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by
    have h1 : 14 * ((vrEffN n : ℝ) + Real.sqrt (vrEffN n : ℝ) * L / lam) ≤
        28 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by linarith
    have h2 : 0 ≤ 28 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by linarith
    nlinarith
  linarith

private theorem integral_vrCompCostRun (n : ℕ) :
    ∀ k : ℕ,
      ∫ ω, vrCompCostRun n k ω ∂finStepMeasure (vrStepMeasure n) k =
        (n : ℝ) + (k : ℝ) * (2 + vrProb n * (n : ℝ))
  | 0 => by
    rw [integral_finStepMeasure_zero]
    change (n : ℝ) = (n : ℝ) + (0 : ℕ) * (2 + vrProb n * (n : ℝ))
    simp
  | k + 1 => by
    have hprob_s : IsProbabilityMeasure (vrStepMeasure n) :=
      isProbabilityMeasure_vrStepMeasure n
    have hprob_k : IsProbabilityMeasure (finStepMeasure (vrStepMeasure n) k) :=
      isProbabilityMeasure_finStepMeasure (vrStepMeasure n) k
    have hprob_u : IsProbabilityMeasure (unifFinMeasure (vrEffN n)) :=
      isProbabilityMeasure_unifFinMeasure (vrEffN_pos n)
    have hprob_b : IsProbabilityMeasure (bernMeasure (vrProb n)) :=
      isProbabilityMeasure_bernMeasure (vrProb_pos n).le (by linarith [vrProb_le_half n])
    rw [integral_finStepMeasure_succ]
    have hstep_int : ∫ s : VRStepSample n, (2 + if s.2 then (n : ℝ) else 0) ∂vrStepMeasure n =
        2 + vrProb n * (n : ℝ) := by
      rw [vrStepMeasure_def, integral_prod _ Integrable.of_finite]
      have hinner :
          ∫ y : Bool, (2 + if y = true then (n : ℝ) else 0) ∂bernMeasure (vrProb n) =
            2 + vrProb n * (n : ℝ) := by
        rw [integral_bernMeasure (vrProb_pos n).le (by linarith [vrProb_le_half n])]
        simp only [smul_eq_mul, ite_true, Bool.false_eq_true, ite_false, add_zero]
        ring
      have hfun : (fun _ : Fin (vrEffN n) ↦
          ∫ y : Bool, (2 + if y = true then (n : ℝ) else 0) ∂bernMeasure (vrProb n)) =
          fun _ ↦ 2 + vrProb n * (n : ℝ) := funext fun _ ↦ hinner
      rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hinner_add : ∀ h : FinStep (VRStepSample n) k,
        ∫ s, vrCompCostRun n (k + 1) (h, s) ∂vrStepMeasure n =
          vrCompCostRun n k h + (2 + vrProb n * (n : ℝ)) := by
      intro h
      simp only [vrCompCostRun_succ]
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, one_mul, hstep_int]
    simp only [hinner_add]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_vrCompCostRun n k]
    push_cast
    ring

/-- Expected component oracle cost of `vrContract` is bounded by `1000 (n + √n L / λ)`. -/
theorem vrContract_expected_compCost_le {n : ℕ} {L lam : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam) :
    ∫ ω, vrCompCost n L lam ω ∂vrMeasure n L lam ≤
      1000 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by
  have hcost : ∫ ω, vrCompCost n L lam ω ∂vrMeasure n L lam =
      (n : ℝ) + (vrSteps n L lam : ℝ) * (2 + vrProb n * (n : ℝ)) := by
    simp only [vrCompCost_apply, vrMeasure_def]
    exact integral_vrCompCostRun n (vrSteps n L lam)
  rw [hcost]
  have hpn : vrProb n * (n : ℝ) ≤ 1 := by
    rw [vrProb_def]
    have hn'_pos : (0 : ℝ) < (vrEffN n : ℝ) := by exact_mod_cast vrEffN_pos n
    have hle : (n : ℝ) ≤ (vrEffN n : ℝ) := by exact_mod_cast le_vrEffN hn
    calc (vrEffN n : ℝ)⁻¹ * (n : ℝ)
        ≤ (vrEffN n : ℝ)⁻¹ * (vrEffN n : ℝ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hn'_pos.le)
      _ = 1 := inv_mul_cancel₀ hn'_pos.ne'
  have hM := vrSteps_le hn hL hlam
  have hM_nn : 0 ≤ (vrSteps n L lam : ℝ) := Nat.cast_nonneg _
  have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) * L / lam := by positivity
  nlinarith

/-- Resolvent oracle cost of `vrContract` is bounded by `500 (n + √n L / λ)`. -/
theorem vrContract_resCost_le {n : ℕ} {L lam : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hlam : 0 < lam) :
    vrResCost n L lam ≤ 500 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / lam) := by
  rw [vrResCost_def]
  have hM := vrSteps_le hn hL hlam
  have hX_nn : 0 ≤ (n : ℝ) + Real.sqrt (n : ℝ) * L / lam := by positivity
  linarith

private theorem resolvent_regOp_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η)
    (b v : H) :
    resolvent (regOp (fun _ : H ↦ ({0} : Set H)) lam b) η v =
      (1 + η * lam)⁻¹ • (v + η • b) := by
  have hG0 : IsMaximalMonotone (fun _ : H ↦ ({0} : Set H)) := by
    have hmono : IsMonotoneOperator (fun _ : H ↦ (0 : H)) := by
      rw [isMonotoneOperator_iff]
      intro _ _
      simp
    have hmax := isMaximalMonotone_ofFun_of_continuous hmono continuous_const
    have heq : ofFun (fun _ : H ↦ (0 : H)) = fun _ : H ↦ ({0} : Set H) := by
      ext x y
      simp [mem_ofFun_iff]
    rwa [heq] at hmax
  have hB : IsMaximalMonotone (regOp (fun _ : H ↦ ({0} : Set H)) lam b) :=
    isMaximalMonotone_regOp hG0 hlam b
  have hpos : 0 < 1 + η * lam := by nlinarith
  symm
  rw [hB.eq_resolvent_iff hη]
  set y := (1 + η * lam)⁻¹ • (v + η • b)
  refine ⟨lam • y - b, ?_, ?_⟩
  · rw [mem_regOp_iff]
    exact ⟨0, Set.mem_singleton 0, zero_add _⟩
  · have hscale : (1 + η * lam) • y = v + η • b := by
      simp only [y, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [smul_sub, smul_smul]
    have hrew : y + ((η * lam) • y - η • b) = (1 + η * lam) • y - η • b := by
      rw [add_smul, one_smul]
      abel
    rw [hrew, hscale, add_sub_cancel_right]

/-- Subspace invariance when `G = 0`: if a subspace `S` contains `a` and `b` and is closed under
each component `Fᵢ`, then every iterate of `vrRun` (and hence `vrContract`) remains in `S`. -/
theorem vrRun_mem_submodule_of_G_zero {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : 0 < L) (hlam : 0 < lam)
    (b a : EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ha : a ∈ S) (hb : b ∈ S)
    (hF : ∀ i x, x ∈ S → F i x ∈ S) :
    ∀ k (ω : FinStep (VRStepSample n) k),
      let st := vrRun F (fun _ ↦ {0}) L lam b a k ω
      st.1 ∈ S ∧ st.2.1 ∈ S ∧ st.2.2 ∈ S
  | 0, _ => ⟨ha, ha, ha⟩
  | k + 1, (h, s) => by
    dsimp only
    rcases vrRun_mem_submodule_of_G_zero hL hlam b a S ha hb hF k h with ⟨hu, hw, hwPrev⟩
    have hF' : ∀ i x, x ∈ S → vrEffOp F i x ∈ S := by
      intro i x hx
      by_cases h1 : n ≤ 1
      · by_cases h0 : 0 < n
        · rw [vrEffOp_apply_of_le_one h1 h0]
          exact hF ⟨0, h0⟩ x hx
        · unfold vrEffOp
          simp [h1, h0, S.zero_mem]
      · rw [vrEffOp_apply_of_not_le_one h1]
        exact hF _ x hx
    have hmean : ∀ x, x ∈ S → meanOp (vrEffOp F) x ∈ S := by
      intro x hx
      rw [meanOp_apply]
      exact S.smul_mem _ (S.sum_mem fun i _ ↦ hF' i x hx)
    simp only [vrRun_succ, vrStepUpdate_def]
    set st := vrRun F (fun _ ↦ {0}) L lam b a k h
    set v := (1 - vrProb n) • st.1 + vrProb n • st.2.1 -
      vrStep n L • (meanOp (vrEffOp F) st.2.1 - vrEffOp F s.1 st.2.2 + vrEffOp F s.1 st.1)
    have hv : v ∈ S := by
      refine S.sub_mem (S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hw)) ?_
      exact S.smul_mem _ (S.add_mem (S.sub_mem (hmean _ hw) (hF' s.1 _ hwPrev)) (hF' s.1 _ hu))
    have huNext : resolvent (regOp (fun _ ↦ {0}) lam b) (vrStep n L) v ∈ S := by
      rw [resolvent_regOp_zero_eq hlam.le (vrStep_pos hL)]
      exact S.smul_mem _ (S.add_mem hv (S.smul_mem _ hb))
    refine ⟨huNext, ?_, hw⟩
    split_ifs
    · exact huNext
    · exact hw

/-- Subspace invariance of `vrContract` when `G = 0`: if `S` contains `a` and `b` and is closed
under every component operator `Fᵢ`, then `vrContract` outputs a point in `S`. -/
theorem vrContract_mem_span_of_G_zero {n d : ℕ} {L lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : 0 < L) (hlam : 0 < lam)
    (b a : EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ha : a ∈ S) (hb : b ∈ S)
    (hF : ∀ i x, x ∈ S → F i x ∈ S)
    (ω : FinStep (VRStepSample n) (vrSteps n L lam)) :
    vrContract F (fun _ ↦ {0}) L lam b a ω ∈ S := by
  rw [vrContract_apply]
  exact (vrRun_mem_submodule_of_G_zero hL hlam b a S ha hb hF (vrSteps n L lam) ω).1

end

end Papers.arxiv_2610_05038

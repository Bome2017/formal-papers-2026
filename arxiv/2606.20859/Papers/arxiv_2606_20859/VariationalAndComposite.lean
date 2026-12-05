module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20859.ProductLegendreJumper

import Mathlib.Tactic.FinCases

/-!
# Variational Legendre Jumper and Composite Legendre Jumper

Formalizes Subsection 5.1 (`\label{sec:vlj}`, `\label{alg:VLJ}`) and Section 6
(`\label{sec:composite}`) of Hallberg Szabadváry (`arXiv:2606.20859v2`) under standard Lean
axioms:

1. **Variational Legendre Jumper (`\label{eq:consensus}`, `\label{eq:vlj-bet}`,
   `\label{alg:VLJ}`)**:
   Wealth-weighted marginal consensus parameters `vljConsensus`, predictability and range
   `vljConsensus ∈ [-1/2, 1/2]`, the decoupled sequential betting strategy `vljBettingStrategy`,
   and conformal test martingale validity (`isTestMartingale_vljMartingale`).
2. **Exact factorization for `|K| ≤ 2` (`Remark 2`, `main.tex` lines 579–581)**:
   `vljMartingale_eq_prod_sljMartingale_of_card_le_two`, showing that when `|K| ≤ 2` and
   `J ∈ (0, 1]`, `S_n = \prod_{k \in K} C_k^{(n)}` equals the product of the independent SLJ
   sub-jumpers.
3. **Composite Legendre Jumper (`\label{sec:composite}`, `main.tex` lines 600–607)**:
   `compositeRateGrid = {10⁻⁴, 10⁻³, 10⁻², 10⁻¹, 1}`, `compositeMartingale`,
   `compositeSLJ`, `compositePLJ`, `compositeVLJ`, martingale validity by convexity, the `J = 1`
   unit-martingale identity and `1/5` wealth floor for SLJ, VLJ, and `|K| ≤ 2` PLJ, plus a
   counterexample showing the `J = 1` unit-bet claim fails for PLJ when `K = {1, 2, 3}`.
4. **Joint non-vacuity**:
   Simultaneous instantiation of all five conformal test martingales (`SJ`, `SLJ`, `PLJ`, `VLJ`,
   `Composite`) on the canonical IID `Uniform([0, 1])` space `(ℕ → ℝ, natCoordFiltration,
   iidUniformMeasure)`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory intervalIntegral

namespace Papers.arxiv_2606_20859

/-! ### 1. Variational Legendre Jumper (`\label{sec:vlj}`, `\label{alg:VLJ}`) -/

/-- Wealth-weighted marginal consensus parameter
`\bar{\epsilon}_k = \sum_{\epsilon \in E} \epsilon \frac{C_{k, \epsilon}^{\mathrm{jump}}}{C_k}`
(`\label{eq:consensus}`, `\label{alg:VLJ}`). -/
@[expose] noncomputable def vljConsensus (k : ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    ℝ :=
  (∑ ε ∈ E, ε * jumperJumpWeights E J (jumperWeights E (sljBettingFun k) J p n) ε) /
    sljMartingale k E J p n

/-- Definitional expansion of `vljConsensus`. -/
theorem vljConsensus_def (k : ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    vljConsensus k E J p n =
      (∑ ε ∈ E, ε * jumperJumpWeights E J (jumperWeights E (sljBettingFun k) J p n) ε) /
        sljMartingale k E J p n :=
  rfl

/-- Predictability: `vljConsensus k E J p n` depends only on `p i` for `i < n`. -/
theorem vljConsensus_congr (k : ℕ) (E : Finset ℝ) (J : ℝ) {p₁ p₂ : ℕ → ℝ} {n : ℕ}
    (hp : ∀ i < n, p₁ i = p₂ i) :
    vljConsensus k E J p₁ n = vljConsensus k E J p₂ n := by
  simp only [vljConsensus_def, sljMartingale_apply,
    jumperWeights_congr E (sljBettingFun k) J hp,
    jumperMartingale_congr E (sljBettingFun k) J hp]

/-- Range bound `vljConsensus k stdGrid J p n ∈ [-1/2, 1/2]` whenever `k ≥ 1`, `J ∈ (0, 1]`,
and `p i ∈ [0, 1]` for all `i < n`. -/
theorem vljConsensus_mem_Icc_half {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    {p : ℕ → ℝ} {n : ℕ} (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    vljConsensus k stdGrid J p n ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hg : ∀ ε ∈ stdGrid, ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sljBettingFun k ε q :=
    fun _ hε _ hq ↦ (isBettingFunction_sljBettingFun_of_mem_stdGrid hk hε).nonneg hq
  have hsum_pos : 0 < sljMartingale k stdGrid J p n := (sljMartingale_pos hk hJ0 hJ1 hp).2
  have hw_nn : ∀ ε ∈ stdGrid,
      0 ≤ jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε := by
    intro ε hε
    simp only [jumperJumpWeights_apply]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hJ1)
      (jumperWeights_nonneg hg hJ0.le hJ1 hp hε)) ?_
    refine mul_nonneg (div_nonneg hJ0.le (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun e' he' ↦ jumperWeights_nonneg hg hJ0.le hJ1 hp he'
  have htot : ∑ ε ∈ stdGrid,
      jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε =
      sljMartingale k stdGrid J p n := by
    rw [sum_jumperJumpWeights stdGrid_nonempty, sljMartingale_apply, jumperMartingale_apply]
  rw [vljConsensus_def, Set.mem_Icc, le_div_iff₀ hsum_pos, div_le_iff₀ hsum_pos]
  constructor
  · calc
      (-1 / 2 : ℝ) * sljMartingale k stdGrid J p n
        = ∑ ε ∈ stdGrid, (-1 / 2 : ℝ) *
            jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε := by
          rw [← Finset.mul_sum, htot]
      _ ≤ ∑ ε ∈ stdGrid,
            ε * jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε := by
          refine Finset.sum_le_sum fun ε hε ↦ ?_
          have hεb := (stdGrid_subset_Icc_half (Finset.mem_coe.mpr hε)).1
          exact mul_le_mul_of_nonneg_right hεb (hw_nn ε hε)
  · calc
      ∑ ε ∈ stdGrid,
          ε * jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε
        ≤ ∑ ε ∈ stdGrid, (1 / 2 : ℝ) *
            jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε := by
          refine Finset.sum_le_sum fun ε hε ↦ ?_
          have hεb := (stdGrid_subset_Icc_half (Finset.mem_coe.mpr hε)).2
          exact mul_le_mul_of_nonneg_right hεb (hw_nn ε hε)
      _ = (1 / 2 : ℝ) * sljMartingale k stdGrid J p n := by
          rw [← Finset.mul_sum, htot]

/-- At jumping rate `J = 1`, the consensus parameter on `stdGrid` vanishes identically:
`vljConsensus k stdGrid 1 p n = 0`. -/
@[simp]
theorem vljConsensus_at_rate_one (k : ℕ) (p : ℕ → ℝ) (n : ℕ) :
    vljConsensus k stdGrid 1 p n = 0 := by
  simp only [vljConsensus_def, jumperJumpWeights_at_rate_one, ← Finset.sum_mul, sum_stdGrid]
  norm_num

/-- Prefix padding of a finite history `hist : Fin n → ℝ` to `ℕ → ℝ`. -/
def padHistory {n : ℕ} (hist : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then hist ⟨i, hi⟩ else 0

/-- Evaluation of `padHistory` at `i < n`. -/
@[simp]
theorem padHistory_of_lt {n : ℕ} (hist : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    padHistory hist i = hist ⟨i, hi⟩ := by
  simp [padHistory, hi]

/-- Sequential betting strategy induced by the Variational Legendre Jumper (`\label{eq:vlj-bet}`,
`\label{alg:VLJ}`). -/
@[expose] noncomputable def vljBettingStrategy (K : Finset ℕ) (E : Finset ℝ) (J : ℝ)
    (n : ℕ) (hist : Fin n → ℝ) (q : ℝ) : ℝ :=
  pljBettingFun K (fun k : ↥K ↦ vljConsensus k.1 E J (padHistory hist) n) q

/-- Definitional expansion of `vljBettingStrategy`. -/
theorem vljBettingStrategy_def (K : Finset ℕ) (E : Finset ℝ) (J : ℝ)
    (n : ℕ) (hist : Fin n → ℝ) (q : ℝ) :
    vljBettingStrategy K E J n hist q =
      pljBettingFun K (fun k : ↥K ↦ vljConsensus k.1 E J (padHistory hist) n) q :=
  rfl

/-- Variational Legendre Jumper martingale trajectory (`\label{alg:VLJ}`). -/
@[expose] noncomputable def vljMartingale (K : Finset ℕ) (E : Finset ℝ) (J : ℝ)
    (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  bettingTrajectory (vljBettingStrategy K E J) p n

/-- Initial value `S_0 = 1` of the Variational Legendre Jumper (`\label{alg:VLJ}`, line 523). -/
@[simp]
theorem vljMartingale_zero (K : Finset ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) :
    vljMartingale K E J p 0 = 1 :=
  rfl

/-- One-step update of the Variational Legendre Jumper (`\label{eq:vlj-bet}`, `\label{alg:VLJ}`,
line 531): `S_{n+1} = S_n \cdot f_{\bar{\boldsymbol{\epsilon}}_n}^K(p_n)`. -/
theorem vljMartingale_succ (K : Finset ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    vljMartingale K E J p (n + 1) =
      vljMartingale K E J p n * pljBettingFun K (fun k : ↥K ↦ vljConsensus k.1 E J p n) (p n) := by
  simp only [vljMartingale, bettingTrajectory_succ, vljBettingStrategy_def]
  congr 2
  ext k
  exact vljConsensus_congr k.1 E J fun i hi ↦ padHistory_of_lt _ hi

private lemma measurable_jumperWeights_hist (k : ℕ) (E : Finset ℝ) (J : ℝ) (n : ℕ) (m : ℕ)
    (hm : m ≤ n) (ε : ℝ) :
    Measurable (fun hist : Fin n → ℝ ↦
      jumperWeights E (sljBettingFun k) J (padHistory hist) m ε) := by
  induction m generalizing ε with
  | zero =>
    simp only [jumperWeights_zero, jumperInitWeights_apply]
    exact measurable_const
  | succ m ih =>
    simp only [jumperWeights_succ, jumperStepWeights_apply, jumperJumpWeights_apply]
    have hm_le : m ≤ n := Nat.le_of_lt hm
    have h1 : Measurable (fun hist : Fin n → ℝ ↦
        (1 - J) * jumperWeights E (sljBettingFun k) J (padHistory hist) m ε +
          (J / (E.card : ℝ)) *
            ∑ e' ∈ E, jumperWeights E (sljBettingFun k) J (padHistory hist) m e') :=
      (measurable_const.mul (ih hm_le ε)).add
        (measurable_const.mul (Finset.measurable_fun_sum E fun e' _ ↦ ih hm_le e'))
    have hpad : Measurable (fun hist : Fin n → ℝ ↦ padHistory hist m) := by
      have heq : (fun hist : Fin n → ℝ ↦ padHistory hist m) = fun hist ↦ hist ⟨m, hm⟩ := by
        ext hist
        exact padHistory_of_lt hist hm
      rw [heq]
      exact measurable_pi_apply (⟨m, hm⟩ : Fin n)
    have h2 : Measurable (fun hist : Fin n → ℝ ↦
        sljBettingFun k ε (padHistory hist m)) := by
      simp only [sljBettingFun_apply]
      exact measurable_const.add
        (measurable_const.mul ((measurable_paperShiftedLegendre k).comp hpad))
    exact h1.mul h2

private lemma measurable_vljConsensus_hist (k : ℕ) (E : Finset ℝ) (J : ℝ) (n : ℕ) :
    Measurable (fun hist : Fin n → ℝ ↦ vljConsensus k E J (padHistory hist) n) := by
  simp only [vljConsensus_def, sljMartingale_apply, jumperMartingale_apply, jumperJumpWeights_apply]
  have hnum : Measurable (fun hist : Fin n → ℝ ↦
      ∑ ε ∈ E, ε * ((1 - J) * jumperWeights E (sljBettingFun k) J (padHistory hist) n ε +
        (J / (E.card : ℝ)) *
          ∑ e' ∈ E, jumperWeights E (sljBettingFun k) J (padHistory hist) n e')) := by
    refine Finset.measurable_fun_sum E fun ε _ ↦ measurable_const.mul ?_
    exact (measurable_const.mul (measurable_jumperWeights_hist k E J n n le_rfl ε)).add
      (measurable_const.mul (Finset.measurable_fun_sum E fun e' _ ↦
        measurable_jumperWeights_hist k E J n n le_rfl e'))
  have hden : Measurable (fun hist : Fin n → ℝ ↦
      ∑ e ∈ E, jumperWeights E (sljBettingFun k) J (padHistory hist) n e) :=
    Finset.measurable_fun_sum E fun e _ ↦ measurable_jumperWeights_hist k E J n n le_rfl e
  exact hnum.div hden

/-- The Variational Legendre Jumper defines a valid sequential betting strategy for every
`K ⊆ {k ≥ 1}` and `J ∈ (0, 1]`. -/
theorem isSequentialBettingStrategy_vljBettingStrategy {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1) :
    IsSequentialBettingStrategy (vljBettingStrategy K stdGrid J) := by
  refine ⟨fun n ↦ ?_, fun n hist hh ↦ ?_⟩
  · change Measurable (fun z : (Fin n → ℝ) × ℝ ↦ vljBettingStrategy K stdGrid J n z.1 z.2)
    simp only [vljBettingStrategy_def, pljBettingFun_apply, pljRawProd_apply]
    have hnum : Measurable (fun z : (Fin n → ℝ) × ℝ ↦
        ∏ k ∈ K, sljBettingFun k
          (extendOn K (fun j : ↥K ↦ vljConsensus j.1 stdGrid J (padHistory z.1) n) k) z.2) := by
      refine Finset.measurable_prod K fun k hk ↦ ?_
      simp only [sljBettingFun_apply, extendOn_of_mem _ hk]
      exact measurable_const.add
        (((measurable_vljConsensus_hist k stdGrid J n).comp measurable_fst).mul
          ((measurable_paperShiftedLegendre k).comp measurable_snd))
    have hden : Measurable (fun z : (Fin n → ℝ) × ℝ ↦
        pljNormConst K
          (extendOn K (fun j : ↥K ↦ vljConsensus j.1 stdGrid J (padHistory z.1) n))) := by
      have heq : (fun z : (Fin n → ℝ) × ℝ ↦
          pljNormConst K
            (extendOn K (fun j : ↥K ↦ vljConsensus j.1 stdGrid J (padHistory z.1) n))) =
          fun z : (Fin n → ℝ) × ℝ ↦
            1 + ∑ S ∈ K.powerset with 3 ≤ S.card, gauntSubsetCoeff S *
              ∏ k ∈ S, extendOn K
                (fun j : ↥K ↦ vljConsensus j.1 stdGrid J (padHistory z.1) n) k := by
        ext z
        exact pljNormConst_eq_one_add_sum K hK _
      rw [heq]
      refine measurable_const.add (Finset.measurable_fun_sum _ fun S hS ↦ measurable_const.mul ?_)
      refine Finset.measurable_prod S fun k hk ↦ ?_
      have hkK : k ∈ K := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hk
      simp only [extendOn_of_mem _ hkK]
      exact (measurable_vljConsensus_hist k stdGrid J n).comp measurable_fst
    exact hnum.div hden
  · refine isBettingFunction_pljBettingFun hK fun k ↦ ?_
    have hpad_mem : ∀ i < n, padHistory hist i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi
      rw [padHistory_of_lt hist hi]
      exact hh ⟨i, hi⟩
    have hc := vljConsensus_mem_Icc_half (hK k.1 k.2) hJ0 hJ1 hpad_mem
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- Under `IsIIDUniformUnit`, the Variational Legendre Jumper (`\label{alg:VLJ}`) is a
conformal test martingale for every `K ⊆ {k ≥ 1}` and `J ∈ (0, 1]`. -/
theorem isTestMartingale_vljMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ vljMartingale K stdGrid J (fun i ↦ X i ω) n) ℱ P :=
  isTestMartingale_bettingMartingale hX (isSequentialBettingStrategy_vljBettingStrategy hK hJ0 hJ1)

/-! ### 2. Remark 2: Exact factorization for `|K| ≤ 2` (`main.tex` lines 579–581) -/

private lemma sljMartingale_succ_eq_mul_consensus {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJ0 : 0 < J)
    (hJ1 : J ≤ 1) {p : ℕ → ℝ} {n : ℕ} (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    sljMartingale k stdGrid J p (n + 1) =
      sljMartingale k stdGrid J p n *
        (1 + vljConsensus k stdGrid J p n * paperShiftedLegendre k (p n)) := by
  have hpos : 0 < sljMartingale k stdGrid J p n := (sljMartingale_pos hk hJ0 hJ1 hp).2
  have htot : ∑ ε ∈ stdGrid,
      jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε =
      sljMartingale k stdGrid J p n := by
    rw [sum_jumperJumpWeights stdGrid_nonempty, sljMartingale_apply, jumperMartingale_apply]
  have hstep : sljMartingale k stdGrid J p (n + 1) =
      (∑ ε ∈ stdGrid,
        jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε) +
        (∑ ε ∈ stdGrid,
          ε * jumperJumpWeights stdGrid J (jumperWeights stdGrid (sljBettingFun k) J p n) ε) *
          paperShiftedLegendre k (p n) := by
    simp only [sljMartingale_apply, jumperMartingale_apply, jumperWeights_succ,
      jumperStepWeights_apply, sljBettingFun_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hstep, htot, vljConsensus_def]
  field_simp [hpos.ne']

/-- Remark 2 (`main.tex` lines 579–581): when `|K| ≤ 2`, `Z(\bar{\boldsymbol{\epsilon}}) = 1`
and the Variational Legendre Jumper equals the exact product of the independent Simple Legendre
Jumper martingales: `S_n = \prod_{k \in K} C_k^{(n)}`. -/
theorem vljMartingale_eq_prod_sljMartingale_of_card_le_two {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    (hcard : K.card ≤ 2) {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    {p : ℕ → ℝ} {n : ℕ} (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    vljMartingale K stdGrid J p n = ∏ k ∈ K, sljMartingale k stdGrid J p n := by
  induction n with
  | zero =>
    simp only [vljMartingale_zero, sljMartingale_apply,
      jumperMartingale_zero stdGrid_nonempty, Finset.prod_const_one]
  | succ n ih =>
    have hp_prev : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ hp i (Nat.lt_succ_of_lt hi)
    rw [vljMartingale_succ, ih hp_prev, pljBettingFun_apply,
      pljNormConst_eq_one_of_card_le_two hK hcard _, div_one, pljRawProd_apply,
      ← Finset.prod_coe_sort K (fun k ↦ sljBettingFun k (extendOn K
        (fun j : ↥K ↦ vljConsensus j.1 stdGrid J p n) k) (p n)),
      ← Finset.prod_coe_sort K (fun k ↦ sljMartingale k stdGrid J p n),
      ← Finset.prod_coe_sort K (fun k ↦ sljMartingale k stdGrid J p (n + 1)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [extendOn_of_mem _ k.2, sljBettingFun_apply,
      sljMartingale_succ_eq_mul_consensus (hK k.1 k.2) hJ0 hJ1 hp_prev]

/-! ### 3. Composite Legendre Jumper (`\label{sec:composite}`) and Section 6 note -/

/-- Standard five-point jumping-rate grid `\{10^{-4}, 10^{-3}, 10^{-2}, 10^{-1}, 1\}`
(`main.tex` line 601). -/
@[expose] noncomputable def compositeRateGrid : Finset ℝ :=
  Finset.univ.map ⟨![1 / 10000, 1 / 1000, 1 / 100, 1 / 10, 1], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

/-- `compositeRateGrid` has cardinality `5`. -/
theorem compositeRateGrid_card : compositeRateGrid.card = 5 := by
  simp [compositeRateGrid]

/-- `compositeRateGrid` is nonempty. -/
theorem compositeRateGrid_nonempty : compositeRateGrid.Nonempty :=
  Finset.card_pos.mp (by rw [compositeRateGrid_card]; norm_num)

/-- Membership characterization for `compositeRateGrid`. -/
theorem mem_compositeRateGrid_iff {J : ℝ} :
    J ∈ compositeRateGrid ↔
      J = 1 / 10000 ∨ J = 1 / 1000 ∨ J = 1 / 100 ∨ J = 1 / 10 ∨ J = 1 := by
  simp only [compositeRateGrid, Finset.mem_map, Finset.mem_univ, true_and]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ,
    Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [IsEmpty.exists_iff, or_false]
  change ((![1 / 10000, 1 / 1000, 1 / 100, 1 / 10, 1] : Fin 5 → ℝ) 0 = J ∨
    (![1 / 10000, 1 / 1000, 1 / 100, 1 / 10, 1] : Fin 5 → ℝ) 1 = J ∨
    (![1 / 10000, 1 / 1000, 1 / 100, 1 / 10, 1] : Fin 5 → ℝ) 2 = J ∨
    (![1 / 10000, 1 / 1000, 1 / 100, 1 / 10, 1] : Fin 5 → ℝ) 3 = J ∨
    (![1 / 10000, 1 / 1000, 1 / 100, 1 / 10, 1] : Fin 5 → ℝ) 4 = J) ↔ _
  simp [eq_comm]

/-- `1` belongs to `compositeRateGrid`. -/
theorem one_mem_compositeRateGrid : (1 : ℝ) ∈ compositeRateGrid :=
  mem_compositeRateGrid_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Every jumping rate `J ∈ compositeRateGrid` satisfies `0 < J` and `J ≤ 1`. -/
theorem compositeRateGrid_subset_Ioc :
    (compositeRateGrid : Set ℝ) ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro J hJ
  rcases mem_compositeRateGrid_iff.mp (Finset.mem_coe.mp hJ) with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> norm_num

/-- Arithmetic-mean Composite Jumper martingale over a finite grid `R` of jumping rates
(`main.tex` line 600). -/
@[expose] noncomputable def compositeMartingale (R : Finset ℝ) (M : ℝ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (R.card : ℝ)) * ∑ J ∈ R, M J n

/-- Definitional expansion of `compositeMartingale`. -/
theorem compositeMartingale_def (R : Finset ℝ) (M : ℝ → ℕ → ℝ) (n : ℕ) :
    compositeMartingale R M n = (1 / (R.card : ℝ)) * ∑ J ∈ R, M J n :=
  rfl

/-- Composite Simple Legendre Jumper (`main.tex` line 604). -/
@[expose] noncomputable def compositeSLJ (k : ℕ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  compositeMartingale compositeRateGrid (fun J ↦ sljMartingale k stdGrid J p) n

/-- Composite Product Legendre Jumper (`main.tex` line 604). -/
@[expose] noncomputable def compositePLJ (K : Finset ℕ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  compositeMartingale compositeRateGrid (fun J ↦ pljMartingale K stdGrid J p) n

/-- Composite Variational Legendre Jumper (`main.tex` line 604). -/
@[expose] noncomputable def compositeVLJ (K : Finset ℕ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  compositeMartingale compositeRateGrid (fun J ↦ vljMartingale K stdGrid J p) n

/-- Convexity of conformal test martingales (`main.tex` line 604): any uniform average over
a nonempty finite grid `R` of conformal test martingales is a conformal test martingale. -/
theorem isTestMartingale_compositeMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {R : Finset ℝ} (hR : R.Nonempty)
    {M : ℝ → ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : ∀ J ∈ R, ProbabilityTheory.IsTestMartingale (M J) ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ compositeMartingale R (fun J m ↦ M J m ω) n) ℱ P := by
  have : IsFiniteMeasure P := inferInstance
  have hcard : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.card_pos.ne'
  have hadp : StronglyAdapted ℱ (fun n ω ↦ compositeMartingale R (fun J m ↦ M J m ω) n) := by
    intro n
    simp only [compositeMartingale_def]
    exact (Finset.stronglyMeasurable_fun_sum R fun J hJ ↦ (hM J hJ).martingale.stronglyAdapted n
      ).const_mul _
  have hint_sum : ∀ (S : Finset ℝ), (∀ J ∈ S, ProbabilityTheory.IsTestMartingale (M J) ℱ P) →
      ∀ n, Integrable (fun ω ↦ ∑ J ∈ S, M J n ω) P := by
    intro S hS n
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hS a (Finset.mem_insert_self a S)).martingale.integrable n).add
        (ih fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ))
  have hint : ∀ n, Integrable (fun ω ↦ compositeMartingale R (fun J m ↦ M J m ω) n) P :=
    fun n ↦ (hint_sum R hM n).const_mul _
  have hset_sum : ∀ (S : Finset ℝ), (∀ J ∈ S, ProbabilityTheory.IsTestMartingale (M J) ℱ P) →
      ∀ (n : ℕ) {s : Set Ω},
        (∫ ω in s, ∑ J ∈ S, M J n ω ∂P) = ∑ J ∈ S, ∫ ω in s, M J n ω ∂P := by
    intro S hS n s
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add ((hS a (Finset.mem_insert_self a S)).martingale.integrable n).integrableOn
        ((hint_sum S (fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)) n).integrableOn),
        ih fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)]
  have hmart : Martingale (fun n ω ↦ compositeMartingale R (fun J m ↦ M J m ω) n) ℱ P := by
    refine martingale_of_setIntegral_eq_succ hadp hint fun n s hs ↦ ?_
    simp only [compositeMartingale_def]
    rw [integral_const_mul, integral_const_mul, hset_sum R hM n, hset_sum R hM (n + 1)]
    congr 1
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    exact (hM J hJ).martingale.setIntegral_eq (Nat.le_succ n) hs
  have hae_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ compositeMartingale R (fun J m ↦ M J m ω) n := by
    intro n
    have hall : ∀ᵐ ω ∂P, ∀ J ∈ R, 0 ≤ M J n ω :=
      (eventually_all_finset R).mpr fun J hJ ↦ (hM J hJ).ae_nonneg n
    refine hall.mono fun ω hω ↦ ?_
    simp only [compositeMartingale_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hω)
  have htot_sum : ∀ (S : Finset ℝ), (∀ J ∈ S, ProbabilityTheory.IsTestMartingale (M J) ℱ P) →
      (∫ ω, ∑ J ∈ S, M J 0 ω ∂P) = ∑ J ∈ S, ∫ ω, M J 0 ω ∂P := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add ((hS a (Finset.mem_insert_self a S)).martingale.integrable 0)
        (hint_sum S (fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)) 0),
        ih fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)]
  have hzero : ∫ ω, compositeMartingale R (fun J m ↦ M J m ω) 0 ∂P = 1 := by
    simp only [compositeMartingale_def]
    rw [integral_const_mul, htot_sum R hM,
      Finset.sum_congr rfl fun J hJ ↦ (hM J hJ).integral_zero_eq_one]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hcard
  exact ⟨hmart, hae_nn, hzero⟩

/-- Under `IsIIDUniformUnit`, the Composite Simple Legendre Jumper (`\label{sec:composite}`) is
a conformal test martingale for every degree `k ≥ 1`. -/
theorem isTestMartingale_compositeSLJ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {k : ℕ} (hk : 1 ≤ k) {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ compositeSLJ k (fun i ↦ X i ω) n) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine isTestMartingale_compositeMartingale compositeRateGrid_nonempty fun J hJ ↦ ?_
  have hJb := compositeRateGrid_subset_Ioc (Finset.mem_coe.mpr hJ)
  exact isTestMartingale_sljMartingale hk hJb.1.le hJb.2 hX

/-- Under `IsIIDUniformUnit`, the Composite Product Legendre Jumper (`\label{sec:composite}`) is
a conformal test martingale for every degree set `K ⊆ {k ≥ 1}`. -/
theorem isTestMartingale_compositePLJ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ compositePLJ K (fun i ↦ X i ω) n) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine isTestMartingale_compositeMartingale compositeRateGrid_nonempty fun J hJ ↦ ?_
  have hJb := compositeRateGrid_subset_Ioc (Finset.mem_coe.mpr hJ)
  exact isTestMartingale_pljMartingale hK hJb.1.le hJb.2 hX

/-- Under `IsIIDUniformUnit`, the Composite Variational Legendre Jumper
(`\label{sec:composite}`) is a conformal test martingale for every degree set `K ⊆ {k ≥ 1}`. -/
theorem isTestMartingale_compositeVLJ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ compositeVLJ K (fun i ↦ X i ω) n) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine isTestMartingale_compositeMartingale compositeRateGrid_nonempty fun J hJ ↦ ?_
  have hJb := compositeRateGrid_subset_Ioc (Finset.mem_coe.mpr hJ)
  exact isTestMartingale_vljMartingale hK hJb.1 hJb.2 hX

/-- At `J = 1`, the SLJ martingale on `stdGrid` is identically `1` for every degree `k` and
sequence `p` (`main.tex` line 606). -/
theorem sljMartingale_at_rate_one (k : ℕ) (p : ℕ → ℝ) (n : ℕ) :
    sljMartingale k stdGrid 1 p n = 1 := by
  induction n with
  | zero => exact jumperMartingale_zero stdGrid_nonempty _ _ _
  | succ n ih =>
    simp only [sljMartingale_apply, jumperMartingale_apply, jumperWeights_succ,
      jumperStepWeights_apply, jumperJumpWeights_at_rate_one, stdGrid_card] at ih ⊢
    rw [ih]
    simp only [mul_one, ← Finset.mul_sum, sum_stdGrid, sljBettingFun_apply]
    ring

/-- `1/5` wealth floor for the Composite Simple Legendre Jumper (`main.tex` line 606). -/
theorem compositeSLJ_ge_one_fifth {k : ℕ} (hk : 1 ≤ k) {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 5 : ℝ) ≤ compositeSLJ k p n := by
  have hg : ∀ ε ∈ stdGrid, ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sljBettingFun k ε q :=
    fun _ hε _ hq ↦ (isBettingFunction_sljBettingFun_of_mem_stdGrid hk hε).nonneg hq
  have hsingle : sljMartingale k stdGrid 1 p n ≤
      ∑ J ∈ compositeRateGrid, sljMartingale k stdGrid J p n :=
    Finset.single_le_sum (fun J hJ ↦ by
      have hJb := compositeRateGrid_subset_Ioc (Finset.mem_coe.mpr hJ)
      exact jumperMartingale_nonneg hg hJb.1.le hJb.2 hp) one_mem_compositeRateGrid
  rw [compositeSLJ, compositeMartingale_def, compositeRateGrid_card,
    sljMartingale_at_rate_one] at *
  norm_num at *
  linarith

/-- At `J = 1`, the VLJ martingale on `stdGrid` is identically `1` for every degree set `K` and
sequence `p` (`main.tex` line 606). -/
theorem vljMartingale_at_rate_one (K : Finset ℕ) (p : ℕ → ℝ) (n : ℕ) :
    vljMartingale K stdGrid 1 p n = 1 := by
  induction n with
  | zero => exact vljMartingale_zero K stdGrid 1 p
  | succ n ih =>
    rw [vljMartingale_succ, ih, one_mul]
    have hzero : (fun k : ↥K ↦ vljConsensus k.1 stdGrid 1 p n) = 0 := by
      ext k
      exact vljConsensus_at_rate_one k.1 p n
    rw [hzero, pljBettingFun_zero_param]

/-- `1/5` wealth floor for the Composite Variational Legendre Jumper (`main.tex` line 606). -/
theorem compositeVLJ_ge_one_fifth {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 5 : ℝ) ≤ compositeVLJ K p n := by
  have hnn : ∀ J ∈ compositeRateGrid, 0 ≤ vljMartingale K stdGrid J p n := by
    intro J hJ
    have hJb := compositeRateGrid_subset_Ioc (Finset.mem_coe.mpr hJ)
    exact bettingTrajectory_nonneg
      (isSequentialBettingStrategy_vljBettingStrategy hK hJb.1 hJb.2) hp
  have hsingle : vljMartingale K stdGrid 1 p n ≤
      ∑ J ∈ compositeRateGrid, vljMartingale K stdGrid J p n :=
    Finset.single_le_sum hnn one_mem_compositeRateGrid
  rw [compositeVLJ, compositeMartingale_def, compositeRateGrid_card,
    vljMartingale_at_rate_one] at *
  norm_num at *
  linarith

private lemma sum_productGrid_stdGrid_rawProd (K : Finset ℕ) (q : ℝ) :
    ∑ ε ∈ productGrid K stdGrid, pljRawProd K (extendOn K ε) q = (5 : ℝ) ^ K.card := by
  induction K using Finset.induction_on with
  | empty =>
    simp [productGrid_def]
  | @insert a S ha ih =>
    have hbij : (∑ ε ∈ productGrid (insert a S) stdGrid,
        pljRawProd (insert a S) (extendOn (insert a S) ε) q) =
        ∑ x ∈ stdGrid, sljBettingFun a x q *
          ∑ ε' ∈ productGrid S stdGrid, pljRawProd S (extendOn S ε') q := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun (ε : ↥(insert a S) → ℝ) _ ↦
          (ε ⟨a, Finset.mem_insert_self a S⟩,
            fun k : ↥S ↦ ε ⟨k.1, Finset.mem_insert_of_mem k.2⟩)) ?_ ?_ ?_ ?_
      · intro ε hε
        rw [mem_productGrid_iff] at hε
        exact Finset.mem_product.mpr ⟨hε _, mem_productGrid_iff.mpr fun k ↦ hε _⟩
      · intro ε₁ _ ε₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext ⟨k, hk⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact heq.1
        · exact congr_fun heq.2 ⟨k, hkS⟩
      · rintro ⟨x, ε'⟩ hxε
        obtain ⟨hx, hε'⟩ := Finset.mem_product.mp hxε
        rw [mem_productGrid_iff] at hε'
        refine ⟨fun k : ↥(insert a S) ↦
          if hk : k.1 = a then x else ε' ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩,
          ?_, ?_⟩
        · rw [mem_productGrid_iff]
          intro k
          split_ifs
          · exact hx
          · exact hε' _
        · ext
          · simp
          · next k =>
            have hne : k.1 ≠ a := fun h ↦ ha (h ▸ k.2)
            simp [hne]
      · intro ε _
        simp only [pljRawProd_apply, Finset.prod_insert ha, extendOn_of_mem,
          Finset.mem_insert_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [extendOn_of_mem _ (Finset.mem_insert_of_mem hk), extendOn_of_mem _ hk]
    rw [hbij, ih, ← Finset.sum_mul, sum_stdGrid, Finset.card_insert_of_notMem ha, pow_succ']
    simp only [sljBettingFun_apply]
    ring

/-- At `J = 1`, the PLJ martingale on `stdGrid` is identically `1` whenever `|K| ≤ 2`
(`main.tex` line 606). -/
theorem pljMartingale_at_rate_one_of_card_le_two {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    (hcard : K.card ≤ 2) (p : ℕ → ℝ) (n : ℕ) :
    pljMartingale K stdGrid 1 p n = 1 := by
  induction n with
  | zero => exact jumperMartingale_zero (productGrid_nonempty K stdGrid_nonempty) _ _ _
  | succ n ih =>
    simp only [pljMartingale_apply, jumperMartingale_apply, jumperWeights_succ,
      jumperStepWeights_apply, jumperJumpWeights_at_rate_one] at ih ⊢
    rw [ih, mul_one, ← Finset.mul_sum]
    have hZ : ∀ ε : ↥K → ℝ, pljBettingFun K ε (p n) = pljRawProd K (extendOn K ε) (p n) := by
      intro ε
      rw [pljBettingFun_apply, pljNormConst_eq_one_of_card_le_two hK hcard _, div_one]
    simp_rw [hZ]
    rw [sum_productGrid_stdGrid_rawProd, productGrid_card, stdGrid_card, Nat.cast_pow]
    have hne : ((5 : ℝ) ^ K.card) ≠ 0 := by positivity
    exact one_div_mul_cancel hne

/-- `1/5` wealth floor for the Composite Product Legendre Jumper when `|K| ≤ 2`
(`main.tex` line 606). -/
theorem compositePLJ_ge_one_fifth_of_card_le_two {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    (hcard : K.card ≤ 2) {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 5 : ℝ) ≤ compositePLJ K p n := by
  have hg : ∀ ε ∈ productGrid K stdGrid, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ pljBettingFun K ε q :=
    fun _ hε _ hq ↦ (isBettingFunction_pljBettingFun_of_mem_productGrid hK hε).nonneg hq
  have hsingle : pljMartingale K stdGrid 1 p n ≤
      ∑ J ∈ compositeRateGrid, pljMartingale K stdGrid J p n :=
    Finset.single_le_sum (fun J hJ ↦ by
      have hJb := compositeRateGrid_subset_Ioc (Finset.mem_coe.mpr hJ)
      exact jumperMartingale_nonneg hg hJb.1.le hJb.2 hp) one_mem_compositeRateGrid
  rw [compositePLJ, compositeMartingale_def, compositeRateGrid_card,
    pljMartingale_at_rate_one_of_card_le_two hK hcard] at *
  norm_num at *
  linarith

/-- Counterexample witness for `main.tex` line 606: for `K = {1, 2, 3}`, the `J = 1` Product
Legendre Jumper does NOT produce bets of `1` (at `p_0 = 1`, `S_1 < 1`), because
`Z(\epsilon_1, \epsilon_2, \epsilon_3) = 1 + \frac{3}{35}\epsilon_1\epsilon_2\epsilon_3` breaks
sign-reversal symmetry `(\epsilon_1, \epsilon_2, \epsilon_3) \mapsto (-\epsilon_1, -\epsilon_2,
-\epsilon_3)`. -/
theorem plj_k123_rate_one_lt_one_witness :
    ∀ (K : Finset ℕ), K = {1, 2, 3} → ∀ (p : ℕ → ℝ), (∀ i, p i = 1) →
      pljMartingale K stdGrid 1 p 1 < 1 := by
  intro K0 hK0 p hp
  subst hK0
  have hp_eq : p = fun _ ↦ 1 := funext hp
  subst hp_eq
  let K : Finset ℕ := {1, 2, 3}
  have h123 : ∀ ε : ↥K → ℝ,
      pljBettingFun K ε 1 =
        (1 + ε ⟨1, by simp [K]⟩) * (1 + ε ⟨2, by simp [K]⟩) * (1 + ε ⟨3, by simp [K]⟩) /
          (1 + (3 / 35 : ℝ) * (ε ⟨1, by simp [K]⟩ * ε ⟨2, by simp [K]⟩ * ε ⟨3, by simp [K]⟩)) := by
    intro ε
    rw [pljBettingFun_apply, pljNormConst_123, extendOn_of_mem _ (by simp [K]),
      extendOn_of_mem _ (by simp [K]), extendOn_of_mem _ (by simp [K]), pljRawProd_apply]
    have h1 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by simp
    have h2 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
    change (∏ k ∈ ({1, 2, 3} : Finset ℕ), sljBettingFun k (extendOn K ε k) 1) / _ = _
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton,
      extendOn_of_mem _ (by simp [K]), extendOn_of_mem _ (by simp [K]),
      extendOn_of_mem _ (by simp [K])]
    simp only [sljBettingFun_apply, paperShiftedLegendre_eval_one, mul_one]
    ring
  simp only [pljMartingale_apply, jumperMartingale_apply, jumperWeights_succ,
    jumperStepWeights_apply, jumperJumpWeights_at_rate_one, jumperWeights_zero,
    jumperInitWeights_apply]
  have hsum0 : ∑ e' ∈ productGrid ({1, 2, 3} : Finset ℕ) stdGrid,
      (1 / ((productGrid ({1, 2, 3} : Finset ℕ) stdGrid).card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((productGrid ({1, 2, 3} : Finset ℕ) stdGrid).card : ℝ) ≠ 0 := by
      rw [productGrid_card, stdGrid_card]
      positivity
    exact mul_one_div_cancel hcard
  rw [hsum0]
  simp only [mul_one, ← Finset.mul_sum]
  have hKc : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
  have hcardK : ((productGrid ({1, 2, 3} : Finset ℕ) stdGrid).card : ℝ) = 125 := by
    rw [productGrid_card, stdGrid_card, hKc]
    norm_num
  rw [hcardK]
  let e1 : ↥K := ⟨1, by simp [K]⟩
  let e2 : ↥K := ⟨2, by simp [K]⟩
  let e3 : ↥K := ⟨3, by simp [K]⟩
  let φ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦
    (1 + x) * (1 + y) * (1 + z) / (1 + (3 / 35 : ℝ) * (x * y * z))
  have hsum_eq : (∑ ε ∈ productGrid K stdGrid, pljBettingFun K ε 1) =
      ∑ x ∈ stdGrid ×ˢ (stdGrid ×ˢ stdGrid), φ x.1 x.2.1 x.2.2 := by
    rw [productGrid_def]
    refine Finset.sum_bij (fun (ε : ↥K → ℝ) _ ↦ (ε e1, (ε e2, ε e3))) ?_ ?_ ?_ ?_
    · intro ε hε
      simp only [Fintype.mem_piFinset] at hε
      exact Finset.mem_product.mpr ⟨hε e1, Finset.mem_product.mpr ⟨hε e2, hε e3⟩⟩
    · intro ε₁ _ ε₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext ⟨k, hk⟩
      have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hk
        exact hk
      rcases hk123 with rfl | rfl | rfl
      · exact heq.1
      · exact heq.2.1
      · exact heq.2.2
    · rintro ⟨x, y, z⟩ hxyz
      obtain ⟨hx, hyz⟩ := Finset.mem_product.mp hxyz
      obtain ⟨hy, hz⟩ := Finset.mem_product.mp hyz
      refine ⟨fun j : ↥K ↦ if j.1 = 1 then x else if j.1 = 2 then y else z, ?_, ?_⟩
      · simp only [Fintype.mem_piFinset]
        intro ⟨k, hk⟩
        have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hk
          exact hk
        rcases hk123 with rfl | rfl | rfl <;> simp [hx, hy, hz]
      · simp [e1, e2, e3]
    · intro ε _
      exact h123 ε
  change (1 / 125 : ℝ) * (∑ ε ∈ productGrid K stdGrid, pljBettingFun K ε 1) < 1
  rw [hsum_eq]
  simp_rw [Finset.sum_product]
  simp only [sum_stdGrid, φ]
  norm_num

/-! ### 4. Joint non-vacuity on the canonical IID Uniform([0, 1]) space -/

/-- Joint non-vacuity theorem: on the canonical IID `Uniform([0, 1])` probability space
`(ℕ → ℝ, natCoordFiltration, iidUniformMeasure)`, with `K = {1, 2, 3}` and `J = 1 / 100`,
`SJ`, `SLJ` (`k = 2`), `PLJ`, `VLJ`, `compositeSLJ` (`k = 2`), `compositePLJ`, and
`compositeVLJ` are all conformal test martingales simultaneously. -/
theorem joint_nonvacuity_canonical_uniform :
    let K : Finset ℕ := {1, 2, 3}
    let J : ℝ := 1 / 100
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    IsIIDUniformUnit X natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ sjMartingale sjGrid J (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ sljMartingale 2 stdGrid J (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ pljMartingale K stdGrid J (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ vljMartingale K stdGrid J (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ compositeSLJ 2 (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ compositePLJ K (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure ∧
      ProbabilityTheory.IsTestMartingale
        (fun n ω ↦ compositeVLJ K (fun i ↦ X i ω) n)
        natCoordFiltration iidUniformMeasure := by
  intro K J X
  have hK : ∀ k ∈ K, 1 ≤ k := by decide
  exact ⟨isIIDUniformUnit_coord,
    isTestMartingale_sjMartingale (by norm_num) (by norm_num) isIIDUniformUnit_coord,
    isTestMartingale_sljMartingale (by norm_num) (by norm_num) (by norm_num)
      isIIDUniformUnit_coord,
    isTestMartingale_pljMartingale hK (by norm_num) (by norm_num) isIIDUniformUnit_coord,
    isTestMartingale_vljMartingale hK (by norm_num) (by norm_num) isIIDUniformUnit_coord,
    isTestMartingale_compositeSLJ (by norm_num) isIIDUniformUnit_coord,
    isTestMartingale_compositePLJ hK isIIDUniformUnit_coord,
    isTestMartingale_compositeVLJ hK isIIDUniformUnit_coord⟩

end Papers.arxiv_2606_20859

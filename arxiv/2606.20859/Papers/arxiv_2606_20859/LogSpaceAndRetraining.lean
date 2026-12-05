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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_20859.ConformalTransducer
public import Papers.arxiv_2606_20859.ExtendedBettingMartingales
public import Papers.arxiv_2606_20859.VariationalAndComposite

/-!
# Log-Space Martingales, End-to-End CTM Composition, and 3-Fold Retraining Calibration

Formalizes Section 2 Remark 1 (`main.tex:166-168`), end-to-end conformal test martingale validity
(`main.tex:114-131`), and Subsection 8.1 3-fold retraining Ville bounds (`main.tex:683-762`) of
Hallberg Szabadváry (`arXiv:2606.20859v2`) under standard Lean axioms.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_20859

/-! ### 1. Log-space betting trajectories and martingales (Section 2 Remark 1) -/

/-- Additive log-space wealth trajectory `L_n = ∑_{k < n} log f_k(p_0, ..., p_{k-1}, p_k)`. -/
@[expose] noncomputable def logBettingTrajectory (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => logBettingTrajectory f p n + Real.log (f n (fun i : Fin n ↦ p i) (p n))
/-- Stochastic log-space betting process `L_n(ω) = logBettingTrajectory f (X · ω) n`. -/
@[expose] noncomputable def logBettingMartingale {Ω : Type*}
    (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  logBettingTrajectory f (fun k ↦ X k ω) n
section LogSpaceAPI
variable (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (p : ℕ → ℝ) {Ω : Type*} (X : ℕ → Ω → ℝ)
/-- Initial value `L_0 = 0` of `logBettingTrajectory`. -/
@[simp] theorem logBettingTrajectory_zero : logBettingTrajectory f p 0 = 0 := rfl
/-- One-step additive recursion for `logBettingTrajectory`. -/
@[simp] theorem logBettingTrajectory_succ (n : ℕ) : logBettingTrajectory f p (n + 1) =
    logBettingTrajectory f p n + Real.log (f n (fun i : Fin n ↦ p i) (p n)) := rfl
/-- Sum representation `L_n = ∑_{k < n} log f_k(p_0, ..., p_{k-1}, p_k)`. -/
theorem logBettingTrajectory_eq_sum (n : ℕ) : logBettingTrajectory f p n =
    ∑ k ∈ Finset.range n, Real.log (f k (fun i : Fin k ↦ p i) (p k)) := by
  induction n with | zero => simp | succ n ih => rw [logBettingTrajectory_succ, ih,
    Finset.sum_range_succ]
/-- Definitional expansion of `logBettingMartingale`. -/
theorem logBettingMartingale_def :
    logBettingMartingale f X = fun n ω ↦ logBettingTrajectory f (fun k ↦ X k ω) n := rfl
/-- Pointwise evaluation of `logBettingMartingale`. -/
@[simp] theorem logBettingMartingale_apply (n : ℕ) (ω : Ω) :
    logBettingMartingale f X n ω = logBettingTrajectory f (fun k ↦ X k ω) n := rfl
/-- Initial value `L_0(ω) = 0` of `logBettingMartingale`. -/
@[simp] theorem logBettingMartingale_zero (ω : Ω) : logBettingMartingale f X 0 ω = 0 := rfl
/-- One-step additive recursion for `logBettingMartingale`. -/
@[simp] theorem logBettingMartingale_succ (n : ℕ) (ω : Ω) : logBettingMartingale f X (n + 1) ω =
    logBettingMartingale f X n ω + Real.log (f n (fun i : Fin n ↦ X i ω) (X n ω)) := rfl
end LogSpaceAPI
section LogSpaceProps
variable {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
/-- Exact exponentiation: `exp (L_n) = S_n` whenever every step factor up to `n` is positive. -/
theorem exp_logBettingTrajectory_eq {p : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k < n, 0 < f k (fun i : Fin k ↦ p i) (p k)) :
    Real.exp (logBettingTrajectory f p n) = bettingTrajectory f p n := by
  induction n with | zero => simp | succ n ih =>
    rw [logBettingTrajectory_succ, Real.exp_add, ih (fun k hk ↦ hpos k (Nat.lt_succ_of_lt hk)),
      Real.exp_log (hpos n (Nat.lt_succ_self n)), bettingTrajectory_succ]
/-- Strict positivity of `bettingTrajectory` when every step factor up to `n` is positive. -/
theorem bettingTrajectory_pos {p : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k < n, 0 < f k (fun i : Fin k ↦ p i) (p k)) : 0 < bettingTrajectory f p n := by
  rw [← exp_logBettingTrajectory_eq hpos]; exact Real.exp_pos _
/-- Exact logarithm recovery: `L_n = log S_n` whenever every step factor up to `n` is positive. -/
theorem logBettingTrajectory_eq_log {p : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k < n, 0 < f k (fun i : Fin k ↦ p i) (p k)) :
    logBettingTrajectory f p n = Real.log (bettingTrajectory f p n) := by
  rw [← exp_logBettingTrajectory_eq hpos, Real.log_exp]
/-- Log-scale threshold equivalence: for `C > 0` and positive factors, `C ≤ S_n ↔ log C ≤ L_n`. -/
theorem le_bettingTrajectory_iff_log_le {p : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k < n, 0 < f k (fun i : Fin k ↦ p i) (p k)) {C : ℝ} (hC : 0 < C) :
    C ≤ bettingTrajectory f p n ↔ Real.log C ≤ logBettingTrajectory f p n := by
  rw [← exp_logBettingTrajectory_eq hpos, ← Real.log_le_iff_le_exp hC]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  (hX : IsIIDUniformUnit X ℱ P) (hf : IsSequentialBettingStrategy f)
include hX hf in
private lemma measurable_logBettingMartingale (n : ℕ) :
    Measurable[ℱ n] (logBettingMartingale f X n) := by
  induction n with | zero => exact measurable_const | succ n ih =>
    have hhist : Measurable[ℱ (n + 1)] (fun ω (i : Fin n) ↦ X i ω) := by
      let _ : MeasurableSpace Ω := ℱ (n + 1)
      exact measurable_pi_iff.mpr fun i ↦ @Measurable.mono Ω ℝ (ℱ (i + 1)) (ℱ (n + 1)) inferInstance
        inferInstance _ (hX.measurable_succ i) (ℱ.mono (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.2)))
        le_rfl
    exact (@Measurable.mono Ω ℝ (ℱ n) (ℱ (n + 1)) inferInstance inferInstance _ ih
      (ℱ.mono (Nat.le_succ n)) le_rfl).add
      (Real.measurable_log.comp ((hf.measurable n).comp (hhist.prodMk (hX.measurable_succ n))))
variable (hf_pos : ∀ n (hist : Fin n → ℝ) (q : ℝ),
  (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) → q ∈ Set.Icc (0 : ℝ) 1 → 0 < f n hist q)
include hX hf hf_pos
/-- Preservation of `IsTestMartingale` in log space for strictly positive strategies. -/
theorem isTestMartingale_exp_logBettingMartingale :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ Real.exp (logBettingMartingale f X n ω)) ℱ P := by
  have := hX.isProbabilityMeasure
  exact ⟨(isTestMartingale_bettingMartingale hX hf).martingale.congr
    (fun n ↦ (Real.continuous_exp.measurable.comp
      (measurable_logBettingMartingale hX hf n)).stronglyMeasurable)
    (fun n ↦ (hX.ae_forall_lt_mem_Icc n).mono fun ω hω ↦ (exp_logBettingTrajectory_eq fun k hk ↦
      hf_pos k (fun i : Fin k ↦ X i ω) (X k ω) (fun i ↦ hω i (lt_trans i.2 hk)) (hω k hk)).symm),
    fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le, by simp⟩
/-- Ville's inequality in log scale: for `C ≥ 1`, `P(∃ n, log C ≤ L_n) ≤ 1 / C`. -/
theorem ville_inequality_logBettingMartingale {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ n : ℕ, Real.log C ≤ logBettingMartingale f X n ω} ≤ 1 / C := by
  have := hX.isProbabilityMeasure; have hCpos : 0 < C := by linarith
  rw [show {ω | ∃ n : ℕ, Real.log C ≤ logBettingMartingale f X n ω} =
      {ω | ∃ n : ℕ, C ≤ Real.exp (logBettingMartingale f X n ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, Real.log_le_iff_le_exp hCpos]]
  exact (isTestMartingale_exp_logBettingMartingale hX hf hf_pos).isEProcess.measureReal_exists_ge_le
    hCpos
end LogSpaceProps

/-! ### 2. Strict step-factor positivity and log-space forms for SJ, SLJ, PLJ, and VLJ -/

/-- Every SJ betting function on `sjGrid = {-1, -1/2, 0, 1/2, 1}` is `≥ 1 / 2` on `[0, 1]`. -/
theorem sjBettingFun_ge_half_of_mem_sjGrid {εtilde : ℝ} (hε : εtilde ∈ sjGrid) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : (1 / 2 : ℝ) ≤ sjBettingFun εtilde p := by
  have hεb := sjGrid_subset_Icc (Finset.mem_coe.mpr hε); simp only [sjBettingFun_apply]
  nlinarith [hεb.1, hεb.2, hp.1, hp.2]
/-- Every SLJ betting function with `ε ∈ [-1/2, 1/2]` is `≥ 1 / 2` on `[0, 1]`. -/
theorem sljBettingFun_ge_half_of_mem_Icc_half (k : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ sljBettingFun k ε p := by
  have hP := abs_le.mp (abs_paperShiftedLegendre_le_one k hp); simp only [sljBettingFun_apply]
  nlinarith [hε.1, hε.2, hP.1, hP.2]
/-- Every SLJ betting function on `stdGrid` is strictly positive everywhere on `[0, 1]`. -/
theorem sljBettingFun_pos_of_mem_stdGrid (k : ℕ) {ε : ℝ} (hε : ε ∈ stdGrid)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < sljBettingFun k ε p :=
  lt_of_lt_of_le (by norm_num)
    (sljBettingFun_ge_half_of_mem_Icc_half k (stdGrid_subset_Icc_half (Finset.mem_coe.mpr hε)) hp)
/-- Sharpness: at `ε = ±1` outside `stdGrid`, `sljBettingFun 1 ε` vanishes at an endpoint. -/
theorem sljBettingFun_boundary_zero_witness :
    sljBettingFun 1 1 0 = 0 ∧ sljBettingFun 1 (-1) 1 = 0 := by
  simp only [sljBettingFun_apply, paperShiftedLegendre_eval_zero, paperShiftedLegendre_eval_one]
  norm_num
/-- Every PLJ betting function with coordinates in `[-1/2, 1/2]` is positive on `[0, 1]`. -/
theorem pljBettingFun_pos_of_mem_Icc_half {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {ε : ↥K → ℝ}
    (hε : ∀ k : ↥K, ε k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < pljBettingFun K ε p :=
  div_pos (Finset.prod_pos fun k hk ↦ by
    rw [extendOn_of_mem ε hk]
    exact lt_of_lt_of_le (by norm_num) (sljBettingFun_ge_half_of_mem_Icc_half k (hε ⟨k, hk⟩) hp))
    (pljNormConst_pos hK fun k hk ↦ by
      rw [extendOn_of_mem ε hk]; exact ⟨by linarith [(hε ⟨k, hk⟩).1], by linarith [(hε ⟨k, hk⟩).2]⟩)
/-- Every PLJ betting function on `productGrid K stdGrid` is strictly positive on `[0, 1]`. -/
theorem pljBettingFun_pos_of_mem_productGrid {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {ε : ↥K → ℝ}
    (hε : ε ∈ productGrid K stdGrid) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < pljBettingFun K ε p :=
  pljBettingFun_pos_of_mem_Icc_half hK
    (fun k ↦ stdGrid_subset_Icc_half (Finset.mem_coe.mpr (mem_productGrid_iff.mp hε k))) hp
/-- Every VLJ step factor on `stdGrid` is strictly positive on `[0, 1]`. -/
theorem vljBettingStrategy_pos {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {J : ℝ} (hJ0 : 0 < J)
    (hJ1 : J ≤ 1) (n : ℕ) (hist : Fin n → ℝ) (q : ℝ) (hh : ∀ i, hist i ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 < vljBettingStrategy K stdGrid J n hist q :=
  pljBettingFun_pos_of_mem_Icc_half hK (fun k ↦ vljConsensus_mem_Icc_half (hK k.1 k.2) hJ0 hJ1
    fun i hi ↦ padHistory_of_lt hist hi ▸ hh ⟨i, hi⟩) hq
/-- Equivalent sequential betting strategy `f_n(hist, q) = S_{n+1}(hist, q) / S_n(hist)` induced
by a Jumper martingale `(E, g, J)`. -/
@[expose] noncomputable def jumperBettingStrategy {α : Type*} (E : Finset α)
    (g : α → ℝ → ℝ) (J : ℝ) (n : ℕ) (hist : Fin n → ℝ) (q : ℝ) : ℝ :=
  (∑ e ∈ E, jumperJumpWeights E J (jumperWeights E g J (padHistory hist) n) e * g e q) /
    jumperMartingale E g J (padHistory hist) n
section JumperPositivity
variable {α : Type*} {E : Finset α} {g : α → ℝ → ℝ} {J : ℝ}
  (hg_pos : ∀ e ∈ E, ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < g e p) (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
include hg_pos hJ0 hJ1 in
private lemma jumperWeights_pos {p : ℕ → ℝ} {n : ℕ} (hp : ∀ k < n, p k ∈ Set.Icc (0 : ℝ) 1)
    {e : α} (he : e ∈ E) : 0 < jumperWeights E g J p n e := by
  have hE : E.Nonempty := ⟨e, he⟩; have hc : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  induction n generalizing e with | zero => exact one_div_pos.mpr hc | succ n ih =>
    have hp' := fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)
    refine mul_pos ?_ (hg_pos e he (p n) (hp n (Nat.lt_succ_self n)))
    rcases eq_or_lt_of_le hJ0 with rfl | hJp
    · simpa using ih hp' he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hJ1) (ih hp' he).le)
        (mul_pos (div_pos hJp hc) (Finset.sum_pos (fun e' he' ↦ ih hp' he') hE))
private lemma measurable_jumperWeights_pad (hg : ∀ e ∈ E, Measurable (g e)) (n m : ℕ) (hm : m ≤ n)
    {e : α} (he : e ∈ E) :
    Measurable (fun hist : Fin n → ℝ ↦ jumperWeights E g J (padHistory hist) m e) := by
  induction m generalizing e with | zero => exact measurable_const | succ m ih =>
    exact ((measurable_const.mul (ih (Nat.le_of_lt hm) he)).add (measurable_const.mul
      (Finset.measurable_fun_sum E fun e' he' ↦ ih (Nat.le_of_lt hm) he'))).mul ((hg e he).comp (by
        rw [show (fun hist : Fin n → ℝ ↦ padHistory hist m) = fun hist ↦ hist ⟨m, hm⟩ from
          funext fun hist ↦ padHistory_of_lt hist hm]; exact measurable_pi_apply (⟨m, hm⟩ : Fin n)))
variable (hE : E.Nonempty)
include hE hg_pos hJ0 hJ1
/-- Strict positivity of `jumperMartingale` when `E` is nonempty, `g e > 0`, and `J ∈ [0, 1]`. -/
theorem jumperMartingale_pos {p : ℕ → ℝ} {n : ℕ} (hp : ∀ k < n, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 < jumperMartingale E g J p n :=
  Finset.sum_pos (fun _ he ↦ jumperWeights_pos hg_pos hJ0 hJ1 hp he) hE
/-- A strictly positive Jumper induces a valid `IsSequentialBettingStrategy`. -/
theorem isSequentialBettingStrategy_jumperBettingStrategy
    (hg_bet : ∀ e ∈ E, IsBettingFunction (g e)) :
    IsSequentialBettingStrategy (jumperBettingStrategy E g J) := by
  have hgm := fun e he ↦ (hg_bet e he).measurable
  refine ⟨fun n ↦ (Finset.measurable_fun_sum E fun e he ↦
    ((((measurable_const.mul (measurable_jumperWeights_pad hgm n n le_rfl he)).add
      (measurable_const.mul (Finset.measurable_fun_sum E fun e' he' ↦
        measurable_jumperWeights_pad hgm n n le_rfl he'))).comp measurable_fst).mul
      ((hgm e he).comp measurable_snd))).div ((Finset.measurable_fun_sum E fun e he ↦
      measurable_jumperWeights_pad hgm n n le_rfl he).comp measurable_fst), fun n hist hh ↦ ?_⟩
  have hpad : ∀ k < n, padHistory hist k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k hk ↦ padHistory_of_lt hist hk ▸ hh ⟨k, hk⟩
  have hS := jumperMartingale_pos hg_pos hJ0 hJ1 hE hpad
  rw [show jumperBettingStrategy E g J n hist = fun q ↦ ∑ e ∈ E, (jumperJumpWeights E J
      (jumperWeights E g J (padHistory hist) n) e / jumperMartingale E g J (padHistory hist) n) *
      g e q from funext fun q ↦ by simp only [jumperBettingStrategy, Finset.sum_div,
        div_mul_eq_mul_div]]
  refine IsBettingFunction.sum_mul E (fun e he ↦ div_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hJ1) (jumperWeights_pos hg_pos hJ0 hJ1 hpad he).le)
    (mul_nonneg (div_nonneg hJ0 (Nat.cast_nonneg _)) hS.le)) hS.le) ?_ hg_bet
  rw [← Finset.sum_div, sum_jumperJumpWeights hE, ← jumperMartingale_apply, div_self hS.ne']
/-- Every step factor of `jumperBettingStrategy` is strictly positive on `[0, 1]`. -/
theorem jumperBettingStrategy_pos (n : ℕ) (hist : Fin n → ℝ) (q : ℝ)
    (hh : ∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 < jumperBettingStrategy E g J n hist q := by
  have hpad : ∀ k < n, padHistory hist k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k hk ↦ padHistory_of_lt hist hk ▸ hh ⟨k, hk⟩
  have hS := jumperMartingale_pos hg_pos hJ0 hJ1 hE hpad
  refine div_pos (Finset.sum_pos (fun e he ↦ mul_pos ?_ (hg_pos e he q hq)) hE) hS
  have hwe := jumperWeights_pos hg_pos hJ0 hJ1 hpad he
  rcases eq_or_lt_of_le hJ0 with rfl | hJp
  · simpa using hwe
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hJ1) hwe.le)
      (mul_pos (div_pos hJp (Nat.cast_pos.mpr hE.card_pos)) hS)
/-- Exact trajectory agreement between `jumperBettingStrategy` and `jumperMartingale`. -/
theorem bettingTrajectory_jumperBettingStrategy {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k < n, p k ∈ Set.Icc (0 : ℝ) 1) :
    bettingTrajectory (jumperBettingStrategy E g J) p n = jumperMartingale E g J p n := by
  induction n with | zero => exact (jumperMartingale_zero hE g J p).symm | succ n ih =>
    have hp' := fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)
    rw [bettingTrajectory_succ, ih hp', jumperBettingStrategy,
      jumperWeights_congr E g J (p₁ := padHistory (fun i : Fin n ↦ p i))
        (fun k hk ↦ padHistory_of_lt _ hk),
      jumperMartingale_congr E g J (p₁ := padHistory (fun i : Fin n ↦ p i))
        (fun k hk ↦ padHistory_of_lt _ hk),
      mul_div_cancel₀ _ (jumperMartingale_pos hg_pos hJ0 hJ1 hE hp').ne']; rfl
private theorem logSpace_jumper_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (hg_bet : ∀ e ∈ E, IsBettingFunction (g e))
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (hX : IsIIDUniformUnit X ℱ P) :
    (∀ (p : ℕ → ℝ) (n : ℕ), (∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) →
      Real.exp (logBettingTrajectory (jumperBettingStrategy E g J) p n) =
        jumperMartingale E g J p n) ∧
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ Real.exp (logBettingMartingale (jumperBettingStrategy E g J) X n ω)) ℱ P :=
  ⟨fun p _ hp ↦ by
    rw [exp_logBettingTrajectory_eq fun m hm ↦ jumperBettingStrategy_pos hg_pos hJ0 hJ1 hE m
        (fun i : Fin m ↦ p i) (p m) (fun i ↦ hp i (lt_trans i.2 hm)) (hp m hm),
      bettingTrajectory_jumperBettingStrategy hg_pos hJ0 hJ1 hE hp],
   isTestMartingale_exp_logBettingMartingale hX
     (isSequentialBettingStrategy_jumperBettingStrategy hg_pos hJ0 hJ1 hE hg_bet)
     (jumperBettingStrategy_pos hg_pos hJ0 hJ1 hE)⟩
end JumperPositivity
section ConcreteLogSpace
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {J : ℝ} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω}
/-- Log-space recovery and test-martingale preservation for Simple Jumper (`SJ`) on `sjGrid`. -/
theorem logSpace_sjMartingale (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (hX : IsIIDUniformUnit X ℱ P) :
    (∀ (p : ℕ → ℝ) (n : ℕ), (∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) →
      Real.exp (logBettingTrajectory (jumperBettingStrategy sjGrid sjBettingFun J) p n) =
        sjMartingale sjGrid J p n) ∧
    ProbabilityTheory.IsTestMartingale (fun n ω ↦
      Real.exp (logBettingMartingale (jumperBettingStrategy sjGrid sjBettingFun J) X n ω)) ℱ P :=
  logSpace_jumper_pair (fun _ he _ hq ↦ lt_of_lt_of_le (by norm_num)
    (sjBettingFun_ge_half_of_mem_sjGrid he hq)) hJ0 hJ1 sjGrid_nonempty
    (fun _ he ↦ isBettingFunction_sjBettingFun_of_mem_sjGrid he) hX
/-- Log-space recovery and test-martingale preservation for `SLJ` on `stdGrid`. -/
theorem logSpace_sljMartingale {k : ℕ} (hk : 1 ≤ k) (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    (hX : IsIIDUniformUnit X ℱ P) :
    (∀ (p : ℕ → ℝ) (n : ℕ), (∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) →
      Real.exp (logBettingTrajectory (jumperBettingStrategy stdGrid (sljBettingFun k) J) p n) =
        sljMartingale k stdGrid J p n) ∧
    ProbabilityTheory.IsTestMartingale (fun n ω ↦ Real.exp
      (logBettingMartingale (jumperBettingStrategy stdGrid (sljBettingFun k) J) X n ω)) ℱ P :=
  logSpace_jumper_pair (fun _ he _ hq ↦ sljBettingFun_pos_of_mem_stdGrid k he hq) hJ0 hJ1
    stdGrid_nonempty (fun _ he ↦ isBettingFunction_sljBettingFun_of_mem_stdGrid hk he) hX
/-- Log-space recovery and test-martingale preservation for `PLJ` on `productGrid K stdGrid`. -/
theorem logSpace_pljMartingale {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    (hX : IsIIDUniformUnit X ℱ P) :
    (∀ (p : ℕ → ℝ) (n : ℕ), (∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) →
      Real.exp (logBettingTrajectory
        (jumperBettingStrategy (productGrid K stdGrid) (pljBettingFun K) J) p n) =
        pljMartingale K stdGrid J p n) ∧
    ProbabilityTheory.IsTestMartingale (fun n ω ↦ Real.exp (logBettingMartingale
      (jumperBettingStrategy (productGrid K stdGrid) (pljBettingFun K) J) X n ω)) ℱ P :=
  logSpace_jumper_pair (fun _ he _ hq ↦ pljBettingFun_pos_of_mem_productGrid hK he hq) hJ0 hJ1
    (productGrid_nonempty K stdGrid_nonempty)
    (fun _ he ↦ isBettingFunction_pljBettingFun_of_mem_productGrid hK he) hX
/-- Log-space recovery and test-martingale preservation for `VLJ` on `stdGrid`. -/
theorem logSpace_vljMartingale {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    (hX : IsIIDUniformUnit X ℱ P) :
    (∀ (p : ℕ → ℝ) (n : ℕ), (∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) →
      Real.exp (logBettingTrajectory (vljBettingStrategy K stdGrid J) p n) =
        vljMartingale K stdGrid J p n) ∧
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ Real.exp (logBettingMartingale (vljBettingStrategy K stdGrid J) X n ω)) ℱ P :=
  ⟨fun p _ hp ↦ exp_logBettingTrajectory_eq fun m hm ↦ vljBettingStrategy_pos hK hJ0 hJ1 m
      (fun i : Fin m ↦ p i) (p m) (fun i ↦ hp i (lt_trans i.2 hm)) (hp m hm),
   isTestMartingale_exp_logBettingMartingale hX
     (isSequentialBettingStrategy_vljBettingStrategy hK hJ0 hJ1)
     (vljBettingStrategy_pos hK hJ0 hJ1)⟩
end ConcreteLogSpace

/-! ### 3. End-to-end Conformal Test Martingale validity (`main.tex:114-131`) -/

private lemma condExp_succ_of_subFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hM : ProbabilityTheory.IsTestMartingale S ℱ P) (h𝒢_adp : StronglyAdapted 𝒢 S)
    (h𝒢_le : ∀ n, 𝒢 n ≤ ℱ n) (n : ℕ) :
    P[S (n + 1) | 𝒢 n] =ᵐ[P] S n := by
  calc P[S (n + 1) | 𝒢 n]
      =ᵐ[P] P[P[S (n + 1) | ℱ n] | 𝒢 n] := (condExp_condExp_of_le (h𝒢_le n) (ℱ.le n)).symm
    _ =ᵐ[P] P[S n | 𝒢 n] := condExp_congr_ae (hM.martingale.condExp_ae_eq (Nat.le_succ n))
    _ =ᵐ[P] S n :=
        EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝒢.le n) (h𝒢_adp n) (hM.integrable n))

private lemma isTestMartingale_of_subFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hM : ProbabilityTheory.IsTestMartingale S ℱ P) (h𝒢_adp : StronglyAdapted 𝒢 S)
    (h𝒢_le : ∀ n, 𝒢 n ≤ ℱ n) :
    ProbabilityTheory.IsTestMartingale S 𝒢 P :=
  ⟨martingale_nat h𝒢_adp hM.integrable fun n ↦
      (condExp_succ_of_subFiltration hM h𝒢_adp h𝒢_le n).symm,
    hM.ae_nonneg, hM.integral_zero_eq_one⟩

private lemma filtration_natural_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {S : ℕ → Ω → ℝ} (hS : ∀ k, Measurable[ℱ k] (S k))
    (hS_sm : ∀ k, StronglyMeasurable (S k)) (n : ℕ) :
    Filtration.natural S hS_sm n ≤ ℱ n :=
  iSup₂_le fun k hk ↦ (@Measurable.mono Ω ℝ (ℱ k) (ℱ n) inferInstance inferInstance (S k)
    (hS k) (ℱ.mono hk) le_rfl).comap_le

private lemma pValueFiltration_succ_eq_filtration_natural {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (S : ℕ → Ω → ℝ) (hS : ∀ n, Measurable (S n)) (m : ℕ) :
    pValueFiltration S hS (m + 1) =
      Filtration.natural S (fun k ↦ (hS k).stronglyMeasurable) m := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun k hk ↦ ?_)
  · exact le_iSup₂_of_le k (Nat.lt_succ_iff.mp hk) le_rfl
  · exact le_iSup₂_of_le k (Nat.lt_succ_of_le hk) le_rfl

section ConformalMeasurability
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {A : Multiset α → α → EReal}
  {Z : ℕ → Ω → α} {τ : ℕ → Ω → ℝ} (hA : IsNonconformityMeasure A)
  (hZ_meas : ∀ n, Measurable (Z n)) (hτ_meas : ∀ n, Measurable (τ n))
include hA hZ_meas hτ_meas

/-- Each round `n` of a conformal test martingale `bettingMartingale f (conformalTransducer A Z τ)`
is `pValueFiltration`-measurable. -/
theorem measurable_pValueFiltration_conformalTestMartingale
    {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    Measurable[pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas) n]
      (bettingMartingale f (conformalTransducer A Z τ) n) := by
  rw [show bettingMartingale f (conformalTransducer A Z τ) n = fun ω ↦
      ∏ k ∈ Finset.range n, f k (fun i : Fin k ↦ conformalTransducer A Z τ i ω)
        (conformalTransducer A Z τ k ω) from
    funext fun ω ↦ by rw [bettingMartingale_apply, bettingTrajectory_eq_prod]]
  let ℱ := pValueFiltration (conformalTransducer A Z τ)
    (measurable_conformalTransducer hA hZ_meas hτ_meas)
  let _ : MeasurableSpace Ω := ℱ n
  refine Finset.measurable_prod _ fun k hk ↦ ?_
  have hkm : ∀ j ≤ k, Measurable[ℱ n] (conformalTransducer A Z τ j) := fun j hj ↦
    measurable_iff_comap_le.mpr
      (le_iSup₂_of_le j (lt_of_le_of_lt hj (Finset.mem_range.mp hk)) le_rfl)
  exact (hf.measurable k).comp
    ((measurable_pi_iff.mpr fun i : Fin k ↦ hkm i.1 i.2.le).prodMk (hkm k le_rfl))

/-- Each round `n` of a conformal test martingale `bettingMartingale f (conformalTransducer A Z τ)`
is ambient-measurable. -/
theorem measurable_conformalTestMartingale {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    Measurable (bettingMartingale f (conformalTransducer A Z τ) n) :=
  @Measurable.mono Ω ℝ _ _ inferInstance inferInstance _
    (measurable_pValueFiltration_conformalTestMartingale hA hZ_meas hτ_meas hf n)
    ((pValueFiltration (conformalTransducer A Z τ)
      (measurable_conformalTransducer hA hZ_meas hτ_meas)).le n) le_rfl

/-- At time `n`, the natural wealth filtration generated by `S 0, ..., S n` is a sub-filtration of
the conformal p-value filtration `pValueFiltration`. -/
theorem conformalWealthFiltration_le_pValueFiltration {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    Filtration.natural (bettingMartingale f (conformalTransducer A Z τ))
        (fun k ↦ (measurable_conformalTestMartingale hA hZ_meas hτ_meas hf k).stronglyMeasurable)
        n ≤
      pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas) n :=
  filtration_natural_le
    (measurable_pValueFiltration_conformalTestMartingale hA hZ_meas hτ_meas hf) _ n

/-- Each round `n` of an extended conformal test martingale
`extBettingMartingaleReal F (conformalTransducer A Z τ)` is `pValueFiltration`-measurable. -/
theorem measurable_pValueFiltration_extConformalTestMartingale
    {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hF : IsExtBettingMartingale F) (n : ℕ) :
    Measurable[pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas) n]
      (extBettingMartingaleReal F (conformalTransducer A Z τ) n) := by
  let ℱ := pValueFiltration (conformalTransducer A Z τ)
    (measurable_conformalTransducer hA hZ_meas hτ_meas)
  let _ : MeasurableSpace Ω := ℱ n
  exact ENNReal.measurable_toReal.comp ((hF.measurable n).comp
    (measurable_pi_iff.mpr fun i : Fin n ↦
      measurable_iff_comap_le.mpr (le_iSup₂_of_le i.1 i.2 le_rfl)))

/-- Each round `n` of an extended conformal test martingale is ambient-measurable. -/
theorem measurable_extConformalTestMartingale {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) (n : ℕ) :
    Measurable (extBettingMartingaleReal F (conformalTransducer A Z τ) n) :=
  @Measurable.mono Ω ℝ _ _ inferInstance inferInstance _
    (measurable_pValueFiltration_extConformalTestMartingale hA hZ_meas hτ_meas hF n)
    ((pValueFiltration (conformalTransducer A Z τ)
      (measurable_conformalTransducer hA hZ_meas hτ_meas)).le n) le_rfl

/-- At time `n`, the natural wealth filtration generated by an extended conformal test martingale up
to time `n` is a sub-filtration of `pValueFiltration`. -/
theorem extConformalWealthFiltration_le_pValueFiltration {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) (n : ℕ) :
    Filtration.natural (extBettingMartingaleReal F (conformalTransducer A Z τ))
        (fun k ↦ (measurable_extConformalTestMartingale hA hZ_meas hτ_meas hF k).stronglyMeasurable)
        n ≤
      pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas) n :=
  filtration_natural_le
    (measurable_pValueFiltration_extConformalTestMartingale hA hZ_meas hτ_meas hF) _ n

end ConformalMeasurability

section EndToEndCTM
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {A : Multiset α → α → EReal} {Z : ℕ → Ω → α} {τ : ℕ → Ω → ℝ}
  (hA : IsNonconformityMeasure A) (hZ_meas : ∀ n, Measurable (Z n))
  (hZ_exch : TauCeti.Probability.Exchangeable P Z) (hτ_meas : ∀ n, Measurable (τ n))
  (hτ_indep : iIndepFun τ P) (hτ_unif : ∀ n, P.map (τ n) = uniformIccMeasure 0 1)
  (hZτ_indep : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P)
include hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
/-- End-to-end CTM validity (`main.tex:114-122`) for a sequential betting strategy `f`. -/
theorem isTestMartingale_conformalTestMartingale {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    ProbabilityTheory.IsTestMartingale (bettingMartingale f (conformalTransducer A Z τ))
      (pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas)) P :=
  isTestMartingale_bettingMartingale
    (isIIDUniformUnit_conformalTransducer hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep) hf
/-- Conditional expectation martingale property (`main.tex:105-111`, `118-122`) for a conformal test
martingale with respect to `pValueFiltration`. -/
theorem condExp_conformalTestMartingale_succ {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    P[bettingMartingale f (conformalTransducer A Z τ) (n + 1) |
        pValueFiltration (conformalTransducer A Z τ)
          (measurable_conformalTransducer hA hZ_meas hτ_meas) n] =ᵐ[P]
      bettingMartingale f (conformalTransducer A Z τ) n :=
  condExp_bettingMartingale_succ
    (isIIDUniformUnit_conformalTransducer hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep)
    hf n
/-- Conditional expectation martingale property (`main.tex:120`) for a conformal test martingale
with respect to its natural wealth filtration `σ(S_0, ..., S_n)`, proved via the tower property from
`pValueFiltration`. -/
theorem condExp_conformalTestMartingale_wealthFiltration_succ
    {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    P[bettingMartingale f (conformalTransducer A Z τ) (n + 1) |
        Filtration.natural (bettingMartingale f (conformalTransducer A Z τ))
          (fun k ↦ (measurable_conformalTestMartingale hA hZ_meas hτ_meas hf k).stronglyMeasurable)
          n] =ᵐ[P]
      bettingMartingale f (conformalTransducer A Z τ) n :=
  condExp_succ_of_subFiltration
    (isTestMartingale_conformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
      hZτ_indep hf)
    (Filtration.stronglyAdapted_natural _)
    (conformalWealthFiltration_le_pValueFiltration hA hZ_meas hτ_meas hf) n
/-- End-to-end CTM validity (`main.tex:118-122`) with respect to the natural wealth filtration
generated by the martingale itself. -/
theorem isTestMartingale_conformalTestMartingale_wealthFiltration
    {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hf : IsSequentialBettingStrategy f) :
    ProbabilityTheory.IsTestMartingale (bettingMartingale f (conformalTransducer A Z τ))
      (Filtration.natural (bettingMartingale f (conformalTransducer A Z τ))
        (fun k ↦ (measurable_conformalTestMartingale hA hZ_meas hτ_meas hf k).stronglyMeasurable))
      P :=
  isTestMartingale_of_subFiltration
    (isTestMartingale_conformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
      hZτ_indep hf)
    (Filtration.stronglyAdapted_natural _)
    (conformalWealthFiltration_le_pValueFiltration hA hZ_meas hτ_meas hf)
/-- Direct `main.tex:120` conditional expectation form `E[S_n | S_0, ..., S_{n-1}] = S_{n-1}` for
all `n ≥ 1`, expressed via `pValueFiltration S hS n`. -/
theorem condExp_conformalTestMartingale_pValueFiltration_wealth
    {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hf : IsSequentialBettingStrategy f)
    {n : ℕ} (hn : 1 ≤ n) :
    P[bettingMartingale f (conformalTransducer A Z τ) n |
        pValueFiltration (bettingMartingale f (conformalTransducer A Z τ))
          (measurable_conformalTestMartingale hA hZ_meas hτ_meas hf) n] =ᵐ[P]
      bettingMartingale f (conformalTransducer A Z τ) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pValueFiltration_succ_eq_filtration_natural]
  exact condExp_conformalTestMartingale_wealthFiltration_succ hA hZ_meas hZ_exch hτ_meas hτ_indep
    hτ_unif hZτ_indep hf m
/-- End-to-end e-process validity (`main.tex:124`) for a sequential betting strategy `f`. -/
theorem isEProcess_conformalTestMartingale {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    ProbabilityTheory.IsEProcess (bettingMartingale f (conformalTransducer A Z τ))
      (pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas)) P :=
  (isTestMartingale_conformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
    hf).isEProcess
/-- End-to-end Ville's inequality (`main.tex:126-130`) for a sequential betting strategy `f`. -/
theorem ville_inequality_conformalTestMartingale {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ n : ℕ, C ≤ bettingMartingale f (conformalTransducer A Z τ) n ω} ≤ 1 / C :=
  (isEProcess_conformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
    hf).measureReal_exists_ge_le (by linarith)
/-- Threshold-`100` false-alarm bound (`1%`, `main.tex:130`) for a sequential betting CTM. -/
theorem falseAlarm_conformalTestMartingale_threshold_100 {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    P.real {ω | ∃ n : ℕ, (100 : ℝ) ≤ bettingMartingale f (conformalTransducer A Z τ) n ω} ≤
      1 / 100 :=
  ville_inequality_conformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
    hf (by norm_num)
/-- End-to-end CTM validity for general `[0, ∞]`-valued betting martingales `F`. -/
theorem isTestMartingale_extConformalTestMartingale {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) :
    ProbabilityTheory.IsTestMartingale (extBettingMartingaleReal F (conformalTransducer A Z τ))
      (pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas)) P :=
  isTestMartingale_extBettingMartingaleReal
    (isIIDUniformUnit_conformalTransducer hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep) hF
/-- Conditional expectation martingale property (`main.tex:118-122`) for a general `[0, ∞]`-valued
conformal test martingale with respect to `pValueFiltration`. -/
theorem condExp_extConformalTestMartingale_succ {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) (n : ℕ) :
    P[extBettingMartingaleReal F (conformalTransducer A Z τ) (n + 1) |
        pValueFiltration (conformalTransducer A Z τ)
          (measurable_conformalTransducer hA hZ_meas hτ_meas) n] =ᵐ[P]
      extBettingMartingaleReal F (conformalTransducer A Z τ) n :=
  condExp_extBettingMartingaleReal_succ
    (isIIDUniformUnit_conformalTransducer hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep)
    hF n
/-- Conditional expectation martingale property (`main.tex:120`) for a general `[0, ∞]`-valued
conformal test martingale with respect to its natural wealth filtration `σ(S_0, ..., S_n)`. -/
theorem condExp_extConformalTestMartingale_wealthFiltration_succ
    {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hF : IsExtBettingMartingale F) (n : ℕ) :
    P[extBettingMartingaleReal F (conformalTransducer A Z τ) (n + 1) |
        Filtration.natural (extBettingMartingaleReal F (conformalTransducer A Z τ))
          (fun k ↦ (measurable_extConformalTestMartingale hA hZ_meas hτ_meas hF
            k).stronglyMeasurable) n] =ᵐ[P]
      extBettingMartingaleReal F (conformalTransducer A Z τ) n :=
  condExp_succ_of_subFiltration
    (isTestMartingale_extConformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
      hZτ_indep hF)
    (Filtration.stronglyAdapted_natural _)
    (extConformalWealthFiltration_le_pValueFiltration hA hZ_meas hτ_meas hF) n
/-- End-to-end CTM validity (`main.tex:118-122`) for a general `[0, ∞]`-valued betting martingale
with respect to its own natural wealth filtration. -/
theorem isTestMartingale_extConformalTestMartingale_wealthFiltration
    {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hF : IsExtBettingMartingale F) :
    ProbabilityTheory.IsTestMartingale (extBettingMartingaleReal F (conformalTransducer A Z τ))
      (Filtration.natural (extBettingMartingaleReal F (conformalTransducer A Z τ))
        (fun k ↦ (measurable_extConformalTestMartingale hA hZ_meas hτ_meas hF
          k).stronglyMeasurable)) P :=
  isTestMartingale_of_subFiltration
    (isTestMartingale_extConformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
      hZτ_indep hF)
    (Filtration.stronglyAdapted_natural _)
    (extConformalWealthFiltration_le_pValueFiltration hA hZ_meas hτ_meas hF)
/-- Direct `main.tex:120` conditional expectation form `E[S_n | S_0, ..., S_{n-1}] = S_{n-1}` for
a general `[0, ∞]`-valued conformal test martingale (`n ≥ 1`). -/
theorem condExp_extConformalTestMartingale_pValueFiltration_wealth
    {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hF : IsExtBettingMartingale F)
    {n : ℕ} (hn : 1 ≤ n) :
    P[extBettingMartingaleReal F (conformalTransducer A Z τ) n |
        pValueFiltration (extBettingMartingaleReal F (conformalTransducer A Z τ))
          (measurable_extConformalTestMartingale hA hZ_meas hτ_meas hF) n] =ᵐ[P]
      extBettingMartingaleReal F (conformalTransducer A Z τ) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pValueFiltration_succ_eq_filtration_natural]
  exact condExp_extConformalTestMartingale_wealthFiltration_succ hA hZ_meas hZ_exch hτ_meas hτ_indep
    hτ_unif hZτ_indep hF m
/-- End-to-end e-process validity (`main.tex:124`) for general `[0, ∞]`-valued betting martingales
`F`. -/
theorem isEProcess_extConformalTestMartingale {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) :
    ProbabilityTheory.IsEProcess (extBettingMartingaleReal F (conformalTransducer A Z τ))
      (pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas)) P :=
  (isTestMartingale_extConformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
    hZτ_indep hF).isEProcess
/-- End-to-end Ville's inequality for general `[0, ∞]`-valued betting martingales `F`. -/
theorem ville_inequality_extConformalTestMartingale {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ n : ℕ, C ≤ extBettingMartingaleReal F (conformalTransducer A Z τ) n ω} ≤
      1 / C :=
  (isEProcess_extConformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
    hF).measureReal_exists_ge_le (by linarith)
/-- Threshold-`100` false-alarm bound (`1%`) for general `[0, ∞]`-valued betting martingales `F`. -/
theorem falseAlarm_extConformalTestMartingale_threshold_100 {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) :
    P.real {ω | ∃ n : ℕ, (100 : ℝ) ≤ extBettingMartingaleReal F (conformalTransducer A Z τ) n ω} ≤
      1 / 100 :=
  ville_inequality_extConformalTestMartingale hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
    hF (by norm_num)
end EndToEndCTM

/-! ### 4. Subsection 8.1: Retraining Ville Procedure and 3-Fold Union Bound -/

/-- Multi-fold Ville union bound: for `m` test martingales `S j` and `C ≥ 1`,
`P(∃ j n, C ≤ S j n) ≤ m / C`. -/
theorem ville_union_bound_folds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {ℱ : Fin m → Filtration ℕ mΩ} {S : Fin m → ℕ → Ω → ℝ}
    (hS : ∀ j : Fin m, ProbabilityTheory.IsTestMartingale (S j) (ℱ j) P) {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ j : Fin m, ∃ n : ℕ, C ≤ S j n ω} ≤ (m : ℝ) / C := by
  have hCpos : 0 < C := by linarith
  have hle : P {ω | ∃ j : Fin m, ∃ n : ℕ, C ≤ S j n ω} ≤ ENNReal.ofReal ((m : ℝ) / C) := by
    rw [show {ω | ∃ j : Fin m, ∃ n : ℕ, C ≤ S j n ω} =
      ⋃ j : Fin m, {ω | ∃ n : ℕ, C ≤ S j n ω} by ext ω; simp]
    refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun j _ ↦
      (hS j).isEProcess.measure_exists_ge_le hCpos).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m), mul_one_div]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg m) hCpos.le))
/-- Three-fold retraining Ville bound (`main.tex:701`): false-alarm probability `≤ 3 / 100`. -/
theorem ville_three_folds_threshold_100 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Fin 3 → Filtration ℕ mΩ}
    {S : Fin 3 → ℕ → Ω → ℝ} (hS : ∀ j : Fin 3, ProbabilityTheory.IsTestMartingale (S j) (ℱ j) P) :
    P.real {ω | ∃ j : Fin 3, ∃ n : ℕ, (100 : ℝ) ≤ S j n ω} ≤ 3 / 100 := by
  simpa using ville_union_bound_folds hS (by norm_num : (1 : ℝ) ≤ 100)
section ThreeFolds
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {A₀ : Fin 3 → α → EReal} (hA₀ : ∀ j, Measurable (A₀ j))
  {Z : Fin 3 → ℕ → Ω → α} (hZ_meas : ∀ j n, Measurable (Z j n))
  (hZ_exch : ∀ j, TauCeti.Probability.Exchangeable P (Z j))
  {τ : Fin 3 → ℕ → Ω → ℝ} (hτ_meas : ∀ j n, Measurable (τ j n))
  (hτ_indep : ∀ j, iIndepFun (τ j) P) (hτ_unif : ∀ j n, P.map (τ j n) = uniformIccMeasure 0 1)
  (hZτ_indep : ∀ j, IndepFun (fun ω i ↦ Z j i ω) (fun ω i ↦ τ j i ω) P)
  {f : Fin 3 → (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hf : ∀ j, IsSequentialBettingStrategy (f j))
include hA₀ hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep hf
/-- End-to-end 3-fold inductive CTM calibration (`main.tex:692-701`): bound `≤ 3 / C`. -/
theorem inductiveCTM_three_folds_calibration {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ j : Fin 3, ∃ n : ℕ,
      C ≤ bettingMartingale (f j) (inductiveConformalTransducer (A₀ j) (Z j) (τ j)) n ω} ≤
      3 / C := by
  simpa using ville_union_bound_folds (ℱ := fun j ↦ pValueFiltration
    (inductiveConformalTransducer (A₀ j) (Z j) (τ j)) (measurable_conformalTransducer
      (isNonconformityMeasure_of_measurable (hA₀ j)) (hZ_meas j) (hτ_meas j)))
    (fun j ↦ isTestMartingale_bettingMartingale (isIIDUniformUnit_inductiveConformalTransducer
      (hA₀ j) (hZ_meas j) (hZ_exch j) (hτ_meas j) (hτ_indep j) (hτ_unif j) (hZτ_indep j)) (hf j)) hC
/-- Three-fold inductive CTM calibration at threshold `C = 100` (`main.tex:701`): `≤ 3 / 100`. -/
theorem inductiveCTM_three_folds_threshold_100 :
    P.real {ω | ∃ j : Fin 3, ∃ n : ℕ,
      (100 : ℝ) ≤ bettingMartingale (f j) (inductiveConformalTransducer (A₀ j) (Z j) (τ j)) n ω} ≤
      3 / 100 :=
  inductiveCTM_three_folds_calibration hA₀ hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep hf
    (by norm_num)
end ThreeFolds

/-! ### 5. Joint non-vacuity witness -/

private lemma eval_iid_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℕ → ℝ} (hg : Measurable g) (hmap : P.map g = iidUniformMeasure) :
    (∀ n, Measurable (fun ω ↦ g ω n)) ∧ iIndepFun (fun n ω ↦ g ω n) P ∧
      ∀ n, P.map (fun ω ↦ g ω n) = uniformIccMeasure 0 1 := by
  refine ⟨fun n ↦ (measurable_pi_apply n).comp hg, ?_, fun n ↦ by
    rw [show (fun ω ↦ g ω n) = (fun x : ℕ → ℝ ↦ x n) ∘ g from rfl,
      ← Measure.map_map (measurable_pi_apply n) hg, hmap]; exact Measure.infinitePi_map_eval _ n⟩
  have hi : iIndepFun (fun (n : ℕ) (x : ℕ → ℝ) ↦ x n) iidUniformMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformIccMeasure 0 1)
      (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢; intro S sets hsets
  rw [show (⋂ i ∈ S, (fun ω ↦ g ω i) ⁻¹' sets i) = g ⁻¹' (⋂ i ∈ S, (fun x : ℕ → ℝ ↦ x i) ⁻¹'
      sets i) by ext ω; simp, ← Measure.map_apply hg (Finset.measurableSet_biInter S fun i hi' ↦
      (measurable_pi_apply i) (hsets i hi')), hmap, hi S hsets]
  exact Finset.prod_congr rfl fun i hi' ↦ by
    rw [← hmap, Measure.map_apply hg ((measurable_pi_apply i) (hsets i hi'))]; rfl
/-- Joint non-vacuity witness on `(ℕ → ℝ) × (ℕ → ℝ)` with product IID `Uniform([0, 1])` law,
three distinct scoring functions `A₀ j x = |x - (j + 1) / 4|`, and `VLJ([1, 2])`. -/
theorem joint_nonvacuity_logSpace_and_retraining :
    let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := iidUniformMeasure.prod iidUniformMeasure
    let Z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun n ω ↦ ω.1 n
    let τ : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun n ω ↦ ω.2 n
    let A₀ : Fin 3 → ℝ → EReal := fun j x ↦ ((|x - ((j : ℝ) + 1) / 4| : ℝ) : EReal)
    let f := vljBettingStrategy ({1, 2} : Finset ℕ) stdGrid (1 / 100)
    IsProbabilityMeasure P ∧ TauCeti.Probability.Exchangeable P Z ∧
      P.real {ω | ∃ j : Fin 3, ∃ n : ℕ, (100 : ℝ) ≤
        bettingMartingale f (inductiveConformalTransducer (A₀ j) Z τ) n ω} ≤ 3 / 100 ∧
      P.real {ω | ∃ n : ℕ, Real.log 100 ≤
        logBettingMartingale f (inductiveConformalTransducer (A₀ 0) Z τ) n ω} ≤ 1 / 100 := by
  intro P Z τ A₀ f
  have _ := isProbabilityMeasure_iidUniformMeasure
  have hfst : P.map Prod.fst = iidUniformMeasure := by simp [P, Measure.map_fst_prod]
  have hsnd : P.map Prod.snd = iidUniformMeasure := by simp [P, Measure.map_snd_prod]
  obtain ⟨hZm, hZi, hZmap⟩ := eval_iid_of_map_eq measurable_fst hfst
  obtain ⟨hτm, hτi, hτmap⟩ := eval_iid_of_map_eq measurable_snd hsnd
  have hZe : TauCeti.Probability.Exchangeable P Z := exchangeable_of_iIndepFun_identDistrib hZi
    fun n ↦ ⟨(hZm n).aemeasurable, (hZm 0).aemeasurable, by rw [hZmap n, hZmap 0]⟩
  have hZτ : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by rw [hfst, hsnd]; exact Measure.map_id')
  have hA₀ : ∀ j : Fin 3, Measurable (A₀ j) := fun _ ↦ measurable_coe_real_ereal.comp
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hK : ∀ k ∈ ({1, 2} : Finset ℕ), 1 ≤ k := by decide
  have hf : IsSequentialBettingStrategy f :=
    isSequentialBettingStrategy_vljBettingStrategy hK (by norm_num) (by norm_num)
  exact ⟨inferInstance, hZe, inductiveCTM_three_folds_threshold_100 hA₀ (fun _ ↦ hZm) (fun _ ↦ hZe)
      (fun _ ↦ hτm) (fun _ ↦ hτi) (fun _ ↦ hτmap) (fun _ ↦ hZτ) (fun _ ↦ hf),
    ville_inequality_logBettingMartingale (isIIDUniformUnit_inductiveConformalTransducer (hA₀ 0)
      hZm hZe hτm hτi hτmap hZτ) hf (vljBettingStrategy_pos hK (by norm_num) (by norm_num))
      (by norm_num)⟩
end Papers.arxiv_2606_20859

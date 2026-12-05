module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.Composition
public import Papers.arxiv_2609_38668.ExceptionalFamily
public import Papers.arxiv_2609_38668.Transport

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Family-Conditioned Stream Bound, Budgets & Compression Error (`arXiv:2609.38668v1`)

Formalizes Theorem 6.3 (`\label{thm:stream}`, `\eqref{eq:streambound}`), the realised-trajectory
and uniform conditional noise budgets (Appendix D.4 `\eqref{eq:realised}` and Section 13.4
`\eqref{eq:budget}`, `\eqref{eq:budgetcond}`), and the compression error triangle bound
(Section 14.4) of Andrea Rondelli, *"Z-Sigil: A Public-Key Cryptosystem with Chained Selection
over a Fiber Bundle of Module-Lattice Keys"* (`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* **PMF probability combinators and margin equivalences**: `pmfProb`, `pmfProb_def`,
  `pmfProb_eq_toMeasure_real`, `pmfProb_mem_Icc`, `pmfProb_mono`, `pmfProb_map`,
  `pmfProb_bind_fintype`, `pmfProb_exists_mem_le`, `pmfProb_exists_le`,
  `natAbs_le_831_iff_abs_lt_832`, `four_mul_natAbs_add_two_lt_defaultQ_iff`,
  `decBlock_encBlock_of_real_margin`, `decStream_encStream_of_real_margin`.
* **Theorem 6.3 (`thm:stream`, `eq:streambound`)**: `streamRunFailPMF`, `streamRunFailPMF_def`,
  `streamAdversaryFailPMF`, `streamAdversaryFailPMF_def`,
  `streamAdversaryFailPMF_eq_streamRunFailPMF`, `keyGenPMF_snd_snd_eval_eq`,
  `keyGenPMF_exceptional_prob_le`, `keyGenPMF_secretError_exceptional_toMeasure_le`,
  `fixedGoodKey_stream_failure_prob_le`, `stream_failure_prob_le_of_threshold`,
  `stream_failure_prob_le_general`, `stream_failure_prob_le`,
  `stream_failure_prob_le_of_le_blocks`, `stream_failure_prob_le_of_adversary`,
  `stream_failure_prob_default_lt`.
* **Realised-trajectory & uniform noise budgets (`eq:realised`, `eq:budget`, `eq:budgetcond`)**:
  `realised_trajectory_block_failure_le`, `realised_trajectory_decStream_failure_le`,
  `realised_trajectory_failure_le`, `uniform_budget_failure_le`, `default_budget_cond_iff`,
  `default_budget_cond_bounds`, `default_budget_cond_3491`,
  `transported_keySqNorm_le_opNorm_sq`, `transported_keySqNorm_le_budget_of_good`.
* **Section 14.4 compression error bound**: `polyL1Norm`, `polyL1Norm_def`, `polyLinfNorm`,
  `polyLinfNorm_def`, `vecL1Norm`, `vecL1Norm_def`, `vecLinfNorm`, `vecLinfNorm_def`,
  `polyLinfNorm_sub_vecInner_le`, `polyLinfNorm_sub_vecInner_le_real`.
* **Non-vacuity**: `default_streamBound_nonvacuous`.

## Source correspondence

* Section 6.3, Theorem 6.3 (`\label{thm:stream}`, `\eqref{eq:streambound}`, lines 646–655):
  `streamRunFailPMF`, `streamAdversaryFailPMF`, `keyGenPMF_snd_snd_eval_eq`,
  `stream_failure_prob_*`.
* Section 13.4 (`\eqref{eq:budget}`, `\eqref{eq:budgetcond}`, lines 1077–1093) & Appendix D.4
  (`\eqref{eq:realised}`, line 1449): `realised_trajectory_*`, `uniform_budget_failure_le`,
  `default_budget_cond_*`, `transported_keySqNorm_*`.
* Section 14.4 (lines 1184–1187): `polyL1Norm`, `polyLinfNorm`, `vecL1Norm`, `vecLinfNorm`,
  `polyLinfNorm_sub_vecInner_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

open scoped Papers.arxiv_2609_38668

/-! ### Internal PMF and numerical helpers -/

section InternalHelpers

private lemma finPiPMF_zero_eq {α : Type*} (p : Fin 0 → PMF α) :
    finPiPMF p = PMF.pure finZeroElim := by
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_zero, PMF.pure_apply]
  split_ifs with h
  · rfl
  · exact absurd (Subsingleton.elim _ _) h

private lemma finPiPMF_succ_eq {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPiPMF p = (p 0).bind fun x ↦ (finPiPMF fun i ↦ p i.succ).map (Fin.cons x) := by
  classical
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hpt (x : α) : p 0 x * ((finPiPMF fun i ↦ p i.succ).map (Fin.cons x)) f =
      if x = f 0 then p 0 (f 0) * ∏ i : Fin m, p i.succ (f i.succ) else 0 := by
    rw [PMF.map_apply]
    split_ifs with hx
    · subst hx; congr 1
      refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans
        (by rw [finPiPMF_apply]; simp; rfl)
      simp [show f ≠ Fin.cons (f 0) g from fun h ↦
        hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
    · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
      simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
  simp_rw [hpt]
  rw [tsum_ite_eq]

private lemma finPiPMF_map_eval {α : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (j : Fin m), (finPiPMF p).map (· j) = p j
  | 0, _, j => Fin.elim0 j
  | m + 1, p, j => by
    rw [finPiPMF_succ_eq p]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [PMF.map_bind]
      have hconst : ∀ x : α,
          ((finPiPMF fun i ↦ p i.succ).map (@Fin.cons m (fun _ ↦ α) x)).map (fun f ↦ f 0) =
            PMF.pure x := fun x ↦ by
        rw [PMF.map_comp]
        have hfn : ((fun f : Fin (m + 1) → α ↦ f 0) ∘ @Fin.cons m (fun _ ↦ α) x) =
            Function.const (Fin m → α) x := funext fun _ ↦ rfl
        rw [hfn, PMF.map_const]
      simp_rw [hconst, PMF.bind_pure]
    · rw [PMF.map_bind]
      have hstep : ∀ x : α,
          ((finPiPMF fun i ↦ p i.succ).map (@Fin.cons m (fun _ ↦ α) x)).map
              (fun f ↦ f j'.succ) =
            (finPiPMF fun i ↦ p i.succ).map (· j') := fun x ↦ by
        rw [PMF.map_comp]
        exact congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f) (funext fun _ ↦ rfl)
      simp_rw [hstep, finPiPMF_map_eval (fun i ↦ p i.succ) j', PMF.bind_const]

private lemma exp_lt_two_zpow_of_lt {x : ℝ} (m : ℤ)
    (hx : x < (m : ℝ) * Real.log 2) : Real.exp x < (2 : ℝ) ^ m := by
  have h2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
  rw [h2]; exact Real.exp_lt_exp.mpr hx

private lemma exp_neg_sq_div_mono {a : ℝ} (η : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≤ v) :
    Real.exp (-a ^ 2 / ((η : ℝ) * (u : ℝ))) ≤ Real.exp (-a ^ 2 / ((η : ℝ) * (v : ℝ))) := by
  by_cases hη : η = 0
  · subst hη; simp
  · have hηpos : (0 : ℝ) < (η : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hη)
    have hupos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
    have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
    have huv' : (u : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr huv
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (mul_pos hηpos hvpos)
      (mul_pos hηpos hupos)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huv' hηpos.le) (sq_nonneg a)

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

end InternalHelpers

/-! ### PMF probability combinators and margin equivalences -/

section PmfProbAndMargins

/-- Real probability `Pr_{x ← P}[E x]` computed via Boolean pushforward `pmfAcceptProb` without
requiring a `MeasurableSpace` instance on `α`. -/
def pmfProb {α : Type*} (P : PMF α) (E : α → Prop) [DecidablePred E] : ℝ :=
  pmfAcceptProb (P.map fun x ↦ decide (E x))

/-- Definitional expansion of `pmfProb`. -/
theorem pmfProb_def {α : Type*} (P : PMF α) (E : α → Prop) [DecidablePred E] :
    pmfProb P E = pmfAcceptProb (P.map fun x ↦ decide (E x)) := by rfl

/-- `pmfProb P E` lies in `[0, 1]`. -/
theorem pmfProb_mem_Icc {α : Type*} (P : PMF α) (E : α → Prop) [DecidablePred E] :
    0 ≤ pmfProb P E ∧ pmfProb P E ≤ 1 :=
  pmfAcceptProb_mem_Icc _

/-- Nonnegativity of `pmfProb`. -/
theorem pmfProb_nonneg {α : Type*} (P : PMF α) (E : α → Prop) [DecidablePred E] :
    0 ≤ pmfProb P E :=
  (pmfProb_mem_Icc P E).1

/-- Upper bound `pmfProb P E ≤ 1`. -/
theorem pmfProb_le_one {α : Type*} (P : PMF α) (E : α → Prop) [DecidablePred E] :
    pmfProb P E ≤ 1 :=
  (pmfProb_mem_Icc P E).2

/-- On any discrete measurable space, `pmfProb P E` equals `P.toMeasure.real {x | E x}`. -/
theorem pmfProb_eq_toMeasure_real {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (P : PMF α) (E : α → Prop) [DecidablePred E] :
    pmfProb P E = P.toMeasure.real {x | E x} := by
  let f : α → Bool := fun x ↦ decide (E x)
  have hset : {x : α | E x} = f ⁻¹' {true} := by ext x; simp [f]
  rw [pmfProb_def, pmfAcceptProb_def, hset, Measure.real,
    ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    PMF.toMeasure_map f P Measurable.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton true)]

/-- Monotonicity of `pmfProb` on `P.support`. -/
theorem pmfProb_mono {α : Type*} (P : PMF α) (E F : α → Prop) [DecidablePred E]
    [DecidablePred F] (h : ∀ x ∈ P.support, E x → F x) :
    pmfProb P E ≤ pmfProb P F := by
  rw [pmfProb_def, pmfProb_def, pmfAcceptProb_def, pmfAcceptProb_def]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ P.support
  · by_cases hE : E x
    · simp [hE, h x hx hE]
    · simp [hE]
  · have hx0 : P x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [hx0]

/-- Functoriality of `pmfProb` under `PMF.map`. -/
theorem pmfProb_map {α β : Type*} (P : PMF α) (f : α → β) (E : β → Prop)
    [DecidablePred E] [DecidablePred fun x ↦ E (f x)] :
    pmfProb (P.map f) E = pmfProb P (fun x ↦ E (f x)) := by
  rw [pmfProb_def, pmfProb_def, PMF.map_comp]
  refine congrArg pmfAcceptProb (congrArg (fun g ↦ P.map g) (funext fun x ↦ ?_))
  by_cases hx : E (f x) <;> simp [hx]

/-- `pmfProb` of a `PMF.bind` over a `Fintype`. -/
theorem pmfProb_bind_fintype {α β : Type*} [Fintype α] (P : PMF α) (K : α → PMF β)
    (E : β → Prop) [DecidablePred E] :
    pmfProb (P.bind K) E = ∑ x : α, (P x).toReal * pmfProb (K x) E := by
  rw [pmfProb_def, PMF.map_bind, pmfAcceptProb_bind_fintype]
  simp_rw [pmfProb_def]

/-- Finite union bound for `pmfProb` over any `Finset`. -/
theorem pmfProb_exists_mem_le {α ι : Type*} (P : PMF α) (s : Finset ι)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    [DecidablePred fun x ↦ ∃ i ∈ s, E i x] :
    pmfProb P (fun x ↦ ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, pmfProb P (E i) := by
  rw [pmfProb_def, pmfAcceptProb_def]
  have hle : (P.map fun x ↦ decide (∃ i ∈ s, E i x)) true ≤
      ∑ i ∈ s, (P.map fun x ↦ decide (E i x)) true := by
    have hpt : ∀ x : α,
        (if true = decide (∃ i ∈ s, E i x) then P x else 0) ≤
          ∑ i ∈ s, if true = decide (E i x) then P x else 0 := fun x ↦ by
      by_cases hex : ∃ i ∈ s, E i x
      · rcases hex with ⟨i₀, hi₀, hEi⟩
        have htrue : decide (∃ i ∈ s, E i x) = true := decide_eq_true ⟨i₀, hi₀, hEi⟩
        have hdec : (if true = decide (∃ i ∈ s, E i x) then P x else 0) = P x := by
          simp [htrue]
        rw [hdec]
        calc P x = if true = decide (E i₀ x) then P x else 0 := by simp [decide_eq_true hEi]
          _ ≤ ∑ i ∈ s, if true = decide (E i x) then P x else 0 :=
            Finset.single_le_sum (f := fun i ↦ if true = decide (E i x) then P x else 0)
              (fun _ _ ↦ zero_le) hi₀
      · have hfalse : decide (∃ i ∈ s, E i x) = false := decide_eq_false hex
        have hdec : (if true = decide (∃ i ∈ s, E i x) then P x else 0) = 0 := by
          simp [hfalse]
        rw [hdec]
        exact zero_le
    calc (P.map fun x ↦ decide (∃ i ∈ s, E i x)) true
        = ∑' x : α, if true = decide (∃ i ∈ s, E i x) then P x else 0 := by
          rw [PMF.map_apply]
          exact tsum_congr fun x ↦ by split_ifs <;> rfl
      _ ≤ ∑' x : α, ∑ i ∈ s, if true = decide (E i x) then P x else 0 :=
          tsum_le_tsum hpt
      _ = ∑ i ∈ s, ∑' x : α, if true = decide (E i x) then P x else 0 := by
          rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      _ = ∑ i ∈ s, (P.map fun x ↦ decide (E i x)) true := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PMF.map_apply]
          exact tsum_congr fun x ↦ by split_ifs <;> rfl
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _)
    hle).trans_eq ?_
  rw [ENNReal.toReal_sum fun i _ ↦ PMF.apply_ne_top _ _]
  simp only [pmfProb_def, pmfAcceptProb_def]

/-- Finite union bound for `pmfProb` over any `Fintype`. -/
theorem pmfProb_exists_le {α ι : Type*} [Fintype ι] (P : PMF α)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    [DecidablePred fun x ↦ ∃ i : ι, E i x] :
    pmfProb P (fun x ↦ ∃ i : ι, E i x) ≤ ∑ i : ι, pmfProb P (E i) := by
  classical
  have hcongr : pmfProb P (fun x ↦ ∃ i : ι, E i x) =
      pmfProb P (fun x ↦ ∃ i ∈ (Finset.univ : Finset ι), E i x) := by
    refine le_antisymm ?_ ?_ <;> refine pmfProb_mono P _ _ fun x _ hx ↦ by
      simpa using hx
  exact hcongr ▸ pmfProb_exists_mem_le P Finset.univ E

/-- Conditioning bound on `pmfAcceptProb (P.bind K)` splitting along a good event `G`. -/
theorem pmfAcceptProb_bind_le_of_good {α : Type*} (P : PMF α) (G : α → Prop)
    [DecidablePred G] (K : α → PMF Bool) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ x ∈ P.support, G x → pmfAcceptProb (K x) ≤ c) :
    pmfAcceptProb (P.bind K) ≤ pmfProb P (fun x ↦ ¬ G x) + c := by
  rw [pmfAcceptProb_def, PMF.bind_apply]
  have hpt : ∀ x : α, P x * K x true ≤
      (if true = decide (¬ G x) then P x else 0) + P x * ENNReal.ofReal c := fun x ↦ by
    by_cases hx : x ∈ P.support
    · by_cases hGx : G x
      · have hle : K x true ≤ ENNReal.ofReal c := by
          have hgx := hgood x hx hGx
          rw [pmfAcceptProb_def] at hgx
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (K x) true)]
          exact ENNReal.ofReal_le_ofReal hgx
        exact le_add_of_nonneg_of_le zero_le (mul_le_mul_of_nonneg_left hle zero_le)
      · have hle : P x * K x true ≤ P x :=
          mul_le_of_le_one_right zero_le (PMF.coe_le_one (K x) true)
        refine hle.trans ?_
        have htrue : decide (¬ G x) = true := decide_eq_true hGx
        have hdec : (if true = decide (¬ G x) then P x else 0) = P x := by simp [htrue]
        rw [hdec]
        exact le_self_add
    · have hx0 : P x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [hx0]
  have hsum : (∑' x : α, P x * K x true) ≤
      (P.map fun x ↦ decide (¬ G x)) true + ENNReal.ofReal c := by
    calc (∑' x : α, P x * K x true)
        ≤ ∑' x : α, ((if true = decide (¬ G x) then P x else 0) + P x * ENNReal.ofReal c) :=
          tsum_le_tsum hpt
      _ = (∑' x : α, if true = decide (¬ G x) then P x else 0) +
            ∑' x : α, P x * ENNReal.ofReal c :=
          tsum_add
      _ = (P.map fun x ↦ decide (¬ G x)) true + (∑' x : α, P x) * ENNReal.ofReal c := by
          rw [PMF.map_apply, ENNReal.tsum_mul_right]
          congr 1
          exact tsum_congr fun x ↦ by split_ifs <;> rfl
      _ = (P.map fun x ↦ decide (¬ G x)) true + ENNReal.ofReal c := by
          rw [P.tsum_coe, one_mul]
  have hreal : ((∑' x : α, P x * K x true)).toReal ≤
      ((P.map fun x ↦ decide (¬ G x)) true + ENNReal.ofReal c).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      hsum
  refine hreal.trans_eq ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc, pmfProb_def, pmfAcceptProb_def]

/-- Uniform upper bound on `pmfAcceptProb (P.bind K)` from a support-wise bound. -/
theorem pmfAcceptProb_bind_le {α : Type*} (P : PMF α) (K : α → PMF Bool) {c : ℝ}
    (hK : ∀ x ∈ P.support, pmfAcceptProb (K x) ≤ c) :
    pmfAcceptProb (P.bind K) ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hc : 0 ≤ c := (pmfAcceptProb_mem_Icc (K x₀)).1.trans (hK x₀ hx₀)
  have h := pmfAcceptProb_bind_le_of_good P (fun _ ↦ True) K hc (fun x hx _ ↦ hK x hx)
  have hzero : pmfProb P (fun _ ↦ ¬ True) = 0 := by
    rw [pmfProb_def, pmfAcceptProb_def, PMF.map_apply]
    simp
  linarith

/-- Integer threshold equivalence `z.natAbs ≤ 831 ↔ |(z : ℝ)| < 832`. -/
theorem natAbs_le_831_iff_abs_lt_832 (z : ℤ) : z.natAbs ≤ 831 ↔ |(z : ℝ)| < 832 := by
  have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs]
  constructor
  · intro h
    have hlt : z.natAbs < 832 := by omega
    exact_mod_cast hlt
  · intro h
    have hlt : z.natAbs < 832 := by exact_mod_cast h
    omega

/-- At `q = 3329`, `4 * z.natAbs + 2 < 3329 ↔ |(z : ℝ)| < 832`. -/
theorem four_mul_natAbs_add_two_lt_defaultQ_iff (z : ℤ) :
    4 * z.natAbs + 2 < defaultQ ↔ |(z : ℝ)| < 832 := by
  have hq : 4 * z.natAbs + 2 < defaultQ ↔ z.natAbs ≤ 831 := by
    rw [defaultQ_eq]; omega
  exact hq.trans (natAbs_le_831_iff_abs_lt_832 z)

private lemma abs_lt_quarter_sub_half_of_four_mul_natAbs_add_two_lt {q : ℕ} {z : ℤ}
    (hz : 4 * z.natAbs + 2 < q) : |(z : ℝ)| < (q : ℝ) / 4 - 1 / 2 := by
  have hle : 4 * z.natAbs + 3 ≤ q := hz
  have hreal : ((4 * z.natAbs + 3 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
  have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  push_cast at hreal
  linarith

/-- Generalized block inversion for any real margin threshold `a` satisfying
`∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q` (covers both `q / 4 - 1 / 2` and `q = 3329,
a = 832`). -/
theorem decBlock_encBlock_of_real_margin {q n k : ℕ} [NeZero q] (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin k → NegacyclicRing q n)
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n)
    (κ m : Fin n → Bool) (a : ℝ)
    (hspec : ∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q)
    (hb : b = A *ᵥ redModqVec q n s_int + redModqVec q n e_int)
    (hmargin : ∀ c : Fin n,
      |(intCoeffEquiv n hn (unreducedError s_int e_int r_int f_int g_int) c : ℝ)| < a) :
    decBlock hn (redModqVec q n s_int) κ
      (encBlock hn A b (redModqVec q n r_int) (redModqVec q n f_int)
        (redModq q n g_int) κ m) = m :=
  decBlock_encBlock_of_margin hn A b s_int e_int r_int f_int g_int κ m hb
    fun c ↦ abs_lt_quarter_sub_half_of_four_mul_natAbs_add_two_lt (hspec _ (hmargin c))

/-- Generalized stream inversion for any real margin threshold `a` satisfying
`∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q`. -/
theorem decStream_encStream_of_real_margin {q n k T L : ℕ} [NeZero q] (hn : 1 ≤ n)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (s_int e_int : Fin T → Fin k → NegacyclicIntRing n)
    (r_int f_int : Fin L → Fin k → NegacyclicIntRing n) (g_int : Fin L → NegacyclicIntRing n)
    (m : Fin L → Fin n → Bool) (a : ℝ)
    (hspec : ∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q)
    (hb : ∀ t, b t = A *ᵥ redModqVec q n (s_int t) + redModqVec q n (e_int t))
    (hmargin : ∀ i : Fin L, ∀ c : Fin n,
      |(intCoeffEquiv n hn
        (unreducedError (s_int (blockSelector H iv m i)) (e_int (blockSelector H iv m i))
          (r_int i) (f_int i) (g_int i)) c : ℝ)| < a) :
    let c := encStream hn H iv A b (fun i ↦ redModqVec q n (r_int i))
      (fun i ↦ redModqVec q n (f_int i)) (fun i ↦ redModq q n (g_int i)) m
    let s := fun t ↦ redModqVec q n (s_int t)
    (∀ j ≤ L, decStreamState hn H iv s c j = chainState H iv m j) ∧
    (∀ i : Fin L,
      H.fibre (decStreamState hn H iv s c i.val) = blockSelector H iv m i ∧
      H.mask (decStreamState hn H iv s c i.val) = blockMask H iv m i ∧
      decStream hn H iv s c i = m i) :=
  decStream_encStream_of_margin hn H iv A b s_int e_int r_int f_int g_int m hb
    fun i c ↦ abs_lt_quarter_sub_half_of_four_mul_natAbs_add_two_lt (hspec _ (hmargin i c))

end PmfProbAndMargins

/-! ### Theorem 6.3 (`thm:stream`, `eq:streambound`): Family-conditioned stream bound -/

section Theorem63

/-- Stream decoding-failure experiment (`\label{thm:stream}`): samples `(A, b, s, e) ← keyGenPMF`,
runs public-key-dependent chooser `D (A, b)` to obtain `(full, iv)`, samples fresh block coins,
and returns `true` iff any decrypted stream block disagrees with `full`. -/
def streamRunFailPMF (q n k T η L : ℕ) [NeZero q] [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (D : PublicKey q n k T → PMF ((Fin L → Fin n → Bool) × (Fin 32 → UInt8))) : PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (keyGenPMF q n k T η).bind fun ⟨A, b, s_int, _e_int⟩ ↦
    (D (A, b)).bind fun ⟨full, iv⟩ ↦
      (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map fun coins ↦
        decide (∃ i : Fin L, decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
          (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
            (fun p ↦ redModqVec q n (coins p).2.1)
            (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i)

/-- Definitional expansion of `streamRunFailPMF`. -/
theorem streamRunFailPMF_def (q n k T η L : ℕ) [NeZero q] [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (D : PublicKey q n k T → PMF ((Fin L → Fin n → Bool) × (Fin 32 → UInt8))) :
    streamRunFailPMF q n k T η L H D =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (keyGenPMF q n k T η).bind fun ⟨A, b, s_int, _e_int⟩ ↦
        (D (A, b)).bind fun ⟨full, iv⟩ ↦
          (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map fun coins ↦
            decide (∃ i : Fin L, decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
              (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
                (fun p ↦ redModqVec q n (coins p).2.1)
                (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i) := by rfl

/-- Stream failure experiment for a public-key-dependent payload chooser `A₁` with independent
uniform nonce `iv` and independent uniform leading plaintext blocks `pad` (Theorem 6.3). -/
def streamAdversaryFailPMF (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF (Fin ℓ → Fin n → Bool)) : PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (keyGenPMF q n k T η).bind fun ⟨A, b, s_int, _e_int⟩ ↦
    (A₁ (A, b)).bind fun m ↦
      (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
          let full := prependBlocks pad m
          (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF n k η hn).map fun coins ↦
            decide (∃ i : Fin (ν + ℓ),
              decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
                (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
                  (fun p ↦ redModqVec q n (coins p).2.1)
                  (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i)

/-- Definitional expansion of `streamAdversaryFailPMF`. -/
theorem streamAdversaryFailPMF_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF (Fin ℓ → Fin n → Bool)) :
    streamAdversaryFailPMF q n k T η ν ℓ H A₁ =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (keyGenPMF q n k T η).bind fun ⟨A, b, s_int, _e_int⟩ ↦
        (A₁ (A, b)).bind fun m ↦
          (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
            (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
              let full := prependBlocks pad m
              (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF n k η hn).map fun coins ↦
                decide (∃ i : Fin (ν + ℓ),
                  decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
                    (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
                      (fun p ↦ redModqVec q n (coins p).2.1)
                      (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i) := by rfl

/-- `streamAdversaryFailPMF` is an instance of `streamRunFailPMF` with `L = ν + ℓ`. -/
theorem streamAdversaryFailPMF_eq_streamRunFailPMF (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF (Fin ℓ → Fin n → Bool)) :
    streamAdversaryFailPMF q n k T η ν ℓ H A₁ =
      streamRunFailPMF q n k T η (ν + ℓ) H
        (fun pk ↦ (A₁ pk).bind fun m ↦
          (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
            (uniformPMF (Fin ν → Fin n → Bool)).map fun pad ↦
              (prependBlocks pad m, iv)) := by
  simp only [streamAdversaryFailPMF_def, streamRunFailPMF_def, PMF.bind_bind, PMF.bind_map]
  rfl

/-- Marginalizing `(A, b, s, e) ← keyGenPMF q n k T η` to `(s t, e t)` yields `keyPairPMF`. -/
theorem keyGenPMF_snd_snd_eval_eq (q n k T η : ℕ) [NeZero q] [NeZero n] (t : Fin T) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (keyGenPMF q n k T η).map (fun x ↦ (x.2.2.1 t, x.2.2.2 t)) = keyPairPMF n k η hn := by
  intro hn
  rw [keyGenPMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  have he : ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s ↦
      (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun e ↦ (s t, e t)) =
      ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun s ↦ s t).bind fun s_t ↦
        ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun e ↦ e t).map
          fun e_t ↦ (s_t, e_t) := by
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  change ((finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s ↦
    (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun e ↦ (s t, e t)) =
    keyPairPMF n k η hn
  rw [he, finPiPMF_map_eval, keyPairPMF_def]

/-- Exceptional-family union bound over the `T` fibres in `keyGenPMF` via `pmfProb`. -/
theorem keyGenPMF_exceptional_prob_le (q n k T η S₀ : ℕ) [NeZero q] [NeZero n] :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    pmfProb (keyGenPMF q n k T η)
        (fun x ↦ ∃ t : Fin T, S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real
        {se | S₀ ≤ keySqNorm k n hn se.1 se.2} := by
  intro hn
  have h1 : pmfProb (keyGenPMF q n k T η)
      (fun x ↦ ∃ t : Fin T, S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) ≤
      ∑ t : Fin T, pmfProb (keyGenPMF q n k T η)
        (fun x ↦ S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) :=
    pmfProb_exists_le (keyGenPMF q n k T η)
      (fun t x ↦ S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t))
  have h2 : ∀ t : Fin T,
      pmfProb (keyGenPMF q n k T η)
        (fun x ↦ S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) =
      (keyPairPMF n k η hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} := fun t ↦ by
    have hmap : pmfProb (keyGenPMF q n k T η)
        (fun x ↦ S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) =
        pmfProb ((keyGenPMF q n k T η).map fun x ↦ (x.2.2.1 t, x.2.2.2 t))
          (fun se ↦ S₀ ≤ keySqNorm k n hn se.1 se.2) :=
      (pmfProb_map (keyGenPMF q n k T η) (fun x ↦ (x.2.2.1 t, x.2.2.2 t))
        (fun se ↦ S₀ ≤ keySqNorm k n hn se.1 se.2)).symm
    rw [hmap, keyGenPMF_snd_snd_eval_eq q n k T η t, pmfProb_eq_toMeasure_real]
  calc pmfProb (keyGenPMF q n k T η)
        (fun x ↦ ∃ t : Fin T, S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t))
      ≤ ∑ t : Fin T, pmfProb (keyGenPMF q n k T η)
          (fun x ↦ S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) := h1
    _ = ∑ _t : Fin T, (keyPairPMF n k η hn).toMeasure.real
          {se | S₀ ≤ keySqNorm k n hn se.1 se.2} := Finset.sum_congr rfl fun t _ ↦ h2 t
    _ = (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real
          {se | S₀ ≤ keySqNorm k n hn se.1 se.2} := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Measure-space form of the `T`-key exceptional-family union bound on the `(s, e)` marginal. -/
theorem keyGenPMF_secretError_exceptional_toMeasure_le (q n k T η S₀ : ℕ) [NeZero q] [NeZero n] :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    ((keyGenPMF q n k T η).map fun x ↦ (x.2.2.1, x.2.2.2)).toMeasure.real
        {se : (Fin T → Fin k → NegacyclicIntRing n) × (Fin T → Fin k → NegacyclicIntRing n) |
          ∃ t : Fin T, S₀ ≤ keySqNorm k n hn (se.1 t) (se.2 t)} ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real
        {se | S₀ ≤ keySqNorm k n hn se.1 se.2} := by
  intro hn
  rw [← pmfProb_eq_toMeasure_real, pmfProb_map]
  exact keyGenPMF_exceptional_prob_le q n k T η S₀

/-- Fixed good-key stream failure bound (Theorem 6.3 inner step): given `b t = A s_t + e_t`,
`∀ t, keySqNorm s_t e_t < S₀` (so `S_{t_i} + 1 ≤ S₀`), and margin threshold `a`, the fresh-coin
stream decoding-failure probability is at most `2 * L * n * exp (-a^2 / (η * S₀))`. -/
theorem fixedGoodKey_stream_failure_prob_le {q n k T η L S₀ : ℕ} [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (s_int e_int : Fin T → Fin k → NegacyclicIntRing n)
    (full : Fin L → Fin n → Bool) (iv : Fin 32 → UInt8)
    (hS₀ : 0 < S₀) {a : ℝ} (ha : 0 ≤ a)
    (hspec : ∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q)
    (hb : ∀ t : Fin T, b t = A *ᵥ redModqVec q n (s_int t) + redModqVec q n (e_int t))
    (hgood : ∀ t : Fin T,
      keySqNorm k n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) (s_int t) (e_int t) < S₀) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).toMeasure.real
        {coins | ∃ i : Fin L, decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
          (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
            (fun p ↦ redModqVec q n (coins p).2.1)
            (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i} ≤
      2 * (L : ℝ) * (n : ℝ) * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
  classical
  intro hn
  let P := finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn
  let failCoin := fun (i : Fin L) (c : Fin n)
      (coin : (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
        NegacyclicIntRing n) ↦
    a ≤ |(intCoeffEquiv n hn (unreducedError
      (s_int (blockSelector H iv full i)) (e_int (blockSelector H iv full i))
      coin.1 coin.2.1 coin.2.2) c : ℝ)|
  rw [← pmfProb_eq_toMeasure_real]
  have hmono : pmfProb P (fun coins ↦ ∃ i : Fin L,
      decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
        (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
          (fun p ↦ redModqVec q n (coins p).2.1)
          (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i) ≤
      pmfProb P (fun coins ↦ ∃ i : Fin L, ∃ c : Fin n, failCoin i c (coins i)) := by
    refine pmfProb_mono P _ _ fun coins _ hfail ↦ ?_
    by_contra hnone
    push Not at hnone
    have hmargin : ∀ i : Fin L, ∀ c : Fin n,
        |(intCoeffEquiv n hn (unreducedError
          (s_int (blockSelector H iv full i)) (e_int (blockSelector H iv full i))
          (coins i).1 (coins i).2.1 (coins i).2.2) c : ℝ)| < a := fun i c ↦
      lt_of_not_ge (hnone i c)
    have hok := (decStream_encStream_of_real_margin hn H iv A b s_int e_int
      (fun p ↦ (coins p).1) (fun p ↦ (coins p).2.1) (fun p ↦ (coins p).2.2)
      full a hspec hb hmargin).2
    rcases hfail with ⟨i, hi⟩
    exact hi (hok i).2.2
  have hunion : pmfProb P (fun coins ↦ ∃ i : Fin L, ∃ c : Fin n, failCoin i c (coins i)) ≤
      ∑ i : Fin L, ∑ c : Fin n, pmfProb P (fun coins ↦ failCoin i c (coins i)) := by
    refine (pmfProb_exists_le P fun i coins ↦ ∃ c : Fin n, failCoin i c (coins i)).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ pmfProb_exists_le P fun c coins ↦ failCoin i c (coins i)
  have hterm : ∀ (i : Fin L) (c : Fin n),
      pmfProb P (fun coins ↦ failCoin i c (coins i)) ≤
        2 * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := fun i c ↦ by
    have hmap : pmfProb P (fun coins ↦ failCoin i c (coins i)) =
        pmfProb (P.map (· i)) (fun coin ↦ failCoin i c coin) :=
      (pmfProb_map P (· i) (fun coin ↦ failCoin i c coin)).symm
    rw [hmap]
    change pmfProb ((finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map (· i))
      (fun coin ↦ failCoin i c coin) ≤ _
    rw [finPiPMF_map_eval, pmfProb_eq_toMeasure_real]
    have htail := fixedKeyError_tail hn η (s_int (blockSelector H iv full i))
      (e_int (blockSelector H iv full i)) c ha
    have hexp : Real.exp (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn
        (s_int (blockSelector H iv full i))
        (e_int (blockSelector H iv full i)) : ℝ) + 1))) ≤
        Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
      have hsle : keySqNorm k n hn (s_int (blockSelector H iv full i))
          (e_int (blockSelector H iv full i)) + 1 ≤ S₀ :=
        hgood (blockSelector H iv full i)
      exact_mod_cast exp_neg_sq_div_mono (a := a) η (Nat.succ_pos _) hS₀ hsle
    exact htail.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  calc pmfProb P (fun coins ↦ ∃ i : Fin L,
        decStream hn H iv (fun t ↦ redModqVec q n (s_int t))
          (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
            (fun p ↦ redModqVec q n (coins p).2.1)
            (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i)
      ≤ ∑ i : Fin L, ∑ c : Fin n, pmfProb P (fun coins ↦ failCoin i c (coins i)) :=
        hmono.trans hunion
    _ ≤ ∑ _i : Fin L, ∑ _c : Fin n, 2 * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hterm i c
    _ = 2 * (L : ℝ) * (n : ℝ) * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Theorem 6.3 (`\label{thm:stream}`, `\eqref{eq:streambound}`), parametric form: for any
key-norm threshold `S₀ > 0` and margin threshold `a ≥ 0` satisfying
`∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q`. -/
theorem stream_failure_prob_le_of_threshold (q n k T η L S₀ : ℕ) [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (D : PublicKey q n k T → PMF ((Fin L → Fin n → Bool) × (Fin 32 → UInt8)))
    (hS₀ : 0 < S₀) {a : ℝ} (ha : 0 ≤ a)
    (hspec : ∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    pmfAcceptProb (streamRunFailPMF q n k T η L H D) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} +
        2 * (L : ℝ) * (n : ℝ) * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
  classical
  intro hn
  let G : Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin T → Fin k → NegacyclicRing q n) ×
      (Fin T → Fin k → NegacyclicIntRing n) × (Fin T → Fin k → NegacyclicIntRing n) → Prop :=
    fun x ↦ ∀ t : Fin T, keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t) < S₀
  let K := fun x : Matrix (Fin k) (Fin k) (NegacyclicRing q n) ×
      (Fin T → Fin k → NegacyclicRing q n) × (Fin T → Fin k → NegacyclicIntRing n) ×
      (Fin T → Fin k → NegacyclicIntRing n) ↦
    (D (x.1, x.2.1)).bind fun ⟨full, iv⟩ ↦
      (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map fun coins ↦
        decide (∃ i : Fin L, decStream hn H iv (fun t ↦ redModqVec q n (x.2.2.1 t))
          (encStream hn H iv x.1 x.2.1 (fun p ↦ redModqVec q n (coins p).1)
            (fun p ↦ redModqVec q n (coins p).2.1)
            (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i)
  have hc : 0 ≤ 2 * (L : ℝ) * (n : ℝ) * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by positivity
  have hgood : ∀ x ∈ (keyGenPMF q n k T η).support, G x →
      pmfAcceptProb (K x) ≤
        2 * (L : ℝ) * (n : ℝ) * Real.exp (-a ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
    rintro ⟨A, b, s_int, e_int⟩ hx hGx
    have hsupp := (mem_support_keyGenPMF q n k T η (A, b, s_int, e_int)).mp hx
    refine pmfAcceptProb_bind_le (D (A, b)) _ ?_
    rintro ⟨full, iv⟩ _
    change pmfProb (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn) _ ≤ _
    rw [pmfProb_eq_toMeasure_real]
    exact fixedGoodKey_stream_failure_prob_le H A b s_int e_int full iv hS₀ ha hspec
      hsupp.1 hGx
  have hbind := pmfAcceptProb_bind_le_of_good (keyGenPMF q n k T η) G K hc hgood
  have hnotG : pmfProb (keyGenPMF q n k T η) (fun x ↦ ¬ G x) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real
        {se | S₀ ≤ keySqNorm k n hn se.1 se.2} := by
    have hle : pmfProb (keyGenPMF q n k T η) (fun x ↦ ¬ G x) ≤
        pmfProb (keyGenPMF q n k T η)
          (fun x ↦ ∃ t : Fin T, S₀ ≤ keySqNorm k n hn (x.2.2.1 t) (x.2.2.2 t)) := by
      refine pmfProb_mono _ _ _ fun x _ hx ↦ ?_
      dsimp only [G] at hx
      push Not at hx
      exact hx
    exact hle.trans (keyGenPMF_exceptional_prob_le q n k T η S₀)
  rw [streamRunFailPMF_def]
  change pmfAcceptProb ((keyGenPMF q n k T η).bind K) ≤ _
  exact hbind.trans (add_le_add hnotG le_rfl)

/-- Theorem 6.3 (`\label{thm:stream}`) for any modulus `q ≥ 2`, using margin `q / 4 - 1 / 2`. -/
theorem stream_failure_prob_le_general (q n k T η L S₀ : ℕ) [NeZero q] [NeZero n]
    (hq : 2 ≤ q) {State : Type*} (H : DomainHash State n T)
    (D : PublicKey q n k T → PMF ((Fin L → Fin n → Bool) × (Fin 32 → UInt8)))
    (hS₀ : 0 < S₀) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    pmfAcceptProb (streamRunFailPMF q n k T η L H D) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} +
        2 * (L : ℝ) * (n : ℝ) *
          Real.exp (-((q : ℝ) / 4 - 1 / 2) ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
  have ha : 0 ≤ (q : ℝ) / 4 - 1 / 2 := by
    have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hspec : ∀ z : ℤ, |(z : ℝ)| < (q : ℝ) / 4 - 1 / 2 → 4 * z.natAbs + 2 < q := fun z hz ↦ by
    have habs : (z.natAbs : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact_mod_cast (show ((4 * z.natAbs + 2 : ℕ) : ℝ) < (q : ℝ) by push_cast; linarith)
  exact stream_failure_prob_le_of_threshold q n k T η L S₀ H D hS₀ ha hspec

/-- Theorem 6.3 (`\label{thm:stream}`, `\eqref{eq:streambound}`): exact bound at `q = 3329` with
margin threshold `a = 832`. -/
theorem stream_failure_prob_le (n k T η L S₀ : ℕ) [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (D : PublicKey defaultQ n k T → PMF ((Fin L → Fin n → Bool) × (Fin 32 → UInt8)))
    (hS₀ : 0 < S₀) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    pmfAcceptProb (streamRunFailPMF defaultQ n k T η L H D) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} +
        2 * (L : ℝ) * (n : ℝ) * Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * (S₀ : ℝ))) :=
  stream_failure_prob_le_of_threshold defaultQ n k T η L S₀ H D hS₀ (by norm_num)
    fun z hz ↦ (four_mul_natAbs_add_two_lt_defaultQ_iff z).mpr hz

/-- Theorem 6.3 (`\label{thm:stream}`, `\eqref{eq:streambound}`) for at most `L` transmitted
blocks (`L' ≤ L`). -/
theorem stream_failure_prob_le_of_le_blocks (n k T η L' L S₀ : ℕ) [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (D : PublicKey defaultQ n k T → PMF ((Fin L' → Fin n → Bool) × (Fin 32 → UInt8)))
    (hL : L' ≤ L) (hS₀ : 0 < S₀) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    pmfAcceptProb (streamRunFailPMF defaultQ n k T η L' H D) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} +
        2 * (L : ℝ) * (n : ℝ) * Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
  intro hn
  refine (stream_failure_prob_le n k T η L' S₀ H D hS₀).trans ?_
  have hL' : (L' : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  gcongr

/-- Theorem 6.3 (`\label{thm:stream}`, `\eqref{eq:streambound}`) for the full adversary game
`streamAdversaryFailPMF` with `ν` leading blocks and `ℓ` payload blocks (`ν + ℓ ≤ L`). -/
theorem stream_failure_prob_le_of_adversary (n k T η ν ℓ L S₀ : ℕ) [NeZero n] {State : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey defaultQ n k T → PMF (Fin ℓ → Fin n → Bool))
    (hL : ν + ℓ ≤ L) (hS₀ : 0 < S₀) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    pmfAcceptProb (streamAdversaryFailPMF defaultQ n k T η ν ℓ H A₁) ≤
      (T : ℝ) * (keyPairPMF n k η hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} +
        2 * (L : ℝ) * (n : ℝ) * Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * (S₀ : ℝ))) := by
  rw [streamAdversaryFailPMF_eq_streamRunFailPMF]
  exact stream_failure_prob_le_of_le_blocks n k T η (ν + ℓ) L S₀ H _ hL hS₀

/-- Numerical instantiation of Theorem 6.3 (`\label{thm:stream}`, line 651) at default parameters
`T = 16, L = 64, n = 256, k = 3, η = 2, S₀ = 2400`: `Pr(any decoding failure) < 2 ^ (-192)`. -/
theorem stream_failure_prob_default_lt {State : Type*} (H : DomainHash State defaultN defaultT)
    (D : PublicKey defaultQ defaultN defaultK defaultT →
      PMF ((Fin 64 → Fin defaultN → Bool) × (Fin 32 → UInt8))) :
    pmfAcceptProb (streamRunFailPMF defaultQ defaultN defaultK defaultT defaultEta 64 H D) <
      (2 : ℝ) ^ (-192 : ℤ) := by
  have hmain := stream_failure_prob_le defaultN defaultK defaultT defaultEta 64 2400 H D (by decide)
  have hpow194 : (2 : ℝ) ^ (-194 : ℤ) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
    rw [show (-194 : ℤ) = -2 + (-192 : ℤ) by omega, zpow_add₀ two_ne_zero]; norm_num
  have hfam : (defaultT : ℝ) * (keyPairPMF defaultN defaultK defaultEta
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne defaultN))).toMeasure.real
      {se | 2400 ≤ keySqNorm defaultK defaultN
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne defaultN)) se.1 se.2} <
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
    rw [defaultT_eq, defaultEta_eq, show ((16 : ℕ) : ℝ) = (16 : ℝ) by norm_num]
    exact default_exceptional_family_bound.trans_eq hpow194
  have hexp : Real.exp (-(832 : ℝ) ^ 2 / ((2 : ℝ) * (2400 : ℝ))) < (2 : ℝ) ^ (-208 : ℤ) :=
    exp_lt_two_zpow_of_lt (-208) (by linarith [Real.log_two_lt_d9])
  have hnoise : 2 * ((64 : ℕ) : ℝ) * (defaultN : ℝ) *
      Real.exp (-(832 : ℝ) ^ 2 / ((defaultEta : ℝ) * ((2400 : ℕ) : ℝ))) <
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
    have hpow208 : 2 * (64 : ℝ) * (256 : ℝ) * (2 : ℝ) ^ (-208 : ℤ) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
      rw [show (-208 : ℤ) = -16 + (-192 : ℤ) by omega, zpow_add₀ two_ne_zero]
      norm_num
    rw [defaultN_eq, defaultEta_eq]
    push_cast
    linarith
  calc pmfAcceptProb (streamRunFailPMF defaultQ defaultN defaultK defaultT defaultEta 64 H D)
      ≤ (defaultT : ℝ) * (keyPairPMF defaultN defaultK defaultEta
          (Nat.one_le_iff_ne_zero.mpr (NeZero.ne defaultN))).toMeasure.real
          {se | 2400 ≤ keySqNorm defaultK defaultN
            (Nat.one_le_iff_ne_zero.mpr (NeZero.ne defaultN)) se.1 se.2} +
          2 * ((64 : ℕ) : ℝ) * (defaultN : ℝ) *
            Real.exp (-(832 : ℝ) ^ 2 / ((defaultEta : ℝ) * ((2400 : ℕ) : ℝ))) := hmain
    _ < (1 / 4 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) + (1 / 2 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) :=
        add_lt_add hfam hnoise
    _ < (2 : ℝ) ^ (-192 : ℤ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-192 : ℤ) := by positivity
        linarith

end Theorem63

/-! ### Realised-trajectory and uniform conditional noise budgets (`eq:realised`, `eq:budget`) -/

section RealisedAndUniformBudgets

/-- Realised-trajectory block-wise failure bound (Appendix D.4, `\eqref{eq:realised}`): holds
for arbitrary fixed integer representatives `(s_seq i, e_seq i)` along the trajectory with
`b (t_i) = A s_seq i + e_seq i (mod q)`, without assuming independence across key coordinates. -/
theorem realised_trajectory_block_failure_le {q n k T η L : ℕ} [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (iv : Fin 32 → UInt8) (full : Fin L → Fin n → Bool)
    (s_seq e_seq : Fin L → Fin k → NegacyclicIntRing n)
    {a : ℝ} (ha : 0 ≤ a)
    (hspec : ∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q)
    (hb : ∀ i : Fin L, b (blockSelector H iv full i) =
      A *ᵥ redModqVec q n (s_seq i) + redModqVec q n (e_seq i)) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).toMeasure.real
        {coins | ∃ i : Fin L,
          decBlock hn (redModqVec q n (s_seq i)) (blockMask H iv full i)
            (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
              (fun p ↦ redModqVec q n (coins p).2.1)
              (fun p ↦ redModq q n (coins p).2.2) full i) ≠ full i} ≤
      min 1 (2 * (n : ℝ) * ∑ i : Fin L, Real.exp
        (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1)))) := by
  classical
  intro hn
  let P := finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn
  let failCoin := fun (i : Fin L) (c : Fin n)
      (coin : (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
        NegacyclicIntRing n) ↦
    a ≤ |(intCoeffEquiv n hn
      (unreducedError (s_seq i) (e_seq i) coin.1 coin.2.1 coin.2.2) c : ℝ)|
  rw [← pmfProb_eq_toMeasure_real]
  refine le_min (pmfProb_le_one P _) ?_
  have hmono : pmfProb P (fun coins ↦ ∃ i : Fin L,
      decBlock hn (redModqVec q n (s_seq i)) (blockMask H iv full i)
        (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
          (fun p ↦ redModqVec q n (coins p).2.1)
          (fun p ↦ redModq q n (coins p).2.2) full i) ≠ full i) ≤
      pmfProb P (fun coins ↦ ∃ i : Fin L, ∃ c : Fin n, failCoin i c (coins i)) := by
    refine pmfProb_mono P _ _ fun coins _ ⟨i, hi⟩ ↦ ?_
    by_contra hnone
    push Not at hnone
    have hmargin : ∀ c : Fin n,
        |(intCoeffEquiv n hn
          (unreducedError (s_seq i) (e_seq i) (coins i).1 (coins i).2.1 (coins i).2.2) c :
          ℝ)| < a := fun c ↦ lt_of_not_ge (hnone i c)
    have hok := decBlock_encBlock_of_real_margin hn A (b (blockSelector H iv full i))
      (s_seq i) (e_seq i) (coins i).1 (coins i).2.1 (coins i).2.2
      (blockMask H iv full i) (full i) a hspec (hb i) hmargin
    have hct : encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
        (fun p ↦ redModqVec q n (coins p).2.1) (fun p ↦ redModq q n (coins p).2.2) full i =
        encBlock hn A (b (blockSelector H iv full i)) (redModqVec q n (coins i).1)
          (redModqVec q n (coins i).2.1) (redModq q n (coins i).2.2)
          (blockMask H iv full i) (full i) := by
      rw [encStream_apply, encBlockAt_def, blockSelector_def, blockMask_def]
    exact hi (hct ▸ hok)
  have hunion : pmfProb P (fun coins ↦ ∃ i : Fin L, ∃ c : Fin n, failCoin i c (coins i)) ≤
      ∑ i : Fin L, ∑ c : Fin n, pmfProb P (fun coins ↦ failCoin i c (coins i)) := by
    refine (pmfProb_exists_le P fun i coins ↦ ∃ c : Fin n, failCoin i c (coins i)).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ pmfProb_exists_le P fun c coins ↦ failCoin i c (coins i)
  have hterm : ∀ (i : Fin L) (c : Fin n),
      pmfProb P (fun coins ↦ failCoin i c (coins i)) ≤
        2 * Real.exp
          (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1))) := fun i c ↦ by
    have hmap : pmfProb P (fun coins ↦ failCoin i c (coins i)) =
        pmfProb (P.map (· i)) (fun coin ↦ failCoin i c coin) :=
      (pmfProb_map P (· i) (fun coin ↦ failCoin i c coin)).symm
    rw [hmap]
    change pmfProb ((finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map (· i))
      (fun coin ↦ failCoin i c coin) ≤ _
    rw [finPiPMF_map_eval, pmfProb_eq_toMeasure_real]
    exact fixedKeyError_tail hn η (s_seq i) (e_seq i) c ha
  calc pmfProb P _
      ≤ ∑ i : Fin L, ∑ c : Fin n, pmfProb P (fun coins ↦ failCoin i c (coins i)) :=
        hmono.trans hunion
    _ ≤ ∑ i : Fin L, ∑ _c : Fin n, 2 * Real.exp
          (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1))) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hterm i c
    _ = 2 * (n : ℝ) * ∑ i : Fin L, Real.exp
          (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1))) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Realised-trajectory `decStream` failure bound when the receiver table matches `s_seq i`
modulo `q` along the trajectory (Appendix D.4, `\eqref{eq:realised}`). -/
theorem realised_trajectory_decStream_failure_le {q n k T η L : ℕ} [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (s_table : Fin T → Fin k → NegacyclicRing q n)
    (iv : Fin 32 → UInt8) (full : Fin L → Fin n → Bool)
    (s_seq e_seq : Fin L → Fin k → NegacyclicIntRing n)
    {a : ℝ} (ha : 0 ≤ a)
    (hspec : ∀ z : ℤ, |(z : ℝ)| < a → 4 * z.natAbs + 2 < q)
    (hb : ∀ i : Fin L, b (blockSelector H iv full i) =
      A *ᵥ redModqVec q n (s_seq i) + redModqVec q n (e_seq i))
    (hs : ∀ i : Fin L, s_table (blockSelector H iv full i) = redModqVec q n (s_seq i)) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).toMeasure.real
        {coins | ∃ i : Fin L, decStream hn H iv s_table
          (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
            (fun p ↦ redModqVec q n (coins p).2.1)
            (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i} ≤
      min 1 (2 * (n : ℝ) * ∑ i : Fin L, Real.exp
        (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1)))) := by
  classical
  intro hn
  let P := finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn
  let failBlk := fun (coins : Fin L → (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n) ↦ ∃ i : Fin L,
    decBlock hn (redModqVec q n (s_seq i)) (blockMask H iv full i)
      (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
        (fun p ↦ redModqVec q n (coins p).2.1)
        (fun p ↦ redModq q n (coins p).2.2) full i) ≠ full i
  have hsub : {coins : Fin L → (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n |
      ∃ i : Fin L, decStream hn H iv s_table
        (encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
          (fun p ↦ redModqVec q n (coins p).2.1)
          (fun p ↦ redModq q n (coins p).2.2) full) i ≠ full i} ⊆
        {coins | failBlk coins} := by
    intro coins hstream
    change failBlk coins
    by_contra hok
    dsimp only [failBlk] at hok
    push Not at hok
    let ct := encStream hn H iv A b (fun p ↦ redModqVec q n (coins p).1)
      (fun p ↦ redModqVec q n (coins p).2.1) (fun p ↦ redModq q n (coins p).2.2) full
    have hstate : ∀ j ≤ L, decStreamState hn H iv s_table ct j = chainState H iv full j := by
      intro j hj
      induction j with
      | zero => rw [decStreamState_zero, chainState_zero]
      | succ j ih =>
        have hjL : j < L := hj
        have hjprev := ih hjL.le
        have hblk : decBlockAt hn H (chainState H iv full j) s_table (ct ⟨j, hjL⟩) =
            full ⟨j, hjL⟩ := by
          rw [decBlockAt_def]
          change decBlock hn (s_table (blockSelector H iv full ⟨j, hjL⟩))
            (blockMask H iv full ⟨j, hjL⟩) (ct ⟨j, hjL⟩) = full ⟨j, hjL⟩
          rw [hs ⟨j, hjL⟩]
          exact hok ⟨j, hjL⟩
        rw [decStreamState_succ_of_lt hn H iv s_table ct hjL, decStreamStep_fst,
          chainState_succ_of_lt H iv full hjL, hjprev, hblk]
    rcases hstream with ⟨i, hi⟩
    have hdec : decStream hn H iv s_table ct i = full i := by
      rw [decStream_apply, decBlockAt_def, hstate i.val i.isLt.le]
      change decBlock hn (s_table (blockSelector H iv full i)) (blockMask H iv full i) (ct i) =
        full i
      rw [hs i]
      exact hok i
    exact hi hdec
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (realised_trajectory_block_failure_le H A b iv full s_seq e_seq ha hspec hb)

/-- Specialization of `realised_trajectory_block_failure_le` at `q = 3329` and `a = 832`
(Appendix D.4, `\eqref{eq:realised}`). -/
theorem realised_trajectory_failure_le {n k T η L : ℕ} [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing defaultQ n))
    (b : Fin T → Fin k → NegacyclicRing defaultQ n)
    (iv : Fin 32 → UInt8) (full : Fin L → Fin n → Bool)
    (s_seq e_seq : Fin L → Fin k → NegacyclicIntRing n)
    (hb : ∀ i : Fin L, b (blockSelector H iv full i) =
      A *ᵥ redModqVec defaultQ n (s_seq i) + redModqVec defaultQ n (e_seq i)) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).toMeasure.real
        {coins | ∃ i : Fin L,
          decBlock hn (redModqVec defaultQ n (s_seq i)) (blockMask H iv full i)
            (encStream hn H iv A b (fun p ↦ redModqVec defaultQ n (coins p).1)
              (fun p ↦ redModqVec defaultQ n (coins p).2.1)
              (fun p ↦ redModq defaultQ n (coins p).2.2) full i) ≠ full i} ≤
      min 1 (2 * (n : ℝ) * ∑ i : Fin L, Real.exp
        (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1)))) :=
  realised_trajectory_block_failure_le H A b iv full s_seq e_seq (by norm_num)
    (fun z hz ↦ (four_mul_natAbs_add_two_lt_defaultQ_iff z).mpr hz) hb

/-- Uniform noise-budget stream bound (Section 13.4, `\eqref{eq:budget}`): when every realised
norm along the trajectory satisfies `S_i ≤ S_max`, the failure probability is at most
`min 1 (2 * L * n * exp (-832^2 / (η * (S_max + 1))))`. -/
theorem uniform_budget_failure_le {n k T η L : ℕ} (S_max : ℕ) [NeZero n]
    {State : Type*} (H : DomainHash State n T)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing defaultQ n))
    (b : Fin T → Fin k → NegacyclicRing defaultQ n)
    (iv : Fin 32 → UInt8) (full : Fin L → Fin n → Bool)
    (s_seq e_seq : Fin L → Fin k → NegacyclicIntRing n)
    (hb : ∀ i : Fin L, b (blockSelector H iv full i) =
      A *ᵥ redModqVec defaultQ n (s_seq i) + redModqVec defaultQ n (e_seq i))
    (hbudget : ∀ i : Fin L,
      keySqNorm k n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) (s_seq i) (e_seq i) ≤ S_max) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).toMeasure.real
        {coins | ∃ i : Fin L,
          decBlock hn (redModqVec defaultQ n (s_seq i)) (blockMask H iv full i)
            (encStream hn H iv A b (fun p ↦ redModqVec defaultQ n (coins p).1)
              (fun p ↦ redModqVec defaultQ n (coins p).2.1)
              (fun p ↦ redModq defaultQ n (coins p).2.2) full i) ≠ full i} ≤
      min 1 (2 * (L : ℝ) * (n : ℝ) *
        Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((S_max : ℝ) + 1)))) := by
  intro hn
  refine (realised_trajectory_failure_le H A b iv full s_seq e_seq hb).trans ?_
  refine min_le_min le_rfl ?_
  have hsum : ∑ i : Fin L, Real.exp (-(832 : ℝ) ^ 2 /
        ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1))) ≤
      (L : ℝ) * Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((S_max : ℝ) + 1))) := by
    calc ∑ i : Fin L, Real.exp (-(832 : ℝ) ^ 2 /
          ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1)))
        ≤ ∑ _i : Fin L, Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((S_max : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact_mod_cast exp_neg_sq_div_mono (a := (832 : ℝ)) η (Nat.succ_pos _)
            (Nat.succ_pos _) (Nat.succ_le_succ (hbudget i))
      _ = (L : ℝ) * Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((S_max : ℝ) + 1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc 2 * (n : ℝ) * ∑ i : Fin L, Real.exp (-(832 : ℝ) ^ 2 /
        ((η : ℝ) * ((keySqNorm k n hn (s_seq i) (e_seq i) : ℝ) + 1)))
      ≤ 2 * (n : ℝ) * ((L : ℝ) * Real.exp
          (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((S_max : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (L : ℝ) * (n : ℝ) *
          Real.exp (-(832 : ℝ) ^ 2 / ((η : ℝ) * ((S_max : ℝ) + 1))) := by ring

/-- Exact threshold equivalence (`\eqref{eq:budgetcond}`, Section 13.4, line 1090) for
`L = 64, n = 256, η = 2`: `2 * 64 * 256 * exp (-832^2 / (2 * (S_max + 1))) ≤ 2 ^ (-128)` iff
`S_max + 1 ≤ 832^2 / (2 * 143 * log 2)`. -/
theorem default_budget_cond_iff (S_max : ℕ) :
    2 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * ((S_max : ℝ) + 1))) ≤ (2 : ℝ) ^ (-128 : ℤ) ↔
      (S_max : ℝ) + 1 ≤ (832 : ℝ) ^ 2 / (2 * 143 * Real.log 2) := by
  have h2pow : (2 : ℝ) ^ (-143 : ℤ) = Real.exp (-(143 * Real.log 2)) := by
    rw [show -(143 * Real.log 2) = Real.log 2 * ((-143 : ℤ) : ℝ) by push_cast; ring,
      Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
  have hsplit : (2 : ℝ) ^ (-128 : ℤ) = (2 * 64 * 256 : ℝ) * (2 : ℝ) ^ (-143 : ℤ) := by
    rw [show (-143 : ℤ) = -15 + (-128 : ℤ) by omega, zpow_add₀ two_ne_zero]
    norm_num
  have hSpos : (0 : ℝ) < 2 * ((S_max : ℝ) + 1) := by positivity
  have hlogpos : (0 : ℝ) < 2 * 143 * Real.log 2 := by
    exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  rw [hsplit, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2 * 64 * 256), h2pow,
    Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ hSpos, le_div_iff₀ hlogpos,
    show 143 * Real.log 2 * (2 * ((S_max : ℝ) + 1)) =
      ((S_max : ℝ) + 1) * (2 * 143 * Real.log 2) by ring]

/-- Numerical bracket `3491 < 832^2 / (2 * 143 * log 2) < 3492` (`\eqref{eq:budgetcond}`). -/
theorem default_budget_cond_bounds :
    (3491 : ℝ) < (832 : ℝ) ^ 2 / (2 * 143 * Real.log 2) ∧
      (832 : ℝ) ^ 2 / (2 * 143 * Real.log 2) < 3492 := by
  have hlogpos : (0 : ℝ) < 2 * 143 * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos one_lt_two)
  refine ⟨(lt_div_iff₀ hlogpos).mpr ?_, (div_lt_iff₀ hlogpos).mpr ?_⟩
  · nlinarith [Real.log_two_lt_d9]
  · nlinarith [Real.log_two_gt_d9]

/-- Integer sufficiency certificate (`\eqref{eq:budgetcond}`, line 1092): `S_max + 1 ≤ 3491`
implies `2 * 64 * 256 * exp (-832^2 / (2 * (S_max + 1))) ≤ 2 ^ (-128)`. -/
theorem default_budget_cond_3491 {S_max : ℕ} (h : S_max + 1 ≤ 3491) :
    2 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * ((S_max : ℝ) + 1))) ≤
      (2 : ℝ) ^ (-128 : ℤ) := by
  refine (default_budget_cond_iff S_max).mpr ?_
  have hcast : (S_max : ℝ) + 1 ≤ 3491 := by exact_mod_cast h
  exact hcast.trans default_budget_cond_bounds.1.le

/-- Operator-norm squared bound on transported key pairs (Section 13.3, line 1077):
`S(V (s, e)) ≤ ‖V‖_op^2 * S(s, e)`. -/
theorem transported_keySqNorm_le_opNorm_sq {k n : ℕ} (hn : 1 ≤ n)
    (V : Matrix (Fin (2 * (k * n))) (Fin (2 * (k * n))) ℤ)
    (s e : Fin k → NegacyclicIntRing n) :
    let se' := keyPairCoeffEquiv k n hn (V *ᵥ (keyPairCoeffEquiv k n hn).symm (s, e))
    (keySqNorm k n hn se'.1 se'.2 : ℝ) ≤ (intMatOpNorm V) ^ 2 * (keySqNorm k n hn s e : ℝ) := by
  intro se'
  let x : Fin (2 * (k * n)) → ℤ := (keyPairCoeffEquiv k n hn).symm (s, e)
  have hnorm_in : (keySqNorm k n hn s e : ℝ) = ∑ idx : Fin (2 * (k * n)), (x idx : ℝ) ^ 2 := by
    have hkeq := keySqNorm_keyPairCoeffEquiv k n hn x
    rw [Equiv.apply_symm_apply] at hkeq
    rw [hkeq]
    push_cast
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hnorm_out : (keySqNorm k n hn se'.1 se'.2 : ℝ) =
      ∑ idx : Fin (2 * (k * n)), ((V *ᵥ x) idx : ℝ) ^ 2 := by
    have hkeq := keySqNorm_keyPairCoeffEquiv k n hn (V *ᵥ x)
    change keySqNorm k n hn se'.1 se'.2 = _ at hkeq
    rw [hkeq]
    push_cast
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [hnorm_in, hnorm_out]
  exact sq_norm_mulVec_le_opNorm_sq V x

/-- Sufficient uniform operator-norm budget test (Section 13.4, line 1092): if `S(s, e) < 2400`
and `‖V‖_op ≤ √(3490 / 2400)`, then the transported key satisfies `S(V (s, e)) ≤ 3490` (hence
`S(V (s, e)) + 1 ≤ 3491`). -/
theorem transported_keySqNorm_le_budget_of_good {k n : ℕ} (hn : 1 ≤ n)
    (V : Matrix (Fin (2 * (k * n))) (Fin (2 * (k * n))) ℤ)
    (s e : Fin k → NegacyclicIntRing n)
    (hs : keySqNorm k n hn s e < 2400)
    (hV : intMatOpNorm V ≤ Real.sqrt (3490 / 2400 : ℝ)) :
    let se' := keyPairCoeffEquiv k n hn (V *ᵥ (keyPairCoeffEquiv k n hn).symm (s, e))
    keySqNorm k n hn se'.1 se'.2 ≤ 3490 := by
  intro se'
  have hVsq : (intMatOpNorm V) ^ 2 ≤ (3490 / 2400 : ℝ) := by
    have hle := sq_le_sq' (by linarith [intMatOpNorm_nonneg V, Real.sqrt_nonneg (3490 / 2400 : ℝ)])
      hV
    rwa [Real.sq_sqrt (by norm_num)] at hle
  have hS : (keySqNorm k n hn s e : ℝ) ≤ 2400 := by exact_mod_cast hs.le
  have hprod : (keySqNorm k n hn se'.1 se'.2 : ℝ) ≤ (3490 : ℝ) := by
    calc (keySqNorm k n hn se'.1 se'.2 : ℝ)
        ≤ (intMatOpNorm V) ^ 2 * (keySqNorm k n hn s e : ℝ) :=
          transported_keySqNorm_le_opNorm_sq hn V s e
      _ ≤ (3490 / 2400 : ℝ) * 2400 :=
          mul_le_mul hVsq hS (Nat.cast_nonneg _) (by norm_num)
      _ = 3490 := by norm_num
  exact_mod_cast hprod

end RealisedAndUniformBudgets

/-! ### Section 14.4: Compression error triangle bound -/

section CompressionError

/-- Coefficient `ℓ₁` norm `‖a‖₁ = ∑ j, |a_j|` on `NegacyclicIntRing n`. -/
def polyL1Norm (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) : ℕ :=
  ∑ j : Fin n, (intCoeffEquiv n hn a j).natAbs

/-- Definitional expansion of `polyL1Norm`. -/
theorem polyL1Norm_def (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) :
    polyL1Norm n hn a = ∑ j : Fin n, (intCoeffEquiv n hn a j).natAbs := by rfl

/-- Coefficient `ℓ∞` norm `‖a‖_∞ = max_j |a_j|` on `NegacyclicIntRing n`. -/
def polyLinfNorm (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) : ℕ :=
  Finset.univ.sup fun j : Fin n ↦ (intCoeffEquiv n hn a j).natAbs

/-- Definitional expansion of `polyLinfNorm`. -/
theorem polyLinfNorm_def (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) :
    polyLinfNorm n hn a =
      Finset.univ.sup fun j : Fin n ↦ (intCoeffEquiv n hn a j).natAbs := by rfl

/-- Module-vector `ℓ₁` norm `‖s‖₁ = ∑ p, ‖s_p‖₁` on `Fin k → NegacyclicIntRing n`. -/
def vecL1Norm (k n : ℕ) (hn : 1 ≤ n) (s : Fin k → NegacyclicIntRing n) : ℕ :=
  ∑ p : Fin k, polyL1Norm n hn (s p)

/-- Definitional expansion of `vecL1Norm`. -/
theorem vecL1Norm_def (k n : ℕ) (hn : 1 ≤ n) (s : Fin k → NegacyclicIntRing n) :
    vecL1Norm k n hn s = ∑ p : Fin k, polyL1Norm n hn (s p) := by rfl

/-- Module-vector `ℓ∞` norm `‖u‖_∞ = max_p ‖u_p‖_∞` on `Fin k → NegacyclicIntRing n`. -/
def vecLinfNorm (k n : ℕ) (hn : 1 ≤ n) (u : Fin k → NegacyclicIntRing n) : ℕ :=
  Finset.univ.sup fun p : Fin k ↦ polyLinfNorm n hn (u p)

/-- Definitional expansion of `vecLinfNorm`. -/
theorem vecLinfNorm_def (k n : ℕ) (hn : 1 ≤ n) (u : Fin k → NegacyclicIntRing n) :
    vecLinfNorm k n hn u =
      Finset.univ.sup fun p : Fin k ↦ polyLinfNorm n hn (u p) := by rfl

/-- Each coefficient magnitude is bounded by `polyLinfNorm`. -/
theorem coeff_natAbs_le_polyLinfNorm (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) (j : Fin n) :
    (intCoeffEquiv n hn a j).natAbs ≤ polyLinfNorm n hn a :=
  Finset.le_sup (f := fun i : Fin n ↦ (intCoeffEquiv n hn a i).natAbs) (Finset.mem_univ j)

/-- Each polynomial `ℓ∞` norm is bounded by `vecLinfNorm`. -/
theorem polyLinfNorm_le_vecLinfNorm (k n : ℕ) (hn : 1 ≤ n)
    (u : Fin k → NegacyclicIntRing n) (p : Fin k) :
    polyLinfNorm n hn (u p) ≤ vecLinfNorm k n hn u :=
  Finset.le_sup (f := fun q : Fin k ↦ polyLinfNorm n hn (u q)) (Finset.mem_univ p)

/-- Section 14.4 compression error bound (line 1186):
`‖Δv - ⟨s_t, Δu⟩‖_∞ ≤ ‖Δv‖_∞ + ‖s_t‖₁ * ‖Δu‖_∞`. -/
theorem polyLinfNorm_sub_vecInner_le (k n : ℕ) (hn : 1 ≤ n)
    (s du : Fin k → NegacyclicIntRing n) (dv : NegacyclicIntRing n) :
    polyLinfNorm n hn (dv - vecInner s du) ≤
      polyLinfNorm n hn dv + vecL1Norm k n hn s * vecLinfNorm k n hn du := by
  rw [polyLinfNorm_def]
  refine Finset.sup_le fun c _ ↦ ?_
  rw [intCoeffEquiv_sub, Pi.sub_apply]
  refine (Int.natAbs_sub_le _ _).trans ?_
  refine Nat.add_le_add (coeff_natAbs_le_polyLinfNorm n hn dv c) ?_
  rw [vecInner_apply, map_sum, Finset.sum_apply]
  refine (natAbs_sum_le_sum_natAbs Finset.univ _).trans ?_
  have hprod : ∀ p : Fin k,
      (intCoeffEquiv n hn (s p * du p) c).natAbs ≤
        polyL1Norm n hn (s p) * vecLinfNorm k n hn du := fun p ↦ by
    rw [intCoeffEquiv_mul_eq_partner_sum n hn (s p) (du p) c]
    refine (natAbs_sum_le_sum_natAbs Finset.univ _).trans ?_
    have hsign : ∀ j : Fin n,
        (negacyclicSign c j * intCoeffEquiv n hn (s p) (negacyclicPartnerEquiv n c j) *
          intCoeffEquiv n hn (du p) j).natAbs ≤
          (intCoeffEquiv n hn (s p) (negacyclicPartnerEquiv n c j)).natAbs *
            vecLinfNorm k n hn du := fun j ↦ by
      have hs1 : (negacyclicSign c j).natAbs = 1 := by
        have habs : ((negacyclicSign c j).natAbs : ℝ) = |(negacyclicSign c j : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [abs_cast_negacyclicSign] at habs
        exact_mod_cast habs
      rw [Int.natAbs_mul, Int.natAbs_mul, hs1, one_mul]
      exact Nat.mul_le_mul_left _ ((coeff_natAbs_le_polyLinfNorm n hn (du p) j).trans
        (polyLinfNorm_le_vecLinfNorm k n hn du p))
    calc ∑ j : Fin n, (negacyclicSign c j *
            intCoeffEquiv n hn (s p) (negacyclicPartnerEquiv n c j) *
            intCoeffEquiv n hn (du p) j).natAbs
        ≤ ∑ j : Fin n, (intCoeffEquiv n hn (s p) (negacyclicPartnerEquiv n c j)).natAbs *
            vecLinfNorm k n hn du := Finset.sum_le_sum fun j _ ↦ hsign j
      _ = (∑ j : Fin n, (intCoeffEquiv n hn (s p) (negacyclicPartnerEquiv n c j)).natAbs) *
            vecLinfNorm k n hn du := (Finset.sum_mul _ _ _).symm
      _ = polyL1Norm n hn (s p) * vecLinfNorm k n hn du := by
          rw [polyL1Norm_def, (negacyclicPartnerEquiv n c).sum_comp
            (fun j ↦ (intCoeffEquiv n hn (s p) j).natAbs)]
  calc ∑ p : Fin k, (intCoeffEquiv n hn (s p * du p) c).natAbs
      ≤ ∑ p : Fin k, polyL1Norm n hn (s p) * vecLinfNorm k n hn du :=
        Finset.sum_le_sum fun p _ ↦ hprod p
    _ = vecL1Norm k n hn s * vecLinfNorm k n hn du := by
        rw [vecL1Norm_def, Finset.sum_mul]

/-- Real-valued cast of the Section 14.4 compression error bound. -/
theorem polyLinfNorm_sub_vecInner_le_real (k n : ℕ) (hn : 1 ≤ n)
    (s du : Fin k → NegacyclicIntRing n) (dv : NegacyclicIntRing n) :
    (polyLinfNorm n hn (dv - vecInner s du) : ℝ) ≤
      (polyLinfNorm n hn dv : ℝ) + (vecL1Norm k n hn s : ℝ) * (vecLinfNorm k n hn du : ℝ) := by
  exact_mod_cast polyLinfNorm_sub_vecInner_le k n hn s du dv

end CompressionError

/-! ### Non-vacuity instantiation at default parameters -/

section NonVacuity

/-- Concrete non-vacuity witness instantiating `stream_failure_prob_default_lt` on
`xorDomainHash defaultN defaultT` and a genuinely public-key-dependent message/nonce selector `D`.
-/
theorem default_streamBound_nonvacuous :
    let D : PublicKey defaultQ defaultN defaultK defaultT →
        PMF ((Fin 64 → Fin defaultN → Bool) × (Fin 32 → UInt8)) :=
      fun pk ↦
        let bit0 := decodeCoeff defaultQ (coeffEquiv defaultQ defaultN (by decide) (pk.2 0 0) 0)
        let byte0 : UInt8 := if bit0 then 1 else 0
        PMF.pure (fun _ _ ↦ bit0, fun _ ↦ byte0)
    pmfAcceptProb
      (streamRunFailPMF defaultQ defaultN defaultK defaultT defaultEta 64
        (xorDomainHash defaultN defaultT) D) < (2 : ℝ) ^ (-192 : ℤ) :=
  stream_failure_prob_default_lt (xorDomainHash defaultN defaultT) _

end NonVacuity

end Papers.arxiv_2609_38668

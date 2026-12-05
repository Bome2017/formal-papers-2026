module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_14302.BoundedDraw

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Expected Branch-State Loss of Algorithm 1 (Section 2.2, Equation 11)

Formalization of the realized per-attempt and total branch-state entropy loss of Algorithm 1
(`\label{alg:range}`), its integrability, the expected-value upper bound
$\mathbb{E}[\text{total branch loss}] \le H_2(1/R) / (1 - 1/R)$ of Section 2.2 Equation (11)
(`\label{eq:range-loss-bound}`), and an intended-domain non-vacuity witness on
`Fin K × (Fin M₀ × (ℕ → ℕ))` for Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's Uniform
Subset Sampler"* (`arXiv:2607.14302v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14302.attemptBranchLoss`: realized branch-state entropy loss at outer
  iteration $h$ of Algorithm 1.
* `Papers.arxiv_2607_14302.boundedDrawBranchLoss`: total realized branch-state entropy loss
  accumulated across all iterations of Algorithm 1.
* `Papers.arxiv_2607_14302.lintegral_attemptBranchLoss_le`,
  `Papers.arxiv_2607_14302.lintegral_boundedDrawBranchLoss_le`,
  `Papers.arxiv_2607_14302.integrable_boundedDrawBranchLoss`,
  `Papers.arxiv_2607_14302.expected_boundedDrawBranchLoss_le`: Equation (11) expected total
  branch-state loss bound.
* `Papers.arxiv_2607_14302.nonvacuity_boundedDraw_contract`: intended-domain non-vacuity witness
  jointly satisfying Proposition 2 (`boundedDraw_contract`) and Equation (11)
  (`expected_boundedDrawBranchLoss_le`).
-/

public section

namespace Papers.arxiv_2607_14302

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Expected total branch-state loss bound (Section 2.2, Equation 11) -/

/-- Realized branch-state entropy loss incurred at outer iteration $h$ of Algorithm 1. -/
noncomputable def attemptBranchLoss (A N R Z M : ℕ) (u : ℕ → ℕ) (h : ℕ) : ℝ :=
  match drawLoopState A N R Z M u h with
  | Sum.inl _ => 0
  | Sum.inr (Z_h, M_h, u_h) =>
    let w := expandLoop A N R Z_h M_h u_h; let q := w.2.1 / N; let s := w.2.1 - q * N
    if w.1 < q * N then accBranchLoss w.2.1 q N else if 0 < s then rejBranchLoss w.2.1 s else 0

/-- Total branch-state entropy loss accumulated across all iterations of Algorithm 1. -/
noncomputable def boundedDrawBranchLoss (A N R Z M : ℕ) (u : ℕ → ℕ) : ℝ :=
  ∑' h : ℕ, attemptBranchLoss A N R Z M u h

/-- Definitional equation for `boundedDrawBranchLoss`. -/
theorem boundedDrawBranchLoss_def (A N R Z M : ℕ) (u : ℕ → ℕ) :
    boundedDrawBranchLoss A N R Z M u = ∑' h : ℕ, attemptBranchLoss A N R Z M u h := by rfl

/-- Every per-attempt branch loss is nonnegative. -/
theorem attemptBranchLoss_nonneg (A N R Z M : ℕ) (u : ℕ → ℕ) (h : ℕ) :
    0 ≤ attemptBranchLoss A N R Z M u h := by
  rw [attemptBranchLoss]
  cases drawLoopState A N R Z M u h with
  | inl _ => exact le_rfl
  | inr st =>
    rcases st with ⟨Zh, Mh, uh⟩
    dsimp only
    set Mw := (expandLoop A N R Zh Mh uh).2.1
    set q := Mw / N
    set s := Mw - q * N
    have hqN_le : q * N ≤ Mw := Nat.div_mul_le_self Mw N
    have hMw_eq : Mw = q * N + s := by dsimp only [s]; omega
    split_ifs with hacc hs
    · exact accBranchLoss_nonneg hMw_eq (by omega)
    · exact rejBranchLoss_nonneg hs (by omega)
    · exact le_rfl

/-- Total branch loss is nonnegative. -/
theorem boundedDrawBranchLoss_nonneg (A N R Z M : ℕ) (u : ℕ → ℕ) :
    0 ≤ boundedDrawBranchLoss A N R Z M u :=
  tsum_nonneg (attemptBranchLoss_nonneg A N R Z M u)

/-- Once Algorithm 1 has stopped, all subsequent per-attempt branch losses vanish. -/
theorem attemptBranchLoss_eq_zero_of_ge_stop {A N R Z M : ℕ} {u : ℕ → ℕ} {h : ℕ}
    (ht : drawTerminates A N R Z M u) (hle : drawStopStep A N R Z M u ≤ h) :
    attemptBranchLoss A N R Z M u h = 0 := by
  simp [attemptBranchLoss,
    drawLoopState_eq_inl_of_le (drawLoopState_stopStep_of_terminates ht).2 hle]

/-- On termination, `boundedDrawBranchLoss` reduces to a finite sum up to `drawStopStep`. -/
theorem boundedDrawBranchLoss_eq_sum_of_terminates {A N R Z M : ℕ} {u : ℕ → ℕ}
    (ht : drawTerminates A N R Z M u) :
    boundedDrawBranchLoss A N R Z M u =
      ∑ h ∈ Finset.range (drawStopStep A N R Z M u), attemptBranchLoss A N R Z M u h :=
  tsum_eq_sum fun _ hh ↦
    attemptBranchLoss_eq_zero_of_ge_stop ht (not_lt.mp (by simpa [Finset.mem_range] using hh))

/-- `attemptBranchLoss ... h` is measurable in `(Z, M, U)`. -/
theorem measurable_attemptBranchLoss {Ω : Type*} [MeasurableSpace Ω] {A N R : ℕ}
    {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} (hZ : Measurable Z) (hM : Measurable M) (hU : Measurable U)
    (h : ℕ) : Measurable (fun ω ↦ attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) := by
  have hexp := measurable_expandLoop A N R
  have hZw := measurable_fst.comp hexp
  have hMw := measurable_fst.comp (measurable_snd.comp hexp)
  let br (p : ℕ × ℕ × (ℕ → ℕ)) : ℝ :=
    let w := expandLoop A N R p.1 p.2.1 p.2.2; let q := w.2.1 / N; let s := w.2.1 - q * N
    if w.1 < q * N then accBranchLoss w.2.1 q N else if 0 < s then rejBranchLoss w.2.1 s else 0
  have hbr : Measurable br :=
    Measurable.ite (measurableSet_lt hZw (((Measurable.of_discrete (f := (· / N))).comp hMw).mul
      measurable_const))
      ((Measurable.of_discrete (f := fun m : ℕ ↦ accBranchLoss m (m / N) N)).comp hMw)
      (Measurable.ite (measurableSet_lt measurable_const
        ((Measurable.of_discrete (f := fun m : ℕ ↦ m - (m / N) * N)).comp hMw))
        ((Measurable.of_discrete (f := fun m : ℕ ↦ rejBranchLoss m (m - (m / N) * N))).comp hMw)
        measurable_const)
  rw [show (fun ω ↦ attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) =
      (Sum.elim (fun _ ↦ (0 : ℝ)) br) ∘ (fun ω ↦ drawLoopState A N R (Z ω) (M ω) (U ω) h) by
    ext ω
    cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) h <;> simp [attemptBranchLoss, br, hst]]
  exact (measurable_const.sumElim hbr).comp
    ((measurable_drawLoopState A N R h).comp (hZ.prodMk (hM.prodMk hU)))

private theorem ofReal_binaryEntropy_split {Mw q N s : ℕ} (hMw : Mw = q * N + s)
    (hqN : 0 < q * N) :
    ENNReal.ofReal (accBranchLoss Mw q N) * ((q * N : ENNReal) / (Mw : ENNReal)) +
      ENNReal.ofReal (if 0 < s then rejBranchLoss Mw s else 0) * ((s : ENNReal) / (Mw : ENNReal)) =
      ENNReal.ofReal (binaryEntropy (splitRejRate s Mw)) := by
  have hMw_pos : 0 < Mw := by omega
  have h1sub : ENNReal.ofReal (1 - splitRejRate s Mw) = (q * N : ENNReal) / (Mw : ENNReal) := by
    rw [show 1 - splitRejRate s Mw = ((q * N : ℕ) : ℝ) / (Mw : ℝ) by
        rw [splitRejRate_def, one_sub_div (Nat.cast_ne_zero.mpr hMw_pos.ne')]; congr 1
        have : (Mw : ℝ) = ((q * N : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast hMw
        linarith,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hMw_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, Nat.cast_mul]
  have hsdiv : ENNReal.ofReal (splitRejRate s Mw) = (s : ENNReal) / (Mw : ENNReal) := by
    rw [splitRejRate_def, ENNReal.ofReal_div_of_pos (by exact_mod_cast hMw_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h1sub_nn : 0 ≤ 1 - splitRejRate s Mw := by
    rw [splitRejRate_def, sub_nonneg, div_le_one (by exact_mod_cast hMw_pos)]
    exact_mod_cast (show s ≤ Mw by omega)
  have hs_nn : 0 ≤ splitRejRate s Mw := by rw [splitRejRate_def]; positivity
  have hrej_nn : 0 ≤ splitRejRate s Mw * rejBranchLoss Mw s := by
    rcases Nat.eq_zero_or_pos s with rfl | hsp
    · simp [splitRejRate_def]
    · exact mul_nonneg hs_nn (rejBranchLoss_nonneg hsp (by omega))
  have hrej_t : ENNReal.ofReal (if 0 < s then rejBranchLoss Mw s else 0) *
      ((s : ENNReal) / (Mw : ENNReal)) =
      ENNReal.ofReal (splitRejRate s Mw * rejBranchLoss Mw s) := by
    rcases Nat.eq_zero_or_pos s with rfl | hsp
    · simp [splitRejRate_def]
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsp).elim, ← hsdiv, mul_comm, ENNReal.ofReal_mul hs_nn]
  rw [mul_comm (ENNReal.ofReal (accBranchLoss Mw q N)), ← h1sub, ← ENNReal.ofReal_mul h1sub_nn,
    hrej_t, ← ENNReal.ofReal_add (mul_nonneg h1sub_nn (accBranchLoss_nonneg hMw hqN)) hrej_nn,
    expectedSplitLoss_eq_binaryEntropy_of_add hMw hqN]

private theorem ae_drawTerminates_noY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} {A N R : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZM : IsUniformState μ Z M)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ (Z ω, M ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hU_meas : Measurable U) :
    ∀ᵐ ω ∂μ, drawTerminates A N R (Z ω) (M ω) (U ω) :=
  ae_drawTerminates hA hN hR ((isUniformStateIndep_iff _ _ _ _).mpr ⟨hZM, indepFun_unit _⟩) hU
    (hIndep.comp (measurable_id.prodMk measurable_const) measurable_id) hZ hM measurable_const
    hU_meas

/-- Per-attempt Lebesgue integral bound:
$\int^- \mathrm{ofReal}(\mathrm{attemptBranchLoss}\, h) \, d\mu \le
  \mathrm{ofReal}((1/R)^h H_2(1/R))$. -/
theorem lintegral_attemptBranchLoss_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} {A N R : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZM : IsUniformState μ Z M)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ (Z ω, M ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hU_meas : Measurable U) (h : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ ≤
      ENNReal.ofReal ((1 / (R : ℝ)) ^ h * binaryEntropy (1 / (R : ℝ))) := by
  have hApos : 0 < A := by omega
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hApos
  obtain ⟨hI_h, hbound_h⟩ := drawLoop_invariant hA hN hR
    ((isUniformStateIndep_iff _ _ _ _).mpr ⟨hZM, indepFun_unit _⟩) hU
    (hIndep.comp (measurable_id.prodMk measurable_const) measurable_id) hZ hM measurable_const
    hU_meas h
  have hae_dig := ae_digits_lt_of_inv hApos hI_h
  let act := drawActive A N R Z M U h
  let st (ω : Ω) := drawState A N R (Z ω) (M ω) (U ω) h
  let ew (ω : Ω) := expandState A N R (Z ω) (M ω) (U ω) h
  have hR_pos : (0 : ℝ) < R := by positivity
  have hinv_mem : (1 / (R : ℝ)) ∈ Icc 0 (1 / 2) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hR)⟩
  have hact_lint :
      ∫⁻ ω, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ =
        ∫⁻ ω in act, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ := by
    rw [← lintegral_indicator (measurableSet_drawActive hZ hM hU_meas h)]
    congr 1
    ext ω
    by_cases hmem : ω ∈ drawActive A N R Z M U h
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      cases hst : drawLoopState A N R (Z ω) (M ω) (U ω) h with
      | inl _ => simp [attemptBranchLoss, hst]
      | inr _ => exact (hmem (by simp [drawActive_def, hst])).elim
  let sliceM (m : ℕ) : Set Ω := act ∩ {ω | (st ω).2.1 = m}
  have hst_m := measurable_drawState (A := A) (N := N) (R := R) hZ hM hU_meas h
  have hMs_m : Measurable (fun ω ↦ (st ω).2.1) := (measurable_fst.comp measurable_snd).comp hst_m
  have hexp_m : Measurable (fun ω ↦ (ew ω).1) := by
    have hrew : (fun ω ↦ (ew ω).1) =
        Prod.fst ∘ (fun p : ℕ × ℕ × (ℕ → ℕ) ↦ expandLoop A N R p.1 p.2.1 p.2.2) ∘ st := by
      ext ω
      simp [ew, st, expandState_def]
    rw [hrew]
    exact measurable_fst.comp ((measurable_expandLoop A N R).comp hst_m)
  have hslice_m : ∀ m : ℕ, MeasurableSet (sliceM m) := fun m ↦
    (measurableSet_drawActive hZ hM hU_meas h).inter (hMs_m (measurableSet_singleton m))
  have hslice_le : ∀ m : ℕ,
      ∫⁻ ω in sliceM m, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ ≤
        μ (sliceM m) * ENNReal.ofReal (binaryEntropy (1 / (R : ℝ))) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : μ (sliceM 0) = 0 :=
        measure_mono_null (t := {ω | ¬ (ω ∈ act → 0 < (st ω).2.1 ∧ (st ω).1 < (st ω).2.1)})
          (fun ω ⟨hact, hm0⟩ hg ↦ by have := (hg hact).1; change (st ω).2.1 = 0 at hm0; omega)
          (ae_iff.mp hI_h.ae_lt)
      rw [setLIntegral_measure_zero _ _ h0, h0, zero_mul]
    · let Mw := A ^ expandSteps A N R m * m
      let q := Mw / N
      let s := Mw - q * N
      have hspec := expandSteps_spec (R := R) hA hN hm
      have hqN_le : q * N ≤ Mw := Nat.div_mul_le_self Mw N
      have hMw_eq : Mw = q * N + s := by dsimp only [s]; omega
      have hs_eq : s = Mw % N := by
        have h1 := Nat.div_add_mod Mw N
        have h2 : q * N = N * q := Nat.mul_comm q N
        dsimp only [q, s] at h2 ⊢; omega
      have hqN_pos : 0 < q * N := by
        by_contra h0
        have h1 := Nat.div_add_mod Mw N
        have h2 : q * N = N * q := Nat.mul_comm q N
        have hsM : Mw % N = Mw := by dsimp only [q] at h2 h0; omega
        rw [hsM] at hspec
        have := Nat.mul_le_mul_left Mw hR
        omega
      let E_acc : Set Ω := act ∩ {ω | (st ω).2.1 = m ∧ (ew ω).1 ∈ (Finset.range (q * N) : Set ℕ)}
      let E_rej : Set Ω := act ∩ {ω | (st ω).2.1 = m ∧ (ew ω).1 ∈ (Finset.Ico (q * N) Mw : Set ℕ)}
      have hEacc_m : MeasurableSet E_acc := by
        have h1 : E_acc = act ∩ ((fun ω ↦ (st ω).2.1) ⁻¹' {m} ∩
            (fun ω ↦ (ew ω).1) ⁻¹' (Finset.range (q * N) : Set ℕ)) := by ext ω; rfl
        rw [h1]
        exact (measurableSet_drawActive hZ hM hU_meas h).inter
          ((hMs_m (measurableSet_singleton m)).inter (hexp_m (Finset.measurableSet _)))
      have hErej_m : MeasurableSet E_rej := by
        have h1 : E_rej = act ∩ ((fun ω ↦ (st ω).2.1) ⁻¹' {m} ∩
            (fun ω ↦ (ew ω).1) ⁻¹' (Finset.Ico (q * N) Mw : Set ℕ)) := by ext ω; rfl
        rw [h1]
        exact (measurableSet_drawActive hZ hM hU_meas h).inter
          ((hMs_m (measurableSet_singleton m)).inter (hexp_m (Finset.measurableSet _)))
      have hE_disj : Disjoint E_acc E_rej :=
        Set.disjoint_iff.mpr fun ω ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at h1
          rw [Finset.mem_coe, Finset.mem_Ico] at h2
          omega
      have hEacc_mu := measure_expand_finset_eq hA hZ hM hU_meas hI_h hm (Finset.range (q * N))
        (fun _ hw ↦ lt_of_lt_of_le (Finset.mem_range.mp hw) hqN_le)
      have hErej_mu := measure_expand_finset_eq hA hZ hM hU_meas hI_h hm (Finset.Ico (q * N) Mw)
        (fun _ hw ↦ (Finset.mem_Ico.mp hw).2)
      rw [Finset.card_range, Nat.cast_mul] at hEacc_mu
      rw [Nat.card_Ico] at hErej_mu
      have hSm_ae : (sliceM m : Set Ω) =ᵐ[μ] E_acc ∪ E_rej := by
        filter_upwards [hI_h.ae_lt, hae_dig] with ω hω1 hω2
        simp only [sliceM, E_acc, E_rej, mem_union, mem_inter_iff, mem_ofPred_eq, Finset.mem_coe,
          Finset.mem_range, Finset.mem_Ico]
        refine ⟨fun ⟨hact, hm0⟩ ↦ ?_,
          fun h ↦ h.elim (fun ⟨a, b, _⟩ ↦ ⟨a, b⟩) (fun ⟨a, b, _⟩ ↦ ⟨a, b⟩)⟩
        have hZw_lt : (ew ω).1 < Mw := expandState_fst_lt hm0 (hm0 ▸ (hω1 hact).2) (hω2 hact)
        by_cases hacc : (ew ω).1 < q * N
        · exact Or.inl ⟨hact, hm0, hacc⟩
        · exact Or.inr ⟨hact, hm0, by omega, hZw_lt⟩
      have hval_acc : ∀ ω ∈ E_acc,
          attemptBranchLoss A N R (Z ω) (M ω) (U ω) h = accBranchLoss Mw q N := by
        intro ω ⟨hact, hm0, hacc⟩
        rw [Finset.mem_coe, Finset.mem_range] at hacc
        have hMw_eq : (ew ω).2.1 = Mw := expandState_snd_eq hm0
        rw [attemptBranchLoss, drawLoopState_eq_inr_of_active hact]
        dsimp only [ew] at hacc hMw_eq
        rw [expandState_def] at hacc hMw_eq
        simp only [hMw_eq, hacc, ↓reduceIte, q]
      have hval_rej : ∀ ω ∈ E_rej, attemptBranchLoss A N R (Z ω) (M ω) (U ω) h =
          if 0 < s then rejBranchLoss Mw s else 0 := by
        intro ω ⟨hact, hm0, hge⟩
        rw [Finset.mem_coe, Finset.mem_Ico] at hge
        have hnotlt : ¬ (ew ω).1 < q * N := Nat.not_lt.mpr hge.1
        have hMw_eq : (ew ω).2.1 = Mw := expandState_snd_eq hm0
        rw [attemptBranchLoss, drawLoopState_eq_inr_of_active hact]
        dsimp only [ew] at hnotlt hMw_eq
        rw [expandState_def] at hnotlt hMw_eq
        simp only [hMw_eq, hnotlt, ↓reduceIte, q, s]
      have hlint_eq :
          ∫⁻ ω in sliceM m, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ =
            μ (sliceM m) * ENNReal.ofReal (binaryEntropy (splitRejRate s Mw)) := by
        rw [setLIntegral_congr hSm_ae, lintegral_union hErej_m hE_disj,
          setLIntegral_congr_fun hEacc_m (fun ω hω ↦ by rw [hval_acc ω hω]),
          setLIntegral_congr_fun hErej_m (fun ω hω ↦ by rw [hval_rej ω hω]),
          setLIntegral_const, setLIntegral_const]
        dsimp only [E_acc, E_rej]
        simp only [Finset.mem_coe]
        rw [hEacc_mu, hErej_mu, ← mul_assoc, ← mul_assoc, ← add_mul, mul_comm _ (μ (sliceM m)),
          ofReal_binaryEntropy_split hMw_eq hqN_pos]
      rw [hlint_eq]
      have heps_le : splitRejRate s Mw ≤ 1 / (R : ℝ) := by
        rw [splitRejRate_def, hs_eq]
        exact le_of_lt (rejRate_lt_inv_of_mod_mul_lt (by omega) hspec)
      gcongr
      exact monotoneOn_binaryEntropy_Icc
        ⟨by rw [splitRejRate_def]; positivity, heps_le.trans hinv_mem.2⟩ hinv_mem heps_le
  calc ∫⁻ ω, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ
    _ = ∑' m : ℕ, ∫⁻ ω in sliceM m,
          ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ := by
      rw [hact_lint, show act = ⋃ m : ℕ, sliceM m by ext ω; simp [sliceM],
        lintegral_iUnion hslice_m
          (fun _ _ hne ↦ Set.disjoint_iff.mpr fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ hne (h1.symm.trans h2))]
    _ ≤ ∑' m : ℕ, μ (sliceM m) * ENNReal.ofReal (binaryEntropy (1 / (R : ℝ))) :=
      tsum_le_tsum hslice_le
    _ = μ act * ENNReal.ofReal (binaryEntropy (1 / (R : ℝ))) := by
      rw [ENNReal.tsum_mul_right,
        ← measure_eq_tsum_fiber (measurableSet_drawActive hZ hM hU_meas h) hMs_m]
    _ ≤ (1 / (R : ENNReal)) ^ h * ENNReal.ofReal (binaryEntropy (1 / (R : ℝ))) := by gcongr
    _ = ENNReal.ofReal ((1 / (R : ℝ)) ^ h * binaryEntropy (1 / (R : ℝ))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_div_of_pos hR_pos, ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/-- Lebesgue integral bound for the total branch-state loss of Algorithm 1. -/
theorem lintegral_boundedDrawBranchLoss_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} {A N R : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZM : IsUniformState μ Z M)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ (Z ω, M ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hU_meas : Measurable U) :
    ∫⁻ ω, ENNReal.ofReal (boundedDrawBranchLoss A N R (Z ω) (M ω) (U ω)) ∂μ ≤
      ENNReal.ofReal (binaryEntropy (1 / (R : ℝ)) / (1 - 1 / (R : ℝ))) := by
  have hae_ofReal :
      (fun ω ↦ ENNReal.ofReal (boundedDrawBranchLoss A N R (Z ω) (M ω) (U ω))) =ᵐ[μ]
      fun ω ↦ ∑' h : ℕ, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) := by
    filter_upwards [ae_drawTerminates_noY hA hN hR hZM hU hIndep hZ hM hU_meas] with ω hωt
    rw [boundedDrawBranchLoss_def]
    exact ENNReal.ofReal_tsum_of_nonneg (attemptBranchLoss_nonneg A N R (Z ω) (M ω) (U ω))
      (summable_of_ne_finset_zero (s := Finset.range (drawStopStep A N R (Z ω) (M ω) (U ω)))
        fun h hh ↦ attemptBranchLoss_eq_zero_of_ge_stop hωt
          (not_lt.mp (by simpa [Finset.mem_range] using hh)))
  have hR_real : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hinv_nn : 0 ≤ (1 / (R : ℝ)) := by positivity
  have hinv_lt1 : (1 / (R : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hH_nn : 0 ≤ binaryEntropy (1 / (R : ℝ)) := by
    simpa using monotoneOn_binaryEntropy_Icc ⟨le_rfl, by norm_num⟩
      ⟨hinv_nn, one_div_le_one_div_of_le (by norm_num) hR_real⟩ hinv_nn
  have hae_m : ∀ h : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h)) μ :=
    fun h ↦ (ENNReal.measurable_ofReal.comp
      (measurable_attemptBranchLoss hZ hM hU_meas h)).aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (boundedDrawBranchLoss A N R (Z ω) (M ω) (U ω)) ∂μ
    _ = ∑' h : ℕ, ∫⁻ ω, ENNReal.ofReal (attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) ∂μ := by
      rw [lintegral_congr_ae hae_ofReal, lintegral_tsum hae_m]
    _ ≤ ∑' h : ℕ, ENNReal.ofReal ((1 / (R : ℝ)) ^ h * binaryEntropy (1 / (R : ℝ))) :=
      tsum_le_tsum fun h ↦ lintegral_attemptBranchLoss_le hA hN hR hZM hU hIndep hZ hM hU_meas h
    _ = ENNReal.ofReal (∑' h : ℕ, (1 / (R : ℝ)) ^ h * binaryEntropy (1 / (R : ℝ))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun h ↦ mul_nonneg (pow_nonneg hinv_nn h) hH_nn)
        ((summable_geometric_of_lt_one hinv_nn hinv_lt1).mul_right _)).symm
    _ = ENNReal.ofReal (binaryEntropy (1 / (R : ℝ)) / (1 - 1 / (R : ℝ))) := by
      congr 1; rw [tsum_mul_right, tsum_geometric_of_lt_one hinv_nn hinv_lt1]; ring

/-- Integrability of the total branch-state loss of Algorithm 1. -/
theorem integrable_boundedDrawBranchLoss {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} {A N R : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZM : IsUniformState μ Z M)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ (Z ω, M ω)) U μ)
    (hZ : Measurable Z) (hM : Measurable M) (hU_meas : Measurable U) :
    Integrable (fun ω ↦ boundedDrawBranchLoss A N R (Z ω) (M ω) (U ω)) μ := by
  have hfin_m : Measurable (fun ω ↦ ∑ h ∈ Finset.range (drawStopStep A N R (Z ω) (M ω) (U ω)),
      attemptBranchLoss A N R (Z ω) (M ω) (U ω) h) :=
    measurable_of_nat_cases ((measurable_drawStopStep A N R).comp (hZ.prodMk (hM.prodMk hU_meas)))
      fun k ↦ Finset.measurable_sum (Finset.range k) fun h _ ↦
        measurable_attemptBranchLoss hZ hM hU_meas h
  refine ⟨hfin_m.aestronglyMeasurable.congr
      ((ae_drawTerminates_noY hA hN hR hZM hU hIndep hZ hM hU_meas).mono
        fun ω hωt ↦ (boundedDrawBranchLoss_eq_sum_of_terminates hωt).symm), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun ω ↦ boundedDrawBranchLoss_nonneg A N R (Z ω) (M ω) (U ω))]
  exact (lintegral_boundedDrawBranchLoss_le hA hN hR hZM hU hIndep hZ hM hU_meas).trans_lt
    ENNReal.ofReal_lt_top

/-- Expected total branch-state loss bound of Algorithm 1 (Section 2.2, Equation 11):
$\mathbb{E}[\mathrm{boundedDrawBranchLoss}] \le H_2(1/R) / (1 - 1/R)$. -/
theorem expected_boundedDrawBranchLoss_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z M : Ω → ℕ} {U : Ω → ℕ → ℕ} {A N R : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) (hZM : IsUniformState μ Z M)
    (hU : IsUniformDigitStream μ A U) (hIndep : IndepFun (fun ω ↦ (Z ω, M ω)) U μ)
    (hZ_meas : Measurable Z) (hM_meas : Measurable M) (hU_meas : Measurable U) :
    ∫ ω, boundedDrawBranchLoss A N R (Z ω) (M ω) (U ω) ∂μ ≤
      binaryEntropy (1 / (R : ℝ)) / (1 - 1 / (R : ℝ)) := by
  have hint := integrable_boundedDrawBranchLoss hA hN hR hZM hU hIndep hZ_meas hM_meas hU_meas
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ boundedDrawBranchLoss_nonneg A N R (Z ω) (M ω) (U ω))
    hint.aestronglyMeasurable]
  have hR_real : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hinv_nn : 0 ≤ (1 / (R : ℝ)) := by positivity
  have hH_nn : 0 ≤ binaryEntropy (1 / (R : ℝ)) := by
    simpa using monotoneOn_binaryEntropy_Icc ⟨le_rfl, by norm_num⟩
      ⟨hinv_nn, one_div_le_one_div_of_le (by norm_num) hR_real⟩ hinv_nn
  have hden_pos : (0 : ℝ) < 1 - 1 / (R : ℝ) := by
    have : (1 / (R : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (lintegral_boundedDrawBranchLoss_le hA hN hR hZM hU hIndep hZ_meas hM_meas hU_meas)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hH_nn hden_pos.le))

/-! ### Concrete intended-domain non-vacuity witness -/

/-- Intended-domain non-vacuity witness: for arbitrary $K \ge 2$, $M_0 \ge 1$, $A \ge 2$,
$N \ge 1$, and $R \ge 2$ (including non-divisible parameters such as $K = 2, M_0 = 1, A = 2,
R = 2, N = 3$), all hypotheses of Proposition 2 (`boundedDraw_contract`) and Equation (11)
(`expected_boundedDrawBranchLoss_le`) hold jointly on the canonical product space
`Fin K × (Fin M₀ × (ℕ → ℕ))` with non-trivial external variable `Y := Prod.fst`, yielding all
independence, residual-stream, and expected branch-loss conclusions. -/
theorem nonvacuity_boundedDraw_contract {K M₀ A N R : ℕ}
    (hK : 2 ≤ K) (hM₀ : 0 < M₀) (hA : 2 ≤ A) (hN : 0 < N) (hR : 2 ≤ R) :
    let μ := (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))).prod (canonSamplerMeasure M₀ A)
    let Z : Fin K × (Fin M₀ × (ℕ → ℕ)) → ℕ := fun ω ↦ ω.2.1.val
    let M : Fin K × (Fin M₀ × (ℕ → ℕ)) → ℕ := fun _ ↦ M₀
    let U : Fin K × (Fin M₀ × (ℕ → ℕ)) → ℕ → ℕ := fun ω ↦ ω.2.2
    let Y : Fin K × (Fin M₀ × (ℕ → ℕ)) → Fin K := Prod.fst
    IsProbabilityMeasure μ ∧ IsUniformStateIndep μ Z M Y ∧ IsUniformDigitStream μ A U ∧
    IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ ∧
    (∀ᵐ ω ∂μ, drawTerminates A N R (Z ω) (M ω) (U ω)) ∧
    IsUniformState μ (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) (fun _ ↦ N) ∧
    IndepFun (fun ω ↦ boundedDrawX A N R (Z ω) (M ω) (U ω)) Y μ ∧
    IsUniformStateIndep μ
      (fun ω ↦ boundedDrawZ A N R (Z ω) (M ω) (U ω))
      (fun ω ↦ boundedDrawM A N R (Z ω) (M ω) (U ω))
      (fun ω ↦ (boundedDrawX A N R (Z ω) (M ω) (U ω), Y ω)) ∧
    IsUniformDigitStream μ A (fun ω ↦ boundedDrawStream A N R (Z ω) (M ω) (U ω)) ∧
    IndepFun
      (fun ω ↦ ((boundedDrawZ A N R (Z ω) (M ω) (U ω), boundedDrawM A N R (Z ω) (M ω) (U ω)),
        (boundedDrawX A N R (Z ω) (M ω) (U ω), Y ω)))
      (fun ω ↦ boundedDrawStream A N R (Z ω) (M ω) (U ω)) μ ∧
    ∫ ω, boundedDrawBranchLoss A N R (Z ω) (M ω) (U ω) ∂μ ≤
      binaryEntropy (1 / (R : ℝ)) / (1 - 1 / (R : ℝ)) := by
  have hApos : 0 < A := by omega
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have hprobK : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M₀))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hApos
  have hprobC : IsProbabilityMeasure (canonSamplerMeasure M₀ A) :=
    isProbabilityMeasure_canonSamplerMeasure hM₀ hApos
  let μ := (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))).prod (canonSamplerMeasure M₀ A)
  have hprob : IsProbabilityMeasure μ := inferInstance
  let Z : Fin K × (Fin M₀ × (ℕ → ℕ)) → ℕ := fun ω ↦ ω.2.1.val
  let M : Fin K × (Fin M₀ × (ℕ → ℕ)) → ℕ := fun _ ↦ M₀
  let U : Fin K × (Fin M₀ × (ℕ → ℕ)) → ℕ → ℕ := fun ω ↦ ω.2.2
  let Y : Fin K × (Fin M₀ × (ℕ → ℕ)) → Fin K := Prod.fst
  have hZ_meas : Measurable Z :=
    (Measurable.of_discrete (f := Fin.val)).comp (measurable_fst.comp measurable_snd)
  have hU_meas : Measurable U := measurable_snd.comp measurable_snd
  have hZM : IsUniformState μ Z M := by
    rw [isUniformState_const_iff μ Z hM₀]
    refine ⟨Filter.Eventually.of_forall fun ω ↦ ω.2.1.isLt, fun z hz ↦ ?_⟩
    rw [show {ω : Fin K × (Fin M₀ × (ℕ → ℕ)) | Z ω = z} =
        univ ×ˢ (({⟨z, hz⟩} : Set (Fin M₀)) ×ˢ univ) by ext ⟨_, a, _⟩; simp [Z, Fin.ext_iff]]
    dsimp only [μ]
    rw [Measure.prod_prod, measure_univ, one_mul, canonSamplerMeasure_def, Measure.prod_prod,
      measure_univ, mul_one,
      show ({⟨z, hz⟩} : Set (Fin M₀)) = (↑({⟨z, hz⟩} : Finset (Fin M₀)) : Set (Fin M₀)) by simp,
      show (univ : Set (Fin M₀)) = (↑(Finset.univ : Finset (Fin M₀)) : Set (Fin M₀)) by simp,
      ProbabilityTheory.uniformOn_apply_finset]
    simp [Fintype.card_fin]
  have hIndepZY : IndepFun (fun ω : Fin K × (Fin M₀ × (ℕ → ℕ)) ↦ (Z ω, M ω)) Y μ := by
    have hprod : IndepFun (Prod.snd : Fin K × (Fin M₀ × (ℕ → ℕ)) → Fin M₀ × (ℕ → ℕ))
        Prod.fst μ := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      rw [show (Prod.snd ⁻¹' s : Set (Fin K × (Fin M₀ × (ℕ → ℕ)))) ∩ Prod.fst ⁻¹' t = t ×ˢ s by
          ext ⟨a, b⟩; simp [and_comm],
        show (Prod.snd ⁻¹' s : Set (Fin K × (Fin M₀ × (ℕ → ℕ)))) = univ ×ˢ s by ext ⟨a, b⟩; simp,
        show (Prod.fst ⁻¹' t : Set (Fin K × (Fin M₀ × (ℕ → ℕ)))) = t ×ˢ univ by ext ⟨a, b⟩; simp]
      dsimp only [μ]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
        one_mul, mul_one, mul_comm]
    exact hprod.comp
      ((Measurable.of_discrete (f := fun a : Fin M₀ ↦ (a.val, M₀))).comp measurable_fst)
      measurable_id
  have hZMY : IsUniformStateIndep μ Z M Y := (isUniformStateIndep_iff _ _ _ _).mpr ⟨hZM, hIndepZY⟩
  have hU : IsUniformDigitStream μ A U := by
    refine isUniformDigitStream_of_map_eq_streamMeasure hApos hU_meas ?_
    change μ.map (Prod.snd ∘ Prod.snd) = streamMeasure A
    rw [← Measure.map_map measurable_snd measurable_snd]
    simp [μ, canonSamplerMeasure_def, Measure.map_snd_prod]
  have hYZ_U : IndepFun (fun ω : Fin K × (Fin M₀ × (ℕ → ℕ)) ↦ (ω.1, ω.2.1)) U μ := by
    refine indepFun_of_measurable_of_preimage_singleton
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hU_meas ?_
    rintro ⟨y, z⟩ E hE
    rw [show (fun ω : Fin K × (Fin M₀ × (ℕ → ℕ)) ↦ (ω.1, ω.2.1)) ⁻¹' {(y, z)} ∩ U ⁻¹' E =
          ({y} : Set (Fin K)) ×ˢ (({z} : Set (Fin M₀)) ×ˢ E) by
        ext ⟨a, b, u⟩; simp [U, Prod.ext_iff, and_assoc],
      show (fun ω : Fin K × (Fin M₀ × (ℕ → ℕ)) ↦ (ω.1, ω.2.1)) ⁻¹' {(y, z)} =
          ({y} : Set (Fin K)) ×ˢ (({z} : Set (Fin M₀)) ×ˢ univ) by
        ext ⟨a, b, u⟩; simp [Prod.ext_iff],
      show U ⁻¹' E = univ ×ˢ (univ ×ˢ E) by ext ⟨a, b, u⟩; simp [U]]
    dsimp only [μ]
    rw [canonSamplerMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      measure_univ, one_mul, one_mul, mul_one, mul_assoc]
  have hIndepZM : IndepFun (fun ω ↦ (Z ω, M ω)) U μ :=
    hYZ_U.comp (Measurable.of_discrete (f := fun p : Fin K × Fin M₀ ↦ (p.2.val, M₀))) measurable_id
  have hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ :=
    hYZ_U.comp (Measurable.of_discrete (f := fun p : Fin K × Fin M₀ ↦ ((p.2.val, M₀), p.1)))
      measurable_id
  obtain ⟨hterm, hX_unif, hXY_indep, hZ'M'_indep, hU'_stream, hU'_indep⟩ :=
    boundedDraw_contract hA hN hR hZMY hU hIndep hZ_meas measurable_const measurable_fst hU_meas
  exact ⟨hprob, hZMY, hU, hIndep, hterm, hX_unif, hXY_indep, hZ'M'_indep, hU'_stream, hU'_indep,
    expected_boundedDrawBranchLoss_le hA hN hR hZM hU hIndepZM hZ_meas measurable_const hU_meas⟩

end Papers.arxiv_2607_14302

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Method
public import PaperLib.Statistics.Sequential.ChangePoint

import all Papers.arxiv_2608_18391.Method
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Stopping

/-!
# Pre-Change ARL Lower Bound and Repaired Worst-Case Delay Bound for AQuTe-CUSUM

This module proves the pre-change average run length lower bound (`lem:arl`,
`ITW_Final_Final.tex:463-508`) and the repaired worst-case conditional detection delay bound
(`lem:worst-case`, `ITW_Final_Final.tex:514-543`) for the `AQuTe-CUSUM` procedure of Liyan Xie
and Martina Cardone, *Quickest Change Detection in Parametric Models With 1-Bit Measurements*
(`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.shiftFiltration`,
  `Papers.arxiv_2608_18391.cusumProcess_aquteLLR_eq`,
  `Papers.arxiv_2608_18391.aquteSR_add_eq_shiryaevRobertsProcess`,
  `Papers.arxiv_2608_18391.aquteStop_eq_add_cusumStoppingTime`,
  `Papers.arxiv_2608_18391.isStoppingTime_aquteStop`,
  `Papers.arxiv_2608_18391.exp_aquteStat_le_aquteSR`: structural bridges between
  `AQuTe-CUSUM` and canonical CUSUM / Shiryaev–Roberts processes.
- `Papers.arxiv_2608_18391.aquteEst_mem`,
  `Papers.arxiv_2608_18391.condExp_exp_aquteLLR_le`,
  `Papers.arxiv_2608_18391.condExp_exp_aquteLLR`,
  `Papers.arxiv_2608_18391.martingale_aquteSR_sub`,
  `Papers.arxiv_2608_18391.aquteStop_arl_gt`,
  `Papers.arxiv_2608_18391.aquteStop_arl_gt_of_A1_A2_A3`: `lem:arl` martingale identity and
  strict pre-change ARL lower bound `ENNReal.ofReal γ < arl`.
- `Papers.arxiv_2608_18391.aqute_condDelay_le_sup_init`,
  `Papers.arxiv_2608_18391.aqute_wadd_le_sup_init`: repaired `lem:worst-case` upper bounds via
  supremum over initial quantization policies `QuantizationPolicy τ_min τ_max`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Lemma `lem:arl`: `condExp_exp_aquteLLR`, `martingale_aquteSR_sub`,
  `aquteStop_arl_gt`, `aquteStop_arl_gt_of_A1_A2_A3`.
- Section `sec:MainResult`, repaired Lemma `lem:worst-case`: `aqute_condDelay_le_sup_init`,
  `aqute_wadd_le_sup_init`.

## Formalization notes

See `Papers/arxiv_2608_18391/README.md` (`## Formalization Notes`) regarding `lem:worst-case`:
conditioning on `τ_{κ+1}, …, τ_{κ+w}` does not freeze the causal initial policy for `t > κ + w`,
so the supremum over deterministic prefixes is replaced here by the supremum over all causal initial
policies `init' : QuantizationPolicy τ_min τ_max`. All results in this module are proved under
standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Structural and Stopping-Time Bridges for `aquteStop` and `aquteSR` -/

/-- Time-shifted filtration `(ℱ (w + n))_{n ≥ 0}` starting at warm-up index `w`. -/
def shiftFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (w : ℕ) : Filtration ℕ m0 where
  seq n := ℱ (w + n)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_left h w)
  le' n := ℱ.le (w + n)

theorem shiftFiltration_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (w : ℕ) :
    shiftFiltration ℱ w =
      ⟨fun n ↦ ℱ (w + n), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_left h w),
        fun n ↦ ℱ.le (w + n)⟩ := (rfl)

@[simp]
theorem shiftFiltration_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (w n : ℕ) :
    shiftFiltration ℱ w n = ℱ (w + n) := (rfl)

private lemma aquteEst_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteMLE P_X Θ₁ w
        (fun i ↦ threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω)
        (fun i ↦ bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω) :=
  rfl

private lemma aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteLLR P_X Θ₁ θ₀ w hle init n ω =
      Real.log (bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)
          (aquteEst P_X Θ₁ θ₀ w hle init n ω)
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
        bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) θ₀
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) :=
  rfl

private lemma aquteStop_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (ν : ℝ) (ω : ℕ → ℝ) :
    aquteStop P_X Θ₁ θ₀ w hle init ν ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {t : ℕ | w < t ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init t ω}) :=
  rfl

private def boolToBit (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] private lemma boolToBit_true : boolToBit true = 1 := rfl
@[simp] private lemma boolToBit_false : boolToBit false = -1 := rfl

private lemma boolToBit_injective : Function.Injective boolToBit := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToBit]

private lemma exists_bool_bitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    ∃ v : Fin n → Bool, bitPrefix π ω n = fun i ↦ boolToBit (v i) := by
  refine ⟨fun i ↦ decide (bitPrefix π ω n i = 1), ?_⟩
  ext i
  have hbit : bitPrefix π ω n i = 1 ∨ bitPrefix π ω n i = -1 := by
    rw [bitPrefix_apply]; exact bitSeq_eq_one_or_neg_one π i.1 ω
  rcases hbit with h | h <;> simp [boolToBit, h]

private lemma measurable_of_comp_bitPrefix {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) {n : ℕ} {f : (ℕ → ℝ) → ℝ}
    (g : (Fin n → ℤ) → ℝ) (hf : f = fun ω ↦ g (bitPrefix π ω n)) :
    Measurable[bitFiltration π n] f := by
  rw [hf]
  exact (measurable_of_countable g).comp (measurable_bitPrefix_filtration π n)

private lemma integrable_of_comp_bitPrefix {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) {n : ℕ} {f : (ℕ → ℝ) → ℝ}
    (g : (Fin n → ℤ) → ℝ) (hf : f = fun ω ↦ g (bitPrefix π ω n))
    (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  have hm : Measurable f :=
    (measurable_of_comp_bitPrefix π g hf).mono ((bitFiltration π).le n) le_rfl
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun v : Fin n → Bool ↦ ‖g (fun i ↦ boolToBit (v i))‖)
  refine Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨v, hv⟩ := exists_bool_bitPrefix π n ω
  rw [hf]
  dsimp only
  rw [hv]
  exact Finset.le_sup' (fun u : Fin n → Bool ↦ ‖g (fun i ↦ boolToBit (u i))‖)
    (Finset.mem_univ v)

private noncomputable def aquteEstPrefixFun (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) (hist : Fin n → ℤ) : ℝ :=
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  aquteMLE P_X Θ₁ w
    (fun i ↦ π.step (n - w + i.1) (fun j ↦ hist ⟨j.1, by omega⟩))
    (fun i ↦ hist ⟨n - w + i.1, by omega⟩)

private lemma aquteEst_eq_comp_bitPrefix (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) :
    aquteEst P_X Θ₁ θ₀ w hle init n =
      fun ω ↦ aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn
        (bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω n) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  ext ω
  rw [aquteEst_eq, aquteEstPrefixFun]
  have hτ : (fun i : Fin w ↦ threshSeq π (n - w + i.1) ω) =
      fun i : Fin w ↦ π.step (n - w + i.1) (fun j ↦ bitPrefix π ω n ⟨j.1, by omega⟩) := by
    ext i
    rw [threshSeq_def]
    refine congrArg (π.step (n - w + i.1)) ?_
    ext j
    exact (bitPrefix_apply π ω (n - w + i.1) j).trans
      (bitPrefix_apply π ω n ⟨j.1, by omega⟩).symm
  have hb : (fun i : Fin w ↦ bitSeq π (n - w + i.1) ω) =
      fun i : Fin w ↦ bitPrefix π ω n ⟨n - w + i.1, by omega⟩ := by
    ext i; exact (bitPrefix_apply π ω n ⟨n - w + i.1, by omega⟩).symm
  exact congrArg₂ (aquteMLE P_X Θ₁ w) hτ hb

private noncomputable def aquteLLRPrefixFun (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) (hist : Fin (n + 1) → ℤ) : ℝ :=
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let hist_n : Fin n → ℤ := fun i ↦ hist i.castSucc
  let τ := π.step n hist_n
  let b := hist (Fin.last n)
  let θ_hat := aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn hist_n
  Real.log (bitProb P_X b θ_hat τ / bitProb P_X b θ₀ τ)

private lemma aquteLLR_eq_comp_bitPrefix (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) :
    aquteLLR P_X Θ₁ θ₀ w hle init n =
      fun ω ↦ aquteLLRPrefixFun P_X Θ₁ θ₀ w hle init hn
        (bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω (n + 1)) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  ext ω
  have hprefix : (fun i : Fin n ↦ bitPrefix π ω (n + 1) i.castSucc) = bitPrefix π ω n := by
    ext i
    exact (bitPrefix_apply π ω (n + 1) i.castSucc).trans (bitPrefix_apply π ω n i).symm
  have hlast : bitPrefix π ω (n + 1) (Fin.last n) = bitSeq π n ω :=
    bitPrefix_apply π ω (n + 1) (Fin.last n)
  have hest : aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn (bitPrefix π ω n) :=
    congrFun (aquteEst_eq_comp_bitPrefix P_X Θ₁ θ₀ w hle init hn) ω
  rw [aquteLLR_eq, aquteLLRPrefixFun, hprefix, hlast, ← threshSeq_def, ← hest]

/-- For `w ≤ n`, `aquteLLR ... n` is `bitFiltration π (n + 1)`-measurable. -/
theorem measurable_aquteLLR_filtration (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) :
    Measurable[bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) (n + 1)]
      (aquteLLR P_X Θ₁ θ₀ w hle init n) :=
  measurable_of_comp_bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init)
    (aquteLLRPrefixFun P_X Θ₁ θ₀ w hle init hn)
    (aquteLLR_eq_comp_bitPrefix P_X Θ₁ θ₀ w hle init hn)

/-- For `w ≤ n`, `fun ω ↦ Real.exp (aquteLLR ... n ω)` is integrable under any finite measure. -/
theorem integrable_exp_aquteLLR (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init n ω)) μ := by
  refine integrable_of_comp_bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init)
    (fun hist ↦ Real.exp (aquteLLRPrefixFun P_X Θ₁ θ₀ w hle init hn hist)) ?_ μ
  ext ω
  exact congrArg Real.exp
    (congrFun (aquteLLR_eq_comp_bitPrefix P_X Θ₁ θ₀ w hle init hn) ω)

/-- `aquteStat` is strongly adapted to the quantized bit filtration `bitFiltration`. -/
theorem stronglyAdapted_aquteStat (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max) :
    StronglyAdapted (bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init))
      (aquteStat P_X Θ₁ θ₀ w hle init) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  intro t
  induction t with
  | zero =>
    change StronglyMeasurable[bitFiltration π 0] (fun _ ↦ (0 : ℝ))
    exact @stronglyMeasurable_const _ _ (bitFiltration π 0) _ 0
  | succ m ih =>
    by_cases hm : m < w
    · have hzero : aquteStat P_X Θ₁ θ₀ w hle init (m + 1) = fun _ ↦ (0 : ℝ) := by
        ext ω; exact aquteStat_of_le P_X Θ₁ θ₀ w hle init hm ω
      rw [hzero]
      exact @stronglyMeasurable_const _ _ (bitFiltration π (m + 1)) _ 0
    · have hge : w ≤ m := Nat.le_of_not_lt hm
      have hsucc : aquteStat P_X Θ₁ θ₀ w hle init (m + 1) =
          fun ω ↦ max (aquteStat P_X Θ₁ θ₀ w hle init m ω) 0 +
            aquteLLR P_X Θ₁ θ₀ w hle init m ω := by
        ext ω; exact aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init hge ω
      rw [hsucc]
      have ih_mono : StronglyMeasurable[bitFiltration π (m + 1)]
          (aquteStat P_X Θ₁ θ₀ w hle init m) :=
        ih.mono ((bitFiltration π).mono (Nat.le_succ m))
      have hmax : StronglyMeasurable[bitFiltration π (m + 1)]
          (fun ω ↦ max (aquteStat P_X Θ₁ θ₀ w hle init m ω) 0) := by
        let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (m + 1)
        exact ih_mono.sup stronglyMeasurable_const
      have hllr : StronglyMeasurable[bitFiltration π (m + 1)]
          (aquteLLR P_X Θ₁ θ₀ w hle init m) :=
        (measurable_aquteLLR_filtration P_X Θ₁ θ₀ w hle init hge).stronglyMeasurable
      exact hmax.add hllr

/-- Bridge between the shifted `aquteStat` and the canonical `cusumProcess` on shifted LLRs. -/
theorem cusumProcess_aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    cusumProcess (fun k x ↦ aquteLLR P_X Θ₁ θ₀ w hle init (w + k) x) n ω =
      max (aquteStat P_X Θ₁ θ₀ w hle init (w + n) ω) 0 := by
  induction n with
  | zero =>
    rw [cusumProcess_zero, Nat.add_zero, aquteStat_of_le P_X Θ₁ θ₀ w hle init le_rfl ω,
      max_self]
  | succ k ih =>
    rw [cusumProcess_succ, ih, ← Nat.add_assoc,
      aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init (Nat.le_add_right w k) ω]

/-- Bridge between the shifted `aquteSR` and `shiryaevRobertsProcess` with head-start `0`. -/
theorem aquteSR_add_eq_shiryaevRobertsProcess (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteSR P_X Θ₁ θ₀ w hle init (w + n) ω =
      shiryaevRobertsProcess (fun k x ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init (w + k) x))
        0 n ω := by
  induction n with
  | zero =>
    rw [Nat.add_zero, aquteSR_of_le P_X Θ₁ θ₀ w hle init le_rfl ω, shiryaevRobertsProcess_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, aquteSR_succ_of_ge P_X Θ₁ θ₀ w hle init (Nat.le_add_right w k) ω, ih,
      shiryaevRobertsProcess_succ, add_comm 1]

private lemma sInf_natCast_image_of_nonempty {S : Set ℕ} (h : S.Nonempty) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ((sInf S : ℕ) : WithTop ℕ) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le (Set.mem_image_of_mem Nat.cast (Nat.sInf_mem h))
  · rintro _ ⟨k, hk, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)

private lemma sInf_natCast_image_of_not_nonempty {S : Set ℕ} (h : ¬ S.Nonempty) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ⊤ := by
  have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  simp [hemp]

/-- For positive threshold `0 < ν`, `aquteStop` equals `w` plus the shifted `cusumStoppingTime`. -/
theorem aquteStop_eq_add_cusumStoppingTime (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {ν : ℝ} (hν : 0 < ν) (ω : ℕ → ℝ) :
    aquteStop P_X Θ₁ θ₀ w hle init ν ω =
      (w : WithTop ℕ) +
        cusumStoppingTime (fun n x ↦ aquteLLR P_X Θ₁ θ₀ w hle init (w + n) x) ν ω := by
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n x ↦ aquteLLR P_X Θ₁ θ₀ w hle init (w + n) x
  let S : Set ℕ := {n : ℕ | ν ≤ cusumProcess Z n ω}
  let T : Set ℕ := {t : ℕ | w < t ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init t ω}
  have hT_eq : T = (fun n ↦ w + n) '' S := by
    ext t
    simp only [T, S, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨htw, hstat⟩
      refine ⟨t - w, ?_, Nat.add_sub_cancel' htw.le⟩
      rw [cusumProcess_aquteLLR_eq, Nat.add_sub_cancel' htw.le]
      exact hstat.trans (le_max_left _ _)
    · rintro ⟨n, hn, rfl⟩
      have hn_pos : 0 < n := by
        by_contra h0
        have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
        subst h0'
        rw [cusumProcess_zero] at hn
        exact (hn.trans_lt' hν).false
      rw [cusumProcess_aquteLLR_eq] at hn
      refine ⟨Nat.lt_add_of_pos_right hn_pos, ?_⟩
      exact (le_max_iff.mp hn).resolve_right hν.not_ge
  rw [aquteStop_eq, cusumStoppingTime_def]
  change sInf ((Nat.cast : ℕ → WithTop ℕ) '' T) =
    (w : WithTop ℕ) + sInf ((Nat.cast : ℕ → WithTop ℕ) '' S)
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := by rw [hT_eq]; exact hS.image _
    rw [sInf_natCast_image_of_nonempty hT, sInf_natCast_image_of_nonempty hS]
    have hmin : sInf T = w + sInf S := by
      refine le_antisymm ?_ ?_
      · exact Nat.sInf_le (hT_eq ▸ Set.mem_image_of_mem _ (Nat.sInf_mem hS))
      · have hs : sInf T ∈ (fun n ↦ w + n) '' S := hT_eq ▸ Nat.sInf_mem hT
        obtain ⟨n, hn, hnt⟩ := hs
        rw [← hnt]
        exact Nat.add_le_add_left (Nat.sInf_le hn) w
    rw [hmin, Nat.cast_add]
  · have hT : ¬ T.Nonempty := by rw [hT_eq]; exact fun h ↦ hS h.of_image
    rw [sInf_natCast_image_of_not_nonempty hT, sInf_natCast_image_of_not_nonempty hS]
    simp

/-- `aquteStop` is a stopping time with respect to `bitFiltration`. -/
theorem isStoppingTime_aquteStop (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (ν : ℝ) :
    IsStoppingTime (bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init))
      (aquteStop P_X Θ₁ θ₀ w hle init ν) := by
  classical
  have heq : aquteStop P_X Θ₁ θ₀ w hle init ν =
      hittingAfter (aquteStat P_X Θ₁ θ₀ w hle init) (Set.Ici ν) (w + 1) := by
    ext ω
    rw [aquteStop_eq, hittingAfter_def]
    have hset : {t : ℕ | w < t ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init t ω} =
        {i : ℕ | w + 1 ≤ i ∧ aquteStat P_X Θ₁ θ₀ w hle init i ω ∈ Set.Ici ν} := by
      ext t; simp
    rw [hset]
    dsimp only
    split_ifs with h
    · exact sInf_natCast_image_of_nonempty h
    · exact sInf_natCast_image_of_not_nonempty h
  rw [heq]
  exact (stronglyAdapted_aquteStat P_X Θ₁ θ₀ w hle init).adapted.isStoppingTime_hittingAfter
    measurableSet_Ici

/-- For `t > w`, `exp(S_t) ≤ L_t` pathwise (`lem:arl` auxiliary comparison). -/
theorem exp_aquteStat_le_aquteSR (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {t : ℕ} (ht : w < t) (ω : ℕ → ℝ) :
    Real.exp (aquteStat P_X Θ₁ θ₀ w hle init t ω) ≤ aquteSR P_X Θ₁ θ₀ w hle init t ω := by
  have hSR_nonneg : ∀ k, 0 ≤ aquteSR P_X Θ₁ θ₀ w hle init k ω := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ m ihm =>
      by_cases hm : m < w
      · rw [aquteSR_of_le P_X Θ₁ θ₀ w hle init hm ω]
      · rw [aquteSR_succ_of_ge P_X Θ₁ θ₀ w hle init (Nat.le_of_not_lt hm) ω]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (w + 1) + n := ⟨t - (w + 1), by omega⟩
  induction n with
  | zero =>
    rw [Nat.add_zero, aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init le_rfl ω,
      aquteSR_succ_of_ge P_X Θ₁ θ₀ w hle init le_rfl ω,
      aquteStat_of_le P_X Θ₁ θ₀ w hle init le_rfl ω,
      aquteSR_of_le P_X Θ₁ θ₀ w hle init le_rfl ω]
    simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hge : w ≤ (w + 1) + k := by omega
    rw [← Nat.add_assoc, aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init hge ω,
      aquteSR_succ_of_ge P_X Θ₁ θ₀ w hle init hge ω, Real.exp_add]
    have hmax : Real.exp (max (aquteStat P_X Θ₁ θ₀ w hle init ((w + 1) + k) ω) 0) ≤
        aquteSR P_X Θ₁ θ₀ w hle init ((w + 1) + k) ω + 1 := by
      rw [Real.exp_monotone.map_max, Real.exp_zero]
      exact max_le (ih'.trans (le_add_of_nonneg_right zero_le_one))
        (le_add_of_nonneg_left (hSR_nonneg _))
    exact mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le

/-! ### 2. `lem:arl`: Pre-Change Martingale and ARL Lower Bound -/

/-- Under compactness of `Θ₁` and continuity/positivity of `q(·, τ)`, the sliding-window MLE
`aquteEst` belongs to `Θ₁` everywhere. -/
theorem aquteEst_mem (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty)
    (hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁)
    (h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω ∈ Θ₁ := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let τ_win : Fin w → ℝ := fun i ↦ threshSeq π (n - w + i.1) ω
  let b_win : Fin w → ℤ := fun i ↦ bitSeq π (n - w + i.1) ω
  have hcont_sum : ContinuousOn (windowLogLikSum P_X w τ_win b_win) Θ₁ := by
    have heq : windowLogLikSum P_X w τ_win b_win =
        fun θ ↦ ∑ i : Fin w, Real.log (bitProb P_X (b_win i) θ (τ_win i)) := by
      ext θ; exact windowLogLikSum_def P_X w τ_win b_win θ
    rw [heq]
    have hterm : ∀ i : Fin w,
        ContinuousOn (fun θ ↦ Real.log (bitProb P_X (b_win i) θ (τ_win i))) Θ₁ := by
      intro i
      refine ContinuousOn.log ?_ fun θ hθ ↦ ?_
      · have hτ : τ_win i ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc π (n - w + i.1) ω
        rcases bitSeq_eq_one_or_neg_one π (n - w + i.1) ω with hb | hb
        · have hfn : (fun θ ↦ bitProb P_X (b_win i) θ (τ_win i)) =
              fun θ ↦ cdf (P_X θ) (τ_win i) := by
            ext θ; simp [b_win, hb]
          rw [hfn]; exact hcont (τ_win i) hτ
        · have hfn : (fun θ ↦ bitProb P_X (b_win i) θ (τ_win i)) =
              fun θ ↦ 1 - cdf (P_X θ) (τ_win i) := by
            ext θ; simp [b_win, hb]
          rw [hfn]; exact continuousOn_const.sub (hcont (τ_win i) hτ)
      · have hτ : τ_win i ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc π (n - w + i.1) ω
        have hq := h1 θ hθ (τ_win i) hτ
        rcases bitSeq_eq_one_or_neg_one π (n - w + i.1) ω with hb | hb
        · simp [b_win, hb, hq.1.ne']
        · simp [b_win, hb, (sub_pos.mpr hq.2).ne']
    suffices ∀ S : Finset (Fin w),
        ContinuousOn (fun θ ↦ ∑ i ∈ S, Real.log (bitProb P_X (b_win i) θ (τ_win i))) Θ₁ from
      this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      have hins : (fun θ ↦ ∑ i ∈ insert a s, Real.log (bitProb P_X (b_win i) θ (τ_win i))) =
          fun θ ↦ Real.log (bitProb P_X (b_win a) θ (τ_win a)) +
            ∑ i ∈ s, Real.log (bitProb P_X (b_win i) θ (τ_win i)) := by
        ext θ; exact Finset.sum_insert ha
      rw [hins]
      exact (hterm a).add ih
  obtain ⟨θ_max, hθ_mem, hθ_max⟩ := hΘ₁.exists_isMaxOn hΘ₁_ne hcont_sum
  exact aquteMLE_mem ⟨θ_max, hθ_mem, fun θ' hθ' ↦ hθ_max hθ'⟩

private lemma condExp_exp_aquteLLR_formula (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} {θ₀ : ℝ}
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    [IsProbabilityMeasure (P_X θ₀)]
    {n : ℕ} (hn : w ≤ n) :
    (preChangeMeasure P_X θ₀)[
        fun ω ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init n ω) |
        bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) n] =ᵐ[preChangeMeasure P_X θ₀]
      fun ω ↦
        cdf (P_X θ₀) (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) *
          Real.exp (Real.log
            (bitProb P_X 1 (aquteEst P_X Θ₁ θ₀ w hle init n ω)
              (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
            bitProb P_X 1 θ₀ (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω))) +
        (1 - cdf (P_X θ₀) (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) *
          Real.exp (Real.log
            (bitProb P_X (-1) (aquteEst P_X Θ₁ θ₀ w hle init n ω)
              (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
            bitProb P_X (-1) θ₀ (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω))) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let P₀ := preChangeMeasure P_X θ₀
  let c₁ : (ℕ → ℝ) → ℝ := fun ω ↦ Real.exp (Real.log
    (bitProb P_X 1 (aquteEst P_X Θ₁ θ₀ w hle init n ω) (threshSeq π n ω) /
      bitProb P_X 1 θ₀ (threshSeq π n ω)))
  let c₂ : (ℕ → ℝ) → ℝ := fun ω ↦ Real.exp (Real.log
    (bitProb P_X (-1) (aquteEst P_X Θ₁ θ₀ w hle init n ω) (threshSeq π n ω) /
      bitProb P_X (-1) θ₀ (threshSeq π n ω)))
  let i₁ : (ℕ → ℝ) → ℝ := fun ω ↦ if bitSeq π n ω = 1 then 1 else 0
  let i₂ : (ℕ → ℝ) → ℝ := fun ω ↦ if bitSeq π n ω = -1 then 1 else 0
  have heq : (fun ω ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init n ω)) =
      fun ω ↦ c₁ ω * i₁ ω + c₂ ω * i₂ ω := by
    ext ω
    rcases bitSeq_eq_one_or_neg_one π n ω with hb | hb
    · simp [aquteLLR_eq, π, c₁, c₂, i₁, i₂, hb]
    · simp [aquteLLR_eq, π, c₁, c₂, i₁, i₂, hb]
  let g₁ : (Fin n → ℤ) → ℝ := fun hist ↦ Real.exp (Real.log
    (bitProb P_X 1 (aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn hist) (π.step n hist) /
      bitProb P_X 1 θ₀ (π.step n hist)))
  let g₂ : (Fin n → ℤ) → ℝ := fun hist ↦ Real.exp (Real.log
    (bitProb P_X (-1) (aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn hist) (π.step n hist) /
      bitProb P_X (-1) θ₀ (π.step n hist)))
  have hc₁_eq : c₁ = fun ω ↦ g₁ (bitPrefix π ω n) := by
    ext ω
    have hest := congrFun (aquteEst_eq_comp_bitPrefix P_X Θ₁ θ₀ w hle init hn) ω
    change Real.exp (Real.log (bitProb P_X 1 (aquteEst P_X Θ₁ θ₀ w hle init n ω)
        (threshSeq π n ω) / bitProb P_X 1 θ₀ (threshSeq π n ω))) =
      Real.exp (Real.log (bitProb P_X 1 (aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn
        (bitPrefix π ω n)) (π.step n (bitPrefix π ω n)) /
        bitProb P_X 1 θ₀ (π.step n (bitPrefix π ω n))))
    rw [threshSeq_def, hest]
  have hc₂_eq : c₂ = fun ω ↦ g₂ (bitPrefix π ω n) := by
    ext ω
    have hest := congrFun (aquteEst_eq_comp_bitPrefix P_X Θ₁ θ₀ w hle init hn) ω
    change Real.exp (Real.log (bitProb P_X (-1) (aquteEst P_X Θ₁ θ₀ w hle init n ω)
        (threshSeq π n ω) / bitProb P_X (-1) θ₀ (threshSeq π n ω))) =
      Real.exp (Real.log (bitProb P_X (-1) (aquteEstPrefixFun P_X Θ₁ θ₀ w hle init hn
        (bitPrefix π ω n)) (π.step n (bitPrefix π ω n)) /
        bitProb P_X (-1) θ₀ (π.step n (bitPrefix π ω n))))
    rw [threshSeq_def, hest]
  have hm_c₁ : StronglyMeasurable[bitFiltration π n] c₁ :=
    (measurable_of_comp_bitPrefix π g₁ hc₁_eq).stronglyMeasurable
  have hm_c₂ : StronglyMeasurable[bitFiltration π n] c₂ :=
    (measurable_of_comp_bitPrefix π g₂ hc₂_eq).stronglyMeasurable
  have hi₁_meas : Measurable i₁ :=
    Measurable.ite ((measurable_bitSeq π n) (measurableSet_singleton 1))
      measurable_const measurable_const
  have hi₂_meas : Measurable i₂ :=
    Measurable.ite ((measurable_bitSeq π n) (measurableSet_singleton (-1)))
      measurable_const measurable_const
  have hi₁_int : Integrable i₁ P₀ := by
    refine Integrable.of_bound hi₁_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    dsimp [i₁]; split_ifs <;> norm_num
  have hi₂_int : Integrable i₂ P₀ := by
    refine Integrable.of_bound hi₂_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    dsimp [i₂]; split_ifs <;> norm_num
  have hc₁i₁_int : Integrable (fun ω ↦ c₁ ω * i₁ ω) P₀ := by
    have hb₁ : ∀ ω, ‖i₁ ω‖ ≤ (1 : ℝ) := fun ω ↦ by dsimp [i₁]; split_ifs <;> norm_num
    have hmul : Integrable (fun ω ↦ i₁ ω * c₁ ω) P₀ :=
      (integrable_of_comp_bitPrefix π g₁ hc₁_eq P₀).bdd_mul
        hi₁_meas.aestronglyMeasurable (Eventually.of_forall hb₁)
    simpa only [mul_comm (c₁ _)] using hmul
  have hc₂i₂_int : Integrable (fun ω ↦ c₂ ω * i₂ ω) P₀ := by
    have hb₂ : ∀ ω, ‖i₂ ω‖ ≤ (1 : ℝ) := fun ω ↦ by dsimp [i₂]; split_ifs <;> norm_num
    have hmul : Integrable (fun ω ↦ i₂ ω * c₂ ω) P₀ :=
      (integrable_of_comp_bitPrefix π g₂ hc₂_eq P₀).bdd_mul
        hi₂_meas.aestronglyMeasurable (Eventually.of_forall hb₂)
    simpa only [mul_comm (c₂ _)] using hmul
  have hcond_i₁ : P₀[i₁ | bitFiltration π n] =ᵐ[P₀] fun ω ↦ cdf (P_X θ₀) (threshSeq π n ω) := by
    have hi₁_int' : Integrable (fun ω ↦ if bitSeq π n ω = 1 then (1 : ℝ) else 0)
        (Measure.infinitePi fun _ : ℕ ↦ P_X θ₀) := by
      dsimp only [P₀] at hi₁_int
      rwa [← preChangeMeasure_def]
    have h := condExp_bitSeq_fn_infinitePi (fun _ : ℕ ↦ P_X θ₀) π n
      (fun _ b ↦ if b = 1 then (1 : ℝ) else 0) measurable_const measurable_const
      hi₁_int' ?_
    · dsimp only [P₀]
      rw [preChangeMeasure_def]
      refine h.trans (Eventually.of_forall fun ω ↦ ?_)
      simp
    · have hmcdf : Measurable (fun ω ↦ cdf (P_X θ₀) (threshSeq π n ω)) :=
        (monotone_cdf (P_X θ₀)).measurable.comp (measurable_threshSeq π n)
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · simpa using hmcdf.aestronglyMeasurable
      · have h0 := cdf_nonneg (P_X θ₀) (threshSeq π n ω)
        have h1 := cdf_le_one (P_X θ₀) (threshSeq π n ω)
        simp [Real.norm_of_nonneg h0, h1]
  have hcond_i₂ : P₀[i₂ | bitFiltration π n] =ᵐ[P₀]
      fun ω ↦ 1 - cdf (P_X θ₀) (threshSeq π n ω) := by
    have hi₂_int' : Integrable (fun ω ↦ if bitSeq π n ω = -1 then (1 : ℝ) else 0)
        (Measure.infinitePi fun _ : ℕ ↦ P_X θ₀) := by
      dsimp only [P₀] at hi₂_int
      rwa [← preChangeMeasure_def]
    have h := condExp_bitSeq_fn_infinitePi (fun _ : ℕ ↦ P_X θ₀) π n
      (fun _ b ↦ if b = -1 then (1 : ℝ) else 0) measurable_const measurable_const
      hi₂_int' ?_
    · dsimp only [P₀]
      rw [preChangeMeasure_def]
      refine h.trans (Eventually.of_forall fun ω ↦ ?_)
      simp
    · have hmcdf : Measurable (fun ω ↦ 1 - cdf (P_X θ₀) (threshSeq π n ω)) :=
        measurable_const.sub ((monotone_cdf (P_X θ₀)).measurable.comp (measurable_threshSeq π n))
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · simpa using hmcdf.aestronglyMeasurable
      · have h1 := cdf_le_one (P_X θ₀) (threshSeq π n ω)
        have hnn : 0 ≤ 1 - cdf (P_X θ₀) (threshSeq π n ω) := sub_nonneg.mpr h1
        have hle1 : 1 - cdf (P_X θ₀) (threshSeq π n ω) ≤ 1 :=
          sub_le_self 1 (cdf_nonneg (P_X θ₀) (threshSeq π n ω))
        simp [Real.norm_of_nonneg hnn, hle1]
  have hadd : P₀[fun ω ↦ c₁ ω * i₁ ω + c₂ ω * i₂ ω | bitFiltration π n] =ᵐ[P₀]
      P₀[fun ω ↦ c₁ ω * i₁ ω | bitFiltration π n] +
        P₀[fun ω ↦ c₂ ω * i₂ ω | bitFiltration π n] :=
    condExp_add hc₁i₁_int hc₂i₂_int (bitFiltration π n)
  have hmul₁ := condExp_mul_of_stronglyMeasurable_left hm_c₁ hc₁i₁_int hi₁_int
  have hmul₂ := condExp_mul_of_stronglyMeasurable_left hm_c₂ hc₂i₂_int hi₂_int
  rw [heq]
  refine hadd.trans ?_
  filter_upwards [hmul₁, hmul₂, hcond_i₁, hcond_i₂] with ω h1ω h2ω hi1ω hi2ω
  change P₀[c₁ * i₁ | bitFiltration π n] ω + P₀[c₂ * i₂ | bitFiltration π n] ω = _
  rw [h1ω, h2ω, Pi.mul_apply, Pi.mul_apply, hi1ω, hi2ω]
  dsimp only [c₁, c₂, π]
  ring

/-- Supermartingale conditional expectation bound `P_∞[exp(ℓ_{n+1}) | ℱ_n] ≤ᵐ 1` without
requiring strict positivity of `cdf (P_X θ₀) τ`. -/
theorem condExp_exp_aquteLLR_le (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} {θ₀ : ℝ}
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    [IsProbabilityMeasure (P_X θ₀)]
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty)
    (hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁)
    (h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : w ≤ n) :
    (preChangeMeasure P_X θ₀)[
        fun ω ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init n ω) |
        bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) n] ≤ᵐ[preChangeMeasure P_X θ₀] 1 := by
  refine (condExp_exp_aquteLLR_formula P_X w hle init hn).le.trans
    (Eventually.of_forall fun ω ↦ ?_)
  set τ := threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω
  set θ_hat := aquteEst P_X Θ₁ θ₀ w hle init n ω
  have hτ : τ ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc _ n ω
  have hθ_hat : θ_hat ∈ Θ₁ := aquteEst_mem P_X θ₀ w hle init hΘ₁ hΘ₁_ne hcont h1 n ω
  have hp : cdf (P_X θ_hat) τ ∈ Set.Ioo 0 1 := h1 θ_hat hθ_hat τ hτ
  set q := cdf (P_X θ₀) τ
  set p := cdf (P_X θ_hat) τ
  have hq0 : 0 ≤ q := cdf_nonneg (P_X θ₀) τ
  have hq1 : q ≤ 1 := cdf_le_one (P_X θ₀) τ
  simp only [bitProb_one, bitProb_neg_one, Pi.one_apply]
  change q * Real.exp (Real.log (p / q)) + (1 - q) * Real.exp (Real.log ((1 - p) / (1 - q))) ≤ 1
  rcases hq0.eq_or_lt with hq_zero | hq_pos
  · rw [← hq_zero, zero_mul, zero_add, sub_zero, one_mul, div_one,
      Real.exp_log (sub_pos.mpr hp.2)]
    linarith [hp.1]
  · rcases hq1.eq_or_lt with hq_one | hq_lt_one
    · rw [hq_one, one_mul, sub_self, zero_mul, add_zero, div_one, Real.exp_log hp.1]
      exact hp.2.le
    · rw [Real.exp_log (div_pos hp.1 hq_pos),
        Real.exp_log (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq_lt_one)),
        mul_div_cancel₀ _ hq_pos.ne', mul_div_cancel₀ _ (sub_pos.mpr hq_lt_one).ne']
      linarith

/-- Exact conditional expectation `P_∞[exp(ℓ_{n+1}) | ℱ_n] =ᵐ 1` (`lem:arl`). -/
theorem condExp_exp_aquteLLR (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} {θ₀ : ℝ}
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    [IsProbabilityMeasure (P_X θ₀)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty)
    (hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁)
    (h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : w ≤ n) :
    (preChangeMeasure P_X θ₀)[
        fun ω ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init n ω) |
        bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) n] =ᵐ[preChangeMeasure P_X θ₀] 1 := by
  refine (condExp_exp_aquteLLR_formula P_X w hle init hn).trans
    (Eventually.of_forall fun ω ↦ ?_)
  set τ := threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω
  set θ_hat := aquteEst P_X Θ₁ θ₀ w hle init n ω
  have hτ : τ ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc _ n ω
  have hθ_hat : θ_hat ∈ Θ₁ := aquteEst_mem P_X θ₀ w hle init hΘ₁ hΘ₁_ne hcont h1 n ω
  have hp := h1 θ_hat hθ_hat τ hτ
  have hq := h0 τ hτ
  simp only [bitProb_one, bitProb_neg_one, Pi.one_apply]
  rw [Real.exp_log (div_pos hp.1 hq.1),
    Real.exp_log (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)),
    mul_div_cancel₀ _ hq.1.ne', mul_div_cancel₀ _ (sub_pos.mpr hq.2).ne']
  ring

/-- `lem:arl` martingale property: `{L_{w+n} - n}_{n ≥ 0}` is a `P_∞`-martingale with respect to
the shifted bit filtration `shiftFiltration (bitFiltration π) w`. -/
theorem martingale_aquteSR_sub (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} {θ₀ : ℝ}
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    [IsProbabilityMeasure (P_X θ₀)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty)
    (hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁)
    (h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1) :
    Martingale
      (fun n ω ↦ aquteSR P_X Θ₁ θ₀ w hle init (w + n) ω - (n : ℝ))
      (shiftFiltration (bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init)) w)
      (preChangeMeasure P_X θ₀) := by
  let L : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init (w + k) ω)
  have heq : (fun n ω ↦ aquteSR P_X Θ₁ θ₀ w hle init (w + n) ω - (n : ℝ)) =
      fun n ω ↦ shiryaevRobertsProcess L 0 n ω - (0 + (n : ℝ)) := by
    ext n ω
    rw [aquteSR_add_eq_shiryaevRobertsProcess, zero_add]
  rw [heq]
  refine ProbabilityTheory.martingale_shiryaevRobertsProcess_sub_drift
    (ℱ := shiftFiltration (bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init)) w)
    (P₀ := preChangeMeasure P_X θ₀) (L := L) (r := 0) le_rfl ?_ ?_ ?_ ?_
  · intro n
    have hm : Measurable[bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) (w + (n + 1))] (L n) := by
      rw [← Nat.add_assoc]
      exact Real.measurable_exp.comp
        (measurable_aquteLLR_filtration P_X Θ₁ θ₀ w hle init (Nat.le_add_right w n))
    exact hm.stronglyMeasurable
  · intro n
    exact integrable_exp_aquteLLR P_X Θ₁ θ₀ w hle init (Nat.le_add_right w n)
      (preChangeMeasure P_X θ₀)
  · intro n
    exact Eventually.of_forall fun ω ↦ (Real.exp_pos _).le
  · intro n
    exact condExp_exp_aquteLLR P_X w hle init h0 hΘ₁ hΘ₁_ne hcont h1 (Nat.le_add_right w n)

/-- Lemma `lem:arl` (`ITW_Final_Final.tex:463-508`): for `w > 0` and `γ > 1`, the pre-change ARL
of `aquteStop` at threshold `ν = Real.log γ` strictly exceeds `γ`. -/
theorem aquteStop_arl_gt (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} {θ₀ : ℝ}
    {w : ℕ} (hw : 0 < w) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {γ : ℝ} (hγ : 1 < γ)
    [IsProbabilityMeasure (P_X θ₀)]
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty)
    (hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁)
    (h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal γ < arl P_X θ₀ (aquteStop P_X Θ₁ θ₀ w hle init (Real.log γ)) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let P₀ := preChangeMeasure P_X θ₀
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ aquteLLR P_X Θ₁ θ₀ w hle init (w + n) ω
  let ℱ' := shiftFiltration (bitFiltration π) w
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hcusum : ENNReal.ofReal γ ≤
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z (Real.log γ) ω) ∂P₀ := by
    refine ProbabilityTheory.ofReal_le_lintegral_cusumStoppingTime_log (ℱ := ℱ') (P₀ := P₀)
      (Z := Z) hγ ?_ ?_ ?_
    · intro n
      have hm : Measurable[bitFiltration π (w + (n + 1))] (Z n) := by
        rw [← Nat.add_assoc]
        exact measurable_aquteLLR_filtration P_X Θ₁ θ₀ w hle init (Nat.le_add_right w n)
      exact hm.stronglyMeasurable
    · intro n
      exact integrable_exp_aquteLLR P_X Θ₁ θ₀ w hle init (Nat.le_add_right w n) P₀
    · intro n
      exact condExp_exp_aquteLLR_le P_X w hle init hΘ₁ hΘ₁_ne hcont h1 (Nat.le_add_right w n)
  have harl_eq : arl P_X θ₀ (aquteStop P_X Θ₁ θ₀ w hle init (Real.log γ)) =
      (w : ℝ≥0∞) + ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z (Real.log γ) ω) ∂P₀ := by
    rw [arl_def]
    have hadd_toENNReal : ∀ t : WithTop ℕ,
        ENat.toENNReal ((w : WithTop ℕ) + t) = (w : ℝ≥0∞) + ENat.toENNReal t := by
      intro t
      cases t with
      | top =>
        change ENat.toENNReal ((w : WithTop ℕ) + (⊤ : WithTop ℕ)) =
          (w : ℝ≥0∞) + ENat.toENNReal (⊤ : ℕ∞)
        rw [WithTop.add_top, ENat.toENNReal_top, add_top]
        exact ENat.toENNReal_top
      | coe k =>
        change ENat.toENNReal (((w + k : ℕ) : ℕ∞)) = (w : ℝ≥0∞) + ENat.toENNReal ((k : ℕ) : ℕ∞)
        rw [ENat.toENNReal_coe, ENat.toENNReal_coe, Nat.cast_add]
    have hpt : (fun ω ↦ ENat.toENNReal (aquteStop P_X Θ₁ θ₀ w hle init (Real.log γ) ω)) =
        fun ω ↦ (w : ℝ≥0∞) + ENat.toENNReal (cusumStoppingTime Z (Real.log γ) ω) := by
      ext ω
      rw [aquteStop_eq_add_cusumStoppingTime P_X Θ₁ θ₀ w hle init hlog ω, hadd_toENNReal]
    rw [hpt, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hw_pos : (0 : ℝ≥0∞) < (w : ℝ≥0∞) := Nat.cast_pos.mpr hw
  have hlt : ENNReal.ofReal γ <
      (w : ℝ≥0∞) + ENNReal.ofReal γ := by
    simpa [add_comm] using ENNReal.lt_add_right ENNReal.ofReal_ne_top hw_pos.ne'
  exact harl_eq ▸ hlt.trans_le (add_le_add le_rfl hcusum)

/-- Lemma `lem:arl` deduced directly from standing assumptions `(A1)`, `(A2)`, and `(A3)`. -/
theorem aquteStop_arl_gt_of_A1_A2_A3 (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} {θ₀ θ₁ : ℝ}
    {w : ℕ} (hw : 0 < w) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {γ : ℝ} (hγ : 1 < γ)
    [IsProbabilityMeasure (P_X θ₀)]
    (hA1 : AssumptionA1 Θ₁ θ₁)
    (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) :
    ENNReal.ofReal γ < arl P_X θ₀ (aquteStop P_X Θ₁ θ₀ w hle init (Real.log γ)) := by
  have hΘ₁ : IsCompact Θ₁ := hA1.1
  have hΘ₁_ne : Θ₁.Nonempty := ⟨θ₁, interior_subset hA1.2⟩
  obtain ⟨U, _, hsub, hcd⟩ := hA2
  have hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁ := by
    intro τ hτ
    have hmap : MapsTo (fun θ : ℝ ↦ (θ, τ)) Θ₁ U :=
      fun θ hθ ↦ hsub ⟨hθ, hτ⟩
    exact hcd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  obtain ⟨δ, hδ, hbounds⟩ := hA3
  have h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1 := by
    intro θ hθ τ hτ
    obtain ⟨hlo, hhi⟩ := hbounds θ hθ τ hτ
    exact ⟨lt_of_lt_of_le hδ.1 hlo, lt_of_le_of_lt hhi (by linarith [hδ.1])⟩
  exact aquteStop_arl_gt P_X hw hle init hγ hΘ₁ hΘ₁_ne hcont h1

/-! ### 3. Repaired `lem:worst-case`: Supremum over Initial Policies -/

private def bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin n → Bool) : Set (ℕ → ℝ) :=
  {ω | bitPrefix π ω n = fun i ↦ boolToBit (v i)}

private lemma measurableSet_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin n → Bool) : MeasurableSet[bitFiltration π n] (bitCyl π n v) :=
  (measurable_bitPrefix_filtration π n) (measurableSet_singleton _)

private lemma measurableSet_amb_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin n → Bool) : MeasurableSet (bitCyl π n v) :=
  (bitFiltration π).le n _ (measurableSet_bitCyl π n v)

private lemma pairwiseDisjoint_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) : (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint (bitCyl π n) := by
  intro v₁ _ v₂ _ hne
  refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
  ext i; exact boolToBit_injective (congrFun (h₁.symm.trans h₂) i)

private lemma bitFiltration_le_comap_bitPrefix {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (n : ℕ) :
    bitFiltration π n ≤ MeasurableSpace.comap (bitPrefix π · n) ⊤ := by
  rw [bitFiltration_def, prefixFiltration_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hcoord : bitSeq π k = (fun f : Fin n → ℤ ↦ f ⟨k, hk⟩) ∘ (bitPrefix π · n) := by
    ext ω; exact (bitPrefix_apply π ω n ⟨k, hk⟩).symm
  rw [hcoord, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

private lemma exists_finset_bitCyl_eq {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {n : ℕ} {A : Set (ℕ → ℝ)} (hA : MeasurableSet[bitFiltration π n] A) :
    ∃ S : Finset (Fin n → Bool), A = ⋃ v ∈ S, bitCyl π n v := by
  classical
  rcases bitFiltration_le_comap_bitPrefix π n A hA with ⟨T, _, rfl⟩
  refine ⟨Finset.univ.filter (fun v ↦ (fun i ↦ boolToBit (v i)) ∈ T), ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, bitCyl, Set.mem_ofPred_eq]
  constructor
  · intro hω
    obtain ⟨v, hv⟩ := exists_bool_bitPrefix π n ω
    exact ⟨v, by simpa [hv] using hω, hv⟩
  · rintro ⟨v, hvT, hvω⟩
    have hv' : (fun i ↦ boolToBit (v i)) ∈ T := (Finset.mem_filter.mp hvT).2
    exact hvω ▸ hv'

private noncomputable def shiftInit (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {κ : ℕ} (h_pre : Fin κ → ℤ) : QuantizationPolicy τ_min τ_max where
  step n b_post :=
    (aqutePolicy P_X Θ₁ θ₀ w hle init).step (κ + n) (Fin.append h_pre b_post)
  mem_Icc n b_post :=
    (aqutePolicy P_X Θ₁ θ₀ w hle init).mem_Icc (κ + n) (Fin.append h_pre b_post)

private def shiftPath (κ : ℕ) (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  ω (κ + n)

private lemma measurable_shiftPath (κ : ℕ) : Measurable (shiftPath κ) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (κ + n)

private lemma fin_append_snoc {α : Type*} {κ n : ℕ} (a : Fin κ → α) (b : Fin n → α) (x : α) :
    Fin.snoc (Fin.append a b) x = Fin.append a (Fin.snoc b x) := by
  refine funext fun i : Fin (κ + (n + 1)) ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, Fin.snoc_castAdd, Fin.append_left]
  · rw [Fin.append_right]
    have h := congrFun (Fin.snoc_comp_natAdd (Fin.append a b) x) j
    dsimp only [Function.comp_apply] at h
    rw [h]
    congr 1
    ext k
    exact Fin.append_right a b k

private lemma aqutePolicyStep_cast (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (init : QuantizationPolicy τ_min τ_max)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h₁ : Fin m₁ → ℤ) (h₂ : Fin m₂ → ℤ)
    (h : ∀ i : Fin m₁, h₁ i = h₂ ⟨i.1, hm ▸ i.2⟩) :
    aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init m₁ h₁ =
      aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init m₂ h₂ := by
  subst hm
  exact congrArg (aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init m₁) (funext h)

private lemma aqutePolicy_step_shiftInit (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {κ : ℕ} (h_pre : Fin κ → ℤ) (n : ℕ) (b_post : Fin n → ℤ) :
    (aqutePolicy P_X Θ₁ θ₀ w hle (shiftInit P_X Θ₁ θ₀ w hle init h_pre)).step n b_post =
      (aqutePolicy P_X Θ₁ θ₀ w hle init).step (κ + n) (Fin.append h_pre b_post) := by
  change aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max
      (shiftInit P_X Θ₁ θ₀ w hle init h_pre) n b_post =
    aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (κ + n) (Fin.append h_pre b_post)
  by_cases hn : 0 < w ∧ w ≤ n
  · have hκn : 0 < w ∧ w ≤ κ + n := ⟨hn.1, hn.2.trans (Nat.le_add_left n κ)⟩
    rw [aqutePolicyStep, dite_eq_left_of_eq_true (eq_true hn),
      aqutePolicyStep, dite_eq_left_of_eq_true (eq_true hκn)]
    dsimp only
    refine congrArg (aquteOptThresh P_X θ₀ τ_min τ_max) (congrArg₂ (aquteMLE P_X Θ₁ w) ?_ ?_)
    · ext i
      have ih := aqutePolicy_step_shiftInit P_X Θ₁ θ₀ w hle init h_pre (n - w + i.1)
        (fun j ↦ b_post ⟨j.1, lt_trans j.2 (by omega)⟩)
      change aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max
          (shiftInit P_X Θ₁ θ₀ w hle init h_pre) (n - w + i.1)
          (fun j ↦ b_post ⟨j.1, lt_trans j.2 (by omega)⟩) =
        aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (κ + n - w + i.1)
          (fun j ↦ Fin.append h_pre b_post ⟨j.1, lt_trans j.2 (by omega)⟩)
      refine ih.trans (aqutePolicyStep_cast P_X Θ₁ θ₀ w init (by omega) _ _ fun j ↦ ?_)
      by_cases hj : j.1 < κ
      · have h1 : j = Fin.castAdd (n - w + i.1) ⟨j.1, hj⟩ := Fin.ext rfl
        have h2 : (⟨j.1, lt_trans j.2 (by omega)⟩ : Fin (κ + n)) =
            Fin.castAdd n ⟨j.1, hj⟩ := Fin.ext rfl
        conv_lhs => rw [h1, Fin.append_left]
        conv_rhs => rw [h2, Fin.append_left]
      · have h1 : j = Fin.natAdd κ ⟨j.1 - κ, by omega⟩ := by
          ext; simp only [Fin.val_natAdd]; omega
        have h2 : (⟨j.1, lt_trans j.2 (by omega)⟩ : Fin (κ + n)) =
            Fin.natAdd κ ⟨j.1 - κ, by omega⟩ := by
          ext; simp only [Fin.val_natAdd]; omega
        conv_lhs => rw [h1, Fin.append_right]
        conv_rhs => rw [h2, Fin.append_right]
    · ext i
      have heq : (⟨κ + n - w + i.1, by omega⟩ : Fin (κ + n)) =
          Fin.natAdd κ ⟨n - w + i.1, by omega⟩ := by
        ext; simp only [Fin.val_natAdd]; omega
      rw [heq, Fin.append_right]
  · conv_lhs => rw [aqutePolicyStep, dite_eq_right_of_eq_false (eq_false hn)]
    rfl
termination_by n

private lemma bitPrefix_shiftPath (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {κ : ℕ} {h_pre : Fin κ → ℤ} {ω : ℕ → ℝ}
    (hω : bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω κ = h_pre) :
    ∀ n : ℕ,
      bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω (κ + n) =
        Fin.append h_pre
          (bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle (shiftInit P_X Θ₁ θ₀ w hle init h_pre))
            (shiftPath κ ω) n)
  | 0 => by
    change bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω κ = _
    rw [hω, bitPrefix_zero]
    refine funext fun i : Fin κ ↦ ?_
    exact (Fin.append_left h_pre Fin.elim0 i).symm
  | n + 1 => by
    let π := aqutePolicy P_X Θ₁ θ₀ w hle init
    let π' := aqutePolicy P_X Θ₁ θ₀ w hle (shiftInit P_X Θ₁ θ₀ w hle init h_pre)
    have ih := bitPrefix_shiftPath P_X Θ₁ θ₀ w hle init hω n
    have hτ : threshSeq π (κ + n) ω = threshSeq π' n (shiftPath κ ω) := by
      rw [threshSeq_def, threshSeq_def, ih]
      exact (aqutePolicy_step_shiftInit P_X Θ₁ θ₀ w hle init h_pre n _).symm
    have hb : bitSeq π (κ + n) ω = bitSeq π' n (shiftPath κ ω) := by
      rw [bitSeq_def, bitSeq_def, hτ, shiftPath]
    change bitPrefix π ω ((κ + n) + 1) = Fin.append h_pre (bitPrefix π' (shiftPath κ ω) (n + 1))
    rw [bitPrefix_succ, ih, hb, fin_append_snoc, ← bitPrefix_succ]

private lemma aquteStat_shiftPath_le (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {κ : ℕ} {h_pre : Fin κ → ℤ} {ω : ℕ → ℝ}
    (hω : bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω κ = h_pre) :
    ∀ m : ℕ, w < m →
      aquteStat P_X Θ₁ θ₀ w hle (shiftInit P_X Θ₁ θ₀ w hle init h_pre) m (shiftPath κ ω) ≤
        aquteStat P_X Θ₁ θ₀ w hle init (κ + m) ω := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let init' := shiftInit P_X Θ₁ θ₀ w hle init h_pre
  let π' := aqutePolicy P_X Θ₁ θ₀ w hle init'
  have hbp := bitPrefix_shiftPath P_X Θ₁ θ₀ w hle init hω
  have hτ : ∀ k, threshSeq π' k (shiftPath κ ω) = threshSeq π (κ + k) ω := fun k ↦ by
    rw [threshSeq_def, threshSeq_def, hbp k]
    exact aqutePolicy_step_shiftInit P_X Θ₁ θ₀ w hle init h_pre k _
  have hb : ∀ k, bitSeq π' k (shiftPath κ ω) = bitSeq π (κ + k) ω := fun k ↦ by
    rw [bitSeq_def, bitSeq_def, hτ k, shiftPath]
  have hest : ∀ k, w ≤ k → aquteEst P_X Θ₁ θ₀ w hle init' k (shiftPath κ ω) =
      aquteEst P_X Θ₁ θ₀ w hle init (κ + k) ω := by
    intro k hk
    rw [aquteEst_eq, aquteEst_eq]
    refine congrArg₂ (aquteMLE P_X Θ₁ w) ?_ ?_
    · ext i; rw [hτ (k - w + i.1)]; congr 1; omega
    · ext i; rw [hb (k - w + i.1)]; congr 1; omega
  have hllr : ∀ k, w ≤ k → aquteLLR P_X Θ₁ θ₀ w hle init' k (shiftPath κ ω) =
      aquteLLR P_X Θ₁ θ₀ w hle init (κ + k) ω := by
    intro k hk
    rw [aquteLLR_eq, aquteLLR_eq, hb k, hτ k, hest k hk]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (w + 1) + k := ⟨m - (w + 1), by omega⟩
  induction k with
  | zero =>
    rw [Nat.add_zero, aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init' le_rfl (shiftPath κ ω),
      aquteStat_of_le P_X Θ₁ θ₀ w hle init' le_rfl (shiftPath κ ω), max_self, zero_add,
      ← Nat.add_assoc, aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init (Nat.le_add_left w κ) ω,
      hllr w le_rfl]
    exact le_add_of_nonneg_left (le_max_right _ _)
  | succ j ih =>
    have ih' := ih (by omega)
    have hge1 : w ≤ (w + 1) + j := by omega
    have hge2 : w ≤ κ + ((w + 1) + j) := by omega
    rw [← Nat.add_assoc, aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init' hge1 (shiftPath κ ω),
      ← Nat.add_assoc, aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init hge2 ω, hllr _ hge1]
    exact add_le_add (max_le_max_right 0 ih') le_rfl

private lemma aquteStop_sub_le_shiftPath (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (ν : ℝ) {κ : ℕ} {h_pre : Fin κ → ℤ} {ω : ℕ → ℝ}
    (hω : bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω κ = h_pre) :
    (let t : ℕ∞ := aquteStop P_X Θ₁ θ₀ w hle init ν ω; t - (κ : ℕ∞)) ≤
      aquteStop P_X Θ₁ θ₀ w hle (shiftInit P_X Θ₁ θ₀ w hle init h_pre) ν (shiftPath κ ω) := by
  let init' := shiftInit P_X Θ₁ θ₀ w hle init h_pre
  let T := aquteStop P_X Θ₁ θ₀ w hle init ν
  let T' := aquteStop P_X Θ₁ θ₀ w hle init' ν
  rcases eq_or_ne (T' (shiftPath κ ω)) ⊤ with htop | hne
  · change (let u : ℕ∞ := T ω; u - (κ : ℕ∞)) ≤ T' (shiftPath κ ω)
    rw [htop]
    exact le_top
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, T' (shiftPath κ ω) = (m : WithTop ℕ) :=
      WithTop.ne_top_iff_exists.mp hne |>.imp fun m hm ↦ hm.symm
    let S' : Set ℕ := {k : ℕ | w < k ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init' k (shiftPath κ ω)}
    have hS'_ne : S'.Nonempty := by
      by_contra hemp
      have htop : T' (shiftPath κ ω) = ⊤ := by
        dsimp only [T']
        rw [aquteStop_eq]
        exact sInf_natCast_image_of_not_nonempty hemp
      exact WithTop.coe_ne_top (hm.symm.trans htop)
    have hm_eq : sInf S' = m := by
      have hm_coe : ((sInf S' : ℕ) : WithTop ℕ) = (m : WithTop ℕ) := by
        rw [← hm]
        dsimp only [T']
        rw [aquteStop_eq]
        exact (sInf_natCast_image_of_nonempty hS'_ne).symm
      exact WithTop.coe_injective hm_coe
    obtain ⟨hmw, hmstat⟩ := hm_eq ▸ Nat.sInf_mem hS'_ne
    have hstat_le := aquteStat_shiftPath_le P_X Θ₁ θ₀ w hle init hω m hmw
    have hmem : κ + m ∈ {t : ℕ | w < t ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init t ω} :=
      ⟨lt_of_lt_of_le hmw (Nat.le_add_left m κ), hmstat.trans hstat_le⟩
    have hT_le : T ω ≤ ((κ + m : ℕ) : WithTop ℕ) :=
      sInf_le (Set.mem_image_of_mem Nat.cast hmem)
    have hT_ne : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hT_le
    lift T ω to ℕ using hT_ne with t ht
    have ht_le : t ≤ κ + m := WithTop.coe_le_coe.mp hT_le
    have hsub_le : (t : ℕ∞) - (κ : ℕ∞) ≤ (m : ℕ∞) := by
      change ((t - κ : ℕ) : ℕ∞) ≤ (m : ℕ∞)
      exact Nat.cast_le.mpr (by omega)
    change (let u : ℕ∞ := T ω; u - (κ : ℕ∞)) ≤ T' (shiftPath κ ω)
    rw [← ht, hm]
    exact hsub_le

private noncomputable def rawBitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) :
    (k : ℕ) → (Fin k → ℝ) → Fin k → ℤ
  | 0, _ => Fin.elim0
  | k + 1, x =>
    let prev := rawBitPrefix π k (fun i ↦ x i.castSucc)
    Fin.snoc prev (quantize1Bit (x (Fin.last k)) (π.step k prev))

private lemma bitPrefix_eq_rawBitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (ω : ℕ → ℝ) : ∀ k : ℕ, bitPrefix π ω k = rawBitPrefix π k (fun i : Fin k ↦ ω i.1)
  | 0 => bitPrefix_zero π ω
  | k + 1 => by
    rw [bitPrefix_succ, rawBitPrefix, bitSeq_def, threshSeq_def]
    have ih := bitPrefix_eq_rawBitPrefix π ω k
    have hcast : (fun i : Fin k ↦ ω (i.castSucc : Fin (k + 1)).1) = fun i : Fin k ↦ ω i.1 := rfl
    rw [hcast, ← ih, Fin.val_last]

private lemma measurable_rawBitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) :
    ∀ k : ℕ, Measurable (rawBitPrefix π k)
  | 0 => measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
  | k + 1 => by
    have hm_prev : Measurable (fun x : Fin (k + 1) → ℝ ↦
        rawBitPrefix π k (fun i ↦ x i.castSucc)) :=
      (measurable_rawBitPrefix π k).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    have hm_last : Measurable (fun x : Fin (k + 1) → ℝ ↦
        quantize1Bit (x (Fin.last k)) (π.step k (rawBitPrefix π k (fun i ↦ x i.castSucc)))) :=
      measurable_quantize1Bit_prod.comp
        ((measurable_pi_apply (Fin.last k)).prodMk
          ((measurable_quantizationPolicy_step π k).comp hm_prev))
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have heq : (fun x : Fin (k + 1) → ℝ ↦ rawBitPrefix π (k + 1) x (Fin.last k)) =
          fun x ↦ quantize1Bit (x (Fin.last k))
            (π.step k (rawBitPrefix π k (fun i ↦ x i.castSucc))) := by
        ext x; simp [rawBitPrefix]
      rw [heq]; exact hm_last
    · have heq : (fun x : Fin (k + 1) → ℝ ↦ rawBitPrefix π (k + 1) x j.castSucc) =
          fun x ↦ rawBitPrefix π k (fun i ↦ x i.castSucc) j := by
        ext x; simp [rawBitPrefix]
      rw [heq]; exact (measurable_pi_apply j).comp hm_prev

private lemma setLIntegral_bitCyl_shiftPath (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (κ : ℕ) (v : Fin κ → Bool) (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)] :
    ∫⁻ ω in bitCyl (aqutePolicy P_X Θ₁ θ₀ w hle init) κ v, f (shiftPath κ ω)
        ∂(changeMeasure P_X θ₀ θ₁ κ) =
      changeMeasure P_X θ₀ θ₁ κ (bitCyl (aqutePolicy P_X Θ₁ θ₀ w hle init) κ v) *
        ∫⁻ ω', f ω' ∂(changeMeasure P_X θ₀ θ₁ 0) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let P_κ := changeMeasure P_X θ₀ θ₁ κ
  let P₀_post := changeMeasure P_X θ₀ θ₁ 0
  let rawPre : (ℕ → ℝ) → (Fin κ → ℝ) := fun ω i ↦ ω i.1
  let h_pre : Fin κ → ℤ := fun i ↦ boolToBit (v i)
  let S : Set (Fin κ → ℝ) := {x | rawBitPrefix π κ x = h_pre}
  have hm_raw : Measurable rawPre := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hm_S : MeasurableSet S := (measurable_rawBitPrefix π κ) (measurableSet_singleton h_pre)
  have hcyl_eq : bitCyl π κ v = rawPre ⁻¹' S := by
    ext ω
    simp only [bitCyl, Set.mem_ofPred_eq, Set.mem_preimage, S, rawPre,
      bitPrefix_eq_rawBitPrefix π ω κ, h_pre]
  let Q : ℕ → Measure ℝ := fun n ↦ if n < κ then P_X θ₀ else P_X θ₁
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by
    dsimp [Q]; split_ifs <;> infer_instance
  have hdisj : Disjoint (Set.range (Fin.val : Fin κ → ℕ)) (Set.range (fun n : ℕ ↦ κ + n)) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨i, rfl⟩ ⟨n, hn⟩
    dsimp only at hn
    have hi := i.isLt
    omega
  have hpair : P_κ.map (fun ω ↦ (rawPre ω, shiftPath κ ω)) = (P_κ.map rawPre).prod P₀_post := by
    dsimp only [P_κ, P₀_post]
    rw [changeMeasure_def, changeMeasure_zero]
    have h := TauCeti.Probability.infinitePi_map_pair_comp Q (add_right_injective κ) hdisj
    have hpost :
        (Measure.infinitePi fun n ↦ Q (κ + n)) = Measure.infinitePi fun _ : ℕ ↦ P_X θ₁ := by
      congr 1; ext n; simp [Q]
    rw [hpost] at h
    exact h
  have hmeas_pair : Measurable (fun ω ↦ (rawPre ω, shiftPath κ ω)) :=
    hm_raw.prodMk (measurable_shiftPath κ)
  have hprob_raw : IsProbabilityMeasure (P_κ.map rawPre) :=
    (Measure.isProbabilityMeasure_map_iff hm_raw.aemeasurable).mpr inferInstance
  have hind_prod : (fun ω ↦ (bitCyl π κ v).indicator (fun ω ↦ f (shiftPath κ ω)) ω) =
      fun ω ↦ (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rawPre ω)) * f (shiftPath κ ω) := by
    ext ω
    rw [hcyl_eq]
    by_cases hω : rawPre ω ∈ S <;> simp [hω]
  have hm_prod_fn : Measurable (fun p : (Fin κ → ℝ) × (ℕ → ℝ) ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * f p.2) :=
    ((measurable_const.indicator hm_S).comp measurable_fst).mul (hf.comp measurable_snd)
  calc ∫⁻ ω in bitCyl π κ v, f (shiftPath κ ω) ∂P_κ
      = ∫⁻ ω, (bitCyl π κ v).indicator (fun ω ↦ f (shiftPath κ ω)) ω ∂P_κ :=
        (lintegral_indicator (measurableSet_amb_bitCyl π κ v) _).symm
    _ = ∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rawPre ω) * f (shiftPath κ ω) ∂P_κ := by
        rw [hind_prod]
    _ = ∫⁻ p, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * f p.2
          ∂(P_κ.map (fun ω ↦ (rawPre ω, shiftPath κ ω))) :=
        (lintegral_map hm_prod_fn hmeas_pair).symm
    _ = ∫⁻ p, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * f p.2 ∂((P_κ.map rawPre).prod P₀_post) := by
        rw [hpair]
    _ = ∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * f y ∂P₀_post ∂(P_κ.map rawPre) :=
        lintegral_prod _ hm_prod_fn.aemeasurable
    _ = ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * ∫⁻ y, f y ∂P₀_post ∂(P_κ.map rawPre) := by
        congr 1; ext x; exact lintegral_const_mul _ hf
    _ = (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(P_κ.map rawPre)) * ∫⁻ y, f y ∂P₀_post :=
        lintegral_mul_const _ (measurable_const.indicator hm_S)
    _ = P_κ (bitCyl π κ v) * ∫⁻ ω', f ω' ∂P₀_post := by
        rw [lintegral_indicator hm_S, setLIntegral_one, Measure.map_apply hm_raw hm_S, ← hcyl_eq]

/-- Repaired Lemma `lem:worst-case` (`condDelay` form): for every change-point `κ`, the worst-case
conditional delay under policy `aqutePolicy ... init` is bounded by the supremum of the zero-change
expected stopping time over all initial policies `init' : QuantizationPolicy τ_min τ_max`. -/
theorem aqute_condDelay_le_sup_init (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (ν : ℝ) (κ : ℕ) [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)] :
    condDelay P_X θ₀ θ₁ (aqutePolicy P_X Θ₁ θ₀ w hle init)
        (aquteStop P_X Θ₁ θ₀ w hle init ν) κ ≤
      ⨆ (init' : QuantizationPolicy τ_min τ_max),
        ∫⁻ ω, ENat.toENNReal (aquteStop P_X Θ₁ θ₀ w hle init' ν ω)
          ∂(changeMeasure P_X θ₀ θ₁ 0) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let T := aquteStop P_X Θ₁ θ₀ w hle init ν
  let P_κ := changeMeasure P_X θ₀ θ₁ κ
  let P₀_post := changeMeasure P_X θ₀ θ₁ 0
  let M : ℝ≥0∞ := ⨆ (init' : QuantizationPolicy τ_min τ_max),
    ∫⁻ ω, ENat.toENNReal (aquteStop P_X Θ₁ θ₀ w hle init' ν ω) ∂P₀_post
  rw [condDelay_def]
  refine iSup₂_le fun A hA ↦ iSup_le fun hAne ↦ ?_
  refine ENNReal.div_le_of_le_mul' ?_
  obtain ⟨S, rfl⟩ := exists_finset_bitCyl_eq π hA
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin κ → Bool)) (bitCyl π κ) :=
    (pairwiseDisjoint_bitCyl π κ).subset (Set.subset_univ _)
  have hmeas : ∀ v ∈ S, MeasurableSet (bitCyl π κ v) := fun v _ ↦ measurableSet_amb_bitCyl π κ v
  rw [lintegral_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let h_pre : Fin κ → ℤ := fun i ↦ boolToBit (v i)
  let init' := shiftInit P_X Θ₁ θ₀ w hle init h_pre
  let T' := aquteStop P_X Θ₁ θ₀ w hle init' ν
  have hm_T' : Measurable (fun ω' ↦ ENat.toENNReal (T' ω')) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (isStoppingTime_aquteStop P_X Θ₁ θ₀ w hle init' ν).measurable'
  have hmono : ∫⁻ ω in bitCyl π κ v, ENat.toENNReal (let t : ℕ∞ := T ω; t - (κ : ℕ∞)) ∂P_κ ≤
      ∫⁻ ω in bitCyl π κ v, ENat.toENNReal (T' (shiftPath κ ω)) ∂P_κ := by
    refine setLIntegral_mono' (measurableSet_amb_bitCyl π κ v) fun ω hω ↦ ?_
    exact ENat.toENNReal_mono (aquteStop_sub_le_shiftPath P_X Θ₁ θ₀ w hle init ν hω)
  have hmul := setLIntegral_bitCyl_shiftPath P_X Θ₁ θ₀ θ₁ w hle init κ v
    (fun ω' ↦ ENat.toENNReal (T' ω')) hm_T'
  have hle_sup : ∫⁻ ω', ENat.toENNReal (T' ω') ∂P₀_post ≤ M :=
    le_iSup (fun i' : QuantizationPolicy τ_min τ_max ↦
      ∫⁻ ω, ENat.toENNReal (aquteStop P_X Θ₁ θ₀ w hle i' ν ω) ∂P₀_post) init'
  refine (hmono.trans hmul.le).trans ?_
  gcongr

/-- Repaired Lemma `lem:worst-case` (`wadd` form): Lorden's WADD of `aquteStop` under
`aqutePolicy ... init` is bounded above by the supremum over all initial policies `init'`. -/
theorem aqute_wadd_le_sup_init (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (ν : ℝ) [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)] :
    wadd P_X θ₀ θ₁ (aqutePolicy P_X Θ₁ θ₀ w hle init)
        (aquteStop P_X Θ₁ θ₀ w hle init ν) ≤
      ⨆ (init' : QuantizationPolicy τ_min τ_max),
        ∫⁻ ω, ENat.toENNReal (aquteStop P_X Θ₁ θ₀ w hle init' ν ω)
          ∂(changeMeasure P_X θ₀ θ₁ 0) := by
  rw [wadd_def]
  exact iSup_le fun κ ↦ aqute_condDelay_le_sup_init P_X Θ₁ θ₀ θ₁ w hle init ν κ

end Papers.arxiv_2608_18391

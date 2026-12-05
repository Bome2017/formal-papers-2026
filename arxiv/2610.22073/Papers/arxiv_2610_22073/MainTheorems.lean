module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2610_22073.ZStrongApproximation
public import Papers.arxiv_2610_22073.AlmostSureWIP

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Strong and Almost Sure Weak Invariance Principles (Section 3 & Section 1)

Formalizes Theorem 2.3 and the two main theorems of Section 1 of `arXiv:2610.22073` (calling
`prop_ASIP_for_Z` from `ZStrongApproximation` and `lacey_philipp_aswip_of_asip` from
`AlmostSureWIP`), together with unconditional intended-domain witness theorems on the bilateral
Bernoulli shift:

- `thm_ASIP_for_f` (**Theorem 2.3**, `\label{thm: ASIP for f}`, lines 223–225, 626–656).
- `thm_SIP_in_deterministic` (**Theorem 1.1**, `\label{thm: SIP in deterministic}`, lines 172–174).
- `thm_ASIP_in_deterministic` (**Theorem 1.2**, `\label{thm: ASIP in deterministic}`,
  lines 180–182, 227–229).
- `thm_SIP_bilateralBernoulliShift`, `thm_ASIP_bilateralBernoulliShift`: unconditional
  zero-hypothesis witness theorems on `BilateralBernoulliShiftSpace` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.22073».thm_ASIP_for_f`
- `Papers.«arxiv-2610.22073».thm_SIP_in_deterministic`
- `Papers.«arxiv-2610.22073».thm_ASIP_in_deterministic`
- `Papers.«arxiv-2610.22073».thm_SIP_bilateralBernoulliShift`
- `Papers.«arxiv-2610.22073».thm_ASIP_bilateralBernoulliShift`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 1, Theorem 1.1 (`\label{thm: SIP in deterministic}`, lines 172–174):
  `thm_SIP_in_deterministic`.
- Section 1, Theorem 1.2 (`\label{thm: ASIP in deterministic}`, lines 180–182, 227–229):
  `thm_ASIP_in_deterministic`.
- Section 2, Theorem 2.3 (`\label{thm: ASIP for f}`, lines 223–225) and Proof of Theorem 2.3
  (lines 626–656): `thm_ASIP_for_f`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

open scoped Papers.arxiv_2610_22073

universe u

/-! ### 4. Theorem 2.3, Theorem 1.1, Theorem 1.2, and Unconditional Witnesses -/

section MainTheorems

variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- **Theorem 2.3** (`\label{thm: ASIP for f}`, lines 223–225 & 626–656):
for every `p > 2`, the normalized constructed process `(f ∘ T^k)_{k ∈ ℕ}` (`f = specialFun fam T`)
satisfies the almost sure strong invariance principle with rate `o(√n · (log₂ log₂ n)⁻¹/ᵖ)`. -/
theorem thm_ASIP_for_f {T : X → X} [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {p : ℝ} (hp : 2 < p) :
    SatisfiesASIP μ (fun k x ↦ specialFun fam T (T^[k] x))
      (fun n : ℕ ↦ Real.sqrt n * (log2 (log2 n)) ^ (-1 / p)) := by
  let p' : ℝ := (2 + p) / 2
  have hp'2 : 2 < p' := by dsimp [p']; linarith
  have hp'p : p' < p := by dsimp [p']; linarith
  let b : ℕ → ℝ := fun n ↦ if 16 ≤ n then (log2 (log2 n)) ^ (-1 / p') else 1
  have hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n := by
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    simp only [b, hn16, ite_true]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hlog_lim : Tendsto (fun n : ℕ ↦ log2 n) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    refine (eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ max B 1) + 1)).mono fun n hj ↦ ?_
    have hpow_le : (2 : ℝ) ^ max B 1 ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ max B 1 ≤ (Nat.ceil ((2 : ℝ) ^ max B 1) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ max B 1) ≤ n)
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [log2_rpow] at h1
    exact (le_max_left B 1).trans h1
  have hloglog_lim : Tendsto (fun n : ℕ ↦ log2 (log2 n)) atTop atTop := by
    rw [tendsto_atTop] at hlog_lim ⊢
    intro B
    have hN' := hlog_lim ((2 : ℝ) ^ max B 1)
    rw [eventually_atTop] at hN'
    rcases hN' with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨max N 16, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) (hN n hnN)
    rw [log2_rpow] at h1
    exact (le_max_left B 1).trans h1
  let δ : ℝ := (p' - 2) / (2 * p')
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hb_sqrt_ll : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop := by
    have hdom : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ_pos).comp hloglog_lim
    refine tendsto_atTop_mono' atTop ?_ hdom
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    simp only [b, hn16, ite_true]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    have hexp : -1 / p' + (1 : ℝ) / 2 = δ := by dsimp [δ]; field_simp [hp'2.ne']; ring
    rw [hexp]
  have hb_scale_lg3 :
      Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n) / lg3 n)) atTop atTop := by
    have hdom : Tendsto (fun n : ℕ ↦ (log2 (log2 n)) ^ (δ / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hloglog_lim
    have hev_pow : ∀ᶠ n : ℕ in atTop,
        ((δ / 2)⁻¹ / Real.log 2) ≤ (log2 (log2 n)) ^ (δ / 2) :=
      hdom.eventually (eventually_ge_atTop _)
    refine tendsto_atTop_mono' atTop ?_ hdom
    filter_upwards [eventually_ge_atTop 256, hev_pow] with n hn256 hpow_bd
    have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
    have hlog256 : log2 256 = 8 := by
      have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    have hlogn : 8 ≤ log2 n := by rw [← hlog256]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 3 ≤ log2 (log2 n) := by
      have : log2 8 = 3 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, log2_pow]; norm_num
      rw [← this]; exact log2_le_log2 (by norm_num) hlogn
    have hlg3_pos : 0 < lg3 n := by
      have h1 : 1 ≤ lg3 n := by
        rw [← lg3_sixteen]
        exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
      linarith
    have hlg3_le : lg3 n ≤ (log2 (log2 n)) ^ δ := by
      have hy_pos : 0 < log2 (log2 n) := by linarith
      have hlog_pow : Real.log ((log2 (log2 n)) ^ (δ / 2)) =
          (δ / 2) * Real.log (log2 (log2 n)) := Real.log_rpow hy_pos _
      have hlog_le1 : Real.log ((log2 (log2 n)) ^ (δ / 2)) ≤ (log2 (log2 n)) ^ (δ / 2) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (δ / 2))]
      have hlog_le2 : Real.log (log2 (log2 n)) ≤ (δ / 2)⁻¹ * (log2 (log2 n)) ^ (δ / 2) := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hmul_le : ((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2) ≤
          (log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hpow_bd (Real.rpow_nonneg hy_pos.le _)
      have hcomb : (log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2) =
          (log2 (log2 n)) ^ δ := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      rw [lg3_def, log2_def (log2 (log2 n)), div_le_iff₀ log_two_pos, mul_comm]
      have hdiv : Real.log (log2 (log2 n)) ≤
          Real.log 2 * (((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2)) := by
        have hcancel : Real.log 2 * ((δ / 2)⁻¹ / Real.log 2) = (δ / 2)⁻¹ :=
          mul_div_cancel₀ _ log_two_pos.ne'
        calc Real.log (log2 (log2 n)) ≤ (δ / 2)⁻¹ * (log2 (log2 n)) ^ (δ / 2) := hlog_le2
          _ = (Real.log 2 * ((δ / 2)⁻¹ / Real.log 2)) * (log2 (log2 n)) ^ (δ / 2) := by
              rw [hcancel]
          _ = Real.log 2 * (((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2)) := by ring
      calc Real.log (log2 (log2 n))
          ≤ Real.log 2 * (((δ / 2)⁻¹ / Real.log 2) * (log2 (log2 n)) ^ (δ / 2)) := hdiv
        _ ≤ Real.log 2 * ((log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hmul_le log_two_pos.le
        _ = Real.log 2 * (log2 (log2 n)) ^ δ := by rw [hcomb]
    have h16 : 16 ≤ n := by omega
    simp only [b, h16, ite_true]
    have hsqrt_eq : Real.sqrt (log2 (log2 n) / lg3 n) =
        (log2 (log2 n)) ^ ((1 : ℝ) / 2) / Real.sqrt (lg3 n) := by
      rw [Real.sqrt_div (by linarith), Real.sqrt_eq_rpow]
    have hsqrt_lg3_le : Real.sqrt (lg3 n) ≤ (log2 (log2 n)) ^ (δ / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc (lg3 n) ^ ((1 : ℝ) / 2)
          ≤ ((log2 (log2 n)) ^ δ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hlg3_pos.le hlg3_le (by norm_num)
        _ = (log2 (log2 n)) ^ (δ / 2) := by
            rw [← Real.rpow_mul (by linarith)]; ring_nf
    rw [hsqrt_eq, ← mul_div_assoc, ← Real.rpow_add (by linarith)]
    have hexp1 : -1 / p' + (1 : ℝ) / 2 = δ := by dsimp [δ]; field_simp [hp'2.ne']; ring
    rw [hexp1, le_div_iff₀ (Real.sqrt_pos.mpr hlg3_pos)]
    calc (log2 (log2 n)) ^ (δ / 2) * Real.sqrt (lg3 n)
        ≤ (log2 (log2 n)) ^ (δ / 2) * (log2 (log2 n)) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left hsqrt_lg3_le (Real.rpow_nonneg (by linarith) _)
      _ = (log2 (log2 n)) ^ (δ / 2 + δ / 2) := by rw [← Real.rpow_add (by linarith)]
      _ = (log2 (log2 n)) ^ δ := by ring_nf
  have hmain := (thm_main fam hT).2.2.2 hb_pos hb_scale_lg3
  obtain ⟨π_ZY, C_ZY, N_ZY, hC_ZY_pos, ⟨hπ_ZY_1, hπ_ZY_2⟩, hZY_tail⟩ :=
    prop_ASIP_for_Z fam hT hb_pos hb_sqrt_ll
  have hmeas_Fraw : Measurable (specialFunRaw fam T) := by
    rw [funext (specialFunRaw_def fam T)]
    refine Measurable.tsum fun k ↦ ?_
    split_ifs
    · exact measurable_specialTerm fam hT.measurable k
    · exact measurable_const
  let φ_FZ : X → (ℕ → ℝ) × (ℕ → ℝ) :=
    fun x ↦ (fun k ↦ specialFunRaw fam T (T^[k] x), fun j ↦ indepZ fam T j x)
  have hφ_FZ_meas : Measurable φ_FZ :=
    (measurable_pi_iff.mpr fun k ↦ hmeas_Fraw.comp (hT.measurable.iterate k)).prodMk
      (measurable_pi_iff.mpr (measurable_indepZ fam hT.measurable))
  let F_law : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := μ.map φ_FZ
  have hF_law_prob : IsProbabilityMeasure F_law :=
    ⟨by rw [Measure.map_apply hφ_FZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmarg : F_law.map Prod.snd = π_ZY.toMeasure.map Prod.fst := by
    change F_law.map Prod.snd = π_ZY.toMeasure.fst
    rw [hπ_ZY_1]
    dsimp [F_law, φ_FZ]
    rw [Measure.map_map measurable_snd hφ_FZ_meas]
    rfl
  obtain ⟨Q, hQ_prob, hQ_12, hQ_23⟩ := berkes_philipp_gluing F_law π_ZY.toMeasure hmarg
  let W' : ℕ → ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun k q ↦ (1 / sigma) * q.1 k
  let Y : ℕ → ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun k q ↦ (1 / sigma) * q.2.2 k
  have hY'_meas : ∀ k, Measurable (Y k) := fun k ↦
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).const_mul _
  have hmap3 : Q.map (fun q k ↦ q.2.2 k) =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (Real.toNNReal sigmaSq)) := by
    have h3 : (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ q.2.2 k) =
        Prod.snd ∘ (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.2.1, q.2.2)) := rfl
    have h23 : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.2.1, q.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    rw [h3, ← Measure.map_map (g := Prod.snd)
      (f := fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.2.1, q.2.2))
      measurable_snd h23, hQ_23]
    exact hπ_ZY_2
  refine ⟨(ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ), inferInstance, Q, hQ_prob, W', Y,
    fun k ↦ ((measurable_pi_apply k).comp measurable_fst).const_mul _, hY'_meas,
    ?_, ?_, ?_, ?_⟩
  · have hmap1 : Q.map (fun q k ↦ q.1 k) = μ.map (fun x k ↦ specialFunRaw fam T (T^[k] x)) := by
      have h1 : (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ q.1 k) =
          Prod.fst ∘ (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.1, q.2.1)) := rfl
      rw [h1, ← Measure.map_map (g := Prod.fst)
        (f := fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.1, q.2.1))
        measurable_fst (measurable_fst.prodMk (measurable_fst.comp measurable_snd)), hQ_12]
      dsimp [F_law, φ_FZ]
      rw [Measure.map_map measurable_fst hφ_FZ_meas]
      rfl
    let scaleSeq : (ℕ → ℝ) → (ℕ → ℝ) := fun s k ↦ (1 / sigma) * s k
    have hscale_meas : Measurable scaleSeq :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).const_mul _
    have hW'_eq : (fun q k ↦ W' k q) = scaleSeq ∘ (fun q k ↦ q.1 k) := rfl
    have hf_eq : (fun x k ↦ specialFun fam T (T^[k] x)) =
        scaleSeq ∘ (fun x k ↦ specialFunRaw fam T (T^[k] x)) := by
      ext x k; simp [scaleSeq, specialFun_def]
    rw [hW'_eq, hf_eq,
      ← Measure.map_map (g := scaleSeq)
        (f := fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ q.1 k)
        hscale_meas (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp measurable_fst),
      hmap1,
      Measure.map_map (g := scaleSeq)
        (f := fun x : X ↦ fun k ↦ specialFunRaw fam T (T^[k] x))
        hscale_meas (measurable_pi_iff.mpr fun k ↦ hmeas_Fraw.comp (hT.measurable.iterate k))]
  · let μ_G := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
    have hY_indep_G : iIndepFun (fun k (y : ℕ → ℝ) ↦ (1 / sigma) * y k) μ_G :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp
        (fun _ r ↦ (1 / sigma) * r) fun _ ↦ measurable_const_mul _
    have hproj3_meas :
        Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ q.2.2 k) :=
      measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY_indep_G ⊢
    intro S sets hsets
    have hpre_eq : (⋂ i ∈ S, Y i ⁻¹' sets i) =
        (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ q.2.2 k) ⁻¹'
          (⋂ i ∈ S, (fun y : ℕ → ℝ ↦ (1 / sigma) * y i) ⁻¹' sets i) := by
      ext q; simp [Y]
    have hmeas_inter :
        MeasurableSet (⋂ i ∈ S, (fun y : ℕ → ℝ ↦ (1 / sigma) * y i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦
        ((measurable_pi_apply i).const_mul _) (hsets i hi)
    rw [hpre_eq, ← Measure.map_apply hproj3_meas hmeas_inter, hmap3, hY_indep_G S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpre_i : Y i ⁻¹' sets i =
        (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ q.2.2 k) ⁻¹'
          ((fun y : ℕ → ℝ ↦ (1 / sigma) * y i) ⁻¹' sets i) := rfl
    rw [hpre_i, ← Measure.map_apply hproj3_meas
      (((measurable_pi_apply i).const_mul _) (hsets i hi)), hmap3]
  · intro k
    have hYk_eq : Y k = (fun r : ℝ ↦ (1 / sigma) * r) ∘
        ((fun y : ℕ → ℝ ↦ y k) ∘
          (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun j ↦ q.2.2 j)) := rfl
    have hproj3_meas :
        Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ fun j ↦ q.2.2 j) :=
      measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    rw [hYk_eq, ← Measure.map_map (measurable_const_mul _)
      ((measurable_pi_apply k).comp hproj3_meas),
      ← Measure.map_map (measurable_pi_apply k) hproj3_meas, hmap3,
      (measurePreserving_eval_infinitePi _ k).map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_one, ← sigma_sq]
      rw [Real.coe_toNNReal _ (sq_nonneg sigma), NNReal.coe_mk, one_div, inv_pow]
      exact inv_mul_cancel₀ (sq_pos_of_pos sigma_pos).ne'
  · let E : ℕ → Set ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) := fun n ↦
      {q | 2 * (Real.sqrt n * b n) <
        |∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k|}
    have hreal_sum : Summable (fun n : ℕ ↦ (Q (E n)).toReal) := by
      have hdom_sum : Summable (fun n : ℕ ↦ (1 + C_ZY) * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2)))) :=
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (1 + C_ZY)
      have hlt1 := hmain.eventually (eventually_lt_nhds zero_lt_one)
      have hev_le : ∀ᶠ n : ℕ in atTop,
          (Q (E n)).toReal ≤ (1 + C_ZY) * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2))) := by
        filter_upwards [hlt1, eventually_gt_atTop N_ZY, eventually_ge_atTop 1] with n hn_lt hnZY hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        let E₁ : Set ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) :=
          {q | Real.sqrt n * b n <
            |∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.1 k|}
        let E₂ : Set ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) :=
          {q | Real.sqrt n * b n <
            |∑ k ∈ Finset.Icc 1 n, q.2.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k|}
        have hsub : E n ⊆ E₁ ∪ E₂ := by
          intro q hq
          simp only [E, E₁, E₂, mem_ofPred_eq, mem_union] at hq ⊢
          by_contra hnot; push Not at hnot
          have htri : |∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k| ≤
              |∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.1 k| +
              |∑ k ∈ Finset.Icc 1 n, q.2.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k| := by
            have : ∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k =
                (∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.1 k) +
                (∑ k ∈ Finset.Icc 1 n, q.2.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k) := by ring
            rw [this]; exact abs_add_le _ _
          linarith
        have h12_meas : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.1, q.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        have h23_meas : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.2.1, q.2.2)) :=
          (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
        have hQE₁ : Q E₁ ≤ ENNReal.ofReal (1 / ((n : ℝ) ^ ((3 : ℝ) / 2))) := by
          let S₁ : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
            {p | Real.sqrt n * b n <
              |∑ k ∈ Finset.range n, p.1 k - ∑ k ∈ Finset.Icc 1 n, p.2 k|}
          have hS₁_meas : MeasurableSet S₁ :=
            measurableSet_lt measurable_const
              ((Finset.measurable_sum _ fun j _ ↦
                (measurable_pi_apply j).comp measurable_fst).sub
                (Finset.measurable_sum _ fun j _ ↦
                  (measurable_pi_apply j).comp measurable_snd)).norm
          have hpre1 :
              E₁ = (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.1, q.2.1)) ⁻¹' S₁ := rfl
          rw [hpre1, ← Measure.map_apply h12_meas hS₁_meas, hQ_12]
          dsimp [F_law]
          rw [Measure.map_apply hφ_FZ_meas hS₁_meas]
          have hpre_x : φ_FZ ⁻¹' S₁ =
              {x | Real.sqrt n * b n <
                |birkhoffSum (specialFunRaw fam T) T n x -
                  ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} := by
            ext x; simp [φ_FZ, S₁, birkhoffSum_def]
          rw [hpre_x]
          have hreal1 : (μ {x | Real.sqrt n * b n <
              |birkhoffSum (specialFunRaw fam T) T n x -
                ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal ≤
              1 / ((n : ℝ) ^ ((3 : ℝ) / 2)) := by
            have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
            have hle_n2 : (μ {x | Real.sqrt n * b n <
                |birkhoffSum (specialFunRaw fam T) T n x -
                  ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal ≤
                1 / ((n : ℝ) ^ 2) := by
              rw [le_div_iff₀ hn2_pos, mul_comm]
              linarith
            refine hle_n2.trans ?_
            rw [← Real.rpow_natCast (n : ℝ) 2]
            exact one_div_le_one_div_of_le (by positivity)
              (Real.rpow_le_rpow_of_exponent_le hn1_real (by norm_num))
          calc μ _ = ENNReal.ofReal ((μ _).toReal) :=
                (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
            _ ≤ ENNReal.ofReal (1 / ((n : ℝ) ^ ((3 : ℝ) / 2))) := ENNReal.ofReal_le_ofReal hreal1
        have hQE₂ : Q E₂ ≤ ENNReal.ofReal (C_ZY * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2)))) := by
          let S₂ : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
            {p | Real.sqrt n * b n <
              |∑ k ∈ Finset.Icc 1 n, p.1 k - ∑ k ∈ Finset.Icc 1 n, p.2 k|}
          have hS₂_meas : MeasurableSet S₂ :=
            measurableSet_lt measurable_const
              ((Finset.measurable_sum _ fun j _ ↦
                (measurable_pi_apply j).comp measurable_fst).sub
                (Finset.measurable_sum _ fun j _ ↦
                  (measurable_pi_apply j).comp measurable_snd)).norm
          have hpre2 :
              E₂ = (fun q : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ (q.2.1, q.2.2)) ⁻¹' S₂ := rfl
          rw [hpre2, ← Measure.map_apply h23_meas hS₂_meas, hQ_23]
          simpa [div_eq_mul_inv] using hZY_tail n hnZY
        have hQ_le : Q (E n) ≤ ENNReal.ofReal ((1 + C_ZY) * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2)))) := by
          calc Q (E n) ≤ Q (E₁ ∪ E₂) := measure_mono hsub
            _ ≤ Q E₁ + Q E₂ := measure_union_le _ _
            _ ≤ ENNReal.ofReal (1 / ((n : ℝ) ^ ((3 : ℝ) / 2))) +
                  ENNReal.ofReal (C_ZY * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2)))) := add_le_add hQE₁ hQE₂
            _ = ENNReal.ofReal ((1 + C_ZY) * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2)))) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        calc (Q (E n)).toReal
            ≤ (ENNReal.ofReal ((1 + C_ZY) * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2))))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le
          _ = (1 + C_ZY) * (1 / ((n : ℝ) ^ ((3 : ℝ) / 2))) :=
              ENNReal.toReal_ofReal (by positivity)
      rw [eventually_atTop] at hev_le
      rcases hev_le with ⟨N₀, hN₀⟩
      rw [← summable_nat_add_iff N₀]
      exact Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
        (fun n ↦ hN₀ (n + N₀) (by omega)) ((summable_nat_add_iff N₀).mpr hdom_sum)
    have htsum_ne_top : (∑' n : ℕ, Q (E n)) ≠ ∞ := by
      have htsum_eq : (∑' n : ℕ, Q (E n)) = ∑' n : ℕ, ENNReal.ofReal ((Q (E n)).toReal) :=
        tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
      rw [htsum_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hreal_sum]
      exact ENNReal.ofReal_ne_top
    have hae : ∀ᵐ q ∂Q, q ∉ limsup E atTop := by
      rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero htsum_ne_top
    filter_upwards [hae] with q hq
    have hnot_freq : ∃ N : ℕ, ∀ n ≥ N, q ∉ E n := by
      by_contra hall; push Not at hall; apply hq
      rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.mem_iInter]
      intro N; rcases hall N with ⟨n, hn, hqn⟩
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion]; refine ⟨n, ?_⟩
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion]; exact ⟨hn, hqn⟩
    rcases hnot_freq with ⟨N, hN⟩
    have hdom0 : Tendsto (fun n : ℕ ↦ (2 / sigma) * (log2 (log2 n)) ^ (1 / p - 1 / p'))
        atTop (nhds 0) := by
      have hexp_neg : 0 < -(1 / p - 1 / p') := by
        have : 1 / p < 1 / p' := one_div_lt_one_div_of_lt (by positivity) hp'p
        linarith
      have h1 := ((tendsto_rpow_neg_atTop hexp_neg).comp hloglog_lim).const_mul (2 / sigma)
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      dsimp [Function.comp]
      rw [neg_neg]
    have hnonneg_den : ∀ n : ℕ, 0 ≤ (log2 (log2 n)) ^ (-1 / p) := by
      intro n
      refine Real.rpow_nonneg ?_ _
      by_cases hn2 : 2 ≤ n
      · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hlogn : 1 ≤ log2 n := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hn_real
        rw [log2_def]
        exact div_nonneg (Real.log_nonneg hlogn) log_two_pos.le
      · interval_cases n <;> simp [log2_def]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom0
      (Eventually.of_forall fun k ↦
        div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hnonneg_den k))) ?_
    filter_upwards [eventually_ge_atTop (max N 16)] with n hn
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have hnotE : q ∉ E n := hN n hnN
    simp only [E, mem_ofPred_eq, not_lt, b, hn16, ite_true] at hnotE
    have hden_pos : 0 < Real.sqrt n * (log2 (log2 n)) ^ (-1 / p) := by
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
      have : 0 < (log2 (log2 n)) ^ (-1 / p) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    rw [div_le_iff₀ hden_pos]
    have hWY_eq : |∑ k ∈ Finset.range n, W' k q - ∑ k ∈ Finset.Icc 1 n, Y k q| =
        (1 / sigma) * |∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k| := by
      dsimp [W', Y]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, abs_mul,
        abs_of_pos (one_div_pos.mpr sigma_pos)]
    rw [hWY_eq]
    calc (1 / sigma) * |∑ k ∈ Finset.range n, q.1 k - ∑ k ∈ Finset.Icc 1 n, q.2.2 k|
        ≤ (1 / sigma) * (2 * (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p'))) :=
          mul_le_mul_of_nonneg_left hnotE (one_div_nonneg.mpr sigma_pos.le)
      _ = (2 / sigma) * (log2 (log2 n)) ^ (1 / p - 1 / p') *
            (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p)) := by
          have hrp : (log2 (log2 n)) ^ (1 / p - 1 / p') * (log2 (log2 n)) ^ (-1 / p) =
              (log2 (log2 n)) ^ (-1 / p') := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
          calc (1 / sigma) * (2 * (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p')))
              = (2 / sigma) * Real.sqrt n *
                  ((log2 (log2 n)) ^ (1 / p - 1 / p') * (log2 (log2 n)) ^ (-1 / p)) := by
                  rw [hrp]; ring
            _ = (2 / sigma) * (log2 (log2 n)) ^ (1 / p - 1 / p') *
                  (Real.sqrt n * (log2 (log2 n)) ^ (-1 / p)) := by ring

private lemma sip_of_rademacherFamily {T : X → X} [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {p : ℝ} (hp : 2 < p) :
    ∃ f : X → ℝ, MemLp f 2 μ ∧
      SatisfiesASIP μ (fun k x ↦ f (T^[k] x))
        (fun n : ℕ ↦ Real.sqrt n / (log2 (log2 n)) ^ (1 / p)) := by
  refine ⟨specialFun fam T, memLp_specialFun_two fam hT, ?_⟩
  have hasip := thm_ASIP_for_f fam hT hp
  rcases hasip with ⟨Ω', inst', P', hP', W', Y, hW', hY', hlaw, hY_ind, hY_gauss, hae⟩
  refine ⟨Ω', inst', P', hP', W', Y, hW', hY', hlaw, hY_ind, hY_gauss, ?_⟩
  filter_upwards [hae] with ω' hω'
  refine hω'.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with n hn16
  have hlogn : 4 ≤ log2 n := by
    rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) (by exact_mod_cast hn16)
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  have hpow_eq : Real.sqrt n * (log2 (log2 n)) ^ (-1 / p) =
      Real.sqrt n / (log2 (log2 n)) ^ (1 / p) := by
    have hneg : -1 / p = -(1 / p) := by ring
    rw [hneg, Real.rpow_neg (by linarith)]
    exact (div_eq_mul_inv _ _).symm
  rw [hpow_eq]

private lemma aswip_of_rademacherFamily {T : X → X} [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    ∃ f : X → ℝ, MemLp f 2 μ ∧
      SatisfiesASWIP μ (fun k x ↦ f (T^[k] x)) := by
  let f : X → ℝ := specialFun fam T
  have hmeas_Fraw : Measurable (specialFunRaw fam T) := by
    rw [funext (specialFunRaw_def fam T)]
    refine Measurable.tsum fun k ↦ ?_
    split_ifs with h
    · exact measurable_specialTerm fam hT.measurable k
    · exact measurable_const
  have hf_meas : Measurable f := hmeas_Fraw.const_mul _
  have hstat : ∀ k : ℕ, IdentDistrib (fun x j ↦ f (T^[k + j] x)) (fun x j ↦ f (T^[j] x)) μ μ := by
    intro k
    have hmp_k : MeasurePreserving (T^[k]) μ μ := hT.iterate k
    have hφ_meas : Measurable (fun x j ↦ f (T^[j] x)) :=
      measurable_pi_iff.mpr fun j ↦ hf_meas.comp (hT.measurable.iterate j)
    have hcomp : (fun x j ↦ f (T^[k + j] x)) = (fun x j ↦ f (T^[j] x)) ∘ (T^[k]) := by
      ext x j; dsimp [Function.comp]; rw [Nat.add_comm k j, Function.iterate_add_apply]
    rw [hcomp]
    exact ⟨(hφ_meas.comp hmp_k.measurable).aemeasurable, hφ_meas.aemeasurable, by
      rw [← Measure.map_map hφ_meas hmp_k.measurable, hmp_k.map_eq]⟩
  have hasip_sqrt : SatisfiesASIP μ (fun k x ↦ f (T^[k] x)) (fun n : ℕ ↦ Real.sqrt n) := by
    rcases thm_ASIP_for_f fam hT (p := 4) (by norm_num) with
      ⟨Ω', inst', P', hP', W', Y, hW', hY', hlaw, hY_ind, hY_gauss, hae⟩
    refine ⟨Ω', inst', P', hP', W', Y, hW', hY', hlaw, hY_ind, hY_gauss, ?_⟩
    filter_upwards [hae] with ω' hω'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω'
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hlogn : 4 ≤ log2 n := by
      rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) (by exact_mod_cast hn16)
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have hden_le : Real.sqrt n * (log2 (log2 n)) ^ (-1 / (4 : ℝ)) ≤ Real.sqrt n := by
      rw [(by ring : (-1 / (4 : ℝ)) = -((1 : ℝ) / 4)), Real.rpow_neg (by linarith),
        ← div_eq_mul_inv]
      exact div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow (by linarith) (by norm_num))
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_le
  exact ⟨f, memLp_specialFun_two fam hT, lacey_philipp_aswip_of_asip
    (fun k ↦ hf_meas.comp (hT.measurable.iterate k)) hstat hasip_sqrt⟩

/-- **Theorem 1.1** (`\label{thm: SIP in deterministic}`, lines 172–174):
in every aperiodic probability-preserving standard Borel dynamical system `(X, ℬ, μ, T)` and for
every `p > 2`, there exists a square-integrable function `f : X → ℝ` (`MemLp f 2 μ`) whose time
series `(f ∘ T^k)_{k ∈ ℕ}` satisfies the almost sure strong invariance principle with rate
`o(√n / (log₂ log₂ n)^{1/p})`. -/
theorem thm_SIP_in_deterministic [StandardBorelSpace X] [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hCKS : ChandgotiaKosloffSanadhya2026Prop31.{u})
    (hT : MeasurePreserving T μ μ) (haper : IsAperiodic T μ)
    {p : ℝ} (hp : 2 < p) :
    ∃ f : X → ℝ, MemLp f 2 μ ∧
      SatisfiesASIP μ (fun k x ↦ f ((T : X → X)^[k] x))
        (fun n : ℕ ↦ Real.sqrt n / (log2 (log2 n)) ^ (1 / p)) := by
  obtain ⟨fam⟩ := exists_rademacherFamily_of_cks2026 hCKS hT haper
  exact sip_of_rademacherFamily fam hT hp

/-- **Theorem 1.2** (`\label{thm: ASIP in deterministic}`, lines 180–182 & 227–229):
for every aperiodic probability-preserving standard Borel dynamical system `(X, ℬ, μ, T)`, there
exists a square-integrable function `f : X → ℝ` (`MemLp f 2 μ`) whose time series
`(f ∘ T^k)_{k ∈ ℕ}` satisfies the almost sure weak invariance principle on `C([0, 1], ℝ)`. -/
theorem thm_ASIP_in_deterministic [StandardBorelSpace X] [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hCKS : ChandgotiaKosloffSanadhya2026Prop31.{u})
    (hT : MeasurePreserving T μ μ) (haper : IsAperiodic T μ) :
    ∃ f : X → ℝ, MemLp f 2 μ ∧
      SatisfiesASWIP μ (fun k x ↦ f ((T : X → X)^[k] x)) := by
  obtain ⟨fam⟩ := exists_rademacherFamily_of_cks2026 hCKS hT haper
  exact aswip_of_rademacherFamily fam hT

/-- **Unconditional Witness for Theorem 1.1**: on the bilateral Rademacher Bernoulli shift
`(BilateralBernoulliShiftSpace, bilateralBernoulliShiftMeasure, bilateralBernoulliShiftEquiv)`
and for every `p > 2`, there exists `f ∈ L²` satisfying the almost sure strong invariance
principle with rate `o(√n / (log₂ log₂ n)^{1/p})` under standard Lean axioms alone. -/
theorem thm_SIP_bilateralBernoulliShift {p : ℝ} (hp : 2 < p) :
    ∃ f : BilateralBernoulliShiftSpace → ℝ, MemLp f 2 bilateralBernoulliShiftMeasure ∧
      SatisfiesASIP bilateralBernoulliShiftMeasure
        (fun k x ↦ f ((bilateralBernoulliShiftEquiv :
          BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace)^[k] x))
        (fun n : ℕ ↦ Real.sqrt n / (log2 (log2 n)) ^ (1 / p)) :=
  sip_of_rademacherFamily bilateralBernoulliShift_rademacherFamily
    measurePreserving_bilateralBernoulliShiftEquiv hp

/-- **Unconditional Witness for Theorem 1.2**: on the bilateral Rademacher Bernoulli shift
`(BilateralBernoulliShiftSpace, bilateralBernoulliShiftMeasure, bilateralBernoulliShiftEquiv)`,
there exists `f ∈ L²` satisfying the almost sure weak invariance principle on `C([0, 1], ℝ)` under
standard Lean axioms alone. -/
theorem thm_ASIP_bilateralBernoulliShift :
    ∃ f : BilateralBernoulliShiftSpace → ℝ, MemLp f 2 bilateralBernoulliShiftMeasure ∧
      SatisfiesASWIP bilateralBernoulliShiftMeasure
        (fun k x ↦ f ((bilateralBernoulliShiftEquiv :
          BilateralBernoulliShiftSpace → BilateralBernoulliShiftSpace)^[k] x)) :=
  aswip_of_rademacherFamily bilateralBernoulliShift_rademacherFamily
    measurePreserving_bilateralBernoulliShiftEquiv

end MainTheorems
end Papers.arxiv_2610_22073
